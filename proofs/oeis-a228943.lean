import OMAStatements.S_oeis_a228943
import Mathlib
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/afd64564abae7d16af15fc5d0c926a55e7bfb2d9/proofs/oeis-a228945.lean
-- Credit: @mjkang-estrella, merged A228945, PR 239548.
-- Reused the record certificates, sieve, roster, popcount, and aggregation machinery.
-- For sums we reverse the high block and restrict to the smaller odd summand.
namespace OMA.S_oeis_a228943

namespace Records

def τ (m : ℕ) : ℕ := m.divisors.card

def NoGap (m : ℕ) : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p < q → q ∣ m → p ∣ m

theorem replacePrime {m p q : ℕ} (hm : 0 < m) (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hd : q ∣ m) (ha : ¬ p ∣ m) :
    ∃ k, 0 < k ∧ k < m ∧ τ k = τ m := by
  let e := m.factorization q
  let r := m / q ^ e
  have hr : 0 < r := Nat.ordCompl_pos q hm.ne'
  have hdvd : r ∣ m := Nat.ordCompl_dvd m q
  have he : 0 < e := hq.factorization_pos_of_dvd hm.ne' hd
  have hmr : q ^ e * r = m := Nat.ordProj_mul_ordCompl_eq_self m q
  have hqc : Nat.Coprime (q ^ e) r := (Nat.coprime_ordCompl hq hm.ne').pow_left e
  have hpc : Nat.Coprime (p ^ e) r :=
    (hp.coprime_iff_not_dvd.mpr (fun h => ha (h.trans hdvd))).pow_left e
  refine ⟨p ^ e * r, Nat.mul_pos (pow_pos hp.pos _) hr, ?_, ?_⟩
  · rw [← hmr]
    exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hpq he.ne') hr
  · have powerCard {t : ℕ} (ht : t.Prime) : τ (t ^ e) = e + 1 := by
      rw [τ, ← ArithmeticFunction.sigma_zero_apply]
      exact ArithmeticFunction.sigma_zero_apply_prime_pow ht
    unfold τ
    rw [← hmr, hpc.card_divisors_mul, hqc.card_divisors_mul]
    change τ (p ^ e) * τ r = τ (q ^ e) * τ r
    rw [powerCard hp, powerCard hq]

theorem compress {m : ℕ} (hm : 0 < m) :
    ∃ k, 0 < k ∧ k ≤ m ∧ τ k = τ m ∧ NoGap k := by
  classical
  let w : ∃ k, 0 < k ∧ τ k = τ m := ⟨m, hm, rfl⟩
  obtain ⟨hk, hτ⟩ := Nat.find_spec w
  refine ⟨Nat.find w, hk, Nat.find_min' w ⟨hm, rfl⟩, hτ, ?_⟩
  intro p q hp hq hpq hd
  by_contra ha
  obtain ⟨j, hj, hjk, hjτ⟩ := replacePrime hk hp hq hpq hd ha
  exact Nat.find_min w hjk ⟨hj, hjτ.trans hτ⟩

theorem gapless_of_HC {m : ℕ} (hm : HC m) : NoGap m := by
  intro p q hp hq hpq hd
  by_contra ha
  obtain ⟨k, hk, hkm, hτ⟩ := replacePrime hm.1 hp hq hpq hd ha
  exact (ne_of_lt (hm.2 k hk hkm)) hτ

def bound : ℕ := 735134400

def firstPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]

theorem firstPrime (p : ℕ) (hp : p ∈ firstPrimes) : p.Prime := by
  simp only [firstPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem firstPrime_of_lt (p : ℕ) (hp : p.Prime) (hlt : p < 29) :
    p ∈ firstPrimes := by
  have t : ∀ i : Fin 29, (i : ℕ).Prime → (i : ℕ) ∈ firstPrimes := by decide +kernel
  exact t ⟨p, hlt⟩ hp

theorem firstPrimes_lt (p : ℕ) (hp : p ∈ firstPrimes) : p < 29 := by
  simp only [firstPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem firstPrimes_dvd {k : ℕ} (hd : ∀ p ∈ firstPrimes, p ∣ k) :
    223092870 ∣ k := by
  have general (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime) (hd : ∀ p ∈ s, p ∣ k) :
      (∏ p ∈ s, p) ∣ k := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert p s hps ih =>
      rw [Finset.prod_insert hps]
      have hpp := hp p (Finset.mem_insert_self p s)
      have hc : p.Coprime (∏ q ∈ s, q) := Nat.Coprime.prod_right fun q hq =>
        (hpp.coprime_iff_not_dvd).mpr fun hdvd => hps <| by
          have heq := (Nat.dvd_prime (hp q (Finset.mem_insert_of_mem hq))).mp hdvd
          rcases heq with heq | rfl
          · exact (hpp.ne_one heq).elim
          · exact hq
      exact hc.mul_dvd_of_dvd_of_dvd (hd p (Finset.mem_insert_self p s))
        (ih (fun q hq => hp q (Finset.mem_insert_of_mem hq))
          (fun q hq => hd q (Finset.mem_insert_of_mem hq)))
  have h := general firstPrimes.toFinset
    (fun p hp => firstPrime p (by simpa using hp)) (fun p hp => hd p (by simpa using hp))

  have hprod : (∏ p ∈ firstPrimes.toFinset, p) = 223092870 := by decide +kernel
  rwa [hprod] at h

theorem support_small {m q : ℕ} (hm : 0 < m) (hbound : m ≤ bound)
    (hg : NoGap m) (hq : q.Prime) (hd : q ∣ m) : q ∈ firstPrimes := by
  by_cases h : q < 29
  · exact firstPrime_of_lt q hq h
  have hd' : 223092870 ∣ m :=
    firstPrimes_dvd fun p hp => hg p q (firstPrime p hp) hq (by have := firstPrimes_lt p hp; omega) hd
  have hc : q.Coprime 223092870 := by
    have aux : (∏ p ∈ firstPrimes.toFinset, p) = 223092870 := by decide +kernel
    rw [← aux]
    apply Nat.Coprime.prod_right
    intro p hp
    have hp' : p ∈ firstPrimes := by simpa using hp
    apply hq.coprime_iff_not_dvd.mpr
    intro hdvd
    have := Nat.le_of_dvd (firstPrime p hp').pos hdvd
    have := firstPrimes_lt p hp'
    omega
  have hmul := Nat.le_of_dvd hm (hc.mul_dvd_of_dvd_of_dvd hd hd')
  unfold bound at hbound
  omega


theorem powerCard (p e : ℕ) (hp : p.Prime) : τ (p ^ e) = e + 1 := by
  rw [τ, ← ArithmeticFunction.sigma_zero_apply]
  exact ArithmeticFunction.sigma_zero_apply_prime_pow hp

def candidates : List ℕ → ℕ → List (ℕ × ℕ)
  | [], b => if b = 0 then [] else [(1, 1)]
  | p :: ps, b =>
    if b = 0 then [] else (1, 1) ::
      (List.range 30).flatMap fun i =>
        (candidates ps (b / p ^ (i + 1))).map fun c =>
          (p ^ (i + 1) * c.1, (i + 2) * c.2)

theorem candidates_mem_iff {p b : ℕ} {ps : List ℕ} {c : ℕ × ℕ} (hb : b ≠ 0) :
    c ∈ candidates (p :: ps) b ↔
      c = (1, 1) ∨ ∃ i < 30, ∃ t ∈ candidates ps (b / p ^ (i + 1)),
        (p ^ (i + 1) * t.1, (i + 2) * t.2) = c := by
  simp [candidates, hb]

theorem candidates_sound (ps : List ℕ) (hprime : ∀ p ∈ ps, p.Prime)
    (hsorted : ps.Pairwise (· < ·)) (b : ℕ) (c : ℕ × ℕ) (hc : c ∈ candidates ps b) :
    0 < c.1 ∧ c.1 ≤ b ∧ τ c.1 = c.2 ∧
      ∀ q, q.Prime → q ∣ c.1 → q ∈ ps := by
  induction ps generalizing b c with
  | nil =>
    by_cases hb : b = 0
    · simp [candidates, hb] at hc
    · have heq : c = (1, 1) := by simpa [candidates, hb] using hc
      subst c
      refine ⟨by decide, Nat.pos_of_ne_zero hb, by simp [τ], ?_⟩
      intro q hq hd
      exact (hq.ne_one (Nat.dvd_one.mp hd)).elim
  | cons p ps ih =>
    have hp := hprime p (by simp)
    rw [List.pairwise_cons] at hsorted
    by_cases hb : b = 0
    · simp [candidates, hb] at hc
    · rw [candidates_mem_iff hb] at hc
      rcases hc with rfl | ⟨i, hi, t, ht, rfl⟩
      · refine ⟨by decide, Nat.pos_of_ne_zero hb, by simp [τ], ?_⟩
        intro q hq hd
        exact (hq.ne_one (Nat.dvd_one.mp hd)).elim
      · obtain ⟨htpos, htbound, hτ, hsup⟩ :=
          ih (fun q hq => hprime q (by simp [hq])) hsorted.2 _ _ ht
        have hpow : 0 < p ^ (i+1) := pow_pos hp.pos _
        have hcop : (p ^ (i+1)).Coprime t.1 :=
          (hp.coprime_iff_not_dvd.mpr fun hd => (Nat.lt_irrefl p) (hsorted.1 p (hsup p hp hd))).pow_left _
        refine ⟨Nat.mul_pos hpow htpos, ?_, ?_, ?_⟩
        · exact (Nat.le_div_iff_mul_le hpow).mp htbound |>.trans_eq rfl |> fun h => by
            simpa [Nat.mul_comm] using h
        · change τ (p ^ (i+1) * t.1) = (i+2) * t.2
          rw [show τ (p ^ (i+1) * t.1) = τ (p ^ (i+1)) * τ t.1 from hcop.card_divisors_mul,
            powerCard _ _ hp, hτ]
        · intro q hq hd
          rcases hq.dvd_mul.mp hd with h | h
          · have he : q = p := ((Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow h)).resolve_left hq.ne_one
            simp [he]
          · simp [hsup q hq h]

theorem candidates_complete (ps : List ℕ) (hprime : ∀ p ∈ ps, p.Prime)
    (hsorted : ps.Pairwise (· < ·)) (b n : ℕ) (hn : 0 < n) (hbound : n ≤ b)
    (hcap : b ≤ bound)
    (hsup : ∀ q, q.Prime → q ∣ n → q ∈ ps)
    (hgap : ∀ p ∈ ps, ∀ q ∈ ps, p < q → q ∣ n → p ∣ n) :
    (n, τ n) ∈ candidates ps b := by
  induction ps generalizing b n with
  | nil =>
    have hb : b ≠ 0 := by omega
    by_cases h1 : n = 1
    · subst n
      simp [candidates, hb, τ]
    · exact (List.not_mem_nil (hsup _ (Nat.minFac_prime h1) (Nat.minFac_dvd n))).elim
  | cons p ps ih =>
    have hb : b ≠ 0 := by omega
    by_cases h1 : n = 1
    · subst n
      simp [candidates, hb, τ]
    have hmin : n.minFac.Prime := Nat.minFac_prime h1
    have hp := hprime p (by simp)
    rw [List.pairwise_cons] at hsorted
    have hd : p ∣ n := by
      have h := hsup _ hmin (Nat.minFac_dvd n)
      rcases List.mem_cons.mp h with he | he
      · simpa [← he] using Nat.minFac_dvd n
      · exact hgap p (by simp) n.minFac (by simp [he]) (hsorted.1 _ he) (Nat.minFac_dvd n)
    let e := n.factorization p
    let r := n / p ^ e
    have he : 0 < e := hp.factorization_pos_of_dvd hn.ne' hd
    have hr : 0 < r := Nat.ordCompl_pos p hn.ne'
    have hnr : p ^ e * r = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have hrd : r ∣ n := Nat.ordCompl_dvd n p
    have hrp : ¬ p ∣ r := Nat.not_dvd_ordCompl hp hn.ne'
    have hc : (p ^ e).Coprime r := (hp.coprime_iff_not_dvd.mpr hrp).pow_left _
    have hτ : τ n = (e+1) * τ r := by
      rw [← hnr]
      change τ (p ^ e * r) = _
      rw [show τ (p ^ e * r) = τ (p ^ e) * τ r from hc.card_divisors_mul, powerCard _ _ hp]
    have hecap : e ≤ 30 := by
      apply Nat.factorization_le_of_le_pow
      exact (hbound.trans hcap).trans ((by decide : bound ≤ 2^30).trans (Nat.pow_le_pow_left hp.two_le _))
    have hrbound : r ≤ b / p ^ e := Nat.div_le_div_right hbound
    have hrcap : b / p ^ e ≤ bound := (Nat.div_le_self _ _).trans hcap
    have hrsup : ∀ q, q.Prime → q ∣ r → q ∈ ps := by
      intro q hq hdq
      rcases List.mem_cons.mp (hsup q hq (hdq.trans hrd)) with rfl | hs
      · exact (hrp hdq).elim
      · exact hs
    have hrgap : ∀ u ∈ ps, ∀ v ∈ ps, u < v → v ∣ r → u ∣ r := by
      intro u hu v hv huv hdv
      have hdu := hgap u (by simp [hu]) v (by simp [hv]) huv (hdv.trans hrd)
      have hup := hprime u (by simp [hu])
      rw [← hnr] at hdu
      rcases hup.dvd_mul.mp hdu with h | h
      · have heq := ((Nat.dvd_prime hp).mp (hup.dvd_of_dvd_pow h)).resolve_left hup.ne_one
        exact ((ne_of_gt (hsorted.1 u hu)) heq).elim
      · exact h
    have hmem := ih (fun q hq => hprime q (by simp [hq])) hsorted.2
      (b / p ^ e) r hr hrbound hrcap hrsup hrgap
    rw [candidates_mem_iff hb]
    refine Or.inr ⟨e-1, by omega, (r, τ r), ?_, ?_⟩
    · rw [show e-1+1 = e by omega]
      exact hmem
    · simp only [show e-1+1 = e by omega, show e-1+2 = e+1 by omega, hnr, hτ]

theorem firstSorted : firstPrimes.Pairwise (· < ·) := by decide +kernel

def tableCandidates : List (ℕ × ℕ) := candidates firstPrimes bound

theorem tableCandidates_sound (c : ℕ × ℕ) (hc : c ∈ tableCandidates) :
    0 < c.1 ∧ c.1 ≤ bound ∧ τ c.1 = c.2 :=
  let h := candidates_sound firstPrimes firstPrime firstSorted bound c hc
  ⟨h.1, h.2.1, h.2.2.1⟩

theorem tableCandidates_complete {n : ℕ} (hn : 0 < n) (hb : n ≤ bound) (hg : NoGap n) :
    (n, τ n) ∈ tableCandidates :=
  candidates_complete firstPrimes firstPrime firstSorted bound n hn hb le_rfl
    (fun _ hq hd => support_small hn hb hg hq hd)
    (fun p hp q hq hl hd => hg p q (firstPrime p hp) (firstPrime q hq) hl hd)


def table : List (ℕ × ℕ) := [
  (1, 1), (2, 2), (4, 3), (6, 4), (12, 6),
  (24, 8), (36, 9), (48, 10), (60, 12), (120, 16),
  (180, 18), (240, 20), (360, 24), (720, 30), (840, 32),
  (1260, 36), (1680, 40), (2520, 48), (5040, 60), (7560, 64),
  (10080, 72), (15120, 80), (20160, 84), (25200, 90), (27720, 96),
  (45360, 100), (50400, 108), (55440, 120), (83160, 128), (110880, 144),
  (166320, 160), (221760, 168), (277200, 180), (332640, 192), (498960, 200),
  (554400, 216), (665280, 224), (720720, 240), (1081080, 256), (1441440, 288),
  (2162160, 320), (2882880, 336), (3603600, 360), (4324320, 384), (6486480, 400),
  (7207200, 432), (8648640, 448), (10810800, 480), (14414400, 504), (17297280, 512),
  (21621600, 576), (32432400, 600), (36756720, 640), (43243200, 672), (61261200, 720),
  (73513440, 768), (110270160, 800), (122522400, 864), (147026880, 896), (183783600, 960),
  (245044800, 1008), (294053760, 1024), (367567200, 1152), (551350800, 1200), (698377680, 1280),
  (735134400, 1344)]


theorem candidate_one (ps : List ℕ) (b : ℕ) (hb : b ≠ 0) :
    (1, 1) ∈ candidates ps b := by
  cases ps <;> simp [candidates, hb]

theorem candidate_extend (p : ℕ) (ps : List ℕ) (b i : ℕ) (c : ℕ × ℕ)
    (hb : b ≠ 0) (hi : i < 30) (hc : c ∈ candidates ps (b / p^(i+1))) :
    (p^(i+1)*c.1, (i+2)*c.2) ∈ candidates (p::ps) b :=
  (candidates_mem_iff hb).mpr (Or.inr ⟨i,hi,c,hc,rfl⟩)

def covers (c : ℕ × ℕ) : Bool :=
  table.any (fun r => decide (r.1 ≤ c.1 ∧ c.2 ≤ r.2))

def firstBranch (i : ℕ) : List (ℕ × ℕ) :=
  (candidates [3,5,7,11,13,17,19,23] (bound / 2^(i+1))).map fun c =>
    (2^(i+1)*c.1, (i+2)*c.2)

theorem candidates_branches :
    tableCandidates = (1, 1) :: (List.range 30).flatMap firstBranch := by
  rfl

theorem record0_valid : (1, 1) ∈ tableCandidates := by
  exact candidate_one [2, 3, 5, 7, 11, 13, 17, 19, 23] 735134400 (by decide)

theorem record1_valid : (2, 2) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 0 (1, 1) (by decide) (by decide)
    (candidate_one [3, 5, 7, 11, 13, 17, 19, 23] 367567200 (by decide))

theorem record2_valid : (4, 3) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 1 (1, 1) (by decide) (by decide)
    (candidate_one [3, 5, 7, 11, 13, 17, 19, 23] 183783600 (by decide))

theorem record3_valid : (6, 4) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 0 (3, 2) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 367567200 0 (1, 1) (by decide) (by decide)
    (candidate_one [5, 7, 11, 13, 17, 19, 23] 122522400 (by decide)))

theorem record4_valid : (12, 6) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 1 (3, 2) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 183783600 0 (1, 1) (by decide) (by decide)
    (candidate_one [5, 7, 11, 13, 17, 19, 23] 61261200 (by decide)))

theorem record5_valid : (24, 8) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 2 (3, 2) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 91891800 0 (1, 1) (by decide) (by decide)
    (candidate_one [5, 7, 11, 13, 17, 19, 23] 30630600 (by decide)))

theorem record6_valid : (36, 9) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 1 (9, 3) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 183783600 1 (1, 1) (by decide) (by decide)
    (candidate_one [5, 7, 11, 13, 17, 19, 23] 20420400 (by decide)))

theorem record7_valid : (48, 10) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 3 (3, 2) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 45945900 0 (1, 1) (by decide) (by decide)
    (candidate_one [5, 7, 11, 13, 17, 19, 23] 15315300 (by decide)))

theorem record8_valid : (60, 12) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 1 (15, 4) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 183783600 0 (5, 2) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 61261200 0 (1, 1) (by decide) (by decide)
    (candidate_one [7, 11, 13, 17, 19, 23] 12252240 (by decide))))

theorem record9_valid : (120, 16) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 2 (15, 4) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 91891800 0 (5, 2) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 30630600 0 (1, 1) (by decide) (by decide)
    (candidate_one [7, 11, 13, 17, 19, 23] 6126120 (by decide))))

theorem record10_valid : (180, 18) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 1 (45, 6) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 183783600 1 (5, 2) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 20420400 0 (1, 1) (by decide) (by decide)
    (candidate_one [7, 11, 13, 17, 19, 23] 4084080 (by decide))))

theorem record11_valid : (240, 20) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 3 (15, 4) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 45945900 0 (5, 2) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 15315300 0 (1, 1) (by decide) (by decide)
    (candidate_one [7, 11, 13, 17, 19, 23] 3063060 (by decide))))

theorem record12_valid : (360, 24) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 2 (45, 6) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 91891800 1 (5, 2) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 10210200 0 (1, 1) (by decide) (by decide)
    (candidate_one [7, 11, 13, 17, 19, 23] 2042040 (by decide))))

theorem record13_valid : (720, 30) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 3 (45, 6) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 45945900 1 (5, 2) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 5105100 0 (1, 1) (by decide) (by decide)
    (candidate_one [7, 11, 13, 17, 19, 23] 1021020 (by decide))))

theorem record14_valid : (840, 32) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 2 (105, 8) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 91891800 0 (35, 4) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 30630600 0 (7, 2) (by decide) (by decide)
    (candidate_extend 7 [11, 13, 17, 19, 23] 6126120 0 (1, 1) (by decide) (by decide)
    (candidate_one [11, 13, 17, 19, 23] 875160 (by decide)))))

theorem record15_valid : (1260, 36) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 1 (315, 12) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 183783600 1 (35, 4) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 20420400 0 (7, 2) (by decide) (by decide)
    (candidate_extend 7 [11, 13, 17, 19, 23] 4084080 0 (1, 1) (by decide) (by decide)
    (candidate_one [11, 13, 17, 19, 23] 583440 (by decide)))))

theorem record16_valid : (1680, 40) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 3 (105, 8) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 45945900 0 (35, 4) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 15315300 0 (7, 2) (by decide) (by decide)
    (candidate_extend 7 [11, 13, 17, 19, 23] 3063060 0 (1, 1) (by decide) (by decide)
    (candidate_one [11, 13, 17, 19, 23] 437580 (by decide)))))

theorem record17_valid : (2520, 48) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 2 (315, 12) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 91891800 1 (35, 4) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 10210200 0 (7, 2) (by decide) (by decide)
    (candidate_extend 7 [11, 13, 17, 19, 23] 2042040 0 (1, 1) (by decide) (by decide)
    (candidate_one [11, 13, 17, 19, 23] 291720 (by decide)))))

theorem record18_valid : (5040, 60) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 3 (315, 12) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 45945900 1 (35, 4) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 5105100 0 (7, 2) (by decide) (by decide)
    (candidate_extend 7 [11, 13, 17, 19, 23] 1021020 0 (1, 1) (by decide) (by decide)
    (candidate_one [11, 13, 17, 19, 23] 145860 (by decide)))))

theorem record19_valid : (7560, 64) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 2 (945, 16) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 91891800 2 (35, 4) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 3403400 0 (7, 2) (by decide) (by decide)
    (candidate_extend 7 [11, 13, 17, 19, 23] 680680 0 (1, 1) (by decide) (by decide)
    (candidate_one [11, 13, 17, 19, 23] 97240 (by decide)))))

theorem record20_valid : (10080, 72) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 4 (315, 12) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 22972950 1 (35, 4) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 2552550 0 (7, 2) (by decide) (by decide)
    (candidate_extend 7 [11, 13, 17, 19, 23] 510510 0 (1, 1) (by decide) (by decide)
    (candidate_one [11, 13, 17, 19, 23] 72930 (by decide)))))

theorem record21_valid : (15120, 80) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 3 (945, 16) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 45945900 2 (35, 4) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 1701700 0 (7, 2) (by decide) (by decide)
    (candidate_extend 7 [11, 13, 17, 19, 23] 340340 0 (1, 1) (by decide) (by decide)
    (candidate_one [11, 13, 17, 19, 23] 48620 (by decide)))))

theorem record22_valid : (20160, 84) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 5 (315, 12) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 11486475 1 (35, 4) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 1276275 0 (7, 2) (by decide) (by decide)
    (candidate_extend 7 [11, 13, 17, 19, 23] 255255 0 (1, 1) (by decide) (by decide)
    (candidate_one [11, 13, 17, 19, 23] 36465 (by decide)))))

theorem record23_valid : (25200, 90) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 3 (1575, 18) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 45945900 1 (175, 6) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 5105100 1 (7, 2) (by decide) (by decide)
    (candidate_extend 7 [11, 13, 17, 19, 23] 204204 0 (1, 1) (by decide) (by decide)
    (candidate_one [11, 13, 17, 19, 23] 29172 (by decide)))))

theorem record24_valid : (27720, 96) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 2 (3465, 24) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 91891800 1 (385, 8) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 10210200 0 (77, 4) (by decide) (by decide)
    (candidate_extend 7 [11, 13, 17, 19, 23] 2042040 0 (11, 2) (by decide) (by decide)
    (candidate_extend 11 [13, 17, 19, 23] 291720 0 (1, 1) (by decide) (by decide)
    (candidate_one [13, 17, 19, 23] 26520 (by decide))))))

theorem record25_valid : (45360, 100) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 3 (2835, 20) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 45945900 3 (35, 4) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 567233 0 (7, 2) (by decide) (by decide)
    (candidate_extend 7 [11, 13, 17, 19, 23] 113446 0 (1, 1) (by decide) (by decide)
    (candidate_one [11, 13, 17, 19, 23] 16206 (by decide)))))

theorem record26_valid : (50400, 108) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 4 (1575, 18) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 22972950 1 (175, 6) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 2552550 1 (7, 2) (by decide) (by decide)
    (candidate_extend 7 [11, 13, 17, 19, 23] 102102 0 (1, 1) (by decide) (by decide)
    (candidate_one [11, 13, 17, 19, 23] 14586 (by decide)))))

theorem record27_valid : (55440, 120) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 3 (3465, 24) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 45945900 1 (385, 8) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 5105100 0 (77, 4) (by decide) (by decide)
    (candidate_extend 7 [11, 13, 17, 19, 23] 1021020 0 (11, 2) (by decide) (by decide)
    (candidate_extend 11 [13, 17, 19, 23] 145860 0 (1, 1) (by decide) (by decide)
    (candidate_one [13, 17, 19, 23] 13260 (by decide))))))

theorem record28_valid : (83160, 128) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 2 (10395, 32) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 91891800 2 (385, 8) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 3403400 0 (77, 4) (by decide) (by decide)
    (candidate_extend 7 [11, 13, 17, 19, 23] 680680 0 (11, 2) (by decide) (by decide)
    (candidate_extend 11 [13, 17, 19, 23] 97240 0 (1, 1) (by decide) (by decide)
    (candidate_one [13, 17, 19, 23] 8840 (by decide))))))

theorem record29_valid : (110880, 144) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 4 (3465, 24) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 22972950 1 (385, 8) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 2552550 0 (77, 4) (by decide) (by decide)
    (candidate_extend 7 [11, 13, 17, 19, 23] 510510 0 (11, 2) (by decide) (by decide)
    (candidate_extend 11 [13, 17, 19, 23] 72930 0 (1, 1) (by decide) (by decide)
    (candidate_one [13, 17, 19, 23] 6630 (by decide))))))

theorem record30_valid : (166320, 160) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 3 (10395, 32) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 45945900 2 (385, 8) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 1701700 0 (77, 4) (by decide) (by decide)
    (candidate_extend 7 [11, 13, 17, 19, 23] 340340 0 (11, 2) (by decide) (by decide)
    (candidate_extend 11 [13, 17, 19, 23] 48620 0 (1, 1) (by decide) (by decide)
    (candidate_one [13, 17, 19, 23] 4420 (by decide))))))

theorem record31_valid : (221760, 168) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 5 (3465, 24) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 11486475 1 (385, 8) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 1276275 0 (77, 4) (by decide) (by decide)
    (candidate_extend 7 [11, 13, 17, 19, 23] 255255 0 (11, 2) (by decide) (by decide)
    (candidate_extend 11 [13, 17, 19, 23] 36465 0 (1, 1) (by decide) (by decide)
    (candidate_one [13, 17, 19, 23] 3315 (by decide))))))

theorem record32_valid : (277200, 180) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 3 (17325, 36) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 45945900 1 (1925, 12) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 5105100 1 (77, 4) (by decide) (by decide)
    (candidate_extend 7 [11, 13, 17, 19, 23] 204204 0 (11, 2) (by decide) (by decide)
    (candidate_extend 11 [13, 17, 19, 23] 29172 0 (1, 1) (by decide) (by decide)
    (candidate_one [13, 17, 19, 23] 2652 (by decide))))))

theorem record33_valid : (332640, 192) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 4 (10395, 32) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 22972950 2 (385, 8) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 850850 0 (77, 4) (by decide) (by decide)
    (candidate_extend 7 [11, 13, 17, 19, 23] 170170 0 (11, 2) (by decide) (by decide)
    (candidate_extend 11 [13, 17, 19, 23] 24310 0 (1, 1) (by decide) (by decide)
    (candidate_one [13, 17, 19, 23] 2210 (by decide))))))

theorem record34_valid : (498960, 200) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 3 (31185, 40) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 45945900 3 (385, 8) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 567233 0 (77, 4) (by decide) (by decide)
    (candidate_extend 7 [11, 13, 17, 19, 23] 113446 0 (11, 2) (by decide) (by decide)
    (candidate_extend 11 [13, 17, 19, 23] 16206 0 (1, 1) (by decide) (by decide)
    (candidate_one [13, 17, 19, 23] 1473 (by decide))))))

theorem record35_valid : (554400, 216) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 4 (17325, 36) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 22972950 1 (1925, 12) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 2552550 1 (77, 4) (by decide) (by decide)
    (candidate_extend 7 [11, 13, 17, 19, 23] 102102 0 (11, 2) (by decide) (by decide)
    (candidate_extend 11 [13, 17, 19, 23] 14586 0 (1, 1) (by decide) (by decide)
    (candidate_one [13, 17, 19, 23] 1326 (by decide))))))

theorem record36_valid : (665280, 224) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 5 (10395, 32) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 11486475 2 (385, 8) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 425425 0 (77, 4) (by decide) (by decide)
    (candidate_extend 7 [11, 13, 17, 19, 23] 85085 0 (11, 2) (by decide) (by decide)
    (candidate_extend 11 [13, 17, 19, 23] 12155 0 (1, 1) (by decide) (by decide)
    (candidate_one [13, 17, 19, 23] 1105 (by decide))))))

theorem record37_valid : (720720, 240) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 3 (45045, 48) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 45945900 1 (5005, 16) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 5105100 0 (1001, 8) (by decide) (by decide)
    (candidate_extend 7 [11, 13, 17, 19, 23] 1021020 0 (143, 4) (by decide) (by decide)
    (candidate_extend 11 [13, 17, 19, 23] 145860 0 (13, 2) (by decide) (by decide)
    (candidate_extend 13 [17, 19, 23] 13260 0 (1, 1) (by decide) (by decide)
    (candidate_one [17, 19, 23] 1020 (by decide)))))))

theorem record38_valid : (1081080, 256) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 2 (135135, 64) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 91891800 2 (5005, 16) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 3403400 0 (1001, 8) (by decide) (by decide)
    (candidate_extend 7 [11, 13, 17, 19, 23] 680680 0 (143, 4) (by decide) (by decide)
    (candidate_extend 11 [13, 17, 19, 23] 97240 0 (13, 2) (by decide) (by decide)
    (candidate_extend 13 [17, 19, 23] 8840 0 (1, 1) (by decide) (by decide)
    (candidate_one [17, 19, 23] 680 (by decide)))))))

theorem record39_valid : (1441440, 288) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 4 (45045, 48) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 22972950 1 (5005, 16) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 2552550 0 (1001, 8) (by decide) (by decide)
    (candidate_extend 7 [11, 13, 17, 19, 23] 510510 0 (143, 4) (by decide) (by decide)
    (candidate_extend 11 [13, 17, 19, 23] 72930 0 (13, 2) (by decide) (by decide)
    (candidate_extend 13 [17, 19, 23] 6630 0 (1, 1) (by decide) (by decide)
    (candidate_one [17, 19, 23] 510 (by decide)))))))

theorem record40_valid : (2162160, 320) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 3 (135135, 64) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 45945900 2 (5005, 16) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 1701700 0 (1001, 8) (by decide) (by decide)
    (candidate_extend 7 [11, 13, 17, 19, 23] 340340 0 (143, 4) (by decide) (by decide)
    (candidate_extend 11 [13, 17, 19, 23] 48620 0 (13, 2) (by decide) (by decide)
    (candidate_extend 13 [17, 19, 23] 4420 0 (1, 1) (by decide) (by decide)
    (candidate_one [17, 19, 23] 340 (by decide)))))))

theorem record41_valid : (2882880, 336) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 5 (45045, 48) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 11486475 1 (5005, 16) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 1276275 0 (1001, 8) (by decide) (by decide)
    (candidate_extend 7 [11, 13, 17, 19, 23] 255255 0 (143, 4) (by decide) (by decide)
    (candidate_extend 11 [13, 17, 19, 23] 36465 0 (13, 2) (by decide) (by decide)
    (candidate_extend 13 [17, 19, 23] 3315 0 (1, 1) (by decide) (by decide)
    (candidate_one [17, 19, 23] 255 (by decide)))))))

theorem record42_valid : (3603600, 360) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 3 (225225, 72) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 45945900 1 (25025, 24) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 5105100 1 (1001, 8) (by decide) (by decide)
    (candidate_extend 7 [11, 13, 17, 19, 23] 204204 0 (143, 4) (by decide) (by decide)
    (candidate_extend 11 [13, 17, 19, 23] 29172 0 (13, 2) (by decide) (by decide)
    (candidate_extend 13 [17, 19, 23] 2652 0 (1, 1) (by decide) (by decide)
    (candidate_one [17, 19, 23] 204 (by decide)))))))

theorem record43_valid : (4324320, 384) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 4 (135135, 64) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 22972950 2 (5005, 16) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 850850 0 (1001, 8) (by decide) (by decide)
    (candidate_extend 7 [11, 13, 17, 19, 23] 170170 0 (143, 4) (by decide) (by decide)
    (candidate_extend 11 [13, 17, 19, 23] 24310 0 (13, 2) (by decide) (by decide)
    (candidate_extend 13 [17, 19, 23] 2210 0 (1, 1) (by decide) (by decide)
    (candidate_one [17, 19, 23] 170 (by decide)))))))

theorem record44_valid : (6486480, 400) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 3 (405405, 80) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 45945900 3 (5005, 16) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 567233 0 (1001, 8) (by decide) (by decide)
    (candidate_extend 7 [11, 13, 17, 19, 23] 113446 0 (143, 4) (by decide) (by decide)
    (candidate_extend 11 [13, 17, 19, 23] 16206 0 (13, 2) (by decide) (by decide)
    (candidate_extend 13 [17, 19, 23] 1473 0 (1, 1) (by decide) (by decide)
    (candidate_one [17, 19, 23] 113 (by decide)))))))

theorem record45_valid : (7207200, 432) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 4 (225225, 72) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 22972950 1 (25025, 24) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 2552550 1 (1001, 8) (by decide) (by decide)
    (candidate_extend 7 [11, 13, 17, 19, 23] 102102 0 (143, 4) (by decide) (by decide)
    (candidate_extend 11 [13, 17, 19, 23] 14586 0 (13, 2) (by decide) (by decide)
    (candidate_extend 13 [17, 19, 23] 1326 0 (1, 1) (by decide) (by decide)
    (candidate_one [17, 19, 23] 102 (by decide)))))))

theorem record46_valid : (8648640, 448) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 5 (135135, 64) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 11486475 2 (5005, 16) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 425425 0 (1001, 8) (by decide) (by decide)
    (candidate_extend 7 [11, 13, 17, 19, 23] 85085 0 (143, 4) (by decide) (by decide)
    (candidate_extend 11 [13, 17, 19, 23] 12155 0 (13, 2) (by decide) (by decide)
    (candidate_extend 13 [17, 19, 23] 1105 0 (1, 1) (by decide) (by decide)
    (candidate_one [17, 19, 23] 85 (by decide)))))))

theorem record47_valid : (10810800, 480) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 3 (675675, 96) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 45945900 2 (25025, 24) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 1701700 1 (1001, 8) (by decide) (by decide)
    (candidate_extend 7 [11, 13, 17, 19, 23] 68068 0 (143, 4) (by decide) (by decide)
    (candidate_extend 11 [13, 17, 19, 23] 9724 0 (13, 2) (by decide) (by decide)
    (candidate_extend 13 [17, 19, 23] 884 0 (1, 1) (by decide) (by decide)
    (candidate_one [17, 19, 23] 68 (by decide)))))))

theorem record48_valid : (14414400, 504) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 5 (225225, 72) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 11486475 1 (25025, 24) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 1276275 1 (1001, 8) (by decide) (by decide)
    (candidate_extend 7 [11, 13, 17, 19, 23] 51051 0 (143, 4) (by decide) (by decide)
    (candidate_extend 11 [13, 17, 19, 23] 7293 0 (13, 2) (by decide) (by decide)
    (candidate_extend 13 [17, 19, 23] 663 0 (1, 1) (by decide) (by decide)
    (candidate_one [17, 19, 23] 51 (by decide)))))))

theorem record49_valid : (17297280, 512) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 6 (135135, 64) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 5743237 2 (5005, 16) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 212712 0 (1001, 8) (by decide) (by decide)
    (candidate_extend 7 [11, 13, 17, 19, 23] 42542 0 (143, 4) (by decide) (by decide)
    (candidate_extend 11 [13, 17, 19, 23] 6077 0 (13, 2) (by decide) (by decide)
    (candidate_extend 13 [17, 19, 23] 552 0 (1, 1) (by decide) (by decide)
    (candidate_one [17, 19, 23] 42 (by decide)))))))

theorem record50_valid : (21621600, 576) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 4 (675675, 96) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 22972950 2 (25025, 24) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 850850 1 (1001, 8) (by decide) (by decide)
    (candidate_extend 7 [11, 13, 17, 19, 23] 34034 0 (143, 4) (by decide) (by decide)
    (candidate_extend 11 [13, 17, 19, 23] 4862 0 (13, 2) (by decide) (by decide)
    (candidate_extend 13 [17, 19, 23] 442 0 (1, 1) (by decide) (by decide)
    (candidate_one [17, 19, 23] 34 (by decide)))))))

theorem record51_valid : (32432400, 600) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 3 (2027025, 120) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 45945900 3 (25025, 24) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 567233 1 (1001, 8) (by decide) (by decide)
    (candidate_extend 7 [11, 13, 17, 19, 23] 22689 0 (143, 4) (by decide) (by decide)
    (candidate_extend 11 [13, 17, 19, 23] 3241 0 (13, 2) (by decide) (by decide)
    (candidate_extend 13 [17, 19, 23] 294 0 (1, 1) (by decide) (by decide)
    (candidate_one [17, 19, 23] 22 (by decide)))))))

theorem record52_valid : (36756720, 640) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 3 (2297295, 128) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 45945900 2 (85085, 32) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 1701700 0 (17017, 16) (by decide) (by decide)
    (candidate_extend 7 [11, 13, 17, 19, 23] 340340 0 (2431, 8) (by decide) (by decide)
    (candidate_extend 11 [13, 17, 19, 23] 48620 0 (221, 4) (by decide) (by decide)
    (candidate_extend 13 [17, 19, 23] 4420 0 (17, 2) (by decide) (by decide)
    (candidate_extend 17 [19, 23] 340 0 (1, 1) (by decide) (by decide)
    (candidate_one [19, 23] 20 (by decide))))))))

theorem record53_valid : (43243200, 672) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 5 (675675, 96) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 11486475 2 (25025, 24) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 425425 1 (1001, 8) (by decide) (by decide)
    (candidate_extend 7 [11, 13, 17, 19, 23] 17017 0 (143, 4) (by decide) (by decide)
    (candidate_extend 11 [13, 17, 19, 23] 2431 0 (13, 2) (by decide) (by decide)
    (candidate_extend 13 [17, 19, 23] 221 0 (1, 1) (by decide) (by decide)
    (candidate_one [17, 19, 23] 17 (by decide)))))))

theorem record54_valid : (61261200, 720) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 3 (3828825, 144) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 45945900 1 (425425, 48) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 5105100 1 (17017, 16) (by decide) (by decide)
    (candidate_extend 7 [11, 13, 17, 19, 23] 204204 0 (2431, 8) (by decide) (by decide)
    (candidate_extend 11 [13, 17, 19, 23] 29172 0 (221, 4) (by decide) (by decide)
    (candidate_extend 13 [17, 19, 23] 2652 0 (17, 2) (by decide) (by decide)
    (candidate_extend 17 [19, 23] 204 0 (1, 1) (by decide) (by decide)
    (candidate_one [19, 23] 12 (by decide))))))))

theorem record55_valid : (73513440, 768) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 4 (2297295, 128) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 22972950 2 (85085, 32) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 850850 0 (17017, 16) (by decide) (by decide)
    (candidate_extend 7 [11, 13, 17, 19, 23] 170170 0 (2431, 8) (by decide) (by decide)
    (candidate_extend 11 [13, 17, 19, 23] 24310 0 (221, 4) (by decide) (by decide)
    (candidate_extend 13 [17, 19, 23] 2210 0 (17, 2) (by decide) (by decide)
    (candidate_extend 17 [19, 23] 170 0 (1, 1) (by decide) (by decide)
    (candidate_one [19, 23] 10 (by decide))))))))

theorem record56_valid : (110270160, 800) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 3 (6891885, 160) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 45945900 3 (85085, 32) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 567233 0 (17017, 16) (by decide) (by decide)
    (candidate_extend 7 [11, 13, 17, 19, 23] 113446 0 (2431, 8) (by decide) (by decide)
    (candidate_extend 11 [13, 17, 19, 23] 16206 0 (221, 4) (by decide) (by decide)
    (candidate_extend 13 [17, 19, 23] 1473 0 (17, 2) (by decide) (by decide)
    (candidate_extend 17 [19, 23] 113 0 (1, 1) (by decide) (by decide)
    (candidate_one [19, 23] 6 (by decide))))))))

theorem record57_valid : (122522400, 864) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 4 (3828825, 144) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 22972950 1 (425425, 48) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 2552550 1 (17017, 16) (by decide) (by decide)
    (candidate_extend 7 [11, 13, 17, 19, 23] 102102 0 (2431, 8) (by decide) (by decide)
    (candidate_extend 11 [13, 17, 19, 23] 14586 0 (221, 4) (by decide) (by decide)
    (candidate_extend 13 [17, 19, 23] 1326 0 (17, 2) (by decide) (by decide)
    (candidate_extend 17 [19, 23] 102 0 (1, 1) (by decide) (by decide)
    (candidate_one [19, 23] 6 (by decide))))))))

theorem record58_valid : (147026880, 896) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 5 (2297295, 128) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 11486475 2 (85085, 32) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 425425 0 (17017, 16) (by decide) (by decide)
    (candidate_extend 7 [11, 13, 17, 19, 23] 85085 0 (2431, 8) (by decide) (by decide)
    (candidate_extend 11 [13, 17, 19, 23] 12155 0 (221, 4) (by decide) (by decide)
    (candidate_extend 13 [17, 19, 23] 1105 0 (17, 2) (by decide) (by decide)
    (candidate_extend 17 [19, 23] 85 0 (1, 1) (by decide) (by decide)
    (candidate_one [19, 23] 5 (by decide))))))))

theorem record59_valid : (183783600, 960) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 3 (11486475, 192) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 45945900 2 (425425, 48) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 1701700 1 (17017, 16) (by decide) (by decide)
    (candidate_extend 7 [11, 13, 17, 19, 23] 68068 0 (2431, 8) (by decide) (by decide)
    (candidate_extend 11 [13, 17, 19, 23] 9724 0 (221, 4) (by decide) (by decide)
    (candidate_extend 13 [17, 19, 23] 884 0 (17, 2) (by decide) (by decide)
    (candidate_extend 17 [19, 23] 68 0 (1, 1) (by decide) (by decide)
    (candidate_one [19, 23] 4 (by decide))))))))

theorem record60_valid : (245044800, 1008) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 5 (3828825, 144) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 11486475 1 (425425, 48) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 1276275 1 (17017, 16) (by decide) (by decide)
    (candidate_extend 7 [11, 13, 17, 19, 23] 51051 0 (2431, 8) (by decide) (by decide)
    (candidate_extend 11 [13, 17, 19, 23] 7293 0 (221, 4) (by decide) (by decide)
    (candidate_extend 13 [17, 19, 23] 663 0 (17, 2) (by decide) (by decide)
    (candidate_extend 17 [19, 23] 51 0 (1, 1) (by decide) (by decide)
    (candidate_one [19, 23] 3 (by decide))))))))

theorem record61_valid : (294053760, 1024) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 6 (2297295, 128) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 5743237 2 (85085, 32) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 212712 0 (17017, 16) (by decide) (by decide)
    (candidate_extend 7 [11, 13, 17, 19, 23] 42542 0 (2431, 8) (by decide) (by decide)
    (candidate_extend 11 [13, 17, 19, 23] 6077 0 (221, 4) (by decide) (by decide)
    (candidate_extend 13 [17, 19, 23] 552 0 (17, 2) (by decide) (by decide)
    (candidate_extend 17 [19, 23] 42 0 (1, 1) (by decide) (by decide)
    (candidate_one [19, 23] 2 (by decide))))))))

theorem record62_valid : (367567200, 1152) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 4 (11486475, 192) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 22972950 2 (425425, 48) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 850850 1 (17017, 16) (by decide) (by decide)
    (candidate_extend 7 [11, 13, 17, 19, 23] 34034 0 (2431, 8) (by decide) (by decide)
    (candidate_extend 11 [13, 17, 19, 23] 4862 0 (221, 4) (by decide) (by decide)
    (candidate_extend 13 [17, 19, 23] 442 0 (17, 2) (by decide) (by decide)
    (candidate_extend 17 [19, 23] 34 0 (1, 1) (by decide) (by decide)
    (candidate_one [19, 23] 2 (by decide))))))))

theorem record63_valid : (551350800, 1200) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 3 (34459425, 240) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 45945900 3 (425425, 48) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 567233 1 (17017, 16) (by decide) (by decide)
    (candidate_extend 7 [11, 13, 17, 19, 23] 22689 0 (2431, 8) (by decide) (by decide)
    (candidate_extend 11 [13, 17, 19, 23] 3241 0 (221, 4) (by decide) (by decide)
    (candidate_extend 13 [17, 19, 23] 294 0 (17, 2) (by decide) (by decide)
    (candidate_extend 17 [19, 23] 22 0 (1, 1) (by decide) (by decide)
    (candidate_one [19, 23] 1 (by decide))))))))

theorem record64_valid : (698377680, 1280) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 3 (43648605, 256) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 45945900 2 (1616615, 64) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 1701700 0 (323323, 32) (by decide) (by decide)
    (candidate_extend 7 [11, 13, 17, 19, 23] 340340 0 (46189, 16) (by decide) (by decide)
    (candidate_extend 11 [13, 17, 19, 23] 48620 0 (4199, 8) (by decide) (by decide)
    (candidate_extend 13 [17, 19, 23] 4420 0 (323, 4) (by decide) (by decide)
    (candidate_extend 17 [19, 23] 340 0 (19, 2) (by decide) (by decide)
    (candidate_extend 19 [23] 20 0 (1, 1) (by decide) (by decide)
    (candidate_one [23] 1 (by decide)))))))))

theorem record65_valid : (735134400, 1344) ∈ tableCandidates := by
  exact candidate_extend 2 [3, 5, 7, 11, 13, 17, 19, 23] 735134400 5 (11486475, 192) (by decide) (by decide)
    (candidate_extend 3 [5, 7, 11, 13, 17, 19, 23] 11486475 2 (425425, 48) (by decide) (by decide)
    (candidate_extend 5 [7, 11, 13, 17, 19, 23] 425425 1 (17017, 16) (by decide) (by decide)
    (candidate_extend 7 [11, 13, 17, 19, 23] 17017 0 (2431, 8) (by decide) (by decide)
    (candidate_extend 11 [13, 17, 19, 23] 2431 0 (221, 4) (by decide) (by decide)
    (candidate_extend 13 [17, 19, 23] 221 0 (17, 2) (by decide) (by decide)
    (candidate_extend 17 [19, 23] 17 0 (1, 1) (by decide) (by decide)
    (candidate_one [19, 23] 1 (by decide))))))))

theorem valid_record (r : ℕ × ℕ) (hr : r ∈ table) : r ∈ tableCandidates := by
  simp only [table, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact record0_valid
  · exact record1_valid
  · exact record2_valid
  · exact record3_valid
  · exact record4_valid
  · exact record5_valid
  · exact record6_valid
  · exact record7_valid
  · exact record8_valid
  · exact record9_valid
  · exact record10_valid
  · exact record11_valid
  · exact record12_valid
  · exact record13_valid
  · exact record14_valid
  · exact record15_valid
  · exact record16_valid
  · exact record17_valid
  · exact record18_valid
  · exact record19_valid
  · exact record20_valid
  · exact record21_valid
  · exact record22_valid
  · exact record23_valid
  · exact record24_valid
  · exact record25_valid
  · exact record26_valid
  · exact record27_valid
  · exact record28_valid
  · exact record29_valid
  · exact record30_valid
  · exact record31_valid
  · exact record32_valid
  · exact record33_valid
  · exact record34_valid
  · exact record35_valid
  · exact record36_valid
  · exact record37_valid
  · exact record38_valid
  · exact record39_valid
  · exact record40_valid
  · exact record41_valid
  · exact record42_valid
  · exact record43_valid
  · exact record44_valid
  · exact record45_valid
  · exact record46_valid
  · exact record47_valid
  · exact record48_valid
  · exact record49_valid
  · exact record50_valid
  · exact record51_valid
  · exact record52_valid
  · exact record53_valid
  · exact record54_valid
  · exact record55_valid
  · exact record56_valid
  · exact record57_valid
  · exact record58_valid
  · exact record59_valid
  · exact record60_valid
  · exact record61_valid
  · exact record62_valid
  · exact record63_valid
  · exact record64_valid
  · exact record65_valid

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch0 : PLift ((firstBranch 0).all covers = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch1 : PLift ((firstBranch 1).all covers = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch2 : PLift ((firstBranch 2).all covers = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch3 : PLift ((firstBranch 3).all covers = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch4 : PLift ((firstBranch 4).all covers = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch5 : PLift ((firstBranch 5).all covers = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch6 : PLift ((firstBranch 6).all covers = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch7 : PLift ((firstBranch 7).all covers = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch8 : PLift ((firstBranch 8).all covers = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch9 : PLift ((firstBranch 9).all covers = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch10 : PLift ((firstBranch 10).all covers = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch11 : PLift ((firstBranch 11).all covers = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch12 : PLift ((firstBranch 12).all covers = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch13 : PLift ((firstBranch 13).all covers = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch14 : PLift ((firstBranch 14).all covers = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch15 : PLift ((firstBranch 15).all covers = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch16 : PLift ((firstBranch 16).all covers = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch17 : PLift ((firstBranch 17).all covers = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch18 : PLift ((firstBranch 18).all covers = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch19 : PLift ((firstBranch 19).all covers = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch20 : PLift ((firstBranch 20).all covers = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch21 : PLift ((firstBranch 21).all covers = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch22 : PLift ((firstBranch 22).all covers = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch23 : PLift ((firstBranch 23).all covers = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch24 : PLift ((firstBranch 24).all covers = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch25 : PLift ((firstBranch 25).all covers = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch26 : PLift ((firstBranch 26).all covers = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch27 : PLift ((firstBranch 27).all covers = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch28 : PLift ((firstBranch 28).all covers = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch29 : PLift ((firstBranch 29).all covers = true) := ⟨by decide +kernel⟩

theorem branches_cover (i : Fin 30) : (firstBranch i).all covers = true := by
  fin_cases i
  · exact branch0.down
  · exact branch1.down
  · exact branch2.down
  · exact branch3.down
  · exact branch4.down
  · exact branch5.down
  · exact branch6.down
  · exact branch7.down
  · exact branch8.down
  · exact branch9.down
  · exact branch10.down
  · exact branch11.down
  · exact branch12.down
  · exact branch13.down
  · exact branch14.down
  · exact branch15.down
  · exact branch16.down
  · exact branch17.down
  · exact branch18.down
  · exact branch19.down
  · exact branch20.down
  · exact branch21.down
  · exact branch22.down
  · exact branch23.down
  · exact branch24.down
  · exact branch25.down
  · exact branch26.down
  · exact branch27.down
  · exact branch28.down
  · exact branch29.down

theorem covered_candidate (c : ℕ × ℕ) (hc : c ∈ tableCandidates) :
    ∃ r ∈ table, r.1 ≤ c.1 ∧ c.2 ≤ r.2 := by
  rw [candidates_branches, List.mem_cons, List.mem_flatMap] at hc
  rcases hc with rfl | ⟨i, hi, hm⟩
  · exact ⟨(1,1), by simp [table], by decide⟩
  · have h := List.all_eq_true.mp (branches_cover ⟨i,List.mem_range.mp hi⟩) c hm
    obtain ⟨r, hr, hle⟩ := List.any_eq_true.mp h
    exact ⟨r,hr,of_decide_eq_true hle⟩

theorem table_increases :
    table.all (fun r => table.all (fun s => decide (r.1 < s.1 → r.2 < s.2))) = true := by
  decide +kernel

theorem proof_of_record {r : ℕ × ℕ} (hr : r ∈ table) : HC r.1 := by
  have hvalid := tableCandidates_sound r (valid_record r hr)
  refine ⟨hvalid.1, ?_⟩
  intro k hk hkr
  obtain ⟨j, hj, hjk, hτ, hgap⟩ := compress hk
  have hj' : j ≤ bound := hjk.trans (hkr.le.trans hvalid.2.1)
  have hmem := tableCandidates_complete hj hj' hgap
  obtain ⟨s, hs, hle⟩ := covered_candidate _ hmem
  have hlt : s.1 < r.1 := hle.1.trans_lt (hjk.trans_lt hkr)
  have hincr := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp table_increases s hs) r hr)
  change τ k < τ r.1
  rw [← hτ, hvalid.2.2]
  exact hle.2.trans_lt (hincr hlt)

def recordValues : List ℕ := table.map Prod.fst

theorem hc_iff_record {n : ℕ} (hb : n ≤ bound) : HC n ↔ n ∈ recordValues := by
  constructor
  · intro hn
    have hc := tableCandidates_complete hn.1 hb (gapless_of_HC hn)
    obtain ⟨r, hr, h⟩ := covered_candidate _ hc
    have hvalid := tableCandidates_sound r (valid_record r hr)
    have he : r.1 = n := by
      apply le_antisymm h.1
      by_contra! hlt
      have hlt' := hn.2 r.1 hvalid.1 hlt
      change τ r.1 < τ n at hlt'
      rw [hvalid.2.2] at hlt'
      exact (not_lt_of_ge h.2) hlt'
    exact List.mem_map.mpr ⟨r, hr, he⟩
  · intro hn
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hn
    exact proof_of_record hr

noncomputable section

theorem count_records [DecidablePred HC] (n : ℕ) (hn : n ≤ bound) :
    Nat.count HC n = (recordValues.toFinset.filter (· < n)).card := by
  classical
  rw [Nat.count_eq_card_filter_range]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
  constructor
  · exact fun ⟨hl, hh⟩ => ⟨(hc_iff_record (hl.le.trans hn)).mp hh, hl⟩
  · exact fun ⟨hm, hl⟩ => ⟨hl, (hc_iff_record (hl.le.trans hn)).mpr hm⟩

theorem H65 : H 65 = 698377680 := by
  classical
  have hh : HC 698377680 := (hc_iff_record (by decide)).mpr (by decide +kernel)
  have hc : (recordValues.toFinset.filter (· < 698377680)).card = 64 := by decide +kernel
  let inst : DecidablePred HC := fun p => Classical.propDecidable (HC p)
  have hcount : @Nat.count HC inst 698377680 = 64 :=
    (@count_records inst 698377680 (by decide)).trans hc
  have hn := @Nat.nth_count HC inst 698377680 hh
  rw [hcount] at hn
  exact hn

theorem H66 : H 66 = 735134400 := by
  classical
  have hh : HC 735134400 := (hc_iff_record (by decide)).mpr (by decide +kernel)
  have hc : (recordValues.toFinset.filter (· < 735134400)).card = 65 := by decide +kernel
  let inst : DecidablePred HC := fun p => Classical.propDecidable (HC p)
  have hcount : @Nat.count HC inst 735134400 = 65 :=
    (@count_records inst 735134400 (by decide)).trans hc
  have hn := @Nat.nth_count HC inst 735134400 hh
  rw [hcount] at hn
  exact hn

end
end Records
end OMA.S_oeis_a228943


namespace OMA.S_oeis_a228943.Sieve

def ones (w : ℕ) : ℕ := (1 <<< w) - 1

def repeatFrom (p seed : ℕ) : ℕ → ℕ
  | 0 => seed
  | k + 1 =>
    let r := repeatFrom p seed k
    Nat.lor r (Nat.shiftLeft r (Nat.shiftLeft p k))

theorem test_ones (w i : ℕ) : (ones w).testBit i = decide (i < w) := by
  simp [ones, Nat.shiftLeft_eq]

theorem test_repeat (p seed k i : ℕ) :
    (repeatFrom p seed k).testBit i = true ↔
      ∃ j < 2^k, ∃ b, seed.testBit b = true ∧ i = p*j + b := by
  induction k generalizing i with
  | zero =>
    constructor
    · intro h
      exact ⟨0, by decide, i, h, by simp⟩
    · rintro ⟨j, hj, b, hb, hi⟩
      have : j = 0 := by simpa using hj
      simpa [repeatFrom, this, hi] using hb
  | succ k ih =>
    rw [repeatFrom]
    change ((repeatFrom p seed k ||| (repeatFrom p seed k <<< (p <<< k))).testBit i = true) ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Nat.shiftLeft_eq]
    constructor
    · rintro (h | h)
      · obtain ⟨j, hj, b, hb, hi⟩ := (ih i).mp h
        exact ⟨j, by rw [pow_succ]; omega, b, hb, hi⟩
      · have hge : p * 2^k ≤ i := by
          by_contra! hl
          simp [Nat.not_le_of_gt hl] at h
        simp only [hge] at h
        obtain ⟨j, hj, b, hb, hi⟩ := (ih _).mp h
        refine ⟨2^k+j, by rw [pow_succ]; omega, b, hb, ?_⟩
        rw [Nat.mul_add]
        omega
    · rintro ⟨j, hj, b, hb, hi⟩
      by_cases hl : j < 2^k
      · exact Or.inl ((ih i).mpr ⟨j, hl, b, hb, hi⟩)
      · have hJ : 2^k ≤ j := by omega
        have hge : p*2^k ≤ i := (Nat.mul_le_mul_left _ hJ).trans (hi ▸ Nat.le_add_right _ _)
        right
        simp only [hge]
        refine (ih _).mpr ⟨j-2^k, by rw [pow_succ] at hj; omega, b, hb, ?_⟩
        rw [Nat.mul_sub_left_distrib]
        have := Nat.mul_le_mul_left p hJ
        omega

theorem test_seed (p off k i : ℕ) :
    (repeatFrom p (1 <<< off) k).testBit i = true ↔
      ∃ j < 2^k, i = p*j + off := by
  rw [test_repeat]
  simp [Nat.shiftLeft_eq, Nat.testBit_two_pow]

theorem seed_progression {p off k w i : ℕ} (hp : 0 < p) (hi : i < w)
    (hsize : w ≤ p*2^k) :
    (repeatFrom p (1 <<< off) k).testBit i = true ↔ off ≤ i ∧ p ∣ i-off := by
  rw [test_seed]
  constructor
  · rintro ⟨j, hj, hi⟩
    exact ⟨by omega, ⟨j, by omega⟩⟩
  · rintro ⟨ho, j, hj⟩
    have hlt : p*j < p*2^k := by omega
    exact ⟨j, (Nat.mul_lt_mul_left hp).mp hlt, by omega⟩

theorem dvd_odd_iff {p i : ℕ} (hp : 1 < p) (hodd : p % 2 = 1) :
    p ∣ (2*i+1) ↔ i % p = p/2 := by
  have hp0 : 0 < p := by omega
  have hmod : (2*i+1) % p = (2*(i%p)+1) % p := by
    have he : i ≡ (i%p) [MOD p] := (Nat.mod_modEq i p).symm
    exact (he.mul_left 2).add (Nat.ModEq.refl 1)
  have hr : i%p < p := Nat.mod_lt _ hp0
  have h2 : 2*(i%p)+1 < 2*p := by omega
  rw [Nat.dvd_iff_mod_eq_zero, hmod]
  constructor
  · intro h
    by_cases hb : 2*(i%p)+1 < p
    · rw [Nat.mod_eq_of_lt hb] at h
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : p ≤ 2 * (i % p) + 1),
        Nat.mod_eq_of_lt (by omega : 2 * (i % p) + 1 - p < p)] at h
      omega
  · intro h
    rw [show 2*(i%p)+1 = p by omega, Nat.mod_self]

theorem phase_mod {lo p : ℕ} (hp : 1 < p) :
    (lo + (p+p/2-lo%p)%p) % p = p/2 := by
  have hp0 : 0 < p := by omega
  have hlo := Nat.mod_lt lo hp0
  have hh : p/2 < p := by omega
  have hEq : lo % p + (p + p / 2 - lo % p) = p+p/2 := by omega
  have he : (lo + (p+p/2-lo%p)%p) ≡ (lo % p + (p + p / 2 - lo % p)) [MOD p] :=
    (Nat.mod_modEq lo p).symm.add (Nat.mod_modEq _ _)
  simpa [Nat.ModEq, hEq, Nat.add_mod, Nat.mod_eq_of_lt hh] using he

theorem index_from_residue {lo i off p : ℕ} (hoff : off < p) :
    (lo+i)%p = (lo+off)%p ↔ off ≤ i ∧ p ∣ i-off := by
  have hiff : (lo+i)%p = (lo+off)%p ↔ i%p = off := by
    have h' (a : ℕ) : a ≡ off [MOD p] ↔ a%p = off := by simp [Nat.ModEq, Nat.mod_eq_of_lt hoff]
    exact ((Nat.ModEq.refl lo).add_iff_left).trans (h' i)
  rw [hiff]
  constructor
  · intro h
    have hmul := Nat.mod_add_div i p
    rw [h] at hmul
    exact ⟨by omega, ⟨i/p, by omega⟩⟩
  · rintro ⟨h, j, hj⟩
    have hi : i = off + p*j := by omega
    rw [hi, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hoff]

def markFull (lo p residue depth : ℕ) : ℕ :=
  repeatFrom p (Nat.shiftLeft 1 (Nat.mod (Nat.sub residue (Nat.mod lo p)) p)) depth

def markEdge (lo w p residue depth : ℕ) : ℕ :=
  let sq := p*p/2
  if Nat.ble (lo+w) sq then 0
  else if Nat.ble lo sq then repeatFrom p (Nat.shiftLeft 1 (sq-lo)) depth
    else markFull lo p residue depth

theorem square_odd_index {p : ℕ} (hodd : p % 2 = 1) :
    2*(p*p/2)+1 = p*p := by
  have hm : (p*p)%2 = 1 := by rw [Nat.mul_mod, hodd]
  omega

theorem test_full {lo w p k i : ℕ} (hp : 1 < p) (hodd : p%2 = 1)
    (hi : i < w) (hsize : w ≤ p*2^k) :
    (markFull lo p (p+p/2) k).testBit i = true ↔ p ∣ (2*(lo+i)+1) := by
  have hp0 : 0 < p := by omega
  have hoff := Nat.mod_lt (p+p/2-lo%p) hp0
  change (repeatFrom p (1 <<< ((p+p/2-lo%p)%p)) k).testBit i = true ↔ _
  rw [seed_progression hp0 hi hsize, dvd_odd_iff hp hodd]
  have hc := (index_from_residue (lo := lo) (i := i) hoff).symm
  rwa [phase_mod hp] at hc

theorem test_edge {lo w p k i : ℕ} (hp : 1 < p) (hodd : p%2 = 1)
    (hi : i < w) (hsize : w ≤ p*2^k) :
    (markEdge lo w p (p+p/2) k).testBit i = true ↔
      p*p/2 ≤ lo+i ∧ p ∣ (2*(lo+i)+1) := by
  unfold markEdge
  have hsq := square_odd_index hodd
  by_cases he : lo+w ≤ p*p/2
  · simp only [Nat.ble_eq, he, ↓reduceIte, Nat.zero_testBit, Bool.false_eq_true, false_iff]
    omega
  · simp only [Nat.ble_eq, he, ↓reduceIte]
    by_cases hb : lo ≤ p*p/2
    · simp only [hb, ↓reduceIte]
      change (repeatFrom p (1 <<< (p*p/2-lo)) k).testBit i = true ↔ _
      rw [seed_progression (by omega) hi hsize, dvd_odd_iff hp hodd]
      have hsqr : (p*p/2)%p = p/2 := (dvd_odd_iff hp hodd).mp (by rw [hsq]; exact dvd_mul_right p p)
      have ho : lo + (p*p/2-lo) = p*p/2 := by omega
      have hmodeq : (lo+i)%p = p/2 ↔ i ≡ (p*p/2-lo) [MOD p] := by
        have hR := (Nat.ModEq.refl lo).add_iff_left (c := i) (d := p*p/2-lo) (n := p)
        change (lo+i)%p = (lo+(p*p/2-lo))%p ↔ _ at hR
        rwa [ho, hsqr] at hR
      rw [hmodeq]
      constructor
      · rintro ⟨h, j, hj⟩
        refine ⟨by omega, ?_⟩
        have h' : i = p*p/2 - lo + p*j := by omega
        show i % p = (p*p/2-lo)%p
        rw [h', Nat.add_mul_mod_self_left]
      · rintro ⟨h, hmod⟩
        exact ⟨by omega, hmod.symm.dvd'⟩
    · simp only [hb, ↓reduceIte]
      rw [test_full hp hodd hi hsize]
      have h : p*p/2 ≤ lo+i := by omega
      simp [h]


inductive StrikeTree where
  | leaf (p residue depth : ℕ)
  | fork (left right : StrikeTree)

def StrikeTree.values : StrikeTree → List ℕ
  | .leaf p _ _ => [p]
  | .fork left right => left.values ++ right.values

def StrikeTree.valid (w lower upper : ℕ) : StrikeTree → Bool
  | .leaf p residue depth =>
    decide (1 < p ∧ p % 2 = 1 ∧ residue = p+p/2 ∧ w ≤ p*2^depth ∧ lower ≤ p*p/2 ∧ p*p/2 ≤ upper)
  | .fork left right => left.valid w lower upper && right.valid w lower upper

def StrikeTree.mark (lo w : ℕ) (full : Bool) : StrikeTree → ℕ
  | .leaf p r k => if full then markFull lo p r k else markEdge lo w p r k
  | .fork left right => Nat.lor (left.mark lo w full) (right.mark lo w full)

theorem StrikeTree.bounds {t : StrikeTree} {lo hi w p : ℕ} (hv : t.valid w lo hi = true)
    (hp : p ∈ t.values) : lo ≤ p*p/2 ∧ p*p/2 ≤ hi := by
  induction t with
  | leaf q r k =>
    simp only [StrikeTree.values, List.mem_singleton] at hp
    subst p
    have h := of_decide_eq_true hv
    exact h.2.2.2.2
  | fork left right ihl ihr =>
    simp only [StrikeTree.valid, Bool.and_eq_true] at hv
    simp only [StrikeTree.values, List.mem_append] at hp
    exact hp.elim (ihl hv.1) (ihr hv.2)

theorem StrikeTree.test_mark {t : StrikeTree} {w lower upper lo i : ℕ} {full : Bool}
    (hi : i < w) (hv : t.valid w lower upper = true) (hf : full = true → upper ≤ lo) :
    (t.mark lo w full).testBit i = true ↔
      ∃ p ∈ t.values, p*p/2 ≤ lo+i ∧ p ∣ (2*(lo+i)+1) := by
  induction t with
  | leaf p r k =>
    have h : 1 < p ∧ p%2 = 1 ∧ r = p+p/2 ∧ w ≤ p*2^k ∧ lower ≤ p*p/2 ∧ p*p/2 ≤ upper :=
      of_decide_eq_true hv
    obtain ⟨hp, ho, rfl, hs, _, hu⟩ := h
    cases full with
    | false =>
      change (markEdge lo w p (p+p/2) k).testBit i = true ↔ _
      rw [test_edge hp ho hi hs]
      simp [StrikeTree.values]
    | true =>
      change (markFull lo p (p+p/2) k).testBit i = true ↔ _
      rw [test_full hp ho hi hs]
      have hh := hu.trans ((hf rfl).trans (Nat.le_add_right lo i))
      simp [StrikeTree.values, hh]
  | fork left right ihl ihr =>
    simp only [StrikeTree.valid, Bool.and_eq_true] at hv
    change ((left.mark lo w full ||| right.mark lo w full).testBit i = true ↔ _)
    rw [Nat.testBit_or, Bool.or_eq_true, ihl hv.1, ihr hv.2]
    simp only [StrikeTree.values, List.mem_append]
    exact ⟨fun h => h.elim (fun ⟨p,hp,h⟩ => ⟨p,Or.inl hp,h⟩)
      (fun ⟨p,hp,h⟩ => ⟨p,Or.inr hp,h⟩),
      fun ⟨p,hp,h⟩ => hp.elim (fun hl => Or.inl ⟨p,hl,h⟩) (fun hr => Or.inr ⟨p,hr,h⟩)⟩

inductive Plan where
  | group (lower upper : ℕ) (tree : StrikeTree)
  | fork (left right : Plan)

def Plan.values : Plan → List ℕ
  | .group _ _ t => t.values
  | .fork left right => left.values ++ right.values

def Plan.valid (w : ℕ) : Plan → Bool
  | .group lower upper t => t.valid w lower upper
  | .fork left right => left.valid w && right.valid w

def Plan.mark (lo w : ℕ) : Plan → ℕ
  | .group lower upper t => if Nat.ble (lo+w) lower then 0 else t.mark lo w (Nat.ble upper lo)
  | .fork left right => Nat.lor (left.mark lo w) (right.mark lo w)

theorem Plan.test_mark {t : Plan} {lo w i : ℕ} (hi : i < w) (hv : t.valid w = true) :
    (t.mark lo w).testBit i = true ↔
      ∃ p ∈ t.values, p*p/2 ≤ lo+i ∧ p ∣ (2*(lo+i)+1) := by
  induction t with
  | group lower upper t =>
    change t.valid w lower upper = true at hv
    by_cases h : lo+w ≤ lower
    · simp only [Plan.mark, Nat.ble_eq, h, ↓reduceIte, Nat.zero_testBit, Bool.false_eq_true, false_iff]
      rintro ⟨p,hp,hl,_⟩
      have := (t.bounds hv hp).1
      omega
    · have hb : Nat.ble (lo+w) lower ≠ true := fun hh => h (Nat.ble_eq.mp hh)
      simp only [Plan.mark, if_neg hb, Plan.values]
      exact t.test_mark hi hv (fun hh => Nat.ble_eq.mp hh)
  | fork left right ihl ihr =>
    simp only [Plan.valid, Bool.and_eq_true] at hv
    change ((left.mark lo w ||| right.mark lo w).testBit i = true ↔ _)
    rw [Nat.testBit_or, Bool.or_eq_true, ihl hv.1, ihr hv.2]
    simp only [Plan.values, List.mem_append]
    exact ⟨fun h => h.elim (fun ⟨p,hp,h⟩ => ⟨p,Or.inl hp,h⟩)
      (fun ⟨p,hp,h⟩ => ⟨p,Or.inr hp,h⟩),
      fun ⟨p,hp,h⟩ => hp.elim (fun hl => Or.inl ⟨p,hl,h⟩) (fun hr => Or.inr ⟨p,hr,h⟩)⟩

def sieved (plan : Plan) (lo w : ℕ) : ℕ :=
  let mask := ones w
  Nat.xor mask (Nat.land mask (Nat.lor (if lo = 0 then 1 else 0) (plan.mark lo w)))

theorem test_sieved {plan : Plan} {lo w i : ℕ} (hi : i < w) (hv : plan.valid w = true) :
    (sieved plan lo w).testBit i = true ↔
      0 < lo+i ∧ ¬∃ p ∈ plan.values, p*p/2 ≤ lo+i ∧ p ∣ (2*(lo+i)+1) := by
  change ((ones w ^^^ (ones w &&& ((if lo = 0 then 1 else 0) ||| plan.mark lo w))).testBit i = true ↔ _)
  have hini : (if lo = 0 then (1 : ℕ) else 0).testBit i = decide (lo+i=0) := by
    by_cases hl : lo = 0
    · subst lo
      simpa [eq_comm] using @Nat.testBit_two_pow 0 i
    · simp [hl]
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or, test_ones, hini]
  have hmark := plan.test_mark (lo := lo) hi hv
  have hdec : decide (i < w) = true := decide_eq_true hi
  rw [hdec, ← hmark]
  by_cases h : lo+i = 0
  · simp [h]
  · have hp := Nat.pos_of_ne_zero h
    have hz : decide (lo+i = 0) = false := decide_eq_false h
    rw [hz]
    cases (plan.mark lo w).testBit i <;> simp [hp]

theorem sieved_bound {plan : Plan} {lo w : ℕ} : sieved plan lo w < 2^w := by
  by_contra! h
  obtain ⟨i, hi, hbit⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow h
  change (ones w ^^^ (ones w &&& ((if lo = 0 then 1 else 0) ||| plan.mark lo w))).testBit i = true at hbit
  simp [test_ones, Nat.not_lt.mpr hi] at hbit

theorem prime_iff_no_divisor {i cap : ℕ} (hbound : 2*i+1 < (cap+1)*(cap+1)) :
    (2*i+1).Prime ↔ 0 < i ∧ ¬∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≤ cap ∧
      p*p/2 ≤ i ∧ p ∣ (2*i+1) := by
  constructor
  · intro hp
    refine ⟨by have := hp.two_le; omega, ?_⟩
    rintro ⟨p, hpp, h2, hle, hsq, hd⟩
    have he := ((Nat.dvd_prime hp).mp hd).resolve_left hpp.ne_one
    have hh := hpp.two_le
    have hsq' : p*p ≤ 2*i+1 := by omega
    nlinarith
  · rintro ⟨hip, hnd⟩
    by_contra hn
    let p := (2*i+1).minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hd : p ∣ 2*i+1 := Nat.minFac_dvd _
    have hsq : p*p ≤ 2*i+1 := by
      simpa [p, pow_two] using Nat.minFac_sq_le_self (show 0 < 2*i+1 by omega) hn
    have hn2 : p ≠ 2 := by
      intro hh
      rw [hh, Nat.dvd_iff_mod_eq_zero] at hd
      omega
    have hle : p ≤ cap := by
      by_contra! h
      have := Nat.mul_le_mul (show cap+1 ≤ p by omega) (show cap+1 ≤ p by omega)
      omega
    exact hnd ⟨p,hp,hn2,hle,by omega,hd⟩

theorem test_sieved_prime_gen {plan : Plan} {lo w i cap : ℕ} (hi : i < w)
    (hbound : 2*(lo+i)+1 < (cap+1)*(cap+1)) (hv : plan.valid w = true)
    (hp : ∀ p, p ∈ plan.values ↔ p.Prime ∧ p ≠ 2 ∧ p ≤ cap) :
    (sieved plan lo w).testBit i = true ↔ (2*(lo+i)+1).Prime := by
  rw [test_sieved hi hv, prime_iff_no_divisor hbound]
  simp only [hp, and_assoc]

theorem test_sieved_prime {plan : Plan} {lo w i : ℕ} (hi : i < w)
    (hbound : lo+i < 735134400) (hv : plan.valid w = true)
    (hp : ∀ p, p ∈ plan.values ↔ p.Prime ∧ p ≠ 2 ∧ p ≤ 38344) :
    (sieved plan lo w).testBit i = true ↔ (2*(lo+i)+1).Prime :=
  test_sieved_prime_gen hi (by omega) hv hp

def StrikeTree.rosterBits : StrikeTree → ℕ
  | .leaf p _ _ => Nat.shiftLeft 1 (p/2)
  | .fork l r => Nat.lor l.rosterBits r.rosterBits

def Plan.rosterBits : Plan → ℕ
  | .group _ _ t => t.rosterBits
  | .fork l r => Nat.lor l.rosterBits r.rosterBits

theorem exists_mem_append {xs ys : List ℕ} {P : ℕ → Prop} :
    (∃ q ∈ xs ++ ys, P q) ↔ (∃ q ∈ xs, P q) ∨ ∃ q ∈ ys, P q := by
  simp only [List.mem_append]
  exact ⟨fun ⟨q,hq,h⟩ => hq.elim (fun hq' => Or.inl ⟨q,hq',h⟩)
    (fun hq' => Or.inr ⟨q,hq',h⟩),
    fun h => h.elim (fun ⟨q,hq,h⟩ => ⟨q,Or.inl hq,h⟩)
      (fun ⟨q,hq,h⟩ => ⟨q,Or.inr hq,h⟩)⟩

theorem StrikeTree.test_rosterBits (t : StrikeTree) (i : ℕ) :
    t.rosterBits.testBit i = true ↔ ∃ p ∈ t.values, p/2=i := by
  induction t with
  | leaf p r k =>
    change (1 <<< (p/2)).testBit i = true ↔ _
    simp [Nat.shiftLeft_eq, Nat.testBit_two_pow, StrikeTree.values]
  | fork l r ihl ihr =>
    change ((l.rosterBits ||| r.rosterBits).testBit i = true ↔ _)
    rw [Nat.testBit_or, Bool.or_eq_true, ihl, ihr, StrikeTree.values, exists_mem_append]

theorem Plan.test_rosterBits (t : Plan) (i : ℕ) :
    t.rosterBits.testBit i = true ↔ ∃ p ∈ t.values, p/2=i := by
  induction t with
  | group lo hi t => exact t.test_rosterBits i
  | fork l r ihl ihr =>
    change ((l.rosterBits ||| r.rosterBits).testBit i = true ↔ _)
    rw [Nat.testBit_or, Bool.or_eq_true, ihl, ihr, Plan.values, exists_mem_append]

end OMA.S_oeis_a228943.Sieve
namespace OMA.S_oeis_a228943.Sieve

open Finset

def laneMask (s k : ℕ) : ℕ := repeatFrom (2*s) (ones s) k

def stage (s k x : ℕ) : ℕ :=
  let m := laneMask s k
  Nat.add (Nat.land x m) (Nat.land (Nat.shiftRight x s) m)

def popStage : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | k+1, s, x => popStage k (2*s) (stage s k x)

def field (s j x : ℕ) : ℕ := (x >>> (s*j)) % 2^s

theorem field_pos {s j x : ℕ} : field s j x < 2^s := Nat.mod_lt _ (Nat.two_pow_pos _)

theorem test_laneMask {s k i : ℕ} (hs : 0 < s) :
    (laneMask s k).testBit i = true ↔ i/(2*s) < 2^k ∧ i%(2*s)<s := by
  rw [laneMask, test_repeat]
  simp only [test_ones, decide_eq_true_eq]
  have hss : 0 < 2*s := by omega
  constructor
  · rintro ⟨j,hj,b,hb,rfl⟩
    have hl : b < 2*s := by omega
    rw [Nat.add_comm (2*s*j),
      Nat.add_mul_div_left _ _ hss, Nat.div_eq_of_lt hl, Nat.zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl]
    exact ⟨hj,hb⟩
  · rintro ⟨hj,hb⟩
    exact ⟨i/(2*s),hj,i%(2*s),hb,(Nat.div_add_mod _ _).symm⟩

theorem laneMask_field {s k j : ℕ} (hs : 0 < s) (hj : j < 2^k) :
    field (2*s) j (laneMask s k) = ones s := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [field, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, test_ones]
  by_cases h : i < 2*s
  · have ha : (2*s*j+i)/(2*s) = j := by
      rw [Nat.add_comm (2*s*j), Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h, Nat.zero_add]
    have hb : (2*s*j+i)%(2*s) = i := by
      rw [Nat.add_comm (2*s*j), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
    apply Bool.eq_iff_iff.mpr
    simp [h, test_laneMask hs, ha, hb, hj]
  · simp [h, show ¬i<s by omega]

theorem mask_prefix_lt {m t x : ℕ} (ht : 0 < t) (hm : m.testBit (t-1) = false) :
    (x &&& m)%2^t < 2^(t-1) := by
  by_contra! h
  obtain ⟨i,hi,hbit⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow h
  rw [Nat.testBit_mod_two_pow, Nat.testBit_and] at hbit
  by_cases hlt : i < t
  · have he : i = t-1 := by omega
    simp [he, hm] at hbit
  · simp [hlt] at hbit

theorem stage_no_carry {s k j x : ℕ} (hs : 0 < s) :
    (x &&& laneMask s k)%2^(2*s*j) +
      ((x >>> s) &&& laneMask s k)%2^(2*s*j) < 2^(2*s*j) := by
  by_cases hj : j = 0
  · simp [hj, Nat.mod_one]
  · let t := 2*s*j
    have ht : 0 < t := Nat.mul_pos (by omega) (by omega)
    have he : t-1 = 2*s*(j-1) + (2*s-1) := by
      dsimp [t]
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      have := Nat.mul_le_mul_left (2*s) (show 1 ≤ j by omega)
      omega
    have hbit : (laneMask s k).testBit (t-1) = false := by
      apply Bool.eq_false_iff.mpr
      intro heq
      rw [test_laneMask hs, he, Nat.add_comm (2*s*(j-1)),
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 2*s-1 < 2*s)] at heq
      omega
    have ha := mask_prefix_lt (x := x) ht hbit
    have hb := mask_prefix_lt (x := x >>> s) ht hbit
    have hp : 2^t = 2^(t-1)*2 := by
      rw [← pow_succ, show t-1+1=t by omega]
    change (x &&& laneMask s k)%2^t + ((x >>> s) &&& laneMask s k)%2^t < 2^t
    omega

theorem low_ones (s x : ℕ) : x &&& ones s = x % 2^s := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, test_ones, Nat.testBit_mod_two_pow]
  by_cases h : i < s <;> simp [h]

theorem field_and (s j x y : ℕ) :
    field s j (x &&& y) = field s j x &&& field s j y := by
  simp only [field, Nat.shiftRight_and_distrib, Nat.and_mod_two_pow]

theorem masked_field {s k j : ℕ} (hs : 0 < s) (hj : j < 2^k) (x : ℕ) :
    field (2*s) j (x &&& laneMask s k) = field s (2*j) x := by
  rw [field_and, laneMask_field hs hj, low_ones]
  change ((x >>> (2*s*j)) % 2^(2*s)) % 2^s = (x >>> (s*(2*j))) % 2^s
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : s ≤ 2*s)),
    show 2*s*j=s*(2*j) by ring]

theorem shift_field (s j x : ℕ) :
    field s j (x >>> s) = field s (j+1) x := by
  unfold field
  rw [← Nat.shiftRight_add]
  congr 2
  ring

theorem field_stage {s k j x : ℕ} (hs : 0 < s) (hj : j < 2^k) :
    field (2*s) j (stage s k x) = field s (2*j) x + field s (2*j+1) x := by
  let a := x &&& laneMask s k
  let b := (x >>> s) &&& laneMask s k
  change ((a+b) >>> (2*s*j)) % 2^(2*s) = _
  rw [Nat.shiftRight_eq_div_pow, Nat.add_div_eq_of_add_mod_lt (stage_no_carry (k := k) (j := j) (x := x) hs)]
  rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow, Nat.add_mod]
  change (field (2*s) j a + field (2*s) j b)%2^(2*s) = _
  rw [masked_field hs hj, masked_field hs hj, shift_field]
  apply Nat.mod_eq_of_lt
  have h1 := field_pos (s := s) (j := 2*j) (x := x)
  have h2 := field_pos (s := s) (j := 2*j+1) (x := x)
  have hp : 2^s * 2 ≤ 2^(2*s) := by
    rw [show 2*s=s+s by omega, pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 1 ≤ s by omega))
  omega

theorem stage_bound {s k x : ℕ} (hs : 0 < s) (hx : x < 2^(s*2^(k+1))) :
    stage s k x < 2^((2*s)*2^k) := by
  have he : (2*s)*2^k = s*2^(k+1) := by rw [pow_succ]; ring
  have hmod := stage_no_carry (k := k) (j := 2^k) (x := x) hs
  let a := x &&& laneMask s k
  let b := (x >>> s) &&& laneMask s k
  have ha : a < 2^((2*s)*2^k) :=
    Nat.and_le_left.trans_lt (he ▸ hx)
  have hb : b < 2^((2*s)*2^k) := by
    have hsh : x >>> s ≤ x := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _
    exact Nat.and_le_left.trans_lt (hsh.trans_lt (he ▸ hx))
  simpa [stage, a, b, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hmod

theorem sum_pairs (n : ℕ) (f : ℕ → ℕ) :
    (∑ j ∈ range n, (f (2*j) + f (2*j+1))) = ∑ j ∈ range (2*n), f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, show 2*(n+1)=2*n+1+1 by omega, sum_range_succ, sum_range_succ]
    omega

theorem popStage_correct {s k x : ℕ} (hs : 0 < s) (hx : x < 2^(s*2^k)) :
    popStage k s x = ∑ j ∈ range (2^k), field s j x := by
  induction k generalizing s x with
  | zero => simp [popStage, field, Nat.mod_eq_of_lt (show x < 2^s by simpa using hx)]
  | succ k ih =>
    rw [popStage, ih (by omega) (stage_bound hs hx)]
    rw [← show 2*2^k = 2^(k+1) by rw [pow_succ, Nat.mul_comm], ← sum_pairs]
    apply sum_congr rfl
    intro j hj
    exact field_stage hs (mem_range.mp hj)

theorem field_one (j x : ℕ) : field 1 j x = (x.testBit j).toNat := by
  rw [field, Nat.one_mul, Nat.shiftRight_eq_div_pow, pow_one, Nat.testBit_eq_decide_div_mod_eq]
  have hmod := Nat.mod_lt (x/2^j) (by decide : 0<2)
  by_cases he : x/2^j%2 = 1 <;> simp [he] <;> omega

theorem pop_bits {k x : ℕ} (hx : x < 2^(2^k)) :
    popStage k 1 x = ∑ j ∈ range (2^k), (x.testBit j).toNat := by
  rw [popStage_correct (by decide : 0<1) (by simpa using hx)]
  exact sum_congr rfl (fun _ _ => field_one _ _)

end OMA.S_oeis_a228943.Sieve
namespace OMA.S_oeis_a228943.Sieve

open Finset

def width : ℕ := 1021020

def bitCount (x : ℕ) : ℕ := popStage 20 1 x

theorem bitCount_card {x : ℕ} (hx : x < 2^width) :
    bitCount x = ((range width).filter fun i => x.testBit i).card := by
  have hw : width ≤ 2^20 := by decide
  have hx' : x < 2^(2^20) := hx.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hw)
  rw [bitCount, pop_bits hx']
  calc
    _ = ∑ j ∈ range width, (x.testBit j).toNat := by
      symm
      apply sum_subset (range_mono hw)
      intro j _ hj
      have hb : width ≤ j := Nat.le_of_not_gt (mt mem_range.mpr hj)
      rw [Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hb))]
      rfl
    _ = _ := by
      have hb (i : ℕ) : (x.testBit i).toNat = if x.testBit i then 1 else 0 := by
        cases x.testBit i <;> rfl
      simp only [hb, sum_boole, Nat.cast_id]

-- Exchange adjacent lanes, doubling the lane width at each stage.
def swapLanes (s k x : ℕ) : ℕ :=
  let m := laneMask s k
  let y := Nat.shiftLeft x s
  Nat.lor (Nat.land (Nat.shiftRight x s) m) (Nat.xor y (Nat.land y m))

def mirror : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | k+1, s, x => mirror k (2*s) (swapLanes s k x)

theorem swap_bit {s k j i : ℕ} (hs : 0 < s) (hj : j < 2^k) (hi : i < 2*s) (x : ℕ) :
    (swapLanes s k x).testBit (2*s*j+i) =
      x.testBit (2*s*j + (if i < s then i+s else i-s)) := by
  have hm : (laneMask s k).testBit (2*s*j+i) = decide (i < s) := by
    apply Bool.eq_iff_iff.mpr
    rw [test_laneMask hs, Nat.add_comm (2*s*j), Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt hi, Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
    simp [hj]
  change (((x >>> s) &&& laneMask s k) ||| ((x <<< s) ^^^ ((x <<< s) &&& laneMask s k))).testBit _ = _
  rw [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_and, hm,
    Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
  by_cases h : i < s
  · simp [h, show s+(2*s*j+i) = 2*s*j+(i+s) by omega]
  · simp [h, show s ≤ 2*s*j+i by omega, show 2*s*j+i-s = 2*s*j+(i-s) by omega]

theorem mirror_bit {k s j i : ℕ} (hs : 0 < s) (hj : j < 2^k) (hi : i < s) (x : ℕ) :
    (mirror k s x).testBit (s*j+i) = x.testBit (s*(2^k-1-j)+i) := by
  induction k generalizing s j i x with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [mirror, this]
  | succ k ih =>
    rw [pow_succ] at hj ⊢
    let b := j/2
    have hb : b < 2^k := by unfold b; omega
    have ht : 2^k-1-b < 2^k := by omega
    rcases show j = 2*b ∨ j = 2*b+1 by unfold b; omega with h|h
    · rw [mirror, show s*j+i = 2*s*b+i by rw [h]; ring,
        ih (by omega) hb (by omega : i < 2*s), swap_bit hs ht (by omega : i < 2*s), if_pos hi,
        show 2^k*2-1-j = 2*(2^k-1-b)+1 by omega]
      congr 1
      ring
    · rw [mirror, show s*j+i = 2*s*b+(s+i) by rw [h]; ring,
        ih (by omega) hb (by omega : s+i < 2*s), swap_bit hs ht (by omega : s+i < 2*s),
        if_neg (by omega : ¬ s+i < s), Nat.add_sub_cancel_left,
        show 2^k*2-1-j = 2*(2^k-1-b) by omega]
      congr 1
      ring

def reflectBlock (x : ℕ) : ℕ := Nat.shiftRight (mirror 20 1 x) 27556

theorem reflect_bit {i : ℕ} (hi : i < width) (x : ℕ) :
    (reflectBlock x).testBit i = x.testBit (width-1-i) := by
  change (mirror 20 1 x >>> 27556).testBit i = _
  rw [Nat.testBit_shiftRight]
  have hw : width = 1021020 := rfl
  have ht : 2^20 = (1048576 : ℕ) := by decide
  have h := mirror_bit (k := 20) (s := 1) (j := 27556+i) (i := 0) (by decide)
    (by omega) (by decide) x
  simp only [one_mul, Nat.add_zero] at h
  rwa [show width-1-i = 2^20-1-(27556+i) by omega]

def highMask (x : ℕ) := Nat.land (reflectBlock x) (ones width)

theorem high_lt (x : ℕ) : highMask x < 2^width := by
  change reflectBlock x &&& ones width < _
  rw [low_ones]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem high_bit {i : ℕ} (hi : i < width) (x : ℕ) :
    (highMask x).testBit i = x.testBit (width-1-i) := by
  change (reflectBlock x &&& ones width).testBit i = _
  simp [Nat.testBit_and, test_ones, hi, reflect_bit hi]

abbrev pairs (s i : ℕ) : Prop := (2*i+1).Prime ∧ (4*s-(2*i+1)).Prime

noncomputable def piece (gap j : ℕ) : ℕ :=
  ((range width).filter fun i => pairs (width*gap) (width*(j-gap)+i)).card

theorem piece_eq {plan : Plan} {gap j r : ℕ}
    (hv : plan.valid width = true)
    (hp : ∀ p, p ∈ plan.values ↔ p.Prime ∧ p ≠ 2 ∧ p ≤ 38344)
    (hlo : gap ≤ j) (hhi : j < 2*gap) (hg : gap ≤ 180) (hr : r+j+1 = 3*gap) :
    piece gap j =
      bitCount (Nat.land (highMask (sieved plan (width*r) width)) (sieved plan (width*(j-gap)) width)) := by
  have hw : width = 1021020 := rfl
  change piece gap j = bitCount (highMask (sieved plan (width*r) width) &&& sieved plan (width*(j-gap)) width)
  rw [bitCount_card (Nat.and_le_left.trans_lt (high_lt _))]
  unfold piece
  apply congrArg Finset.card
  ext i
  simp only [mem_filter, mem_range]
  apply and_congr_right
  intro hi
  have hlbound : width*(j-gap)+i < 735134400 := by rw [hw] at hi ⊢; omega
  have hrbound : width*r+(width-1-i) < 735134400 := by rw [hw] at hi ⊢; omega
  have he : 4*(width*gap)-(2*(width*(j-gap)+i)+1) = 2*(width*r+(width-1-i))+1 := by
    rw [hw] at hi ⊢
    omega
  rw [Nat.testBit_and, Bool.and_eq_true, high_bit hi,
    test_sieved_prime (by omega : width-1-i < width) hrbound hv hp,
    test_sieved_prime hi hlbound hv hp, pairs, he, and_comm]

noncomputable def sumPieces (gap start : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => piece gap start + sumPieces gap (start+1) n

theorem sumPieces_add (gap start n m : ℕ) :
    sumPieces gap start (n+m) = sumPieces gap start n + sumPieces gap (start+n) m := by
  induction n generalizing start with
  | zero => simp [sumPieces]
  | succ n ih =>
    rw [show n+1+m = (n+m)+1 by omega]
    simp only [sumPieces, ih]
    rw [show start+1+n=start+(n+1) by omega, Nat.add_assoc]

theorem sumPieces_step {gap j k a b : ℕ}
    (ha : piece gap j = a) (hb : sumPieces gap (j+1) k = b) :
    sumPieces gap j (k+1) = a+b :=
  congrArg₂ Nat.add ha hb

theorem sumPieces_join {gap j m n a b : ℕ}
    (ha : sumPieces gap j m = a) (hb : sumPieces gap (j+m) n = b) :
    sumPieces gap j (m+n) = a+b :=
  (sumPieces_add gap j m n).trans (congrArg₂ Nat.add ha hb)

theorem sumPieces_range (gap start n : ℕ) :
    sumPieces gap start n = ∑ j ∈ range n, piece gap (start+j) := by
  induction n generalizing start with
  | zero => simp [sumPieces]
  | succ n ih =>
    rw [sumPieces_add gap start n 1, sum_range_succ, ih]
    simp [sumPieces]

theorem pairs_card (s : ℕ) (hs : 2 ≤ s) :
    ((range (4*s+1)).filter (fun p => p.Prime ∧ 2*p ≤ 4*s ∧ (4*s-p).Prime)).card =
      ((range s).filter (pairs s)).card := by
  refine card_bij' (fun p _ => p/2) (fun i _ => 2*i+1) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_range] at hp ⊢
    have hn2 : p ≠ 2 := by
      intro he
      rcases hp.2.2.2.eq_two_or_odd with h2 | ho <;> omega
    have ho := hp.2.1.eq_two_or_odd.resolve_left hn2
    have he : 2*(p/2)+1 = p := by omega
    exact ⟨by omega, by rw [pairs, he]; exact ⟨hp.2.1, hp.2.2.2⟩⟩
  · intro i hi
    simp only [mem_filter, mem_range] at hi ⊢
    exact ⟨by omega, hi.2.1, by omega, hi.2.2⟩
  · intro p hp
    simp only [mem_filter, mem_range] at hp
    have hn2 : p ≠ 2 := by
      intro he
      rcases hp.2.2.2.eq_two_or_odd with h2 | ho <;> omega
    have ho := hp.2.1.eq_two_or_odd.resolve_left hn2
    omega
  · intro i _
    omega

theorem pairs_pieces (gap : ℕ) :
    ((range (width*gap)).filter (pairs (width*gap))).card = sumPieces gap gap gap := by
  rw [sumPieces_range]
  let f (i : ℕ) : ℕ := if pairs (width*gap) i then 1 else 0
  change _ = ∑ j ∈ range gap, _
  have heach (j : ℕ) : piece gap (gap+j) = ∑ i ∈ range width, f (width*j+i) := by
    unfold piece
    rw [Nat.add_sub_cancel_left]
    exact natCast_card_filter (R := ℕ) _ _
  simp_rw [heach]
  rw [show ((range (width*gap)).filter (pairs (width*gap))).card = ∑ i ∈ range (width*gap), f i from
    natCast_card_filter (R := ℕ) _ _]
  change (∑ i ∈ range (width*gap), f i) = ∑ j ∈ range gap, ∑ i ∈ range width, f (width*j+i)
  rw [← sum_product (f := fun p : ℕ × ℕ => f (width*p.1+p.2))]
  refine sum_bij' (fun i _ => (i/width, i%width))
    (fun j _ => width*j.1+j.2) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_range, mem_product] at hi ⊢
    constructor
    · exact (Nat.div_lt_iff_lt_mul (by decide : 0<width)).mpr (by simpa [Nat.mul_comm] using hi)
    · exact Nat.mod_lt _ (by decide)
  · intro j hj
    simp only [mem_range, mem_product] at hj ⊢
    have h1 : width*(j.1+1) ≤ width*gap := Nat.mul_le_mul_left _ hj.1
    rw [Nat.mul_succ] at h1
    omega
  · intro i _
    exact Nat.div_add_mod _ _
  · intro j hj
    simp only [mem_product, mem_range] at hj
    apply Prod.ext
    · rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hj.2, Nat.zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj.2]
  · intro i _
    rw [Nat.div_add_mod]

end OMA.S_oeis_a228943.Sieve

namespace OMA.S_oeis_a228943.Sieve
open StrikeTree (leaf fork)
def group0 : Plan :=
  Plan.group 4 48984
    (fork (fork (fork (fork (fork (fork (leaf 3 4 19) (leaf 5 7 18)) (fork (leaf 7 10 18) (leaf 11 16 17))) (fork (fork (leaf 13 19 17) (leaf 17 25 16)) (fork (leaf 19 28 16) (leaf 23 34 16)))) (fork (fork (fork (leaf 29 43 16) (leaf 31 46 16)) (fork (leaf 37 55 15) (leaf 41 61 15))) (fork (fork (leaf 43 64 15) (leaf 47 70 15)) (fork (leaf 53 79 15) (leaf 59 88 15))))) (fork (fork (fork (fork (leaf 61 91 15) (leaf 67 100 14)) (fork (leaf 71 106 14) (leaf 73 109 14))) (fork (fork (leaf 79 118 14) (leaf 83 124 14)) (fork (leaf 89 133 14) (leaf 97 145 14)))) (fork (fork (fork (leaf 101 151 14) (leaf 103 154 14)) (fork (leaf 107 160 14) (leaf 109 163 14))) (fork (fork (leaf 113 169 14) (leaf 127 190 13)) (fork (leaf 131 196 13) (leaf 137 205 13)))))) (fork (fork (fork (fork (fork (leaf 139 208 13) (leaf 149 223 13)) (fork (leaf 151 226 13) (leaf 157 235 13))) (fork (fork (leaf 163 244 13) (leaf 167 250 13)) (fork (leaf 173 259 13) (leaf 179 268 13)))) (fork (fork (fork (leaf 181 271 13) (leaf 191 286 13)) (fork (leaf 193 289 13) (leaf 197 295 13))) (fork (fork (leaf 199 298 13) (leaf 211 316 13)) (fork (leaf 223 334 13) (leaf 227 340 13))))) (fork (fork (fork (fork (leaf 229 343 13) (leaf 233 349 13)) (fork (leaf 239 358 13) (leaf 241 361 13))) (fork (fork (leaf 251 376 12) (leaf 257 385 12)) (fork (leaf 263 394 12) (leaf 269 403 12)))) (fork (fork (fork (leaf 271 406 12) (leaf 277 415 12)) (fork (leaf 281 421 12) (leaf 283 424 12))) (fork (fork (leaf 293 439 12) (leaf 307 460 12)) (fork (leaf 311 466 12) (leaf 313 469 12)))))))

def group1 : Plan :=
  Plan.group 50244 264264
    (fork (fork (fork (fork (fork (fork (leaf 317 475 12) (leaf 331 496 12)) (fork (leaf 337 505 12) (leaf 347 520 12))) (fork (fork (leaf 349 523 12) (leaf 353 529 12)) (fork (leaf 359 538 12) (leaf 367 550 12)))) (fork (fork (fork (leaf 373 559 12) (leaf 379 568 12)) (fork (leaf 383 574 12) (leaf 389 583 12))) (fork (fork (leaf 397 595 12) (leaf 401 601 12)) (fork (leaf 409 613 12) (leaf 419 628 12))))) (fork (fork (fork (fork (leaf 421 631 12) (leaf 431 646 12)) (fork (leaf 433 649 12) (leaf 439 658 12))) (fork (fork (leaf 443 664 12) (leaf 449 673 12)) (fork (leaf 457 685 12) (leaf 461 691 12)))) (fork (fork (fork (leaf 463 694 12) (leaf 467 700 12)) (fork (leaf 479 718 12) (leaf 487 730 12))) (fork (fork (leaf 491 736 12) (leaf 499 748 11)) (fork (leaf 503 754 11) (leaf 509 763 11)))))) (fork (fork (fork (fork (fork (leaf 521 781 11) (leaf 523 784 11)) (fork (leaf 541 811 11) (leaf 547 820 11))) (fork (fork (leaf 557 835 11) (leaf 563 844 11)) (fork (leaf 569 853 11) (leaf 571 856 11)))) (fork (fork (fork (leaf 577 865 11) (leaf 587 880 11)) (fork (leaf 593 889 11) (leaf 599 898 11))) (fork (fork (leaf 601 901 11) (leaf 607 910 11)) (fork (leaf 613 919 11) (leaf 617 925 11))))) (fork (fork (fork (fork (leaf 619 928 11) (leaf 631 946 11)) (fork (leaf 641 961 11) (leaf 643 964 11))) (fork (fork (leaf 647 970 11) (leaf 653 979 11)) (fork (leaf 659 988 11) (leaf 661 991 11)))) (fork (fork (fork (leaf 673 1009 11) (leaf 677 1015 11)) (fork (leaf 683 1024 11) (leaf 691 1036 11))) (fork (fork (leaf 701 1051 11) (leaf 709 1063 11)) (fork (leaf 719 1078 11) (leaf 727 1090 11)))))))

def group2 : Plan :=
  Plan.group 268644 685620
    (fork (fork (fork (fork (fork (fork (leaf 733 1099 11) (leaf 739 1108 11)) (fork (leaf 743 1114 11) (leaf 751 1126 11))) (fork (fork (leaf 757 1135 11) (leaf 761 1141 11)) (fork (leaf 769 1153 11) (leaf 773 1159 11)))) (fork (fork (fork (leaf 787 1180 11) (leaf 797 1195 11)) (fork (leaf 809 1213 11) (leaf 811 1216 11))) (fork (fork (leaf 821 1231 11) (leaf 823 1234 11)) (fork (leaf 827 1240 11) (leaf 829 1243 11))))) (fork (fork (fork (fork (leaf 839 1258 11) (leaf 853 1279 11)) (fork (leaf 857 1285 11) (leaf 859 1288 11))) (fork (fork (leaf 863 1294 11) (leaf 877 1315 11)) (fork (leaf 881 1321 11) (leaf 883 1324 11)))) (fork (fork (fork (leaf 887 1330 11) (leaf 907 1360 11)) (fork (leaf 911 1366 11) (leaf 919 1378 11))) (fork (fork (leaf 929 1393 11) (leaf 937 1405 11)) (fork (leaf 941 1411 11) (leaf 947 1420 11)))))) (fork (fork (fork (fork (fork (leaf 953 1429 11) (leaf 967 1450 11)) (fork (leaf 971 1456 11) (leaf 977 1465 11))) (fork (fork (leaf 983 1474 11) (leaf 991 1486 11)) (fork (leaf 997 1495 11) (leaf 1009 1513 10)))) (fork (fork (fork (leaf 1013 1519 10) (leaf 1019 1528 10)) (fork (leaf 1021 1531 10) (leaf 1031 1546 10))) (fork (fork (leaf 1033 1549 10) (leaf 1039 1558 10)) (fork (leaf 1049 1573 10) (leaf 1051 1576 10))))) (fork (fork (fork (fork (leaf 1061 1591 10) (leaf 1063 1594 10)) (fork (leaf 1069 1603 10) (leaf 1087 1630 10))) (fork (fork (leaf 1091 1636 10) (leaf 1093 1639 10)) (fork (leaf 1097 1645 10) (leaf 1103 1654 10)))) (fork (fork (fork (leaf 1109 1663 10) (leaf 1117 1675 10)) (fork (leaf 1123 1684 10) (leaf 1129 1693 10))) (fork (fork (leaf 1151 1726 10) (leaf 1153 1729 10)) (fork (leaf 1163 1744 10) (leaf 1171 1756 10)))))))

def group3 : Plan :=
  Plan.group 697380 1313820
    (fork (fork (fork (fork (fork (fork (leaf 1181 1771 10) (leaf 1187 1780 10)) (fork (leaf 1193 1789 10) (leaf 1201 1801 10))) (fork (fork (leaf 1213 1819 10) (leaf 1217 1825 10)) (fork (leaf 1223 1834 10) (leaf 1229 1843 10)))) (fork (fork (fork (leaf 1231 1846 10) (leaf 1237 1855 10)) (fork (leaf 1249 1873 10) (leaf 1259 1888 10))) (fork (fork (leaf 1277 1915 10) (leaf 1279 1918 10)) (fork (leaf 1283 1924 10) (leaf 1289 1933 10))))) (fork (fork (fork (fork (leaf 1291 1936 10) (leaf 1297 1945 10)) (fork (leaf 1301 1951 10) (leaf 1303 1954 10))) (fork (fork (leaf 1307 1960 10) (leaf 1319 1978 10)) (fork (leaf 1321 1981 10) (leaf 1327 1990 10)))) (fork (fork (fork (leaf 1361 2041 10) (leaf 1367 2050 10)) (fork (leaf 1373 2059 10) (leaf 1381 2071 10))) (fork (fork (leaf 1399 2098 10) (leaf 1409 2113 10)) (fork (leaf 1423 2134 10) (leaf 1427 2140 10)))))) (fork (fork (fork (fork (fork (leaf 1429 2143 10) (leaf 1433 2149 10)) (fork (leaf 1439 2158 10) (leaf 1447 2170 10))) (fork (fork (leaf 1451 2176 10) (leaf 1453 2179 10)) (fork (leaf 1459 2188 10) (leaf 1471 2206 10)))) (fork (fork (fork (leaf 1481 2221 10) (leaf 1483 2224 10)) (fork (leaf 1487 2230 10) (leaf 1489 2233 10))) (fork (fork (leaf 1493 2239 10) (leaf 1499 2248 10)) (fork (leaf 1511 2266 10) (leaf 1523 2284 10))))) (fork (fork (fork (fork (leaf 1531 2296 10) (leaf 1543 2314 10)) (fork (leaf 1549 2323 10) (leaf 1553 2329 10))) (fork (fork (leaf 1559 2338 10) (leaf 1567 2350 10)) (fork (leaf 1571 2356 10) (leaf 1579 2368 10)))) (fork (fork (fork (leaf 1583 2374 10) (leaf 1597 2395 10)) (fork (leaf 1601 2401 10) (leaf 1607 2410 10))) (fork (fork (leaf 1609 2413 10) (leaf 1613 2419 10)) (fork (leaf 1619 2428 10) (leaf 1621 2431 10)))))))

def group4 : Plan :=
  Plan.group 1323564 2270580
    (fork (fork (fork (fork (fork (fork (leaf 1627 2440 10) (leaf 1637 2455 10)) (fork (leaf 1657 2485 10) (leaf 1663 2494 10))) (fork (fork (leaf 1667 2500 10) (leaf 1669 2503 10)) (fork (leaf 1693 2539 10) (leaf 1697 2545 10)))) (fork (fork (fork (leaf 1699 2548 10) (leaf 1709 2563 10)) (fork (leaf 1721 2581 10) (leaf 1723 2584 10))) (fork (fork (leaf 1733 2599 10) (leaf 1741 2611 10)) (fork (leaf 1747 2620 10) (leaf 1753 2629 10))))) (fork (fork (fork (fork (leaf 1759 2638 10) (leaf 1777 2665 10)) (fork (leaf 1783 2674 10) (leaf 1787 2680 10))) (fork (fork (leaf 1789 2683 10) (leaf 1801 2701 10)) (fork (leaf 1811 2716 10) (leaf 1823 2734 10)))) (fork (fork (fork (leaf 1831 2746 10) (leaf 1847 2770 10)) (fork (leaf 1861 2791 10) (leaf 1867 2800 10))) (fork (fork (leaf 1871 2806 10) (leaf 1873 2809 10)) (fork (leaf 1877 2815 10) (leaf 1879 2818 10)))))) (fork (fork (fork (fork (fork (leaf 1889 2833 10) (leaf 1901 2851 10)) (fork (leaf 1907 2860 10) (leaf 1913 2869 10))) (fork (fork (leaf 1931 2896 10) (leaf 1933 2899 10)) (fork (leaf 1949 2923 10) (leaf 1951 2926 10)))) (fork (fork (fork (leaf 1973 2959 10) (leaf 1979 2968 10)) (fork (leaf 1987 2980 10) (leaf 1993 2989 10))) (fork (fork (leaf 1997 2995 9) (leaf 1999 2998 9)) (fork (leaf 2003 3004 9) (leaf 2011 3016 9))))) (fork (fork (fork (fork (leaf 2017 3025 9) (leaf 2027 3040 9)) (fork (leaf 2029 3043 9) (leaf 2039 3058 9))) (fork (fork (leaf 2053 3079 9) (leaf 2063 3094 9)) (fork (leaf 2069 3103 9) (leaf 2081 3121 9)))) (fork (fork (fork (leaf 2083 3124 9) (leaf 2087 3130 9)) (fork (leaf 2089 3133 9) (leaf 2099 3148 9))) (fork (fork (leaf 2111 3166 9) (leaf 2113 3169 9)) (fork (leaf 2129 3193 9) (leaf 2131 3196 9)))))))

def group5 : Plan :=
  Plan.group 2283384 3535140
    (fork (fork (fork (fork (fork (fork (leaf 2137 3205 9) (leaf 2141 3211 9)) (fork (leaf 2143 3214 9) (leaf 2153 3229 9))) (fork (fork (leaf 2161 3241 9) (leaf 2179 3268 9)) (fork (leaf 2203 3304 9) (leaf 2207 3310 9)))) (fork (fork (fork (leaf 2213 3319 9) (leaf 2221 3331 9)) (fork (leaf 2237 3355 9) (leaf 2239 3358 9))) (fork (fork (leaf 2243 3364 9) (leaf 2251 3376 9)) (fork (leaf 2267 3400 9) (leaf 2269 3403 9))))) (fork (fork (fork (fork (leaf 2273 3409 9) (leaf 2281 3421 9)) (fork (leaf 2287 3430 9) (leaf 2293 3439 9))) (fork (fork (leaf 2297 3445 9) (leaf 2309 3463 9)) (fork (leaf 2311 3466 9) (leaf 2333 3499 9)))) (fork (fork (fork (leaf 2339 3508 9) (leaf 2341 3511 9)) (fork (leaf 2347 3520 9) (leaf 2351 3526 9))) (fork (fork (leaf 2357 3535 9) (leaf 2371 3556 9)) (fork (leaf 2377 3565 9) (leaf 2381 3571 9)))))) (fork (fork (fork (fork (fork (leaf 2383 3574 9) (leaf 2389 3583 9)) (fork (leaf 2393 3589 9) (leaf 2399 3598 9))) (fork (fork (leaf 2411 3616 9) (leaf 2417 3625 9)) (fork (leaf 2423 3634 9) (leaf 2437 3655 9)))) (fork (fork (fork (leaf 2441 3661 9) (leaf 2447 3670 9)) (fork (leaf 2459 3688 9) (leaf 2467 3700 9))) (fork (fork (leaf 2473 3709 9) (leaf 2477 3715 9)) (fork (leaf 2503 3754 9) (leaf 2521 3781 9))))) (fork (fork (fork (fork (leaf 2531 3796 9) (leaf 2539 3808 9)) (fork (leaf 2543 3814 9) (leaf 2549 3823 9))) (fork (fork (leaf 2551 3826 9) (leaf 2557 3835 9)) (fork (leaf 2579 3868 9) (leaf 2591 3886 9)))) (fork (fork (fork (leaf 2593 3889 9) (leaf 2609 3913 9)) (fork (leaf 2617 3925 9) (leaf 2621 3931 9))) (fork (fork (leaf 2633 3949 9) (leaf 2647 3970 9)) (fork (leaf 2657 3985 9) (leaf 2659 3988 9)))))))

def group6 : Plan :=
  Plan.group 3545784 5021280
    (fork (fork (fork (fork (fork (fork (leaf 2663 3994 9) (leaf 2671 4006 9)) (fork (leaf 2677 4015 9) (leaf 2683 4024 9))) (fork (fork (leaf 2687 4030 9) (leaf 2689 4033 9)) (fork (leaf 2693 4039 9) (leaf 2699 4048 9)))) (fork (fork (fork (leaf 2707 4060 9) (leaf 2711 4066 9)) (fork (leaf 2713 4069 9) (leaf 2719 4078 9))) (fork (fork (leaf 2729 4093 9) (leaf 2731 4096 9)) (fork (leaf 2741 4111 9) (leaf 2749 4123 9))))) (fork (fork (fork (fork (leaf 2753 4129 9) (leaf 2767 4150 9)) (fork (leaf 2777 4165 9) (leaf 2789 4183 9))) (fork (fork (leaf 2791 4186 9) (leaf 2797 4195 9)) (fork (leaf 2801 4201 9) (leaf 2803 4204 9)))) (fork (fork (fork (leaf 2819 4228 9) (leaf 2833 4249 9)) (fork (leaf 2837 4255 9) (leaf 2843 4264 9))) (fork (fork (leaf 2851 4276 9) (leaf 2857 4285 9)) (fork (leaf 2861 4291 9) (leaf 2879 4318 9)))))) (fork (fork (fork (fork (fork (leaf 2887 4330 9) (leaf 2897 4345 9)) (fork (leaf 2903 4354 9) (leaf 2909 4363 9))) (fork (fork (leaf 2917 4375 9) (leaf 2927 4390 9)) (fork (leaf 2939 4408 9) (leaf 2953 4429 9)))) (fork (fork (fork (leaf 2957 4435 9) (leaf 2963 4444 9)) (fork (leaf 2969 4453 9) (leaf 2971 4456 9))) (fork (fork (leaf 2999 4498 9) (leaf 3001 4501 9)) (fork (leaf 3011 4516 9) (leaf 3019 4528 9))))) (fork (fork (fork (fork (leaf 3023 4534 9) (leaf 3037 4555 9)) (fork (leaf 3041 4561 9) (leaf 3049 4573 9))) (fork (fork (leaf 3061 4591 9) (leaf 3067 4600 9)) (fork (leaf 3079 4618 9) (leaf 3083 4624 9)))) (fork (fork (fork (leaf 3089 4633 9) (leaf 3109 4663 9)) (fork (leaf 3119 4678 9) (leaf 3121 4681 9))) (fork (fork (leaf 3137 4705 9) (leaf 3163 4744 9)) (fork (leaf 3167 4750 9) (leaf 3169 4753 9)))))))

def group7 : Plan :=
  Plan.group 5059380 6745464
    (fork (fork (fork (fork (fork (fork (leaf 3181 4771 9) (leaf 3187 4780 9)) (fork (leaf 3191 4786 9) (leaf 3203 4804 9))) (fork (fork (leaf 3209 4813 9) (leaf 3217 4825 9)) (fork (leaf 3221 4831 9) (leaf 3229 4843 9)))) (fork (fork (fork (leaf 3251 4876 9) (leaf 3253 4879 9)) (fork (leaf 3257 4885 9) (leaf 3259 4888 9))) (fork (fork (leaf 3271 4906 9) (leaf 3299 4948 9)) (fork (leaf 3301 4951 9) (leaf 3307 4960 9))))) (fork (fork (fork (fork (leaf 3313 4969 9) (leaf 3319 4978 9)) (fork (leaf 3323 4984 9) (leaf 3329 4993 9))) (fork (fork (leaf 3331 4996 9) (leaf 3343 5014 9)) (fork (leaf 3347 5020 9) (leaf 3359 5038 9)))) (fork (fork (fork (leaf 3361 5041 9) (leaf 3371 5056 9)) (fork (leaf 3373 5059 9) (leaf 3389 5083 9))) (fork (fork (leaf 3391 5086 9) (leaf 3407 5110 9)) (fork (leaf 3413 5119 9) (leaf 3433 5149 9)))))) (fork (fork (fork (fork (fork (leaf 3449 5173 9) (leaf 3457 5185 9)) (fork (leaf 3461 5191 9) (leaf 3463 5194 9))) (fork (fork (leaf 3467 5200 9) (leaf 3469 5203 9)) (fork (leaf 3491 5236 9) (leaf 3499 5248 9)))) (fork (fork (fork (leaf 3511 5266 9) (leaf 3517 5275 9)) (fork (leaf 3527 5290 9) (leaf 3529 5293 9))) (fork (fork (leaf 3533 5299 9) (leaf 3539 5308 9)) (fork (leaf 3541 5311 9) (leaf 3547 5320 9))))) (fork (fork (fork (fork (leaf 3557 5335 9) (leaf 3559 5338 9)) (fork (leaf 3571 5356 9) (leaf 3581 5371 9))) (fork (fork (leaf 3583 5374 9) (leaf 3593 5389 9)) (fork (leaf 3607 5410 9) (leaf 3613 5419 9)))) (fork (fork (fork (leaf 3617 5425 9) (leaf 3623 5434 9)) (fork (leaf 3631 5446 9) (leaf 3637 5455 9))) (fork (fork (leaf 3643 5464 9) (leaf 3659 5488 9)) (fork (leaf 3671 5506 9) (leaf 3673 5509 9)))))))

def group8 : Plan :=
  Plan.group 6760164 8891544
    (fork (fork (fork (fork (fork (fork (leaf 3677 5515 9) (leaf 3691 5536 9)) (fork (leaf 3697 5545 9) (leaf 3701 5551 9))) (fork (fork (leaf 3709 5563 9) (leaf 3719 5578 9)) (fork (leaf 3727 5590 9) (leaf 3733 5599 9)))) (fork (fork (fork (leaf 3739 5608 9) (leaf 3761 5641 9)) (fork (leaf 3767 5650 9) (leaf 3769 5653 9))) (fork (fork (leaf 3779 5668 9) (leaf 3793 5689 9)) (fork (leaf 3797 5695 9) (leaf 3803 5704 9))))) (fork (fork (fork (fork (leaf 3821 5731 9) (leaf 3823 5734 9)) (fork (leaf 3833 5749 9) (leaf 3847 5770 9))) (fork (fork (leaf 3851 5776 9) (leaf 3853 5779 9)) (fork (leaf 3863 5794 9) (leaf 3877 5815 9)))) (fork (fork (fork (leaf 3881 5821 9) (leaf 3889 5833 9)) (fork (leaf 3907 5860 9) (leaf 3911 5866 9))) (fork (fork (leaf 3917 5875 9) (leaf 3919 5878 9)) (fork (leaf 3923 5884 9) (leaf 3929 5893 9)))))) (fork (fork (fork (fork (fork (leaf 3931 5896 9) (leaf 3943 5914 9)) (fork (leaf 3947 5920 9) (leaf 3967 5950 9))) (fork (fork (leaf 3989 5983 8) (leaf 4001 6001 8)) (fork (leaf 4003 6004 8) (leaf 4007 6010 8)))) (fork (fork (fork (leaf 4013 6019 8) (leaf 4019 6028 8)) (fork (leaf 4021 6031 8) (leaf 4027 6040 8))) (fork (fork (leaf 4049 6073 8) (leaf 4051 6076 8)) (fork (leaf 4057 6085 8) (leaf 4073 6109 8))))) (fork (fork (fork (fork (leaf 4079 6118 8) (leaf 4091 6136 8)) (fork (leaf 4093 6139 8) (leaf 4099 6148 8))) (fork (fork (leaf 4111 6166 8) (leaf 4127 6190 8)) (fork (leaf 4129 6193 8) (leaf 4133 6199 8)))) (fork (fork (fork (leaf 4139 6208 8) (leaf 4153 6229 8)) (fork (leaf 4157 6235 8) (leaf 4159 6238 8))) (fork (fork (leaf 4177 6265 8) (leaf 4201 6301 8)) (fork (leaf 4211 6316 8) (leaf 4217 6325 8)))))))

def group9 : Plan :=
  Plan.group 8899980 11324040
    (fork (fork (fork (fork (fork (fork (leaf 4219 6328 8) (leaf 4229 6343 8)) (fork (leaf 4231 6346 8) (leaf 4241 6361 8))) (fork (fork (leaf 4243 6364 8) (leaf 4253 6379 8)) (fork (leaf 4259 6388 8) (leaf 4261 6391 8)))) (fork (fork (fork (leaf 4271 6406 8) (leaf 4273 6409 8)) (fork (leaf 4283 6424 8) (leaf 4289 6433 8))) (fork (fork (leaf 4297 6445 8) (leaf 4327 6490 8)) (fork (leaf 4337 6505 8) (leaf 4339 6508 8))))) (fork (fork (fork (fork (leaf 4349 6523 8) (leaf 4357 6535 8)) (fork (leaf 4363 6544 8) (leaf 4373 6559 8))) (fork (fork (leaf 4391 6586 8) (leaf 4397 6595 8)) (fork (leaf 4409 6613 8) (leaf 4421 6631 8)))) (fork (fork (fork (leaf 4423 6634 8) (leaf 4441 6661 8)) (fork (leaf 4447 6670 8) (leaf 4451 6676 8))) (fork (fork (leaf 4457 6685 8) (leaf 4463 6694 8)) (fork (leaf 4481 6721 8) (leaf 4483 6724 8)))))) (fork (fork (fork (fork (fork (leaf 4493 6739 8) (leaf 4507 6760 8)) (fork (leaf 4513 6769 8) (leaf 4517 6775 8))) (fork (fork (leaf 4519 6778 8) (leaf 4523 6784 8)) (fork (leaf 4547 6820 8) (leaf 4549 6823 8)))) (fork (fork (fork (leaf 4561 6841 8) (leaf 4567 6850 8)) (fork (leaf 4583 6874 8) (leaf 4591 6886 8))) (fork (fork (leaf 4597 6895 8) (leaf 4603 6904 8)) (fork (leaf 4621 6931 8) (leaf 4637 6955 8))))) (fork (fork (fork (fork (leaf 4639 6958 8) (leaf 4643 6964 8)) (fork (leaf 4649 6973 8) (leaf 4651 6976 8))) (fork (fork (leaf 4657 6985 8) (leaf 4663 6994 8)) (fork (leaf 4673 7009 8) (leaf 4679 7018 8)))) (fork (fork (fork (leaf 4691 7036 8) (leaf 4703 7054 8)) (fork (leaf 4721 7081 8) (leaf 4723 7084 8))) (fork (fork (leaf 4729 7093 8) (leaf 4733 7099 8)) (fork (leaf 4751 7126 8) (leaf 4759 7138 8)))))))

def group10 : Plan :=
  Plan.group 11438544 14167164
    (fork (fork (fork (fork (fork (fork (leaf 4783 7174 8) (leaf 4787 7180 8)) (fork (leaf 4789 7183 8) (leaf 4793 7189 8))) (fork (fork (leaf 4799 7198 8) (leaf 4801 7201 8)) (fork (leaf 4813 7219 8) (leaf 4817 7225 8)))) (fork (fork (fork (leaf 4831 7246 8) (leaf 4861 7291 8)) (fork (leaf 4871 7306 8) (leaf 4877 7315 8))) (fork (fork (leaf 4889 7333 8) (leaf 4903 7354 8)) (fork (leaf 4909 7363 8) (leaf 4919 7378 8))))) (fork (fork (fork (fork (leaf 4931 7396 8) (leaf 4933 7399 8)) (fork (leaf 4937 7405 8) (leaf 4943 7414 8))) (fork (fork (leaf 4951 7426 8) (leaf 4957 7435 8)) (fork (leaf 4967 7450 8) (leaf 4969 7453 8)))) (fork (fork (fork (leaf 4973 7459 8) (leaf 4987 7480 8)) (fork (leaf 4993 7489 8) (leaf 4999 7498 8))) (fork (fork (leaf 5003 7504 8) (leaf 5009 7513 8)) (fork (leaf 5011 7516 8) (leaf 5021 7531 8)))))) (fork (fork (fork (fork (fork (leaf 5023 7534 8) (leaf 5039 7558 8)) (fork (leaf 5051 7576 8) (leaf 5059 7588 8))) (fork (fork (leaf 5077 7615 8) (leaf 5081 7621 8)) (fork (leaf 5087 7630 8) (leaf 5099 7648 8)))) (fork (fork (fork (leaf 5101 7651 8) (leaf 5107 7660 8)) (fork (leaf 5113 7669 8) (leaf 5119 7678 8))) (fork (fork (leaf 5147 7720 8) (leaf 5153 7729 8)) (fork (leaf 5167 7750 8) (leaf 5171 7756 8))))) (fork (fork (fork (fork (leaf 5179 7768 8) (leaf 5189 7783 8)) (fork (leaf 5197 7795 8) (leaf 5209 7813 8))) (fork (fork (leaf 5227 7840 8) (leaf 5231 7846 8)) (fork (leaf 5233 7849 8) (leaf 5237 7855 8)))) (fork (fork (fork (leaf 5261 7891 8) (leaf 5273 7909 8)) (fork (leaf 5279 7918 8) (leaf 5281 7921 8))) (fork (fork (leaf 5297 7945 8) (leaf 5303 7954 8)) (fork (leaf 5309 7963 8) (leaf 5323 7984 8)))))))

def group11 : Plan :=
  Plan.group 14220444 17117100
    (fork (fork (fork (fork (fork (fork (leaf 5333 7999 8) (leaf 5347 8020 8)) (fork (leaf 5351 8026 8) (leaf 5381 8071 8))) (fork (fork (leaf 5387 8080 8) (leaf 5393 8089 8)) (fork (leaf 5399 8098 8) (leaf 5407 8110 8)))) (fork (fork (fork (leaf 5413 8119 8) (leaf 5417 8125 8)) (fork (leaf 5419 8128 8) (leaf 5431 8146 8))) (fork (fork (leaf 5437 8155 8) (leaf 5441 8161 8)) (fork (leaf 5443 8164 8) (leaf 5449 8173 8))))) (fork (fork (fork (fork (leaf 5471 8206 8) (leaf 5477 8215 8)) (fork (leaf 5479 8218 8) (leaf 5483 8224 8))) (fork (fork (leaf 5501 8251 8) (leaf 5503 8254 8)) (fork (leaf 5507 8260 8) (leaf 5519 8278 8)))) (fork (fork (fork (leaf 5521 8281 8) (leaf 5527 8290 8)) (fork (leaf 5531 8296 8) (leaf 5557 8335 8))) (fork (fork (leaf 5563 8344 8) (leaf 5569 8353 8)) (fork (leaf 5573 8359 8) (leaf 5581 8371 8)))))) (fork (fork (fork (fork (fork (leaf 5591 8386 8) (leaf 5623 8434 8)) (fork (leaf 5639 8458 8) (leaf 5641 8461 8))) (fork (fork (leaf 5647 8470 8) (leaf 5651 8476 8)) (fork (leaf 5653 8479 8) (leaf 5657 8485 8)))) (fork (fork (fork (leaf 5659 8488 8) (leaf 5669 8503 8)) (fork (leaf 5683 8524 8) (leaf 5689 8533 8))) (fork (fork (leaf 5693 8539 8) (leaf 5701 8551 8)) (fork (leaf 5711 8566 8) (leaf 5717 8575 8))))) (fork (fork (fork (fork (leaf 5737 8605 8) (leaf 5741 8611 8)) (fork (leaf 5743 8614 8) (leaf 5749 8623 8))) (fork (fork (leaf 5779 8668 8) (leaf 5783 8674 8)) (fork (leaf 5791 8686 8) (leaf 5801 8701 8)))) (fork (fork (fork (leaf 5807 8710 8) (leaf 5813 8719 8)) (fork (leaf 5821 8731 8) (leaf 5827 8740 8))) (fork (fork (leaf 5839 8758 8) (leaf 5843 8764 8)) (fork (leaf 5849 8773 8) (leaf 5851 8776 8)))))))

def group12 : Plan :=
  Plan.group 17152224 20409660
    (fork (fork (fork (fork (fork (fork (leaf 5857 8785 8) (leaf 5861 8791 8)) (fork (leaf 5867 8800 8) (leaf 5869 8803 8))) (fork (fork (leaf 5879 8818 8) (leaf 5881 8821 8)) (fork (leaf 5897 8845 8) (leaf 5903 8854 8)))) (fork (fork (fork (leaf 5923 8884 8) (leaf 5927 8890 8)) (fork (leaf 5939 8908 8) (leaf 5953 8929 8))) (fork (fork (leaf 5981 8971 8) (leaf 5987 8980 8)) (fork (leaf 6007 9010 8) (leaf 6011 9016 8))))) (fork (fork (fork (fork (leaf 6029 9043 8) (leaf 6037 9055 8)) (fork (leaf 6043 9064 8) (leaf 6047 9070 8))) (fork (fork (leaf 6053 9079 8) (leaf 6067 9100 8)) (fork (leaf 6073 9109 8) (leaf 6079 9118 8)))) (fork (fork (fork (leaf 6089 9133 8) (leaf 6091 9136 8)) (fork (leaf 6101 9151 8) (leaf 6113 9169 8))) (fork (fork (leaf 6121 9181 8) (leaf 6131 9196 8)) (fork (leaf 6133 9199 8) (leaf 6143 9214 8)))))) (fork (fork (fork (fork (fork (leaf 6151 9226 8) (leaf 6163 9244 8)) (fork (leaf 6173 9259 8) (leaf 6197 9295 8))) (fork (fork (leaf 6199 9298 8) (leaf 6203 9304 8)) (fork (leaf 6211 9316 8) (leaf 6217 9325 8)))) (fork (fork (fork (leaf 6221 9331 8) (leaf 6229 9343 8)) (fork (leaf 6247 9370 8) (leaf 6257 9385 8))) (fork (fork (leaf 6263 9394 8) (leaf 6269 9403 8)) (fork (leaf 6271 9406 8) (leaf 6277 9415 8))))) (fork (fork (fork (fork (leaf 6287 9430 8) (leaf 6299 9448 8)) (fork (leaf 6301 9451 8) (leaf 6311 9466 8))) (fork (fork (leaf 6317 9475 8) (leaf 6323 9484 8)) (fork (leaf 6329 9493 8) (leaf 6337 9505 8)))) (fork (fork (fork (leaf 6343 9514 8) (leaf 6353 9529 8)) (fork (leaf 6359 9538 8) (leaf 6361 9541 8))) (fork (fork (leaf 6367 9550 8) (leaf 6373 9559 8)) (fork (leaf 6379 9568 8) (leaf 6389 9583 8)))))))

def group13 : Plan :=
  Plan.group 20460804 24339264
    (fork (fork (fork (fork (fork (fork (leaf 6397 9595 8) (leaf 6421 9631 8)) (fork (leaf 6427 9640 8) (leaf 6449 9673 8))) (fork (fork (leaf 6451 9676 8) (leaf 6469 9703 8)) (fork (leaf 6473 9709 8) (leaf 6481 9721 8)))) (fork (fork (fork (leaf 6491 9736 8) (leaf 6521 9781 8)) (fork (leaf 6529 9793 8) (leaf 6547 9820 8))) (fork (fork (leaf 6551 9826 8) (leaf 6553 9829 8)) (fork (leaf 6563 9844 8) (leaf 6569 9853 8))))) (fork (fork (fork (fork (leaf 6571 9856 8) (leaf 6577 9865 8)) (fork (leaf 6581 9871 8) (leaf 6599 9898 8))) (fork (fork (leaf 6607 9910 8) (leaf 6619 9928 8)) (fork (leaf 6637 9955 8) (leaf 6653 9979 8)))) (fork (fork (fork (leaf 6659 9988 8) (leaf 6661 9991 8)) (fork (leaf 6673 10009 8) (leaf 6679 10018 8))) (fork (fork (leaf 6689 10033 8) (leaf 6691 10036 8)) (fork (leaf 6701 10051 8) (leaf 6703 10054 8)))))) (fork (fork (fork (fork (fork (leaf 6709 10063 8) (leaf 6719 10078 8)) (fork (leaf 6733 10099 8) (leaf 6737 10105 8))) (fork (fork (leaf 6761 10141 8) (leaf 6763 10144 8)) (fork (leaf 6779 10168 8) (leaf 6781 10171 8)))) (fork (fork (fork (leaf 6791 10186 8) (leaf 6793 10189 8)) (fork (leaf 6803 10204 8) (leaf 6823 10234 8))) (fork (fork (leaf 6827 10240 8) (leaf 6829 10243 8)) (fork (leaf 6833 10249 8) (leaf 6841 10261 8))))) (fork (fork (fork (fork (leaf 6857 10285 8) (leaf 6863 10294 8)) (fork (leaf 6869 10303 8) (leaf 6871 10306 8))) (fork (fork (leaf 6883 10324 8) (leaf 6899 10348 8)) (fork (leaf 6907 10360 8) (leaf 6911 10366 8)))) (fork (fork (fork (leaf 6917 10375 8) (leaf 6947 10420 8)) (fork (leaf 6949 10423 8) (leaf 6959 10438 8))) (fork (fork (leaf 6961 10441 8) (leaf 6967 10450 8)) (fork (leaf 6971 10456 8) (leaf 6977 10465 8)))))))

def group14 : Plan :=
  Plan.group 24381144 28675164
    (fork (fork (fork (fork (fork (fork (leaf 6983 10474 8) (leaf 6991 10486 8)) (fork (leaf 6997 10495 8) (leaf 7001 10501 8))) (fork (fork (leaf 7013 10519 8) (leaf 7019 10528 8)) (fork (leaf 7027 10540 8) (leaf 7039 10558 8)))) (fork (fork (fork (leaf 7043 10564 8) (leaf 7057 10585 8)) (fork (leaf 7069 10603 8) (leaf 7079 10618 8))) (fork (fork (leaf 7103 10654 8) (leaf 7109 10663 8)) (fork (leaf 7121 10681 8) (leaf 7127 10690 8))))) (fork (fork (fork (fork (leaf 7129 10693 8) (leaf 7151 10726 8)) (fork (leaf 7159 10738 8) (leaf 7177 10765 8))) (fork (fork (leaf 7187 10780 8) (leaf 7193 10789 8)) (fork (leaf 7207 10810 8) (leaf 7211 10816 8)))) (fork (fork (fork (leaf 7213 10819 8) (leaf 7219 10828 8)) (fork (leaf 7229 10843 8) (leaf 7237 10855 8))) (fork (fork (leaf 7243 10864 8) (leaf 7247 10870 8)) (fork (leaf 7253 10879 8) (leaf 7283 10924 8)))))) (fork (fork (fork (fork (fork (leaf 7297 10945 8) (leaf 7307 10960 8)) (fork (leaf 7309 10963 8) (leaf 7321 10981 8))) (fork (fork (leaf 7331 10996 8) (leaf 7333 10999 8)) (fork (leaf 7349 11023 8) (leaf 7351 11026 8)))) (fork (fork (fork (leaf 7369 11053 8) (leaf 7393 11089 8)) (fork (leaf 7411 11116 8) (leaf 7417 11125 8))) (fork (fork (leaf 7433 11149 8) (leaf 7451 11176 8)) (fork (leaf 7457 11185 8) (leaf 7459 11188 8))))) (fork (fork (fork (fork (leaf 7477 11215 8) (leaf 7481 11221 8)) (fork (leaf 7487 11230 8) (leaf 7489 11233 8))) (fork (fork (leaf 7499 11248 8) (leaf 7507 11260 8)) (fork (leaf 7517 11275 8) (leaf 7523 11284 8)))) (fork (fork (fork (leaf 7529 11293 8) (leaf 7537 11305 8)) (fork (leaf 7541 11311 8) (leaf 7547 11320 8))) (fork (fork (leaf 7549 11323 8) (leaf 7559 11338 8)) (fork (leaf 7561 11341 8) (leaf 7573 11359 8)))))))

def group15 : Plan :=
  Plan.group 28705464 33349944
    (fork (fork (fork (fork (fork (fork (leaf 7577 11365 8) (leaf 7583 11374 8)) (fork (leaf 7589 11383 8) (leaf 7591 11386 8))) (fork (fork (leaf 7603 11404 8) (leaf 7607 11410 8)) (fork (leaf 7621 11431 8) (leaf 7639 11458 8)))) (fork (fork (fork (leaf 7643 11464 8) (leaf 7649 11473 8)) (fork (leaf 7669 11503 8) (leaf 7673 11509 8))) (fork (fork (leaf 7681 11521 8) (leaf 7687 11530 8)) (fork (leaf 7691 11536 8) (leaf 7699 11548 8))))) (fork (fork (fork (fork (leaf 7703 11554 8) (leaf 7717 11575 8)) (fork (leaf 7723 11584 8) (leaf 7727 11590 8))) (fork (fork (leaf 7741 11611 8) (leaf 7753 11629 8)) (fork (leaf 7757 11635 8) (leaf 7759 11638 8)))) (fork (fork (fork (leaf 7789 11683 8) (leaf 7793 11689 8)) (fork (leaf 7817 11725 8) (leaf 7823 11734 8))) (fork (fork (leaf 7829 11743 8) (leaf 7841 11761 8)) (fork (leaf 7853 11779 8) (leaf 7867 11800 8)))))) (fork (fork (fork (fork (fork (leaf 7873 11809 8) (leaf 7877 11815 8)) (fork (leaf 7879 11818 8) (leaf 7883 11824 8))) (fork (fork (leaf 7901 11851 8) (leaf 7907 11860 8)) (fork (leaf 7919 11878 8) (leaf 7927 11890 8)))) (fork (fork (fork (leaf 7933 11899 8) (leaf 7937 11905 8)) (fork (leaf 7949 11923 8) (leaf 7951 11926 8))) (fork (fork (leaf 7963 11944 8) (leaf 7993 11989 7)) (fork (leaf 8009 12013 7) (leaf 8011 12016 7))))) (fork (fork (fork (fork (leaf 8017 12025 7) (leaf 8039 12058 7)) (fork (leaf 8053 12079 7) (leaf 8059 12088 7))) (fork (fork (leaf 8069 12103 7) (leaf 8081 12121 7)) (fork (leaf 8087 12130 7) (leaf 8089 12133 7)))) (fork (fork (fork (leaf 8093 12139 7) (leaf 8101 12151 7)) (fork (leaf 8111 12166 7) (leaf 8117 12175 7))) (fork (fork (leaf 8123 12184 7) (leaf 8147 12220 7)) (fork (leaf 8161 12241 7) (leaf 8167 12250 7)))))))

def group16 : Plan :=
  Plan.group 33382620 38167584
    (fork (fork (fork (fork (fork (fork (leaf 8171 12256 7) (leaf 8179 12268 7)) (fork (leaf 8191 12286 7) (leaf 8209 12313 7))) (fork (fork (leaf 8219 12328 7) (leaf 8221 12331 7)) (fork (leaf 8231 12346 7) (leaf 8233 12349 7)))) (fork (fork (fork (leaf 8237 12355 7) (leaf 8243 12364 7)) (fork (leaf 8263 12394 7) (leaf 8269 12403 7))) (fork (fork (leaf 8273 12409 7) (leaf 8287 12430 7)) (fork (leaf 8291 12436 7) (leaf 8293 12439 7))))) (fork (fork (fork (fork (leaf 8297 12445 7) (leaf 8311 12466 7)) (fork (leaf 8317 12475 7) (leaf 8329 12493 7))) (fork (fork (leaf 8353 12529 7) (leaf 8363 12544 7)) (fork (leaf 8369 12553 7) (leaf 8377 12565 7)))) (fork (fork (fork (leaf 8387 12580 7) (leaf 8389 12583 7)) (fork (leaf 8419 12628 7) (leaf 8423 12634 7))) (fork (fork (leaf 8429 12643 7) (leaf 8431 12646 7)) (fork (leaf 8443 12664 7) (leaf 8447 12670 7)))))) (fork (fork (fork (fork (fork (leaf 8461 12691 7) (leaf 8467 12700 7)) (fork (leaf 8501 12751 7) (leaf 8513 12769 7))) (fork (fork (leaf 8521 12781 7) (leaf 8527 12790 7)) (fork (leaf 8537 12805 7) (leaf 8539 12808 7)))) (fork (fork (fork (leaf 8543 12814 7) (leaf 8563 12844 7)) (fork (leaf 8573 12859 7) (leaf 8581 12871 7))) (fork (fork (leaf 8597 12895 7) (leaf 8599 12898 7)) (fork (leaf 8609 12913 7) (leaf 8623 12934 7))))) (fork (fork (fork (fork (leaf 8627 12940 7) (leaf 8629 12943 7)) (fork (leaf 8641 12961 7) (leaf 8647 12970 7))) (fork (fork (leaf 8663 12994 7) (leaf 8669 13003 7)) (fork (leaf 8677 13015 7) (leaf 8681 13021 7)))) (fork (fork (fork (leaf 8689 13033 7) (leaf 8693 13039 7)) (fork (leaf 8699 13048 7) (leaf 8707 13060 7))) (fork (fork (leaf 8713 13069 7) (leaf 8719 13078 7)) (fork (leaf 8731 13096 7) (leaf 8737 13105 7)))))))

def group17 : Plan :=
  Plan.group 38202540 43421880
    (fork (fork (fork (fork (fork (fork (leaf 8741 13111 7) (leaf 8747 13120 7)) (fork (leaf 8753 13129 7) (leaf 8761 13141 7))) (fork (fork (leaf 8779 13168 7) (leaf 8783 13174 7)) (fork (leaf 8803 13204 7) (leaf 8807 13210 7)))) (fork (fork (fork (leaf 8819 13228 7) (leaf 8821 13231 7)) (fork (leaf 8831 13246 7) (leaf 8837 13255 7))) (fork (fork (leaf 8839 13258 7) (leaf 8849 13273 7)) (fork (leaf 8861 13291 7) (leaf 8863 13294 7))))) (fork (fork (fork (fork (leaf 8867 13300 7) (leaf 8887 13330 7)) (fork (leaf 8893 13339 7) (leaf 8923 13384 7))) (fork (fork (leaf 8929 13393 7) (leaf 8933 13399 7)) (fork (leaf 8941 13411 7) (leaf 8951 13426 7)))) (fork (fork (fork (leaf 8963 13444 7) (leaf 8969 13453 7)) (fork (leaf 8971 13456 7) (leaf 8999 13498 7))) (fork (fork (leaf 9001 13501 7) (leaf 9007 13510 7)) (fork (leaf 9011 13516 7) (leaf 9013 13519 7)))))) (fork (fork (fork (fork (fork (leaf 9029 13543 7) (leaf 9041 13561 7)) (fork (leaf 9043 13564 7) (leaf 9049 13573 7))) (fork (fork (leaf 9059 13588 7) (leaf 9067 13600 7)) (fork (leaf 9091 13636 7) (leaf 9103 13654 7)))) (fork (fork (fork (leaf 9109 13663 7) (leaf 9127 13690 7)) (fork (leaf 9133 13699 7) (leaf 9137 13705 7))) (fork (fork (leaf 9151 13726 7) (leaf 9157 13735 7)) (fork (leaf 9161 13741 7) (leaf 9173 13759 7))))) (fork (fork (fork (fork (leaf 9181 13771 7) (leaf 9187 13780 7)) (fork (leaf 9199 13798 7) (leaf 9203 13804 7))) (fork (fork (leaf 9209 13813 7) (leaf 9221 13831 7)) (fork (leaf 9227 13840 7) (leaf 9239 13858 7)))) (fork (fork (fork (leaf 9241 13861 7) (leaf 9257 13885 7)) (fork (leaf 9277 13915 7) (leaf 9281 13921 7))) (fork (fork (leaf 9283 13924 7) (leaf 9293 13939 7)) (fork (leaf 9311 13966 7) (leaf 9319 13978 7)))))))

def group18 : Plan :=
  Plan.group 43459164 48599940
    (fork (fork (fork (fork (fork (fork (leaf 9323 13984 7) (leaf 9337 14005 7)) (fork (leaf 9341 14011 7) (leaf 9343 14014 7))) (fork (fork (leaf 9349 14023 7) (leaf 9371 14056 7)) (fork (leaf 9377 14065 7) (leaf 9391 14086 7)))) (fork (fork (fork (leaf 9397 14095 7) (leaf 9403 14104 7)) (fork (leaf 9413 14119 7) (leaf 9419 14128 7))) (fork (fork (leaf 9421 14131 7) (leaf 9431 14146 7)) (fork (leaf 9433 14149 7) (leaf 9437 14155 7))))) (fork (fork (fork (fork (leaf 9439 14158 7) (leaf 9461 14191 7)) (fork (leaf 9463 14194 7) (leaf 9467 14200 7))) (fork (fork (leaf 9473 14209 7) (leaf 9479 14218 7)) (fork (leaf 9491 14236 7) (leaf 9497 14245 7)))) (fork (fork (fork (leaf 9511 14266 7) (leaf 9521 14281 7)) (fork (leaf 9533 14299 7) (leaf 9539 14308 7))) (fork (fork (leaf 9547 14320 7) (leaf 9551 14326 7)) (fork (leaf 9587 14380 7) (leaf 9601 14401 7)))))) (fork (fork (fork (fork (fork (leaf 9613 14419 7) (leaf 9619 14428 7)) (fork (leaf 9623 14434 7) (leaf 9629 14443 7))) (fork (fork (leaf 9631 14446 7) (leaf 9643 14464 7)) (fork (leaf 9649 14473 7) (leaf 9661 14491 7)))) (fork (fork (fork (leaf 9677 14515 7) (leaf 9679 14518 7)) (fork (leaf 9689 14533 7) (leaf 9697 14545 7))) (fork (fork (leaf 9719 14578 7) (leaf 9721 14581 7)) (fork (leaf 9733 14599 7) (leaf 9739 14608 7))))) (fork (fork (fork (fork (leaf 9743 14614 7) (leaf 9749 14623 7)) (fork (leaf 9767 14650 7) (leaf 9769 14653 7))) (fork (fork (leaf 9781 14671 7) (leaf 9787 14680 7)) (fork (leaf 9791 14686 7) (leaf 9803 14704 7)))) (fork (fork (fork (leaf 9811 14716 7) (leaf 9817 14725 7)) (fork (leaf 9829 14743 7) (leaf 9833 14749 7))) (fork (fork (leaf 9839 14758 7) (leaf 9851 14776 7)) (fork (leaf 9857 14785 7) (leaf 9859 14788 7)))))))

def group19 : Plan :=
  Plan.group 48718320 54737184
    (fork (fork (fork (fork (fork (fork (leaf 9871 14806 7) (leaf 9883 14824 7)) (fork (leaf 9887 14830 7) (leaf 9901 14851 7))) (fork (fork (leaf 9907 14860 7) (leaf 9923 14884 7)) (fork (leaf 9929 14893 7) (leaf 9931 14896 7)))) (fork (fork (fork (leaf 9941 14911 7) (leaf 9949 14923 7)) (fork (leaf 9967 14950 7) (leaf 9973 14959 7))) (fork (fork (leaf 10007 15010 7) (leaf 10009 15013 7)) (fork (leaf 10037 15055 7) (leaf 10039 15058 7))))) (fork (fork (fork (fork (leaf 10061 15091 7) (leaf 10067 15100 7)) (fork (leaf 10069 15103 7) (leaf 10079 15118 7))) (fork (fork (leaf 10091 15136 7) (leaf 10093 15139 7)) (fork (leaf 10099 15148 7) (leaf 10103 15154 7)))) (fork (fork (fork (leaf 10111 15166 7) (leaf 10133 15199 7)) (fork (leaf 10139 15208 7) (leaf 10141 15211 7))) (fork (fork (leaf 10151 15226 7) (leaf 10159 15238 7)) (fork (leaf 10163 15244 7) (leaf 10169 15253 7)))))) (fork (fork (fork (fork (fork (leaf 10177 15265 7) (leaf 10181 15271 7)) (fork (leaf 10193 15289 7) (leaf 10211 15316 7))) (fork (fork (leaf 10223 15334 7) (leaf 10243 15364 7)) (fork (leaf 10247 15370 7) (leaf 10253 15379 7)))) (fork (fork (fork (leaf 10259 15388 7) (leaf 10267 15400 7)) (fork (leaf 10271 15406 7) (leaf 10273 15409 7))) (fork (fork (leaf 10289 15433 7) (leaf 10301 15451 7)) (fork (leaf 10303 15454 7) (leaf 10313 15469 7))))) (fork (fork (fork (fork (leaf 10321 15481 7) (leaf 10331 15496 7)) (fork (leaf 10333 15499 7) (leaf 10337 15505 7))) (fork (fork (leaf 10343 15514 7) (leaf 10357 15535 7)) (fork (leaf 10369 15553 7) (leaf 10391 15586 7)))) (fork (fork (fork (leaf 10399 15598 7) (leaf 10427 15640 7)) (fork (leaf 10429 15643 7) (leaf 10433 15649 7))) (fork (fork (leaf 10453 15679 7) (leaf 10457 15685 7)) (fork (leaf 10459 15688 7) (leaf 10463 15694 7)))))))

def group20 : Plan :=
  Plan.group 54883764 61527324
    (fork (fork (fork (fork (fork (fork (leaf 10477 15715 7) (leaf 10487 15730 7)) (fork (leaf 10499 15748 7) (leaf 10501 15751 7))) (fork (fork (leaf 10513 15769 7) (leaf 10529 15793 7)) (fork (leaf 10531 15796 7) (leaf 10559 15838 7)))) (fork (fork (fork (leaf 10567 15850 7) (leaf 10589 15883 7)) (fork (leaf 10597 15895 7) (leaf 10601 15901 7))) (fork (fork (leaf 10607 15910 7) (leaf 10613 15919 7)) (fork (leaf 10627 15940 7) (leaf 10631 15946 7))))) (fork (fork (fork (fork (leaf 10639 15958 7) (leaf 10651 15976 7)) (fork (leaf 10657 15985 7) (leaf 10663 15994 7))) (fork (fork (leaf 10667 16000 7) (leaf 10687 16030 7)) (fork (leaf 10691 16036 7) (leaf 10709 16063 7)))) (fork (fork (fork (leaf 10711 16066 7) (leaf 10723 16084 7)) (fork (leaf 10729 16093 7) (leaf 10733 16099 7))) (fork (fork (leaf 10739 16108 7) (leaf 10753 16129 7)) (fork (leaf 10771 16156 7) (leaf 10781 16171 7)))))) (fork (fork (fork (fork (fork (leaf 10789 16183 7) (leaf 10799 16198 7)) (fork (leaf 10831 16246 7) (leaf 10837 16255 7))) (fork (fork (leaf 10847 16270 7) (leaf 10853 16279 7)) (fork (leaf 10859 16288 7) (leaf 10861 16291 7)))) (fork (fork (fork (leaf 10867 16300 7) (leaf 10883 16324 7)) (fork (leaf 10889 16333 7) (leaf 10891 16336 7))) (fork (fork (leaf 10903 16354 7) (leaf 10909 16363 7)) (fork (leaf 10937 16405 7) (leaf 10939 16408 7))))) (fork (fork (fork (fork (leaf 10949 16423 7) (leaf 10957 16435 7)) (fork (leaf 10973 16459 7) (leaf 10979 16468 7))) (fork (fork (leaf 10987 16480 7) (leaf 10993 16489 7)) (fork (leaf 11003 16504 7) (leaf 11027 16540 7)))) (fork (fork (fork (leaf 11047 16570 7) (leaf 11057 16585 7)) (fork (leaf 11059 16588 7) (leaf 11069 16603 7))) (fork (fork (leaf 11071 16606 7) (leaf 11083 16624 7)) (fork (leaf 11087 16630 7) (leaf 11093 16639 7)))))))

def group21 : Plan :=
  Plan.group 61749384 68949024
    (fork (fork (fork (fork (fork (fork (leaf 11113 16669 7) (leaf 11117 16675 7)) (fork (leaf 11119 16678 7) (leaf 11131 16696 7))) (fork (fork (leaf 11149 16723 7) (leaf 11159 16738 7)) (fork (leaf 11161 16741 7) (leaf 11171 16756 7)))) (fork (fork (fork (leaf 11173 16759 7) (leaf 11177 16765 7)) (fork (leaf 11197 16795 7) (leaf 11213 16819 7))) (fork (fork (leaf 11239 16858 7) (leaf 11243 16864 7)) (fork (leaf 11251 16876 7) (leaf 11257 16885 7))))) (fork (fork (fork (fork (leaf 11261 16891 7) (leaf 11273 16909 7)) (fork (leaf 11279 16918 7) (leaf 11287 16930 7))) (fork (fork (leaf 11299 16948 7) (leaf 11311 16966 7)) (fork (leaf 11317 16975 7) (leaf 11321 16981 7)))) (fork (fork (fork (leaf 11329 16993 7) (leaf 11351 17026 7)) (fork (leaf 11353 17029 7) (leaf 11369 17053 7))) (fork (fork (leaf 11383 17074 7) (leaf 11393 17089 7)) (fork (leaf 11399 17098 7) (leaf 11411 17116 7)))))) (fork (fork (fork (fork (fork (leaf 11423 17134 7) (leaf 11437 17155 7)) (fork (leaf 11443 17164 7) (leaf 11447 17170 7))) (fork (fork (leaf 11467 17200 7) (leaf 11471 17206 7)) (fork (leaf 11483 17224 7) (leaf 11489 17233 7)))) (fork (fork (fork (leaf 11491 17236 7) (leaf 11497 17245 7)) (fork (leaf 11503 17254 7) (leaf 11519 17278 7))) (fork (fork (leaf 11527 17290 7) (leaf 11549 17323 7)) (fork (leaf 11551 17326 7) (leaf 11579 17368 7))))) (fork (fork (fork (fork (leaf 11587 17380 7) (leaf 11593 17389 7)) (fork (leaf 11597 17395 7) (leaf 11617 17425 7))) (fork (fork (leaf 11621 17431 7) (leaf 11633 17449 7)) (fork (leaf 11657 17485 7) (leaf 11677 17515 7)))) (fork (fork (fork (leaf 11681 17521 7) (leaf 11689 17533 7)) (fork (leaf 11699 17548 7) (leaf 11701 17551 7))) (fork (fork (leaf 11717 17575 7) (leaf 11719 17578 7)) (fork (leaf 11731 17596 7) (leaf 11743 17614 7)))))))

def group22 : Plan :=
  Plan.group 69348864 76002120
    (fork (fork (fork (fork (fork (fork (leaf 11777 17665 7) (leaf 11779 17668 7)) (fork (leaf 11783 17674 7) (leaf 11789 17683 7))) (fork (fork (leaf 11801 17701 7) (leaf 11807 17710 7)) (fork (leaf 11813 17719 7) (leaf 11821 17731 7)))) (fork (fork (fork (leaf 11827 17740 7) (leaf 11831 17746 7)) (fork (leaf 11833 17749 7) (leaf 11839 17758 7))) (fork (fork (leaf 11863 17794 7) (leaf 11867 17800 7)) (fork (leaf 11887 17830 7) (leaf 11897 17845 7))))) (fork (fork (fork (fork (leaf 11903 17854 7) (leaf 11909 17863 7)) (fork (leaf 11923 17884 7) (leaf 11927 17890 7))) (fork (fork (leaf 11933 17899 7) (leaf 11939 17908 7)) (fork (leaf 11941 17911 7) (leaf 11953 17929 7)))) (fork (fork (fork (leaf 11959 17938 7) (leaf 11969 17953 7)) (fork (leaf 11971 17956 7) (leaf 11981 17971 7))) (fork (fork (leaf 11987 17980 7) (leaf 12007 18010 7)) (fork (leaf 12011 18016 7) (leaf 12037 18055 7)))))) (fork (fork (fork (fork (fork (leaf 12041 18061 7) (leaf 12043 18064 7)) (fork (leaf 12049 18073 7) (leaf 12071 18106 7))) (fork (fork (leaf 12073 18109 7) (leaf 12097 18145 7)) (fork (leaf 12101 18151 7) (leaf 12107 18160 7)))) (fork (fork (fork (leaf 12109 18163 7) (leaf 12113 18169 7)) (fork (leaf 12119 18178 7) (leaf 12143 18214 7))) (fork (fork (leaf 12149 18223 7) (leaf 12157 18235 7)) (fork (leaf 12161 18241 7) (leaf 12163 18244 7))))) (fork (fork (fork (fork (leaf 12197 18295 7) (leaf 12203 18304 7)) (fork (leaf 12211 18316 7) (leaf 12227 18340 7))) (fork (fork (leaf 12239 18358 7) (leaf 12241 18361 7)) (fork (leaf 12251 18376 7) (leaf 12253 18379 7)))) (fork (fork (fork (leaf 12263 18394 7) (leaf 12269 18403 7)) (fork (leaf 12277 18415 7) (leaf 12281 18421 7))) (fork (fork (leaf 12289 18433 7) (leaf 12301 18451 7)) (fork (leaf 12323 18484 7) (leaf 12329 18493 7)))))))

def group23 : Plan :=
  Plan.group 76174824 83346960
    (fork (fork (fork (fork (fork (fork (leaf 12343 18514 7) (leaf 12347 18520 7)) (fork (leaf 12373 18559 7) (leaf 12377 18565 7))) (fork (fork (leaf 12379 18568 7) (leaf 12391 18586 7)) (fork (leaf 12401 18601 7) (leaf 12409 18613 7)))) (fork (fork (fork (leaf 12413 18619 7) (leaf 12421 18631 7)) (fork (leaf 12433 18649 7) (leaf 12437 18655 7))) (fork (fork (leaf 12451 18676 7) (leaf 12457 18685 7)) (fork (leaf 12473 18709 7) (leaf 12479 18718 7))))) (fork (fork (fork (fork (leaf 12487 18730 7) (leaf 12491 18736 7)) (fork (leaf 12497 18745 7) (leaf 12503 18754 7))) (fork (fork (leaf 12511 18766 7) (leaf 12517 18775 7)) (fork (leaf 12527 18790 7) (leaf 12539 18808 7)))) (fork (fork (fork (leaf 12541 18811 7) (leaf 12547 18820 7)) (fork (leaf 12553 18829 7) (leaf 12569 18853 7))) (fork (fork (leaf 12577 18865 7) (leaf 12583 18874 7)) (fork (leaf 12589 18883 7) (leaf 12601 18901 7)))))) (fork (fork (fork (fork (fork (leaf 12611 18916 7) (leaf 12613 18919 7)) (fork (leaf 12619 18928 7) (leaf 12637 18955 7))) (fork (fork (leaf 12641 18961 7) (leaf 12647 18970 7)) (fork (leaf 12653 18979 7) (leaf 12659 18988 7)))) (fork (fork (fork (leaf 12671 19006 7) (leaf 12689 19033 7)) (fork (leaf 12697 19045 7) (leaf 12703 19054 7))) (fork (fork (leaf 12713 19069 7) (leaf 12721 19081 7)) (fork (leaf 12739 19108 7) (leaf 12743 19114 7))))) (fork (fork (fork (fork (leaf 12757 19135 7) (leaf 12763 19144 7)) (fork (leaf 12781 19171 7) (leaf 12791 19186 7))) (fork (fork (leaf 12799 19198 7) (leaf 12809 19213 7)) (fork (leaf 12821 19231 7) (leaf 12823 19234 7)))) (fork (fork (fork (leaf 12829 19243 7) (leaf 12841 19261 7)) (fork (leaf 12853 19279 7) (leaf 12889 19333 7))) (fork (fork (leaf 12893 19339 7) (leaf 12899 19348 7)) (fork (leaf 12907 19360 7) (leaf 12911 19366 7)))))))

def group24 : Plan :=
  Plan.group 83424444 91300584
    (fork (fork (fork (fork (fork (fork (leaf 12917 19375 7) (leaf 12919 19378 7)) (fork (leaf 12923 19384 7) (leaf 12941 19411 7))) (fork (fork (leaf 12953 19429 7) (leaf 12959 19438 7)) (fork (leaf 12967 19450 7) (leaf 12973 19459 7)))) (fork (fork (fork (leaf 12979 19468 7) (leaf 12983 19474 7)) (fork (leaf 13001 19501 7) (leaf 13003 19504 7))) (fork (fork (leaf 13007 19510 7) (leaf 13009 19513 7)) (fork (leaf 13033 19549 7) (leaf 13037 19555 7))))) (fork (fork (fork (fork (leaf 13043 19564 7) (leaf 13049 19573 7)) (fork (leaf 13063 19594 7) (leaf 13093 19639 7))) (fork (fork (leaf 13099 19648 7) (leaf 13103 19654 7)) (fork (leaf 13109 19663 7) (leaf 13121 19681 7)))) (fork (fork (fork (leaf 13127 19690 7) (leaf 13147 19720 7)) (fork (leaf 13151 19726 7) (leaf 13159 19738 7))) (fork (fork (leaf 13163 19744 7) (leaf 13171 19756 7)) (fork (leaf 13177 19765 7) (leaf 13183 19774 7)))))) (fork (fork (fork (fork (fork (leaf 13187 19780 7) (leaf 13217 19825 7)) (fork (leaf 13219 19828 7) (leaf 13229 19843 7))) (fork (fork (leaf 13241 19861 7) (leaf 13249 19873 7)) (fork (leaf 13259 19888 7) (leaf 13267 19900 7)))) (fork (fork (fork (leaf 13291 19936 7) (leaf 13297 19945 7)) (fork (leaf 13309 19963 7) (leaf 13313 19969 7))) (fork (fork (leaf 13327 19990 7) (leaf 13331 19996 7)) (fork (leaf 13337 20005 7) (leaf 13339 20008 7))))) (fork (fork (fork (fork (leaf 13367 20050 7) (leaf 13381 20071 7)) (fork (leaf 13397 20095 7) (leaf 13399 20098 7))) (fork (fork (leaf 13411 20116 7) (leaf 13417 20125 7)) (fork (leaf 13421 20131 7) (leaf 13441 20161 7)))) (fork (fork (fork (leaf 13451 20176 7) (leaf 13457 20185 7)) (fork (leaf 13463 20194 7) (leaf 13469 20203 7))) (fork (fork (leaf 13477 20215 7) (leaf 13487 20230 7)) (fork (leaf 13499 20248 7) (leaf 13513 20269 7)))))))

def group25 : Plan :=
  Plan.group 91435764 100097100
    (fork (fork (fork (fork (fork (fork (leaf 13523 20284 7) (leaf 13537 20305 7)) (fork (leaf 13553 20329 7) (leaf 13567 20350 7))) (fork (fork (leaf 13577 20365 7) (leaf 13591 20386 7)) (fork (leaf 13597 20395 7) (leaf 13613 20419 7)))) (fork (fork (fork (leaf 13619 20428 7) (leaf 13627 20440 7)) (fork (leaf 13633 20449 7) (leaf 13649 20473 7))) (fork (fork (leaf 13669 20503 7) (leaf 13679 20518 7)) (fork (leaf 13681 20521 7) (leaf 13687 20530 7))))) (fork (fork (fork (fork (leaf 13691 20536 7) (leaf 13693 20539 7)) (fork (leaf 13697 20545 7) (leaf 13709 20563 7))) (fork (fork (leaf 13711 20566 7) (leaf 13721 20581 7)) (fork (leaf 13723 20584 7) (leaf 13729 20593 7)))) (fork (fork (fork (leaf 13751 20626 7) (leaf 13757 20635 7)) (fork (leaf 13759 20638 7) (leaf 13763 20644 7))) (fork (fork (leaf 13781 20671 7) (leaf 13789 20683 7)) (fork (leaf 13799 20698 7) (leaf 13807 20710 7)))))) (fork (fork (fork (fork (fork (leaf 13829 20743 7) (leaf 13831 20746 7)) (fork (leaf 13841 20761 7) (leaf 13859 20788 7))) (fork (fork (leaf 13873 20809 7) (leaf 13877 20815 7)) (fork (leaf 13879 20818 7) (leaf 13883 20824 7)))) (fork (fork (fork (leaf 13901 20851 7) (leaf 13903 20854 7)) (fork (leaf 13907 20860 7) (leaf 13913 20869 7))) (fork (fork (leaf 13921 20881 7) (leaf 13931 20896 7)) (fork (leaf 13933 20899 7) (leaf 13963 20944 7))))) (fork (fork (fork (fork (leaf 13967 20950 7) (leaf 13997 20995 7)) (fork (leaf 13999 20998 7) (leaf 14009 21013 7))) (fork (fork (leaf 14011 21016 7) (leaf 14029 21043 7)) (fork (leaf 14033 21049 7) (leaf 14051 21076 7)))) (fork (fork (fork (leaf 14057 21085 7) (leaf 14071 21106 7)) (fork (leaf 14081 21121 7) (leaf 14083 21124 7))) (fork (fork (leaf 14087 21130 7) (leaf 14107 21160 7)) (fork (leaf 14143 21214 7) (leaf 14149 21223 7)))))))

def group26 : Plan :=
  Plan.group 100153704 108914040
    (fork (fork (fork (fork (fork (fork (leaf 14153 21229 7) (leaf 14159 21238 7)) (fork (leaf 14173 21259 7) (leaf 14177 21265 7))) (fork (fork (leaf 14197 21295 7) (leaf 14207 21310 7)) (fork (leaf 14221 21331 7) (leaf 14243 21364 7)))) (fork (fork (fork (leaf 14249 21373 7) (leaf 14251 21376 7)) (fork (leaf 14281 21421 7) (leaf 14293 21439 7))) (fork (fork (leaf 14303 21454 7) (leaf 14321 21481 7)) (fork (leaf 14323 21484 7) (leaf 14327 21490 7))))) (fork (fork (fork (fork (leaf 14341 21511 7) (leaf 14347 21520 7)) (fork (leaf 14369 21553 7) (leaf 14387 21580 7))) (fork (fork (leaf 14389 21583 7) (leaf 14401 21601 7)) (fork (leaf 14407 21610 7) (leaf 14411 21616 7)))) (fork (fork (fork (leaf 14419 21628 7) (leaf 14423 21634 7)) (fork (leaf 14431 21646 7) (leaf 14437 21655 7))) (fork (fork (leaf 14447 21670 7) (leaf 14449 21673 7)) (fork (leaf 14461 21691 7) (leaf 14479 21718 7)))))) (fork (fork (fork (fork (fork (leaf 14489 21733 7) (leaf 14503 21754 7)) (fork (leaf 14519 21778 7) (leaf 14533 21799 7))) (fork (fork (leaf 14537 21805 7) (leaf 14543 21814 7)) (fork (leaf 14549 21823 7) (leaf 14551 21826 7)))) (fork (fork (fork (leaf 14557 21835 7) (leaf 14561 21841 7)) (fork (leaf 14563 21844 7) (leaf 14591 21886 7))) (fork (fork (leaf 14593 21889 7) (leaf 14621 21931 7)) (fork (leaf 14627 21940 7) (leaf 14629 21943 7))))) (fork (fork (fork (fork (leaf 14633 21949 7) (leaf 14639 21958 7)) (fork (leaf 14653 21979 7) (leaf 14657 21985 7))) (fork (fork (leaf 14669 22003 7) (leaf 14683 22024 7)) (fork (leaf 14699 22048 7) (leaf 14713 22069 7)))) (fork (fork (fork (leaf 14717 22075 7) (leaf 14723 22084 7)) (fork (leaf 14731 22096 7) (leaf 14737 22105 7))) (fork (fork (leaf 14741 22111 7) (leaf 14747 22120 7)) (fork (leaf 14753 22129 7) (leaf 14759 22138 7)))))))

def group27 : Plan :=
  Plan.group 109032144 117795900
    (fork (fork (fork (fork (fork (fork (leaf 14767 22150 7) (leaf 14771 22156 7)) (fork (leaf 14779 22168 7) (leaf 14783 22174 7))) (fork (fork (leaf 14797 22195 7) (leaf 14813 22219 7)) (fork (leaf 14821 22231 7) (leaf 14827 22240 7)))) (fork (fork (fork (leaf 14831 22246 7) (leaf 14843 22264 7)) (fork (leaf 14851 22276 7) (leaf 14867 22300 7))) (fork (fork (leaf 14869 22303 7) (leaf 14879 22318 7)) (fork (leaf 14887 22330 7) (leaf 14891 22336 7))))) (fork (fork (fork (fork (leaf 14897 22345 7) (leaf 14923 22384 7)) (fork (leaf 14929 22393 7) (leaf 14939 22408 7))) (fork (fork (leaf 14947 22420 7) (leaf 14951 22426 7)) (fork (leaf 14957 22435 7) (leaf 14969 22453 7)))) (fork (fork (fork (leaf 14983 22474 7) (leaf 15013 22519 7)) (fork (leaf 15017 22525 7) (leaf 15031 22546 7))) (fork (fork (leaf 15053 22579 7) (leaf 15061 22591 7)) (fork (leaf 15073 22609 7) (leaf 15077 22615 7)))))) (fork (fork (fork (fork (fork (leaf 15083 22624 7) (leaf 15091 22636 7)) (fork (leaf 15101 22651 7) (leaf 15107 22660 7))) (fork (fork (leaf 15121 22681 7) (leaf 15131 22696 7)) (fork (leaf 15137 22705 7) (leaf 15139 22708 7)))) (fork (fork (fork (leaf 15149 22723 7) (leaf 15161 22741 7)) (fork (leaf 15173 22759 7) (leaf 15187 22780 7))) (fork (fork (leaf 15193 22789 7) (leaf 15199 22798 7)) (fork (leaf 15217 22825 7) (leaf 15227 22840 7))))) (fork (fork (fork (fork (leaf 15233 22849 7) (leaf 15241 22861 7)) (fork (leaf 15259 22888 7) (leaf 15263 22894 7))) (fork (fork (leaf 15269 22903 7) (leaf 15271 22906 7)) (fork (leaf 15277 22915 7) (leaf 15287 22930 7)))) (fork (fork (fork (leaf 15289 22933 7) (leaf 15299 22948 7)) (fork (leaf 15307 22960 7) (leaf 15313 22969 7))) (fork (fork (leaf 15319 22978 7) (leaf 15329 22993 7)) (fork (leaf 15331 22996 7) (leaf 15349 23023 7)))))))

def group28 : Plan :=
  Plan.group 117949440 126770964
    (fork (fork (fork (fork (fork (fork (leaf 15359 23038 7) (leaf 15361 23041 7)) (fork (leaf 15373 23059 7) (leaf 15377 23065 7))) (fork (fork (leaf 15383 23074 7) (leaf 15391 23086 7)) (fork (leaf 15401 23101 7) (leaf 15413 23119 7)))) (fork (fork (fork (leaf 15427 23140 7) (leaf 15439 23158 7)) (fork (leaf 15443 23164 7) (leaf 15451 23176 7))) (fork (fork (leaf 15461 23191 7) (leaf 15467 23200 7)) (fork (leaf 15473 23209 7) (leaf 15493 23239 7))))) (fork (fork (fork (fork (leaf 15497 23245 7) (leaf 15511 23266 7)) (fork (leaf 15527 23290 7) (leaf 15541 23311 7))) (fork (fork (leaf 15551 23326 7) (leaf 15559 23338 7)) (fork (leaf 15569 23353 7) (leaf 15581 23371 7)))) (fork (fork (fork (leaf 15583 23374 7) (leaf 15601 23401 7)) (fork (leaf 15607 23410 7) (leaf 15619 23428 7))) (fork (fork (leaf 15629 23443 7) (leaf 15641 23461 7)) (fork (leaf 15643 23464 7) (leaf 15647 23470 7)))))) (fork (fork (fork (fork (fork (leaf 15649 23473 7) (leaf 15661 23491 7)) (fork (leaf 15667 23500 7) (leaf 15671 23506 7))) (fork (fork (leaf 15679 23518 7) (leaf 15683 23524 7)) (fork (leaf 15727 23590 7) (leaf 15731 23596 7)))) (fork (fork (fork (leaf 15733 23599 7) (leaf 15737 23605 7)) (fork (leaf 15739 23608 7) (leaf 15749 23623 7))) (fork (fork (leaf 15761 23641 7) (leaf 15767 23650 7)) (fork (leaf 15773 23659 7) (leaf 15787 23680 7))))) (fork (fork (fork (fork (leaf 15791 23686 7) (leaf 15797 23695 7)) (fork (leaf 15803 23704 7) (leaf 15809 23713 7))) (fork (fork (leaf 15817 23725 7) (leaf 15823 23734 7)) (fork (leaf 15859 23788 7) (leaf 15877 23815 7)))) (fork (fork (fork (leaf 15881 23821 7) (leaf 15887 23830 7)) (fork (leaf 15889 23833 7) (leaf 15901 23851 7))) (fork (fork (leaf 15907 23860 7) (leaf 15913 23869 7)) (fork (leaf 15919 23878 7) (leaf 15923 23884 7)))))))

def group29 : Plan :=
  Plan.group 126993984 137896224
    (fork (fork (fork (fork (fork (fork (leaf 15937 23905 7) (leaf 15959 23938 6)) (fork (leaf 15971 23956 6) (leaf 15973 23959 6))) (fork (fork (leaf 15991 23986 6) (leaf 16001 24001 6)) (fork (leaf 16007 24010 6) (leaf 16033 24049 6)))) (fork (fork (fork (leaf 16057 24085 6) (leaf 16061 24091 6)) (fork (leaf 16063 24094 6) (leaf 16067 24100 6))) (fork (fork (leaf 16069 24103 6) (leaf 16073 24109 6)) (fork (leaf 16087 24130 6) (leaf 16091 24136 6))))) (fork (fork (fork (fork (leaf 16097 24145 6) (leaf 16103 24154 6)) (fork (leaf 16111 24166 6) (leaf 16127 24190 6))) (fork (fork (leaf 16139 24208 6) (leaf 16141 24211 6)) (fork (leaf 16183 24274 6) (leaf 16187 24280 6)))) (fork (fork (fork (leaf 16189 24283 6) (leaf 16193 24289 6)) (fork (leaf 16217 24325 6) (leaf 16223 24334 6))) (fork (fork (leaf 16229 24343 6) (leaf 16231 24346 6)) (fork (leaf 16249 24373 6) (leaf 16253 24379 6)))))) (fork (fork (fork (fork (fork (leaf 16267 24400 6) (leaf 16273 24409 6)) (fork (leaf 16301 24451 6) (leaf 16319 24478 6))) (fork (fork (leaf 16333 24499 6) (leaf 16339 24508 6)) (fork (leaf 16349 24523 6) (leaf 16361 24541 6)))) (fork (fork (fork (leaf 16363 24544 6) (leaf 16369 24553 6)) (fork (leaf 16381 24571 6) (leaf 16411 24616 6))) (fork (fork (leaf 16417 24625 6) (leaf 16421 24631 6)) (fork (leaf 16427 24640 6) (leaf 16433 24649 6))))) (fork (fork (fork (fork (leaf 16447 24670 6) (leaf 16451 24676 6)) (fork (leaf 16453 24679 6) (leaf 16477 24715 6))) (fork (fork (leaf 16481 24721 6) (leaf 16487 24730 6)) (fork (leaf 16493 24739 6) (leaf 16519 24778 6)))) (fork (fork (fork (leaf 16529 24793 6) (leaf 16547 24820 6)) (fork (leaf 16553 24829 6) (leaf 16561 24841 6))) (fork (fork (leaf 16567 24850 6) (leaf 16573 24859 6)) (fork (leaf 16603 24904 6) (leaf 16607 24910 6)))))))

def group30 : Plan :=
  Plan.group 138095580 148591560
    (fork (fork (fork (fork (fork (fork (leaf 16619 24928 6) (leaf 16631 24946 6)) (fork (leaf 16633 24949 6) (leaf 16649 24973 6))) (fork (fork (leaf 16651 24976 6) (leaf 16657 24985 6)) (fork (leaf 16661 24991 6) (leaf 16673 25009 6)))) (fork (fork (fork (leaf 16691 25036 6) (leaf 16693 25039 6)) (fork (leaf 16699 25048 6) (leaf 16703 25054 6))) (fork (fork (leaf 16729 25093 6) (leaf 16741 25111 6)) (fork (leaf 16747 25120 6) (leaf 16759 25138 6))))) (fork (fork (fork (fork (leaf 16763 25144 6) (leaf 16787 25180 6)) (fork (leaf 16811 25216 6) (leaf 16823 25234 6))) (fork (fork (leaf 16829 25243 6) (leaf 16831 25246 6)) (fork (leaf 16843 25264 6) (leaf 16871 25306 6)))) (fork (fork (fork (leaf 16879 25318 6) (leaf 16883 25324 6)) (fork (leaf 16889 25333 6) (leaf 16901 25351 6))) (fork (fork (leaf 16903 25354 6) (leaf 16921 25381 6)) (fork (leaf 16927 25390 6) (leaf 16931 25396 6)))))) (fork (fork (fork (fork (fork (leaf 16937 25405 6) (leaf 16943 25414 6)) (fork (leaf 16963 25444 6) (leaf 16979 25468 6))) (fork (fork (leaf 16981 25471 6) (leaf 16987 25480 6)) (fork (leaf 16993 25489 6) (leaf 17011 25516 6)))) (fork (fork (fork (leaf 17021 25531 6) (leaf 17027 25540 6)) (fork (leaf 17029 25543 6) (leaf 17033 25549 6))) (fork (fork (leaf 17041 25561 6) (leaf 17047 25570 6)) (fork (leaf 17053 25579 6) (leaf 17077 25615 6))))) (fork (fork (fork (fork (leaf 17093 25639 6) (leaf 17099 25648 6)) (fork (leaf 17107 25660 6) (leaf 17117 25675 6))) (fork (fork (leaf 17123 25684 6) (leaf 17137 25705 6)) (fork (leaf 17159 25738 6) (leaf 17167 25750 6)))) (fork (fork (fork (leaf 17183 25774 6) (leaf 17189 25783 6)) (fork (leaf 17191 25786 6) (leaf 17203 25804 6))) (fork (fork (leaf 17207 25810 6) (leaf 17209 25813 6)) (fork (leaf 17231 25846 6) (leaf 17239 25858 6)))))))

def group31 : Plan :=
  Plan.group 148902024 159865080
    (fork (fork (fork (fork (fork (fork (leaf 17257 25885 6) (leaf 17291 25936 6)) (fork (leaf 17293 25939 6) (leaf 17299 25948 6))) (fork (fork (leaf 17317 25975 6) (leaf 17321 25981 6)) (fork (leaf 17327 25990 6) (leaf 17333 25999 6)))) (fork (fork (fork (leaf 17341 26011 6) (leaf 17351 26026 6)) (fork (leaf 17359 26038 6) (leaf 17377 26065 6))) (fork (fork (leaf 17383 26074 6) (leaf 17387 26080 6)) (fork (leaf 17389 26083 6) (leaf 17393 26089 6))))) (fork (fork (fork (fork (leaf 17401 26101 6) (leaf 17417 26125 6)) (fork (leaf 17419 26128 6) (leaf 17431 26146 6))) (fork (fork (leaf 17443 26164 6) (leaf 17449 26173 6)) (fork (leaf 17467 26200 6) (leaf 17471 26206 6)))) (fork (fork (fork (leaf 17477 26215 6) (leaf 17483 26224 6)) (fork (leaf 17489 26233 6) (leaf 17491 26236 6))) (fork (fork (leaf 17497 26245 6) (leaf 17509 26263 6)) (fork (leaf 17519 26278 6) (leaf 17539 26308 6)))))) (fork (fork (fork (fork (fork (leaf 17551 26326 6) (leaf 17569 26353 6)) (fork (leaf 17573 26359 6) (leaf 17579 26368 6))) (fork (fork (leaf 17581 26371 6) (leaf 17597 26395 6)) (fork (leaf 17599 26398 6) (leaf 17609 26413 6)))) (fork (fork (fork (leaf 17623 26434 6) (leaf 17627 26440 6)) (fork (leaf 17657 26485 6) (leaf 17659 26488 6))) (fork (fork (leaf 17669 26503 6) (leaf 17681 26521 6)) (fork (leaf 17683 26524 6) (leaf 17707 26560 6))))) (fork (fork (fork (fork (leaf 17713 26569 6) (leaf 17729 26593 6)) (fork (leaf 17737 26605 6) (leaf 17747 26620 6))) (fork (fork (leaf 17749 26623 6) (leaf 17761 26641 6)) (fork (leaf 17783 26674 6) (leaf 17789 26683 6)))) (fork (fork (fork (leaf 17791 26686 6) (leaf 17807 26710 6)) (fork (leaf 17827 26740 6) (leaf 17837 26755 6))) (fork (fork (leaf 17839 26758 6) (leaf 17851 26776 6)) (fork (leaf 17863 26794 6) (leaf 17881 26821 6)))))))

def group32 : Plan :=
  Plan.group 160043940 170072124
    (fork (fork (fork (fork (fork (fork (leaf 17891 26836 6) (leaf 17903 26854 6)) (fork (leaf 17909 26863 6) (leaf 17911 26866 6))) (fork (fork (leaf 17921 26881 6) (leaf 17923 26884 6)) (fork (leaf 17929 26893 6) (leaf 17939 26908 6)))) (fork (fork (fork (leaf 17957 26935 6) (leaf 17959 26938 6)) (fork (leaf 17971 26956 6) (leaf 17977 26965 6))) (fork (fork (leaf 17981 26971 6) (leaf 17987 26980 6)) (fork (leaf 17989 26983 6) (leaf 18013 27019 6))))) (fork (fork (fork (fork (leaf 18041 27061 6) (leaf 18043 27064 6)) (fork (leaf 18047 27070 6) (leaf 18049 27073 6))) (fork (fork (leaf 18059 27088 6) (leaf 18061 27091 6)) (fork (leaf 18077 27115 6) (leaf 18089 27133 6)))) (fork (fork (fork (leaf 18097 27145 6) (leaf 18119 27178 6)) (fork (leaf 18121 27181 6) (leaf 18127 27190 6))) (fork (fork (leaf 18131 27196 6) (leaf 18133 27199 6)) (fork (leaf 18143 27214 6) (leaf 18149 27223 6)))))) (fork (fork (fork (fork (fork (leaf 18169 27253 6) (leaf 18181 27271 6)) (fork (leaf 18191 27286 6) (leaf 18199 27298 6))) (fork (fork (leaf 18211 27316 6) (leaf 18217 27325 6)) (fork (leaf 18223 27334 6) (leaf 18229 27343 6)))) (fork (fork (fork (leaf 18233 27349 6) (leaf 18251 27376 6)) (fork (leaf 18253 27379 6) (leaf 18257 27385 6))) (fork (fork (leaf 18269 27403 6) (leaf 18287 27430 6)) (fork (leaf 18289 27433 6) (leaf 18301 27451 6))))) (fork (fork (fork (fork (leaf 18307 27460 6) (leaf 18311 27466 6)) (fork (leaf 18313 27469 6) (leaf 18329 27493 6))) (fork (fork (leaf 18341 27511 6) (leaf 18353 27529 6)) (fork (leaf 18367 27550 6) (leaf 18371 27556 6)))) (fork (fork (fork (leaf 18379 27568 6) (leaf 18397 27595 6)) (fork (leaf 18401 27601 6) (leaf 18413 27619 6))) (fork (fork (leaf 18427 27640 6) (leaf 18433 27649 6)) (fork (leaf 18439 27658 6) (leaf 18443 27664 6)))))))

def group33 : Plan :=
  Plan.group 170219700 184454424
    (fork (fork (fork (fork (fork (fork (leaf 18451 27676 6) (leaf 18457 27685 6)) (fork (leaf 18461 27691 6) (leaf 18481 27721 6))) (fork (fork (leaf 18493 27739 6) (leaf 18503 27754 6)) (fork (leaf 18517 27775 6) (leaf 18521 27781 6)))) (fork (fork (fork (leaf 18523 27784 6) (leaf 18539 27808 6)) (fork (leaf 18541 27811 6) (leaf 18553 27829 6))) (fork (fork (leaf 18583 27874 6) (leaf 18587 27880 6)) (fork (leaf 18593 27889 6) (leaf 18617 27925 6))))) (fork (fork (fork (fork (leaf 18637 27955 6) (leaf 18661 27991 6)) (fork (leaf 18671 28006 6) (leaf 18679 28018 6))) (fork (fork (leaf 18691 28036 6) (leaf 18701 28051 6)) (fork (leaf 18713 28069 6) (leaf 18719 28078 6)))) (fork (fork (fork (leaf 18731 28096 6) (leaf 18743 28114 6)) (fork (leaf 18749 28123 6) (leaf 18757 28135 6))) (fork (fork (leaf 18773 28159 6) (leaf 18787 28180 6)) (fork (leaf 18793 28189 6) (leaf 18797 28195 6)))))) (fork (fork (fork (fork (fork (leaf 18803 28204 6) (leaf 18839 28258 6)) (fork (leaf 18859 28288 6) (leaf 18869 28303 6))) (fork (fork (leaf 18899 28348 6) (leaf 18911 28366 6)) (fork (leaf 18913 28369 6) (leaf 18917 28375 6)))) (fork (fork (fork (leaf 18919 28378 6) (leaf 18947 28420 6)) (fork (leaf 18959 28438 6) (leaf 18973 28459 6))) (fork (fork (leaf 18979 28468 6) (leaf 19001 28501 6)) (fork (leaf 19009 28513 6) (leaf 19013 28519 6))))) (fork (fork (fork (fork (leaf 19031 28546 6) (leaf 19037 28555 6)) (fork (leaf 19051 28576 6) (leaf 19069 28603 6))) (fork (fork (leaf 19073 28609 6) (leaf 19079 28618 6)) (fork (leaf 19081 28621 6) (leaf 19087 28630 6)))) (fork (fork (fork (leaf 19121 28681 6) (leaf 19139 28708 6)) (fork (leaf 19141 28711 6) (leaf 19157 28735 6))) (fork (fork (leaf 19163 28744 6) (leaf 19181 28771 6)) (fork (leaf 19183 28774 6) (leaf 19207 28810 6)))))))

def group34 : Plan :=
  Plan.group 184531260 196039800
    (fork (fork (fork (fork (fork (fork (leaf 19211 28816 6) (leaf 19213 28819 6)) (fork (leaf 19219 28828 6) (leaf 19231 28846 6))) (fork (fork (leaf 19237 28855 6) (leaf 19249 28873 6)) (fork (leaf 19259 28888 6) (leaf 19267 28900 6)))) (fork (fork (fork (leaf 19273 28909 6) (leaf 19289 28933 6)) (fork (leaf 19301 28951 6) (leaf 19309 28963 6))) (fork (fork (leaf 19319 28978 6) (leaf 19333 28999 6)) (fork (leaf 19373 29059 6) (leaf 19379 29068 6))))) (fork (fork (fork (fork (leaf 19381 29071 6) (leaf 19387 29080 6)) (fork (leaf 19391 29086 6) (leaf 19403 29104 6))) (fork (fork (leaf 19417 29125 6) (leaf 19421 29131 6)) (fork (leaf 19423 29134 6) (leaf 19427 29140 6)))) (fork (fork (fork (leaf 19429 29143 6) (leaf 19433 29149 6)) (fork (leaf 19441 29161 6) (leaf 19447 29170 6))) (fork (fork (leaf 19457 29185 6) (leaf 19463 29194 6)) (fork (leaf 19469 29203 6) (leaf 19471 29206 6)))))) (fork (fork (fork (fork (fork (leaf 19477 29215 6) (leaf 19483 29224 6)) (fork (leaf 19489 29233 6) (leaf 19501 29251 6))) (fork (fork (leaf 19507 29260 6) (leaf 19531 29296 6)) (fork (leaf 19541 29311 6) (leaf 19543 29314 6)))) (fork (fork (fork (leaf 19553 29329 6) (leaf 19559 29338 6)) (fork (leaf 19571 29356 6) (leaf 19577 29365 6))) (fork (fork (leaf 19583 29374 6) (leaf 19597 29395 6)) (fork (leaf 19603 29404 6) (leaf 19609 29413 6))))) (fork (fork (fork (fork (leaf 19661 29491 6) (leaf 19681 29521 6)) (fork (leaf 19687 29530 6) (leaf 19697 29545 6))) (fork (fork (leaf 19699 29548 6) (leaf 19709 29563 6)) (fork (leaf 19717 29575 6) (leaf 19727 29590 6)))) (fork (fork (fork (leaf 19739 29608 6) (leaf 19751 29626 6)) (fork (leaf 19753 29629 6) (leaf 19759 29638 6))) (fork (fork (leaf 19763 29644 6) (leaf 19777 29665 6)) (fork (leaf 19793 29689 6) (leaf 19801 29701 6)))))))

def group35 : Plan :=
  Plan.group 196277484 208059600
    (fork (fork (fork (fork (fork (fork (leaf 19813 29719 6) (leaf 19819 29728 6)) (fork (leaf 19841 29761 6) (leaf 19843 29764 6))) (fork (fork (leaf 19853 29779 6) (leaf 19861 29791 6)) (fork (leaf 19867 29800 6) (leaf 19889 29833 6)))) (fork (fork (fork (leaf 19891 29836 6) (leaf 19913 29869 6)) (fork (leaf 19919 29878 6) (leaf 19927 29890 6))) (fork (fork (leaf 19937 29905 6) (leaf 19949 29923 6)) (fork (leaf 19961 29941 6) (leaf 19963 29944 6))))) (fork (fork (fork (fork (leaf 19973 29959 6) (leaf 19979 29968 6)) (fork (leaf 19991 29986 6) (leaf 19993 29989 6))) (fork (fork (leaf 19997 29995 6) (leaf 20011 30016 6)) (fork (leaf 20021 30031 6) (leaf 20023 30034 6)))) (fork (fork (fork (leaf 20029 30043 6) (leaf 20047 30070 6)) (fork (leaf 20051 30076 6) (leaf 20063 30094 6))) (fork (fork (leaf 20071 30106 6) (leaf 20089 30133 6)) (fork (leaf 20101 30151 6) (leaf 20107 30160 6)))))) (fork (fork (fork (fork (fork (leaf 20113 30169 6) (leaf 20117 30175 6)) (fork (leaf 20123 30184 6) (leaf 20129 30193 6))) (fork (fork (leaf 20143 30214 6) (leaf 20147 30220 6)) (fork (leaf 20149 30223 6) (leaf 20161 30241 6)))) (fork (fork (fork (leaf 20173 30259 6) (leaf 20177 30265 6)) (fork (leaf 20183 30274 6) (leaf 20201 30301 6))) (fork (fork (leaf 20219 30328 6) (leaf 20231 30346 6)) (fork (leaf 20233 30349 6) (leaf 20249 30373 6))))) (fork (fork (fork (fork (leaf 20261 30391 6) (leaf 20269 30403 6)) (fork (leaf 20287 30430 6) (leaf 20297 30445 6))) (fork (fork (leaf 20323 30484 6) (leaf 20327 30490 6)) (fork (leaf 20333 30499 6) (leaf 20341 30511 6)))) (fork (fork (fork (leaf 20347 30520 6) (leaf 20353 30529 6)) (fork (leaf 20357 30535 6) (leaf 20359 30538 6))) (fork (fork (leaf 20369 30553 6) (leaf 20389 30583 6)) (fork (leaf 20393 30589 6) (leaf 20399 30598 6)))))))

def group36 : Plan :=
  Plan.group 208222824 221782860
    (fork (fork (fork (fork (fork (fork (leaf 20407 30610 6) (leaf 20411 30616 6)) (fork (leaf 20431 30646 6) (leaf 20441 30661 6))) (fork (fork (leaf 20443 30664 6) (leaf 20477 30715 6)) (fork (leaf 20479 30718 6) (leaf 20483 30724 6)))) (fork (fork (fork (leaf 20507 30760 6) (leaf 20509 30763 6)) (fork (leaf 20521 30781 6) (leaf 20533 30799 6))) (fork (fork (leaf 20543 30814 6) (leaf 20549 30823 6)) (fork (leaf 20551 30826 6) (leaf 20563 30844 6))))) (fork (fork (fork (fork (leaf 20593 30889 6) (leaf 20599 30898 6)) (fork (leaf 20611 30916 6) (leaf 20627 30940 6))) (fork (fork (leaf 20639 30958 6) (leaf 20641 30961 6)) (fork (leaf 20663 30994 6) (leaf 20681 31021 6)))) (fork (fork (fork (leaf 20693 31039 6) (leaf 20707 31060 6)) (fork (leaf 20717 31075 6) (leaf 20719 31078 6))) (fork (fork (leaf 20731 31096 6) (leaf 20743 31114 6)) (fork (leaf 20747 31120 6) (leaf 20749 31123 6)))))) (fork (fork (fork (fork (fork (leaf 20753 31129 6) (leaf 20759 31138 6)) (fork (leaf 20771 31156 6) (leaf 20773 31159 6))) (fork (fork (leaf 20789 31183 6) (leaf 20807 31210 6)) (fork (leaf 20809 31213 6) (leaf 20849 31273 6)))) (fork (fork (fork (leaf 20857 31285 6) (leaf 20873 31309 6)) (fork (leaf 20879 31318 6) (leaf 20887 31330 6))) (fork (fork (leaf 20897 31345 6) (leaf 20899 31348 6)) (fork (leaf 20903 31354 6) (leaf 20921 31381 6))))) (fork (fork (fork (fork (leaf 20929 31393 6) (leaf 20939 31408 6)) (fork (leaf 20947 31420 6) (leaf 20959 31438 6))) (fork (fork (leaf 20963 31444 6) (leaf 20981 31471 6)) (fork (leaf 20983 31474 6) (leaf 21001 31501 6)))) (fork (fork (fork (leaf 21011 31516 6) (leaf 21013 31519 6)) (fork (leaf 21017 31525 6) (leaf 21019 31528 6))) (fork (fork (leaf 21023 31534 6) (leaf 21031 31546 6)) (fork (leaf 21059 31588 6) (leaf 21061 31591 6)))))))

def group37 : Plan :=
  Plan.group 221909244 234859464
    (fork (fork (fork (fork (fork (fork (leaf 21067 31600 6) (leaf 21089 31633 6)) (fork (leaf 21101 31651 6) (leaf 21107 31660 6))) (fork (fork (leaf 21121 31681 6) (leaf 21139 31708 6)) (fork (leaf 21143 31714 6) (leaf 21149 31723 6)))) (fork (fork (fork (leaf 21157 31735 6) (leaf 21163 31744 6)) (fork (leaf 21169 31753 6) (leaf 21179 31768 6))) (fork (fork (leaf 21187 31780 6) (leaf 21191 31786 6)) (fork (leaf 21193 31789 6) (leaf 21211 31816 6))))) (fork (fork (fork (fork (leaf 21221 31831 6) (leaf 21227 31840 6)) (fork (leaf 21247 31870 6) (leaf 21269 31903 6))) (fork (fork (leaf 21277 31915 6) (leaf 21283 31924 6)) (fork (leaf 21313 31969 6) (leaf 21317 31975 6)))) (fork (fork (fork (leaf 21319 31978 6) (leaf 21323 31984 6)) (fork (leaf 21341 32011 6) (leaf 21347 32020 6))) (fork (fork (leaf 21377 32065 6) (leaf 21379 32068 6)) (fork (leaf 21383 32074 6) (leaf 21391 32086 6)))))) (fork (fork (fork (fork (fork (leaf 21397 32095 6) (leaf 21401 32101 6)) (fork (leaf 21407 32110 6) (leaf 21419 32128 6))) (fork (fork (leaf 21433 32149 6) (leaf 21467 32200 6)) (fork (leaf 21481 32221 6) (leaf 21487 32230 6)))) (fork (fork (fork (leaf 21491 32236 6) (leaf 21493 32239 6)) (fork (leaf 21499 32248 6) (leaf 21503 32254 6))) (fork (fork (leaf 21517 32275 6) (leaf 21521 32281 6)) (fork (leaf 21523 32284 6) (leaf 21529 32293 6))))) (fork (fork (fork (fork (leaf 21557 32335 6) (leaf 21559 32338 6)) (fork (leaf 21563 32344 6) (leaf 21569 32353 6))) (fork (fork (leaf 21577 32365 6) (leaf 21587 32380 6)) (fork (leaf 21589 32383 6) (leaf 21599 32398 6)))) (fork (fork (fork (leaf 21601 32401 6) (leaf 21611 32416 6)) (fork (leaf 21613 32419 6) (leaf 21617 32425 6))) (fork (fork (leaf 21647 32470 6) (leaf 21649 32473 6)) (fork (leaf 21661 32491 6) (leaf 21673 32509 6)))))))

def group38 : Plan :=
  Plan.group 235076244 248266044
    (fork (fork (fork (fork (fork (fork (leaf 21683 32524 6) (leaf 21701 32551 6)) (fork (leaf 21713 32569 6) (leaf 21727 32590 6))) (fork (fork (leaf 21737 32605 6) (leaf 21739 32608 6)) (fork (leaf 21751 32626 6) (leaf 21757 32635 6)))) (fork (fork (fork (leaf 21767 32650 6) (leaf 21773 32659 6)) (fork (leaf 21787 32680 6) (leaf 21799 32698 6))) (fork (fork (leaf 21803 32704 6) (leaf 21817 32725 6)) (fork (leaf 21821 32731 6) (leaf 21839 32758 6))))) (fork (fork (fork (fork (leaf 21841 32761 6) (leaf 21851 32776 6)) (fork (leaf 21859 32788 6) (leaf 21863 32794 6))) (fork (fork (leaf 21871 32806 6) (leaf 21881 32821 6)) (fork (leaf 21893 32839 6) (leaf 21911 32866 6)))) (fork (fork (fork (leaf 21929 32893 6) (leaf 21937 32905 6)) (fork (leaf 21943 32914 6) (leaf 21961 32941 6))) (fork (fork (leaf 21977 32965 6) (leaf 21991 32986 6)) (fork (leaf 21997 32995 6) (leaf 22003 33004 6)))))) (fork (fork (fork (fork (fork (leaf 22013 33019 6) (leaf 22027 33040 6)) (fork (leaf 22031 33046 6) (leaf 22037 33055 6))) (fork (fork (leaf 22039 33058 6) (leaf 22051 33076 6)) (fork (leaf 22063 33094 6) (leaf 22067 33100 6)))) (fork (fork (fork (leaf 22073 33109 6) (leaf 22079 33118 6)) (fork (leaf 22091 33136 6) (leaf 22093 33139 6))) (fork (fork (leaf 22109 33163 6) (leaf 22111 33166 6)) (fork (leaf 22123 33184 6) (leaf 22129 33193 6))))) (fork (fork (fork (fork (leaf 22133 33199 6) (leaf 22147 33220 6)) (fork (leaf 22153 33229 6) (leaf 22157 33235 6))) (fork (fork (leaf 22159 33238 6) (leaf 22171 33256 6)) (fork (leaf 22189 33283 6) (leaf 22193 33289 6)))) (fork (fork (fork (leaf 22229 33343 6) (leaf 22247 33370 6)) (fork (leaf 22259 33388 6) (leaf 22271 33406 6))) (fork (fork (leaf 22273 33409 6) (leaf 22277 33415 6)) (fork (leaf 22279 33418 6) (leaf 22283 33424 6)))))))

def group39 : Plan :=
  Plan.group 248444340 263603760
    (fork (fork (fork (fork (fork (fork (leaf 22291 33436 6) (leaf 22303 33454 6)) (fork (leaf 22307 33460 6) (leaf 22343 33514 6))) (fork (fork (leaf 22349 33523 6) (leaf 22367 33550 6)) (fork (leaf 22369 33553 6) (leaf 22381 33571 6)))) (fork (fork (fork (leaf 22391 33586 6) (leaf 22397 33595 6)) (fork (leaf 22409 33613 6) (leaf 22433 33649 6))) (fork (fork (leaf 22441 33661 6) (leaf 22447 33670 6)) (fork (leaf 22453 33679 6) (leaf 22469 33703 6))))) (fork (fork (fork (fork (leaf 22481 33721 6) (leaf 22483 33724 6)) (fork (leaf 22501 33751 6) (leaf 22511 33766 6))) (fork (fork (leaf 22531 33796 6) (leaf 22541 33811 6)) (fork (leaf 22543 33814 6) (leaf 22549 33823 6)))) (fork (fork (fork (leaf 22567 33850 6) (leaf 22571 33856 6)) (fork (leaf 22573 33859 6) (leaf 22613 33919 6))) (fork (fork (leaf 22619 33928 6) (leaf 22621 33931 6)) (fork (leaf 22637 33955 6) (leaf 22639 33958 6)))))) (fork (fork (fork (fork (fork (leaf 22643 33964 6) (leaf 22651 33976 6)) (fork (leaf 22669 34003 6) (leaf 22679 34018 6))) (fork (fork (leaf 22691 34036 6) (leaf 22697 34045 6)) (fork (leaf 22699 34048 6) (leaf 22709 34063 6)))) (fork (fork (fork (leaf 22717 34075 6) (leaf 22721 34081 6)) (fork (leaf 22727 34090 6) (leaf 22739 34108 6))) (fork (fork (leaf 22741 34111 6) (leaf 22751 34126 6)) (fork (leaf 22769 34153 6) (leaf 22777 34165 6))))) (fork (fork (fork (fork (leaf 22783 34174 6) (leaf 22787 34180 6)) (fork (leaf 22807 34210 6) (leaf 22811 34216 6))) (fork (fork (leaf 22817 34225 6) (leaf 22853 34279 6)) (fork (leaf 22859 34288 6) (leaf 22861 34291 6)))) (fork (fork (fork (leaf 22871 34306 6) (leaf 22877 34315 6)) (fork (leaf 22901 34351 6) (leaf 22907 34360 6))) (fork (fork (leaf 22921 34381 6) (leaf 22937 34405 6)) (fork (leaf 22943 34414 6) (leaf 22961 34441 6)))))))

def group40 : Plan :=
  Plan.group 263649684 278456400
    (fork (fork (fork (fork (fork (fork (leaf 22963 34444 6) (leaf 22973 34459 6)) (fork (leaf 22993 34489 6) (leaf 23003 34504 6))) (fork (fork (leaf 23011 34516 6) (leaf 23017 34525 6)) (fork (leaf 23021 34531 6) (leaf 23027 34540 6)))) (fork (fork (fork (leaf 23029 34543 6) (leaf 23039 34558 6)) (fork (leaf 23041 34561 6) (leaf 23053 34579 6))) (fork (fork (leaf 23057 34585 6) (leaf 23059 34588 6)) (fork (leaf 23063 34594 6) (leaf 23071 34606 6))))) (fork (fork (fork (fork (leaf 23081 34621 6) (leaf 23087 34630 6)) (fork (leaf 23099 34648 6) (leaf 23117 34675 6))) (fork (fork (leaf 23131 34696 6) (leaf 23143 34714 6)) (fork (leaf 23159 34738 6) (leaf 23167 34750 6)))) (fork (fork (fork (leaf 23173 34759 6) (leaf 23189 34783 6)) (fork (leaf 23197 34795 6) (leaf 23201 34801 6))) (fork (fork (leaf 23203 34804 6) (leaf 23209 34813 6)) (fork (leaf 23227 34840 6) (leaf 23251 34876 6)))))) (fork (fork (fork (fork (fork (leaf 23269 34903 6) (leaf 23279 34918 6)) (fork (leaf 23291 34936 6) (leaf 23293 34939 6))) (fork (fork (leaf 23297 34945 6) (leaf 23311 34966 6)) (fork (leaf 23321 34981 6) (leaf 23327 34990 6)))) (fork (fork (fork (leaf 23333 34999 6) (leaf 23339 35008 6)) (fork (leaf 23357 35035 6) (leaf 23369 35053 6))) (fork (fork (leaf 23371 35056 6) (leaf 23399 35098 6)) (fork (leaf 23417 35125 6) (leaf 23431 35146 6))))) (fork (fork (fork (fork (leaf 23447 35170 6) (leaf 23459 35188 6)) (fork (leaf 23473 35209 6) (leaf 23497 35245 6))) (fork (fork (leaf 23509 35263 6) (leaf 23531 35296 6)) (fork (leaf 23537 35305 6) (leaf 23539 35308 6)))) (fork (fork (fork (leaf 23549 35323 6) (leaf 23557 35335 6)) (fork (leaf 23561 35341 6) (leaf 23563 35344 6))) (fork (fork (leaf 23567 35350 6) (leaf 23581 35371 6)) (fork (leaf 23593 35389 6) (leaf 23599 35398 6)))))))

def group41 : Plan :=
  Plan.group 278550804 291635400
    (fork (fork (fork (fork (fork (fork (leaf 23603 35404 6) (leaf 23609 35413 6)) (fork (leaf 23623 35434 6) (leaf 23627 35440 6))) (fork (fork (leaf 23629 35443 6) (leaf 23633 35449 6)) (fork (leaf 23663 35494 6) (leaf 23669 35503 6)))) (fork (fork (fork (leaf 23671 35506 6) (leaf 23677 35515 6)) (fork (leaf 23687 35530 6) (leaf 23689 35533 6))) (fork (fork (leaf 23719 35578 6) (leaf 23741 35611 6)) (fork (leaf 23743 35614 6) (leaf 23747 35620 6))))) (fork (fork (fork (fork (leaf 23753 35629 6) (leaf 23761 35641 6)) (fork (leaf 23767 35650 6) (leaf 23773 35659 6))) (fork (fork (leaf 23789 35683 6) (leaf 23801 35701 6)) (fork (leaf 23813 35719 6) (leaf 23819 35728 6)))) (fork (fork (fork (leaf 23827 35740 6) (leaf 23831 35746 6)) (fork (leaf 23833 35749 6) (leaf 23857 35785 6))) (fork (fork (leaf 23869 35803 6) (leaf 23873 35809 6)) (fork (leaf 23879 35818 6) (leaf 23887 35830 6)))))) (fork (fork (fork (fork (fork (leaf 23893 35839 6) (leaf 23899 35848 6)) (fork (leaf 23909 35863 6) (leaf 23911 35866 6))) (fork (fork (leaf 23917 35875 6) (leaf 23929 35893 6)) (fork (leaf 23957 35935 6) (leaf 23971 35956 6)))) (fork (fork (fork (leaf 23977 35965 6) (leaf 23981 35971 6)) (fork (leaf 23993 35989 6) (leaf 24001 36001 6))) (fork (fork (leaf 24007 36010 6) (leaf 24019 36028 6)) (fork (leaf 24023 36034 6) (leaf 24029 36043 6))))) (fork (fork (fork (fork (leaf 24043 36064 6) (leaf 24049 36073 6)) (fork (leaf 24061 36091 6) (leaf 24071 36106 6))) (fork (fork (leaf 24077 36115 6) (leaf 24083 36124 6)) (fork (leaf 24091 36136 6) (leaf 24097 36145 6)))) (fork (fork (fork (leaf 24103 36154 6) (leaf 24107 36160 6)) (fork (leaf 24109 36163 6) (leaf 24113 36169 6))) (fork (fork (leaf 24121 36181 6) (leaf 24133 36199 6)) (fork (leaf 24137 36205 6) (leaf 24151 36226 6)))))))

def group42 : Plan :=
  Plan.group 292070280 310428444
    (fork (fork (fork (fork (fork (fork (leaf 24169 36253 6) (leaf 24179 36268 6)) (fork (leaf 24181 36271 6) (leaf 24197 36295 6))) (fork (fork (leaf 24203 36304 6) (leaf 24223 36334 6)) (fork (leaf 24229 36343 6) (leaf 24239 36358 6)))) (fork (fork (fork (leaf 24247 36370 6) (leaf 24251 36376 6)) (fork (leaf 24281 36421 6) (leaf 24317 36475 6))) (fork (fork (leaf 24329 36493 6) (leaf 24337 36505 6)) (fork (leaf 24359 36538 6) (leaf 24371 36556 6))))) (fork (fork (fork (fork (leaf 24373 36559 6) (leaf 24379 36568 6)) (fork (leaf 24391 36586 6) (leaf 24407 36610 6))) (fork (fork (leaf 24413 36619 6) (leaf 24419 36628 6)) (fork (leaf 24421 36631 6) (leaf 24439 36658 6)))) (fork (fork (fork (leaf 24443 36664 6) (leaf 24469 36703 6)) (fork (leaf 24473 36709 6) (leaf 24481 36721 6))) (fork (fork (leaf 24499 36748 6) (leaf 24509 36763 6)) (fork (leaf 24517 36775 6) (leaf 24527 36790 6)))))) (fork (fork (fork (fork (fork (leaf 24533 36799 6) (leaf 24547 36820 6)) (fork (leaf 24551 36826 6) (leaf 24571 36856 6))) (fork (fork (leaf 24593 36889 6) (leaf 24611 36916 6)) (fork (leaf 24623 36934 6) (leaf 24631 36946 6)))) (fork (fork (fork (leaf 24659 36988 6) (leaf 24671 37006 6)) (fork (leaf 24677 37015 6) (leaf 24683 37024 6))) (fork (fork (leaf 24691 37036 6) (leaf 24697 37045 6)) (fork (leaf 24709 37063 6) (leaf 24733 37099 6))))) (fork (fork (fork (fork (leaf 24749 37123 6) (leaf 24763 37144 6)) (fork (leaf 24767 37150 6) (leaf 24781 37171 6))) (fork (fork (leaf 24793 37189 6) (leaf 24799 37198 6)) (fork (leaf 24809 37213 6) (leaf 24821 37231 6)))) (fork (fork (fork (leaf 24841 37261 6) (leaf 24847 37270 6)) (fork (leaf 24851 37276 6) (leaf 24859 37288 6))) (fork (fork (leaf 24877 37315 6) (leaf 24889 37333 6)) (fork (leaf 24907 37360 6) (leaf 24917 37375 6)))))))

def group43 : Plan :=
  Plan.group 310478280 327244944
    (fork (fork (fork (fork (fork (fork (leaf 24919 37378 6) (leaf 24923 37384 6)) (fork (leaf 24943 37414 6) (leaf 24953 37429 6))) (fork (fork (leaf 24967 37450 6) (leaf 24971 37456 6)) (fork (leaf 24977 37465 6) (leaf 24979 37468 6)))) (fork (fork (fork (leaf 24989 37483 6) (leaf 25013 37519 6)) (fork (leaf 25031 37546 6) (leaf 25033 37549 6))) (fork (fork (leaf 25037 37555 6) (leaf 25057 37585 6)) (fork (leaf 25073 37609 6) (leaf 25087 37630 6))))) (fork (fork (fork (fork (leaf 25097 37645 6) (leaf 25111 37666 6)) (fork (leaf 25117 37675 6) (leaf 25121 37681 6))) (fork (fork (leaf 25127 37690 6) (leaf 25147 37720 6)) (fork (leaf 25153 37729 6) (leaf 25163 37744 6)))) (fork (fork (fork (leaf 25169 37753 6) (leaf 25171 37756 6)) (fork (leaf 25183 37774 6) (leaf 25189 37783 6))) (fork (fork (leaf 25219 37828 6) (leaf 25229 37843 6)) (fork (leaf 25237 37855 6) (leaf 25243 37864 6)))))) (fork (fork (fork (fork (fork (leaf 25247 37870 6) (leaf 25253 37879 6)) (fork (leaf 25261 37891 6) (leaf 25301 37951 6))) (fork (fork (leaf 25303 37954 6) (leaf 25307 37960 6)) (fork (leaf 25309 37963 6) (leaf 25321 37981 6)))) (fork (fork (fork (leaf 25339 38008 6) (leaf 25343 38014 6)) (fork (leaf 25349 38023 6) (leaf 25357 38035 6))) (fork (fork (leaf 25367 38050 6) (leaf 25373 38059 6)) (fork (leaf 25391 38086 6) (leaf 25409 38113 6))))) (fork (fork (fork (fork (leaf 25411 38116 6) (leaf 25423 38134 6)) (fork (leaf 25439 38158 6) (leaf 25447 38170 6))) (fork (fork (leaf 25453 38179 6) (leaf 25457 38185 6)) (fork (leaf 25463 38194 6) (leaf 25469 38203 6)))) (fork (fork (fork (leaf 25471 38206 6) (leaf 25523 38284 6)) (fork (leaf 25537 38305 6) (leaf 25541 38311 6))) (fork (fork (leaf 25561 38341 6) (leaf 25577 38365 6)) (fork (leaf 25579 38368 6) (leaf 25583 38374 6)))))))

def group44 : Plan :=
  Plan.group 327398460 343455840
    (fork (fork (fork (fork (fork (fork (leaf 25589 38383 6) (leaf 25601 38401 6)) (fork (leaf 25603 38404 6) (leaf 25609 38413 6))) (fork (fork (leaf 25621 38431 6) (leaf 25633 38449 6)) (fork (leaf 25639 38458 6) (leaf 25643 38464 6)))) (fork (fork (fork (leaf 25657 38485 6) (leaf 25667 38500 6)) (fork (leaf 25673 38509 6) (leaf 25679 38518 6))) (fork (fork (leaf 25693 38539 6) (leaf 25703 38554 6)) (fork (leaf 25717 38575 6) (leaf 25733 38599 6))))) (fork (fork (fork (fork (leaf 25741 38611 6) (leaf 25747 38620 6)) (fork (leaf 25759 38638 6) (leaf 25763 38644 6))) (fork (fork (leaf 25771 38656 6) (leaf 25793 38689 6)) (fork (leaf 25799 38698 6) (leaf 25801 38701 6)))) (fork (fork (fork (leaf 25819 38728 6) (leaf 25841 38761 6)) (fork (leaf 25847 38770 6) (leaf 25849 38773 6))) (fork (fork (leaf 25867 38800 6) (leaf 25873 38809 6)) (fork (leaf 25889 38833 6) (leaf 25903 38854 6)))))) (fork (fork (fork (fork (fork (leaf 25913 38869 6) (leaf 25919 38878 6)) (fork (leaf 25931 38896 6) (leaf 25933 38899 6))) (fork (fork (leaf 25939 38908 6) (leaf 25943 38914 6)) (fork (leaf 25951 38926 6) (leaf 25969 38953 6)))) (fork (fork (fork (leaf 25981 38971 6) (leaf 25997 38995 6)) (fork (leaf 25999 38998 6) (leaf 26003 39004 6))) (fork (fork (leaf 26017 39025 6) (leaf 26021 39031 6)) (fork (leaf 26029 39043 6) (leaf 26041 39061 6))))) (fork (fork (fork (fork (leaf 26053 39079 6) (leaf 26083 39124 6)) (fork (leaf 26099 39148 6) (leaf 26107 39160 6))) (fork (fork (leaf 26111 39166 6) (leaf 26113 39169 6)) (fork (leaf 26119 39178 6) (leaf 26141 39211 6)))) (fork (fork (fork (leaf 26153 39229 6) (leaf 26161 39241 6)) (fork (leaf 26171 39256 6) (leaf 26177 39265 6))) (fork (fork (leaf 26183 39274 6) (leaf 26189 39283 6)) (fork (leaf 26203 39304 6) (leaf 26209 39313 6)))))))

def group45 : Plan :=
  Plan.group 343927764 360434400
    (fork (fork (fork (fork (fork (fork (leaf 26227 39340 6) (leaf 26237 39355 6)) (fork (leaf 26249 39373 6) (leaf 26251 39376 6))) (fork (fork (leaf 26261 39391 6) (leaf 26263 39394 6)) (fork (leaf 26267 39400 6) (leaf 26293 39439 6)))) (fork (fork (fork (leaf 26297 39445 6) (leaf 26309 39463 6)) (fork (leaf 26317 39475 6) (leaf 26321 39481 6))) (fork (fork (leaf 26339 39508 6) (leaf 26347 39520 6)) (fork (leaf 26357 39535 6) (leaf 26371 39556 6))))) (fork (fork (fork (fork (leaf 26387 39580 6) (leaf 26393 39589 6)) (fork (leaf 26399 39598 6) (leaf 26407 39610 6))) (fork (fork (leaf 26417 39625 6) (leaf 26423 39634 6)) (fork (leaf 26431 39646 6) (leaf 26437 39655 6)))) (fork (fork (fork (leaf 26449 39673 6) (leaf 26459 39688 6)) (fork (leaf 26479 39718 6) (leaf 26489 39733 6))) (fork (fork (leaf 26497 39745 6) (leaf 26501 39751 6)) (fork (leaf 26513 39769 6) (leaf 26539 39808 6)))))) (fork (fork (fork (fork (fork (leaf 26557 39835 6) (leaf 26561 39841 6)) (fork (leaf 26573 39859 6) (leaf 26591 39886 6))) (fork (fork (leaf 26597 39895 6) (leaf 26627 39940 6)) (fork (leaf 26633 39949 6) (leaf 26641 39961 6)))) (fork (fork (fork (leaf 26647 39970 6) (leaf 26669 40003 6)) (fork (leaf 26681 40021 6) (leaf 26683 40024 6))) (fork (fork (leaf 26687 40030 6) (leaf 26693 40039 6)) (fork (leaf 26699 40048 6) (leaf 26701 40051 6))))) (fork (fork (fork (fork (leaf 26711 40066 6) (leaf 26713 40069 6)) (fork (leaf 26717 40075 6) (leaf 26723 40084 6))) (fork (fork (leaf 26729 40093 6) (leaf 26731 40096 6)) (fork (leaf 26737 40105 6) (leaf 26759 40138 6)))) (fork (fork (fork (leaf 26777 40165 6) (leaf 26783 40174 6)) (fork (leaf 26801 40201 6) (leaf 26813 40219 6))) (fork (fork (leaf 26821 40231 6) (leaf 26833 40249 6)) (fork (leaf 26839 40258 6) (leaf 26849 40273 6)))))))

def group46 : Plan :=
  Plan.group 360756660 379253340
    (fork (fork (fork (fork (fork (fork (leaf 26861 40291 6) (leaf 26863 40294 6)) (fork (leaf 26879 40318 6) (leaf 26881 40321 6))) (fork (fork (leaf 26891 40336 6) (leaf 26893 40339 6)) (fork (leaf 26903 40354 6) (leaf 26921 40381 6)))) (fork (fork (fork (leaf 26927 40390 6) (leaf 26947 40420 6)) (fork (leaf 26951 40426 6) (leaf 26953 40429 6))) (fork (fork (leaf 26959 40438 6) (leaf 26981 40471 6)) (fork (leaf 26987 40480 6) (leaf 26993 40489 6))))) (fork (fork (fork (fork (leaf 27011 40516 6) (leaf 27017 40525 6)) (fork (leaf 27031 40546 6) (leaf 27043 40564 6))) (fork (fork (leaf 27059 40588 6) (leaf 27061 40591 6)) (fork (leaf 27067 40600 6) (leaf 27073 40609 6)))) (fork (fork (fork (leaf 27077 40615 6) (leaf 27091 40636 6)) (fork (leaf 27103 40654 6) (leaf 27107 40660 6))) (fork (fork (leaf 27109 40663 6) (leaf 27127 40690 6)) (fork (leaf 27143 40714 6) (leaf 27179 40768 6)))))) (fork (fork (fork (fork (fork (leaf 27191 40786 6) (leaf 27197 40795 6)) (fork (leaf 27211 40816 6) (leaf 27239 40858 6))) (fork (fork (leaf 27241 40861 6) (leaf 27253 40879 6)) (fork (leaf 27259 40888 6) (leaf 27271 40906 6)))) (fork (fork (fork (leaf 27277 40915 6) (leaf 27281 40921 6)) (fork (leaf 27283 40924 6) (leaf 27299 40948 6))) (fork (fork (leaf 27329 40993 6) (leaf 27337 41005 6)) (fork (leaf 27361 41041 6) (leaf 27367 41050 6))))) (fork (fork (fork (fork (leaf 27397 41095 6) (leaf 27407 41110 6)) (fork (leaf 27409 41113 6) (leaf 27427 41140 6))) (fork (fork (leaf 27431 41146 6) (leaf 27437 41155 6)) (fork (leaf 27449 41173 6) (leaf 27457 41185 6)))) (fork (fork (fork (leaf 27479 41218 6) (leaf 27481 41221 6)) (fork (leaf 27487 41230 6) (leaf 27509 41263 6))) (fork (fork (leaf 27527 41290 6) (leaf 27529 41293 6)) (fork (leaf 27539 41308 6) (leaf 27541 41311 6)))))))

def group47 : Plan :=
  Plan.group 379528800 397140744
    (fork (fork (fork (fork (fork (fork (leaf 27551 41326 6) (leaf 27581 41371 6)) (fork (leaf 27583 41374 6) (leaf 27611 41416 6))) (fork (fork (leaf 27617 41425 6) (leaf 27631 41446 6)) (fork (leaf 27647 41470 6) (leaf 27653 41479 6)))) (fork (fork (fork (leaf 27673 41509 6) (leaf 27689 41533 6)) (fork (leaf 27691 41536 6) (leaf 27697 41545 6))) (fork (fork (leaf 27701 41551 6) (leaf 27733 41599 6)) (fork (leaf 27737 41605 6) (leaf 27739 41608 6))))) (fork (fork (fork (fork (leaf 27743 41614 6) (leaf 27749 41623 6)) (fork (leaf 27751 41626 6) (leaf 27763 41644 6))) (fork (fork (leaf 27767 41650 6) (leaf 27773 41659 6)) (fork (leaf 27779 41668 6) (leaf 27791 41686 6)))) (fork (fork (fork (leaf 27793 41689 6) (leaf 27799 41698 6)) (fork (leaf 27803 41704 6) (leaf 27809 41713 6))) (fork (fork (leaf 27817 41725 6) (leaf 27823 41734 6)) (fork (leaf 27827 41740 6) (leaf 27847 41770 6)))))) (fork (fork (fork (fork (fork (leaf 27851 41776 6) (leaf 27883 41824 6)) (fork (leaf 27893 41839 6) (leaf 27901 41851 6))) (fork (fork (leaf 27917 41875 6) (leaf 27919 41878 6)) (fork (leaf 27941 41911 6) (leaf 27943 41914 6)))) (fork (fork (fork (leaf 27947 41920 6) (leaf 27953 41929 6)) (fork (leaf 27961 41941 6) (leaf 27967 41950 6))) (fork (fork (leaf 27983 41974 6) (leaf 27997 41995 6)) (fork (leaf 28001 42001 6) (leaf 28019 42028 6))))) (fork (fork (fork (fork (leaf 28027 42040 6) (leaf 28031 42046 6)) (fork (leaf 28051 42076 6) (leaf 28057 42085 6))) (fork (fork (leaf 28069 42103 6) (leaf 28081 42121 6)) (fork (leaf 28087 42130 6) (leaf 28097 42145 6)))) (fork (fork (fork (leaf 28099 42148 6) (leaf 28109 42163 6)) (fork (leaf 28111 42166 6) (leaf 28123 42184 6))) (fork (fork (leaf 28151 42226 6) (leaf 28163 42244 6)) (fork (leaf 28181 42271 6) (leaf 28183 42274 6)))))))

def group48 : Plan :=
  Plan.group 397648200 414921624
    (fork (fork (fork (fork (fork (fork (leaf 28201 42301 6) (leaf 28211 42316 6)) (fork (leaf 28219 42328 6) (leaf 28229 42343 6))) (fork (fork (leaf 28277 42415 6) (leaf 28279 42418 6)) (fork (leaf 28283 42424 6) (leaf 28289 42433 6)))) (fork (fork (fork (leaf 28297 42445 6) (leaf 28307 42460 6)) (fork (leaf 28309 42463 6) (leaf 28319 42478 6))) (fork (fork (leaf 28349 42523 6) (leaf 28351 42526 6)) (fork (leaf 28387 42580 6) (leaf 28393 42589 6))))) (fork (fork (fork (fork (leaf 28403 42604 6) (leaf 28409 42613 6)) (fork (leaf 28411 42616 6) (leaf 28429 42643 6))) (fork (fork (leaf 28433 42649 6) (leaf 28439 42658 6)) (fork (leaf 28447 42670 6) (leaf 28463 42694 6)))) (fork (fork (fork (leaf 28477 42715 6) (leaf 28493 42739 6)) (fork (leaf 28499 42748 6) (leaf 28513 42769 6))) (fork (fork (leaf 28517 42775 6) (leaf 28537 42805 6)) (fork (leaf 28541 42811 6) (leaf 28547 42820 6)))))) (fork (fork (fork (fork (fork (leaf 28549 42823 6) (leaf 28559 42838 6)) (fork (leaf 28571 42856 6) (leaf 28573 42859 6))) (fork (fork (leaf 28579 42868 6) (leaf 28591 42886 6)) (fork (leaf 28597 42895 6) (leaf 28603 42904 6)))) (fork (fork (fork (leaf 28607 42910 6) (leaf 28619 42928 6)) (fork (leaf 28621 42931 6) (leaf 28627 42940 6))) (fork (fork (leaf 28631 42946 6) (leaf 28643 42964 6)) (fork (leaf 28649 42973 6) (leaf 28657 42985 6))))) (fork (fork (fork (fork (leaf 28661 42991 6) (leaf 28663 42994 6)) (fork (leaf 28669 43003 6) (leaf 28687 43030 6))) (fork (fork (leaf 28697 43045 6) (leaf 28703 43054 6)) (fork (leaf 28711 43066 6) (leaf 28723 43084 6)))) (fork (fork (fork (leaf 28729 43093 6) (leaf 28751 43126 6)) (fork (leaf 28753 43129 6) (leaf 28759 43138 6))) (fork (fork (leaf 28771 43156 6) (leaf 28789 43183 6)) (fork (leaf 28793 43189 6) (leaf 28807 43210 6)))))))

def group49 : Plan :=
  Plan.group 415094484 433739604
    (fork (fork (fork (fork (fork (fork (leaf 28813 43219 6) (leaf 28817 43225 6)) (fork (leaf 28837 43255 6) (leaf 28843 43264 6))) (fork (fork (leaf 28859 43288 6) (leaf 28867 43300 6)) (fork (leaf 28871 43306 6) (leaf 28879 43318 6)))) (fork (fork (fork (leaf 28901 43351 6) (leaf 28909 43363 6)) (fork (leaf 28921 43381 6) (leaf 28927 43390 6))) (fork (fork (leaf 28933 43399 6) (leaf 28949 43423 6)) (fork (leaf 28961 43441 6) (leaf 28979 43468 6))))) (fork (fork (fork (fork (leaf 29009 43513 6) (leaf 29017 43525 6)) (fork (leaf 29021 43531 6) (leaf 29023 43534 6))) (fork (fork (leaf 29027 43540 6) (leaf 29033 43549 6)) (fork (leaf 29059 43588 6) (leaf 29063 43594 6)))) (fork (fork (fork (leaf 29077 43615 6) (leaf 29101 43651 6)) (fork (leaf 29123 43684 6) (leaf 29129 43693 6))) (fork (fork (leaf 29131 43696 6) (leaf 29137 43705 6)) (fork (leaf 29147 43720 6) (leaf 29153 43729 6)))))) (fork (fork (fork (fork (fork (leaf 29167 43750 6) (leaf 29173 43759 6)) (fork (leaf 29179 43768 6) (leaf 29191 43786 6))) (fork (fork (leaf 29201 43801 6) (leaf 29207 43810 6)) (fork (leaf 29209 43813 6) (leaf 29221 43831 6)))) (fork (fork (fork (leaf 29231 43846 6) (leaf 29243 43864 6)) (fork (leaf 29251 43876 6) (leaf 29269 43903 6))) (fork (fork (leaf 29287 43930 6) (leaf 29297 43945 6)) (fork (leaf 29303 43954 6) (leaf 29311 43966 6))))) (fork (fork (fork (fork (leaf 29327 43990 6) (leaf 29333 43999 6)) (fork (leaf 29339 44008 6) (leaf 29347 44020 6))) (fork (fork (leaf 29363 44044 6) (leaf 29383 44074 6)) (fork (leaf 29387 44080 6) (leaf 29389 44083 6)))) (fork (fork (fork (leaf 29399 44098 6) (leaf 29401 44101 6)) (fork (leaf 29411 44116 6) (leaf 29423 44134 6))) (fork (fork (leaf 29429 44143 6) (leaf 29437 44155 6)) (fork (leaf 29443 44164 6) (leaf 29453 44179 6)))))))

def group50 : Plan :=
  Plan.group 434328864 455627484
    (fork (fork (fork (fork (fork (fork (leaf 29473 44209 6) (leaf 29483 44224 6)) (fork (leaf 29501 44251 6) (leaf 29527 44290 6))) (fork (fork (leaf 29531 44296 6) (leaf 29537 44305 6)) (fork (leaf 29567 44350 6) (leaf 29569 44353 6)))) (fork (fork (fork (leaf 29573 44359 6) (leaf 29581 44371 6)) (fork (leaf 29587 44380 6) (leaf 29599 44398 6))) (fork (fork (leaf 29611 44416 6) (leaf 29629 44443 6)) (fork (leaf 29633 44449 6) (leaf 29641 44461 6))))) (fork (fork (fork (fork (leaf 29663 44494 6) (leaf 29669 44503 6)) (fork (leaf 29671 44506 6) (leaf 29683 44524 6))) (fork (fork (leaf 29717 44575 6) (leaf 29723 44584 6)) (fork (leaf 29741 44611 6) (leaf 29753 44629 6)))) (fork (fork (fork (leaf 29759 44638 6) (leaf 29761 44641 6)) (fork (leaf 29789 44683 6) (leaf 29803 44704 6))) (fork (fork (leaf 29819 44728 6) (leaf 29833 44749 6)) (fork (leaf 29837 44755 6) (leaf 29851 44776 6)))))) (fork (fork (fork (fork (fork (leaf 29863 44794 6) (leaf 29867 44800 6)) (fork (leaf 29873 44809 6) (leaf 29879 44818 6))) (fork (fork (leaf 29881 44821 6) (leaf 29917 44875 6)) (fork (leaf 29921 44881 6) (leaf 29927 44890 6)))) (fork (fork (fork (leaf 29947 44920 6) (leaf 29959 44938 6)) (fork (leaf 29983 44974 6) (leaf 29989 44983 6))) (fork (fork (leaf 30011 45016 6) (leaf 30013 45019 6)) (fork (leaf 30029 45043 6) (leaf 30047 45070 6))))) (fork (fork (fork (fork (leaf 30059 45088 6) (leaf 30071 45106 6)) (fork (leaf 30089 45133 6) (leaf 30091 45136 6))) (fork (fork (leaf 30097 45145 6) (leaf 30103 45154 6)) (fork (leaf 30109 45163 6) (leaf 30113 45169 6)))) (fork (fork (fork (leaf 30119 45178 6) (leaf 30133 45199 6)) (fork (leaf 30137 45205 6) (leaf 30139 45208 6))) (fork (fork (leaf 30161 45241 6) (leaf 30169 45253 6)) (fork (leaf 30181 45271 6) (leaf 30187 45280 6)))))))

def group51 : Plan :=
  Plan.group 455929404 476447580
    (fork (fork (fork (fork (fork (fork (leaf 30197 45295 6) (leaf 30203 45304 6)) (fork (leaf 30211 45316 6) (leaf 30223 45334 6))) (fork (fork (leaf 30241 45361 6) (leaf 30253 45379 6)) (fork (leaf 30259 45388 6) (leaf 30269 45403 6)))) (fork (fork (fork (leaf 30271 45406 6) (leaf 30293 45439 6)) (fork (leaf 30307 45460 6) (leaf 30313 45469 6))) (fork (fork (leaf 30319 45478 6) (leaf 30323 45484 6)) (fork (leaf 30341 45511 6) (leaf 30347 45520 6))))) (fork (fork (fork (fork (leaf 30367 45550 6) (leaf 30389 45583 6)) (fork (leaf 30391 45586 6) (leaf 30403 45604 6))) (fork (fork (leaf 30427 45640 6) (leaf 30431 45646 6)) (fork (leaf 30449 45673 6) (leaf 30467 45700 6)))) (fork (fork (fork (leaf 30469 45703 6) (leaf 30491 45736 6)) (fork (leaf 30493 45739 6) (leaf 30497 45745 6))) (fork (fork (leaf 30509 45763 6) (leaf 30517 45775 6)) (fork (leaf 30529 45793 6) (leaf 30539 45808 6)))))) (fork (fork (fork (fork (fork (leaf 30553 45829 6) (leaf 30557 45835 6)) (fork (leaf 30559 45838 6) (leaf 30577 45865 6))) (fork (fork (leaf 30593 45889 6) (leaf 30631 45946 6)) (fork (leaf 30637 45955 6) (leaf 30643 45964 6)))) (fork (fork (fork (leaf 30649 45973 6) (leaf 30661 45991 6)) (fork (leaf 30671 46006 6) (leaf 30677 46015 6))) (fork (fork (leaf 30689 46033 6) (leaf 30697 46045 6)) (fork (leaf 30703 46054 6) (leaf 30707 46060 6))))) (fork (fork (fork (fork (leaf 30713 46069 6) (leaf 30727 46090 6)) (fork (leaf 30757 46135 6) (leaf 30763 46144 6))) (fork (fork (leaf 30773 46159 6) (leaf 30781 46171 6)) (fork (leaf 30803 46204 6) (leaf 30809 46213 6)))) (fork (fork (fork (leaf 30817 46225 6) (leaf 30829 46243 6)) (fork (leaf 30839 46258 6) (leaf 30841 46261 6))) (fork (fork (leaf 30851 46276 6) (leaf 30853 46279 6)) (fork (leaf 30859 46288 6) (leaf 30869 46303 6)))))))

def group52 : Plan :=
  Plan.group 476509320 497101980
    (fork (fork (fork (fork (fork (fork (leaf 30871 46306 6) (leaf 30881 46321 6)) (fork (leaf 30893 46339 6) (leaf 30911 46366 6))) (fork (fork (leaf 30931 46396 6) (leaf 30937 46405 6)) (fork (leaf 30941 46411 6) (leaf 30949 46423 6)))) (fork (fork (fork (leaf 30971 46456 6) (leaf 30977 46465 6)) (fork (leaf 30983 46474 6) (leaf 31013 46519 6))) (fork (fork (leaf 31019 46528 6) (leaf 31033 46549 6)) (fork (leaf 31039 46558 6) (leaf 31051 46576 6))))) (fork (fork (fork (fork (leaf 31063 46594 6) (leaf 31069 46603 6)) (fork (leaf 31079 46618 6) (leaf 31081 46621 6))) (fork (fork (leaf 31091 46636 6) (leaf 31121 46681 6)) (fork (leaf 31123 46684 6) (leaf 31139 46708 6)))) (fork (fork (fork (leaf 31147 46720 6) (leaf 31151 46726 6)) (fork (leaf 31153 46729 6) (leaf 31159 46738 6))) (fork (fork (leaf 31177 46765 6) (leaf 31181 46771 6)) (fork (leaf 31183 46774 6) (leaf 31189 46783 6)))))) (fork (fork (fork (fork (fork (leaf 31193 46789 6) (leaf 31219 46828 6)) (fork (leaf 31223 46834 6) (leaf 31231 46846 6))) (fork (fork (leaf 31237 46855 6) (leaf 31247 46870 6)) (fork (leaf 31249 46873 6) (leaf 31253 46879 6)))) (fork (fork (fork (leaf 31259 46888 6) (leaf 31267 46900 6)) (fork (leaf 31271 46906 6) (leaf 31277 46915 6))) (fork (fork (leaf 31307 46960 6) (leaf 31319 46978 6)) (fork (leaf 31321 46981 6) (leaf 31327 46990 6))))) (fork (fork (fork (fork (leaf 31333 46999 6) (leaf 31337 47005 6)) (fork (leaf 31357 47035 6) (leaf 31379 47068 6))) (fork (fork (leaf 31387 47080 6) (leaf 31391 47086 6)) (fork (leaf 31393 47089 6) (leaf 31397 47095 6)))) (fork (fork (fork (leaf 31469 47203 6) (leaf 31477 47215 6)) (fork (leaf 31481 47221 6) (leaf 31489 47233 6))) (fork (fork (leaf 31511 47266 6) (leaf 31513 47269 6)) (fork (leaf 31517 47275 6) (leaf 31531 47296 6)))))))

def group53 : Plan :=
  Plan.group 497417340 519483144
    (fork (fork (fork (fork (fork (fork (leaf 31541 47311 6) (leaf 31543 47314 6)) (fork (leaf 31547 47320 6) (leaf 31567 47350 6))) (fork (fork (leaf 31573 47359 6) (leaf 31583 47374 6)) (fork (leaf 31601 47401 6) (leaf 31607 47410 6)))) (fork (fork (fork (leaf 31627 47440 6) (leaf 31643 47464 6)) (fork (leaf 31649 47473 6) (leaf 31657 47485 6))) (fork (fork (leaf 31663 47494 6) (leaf 31667 47500 6)) (fork (leaf 31687 47530 6) (leaf 31699 47548 6))))) (fork (fork (fork (fork (leaf 31721 47581 6) (leaf 31723 47584 6)) (fork (leaf 31727 47590 6) (leaf 31729 47593 6))) (fork (fork (leaf 31741 47611 6) (leaf 31751 47626 6)) (fork (leaf 31769 47653 6) (leaf 31771 47656 6)))) (fork (fork (fork (leaf 31793 47689 6) (leaf 31799 47698 6)) (fork (leaf 31817 47725 6) (leaf 31847 47770 6))) (fork (fork (leaf 31849 47773 6) (leaf 31859 47788 6)) (fork (leaf 31873 47809 6) (leaf 31883 47824 6)))))) (fork (fork (fork (fork (fork (leaf 31891 47836 6) (leaf 31907 47860 5)) (fork (leaf 31957 47935 5) (leaf 31963 47944 5))) (fork (fork (leaf 31973 47959 5) (leaf 31981 47971 5)) (fork (leaf 31991 47986 5) (leaf 32003 48004 5)))) (fork (fork (fork (leaf 32009 48013 5) (leaf 32027 48040 5)) (fork (leaf 32029 48043 5) (leaf 32051 48076 5))) (fork (fork (leaf 32057 48085 5) (leaf 32059 48088 5)) (fork (leaf 32063 48094 5) (leaf 32069 48103 5))))) (fork (fork (fork (fork (leaf 32077 48115 5) (leaf 32083 48124 5)) (fork (leaf 32089 48133 5) (leaf 32099 48148 5))) (fork (fork (leaf 32117 48175 5) (leaf 32119 48178 5)) (fork (leaf 32141 48211 5) (leaf 32143 48214 5)))) (fork (fork (fork (leaf 32159 48238 5) (leaf 32173 48259 5)) (fork (leaf 32183 48274 5) (leaf 32189 48283 5))) (fork (fork (leaf 32191 48286 5) (leaf 32203 48304 5)) (fork (leaf 32213 48319 5) (leaf 32233 48349 5)))))))

def group54 : Plan :=
  Plan.group 519612084 539002944
    (fork (fork (fork (fork (fork (fork (leaf 32237 48355 5) (leaf 32251 48376 5)) (fork (leaf 32257 48385 5) (leaf 32261 48391 5))) (fork (fork (leaf 32297 48445 5) (leaf 32299 48448 5)) (fork (leaf 32303 48454 5) (leaf 32309 48463 5)))) (fork (fork (fork (leaf 32321 48481 5) (leaf 32323 48484 5)) (fork (leaf 32327 48490 5) (leaf 32341 48511 5))) (fork (fork (leaf 32353 48529 5) (leaf 32359 48538 5)) (fork (leaf 32363 48544 5) (leaf 32369 48553 5))))) (fork (fork (fork (fork (leaf 32371 48556 5) (leaf 32377 48565 5)) (fork (leaf 32381 48571 5) (leaf 32401 48601 5))) (fork (fork (leaf 32411 48616 5) (leaf 32413 48619 5)) (fork (leaf 32423 48634 5) (leaf 32429 48643 5)))) (fork (fork (fork (leaf 32441 48661 5) (leaf 32443 48664 5)) (fork (leaf 32467 48700 5) (leaf 32479 48718 5))) (fork (fork (leaf 32491 48736 5) (leaf 32497 48745 5)) (fork (leaf 32503 48754 5) (leaf 32507 48760 5)))))) (fork (fork (fork (fork (fork (leaf 32531 48796 5) (leaf 32533 48799 5)) (fork (leaf 32537 48805 5) (leaf 32561 48841 5))) (fork (fork (leaf 32563 48844 5) (leaf 32569 48853 5)) (fork (leaf 32573 48859 5) (leaf 32579 48868 5)))) (fork (fork (fork (leaf 32587 48880 5) (leaf 32603 48904 5)) (fork (leaf 32609 48913 5) (leaf 32611 48916 5))) (fork (fork (leaf 32621 48931 5) (leaf 32633 48949 5)) (fork (leaf 32647 48970 5) (leaf 32653 48979 5))))) (fork (fork (fork (fork (leaf 32687 49030 5) (leaf 32693 49039 5)) (fork (leaf 32707 49060 5) (leaf 32713 49069 5))) (fork (fork (leaf 32717 49075 5) (leaf 32719 49078 5)) (fork (leaf 32749 49123 5) (leaf 32771 49156 5)))) (fork (fork (fork (leaf 32779 49168 5) (leaf 32783 49174 5)) (fork (leaf 32789 49183 5) (leaf 32797 49195 5))) (fork (fork (leaf 32801 49201 5) (leaf 32803 49204 5)) (fork (leaf 32831 49246 5) (leaf 32833 49249 5)))))))

def group55 : Plan :=
  Plan.group 539199960 560689584
    (fork (fork (fork (fork (fork (fork (leaf 32839 49258 5) (leaf 32843 49264 5)) (fork (leaf 32869 49303 5) (leaf 32887 49330 5))) (fork (fork (leaf 32909 49363 5) (leaf 32911 49366 5)) (fork (leaf 32917 49375 5) (leaf 32933 49399 5)))) (fork (fork (fork (leaf 32939 49408 5) (leaf 32941 49411 5)) (fork (leaf 32957 49435 5) (leaf 32969 49453 5))) (fork (fork (leaf 32971 49456 5) (leaf 32983 49474 5)) (fork (leaf 32987 49480 5) (leaf 32993 49489 5))))) (fork (fork (fork (fork (leaf 32999 49498 5) (leaf 33013 49519 5)) (fork (leaf 33023 49534 5) (leaf 33029 49543 5))) (fork (fork (leaf 33037 49555 5) (leaf 33049 49573 5)) (fork (leaf 33053 49579 5) (leaf 33071 49606 5)))) (fork (fork (fork (leaf 33073 49609 5) (leaf 33083 49624 5)) (fork (leaf 33091 49636 5) (leaf 33107 49660 5))) (fork (fork (leaf 33113 49669 5) (leaf 33119 49678 5)) (fork (leaf 33149 49723 5) (leaf 33151 49726 5)))))) (fork (fork (fork (fork (fork (leaf 33161 49741 5) (leaf 33179 49768 5)) (fork (leaf 33181 49771 5) (leaf 33191 49786 5))) (fork (fork (leaf 33199 49798 5) (leaf 33203 49804 5)) (fork (leaf 33211 49816 5) (leaf 33223 49834 5)))) (fork (fork (fork (leaf 33247 49870 5) (leaf 33287 49930 5)) (fork (leaf 33289 49933 5) (leaf 33301 49951 5))) (fork (fork (leaf 33311 49966 5) (leaf 33317 49975 5)) (fork (leaf 33329 49993 5) (leaf 33331 49996 5))))) (fork (fork (fork (fork (leaf 33343 50014 5) (leaf 33347 50020 5)) (fork (leaf 33349 50023 5) (leaf 33353 50029 5))) (fork (fork (leaf 33359 50038 5) (leaf 33377 50065 5)) (fork (leaf 33391 50086 5) (leaf 33403 50104 5)))) (fork (fork (fork (leaf 33409 50113 5) (leaf 33413 50119 5)) (fork (leaf 33427 50140 5) (leaf 33457 50185 5))) (fork (fork (leaf 33461 50191 5) (leaf 33469 50203 5)) (fork (leaf 33479 50218 5) (leaf 33487 50230 5)))))))

def group56 : Plan :=
  Plan.group 560890524 583008804
    (fork (fork (fork (fork (fork (fork (leaf 33493 50239 5) (leaf 33503 50254 5)) (fork (leaf 33521 50281 5) (leaf 33529 50293 5))) (fork (fork (leaf 33533 50299 5) (leaf 33547 50320 5)) (fork (leaf 33563 50344 5) (leaf 33569 50353 5)))) (fork (fork (fork (leaf 33577 50365 5) (leaf 33581 50371 5)) (fork (leaf 33587 50380 5) (leaf 33589 50383 5))) (fork (fork (leaf 33599 50398 5) (leaf 33601 50401 5)) (fork (leaf 33613 50419 5) (leaf 33617 50425 5))))) (fork (fork (fork (fork (leaf 33619 50428 5) (leaf 33623 50434 5)) (fork (leaf 33629 50443 5) (leaf 33637 50455 5))) (fork (fork (leaf 33641 50461 5) (leaf 33647 50470 5)) (fork (leaf 33679 50518 5) (leaf 33703 50554 5)))) (fork (fork (fork (leaf 33713 50569 5) (leaf 33721 50581 5)) (fork (leaf 33739 50608 5) (leaf 33749 50623 5))) (fork (fork (leaf 33751 50626 5) (leaf 33757 50635 5)) (fork (leaf 33767 50650 5) (leaf 33769 50653 5)))))) (fork (fork (fork (fork (fork (leaf 33773 50659 5) (leaf 33791 50686 5)) (fork (leaf 33797 50695 5) (leaf 33809 50713 5))) (fork (fork (leaf 33811 50716 5) (leaf 33827 50740 5)) (fork (leaf 33829 50743 5) (leaf 33851 50776 5)))) (fork (fork (fork (leaf 33857 50785 5) (leaf 33863 50794 5)) (fork (leaf 33871 50806 5) (leaf 33889 50833 5))) (fork (fork (leaf 33893 50839 5) (leaf 33911 50866 5)) (fork (leaf 33923 50884 5) (leaf 33931 50896 5))))) (fork (fork (fork (fork (leaf 33937 50905 5) (leaf 33941 50911 5)) (fork (leaf 33961 50941 5) (leaf 33967 50950 5))) (fork (fork (leaf 33997 50995 5) (leaf 34019 51028 5)) (fork (leaf 34031 51046 5) (leaf 34033 51049 5)))) (fork (fork (fork (leaf 34039 51058 5) (leaf 34057 51085 5)) (fork (leaf 34061 51091 5) (leaf 34123 51184 5))) (fork (fork (leaf 34127 51190 5) (leaf 34129 51193 5)) (fork (leaf 34141 51211 5) (leaf 34147 51220 5)))))))

def group57 : Plan :=
  Plan.group 583350324 604094040
    (fork (fork (fork (fork (fork (fork (leaf 34157 51235 5) (leaf 34159 51238 5)) (fork (leaf 34171 51256 5) (leaf 34183 51274 5))) (fork (fork (leaf 34211 51316 5) (leaf 34213 51319 5)) (fork (leaf 34217 51325 5) (leaf 34231 51346 5)))) (fork (fork (fork (leaf 34253 51379 5) (leaf 34259 51388 5)) (fork (leaf 34261 51391 5) (leaf 34267 51400 5))) (fork (fork (leaf 34273 51409 5) (leaf 34283 51424 5)) (fork (leaf 34297 51445 5) (leaf 34301 51451 5))))) (fork (fork (fork (fork (leaf 34303 51454 5) (leaf 34313 51469 5)) (fork (leaf 34319 51478 5) (leaf 34327 51490 5))) (fork (fork (leaf 34337 51505 5) (leaf 34351 51526 5)) (fork (leaf 34361 51541 5) (leaf 34367 51550 5)))) (fork (fork (fork (leaf 34369 51553 5) (leaf 34381 51571 5)) (fork (leaf 34403 51604 5) (leaf 34421 51631 5))) (fork (fork (leaf 34429 51643 5) (leaf 34439 51658 5)) (fork (leaf 34457 51685 5) (leaf 34469 51703 5)))))) (fork (fork (fork (fork (fork (leaf 34471 51706 5) (leaf 34483 51724 5)) (fork (leaf 34487 51730 5) (leaf 34499 51748 5))) (fork (fork (leaf 34501 51751 5) (leaf 34511 51766 5)) (fork (leaf 34513 51769 5) (leaf 34519 51778 5)))) (fork (fork (fork (leaf 34537 51805 5) (leaf 34543 51814 5)) (fork (leaf 34549 51823 5) (leaf 34583 51874 5))) (fork (fork (leaf 34589 51883 5) (leaf 34591 51886 5)) (fork (leaf 34603 51904 5) (leaf 34607 51910 5))))) (fork (fork (fork (fork (leaf 34613 51919 5) (leaf 34631 51946 5)) (fork (leaf 34649 51973 5) (leaf 34651 51976 5))) (fork (fork (leaf 34667 52000 5) (leaf 34673 52009 5)) (fork (leaf 34679 52018 5) (leaf 34687 52030 5)))) (fork (fork (fork (leaf 34693 52039 5) (leaf 34703 52054 5)) (fork (leaf 34721 52081 5) (leaf 34729 52093 5))) (fork (fork (leaf 34739 52108 5) (leaf 34747 52120 5)) (fork (leaf 34757 52135 5) (leaf 34759 52138 5)))))))

def group58 : Plan :=
  Plan.group 604233084 628741260
    (fork (fork (fork (fork (fork (fork (leaf 34763 52144 5) (leaf 34781 52171 5)) (fork (leaf 34807 52210 5) (leaf 34819 52228 5))) (fork (fork (leaf 34841 52261 5) (leaf 34843 52264 5)) (fork (leaf 34847 52270 5) (leaf 34849 52273 5)))) (fork (fork (fork (leaf 34871 52306 5) (leaf 34877 52315 5)) (fork (leaf 34883 52324 5) (leaf 34897 52345 5))) (fork (fork (leaf 34913 52369 5) (leaf 34919 52378 5)) (fork (leaf 34939 52408 5) (leaf 34949 52423 5))))) (fork (fork (fork (fork (leaf 34961 52441 5) (leaf 34963 52444 5)) (fork (leaf 34981 52471 5) (leaf 35023 52534 5))) (fork (fork (leaf 35027 52540 5) (leaf 35051 52576 5)) (fork (leaf 35053 52579 5) (leaf 35059 52588 5)))) (fork (fork (fork (leaf 35069 52603 5) (leaf 35081 52621 5)) (fork (leaf 35083 52624 5) (leaf 35089 52633 5))) (fork (fork (leaf 35099 52648 5) (leaf 35107 52660 5)) (fork (leaf 35111 52666 5) (leaf 35117 52675 5)))))) (fork (fork (fork (fork (fork (leaf 35129 52693 5) (leaf 35141 52711 5)) (fork (leaf 35149 52723 5) (leaf 35153 52729 5))) (fork (fork (leaf 35159 52738 5) (leaf 35171 52756 5)) (fork (leaf 35201 52801 5) (leaf 35221 52831 5)))) (fork (fork (fork (leaf 35227 52840 5) (leaf 35251 52876 5)) (fork (leaf 35257 52885 5) (leaf 35267 52900 5))) (fork (fork (leaf 35279 52918 5) (leaf 35281 52921 5)) (fork (leaf 35291 52936 5) (leaf 35311 52966 5))))) (fork (fork (fork (fork (leaf 35317 52975 5) (leaf 35323 52984 5)) (fork (leaf 35327 52990 5) (leaf 35339 53008 5))) (fork (fork (leaf 35353 53029 5) (leaf 35363 53044 5)) (fork (leaf 35381 53071 5) (leaf 35393 53089 5)))) (fork (fork (fork (leaf 35401 53101 5) (leaf 35407 53110 5)) (fork (leaf 35419 53128 5) (leaf 35423 53134 5))) (fork (fork (leaf 35437 53155 5) (leaf 35447 53170 5)) (fork (leaf 35449 53173 5) (leaf 35461 53191 5)))))))

def group59 : Plan :=
  Plan.group 629805540 654749484
    (fork (fork (fork (fork (fork (fork (leaf 35491 53236 5) (leaf 35507 53260 5)) (fork (leaf 35509 53263 5) (leaf 35521 53281 5))) (fork (fork (leaf 35527 53290 5) (leaf 35531 53296 5)) (fork (leaf 35533 53299 5) (leaf 35537 53305 5)))) (fork (fork (fork (leaf 35543 53314 5) (leaf 35569 53353 5)) (fork (leaf 35573 53359 5) (leaf 35591 53386 5))) (fork (fork (leaf 35593 53389 5) (leaf 35597 53395 5)) (fork (leaf 35603 53404 5) (leaf 35617 53425 5))))) (fork (fork (fork (fork (leaf 35671 53506 5) (leaf 35677 53515 5)) (fork (leaf 35729 53593 5) (leaf 35731 53596 5))) (fork (fork (leaf 35747 53620 5) (leaf 35753 53629 5)) (fork (leaf 35759 53638 5) (leaf 35771 53656 5)))) (fork (fork (fork (leaf 35797 53695 5) (leaf 35801 53701 5)) (fork (leaf 35803 53704 5) (leaf 35809 53713 5))) (fork (fork (leaf 35831 53746 5) (leaf 35837 53755 5)) (fork (leaf 35839 53758 5) (leaf 35851 53776 5)))))) (fork (fork (fork (fork (fork (leaf 35863 53794 5) (leaf 35869 53803 5)) (fork (leaf 35879 53818 5) (leaf 35897 53845 5))) (fork (fork (leaf 35899 53848 5) (leaf 35911 53866 5)) (fork (leaf 35923 53884 5) (leaf 35933 53899 5)))) (fork (fork (fork (leaf 35951 53926 5) (leaf 35963 53944 5)) (fork (leaf 35969 53953 5) (leaf 35977 53965 5))) (fork (fork (leaf 35983 53974 5) (leaf 35993 53989 5)) (fork (leaf 35999 53998 5) (leaf 36007 54010 5))))) (fork (fork (fork (fork (leaf 36011 54016 5) (leaf 36013 54019 5)) (fork (leaf 36017 54025 5) (leaf 36037 54055 5))) (fork (fork (leaf 36061 54091 5) (leaf 36067 54100 5)) (fork (leaf 36073 54109 5) (leaf 36083 54124 5)))) (fork (fork (fork (leaf 36097 54145 5) (leaf 36107 54160 5)) (fork (leaf 36109 54163 5) (leaf 36131 54196 5))) (fork (fork (leaf 36137 54205 5) (leaf 36151 54226 5)) (fork (leaf 36161 54241 5) (leaf 36187 54280 5)))))))

def group60 : Plan :=
  Plan.group 654894240 677893020
    (fork (fork (fork (fork (fork (fork (leaf 36191 54286 5) (leaf 36209 54313 5)) (fork (leaf 36217 54325 5) (leaf 36229 54343 5))) (fork (fork (leaf 36241 54361 5) (leaf 36251 54376 5)) (fork (leaf 36263 54394 5) (leaf 36269 54403 5)))) (fork (fork (fork (leaf 36277 54415 5) (leaf 36293 54439 5)) (fork (leaf 36299 54448 5) (leaf 36307 54460 5))) (fork (fork (leaf 36313 54469 5) (leaf 36319 54478 5)) (fork (leaf 36341 54511 5) (leaf 36343 54514 5))))) (fork (fork (fork (fork (leaf 36353 54529 5) (leaf 36373 54559 5)) (fork (leaf 36383 54574 5) (leaf 36389 54583 5))) (fork (fork (leaf 36433 54649 5) (leaf 36451 54676 5)) (fork (leaf 36457 54685 5) (leaf 36467 54700 5)))) (fork (fork (fork (leaf 36469 54703 5) (leaf 36473 54709 5)) (fork (leaf 36479 54718 5) (leaf 36493 54739 5))) (fork (fork (leaf 36497 54745 5) (leaf 36523 54784 5)) (fork (leaf 36527 54790 5) (leaf 36529 54793 5)))))) (fork (fork (fork (fork (fork (leaf 36541 54811 5) (leaf 36551 54826 5)) (fork (leaf 36559 54838 5) (leaf 36563 54844 5))) (fork (fork (leaf 36571 54856 5) (leaf 36583 54874 5)) (fork (leaf 36587 54880 5) (leaf 36599 54898 5)))) (fork (fork (fork (leaf 36607 54910 5) (leaf 36629 54943 5)) (fork (leaf 36637 54955 5) (leaf 36643 54964 5))) (fork (fork (leaf 36653 54979 5) (leaf 36671 55006 5)) (fork (leaf 36677 55015 5) (leaf 36683 55024 5))))) (fork (fork (fork (fork (leaf 36691 55036 5) (leaf 36697 55045 5)) (fork (leaf 36709 55063 5) (leaf 36713 55069 5))) (fork (fork (leaf 36721 55081 5) (leaf 36739 55108 5)) (fork (leaf 36749 55123 5) (leaf 36761 55141 5)))) (fork (fork (fork (leaf 36767 55150 5) (leaf 36779 55168 5)) (fork (leaf 36781 55171 5) (leaf 36787 55180 5))) (fork (fork (leaf 36791 55186 5) (leaf 36793 55189 5)) (fork (leaf 36809 55213 5) (leaf 36821 55231 5)))))))

def group61 : Plan :=
  Plan.group 678334944 703162500
    (fork (fork (fork (fork (fork (fork (leaf 36833 55249 5) (leaf 36847 55270 5)) (fork (leaf 36857 55285 5) (leaf 36871 55306 5))) (fork (fork (leaf 36877 55315 5) (leaf 36887 55330 5)) (fork (leaf 36899 55348 5) (leaf 36901 55351 5)))) (fork (fork (fork (leaf 36913 55369 5) (leaf 36919 55378 5)) (fork (leaf 36923 55384 5) (leaf 36929 55393 5))) (fork (fork (leaf 36931 55396 5) (leaf 36943 55414 5)) (fork (leaf 36947 55420 5) (leaf 36973 55459 5))))) (fork (fork (fork (fork (leaf 36979 55468 5) (leaf 36997 55495 5)) (fork (leaf 37003 55504 5) (leaf 37013 55519 5))) (fork (fork (leaf 37019 55528 5) (leaf 37021 55531 5)) (fork (leaf 37039 55558 5) (leaf 37049 55573 5)))) (fork (fork (fork (leaf 37057 55585 5) (leaf 37061 55591 5)) (fork (leaf 37087 55630 5) (leaf 37097 55645 5))) (fork (fork (leaf 37117 55675 5) (leaf 37123 55684 5)) (fork (leaf 37139 55708 5) (leaf 37159 55738 5)))))) (fork (fork (fork (fork (fork (leaf 37171 55756 5) (leaf 37181 55771 5)) (fork (leaf 37189 55783 5) (leaf 37199 55798 5))) (fork (fork (leaf 37201 55801 5) (leaf 37217 55825 5)) (fork (leaf 37223 55834 5) (leaf 37243 55864 5)))) (fork (fork (fork (leaf 37253 55879 5) (leaf 37273 55909 5)) (fork (leaf 37277 55915 5) (leaf 37307 55960 5))) (fork (fork (leaf 37309 55963 5) (leaf 37313 55969 5)) (fork (leaf 37321 55981 5) (leaf 37337 56005 5))))) (fork (fork (fork (fork (leaf 37339 56008 5) (leaf 37357 56035 5)) (fork (leaf 37361 56041 5) (leaf 37363 56044 5))) (fork (fork (leaf 37369 56053 5) (leaf 37379 56068 5)) (fork (leaf 37397 56095 5) (leaf 37409 56113 5)))) (fork (fork (fork (leaf 37423 56134 5) (leaf 37441 56161 5)) (fork (leaf 37447 56170 5) (leaf 37463 56194 5))) (fork (fork (leaf 37483 56224 5) (leaf 37489 56233 5)) (fork (leaf 37493 56239 5) (leaf 37501 56251 5)))))))

def group62 : Plan :=
  Plan.group 703387524 729658200
    (fork (fork (fork (fork (fork (fork (leaf 37507 56260 5) (leaf 37511 56266 5)) (fork (leaf 37517 56275 5) (leaf 37529 56293 5))) (fork (fork (leaf 37537 56305 5) (leaf 37547 56320 5)) (fork (leaf 37549 56323 5) (leaf 37561 56341 5)))) (fork (fork (fork (leaf 37567 56350 5) (leaf 37571 56356 5)) (fork (leaf 37573 56359 5) (leaf 37579 56368 5))) (fork (fork (leaf 37589 56383 5) (leaf 37591 56386 5)) (fork (leaf 37607 56410 5) (leaf 37619 56428 5))))) (fork (fork (fork (fork (leaf 37633 56449 5) (leaf 37643 56464 5)) (fork (leaf 37649 56473 5) (leaf 37657 56485 5))) (fork (fork (leaf 37663 56494 5) (leaf 37691 56536 5)) (fork (leaf 37693 56539 5) (leaf 37699 56548 5)))) (fork (fork (fork (leaf 37717 56575 5) (leaf 37747 56620 5)) (fork (leaf 37781 56671 5) (leaf 37783 56674 5))) (fork (fork (leaf 37799 56698 5) (leaf 37811 56716 5)) (fork (leaf 37813 56719 5) (leaf 37831 56746 5)))))) (fork (fork (fork (fork (fork (leaf 37847 56770 5) (leaf 37853 56779 5)) (fork (leaf 37861 56791 5) (leaf 37871 56806 5))) (fork (fork (leaf 37879 56818 5) (leaf 37889 56833 5)) (fork (leaf 37897 56845 5) (leaf 37907 56860 5)))) (fork (fork (fork (leaf 37951 56926 5) (leaf 37957 56935 5)) (fork (leaf 37963 56944 5) (leaf 37967 56950 5))) (fork (fork (leaf 37987 56980 5) (leaf 37991 56986 5)) (fork (leaf 37993 56989 5) (leaf 37997 56995 5))))) (fork (fork (fork (fork (leaf 38011 57016 5) (leaf 38039 57058 5)) (fork (leaf 38047 57070 5) (leaf 38053 57079 5))) (fork (fork (leaf 38069 57103 5) (leaf 38083 57124 5)) (fork (leaf 38113 57169 5) (leaf 38119 57178 5)))) (fork (fork (fork (leaf 38149 57223 5) (leaf 38153 57229 5)) (fork (leaf 38167 57250 5) (leaf 38177 57265 5))) (fork (fork (leaf 38183 57274 5) (leaf 38189 57283 5)) (fork (leaf 38197 57295 5) (leaf 38201 57301 5)))))))

def group63 : Plan :=
  Plan.group 730345980 734709444
    (fork (fork (fork (leaf 38219 57328 5) (fork (leaf 38231 57346 5) (leaf 38237 57355 5))) (fork (fork (leaf 38239 57358 5) (leaf 38261 57391 5)) (fork (leaf 38273 57409 5) (leaf 38281 57421 5)))) (fork (fork (fork (leaf 38287 57430 5) (leaf 38299 57448 5)) (fork (leaf 38303 57454 5) (leaf 38317 57475 5))) (fork (fork (leaf 38321 57481 5) (leaf 38327 57490 5)) (fork (leaf 38329 57493 5) (leaf 38333 57499 5)))))

def factorPlan : Plan :=
  (Plan.fork (Plan.fork (Plan.fork (Plan.fork (Plan.fork (Plan.fork group0 group1) (Plan.fork group2 group3)) (Plan.fork (Plan.fork group4 group5) (Plan.fork group6 group7))) (Plan.fork (Plan.fork (Plan.fork group8 group9) (Plan.fork group10 group11)) (Plan.fork (Plan.fork group12 group13) (Plan.fork group14 group15)))) (Plan.fork (Plan.fork (Plan.fork (Plan.fork group16 group17) (Plan.fork group18 group19)) (Plan.fork (Plan.fork group20 group21) (Plan.fork group22 group23))) (Plan.fork (Plan.fork (Plan.fork group24 group25) (Plan.fork group26 group27)) (Plan.fork (Plan.fork group28 group29) (Plan.fork group30 group31))))) (Plan.fork (Plan.fork (Plan.fork (Plan.fork (Plan.fork group32 group33) (Plan.fork group34 group35)) (Plan.fork (Plan.fork group36 group37) (Plan.fork group38 group39))) (Plan.fork (Plan.fork (Plan.fork group40 group41) (Plan.fork group42 group43)) (Plan.fork (Plan.fork group44 group45) (Plan.fork group46 group47)))) (Plan.fork (Plan.fork (Plan.fork (Plan.fork group48 group49) (Plan.fork group50 group51)) (Plan.fork (Plan.fork group52 group53) (Plan.fork group54 group55))) (Plan.fork (Plan.fork (Plan.fork group56 group57) (Plan.fork group58 group59)) (Plan.fork (Plan.fork group60 group61) (Plan.fork group62 group63))))))
def block (lo : ℕ) : ℕ := sieved factorPlan lo width
theorem block_eq (lo : ℕ) : block lo = sieved factorPlan lo width := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checkedPlan : factorPlan.valid width = true := by
  decide +kernel

def bootPlan : Plan := Plan.group 4 18624
  (fork (fork (fork (fork (fork (leaf 3 4 13) (leaf 5 7 12)) (fork (leaf 7 10 12) (fork (leaf 11 16 11) (leaf 13 19 11)))) (fork (fork (leaf 17 25 11) (leaf 19 28 10)) (fork (leaf 23 34 10) (fork (leaf 29 43 10) (leaf 31 46 10))))) (fork (fork (fork (leaf 37 55 10) (leaf 41 61 9)) (fork (leaf 43 64 9) (fork (leaf 47 70 9) (leaf 53 79 9)))) (fork (fork (leaf 59 88 9) (fork (leaf 61 91 9) (leaf 67 100 9))) (fork (leaf 71 106 9) (fork (leaf 73 109 9) (leaf 79 118 8)))))) (fork (fork (fork (fork (leaf 83 124 8) (leaf 89 133 8)) (fork (leaf 97 145 8) (fork (leaf 101 151 8) (leaf 103 154 8)))) (fork (fork (leaf 107 160 8) (fork (leaf 109 163 8) (leaf 113 169 8))) (fork (leaf 127 190 8) (fork (leaf 131 196 8) (leaf 137 205 8))))) (fork (fork (fork (leaf 139 208 8) (leaf 149 223 8)) (fork (leaf 151 226 7) (fork (leaf 157 235 7) (leaf 163 244 7)))) (fork (fork (leaf 167 250 7) (fork (leaf 173 259 7) (leaf 179 268 7))) (fork (leaf 181 271 7) (fork (leaf 191 286 7) (leaf 193 289 7)))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bootValid : bootPlan.valid 19172 = true := by
  decide +kernel

def trialRoster : List ℕ := (List.range 197).filter fun p => decide (p.Prime ∧ p ≠ 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bootValues : bootPlan.values = trialRoster := by
  decide +kernel

theorem bootComplete (p : ℕ) : p ∈ bootPlan.values ↔ p.Prime ∧ p ≠ 2 ∧ p ≤ 196 := by
  rw [bootValues]
  simp only [trialRoster, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun ⟨hl,hp,hn⟩ => ⟨hp,hn,by omega⟩,
    fun ⟨hp,hn,hl⟩ => ⟨by omega,hp,hn⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rosterMaskEq : factorPlan.rosterBits = sieved bootPlan 0 19172 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rosterBounds :
    factorPlan.values.all (fun p => decide (1<p ∧ p%2=1 ∧ p≤38344)) = true := by
  decide +kernel

theorem rosterValues {p : ℕ} (hp : p ∈ factorPlan.values) :
    1 < p ∧ p%2=1 ∧ p≤38344 :=
  of_decide_eq_true (List.all_eq_true.mp rosterBounds p hp)

theorem prime_roster (p : ℕ) :
    p ∈ factorPlan.values ↔ p.Prime ∧ p ≠ 2 ∧ p ≤ 38344 := by
  have ha (i : ℕ) (hi : i < 19172) :
      (∃ q ∈ factorPlan.values, q/2=i) ↔ (2*i+1).Prime := by
    rw [← factorPlan.test_rosterBits, rosterMaskEq]
    simpa only [Nat.zero_add] using
      (test_sieved_prime_gen (lo := 0) hi (by omega) bootValid bootComplete)
  constructor
  · intro hp
    have h := rosterValues hp
    have hi : p/2 < 19172 := by omega
    have hprime := (ha _ hi).mp ⟨p,hp,rfl⟩
    rw [show 2*(p/2)+1=p by omega] at hprime
    exact ⟨hprime,by omega,h.2.2⟩
  · rintro ⟨hp,h2,hbound⟩
    have ho := hp.eq_two_or_odd.resolve_left h2
    have hi : p/2 < 19172 := by omega
    have hprime : (2*(p/2)+1).Prime := by
      rwa [show 2*(p/2)+1=p by omega]
    obtain ⟨q,hq,he⟩ := (ha _ hi).mpr hprime
    have ho' := (rosterValues hq).2.1
    rwa [show q=p by omega] at hq

def checked (j u v : ℕ) : ℕ :=
  let r := highMask (block (width*j))
  Nat.add (Nat.shiftLeft (bitCount (Nat.land r u)) 24) (bitCount (Nat.land r v))

theorem bitCount_le {r x : ℕ} (hr : r < 2^width) : bitCount (r &&& x) ≤ width := by
  rw [bitCount_card (Nat.and_le_left.trans_lt hr)]
  exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le

theorem checked_decode {j u v c d : ℕ} (hd : d < 16777216)
    (h : checked j u v = 16777216*c+d) :
    bitCount (Nat.land (highMask (block (width*j))) u) = c ∧
      bitCount (Nat.land (highMask (block (width*j))) v) = d := by
  let r := highMask (block (width*j))
  let a := bitCount (Nat.land r u)
  let b := bitCount (Nat.land r v)
  change a = c ∧ b = d
  have hr : r < 2^width := by
    exact high_lt _
  have hb : b ≤ width := bitCount_le (x := v) hr
  have hw : width = 1021020 := rfl
  rw [hw] at hb
  change Nat.add (Nat.shiftLeft a 24) b = _ at h
  change (a <<< 24) + b = _ at h
  rw [Nat.shiftLeft_eq, show (2 : ℕ)^24 = 16777216 by decide, Nat.mul_comm a] at h
  omega


theorem piece_left {gap j r m c : ℕ} (hg : gap ≤ j) (hj : j < 2*gap)
    (hb : gap ≤ 180) (hr : r+j+1 = 3*gap)
    (hm : block (width*(j-gap)) = m)
    (hc : bitCount (Nat.land (highMask (block (width*r))) m) = c) : piece gap j = c := by
  rw [piece_eq checkedPlan prime_roster hg hj hb hr]
  rw [← block_eq, ← block_eq, hm]
  exact hc

noncomputable def mask0 : ℕ := eval% (block (width*0))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof0 : PLift (block (width*0) = mask0) :=
  ⟨by decide +kernel⟩

noncomputable def mask1 : ℕ := eval% (block (width*1))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof1 : PLift (block (width*1) = mask1) :=
  ⟨by decide +kernel⟩

noncomputable def mask2 : ℕ := eval% (block (width*2))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof2 : PLift (block (width*2) = mask2) :=
  ⟨by decide +kernel⟩

noncomputable def mask3 : ℕ := eval% (block (width*3))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof3 : PLift (block (width*3) = mask3) :=
  ⟨by decide +kernel⟩

noncomputable def mask4 : ℕ := eval% (block (width*4))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof4 : PLift (block (width*4) = mask4) :=
  ⟨by decide +kernel⟩

noncomputable def mask5 : ℕ := eval% (block (width*5))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof5 : PLift (block (width*5) = mask5) :=
  ⟨by decide +kernel⟩

noncomputable def mask6 : ℕ := eval% (block (width*6))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof6 : PLift (block (width*6) = mask6) :=
  ⟨by decide +kernel⟩

noncomputable def mask7 : ℕ := eval% (block (width*7))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof7 : PLift (block (width*7) = mask7) :=
  ⟨by decide +kernel⟩

noncomputable def mask8 : ℕ := eval% (block (width*8))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof8 : PLift (block (width*8) = mask8) :=
  ⟨by decide +kernel⟩

noncomputable def mask9 : ℕ := eval% (block (width*9))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof9 : PLift (block (width*9) = mask9) :=
  ⟨by decide +kernel⟩

noncomputable def mask10 : ℕ := eval% (block (width*10))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof10 : PLift (block (width*10) = mask10) :=
  ⟨by decide +kernel⟩

noncomputable def mask11 : ℕ := eval% (block (width*11))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof11 : PLift (block (width*11) = mask11) :=
  ⟨by decide +kernel⟩

noncomputable def mask12 : ℕ := eval% (block (width*12))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof12 : PLift (block (width*12) = mask12) :=
  ⟨by decide +kernel⟩

noncomputable def mask13 : ℕ := eval% (block (width*13))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof13 : PLift (block (width*13) = mask13) :=
  ⟨by decide +kernel⟩

noncomputable def mask14 : ℕ := eval% (block (width*14))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof14 : PLift (block (width*14) = mask14) :=
  ⟨by decide +kernel⟩

noncomputable def mask15 : ℕ := eval% (block (width*15))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof15 : PLift (block (width*15) = mask15) :=
  ⟨by decide +kernel⟩

noncomputable def mask16 : ℕ := eval% (block (width*16))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof16 : PLift (block (width*16) = mask16) :=
  ⟨by decide +kernel⟩

noncomputable def mask17 : ℕ := eval% (block (width*17))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof17 : PLift (block (width*17) = mask17) :=
  ⟨by decide +kernel⟩

noncomputable def mask18 : ℕ := eval% (block (width*18))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof18 : PLift (block (width*18) = mask18) :=
  ⟨by decide +kernel⟩

noncomputable def mask19 : ℕ := eval% (block (width*19))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof19 : PLift (block (width*19) = mask19) :=
  ⟨by decide +kernel⟩

noncomputable def mask20 : ℕ := eval% (block (width*20))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof20 : PLift (block (width*20) = mask20) :=
  ⟨by decide +kernel⟩

noncomputable def mask21 : ℕ := eval% (block (width*21))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof21 : PLift (block (width*21) = mask21) :=
  ⟨by decide +kernel⟩

noncomputable def mask22 : ℕ := eval% (block (width*22))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof22 : PLift (block (width*22) = mask22) :=
  ⟨by decide +kernel⟩

noncomputable def mask23 : ℕ := eval% (block (width*23))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof23 : PLift (block (width*23) = mask23) :=
  ⟨by decide +kernel⟩

noncomputable def mask24 : ℕ := eval% (block (width*24))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof24 : PLift (block (width*24) = mask24) :=
  ⟨by decide +kernel⟩

noncomputable def mask25 : ℕ := eval% (block (width*25))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof25 : PLift (block (width*25) = mask25) :=
  ⟨by decide +kernel⟩

noncomputable def mask26 : ℕ := eval% (block (width*26))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof26 : PLift (block (width*26) = mask26) :=
  ⟨by decide +kernel⟩

noncomputable def mask27 : ℕ := eval% (block (width*27))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof27 : PLift (block (width*27) = mask27) :=
  ⟨by decide +kernel⟩

noncomputable def mask28 : ℕ := eval% (block (width*28))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof28 : PLift (block (width*28) = mask28) :=
  ⟨by decide +kernel⟩

noncomputable def mask29 : ℕ := eval% (block (width*29))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof29 : PLift (block (width*29) = mask29) :=
  ⟨by decide +kernel⟩

noncomputable def mask30 : ℕ := eval% (block (width*30))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof30 : PLift (block (width*30) = mask30) :=
  ⟨by decide +kernel⟩

noncomputable def mask31 : ℕ := eval% (block (width*31))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof31 : PLift (block (width*31) = mask31) :=
  ⟨by decide +kernel⟩

noncomputable def mask32 : ℕ := eval% (block (width*32))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof32 : PLift (block (width*32) = mask32) :=
  ⟨by decide +kernel⟩

noncomputable def mask33 : ℕ := eval% (block (width*33))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof33 : PLift (block (width*33) = mask33) :=
  ⟨by decide +kernel⟩

noncomputable def mask34 : ℕ := eval% (block (width*34))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof34 : PLift (block (width*34) = mask34) :=
  ⟨by decide +kernel⟩

noncomputable def mask35 : ℕ := eval% (block (width*35))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof35 : PLift (block (width*35) = mask35) :=
  ⟨by decide +kernel⟩

noncomputable def mask36 : ℕ := eval% (block (width*36))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof36 : PLift (block (width*36) = mask36) :=
  ⟨by decide +kernel⟩

noncomputable def mask37 : ℕ := eval% (block (width*37))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof37 : PLift (block (width*37) = mask37) :=
  ⟨by decide +kernel⟩

noncomputable def mask38 : ℕ := eval% (block (width*38))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof38 : PLift (block (width*38) = mask38) :=
  ⟨by decide +kernel⟩

noncomputable def mask39 : ℕ := eval% (block (width*39))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof39 : PLift (block (width*39) = mask39) :=
  ⟨by decide +kernel⟩

noncomputable def mask40 : ℕ := eval% (block (width*40))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof40 : PLift (block (width*40) = mask40) :=
  ⟨by decide +kernel⟩

noncomputable def mask41 : ℕ := eval% (block (width*41))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof41 : PLift (block (width*41) = mask41) :=
  ⟨by decide +kernel⟩

noncomputable def mask42 : ℕ := eval% (block (width*42))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof42 : PLift (block (width*42) = mask42) :=
  ⟨by decide +kernel⟩

noncomputable def mask43 : ℕ := eval% (block (width*43))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof43 : PLift (block (width*43) = mask43) :=
  ⟨by decide +kernel⟩

noncomputable def mask44 : ℕ := eval% (block (width*44))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof44 : PLift (block (width*44) = mask44) :=
  ⟨by decide +kernel⟩

noncomputable def mask45 : ℕ := eval% (block (width*45))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof45 : PLift (block (width*45) = mask45) :=
  ⟨by decide +kernel⟩

noncomputable def mask46 : ℕ := eval% (block (width*46))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof46 : PLift (block (width*46) = mask46) :=
  ⟨by decide +kernel⟩

noncomputable def mask47 : ℕ := eval% (block (width*47))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof47 : PLift (block (width*47) = mask47) :=
  ⟨by decide +kernel⟩

noncomputable def mask48 : ℕ := eval% (block (width*48))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof48 : PLift (block (width*48) = mask48) :=
  ⟨by decide +kernel⟩

noncomputable def mask49 : ℕ := eval% (block (width*49))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof49 : PLift (block (width*49) = mask49) :=
  ⟨by decide +kernel⟩

noncomputable def mask50 : ℕ := eval% (block (width*50))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof50 : PLift (block (width*50) = mask50) :=
  ⟨by decide +kernel⟩

noncomputable def mask51 : ℕ := eval% (block (width*51))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof51 : PLift (block (width*51) = mask51) :=
  ⟨by decide +kernel⟩

noncomputable def mask52 : ℕ := eval% (block (width*52))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof52 : PLift (block (width*52) = mask52) :=
  ⟨by decide +kernel⟩

noncomputable def mask53 : ℕ := eval% (block (width*53))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof53 : PLift (block (width*53) = mask53) :=
  ⟨by decide +kernel⟩

noncomputable def mask54 : ℕ := eval% (block (width*54))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof54 : PLift (block (width*54) = mask54) :=
  ⟨by decide +kernel⟩

noncomputable def mask55 : ℕ := eval% (block (width*55))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof55 : PLift (block (width*55) = mask55) :=
  ⟨by decide +kernel⟩

noncomputable def mask56 : ℕ := eval% (block (width*56))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof56 : PLift (block (width*56) = mask56) :=
  ⟨by decide +kernel⟩

noncomputable def mask57 : ℕ := eval% (block (width*57))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof57 : PLift (block (width*57) = mask57) :=
  ⟨by decide +kernel⟩

noncomputable def mask58 : ℕ := eval% (block (width*58))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof58 : PLift (block (width*58) = mask58) :=
  ⟨by decide +kernel⟩

noncomputable def mask59 : ℕ := eval% (block (width*59))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof59 : PLift (block (width*59) = mask59) :=
  ⟨by decide +kernel⟩

noncomputable def mask60 : ℕ := eval% (block (width*60))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof60 : PLift (block (width*60) = mask60) :=
  ⟨by decide +kernel⟩

noncomputable def mask61 : ℕ := eval% (block (width*61))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof61 : PLift (block (width*61) = mask61) :=
  ⟨by decide +kernel⟩

noncomputable def mask62 : ℕ := eval% (block (width*62))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof62 : PLift (block (width*62) = mask62) :=
  ⟨by decide +kernel⟩

noncomputable def mask63 : ℕ := eval% (block (width*63))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof63 : PLift (block (width*63) = mask63) :=
  ⟨by decide +kernel⟩

noncomputable def mask64 : ℕ := eval% (block (width*64))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof64 : PLift (block (width*64) = mask64) :=
  ⟨by decide +kernel⟩

noncomputable def mask65 : ℕ := eval% (block (width*65))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof65 : PLift (block (width*65) = mask65) :=
  ⟨by decide +kernel⟩

noncomputable def mask66 : ℕ := eval% (block (width*66))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof66 : PLift (block (width*66) = mask66) :=
  ⟨by decide +kernel⟩

noncomputable def mask67 : ℕ := eval% (block (width*67))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof67 : PLift (block (width*67) = mask67) :=
  ⟨by decide +kernel⟩

noncomputable def mask68 : ℕ := eval% (block (width*68))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof68 : PLift (block (width*68) = mask68) :=
  ⟨by decide +kernel⟩

noncomputable def mask69 : ℕ := eval% (block (width*69))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof69 : PLift (block (width*69) = mask69) :=
  ⟨by decide +kernel⟩

noncomputable def mask70 : ℕ := eval% (block (width*70))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof70 : PLift (block (width*70) = mask70) :=
  ⟨by decide +kernel⟩

noncomputable def mask71 : ℕ := eval% (block (width*71))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof71 : PLift (block (width*71) = mask71) :=
  ⟨by decide +kernel⟩

noncomputable def mask72 : ℕ := eval% (block (width*72))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof72 : PLift (block (width*72) = mask72) :=
  ⟨by decide +kernel⟩

noncomputable def mask73 : ℕ := eval% (block (width*73))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof73 : PLift (block (width*73) = mask73) :=
  ⟨by decide +kernel⟩

noncomputable def mask74 : ℕ := eval% (block (width*74))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof74 : PLift (block (width*74) = mask74) :=
  ⟨by decide +kernel⟩

noncomputable def mask75 : ℕ := eval% (block (width*75))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof75 : PLift (block (width*75) = mask75) :=
  ⟨by decide +kernel⟩

noncomputable def mask76 : ℕ := eval% (block (width*76))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof76 : PLift (block (width*76) = mask76) :=
  ⟨by decide +kernel⟩

noncomputable def mask77 : ℕ := eval% (block (width*77))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof77 : PLift (block (width*77) = mask77) :=
  ⟨by decide +kernel⟩

noncomputable def mask78 : ℕ := eval% (block (width*78))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof78 : PLift (block (width*78) = mask78) :=
  ⟨by decide +kernel⟩

noncomputable def mask79 : ℕ := eval% (block (width*79))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof79 : PLift (block (width*79) = mask79) :=
  ⟨by decide +kernel⟩

noncomputable def mask80 : ℕ := eval% (block (width*80))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof80 : PLift (block (width*80) = mask80) :=
  ⟨by decide +kernel⟩

noncomputable def mask81 : ℕ := eval% (block (width*81))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof81 : PLift (block (width*81) = mask81) :=
  ⟨by decide +kernel⟩

noncomputable def mask82 : ℕ := eval% (block (width*82))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof82 : PLift (block (width*82) = mask82) :=
  ⟨by decide +kernel⟩

noncomputable def mask83 : ℕ := eval% (block (width*83))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof83 : PLift (block (width*83) = mask83) :=
  ⟨by decide +kernel⟩

noncomputable def mask84 : ℕ := eval% (block (width*84))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof84 : PLift (block (width*84) = mask84) :=
  ⟨by decide +kernel⟩

noncomputable def mask85 : ℕ := eval% (block (width*85))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof85 : PLift (block (width*85) = mask85) :=
  ⟨by decide +kernel⟩

noncomputable def mask86 : ℕ := eval% (block (width*86))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof86 : PLift (block (width*86) = mask86) :=
  ⟨by decide +kernel⟩

noncomputable def mask87 : ℕ := eval% (block (width*87))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof87 : PLift (block (width*87) = mask87) :=
  ⟨by decide +kernel⟩

noncomputable def mask88 : ℕ := eval% (block (width*88))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof88 : PLift (block (width*88) = mask88) :=
  ⟨by decide +kernel⟩

noncomputable def mask89 : ℕ := eval% (block (width*89))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof89 : PLift (block (width*89) = mask89) :=
  ⟨by decide +kernel⟩

noncomputable def mask90 : ℕ := eval% (block (width*90))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof90 : PLift (block (width*90) = mask90) :=
  ⟨by decide +kernel⟩

noncomputable def mask91 : ℕ := eval% (block (width*91))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof91 : PLift (block (width*91) = mask91) :=
  ⟨by decide +kernel⟩

noncomputable def mask92 : ℕ := eval% (block (width*92))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof92 : PLift (block (width*92) = mask92) :=
  ⟨by decide +kernel⟩

noncomputable def mask93 : ℕ := eval% (block (width*93))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof93 : PLift (block (width*93) = mask93) :=
  ⟨by decide +kernel⟩

noncomputable def mask94 : ℕ := eval% (block (width*94))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof94 : PLift (block (width*94) = mask94) :=
  ⟨by decide +kernel⟩

noncomputable def mask95 : ℕ := eval% (block (width*95))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof95 : PLift (block (width*95) = mask95) :=
  ⟨by decide +kernel⟩

noncomputable def mask96 : ℕ := eval% (block (width*96))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof96 : PLift (block (width*96) = mask96) :=
  ⟨by decide +kernel⟩

noncomputable def mask97 : ℕ := eval% (block (width*97))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof97 : PLift (block (width*97) = mask97) :=
  ⟨by decide +kernel⟩

noncomputable def mask98 : ℕ := eval% (block (width*98))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof98 : PLift (block (width*98) = mask98) :=
  ⟨by decide +kernel⟩

noncomputable def mask99 : ℕ := eval% (block (width*99))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof99 : PLift (block (width*99) = mask99) :=
  ⟨by decide +kernel⟩

noncomputable def mask100 : ℕ := eval% (block (width*100))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof100 : PLift (block (width*100) = mask100) :=
  ⟨by decide +kernel⟩

noncomputable def mask101 : ℕ := eval% (block (width*101))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof101 : PLift (block (width*101) = mask101) :=
  ⟨by decide +kernel⟩

noncomputable def mask102 : ℕ := eval% (block (width*102))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof102 : PLift (block (width*102) = mask102) :=
  ⟨by decide +kernel⟩

noncomputable def mask103 : ℕ := eval% (block (width*103))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof103 : PLift (block (width*103) = mask103) :=
  ⟨by decide +kernel⟩

noncomputable def mask104 : ℕ := eval% (block (width*104))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof104 : PLift (block (width*104) = mask104) :=
  ⟨by decide +kernel⟩

noncomputable def mask105 : ℕ := eval% (block (width*105))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof105 : PLift (block (width*105) = mask105) :=
  ⟨by decide +kernel⟩

noncomputable def mask106 : ℕ := eval% (block (width*106))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof106 : PLift (block (width*106) = mask106) :=
  ⟨by decide +kernel⟩

noncomputable def mask107 : ℕ := eval% (block (width*107))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof107 : PLift (block (width*107) = mask107) :=
  ⟨by decide +kernel⟩

noncomputable def mask108 : ℕ := eval% (block (width*108))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof108 : PLift (block (width*108) = mask108) :=
  ⟨by decide +kernel⟩

noncomputable def mask109 : ℕ := eval% (block (width*109))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof109 : PLift (block (width*109) = mask109) :=
  ⟨by decide +kernel⟩

noncomputable def mask110 : ℕ := eval% (block (width*110))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof110 : PLift (block (width*110) = mask110) :=
  ⟨by decide +kernel⟩

noncomputable def mask111 : ℕ := eval% (block (width*111))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof111 : PLift (block (width*111) = mask111) :=
  ⟨by decide +kernel⟩

noncomputable def mask112 : ℕ := eval% (block (width*112))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof112 : PLift (block (width*112) = mask112) :=
  ⟨by decide +kernel⟩

noncomputable def mask113 : ℕ := eval% (block (width*113))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof113 : PLift (block (width*113) = mask113) :=
  ⟨by decide +kernel⟩

noncomputable def mask114 : ℕ := eval% (block (width*114))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof114 : PLift (block (width*114) = mask114) :=
  ⟨by decide +kernel⟩

noncomputable def mask115 : ℕ := eval% (block (width*115))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof115 : PLift (block (width*115) = mask115) :=
  ⟨by decide +kernel⟩

noncomputable def mask116 : ℕ := eval% (block (width*116))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof116 : PLift (block (width*116) = mask116) :=
  ⟨by decide +kernel⟩

noncomputable def mask117 : ℕ := eval% (block (width*117))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof117 : PLift (block (width*117) = mask117) :=
  ⟨by decide +kernel⟩

noncomputable def mask118 : ℕ := eval% (block (width*118))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof118 : PLift (block (width*118) = mask118) :=
  ⟨by decide +kernel⟩

noncomputable def mask119 : ℕ := eval% (block (width*119))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof119 : PLift (block (width*119) = mask119) :=
  ⟨by decide +kernel⟩

noncomputable def mask120 : ℕ := eval% (block (width*120))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof120 : PLift (block (width*120) = mask120) :=
  ⟨by decide +kernel⟩

noncomputable def mask121 : ℕ := eval% (block (width*121))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof121 : PLift (block (width*121) = mask121) :=
  ⟨by decide +kernel⟩

noncomputable def mask122 : ℕ := eval% (block (width*122))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof122 : PLift (block (width*122) = mask122) :=
  ⟨by decide +kernel⟩

noncomputable def mask123 : ℕ := eval% (block (width*123))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof123 : PLift (block (width*123) = mask123) :=
  ⟨by decide +kernel⟩

noncomputable def mask124 : ℕ := eval% (block (width*124))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof124 : PLift (block (width*124) = mask124) :=
  ⟨by decide +kernel⟩

noncomputable def mask125 : ℕ := eval% (block (width*125))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof125 : PLift (block (width*125) = mask125) :=
  ⟨by decide +kernel⟩

noncomputable def mask126 : ℕ := eval% (block (width*126))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof126 : PLift (block (width*126) = mask126) :=
  ⟨by decide +kernel⟩

noncomputable def mask127 : ℕ := eval% (block (width*127))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof127 : PLift (block (width*127) = mask127) :=
  ⟨by decide +kernel⟩

noncomputable def mask128 : ℕ := eval% (block (width*128))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof128 : PLift (block (width*128) = mask128) :=
  ⟨by decide +kernel⟩

noncomputable def mask129 : ℕ := eval% (block (width*129))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof129 : PLift (block (width*129) = mask129) :=
  ⟨by decide +kernel⟩

noncomputable def mask130 : ℕ := eval% (block (width*130))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof130 : PLift (block (width*130) = mask130) :=
  ⟨by decide +kernel⟩

noncomputable def mask131 : ℕ := eval% (block (width*131))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof131 : PLift (block (width*131) = mask131) :=
  ⟨by decide +kernel⟩

noncomputable def mask132 : ℕ := eval% (block (width*132))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof132 : PLift (block (width*132) = mask132) :=
  ⟨by decide +kernel⟩

noncomputable def mask133 : ℕ := eval% (block (width*133))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof133 : PLift (block (width*133) = mask133) :=
  ⟨by decide +kernel⟩

noncomputable def mask134 : ℕ := eval% (block (width*134))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof134 : PLift (block (width*134) = mask134) :=
  ⟨by decide +kernel⟩

noncomputable def mask135 : ℕ := eval% (block (width*135))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof135 : PLift (block (width*135) = mask135) :=
  ⟨by decide +kernel⟩

noncomputable def mask136 : ℕ := eval% (block (width*136))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof136 : PLift (block (width*136) = mask136) :=
  ⟨by decide +kernel⟩

noncomputable def mask137 : ℕ := eval% (block (width*137))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof137 : PLift (block (width*137) = mask137) :=
  ⟨by decide +kernel⟩

noncomputable def mask138 : ℕ := eval% (block (width*138))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof138 : PLift (block (width*138) = mask138) :=
  ⟨by decide +kernel⟩

noncomputable def mask139 : ℕ := eval% (block (width*139))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof139 : PLift (block (width*139) = mask139) :=
  ⟨by decide +kernel⟩

noncomputable def mask140 : ℕ := eval% (block (width*140))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof140 : PLift (block (width*140) = mask140) :=
  ⟨by decide +kernel⟩

noncomputable def mask141 : ℕ := eval% (block (width*141))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof141 : PLift (block (width*141) = mask141) :=
  ⟨by decide +kernel⟩

noncomputable def mask142 : ℕ := eval% (block (width*142))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof142 : PLift (block (width*142) = mask142) :=
  ⟨by decide +kernel⟩

noncomputable def mask143 : ℕ := eval% (block (width*143))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof143 : PLift (block (width*143) = mask143) :=
  ⟨by decide +kernel⟩

noncomputable def mask144 : ℕ := eval% (block (width*144))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof144 : PLift (block (width*144) = mask144) :=
  ⟨by decide +kernel⟩

noncomputable def mask145 : ℕ := eval% (block (width*145))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof145 : PLift (block (width*145) = mask145) :=
  ⟨by decide +kernel⟩

noncomputable def mask146 : ℕ := eval% (block (width*146))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof146 : PLift (block (width*146) = mask146) :=
  ⟨by decide +kernel⟩

noncomputable def mask147 : ℕ := eval% (block (width*147))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof147 : PLift (block (width*147) = mask147) :=
  ⟨by decide +kernel⟩

noncomputable def mask148 : ℕ := eval% (block (width*148))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof148 : PLift (block (width*148) = mask148) :=
  ⟨by decide +kernel⟩

noncomputable def mask149 : ℕ := eval% (block (width*149))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof149 : PLift (block (width*149) = mask149) :=
  ⟨by decide +kernel⟩

noncomputable def mask150 : ℕ := eval% (block (width*150))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof150 : PLift (block (width*150) = mask150) :=
  ⟨by decide +kernel⟩

noncomputable def mask151 : ℕ := eval% (block (width*151))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof151 : PLift (block (width*151) = mask151) :=
  ⟨by decide +kernel⟩

noncomputable def mask152 : ℕ := eval% (block (width*152))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof152 : PLift (block (width*152) = mask152) :=
  ⟨by decide +kernel⟩

noncomputable def mask153 : ℕ := eval% (block (width*153))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof153 : PLift (block (width*153) = mask153) :=
  ⟨by decide +kernel⟩

noncomputable def mask154 : ℕ := eval% (block (width*154))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof154 : PLift (block (width*154) = mask154) :=
  ⟨by decide +kernel⟩

noncomputable def mask155 : ℕ := eval% (block (width*155))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof155 : PLift (block (width*155) = mask155) :=
  ⟨by decide +kernel⟩

noncomputable def mask156 : ℕ := eval% (block (width*156))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof156 : PLift (block (width*156) = mask156) :=
  ⟨by decide +kernel⟩

noncomputable def mask157 : ℕ := eval% (block (width*157))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof157 : PLift (block (width*157) = mask157) :=
  ⟨by decide +kernel⟩

noncomputable def mask158 : ℕ := eval% (block (width*158))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof158 : PLift (block (width*158) = mask158) :=
  ⟨by decide +kernel⟩

noncomputable def mask159 : ℕ := eval% (block (width*159))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof159 : PLift (block (width*159) = mask159) :=
  ⟨by decide +kernel⟩

noncomputable def mask160 : ℕ := eval% (block (width*160))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof160 : PLift (block (width*160) = mask160) :=
  ⟨by decide +kernel⟩

noncomputable def mask161 : ℕ := eval% (block (width*161))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof161 : PLift (block (width*161) = mask161) :=
  ⟨by decide +kernel⟩

noncomputable def mask162 : ℕ := eval% (block (width*162))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof162 : PLift (block (width*162) = mask162) :=
  ⟨by decide +kernel⟩

noncomputable def mask163 : ℕ := eval% (block (width*163))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof163 : PLift (block (width*163) = mask163) :=
  ⟨by decide +kernel⟩

noncomputable def mask164 : ℕ := eval% (block (width*164))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof164 : PLift (block (width*164) = mask164) :=
  ⟨by decide +kernel⟩

noncomputable def mask165 : ℕ := eval% (block (width*165))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof165 : PLift (block (width*165) = mask165) :=
  ⟨by decide +kernel⟩

noncomputable def mask166 : ℕ := eval% (block (width*166))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof166 : PLift (block (width*166) = mask166) :=
  ⟨by decide +kernel⟩

noncomputable def mask167 : ℕ := eval% (block (width*167))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof167 : PLift (block (width*167) = mask167) :=
  ⟨by decide +kernel⟩

noncomputable def mask168 : ℕ := eval% (block (width*168))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof168 : PLift (block (width*168) = mask168) :=
  ⟨by decide +kernel⟩

noncomputable def mask169 : ℕ := eval% (block (width*169))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof169 : PLift (block (width*169) = mask169) :=
  ⟨by decide +kernel⟩

noncomputable def mask170 : ℕ := eval% (block (width*170))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof170 : PLift (block (width*170) = mask170) :=
  ⟨by decide +kernel⟩

noncomputable def mask171 : ℕ := eval% (block (width*171))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof171 : PLift (block (width*171) = mask171) :=
  ⟨by decide +kernel⟩

noncomputable def mask172 : ℕ := eval% (block (width*172))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof172 : PLift (block (width*172) = mask172) :=
  ⟨by decide +kernel⟩

noncomputable def mask173 : ℕ := eval% (block (width*173))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof173 : PLift (block (width*173) = mask173) :=
  ⟨by decide +kernel⟩

noncomputable def mask174 : ℕ := eval% (block (width*174))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof174 : PLift (block (width*174) = mask174) :=
  ⟨by decide +kernel⟩

noncomputable def mask175 : ℕ := eval% (block (width*175))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof175 : PLift (block (width*175) = mask175) :=
  ⟨by decide +kernel⟩

noncomputable def mask176 : ℕ := eval% (block (width*176))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof176 : PLift (block (width*176) = mask176) :=
  ⟨by decide +kernel⟩

noncomputable def mask177 : ℕ := eval% (block (width*177))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof177 : PLift (block (width*177) = mask177) :=
  ⟨by decide +kernel⟩

noncomputable def mask178 : ℕ := eval% (block (width*178))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof178 : PLift (block (width*178) = mask178) :=
  ⟨by decide +kernel⟩

noncomputable def mask179 : ℕ := eval% (block (width*179))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof179 : PLift (block (width*179) = mask179) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof171 : PLift (checked 171 mask170 0 = 512560726016) :=
  ⟨by decide +kernel⟩

theorem part65_341 : piece 171 341 = 30551 :=
  piece_left (r := 171) (by decide) (by decide) (by decide) (by decide) maskProof170.down
    (checked_decode (c := 30551) (d := 0) (by decide) countProof171.down).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof172 : PLift (checked 172 mask169 0 = 513047265280) :=
  ⟨by decide +kernel⟩

theorem part65_340 : piece 171 340 = 30580 :=
  piece_left (r := 172) (by decide) (by decide) (by decide) (by decide) maskProof169.down
    (checked_decode (c := 30580) (d := 0) (by decide) countProof172.down).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof173 : PLift (checked 173 mask168 0 = 516033609728) :=
  ⟨by decide +kernel⟩

theorem part65_339 : piece 171 339 = 30758 :=
  piece_left (r := 173) (by decide) (by decide) (by decide) (by decide) maskProof168.down
    (checked_decode (c := 30758) (d := 0) (by decide) countProof173.down).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof174 : PLift (checked 174 mask167 0 = 509876371456) :=
  ⟨by decide +kernel⟩

theorem part65_338 : piece 171 338 = 30391 :=
  piece_left (r := 174) (by decide) (by decide) (by decide) (by decide) maskProof167.down
    (checked_decode (c := 30391) (d := 0) (by decide) countProof174.down).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof175 : PLift (checked 175 mask166 0 = 510732009472) :=
  ⟨by decide +kernel⟩

theorem part65_337 : piece 171 337 = 30442 :=
  piece_left (r := 175) (by decide) (by decide) (by decide) (by decide) maskProof166.down
    (checked_decode (c := 30442) (d := 0) (by decide) countProof175.down).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof176 : PLift (checked 176 mask165 0 = 508148318208) :=
  ⟨by decide +kernel⟩

theorem part65_336 : piece 171 336 = 30288 :=
  piece_left (r := 176) (by decide) (by decide) (by decide) (by decide) maskProof165.down
    (checked_decode (c := 30288) (d := 0) (by decide) countProof176.down).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof177 : PLift (checked 177 mask164 0 = 514573991936) :=
  ⟨by decide +kernel⟩

theorem part65_335 : piece 171 335 = 30671 :=
  piece_left (r := 177) (by decide) (by decide) (by decide) (by decide) maskProof164.down
    (checked_decode (c := 30671) (d := 0) (by decide) countProof177.down).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof178 : PLift (checked 178 mask163 0 = 509456941056) :=
  ⟨by decide +kernel⟩

theorem part65_334 : piece 171 334 = 30366 :=
  piece_left (r := 178) (by decide) (by decide) (by decide) (by decide) maskProof163.down
    (checked_decode (c := 30366) (d := 0) (by decide) countProof178.down).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof179 : PLift (checked 179 mask162 0 = 511117885440) :=
  ⟨by decide +kernel⟩

theorem part65_333 : piece 171 333 = 30465 :=
  piece_left (r := 179) (by decide) (by decide) (by decide) (by decide) maskProof162.down
    (checked_decode (c := 30465) (d := 0) (by decide) countProof179.down).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof180 : PLift (checked 180 mask161 mask179 = 508316119032) :=
  ⟨by decide +kernel⟩

theorem part65_332 : piece 171 332 = 30298 :=
  piece_left (r := 180) (by decide) (by decide) (by decide) (by decide) maskProof161.down
    (checked_decode (c := 30298) (d := 28664) (by decide) countProof180.down).1

theorem part66_359 : piece 180 359 = 28664 :=
  piece_left (r := 180) (by decide) (by decide) (by decide) (by decide) maskProof179.down
    (checked_decode (c := 30298) (d := 28664) (by decide) countProof180.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof181 : PLift (checked 181 mask160 mask178 = 511050805144) :=
  ⟨by decide +kernel⟩

theorem part65_331 : piece 171 331 = 30461 :=
  piece_left (r := 181) (by decide) (by decide) (by decide) (by decide) maskProof160.down
    (checked_decode (c := 30461) (d := 28568) (by decide) countProof181.down).1

theorem part66_358 : piece 180 358 = 28568 :=
  piece_left (r := 181) (by decide) (by decide) (by decide) (by decide) maskProof178.down
    (checked_decode (c := 30461) (d := 28568) (by decide) countProof181.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof182 : PLift (checked 182 mask159 mask177 = 514053926833) :=
  ⟨by decide +kernel⟩

theorem part65_330 : piece 171 330 = 30640 :=
  piece_left (r := 182) (by decide) (by decide) (by decide) (by decide) maskProof159.down
    (checked_decode (c := 30640) (d := 28593) (by decide) countProof182.down).1

theorem part66_357 : piece 180 357 = 28593 :=
  piece_left (r := 182) (by decide) (by decide) (by decide) (by decide) maskProof177.down
    (checked_decode (c := 30640) (d := 28593) (by decide) countProof182.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof183 : PLift (checked 183 mask158 mask176 = 515027005476) :=
  ⟨by decide +kernel⟩

theorem part65_329 : piece 171 329 = 30698 :=
  piece_left (r := 183) (by decide) (by decide) (by decide) (by decide) maskProof158.down
    (checked_decode (c := 30698) (d := 28708) (by decide) countProof183.down).1

theorem part66_356 : piece 180 356 = 28708 :=
  piece_left (r := 183) (by decide) (by decide) (by decide) (by decide) maskProof176.down
    (checked_decode (c := 30698) (d := 28708) (by decide) countProof183.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof184 : PLift (checked 184 mask157 mask175 = 517191266279) :=
  ⟨by decide +kernel⟩

theorem part65_328 : piece 171 328 = 30827 :=
  piece_left (r := 184) (by decide) (by decide) (by decide) (by decide) maskProof157.down
    (checked_decode (c := 30827) (d := 28647) (by decide) countProof184.down).1

theorem part66_355 : piece 180 355 = 28647 :=
  piece_left (r := 184) (by decide) (by decide) (by decide) (by decide) maskProof175.down
    (checked_decode (c := 30827) (d := 28647) (by decide) countProof184.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof185 : PLift (checked 185 mask156 mask174 = 508802658272) :=
  ⟨by decide +kernel⟩

theorem part65_327 : piece 171 327 = 30327 :=
  piece_left (r := 185) (by decide) (by decide) (by decide) (by decide) maskProof156.down
    (checked_decode (c := 30327) (d := 28640) (by decide) countProof185.down).1

theorem part66_354 : piece 180 354 = 28640 :=
  piece_left (r := 185) (by decide) (by decide) (by decide) (by decide) maskProof174.down
    (checked_decode (c := 30327) (d := 28640) (by decide) countProof185.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof186 : PLift (checked 186 mask155 mask173 = 514020372577) :=
  ⟨by decide +kernel⟩

theorem part65_326 : piece 171 326 = 30638 :=
  piece_left (r := 186) (by decide) (by decide) (by decide) (by decide) maskProof155.down
    (checked_decode (c := 30638) (d := 28769) (by decide) countProof186.down).1

theorem part66_353 : piece 180 353 = 28769 :=
  piece_left (r := 186) (by decide) (by decide) (by decide) (by decide) maskProof173.down
    (checked_decode (c := 30638) (d := 28769) (by decide) countProof186.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof187 : PLift (checked 187 mask154 mask172 = 516318851104) :=
  ⟨by decide +kernel⟩

theorem part65_325 : piece 171 325 = 30775 :=
  piece_left (r := 187) (by decide) (by decide) (by decide) (by decide) maskProof154.down
    (checked_decode (c := 30775) (d := 28704) (by decide) countProof187.down).1

theorem part66_352 : piece 180 352 = 28704 :=
  piece_left (r := 187) (by decide) (by decide) (by decide) (by decide) maskProof172.down
    (checked_decode (c := 30775) (d := 28704) (by decide) countProof187.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof188 : PLift (checked 188 mask153 mask171 = 511570898853) :=
  ⟨by decide +kernel⟩

theorem part65_324 : piece 171 324 = 30492 :=
  piece_left (r := 188) (by decide) (by decide) (by decide) (by decide) maskProof153.down
    (checked_decode (c := 30492) (d := 28581) (by decide) countProof188.down).1

theorem part66_351 : piece 180 351 = 28581 :=
  piece_left (r := 188) (by decide) (by decide) (by decide) (by decide) maskProof171.down
    (checked_decode (c := 30492) (d := 28581) (by decide) countProof188.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof189 : PLift (checked 189 mask152 mask170 = 515479990539) :=
  ⟨by decide +kernel⟩

theorem part65_323 : piece 171 323 = 30725 :=
  piece_left (r := 189) (by decide) (by decide) (by decide) (by decide) maskProof152.down
    (checked_decode (c := 30725) (d := 28939) (by decide) countProof189.down).1

theorem part66_350 : piece 180 350 = 28939 :=
  piece_left (r := 189) (by decide) (by decide) (by decide) (by decide) maskProof170.down
    (checked_decode (c := 30725) (d := 28939) (by decide) countProof189.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof190 : PLift (checked 190 mask151 mask169 = 513349283748) :=
  ⟨by decide +kernel⟩

theorem part65_322 : piece 171 322 = 30598 :=
  piece_left (r := 190) (by decide) (by decide) (by decide) (by decide) maskProof151.down
    (checked_decode (c := 30598) (d := 28580) (by decide) countProof190.down).1

theorem part66_349 : piece 180 349 = 28580 :=
  piece_left (r := 190) (by decide) (by decide) (by decide) (by decide) maskProof169.down
    (checked_decode (c := 30598) (d := 28580) (by decide) countProof190.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof191 : PLift (checked 191 mask150 mask168 = 513617719313) :=
  ⟨by decide +kernel⟩

theorem part65_321 : piece 171 321 = 30614 :=
  piece_left (r := 191) (by decide) (by decide) (by decide) (by decide) maskProof150.down
    (checked_decode (c := 30614) (d := 28689) (by decide) countProof191.down).1

theorem part66_348 : piece 180 348 = 28689 :=
  piece_left (r := 191) (by decide) (by decide) (by decide) (by decide) maskProof168.down
    (checked_decode (c := 30614) (d := 28689) (by decide) countProof191.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof192 : PLift (checked 192 mask149 mask167 = 514355916936) :=
  ⟨by decide +kernel⟩

theorem part65_320 : piece 171 320 = 30658 :=
  piece_left (r := 192) (by decide) (by decide) (by decide) (by decide) maskProof149.down
    (checked_decode (c := 30658) (d := 28808) (by decide) countProof192.down).1

theorem part66_347 : piece 180 347 = 28808 :=
  piece_left (r := 192) (by decide) (by decide) (by decide) (by decide) maskProof167.down
    (checked_decode (c := 30658) (d := 28808) (by decide) countProof192.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof193 : PLift (checked 193 mask148 mask166 = 507846357204) :=
  ⟨by decide +kernel⟩

theorem part65_319 : piece 171 319 = 30270 :=
  piece_left (r := 193) (by decide) (by decide) (by decide) (by decide) maskProof148.down
    (checked_decode (c := 30270) (d := 28884) (by decide) countProof193.down).1

theorem part66_346 : piece 180 346 = 28884 :=
  piece_left (r := 193) (by decide) (by decide) (by decide) (by decide) maskProof166.down
    (checked_decode (c := 30270) (d := 28884) (by decide) countProof193.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof194 : PLift (checked 194 mask147 mask165 = 514523688993) :=
  ⟨by decide +kernel⟩

theorem part65_318 : piece 171 318 = 30668 :=
  piece_left (r := 194) (by decide) (by decide) (by decide) (by decide) maskProof147.down
    (checked_decode (c := 30668) (d := 28705) (by decide) countProof194.down).1

theorem part66_345 : piece 180 345 = 28705 :=
  piece_left (r := 194) (by decide) (by decide) (by decide) (by decide) maskProof165.down
    (checked_decode (c := 30668) (d := 28705) (by decide) countProof194.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof195 : PLift (checked 195 mask146 mask164 = 516050415573) :=
  ⟨by decide +kernel⟩

theorem part65_317 : piece 171 317 = 30759 :=
  piece_left (r := 195) (by decide) (by decide) (by decide) (by decide) maskProof146.down
    (checked_decode (c := 30759) (d := 28629) (by decide) countProof195.down).1

theorem part66_344 : piece 180 344 = 28629 :=
  piece_left (r := 195) (by decide) (by decide) (by decide) (by decide) maskProof164.down
    (checked_decode (c := 30759) (d := 28629) (by decide) countProof195.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof196 : PLift (checked 196 mask145 mask163 = 514305585351) :=
  ⟨by decide +kernel⟩

theorem part65_316 : piece 171 316 = 30655 :=
  piece_left (r := 196) (by decide) (by decide) (by decide) (by decide) maskProof145.down
    (checked_decode (c := 30655) (d := 28871) (by decide) countProof196.down).1

theorem part66_343 : piece 180 343 = 28871 :=
  piece_left (r := 196) (by decide) (by decide) (by decide) (by decide) maskProof163.down
    (checked_decode (c := 30655) (d := 28871) (by decide) countProof196.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof197 : PLift (checked 197 mask144 mask162 = 510228721446) :=
  ⟨by decide +kernel⟩

theorem part65_315 : piece 171 315 = 30412 :=
  piece_left (r := 197) (by decide) (by decide) (by decide) (by decide) maskProof144.down
    (checked_decode (c := 30412) (d := 28454) (by decide) countProof197.down).1

theorem part66_342 : piece 180 342 = 28454 :=
  piece_left (r := 197) (by decide) (by decide) (by decide) (by decide) maskProof162.down
    (checked_decode (c := 30412) (d := 28454) (by decide) countProof197.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof198 : PLift (checked 198 mask143 mask161 = 515597430923) :=
  ⟨by decide +kernel⟩

theorem part65_314 : piece 171 314 = 30732 :=
  piece_left (r := 198) (by decide) (by decide) (by decide) (by decide) maskProof143.down
    (checked_decode (c := 30732) (d := 28811) (by decide) countProof198.down).1

theorem part66_341 : piece 180 341 = 28811 :=
  piece_left (r := 198) (by decide) (by decide) (by decide) (by decide) maskProof161.down
    (checked_decode (c := 30732) (d := 28811) (by decide) countProof198.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof199 : PLift (checked 199 mask142 mask160 = 511956774739) :=
  ⟨by decide +kernel⟩

theorem part65_313 : piece 171 313 = 30515 :=
  piece_left (r := 199) (by decide) (by decide) (by decide) (by decide) maskProof142.down
    (checked_decode (c := 30515) (d := 28499) (by decide) countProof199.down).1

theorem part66_340 : piece 180 340 = 28499 :=
  piece_left (r := 199) (by decide) (by decide) (by decide) (by decide) maskProof160.down
    (checked_decode (c := 30515) (d := 28499) (by decide) countProof199.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof200 : PLift (checked 200 mask141 mask159 = 516453068862) :=
  ⟨by decide +kernel⟩

theorem part65_312 : piece 171 312 = 30783 :=
  piece_left (r := 200) (by decide) (by decide) (by decide) (by decide) maskProof141.down
    (checked_decode (c := 30783) (d := 28734) (by decide) countProof200.down).1

theorem part66_339 : piece 180 339 = 28734 :=
  piece_left (r := 200) (by decide) (by decide) (by decide) (by decide) maskProof159.down
    (checked_decode (c := 30783) (d := 28734) (by decide) countProof200.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof201 : PLift (checked 201 mask140 mask158 = 515295440864) :=
  ⟨by decide +kernel⟩

theorem part65_311 : piece 171 311 = 30714 :=
  piece_left (r := 201) (by decide) (by decide) (by decide) (by decide) maskProof140.down
    (checked_decode (c := 30714) (d := 28640) (by decide) countProof201.down).1

theorem part66_338 : piece 180 338 = 28640 :=
  piece_left (r := 201) (by decide) (by decide) (by decide) (by decide) maskProof158.down
    (checked_decode (c := 30714) (d := 28640) (by decide) countProof201.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof202 : PLift (checked 202 mask139 mask157 = 515144446024) :=
  ⟨by decide +kernel⟩

theorem part65_310 : piece 171 310 = 30705 :=
  piece_left (r := 202) (by decide) (by decide) (by decide) (by decide) maskProof139.down
    (checked_decode (c := 30705) (d := 28744) (by decide) countProof202.down).1

theorem part66_337 : piece 180 337 = 28744 :=
  piece_left (r := 202) (by decide) (by decide) (by decide) (by decide) maskProof157.down
    (checked_decode (c := 30705) (d := 28744) (by decide) countProof202.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof203 : PLift (checked 203 mask138 mask156 = 511688339485) :=
  ⟨by decide +kernel⟩

theorem part65_309 : piece 171 309 = 30499 :=
  piece_left (r := 203) (by decide) (by decide) (by decide) (by decide) maskProof138.down
    (checked_decode (c := 30499) (d := 28701) (by decide) countProof203.down).1

theorem part66_336 : piece 180 336 = 28701 :=
  piece_left (r := 203) (by decide) (by decide) (by decide) (by decide) maskProof156.down
    (checked_decode (c := 30499) (d := 28701) (by decide) countProof203.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof204 : PLift (checked 204 mask137 mask155 = 514943119277) :=
  ⟨by decide +kernel⟩

theorem part65_308 : piece 171 308 = 30693 :=
  piece_left (r := 204) (by decide) (by decide) (by decide) (by decide) maskProof137.down
    (checked_decode (c := 30693) (d := 28589) (by decide) countProof204.down).1

theorem part66_335 : piece 180 335 = 28589 :=
  piece_left (r := 204) (by decide) (by decide) (by decide) (by decide) maskProof155.down
    (checked_decode (c := 30693) (d := 28589) (by decide) countProof204.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof205 : PLift (checked 205 mask136 mask154 = 511403126639) :=
  ⟨by decide +kernel⟩

theorem part65_307 : piece 171 307 = 30482 :=
  piece_left (r := 205) (by decide) (by decide) (by decide) (by decide) maskProof136.down
    (checked_decode (c := 30482) (d := 28527) (by decide) countProof205.down).1

theorem part66_334 : piece 180 334 = 28527 :=
  piece_left (r := 205) (by decide) (by decide) (by decide) (by decide) maskProof154.down
    (checked_decode (c := 30482) (d := 28527) (by decide) countProof205.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof206 : PLift (checked 206 mask135 mask153 = 509440192757) :=
  ⟨by decide +kernel⟩

theorem part65_306 : piece 171 306 = 30365 :=
  piece_left (r := 206) (by decide) (by decide) (by decide) (by decide) maskProof135.down
    (checked_decode (c := 30365) (d := 28917) (by decide) countProof206.down).1

theorem part66_333 : piece 180 333 = 28917 :=
  piece_left (r := 206) (by decide) (by decide) (by decide) (by decide) maskProof153.down
    (checked_decode (c := 30365) (d := 28917) (by decide) countProof206.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof207 : PLift (checked 207 mask134 mask152 = 515194777833) :=
  ⟨by decide +kernel⟩

theorem part65_305 : piece 171 305 = 30708 :=
  piece_left (r := 207) (by decide) (by decide) (by decide) (by decide) maskProof134.down
    (checked_decode (c := 30708) (d := 28905) (by decide) countProof207.down).1

theorem part66_332 : piece 180 332 = 28905 :=
  piece_left (r := 207) (by decide) (by decide) (by decide) (by decide) maskProof152.down
    (checked_decode (c := 30708) (d := 28905) (by decide) countProof207.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof208 : PLift (checked 208 mask133 mask151 = 514943119257) :=
  ⟨by decide +kernel⟩

theorem part65_304 : piece 171 304 = 30693 :=
  piece_left (r := 208) (by decide) (by decide) (by decide) (by decide) maskProof133.down
    (checked_decode (c := 30693) (d := 28569) (by decide) countProof208.down).1

theorem part66_331 : piece 180 331 = 28569 :=
  piece_left (r := 208) (by decide) (by decide) (by decide) (by decide) maskProof151.down
    (checked_decode (c := 30693) (d := 28569) (by decide) countProof208.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof209 : PLift (checked 209 mask132 mask150 = 513399615775) :=
  ⟨by decide +kernel⟩

theorem part65_303 : piece 171 303 = 30601 :=
  piece_left (r := 209) (by decide) (by decide) (by decide) (by decide) maskProof132.down
    (checked_decode (c := 30601) (d := 28959) (by decide) countProof209.down).1

theorem part66_330 : piece 180 330 = 28959 :=
  piece_left (r := 209) (by decide) (by decide) (by decide) (by decide) maskProof150.down
    (checked_decode (c := 30601) (d := 28959) (by decide) countProof209.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof210 : PLift (checked 210 mask131 mask149 = 518332116945) :=
  ⟨by decide +kernel⟩

theorem part65_302 : piece 171 302 = 30895 :=
  piece_left (r := 210) (by decide) (by decide) (by decide) (by decide) maskProof131.down
    (checked_decode (c := 30895) (d := 28625) (by decide) countProof210.down).1

theorem part66_329 : piece 180 329 = 28625 :=
  piece_left (r := 210) (by decide) (by decide) (by decide) (by decide) maskProof149.down
    (checked_decode (c := 30895) (d := 28625) (by decide) countProof210.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof211 : PLift (checked 211 mask130 mask148 = 512694972275) :=
  ⟨by decide +kernel⟩

theorem part65_301 : piece 171 301 = 30559 :=
  piece_left (r := 211) (by decide) (by decide) (by decide) (by decide) maskProof130.down
    (checked_decode (c := 30559) (d := 28531) (by decide) countProof211.down).1

theorem part66_328 : piece 180 328 = 28531 :=
  piece_left (r := 211) (by decide) (by decide) (by decide) (by decide) maskProof148.down
    (checked_decode (c := 30559) (d := 28531) (by decide) countProof211.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof212 : PLift (checked 212 mask129 mask147 = 511503790221) :=
  ⟨by decide +kernel⟩

theorem part65_300 : piece 171 300 = 30488 :=
  piece_left (r := 212) (by decide) (by decide) (by decide) (by decide) maskProof129.down
    (checked_decode (c := 30488) (d := 28813) (by decide) countProof212.down).1

theorem part66_327 : piece 180 327 = 28813 :=
  piece_left (r := 212) (by decide) (by decide) (by decide) (by decide) maskProof147.down
    (checked_decode (c := 30488) (d := 28813) (by decide) countProof212.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof213 : PLift (checked 213 mask128 mask146 = 514087481512) :=
  ⟨by decide +kernel⟩

theorem part65_299 : piece 171 299 = 30642 :=
  piece_left (r := 213) (by decide) (by decide) (by decide) (by decide) maskProof128.down
    (checked_decode (c := 30642) (d := 28840) (by decide) countProof213.down).1

theorem part66_326 : piece 180 326 = 28840 :=
  piece_left (r := 213) (by decide) (by decide) (by decide) (by decide) maskProof146.down
    (checked_decode (c := 30642) (d := 28840) (by decide) countProof213.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof214 : PLift (checked 214 mask127 mask145 = 513248620407) :=
  ⟨by decide +kernel⟩

theorem part65_298 : piece 171 298 = 30592 :=
  piece_left (r := 214) (by decide) (by decide) (by decide) (by decide) maskProof127.down
    (checked_decode (c := 30592) (d := 28535) (by decide) countProof214.down).1

theorem part66_325 : piece 180 325 = 28535 :=
  piece_left (r := 214) (by decide) (by decide) (by decide) (by decide) maskProof145.down
    (checked_decode (c := 30592) (d := 28535) (by decide) countProof214.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof215 : PLift (checked 215 mask126 mask144 = 514775347413) :=
  ⟨by decide +kernel⟩

theorem part65_297 : piece 171 297 = 30683 :=
  piece_left (r := 215) (by decide) (by decide) (by decide) (by decide) maskProof126.down
    (checked_decode (c := 30683) (d := 28885) (by decide) countProof215.down).1

theorem part66_324 : piece 180 324 = 28885 :=
  piece_left (r := 215) (by decide) (by decide) (by decide) (by decide) maskProof144.down
    (checked_decode (c := 30683) (d := 28885) (by decide) countProof215.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof216 : PLift (checked 216 mask125 mask143 = 515865866569) :=
  ⟨by decide +kernel⟩

theorem part65_296 : piece 171 296 = 30748 :=
  piece_left (r := 216) (by decide) (by decide) (by decide) (by decide) maskProof125.down
    (checked_decode (c := 30748) (d := 29001) (by decide) countProof216.down).1

theorem part66_323 : piece 180 323 = 29001 :=
  piece_left (r := 216) (by decide) (by decide) (by decide) (by decide) maskProof143.down
    (checked_decode (c := 30748) (d := 29001) (by decide) countProof216.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof217 : PLift (checked 217 mask124 mask142 = 514473357308) :=
  ⟨by decide +kernel⟩

theorem part65_295 : piece 171 295 = 30665 :=
  piece_left (r := 217) (by decide) (by decide) (by decide) (by decide) maskProof124.down
    (checked_decode (c := 30665) (d := 28668) (by decide) countProof217.down).1

theorem part66_322 : piece 180 322 = 28668 :=
  piece_left (r := 217) (by decide) (by decide) (by decide) (by decide) maskProof142.down
    (checked_decode (c := 30665) (d := 28668) (by decide) countProof217.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof218 : PLift (checked 218 mask123 mask141 = 514909564880) :=
  ⟨by decide +kernel⟩

theorem part65_294 : piece 171 294 = 30691 :=
  piece_left (r := 218) (by decide) (by decide) (by decide) (by decide) maskProof123.down
    (checked_decode (c := 30691) (d := 28624) (by decide) countProof218.down).1

theorem part66_321 : piece 180 321 = 28624 :=
  piece_left (r := 218) (by decide) (by decide) (by decide) (by decide) maskProof141.down
    (checked_decode (c := 30691) (d := 28624) (by decide) countProof218.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof219 : PLift (checked 219 mask122 mask140 = 515211554848) :=
  ⟨by decide +kernel⟩

theorem part65_293 : piece 171 293 = 30709 :=
  piece_left (r := 219) (by decide) (by decide) (by decide) (by decide) maskProof122.down
    (checked_decode (c := 30709) (d := 28704) (by decide) countProof219.down).1

theorem part66_320 : piece 180 320 = 28704 :=
  piece_left (r := 219) (by decide) (by decide) (by decide) (by decide) maskProof140.down
    (checked_decode (c := 30709) (d := 28704) (by decide) countProof219.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof220 : PLift (checked 220 mask121 mask139 = 513567387581) :=
  ⟨by decide +kernel⟩

theorem part65_292 : piece 171 292 = 30611 :=
  piece_left (r := 220) (by decide) (by decide) (by decide) (by decide) maskProof121.down
    (checked_decode (c := 30611) (d := 28605) (by decide) countProof220.down).1

theorem part66_319 : piece 180 319 = 28605 :=
  piece_left (r := 220) (by decide) (by decide) (by decide) (by decide) maskProof139.down
    (checked_decode (c := 30611) (d := 28605) (by decide) countProof220.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof221 : PLift (checked 221 mask120 mask138 = 512728526875) :=
  ⟨by decide +kernel⟩

theorem part65_291 : piece 171 291 = 30561 :=
  piece_left (r := 221) (by decide) (by decide) (by decide) (by decide) maskProof120.down
    (checked_decode (c := 30561) (d := 28699) (by decide) countProof221.down).1

theorem part66_318 : piece 180 318 = 28699 :=
  piece_left (r := 221) (by decide) (by decide) (by decide) (by decide) maskProof138.down
    (checked_decode (c := 30561) (d := 28699) (by decide) countProof221.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof222 : PLift (checked 222 mask119 mask137 = 520345382992) :=
  ⟨by decide +kernel⟩

theorem part65_290 : piece 171 290 = 31015 :=
  piece_left (r := 222) (by decide) (by decide) (by decide) (by decide) maskProof119.down
    (checked_decode (c := 31015) (d := 28752) (by decide) countProof222.down).1

theorem part66_317 : piece 180 317 = 28752 :=
  piece_left (r := 222) (by decide) (by decide) (by decide) (by decide) maskProof137.down
    (checked_decode (c := 31015) (d := 28752) (by decide) countProof222.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof223 : PLift (checked 223 mask118 mask136 = 512275542078) :=
  ⟨by decide +kernel⟩

theorem part65_289 : piece 171 289 = 30534 :=
  piece_left (r := 223) (by decide) (by decide) (by decide) (by decide) maskProof118.down
    (checked_decode (c := 30534) (d := 28734) (by decide) countProof223.down).1

theorem part66_316 : piece 180 316 = 28734 :=
  piece_left (r := 223) (by decide) (by decide) (by decide) (by decide) maskProof136.down
    (checked_decode (c := 30534) (d := 28734) (by decide) countProof223.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof224 : PLift (checked 224 mask117 mask135 = 515530322113) :=
  ⟨by decide +kernel⟩

theorem part65_288 : piece 171 288 = 30728 :=
  piece_left (r := 224) (by decide) (by decide) (by decide) (by decide) maskProof117.down
    (checked_decode (c := 30728) (d := 28865) (by decide) countProof224.down).1

theorem part66_315 : piece 180 315 = 28865 :=
  piece_left (r := 224) (by decide) (by decide) (by decide) (by decide) maskProof135.down
    (checked_decode (c := 30728) (d := 28865) (by decide) countProof224.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof225 : PLift (checked 225 mask116 mask134 = 514758570031) :=
  ⟨by decide +kernel⟩

theorem part65_287 : piece 171 287 = 30682 :=
  piece_left (r := 225) (by decide) (by decide) (by decide) (by decide) maskProof116.down
    (checked_decode (c := 30682) (d := 28719) (by decide) countProof225.down).1

theorem part66_314 : piece 180 314 = 28719 :=
  piece_left (r := 225) (by decide) (by decide) (by decide) (by decide) maskProof134.down
    (checked_decode (c := 30682) (d := 28719) (by decide) countProof225.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof226 : PLift (checked 226 mask115 mask133 = 517728137292) :=
  ⟨by decide +kernel⟩

theorem part65_286 : piece 171 286 = 30859 :=
  piece_left (r := 226) (by decide) (by decide) (by decide) (by decide) maskProof115.down
    (checked_decode (c := 30859) (d := 28748) (by decide) countProof226.down).1

theorem part66_313 : piece 180 313 = 28748 :=
  piece_left (r := 226) (by decide) (by decide) (by decide) (by decide) maskProof133.down
    (checked_decode (c := 30859) (d := 28748) (by decide) countProof226.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof227 : PLift (checked 227 mask114 mask132 = 516016861075) :=
  ⟨by decide +kernel⟩

theorem part65_285 : piece 171 285 = 30757 :=
  piece_left (r := 227) (by decide) (by decide) (by decide) (by decide) maskProof114.down
    (checked_decode (c := 30757) (d := 28563) (by decide) countProof227.down).1

theorem part66_312 : piece 180 312 = 28563 :=
  piece_left (r := 227) (by decide) (by decide) (by decide) (by decide) maskProof132.down
    (checked_decode (c := 30757) (d := 28563) (by decide) countProof227.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof228 : PLift (checked 228 mask113 mask131 = 513248620809) :=
  ⟨by decide +kernel⟩

theorem part65_284 : piece 171 284 = 30592 :=
  piece_left (r := 228) (by decide) (by decide) (by decide) (by decide) maskProof113.down
    (checked_decode (c := 30592) (d := 28937) (by decide) countProof228.down).1

theorem part66_311 : piece 180 311 = 28937 :=
  piece_left (r := 228) (by decide) (by decide) (by decide) (by decide) maskProof131.down
    (checked_decode (c := 30592) (d := 28937) (by decide) countProof228.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof229 : PLift (checked 229 mask112 mask130 = 515144446070) :=
  ⟨by decide +kernel⟩

theorem part65_283 : piece 171 283 = 30705 :=
  piece_left (r := 229) (by decide) (by decide) (by decide) (by decide) maskProof112.down
    (checked_decode (c := 30705) (d := 28790) (by decide) countProof229.down).1

theorem part66_310 : piece 180 310 = 28790 :=
  piece_left (r := 229) (by decide) (by decide) (by decide) (by decide) maskProof130.down
    (checked_decode (c := 30705) (d := 28790) (by decide) countProof229.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof230 : PLift (checked 230 mask111 mask129 = 513936486515) :=
  ⟨by decide +kernel⟩

theorem part65_282 : piece 171 282 = 30633 :=
  piece_left (r := 230) (by decide) (by decide) (by decide) (by decide) maskProof111.down
    (checked_decode (c := 30633) (d := 28787) (by decide) countProof230.down).1

theorem part66_309 : piece 180 309 = 28787 :=
  piece_left (r := 230) (by decide) (by decide) (by decide) (by decide) maskProof129.down
    (checked_decode (c := 30633) (d := 28787) (by decide) countProof230.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof231 : PLift (checked 231 mask110 mask128 = 512426537034) :=
  ⟨by decide +kernel⟩

theorem part65_281 : piece 171 281 = 30543 :=
  piece_left (r := 231) (by decide) (by decide) (by decide) (by decide) maskProof110.down
    (checked_decode (c := 30543) (d := 28746) (by decide) countProof231.down).1

theorem part66_308 : piece 180 308 = 28746 :=
  piece_left (r := 231) (by decide) (by decide) (by decide) (by decide) maskProof128.down
    (checked_decode (c := 30543) (d := 28746) (by decide) countProof231.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof232 : PLift (checked 232 mask109 mask127 = 516755058616) :=
  ⟨by decide +kernel⟩

theorem part65_280 : piece 171 280 = 30801 :=
  piece_left (r := 232) (by decide) (by decide) (by decide) (by decide) maskProof109.down
    (checked_decode (c := 30801) (d := 28600) (by decide) countProof232.down).1

theorem part66_307 : piece 180 307 = 28600 :=
  piece_left (r := 232) (by decide) (by decide) (by decide) (by decide) maskProof127.down
    (checked_decode (c := 30801) (d := 28600) (by decide) countProof232.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof233 : PLift (checked 233 mask108 mask126 = 517711360305) :=
  ⟨by decide +kernel⟩

theorem part65_279 : piece 171 279 = 30858 :=
  piece_left (r := 233) (by decide) (by decide) (by decide) (by decide) maskProof108.down
    (checked_decode (c := 30858) (d := 28977) (by decide) countProof233.down).1

theorem part66_306 : piece 180 306 = 28977 :=
  piece_left (r := 233) (by decide) (by decide) (by decide) (by decide) maskProof126.down
    (checked_decode (c := 30858) (d := 28977) (by decide) countProof233.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof234 : PLift (checked 234 mask107 mask125 = 513919709451) :=
  ⟨by decide +kernel⟩

theorem part65_278 : piece 171 278 = 30632 :=
  piece_left (r := 234) (by decide) (by decide) (by decide) (by decide) maskProof107.down
    (checked_decode (c := 30632) (d := 28939) (by decide) countProof234.down).1

theorem part66_305 : piece 180 305 = 28939 :=
  piece_left (r := 234) (by decide) (by decide) (by decide) (by decide) maskProof125.down
    (checked_decode (c := 30632) (d := 28939) (by decide) countProof234.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof235 : PLift (checked 235 mask106 mask124 = 513298952483) :=
  ⟨by decide +kernel⟩

theorem part65_277 : piece 171 277 = 30595 :=
  piece_left (r := 235) (by decide) (by decide) (by decide) (by decide) maskProof106.down
    (checked_decode (c := 30595) (d := 28963) (by decide) countProof235.down).1

theorem part66_304 : piece 180 304 = 28963 :=
  piece_left (r := 235) (by decide) (by decide) (by decide) (by decide) maskProof124.down
    (checked_decode (c := 30595) (d := 28963) (by decide) countProof235.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof236 : PLift (checked 236 mask105 mask123 = 515781980332) :=
  ⟨by decide +kernel⟩

theorem part65_276 : piece 171 276 = 30743 :=
  piece_left (r := 236) (by decide) (by decide) (by decide) (by decide) maskProof105.down
    (checked_decode (c := 30743) (d := 28844) (by decide) countProof236.down).1

theorem part66_303 : piece 180 303 = 28844 :=
  piece_left (r := 236) (by decide) (by decide) (by decide) (by decide) maskProof123.down
    (checked_decode (c := 30743) (d := 28844) (by decide) countProof236.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof237 : PLift (checked 237 mask104 mask122 = 516637618268) :=
  ⟨by decide +kernel⟩

theorem part65_275 : piece 171 275 = 30794 :=
  piece_left (r := 237) (by decide) (by decide) (by decide) (by decide) maskProof104.down
    (checked_decode (c := 30794) (d := 28764) (by decide) countProof237.down).1

theorem part66_302 : piece 180 302 = 28764 :=
  piece_left (r := 237) (by decide) (by decide) (by decide) (by decide) maskProof122.down
    (checked_decode (c := 30794) (d := 28764) (by decide) countProof237.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof238 : PLift (checked 238 mask103 mask121 = 517946241331) :=
  ⟨by decide +kernel⟩

theorem part65_274 : piece 171 274 = 30872 :=
  piece_left (r := 238) (by decide) (by decide) (by decide) (by decide) maskProof103.down
    (checked_decode (c := 30872) (d := 28979) (by decide) countProof238.down).1

theorem part66_301 : piece 180 301 = 28979 :=
  piece_left (r := 238) (by decide) (by decide) (by decide) (by decide) maskProof121.down
    (checked_decode (c := 30872) (d := 28979) (by decide) countProof238.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof239 : PLift (checked 239 mask102 mask120 = 516201410764) :=
  ⟨by decide +kernel⟩

theorem part65_273 : piece 171 273 = 30768 :=
  piece_left (r := 239) (by decide) (by decide) (by decide) (by decide) maskProof102.down
    (checked_decode (c := 30768) (d := 28876) (by decide) countProof239.down).1

theorem part66_300 : piece 180 300 = 28876 :=
  piece_left (r := 239) (by decide) (by decide) (by decide) (by decide) maskProof120.down
    (checked_decode (c := 30768) (d := 28876) (by decide) countProof239.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof240 : PLift (checked 240 mask101 mask119 = 515228332383) :=
  ⟨by decide +kernel⟩

theorem part65_272 : piece 171 272 = 30710 :=
  piece_left (r := 240) (by decide) (by decide) (by decide) (by decide) maskProof101.down
    (checked_decode (c := 30710) (d := 29023) (by decide) countProof240.down).1

theorem part66_299 : piece 180 299 = 29023 :=
  piece_left (r := 240) (by decide) (by decide) (by decide) (by decide) maskProof119.down
    (checked_decode (c := 30710) (d := 29023) (by decide) countProof240.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof241 : PLift (checked 241 mask100 mask118 = 520479600846) :=
  ⟨by decide +kernel⟩

theorem part65_271 : piece 171 271 = 31023 :=
  piece_left (r := 241) (by decide) (by decide) (by decide) (by decide) maskProof100.down
    (checked_decode (c := 31023) (d := 28878) (by decide) countProof241.down).1

theorem part66_298 : piece 180 298 = 28878 :=
  piece_left (r := 241) (by decide) (by decide) (by decide) (by decide) maskProof118.down
    (checked_decode (c := 31023) (d := 28878) (by decide) countProof241.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof242 : PLift (checked 242 mask99 mask117 = 518751547776) :=
  ⟨by decide +kernel⟩

theorem part65_270 : piece 171 270 = 30920 :=
  piece_left (r := 242) (by decide) (by decide) (by decide) (by decide) maskProof99.down
    (checked_decode (c := 30920) (d := 29056) (by decide) countProof242.down).1

theorem part66_297 : piece 180 297 = 29056 :=
  piece_left (r := 242) (by decide) (by decide) (by decide) (by decide) maskProof117.down
    (checked_decode (c := 30920) (d := 29056) (by decide) countProof242.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof243 : PLift (checked 243 mask98 mask116 = 517879132460) :=
  ⟨by decide +kernel⟩

theorem part65_269 : piece 171 269 = 30868 :=
  piece_left (r := 243) (by decide) (by decide) (by decide) (by decide) maskProof98.down
    (checked_decode (c := 30868) (d := 28972) (by decide) countProof243.down).1

theorem part66_296 : piece 180 296 = 28972 :=
  piece_left (r := 243) (by decide) (by decide) (by decide) (by decide) maskProof116.down
    (checked_decode (c := 30868) (d := 28972) (by decide) countProof243.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof244 : PLift (checked 244 mask97 mask115 = 516620841121) :=
  ⟨by decide +kernel⟩

theorem part65_268 : piece 171 268 = 30793 :=
  piece_left (r := 244) (by decide) (by decide) (by decide) (by decide) maskProof97.down
    (checked_decode (c := 30793) (d := 28833) (by decide) countProof244.down).1

theorem part66_295 : piece 180 295 = 28833 :=
  piece_left (r := 244) (by decide) (by decide) (by decide) (by decide) maskProof115.down
    (checked_decode (c := 30793) (d := 28833) (by decide) countProof244.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof245 : PLift (checked 245 mask96 mask114 = 514624352282) :=
  ⟨by decide +kernel⟩

theorem part65_267 : piece 171 267 = 30674 :=
  piece_left (r := 245) (by decide) (by decide) (by decide) (by decide) maskProof96.down
    (checked_decode (c := 30674) (d := 28698) (by decide) countProof245.down).1

theorem part66_294 : piece 180 294 = 28698 :=
  piece_left (r := 245) (by decide) (by decide) (by decide) (by decide) maskProof114.down
    (checked_decode (c := 30674) (d := 28698) (by decide) countProof245.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof246 : PLift (checked 246 mask95 mask113 = 518298562811) :=
  ⟨by decide +kernel⟩

theorem part65_266 : piece 171 266 = 30893 :=
  piece_left (r := 246) (by decide) (by decide) (by decide) (by decide) maskProof95.down
    (checked_decode (c := 30893) (d := 28923) (by decide) countProof246.down).1

theorem part66_293 : piece 180 293 = 28923 :=
  piece_left (r := 246) (by decide) (by decide) (by decide) (by decide) maskProof113.down
    (checked_decode (c := 30893) (d := 28923) (by decide) countProof246.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof247 : PLift (checked 247 mask94 mask112 = 517946241260) :=
  ⟨by decide +kernel⟩

theorem part65_265 : piece 171 265 = 30872 :=
  piece_left (r := 247) (by decide) (by decide) (by decide) (by decide) maskProof94.down
    (checked_decode (c := 30872) (d := 28908) (by decide) countProof247.down).1

theorem part66_292 : piece 180 292 = 28908 :=
  piece_left (r := 247) (by decide) (by decide) (by decide) (by decide) maskProof112.down
    (checked_decode (c := 30872) (d := 28908) (by decide) countProof247.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof248 : PLift (checked 248 mask93 mask111 = 516822167686) :=
  ⟨by decide +kernel⟩

theorem part65_264 : piece 171 264 = 30805 :=
  piece_left (r := 248) (by decide) (by decide) (by decide) (by decide) maskProof93.down
    (checked_decode (c := 30805) (d := 28806) (by decide) countProof248.down).1

theorem part66_291 : piece 180 291 = 28806 :=
  piece_left (r := 248) (by decide) (by decide) (by decide) (by decide) maskProof111.down
    (checked_decode (c := 30805) (d := 28806) (by decide) countProof248.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof249 : PLift (checked 249 mask92 mask110 = 518315340077) :=
  ⟨by decide +kernel⟩

theorem part65_263 : piece 171 263 = 30894 :=
  piece_left (r := 249) (by decide) (by decide) (by decide) (by decide) maskProof92.down
    (checked_decode (c := 30894) (d := 28973) (by decide) countProof249.down).1

theorem part66_290 : piece 180 290 = 28973 :=
  piece_left (r := 249) (by decide) (by decide) (by decide) (by decide) maskProof110.down
    (checked_decode (c := 30894) (d := 28973) (by decide) countProof249.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof250 : PLift (checked 250 mask91 mask109 = 514590797988) :=
  ⟨by decide +kernel⟩

theorem part65_262 : piece 171 262 = 30672 :=
  piece_left (r := 250) (by decide) (by decide) (by decide) (by decide) maskProof91.down
    (checked_decode (c := 30672) (d := 28836) (by decide) countProof250.down).1

theorem part66_289 : piece 180 289 = 28836 :=
  piece_left (r := 250) (by decide) (by decide) (by decide) (by decide) maskProof109.down
    (checked_decode (c := 30672) (d := 28836) (by decide) countProof250.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof251 : PLift (checked 251 mask90 mask108 = 521117134967) :=
  ⟨by decide +kernel⟩

theorem part65_261 : piece 171 261 = 31061 :=
  piece_left (r := 251) (by decide) (by decide) (by decide) (by decide) maskProof90.down
    (checked_decode (c := 31061) (d := 28791) (by decide) countProof251.down).1

theorem part66_288 : piece 180 288 = 28791 :=
  piece_left (r := 251) (by decide) (by decide) (by decide) (by decide) maskProof108.down
    (checked_decode (c := 31061) (d := 28791) (by decide) countProof251.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof252 : PLift (checked 252 mask89 mask107 = 517627474303) :=
  ⟨by decide +kernel⟩

theorem part65_260 : piece 171 260 = 30853 :=
  piece_left (r := 252) (by decide) (by decide) (by decide) (by decide) maskProof89.down
    (checked_decode (c := 30853) (d := 29055) (by decide) countProof252.down).1

theorem part66_287 : piece 180 287 = 29055 :=
  piece_left (r := 252) (by decide) (by decide) (by decide) (by decide) maskProof107.down
    (checked_decode (c := 30853) (d := 29055) (by decide) countProof252.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof253 : PLift (checked 253 mask88 mask106 = 515865866538) :=
  ⟨by decide +kernel⟩

theorem part65_259 : piece 171 259 = 30748 :=
  piece_left (r := 253) (by decide) (by decide) (by decide) (by decide) maskProof88.down
    (checked_decode (c := 30748) (d := 28970) (by decide) countProof253.down).1

theorem part66_286 : piece 180 286 = 28970 :=
  piece_left (r := 253) (by decide) (by decide) (by decide) (by decide) maskProof106.down
    (checked_decode (c := 30748) (d := 28970) (by decide) countProof253.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof254 : PLift (checked 254 mask87 mask105 = 519405859304) :=
  ⟨by decide +kernel⟩

theorem part65_258 : piece 171 258 = 30959 :=
  piece_left (r := 254) (by decide) (by decide) (by decide) (by decide) maskProof87.down
    (checked_decode (c := 30959) (d := 29160) (by decide) countProof254.down).1

theorem part66_285 : piece 180 285 = 29160 :=
  piece_left (r := 254) (by decide) (by decide) (by decide) (by decide) maskProof105.down
    (checked_decode (c := 30959) (d := 29160) (by decide) countProof254.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof255 : PLift (checked 255 mask86 mask104 = 520479601031) :=
  ⟨by decide +kernel⟩

theorem part65_257 : piece 171 257 = 31023 :=
  piece_left (r := 255) (by decide) (by decide) (by decide) (by decide) maskProof86.down
    (checked_decode (c := 31023) (d := 29063) (by decide) countProof255.down).1

theorem part66_284 : piece 180 284 = 29063 :=
  piece_left (r := 255) (by decide) (by decide) (by decide) (by decide) maskProof104.down
    (checked_decode (c := 31023) (d := 29063) (by decide) countProof255.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof256 : PLift (checked 256 mask85 mask103 = 522308317473) :=
  ⟨by decide +kernel⟩

theorem part65_256 : piece 171 256 = 31132 :=
  piece_left (r := 256) (by decide) (by decide) (by decide) (by decide) maskProof85.down
    (checked_decode (c := 31132) (d := 28961) (by decide) countProof256.down).1

theorem part66_283 : piece 180 283 = 28961 :=
  piece_left (r := 256) (by decide) (by decide) (by decide) (by decide) maskProof103.down
    (checked_decode (c := 31132) (d := 28961) (by decide) countProof256.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof257 : PLift (checked 257 mask84 mask102 = 520127279284) :=
  ⟨by decide +kernel⟩

theorem part65_255 : piece 171 255 = 31002 :=
  piece_left (r := 257) (by decide) (by decide) (by decide) (by decide) maskProof84.down
    (checked_decode (c := 31002) (d := 28852) (by decide) countProof257.down).1

theorem part66_282 : piece 180 282 = 28852 :=
  piece_left (r := 257) (by decide) (by decide) (by decide) (by decide) maskProof102.down
    (checked_decode (c := 31002) (d := 28852) (by decide) countProof257.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof258 : PLift (checked 258 mask83 mask101 = 520882254227) :=
  ⟨by decide +kernel⟩

theorem part65_254 : piece 171 254 = 31047 :=
  piece_left (r := 258) (by decide) (by decide) (by decide) (by decide) maskProof83.down
    (checked_decode (c := 31047) (d := 29075) (by decide) countProof258.down).1

theorem part66_281 : piece 180 281 = 29075 :=
  piece_left (r := 258) (by decide) (by decide) (by decide) (by decide) maskProof101.down
    (checked_decode (c := 31047) (d := 29075) (by decide) countProof258.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof259 : PLift (checked 259 mask82 mask100 = 522576752955) :=
  ⟨by decide +kernel⟩

theorem part65_253 : piece 171 253 = 31148 :=
  piece_left (r := 259) (by decide) (by decide) (by decide) (by decide) maskProof82.down
    (checked_decode (c := 31148) (d := 28987) (by decide) countProof259.down).1

theorem part66_280 : piece 180 280 = 28987 :=
  piece_left (r := 259) (by decide) (by decide) (by decide) (by decide) maskProof100.down
    (checked_decode (c := 31148) (d := 28987) (by decide) countProof259.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof260 : PLift (checked 260 mask81 mask99 = 517308707064) :=
  ⟨by decide +kernel⟩

theorem part65_252 : piece 171 252 = 30834 :=
  piece_left (r := 260) (by decide) (by decide) (by decide) (by decide) maskProof81.down
    (checked_decode (c := 30834) (d := 28920) (by decide) countProof260.down).1

theorem part66_279 : piece 180 279 = 28920 :=
  piece_left (r := 260) (by decide) (by decide) (by decide) (by decide) maskProof99.down
    (checked_decode (c := 30834) (d := 28920) (by decide) countProof260.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof261 : PLift (checked 261 mask80 mask98 = 520999694766) :=
  ⟨by decide +kernel⟩

theorem part65_251 : piece 171 251 = 31054 :=
  piece_left (r := 261) (by decide) (by decide) (by decide) (by decide) maskProof80.down
    (checked_decode (c := 31054) (d := 29102) (by decide) countProof261.down).1

theorem part66_278 : piece 180 278 = 29102 :=
  piece_left (r := 261) (by decide) (by decide) (by decide) (by decide) maskProof98.down
    (checked_decode (c := 31054) (d := 29102) (by decide) countProof261.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof262 : PLift (checked 262 mask79 mask97 = 518952874510) :=
  ⟨by decide +kernel⟩

theorem part65_250 : piece 171 250 = 30932 :=
  piece_left (r := 262) (by decide) (by decide) (by decide) (by decide) maskProof79.down
    (checked_decode (c := 30932) (d := 29198) (by decide) countProof262.down).1

theorem part66_277 : piece 180 277 = 29198 :=
  piece_left (r := 262) (by decide) (by decide) (by decide) (by decide) maskProof97.down
    (checked_decode (c := 30932) (d := 29198) (by decide) countProof262.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof263 : PLift (checked 263 mask78 mask96 = 520479600953) :=
  ⟨by decide +kernel⟩

theorem part65_249 : piece 171 249 = 31023 :=
  piece_left (r := 263) (by decide) (by decide) (by decide) (by decide) maskProof78.down
    (checked_decode (c := 31023) (d := 28985) (by decide) countProof263.down).1

theorem part66_276 : piece 180 276 = 28985 :=
  piece_left (r := 263) (by decide) (by decide) (by decide) (by decide) maskProof96.down
    (checked_decode (c := 31023) (d := 28985) (by decide) countProof263.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof264 : PLift (checked 264 mask77 mask95 = 520378937741) :=
  ⟨by decide +kernel⟩

theorem part65_248 : piece 171 248 = 31017 :=
  piece_left (r := 264) (by decide) (by decide) (by decide) (by decide) maskProof77.down
    (checked_decode (c := 31017) (d := 29069) (by decide) countProof264.down).1

theorem part66_275 : piece 180 275 = 29069 :=
  piece_left (r := 264) (by decide) (by decide) (by decide) (by decide) maskProof95.down
    (checked_decode (c := 31017) (d := 29069) (by decide) countProof264.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof265 : PLift (checked 265 mask76 mask94 = 521620451685) :=
  ⟨by decide +kernel⟩

theorem part65_247 : piece 171 247 = 31091 :=
  piece_left (r := 265) (by decide) (by decide) (by decide) (by decide) maskProof76.down
    (checked_decode (c := 31091) (d := 29029) (by decide) countProof265.down).1

theorem part66_274 : piece 180 274 = 29029 :=
  piece_left (r := 265) (by decide) (by decide) (by decide) (by decide) maskProof94.down
    (checked_decode (c := 31091) (d := 29029) (by decide) countProof265.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof266 : PLift (checked 266 mask75 mask93 = 518801879269) :=
  ⟨by decide +kernel⟩

theorem part65_246 : piece 171 246 = 30923 :=
  piece_left (r := 266) (by decide) (by decide) (by decide) (by decide) maskProof75.down
    (checked_decode (c := 30923) (d := 28901) (by decide) countProof266.down).1

theorem part66_273 : piece 180 273 = 28901 :=
  piece_left (r := 266) (by decide) (by decide) (by decide) (by decide) maskProof93.down
    (checked_decode (c := 30923) (d := 28901) (by decide) countProof266.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof267 : PLift (checked 267 mask74 mask92 = 521284907425) :=
  ⟨by decide +kernel⟩

theorem part65_245 : piece 171 245 = 31071 :=
  piece_left (r := 267) (by decide) (by decide) (by decide) (by decide) maskProof74.down
    (checked_decode (c := 31071) (d := 29089) (by decide) countProof267.down).1

theorem part66_272 : piece 180 272 = 29089 :=
  piece_left (r := 267) (by decide) (by decide) (by decide) (by decide) maskProof92.down
    (checked_decode (c := 31071) (d := 29089) (by decide) countProof267.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof268 : PLift (checked 268 mask73 mask91 = 522861965813) :=
  ⟨by decide +kernel⟩

theorem part65_244 : piece 171 244 = 31165 :=
  piece_left (r := 268) (by decide) (by decide) (by decide) (by decide) maskProof73.down
    (checked_decode (c := 31165) (d := 29173) (by decide) countProof268.down).1

theorem part66_271 : piece 180 271 = 29173 :=
  piece_left (r := 268) (by decide) (by decide) (by decide) (by decide) maskProof91.down
    (checked_decode (c := 31165) (d := 29173) (by decide) countProof268.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof269 : PLift (checked 269 mask72 mask90 = 524069925472) :=
  ⟨by decide +kernel⟩

theorem part65_243 : piece 171 243 = 31237 :=
  piece_left (r := 269) (by decide) (by decide) (by decide) (by decide) maskProof72.down
    (checked_decode (c := 31237) (d := 29280) (by decide) countProof269.down).1

theorem part66_270 : piece 180 270 = 29280 :=
  piece_left (r := 269) (by decide) (by decide) (by decide) (by decide) maskProof90.down
    (checked_decode (c := 31237) (d := 29280) (by decide) countProof269.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof270 : PLift (checked 270 mask71 mask89 = 524774568563) :=
  ⟨by decide +kernel⟩

theorem part65_242 : piece 171 242 = 31279 :=
  piece_left (r := 270) (by decide) (by decide) (by decide) (by decide) maskProof71.down
    (checked_decode (c := 31279) (d := 29299) (by decide) countProof270.down).1

theorem part66_269 : piece 180 269 = 29299 :=
  piece_left (r := 270) (by decide) (by decide) (by decide) (by decide) maskProof89.down
    (checked_decode (c := 31279) (d := 29299) (by decide) countProof270.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof271 : PLift (checked 271 mask70 mask88 = 526552953179) :=
  ⟨by decide +kernel⟩

theorem part65_241 : piece 171 241 = 31385 :=
  piece_left (r := 271) (by decide) (by decide) (by decide) (by decide) maskProof70.down
    (checked_decode (c := 31385) (d := 29019) (by decide) countProof271.down).1

theorem part66_268 : piece 180 268 = 29019 :=
  piece_left (r := 271) (by decide) (by decide) (by decide) (by decide) maskProof88.down
    (checked_decode (c := 31385) (d := 29019) (by decide) countProof271.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof272 : PLift (checked 272 mask69 mask87 = 524925563338) :=
  ⟨by decide +kernel⟩

theorem part65_240 : piece 171 240 = 31288 :=
  piece_left (r := 272) (by decide) (by decide) (by decide) (by decide) maskProof69.down
    (checked_decode (c := 31288) (d := 29130) (by decide) countProof272.down).1

theorem part66_267 : piece 180 267 = 29130 :=
  piece_left (r := 272) (by decide) (by decide) (by decide) (by decide) maskProof87.down
    (checked_decode (c := 31288) (d := 29130) (by decide) countProof272.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof273 : PLift (checked 273 mask68 mask86 = 525412102651) :=
  ⟨by decide +kernel⟩

theorem part65_239 : piece 171 239 = 31317 :=
  piece_left (r := 273) (by decide) (by decide) (by decide) (by decide) maskProof68.down
    (checked_decode (c := 31317) (d := 29179) (by decide) countProof273.down).1

theorem part66_266 : piece 180 266 = 29179 :=
  piece_left (r := 273) (by decide) (by decide) (by decide) (by decide) maskProof86.down
    (checked_decode (c := 31317) (d := 29179) (by decide) countProof273.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof274 : PLift (checked 274 mask67 mask85 = 522039882253) :=
  ⟨by decide +kernel⟩

theorem part65_238 : piece 171 238 = 31116 :=
  piece_left (r := 274) (by decide) (by decide) (by decide) (by decide) maskProof67.down
    (checked_decode (c := 31116) (d := 29197) (by decide) countProof274.down).1

theorem part66_265 : piece 180 265 = 29197 :=
  piece_left (r := 274) (by decide) (by decide) (by decide) (by decide) maskProof85.down
    (checked_decode (c := 31116) (d := 29197) (by decide) countProof274.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof275 : PLift (checked 275 mask66 mask84 = 525110112754) :=
  ⟨by decide +kernel⟩

theorem part65_237 : piece 171 237 = 31299 :=
  piece_left (r := 275) (by decide) (by decide) (by decide) (by decide) maskProof66.down
    (checked_decode (c := 31299) (d := 29170) (by decide) countProof275.down).1

theorem part66_264 : piece 180 264 = 29170 :=
  piece_left (r := 275) (by decide) (by decide) (by decide) (by decide) maskProof84.down
    (checked_decode (c := 31299) (d := 29170) (by decide) countProof275.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof276 : PLift (checked 276 mask65 mask83 = 525009449553) :=
  ⟨by decide +kernel⟩

theorem part65_236 : piece 171 236 = 31293 :=
  piece_left (r := 276) (by decide) (by decide) (by decide) (by decide) maskProof65.down
    (checked_decode (c := 31293) (d := 29265) (by decide) countProof276.down).1

theorem part66_263 : piece 180 263 = 29265 :=
  piece_left (r := 276) (by decide) (by decide) (by decide) (by decide) maskProof83.down
    (checked_decode (c := 31293) (d := 29265) (by decide) countProof276.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof277 : PLift (checked 277 mask64 mask82 = 525714092647) :=
  ⟨by decide +kernel⟩

theorem part65_235 : piece 171 235 = 31335 :=
  piece_left (r := 277) (by decide) (by decide) (by decide) (by decide) maskProof64.down
    (checked_decode (c := 31335) (d := 29287) (by decide) countProof277.down).1

theorem part66_262 : piece 180 262 = 29287 :=
  piece_left (r := 277) (by decide) (by decide) (by decide) (by decide) maskProof82.down
    (checked_decode (c := 31335) (d := 29287) (by decide) countProof277.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof278 : PLift (checked 278 mask63 mask81 = 526116745646) :=
  ⟨by decide +kernel⟩

theorem part65_234 : piece 171 234 = 31359 :=
  piece_left (r := 278) (by decide) (by decide) (by decide) (by decide) maskProof63.down
    (checked_decode (c := 31359) (d := 29102) (by decide) countProof278.down).1

theorem part66_261 : piece 180 261 = 29102 :=
  piece_left (r := 278) (by decide) (by decide) (by decide) (by decide) maskProof81.down
    (checked_decode (c := 31359) (d := 29102) (by decide) countProof278.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof279 : PLift (checked 279 mask62 mask80 = 526569730591) :=
  ⟨by decide +kernel⟩

theorem part65_233 : piece 171 233 = 31386 :=
  piece_left (r := 279) (by decide) (by decide) (by decide) (by decide) maskProof62.down
    (checked_decode (c := 31386) (d := 29215) (by decide) countProof279.down).1

theorem part66_260 : piece 180 260 = 29215 :=
  piece_left (r := 279) (by decide) (by decide) (by decide) (by decide) maskProof80.down
    (checked_decode (c := 31386) (d := 29215) (by decide) countProof279.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof280 : PLift (checked 280 mask61 mask79 = 528834655175) :=
  ⟨by decide +kernel⟩

theorem part65_232 : piece 171 232 = 31521 :=
  piece_left (r := 280) (by decide) (by decide) (by decide) (by decide) maskProof61.down
    (checked_decode (c := 31521) (d := 29639) (by decide) countProof280.down).1

theorem part66_259 : piece 180 259 = 29639 :=
  piece_left (r := 280) (by decide) (by decide) (by decide) (by decide) maskProof79.down
    (checked_decode (c := 31521) (d := 29639) (by decide) countProof280.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof281 : PLift (checked 281 mask60 mask78 = 527861576214) :=
  ⟨by decide +kernel⟩

theorem part65_231 : piece 171 231 = 31463 :=
  piece_left (r := 281) (by decide) (by decide) (by decide) (by decide) maskProof60.down
    (checked_decode (c := 31463) (d := 29206) (by decide) countProof281.down).1

theorem part66_258 : piece 180 258 = 29206 :=
  piece_left (r := 281) (by decide) (by decide) (by decide) (by decide) maskProof78.down
    (checked_decode (c := 31463) (d := 29206) (by decide) countProof281.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof282 : PLift (checked 282 mask59 mask77 = 527911907868) :=
  ⟨by decide +kernel⟩

theorem part65_230 : piece 171 230 = 31466 :=
  piece_left (r := 282) (by decide) (by decide) (by decide) (by decide) maskProof59.down
    (checked_decode (c := 31466) (d := 29212) (by decide) countProof282.down).1

theorem part66_257 : piece 180 257 = 29212 :=
  piece_left (r := 282) (by decide) (by decide) (by decide) (by decide) maskProof77.down
    (checked_decode (c := 31466) (d := 29212) (by decide) countProof282.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof283 : PLift (checked 283 mask58 mask76 = 526234186517) :=
  ⟨by decide +kernel⟩

theorem part65_229 : piece 171 229 = 31366 :=
  piece_left (r := 283) (by decide) (by decide) (by decide) (by decide) maskProof58.down
    (checked_decode (c := 31366) (d := 29461) (by decide) countProof283.down).1

theorem part66_256 : piece 180 256 = 29461 :=
  piece_left (r := 283) (by decide) (by decide) (by decide) (by decide) maskProof76.down
    (checked_decode (c := 31366) (d := 29461) (by decide) countProof283.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof284 : PLift (checked 284 mask57 mask75 = 527240819191) :=
  ⟨by decide +kernel⟩

theorem part65_228 : piece 171 228 = 31426 :=
  piece_left (r := 284) (by decide) (by decide) (by decide) (by decide) maskProof57.down
    (checked_decode (c := 31426) (d := 29175) (by decide) countProof284.down).1

theorem part66_255 : piece 180 255 = 29175 :=
  piece_left (r := 284) (by decide) (by decide) (by decide) (by decide) maskProof75.down
    (checked_decode (c := 31426) (d := 29175) (by decide) countProof284.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof285 : PLift (checked 285 mask56 mask74 = 525479211808) :=
  ⟨by decide +kernel⟩

theorem part65_227 : piece 171 227 = 31321 :=
  piece_left (r := 285) (by decide) (by decide) (by decide) (by decide) maskProof56.down
    (checked_decode (c := 31321) (d := 29472) (by decide) countProof285.down).1

theorem part66_254 : piece 180 254 = 29472 :=
  piece_left (r := 285) (by decide) (by decide) (by decide) (by decide) maskProof74.down
    (checked_decode (c := 31321) (d := 29472) (by decide) countProof285.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof286 : PLift (checked 286 mask55 mask73 = 527576363600) :=
  ⟨by decide +kernel⟩

theorem part65_226 : piece 171 226 = 31446 :=
  piece_left (r := 286) (by decide) (by decide) (by decide) (by decide) maskProof55.down
    (checked_decode (c := 31446) (d := 29264) (by decide) countProof286.down).1

theorem part66_253 : piece 180 253 = 29264 :=
  piece_left (r := 286) (by decide) (by decide) (by decide) (by decide) maskProof73.down
    (checked_decode (c := 31446) (d := 29264) (by decide) countProof286.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof287 : PLift (checked 287 mask54 mask72 = 528197120528) :=
  ⟨by decide +kernel⟩

theorem part65_225 : piece 171 225 = 31483 :=
  piece_left (r := 287) (by decide) (by decide) (by decide) (by decide) maskProof54.down
    (checked_decode (c := 31483) (d := 29200) (by decide) countProof287.down).1

theorem part66_252 : piece 180 252 = 29200 :=
  piece_left (r := 287) (by decide) (by decide) (by decide) (by decide) maskProof72.down
    (checked_decode (c := 31483) (d := 29200) (by decide) countProof287.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof288 : PLift (checked 288 mask53 mask71 = 531804222340) :=
  ⟨by decide +kernel⟩

theorem part65_224 : piece 171 224 = 31698 :=
  piece_left (r := 288) (by decide) (by decide) (by decide) (by decide) maskProof53.down
    (checked_decode (c := 31698) (d := 29572) (by decide) countProof288.down).1

theorem part66_251 : piece 180 251 = 29572 :=
  piece_left (r := 288) (by decide) (by decide) (by decide) (by decide) maskProof71.down
    (checked_decode (c := 31698) (d := 29572) (by decide) countProof288.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof289 : PLift (checked 289 mask52 mask70 = 529354748650) :=
  ⟨by decide +kernel⟩

theorem part65_223 : piece 171 223 = 31552 :=
  piece_left (r := 289) (by decide) (by decide) (by decide) (by decide) maskProof52.down
    (checked_decode (c := 31552) (d := 29418) (by decide) countProof289.down).1

theorem part66_250 : piece 180 250 = 29418 :=
  piece_left (r := 289) (by decide) (by decide) (by decide) (by decide) maskProof70.down
    (checked_decode (c := 31552) (d := 29418) (by decide) countProof289.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof290 : PLift (checked 290 mask51 mask69 = 531921662494) :=
  ⟨by decide +kernel⟩

theorem part65_222 : piece 171 222 = 31705 :=
  piece_left (r := 290) (by decide) (by decide) (by decide) (by decide) maskProof51.down
    (checked_decode (c := 31705) (d := 29214) (by decide) countProof290.down).1

theorem part66_249 : piece 180 249 = 29214 :=
  piece_left (r := 290) (by decide) (by decide) (by decide) (by decide) maskProof69.down
    (checked_decode (c := 31705) (d := 29214) (by decide) countProof290.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof291 : PLift (checked 291 mask50 mask68 = 532777300707) :=
  ⟨by decide +kernel⟩

theorem part65_221 : piece 171 221 = 31756 :=
  piece_left (r := 291) (by decide) (by decide) (by decide) (by decide) maskProof50.down
    (checked_decode (c := 31756) (d := 29411) (by decide) countProof291.down).1

theorem part66_248 : piece 180 248 = 29411 :=
  piece_left (r := 291) (by decide) (by decide) (by decide) (by decide) maskProof68.down
    (checked_decode (c := 31756) (d := 29411) (by decide) countProof291.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof292 : PLift (checked 292 mask49 mask67 = 535159665479) :=
  ⟨by decide +kernel⟩

theorem part65_220 : piece 171 220 = 31898 :=
  piece_left (r := 292) (by decide) (by decide) (by decide) (by decide) maskProof49.down
    (checked_decode (c := 31898) (d := 29511) (by decide) countProof292.down).1

theorem part66_247 : piece 180 247 = 29511 :=
  piece_left (r := 292) (by decide) (by decide) (by decide) (by decide) maskProof67.down
    (checked_decode (c := 31898) (d := 29511) (by decide) countProof292.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof293 : PLift (checked 293 mask48 mask66 = 529270862784) :=
  ⟨by decide +kernel⟩

theorem part65_219 : piece 171 219 = 31547 :=
  piece_left (r := 293) (by decide) (by decide) (by decide) (by decide) maskProof48.down
    (checked_decode (c := 31547) (d := 29632) (by decide) countProof293.down).1

theorem part66_246 : piece 180 246 = 29632 :=
  piece_left (r := 293) (by decide) (by decide) (by decide) (by decide) maskProof66.down
    (checked_decode (c := 31547) (d := 29632) (by decide) countProof293.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof294 : PLift (checked 294 mask47 mask65 = 532492088106) :=
  ⟨by decide +kernel⟩

theorem part65_218 : piece 171 218 = 31739 :=
  piece_left (r := 294) (by decide) (by decide) (by decide) (by decide) maskProof47.down
    (checked_decode (c := 31739) (d := 29482) (by decide) countProof294.down).1

theorem part66_245 : piece 180 245 = 29482 :=
  piece_left (r := 294) (by decide) (by decide) (by decide) (by decide) maskProof65.down
    (checked_decode (c := 31739) (d := 29482) (by decide) countProof294.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof295 : PLift (checked 295 mask46 mask64 = 534840898594) :=
  ⟨by decide +kernel⟩

theorem part65_217 : piece 171 217 = 31879 :=
  piece_left (r := 295) (by decide) (by decide) (by decide) (by decide) maskProof46.down
    (checked_decode (c := 31879) (d := 29730) (by decide) countProof295.down).1

theorem part66_244 : piece 180 244 = 29730 :=
  piece_left (r := 295) (by decide) (by decide) (by decide) (by decide) maskProof64.down
    (checked_decode (c := 31879) (d := 29730) (by decide) countProof295.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof296 : PLift (checked 296 mask45 mask63 = 534689903309) :=
  ⟨by decide +kernel⟩

theorem part65_216 : piece 171 216 = 31870 :=
  piece_left (r := 296) (by decide) (by decide) (by decide) (by decide) maskProof45.down
    (checked_decode (c := 31870) (d := 29389) (by decide) countProof296.down).1

theorem part66_243 : piece 180 243 = 29389 :=
  piece_left (r := 296) (by decide) (by decide) (by decide) (by decide) maskProof63.down
    (checked_decode (c := 31870) (d := 29389) (by decide) countProof296.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof297 : PLift (checked 297 mask44 mask62 = 534270473279) :=
  ⟨by decide +kernel⟩

theorem part65_215 : piece 171 215 = 31845 :=
  piece_left (r := 297) (by decide) (by decide) (by decide) (by decide) maskProof44.down
    (checked_decode (c := 31845) (d := 29759) (by decide) countProof297.down).1

theorem part66_242 : piece 180 242 = 29759 :=
  piece_left (r := 297) (by decide) (by decide) (by decide) (by decide) maskProof62.down
    (checked_decode (c := 31845) (d := 29759) (by decide) countProof297.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof298 : PLift (checked 298 mask43 mask61 = 533783933975) :=
  ⟨by decide +kernel⟩

theorem part65_214 : piece 171 214 = 31816 :=
  piece_left (r := 298) (by decide) (by decide) (by decide) (by decide) maskProof43.down
    (checked_decode (c := 31816) (d := 29719) (by decide) countProof298.down).1

theorem part66_241 : piece 180 241 = 29719 :=
  piece_left (r := 298) (by decide) (by decide) (by decide) (by decide) maskProof61.down
    (checked_decode (c := 31816) (d := 29719) (by decide) countProof298.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof299 : PLift (checked 299 mask42 mask60 = 535713313761) :=
  ⟨by decide +kernel⟩

theorem part65_213 : piece 171 213 = 31931 :=
  piece_left (r := 299) (by decide) (by decide) (by decide) (by decide) maskProof42.down
    (checked_decode (c := 31931) (d := 29665) (by decide) countProof299.down).1

theorem part66_240 : piece 180 240 = 29665 :=
  piece_left (r := 299) (by decide) (by decide) (by decide) (by decide) maskProof60.down
    (checked_decode (c := 31931) (d := 29665) (by decide) countProof299.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof300 : PLift (checked 300 mask41 mask59 = 535629427494) :=
  ⟨by decide +kernel⟩

theorem part65_212 : piece 171 212 = 31926 :=
  piece_left (r := 300) (by decide) (by decide) (by decide) (by decide) maskProof41.down
    (checked_decode (c := 31926) (d := 29478) (by decide) countProof300.down).1

theorem part66_239 : piece 180 239 = 29478 :=
  piece_left (r := 300) (by decide) (by decide) (by decide) (by decide) maskProof59.down
    (checked_decode (c := 31926) (d := 29478) (by decide) countProof300.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof301 : PLift (checked 301 mask40 mask58 = 538565440444) :=
  ⟨by decide +kernel⟩

theorem part65_211 : piece 171 211 = 32101 :=
  piece_left (r := 301) (by decide) (by decide) (by decide) (by decide) maskProof40.down
    (checked_decode (c := 32101) (d := 29628) (by decide) countProof301.down).1

theorem part66_238 : piece 180 238 = 29628 :=
  piece_left (r := 301) (by decide) (by decide) (by decide) (by decide) maskProof58.down
    (checked_decode (c := 32101) (d := 29628) (by decide) countProof301.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof302 : PLift (checked 302 mask39 mask57 = 537189708742) :=
  ⟨by decide +kernel⟩

theorem part65_210 : piece 171 210 = 32019 :=
  piece_left (r := 302) (by decide) (by decide) (by decide) (by decide) maskProof39.down
    (checked_decode (c := 32019) (d := 29638) (by decide) countProof302.down).1

theorem part66_237 : piece 180 237 = 29638 :=
  piece_left (r := 302) (by decide) (by decide) (by decide) (by decide) maskProof57.down
    (checked_decode (c := 32019) (d := 29638) (by decide) countProof302.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof303 : PLift (checked 303 mask38 mask56 = 535964972150) :=
  ⟨by decide +kernel⟩

theorem part65_209 : piece 171 209 = 31946 :=
  piece_left (r := 303) (by decide) (by decide) (by decide) (by decide) maskProof38.down
    (checked_decode (c := 31946) (d := 29814) (by decide) countProof303.down).1

theorem part66_236 : piece 180 236 = 29814 :=
  piece_left (r := 303) (by decide) (by decide) (by decide) (by decide) maskProof56.down
    (checked_decode (c := 31946) (d := 29814) (by decide) countProof303.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof304 : PLift (checked 304 mask37 mask55 = 539605627624) :=
  ⟨by decide +kernel⟩

theorem part65_208 : piece 171 208 = 32163 :=
  piece_left (r := 304) (by decide) (by decide) (by decide) (by decide) maskProof37.down
    (checked_decode (c := 32163) (d := 29416) (by decide) countProof304.down).1

theorem part66_235 : piece 180 235 = 29416 :=
  piece_left (r := 304) (by decide) (by decide) (by decide) (by decide) maskProof55.down
    (checked_decode (c := 32163) (d := 29416) (by decide) countProof304.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof305 : PLift (checked 305 mask36 mask54 = 541736334283) :=
  ⟨by decide +kernel⟩

theorem part65_207 : piece 171 207 = 32290 :=
  piece_left (r := 305) (by decide) (by decide) (by decide) (by decide) maskProof36.down
    (checked_decode (c := 32290) (d := 29643) (by decide) countProof305.down).1

theorem part66_234 : piece 180 234 = 29643 :=
  piece_left (r := 305) (by decide) (by decide) (by decide) (by decide) maskProof54.down
    (checked_decode (c := 32290) (d := 29643) (by decide) countProof305.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof306 : PLift (checked 306 mask35 mask53 = 539605627865) :=
  ⟨by decide +kernel⟩

theorem part65_206 : piece 171 206 = 32163 :=
  piece_left (r := 306) (by decide) (by decide) (by decide) (by decide) maskProof35.down
    (checked_decode (c := 32163) (d := 29657) (by decide) countProof306.down).1

theorem part66_233 : piece 180 233 = 29657 :=
  piece_left (r := 306) (by decide) (by decide) (by decide) (by decide) maskProof53.down
    (checked_decode (c := 32163) (d := 29657) (by decide) countProof306.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof307 : PLift (checked 307 mask34 mask52 = 542625526786) :=
  ⟨by decide +kernel⟩

theorem part65_205 : piece 171 205 = 32343 :=
  piece_left (r := 307) (by decide) (by decide) (by decide) (by decide) maskProof34.down
    (checked_decode (c := 32343) (d := 29698) (by decide) countProof307.down).1

theorem part66_232 : piece 180 232 = 29698 :=
  piece_left (r := 307) (by decide) (by decide) (by decide) (by decide) maskProof52.down
    (checked_decode (c := 32343) (d := 29698) (by decide) countProof307.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof308 : PLift (checked 308 mask33 mask51 = 544991114348) :=
  ⟨by decide +kernel⟩

theorem part65_204 : piece 171 204 = 32484 :=
  piece_left (r := 308) (by decide) (by decide) (by decide) (by decide) maskProof33.down
    (checked_decode (c := 32484) (d := 29804) (by decide) countProof308.down).1

theorem part66_231 : piece 180 231 = 29804 :=
  piece_left (r := 308) (by decide) (by decide) (by decide) (by decide) maskProof51.down
    (checked_decode (c := 32484) (d := 29804) (by decide) countProof308.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof309 : PLift (checked 309 mask32 mask50 = 540025058309) :=
  ⟨by decide +kernel⟩

theorem part65_203 : piece 171 203 = 32188 :=
  piece_left (r := 309) (by decide) (by decide) (by decide) (by decide) maskProof32.down
    (checked_decode (c := 32188) (d := 29701) (by decide) countProof309.down).1

theorem part66_230 : piece 180 230 = 29701 :=
  piece_left (r := 309) (by decide) (by decide) (by decide) (by decide) maskProof50.down
    (checked_decode (c := 32188) (d := 29701) (by decide) countProof309.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof310 : PLift (checked 310 mask31 mask49 = 538917762359) :=
  ⟨by decide +kernel⟩

theorem part65_202 : piece 171 202 = 32122 :=
  piece_left (r := 310) (by decide) (by decide) (by decide) (by decide) maskProof31.down
    (checked_decode (c := 32122) (d := 30007) (by decide) countProof310.down).1

theorem part66_229 : piece 180 229 = 30007 :=
  piece_left (r := 310) (by decide) (by decide) (by decide) (by decide) maskProof49.down
    (checked_decode (c := 32122) (d := 30007) (by decide) countProof310.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof311 : PLift (checked 311 mask30 mask48 = 541887329378) :=
  ⟨by decide +kernel⟩

theorem part65_201 : piece 171 201 = 32299 :=
  piece_left (r := 311) (by decide) (by decide) (by decide) (by decide) maskProof30.down
    (checked_decode (c := 32299) (d := 29794) (by decide) countProof311.down).1

theorem part66_228 : piece 180 228 = 29794 :=
  piece_left (r := 311) (by decide) (by decide) (by decide) (by decide) maskProof48.down
    (checked_decode (c := 32299) (d := 29794) (by decide) countProof311.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof312 : PLift (checked 312 mask29 mask47 = 546803053828) :=
  ⟨by decide +kernel⟩

theorem part65_200 : piece 171 200 = 32592 :=
  piece_left (r := 312) (by decide) (by decide) (by decide) (by decide) maskProof29.down
    (checked_decode (c := 32592) (d := 29956) (by decide) countProof312.down).1

theorem part66_227 : piece 180 227 = 29956 :=
  piece_left (r := 312) (by decide) (by decide) (by decide) (by decide) maskProof47.down
    (checked_decode (c := 32592) (d := 29956) (by decide) countProof312.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof313 : PLift (checked 313 mask28 mask46 = 548900206074) :=
  ⟨by decide +kernel⟩

theorem part65_199 : piece 171 199 = 32717 :=
  piece_left (r := 313) (by decide) (by decide) (by decide) (by decide) maskProof28.down
    (checked_decode (c := 32717) (d := 30202) (by decide) countProof313.down).1

theorem part66_226 : piece 180 226 = 30202 :=
  piece_left (r := 313) (by decide) (by decide) (by decide) (by decide) maskProof46.down
    (checked_decode (c := 32717) (d := 30202) (by decide) countProof313.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof314 : PLift (checked 314 mask27 mask45 = 546400400580) :=
  ⟨by decide +kernel⟩

theorem part65_198 : piece 171 198 = 32568 :=
  piece_left (r := 314) (by decide) (by decide) (by decide) (by decide) maskProof27.down
    (checked_decode (c := 32568) (d := 29892) (by decide) countProof314.down).1

theorem part66_225 : piece 180 225 = 29892 :=
  piece_left (r := 314) (by decide) (by decide) (by decide) (by decide) maskProof45.down
    (checked_decode (c := 32568) (d := 29892) (by decide) countProof314.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof315 : PLift (checked 315 mask26 mask44 = 545225995322) :=
  ⟨by decide +kernel⟩

theorem part65_197 : piece 171 197 = 32498 :=
  piece_left (r := 315) (by decide) (by decide) (by decide) (by decide) maskProof26.down
    (checked_decode (c := 32498) (d := 29754) (by decide) countProof315.down).1

theorem part66_224 : piece 180 224 = 29754 :=
  piece_left (r := 315) (by decide) (by decide) (by decide) (by decide) maskProof44.down
    (checked_decode (c := 32498) (d := 29754) (by decide) countProof315.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof316 : PLift (checked 316 mask25 mask43 = 552171763120) :=
  ⟨by decide +kernel⟩

theorem part65_196 : piece 171 196 = 32912 :=
  piece_left (r := 316) (by decide) (by decide) (by decide) (by decide) maskProof25.down
    (checked_decode (c := 32912) (d := 30128) (by decide) countProof316.down).1

theorem part66_223 : piece 180 223 = 30128 :=
  piece_left (r := 316) (by decide) (by decide) (by decide) (by decide) maskProof43.down
    (checked_decode (c := 32912) (d := 30128) (by decide) countProof316.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof317 : PLift (checked 317 mask24 mask42 = 551232238984) :=
  ⟨by decide +kernel⟩

theorem part65_195 : piece 171 195 = 32856 :=
  piece_left (r := 317) (by decide) (by decide) (by decide) (by decide) maskProof24.down
    (checked_decode (c := 32856) (d := 30088) (by decide) countProof317.down).1

theorem part66_222 : piece 180 222 = 30088 :=
  piece_left (r := 317) (by decide) (by decide) (by decide) (by decide) maskProof42.down
    (checked_decode (c := 32856) (d := 30088) (by decide) countProof317.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof318 : PLift (checked 318 mask23 mask41 = 550745699732) :=
  ⟨by decide +kernel⟩

theorem part65_194 : piece 171 194 = 32827 :=
  piece_left (r := 318) (by decide) (by decide) (by decide) (by decide) maskProof23.down
    (checked_decode (c := 32827) (d := 30100) (by decide) countProof318.down).1

theorem part66_221 : piece 180 221 = 30100 :=
  piece_left (r := 318) (by decide) (by decide) (by decide) (by decide) maskProof41.down
    (checked_decode (c := 32827) (d := 30100) (by decide) countProof318.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof319 : PLift (checked 319 mask22 mask40 = 554319246462) :=
  ⟨by decide +kernel⟩

theorem part65_193 : piece 171 193 = 33040 :=
  piece_left (r := 319) (by decide) (by decide) (by decide) (by decide) maskProof22.down
    (checked_decode (c := 33040) (d := 29822) (by decide) countProof319.down).1

theorem part66_220 : piece 180 220 = 29822 :=
  piece_left (r := 319) (by decide) (by decide) (by decide) (by decide) maskProof40.down
    (checked_decode (c := 33040) (d := 29822) (by decide) countProof319.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof320 : PLift (checked 320 mask21 mask39 = 553950148227) :=
  ⟨by decide +kernel⟩

theorem part65_192 : piece 171 192 = 33018 :=
  piece_left (r := 320) (by decide) (by decide) (by decide) (by decide) maskProof21.down
    (checked_decode (c := 33018) (d := 30339) (by decide) countProof320.down).1

theorem part66_219 : piece 180 219 = 30339 :=
  piece_left (r := 320) (by decide) (by decide) (by decide) (by decide) maskProof39.down
    (checked_decode (c := 33018) (d := 30339) (by decide) countProof320.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof321 : PLift (checked 321 mask20 mask38 = 554252137942) :=
  ⟨by decide +kernel⟩

theorem part65_191 : piece 171 191 = 33036 :=
  piece_left (r := 321) (by decide) (by decide) (by decide) (by decide) maskProof20.down
    (checked_decode (c := 33036) (d := 30166) (by decide) countProof321.down).1

theorem part66_218 : piece 180 218 = 30166 :=
  piece_left (r := 321) (by decide) (by decide) (by decide) (by decide) maskProof38.down
    (checked_decode (c := 33036) (d := 30166) (by decide) countProof321.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof322 : PLift (checked 322 mask19 mask37 = 559620847283) :=
  ⟨by decide +kernel⟩

theorem part65_190 : piece 171 190 = 33356 :=
  piece_left (r := 322) (by decide) (by decide) (by decide) (by decide) maskProof19.down
    (checked_decode (c := 33356) (d := 30387) (by decide) countProof322.down).1

theorem part66_217 : piece 180 217 = 30387 :=
  piece_left (r := 322) (by decide) (by decide) (by decide) (by decide) maskProof37.down
    (checked_decode (c := 33356) (d := 30387) (by decide) countProof322.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof323 : PLift (checked 323 mask18 mask36 = 559989946053) :=
  ⟨by decide +kernel⟩

theorem part65_189 : piece 171 189 = 33378 :=
  piece_left (r := 323) (by decide) (by decide) (by decide) (by decide) maskProof18.down
    (checked_decode (c := 33378) (d := 30405) (by decide) countProof323.down).1

theorem part66_216 : piece 180 216 = 30405 :=
  piece_left (r := 323) (by decide) (by decide) (by decide) (by decide) maskProof36.down
    (checked_decode (c := 33378) (d := 30405) (by decide) countProof323.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof324 : PLift (checked 324 mask17 mask35 = 560241604361) :=
  ⟨by decide +kernel⟩

theorem part65_188 : piece 171 188 = 33393 :=
  piece_left (r := 324) (by decide) (by decide) (by decide) (by decide) maskProof17.down
    (checked_decode (c := 33393) (d := 30473) (by decide) countProof324.down).1

theorem part66_215 : piece 180 215 = 30473 :=
  piece_left (r := 324) (by decide) (by decide) (by decide) (by decide) maskProof35.down
    (checked_decode (c := 33393) (d := 30473) (by decide) countProof324.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof325 : PLift (checked 325 mask16 mask34 = 559302080146) :=
  ⟨by decide +kernel⟩

theorem part65_187 : piece 171 187 = 33337 :=
  piece_left (r := 325) (by decide) (by decide) (by decide) (by decide) maskProof16.down
    (checked_decode (c := 33337) (d := 30354) (by decide) countProof325.down).1

theorem part66_214 : piece 180 214 = 30354 :=
  piece_left (r := 325) (by decide) (by decide) (by decide) (by decide) maskProof34.down
    (checked_decode (c := 33337) (d := 30354) (by decide) countProof325.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof326 : PLift (checked 326 mask15 mask33 = 562439419621) :=
  ⟨by decide +kernel⟩

theorem part65_186 : piece 171 186 = 33524 :=
  piece_left (r := 326) (by decide) (by decide) (by decide) (by decide) maskProof15.down
    (checked_decode (c := 33524) (d := 30437) (by decide) countProof326.down).1

theorem part66_213 : piece 180 213 = 30437 :=
  piece_left (r := 326) (by decide) (by decide) (by decide) (by decide) maskProof33.down
    (checked_decode (c := 33524) (d := 30437) (by decide) countProof326.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof327 : PLift (checked 327 mask14 mask32 = 564251359041) :=
  ⟨by decide +kernel⟩

theorem part65_185 : piece 171 185 = 33632 :=
  piece_left (r := 327) (by decide) (by decide) (by decide) (by decide) maskProof14.down
    (checked_decode (c := 33632) (d := 30529) (by decide) countProof327.down).1

theorem part66_212 : piece 180 212 = 30529 :=
  piece_left (r := 327) (by decide) (by decide) (by decide) (by decide) maskProof32.down
    (checked_decode (c := 33632) (d := 30529) (by decide) countProof327.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof328 : PLift (checked 328 mask13 mask31 = 570962245587) :=
  ⟨by decide +kernel⟩

theorem part65_184 : piece 171 184 = 34032 :=
  piece_left (r := 328) (by decide) (by decide) (by decide) (by decide) maskProof13.down
    (checked_decode (c := 34032) (d := 30675) (by decide) countProof328.down).1

theorem part66_211 : piece 180 211 = 30675 :=
  piece_left (r := 328) (by decide) (by decide) (by decide) (by decide) maskProof31.down
    (checked_decode (c := 34032) (d := 30675) (by decide) countProof328.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof329 : PLift (checked 329 mask12 mask30 = 576767161793) :=
  ⟨by decide +kernel⟩

theorem part65_183 : piece 171 183 = 34378 :=
  piece_left (r := 329) (by decide) (by decide) (by decide) (by decide) maskProof12.down
    (checked_decode (c := 34378) (d := 30145) (by decide) countProof329.down).1

theorem part66_210 : piece 180 210 = 30145 :=
  piece_left (r := 329) (by decide) (by decide) (by decide) (by decide) maskProof30.down
    (checked_decode (c := 34378) (d := 30145) (by decide) countProof329.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof330 : PLift (checked 330 mask11 mask29 = 573059397385) :=
  ⟨by decide +kernel⟩

theorem part65_182 : piece 171 182 = 34157 :=
  piece_left (r := 330) (by decide) (by decide) (by decide) (by decide) maskProof11.down
    (checked_decode (c := 34157) (d := 30473) (by decide) countProof330.down).1

theorem part66_209 : piece 180 209 = 30473 :=
  piece_left (r := 330) (by decide) (by decide) (by decide) (by decide) maskProof29.down
    (checked_decode (c := 34157) (d := 30473) (by decide) countProof330.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof331 : PLift (checked 331 mask10 mask28 = 574217025467) :=
  ⟨by decide +kernel⟩

theorem part65_181 : piece 171 181 = 34226 :=
  piece_left (r := 331) (by decide) (by decide) (by decide) (by decide) maskProof10.down
    (checked_decode (c := 34226) (d := 30651) (by decide) countProof331.down).1

theorem part66_208 : piece 180 208 = 30651 :=
  piece_left (r := 331) (by decide) (by decide) (by decide) (by decide) maskProof28.down
    (checked_decode (c := 34226) (d := 30651) (by decide) countProof331.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof332 : PLift (checked 332 mask9 mask27 = 582437861314) :=
  ⟨by decide +kernel⟩

theorem part65_180 : piece 171 180 = 34716 :=
  piece_left (r := 332) (by decide) (by decide) (by decide) (by decide) maskProof9.down
    (checked_decode (c := 34716) (d := 30658) (by decide) countProof332.down).1

theorem part66_207 : piece 180 207 = 30658 :=
  piece_left (r := 332) (by decide) (by decide) (by decide) (by decide) maskProof27.down
    (checked_decode (c := 34716) (d := 30658) (by decide) countProof332.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof333 : PLift (checked 333 mask8 mask26 = 584769894433) :=
  ⟨by decide +kernel⟩

theorem part65_179 : piece 171 179 = 34855 :=
  piece_left (r := 333) (by decide) (by decide) (by decide) (by decide) maskProof8.down
    (checked_decode (c := 34855) (d := 30753) (by decide) countProof333.down).1

theorem part66_206 : piece 180 206 = 30753 :=
  piece_left (r := 333) (by decide) (by decide) (by decide) (by decide) maskProof26.down
    (checked_decode (c := 34855) (d := 30753) (by decide) countProof333.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof334 : PLift (checked 334 mask7 mask25 = 586447615878) :=
  ⟨by decide +kernel⟩

theorem part65_178 : piece 171 178 = 34955 :=
  piece_left (r := 334) (by decide) (by decide) (by decide) (by decide) maskProof7.down
    (checked_decode (c := 34955) (d := 30598) (by decide) countProof334.down).1

theorem part66_205 : piece 180 205 = 30598 :=
  piece_left (r := 334) (by decide) (by decide) (by decide) (by decide) maskProof25.down
    (checked_decode (c := 34955) (d := 30598) (by decide) countProof334.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof335 : PLift (checked 335 mask6 mask24 = 592571300238) :=
  ⟨by decide +kernel⟩

theorem part65_177 : piece 171 177 = 35320 :=
  piece_left (r := 335) (by decide) (by decide) (by decide) (by decide) maskProof6.down
    (checked_decode (c := 35320) (d := 31118) (by decide) countProof335.down).1

theorem part66_204 : piece 180 204 = 31118 :=
  piece_left (r := 335) (by decide) (by decide) (by decide) (by decide) maskProof24.down
    (checked_decode (c := 35320) (d := 31118) (by decide) countProof335.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof336 : PLift (checked 336 mask5 mask23 = 602402748512) :=
  ⟨by decide +kernel⟩

theorem part65_176 : piece 171 176 = 35906 :=
  piece_left (r := 336) (by decide) (by decide) (by decide) (by decide) maskProof5.down
    (checked_decode (c := 35906) (d := 30816) (by decide) countProof336.down).1

theorem part66_203 : piece 180 203 = 30816 :=
  piece_left (r := 336) (by decide) (by decide) (by decide) (by decide) maskProof23.down
    (checked_decode (c := 35906) (d := 30816) (by decide) countProof336.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof337 : PLift (checked 337 mask4 mask22 = 605925964240) :=
  ⟨by decide +kernel⟩

theorem part65_175 : piece 171 175 = 36116 :=
  piece_left (r := 337) (by decide) (by decide) (by decide) (by decide) maskProof4.down
    (checked_decode (c := 36116) (d := 31184) (by decide) countProof337.down).1

theorem part66_202 : piece 180 202 = 31184 :=
  piece_left (r := 337) (by decide) (by decide) (by decide) (by decide) maskProof22.down
    (checked_decode (c := 36116) (d := 31184) (by decide) countProof337.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof338 : PLift (checked 338 mask3 mask21 = 616378169919) :=
  ⟨by decide +kernel⟩

theorem part65_174 : piece 171 174 = 36739 :=
  piece_left (r := 338) (by decide) (by decide) (by decide) (by decide) maskProof3.down
    (checked_decode (c := 36739) (d := 31295) (by decide) countProof338.down).1

theorem part66_201 : piece 180 201 = 31295 :=
  piece_left (r := 338) (by decide) (by decide) (by decide) (by decide) maskProof21.down
    (checked_decode (c := 36739) (d := 31295) (by decide) countProof338.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof339 : PLift (checked 339 mask2 mask20 = 626880707058) :=
  ⟨by decide +kernel⟩

theorem part65_173 : piece 171 173 = 37365 :=
  piece_left (r := 339) (by decide) (by decide) (by decide) (by decide) maskProof2.down
    (checked_decode (c := 37365) (d := 31218) (by decide) countProof339.down).1

theorem part66_200 : piece 180 200 = 31218 :=
  piece_left (r := 339) (by decide) (by decide) (by decide) (by decide) maskProof20.down
    (checked_decode (c := 37365) (d := 31218) (by decide) countProof339.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof340 : PLift (checked 340 mask1 mask19 = 653321599647) :=
  ⟨by decide +kernel⟩

theorem part65_172 : piece 171 172 = 38941 :=
  piece_left (r := 340) (by decide) (by decide) (by decide) (by decide) maskProof1.down
    (checked_decode (c := 38941) (d := 31391) (by decide) countProof340.down).1

theorem part66_199 : piece 180 199 = 31391 :=
  piece_left (r := 340) (by decide) (by decide) (by decide) (by decide) maskProof19.down
    (checked_decode (c := 38941) (d := 31391) (by decide) countProof340.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof341 : PLift (checked 341 mask0 mask18 = 723366476227) :=
  ⟨by decide +kernel⟩

theorem part65_171 : piece 171 171 = 43116 :=
  piece_left (r := 341) (by decide) (by decide) (by decide) (by decide) maskProof0.down
    (checked_decode (c := 43116) (d := 31171) (by decide) countProof341.down).1

theorem part66_198 : piece 180 198 = 31171 :=
  piece_left (r := 341) (by decide) (by decide) (by decide) (by decide) maskProof18.down
    (checked_decode (c := 43116) (d := 31171) (by decide) countProof341.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof342 : PLift (checked 342 0 mask17 = 31511) :=
  ⟨by decide +kernel⟩

theorem part66_197 : piece 180 197 = 31511 :=
  piece_left (r := 342) (by decide) (by decide) (by decide) (by decide) maskProof17.down
    (checked_decode (c := 0) (d := 31511) (by decide) countProof342.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof343 : PLift (checked 343 0 mask16 = 31525) :=
  ⟨by decide +kernel⟩

theorem part66_196 : piece 180 196 = 31525 :=
  piece_left (r := 343) (by decide) (by decide) (by decide) (by decide) maskProof16.down
    (checked_decode (c := 0) (d := 31525) (by decide) countProof343.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof344 : PLift (checked 344 0 mask15 = 31703) :=
  ⟨by decide +kernel⟩

theorem part66_195 : piece 180 195 = 31703 :=
  piece_left (r := 344) (by decide) (by decide) (by decide) (by decide) maskProof15.down
    (checked_decode (c := 0) (d := 31703) (by decide) countProof344.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof345 : PLift (checked 345 0 mask14 = 31732) :=
  ⟨by decide +kernel⟩

theorem part66_194 : piece 180 194 = 31732 :=
  piece_left (r := 345) (by decide) (by decide) (by decide) (by decide) maskProof14.down
    (checked_decode (c := 0) (d := 31732) (by decide) countProof345.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof346 : PLift (checked 346 0 mask13 = 32015) :=
  ⟨by decide +kernel⟩

theorem part66_193 : piece 180 193 = 32015 :=
  piece_left (r := 346) (by decide) (by decide) (by decide) (by decide) maskProof13.down
    (checked_decode (c := 0) (d := 32015) (by decide) countProof346.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof347 : PLift (checked 347 0 mask12 = 31962) :=
  ⟨by decide +kernel⟩

theorem part66_192 : piece 180 192 = 31962 :=
  piece_left (r := 347) (by decide) (by decide) (by decide) (by decide) maskProof12.down
    (checked_decode (c := 0) (d := 31962) (by decide) countProof347.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof348 : PLift (checked 348 0 mask11 = 32447) :=
  ⟨by decide +kernel⟩

theorem part66_191 : piece 180 191 = 32447 :=
  piece_left (r := 348) (by decide) (by decide) (by decide) (by decide) maskProof11.down
    (checked_decode (c := 0) (d := 32447) (by decide) countProof348.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof349 : PLift (checked 349 0 mask10 = 32208) :=
  ⟨by decide +kernel⟩

theorem part66_190 : piece 180 190 = 32208 :=
  piece_left (r := 349) (by decide) (by decide) (by decide) (by decide) maskProof10.down
    (checked_decode (c := 0) (d := 32208) (by decide) countProof349.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof350 : PLift (checked 350 0 mask9 = 32342) :=
  ⟨by decide +kernel⟩

theorem part66_189 : piece 180 189 = 32342 :=
  piece_left (r := 350) (by decide) (by decide) (by decide) (by decide) maskProof9.down
    (checked_decode (c := 0) (d := 32342) (by decide) countProof350.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof351 : PLift (checked 351 0 mask8 = 32942) :=
  ⟨by decide +kernel⟩

theorem part66_188 : piece 180 188 = 32942 :=
  piece_left (r := 351) (by decide) (by decide) (by decide) (by decide) maskProof8.down
    (checked_decode (c := 0) (d := 32942) (by decide) countProof351.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof352 : PLift (checked 352 0 mask7 = 32918) :=
  ⟨by decide +kernel⟩

theorem part66_187 : piece 180 187 = 32918 :=
  piece_left (r := 352) (by decide) (by decide) (by decide) (by decide) maskProof7.down
    (checked_decode (c := 0) (d := 32918) (by decide) countProof352.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof353 : PLift (checked 353 0 mask6 = 33447) :=
  ⟨by decide +kernel⟩

theorem part66_186 : piece 180 186 = 33447 :=
  piece_left (r := 353) (by decide) (by decide) (by decide) (by decide) maskProof6.down
    (checked_decode (c := 0) (d := 33447) (by decide) countProof353.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof354 : PLift (checked 354 0 mask5 = 33918) :=
  ⟨by decide +kernel⟩

theorem part66_185 : piece 180 185 = 33918 :=
  piece_left (r := 354) (by decide) (by decide) (by decide) (by decide) maskProof5.down
    (checked_decode (c := 0) (d := 33918) (by decide) countProof354.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof355 : PLift (checked 355 0 mask4 = 34000) :=
  ⟨by decide +kernel⟩

theorem part66_184 : piece 180 184 = 34000 :=
  piece_left (r := 355) (by decide) (by decide) (by decide) (by decide) maskProof4.down
    (checked_decode (c := 0) (d := 34000) (by decide) countProof355.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof356 : PLift (checked 356 0 mask3 = 34542) :=
  ⟨by decide +kernel⟩

theorem part66_183 : piece 180 183 = 34542 :=
  piece_left (r := 356) (by decide) (by decide) (by decide) (by decide) maskProof3.down
    (checked_decode (c := 0) (d := 34542) (by decide) countProof356.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof357 : PLift (checked 357 0 mask2 = 35309) :=
  ⟨by decide +kernel⟩

theorem part66_182 : piece 180 182 = 35309 :=
  piece_left (r := 357) (by decide) (by decide) (by decide) (by decide) maskProof2.down
    (checked_decode (c := 0) (d := 35309) (by decide) countProof357.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof358 : PLift (checked 358 0 mask1 = 36628) :=
  ⟨by decide +kernel⟩

theorem part66_181 : piece 180 181 = 36628 :=
  piece_left (r := 358) (by decide) (by decide) (by decide) (by decide) maskProof1.down
    (checked_decode (c := 0) (d := 36628) (by decide) countProof358.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof359 : PLift (checked 359 0 mask0 = 40674) :=
  ⟨by decide +kernel⟩

theorem part66_180 : piece 180 180 = 40674 :=
  piece_left (r := 359) (by decide) (by decide) (by decide) (by decide) maskProof0.down
    (checked_decode (c := 0) (d := 40674) (by decide) countProof359.down).2

set_option maxRecDepth 10000 in
theorem join65_0_10 : sumPieces 171 171 10 = 368029 :=
  (sumPieces_step part65_171
    (sumPieces_step part65_172
    (sumPieces_step part65_173
    (sumPieces_step part65_174
    (sumPieces_step part65_175
    (sumPieces_step part65_176
    (sumPieces_step part65_177
    (sumPieces_step part65_178
    (sumPieces_step part65_179
    (sumPieces_step part65_180
    (rfl : sumPieces 171 181 0 = 0)))))))))))

set_option maxRecDepth 10000 in
theorem join65_10_11 : sumPieces 171 181 11 = 370449 :=
  (sumPieces_step part65_181
    (sumPieces_step part65_182
    (sumPieces_step part65_183
    (sumPieces_step part65_184
    (sumPieces_step part65_185
    (sumPieces_step part65_186
    (sumPieces_step part65_187
    (sumPieces_step part65_188
    (sumPieces_step part65_189
    (sumPieces_step part65_190
    (sumPieces_step part65_191
    (rfl : sumPieces 171 192 0 = 0))))))))))))

set_option maxRecDepth 10000 in
theorem join65_0_21 : sumPieces 171 171 21 = 738478 :=
  @sumPieces_join 171 171 10 11 368029 370449 join65_0_10 join65_10_11

set_option maxRecDepth 10000 in
theorem join65_21_10 : sumPieces 171 192 10 = 327327 :=
  (sumPieces_step part65_192
    (sumPieces_step part65_193
    (sumPieces_step part65_194
    (sumPieces_step part65_195
    (sumPieces_step part65_196
    (sumPieces_step part65_197
    (sumPieces_step part65_198
    (sumPieces_step part65_199
    (sumPieces_step part65_200
    (sumPieces_step part65_201
    (rfl : sumPieces 171 202 0 = 0)))))))))))

set_option maxRecDepth 10000 in
theorem join65_31_11 : sumPieces 171 202 11 = 353745 :=
  (sumPieces_step part65_202
    (sumPieces_step part65_203
    (sumPieces_step part65_204
    (sumPieces_step part65_205
    (sumPieces_step part65_206
    (sumPieces_step part65_207
    (sumPieces_step part65_208
    (sumPieces_step part65_209
    (sumPieces_step part65_210
    (sumPieces_step part65_211
    (sumPieces_step part65_212
    (rfl : sumPieces 171 213 0 = 0))))))))))))

set_option maxRecDepth 10000 in
theorem join65_21_21 : sumPieces 171 192 21 = 681072 :=
  @sumPieces_join 171 192 10 11 327327 353745 join65_21_10 join65_31_11

set_option maxRecDepth 10000 in
theorem join65_0_42 : sumPieces 171 171 42 = 1419550 :=
  @sumPieces_join 171 171 21 21 738478 681072 join65_0_21 join65_21_21

set_option maxRecDepth 10000 in
theorem join65_42_10 : sumPieces 171 213 10 = 317986 :=
  (sumPieces_step part65_213
    (sumPieces_step part65_214
    (sumPieces_step part65_215
    (sumPieces_step part65_216
    (sumPieces_step part65_217
    (sumPieces_step part65_218
    (sumPieces_step part65_219
    (sumPieces_step part65_220
    (sumPieces_step part65_221
    (sumPieces_step part65_222
    (rfl : sumPieces 171 223 0 = 0)))))))))))

set_option maxRecDepth 10000 in
theorem join65_52_11 : sumPieces 171 223 11 = 346128 :=
  (sumPieces_step part65_223
    (sumPieces_step part65_224
    (sumPieces_step part65_225
    (sumPieces_step part65_226
    (sumPieces_step part65_227
    (sumPieces_step part65_228
    (sumPieces_step part65_229
    (sumPieces_step part65_230
    (sumPieces_step part65_231
    (sumPieces_step part65_232
    (sumPieces_step part65_233
    (rfl : sumPieces 171 234 0 = 0))))))))))))

set_option maxRecDepth 10000 in
theorem join65_42_21 : sumPieces 171 213 21 = 664114 :=
  @sumPieces_join 171 213 10 11 317986 346128 join65_42_10 join65_52_11

set_option maxRecDepth 10000 in
theorem join65_63_11 : sumPieces 171 234 11 = 344073 :=
  (sumPieces_step part65_234
    (sumPieces_step part65_235
    (sumPieces_step part65_236
    (sumPieces_step part65_237
    (sumPieces_step part65_238
    (sumPieces_step part65_239
    (sumPieces_step part65_240
    (sumPieces_step part65_241
    (sumPieces_step part65_242
    (sumPieces_step part65_243
    (sumPieces_step part65_244
    (rfl : sumPieces 171 245 0 = 0))))))))))))

set_option maxRecDepth 10000 in
theorem join65_74_11 : sumPieces 171 245 11 = 341142 :=
  (sumPieces_step part65_245
    (sumPieces_step part65_246
    (sumPieces_step part65_247
    (sumPieces_step part65_248
    (sumPieces_step part65_249
    (sumPieces_step part65_250
    (sumPieces_step part65_251
    (sumPieces_step part65_252
    (sumPieces_step part65_253
    (sumPieces_step part65_254
    (sumPieces_step part65_255
    (rfl : sumPieces 171 256 0 = 0))))))))))))

set_option maxRecDepth 10000 in
theorem join65_63_22 : sumPieces 171 234 22 = 685215 :=
  @sumPieces_join 171 234 11 11 344073 341142 join65_63_11 join65_74_11

set_option maxRecDepth 10000 in
theorem join65_42_43 : sumPieces 171 213 43 = 1349329 :=
  @sumPieces_join 171 213 21 22 664114 685215 join65_42_21 join65_63_22

set_option maxRecDepth 10000 in
theorem join65_0_85 : sumPieces 171 171 85 = 2768879 :=
  @sumPieces_join 171 171 42 43 1419550 1349329 join65_0_42 join65_42_43

set_option maxRecDepth 10000 in
theorem join65_85_10 : sumPieces 171 256 10 = 309019 :=
  (sumPieces_step part65_256
    (sumPieces_step part65_257
    (sumPieces_step part65_258
    (sumPieces_step part65_259
    (sumPieces_step part65_260
    (sumPieces_step part65_261
    (sumPieces_step part65_262
    (sumPieces_step part65_263
    (sumPieces_step part65_264
    (sumPieces_step part65_265
    (rfl : sumPieces 171 266 0 = 0)))))))))))

set_option maxRecDepth 10000 in
theorem join65_95_11 : sumPieces 171 266 11 = 339058 :=
  (sumPieces_step part65_266
    (sumPieces_step part65_267
    (sumPieces_step part65_268
    (sumPieces_step part65_269
    (sumPieces_step part65_270
    (sumPieces_step part65_271
    (sumPieces_step part65_272
    (sumPieces_step part65_273
    (sumPieces_step part65_274
    (sumPieces_step part65_275
    (sumPieces_step part65_276
    (rfl : sumPieces 171 277 0 = 0))))))))))))

set_option maxRecDepth 10000 in
theorem join65_85_21 : sumPieces 171 256 21 = 648077 :=
  @sumPieces_join 171 256 10 11 309019 339058 join65_85_10 join65_95_11

set_option maxRecDepth 10000 in
theorem join65_106_11 : sumPieces 171 277 11 = 337657 :=
  (sumPieces_step part65_277
    (sumPieces_step part65_278
    (sumPieces_step part65_279
    (sumPieces_step part65_280
    (sumPieces_step part65_281
    (sumPieces_step part65_282
    (sumPieces_step part65_283
    (sumPieces_step part65_284
    (sumPieces_step part65_285
    (sumPieces_step part65_286
    (sumPieces_step part65_287
    (rfl : sumPieces 171 288 0 = 0))))))))))))

set_option maxRecDepth 10000 in
theorem join65_117_11 : sumPieces 171 288 11 = 337537 :=
  (sumPieces_step part65_288
    (sumPieces_step part65_289
    (sumPieces_step part65_290
    (sumPieces_step part65_291
    (sumPieces_step part65_292
    (sumPieces_step part65_293
    (sumPieces_step part65_294
    (sumPieces_step part65_295
    (sumPieces_step part65_296
    (sumPieces_step part65_297
    (sumPieces_step part65_298
    (rfl : sumPieces 171 299 0 = 0))))))))))))

set_option maxRecDepth 10000 in
theorem join65_106_22 : sumPieces 171 277 22 = 675194 :=
  @sumPieces_join 171 277 11 11 337657 337537 join65_106_11 join65_117_11

set_option maxRecDepth 10000 in
theorem join65_85_43 : sumPieces 171 256 43 = 1323271 :=
  @sumPieces_join 171 256 21 22 648077 675194 join65_85_21 join65_106_22

set_option maxRecDepth 10000 in
theorem join65_128_10 : sumPieces 171 299 10 = 306126 :=
  (sumPieces_step part65_299
    (sumPieces_step part65_300
    (sumPieces_step part65_301
    (sumPieces_step part65_302
    (sumPieces_step part65_303
    (sumPieces_step part65_304
    (sumPieces_step part65_305
    (sumPieces_step part65_306
    (sumPieces_step part65_307
    (sumPieces_step part65_308
    (rfl : sumPieces 171 309 0 = 0)))))))))))

set_option maxRecDepth 10000 in
theorem join65_138_11 : sumPieces 171 309 11 = 336712 :=
  (sumPieces_step part65_309
    (sumPieces_step part65_310
    (sumPieces_step part65_311
    (sumPieces_step part65_312
    (sumPieces_step part65_313
    (sumPieces_step part65_314
    (sumPieces_step part65_315
    (sumPieces_step part65_316
    (sumPieces_step part65_317
    (sumPieces_step part65_318
    (sumPieces_step part65_319
    (rfl : sumPieces 171 320 0 = 0))))))))))))

set_option maxRecDepth 10000 in
theorem join65_128_21 : sumPieces 171 299 21 = 642838 :=
  @sumPieces_join 171 299 10 11 306126 336712 join65_128_10 join65_138_11

set_option maxRecDepth 10000 in
theorem join65_149_11 : sumPieces 171 320 11 = 336992 :=
  (sumPieces_step part65_320
    (sumPieces_step part65_321
    (sumPieces_step part65_322
    (sumPieces_step part65_323
    (sumPieces_step part65_324
    (sumPieces_step part65_325
    (sumPieces_step part65_326
    (sumPieces_step part65_327
    (sumPieces_step part65_328
    (sumPieces_step part65_329
    (sumPieces_step part65_330
    (rfl : sumPieces 171 331 0 = 0))))))))))))

set_option maxRecDepth 10000 in
theorem join65_160_11 : sumPieces 171 331 11 = 335271 :=
  (sumPieces_step part65_331
    (sumPieces_step part65_332
    (sumPieces_step part65_333
    (sumPieces_step part65_334
    (sumPieces_step part65_335
    (sumPieces_step part65_336
    (sumPieces_step part65_337
    (sumPieces_step part65_338
    (sumPieces_step part65_339
    (sumPieces_step part65_340
    (sumPieces_step part65_341
    (rfl : sumPieces 171 342 0 = 0))))))))))))

set_option maxRecDepth 10000 in
theorem join65_149_22 : sumPieces 171 320 22 = 672263 :=
  @sumPieces_join 171 320 11 11 336992 335271 join65_149_11 join65_160_11

set_option maxRecDepth 10000 in
theorem join65_128_43 : sumPieces 171 299 43 = 1315101 :=
  @sumPieces_join 171 299 21 22 642838 672263 join65_128_21 join65_149_22

set_option maxRecDepth 10000 in
theorem join65_85_86 : sumPieces 171 256 86 = 2638372 :=
  @sumPieces_join 171 256 43 43 1323271 1315101 join65_85_43 join65_128_43

set_option maxRecDepth 10000 in
theorem total65 : sumPieces 171 171 171 = 5407251 :=
  @sumPieces_join 171 171 85 86 2768879 2638372 join65_0_85 join65_85_86

theorem count65 : OMA.S_oeis_a228943.a 65 = 5407251 := by
  rw [OMA.S_oeis_a228943.a, OMA.S_oeis_a228943.Records.H65]
  change ((Finset.range (4*(width*171)+1)).filter
    (fun p => p.Prime ∧ 2*p ≤ 4*(width*171) ∧ (4*(width*171)-p).Prime)).card = _
  rw [pairs_card _ (by decide), pairs_pieces, total65]

set_option maxRecDepth 10000 in
theorem join66_0_11 : sumPieces 180 180 11 = 378928 :=
  (sumPieces_step part66_180
    (sumPieces_step part66_181
    (sumPieces_step part66_182
    (sumPieces_step part66_183
    (sumPieces_step part66_184
    (sumPieces_step part66_185
    (sumPieces_step part66_186
    (sumPieces_step part66_187
    (sumPieces_step part66_188
    (sumPieces_step part66_189
    (sumPieces_step part66_190
    (rfl : sumPieces 180 191 0 = 0))))))))))))

set_option maxRecDepth 10000 in
theorem join66_11_11 : sumPieces 180 191 11 = 347970 :=
  (sumPieces_step part66_191
    (sumPieces_step part66_192
    (sumPieces_step part66_193
    (sumPieces_step part66_194
    (sumPieces_step part66_195
    (sumPieces_step part66_196
    (sumPieces_step part66_197
    (sumPieces_step part66_198
    (sumPieces_step part66_199
    (sumPieces_step part66_200
    (sumPieces_step part66_201
    (rfl : sumPieces 180 202 0 = 0))))))))))))

set_option maxRecDepth 10000 in
theorem join66_0_22 : sumPieces 180 180 22 = 726898 :=
  @sumPieces_join 180 180 11 11 378928 347970 join66_0_11 join66_11_11

set_option maxRecDepth 10000 in
theorem join66_22_11 : sumPieces 180 202 11 = 337600 :=
  (sumPieces_step part66_202
    (sumPieces_step part66_203
    (sumPieces_step part66_204
    (sumPieces_step part66_205
    (sumPieces_step part66_206
    (sumPieces_step part66_207
    (sumPieces_step part66_208
    (sumPieces_step part66_209
    (sumPieces_step part66_210
    (sumPieces_step part66_211
    (sumPieces_step part66_212
    (rfl : sumPieces 180 213 0 = 0))))))))))))

set_option maxRecDepth 10000 in
theorem join66_33_12 : sumPieces 180 213 12 = 362453 :=
  (sumPieces_step part66_213
    (sumPieces_step part66_214
    (sumPieces_step part66_215
    (sumPieces_step part66_216
    (sumPieces_step part66_217
    (sumPieces_step part66_218
    (sumPieces_step part66_219
    (sumPieces_step part66_220
    (sumPieces_step part66_221
    (sumPieces_step part66_222
    (sumPieces_step part66_223
    (sumPieces_step part66_224
    (rfl : sumPieces 180 225 0 = 0)))))))))))))

set_option maxRecDepth 10000 in
theorem join66_22_23 : sumPieces 180 202 23 = 700053 :=
  @sumPieces_join 180 202 11 12 337600 362453 join66_22_11 join66_33_12

set_option maxRecDepth 10000 in
theorem join66_0_45 : sumPieces 180 180 45 = 1426951 :=
  @sumPieces_join 180 180 22 23 726898 700053 join66_0_22 join66_22_23

set_option maxRecDepth 10000 in
theorem join66_45_11 : sumPieces 180 225 11 = 327770 :=
  (sumPieces_step part66_225
    (sumPieces_step part66_226
    (sumPieces_step part66_227
    (sumPieces_step part66_228
    (sumPieces_step part66_229
    (sumPieces_step part66_230
    (sumPieces_step part66_231
    (sumPieces_step part66_232
    (sumPieces_step part66_233
    (sumPieces_step part66_234
    (sumPieces_step part66_235
    (rfl : sumPieces 180 236 0 = 0))))))))))))

set_option maxRecDepth 10000 in
theorem join66_56_11 : sumPieces 180 236 11 = 325934 :=
  (sumPieces_step part66_236
    (sumPieces_step part66_237
    (sumPieces_step part66_238
    (sumPieces_step part66_239
    (sumPieces_step part66_240
    (sumPieces_step part66_241
    (sumPieces_step part66_242
    (sumPieces_step part66_243
    (sumPieces_step part66_244
    (sumPieces_step part66_245
    (sumPieces_step part66_246
    (rfl : sumPieces 180 247 0 = 0))))))))))))

set_option maxRecDepth 10000 in
theorem join66_45_22 : sumPieces 180 225 22 = 653704 :=
  @sumPieces_join 180 225 11 11 327770 325934 join66_45_11 join66_56_11

set_option maxRecDepth 10000 in
theorem join66_67_11 : sumPieces 180 247 11 = 322910 :=
  (sumPieces_step part66_247
    (sumPieces_step part66_248
    (sumPieces_step part66_249
    (sumPieces_step part66_250
    (sumPieces_step part66_251
    (sumPieces_step part66_252
    (sumPieces_step part66_253
    (sumPieces_step part66_254
    (sumPieces_step part66_255
    (sumPieces_step part66_256
    (sumPieces_step part66_257
    (rfl : sumPieces 180 258 0 = 0))))))))))))

set_option maxRecDepth 10000 in
theorem join66_78_12 : sumPieces 180 258 12 = 350708 :=
  (sumPieces_step part66_258
    (sumPieces_step part66_259
    (sumPieces_step part66_260
    (sumPieces_step part66_261
    (sumPieces_step part66_262
    (sumPieces_step part66_263
    (sumPieces_step part66_264
    (sumPieces_step part66_265
    (sumPieces_step part66_266
    (sumPieces_step part66_267
    (sumPieces_step part66_268
    (sumPieces_step part66_269
    (rfl : sumPieces 180 270 0 = 0)))))))))))))

set_option maxRecDepth 10000 in
theorem join66_67_23 : sumPieces 180 247 23 = 673618 :=
  @sumPieces_join 180 247 11 12 322910 350708 join66_67_11 join66_78_12

set_option maxRecDepth 10000 in
theorem join66_45_45 : sumPieces 180 225 45 = 1327322 :=
  @sumPieces_join 180 225 22 23 653704 673618 join66_45_22 join66_67_23

set_option maxRecDepth 10000 in
theorem join66_0_90 : sumPieces 180 180 90 = 2754273 :=
  @sumPieces_join 180 180 45 45 1426951 1327322 join66_0_45 join66_45_45

set_option maxRecDepth 10000 in
theorem join66_90_11 : sumPieces 180 270 11 = 319733 :=
  (sumPieces_step part66_270
    (sumPieces_step part66_271
    (sumPieces_step part66_272
    (sumPieces_step part66_273
    (sumPieces_step part66_274
    (sumPieces_step part66_275
    (sumPieces_step part66_276
    (sumPieces_step part66_277
    (sumPieces_step part66_278
    (sumPieces_step part66_279
    (sumPieces_step part66_280
    (rfl : sumPieces 180 281 0 = 0))))))))))))

set_option maxRecDepth 10000 in
theorem join66_101_11 : sumPieces 180 281 11 = 318542 :=
  (sumPieces_step part66_281
    (sumPieces_step part66_282
    (sumPieces_step part66_283
    (sumPieces_step part66_284
    (sumPieces_step part66_285
    (sumPieces_step part66_286
    (sumPieces_step part66_287
    (sumPieces_step part66_288
    (sumPieces_step part66_289
    (sumPieces_step part66_290
    (sumPieces_step part66_291
    (rfl : sumPieces 180 292 0 = 0))))))))))))

set_option maxRecDepth 10000 in
theorem join66_90_22 : sumPieces 180 270 22 = 638275 :=
  @sumPieces_join 180 270 11 11 319733 318542 join66_90_11 join66_101_11

set_option maxRecDepth 10000 in
theorem join66_112_11 : sumPieces 180 292 11 = 317910 :=
  (sumPieces_step part66_292
    (sumPieces_step part66_293
    (sumPieces_step part66_294
    (sumPieces_step part66_295
    (sumPieces_step part66_296
    (sumPieces_step part66_297
    (sumPieces_step part66_298
    (sumPieces_step part66_299
    (sumPieces_step part66_300
    (sumPieces_step part66_301
    (sumPieces_step part66_302
    (rfl : sumPieces 180 303 0 = 0))))))))))))

set_option maxRecDepth 10000 in
theorem join66_123_12 : sumPieces 180 303 12 = 345613 :=
  (sumPieces_step part66_303
    (sumPieces_step part66_304
    (sumPieces_step part66_305
    (sumPieces_step part66_306
    (sumPieces_step part66_307
    (sumPieces_step part66_308
    (sumPieces_step part66_309
    (sumPieces_step part66_310
    (sumPieces_step part66_311
    (sumPieces_step part66_312
    (sumPieces_step part66_313
    (sumPieces_step part66_314
    (rfl : sumPieces 180 315 0 = 0)))))))))))))

set_option maxRecDepth 10000 in
theorem join66_112_23 : sumPieces 180 292 23 = 663523 :=
  @sumPieces_join 180 292 11 12 317910 345613 join66_112_11 join66_123_12

set_option maxRecDepth 10000 in
theorem join66_90_45 : sumPieces 180 270 45 = 1301798 :=
  @sumPieces_join 180 270 22 23 638275 663523 join66_90_22 join66_112_23

set_option maxRecDepth 10000 in
theorem join66_135_11 : sumPieces 180 315 11 = 316072 :=
  (sumPieces_step part66_315
    (sumPieces_step part66_316
    (sumPieces_step part66_317
    (sumPieces_step part66_318
    (sumPieces_step part66_319
    (sumPieces_step part66_320
    (sumPieces_step part66_321
    (sumPieces_step part66_322
    (sumPieces_step part66_323
    (sumPieces_step part66_324
    (sumPieces_step part66_325
    (rfl : sumPieces 180 326 0 = 0))))))))))))

set_option maxRecDepth 10000 in
theorem join66_146_11 : sumPieces 180 326 11 = 315976 :=
  (sumPieces_step part66_326
    (sumPieces_step part66_327
    (sumPieces_step part66_328
    (sumPieces_step part66_329
    (sumPieces_step part66_330
    (sumPieces_step part66_331
    (sumPieces_step part66_332
    (sumPieces_step part66_333
    (sumPieces_step part66_334
    (sumPieces_step part66_335
    (sumPieces_step part66_336
    (rfl : sumPieces 180 337 0 = 0))))))))))))

set_option maxRecDepth 10000 in
theorem join66_135_22 : sumPieces 180 315 22 = 632048 :=
  @sumPieces_join 180 315 11 11 316072 315976 join66_135_11 join66_146_11

set_option maxRecDepth 10000 in
theorem join66_157_11 : sumPieces 180 337 11 = 315779 :=
  (sumPieces_step part66_337
    (sumPieces_step part66_338
    (sumPieces_step part66_339
    (sumPieces_step part66_340
    (sumPieces_step part66_341
    (sumPieces_step part66_342
    (sumPieces_step part66_343
    (sumPieces_step part66_344
    (sumPieces_step part66_345
    (sumPieces_step part66_346
    (sumPieces_step part66_347
    (rfl : sumPieces 180 348 0 = 0))))))))))))

set_option maxRecDepth 10000 in
theorem join66_168_12 : sumPieces 180 348 12 = 344082 :=
  (sumPieces_step part66_348
    (sumPieces_step part66_349
    (sumPieces_step part66_350
    (sumPieces_step part66_351
    (sumPieces_step part66_352
    (sumPieces_step part66_353
    (sumPieces_step part66_354
    (sumPieces_step part66_355
    (sumPieces_step part66_356
    (sumPieces_step part66_357
    (sumPieces_step part66_358
    (sumPieces_step part66_359
    (rfl : sumPieces 180 360 0 = 0)))))))))))))

set_option maxRecDepth 10000 in
theorem join66_157_23 : sumPieces 180 337 23 = 659861 :=
  @sumPieces_join 180 337 11 12 315779 344082 join66_157_11 join66_168_12

set_option maxRecDepth 10000 in
theorem join66_135_45 : sumPieces 180 315 45 = 1291909 :=
  @sumPieces_join 180 315 22 23 632048 659861 join66_135_22 join66_157_23

set_option maxRecDepth 10000 in
theorem join66_90_90 : sumPieces 180 270 90 = 2593707 :=
  @sumPieces_join 180 270 45 45 1301798 1291909 join66_90_45 join66_135_45

set_option maxRecDepth 10000 in
theorem total66 : sumPieces 180 180 180 = 5347980 :=
  @sumPieces_join 180 180 90 90 2754273 2593707 join66_0_90 join66_90_90

theorem count66 : OMA.S_oeis_a228943.a 66 = 5347980 := by
  rw [OMA.S_oeis_a228943.a, OMA.S_oeis_a228943.Records.H66]
  change ((Finset.range (4*(width*180)+1)).filter
    (fun p => p.Prime ∧ 2*p ≤ 4*(width*180) ∧ (4*(width*180)-p).Prime)).card = _
  rw [pairs_card _ (by decide), pairs_pieces, total66]

end OMA.S_oeis_a228943.Sieve

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a228943.main) := by
  intro h
  have h65 := h.1 65 (by decide)
  rw [show 65+1=66 by decide, OMA.S_oeis_a228943.Sieve.count65,
    OMA.S_oeis_a228943.Sieve.count66] at h65
  omega
