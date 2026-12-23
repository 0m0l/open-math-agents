import OMAStatements.S_oeis_a228945
import Mathlib
namespace OMA.S_oeis_a228945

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
end OMA.S_oeis_a228945


namespace OMA.S_oeis_a228945.Sieve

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

end OMA.S_oeis_a228945.Sieve
namespace OMA.S_oeis_a228945.Sieve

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

end OMA.S_oeis_a228945.Sieve
namespace OMA.S_oeis_a228945.Sieve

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

abbrev pairs (s i : ℕ) : Prop := (2*i+1).Prime ∧ (2*(i+s)+1).Prime

noncomputable def piece (gap j : ℕ) : ℕ :=
  ((range width).filter fun i => pairs (width*gap) (width*(j-gap)+i)).card

set_option maxRecDepth 8192 in
theorem piece_eq {plan : Plan} {gap j : ℕ}
    (hv : plan.valid width = true)
    (hp : ∀ p, p ∈ plan.values ↔ p.Prime ∧ p ≠ 2 ∧ p ≤ 38344)
    (hlo : gap ≤ j) (hhi : j < 720) :
    piece gap j =
      bitCount (Nat.land (sieved plan (width*j) width) (sieved plan (width*(j-gap)) width)) := by
  have hw : width = 1021020 := rfl
  change piece gap j = bitCount (sieved plan (width*j) width &&& sieved plan (width*(j-gap)) width)
  have hlt : (sieved plan (width*j) width &&& sieved plan (width*(j-gap)) width) < 2^width :=
    Nat.and_le_left.trans_lt (sieved_bound (plan := plan) (lo := width*j) (w := width))
  rw [bitCount_card hlt]
  unfold piece
  apply congrArg Finset.card
  ext i
  simp only [mem_filter, mem_range]
  constructor <;> intro hh
  all_goals
    have hi := hh.1
    have hlbound : width*(j-gap)+i < 735134400 := by
      rw [hw] at hi ⊢
      omega
    have hrbound : width*j+i < 735134400 := by
      rw [hw] at hi ⊢
      omega
    have he : width*(j-gap)+i+(width*gap) = width*j+i := by
      rw [Nat.mul_sub_left_distrib]
      have := Nat.mul_le_mul_left width hlo
      omega
    have hbits : ((sieved plan (width*j) width) &&& (sieved plan (width*(j-gap)) width)).testBit i = true ↔
        pairs (width*gap) (width*(j-gap)+i) := by
      rw [Nat.testBit_and, Bool.and_eq_true, test_sieved_prime hi hrbound hv hp,
        test_sieved_prime hi hlbound hv hp, pairs, he, and_comm]
    first
    | exact ⟨hi, hbits.mpr hh.2⟩
    | exact ⟨hi, hbits.mp hh.2⟩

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
    ((range (2*s+1)).filter (fun p => p.Prime ∧ (p+2*s).Prime)).card =
      ((range s).filter (pairs s)).card := by
  refine card_bij' (fun p _ => p/2) (fun i _ => 2*i+1) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_range] at hp ⊢
    have hn2 : p ≠ 2 := by
      intro he
      rcases hp.2.2.eq_two_or_odd with h2 | ho <;> omega
    have ho := hp.2.1.eq_two_or_odd.resolve_left hn2
    have he : 2*(p/2)+1 = p := by omega
    refine ⟨by omega, ?_, ?_⟩
    · rw [he]
      exact hp.2.1
    · convert hp.2.2 using 1 <;> omega
  · intro i hi
    simp only [mem_filter, mem_range] at hi ⊢
    exact ⟨by omega, hi.2.1, by convert hi.2.2 using 1 <;> omega⟩
  · intro p hp
    simp only [mem_filter, mem_range] at hp
    have hn2 : p ≠ 2 := by
      intro he
      rcases hp.2.2.eq_two_or_odd with h2 | ho <;> omega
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

end OMA.S_oeis_a228945.Sieve

namespace OMA.S_oeis_a228945.Sieve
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
  let r := block (width*j)
  Nat.add (Nat.shiftLeft (bitCount (Nat.land r u)) 24) (bitCount (Nat.land r v))

theorem bitCount_le {r x : ℕ} (hr : r < 2^width) : bitCount (r &&& x) ≤ width := by
  rw [bitCount_card (Nat.and_le_left.trans_lt hr)]
  exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le

theorem checked_decode {j u v c d : ℕ} (hd : d < 16777216)
    (h : checked j u v = 16777216*c+d) :
    bitCount (Nat.land (block (width*j)) u) = c ∧
      bitCount (Nat.land (block (width*j)) v) = d := by
  let r := block (width*j)
  let a := bitCount (Nat.land r u)
  let b := bitCount (Nat.land r v)
  change a = c ∧ b = d
  have hr : r < 2^width := by
    dsimp only [r]
    rw [block_eq]
    exact sieved_bound
  have hb : b ≤ width := bitCount_le (x := v) hr
  have hw : width = 1021020 := rfl
  rw [hw] at hb
  change Nat.add (Nat.shiftLeft a 24) b = _ at h
  change (a <<< 24) + b = _ at h
  rw [Nat.shiftLeft_eq, show (2 : ℕ)^24 = 16777216 by decide, Nat.mul_comm a] at h
  omega

theorem piece_left {gap j m c : ℕ} (hg : gap ≤ j) (hj : j < 720)
    (hm : block (width*(j-gap)) = m)
    (hc : bitCount (Nat.land (block (width*j)) m) = c) : piece gap j = c := by
  rw [piece_eq checkedPlan prime_roster hg hj]
  rw [← block_eq, ← block_eq, hm]
  exact hc

theorem piece_both {gap j b m c : ℕ} (hg : gap ≤ j) (hj : j < 720)
    (hb : block (width*j) = b) (hm : block (width*(j-gap)) = m)
    (hc : bitCount (Nat.land b m) = c) : piece gap j = c := by
  apply piece_left hg hj hm
  rwa [hb]

-- Each generated mask is only data. Its defining sieve equality is checked in the kernel.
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
noncomputable def mask180 : ℕ := eval% (block (width*180))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof180 : PLift (block (width*180) = mask180) :=
  ⟨by decide +kernel⟩
noncomputable def mask181 : ℕ := eval% (block (width*181))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof181 : PLift (block (width*181) = mask181) :=
  ⟨by decide +kernel⟩
noncomputable def mask182 : ℕ := eval% (block (width*182))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof182 : PLift (block (width*182) = mask182) :=
  ⟨by decide +kernel⟩
noncomputable def mask183 : ℕ := eval% (block (width*183))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof183 : PLift (block (width*183) = mask183) :=
  ⟨by decide +kernel⟩
noncomputable def mask184 : ℕ := eval% (block (width*184))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof184 : PLift (block (width*184) = mask184) :=
  ⟨by decide +kernel⟩
noncomputable def mask185 : ℕ := eval% (block (width*185))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof185 : PLift (block (width*185) = mask185) :=
  ⟨by decide +kernel⟩
noncomputable def mask186 : ℕ := eval% (block (width*186))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof186 : PLift (block (width*186) = mask186) :=
  ⟨by decide +kernel⟩
noncomputable def mask187 : ℕ := eval% (block (width*187))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof187 : PLift (block (width*187) = mask187) :=
  ⟨by decide +kernel⟩
noncomputable def mask188 : ℕ := eval% (block (width*188))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof188 : PLift (block (width*188) = mask188) :=
  ⟨by decide +kernel⟩
noncomputable def mask189 : ℕ := eval% (block (width*189))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof189 : PLift (block (width*189) = mask189) :=
  ⟨by decide +kernel⟩
noncomputable def mask190 : ℕ := eval% (block (width*190))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof190 : PLift (block (width*190) = mask190) :=
  ⟨by decide +kernel⟩
noncomputable def mask191 : ℕ := eval% (block (width*191))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof191 : PLift (block (width*191) = mask191) :=
  ⟨by decide +kernel⟩
noncomputable def mask192 : ℕ := eval% (block (width*192))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof192 : PLift (block (width*192) = mask192) :=
  ⟨by decide +kernel⟩
noncomputable def mask193 : ℕ := eval% (block (width*193))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof193 : PLift (block (width*193) = mask193) :=
  ⟨by decide +kernel⟩
noncomputable def mask194 : ℕ := eval% (block (width*194))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof194 : PLift (block (width*194) = mask194) :=
  ⟨by decide +kernel⟩
noncomputable def mask195 : ℕ := eval% (block (width*195))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof195 : PLift (block (width*195) = mask195) :=
  ⟨by decide +kernel⟩
noncomputable def mask196 : ℕ := eval% (block (width*196))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof196 : PLift (block (width*196) = mask196) :=
  ⟨by decide +kernel⟩
noncomputable def mask197 : ℕ := eval% (block (width*197))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof197 : PLift (block (width*197) = mask197) :=
  ⟨by decide +kernel⟩
noncomputable def mask198 : ℕ := eval% (block (width*198))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof198 : PLift (block (width*198) = mask198) :=
  ⟨by decide +kernel⟩
noncomputable def mask199 : ℕ := eval% (block (width*199))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof199 : PLift (block (width*199) = mask199) :=
  ⟨by decide +kernel⟩
noncomputable def mask200 : ℕ := eval% (block (width*200))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof200 : PLift (block (width*200) = mask200) :=
  ⟨by decide +kernel⟩
noncomputable def mask201 : ℕ := eval% (block (width*201))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof201 : PLift (block (width*201) = mask201) :=
  ⟨by decide +kernel⟩
noncomputable def mask202 : ℕ := eval% (block (width*202))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof202 : PLift (block (width*202) = mask202) :=
  ⟨by decide +kernel⟩
noncomputable def mask203 : ℕ := eval% (block (width*203))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof203 : PLift (block (width*203) = mask203) :=
  ⟨by decide +kernel⟩
noncomputable def mask204 : ℕ := eval% (block (width*204))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof204 : PLift (block (width*204) = mask204) :=
  ⟨by decide +kernel⟩
noncomputable def mask205 : ℕ := eval% (block (width*205))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof205 : PLift (block (width*205) = mask205) :=
  ⟨by decide +kernel⟩
noncomputable def mask206 : ℕ := eval% (block (width*206))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof206 : PLift (block (width*206) = mask206) :=
  ⟨by decide +kernel⟩
noncomputable def mask207 : ℕ := eval% (block (width*207))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof207 : PLift (block (width*207) = mask207) :=
  ⟨by decide +kernel⟩
noncomputable def mask208 : ℕ := eval% (block (width*208))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof208 : PLift (block (width*208) = mask208) :=
  ⟨by decide +kernel⟩
noncomputable def mask209 : ℕ := eval% (block (width*209))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof209 : PLift (block (width*209) = mask209) :=
  ⟨by decide +kernel⟩
noncomputable def mask210 : ℕ := eval% (block (width*210))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof210 : PLift (block (width*210) = mask210) :=
  ⟨by decide +kernel⟩
noncomputable def mask211 : ℕ := eval% (block (width*211))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof211 : PLift (block (width*211) = mask211) :=
  ⟨by decide +kernel⟩
noncomputable def mask212 : ℕ := eval% (block (width*212))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof212 : PLift (block (width*212) = mask212) :=
  ⟨by decide +kernel⟩
noncomputable def mask213 : ℕ := eval% (block (width*213))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof213 : PLift (block (width*213) = mask213) :=
  ⟨by decide +kernel⟩
noncomputable def mask214 : ℕ := eval% (block (width*214))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof214 : PLift (block (width*214) = mask214) :=
  ⟨by decide +kernel⟩
noncomputable def mask215 : ℕ := eval% (block (width*215))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof215 : PLift (block (width*215) = mask215) :=
  ⟨by decide +kernel⟩
noncomputable def mask216 : ℕ := eval% (block (width*216))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof216 : PLift (block (width*216) = mask216) :=
  ⟨by decide +kernel⟩
noncomputable def mask217 : ℕ := eval% (block (width*217))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof217 : PLift (block (width*217) = mask217) :=
  ⟨by decide +kernel⟩
noncomputable def mask218 : ℕ := eval% (block (width*218))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof218 : PLift (block (width*218) = mask218) :=
  ⟨by decide +kernel⟩
noncomputable def mask219 : ℕ := eval% (block (width*219))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof219 : PLift (block (width*219) = mask219) :=
  ⟨by decide +kernel⟩
noncomputable def mask220 : ℕ := eval% (block (width*220))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof220 : PLift (block (width*220) = mask220) :=
  ⟨by decide +kernel⟩
noncomputable def mask221 : ℕ := eval% (block (width*221))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof221 : PLift (block (width*221) = mask221) :=
  ⟨by decide +kernel⟩
noncomputable def mask222 : ℕ := eval% (block (width*222))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof222 : PLift (block (width*222) = mask222) :=
  ⟨by decide +kernel⟩
noncomputable def mask223 : ℕ := eval% (block (width*223))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof223 : PLift (block (width*223) = mask223) :=
  ⟨by decide +kernel⟩
noncomputable def mask224 : ℕ := eval% (block (width*224))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof224 : PLift (block (width*224) = mask224) :=
  ⟨by decide +kernel⟩
noncomputable def mask225 : ℕ := eval% (block (width*225))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof225 : PLift (block (width*225) = mask225) :=
  ⟨by decide +kernel⟩
noncomputable def mask226 : ℕ := eval% (block (width*226))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof226 : PLift (block (width*226) = mask226) :=
  ⟨by decide +kernel⟩
noncomputable def mask227 : ℕ := eval% (block (width*227))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof227 : PLift (block (width*227) = mask227) :=
  ⟨by decide +kernel⟩
noncomputable def mask228 : ℕ := eval% (block (width*228))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof228 : PLift (block (width*228) = mask228) :=
  ⟨by decide +kernel⟩
noncomputable def mask229 : ℕ := eval% (block (width*229))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof229 : PLift (block (width*229) = mask229) :=
  ⟨by decide +kernel⟩
noncomputable def mask230 : ℕ := eval% (block (width*230))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof230 : PLift (block (width*230) = mask230) :=
  ⟨by decide +kernel⟩
noncomputable def mask231 : ℕ := eval% (block (width*231))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof231 : PLift (block (width*231) = mask231) :=
  ⟨by decide +kernel⟩
noncomputable def mask232 : ℕ := eval% (block (width*232))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof232 : PLift (block (width*232) = mask232) :=
  ⟨by decide +kernel⟩
noncomputable def mask233 : ℕ := eval% (block (width*233))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof233 : PLift (block (width*233) = mask233) :=
  ⟨by decide +kernel⟩
noncomputable def mask234 : ℕ := eval% (block (width*234))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof234 : PLift (block (width*234) = mask234) :=
  ⟨by decide +kernel⟩
noncomputable def mask235 : ℕ := eval% (block (width*235))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof235 : PLift (block (width*235) = mask235) :=
  ⟨by decide +kernel⟩
noncomputable def mask236 : ℕ := eval% (block (width*236))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof236 : PLift (block (width*236) = mask236) :=
  ⟨by decide +kernel⟩
noncomputable def mask237 : ℕ := eval% (block (width*237))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof237 : PLift (block (width*237) = mask237) :=
  ⟨by decide +kernel⟩
noncomputable def mask238 : ℕ := eval% (block (width*238))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof238 : PLift (block (width*238) = mask238) :=
  ⟨by decide +kernel⟩
noncomputable def mask239 : ℕ := eval% (block (width*239))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof239 : PLift (block (width*239) = mask239) :=
  ⟨by decide +kernel⟩
noncomputable def mask240 : ℕ := eval% (block (width*240))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof240 : PLift (block (width*240) = mask240) :=
  ⟨by decide +kernel⟩
noncomputable def mask241 : ℕ := eval% (block (width*241))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof241 : PLift (block (width*241) = mask241) :=
  ⟨by decide +kernel⟩
noncomputable def mask242 : ℕ := eval% (block (width*242))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof242 : PLift (block (width*242) = mask242) :=
  ⟨by decide +kernel⟩
noncomputable def mask243 : ℕ := eval% (block (width*243))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof243 : PLift (block (width*243) = mask243) :=
  ⟨by decide +kernel⟩
noncomputable def mask244 : ℕ := eval% (block (width*244))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof244 : PLift (block (width*244) = mask244) :=
  ⟨by decide +kernel⟩
noncomputable def mask245 : ℕ := eval% (block (width*245))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof245 : PLift (block (width*245) = mask245) :=
  ⟨by decide +kernel⟩
noncomputable def mask246 : ℕ := eval% (block (width*246))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof246 : PLift (block (width*246) = mask246) :=
  ⟨by decide +kernel⟩
noncomputable def mask247 : ℕ := eval% (block (width*247))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof247 : PLift (block (width*247) = mask247) :=
  ⟨by decide +kernel⟩
noncomputable def mask248 : ℕ := eval% (block (width*248))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof248 : PLift (block (width*248) = mask248) :=
  ⟨by decide +kernel⟩
noncomputable def mask249 : ℕ := eval% (block (width*249))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof249 : PLift (block (width*249) = mask249) :=
  ⟨by decide +kernel⟩
noncomputable def mask250 : ℕ := eval% (block (width*250))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof250 : PLift (block (width*250) = mask250) :=
  ⟨by decide +kernel⟩
noncomputable def mask251 : ℕ := eval% (block (width*251))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof251 : PLift (block (width*251) = mask251) :=
  ⟨by decide +kernel⟩
noncomputable def mask252 : ℕ := eval% (block (width*252))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof252 : PLift (block (width*252) = mask252) :=
  ⟨by decide +kernel⟩
noncomputable def mask253 : ℕ := eval% (block (width*253))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof253 : PLift (block (width*253) = mask253) :=
  ⟨by decide +kernel⟩
noncomputable def mask254 : ℕ := eval% (block (width*254))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof254 : PLift (block (width*254) = mask254) :=
  ⟨by decide +kernel⟩
noncomputable def mask255 : ℕ := eval% (block (width*255))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof255 : PLift (block (width*255) = mask255) :=
  ⟨by decide +kernel⟩
noncomputable def mask256 : ℕ := eval% (block (width*256))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof256 : PLift (block (width*256) = mask256) :=
  ⟨by decide +kernel⟩
noncomputable def mask257 : ℕ := eval% (block (width*257))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof257 : PLift (block (width*257) = mask257) :=
  ⟨by decide +kernel⟩
noncomputable def mask258 : ℕ := eval% (block (width*258))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof258 : PLift (block (width*258) = mask258) :=
  ⟨by decide +kernel⟩
noncomputable def mask259 : ℕ := eval% (block (width*259))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof259 : PLift (block (width*259) = mask259) :=
  ⟨by decide +kernel⟩
noncomputable def mask260 : ℕ := eval% (block (width*260))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof260 : PLift (block (width*260) = mask260) :=
  ⟨by decide +kernel⟩
noncomputable def mask261 : ℕ := eval% (block (width*261))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof261 : PLift (block (width*261) = mask261) :=
  ⟨by decide +kernel⟩
noncomputable def mask262 : ℕ := eval% (block (width*262))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof262 : PLift (block (width*262) = mask262) :=
  ⟨by decide +kernel⟩
noncomputable def mask263 : ℕ := eval% (block (width*263))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof263 : PLift (block (width*263) = mask263) :=
  ⟨by decide +kernel⟩
noncomputable def mask264 : ℕ := eval% (block (width*264))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof264 : PLift (block (width*264) = mask264) :=
  ⟨by decide +kernel⟩
noncomputable def mask265 : ℕ := eval% (block (width*265))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof265 : PLift (block (width*265) = mask265) :=
  ⟨by decide +kernel⟩
noncomputable def mask266 : ℕ := eval% (block (width*266))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof266 : PLift (block (width*266) = mask266) :=
  ⟨by decide +kernel⟩
noncomputable def mask267 : ℕ := eval% (block (width*267))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof267 : PLift (block (width*267) = mask267) :=
  ⟨by decide +kernel⟩
noncomputable def mask268 : ℕ := eval% (block (width*268))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof268 : PLift (block (width*268) = mask268) :=
  ⟨by decide +kernel⟩
noncomputable def mask269 : ℕ := eval% (block (width*269))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof269 : PLift (block (width*269) = mask269) :=
  ⟨by decide +kernel⟩
noncomputable def mask270 : ℕ := eval% (block (width*270))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof270 : PLift (block (width*270) = mask270) :=
  ⟨by decide +kernel⟩
noncomputable def mask271 : ℕ := eval% (block (width*271))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof271 : PLift (block (width*271) = mask271) :=
  ⟨by decide +kernel⟩
noncomputable def mask272 : ℕ := eval% (block (width*272))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof272 : PLift (block (width*272) = mask272) :=
  ⟨by decide +kernel⟩
noncomputable def mask273 : ℕ := eval% (block (width*273))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof273 : PLift (block (width*273) = mask273) :=
  ⟨by decide +kernel⟩
noncomputable def mask274 : ℕ := eval% (block (width*274))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof274 : PLift (block (width*274) = mask274) :=
  ⟨by decide +kernel⟩
noncomputable def mask275 : ℕ := eval% (block (width*275))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof275 : PLift (block (width*275) = mask275) :=
  ⟨by decide +kernel⟩
noncomputable def mask276 : ℕ := eval% (block (width*276))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof276 : PLift (block (width*276) = mask276) :=
  ⟨by decide +kernel⟩
noncomputable def mask277 : ℕ := eval% (block (width*277))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof277 : PLift (block (width*277) = mask277) :=
  ⟨by decide +kernel⟩
noncomputable def mask278 : ℕ := eval% (block (width*278))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof278 : PLift (block (width*278) = mask278) :=
  ⟨by decide +kernel⟩
noncomputable def mask279 : ℕ := eval% (block (width*279))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof279 : PLift (block (width*279) = mask279) :=
  ⟨by decide +kernel⟩
noncomputable def mask280 : ℕ := eval% (block (width*280))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof280 : PLift (block (width*280) = mask280) :=
  ⟨by decide +kernel⟩
noncomputable def mask281 : ℕ := eval% (block (width*281))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof281 : PLift (block (width*281) = mask281) :=
  ⟨by decide +kernel⟩
noncomputable def mask282 : ℕ := eval% (block (width*282))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof282 : PLift (block (width*282) = mask282) :=
  ⟨by decide +kernel⟩
noncomputable def mask283 : ℕ := eval% (block (width*283))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof283 : PLift (block (width*283) = mask283) :=
  ⟨by decide +kernel⟩
noncomputable def mask284 : ℕ := eval% (block (width*284))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof284 : PLift (block (width*284) = mask284) :=
  ⟨by decide +kernel⟩
noncomputable def mask285 : ℕ := eval% (block (width*285))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof285 : PLift (block (width*285) = mask285) :=
  ⟨by decide +kernel⟩
noncomputable def mask286 : ℕ := eval% (block (width*286))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof286 : PLift (block (width*286) = mask286) :=
  ⟨by decide +kernel⟩
noncomputable def mask287 : ℕ := eval% (block (width*287))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof287 : PLift (block (width*287) = mask287) :=
  ⟨by decide +kernel⟩
noncomputable def mask288 : ℕ := eval% (block (width*288))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof288 : PLift (block (width*288) = mask288) :=
  ⟨by decide +kernel⟩
noncomputable def mask289 : ℕ := eval% (block (width*289))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof289 : PLift (block (width*289) = mask289) :=
  ⟨by decide +kernel⟩
noncomputable def mask290 : ℕ := eval% (block (width*290))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof290 : PLift (block (width*290) = mask290) :=
  ⟨by decide +kernel⟩
noncomputable def mask291 : ℕ := eval% (block (width*291))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof291 : PLift (block (width*291) = mask291) :=
  ⟨by decide +kernel⟩
noncomputable def mask292 : ℕ := eval% (block (width*292))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof292 : PLift (block (width*292) = mask292) :=
  ⟨by decide +kernel⟩
noncomputable def mask293 : ℕ := eval% (block (width*293))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof293 : PLift (block (width*293) = mask293) :=
  ⟨by decide +kernel⟩
noncomputable def mask294 : ℕ := eval% (block (width*294))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof294 : PLift (block (width*294) = mask294) :=
  ⟨by decide +kernel⟩
noncomputable def mask295 : ℕ := eval% (block (width*295))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof295 : PLift (block (width*295) = mask295) :=
  ⟨by decide +kernel⟩
noncomputable def mask296 : ℕ := eval% (block (width*296))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof296 : PLift (block (width*296) = mask296) :=
  ⟨by decide +kernel⟩
noncomputable def mask297 : ℕ := eval% (block (width*297))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof297 : PLift (block (width*297) = mask297) :=
  ⟨by decide +kernel⟩
noncomputable def mask298 : ℕ := eval% (block (width*298))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof298 : PLift (block (width*298) = mask298) :=
  ⟨by decide +kernel⟩
noncomputable def mask299 : ℕ := eval% (block (width*299))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof299 : PLift (block (width*299) = mask299) :=
  ⟨by decide +kernel⟩
noncomputable def mask300 : ℕ := eval% (block (width*300))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof300 : PLift (block (width*300) = mask300) :=
  ⟨by decide +kernel⟩
noncomputable def mask301 : ℕ := eval% (block (width*301))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof301 : PLift (block (width*301) = mask301) :=
  ⟨by decide +kernel⟩
noncomputable def mask302 : ℕ := eval% (block (width*302))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof302 : PLift (block (width*302) = mask302) :=
  ⟨by decide +kernel⟩
noncomputable def mask303 : ℕ := eval% (block (width*303))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof303 : PLift (block (width*303) = mask303) :=
  ⟨by decide +kernel⟩
noncomputable def mask304 : ℕ := eval% (block (width*304))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof304 : PLift (block (width*304) = mask304) :=
  ⟨by decide +kernel⟩
noncomputable def mask305 : ℕ := eval% (block (width*305))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof305 : PLift (block (width*305) = mask305) :=
  ⟨by decide +kernel⟩
noncomputable def mask306 : ℕ := eval% (block (width*306))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof306 : PLift (block (width*306) = mask306) :=
  ⟨by decide +kernel⟩
noncomputable def mask307 : ℕ := eval% (block (width*307))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof307 : PLift (block (width*307) = mask307) :=
  ⟨by decide +kernel⟩
noncomputable def mask308 : ℕ := eval% (block (width*308))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof308 : PLift (block (width*308) = mask308) :=
  ⟨by decide +kernel⟩
noncomputable def mask309 : ℕ := eval% (block (width*309))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof309 : PLift (block (width*309) = mask309) :=
  ⟨by decide +kernel⟩
noncomputable def mask310 : ℕ := eval% (block (width*310))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof310 : PLift (block (width*310) = mask310) :=
  ⟨by decide +kernel⟩
noncomputable def mask311 : ℕ := eval% (block (width*311))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof311 : PLift (block (width*311) = mask311) :=
  ⟨by decide +kernel⟩
noncomputable def mask312 : ℕ := eval% (block (width*312))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof312 : PLift (block (width*312) = mask312) :=
  ⟨by decide +kernel⟩
noncomputable def mask313 : ℕ := eval% (block (width*313))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof313 : PLift (block (width*313) = mask313) :=
  ⟨by decide +kernel⟩
noncomputable def mask314 : ℕ := eval% (block (width*314))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof314 : PLift (block (width*314) = mask314) :=
  ⟨by decide +kernel⟩
noncomputable def mask315 : ℕ := eval% (block (width*315))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof315 : PLift (block (width*315) = mask315) :=
  ⟨by decide +kernel⟩
noncomputable def mask316 : ℕ := eval% (block (width*316))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof316 : PLift (block (width*316) = mask316) :=
  ⟨by decide +kernel⟩
noncomputable def mask317 : ℕ := eval% (block (width*317))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof317 : PLift (block (width*317) = mask317) :=
  ⟨by decide +kernel⟩
noncomputable def mask318 : ℕ := eval% (block (width*318))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof318 : PLift (block (width*318) = mask318) :=
  ⟨by decide +kernel⟩
noncomputable def mask319 : ℕ := eval% (block (width*319))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof319 : PLift (block (width*319) = mask319) :=
  ⟨by decide +kernel⟩
noncomputable def mask320 : ℕ := eval% (block (width*320))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof320 : PLift (block (width*320) = mask320) :=
  ⟨by decide +kernel⟩
noncomputable def mask321 : ℕ := eval% (block (width*321))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof321 : PLift (block (width*321) = mask321) :=
  ⟨by decide +kernel⟩
noncomputable def mask322 : ℕ := eval% (block (width*322))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof322 : PLift (block (width*322) = mask322) :=
  ⟨by decide +kernel⟩
noncomputable def mask323 : ℕ := eval% (block (width*323))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof323 : PLift (block (width*323) = mask323) :=
  ⟨by decide +kernel⟩
noncomputable def mask324 : ℕ := eval% (block (width*324))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof324 : PLift (block (width*324) = mask324) :=
  ⟨by decide +kernel⟩
noncomputable def mask325 : ℕ := eval% (block (width*325))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof325 : PLift (block (width*325) = mask325) :=
  ⟨by decide +kernel⟩
noncomputable def mask326 : ℕ := eval% (block (width*326))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof326 : PLift (block (width*326) = mask326) :=
  ⟨by decide +kernel⟩
noncomputable def mask327 : ℕ := eval% (block (width*327))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof327 : PLift (block (width*327) = mask327) :=
  ⟨by decide +kernel⟩
noncomputable def mask328 : ℕ := eval% (block (width*328))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof328 : PLift (block (width*328) = mask328) :=
  ⟨by decide +kernel⟩
noncomputable def mask329 : ℕ := eval% (block (width*329))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof329 : PLift (block (width*329) = mask329) :=
  ⟨by decide +kernel⟩
noncomputable def mask330 : ℕ := eval% (block (width*330))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof330 : PLift (block (width*330) = mask330) :=
  ⟨by decide +kernel⟩
noncomputable def mask331 : ℕ := eval% (block (width*331))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof331 : PLift (block (width*331) = mask331) :=
  ⟨by decide +kernel⟩
noncomputable def mask332 : ℕ := eval% (block (width*332))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof332 : PLift (block (width*332) = mask332) :=
  ⟨by decide +kernel⟩
noncomputable def mask333 : ℕ := eval% (block (width*333))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof333 : PLift (block (width*333) = mask333) :=
  ⟨by decide +kernel⟩
noncomputable def mask334 : ℕ := eval% (block (width*334))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof334 : PLift (block (width*334) = mask334) :=
  ⟨by decide +kernel⟩
noncomputable def mask335 : ℕ := eval% (block (width*335))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof335 : PLift (block (width*335) = mask335) :=
  ⟨by decide +kernel⟩
noncomputable def mask336 : ℕ := eval% (block (width*336))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof336 : PLift (block (width*336) = mask336) :=
  ⟨by decide +kernel⟩
noncomputable def mask337 : ℕ := eval% (block (width*337))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof337 : PLift (block (width*337) = mask337) :=
  ⟨by decide +kernel⟩
noncomputable def mask338 : ℕ := eval% (block (width*338))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof338 : PLift (block (width*338) = mask338) :=
  ⟨by decide +kernel⟩
noncomputable def mask339 : ℕ := eval% (block (width*339))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof339 : PLift (block (width*339) = mask339) :=
  ⟨by decide +kernel⟩
noncomputable def mask340 : ℕ := eval% (block (width*340))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof340 : PLift (block (width*340) = mask340) :=
  ⟨by decide +kernel⟩
noncomputable def mask341 : ℕ := eval% (block (width*341))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof341 : PLift (block (width*341) = mask341) :=
  ⟨by decide +kernel⟩
noncomputable def mask342 : ℕ := eval% (block (width*342))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof342 : PLift (block (width*342) = mask342) :=
  ⟨by decide +kernel⟩
noncomputable def mask343 : ℕ := eval% (block (width*343))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof343 : PLift (block (width*343) = mask343) :=
  ⟨by decide +kernel⟩
noncomputable def mask344 : ℕ := eval% (block (width*344))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof344 : PLift (block (width*344) = mask344) :=
  ⟨by decide +kernel⟩
noncomputable def mask345 : ℕ := eval% (block (width*345))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof345 : PLift (block (width*345) = mask345) :=
  ⟨by decide +kernel⟩
noncomputable def mask346 : ℕ := eval% (block (width*346))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof346 : PLift (block (width*346) = mask346) :=
  ⟨by decide +kernel⟩
noncomputable def mask347 : ℕ := eval% (block (width*347))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof347 : PLift (block (width*347) = mask347) :=
  ⟨by decide +kernel⟩
noncomputable def mask348 : ℕ := eval% (block (width*348))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof348 : PLift (block (width*348) = mask348) :=
  ⟨by decide +kernel⟩
noncomputable def mask349 : ℕ := eval% (block (width*349))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof349 : PLift (block (width*349) = mask349) :=
  ⟨by decide +kernel⟩
noncomputable def mask350 : ℕ := eval% (block (width*350))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof350 : PLift (block (width*350) = mask350) :=
  ⟨by decide +kernel⟩
noncomputable def mask351 : ℕ := eval% (block (width*351))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof351 : PLift (block (width*351) = mask351) :=
  ⟨by decide +kernel⟩
noncomputable def mask352 : ℕ := eval% (block (width*352))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof352 : PLift (block (width*352) = mask352) :=
  ⟨by decide +kernel⟩
noncomputable def mask353 : ℕ := eval% (block (width*353))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof353 : PLift (block (width*353) = mask353) :=
  ⟨by decide +kernel⟩
noncomputable def mask354 : ℕ := eval% (block (width*354))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof354 : PLift (block (width*354) = mask354) :=
  ⟨by decide +kernel⟩
noncomputable def mask355 : ℕ := eval% (block (width*355))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof355 : PLift (block (width*355) = mask355) :=
  ⟨by decide +kernel⟩
noncomputable def mask356 : ℕ := eval% (block (width*356))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof356 : PLift (block (width*356) = mask356) :=
  ⟨by decide +kernel⟩
noncomputable def mask357 : ℕ := eval% (block (width*357))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof357 : PLift (block (width*357) = mask357) :=
  ⟨by decide +kernel⟩
noncomputable def mask358 : ℕ := eval% (block (width*358))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof358 : PLift (block (width*358) = mask358) :=
  ⟨by decide +kernel⟩
noncomputable def mask359 : ℕ := eval% (block (width*359))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maskProof359 : PLift (block (width*359) = mask359) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def overlap342 : PLift (bitCount (Nat.land mask342 mask0) = 43142) :=
  ⟨by decide +kernel⟩

theorem part65_342 : piece 342 342 = 43142 :=
  piece_both (by decide) (by decide) maskProof342.down maskProof0.down overlap342.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def overlap343 : PLift (bitCount (Nat.land mask343 mask1) = 38873) :=
  ⟨by decide +kernel⟩

theorem part65_343 : piece 342 343 = 38873 :=
  piece_both (by decide) (by decide) maskProof343.down maskProof1.down overlap343.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def overlap344 : PLift (bitCount (Nat.land mask344 mask2) = 37461) :=
  ⟨by decide +kernel⟩

theorem part65_344 : piece 342 344 = 37461 :=
  piece_both (by decide) (by decide) maskProof344.down maskProof2.down overlap344.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def overlap345 : PLift (bitCount (Nat.land mask345 mask3) = 36479) :=
  ⟨by decide +kernel⟩

theorem part65_345 : piece 342 345 = 36479 :=
  piece_both (by decide) (by decide) maskProof345.down maskProof3.down overlap345.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def overlap346 : PLift (bitCount (Nat.land mask346 mask4) = 36206) :=
  ⟨by decide +kernel⟩

theorem part65_346 : piece 342 346 = 36206 :=
  piece_both (by decide) (by decide) maskProof346.down maskProof4.down overlap346.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def overlap347 : PLift (bitCount (Nat.land mask347 mask5) = 35518) :=
  ⟨by decide +kernel⟩

theorem part65_347 : piece 342 347 = 35518 :=
  piece_both (by decide) (by decide) maskProof347.down maskProof5.down overlap347.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def overlap348 : PLift (bitCount (Nat.land mask348 mask6) = 35537) :=
  ⟨by decide +kernel⟩

theorem part65_348 : piece 342 348 = 35537 :=
  piece_both (by decide) (by decide) maskProof348.down maskProof6.down overlap348.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def overlap349 : PLift (bitCount (Nat.land mask349 mask7) = 35036) :=
  ⟨by decide +kernel⟩

theorem part65_349 : piece 342 349 = 35036 :=
  piece_both (by decide) (by decide) maskProof349.down maskProof7.down overlap349.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def overlap350 : PLift (bitCount (Nat.land mask350 mask8) = 34737) :=
  ⟨by decide +kernel⟩

theorem part65_350 : piece 342 350 = 34737 :=
  piece_both (by decide) (by decide) maskProof350.down maskProof8.down overlap350.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def overlap351 : PLift (bitCount (Nat.land mask351 mask9) = 34494) :=
  ⟨by decide +kernel⟩

theorem part65_351 : piece 342 351 = 34494 :=
  piece_both (by decide) (by decide) maskProof351.down maskProof9.down overlap351.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def overlap352 : PLift (bitCount (Nat.land mask352 mask10) = 34254) :=
  ⟨by decide +kernel⟩

theorem part65_352 : piece 342 352 = 34254 :=
  piece_both (by decide) (by decide) maskProof352.down maskProof10.down overlap352.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def overlap353 : PLift (bitCount (Nat.land mask353 mask11) = 33988) :=
  ⟨by decide +kernel⟩

theorem part65_353 : piece 342 353 = 33988 :=
  piece_both (by decide) (by decide) maskProof353.down maskProof11.down overlap353.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def overlap354 : PLift (bitCount (Nat.land mask354 mask12) = 34107) :=
  ⟨by decide +kernel⟩

theorem part65_354 : piece 342 354 = 34107 :=
  piece_both (by decide) (by decide) maskProof354.down maskProof12.down overlap354.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def overlap355 : PLift (bitCount (Nat.land mask355 mask13) = 33847) :=
  ⟨by decide +kernel⟩

theorem part65_355 : piece 342 355 = 33847 :=
  piece_both (by decide) (by decide) maskProof355.down maskProof13.down overlap355.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def overlap356 : PLift (bitCount (Nat.land mask356 mask14) = 33810) :=
  ⟨by decide +kernel⟩

theorem part65_356 : piece 342 356 = 33810 :=
  piece_both (by decide) (by decide) maskProof356.down maskProof14.down overlap356.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def overlap357 : PLift (bitCount (Nat.land mask357 mask15) = 33576) :=
  ⟨by decide +kernel⟩

theorem part65_357 : piece 342 357 = 33576 :=
  piece_both (by decide) (by decide) maskProof357.down maskProof15.down overlap357.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def overlap358 : PLift (bitCount (Nat.land mask358 mask16) = 33335) :=
  ⟨by decide +kernel⟩

theorem part65_358 : piece 342 358 = 33335 :=
  piece_both (by decide) (by decide) maskProof358.down maskProof16.down overlap358.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def overlap359 : PLift (bitCount (Nat.land mask359 mask17) = 33126) :=
  ⟨by decide +kernel⟩

theorem part65_359 : piece 342 359 = 33126 :=
  piece_both (by decide) (by decide) maskProof359.down maskProof17.down overlap359.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof360 : PLift (checked 360 mask18 mask0 = 556970057208) :=
  ⟨by decide +kernel⟩


theorem part65_360 : piece 342 360 = 33198 :=
  piece_left (by decide) (by decide) maskProof18.down (checked_decode (c := 33198) (d := 40440) (by decide) countProof360.down).1

theorem part66_360 : piece 360 360 = 40440 :=
  piece_left (by decide) (by decide) maskProof0.down (checked_decode (c := 33198) (d := 40440) (by decide) countProof360.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof361 : PLift (checked 361 mask19 mask1 = 554755461068) :=
  ⟨by decide +kernel⟩


theorem part65_361 : piece 342 361 = 33066 :=
  piece_left (by decide) (by decide) maskProof19.down (checked_decode (c := 33066) (d := 36812) (by decide) countProof361.down).1

theorem part66_361 : piece 360 361 = 36812 :=
  piece_left (by decide) (by decide) maskProof1.down (checked_decode (c := 33066) (d := 36812) (by decide) countProof361.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof362 : PLift (checked 362 mask20 mask2 = 548145236498) :=
  ⟨by decide +kernel⟩


theorem part65_362 : piece 342 362 = 32672 :=
  piece_left (by decide) (by decide) maskProof20.down (checked_decode (c := 32672) (d := 35346) (by decide) countProof362.down).1

theorem part66_362 : piece 360 362 = 35346 :=
  piece_left (by decide) (by decide) maskProof2.down (checked_decode (c := 32672) (d := 35346) (by decide) countProof362.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof363 : PLift (checked 363 mask21 mask3 = 550645041207) :=
  ⟨by decide +kernel⟩


theorem part65_363 : piece 342 363 = 32821 :=
  piece_left (by decide) (by decide) maskProof21.down (checked_decode (c := 32821) (d := 34871) (by decide) countProof363.down).1

theorem part66_363 : piece 360 363 = 34871 :=
  piece_left (by decide) (by decide) maskProof3.down (checked_decode (c := 32821) (d := 34871) (by decide) countProof363.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof364 : PLift (checked 364 mask22 mask4 = 545829979315) :=
  ⟨by decide +kernel⟩


theorem part65_364 : piece 342 364 = 32534 :=
  piece_left (by decide) (by decide) maskProof22.down (checked_decode (c := 32534) (d := 33971) (by decide) countProof364.down).1

theorem part66_364 : piece 360 364 = 33971 :=
  piece_left (by decide) (by decide) maskProof4.down (checked_decode (c := 32534) (d := 33971) (by decide) countProof364.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof365 : PLift (checked 365 mask23 mask5 = 543732826951) :=
  ⟨by decide +kernel⟩


theorem part65_365 : piece 342 365 = 32409 :=
  piece_left (by decide) (by decide) maskProof23.down (checked_decode (c := 32409) (d := 33607) (by decide) countProof365.down).1

theorem part66_365 : piece 360 365 = 33607 :=
  piece_left (by decide) (by decide) maskProof5.down (checked_decode (c := 32409) (d := 33607) (by decide) countProof365.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof366 : PLift (checked 366 mask24 mask6 = 549688738426) :=
  ⟨by decide +kernel⟩


theorem part65_366 : piece 342 366 = 32764 :=
  piece_left (by decide) (by decide) maskProof24.down (checked_decode (c := 32764) (d := 33402) (by decide) countProof366.down).1

theorem part66_366 : piece 360 366 = 33402 :=
  piece_left (by decide) (by decide) maskProof6.down (checked_decode (c := 32764) (d := 33402) (by decide) countProof366.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof367 : PLift (checked 367 mask25 mask7 = 545024672104) :=
  ⟨by decide +kernel⟩


theorem part65_367 : piece 342 367 = 32486 :=
  piece_left (by decide) (by decide) maskProof25.down (checked_decode (c := 32486) (d := 33128) (by decide) countProof367.down).1

theorem part66_367 : piece 360 367 = 33128 :=
  piece_left (by decide) (by decide) maskProof7.down (checked_decode (c := 32486) (d := 33128) (by decide) countProof367.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof368 : PLift (checked 368 mask26 mask8 = 544991117166) :=
  ⟨by decide +kernel⟩


theorem part65_368 : piece 342 368 = 32484 :=
  piece_left (by decide) (by decide) maskProof26.down (checked_decode (c := 32484) (d := 32622) (by decide) countProof368.down).1

theorem part66_368 : piece 360 368 = 32622 :=
  piece_left (by decide) (by decide) maskProof8.down (checked_decode (c := 32484) (d := 32622) (by decide) countProof368.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof369 : PLift (checked 369 mask27 mask9 = 548950540099) :=
  ⟨by decide +kernel⟩


theorem part65_369 : piece 342 369 = 32720 :=
  piece_left (by decide) (by decide) maskProof27.down (checked_decode (c := 32720) (d := 32579) (by decide) countProof369.down).1

theorem part66_369 : piece 360 369 = 32579 :=
  piece_left (by decide) (by decide) maskProof9.down (checked_decode (c := 32720) (d := 32579) (by decide) countProof369.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof370 : PLift (checked 370 mask28 mask10 = 542306762329) :=
  ⟨by decide +kernel⟩


theorem part65_370 : piece 342 370 = 32324 :=
  piece_left (by decide) (by decide) maskProof28.down (checked_decode (c := 32324) (d := 32345) (by decide) countProof370.down).1

theorem part66_370 : piece 360 370 = 32345 :=
  piece_left (by decide) (by decide) maskProof10.down (checked_decode (c := 32324) (d := 32345) (by decide) countProof370.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof371 : PLift (checked 371 mask29 mask11 = 541920886177) :=
  ⟨by decide +kernel⟩


theorem part65_371 : piece 342 371 = 32301 :=
  piece_left (by decide) (by decide) maskProof29.down (checked_decode (c := 32301) (d := 32161) (by decide) countProof371.down).1

theorem part66_371 : piece 360 371 = 32161 :=
  piece_left (by decide) (by decide) maskProof11.down (checked_decode (c := 32301) (d := 32161) (by decide) countProof371.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof372 : PLift (checked 372 mask30 mask12 = 540310273494) :=
  ⟨by decide +kernel⟩


theorem part65_372 : piece 342 372 = 32205 :=
  piece_left (by decide) (by decide) maskProof30.down (checked_decode (c := 32205) (d := 32214) (by decide) countProof372.down).1

theorem part66_372 : piece 360 372 = 32214 :=
  piece_left (by decide) (by decide) maskProof12.down (checked_decode (c := 32205) (d := 32214) (by decide) countProof372.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof373 : PLift (checked 373 mask31 mask13 = 538884209825) :=
  ⟨by decide +kernel⟩


theorem part65_373 : piece 342 373 = 32120 :=
  piece_left (by decide) (by decide) maskProof31.down (checked_decode (c := 32120) (d := 31905) (by decide) countProof373.down).1

theorem part66_373 : piece 360 373 = 31905 :=
  piece_left (by decide) (by decide) maskProof13.down (checked_decode (c := 32120) (d := 31905) (by decide) countProof373.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof374 : PLift (checked 374 mask32 mask14 = 536787057539) :=
  ⟨by decide +kernel⟩


theorem part65_374 : piece 342 374 = 31995 :=
  piece_left (by decide) (by decide) maskProof32.down (checked_decode (c := 31995) (d := 31619) (by decide) countProof374.down).1

theorem part66_374 : piece 360 374 = 31619 :=
  piece_left (by decide) (by decide) maskProof14.down (checked_decode (c := 31995) (d := 31619) (by decide) countProof374.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof375 : PLift (checked 375 mask33 mask15 = 538716437326) :=
  ⟨by decide +kernel⟩


theorem part65_375 : piece 342 375 = 32110 :=
  piece_left (by decide) (by decide) maskProof33.down (checked_decode (c := 32110) (d := 31566) (by decide) countProof375.down).1

theorem part66_375 : piece 360 375 = 31566 :=
  piece_left (by decide) (by decide) maskProof15.down (checked_decode (c := 32110) (d := 31566) (by decide) countProof375.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof376 : PLift (checked 376 mask34 mask16 = 537860799373) :=
  ⟨by decide +kernel⟩


theorem part65_376 : piece 342 376 = 32059 :=
  piece_left (by decide) (by decide) maskProof34.down (checked_decode (c := 32059) (d := 31629) (by decide) countProof376.down).1

theorem part66_376 : piece 360 376 = 31629 :=
  piece_left (by decide) (by decide) maskProof16.down (checked_decode (c := 32059) (d := 31629) (by decide) countProof376.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof377 : PLift (checked 377 mask35 mask17 = 535579097723) :=
  ⟨by decide +kernel⟩


theorem part65_377 : piece 342 377 = 31923 :=
  piece_left (by decide) (by decide) maskProof35.down (checked_decode (c := 31923) (d := 31355) (by decide) countProof377.down).1

theorem part66_377 : piece 360 377 = 31355 :=
  piece_left (by decide) (by decide) maskProof17.down (checked_decode (c := 31923) (d := 31355) (by decide) countProof377.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof378 : PLift (checked 378 mask36 mask18 = 531854555693) :=
  ⟨by decide +kernel⟩


theorem part65_378 : piece 342 378 = 31701 :=
  piece_left (by decide) (by decide) maskProof36.down (checked_decode (c := 31701) (d := 31277) (by decide) countProof378.down).1

theorem part66_378 : piece 360 378 = 31277 :=
  piece_left (by decide) (by decide) maskProof18.down (checked_decode (c := 31701) (d := 31277) (by decide) countProof378.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof379 : PLift (checked 379 mask37 mask19 = 534673128053) :=
  ⟨by decide +kernel⟩


theorem part65_379 : piece 342 379 = 31869 :=
  piece_left (by decide) (by decide) maskProof37.down (checked_decode (c := 31869) (d := 31349) (by decide) countProof379.down).1

theorem part66_379 : piece 360 379 = 31349 :=
  piece_left (by decide) (by decide) maskProof19.down (checked_decode (c := 31869) (d := 31349) (by decide) countProof379.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof380 : PLift (checked 380 mask38 mask20 = 531938441551) :=
  ⟨by decide +kernel⟩


theorem part65_380 : piece 342 380 = 31706 :=
  piece_left (by decide) (by decide) maskProof38.down (checked_decode (c := 31706) (d := 31055) (by decide) countProof380.down).1

theorem part66_380 : piece 360 380 = 31055 :=
  piece_left (by decide) (by decide) maskProof20.down (checked_decode (c := 31706) (d := 31055) (by decide) countProof380.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof381 : PLift (checked 381 mask39 mask21 = 534589241401) :=
  ⟨by decide +kernel⟩


theorem part65_381 : piece 342 381 = 31864 :=
  piece_left (by decide) (by decide) maskProof39.down (checked_decode (c := 31864) (d := 30777) (by decide) countProof381.down).1

theorem part66_381 : piece 360 381 = 30777 :=
  piece_left (by decide) (by decide) maskProof21.down (checked_decode (c := 31864) (d := 30777) (by decide) countProof381.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof382 : PLift (checked 382 mask40 mask22 = 529790957750) :=
  ⟨by decide +kernel⟩


theorem part65_382 : piece 342 382 = 31578 :=
  piece_left (by decide) (by decide) maskProof40.down (checked_decode (c := 31578) (d := 30902) (by decide) countProof382.down).1

theorem part66_382 : piece 360 382 = 30902 :=
  piece_left (by decide) (by decide) maskProof22.down (checked_decode (c := 31578) (d := 30902) (by decide) countProof382.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof383 : PLift (checked 383 mask41 mask23 = 528348116979) :=
  ⟨by decide +kernel⟩


theorem part65_383 : piece 342 383 = 31492 :=
  piece_left (by decide) (by decide) maskProof41.down (checked_decode (c := 31492) (d := 30707) (by decide) countProof383.down).1

theorem part66_383 : piece 360 383 = 30707 :=
  piece_left (by decide) (by decide) maskProof23.down (checked_decode (c := 31492) (d := 30707) (by decide) countProof383.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof384 : PLift (checked 384 mask42 mask24 = 529858066578) :=
  ⟨by decide +kernel⟩


theorem part65_384 : piece 342 384 = 31582 :=
  piece_left (by decide) (by decide) maskProof42.down (checked_decode (c := 31582) (d := 30866) (by decide) countProof384.down).1

theorem part66_384 : piece 360 384 = 30866 :=
  piece_left (by decide) (by decide) maskProof24.down (checked_decode (c := 31582) (d := 30866) (by decide) countProof384.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof385 : PLift (checked 385 mask43 mask25 = 527140157239) :=
  ⟨by decide +kernel⟩


theorem part65_385 : piece 342 385 = 31420 :=
  piece_left (by decide) (by decide) maskProof43.down (checked_decode (c := 31420) (d := 30519) (by decide) countProof385.down).1

theorem part66_385 : piece 360 385 = 30519 :=
  piece_left (by decide) (by decide) maskProof25.down (checked_decode (c := 31420) (d := 30519) (by decide) countProof385.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof386 : PLift (checked 386 mask44 mask26 = 531686782826) :=
  ⟨by decide +kernel⟩


theorem part65_386 : piece 342 386 = 31691 :=
  piece_left (by decide) (by decide) maskProof44.down (checked_decode (c := 31691) (d := 30570) (by decide) countProof386.down).1

theorem part66_386 : piece 360 386 = 30570 :=
  piece_left (by decide) (by decide) maskProof26.down (checked_decode (c := 31691) (d := 30570) (by decide) countProof386.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof387 : PLift (checked 387 mask45 mask27 = 528331339792) :=
  ⟨by decide +kernel⟩


theorem part65_387 : piece 342 387 = 31491 :=
  piece_left (by decide) (by decide) maskProof45.down (checked_decode (c := 31491) (d := 30736) (by decide) countProof387.down).1

theorem part66_387 : piece 360 387 = 30736 :=
  piece_left (by decide) (by decide) maskProof27.down (checked_decode (c := 31491) (d := 30736) (by decide) countProof387.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof388 : PLift (checked 388 mask46 mask28 = 529757402806) :=
  ⟨by decide +kernel⟩


theorem part65_388 : piece 342 388 = 31576 :=
  piece_left (by decide) (by decide) maskProof46.down (checked_decode (c := 31576) (d := 30390) (by decide) countProof388.down).1

theorem part66_388 : piece 360 388 = 30390 :=
  piece_left (by decide) (by decide) maskProof28.down (checked_decode (c := 31576) (d := 30390) (by decide) countProof388.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof389 : PLift (checked 389 mask47 mask29 = 526720726549) :=
  ⟨by decide +kernel⟩


theorem part65_389 : piece 342 389 = 31395 :=
  piece_left (by decide) (by decide) maskProof47.down (checked_decode (c := 31395) (d := 30229) (by decide) countProof389.down).1

theorem part66_389 : piece 360 389 = 30229 :=
  piece_left (by decide) (by decide) maskProof29.down (checked_decode (c := 31395) (d := 30229) (by decide) countProof389.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof390 : PLift (checked 390 mask48 mask30 = 526334850636) :=
  ⟨by decide +kernel⟩


theorem part65_390 : piece 342 390 = 31372 :=
  piece_left (by decide) (by decide) maskProof48.down (checked_decode (c := 31372) (d := 30284) (by decide) countProof390.down).1

theorem part66_390 : piece 360 390 = 30284 :=
  piece_left (by decide) (by decide) maskProof30.down (checked_decode (c := 31372) (d := 30284) (by decide) countProof390.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof391 : PLift (checked 391 mask49 mask31 = 521435903445) :=
  ⟨by decide +kernel⟩


theorem part65_391 : piece 342 391 = 31080 :=
  piece_left (by decide) (by decide) maskProof49.down (checked_decode (c := 31080) (d := 30165) (by decide) countProof391.down).1

theorem part66_391 : piece 360 391 = 30165 :=
  piece_left (by decide) (by decide) maskProof31.down (checked_decode (c := 31080) (d := 30165) (by decide) countProof391.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof392 : PLift (checked 392 mask50 mask32 = 526838167114) :=
  ⟨by decide +kernel⟩


theorem part65_392 : piece 342 392 = 31402 :=
  piece_left (by decide) (by decide) maskProof50.down (checked_decode (c := 31402) (d := 30282) (by decide) countProof392.down).1

theorem part66_392 : piece 360 392 = 30282 :=
  piece_left (by decide) (by decide) maskProof32.down (checked_decode (c := 31402) (d := 30282) (by decide) countProof392.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof393 : PLift (checked 393 mask51 mask33 = 523986040180) :=
  ⟨by decide +kernel⟩


theorem part65_393 : piece 342 393 = 31232 :=
  piece_left (by decide) (by decide) maskProof51.down (checked_decode (c := 31232) (d := 30068) (by decide) countProof393.down).1

theorem part66_393 : piece 360 393 = 30068 :=
  piece_left (by decide) (by decide) maskProof33.down (checked_decode (c := 31232) (d := 30068) (by decide) countProof393.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof394 : PLift (checked 394 mask52 mask34 = 522274764065) :=
  ⟨by decide +kernel⟩


theorem part65_394 : piece 342 394 = 31130 :=
  piece_left (by decide) (by decide) maskProof52.down (checked_decode (c := 31130) (d := 29985) (by decide) countProof394.down).1

theorem part66_394 : piece 360 394 = 29985 :=
  piece_left (by decide) (by decide) maskProof34.down (checked_decode (c := 31130) (d := 29985) (by decide) countProof394.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof395 : PLift (checked 395 mask53 mask35 = 522056660325) :=
  ⟨by decide +kernel⟩


theorem part65_395 : piece 342 395 = 31117 :=
  piece_left (by decide) (by decide) maskProof53.down (checked_decode (c := 31117) (d := 30053) (by decide) countProof395.down).1

theorem part66_395 : piece 360 395 = 30053 :=
  piece_left (by decide) (by decide) maskProof35.down (checked_decode (c := 31117) (d := 30053) (by decide) countProof395.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof396 : PLift (checked 396 mask54 mask36 = 521687561573) :=
  ⟨by decide +kernel⟩


theorem part65_396 : piece 342 396 = 31095 :=
  piece_left (by decide) (by decide) maskProof54.down (checked_decode (c := 31095) (d := 30053) (by decide) countProof396.down).1

theorem part66_396 : piece 360 396 = 30053 :=
  piece_left (by decide) (by decide) maskProof36.down (checked_decode (c := 31095) (d := 30053) (by decide) countProof396.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof397 : PLift (checked 397 mask55 mask37 = 520529933719) :=
  ⟨by decide +kernel⟩


theorem part65_397 : piece 342 397 = 31026 :=
  piece_left (by decide) (by decide) maskProof55.down (checked_decode (c := 31026) (d := 30103) (by decide) countProof397.down).1

theorem part66_397 : piece 360 397 = 30103 :=
  piece_left (by decide) (by decide) maskProof37.down (checked_decode (c := 31026) (d := 30103) (by decide) countProof397.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof398 : PLift (checked 398 mask56 mask38 = 523482723405) :=
  ⟨by decide +kernel⟩


theorem part65_398 : piece 342 398 = 31202 :=
  piece_left (by decide) (by decide) maskProof56.down (checked_decode (c := 31202) (d := 29773) (by decide) countProof398.down).1

theorem part66_398 : piece 360 398 = 29773 :=
  piece_left (by decide) (by decide) maskProof38.down (checked_decode (c := 31202) (d := 29773) (by decide) countProof398.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof399 : PLift (checked 399 mask57 mask39 = 521805001826) :=
  ⟨by decide +kernel⟩


theorem part65_399 : piece 342 399 = 31102 :=
  piece_left (by decide) (by decide) maskProof57.down (checked_decode (c := 31102) (d := 29794) (by decide) countProof399.down).1

theorem part66_399 : piece 360 399 = 29794 :=
  piece_left (by decide) (by decide) maskProof39.down (checked_decode (c := 31102) (d := 29794) (by decide) countProof399.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof400 : PLift (checked 400 mask58 mask40 = 519556854715) :=
  ⟨by decide +kernel⟩


theorem part65_400 : piece 342 400 = 30968 :=
  piece_left (by decide) (by decide) maskProof58.down (checked_decode (c := 30968) (d := 29627) (by decide) countProof400.down).1

theorem part66_400 : piece 360 400 = 29627 :=
  piece_left (by decide) (by decide) maskProof40.down (checked_decode (c := 30968) (d := 29627) (by decide) countProof400.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof401 : PLift (checked 401 mask59 mask41 = 516520178769) :=
  ⟨by decide +kernel⟩


theorem part65_401 : piece 342 401 = 30787 :=
  piece_left (by decide) (by decide) maskProof59.down (checked_decode (c := 30787) (d := 29777) (by decide) countProof401.down).1

theorem part66_401 : piece 360 401 = 29777 :=
  piece_left (by decide) (by decide) maskProof41.down (checked_decode (c := 30787) (d := 29777) (by decide) countProof401.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof402 : PLift (checked 402 mask60 mask42 = 520731259912) :=
  ⟨by decide +kernel⟩


theorem part65_402 : piece 342 402 = 31038 :=
  piece_left (by decide) (by decide) maskProof60.down (checked_decode (c := 31038) (d := 29704) (by decide) countProof402.down).1

theorem part66_402 : piece 360 402 = 29704 :=
  piece_left (by decide) (by decide) maskProof42.down (checked_decode (c := 31038) (d := 29704) (by decide) countProof402.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof403 : PLift (checked 403 mask61 mask43 = 516234966122) :=
  ⟨by decide +kernel⟩


theorem part65_403 : piece 342 403 = 30770 :=
  piece_left (by decide) (by decide) maskProof61.down (checked_decode (c := 30770) (d := 29802) (by decide) countProof403.down).1

theorem part66_403 : piece 360 403 = 29802 :=
  piece_left (by decide) (by decide) maskProof43.down (checked_decode (c := 30770) (d := 29802) (by decide) countProof403.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof404 : PLift (checked 404 mask62 mask44 = 517744915424) :=
  ⟨by decide +kernel⟩


theorem part65_404 : piece 342 404 = 30860 :=
  piece_left (by decide) (by decide) maskProof62.down (checked_decode (c := 30860) (d := 29664) (by decide) countProof404.down).1

theorem part66_404 : piece 360 404 = 29664 :=
  piece_left (by decide) (by decide) maskProof44.down (checked_decode (c := 30860) (d := 29664) (by decide) countProof404.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof405 : PLift (checked 405 mask63 mask45 = 516755059833) :=
  ⟨by decide +kernel⟩


theorem part65_405 : piece 342 405 = 30801 :=
  piece_left (by decide) (by decide) maskProof63.down (checked_decode (c := 30801) (d := 29817) (by decide) countProof405.down).1

theorem part66_405 : piece 360 405 = 29817 :=
  piece_left (by decide) (by decide) maskProof45.down (checked_decode (c := 30801) (d := 29817) (by decide) countProof405.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof406 : PLift (checked 406 mask64 mask46 = 516922831896) :=
  ⟨by decide +kernel⟩


theorem part65_406 : piece 342 406 = 30811 :=
  piece_left (by decide) (by decide) maskProof64.down (checked_decode (c := 30811) (d := 29720) (by decide) countProof406.down).1

theorem part66_406 : piece 360 406 = 29720 :=
  piece_left (by decide) (by decide) maskProof46.down (checked_decode (c := 30811) (d := 29720) (by decide) countProof406.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof407 : PLift (checked 407 mask65 mask47 = 514976674690) :=
  ⟨by decide +kernel⟩


theorem part65_407 : piece 342 407 = 30695 :=
  piece_left (by decide) (by decide) maskProof65.down (checked_decode (c := 30695) (d := 29570) (by decide) countProof407.down).1

theorem part66_407 : piece 360 407 = 29570 :=
  piece_left (by decide) (by decide) maskProof47.down (checked_decode (c := 30695) (d := 29570) (by decide) countProof407.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof408 : PLift (checked 408 mask66 mask48 = 518466335574) :=
  ⟨by decide +kernel⟩


theorem part65_408 : piece 342 408 = 30903 :=
  piece_left (by decide) (by decide) maskProof66.down (checked_decode (c := 30903) (d := 29526) (by decide) countProof408.down).1

theorem part66_408 : piece 360 408 = 29526 :=
  piece_left (by decide) (by decide) maskProof48.down (checked_decode (c := 30903) (d := 29526) (by decide) countProof408.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof409 : PLift (checked 409 mask67 mask49 = 514574021381) :=
  ⟨by decide +kernel⟩


theorem part65_409 : piece 342 409 = 30671 :=
  piece_left (by decide) (by decide) maskProof67.down (checked_decode (c := 30671) (d := 29445) (by decide) countProof409.down).1

theorem part66_409 : piece 360 409 = 29445 :=
  piece_left (by decide) (by decide) maskProof49.down (checked_decode (c := 30671) (d := 29445) (by decide) countProof409.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof410 : PLift (checked 410 mask68 mask50 = 515379327723) :=
  ⟨by decide +kernel⟩


theorem part65_410 : piece 342 410 = 30719 :=
  piece_left (by decide) (by decide) maskProof68.down (checked_decode (c := 30719) (d := 29419) (by decide) countProof410.down).1

theorem part66_410 : piece 360 410 = 29419 :=
  piece_left (by decide) (by decide) maskProof50.down (checked_decode (c := 30719) (d := 29419) (by decide) countProof410.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof411 : PLift (checked 411 mask69 mask51 = 516620841647) :=
  ⟨by decide +kernel⟩


theorem part65_411 : piece 342 411 = 30793 :=
  piece_left (by decide) (by decide) maskProof69.down (checked_decode (c := 30793) (d := 29359) (by decide) countProof411.down).1

theorem part66_411 : piece 360 411 = 29359 :=
  piece_left (by decide) (by decide) maskProof51.down (checked_decode (c := 30793) (d := 29359) (by decide) countProof411.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof412 : PLift (checked 412 mask70 mask52 = 512158102326) :=
  ⟨by decide +kernel⟩


theorem part65_412 : piece 342 412 = 30527 :=
  piece_left (by decide) (by decide) maskProof70.down (checked_decode (c := 30527) (d := 29494) (by decide) countProof412.down).1

theorem part66_412 : piece 360 412 = 29494 :=
  piece_left (by decide) (by decide) maskProof52.down (checked_decode (c := 30527) (d := 29494) (by decide) countProof412.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof413 : PLift (checked 413 mask71 mask53 = 513802269317) :=
  ⟨by decide +kernel⟩


theorem part65_413 : piece 342 413 = 30625 :=
  piece_left (by decide) (by decide) maskProof71.down (checked_decode (c := 30625) (d := 29317) (by decide) countProof413.down).1

theorem part66_413 : piece 360 413 = 29317 :=
  piece_left (by decide) (by decide) maskProof53.down (checked_decode (c := 30625) (d := 29317) (by decide) countProof413.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof414 : PLift (checked 414 mask72 mask54 = 511000474034) :=
  ⟨by decide +kernel⟩


theorem part65_414 : piece 342 414 = 30458 :=
  piece_left (by decide) (by decide) maskProof72.down (checked_decode (c := 30458) (d := 29106) (by decide) countProof414.down).1

theorem part66_414 : piece 360 414 = 29106 :=
  piece_left (by decide) (by decide) maskProof54.down (checked_decode (c := 30458) (d := 29106) (by decide) countProof414.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof415 : PLift (checked 415 mask73 mask55 = 513617719909) :=
  ⟨by decide +kernel⟩


theorem part65_415 : piece 342 415 = 30614 :=
  piece_left (by decide) (by decide) maskProof73.down (checked_decode (c := 30614) (d := 29285) (by decide) countProof415.down).1

theorem part66_415 : piece 360 415 = 29285 :=
  piece_left (by decide) (by decide) maskProof55.down (checked_decode (c := 30614) (d := 29285) (by decide) countProof415.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof416 : PLift (checked 416 mask74 mask56 = 512174879326) :=
  ⟨by decide +kernel⟩


theorem part65_416 : piece 342 416 = 30528 :=
  piece_left (by decide) (by decide) maskProof74.down (checked_decode (c := 30528) (d := 29278) (by decide) countProof416.down).1

theorem part66_416 : piece 360 416 = 29278 :=
  piece_left (by decide) (by decide) maskProof56.down (checked_decode (c := 30528) (d := 29278) (by decide) countProof416.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof417 : PLift (checked 417 mask75 mask57 = 507796025806) :=
  ⟨by decide +kernel⟩


theorem part65_417 : piece 342 417 = 30267 :=
  piece_left (by decide) (by decide) maskProof75.down (checked_decode (c := 30267) (d := 29134) (by decide) countProof417.down).1

theorem part66_417 : piece 360 417 = 29134 :=
  piece_left (by decide) (by decide) maskProof57.down (checked_decode (c := 30267) (d := 29134) (by decide) countProof417.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof418 : PLift (checked 418 mask76 mask58 = 509003985321) :=
  ⟨by decide +kernel⟩


theorem part65_418 : piece 342 418 = 30339 :=
  piece_left (by decide) (by decide) maskProof76.down (checked_decode (c := 30339) (d := 29097) (by decide) countProof418.down).1

theorem part66_418 : piece 360 418 = 29097 :=
  piece_left (by decide) (by decide) maskProof58.down (checked_decode (c := 30339) (d := 29097) (by decide) countProof418.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof419 : PLift (checked 419 mask77 mask59 = 508634886363) :=
  ⟨by decide +kernel⟩


theorem part65_419 : piece 342 419 = 30317 :=
  piece_left (by decide) (by decide) maskProof77.down (checked_decode (c := 30317) (d := 28891) (by decide) countProof419.down).1

theorem part66_419 : piece 360 419 = 28891 :=
  piece_left (by decide) (by decide) maskProof59.down (checked_decode (c := 30317) (d := 28891) (by decide) countProof419.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof420 : PLift (checked 420 mask78 mask60 = 509977063917) :=
  ⟨by decide +kernel⟩


theorem part65_420 : piece 342 420 = 30397 :=
  piece_left (by decide) (by decide) maskProof78.down (checked_decode (c := 30397) (d := 29165) (by decide) countProof420.down).1

theorem part66_420 : piece 360 420 = 29165 :=
  piece_left (by decide) (by decide) maskProof60.down (checked_decode (c := 30397) (d := 29165) (by decide) countProof420.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof421 : PLift (checked 421 mask79 mask61 = 508651663696) :=
  ⟨by decide +kernel⟩


theorem part65_421 : piece 342 421 = 30318 :=
  piece_left (by decide) (by decide) maskProof79.down (checked_decode (c := 30318) (d := 29008) (by decide) countProof421.down).1

theorem part66_421 : piece 360 421 = 29008 :=
  piece_left (by decide) (by decide) maskProof61.down (checked_decode (c := 30318) (d := 29008) (by decide) countProof421.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof422 : PLift (checked 422 mask80 mask62 = 506034418073) :=
  ⟨by decide +kernel⟩


theorem part65_422 : piece 342 422 = 30162 :=
  piece_left (by decide) (by decide) maskProof80.down (checked_decode (c := 30162) (d := 29081) (by decide) countProof422.down).1

theorem part66_422 : piece 360 422 = 29081 :=
  piece_left (by decide) (by decide) maskProof62.down (checked_decode (c := 30162) (d := 29081) (by decide) countProof422.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof423 : PLift (checked 423 mask81 mask63 = 512309096809) :=
  ⟨by decide +kernel⟩


theorem part65_423 : piece 342 423 = 30536 :=
  piece_left (by decide) (by decide) maskProof81.down (checked_decode (c := 30536) (d := 29033) (by decide) countProof423.down).1

theorem part66_423 : piece 360 423 = 29033 :=
  piece_left (by decide) (by decide) maskProof63.down (checked_decode (c := 30536) (d := 29033) (by decide) countProof423.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof424 : PLift (checked 424 mask82 mask64 = 509658296879) :=
  ⟨by decide +kernel⟩


theorem part65_424 : piece 342 424 = 30378 :=
  piece_left (by decide) (by decide) maskProof82.down (checked_decode (c := 30378) (d := 29231) (by decide) countProof424.down).1

theorem part66_424 : piece 360 424 = 29231 :=
  piece_left (by decide) (by decide) maskProof64.down (checked_decode (c := 30378) (d := 29231) (by decide) countProof424.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof425 : PLift (checked 425 mask83 mask65 = 509943509077) :=
  ⟨by decide +kernel⟩


theorem part65_425 : piece 342 425 = 30395 :=
  piece_left (by decide) (by decide) maskProof83.down (checked_decode (c := 30395) (d := 28757) (by decide) countProof425.down).1

theorem part66_425 : piece 360 425 = 28757 :=
  piece_left (by decide) (by decide) maskProof65.down (checked_decode (c := 30395) (d := 28757) (by decide) countProof425.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof426 : PLift (checked 426 mask84 mask66 = 505363329291) :=
  ⟨by decide +kernel⟩


theorem part65_426 : piece 342 426 = 30122 :=
  piece_left (by decide) (by decide) maskProof84.down (checked_decode (c := 30122) (d := 28939) (by decide) countProof426.down).1

theorem part66_426 : piece 360 426 = 28939 :=
  piece_left (by decide) (by decide) maskProof66.down (checked_decode (c := 30122) (d := 28939) (by decide) countProof426.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof427 : PLift (checked 427 mask85 mask67 = 506084749500) :=
  ⟨by decide +kernel⟩


theorem part65_427 : piece 342 427 = 30165 :=
  piece_left (by decide) (by decide) maskProof85.down (checked_decode (c := 30165) (d := 28860) (by decide) countProof427.down).1

theorem part66_427 : piece 360 427 = 28860 :=
  piece_left (by decide) (by decide) maskProof67.down (checked_decode (c := 30165) (d := 28860) (by decide) countProof427.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof428 : PLift (checked 428 mask86 mask68 = 507846357038) :=
  ⟨by decide +kernel⟩


theorem part65_428 : piece 342 428 = 30270 :=
  piece_left (by decide) (by decide) maskProof86.down (checked_decode (c := 30270) (d := 28718) (by decide) countProof428.down).1

theorem part66_428 : piece 360 428 = 28718 :=
  piece_left (by decide) (by decide) maskProof68.down (checked_decode (c := 30270) (d := 28718) (by decide) countProof428.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof429 : PLift (checked 429 mask87 mask69 = 505749205277) :=
  ⟨by decide +kernel⟩


theorem part65_429 : piece 342 429 = 30145 :=
  piece_left (by decide) (by decide) maskProof87.down (checked_decode (c := 30145) (d := 28957) (by decide) countProof429.down).1

theorem part66_429 : piece 360 429 = 28957 :=
  piece_left (by decide) (by decide) maskProof69.down (checked_decode (c := 30145) (d := 28957) (by decide) countProof429.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof430 : PLift (checked 430 mask88 mask70 = 505413660727) :=
  ⟨by decide +kernel⟩


theorem part65_430 : piece 342 430 = 30125 :=
  piece_left (by decide) (by decide) maskProof88.down (checked_decode (c := 30125) (d := 28727) (by decide) countProof430.down).1

theorem part66_430 : piece 360 430 = 28727 :=
  piece_left (by decide) (by decide) maskProof70.down (checked_decode (c := 30125) (d := 28727) (by decide) countProof430.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof431 : PLift (checked 431 mask89 mask71 = 503383617722) :=
  ⟨by decide +kernel⟩


theorem part65_431 : piece 342 431 = 30004 :=
  piece_left (by decide) (by decide) maskProof89.down (checked_decode (c := 30004) (d := 28858) (by decide) countProof431.down).1

theorem part66_431 : piece 360 431 = 28858 :=
  piece_left (by decide) (by decide) maskProof71.down (checked_decode (c := 30004) (d := 28858) (by decide) countProof431.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof432 : PLift (checked 432 mask90 mask72 = 504574799947) :=
  ⟨by decide +kernel⟩


theorem part65_432 : piece 342 432 = 30075 :=
  piece_left (by decide) (by decide) maskProof90.down (checked_decode (c := 30075) (d := 28747) (by decide) countProof432.down).1

theorem part66_432 : piece 360 432 = 28747 :=
  piece_left (by decide) (by decide) maskProof72.down (checked_decode (c := 30075) (d := 28747) (by decide) countProof432.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof433 : PLift (checked 433 mask91 mask73 = 504960675864) :=
  ⟨by decide +kernel⟩


theorem part65_433 : piece 342 433 = 30098 :=
  piece_left (by decide) (by decide) maskProof91.down (checked_decode (c := 30098) (d := 28696) (by decide) countProof433.down).1

theorem part66_433 : piece 360 433 = 28696 :=
  piece_left (by decide) (by decide) maskProof73.down (checked_decode (c := 30098) (d := 28696) (by decide) countProof433.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof434 : PLift (checked 434 mask92 mask74 = 503316508589) :=
  ⟨by decide +kernel⟩


theorem part65_434 : piece 342 434 = 30000 :=
  piece_left (by decide) (by decide) maskProof92.down (checked_decode (c := 30000) (d := 28589) (by decide) countProof434.down).1

theorem part66_434 : piece 360 434 = 28589 :=
  piece_left (by decide) (by decide) maskProof74.down (checked_decode (c := 30000) (d := 28589) (by decide) countProof434.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof435 : PLift (checked 435 mask93 mask75 = 504272809968) :=
  ⟨by decide +kernel⟩


theorem part65_435 : piece 342 435 = 30057 :=
  piece_left (by decide) (by decide) maskProof93.down (checked_decode (c := 30057) (d := 28656) (by decide) countProof435.down).1

theorem part66_435 : piece 360 435 = 28656 :=
  piece_left (by decide) (by decide) maskProof75.down (checked_decode (c := 30057) (d := 28656) (by decide) countProof435.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof436 : PLift (checked 436 mask94 mask76 = 499088650217) :=
  ⟨by decide +kernel⟩


theorem part65_436 : piece 342 436 = 29748 :=
  piece_left (by decide) (by decide) maskProof94.down (checked_decode (c := 29748) (d := 28649) (by decide) countProof436.down).1

theorem part66_436 : piece 360 436 = 28649 :=
  piece_left (by decide) (by decide) maskProof76.down (checked_decode (c := 29748) (d := 28649) (by decide) countProof436.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof437 : PLift (checked 437 mask95 mask77 = 505329774517) :=
  ⟨by decide +kernel⟩


theorem part65_437 : piece 342 437 = 30120 :=
  piece_left (by decide) (by decide) maskProof95.down (checked_decode (c := 30120) (d := 28597) (by decide) countProof437.down).1

theorem part66_437 : piece 360 437 = 28597 :=
  piece_left (by decide) (by decide) maskProof77.down (checked_decode (c := 30120) (d := 28597) (by decide) countProof437.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof438 : PLift (checked 438 mask96 mask78 = 498937655256) :=
  ⟨by decide +kernel⟩


theorem part65_438 : piece 342 438 = 29739 :=
  piece_left (by decide) (by decide) maskProof96.down (checked_decode (c := 29739) (d := 28632) (by decide) countProof438.down).1

theorem part66_438 : piece 360 438 = 28632 :=
  piece_left (by decide) (by decide) maskProof78.down (checked_decode (c := 29739) (d := 28632) (by decide) countProof438.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof439 : PLift (checked 439 mask97 mask79 = 502645420051) :=
  ⟨by decide +kernel⟩


theorem part65_439 : piece 342 439 = 29960 :=
  piece_left (by decide) (by decide) maskProof97.down (checked_decode (c := 29960) (d := 28691) (by decide) countProof439.down).1

theorem part66_439 : piece 360 439 = 28691 :=
  piece_left (by decide) (by decide) maskProof79.down (checked_decode (c := 29960) (d := 28691) (by decide) countProof439.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof440 : PLift (checked 440 mask98 mask80 = 500414050283) :=
  ⟨by decide +kernel⟩


theorem part65_440 : piece 342 440 = 29827 :=
  piece_left (by decide) (by decide) maskProof98.down (checked_decode (c := 29827) (d := 28651) (by decide) countProof440.down).1

theorem part66_440 : piece 360 440 = 28651 :=
  piece_left (by decide) (by decide) maskProof80.down (checked_decode (c := 29827) (d := 28651) (by decide) countProof440.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof441 : PLift (checked 441 mask99 mask81 = 502829969192) :=
  ⟨by decide +kernel⟩


theorem part65_441 : piece 342 441 = 29971 :=
  piece_left (by decide) (by decide) maskProof99.down (checked_decode (c := 29971) (d := 28456) (by decide) countProof441.down).1

theorem part66_441 : piece 360 441 = 28456 :=
  piece_left (by decide) (by decide) maskProof81.down (checked_decode (c := 29971) (d := 28456) (by decide) countProof441.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof442 : PLift (checked 442 mask100 mask82 = 500112060178) :=
  ⟨by decide +kernel⟩


theorem part65_442 : piece 342 442 = 29809 :=
  piece_left (by decide) (by decide) maskProof100.down (checked_decode (c := 29809) (d := 28434) (by decide) countProof442.down).1

theorem part66_442 : piece 360 442 = 28434 :=
  piece_left (by decide) (by decide) maskProof82.down (checked_decode (c := 29809) (d := 28434) (by decide) countProof442.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof443 : PLift (checked 443 mask101 mask83 = 506336407388) :=
  ⟨by decide +kernel⟩


theorem part65_443 : piece 342 443 = 30180 :=
  piece_left (by decide) (by decide) maskProof101.down (checked_decode (c := 30180) (d := 28508) (by decide) countProof443.down).1

theorem part66_443 : piece 360 443 = 28508 :=
  piece_left (by decide) (by decide) maskProof83.down (checked_decode (c := 30180) (d := 28508) (by decide) countProof443.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof444 : PLift (checked 444 mask102 mask84 = 503735939004) :=
  ⟨by decide +kernel⟩


theorem part65_444 : piece 342 444 = 30025 :=
  piece_left (by decide) (by decide) maskProof102.down (checked_decode (c := 30025) (d := 28604) (by decide) countProof444.down).1

theorem part66_444 : piece 360 444 = 28604 :=
  piece_left (by decide) (by decide) maskProof84.down (checked_decode (c := 30025) (d := 28604) (by decide) countProof444.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof445 : PLift (checked 445 mask103 mask85 = 501907222430) :=
  ⟨by decide +kernel⟩


theorem part65_445 : piece 342 445 = 29916 :=
  piece_left (by decide) (by decide) maskProof103.down (checked_decode (c := 29916) (d := 28574) (by decide) countProof445.down).1

theorem part66_445 : piece 360 445 = 28574 :=
  piece_left (by decide) (by decide) maskProof85.down (checked_decode (c := 29916) (d := 28574) (by decide) countProof445.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof446 : PLift (checked 446 mask104 mask86 = 501554900772) :=
  ⟨by decide +kernel⟩


theorem part65_446 : piece 342 446 = 29895 :=
  piece_left (by decide) (by decide) maskProof104.down (checked_decode (c := 29895) (d := 28452) (by decide) countProof446.down).1

theorem part66_446 : piece 360 446 = 28452 :=
  piece_left (by decide) (by decide) maskProof86.down (checked_decode (c := 29895) (d := 28452) (by decide) countProof446.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof447 : PLift (checked 447 mask105 mask87 = 497931022195) :=
  ⟨by decide +kernel⟩


theorem part65_447 : piece 342 447 = 29679 :=
  piece_left (by decide) (by decide) maskProof105.down (checked_decode (c := 29679) (d := 28531) (by decide) countProof447.down).1

theorem part66_447 : piece 360 447 = 28531 :=
  piece_left (by decide) (by decide) maskProof87.down (checked_decode (c := 29679) (d := 28531) (by decide) countProof447.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof448 : PLift (checked 448 mask106 mask88 = 501034807025) :=
  ⟨by decide +kernel⟩


theorem part65_448 : piece 342 448 = 29864 :=
  piece_left (by decide) (by decide) maskProof106.down (checked_decode (c := 29864) (d := 28401) (by decide) countProof448.down).1

theorem part66_448 : piece 360 448 = 28401 :=
  piece_left (by decide) (by decide) maskProof88.down (checked_decode (c := 29864) (d := 28401) (by decide) countProof448.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof449 : PLift (checked 449 mask107 mask89 = 496068750936) :=
  ⟨by decide +kernel⟩


theorem part65_449 : piece 342 449 = 29568 :=
  piece_left (by decide) (by decide) maskProof107.down (checked_decode (c := 29568) (d := 28248) (by decide) countProof449.down).1

theorem part66_449 : piece 360 449 = 28248 :=
  piece_left (by decide) (by decide) maskProof89.down (checked_decode (c := 29568) (d := 28248) (by decide) countProof449.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof450 : PLift (checked 450 mask108 mask90 = 503467503566) :=
  ⟨by decide +kernel⟩


theorem part65_450 : piece 342 450 = 30009 :=
  piece_left (by decide) (by decide) maskProof108.down (checked_decode (c := 30009) (d := 28622) (by decide) countProof450.down).1

theorem part66_450 : piece 360 450 = 28622 :=
  piece_left (by decide) (by decide) maskProof90.down (checked_decode (c := 30009) (d := 28622) (by decide) countProof450.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof451 : PLift (checked 451 mask109 mask91 = 497327042298) :=
  ⟨by decide +kernel⟩


theorem part65_451 : piece 342 451 = 29643 :=
  piece_left (by decide) (by decide) maskProof109.down (checked_decode (c := 29643) (d := 28410) (by decide) countProof451.down).1

theorem part66_451 : piece 360 451 = 28410 :=
  piece_left (by decide) (by decide) maskProof91.down (checked_decode (c := 29643) (d := 28410) (by decide) countProof451.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof452 : PLift (checked 452 mask110 mask92 = 501353573863) :=
  ⟨by decide +kernel⟩


theorem part65_452 : piece 342 452 = 29883 :=
  piece_left (by decide) (by decide) maskProof110.down (checked_decode (c := 29883) (d := 28135) (by decide) countProof452.down).1

theorem part66_452 : piece 360 452 = 28135 :=
  piece_left (by decide) (by decide) maskProof92.down (checked_decode (c := 29883) (d := 28135) (by decide) countProof452.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof453 : PLift (checked 453 mask111 mask93 = 499289976381) :=
  ⟨by decide +kernel⟩


theorem part65_453 : piece 342 453 = 29760 :=
  piece_left (by decide) (by decide) maskProof111.down (checked_decode (c := 29760) (d := 28221) (by decide) countProof453.down).1

theorem part66_453 : piece 360 453 = 28221 :=
  piece_left (by decide) (by decide) maskProof93.down (checked_decode (c := 29760) (d := 28221) (by decide) countProof453.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof454 : PLift (checked 454 mask112 mask94 = 496689507946) :=
  ⟨by decide +kernel⟩


theorem part65_454 : piece 342 454 = 29605 :=
  piece_left (by decide) (by decide) maskProof112.down (checked_decode (c := 29605) (d := 28266) (by decide) countProof454.down).1

theorem part66_454 : piece 360 454 = 28266 :=
  piece_left (by decide) (by decide) maskProof94.down (checked_decode (c := 29605) (d := 28266) (by decide) countProof454.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof455 : PLift (checked 455 mask113 mask95 = 499457748539) :=
  ⟨by decide +kernel⟩


theorem part65_455 : piece 342 455 = 29770 :=
  piece_left (by decide) (by decide) maskProof113.down (checked_decode (c := 29770) (d := 28219) (by decide) countProof455.down).1

theorem part66_455 : piece 360 455 = 28219 :=
  piece_left (by decide) (by decide) maskProof95.down (checked_decode (c := 29770) (d := 28219) (by decide) countProof455.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof456 : PLift (checked 456 mask114 mask96 = 493938044332) :=
  ⟨by decide +kernel⟩


theorem part65_456 : piece 342 456 = 29441 :=
  piece_left (by decide) (by decide) maskProof114.down (checked_decode (c := 29441) (d := 28076) (by decide) countProof456.down).1

theorem part66_456 : piece 360 456 = 28076 :=
  piece_left (by decide) (by decide) maskProof96.down (checked_decode (c := 29441) (d := 28076) (by decide) countProof456.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof457 : PLift (checked 457 mask115 mask97 = 499860401782) :=
  ⟨by decide +kernel⟩


theorem part65_457 : piece 342 457 = 29794 :=
  piece_left (by decide) (by decide) maskProof115.down (checked_decode (c := 29794) (d := 28278) (by decide) countProof457.down).1

theorem part66_457 : piece 360 457 = 28278 :=
  piece_left (by decide) (by decide) maskProof97.down (checked_decode (c := 29794) (d := 28278) (by decide) countProof457.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof458 : PLift (checked 458 mask116 mask98 = 493988376089) :=
  ⟨by decide +kernel⟩


theorem part65_458 : piece 342 458 = 29444 :=
  piece_left (by decide) (by decide) maskProof116.down (checked_decode (c := 29444) (d := 28185) (by decide) countProof458.down).1

theorem part66_458 : piece 360 458 = 28185 :=
  piece_left (by decide) (by decide) maskProof98.down (checked_decode (c := 29444) (d := 28185) (by decide) countProof458.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof459 : PLift (checked 459 mask117 mask99 = 494676241767) :=
  ⟨by decide +kernel⟩


theorem part65_459 : piece 342 459 = 29485 :=
  piece_left (by decide) (by decide) maskProof117.down (checked_decode (c := 29485) (d := 28007) (by decide) countProof459.down).1

theorem part66_459 : piece 360 459 = 28007 :=
  piece_left (by decide) (by decide) maskProof99.down (checked_decode (c := 29485) (d := 28007) (by decide) countProof459.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof460 : PLift (checked 460 mask118 mask100 = 491069140609) :=
  ⟨by decide +kernel⟩


theorem part65_460 : piece 342 460 = 29270 :=
  piece_left (by decide) (by decide) maskProof118.down (checked_decode (c := 29270) (d := 28289) (by decide) countProof460.down).1

theorem part66_460 : piece 360 460 = 28289 :=
  piece_left (by decide) (by decide) maskProof100.down (checked_decode (c := 29270) (d := 28289) (by decide) countProof460.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof461 : PLift (checked 461 mask119 mask101 = 498132348425) :=
  ⟨by decide +kernel⟩


theorem part65_461 : piece 342 461 = 29691 :=
  piece_left (by decide) (by decide) maskProof119.down (checked_decode (c := 29691) (d := 28169) (by decide) countProof461.down).1

theorem part66_461 : piece 360 461 = 28169 :=
  piece_left (by decide) (by decide) maskProof101.down (checked_decode (c := 29691) (d := 28169) (by decide) countProof461.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof462 : PLift (checked 462 mask120 mask102 = 496739839494) :=
  ⟨by decide +kernel⟩


theorem part65_462 : piece 342 462 = 29608 :=
  piece_left (by decide) (by decide) maskProof120.down (checked_decode (c := 29608) (d := 28166) (by decide) countProof462.down).1

theorem part66_462 : piece 360 462 = 28166 :=
  piece_left (by decide) (by decide) maskProof102.down (checked_decode (c := 29608) (d := 28166) (by decide) countProof462.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof463 : PLift (checked 463 mask121 mask103 = 497729695267) :=
  ⟨by decide +kernel⟩


theorem part65_463 : piece 342 463 = 29667 :=
  piece_left (by decide) (by decide) maskProof121.down (checked_decode (c := 29667) (d := 28195) (by decide) countProof463.down).1

theorem part66_463 : piece 360 463 = 28195 :=
  piece_left (by decide) (by decide) maskProof103.down (checked_decode (c := 29667) (d := 28195) (by decide) countProof463.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof464 : PLift (checked 464 mask122 mask104 = 495229889902) :=
  ⟨by decide +kernel⟩


theorem part65_464 : piece 342 464 = 29518 :=
  piece_left (by decide) (by decide) maskProof122.down (checked_decode (c := 29518) (d := 28014) (by decide) countProof464.down).1

theorem part66_464 : piece 360 464 = 28014 :=
  piece_left (by decide) (by decide) maskProof104.down (checked_decode (c := 29518) (d := 28014) (by decide) countProof464.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof465 : PLift (checked 465 mask123 mask105 = 494944677301) :=
  ⟨by decide +kernel⟩


theorem part65_465 : piece 342 465 = 29501 :=
  piece_left (by decide) (by decide) maskProof123.down (checked_decode (c := 29501) (d := 28085) (by decide) countProof465.down).1

theorem part66_465 : piece 360 465 = 28085 :=
  piece_left (by decide) (by decide) maskProof105.down (checked_decode (c := 29501) (d := 28085) (by decide) countProof465.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof466 : PLift (checked 466 mask124 mask106 = 499424194099) :=
  ⟨by decide +kernel⟩


theorem part65_466 : piece 342 466 = 29768 :=
  piece_left (by decide) (by decide) maskProof124.down (checked_decode (c := 29768) (d := 28211) (by decide) countProof466.down).1

theorem part66_466 : piece 360 466 = 28211 :=
  piece_left (by decide) (by decide) maskProof106.down (checked_decode (c := 29768) (d := 28211) (by decide) countProof466.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof467 : PLift (checked 467 mask125 mask107 = 494625910331) :=
  ⟨by decide +kernel⟩


theorem part65_467 : piece 342 467 = 29482 :=
  piece_left (by decide) (by decide) maskProof125.down (checked_decode (c := 29482) (d := 28219) (by decide) countProof467.down).1

theorem part66_467 : piece 360 467 = 28219 :=
  piece_left (by decide) (by decide) maskProof107.down (checked_decode (c := 29482) (d := 28219) (by decide) countProof467.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof468 : PLift (checked 468 mask126 mask108 = 496773393776) :=
  ⟨by decide +kernel⟩


theorem part65_468 : piece 342 468 = 29610 :=
  piece_left (by decide) (by decide) maskProof126.down (checked_decode (c := 29610) (d := 28016) (by decide) countProof468.down).1

theorem part66_468 : piece 360 468 = 28016 :=
  piece_left (by decide) (by decide) maskProof108.down (checked_decode (c := 29610) (d := 28016) (by decide) countProof468.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof469 : PLift (checked 469 mask127 mask109 = 497561922932) :=
  ⟨by decide +kernel⟩


theorem part65_469 : piece 342 469 = 29657 :=
  piece_left (by decide) (by decide) maskProof127.down (checked_decode (c := 29657) (d := 28020) (by decide) countProof469.down).1

theorem part66_469 : piece 360 469 = 28020 :=
  piece_left (by decide) (by decide) maskProof109.down (checked_decode (c := 29657) (d := 28020) (by decide) countProof469.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof470 : PLift (checked 470 mask128 mask110 = 497142492489) :=
  ⟨by decide +kernel⟩


theorem part65_470 : piece 342 470 = 29632 :=
  piece_left (by decide) (by decide) maskProof128.down (checked_decode (c := 29632) (d := 27977) (by decide) countProof470.down).1

theorem part66_470 : piece 360 470 = 27977 :=
  piece_left (by decide) (by decide) maskProof110.down (checked_decode (c := 29632) (d := 27977) (by decide) countProof470.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof471 : PLift (checked 471 mask129 mask111 = 496270077482) :=
  ⟨by decide +kernel⟩


theorem part65_471 : piece 342 471 = 29580 :=
  piece_left (by decide) (by decide) maskProof129.down (checked_decode (c := 29580) (d := 28202) (by decide) countProof471.down).1

theorem part66_471 : piece 360 471 = 28202 :=
  piece_left (by decide) (by decide) maskProof111.down (checked_decode (c := 29580) (d := 28202) (by decide) countProof471.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof472 : PLift (checked 472 mask130 mask112 = 491891223912) :=
  ⟨by decide +kernel⟩


theorem part65_472 : piece 342 472 = 29319 :=
  piece_left (by decide) (by decide) maskProof130.down (checked_decode (c := 29319) (d := 28008) (by decide) countProof472.down).1

theorem part66_472 : piece 360 472 = 28008 :=
  piece_left (by decide) (by decide) maskProof112.down (checked_decode (c := 29319) (d := 28008) (by decide) countProof472.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof473 : PLift (checked 473 mask131 mask113 = 492797193519) :=
  ⟨by decide +kernel⟩


theorem part65_473 : piece 342 473 = 29373 :=
  piece_left (by decide) (by decide) maskProof131.down (checked_decode (c := 29373) (d := 27951) (by decide) countProof473.down).1

theorem part66_473 : piece 360 473 = 27951 :=
  piece_left (by decide) (by decide) maskProof113.down (checked_decode (c := 29373) (d := 27951) (by decide) countProof473.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof474 : PLift (checked 474 mask132 mask114 = 491270466969) :=
  ⟨by decide +kernel⟩


theorem part65_474 : piece 342 474 = 29282 :=
  piece_left (by decide) (by decide) maskProof132.down (checked_decode (c := 29282) (d := 28057) (by decide) countProof474.down).1

theorem part66_474 : piece 360 474 = 28057 :=
  piece_left (by decide) (by decide) maskProof114.down (checked_decode (c := 29282) (d := 28057) (by decide) countProof474.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof475 : PLift (checked 475 mask133 mask115 = 495246667036) :=
  ⟨by decide +kernel⟩


theorem part65_475 : piece 342 475 = 29519 :=
  piece_left (by decide) (by decide) maskProof133.down (checked_decode (c := 29519) (d := 27932) (by decide) countProof475.down).1

theorem part66_475 : piece 360 475 = 27932 :=
  piece_left (by decide) (by decide) maskProof115.down (checked_decode (c := 29519) (d := 27932) (by decide) countProof475.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof476 : PLift (checked 476 mask134 mask116 = 496370740482) :=
  ⟨by decide +kernel⟩


theorem part65_476 : piece 342 476 = 29586 :=
  piece_left (by decide) (by decide) maskProof134.down (checked_decode (c := 29586) (d := 27906) (by decide) countProof476.down).1

theorem part66_476 : piece 360 476 = 27906 :=
  piece_left (by decide) (by decide) maskProof116.down (checked_decode (c := 29586) (d := 27906) (by decide) countProof476.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof477 : PLift (checked 477 mask135 mask117 = 491085917508) :=
  ⟨by decide +kernel⟩


theorem part65_477 : piece 342 477 = 29271 :=
  piece_left (by decide) (by decide) maskProof135.down (checked_decode (c := 29271) (d := 27972) (by decide) countProof477.down).1

theorem part66_477 : piece 360 477 = 27972 :=
  piece_left (by decide) (by decide) maskProof117.down (checked_decode (c := 29271) (d := 27972) (by decide) countProof477.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof478 : PLift (checked 478 mask136 mask118 = 492562312315) :=
  ⟨by decide +kernel⟩


theorem part65_478 : piece 342 478 = 29359 :=
  piece_left (by decide) (by decide) maskProof136.down (checked_decode (c := 29359) (d := 27771) (by decide) countProof478.down).1

theorem part66_478 : piece 360 478 = 27771 :=
  piece_left (by decide) (by decide) maskProof118.down (checked_decode (c := 29359) (d := 27771) (by decide) countProof478.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof479 : PLift (checked 479 mask137 mask119 = 492327431562) :=
  ⟨by decide +kernel⟩


theorem part65_479 : piece 342 479 = 29345 :=
  piece_left (by decide) (by decide) maskProof137.down (checked_decode (c := 29345) (d := 28042) (by decide) countProof479.down).1

theorem part66_479 : piece 360 479 = 28042 :=
  piece_left (by decide) (by decide) maskProof119.down (checked_decode (c := 29345) (d := 28042) (by decide) countProof479.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof480 : PLift (checked 480 mask138 mask120 = 491689897120) :=
  ⟨by decide +kernel⟩


theorem part65_480 : piece 342 480 = 29307 :=
  piece_left (by decide) (by decide) maskProof138.down (checked_decode (c := 29307) (d := 27808) (by decide) countProof480.down).1

theorem part66_480 : piece 360 480 = 27808 :=
  piece_left (by decide) (by decide) maskProof120.down (checked_decode (c := 29307) (d := 27808) (by decide) countProof480.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof481 : PLift (checked 481 mask139 mask121 = 491991887131) :=
  ⟨by decide +kernel⟩


theorem part65_481 : piece 342 481 = 29325 :=
  piece_left (by decide) (by decide) maskProof139.down (checked_decode (c := 29325) (d := 27931) (by decide) countProof481.down).1

theorem part66_481 : piece 360 481 = 27931 :=
  piece_left (by decide) (by decide) maskProof121.down (checked_decode (c := 29325) (d := 27931) (by decide) countProof481.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof482 : PLift (checked 482 mask140 mask122 = 489508858980) :=
  ⟨by decide +kernel⟩


theorem part65_482 : piece 342 482 = 29177 :=
  piece_left (by decide) (by decide) maskProof140.down (checked_decode (c := 29177) (d := 27748) (by decide) countProof482.down).1

theorem part66_482 : piece 360 482 = 27748 :=
  piece_left (by decide) (by decide) maskProof122.down (checked_decode (c := 29177) (d := 27748) (by decide) countProof482.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof483 : PLift (checked 483 mask141 mask123 = 491354352685) :=
  ⟨by decide +kernel⟩


theorem part65_483 : piece 342 483 = 29287 :=
  piece_left (by decide) (by decide) maskProof141.down (checked_decode (c := 29287) (d := 27693) (by decide) countProof483.down).1

theorem part66_483 : piece 360 483 = 27693 :=
  piece_left (by decide) (by decide) maskProof123.down (checked_decode (c := 29287) (d := 27693) (by decide) countProof483.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof484 : PLift (checked 484 mask142 mask124 = 492310654176) :=
  ⟨by decide +kernel⟩


theorem part65_484 : piece 342 484 = 29344 :=
  piece_left (by decide) (by decide) maskProof142.down (checked_decode (c := 29344) (d := 27872) (by decide) countProof484.down).1

theorem part66_484 : piece 360 484 = 27872 :=
  piece_left (by decide) (by decide) maskProof124.down (checked_decode (c := 29344) (d := 27872) (by decide) countProof484.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof485 : PLift (checked 485 mask143 mask125 = 491220135075) :=
  ⟨by decide +kernel⟩


theorem part65_485 : piece 342 485 = 29279 :=
  piece_left (by decide) (by decide) maskProof143.down (checked_decode (c := 29279) (d := 27811) (by decide) countProof485.down).1

theorem part66_485 : piece 360 485 = 27811 :=
  piece_left (by decide) (by decide) maskProof125.down (checked_decode (c := 29279) (d := 27811) (by decide) countProof485.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof486 : PLift (checked 486 mask144 mask126 = 487713697067) :=
  ⟨by decide +kernel⟩


theorem part65_486 : piece 342 486 = 29070 :=
  piece_left (by decide) (by decide) maskProof144.down (checked_decode (c := 29070) (d := 27947) (by decide) countProof486.down).1

theorem part66_486 : piece 360 486 = 27947 :=
  piece_left (by decide) (by decide) maskProof126.down (checked_decode (c := 29070) (d := 27947) (by decide) countProof486.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof487 : PLift (checked 487 mask145 mask127 = 492579089559) :=
  ⟨by decide +kernel⟩


theorem part65_487 : piece 342 487 = 29360 :=
  piece_left (by decide) (by decide) maskProof145.down (checked_decode (c := 29360) (d := 27799) (by decide) countProof487.down).1

theorem part66_487 : piece 360 487 = 27799 :=
  piece_left (by decide) (by decide) maskProof127.down (checked_decode (c := 29360) (d := 27799) (by decide) countProof487.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof488 : PLift (checked 488 mask146 mask128 = 487462038568) :=
  ⟨by decide +kernel⟩


theorem part65_488 : piece 342 488 = 29055 :=
  piece_left (by decide) (by decide) maskProof146.down (checked_decode (c := 29055) (d := 27688) (by decide) countProof488.down).1

theorem part66_488 : piece 360 488 = 27688 :=
  piece_left (by decide) (by decide) maskProof128.down (checked_decode (c := 29055) (d := 27688) (by decide) countProof488.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof489 : PLift (checked 489 mask147 mask129 = 488871324566) :=
  ⟨by decide +kernel⟩


theorem part65_489 : piece 342 489 = 29139 :=
  piece_left (by decide) (by decide) maskProof147.down (checked_decode (c := 29139) (d := 27542) (by decide) countProof489.down).1

theorem part66_489 : piece 360 489 = 27542 :=
  piece_left (by decide) (by decide) maskProof129.down (checked_decode (c := 29139) (d := 27542) (by decide) countProof489.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof490 : PLift (checked 490 mask148 mask130 = 488686775317) :=
  ⟨by decide +kernel⟩


theorem part65_490 : piece 342 490 = 29128 :=
  piece_left (by decide) (by decide) maskProof148.down (checked_decode (c := 29128) (d := 27669) (by decide) countProof490.down).1

theorem part66_490 : piece 360 490 = 27669 :=
  piece_left (by decide) (by decide) maskProof130.down (checked_decode (c := 29128) (d := 27669) (by decide) countProof490.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof491 : PLift (checked 491 mask149 mask131 = 490448383097) :=
  ⟨by decide +kernel⟩


theorem part65_491 : piece 342 491 = 29233 :=
  piece_left (by decide) (by decide) maskProof149.down (checked_decode (c := 29233) (d := 27769) (by decide) countProof491.down).1

theorem part66_491 : piece 360 491 = 27769 :=
  piece_left (by decide) (by decide) maskProof131.down (checked_decode (c := 29233) (d := 27769) (by decide) countProof491.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof492 : PLift (checked 492 mask150 mask132 = 490079284122) :=
  ⟨by decide +kernel⟩


theorem part65_492 : piece 342 492 = 29211 :=
  piece_left (by decide) (by decide) maskProof150.down (checked_decode (c := 29211) (d := 27546) (by decide) countProof492.down).1

theorem part66_492 : piece 360 492 = 27546 :=
  piece_left (by decide) (by decide) maskProof132.down (checked_decode (c := 29211) (d := 27546) (by decide) countProof492.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof493 : PLift (checked 493 mask151 mask133 = 489324309592) :=
  ⟨by decide +kernel⟩


theorem part65_493 : piece 342 493 = 29166 :=
  piece_left (by decide) (by decide) maskProof151.down (checked_decode (c := 29166) (d := 27736) (by decide) countProof493.down).1

theorem part66_493 : piece 360 493 = 27736 :=
  piece_left (by decide) (by decide) maskProof133.down (checked_decode (c := 29166) (d := 27736) (by decide) countProof493.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof494 : PLift (checked 494 mask152 mask134 = 487680142535) :=
  ⟨by decide +kernel⟩


theorem part65_494 : piece 342 494 = 29068 :=
  piece_left (by decide) (by decide) maskProof152.down (checked_decode (c := 29068) (d := 27847) (by decide) countProof494.down).1

theorem part66_494 : piece 360 494 = 27847 :=
  piece_left (by decide) (by decide) maskProof134.down (checked_decode (c := 29068) (d := 27847) (by decide) countProof494.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof495 : PLift (checked 495 mask153 mask135 = 489341086773) :=
  ⟨by decide +kernel⟩


theorem part65_495 : piece 342 495 = 29167 :=
  piece_left (by decide) (by decide) maskProof153.down (checked_decode (c := 29167) (d := 27701) (by decide) countProof495.down).1

theorem part66_495 : piece 360 495 = 27701 :=
  piece_left (by decide) (by decide) maskProof135.down (checked_decode (c := 29167) (d := 27701) (by decide) countProof495.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof496 : PLift (checked 496 mask154 mask136 = 489760516982) :=
  ⟨by decide +kernel⟩


theorem part65_496 : piece 342 496 = 29192 :=
  piece_left (by decide) (by decide) maskProof154.down (checked_decode (c := 29192) (d := 27510) (by decide) countProof496.down).1

theorem part66_496 : piece 360 496 = 27510 :=
  piece_left (by decide) (by decide) maskProof136.down (checked_decode (c := 29192) (d := 27510) (by decide) countProof496.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof497 : PLift (checked 497 mask155 mask137 = 488485448834) :=
  ⟨by decide +kernel⟩


theorem part65_497 : piece 342 497 = 29116 :=
  piece_left (by decide) (by decide) maskProof155.down (checked_decode (c := 29116) (d := 27778) (by decide) countProof497.down).1

theorem part66_497 : piece 360 497 = 27778 :=
  piece_left (by decide) (by decide) maskProof137.down (checked_decode (c := 29116) (d := 27778) (by decide) countProof497.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof498 : PLift (checked 498 mask156 mask138 = 482932190126) :=
  ⟨by decide +kernel⟩


theorem part65_498 : piece 342 498 = 28785 :=
  piece_left (by decide) (by decide) maskProof156.down (checked_decode (c := 28785) (d := 27566) (by decide) countProof498.down).1

theorem part66_498 : piece 360 498 = 27566 :=
  piece_left (by decide) (by decide) maskProof138.down (checked_decode (c := 28785) (d := 27566) (by decide) countProof498.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof499 : PLift (checked 499 mask157 mask139 = 485364886465) :=
  ⟨by decide +kernel⟩


theorem part65_499 : piece 342 499 = 28930 :=
  piece_left (by decide) (by decide) maskProof157.down (checked_decode (c := 28930) (d := 27585) (by decide) countProof499.down).1

theorem part66_499 : piece 360 499 = 27585 :=
  piece_left (by decide) (by decide) maskProof139.down (checked_decode (c := 28930) (d := 27585) (by decide) countProof499.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof500 : PLift (checked 500 mask158 mask140 = 487411706841) :=
  ⟨by decide +kernel⟩


theorem part65_500 : piece 342 500 = 29052 :=
  piece_left (by decide) (by decide) maskProof158.down (checked_decode (c := 29052) (d := 27609) (by decide) countProof500.down).1

theorem part66_500 : piece 360 500 = 27609 :=
  piece_left (by decide) (by decide) maskProof140.down (checked_decode (c := 29052) (d := 27609) (by decide) countProof500.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof501 : PLift (checked 501 mask159 mask141 = 487025830818) :=
  ⟨by decide +kernel⟩


theorem part65_501 : piece 342 501 = 29029 :=
  piece_left (by decide) (by decide) maskProof159.down (checked_decode (c := 29029) (d := 27554) (by decide) countProof501.down).1

theorem part66_501 : piece 360 501 = 27554 :=
  piece_left (by decide) (by decide) maskProof141.down (checked_decode (c := 29029) (d := 27554) (by decide) countProof501.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof502 : PLift (checked 502 mask160 mask142 = 488250567602) :=
  ⟨by decide +kernel⟩


theorem part65_502 : piece 342 502 = 29102 :=
  piece_left (by decide) (by decide) maskProof160.down (checked_decode (c := 29102) (d := 27570) (by decide) countProof502.down).1

theorem part66_502 : piece 360 502 = 27570 :=
  piece_left (by decide) (by decide) maskProof142.down (checked_decode (c := 29102) (d := 27570) (by decide) countProof502.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof503 : PLift (checked 503 mask161 mask143 = 483821382461) :=
  ⟨by decide +kernel⟩


theorem part65_503 : piece 342 503 = 28838 :=
  piece_left (by decide) (by decide) maskProof161.down (checked_decode (c := 28838) (d := 27453) (by decide) countProof503.down).1

theorem part66_503 : piece 360 503 = 27453 :=
  piece_left (by decide) (by decide) maskProof143.down (checked_decode (c := 28838) (d := 27453) (by decide) countProof503.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof504 : PLift (checked 504 mask162 mask144 = 486740618128) :=
  ⟨by decide +kernel⟩


theorem part65_504 : piece 342 504 = 29012 :=
  piece_left (by decide) (by decide) maskProof162.down (checked_decode (c := 29012) (d := 27536) (by decide) countProof504.down).1

theorem part66_504 : piece 360 504 = 27536 :=
  piece_left (by decide) (by decide) maskProof144.down (checked_decode (c := 29012) (d := 27536) (by decide) countProof504.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof505 : PLift (checked 505 mask163 mask145 = 485750762332) :=
  ⟨by decide +kernel⟩


theorem part65_505 : piece 342 505 = 28953 :=
  piece_left (by decide) (by decide) maskProof163.down (checked_decode (c := 28953) (d := 27484) (by decide) countProof505.down).1

theorem part66_505 : piece 360 505 = 27484 :=
  piece_left (by decide) (by decide) maskProof145.down (checked_decode (c := 28953) (d := 27484) (by decide) countProof505.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof506 : PLift (checked 506 mask164 mask146 = 483955600356) :=
  ⟨by decide +kernel⟩


theorem part65_506 : piece 342 506 = 28846 :=
  piece_left (by decide) (by decide) maskProof164.down (checked_decode (c := 28846) (d := 27620) (by decide) countProof506.down).1

theorem part66_506 : piece 360 506 = 27620 :=
  piece_left (by decide) (by decide) maskProof146.down (checked_decode (c := 28846) (d := 27620) (by decide) countProof506.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof507 : PLift (checked 507 mask165 mask147 = 483435506541) :=
  ⟨by decide +kernel⟩


theorem part65_507 : piece 342 507 = 28815 :=
  piece_left (by decide) (by decide) maskProof165.down (checked_decode (c := 28815) (d := 27501) (by decide) countProof507.down).1

theorem part66_507 : piece 360 507 = 27501 :=
  piece_left (by decide) (by decide) maskProof147.down (checked_decode (c := 28815) (d := 27501) (by decide) countProof507.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof508 : PLift (checked 508 mask166 mask148 = 486287633284) :=
  ⟨by decide +kernel⟩


theorem part65_508 : piece 342 508 = 28985 :=
  piece_left (by decide) (by decide) maskProof166.down (checked_decode (c := 28985) (d := 27524) (by decide) countProof508.down).1

theorem part66_508 : piece 360 508 = 27524 :=
  piece_left (by decide) (by decide) maskProof148.down (checked_decode (c := 28985) (d := 27524) (by decide) countProof508.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof509 : PLift (checked 509 mask167 mask149 = 488250567312) :=
  ⟨by decide +kernel⟩


theorem part65_509 : piece 342 509 = 29102 :=
  piece_left (by decide) (by decide) maskProof167.down (checked_decode (c := 29102) (d := 27280) (by decide) countProof509.down).1

theorem part66_509 : piece 360 509 = 27280 :=
  piece_left (by decide) (by decide) maskProof149.down (checked_decode (c := 29102) (d := 27280) (by decide) countProof509.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof510 : PLift (checked 510 mask168 mask150 = 485683653460) :=
  ⟨by decide +kernel⟩


theorem part65_510 : piece 342 510 = 28949 :=
  piece_left (by decide) (by decide) maskProof168.down (checked_decode (c := 28949) (d := 27476) (by decide) countProof510.down).1

theorem part66_510 : piece 360 510 = 27476 :=
  piece_left (by decide) (by decide) maskProof150.down (checked_decode (c := 28949) (d := 27476) (by decide) countProof510.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof511 : PLift (checked 511 mask169 mask151 = 484895124421) :=
  ⟨by decide +kernel⟩


theorem part65_511 : piece 342 511 = 28902 :=
  piece_left (by decide) (by decide) maskProof169.down (checked_decode (c := 28902) (d := 27589) (by decide) countProof511.down).1

theorem part66_511 : piece 360 511 = 27589 :=
  piece_left (by decide) (by decide) maskProof151.down (checked_decode (c := 28902) (d := 27589) (by decide) countProof511.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof512 : PLift (checked 512 mask170 mask152 = 482932189863) :=
  ⟨by decide +kernel⟩


theorem part65_512 : piece 342 512 = 28785 :=
  piece_left (by decide) (by decide) maskProof170.down (checked_decode (c := 28785) (d := 27303) (by decide) countProof512.down).1

theorem part66_512 : piece 360 512 = 27303 :=
  piece_left (by decide) (by decide) maskProof152.down (checked_decode (c := 28785) (d := 27303) (by decide) countProof512.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof513 : PLift (checked 513 mask171 mask153 = 484022708893) :=
  ⟨by decide +kernel⟩


theorem part65_513 : piece 342 513 = 28850 :=
  piece_left (by decide) (by decide) maskProof171.down (checked_decode (c := 28850) (d := 27293) (by decide) countProof513.down).1

theorem part66_513 : piece 360 513 = 27293 :=
  piece_left (by decide) (by decide) maskProof153.down (checked_decode (c := 28850) (d := 27293) (by decide) countProof513.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof514 : PLift (checked 514 mask172 mask154 = 483250957125) :=
  ⟨by decide +kernel⟩


theorem part65_514 : piece 342 514 = 28804 :=
  piece_left (by decide) (by decide) maskProof172.down (checked_decode (c := 28804) (d := 27461) (by decide) countProof514.down).1

theorem part66_514 : piece 360 514 = 27461 :=
  piece_left (by decide) (by decide) maskProof154.down (checked_decode (c := 28804) (d := 27461) (by decide) countProof514.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof515 : PLift (checked 515 mask173 mask155 = 480533048161) :=
  ⟨by decide +kernel⟩


theorem part65_515 : piece 342 515 = 28642 :=
  piece_left (by decide) (by decide) maskProof173.down (checked_decode (c := 28642) (d := 27489) (by decide) countProof515.down).1

theorem part66_515 : piece 360 515 = 27489 :=
  piece_left (by decide) (by decide) maskProof155.down (checked_decode (c := 28642) (d := 27489) (by decide) countProof515.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof516 : PLift (checked 516 mask174 mask156 = 482797972343) :=
  ⟨by decide +kernel⟩


theorem part65_516 : piece 342 516 = 28777 :=
  piece_left (by decide) (by decide) maskProof174.down (checked_decode (c := 28777) (d := 27511) (by decide) countProof516.down).1

theorem part66_516 : piece 360 516 = 27511 :=
  piece_left (by decide) (by decide) maskProof156.down (checked_decode (c := 28777) (d := 27511) (by decide) countProof516.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof517 : PLift (checked 517 mask175 mask157 = 484609911598) :=
  ⟨by decide +kernel⟩


theorem part65_517 : piece 342 517 = 28885 :=
  piece_left (by decide) (by decide) maskProof175.down (checked_decode (c := 28885) (d := 27438) (by decide) countProof517.down).1

theorem part66_517 : piece 360 517 = 27438 :=
  piece_left (by decide) (by decide) maskProof157.down (checked_decode (c := 28885) (d := 27438) (by decide) countProof517.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof518 : PLift (checked 518 mask176 mask158 = 483099962045) :=
  ⟨by decide +kernel⟩


theorem part65_518 : piece 342 518 = 28795 :=
  piece_left (by decide) (by decide) maskProof176.down (checked_decode (c := 28795) (d := 27325) (by decide) countProof518.down).1

theorem part66_518 : piece 360 518 = 27325 :=
  piece_left (by decide) (by decide) maskProof158.down (checked_decode (c := 28795) (d := 27325) (by decide) countProof518.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof519 : PLift (checked 519 mask177 mask159 = 482378541752) :=
  ⟨by decide +kernel⟩


theorem part65_519 : piece 342 519 = 28752 :=
  piece_left (by decide) (by decide) maskProof177.down (checked_decode (c := 28752) (d := 27320) (by decide) countProof519.down).1

theorem part66_519 : piece 360 519 = 27320 :=
  piece_left (by decide) (by decide) maskProof159.down (checked_decode (c := 28752) (d := 27320) (by decide) countProof519.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof520 : PLift (checked 520 mask178 mask160 = 483083184784) :=
  ⟨by decide +kernel⟩


theorem part65_520 : piece 342 520 = 28794 :=
  piece_left (by decide) (by decide) maskProof178.down (checked_decode (c := 28794) (d := 27280) (by decide) countProof520.down).1

theorem part66_520 : piece 360 520 = 27280 :=
  piece_left (by decide) (by decide) maskProof160.down (checked_decode (c := 28794) (d := 27280) (by decide) countProof520.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof521 : PLift (checked 521 mask179 mask161 = 486623177469) :=
  ⟨by decide +kernel⟩


theorem part65_521 : piece 342 521 = 29005 :=
  piece_left (by decide) (by decide) maskProof179.down (checked_decode (c := 29005) (d := 27389) (by decide) countProof521.down).1

theorem part66_521 : piece 360 521 = 27389 :=
  piece_left (by decide) (by decide) maskProof161.down (checked_decode (c := 29005) (d := 27389) (by decide) countProof521.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof522 : PLift (checked 522 mask180 mask162 = 478637222823) :=
  ⟨by decide +kernel⟩


theorem part65_522 : piece 342 522 = 28529 :=
  piece_left (by decide) (by decide) maskProof180.down (checked_decode (c := 28529) (d := 27559) (by decide) countProof522.down).1

theorem part66_522 : piece 360 522 = 27559 :=
  piece_left (by decide) (by decide) maskProof162.down (checked_decode (c := 28529) (d := 27559) (by decide) countProof522.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof523 : PLift (checked 523 mask181 mask163 = 481757784801) :=
  ⟨by decide +kernel⟩


theorem part65_523 : piece 342 523 = 28715 :=
  piece_left (by decide) (by decide) maskProof181.down (checked_decode (c := 28715) (d := 27361) (by decide) countProof523.down).1

theorem part66_523 : piece 360 523 = 27361 :=
  piece_left (by decide) (by decide) maskProof163.down (checked_decode (c := 28715) (d := 27361) (by decide) countProof523.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof524 : PLift (checked 524 mask182 mask164 = 484123372326) :=
  ⟨by decide +kernel⟩


theorem part65_524 : piece 342 524 = 28856 :=
  piece_left (by decide) (by decide) maskProof182.down (checked_decode (c := 28856) (d := 27430) (by decide) countProof524.down).1

theorem part66_524 : piece 360 524 = 27430 :=
  piece_left (by decide) (by decide) maskProof164.down (checked_decode (c := 28856) (d := 27430) (by decide) countProof524.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof525 : PLift (checked 525 mask183 mask165 = 477798361706) :=
  ⟨by decide +kernel⟩


theorem part65_525 : piece 342 525 = 28479 :=
  piece_left (by decide) (by decide) maskProof183.down (checked_decode (c := 28479) (d := 27242) (by decide) countProof525.down).1

theorem part66_525 : piece 360 525 = 27242 :=
  piece_left (by decide) (by decide) maskProof165.down (checked_decode (c := 28479) (d := 27242) (by decide) countProof525.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof526 : PLift (checked 526 mask184 mask166 = 482495982226) :=
  ⟨by decide +kernel⟩


theorem part65_526 : piece 342 526 = 28759 :=
  piece_left (by decide) (by decide) maskProof184.down (checked_decode (c := 28759) (d := 27282) (by decide) countProof526.down).1

theorem part66_526 : piece 360 526 = 27282 :=
  piece_left (by decide) (by decide) maskProof166.down (checked_decode (c := 28759) (d := 27282) (by decide) countProof526.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof527 : PLift (checked 527 mask185 mask167 = 482529536554) :=
  ⟨by decide +kernel⟩


theorem part65_527 : piece 342 527 = 28761 :=
  piece_left (by decide) (by decide) maskProof185.down (checked_decode (c := 28761) (d := 27178) (by decide) countProof527.down).1

theorem part66_527 : piece 360 527 = 27178 :=
  piece_left (by decide) (by decide) maskProof167.down (checked_decode (c := 28761) (d := 27178) (by decide) countProof527.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof528 : PLift (checked 528 mask186 mask168 = 479660632795) :=
  ⟨by decide +kernel⟩


theorem part65_528 : piece 342 528 = 28590 :=
  piece_left (by decide) (by decide) maskProof186.down (checked_decode (c := 28590) (d := 27355) (by decide) countProof528.down).1

theorem part66_528 : piece 360 528 = 27355 :=
  piece_left (by decide) (by decide) maskProof168.down (checked_decode (c := 28590) (d := 27355) (by decide) countProof528.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof529 : PLift (checked 529 mask187 mask169 = 483099962055) :=
  ⟨by decide +kernel⟩


theorem part65_529 : piece 342 529 = 28795 :=
  piece_left (by decide) (by decide) maskProof187.down (checked_decode (c := 28795) (d := 27335) (by decide) countProof529.down).1

theorem part66_529 : piece 360 529 = 27335 :=
  piece_left (by decide) (by decide) maskProof169.down (checked_decode (c := 28795) (d := 27335) (by decide) countProof529.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof530 : PLift (checked 530 mask188 mask170 = 482781194948) :=
  ⟨by decide +kernel⟩


theorem part65_530 : piece 342 530 = 28776 :=
  piece_left (by decide) (by decide) maskProof188.down (checked_decode (c := 28776) (d := 27332) (by decide) countProof530.down).1

theorem part66_530 : piece 360 530 = 27332 :=
  piece_left (by decide) (by decide) maskProof170.down (checked_decode (c := 28776) (d := 27332) (by decide) countProof530.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof531 : PLift (checked 531 mask189 mask171 = 483083184834) :=
  ⟨by decide +kernel⟩


theorem part65_531 : piece 342 531 = 28794 :=
  piece_left (by decide) (by decide) maskProof189.down (checked_decode (c := 28794) (d := 27330) (by decide) countProof531.down).1

theorem part66_531 : piece 360 531 = 27330 :=
  piece_left (by decide) (by decide) maskProof171.down (checked_decode (c := 28794) (d := 27330) (by decide) countProof531.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof532 : PLift (checked 532 mask190 mask172 = 480382052985) :=
  ⟨by decide +kernel⟩


theorem part65_532 : piece 342 532 = 28633 :=
  piece_left (by decide) (by decide) maskProof190.down (checked_decode (c := 28633) (d := 27257) (by decide) countProof532.down).1

theorem part66_532 : piece 360 532 = 27257 :=
  piece_left (by decide) (by decide) maskProof172.down (checked_decode (c := 28633) (d := 27257) (by decide) countProof532.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof533 : PLift (checked 533 mask191 mask173 = 478167460504) :=
  ⟨by decide +kernel⟩


theorem part65_533 : piece 342 533 = 28501 :=
  piece_left (by decide) (by decide) maskProof191.down (checked_decode (c := 28501) (d := 27288) (by decide) countProof533.down).1

theorem part66_533 : piece 360 533 = 27288 :=
  piece_left (by decide) (by decide) maskProof173.down (checked_decode (c := 28501) (d := 27288) (by decide) countProof533.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof534 : PLift (checked 534 mask192 mask174 = 482697308503) :=
  ⟨by decide +kernel⟩


theorem part65_534 : piece 342 534 = 28771 :=
  piece_left (by decide) (by decide) maskProof192.down (checked_decode (c := 28771) (d := 26967) (by decide) countProof534.down).1

theorem part66_534 : piece 360 534 = 26967 :=
  piece_left (by decide) (by decide) maskProof174.down (checked_decode (c := 28771) (d := 26967) (by decide) countProof534.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof535 : PLift (checked 535 mask193 mask175 = 483552946737) :=
  ⟨by decide +kernel⟩


theorem part65_535 : piece 342 535 = 28822 :=
  piece_left (by decide) (by decide) maskProof193.down (checked_decode (c := 28822) (d := 27185) (by decide) countProof535.down).1

theorem part66_535 : piece 360 535 = 27185 :=
  piece_left (by decide) (by decide) maskProof175.down (checked_decode (c := 28822) (d := 27185) (by decide) countProof535.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof536 : PLift (checked 536 mask194 mask176 = 481388685706) :=
  ⟨by decide +kernel⟩


theorem part65_536 : piece 342 536 = 28693 :=
  piece_left (by decide) (by decide) maskProof194.down (checked_decode (c := 28693) (d := 27018) (by decide) countProof536.down).1

theorem part66_536 : piece 360 536 = 27018 :=
  piece_left (by decide) (by decide) maskProof176.down (checked_decode (c := 28693) (d := 27018) (by decide) countProof536.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof537 : PLift (checked 537 mask195 mask177 = 481959111267) :=
  ⟨by decide +kernel⟩


theorem part65_537 : piece 342 537 = 28727 :=
  piece_left (by decide) (by decide) maskProof195.down (checked_decode (c := 28727) (d := 27235) (by decide) countProof537.down).1

theorem part66_537 : piece 360 537 = 27235 :=
  piece_left (by decide) (by decide) maskProof177.down (checked_decode (c := 28727) (d := 27235) (by decide) countProof537.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof538 : PLift (checked 538 mask196 mask178 = 478989543933) :=
  ⟨by decide +kernel⟩


theorem part65_538 : piece 342 538 = 28550 :=
  piece_left (by decide) (by decide) maskProof196.down (checked_decode (c := 28550) (d := 27133) (by decide) countProof538.down).1

theorem part66_538 : piece 360 538 = 27133 :=
  piece_left (by decide) (by decide) maskProof178.down (checked_decode (c := 28550) (d := 27133) (by decide) countProof538.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof539 : PLift (checked 539 mask197 mask179 = 478888880646) :=
  ⟨by decide +kernel⟩


theorem part65_539 : piece 342 539 = 28544 :=
  piece_left (by decide) (by decide) maskProof197.down (checked_decode (c := 28544) (d := 27142) (by decide) countProof539.down).1

theorem part66_539 : piece 360 539 = 27142 :=
  piece_left (by decide) (by decide) maskProof179.down (checked_decode (c := 28544) (d := 27142) (by decide) countProof539.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof540 : PLift (checked 540 mask198 mask180 = 480835037722) :=
  ⟨by decide +kernel⟩


theorem part65_540 : piece 342 540 = 28660 :=
  piece_left (by decide) (by decide) maskProof198.down (checked_decode (c := 28660) (d := 27162) (by decide) countProof540.down).1

theorem part66_540 : piece 360 540 = 27162 :=
  piece_left (by decide) (by decide) maskProof180.down (checked_decode (c := 28660) (d := 27162) (by decide) countProof540.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof541 : PLift (checked 541 mask199 mask181 = 478737885631) :=
  ⟨by decide +kernel⟩


theorem part65_541 : piece 342 541 = 28535 :=
  piece_left (by decide) (by decide) maskProof199.down (checked_decode (c := 28535) (d := 27071) (by decide) countProof541.down).1

theorem part66_541 : piece 360 541 = 27071 :=
  piece_left (by decide) (by decide) maskProof181.down (checked_decode (c := 28535) (d := 27071) (by decide) countProof541.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof542 : PLift (checked 542 mask200 mask182 = 484962233063) :=
  ⟨by decide +kernel⟩


theorem part65_542 : piece 342 542 = 28906 :=
  piece_left (by decide) (by decide) maskProof200.down (checked_decode (c := 28906) (d := 27367) (by decide) countProof542.down).1

theorem part66_542 : piece 360 542 = 27367 :=
  piece_left (by decide) (by decide) maskProof182.down (checked_decode (c := 28906) (d := 27367) (by decide) countProof542.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof543 : PLift (checked 543 mask201 mask183 = 478687553908) :=
  ⟨by decide +kernel⟩


theorem part65_543 : piece 342 543 = 28532 :=
  piece_left (by decide) (by decide) maskProof201.down (checked_decode (c := 28532) (d := 26996) (by decide) countProof543.down).1

theorem part66_543 : piece 360 543 = 26996 :=
  piece_left (by decide) (by decide) maskProof183.down (checked_decode (c := 28532) (d := 26996) (by decide) countProof543.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof544 : PLift (checked 544 mask202 mask184 = 479710964345) :=
  ⟨by decide +kernel⟩


theorem part65_544 : piece 342 544 = 28593 :=
  piece_left (by decide) (by decide) maskProof202.down (checked_decode (c := 28593) (d := 27257) (by decide) countProof544.down).1

theorem part66_544 : piece 360 544 = 27257 :=
  piece_left (by decide) (by decide) maskProof184.down (checked_decode (c := 28593) (d := 27257) (by decide) countProof544.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof545 : PLift (checked 545 mask203 mask185 = 479157316304) :=
  ⟨by decide +kernel⟩


theorem part65_545 : piece 342 545 = 28560 :=
  piece_left (by decide) (by decide) maskProof203.down (checked_decode (c := 28560) (d := 27344) (by decide) countProof545.down).1

theorem part66_545 : piece 360 545 = 27344 :=
  piece_left (by decide) (by decide) maskProof185.down (checked_decode (c := 28560) (d := 27344) (by decide) countProof545.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof546 : PLift (checked 546 mask204 mask186 = 478888880597) :=
  ⟨by decide +kernel⟩


theorem part65_546 : piece 342 546 = 28544 :=
  piece_left (by decide) (by decide) maskProof204.down (checked_decode (c := 28544) (d := 27093) (by decide) countProof546.down).1

theorem part66_546 : piece 360 546 = 27093 :=
  piece_left (by decide) (by decide) maskProof186.down (checked_decode (c := 28544) (d := 27093) (by decide) countProof546.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof547 : PLift (checked 547 mask205 mask187 = 477060164083) :=
  ⟨by decide +kernel⟩


theorem part65_547 : piece 342 547 = 28435 :=
  piece_left (by decide) (by decide) maskProof205.down (checked_decode (c := 28435) (d := 27123) (by decide) countProof547.down).1

theorem part66_547 : piece 360 547 = 27123 :=
  piece_left (by decide) (by decide) maskProof187.down (checked_decode (c := 28435) (d := 27123) (by decide) countProof547.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof548 : PLift (checked 548 mask206 mask188 = 480046508738) :=
  ⟨by decide +kernel⟩


theorem part65_548 : piece 342 548 = 28613 :=
  piece_left (by decide) (by decide) maskProof206.down (checked_decode (c := 28613) (d := 27330) (by decide) countProof548.down).1

theorem part66_548 : piece 360 548 = 27330 :=
  piece_left (by decide) (by decide) maskProof188.down (checked_decode (c := 28613) (d := 27330) (by decide) countProof548.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof549 : PLift (checked 549 mask207 mask189 = 480700819928) :=
  ⟨by decide +kernel⟩


theorem part65_549 : piece 342 549 = 28652 :=
  piece_left (by decide) (by decide) maskProof207.down (checked_decode (c := 28652) (d := 27096) (by decide) countProof549.down).1

theorem part66_549 : piece 360 549 = 27096 :=
  piece_left (by decide) (by decide) maskProof189.down (checked_decode (c := 28652) (d := 27096) (by decide) countProof549.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof550 : PLift (checked 550 mask208 mask190 = 480499493217) :=
  ⟨by decide +kernel⟩


theorem part65_550 : piece 342 550 = 28640 :=
  piece_left (by decide) (by decide) maskProof208.down (checked_decode (c := 28640) (d := 26977) (by decide) countProof550.down).1

theorem part66_550 : piece 360 550 = 26977 :=
  piece_left (by decide) (by decide) maskProof190.down (checked_decode (c := 28640) (d := 26977) (by decide) countProof550.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof551 : PLift (checked 551 mask209 mask191 = 479090207008) :=
  ⟨by decide +kernel⟩


theorem part65_551 : piece 342 551 = 28556 :=
  piece_left (by decide) (by decide) maskProof209.down (checked_decode (c := 28556) (d := 26912) (by decide) countProof551.down).1

theorem part66_551 : piece 360 551 = 26912 :=
  piece_left (by decide) (by decide) maskProof191.down (checked_decode (c := 28556) (d := 26912) (by decide) countProof551.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof552 : PLift (checked 552 mask210 mask192 = 480163948948) :=
  ⟨by decide +kernel⟩


theorem part65_552 : piece 342 552 = 28620 :=
  piece_left (by decide) (by decide) maskProof210.down (checked_decode (c := 28620) (d := 27028) (by decide) countProof552.down).1

theorem part66_552 : piece 360 552 = 27028 :=
  piece_left (by decide) (by decide) maskProof192.down (checked_decode (c := 28620) (d := 27028) (by decide) countProof552.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof553 : PLift (checked 553 mask211 mask193 = 474929457620) :=
  ⟨by decide +kernel⟩


theorem part65_553 : piece 342 553 = 28308 :=
  piece_left (by decide) (by decide) maskProof211.down (checked_decode (c := 28308) (d := 27092) (by decide) countProof553.down).1

theorem part66_553 : piece 360 553 = 27092 :=
  piece_left (by decide) (by decide) maskProof193.down (checked_decode (c := 28308) (d := 27092) (by decide) countProof553.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof554 : PLift (checked 554 mask212 mask194 = 476405852567) :=
  ⟨by decide +kernel⟩


theorem part65_554 : piece 342 554 = 28396 :=
  piece_left (by decide) (by decide) maskProof212.down (checked_decode (c := 28396) (d := 27031) (by decide) countProof554.down).1

theorem part66_554 : piece 360 554 = 27031 :=
  piece_left (by decide) (by decide) maskProof194.down (checked_decode (c := 28396) (d := 27031) (by decide) countProof554.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof555 : PLift (checked 555 mask213 mask195 = 474275146012) :=
  ⟨by decide +kernel⟩


theorem part65_555 : piece 342 555 = 28269 :=
  piece_left (by decide) (by decide) maskProof213.down (checked_decode (c := 28269) (d := 26908) (by decide) countProof555.down).1

theorem part66_555 : piece 360 555 = 26908 :=
  piece_left (by decide) (by decide) maskProof195.down (checked_decode (c := 28269) (d := 26908) (by decide) countProof555.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof556 : PLift (checked 556 mask214 mask196 = 475181115688) :=
  ⟨by decide +kernel⟩


theorem part65_556 : piece 342 556 = 28323 :=
  piece_left (by decide) (by decide) maskProof214.down (checked_decode (c := 28323) (d := 26920) (by decide) countProof556.down).1

theorem part66_556 : piece 360 556 = 26920 :=
  piece_left (by decide) (by decide) maskProof196.down (checked_decode (c := 28323) (d := 26920) (by decide) countProof556.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof557 : PLift (checked 557 mask215 mask197 = 479727741230) :=
  ⟨by decide +kernel⟩


theorem part65_557 : piece 342 557 = 28594 :=
  piece_left (by decide) (by decide) maskProof215.down (checked_decode (c := 28594) (d := 26926) (by decide) countProof557.down).1

theorem part66_557 : piece 360 557 = 26926 :=
  piece_left (by decide) (by decide) maskProof197.down (checked_decode (c := 28594) (d := 26926) (by decide) countProof557.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof558 : PLift (checked 558 mask216 mask198 = 478553336246) :=
  ⟨by decide +kernel⟩


theorem part65_558 : piece 342 558 = 28524 :=
  piece_left (by decide) (by decide) maskProof216.down (checked_decode (c := 28524) (d := 27062) (by decide) countProof558.down).1

theorem part66_558 : piece 360 558 = 27062 :=
  piece_left (by decide) (by decide) maskProof198.down (checked_decode (c := 28524) (d := 27062) (by decide) countProof558.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof559 : PLift (checked 559 mask217 mask199 = 474325477630) :=
  ⟨by decide +kernel⟩


theorem part65_559 : piece 342 559 = 28272 :=
  piece_left (by decide) (by decide) maskProof217.down (checked_decode (c := 28272) (d := 26878) (by decide) countProof559.down).1

theorem part66_559 : piece 360 559 = 26878 :=
  piece_left (by decide) (by decide) maskProof199.down (checked_decode (c := 28272) (d := 26878) (by decide) countProof559.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof560 : PLift (checked 560 mask218 mask200 = 476556847400) :=
  ⟨by decide +kernel⟩


theorem part65_560 : piece 342 560 = 28405 :=
  piece_left (by decide) (by decide) maskProof218.down (checked_decode (c := 28405) (d := 26920) (by decide) countProof560.down).1

theorem part66_560 : piece 360 560 = 26920 :=
  piece_left (by decide) (by decide) maskProof200.down (checked_decode (c := 28405) (d := 26920) (by decide) countProof560.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof561 : PLift (checked 561 mask219 mask201 = 477345376526) :=
  ⟨by decide +kernel⟩


theorem part65_561 : piece 342 561 = 28452 :=
  piece_left (by decide) (by decide) maskProof219.down (checked_decode (c := 28452) (d := 26894) (by decide) countProof561.down).1

theorem part66_561 : piece 360 561 = 26894 :=
  piece_left (by decide) (by decide) maskProof201.down (checked_decode (c := 28452) (d := 26894) (by decide) countProof561.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof562 : PLift (checked 562 mask220 mask202 = 478435895627) :=
  ⟨by decide +kernel⟩


theorem part65_562 : piece 342 562 = 28517 :=
  piece_left (by decide) (by decide) maskProof220.down (checked_decode (c := 28517) (d := 26955) (by decide) countProof562.down).1

theorem part66_562 : piece 360 562 = 26955 :=
  piece_left (by decide) (by decide) maskProof202.down (checked_decode (c := 28517) (d := 26955) (by decide) countProof562.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof563 : PLift (checked 563 mask221 mask203 = 476724619537) :=
  ⟨by decide +kernel⟩


theorem part65_563 : piece 342 563 = 28415 :=
  piece_left (by decide) (by decide) maskProof221.down (checked_decode (c := 28415) (d := 26897) (by decide) countProof563.down).1

theorem part66_563 : piece 360 563 = 26897 :=
  piece_left (by decide) (by decide) maskProof203.down (checked_decode (c := 28415) (d := 26897) (by decide) countProof563.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof564 : PLift (checked 564 mask222 mask204 = 481942333791) :=
  ⟨by decide +kernel⟩


theorem part65_564 : piece 342 564 = 28726 :=
  piece_left (by decide) (by decide) maskProof222.down (checked_decode (c := 28726) (d := 26975) (by decide) countProof564.down).1

theorem part66_564 : piece 360 564 = 26975 :=
  piece_left (by decide) (by decide) maskProof204.down (checked_decode (c := 28726) (d := 26975) (by decide) countProof564.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof565 : PLift (checked 565 mask223 mask205 = 474442918214) :=
  ⟨by decide +kernel⟩


theorem part65_565 : piece 342 565 = 28279 :=
  piece_left (by decide) (by decide) maskProof223.down (checked_decode (c := 28279) (d := 26950) (by decide) countProof565.down).1

theorem part66_565 : piece 360 565 = 26950 :=
  piece_left (by decide) (by decide) maskProof205.down (checked_decode (c := 28279) (d := 26950) (by decide) countProof565.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof566 : PLift (checked 566 mask224 mask206 = 474744908051) :=
  ⟨by decide +kernel⟩


theorem part65_566 : piece 342 566 = 28297 :=
  piece_left (by decide) (by decide) maskProof224.down (checked_decode (c := 28297) (d := 26899) (by decide) countProof566.down).1

theorem part66_566 : piece 360 566 = 26899 :=
  piece_left (by decide) (by decide) maskProof206.down (checked_decode (c := 28297) (d := 26899) (by decide) countProof566.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof567 : PLift (checked 567 mask225 mask207 = 475449551147) :=
  ⟨by decide +kernel⟩


theorem part65_567 : piece 342 567 = 28339 :=
  piece_left (by decide) (by decide) maskProof225.down (checked_decode (c := 28339) (d := 26923) (by decide) countProof567.down).1

theorem part66_567 : piece 360 567 = 26923 :=
  piece_left (by decide) (by decide) maskProof207.down (checked_decode (c := 28339) (d := 26923) (by decide) countProof567.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof568 : PLift (checked 568 mask226 mask208 = 474828794257) :=
  ⟨by decide +kernel⟩


theorem part65_568 : piece 342 568 = 28302 :=
  piece_left (by decide) (by decide) maskProof226.down (checked_decode (c := 28302) (d := 27025) (by decide) countProof568.down).1

theorem part66_568 : piece 360 568 = 27025 :=
  piece_left (by decide) (by decide) maskProof208.down (checked_decode (c := 28302) (d := 27025) (by decide) countProof568.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof569 : PLift (checked 569 mask227 mask209 = 473117518078) :=
  ⟨by decide +kernel⟩


theorem part65_569 : piece 342 569 = 28200 :=
  piece_left (by decide) (by decide) maskProof227.down (checked_decode (c := 28200) (d := 26878) (by decide) countProof569.down).1

theorem part66_569 : piece 360 569 = 26878 :=
  piece_left (by decide) (by decide) maskProof209.down (checked_decode (c := 28200) (d := 26878) (by decide) countProof569.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof570 : PLift (checked 570 mask228 mask210 = 478335232295) :=
  ⟨by decide +kernel⟩


theorem part65_570 : piece 342 570 = 28511 :=
  piece_left (by decide) (by decide) maskProof228.down (checked_decode (c := 28511) (d := 26919) (by decide) countProof570.down).1

theorem part66_570 : piece 360 570 = 26919 :=
  piece_left (by decide) (by decide) maskProof210.down (checked_decode (c := 28511) (d := 26919) (by decide) countProof570.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof571 : PLift (checked 571 mask229 mask211 = 473906047266) :=
  ⟨by decide +kernel⟩


theorem part65_571 : piece 342 571 = 28247 :=
  piece_left (by decide) (by decide) maskProof229.down (checked_decode (c := 28247) (d := 26914) (by decide) countProof571.down).1

theorem part66_571 : piece 360 571 = 26914 :=
  piece_left (by decide) (by decide) maskProof211.down (checked_decode (c := 28247) (d := 26914) (by decide) countProof571.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof572 : PLift (checked 572 mask230 mask212 = 480482715875) :=
  ⟨by decide +kernel⟩


theorem part65_572 : piece 342 572 = 28639 :=
  piece_left (by decide) (by decide) maskProof230.down (checked_decode (c := 28639) (d := 26851) (by decide) countProof572.down).1

theorem part66_572 : piece 360 572 = 26851 :=
  piece_left (by decide) (by decide) maskProof212.down (checked_decode (c := 28639) (d := 26851) (by decide) countProof572.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof573 : PLift (checked 573 mask231 mask213 = 472731642137) :=
  ⟨by decide +kernel⟩


theorem part65_573 : piece 342 573 = 28177 :=
  piece_left (by decide) (by decide) maskProof231.down (checked_decode (c := 28177) (d := 26905) (by decide) countProof573.down).1

theorem part66_573 : piece 360 573 = 26905 :=
  piece_left (by decide) (by decide) maskProof213.down (checked_decode (c := 28177) (d := 26905) (by decide) countProof573.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof574 : PLift (checked 574 mask232 mask214 = 470802262278) :=
  ⟨by decide +kernel⟩


theorem part65_574 : piece 342 574 = 28062 :=
  piece_left (by decide) (by decide) maskProof232.down (checked_decode (c := 28062) (d := 26886) (by decide) countProof574.down).1

theorem part66_574 : piece 360 574 = 26886 :=
  piece_left (by decide) (by decide) maskProof214.down (checked_decode (c := 28062) (d := 26886) (by decide) countProof574.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof575 : PLift (checked 575 mask233 mask215 = 475667654777) :=
  ⟨by decide +kernel⟩


theorem part65_575 : piece 342 575 = 28352 :=
  piece_left (by decide) (by decide) maskProof233.down (checked_decode (c := 28352) (d := 26745) (by decide) countProof575.down).1

theorem part66_575 : piece 360 575 = 26745 :=
  piece_left (by decide) (by decide) maskProof215.down (checked_decode (c := 28352) (d := 26745) (by decide) countProof575.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof576 : PLift (checked 576 mask234 mask216 = 475013343493) :=
  ⟨by decide +kernel⟩


theorem part65_576 : piece 342 576 = 28313 :=
  piece_left (by decide) (by decide) maskProof234.down (checked_decode (c := 28313) (d := 26885) (by decide) countProof576.down).1

theorem part66_576 : piece 360 576 = 26885 :=
  piece_left (by decide) (by decide) maskProof216.down (checked_decode (c := 28313) (d := 26885) (by decide) countProof576.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof577 : PLift (checked 577 mask235 mask217 = 473453062364) :=
  ⟨by decide +kernel⟩


theorem part65_577 : piece 342 577 = 28220 :=
  piece_left (by decide) (by decide) maskProof235.down (checked_decode (c := 28220) (d := 26844) (by decide) countProof577.down).1

theorem part66_577 : piece 360 577 = 26844 :=
  piece_left (by decide) (by decide) maskProof217.down (checked_decode (c := 28220) (d := 26844) (by decide) countProof577.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof578 : PLift (checked 578 mask236 mask218 = 472714864677) :=
  ⟨by decide +kernel⟩


theorem part65_578 : piece 342 578 = 28176 :=
  piece_left (by decide) (by decide) maskProof236.down (checked_decode (c := 28176) (d := 26661) (by decide) countProof578.down).1

theorem part66_578 : piece 360 578 = 26661 :=
  piece_left (by decide) (by decide) maskProof218.down (checked_decode (c := 28176) (d := 26661) (by decide) countProof578.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof579 : PLift (checked 579 mask237 mask219 = 476875614469) :=
  ⟨by decide +kernel⟩


theorem part65_579 : piece 342 579 = 28424 :=
  piece_left (by decide) (by decide) maskProof237.down (checked_decode (c := 28424) (d := 26885) (by decide) countProof579.down).1

theorem part66_579 : piece 360 579 = 26885 :=
  piece_left (by decide) (by decide) maskProof219.down (checked_decode (c := 28424) (d := 26885) (by decide) countProof579.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof580 : PLift (checked 580 mask238 mask220 = 471674677407) :=
  ⟨by decide +kernel⟩


theorem part65_580 : piece 342 580 = 28114 :=
  piece_left (by decide) (by decide) maskProof238.down (checked_decode (c := 28114) (d := 26783) (by decide) countProof580.down).1

theorem part66_580 : piece 360 580 = 26783 :=
  piece_left (by decide) (by decide) maskProof220.down (checked_decode (c := 28114) (d := 26783) (by decide) countProof580.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof581 : PLift (checked 581 mask239 mask221 = 474174482512) :=
  ⟨by decide +kernel⟩


theorem part65_581 : piece 342 581 = 28263 :=
  piece_left (by decide) (by decide) maskProof239.down (checked_decode (c := 28263) (d := 26704) (by decide) countProof581.down).1

theorem part66_581 : piece 360 581 = 26704 :=
  piece_left (by decide) (by decide) maskProof221.down (checked_decode (c := 28263) (d := 26704) (by decide) countProof581.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof582 : PLift (checked 582 mask240 mask222 = 474493249776) :=
  ⟨by decide +kernel⟩


theorem part65_582 : piece 342 582 = 28282 :=
  piece_left (by decide) (by decide) maskProof240.down (checked_decode (c := 28282) (d := 26864) (by decide) countProof582.down).1

theorem part66_582 : piece 360 582 = 26864 :=
  piece_left (by decide) (by decide) maskProof222.down (checked_decode (c := 28282) (d := 26864) (by decide) countProof582.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof583 : PLift (checked 583 mask241 mask223 = 471339133118) :=
  ⟨by decide +kernel⟩


theorem part65_583 : piece 342 583 = 28094 :=
  piece_left (by decide) (by decide) maskProof241.down (checked_decode (c := 28094) (d := 26814) (by decide) countProof583.down).1

theorem part66_583 : piece 360 583 = 26814 :=
  piece_left (by decide) (by decide) maskProof223.down (checked_decode (c := 28094) (d := 26814) (by decide) countProof583.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof584 : PLift (checked 584 mask242 mask224 = 474560358573) :=
  ⟨by decide +kernel⟩


theorem part65_584 : piece 342 584 = 28286 :=
  piece_left (by decide) (by decide) maskProof242.down (checked_decode (c := 28286) (d := 26797) (by decide) countProof584.down).1

theorem part66_584 : piece 360 584 = 26797 :=
  piece_left (by decide) (by decide) maskProof224.down (checked_decode (c := 28286) (d := 26797) (by decide) countProof584.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof585 : PLift (checked 585 mask243 mask225 = 475063674906) :=
  ⟨by decide +kernel⟩


theorem part65_585 : piece 342 585 = 28316 :=
  piece_left (by decide) (by decide) maskProof243.down (checked_decode (c := 28316) (d := 26650) (by decide) countProof585.down).1

theorem part66_585 : piece 360 585 = 26650 :=
  piece_left (by decide) (by decide) maskProof225.down (checked_decode (c := 28316) (d := 26650) (by decide) countProof585.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof586 : PLift (checked 586 mask244 mask226 = 473805384032) :=
  ⟨by decide +kernel⟩


theorem part65_586 : piece 342 586 = 28241 :=
  piece_left (by decide) (by decide) maskProof244.down (checked_decode (c := 28241) (d := 26976) (by decide) countProof586.down).1

theorem part66_586 : piece 360 586 = 26976 :=
  piece_left (by decide) (by decide) maskProof226.down (checked_decode (c := 28241) (d := 26976) (by decide) countProof586.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof587 : PLift (checked 587 mask245 mask227 = 469476862038) :=
  ⟨by decide +kernel⟩


theorem part65_587 : piece 342 587 = 27983 :=
  piece_left (by decide) (by decide) maskProof245.down (checked_decode (c := 27983) (d := 26710) (by decide) countProof587.down).1

theorem part66_587 : piece 360 587 = 26710 :=
  piece_left (by decide) (by decide) maskProof227.down (checked_decode (c := 27983) (d := 26710) (by decide) countProof587.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof588 : PLift (checked 588 mask246 mask228 = 471423019109) :=
  ⟨by decide +kernel⟩


theorem part65_588 : piece 342 588 = 28099 :=
  piece_left (by decide) (by decide) maskProof246.down (checked_decode (c := 28099) (d := 26725) (by decide) countProof588.down).1

theorem part66_588 : piece 360 588 = 26725 :=
  piece_left (by decide) (by decide) maskProof228.down (checked_decode (c := 28099) (d := 26725) (by decide) countProof588.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof589 : PLift (checked 589 mask247 mask229 = 472614201274) :=
  ⟨by decide +kernel⟩


theorem part65_589 : piece 342 589 = 28170 :=
  piece_left (by decide) (by decide) maskProof247.down (checked_decode (c := 28170) (d := 26554) (by decide) countProof589.down).1

theorem part66_589 : piece 360 589 = 26554 :=
  piece_left (by decide) (by decide) maskProof229.down (checked_decode (c := 28170) (d := 26554) (by decide) countProof589.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof590 : PLift (checked 590 mask248 mask230 = 470433163456) :=
  ⟨by decide +kernel⟩


theorem part65_590 : piece 342 590 = 28040 :=
  piece_left (by decide) (by decide) maskProof248.down (checked_decode (c := 28040) (d := 26816) (by decide) countProof590.down).1

theorem part66_590 : piece 360 590 = 26816 :=
  piece_left (by decide) (by decide) maskProof230.down (checked_decode (c := 28040) (d := 26816) (by decide) countProof590.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof591 : PLift (checked 591 mask249 mask231 = 471574013921) :=
  ⟨by decide +kernel⟩


theorem part65_591 : piece 342 591 = 28108 :=
  piece_left (by decide) (by decide) maskProof249.down (checked_decode (c := 28108) (d := 26593) (by decide) countProof591.down).1

theorem part66_591 : piece 360 591 = 26593 :=
  piece_left (by decide) (by decide) maskProof231.down (checked_decode (c := 28108) (d := 26593) (by decide) countProof591.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof592 : PLift (checked 592 mask250 mask232 = 472328988719) :=
  ⟨by decide +kernel⟩


theorem part65_592 : piece 342 592 = 28153 :=
  piece_left (by decide) (by decide) maskProof250.down (checked_decode (c := 28153) (d := 26671) (by decide) countProof592.down).1

theorem part66_592 : piece 360 592 = 26671 :=
  piece_left (by decide) (by decide) maskProof232.down (checked_decode (c := 28153) (d := 26671) (by decide) countProof592.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof593 : PLift (checked 593 mask251 mask233 = 472966523000) :=
  ⟨by decide +kernel⟩


theorem part65_593 : piece 342 593 = 28191 :=
  piece_left (by decide) (by decide) maskProof251.down (checked_decode (c := 28191) (d := 26744) (by decide) countProof593.down).1

theorem part66_593 : piece 360 593 = 26744 :=
  piece_left (by decide) (by decide) maskProof233.down (checked_decode (c := 28191) (d := 26744) (by decide) countProof593.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof594 : PLift (checked 594 mask252 mask234 = 471087474819) :=
  ⟨by decide +kernel⟩


theorem part65_594 : piece 342 594 = 28079 :=
  piece_left (by decide) (by decide) maskProof252.down (checked_decode (c := 28079) (d := 26755) (by decide) countProof594.down).1

theorem part66_594 : piece 360 594 = 26755 :=
  piece_left (by decide) (by decide) maskProof234.down (checked_decode (c := 28079) (d := 26755) (by decide) countProof594.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof595 : PLift (checked 595 mask253 mask235 = 473536948460) :=
  ⟨by decide +kernel⟩


theorem part65_595 : piece 342 595 = 28225 :=
  piece_left (by decide) (by decide) maskProof253.down (checked_decode (c := 28225) (d := 26860) (by decide) countProof595.down).1

theorem part66_595 : piece 360 595 = 26860 :=
  piece_left (by decide) (by decide) maskProof235.down (checked_decode (c := 28225) (d := 26860) (by decide) countProof595.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof596 : PLift (checked 596 mask254 mask236 = 471339132951) :=
  ⟨by decide +kernel⟩


theorem part65_596 : piece 342 596 = 28094 :=
  piece_left (by decide) (by decide) maskProof254.down (checked_decode (c := 28094) (d := 26647) (by decide) countProof596.down).1

theorem part66_596 : piece 360 596 = 26647 :=
  piece_left (by decide) (by decide) maskProof236.down (checked_decode (c := 28094) (d := 26647) (by decide) countProof596.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof597 : PLift (checked 597 mask255 mask237 = 471607568474) :=
  ⟨by decide +kernel⟩


theorem part65_597 : piece 342 597 = 28110 :=
  piece_left (by decide) (by decide) maskProof255.down (checked_decode (c := 28110) (d := 26714) (by decide) countProof597.down).1

theorem part66_597 : piece 360 597 = 26714 :=
  piece_left (by decide) (by decide) maskProof237.down (checked_decode (c := 28110) (d := 26714) (by decide) countProof597.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof598 : PLift (checked 598 mask256 mask238 = 468419897405) :=
  ⟨by decide +kernel⟩


theorem part65_598 : piece 342 598 = 27920 :=
  piece_left (by decide) (by decide) maskProof256.down (checked_decode (c := 27920) (d := 26685) (by decide) countProof598.down).1

theorem part66_598 : piece 360 598 = 26685 :=
  piece_left (by decide) (by decide) maskProof238.down (checked_decode (c := 27920) (d := 26685) (by decide) countProof598.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof599 : PLift (checked 599 mask257 mask239 = 474208036766) :=
  ⟨by decide +kernel⟩


theorem part65_599 : piece 342 599 = 28265 :=
  piece_left (by decide) (by decide) maskProof257.down (checked_decode (c := 28265) (d := 26526) (by decide) countProof599.down).1

theorem part66_599 : piece 360 599 = 26526 :=
  piece_left (by decide) (by decide) maskProof239.down (checked_decode (c := 28265) (d := 26526) (by decide) countProof599.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof600 : PLift (checked 600 mask258 mask240 = 471037143008) :=
  ⟨by decide +kernel⟩


theorem part65_600 : piece 342 600 = 28076 :=
  piece_left (by decide) (by decide) maskProof258.down (checked_decode (c := 28076) (d := 26592) (by decide) countProof600.down).1

theorem part66_600 : piece 360 600 = 26592 :=
  piece_left (by decide) (by decide) maskProof240.down (checked_decode (c := 28076) (d := 26592) (by decide) countProof600.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof601 : PLift (checked 601 mask259 mask241 = 475415996159) :=
  ⟨by decide +kernel⟩


theorem part65_601 : piece 342 601 = 28337 :=
  piece_left (by decide) (by decide) maskProof259.down (checked_decode (c := 28337) (d := 26367) (by decide) countProof601.down).1

theorem part66_601 : piece 360 601 = 26367 :=
  piece_left (by decide) (by decide) maskProof241.down (checked_decode (c := 28337) (d := 26367) (by decide) countProof601.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof602 : PLift (checked 602 mask260 mask242 = 471137806667) :=
  ⟨by decide +kernel⟩


theorem part65_602 : piece 342 602 = 28082 :=
  piece_left (by decide) (by decide) maskProof260.down (checked_decode (c := 28082) (d := 26955) (by decide) countProof602.down).1

theorem part66_602 : piece 360 602 = 26955 :=
  piece_left (by decide) (by decide) maskProof242.down (checked_decode (c := 28082) (d := 26955) (by decide) countProof602.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof603 : PLift (checked 603 mask261 mask243 = 467883026499) :=
  ⟨by decide +kernel⟩


theorem part65_603 : piece 342 603 = 27888 :=
  piece_left (by decide) (by decide) maskProof261.down (checked_decode (c := 27888) (d := 26691) (by decide) countProof603.down).1

theorem part66_603 : piece 360 603 = 26691 :=
  piece_left (by decide) (by decide) maskProof243.down (checked_decode (c := 27888) (d := 26691) (by decide) countProof603.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof604 : PLift (checked 604 mask262 mask244 = 472530315120) :=
  ⟨by decide +kernel⟩


theorem part65_604 : piece 342 604 = 28165 :=
  piece_left (by decide) (by decide) maskProof262.down (checked_decode (c := 28165) (d := 26480) (by decide) countProof604.down).1

theorem part66_604 : piece 360 604 = 26480 :=
  piece_left (by decide) (by decide) maskProof244.down (checked_decode (c := 28165) (d := 26480) (by decide) countProof604.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof605 : PLift (checked 605 mask263 mask245 = 468436674311) :=
  ⟨by decide +kernel⟩


theorem part65_605 : piece 342 605 = 27921 :=
  piece_left (by decide) (by decide) maskProof263.down (checked_decode (c := 27921) (d := 26375) (by decide) countProof605.down).1

theorem part66_605 : piece 360 605 = 26375 :=
  piece_left (by decide) (by decide) maskProof245.down (checked_decode (c := 27921) (d := 26375) (by decide) countProof605.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof606 : PLift (checked 606 mask264 mask246 = 468973545320) :=
  ⟨by decide +kernel⟩


theorem part65_606 : piece 342 606 = 27953 :=
  piece_left (by decide) (by decide) maskProof264.down (checked_decode (c := 27953) (d := 26472) (by decide) countProof606.down).1

theorem part66_606 : piece 360 606 = 26472 :=
  piece_left (by decide) (by decide) maskProof246.down (checked_decode (c := 27953) (d := 26472) (by decide) countProof606.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof607 : PLift (checked 607 mask265 mask247 = 470416385957) :=
  ⟨by decide +kernel⟩


theorem part65_607 : piece 342 607 = 28039 :=
  piece_left (by decide) (by decide) maskProof265.down (checked_decode (c := 28039) (d := 26533) (by decide) countProof607.down).1

theorem part66_607 : piece 360 607 = 26533 :=
  piece_left (by decide) (by decide) maskProof247.down (checked_decode (c := 28039) (d := 26533) (by decide) countProof607.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof608 : PLift (checked 608 mask266 mask248 = 470869370590) :=
  ⟨by decide +kernel⟩


theorem part65_608 : piece 342 608 = 28066 :=
  piece_left (by decide) (by decide) maskProof266.down (checked_decode (c := 28066) (d := 26334) (by decide) countProof608.down).1

theorem part66_608 : piece 360 608 = 26334 :=
  piece_left (by decide) (by decide) maskProof248.down (checked_decode (c := 28066) (d := 26334) (by decide) countProof608.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof609 : PLift (checked 609 mask267 mask249 = 471506905131) :=
  ⟨by decide +kernel⟩


theorem part65_609 : piece 342 609 = 28104 :=
  piece_left (by decide) (by decide) maskProof267.down (checked_decode (c := 28104) (d := 26667) (by decide) countProof609.down).1

theorem part66_609 : piece 360 609 = 26667 :=
  piece_left (by decide) (by decide) maskProof249.down (checked_decode (c := 28104) (d := 26667) (by decide) countProof609.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof610 : PLift (checked 610 mask268 mask250 = 471926335230) :=
  ⟨by decide +kernel⟩


theorem part65_610 : piece 342 610 = 28129 :=
  piece_left (by decide) (by decide) maskProof268.down (checked_decode (c := 28129) (d := 26366) (by decide) countProof610.down).1

theorem part66_610 : piece 360 610 = 26366 :=
  piece_left (by decide) (by decide) maskProof250.down (checked_decode (c := 28129) (d := 26366) (by decide) countProof610.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof611 : PLift (checked 611 mask269 mask251 = 474912679911) :=
  ⟨by decide +kernel⟩


theorem part65_611 : piece 342 611 = 28307 :=
  piece_left (by decide) (by decide) maskProof269.down (checked_decode (c := 28307) (d := 26599) (by decide) countProof611.down).1

theorem part66_611 : piece 360 611 = 26599 :=
  piece_left (by decide) (by decide) maskProof251.down (checked_decode (c := 28307) (d := 26599) (by decide) countProof611.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof612 : PLift (checked 612 mask270 mask252 = 472714864682) :=
  ⟨by decide +kernel⟩


theorem part65_612 : piece 342 612 = 28176 :=
  piece_left (by decide) (by decide) maskProof270.down (checked_decode (c := 28176) (d := 26666) (by decide) countProof612.down).1

theorem part66_612 : piece 360 612 = 26666 :=
  piece_left (by decide) (by decide) maskProof252.down (checked_decode (c := 28176) (d := 26666) (by decide) countProof612.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof613 : PLift (checked 613 mask271 mask253 = 467832694812) :=
  ⟨by decide +kernel⟩


theorem part65_613 : piece 342 613 = 27885 :=
  piece_left (by decide) (by decide) maskProof271.down (checked_decode (c := 27885) (d := 26652) (by decide) countProof613.down).1

theorem part66_613 : piece 360 613 = 26652 :=
  piece_left (by decide) (by decide) maskProof253.down (checked_decode (c := 27885) (d := 26652) (by decide) countProof613.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof614 : PLift (checked 614 mask272 mask254 = 472328988694) :=
  ⟨by decide +kernel⟩


theorem part65_614 : piece 342 614 = 28153 :=
  piece_left (by decide) (by decide) maskProof272.down (checked_decode (c := 28153) (d := 26646) (by decide) countProof614.down).1

theorem part66_614 : piece 360 614 = 26646 :=
  piece_left (by decide) (by decide) maskProof254.down (checked_decode (c := 28153) (d := 26646) (by decide) countProof614.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof615 : PLift (checked 615 mask273 mask255 = 469342644013) :=
  ⟨by decide +kernel⟩


theorem part65_615 : piece 342 615 = 27975 :=
  piece_left (by decide) (by decide) maskProof273.down (checked_decode (c := 27975) (d := 26413) (by decide) countProof615.down).1

theorem part66_615 : piece 360 615 = 26413 :=
  piece_left (by decide) (by decide) maskProof255.down (checked_decode (c := 27975) (d := 26413) (by decide) countProof615.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof616 : PLift (checked 616 mask274 mask256 = 469963400965) :=
  ⟨by decide +kernel⟩


theorem part65_616 : piece 342 616 = 28012 :=
  piece_left (by decide) (by decide) maskProof274.down (checked_decode (c := 28012) (d := 26373) (by decide) countProof616.down).1

theorem part66_616 : piece 360 616 = 26373 :=
  piece_left (by decide) (by decide) maskProof256.down (checked_decode (c := 28012) (d := 26373) (by decide) countProof616.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof617 : PLift (checked 617 mask275 mask257 = 471792117771) :=
  ⟨by decide +kernel⟩


theorem part65_617 : piece 342 617 = 28121 :=
  piece_left (by decide) (by decide) maskProof275.down (checked_decode (c := 28121) (d := 26635) (by decide) countProof617.down).1

theorem part66_617 : piece 360 617 = 26635 :=
  piece_left (by decide) (by decide) maskProof257.down (checked_decode (c := 28121) (d := 26635) (by decide) countProof617.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof618 : PLift (checked 618 mask276 mask258 = 471238469511) :=
  ⟨by decide +kernel⟩


theorem part65_618 : piece 342 618 = 28088 :=
  piece_left (by decide) (by decide) maskProof276.down (checked_decode (c := 28088) (d := 26503) (by decide) countProof618.down).1

theorem part66_618 : piece 360 618 = 26503 :=
  piece_left (by decide) (by decide) maskProof258.down (checked_decode (c := 28088) (d := 26503) (by decide) countProof618.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof619 : PLift (checked 619 mask277 mask259 = 468772218713) :=
  ⟨by decide +kernel⟩


theorem part65_619 : piece 342 619 = 27941 :=
  piece_left (by decide) (by decide) maskProof277.down (checked_decode (c := 27941) (d := 26457) (by decide) countProof619.down).1

theorem part66_619 : piece 360 619 = 26457 :=
  piece_left (by decide) (by decide) maskProof259.down (checked_decode (c := 27941) (d := 26457) (by decide) countProof619.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof620 : PLift (checked 620 mask278 mask260 = 473453062214) :=
  ⟨by decide +kernel⟩


theorem part65_620 : piece 342 620 = 28220 :=
  piece_left (by decide) (by decide) maskProof278.down (checked_decode (c := 28220) (d := 26694) (by decide) countProof620.down).1

theorem part66_620 : piece 360 620 = 26694 :=
  piece_left (by decide) (by decide) maskProof260.down (checked_decode (c := 28220) (d := 26694) (by decide) countProof620.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof621 : PLift (checked 621 mask279 mask261 = 470567380850) :=
  ⟨by decide +kernel⟩


theorem part65_621 : piece 342 621 = 28048 :=
  piece_left (by decide) (by decide) maskProof279.down (checked_decode (c := 28048) (d := 26482) (by decide) countProof621.down).1

theorem part66_621 : piece 360 621 = 26482 :=
  piece_left (by decide) (by decide) maskProof261.down (checked_decode (c := 28048) (d := 26482) (by decide) countProof621.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof622 : PLift (checked 622 mask280 mask262 = 469560747698) :=
  ⟨by decide +kernel⟩


theorem part65_622 : piece 342 622 = 27988 :=
  piece_left (by decide) (by decide) maskProof280.down (checked_decode (c := 27988) (d := 26290) (by decide) countProof622.down).1

theorem part66_622 : piece 360 622 = 26290 :=
  piece_left (by decide) (by decide) maskProof262.down (checked_decode (c := 27988) (d := 26290) (by decide) countProof622.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof623 : PLift (checked 623 mask281 mask263 = 469258757816) :=
  ⟨by decide +kernel⟩


theorem part65_623 : piece 342 623 = 27970 :=
  piece_left (by decide) (by decide) maskProof281.down (checked_decode (c := 27970) (d := 26296) (by decide) countProof623.down).1

theorem part66_623 : piece 360 623 = 26296 :=
  piece_left (by decide) (by decide) maskProof263.down (checked_decode (c := 27970) (d := 26296) (by decide) countProof623.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof624 : PLift (checked 624 mask282 mask264 = 468856104981) :=
  ⟨by decide +kernel⟩


theorem part65_624 : piece 342 624 = 27946 :=
  piece_left (by decide) (by decide) maskProof282.down (checked_decode (c := 27946) (d := 26645) (by decide) countProof624.down).1

theorem part66_624 : piece 360 624 = 26645 :=
  piece_left (by decide) (by decide) maskProof264.down (checked_decode (c := 27946) (d := 26645) (by decide) countProof624.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof625 : PLift (checked 625 mask283 mask265 = 465802651520) :=
  ⟨by decide +kernel⟩


theorem part65_625 : piece 342 625 = 27764 :=
  piece_left (by decide) (by decide) maskProof283.down (checked_decode (c := 27764) (d := 26496) (by decide) countProof625.down).1

theorem part66_625 : piece 360 625 = 26496 :=
  piece_left (by decide) (by decide) maskProof265.down (checked_decode (c := 27764) (d := 26496) (by decide) countProof625.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof626 : PLift (checked 626 mask284 mask266 = 467094497116) :=
  ⟨by decide +kernel⟩


theorem part65_626 : piece 342 626 = 27841 :=
  piece_left (by decide) (by decide) maskProof284.down (checked_decode (c := 27841) (d := 26460) (by decide) countProof626.down).1

theorem part66_626 : piece 360 626 = 26460 :=
  piece_left (by decide) (by decide) maskProof266.down (checked_decode (c := 27841) (d := 26460) (by decide) countProof626.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof627 : PLift (checked 627 mask285 mask267 = 468621223728) :=
  ⟨by decide +kernel⟩


theorem part65_627 : piece 342 627 = 27932 :=
  piece_left (by decide) (by decide) maskProof285.down (checked_decode (c := 27932) (d := 26416) (by decide) countProof627.down).1

theorem part66_627 : piece 360 627 = 26416 :=
  piece_left (by decide) (by decide) maskProof267.down (checked_decode (c := 27932) (d := 26416) (by decide) countProof627.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof628 : PLift (checked 628 mask286 mask268 = 465718765295) :=
  ⟨by decide +kernel⟩


theorem part65_628 : piece 342 628 = 27759 :=
  piece_left (by decide) (by decide) maskProof286.down (checked_decode (c := 27759) (d := 26351) (by decide) countProof628.down).1

theorem part66_628 : piece 360 628 = 26351 :=
  piece_left (by decide) (by decide) maskProof268.down (checked_decode (c := 27759) (d := 26351) (by decide) countProof628.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof629 : PLift (checked 629 mask287 mask269 = 466440185748) :=
  ⟨by decide +kernel⟩


theorem part65_629 : piece 342 629 = 27802 :=
  piece_left (by decide) (by decide) maskProof287.down (checked_decode (c := 27802) (d := 26516) (by decide) countProof629.down).1

theorem part66_629 : piece 360 629 = 26516 :=
  piece_left (by decide) (by decide) maskProof269.down (checked_decode (c := 27802) (d := 26516) (by decide) countProof629.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof630 : PLift (checked 630 mask288 mask270 = 468990322717) :=
  ⟨by decide +kernel⟩


theorem part65_630 : piece 342 630 = 27954 :=
  piece_left (by decide) (by decide) maskProof288.down (checked_decode (c := 27954) (d := 26653) (by decide) countProof630.down).1

theorem part66_630 : piece 360 630 = 26653 :=
  piece_left (by decide) (by decide) maskProof270.down (checked_decode (c := 27954) (d := 26653) (by decide) countProof630.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof631 : PLift (checked 631 mask289 mask271 = 470533826383) :=
  ⟨by decide +kernel⟩


theorem part65_631 : piece 342 631 = 28046 :=
  piece_left (by decide) (by decide) maskProof289.down (checked_decode (c := 28046) (d := 26447) (by decide) countProof631.down).1

theorem part66_631 : piece 360 631 = 26447 :=
  piece_left (by decide) (by decide) maskProof271.down (checked_decode (c := 28046) (d := 26447) (by decide) countProof631.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof632 : PLift (checked 632 mask290 mask272 = 466960279444) :=
  ⟨by decide +kernel⟩


theorem part65_632 : piece 342 632 = 27833 :=
  piece_left (by decide) (by decide) maskProof290.down (checked_decode (c := 27833) (d := 26516) (by decide) countProof632.down).1

theorem part66_632 : piece 360 632 = 26516 :=
  piece_left (by decide) (by decide) maskProof272.down (checked_decode (c := 27833) (d := 26516) (by decide) countProof632.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof633 : PLift (checked 633 mask291 mask273 = 466842838794) :=
  ⟨by decide +kernel⟩


theorem part65_633 : piece 342 633 = 27826 :=
  piece_left (by decide) (by decide) maskProof291.down (checked_decode (c := 27826) (d := 26378) (by decide) countProof633.down).1

theorem part66_633 : piece 360 633 = 26378 :=
  piece_left (by decide) (by decide) maskProof273.down (checked_decode (c := 27826) (d := 26378) (by decide) countProof633.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof634 : PLift (checked 634 mask292 mask274 = 461977445913) :=
  ⟨by decide +kernel⟩


theorem part65_634 : piece 342 634 = 27536 :=
  piece_left (by decide) (by decide) maskProof292.down (checked_decode (c := 27536) (d := 26137) (by decide) countProof634.down).1

theorem part66_634 : piece 360 634 = 26137 :=
  piece_left (by decide) (by decide) maskProof274.down (checked_decode (c := 27536) (d := 26137) (by decide) countProof634.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof635 : PLift (checked 635 mask293 mask275 = 465668433808) :=
  ⟨by decide +kernel⟩


theorem part65_635 : piece 342 635 = 27756 :=
  piece_left (by decide) (by decide) maskProof293.down (checked_decode (c := 27756) (d := 26512) (by decide) countProof635.down).1

theorem part66_635 : piece 360 635 = 26512 :=
  piece_left (by decide) (by decide) maskProof275.down (checked_decode (c := 27756) (d := 26512) (by decide) countProof635.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof636 : PLift (checked 636 mask294 mask276 = 471188137496) :=
  ⟨by decide +kernel⟩


theorem part65_636 : piece 342 636 = 28085 :=
  piece_left (by decide) (by decide) maskProof294.down (checked_decode (c := 28085) (d := 26136) (by decide) countProof636.down).1

theorem part66_636 : piece 360 636 = 26136 :=
  piece_left (by decide) (by decide) maskProof276.down (checked_decode (c := 28085) (d := 26136) (by decide) countProof636.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof637 : PLift (checked 637 mask295 mask277 = 467849471755) :=
  ⟨by decide +kernel⟩


theorem part65_637 : piece 342 637 = 27886 :=
  piece_left (by decide) (by decide) maskProof295.down (checked_decode (c := 27886) (d := 26379) (by decide) countProof637.down).1

theorem part66_637 : piece 360 637 = 26379 :=
  piece_left (by decide) (by decide) maskProof277.down (checked_decode (c := 27886) (d := 26379) (by decide) countProof637.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof638 : PLift (checked 638 mask296 mask278 = 464359810911) :=
  ⟨by decide +kernel⟩


theorem part65_638 : piece 342 638 = 27678 :=
  piece_left (by decide) (by decide) maskProof296.down (checked_decode (c := 27678) (d := 26463) (by decide) countProof638.down).1

theorem part66_638 : piece 360 638 = 26463 :=
  piece_left (by decide) (by decide) maskProof278.down (checked_decode (c := 27678) (d := 26463) (by decide) countProof638.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof639 : PLift (checked 639 mask297 mask279 = 469241980652) :=
  ⟨by decide +kernel⟩


theorem part65_639 : piece 342 639 = 27969 :=
  piece_left (by decide) (by decide) maskProof297.down (checked_decode (c := 27969) (d := 26348) (by decide) countProof639.down).1

theorem part66_639 : piece 360 639 = 26348 :=
  piece_left (by decide) (by decide) maskProof279.down (checked_decode (c := 27969) (d := 26348) (by decide) countProof639.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof640 : PLift (checked 640 mask298 mask280 = 465181894689) :=
  ⟨by decide +kernel⟩


theorem part65_640 : piece 342 640 = 27727 :=
  piece_left (by decide) (by decide) maskProof298.down (checked_decode (c := 27727) (d := 26657) (by decide) countProof640.down).1

theorem part66_640 : piece 360 640 = 26657 :=
  piece_left (by decide) (by decide) maskProof280.down (checked_decode (c := 27727) (d := 26657) (by decide) countProof640.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof641 : PLift (checked 641 mask299 mask281 = 469090985596) :=
  ⟨by decide +kernel⟩


theorem part65_641 : piece 342 641 = 27960 :=
  piece_left (by decide) (by decide) maskProof299.down (checked_decode (c := 27960) (d := 26236) (by decide) countProof641.down).1

theorem part66_641 : piece 360 641 = 26236 :=
  piece_left (by decide) (by decide) maskProof281.down (checked_decode (c := 27960) (d := 26236) (by decide) countProof641.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof642 : PLift (checked 642 mask300 mask282 = 466423408402) :=
  ⟨by decide +kernel⟩


theorem part65_642 : piece 342 642 = 27801 :=
  piece_left (by decide) (by decide) maskProof300.down (checked_decode (c := 27801) (d := 26386) (by decide) countProof642.down).1

theorem part66_642 : piece 360 642 = 26386 :=
  piece_left (by decide) (by decide) maskProof282.down (checked_decode (c := 27801) (d := 26386) (by decide) countProof642.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof643 : PLift (checked 643 mask301 mask283 = 464661800756) :=
  ⟨by decide +kernel⟩


theorem part65_643 : piece 342 643 = 27696 :=
  piece_left (by decide) (by decide) maskProof301.down (checked_decode (c := 27696) (d := 26420) (by decide) countProof643.down).1

theorem part66_643 : piece 360 643 = 26420 :=
  piece_left (by decide) (by decide) maskProof283.down (checked_decode (c := 27696) (d := 26420) (by decide) countProof643.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof644 : PLift (checked 644 mask302 mask284 = 465467107030) :=
  ⟨by decide +kernel⟩


theorem part65_644 : piece 342 644 = 27744 :=
  piece_left (by decide) (by decide) maskProof302.down (checked_decode (c := 27744) (d := 26326) (by decide) countProof644.down).1

theorem part66_644 : piece 360 644 = 26326 :=
  piece_left (by decide) (by decide) maskProof284.down (checked_decode (c := 27744) (d := 26326) (by decide) countProof644.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof645 : PLift (checked 645 mask303 mask285 = 464896681601) :=
  ⟨by decide +kernel⟩


theorem part65_645 : piece 342 645 = 27710 :=
  piece_left (by decide) (by decide) maskProof303.down (checked_decode (c := 27710) (d := 26241) (by decide) countProof645.down).1

theorem part66_645 : piece 360 645 = 26241 :=
  piece_left (by decide) (by decide) maskProof285.down (checked_decode (c := 27710) (d := 26241) (by decide) countProof645.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof646 : PLift (checked 646 mask304 mask286 = 462480762687) :=
  ⟨by decide +kernel⟩


theorem part65_646 : piece 342 646 = 27566 :=
  piece_left (by decide) (by decide) maskProof304.down (checked_decode (c := 27566) (d := 26431) (by decide) countProof646.down).1

theorem part66_646 : piece 360 646 = 26431 :=
  piece_left (by decide) (by decide) maskProof286.down (checked_decode (c := 27566) (d := 26431) (by decide) countProof646.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof647 : PLift (checked 647 mask305 mask287 = 464376588030) :=
  ⟨by decide +kernel⟩


theorem part65_647 : piece 342 647 = 27679 :=
  piece_left (by decide) (by decide) maskProof305.down (checked_decode (c := 27679) (d := 26366) (by decide) countProof647.down).1

theorem part66_647 : piece 360 647 = 26366 :=
  piece_left (by decide) (by decide) maskProof287.down (checked_decode (c := 27679) (d := 26366) (by decide) countProof647.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof648 : PLift (checked 648 mask306 mask288 = 460652045952) :=
  ⟨by decide +kernel⟩


theorem part65_648 : piece 342 648 = 27457 :=
  piece_left (by decide) (by decide) maskProof306.down (checked_decode (c := 27457) (d := 26240) (by decide) countProof648.down).1

theorem part66_648 : piece 360 648 = 26240 :=
  piece_left (by decide) (by decide) maskProof288.down (checked_decode (c := 27457) (d := 26240) (by decide) countProof648.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof649 : PLift (checked 649 mask307 mask289 = 468906436211) :=
  ⟨by decide +kernel⟩


theorem part65_649 : piece 342 649 = 27949 :=
  piece_left (by decide) (by decide) maskProof307.down (checked_decode (c := 27949) (d := 26227) (by decide) countProof649.down).1

theorem part66_649 : piece 360 649 = 26227 :=
  piece_left (by decide) (by decide) maskProof289.down (checked_decode (c := 27949) (d := 26227) (by decide) countProof649.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof650 : PLift (checked 650 mask308 mask290 = 467161605729) :=
  ⟨by decide +kernel⟩


theorem part65_650 : piece 342 650 = 27845 :=
  piece_left (by decide) (by decide) maskProof308.down (checked_decode (c := 27845) (d := 26209) (by decide) countProof650.down).1

theorem part66_650 : piece 360 650 = 26209 :=
  piece_left (by decide) (by decide) maskProof290.down (checked_decode (c := 27845) (d := 26209) (by decide) countProof650.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof651 : PLift (checked 651 mask309 mask291 = 465802651379) :=
  ⟨by decide +kernel⟩


theorem part65_651 : piece 342 651 = 27764 :=
  piece_left (by decide) (by decide) maskProof309.down (checked_decode (c := 27764) (d := 26355) (by decide) countProof651.down).1

theorem part66_651 : piece 360 651 = 26355 :=
  piece_left (by decide) (by decide) maskProof291.down (checked_decode (c := 27764) (d := 26355) (by decide) countProof651.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof652 : PLift (checked 652 mask310 mask292 = 467899803248) :=
  ⟨by decide +kernel⟩


theorem part65_652 : piece 342 652 = 27889 :=
  piece_left (by decide) (by decide) maskProof310.down (checked_decode (c := 27889) (d := 26224) (by decide) countProof652.down).1

theorem part66_652 : piece 360 652 = 26224 :=
  piece_left (by decide) (by decide) maskProof292.down (checked_decode (c := 27889) (d := 26224) (by decide) countProof652.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof653 : PLift (checked 653 mask311 mask293 = 466708620930) :=
  ⟨by decide +kernel⟩


theorem part65_653 : piece 342 653 = 27818 :=
  piece_left (by decide) (by decide) maskProof311.down (checked_decode (c := 27818) (d := 26242) (by decide) countProof653.down).1

theorem part66_653 : piece 360 653 = 26242 :=
  piece_left (by decide) (by decide) maskProof293.down (checked_decode (c := 27818) (d := 26242) (by decide) countProof653.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof654 : PLift (checked 654 mask312 mask294 = 466222081651) :=
  ⟨by decide +kernel⟩


theorem part65_654 : piece 342 654 = 27789 :=
  piece_left (by decide) (by decide) maskProof312.down (checked_decode (c := 27789) (d := 26227) (by decide) countProof654.down).1

theorem part66_654 : piece 360 654 = 26227 :=
  piece_left (by decide) (by decide) maskProof294.down (checked_decode (c := 27789) (d := 26227) (by decide) countProof654.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof655 : PLift (checked 655 mask313 mask295 = 463218960006) :=
  ⟨by decide +kernel⟩


theorem part65_655 : piece 342 655 = 27610 :=
  piece_left (by decide) (by decide) maskProof313.down (checked_decode (c := 27610) (d := 26246) (by decide) countProof655.down).1

theorem part66_655 : piece 360 655 = 26246 :=
  piece_left (by decide) (by decide) maskProof295.down (checked_decode (c := 27610) (d := 26246) (by decide) countProof655.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof656 : PLift (checked 656 mask314 mask296 = 470634489477) :=
  ⟨by decide +kernel⟩


theorem part65_656 : piece 342 656 = 28052 :=
  piece_left (by decide) (by decide) maskProof314.down (checked_decode (c := 28052) (d := 26245) (by decide) countProof656.down).1

theorem part66_656 : piece 360 656 = 26245 :=
  piece_left (by decide) (by decide) maskProof296.down (checked_decode (c := 28052) (d := 26245) (by decide) countProof656.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof657 : PLift (checked 657 mask315 mask297 = 466725398101) :=
  ⟨by decide +kernel⟩


theorem part65_657 : piece 342 657 = 27819 :=
  piece_left (by decide) (by decide) maskProof315.down (checked_decode (c := 27819) (d := 26197) (by decide) countProof657.down).1

theorem part66_657 : piece 360 657 = 26197 :=
  piece_left (by decide) (by decide) maskProof297.down (checked_decode (c := 27819) (d := 26197) (by decide) countProof657.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof658 : PLift (checked 658 mask316 mask298 = 466473739977) :=
  ⟨by decide +kernel⟩


theorem part65_658 : piece 342 658 = 27804 :=
  piece_left (by decide) (by decide) maskProof316.down (checked_decode (c := 27804) (d := 26313) (by decide) countProof658.down).1

theorem part66_658 : piece 360 658 = 26313 :=
  piece_left (by decide) (by decide) maskProof298.down (checked_decode (c := 27804) (d := 26313) (by decide) countProof658.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof659 : PLift (checked 659 mask317 mask299 = 465601324794) :=
  ⟨by decide +kernel⟩


theorem part65_659 : piece 342 659 = 27752 :=
  piece_left (by decide) (by decide) maskProof317.down (checked_decode (c := 27752) (d := 26362) (by decide) countProof659.down).1

theorem part66_659 : piece 360 659 = 26362 :=
  piece_left (by decide) (by decide) maskProof299.down (checked_decode (c := 27752) (d := 26362) (by decide) countProof659.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof660 : PLift (checked 660 mask318 mask300 = 467782362701) :=
  ⟨by decide +kernel⟩


theorem part65_660 : piece 342 660 = 27882 :=
  piece_left (by decide) (by decide) maskProof318.down (checked_decode (c := 27882) (d := 26189) (by decide) countProof660.down).1

theorem part66_660 : piece 360 660 = 26189 :=
  piece_left (by decide) (by decide) maskProof300.down (checked_decode (c := 27882) (d := 26189) (by decide) countProof660.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof661 : PLift (checked 661 mask319 mask301 = 463990711930) :=
  ⟨by decide +kernel⟩


theorem part65_661 : piece 342 661 = 27656 :=
  piece_left (by decide) (by decide) maskProof319.down (checked_decode (c := 27656) (d := 26234) (by decide) countProof661.down).1

theorem part66_661 : piece 360 661 = 26234 :=
  piece_left (by decide) (by decide) maskProof301.down (checked_decode (c := 27656) (d := 26234) (by decide) countProof661.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof662 : PLift (checked 662 mask320 mask302 = 466255636107) :=
  ⟨by decide +kernel⟩


theorem part65_662 : piece 342 662 = 27791 :=
  piece_left (by decide) (by decide) maskProof320.down (checked_decode (c := 27791) (d := 26251) (by decide) countProof662.down).1

theorem part66_662 : piece 360 662 = 26251 :=
  piece_left (by decide) (by decide) maskProof302.down (checked_decode (c := 27791) (d := 26251) (by decide) countProof662.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof663 : PLift (checked 663 mask321 mask303 = 464645023290) :=
  ⟨by decide +kernel⟩


theorem part65_663 : piece 342 663 = 27695 :=
  piece_left (by decide) (by decide) maskProof321.down (checked_decode (c := 27695) (d := 26170) (by decide) countProof663.down).1

theorem part66_663 : piece 360 663 = 26170 :=
  piece_left (by decide) (by decide) maskProof303.down (checked_decode (c := 27695) (d := 26170) (by decide) countProof663.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof664 : PLift (checked 664 mask322 mask304 = 467362932404) :=
  ⟨by decide +kernel⟩


theorem part65_664 : piece 342 664 = 27857 :=
  piece_left (by decide) (by decide) maskProof322.down (checked_decode (c := 27857) (d := 26292) (by decide) countProof664.down).1

theorem part66_664 : piece 360 664 = 26292 :=
  piece_left (by decide) (by decide) maskProof304.down (checked_decode (c := 27857) (d := 26292) (by decide) countProof664.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof665 : PLift (checked 665 mask323 mask305 = 464947013070) :=
  ⟨by decide +kernel⟩


theorem part65_665 : piece 342 665 = 27713 :=
  piece_left (by decide) (by decide) maskProof323.down (checked_decode (c := 27713) (d := 26062) (by decide) countProof665.down).1

theorem part66_665 : piece 360 665 = 26062 :=
  piece_left (by decide) (by decide) maskProof305.down (checked_decode (c := 27713) (d := 26062) (by decide) countProof665.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof666 : PLift (checked 666 mask324 mask306 = 463369954998) :=
  ⟨by decide +kernel⟩


theorem part65_666 : piece 342 666 = 27619 :=
  piece_left (by decide) (by decide) maskProof324.down (checked_decode (c := 27619) (d := 26294) (by decide) countProof666.down).1

theorem part66_666 : piece 360 666 = 26294 :=
  piece_left (by decide) (by decide) maskProof306.down (checked_decode (c := 27619) (d := 26294) (by decide) countProof666.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof667 : PLift (checked 667 mask325 mask307 = 462178772599) :=
  ⟨by decide +kernel⟩


theorem part65_667 : piece 342 667 = 27548 :=
  piece_left (by decide) (by decide) maskProof325.down (checked_decode (c := 27548) (d := 26231) (by decide) countProof667.down).1

theorem part66_667 : piece 360 667 = 26231 :=
  piece_left (by decide) (by decide) maskProof307.down (checked_decode (c := 27548) (d := 26231) (by decide) countProof667.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof668 : PLift (checked 668 mask326 mask308 = 465181894430) :=
  ⟨by decide +kernel⟩


theorem part65_668 : piece 342 668 = 27727 :=
  piece_left (by decide) (by decide) maskProof326.down (checked_decode (c := 27727) (d := 26398) (by decide) countProof668.down).1

theorem part66_668 : piece 360 668 = 26398 :=
  piece_left (by decide) (by decide) maskProof308.down (checked_decode (c := 27727) (d := 26398) (by decide) countProof668.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof669 : PLift (checked 669 mask327 mask309 = 462480762436) :=
  ⟨by decide +kernel⟩


theorem part65_669 : piece 342 669 = 27566 :=
  piece_left (by decide) (by decide) maskProof327.down (checked_decode (c := 27566) (d := 26180) (by decide) countProof669.down).1

theorem part66_669 : piece 360 669 = 26180 :=
  piece_left (by decide) (by decide) maskProof309.down (checked_decode (c := 27566) (d := 26180) (by decide) countProof669.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof670 : PLift (checked 670 mask328 mask310 = 462363321914) :=
  ⟨by decide +kernel⟩


theorem part65_670 : piece 342 670 = 27559 :=
  piece_left (by decide) (by decide) maskProof328.down (checked_decode (c := 27559) (d := 26170) (by decide) countProof670.down).1

theorem part66_670 : piece 360 670 = 26170 :=
  piece_left (by decide) (by decide) maskProof310.down (checked_decode (c := 27559) (d := 26170) (by decide) countProof670.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof671 : PLift (checked 671 mask329 mask311 = 466020754970) :=
  ⟨by decide +kernel⟩


theorem part65_671 : piece 342 671 = 27777 :=
  piece_left (by decide) (by decide) maskProof329.down (checked_decode (c := 27777) (d := 26138) (by decide) countProof671.down).1

theorem part66_671 : piece 360 671 = 26138 :=
  piece_left (by decide) (by decide) maskProof311.down (checked_decode (c := 27777) (d := 26138) (by decide) countProof671.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof672 : PLift (checked 672 mask330 mask312 = 460249392784) :=
  ⟨by decide +kernel⟩


theorem part65_672 : piece 342 672 = 27433 :=
  piece_left (by decide) (by decide) maskProof330.down (checked_decode (c := 27433) (d := 26256) (by decide) countProof672.down).1

theorem part66_672 : piece 360 672 = 26256 :=
  piece_left (by decide) (by decide) maskProof312.down (checked_decode (c := 27433) (d := 26256) (by decide) countProof672.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof673 : PLift (checked 673 mask331 mask313 = 459829962214) :=
  ⟨by decide +kernel⟩


theorem part65_673 : piece 342 673 = 27408 :=
  piece_left (by decide) (by decide) maskProof331.down (checked_decode (c := 27408) (d := 26086) (by decide) countProof673.down).1

theorem part66_673 : piece 360 673 = 26086 :=
  piece_left (by decide) (by decide) maskProof313.down (checked_decode (c := 27408) (d := 26086) (by decide) countProof673.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof674 : PLift (checked 674 mask332 mask314 = 462396876292) :=
  ⟨by decide +kernel⟩


theorem part65_674 : piece 342 674 = 27561 :=
  piece_left (by decide) (by decide) maskProof332.down (checked_decode (c := 27561) (d := 26116) (by decide) countProof674.down).1

theorem part66_674 : piece 360 674 = 26116 :=
  piece_left (by decide) (by decide) maskProof314.down (checked_decode (c := 27561) (d := 26116) (by decide) countProof674.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof675 : PLift (checked 675 mask333 mask315 = 462581425689) :=
  ⟨by decide +kernel⟩


theorem part65_675 : piece 342 675 = 27572 :=
  piece_left (by decide) (by decide) maskProof333.down (checked_decode (c := 27572) (d := 26137) (by decide) countProof675.down).1

theorem part66_675 : piece 360 675 = 26137 :=
  piece_left (by decide) (by decide) maskProof315.down (checked_decode (c := 27572) (d := 26137) (by decide) countProof675.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof676 : PLift (checked 676 mask334 mask316 = 463604835795) :=
  ⟨by decide +kernel⟩


theorem part65_676 : piece 342 676 = 27633 :=
  piece_left (by decide) (by decide) maskProof334.down (checked_decode (c := 27633) (d := 26067) (by decide) countProof676.down).1

theorem part66_676 : piece 360 676 = 26067 :=
  piece_left (by decide) (by decide) maskProof316.down (checked_decode (c := 27633) (d := 26067) (by decide) countProof676.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof677 : PLift (checked 677 mask335 mask317 = 463604835854) :=
  ⟨by decide +kernel⟩


theorem part65_677 : piece 342 677 = 27633 :=
  piece_left (by decide) (by decide) maskProof335.down (checked_decode (c := 27633) (d := 26126) (by decide) countProof677.down).1

theorem part66_677 : piece 360 677 = 26126 :=
  piece_left (by decide) (by decide) maskProof317.down (checked_decode (c := 27633) (d := 26126) (by decide) countProof677.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof678 : PLift (checked 678 mask336 mask318 = 465165116921) :=
  ⟨by decide +kernel⟩


theorem part65_678 : piece 342 678 = 27726 :=
  piece_left (by decide) (by decide) maskProof336.down (checked_decode (c := 27726) (d := 26105) (by decide) countProof678.down).1

theorem part66_678 : piece 360 678 = 26105 :=
  piece_left (by decide) (by decide) maskProof318.down (checked_decode (c := 27726) (d := 26105) (by decide) countProof678.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof679 : PLift (checked 679 mask337 mask319 = 463319623111) :=
  ⟨by decide +kernel⟩


theorem part65_679 : piece 342 679 = 27616 :=
  piece_left (by decide) (by decide) maskProof337.down (checked_decode (c := 27616) (d := 26055) (by decide) countProof679.down).1

theorem part66_679 : piece 360 679 = 26055 :=
  piece_left (by decide) (by decide) maskProof319.down (checked_decode (c := 27616) (d := 26055) (by decide) countProof679.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof680 : PLift (checked 680 mask338 mask320 = 463755830756) :=
  ⟨by decide +kernel⟩


theorem part65_680 : piece 342 680 = 27642 :=
  piece_left (by decide) (by decide) maskProof338.down (checked_decode (c := 27642) (d := 26084) (by decide) countProof680.down).1

theorem part66_680 : piece 360 680 = 26084 :=
  piece_left (by decide) (by decide) maskProof320.down (checked_decode (c := 27642) (d := 26084) (by decide) countProof680.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof681 : PLift (checked 681 mask339 mask321 = 462312990080) :=
  ⟨by decide +kernel⟩


theorem part65_681 : piece 342 681 = 27556 :=
  piece_left (by decide) (by decide) maskProof339.down (checked_decode (c := 27556) (d := 25984) (by decide) countProof681.down).1

theorem part66_681 : piece 360 681 = 25984 :=
  piece_left (by decide) (by decide) maskProof321.down (checked_decode (c := 27556) (d := 25984) (by decide) countProof681.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof682 : PLift (checked 682 mask340 mask322 = 464292701731) :=
  ⟨by decide +kernel⟩


theorem part65_682 : piece 342 682 = 27674 :=
  piece_left (by decide) (by decide) maskProof340.down (checked_decode (c := 27674) (d := 26147) (by decide) countProof682.down).1

theorem part66_682 : piece 360 682 = 26147 :=
  piece_left (by decide) (by decide) maskProof322.down (checked_decode (c := 27674) (d := 26147) (by decide) countProof682.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof683 : PLift (checked 683 mask341 mask323 = 458957547029) :=
  ⟨by decide +kernel⟩


theorem part65_683 : piece 342 683 = 27356 :=
  piece_left (by decide) (by decide) maskProof341.down (checked_decode (c := 27356) (d := 26133) (by decide) countProof683.down).1

theorem part66_683 : piece 360 683 = 26133 :=
  piece_left (by decide) (by decide) maskProof323.down (checked_decode (c := 27356) (d := 26133) (by decide) countProof683.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof684 : PLift (checked 684 0 mask324 = 26141) :=
  ⟨by decide +kernel⟩


theorem part66_684 : piece 360 684 = 26141 :=
  piece_left (by decide) (by decide) maskProof324.down (checked_decode (c := 0) (d := 26141) (by decide) countProof684.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof685 : PLift (checked 685 0 mask325 = 25837) :=
  ⟨by decide +kernel⟩


theorem part66_685 : piece 360 685 = 25837 :=
  piece_left (by decide) (by decide) maskProof325.down (checked_decode (c := 0) (d := 25837) (by decide) countProof685.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof686 : PLift (checked 686 0 mask326 = 26156) :=
  ⟨by decide +kernel⟩


theorem part66_686 : piece 360 686 = 26156 :=
  piece_left (by decide) (by decide) maskProof326.down (checked_decode (c := 0) (d := 26156) (by decide) countProof686.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof687 : PLift (checked 687 0 mask327 = 25983) :=
  ⟨by decide +kernel⟩


theorem part66_687 : piece 360 687 = 25983 :=
  piece_left (by decide) (by decide) maskProof327.down (checked_decode (c := 0) (d := 25983) (by decide) countProof687.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof688 : PLift (checked 688 0 mask328 = 26137) :=
  ⟨by decide +kernel⟩


theorem part66_688 : piece 360 688 = 26137 :=
  piece_left (by decide) (by decide) maskProof328.down (checked_decode (c := 0) (d := 26137) (by decide) countProof688.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof689 : PLift (checked 689 0 mask329 = 26150) :=
  ⟨by decide +kernel⟩


theorem part66_689 : piece 360 689 = 26150 :=
  piece_left (by decide) (by decide) maskProof329.down (checked_decode (c := 0) (d := 26150) (by decide) countProof689.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof690 : PLift (checked 690 0 mask330 = 25840) :=
  ⟨by decide +kernel⟩


theorem part66_690 : piece 360 690 = 25840 :=
  piece_left (by decide) (by decide) maskProof330.down (checked_decode (c := 0) (d := 25840) (by decide) countProof690.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof691 : PLift (checked 691 0 mask331 = 26123) :=
  ⟨by decide +kernel⟩


theorem part66_691 : piece 360 691 = 26123 :=
  piece_left (by decide) (by decide) maskProof331.down (checked_decode (c := 0) (d := 26123) (by decide) countProof691.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof692 : PLift (checked 692 0 mask332 = 25976) :=
  ⟨by decide +kernel⟩


theorem part66_692 : piece 360 692 = 25976 :=
  piece_left (by decide) (by decide) maskProof332.down (checked_decode (c := 0) (d := 25976) (by decide) countProof692.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof693 : PLift (checked 693 0 mask333 = 25941) :=
  ⟨by decide +kernel⟩


theorem part66_693 : piece 360 693 = 25941 :=
  piece_left (by decide) (by decide) maskProof333.down (checked_decode (c := 0) (d := 25941) (by decide) countProof693.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof694 : PLift (checked 694 0 mask334 = 26154) :=
  ⟨by decide +kernel⟩


theorem part66_694 : piece 360 694 = 26154 :=
  piece_left (by decide) (by decide) maskProof334.down (checked_decode (c := 0) (d := 26154) (by decide) countProof694.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof695 : PLift (checked 695 0 mask335 = 26184) :=
  ⟨by decide +kernel⟩


theorem part66_695 : piece 360 695 = 26184 :=
  piece_left (by decide) (by decide) maskProof335.down (checked_decode (c := 0) (d := 26184) (by decide) countProof695.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof696 : PLift (checked 696 0 mask336 = 26175) :=
  ⟨by decide +kernel⟩


theorem part66_696 : piece 360 696 = 26175 :=
  piece_left (by decide) (by decide) maskProof336.down (checked_decode (c := 0) (d := 26175) (by decide) countProof696.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof697 : PLift (checked 697 0 mask337 = 26043) :=
  ⟨by decide +kernel⟩


theorem part66_697 : piece 360 697 = 26043 :=
  piece_left (by decide) (by decide) maskProof337.down (checked_decode (c := 0) (d := 26043) (by decide) countProof697.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof698 : PLift (checked 698 0 mask338 = 25775) :=
  ⟨by decide +kernel⟩


theorem part66_698 : piece 360 698 = 25775 :=
  piece_left (by decide) (by decide) maskProof338.down (checked_decode (c := 0) (d := 25775) (by decide) countProof698.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof699 : PLift (checked 699 0 mask339 = 25911) :=
  ⟨by decide +kernel⟩


theorem part66_699 : piece 360 699 = 25911 :=
  piece_left (by decide) (by decide) maskProof339.down (checked_decode (c := 0) (d := 25911) (by decide) countProof699.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof700 : PLift (checked 700 0 mask340 = 26176) :=
  ⟨by decide +kernel⟩


theorem part66_700 : piece 360 700 = 26176 :=
  piece_left (by decide) (by decide) maskProof340.down (checked_decode (c := 0) (d := 26176) (by decide) countProof700.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof701 : PLift (checked 701 0 mask341 = 25826) :=
  ⟨by decide +kernel⟩


theorem part66_701 : piece 360 701 = 25826 :=
  piece_left (by decide) (by decide) maskProof341.down (checked_decode (c := 0) (d := 25826) (by decide) countProof701.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof702 : PLift (checked 702 0 mask342 = 26021) :=
  ⟨by decide +kernel⟩


theorem part66_702 : piece 360 702 = 26021 :=
  piece_left (by decide) (by decide) maskProof342.down (checked_decode (c := 0) (d := 26021) (by decide) countProof702.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof703 : PLift (checked 703 0 mask343 = 26255) :=
  ⟨by decide +kernel⟩


theorem part66_703 : piece 360 703 = 26255 :=
  piece_left (by decide) (by decide) maskProof343.down (checked_decode (c := 0) (d := 26255) (by decide) countProof703.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof704 : PLift (checked 704 0 mask344 = 25947) :=
  ⟨by decide +kernel⟩


theorem part66_704 : piece 360 704 = 25947 :=
  piece_left (by decide) (by decide) maskProof344.down (checked_decode (c := 0) (d := 25947) (by decide) countProof704.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof705 : PLift (checked 705 0 mask345 = 25918) :=
  ⟨by decide +kernel⟩


theorem part66_705 : piece 360 705 = 25918 :=
  piece_left (by decide) (by decide) maskProof345.down (checked_decode (c := 0) (d := 25918) (by decide) countProof705.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof706 : PLift (checked 706 0 mask346 = 25987) :=
  ⟨by decide +kernel⟩


theorem part66_706 : piece 360 706 = 25987 :=
  piece_left (by decide) (by decide) maskProof346.down (checked_decode (c := 0) (d := 25987) (by decide) countProof706.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof707 : PLift (checked 707 0 mask347 = 25897) :=
  ⟨by decide +kernel⟩


theorem part66_707 : piece 360 707 = 25897 :=
  piece_left (by decide) (by decide) maskProof347.down (checked_decode (c := 0) (d := 25897) (by decide) countProof707.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof708 : PLift (checked 708 0 mask348 = 26082) :=
  ⟨by decide +kernel⟩


theorem part66_708 : piece 360 708 = 26082 :=
  piece_left (by decide) (by decide) maskProof348.down (checked_decode (c := 0) (d := 26082) (by decide) countProof708.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof709 : PLift (checked 709 0 mask349 = 25727) :=
  ⟨by decide +kernel⟩


theorem part66_709 : piece 360 709 = 25727 :=
  piece_left (by decide) (by decide) maskProof349.down (checked_decode (c := 0) (d := 25727) (by decide) countProof709.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof710 : PLift (checked 710 0 mask350 = 25695) :=
  ⟨by decide +kernel⟩


theorem part66_710 : piece 360 710 = 25695 :=
  piece_left (by decide) (by decide) maskProof350.down (checked_decode (c := 0) (d := 25695) (by decide) countProof710.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof711 : PLift (checked 711 0 mask351 = 25917) :=
  ⟨by decide +kernel⟩


theorem part66_711 : piece 360 711 = 25917 :=
  piece_left (by decide) (by decide) maskProof351.down (checked_decode (c := 0) (d := 25917) (by decide) countProof711.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof712 : PLift (checked 712 0 mask352 = 26111) :=
  ⟨by decide +kernel⟩


theorem part66_712 : piece 360 712 = 26111 :=
  piece_left (by decide) (by decide) maskProof352.down (checked_decode (c := 0) (d := 26111) (by decide) countProof712.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof713 : PLift (checked 713 0 mask353 = 25860) :=
  ⟨by decide +kernel⟩


theorem part66_713 : piece 360 713 = 25860 :=
  piece_left (by decide) (by decide) maskProof353.down (checked_decode (c := 0) (d := 25860) (by decide) countProof713.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof714 : PLift (checked 714 0 mask354 = 26047) :=
  ⟨by decide +kernel⟩


theorem part66_714 : piece 360 714 = 26047 :=
  piece_left (by decide) (by decide) maskProof354.down (checked_decode (c := 0) (d := 26047) (by decide) countProof714.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof715 : PLift (checked 715 0 mask355 = 25952) :=
  ⟨by decide +kernel⟩


theorem part66_715 : piece 360 715 = 25952 :=
  piece_left (by decide) (by decide) maskProof355.down (checked_decode (c := 0) (d := 25952) (by decide) countProof715.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof716 : PLift (checked 716 0 mask356 = 26151) :=
  ⟨by decide +kernel⟩


theorem part66_716 : piece 360 716 = 26151 :=
  piece_left (by decide) (by decide) maskProof356.down (checked_decode (c := 0) (d := 26151) (by decide) countProof716.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof717 : PLift (checked 717 0 mask357 = 25823) :=
  ⟨by decide +kernel⟩


theorem part66_717 : piece 360 717 = 25823 :=
  piece_left (by decide) (by decide) maskProof357.down (checked_decode (c := 0) (d := 25823) (by decide) countProof717.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof718 : PLift (checked 718 0 mask358 = 25788) :=
  ⟨by decide +kernel⟩


theorem part66_718 : piece 360 718 = 25788 :=
  piece_left (by decide) (by decide) maskProof358.down (checked_decode (c := 0) (d := 25788) (by decide) countProof718.down).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countProof719 : PLift (checked 719 0 mask359 = 25727) :=
  ⟨by decide +kernel⟩


theorem part66_719 : piece 360 719 = 25727 :=
  piece_left (by decide) (by decide) maskProof359.down (checked_decode (c := 0) (d := 25727) (by decide) countProof719.down).2

theorem pieces65_342 : sumPieces 342 342 12 = 435725 :=
  (sumPieces_step part65_342
    (sumPieces_step part65_343
    (sumPieces_step part65_344
    (sumPieces_step part65_345
    (sumPieces_step part65_346
    (sumPieces_step part65_347
    (sumPieces_step part65_348
    (sumPieces_step part65_349
    (sumPieces_step part65_350
    (sumPieces_step part65_351
    (sumPieces_step part65_352
    (sumPieces_step part65_353
    (rfl : sumPieces 342 354 0 = 0)))))))))))))

theorem pieces65_354 : sumPieces 342 354 12 = 398501 :=
  (sumPieces_step part65_354
    (sumPieces_step part65_355
    (sumPieces_step part65_356
    (sumPieces_step part65_357
    (sumPieces_step part65_358
    (sumPieces_step part65_359
    (sumPieces_step part65_360
    (sumPieces_step part65_361
    (sumPieces_step part65_362
    (sumPieces_step part65_363
    (sumPieces_step part65_364
    (sumPieces_step part65_365
    (rfl : sumPieces 342 366 0 = 0)))))))))))))

theorem pieces65_366 : sumPieces 342 366 12 = 387491 :=
  (sumPieces_step part65_366
    (sumPieces_step part65_367
    (sumPieces_step part65_368
    (sumPieces_step part65_369
    (sumPieces_step part65_370
    (sumPieces_step part65_371
    (sumPieces_step part65_372
    (sumPieces_step part65_373
    (sumPieces_step part65_374
    (sumPieces_step part65_375
    (sumPieces_step part65_376
    (sumPieces_step part65_377
    (rfl : sumPieces 342 378 0 = 0)))))))))))))

theorem pieces65_378 : sumPieces 342 378 12 = 379365 :=
  (sumPieces_step part65_378
    (sumPieces_step part65_379
    (sumPieces_step part65_380
    (sumPieces_step part65_381
    (sumPieces_step part65_382
    (sumPieces_step part65_383
    (sumPieces_step part65_384
    (sumPieces_step part65_385
    (sumPieces_step part65_386
    (sumPieces_step part65_387
    (sumPieces_step part65_388
    (sumPieces_step part65_389
    (rfl : sumPieces 342 390 0 = 0)))))))))))))

theorem pieces65_390 : sumPieces 342 390 12 = 373513 :=
  (sumPieces_step part65_390
    (sumPieces_step part65_391
    (sumPieces_step part65_392
    (sumPieces_step part65_393
    (sumPieces_step part65_394
    (sumPieces_step part65_395
    (sumPieces_step part65_396
    (sumPieces_step part65_397
    (sumPieces_step part65_398
    (sumPieces_step part65_399
    (sumPieces_step part65_400
    (sumPieces_step part65_401
    (rfl : sumPieces 342 402 0 = 0)))))))))))))

theorem pieces65_402 : sumPieces 342 402 12 = 369213 :=
  (sumPieces_step part65_402
    (sumPieces_step part65_403
    (sumPieces_step part65_404
    (sumPieces_step part65_405
    (sumPieces_step part65_406
    (sumPieces_step part65_407
    (sumPieces_step part65_408
    (sumPieces_step part65_409
    (sumPieces_step part65_410
    (sumPieces_step part65_411
    (sumPieces_step part65_412
    (sumPieces_step part65_413
    (rfl : sumPieces 342 414 0 = 0)))))))))))))

theorem pieces65_414 : sumPieces 342 414 12 = 364709 :=
  (sumPieces_step part65_414
    (sumPieces_step part65_415
    (sumPieces_step part65_416
    (sumPieces_step part65_417
    (sumPieces_step part65_418
    (sumPieces_step part65_419
    (sumPieces_step part65_420
    (sumPieces_step part65_421
    (sumPieces_step part65_422
    (sumPieces_step part65_423
    (sumPieces_step part65_424
    (sumPieces_step part65_425
    (rfl : sumPieces 342 426 0 = 0)))))))))))))

theorem pieces65_426 : sumPieces 342 426 12 = 360929 :=
  (sumPieces_step part65_426
    (sumPieces_step part65_427
    (sumPieces_step part65_428
    (sumPieces_step part65_429
    (sumPieces_step part65_430
    (sumPieces_step part65_431
    (sumPieces_step part65_432
    (sumPieces_step part65_433
    (sumPieces_step part65_434
    (sumPieces_step part65_435
    (sumPieces_step part65_436
    (sumPieces_step part65_437
    (rfl : sumPieces 342 438 0 = 0)))))))))))))

theorem pieces65_438 : sumPieces 342 438 12 = 358433 :=
  (sumPieces_step part65_438
    (sumPieces_step part65_439
    (sumPieces_step part65_440
    (sumPieces_step part65_441
    (sumPieces_step part65_442
    (sumPieces_step part65_443
    (sumPieces_step part65_444
    (sumPieces_step part65_445
    (sumPieces_step part65_446
    (sumPieces_step part65_447
    (sumPieces_step part65_448
    (sumPieces_step part65_449
    (rfl : sumPieces 342 450 0 = 0)))))))))))))

theorem pieces65_450 : sumPieces 342 450 12 = 355795 :=
  (sumPieces_step part65_450
    (sumPieces_step part65_451
    (sumPieces_step part65_452
    (sumPieces_step part65_453
    (sumPieces_step part65_454
    (sumPieces_step part65_455
    (sumPieces_step part65_456
    (sumPieces_step part65_457
    (sumPieces_step part65_458
    (sumPieces_step part65_459
    (sumPieces_step part65_460
    (sumPieces_step part65_461
    (rfl : sumPieces 342 462 0 = 0)))))))))))))

theorem pieces65_462 : sumPieces 342 462 12 = 354715 :=
  (sumPieces_step part65_462
    (sumPieces_step part65_463
    (sumPieces_step part65_464
    (sumPieces_step part65_465
    (sumPieces_step part65_466
    (sumPieces_step part65_467
    (sumPieces_step part65_468
    (sumPieces_step part65_469
    (sumPieces_step part65_470
    (sumPieces_step part65_471
    (sumPieces_step part65_472
    (sumPieces_step part65_473
    (rfl : sumPieces 342 474 0 = 0)))))))))))))

theorem pieces65_474 : sumPieces 342 474 12 = 352081 :=
  (sumPieces_step part65_474
    (sumPieces_step part65_475
    (sumPieces_step part65_476
    (sumPieces_step part65_477
    (sumPieces_step part65_478
    (sumPieces_step part65_479
    (sumPieces_step part65_480
    (sumPieces_step part65_481
    (sumPieces_step part65_482
    (sumPieces_step part65_483
    (sumPieces_step part65_484
    (sumPieces_step part65_485
    (rfl : sumPieces 342 486 0 = 0)))))))))))))

theorem pieces65_486 : sumPieces 342 486 12 = 349905 :=
  (sumPieces_step part65_486
    (sumPieces_step part65_487
    (sumPieces_step part65_488
    (sumPieces_step part65_489
    (sumPieces_step part65_490
    (sumPieces_step part65_491
    (sumPieces_step part65_492
    (sumPieces_step part65_493
    (sumPieces_step part65_494
    (sumPieces_step part65_495
    (sumPieces_step part65_496
    (sumPieces_step part65_497
    (rfl : sumPieces 342 498 0 = 0)))))))))))))

theorem pieces65_498 : sumPieces 342 498 12 = 347449 :=
  (sumPieces_step part65_498
    (sumPieces_step part65_499
    (sumPieces_step part65_500
    (sumPieces_step part65_501
    (sumPieces_step part65_502
    (sumPieces_step part65_503
    (sumPieces_step part65_504
    (sumPieces_step part65_505
    (sumPieces_step part65_506
    (sumPieces_step part65_507
    (sumPieces_step part65_508
    (sumPieces_step part65_509
    (rfl : sumPieces 342 510 0 = 0)))))))))))))

theorem pieces65_510 : sumPieces 342 510 12 = 345940 :=
  (sumPieces_step part65_510
    (sumPieces_step part65_511
    (sumPieces_step part65_512
    (sumPieces_step part65_513
    (sumPieces_step part65_514
    (sumPieces_step part65_515
    (sumPieces_step part65_516
    (sumPieces_step part65_517
    (sumPieces_step part65_518
    (sumPieces_step part65_519
    (sumPieces_step part65_520
    (sumPieces_step part65_521
    (rfl : sumPieces 342 522 0 = 0)))))))))))))

theorem pieces65_522 : sumPieces 342 522 12 = 344188 :=
  (sumPieces_step part65_522
    (sumPieces_step part65_523
    (sumPieces_step part65_524
    (sumPieces_step part65_525
    (sumPieces_step part65_526
    (sumPieces_step part65_527
    (sumPieces_step part65_528
    (sumPieces_step part65_529
    (sumPieces_step part65_530
    (sumPieces_step part65_531
    (sumPieces_step part65_532
    (sumPieces_step part65_533
    (rfl : sumPieces 342 534 0 = 0)))))))))))))

theorem pieces65_534 : sumPieces 342 534 12 = 343893 :=
  (sumPieces_step part65_534
    (sumPieces_step part65_535
    (sumPieces_step part65_536
    (sumPieces_step part65_537
    (sumPieces_step part65_538
    (sumPieces_step part65_539
    (sumPieces_step part65_540
    (sumPieces_step part65_541
    (sumPieces_step part65_542
    (sumPieces_step part65_543
    (sumPieces_step part65_544
    (sumPieces_step part65_545
    (rfl : sumPieces 342 546 0 = 0)))))))))))))

theorem pieces65_546 : sumPieces 342 546 12 = 341950 :=
  (sumPieces_step part65_546
    (sumPieces_step part65_547
    (sumPieces_step part65_548
    (sumPieces_step part65_549
    (sumPieces_step part65_550
    (sumPieces_step part65_551
    (sumPieces_step part65_552
    (sumPieces_step part65_553
    (sumPieces_step part65_554
    (sumPieces_step part65_555
    (sumPieces_step part65_556
    (sumPieces_step part65_557
    (rfl : sumPieces 342 558 0 = 0)))))))))))))

theorem pieces65_558 : sumPieces 342 558 12 = 340728 :=
  (sumPieces_step part65_558
    (sumPieces_step part65_559
    (sumPieces_step part65_560
    (sumPieces_step part65_561
    (sumPieces_step part65_562
    (sumPieces_step part65_563
    (sumPieces_step part65_564
    (sumPieces_step part65_565
    (sumPieces_step part65_566
    (sumPieces_step part65_567
    (sumPieces_step part65_568
    (sumPieces_step part65_569
    (rfl : sumPieces 342 570 0 = 0)))))))))))))

theorem pieces65_570 : sumPieces 342 570 12 = 339498 :=
  (sumPieces_step part65_570
    (sumPieces_step part65_571
    (sumPieces_step part65_572
    (sumPieces_step part65_573
    (sumPieces_step part65_574
    (sumPieces_step part65_575
    (sumPieces_step part65_576
    (sumPieces_step part65_577
    (sumPieces_step part65_578
    (sumPieces_step part65_579
    (sumPieces_step part65_580
    (sumPieces_step part65_581
    (rfl : sumPieces 342 582 0 = 0)))))))))))))

theorem pieces65_582 : sumPieces 342 582 12 = 337963 :=
  (sumPieces_step part65_582
    (sumPieces_step part65_583
    (sumPieces_step part65_584
    (sumPieces_step part65_585
    (sumPieces_step part65_586
    (sumPieces_step part65_587
    (sumPieces_step part65_588
    (sumPieces_step part65_589
    (sumPieces_step part65_590
    (sumPieces_step part65_591
    (sumPieces_step part65_592
    (sumPieces_step part65_593
    (rfl : sumPieces 342 594 0 = 0)))))))))))))

theorem pieces65_594 : sumPieces 342 594 12 = 337162 :=
  (sumPieces_step part65_594
    (sumPieces_step part65_595
    (sumPieces_step part65_596
    (sumPieces_step part65_597
    (sumPieces_step part65_598
    (sumPieces_step part65_599
    (sumPieces_step part65_600
    (sumPieces_step part65_601
    (sumPieces_step part65_602
    (sumPieces_step part65_603
    (sumPieces_step part65_604
    (sumPieces_step part65_605
    (rfl : sumPieces 342 606 0 = 0)))))))))))))

theorem pieces65_606 : sumPieces 342 606 12 = 336920 :=
  (sumPieces_step part65_606
    (sumPieces_step part65_607
    (sumPieces_step part65_608
    (sumPieces_step part65_609
    (sumPieces_step part65_610
    (sumPieces_step part65_611
    (sumPieces_step part65_612
    (sumPieces_step part65_613
    (sumPieces_step part65_614
    (sumPieces_step part65_615
    (sumPieces_step part65_616
    (sumPieces_step part65_617
    (rfl : sumPieces 342 618 0 = 0)))))))))))))

theorem pieces65_618 : sumPieces 342 618 12 = 335299 :=
  (sumPieces_step part65_618
    (sumPieces_step part65_619
    (sumPieces_step part65_620
    (sumPieces_step part65_621
    (sumPieces_step part65_622
    (sumPieces_step part65_623
    (sumPieces_step part65_624
    (sumPieces_step part65_625
    (sumPieces_step part65_626
    (sumPieces_step part65_627
    (sumPieces_step part65_628
    (sumPieces_step part65_629
    (rfl : sumPieces 342 630 0 = 0)))))))))))))

theorem pieces65_630 : sumPieces 342 630 12 = 334256 :=
  (sumPieces_step part65_630
    (sumPieces_step part65_631
    (sumPieces_step part65_632
    (sumPieces_step part65_633
    (sumPieces_step part65_634
    (sumPieces_step part65_635
    (sumPieces_step part65_636
    (sumPieces_step part65_637
    (sumPieces_step part65_638
    (sumPieces_step part65_639
    (sumPieces_step part65_640
    (sumPieces_step part65_641
    (rfl : sumPieces 342 642 0 = 0)))))))))))))

theorem pieces65_642 : sumPieces 342 642 12 = 332918 :=
  (sumPieces_step part65_642
    (sumPieces_step part65_643
    (sumPieces_step part65_644
    (sumPieces_step part65_645
    (sumPieces_step part65_646
    (sumPieces_step part65_647
    (sumPieces_step part65_648
    (sumPieces_step part65_649
    (sumPieces_step part65_650
    (sumPieces_step part65_651
    (sumPieces_step part65_652
    (sumPieces_step part65_653
    (rfl : sumPieces 342 654 0 = 0)))))))))))))

theorem pieces65_654 : sumPieces 342 654 12 = 333420 :=
  (sumPieces_step part65_654
    (sumPieces_step part65_655
    (sumPieces_step part65_656
    (sumPieces_step part65_657
    (sumPieces_step part65_658
    (sumPieces_step part65_659
    (sumPieces_step part65_660
    (sumPieces_step part65_661
    (sumPieces_step part65_662
    (sumPieces_step part65_663
    (sumPieces_step part65_664
    (sumPieces_step part65_665
    (rfl : sumPieces 342 666 0 = 0)))))))))))))

theorem pieces65_666 : sumPieces 342 666 12 = 331036 :=
  (sumPieces_step part65_666
    (sumPieces_step part65_667
    (sumPieces_step part65_668
    (sumPieces_step part65_669
    (sumPieces_step part65_670
    (sumPieces_step part65_671
    (sumPieces_step part65_672
    (sumPieces_step part65_673
    (sumPieces_step part65_674
    (sumPieces_step part65_675
    (sumPieces_step part65_676
    (sumPieces_step part65_677
    (rfl : sumPieces 342 678 0 = 0)))))))))))))

theorem pieces65_678 : sumPieces 342 678 6 = 165570 :=
  (sumPieces_step part65_678
    (sumPieces_step part65_679
    (sumPieces_step part65_680
    (sumPieces_step part65_681
    (sumPieces_step part65_682
    (sumPieces_step part65_683
    (rfl : sumPieces 342 684 0 = 0)))))))

set_option maxRecDepth 10000 in
theorem join65_354_24 : sumPieces 342 354 24 = 785992 :=
  @sumPieces_join 342 354 12 12 398501 387491 pieces65_354 pieces65_366

set_option maxRecDepth 10000 in
theorem join65_342_36 : sumPieces 342 342 36 = 1221717 :=
  @sumPieces_join 342 342 12 24 435725 785992 pieces65_342 join65_354_24

set_option maxRecDepth 10000 in
theorem join65_378_24 : sumPieces 342 378 24 = 752878 :=
  @sumPieces_join 342 378 12 12 379365 373513 pieces65_378 pieces65_390

set_option maxRecDepth 10000 in
theorem join65_402_24 : sumPieces 342 402 24 = 733922 :=
  @sumPieces_join 342 402 12 12 369213 364709 pieces65_402 pieces65_414

set_option maxRecDepth 10000 in
theorem join65_378_48 : sumPieces 342 378 48 = 1486800 :=
  @sumPieces_join 342 378 24 24 752878 733922 join65_378_24 join65_402_24

set_option maxRecDepth 10000 in
theorem join65_342_84 : sumPieces 342 342 84 = 2708517 :=
  @sumPieces_join 342 342 36 48 1221717 1486800 join65_342_36 join65_378_48

set_option maxRecDepth 10000 in
theorem join65_438_24 : sumPieces 342 438 24 = 714228 :=
  @sumPieces_join 342 438 12 12 358433 355795 pieces65_438 pieces65_450

set_option maxRecDepth 10000 in
theorem join65_426_36 : sumPieces 342 426 36 = 1075157 :=
  @sumPieces_join 342 426 12 24 360929 714228 pieces65_426 join65_438_24

set_option maxRecDepth 10000 in
theorem join65_462_24 : sumPieces 342 462 24 = 706796 :=
  @sumPieces_join 342 462 12 12 354715 352081 pieces65_462 pieces65_474

set_option maxRecDepth 10000 in
theorem join65_486_24 : sumPieces 342 486 24 = 697354 :=
  @sumPieces_join 342 486 12 12 349905 347449 pieces65_486 pieces65_498

set_option maxRecDepth 10000 in
theorem join65_462_48 : sumPieces 342 462 48 = 1404150 :=
  @sumPieces_join 342 462 24 24 706796 697354 join65_462_24 join65_486_24

set_option maxRecDepth 10000 in
theorem join65_426_84 : sumPieces 342 426 84 = 2479307 :=
  @sumPieces_join 342 426 36 48 1075157 1404150 join65_426_36 join65_462_48

set_option maxRecDepth 10000 in
theorem join65_342_168 : sumPieces 342 342 168 = 5187824 :=
  @sumPieces_join 342 342 84 84 2708517 2479307 join65_342_84 join65_426_84

set_option maxRecDepth 10000 in
theorem join65_522_24 : sumPieces 342 522 24 = 688081 :=
  @sumPieces_join 342 522 12 12 344188 343893 pieces65_522 pieces65_534

set_option maxRecDepth 10000 in
theorem join65_510_36 : sumPieces 342 510 36 = 1034021 :=
  @sumPieces_join 342 510 12 24 345940 688081 pieces65_510 join65_522_24

set_option maxRecDepth 10000 in
theorem join65_546_24 : sumPieces 342 546 24 = 682678 :=
  @sumPieces_join 342 546 12 12 341950 340728 pieces65_546 pieces65_558

set_option maxRecDepth 10000 in
theorem join65_570_24 : sumPieces 342 570 24 = 677461 :=
  @sumPieces_join 342 570 12 12 339498 337963 pieces65_570 pieces65_582

set_option maxRecDepth 10000 in
theorem join65_546_48 : sumPieces 342 546 48 = 1360139 :=
  @sumPieces_join 342 546 24 24 682678 677461 join65_546_24 join65_570_24

set_option maxRecDepth 10000 in
theorem join65_510_84 : sumPieces 342 510 84 = 2394160 :=
  @sumPieces_join 342 510 36 48 1034021 1360139 join65_510_36 join65_546_48

set_option maxRecDepth 10000 in
theorem join65_594_24 : sumPieces 342 594 24 = 674082 :=
  @sumPieces_join 342 594 12 12 337162 336920 pieces65_594 pieces65_606

set_option maxRecDepth 10000 in
theorem join65_618_24 : sumPieces 342 618 24 = 669555 :=
  @sumPieces_join 342 618 12 12 335299 334256 pieces65_618 pieces65_630

set_option maxRecDepth 10000 in
theorem join65_594_48 : sumPieces 342 594 48 = 1343637 :=
  @sumPieces_join 342 594 24 24 674082 669555 join65_594_24 join65_618_24

set_option maxRecDepth 10000 in
theorem join65_642_24 : sumPieces 342 642 24 = 666338 :=
  @sumPieces_join 342 642 12 12 332918 333420 pieces65_642 pieces65_654

set_option maxRecDepth 10000 in
theorem join65_666_18 : sumPieces 342 666 18 = 496606 :=
  @sumPieces_join 342 666 12 6 331036 165570 pieces65_666 pieces65_678

set_option maxRecDepth 10000 in
theorem join65_642_42 : sumPieces 342 642 42 = 1162944 :=
  @sumPieces_join 342 642 24 18 666338 496606 join65_642_24 join65_666_18

set_option maxRecDepth 10000 in
theorem join65_594_90 : sumPieces 342 594 90 = 2506581 :=
  @sumPieces_join 342 594 48 42 1343637 1162944 join65_594_48 join65_642_42

set_option maxRecDepth 10000 in
theorem join65_510_174 : sumPieces 342 510 174 = 4900741 :=
  @sumPieces_join 342 510 84 90 2394160 2506581 join65_510_84 join65_594_90

set_option maxRecDepth 10000 in
theorem total65 : sumPieces 342 342 342 = 10088565 :=
  @sumPieces_join 342 342 168 174 5187824 4900741 join65_342_168 join65_510_174

theorem pieces66_360 : sumPieces 360 360 12 = 411284 :=
  (sumPieces_step part66_360
    (sumPieces_step part66_361
    (sumPieces_step part66_362
    (sumPieces_step part66_363
    (sumPieces_step part66_364
    (sumPieces_step part66_365
    (sumPieces_step part66_366
    (sumPieces_step part66_367
    (sumPieces_step part66_368
    (sumPieces_step part66_369
    (sumPieces_step part66_370
    (sumPieces_step part66_371
    (rfl : sumPieces 360 372 0 = 0)))))))))))))

theorem pieces66_372 : sumPieces 360 372 12 = 376355 :=
  (sumPieces_step part66_372
    (sumPieces_step part66_373
    (sumPieces_step part66_374
    (sumPieces_step part66_375
    (sumPieces_step part66_376
    (sumPieces_step part66_377
    (sumPieces_step part66_378
    (sumPieces_step part66_379
    (sumPieces_step part66_380
    (sumPieces_step part66_381
    (sumPieces_step part66_382
    (sumPieces_step part66_383
    (rfl : sumPieces 360 384 0 = 0)))))))))))))

theorem pieces66_384 : sumPieces 360 384 12 = 364147 :=
  (sumPieces_step part66_384
    (sumPieces_step part66_385
    (sumPieces_step part66_386
    (sumPieces_step part66_387
    (sumPieces_step part66_388
    (sumPieces_step part66_389
    (sumPieces_step part66_390
    (sumPieces_step part66_391
    (sumPieces_step part66_392
    (sumPieces_step part66_393
    (sumPieces_step part66_394
    (sumPieces_step part66_395
    (rfl : sumPieces 360 396 0 = 0)))))))))))))

theorem pieces66_396 : sumPieces 360 396 12 = 357404 :=
  (sumPieces_step part66_396
    (sumPieces_step part66_397
    (sumPieces_step part66_398
    (sumPieces_step part66_399
    (sumPieces_step part66_400
    (sumPieces_step part66_401
    (sumPieces_step part66_402
    (sumPieces_step part66_403
    (sumPieces_step part66_404
    (sumPieces_step part66_405
    (sumPieces_step part66_406
    (sumPieces_step part66_407
    (rfl : sumPieces 360 408 0 = 0)))))))))))))

theorem pieces66_408 : sumPieces 360 408 12 = 351351 :=
  (sumPieces_step part66_408
    (sumPieces_step part66_409
    (sumPieces_step part66_410
    (sumPieces_step part66_411
    (sumPieces_step part66_412
    (sumPieces_step part66_413
    (sumPieces_step part66_414
    (sumPieces_step part66_415
    (sumPieces_step part66_416
    (sumPieces_step part66_417
    (sumPieces_step part66_418
    (sumPieces_step part66_419
    (rfl : sumPieces 360 420 0 = 0)))))))))))))

theorem pieces66_420 : sumPieces 360 420 12 = 347334 :=
  (sumPieces_step part66_420
    (sumPieces_step part66_421
    (sumPieces_step part66_422
    (sumPieces_step part66_423
    (sumPieces_step part66_424
    (sumPieces_step part66_425
    (sumPieces_step part66_426
    (sumPieces_step part66_427
    (sumPieces_step part66_428
    (sumPieces_step part66_429
    (sumPieces_step part66_430
    (sumPieces_step part66_431
    (rfl : sumPieces 360 432 0 = 0)))))))))))))

theorem pieces66_432 : sumPieces 360 432 12 = 343306 :=
  (sumPieces_step part66_432
    (sumPieces_step part66_433
    (sumPieces_step part66_434
    (sumPieces_step part66_435
    (sumPieces_step part66_436
    (sumPieces_step part66_437
    (sumPieces_step part66_438
    (sumPieces_step part66_439
    (sumPieces_step part66_440
    (sumPieces_step part66_441
    (sumPieces_step part66_442
    (sumPieces_step part66_443
    (rfl : sumPieces 360 444 0 = 0)))))))))))))

theorem pieces66_444 : sumPieces 360 444 12 = 340683 :=
  (sumPieces_step part66_444
    (sumPieces_step part66_445
    (sumPieces_step part66_446
    (sumPieces_step part66_447
    (sumPieces_step part66_448
    (sumPieces_step part66_449
    (sumPieces_step part66_450
    (sumPieces_step part66_451
    (sumPieces_step part66_452
    (sumPieces_step part66_453
    (sumPieces_step part66_454
    (sumPieces_step part66_455
    (rfl : sumPieces 360 456 0 = 0)))))))))))))

theorem pieces66_456 : sumPieces 360 456 12 = 337894 :=
  (sumPieces_step part66_456
    (sumPieces_step part66_457
    (sumPieces_step part66_458
    (sumPieces_step part66_459
    (sumPieces_step part66_460
    (sumPieces_step part66_461
    (sumPieces_step part66_462
    (sumPieces_step part66_463
    (sumPieces_step part66_464
    (sumPieces_step part66_465
    (sumPieces_step part66_466
    (sumPieces_step part66_467
    (rfl : sumPieces 360 468 0 = 0)))))))))))))

theorem pieces66_468 : sumPieces 360 468 12 = 335854 :=
  (sumPieces_step part66_468
    (sumPieces_step part66_469
    (sumPieces_step part66_470
    (sumPieces_step part66_471
    (sumPieces_step part66_472
    (sumPieces_step part66_473
    (sumPieces_step part66_474
    (sumPieces_step part66_475
    (sumPieces_step part66_476
    (sumPieces_step part66_477
    (sumPieces_step part66_478
    (sumPieces_step part66_479
    (rfl : sumPieces 360 480 0 = 0)))))))))))))

theorem pieces66_480 : sumPieces 360 480 12 = 333277 :=
  (sumPieces_step part66_480
    (sumPieces_step part66_481
    (sumPieces_step part66_482
    (sumPieces_step part66_483
    (sumPieces_step part66_484
    (sumPieces_step part66_485
    (sumPieces_step part66_486
    (sumPieces_step part66_487
    (sumPieces_step part66_488
    (sumPieces_step part66_489
    (sumPieces_step part66_490
    (sumPieces_step part66_491
    (rfl : sumPieces 360 492 0 = 0)))))))))))))

theorem pieces66_492 : sumPieces 360 492 12 = 331455 :=
  (sumPieces_step part66_492
    (sumPieces_step part66_493
    (sumPieces_step part66_494
    (sumPieces_step part66_495
    (sumPieces_step part66_496
    (sumPieces_step part66_497
    (sumPieces_step part66_498
    (sumPieces_step part66_499
    (sumPieces_step part66_500
    (sumPieces_step part66_501
    (sumPieces_step part66_502
    (sumPieces_step part66_503
    (rfl : sumPieces 360 504 0 = 0)))))))))))))

theorem pieces66_504 : sumPieces 360 504 12 = 329556 :=
  (sumPieces_step part66_504
    (sumPieces_step part66_505
    (sumPieces_step part66_506
    (sumPieces_step part66_507
    (sumPieces_step part66_508
    (sumPieces_step part66_509
    (sumPieces_step part66_510
    (sumPieces_step part66_511
    (sumPieces_step part66_512
    (sumPieces_step part66_513
    (sumPieces_step part66_514
    (sumPieces_step part66_515
    (rfl : sumPieces 360 516 0 = 0)))))))))))))

theorem pieces66_516 : sumPieces 360 516 12 = 328315 :=
  (sumPieces_step part66_516
    (sumPieces_step part66_517
    (sumPieces_step part66_518
    (sumPieces_step part66_519
    (sumPieces_step part66_520
    (sumPieces_step part66_521
    (sumPieces_step part66_522
    (sumPieces_step part66_523
    (sumPieces_step part66_524
    (sumPieces_step part66_525
    (sumPieces_step part66_526
    (sumPieces_step part66_527
    (rfl : sumPieces 360 528 0 = 0)))))))))))))

theorem pieces66_528 : sumPieces 360 528 12 = 326577 :=
  (sumPieces_step part66_528
    (sumPieces_step part66_529
    (sumPieces_step part66_530
    (sumPieces_step part66_531
    (sumPieces_step part66_532
    (sumPieces_step part66_533
    (sumPieces_step part66_534
    (sumPieces_step part66_535
    (sumPieces_step part66_536
    (sumPieces_step part66_537
    (sumPieces_step part66_538
    (sumPieces_step part66_539
    (rfl : sumPieces 360 540 0 = 0)))))))))))))

theorem pieces66_540 : sumPieces 360 540 12 = 325728 :=
  (sumPieces_step part66_540
    (sumPieces_step part66_541
    (sumPieces_step part66_542
    (sumPieces_step part66_543
    (sumPieces_step part66_544
    (sumPieces_step part66_545
    (sumPieces_step part66_546
    (sumPieces_step part66_547
    (sumPieces_step part66_548
    (sumPieces_step part66_549
    (sumPieces_step part66_550
    (sumPieces_step part66_551
    (rfl : sumPieces 360 552 0 = 0)))))))))))))

theorem pieces66_552 : sumPieces 360 552 12 = 323511 :=
  (sumPieces_step part66_552
    (sumPieces_step part66_553
    (sumPieces_step part66_554
    (sumPieces_step part66_555
    (sumPieces_step part66_556
    (sumPieces_step part66_557
    (sumPieces_step part66_558
    (sumPieces_step part66_559
    (sumPieces_step part66_560
    (sumPieces_step part66_561
    (sumPieces_step part66_562
    (sumPieces_step part66_563
    (rfl : sumPieces 360 564 0 = 0)))))))))))))

theorem pieces66_564 : sumPieces 360 564 12 = 322870 :=
  (sumPieces_step part66_564
    (sumPieces_step part66_565
    (sumPieces_step part66_566
    (sumPieces_step part66_567
    (sumPieces_step part66_568
    (sumPieces_step part66_569
    (sumPieces_step part66_570
    (sumPieces_step part66_571
    (sumPieces_step part66_572
    (sumPieces_step part66_573
    (sumPieces_step part66_574
    (sumPieces_step part66_575
    (rfl : sumPieces 360 576 0 = 0)))))))))))))

theorem pieces66_576 : sumPieces 360 576 12 = 321573 :=
  (sumPieces_step part66_576
    (sumPieces_step part66_577
    (sumPieces_step part66_578
    (sumPieces_step part66_579
    (sumPieces_step part66_580
    (sumPieces_step part66_581
    (sumPieces_step part66_582
    (sumPieces_step part66_583
    (sumPieces_step part66_584
    (sumPieces_step part66_585
    (sumPieces_step part66_586
    (sumPieces_step part66_587
    (rfl : sumPieces 360 588 0 = 0)))))))))))))

theorem pieces66_588 : sumPieces 360 588 12 = 320290 :=
  (sumPieces_step part66_588
    (sumPieces_step part66_589
    (sumPieces_step part66_590
    (sumPieces_step part66_591
    (sumPieces_step part66_592
    (sumPieces_step part66_593
    (sumPieces_step part66_594
    (sumPieces_step part66_595
    (sumPieces_step part66_596
    (sumPieces_step part66_597
    (sumPieces_step part66_598
    (sumPieces_step part66_599
    (rfl : sumPieces 360 600 0 = 0)))))))))))))

theorem pieces66_600 : sumPieces 360 600 12 = 318431 :=
  (sumPieces_step part66_600
    (sumPieces_step part66_601
    (sumPieces_step part66_602
    (sumPieces_step part66_603
    (sumPieces_step part66_604
    (sumPieces_step part66_605
    (sumPieces_step part66_606
    (sumPieces_step part66_607
    (sumPieces_step part66_608
    (sumPieces_step part66_609
    (sumPieces_step part66_610
    (sumPieces_step part66_611
    (rfl : sumPieces 360 612 0 = 0)))))))))))))

theorem pieces66_612 : sumPieces 360 612 12 = 318107 :=
  (sumPieces_step part66_612
    (sumPieces_step part66_613
    (sumPieces_step part66_614
    (sumPieces_step part66_615
    (sumPieces_step part66_616
    (sumPieces_step part66_617
    (sumPieces_step part66_618
    (sumPieces_step part66_619
    (sumPieces_step part66_620
    (sumPieces_step part66_621
    (sumPieces_step part66_622
    (sumPieces_step part66_623
    (rfl : sumPieces 360 624 0 = 0)))))))))))))

theorem pieces66_624 : sumPieces 360 624 12 = 317527 :=
  (sumPieces_step part66_624
    (sumPieces_step part66_625
    (sumPieces_step part66_626
    (sumPieces_step part66_627
    (sumPieces_step part66_628
    (sumPieces_step part66_629
    (sumPieces_step part66_630
    (sumPieces_step part66_631
    (sumPieces_step part66_632
    (sumPieces_step part66_633
    (sumPieces_step part66_634
    (sumPieces_step part66_635
    (rfl : sumPieces 360 636 0 = 0)))))))))))))

theorem pieces66_636 : sumPieces 360 636 12 = 316389 :=
  (sumPieces_step part66_636
    (sumPieces_step part66_637
    (sumPieces_step part66_638
    (sumPieces_step part66_639
    (sumPieces_step part66_640
    (sumPieces_step part66_641
    (sumPieces_step part66_642
    (sumPieces_step part66_643
    (sumPieces_step part66_644
    (sumPieces_step part66_645
    (sumPieces_step part66_646
    (sumPieces_step part66_647
    (rfl : sumPieces 360 648 0 = 0)))))))))))))

theorem pieces66_648 : sumPieces 360 648 12 = 315087 :=
  (sumPieces_step part66_648
    (sumPieces_step part66_649
    (sumPieces_step part66_650
    (sumPieces_step part66_651
    (sumPieces_step part66_652
    (sumPieces_step part66_653
    (sumPieces_step part66_654
    (sumPieces_step part66_655
    (sumPieces_step part66_656
    (sumPieces_step part66_657
    (sumPieces_step part66_658
    (sumPieces_step part66_659
    (rfl : sumPieces 360 660 0 = 0)))))))))))))

theorem pieces66_660 : sumPieces 360 660 12 = 314609 :=
  (sumPieces_step part66_660
    (sumPieces_step part66_661
    (sumPieces_step part66_662
    (sumPieces_step part66_663
    (sumPieces_step part66_664
    (sumPieces_step part66_665
    (sumPieces_step part66_666
    (sumPieces_step part66_667
    (sumPieces_step part66_668
    (sumPieces_step part66_669
    (sumPieces_step part66_670
    (sumPieces_step part66_671
    (rfl : sumPieces 360 672 0 = 0)))))))))))))

theorem pieces66_672 : sumPieces 360 672 12 = 313296 :=
  (sumPieces_step part66_672
    (sumPieces_step part66_673
    (sumPieces_step part66_674
    (sumPieces_step part66_675
    (sumPieces_step part66_676
    (sumPieces_step part66_677
    (sumPieces_step part66_678
    (sumPieces_step part66_679
    (sumPieces_step part66_680
    (sumPieces_step part66_681
    (sumPieces_step part66_682
    (sumPieces_step part66_683
    (rfl : sumPieces 360 684 0 = 0)))))))))))))

theorem pieces66_684 : sumPieces 360 684 12 = 312622 :=
  (sumPieces_step part66_684
    (sumPieces_step part66_685
    (sumPieces_step part66_686
    (sumPieces_step part66_687
    (sumPieces_step part66_688
    (sumPieces_step part66_689
    (sumPieces_step part66_690
    (sumPieces_step part66_691
    (sumPieces_step part66_692
    (sumPieces_step part66_693
    (sumPieces_step part66_694
    (sumPieces_step part66_695
    (rfl : sumPieces 360 696 0 = 0)))))))))))))

theorem pieces66_696 : sumPieces 360 696 12 = 311931 :=
  (sumPieces_step part66_696
    (sumPieces_step part66_697
    (sumPieces_step part66_698
    (sumPieces_step part66_699
    (sumPieces_step part66_700
    (sumPieces_step part66_701
    (sumPieces_step part66_702
    (sumPieces_step part66_703
    (sumPieces_step part66_704
    (sumPieces_step part66_705
    (sumPieces_step part66_706
    (sumPieces_step part66_707
    (rfl : sumPieces 360 708 0 = 0)))))))))))))

theorem pieces66_708 : sumPieces 360 708 12 = 310880 :=
  (sumPieces_step part66_708
    (sumPieces_step part66_709
    (sumPieces_step part66_710
    (sumPieces_step part66_711
    (sumPieces_step part66_712
    (sumPieces_step part66_713
    (sumPieces_step part66_714
    (sumPieces_step part66_715
    (sumPieces_step part66_716
    (sumPieces_step part66_717
    (sumPieces_step part66_718
    (sumPieces_step part66_719
    (rfl : sumPieces 360 720 0 = 0)))))))))))))

set_option maxRecDepth 10000 in
theorem join66_372_24 : sumPieces 360 372 24 = 740502 :=
  @sumPieces_join 360 372 12 12 376355 364147 pieces66_372 pieces66_384

set_option maxRecDepth 10000 in
theorem join66_360_36 : sumPieces 360 360 36 = 1151786 :=
  @sumPieces_join 360 360 12 24 411284 740502 pieces66_360 join66_372_24

set_option maxRecDepth 10000 in
theorem join66_396_24 : sumPieces 360 396 24 = 708755 :=
  @sumPieces_join 360 396 12 12 357404 351351 pieces66_396 pieces66_408

set_option maxRecDepth 10000 in
theorem join66_420_24 : sumPieces 360 420 24 = 690640 :=
  @sumPieces_join 360 420 12 12 347334 343306 pieces66_420 pieces66_432

set_option maxRecDepth 10000 in
theorem join66_396_48 : sumPieces 360 396 48 = 1399395 :=
  @sumPieces_join 360 396 24 24 708755 690640 join66_396_24 join66_420_24

set_option maxRecDepth 10000 in
theorem join66_360_84 : sumPieces 360 360 84 = 2551181 :=
  @sumPieces_join 360 360 36 48 1151786 1399395 join66_360_36 join66_396_48

set_option maxRecDepth 10000 in
theorem join66_444_24 : sumPieces 360 444 24 = 678577 :=
  @sumPieces_join 360 444 12 12 340683 337894 pieces66_444 pieces66_456

set_option maxRecDepth 10000 in
theorem join66_468_24 : sumPieces 360 468 24 = 669131 :=
  @sumPieces_join 360 468 12 12 335854 333277 pieces66_468 pieces66_480

set_option maxRecDepth 10000 in
theorem join66_444_48 : sumPieces 360 444 48 = 1347708 :=
  @sumPieces_join 360 444 24 24 678577 669131 join66_444_24 join66_468_24

set_option maxRecDepth 10000 in
theorem join66_492_24 : sumPieces 360 492 24 = 661011 :=
  @sumPieces_join 360 492 12 12 331455 329556 pieces66_492 pieces66_504

set_option maxRecDepth 10000 in
theorem join66_516_24 : sumPieces 360 516 24 = 654892 :=
  @sumPieces_join 360 516 12 12 328315 326577 pieces66_516 pieces66_528

set_option maxRecDepth 10000 in
theorem join66_492_48 : sumPieces 360 492 48 = 1315903 :=
  @sumPieces_join 360 492 24 24 661011 654892 join66_492_24 join66_516_24

set_option maxRecDepth 10000 in
theorem join66_444_96 : sumPieces 360 444 96 = 2663611 :=
  @sumPieces_join 360 444 48 48 1347708 1315903 join66_444_48 join66_492_48

set_option maxRecDepth 10000 in
theorem join66_360_180 : sumPieces 360 360 180 = 5214792 :=
  @sumPieces_join 360 360 84 96 2551181 2663611 join66_360_84 join66_444_96

set_option maxRecDepth 10000 in
theorem join66_552_24 : sumPieces 360 552 24 = 646381 :=
  @sumPieces_join 360 552 12 12 323511 322870 pieces66_552 pieces66_564

set_option maxRecDepth 10000 in
theorem join66_540_36 : sumPieces 360 540 36 = 972109 :=
  @sumPieces_join 360 540 12 24 325728 646381 pieces66_540 join66_552_24

set_option maxRecDepth 10000 in
theorem join66_576_24 : sumPieces 360 576 24 = 641863 :=
  @sumPieces_join 360 576 12 12 321573 320290 pieces66_576 pieces66_588

set_option maxRecDepth 10000 in
theorem join66_600_24 : sumPieces 360 600 24 = 636538 :=
  @sumPieces_join 360 600 12 12 318431 318107 pieces66_600 pieces66_612

set_option maxRecDepth 10000 in
theorem join66_576_48 : sumPieces 360 576 48 = 1278401 :=
  @sumPieces_join 360 576 24 24 641863 636538 join66_576_24 join66_600_24

set_option maxRecDepth 10000 in
theorem join66_540_84 : sumPieces 360 540 84 = 2250510 :=
  @sumPieces_join 360 540 36 48 972109 1278401 join66_540_36 join66_576_48

set_option maxRecDepth 10000 in
theorem join66_624_24 : sumPieces 360 624 24 = 633916 :=
  @sumPieces_join 360 624 12 12 317527 316389 pieces66_624 pieces66_636

set_option maxRecDepth 10000 in
theorem join66_648_24 : sumPieces 360 648 24 = 629696 :=
  @sumPieces_join 360 648 12 12 315087 314609 pieces66_648 pieces66_660

set_option maxRecDepth 10000 in
theorem join66_624_48 : sumPieces 360 624 48 = 1263612 :=
  @sumPieces_join 360 624 24 24 633916 629696 join66_624_24 join66_648_24

set_option maxRecDepth 10000 in
theorem join66_672_24 : sumPieces 360 672 24 = 625918 :=
  @sumPieces_join 360 672 12 12 313296 312622 pieces66_672 pieces66_684

set_option maxRecDepth 10000 in
theorem join66_696_24 : sumPieces 360 696 24 = 622811 :=
  @sumPieces_join 360 696 12 12 311931 310880 pieces66_696 pieces66_708

set_option maxRecDepth 10000 in
theorem join66_672_48 : sumPieces 360 672 48 = 1248729 :=
  @sumPieces_join 360 672 24 24 625918 622811 join66_672_24 join66_696_24

set_option maxRecDepth 10000 in
theorem join66_624_96 : sumPieces 360 624 96 = 2512341 :=
  @sumPieces_join 360 624 48 48 1263612 1248729 join66_624_48 join66_672_48

set_option maxRecDepth 10000 in
theorem join66_540_180 : sumPieces 360 540 180 = 4762851 :=
  @sumPieces_join 360 540 84 96 2250510 2512341 join66_540_84 join66_624_96

set_option maxRecDepth 10000 in
theorem total66 : sumPieces 360 360 360 = 9977643 :=
  @sumPieces_join 360 360 180 180 5214792 4762851 join66_360_180 join66_540_180

theorem count65 : OMA.S_oeis_a228945.a 65 = 10088565 := by
  rw [OMA.S_oeis_a228945.a, OMA.S_oeis_a228945.Records.H65]
  change ((Finset.range (2*(width*342)+1)).filter (fun p => p.Prime ∧ (p+2*(width*342)).Prime)).card = _
  rw [pairs_card _ (by decide), pairs_pieces, total65]

theorem count66 : OMA.S_oeis_a228945.a 66 = 9977643 := by
  rw [OMA.S_oeis_a228945.a, OMA.S_oeis_a228945.Records.H66]
  change ((Finset.range (2*(width*360)+1)).filter (fun p => p.Prime ∧ (p+2*(width*360)).Prime)).card = _
  rw [pairs_card _ (by decide), pairs_pieces, total66]

end OMA.S_oeis_a228945.Sieve

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a228945.main) := by
  intro h
  have h65 := h.1 65 (by decide)
  rw [show 65+1=66 by decide, OMA.S_oeis_a228945.Sieve.count65,
    OMA.S_oeis_a228945.Sieve.count66] at h65
  omega
