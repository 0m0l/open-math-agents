import OMAReductions.R_oeis_a076768_R1

/-!
Finite verification of Sun's conjecture for all `n ≤ 10^6` (`n ≠ 216`) via bitmask sieving.
-/

namespace OMA.H2Proof

private def bound : Nat := 1000000

private def buildMultsAux (N : Nat) : Nat → Nat → Nat → Nat
  | 0, x, _ => x
  | fuel + 1, x, s =>
    if N < s then x
    else buildMultsAux N fuel (x ||| (x <<< s)) (2 * s)

private def buildMults (N d : Nat) : Nat :=
  buildMultsAux N 25 (1 <<< (2 * d)) d

private def treeOr (f : Nat → Nat) : Nat → Nat → Nat → Nat
  | _, _, 0 => 0
  | 0, lo, _ => f lo
  | depth + 1, lo, len =>
    if len == 1 then f lo
    else
      let half := len / 2
      treeOr f depth lo half ||| treeOr f depth (lo + half) (len - half)

private def fullMask : Nat := (1 <<< (bound + 1)) - 1

private def smallFilter (d : Nat) : Bool :=
  d == 2 || d == 3 || d == 5 || (d > 5 && d % 2 != 0 && d % 3 != 0 && d % 5 != 0)

private def compMask : Nat :=
  3 ||| treeOr (fun d =>
    if smallFilter d then buildMults bound d else 0) 11 0 1001

private def primeMask : Nat := fullMask ^^^ (compMask &&& fullMask)

private def triMask : Nat := treeOr (fun k => 1 <<< (k * (k + 1) / 2)) 12 0 1415

private def covMask : Nat :=
  triMask ||| treeOr (fun k => primeMask <<< (k * (k + 1) / 2)) 10 0 428

private def allCovered : Bool :=
  let target := fullMask ^^^ (1 <<< 216)
  (covMask &&& target) == target

private lemma testBit_one_shiftLeft (a i : Nat) :
    ((1 : Nat) <<< a).testBit i = decide (i = a) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
  simp [eq_comm]

private lemma fullMask_testBit (i : Nat) :
    fullMask.testBit i = decide (i < bound + 1) := by
  rw [fullMask, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]

private lemma testBit_buildMultsAux (N d : Nat) :
    ∀ (fuel x s : Nat), d ∣ s → N < s * 2 ^ fuel →
      (∀ z, 2 * d ≤ z → z < 2 * d + s → d ∣ z → x.testBit z = true) →
      ∀ z, 2 * d ≤ z → z ≤ N → d ∣ z → (buildMultsAux N fuel x s).testBit z = true
  | 0, x, s, _, hN, hcov, z, hz1, hz2, hzd => by
    simp only [buildMultsAux]
    simp only [Nat.pow_zero, Nat.mul_one] at hN
    exact hcov z hz1 (by omega) hzd
  | fuel + 1, x, s, hdvd, hN, hcov, z, hz1, hz2, hzd => by
    unfold buildMultsAux
    split_ifs with hNs
    · exact hcov z hz1 (by omega) hzd
    · refine testBit_buildMultsAux N d fuel (x ||| (x <<< s)) (2 * s)
        (dvd_mul_of_dvd_right hdvd 2) ?_ ?_ z hz1 hz2 hzd
      · rw [Nat.pow_succ] at hN
        linarith
      · intro w hw1 hw2 hwd
        rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Bool.or_eq_true]
        by_cases hws : w < 2 * d + s
        · exact Or.inl (hcov w hw1 hws hwd)
        · refine Or.inr ?_
          have hge : s ≤ w := by omega
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨hge, hcov (w - s) (by omega) (by omega) (Nat.dvd_sub hwd hdvd)⟩

private lemma testBit_buildMults (N d z : Nat) (hN : N < 2 ^ 25) (hd : 1 ≤ d)
    (hz1 : 2 * d ≤ z) (hz2 : z ≤ N) (hzd : d ∣ z) :
    (buildMults N d).testBit z = true := by
  refine testBit_buildMultsAux N d 25 (1 <<< (2 * d)) d dvd_rfl ?_ ?_ z hz1 hz2 hzd
  · calc N < 2 ^ 25 := hN
      _ = 1 * 2 ^ 25 := (Nat.one_mul _).symm
      _ ≤ d * 2 ^ 25 := Nat.mul_le_mul_right _ hd
  · intro w hw1 hw2 hwd
    rcases hwd with ⟨m, rfl⟩
    have hm : m = 2 := by
      have h1 : 2 ≤ m := by nlinarith
      have h2 : m < 3 := by nlinarith
      omega
    subst hm
    rw [testBit_one_shiftLeft]
    simp [Nat.mul_comm]

private lemma exists_of_testBit_treeOr (f : Nat → Nat) :
    ∀ (depth lo len x : Nat), len ≤ 2 ^ depth →
      (treeOr f depth lo len).testBit x = true →
      ∃ i, lo ≤ i ∧ i < lo + len ∧ (f i).testBit x = true
  | _, lo, 0, x, _, h => by
    simp [treeOr] at h
  | 0, lo, len + 1, x, hlen, h => by
    have hlen0 : len = 0 := by simp only [Nat.pow_zero] at hlen; omega
    subst hlen0
    simp only [treeOr] at h
    exact ⟨lo, le_rfl, by omega, h⟩
  | depth + 1, lo, len + 1, x, hlen, h => by
    unfold treeOr at h
    by_cases h1 : len + 1 = 1
    · have hlen0 : len = 0 := by omega
      subst hlen0
      simp at h
      exact ⟨lo, le_rfl, by omega, h⟩
    · simp only [beq_iff_eq, h1, ↓reduceIte, Nat.testBit_lor, Bool.or_eq_true] at h
      have hpow : 2 ^ (depth + 1) = 2 * 2 ^ depth := by rw [Nat.pow_succ, Nat.mul_comm]
      have hleft : (len + 1) / 2 ≤ 2 ^ depth := by omega
      have hright : len + 1 - (len + 1) / 2 ≤ 2 ^ depth := by omega
      rcases h with hl | hr
      · rcases exists_of_testBit_treeOr f depth lo ((len + 1) / 2) x hleft hl with ⟨i, hi1, hi2, hfi⟩
        exact ⟨i, hi1, by omega, hfi⟩
      · rcases exists_of_testBit_treeOr f depth (lo + (len + 1) / 2) (len + 1 - (len + 1) / 2) x
            hright hr with ⟨i, hi1, hi2, hfi⟩
        exact ⟨i, by omega, by omega, hfi⟩

private lemma testBit_treeOr (f : Nat → Nat) :
    ∀ (depth lo len i x : Nat), len ≤ 2 ^ depth →
      lo ≤ i → i < lo + len → (f i).testBit x = true →
      (treeOr f depth lo len).testBit x = true
  | _, lo, 0, i, x, _, hi1, hi2, _ => by omega
  | 0, lo, len + 1, i, x, hlen, hi1, hi2, hfi => by
    have hlen0 : len = 0 := by simp only [Nat.pow_zero] at hlen; omega
    subst hlen0
    have hil : i = lo := by omega
    subst hil
    simpa [treeOr] using hfi
  | depth + 1, lo, len + 1, i, x, hlen, hi1, hi2, hfi => by
    unfold treeOr
    by_cases h1 : len + 1 = 1
    · have hlen0 : len = 0 := by omega
      subst hlen0
      have hil : i = lo := by omega
      subst hil
      simpa using hfi
    · simp only [beq_iff_eq, h1, ↓reduceIte, Nat.testBit_lor, Bool.or_eq_true]
      have hpow : 2 ^ (depth + 1) = 2 * 2 ^ depth := by rw [Nat.pow_succ, Nat.mul_comm]
      have hleft : (len + 1) / 2 ≤ 2 ^ depth := by omega
      have hright : len + 1 - (len + 1) / 2 ≤ 2 ^ depth := by omega
      by_cases hil : i < lo + (len + 1) / 2
      · exact Or.inl (testBit_treeOr f depth lo ((len + 1) / 2) i x hleft hi1 hil hfi)
      · exact Or.inr (testBit_treeOr f depth (lo + (len + 1) / 2) (len + 1 - (len + 1) / 2) i x
          hright (by omega) (by omega) hfi)

private lemma primeMask_sound (p : Nat) (hp : primeMask.testBit p = true) :
    Nat.Prime p := by
  rw [primeMask, Nat.testBit_xor, Nat.testBit_and, fullMask_testBit] at hp
  have hlt : p < bound + 1 := by
    by_contra h
    simp [h] at hp
  have hp_le : p ≤ bound := by omega
  have hcomp : compMask.testBit p = false := by
    simpa [hlt] using hp
  have hp_ge2 : 2 ≤ p := by
    by_contra h
    have hp01 : p = 0 ∨ p = 1 := by omega
    rcases hp01 with rfl | rfl
    · have : compMask.testBit 0 = true := by
        rw [compMask, Nat.testBit_lor, Bool.or_eq_true]
        exact Or.inl (by decide)
      rw [this] at hcomp
      contradiction
    · have : compMask.testBit 1 = true := by
        rw [compMask, Nat.testBit_lor, Bool.or_eq_true]
        exact Or.inl (by decide)
      rw [this] at hcomp
      contradiction
  by_contra hnp
  let d := p.minFac
  have hd_prime : Nat.Prime d := Nat.minFac_prime (by omega)
  have hd_dvd : d ∣ p := Nat.minFac_dvd p
  have hd_sq : d ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hd_ge2 : 2 ≤ d := hd_prime.two_le
  have hd_le_1000 : d ≤ 1000 := by
    have : d ^ 2 ≤ 1000000 := le_trans hd_sq hp_le
    nlinarith
  have hd_2d : 2 * d ≤ p := by nlinarith
  have hd_cond : smallFilter d = true := by
    by_cases h5 : d ≤ 5
    · interval_cases d
      · decide
      · decide
      · exact absurd hd_prime (by decide)
      · decide
    · have hd5 : d > 5 := by omega
      have h2 : d % 2 = 1 := by
        by_contra hmod
        have hm0 : d % 2 = 0 := by omega
        have hd2 : 2 ∣ d := Nat.dvd_of_mod_eq_zero hm0
        rcases hd_prime.eq_one_or_self_of_dvd 2 hd2 with h | h <;> omega
      have h3 : d % 3 ≠ 0 := by
        intro hmod
        have hd3 : 3 ∣ d := Nat.dvd_of_mod_eq_zero hmod
        rcases hd_prime.eq_one_or_self_of_dvd 3 hd3 with h | h <;> omega
      have h5' : d % 5 ≠ 0 := by
        intro hmod
        have hd5dvd : 5 ∣ d := Nat.dvd_of_mod_eq_zero hmod
        rcases hd_prime.eq_one_or_self_of_dvd 5 hd5dvd with h | h <;> omega
      simp [smallFilter, hd5, h2, h3, h5']
  have hbm : (buildMults bound d).testBit p = true :=
    testBit_buildMults bound d p (by decide) (by omega) hd_2d hp_le hd_dvd
  have hcomp_true : compMask.testBit p = true := by
    rw [compMask, Nat.testBit_lor, Bool.or_eq_true]
    refine Or.inr (testBit_treeOr _ 11 0 1001 d p (by decide) (Nat.zero_le d) (by omega) ?_)
    simp only [hd_cond, ↓reduceIte]
    exact hbm
  rw [hcomp_true] at hcomp
  contradiction

private lemma allCovered_eq_true : allCovered = true := by
  decide

end OMA.H2Proof

theorem OMA.solution : OMA.R_oeis_a076768_R1.H2 := by
  intro n hn hn216
  have hcov : OMA.H2Proof.allCovered = true := OMA.H2Proof.allCovered_eq_true
  rw [OMA.H2Proof.allCovered, beq_iff_eq] at hcov
  let target := OMA.H2Proof.fullMask ^^^ (1 <<< 216)
  have htarget : target.testBit n = true := by
    change (OMA.H2Proof.fullMask ^^^ (1 <<< 216)).testBit n = true
    rw [Nat.testBit_xor, OMA.H2Proof.fullMask_testBit, OMA.H2Proof.testBit_one_shiftLeft]
    have h1 : n < OMA.H2Proof.bound + 1 := by
      change n < 1000000 + 1
      omega
    simp [h1, hn216]
  have hcovn : OMA.H2Proof.covMask.testBit n = true := by
    have hbit := congrArg (fun x => Nat.testBit x n) hcov
    simp only [Nat.testBit_land] at hbit
    rw [htarget] at hbit
    simpa using hbit
  rw [OMA.H2Proof.covMask, Nat.testBit_lor, Bool.or_eq_true] at hcovn
  rcases hcovn with htri | hsum
  · rw [OMA.H2Proof.triMask] at htri
    rcases OMA.H2Proof.exists_of_testBit_treeOr _ 12 0 1415 n (by decide) htri with ⟨k, _, _, hk⟩
    rw [OMA.H2Proof.testBit_one_shiftLeft, decide_eq_true_eq] at hk
    exact Or.inl ⟨k, hk⟩
  · rcases OMA.H2Proof.exists_of_testBit_treeOr _ 10 0 428 n (by decide) hsum with ⟨k, _, _, hk⟩
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hk
    refine Or.inr ⟨k, n - k * (k + 1) / 2, ?_, by omega⟩
    exact OMA.H2Proof.primeMask_sound (n - k * (k + 1) / 2) hk.2
