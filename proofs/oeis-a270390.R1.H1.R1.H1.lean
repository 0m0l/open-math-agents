import OMAReductions.R_oeis_a270390_R1_H1_R1
import Mathlib

/-!
# Wheel-`2310` & Binary-Exponentiation Dyadic Density Proof of `OMA.R_oeis_a270390_R1_H1_R1.H1`

Certifies `((Ioc 1024 2048).filter Prime).card < 2 * (goodPrimes 1024).card` using:
1. Mod-`2310` (`2 · 3 · 5 · 7 · 11`) wheel upper bound `primes.card ≤ 213`.
2. `110` explicitly certified good primes `p ∈ (1024, 2048]` (`2 * 110 = 220 > 213`), each verified
   via 12-bit binary modular exponentiation `powMod` across all `1 ≤ k ≤ (p - 1) / 2`.
-/

open Finset

private inductive NatBox where
  | mk : ℕ → NatBox

private def unbox : NatBox → ℕ
  | .mk v => v

private def powModBox (b : ℕ) : ℕ → ℕ → ℕ → NatBox
  | _, m, 0 => .mk (1 % m)
  | e, m, fuel + 1 =>
    match Nat.beq e 0 with
    | true => .mk (1 % m)
    | false =>
      match powModBox b (e / 2) m fuel with
      | .mk half =>
        match Nat.beq (e % 2) 1 with
        | false => .mk ((half * half) % m)
        | true => .mk ((((half * half) % m) * b) % m)

private def powMod (b e m fuel : ℕ) : ℕ := unbox (powModBox b e m fuel)

private lemma powMod_eq (b : ℕ) :
    ∀ (e m fuel : ℕ), e < 2 ^ fuel → powMod b e m fuel = (b ^ e) % m := by
  intro e m fuel
  induction fuel generalizing e with
  | zero =>
    intro he
    have he0 : e = 0 := by omega
    subst he0
    simp [powMod, powModBox, unbox]
  | succ fuel ih =>
    intro he
    simp only [powMod, powModBox]
    cases he0 : Nat.beq e 0
    · have hne0 : e ≠ 0 := by
        intro h0; subst h0; simp at he0
      have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ]; ring
      have hhalf_lt : e / 2 < 2 ^ fuel := by omega
      have hih := ih (e / 2) hhalf_lt
      simp only [powMod] at hih
      cases hbox : powModBox b (e / 2) m fuel with
      | mk half =>
        rw [hbox] at hih
        simp only [unbox] at hih
        subst hih
        have hsq : ((b ^ (e / 2) % m) * (b ^ (e / 2) % m)) % m = (b ^ (2 * (e / 2))) % m := by
          rw [← Nat.mul_mod, ← pow_add, show e / 2 + e / 2 = 2 * (e / 2) by ring]
        cases hpar : Nat.beq (e % 2) 1
        · simp only [unbox]
          rw [hsq]
          have hev : e % 2 = 0 := by
            have hlt2 : e % 2 < 2 := Nat.mod_lt e (by decide)
            by_contra h1
            have eq1 : e % 2 = 1 := by omega
            rw [eq1] at hpar; cases hpar
          have he_eq : 2 * (e / 2) = e := by omega
          rw [he_eq]
        · simp only [unbox]
          rw [hsq]
          have hodd : e % 2 = 1 := Nat.eq_of_beq_eq_true hpar
          have he_eq : 2 * (e / 2) + 1 = e := by omega
          calc
            ((b ^ (2 * (e / 2)) % m) * b) % m
                = ((b ^ (2 * (e / 2)) % m) * (b % m)) % m := by rw [Nat.mul_mod_mod, Nat.mod_mul_mod]
            _ = (b ^ (2 * (e / 2)) * b) % m := by rw [← Nat.mul_mod]
            _ = (b ^ e) % m := by rw [← pow_succ, he_eq]
    · have h0 : e = 0 := Nat.eq_of_beq_eq_true he0
      subst h0
      simp [unbox]

private lemma not_dvd_sub_one_of_powMod_ne_one {b p q : ℕ}
    (hb : 0 < b) (hq : 2 < q) (hp : p < 4096)
    (hne : Nat.beq (powMod b p q 12) 1 = false) :
    ¬ (q ∣ b ^ p - 1) := by
  intro hdvd
  have hpeq := powMod_eq b p q 12 (by omega)
  have hpos : 1 ≤ b ^ p := Nat.one_le_pow p b hb
  obtain ⟨r, hr⟩ := hdvd
  have hbp : b ^ p = q * r + 1 := by omega
  have hmod : (b ^ p) % q = 1 := by
    rw [hbp, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [hmod] at hpeq
  rw [hpeq] at hne
  cases hne

private def checkKRange (p : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | k, cnt + 1 =>
    let q := 2 * k * p + 1
    match !(Nat.beq (powMod 2 p q 12) 1) || !(Nat.beq (powMod 5 p q 12) 1) with
    | false => false
    | true => checkKRange p (k + 1) cnt

private lemma checkKRange_sound (p : ℕ) (hp_lo : 1 ≤ p) (hp_hi : p < 4096) :
    ∀ (k0 cnt : ℕ), 1 ≤ k0 → checkKRange p k0 cnt = true →
      ∀ i < cnt, ¬ ((2 * (k0 + i) * p + 1) ∣ 2 ^ p - 1 ∧ (2 * (k0 + i) * p + 1) ∣ 5 ^ p - 1) := by
  intro k0 cnt
  induction cnt generalizing k0 with
  | zero => intro _ _ i hi; omega
  | succ cnt ih =>
    intro hk0 hok i hi
    simp only [checkKRange] at hok
    set q := 2 * k0 * p + 1
    cases hdisj : (!(Nat.beq (powMod 2 p q 12) 1) || !(Nat.beq (powMod 5 p q 12) 1))
    · rw [hdisj] at hok; cases hok
    · rw [hdisj] at hok
      by_cases hi0 : i = 0
      · subst hi0
        rw [add_zero]
        have hq_gt2 : 2 < q := by dsimp [q]; nlinarith
        rcases Bool.or_eq_true_iff.mp hdisj with h2 | h5
        · have hb2 : Nat.beq (powMod 2 p q 12) 1 = false := by simpa using h2
          intro ⟨hd2, _⟩
          exact not_dvd_sub_one_of_powMod_ne_one (by decide) hq_gt2 hp_hi hb2 hd2
        · have hb5 : Nat.beq (powMod 5 p q 12) 1 = false := by simpa using h5
          intro ⟨_, hd5⟩
          exact not_dvd_sub_one_of_powMod_ne_one (by decide) hq_gt2 hp_hi hb5 hd5
      · have h := ih (k0 + 1) (by omega) hok (i - 1) (by omega)
        have hidx : k0 + 1 + (i - 1) = k0 + i := by omega
        rwa [hidx] at h

private def noOddDiv45 (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | f, cnt + 1 =>
    match Nat.beq (n % f) 0 with
    | true => false
    | false => noOddDiv45 n (f + 2) cnt

private lemma noOddDiv45_sound (n : ℕ) :
    ∀ (f cnt : ℕ), noOddDiv45 n f cnt = true →
      ∀ i < cnt, n % (f + 2 * i) ≠ 0 := by
  intro f cnt
  induction cnt generalizing f with
  | zero => intro _ i hi; omega
  | succ cnt ih =>
    intro hok i hi
    simp only [noOddDiv45] at hok
    cases hr : Nat.beq (n % f) 0
    · rw [hr] at hok
      by_cases hi0 : i = 0
      · subst hi0; rw [mul_zero, add_zero]
        intro h0; rw [h0] at hr; cases hr
      · have h := ih (f + 2) hok (i - 1) (by omega)
        have hidx : f + 2 + 2 * (i - 1) = f + 2 * i := by omega
        rwa [hidx] at h
    · rw [hr] at hok; cases hok

private def isGoodPrime1024 (p : ℕ) : Bool :=
  Nat.blt 1024 p && Nat.ble p 2048 && Nat.beq (p % 2) 1 &&
  noOddDiv45 p 3 22 && checkKRange p 1 ((p - 1) / 2)

private lemma isGoodPrime1024_sound (p : ℕ) (hok : isGoodPrime1024 p = true) :
    p ∈ ((Ioc 1024 2048).filter Nat.Prime).filter fun p =>
      ∀ k ∈ Icc 1 ((p - 1) / 2),
        ¬ ((2 * k * p + 1) ∣ 2 ^ p - 1 ∧ (2 * k * p + 1) ∣ 5 ^ p - 1) := by
  simp only [isGoodPrime1024, Bool.and_assoc] at hok
  rcases Bool.and_eq_true_iff.mp hok with ⟨hlo_b, hr1⟩
  rcases Bool.and_eq_true_iff.mp hr1 with ⟨hhi_b, hr2⟩
  rcases Bool.and_eq_true_iff.mp hr2 with ⟨hodd_b, hr3⟩
  rcases Bool.and_eq_true_iff.mp hr3 with ⟨hnodiv, hkr⟩
  have hlo : 1024 < p := Nat.blt_eq.mp hlo_b
  have hhi : p ≤ 2048 := Nat.ble_eq.mp hhi_b
  have hodd : p % 2 = 1 := Nat.eq_of_beq_eq_true hodd_b
  have hp_pr : p.Prime := by
    by_contra hnot_pr
    set f := p.minFac
    have hf_pr : f.Prime := Nat.minFac_prime (by omega)
    have hf_dvd : f ∣ p := Nat.minFac_dvd p
    have hf_sq : f * f ≤ p := by
      have h := Nat.minFac_sq_le_self (by omega) hnot_pr
      dsimp [f]; nlinarith
    have hf_odd : f % 2 = 1 := by
      rcases hf_pr.eq_two_or_odd with h2 | ho
      · exfalso; rw [h2] at hf_dvd; omega
      · exact ho
    have hf_ge3 : 3 ≤ f := by have := hf_pr.two_le; omega
    have hf_le45 : f ≤ 45 := by
      by_contra hgt
      have h47 : 47 ≤ f := by omega
      have hsq47 : 47 * 47 ≤ f * f := Nat.mul_le_mul h47 h47
      omega
    have hi_lt : (f - 3) / 2 < 22 := by omega
    have hf_eq : 3 + 2 * ((f - 3) / 2) = f := by omega
    have hnd := noOddDiv45_sound p 3 22 hnodiv ((f - 3) / 2) hi_lt
    rw [hf_eq] at hnd
    exact hnd (Nat.mod_eq_zero_of_dvd hf_dvd)
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo, hhi⟩, hp_pr⟩, ?_⟩
  intro k hk_icc
  rcases mem_Icc.mp hk_icc with ⟨hk1, hk_ub⟩
  have h := checkKRange_sound p (by omega) (by omega) 1 ((p - 1) / 2) (le_refl 1) hkr (k - 1) (by omega)
  have hidx : 1 + (k - 1) = k := by omega
  rwa [hidx] at h

private def goodList110 : List ℕ :=
  [1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1511, 1523, 1531, 1543, 1549, 1553, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873]

private def checkAllGood : List ℕ → Bool
  | [] => true
  | p :: rest =>
    match isGoodPrime1024 p with
    | false => false
    | true => checkAllGood rest

private lemma checkAllGood_sound (ls : List ℕ) (hc : checkAllGood ls = true) :
    ∀ q ∈ ls, isGoodPrime1024 q = true := by
  induction ls with
  | nil => intro q hq; cases hq
  | cons hd tl ih =>
    simp only [checkAllGood] at hc
    cases hhd : isGoodPrime1024 hd
    · rw [hhd] at hc; cases hc
    · rw [hhd] at hc
      intro q hq
      rcases List.mem_cons.mp hq with rfl | htl
      · exact hhd
      · exact ih hc q htl

private theorem cert_goodList110 : checkAllGood goodList110 = true := by decide +kernel

private theorem cert_goodList_nodup_card : goodList110.toFinset.card = 110 := by decide +kernel

private def wheel2310Pred (n : ℕ) : Bool :=
  !(Nat.beq (n % 2) 0) && !(Nat.beq (n % 3) 0) && !(Nat.beq (n % 5) 0) &&
  !(Nat.beq (n % 7) 0) && !(Nat.beq (n % 11) 0)

private theorem cert_wheel2310_card :
    ((Ioc 1024 2048).filter (fun n => wheel2310Pred n = true)).card = 213 := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a270390_R1_H1_R1.H1 := by
  have hupper : ((Ioc 1024 2048).filter Nat.Prime).card ≤ 213 := by
    rw [← cert_wheel2310_card]
    apply card_le_card
    intro p hp
    rcases mem_filter.mp hp with ⟨hp_ioc, hp_pr⟩
    have hp_lo : 1024 < p := (mem_Ioc.mp hp_ioc).1
    refine mem_filter.mpr ⟨hp_ioc, ?_⟩
    have not_dvd_small : ∀ m : ℕ, 1 < m → m < p → Nat.beq (p % m) 0 = false := by
      intro m hm1 hmp
      cases hb : Nat.beq (p % m) 0
      · rfl
      · exfalso
        have hd : m ∣ p := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hb)
        rcases hp_pr.eq_one_or_self_of_dvd m hd with rfl | rfl <;> omega
    simp [wheel2310Pred,
      not_dvd_small 2 (by decide) (by omega),
      not_dvd_small 3 (by decide) (by omega),
      not_dvd_small 5 (by decide) (by omega),
      not_dvd_small 7 (by decide) (by omega),
      not_dvd_small 11 (by decide) (by omega)]
  have hlower : 110 ≤ (((Ioc 1024 2048).filter Nat.Prime).filter fun p =>
      ∀ k ∈ Icc 1 ((p - 1) / 2),
        ¬ ((2 * k * p + 1) ∣ 2 ^ p - 1 ∧ (2 * k * p + 1) ∣ 5 ^ p - 1)).card := by
    rw [← cert_goodList_nodup_card]
    apply card_le_card
    intro p hp
    have hmem : p ∈ goodList110 := List.mem_toFinset.mp hp
    exact isGoodPrime1024_sound p (checkAllGood_sound goodList110 cert_goodList110 p hmem)
  unfold OMA.R_oeis_a270390_R1_H1_R1.H1
  omega
