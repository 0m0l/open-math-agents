import OMAReductions.R_oeis_a375345_R2

-- Reduction oeis-a375345.R2.H2.R1
-- Credit: @TheBeems

namespace OMA.R_oeis_a375345_R2_H2_R1

private theorem row_total (p q : ℕ) (hp : p.Prime) (hq : 1 < q) (hqOdd : Odd q) :
    let r := (p * q - p) / 2 - 1
    let x := (p * q + p) / 2 + p
    let t := p * q + p - 1
    x + r = t ∧ t - 2 * r = 2 * p + 1 ∧ 2 * r < t ∧ 0 < r := by
  obtain ⟨a, ha⟩ := hqOdd
  change q = 2 * a + 1 at ha
  have hpa : p ≤ p * a := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left p (show 1 ≤ a by omega)
  have hpTwo : 2 ≤ p := hp.two_le
  have hprod : p * q = 2 * (p * a) + p := calc
    p * q = p * (2 * a + 1) := congrArg (fun z : ℕ => p * z) ha
    _ = 2 * (p * a) + p := by ring
  dsimp only
  rw [hprod]
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem fold_prime_total {t r : ℕ} (ht : t.Prime) (hr : r < t) :
    (List.range r).foldl (fun z i => z + Nat.gcd z (r - i)) (t - r) = t := by
  have hPrefix : ∀ k : ℕ, k ≤ r →
      (List.range k).foldl (fun z i => z + Nat.gcd z (r - i)) (t - r) = t - r + k := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      have hremain : 0 < r - k := by omega
      have hsum : (t - r + k) + (r - k) = t := by omega
      have hdvd : Nat.gcd (t - r + k) (r - k) ∣ t := by
        simpa only [hsum] using Nat.dvd_add
          (Nat.gcd_dvd_left (t - r + k) (r - k)) (Nat.gcd_dvd_right (t - r + k) (r - k))
      have hunit : Nat.gcd (t - r + k) (r - k) = 1 := by
        rcases (Nat.dvd_prime ht).mp hdvd with hu | he
        · exact hu
        · have hle : t ≤ r - k := by
            rw [← he]
            exact Nat.le_of_dvd hremain (Nat.gcd_dvd_right _ _)
          omega
      rw [List.range_succ, List.foldl_append, ih (by omega : k ≤ r)]
      change t - r + k + Nat.gcd (t - r + k) (r - k) = t - r + (k + 1)
      simp only [hunit, Nat.add_assoc]
  exact (hPrefix r le_rfl).trans (Nat.sub_add_cancel hr.le)

/-- When the least prime factor is large, skip the unit increments and the
first jump. The two folds have the same terminal value. -/
def H1 : Prop := ∀ t r : ℕ, Odd t → 1 < t → ¬ t.Prime →
  2 * r < t → t - 2 * r ≤ t.minFac →
  let m := t.minFac
  let s := (t - m) / 2
  (List.range r).foldl (fun z i => z + Nat.gcd z (r - i)) (t - r) =
    (List.range (s - 1)).foldl (fun z i => z + Nat.gcd z (s - 1 - i))
      ((t + m) / 2 + m)

/-- Primality for rows whose post-jump total has a small least prime factor. -/
def H2 : Prop := ∀ p q : ℕ, (p * q).minFac = p → p.Prime → Odd p → 1 < q → Odd q →
  ¬ (p * q + p - 1).Prime → (p * q + p - 1).minFac < 2 * p + 1 →
  let r := (p * q - p) / 2 - 1
  let x := (p * q + p) / 2 + p
  ((List.range r).foldl (fun z i => z + Nat.gcd z (r - i)) x).Prime

theorem main : H1 → H2 → OMA.R_oeis_a375345_R2.H2 := by
  intro jump small
  have aux (r : ℕ) :
      ∀ p q : ℕ, (p * q - p) / 2 - 1 = r →
        (p * q).minFac = p → p.Prime → Odd p → 1 < q → Odd q →
        ¬ (p * q + p - 1).Prime →
        ((List.range r).foldl (fun z i => z + Nat.gcd z (r - i))
          ((p * q + p) / 2 + p)).Prime := by
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro p q hr hpMin hp hpOdd hq hqOdd hComp
      let t := p * q + p - 1
      let m := t.minFac
      by_cases hSmall : m < 2 * p + 1
      · simpa only [hr] using small p q hpMin hp hpOdd hq hqOdd hComp hSmall
      obtain ⟨hsum, hgap, hbound, hrPos⟩ := row_total p q hp hq hqOdd
      rw [hr] at hsum hgap hbound hrPos
      change (p * q + p) / 2 + p + r = t at hsum
      change t - 2 * r = 2 * p + 1 at hgap
      change 2 * r < t at hbound
      have ht : 1 < t := by omega
      have htOdd : Odd t := by
        obtain ⟨a, ha⟩ := (Nat.odd_mul.mpr ⟨hpOdd, hqOdd⟩ : Odd (p * q))
        obtain ⟨b, hb⟩ := hpOdd
        refine ⟨a + b, ?_⟩
        change t = 2 * (a + b) + 1
        dsimp only [t]
        omega
      have hmPrime : m.Prime := Nat.minFac_prime (by omega : t ≠ 1)
      obtain ⟨v, hfactor⟩ := Nat.minFac_dvd t
      change t = m * v at hfactor
      have hOddProd : Odd (m * v) := hfactor ▸ htOdd
      obtain ⟨hmOdd, hvOdd⟩ := Nat.odd_mul.mp hOddProd
      have hv : 1 < v := by
        by_contra hv
        rcases (show v = 0 ∨ v = 1 by omega) with hvZero | hvOne
        · rw [hvZero, Nat.mul_zero] at hfactor
          omega
        · have hEq : t = m := hfactor.trans (by simp only [hvOne, Nat.mul_one])
          have htPrime : t.Prime := by rw [hEq]; exact hmPrime
          exact hComp htPrime
      let s := (t - m) / 2
      have hLarge : t - 2 * r ≤ m := by omega
      have hsLe : s ≤ r := by
        dsimp only [s]
        omega
      have hShorter : s - 1 < r := by omega
      have hJump := jump t r htOdd ht hComp hbound hLarge
      change (List.range r).foldl (fun z i => z + Nat.gcd z (r - i)) (t - r) =
        (List.range (s - 1)).foldl (fun z i => z + Nat.gcd z (s - 1 - i))
          ((t + m) / 2 + m) at hJump
      have hStart : (p * q + p) / 2 + p = t - r := by omega
      rw [hStart, hJump]
      have hNewCount : (m * v - m) / 2 - 1 = s - 1 :=
        congrArg (fun z : ℕ => (z - m) / 2 - 1) hfactor.symm
      have hNewStart : (m * v + m) / 2 + m = (t + m) / 2 + m :=
        congrArg (fun z : ℕ => (z + m) / 2 + m) hfactor.symm
      by_cases hPrime : (t + m - 1).Prime
      · have hNewSum := (row_total m v hmPrime hv hvOdd).1
        rw [hNewCount, hNewStart, ← hfactor] at hNewSum
        have hmTwo : 2 ≤ m := hmPrime.two_le
        have hPrimeBound : s - 1 < t + m - 1 := by omega
        have hPrimeStart : (t + m) / 2 + m = (t + m - 1) - (s - 1) := by omega
        rw [hPrimeStart, fold_prime_total hPrime hPrimeBound]
        exact hPrime
      · have hNewMin : (m * v).minFac = m := congrArg Nat.minFac hfactor.symm
        have hNewComp : ¬ (m * v + m - 1).Prime := by rwa [← hfactor]
        have hRec := ih (s - 1) hShorter m v hNewCount hNewMin hmPrime hmOdd hv hvOdd hNewComp
        simpa only [hNewStart] using hRec
  intro p q hpMin hp hpOdd hq hqOdd hComp
  exact aux ((p * q - p) / 2 - 1) p q rfl hpMin hp hpOdd hq hqOdd hComp

end OMA.R_oeis_a375345_R2_H2_R1
