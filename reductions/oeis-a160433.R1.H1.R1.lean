import OMAReductions.R_oeis_a160433_R1
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
For the first prime after n!+1, a composite offset has no prime factor at most n.
Separate a product of two primes from an offset with at least three factors.
Bertrand bounds either search by n!+2. Dirichlet also ensures the defining
infimum of A160433 has a witness, independently of any conjectural gap bound.
-/
namespace OMA.R_oeis_a160433_R1_H1_R1
open OMA.S_oeis_a160433

/-- A prime at a semiprime offset in the admissible window has an earlier prime. -/
def H1 : Prop := ∀ n q r : ℕ, q.Prime → r.Prime → n < q → q ≤ r →
    q*r ≤ n.factorial + 2 → (n.factorial + q*r).Prime →
    ∃ p : ℕ, n.factorial + 1 < p ∧ p < n.factorial + q*r ∧ p.Prime

/-- The remaining offsets have at least three factors, all larger than n. -/
def H2 : Prop := ∀ n q u v : ℕ, q.Prime → u.Prime → n < q → q ≤ u → u ≤ v →
    q*(u*v) ≤ n.factorial + 2 → (n.factorial + q*(u*v)).Prime →
    ∃ p : ℕ, n.factorial + 1 < p ∧ p < n.factorial + q*(u*v) ∧ p.Prime

/-- For every n there are arbitrarily large primes above n! with a composite offset. -/
theorem arbitrarilyLargeCompositeOffsets (n B : ℕ) :
    ∃ p, B < p ∧ n.factorial + 1 < p ∧ p.Prime ∧ ¬ (p - n.factorial).Prime := by
  let f := n.factorial
  obtain ⟨q, hq, hprime⟩ := Nat.exists_infinite_primes (f + 1)
  have hcop : f.Coprime q := by
    apply Nat.Coprime.symm
    apply hprime.coprime_iff_not_dvd.mpr
    intro hd
    have := Nat.le_of_dvd (Nat.factorial_pos n) hd
    omega
  obtain ⟨p, hp, hppr, heq⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max B (f+q)) hprime.ne_zero hcop
  have hq2 := hprime.two_le
  have hpf : f+q < p := lt_of_le_of_lt (le_max_right _ _) hp
  refine ⟨p, lt_of_le_of_lt (le_max_left _ _) hp, ?_, hppr, ?_⟩
  · change f + 1 < p
    omega
  · intro h
    have hd := (Nat.modEq_iff_dvd' (by omega : f ≤ p)).mp heq.symm
    have he := (Nat.dvd_prime_two_le h hq2).mp hd
    change q = p - f at he
    omega

private theorem badIndexExists (n : ℕ) :
    ∃ k, 1 ≤ k ∧ ¬ (primeAfter n k - n.factorial).Prime := by
  obtain ⟨p, _, hgt, hp, hbad⟩ := arbitrarilyLargeCompositeOffsets n 0
  let pred := fun x : ℕ => x.Prime ∧ n.factorial + 1 < x
  have hpp : pred p := ⟨hp, hgt⟩
  refine ⟨Nat.count pred p + 1, by omega, ?_⟩
  have he : primeAfter n (Nat.count pred p + 1) = p := by
    simpa [primeAfter, pred] using Nat.nth_count hpp
  simpa only [he] using hbad

private theorem firstOffsetPrime (h₂ : H1) (h₃ : H2) (n : ℕ) :
    (primeAfter n 1 - n.factorial).Prime := by
  let f := n.factorial
  let S : Set ℕ := {p | p.Prime ∧ f+1 < p}
  obtain ⟨b, hbp, hb, hb'⟩ := Nat.exists_prime_lt_and_le_two_mul (f+1) (by omega)
  have hbS : b ∈ S := ⟨hbp,hb⟩
  have hmin : IsLeast S (primeAfter n 1) := by
    simpa [primeAfter, Nat.nth_zero, S, f] using (isLeast_csInf ⟨b,hbS⟩)
  let p := primeAfter n 1
  let d := p - f
  have hmem : p.Prime ∧ f+1 < p := hmin.1
  have hpb : p ≤ b := hmin.2 hbS
  have he : f+d=p := by dsimp [d]; omega
  have hdl : 2 ≤ d := by dsimp [d]; omega
  have hdu : d ≤ f+2 := by omega
  change d.Prime
  by_contra hc
  let q := d.minFac
  let r := d/q
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqd : q ∣ d := Nat.minFac_dvd _
  have hqr : q ≤ r := Nat.minFac_le_div (by omega) hc
  have hdqr : q*r = d := Nat.mul_div_cancel' hqd
  have hnq : n < q := by
    by_contra! hsmall
    have hqf : q ∣ f := hq.dvd_factorial.mpr hsmall
    have hqp : q ∣ p := by simpa only [← he] using dvd_add hqf hqd
    have heq := (Nat.prime_dvd_prime_iff_eq hq hmem.1).mp hqp
    have hfpos : 0 < f := Nat.factorial_pos n
    have hqle := Nat.le_of_dvd hfpos hqf
    omega
  have hpr : (f + q*r).Prime := by simpa only [hdqr, he] using hmem.1
  have found : ∃ t : ℕ, f+1<t ∧ t<f+q*r ∧ t.Prime := by
    by_cases hr : r.Prime
    · exact h₂ n q r hq hr hnq hqr (by simpa only [hdqr] using hdu) hpr
    · let u := r.minFac
      let v := r/u
      have hq2 := hq.two_le
      have hu : u.Prime := Nat.minFac_prime (by omega)
      have hur : u ∣ r := Nat.minFac_dvd _
      have huv : u ≤ v := Nat.minFac_le_div (by omega) hr
      have huvEq : u*v = r := Nat.mul_div_cancel' hur
      have hud : u ∣ d := by simpa only [← hdqr] using dvd_mul_of_dvd_right hur q
      have hqu : q ≤ u := Nat.minFac_le_of_dvd hu.two_le hud
      simpa only [huvEq] using h₃ n q u v hq hu hnq hqu huv
        (by simpa only [huvEq,hdqr] using hdu)
        (by simpa only [huvEq] using hpr)
  obtain ⟨t, ht, htlt, htp⟩ := found
  rw [hdqr,he] at htlt
  exact (not_lt_of_ge (hmin.2 (show t ∈ S from ⟨htp, ht⟩))) htlt

theorem main : H1 → H2 → OMA.R_oeis_a160433_R1.H1 := by
  intro h₂ h₃ n
  apply le_csInf (badIndexExists n)
  intro k hk
  change 1 ≤ k ∧ ¬ (primeAfter n k - n.factorial).Prime at hk
  have hne : k ≠ 1 := by rintro rfl; exact hk.2 (firstOffsetPrime h₂ h₃ n)
  omega

end OMA.R_oeis_a160433_R1_H1_R1
