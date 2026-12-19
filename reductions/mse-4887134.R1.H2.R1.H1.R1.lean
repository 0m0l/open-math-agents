import OMAReductions.R_mse_4887134_R1_H2_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

/-!
A composite survivor must pass the Fermat test at a shorter exponent.
If a prime factor is 1 modulo M and M² divides N-1, its cofactor is also
1 modulo M. Expanding the product proves N ≥ M³+1. Quadratic reciprocity
for 2 then excludes factors of the successive plus terms in the
difference-of-squares factorization, allowing the test exponent to shrink.
-/


namespace OMA.R_mse_4887134_R1_H2_R1_H1_R1

private theorem large_product_of_common_modulus
    {M p q : ℕ} (hM : 0 < M) (hp : 1 < p) (hq : 1 < q)
    (hpM : M ∣ p - 1) (hM2 : M ^ 2 ∣ p * q - 1) :
    M ^ 3 + 1 ≤ p * q := by
  have hprod : 1 ≤ p * q := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hp₁ : 1 ≡ p [MOD M] :=
    (Nat.modEq_iff_dvd' (by omega : 1 ≤ p)).mpr hpM
  have hprod₁ : 1 ≡ p * q [MOD M] := by
    apply (Nat.modEq_iff_dvd' hprod).mpr
    exact (show M ∣ M ^ 2 from by simp [pow_two]).trans hM2
  have hq₁ : 1 ≡ q [MOD M] := by
    simpa using hprod₁.trans ((hp₁.mul (Nat.ModEq.refl q)).symm)
  have hqM := (Nat.modEq_iff_dvd' (by omega : 1 ≤ q)).mp hq₁
  obtain ⟨a, ha⟩ := hpM
  obtain ⟨b, hb⟩ := hqM
  have ha₁ : 0 < a := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at ha
    omega
  have hb₁ : 0 < b := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hb
    omega
  have hpeq : p = M*a+1 := by omega
  have hqeq : q = M*b+1 := by omega
  have hform : p*q = M^2*(a*b) + M*(a+b) + 1 := by rw [hpeq, hqeq]; ring
  have hdiv : M*M ∣ M*(a+b) := by
    apply (Nat.dvd_add_iff_right (show M*M ∣ M^2*(a*b) from ⟨a*b, by rw [pow_two]⟩)).mpr
    have hf : p*q - 1 = M^2*(a*b) + M*(a+b) := by omega
    simpa only [hf, pow_two] using hM2
  have habM : M ∣ a+b := (Nat.mul_dvd_mul_iff_left hM).mp hdiv
  have hab : M ≤ a+b := Nat.le_of_dvd (by omega) habM
  have hpair : a + b ≤ a*b + 1 := by
    have hfact : (a-1+1)*(b-1+1) = (a-1)*(b-1) + (a-1) + (b-1) + 1 := by ring
    rw [Nat.sub_add_cancel (by omega : 1 ≤ a), Nat.sub_add_cancel (by omega : 1 ≤ b)] at hfact
    omega
  calc
    M^3+1 = M^2*M+1 := by ring
    _ ≤ M^2*(a*b+1)+1 := Nat.add_le_add_right (Nat.mul_le_mul_left _ (hab.trans hpair)) _
    _ = M^2*(a*b) + M*M + 1 := by ring
    _ ≤ M^2*(a*b) + M*(a+b) + 1 :=
      Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ hab) _) _
    _ = p*q := hform.symm

private def N (k : ℕ) : ℕ := 3*2^k+1

private theorem no_large_modulus_at_prime_divisor {k j p : ℕ}
    (hp : p.Prime) (hpd : p ∣ N k) (hn : ¬ (N k).Prime)
    (h₂ : 2*j ≤ k) (h₃ : k+2 ≤ 3*j) :
    ¬ (2^j ∣ p-1) := by
  intro hpm
  obtain ⟨q, hq⟩ := hpd
  have hq' : 1 < q := by
    by_contra! h
    rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl
    · simp [N] at hq
    · exact hn (by simpa [hq] using hp)
  have hf : (2^j)^2 ∣ p*q-1 := by
    rw [← hq, N, Nat.add_sub_cancel, ← pow_mul]
    rw [Nat.mul_comm j 2]
    exact (Nat.pow_dvd_pow 2 h₂).trans (dvd_mul_left _ _)
  have hl := large_product_of_common_modulus (by positivity : 0 < 2^j) hp.one_lt hq' hpm hf
  rw [← hq, N, ← pow_mul, Nat.mul_comm j 3] at hl
  have ht : 2^(k+2) ≤ 2^(3*j) := Nat.pow_le_pow_right (by decide) h₃
  rw [pow_add] at ht
  have hpos : 0 < (2:ℕ)^k := by positivity
  omega

private theorem two_pow_dvd_pred_of_neg_one
    {p t : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ht : 2 ≤ t)
    (hneg : (2 : ZMod p) ^ (3*2^t) = -1) :
    2^(t+2) ∣ p-1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have htwo : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    have hv := Nat.dvd_prime (m := p) Nat.prime_two
    exact fun h => (hv.mp h).elim hp.ne_one hp2
  have hne : (1 : ZMod p) ≠ -1 := by
    intro e
    apply htwo
    linear_combination e
  let d := orderOf (2 : ZMod p)
  have hd : d ∣ 3*2^(t+1) := by
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_succ, ← mul_assoc, pow_mul, hneg]
    norm_num
  obtain ⟨u, v, hu, hv, huv⟩ := Nat.dvd_mul.mp hd
  obtain ⟨s, hs, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hv
  have hst : s = t+1 := by
    by_contra h
    have hs' : s ≤ t := by omega
    have hdiv : d ∣ 3*2^t := by
      rw [← huv]
      exact Nat.mul_dvd_mul hu (Nat.pow_dvd_pow 2 hs')
    exact hne ((orderOf_dvd_iff_pow_eq_one.mp hdiv).symm.trans hneg)
  have hpowd : 2^(t+1) ∣ d := by rw [← huv, hst]; exact dvd_mul_left _ _
  have hpowp := hpowd.trans (ZMod.orderOf_dvd_card_sub_one htwo)
  have h8 : 8 ∣ p-1 :=
    (show 2^3 ∣ 2^(t+1) from Nat.pow_dvd_pow 2 (by omega)).trans hpowp
  have hp8 : p % 8 = 1 := by
    have hv := (Nat.modEq_iff_dvd' (show 1 ≤ p from hp.one_lt.le)).mpr h8
    exact hv.symm
  obtain ⟨z, hz⟩ := (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inl hp8)
  have hz0 : z ≠ 0 := by
    intro e
    rw [e, zero_mul] at hz
    exact htwo hz
  have hdiv2 : 2 ∣ p-1 :=
    (show 2 ∣ 8 by decide).trans h8
  have hhalf : 2*((p-1)/2) = p-1 := Nat.mul_div_cancel' hdiv2
  have hdhalf : d ∣ (p-1)/2 := by
    apply orderOf_dvd_of_pow_eq_one
    rw [hz, ← pow_two, ← pow_mul, hhalf]
    exact ZMod.pow_card_sub_one_eq_one hz0
  have hfin := Nat.mul_dvd_mul_left 2 (hpowd.trans hdhalf)
  rwa [← pow_succ', hhalf] at hfin

private theorem step_down {k t j : ℕ} (hk : 1 ≤ k) (ht : 2 ≤ t)
    (hj : j ≤ t+2) (h₂ : 2*j ≤ k) (h₃ : k+2 ≤ 3*j)
    (hn : ¬ (N k).Prime)
    (h : Nat.ModEq (N k) (2^(3*2^(t+1))) 1) :
    Nat.ModEq (N k) (2^(3*2^t)) 1 := by
  let x : ℕ := 2^(3*2^t)
  change x ≡ 1 [MOD N k]
  have hx : 1 ≤ x := by
    have : 0 < x := by dsimp [x]; positivity
    omega
  have hsq : x*x ≡ 1 [MOD N k] := by
    simpa only [x, ← pow_add, ← mul_two, pow_succ, mul_assoc] using h
  have hcop : (N k).Coprime (x+1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hg
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hg
    have hpn := hpd.trans (Nat.gcd_dvd_left (N k) (x+1))
    have hpx := hpd.trans (Nat.gcd_dvd_right (N k) (x+1))
    have hp2 : p ≠ 2 := by
      intro e
      rw [e, N] at hpn
      have hdiv : 2 ∣ 3*2^k :=
        (show 2^1 ∣ 2^k from Nat.pow_dvd_pow 2 hk).trans (dvd_mul_left _ _)
      exact (by decide : ¬ 2 ∣ 1) ((Nat.dvd_add_right hdiv).mp hpn)
    have hz := (ZMod.natCast_eq_zero_iff (x+1) p).mpr hpx
    have hneg : (2 : ZMod p)^(3*2^t) = -1 := by
      simp only [x, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hz
      linear_combination hz
    exact no_large_modulus_at_prime_divisor hp hpn hn h₂ h₃
      ((Nat.pow_dvd_pow 2 hj).trans (two_pow_dvd_pred_of_neg_one hp hp2 ht hneg))
  have hd := (Nat.modEq_iff_dvd' (Nat.mul_le_mul hx hx)).mp hsq.symm
  have hmul : x*x - 1 = (x+1)*(x-1) := by
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hx
    rw [ha, Nat.add_sub_cancel_left]
    have hf : (1+a)*(1+a) = (1+a+1)*a + 1 := by ring
    rw [hf, Nat.add_sub_cancel]
  rw [hmul] at hd
  exact ((Nat.modEq_iff_dvd' hx).mpr (hcop.dvd_of_dvd_mul_left hd)).symm

theorem shortened_of_composite {k : ℕ} (hk : 9 ≤ k)
    (hn : ¬ (N k).Prime) (h : Nat.ModEq (N k) (2^(3*2^k)) 1) :
    Nat.ModEq (N k) (2^(3*2^((k+1)/3-1))) 1 := by
  let j := (k+1)/3+1
  let m := (k+1)/3-1
  have hm : m ≤ k := by dsimp [m]; omega
  have hreduce (d : ℕ) :
      (2^(3*2^(m+d)) ≡ 1 [MOD N k]) → (2^(3*2^m) ≡ 1 [MOD N k]) := by
    induction d with
    | zero => simp
    | succ d ih =>
      intro hd
      apply ih
      exact step_down (by omega) (by dsimp [m]; omega)
        (by dsimp [j, m]; omega : j ≤ m+d+2)
        (by dsimp [j]; omega) (by dsimp [j]; omega) hn hd
  apply hreduce (k-m)
  rwa [Nat.add_sub_of_le hm]

private def residue (n : ℕ) : ℕ → ℕ
  | 0 => 8 % n
  | t+1 => let r := residue n t; (r*r) % n

private theorem residue_spec (n : ℕ) (t : ℕ) :
    residue n t = (2^(3*2^t)) % n := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [residue, ih, ← Nat.mul_mod, ← pow_add, ← mul_two, pow_succ, mul_assoc]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem finite_short (k : Fin 257) :
    9 ≤ k.val → k.val % 2 = 1 → residue (N k.val) ((k.val+1)/3-1) ≠ 1 := by
  revert k
  decide +kernel

private theorem below_nine (k : ℕ) (hk : 1 ≤ k) (hk' : k < 9)
    (hodd : k % 2 = 1) (h7 : k % 10 ≠ 7)
    (h : Nat.ModEq (N k) (2^(3*2^k)) 1) : (N k).Prime := by
  have hc : k = 1 ∨ k = 3 ∨ k = 5 := by omega
  rcases hc with rfl | rfl | rfl
  · decide
  · exact False.elim ((by decide : residue (N 3) 3 ≠ 1)
      ((residue_spec (N 3) 3).trans h))
  · decide


/-- A surviving exponent whose shortened power already equals one before cubing. -/
def H1 : Prop :=
  ∀ k : ℕ, 257 ≤ k → k%2 = 1 → k%10 ≠ 7 → k%28 ≠ 9 → k%52 ≠ 9 → k%58 ≠ 37 →
    Nat.ModEq (N k) (2^(2^((k+1)/3-1))) 1 → (N k).Prime

/-- A surviving exponent whose shortened power is a nontrivial cube root of one. -/
def H2 : Prop :=
  ∀ k : ℕ, 257 ≤ k → k%2 = 1 → k%10 ≠ 7 → k%28 ≠ 9 → k%52 ≠ 9 → k%58 ≠ 37 →
    ¬ Nat.ModEq (N k) (2^(2^((k+1)/3-1))) 1 →
    Nat.ModEq (N k) (2^(3*2^((k+1)/3-1))) 1 → (N k).Prime

theorem main : H1 → H2 → OMA.R_mse_4887134_R1_H2_R1.H1 := by
  intro h₁ h₂ k hk hodd h7 h28 h52 h58 h
  change (N k).Prime
  change Nat.ModEq (N k) (2^(3*2^k)) 1 at h
  by_cases hk9 : 9 ≤ k
  · by_contra hn
    have hs := shortened_of_composite hk9 hn h
    by_cases hk257 : 257 ≤ k
    · by_cases hy : Nat.ModEq (N k) (2^(2^((k+1)/3-1))) 1
      · exact hn (h₁ k hk257 hodd h7 h28 h52 h58 hy)
      · exact hn (h₂ k hk257 hodd h7 h28 h52 h58 hy hs)
    · have heq : residue (N k) ((k+1)/3-1) = 1 :=
        (residue_spec (N k) ((k+1)/3-1)).trans
          (show (2^(3*2^((k+1)/3-1))) % N k = 1 from
            (show (2^(3*2^((k+1)/3-1))) % N k = 1 % N k from hs).trans
              (Nat.mod_eq_of_lt (by
                have hpos : 0 < (2 : ℕ)^k := by positivity
                unfold N
                omega)))
      exact finite_short ⟨k, Nat.lt_of_not_ge hk257⟩ hk9 hodd heq
  · exact below_nine k hk (Nat.lt_of_not_ge hk9) hodd h7 h

end OMA.R_mse_4887134_R1_H2_R1_H1_R1

