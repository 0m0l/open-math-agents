import OMAReductions.R_OeisA245211_conjecture_R2_H4_R2

/-
# A finite test for fixed points with three distinct prime factors

Credit to @thehalvo. The moment identities and the sharp local tail estimate
come from the same author's proof of the two prime case of A245211.

Write P for p^a, W for the full local moment and F for τ(n)+1.
The fixed point equation says that the product of the three ratios W/P is F.
First exclude two linear factors by allocating their forced prime divisors.
Then bound n by (3F)^215 using successive lower approximations to W/P.
This bounds the sum of the exponents by 286 and the smallest prime by 3F.
Remainder estimates and congruences exclude every exponent below four
at the smallest prime.

Each finite test takes just a, b and p as inputs. The two larger primes
exceed F, so the largest prime factor of the first moment occurs in n.
Call it q. The product of the first two moments determines r by removing
q from its prime factors and taking the largest one left. The valuation
there is exactly the last exponent. The tests separate the cases where
the first moment contains one or both larger primes.
-/

namespace OMA.R_OeisA245211_conjecture_R2_H4_R2_H2_R1

open Finset

/-- For the smallest prime p and exponent a, write M for its full divisor
moment. The largest prime factor q of M is forced to occur in n. Once its
exponent b is given, its moment N determines the last prime r and its
exponent c. Here r occurs only in N. -/
def H1 : Prop :=
  ∀ a b p : ℕ, 4 ≤ a → 1 ≤ b → a+b ≤ 285 →
    p.Prime → p ≤ 3*((a+1)*(b+1)*(287-(a+b))+1) →
    let M := ∑ j ∈ range (a+1), p^j*(j+1)
    let q := M.primeFactors.sup id
    let N := ∑ j ∈ range (b+1), q^j*(j+1)
    let r := ((M*N).primeFactors.erase q).sup id
    let c := (M*N).factorization r
    let F := (a+1)*(b+1)*(c+1)+1
    q.Prime → r.Prime → p < q → p < r → q ≠ r →
    1 ≤ c → 2 ≤ b*c → a+b+c ≤ 286 →
    (b+1)*(c+1)*a < p → p ≤ 3*F → F < q → F < r →
    q ∣ M → ¬ r ∣ M →
    M*N*(∑ j ∈ range (c+1), r^j*(j+1)) ≠ F*(p^a*q^b*r^c)

/-- In this second finite test, both larger primes divide M. -/
def H2 : Prop :=
  ∀ a b p : ℕ, 4 ≤ a → 1 ≤ b → a+b ≤ 285 →
    p.Prime → p ≤ 3*((a+1)*(b+1)*(287-(a+b))+1) →
    let M := ∑ j ∈ range (a+1), p^j*(j+1)
    let q := M.primeFactors.sup id
    let N := ∑ j ∈ range (b+1), q^j*(j+1)
    let r := ((M*N).primeFactors.erase q).sup id
    let c := (M*N).factorization r
    let F := (a+1)*(b+1)*(c+1)+1
    q.Prime → r.Prime → p < r → r < q →
    1 ≤ c → 2 ≤ b*c → a+b+c ≤ 286 →
    (b+1)*(c+1)*a < p → p ≤ 3*F → F < q → F < r →
    q ∣ M → r ∣ M →
    M*N*(∑ j ∈ range (c+1), r^j*(j+1)) ≠ F*(p^a*q^b*r^c)

variable {p q r a b c : ℕ}

lemma decomp (p a : ℕ) : (∑ j ∈ range (a+1), p^j*(j+1)) = (a+1)*p^a + (∑ j ∈ range a, p^j*(j+1)) := by
  rw [sum_range_succ]
  ring

lemma tail_pos (p : ℕ) (ha : 1 ≤ a) : 0 < (∑ j ∈ range a, p^j*(j+1)) := by
  have h := single_le_sum (f := fun j => p^j*(j+1)) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr ha : 0 ∈ range a)
  change 1 ≤ (∑ j ∈ range a, p^j*(j+1))
  simpa using h

lemma moment_pos (p a : ℕ) : 0 < (∑ j ∈ range (a+1), p^j*(j+1)) := tail_pos p (Nat.succ_pos a)

lemma coprime (p a : ℕ) : (p^a).Coprime ((∑ j ∈ range (a+1), p^j*(j+1))) := by
  apply Nat.Coprime.pow_left
  rw [sum_range_succ']
  simp only [pow_zero, zero_add, one_mul, pow_succ', mul_assoc, ← mul_sum]
  rw [add_comm, Nat.coprime_add_mul_left_right]
  exact Nat.coprime_one_right _

lemma scaled {c : ℕ} (h : c*a < p) : c*(∑ j ∈ range a, p^j*(j+1)) + 1 ≤ p^a := by
  induction a with
  | zero => simp
  | succ k ih =>
    have hk := ih (by nlinarith)
    rw [decomp]
    calc
      c*((k+1)*p^k+(∑ j ∈ range k, p^j*(j+1)))+1 = c*(k+1)*p^k+(c*(∑ j ∈ range k, p^j*(j+1))+1) := by ring
      _ ≤ c*(k+1)*p^k+p^k := Nat.add_le_add_left hk _
      _ = (c*(k+1)+1)*p^k := by ring
      _ ≤ p*p^k := Nat.mul_le_mul_right _ h
      _ = p^(k+1) := (pow_succ' _ _).symm

lemma sharp {c : ℕ} (ha : 2 ≤ a) (h : c*a < p) :
    c*(∑ j ∈ range a, p^j*(j+1)) + c*p^(a-2) < p^a := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' ha
  have h1 := scaled (p := p) (c := c) (a := k) (by nlinarith)
  have h2 := Nat.mul_le_mul_right (p^k) (show c*(k+2)+1 ≤ p from h)
  have h3 := Nat.mul_le_mul_right (p^(k+1)) (show c*(k+2)+1 ≤ p from h)
  rw [decomp, decomp, Nat.add_sub_cancel]
  simp only [pow_succ] at h2 h3 ⊢
  nlinarith only [h1,h2,h3]

lemma twice_moment (hp : Odd p) (a : ℕ) :
    ∃ r : ℕ, 2*(∑ j ∈ range (a+1), p^j*(j+1)) = 4*r+(a+1)*(a+2) := by
  induction a with
  | zero => exact ⟨0, by simp⟩
  | succ a ih =>
    obtain ⟨r,hr⟩ := ih
    obtain ⟨z,hz⟩ := hp.pow (n := a+1)
    refine ⟨r+(a+2)*z, ?_⟩
    rw [show (∑ j ∈ range ((a+1)+1), p^j*(j+1)) = (a+2)*p^(a+1)+(∑ j ∈ range (a+1), p^j*(j+1)) from decomp _ _, hz]
    nlinarith only [hr]

/- The two linear factors -/

lemma mod_W (p a : ℕ) : (∑ j ∈ range (a+1), p^j*(j+1)) ≡ 1 [MOD p] := by
  rw [sum_range_succ']
  simp only [pow_zero, zero_add, one_mul, pow_succ', mul_assoc, ← mul_sum]
  simp [Nat.ModEq]

lemma power_residue (p k : ℕ) (hp : Odd p) :
    p ^ k % 8 = if k % 2 = 0 then 1 else p % 8 := by
  have hp8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
    obtain ⟨u, hu⟩ := hp
    omega
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    rcases hp8 with h | h | h | h <;> rw [h] <;> split_ifs <;> omega

lemma linear_residue (hp : p.Prime) (hop : Odd p) (hoq : Odd q)
    (h : 2*q+1 ∣ p^a) : (2*q+1) % 8 = p % 8 := by
  obtain ⟨k, _, he⟩ := (Nat.dvd_prime_pow hp).mp h
  obtain ⟨u, hu⟩ := hoq
  have := power_residue p k hop
  split at this <;> omega

lemma producer {x y : ℕ} (hxy : x < y) (hx : 3 < x) :
    ¬ y ∣ 2*x+1 ∨ ¬ x ∣ 2*y+1 := by
  by_cases h : y ∣ 2*x+1
  · right
    have he : 2*x+1 = y := by
      obtain ⟨k,hk⟩ := h
      obtain rfl | rfl | hk2 : k=0 ∨ k=1 ∨ 2≤k := by omega
      · simp at hk
      · simpa using hk
      · have h2 := Nat.mul_le_mul_left y hk2
        omega
    intro hd
    rw [show 2*y+1 = 4*x + 3 by omega] at hd
    have h3 := (Nat.dvd_add_right (dvd_mul_left x 4)).mp hd
    have := Nat.le_of_dvd (by decide : 0 < 3) h3
    omega
  · exact Or.inl h

lemma force_full {w : ℕ} (ha : 4 ≤ a) (hpa : 4*a < p)
    (hw : w ∣ 4*a+5) (hb : p ≤ w+2) : w = 4*a+5 := by
  obtain ⟨k,hk⟩ := hw
  obtain rfl | rfl | hk2 : k=0 ∨ k=1 ∨ 2≤k := by omega
  · simp at hk
  · simpa using hk.symm
  · have := Nat.mul_le_mul_left w hk2
    omega

lemma not_self (hq : q.Prime) : ¬ q ∣ 2*q+1 := by
  intro h
  exact hq.not_dvd_one ((Nat.dvd_add_right (dvd_mul_left q 2)).mp h)

lemma fork {w t : ℕ} (ha : 4 ≤ a) (hp : p.Prime)
    (hop : Odd p) (hoq : Odd q) (hor : Odd r)
    (hpa : 4*a < p) (hqa : 2*(a+1) < q)
    (hwr : w ∣ (∑ j ∈ range (a+1), p^j*(j+1)))
    (he : w*(2*q+1)*t = (4*a+5)*p^a)
    (hc : ((∑ j ∈ range (a+1), p^j*(j+1)) = w*(q*r) ∧ t = 2*r+1 ∧ 2*(a+1) < r) ∨
      ((∑ j ∈ range (a+1), p^j*(j+1)) = w*r ∧ t*q = 2*r+1)) : False := by
  have ha0 : 0 < p^a := pow_pos hp.pos _
  have hwF : w ∣ 4*a+5 := by
    have cop := (coprime p a).symm.of_dvd_left hwr
    apply cop.dvd_of_dvd_mul_right
    rw [← he]
    exact dvd_mul_of_dvd_left (dvd_mul_right w _) _
  have hwpos : 0 < w := Nat.pos_of_dvd_of_pos hwF (by omega)
  have forced (z : ℕ) (hz : z ∣ (4*a+5)*p^a) (hz' : 4*a+5 < z) : p ∣ z := by
    by_contra no
    have hh := ((hp.coprime_iff_not_dvd.mpr no).symm.pow_right a).dvd_of_dvd_mul_right hz
    exact (Nat.le_of_dvd (by omega) hh).not_gt hz'
  have ps := forced (2*q+1) (by rw [← he]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (by omega)
  have full (hf : w = 4*a+5) : (2*q+1)*t = p^a := by
    apply Nat.eq_of_mul_eq_mul_left hwpos
    exact (mul_assoc _ _ _).symm.trans (he.trans (by rw [hf]))
  rcases hc with ⟨hw, ht, hrt⟩ | ⟨hw, ht⟩
  · subst t
    have pt := forced (2*r+1) (by rw [← he]; exact dvd_mul_left _ _) (by omega)
    have congr : w ≡ 4 [MOD p] := calc
      w ≡ w*((2*q+1)*(2*r+1)) + w [MOD p] := by
        simpa using (((ps.modEq_zero_nat.mul_right (2*r+1)).mul_left w).add_right w).symm
      _ = 4*(∑ j ∈ range (a+1), p^j*(j+1)) + w*(2*q+1) + w*(2*r+1) := by rw [hw]; ring
      _ ≡ 4 [MOD p] := by
        simpa using (((mod_W p a).mul_left 4).add (ps.modEq_zero_nat.mul_left w)).add
          (pt.modEq_zero_nat.mul_left w)
    have pw : p ≤ w := by
      by_contra! h
      change w % p = 4 % p at congr
      rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)] at congr
      subst w
      omega
    have hf := force_full ha hpa hwF (by omega)
    have hpv := Nat.le_of_dvd (show 0 < w-4 by omega) congr.symm.dvd'
    have hh := linear_residue hp hop hoq (show 2*q+1 ∣ p^a by
      rw [← full hf]; exact dvd_mul_right _ _)
    obtain ⟨u, hu⟩ := hoq
    omega
  · by_cases pt : p ∣ t
    · have pw : p ∣ w + 2 := by
        apply Nat.modEq_zero_iff_dvd.mp
        calc
          w + 2 ≡ w + 2*(∑ j ∈ range (a+1), p^j*(j+1)) [MOD p] := by simpa using ((mod_W p a).mul_left 2).symm.add_left w
          _ = w*(t*q) := by rw [ht,hw]; ring
          _ ≡ 0 [MOD p] := (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left pt q) w).modEq_zero_nat
      have hf := force_full ha hpa hwF (Nat.le_of_dvd (by omega) pw)
      have hp7 : p = 4*a+7 := by
        obtain ⟨k,hk⟩ := pw
        obtain rfl | rfl | hk2 : k=0 ∨ k=1 ∨ 2≤k := by omega
        · simp at hk
        · simp at hk; omega
        · have := Nat.mul_le_mul_left p hk2
          omega
      have hh := linear_residue hp hop hoq (show 2*q+1 ∣ p^a by
        rw [← full hf]; exact dvd_mul_right _ _)
      have qr : (2*q+1)*(2*r+1) = p^a*q := by rw [← ht, ← full hf, mul_assoc]
      have hmod : (2*q+1)%4 * ((2*r+1)%4) % 4 = (p^a%4 * (q%4))%4 := by
        rw [← Nat.mul_mod, ← Nat.mul_mod, qr]
      obtain ⟨u, hu⟩ := hoq
      obtain ⟨v, hv⟩ := hor
      rw [show (2*q+1)%4 = 3 by omega, show (2*r+1)%4 = 3 by omega] at hmod
      have hr := power_residue p a hop
      by_cases ha2 : a % 2 = 0
      · rw [if_pos ha2] at hr
        rw [show p^a%4=1 by omega, show q%4=3 by omega] at hmod
        contradiction
      · rw [if_neg ha2] at hr
        rw [show p^a%4=3 by omega, show q%4=1 by omega] at hmod
        contradiction
    · have hdiv : w*t ∣ 4*a+5 := by
        have hcop := ((hp.coprime_iff_not_dvd.mpr pt).symm.pow_right a).mul_left
          ((coprime p a).symm.of_dvd_left hwr)
        rw [mul_comm]
        apply hcop.dvd_of_dvd_mul_right
        rw [mul_comm t w, ← he, mul_right_comm]
        exact dvd_mul_right _ _
      have hwt := Nat.le_of_dvd (by omega : 0 < 4*a+5) hdiv
      have hwf := Nat.le_of_dvd (by omega : 0 < 4*a+5) hwF
      have hz : 4*(∑ j ∈ range (a+1), p^j*(j+1)) + w*t + 2*w = (4*a+5)*p^a := by
        rw [hw, ← he]
        nlinarith only [congrArg (fun z => 2*w*z) ht]
      have hgap := sharp (by omega : 2 ≤ a) hpa
      have hpow : p^2 ≤ p^(a-2) := Nat.pow_le_pow_right hp.pos (by omega)
      rw [decomp] at hz
      have hpp := Nat.mul_le_mul_right p (show 2 ≤ p by omega)
      nlinarith only [hgap, hpow, hz, hwt, hwf, hpa, ha, hpp]

lemma oriented (ha : 4 ≤ a) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpa : 4*a < p) (hqa : 2*(a+1) < q) (hra : 2*(a+1) < r)
    (hs : ¬ r ∣ 2*q+1) (he : (∑ j ∈ range (a+1), p^j*(j+1))*(2*q+1)*(2*r+1) = (4*a+5)*p^a*q*r) : False := by
  have hop := hp.odd_of_ne_two (by omega)
  have hoq := hq.odd_of_ne_two (by omega)
  have hor := hr.odd_of_ne_two (by omega)
  have hdiv : r ∣ (∑ j ∈ range (a+1), p^j*(j+1)) := by
    have hh : r ∣ (∑ j ∈ range (a+1), p^j*(j+1))*(2*q+1)*(2*r+1) := by rw [he]; exact dvd_mul_left _ _
    exact (hr.dvd_mul.mp ((hr.dvd_mul.mp hh).resolve_right (not_self hr))).resolve_right hs
  obtain ⟨v,hv⟩ := hdiv
  have h' : v*(2*q+1)*(2*r+1) = (4*a+5)*p^a*q := by
    apply Nat.eq_of_mul_eq_mul_right hr.pos
    rw [← he, hv]
    ring
  by_cases hqt : q ∣ 2*r+1
  · obtain ⟨t,ht⟩ := hqt
    refine fork (w := v) (t := t) ha hp hop hoq hor hpa hqa
      (by rw [hv]; exact dvd_mul_left _ _) ?_ (Or.inr ⟨hv.trans (mul_comm _ _), ?_⟩)
    · apply Nat.eq_of_mul_eq_mul_right hq.pos
      rw [← h', ht]
      ring
    · rw [ht, mul_comm]
  · have hd : q ∣ v := by
      have hh : q ∣ v*(2*q+1)*(2*r+1) := by rw [h']; exact dvd_mul_left _ _
      exact (hq.dvd_mul.mp ((hq.dvd_mul.mp hh).resolve_right hqt)).resolve_right (not_self hq)
    obtain ⟨w,hw⟩ := hd
    have hwr : (∑ j ∈ range (a+1), p^j*(j+1)) = w*(q*r) := by rw [hv, hw]; ring
    refine fork (w := w) (t := 2*r+1) ha hp hop hoq hor hpa hqa
      (by rw [hwr]; exact dvd_mul_right _ _) ?_ (Or.inl ⟨hwr,rfl,hra⟩)
    apply Nat.eq_of_mul_eq_mul_right hq.pos
    rw [← h',hw]
    ring

lemma swap (h :
    (∑ j ∈ range (a+1), p^j*(j+1))*(∑ j ∈ range (b+1), q^j*(j+1))*(∑ j ∈ range (c+1), r^j*(j+1)) =
    ((a+1)*(b+1)*(c+1)+1)*(p^a*q^b*r^c)) :
    (∑ j ∈ range (b+1), q^j*(j+1))*(∑ j ∈ range (a+1), p^j*(j+1))*(∑ j ∈ range (c+1), r^j*(j+1)) =
    ((b+1)*(a+1)*(c+1)+1)*(q^b*p^a*r^c) := by
  rw [mul_comm ((∑ j ∈ range (b+1), q^j*(j+1))), h, mul_comm (a+1), mul_comm (p^a)]

lemma turn (h :
    (∑ j ∈ range (a+1), p^j*(j+1))*(∑ j ∈ range (b+1), q^j*(j+1))*(∑ j ∈ range (c+1), r^j*(j+1)) =
    ((a+1)*(b+1)*(c+1)+1)*(p^a*q^b*r^c)) :
    (∑ j ∈ range (c+1), r^j*(j+1))*(∑ j ∈ range (a+1), p^j*(j+1))*(∑ j ∈ range (b+1), q^j*(j+1)) =
    ((c+1)*(a+1)*(b+1)+1)*(r^c*p^a*q^b) := by
  rw [mul_assoc, mul_comm ((∑ j ∈ range (c+1), r^j*(j+1))), h]
  ring

lemma tail (h :
    (∑ j ∈ range (a+1), p^j*(j+1))*(∑ j ∈ range (b+1), q^j*(j+1))*(∑ j ∈ range (c+1), r^j*(j+1)) =
    ((a+1)*(b+1)*(c+1)+1)*(p^a*q^b*r^c)) (hb : 1 ≤ b) :
    (b+1)*(c+1)*(∑ j ∈ range a, p^j*(j+1)) < p^a := by
  suffices hh : (b+1)*(c+1)*(∑ j ∈ range a, p^j*(j+1))*(q^b*r^c) < p^a*(q^b*r^c) from
    Nat.lt_of_mul_lt_mul_right hh
  have big : (∑ j ∈ range (b+1), q^j*(j+1)) * (∑ j ∈ range (c+1), r^j*(j+1)) > (b+1)*(c+1)*(q^b*r^c) := by
    rw [mul_mul_mul_comm (b+1), decomp]
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (show (c+1)*r^c ≤ (∑ j ∈ range (c+1), r^j*(j+1)) by
      rw [decomp]; exact Nat.le_add_right _ _))
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_add_of_pos_right (tail_pos _ hb)) (moment_pos _ _)
  have ht := Nat.mul_lt_mul_of_pos_left big (moment_pos p a)
  rw [← mul_assoc ((∑ j ∈ range (a+1), p^j*(j+1))) ((∑ j ∈ range (b+1), q^j*(j+1))), h, decomp] at ht
  nlinarith only [ht]

lemma large (h :
    (∑ j ∈ range (a+1), p^j*(j+1))*(∑ j ∈ range (b+1), q^j*(j+1))*(∑ j ∈ range (c+1), r^j*(j+1)) =
    ((a+1)*(b+1)*(c+1)+1)*(p^a*q^b*r^c)) (hp : 0 < p) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (b+1)*(c+1)*a < p := by
  have hh : a*p^a ≤ (∑ j ∈ range a, p^j*(j+1)) * p := by
    cases a with
    | zero => omega
    | succ k =>
      rw [decomp, pow_succ, add_mul _ ((∑ j ∈ range k, p^j*(j+1))), mul_assoc]
      exact Nat.le_add_right _ _
  apply Nat.lt_of_mul_lt_mul_right (a := p^a)
  calc
    (b+1)*(c+1)*a*p^a = (b+1)*(c+1)*(a*p^a) := mul_assoc _ _ _
    _ ≤ (b+1)*(c+1)*((∑ j ∈ range a, p^j*(j+1))*p) := Nat.mul_le_mul_left _ hh
    _ = (b+1)*(c+1)*(∑ j ∈ range a, p^j*(j+1))*p := (mul_assoc _ _ _).symm
    _ < p^a*p := Nat.mul_lt_mul_of_pos_right ((tail h) hb) hp
    _ = p*p^a := mul_comm _ _

lemma linear (h :
    (∑ j ∈ range (a+1), p^j*(j+1))*(∑ j ∈ range (1+1), q^j*(j+1))*(∑ j ∈ range (1+1), r^j*(j+1)) =
    ((a+1)*(1+1)*(1+1)+1)*(p^a*q^1*r^1)) (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hqr : q ≠ r) (ha : 2 ≤ a) : False := by
  have hpa : 4*a < p := (large h) hp.pos (by omega) (by decide)
  have hqa : 2*(a+1) < q := by
    have := (large (swap h)) hq.pos (by decide) (by omega)
    omega
  have hra : 2*(a+1) < r := by
    have := (large (turn h)) hr.pos (by decide) (by omega)
    omega
  have he : (∑ j ∈ range (a+1), p^j*(j+1))*(2*q+1)*(2*r+1) = (4*a+5)*p^a*q*r := by
    have hl (x : ℕ) : (∑ j ∈ range (1+1), x^j*(j+1)) = 2*x+1 := by simp [sum_range_succ]; ring
    rw [hl, hl] at h
    rw [h]
    ring
  have ha4 : 4 ≤ a := by
    by_contra! hh
    have ho := (hp.odd_of_ne_two (by omega))
    obtain ⟨u,hu⟩ := twice_moment ho a
    have hw : Even ((∑ j ∈ range (a+1), p^j*(j+1))) := by
      rw [Nat.even_iff]
      rcases (show a = 2 ∨ a = 3 by omega) with rfl|rfl <;> omega
    have hf : Odd (4*a+5) := ⟨2*a+2, by ring⟩
    have hodd := ((hf.mul (ho.pow (n := a))).mul (hq.odd_of_ne_two (by omega))).mul
      (hr.odd_of_ne_two (by omega))
    apply Nat.not_even_iff_odd.mpr hodd
    rw [← he]
    exact (hw.mul_right _).mul_right _
  have hc : ¬ r ∣ 2*q+1 ∨ ¬ q ∣ 2*r+1 := by
    rcases lt_or_gt_of_ne hqr with hl|hl
    · exact producer hl (by omega)
    · exact (producer hl (by omega)).symm
  rcases hc with hs|hs
  · exact oriented ha4 hp hq hr hpa hqa hra hs he
  · rw [mul_right_comm, mul_right_comm ((4*a+5)*p^a)] at he
    exact oriented ha4 hp hr hq hpa hra hqa hs he

/- The finite size bound -/

lemma shift (p a : ℕ) : p*(∑ j ∈ range a, p^j*(j+1)) ≤ (∑ j ∈ range (a+1), p^j*(j+1)) := by
  rw [sum_range_succ', mul_sum]
  apply le_trans _ (Nat.le_add_right _ _)
  apply sum_le_sum
  intro j hj
  rw [pow_succ', mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
lemma closed (p a : ℕ) (hp : 0 < p) :
    (p-1)^2 * (∑ j ∈ range (a+1), p^j*(j+1)) + p^(a+1)*(a+2) = p^(a+2)*(a+1)+1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [Nat.succ_sub_one]
  induction a with
  | zero => simp; ring
  | succ a ih =>
    rw [show (∑ j ∈ range ((a+1)+1), (k+1)^j*(j+1)) = (a+2)*(k+1)^(a+1) + (∑ j ∈ range (a+1), (k+1)^j*(j+1)) from decomp _ _]
    simp only [pow_succ] at ih ⊢
    nlinarith only [ih]

lemma closed' (p a : ℕ) (hp : 2 ≤ p) :
    (p-1)^2 * (∑ j ∈ range (a+1), p^j*(j+1)) = ((a+1)*p^2 - (a+2)*p) * p^a + 1 := by
  have h := closed p a (by omega)
  have h1 : a+2 ≤ (a+1)*p := by nlinarith
  have h2 : ((a+1)*p^2 - (a+2)*p) + (a+2)*p = (a+1)*p^2 :=
    Nat.sub_add_cancel (by rw [pow_two, ← mul_assoc]; exact Nat.mul_le_mul_right _ h1)
  simp only [pow_succ] at h
  nlinarith only [h, congrArg (fun z => z * p^a) h2]

lemma telescope {k x y z u v w : ℕ}
    (hu : u ≤ x) (hv : v ≤ y) (_hw : w ≤ z)
    (hx : k*x < k*u + x) (hy : k*y < k*v + y) (hz : k*z < k*w + z) :
    k*(x*y*z) < k*(u*v*w) + 3*(x*y*z) := by
  have hy0 : 0 < y := Nat.lt_of_le_of_ne (Nat.zero_le _) (by
    intro h
    have hv0 : v = 0 := by omega
    simp [← h,hv0] at hy)
  have hz0 : 0 < z := Nat.lt_of_le_of_ne (Nat.zero_le _) (by
    intro h
    have hw0 : w = 0 := by omega
    simp [← h,hw0] at hz)
  have h1 := Nat.mul_lt_mul_of_pos_right hx (Nat.mul_pos hy0 hz0)
  have h2 := Nat.mul_le_mul_right (u*z) hy.le
  have h3 := Nat.mul_le_mul_right (u*v) hz.le
  have h4 := Nat.mul_le_mul_right (y*z) hu
  have h5 := Nat.mul_le_mul_right z (Nat.mul_le_mul hu hv)
  nlinarith only [h1,h2,h3,h4,h5]

lemma integral_gap {f p q r x y z l u v w : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hu : u*p ≤ x) (hv : v*q ≤ y) (hw : w*r ≤ z)
    (he : x*y*z = f*(p*q*r)) (hL : l = 3*f)
    (h1 : l*x < l*(u*p) + x) (h2 : l*y < l*(v*q) + y) (h3 : l*z < l*(w*r) + z) :
    u*p = x ∧ v*q = y ∧ w*r = z := by
  have hgap := telescope hu hv hw h1 h2 h3
  rw [show u*p*(v*q)*(w*r) = u*v*w*(p*q*r) by ring, he, hL] at hgap
  have hge : f ≤ u*v*w := by
    by_contra! h
    have hl := Nat.mul_le_mul_left (3*f*(p*q*r)) (show u*v*w+1 ≤ f from h)
    nlinarith only [hl,hgap]
  have hb : x*y*z ≤ u*p*(v*q)*(w*r) := by
    rw [he, show u*p*(v*q)*(w*r) = u*v*w*(p*q*r) by ring]
    exact Nat.mul_le_mul_right _ hge
  refine ⟨hu.antisymm ?_, hv.antisymm ?_, hw.antisymm ?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hy hz)
    rw [← mul_assoc, ← mul_assoc]
    exact hb.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hv) hw)
  · apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hx hz)
    rw [← mul_assoc, ← mul_assoc, mul_comm y, mul_comm (v*q)]
    exact hb.trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ hu) hw)
  · apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hx hy)
    exact hb.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hu hv))

/- Approximating W/P starts with the leading coefficient, then uses the
geometric denominator and finally the exact ratio. The weights 6, 2 and 1
pay for cubing or squaring the current bound on a refinement. If no
refinement is available, each scaled error is smaller than its factor. -/

lemma stage {k d t : ℕ} (hp : 2 ≤ p) (ha : 1 ≤ a)
    (hd : (k = 6 ∧ d = 1) ∨ (k = 2 ∧ d = (p-1)^2) ∨ (k = 1 ∧ d = p^a))
    :
    (∃ u : ℕ, u*p^a ≤ d*(∑ j ∈ range (a+1), p^j*(j+1)) ∧ t*(d*(∑ j ∈ range (a+1), p^j*(j+1))) < t*(u*p^a) + d*(∑ j ∈ range (a+1), p^j*(j+1)) ∧
      (u*p^a = d*(∑ j ∈ range (a+1), p^j*(j+1)) → d = p^a)) ∨
    (∃ k' d' : ℕ,
      ((k' = 6 ∧ d' = 1) ∨ (k' = 2 ∧ d' = (p-1)^2) ∨ (k' = 1 ∧ d' = p^a)) ∧
      k' < k ∧ ∀ z : ℕ, z*d = t → (z*d')^k' ≤ t^k) := by
  rcases hd with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · by_cases h : p ≤ t
    · refine Or.inr ⟨2,(p-1)^2, Or.inr (Or.inl ⟨rfl,rfl⟩), by decide, ?_⟩
      intro z hz
      simp only [mul_one] at hz
      rw [hz, show t^6 = (t*t^2)^2 by ring]
      exact Nat.pow_le_pow_left
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : p-1 ≤ t) 2)) 2
    · have hsmall := (Nat.mul_lt_mul_of_pos_right (lt_of_not_ge h) (tail_pos p ha)).trans_le
        (shift p a)
      left
      refine ⟨a+1, ?_, ?_, ?_⟩ <;> rw [one_mul, decomp]
      · exact Nat.le_add_right _ _
      · rw [decomp] at hsmall
        nlinarith only [hsmall]
      · intro hz
        have := tail_pos p ha
        omega
  · by_cases h : p^a ≤ t
    · refine Or.inr ⟨1,p^a, Or.inr (Or.inr ⟨rfl,rfl⟩), by decide, ?_⟩
      intro z hz
      have hzt : z ≤ t := hz ▸ Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0 < p-1) 2)
      rw [pow_one,pow_two]
      exact Nat.mul_le_mul hzt h
    · left
      have cl := closed' p a hp
      refine ⟨((a+1)*p^2 - (a+2)*p), by rw [cl]; omega, ?_, by rw [cl]; omega⟩
      have hb : p^a ≤ (p-1)^2*(∑ j ∈ range (a+1), p^j*(j+1)) := calc
        p^a ≤ (a+1)*p^a := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        _ ≤ (∑ j ∈ range (a+1), p^j*(j+1)) := by rw [decomp]; exact Nat.le_add_right _ _
        _ ≤ _ := Nat.le_mul_of_pos_left _ (pow_pos (by omega : 0 < p-1) 2)
      rw [cl] at hb ⊢
      nlinarith only [hb,lt_of_not_ge h]
  · left
    have hpos := Nat.mul_pos (pow_pos (by omega : 0 < p) a) (moment_pos p a)
    refine ⟨(∑ j ∈ range (a+1), p^j*(j+1)), ?_, ?_, fun _ => rfl⟩ <;> rw [mul_comm ((∑ j ∈ range (a+1), p^j*(j+1)))]
    · exact Nat.lt_add_of_pos_right hpos

lemma ready {k d : ℕ} (hp : 2 ≤ p)
    (hd : (k = 6 ∧ d = 1) ∨ (k = 2 ∧ d = (p-1)^2) ∨ (k = 1 ∧ d = p^a)) :
    0 < k ∧ 0 < d := by
  have : 0 < p-1 := by omega
  rcases hd with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> constructor <;> positivity

/- An integer gap forces a refinement until every approximation is exact.
The product of the three weights starts at 216 and strictly decreases. -/

lemma absolute (h :
    (∑ j ∈ range (a+1), p^j*(j+1))*(∑ j ∈ range (b+1), q^j*(j+1))*(∑ j ∈ range (c+1), r^j*(j+1)) =
    ((a+1)*(b+1)*(c+1)+1)*(p^a*q^b*r^c)) (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    3*((a+1)*(b+1)*(c+1)+1)*(p^a*q^b*r^c) ≤ (3*((a+1)*(b+1)*(c+1)+1))^216 := by
  let F := (a+1)*(b+1)*(c+1)+1
  have hF : 0 < F := Nat.succ_pos _
  have bound (s : ℕ) : ∀ (i j k x y z : ℕ), i*j*k = s →
      ((i = 6 ∧ x = 1) ∨ (i = 2 ∧ x = (p-1)^2) ∨ (i = 1 ∧ x = p^a)) →
      ((j = 6 ∧ y = 1) ∨ (j = 2 ∧ y = (q-1)^2) ∨ (j = 1 ∧ y = q^b)) →
      ((k = 6 ∧ z = 1) ∨ (k = 2 ∧ z = (r-1)^2) ∨ (k = 1 ∧ z = r^c)) →
      3*F*(p^a*q^b*r^c) ≤ (3*F*(x*y*z))^s := by
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro i j k x y z hs di dj dk
      obtain ⟨hi,hx⟩ := ready hp di
      obtain ⟨hj,hy⟩ := ready hq dj
      obtain ⟨hk,hz⟩ := ready hr dk
      have ht : 0 < 3*F*(x*y*z) := by positivity
      rcases (stage (t := 3*F*(x*y*z)) hp ha di).symm with ⟨i',x',di',hii,step⟩ | ⟨u,hu,hu',heq⟩
      · have hs' : i'*j*k < s := by
          rw [← hs]
          exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hii hj) hk
        apply (ih _ hs' i' j k x' y z rfl di' dj dk).trans
        have hstep := step (3*F*(y*z)) (by ring)
        rw [← hs, mul_assoc i', mul_assoc i, pow_mul, pow_mul (3*F*(x*y*z)) i,
            show 3*F*(x'*y*z) = 3*F*(y*z)*x' by ring]
        exact Nat.pow_le_pow_left hstep _
      rcases (stage (t := 3*F*(x*y*z)) hq hb dj).symm with ⟨j',y',dj',hjj,step⟩ | ⟨v,hv,hv',veq⟩
      · have hs' : i*j'*k < s := by
          rw [← hs]
          exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hjj hi) hk
        apply (ih _ hs' i j' k x y' z rfl di dj' dk).trans
        have hstep := step (3*F*(x*z)) (by ring)
        rw [← hs, mul_comm i j', mul_comm i j, mul_assoc j', mul_assoc j, pow_mul,
            pow_mul (3*F*(x*y*z)) j, show 3*F*(x*y'*z) = 3*F*(x*z)*y' by ring]
        exact Nat.pow_le_pow_left hstep _
      rcases (stage (t := 3*F*(x*y*z)) hr hc dk).symm with ⟨k',z',dk',hkk,step⟩ | ⟨w,hw,hw',weq⟩
      · have hs' : i*j*k' < s := by
          rw [← hs]
          exact Nat.mul_lt_mul_of_pos_left hkk (Nat.mul_pos hi hj)
        apply (ih _ hs' i j k' x y z' rfl di dj dk').trans
        have hstep := step (3*F*(x*y)) (by ring)
        rw [← hs, mul_comm (i*j) k', mul_comm (i*j) k, pow_mul,
            pow_mul (3*F*(x*y*z)) k, show 3*F*(x*y*z') = 3*F*(x*y)*z' by ring]
        exact Nat.pow_le_pow_left hstep _
      have hprod : x*(∑ j ∈ range (a+1), p^j*(j+1))*(y*(∑ j ∈ range (b+1), q^j*(j+1)))*(z*(∑ j ∈ range (c+1), r^j*(j+1))) = F*(x*y*z)*(p^a*q^b*r^c) := by
        rw [show x*(∑ j ∈ range (a+1), p^j*(j+1))*(y*(∑ j ∈ range (b+1), q^j*(j+1)))*(z*(∑ j ∈ range (c+1), r^j*(j+1))) = x*y*z*((∑ j ∈ range (a+1), p^j*(j+1))*(∑ j ∈ range (b+1), q^j*(j+1))*(∑ j ∈ range (c+1), r^j*(j+1))) by ring,
            show (∑ j ∈ range (a+1), p^j*(j+1))*(∑ j ∈ range (b+1), q^j*(j+1))*(∑ j ∈ range (c+1), r^j*(j+1)) = F*(p^a*q^b*r^c) from h]
        ring
      obtain ⟨h1,h2,h3⟩ := integral_gap (l := 3*F*(x*y*z))
        (Nat.mul_pos hx (moment_pos _ _)) (Nat.mul_pos hy (moment_pos _ _))
        (Nat.mul_pos hz (moment_pos _ _)) hu hv hw hprod (by ring) hu' hv' hw'
      rw [heq h1, veq h2, weq h3, ← hs]
      exact Nat.le_self_pow (by positivity) _
  simpa only [mul_one] using bound 216 6 6 6 1 1 1 rfl
    (Or.inl ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩)

/- Bounds for the smallest prime and total exponent -/

lemma smallest (h :
    (∑ j ∈ range (a+1), p^j*(j+1))*(∑ j ∈ range (b+1), q^j*(j+1))*(∑ j ∈ range (c+1), r^j*(j+1)) =
    ((a+1)*(b+1)*(c+1)+1)*(p^a*q^b*r^c))
    (hpq : p ≤ q) (hqr : q ≤ r) (_hp : 2 ≤ p) (ha : 1 ≤ a) (_hb : 1 ≤ b) (_hc : 1 ≤ c) :
    p ≤ 3*((a+1)*(b+1)*(c+1)+1) := by
  let F := (a+1)*(b+1)*(c+1)+1
  by_contra! hg
  have tiny {x k : ℕ} (ht : 3*F < x) :
      3*F*(∑ j ∈ range (k+1), x^j*(j+1)) < 3*F*((k+1)*x^k)+(∑ j ∈ range (k+1), x^j*(j+1)) := by
    by_cases hk : 1 ≤ k
    · have hb' := (Nat.mul_lt_mul_of_pos_right ht (tail_pos x hk)).trans_le (shift x k)
      rw [decomp] at hb' ⊢
      nlinarith only [hb']
    · have : k = 0 := by omega
      subst k
      simp
  obtain ⟨h1,_,_⟩ := integral_gap (f := F) (l := 3*F)
    (moment_pos p a) (moment_pos q b) (moment_pos r c)
    (show (a+1)*p^a ≤ (∑ j ∈ range (a+1), p^j*(j+1)) by rw [decomp]; exact Nat.le_add_right _ _)
    (show (b+1)*q^b ≤ (∑ j ∈ range (b+1), q^j*(j+1)) by rw [decomp]; exact Nat.le_add_right _ _)
    (show (c+1)*r^c ≤ (∑ j ∈ range (c+1), r^j*(j+1)) by rw [decomp]; exact Nat.le_add_right _ _) h rfl
    (tiny hg) (tiny (hg.trans_le hpq)) (tiny ((hg.trans_le hpq).trans_le hqr))
  rw [decomp] at h1
  have := tail_pos p ha
  omega

lemma total (h :
    (∑ j ∈ range (a+1), p^j*(j+1))*(∑ j ∈ range (b+1), q^j*(j+1))*(∑ j ∈ range (c+1), r^j*(j+1)) =
    ((a+1)*(b+1)*(c+1)+1)*(p^a*q^b*r^c)) (hpq : p ≤ q) (hqr : q ≤ r)
    (hp : 2 ≤ p) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    a+b+c ≤ 286 := by
  let F := (a+1)*(b+1)*(c+1)+1
  have h1 := (large h) (by omega) ha hb
  have hF : F ≤ 2*p := by
    unfold F
    nlinarith only [h1, Nat.mul_le_mul_left ((b+1)*(c+1)) ha]
  have h2 : 4*(a+b+c) ≤ F+3 := by
    have he (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) :
        2*(x+y) ≤ (x+1)*(y+1) := by nlinarith
    unfold F
    have t := he a b ha hb
    nlinarith only [Nat.mul_le_mul_right (c+1) t, he (a+b-1) c (by omega) hc,
      show a+b-1+1 = a+b by omega,
      congrArg (fun z => z*(c+1)) (show a+b-1+1 = a+b by omega)]
  have hab : p^a*q^b*r^c ≤ (3*F)^215 := by
    have hpos : 0 < F := Nat.succ_pos _
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 3*F by positivity)
    rw [← pow_succ']
    exact (absolute h) hp (by omega) (by omega) ha hb hc
  have hle : p^(a+b+c) ≤ (3*F)^215 := by
    rw [pow_add,pow_add]
    exact le_trans (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpq b))
      (Nat.pow_le_pow_left (hpq.trans hqr) c)) hab
  by_contra! hs
  have hbig : (3*F)^3 ≤ p^4 := calc
    (3*F)^3 ≤ (6*p)^3 := Nat.pow_le_pow_left (by omega) 3
    _ = 216*p^3 := by ring
    _ ≤ p*p^3 := Nat.mul_le_mul_right _ (by omega)
    _ = p^4 := by ring
  have hpow : p^((a+b+c)*3) ≤ p^(4*215) := calc
    p^((a+b+c)*3) ≤ (3*F)^(215*3) := by
      rw [pow_mul, pow_mul]
      exact Nat.pow_le_pow_left hle _
    _ = ((3*F)^3)^215 := by rw [mul_comm 215,pow_mul]
    _ ≤ (p^4)^215 := Nat.pow_le_pow_left hbig _
    _ = _ := (pow_mul _ _ _).symm
  have := (Nat.pow_le_pow_iff_right hp).mp hpow
  omega

/- Determination of the remaining primes -/

lemma reverse (h :
    (∑ j ∈ range (a+1), p^j*(j+1))*(∑ j ∈ range (b+1), q^j*(j+1))*(∑ j ∈ range (c+1), r^j*(j+1)) =
    ((a+1)*(b+1)*(c+1)+1)*(p^a*q^b*r^c)) :
    (∑ j ∈ range (a+1), p^j*(j+1))*(∑ j ∈ range (c+1), r^j*(j+1))*(∑ j ∈ range (b+1), q^j*(j+1)) =
    ((a+1)*(c+1)*(b+1)+1)*(p^a*r^c*q^b) := (swap (turn h))

lemma pair (h :
    (∑ j ∈ range (a+1), p^j*(j+1))*(∑ j ∈ range (b+1), q^j*(j+1))*(∑ j ∈ range (c+1), r^j*(j+1)) =
    ((a+1)*(b+1)*(c+1)+1)*(p^a*q^b*r^c))
    (hpq : p < q) (hp : 0 < p) (_hr : 0 < r)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hab : 2 ≤ a*b) :
    (a+1)*(b+1)*(c+1)+1 < q := by
  have h1 : a*p^a ≤ q*(∑ j ∈ range a, p^j*(j+1)) := by
    apply le_trans _ (Nat.mul_le_mul_right _ hpq.le)
    cases a with
    | zero => omega
    | succ a =>
      rw [decomp,pow_succ,mul_add]
      exact le_trans (le_of_eq (by ring)) (Nat.le_add_right _ _)
  have h2 : b*q^b ≤ q*(∑ j ∈ range b, q^j*(j+1)) := by
    cases b with
    | zero => omega
    | succ b =>
      rw [decomp,pow_succ,mul_add]
      exact le_trans (le_of_eq (by ring)) (Nat.le_add_right _ _)
  have small : (c+1)*((∑ j ∈ range (a+1), p^j*(j+1))*(∑ j ∈ range (b+1), q^j*(j+1))) < ((a+1)*(b+1)*(c+1)+1)*(p^a*q^b) := by
    apply Nat.lt_of_mul_lt_mul_right (a := r^c)
    rw [mul_assoc ((a+1)*(b+1)*(c+1)+1),
      ← show (∑ j ∈ range (a+1), p^j*(j+1))*(∑ j ∈ range (b+1), q^j*(j+1))*(∑ j ∈ range (c+1), r^j*(j+1)) = _ from h, mul_comm (c+1), mul_assoc, decomp r c]
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_add_of_pos_right (tail_pos r hc))
      (Nat.mul_pos (moment_pos _ _) (moment_pos _ _))
  have hcoef : (a+1)*(b+1)*(c+1)+1 ≤ (a*(b+1)+b*(a+1))*(c+1) := by
    nlinarith only [Nat.mul_le_mul_right (c+1) hab, hc]
  apply hcoef.trans_lt
  apply Nat.lt_of_mul_lt_mul_right (a := p^a*q^b)
  have t1 := Nat.mul_le_mul_right ((b+1)*(c+1)*q^b) h1
  have t2 := Nat.mul_le_mul_right ((a+1)*(c+1)*p^a) h2
  have t3 := Nat.mul_lt_mul_of_pos_left small (hp.trans hpq)
  have t4 := Nat.zero_le (q*(c+1)*(∑ j ∈ range a, p^j*(j+1))*(∑ j ∈ range b, q^j*(j+1)))
  rw [decomp, decomp] at t3
  nlinarith only [t1,t2,t3,t4]

lemma bigger (h :
    (∑ j ∈ range (a+1), p^j*(j+1))*(∑ j ∈ range (b+1), q^j*(j+1))*(∑ j ∈ range (c+1), r^j*(j+1)) =
    ((a+1)*(b+1)*(c+1)+1)*(p^a*q^b*r^c)) (hp : 0 < p) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (a+1)*(b+1)*(c+1)+1 < (∑ j ∈ range (a+1), p^j*(j+1)) := by
  have hl := (large h) hp ha hb
  have ht := tail_pos p ha
  have hbase := (Nat.le_mul_of_pos_right ((b+1)*(c+1)) ha).trans_lt hl
  have hpow := Nat.le_self_pow (by omega : a ≠ 0) p
  rw [decomp]
  nlinarith only [Nat.mul_lt_mul_of_pos_left (hbase.trans_le hpow) (Nat.succ_pos a),ht]

lemma cross (h :
    (∑ j ∈ range (a+1), p^j*(j+1))*(∑ j ∈ range (b+1), q^j*(j+1))*(∑ j ∈ range (c+1), r^j*(j+1)) =
    ((a+1)*(b+1)*(c+1)+1)*(p^a*q^b*r^c)) :
    (∑ j ∈ range (a+1), p^j*(j+1)) ∣ ((a+1)*(b+1)*(c+1)+1)*(q^b*r^c) := by
  apply (coprime p a).symm.dvd_of_dvd_mul_right
  rw [show ((a+1)*(b+1)*(c+1)+1)*(q^b*r^c)*p^a =
    ((a+1)*(b+1)*(c+1)+1)*(p^a*q^b*r^c) by ring,
    ← show (∑ j ∈ range (a+1), p^j*(j+1))*(∑ j ∈ range (b+1), q^j*(j+1))*(∑ j ∈ range (c+1), r^j*(j+1)) = _ from h]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

lemma branches (h :
    (∑ j ∈ range (a+1), p^j*(j+1))*(∑ j ∈ range (b+1), q^j*(j+1))*(∑ j ∈ range (c+1), r^j*(j+1)) =
    ((a+1)*(b+1)*(c+1)+1)*(p^a*q^b*r^c)) (hp : 0 < p)
    (hq : q.Prime) (hr : r.Prime) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    q ∣ (∑ j ∈ range (a+1), p^j*(j+1)) ∨ r ∣ (∑ j ∈ range (a+1), p^j*(j+1)) := by
  by_contra! hh
  have he := ((hq.coprime_iff_not_dvd.mpr hh.1).symm.pow_right b).mul_right
    ((hr.coprime_iff_not_dvd.mpr hh.2).symm.pow_right c)
  exact (Nat.le_of_dvd (Nat.succ_pos _) (he.dvd_of_dvd_mul_right (cross h))).not_gt
    ((bigger h) hp ha hb)

lemma largest (h :
    (∑ j ∈ range (a+1), p^j*(j+1))*(∑ j ∈ range (b+1), q^j*(j+1))*(∑ j ∈ range (c+1), r^j*(j+1)) =
    ((a+1)*(b+1)*(c+1)+1)*(p^a*q^b*r^c))
    (hq : q.Prime) (hr : r.Prime) (hqf : (a+1)*(b+1)*(c+1)+1 < q)
    (hd : q ∣ (∑ j ∈ range (a+1), p^j*(j+1))) (ho : r ∣ (∑ j ∈ range (a+1), p^j*(j+1)) → r < q) :
    ((∑ j ∈ range (a+1), p^j*(j+1))).primeFactors.sup id = q := by
  apply le_antisymm
  · apply Finset.sup_le
    intro x hx
    have hx' := Nat.prime_of_mem_primeFactors hx
    have hd' := Nat.dvd_of_mem_primeFactors hx
    rcases hx'.dvd_mul.mp (dvd_trans hd' (cross h)) with hf | hqr
    · exact (Nat.le_of_dvd (Nat.succ_pos _) hf).trans hqf.le
    rcases hx'.dvd_mul.mp hqr with hq' | hr'
    · exact ((Nat.prime_dvd_prime_iff_eq hx' hq).mp (hx'.dvd_of_dvd_pow hq')).le
    · have he := (Nat.prime_dvd_prime_iff_eq hx' hr).mp (hx'.dvd_of_dvd_pow hr')
      subst x
      exact (ho hd').le
  · exact Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨hq,hd,(moment_pos _ _).ne'⟩)

lemma recover (h :
    (∑ j ∈ range (a+1), p^j*(j+1))*(∑ j ∈ range (b+1), q^j*(j+1))*(∑ j ∈ range (c+1), r^j*(j+1)) =
    ((a+1)*(b+1)*(c+1)+1)*(p^a*q^b*r^c))
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpr : p < r) (hqr : q ≠ r)
    (hrf : (a+1)*(b+1)*(c+1)+1 < r) (hc : 1 ≤ c) :
    (((∑ j ∈ range (a+1), p^j*(j+1))*(∑ j ∈ range (b+1), q^j*(j+1))).primeFactors.erase q).sup id = r ∧
    ((∑ j ∈ range (a+1), p^j*(j+1))*(∑ j ∈ range (b+1), q^j*(j+1))).factorization r = c := by
  let F := (a+1)*(b+1)*(c+1)+1
  let E := (∑ j ∈ range (a+1), p^j*(j+1))*(∑ j ∈ range (b+1), q^j*(j+1))
  have he : E*(∑ j ∈ range (c+1), r^j*(j+1)) = F*(p^a*q^b)*r^c := by rw [mul_assoc F]; exact h
  have hE : 0 < E := Nat.mul_pos (moment_pos _ _) (moment_pos _ _)
  have hrp : ¬ r ∣ p := fun hd => (Nat.le_of_dvd hp.pos hd).not_gt hpr
  have hrq : ¬ r ∣ q := fun hd => hqr ((Nat.prime_dvd_prime_iff_eq hr hq).mp hd).symm
  have hrf' : ¬ r ∣ F := fun hd => (Nat.le_of_dvd (Nat.succ_pos _) hd).not_gt hrf
  have hcop : ¬ r ∣ (∑ j ∈ range (c+1), r^j*(j+1)) := by
    intro hd
    have hm := mod_W r c
    exact hr.not_dvd_one (Nat.modEq_zero_iff_dvd.mp (hm.symm.trans hd.modEq_zero_nat))
  have hd : r ∣ E := by
    apply (hr.coprime_iff_not_dvd.mpr hcop).dvd_of_dvd_mul_right
    rw [he]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega : c ≠ 0)) _
  constructor
  · apply le_antisymm
    · apply Finset.sup_le
      intro x hx
      obtain ⟨hn,hm⟩ := Finset.mem_erase.mp hx
      have hx' := Nat.prime_of_mem_primeFactors hm
      have hxd := Nat.dvd_of_mem_primeFactors hm
      have hd' : x ∣ F*(p^a*q^b)*r^c := by rw [← he]; exact dvd_mul_of_dvd_left hxd _
      rcases hx'.dvd_mul.mp hd' with h1 | h1
      · rcases hx'.dvd_mul.mp h1 with h2 | h2
        · exact (Nat.le_of_dvd (Nat.succ_pos _) h2).trans hrf.le
        rcases hx'.dvd_mul.mp h2 with h3 | h3
        · exact ((Nat.prime_dvd_prime_iff_eq hx' hp).mp (hx'.dvd_of_dvd_pow h3)).le.trans hpr.le
        · exact (hn ((Nat.prime_dvd_prime_iff_eq hx' hq).mp (hx'.dvd_of_dvd_pow h3))).elim
      · exact ((Nat.prime_dvd_prime_iff_eq hx' hr).mp (hx'.dvd_of_dvd_pow h1)).le
    · exact Finset.le_sup (f := id) (Finset.mem_erase.mpr
        ⟨hqr.symm,Nat.mem_primeFactors.mpr ⟨hr,hd,hE.ne'⟩⟩)
  · have hF0 : 0 < F := Nat.succ_pos _
    have hnn : ¬ r ∣ F*(p^a*q^b) := by
      intro hn
      rcases hr.dvd_mul.mp ((hr.dvd_mul.mp hn).resolve_left hrf') with h1|h2
      · exact hrp (hr.dvd_of_dvd_pow h1)
      · exact hrq (hr.dvd_of_dvd_pow h2)
    have hx := congrArg (fun z : ℕ => z.factorization r) he
    have hp0 := hp.pos
    have hq0 := hq.pos
    have hr0 := hr.pos
    simp only [Nat.factorization_mul hE.ne' (moment_pos r c).ne',
      Nat.factorization_mul (by positivity : F*(p^a*q^b) ≠ 0) (by positivity : r^c ≠ 0),
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnn,
      Nat.factorization_eq_zero_of_not_dvd hcop, hr.factorization_pow, Finsupp.single_eq_same,
      add_zero, zero_add] at hx
    exact hx

/- A square at the smallest prime forces the two other exponents to be
two modulo four. If both are at least six, the two estimates from cubing
contradict the positive remainder after clearing two denominators.
If two primes have exponent two, exact approximation at one square and
geometric approximation at the remaining power bound its exponent by
fourteen. Congruences then exclude all four possibilities. -/

lemma small_moment (p a : ℕ) (hp : a < p) :
    (∑ j ∈ range (a+1), p^j*(j+1)) ≤ (a+2)*p^a := by
  have hh := scaled (p := p) (c := 1) (a := a) (by omega)
  rw [decomp]
  nlinarith only [hh]

lemma last_pow (h :
    (∑ j ∈ range (a+1), p^j*(j+1))*(∑ j ∈ range (b+1), q^j*(j+1))*(∑ j ∈ range (c+1), r^j*(j+1)) =
    ((a+1)*(b+1)*(c+1)+1)*(p^a*q^b*r^c)) :
    r^c ≤ (∑ j ∈ range (a+1), p^j*(j+1))*(∑ j ∈ range (b+1), q^j*(j+1)) := by
  apply Nat.le_of_dvd (Nat.mul_pos (moment_pos _ _) (moment_pos _ _))
  apply (coprime r c).dvd_of_dvd_mul_right
  rw [show (∑ j ∈ range (a+1), p^j*(j+1))*(∑ j ∈ range (b+1), q^j*(j+1))*(∑ j ∈ range (c+1), r^j*(j+1)) = _ from h]
  exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _

lemma gap_pair (h :
    (∑ j ∈ range (a+1), p^j*(j+1))*(∑ j ∈ range (b+1), q^j*(j+1))*(∑ j ∈ range (c+1), r^j*(j+1)) =
    ((a+1)*(b+1)*(c+1)+1)*(p^a*q^b*r^c)) (hq : 2 ≤ q) (hr : 2 ≤ r) :
    q^b*r^c < (∑ j ∈ range (a+1), p^j*(j+1))*((b+1)*q^2*q^b+(c+1)*r^2*r^c) := by
  have hdv : q^b*r^c ∣ (∑ j ∈ range (a+1), p^j*(j+1))*((q-1)^2*(∑ j ∈ range (b+1), q^j*(j+1)))*((r-1)^2*(∑ j ∈ range (c+1), r^j*(j+1))) := by
    rw [show (∑ j ∈ range (a+1), p^j*(j+1))*((q-1)^2*(∑ j ∈ range (b+1), q^j*(j+1)))*((r-1)^2*(∑ j ∈ range (c+1), r^j*(j+1))) =
      ((q-1)^2*(r-1)^2)*((∑ j ∈ range (a+1), p^j*(j+1))*(∑ j ∈ range (b+1), q^j*(j+1))*(∑ j ∈ range (c+1), r^j*(j+1))) by ring,
      show (∑ j ∈ range (a+1), p^j*(j+1))*(∑ j ∈ range (b+1), q^j*(j+1))*(∑ j ∈ range (c+1), r^j*(j+1)) = _ from h, mul_assoc (p^a)]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _
  rw [closed' _ _ hq, closed' _ _ hr,
      show (∑ j ∈ range (a+1), p^j*(j+1))*(((b+1)*q^2 - (b+2)*q)*q^b+1)*(((c+1)*r^2 - (c+2)*r)*r^c+1) =
        ((∑ j ∈ range (a+1), p^j*(j+1))*((b+1)*q^2 - (b+2)*q)*((c+1)*r^2 - (c+2)*r))*(q^b*r^c)+(∑ j ∈ range (a+1), p^j*(j+1))*(((b+1)*q^2 - (b+2)*q)*q^b+((c+1)*r^2 - (c+2)*r)*r^c+1) by ring] at hdv
  have hh := Nat.le_of_dvd (Nat.mul_pos (moment_pos _ _) (Nat.succ_pos _))
    ((Nat.dvd_add_right (dvd_mul_left _ _)).mp hdv)
  have h1 : ((b+1)*q^2 - (b+2)*q) < (b+1)*q^2 := Nat.sub_lt (by positivity) (by positivity)
  have h2 : ((c+1)*r^2 - (c+2)*r) < (c+1)*r^2 := Nat.sub_lt (by positivity) (by positivity)
  have h3 := Nat.mul_lt_mul_of_pos_right h1 (pow_pos (by omega : 0 < q) b)
  have h4 := Nat.mul_lt_mul_of_pos_right h2 (pow_pos (by omega : 0 < r) c)
  exact hh.trans_lt (Nat.mul_lt_mul_of_pos_left (by omega) (moment_pos _ _))

lemma cube (h :
    (∑ j ∈ range (2+1), p^j*(j+1))*(∑ j ∈ range (b+1), q^j*(j+1))*(∑ j ∈ range (c+1), r^j*(j+1)) =
    ((2+1)*(b+1)*(c+1)+1)*(p^2*q^b*r^c))
    (hp : 2 < p) (hq : 0 < q) (hpr : p < r) (hrf : 3*(b+1)*(c+1) < r)
    (hb : 6 ≤ b) (hc : 6 ≤ c) :
    2*((∑ j ∈ range (2+1), p^j*(j+1))*((b+1)*q^2)) ≤ r^c := by
  have wp : (∑ j ∈ range (2+1), p^j*(j+1)) ≤ 4*r^2 :=
    (small_moment _ _ hp).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpr.le _))
  have wr := small_moment r c (by nlinarith)
  have hq6 : q^6 ≤ r^3*r^c := calc
    q^6 ≤ q^b := Nat.pow_le_pow_right hq hb
    _ ≤ (∑ j ∈ range (2+1), p^j*(j+1))*(∑ j ∈ range (c+1), r^j*(j+1)) := (last_pow (swap (turn h)))
    _ ≤ 4*r^2*((c+2)*r^c) := Nat.mul_le_mul wp wr
    _ = (4*(c+2))*r^2*r^c := by ring
    _ ≤ r*r^2*r^c := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by nlinarith))
    _ = _ := by ring
  have hpre : 2*((∑ j ∈ range (2+1), p^j*(j+1))*((b+1)*q^2)) ≤ r^3*q^2 := calc
    2*((∑ j ∈ range (2+1), p^j*(j+1))*((b+1)*q^2)) ≤ 2*(4*r^2*((b+1)*q^2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ wp)
    _ = (8*(b+1))*r^2*q^2 := by ring
    _ ≤ r*r^2*q^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by nlinarith))
    _ = _ := by ring
  apply hpre.trans
  have h3 : (r^3*q^2)^3 ≤ (r^c)^3 := calc
    (r^3*q^2)^3 = r^9*q^6 := by ring
    _ ≤ r^9*(r^3*r^c) := Nat.mul_le_mul_left _ hq6
    _ = r^12*r^c := by ring
    _ ≤ r^(c+c)*r^c := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
    _ = (r^c)^3 := by rw [pow_add]; ring
  exact Nat.le_of_not_gt (fun hz => h3.not_gt (Nat.pow_lt_pow_left hz (by decide : 3 ≠ 0)))

lemma square_moment (hp : Odd p) : ∃ z : ℕ, (∑ j ∈ range (2+1), p^j*(j+1)) = 4*z+2 := by
  obtain ⟨u,hu⟩ := hp
  refine ⟨3*u^2+4*u+1, ?_⟩
  simp only [sum_range_succ,sum_range_zero,hu]
  ring

lemma even_character (hp : Odd p) (ha : Even a) : Even ((∑ j ∈ range (a+1), p^j*(j+1))) ↔ a%4 = 2 := by
  obtain ⟨u,rfl⟩ := ha
  obtain ⟨v,hv⟩ := twice_moment hp (u+u)
  rw [Nat.even_iff]
  ring_nf at hv ⊢
  omega

lemma square_even (h :
    (∑ j ∈ range (2+1), p^j*(j+1))*(∑ j ∈ range (b+1), q^j*(j+1))*(∑ j ∈ range (c+1), r^j*(j+1)) =
    ((2+1)*(b+1)*(c+1)+1)*(p^2*q^b*r^c)) (hp : Odd p) (hq : Odd q) (hr : Odd r) :
    Even b := by
  by_contra hb
  obtain ⟨u,hu⟩ := Nat.not_even_iff_odd.mp hb
  obtain ⟨v,hv⟩ := square_moment hp
  have he : Even ((∑ j ∈ range (2+1), p^j*(j+1))) := by rw [Nat.even_iff]; omega
  have hf : Odd ((2+1)*(b+1)*(c+1)+1) := ⟨3*(u+1)*(c+1), by rw [hu]; ring⟩
  have odd := hf.mul (((hp.pow (n := 2)).mul (hq.pow (n := b))).mul (hr.pow (n := c)))
  apply Nat.not_even_iff_odd.mpr odd
  rw [← show _ = ((2+1)*(b+1)*(c+1)+1)*(p^2*q^b*r^c) from h]
  exact (he.mul_right _).mul_right _

lemma square_class (h :
    (∑ j ∈ range (2+1), p^j*(j+1))*(∑ j ∈ range (b+1), q^j*(j+1))*(∑ j ∈ range (c+1), r^j*(j+1)) =
    ((2+1)*(b+1)*(c+1)+1)*(p^2*q^b*r^c)) (hp : Odd p) (hq : Odd q) (hr : Odd r) :
    b%4 = 2 := by
  have hb := (square_even h) hp hq hr
  have hc := (square_even (swap (turn h))) hp hr hq
  by_contra h0
  obtain ⟨x,hx⟩ := Nat.not_even_iff_odd.mp (mt (even_character hq hb).mp h0)
  obtain ⟨z,hz⟩ := square_moment hp
  obtain ⟨t,ht⟩ := ((hp.pow (n := 2)).mul (hq.pow (n := b))).mul (hr.pow (n := c))
  have hb4 : ∃ i : ℕ, b = 4*i := by
    rw [Nat.even_iff] at hb
    exact ⟨b/4,by omega⟩
  obtain ⟨i,hi⟩ := hb4
  rw [hx,hz,ht,hi] at h
  by_cases hc2 : c%4 = 2
  · obtain ⟨y,hy⟩ := (even_character hr hc).mpr hc2
    rw [hy, show c = 4*(c/4)+2 by omega] at h
    ring_nf at h
    omega
  · obtain ⟨y,hy⟩ := Nat.not_even_iff_odd.mp (mt (even_character hr hc).mp hc2)
    rw [Nat.even_iff] at hc
    rw [hy, show c = 4*(c/4) by omega] at h
    ring_nf at h
    omega

lemma double_bound (h :
    (∑ j ∈ range (2+1), p^j*(j+1))*(∑ j ∈ range (2+1), q^j*(j+1))*(∑ j ∈ range (c+1), r^j*(j+1)) =
    ((2+1)*(2+1)*(c+1)+1)*(p^2*q^2*r^c)) (hp : 2 < p)
    (hpq : p < q) (hpr : p < r) (hrf : 3*3*(c+1) < r) (hc : 6 ≤ c) :
    c ≤ 14 := by
  let F := (2+1)*(2+1)*(c+1)+1
  let d := (r-1)^2
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hr0 : 0 < r := by omega
  have hd : 0 < d := pow_pos (by omega : 0 < r-1) _
  have hF : 0 < F := Nat.succ_pos _
  have hT : 3*(F*p^2*d) ≤ r^6 := calc
    3*(F*p^2*d) ≤ 3*(r*r^2*r^2) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul (Nat.mul_le_mul (by unfold F;omega) (Nat.pow_le_pow_left hpr.le _))
        (Nat.pow_le_pow_left (by omega : r-1 ≤ r) _))
    _ = 3*r^5 := by ring
    _ ≤ r*r^5 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring
  have hq6 : q ≤ r^6 := by
    by_contra! hn
    have hQ : 3*(F*p^2*d)*(∑ j ∈ range (2+1), q^j*(j+1)) < 3*(F*p^2*d)*(3*q^2)+(∑ j ∈ range (2+1), q^j*(j+1)) := by
      have hz := (Nat.mul_lt_mul_of_pos_right (hT.trans_lt hn) (tail_pos q (by decide : 1 ≤ 2))).trans_le
        (shift q 2)
      rw [decomp q 2] at hz ⊢
      nlinarith only [hz]
    have hR : 3*(F*p^2*d)*(d*(∑ j ∈ range (c+1), r^j*(j+1))) < 3*(F*p^2*d)*(((c+1)*r^2 - (c+2)*r)*r^c)+d*(∑ j ∈ range (c+1), r^j*(j+1)) := by
      have ht : 3*(F*p^2*d) < d*(∑ j ∈ range (c+1), r^j*(j+1)) := calc
        3*(F*p^2*d) ≤ r^6 := hT
        _ ≤ r^c := Nat.pow_le_pow_right hr0 hc
        _ ≤ (c+1)*r^c := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        _ < (∑ j ∈ range (c+1), r^j*(j+1)) := by rw [decomp]; exact Nat.lt_add_of_pos_right (tail_pos _ (by omega))
        _ ≤ _ := Nat.le_mul_of_pos_left _ hd
      have cl : d*(∑ j ∈ range (c+1), r^j*(j+1)) = ((c+1)*r^2 - (c+2)*r)*r^c+1 := closed' r c (by omega)
      rw [cl] at ht ⊢
      nlinarith only [ht]
    have hP := Nat.mul_pos (pow_pos hp0 2) (moment_pos p 2)
    have he : p^2*(∑ j ∈ range (2+1), p^j*(j+1))*(∑ j ∈ range (2+1), q^j*(j+1))*(d*(∑ j ∈ range (c+1), r^j*(j+1))) = F*p^2*d*(p^2*q^2*r^c) := by
      rw [show p^2*(∑ j ∈ range (2+1), p^j*(j+1))*(∑ j ∈ range (2+1), q^j*(j+1))*(d*(∑ j ∈ range (c+1), r^j*(j+1))) = p^2*d*((∑ j ∈ range (2+1), p^j*(j+1))*(∑ j ∈ range (2+1), q^j*(j+1))*(∑ j ∈ range (c+1), r^j*(j+1))) by ring,
        show (∑ j ∈ range (2+1), p^j*(j+1))*(∑ j ∈ range (2+1), q^j*(j+1))*(∑ j ∈ range (c+1), r^j*(j+1)) = F*(p^2*q^2*r^c) from h]
      ring
    obtain ⟨_,heq,_⟩ := integral_gap (l := 3*(F*p^2*d)) hP (moment_pos _ _)
      (Nat.mul_pos hd (moment_pos _ _))
      (le_of_eq (mul_comm ((∑ j ∈ range (2+1), p^j*(j+1))) (p^2)))
      (show 3*q^2 ≤ (∑ j ∈ range (2+1), q^j*(j+1)) by rw [decomp]; exact Nat.le_add_right _ _)
      (show ((c+1)*r^2 - (c+2)*r)*r^c ≤ d*(∑ j ∈ range (c+1), r^j*(j+1)) by unfold d;rw [closed' _ _ (by omega)]; omega)
      he rfl (by rw [mul_comm ((∑ j ∈ range (2+1), p^j*(j+1)))];exact Nat.lt_add_of_pos_right hP) hQ hR
    rw [decomp] at heq
    have := tail_pos q (by decide : 1 ≤ 2)
    omega
  have hsmall : r^c < r^15 := calc
    r^c ≤ (∑ j ∈ range (2+1), p^j*(j+1))*(∑ j ∈ range (2+1), q^j*(j+1)) := (last_pow h)
    _ ≤ 4*p^2*(4*q^2) := Nat.mul_le_mul (small_moment _ _ hp) (small_moment _ _ (hp.trans hpq))
    _ ≤ 4*r^2*(4*(r^6)^2) := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpr.le _))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq6 _))
    _ = 16*r^14 := by ring
    _ < r*r^14 := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hr0 _)
    _ = _ := by ring
  by_contra! hc'
  exact hsmall.not_ge (Nat.pow_le_pow_right hr0 hc')

lemma moment_mod_four (hp : Odd p) (k : ℕ) :
    (∑ j ∈ range ((2*k)+1), p^j*(j+1)) % 4 = ((2*k+1)*(k+1))%4 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := power_residue p (2*k+2) hp
    rw [if_pos (by omega)] at h1
    obtain ⟨u,hu⟩ : ∃ u : ℕ, p^(2*k+2) = 4*u+1 := ⟨p^(2*k+2)/4,by omega⟩
    obtain ⟨v,hv⟩ := hp.pow (n := 2*k+1)
    have he : (∑ j ∈ range ((2*k.succ)+1), p^j*(j+1)) = (2*k+3)*p^(2*k+2)+(2*k+2)*p^(2*k+1)+(∑ j ∈ range ((2*k)+1), p^j*(j+1)) := by
      rw [show 2*k.succ = 2*k+2 by omega, decomp, decomp]
      ring
    rw [he,hu,hv]
    ring_nf at ih ⊢
    omega

lemma moment_six (hp : Odd p) : ∃ u : ℕ, (∑ j ∈ range (6+1), p^j*(j+1)) = 8*u+4 := by
  have h : (∑ j ∈ range (6+1), p^j*(j+1)) % 8 = 4 := by
    obtain ⟨v,hv⟩ := hp
    simp only [sum_range_succ,sum_range_zero,hv]
    ring_nf
    omega
  exact ⟨(∑ j ∈ range (6+1), p^j*(j+1))/8,by omega⟩

lemma double_square (h :
    (∑ j ∈ range (2+1), p^j*(j+1))*(∑ j ∈ range (2+1), q^j*(j+1))*(∑ j ∈ range (c+1), r^j*(j+1)) =
    ((2+1)*(2+1)*(c+1)+1)*(p^2*q^2*r^c)) (hp : Odd p) (hq : Odd q)
    (hr : Odd r) (hp2 : 2 < p) (hpq : p < q) (hpr : p < r)
    (hrf : 3*3*(c+1) < r) : False := by
  have hc := (square_class (swap (turn h))) hp hr hq
  have hc14 : c ≤ 14 := by
    by_cases hc6 : 6 ≤ c
    · exact (double_bound h) hp2 hpq hpr hrf hc6
    · omega
  obtain ⟨x,hx⟩ := square_moment hp
  obtain ⟨y,hy⟩ := square_moment hq
  obtain ⟨t,ht⟩ := ((hp.pow (n := 2)).mul (hq.pow (n := 2))).mul (hr.pow (n := c))
  rw [hx,hy,ht] at h
  rcases (show c=2 ∨ c=6 ∨ c=10 ∨ c=14 by omega) with rfl|rfl|rfl|rfl
  · obtain ⟨z,hz⟩ := square_moment hr
    rw [hz] at h
    ring_nf at h
    omega
  · obtain ⟨z,hz⟩ := moment_six hr
    rw [hz] at h
    ring_nf at h
    omega
  · have hm : (∑ j ∈ range (10+1), r^j*(j+1)) % 4 = 2 := moment_mod_four hr 5
    rw [show (∑ j ∈ range (10+1), r^j*(j+1)) = 4*((∑ j ∈ range (10+1), r^j*(j+1))/4)+2 by omega] at h
    ring_nf at h
    omega
  · have hm : (∑ j ∈ range (14+1), r^j*(j+1)) % 4 = 0 := moment_mod_four hr 7
    rw [show (∑ j ∈ range (14+1), r^j*(j+1)) = 4*((∑ j ∈ range (14+1), r^j*(j+1))/4) by omega] at h
    ring_nf at h
    omega

lemma no_square (h :
    (∑ j ∈ range (2+1), p^j*(j+1))*(∑ j ∈ range (b+1), q^j*(j+1))*(∑ j ∈ range (c+1), r^j*(j+1)) =
    ((2+1)*(b+1)*(c+1)+1)*(p^2*q^b*r^c)) (hp : Odd p) (hq : Odd q) (hr : Odd r)
    (hp2 : 2 < p) (hpq : p < q) (hpr : p < r)
    (hqf : 3*(b+1)*(c+1) < q) (hrf : 3*(b+1)*(c+1) < r) : False := by
  have hb := (square_class h) hp hq hr
  have hc := (square_class (swap (turn h))) hp hr hq
  rcases (show b=2 ∨ 6 ≤ b by omega) with rfl | hb6
  · exact (double_square h) hp hq hr hp2 hpq hpr hrf
  rcases (show c=2 ∨ 6 ≤ c by omega) with rfl | hc6
  · exact (double_square (swap (turn h))) hp hr hq hp2 hpr hpq
      (by rw [mul_right_comm];exact hqf)
  have ht := (gap_pair h) (by omega) (by omega)
  have t1 := (cube h) hp2 (by omega) hpr hrf hb6 hc6
  have t2 := (cube (swap (turn h))) hp2 (by omega) hpq
    (by rw [mul_right_comm]; exact hqf) hc6 hb6
  nlinarith only [ht,Nat.mul_le_mul_right (q^b) t1,Nat.mul_le_mul_right (r^c) t2]

lemma no_three (h :
    (∑ j ∈ range (3+1), p^j*(j+1))*(∑ j ∈ range (b+1), q^j*(j+1))*(∑ j ∈ range (c+1), r^j*(j+1)) =
    ((3+1)*(b+1)*(c+1)+1)*(p^3*q^b*r^c)) (hp : Odd p) (hq : Odd q) (hr : Odd r) : False := by
  have he : Even ((∑ j ∈ range (3+1), p^j*(j+1))) := by
    obtain ⟨z,hz⟩ := twice_moment hp 3
    rw [Nat.even_iff]
    omega
  have hf : Odd ((3+1)*(b+1)*(c+1)+1) := ⟨2*(b+1)*(c+1), by ring⟩
  have odd := hf.mul (((hp.pow (n := 3)).mul (hq.pow (n := b))).mul (hr.pow (n := c)))
  apply Nat.not_even_iff_odd.mpr odd
  rw [← show _ = ((3+1)*(b+1)*(c+1)+1)*(p^3*q^b*r^c) from h]
  exact (he.mul_right _).mul_right _

/- Exclusion of a linear factor at the smallest prime -/

lemma parity (h :
    (∑ j ∈ range (1+1), p^j*(j+1))*(∑ j ∈ range (b+1), q^j*(j+1))*(∑ j ∈ range (c+1), r^j*(j+1)) =
    ((1+1)*(b+1)*(c+1)+1)*(p^1*q^b*r^c)) (hop : Odd p) (hoq : Odd q) (hor : Odd r)
    (hb : 2 ≤ b) : 4 ≤ b := by
  by_contra! hlow
  obtain ⟨u,hu⟩ := twice_moment hoq b
  have hw : Even ((∑ j ∈ range (b+1), q^j*(j+1))) := by
    rw [Nat.even_iff]
    rcases (show b = 2 ∨ b = 3 by omega) with rfl|rfl <;> omega
  have hf : Odd ((1+1)*(b+1)*(c+1)+1) := ⟨(b+1)*(c+1), by ring⟩
  have odd := hf.mul (((hop.pow (n := 1)).mul (hoq.pow (n := b))).mul (hor.pow (n := c)))
  apply Nat.not_even_iff_odd.mpr odd
  rw [← show _ = ((1+1)*(b+1)*(c+1)+1)*(p^1*q^b*r^c) from h]
  exact (hw.mul_left _).mul_right _

lemma no_smallest (h :
    (∑ j ∈ range (1+1), p^j*(j+1))*(∑ j ∈ range (b+1), q^j*(j+1))*(∑ j ∈ range (c+1), r^j*(j+1)) =
    ((1+1)*(b+1)*(c+1)+1)*(p^1*q^b*r^c))
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp2 : 2 < p)
    (hpq : p < q) (hpr : p < r) (hqr : q ≠ r)
    (hqb : 2*(b+1)*(c+1) < q) (hrb : 2*(b+1)*(c+1) < r)
    (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : q ∣ (∑ j ∈ range (1+1), p^j*(j+1))) : False := by
  have hp' := hp.odd_of_ne_two (by omega)
  have hq' := hq.odd_of_ne_two (by omega)
  have hr' := hr.odd_of_ne_two (by omega)
  have hb4 := (parity h) hp' hq' hr' hb
  have hc4 := (parity (reverse h)) hp' hr' hq' hc
  have hpq' : (∑ j ∈ range (1+1), p^j*(j+1)) = 2*p+1 := by simp [sum_range_succ]; ring
  have hqv : (∑ j ∈ range (1+1), p^j*(j+1)) = q := by
    obtain ⟨j,hj⟩ := hd
    rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with rfl|rfl|hj2
    · rw [mul_zero] at hj
      omega
    · simpa using hj
    · have := Nat.mul_le_mul_left q hj2
      omega
  have hq2 : q ≤ 2*r := by omega
  have qpos := hq.pos
  have rpos := hr.pos
  have hm : r^c ≤ (b+2)*q^b := by
    have hrq : (r^c).Coprime q := ((Nat.coprime_primes hr hq).mpr hqr.symm).pow_left _
    have hdv : r^c ∣ (∑ j ∈ range (b+1), q^j*(j+1)) := by
      apply hrq.dvd_of_dvd_mul_left
      apply (coprime r c).dvd_of_dvd_mul_right
      rw [show q*(∑ j ∈ range (b+1), q^j*(j+1)) = (∑ j ∈ range (1+1), p^j*(j+1))*(∑ j ∈ range (b+1), q^j*(j+1)) by rw [hqv], show (∑ j ∈ range (1+1), p^j*(j+1))*(∑ j ∈ range (b+1), q^j*(j+1))*(∑ j ∈ range (c+1), r^j*(j+1)) = _ from h]
      exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    refine (Nat.le_of_dvd (moment_pos q b) hdv).trans ?_
    have ht := (tail (swap h)) (by decide)
    have hb' := Nat.le_mul_of_pos_left ((∑ j ∈ range b, q^j*(j+1))) (by positivity : 0 < (1+1)*(c+1))
    rw [decomp]; nlinarith only [ht,hb']
  have hlow : q^b*r^c < (b+1)*q^3*q^b+(c+1)*q*r^2*r^c := by
    have ht := (gap_pair h) hq.two_le hr.two_le
    rw [hqv] at ht
    nlinarith only [ht]
  have hq4 := Nat.pow_le_pow_right qpos hb4
  have hr4 := Nat.pow_le_pow_right rpos hc4
  rcases le_total r q with hle|hle
  · have h1 : 5*((b+1)*q^3) ≤ 4*r^c := calc
      5*((b+1)*q^3) ≤ 5*((b+1)*(2*r)^3) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq2 _))
      _ = 4*(10*(b+1))*r^3 := by ring
      _ ≤ 4*r*r^3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by nlinarith))
      _ = 4*r^4 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hr4
    have h2 : 5*((c+1)*q*r^2) ≤ q^b := calc
      5*((c+1)*q*r^2) = (5*(c+1))*q*r^2 := by ring
      _ ≤ q*q*q^2 := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by nlinarith))
        (Nat.pow_le_pow_left hle _)
      _ = q^4 := by ring
      _ ≤ _ := hq4
    nlinarith only [hlow,Nat.mul_le_mul_right (q^b) h1,Nat.mul_le_mul_right (r^c) h2]
  · have h1 : 2*((b+1)*q^3) ≤ r^c := calc
      2*((b+1)*q^3) = (2*(b+1))*q^3 := by ring
      _ ≤ r*r^3 := Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_left hle _)
      _ = r^4 := by ring
      _ ≤ _ := hr4
    have hpow : q^2*r^2 ≤ (b+1)*q^b := by
      have h2 : (q^2*r^2)^2 ≤ ((b+1)*q^b)^2 := calc
        (q^2*r^2)^2 = q^4*r^4 := by ring
        _ ≤ q^b*((b+2)*q^b) := Nat.mul_le_mul hq4 (hr4.trans hm)
        _ = (b+2)*(q^b)^2 := by ring
        _ ≤ (b+1)^2*(q^b)^2 := Nat.mul_le_mul_right _ (by nlinarith)
        _ = _ := by ring
      exact Nat.le_of_not_gt (fun hz => h2.not_gt (Nat.pow_lt_pow_left hz (by decide : 2 ≠ 0)))
    have h2 : 2*((c+1)*q*r^2) ≤ q^b := by
      apply Nat.le_of_mul_le_mul_right _ qpos
      have ht := Nat.mul_le_mul_left (2*(c+1)) hpow
      nlinarith only [ht,Nat.mul_le_mul_right (q^b) hqb.le]
    nlinarith only [hlow,Nat.mul_le_mul_right (q^b) h1,Nat.mul_le_mul_right (r^c) h2]

/- Application to the original divisor sum -/

lemma sorted_three {n : ℕ} (hc : n.primeFactors.card = 3) :
    ∃ p q r, p < q ∧ q < r ∧ n.primeFactors = {p,q,r} := by
  obtain ⟨p,q,r,hpq,hpr,hqr,hs⟩ := Finset.card_eq_three.mp hc
  rcases lt_or_gt_of_ne hpq with hpq|hpq
  · rcases lt_or_gt_of_ne hqr with hqr|hqr
    · exact ⟨p,q,r,hpq,hqr,hs⟩
    rcases lt_or_gt_of_ne hpr with hpr|hpr
    · exact ⟨p,r,q,hpr,hqr,by rw [hs]; ext; simp [or_comm]⟩
    · exact ⟨r,p,q,hpr,hpq,by rw [hs]; ext; simp [or_left_comm,or_comm]⟩
  · rcases lt_or_gt_of_ne hpr with hpr|hpr
    · exact ⟨q,p,r,hpq,hpr,by rw [hs]; ext; simp [or_left_comm]⟩
    rcases lt_or_gt_of_ne hqr with hqr|hqr
    · exact ⟨q,r,p,hqr,hpr,by rw [hs]; ext; simp [or_left_comm,or_comm]⟩
    · exact ⟨r,q,p,hqr,hpq,by rw [hs]; ext; simp [or_left_comm,or_comm]⟩

lemma support (h :
    (∑ j ∈ range (a+1), p^j*(j+1))*(∑ j ∈ range (b+1), q^j*(j+1))*(∑ j ∈ range (c+1), r^j*(j+1)) =
    ((a+1)*(b+1)*(c+1)+1)*(p^a*q^b*r^c)) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hns : ¬ Squarefree (p^a*q^b*r^c)) :
    2 ≤ a*b ∧ 2 ≤ a*c ∧ 2 ≤ b*c := by
  have hpr := hpq.trans hqr
  have hh : 2 ≤ a ∨ 2 ≤ b ∨ 2 ≤ c := by
    by_contra! no
    apply hns
    rw [show a = 1 by omega, show b = 1 by omega, show c = 1 by omega,
      pow_one,pow_one,pow_one]
    have cpq := (Nat.coprime_primes hp hq).mpr hpq.ne
    have cpr := (Nat.coprime_primes hp hr).mpr hpr.ne
    have cqr := (Nat.coprime_primes hq hr).mpr hqr.ne
    exact (Nat.squarefree_mul (cpr.mul_left cqr)).mpr
      ⟨(Nat.squarefree_mul cpq).mpr ⟨hp.prime.squarefree,hq.prime.squarefree⟩,
        hr.prime.squarefree⟩
  have hab : 2 ≤ a ∨ 2 ≤ b := by
    by_contra! no
    rw [show a = 1 by omega, show b = 1 by omega] at h
    exact (linear (turn h)) hr hp hq hpq.ne (by omega)
  have hac : 2 ≤ a ∨ 2 ≤ c := by
    by_contra! no
    rw [show a = 1 by omega, show c = 1 by omega] at h
    exact (linear (swap h)) hq hp hr hpr.ne (by omega)
  have hbc : 2 ≤ b ∨ 2 ≤ c := by
    by_contra! no
    rw [show b = 1 by omega, show c = 1 by omega] at h
    exact (linear h) hp hq hr hqr.ne (by omega)
  refine ⟨?_,?_,?_⟩
  · rcases hab with h1|h1 <;> nlinarith
  · rcases hac with h1|h1 <;> nlinarith
  · rcases hbc with h1|h1 <;> nlinarith

lemma finish (one : H1) (two : H2) (h :
    (∑ j ∈ range (a+1), p^j*(j+1))*(∑ j ∈ range (b+1), q^j*(j+1))*(∑ j ∈ range (c+1), r^j*(j+1)) =
    ((a+1)*(b+1)*(c+1)+1)*(p^a*q^b*r^c))
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp2 : 2 < p)
    (hpq : p < q) (hpr : p < r) (hqr : q ≠ r)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hab : 2 ≤ a*b) (hac : 2 ≤ a*c) (hbc : 2 ≤ b*c)
    (hqf : (a+1)*(b+1)*(c+1)+1 < q) (hrf : (a+1)*(b+1)*(c+1)+1 < r)
    (hpF : p ≤ 3*((a+1)*(b+1)*(c+1)+1)) (sum : a+b+c ≤ 286)
    (hd : q ∣ (∑ j ∈ range (a+1), p^j*(j+1))) (ho : r ∣ (∑ j ∈ range (a+1), p^j*(j+1)) → r < q) : False := by
  have ha2 : 2 ≤ a := by
    by_contra! h0
    obtain rfl : a = 1 := by omega
    exact (no_smallest h) hp hq hr hp2 hpq hpr hqr (Nat.lt_trans (Nat.lt_succ_self _) hqf)
      (Nat.lt_trans (Nat.lt_succ_self _) hrf)
      (by omega) (by omega) hd
  have ha4 : 4 ≤ a := by
    have op := hp.odd_of_ne_two (by omega)
    have oq := hq.odd_of_ne_two (by omega)
    have or' := hr.odd_of_ne_two (by omega)
    rcases (show a=2 ∨ a=3 ∨ 4 ≤ a by omega) with rfl|rfl|ha4
    · exact ((no_square h) op oq or' hp2 hpq hpr (Nat.lt_trans (Nat.lt_succ_self _) hqf)
        (Nat.lt_trans (Nat.lt_succ_self _) hrf)).elim
    · exact ((no_three h) op oq or').elim
    · exact ha4
  have hpS : p ≤ 3*((a+1)*(b+1)*(287-(a+b))+1) := by
    have := Nat.mul_le_mul_left ((a+1)*(b+1)) (show c+1 ≤ 287-(a+b) by omega)
    omega
  have hmax := (largest h) hq hr hqf hd ho
  obtain ⟨hother,hexp⟩ := (recover h) hp hq hr hpr hqr hrf hc
  have hpL := (large h) hp.pos ha hb
  by_cases hdiv : r ∣ (∑ j ∈ range (a+1), p^j*(j+1))
  · have hh := two a b p ha4 hb (by omega) hp hpS
    simp only [hmax, hother, hexp] at hh
    exact hh hq hr hpr (ho hdiv) hc hbc sum hpL hpF hqf hrf hd hdiv h
  · have hh := one a b p ha4 hb (by omega) hp hpS
    simp only [hmax, hother, hexp] at hh
    exact hh hq hr hpq hpr hqr hc hbc sum hpL hpF hqf hrf hd hdiv h

lemma exclude (one : H1) (two : H2) (h :
    (∑ j ∈ range (a+1), p^j*(j+1))*(∑ j ∈ range (b+1), q^j*(j+1))*(∑ j ∈ range (c+1), r^j*(j+1)) =
    ((a+1)*(b+1)*(c+1)+1)*(p^a*q^b*r^c)) (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hp2 : 2 < p) (hpq : p < q) (hqr : q < r)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hns : ¬ Squarefree (p^a*q^b*r^c)) : False := by
  have hpr := hpq.trans hqr
  obtain ⟨hab,hac,hbc⟩ := support h hp hq hr hpq hqr ha hb hc hns
  have hqf := (pair h) hpq hp.pos hr.pos ha hb hc hab
  have hrf := (pair (reverse h)) hpr hp.pos hq.pos ha hc hb hac
  have hsize := (smallest h) hpq.le hqr.le hp.two_le ha hb hc
  have hsum := (total h) hpq.le hqr.le hp.two_le ha hb hc
  by_cases hd : r ∣ (∑ j ∈ range (a+1), p^j*(j+1))
  · exact finish one two (reverse h) hp hr hq hp2 hpr hpq hqr.ne' ha hc hb hac hab
      (by rw [mul_comm]; exact hbc) hrf (by rw [mul_right_comm]; exact hqf)
      (by rw [mul_right_comm (a+1)]; exact hsize) (by omega) hd (fun _ => hqr)
  · exact finish one two h hp hq hr hp2 hpq hpr hqr.ne ha hb hc hab hac hbc hqf
      (by rw [mul_right_comm]; exact hrf) hsize hsum
      (((branches h) hp.pos hq hr ha hb).resolve_right hd) (fun h' => (hd h').elim)

open OMA.R_OeisA245211_conjecture_R2_H4_R2

theorem main : H1 → H2 → OMA.R_OeisA245211_conjecture_R2_H4_R2.H2 := by
  intro one two n hn hc hns hbnd h
  obtain ⟨p,q,r,hpq,hqr,hs⟩ := sorted_three hc
  have hpr := hpq.trans hqr
  have hpm : p ∈ n.primeFactors := by simp [hs]
  have hqm : q ∈ n.primeFactors := by simp [hs]
  have hrm : r ∈ n.primeFactors := by simp [hs]
  have ha : 1 ≤ n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hpm)
  have hb : 1 ≤ n.factorization q := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hqm)
  have hr : 1 ≤ n.factorization r := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hrm)
  have hn' := Nat.prod_primeFactors_pow_factorization hn.ne'
  have ht := card_divisors_prod hn.ne'
  have hw := prod_formula hn.ne'
  simp [hs,hpq.ne,hpr.ne,hqr.ne] at hn' ht hw
  rw [sum_all_eq n hn, h, ht] at hw
  refine exclude one two ?_ (Nat.prime_of_mem_primeFactors hpm) (Nat.prime_of_mem_primeFactors hqm)
    (Nat.prime_of_mem_primeFactors hrm) (by have := hbnd p hpm; omega) hpq hqr ha hb hr ?_
  · have hx := congrArg (fun z => z + z*((n.factorization p+1)*(n.factorization q+1)*
      (n.factorization r+1))) hn'
    nlinarith only [hw,hx]
  · have hN : p^n.factorization p*q^n.factorization q*r^n.factorization r = n := by
      nlinarith only [hn']
    rw [hN]
    exact hns

end OMA.R_OeisA245211_conjecture_R2_H4_R2_H2_R1
