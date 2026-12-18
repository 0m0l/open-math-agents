import OMAReductions.R_mo_315770_R1_H2_R3
import Mathlib

/-!
# Sun's shifted sum: three-prime support and a three-deletion test

For n = x*y with x,y > 1, just the deletions x,y,n suffice to test
integrality. If all three denominators match then the denominator of the
full sum divides 2. In the half-integer case x and y must be odd, so one
of x,y,xy is 1 mod 4. Deleting it must cancel a factor of two.

H1 treats arbitrary positive powers of three distinct primes. It can be
checked by bounding geometric tails outside finite rectangular boxes.
H2 remains for larger supports. It suffices to find one factorization
passing the obstruction below, even when x and y are not coprime.
-/

namespace OMA.R_mo_315770_R1_H2_R3_H2_R1

lemma odd_num (s : ℚ) (h : 2 ∣ s.den) : ¬ 2 ∣ s.num := by
  intro he
  exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2)
    (Int.natAbs_dvd_natAbs.mpr he) h s.reduced

lemma cancel (s t : ℚ) (d : ℕ) (hd : d % 4 = 1) (hs : s.den = 2)
    (ht : t.den = d+1) (he : s = 1 / ((d:ℚ)+1) + t) : False := by
  have hn := odd_num s (by omega)
  have hm := odd_num t (by omega)
  have h : (d:ℤ)+1 = 2*(2*((d:ℤ)/4)+1) := by omega
  have eq : ((d:ℤ)+1)*s.num = 2*(1+t.num) := by
    have e₁ := Rat.den_mul_eq_num s
    have e₂ := Rat.den_mul_eq_num t
    rw [hs] at e₁
    rw [ht] at e₂
    push_cast at e₁ e₂
    have e : ((d:ℚ)+1)*s.num = 2*(1+(t.num:ℚ)) := by
      rw [← e₁, ← e₂, he]
      field_simp
    exact_mod_cast e
  rw [h] at eq
  have e : 2*(2*((d:ℤ)/4)*s.num) + 2*s.num = 2*(1+t.num) := by
    convert eq using 1
    ring
  have parity : 2 * (((d:ℤ)/4) * s.num) + s.num = 1+t.num := by linarith only [e]
  omega

lemma three_deletions (s : ℚ) (x y : ℕ)
    (hx : s.den ∣ x+1) (hy : s.den ∣ y+1) (hxy : s.den ∣ x*y+1)
    (avoid : ∀ d : ℕ, d = x ∨ d = y ∨ d = x*y → d % 4 = 1 → s.den ≠ 2) :
    s.den = 1 := by
  have hd : s.den ∣ 2 := by
    have h := Nat.dvd_sub (dvd_add hxy hy) (dvd_mul_of_dvd_right hx y)
    rwa [show x*y+1+(y+1)-y*(x+1) = 2 by rw [mul_add,mul_one,mul_comm y]; omega] at h
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h|h
  · exact h
  rw [h] at hx hy
  by_cases ex : x % 4 = 1
  · exact (avoid x (.inl rfl) ex h).elim
  by_cases ey : y % 4 = 1
  · exact (avoid y (.inr (.inl rfl)) ey h).elim
  have ez : x*y % 4 = 1 := by
    rw [Nat.mul_mod, show x%4 = 3 by omega, show y%4 = 3 by omega]
  exact (avoid _ (.inr (.inr rfl)) ez h).elim

def H1 : Prop :=
  ∀ p q r a b c : ℕ, p.Prime → q.Prime → r.Prime → p < q → q < r →
    0 < a → 0 < b → 0 < c → ∀ z : ℤ,
    (∑ d ∈ (p^a*q^b*r^c).divisors, (1 : ℚ) / ((d : ℚ) + 1)) ≠ z

def H2 : Prop :=
  ∀ n : ℕ, 0 < n → (∀ p k : ℕ, p.Prime → n ≠ p ^ k) →
    (∀ p q a b : ℕ, p.Prime → q.Prime → p < q → 0 < a → 0 < b → n ≠ p^a*q^b) →
    (∀ p q r a b c : ℕ, p.Prime → q.Prime → r.Prime → p < q → q < r →
      0 < a → 0 < b → 0 < c → n ≠ p^a*q^b*r^c) →
    ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ n = x*y ∧
      ∃ d ∈ ({x,y,n} : Finset ℕ),
        (∑ e ∈ n.divisors.erase d, (1 : ℚ) / ((e : ℚ) + 1)).den ≠ d+1

theorem main : H1 → H2 → OMA.R_mo_315770_R1_H2_R3.H2 := by
  intro triples rest n hn h₁ h₂
  by_cases h : ∃ p q r a b c : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧
      0 < a ∧ 0 < b ∧ 0 < c ∧ n = p^a*q^b*r^c
  · obtain ⟨p,q,r,a,b,c,hp,hq,hr,pq,qr,ha,hb,hc,rfl⟩ := h
    let x := p^a
    let y := q^b*r^c
    have hx : 1 < x := one_lt_pow₀ hp.one_lt ha.ne'
    have hy : 1 < y := one_lt_mul_of_lt_of_le (one_lt_pow₀ hq.one_lt hb.ne')
      (show 1 ≤ r^c from pow_pos hr.pos _)
    rw [mul_assoc] at hn ⊢
    let s := ∑ e ∈ (x*y).divisors, (1 : ℚ) / ((e : ℚ) + 1)
    let t := fun d => ∑ e ∈ (x*y).divisors.erase d, (1 : ℚ) / ((e : ℚ) + 1)
    by_contra! no
    have test (d : ℕ) (hd : d = x ∨ d = y ∨ d = x*y) :
        s.den ∣ d+1 ∧ (d%4 = 1 → s.den ≠ 2) := by
      have dm : d ∈ (x*y).divisors := by
        apply Nat.mem_divisors.mpr
        exact ⟨by rcases hd with rfl|rfl|rfl <;> simp, hn.ne'⟩
      have gt : 1 < d := by
        rcases hd with h|h|h <;> rw [h]
        · exact hx
        · exact hy
        · exact one_lt_mul_of_lt_of_le hx hy.le
      have dt : (t d).den = d+1 := no d dm gt
      have se : s = 1/((d:ℚ)+1)+t d := (Finset.add_sum_erase _ _ dm).symm
      refine ⟨?_,fun hmod hs => cancel s (t d) d hmod hs dt se⟩
      rw [se]
      apply (Rat.add_den_dvd_lcm _ _).trans
      rw [dt, one_div, ← Nat.cast_add_one, Rat.inv_natCast_den_of_pos (by omega)]
      exact Nat.lcm_dvd (dvd_refl _) (dvd_refl _)
    have hden := three_deletions s x y (test _ (.inl rfl)).1
      (test _ (.inr (.inl rfl))).1 (test _ (.inr (.inr rfl))).1 (fun d hd => (test d hd).2)
    apply triples p q r a b c hp hq hr pq qr ha hb hc s.num
    rw [mul_assoc]
    simpa only [hden, Nat.cast_one, div_one] using (Rat.num_div_den s).symm
  · push Not at h
    obtain ⟨x,y,hx,hy,rfl,d,hd,fail⟩ := rest n hn h₁ h₂ h
    refine ⟨d, ?_, ?_, fail⟩
    · apply Nat.mem_divisors.mpr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      exact ⟨by rcases hd with rfl|rfl|rfl <;> simp, hn.ne'⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl|rfl|rfl
      · exact hx
      · exact hy
      · exact one_lt_mul_of_lt_of_le hx hy.le

end OMA.R_mo_315770_R1_H2_R3_H2_R1
