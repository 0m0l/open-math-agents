import OMAReductions.R_Erdos686_erdos_686_variants_square_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! For a square quotient with a composite prime-power root, lengths two
and four both give the gap factorization from the parent reduction.
For an odd prime power, at most one neighboring factor is divisible by
the base prime, so that factor must absorb the whole power.
For a power of two, the extra possibilities for the smaller factor are
one away from half the root. Either extra factor must divide `3`.
See https://aixiv.online/abs/2612.00821 for the published length-four result.
-/

namespace OMA.R_Erdos686_erdos_686_variants_square_R1_H2_R1_H2_R1_H2_R1_H2_R1

open scoped BigOperators

private theorem odd_power_side {p e a : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) (ha : 0 < a)
    (hdiv : p^e ∣ (a-1)*(a+1)) : p^e ∣ a-1 ∨ p^e ∣ a+1 := by
  by_cases hleft : p ∣ a-1
  · have hright : ¬ p ∣ a+1 := by
      intro hright
      have h := Nat.dvd_sub hright hleft
      have heq : a+1-(a-1) = 2 := by omega
      rw [heq] at h
      rcases (Nat.dvd_prime Nat.prime_two).mp h with h | h
      · exact hp.ne_one h
      · exact hp₂ h
    exact Or.inl ((hp.coprime_pow_of_not_dvd hright).symm.dvd_of_dvd_mul_right hdiv)
  · exact Or.inr ((hp.coprime_pow_of_not_dvd hleft).symm.dvd_of_dvd_mul_left hdiv)

private theorem two_power_side {a j : ℕ} (ha : 0 < a)
    (hdiv : 2^(j+2) ∣ (a-1)*(a+1)) : 2^(j+1) ∣ a-1 ∨ 2^(j+1) ∣ a+1 := by
  have htwo : 2 ∣ (2:ℕ)^(j+2) := ⟨2^(j+1), by rw [pow_succ, Nat.mul_comm]⟩
  have hleft : 2 ∣ a-1 := by
    rcases Nat.prime_two.dvd_mul.mp (htwo.trans hdiv) with h | h <;> omega
  have hright : 2 ∣ a+1 := by omega
  obtain ⟨u, hu⟩ := hleft
  obtain ⟨v, hv⟩ := hright
  have hvu : v = u+1 := by omega
  have hpow : (2:ℕ)^(j+2) = 4*2^j := by
    rw [pow_add, show (2:ℕ)^2 = 4 by decide, Nat.mul_comm]
  have hprod : (a-1)*(a+1) = 4*(u*v) := by rw [hu, hv]; ring
  rw [hpow, hprod] at hdiv
  have hrest := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) hdiv
  by_cases hu₂ : 2 ∣ u
  · have hv₂ : ¬ 2 ∣ v := by omega
    have hc : Nat.Coprime (2^j) v := (Nat.prime_two.coprime_pow_of_not_dvd hv₂).symm
    obtain ⟨w, hw⟩ := hc.dvd_of_dvd_mul_right hrest
    exact Or.inl ⟨w, by rw [hu, hw, pow_succ]; ring⟩
  · have hc : Nat.Coprime (2^j) u := (Nat.prime_two.coprime_pow_of_not_dvd hu₂).symm
    obtain ⟨w, hw⟩ := hc.dvd_of_dvd_mul_left hrest
    exact Or.inr ⟨w, by rw [hv, hw, pow_succ]; ring⟩

private theorem half_root_candidates {a t : ℕ} (ha : 0 < a) (ht : 0 < t) (hlt : a < 2*t)
    (hd : t ∣ a-1 ∨ t ∣ a+1) : a = 1 ∨ a+1 = 2*t ∨ a+1 = t ∨ a = t+1 := by
  rcases hd with ⟨c, hc⟩ | ⟨c, hc⟩
  · have hbound : t*c < t*2 := by rw [← hc]; omega
    have hclt : c < 2 := by
      by_contra! h
      exact (not_lt_of_ge (Nat.mul_le_mul_left t h)) hbound
    by_cases hc0 : c = 0
    · exact Or.inl (by rw [hc0, mul_zero] at hc; omega)
    · have hc1 : c = 1 := by omega
      exact Or.inr (Or.inr (Or.inr (by rw [hc1, mul_one] at hc; omega)))
  · have hbound : t*c ≤ t*2 := by rw [← hc]; omega
    have hcle : c ≤ 2 := Nat.le_of_mul_le_mul_left hbound ht
    have hcpos : 0 < c := by
      by_contra! h
      have h0 : c = 0 := by omega
      rw [h0, mul_zero] at hc
      omega
    by_cases hc1 : c = 1
    · exact Or.inr (Or.inr (Or.inl (by simpa [hc1] using hc)))
    · have hc2 : c = 2 := by omega
      exact Or.inr (Or.inl (by simpa only [hc2, Nat.mul_comm t 2] using hc))

private theorem small_factor_dvd_three {a b r : ℕ} (hab : a*b+1 = r^2)
    (hmod : (r : ZMod a) = 2 ∨ (r : ZMod a) = -2) : a ∣ 3 := by
  have he := congrArg (fun z : ℕ => (z : ZMod a)) hab
  push_cast at he
  rw [ZMod.natCast_self, zero_mul, zero_add] at he
  have hthree : (3 : ZMod a) = 0 := by
    rcases hmod with h | h <;> rw [h] at he <;> linear_combination -he
  exact (ZMod.natCast_eq_zero_iff 3 a).mp (by simpa only [Nat.cast_ofNat] using hthree)

private theorem prime_power_square_gap {r p e X Y : ℕ} (hr : r = p^e) (hr₂ : 2 ≤ r)
    (hp : p.Prime) (he : 2 ≤ e) (hX : 1 < X) (hodd : ¬ 2 ∣ X) (hY : 0 < Y)
    (heq : Y^2 + r^2 = (r*X)^2 + 1) : False := by
  have hrSq : 4 ≤ r^2 := by simpa [pow_two] using Nat.mul_le_mul hr₂ hr₂
  have hYX : Y < r*X := by
    by_contra! h
    have hs : (r*X)^2 ≤ Y^2 := by simpa only [pow_two] using Nat.mul_self_le_mul_self h
    omega
  let a := r*X - Y
  let b := r*X + Y
  have ha : 0 < a := Nat.sub_pos_of_lt hYX
  have hxa : a+Y = r*X := Nat.sub_add_cancel hYX.le
  have hba : b = a+2*Y := by dsimp only [b]; omega
  have hmul : a*b+Y^2 = (r*X)^2 := by rw [hba, ← hxa]; ring
  have hab : a*b+1 = r^2 := by omega
  have hsum : a+b = 2*(r*X) := by omega
  have hlt : a < r := by
    by_contra! h
    have hb : r ≤ b := by omega
    have hcmp : r^2 ≤ a*b := by simpa [pow_two] using Nat.mul_le_mul h hb
    omega
  have hdvd : r ∣ (a-1)*(a+1) := by
    have hquad : (a-1)*(a+1)+1 = a*a := by
      let c := a-1
      have hac : a = c+1 := by dsimp only [c]; omega
      have hc : c+1-1 = c := by omega
      rw [hac, hc]
      ring
    have hprod : a*(a+b) = (a-1)*(a+1)+r^2 := by rw [mul_add]; omega
    have hdiv : r ∣ a*(a+b) := ⟨2*a*X, by rw [hsum]; ring⟩
    have hpow : r ∣ r^2 := ⟨r, by ring⟩
    have hsub : a*(a+b)-r^2 = (a-1)*(a+1) := by omega
    simpa only [hsub] using Nat.dvd_sub hdiv hpow
  have hone (h : a = 1) : r = 2*X := by
    have hs : r^2 = 2*(r*X) := by rw [h, one_mul] at hab; omega
    have hc : r*r = r*(2*X) := by
      calc
        r*r = r^2 := by ring
        _ = 2*(r*X) := hs
        _ = r*(2*X) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < r) hc
  have hfull (h : a+1 = r) : False := by
    have hprod : a*(r+1)+1 = r^2 := by rw [← h]; ring
    have hb : b = r+1 := Nat.eq_of_mul_eq_mul_left ha (by omega)
    have hlarge := Nat.mul_lt_mul_of_pos_left hX (by omega : 0 < r)
    simp only [mul_one] at hlarge
    omega
  by_cases hp₂ : p = 2
  · subst p
    let j := e-2
    let t : ℕ := 2^(j+1)
    have hej : e = j+2 := by dsimp only [j]; omega
    have hrp : r = 2^(j+2) := hr.trans (congrArg (fun z : ℕ => 2^z) hej)
    have hrt : r = 2*t := by rw [hrp, pow_succ]; dsimp only [t]; ring
    have ht : 0 < t := by dsimp only [t]; positivity
    have ht₂ : 2 ∣ t := ⟨2^j, by dsimp only [t]; rw [pow_succ, Nat.mul_comm]⟩
    have hside : t ∣ a-1 ∨ t ∣ a+1 := two_power_side ha (hrp ▸ hdvd)
    have hlt₂ : a < 2*t := by omega
    have hnone (h : a = 1) : False := by
      have hrX := hone h
      have htX : t = X := by omega
      exact hodd (htX ▸ ht₂)
    have hextra (h : a+1 = t ∨ a = t+1) : False := by
      have hmod : (r : ZMod a) = 2 ∨ (r : ZMod a) = -2 := by
        rcases h with hm | hm
        · left
          have heq' : r = 2*a+2 := by omega
          simp only [heq', Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add,
            Nat.cast_ofNat]
        · right
          have heq' : r+2 = 2*a := by omega
          have hh := congrArg (fun z : ℕ => (z : ZMod a)) heq'
          push_cast at hh
          rw [ZMod.natCast_self, mul_zero] at hh
          linear_combination hh
      rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp (small_factor_dvd_three hab hmod) with h1 | h3
      · exact hnone h1
      · rcases h with hm | hm
        · have hr8 : r = 8 := by omega
          rw [h3, hr8] at hab hsum
          norm_num at hab hsum
          omega
        · have hr4 : r = 4 := by omega
          exact hfull (by omega)
    rcases half_root_candidates ha ht hlt₂ hside with h1 | h | h | h
    · exact hnone h1
    · exact hfull (h.trans hrt.symm)
    · exact hextra (Or.inl h)
    · exact hextra (Or.inr h)
  · rcases odd_power_side hp hp₂ ha (hr ▸ hdvd) with h | h
    · rw [← hr] at h
      have ha1 : a = 1 := by
        by_contra hne
        have hpos : 0 < a-1 := by omega
        have hh := Nat.le_of_dvd hpos h
        omega
      have hrEven := hone ha1
      have hdiv : 2 ∣ p^e := ⟨X, by rw [← hr, hrEven]⟩
      rcases (Nat.dvd_prime hp).mp (Nat.prime_two.dvd_of_dvd_pow hdiv) with h1 | h2
      · omega
      · exact hp₂ h2.symm
    · rw [← hr] at h
      have hrle := Nat.le_of_dvd (show 0 < a+1 by omega) h
      exact hfull (by omega)

private theorem block_two (n : ℕ) :
    (∏ i ∈ Finset.Icc 1 2, (n + i)) = (n + 1) * (n + 2) := by
  rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide]
  exact Finset.prod_pair (by decide : (1 : ℕ) ≠ 2)

private theorem block_four (n : ℕ) :
    (∏ i ∈ Finset.Icc 1 4, (n + i)) = (n + 1) * (n + 2) * (n + 3) * (n + 4) := by
  rw [show Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) by decide,
    Finset.prod_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
    Finset.prod_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    Finset.prod_pair (by decide : (3 : ℕ) ≠ 4)]
  ring

private theorem square_four (n : ℕ) :
    ((n + 2) * (n + 3) - 1) ^ 2 = (n + 1) * (n + 2) * (n + 3) * (n + 4) + 1 := by
  have h : (n + 2) * (n + 3) = (n + 1) * (n + 4) + 2 := by ring
  have h' : (n + 2) * (n + 3) - 1 = (n + 1) * (n + 4) + 1 := by omega
  rw [h']
  ring

private theorem short_lengths_forbidden {r p e k n m : ℕ}
    (hr : r = p^e) (hr₂ : 2 ≤ r) (hp : p.Prime) (he : 2 ≤ e)
    (heq : ((r^2 : ℕ) : ℚ) = ((∏ i ∈ Finset.Icc 1 k, (m+i) : ℕ) : ℚ) /
      ((∏ i ∈ Finset.Icc 1 k, (n+i) : ℕ) : ℚ)) : k ≠ 2 ∧ k ≠ 4 := by
  have hpos : 0 < ∏ i ∈ Finset.Icc 1 k, (n+i) := by
    apply Finset.prod_pos
    intro i hi
    have hlo := (Finset.mem_Icc.mp hi).1
    omega
  have hden : ((∏ i ∈ Finset.Icc 1 k, (n+i) : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast hpos.ne'
  have hprod : r^2 * (∏ i ∈ Finset.Icc 1 k, (n+i)) = ∏ i ∈ Finset.Icc 1 k, (m+i) := by
    exact_mod_cast (eq_div_iff hden).mp heq
  constructor
  · intro hk
    subst k
    simp only [block_two] at hprod
    apply prime_power_square_gap hr hr₂ hp he (by omega : 1 < 2*n+3)
      (by omega : ¬ 2 ∣ 2*n+3) (by omega : 0 < 2*m+3)
    calc
      (2*m+3)^2+r^2 = 4*((m+1)*(m+2))+1+r^2 := by ring
      _ = 4*(r^2*((n+1)*(n+2)))+1+r^2 := by rw [← hprod]
      _ = (r*(2*n+3))^2+1 := by ring
  · intro hk
    subst k
    simp only [block_four] at hprod
    have hlarge (t : ℕ) : 1 < (t+2)*(t+3)-1 := by
      have hfloor : 2*3 ≤ (t+2)*(t+3) := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hodd : ¬ 2 ∣ (n+2)*(n+3)-1 := by
      have hpos : 0 < (n+2)*(n+3) := by positivity
      have heven : 2 ∣ (n+2)*(n+3) := by
        by_cases hn : 2 ∣ n+2
        · exact dvd_mul_of_dvd_left hn _
        · have hn' : 2 ∣ n+3 := by omega
          exact dvd_mul_of_dvd_right hn' _
      omega
    apply prime_power_square_gap hr hr₂ hp he (hlarge n) hodd (lt_trans Nat.one_pos (hlarge m))
    rw [square_four m, ← hprod, mul_pow, square_four n]
    ring

private theorem prime_power_witness_iff {r p e : ℕ}
    (hr : r = p^e) (hr₂ : 2 ≤ r) (hp : p.Prime) (he : 2 ≤ e) :
    (∃ᵉ (k ≥ 2) (n : ℕ) (m ≥ n+k), ((r^2 : ℕ) : ℚ) =
      (∏ i ∈ Finset.Icc 1 k, (m+i)) / (∏ i ∈ Finset.Icc 1 k, (n+i))) ↔
    (∃ᵉ (k ≥ 3) (n : ℕ) (m ≥ n+k), k ≠ 4 ∧ ((r^2 : ℕ) : ℚ) =
      (∏ i ∈ Finset.Icc 1 k, (m+i)) / (∏ i ∈ Finset.Icc 1 k, (n+i))) := by
  constructor
  · rintro ⟨k, hk, n, m, hm, heq⟩
    obtain ⟨hne₂, hne₄⟩ := short_lengths_forbidden hr hr₂ hp he heq
    exact ⟨k, by omega, n, m, hm, hne₄, heq⟩
  · rintro ⟨k, hk, n, m, hm, _, heq⟩
    exact ⟨k, by omega, n, m, hm, heq⟩

/-- Composite prime-power roots require lengths at least three, with length four excluded. -/
def H1 : Prop :=
  ∀ r p e : ℕ, 2 ≤ r → ¬ r.Prime → p.Prime → 2 ≤ e → r = p^e →
    (¬ ∃ s : ℕ, r^2 = (4*s+6)^2) →
    (¬ ∃ s : ℕ, r^2 = (4*(2*s+3)^2-1)^2) →
    (¬ ∃ n j : ℕ, r^2 = ((fun z : ℕ × ℕ =>
      ((2*n+3)*z.1+4*(n+1)*(n+2)*z.2, z.1+(2*n+3)*z.2))^[j] (1, 0)).2^2) →
    ∃ᵉ (k ≥ 3) (n : ℕ) (m ≥ n+k), k ≠ 4 ∧ ((r^2 : ℕ) : ℚ) =
      (∏ i ∈ Finset.Icc 1 k, (m+i)) / (∏ i ∈ Finset.Icc 1 k, (n+i))

/-- The complementary composite roots have more than one prime divisor. -/
def H2 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ¬ r.Prime → (¬ ∃ p e : ℕ, p.Prime ∧ 2 ≤ e ∧ r = p^e) →
    (¬ ∃ s : ℕ, r^2 = (4*s+6)^2) →
    (¬ ∃ s : ℕ, r^2 = (4*(2*s+3)^2-1)^2) →
    (¬ ∃ n j : ℕ, r^2 = ((fun z : ℕ × ℕ =>
      ((2*n+3)*z.1+4*(n+1)*(n+2)*z.2, z.1+(2*n+3)*z.2))^[j] (1, 0)).2^2) →
    ∃ᵉ (k ≥ 2) (n : ℕ) (m ≥ n+k), ((r^2 : ℕ) : ℚ) =
      (∏ i ∈ Finset.Icc 1 k, (m+i)) / (∏ i ∈ Finset.Icc 1 k, (n+i))

theorem main : H1 → H2 → OMA.R_Erdos686_erdos_686_variants_square_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro h1 h2 r hr hprime hfirst hsecond hpell
  by_cases hpower : ∃ p e : ℕ, p.Prime ∧ 2 ≤ e ∧ r = p^e
  · obtain ⟨p, e, hp, he, heq⟩ := hpower
    exact (prime_power_witness_iff heq hr hp he).mpr
      (h1 r p e hr hprime hp he heq hfirst hsecond hpell)
  · exact h2 r hr hprime hpower hfirst hsecond hpell

end OMA.R_Erdos686_erdos_686_variants_square_R1_H2_R1_H2_R1_H2_R1_H2_R1
