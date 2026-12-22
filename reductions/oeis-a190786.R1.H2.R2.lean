import OMAReductions.R_oeis_a190786_R1

-- Reduction oeis-a190786.R1.H2.R2 of step oeis-a190786.R1.H2
-- Credit: @para1lel

namespace OMA.R_oeis_a190786_R1_H2_R2

open Finset ArithmeticFunction

/-- Exclude the case where the unique prime supplying the factor 3 has exponent 2 modulo 36. -/
def H1 : Prop := ∀ m n p : ℕ, Odd m → 2*m=n+1 → (∀ q, Even (n.factorization q)) →
    ¬ IsPrimePow n → p ∈ n.primeFactors → p%12=1 → n.factorization p%36=2 →
    (∀ q ∈ n.primeFactors, q%3=1 → 3 ∣ n.factorization q+1 → q=p) → sigma 1 n ≠ 3*m

/-- Exclude the case where the unique prime supplying the factor 3 has exponent 14 modulo 36. -/
def H2 : Prop := ∀ m n p : ℕ, Odd m → 2*m=n+1 → (∀ q, Even (n.factorization q)) →
    ¬ IsPrimePow n → p ∈ n.primeFactors → p%12=1 → n.factorization p%36=14 →
    (∀ q ∈ n.primeFactors, q%3=1 → 3 ∣ n.factorization q+1 → q=p) → sigma 1 n ≠ 3*m

theorem square_of_even_support {n : ℕ} (hn : n ≠ 0) (h : ∀ p, Even (n.factorization p)) :
    ∃ r : ℕ, n = r ^ 2 := by
  refine ⟨∏ p ∈ n.factorization.support, p ^ (n.factorization p / 2), ?_⟩
  rw [← Finset.prod_pow]
  calc
    n = ∏ p ∈ n.factorization.support, p ^ n.factorization p := (Nat.prod_factorization_pow_eq_self hn).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro p _
      rw [← pow_mul]
      obtain ⟨k,hk⟩ := h p
      congr 1; omega

theorem sigma_square_three {m n : ℕ} (heq : 2*m=n+1) (hn : n ≠ 0)
    (h : ∀ p, Even (n.factorization p)) (hσ : sigma 1 n=3*m) :
    3 ∣ sigma 1 n ∧ ¬ 9 ∣ sigma 1 n := by
  obtain ⟨r,hr⟩ := square_of_even_support hn h
  have hres : r^2%3=0 ∨ r^2%3=1 := by
    rw [Nat.pow_mod]
    have ht := Nat.mod_lt r (by decide : 0<3)
    interval_cases r%3 <;> decide
  rw [hσ]
  constructor
  · exact dvd_mul_right _ _
  · rintro ⟨k,hk⟩
    omega

private theorem geom_sum_mul_eq_zero {R : Type*} [Semiring R] (a : R) (d : ℕ)
    (h : (∑ i ∈ Finset.range d, a ^ i) = 0) (k : ℕ) :
    (∑ i ∈ Finset.range (k * d), a ^ i) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih]
      simp_rw [pow_add, ← Finset.mul_sum, h, mul_zero, add_zero]

theorem three_dvd_geom_sum_iff (p e : ℕ) (he : Even e) :
    3 ∣ (∑ i ∈ Finset.range (e + 1), p ^ i) ↔ p % 3 = 1 ∧ 3 ∣ e + 1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  have hp : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases hp with hp | hp | hp
  · rw [← ZMod.natCast_mod p 3, hp]
    simp [Finset.sum_range_succ', zero_pow]
  · rw [← ZMod.natCast_mod p 3, hp]
    simpa [Nat.cast_add] using (ZMod.natCast_eq_zero_iff (e + 1) 3)
  · have ha : (p : ZMod 3) = 2 := by rw [← ZMod.natCast_mod p 3, hp]; rfl
    rw [ha, hp]
    obtain ⟨k, rfl⟩ := he
    rw [← Nat.mul_two k, Finset.sum_range_succ]
    have hpair : (∑ i ∈ Finset.range 2, (2 : ZMod 3) ^ i) = 0 := by decide
    have hsquare : (2 : ZMod 3) ^ 2 = 1 := by decide
    have hlast : (2 : ZMod 3) ^ (k * 2) = 1 := by
      rw [Nat.mul_comm k 2, pow_mul, hsquare, one_pow]
    rw [geom_sum_mul_eq_zero 2 2 hpair k, hlast]
    simp

theorem nine_dvd_geom_sum (p e : ℕ) (hp : p % 3 = 1) (he : 9 ∣ e + 1) :
    9 ∣ (∑ i ∈ Finset.range (e + 1), p ^ i) := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  obtain ⟨k, hk⟩ := he
  rw [hk, Nat.mul_comm 9 k]
  apply geom_sum_mul_eq_zero
  have hmod : p % 9 % 3 = 1 := by
    rw [Nat.mod_mod_of_dvd p (by decide : 3 ∣ 9), hp]
  have hp9 : p % 9 = 1 ∨ p % 9 = 4 ∨ p % 9 = 7 := by omega
  rw [← ZMod.natCast_mod p 9]
  rcases hp9 with h | h | h <;> rw [h] <;> decide

theorem prod_dvd_three_not_dvd_nine {α : Type*} (s : Finset α) (f : α → ℕ)
    (h₃ : 3 ∣ ∏ x ∈ s, f x) (h₉ : ¬ 9 ∣ ∏ x ∈ s, f x) :
    (∃! x, x ∈ s ∧ 3 ∣ f x) ∧ (∀ x ∈ s, ¬ 9 ∣ f x) := by
  classical
  have hp : Prime (3 : ℕ) := Nat.prime_three.prime
  obtain ⟨x, hx, hfx⟩ := (hp.dvd_finsetProd_iff f).mp h₃
  refine ⟨⟨x, ⟨hx, hfx⟩, ?_⟩, ?_⟩
  · rintro y ⟨hy, hfy⟩
    by_contra hne
    have hy' : y ∈ s.erase x := Finset.mem_erase.mpr ⟨hne, hy⟩
    have hrest : 3 ∣ ∏ z ∈ s.erase x, f z :=
      hfy.trans (Finset.dvd_prod_of_mem f hy')
    apply h₉
    rw [← Finset.mul_prod_erase s f hx]
    exact mul_dvd_mul hfx hrest
  · intro y hy hfy
    exact h₉ (hfy.trans (Finset.dvd_prod_of_mem f hy))

private theorem sqmod4 (x : ℕ) : x^2 % 4 = 0 ∨ x^2 % 4 = 1 := by
  rw [Nat.pow_mod]
  have := Nat.mod_lt x (by decide : 0<4)
  interval_cases x%4 <;> decide

private theorem divisor_square_plus_one {r d : ℕ} (h : d ∣ r^2+1) : d%4 ≠ 3 := by
  have hneg : IsSquare (-1 : ZMod (r^2+1)) :=
    ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime (x:=r) (y:=1) (by simp) (by simp)
  obtain ⟨a,b,hab⟩ := Nat.eq_sq_add_sq_of_isSquare_mod_neg_one (ZMod.isSquare_neg_one_of_dvd h hneg)
  rw [hab,Nat.add_mod]
  rcases sqmod4 a with ha|ha <;> rcases sqmod4 b with hb|hb <;> rw [ha,hb] <;> decide

theorem exceptional_geom_mod_four {m r f : ℕ} (hm : Odd m) (hr : 2*m=r^2+1)
    (hf : f ∣ 3*m) (h3 : 3 ∣ f) : f%4=3 := by
  obtain ⟨d,rfl⟩ := h3
  have hd : d ∣ m := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) hf
  have hodd := Odd.of_dvd_nat hm hd
  have hdiv : d ∣ r^2+1 := hr ▸ dvd_mul_of_dvd_right hd 2
  have hres := divisor_square_plus_one hdiv
  obtain ⟨a,ha⟩ := hodd
  omega

private theorem geom_mod4 (p e : ℕ) (hp : Odd p) (he : Even e) :
    (∑ i ∈ range (e+1), p^i) % 4 = if p%4=1 then (e+1)%4 else 1 := by
  obtain ⟨t,ht⟩ := he
  rw [ht]
  have hpair (t : ℕ) : (∑ i ∈ range (t+t+1), (p : ZMod 4)^i) =
      if p%4=1 then (↑(t+t+1) : ZMod 4) else 1 := by
    by_cases h : p%4=1
    · have h1 : (p : ZMod 4) = 1 := by rw [← ZMod.natCast_mod p 4,h]; rfl
      simp [h,h1]
    · have h3 : p%4=3 := by obtain ⟨a,ha⟩ := hp; omega
      have hp' : (p : ZMod 4) = -1 := by rw [← ZMod.natCast_mod p 4,h3]; decide
      simp only [h,if_false,hp']
      induction t with
      | zero => simp
      | succ t ih =>
        rw [show t+1+(t+1)+1=(t+t+1)+1+1 by omega, sum_range_succ, sum_range_succ, ih, pow_succ (-1 : ZMod 4) (t+t+1)]
        ring
  have hc : (↑(∑ i ∈ range (t+t+1), p^i) : ZMod 4) =
      ↑(if p%4=1 then t+t+1 else 1) := by
    rw [Nat.cast_sum]
    simp only [Nat.cast_pow, hpair]
    split_ifs <;> simp
  have hv := congrArg ZMod.val hc
  simp only [ZMod.val_natCast] at hv
  split_ifs at hv ⊢ <;> exact hv

theorem exceptional_exponents {p e : ℕ} (hp : Odd p) (he : Even e)
    (h : (∑ i ∈ range (e+1), p^i)%4=3) : p%4=1 ∧ e%4=2 := by
  rw [geom_mod4 p e hp he] at h
  split_ifs at h with h1 <;> omega

theorem exceptional_prime {n m : ℕ} (hm : Odd m) (hn : n ≠ 0) (hr : 2*m=n+1)
    (he : ∀ p, Even (n.factorization p)) (hs : sigma 1 n=3*m) :
    (∃! p, p ∈ n.primeFactors ∧ p%3=1 ∧ 3 ∣ n.factorization p+1) ∧
    ∀ p ∈ n.primeFactors, p%3=1 → 3 ∣ n.factorization p+1 →
      p%12=1 ∧ n.factorization p%12=2 ∧ ¬9 ∣ n.factorization p+1 := by
  let f (p : ℕ) := ∑ i ∈ range (n.factorization p+1), p^i
  have prod : sigma 1 n = ∏ p ∈ n.primeFactors, f p := by
    simpa only [Nat.mul_one] using sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k:=1) hn
  obtain ⟨h3,h9⟩ := sigma_square_three hr hn he hs
  rw [prod] at h3 h9
  obtain ⟨hu, hall⟩ := prod_dvd_three_not_dvd_nine _ _ h3 h9
  have iff3 (p : ℕ) : 3 ∣ f p ↔ p%3=1 ∧ 3 ∣ n.factorization p+1 := three_dvd_geom_sum_iff _ _ (he p)
  constructor
  · simpa only [iff3, and_assoc] using hu
  intro p hp hp3 he3
  have hf : f p ∣ 3*m := hs ▸ prod.symm ▸ dvd_prod_of_mem f hp
  obtain ⟨r,hrs⟩ := square_of_even_support hn he
  have h4 := exceptional_geom_mod_four hm (hrs ▸ hr) hf ((iff3 p).mpr ⟨hp3,he3⟩)
  have ho : Odd n := ⟨m-1,by omega⟩
  obtain ⟨hp4,he4⟩ := exceptional_exponents (Odd.of_dvd_nat ho (Nat.mem_primeFactors.mp hp).2.1) (he p) h4
  exact ⟨by omega,by omega,fun h => hall p hp (nine_dvd_geom_sum _ _ hp3 h)⟩

theorem main : H1 → H2 → OMA.R_oeis_a190786_R1.H2 := by
  intro h₁ h₂ m hm ho he hpow hs
  let n := 2*m-1
  have hn : n ≠ 0 := by dsimp [n]; omega
  have hrel : 2*m=n+1 := by dsimp [n]; omega
  obtain ⟨⟨p,⟨hp,hp3,hdiv⟩,huniq⟩,hrest⟩ := exceptional_prime ho hn hrel he hs
  obtain ⟨hp12,he12,he9⟩ := hrest p hp hp3 hdiv
  have hu (q : ℕ) (hq : q ∈ n.primeFactors) (hq3 : q%3=1) (heq : 3 ∣ n.factorization q+1) : q=p :=
    huniq q ⟨hq,hq3,heq⟩
  have hcases : n.factorization p%36=2 ∨ n.factorization p%36=14 := by omega
  rcases hcases with h|h
  · exact h₁ m n p ho hrel he hpow hp hp12 h hu hs
  · exact h₂ m n p ho hrel he hpow hp hp12 h hu hs

end OMA.R_oeis_a190786_R1_H2_R2
