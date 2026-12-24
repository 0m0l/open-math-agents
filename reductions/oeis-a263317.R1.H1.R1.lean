import OMAReductions.R_oeis_a263317_R1

-- Reduction oeis-a263317.R1.H1.R1 of the positive-square injectivity step.
-- Credit: @kimihiro64

open scoped BigOperators

namespace OMA.R_oeis_a263317_R1_H1_R1

private def sig := ArithmeticFunction.sigma 1

private theorem local_sum_odd (p e : ℕ) : Odd (∑ a ∈ Finset.range (2*e+1), p^a) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [show 2*(e+1)+1 = (2*e+1)+1+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
    rcases Nat.even_or_odd p with hp | hp
    · exact (ih.add_even (hp.pow_of_ne_zero (by omega))).add_even (hp.pow_of_ne_zero (by omega))
    · rw [add_assoc]
      exact ih.add_even (hp.pow.add_odd hp.pow)

private theorem sig_sq_odd {n : ℕ} (hn : n ≠ 0) : Odd (sig (n^2)) := by
  unfold sig
  rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero 2 hn)]
  let f := fun p : ℕ => ∑ j ∈ Finset.range ((n^2).factorization p + 1), p^(j*1)
  have hf (p : ℕ) : Odd (f p) := by
    simpa only [f, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, mul_one] using
      local_sum_odd p (n.factorization p)
  change Odd (∏ p ∈ (n^2).primeFactors, f p)
  classical
  generalize (n^2).primeFactors = S
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    rw [Finset.prod_insert hp]
    exact (hf p).mul ih

private theorem sig_coprime_mul {a b : ℕ} (h : Nat.Coprime a b) :
    sig (a*b) = sig a * sig b := ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h

private theorem sig_strict_mul {a c : ℕ} (ha : 0 < a) (hc : 1 < c) :
    c * sig a < sig (c*a) := by
  let f : ℕ ↪ ℕ := ⟨fun d => c*d, fun x y h => Nat.eq_of_mul_eq_mul_left (by omega) h⟩
  let D := a.divisors.map f
  have hone : 1 ∉ D := by
    rintro h
    obtain ⟨d,hd,he⟩ := Finset.mem_map.mp h
    have hd0 := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 ha
    change c*d = 1 at he
    nlinarith
  have hs : insert 1 D ⊆ (c*a).divisors := by
    intro d hd
    have hca : c*a ≠ 0 := Nat.mul_ne_zero (by omega) ha.ne'
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact Nat.mem_divisors.mpr ⟨one_dvd _,hca⟩
    · obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hd
      obtain ⟨k,hk⟩ := (Nat.mem_divisors.mp he).1
      exact Nat.mem_divisors.mpr ⟨⟨k, by change c*a = c*e*k; rw [hk]; ring⟩, hca⟩
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => d) hs
    (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_insert hone, show (∑ d ∈ D, d) = c * sig a by
    rw [show D = a.divisors.map f from rfl, Finset.sum_map]
    change (∑ d ∈ a.divisors, c*d) = c*sig a
    rw [sig, ArithmeticFunction.sigma_one_apply, Finset.mul_sum]] at h
  change c*sig a < ArithmeticFunction.sigma 1 (c*a)
  rw [ArithmeticFunction.sigma_one_apply]
  omega

private theorem compare {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (he : sig x*y = sig y*x) (hd : x ∣ y) : x = y := by
  obtain ⟨c,rfl⟩ := hd
  by_cases hc : c = 1
  · simp [hc]
  · have hc' : 1 < c := by
      have : c ≠ 0 := by intro hz; simp [hz] at hy
      omega
    have hs := sig_strict_mul hx hc'
    rw [Nat.mul_comm c x] at hs
    have heq : x*(c*sig x) = x*sig (x*c) := by
      calc x*(c*sig x) = sig x*(x*c) := by ring
           _ = sig (x*c)*x := he
           _ = _ := Nat.mul_comm _ _
    have := Nat.eq_of_mul_eq_mul_left hx heq
    omega

private theorem same_twos {a b u v : ℕ} (hu : Odd u) (hv : Odd v)
    (he : sig ((2^a*u)^2)*(2^b*v)^2 = sig ((2^b*v)^2)*(2^a*u)^2) :
    a = b := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hu0 : u ≠ 0 := by obtain ⟨k,hk⟩ := hu; omega
  have hv0 : v ≠ 0 := by obtain ⟨k,hk⟩ := hv; omega
  have hU := Nat.mul_ne_zero (pow_ne_zero a (by decide : 2 ≠ 0)) hu0
  have hV := Nat.mul_ne_zero (pow_ne_zero b (by decide : 2 ≠ 0)) hv0
  have vos (n : ℕ) (hn : Odd n) : padicValNat 2 n = 0 :=
    padicValNat.eq_zero_of_not_dvd (fun h => (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr h))
  have hsu : sig ((2^a*u)^2) ≠ 0 := ArithmeticFunction.sigma_pos _ _ (pow_ne_zero 2 hU) |>.ne'
  have hsv : sig ((2^b*v)^2) ≠ 0 := ArithmeticFunction.sigma_pos _ _ (pow_ne_zero 2 hV) |>.ne'
  have h := congrArg (padicValNat 2) he
  rw [padicValNat.mul hsu (pow_ne_zero 2 hV), padicValNat.mul hsv (pow_ne_zero 2 hU),
    vos _ (sig_sq_odd hU), vos _ (sig_sq_odd hV), padicValNat.pow, padicValNat.pow,
    padicValNat.mul (pow_ne_zero b (by decide : 2 ≠ 0)) hv0,
    padicValNat.mul (pow_ne_zero a (by decide : 2 ≠ 0)) hu0,
    padicValNat.pow, padicValNat.pow, vos _ hv, vos _ hu, padicValNat.self (by decide : 1 < 2)] at h
  omega

private theorem strip_twos {a u v : ℕ} (hu : Odd u) (hv : Odd v)
    (he : sig ((2^a*u)^2)*(2^a*v)^2 = sig ((2^a*v)^2)*(2^a*u)^2) :
    sig (u^2)*v^2 = sig (v^2)*u^2 := by
  have cu := ((Nat.coprime_two_left.mpr hu).pow_left a).pow 2 2
  have cv := ((Nat.coprime_two_left.mpr hv).pow_left a).pow 2 2
  rw [mul_pow, mul_pow, sig_coprime_mul cu, sig_coprime_mul cv] at he
  have hpos : 0 < sig ((2^a)^2) * (2^a)^2 :=
    Nat.mul_pos (ArithmeticFunction.sigma_pos _ _ (by positivity)) (by positivity)
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc _ = (sig ((2^a)^2)*sig (u^2))*((2^a)^2*v^2) := by ring
       _ = (sig ((2^a)^2)*sig (v^2))*((2^a)^2*u^2) := he
       _ = _ := by ring

private theorem collision {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (he : sig (u^2)*v^2 = sig (v^2)*u^2) (hne : u ≠ v) :
    ¬u^2 ∣ v^2 ∧ ¬v^2 ∣ u^2 ∧
    ¬Nat.Coprime (u^2) (sig (u^2)) ∧ ¬Nat.Coprime (v^2) (sig (v^2)) := by
  have hu2 : 0 < u^2 := by positivity
  have hv2 : 0 < v^2 := by positivity
  have hs : u^2 ≠ v^2 := by intro h; apply hne; nlinarith
  have huv : ¬u^2 ∣ v^2 := fun d => hs (compare hu2 hv2 he d)
  have hvu : ¬v^2 ∣ u^2 := fun d => hs (compare hv2 hu2 he.symm d).symm
  refine ⟨huv,hvu,?_,?_⟩
  · intro hc
    apply huv (hc.dvd_of_dvd_mul_left ?_)
    rw [he]
    exact dvd_mul_left _ _
  · intro hc
    apply hvu (hc.dvd_of_dvd_mul_left ?_)
    rw [← he]
    exact dvd_mul_left _ _

/-- Coprime odd roots must have equal odd integer abundancy at least three. -/
def H1 : Prop := ∀ u v K : ℕ, Odd u → Odd v → Nat.Coprime u v → Odd K → 3 ≤ K →
    ¬u^2 ∣ v^2 → ¬v^2 ∣ u^2 →
    ¬Nat.Coprime (u^2) (∑ d ∈ (u^2).divisors, d) →
    ¬Nat.Coprime (v^2) (∑ d ∈ (v^2).divisors, d) →
    (∑ d ∈ (u^2).divisors,d) = K*u^2 → (∑ d ∈ (v^2).divisors,d) = K*v^2 → u = v

/-- Odd roots with a common factor and the same necessary cancellation in both fractions. -/
def H2 : Prop := ∀ u v : ℕ, Odd u → Odd v → ¬Nat.Coprime u v →
    ¬u^2 ∣ v^2 → ¬v^2 ∣ u^2 →
    ¬Nat.Coprime (u^2) (∑ d ∈ (u^2).divisors, d) →
    ¬Nat.Coprime (v^2) (∑ d ∈ (v^2).divisors, d) →
    (∑ d ∈ (u^2).divisors,d)*v^2 = (∑ d ∈ (v^2).divisors,d)*u^2 → u = v

theorem main : H1 → H2 → OMA.R_oeis_a263317_R1.H1 := by
  intro h1 h2 x y hx hy he
  obtain ⟨a,u,hu,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hx.ne'
  obtain ⟨b,v,hv,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hy.ne'
  simp only [← ArithmeticFunction.sigma_one_apply] at he
  change sig ((2^a*u)^2)*(2^b*v)^2 = sig ((2^b*v)^2)*(2^a*u)^2 at he
  have hab := same_twos hu hv he
  subst b
  have hs := strip_twos hu hv he
  by_cases hn : u = v
  · rw [hn]
  have hu' : 0 < u := by obtain ⟨t,ht⟩ := hu; omega
  have hv' : 0 < v := by obtain ⟨t,ht⟩ := hv; omega
  obtain ⟨hD₁,hD₂,hC₁,hC₂⟩ := collision hu' hv' hs hn
  by_cases hc : Nat.Coprime u v
  · have hsq := hc.pow 2 2
    have hdiv : u^2 ∣ sig (u^2) := by
      apply hsq.dvd_of_dvd_mul_right
      rw [hs]
      exact dvd_mul_left _ _
    obtain ⟨K, hK⟩ := hdiv
    have hKu : sig (u^2) = K*u^2 := hK.trans (Nat.mul_comm _ _)
    have hKv : sig (v^2) = K*v^2 := by
      apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < u^2)
      calc u^2*sig (v^2) = sig (u^2)*v^2 := by rw [Nat.mul_comm (u^2),hs]
           _ = _ := by rw [hKu]; ring
    have hKo : Odd K := (Nat.odd_mul.mp (hKu ▸ sig_sq_odd hu'.ne')).1
    have hu1 : 1 < u^2 := by
      by_contra! hh
      have hpos : 0 < u^2 := by positivity
      have heq : u^2 = 1 := by omega
      apply hD₁
      rw [heq]
      exact one_dvd _
    have hgt := sig_strict_mul (a:=1) (c:=u^2) (by decide) hu1
    simp [sig, ArithmeticFunction.sigma_one] at hgt
    change u^2 < sig (u^2) at hgt
    have hK3 : 3 ≤ K := by
      have hn1 : K ≠ 1 := by intro e; rw [hKu,e,one_mul] at hgt; omega
      obtain ⟨t,ht⟩ := hKo
      omega
    simp only [sig, ArithmeticFunction.sigma_one_apply] at hC₁ hC₂ hKu hKv
    exact (hn (h1 u v K hu hv hc hKo hK3 hD₁ hD₂ hC₁ hC₂ hKu hKv)).elim
  · simp only [sig, ArithmeticFunction.sigma_one_apply] at hC₁ hC₂ hs
    exact (hn (h2 u v hu hv hc hD₁ hD₂ hC₁ hC₂ hs)).elim

end OMA.R_oeis_a263317_R1_H1_R1

