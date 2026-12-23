import OMAReductions.R_SternPrime_stern_primes_finite_R2

/-!
## Proper prime powers in the Goldbach–Stern count

Separate the squares, then group all remaining prime powers by
their base. Even counting every exponent at a given base, the
total weight at that base is at most log q.
-/

open ArithmeticFunction Finset Filter Real

namespace SternWeights

/-- Distinct positive solutions are impossible. The prime divides
the product of the sum and difference of the two cross products.
The norm identity bounds both factors strictly below the prime. -/
theorem square_unique {q : ℕ} (hq : q.Prime) {x y u v : ℤ}
    (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v)
    (e : x^2 + 2*y^2 = q) (f : u^2 + 2*v^2 = q) : y = v := by
  have hp : 0 < (q:ℤ) := by exact_mod_cast hq.pos
  have h : (x*v-y*u)*(x*v+y*u) = (q:ℤ)*(v^2-y^2) := by
    linear_combination v^2*e - y^2*f
  have norm : (x*u-2*y*v)^2+2*(x*v+y*u)^2 = (q:ℤ)^2 := by
    calc
      _ = (x^2+2*y^2)*(u^2+2*v^2) := by ring
      _ = _ := by rw [e,f]; ring
  have hs : x*v+y*u < (q:ℤ) := by
    nlinarith only [norm,sq_nonneg (x*u-2*y*v),hp]
  have hprod : (q:ℤ) ∣ (x*v-y*u)*(x*v+y*u) := ⟨_,h⟩
  have hm := ((Nat.prime_iff_prime_int.mp hq).dvd_mul.mp hprod).resolve_right
    (fun hd => (by positivity : 0 < x*v+y*u).ne'
      (Int.eq_zero_of_dvd_of_nonneg_of_lt (by positivity) hs hd))
  have hz : x*v-y*u = 0 := by
    have hh : (x*v-y*u).natAbs < (q:ℤ).natAbs := by
      have h₁ := mul_pos hx hv
      have h₂ := mul_pos hy hu
      omega
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hm hh
  rw [hz,zero_mul,eq_comm] at h
  have he := (mul_eq_zero.mp h).resolve_left hp.ne'
  nlinarith only [he,hv,hy]


/-- Each exponent of p occurs at most once. Counting all of them still
only costs Real.log q, independently of the size of p. -/
theorem one_base {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (T : Finset ℕ)
    (ht : ∀ b ∈ T, ∃ k : ℕ, 0 < k ∧ p^k + 2*b^2 = q) :
    ∑ b ∈ T, vonMangoldt (q - 2*b^2) ≤ Real.log q := by
  let k (b : ℕ) := Nat.log p (q - 2*b^2)
  have he (b) (hb : b ∈ T) : 0 < k b ∧ p^(k b) + 2*b^2 = q := by
    obtain ⟨j,hj,h⟩ := ht b hb
    have e : q - 2*b^2 = p^j := by omega
    unfold k
    rw [e,Nat.log_pow hp.one_lt]
    exact ⟨hj,h⟩
  have hc : T.card ≤ (Icc 1 (Nat.log p q)).card := by
    apply card_le_card_of_injOn k
    · intro b hb
      obtain ⟨h,h'⟩ := he b hb
      exact mem_Icc.mpr ⟨h,Nat.le_log_of_pow_le hp.one_lt (by omega)⟩
    · intro b hb c hc eq
      have h := (he b hb).2
      have h' := (he c hc).2
      rw [eq] at h
      exact Nat.pow_left_injective (by decide : 2 ≠ 0) (a₁ := b) (a₂ := c) (by
        change b^2 = c^2
        omega)
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  have pp : (0:ℝ) < p := by exact_mod_cast hp.pos
  have ll : 0 ≤ Real.log p := log_nonneg (by exact_mod_cast hp.one_lt.le)
  calc
    _ ≤ T.card • Real.log p := by
      apply sum_le_card_nsmul
      intro b hb
      obtain ⟨j,hj,h⟩ := ht b hb
      rw [show q - 2*b^2 = p^j by omega, vonMangoldt_apply_pow hj.ne',
        vonMangoldt_apply_prime hp]
    _ ≤ (Nat.log p q:ℝ) * Real.log p := by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) ll
    _ ≤ Real.log q := by
      rw [← log_pow]
      exact log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self p hq.ne_zero)


/-- At most one base can exceed the cube root: it has to occur
with exponent two, hence gives the unique square representation. -/
theorem bases {q : ℕ} (hq : q.Prime) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ ∃ k b : ℕ, 2 ≤ k ∧ 0 < b ∧ p^k + 2*b^2 = q) :
    (P.card : ℝ) ≤ (q:ℝ)^(1/3:ℝ) + 1 := by
  let R := (q:ℝ)^(1/3:ℝ)
  let A := P.filter fun p => p^3 ≤ q
  let B := P.filter fun p => ¬ p^3 ≤ q
  have ha : A ⊆ Icc 1 ⌊R⌋₊ := by
    intro p h
    obtain ⟨hP,h₃⟩ := mem_filter.mp h
    apply mem_Icc.mpr
    refine ⟨(hp p hP).1.pos,Nat.le_floor ?_⟩
    have H := Real.rpow_le_rpow (by positivity : 0 ≤ (p:ℝ)^3)
      (by exact_mod_cast h₃ : (p:ℝ)^3 ≤ (q:ℝ)) (by positivity : (0:ℝ) ≤ (↑(3:ℕ):ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (by positivity) (by decide : 3 ≠ 0)] at H
    simpa [R,one_div] using H
  have large (p) (h : p ∈ B) : ∃ b : ℕ, 0 < p ∧ 0 < b ∧ p^2 + 2*b^2 = q := by
    obtain ⟨hP,h₃⟩ := mem_filter.mp h
    obtain ⟨pr,k,b,hk,hb,eq⟩ := hp p hP
    have k2 : k = 2 := by
      by_contra hn
      have := Nat.pow_le_pow_right pr.one_lt.le (by omega : 3 ≤ k)
      omega
    exact ⟨b,pr.pos,hb,k2 ▸ eq⟩
  have hb : B.card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp' r hr
    obtain ⟨b,pp,bp,e⟩ := large p hp'
    obtain ⟨c,rp,cp,f⟩ := large r hr
    have bc : (b:ℤ) = c := square_unique hq (x:=p) (u:=r)
      (by exact_mod_cast pp) (by exact_mod_cast bp) (by exact_mod_cast rp)
      (by exact_mod_cast cp) (by exact_mod_cast e) (by exact_mod_cast f)
    have hbc : b = c := by exact_mod_cast bc
    subst c
    have eq : p^2 = r^2 := by omega
    exact Nat.pow_left_injective (by decide : 2 ≠ 0) eq
  have hac := card_le_card ha
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hac
  have hcard : A.card + B.card = P.card := card_filter_add_card_filter_not (fun p => p^3 ≤ q)
  have bound : P.card ≤ ⌊R⌋₊ + 1 := by omega
  calc
    _ ≤ (⌊R⌋₊:ℝ)+1 := by exact_mod_cast bound
    _ ≤ R + 1 := add_le_add_left (Nat.floor_le (by unfold R; positivity)) _


theorem compare_growth :
    ∀ᶠ x : ℝ in atTop, (x^(1/3:ℝ)+1) * Real.log x < √x / Real.log x := by
  have sm := (isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ) < 1/6 by norm_num)).bound
    (show (0:ℝ) < 1/4 by norm_num)
  filter_upwards [sm,eventually_gt_atTop 1] with x hx h1
  have h0 : 0 < x := by linarith
  have lpos : 0 < Real.log x := Real.log_pos h1
  change ‖Real.log x ^ (2:ℝ)‖ ≤ 1/4 * ‖x^(1/6:ℝ)‖ at hx
  rw [Real.rpow_two,Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg
    (Real.rpow_nonneg h0.le _)] at hx
  have hc : 1 ≤ x^(1/3:ℝ) := one_le_rpow h1.le (by norm_num)
  apply (lt_div_iff₀ lpos).mpr
  calc
    _ = (x^(1/3:ℝ)+1) * Real.log x ^ 2 := by ring
    _ ≤ (2*x^(1/3:ℝ)) * (1/4*x^(1/6:ℝ)) := by
      exact mul_le_mul (by linarith) hx (sq_nonneg _) (by positivity)
    _ = √x / 2 := by
      rw [Real.sqrt_eq_rpow,show (1/2:ℝ) = 1/3 + 1/6 by norm_num,rpow_add h0]
      ring
    _ < √x := by exact half_lt_self (by positivity)

end SternWeights

open SternWeights in
theorem OMA.solution : OMA.R_SternPrime_stern_primes_finite_R2.H2 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually compare_growth] with q hq'
  intro hq
  let S := (Icc 1 q).filter fun b => 2*b^2 < q ∧ ¬ (q-2*b^2).Prime
  let n (b : ℕ) := q - 2*b^2
  let w (b : ℕ) := vonMangoldt (n b)
  let T := S.filter fun b => IsPrimePow (n b)
  let g (b : ℕ) := (n b).minFac
  let P := T.image g
  have rep (b) (h : b ∈ T) :
      (g b).Prime ∧ 0 < b ∧ ∃ k : ℕ, 2 ≤ k ∧ g b ^ k + 2*b^2 = q := by
    obtain ⟨hb,hpow⟩ := mem_filter.mp h
    obtain ⟨hi,hlt,hnp⟩ := mem_filter.mp hb
    obtain ⟨p,k,hp,hk,eq⟩ := (isPrimePow_nat_iff _).mp hpow
    have hg : g b = p := by unfold g; rw [← eq,hp.pow_minFac hk.ne']
    have hk' : k ≠ 1 := by
      intro one
      rw [one,pow_one] at eq
      exact hnp (show (n b).Prime from eq ▸ hp)
    rw [hg]
    refine ⟨hp,(mem_Icc.mp hi).1,k,by omega,?_⟩
    rw [eq]
    exact Nat.sub_add_cancel hlt.le
  have props : ∀ p ∈ P, p.Prime ∧ ∃ k b : ℕ, 2 ≤ k ∧ 0 < b ∧ p^k + 2*b^2 = q := by
    intro p hp
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hp
    obtain ⟨h,hpos,k,hk,e⟩ := rep b hb
    exact ⟨h,k,b,hk,hpos,e⟩
  have hm : ∀ b ∈ T, g b ∈ P := fun _ h => mem_image_of_mem _ h
  have hp : (1:ℝ) ≤ q := by exact_mod_cast hq.one_lt.le
  change ∑ b ∈ S, w b < √(q:ℝ) / Real.log q
  calc
    _ = ∑ b ∈ T, w b := (sum_filter_of_ne
      (fun _ _ h => vonMangoldt_ne_zero_iff.mp h)).symm
    _ = ∑ p ∈ P, ∑ b ∈ T with g b = p, w b := (sum_fiberwise_of_maps_to hm w).symm
    _ ≤ P.card • Real.log q := by
      apply sum_le_card_nsmul
      intro p hp'
      apply one_base hq (props p hp').1
      intro b hb
      obtain ⟨hb',rfl⟩ := mem_filter.mp hb
      obtain ⟨_,_,k,hk,e⟩ := rep b hb'
      exact ⟨k,by omega,e⟩
    _ ≤ ((q:ℝ)^(1/3:ℝ)+1) * Real.log q := by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (bases hq P props) (Real.log_nonneg hp)
    _ < _ := hq'
