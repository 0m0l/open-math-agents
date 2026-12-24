import OMAReductions.R_oeis_a376337_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
Four-prime case of @TheBeems' reduction #231719. The Euler-product argument
is generalized from our #267400 for A377142. It needs only an odd base ≥11.
The bound forces u=3, excluded by a prime divisor of Φ₂₄(p).
-/

namespace FourFactors
open Finset
theorem euler_tangent (p g : ℝ) (hp : 1 < p) (hg : 1 < g) :
    Real.log (p / g) ≤ (p - 1) * Real.log (((p - 1) / p) / ((g - 1) / g)) := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hg₀ : 0 < g := zero_lt_one.trans hg
  have hp₁ : 0 < p - 1 := sub_pos.mpr hp
  have hg₁ : 0 < g - 1 := sub_pos.mpr hg
  calc
    Real.log (p / g) ≤ p / g - 1 := Real.log_le_sub_one_of_pos (by positivity)
    _ = (p - 1) * (1 - (((p - 1) / p) / ((g - 1) / g))⁻¹) := by
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos (by positivity)) hp₁.le


/-- A first crossing below the model Euler ratio is impossible. The tangent
inequality would also make the product smaller, contradicting the integer gap. -/
theorem extend_euler (a b x y p g : ℕ) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x)
    (hy : 0 < y) (hp : 1 < p) (hg : 1 < g)
    (hi : Real.log ((a : ℝ) / x) ≤ (p - 1 : ℝ) * Real.log (((b : ℝ) / a) / (y / (x : ℝ))))
    (hd : a * p + 2 ≤ b * (p-1)) (he : x * g + 2 = y * (g-1)) :
    a * p * (y * (g-1)) ≤ b * (p-1) * (x * g) ∧
    ∀ z : ℕ, p ≤ z → Real.log (((a * p : ℕ) : ℝ) / (x * g : ℕ)) ≤
      (z - 1 : ℝ) * Real.log ((((b * (p-1) : ℕ) : ℝ) / (a * p : ℕ)) /
        (((y * (g-1) : ℕ) : ℝ) / (x * g : ℕ))) := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp
  have hg' : 1 < (g : ℝ) := by exact_mod_cast hg
  have hp1 : 0 < (p : ℝ) - 1 := by linarith
  have hg1 : 0 < (g : ℝ) - 1 := by linarith
  have hlog := add_le_add hi (euler_tangent p g hp' hg')
  rw [← mul_add, ← Real.log_mul (by positivity) (by positivity),
    ← Real.log_mul (by positivity) (by positivity)] at hlog
  rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, div_mul_div_comm] at hlog
  generalize hA : a * p = A, hB : b * (p-1) = B, hX : x * g = X, hY : y * (g-1) = Y at *
  have hl : Real.log ((A : ℝ) / X) ≤ (p - 1 : ℝ) * Real.log (((B : ℝ) / A) / (Y / (X : ℝ))) := by
    rw [← hA, ← hB, ← hX, ← hY]
    push_cast [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : 1 ≤ g)]
    exact hlog
  have hA0 : 0 < A := hA ▸ Nat.mul_pos ha (by omega)
  have hX0 : 0 < X := hX ▸ Nat.mul_pos hx (by omega)
  have hB0 : 0 < B := by omega
  have hY0 : 0 < Y := by omega
  have ratio : A * Y ≤ B * X := by
    by_contra! h
    have hs : X < A := by
      rw [← he] at h
      nlinarith [Nat.mul_le_mul_right X hd]
    have hn : ((B : ℝ) / A) / (Y / (X : ℝ)) < 1 := by
      rw [div_lt_one (by positivity), div_lt_div_iff₀ (by positivity) (by positivity), mul_comm (Y : ℝ)]
      exact_mod_cast h
    exact (not_lt_of_ge (Real.log_nonneg ((one_le_div (by positivity)).mpr
      (by exact_mod_cast hs.le)))) (hl.trans_lt (mul_neg_of_pos_of_neg hp1 (Real.log_neg (by positivity) hn)))
  refine ⟨ratio, fun z hz => hl.trans (mul_le_mul_of_nonneg_right
    (sub_le_sub (show (p : ℝ) ≤ z by exact_mod_cast hz) le_rfl) (Real.log_nonneg ?_))⟩
  · rw [one_le_div (by positivity), div_le_div_iff₀ (by positivity) (by positivity), mul_comm (Y : ℝ)]
    exact_mod_cast ratio


/-- Ordered Euler products with even numerator gaps. The model takes r+2
first, then one more than the successive squares starting at r(r+1)/2. -/
theorem greedy_prefix (r : ℕ) (hr : r % 8 = 3 ∧ 11 ≤ r) (s : Finset ℕ)
    (hp : ∀ p ∈ s, 1 < p ∧ Odd p)
    (hd : (r-1) * (∏ p ∈ s, p) < r * (∏ p ∈ s, (p-1))) :
    let a := (r-1) * (∏ p ∈ s, p)
    let b := r * (∏ p ∈ s, (p-1))
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ (s = ∅ → x = r-1 ∧ y = r) ∧
      (s.Nonempty → x + 2 = y ∧ y = 2 * (r * ((r+1)/2))^(2^(s.card-1))) ∧
      a * y ≤ b * x ∧ ∀ z : ℕ, (∀ p ∈ s, p ≤ z) →
        Real.log ((a : ℝ) / x) ≤ (z - 1 : ℝ) * Real.log (((b : ℝ) / a) / (y / (x : ℝ))) := by
  have hr1 : 1 < r := by omega
  have hQ : 1 < r * ((r+1)/2) := by nlinarith [show 1 ≤ (r+1)/2 by omega]
  induction s using Finset.induction_on_max with
  | empty =>
    have hr0 : (r : ℝ) ≠ 0 := by positivity
    have hr2 : ((r-1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show r-1 ≠ 0 by omega)
    refine ⟨r-1, r, by omega, by omega, fun _ => ⟨rfl,rfl⟩, by simp, ?_, ?_⟩
    · simp [mul_comm]
    · simp [hr0, hr2, div_self]
  | insert p s hmax ih =>
    have hnot : p ∉ s := fun h => lt_irrefl p (hmax _ h)
    obtain ⟨hp1,hodd⟩ := hp p (mem_insert_self _ _)
    have hps : ∀ t ∈ s, 1 < t ∧ Odd t := fun t ht => hp t (mem_insert_of_mem ht)
    let a := (r-1) * (∏ t ∈ s, t)
    let b := r * (∏ t ∈ s, (t-1))
    rw [prod_insert hnot, prod_insert hnot, mul_comm p, mul_comm (p-1), ← mul_assoc, ← mul_assoc] at hd
    change a*p < b*(p-1) at hd
    have hab : a < b := Nat.lt_of_mul_lt_mul_right
      (hd.trans_le (Nat.mul_le_mul_left _ (Nat.sub_le p 1)))
    have ha : 0 < a := Nat.mul_pos (by omega) (prod_pos fun t ht => lt_trans Nat.one_pos (hps t ht).1)
    have hgap : a*p + 2 ≤ b*(p-1) := by
      have ea : Even (a*p) := ((show Even (r-1) from Nat.even_iff.mpr (by omega)).mul_right _).mul_right _
      have eb : Even (b*(p-1)) := (show Even (p-1) from Nat.even_iff.mpr (by
        have := Nat.odd_iff.mp hodd; omega)).mul_left _
      rw [Nat.even_iff] at ea eb
      omega
    obtain ⟨x,y,hx,hy,h0,h1,_,hi⟩ := ih hps hab
    obtain ⟨g,hg,he,hy'⟩ : ∃ g : ℕ, 1 < g ∧ x*g+2 = y*(g-1) ∧
        y*(g-1) = 2 * (r * ((r+1)/2))^(2^s.card) := by
      rcases s.eq_empty_or_nonempty with hs | hs
      · obtain ⟨hxr,hyr⟩ := h0 hs
        rw [hxr,hyr]
        refine ⟨r+2, by omega, ?_, ?_⟩
        · rw [show r+2-1 = r+1 by omega]
          nlinarith [show r-1+1 = r by omega]
        · rw [hs, card_empty, pow_zero, pow_one, show r+2-1 = r+1 by omega]
          have hh : r+1 = 2*((r+1)/2) := by omega
          linear_combination r * hh
      · obtain ⟨he,hy'⟩ := h1 hs
        let t := (r * ((r+1)/2))^(2^(s.card-1))
        have ht : 1 < t := Nat.one_lt_pow (by positivity) hQ
        have ht' : y = 2*t := hy'
        refine ⟨t+1, by omega, ?_, ?_⟩
        · rw [Nat.add_sub_cancel]; nlinarith
        · rw [Nat.add_sub_cancel, ht', mul_assoc, ← sq]
          have hk := Finset.card_pos.mpr hs
          have hk' : 2^s.card = 2^(s.card-1) * 2 := by
            rw [← pow_succ, Nat.sub_add_cancel hk]
          rw [hk',pow_mul]
    obtain ⟨hfinal,hall⟩ := extend_euler a b x y p g ha (ha.trans hab) hx hy hp1 hg
      (hi p fun t ht => (hmax _ ht).le) hgap he
    dsimp only
    rw [prod_insert hnot, prod_insert hnot, mul_comm p, mul_comm (p-1), ← mul_assoc, ← mul_assoc]
    refine ⟨x*g, y*(g-1), by positivity, Nat.mul_pos hy (by omega), by simp,
      fun _ => ⟨he, by rw [card_insert_of_notMem hnot, Nat.add_sub_cancel]; exact hy'⟩, hfinal, ?_⟩
    exact fun z hz => hall z (hz p (mem_insert_self _ _))

theorem exponent_ceiling (m r e N : ℕ) (hr : 11 ≤ r) (hN : 2 ≤ N)
    (hm : 2 * m = r ^ e + 1)
    (hb : (r - 1) * m ≤ ((r + 1) / 2) * ((r * ((r + 1) / 2)) ^ N - 1)) :
    e < 2 * N := by
  let h := (r + 1) / 2
  have hr0 : 0 < r := by omega
  have hh : 5 * h ≤ 3 * r := by omega
  have hs : 2 * h ^ 2 ≤ r ^ 2 := by
    nlinarith only [Nat.pow_le_pow_left hh 2, Nat.zero_le (r ^ 2)]
  have htwo : (r + 1) * h ^ 2 < (r - 1) * r ^ 2 := by
    calc
      (r + 1) * h ^ 2 < 2 * (r - 1) * h ^ 2 :=
        Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by omega) _)
      _ = (r - 1) * (2 * h ^ 2) := by ac_rfl
      _ ≤ (r - 1) * r ^ 2 := Nat.mul_le_mul_left _ hs
  have hpow : (r + 1) * h ^ N < (r - 1) * r ^ N := by
    rw [← Nat.add_sub_of_le hN, pow_add, pow_add, ← mul_assoc, ← mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : h ≤ r) _))
      (Nat.mul_lt_mul_of_pos_right htwo (pow_pos hr0 _))
  by_contra! he
  apply (lt_irrefl ((r - 1) * (2 * m)))
  calc
    (r - 1) * (2 * m) = 2 * ((r - 1) * m) := by ac_rfl
    _ ≤ 2 * (h * ((r * h) ^ N - 1)) := Nat.mul_le_mul_left _ hb
    _ ≤ (r + 1) * (r * h) ^ N := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul (by omega) (Nat.sub_le _ _)
    _ = ((r + 1) * h ^ N) * r ^ N := by rw [mul_pow]; ac_rfl
    _ < ((r - 1) * r ^ N) * r ^ N := Nat.mul_lt_mul_of_pos_right hpow (pow_pos hr0 _)
    _ = (r - 1) * r ^ (2 * N) := by rw [mul_assoc, ← pow_add, two_mul]
    _ ≤ (r - 1) * (2 * m) := by
      rw [hm]
      exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right hr0 he).trans (Nat.le_succ _))


/-- The exact totient equation determines the final gap. -/
theorem support_bound (m r e : ℕ) (hr : r % 8 = 3 ∧ 11 ≤ r) (he : 8 ≤ e)
    (hm : 2*m = r^e+1) (hs : Squarefree m)
    (hp : ∀ p : ℕ, p.Prime → p ∣ m → r < p ∧ p % 3 = 2)
    (hc : 4 ≤ m.primeFactors.card)
    (hf : r^(e-1)*(r-1)+2 = 2 * (2*m).totient) :
    e < 2 ^ m.primeFactors.card ∧ r^(e-1)*(r-1)+2 = 2 * ∏ p ∈ m.primeFactors, (p-1) := by
  have hodd : Odd m := Nat.odd_iff.mpr (by
    by_contra! h
    have := (hp 2 Nat.prime_two (Nat.dvd_iff_mod_eq_zero.mpr (by omega))).1
    omega)
  have ht := Nat.totient_mul_prod_primeFactors m
  rw [Nat.prod_primeFactors_of_squarefree hs, mul_comm m.totient] at ht
  replace ht := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hs.ne_zero) ht
  rw [Nat.totient_mul (Nat.coprime_two_left.mpr hodd), Nat.totient_two, one_mul, ht] at hf
  refine ⟨?_, hf⟩
  let b := r * ∏ p ∈ m.primeFactors, (p-1)
  let a := (r-1) * m
  have hgap : a + (r+1)/2 = b := by
    have heq : 2*b = 2*a + (r+1) := by
      dsimp only [a,b]
      rw [mul_left_comm, ← hf, mul_left_comm 2 (r-1), hm]
      conv_rhs => rw [← Nat.sub_add_cancel (show 1 ≤ e by omega), pow_succ]
      nlinarith [show r-1+1 = r by omega]
    omega
  have hd : (r-1) * (∏ p ∈ m.primeFactors, p) < b := by
    rw [Nat.prod_primeFactors_of_squarefree hs]; change a < b; omega
  obtain ⟨x,y,_,_,_,hxy,hratio,_⟩ := greedy_prefix r hr m.primeFactors
    (fun p h => by
      obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp h
      have := (hp p pp pd).1
      exact ⟨pp.one_lt, pp.odd_of_ne_two (by omega)⟩) hd
  rw [Nat.prod_primeFactors_of_squarefree hs] at hratio
  change a*y ≤ b*x at hratio
  obtain ⟨hx,hy⟩ := hxy (card_pos.mp (by omega))
  let N := 2 ^ (m.primeFactors.card-1)
  have hN : 2 ≤ N := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ m.primeFactors.card-1 by omega)
  have hxe : x = 2 * ((r*((r+1)/2))^N - 1) := by dsimp [N]; omega
  have hlim : a ≤ ((r+1)/2) * ((r*((r+1)/2))^N - 1) := by
    rw [← hx, ← hgap] at hratio
    rw [hxe] at hratio
    nlinarith only [hratio]
  have htight := exponent_ceiling m r e N (by omega) hN hm hlim
  rwa [mul_comm 2 N, show N = 2 ^ (m.primeFactors.card-1) from rfl, ← pow_succ,
    Nat.sub_add_cancel (by omega : 1 ≤ m.primeFactors.card)] at htight


/-- A prime factor of Φ₂₄(p) cannot be 17 modulo 24. Indeed, the fourth
power of p would be both a root of X²−X+1 and equal to −1. -/
theorem no_twelve (p m : ℕ) (hp : 11 ≤ p) (ho : Odd p) (hm : 2*m = p^12+1)
    (hq : ∀ q ∈ m.primeFactors, p < q ∧ q%24=17) : False := by
  let x := p^4
  let d := x*(x-1)+1
  have hx : 1 < x := Nat.one_lt_pow (by decide) (by omega)
  have hd : 1 < d := Nat.lt_add_of_pos_left (Nat.mul_pos (by omega) (by omega))
  have hdodd : Odd d := by
    have hxodd : Odd x := ho.pow
    have hsub : Even (x-1) := Nat.even_iff.mpr (by have := Nat.odd_iff.mp hxodd; omega)
    exact (hsub.mul_left x).add_odd odd_one
  have hdc : d * (x+1) = p^12+1 := by
    change (x*(x-1)+1)*(x+1) = p^(4*3)+1
    rw [pow_mul]
    change _ = x^3+1
    have hs : x-1+1 = x := by omega
    linear_combination (x*(x+1)) * hs
  have hdm : d ∣ m := (Nat.coprime_two_right.mpr hdodd).dvd_of_dvd_mul_left
    (hm.symm ▸ (show d ∣ p^12+1 from ⟨x+1, hdc.symm⟩))
  let q := d.minFac
  have hprime : q.Prime := Nat.minFac_prime hd.ne'
  have hqd : q ∣ d := Nat.minFac_dvd _
  obtain ⟨hgt,hmod⟩ := hq q (Nat.mem_primeFactors.mpr ⟨hprime,hqd.trans hdm,by omega⟩)
  have : Fact q.Prime := ⟨hprime⟩
  let z : ZMod q := x
  have hz : z*(z-1)+1 = 0 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hqd
    dsimp only [d] at h
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hx.le, Nat.cast_one] at h
    exact h
  have h3 : z^3 = -1 := by linear_combination (z+1)*hz
  have h6 : z^6 = 1 := by rw [show 6=3*2 from rfl, pow_mul,h3]; norm_num
  have hn : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  have h1 := ZMod.pow_card_sub_one_eq_one hn
  rw [show q-1 = 6*(4*(q/24)+2)+4 by omega, pow_add, pow_mul, h6, one_pow, one_mul,
    show 4=3+1 from rfl, pow_succ, h3, neg_one_mul] at h1
  have hbad : (3 : ZMod q) = 0 := by
    rw [show z = -1 from neg_eq_iff_eq_neg.mp h1] at hz
    linear_combination hz
  have hdiv : q ∣ 3 := (ZMod.natCast_eq_zero_iff _ _).mp (by norm_num; exact hbad)
  have := Nat.le_of_dvd (by decide : 0 < 3) hdiv
  omega

end FourFactors

theorem OMA.solution : OMA.R_oeis_a376337_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro p u pp h8 hp _ hu _
  dsimp only
  intro hs hc hq _ ht
  let m := (p^(4*u)+1)/2
  have po : Odd p := pp.odd_of_ne_two (by omega)
  have hodd : Odd (p^(4*u)) := po.pow
  have hm : 2*m = p^(4*u)+1 := by dsimp [m]; have := Nat.odd_iff.mp hodd; omega
  have hf : p^(4*u-1)*(p-1)+2 = 2*(2*m).totient := by
    rw [hm, ← Nat.totient_prime_pow pp (by omega : 0 < 4*u)]
    have he := ht.2
    have h : ((p^(4*u)).totient : ℚ)+2 = 2*((p^(4*u)+1).totient : ℚ) := by linarith
    exact_mod_cast h
  have hp' : ∀ q : ℕ, q.Prime → q ∣ m → p < q ∧ q%3=2 := by
    intro q hprime hd
    obtain ⟨hgt,hrem⟩ := hq q (Nat.mem_primeFactors.mpr ⟨hprime,hd,hs.ne_zero⟩)
    exact ⟨hgt, by omega⟩
  have hlim := (FourFactors.support_bound m p (4*u) ⟨h8,hp⟩ (by omega) hm hs hp' (le_of_eq hc.symm) hf).1
  change m.primeFactors.card = 4 at hc
  rw [hc] at hlim
  have h3 : u = 3 := by omega
  subst u
  exact FourFactors.no_twelve p m hp po hm hq
