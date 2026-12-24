import OMAReductions.R_oeis_a067843_R1
import Mathlib

-- Reduction oeis-a067843.R1.H2.R2 of step oeis-a067843.R1.H2
-- Credit: @para1lel
-- Base three and the mod-three split adapted from @follperson and @MarvinRem
-- (proofs/oeis-a067843.R1.H2.R1.H1.lean and reduction #115004).
-- The even support argument generalizes @MBimrose's H3.R2, using the
-- 130-prime threshold for both nonzero classes of the base modulo three.
-- The q+3 cofactor relation was noted by @joce (#977445). The trial sieve
-- adapts the coverage idea of @jiyongparkphysics (#249145).
-- The comparison extends #268083, with the Euler certificate of @ordinarybob
-- (#141272) and dyadic lifting as in @TheBeems' A376337 approach.

namespace OMA.R_oeis_a067843_R1_H2_R2
open Finset

/-- For odd exponents only one candidate survives a dyadic congruence. -/
def H1 : Prop := ∀ q k : ℕ, q.Prime → q%4 = 3 → 7 ≤ q → 33 ≤ k →
    let b := ∑ j ∈ (Icc 2 (2^(k-25))).filter
      (fun j : ℕ => j%2 = 1 ∧ (q-1)*q^(j-1) ≡ 2 [MOD 2^k]), j
    let m := 2*q^b-3
    2 ≤ b → m.primeFactors.card = k → (∀ p ∈ m.primeFactors, p%3 = 2) →
    m.totient+2 ≠ (q^b).totient

/-- All even exponents lie in a finite interval for each base. -/
def H2 : Prop := ∀ q b : ℕ, q.Prime → q%4 = 3 → 7 ≤ q → Even b → 2 ≤ b →
    let m := 2*q^b-3
    let k := m.primeFactors.card
    131 ≤ k → 2^k ∣ q+1 → 2^126*b ≤ q+1 → b ≤ 2+11*2^(k-130) →
    (∀ p ∈ m.primeFactors, p%24 ∈ ({1,5,19,23} : Finset ℕ)) →
    m.totient+2 ≠ (q^b).totient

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

/-- A first crossing below the model ratio with a strictly positive integer gap is impossible. The tangent
inequality would also make the product smaller, contradicting the integer gap. -/
theorem extend_euler (a b x y p g : ℕ) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x)
    (hy : 0 < y) (hp : 1 < p) (hg : 1 < g)
    (hi : Real.log ((a : ℝ) / x) ≤ (p - 1 : ℝ) * Real.log (((b : ℝ) / a) / (y / (x : ℝ))))
    (hd : a * p + 1 ≤ b * (p-1)) (he : x * g + 1 = y * (g-1)) :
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
theorem last_euler (a b x y p g : ℕ) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x)
    (hy : 0 < y) (hp : 1 < p) (hg : 1 < g)
    (hi : Real.log ((a : ℝ) / x) ≤ (p - 1 : ℝ) * Real.log (((b : ℝ) / a) / (y / (x : ℝ))))
    (hd : b*(p-1) < a*p) (he : x*g+1 = y*(g-1)) : a*p < x*g := by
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
  have hB0 : 0 < B := hB ▸ Nat.mul_pos hb (by omega)
  have hY0 : 0 < Y := by omega
  have hn : ((B : ℝ) / A) / (Y / (X : ℝ)) < 1 := by
    rw [div_lt_one (by positivity), div_lt_div_iff₀ (by positivity) (by positivity), mul_comm (Y : ℝ)]
    exact_mod_cast (Nat.mul_lt_mul_of_pos_right hd hX0).trans_le
      (Nat.mul_le_mul_left A (by omega : X ≤ Y))
  by_contra! hf
  exact (not_lt_of_ge (Real.log_nonneg ((one_le_div (by positivity)).mpr
    (by exact_mod_cast hf)))) (hl.trans_lt (mul_neg_of_pos_of_neg hp1 (Real.log_neg (by positivity) hn)))


/-- Once the first N factors satisfy the tangent inequality, use the
successive squares of Y as the model and stop at the last crossing. -/
theorem model_bound (p N Y : ℕ) (hp : 7 ≤ p) (hn : 1 ≤ N) (hy : 1 < Y)
    (s : Finset ℕ) (hs : ∀ i ∈ s, 2 < i) (hk : N < s.card)
    (hinit : ∀ t ⊆ s, t.card = N → ∀ z : ℕ, (∀ i ∈ t, i ≤ z) →
      let a := (p-1) * ∏ i ∈ t, i
      let b := 2*p * ∏ i ∈ t, (i-1)
      Real.log ((a:ℝ)/(Y-1:ℕ)) ≤ (z-1:ℝ) * Real.log (((b:ℝ)/a)/(Y/((Y-1:ℕ):ℝ))))
    (hfinal : 2*p * (∏ i ∈ s, (i-1)) < (p-1) * ∏ i ∈ s, i)
    (hexcess : (p-1) * (∏ i ∈ s, i) ≤ 2*p * (∏ i ∈ s, (i-1)) + (p+3)) :
    (p-1) * (∏ i ∈ s, i) < Y ^ (2^(s.card-N)) := by
  have hiter (t : Finset ℕ) (ht : t ⊆ s) (hsize : N ≤ t.card)
      (hgap : (p-1) * (∏ i ∈ t, i) < 2*p * (∏ i ∈ t, (i-1))) :
      ∀ z : ℕ, (∀ i ∈ t, i ≤ z) →
      let a := (p-1) * ∏ i ∈ t, i
      let b := 2*p * ∏ i ∈ t, (i-1)
      let y := Y ^ (2^(t.card-N))
      Real.log ((a:ℝ)/(y-1:ℕ)) ≤ (z-1:ℝ) * Real.log (((b:ℝ)/a)/(y/((y-1:ℕ):ℝ))) := by
    induction t using Finset.induction_on_max with
    | empty => simp at hsize; omega
    | insert q t hmax ih =>
      have hnot : q ∉ t := fun h => lt_irrefl q (hmax _ h)
      by_cases heq : (insert q t).card = N
      · simpa only [heq, Nat.sub_self, pow_zero, pow_one] using hinit _ ht heq
      have hcard := card_insert_of_notMem hnot
      have ht' : t ⊆ s := (subset_insert _ _).trans ht
      have hq : 1 < q := lt_trans (by decide : 1 < 2) (hs q (ht (mem_insert_self _ _)))
      rw [prod_insert hnot, prod_insert hnot, mul_comm q, mul_comm (q-1), ← mul_assoc, ← mul_assoc] at hgap
      let a := (p-1) * ∏ i ∈ t, i
      let b := 2*p * ∏ i ∈ t, (i-1)
      let y := Y ^ (2^(t.card-N))
      have hy' : 1 < y := Nat.one_lt_pow (by positivity) hy
      have ha : 0 < a := Nat.mul_pos (by omega) (prod_pos fun i hi => Nat.zero_lt_of_lt (hs i (ht' hi)))
      have hab : a < b := Nat.lt_of_mul_lt_mul_right
        (hgap.trans_le (Nat.mul_le_mul_left b (Nat.sub_le q 1)))
      have hi := ih ht' (by omega) hab q (fun i h => (hmax i h).le)
      have hc : (insert q t).card - N = t.card - N + 1 := by omega
      have he : (y-1)*(y+1)+1 = y*(y+1-1) := by
        rw [Nat.add_sub_cancel]; nlinarith only [Nat.sub_add_cancel hy'.le]
      have he' := he
      rw [Nat.add_sub_cancel] at he'
      intro z hz
      have hh := (extend_euler a b (y-1) y q (y+1) ha (ha.trans hab) (by omega) (by omega)
        hq (by omega) hi hgap he).2 z (hz q (mem_insert_self _ _))
      have hy2 : Y ^ (2 ^ ((insert q t).card-N)) = y*y := by
        rw [hc, pow_succ 2, pow_mul, sq]
      dsimp only
      rw [prod_insert hnot, prod_insert hnot, mul_comm q, mul_comm (q-1), ← mul_assoc, ← mul_assoc,
        hy2, show y*y-1 = (y-1)*(y+1) by omega]
      rw [Nat.add_sub_cancel] at hh
      exact hh
  have hne : s.Nonempty := card_pos.mp (by omega)
  let q := s.max' hne
  have hq : q ∈ s := max'_mem _ _
  let t := s.erase q
  have ht : t ⊆ s := erase_subset _ _
  have hcard : t.card = s.card-1 := card_erase_of_mem hq
  let a := (p-1) * ∏ i ∈ t, i
  let b := 2*p * ∏ i ∈ t, (i-1)
  let y := Y ^ (2^(t.card-N))
  have hA : a*q = (p-1) * ∏ i ∈ s, i := by
    dsimp only [a,t]; rw [mul_assoc, prod_erase_mul _ (fun i => i) hq]
  have hB : b*(q-1) = 2*p * ∏ i ∈ s, (i-1) := by
    dsimp only [b,t]; rw [mul_assoc, prod_erase_mul _ (fun i => i-1) hq]
  rw [← hA, ← hB] at hfinal hexcess
  have hb : (p+3) < b := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < t.card by omega)
    have hi2 := hs i (ht hi)
    have hd : i-1 ∣ ∏ j ∈ t, (j-1) := dvd_prod_of_mem (fun j => j-1) hi
    have hpos : 0 < ∏ j ∈ t, (j-1) := prod_pos fun j hj => by have := hs j (ht hj); omega
    have hval := Nat.le_of_dvd hpos hd
    exact lt_of_lt_of_le (show (p+3) < 2*p * 2 by omega)
      (Nat.mul_le_mul_left (2*p) ((show 2 ≤ i-1 by omega).trans hval))
  have ha : 0 < a := Nat.mul_pos (by omega) (prod_pos fun i hi => Nat.zero_lt_of_lt (hs i (ht hi)))
  have hab : a < b := by
    by_contra! h
    have hm := Nat.mul_le_mul_right q h
    have hq1 := hs q hq
    have : b*q = b*(q-1)+b := by rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
    omega
  have hi := hiter t ht (by omega) hab q (fun i hi => le_max' s i (ht hi))
  have hy' : 1 < y := Nat.one_lt_pow (by positivity) hy
  have he : (y-1)*(y+1)+1 = y*(y+1-1) := by
    rw [Nat.add_sub_cancel]; nlinarith only [Nat.sub_add_cancel hy'.le]
  have hlast := last_euler a b (y-1) y q (y+1) ha (ha.trans hab) (by omega) (by omega)
    (lt_trans (by decide : 1 < 2) (hs q hq)) (by omega) hi hfinal he
  rw [← hA, show s.card-N = t.card-N+1 by omega, pow_succ 2, pow_mul, sq]
  rw [Nat.add_sub_cancel] at he
  change a*q < y*y
  omega


/-- The cofactor left after taking the radical divides the excess p+3. -/
theorem exponent_bound (p a m N Y C : ℕ) (hp : 7 ≤ p) (ha : 2 ≤ a)
    (hm : m = 2*p^a-3) (he : (p-1)*p^(a-1) = m.totient+2)
    (hn : 1 ≤ N) (hy : 1 < Y) (hyb : Y ≤ p^C) (hk : N < m.primeFactors.card)
    (hinit : ∀ t ⊆ m.primeFactors, t.card = N → ∀ z : ℕ, (∀ i ∈ t, i ≤ z) →
      let A := (p-1) * ∏ i ∈ t, i
      let B := 2*p * ∏ i ∈ t, (i-1)
      Real.log ((A:ℝ)/(Y-1:ℕ)) ≤ (z-1:ℝ) * Real.log (((B:ℝ)/A)/(Y/((Y-1:ℕ):ℝ)))) :
    a ≤ 2 + C*2^(m.primeFactors.card-N) := by
  have hp' : p ≤ p^a := Nat.le_self_pow (by omega) _
  let R := ∏ q ∈ m.primeFactors, q
  let D := m/R
  let A := (p-1)*R
  let B := 2*p * ∏ q ∈ m.primeFactors, (q-1)
  have hR : D*R = m := Nat.div_mul_cancel (Nat.prod_primeFactors_dvd _)
  have hD : 0 < D := Nat.pos_of_ne_zero fun h => by rw [h,zero_mul] at hR; omega
  have heq : D*A = D*B + (p+3) := by
    have h1 : D*A = (p-1)*m := by dsimp only [A]; rw [mul_left_comm, hR]
    have h2 : D*B = 2*p*m.totient := by rw [Nat.totient_eq_div_primeFactors_mul]; dsimp only [B,D,R]; ring
    rw [h1,h2]
    have hbase : m+3 = 2*(p^(a-1)*p) := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]; omega
    nlinarith only [congrArg (fun x => 2*p*x) he, congrArg (fun x => (p-1)*x) hbase,
      Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have hfinal : B < A := Nat.lt_of_mul_lt_mul_left (a := D) (by omega)
  have hd : D ≤ (p+3) := by
    have := Nat.mul_le_mul_left D (show B+1 ≤ A from hfinal)
    rw [mul_add_one] at this; omega
  have hexcess : A ≤ B+(p+3) := by
    apply Nat.le_of_mul_le_mul_left _ hD
    rw [mul_add]; have := Nat.mul_le_mul_right ((p+3)) hD; omega
  have hs (i : ℕ) (hi : i ∈ m.primeFactors) : 2 < i := by
    have hpr := (Nat.prime_of_mem_primeFactors hi).two_le
    have hn : i ≠ 2 := by
      rintro rfl
      have := Nat.dvd_of_mem_primeFactors hi
      omega
    omega
  have hr : R ≤ Y^(2^(m.primeFactors.card-N)) := by
    have h := model_bound p N Y hp (by omega) hy m.primeFactors hs hk hinit hfinal hexcess
    exact (Nat.le_mul_of_pos_left R (show 0 < p-1 by omega)).trans h.le
  let n := 2^(m.primeFactors.card-N)
  have hpow : p^a ≤ p^(2+C*n) := calc
    p^a ≤ m := by omega
    _ = D*R := hR.symm
    _ ≤ p^2 * (p^C)^n := Nat.mul_le_mul (by nlinarith only [hd,hp])
      (hr.trans (Nat.pow_le_pow_left hyb n))
    _ = _ := by rw [← pow_mul, ← pow_add]
  exact (Nat.pow_le_pow_iff_right (show 1 < p by omega)).mp hpow

private theorem initial_tangent_step (x y z : ℕ) (hy : 1 < y) (hxy : y ≤ x) (hxz : x ≤ z) :
    (z : ℝ) * Real.log x - (z - 1 : ℝ) * Real.log (x - 1 : ℕ) ≤
      (z : ℝ) * Real.log y - (z - 1 : ℝ) * Real.log (y - 1 : ℕ) := by
  have hy' : 1 < (y : ℝ) := by exact_mod_cast hy
  have hxy' : (y : ℝ) ≤ x := by exact_mod_cast hxy
  have hx' := hy'.trans_le hxy'
  have hx₀ := zero_lt_one.trans hx'
  have hy₀ := zero_lt_one.trans hy'
  have hx₁ := sub_pos.mpr hx'
  have hy₁ := sub_pos.mpr hy'
  have hnonneg : 0 ≤ Real.log ((((x : ℝ) - 1) / x) / (((y : ℝ) - 1) / y)) := by
    apply Real.log_nonneg
    rw [one_le_div (by positivity), div_le_div_iff₀ hy₀ hx₀]
    linarith only [hxy']
  have h := (euler_tangent x y hx' hy').trans
    (mul_le_mul_of_nonneg_right (sub_le_sub (by exact_mod_cast hxz : (x : ℝ) ≤ z) le_rfl) hnonneg)
  rw [Real.log_div hx₀.ne' hy₀.ne', Real.log_div (by positivity) (by positivity),
    Real.log_div hx₁.ne' hx₀.ne', Real.log_div hy₁.ne' hy₀.ne'] at h
  rw [Nat.cast_sub (hy.le.trans hxy), Nat.cast_sub hy.le, Nat.cast_one]
  linarith only [h]

private theorem initial_tangent_product (z : ℕ) (s : Finset ℕ) (hs : ∀ q ∈ s, 1 < q) :
    (∑ q ∈ s, ((z : ℝ) * Real.log q - (z - 1 : ℝ) * Real.log (q - 1 : ℕ))) =
      (z : ℝ) * Real.log (∏ q ∈ s, q : ℕ) - (z - 1 : ℝ) * Real.log (∏ q ∈ s, (q - 1) : ℕ) := by
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, Nat.cast_prod, Nat.cast_prod,
    Real.log_prod, Real.log_prod]
  · exact fun q hq => Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt (hs q hq)).ne'
  · exact fun q hq => Nat.cast_ne_zero.mpr (zero_lt_one.trans (hs q hq)).ne'

private theorem initial_tangent_compare (z L D : ℕ) (s u : Finset ℕ) (hl : 0 < L) (hD : 1 < D)
    (hs : ∀ q ∈ s, 1 < q ∧ q ≤ z) (hu : ∀ q ∈ u, 1 < q ∧ q ≤ D)
    (hgap : ∀ q ∈ s, q ∉ u → D ≤ q) (hc : s.card = u.card + L) :
    ((z : ℝ) * Real.log (∏ q ∈ s, q : ℕ) - (z - 1 : ℝ) * Real.log (∏ q ∈ s, (q - 1) : ℕ)) -
      ((z : ℝ) * Real.log (∏ q ∈ u, q : ℕ) - (z - 1 : ℝ) * Real.log (∏ q ∈ u, (q - 1) : ℕ)) ≤
      L * ((z : ℝ) * Real.log D - (z - 1 : ℝ) * Real.log (D-1:ℕ)) := by
  have hcard : (s \ u).card = (u \ s).card + L := by
    have hs' := card_sdiff_add_card_inter s u
    have hu' := card_sdiff_add_card_inter u s
    rw [inter_comm] at hu'
    omega
  have hz : D ≤ z := by
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (show 0 < (s \ u).card by omega)
    obtain ⟨hqs, hqu⟩ := mem_sdiff.mp hq
    exact (hgap q hqs hqu).trans (hs q hqs).2
  let f (q : ℕ) := (z : ℝ) * Real.log q - (z - 1 : ℝ) * Real.log (q - 1 : ℕ)
  have hs' : (∑ q ∈ s \ u, f q) ≤ ∑ _q ∈ s \ u, f D := by
    refine sum_le_sum fun q hq => ?_
    obtain ⟨hqs, hqu⟩ := mem_sdiff.mp hq
    exact initial_tangent_step q D z hD (hgap q hqs hqu) (hs q hqs).2
  have hu' : (∑ _q ∈ u \ s, f D) ≤ ∑ q ∈ u \ s, f q := by
    refine sum_le_sum fun q hq => ?_
    obtain ⟨hq₁, hq₂⟩ := hu q (mem_sdiff.mp hq).1
    exact initial_tangent_step D q z hq₁ hq₂ hz
  have ht : (∑ q ∈ s, f q) - (∑ q ∈ u, f q) ≤ L * f D := by
    rw [← sum_sdiff_sub_sum_sdiff]
    refine (sub_le_sub hs' hu').trans ?_
    rw [sum_const, sum_const, hcard, add_smul, add_sub_cancel_left, nsmul_eq_mul]
  unfold f at ht
  rw [initial_tangent_product z s (fun q hq => (hs q hq).1),
    initial_tangent_product z u (fun q hq => (hu q hq).1)] at ht
  exact ht

theorem initial_tangent (p z L D : ℕ) (s u : Finset ℕ) (hp : 7 ≤ p) (hl : 0 < L) (hD : 1 < D)
    (hs : ∀ q ∈ s, 1 < q ∧ q ≤ z) (hu : ∀ q ∈ u, 1 < q ∧ q ≤ D)
    (hgap : ∀ q ∈ s, q ∉ u → D ≤ q) (hc : s.card = u.card + L)
    (hcert : (∏ q ∈ u, q)*D^L < 2*(∏ q ∈ u, (q-1))*(D-1:ℕ)^L) :
    let a := (p-1)*(∏ q ∈ s, q)
    let b := 2*p*(∏ q ∈ s, (q-1))
    let y := 2*p*(∏ q ∈ u, (q-1))*(D-1:ℕ)^L
    Real.log ((a:ℝ)/(y-1:ℕ)) ≤ (z-1:ℝ)*Real.log (((b:ℝ)/a)/(y/((y-1:ℕ):ℝ))) := by
  intro a b y
  let c := (p - 1) * (∏ q ∈ u, q) * D^L
  have hp₀ : 0 < p := by omega
  have hD₀ : 0 < D := by omega
  have hD₁ : 0 < D-1 := by omega
  have hp₁ : 0 < p - 1 := by omega
  have hs₀ : 0 < ∏ q ∈ s, q := prod_pos fun q hq => zero_lt_one.trans (hs q hq).1
  have hs₁ : 0 < ∏ q ∈ s, (q - 1) := prod_pos fun q hq => Nat.sub_pos_of_lt (hs q hq).1
  have hu₀ : 0 < ∏ q ∈ u, q := prod_pos fun q hq => zero_lt_one.trans (hu q hq).1
  have hu₁ : 0 < ∏ q ∈ u, (q - 1) := prod_pos fun q hq => Nat.sub_pos_of_lt (hu q hq).1
  have hcy : c ≤ y - 1 := by
    apply Nat.le_sub_one_of_lt
    calc
      c ≤ p * ((∏ q ∈ u, q) * D^L) := by
        rw [show c = (p - 1) * ((∏ q ∈ u, q) * D^L) from mul_assoc _ _ _]
        exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ < p * (2 * (∏ q ∈ u, (q - 1)) * (D-1:ℕ)^L) := Nat.mul_lt_mul_of_pos_left hcert hp₀
      _ = y := by unfold y; ring
  have hc₀ : 0 < c := by unfold c; positivity
  have hy₁ := hc₀.trans_le hcy
  have hy₀ : 0 < y := by omega
  have ha₀ : 0 < a := by unfold a; positivity
  have hb₀ : 0 < b := by unfold b; positivity
  have hlog := mul_le_mul_of_nonneg_left
    (Real.log_le_log (by exact_mod_cast hc₀ : 0 < (c : ℝ)) (Nat.cast_le.mpr hcy))
    (Nat.cast_nonneg (α := ℝ) z)
  rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity)]
  suffices h : (z : ℝ) * Real.log a - (z - 1 : ℝ) * Real.log b ≤
      (z : ℝ) * Real.log c - (z - 1 : ℝ) * Real.log y by
    linarith only [h, hlog]
  unfold a b c y
  simp (disch := positivity) only [Nat.cast_mul, Nat.cast_pow, Real.log_mul, Real.log_pow]
  norm_num only
  linarith only [initial_tangent_compare z L D s u hl hD hs hu hgap hc]

theorem two_power_divides_totient {number : ℕ} (odd : Odd number) :
    2 ^ number.primeFactors.card ∣ number.totient := by
  have product := Finset.prod_dvd_prod_of_dvd (s := number.primeFactors) (fun _ : ℕ => 2)
    (fun divisor : ℕ => divisor - 1) (by
      intro divisor belongs
      have prime := Nat.prime_of_mem_primeFactors belongs
      have distinct : divisor ≠ 2 := fun equal => odd.not_two_dvd_nat (equal ▸ Nat.dvd_of_mem_primeFactors belongs)
      have parity := Nat.odd_iff.mp (prime.odd_of_ne_two distinct)
      omega)
  rw [Nat.totient_eq_div_primeFactors_mul]
  exact (show 2 ^ number.primeFactors.card ∣ ∏ divisor ∈ number.primeFactors, (divisor - 1) by simpa using product).trans
    (dvd_mul_left _ _)

theorem half_certificate {number slack : ℕ} (D : ℕ) (hD : 1 < D) (initial : Finset ℕ) (positive : 0 < number)
    (small : ∀ divisor ∈ initial, 1 < divisor ∧ divisor ≤ D)
    (outside : ∀ divisor ∈ number.primeFactors, divisor ∉ initial → D ≤ divisor)
    (size : number.primeFactors.card ≤ initial.card + slack)
    (certificate : (∏ divisor ∈ initial, divisor) * D ^ slack <
      2 * (∏ divisor ∈ initial, (divisor - 1)) * (D-1:ℕ) ^ slack) : number < 2 * number.totient := by
  let weight := fun divisor : ℕ => 1 - (divisor : ℚ)⁻¹
  let cutoff : ℚ := weight D
  have hD' : (1:ℚ) < D := by exact_mod_cast hD
  have hd : 0 < D := by omega
  have cutpos : 0 ≤ cutoff := by
    dsimp [cutoff,weight]
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hD'.le)
  have cutle : cutoff ≤ 1 := sub_le_self _ (by positivity)
  have cross : (∏ divisor ∈ initial, weight divisor) * (∏ divisor ∈ initial, (divisor : ℚ)) =
      ∏ divisor ∈ initial, ((divisor - 1 : ℕ) : ℚ) := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro divisor belongs
    have h := (small divisor belongs).1
    dsimp [weight]; rw [Nat.cast_sub h.le, Nat.cast_one, sub_mul, one_mul,
      inv_mul_cancel₀ (by exact_mod_cast (show divisor ≠ 0 by omega) : (divisor : ℚ) ≠ 0)]
  have converted : (∏ divisor ∈ initial, (divisor : ℚ)) * D ^ slack <
      2 * (∏ divisor ∈ initial, ((divisor - 1 : ℕ) : ℚ)) * (D-1:ℕ) ^ slack := by
    simpa only [Nat.cast_prod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_lt (α := ℚ)).mpr certificate
  have exactLower : 1 / 2 < (∏ divisor ∈ initial, weight divisor) * cutoff ^ slack := by
    have positiveProd : (0 : ℚ) < ∏ divisor ∈ initial, (divisor : ℚ) := prod_pos fun divisor belongs => by
      exact_mod_cast Nat.zero_lt_of_lt (small divisor belongs).1
    apply (mul_lt_mul_iff_left₀ (show (0 : ℚ) < (∏ divisor ∈ initial, (divisor : ℚ)) * D ^ slack by positivity)).mp
    have regroup : ((∏ divisor ∈ initial, weight divisor) * cutoff ^ slack) * ((∏ divisor ∈ initial, (divisor : ℚ)) * D ^ slack) =
        ((∏ divisor ∈ initial, weight divisor) * ∏ divisor ∈ initial, (divisor : ℚ)) * (cutoff ^ slack * D ^ slack) := by ring
    have hmul : cutoff * D = ((D-1:ℕ):ℚ) := by
      dsimp [cutoff,weight]
      rw [Nat.cast_sub hD.le,Nat.cast_one,sub_mul,one_mul,inv_mul_cancel₀ (by positivity)]
    rw [regroup, cross, ← mul_pow, hmul]
    linarith only [converted]
  have mono {first second : ℕ} (above : 0 < first) (ordered : first ≤ second) : weight first ≤ weight second := by
    dsimp [weight]; apply sub_le_sub_left
    simpa [one_div] using one_div_le_one_div_of_le (by exact_mod_cast above : 0 < (first : ℚ))
      (by exact_mod_cast ordered : (first : ℚ) ≤ second)
  have nonneg {divisor : ℕ} (pos : 0 < divisor) : 0 ≤ weight divisor := by
    simpa [weight] using mono (by decide : 0 < 1) pos
  have extraSize : (number.primeFactors \ initial).card ≤ (initial \ number.primeFactors).card + slack := by
    have left := card_sdiff_add_card_inter initial number.primeFactors
    have right := card_sdiff_add_card_inter number.primeFactors initial
    rw [inter_comm] at right; omega
  have missingBound : (∏ divisor ∈ initial \ number.primeFactors, weight divisor) ≤ cutoff ^ (initial \ number.primeFactors).card := by
    calc
      _ ≤ ∏ _divisor ∈ initial \ number.primeFactors, cutoff := by
        apply prod_le_prod
        · intro divisor mem; exact nonneg (Nat.zero_lt_of_lt (small divisor (mem_sdiff.mp mem).1).1)
        · intro divisor mem
          obtain ⟨gt, bound⟩ := small divisor (mem_sdiff.mp mem).1
          exact mono (Nat.zero_lt_of_lt gt) bound
      _ = _ := by simp
  have lowerDiff : (∏ divisor ∈ initial \ number.primeFactors, weight divisor) * cutoff ^ slack ≤
      ∏ divisor ∈ number.primeFactors \ initial, weight divisor := calc
    _ ≤ cutoff ^ (initial \ number.primeFactors).card * cutoff ^ slack :=
      mul_le_mul_of_nonneg_right missingBound (pow_nonneg cutpos slack)
    _ = cutoff ^ ((initial \ number.primeFactors).card + slack) := by rw [pow_add]
    _ ≤ cutoff ^ (number.primeFactors \ initial).card :=
      pow_le_pow_of_le_one cutpos cutle extraSize
    _ = ∏ _divisor ∈ number.primeFactors \ initial, cutoff := by simp
    _ ≤ _ := by
      apply prod_le_prod (fun _ _ => cutpos)
      intro divisor mem
      have bound := outside divisor (mem_sdiff.mp mem).1 (mem_sdiff.mp mem).2
      exact mono hd bound
  have lower : (∏ divisor ∈ initial, weight divisor) * cutoff ^ slack ≤ ∏ divisor ∈ number.primeFactors, weight divisor := by
    rw [← prod_inter_mul_prod_sdiff initial number.primeFactors, ← prod_inter_mul_prod_sdiff number.primeFactors initial,
      inter_comm number.primeFactors initial, mul_assoc]
    exact mul_le_mul_of_nonneg_left lowerDiff (prod_nonneg fun divisor mem =>
      nonneg (Nat.pos_of_mem_primeFactors (mem_inter.mp mem).2))
  have product := exactLower.trans_le lower
  have formula := Nat.totient_eq_mul_prod_factors number
  change (number.totient : ℚ) = number * ∏ divisor ∈ number.primeFactors, weight divisor at formula
  have multiplied := mul_lt_mul_of_pos_left product (by exact_mod_cast positive : (0 : ℚ) < number)
  exact_mod_cast (show (number : ℚ) < 2 * number.totient by linarith only [formula, multiplied])



/-- A sieve may retain composites. Only the coverage of primes matters. -/
theorem trial_prime (ds : List ℕ) (q : ℕ) (hq : q.Prime) :
    (ds.any (fun d => decide (1 < d) && decide (d < q) && q % d == 0)) = false := by
  rw [Bool.eq_false_iff]
  intro bad
  obtain ⟨d, _, hd⟩ := List.any_eq_true.mp bad
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd
  rcases hq.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hd.2) with h | h <;> omega

/-- The same product certificate gives both a minimum number of factors and
a starting point for the successive-square upper bound. -/
theorem controlled (p a m L N D C : ℕ) (hp : 7 ≤ p) (ha : 2 ≤ a)
    (hm : m = 2*p^a-3) (he : (p-1)*p^(a-1) = m.totient+2)
    (allowed : ℕ → Bool)
    (hres : ∀ q ∈ m.primeFactors, q ≠ 2 → allowed q = true)
    (hL : 0 < L) (hN : 1 ≤ N) (hD : 1 < D) (B : ℕ)
    (ds : List ℕ)
    (hc : let l := (List.range D).filter fun q => allowed q && decide (1 < q) &&
            !(ds.any fun d => decide (1 < d) && decide (d < q) && q % d == 0)
      let W := 2*(l.map (fun q => q-1)).prod*(D-1)^L
      l.length + L = N ∧ l.prod*D^L < W ∧ W ≤ B)
    (hy : N < m.primeFactors.card → B ≤ p^C) :
    N < m.primeFactors.card ∧ a ≤ 2+(C+1)*2^(m.primeFactors.card-N) := by
  let l := (List.range D).filter fun q => allowed q && decide (1 < q) &&
    !(ds.any fun d => decide (1 < d) && decide (d < q) && q % d == 0)
  have hl : l.Nodup := List.nodup_range.filter _
  let u := l.toFinset
  let Y := 2*p*(∏ q ∈ u, (q-1))*(D-1)^L
  have hpa := Nat.le_self_pow (show a ≠ 0 by omega) p
  have hcard : u.card + L = N := by dsimp only [u]; rw [List.toFinset_card_of_nodup hl]; exact hc.1
  have hcert : (∏ q ∈ u, q)*D^L < 2*(∏ q ∈ u, (q-1))*(D-1)^L := by
    dsimp only [u]
    rw [List.prod_toFinset _ hl, List.prod_toFinset _ hl,
      show l.map (fun q => q) = l from List.map_id l]
    exact hc.2.1
  have hu (q : ℕ) (hq : q ∈ u) : 1 < q ∧ q ≤ D := by
    simp only [u, l, List.mem_toFinset, List.mem_filter, List.mem_range,
      Bool.and_eq_true, decide_eq_true_eq] at hq
    exact ⟨hq.2.1.2, hq.1.le⟩
  have hout (q : ℕ) (hq : q ∈ m.primeFactors) (ho : q ∉ u) : D ≤ q := by
    by_contra! h
    have hq2 : q ≠ 2 := by rintro rfl; have := Nat.dvd_of_mem_primeFactors hq; omega
    have hpq := Nat.prime_of_mem_primeFactors hq
    exact ho (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr h, by
      simp [hres q hq hq2, hpq.one_lt, trial_prime ds q hpq]⟩))
  have hsize : N < m.primeFactors.card := by
    by_contra! h
    rw [← hcard] at h
    have := half_certificate (slack := L) D hD u (show 0 < m by omega) hu hout h hcert
    have hmul := Nat.mul_le_mul_right (p^(a-1)) (Nat.sub_le p 1)
    rw [← pow_succ', Nat.sub_add_cancel (show 1 ≤ a by omega)] at hmul
    omega
  have hY : Y = p * (2*(∏ q ∈ u, (q-1))*(D-1)^L) := by dsimp only [Y]; ring
  have hY1 : 1 < Y := by
    rw [hY]
    have hpos : 0 < 2*(∏ q ∈ u, (q-1))*(D-1)^L := Nat.zero_lt_of_lt hcert
    exact lt_of_lt_of_le (show 1 < p by omega) (Nat.le_mul_of_pos_right p hpos)
  have hY2 : Y ≤ p^(C+1) := by
    rw [hY,pow_succ' p C]
    apply Nat.mul_le_mul_left
    dsimp only [u]
    rw [List.prod_toFinset _ hl]
    exact hc.2.2.trans (hy hsize)
  refine ⟨hsize, exponent_bound p a m N Y (C+1) hp ha hm he hN hY1 hY2 hsize ?_⟩
  intro t ht htN z hz
  exact initial_tangent p z L D t u hp hL hD
    (fun q hq => ⟨(Nat.prime_of_mem_primeFactors (ht hq)).one_lt, hz q hq⟩)
    hu
    (fun q hq => hout q (ht hq)) (htN.trans hcard.symm) hcert

namespace TotientThree

/-- A repeated prime factor would divide both sides of `n - 2φ(n) = 1`. -/
lemma squarefree_of_balance {n : ℕ} (h : n = 2 * n.totient + 1) : Squarefree n := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hpp
  have hpn : p ∣ n := (dvd_mul_right p p).trans hpp
  have hpt : p ∣ n.totient := by
    have ht := Nat.totient_dvd_of_dvd hpp
    rw [← pow_two, Nat.totient_prime_pow hp (by decide : 0 < 2)] at ht
    exact (show p ∣ p ^ (2 - 1) * (p - 1) by simp).trans ht
  exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_right hpt 2)).mp (h ▸ hpn))

/-- A product of numbers congruent to zero or one modulo three has the same property. -/
private theorem product_residue (s : Finset ℕ) (f : ℕ → ℕ)
    (h : ∀ p ∈ s, f p % 3 ≠ 2) : (∏ p ∈ s, f p) % 3 ≠ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.prod_insert hp, Nat.mul_mod]
    have right := ih (fun q hq => h q (Finset.mem_insert_of_mem hq))
    have left := h p (Finset.mem_insert_self p s)
    rcases (show f p % 3 = 0 ∨ f p % 3 = 1 by omega) with h0 | h1
    · simp [h0]
    · simpa [h1] using right

/-- For squarefree n prime to three, the totient is zero or one modulo three. -/
theorem totient_residue {n : ℕ} (sq : Squarefree n) (hn : ¬3 ∣ n) :
    n.totient % 3 ≠ 2 := by
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree sq,
    Nat.div_self (Nat.pos_of_ne_zero sq.ne_zero), one_mul]
  apply product_residue
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpdiv := Nat.dvd_of_mem_primeFactors hp
  have h3 : ¬3 ∣ p := fun h => hn (h.trans hpdiv)
  have hpos := hprime.pos
  omega

end TotientThree

/-- No number two modulo three can have n = 2φ(n) + 1. -/
theorem TotientThree.no_balance {n : ℕ} (hn : n % 3 = 2) : n ≠ 2 * n.totient + 1 := by
  intro e
  have hr := totient_residue (squarefree_of_balance e) (by omega)
  omega

theorem no_three : ∀ m : ℕ, 1 ≤ m → Nat.totient (2 * 3 ^ m - 1) ≠ 3 ^ m - 1 := by
  intro m hm he
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have pos : 0 < 3 ^ j := pow_pos (by decide) _
  have hn : (2 * 3 ^ (j + 1) - 1) % 3 = 2 := by rw [pow_succ]; omega
  apply TotientThree.no_balance hn
  rw [he, pow_succ]
  omega

lemma mod_three_ne_two {q b : ℕ} (hq0 : q % 3 ≠ 0) (hcase : q % 3 = 1 ∨ Odd b) :
    (q ^ (b - 1) * (q - 1)) % 3 ≠ 2 := by
  rcases hcase with h1 | hodd
  · have hq1 : (q - 1) % 3 = 0 := by omega
    rw [Nat.mul_mod, hq1]
    simp
  · by_cases h1 : q % 3 = 1
    · have hq1 : (q - 1) % 3 = 0 := by omega
      rw [Nat.mul_mod, hq1]
      simp
    · have h2 : q % 3 = 2 := by omega
      obtain ⟨j, rfl⟩ := hodd
      have hb1 : 2 * j + 1 - 1 = 2 * j := by omega
      rw [hb1, pow_mul]
      have hsq : (q ^ 2) % 3 = 1 := by
        rw [Nat.pow_mod, h2]
      have hpow : (q ^ 2) ^ j % 3 = 1 := by
        rw [Nat.pow_mod, hsq, one_pow]
        norm_num
      have hq1 : (q - 1) % 3 = 1 := by omega
      rw [Nat.mul_mod, hpow, hq1]
      norm_num


-- Adapted from @MBimrose's quadratic reciprocity argument for A067843.
private theorem shifted_support_residues (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (heq : IsSquare (2 : ZMod p) ↔ IsSquare (3 : ZMod p)) :
    p % 24 ∈ ({1, 5, 19, 23} : Finset ℕ) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (3 : ℕ).Prime := ⟨Nat.prime_three⟩
  have hodd := hp.mod_two_eq_one_iff_ne_two.mpr hp2
  have hmod : p % 3 ≠ 0 := fun h => hp3 ((hp.dvd_iff_eq (by decide)).mp (Nat.dvd_of_mod_eq_zero h))
  have hsq3 : IsSquare (p : ZMod 3) ↔ p % 3 = 1 := by
    have hs : ∀ x : ZMod 3, (∃ r, x = r * r) ↔ x = 0 ∨ x = 1 := by decide
    rw [← ZMod.natCast_mod p 3]
    rcases (show p % 3 = 1 ∨ p % 3 = 2 by omega) with h | h <;>
      rw [h, show IsSquare _ ↔ _ from hs _] <;> decide
  rw [ZMod.exists_sq_eq_two_iff hp2] at heq
  change _ ↔ IsSquare ((3 : ℕ) : ZMod p) at heq
  simp only [mem_insert, mem_singleton]
  rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with h4 | h4
  · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h4 (by decide), hsq3] at heq
    omega
  · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three h4 (by decide) hp3, hsq3] at heq
    omega

theorem shifted_support (q b : ℕ) (hq : q.Prime) (hq7 : 7 ≤ q) (hb : 2 ≤ b) (hbe : Even b) :
    ∀ p ∈ (2*q^b-3).primeFactors, p%24 ∈ ({1,5,19,23} : Finset ℕ) := by
  intro p hpm
  have hp := Nat.prime_of_mem_primeFactors hpm
  have hdiv := Nat.dvd_of_mem_primeFactors hpm
  have hpow := Nat.le_self_pow (show b ≠ 0 by omega) q
  have hge : 3 ≤ 2 * q ^ b := by omega
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have hp3 : p ≠ 3 := by
    rintro rfl
    have h3 : 3 ∣ 2 * q ^ b := by omega
    have h3q := Nat.prime_three.dvd_of_dvd_pow ((Nat.prime_three.dvd_mul.mp h3).resolve_left (by decide))
    have := (hq.dvd_iff_eq (by decide)).mp h3q
    omega
  apply shifted_support_residues p hp hp2 hp3
  let : Fact p.Prime := ⟨hp⟩
  have hrel : 2 * (q : ZMod p) ^ b = 3 := by
    have h := (ZMod.natCast_eq_zero_iff _ p).mpr hdiv
    rw [Nat.cast_sub hge, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h
    exact sub_eq_zero.mp h
  have h3 : (3 : ZMod p) ≠ 0 := by
    change ((3 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hp Nat.prime_three]
    exact hp3
  have hne : (q : ZMod p) ^ b ≠ 0 := fun h => h3 (by rw [← hrel, h, mul_zero])
  have hsq := hbe.isSquare_pow (q : ZMod p)
  rw [← hrel]
  refine ⟨fun h => h.mul hsq, fun h => ?_⟩
  simpa only [mul_div_cancel_right₀ _ hne] using h.div hsq

theorem odd_unique (p k a b : ℕ) (hp : p % 4 = 3) (hk : 33 ≤ k)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (oa : Odd a) (ob : Odd b)
    (ua : a ≤ 2^(k-25)) (ub : b ≤ 2^(k-25))
    (da : (p-1)*p^(a-1) ≡ 2 [MOD 2^k])
    (db : (p-1)*p^(b-1) ≡ 2 [MOD 2^k]) : a = b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this b a hb ha ob oa ub ua db da (by omega)).symm
  by_contra hne
  rw [Nat.odd_iff] at oa ob
  have hp8 : p % 8 = 3 := by
    by_contra hn
    have h7 : p ≡ 7 [MOD 8] := by unfold Nat.ModEq; omega
    have h6 : p - 1 ≡ 6 [MOD 8] := by unfold Nat.ModEq; omega
    have hs : p ^ 2 ≡ 1 [MOD 8] := (h7.pow 2).trans (by decide)
    have hpow := hs.pow (a / 2)
    rw [one_pow, ← pow_mul, show 2 * (a / 2) = a - 1 by omega] at hpow
    have h8 : 8 ∣ 2^k := Nat.pow_dvd_pow 2 (show 3 ≤ k by omega)
    exact (by decide : ¬ 6 * 1 ≡ 2 [MOD 8]) ((h6.mul hpow).symm.trans (da.of_dvd h8))
  have hd : 0 < b - a := by omega
  have he : Even (b - a) := Nat.even_iff.mpr (by omega)
  have hpow : 1 < p ^ (b - a) := Nat.one_lt_pow hd.ne' (by omega)
  have hmod : 1 ≡ p ^ (b - a) [MOD 2^(k-1)] := by
    have h := da.mul_right (p ^ (b - a))
    rw [mul_assoc, ← pow_add, show a - 1 + (b - a) = b - 1 by omega] at h
    apply Nat.ModEq.mul_left_cancel' (c := 2) (by decide)
    rw [mul_one, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
    exact db.symm.trans h
  have hv : k - 1 ≤ padicValNat 2 (p ^ (b - a) - 1) := by
    obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hpow.le).mp hmod
    have hq0 : q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hq
      omega
    rw [hq, padicValNat.mul (by positivity) hq0, padicValNat.prime_pow]
    exact Nat.le_add_right _ _
  have hplus : padicValNat 2 (p + 1) < 3 := by
    by_contra! h
    have : 8 ∣ p + 1 := Nat.pow_dvd_of_le_of_pow_dvd h pow_padicValNat_dvd
    omega
  have hminus : padicValNat 2 (p - 1) < 2 := by
    by_contra! h
    have : 4 ∣ p - 1 := Nat.pow_dvd_of_le_of_pow_dvd h pow_padicValNat_dvd
    omega
  have hlte := padicValNat.pow_two_sub_one (x := p) (by omega) (by omega) hd.ne' he
  have hbig : 2^(k-25) ≤ b - a :=
    (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show k - 25 ≤ padicValNat 2 (b - a) by omega)).trans
      (Nat.le_of_dvd hd pow_padicValNat_dvd)
  omega

theorem even_dvd (p k a : ℕ) (hp : p % 4 = 3) (ha : 2 ≤ a) (oa : Even a)
    (da : (p-1)*p^(a-1) ≡ 2 [MOD 2^k]) : 2^k ∣ p+1 := by
  have hp1 : 1 ≤ p := by omega
  have hpZ : Odd (p : ℤ) := by
    obtain ⟨j, hj⟩ := (show Odd p from Nat.odd_iff.mpr (by omega))
    exact ⟨(j : ℤ), by exact_mod_cast hj⟩
  have he : Odd (a - 1) := by
    rw [Nat.even_iff] at oa
    exact Nat.odd_iff.mpr (by omega)
  obtain ⟨t, ht⟩ : (p : ℤ) + 1 ∣ (p : ℤ) ^ (a - 1) + 1 := by
    simpa only [one_pow] using he.add_dvd_pow_add_pow (p : ℤ) 1
  let q := (p : ℤ) ^ (a - 1) - 2 * t
  have hcop : IsCoprime (2 : ℤ) q := by
    obtain ⟨w, hw⟩ := hpZ.pow (n := a - 1)
    exact ⟨t - w, 1, by dsimp [q]; omega⟩
  have hfac : ((p : ℤ) - 1) * (p : ℤ) ^ (a - 1) - 2 = ((p : ℤ) + 1) * q := calc
    _ = ((p : ℤ) + 1) * (p : ℤ) ^ (a - 1) - 2 * ((p : ℤ) ^ (a - 1) + 1) := by ring
    _ = _ := by rw [ht]; dsimp [q]; ring
  have hd := da.symm.dvd
  push_cast [Nat.cast_sub hp1] at hd
  rw [hfac] at hd
  exact_mod_cast (hcop.pow_left (m := k)).dvd_of_dvd_mul_right hd

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem main : H1 → H2 → OMA.R_oeis_a067843_R1.H2 := by
  intro hOdd hEven q b hq hq4 hb h
  have hq2 : 2 ≤ q := hq.two_le
  have hphi : Nat.totient (q ^ b) = q ^ (b - 1) * (q - 1) :=
    Nat.totient_prime_pow hq (by omega)
  by_cases hq3 : q = 3
  · subst hq3
    obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
    have hm : 1 ≤ m := by omega
    have hx3 : 3 ∣ 3 ^ m := dvd_pow_self 3 (by omega)
    have hx1 : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by norm_num)
    have hN : 2 * 3 ^ (m + 1) - 3 = 3 * (2 * 3 ^ m - 1) := by
      rw [pow_succ]
      omega
    have hcop : Nat.Coprime 3 (2 * 3 ^ m - 1) := by
      rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
      omega
    rw [hphi, hN, Nat.totient_mul hcop, Nat.totient_prime Nat.prime_three] at h
    have hm1 : m + 1 - 1 = m := by omega
    rw [hm1] at h
    exact no_three m hm (by omega)
  have hq7 : 7 ≤ q := by omega
  have hq0 : q % 3 ≠ 0 := by
    intro h0
    have h3q : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
    exact hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h3q).symm
  have hqb : q ≤ q ^ b := Nat.le_self_pow (by omega) q
  have h3N : ¬ 3 ∣ 2 * q ^ b - 3 := by
    intro hd
    have h2q : 3 ∣ 2 * q ^ b := by
      have he : 2 * q ^ b = (2 * q ^ b - 3) + 3 := by omega
      rw [he]
      exact Nat.dvd_add hd (dvd_refl 3)
    have h3qb : 3 ∣ q ^ b := Nat.Coprime.dvd_of_dvd_mul_left (by norm_num) h2q
    have h3q : 3 ∣ q := Nat.prime_three.dvd_of_dvd_pow h3qb
    exact hq0 (Nat.mod_eq_zero_of_dvd h3q)
  let m := 2*q^b-3
  let k := m.primeFactors.card
  have he : (q-1)*q^(b-1) = m.totient+2 := by rw [mul_comm,← hphi]; exact h.symm
  have ho : Odd m := Nat.odd_iff.mpr (by unfold m; omega)
  have hcong : (q-1)*q^(b-1) ≡ 2 [MOD 2^k] := by
    rw [he]
    simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr (two_power_divides_totient ho)).add_right 2
  rcases Nat.even_or_odd b with hbe | hbo
  · have hd := even_dvd q k b hq4 hb hbe hcong
    have hqs : 2^k ≤ q+1 := Nat.le_of_dvd (by omega) hd
    have hs := shifted_support q b hq hq7 hb hbe
    obtain ⟨hk,hu⟩ := controlled q b m 15 130 1579 10 hq7 hb rfl he
      (fun p => p%24 == 1 || p%24 == 5 || p%24 == 19 || p%24 == 23)
      (by intro p hp _; simpa [or_assoc] using hs p hp) (by decide) (by decide) (by decide)
      ((2^130)^10) [5,7,11,13,17,19,23,29,31,37] (by decide +kernel) (by
        intro hk
        have hqbig : 2^130 ≤ q := by
          have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 131 ≤ k from hk)
          omega
        exact Nat.pow_le_pow_left hqbig 10)
    have hlin : 2^126*b ≤ q+1 := by
      change 130 < k at hk
      change b ≤ 2+11*2^(k-130) at hu
      have hh : 0 < 2^(k-130) := by positivity
      rw [show k = 130+(k-130) by omega, pow_add] at hqs
      omega
    exact hEven q b hq hq4 hq7 hbe hb hk hd hlin hu hs h
  · have hcase : q%3 = 1 ∨ Odd b := Or.inr hbo
    have hs : ∀ p ∈ (2*q^b-3).primeFactors, p%3 = 2 := by
      intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpN : p ∣ 2 * q ^ b - 3 := Nat.dvd_of_mem_primeFactors hp
      have hp0 : p % 3 ≠ 0 := by
        intro h0
        have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
        have hp3 : p = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp h3p).symm
        exact h3N (hp3 ▸ hpN)
      have hp1 : p % 3 ≠ 1 := by
        intro h1
        have hpos : 1 ≤ p := hpp.one_lt.le
        have h31 : 3 ∣ p - 1 := Nat.dvd_of_mod_eq_zero (by omega)
        have ht : Nat.totient p ∣ Nat.totient (2 * q ^ b - 3) := Nat.totient_dvd_of_dvd hpN
        rw [Nat.totient_prime hpp] at ht
        have h3t : 3 ∣ Nat.totient (2 * q ^ b - 3) := h31.trans ht
        have hne := mod_three_ne_two hq0 hcase
        rw [← hphi, ← h] at hne
        omega
      omega
    obtain ⟨hk,hu⟩ := controlled q b m 1 32 293 76 hq7 hb rfl he
      (fun p => p%3 == 2 && p != 2) (by intro p hp hn; simp [hs p hp,hn])
      (by decide) (by decide) (by decide) (7^76) [2,5,7,11,13,17] (by decide +kernel)
      (fun _ => Nat.pow_le_pow_left hq7 76)
    have hb' : b ≤ 2^(k-25) := by
      change 32 < k at hk
      change b ≤ 2+77*2^(k-32) at hu
      have hh : 0 < 2^(k-32) := by positivity
      rw [show k-25 = 7+(k-32) by omega, pow_add]; omega
    have hs' : (∑ j ∈ (Icc 2 (2^(k-25))).filter
        (fun j : ℕ => j%2 = 1 ∧ (q-1)*q^(j-1) ≡ 2 [MOD 2^k]), j) = b := by
      rw [sum_eq_single_of_mem b (mem_filter.mpr ⟨mem_Icc.mpr ⟨hb,hb'⟩, Nat.odd_iff.mp hbo, hcong⟩)]
      intro i hi hi'
      obtain ⟨hi,hio,hid⟩ := mem_filter.mp hi
      exact (hi' (odd_unique q k i b hq4 hk (mem_Icc.mp hi).1 hb
        (Nat.odd_iff.mpr hio) hbo (mem_Icc.mp hi).2 hb' hid hcong)).elim
    have hh := hOdd q k hq hq4 hq7 hk
    dsimp only at hh
    rw [hs'] at hh
    exact hh hb rfl hs h

end OMA.R_oeis_a067843_R1_H2_R2
