import OMAReductions.R_oeis_a064097_R1_H2_R1_H2_R1
import Mathlib

/-!
For the A064097 reserve of @EN1AK, a first failure among all integers
greater than one must be the third prime in a Cunningham chain ending
at 239 modulo 240. The key step is the extra reserve at 1 modulo 3,
which excludes a composite second predecessor. Compare the slack
discussion in A064097 desk notes 77465 and 79782.
-/

namespace OMA.R_oeis_a064097_R1_H2_R1_H2_R1_H1_R1
open Real

/-- Only the sparse prime chain case above the original small-prime cutoff. -/
def H1 : Prop := ∀ a : ℕ → ℕ, a 1 = 0 →
  (∀ p : ℕ, p.Prime → a p = 1 + a (p - 1)) →
  (∀ n m : ℕ, 1 < n → 1 < m → a (n * m) = a n + a m) →
  ∀ p : ℕ, 2000000 < p → p % 240 = 239 →
    p.Prime → ((p-1)/2).Prime → ((p-3)/4).Prime →
    (a p : ℝ) + (2 - (5 / 2 : ℝ) * log 2) ≤ (5 / 2 : ℝ) * log (p : ℝ)

/-- The finite initial range needed to start the induction. -/
def H2 : Prop := ∀ a : ℕ → ℕ, a 1 = 0 →
  (∀ p : ℕ, p.Prime → a p = 1 + a (p - 1)) →
  (∀ n m : ℕ, 1 < n → 1 < m → a (n * m) = a n + a m) →
  ∀ p : ℕ, p ≤ 2000000 → p % 240 = 239 →
    p.Prime → ((p-1)/2).Prime → ((p-3)/4).Prime →
    (a p : ℝ) + (2 - (5 / 2 : ℝ) * log 2) ≤ (5 / 2 : ℝ) * log (p : ℝ)

section
variable {D : ℕ → ℝ} {b : ℝ} {n : ℕ}
    (add : ∀ x y, 1 < x → 1 < y → D (x*y) = D x + D y)
    (step : ∀ p k, Nat.Prime p → 0 < k → p = 2*k+1 → D k < D p + b)
    (ih : ∀ x, 1 < x → x < n → b ≤ D x)

include add ih in
private lemma small_prime {x : ℕ} (h : 1 < x) (le : x ≤ n) (lt : D x < 2*b) :
    x.Prime := by
  by_contra ht
  obtain ⟨u,⟨v,rfl⟩,hu,hv⟩ := Nat.exists_dvd_of_not_prime2 h ht
  have hv : 1 < v := by nlinarith
  have lu : u < n := lt_of_lt_of_le (by nlinarith) le
  have lv : v < n := lt_of_lt_of_le (by nlinarith) le
  rw [add u v hu hv] at lt
  linarith [ih u hu lu, ih v hv lv]

include add step ih in
private lemma extra (h3 : 2*b ≤ D 3) (h7 : 2*b ≤ D 7) {x : ℕ}
    (hx : 1 < x) (lx : x < n) (res : x % 3 = 1) : 2*b ≤ D x := by
  by_contra! h
  have pp := small_prime add ih hx lx.le h
  have ho : x % 2 = 1 := Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))
  let t := x/6
  have ht : x = 6*t+1 := by unfold t; omega
  by_cases h1 : t = 1
  · have h' : x = 7 := by omega
    rw [h'] at h
    exact h.not_ge h7
  have h2 : 1 < t := by omega
  have hs := step x (3*t) pp (by omega) (by omega)
  rw [add 3 t (by decide) h2] at hs
  linarith [ih t h2 (by omega)]

include add step ih in
private lemma second (h3 : 2*b ≤ D 3) (h7 : 2*b ≤ D 7) {x : ℕ}
    (lx : x < n) (res : x % 3 = 2) (lt : D x < 3*b) : x.Prime := by
  by_contra ht
  obtain ⟨u,⟨v,rfl⟩,hu,hv⟩ := Nat.exists_dvd_of_not_prime2 (show 1 < x by omega) ht
  have hv : 1 < v := by nlinarith
  have lu : u < n := by nlinarith
  have lv : v < n := by nlinarith
  have cases : u%3=1 ∨ v%3=1 := by
    rw [Nat.mul_mod] at res
    by_contra! neg
    rcases (by omega : u%3=0 ∨ u%3=2) with e|e <;>
      rcases (by omega : v%3=0 ∨ v%3=2) with f|f <;> simp [e,f] at res
  rw [add u v hu hv] at lt
  rcases cases with h|h
  · linarith [extra add step ih h3 h7 hu lu h, ih v hv lv]
  · linarith [extra add step ih h3 h7 hv lv h, ih u hu lu]

include add step ih in
private lemma chain (hb : 0 < b) (h2 : 2*b ≤ D 2) (h3 : 2*b ≤ D 3)
    (h5 : 3*b ≤ D 5) (h7 : 2*b ≤ D 7) (h11 : 3*b ≤ D 11)
    (hn : 1 < n) (hbad : D n < b) :
    n % 240 = 239 ∧ n.Prime ∧ ((n-1)/2).Prime ∧ ((n-3)/4).Prime := by
  have hp := small_prime add ih hn le_rfl (by linarith)
  have ex2 : n ≠ 2 := by rintro rfl; linarith
  have ex3 : n ≠ 3 := by rintro rfl; linarith
  have no3 : ¬ 3 ∣ n := fun h => ex3 (((Nat.dvd_prime hp).mp h).resolve_left (by decide)).symm
  obtain ⟨q,hq⟩ := hp.odd_of_ne_two ex2
  have dq : D q < 2*b := by linarith [step n q hp (by omega) hq]
  have qp := small_prime add ih (by omega : 1 < q) (by omega) dq
  have q2 : q ≠ 2 := by rintro rfl; linarith
  have q3 : q ≠ 3 := by rintro rfl; linarith
  have qnod : ¬ 3 ∣ q := fun h => q3 (((Nat.dvd_prime qp).mp h).resolve_left (by decide)).symm
  obtain ⟨r,hr⟩ := qp.odd_of_ne_two q2
  have dr : D r < 3*b := by linarith [step q r qp (by omega) hr]
  have back (x y : ℕ) (e : x=2*y+1) (h : x%3=2) : y%3=2 := by
    rw [e,Nat.add_mod,Nat.mul_mod] at h
    rcases (by omega : y%3=0 ∨ y%3=1 ∨ y%3=2) with k|k|k <;> simp [k] at h ⊢
  have qm : q%3=2 := by
    rw [Nat.dvd_iff_mod_eq_zero,hq,Nat.add_mod,Nat.mul_mod] at no3
    rcases (by omega : q%3=1 ∨ q%3=2) with k|k <;> simp [k] at no3 ⊢
  have rm := back q r hr qm
  have rp := second add step ih h3 h7 (by omega : r < n) rm dr
  have r2 : r ≠ 2 := by
    intro h
    have e : q = 5 := by omega
    rw [e] at dq
    linarith
  obtain ⟨w,hw⟩ := rp.odd_of_ne_two r2
  have dw : D w < 4*b := by linarith [step r w rp (by omega) hw]
  have wodd : ¬ 2 ∣ w := by
    rintro ⟨t,rfl⟩
    have ht : 1 < t := by
      by_contra! hh
      have e : r = 5 := by omega
      rw [e] at dr
      linarith
    have u := extra add step ih h3 h7 ht (by omega) (by omega)
    rw [add _ _ (by decide) ht] at dw
    linarith
  have w5 : ¬ 5 ∣ w := by
    rintro ⟨t,rfl⟩
    have ht : 1 < t := by
      by_contra! hh
      have e : r = 11 := by omega
      rw [e] at dr
      linarith
    rw [add _ _ (by decide) ht] at dw
    linarith [ih t ht (by omega)]
  have not5 (x) (pr : Nat.Prime x) (d : D x < 3*b) : ¬ 5 ∣ x := by
    intro h
    have e : 5 = x := ((Nat.dvd_prime pr).mp h).resolve_left (by decide)
    rw [← e] at d
    linarith
  have np := not5 n hp (by linarith)
  have nq := not5 q qp (by linarith)
  have nr := not5 r rp dr
  have ew : w % 5 = 4 := by
    rw [Nat.dvd_iff_mod_eq_zero,hw,Nat.add_mod,Nat.mul_mod] at nr
    rw [Nat.dvd_iff_mod_eq_zero,show q=4*w+3 by omega,Nat.add_mod,Nat.mul_mod] at nq
    rw [Nat.dvd_iff_mod_eq_zero,show n=8*w+7 by omega,Nat.add_mod,Nat.mul_mod] at np
    rcases (by omega : w%5=1 ∨ w%5=2 ∨ w%5=3 ∨ w%5=4) with e|e|e|e <;>
      simp [e] at nr nq np ⊢
  have e3 := back r w hw rm
  have ew30 : w % 30 = 29 := by omega
  rw [show (n-1)/2 = q by omega, show (n-3)/4 = r by omega]
  exact ⟨by omega,hp,qp,rp⟩
end

private lemma log_est {x : ℝ} (k : ℕ) (hx : 0 < x) :
    (k:ℝ) * log 2 + 1 - 2^k/x ≤ log x := by
  have t := log_le_sub_one_of_pos (div_pos (pow_pos (by norm_num : (0:ℝ)<2) k) hx)
  rw [log_div (by positivity) hx.ne', log_pow] at t
  linarith

theorem main : H1 → H2 → OMA.R_oeis_a064097_R1_H2_R1_H2_R1.H1 := by
  intro hi lo a h1 hp hm
  let b := 2 - (5/2:ℝ)*log 2
  let D := fun n : ℕ => (5/2:ℝ) * log n - (a n : ℝ)
  have a2 : a 2 = 1 := by simpa [h1] using hp 2 Nat.prime_two
  have a3 : a 3 = 2 := by rw [hp 3 (by decide), show 3-1=2 by decide, a2]
  have a4 : a 4 = 2 := by rw [show 4=2*2 by decide,hm 2 2 (by decide) (by decide),a2]
  have a5 : a 5 = 3 := by rw [hp 5 (by decide),show 5-1=4 by decide,a4]
  have a7 : a 7 = 4 := by
    rw [hp 7 (by decide),show 7-1=2*3 by decide,hm 2 3 (by decide) (by decide),a2,a3]
  have a11 : a 11 = 5 := by
    rw [hp 11 (by decide),show 11-1=2*5 by decide,hm 2 5 (by decide) (by decide),a2,a5]
  have hb : 0 < b := by unfold b; linarith [Real.log_two_lt_d9]
  have h2 : 2*b ≤ D 2 := by
    norm_num [D,b,a2]
    linarith [Real.log_two_gt_d9]
  have h3 : 2*b ≤ D 3 := by
    norm_num [D,b,a3]
    linarith [Real.log_two_gt_d9,log_est 1 (by norm_num : (0:ℝ)<3)]
  have h5 : 3*b ≤ D 5 := by
    norm_num [D,b,a5]
    linarith [Real.log_two_gt_d9,log_est 2 (by norm_num : (0:ℝ)<5)]
  have h7 : 2*b ≤ D 7 := by
    norm_num [D,b,a7]
    linarith [Real.log_two_gt_d9,log_est 2 (by norm_num : (0:ℝ)<7)]
  have h11 : 3*b ≤ D 11 := by
    norm_num [D,b,a11]
    linarith [Real.log_two_gt_d9,log_est 3 (by norm_num : (0:ℝ)<11)]
  have add : ∀ x y, 1 < x → 1 < y → D (x*y) = D x + D y := by
    intro x y hx hy
    dsimp only [D]
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity),hm x y hx hy,Nat.cast_add]
    ring
  have step : ∀ p k, Nat.Prime p → 0 < k → p = 2*k+1 → D k < D p + b := by
    intro p k pr hk e
    have eq : a (2*k) = 1+a k := by
      by_cases h : k=1
      · simp [h,h1,a2]
      rw [hm 2 k (by decide) (by omega),a2]
    have hlog := Real.log_lt_log (by positivity : 0 < (2:ℝ)*k)
      (by exact_mod_cast (show 2*k < p by omega) : (2:ℝ)*k < p)
    rw [Real.log_mul (by norm_num) (by positivity)] at hlog
    dsimp only [D,b]
    rw [hp p pr,show p-1=2*k by omega,eq]
    push_cast
    linarith
  have allD (n : ℕ) : 1 < n → b ≤ D n := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      by_contra! hbad
      obtain ⟨r,p,q,s⟩ := chain add step (fun x hx lx => ih x lx hx)
        hb h2 h3 h5 h7 h11 hn hbad
      have hh := if h : 2000000 < n then hi a h1 hp hm n h r p q s
        else lo a h1 hp hm n (by omega) r p q s
      dsimp only [D,b] at hbad
      linarith
  intro m hm1 _ _
  have := allD m hm1
  dsimp only [D,b] at this
  linarith

end OMA.R_oeis_a064097_R1_H2_R1_H2_R1_H1_R1
