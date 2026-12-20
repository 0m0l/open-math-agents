import OMAReductions.R_oeis_a352968_R2
import Mathlib

/-!
# Prime multipliers and prefix coverage in Scott Shannon's A352968

At a prime q in position i ≥ 4 write the minimum of the preceding two
terms as c q, and the next two terms as q r and q s. We prove that
2 ≤ r < s, and every positive integer below s occurs by position i + 3.
In particular, a positive answer to the question on OEIS A352968 about
unbounded ratios immediately after primes would imply the permutation
conjecture. Unbounded second ratios alone would also suffice.

A second certificate uses the missing products q d with 2 ≤ d ≤ c.
If m ≥ 2 is still absent just before q, then each power m^j (j ≥ 1)
in this interval contributes a missing product. With h missing products
this forces c < m^(h+1). This argument even works for composite q.

The two open estimates below allow the large multipliers to be on
either side. Only strict incoming records need a bound on missing
products. Together they imply the entire permutation conjecture and
therefore the requested strict-peak step of R2. We also give a local
restriction on hypothetical omitted primes and a checked example
where the double is a strict peak long before the prime appears.
-/

namespace Shannon
open OMA.S_oeis_a352968 OMA.R_oeis_a352968_R2

/- At a strict peak the terms two steps before and one step after are coprime. -/
theorem peak_shared_prime {n : ℕ} (hl : a (n+3) < a (n+4)) :
    ∃ p : ℕ, p.Prime ∧ p ∣ a (n+3) ∧ p ∣ a (n+5) := by
  obtain ⟨p,hp,hd,hv,_⟩ := controlling_prime (n+1)
  change p ∣ min (a (n+3)) (a (n+4)) at hd
  rw [min_eq_left hl.le] at hd
  exact ⟨p,hp,hd,hv⟩

theorem peak_rise {n : ℕ} (hl : a (n+3) < a (n+4)) (hr : a (n+5) < a (n+4)) :
    a (n+2) < a (n+3) ∧ Nat.Coprime (a (n+2)) (a (n+5)) := by
  have fresh : a (n+5) ∉ terms n := by
    intro h
    obtain ⟨i,hi,hi',he⟩ := hist_iff.mp h
    exact distinct hi (by omega : i < n+5) he
  have noShare (p : ℕ) (hp : p.Prime) (hv : p ∣ a (n+5))
      (hd : p ∣ min (a (n+2)) (a (n+3))) : False :=
    hr.not_ge (prime_eligible hp (positive (by omega)) fresh hd hv)
  have rise : a (n+2) < a (n+3) := by
    by_contra! h
    obtain ⟨p,hp,hd,hv⟩ := peak_shared_prime hl
    exact noShare p hp hv (by rwa [min_eq_right h])
  refine ⟨rise, Nat.coprime_of_dvd fun p hp hd hv => noShare p hp hv ?_⟩
  rwa [min_eq_left rise.le]

theorem peak_not_dvd {n : ℕ} (hl : a (n+3) < a (n+4)) (hr : a (n+5) < a (n+4)) :
    ¬ a (n+5) ∣ a (n+2) := by
  intro h
  obtain ⟨p,hp,_,hv⟩ := peak_shared_prime hl
  have hd := Nat.dvd_gcd (hv.trans h) hv
  rw [(peak_rise hl hr).2.gcd_eq_one] at hd
  exact hp.not_dvd_one hd

theorem peak_odd {n : ℕ} (hl : a (n+3) < a (n+4)) (hr : a (n+5) < a (n+4))
    (he : Even (a (n+2))) : Odd (a (n+5)) := by
  rw [← Nat.not_even_iff_odd]
  intro h
  have hd := Nat.dvd_gcd (even_iff_two_dvd.mp he) (even_iff_two_dvd.mp h)
  rw [(peak_rise hl hr).2.gcd_eq_one] at hd
  exact Nat.prime_two.not_dvd_one hd

/- Apply this to the double of a hypothetically missing prime. -/
/-- The four terms around the double of any omitted prime have a forced pattern. -/
theorem omitted_prime_window {p : ℕ} (hp : p.Prime) (hlarge : 5 ≤ p)
    (miss : ∀ i, 1 ≤ i → a i ≠ p) :
    ∃ n : ℕ, a (n+4) = 2*p ∧ a (n+2) < a (n+3) ∧ a (n+3) < 2*p ∧
      a (n+5) < 2*p ∧ Even (a (n+2)) ∧ Odd (a (n+5)) ∧
      Nat.Coprime (a (n+2)) (a (n+5)) ∧
      ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ∣ a (n+3) ∧ ℓ ∣ a (n+5) := by
  obtain ⟨i,hi,he,hl,hr⟩ := missing_prime_peak hp hlarge miss
  have hi4 : 4 ≤ i := by
    by_contra! h
    interval_cases i <;> simp only [a_two,a_three] at he <;> omega
  obtain ⟨n,rfl⟩ : ∃ n, i = n+4 := ⟨i-4,by omega⟩
  change a (n+3) < 2*p at hl
  change a (n+5) < 2*p at hr
  have left := hl.trans_eq he.symm
  have right := hr.trans_eq he.symm
  obtain ⟨rise,hcop⟩ := peak_rise left right
  obtain ⟨q,hq,hctrl,hval,j,hj,_,hjv⟩ := controlling_prime n
  rw [he] at hval
  have eq : q = 2 := by
    rcases hq.dvd_mul.mp hval with h|h
    · exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h
    · exact (miss j hj (hjv.trans ((Nat.prime_dvd_prime_iff_eq hq hp).mp h))).elim
  rw [eq,min_eq_left rise.le] at hctrl
  have hev := even_iff_two_dvd.mpr hctrl
  exact ⟨n,he,rise,hl,hr,hev,peak_odd left right hev,hcop,peak_shared_prime left⟩

/- The strict peak 26 in position 21 precedes the first 13 by eighteen steps. -/
theorem finite_step {n : ℕ} {L : List ℕ} (ht : terms n = L) (x : ℕ)
    (ok : 0 < x ∧ x ∉ L ∧ 1 < x.gcd (min (L.getD 1 0) (L.getD 0 0)))
    (least : ∀ i : Fin x, 0 < i.val → i.val ∉ L →
      ¬ 1 < i.val.gcd (min (L.getD 1 0) (L.getD 0 0))) :
    terms (n+1) = x :: L := by
  have hs := selected n
  rw [← (get_pair n).2, ← (get_pair n).1, a_add_four, ht] at hs
  rw [terms, ht]
  have he : OMA.S_oeis_a352968.next L = x := by
    apply le_antisymm
    · exact Nat.sInf_le (s := {k : ℕ | 0 < k ∧ k ∉ L ∧
        1 < k.gcd (min (L.getD 1 0) (L.getD 0 0))}) ok
    · by_contra! h
      exact least ⟨_,h⟩ hs.1 hs.2.1 hs.2.2
  rw [he]

set_option maxHeartbeats 4000000 in
theorem finite_prefix : terms 38 = [65, 52, 13, 39, 68, 51, 17, 38, 34, 32, 42, 40, 35, 25, 36, 30, 27, 44, 33, 11, 26, 22, 16, 24, 28, 21, 7, 14, 18, 20, 15, 5, 12, 10, 9, 8, 6, 4, 3, 2, 1] := by
  have t0 : terms 0 = [3,2,1] := rfl
  have t1 := finite_step t0 4 (by decide +kernel) (by decide +kernel)
  have t2 := finite_step t1 6 (by decide +kernel) (by decide +kernel)
  have t3 := finite_step t2 8 (by decide +kernel) (by decide +kernel)
  have t4 := finite_step t3 9 (by decide +kernel) (by decide +kernel)
  have t5 := finite_step t4 10 (by decide +kernel) (by decide +kernel)
  have t6 := finite_step t5 12 (by decide +kernel) (by decide +kernel)
  have t7 := finite_step t6 5 (by decide +kernel) (by decide +kernel)
  have t8 := finite_step t7 15 (by decide +kernel) (by decide +kernel)
  have t9 := finite_step t8 20 (by decide +kernel) (by decide +kernel)
  have t10 := finite_step t9 18 (by decide +kernel) (by decide +kernel)
  have t11 := finite_step t10 14 (by decide +kernel) (by decide +kernel)
  have t12 := finite_step t11 7 (by decide +kernel) (by decide +kernel)
  have t13 := finite_step t12 21 (by decide +kernel) (by decide +kernel)
  have t14 := finite_step t13 28 (by decide +kernel) (by decide +kernel)
  have t15 := finite_step t14 24 (by decide +kernel) (by decide +kernel)
  have t16 := finite_step t15 16 (by decide +kernel) (by decide +kernel)
  have t17 := finite_step t16 22 (by decide +kernel) (by decide +kernel)
  have t18 := finite_step t17 26 (by decide +kernel) (by decide +kernel)
  have t19 := finite_step t18 11 (by decide +kernel) (by decide +kernel)
  have t20 := finite_step t19 33 (by decide +kernel) (by decide +kernel)
  have t21 := finite_step t20 44 (by decide +kernel) (by decide +kernel)
  have t22 := finite_step t21 27 (by decide +kernel) (by decide +kernel)
  have t23 := finite_step t22 30 (by decide +kernel) (by decide +kernel)
  have t24 := finite_step t23 36 (by decide +kernel) (by decide +kernel)
  have t25 := finite_step t24 25 (by decide +kernel) (by decide +kernel)
  have t26 := finite_step t25 35 (by decide +kernel) (by decide +kernel)
  have t27 := finite_step t26 40 (by decide +kernel) (by decide +kernel)
  have t28 := finite_step t27 42 (by decide +kernel) (by decide +kernel)
  have t29 := finite_step t28 32 (by decide +kernel) (by decide +kernel)
  have t30 := finite_step t29 34 (by decide +kernel) (by decide +kernel)
  have t31 := finite_step t30 38 (by decide +kernel) (by decide +kernel)
  have t32 := finite_step t31 17 (by decide +kernel) (by decide +kernel)
  have t33 := finite_step t32 51 (by decide +kernel) (by decide +kernel)
  have t34 := finite_step t33 68 (by decide +kernel) (by decide +kernel)
  have t35 := finite_step t34 39 (by decide +kernel) (by decide +kernel)
  have t36 := finite_step t35 13 (by decide +kernel) (by decide +kernel)
  have t37 := finite_step t36 52 (by decide +kernel) (by decide +kernel)
  have t38 := finite_step t37 65 (by decide +kernel) (by decide +kernel)
  exact t38

theorem finite_values :
    a 20 = 22 ∧ a 21 = 26 ∧ a 22 = 11 ∧ a 37 = 68 ∧ a 38 = 39 ∧ a 39 = 13 ∧ a 40 = 52 ∧ a 41 = 65 := by
  rw [a_eq 38 20 (by decide) (by decide),
      a_eq 38 21 (by decide) (by decide),
      a_eq 38 22 (by decide) (by decide),
      a_eq 38 37 (by decide) (by decide),
      a_eq 38 38 (by decide) (by decide),
      a_eq 38 39 (by decide) (by decide),
      a_eq 38 40 (by decide) (by decide),
      a_eq 38 41 (by decide) (by decide), finite_prefix]
  decide +kernel

theorem thirteen_peak : Nat.Prime 13 ∧ a 21 = 2 * 13 ∧ a 20 < a 21 ∧
    a 22 < a 21 ∧ a 39 = 13 ∧ (∀ i : ℕ, 1 ≤ i → i < 39 → a i ≠ 13) := by
  obtain ⟨h20,h21,h22,_,_,h39,_,_⟩ := finite_values
  refine ⟨by decide, h21, by omega, by omega, h39, ?_⟩
  intro i hi hi'
  rw [← h39]
  exact distinct hi hi'

/- A product used before a factor forces exhaustion along a prime of the other factor. -/
theorem absent_factor_exhaustion {n q d : ℕ} (hq : 1 < q) (hu : q ∉ terms n)
    (hd : 1 < d) (hm : q*d ∈ terms n) :
    ∃ k ℓ : ℕ, k < n ∧ a (k+4) = q*d ∧ ℓ.Prime ∧ ℓ ∣ d ∧
      ℓ ∣ min (a (k+2)) (a (k+3)) ∧
      ∀ v : ℕ, 0 < v → v < q*d → ℓ ∣ v → v ∈ terms k := by
  obtain ⟨i, hi, hib, hv⟩ := hist_iff.mp hm
  have hbig : 4 ≤ q*d := Nat.mul_le_mul hq hd
  have hlow : 4 ≤ i := by
    by_contra! h
    interval_cases i <;> simp only [a_one, a_two, a_three] at hv <;> omega
  obtain ⟨k,rfl⟩ : ∃ k, i = k+4 := ⟨i-4, by omega⟩
  obtain ⟨ℓ, hp, hc, hdiv, _⟩ := controlling_prime k
  rw [hv] at hdiv
  have hld : ℓ ∣ d := by
    rcases hp.dvd_mul.mp hdiv with h | h
    · have hnew : q ∉ terms k := by
        intro hmem
        obtain ⟨j,hj,hjb,hjv⟩ := hist_iff.mp hmem
        exact hu (hist_iff.mpr ⟨j,hj,by omega,hjv⟩)
      have hqp : 0 < q := by omega
      have hlt : q < q*d := by simpa using Nat.mul_lt_mul_of_pos_left hd hqp
      exact (hlt.not_ge (hv ▸ prime_eligible hp hqp hnew hc h : q*d ≤ q)).elim
    · exact h
  refine ⟨k, ℓ, by omega, hv, hp, hld, hc, ?_⟩
  intro v hvp hsmall hlv
  by_contra hnew
  exact hsmall.not_ge (hv ▸ prime_eligible hp hvp hnew hc hlv : q*d ≤ v)

theorem general_exhaustion {n q d : ℕ} (hq : 1 < q) (he : a (n+4) = q)
    (hd : 1 < d) (hm : q*d ∈ terms (n+1)) :
    ∃ k ℓ : ℕ, k < n ∧ a (k+4) = q*d ∧ ℓ.Prime ∧ ℓ ∣ d ∧
      ℓ ∣ min (a (k+2)) (a (k+3)) ∧
      ∀ v : ℕ, 0 < v → v < q*d → ℓ ∣ v → v ∈ terms k := by
  have hu := (selected n).2.1
  rw [he] at hu
  apply absent_factor_exhaustion hq hu hd
  change q*d ∈ next (terms n) :: terms n at hm
  rcases List.mem_cons.mp hm with h|h
  · rw [← a_add_four, he] at h
    have hlt : q < q*d := by simpa using Nat.mul_lt_mul_of_pos_left hd (show 0 < q by omega)
    exact (hlt.ne h.symm).elim
  · exact h

theorem general_history {n q d : ℕ} (hq : 1 < q) (he : a (n+4) = q)
    (hd : 1 ≤ d) (hm : q*d ∈ terms (n+1)) : d ∈ terms n := by
  rcases hd.eq_or_lt with h | h
  · exact hist_iff.mpr ⟨1, le_rfl, by omega, a_one.trans h⟩
  obtain ⟨k, ℓ, hk, _, _, hl, _, hall⟩ := general_exhaustion hq he h hm
  have hlt : d < q*d := by simpa using Nat.mul_lt_mul_of_pos_right hq hd
  obtain ⟨i, hi, hib, hv⟩ := hist_iff.mp (hall d hd hlt hl)
  exact hist_iff.mpr ⟨i, hi, by omega, hv⟩

theorem product_holes {n u v : ℕ} (hu : 2 ≤ u) (hv : 2 ≤ v)
    (hu' : u ∉ terms n) (hv' : v ∉ terms n) : u*v ∉ terms n := by
  intro h
  obtain ⟨k,ℓ,hk,_,_,hl,_,hall⟩ := absent_factor_exhaustion hu hu' hv h
  have hvp : 0 < v := by omega
  have hlt : v < u*v := by simpa using Nat.mul_lt_mul_of_pos_right (show 1 < u from hu) hvp
  obtain ⟨i,hi,hb,ha⟩ := hist_iff.mp (hall v hvp hlt hl)
  exact hv' (hist_iff.mpr ⟨i,hi,by omega,ha⟩)

theorem positive_power_holes {n m : ℕ} (hm : 0 < m) (hu : m ∉ terms n)
    {j : ℕ} (hj : 1 ≤ j) : m^j ∉ terms n := by
  have hbig : 2 ≤ m := by
    by_contra! h
    exact hu (hist_iff.mpr ⟨1,le_rfl,by omega,by rw [a_one]; omega⟩)
  induction j, hj using Nat.le_induction with
  | base => simpa using hu
  | succ j hj ih =>
    rw [pow_succ]
    have hle : m ≤ m^j := by simpa using Nat.pow_le_pow_right hm hj
    exact product_holes (hbig.trans hle) hbig ih hu

/- Identify the first two unused multiples of a prime. -/
theorem prime_followers {n q : ℕ} (hq : q.Prime) (he : a (n+4) = q) :
    ∃ r s : ℕ, 2 ≤ r ∧ r < s ∧ a (n+5) = q*r ∧ a (n+6) = q*s ∧
      (∀ d : ℕ, 1 ≤ d → d < r → q*d ∈ terms (n+1)) ∧
      (∀ d : ℕ, 1 ≤ d → d < s → d ≠ r → q*d ∈ terms (n+1)) := by
  have c₁ : min (a (n+3)) (a (n+4)) = q := by
    rw [he, min_eq_right (lt_min_iff.mp (prime_step_drops he hq)).2.le]
  obtain ⟨r,hr⟩ := step_prime_controller (n:=n+1) hq c₁
  change a (n+5) = q*r at hr
  have fresh := distinct (i:=n+4) (j:=n+5) (by omega) (by omega)
  rw [he, hr] at fresh
  have rp : 2 ≤ r := by
    by_contra! h
    have pos := positive (i:=n+5) (by omega)
    rw [hr] at pos
    interval_cases r <;> simp_all only [mul_zero, lt_self_iff_false, mul_one, ne_eq, not_true_eq_false]
  have c₂ : min (a (n+4)) (a (n+5)) = q := by
    rw [he, hr, min_eq_left (Nat.le_mul_of_pos_right q (by omega))]
  obtain ⟨s,hs⟩ := step_prime_controller (n:=n+2) hq c₂
  change a (n+6) = q*s at hs
  have prior {k t : ℕ} (hc : min (a (k+2)) (a (k+3)) = q)
      (ht : a (k+4) = q*t) (d : ℕ) (hd : 1 ≤ d) (hlt : d < t) : q*d ∈ terms k := by
    by_contra hn
    have hb := prime_eligible (n:=k) hq (Nat.mul_pos hq.pos hd) hn
      (by rw [hc]) (dvd_mul_right q d)
    rw [ht] at hb
    exact (Nat.mul_lt_mul_of_pos_left hlt hq.pos).not_ge hb
  have first := prior (k:=n+1) (t:=r) c₁ hr
  have sp : 1 ≤ s := by
    have pos := positive (i:=n+6) (by omega)
    rw [hs] at pos
    exact Nat.pos_of_mul_pos_left pos
  refine ⟨r,s,rp,?_,hr,hs,first,?_⟩
  · rcases lt_trichotomy r s with h|h|h
    · exact h
    · exact (distinct (i:=n+5) (j:=n+6) (by omega) (by omega)
        (by rw [hr,hs,h])).elim
    · have hm := first s sp h
      rw [← hs] at hm
      exact ((selected (n+2)).2.1 (List.mem_cons_of_mem _ hm)).elim
  · intro d hd hlt hne
    have hm := prior (k:=n+2) (t:=s) c₂ hs d hd hlt
    change q*d ∈ next (terms (n+1)) :: terms (n+1) at hm
    rcases List.mem_cons.mp hm with h|h
    · rw [← a_add_four, show a (n+1+4) = q*r from hr] at h
      exact (hne (Nat.eq_of_mul_eq_mul_left hq.pos h)).elim
    · exact h

theorem prime_follower_le {n q r : ℕ} (hq : q.Prime) (he : a (n+4) = q)
    (hr : a (n+5) = q*r) : r ≤ q := by
  have c : min (a (n+3)) (a (n+4)) = q := by
    rw [he, min_eq_right (lt_min_iff.mp (prime_step_drops he hq)).2.le]
  have fresh : q*q ∉ terms (n+1) := by
    intro hm
    obtain ⟨i,hi,hb,ha⟩ := hist_iff.mp hm
    have big : 3 < q*q := by nlinarith [hq.two_le]
    have low : 4 ≤ i := by
      by_contra! h
      interval_cases i <;> simp [a_one,a_two,a_three] at ha <;> omega
    obtain ⟨k,rfl⟩ : ∃ k, i = k+4 := ⟨i-4,by omega⟩
    have lt : k+4 < n+4 := by
      have ne : k+4 ≠ n+4 := by
        intro e
        rw [e,he] at ha
        nlinarith [hq.two_le]
      omega
    obtain ⟨p,hp,_,hd,j,hj,hjb,hv⟩ := controlling_prime k
    rw [ha] at hd
    have eq := ((Nat.dvd_prime hq).mp ((hp.dvd_mul.mp hd).elim id id)).resolve_left hp.ne_one
    exact distinct (i:=j) (j:=n+4) hj (by omega) (hv.trans (eq.trans he.symm))
  have hb := prime_eligible (n:=n+1) hq (Nat.mul_pos hq.pos hq.pos) fresh
    (by rw [show min (a (n+1+2)) (a (n+1+3)) = q from c]) (dvd_mul_right q q)
  exact Nat.le_of_mul_le_mul_left (hr.symm.trans_le hb) hq.pos

/- The first multiplier is the only possible exception, and is forced within one more step. -/
theorem missing_first_cofactor {n q r s : ℕ} (hq : q.Prime) (he : a (n+4)=q)
    (hr : a (n+5)=q*r) (hs : a (n+6)=q*s) (hn : r ∉ terms (n+3)) :
    a (n+7) = r := by
  obtain ⟨u,v,hu,huv,h₁,h₂,prior,_⟩ := prime_followers hq he
  have er := Nat.eq_of_mul_eq_mul_left hq.pos (h₁.symm.trans hr)
  have es := Nat.eq_of_mul_eq_mul_left hq.pos (h₂.symm.trans hs)
  subst u
  subst v
  have ctrl : min (a (n+5)) (a (n+6)) = q*r := by
    rw [hr,hs,min_eq_left (Nat.mul_le_mul_left q huv.le)]
  have upper : a (n+7) ≤ r := by
    apply eligible (n:=n+3) (by omega) hn
    change 1 < r.gcd (min (a (n+5)) (a (n+6)))
    rw [ctrl,Nat.gcd_eq_left (dvd_mul_left r q)]
    exact hu
  apply upper.eq_or_lt.resolve_right
  intro h
  have pos := positive (i:=n+7) (by omega)
  obtain ⟨i,hi,hb,hv⟩ := hist_iff.mp (general_history hq.one_lt he pos (prior _ pos h))
  exact distinct hi (show i < n+7 by omega) hv

theorem covered_before_second {n q r s : ℕ} (hq : q.Prime) (he : a (n+4)=q)
    (hr : a (n+5)=q*r) (hs : a (n+6)=q*s) :
    ∀ d : ℕ, 1 ≤ d → d < s → d ∈ terms (n+4) := by
  intro d hd hlt
  by_cases eq : d = r
  · subst d
    by_cases hm : r ∈ terms (n+3)
    · obtain ⟨i,hi,hb,hv⟩ := hist_iff.mp hm
      exact hist_iff.mpr ⟨i,hi,by omega,hv⟩
    exact hist_iff.mpr ⟨n+7,by omega,by omega,missing_first_cofactor hq he hr hs hm⟩
  obtain ⟨u,v,_,_,h₁,h₂,_,prior⟩ := prime_followers hq he
  have er := Nat.eq_of_mul_eq_mul_left hq.pos (h₁.symm.trans hr)
  have es := Nat.eq_of_mul_eq_mul_left hq.pos (h₂.symm.trans hs)
  subst u
  subst v
  obtain ⟨i,hi,hb,hv⟩ := hist_iff.mp (general_history hq.one_lt he hd (prior d hd hlt eq))
  exact hist_iff.mpr ⟨i,hi,by omega,hv⟩

/- Recover the incoming multiplier and a prime controlling its entry. -/
theorem prime_before {n q c : ℕ} (hq : q.Prime) (he : a (n+4) = q)
    (hc : c = min (a (n+2)) (a (n+3)) / q) :
    2 ≤ c ∧ c*q = min (a (n+2)) (a (n+3)) ∧ c*q ∈ terms n ∧ c ∈ terms n ∧
      ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ∣ c ∧ ∀ v : ℕ, 0 < v → v < c*q → ℓ ∣ v → v ∈ terms n := by
  obtain ⟨p,hp,hmin,hdiv,_⟩ := controlling_prime n
  rw [he] at hdiv
  have hpq := (Nat.prime_dvd_prime_iff_eq hp hq).mp hdiv
  subst p
  have eq : c*q = min (a (n+2)) (a (n+3)) := by
    rw [hc, Nat.div_mul_cancel hmin]
  have big : 1 < c := by
    have h := prime_step_drops he hq
    rw [← eq] at h
    exact Nat.lt_of_mul_lt_mul_right (by simpa using h : 1*q < c*q)
  have hm : c*q ∈ terms n := by
    rw [eq]
    rcases min_choice (a (n+2)) (a (n+3)) with h|h <;> rw [h] <;>
      exact mem_terms n _ (by omega) (by omega)
  have hm' : q*c ∈ terms (n+1) := by
    rw [mul_comm]
    exact List.mem_cons_of_mem _ hm
  refine ⟨big, eq, hm, general_history hq.one_lt he (by omega) hm', ?_⟩
  obtain ⟨k,ℓ,hk,_,hl,hd,_,hall⟩ := general_exhaustion hq.one_lt he big hm'
  refine ⟨ℓ,hl,hd,?_⟩
  intro v hv hlt hld
  rw [mul_comm] at hlt
  obtain ⟨i,hi,hb,hai⟩ := hist_iff.mp (hall v hv hlt hld)
  exact hist_iff.mpr ⟨i,hi,by omega,hai⟩

theorem prime_before_followers {n q c r s : ℕ} (hq : q.Prime) (he : a (n+4) = q)
    (hc : c = min (a (n+2)) (a (n+3)) / q)
    (hr : a (n+5) = q*r) (hs : a (n+6) = q*s) :
    c ≠ r ∧ c ≠ s ∧ ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ∣ c ∧
      (r < c → ¬ ℓ ∣ r) ∧ (s < c → ¬ ℓ ∣ s) := by
  obtain ⟨_,_,hm,_,ℓ,hl,hd,hall⟩ := prime_before hq he hc
  have aux {i t : ℕ} (hi : n+4 < i) (ht : a i = q*t) :
      c ≠ t ∧ (t < c → ¬ ℓ ∣ t) := by
    have fresh : q*t ∉ terms n := by
      intro h
      obtain ⟨j,hj,hb,hv⟩ := hist_iff.mp h
      exact distinct hj (show j < i by omega) (hv.trans ht.symm)
    constructor
    · intro h
      apply fresh
      rwa [← h, mul_comm]
    · intro hlt hdiv
      apply fresh
      apply hall
      · rw [← ht]
        exact positive (by omega)
      · rw [mul_comm c]
        exact Nat.mul_lt_mul_of_pos_left hlt hq.pos
      · exact dvd_mul_of_dvd_right hdiv _
  have ar := aux (by omega) hr
  have as' := aux (by omega) hs
  exact ⟨ar.1,as'.1,ℓ,hl,hd,ar.2,as'.2⟩

theorem prime_before_small {n q c r : ℕ} (hq : q.Prime) (he : a (n+4) = q)
    (hc : c = min (a (n+2)) (a (n+3)) / q) (hr : a (n+5) = q*r) :
    (c = 2 → 3 ≤ r) ∧ (c = 3 → r = 2 ∨ 4 ≤ r) ∧ (c = 4 → r = 3 ∨ 5 ≤ r) := by
  obtain ⟨t,s,ht,_,het,hs,_⟩ := prime_followers hq he
  have htr := Nat.eq_of_mul_eq_mul_left hq.pos (het.symm.trans hr)
  obtain ⟨hne,_,ℓ,hl,hd,havoid,_⟩ := prime_before_followers hq he hc hr hs
  refine ⟨by omega, by omega, ?_⟩
  intro h4
  have h2 : ℓ ∣ 2 := by
    rw [h4, show (4 : ℕ) = 2*2 by decide] at hd
    exact (hl.dvd_mul.mp hd).elim id id
  by_cases h : r = 2
  · exact (havoid (by omega) (h ▸ h2)).elim
  · omega

/- An omitted integer excludes a geometric progression of products. -/
theorem supported_holes {n q m d : ℕ} (hq : 1 < q) (he : a (n+4) = q)
    (hm : 0 < m) (hu : m ∉ terms n) (hd : 1 < d) (hlt : m < q*d)
    (hs : ∀ p : ℕ, p.Prime → p ∣ d → p ∣ m) : q*d ∉ terms (n+1) := by
  intro h
  obtain ⟨k,p,hk,_,hp,hpd,_,hall⟩ := general_exhaustion hq he hd h
  obtain ⟨i,hi,hb,ha⟩ := hist_iff.mp (hall m hm hlt (hs p hp hpd))
  exact hu (hist_iff.mpr ⟨i,hi,by omega,ha⟩)

theorem divisor_power_holes {n q m b j : ℕ} (hq : 1 < q) (he : a (n+4) = q)
    (hm : 0 < m) (hu : m ∉ terms n) (hb : 1 < b) (hd : b ∣ m)
    (hj : 1 ≤ j) (hlt : m < q*b^j) : q*b^j ∉ terms (n+1) := by
  have hb' : b ≤ b^j := by
    simpa using Nat.pow_le_pow_right (show 0 < b by omega) hj
  exact supported_holes hq he hm hu (hb.trans_le hb') hlt
    (fun _ hp h => dvd_trans (hp.dvd_of_dvd_pow h) hd)

theorem power_holes {n q m : ℕ} (hq : 1 < q) (he : a (n+4) = q)
    (hm : 2 ≤ m) (hu : m ∉ terms n) {j : ℕ} (hj : 1 ≤ j) :
    q * m^j ∉ terms (n+1) := by
  have hmp : 0 < m := by omega
  have hle : m ≤ m^j := by simpa using Nat.pow_le_pow_right hmp hj
  apply divisor_power_holes hq he hmp hu hm (dvd_refl m) hj
  exact hle.trans_lt (by simpa using Nat.mul_lt_mul_of_pos_right hq (pow_pos hmp j))

theorem prime_factor_power_holes {n q m ℓ : ℕ} (hq : 1 < q) (he : a (n+4) = q)
    (hm : 0 < m) (hu : m ∉ terms n) (hlt : m < q) (hl : ℓ.Prime) (hd : ℓ ∣ m)
    {j : ℕ} (hj : 1 ≤ j) : q*ℓ^j ∉ terms (n+1) :=
  divisor_power_holes hq he hm hu hl.one_lt hd hj
    (hlt.trans_le (Nat.le_mul_of_pos_right q (pow_pos hl.pos j)))

/- Count powers in a finite set, using disjointness for distinct primes. -/
theorem geometric_holes {m c : ℕ} (hm : 2 ≤ m) (D : Finset ℕ)
    (h : ∀ j : ℕ, 1 ≤ j → m^j ≤ c → m^j ∈ D) : c < m^(D.card+1) := by
  by_contra! hc
  have mono : StrictMono (fun j : ℕ => m^j) := pow_right_strictMono₀ hm
  have sub : (Finset.Icc 1 (D.card+1)).image (fun j => m^j) ⊆ D := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hj
    exact h j lo ((mono.monotone hi).trans hc)
  have bound := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ mono.injective, Nat.card_Icc] at bound
  omega

theorem two_prime_holes {p q c k l : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (D : Finset ℕ) (h : ∀ j : ℕ, 1 ≤ j → p^j ≤ c → p^j ∈ D)
    (g : ∀ j : ℕ, 1 ≤ j → q^j ≤ c → q^j ∈ D) (hk : p^k ≤ c) (hl : q^l ≤ c) :
    (Finset.Icc 1 k).card + (Finset.Icc 1 l).card ≤ D.card := by
  have mp : StrictMono (fun j : ℕ => p^j) := pow_right_strictMono₀ hp.one_lt
  have mq : StrictMono (fun j : ℕ => q^j) := pow_right_strictMono₀ hq.one_lt
  have hd : Disjoint ((Finset.Icc 1 k).image (fun j => p^j))
      ((Finset.Icc 1 l).image (fun j => q^j)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,he⟩ := Finset.mem_image.mp hy
    have dvd : p ∣ q^j := he.symm ▸ dvd_pow_self p (Nat.ne_of_gt (Finset.mem_Icc.mp hi).1)
    exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow dvd))
  rw [← Finset.card_image_of_injective (Finset.Icc 1 k) mp.injective,
      ← Finset.card_image_of_injective (Finset.Icc 1 l) mq.injective,
      ← Finset.card_union_of_disjoint hd]
  apply Finset.card_le_card
  intro x hx
  rcases Finset.mem_union.mp hx with hx|hx
  · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hj
    exact h j lo ((mp.monotone hi).trans hk)
  · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hj
    exact g j lo ((mq.monotone hi).trans hl)

/- Finite certificates for coverage and their asymptotic consequences. -/
/-- A finite certificate. A short enough list of missing cofactors forces m
to occur before q itself, for any choice of cutoff c. -/
theorem covered_by_hole_count {n q m c : ℕ} (hq : 1 < q) (he : a (n+4) = q)
    (hm : 2 ≤ m)
    (h : m ^ (((Finset.Icc 2 c).filter (fun d => q*d ∉ terms (n+1))).card + 1) ≤ c) :
    m ∈ terms n := by
  by_contra hu
  apply h.not_gt
  refine geometric_holes hm _ ?_
  intro j hj hjc
  have hle : m ≤ m^j := by simpa using Nat.pow_le_pow_right (show 0 < m by omega) hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm.trans hle, hjc⟩,
    power_holes hq he hm hu hj⟩

theorem two_divisor_obstruction {n q m p r c k l : ℕ} (hq : 1 < q) (he : a (n+4) = q)
    (hm : 0 < m) (hu : m ∉ terms n) (hlt : m < q)
    (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r) (hpm : p ∣ m) (hrm : r ∣ m)
    (hk : p^k ≤ c) (hl : r^l ≤ c) :
    k + l ≤ ((Finset.Icc 2 c).filter (fun d => q*d ∉ terms (n+1))).card := by
  have aux (b : ℕ) (hb : b.Prime) (hd : b ∣ m) (j : ℕ) (hj : 1 ≤ j) (hjc : b^j ≤ c) :
      b^j ∈ (Finset.Icc 2 c).filter (fun d => q*d ∉ terms (n+1)) := by
    have hle : b ≤ b^j := by simpa using Nat.pow_le_pow_right hb.pos hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb.two_le.trans hle,hjc⟩,
      prime_factor_power_holes hq he hm hu hlt hb hd hj⟩
  simpa [Nat.card_Icc] using two_prime_holes hp hr hne _ (aux p hp hpm) (aux r hr hrm) hk hl

/-- The second post-prime multiplier alone gives a prefix certificate. -/
theorem covered_by_jump {n m : ℕ} (hq : (a (n+4)).Prime) (hm : 1 ≤ m)
    (h : m < a (n+6) / a (n+4)) : m ∈ terms (n+4) := by
  obtain ⟨r,s,_,_,hr,hs,_⟩ := prime_followers hq rfl
  rw [hs, Nat.mul_div_cancel_left _ hq.pos] at h
  exact covered_before_second hq rfl hr hs m hm h

theorem permutation_of_second_unbounded
    (h : ∀ B : ℕ, ∃ n : ℕ, (a (n+4)).Prime ∧ B < a (n+6) / a (n+4)) :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  refine ⟨fun _ hi => positive hi,fun _ hi _ hj he => equal_index hi hj he, ?_⟩
  intro m hm
  obtain ⟨n,hq,hj⟩ := h m
  obtain ⟨i,hi,_,he⟩ := hist_iff.mp (covered_by_jump hq hm hj)
  exact ⟨i,hi,he⟩

theorem permutation_of_first_unbounded
    (h : ∀ B : ℕ, ∃ n : ℕ, (a (n+4)).Prime ∧ B < a (n+5) / a (n+4)) :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  apply permutation_of_second_unbounded
  intro B
  obtain ⟨n,hq,hj⟩ := h B
  obtain ⟨r,s,_,hrs,hr,hs,_⟩ := prime_followers hq rfl
  rw [hr, Nat.mul_div_cancel_left _ hq.pos] at hj
  exact ⟨n,hq,by rw [hs, Nat.mul_div_cancel_left _ hq.pos]; exact hj.trans hrs⟩

/- Repeated large second multipliers imply coverage of an entire arithmetic progression. -/
theorem multiples_of_large_second {ℓ : ℕ} (hl : ℓ.Prime)
    (freq : ∀ N : ℕ, ∃ n ≥ N, ∃ q : ℕ, q.Prime ∧ a (n+4) = q ∧ q*ℓ < a (n+6)) :
    ∀ m : ℕ, 0 < m → ℓ ∣ m → ∃ i : ℕ, 1 ≤ i ∧ a i = m := by
  intro m hm hd
  by_contra miss
  have absent (k : ℕ) : m ∉ terms k := by
    intro h
    obtain ⟨i,hi,_,hv⟩ := hist_iff.mp h
    exact miss ⟨i,hi,hv⟩
  obtain ⟨N,hN⟩ := omitted_coprime hm absent
  obtain ⟨M,hM⟩ := escape m
  obtain ⟨n,hn,q,hq,he,hbig⟩ := freq (max N M)
  have hmq : m < q := (hM n (by omega)).trans_eq he
  obtain ⟨r,s,_,hrs,hr,hs,_,prior⟩ := prime_followers hq he
  rw [hs] at hbig
  have hls : ℓ < s := by
    by_contra! h
    exact hbig.not_ge (Nat.mul_le_mul_left q h)
  have hne : ℓ ≠ r := by
    intro eq
    have hc : (min (a (n+5)) (a (n+6))).Coprime m := hN (n+3) (by omega)
    rw [hr,hs,min_eq_left (Nat.mul_le_mul_left q hrs.le),← eq] at hc
    have hdiv := Nat.dvd_gcd (dvd_mul_left ℓ q) hd
    rw [hc.gcd_eq_one] at hdiv
    exact hl.ne_one (Nat.eq_one_of_dvd_one hdiv)
  obtain ⟨k,p,_,_,hp,hpl,_,all⟩ :=
    general_exhaustion hq.one_lt he hl.one_lt (prior ℓ hl.pos hls hne)
  have hpm : p ∣ m := hpl.trans hd
  exact absent k (all m hm (hmq.trans_le (Nat.le_mul_of_pos_right q hl.pos)) hpm)

end Shannon

open OMA.S_oeis_a352968 Shannon

namespace OMA.R_oeis_a352968_R2_H1_R1

/-- At prime entries the larger of the incoming and second outgoing multipliers
is unbounded. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ n : ℕ, (a (n+4)).Prime ∧
    B < max (min (a (n+2)) (a (n+3)) / a (n+4)) (a (n+6) / a (n+4))

/-- Along strict incoming records, the number of missing cofactors grows
sublogarithmically. This integer formulation avoids logarithms. -/
def H2 : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∃ C : ℕ, ∀ n : ℕ, (a (n+4)).Prime →
    let c := min (a (n+2)) (a (n+3)) / a (n+4)
    C ≤ c →
    (∀ i < n, (a (i+4)).Prime → min (a (i+2)) (a (i+3)) / a (i+4) < c) →
    b ^ (((Finset.Icc 2 c).filter (fun d => a (n+4)*d ∉ terms (n+1))).card + 1) ≤ c

theorem permutation (h₁ : H1) (h₂ : H2) :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  open OMA.R_oeis_a352968_R2 in
    refine ⟨fun _ hi => positive hi,fun _ hi _ hj he => equal_index hi hj he, ?_⟩
  intro m hm
  change 1 ≤ m at hm
  by_cases hsmall : m = 1
  · exact ⟨1,show (1 : ℕ) ≤ 1 from le_rfl, OMA.R_oeis_a352968_R2.a_one.trans hsmall.symm⟩
  have hm2 : 2 ≤ m := by omega
  obtain ⟨C,hC⟩ := h₂ m hm2
  let c := fun i => min (a (i+2)) (a (i+3)) / a (i+4)
  obtain ⟨n,hq,hn⟩ := h₁ (max C m)
  rcases lt_max_iff.mp hn with hi|ho
  · have ex : ∃ i : ℕ, (a (i+4)).Prime ∧ C ≤ c i :=
      ⟨n,hq,(le_max_left ..).trans hi.le⟩
    let j := Nat.find ex
    have hj : (a (j+4)).Prime ∧ C ≤ c j := Nat.find_spec ex
    have hrec : ∀ i < j, (a (i+4)).Prime → c i < c j := by
      intro i hij hprime
      exact lt_of_not_ge (fun h => Nat.find_min ex hij ⟨hprime,hj.2.trans h⟩)
    have hmem := covered_by_hole_count hj.1.one_lt rfl hm2 (hC j hj.1 hj.2 hrec)
    obtain ⟨u,hu,_,he⟩ := OMA.R_oeis_a352968_R2.hist_iff.mp hmem
    exact ⟨u,hu,he⟩
  · have hmem := covered_by_jump hq hm ((le_max_right ..).trans_lt ho)
    obtain ⟨u,hu,_,he⟩ := OMA.R_oeis_a352968_R2.hist_iff.mp hmem
    exact ⟨u,hu,he⟩

theorem main : H1 → H2 → OMA.R_oeis_a352968_R2.H1 := by
  intro h₁ h₂ p hp _ _
  exact (permutation h₁ h₂).2.2 hp.pos

end OMA.R_oeis_a352968_R2_H1_R1
