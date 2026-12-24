import OMAReductions.R_Erdos699_erdos_699_R1_H2_R2
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A cubic exception must have row n=2^h u, with 3u³ < 2^h and
two simultaneous integral endpoint divisibilities. The finite component
is amenable to prime-power certificates for n−1. The tail retains the
original common-prime question only on the surviving arithmetic pairs.

The discriminant bound and endpoint conditions follow the Plasma AI
Erdős 699 cubic notes (cutoff_and_cubic and cubic_followup), which build
on work of Van Doorn and Rocca. The local arithmetic and discriminant
arguments below are an independent Lean formalization.
-/
-- Credit: @tsalderton-source

namespace OMA.R_Erdos699_erdos_699_R1_H2_R2_H1_R1


private theorem six_choose (n : ℕ) :
    6 * n.choose 3 = n * (n-1) * (n-2) := by
  have e := Nat.descFactorial_eq_factorial_mul_choose n 3
  norm_num [Nat.descFactorial_succ, Nat.factorial_succ] at e
  simpa [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using e.symm

private theorem endpoint {n j w : ℕ} (hj : 3 ≤ j)
    (hw : w ∣ n.choose 3) (hc : w.Coprime (n.choose j)) : w ∣ j.choose 3 := by
  apply hc.dvd_of_dvd_mul_left
  rw [Nat.choose_mul (n := n) hj]
  exact dvd_mul_of_dvd_left hw _

private theorem cubic_sum {n j : ℕ} (hj : 3 ≤ j) (hnj : j+3 ≤ n) :
    n*(n-1)*(n-2) = j*(j-1)*(j-2) + (n-j)*(n-j-1)*(n-j-2) +
      (3*j*(n-j))*(n-2) := by
  obtain ⟨a, ha⟩ : ∃ a, j = a+3 := ⟨j-3, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, n = j+(b+3) := ⟨n-j-3, by omega⟩
  subst n
  subst j
  simp only [Nat.add_sub_cancel_left]
  simp only [show ∀ k : ℕ, k+3-1=k+2 by omega,
    show ∀ k : ℕ, k+3-2=k+1 by omega, ← Nat.add_assoc]
  ring

private theorem odd_factor {n j h u : ℕ} (hh : 2 ≤ h) (hu : Odd u) (hn : n=2^h*u)
    (hj : 3 < j) (hjn : j ≤ n/2)
    (bad : ¬ ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j)) :
    ∃ w : ℕ, Odd w ∧ w ∣ n.choose 3 ∧ w.Coprime (n.choose j) ∧ u*(n-1)*(n-2) = 6*w := by
  obtain ⟨l, hl⟩ : ∃ l, h = l+2 := ⟨h-2, by omega⟩
  have hn4 : 4 ∣ n := by
    refine ⟨2^l*u, ?_⟩
    rw [hn, hl, pow_add]
    ring
  let t := u*(n-1)*((n-2)/2)
  have htodd : Odd t := by
    apply (hu.mul _).mul
    · rw [Nat.odd_iff]
      omega
    · rw [Nat.odd_iff]
      omega
  have hdouble : 2*((n-2)/2) = n-2 := by omega
  have hT : 2*t = u*(n-1)*(n-2) := by
    dsimp [t]
    calc
      _ = u*(n-1)*(2*((n-2)/2)) := by ring
      _ = _ := by rw [hdouble]
  have hsix := six_choose n
  have htriple : 3 * n.choose 3 = 2^h*t := by
    apply Nat.eq_of_mul_eq_mul_left (n := 2) (by decide)
    calc
      2*(3*n.choose 3) = n*(n-1)*(n-2) := by omega
      _ = 2^h*(u*(n-1)*(n-2)) := by
        calc
          _ = (2^h*u)*(n-1)*(n-2) := by nth_rw 1 [hn]
          _ = _ := by ring
      _ = 2*(2^h*t) := by rw [← hT]; ring
  have h3 : 3 ∣ t := by
    have he : 3 ∣ 2^h*t := htriple ▸ Nat.dvd_mul_right _ _
    rcases (Nat.prime_three.dvd_mul.mp he) with he | he
    · have := Nat.prime_three.dvd_of_dvd_pow he
      omega
    · exact he
  obtain ⟨w, hw⟩ := h3
  have hwodd : Odd w := by
    rw [Nat.odd_iff] at htodd ⊢
    omega
  have hsize : n.choose 3 = 2^h*w := by
    apply Nat.eq_of_mul_eq_mul_left (n:=3) (by decide)
    rw [htriple, hw]
    ring
  have hd : w ∣ n.choose 3 := by rw [hsize]; exact dvd_mul_left _ _
  have hcop : w.Coprime (n.choose j) := by
    by_contra hncp
    obtain ⟨p,hp,hpw,hpj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hncp
    have hp3 : 3 ≤ p := by
      have := hp.two_le
      have h2n : ¬ 2 ∣ w := by rw [Nat.odd_iff] at hwodd; omega
      by_contra!
      have : p=2 := by omega
      exact h2n (this ▸ hpw)
    exact bad ⟨p,hp,hp3,Nat.dvd_gcd (dvd_trans hpw hd) hpj⟩
  have hprod : u*(n-1)*(n-2) = 6*w := by omega
  exact ⟨w, hwodd, hd, hcop, hprod⟩

/-- Both filters implemented by the exact row checker, derived from the
original binomial gcd condition. The valuation and odd part are supplied
as the factorization n = 2^h * u. -/
private theorem necessary {n j h u : ℕ} (hh : 2 ≤ h) (hu : Odd u) (hn : n=2^h*u)
    (hj : 3 < j) (hjn : j ≤ n/2)
    (bad : ¬ ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j)) :
    u*(n-1) ∣ 3*j*(n-j) ∧ u*(n-1)*(n-2) ∣ j*(j-1)*(j-2) := by
  obtain ⟨w, _, hd, hcop, hprod⟩ := odd_factor hh hu hn hj hjn bad
  have H (k : ℕ) (hk : w ∣ k.choose 3) : u*(n-1)*(n-2) ∣ k*(k-1)*(k-2) := by
    rw [hprod, ← six_choose]
    exact Nat.mul_dvd_mul_left 6 hk
  have hjd := H j (endpoint (by omega) hd hcop)
  have hcd := H (n-j) (endpoint (by omega) hd (by rwa [Nat.choose_symm (by omega)]))
  have hnd := H n hd
  have hex := cubic_sum (j:=j) (n:=n) (by omega) (by omega)
  rw [hex] at hnd
  exact ⟨(Nat.mul_dvd_mul_iff_right (by omega : 0 < n-2)).1
    ((Nat.dvd_add_right (Nat.dvd_add hjd hcd)).1 hnd), hjd⟩


private theorem twice_choose_two (n : ℕ) : 2*n.choose 2=n*(n-1) := by
  simpa [Nat.mul_comm] using Nat.choose_succ_right_eq n 1

private theorem choose_three_num (n : ℕ) : 6*n.choose 3=n*(n-1)*(n-2) := by
  have := Nat.choose_succ_right_eq n 2
  calc
    6*n.choose 3 = 2*(n.choose 3*3) := by ring
    _ = 2*n.choose 2*(n-2) := by rw [this]; ring
    _ = _ := by rw [twice_choose_two]

private theorem mixed {n j w : ℕ} (hj : 2 ≤ j) (hc : 3 ≤ n-j) (hd : w ∣ n.choose 3)
    (hcop : w.Coprime (n.choose j)) : w ∣ j.choose 2*(n-j) := by
  apply hcop.dvd_of_dvd_mul_left
  have ht := Nat.choose_mul_succ_eq (n-3) (j-2)
  rw [show n-3+1=n-2 by omega, show n-2-(j-2)=n-j by omega] at ht
  calc
    w ∣ (n.choose 3*3)*(n-3).choose (j-2) := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
    _ = (n.choose j)*(j.choose 2*(n-j)) := by
      rw [Nat.choose_succ_right_eq n 2, ← Nat.mul_assoc, Nat.choose_mul hj]
      rw [Nat.mul_assoc, Nat.mul_assoc]
      congr 1
      simpa [Nat.mul_comm] using ht

private theorem disc_scale (k a b c d : ℤ) :
    (((k*b))^2*((k*c))^2-4*((k*a))*((k*c))^3-4*((k*b))^3*((k*d))-27*((k*a))^2*((k*d))^2+18*((k*a))*((k*b))*((k*c))*((k*d))) = k^4*((b)^2*(c)^2-4*(a)*(c)^3-4*(b)^3*(d)-27*(a)^2*(d)^2+18*(a)*(b)*(c)*(d)) := by ring

private theorem disc_poly (j c : ℤ) :
    ((3*j*(j-1)*c)^2*(3*c*(c-1)*j)^2-4*(j*(j-1)*(j-2))*(3*c*(c-1)*j)^3-4*(3*j*(j-1)*c)^3*(c*(c-1)*(c-2))-27*(j*(j-1)*(j-2))^2*(c*(c-1)*(c-2))^2+18*(j*(j-1)*(j-2))*(3*j*(j-1)*c)*(3*c*(c-1)*j)*(c*(c-1)*(c-2))) =
      108*((j*c)^2*((j-1)*(c-1))*(j+c-1)*(j+c-2)^2) := by ring

private theorem disc_dvd {n j w : ℕ} (hj : 3 < j) (hjn : j ≤ n/2)
    (hd : w ∣ n.choose 3) (hcop : w.Coprime (n.choose j)) :
    12*w^4 ∣ (j*(n-j))^2*((j-1)*(n-j-1))*(n-1)*(n-2)^2 := by
  let c := n-j
  have hsum : n = j+c := by dsimp [c]; omega
  have hc : 3 < c := by dsimp [c]; omega
  have he (k : ℕ) (h : 3 ≤ k) (hcop' : w.Coprime (n.choose k)) : w ∣ k.choose 3 := by
    apply hcop'.dvd_of_dvd_mul_left
    rw [Nat.choose_mul (n:=n) h]
    exact dvd_mul_of_dvd_left hd _
  have hcopc : w.Coprime (n.choose c) := by simpa [c, Nat.choose_symm (show j ≤ n by omega)] using hcop
  obtain ⟨a,ha⟩ := he j (by omega) hcop
  obtain ⟨b,hb⟩ := mixed (n:=n) (j:=j) (by omega) (by omega) hd hcop
  obtain ⟨cc,hcc⟩ := mixed (n:=n) (j:=c) (by omega) (by omega) hd hcopc
  obtain ⟨d,hdd⟩ := he c (by omega) hcopc
  change j.choose 2*c = w*b at hb
  rw [show n-c=j by omega] at hcc
  have ha6 : j*(j-1)*(j-2)=(6*w)*a := by rw [← choose_three_num, ha]; ring
  have hd6 : c*(c-1)*(c-2)=(6*w)*d := by rw [← choose_three_num, hdd]; ring
  have hb6 : 3*j*(j-1)*c=(6*w)*b := by
    calc _ = 6*(j.choose 2*c) := by rw [Nat.mul_assoc 3, ← twice_choose_two]; ring
         _ = _ := by rw [hb]; ring
  have hc6 : 3*c*(c-1)*j=(6*w)*cc := by
    calc _ = 6*(c.choose 2*j) := by rw [Nat.mul_assoc 3, ← twice_choose_two]; ring
         _ = _ := by rw [hcc]; ring
  have ha2 : 2 ≤ j := by omega
  have hc2 : 2 ≤ c := by omega
  have hn2 : 2 ≤ n := by omega
  have hj1 : 1 ≤ j := by omega
  have hc1 : 1 ≤ c := by omega
  have hn1 : 1 ≤ n := by omega
  zify [ha2,hc2,hj1,hc1] at ha6 hb6 hc6 hd6
  have poly := disc_poly (j:ℤ) (c:ℤ)
  rw [ha6,hb6,hc6,hd6,disc_scale] at poly
  change 12*w^4 ∣ (j*c)^2*((j-1)*(c-1))*(n-1)*(n-2)^2
  zify [hj1,hc1,hn1,hn2]
  refine ⟨(((b:ℤ))^2*((cc:ℤ))^2-4*((a:ℤ))*((cc:ℤ))^3-4*((b:ℤ))^3*((d:ℤ))-27*((a:ℤ))^2*((d:ℤ))^2+18*((a:ℤ))*((b:ℤ))*((cc:ℤ))*((d:ℤ))), ?_⟩
  have hs : (n:ℤ)=(j:ℤ)+c := by exact_mod_cast hsum
  rw [hs]
  apply mul_left_cancel₀ (show (108:ℤ) ≠ 0 by decide)
  linear_combination -poly


private theorem mod32 {j c n : ℕ} (he : n=j+c) (hn : 4 ∣ n) (hj : 3<j) (hc : 3<c) :
    32 ∣ (j*c)^2*((j-1)*(c-1))*(n-1)*(n-2)^2 := by
  have h2 : 2 ∣ n-2 := by omega
  have h4 : 4 ∣ (n-2)^2 := by simpa using pow_dvd_pow_of_dvd h2 2
  have h8 : 8 ∣ (j*c)^2*((j-1)*(c-1)) := by
    by_cases hje : 2 ∣ j
    · have hce : 2 ∣ c := by omega
      have h4j : 4 ∣ j*c := Nat.mul_dvd_mul hje hce
      have h16 : 16 ∣ (j*c)^2 := by simpa using pow_dvd_pow_of_dvd h4j 2
      exact dvd_mul_of_dvd_left (dvd_trans (by decide : 8 ∣ 16) h16) _
    · apply dvd_mul_of_dvd_right
      by_cases hj4 : 4 ∣ j-1
      · exact Nat.mul_dvd_mul hj4 (show 2 ∣ c-1 by omega)
      · exact Nat.mul_dvd_mul (show 2 ∣ j-1 by omega) (show 4 ∣ c-1 by omega)
  exact Nat.mul_dvd_mul (dvd_mul_of_dvd_left h8 _) h4

/-- Every cubic counterexample in a row divisible by four has odd part u
satisfying 3u³ < 2^h. Together with 'necessary', this makes each fixed h
an exact finite computation. -/
private theorem row_bound {n j h u : ℕ} (hh : 2 ≤ h) (hu : Odd u) (hn : n=2^h*u)
    (hj : 3 < j) (hjn : j ≤ n/2)
    (bad : ¬ ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j)) :
    3*u^3 < 2^h := by
  obtain ⟨w, hw, hd, hcop, h6⟩ := odd_factor hh hu hn hj hjn bad
  let c := n-j
  have hsum : n=j+c := by dsimp [c]; omega
  have hc : 3<c := by dsimp [c]; omega
  have hn4 : 4 ∣ n := by
    obtain ⟨k, hk⟩ : ∃ k, h=k+2 := ⟨h-2,by omega⟩
    exact ⟨2^k*u, by rw [hn,hk,pow_add]; ring⟩
  let F := (j*c)^2*((j-1)*(c-1))*(n-1)*(n-2)^2
  have h32 : 32 ∣ F := mod32 hsum hn4 hj hc
  obtain ⟨q,hq⟩ := disc_dvd hj hjn hd hcop
  change F = 12*w^4*q at hq
  have h8 : 8 ∣ 3*w^4*q := by
    apply (Nat.mul_dvd_mul_iff_left (by decide : 0<4)).mp
    change 32 ∣ 4*(3*w^4*q)
    convert h32 using 1
    rw [hq]
    ring
  have hodd : Odd (3*w^4) := (by decide : Odd (3:ℕ)).mul (hw.pow)
  have hcp : Nat.Coprime 8 (3*w^4) := by
    simpa using hodd.coprime_two_left.pow_left 3
  obtain ⟨v,hv⟩ := hcp.dvd_of_dvd_mul_left h8
  have h96 : 96*w^4 ∣ F := ⟨v, by rw [hq,hv]; ring⟩
  have hpos1 : 0 < j-1 := by omega
  have hpos2 : 0 < c-1 := by omega
  have hpos3 : 0 < n-1 := by omega
  have hpos4 : 0 < n-2 := by omega
  have hjp : 0<j := by omega
  have hcp' : 0<c := by omega
  have hF : 0 < F := by dsimp [F]; positivity
  have hlow := Nat.le_of_dvd hF h96
  have ha : 4*(j*c) ≤ n^2 := by
    simpa [hsum,Nat.mul_assoc] using four_mul_le_sq_add j c
  have hb : 4*((j-1)*(c-1)) ≤ (n-2)^2 := by
    have e : (j-1)+(c-1)=n-2 := by omega
    simpa [Nat.mul_assoc,e] using four_mul_le_sq_add (j-1) (c-1)
  have hprod := Nat.mul_le_mul (Nat.pow_le_pow_left ha 2) hb
  have hupper : 64*F ≤ n^4*(n-1)*(n-2)^4 := by
    calc
      _ = ((4*(j*c))^2 * (4*((j-1)*(c-1)))) * ((n-1)*(n-2)^2) := by dsimp [F]; ring
      _ ≤ ((n^2)^2 * (n-2)^2) * ((n-1)*(n-2)^2) := Nat.mul_le_mul_right _ hprod
      _ = _ := by ring
  have hkey : 512*u^4*(n-1)^3 ≤ 108*n^4 := by
    refine Nat.le_of_mul_le_mul_right (c := (n-1)*(n-2)^4) ?_ (by positivity)
    calc
      _ = 512*(6*w)^4 := by rw [← h6]; ring
      _ = 108*(64*(96*w^4)) := by ring
      _ ≤ 108*(64*F) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlow)
      _ ≤ 108*(n^4*(n-1)*(n-2)^4) := Nat.mul_le_mul_left _ hupper
      _ = _ := by ring
  have h7 := Nat.pow_le_pow_left (show 7*n ≤ 8*(n-1) by omega) 3
  have hsharp : 343*n^3 ≤ 512*(n-1)^3 := by linarith only [h7]
  have hnpos : 0 < n := by omega
  have hstrict : 324*n^3 < 512*(n-1)^3 := by nlinarith only [hsharp, Nat.pow_pos (n:=3) hnpos]
  have hu_pos : 0<u := by rw [Nat.odd_iff] at hu; omega
  have hu4 : 3*u^4 < n := by
    by_contra! h
    have h1 := Nat.mul_le_mul_right (512*(n-1)^3) h
    have h2 := Nat.mul_lt_mul_of_pos_right hstrict hnpos
    nlinarith only [h1,h2,hkey]
  exact Nat.lt_of_mul_lt_mul_right (by calc
    3*u^3*u = 3*u^4 := by ring
    _ < n := hu4
    _ = 2^h*u := hn)

/-- Finite endpoint incompatibility. The two independent bounds cover all
admissible odd parts at h ≤ 58 and all remaining rows through 10^23. -/
def H1 : Prop := ∀ h u j : ℕ, 2 ≤ h → Odd u → 3*u^3 < 2^h →
    let n := 2^h*u
    (h ≤ 58 ∨ n ≤ 10^23) → 3 < j → 2*j ≤ n →
    ¬ (u*(n-1) ∣ 3*j*(n-j) ∧ u*(n-1)*(n-2) ∣ j*(j-1)*(j-2))

/-- The unbounded cubic tail after the row and endpoint tests. -/
def H2 : Prop := ∀ h u j : ℕ, 58 < h → Odd u → 3*u^3 < 2^h →
    let n := 2^h*u
    10^23 < n → 3 < j → 2*j ≤ n →
    u*(n-1) ∣ 3*j*(n-j) → u*(n-1)*(n-2) ∣ j*(j-1)*(j-2) →
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j)

theorem main : H1 → H2 → OMA.R_Erdos699_erdos_699_R1_H2_R2.H1 := by
  intro bounded tail n j hj hjn _ _ hn16 _ _
  let c := Nat.gcd (n.choose 3) (Nat.gcd (j.choose 3) ((n-j).choose 3))
  change n.choose 3 / c ∈ Nat.smoothNumbers 3 → Nat.gcd c (n.choose j) ∉ Nat.smoothNumbers 3
  intro qs cs
  have bad : ¬ ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j) := by
    rintro ⟨p,pp,hp,hd⟩
    have cd : c ∣ n.choose 3 := Nat.gcd_dvd_left _ _
    have pa := hd.trans (Nat.gcd_dvd_left _ _)
    have pb := hd.trans (Nat.gcd_dvd_right _ _)
    have e := Nat.div_mul_cancel cd
    have hpac : p ∣ n.choose 3 / c * c := e.symm ▸ pa
    rcases pp.dvd_mul.mp hpac with pq | pc
    · have := Nat.mem_smoothNumbers'.1 qs p pp pq
      omega
    · have := Nat.mem_smoothNumbers'.1 cs p pp (Nat.dvd_gcd pc pb)
      omega
  obtain ⟨h,u,hu,hn⟩ := Nat.exists_eq_two_pow_mul_odd (show n ≠ 0 by omega)
  have hh : 2 ≤ h := by
    have odd := Nat.odd_iff.mp hu
    by_contra! small
    rcases (show h=0 ∨ h=1 by omega) with rfl|rfl <;> simp at hn <;> omega
  have hb := row_bound hh hu hn hj (by omega) bad
  obtain ⟨h1,h2⟩ := necessary hh hu hn hj (by omega) bad
  subst n
  by_cases small : h ≤ 58 ∨ 2^h*u ≤ 10^23
  · exact bounded h u j hh hu hb small hj hjn ⟨h1,h2⟩
  · exact bad (tail h u j (by omega) hu hb (by omega) hj hjn h1 h2)

end OMA.R_Erdos699_erdos_699_R1_H2_R2_H1_R1
