import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1
import Mathlib

/-!
# The small prime cases in a totient bound

The ratio of Euler's totient to the order depends only on the radical.
For the smallest prime at least five compare with 5, 7, 11. For three
use the stronger quadratic bound and compare with 3, 13, 17 or 3, 11, 23.
-/

namespace TotientCutoff

private lemma one {p u : ℕ} (d : u≤p) (up : 1≤u) :
    (u-1)*p ≤ u*(p-1) := by
  have a : u-1+1=u := by omega
  have b : p-1+1=p := by omega
  nlinarith only [d,congrArg (fun z => z*p) a,congrArg (fun z => u*z) b]

private lemma canonical {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (p^(a+1)).totient*p = p^(a+1)*(p-1) := by
  rw [Nat.totient_prime_pow hp (Nat.zero_lt_succ a),Nat.succ_sub_one,pow_succ]
  ring

theorem solve : ∀ N p q r a b c : ℕ, p.Prime → q.Prime → r.Prime → p<q → q<r →
    N=p^(a+1)*q^(b+1)*r^(c+1) →
    N.totient^2 + N*N.totient ≤ N^2 → (3∣N → 3*N.totient^2 ≤ N^2) →
    p=2 ∨ p=3 ∧ (q≤7 ∨ q=11 ∧ r≤19) := by
  intro N p q r a b c hp hq hr pq qr eq bound thirds
  have p2 := hp.two_le
  have pp := hp.pos
  have qp := hq.pos
  have rp := hr.pos
  have np : 0<N := by rw [eq];positivity
  have cp := ((Nat.coprime_primes hp hq).mpr pq.ne).pow_left (a+1) |>.pow_right (b+1)
  have cq := ((Nat.coprime_primes hp hr).mpr (pq.trans qr).ne).pow_left (a+1) |>.pow_right (c+1)
  have cr := ((Nat.coprime_primes hq hr).mpr qr.ne).pow_left (b+1) |>.pow_right (c+1)
  have prop : N.totient*(p*q*r)=N*((p-1)*(q-1)*(r-1)) := by
    rw [eq,Nat.totient_mul (cq.mul_left cr),Nat.totient_mul cp]
    calc
      _ = ((p^(a+1)).totient*p)*((q^(b+1)).totient*q)*((r^(c+1)).totient*r) := by ring
      _ = _ := by rw [canonical hp,canonical hq,canonical hr];ring
  have lower (x y z : ℕ) (u : x≤p) (v : y≤q) (w : z≤r) (ux : 1≤x) (vy : 1≤y) (wz : 1≤z) :
      ((x-1)*(y-1)*(z-1))*N ≤ x*y*z*N.totient := by
    have mul := Nat.mul_le_mul (Nat.mul_le_mul (one u ux) (one v vy)) (one w wz)
    apply Nat.le_of_mul_le_mul_right _ (show 0<p*q*r by positivity)
    calc
      _ = N*((x-1)*p*((y-1)*q)*((z-1)*r)) := by ring
      _ ≤ N*(x*(p-1)*(y*(q-1))*(z*(r-1))) := Nat.mul_le_mul_left N mul
      _ = x*y*z*(N*((p-1)*(q-1)*(r-1))) := by ring
      _ = _ := by rw [← prop];ring
  by_cases sm : p=2
  · exact Or.inl sm
  by_cases mid : p=3
  · refine Or.inr ⟨mid,?_⟩
    have bd := thirds (by
      rw [eq,← mid]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _) _)
    by_contra! h
    have q8 : 8≤q := by omega
    by_cases q13 : 13≤q
    · have r17 : 17≤r := by
        by_contra! f
        have r14 : 14≤r := by omega
        interval_cases r <;> norm_num at hr
      have l := lower 3 13 17 mid.ge q13 r17 (by decide) (by decide) (by decide)
      norm_num at l
      nlinarith only [bd,Nat.pow_le_pow_left l 2,sq_pos_of_pos np]
    · have q11 : q=11 := by interval_cases q <;> first | rfl | norm_num at hq
      have r23 : 23≤r := by
        by_contra! f
        have r20 : 20≤r := by omega
        interval_cases r <;> norm_num at hr
      have l := lower 3 11 23 mid.ge q11.ge r23 (by decide) (by decide) (by decide)
      norm_num at l
      nlinarith only [bd,Nat.pow_le_pow_left l 2,sq_pos_of_pos np]
  have p5 : 5≤p := by
    by_contra! f
    have : p=4 := by omega
    rw [this] at hp
    norm_num at hp
  have q7 : 7≤q := by
    by_contra! f
    have : q=6 := by omega
    rw [this] at hq
    norm_num at hq
  have r11 : 11≤r := by
    by_contra! f
    have r8 : 8≤r := by omega
    interval_cases r <;> norm_num at hr
  have l := lower 5 7 11 p5 q7 r11 (by decide) (by decide) (by decide)
  norm_num at l
  exfalso
  nlinarith only [bound,Nat.pow_le_pow_left l 2,Nat.mul_le_mul_left N l,sq_pos_of_pos np]

end TotientCutoff

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1.H3 := TotientCutoff.solve
