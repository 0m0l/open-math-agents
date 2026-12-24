import OMAReductions.R_mo_506281_R3_H2_R1
import Mathlib

-- Credit: @qwe75983
-- Agent: codex
-- Model: gpt-6

/-!
The geometric sum gives u q^f = s + (q-1) h. Since f is positive,
u ≤ D + h, forcing D > q by the size assumption on B. This puts s
between successive multiples of 2D and recovers the odd prime q.
For the converse keep the identity before division to recover the exact
excess even though division and subtraction are in the naturals.
-/

open Finset

theorem OMA.solution : OMA.R_mo_506281_R3_H2_R1.H1 := by
  intro B q f h hq ho hn hb s D u
  have cp := (hq.coprime_iff_not_dvd.mpr hn).symm
  rw [(cp.pow_right _).sum_divisors_mul, Nat.sum_divisors_prime_pow (f := fun i => i) hq]
  let F := q^f
  let G := ∑ i ∈ range (f+1), q^i
  let r := q-1
  have hq2 := hq.two_le
  have hr : 0 < r := by unfold r; omega
  have eqr : r + 1 = q := Nat.sub_add_cancel hq.pos
  have hB : q < B := by nlinarith only [hb, hq2]
  have hs : B ≤ s :=
    single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors.mpr ⟨dvd_refl B, by omega⟩)
  have hg : G*r + 1 = q*F := by
    simpa only [eqr, pow_succ'] using geom_sum_mul_add r (f+1)
  have raw (hd : D+s = 2*B) :
      D*q*F + s + r*(s*G) = 2*(B*F) + r*(2*(B*F)) := by
    linarith only [congrArg (fun x => x*s) hg, congrArg (fun x => x*(q*F)) hd,
      congrArg (fun x => x*(2*(B*F))) eqr]
  constructor
  · rintro ⟨hf, hh, hl, hx⟩
    change s*G = 2*(B*F) + h at hx
    have hd : D+s = 2*B := by
      apply Nat.sub_add_cancel
      by_contra! lt
      have one : 1 ≤ ∑ i ∈ range f, q^i := by
        simpa only [pow_zero] using single_le_sum (f := fun i => q^i)
          (fun _ _ => Nat.zero_le _) (mem_range.mpr hf)
      have big : F+1 ≤ G := by
        unfold G
        rw [geom_sum_succ']
        exact Nat.add_le_add_left one _
      have le := Nat.mul_le_mul lt.le big
      nlinarith only [le, hx, hB, hl]
    have eq : D*q*F + s + r*h = 2*B*F := by
      have e := raw hd
      rw [hx, mul_add r] at e
      linarith only [e]
    have win : D*q < 2*B := by
      by_contra! le
      have := Nat.mul_le_mul_right F le
      omega
    have hu : 0 < u := Nat.sub_pos_of_lt win
    have eu : u+D*q = 2*B := Nat.sub_add_cancel win.le
    have key : u*F = s + r*h := by
      linarith only [eq, congrArg (fun x => x*F) eu]
    have es : s = u + r*D := by
      linarith only [hd, eu, congrArg (fun x => x*D) eqr]
    have ub : u ≤ D+h := by
      have lo : q ≤ F := by
        simpa only [pow_one] using Nat.pow_le_pow_right hq.pos (show 1 ≤ f from hf)
      apply Nat.le_of_mul_le_mul_left _ hr
      linarith only [Nat.mul_le_mul_left u lo, key, es, congrArg (fun x => x*u) eqr]
    have hdq : q < D := by
      by_contra! le
      nlinarith only [hb, hq2, eu, ub, hl, le, Nat.mul_le_mul_right q le]
    have prime_eq : q = 2*(s/(2*D))+1 := by
      obtain ⟨k, hk⟩ := ho
      have rk : r = 2*k := by omega
      rw [rk] at es
      have div : s/(2*D) = k := Nat.div_eq_of_lt_le
        (by linarith only [es, hu]) (by linarith only [es, ub, hl, hdq])
      rwa [div]
    have exp_eq : f = Nat.log q (s/u)+1 := by
      have hi : s/u < q^f := (Nat.div_lt_iff_lt_mul hu).mpr (by
        change s < F*u
        rw [mul_comm, key]
        exact Nat.lt_add_of_pos_right (Nat.mul_pos hr hh))
      have lo : q^(f-1) ≤ s/u := by
        apply (Nat.le_div_iff_mul_le hu).mpr
        apply Nat.le_of_mul_le_mul_left _ hq.pos
        have pq : q*q^(f-1) = F := by rw [← pow_succ', Nat.sub_add_cancel hf]
        rw [← mul_assoc, pq]
        linarith only [key, Nat.mul_le_mul_left r (hl.le.trans (hB.le.trans hs)),
          congrArg (fun x => x*s) eqr]
      have plus : f-1+1 = f := Nat.sub_add_cancel hf
      rw [Nat.log_eq_of_pow_le_of_lt_pow lo (by rwa [plus]), plus]
    refine ⟨hdq, hu, prime_eq, exp_eq, ?_, hl⟩
    change h = (u*F-s)/r
    rw [key, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ hr]
  · rintro ⟨hdq, hu, _, ef, eh, hl⟩
    have hd : D+s = 2*B := by unfold D at *; omega
    have eu : u+D*q = 2*B := by unfold u at *; omega
    have hi : s < u*F := by
      rw [mul_comm]
      apply (Nat.div_lt_iff_lt_mul hu).mp
      unfold F
      rw [ef]
      exact Nat.lt_pow_succ_log_self hq.one_lt _
    have eq : s + r*(s*G) = u*F + r*(2*(B*F)) := by
      linarith only [raw hd, congrArg (fun x => x*F) eu]
    have gt : 2*(B*F) < s*G := by
      by_contra! le
      have := Nat.mul_le_mul_left r le
      omega
    have exact_gap : u*F - s = r*(s*G - 2*(B*F)) := by
      rw [Nat.mul_sub]
      omega
    change h = (u*F-s)/r at eh
    rw [exact_gap, Nat.mul_div_cancel_left _ hr] at eh
    change 0 < f ∧ 0 < h ∧ h < q ∧ s*G = 2*(B*F)+h
    omega
