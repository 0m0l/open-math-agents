import OMAStatements.S_mo_238116
import Mathlib

namespace OMA.H
open OMA.S_mo_238116

abbrev toRing {R : Type} (S : StarRingData R) : Ring R :=
  letI : Zero R := ⟨S.zero⟩
  letI : One R := ⟨S.one⟩
  letI : Add R := ⟨S.add⟩
  letI : Neg R := ⟨S.neg⟩
  letI : Mul R := ⟨S.mul⟩
  Ring.ofMinimalAxioms S.add_assoc S.zero_add
    (fun a => by show S.add (S.neg a) a = S.zero; rw [S.add_comm, S.add_neg])
    S.mul_assoc S.one_mul S.mul_one S.left_distrib S.right_distrib

abbrev toCRing {K : Type} (R : CommRingData K) : CommRing K :=
  letI : Zero K := ⟨R.zero⟩
  letI : One K := ⟨R.one⟩
  letI : Add K := ⟨R.add⟩
  letI : Neg K := ⟨R.neg⟩
  letI : Mul K := ⟨R.mul⟩
  CommRing.ofMinimalAxioms R.add_assoc R.zero_add
    (fun a => by show R.add (R.neg a) a = R.zero; rw [R.add_comm, R.add_neg])
    R.mul_assoc R.mul_comm R.one_mul R.left_distrib

theorem p2a {R : Type} [Ring R] (e f : R) (he : e*e = e) (hf : f*f = f) :
    (∃ φ ψ : R → R, (∀ r, f * φ r = φ r) ∧ (∀ r, e*ψ r = ψ r) ∧
      (∀ r t, φ (r*t) = φ r * t) ∧ (∀ r t, ψ (r*t) = ψ r * t) ∧
      (∀ r, e*r = r → ψ (φ r) = r) ∧ (∀ r, f*r = r → φ (ψ r) = r)) ↔
    ∃ x y, x*y = e ∧ y*x = f := by
  constructor
  · rintro ⟨φ, ψ, hfφ, heψ, hφ, hψ, hψφ, hφψ⟩
    refine ⟨ψ f, φ e, ?_, ?_⟩
    · calc ψ f * φ e = ψ (1*f) * φ e := by rw [one_mul]
        _ = ψ 1 * (f * φ e) := by rw [hψ, mul_assoc]
        _ = ψ 1 * φ e := by rw [hfφ]
        _ = ψ (1 * φ e) := by rw [hψ]
        _ = e := by rw [one_mul, hψφ e he]
    · calc φ e * ψ f = φ (1*e) * ψ f := by rw [one_mul]
        _ = φ 1 * (e * ψ f) := by rw [hφ, mul_assoc]
        _ = φ 1 * ψ f := by rw [heψ]
        _ = φ (1 * ψ f) := by rw [hφ]
        _ = f := by rw [one_mul, hφψ f hf]
  · rintro ⟨x, y, hxy, hyx⟩
    have hxfy : x*f*y = e := by rw [← hyx, ← he, ← hxy]; simp only [mul_assoc]
    have hyex : y*e*x = f := by rw [← hxy, ← hf, ← hyx]; simp only [mul_assoc]
    refine ⟨fun r => f*y*e*r, fun r => e*x*f*r, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r; simp only [← mul_assoc, hf]
    · intro r; simp only [← mul_assoc, he]
    · intro r t; simp only [mul_assoc]
    · intro r t; simp only [mul_assoc]
    · intro r hr
      calc e*x*f*(f*y*e*r) = e*x*(f*f)*y*e*r := by simp only [mul_assoc]
        _ = e*(x*f*y)*e*r := by rw [hf]; simp only [mul_assoc]
        _ = r := by rw [hxfy, he, he, hr]
    · intro r hr
      calc f*y*e*(e*x*f*r) = f*y*(e*e)*x*f*r := by simp only [mul_assoc]
        _ = f*(y*e*x)*f*r := by rw [he]; simp only [mul_assoc]
        _ = r := by rw [hyex, hf, hf, hr]

section
variable {R : Type} [Ring R] (st : R → R) (hsm : ∀ a b, st (a*b) = st b * st a)
  (hss : ∀ a, st (st a) = a)
include hsm hss

theorem stbasic (hsa : ∀ a b, st (a+b) = st a + st b) :
    st 0 = 0 ∧ (∀ a, st (-a) = -st a) ∧ st 1 = 1 := by
  have st0 : st 0 = 0 := by
    have h := hsa 0 0
    rw [add_zero] at h
    calc st 0 = st 0 + st 0 - st 0 := by abel
      _ = 0 := by rw [← h]; abel
  refine ⟨st0, fun a => ?_, ?_⟩
  · have h := hsa a (-a)
    rw [add_neg_cancel, st0] at h
    exact (neg_eq_of_add_eq_zero_right h.symm).symm
  · have h := hsm 1 (st 1)
    simp only [one_mul, hss] at h
    exact h.symm

theorem p1 (hsa : ∀ a b, st (a+b) = st a + st b) (e zi : R) (he : e*e = e)
    (h1 : (1 + (e + -st e)*(st e + -e))*zi = 1)
    (h2 : zi*(1 + (e + -st e)*(st e + -e)) = 1) :
    let z := 1 + (e + -st e)*(st e + -e)
    let p := e * st e * zi
    let u := 1 + -e + p
    let v := 1 + -p + e
    st z = z ∧ e*z = z*e ∧ (st p = p ∧ p*p = p) ∧ e*p = p ∧ p*e = e ∧
      (∃ x y, x*y = e ∧ y*x = p) ∧ u*v = 1 ∧ v*u = 1 ∧ v*e*u = p := by
  intro z p u v
  obtain ⟨_, stn, st1⟩ := stbasic st hsm hss hsa
  have hz : z = 1 + (e + -st e)*(st e + -e) := rfl
  have hp : p = e * st e * zi := rfl
  have h1' : z*zi = 1 := h1
  have h2' : zi*z = 1 := h2
  have hs : st e * st e = st e := by rw [← hsm, he]
  have hez1 : e*z = e * st e * e := by
    have : e*z = e + e*e*st e - e*(st e*st e) - e*e*e + e*st e*e := by rw [hz]; noncomm_ring
    rw [this]; simp only [he, hs]; noncomm_ring
  have hez2 : z*e = e * st e * e := by
    have : z*e = e + e*st e*e - e*e*e - st e*st e*e + st e*(e*e) := by rw [hz]; noncomm_ring
    rw [this]; simp only [he, hs]; noncomm_ring
  have hez : e*z = z*e := by rw [hez1, hez2]
  have hsz : st z = z := by
    rw [hz]; simp only [hsa, hsm, stn, hss, st1]
  have hzs : z * st e = st e * z := by
    have := congrArg st hez
    rwa [hsm, hsm, hsz] at this
  have hzie : zi*e = e*zi := by
    calc zi*e = zi*e*(z*zi) := by rw [h1', mul_one]
      _ = zi*(e*z)*zi := by simp only [mul_assoc]
      _ = zi*(z*e)*zi := by rw [hez]
      _ = e*zi := by rw [← mul_assoc zi z e, h2', one_mul]
  have hzis : zi*st e = st e*zi := by
    calc zi*st e = zi*st e*(z*zi) := by rw [h1', mul_one]
      _ = zi*(st e*z)*zi := by simp only [mul_assoc]
      _ = zi*(z*st e)*zi := by rw [hzs]
      _ = st e*zi := by rw [← mul_assoc zi z (st e), h2', one_mul]
  have hstzi : st zi = zi := by
    have := congrArg st h1'
    rw [hsm, hsz, st1] at this
    calc st zi = st zi * (z * zi) := by rw [h1', mul_one]
      _ = zi := by rw [← mul_assoc, this, one_mul]
  have hese : e * st e * e = e * z := hez1.symm
  have hpp : p*p = p := by
    calc p*p = e*st e*(zi*e)*st e*zi := by rw [hp]; simp only [mul_assoc]
      _ = (e*st e*e)*(zi*st e)*zi := by rw [hzie]; simp only [mul_assoc]
      _ = e*(z*st e)*zi*zi := by rw [hese, hzis]; simp only [mul_assoc]
      _ = e*st e*(z*zi)*zi := by rw [hzs]; simp only [mul_assoc]
      _ = p := by rw [h1', mul_one, hp]
  have hep : e*p = p := by rw [hp]; simp only [← mul_assoc, he]
  have hpe : p*e = e := by
    calc p*e = e*st e*(zi*e) := by rw [hp]; simp only [mul_assoc]
      _ = e*st e*e*zi := by rw [hzie]; simp only [mul_assoc]
      _ = e := by rw [hese, mul_assoc, h1', mul_one]
  have hstp : st p = p := by
    calc st p = zi*(e*st e) := by rw [hp, hsm, hsm, hstzi, hss]
      _ = e*(zi*st e) := by rw [← mul_assoc, hzie, mul_assoc]
      _ = p := by rw [hzis, hp, mul_assoc]
  refine ⟨hsz, hez, ⟨hstp, hpp⟩, hep, hpe, ⟨p, e, hpe, hep⟩, ?_, ?_, ?_⟩
  · calc u*v = 1 - p + e - e + e*p - e*e + p - p*p + p*e := by
          show (1 + -e + p)*(1 + -p + e) = _; noncomm_ring
      _ = 1 := by rw [hep, he, hpp, hpe]; abel
  · calc v*u = 1 - e + p - p + p*e - p*p + e - e*e + e*p := by
          show (1 + -p + e)*(1 + -e + p) = _; noncomm_ring
      _ = 1 := by rw [hep, he, hpp, hpe]; abel
  · calc v*e*u = e - p*e + e*e - (e*e - p*e*e + e*e*e) + (e*p - p*e*p + e*e*p) := by
          show (1 + -p + e)*e*(1 + -e + p) = _; noncomm_ring
      _ = p := by simp only [hpe, he, hep]; abel

theorem p2c (p q x y b : R) (hq : st q = q) (hyx : y*x = q) (hpx : p*x = x)
    (hxq : x*q = x) (hb : st b = b) (hcomm : b*(x*st x) = (x*st x)*b)
    (hbb : b*b*(x*st x) = p) : ∃ v, st v * v = p ∧ v * st v = q := by
  refine ⟨st x * b, ?_, ?_⟩
  · rw [hsm, hss, hb]
    calc b*x*(st x*b) = b*((x*st x)*b) := by simp only [mul_assoc]
      _ = b*(b*(x*st x)) := by rw [hcomm]
      _ = p := by rw [← mul_assoc, hbb]
  · have hw : x*st x*(b*b) = p := by
      calc x*st x*(b*b) = (x*st x*b)*b := by simp only [mul_assoc]
        _ = b*(x*st x)*b := by rw [hcomm]
        _ = b*(x*st x*b) := by rw [mul_assoc]
        _ = b*(b*(x*st x)) := by rw [hcomm]
        _ = p := by rw [← mul_assoc, hbb]
    have hrq : st x*(b*b)*x*q = st x*(b*b)*x := by rw [mul_assoc _ x q, hxq]
    have hqr : q*(st x*(b*b)*x) = q := by
      calc q*(st x*(b*b)*x) = y*(x*st x*(b*b))*x := by rw [← hyx]; simp only [mul_assoc]
        _ = q := by rw [hw, mul_assoc, hpx, hyx]
    have hsr : st (st x*(b*b)*x) = st x*(b*b)*x := by
      simp only [hsm, hss, hb, mul_assoc]
    have := congrArg st hqr
    rw [hsm, hsr, hq, hrq] at this
    rw [hsm, hss, hb]
    calc st x * b * (b * x) = st x*(b*b)*x := by simp only [mul_assoc]
      _ = q := this

theorem p3c (p q r v w : R) (hp : p*p = p) (hr : r*r = r) (h1 : st v * v = p) (h2 : v * st v = q)
    (h3 : st w * w = q) (h4 : w * st w = r) : st (w*v) * (w*v) = p ∧ (w*v) * st (w*v) = r := by
  constructor
  · calc st (w*v) * (w*v) = st v * (st w * w) * v := by rw [hsm]; simp only [mul_assoc]
      _ = p := by rw [h3, ← h2]; simp only [← mul_assoc]; rw [h1, mul_assoc, h1, hp]
  · calc (w*v) * st (w*v) = w * (v * st v) * st w := by rw [hsm]; simp only [mul_assoc]
      _ = r := by rw [h2, ← h3]; simp only [← mul_assoc]; rw [h4, mul_assoc, h4, hr]

end
end OMA.H

open OMA.S_mo_238116 in
theorem OMA.solution : type_of% @OMA.S_mo_238116.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R S e zinv he h1 h2
    let _ := OMA.H.toRing S
    exact OMA.H.p1 S.star S.star_mul S.star_invol S.star_add e zinv he h1 h2
  · intro R S
    let _ := OMA.H.toRing S
    refine ⟨fun e f he hf => OMA.H.p2a e f he hf,
      fun p q _ _ ⟨v, h1, h2⟩ => ⟨S.star v, v, h1, h2⟩, ?_⟩
    intro p q x y b _ hq _ hyx hpx hxq hb _ _ hcomm hbb
    exact OMA.H.p2c S.star S.star_mul S.star_invol p q x y b hq.1 hyx hpx hxq hb hcomm hbb
  · intro R S
    let _ := OMA.H.toRing S
    have hm : ∀ a b : R, S.mul a b = a * b := fun _ _ => rfl
    have ha : ∀ a b : R, S.add a b = a + b := fun _ _ => rfl
    have h0 : S.zero = (0 : R) := rfl
    have h1 : S.one = (1 : R) := rfl
    obtain ⟨st0, -, st1⟩ := OMA.H.stbasic S.star S.star_mul S.star_invol S.star_add
    refine ⟨fun p hp => ⟨p, by rw [hp.1]; exact hp.2, by rw [hp.1]; exact hp.2⟩,
      fun p q ⟨v, h1, h2⟩ => ⟨S.star v, by rw [S.star_invol]; exact h2,
        by rw [S.star_invol]; exact h1⟩,
      fun p q r hp _ hr ⟨v, h1, h2⟩ ⟨w, h3, h4⟩ =>
        ⟨S.mul w v, OMA.H.p3c S.star S.star_mul S.star_invol p q r v w hp.2 hr.2 h1 h2 h3 h4⟩,
      ?_, ?_, ?_⟩
    · intro p q hp hq
      simp only [IsProj, diag2, mat2StarRing, Mat2.mk.injEq, hm, ha, h0, h1, st0] at hp hq ⊢
      simp [hp.1, hp.2, hq.1, hq.2]
    · intro p₁ p₂ q₁ q₂ ⟨v, hv1, hv2⟩ ⟨w, hw1, hw2⟩
      refine ⟨⟨v, 0, 0, w⟩, ?_⟩
      simp only [diag2, mat2StarRing, Mat2.mk.injEq, hm, ha, h0, h1, st0] at hv1 hv2 hw1 hw2 ⊢
      simp [hv1, hv2, hw1, hw2]
    · simp only [IsUnitary, IsProj, MvNEquiv, swapMat2, diag2, mat2StarRing, Mat2.mk.injEq, hm, ha,
        h0, h1, st0, st1]
      refine ⟨by simp, fun p q => ⟨by simp, fun hp hq => ⟨⟨0, q, p, 0⟩, ?_⟩⟩⟩
      simp [st0, hp.1, hp.2, hq.1, hq.2]
  · intro K R half hh h10
    let _ := OMA.H.toCRing R
    have hm : ∀ a b : K, R.mul a b = a * b := fun _ _ => rfl
    have ha : ∀ a b : K, R.add a b = a + b := fun _ _ => rfl
    have hn : ∀ a : K, R.neg a = -a := fun _ => rfl
    have h0 : R.zero = (0 : K) := rfl
    have h1 : R.one = (1 : K) := rfl
    intro M e p zinv
    simp only [M, e, p, zinv, IsIdemp, IsProj, OMA.S_mo_238116.AlgEquiv, kaplanskyZ, mat2StarRing,
      commStarRing, Mat2.mk.injEq, hm, ha, hn, h0, h1, id] at hh h10 ⊢
    refine ⟨by simp, ?_, ?_, ?_, ?_, by simp, ⟨1, 0, 0, 0⟩, ⟨1, 1, 0, 0⟩, by simp⟩
    · intro h
      simp only [Mat2.mk.injEq] at h
      exact h10 h.2.1.symm
    all_goals refine ⟨?_, ?_, ?_, ?_⟩ <;> first | ring1 | linear_combination hh
