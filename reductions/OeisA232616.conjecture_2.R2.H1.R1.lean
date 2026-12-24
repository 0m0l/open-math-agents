import OMAReductions.R_OeisA232616_conjecture_2_R2

-- Reduction OeisA232616.conjecture_2.R2.H1.R1 of step OeisA232616.conjecture_2.R2.H1
-- Credit: @MacChan1203

namespace OMA.R_OeisA232616_conjecture_2_R2_H1_R1

/-!
Write n = 2t + 1. Divide z and x^t by their gcd d. This produces a
primitive Pell-type equation w^2 + r = x v^2 with n = d^2 r.
The key point is that every prime of x still divides v: losing even one
would force d to absorb at least 2^t, whereas d^2 is at most 2t + 1.
Thus the remaining exponent factor r is coprime to the entire base.
This argument needs no assumption about individual prime valuations.
-/

/-- A square base would put two different squares too close together. -/
private theorem nonsquare {x z n : ℕ} (hx : 1 < x) (hn : 1 < n)
    (he : x ^ n = z ^ 2 + n) : ¬ IsSquare x := by
  rintro ⟨a, ha⟩
  rw [ha, mul_pow] at he
  have ha2 : 2 ≤ a := by
    by_contra! h
    have : a * a ≤ 1 * 1 := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hb : n < a ^ n := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left ha2 n)
  have hl : z < a ^ n := by
    by_contra! h
    have := Nat.mul_le_mul h h
    rw [← sq] at this
    nlinarith
  have hm := Nat.mul_le_mul (show z + 1 ≤ a ^ n from hl) hl.le
  nlinarith

private theorem small_gcd {d t : ℕ} (ht : 0 < t) (hd : d ^ 2 ≤ 2 * t + 1) :
    d < 2 ^ t := by
  have h : t + 1 ≤ 2 ^ t := Nat.lt_two_pow_self
  nlinarith [Nat.mul_le_mul h h, Nat.mul_self_lt_mul_self_iff.mpr ht]

/-- No prime of the base can disappear in the primitive quotient. -/
private theorem support {d t x v : ℕ} (hd : 0 < d) (hlt : d < 2 ^ t)
    (hv : d * v = x ^ t) {q : ℕ} (hq : q.Prime) (hqx : q ∣ x) : q ∣ v := by
  by_contra h
  have hdv : q ^ t ∣ d * v := hv.symm ▸ pow_dvd_pow_of_dvd hqx t
  have hqd := ((hq.coprime_iff_not_dvd.mpr h).pow_left t).dvd_of_dvd_mul_right hdv
  exact (not_lt_of_ge (Nat.le_of_dvd hd hqd)) (hlt.trans_le (Nat.pow_le_pow_left hq.two_le _))

/-- A primitive solution has no common prime between x and r, or between w and r. -/
private theorem primitive {x w r v : ℕ} (hcop : w.Coprime v)
    (hs : ∀ q : ℕ, q.Prime → q ∣ x → q ∣ v)
    (he : x * v ^ 2 = w ^ 2 + r) : x.Coprime r ∧ w.Coprime r := by
  have hdis : ∀ q : ℕ, q.Prime → q ∣ w → q ∣ v → False := by
    intro q hq hqw hqv
    exact hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqw hqv)
  constructor
  · apply Nat.coprime_of_dvd
    intro q hq hqx hqr
    have hsum : q ∣ w ^ 2 + r := he ▸ dvd_mul_of_dvd_left hqx (v ^ 2)
    exact hdis q hq (hq.dvd_of_dvd_pow ((Nat.dvd_add_iff_left hqr).mpr hsum)) (hs q hq hqx)
  · apply Nat.coprime_of_dvd
    intro q hq hqw hqr
    have hprod : q ∣ x * v ^ 2 := by
      rw [he]
      exact dvd_add (hqw.trans (dvd_pow_self w (by decide : 2 ≠ 0))) hqr
    apply hdis q hq hqw
    exact (hq.dvd_mul.mp hprod).elim (hs q hq) hq.dvd_of_dvd_pow

private theorem even_residue {x n z : ℕ} (hn : 3 ≤ n) (ho : ¬ 2 ∣ n)
    (he : x ^ n = z ^ 2 + n) (hx : 2 ∣ x) : n % 8 = 7 := by
  have h8 : 8 ∣ z ^ 2 + n := by
    rw [← he]
    exact pow_dvd_pow_of_dvd_of_le hx hn
  have hsq : z ^ 2 % 8 = 0 ∨ z ^ 2 % 8 = 1 ∨ z ^ 2 % 8 = 4 := by
    rw [Nat.pow_mod]
    have h := Nat.mod_lt z (by decide : 0 < 8)
    interval_cases z % 8 <;> decide
  have := Nat.mod_eq_zero_of_dvd h8
  omega

/-- The primitive case. For an even base only the class 7 modulo 8 remains. -/
def H1 : Prop :=
  ∀ x z n : ℕ, 1 < x → ¬ IsSquare x → 1 < z → 3 ≤ n → ¬ 2 ∣ n →
    x.Coprime n → z.Coprime n → (2 ∣ x → n % 8 = 7) →
    x ^ n = z ^ 2 + n → x = 2 ∧ n = 7 ∧ z = 11

/-- The imprimitive case, expressed as a primitive Pell-type equation.
Here d is a nontrivial odd square divisor parameter of the exponent.
Every prime of the base must occur in the denominator v of w/v. -/
def H2 : Prop :=
  ∀ x d r t v w : ℕ, 1 < x → ¬ IsSquare x → 1 < d → ¬ 2 ∣ d →
    0 < r → 0 < t → 0 < v → 0 < w → d < 2 ^ t →
    d ^ 2 * r = 2 * t + 1 → (2 ∣ x → (2 * t + 1) % 8 = 7) →
    d * v = x ^ t → w.Coprime v → x.Coprime r → w.Coprime r →
    (∀ q : ℕ, q.Prime → q ∣ x → q ∣ v) → x * v ^ 2 ≠ w ^ 2 + r

theorem main : H1 → H2 → OMA.R_OeisA232616_conjecture_2_R2.H1 := by
  intro hprim himprim x z n hx hz hn ho _ h
  have hz2 : 0 < z ^ 2 := pow_pos (by omega) _
  have he : x ^ n = z ^ 2 + n := by omega
  have hns := nonsquare hx hn he
  have h3 : 3 ≤ n := by omega
  have h8 := even_residue h3 ho he
  let t := n / 2
  have ht : 0 < t := by unfold t; omega
  have hn' : n = 2 * t + 1 := by unfold t; omega
  let d := z.gcd (x ^ t)
  let w := z / d
  let v := x ^ t / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega : 0 < z)
  have hw : d * w = z := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hv : d * v = x ^ t := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hcop : w.Coprime v := Nat.coprime_div_gcd_div_gcd hd
  have hscaled : d ^ 2 * (x * v ^ 2) = d ^ 2 * w ^ 2 + n := by
    calc
      _ = x * (d * v) ^ 2 := by ring
      _ = x ^ n := by rw [hv, hn', pow_succ x (2 * t), mul_comm 2 t, pow_mul, mul_comm]
      _ = _ := by rw [he, ← mul_pow, hw]
  have hd2 : d ^ 2 ∣ n :=
    (Nat.dvd_add_iff_right (dvd_mul_right (d ^ 2) (w ^ 2))).mpr
      (hscaled ▸ dvd_mul_right (d ^ 2) (x * v ^ 2))
  have hlt : d < 2 ^ t :=
    small_gcd ht (hn' ▸ Nat.le_of_dvd (by omega : 0 < n) hd2)
  obtain ⟨r, hr⟩ := hd2
  have hnorm : x * v ^ 2 = w ^ 2 + r := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hd 2)
    rw [mul_add, ← hr]
    exact hscaled
  have hs : ∀ q : ℕ, q.Prime → q ∣ x → q ∣ v := fun _ hq hqx =>
    support hd hlt hv hq hqx
  obtain ⟨hxr, hwr⟩ := primitive hcop hs hnorm
  by_cases h1 : d = 1
  · have hnr : n = r := by simpa [h1] using hr
    have hwz : w = z := by simpa [h1] using hw
    exact hprim x z n hx hns hz h3 ho (hnr.symm ▸ hxr) (hwz ▸ hnr.symm ▸ hwr) h8 he
  · have hodd : ¬ 2 ∣ d := by
      intro h2
      apply ho
      rw [hr, sq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 d) r
    have hrpos : 0 < r := Nat.pos_of_ne_zero (by
      intro h0
      rw [h0, mul_zero] at hr
      omega)
    have hvpos : 0 < v := Nat.pos_of_ne_zero (by
      intro h0
      rw [h0, mul_zero] at hv
      exact (pow_ne_zero t (by omega : x ≠ 0)) hv.symm)
    have hwpos : 0 < w := Nat.pos_of_ne_zero (by
      intro h0
      rw [h0, mul_zero] at hw
      omega)
    exact (himprim x d r t v w hx hns (by omega) hodd hrpos ht hvpos hwpos hlt
      (hr.symm.trans hn') (fun h2 => hn' ▸ h8 h2) hv hcop hxr hwr hs hnorm).elim

end OMA.R_OeisA232616_conjecture_2_R2_H1_R1
