import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R2_H2_R1_H1_R1_H1_R1

-- Credit: @damred

/-!
# The prime-power branch at 17

Write p = 1 + 360k. Two square extractions in the equation
a⁴ + b⁴ = 17 · (17^(90k))⁴ give a quartic Thue–Mahler equation.
In ℤ[i, σ], σ² = 4+i, its left side is the absolute norm of
x + (4+i+(1+i)σ)y. A direct descent by the unit 2+σ and division by
1+i±σ give a two-exponent description. Two independent linear conditions
on the coefficients force both exponents to vanish, by lifting at 13.
-/

namespace Seventeen

abbrev G := QuadraticAlgebra ℤ (-1) 0
abbrev W := QuadraticAlgebra G ⟨4,1⟩ 0

def mk (a b c d : ℤ) : W := ⟨⟨a,b⟩,⟨c,d⟩⟩
def N (w : W) : ℤ := w.norm.norm
def mu (w : W) : ℤ := w.im.norm
def Plane (w : W) : Prop := w.re.im = w.im.re ∧ w.im.re = w.im.im

def I : W := mk 0 1 0 0
def U (s : Bool) : W := if s then mk 2 0 1 0 else mk 0 2 0 (-1)
def B (s : Bool) : W := if s then mk 1 1 1 0 else mk 1 1 (-1) 0

lemma nmul (w v : W) : N (w*v) = N w * N v := by simp only [N, map_mul]
lemma inv (s : Bool) : U s * U (!s) = 1 := by cases s <;> decide
lemma nu (s : Bool) : N (U s) = 1 := by cases s <;> decide
lemma nb (s : Bool) : N (B s) = 17 := by cases s <;> decide

lemma gnorm (w : G) : w.norm = w.re^2 + w.im^2 := by
  rw [QuadraticAlgebra.norm_def]
  ring

lemma nn (w : G) : 0 ≤ w.norm := by rw [gnorm]; positivity

lemma smaller (w : W) (hw : N w = 1) (hm : 0 < mu w) :
    ∃ s, mu (U s*w) < mu w := by
  have h1 : 8 * mu w ≤ mu (U true*w) + mu (U false*w) := by
    simp [mu, U, mk, gnorm]
    nlinarith [sq_nonneg w.re.re, sq_nonneg w.re.im]
  let v : G := w.re^2 - (⟨4,2⟩ : G)*w.im^2
  have h2 : mu (U true*w) * mu (U false*w) + v.norm = 2 * N w + 2 * (mu w)^2 := by
    simp [N, mu, U, mk, v, QuadraticAlgebra.norm_def, sq]
    ring
  rw [hw] at h2
  by_contra! h
  have h3 := mul_nonneg (sub_nonneg.mpr (h true)) (sub_nonneg.mpr (h false))
  nlinarith [mul_le_mul_of_nonneg_right h1 hm.le, nn v]

def UnitShape (w : W) : Prop :=
  ∃ (j : Fin 4) (d : Bool) (n : ℕ), w = I^j.val * U d^n

lemma unit_step {s : Bool} {w : W} (h : UnitShape (U s * w)) : UnitShape w := by
  obtain ⟨j,d,n,he⟩ := h
  have e : w = I^j.val * (U d^n * U (!s)) := by
    rw [← mul_assoc, ← he, mul_right_comm, inv, one_mul]
  by_cases hd : d = !s
  · exact ⟨j,d,n+1,by simpa [hd,pow_succ] using e⟩
  have hds : d = s := by cases d <;> cases s <;> simp_all
  subst d
  cases n with
  | zero => exact ⟨j,!s,1,by simpa using e⟩
  | succ n => exact ⟨j,s,n,by simpa [pow_succ, mul_assoc, inv] using e⟩

lemma unit_base (w : W) (h : N w = 1) (hz : mu w = 0) : UnitShape w := by
  rw [mu, gnorm] at hz
  have h1 : w.im.re = 0 := by nlinarith [sq_nonneg w.im.im]
  have h2 : w.im.im = 0 := by nlinarith [sq_nonneg w.im.re]
  have hw : w = mk w.re.re w.re.im 0 0 := by ext <;> simp [mk,h1,h2]
  rw [hw] at h
  have eq : (w.re.re^2 + w.re.im^2)^2 = 1 := by
    convert h using 1
    simp [N, mk, QuadraticAlgebra.norm_def]
    ring
  have sum : w.re.re^2 + w.re.im^2 = 1 := by nlinarith [sq_nonneg w.re.re, sq_nonneg w.re.im]
  have ha : -1 ≤ w.re.re ∧ w.re.re ≤ 1 := by constructor <;> nlinarith [sq_nonneg w.re.im]
  have hb : -1 ≤ w.re.im ∧ w.re.im ≤ 1 := by constructor <;> nlinarith [sq_nonneg w.re.re]
  suffices h : ∃ j : Fin 4, mk w.re.re w.re.im 0 0 = I^j.val by
    obtain ⟨j,hj⟩ := h
    exact ⟨j,true,0,by simpa using hw.trans hj⟩
  generalize w.re.re = a, w.re.im = b at *
  obtain ⟨ha1,ha2⟩ := ha
  obtain ⟨hb1,hb2⟩ := hb
  interval_cases a <;> interval_cases b <;> norm_num at sum <;> decide

lemma unit_shape (w : W) (h : N w = 1) : UnitShape w := by
  suffices ∀ k : ℕ, ∀ z : W, N z = 1 → mu z = k → UnitShape z by
    exact this (mu w).toNat w h (Int.toNat_of_nonneg (nn w.im)).symm
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro z hz hm
    by_cases h0 : mu z = 0
    · exact unit_base z hz h0
    obtain ⟨s,hs⟩ := smaller z hz (by omega)
    have hnn : 0 ≤ mu (U s*z) := nn _
    exact unit_step (ih (mu (U s*z)).toNat (by omega) _ (by rw [nmul, nu, hz, one_mul])
      (Int.toNat_of_nonneg hnn).symm)

/- ## Division above 17

The three values test divisibility at σ = 0 over i = −4, and σ = ±5
over i = 4. Only the plus sign can vanish at a primitive input.
-/

def cut (w : W) : ℤ := w.re.re - 4*w.re.im
def plus (w : W) : ℤ := w.re.re + 4*w.re.im + 5*w.im.re + 20*w.im.im
def minus (w : W) : ℤ := w.re.re + 4*w.re.im - 5*w.im.re - 20*w.im.im

lemma cut_mul (w v : W) :
    (cut (w*v) : ZMod 17) = (cut w : ZMod 17) * (cut v : ZMod 17) := by
  simp [cut]
  grind

lemma minus_mul (w v : W) :
    (minus (w*v) : ZMod 17) = (minus w : ZMod 17) * (minus v : ZMod 17) := by
  simp [minus]
  grind

lemma split (w : W) :
    (N w : ZMod 17) = (cut w : ZMod 17)^2 * (minus w : ZMod 17) * (plus w : ZMod 17) := by
  simp [N, cut, plus, minus, QuadraticAlgebra.norm_def]
  grind

lemma beta_dvd (w : W) (h : (plus w : ZMod 17) = 0) : ∃ v, w = B false * v := by
  obtain ⟨t,ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
  unfold plus at ht
  let b := w.re.im
  let c := w.im.re
  let d := w.im.im
  refine ⟨mk (-3*t+b+4*d) (-5*t+b+c+5*d) (-4*t+b+c+5*d) (-t+d), ?_⟩
  ext <;> simp [mk, B, b, c, d] <;> first | ring1 | linear_combination ht

lemma factor (n : ℕ) (w : W) (hw : N w = 17^n)
    (h0 : (cut w : ZMod 17) ≠ 0) (h1 : (minus w : ZMod 17) ≠ 0) :
    ∃ v, N v = 1 ∧ w = B false^n * v := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  induction n generalizing w with
  | zero => exact ⟨w, by simpa using hw, by simp⟩
  | succ n ih =>
    have hp : (plus w : ZMod 17) = 0 := by
      have h := split w
      rw [hw, Int.cast_pow, Int.cast_ofNat, show (17 : ZMod 17) = 0 by decide,
        zero_pow (Nat.succ_ne_zero _)] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (mul_ne_zero (pow_ne_zero _ h0) h1)
    obtain ⟨u,rfl⟩ := beta_dvd w hp
    rw [nmul, nb, pow_succ'] at hw
    rw [cut_mul] at h0
    rw [minus_mul] at h1
    obtain ⟨v, hv, hu⟩ := ih u (mul_left_cancel₀ (by decide : (17 : ℤ) ≠ 0) hw)
      (right_ne_zero_of_mul h0) (right_ne_zero_of_mul h1)
    exact ⟨v,hv,by rw [hu,pow_succ',mul_assoc]⟩

/- ## The two directions at 13 -/

def Digit (t : ℤ) (a d : W) : Prop :=
  ∃ v : W, a = 1 + (13*t) • (d + (13 : ℤ) • v)

def ray : W := mk 11 2 4 6
def tangent (s : Bool) : W := if s then mk 0 0 7 4 else mk 0 0 6 9

private def residual (w d : W) : W :=
  let v := w - 1 - (13 : ℤ) • d
  mk (v.re.re / 169) (v.re.im / 169) (v.im.re / 169) (v.im.im / 169)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma digitB : Digit 1 (B false^180) ray := by
  refine ⟨residual (B false^180) ray, ?_⟩
  decide +kernel

lemma digitU (s : Bool) : Digit 1 (U s^12) (tangent s) := by
  refine ⟨residual (U s^12) (tangent s), ?_⟩
  cases s <;> decide +kernel

private def planeMod (w : W) : Prop :=
  13 ∣ w.re.im - w.im.re ∧ 13 ∣ w.im.re - w.im.im

private instance (w : W) : Decidable (planeMod w) := by unfold planeMod; infer_instance

set_option maxHeartbeats 1000000 in
lemma firstDigit : ∀ (d : Bool) (j : Fin 4) (r : Fin 12),
    planeMod (I^j.val * U d^r.val) → I^j.val * U d^r.val = 1 ∨ I^j.val * U d^r.val = -1 := by
  decide +kernel

namespace Digit
variable {t : ℤ} {a b d f : W}

lemma mul (ha : Digit t a d) (hb : Digit t b f) : Digit t (a*b) (d+f) := by
  obtain ⟨v,rfl⟩ := ha
  obtain ⟨w,rfl⟩ := hb
  refine ⟨v+w+t • ((d + (13:ℤ) • v)*(f + (13:ℤ) • w)), ?_⟩
  simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_ofNat]
  ring

lemma pow (ha : Digit t a d) (n : ℕ) : Digit t (a^n) ((n:ℤ) • d) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_smul, one_smul]
    exact ih.mul ha

private def poly13 (y : W) : W :=
  6 + 286*y + 9295*y^2 + 217503*y^3 + 3770052*y^4 + 49010676*y^5 +
    477854091*y^6 + 3451168435*y^7 + 17946075862*y^8 + 63626996238*y^9 + 137858491849*y^10 + 137858491849*y^11

private lemma expansion (y : W) :
    (1 + 13*y)^13 = 1 + 169*y + 2197*y^2*poly13 y := by
  unfold poly13
  ring

lemma lift (ha : Digit t a d) : Digit (13*t) (a^13) d := by
  obtain ⟨v,rfl⟩ := ha
  let x := d + (13:ℤ) • v
  refine ⟨v + t • (x^2 * poly13 (t • x)), ?_⟩
  simp only [x, zsmul_eq_mul, Int.cast_mul, Int.cast_ofNat]
  rw [mul_assoc (13:W), expansion]
  ring

lemma zero (ha : Digit t a d) (ht : 0 < t) (hp : Plane a) :
    13 ∣ d.re.im - d.im.re ∧ 13 ∣ d.im.re - d.im.im := by
  obtain ⟨v,rfl⟩ := ha
  simp only [Plane, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
    zero_add,
    QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_smul,
    QuadraticAlgebra.im_smul, smul_eq_mul] at hp
  have ht' : (13:ℤ)*t ≠ 0 := by positivity
  have he1 := mul_left_cancel₀ ht' hp.1
  have he2 := mul_left_cancel₀ ht' hp.2
  omega

lemma base (ha : Digit 1 a d) (h : Plane (a*b)) :
    13 ∣ b.re.im - b.im.re ∧ 13 ∣ b.im.re - b.im.im := by
  obtain ⟨v,rfl⟩ := ha
  rw [add_mul, one_mul, smul_mul_assoc] at h
  simp only [Plane, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
    QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, smul_eq_mul,mul_one] at h
  omega

end Digit

lemma contradict_plane (k : ℕ) (hk : 0 < k) (m : ℕ) (s : Bool)
    (t : ℤ) (ht : 0 < t) (a b : W) (ha : Digit t a ray)
    (hb : Digit t b (tangent s)) (hp : Plane (a^k * b^m)) : False := by
  induction k using Nat.strong_induction_on generalizing m t a b with
  | h k ih =>
    have h0 := ((ha.pow k).mul (hb.pow m)).zero ht hp
    have div : 13 ∣ k ∧ 13 ∣ m := by
      cases s <;> simp only [ray, tangent, mk, Bool.false_eq_true, ↓reduceIte,
        QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_smul,
        QuadraticAlgebra.im_smul, smul_eq_mul] at h0 <;> omega
    obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩ := div
    rw [pow_mul, pow_mul] at hp
    exact ih i (by omega) (by omega) j (13*t) (by positivity) _ _ ha.lift hb.lift hp

lemma thue (k : ℕ) (hk : 0 < k) (w : W) (hw : N w = 17^(180*k))
    (h0 : (cut w : ZMod 17) ≠ 0) (h1 : (minus w : ZMod 17) ≠ 0)
    (hp : Plane w) : False := by
  obtain ⟨v,hv,rfl⟩ := factor (180*k) w hw h0 h1
  obtain ⟨j,d,n,rfl⟩ := unit_shape v hv
  let r : Fin 12 := ⟨n%12, Nat.mod_lt _ (by decide)⟩
  let m := n/12
  have hn : n = 12*m + r.val := (Nat.div_add_mod n 12).symm
  have hc : Plane ((B false^180)^k * (U d^12)^m * (I^j.val * U d^r.val)) := by
    rw [← pow_mul, ← pow_mul, mul_assoc, mul_left_comm (U d ^ _), ← pow_add, ← hn]
    exact hp
  have hfirst := firstDigit d j r (((digitB.pow k).mul ((digitU d).pow m)).base hc)
  apply contradict_plane k hk m d 1 (by decide) _ _ digitB (digitU d)
  rcases hfirst with h | h
  · rwa [h, mul_one] at hc
  · simpa only [h, mul_neg_one, Plane, QuadraticAlgebra.re_neg,
      QuadraticAlgebra.im_neg, neg_inj] using hc

/- ## Two square extractions over the integers -/

lemma take_sq {a b c : ℤ} (ha : 0 ≤ a) (h : IsCoprime a b) (he : a*b = c^2) :
    ∃ r : ℤ, a = r^2 := by
  obtain ⟨r,hr|hr⟩ := Int.sq_of_isCoprime h he
  · exact ⟨r,hr⟩
  exact ⟨r,by nlinarith [sq_nonneg r]⟩

lemma split_pair {p q t : ℤ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hc : IsCoprime p q)
    (he : p*q = 17*t^2) (h17 : 17 ∣ q) :
    ∃ u v : ℤ, p = u^2 ∧ q = 17*v^2 ∧ t = u*v := by
  obtain ⟨r,rfl⟩ := h17
  have hpr : IsCoprime p r := (IsCoprime.mul_right_iff.mp hc).2
  have ep : p*r = t^2 := by linarith
  obtain ⟨u,hu⟩ := take_sq hp hpr ep
  obtain ⟨v,hv⟩ := take_sq (show 0 ≤ r by omega) hpr.symm ((mul_comm ..).trans ep)
  have eq : t^2 = (u*v)^2 := by rw [←ep,hu,hv,mul_pow]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with e | e
  · exact ⟨u,v,hu,by rw [hv],e⟩
  · exact ⟨u,-v,hu,by rw [hv,neg_sq],by rw [mul_neg,e]⟩

lemma extract {a b c : ℤ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hoa : a % 2 = 1) (heb : b % 2 = 0) (hoc : c % 2 = 1)
    (hcop : IsCoprime a c) (h : a^2 = 17*b^2 + c^2) :
    ∃ u v : ℤ, a = u^2 + 17*v^2 ∧ b = 2*u*v ∧ (u^2-17*v^2 = c ∨ u^2-17*v^2 = -c) := by
  let p := (a + c)/2
  let q := (a - c)/2
  let t := b/2
  have hp : 0 ≤ p := by unfold p; omega
  have hca : c ≤ a := by nlinarith [sq_nonneg b]
  have hq : 0 ≤ q := by unfold q; omega
  have ea : a = p+q := by unfold p q; omega
  have ec : c = p-q := by unfold p q; omega
  have eb : b = 2*t := by unfold t; omega
  have cp : IsCoprime p q := by
    obtain ⟨x,y,hxy⟩ := hcop
    refine ⟨x+y,x-y,?_⟩
    rw [ea,ec] at hxy
    linear_combination hxy
  have ep : p*q = 17*t^2 := by
    rw [ea,ec,eb] at h
    nlinarith
  have pr : Prime (17 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  rcases pr.dvd_or_dvd (show (17 : ℤ) ∣ p*q from ⟨_, ep⟩) with h17 | h17
  · obtain ⟨u,v,hu,hv,ht⟩ := split_pair hq hp cp.symm ((mul_comm ..).trans ep) h17
    exact ⟨u,v, by rw [ea,hu,hv,add_comm], by rw [eb,ht,mul_assoc],
      Or.inr (by rw [ec,hu,hv]; ring)⟩
  · obtain ⟨u,v,hu,hv,ht⟩ := split_pair hp hq cp ep h17
    exact ⟨u,v, by rw [ea,hu,hv], by rw [eb,ht,mul_assoc],
      Or.inl (by rw [ec,hu,hv])⟩

lemma mod_sq (x : ℤ) : x^2 % 4 = x % 2 := by
  have h : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases h with h|h|h|h <;> rw [sq, Int.mul_emod, h] <;> omega

lemma first {a b z : ℤ} (ha : a%2 = 0) (hb : b%2 = 1) (hz : z%2 = 1)
    (h17 : IsCoprime 17 b) (hzb : IsCoprime z b) (h : a^4 + b^4 = 17*z^4) :
    ∃ u v : ℤ, 0 ≤ u ∧ u^2 = 17*v^2 + b^2 ∧ z^2 = u^2+8*u*v+17*v^2 := by
  let A := 17*z^2 - 4*a^2
  let D := a^2 - 4*z^2
  have hpos : 0 ≤ A := by
    unfold A
    nlinarith [sq_nonneg (4*a^2+17*z^2), sq_nonneg (b^2), sq_nonneg (z^2),
      sq_nonneg a, sq_nonneg z]
  have hcop : IsCoprime A (b^2) := by
    have hc : IsCoprime (17*z^4) (b^2) := h17.pow_right.mul_left hzb.pow
    have ht := hc.add_mul_right_left (16*b^2)
    rw [show 17*z^4 + 16*b^2*b^2 = A*(17*z^2+4*a^2) by
      dsimp [A]; linear_combination 16*h] at ht
    exact ht.of_mul_left_left
  have hn : A^2 = 17*D^2 + (b^2)^2 := by
    dsimp [A,D]
    linear_combination -h
  obtain ⟨u,v,eA,eD,he⟩ := extract hpos (sq_nonneg b)
    (by have := mod_sq z; dsimp [A]; omega)
    (by have := mod_sq a; dsimp [D]; omega)
    (by have := mod_sq b; omega) hcop hn
  have hz' : z^2 = u^2 + 8*u*v + 17*v^2 := by
    dsimp [A,D] at eA eD
    linear_combination eA + 4*eD
  suffices ∃ U V : ℤ, U^2 = 17*V^2 + b^2 ∧ z^2 = U^2+8*U*V+17*V^2 by
    obtain ⟨U,V,hu,hv⟩ := this
    rcases le_total 0 U with hU|hU
    · exact ⟨U,V,hU,hu,hv⟩
    · exact ⟨-U,-V,by omega, by rw [neg_sq,neg_sq,hu], by rw [hv]; ring⟩
  rcases he with h1|h1
  · exact ⟨u,v,by linarith,hz'⟩
  · exact ⟨4*u+17*v,-u-4*v,by linear_combination -h1, by rw [hz']; ring⟩

lemma second {u v b z : ℤ} (hu : 0 ≤ u) (hb : 0 ≤ b) (hob : b%2 = 1)
    (hzb : IsCoprime z b) (h : u^2 = 17*v^2 + b^2) (he : z^2 = u^2+8*u*v+17*v^2) :
    ∃ x y : ℤ, N (mk (x+4*y) y y y) = z^2 ∧ (x^2-17*y^2 = b ∨ x^2-17*y^2 = -b) := by
  have hc : IsCoprime u b := by
    have h1 := (show IsCoprime (z^2) b from hzb.pow_left).add_mul_right_left b
    rw [show z^2+b*b = u*(2*u+8*v) by linarith] at h1
    exact h1.of_mul_left_left
  have par : u % 2 = 1 ∧ v % 2 = 0 := by
    have := mod_sq u
    have := mod_sq v
    have := mod_sq b
    omega
  obtain ⟨x,y,hx,hy,hb'⟩ := extract hu hb par.1 par.2 hob hc h
  refine ⟨x,y,?_,hb'⟩
  rw [he,hx,hy]
  simp [N, mk, QuadraticAlgebra.norm_def]
  ring

theorem no17 {a b p : ℕ} (ha : 2 ∣ a) (hb : b%2 = 1) (hc : b.Coprime 17)
    (hp : 1801 ≤ p) (hr : p % 360 = 1) : a^4+b^4 ≠ 17^p := by
  intro h
  let k := p / 360
  let z : ℤ := 17^(90*k)
  have hk : 0 < k := by unfold k; omega
  have ez : p = 1 + 90*k*4 := by unfold k; omega
  have h17 : IsCoprime (17 : ℤ) (b : ℤ) := by
    exact Int.isCoprime_iff_nat_coprime.mpr (by simpa using hc.symm)
  have hz : z % 2 = 1 := by
    apply Int.odd_iff.mp
    exact (by decide : Odd (17 : ℤ)).pow
  have hzb : IsCoprime z (b:ℤ) := h17.pow_left
  have he : (a:ℤ)^4 + (b:ℤ)^4 = 17*z^4 := by
    rw [ez,pow_add,pow_one,pow_mul] at h
    dsimp [z]
    exact_mod_cast h
  obtain ⟨u,v,hu,hv,he'⟩ := first (by omega) (by omega) hz h17 hzb he
  obtain ⟨x,y,hn,hxy⟩ := second hu (by positivity) (by omega) hzb hv he'
  have hx : (x : ZMod 17) ≠ 0 := by
    intro hx
    have hxx := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hx
    have hd : (17:ℤ) ∣ x^2-17*y^2 := dvd_sub (dvd_pow hxx (by decide)) (dvd_mul_right ..)
    have hdb : (17:ℤ) ∣ (b:ℤ) := by rcases hxy with h'|h' <;> rw [h'] at hd <;> simpa using hd
    exact (by decide : ¬ IsUnit (17:ℤ)) (h17.isUnit_of_dvd hdb)
  rw [show z^2 = (17:ℤ)^(180*k) by
    dsimp [z]; rw [← pow_mul]; congr 1; omega] at hn
  apply thue k hk _ hn
  · simpa [cut, mk] using hx
  · simp [minus, mk]
    grind
  · exact ⟨rfl,rfl⟩

end Seventeen

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H2_R1_H1_R1_H1_R1.H1 := by
  intro a b p _ _ _ ha hb par _ hp hr
  rcases par with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact Seventeen.no17 h1 h2 hb hp hr
  · rw [add_comm]
    exact Seventeen.no17 h1 h2 ha hp hr
