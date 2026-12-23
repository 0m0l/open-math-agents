import OMAStatements.S_mo_86545


open OMA.S_mo_86545

namespace D62K

universe w
variable {K : Type w} [Field K]

theorem qBr_inv (q w : K) : qBr q⁻¹ w⁻¹ = qBr q w := by
  unfold qBr; rw [inv_inv, inv_inv]; grind

theorem qInt_inv (q : K) (n : Int) : qInt q⁻¹ n = qInt q n := by
  unfold qInt; rw [inv_zpow, qBr_inv]

theorem qFact_inv (q : K) (n : Nat) : qFact q⁻¹ n = qFact q n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [qFact, ih, qInt_inv]

theorem qBinom_inv (q : K) (n k : Nat) : qBinom q⁻¹ n k = qBinom q n k := by
  simp only [qBinom, qFact_inv]

theorem qid_core (q A B w : K) (hq : q - q⁻¹ ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0) (hw : w ≠ 0) :
    (A - A⁻¹) / (q - q⁻¹) * ((A * w - (A * w)⁻¹) / (q - q⁻¹)) +
      (B - B⁻¹) / (q - q⁻¹) * ((B⁻¹ * w - (B⁻¹ * w)⁻¹) / (q - q⁻¹)) =
    (A * B - (A * B)⁻¹) / (q - q⁻¹) * ((A * B⁻¹ * w - (A * B⁻¹ * w)⁻¹) / (q - q⁻¹)) := by
  have h1 : A * w ≠ 0 := mul_ne_zero hA hw
  have h2 : B⁻¹ * w ≠ 0 := mul_ne_zero (inv_ne_zero hB) hw
  have h3 : A * B ≠ 0 := mul_ne_zero hA hB
  have h4 : A * B⁻¹ * w ≠ 0 := mul_ne_zero (mul_ne_zero hA (inv_ne_zero hB)) hw
  grind

theorem qid (q : K) (hq0 : q ≠ 0) (hq : q - q⁻¹ ≠ 0) (w : K) (j k : Int) (hw : w ≠ 0) :
    qInt q j * qBr q (q ^ j * w) + qInt q k * qBr q (q ^ (-k) * w) =
      qInt q (j + k) * qBr q (q ^ (j - k) * w) := by
  unfold qInt qBr
  rw [zpow_neg, zpow_add₀ hq0, zpow_sub₀ hq0]
  have e : ∀ a b : K, a / b = a * b⁻¹ := fun a b => div_eq_mul_inv a b
  rw [e (q ^ j) (q ^ k)]
  exact qid_core q _ _ w hq (zpow_ne_zero j hq0) (zpow_ne_zero k hq0) hw


theorem qBr_invw (q w : K) : qBr q w⁻¹ = - qBr q w := by
  unfold qBr; rw [inv_inv]; grind

theorem zq (q : K) (hq0 : q ≠ 0) (n : Int) : q ^ (n + 1) = q ^ n * q := by
  rw [zpow_add₀ hq0, zpow_one]

theorem two_eq (q : K) (hq : q - q⁻¹ ≠ 0) : qInt q 2 = q + q⁻¹ := by
  unfold qInt qBr
  have e : q ^ (2 : Int) = q * q := by
    have h2 : (2 : Int) = 1 + 1 := rfl
    rw [h2, zpow_add₀ (fun h => hq (by rw [h]; grind)), zpow_one]
  rw [e]; grind

-- Laurent identities
theorem ser_core (q u : K) (hq0 : q ≠ 0) (hu : u ≠ 0) :
    (u * q * q - (u * q * q)⁻¹) - (q + q⁻¹) * (u * q - (u * q)⁻¹) + (u - u⁻¹) = 0 := by
  have := mul_ne_zero hu hq0
  have := mul_ne_zero (mul_ne_zero hu hq0) hq0
  grind

theorem ser1 (q u : K) (hq0 : q ≠ 0) (hq : q - q⁻¹ ≠ 0) (hu : u ≠ 0) :
    qBr q (u * q * q) - qInt q 2 * qBr q (u * q) + qBr q u = 0 := by
  rw [two_eq q hq]; unfold qBr
  have h := ser_core q u hq0 hu
  have e : (u * q * q - (u * q * q)⁻¹) / (q - q⁻¹) - (q + q⁻¹) * ((u * q - (u * q)⁻¹) / (q - q⁻¹)) +
      (u - u⁻¹) / (q - q⁻¹) =
      ((u * q * q - (u * q * q)⁻¹) - (q + q⁻¹) * (u * q - (u * q)⁻¹) + (u - u⁻¹)) / (q - q⁻¹) := by grind
  rw [e, h]; grind

-- [u/q] - [2][u] + [u q] = 0 form
theorem ser2 (q u : K) (hq0 : q ≠ 0) (hq : q - q⁻¹ ≠ 0) (hu : u ≠ 0) :
    qBr q (u * q⁻¹) - qInt q 2 * qBr q u + qBr q (u * q) = 0 := by
  have h := ser1 q (u * q⁻¹) hq0 hq (mul_ne_zero hu (inv_ne_zero hq0))
  have e1 : u * q⁻¹ * q * q = u * q := by grind
  have e2 : u * q⁻¹ * q = u := by grind
  rw [e1, e2] at h; grind


theorem mixed (q c t : K) (hq0 : q ≠ 0) (hq : q - q⁻¹ ≠ 0) (hc : c ≠ 0) (ht : t ≠ 0) :
    (qBr q (c * t) * qBr q t - qInt q 2 * qBr q (c * t) * qBr q (t * q) + qBr q (c * t * q) * qBr q (t * q)) * qBr q (c * q)
    + (qBr q t * qBr q (c * t) - qInt q 2 * qBr q t * qBr q (c * t * q) + qBr q (t * q) * qBr q (c * t * q)) * qBr q (c * q⁻¹) = 0 := by
  rw [two_eq q hq]; unfold qBr
  simp only [mul_inv, div_eq_mul_inv]
  have hq1 : q * q⁻¹ = 1 := by grind
  have hc1 : c * c⁻¹ = 1 := by grind
  have ht1 : t * t⁻¹ = 1 := by grind
  generalize (q - q⁻¹)⁻¹ = D
  generalize q⁻¹ = qi at *
  generalize c⁻¹ = ci at *
  generalize t⁻¹ = ti at *
  have h0 : ((c * t - ci * ti) * (t - ti) - (q + qi) * (c * t - ci * ti) * (t * q - ti * qi) +
        (c * t * q - ci * ti * qi) * (t * q - ti * qi)) * (c * q - ci * qi) +
      ((t - ti) * (c * t - ci * ti) - (q + qi) * (t - ti) * (c * t * q - ci * ti * qi) +
        (t * q - ti * qi) * (c * t * q - ci * ti * qi)) * (c * qi - ci * q) = 0 := by grind
  have h1 : ((c * t - ci * ti) * D * ((t - ti) * D) - (q + qi) * ((c * t - ci * ti) * D) * ((t * q - ti * qi) * D) +
        (c * t * q - ci * ti * qi) * D * ((t * q - ti * qi) * D)) * ((c * q - ci * qi) * D) +
      ((t - ti) * D * ((c * t - ci * ti) * D) - (q + qi) * ((t - ti) * D) * ((c * t * q - ci * ti * qi) * D) +
        (t * q - ti * qi) * D * ((c * t * q - ci * ti * qi) * D)) * ((c * qi - ci * q) * D)
      = (((c * t - ci * ti) * (t - ti) - (q + qi) * (c * t - ci * ti) * (t * q - ti * qi) +
        (c * t * q - ci * ti * qi) * (t * q - ti * qi)) * (c * q - ci * qi) +
      ((t - ti) * (c * t - ci * ti) - (q + qi) * (t - ti) * (c * t * q - ci * ti * qi) +
        (t * q - ti * qi) * (c * t * q - ci * ti * qi)) * (c * qi - ci * q)) * (D * D * D) := by grind
  rw [h0] at h1
  grind


theorem serreA (q X0 Y0 Z0 : K) (F1 F2 : Int → K) (hq0 : q ≠ 0) (hq : q - q⁻¹ ≠ 0)
    (hX : X0 ≠ 0) (hY : Y0 ≠ 0) (hZ : Z0 ≠ 0) (v : GTVec K) (p : GTPat) :
    E1Op (E1Op (E2Op q X0 Y0 Z0 F1 F2 v)) p -
          qInt q 2 * E1Op (E2Op q X0 Y0 Z0 F1 F2 (E1Op v)) p +
          E2Op q X0 Y0 Z0 F1 F2 (E1Op (E1Op v)) p = 0 := by
  obtain ⟨x, y, z⟩ := p
  simp only [E1Op, E2Op, gtA1, gtA2]
  have hu : q ^ (x - z) * (X0 / Z0) ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq0) (div_ne_zero hX hZ)
  have ht : q ^ (y - z) * (Y0 / Z0) ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq0) (div_ne_zero hY hZ)
  have hA : q ^ (x - 1 - (z - 1 - 1) + 1) * (X0 / Z0) = q ^ (x - z) * (X0 / Z0) * q * q := by
    rw [show x - 1 - (z - 1 - 1) + 1 = (x - z) + 1 + 1 by omega, zq q hq0, zq q hq0]; grind
  have hB : q ^ (x - 1 - (z - 1) + 1) * (X0 / Z0) = q ^ (x - z) * (X0 / Z0) * q := by
    rw [show x - 1 - (z - 1) + 1 = (x - z) + 1 by omega, zq q hq0]; grind
  have hC : q ^ (x - 1 - z + 1) * (X0 / Z0) = q ^ (x - z) * (X0 / Z0) := by
    rw [show x - 1 - z + 1 = x - z by omega]
  have hA' : q ^ (y - 1 - (z - 1 - 1) + 1) * (Y0 / Z0) = q ^ (y - z) * (Y0 / Z0) * q * q := by
    rw [show y - 1 - (z - 1 - 1) + 1 = (y - z) + 1 + 1 by omega, zq q hq0, zq q hq0]; grind
  have hB' : q ^ (y - 1 - (z - 1) + 1) * (Y0 / Z0) = q ^ (y - z) * (Y0 / Z0) * q := by
    rw [show y - 1 - (z - 1) + 1 = (y - z) + 1 by omega, zq q hq0]; grind
  have hC' : q ^ (y - 1 - z + 1) * (Y0 / Z0) = q ^ (y - z) * (Y0 / Z0) := by
    rw [show y - 1 - z + 1 = y - z by omega]
  rw [hA, hB, hC, hA', hB', hC']
  have s1 := ser1 q _ hq0 hq hu
  have s2 := ser1 q _ hq0 hq ht
  generalize qBr q (q ^ (x - z) * (X0 / Z0) * q * q) = a2 at *
  generalize qBr q (q ^ (x - z) * (X0 / Z0) * q) = a1 at *
  generalize qBr q (q ^ (x - z) * (X0 / Z0)) = a0 at *
  generalize qBr q (q ^ (y - z) * (Y0 / Z0) * q * q) = b2 at *
  generalize qBr q (q ^ (y - z) * (Y0 / Z0) * q) = b1 at *
  generalize qBr q (q ^ (y - z) * (Y0 / Z0)) = b0 at *
  generalize qInt q 2 = two at *
  generalize qBr q (q ^ (x - 1 - y) * (X0 / Y0)) = D1
  generalize qBr q (q ^ (y - 1 - x) * (Y0 / X0)) = D2
  generalize v (x - 1, y, z - 1 - 1) = V1
  generalize v (x, y - 1, z - 1 - 1) = V2
  generalize F1 (x - 1) = f1
  generalize F2 (y - 1) = g1
  have e : a2 * f1 / D1 * V1 + b2 * g1 / D2 * V2 - two * (a1 * f1 / D1 * V1 + b1 * g1 / D2 * V2) +
      (a0 * f1 / D1 * V1 + b0 * g1 / D2 * V2) =
      (a2 - two * a1 + a0) * (f1 / D1 * V1) + (b2 - two * b1 + b0) * (g1 / D2 * V2) := by grind
  rw [e, s1, s2]; grind

theorem serreB (q X0 Y0 Z0 : K) (F1 F2 : Int → K) (hq0 : q ≠ 0) (hq : q - q⁻¹ ≠ 0)
    (hX : X0 ≠ 0) (hY : Y0 ≠ 0) (hZ : Z0 ≠ 0)
    (H7 : ∀ t : Int, qBr q (q ^ t * (X0 / Y0)) ≠ 0) (v : GTVec K) (p : GTPat) :
    E2Op q X0 Y0 Z0 F1 F2 (E2Op q X0 Y0 Z0 F1 F2 (E1Op v)) p -
          qInt q 2 * E2Op q X0 Y0 Z0 F1 F2 (E1Op (E2Op q X0 Y0 Z0 F1 F2 v)) p +
          E1Op (E2Op q X0 Y0 Z0 F1 F2 (E2Op q X0 Y0 Z0 F1 F2 v)) p = 0 := by
  obtain ⟨x, y, z⟩ := p
  simp only [E1Op, E2Op, gtA1, gtA2]
  have hP : q ^ (x - y) ≠ 0 := zpow_ne_zero _ hq0
  have hc : q ^ (x - y) * (X0 / Y0) ≠ 0 := mul_ne_zero hP (div_ne_zero hX hY)
  have ht : q ^ (y - z) * (Y0 / Z0) ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq0) (div_ne_zero hY hZ)
  have hut : q ^ (x - z) * (X0 / Z0) = q ^ (x - y) * (X0 / Y0) * (q ^ (y - z) * (Y0 / Z0)) := by
    rw [show x - z = (x - y) + (y - z) by omega, zpow_add₀ hq0]; grind
  have hinv : ∀ m : Int, q ^ (-m) * (Y0 / X0) = (q ^ m * (X0 / Y0))⁻¹ := by
    intro m; rw [zpow_neg, mul_inv]
    have : (X0 / Y0)⁻¹ = Y0 / X0 := by grind
    rw [this]
  have dd1 : q ^ (x - 1 - y) * (X0 / Y0) = q ^ (x - y) * (X0 / Y0) * q⁻¹ := by
    rw [show x - 1 - y = (x - y) + -1 by omega, zpow_add₀ hq0, zpow_neg, zpow_one]; grind
  have dd2 : q ^ (x - 1 - 1 - y) * (X0 / Y0) = q ^ (x - y) * (X0 / Y0) * q⁻¹ * q⁻¹ := by
    rw [show x - 1 - 1 - y = (x - y) + -1 + -1 by omega, zpow_add₀ hq0, zpow_add₀ hq0, zpow_neg, zpow_one]; grind
  have dd5 : q ^ (x - 1 - (y - 1)) * (X0 / Y0) = q ^ (x - y) * (X0 / Y0) := by
    rw [show x - 1 - (y - 1) = x - y by omega]
  have ddq : q ^ (x - y + 1) * (X0 / Y0) = q ^ (x - y) * (X0 / Y0) * q := by
    rw [zq q hq0]; grind
  have ddqq : q ^ (x - y + 1 + 1) * (X0 / Y0) = q ^ (x - y) * (X0 / Y0) * q * q := by
    rw [zq q hq0, zq q hq0]; grind
  have dd3 : q ^ (y - 1 - (x - 1)) * (Y0 / X0) = (q ^ (x - y) * (X0 / Y0))⁻¹ := by
    rw [show y - 1 - (x - 1) = -(x - y) by omega, hinv]
  have dd4 : q ^ (y - 1 - x) * (Y0 / X0) = (q ^ (x - y) * (X0 / Y0) * q)⁻¹ := by
    rw [show y - 1 - x = -(x - y + 1) by omega, hinv, ddq]
  have dd6 : q ^ (y - 1 - 1 - x) * (Y0 / X0) = (q ^ (x - y) * (X0 / Y0) * q * q)⁻¹ := by
    rw [show y - 1 - 1 - x = -(x - y + 1 + 1) by omega, hinv, ddqq]
  have z1 := H7 (x - 1 - y); rw [dd1] at z1
  have z2 := H7 (x - 1 - 1 - y); rw [dd2] at z2
  have z5 := H7 (x - y)
  have z6 := H7 (x - y + 1); rw [ddq] at z6
  have z7 := H7 (x - y + 1 + 1); rw [ddqq] at z7
  rw [dd1, dd2, dd3, dd4, dd5, dd6, qBr_invw, qBr_invw, qBr_invw]
  generalize q ^ (x - y) * (X0 / Y0) = c at *
  generalize htd : q ^ (y - z) * (Y0 / Z0) = t at *
  -- numerators
  have n1 : q ^ (x - 1 - z + 1) * (X0 / Z0) = c * t := by rw [show x - 1 - z + 1 = x - z by omega, hut]
  have n2 : q ^ (x - 1 - 1 - z + 1) * (X0 / Z0) = c * t * q⁻¹ := by
    rw [show x - 1 - 1 - z + 1 = (x - z) + -1 by omega, zpow_add₀ hq0, zpow_neg, zpow_one]
    rw [show q ^ (x - z) * q⁻¹ * (X0 / Z0) = q ^ (x - z) * (X0 / Z0) * q⁻¹ by grind, hut]
  have n3 : q ^ (x - 1 - (z - 1) + 1) * (X0 / Z0) = c * t * q := by
    rw [show x - 1 - (z - 1) + 1 = (x - z) + 1 by omega, zq q hq0]
    rw [show q ^ (x - z) * q * (X0 / Z0) = q ^ (x - z) * (X0 / Z0) * q by grind, hut]
  have n4 : q ^ (x - 1 - 1 - (z - 1) + 1) * (X0 / Z0) = c * t := by
    rw [show x - 1 - 1 - (z - 1) + 1 = x - z by omega, hut]
  have n5 : q ^ (y - 1 - z + 1) * (Y0 / Z0) = t := by rw [show y - 1 - z + 1 = y - z by omega, htd]
  have n6 : q ^ (y - 1 - 1 - z + 1) * (Y0 / Z0) = t * q⁻¹ := by
    rw [show y - 1 - 1 - z + 1 = (y - z) + -1 by omega, zpow_add₀ hq0, zpow_neg, zpow_one, ← htd]; grind
  have n7 : q ^ (y - 1 - (z - 1) + 1) * (Y0 / Z0) = t * q := by
    rw [show y - 1 - (z - 1) + 1 = (y - z) + 1 by omega, zq q hq0, ← htd]; grind
  have n8 : q ^ (y - 1 - 1 - (z - 1) + 1) * (Y0 / Z0) = t := by
    rw [show y - 1 - 1 - (z - 1) + 1 = y - z by omega, htd]
  rw [n1, n2, n3, n4, n5, n6, n7, n8]
  have sxx := ser2 q (c * t) hq0 hq (mul_ne_zero hc ht)
  have syy := ser2 q t hq0 hq ht
  have smx := mixed q c t hq0 hq hc ht
  generalize qBr q (c * t * q⁻¹) = Um at *
  generalize qBr q (c * t * q) = U1 at *
  generalize qBr q (c * t) = U0 at *
  generalize qBr q (t * q⁻¹) = Tm at *
  generalize qBr q (t * q) = T1 at *
  generalize qBr q t = T0 at *
  generalize qBr q (c * q⁻¹ * q⁻¹) = A0 at *
  generalize qBr q (c * q⁻¹) = A1 at *
  generalize qBr q (c * q * q) = A4 at *
  generalize qBr q (c * q) = A3 at *
  generalize qBr q c = A2 at *
  generalize qInt q 2 = two at *
  generalize v (x - 1 - 1, y, z - 1) = V1
  generalize v (x - 1, y - 1, z - 1) = V2
  generalize v (x, y - 1 - 1, z - 1) = V3
  generalize F1 (x - 1) = f1
  generalize F1 (x - 1 - 1) = f2
  generalize F2 (y - 1) = g1
  generalize F2 (y - 1 - 1) = g2
  simp only [div_eq_mul_inv]
  have i1 : A1 * A1⁻¹ = 1 := by grind
  have i3 : A3 * A3⁻¹ = 1 := by grind
  have i2 : A2 * A2⁻¹ = 1 := by grind
  have in2 : (-A2)⁻¹ = -A2⁻¹ := by grind
  have in3 : (-A3)⁻¹ = -A3⁻¹ := by grind
  have in4 : (-A4)⁻¹ = -A4⁻¹ := by grind
  rw [in2, in3, in4]
  generalize A1⁻¹ = B1 at *
  generalize A3⁻¹ = B3 at *
  generalize A2⁻¹ = B2 at *
  generalize A0⁻¹ = B0 at *
  generalize A4⁻¹ = B4 at *
  have hx : (U0 * T0 - two * U0 * T1 + U1 * T1) * B1 + (T0 * U0 - two * T0 * U1 + T1 * U1) * B3 = 0 := by
    have : ((U0 * T0 - two * U0 * T1 + U1 * T1) * A3 + (T0 * U0 - two * T0 * U1 + T1 * U1) * A1) * (B1 * B3) =
      (U0 * T0 - two * U0 * T1 + U1 * T1) * B1 * (A3 * B3) + (T0 * U0 - two * T0 * U1 + T1 * U1) * B3 * (A1 * B1) := by grind
    rw [smx, i1, i3] at this; grind
  have e : U0 * f1 * B1 * (Um * f2 * B0 * V1 + T0 * g1 * -B2 * V2) + T0 * g1 * -B3 * (U0 * f1 * B2 * V2 + Tm * g2 * -B4 * V3) -
      two * (U0 * f1 * B1 * (U0 * f2 * B0 * V1 + T1 * g1 * -B2 * V2) + T0 * g1 * -B3 * (U1 * f1 * B2 * V2 + T0 * g2 * -B4 * V3)) +
      (U1 * f1 * B1 * (U0 * f2 * B0 * V1 + T1 * g1 * -B2 * V2) + T1 * g1 * -B3 * (U1 * f1 * B2 * V2 + T0 * g2 * -B4 * V3))
      = U0 * f1 * f2 * B1 * B0 * V1 * (Um - two * U0 + U1) + T0 * g1 * g2 * B3 * B4 * V3 * (Tm - two * T0 + T1)
        - f1 * g1 * B2 * V2 * ((U0 * T0 - two * U0 * T1 + U1 * T1) * B1 + (T0 * U0 - two * T0 * U1 + T1 * U1) * B3) := by grind
  rw [e, hx, sxx, syy]; grind

theorem E2Op_lin (q X0 Y0 Z0 : K) (F1 F2 : Int → K) (s : K) (f g : GTVec K) (p : GTPat) :
    E2Op q X0 Y0 Z0 F1 F2 (fun p' => s * f p' - g p') p =
      s * E2Op q X0 Y0 Z0 F1 F2 f p - E2Op q X0 Y0 Z0 F1 F2 g p := by
  simp only [E2Op]; grind

theorem E2Op_smul (q X0 Y0 Z0 : K) (F1 F2 : Int → K) (s : K) (f : GTVec K) (p : GTPat) :
    E2Op q X0 Y0 Z0 F1 F2 (fun p' => s * f p') p = s * E2Op q X0 Y0 Z0 F1 F2 f p := by
  simp only [E2Op]; grind

theorem overlap (q X0 Y0 Z0 : K) (F1 F2 : Int → K) (hq0 : q ≠ 0) (hq : q - q⁻¹ ≠ 0)
    (hX : X0 ≠ 0) (hY : Y0 ≠ 0) (hZ : Z0 ≠ 0)
    (H7 : ∀ t : Int, qBr q (q ^ t * (X0 / Y0)) ≠ 0) (v : GTVec K) (p : GTPat) :
    lusztigB1 q X0 Y0 Z0 F1 F2 1 2 1 v p = lusztigB2 q X0 Y0 Z0 F1 F2 1 2 1 v p := by
  have S1 : ∀ w : GTVec K, (fun p' => E1Op (E1Op (E2Op q X0 Y0 Z0 F1 F2 w)) p') =
      (fun p' => qInt q 2 * E1Op (E2Op q X0 Y0 Z0 F1 F2 (E1Op w)) p' - E2Op q X0 Y0 Z0 F1 F2 (E1Op (E1Op w)) p') := by
    intro w; funext p'
    have := serreA q X0 Y0 Z0 F1 F2 hq0 hq hX hY hZ w p'
    grind
  have h2 := serreB q X0 Y0 Z0 F1 F2 hq0 hq hX hY hZ H7 (E1Op v) p
  have key : E1Op (E2Op q X0 Y0 Z0 F1 F2 (E2Op q X0 Y0 Z0 F1 F2 (E1Op v))) p =
      E2Op q X0 Y0 Z0 F1 F2 (E1Op (E1Op (E2Op q X0 Y0 Z0 F1 F2 v))) p := by
    have e : E2Op q X0 Y0 Z0 F1 F2 (E1Op (E1Op (E2Op q X0 Y0 Z0 F1 F2 v))) p =
        E2Op q X0 Y0 Z0 F1 F2 (fun p' => qInt q 2 * E1Op (E2Op q X0 Y0 Z0 F1 F2 (E1Op v)) p' -
          E2Op q X0 Y0 Z0 F1 F2 (E1Op (E1Op v)) p') p := by
      rw [← S1 v]
    rw [e, E2Op_lin]
    have r1 : E2Op q X0 Y0 Z0 F1 F2 (fun p' => E1Op (E2Op q X0 Y0 Z0 F1 F2 (E1Op v)) p') p =
      E2Op q X0 Y0 Z0 F1 F2 (E1Op (E2Op q X0 Y0 Z0 F1 F2 (E1Op v))) p := rfl
    have r2 : E2Op q X0 Y0 Z0 F1 F2 (fun p' => E2Op q X0 Y0 Z0 F1 F2 (E1Op (E1Op v)) p') p =
      E2Op q X0 Y0 Z0 F1 F2 (E2Op q X0 Y0 Z0 F1 F2 (E1Op (E1Op v))) p := rfl
    grind
  have L1 : ∀ (s : K) (f : GTVec K), E2Op q X0 Y0 Z0 F1 F2 (fun p' => s * f p') =
      fun p' => s * E2Op q X0 Y0 Z0 F1 F2 f p' := fun s f => funext (E2Op_smul q X0 Y0 Z0 F1 F2 s f)
  have L2 : ∀ (s : K) (f : GTVec K), E1Op (fun p' => s * f p') = fun p' => s * E1Op f p' :=
    fun _ _ => rfl
  unfold lusztigB1 lusztigB2 E1Div E2Div
  simp only [opPow, L1, L2]
  simp only [E1Op] at key ⊢
  rw [key]

theorem sumNat_shift (f : Nat → K) (n : Nat) : sumNat f (n + 1) = f 0 + sumNat (fun i => f (i + 1)) n := by
  induction n with
  | zero => simp only [sumNat]; grind
  | succ n ih => rw [sumNat, ih, sumNat]; grind

theorem sumNat_congr (f g : Nat → K) (n : Nat) (h : ∀ i, i < n → f i = g i) : sumNat f n = sumNat g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumNat, sumNat, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumNat_add (f g : Nat → K) (n : Nat) : sumNat (fun i => f i + g i) n = sumNat f n + sumNat g n := by
  induction n with
  | zero => simp only [sumNat]; grind
  | succ n ih => rw [sumNat, ih, sumNat, sumNat]; grind

theorem sumNat_mul (c : K) (f : Nat → K) (n : Nat) : sumNat (fun i => c * f i) n = c * sumNat f n := by
  induction n with
  | zero => simp only [sumNat]; grind
  | succ n ih => rw [sumNat, ih, sumNat]; grind

theorem sumNat_zero (n : Nat) : sumNat (fun _ => (0 : K)) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumNat, ih]; grind

theorem sumNat_ite (c : K) (j n : Nat) (hj : j < n) : sumNat (fun i => if i = j then c else 0) n = c := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sumNat]
    by_cases h : j = n
    · subst h
      have e := sumNat_congr (fun i => if i = j then c else 0) (fun _ => (0 : K)) j (fun i hi => by
          simp only [show i ≠ j by omega, if_false])
      rw [e, sumNat_zero]; simp only [if_true]; grind
    · rw [ih (by omega)]; simp only [show n ≠ j from fun h' => h h'.symm, if_false]; grind

theorem prodNat_shift (f : Nat → K) (n : Nat) : prodNat f (n + 1) = f 0 * prodNat (fun i => f (i + 1)) n := by
  induction n with
  | zero => simp only [prodNat]; grind
  | succ n ih => rw [prodNat, ih, prodNat]; grind

theorem opPow_E1 (a : Nat) (v : GTVec K) (p : GTPat) :
    opPow E1Op a v p = v (p.1, p.2.1, p.2.2 - a) := by
  induction a generalizing p with
  | zero => simp [opPow]
  | succ a ih =>
    show E1Op (opPow E1Op a v) p = _
    simp only [E1Op, ih]
    have : p.2.2 - 1 - (a : Int) = p.2.2 - ((a + 1 : Nat) : Int) := by omega
    rw [this]


theorem pas_alg (G In gj Ij gk Ik σ A aj B bk Dl Dr sA sB sC sP sM : K)
    (hgj : gj ≠ 0) (hgk : gk ≠ 0) (hIj : Ij ≠ 0) (hIk : Ik ≠ 0) (hDl : Dl ≠ 0)
    (hDr0 : Dr ≠ 0) (hsP : sP ≠ 0) (hsM : sM ≠ 0) (hsB : sB ≠ 0) (hsC : sC ≠ 0)
    (hD : Dl * sP = sM * Dr) (hq : Ij * sP + Ik * sM = In * sA) :
    (G * In) * ((σ * (-1)) / ((gj * Ij) * (gk * Ik))) * (sA / (Dl * sP)) * (A * aj) * (B * bk) =
    (aj / sB) * (G * ((σ * (-1)) / (gj * (gk * Ik))) * (sB / Dl) * A * (B * bk)) +
    (bk / (-sC)) * (G * (σ / ((gj * Ij) * gk)) * (sC / Dr) * (A * aj) * B) := by
  simp only [div_eq_mul_inv, mul_inv, inv_neg]
  have i1 : gj * gj⁻¹ = 1 := by grind
  have i2 : gk * gk⁻¹ = 1 := by grind
  have i3 : Ij * Ij⁻¹ = 1 := by grind
  have i4 : Ik * Ik⁻¹ = 1 := by grind
  have i5 : Dl * Dl⁻¹ = 1 := by grind
  have i6 : Dr * Dr⁻¹ = 1 := by grind
  have i7 : sP * sP⁻¹ = 1 := by grind
  have i8 : sM * sM⁻¹ = 1 := by grind
  have i9 : sB * sB⁻¹ = 1 := by grind
  have i10 : sC * sC⁻¹ = 1 := by grind
  generalize gj⁻¹ = a1 at *
  generalize gk⁻¹ = a2 at *
  generalize Ij⁻¹ = a3 at *
  generalize Ik⁻¹ = a4 at *
  generalize Dl⁻¹ = a5 at *
  generalize Dr⁻¹ = a6 at *
  generalize sP⁻¹ = a7 at *
  generalize sM⁻¹ = a8 at *
  generalize sB⁻¹ = a9 at *
  generalize sC⁻¹ = a10 at *
  have hDr' : a6 = sM * a5 * a7 := by
    have : a6 * (Dl * sP) * (a5 * a7) = a6 * (sM * Dr) * (a5 * a7) := by rw [hD]
    grind
  subst hDr'
  have hq' : In * sA * a3 * a4 * a5 * a7 = a4 * a5 + sM * a3 * a5 * a7 := by
    have : (Ij * sP + Ik * sM) * a3 * a4 * a5 * a7 = In * sA * a3 * a4 * a5 * a7 := by rw [hq]
    grind
  grind


theorem qFact_succ (q : K) (n : Nat) : qFact q (n + 1) = qFact q n * qInt q (Int.ofNat (n + 1)) := rfl
theorem prodNat_succ (f : Nat → K) (n : Nat) : prodNat f (n + 1) = prodNat f n * f n := rfl

theorem qFact_ne (q : K) (H6 : ∀ n : Nat, 1 ≤ n → qInt q (Int.ofNat n) ≠ 0) (n : Nat) : qFact q n ≠ 0 := by
  induction n with
  | zero => show (1 : K) ≠ 0; grind
  | succ n ih => rw [qFact_succ]; exact mul_ne_zero ih (H6 _ (by omega))

theorem prodS_ne (q X0 Y0 : K) (H7 : ∀ t : Int, qBr q (q ^ t * (X0 / Y0)) ≠ 0) (e : Nat → Int) (n : Nat) :
    prodNat (fun t => qBr q (q ^ (e t) * (X0 / Y0))) n ≠ 0 := by
  induction n with
  | zero => show (1 : K) ≠ 0; grind
  | succ n ih => rw [prodNat_succ]; exact mul_ne_zero ih (H7 _)

theorem Sc (q c : K) {a b : Int} (h : a = b) : qBr q (q ^ a * c) = qBr q (q ^ b * c) := by rw [h]

theorem Sinv (q X0 Y0 : K) (hq0 : q ≠ 0) (hX : X0 ≠ 0) (hY : Y0 ≠ 0) (a b : Int) (h : a = -b) :
    qBr q (q ^ a * (Y0 / X0)) = - qBr q (q ^ b * (X0 / Y0)) := by
  rw [← qBr_invw, h, zpow_neg, mul_inv]
  have : (X0 / Y0)⁻¹ = Y0 / X0 := by grind
  rw [this]

theorem pas (q X0 Y0 Z0 : K) (F1 F2 : Int → K) (hq0 : q ≠ 0) (hq : q - q⁻¹ ≠ 0)
    (hX : X0 ≠ 0) (hY : Y0 ≠ 0)
    (H6 : ∀ n : Nat, 1 ≤ n → qInt q (Int.ofNat n) ≠ 0)
    (H7 : ∀ t : Int, qBr q (q ^ t * (X0 / Y0)) ≠ 0) (j k : Nat) (x y z : Int) :
  qFact q ((j+1)+(k+1)) * gtE2DivCoeff q X0 Y0 Z0 F1 F2 x y z (j+1) (k+1) =
   gtA1 q X0 Y0 Z0 F1 (x + Int.ofNat j) (y + Int.ofNat (k+1)) z * (qFact q (j + (k+1)) * gtE2DivCoeff q X0 Y0 Z0 F1 F2 x y z j (k+1)) +
   gtA2 q X0 Y0 Z0 F2 (x + Int.ofNat (j+1)) (y + Int.ofNat k) z * (qFact q ((j+1) + k) * gtE2DivCoeff q X0 Y0 Z0 F1 F2 x y z (j+1) k) := by
  unfold gtE2DivCoeff gtA1 gtA2
  rw [show (j+1)+(k+1) = (j+k+1)+1 by omega, show j + (k+1) = j+k+1 by omega, show (j+1)+k = j+k+1 by omega]
  rw [qFact_succ q (j+k+1), qFact_succ q j, qFact_succ q k, pow_succ, prodNat_succ _ j, prodNat_succ _ k]
  -- D(j+1,k+1) = D(j,k+1) * last, and shift decomposition
  have hDsh : prodNat (fun t => qBr q (q ^ (x - y - Int.ofNat (k + 1) + Int.ofNat t) * (X0 / Y0))) (j + k + 1 + 1 + 1) =
      qBr q (q ^ (x - y - Int.ofNat (k + 1)) * (X0 / Y0)) *
      prodNat (fun t => qBr q (q ^ (x - y - Int.ofNat k + Int.ofNat t) * (X0 / Y0))) (j + k + 1 + 1) := by
    rw [prodNat_shift]
    have e0 : x - y - Int.ofNat (k + 1) + Int.ofNat 0 = x - y - Int.ofNat (k + 1) := by simp only [Int.ofNat_eq_natCast]; omega
    rw [e0]
    congr 2
    funext t
    exact Sc q _ (by simp only [Int.ofNat_eq_natCast]; omega)
  have hD := hDsh
  rw [prodNat_succ _ (j + k + 1 + 1)] at hD
  rw [prodNat_succ _ (j + k + 1 + 1)]
  -- normalize exponents
  rw [Sc q (X0 / Z0) (show x + Int.ofNat j - z + 1 = x - z + Int.ofNat j + 1 by simp only [Int.ofNat_eq_natCast]; omega),
      Sc q (Y0 / Z0) (show y + Int.ofNat k - z + 1 = y - z + Int.ofNat k + 1 by simp only [Int.ofNat_eq_natCast]; omega),
      Sc q (X0 / Y0) (show x + Int.ofNat j - (y + Int.ofNat (k + 1)) = x - y + Int.ofNat j - Int.ofNat (k + 1) by simp only [Int.ofNat_eq_natCast]; omega),
      Sinv q X0 Y0 hq0 hX hY (y + Int.ofNat k - (x + Int.ofNat (j + 1))) (x - y + Int.ofNat (j + 1) - Int.ofNat k) (by simp only [Int.ofNat_eq_natCast]; omega)]
  -- q-identity
  have hqi := qid q hq0 hq (q ^ (x - y) * (X0 / Y0)) (Int.ofNat (j + 1)) (Int.ofNat (k + 1))
    (mul_ne_zero (zpow_ne_zero _ hq0) (div_ne_zero hX hY))
  have r1 : ∀ m : Int, q ^ m * (q ^ (x - y) * (X0 / Y0)) = q ^ (x - y + m) * (X0 / Y0) := by
    intro m; rw [show x - y + m = m + (x - y) by omega, zpow_add₀ hq0]; grind
  rw [r1, r1, r1, show qInt q (Int.ofNat (j + 1)) = qInt q (Int.ofNat (j + 1)) from rfl] at hqi
  rw [Sc q (X0 / Y0) (show x - y + Int.ofNat (j + 1) = x - y - Int.ofNat (k + 1) + Int.ofNat (j + k + 1 + 1) by simp only [Int.ofNat_eq_natCast]; omega),
      Sc q (X0 / Y0) (show x - y + -Int.ofNat (k + 1) = x - y - Int.ofNat (k + 1) by simp only [Int.ofNat_eq_natCast]; omega),
      Sc q (X0 / Y0) (show x - y + (Int.ofNat (j + 1) - Int.ofNat (k + 1)) = x - y + Int.ofNat (j + 1) - Int.ofNat (k + 1) by simp only [Int.ofNat_eq_natCast]; omega),
      show Int.ofNat (j + 1) + Int.ofNat (k + 1) = Int.ofNat (j + k + 1 + 1) by simp only [Int.ofNat_eq_natCast]; omega] at hqi
  -- nonzeros
  have nI1 := H6 (j + 1) (by omega)
  have nI2 := H6 (k + 1) (by omega)
  have ng1 := qFact_ne q H6 j
  have ng2 := qFact_ne q H6 k
  have nDl := prodS_ne q X0 Y0 H7 (fun t => x - y - Int.ofNat (k + 1) + Int.ofNat t) (j + k + 1 + 1)
  have nDr := prodS_ne q X0 Y0 H7 (fun t => x - y - Int.ofNat k + Int.ofNat t) (j + k + 1 + 1)
  have nP := H7 (x - y - Int.ofNat (k + 1) + Int.ofNat (j + k + 1 + 1))
  have nM := H7 (x - y - Int.ofNat (k + 1))
  have nB := H7 (x - y + Int.ofNat j - Int.ofNat (k + 1))
  have nC := H7 (x - y + Int.ofNat (j + 1) - Int.ofNat k)
  generalize prodNat (fun t => qBr q (q ^ (x - y - Int.ofNat (k + 1) + Int.ofNat t) * (X0 / Y0))) (j + k + 1 + 1) = Dl at *
  generalize prodNat (fun t => qBr q (q ^ (x - y - Int.ofNat k + Int.ofNat t) * (X0 / Y0))) (j + k + 1 + 1) = Dr at *
  generalize qBr q (q ^ (x - y - Int.ofNat (k + 1) + Int.ofNat (j + k + 1 + 1)) * (X0 / Y0)) = sP at *
  generalize qBr q (q ^ (x - y - Int.ofNat (k + 1)) * (X0 / Y0)) = sM at *
  generalize qBr q (q ^ (x - y + Int.ofNat j - Int.ofNat (k + 1)) * (X0 / Y0)) = sB at *
  generalize qBr q (q ^ (x - y + Int.ofNat (j + 1) - Int.ofNat k) * (X0 / Y0)) = sC at *
  generalize qBr q (q ^ (x - y + Int.ofNat (j + 1) - Int.ofNat (k + 1)) * (X0 / Y0)) = sA at *
  generalize qInt q (Int.ofNat (j + 1)) = Ij at *
  generalize qInt q (Int.ofNat (k + 1)) = Ik at *
  generalize qInt q (Int.ofNat (j + k + 1 + 1)) = In at *
  generalize qFact q j = gj at *
  generalize qFact q k = gk at *
  generalize qFact q (j + k + 1) = G at *
  generalize (-1 : K) ^ k = σ at *
  generalize prodNat (fun r => qBr q (q ^ (x - z + Int.ofNat r + 1) * (X0 / Z0)) * F1 (x + Int.ofNat r)) j = A at *
  generalize qBr q (q ^ (x - z + Int.ofNat j + 1) * (X0 / Z0)) * F1 (x + Int.ofNat j) = aj at *
  generalize prodNat (fun s => qBr q (q ^ (y - z + Int.ofNat s + 1) * (Y0 / Z0)) * F2 (y + Int.ofNat s)) k = B at *
  generalize qBr q (q ^ (y - z + Int.ofNat k + 1) * (Y0 / Z0)) * F2 (y + Int.ofNat k) = bk at *
  have := pas_alg G In gj Ij gk Ik σ A aj B bk Dl Dr sA sB sC sP sM ng1 ng2 nI1 nI2 nDl nDr nP nM nB nC hD hqi
  grind


theorem pas0 (q X0 Y0 Z0 : K) (F1 F2 : Int → K) (hq0 : q ≠ 0)
    (hX : X0 ≠ 0) (hY : Y0 ≠ 0)
    (H6 : ∀ n : Nat, 1 ≤ n → qInt q (Int.ofNat n) ≠ 0)
    (H7 : ∀ t : Int, qBr q (q ^ t * (X0 / Y0)) ≠ 0) (k : Nat) (x y z : Int) :
  qFact q (0+(k+1)) * gtE2DivCoeff q X0 Y0 Z0 F1 F2 x y z 0 (k+1) =
   gtA2 q X0 Y0 Z0 F2 (x + Int.ofNat 0) (y + Int.ofNat k) z * (qFact q (0 + k) * gtE2DivCoeff q X0 Y0 Z0 F1 F2 x y z 0 k) := by
  unfold gtE2DivCoeff gtA2
  rw [show 0 + (k+1) = k + 1 by omega, show 0 + k = k by omega]
  rw [pow_succ, prodNat_succ _ k]
  rw [show k + 1 + 1 = (k + 1) + 1 from rfl, prodNat_shift]
  have e1 : (fun i => qBr q (q ^ (x - y - Int.ofNat (k + 1) + Int.ofNat (i + 1)) * (X0 / Y0))) =
      (fun t => qBr q (q ^ (x - y - Int.ofNat k + Int.ofNat t) * (X0 / Y0))) := by
    funext t; exact Sc q _ (by simp only [Int.ofNat_eq_natCast]; omega)
  rw [e1, Sc q (X0 / Y0) (show x - y - Int.ofNat (k + 1) + Int.ofNat 0 = x - y + Int.ofNat 0 - Int.ofNat (k + 1) by simp only [Int.ofNat_eq_natCast]; omega),
    Sc q (Y0 / Z0) (show y + Int.ofNat k - z + 1 = y - z + Int.ofNat k + 1 by simp only [Int.ofNat_eq_natCast]; omega),
    Sinv q X0 Y0 hq0 hX hY (y + Int.ofNat k - (x + Int.ofNat 0)) (x - y + Int.ofNat 0 - Int.ofNat k) (by simp only [Int.ofNat_eq_natCast]; omega)]
  have nD := prodS_ne q X0 Y0 H7 (fun t => x - y - Int.ofNat k + Int.ofNat t) (0 + k + 1)
  have nA := H7 (x - y + Int.ofNat 0 - Int.ofNat (k + 1))
  have nC := H7 (x - y + Int.ofNat 0 - Int.ofNat k)
  have ng := qFact_ne q H6 (k + 1)
  have ng' := qFact_ne q H6 k
  rw [show 0 + k + 1 = k + 1 by omega] at nD
  generalize prodNat (fun t => qBr q (q ^ (x - y - Int.ofNat k + Int.ofNat t) * (X0 / Y0))) (k + 1) = Dr at *
  generalize qBr q (q ^ (x - y + Int.ofNat 0 - Int.ofNat (k + 1)) * (X0 / Y0)) = sA at *
  generalize qBr q (q ^ (x - y + Int.ofNat 0 - Int.ofNat k) * (X0 / Y0)) = sC at *
  generalize qFact q (k + 1) = gk1 at *
  generalize qFact q k = gk at *
  simp only [qFact, prodNat, div_eq_mul_inv, mul_inv, inv_neg]
  have i1 : Dr * Dr⁻¹ = 1 := by grind
  have i2 : sA * sA⁻¹ = 1 := by grind
  have i3 : sC * sC⁻¹ = 1 := by grind
  have i4 : gk1 * gk1⁻¹ = 1 := by grind
  have i5 : gk * gk⁻¹ = 1 := by grind
  generalize Dr⁻¹ = b1 at *
  generalize sA⁻¹ = b2 at *
  generalize sC⁻¹ = b3 at *
  generalize gk1⁻¹ = b4 at *
  generalize gk⁻¹ = b5 at *
  grind

theorem pas1 (q X0 Y0 Z0 : K) (F1 F2 : Int → K)
    (H6 : ∀ n : Nat, 1 ≤ n → qInt q (Int.ofNat n) ≠ 0)
    (H7 : ∀ t : Int, qBr q (q ^ t * (X0 / Y0)) ≠ 0) (j : Nat) (x y z : Int) :
  qFact q ((j+1)+0) * gtE2DivCoeff q X0 Y0 Z0 F1 F2 x y z (j+1) 0 =
   gtA1 q X0 Y0 Z0 F1 (x + Int.ofNat j) (y + Int.ofNat 0) z * (qFact q (j + 0) * gtE2DivCoeff q X0 Y0 Z0 F1 F2 x y z j 0) := by
  unfold gtE2DivCoeff gtA1
  rw [show (j+1)+0 = j + 1 by omega, show j + 0 = j by omega, show j + 1 + 0 + 1 = (j + 0 + 1) + 1 by omega]
  rw [prodNat_succ _ j, prodNat_succ _ (j + 0 + 1)]
  rw [Sc q (X0 / Y0) (show x - y - Int.ofNat 0 + Int.ofNat (j + 0 + 1) = x - y + Int.ofNat (j + 1) - Int.ofNat 0 by simp only [Int.ofNat_eq_natCast]; omega),
    Sc q (X0 / Z0) (show x + Int.ofNat j - z + 1 = x - z + Int.ofNat j + 1 by simp only [Int.ofNat_eq_natCast]; omega),
    Sc q (X0 / Y0) (show x + Int.ofNat j - (y + Int.ofNat 0) = x - y + Int.ofNat j - Int.ofNat 0 by simp only [Int.ofNat_eq_natCast]; omega)]
  have nD := prodS_ne q X0 Y0 H7 (fun t => x - y - Int.ofNat 0 + Int.ofNat t) (j + 0 + 1)
  have nA := H7 (x - y + Int.ofNat (j + 1) - Int.ofNat 0)
  have nB := H7 (x - y + Int.ofNat j - Int.ofNat 0)
  have ng := qFact_ne q H6 (j + 1)
  have ng' := qFact_ne q H6 j
  generalize prodNat (fun t => qBr q (q ^ (x - y - Int.ofNat 0 + Int.ofNat t) * (X0 / Y0))) (j + 0 + 1) = Dl at *
  generalize qBr q (q ^ (x - y + Int.ofNat (j + 1) - Int.ofNat 0) * (X0 / Y0)) = sA at *
  generalize qBr q (q ^ (x - y + Int.ofNat j - Int.ofNat 0) * (X0 / Y0)) = sB at *
  generalize qFact q (j + 1) = g1 at *
  generalize qFact q j = g at *
  simp only [qFact, prodNat, div_eq_mul_inv, mul_inv, inv_neg]
  have i1 : Dl * Dl⁻¹ = 1 := by grind
  have i2 : sA * sA⁻¹ = 1 := by grind
  have i3 : sB * sB⁻¹ = 1 := by grind
  have i4 : g1 * g1⁻¹ = 1 := by grind
  have i5 : g * g⁻¹ = 1 := by grind
  generalize Dl⁻¹ = b1 at *
  generalize sA⁻¹ = b2 at *
  generalize sB⁻¹ = b3 at *
  generalize g1⁻¹ = b4 at *
  generalize g⁻¹ = b5 at *
  grind

theorem pasBase (q X0 Y0 Z0 : K) (F1 F2 : Int → K)
    (H7 : ∀ t : Int, qBr q (q ^ t * (X0 / Y0)) ≠ 0) (x y z : Int) :
    qFact q (0 + 0) * gtE2DivCoeff q X0 Y0 Z0 F1 F2 x y z 0 0 = 1 := by
  unfold gtE2DivCoeff
  rw [Sc q (X0 / Y0) (show x - y + Int.ofNat 0 - Int.ofNat 0 = x - y - Int.ofNat 0 + Int.ofNat 0 by simp only [Int.ofNat_eq_natCast]; omega)]
  have n := H7 (x - y - Int.ofNat 0 + Int.ofNat 0)
  simp only [qFact, prodNat]
  generalize qBr q (q ^ (x - y - Int.ofNat 0 + Int.ofNat 0) * (X0 / Y0)) = s at *
  grind


def CF (q X0 Y0 Z0 : K) (F1 F2 : Int → K) (x y z : Int) (j k : Nat) : K :=
  qFact q (j + k) * gtE2DivCoeff q X0 Y0 Z0 F1 F2 x y z j k

theorem iof (n : Nat) : Int.ofNat n = (n : Int) := Int.ofNat_eq_natCast n

theorem PasG (q X0 Y0 Z0 : K) (F1 F2 : Int → K) (hq0 : q ≠ 0) (hq : q - q⁻¹ ≠ 0)
    (hX : X0 ≠ 0) (hY : Y0 ≠ 0)
    (H6 : ∀ n : Nat, 1 ≤ n → qInt q (Int.ofNat n) ≠ 0)
    (H7 : ∀ t : Int, qBr q (q ^ t * (X0 / Y0)) ≠ 0) (j k : Nat) (x y z : Int) :
    CF q X0 Y0 Z0 F1 F2 x y z (j+1) (k+1) =
     gtA1 q X0 Y0 Z0 F1 (x + (j : Int)) (y + ((k + 1 : Nat) : Int)) z * CF q X0 Y0 Z0 F1 F2 x y z j (k+1) +
     gtA2 q X0 Y0 Z0 F2 (x + ((j + 1 : Nat) : Int)) (y + (k : Int)) z * CF q X0 Y0 Z0 F1 F2 x y z (j+1) k :=
  pas q X0 Y0 Z0 F1 F2 hq0 hq hX hY H6 H7 j k x y z

theorem PasL (q X0 Y0 Z0 : K) (F1 F2 : Int → K) (hq0 : q ≠ 0)
    (hX : X0 ≠ 0) (hY : Y0 ≠ 0)
    (H6 : ∀ n : Nat, 1 ≤ n → qInt q (Int.ofNat n) ≠ 0)
    (H7 : ∀ t : Int, qBr q (q ^ t * (X0 / Y0)) ≠ 0) (k : Nat) (x y z : Int) :
    CF q X0 Y0 Z0 F1 F2 x y z 0 (k+1) =
     gtA2 q X0 Y0 Z0 F2 (x + ((0 : Nat) : Int)) (y + (k : Int)) z * CF q X0 Y0 Z0 F1 F2 x y z 0 k :=
  pas0 q X0 Y0 Z0 F1 F2 hq0 hX hY H6 H7 k x y z

theorem PasR (q X0 Y0 Z0 : K) (F1 F2 : Int → K)
    (H6 : ∀ n : Nat, 1 ≤ n → qInt q (Int.ofNat n) ≠ 0)
    (H7 : ∀ t : Int, qBr q (q ^ t * (X0 / Y0)) ≠ 0) (j : Nat) (x y z : Int) :
    CF q X0 Y0 Z0 F1 F2 x y z (j+1) 0 =
     gtA1 q X0 Y0 Z0 F1 (x + (j : Int)) (y + ((0 : Nat) : Int)) z * CF q X0 Y0 Z0 F1 F2 x y z j 0 :=
  pas1 q X0 Y0 Z0 F1 F2 H6 H7 j x y z

theorem KTterm (q X0 Y0 Z0 : K) (F1 F2 : Int → K) (hq0 : q ≠ 0) (hq : q - q⁻¹ ≠ 0)
    (hX : X0 ≠ 0) (hY : Y0 ≠ 0)
    (H6 : ∀ n : Nat, 1 ≤ n → qInt q (Int.ofNat n) ≠ 0)
    (H7 : ∀ t : Int, qBr q (q ^ t * (X0 / Y0)) ≠ 0) (w : GTVec K) (Z : Int)
    (a J : Nat) (hJ : J < a + 2) (X Y : Int) :
    w (X - (J : Int), Y - ((a + 1 - J : Nat) : Int), Z) *
      CF q X0 Y0 Z0 F1 F2 (X - (J : Int)) (Y - ((a + 1 - J : Nat) : Int)) Z J (a + 1 - J) =
    (if J = 0 then 0 else gtA1 q X0 Y0 Z0 F1 (X - 1) Y Z *
      (w (X - 1 - ((J - 1 : Nat) : Int), Y - ((a - (J - 1) : Nat) : Int), Z) *
        CF q X0 Y0 Z0 F1 F2 (X - 1 - ((J - 1 : Nat) : Int)) (Y - ((a - (J - 1) : Nat) : Int)) Z (J - 1) (a - (J - 1)))) +
    (if J ≤ a then gtA2 q X0 Y0 Z0 F2 X (Y - 1) Z *
      (w (X - (J : Int), Y - 1 - ((a - J : Nat) : Int), Z) *
        CF q X0 Y0 Z0 F1 F2 (X - (J : Int)) (Y - 1 - ((a - J : Nat) : Int)) Z J (a - J)) else 0) := by
  rcases J with _ | j
  · simp only [if_true, Nat.zero_le, Nat.sub_zero]
    have h := PasL q X0 Y0 Z0 F1 F2 hq0 hX hY H6 H7 a (X - ((0 : Nat) : Int)) (Y - ((a + 1 : Nat) : Int)) Z
    rw [show X - ((0 : Nat) : Int) + ((0 : Nat) : Int) = X by omega,
      show Y - ((a + 1 : Nat) : Int) + (a : Int) = Y - 1 by omega] at h
    rw [show Y - 1 - (a : Int) = Y - ((a + 1 : Nat) : Int) by omega, h]; grind
  · by_cases hja : j + 1 ≤ a
    · obtain ⟨k, rfl⟩ : ∃ k, a = j + k + 1 := ⟨a - j - 1, by omega⟩
      simp only [show j + 1 ≠ 0 by omega, if_false, if_true, hja, Nat.add_sub_cancel]
      rw [show j + k + 1 + 1 - (j + 1) = k + 1 by omega, show j + k + 1 - j = k + 1 by omega,
        show j + k + 1 - (j + 1) = k by omega]
      have h := PasG q X0 Y0 Z0 F1 F2 hq0 hq hX hY H6 H7 j k (X - ((j + 1 : Nat) : Int)) (Y - ((k + 1 : Nat) : Int)) Z
      rw [show X - ((j + 1 : Nat) : Int) + (j : Int) = X - 1 by omega,
        show Y - ((k + 1 : Nat) : Int) + ((k + 1 : Nat) : Int) = Y by omega,
        show X - ((j + 1 : Nat) : Int) + ((j + 1 : Nat) : Int) = X by omega,
        show Y - ((k + 1 : Nat) : Int) + (k : Int) = Y - 1 by omega] at h
      rw [show X - 1 - (j : Int) = X - ((j + 1 : Nat) : Int) by omega,
        show Y - 1 - (k : Int) = Y - ((k + 1 : Nat) : Int) by omega, h]; grind
    · have hj : j = a := by omega
      subst hj
      simp only [show j + 1 ≠ 0 by omega, if_false, hja, Nat.add_sub_cancel, Nat.sub_self]
      have h := PasR q X0 Y0 Z0 F1 F2 H6 H7 j (X - ((j + 1 : Nat) : Int)) Y Z
      rw [show X - ((j + 1 : Nat) : Int) + (j : Int) = X - 1 by omega,
        show Y + ((0 : Nat) : Int) = Y by omega] at h
      rw [show Y - ((0 : Nat) : Int) = Y by omega, show X - 1 - (j : Int) = X - ((j + 1 : Nat) : Int) by omega, h]; grind

theorem sh1 (c : K) (f : Nat → K) (n : Nat) :
    sumNat (fun J => if J = 0 then 0 else c * f (J - 1)) (n + 1) = c * sumNat f n := by
  rw [sumNat_shift, ← sumNat_mul]
  simp only [if_true, show ∀ i : Nat, i + 1 ≠ 0 from fun i => by omega, if_false, Nat.add_sub_cancel]
  grind

theorem sh2 (c : K) (f : Nat → K) (a : Nat) :
    sumNat (fun J => if J ≤ a then c * f J else 0) (a + 1 + 1) = c * sumNat f (a + 1) := by
  rw [sumNat, ← sumNat_mul]
  rw [sumNat_congr (fun J => if J ≤ a then c * f J else 0) (fun J => c * f J) (a + 1) (fun i hi => if_pos (by omega))]
  simp only [show ¬ (a + 1 ≤ a) by omega, if_false]
  grind

theorem KT (q X0 Y0 Z0 : K) (F1 F2 : Int → K) (hq0 : q ≠ 0) (hq : q - q⁻¹ ≠ 0)
    (hX : X0 ≠ 0) (hY : Y0 ≠ 0)
    (H6 : ∀ n : Nat, 1 ≤ n → qInt q (Int.ofNat n) ≠ 0)
    (H7 : ∀ t : Int, qBr q (q ^ t * (X0 / Y0)) ≠ 0) (w : GTVec K) (Z : Int) (a : Nat) :
    ∀ X Y : Int, opPow (E2Op q X0 Y0 Z0 F1 F2) a w (X, Y, Z) =
      sumNat (fun j => w (X - (j : Int), Y - ((a - j : Nat) : Int), Z) *
        CF q X0 Y0 Z0 F1 F2 (X - (j : Int)) (Y - ((a - j : Nat) : Int)) Z j (a - j)) (a + 1) := by
  induction a with
  | zero =>
    intro X Y
    have hb := pasBase q X0 Y0 Z0 F1 F2 H7 X Y Z
    simp only [opPow, sumNat, Nat.sub_self, CF]
    simp only [Nat.zero_add] at hb ⊢
    rw [show X - ((0 : Nat) : Int) = X by omega, show Y - ((0 : Nat) : Int) = Y by omega, hb]; grind
  | succ a ih =>
    intro X Y
    show E2Op q X0 Y0 Z0 F1 F2 (opPow (E2Op q X0 Y0 Z0 F1 F2) a w) (X, Y, Z) = _
    simp only [E2Op]
    rw [ih (X - 1) Y, ih X (Y - 1)]
    rw [sumNat_congr _ _ (a + 1 + 1) (fun J hJ => KTterm q X0 Y0 Z0 F1 F2 hq0 hq hX hY H6 H7 w Z a J hJ X Y)]
    rw [sumNat_add]
    have e1 := sh1 (gtA1 q X0 Y0 Z0 F1 (X - 1) Y Z) (fun i => w (X - 1 - (i : Int), Y - ((a - i : Nat) : Int), Z) *
      CF q X0 Y0 Z0 F1 F2 (X - 1 - (i : Int)) (Y - ((a - i : Nat) : Int)) Z i (a - i)) (a + 1)
    have e2 := sh2 (gtA2 q X0 Y0 Z0 F2 X (Y - 1) Z) (fun j => w (X - (j : Int), Y - 1 - ((a - j : Nat) : Int), Z) *
      CF q X0 Y0 Z0 F1 F2 (X - (j : Int)) (Y - 1 - ((a - j : Nat) : Int)) Z j (a - j)) a
    try simp only at e1 e2
    rw [e1, e2]


theorem P3val (q X0 Y0 Z0 : K) (F1 F2 : Int → K) (hq0 : q ≠ 0) (hq : q - q⁻¹ ≠ 0)
    (hX : X0 ≠ 0) (hY : Y0 ≠ 0)
    (H6 : ∀ n : Nat, 1 ≤ n → qInt q (Int.ofNat n) ≠ 0)
    (H7 : ∀ t : Int, qBr q (q ^ t * (X0 / Y0)) ≠ 0) (x y z : Int) (c : Nat) (X' Y' : Int) :
    opPow (E2Op q X0 Y0 Z0 F1 F2) c (gtBasis (x, y, z)) (X', Y', z) =
      sumNat (fun i => if X' - (i : Int) = x ∧ Y' - ((c - i : Nat) : Int) = y then
        CF q X0 Y0 Z0 F1 F2 x y z i (c - i) else 0) (c + 1) := by
  rw [KT q X0 Y0 Z0 F1 F2 hq0 hq hX hY H6 H7 (gtBasis (x, y, z)) z c X' Y']
  apply sumNat_congr
  intro i _
  unfold gtBasis
  by_cases h : X' - (i : Int) = x ∧ Y' - ((c - i : Nat) : Int) = y
  · rw [if_pos h, if_pos (by rw [h.1, h.2]), h.1, h.2]; grind
  · rw [if_neg h, if_neg (fun h' => h (by simp only [Prod.mk.injEq] at h'; exact ⟨h'.1, h'.2.1⟩))]; grind

theorem P3 (q X0 Y0 Z0 : K) (F1 F2 : Int → K) (hq0 : q ≠ 0) (hq : q - q⁻¹ ≠ 0)
    (hX : X0 ≠ 0) (hY : Y0 ≠ 0)
    (H6 : ∀ n : Nat, 1 ≤ n → qInt q (Int.ofNat n) ≠ 0)
    (H7 : ∀ t : Int, qBr q (q ^ t * (X0 / Y0)) ≠ 0) (x y z : Int) (b j k : Nat) (hb : j + k = b) :
    E2Div q X0 Y0 Z0 F1 F2 b (gtBasis (x, y, z)) (x + Int.ofNat j, y + Int.ofNat k, z) =
      gtE2DivCoeff q X0 Y0 Z0 F1 F2 x y z j k := by
  unfold E2Div
  rw [P3val q X0 Y0 Z0 F1 F2 hq0 hq hX hY H6 H7 x y z b]
  rw [sumNat_congr _ (fun i => if i = j then CF q X0 Y0 Z0 F1 F2 x y z j k else 0) (b + 1) (fun i hi => by
    by_cases hij : i = j
    · subst hij
      rw [if_pos (by constructor <;> simp only [Int.ofNat_eq_natCast] <;> omega), if_pos rfl,
        show b - i = k by omega]
    · rw [if_neg (by simp only [Int.ofNat_eq_natCast]; omega), if_neg hij])]
  rw [sumNat_ite _ j (b + 1) (by omega)]
  unfold CF
  have := qFact_ne q H6 b
  subst hb
  generalize qFact q (j + k) = g at *
  grind


theorem opPow_E2_smul (q X0 Y0 Z0 : K) (F1 F2 : Int → K) (s : K) (f : GTVec K) (n : Nat) :
    opPow (E2Op q X0 Y0 Z0 F1 F2) n (fun p => s * f p) = fun p => s * opPow (E2Op q X0 Y0 Z0 F1 F2) n f p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show E2Op q X0 Y0 Z0 F1 F2 (opPow (E2Op q X0 Y0 Z0 F1 F2) n (fun p => s * f p)) =
      fun p => s * E2Op q X0 Y0 Z0 F1 F2 (opPow (E2Op q X0 Y0 Z0 F1 F2) n f) p
    rw [ih]; funext p; exact E2Op_smul q X0 Y0 Z0 F1 F2 s _ p

theorem E1Div_basis (q : K) (c : Nat) (x y z : Int) :
    E1Div q c (gtBasis (x, y, z)) = fun p => (qFact q c)⁻¹ * gtBasis (x, y, z + Int.ofNat c) p := by
  funext p
  unfold E1Div
  rw [opPow_E1]
  unfold gtBasis
  obtain ⟨X, Y, W⟩ := p
  by_cases h : (X, Y, W) = (x, y, z + Int.ofNat c)
  · simp only [Prod.mk.injEq] at h
    rw [if_pos (by rw [h.1, h.2.1, h.2.2]; simp only [Prod.mk.injEq, true_and]; simp only [Int.ofNat_eq_natCast]; omega),
      if_pos (by rw [h.1, h.2.1, h.2.2])]
  · rw [if_neg h, if_neg (fun h' => h (by simp only [Prod.mk.injEq] at h' ⊢; refine ⟨h'.1, h'.2.1, ?_⟩; simp only [Int.ofNat_eq_natCast]; omega))]

theorem B1 (q X0 Y0 Z0 : K) (F1 F2 : Int → K) (hq0 : q ≠ 0) (hq : q - q⁻¹ ≠ 0)
    (hX : X0 ≠ 0) (hY : Y0 ≠ 0)
    (H6 : ∀ n : Nat, 1 ≤ n → qInt q (Int.ofNat n) ≠ 0)
    (H7 : ∀ t : Int, qBr q (q ^ t * (X0 / Y0)) ≠ 0) (x y z : Int) (a b c j k : Nat) (hjk : j + k = b) :
    lusztigB1 q X0 Y0 Z0 F1 F2 a b c (gtBasis (x, y, z))
      (x + Int.ofNat j, y + Int.ofNat k, z + Int.ofNat (a + c)) =
    (qFact q a * qFact q c)⁻¹ * gtE2DivCoeff q X0 Y0 Z0 F1 F2 x y (z + Int.ofNat c) j k := by
  have h3 := P3 q X0 Y0 Z0 F1 F2 hq0 hq hX hY H6 H7 x y (z + Int.ofNat c) b j k hjk
  unfold E2Div at h3
  unfold lusztigB1
  rw [E1Div_basis]
  show (qFact q a)⁻¹ * opPow E1Op a _ _ = _
  rw [opPow_E1]
  unfold E2Div
  rw [opPow_E2_smul]
  simp only
  rw [show z + Int.ofNat (a + c) - (a : Int) = z + Int.ofNat c by simp only [Int.ofNat_eq_natCast]; omega]
  generalize opPow (E2Op q X0 Y0 Z0 F1 F2) b (gtBasis (x, y, z + Int.ofNat c)) (x + Int.ofNat j, y + Int.ofNat k, z + Int.ofNat c) = T at *
  rw [← h3, mul_inv]; grind


theorem sumNat_comm (f : Nat → Nat → K) (n m : Nat) :
    sumNat (fun i => sumNat (fun j => f i j) m) n = sumNat (fun j => sumNat (fun i => f i j) n) m := by
  induction n with
  | zero => simp only [sumNat]; exact (sumNat_zero m).symm
  | succ n ih =>
    rw [sumNat, ih]
    show _ = sumNat (fun j => sumNat (fun i => f i j) n + f n j) m
    rw [sumNat_add]

theorem sumNat_mul_right (c : K) (f : Nat → K) (n : Nat) : sumNat f n * c = sumNat (fun i => f i * c) n := by
  induction n with
  | zero => simp only [sumNat]; grind
  | succ n ih => rw [sumNat, sumNat, ← ih]; grind

theorem B2 (q X0 Y0 Z0 : K) (F1 F2 : Int → K) (hq0 : q ≠ 0) (hq : q - q⁻¹ ≠ 0)
    (hX : X0 ≠ 0) (hY : Y0 ≠ 0)
    (H6 : ∀ n : Nat, 1 ≤ n → qInt q (Int.ofNat n) ≠ 0)
    (H7 : ∀ t : Int, qBr q (q ^ t * (X0 / Y0)) ≠ 0) (x y z : Int) (a b c J K' : Nat) (hJK : J + K' = a + c) :
    lusztigB2 q X0 Y0 Z0 F1 F2 a b c (gtBasis (x, y, z))
      (x + Int.ofNat J, y + Int.ofNat K', z + Int.ofNat b) =
    (qFact q b)⁻¹ *
      sumNat (fun j1 =>
        if j1 ≤ J ∧ c - j1 ≤ K' then
          gtE2DivCoeff q X0 Y0 Z0 F1 F2 x y z j1 (c - j1) *
          gtE2DivCoeff q X0 Y0 Z0 F1 F2
            (x + Int.ofNat j1) (y + Int.ofNat (c - j1)) (z + Int.ofNat b)
            (J - j1) (K' - (c - j1))
        else 0) (c + 1) := by
  have hw : E1Div q b (E2Div q X0 Y0 Z0 F1 F2 c (gtBasis (x, y, z))) = fun p =>
      (qFact q b)⁻¹ * ((qFact q c)⁻¹ * opPow (E2Op q X0 Y0 Z0 F1 F2) c (gtBasis (x, y, z)) (p.1, p.2.1, p.2.2 - b)) := by
    funext p; unfold E1Div; rw [opPow_E1]; rfl
  unfold lusztigB2
  rw [hw]
  show (qFact q a)⁻¹ * opPow (E2Op q X0 Y0 Z0 F1 F2) a _ _ = _
  rw [KT q X0 Y0 Z0 F1 F2 hq0 hq hX hY H6 H7 _ (z + Int.ofNat b) a]
  have hz : z + Int.ofNat b - (b : Int) = z := by simp only [Int.ofNat_eq_natCast]; omega
  simp only [hz]
  -- expand inner sums
  rw [sumNat_congr _ (fun i => sumNat (fun i' => (qFact q b)⁻¹ * (qFact q c)⁻¹ *
      (if x + Int.ofNat J - (i : Int) - (i' : Int) = x ∧ y + Int.ofNat K' - ((a - i : Nat) : Int) - ((c - i' : Nat) : Int) = y then
        CF q X0 Y0 Z0 F1 F2 x y z i' (c - i') * CF q X0 Y0 Z0 F1 F2 (x + Int.ofNat J - (i : Int))
          (y + Int.ofNat K' - ((a - i : Nat) : Int)) (z + Int.ofNat b) i (a - i) else 0)) (c + 1)) (a + 1) (fun i _ => by
    rw [P3val q X0 Y0 Z0 F1 F2 hq0 hq hX hY H6 H7 x y z c, ← sumNat_mul, ← sumNat_mul]
    rw [sumNat_mul_right]
    apply sumNat_congr; intro i' _
    split <;> grind)]
  rw [sumNat_comm, ← sumNat_mul, ← sumNat_mul]
  apply sumNat_congr
  intro j hj
  by_cases hc : j ≤ J ∧ c - j ≤ K'
  · rw [if_pos hc]
    have hi0 : J - j < a + 1 := by omega
    rw [sumNat_congr _ (fun i => if i = J - j then (qFact q b)⁻¹ * (qFact q c)⁻¹ *
        (CF q X0 Y0 Z0 F1 F2 x y z j (c - j) *
          CF q X0 Y0 Z0 F1 F2 (x + Int.ofNat j) (y + Int.ofNat (c - j)) (z + Int.ofNat b) (J - j) (K' - (c - j))) else 0)
        (a + 1) (fun i hi => by
          by_cases hij : i = J - j
          · subst hij
            rw [if_pos (by constructor <;> simp only [Int.ofNat_eq_natCast] <;> omega), if_pos rfl]
            rw [show x + Int.ofNat J - ((J - j : Nat) : Int) = x + Int.ofNat j by simp only [Int.ofNat_eq_natCast]; omega,
              show y + Int.ofNat K' - ((a - (J - j) : Nat) : Int) = y + Int.ofNat (c - j) by simp only [Int.ofNat_eq_natCast]; omega,
              show a - (J - j) = K' - (c - j) by omega]
          · rw [if_neg (by simp only [Int.ofNat_eq_natCast]; omega), if_neg hij]; grind)]
    rw [sumNat_ite _ _ _ hi0]
    unfold CF
    rw [show j + (c - j) = c by omega, show J - j + (K' - (c - j)) = a by omega]
    have na := qFact_ne q H6 a
    have nb := qFact_ne q H6 b
    have nc := qFact_ne q H6 c
    generalize qFact q a = ga at *
    generalize qFact q b = gb at *
    generalize qFact q c = gc at *
    have i1 : ga * ga⁻¹ = 1 := by grind
    have i2 : gc * gc⁻¹ = 1 := by grind
    generalize ga⁻¹ = ia at *
    generalize gc⁻¹ = ic at *
    grind
  · rw [if_neg hc]
    rw [sumNat_congr _ (fun _ => (0 : K)) (a + 1) (fun i hi => by
      rw [if_neg (by simp only [Int.ofNat_eq_natCast]; omega)]; grind), sumNat_zero]
    grind

end D62K

open D62K in
theorem OMA.solution : type_of% @OMA.S_mo_86545.main := by
  intro K _ q X0 Y0 Z0 F1 F2 hq0 hq hX hY hZ H6 H7
  refine ⟨⟨qBr_inv q, fun n => qInt_inv q n, fun n => qFact_inv q n, fun n k => qBinom_inv q n k,
    fun w j k hw => qid q hq0 hq w j k hw⟩,
    fun v p => ⟨serreA q X0 Y0 Z0 F1 F2 hq0 hq hX hY hZ v p, serreB q X0 Y0 Z0 F1 F2 hq0 hq hX hY hZ H7 v p⟩,
    fun x y z b j k hb => P3 q X0 Y0 Z0 F1 F2 hq0 hq hX hY H6 H7 x y z b j k hb,
    ⟨fun x y z a b c j k hb => B1 q X0 Y0 Z0 F1 F2 hq0 hq hX hY H6 H7 x y z a b c j k hb,
     fun x y z a b c J K' h => B2 q X0 Y0 Z0 F1 F2 hq0 hq hX hY H6 H7 x y z a b c J K' h⟩,
    fun v p => overlap q X0 Y0 Z0 F1 F2 hq0 hq hX hY hZ H7 v p⟩
