import OMAStatements.S_mo_182581
import Mathlib

-- Credit: @pankajarm

namespace OMA.X182581
open OMA.S_mo_182581

abbrev PS := MvPowerSeries (Fin 3) ℤ

instance psIsDomain : IsDomain PS := NoZeroDivisors.to_isDomain _

def phi (p : Series3) : PS := fun m => p (m 0) (m 1) (m 2)

lemma coeff_phi (p : Series3) (m : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff m (phi p) = p (m 0) (m 1) (m 2) := rfl

lemma phi_injective {p q : Series3} (h : phi p = phi q) : p = q := by
  funext a b c
  have := congrArg (fun f => MvPowerSeries.coeff
    (Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c) f) h
  simpa [coeff_phi, Finsupp.single_apply] using this

lemma phi_sub (p q : Series3) : phi (subSeries p q) = phi p - phi q := by
  ext m; rfl

lemma phi_mulT_aux (i : Fin 3) (p : Series3) (f : Series3)
    (hf : ∀ m : Fin 3 →₀ ℕ, f (m 0) (m 1) (m 2) =
      if m i = 0 then 0 else p ((m - Finsupp.single i 1 : Fin 3 →₀ ℕ) 0)
        ((m - Finsupp.single i 1 : Fin 3 →₀ ℕ) 1) ((m - Finsupp.single i 1 : Fin 3 →₀ ℕ) 2)) :
    phi f = MvPowerSeries.X i * phi p := by
  ext m
  rw [MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul, coeff_phi, hf m]
  by_cases h : m i = 0
  · have : ¬ (Finsupp.single i 1 ≤ m) := by
      intro hle; have := hle i; simp at this; omega
    rw [if_neg this, if_pos h]
  · have hle : Finsupp.single i 1 ≤ m := by
      intro j
      by_cases hj : j = i
      · subst hj; simp; omega
      · simp [Finsupp.single_apply, Ne.symm hj]
    rw [if_pos hle, if_neg h, one_mul, coeff_phi]

lemma phi_mulT1 (p : Series3) : phi (mulT1 p) = MvPowerSeries.X 0 * phi p := by
  apply phi_mulT_aux
  intro m
  rcases h : m 0 with _ | k
  · simp [mulT1, h]
  · simp [mulT1, h, Finsupp.single_apply]

lemma phi_mulT2 (p : Series3) : phi (mulT2 p) = MvPowerSeries.X 1 * phi p := by
  apply phi_mulT_aux
  intro m
  rcases h : m 1 with _ | k
  · simp [mulT2, h]
  · simp [mulT2, h, Finsupp.single_apply]

lemma phi_mulT3 (p : Series3) : phi (mulT3 p) = MvPowerSeries.X 2 * phi p := by
  apply phi_mulT_aux
  intro m
  rcases h : m 2 with _ | k
  · simp [mulT3, h]
  · simp [mulT3, h, Finsupp.single_apply]

lemma X_sub_ne {i j : Fin 3} (h : i ≠ j) : (MvPowerSeries.X i - MvPowerSeries.X j : PS) ≠ 0 := by
  rw [sub_ne_zero]; intro e; exact h (MvPowerSeries.X_inj.1 e)

lemma cancel_lin {i j : Fin 3} (h : i ≠ j) {u v : PS}
    (e : (MvPowerSeries.X i - MvPowerSeries.X j) * u = (MvPowerSeries.X i - MvPowerSeries.X j) * v) :
    u = v := mul_left_cancel₀ (X_sub_ne h) e


lemma sumRange_succ' (n : ℕ) (f : ℕ → ℤ) : sumRange (n + 1) f = sumRange n f + f n := rfl

lemma sumRange_shift (lo m : ℕ) (f : ℕ → ℤ) :
    sumRange m (fun k => f (lo + k)) = sumRange (lo + m) f - sumRange lo f := by
  induction m with
  | zero => simp [sumRange]
  | succ m ih =>
    rw [sumRange_succ', ih, show lo + (m + 1) = (lo + m) + 1 by omega, sumRange_succ']
    ring

lemma sumRange_max_min (f : ℕ → ℤ) (x y : ℕ) :
    sumRange (max x y) f + sumRange (min x y) f = sumRange x f + sumRange y f := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, min_eq_left h, add_comm]
  · rw [max_eq_left h, min_eq_right h]

lemma sumInterval_eq (lo hi : ℕ) (f : ℕ → ℤ) (h : lo ≤ hi + 1) :
    sumInterval lo hi f = sumRange (hi + 1) f - sumRange lo f := by
  unfold sumInterval
  obtain ⟨m, hm⟩ : ∃ m, hi + 1 = lo + m := ⟨hi + 1 - lo, by omega⟩
  rw [hm, Nat.add_sub_cancel_left, sumRange_shift]

lemma D1_formula (p : Series3) (a b c : ℕ) :
    demazureOp .s1 p a b c =
      sumRange (a + b + 1) (fun r => p r (a + b - r) c) - sumRange a (fun r => p r (a + b - r) c)
        - sumRange b (fun r => p r (a + b - r) c) := by
  change sumInterval (max a b) (a + b) _ - sumRange (min a b) _ = _
  rw [sumInterval_eq _ _ _ (by omega)]
  have := sumRange_max_min (fun r => p r (a + b - r) c) a b
  linarith

lemma D2_formula (p : Series3) (a b c : ℕ) :
    demazureOp .s2 p a b c =
      sumRange (b + c + 1) (fun r => p a r (b + c - r)) - sumRange b (fun r => p a r (b + c - r))
        - sumRange c (fun r => p a r (b + c - r)) := by
  change sumInterval (max b c) (b + c) _ - sumRange (min b c) _ = _
  rw [sumInterval_eq _ _ _ (by omega)]
  have := sumRange_max_min (fun r => p a r (b + c - r)) b c
  linarith

lemma rel1 (p : Series3) :
    mulSub12 (demazureOp .s1 p) = subSeries (mulT1 p) (mulT2 (reflAct .s1 p)) := by
  funext a b c
  rcases a with _ | a <;> rcases b with _ | b
  · rfl
  · change 0 - demazureOp .s1 p 0 b c = 0 - p b 0 c
    rw [D1_formula, sumRange_succ']
    simp [sumRange]
  · change demazureOp .s1 p a 0 c - 0 = p a 0 c - 0
    rw [D1_formula, sumRange_succ']
    simp [sumRange]
  · change demazureOp .s1 p a (b + 1) c - demazureOp .s1 p (a + 1) b c = p a (b + 1) c - p b (a + 1) c
    rw [D1_formula, D1_formula, show a + 1 + b = a + (b + 1) by omega, sumRange_succ' a,
      sumRange_succ' b]
    have h1 : a + (b + 1) - a = b + 1 := by omega
    have h2 : a + (b + 1) - b = a + 1 := by omega
    simp only [h1, h2]
    ring

lemma rel2 (p : Series3) :
    mulSub23 (demazureOp .s2 p) = subSeries (mulT2 p) (mulT3 (reflAct .s2 p)) := by
  funext a b c
  rcases b with _ | b <;> rcases c with _ | c
  · rfl
  · change 0 - demazureOp .s2 p a 0 c = 0 - p a c 0
    rw [D2_formula, sumRange_succ']
    simp [sumRange]
  · change demazureOp .s2 p a b 0 - 0 = p a b 0 - 0
    rw [D2_formula, sumRange_succ']
    simp [sumRange]
  · change demazureOp .s2 p a b (c + 1) - demazureOp .s2 p a (b + 1) c = p a b (c + 1) - p a c (b + 1)
    rw [D2_formula, D2_formula, show b + 1 + c = b + (c + 1) by omega, sumRange_succ' b,
      sumRange_succ' c]
    have h1 : b + (c + 1) - b = c + 1 := by omega
    have h2 : b + (c + 1) - c = b + 1 := by omega
    simp only [h1, h2]
    ring

@[simp] lemma s1_mulT1 (X : Series3) : reflAct .s1 (mulT1 X) = mulT2 (reflAct .s1 X) := by
  funext a b c; rcases b with _ | b <;> rfl
@[simp] lemma s1_mulT2 (X : Series3) : reflAct .s1 (mulT2 X) = mulT1 (reflAct .s1 X) := by
  funext a b c; rcases a with _ | a <;> rfl
@[simp] lemma s1_mulT3 (X : Series3) : reflAct .s1 (mulT3 X) = mulT3 (reflAct .s1 X) := by
  funext a b c; rcases c with _ | c <;> rfl
@[simp] lemma s2_mulT1 (X : Series3) : reflAct .s2 (mulT1 X) = mulT1 (reflAct .s2 X) := by
  funext a b c; rcases a with _ | a <;> rfl
@[simp] lemma s2_mulT2 (X : Series3) : reflAct .s2 (mulT2 X) = mulT3 (reflAct .s2 X) := by
  funext a b c; rcases c with _ | c <;> rfl
@[simp] lemma s2_mulT3 (X : Series3) : reflAct .s2 (mulT3 X) = mulT2 (reflAct .s2 X) := by
  funext a b c; rcases b with _ | b <;> rfl
@[simp] lemma refl_sub (s : SimpleRefl) (X Y : Series3) :
    reflAct s (subSeries X Y) = subSeries (reflAct s X) (reflAct s Y) := by
  cases s <;> rfl
@[simp] lemma refl_invol (s : SimpleRefl) (X : Series3) : reflAct s (reflAct s X) = X := by
  cases s <;> rfl
lemma refl_braid (X : Series3) :
    reflAct .s1 (reflAct .s2 (reflAct .s1 X)) = reflAct .s2 (reflAct .s1 (reflAct .s2 X)) := rfl


lemma braid_field {K : Type*} [Field K] (a b c P P1 P2 P12 P21 P121 R R1 R2 R12 Q Q1 T
    R' R'1 R'2 R'21 Q' Q'2 T' : K) (hab : a - b ≠ 0) (hbc : b - c ≠ 0) (hac : a - c ≠ 0)
    (h4 : (a - b) * R = a * P - b * P1)
    (h5 : (b - a) * R1 = b * P1 - a * P)
    (h6 : (a - c) * R2 = a * P2 - c * P21)
    (h7 : (b - c) * R12 = b * P12 - c * P121)
    (h2 : (b - c) * Q = b * R - c * R2)
    (h3 : (a - c) * Q1 = a * R1 - c * R12)
    (h1 : (a - b) * T = a * Q - b * Q1)
    (g4 : (b - c) * R' = b * P - c * P2)
    (g7 : (c - b) * R'2 = c * P2 - b * P)
    (g5 : (a - c) * R'1 = a * P1 - c * P12)
    (g6 : (a - b) * R'21 = a * P21 - b * P121)
    (g2 : (a - b) * Q' = a * R' - b * R'1)
    (g3 : (a - c) * Q'2 = a * R'2 - c * R'21)
    (g1 : (b - c) * T' = b * Q' - c * Q'2) : T = T' := by
  have hba : b - a ≠ 0 := by intro h; apply hab; linear_combination -h
  have hcb : c - b ≠ 0 := by intro h; apply hbc; linear_combination -h
  have eT : T = (a * Q - b * Q1) / (a - b) := by rw [eq_div_iff hab]; linear_combination h1
  have eQ : Q = (b * R - c * R2) / (b - c) := by rw [eq_div_iff hbc]; linear_combination h2
  have eQ1 : Q1 = (a * R1 - c * R12) / (a - c) := by rw [eq_div_iff hac]; linear_combination h3
  have eR : R = (a * P - b * P1) / (a - b) := by rw [eq_div_iff hab]; linear_combination h4
  have eR1 : R1 = (b * P1 - a * P) / (b - a) := by rw [eq_div_iff hba]; linear_combination h5
  have eR2 : R2 = (a * P2 - c * P21) / (a - c) := by rw [eq_div_iff hac]; linear_combination h6
  have eR12 : R12 = (b * P12 - c * P121) / (b - c) := by rw [eq_div_iff hbc]; linear_combination h7
  have fT : T' = (b * Q' - c * Q'2) / (b - c) := by rw [eq_div_iff hbc]; linear_combination g1
  have fQ : Q' = (a * R' - b * R'1) / (a - b) := by rw [eq_div_iff hab]; linear_combination g2
  have fQ2 : Q'2 = (a * R'2 - c * R'21) / (a - c) := by rw [eq_div_iff hac]; linear_combination g3
  have fR : R' = (b * P - c * P2) / (b - c) := by rw [eq_div_iff hbc]; linear_combination g4
  have fR1 : R'1 = (a * P1 - c * P12) / (a - c) := by rw [eq_div_iff hac]; linear_combination g5
  have fR2 : R'2 = (c * P2 - b * P) / (c - b) := by rw [eq_div_iff hcb]; linear_combination g7
  have fR21 : R'21 = (a * P21 - b * P121) / (a - b) := by rw [eq_div_iff hab]; linear_combination g6
  rw [eT, fT, eQ, eQ1, fQ, fQ2, eR, eR1, eR2, eR12, fR, fR1, fR2, fR21]
  field_simp
  ring

lemma braid_dom {A : Type*} [CommRing A] [IsDomain A] (a b c P P1 P2 P12 P21 P121 R R1 R2 R12 Q Q1 T
    R' R'1 R'2 R'21 Q' Q'2 T' : A) (hab : a - b ≠ 0) (hbc : b - c ≠ 0) (hac : a - c ≠ 0)
    (h4 : (a - b) * R = a * P - b * P1)
    (h5 : (b - a) * R1 = b * P1 - a * P)
    (h6 : (a - c) * R2 = a * P2 - c * P21)
    (h7 : (b - c) * R12 = b * P12 - c * P121)
    (h2 : (b - c) * Q = b * R - c * R2)
    (h3 : (a - c) * Q1 = a * R1 - c * R12)
    (h1 : (a - b) * T = a * Q - b * Q1)
    (g4 : (b - c) * R' = b * P - c * P2)
    (g7 : (c - b) * R'2 = c * P2 - b * P)
    (g5 : (a - c) * R'1 = a * P1 - c * P12)
    (g6 : (a - b) * R'21 = a * P21 - b * P121)
    (g2 : (a - b) * Q' = a * R' - b * R'1)
    (g3 : (a - c) * Q'2 = a * R'2 - c * R'21)
    (g1 : (b - c) * T' = b * Q' - c * Q'2) : T = T' := by
  let ι := algebraMap A (FractionRing A)
  have inj : Function.Injective ι := IsFractionRing.injective A (FractionRing A)
  apply inj
  have nz : ∀ x y : A, x - y ≠ 0 → ι x - ι y ≠ 0 := by
    intro x y h e; apply h; apply inj; rw [map_sub, e, map_zero]
  have mp : ∀ {x y z u v w q : A}, (x - y) * z = u * v - w * q →
      (ι x - ι y) * ι z = ι u * ι v - ι w * ι q := by
    intro x y z u v w q e; have := congrArg ι e; simpa [map_mul, map_sub] using this
  exact braid_field (ι a) (ι b) (ι c) (ι P) (ι P1) (ι P2) (ι P12) (ι P21) (ι P121) (ι R) (ι R1)
    (ι R2) (ι R12) (ι Q) (ι Q1) (ι T) (ι R') (ι R'1) (ι R'2) (ι R'21) (ι Q') (ι Q'2) (ι T')
    (nz _ _ hab) (nz _ _ hbc) (nz _ _ hac) (mp h4) (mp h5) (mp h6) (mp h7) (mp h2) (mp h3) (mp h1)
    (mp g4) (mp g7) (mp g5) (mp g6) (mp g2) (mp g3) (mp g1)


lemma prel1 (Q : Series3) : (MvPowerSeries.X 0 - MvPowerSeries.X 1) * phi (demazureOp .s1 Q) =
    MvPowerSeries.X 0 * phi Q - MvPowerSeries.X 1 * phi (reflAct .s1 Q) := by
  have := congrArg phi (rel1 Q)
  simp only [mulSub12, phi_sub, phi_mulT1, phi_mulT2] at this
  linear_combination this

lemma prel2 (Q : Series3) : (MvPowerSeries.X 1 - MvPowerSeries.X 2) * phi (demazureOp .s2 Q) =
    MvPowerSeries.X 1 * phi Q - MvPowerSeries.X 2 * phi (reflAct .s2 Q) := by
  have := congrArg phi (rel2 Q)
  simp only [mulSub23, phi_sub, phi_mulT2, phi_mulT3] at this
  linear_combination this

lemma s1_fix (p : Series3) : reflAct .s1 (demazureOp .s1 p) = demazureOp .s1 p := by
  apply phi_injective
  have h4 := prel1 p
  have h5 := congrArg (fun X => phi (reflAct .s1 X)) (rel1 p)
  simp only [mulSub12, refl_sub, s1_mulT1, s1_mulT2, refl_invol, phi_sub, phi_mulT1,
    phi_mulT2] at h5
  apply cancel_lin (show (0 : Fin 3) ≠ 1 by decide)
  linear_combination (-1 : PS) * h4 - h5

lemma s2_fix (p : Series3) : reflAct .s2 (demazureOp .s2 p) = demazureOp .s2 p := by
  apply phi_injective
  have h4 := prel2 p
  have h5 := congrArg (fun X => phi (reflAct .s2 X)) (rel2 p)
  simp only [mulSub23, refl_sub, s2_mulT2, s2_mulT3, refl_invol, phi_sub, phi_mulT2,
    phi_mulT3] at h5
  apply cancel_lin (show (1 : Fin 3) ≠ 2 by decide)
  linear_combination (-1 : PS) * h4 - h5

lemma D_idem (s : SimpleRefl) (p : Series3) : demazureOp s (demazureOp s p) = demazureOp s p := by
  cases s
  · apply phi_injective
    apply cancel_lin (show (0 : Fin 3) ≠ 1 by decide)
    rw [prel1, s1_fix]; ring
  · apply phi_injective
    apply cancel_lin (show (1 : Fin 3) ≠ 2 by decide)
    rw [prel2, s2_fix]; ring

lemma D_braid (p : Series3) :
    demazureOp .s1 (demazureOp .s2 (demazureOp .s1 p)) =
    demazureOp .s2 (demazureOp .s1 (demazureOp .s2 p)) := by
  apply phi_injective
  -- chain 1
  have h4 := prel1 p
  have h5 := congrArg (fun X => phi (reflAct .s1 X)) (rel1 p)
  simp only [mulSub12, refl_sub, s1_mulT1, s1_mulT2, refl_invol, phi_sub, phi_mulT1,
    phi_mulT2] at h5
  have h6 := congrArg (fun X => phi (reflAct .s2 X)) (rel1 p)
  simp only [mulSub12, refl_sub, s2_mulT1, s2_mulT2, phi_sub, phi_mulT1, phi_mulT3] at h6
  have h7 := congrArg (fun X => phi (reflAct .s1 (reflAct .s2 X))) (rel1 p)
  simp only [mulSub12, refl_sub, s2_mulT1, s2_mulT2, s1_mulT1, s1_mulT3, phi_sub, phi_mulT2,
    phi_mulT3] at h7
  have h2 := prel2 (demazureOp .s1 p)
  have h3 := congrArg (fun X => phi (reflAct .s1 X)) (rel2 (demazureOp .s1 p))
  simp only [mulSub23, refl_sub, s1_mulT2, s1_mulT3, phi_sub, phi_mulT1, phi_mulT3] at h3
  have h1 := prel1 (demazureOp .s2 (demazureOp .s1 p))
  -- chain 2
  have g4 := prel2 p
  have g7 := congrArg (fun X => phi (reflAct .s2 X)) (rel2 p)
  simp only [mulSub23, refl_sub, s2_mulT2, s2_mulT3, refl_invol, phi_sub, phi_mulT2,
    phi_mulT3] at g7
  have g5 := congrArg (fun X => phi (reflAct .s1 X)) (rel2 p)
  simp only [mulSub23, refl_sub, s1_mulT2, s1_mulT3, phi_sub, phi_mulT1, phi_mulT3] at g5
  have g6 := congrArg (fun X => phi (reflAct .s2 (reflAct .s1 X))) (rel2 p)
  simp only [mulSub23, refl_sub, s1_mulT2, s1_mulT3, s2_mulT1, s2_mulT3, phi_sub, phi_mulT1,
    phi_mulT2] at g6
  have g2 := prel1 (demazureOp .s2 p)
  have g3 := congrArg (fun X => phi (reflAct .s2 X)) (rel1 (demazureOp .s2 p))
  simp only [mulSub12, refl_sub, s2_mulT1, s2_mulT2, phi_sub, phi_mulT1, phi_mulT3] at g3
  have g1 := prel2 (demazureOp .s1 (demazureOp .s2 p))
  rw [← refl_braid] at g6
  exact braid_dom (MvPowerSeries.X 0) (MvPowerSeries.X 1) (MvPowerSeries.X 2) (phi p)
    (phi (reflAct .s1 p)) (phi (reflAct .s2 p)) (phi (reflAct .s1 (reflAct .s2 p)))
    (phi (reflAct .s2 (reflAct .s1 p))) (phi (reflAct .s1 (reflAct .s2 (reflAct .s1 p))))
    (phi (demazureOp .s1 p)) (phi (reflAct .s1 (demazureOp .s1 p)))
    (phi (reflAct .s2 (demazureOp .s1 p))) (phi (reflAct .s1 (reflAct .s2 (demazureOp .s1 p))))
    (phi (demazureOp .s2 (demazureOp .s1 p)))
    (phi (reflAct .s1 (demazureOp .s2 (demazureOp .s1 p))))
    (phi (demazureOp .s1 (demazureOp .s2 (demazureOp .s1 p))))
    (phi (demazureOp .s2 p)) (phi (reflAct .s1 (demazureOp .s2 p)))
    (phi (reflAct .s2 (demazureOp .s2 p))) (phi (reflAct .s2 (reflAct .s1 (demazureOp .s2 p))))
    (phi (demazureOp .s1 (demazureOp .s2 p)))
    (phi (reflAct .s2 (demazureOp .s1 (demazureOp .s2 p))))
    (phi (demazureOp .s2 (demazureOp .s1 (demazureOp .s2 p))))
    (X_sub_ne (by decide)) (X_sub_ne (by decide)) (X_sub_ne (by decide))
    h4 (by linear_combination h5) (by linear_combination h6) (by linear_combination h7) h2
    (by linear_combination h3) h1 g4 (by linear_combination g7) (by linear_combination g5)
    (by linear_combination g6) g2 (by linear_combination g3) g1


lemma one_fix (s : SimpleRefl) : reflAct s oneSeries = oneSeries := by
  cases s <;> funext a b c <;> simp only [reflAct, oneSeries] <;> congr 1 <;> apply propext <;> tauto

lemma D_one (s : SimpleRefl) : demazureOp s oneSeries = oneSeries := by
  cases s
  · apply phi_injective
    apply cancel_lin (show (0 : Fin 3) ≠ 1 by decide)
    rw [prel1, one_fix]; ring
  · apply phi_injective
    apply cancel_lin (show (1 : Fin 3) ≠ 2 by decide)
    rw [prel2, one_fix]; ring

lemma D_step (s : SimpleRefl) (w : WeylS3) (p : Series3) :
    demazureOp s (demazureWeyl w p) = demazureWeyl (demazureLeftStep s w) p := by
  cases s <;> cases w <;>
    simp only [demazureWeyl, demazureLeftStep, WeylS3.mul, WeylS3.len, SimpleRefl.toWeyl,
      D_idem] <;> norm_num
  · exact (D_braid p).symm
  · rw [← D_braid, D_idem, D_braid]

lemma D_word (word : List SimpleRefl) (p : Series3) :
    demazureWord word p = demazureWeyl (demazureProd word) p := by
  induction word with
  | nil => rfl
  | cons s rest ih => simp only [demazureWord, demazureProd, ih, D_step]

lemma D_word_one (word : List SimpleRefl) : demazureWord word oneSeries = oneSeries := by
  induction word with
  | nil => rfl
  | cons s rest ih => simp only [demazureWord, ih, D_one]

lemma sumRange_eq (n : ℕ) (f : ℕ → ℤ) : sumRange n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumRange_succ', ih, Finset.sum_range_succ]

lemma mulSeries_eq (g p : Series3) (a b c : ℕ) : mulSeries g p a b c =
    ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1), ∑ k ∈ Finset.range (c + 1),
      g i j k * p (a - i) (b - j) (c - k) := by
  simp only [mulSeries, sumRange_eq]

lemma mul_sub' (g p q : Series3) :
    mulSeries g (subSeries p q) = subSeries (mulSeries g p) (mulSeries g q) := by
  funext a b c
  simp only [mulSeries_eq, subSeries, mul_sub, Finset.sum_sub_distrib]

lemma mul_T1 (g p : Series3) : mulT1 (mulSeries g p) = mulSeries g (mulT1 p) := by
  funext a b c
  rcases a with _ | a
  · simp [mulSeries_eq, mulT1]
  · rw [mulSeries_eq, Finset.sum_range_succ]
    simp only [Nat.sub_self, mulT1, mul_zero, Finset.sum_const_zero, add_zero]
    rw [mulSeries_eq]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_range] at hi
    rw [show a + 1 - i = (a - i) + 1 by omega]

lemma mul_T2 (g p : Series3) : mulT2 (mulSeries g p) = mulSeries g (mulT2 p) := by
  funext a b c
  rcases b with _ | b
  · simp [mulSeries_eq, mulT2]
  · change mulSeries g p a b c = _
    rw [mulSeries_eq, mulSeries_eq]
    apply Finset.sum_congr rfl
    intro i _
    conv_rhs => rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, mulT2, mul_zero, Finset.sum_const_zero, add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_range] at hj
    rw [show b + 1 - j = (b - j) + 1 by omega]

lemma mul_T3 (g p : Series3) : mulT3 (mulSeries g p) = mulSeries g (mulT3 p) := by
  funext a b c
  rcases c with _ | c
  · simp [mulSeries_eq, mulT3]
  · change mulSeries g p a b c = _
    rw [mulSeries_eq, mulSeries_eq]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    conv_rhs => rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, mulT3, mul_zero, add_zero]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_range] at hk
    rw [show c + 1 - k = (c - k) + 1 by omega]

lemma refl_mul (s : SimpleRefl) (g p : Series3) :
    reflAct s (mulSeries g p) = mulSeries (reflAct s g) (reflAct s p) := by
  funext a b c
  cases s
  · simp only [reflAct, mulSeries_eq]
    exact Finset.sum_comm
  · simp only [reflAct, mulSeries_eq]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_comm

lemma cancel12 {X Y : Series3} (h : mulSub12 X = mulSub12 Y) : X = Y := by
  apply phi_injective
  apply cancel_lin (show (0 : Fin 3) ≠ 1 by decide)
  have := congrArg phi h
  simp only [mulSub12, phi_sub, phi_mulT1, phi_mulT2] at this
  linear_combination this

lemma cancel23 {X Y : Series3} (h : mulSub23 X = mulSub23 Y) : X = Y := by
  apply phi_injective
  apply cancel_lin (show (1 : Fin 3) ≠ 2 by decide)
  have := congrArg phi h
  simp only [mulSub23, phi_sub, phi_mulT2, phi_mulT3] at this
  linear_combination this

lemma projection (s : SimpleRefl) (g p : Series3) (hg : reflAct s g = g) :
    demazureOp s (mulSeries g p) = mulSeries g (demazureOp s p) := by
  cases s
  · apply cancel12
    rw [rel1, refl_mul, hg, mul_T1, mul_T2, ← mul_sub', ← rel1]
    simp only [mulSub12, mul_T1, mul_T2, mul_sub']
  · apply cancel23
    rw [rel2, refl_mul, hg, mul_T2, mul_T3, ← mul_sub', ← rel2]
    simp only [mulSub23, mul_T2, mul_T3, mul_sub']

lemma sumRange_zero (n : ℕ) (f : ℕ → ℤ) (h : ∀ r < n, f r = 0) : sumRange n f = 0 := by
  rw [sumRange_eq]; exact Finset.sum_eq_zero (fun r hr => h r (Finset.mem_range.1 hr))

lemma deg_D (d : ℕ) (s : SimpleRefl) (p : Series3) (hp : TotalDegLe d p) :
    TotalDegLe d (demazureOp s p) := by
  intro a b c habc
  cases s
  · rw [D1_formula]
    rw [sumRange_zero _ _ (fun r hr => hp _ _ _ (by omega)),
      sumRange_zero _ _ (fun r hr => hp _ _ _ (by omega)),
      sumRange_zero _ _ (fun r hr => hp _ _ _ (by omega))]
    simp
  · rw [D2_formula]
    rw [sumRange_zero _ _ (fun r hr => hp _ _ _ (by omega)),
      sumRange_zero _ _ (fun r hr => hp _ _ _ (by omega)),
      sumRange_zero _ _ (fun r hr => hp _ _ _ (by omega))]
    simp

lemma deg_word (d : ℕ) (word : List SimpleRefl) (p : Series3) (hp : TotalDegLe d p) :
    TotalDegLe d (demazureWord word p) := by
  induction word with
  | nil => exact hp
  | cons s rest ih => exact deg_D d s _ ih



lemma step_mul (s : SimpleRefl) (x y : WeylS3) :
    demazureLeftStep s (demazureMul x y) = demazureMul (demazureLeftStep s x) y := by
  cases s <;> cases x <;> cases y <;> rfl

lemma dprod_append (w1 w2 : List SimpleRefl) :
    demazureProd (w1 ++ w2) = demazureMul (demazureProd w1) (demazureProd w2) := by
  induction w1 with
  | nil => rfl
  | cons s rest ih => simp only [List.cons_append, demazureProd, ih, step_mul]

lemma len_mul_le (s : SimpleRefl) (x : WeylS3) : (WeylS3.mul s.toWeyl x).len ≤ x.len + 1 := by
  cases s <;> cases x <;> decide

lemma len_wordProd_le (w : List SimpleRefl) : (wordProd w).len ≤ w.length := by
  induction w with
  | nil => simp [wordProd, WeylS3.len]
  | cons s rest ih =>
    have := len_mul_le s (wordProd rest)
    simp only [wordProd, List.length_cons]; omega

lemma dprod_reduced (word : List SimpleRefl) (h : word.length = (wordProd word).len) :
    demazureProd word = wordProd word := by
  induction word with
  | nil => rfl
  | cons s rest ih =>
    have h1 := len_mul_le s (wordProd rest)
    have h2 := len_wordProd_le rest
    simp only [wordProd, List.length_cons] at h
    have hr : rest.length = (wordProd rest).len := by omega
    simp only [demazureProd, wordProd, ih hr, demazureLeftStep]
    rw [if_pos (by omega)]

lemma conv_assoc (A B C : SteinbergKernel) :
    steinbergConv (steinbergConv A B) C = steinbergConv A (steinbergConv B C) := by
  funext u w; simp only [steinbergConv, sumS3]; ring

lemma conv_diag (A : SteinbergKernel) :
    steinbergConv diagKernel A = A ∧ steinbergConv A diagKernel = A := by
  constructor <;> funext u w <;> cases u <;> cases w <;> simp [steinbergConv, sumS3, diagKernel]

lemma apply_mul (x y : WeylS3) (i : Fin 3) : (WeylS3.mul x y).apply i = x.apply (y.apply i) := by
  cases x <;> cases y <;> fin_cases i <;> rfl

lemma apply_inj (u : WeylS3) {i j : Fin 3} (h : u.apply i = u.apply j) : i = j := by
  cases u <;> fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

lemma mul_assoc' (x y z : WeylS3) : WeylS3.mul (WeylS3.mul x y) z = WeylS3.mul x (WeylS3.mul y z) := by
  cases x <;> cases y <;> cases z <;> rfl

lemma mul_cancel (g u v : WeylS3) : WeylS3.mul g u = WeylS3.mul g v ↔ u = v := by
  constructor
  · intro h; cases g <;> cases u <;> cases v <;> first | rfl | exact absurd h (by decide)
  · intro h; rw [h]

lemma mul_ss (u : WeylS3) (s : SimpleRefl) : WeylS3.mul (WeylS3.mul u s.toWeyl) s.toWeyl = u := by
  cases u <;> cases s <;> rfl

lemma mul_s_ne (u : WeylS3) (s : SimpleRefl) : u ≠ WeylS3.mul u s.toWeyl := by
  cases u <;> cases s <;> decide

lemma sumS3_two (u v : WeylS3) (huv : u ≠ v) (α β : ℚ) (f : WeylS3 → ℚ) :
    sumS3 (fun w => (if w = u then α else if w = v then β else 0) * f w) = α * f u + β * f v := by
  cases u <;> cases v <;> first | exact absurd rfl huv | simp [sumS3] <;> ring

lemma sumS3_reindex (g : WeylS3) (f : WeylS3 → ℚ) : sumS3 (fun x => f (WeylS3.mul g x)) = sumS3 f := by
  cases g <;> simp only [sumS3, WeylS3.mul] <;> ring

lemma inj_of_distinct (t : Fin 3 → ℚ) (ht : DistinctTorus t) : Function.Injective t := by
  obtain ⟨h01, h12, h02⟩ := ht
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp_all [eq_comm])


def kA (t : Fin 3 → ℚ) (s : SimpleRefl) (u : WeylS3) : ℚ :=
  match s with
  | .s1 => t (u.apply ⟨0, by decide⟩)
  | .s2 => t (u.apply ⟨1, by decide⟩)

def kB (t : Fin 3 → ℚ) (s : SimpleRefl) (u : WeylS3) : ℚ :=
  match s with
  | .s1 => t (u.apply ⟨1, by decide⟩)
  | .s2 => t (u.apply ⟨2, by decide⟩)

lemma min_def (t : Fin 3 → ℚ) (s : SimpleRefl) (u v : WeylS3) :
    minimalSchubertKernel t s u v =
      if v = u then kA t s u * (kA t s u - kB t s u)⁻¹
      else if v = WeylS3.mul u s.toWeyl then (-kB t s u) * (kA t s u - kB t s u)⁻¹ else 0 := by
  cases s <;> rfl

lemma kA_ne_kB (t : Fin 3 → ℚ) (ht : DistinctTorus t) (s : SimpleRefl) (u : WeylS3) :
    kA t s u - kB t s u ≠ 0 := by
  rw [sub_ne_zero]
  cases s <;> intro h <;> simp only [kA, kB] at h <;>
    have := apply_inj u (inj_of_distinct t ht h) <;> simp at this

lemma kA_mul (t : Fin 3 → ℚ) (s : SimpleRefl) (u : WeylS3) :
    kA t s (WeylS3.mul u s.toWeyl) = kB t s u := by
  cases s <;> simp only [kA, kB, apply_mul] <;> rfl

lemma kB_mul (t : Fin 3 → ℚ) (s : SimpleRefl) (u : WeylS3) :
    kB t s (WeylS3.mul u s.toWeyl) = kA t s u := by
  cases s <;> simp only [kA, kB, apply_mul] <;> rfl

lemma applyK_min (t : Fin 3 → ℚ) (s : SimpleRefl) (f : WeylS3 → ℚ) (u : WeylS3) :
    applyKernel (minimalSchubertKernel t s) f u =
      kA t s u * (kA t s u - kB t s u)⁻¹ * f u +
        (-kB t s u) * (kA t s u - kB t s u)⁻¹ * f (WeylS3.mul u s.toWeyl) := by
  unfold applyKernel
  simp only [min_def]
  exact sumS3_two _ _ (mul_s_ne u s) _ _ f

lemma min_idem (t : Fin 3 → ℚ) (ht : DistinctTorus t) (s : SimpleRefl) :
    steinbergConv (minimalSchubertKernel t s) (minimalSchubertKernel t s) =
      minimalSchubertKernel t s := by
  funext u w
  have e : steinbergConv (minimalSchubertKernel t s) (minimalSchubertKernel t s) u w =
      applyKernel (minimalSchubertKernel t s) (fun v => minimalSchubertKernel t s v w) u := rfl
  rw [e, applyK_min]
  simp only [min_def, kA_mul, kB_mul, mul_ss]
  have h1 := kA_ne_kB t ht s u
  have h2 : kB t s u - kA t s u ≠ 0 := by intro h; apply h1; linear_combination -h
  have hne := mul_s_ne u s
  by_cases hw : w = u
  · subst hw
    simp only [if_pos rfl, if_neg hne, if_neg (Ne.symm hne), ↓reduceIte]
    field_simp; ring
  · by_cases hw2 : w = WeylS3.mul u s.toWeyl
    · subst hw2
      simp only [if_pos rfl, if_neg hne, if_neg (Ne.symm hne), ↓reduceIte]
      field_simp; ring
    · rw [if_neg hw2, if_neg hw, if_neg hw, if_neg hw2]
      ring

lemma rowsum_min (t : Fin 3 → ℚ) (ht : DistinctTorus t) (s : SimpleRefl) (u : WeylS3) :
    applyKernel (minimalSchubertKernel t s) (fun _ => 1) u = 1 := by
  rw [applyK_min]
  have h1 := kA_ne_kB t ht s u
  field_simp; ring

lemma applyK_conv (A B : SteinbergKernel) (f : WeylS3 → ℚ) :
    applyKernel (steinbergConv A B) f = applyKernel A (applyKernel B f) := by
  funext u; simp only [applyKernel, steinbergConv, sumS3]; ring

lemma applyK_diag (f : WeylS3 → ℚ) : applyKernel diagKernel f = f := by
  funext u; cases u <;> simp [applyKernel, diagKernel, sumS3]

lemma min_equiv (t : Fin 3 → ℚ) (g : WeylS3) (s : SimpleRefl) (u v : WeylS3) :
    minimalSchubertKernel (fun i => t (g.apply i)) s u v =
      minimalSchubertKernel t s (WeylS3.mul g u) (WeylS3.mul g v) := by
  have hA : kA (fun i => t (g.apply i)) s u = kA t s (WeylS3.mul g u) := by
    cases s <;> simp only [kA, apply_mul]
  have hB : kB (fun i => t (g.apply i)) s u = kB t s (WeylS3.mul g u) := by
    cases s <;> simp only [kB, apply_mul]
  rw [min_def, min_def, hA, hB, mul_assoc']
  simp only [mul_cancel]

lemma conv_equiv (g : WeylS3) (A B A' B' : SteinbergKernel)
    (hA : ∀ u v, A' u v = A (WeylS3.mul g u) (WeylS3.mul g v))
    (hB : ∀ u v, B' u v = B (WeylS3.mul g u) (WeylS3.mul g v)) (u v : WeylS3) :
    steinbergConv A' B' u v = steinbergConv A B (WeylS3.mul g u) (WeylS3.mul g v) := by
  simp only [steinbergConv, hA, hB]
  exact sumS3_reindex g (fun y => A (WeylS3.mul g u) y * B y (WeylS3.mul g v))

lemma schub_equiv (t : Fin 3 → ℚ) (g u v w : WeylS3) :
    schubertKernel (fun i => t (g.apply i)) w u v =
      schubertKernel t w (WeylS3.mul g u) (WeylS3.mul g v) := by
  have hm := min_equiv t g
  cases w
  · simp only [schubertKernel, diagKernel, mul_cancel]
  · exact hm _ _ _
  · exact hm _ _ _
  · exact conv_equiv g _ _ _ _ (hm _) (hm _) u v
  · exact conv_equiv g _ _ _ _ (hm _) (hm _) u v
  · exact conv_equiv g _ _ _ _ (hm _) (conv_equiv g _ _ _ _ (hm _) (hm _)) u v


lemma fin0 (h : 0 < 3) : (⟨0, h⟩ : Fin 3) = 0 := rfl
lemma fin1 (h : 1 < 3) : (⟨1, h⟩ : Fin 3) = 1 := rfl
lemma fin2 (h : 2 < 3) : (⟨2, h⟩ : Fin 3) = 2 := rfl

set_option maxHeartbeats 8000000 in
lemma min_braid (t : Fin 3 → ℚ) (ht : DistinctTorus t) :
    steinbergConv (minimalSchubertKernel t .s1)
      (steinbergConv (minimalSchubertKernel t .s2) (minimalSchubertKernel t .s1)) =
    steinbergConv (minimalSchubertKernel t .s2)
      (steinbergConv (minimalSchubertKernel t .s1) (minimalSchubertKernel t .s2)) := by
  obtain ⟨h01, h12, h02⟩ := ht
  simp only [fin0, fin1, fin2] at h01 h12 h02
  have a1 : t 0 - t 1 ≠ 0 := sub_ne_zero.2 h01
  have a2 : t 1 - t 2 ≠ 0 := sub_ne_zero.2 h12
  have a3 : t 0 - t 2 ≠ 0 := sub_ne_zero.2 h02
  have a4 : t 1 - t 0 ≠ 0 := sub_ne_zero.2 (Ne.symm h01)
  have a5 : t 2 - t 1 ≠ 0 := sub_ne_zero.2 (Ne.symm h12)
  have a6 : t 2 - t 0 ≠ 0 := sub_ne_zero.2 (Ne.symm h02)
  funext u w
  cases u <;> cases w <;>
    simp only [steinbergConv, sumS3, minimalSchubertKernel, WeylS3.apply, WeylS3.mul,
      SimpleRefl.toWeyl, reduceCtorEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add,
      fin0, fin1, fin2] <;> field_simp <;> ring


lemma conv_step (t : Fin 3 → ℚ) (ht : DistinctTorus t) (s : SimpleRefl) (w : WeylS3) :
    steinbergConv (minimalSchubertKernel t s) (schubertKernel t w) =
      schubertKernel t (demazureLeftStep s w) := by
  have idem := min_idem t ht
  have braid := min_braid t ht
  cases s <;> cases w <;>
    simp only [schubertKernel, demazureLeftStep, WeylS3.mul, WeylS3.len, SimpleRefl.toWeyl] <;>
    norm_num <;>
    first
    | exact (conv_diag _).2
    | exact idem _
    | (rw [← conv_assoc, idem])
    | exact braid.symm
    | (rw [braid, ← conv_assoc, idem])

lemma bs_eq (t : Fin 3 → ℚ) (ht : DistinctTorus t) (word : List SimpleRefl) :
    bsConvKernel t word = schubertKernel t (demazureProd word) := by
  induction word with
  | nil => rfl
  | cons s rest ih => rw [bsConvKernel, ih, conv_step t ht, demazureProd]

lemma bs_rowsum (t : Fin 3 → ℚ) (ht : DistinctTorus t) (word : List SimpleRefl) (u : WeylS3) :
    applyKernel (bsConvKernel t word) (fun _ => 1) u = 1 := by
  induction word generalizing u with
  | nil => rw [bsConvKernel, applyK_diag]
  | cons s rest ih =>
    rw [bsConvKernel, applyK_conv]
    have : applyKernel (bsConvKernel t rest) (fun _ => 1) = fun _ => 1 := funext ih
    rw [this, rowsum_min t ht]

lemma bruhat_inv (w : WeylS3) : (∀ g v : WeylS3, bruhatLe (WeylS3.mul g v) w = bruhatLe v w) ↔ w = .w0 := by
  constructor
  · intro h
    cases w
    · exact absurd (h .s1 .e) (by decide)
    · exact absurd (h .s2 .e) (by decide)
    · exact absurd (h .s1 .e) (by decide)
    · exact absurd (h .w0 .e) (by decide)
    · exact absurd (h .w0 .e) (by decide)
    · rfl
  · rintro rfl g v
    cases g <;> cases v <;> rfl

set_option maxHeartbeats 4000000 in
lemma support (t : Fin 3 → ℚ) (w v : WeylS3) (h : bruhatLe v w = false) :
    schubertKernel t w .e v = 0 := by
  cases w <;> cases v <;> revert h <;>
    simp only [bruhatLe, schubertKernel, steinbergConv, sumS3, minimalSchubertKernel, diagKernel,
      WeylS3.apply, WeylS3.mul, SimpleRefl.toWeyl, reduceCtorEq, ↓reduceIte, mul_zero, zero_mul,
      add_zero, zero_add, fin0, fin1, fin2] <;> simp

set_option maxHeartbeats 4000000 in
lemma concrete (w v : WeylS3) :
    schubertKernel concreteTorus w .e v ≠ 0 ↔ bruhatLe v w = true := by
  cases w <;> cases v <;>
    simp only [bruhatLe, schubertKernel, steinbergConv, sumS3, minimalSchubertKernel, diagKernel,
      WeylS3.apply, WeylS3.mul, SimpleRefl.toWeyl, reduceCtorEq, ↓reduceIte, mul_zero, zero_mul,
      add_zero, zero_add, fin0, fin1, fin2, concreteTorus] <;> norm_num


lemma ratPow_eq (x : ℚ) (n : ℕ) : ratPow x n = x ^ n := by
  induction n with
  | zero => simp [ratPow]
  | succ n ih => rw [ratPow, ih, pow_succ]

lemma ratSumRange_eq (n : ℕ) (f : ℕ → ℚ) : ratSumRange n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ratSumRange, ih, Finset.sum_range_succ]

def S3 (A B C : ℕ) (f : ℕ → ℕ → ℕ → ℚ) : ℚ :=
  ∑ a ∈ Finset.range A, ∑ b ∈ Finset.range B, ∑ c ∈ Finset.range C, f a b c

lemma ev_eq (d : ℕ) (p : Series3) (x y z : ℚ) : evalPolyAt d p x y z =
    S3 (d + 1) (d + 1) (d + 1) (fun a b c => (p a b c : ℚ) * x ^ a * y ^ b * z ^ c) := by
  simp only [evalPolyAt, ratSumRange_eq, ratPow_eq, S3]

lemma S3_congr (A B C : ℕ) (f g : ℕ → ℕ → ℕ → ℚ) (h : ∀ a b c, f a b c = g a b c) :
    S3 A B C f = S3 A B C g := by
  simp only [S3, h]

lemma S3_smul (A B C : ℕ) (x : ℚ) (f : ℕ → ℕ → ℕ → ℚ) :
    S3 A B C (fun a b c => x * f a b c) = x * S3 A B C f := by
  simp only [S3, Finset.mul_sum]

lemma S3_sub (A B C : ℕ) (f g : ℕ → ℕ → ℕ → ℚ) :
    S3 A B C (fun a b c => f a b c - g a b c) = S3 A B C f - S3 A B C g := by
  simp only [S3, Finset.sum_sub_distrib]

lemma S3_shift1 (A B C : ℕ) (G : ℕ → ℕ → ℕ → ℚ) (h0 : ∀ b c, G 0 b c = 0) :
    S3 (A + 1) B C G = S3 A B C (fun a b c => G (a + 1) b c) := by
  simp only [S3]
  rw [Finset.sum_range_succ']
  simp [h0]

lemma S3_shift2 (A B C : ℕ) (G : ℕ → ℕ → ℕ → ℚ) (h0 : ∀ a c, G a 0 c = 0) :
    S3 A (B + 1) C G = S3 A B C (fun a b c => G a (b + 1) c) := by
  simp only [S3]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_range_succ']
  simp [h0]

lemma S3_shift3 (A B C : ℕ) (G : ℕ → ℕ → ℕ → ℚ) (h0 : ∀ a b, G a b 0 = 0) :
    S3 A B (C + 1) G = S3 A B C (fun a b c => G a b (c + 1)) := by
  simp only [S3]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_range_succ']
  simp [h0]

lemma S3_box (d A B C : ℕ) (f : ℕ → ℕ → ℕ → ℚ) (hf : ∀ a b c, d < a + b + c → f a b c = 0)
    (hA : d + 1 ≤ A) (hB : d + 1 ≤ B) (hC : d + 1 ≤ C) :
    S3 A B C f = S3 (d + 1) (d + 1) (d + 1) f := by
  have sub : ∀ N, d + 1 ≤ N → Finset.range (d + 1) ⊆ Finset.range N := by
    intro N hN x hx; simp only [Finset.mem_range] at *; omega
  have h3 : ∀ a b, ∑ c ∈ Finset.range C, f a b c = ∑ c ∈ Finset.range (d + 1), f a b c := by
    intro a b
    exact (Finset.sum_subset (sub C hC) (fun c hc hnc => hf a b c (by
      simp only [Finset.mem_range] at hc hnc; omega))).symm
  have h2 : ∀ a, ∑ b ∈ Finset.range B, ∑ c ∈ Finset.range (d + 1), f a b c =
      ∑ b ∈ Finset.range (d + 1), ∑ c ∈ Finset.range (d + 1), f a b c := by
    intro a
    exact (Finset.sum_subset (sub B hB) (fun b hb hnb => Finset.sum_eq_zero (fun c _ => hf a b c (by
      simp only [Finset.mem_range] at hb hnb; omega)))).symm
  have h1 : ∑ a ∈ Finset.range A, ∑ b ∈ Finset.range (d + 1), ∑ c ∈ Finset.range (d + 1), f a b c =
      ∑ a ∈ Finset.range (d + 1), ∑ b ∈ Finset.range (d + 1), ∑ c ∈ Finset.range (d + 1), f a b c := by
    exact (Finset.sum_subset (sub A hA) (fun a ha hna => Finset.sum_eq_zero (fun b _ =>
      Finset.sum_eq_zero (fun c _ => hf a b c (by simp only [Finset.mem_range] at ha hna; omega))))).symm
  simp only [S3, h3, h2, h1]

lemma vanish (d : ℕ) (Q : Series3) (hQ : TotalDegLe d Q) (x y z : ℚ) :
    ∀ a b c, d < a + b + c → (Q a b c : ℚ) * x ^ a * y ^ b * z ^ c = 0 := by
  intro a b c h; rw [hQ a b c h]; simp

lemma ev_T1 (d : ℕ) (Q : Series3) (hQ : TotalDegLe d Q) (x y z : ℚ) :
    evalPolyAt (d + 1) (mulT1 Q) x y z = x * evalPolyAt d Q x y z := by
  rw [ev_eq, ev_eq, S3_shift1 _ _ _ _ (fun b c => by simp [mulT1])]
  rw [S3_congr _ _ _ _ (fun a b c => x * ((Q a b c : ℚ) * x ^ a * y ^ b * z ^ c))
    (fun a b c => by simp only [mulT1]; ring), S3_smul, S3_box d _ _ _ _ (vanish d Q hQ x y z)
    le_rfl (by omega) (by omega)]

lemma ev_T2 (d : ℕ) (Q : Series3) (hQ : TotalDegLe d Q) (x y z : ℚ) :
    evalPolyAt (d + 1) (mulT2 Q) x y z = y * evalPolyAt d Q x y z := by
  rw [ev_eq, ev_eq, S3_shift2 _ _ _ _ (fun a c => by simp [mulT2])]
  rw [S3_congr _ _ _ _ (fun a b c => y * ((Q a b c : ℚ) * x ^ a * y ^ b * z ^ c))
    (fun a b c => by simp only [mulT2]; ring), S3_smul, S3_box d _ _ _ _ (vanish d Q hQ x y z)
    (by omega) le_rfl (by omega)]

lemma ev_T3 (d : ℕ) (Q : Series3) (hQ : TotalDegLe d Q) (x y z : ℚ) :
    evalPolyAt (d + 1) (mulT3 Q) x y z = z * evalPolyAt d Q x y z := by
  rw [ev_eq, ev_eq, S3_shift3 _ _ _ _ (fun a b => by simp [mulT3])]
  rw [S3_congr _ _ _ _ (fun a b c => z * ((Q a b c : ℚ) * x ^ a * y ^ b * z ^ c))
    (fun a b c => by simp only [mulT3]; ring), S3_smul, S3_box d _ _ _ _ (vanish d Q hQ x y z)
    (by omega) (by omega) le_rfl]

lemma ev_sub (d : ℕ) (p q : Series3) (x y z : ℚ) :
    evalPolyAt d (subSeries p q) x y z = evalPolyAt d p x y z - evalPolyAt d q x y z := by
  rw [ev_eq, ev_eq, ev_eq, ← S3_sub]
  apply S3_congr
  intro a b c; simp only [subSeries]; push_cast; ring

lemma ev_refl1 (d : ℕ) (p : Series3) (x y z : ℚ) :
    evalPolyAt d (reflAct .s1 p) x y z = evalPolyAt d p y x z := by
  rw [ev_eq, ev_eq]
  simp only [S3, reflAct]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro c _
  ring

lemma ev_refl2 (d : ℕ) (p : Series3) (x y z : ℚ) :
    evalPolyAt d (reflAct .s2 p) x y z = evalPolyAt d p x z y := by
  rw [ev_eq, ev_eq]
  simp only [S3, reflAct]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro c _
  ring

lemma deg_refl (d : ℕ) (s : SimpleRefl) (p : Series3) (hp : TotalDegLe d p) :
    TotalDegLe d (reflAct s p) := by
  intro a b c h
  cases s
  · exact hp _ _ _ (by omega)
  · exact hp _ _ _ (by omega)

lemma ev_D1 (d : ℕ) (p : Series3) (hp : TotalDegLe d p) (x y z : ℚ) :
    (x - y) * evalPolyAt d (demazureOp .s1 p) x y z =
      x * evalPolyAt d p x y z - y * evalPolyAt d p y x z := by
  have h := congrArg (fun X => evalPolyAt (d + 1) X x y z) (rel1 p)
  simp only [mulSub12] at h
  rw [ev_sub, ev_sub, ev_T1 _ _ (deg_D d .s1 p hp), ev_T2 _ _ (deg_D d .s1 p hp), ev_T1 _ _ hp,
    ev_T2 _ _ (deg_refl d .s1 p hp), ev_refl1] at h
  linear_combination h

lemma ev_D2 (d : ℕ) (p : Series3) (hp : TotalDegLe d p) (x y z : ℚ) :
    (y - z) * evalPolyAt d (demazureOp .s2 p) x y z =
      y * evalPolyAt d p x y z - z * evalPolyAt d p x z y := by
  have h := congrArg (fun X => evalPolyAt (d + 1) X x y z) (rel2 p)
  simp only [mulSub23] at h
  rw [ev_sub, ev_sub, ev_T2 _ _ (deg_D d .s2 p hp), ev_T3 _ _ (deg_D d .s2 p hp), ev_T2 _ _ hp,
    ev_T3 _ _ (deg_refl d .s2 p hp), ev_refl2] at h
  linear_combination h

lemma evO_step (d : ℕ) (p : Series3) (hp : TotalDegLe d p) (t : Fin 3 → ℚ) (ht : DistinctTorus t)
    (s : SimpleRefl) (u : WeylS3) :
    applyKernel (minimalSchubertKernel t s) (evalPolyOrbit d p t) u =
      evalPolyOrbit d (demazureOp s p) t u := by
  rw [applyK_min]
  have hne := kA_ne_kB t ht s u
  cases s
  · have key := ev_D1 d p hp (t (u.apply 0)) (t (u.apply 1)) (t (u.apply 2))
    simp only [kA, kB, evalPolyOrbit, apply_mul, fin0, fin1, fin2] at hne ⊢
    have e0 : (SimpleRefl.s1.toWeyl).apply 0 = 1 := rfl
    have e1 : (SimpleRefl.s1.toWeyl).apply 1 = 0 := rfl
    have e2 : (SimpleRefl.s1.toWeyl).apply 2 = 2 := rfl
    rw [e0, e1, e2]
    field_simp
    linear_combination -key
  · have key := ev_D2 d p hp (t (u.apply 0)) (t (u.apply 1)) (t (u.apply 2))
    simp only [kA, kB, evalPolyOrbit, apply_mul, fin0, fin1, fin2] at hne ⊢
    have e0 : (SimpleRefl.s2.toWeyl).apply 0 = 0 := rfl
    have e1 : (SimpleRefl.s2.toWeyl).apply 1 = 2 := rfl
    have e2 : (SimpleRefl.s2.toWeyl).apply 2 = 1 := rfl
    rw [e0, e1, e2]
    field_simp
    linear_combination -key

lemma intertwine (d : ℕ) (p : Series3) (hp : TotalDegLe d p) (t : Fin 3 → ℚ) (ht : DistinctTorus t)
    (word : List SimpleRefl) (u : WeylS3) :
    applyKernel (bsConvKernel t word) (evalPolyOrbit d p t) u =
      evalPolyOrbit d (demazureWord word p) t u := by
  induction word generalizing u with
  | nil => rw [bsConvKernel, applyK_diag]; rfl
  | cons s rest ih =>
    rw [bsConvKernel, applyK_conv]
    have : applyKernel (bsConvKernel t rest) (evalPolyOrbit d p t) =
        evalPolyOrbit d (demazureWord rest p) t := funext ih
    rw [this, evO_step d _ (deg_word d rest p hp) t ht s u]
    rfl

end OMA.X182581

open OMA.X182581 in
theorem OMA.solution : type_of% @OMA.S_mo_182581.main := by
  refine ⟨⟨dprod_append, fun s => ?_, ⟨rfl, rfl⟩, dprod_reduced⟩,
    ⟨fun p => ⟨rel1 p, rel2 p⟩, D_idem, D_braid, D_word, projection, D_word_one⟩,
    ⟨conv_assoc, conv_diag, fun t ht => ⟨min_idem t ht, min_braid t ht, bs_eq t ht, bs_rowsum t ht,
      fun g u v w => schub_equiv t g u v w⟩, bruhat_inv⟩,
    ⟨fun t _ w v h => support t w v h, concrete,
      fun d p hp t ht word u => intertwine d p hp t ht word u⟩⟩
  cases s <;> rfl
