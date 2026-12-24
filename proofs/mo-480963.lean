import OMAStatements.S_mo_480963
import Mathlib

namespace OMA_H_S
open WeierstrassCurve

def tw {F : Type} [Field F] (s : F) (hs : s ≠ 0) : VariableChange F :=
  ⟨Units.mk0 s hs, 0, 0, 0⟩

lemma tw_smul {F : Type} [Field F] (s a b d : F) (hs : s ≠ 0) (h : s ^ 2 = d) :
    tw s hs • (⟨0,0,0,d^2*a,d^3*b⟩ : WeierstrassCurve F) = ⟨0,0,0,a,b⟩ := by
  subst h
  ext <;> simp [tw, variableChange_def] <;> field_simp

lemma ns {F : Type} [Field F] (s a b d : F) (hs : s ≠ 0) (h : s ^ 2 = d) (x y : F) :
    (⟨0,0,0,d^2*a,d^3*b⟩ : WeierstrassCurve F).toAffine.Nonsingular x y ↔
    (⟨0,0,0,a,b⟩ : WeierstrassCurve F).toAffine.Nonsingular (x / s^2) (y / s^3) := by
  subst h
  rw [Affine.nonsingular_iff, Affine.nonsingular_iff, Affine.equation_iff, Affine.equation_iff]
  simp only [zero_mul, add_zero, mul_zero, sub_zero]
  have e1 : (y/s^3)^2 = (x/s^2)^3 + a*(x/s^2) + b ↔ y^2 = x^3 + (s^2)^2*a*x + (s^2)^3*b := by
    field_simp
  have e2 : (0 ≠ 3*(x/s^2)^2 + a) ↔ (0 ≠ 3*x^2 + (s^2)^2*a) := by
    have : 3*(x/s^2)^2 + a = (3*x^2 + (s^2)^2*a)/s^4 := by field_simp
    rw [this, ne_comm, ne_comm (a := (0:F)), Ne, Ne, div_eq_zero_iff]
    simp [hs]
  have e3 : (y/s^3 ≠ -(y/s^3)) ↔ (y ≠ -y) := by
    rw [← neg_div, Ne, Ne, div_left_inj' (pow_ne_zero 3 hs)]
  try simp only [Affine.negY, zero_mul, sub_zero, mul_zero]
  rw [e1, e2, e3]

lemma iso {F : Type} [Field F] [DecidableEq F] (s a b d : F) (hs : s ≠ 0) (h : s ^ 2 = d) :
    Nonempty ((⟨0,0,0,d^2*a,d^3*b⟩ : WeierstrassCurve F).toAffine.Point ≃+
      (⟨0,0,0,a,b⟩ : WeierstrassCurve F).toAffine.Point) := by
  let f : (⟨0,0,0,d^2*a,d^3*b⟩ : WeierstrassCurve F).toAffine.Point →
      (⟨0,0,0,a,b⟩ : WeierstrassCurve F).toAffine.Point := fun P =>
    match P with
    | .zero => .zero
    | .some x y hP => .some (x / s^2) (y / s^3) ((ns s a b d hs h x y).1 hP)
  have inj : Function.Injective f := by
    rintro (_ | ⟨x, y, p⟩) (_ | ⟨x', y', p'⟩) e
    · rfl
    · exact absurd e (by simp [f, ← Affine.Point.zero_def])
    · exact absurd e (by simp [f, ← Affine.Point.zero_def])
    · simp only [f, Affine.Point.some.injEq] at e
      rw [div_left_inj' (pow_ne_zero 2 hs), div_left_inj' (pow_ne_zero 3 hs)] at e
      simp only [Affine.Point.some.injEq]
      exact e
  have surj : Function.Surjective f := by
    rintro (_ | ⟨x, y, p⟩)
    · exact ⟨.zero, rfl⟩
    · have hx : x * s^2 / s^2 = x := by field_simp
      have hy : y * s^3 / s^3 = y := by field_simp
      refine ⟨.some (x * s^2) (y * s^3) ((ns s a b d hs h _ _).2 (by rw [hx, hy]; exact p)), ?_⟩
      simp only [f, Affine.Point.some.injEq]
      exact ⟨hx, hy⟩
  have hadd : ∀ P Q, f (P + Q) = f P + f Q := by
    rintro (_ | ⟨x, y, p⟩) (_ | ⟨x', y', p'⟩)
    · rfl
    · simp only [f, ← Affine.Point.zero_def, zero_add]
    · simp only [f, ← Affine.Point.zero_def, add_zero]
    · have hn : ∀ (u v : F), (u / s^3 = -(v / s^3)) ↔ u = -v := by
        intro u v; rw [← neg_div, div_left_inj' (pow_ne_zero 3 hs)]
      by_cases hc : x = x' ∧ y = -y'
      · rw [Affine.Point.add_of_Y_eq hc.1 (by simpa [Affine.negY] using hc.2)]
        simp only [f]
        rw [Affine.Point.add_of_Y_eq (by rw [hc.1]) (by simpa [Affine.negY, hn] using hc.2)]
        rfl
      · have h1 : ¬(x = x' ∧ y = (⟨0,0,0,d^2*a,d^3*b⟩ : WeierstrassCurve F).toAffine.negY x' y') := by
          simpa [Affine.negY] using hc
        have h2 : ¬(x / s^2 = x' / s^2 ∧
            y / s^3 = (⟨0,0,0,a,b⟩ : WeierstrassCurve F).toAffine.negY (x' / s^2) (y' / s^3)) := by
          simpa [Affine.negY, hn, div_left_inj' (pow_ne_zero 2 hs)] using hc
        rw [Affine.Point.add_some h1]
        simp only [f]
        rw [Affine.Point.add_some h2]
        simp only [Affine.Point.some.injEq]
        have hl : (⟨0,0,0,a,b⟩ : WeierstrassCurve F).toAffine.slope (x / s^2) (x' / s^2) (y / s^3) (y' / s^3)
            = (⟨0,0,0,d^2*a,d^3*b⟩ : WeierstrassCurve F).toAffine.slope x x' y y' / s := by
          by_cases hx : x = x'
          · have hy : y ≠ -y' := fun e => hc ⟨hx, e⟩
            have hy1 : y ≠ (⟨0,0,0,d^2*a,d^3*b⟩ : WeierstrassCurve F).toAffine.negY x' y' := by
              simpa [Affine.negY] using hy
            have hy2 : y / s^3 ≠ (⟨0,0,0,a,b⟩ : WeierstrassCurve F).toAffine.negY (x' / s^2) (y' / s^3) := by
              simpa [Affine.negY, hn] using hy
            rw [Affine.slope_of_Y_ne (by rw [hx]) hy2, Affine.slope_of_Y_ne hx hy1]
            simp only [Affine.negY, zero_mul, sub_zero, mul_zero, add_zero]
            have hyy : y - -y ≠ 0 := by
              intro e
              have e' : y = -y := by linear_combination e
              have := Affine.Y_eq_of_Y_ne p.1 p'.1 hx hy1
              exact hy (this ▸ e')
            have : y/s^3 - -(y/s^3) = (y - -y)/s^3 := by ring
            rw [this, ← h]
            field_simp
          · have hx2 : x / s^2 ≠ x' / s^2 := by rwa [Ne, div_left_inj' (pow_ne_zero 2 hs)]
            rw [Affine.slope_of_X_ne hx2, Affine.slope_of_X_ne hx]
            have a1 : y/s^3 - y'/s^3 = (y - y')/s^3 := by ring
            have a2 : x/s^2 - x'/s^2 = (x - x')/s^2 := by ring
            have : x - x' ≠ 0 := sub_ne_zero.2 hx
            rw [a1, a2]
            field_simp
        rw [hl]
        simp only [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY]
        constructor <;> (field_simp; try ring)
  exact ⟨AddEquiv.mk (Equiv.ofBijective f ⟨inj, surj⟩) hadd⟩

lemma nov {K : Type} [Field K] (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0) (a b d : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (hd : d ≠ 0) (hsq : ¬ IsSquare d) (C : VariableChange K) :
    C • (⟨0,0,0,a,b⟩ : WeierstrassCurve K) ≠ ⟨0,0,0,d^2*a,d^3*b⟩ := by
  intro h
  obtain ⟨u, r, s, t⟩ := C
  have c1 := congrArg WeierstrassCurve.a₁ h
  have c2 := congrArg WeierstrassCurve.a₂ h
  have c3 := congrArg WeierstrassCurve.a₃ h
  have c4 := congrArg WeierstrassCurve.a₄ h
  have c6 := congrArg WeierstrassCurve.a₆ h
  simp [variableChange_def] at c1 c2 c3 c4 c6
  have hs : s = 0 := c1.resolve_left h2
  subst hs
  have hr : r = 0 := by
    have : (3:K) * r = 0 := by linear_combination c2
    exact (mul_eq_zero.1 this).resolve_left h3
  subst hr
  have ht : t = 0 := c3.resolve_left h2
  subst ht
  simp at c4 c6
  set v : K := (↑u)⁻¹ with hv
  have hv0 : v ≠ 0 := by simp [hv]
  have e4 : v^4 = d^2 := by
    rcases c4 with c4 | c4
    · rw [hv, inv_pow]; exact c4
    · exact absurd c4 ha
  have e6 : v^6 = d^3 := by
    rcases c6 with c6 | c6
    · rw [hv, inv_pow]; exact c6
    · exact absurd c6 hb
  have : v^2 = d := by
    have : d^2 * v^2 = d^2 * d := by
      linear_combination e6 - v^2 * e4
    exact mul_left_cancel₀ (pow_ne_zero 2 hd) this
  exact hsq ⟨v, by rw [← this]; ring⟩

end OMA_H_S

open WeierstrassCurve OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_480963.main := by
  refine ⟨?_, ?_⟩
  · intro K _ h2 h3 a b d ha hb hd hsq E Ed _
    have hΔ : Ed.Δ = d^6 * E.Δ := by
      simp [E, Ed, Δ, b₂, b₄, b₆, b₈]; ring
    have hE : Ed.IsElliptic := ⟨by
      rw [hΔ]; exact (IsUnit.mk0 _ (pow_ne_zero 6 hd)).mul E.isUnit_Δ⟩
    refine ⟨hE, ?_, ?_, ?_⟩
    · intro _
      have h0 : E.Δ ≠ 0 := E.isUnit_Δ.ne_zero
      have hc : Ed.c₄ = d^2 * E.c₄ := by
        simp [E, Ed, c₄, b₂, b₄]; ring
      simp only [j, Units.val_inv_eq_inv_val, coe_Δ', hΔ, hc]
      field_simp
    · intro F _ _ φ s hs
      have hs0 : s ≠ 0 := by
        rintro rfl
        apply hd
        apply φ.injective
        rw [map_zero, ← hs]; ring
      have m1 : Ed.map φ = ⟨0,0,0,(φ d)^2 * φ a, (φ d)^3 * φ b⟩ := by
        ext <;> simp [Ed, WeierstrassCurve.map]
      have m2 : E.map φ = ⟨0,0,0,φ a, φ b⟩ := by
        ext <;> simp [E, WeierstrassCurve.map]
      rw [m1, m2]
      exact ⟨⟨tw s hs0, tw_smul s _ _ _ hs0 hs⟩, iso s _ _ _ hs0 hs⟩
    · exact nov h2 h3 a b d ha hb hd hsq
  · intro E E'
    have hE : E.IsElliptic := ⟨by
      apply IsUnit.mk0; simp [E, Δ, b₂, b₄, b₆, b₈]⟩
    have hE' : E'.IsElliptic := ⟨by
      apply IsUnit.mk0; simp [E', Δ, b₂, b₄, b₆, b₈]⟩
    have hP : E.toAffine.Nonsingular 0 1 := by
      rw [Affine.nonsingular_iff, Affine.equation_iff]
      norm_num [E, Affine.negY]
    have h3P : ∃ P : E.toAffine.Point, P ≠ 0 ∧ (3 : ℕ) • P = 0 := by
      refine ⟨.some 0 1 hP, by simp [← Affine.Point.zero_def], ?_⟩
      have hy : (1:ℚ) ≠ E.toAffine.negY 0 1 := by norm_num [E, Affine.negY]
      have : (Affine.Point.some 0 1 hP) + .some 0 1 hP = -.some 0 1 hP := by
        rw [Affine.Point.add_self_of_Y_ne hy, Affine.Point.neg_some]
        simp only [Affine.Point.some.injEq]
        rw [Affine.slope_of_Y_ne rfl hy]
        norm_num [E, Affine.addX, Affine.addY, Affine.negAddY, Affine.negY]
      rw [succ_nsmul, two_nsmul, this, neg_add_cancel]
    have h3Q : ∀ Q : E'.toAffine.Point, Q ≠ 0 → (3 : ℕ) • Q ≠ 0 := by
      rintro (_ | ⟨x, y, p⟩) hQ h
      · exact hQ rfl
      rw [succ_nsmul, two_nsmul, add_eq_zero_iff_eq_neg] at h
      have eq := p.1
      rw [Affine.equation_iff] at eq
      simp [E'] at eq
      by_cases hy : y = E'.toAffine.negY x y
      · rw [Affine.Point.add_self_of_Y_eq hy] at h
        exact hQ (neg_eq_zero.1 h.symm)
      rw [Affine.Point.add_self_of_Y_ne hy, Affine.Point.neg_some] at h
      simp only [Affine.Point.some.injEq] at h
      have hX := h.1
      rw [Affine.slope_of_Y_ne rfl hy] at hX
      have hy0 : y ≠ 0 := by
        rintro rfl; apply hy; simp [E', Affine.negY]
      simp [E', Affine.addX, Affine.negY] at hX
      field_simp at hX
      have key : x * (x^3 + 32) = 0 := by
        have : 3 * (x * (x^3+32)) = 0 := by
          linear_combination (-1 : ℚ) * hX + (-12 * x) * eq
        linarith
      rcases mul_eq_zero.1 key with h0 | h0
      · subst h0
        have : IsSquare (8:ℚ) := ⟨y, by linear_combination -eq⟩
        rw [show (8:ℚ) = (8:ℕ) by norm_num, Rat.isSquare_natCast_iff] at this
        obtain ⟨m, hm⟩ := this
        have : m < 9 := by nlinarith
        interval_cases m <;> omega
      · have : x^3 = -32 := by linear_combination h0
        rw [this] at eq
        nlinarith [sq_nonneg y]
    refine ⟨hE, hE', ?_, ?_, ?_, h3P, h3Q, ?_, ?_, ?_⟩
    · intro _ _
      have c1 : E.c₄ = 0 := by simp [E, c₄, b₂, b₄]
      have c2 : E'.c₄ = 0 := by simp [E', c₄, b₂, b₄]
      simp [j, c1, c2]
    · intro F _ _ φ s hs
      have : CharZero F := charZero_of_injective_ringHom φ.injective
      have hs0 : s ≠ 0 := by
        rintro rfl; norm_num at hs
      have m1 : E'.map φ = ⟨0,0,0,(2:F)^2 * 0, (2:F)^3 * 1⟩ := by
        ext <;> simp [E', WeierstrassCurve.map, map_ofNat] <;> norm_num
      have m2 : E.map φ = ⟨0,0,0,0,1⟩ := by
        ext <;> simp [E, WeierstrassCurve.map]
      rw [m1, m2]
      exact ⟨⟨tw s hs0, tw_smul s _ _ _ hs0 hs⟩, iso s _ _ _ hs0 hs⟩
    · intro C h
      obtain ⟨u, r, s, t⟩ := C
      have c1 := congrArg WeierstrassCurve.a₁ h
      have c2 := congrArg WeierstrassCurve.a₂ h
      have c3 := congrArg WeierstrassCurve.a₃ h
      have c6 := congrArg WeierstrassCurve.a₆ h
      simp [E, E', variableChange_def] at c1 c2 c3 c6
      subst c1
      have hr : r = 0 := by linarith
      subst hr
      have ht : t = 0 := by linarith
      subst ht
      simp at c6
      have : IsSquare (2:ℚ) := by
        have h6 : ((u:ℚ)⁻¹^2)^3 = 2^3 := by
          rw [← pow_mul, inv_pow]; norm_num; exact c6
        have := (Odd.strictMono_pow (R := ℚ) (n := 3) (by decide)).injective h6
        exact ⟨(u:ℚ)⁻¹, by rw [← this]; ring⟩
      rw [show (2:ℚ) = (2:ℕ) by norm_num, Rat.isSquare_natCast_iff] at this
      obtain ⟨m, hm⟩ := this
      have : m < 3 := by nlinarith
      interval_cases m <;> omega
    · refine ⟨fun e => ?_⟩
      obtain ⟨P, hP0, hP3⟩ := h3P
      refine h3Q (e P) (fun h => hP0 ?_) ?_
      · exact e.injective (by rw [h, map_zero])
      · rw [← map_nsmul, hP3, map_zero]
    · decide
    · decide
