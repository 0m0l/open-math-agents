import OMAStatements.S_mo_371893
import Mathlib

namespace OMA.MO371893

open OMA.S_mo_371893

open OMA.S_mo_371893

theorem main' : 
    (∀ (G : Type) [Group G] (V : Type) [AddCommGroup V]
       (act : G → V → V)
       (_h1 : ∀ v, act 1 v = v)
       (_hmul : ∀ g h v, act (g * h) v = act g (act h v))
       (_hadd : ∀ g v w, act g (v + w) = act g v + act g w)
       (_hfree : ∀ g v, act g v = v → g = 1 ∨ v = 0)
       (_hV : ∃ v : V, v ≠ 0),
       (∀ g : G, g * g = 1 → g ≠ 1 → ∀ v : V, act g v = -v) ∧
       (∀ g₁ g₂ : G, g₁ * g₁ = 1 → g₁ ≠ 1 → g₂ * g₂ = 1 → g₂ ≠ 1 → g₁ = g₂) ∧
       (∀ g : G, g * g = 1 → g ≠ 1 → ∀ h : G, h * g * h⁻¹ = g)) ∧
    (∀ (K : Type) [CommRing K] [LinearOrder K] [IsStrictOrderedRing K],
       (∀ p q r : K × K × K × K, quatMul (quatMul p q) r = quatMul p (quatMul q r)) ∧
       (∀ p q : K × K × K × K, quatNorm (quatMul p q) = quatNorm p * quatNorm q) ∧
       (∀ q x : K × K × K × K, quatMul q x = x →
         q = (1, 0, 0, 0) ∨ x = (0, 0, 0, 0)) ∧
       (∀ q : K × K × K × K, quatMul q q = (1, 0, 0, 0) →
         q ≠ (1, 0, 0, 0) → q = (-1, 0, 0, 0))) ∧
    (∀ (X : Type) (φ φ_inv g : X → X)
       (_hleft : ∀ x, φ_inv (φ x) = x)
       (_hright : ∀ y, φ (φ_inv y) = y),
       let h : X → X := fun y => φ (g (φ_inv y))
       (∀ x, h (φ x) = φ x ↔ g x = x) ∧
       ((∀ x, g x ≠ x) ↔ (∀ y, h y ≠ y)) ∧
       (∀ y, h y ≠ y → g (φ_inv y) ≠ φ_inv y))
    := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ V _ act h1 hmul hadd hfree hV
    have hA : ∀ g : G, g * g = 1 → g ≠ 1 → ∀ v : V, act g v = -v := by
      intro g hg hne v
      have hw : act g (v + act g v) = v + act g v := by
        rw [hadd, ← hmul, hg, h1, add_comm]
      rcases hfree g (v + act g v) hw with hc | hc
      · exact absurd hc hne
      · rw [add_comm] at hc
        exact add_eq_zero_iff_eq_neg.mp hc
    have hB : ∀ g₁ g₂ : G, g₁ * g₁ = 1 → g₁ ≠ 1 → g₂ * g₂ = 1 → g₂ ≠ 1 → g₁ = g₂ := by
      intro g₁ g₂ hg₁ hn₁ hg₂ hn₂
      obtain ⟨v, hv⟩ := hV
      have e : act (g₁ * g₂) v = v := by
        rw [hmul, hA g₂ hg₂ hn₂ v, hA g₁ hg₁ hn₁ (-v), neg_neg]
      rcases hfree (g₁ * g₂) v e with hc | hc
      · calc g₁ = g₁ * (g₂ * g₂) := by rw [hg₂, mul_one]
          _ = (g₁ * g₂) * g₂ := (mul_assoc g₁ g₂ g₂).symm
          _ = g₂ := by rw [hc, one_mul]
      · exact absurd hc hv
    refine ⟨hA, hB, ?_⟩
    intro g hg hne k
    have h2 : (k * g * k⁻¹) * (k * g * k⁻¹) = 1 := by
      calc (k * g * k⁻¹) * (k * g * k⁻¹) = k * (g * g) * k⁻¹ := by group
        _ = 1 := by rw [hg, mul_one, mul_inv_cancel]
    have h3 : k * g * k⁻¹ ≠ 1 := by
      intro hc
      apply hne
      calc g = k⁻¹ * (k * g * k⁻¹) * k := by group
        _ = 1 := by rw [hc, mul_one, inv_mul_cancel]
    exact hB _ _ h2 h3 hg hne
  · intro K _ _ _
    have hD : ∀ p q r : K × K × K × K, OMA.S_mo_371893.quatMul (OMA.S_mo_371893.quatMul p q) r
        = OMA.S_mo_371893.quatMul p (OMA.S_mo_371893.quatMul q r) := by
      rintro ⟨p1, p2, p3, p4⟩ ⟨q1, q2, q3, q4⟩ ⟨r1, r2, r3, r4⟩
      simp only [OMA.S_mo_371893.quatMul, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
    have hE : ∀ p q : K × K × K × K, OMA.S_mo_371893.quatNorm (OMA.S_mo_371893.quatMul p q)
        = OMA.S_mo_371893.quatNorm p * OMA.S_mo_371893.quatNorm q := by
      rintro ⟨p1, p2, p3, p4⟩ ⟨q1, q2, q3, q4⟩
      simp only [OMA.S_mo_371893.quatNorm, OMA.S_mo_371893.quatMul]
      ring
    have sq4 : ∀ a b c d : K, a * a + b * b + c * c + d * d = 0 →
        a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
      intro a b c d h
      have ha := mul_self_nonneg a
      have hb := mul_self_nonneg b
      have hc := mul_self_nonneg c
      have hd := mul_self_nonneg d
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact mul_self_eq_zero.mp (le_antisymm (by linarith) ha)
      · exact mul_self_eq_zero.mp (le_antisymm (by linarith) hb)
      · exact mul_self_eq_zero.mp (le_antisymm (by linarith) hc)
      · exact mul_self_eq_zero.mp (le_antisymm (by linarith) hd)
    have hF : ∀ q x : K × K × K × K, OMA.S_mo_371893.quatMul q x = x →
        q = (1, 0, 0, 0) ∨ x = (0, 0, 0, 0) := by
      rintro ⟨q1, q2, q3, q4⟩ ⟨x1, x2, x3, x4⟩ h
      simp only [OMA.S_mo_371893.quatMul, Prod.mk.injEq] at h
      obtain ⟨e1, e2, e3, e4⟩ := h
      have hN : ((q1 - 1) * (q1 - 1) + q2 * q2 + q3 * q3 + q4 * q4)
          * (x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4) = 0 := by
        linear_combination (q1 * x1 - q2 * x2 - q3 * x3 - q4 * x4 - x1) * e1
          + (q1 * x2 + q2 * x1 + q3 * x4 - q4 * x3 - x2) * e2
          + (q1 * x3 - q2 * x4 + q3 * x1 + q4 * x2 - x3) * e3
          + (q1 * x4 + q2 * x3 - q3 * x2 + q4 * x1 - x4) * e4
      rcases mul_eq_zero.mp hN with h0 | h0
      · obtain ⟨a, b, c, d⟩ := sq4 _ _ _ _ h0
        left
        rw [sub_eq_zero.mp a, b, c, d]
      · obtain ⟨a, b, c, d⟩ := sq4 _ _ _ _ h0
        right
        rw [a, b, c, d]
    refine ⟨hD, hE, hF, ?_⟩
    rintro ⟨q1, q2, q3, q4⟩ h hne
    simp only [OMA.S_mo_371893.quatMul, Prod.mk.injEq] at h
    obtain ⟨f1, f2, f3, f4⟩ := h
    have hx : OMA.S_mo_371893.quatMul (q1, q2, q3, q4) (q1 + 1, q2, q3, q4)
        = (q1 + 1, q2, q3, q4) := by
      simp only [OMA.S_mo_371893.quatMul, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · linear_combination f1
      · linear_combination f2
      · linear_combination f3
      · linear_combination f4
    rcases hF _ _ hx with h2 | h2
    · exact absurd h2 hne
    · simp only [Prod.mk.injEq] at h2
      obtain ⟨a, b, c, d⟩ := h2
      rw [add_eq_zero_iff_eq_neg.mp a, b, c, d]
  · intro X φ φ_inv g hleft hright
    show (∀ x, φ (g (φ_inv (φ x))) = φ x ↔ g x = x) ∧
      ((∀ x, g x ≠ x) ↔ (∀ y, φ (g (φ_inv y)) ≠ y)) ∧
      (∀ y, φ (g (φ_inv y)) ≠ y → g (φ_inv y) ≠ φ_inv y)
    refine ⟨?_, ?_, ?_⟩
    · intro x
      rw [hleft]
      constructor
      · intro e
        have e2 := congrArg φ_inv e
        rwa [hleft, hleft] at e2
      · intro e
        rw [e]
    · constructor
      · intro hg y e
        have e2 := congrArg φ_inv e
        rw [hleft] at e2
        exact hg (φ_inv y) e2
      · intro hh x e
        apply hh (φ x)
        rw [hleft, e]
    · intro y hy e
      apply hy
      rw [e, hright]

end OMA.MO371893

theorem OMA.solution : type_of% @OMA.S_mo_371893.main := by
  exact OMA.MO371893.main'
