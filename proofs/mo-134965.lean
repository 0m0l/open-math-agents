import OMAStatements.S_mo_134965
import Mathlib

-- Problem: mo-134965
-- Upstream: https://mathoverflow.net/questions/134965
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.P134965
open OMA.S_mo_134965

abbrev grp (H : SimpleGroup) : Group H.Carrier :=
  { mul := H.mul, one := H.one, inv := H.inv, mul_assoc := H.mul_assoc,
    one_mul := H.one_mul, mul_one := H.mul_one, inv_mul_cancel := H.inv_mul }

def F {G : Type} [Group G] (x t : G) (g : GRedElem) : G :=
  x ^ g.a * (t * x * t) ^ g.b * (if g.parity then t else 1)

theorem F_mul {G : Type} [Group G] (x t : G) (ht : t * t = 1)
    (hc : x * (t * x * t) = (t * x * t) * x) (g₁ g₂ : GRedElem) :
    F x t (gredMul g₁ g₂) = F x t g₁ * F x t g₂ := by
  obtain ⟨y, hy⟩ : ∃ y, y = t * x * t := ⟨_, rfl⟩
  have hi : t⁻¹ = t := inv_eq_of_mul_eq_one_left ht
  have hc' : Commute x y := by rw [hy]; exact hc
  have h1 : ∀ n : ℤ, t * x ^ n = y ^ n * t := by
    intro n
    have : y = t * x * t⁻¹ := by rw [hi, hy]
    rw [this, conj_zpow]; group
  have h2 : ∀ n : ℤ, t * y ^ n = x ^ n * t := by
    intro n
    have := h1 n
    calc t * y ^ n = t * (y ^ n * t) * t := by simp only [mul_assoc, ht, mul_one]
      _ = (t * t) * x ^ n * t := by rw [← this]; simp only [mul_assoc]
      _ = x ^ n * t := by rw [ht, one_mul]
  obtain ⟨a, b, p⟩ := g₁
  obtain ⟨c, d, q⟩ := g₂
  unfold F gredMul
  rw [← hy]
  cases p
  · simp only [Bool.false_eq_true, if_false, mul_one]
    rw [zpow_add, zpow_add]
    have := (hc'.zpow_zpow c b).eq
    generalize (if q = true then t else 1) = s
    calc _ = x ^ a * (x ^ c * y ^ b) * y ^ d * s := by simp only [mul_assoc]
      _ = _ := by rw [this]; simp only [mul_assoc]
  · simp only [if_true]
    have e : (if (!q) = true then t else 1) = t * (if q = true then t else 1) := by
      cases q <;> simp [ht]
    rw [e, zpow_add, zpow_add]
    generalize (if q = true then t else 1) = s
    have k := (hc'.zpow_zpow d (b + c)).eq
    rw [zpow_add] at k
    calc _ = x ^ a * (x ^ d * (y ^ b * y ^ c)) * t * s := by simp only [mul_assoc]
      _ = x ^ a * y ^ b * y ^ c * (x ^ d * t) * s := by rw [k]; simp only [mul_assoc]
      _ = x ^ a * y ^ b * (y ^ c * t) * y ^ d * s := by rw [← h2]; simp only [mul_assoc]
      _ = _ := by rw [← h1]; simp only [mul_assoc]

theorem F_uniq {G : Type} [Group G] (x t : G) (f : GRedElem → G) (h1 : f gredOne = 1)
    (hm : ∀ g₁ g₂, f (gredMul g₁ g₂) = f g₁ * f g₂)
    (hx : f gredMeridian = x) (ht : f gredRP1 = t) (g : GRedElem) : f g = F x t g := by
  let φ : Multiplicative ℤ →* G :=
    { toFun := fun n => f ⟨Multiplicative.toAdd n, 0, false⟩
      map_one' := h1
      map_mul' := fun m n => by rw [← hm]; simp [gredMul] }
  have ha : ∀ n : ℤ, f ⟨n, 0, false⟩ = x ^ n := by
    intro n
    have := MonoidHom.apply_mint _ φ (Multiplicative.ofAdd n)
    rw [← hx]
    exact this
  have hb : ∀ n : ℤ, f ⟨0, n, false⟩ = (t * x * t) ^ n := by
    intro n
    have tt : t * t = 1 := by rw [← ht, ← hm, ← h1]; rfl
    have hi : t⁻¹ = t := inv_eq_of_mul_eq_one_left tt
    have e : (⟨0, n, false⟩ : GRedElem) = gredMul (gredMul gredRP1 ⟨n, 0, false⟩) gredRP1 := by
      simp [gredMul, gredRP1]
    have e2 : t * x * t = t * x * t⁻¹ := by rw [hi]
    rw [e, hm, hm, ha, ht, e2, conj_zpow, hi]
  obtain ⟨a, b, p⟩ := g
  have e : (⟨a, b, false⟩ : GRedElem) = gredMul ⟨a, 0, false⟩ ⟨0, b, false⟩ := by simp [gredMul]
  have e0 : f ⟨a, b, false⟩ = x ^ a * (t * x * t) ^ b := by rw [e, hm, ha, hb]
  cases p
  · simp [F, e0]
  · have e' : (⟨a, b, true⟩ : GRedElem) = gredMul ⟨a, b, false⟩ gredRP1 := by
      simp [gredMul, gredRP1]
    rw [e', hm, e0, ht]; simp [F, gredMul, gredRP1]

theorem even_iff (x y : EvenGRed) : gredConj x.1 y.1 ↔ evenPairInv x = evenPairInv y := by
  obtain ⟨⟨a, b, p⟩, hp⟩ := x
  obtain ⟨⟨c, d, q⟩, hq⟩ := y
  simp only at hp hq
  subst hp hq
  have key : evenPairInv ⟨⟨a, b, false⟩, rfl⟩ = evenPairInv ⟨⟨c, d, false⟩, rfl⟩ ↔
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
    simp only [evenPairInv, mkSym2]
    split_ifs <;> simp only [Sym2Int.mk.injEq] <;> omega
  rw [key]
  constructor
  · rintro ⟨⟨u, v, r⟩, h⟩
    cases r <;> simp [gredMul, gredInv] at h <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨⟨0, 0, false⟩, by simp [gredMul, gredInv]⟩
    · exact ⟨⟨0, 0, true⟩, by simp [gredMul, gredInv]⟩

theorem odd_iff (x y : OddGRed) : gredConj x.1 y.1 ↔ oddSumInv x = oddSumInv y := by
  obtain ⟨⟨a, b, p⟩, hp⟩ := x
  obtain ⟨⟨c, d, q⟩, hq⟩ := y
  simp only at hp hq
  subst hp hq
  simp only [oddSumInv]
  constructor
  · rintro ⟨⟨u, v, r⟩, h⟩
    cases r <;> simp [gredMul, gredInv] at h <;> omega
  · intro h
    refine ⟨⟨c - a, 0, false⟩, ?_⟩
    simp [gredMul, gredInv]
    omega

end OMA.P134965

open OMA.S_mo_134965 OMA.P134965

theorem OMA.solution : type_of% @OMA.S_mo_134965.main := by
  refine ⟨⟨?_, ?_, ?_, rfl, ?_, ?_⟩, ⟨even_iff, ?_, odd_iff, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro ⟨a, b, p⟩ ⟨c, d, q⟩ ⟨e, f, r⟩
    cases p <;> cases q <;> simp [gredMul] <;> omega
  · rintro ⟨a, b, p⟩
    cases p <;> simp [gredMul, gredOne]
  · rintro ⟨a, b, p⟩
    cases p <;> simp [gredMul, gredOne, gredInv]
  · rintro ⟨a, b, p⟩
    cases p <;> simp [gredMul, gredMeridian, gredInv] <;> omega
  · intro H x t ht hc
    let _ := grp H
    refine ⟨⟨F x t, ?_, F_mul x t ht hc⟩, ?_, ?_, ?_⟩
    · change F x t gredOne = 1
      simp [F, gredOne]
    · change F x t gredMeridian = x
      simp [F, gredMeridian]
    · change F x t gredRP1 = t
      simp [F, gredRP1]
    · intro ψ hx ht' g
      exact F_uniq x t ψ.toFun ψ.map_one ψ.map_mul hx ht' g
  · refine ⟨Quot.lift evenPairInv (fun x y h => (even_iff x y).1 h), ⟨?_, ?_⟩, fun _ => rfl⟩
    · rintro ⟨x⟩ ⟨y⟩ h
      exact Quot.sound ((even_iff x y).2 h)
    · rintro ⟨a, b, h⟩
      exact ⟨Quot.mk _ ⟨⟨a, b, false⟩, rfl⟩, by simp [evenPairInv, mkSym2, h]⟩
  · refine ⟨Quot.lift oddSumInv (fun x y h => (odd_iff x y).1 h), ⟨?_, ?_⟩, fun _ => rfl⟩
    · rintro ⟨x⟩ ⟨y⟩ h
      exact Quot.sound ((odd_iff x y).2 h)
    · intro n
      exact ⟨Quot.mk _ ⟨⟨n, 0, true⟩, rfl⟩, by simp [oddSumInv]⟩
  · intro k
    simp only [totalLinking]; omega
  · intro m hm
    exact ⟨m / 2, by simp only [totalLinking]; omega⟩
  · rintro (⟨a, b, h⟩ | n | n | k) <;> simp [reverseOrientation, totalLinking] <;> omega
  · refine ⟨⟨⟨0, 0, false⟩, rfl⟩, ⟨⟨-1, 1, false⟩, rfl⟩, by simp, ?_⟩
    intro h
    have h' := (even_iff ⟨⟨0, 0, false⟩, rfl⟩ ⟨⟨-1, 1, false⟩, rfl⟩).1 h
    simp [evenPairInv, mkSym2] at h'
  · intro a ha
    simp [reverseOrientation]
  · intro k h
    simp only [reverseOrientation, RP3LinkClass.type11.injEq] at h
    omega
