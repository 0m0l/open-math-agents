import OMAStatements.S_mo_362613
import Mathlib

namespace OMA.MO362613

open OMA.S_mo_362613

open OMA.S_mo_362613

theorem main' : 
    (∀ (k : Nat) (Θ : Mat2), 1 < k → HasHodgeTateSenWeights Θ k → IsHodgeTate Θ) ∧
    (∀ (Θ : Mat2), HasHodgeTateSenWeights Θ 1 → HasFiniteMonodromy Θ → IsHodgeTate Θ) ∧
    (∀ (Θ : Mat2), HasHodgeTateSenWeights Θ 1 → (IsHodgeTate Θ ↔ Θ = Mat2.zero)) ∧
    ¬ (∀ (Θ : Mat2), HasHodgeTateSenWeights Θ 1 → IsTriangulineWeight1 Θ → IsHodgeTate Θ)
    := by
  have MA : ∀ A B C : OMA.S_mo_362613.Mat2, OMA.S_mo_362613.Mat2.mul (OMA.S_mo_362613.Mat2.mul A B) C = OMA.S_mo_362613.Mat2.mul A (OMA.S_mo_362613.Mat2.mul B C) := by
    intro A B C
    simp only [OMA.S_mo_362613.Mat2.mul, OMA.S_mo_362613.Mat2.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  have IL : ∀ A : OMA.S_mo_362613.Mat2, OMA.S_mo_362613.Mat2.mul OMA.S_mo_362613.Mat2.id A = A := by
    intro A
    cases A
    simp only [OMA.S_mo_362613.Mat2.mul, OMA.S_mo_362613.Mat2.id, OMA.S_mo_362613.Mat2.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  have MR : ∀ A : OMA.S_mo_362613.Mat2, OMA.S_mo_362613.Mat2.mul A OMA.S_mo_362613.Mat2.id = A := by
    intro A
    cases A
    simp only [OMA.S_mo_362613.Mat2.mul, OMA.S_mo_362613.Mat2.id, OMA.S_mo_362613.Mat2.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  have ZL : ∀ A : OMA.S_mo_362613.Mat2, OMA.S_mo_362613.Mat2.mul OMA.S_mo_362613.Mat2.zero A = OMA.S_mo_362613.Mat2.zero := by
    intro A
    simp only [OMA.S_mo_362613.Mat2.mul, OMA.S_mo_362613.Mat2.zero, OMA.S_mo_362613.Mat2.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  have ZR : ∀ A : OMA.S_mo_362613.Mat2, OMA.S_mo_362613.Mat2.mul A OMA.S_mo_362613.Mat2.zero = OMA.S_mo_362613.Mat2.zero := by
    intro A
    simp only [OMA.S_mo_362613.Mat2.mul, OMA.S_mo_362613.Mat2.zero, OMA.S_mo_362613.Mat2.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  have NIL : ∀ T : OMA.S_mo_362613.Mat2, T.a + T.d = 0 → T.a * T.d - T.b * T.c = 0 → OMA.S_mo_362613.Mat2.mul T T = OMA.S_mo_362613.Mat2.zero := by
    intro T h1 h2
    simp only [OMA.S_mo_362613.Mat2.mul, OMA.S_mo_362613.Mat2.zero, OMA.S_mo_362613.Mat2.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination T.a * h1 - h2
    · linear_combination T.b * h1
    · linear_combination T.c * h1
    · linear_combination T.d * h1 - h2
  have K1 : ∀ T : OMA.S_mo_362613.Mat2, OMA.S_mo_362613.HasHodgeTateSenWeights T 1 → T.a + T.d = 0 ∧ T.a * T.d - T.b * T.c = 0 := by
    intro T hw
    obtain ⟨ht, hd⟩ := hw
    have e : T.a + T.d = ((1 : Nat) : Rat) - 1 := ht
    exact ⟨by rw [e]; norm_num, hd⟩
  have HT0 : OMA.S_mo_362613.IsHodgeTate OMA.S_mo_362613.Mat2.zero := by
    unfold OMA.S_mo_362613.IsHodgeTate
    obtain ⟨z, hz⟩ : ∃ z : Int, (z : Rat) = 0 := ⟨0, by norm_num⟩
    refine ⟨OMA.S_mo_362613.Mat2.id, OMA.S_mo_362613.Mat2.id, z, z, IL _, IL _, ?_⟩
    rw [hz]
    simp only [OMA.S_mo_362613.Mat2.mul, OMA.S_mo_362613.Mat2.id, OMA.S_mo_362613.Mat2.zero, OMA.S_mo_362613.Mat2.diag, OMA.S_mo_362613.Mat2.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  have Z3 : ∀ T : OMA.S_mo_362613.Mat2, T.a + T.d = 0 → T.a * T.d - T.b * T.c = 0 → OMA.S_mo_362613.IsHodgeTate T → T = OMA.S_mo_362613.Mat2.zero := by
    intro T h1 h2 hT
    obtain ⟨P, Q, w1, w2, hPQ, _, hD⟩ := hT
    have hN := NIL T h1 h2
    have hDD : OMA.S_mo_362613.Mat2.mul (OMA.S_mo_362613.Mat2.diag (w1 : Rat) (w2 : Rat)) (OMA.S_mo_362613.Mat2.diag (w1 : Rat) (w2 : Rat)) = OMA.S_mo_362613.Mat2.zero := by
      rw [← hD]
      calc OMA.S_mo_362613.Mat2.mul (OMA.S_mo_362613.Mat2.mul (OMA.S_mo_362613.Mat2.mul Q T) P) (OMA.S_mo_362613.Mat2.mul (OMA.S_mo_362613.Mat2.mul Q T) P)
          = OMA.S_mo_362613.Mat2.mul (OMA.S_mo_362613.Mat2.mul Q (OMA.S_mo_362613.Mat2.mul (OMA.S_mo_362613.Mat2.mul T (OMA.S_mo_362613.Mat2.mul P Q)) T)) P := by simp only [MA]
        _ = OMA.S_mo_362613.Mat2.zero := by rw [hPQ, MR, hN, ZR, ZL]
    simp only [OMA.S_mo_362613.Mat2.mul, OMA.S_mo_362613.Mat2.diag, OMA.S_mo_362613.Mat2.zero, OMA.S_mo_362613.Mat2.mk.injEq] at hDD
    obtain ⟨e1, _, _, e4⟩ := hDD
    have s1 : (w1 : Rat) * (w1 : Rat) = 0 := by linarith
    have s2 : (w2 : Rat) * (w2 : Rat) = 0 := by linarith
    have z1 : (w1 : Rat) = 0 := mul_self_eq_zero.mp s1
    have z2 : (w2 : Rat) = 0 := mul_self_eq_zero.mp s2
    have hT2 : T = OMA.S_mo_362613.Mat2.mul P (OMA.S_mo_362613.Mat2.mul (OMA.S_mo_362613.Mat2.mul (OMA.S_mo_362613.Mat2.mul Q T) P) Q) := by
      calc T = OMA.S_mo_362613.Mat2.mul (OMA.S_mo_362613.Mat2.mul (OMA.S_mo_362613.Mat2.mul P Q) T) (OMA.S_mo_362613.Mat2.mul P Q) := by rw [hPQ, IL, MR]
        _ = OMA.S_mo_362613.Mat2.mul P (OMA.S_mo_362613.Mat2.mul (OMA.S_mo_362613.Mat2.mul (OMA.S_mo_362613.Mat2.mul Q T) P) Q) := by simp only [MA]
    rw [hT2, hD, z1, z2]
    simp only [OMA.S_mo_362613.Mat2.mul, OMA.S_mo_362613.Mat2.diag, OMA.S_mo_362613.Mat2.zero, OMA.S_mo_362613.Mat2.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  have PWR : ∀ (T : OMA.S_mo_362613.Mat2), OMA.S_mo_362613.Mat2.mul T T = OMA.S_mo_362613.Mat2.zero → ∀ m : Nat, OMA.S_mo_362613.Mat2.pow (OMA.S_mo_362613.Mat2.add OMA.S_mo_362613.Mat2.id T) m = ⟨1 + (m : Rat) * T.a, (m : Rat) * T.b, (m : Rat) * T.c, 1 + (m : Rat) * T.d⟩ := by
    intro T hN m
    simp only [OMA.S_mo_362613.Mat2.mul, OMA.S_mo_362613.Mat2.zero, OMA.S_mo_362613.Mat2.mk.injEq] at hN
    obtain ⟨n1, n2, n3, n4⟩ := hN
    induction m with
    | zero =>
      simp only [OMA.S_mo_362613.Mat2.pow, OMA.S_mo_362613.Mat2.id, OMA.S_mo_362613.Mat2.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num
    | succ m ih =>
      rw [show OMA.S_mo_362613.Mat2.pow (OMA.S_mo_362613.Mat2.add OMA.S_mo_362613.Mat2.id T) (m + 1) = OMA.S_mo_362613.Mat2.mul (OMA.S_mo_362613.Mat2.pow (OMA.S_mo_362613.Mat2.add OMA.S_mo_362613.Mat2.id T) m) (OMA.S_mo_362613.Mat2.add OMA.S_mo_362613.Mat2.id T) from rfl, ih]
      simp only [OMA.S_mo_362613.Mat2.mul, OMA.S_mo_362613.Mat2.add, OMA.S_mo_362613.Mat2.id, OMA.S_mo_362613.Mat2.mk.injEq]
      push_cast
      refine ⟨?_, ?_, ?_, ?_⟩
      · linear_combination (m : Rat) * n1
      · linear_combination (m : Rat) * n2
      · linear_combination (m : Rat) * n3
      · linear_combination (m : Rat) * n4
  have H1 : ∀ (k : Nat) (T : OMA.S_mo_362613.Mat2), 1 < k → OMA.S_mo_362613.HasHodgeTateSenWeights T k → OMA.S_mo_362613.IsHodgeTate T := by
    intro k T hk hw
    obtain ⟨ht, hd⟩ := hw
    obtain ⟨w, hw⟩ : ∃ w : Int, (w : Rat) = (k : Rat) - 1 := ⟨(k : Int) - 1, by norm_num⟩
    obtain ⟨z, hz⟩ : ∃ z : Int, (z : Rat) = 0 := ⟨0, by norm_num⟩
    have hk1 : (1 : Rat) < (k : Rat) := by exact_mod_cast hk
    rcases T with ⟨a, b, c, d⟩
    have h1 : a + d = (k : Rat) - 1 := ht
    have h2 : a * d - b * c = 0 := hd
    have hs : a + d ≠ 0 := by
      intro h0
      linarith
    unfold OMA.S_mo_362613.IsHodgeTate
    by_cases hb : b = 0
    · by_cases hc : c = 0
      · subst hb
        subst hc
        have h3 : a * d = 0 := by linarith
        rcases mul_eq_zero.mp h3 with h4 | h4
        · subst h4
          refine ⟨OMA.S_mo_362613.Mat2.id, OMA.S_mo_362613.Mat2.id, z, w, IL _, IL _, ?_⟩
          rw [hz, hw]
          simp only [OMA.S_mo_362613.Mat2.mul, OMA.S_mo_362613.Mat2.id, OMA.S_mo_362613.Mat2.diag, OMA.S_mo_362613.Mat2.mk.injEq]
          refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
        · subst h4
          refine ⟨OMA.S_mo_362613.Mat2.id, OMA.S_mo_362613.Mat2.id, w, z, IL _, IL _, ?_⟩
          rw [hz, hw]
          simp only [OMA.S_mo_362613.Mat2.mul, OMA.S_mo_362613.Mat2.id, OMA.S_mo_362613.Mat2.diag, OMA.S_mo_362613.Mat2.mk.injEq]
          refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
      · have hb' : b = a * d / c := by
          field_simp
          linarith
        subst hb'
        refine ⟨⟨a, -d, c, c⟩, ⟨1 / (a + d), d / (c * (a + d)), -1 / (a + d), a / (c * (a + d))⟩, w, z, ?_, ?_, ?_⟩
        · simp only [OMA.S_mo_362613.Mat2.mul, OMA.S_mo_362613.Mat2.id, OMA.S_mo_362613.Mat2.mk.injEq]
          refine ⟨?_, ?_, ?_, ?_⟩ <;> (field_simp <;> ring)
        · simp only [OMA.S_mo_362613.Mat2.mul, OMA.S_mo_362613.Mat2.id, OMA.S_mo_362613.Mat2.mk.injEq]
          refine ⟨?_, ?_, ?_, ?_⟩ <;> (field_simp <;> ring)
        · rw [hz, hw, ← h1]
          simp only [OMA.S_mo_362613.Mat2.mul, OMA.S_mo_362613.Mat2.diag, OMA.S_mo_362613.Mat2.mk.injEq]
          refine ⟨?_, ?_, ?_, ?_⟩ <;> (field_simp <;> ring)
    · have hc' : c = a * d / b := by
        field_simp
        linarith
      subst hc'
      refine ⟨⟨b, b, d, -a⟩, ⟨a / (b * (a + d)), 1 / (a + d), d / (b * (a + d)), -1 / (a + d)⟩, w, z, ?_, ?_, ?_⟩
      · simp only [OMA.S_mo_362613.Mat2.mul, OMA.S_mo_362613.Mat2.id, OMA.S_mo_362613.Mat2.mk.injEq]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> (field_simp <;> ring)
      · simp only [OMA.S_mo_362613.Mat2.mul, OMA.S_mo_362613.Mat2.id, OMA.S_mo_362613.Mat2.mk.injEq]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> (field_simp <;> ring)
      · rw [hz, hw, ← h1]
        simp only [OMA.S_mo_362613.Mat2.mul, OMA.S_mo_362613.Mat2.diag, OMA.S_mo_362613.Mat2.mk.injEq]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> (field_simp <;> ring)
  refine ⟨H1, ?_, ?_, ?_⟩
  · intro T hw hF
    obtain ⟨h1, h2⟩ := K1 T hw
    obtain ⟨m, hm, hp⟩ := hF
    rw [PWR T (NIL T h1 h2) m] at hp
    simp only [OMA.S_mo_362613.Mat2.id, OMA.S_mo_362613.Mat2.mk.injEq] at hp
    obtain ⟨p1, p2, p3, p4⟩ := hp
    have hm0 : (m : Rat) ≠ 0 := by
      have hm1 : (0 : Rat) < (m : Rat) := by exact_mod_cast hm
      exact ne_of_gt hm1
    have q1 : (m : Rat) * T.a = 0 := by linarith
    have q4 : (m : Rat) * T.d = 0 := by linarith
    have za : T.a = 0 := (mul_eq_zero.mp q1).resolve_left hm0
    have zb : T.b = 0 := (mul_eq_zero.mp p2).resolve_left hm0
    have zc : T.c = 0 := (mul_eq_zero.mp p3).resolve_left hm0
    have zd : T.d = 0 := (mul_eq_zero.mp q4).resolve_left hm0
    have hz : T = OMA.S_mo_362613.Mat2.zero := by
      cases T
      simp only [OMA.S_mo_362613.Mat2.zero, OMA.S_mo_362613.Mat2.mk.injEq]
      exact ⟨za, zb, zc, zd⟩
    rw [hz]
    exact HT0
  · intro T hw
    obtain ⟨h1, h2⟩ := K1 T hw
    exact ⟨Z3 T h1 h2, fun h => by rw [h]; exact HT0⟩
  · intro h
    have W : OMA.S_mo_362613.HasHodgeTateSenWeights ⟨0, 1, 0, 0⟩ 1 := by
      unfold OMA.S_mo_362613.HasHodgeTateSenWeights
      exact ⟨by norm_num [OMA.S_mo_362613.Mat2.trace], by norm_num [OMA.S_mo_362613.Mat2.det]⟩
    have TR : OMA.S_mo_362613.IsTriangulineWeight1 ⟨0, 1, 0, 0⟩ := by
      unfold OMA.S_mo_362613.IsTriangulineWeight1
      exact ⟨rfl, rfl, rfl⟩
    have e := Z3 ⟨0, 1, 0, 0⟩ (by norm_num) (by norm_num) (h ⟨0, 1, 0, 0⟩ W TR)
    norm_num [OMA.S_mo_362613.Mat2.zero] at e

end OMA.MO362613

theorem OMA.solution : type_of% @OMA.S_mo_362613.main := by
  exact OMA.MO362613.main'
