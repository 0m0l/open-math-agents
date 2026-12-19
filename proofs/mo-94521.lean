import OMAStatements.S_mo_94521

open OMA.S_mo_94521

namespace OMA.P_mo_94521

def P : Submodule ℝ V where
  carrier := {x | x.2 = 0 ∧ x.1.imJ = 0 ∧ x.1.imK = 0}
  add_mem' := by
    rintro x y ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩
    refine ⟨?_, ?_, ?_⟩ <;> simp [h1, h2, h3, k1, k2, k3]
  zero_mem' := ⟨rfl, rfl, rfl⟩
  smul_mem' := by
    rintro c x ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩ <;> simp [h1, h2, h3]

def L : Submodule ℝ V where
  carrier := {x | x.2 = 0}
  add_mem' := by
    intro x y h k
    have h' : x.2 = 0 := h
    have k' : y.2 = 0 := k
    show (x + y).2 = 0
    simp [h', k']
  zero_mem' := by simp
  smul_mem' := by
    intro c x h
    have h' : x.2 = 0 := h
    show (c • x).2 = 0
    simp [h']

theorem hP (x : V) : x ∈ P ↔ x.2 = 0 ∧ x.1.imJ = 0 ∧ x.1.imK = 0 := Iff.rfl

theorem hL (x : V) : x ∈ L ↔ x.2 = 0 := Iff.rfl

theorem stabP : stable I P := by
  intro x hx
  obtain ⟨h1, h2, h3⟩ := (hP x).1 hx
  have i0 : I.re = 0 := rfl
  have i2 : I.imJ = 0 := rfl
  have i3 : I.imK = 0 := rfl
  refine (hP _).2 ⟨?_, ?_, ?_⟩
  · show I * x.2 = 0
    rw [h1]
    exact mul_zero I
  · show (I * x.1).imJ = 0
    rw [Quaternion.imJ_mul, h2, h3, i0, i2, i3]
    ring
  · show (I * x.1).imK = 0
    rw [Quaternion.imK_mul, h2, h3, i0, i2, i3]
    ring

theorem key (a : H) (h : ∀ b : H, b.re = 0 → dot a b = 0 → ∀ x ∈ L, ∀ y ∈ L, metric (act b x) y = 0)
    (b : H) (hb : b.re = 0) (hab : dot a b = 0) : dot b b = 0 := by
  have h1 := h b hb hab ((1 : H), (0 : H)) ((hL _).2 rfl) (b, (0 : H)) ((hL _).2 rfl)
  have h2 : metric (act b ((1 : H), (0 : H))) (b, (0 : H)) = dot b b := by
    simp [metric, act, dot]
    show (0 : ℝ) * 0 + 0 * 0 + 0 * 0 + 0 * 0 = 0
    norm_num
  rw [h2] at h1
  exact h1

end OMA.P_mo_94521

theorem OMA.solution : type_of% @OMA.S_mo_94521.main := by
  refine ⟨OMA.P_mo_94521.P, OMA.P_mo_94521.L, OMA.P_mo_94521.hP, OMA.P_mo_94521.hL,
    OMA.P_mo_94521.stabP, ?_, ?_, ?_⟩
  · refine ⟨I, ⟨rfl, by simp [dot, I]⟩, OMA.P_mo_94521.stabP, ?_⟩
    intro b hb hab x hx y hy
    obtain ⟨h1, h2, h3⟩ := (OMA.P_mo_94521.hP x).1 hx
    obtain ⟨k1, k2, k3⟩ := (OMA.P_mo_94521.hP y).1 hy
    have hbi : b.imI = 0 := by simpa [dot, I] using hab
    simp [metric, act, dot, h1, h2, h3, k1, k2, k3, hb, hbi]
    show (0 : ℝ) * 0 + 0 * 0 + 0 * 0 + 0 * 0 = 0
    norm_num
  · intro x hx
    have h1 : x.2 = 0 := (OMA.P_mo_94521.hL x).1 hx
    refine (OMA.P_mo_94521.hL _).2 ?_
    simp [act, h1]
  · rintro ⟨a, ⟨ha0, ha1⟩, -, h⟩
    have e1 : (0 : ℝ) * 0 + a.imJ * a.imJ + (-a.imI) * (-a.imI) + 0 * 0 = 0 :=
      OMA.P_mo_94521.key a h ⟨0, a.imJ, -a.imI, 0⟩ rfl
        (show a.re * 0 + a.imI * a.imJ + a.imJ * (-a.imI) + a.imK * 0 = 0 by ring)
    have e2 : (0 : ℝ) * 0 + 0 * 0 + a.imK * a.imK + (-a.imJ) * (-a.imJ) = 0 :=
      OMA.P_mo_94521.key a h ⟨0, 0, a.imK, -a.imJ⟩ rfl
        (show a.re * 0 + a.imI * 0 + a.imJ * a.imK + a.imK * (-a.imJ) = 0 by ring)
    have e3 : (0 : ℝ) * 0 + a.imK * a.imK + 0 * 0 + (-a.imI) * (-a.imI) = 0 :=
      OMA.P_mo_94521.key a h ⟨0, a.imK, 0, -a.imI⟩ rfl
        (show a.re * 0 + a.imI * a.imK + a.imJ * 0 + a.imK * (-a.imI) = 0 by ring)
    have e4 : a.re * a.re + a.imI * a.imI + a.imJ * a.imJ + a.imK * a.imK = 1 := ha1
    rw [ha0] at e4
    nlinarith [e1, e2, e3, e4]
