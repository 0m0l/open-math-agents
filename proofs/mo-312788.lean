import OMAStatements.S_mo_312788
import Mathlib
-- Credit: @pankajarm

namespace OMA.X210w6_312788

/-- The hyperbolic intersection form on `ℤ × ℤ`. -/
def hyp : ℤ × ℤ →+ ℤ × ℤ →+ ℤ :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => x.1 * y.2 + x.2 * y.1)
    (by intro a b; simp only [Prod.fst_add, Prod.snd_add]; ring))
    (by
      intro a b
      refine AddMonoidHom.ext fun y => ?_
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, Prod.fst_add, Prod.snd_add]
      ring)

theorem hyp_apply (x y : ℤ × ℤ) : hyp x y = x.1 * y.2 + x.2 * y.1 := rfl

theorem part1 : ∀ (C1 C2 C3 C4 C5 : Type)
      [AddCommGroup C1] [AddCommGroup C2] [AddCommGroup C3] [AddCommGroup C4] [AddCommGroup C5]
      (δ1 : C1 →+ C2) (δ2 : C2 →+ C3) (δ3 : C3 →+ C4) (δ4 : C4 →+ C5)
      (cup12 : C1 →+ C2 →+ C3) (cup21 : C2 →+ C1 →+ C3)
      (cup13 : C1 →+ C3 →+ C4) (cup31 : C3 →+ C1 →+ C4)
      (cup22 : C2 →+ C2 →+ C4)
      (cup23 : C2 →+ C3 →+ C5) (cup32 : C3 →+ C2 →+ C5)
      (cup1_22 : C2 →+ C2 →+ C3) (cup1_13 : C1 →+ C3 →+ C3)
      (cup1_23 : C2 →+ C3 →+ C4) (cup1_32 : C3 →+ C2 →+ C4)
      (cup1_33 : C3 →+ C3 →+ C5),
      (∀ z : C1, δ2 (δ1 z) = 0) →
      (∀ x : C2, δ3 (δ2 x) = 0) →
      (∀ z : C1, ∀ x : C2, δ3 (cup12 z x) = cup22 (δ1 z) x - cup13 z (δ2 x)) →
      (∀ x : C2, ∀ z : C1, δ3 (cup21 x z) = cup31 (δ2 x) z + cup22 x (δ1 z)) →
      (∀ x y : C2, δ4 (cup22 x y) = cup32 (δ2 x) y + cup23 x (δ2 y)) →
      (∀ x y : C2, δ3 (cup1_22 x y) = cup22 y x - cup22 x y + cup1_32 (δ2 x) y - cup1_23 x (δ2 y)) →
      (∀ z : C1, ∀ b : C3, δ3 b = 0 →
        δ3 (cup1_13 z b) = -cup13 z b - cup31 b z + cup1_23 (δ1 z) b) →
      (∀ x : C2, ∀ b : C3, δ3 b = 0 →
        δ4 (cup1_23 x b) = cup23 x b - cup32 b x + cup1_33 (δ2 x) b) →
      let P : C2 → C4 := fun x => cup22 x x + cup1_23 x (δ2 x)
      (∀ x : C2, (∃ b : C3, δ2 x = 2 • b ∧ δ3 b = 0) → ∃ w : C5, δ4 (P x) = 4 • w) ∧
      (∀ x y : C2, (∃ b : C3, δ2 x = 2 • b ∧ δ3 b = 0) →
        ∃ c : C3, ∃ d : C4, P (x + 2 • y) - P x = δ3 c + 4 • d) ∧
      (∀ x : C2, ∀ z : C1, (∃ b : C3, δ2 x = 2 • b ∧ δ3 b = 0) →
        ∃ c : C3, ∃ d : C4, P (x + δ1 z) - P x = δ3 c + 4 • d) ∧
      (∀ x : C2, (∃ b : C3, δ2 x = 2 • b ∧ δ3 b = 0) →
        ∃ d : C4, P x - cup22 x x = 2 • d) ∧
      (∀ x y : C2, δ2 x = 0 → δ2 y = 0 →
        P (x + y) - P x - P y - 2 • cup22 x y = δ3 (cup1_22 x y)) := by
  intro C1 C2 C3 C4 C5 _ _ _ _ _ δ1 δ2 δ3 δ4 cup12 cup21 cup13 cup31 cup22 cup23 cup32
    cup1_22 cup1_13 cup1_23 cup1_32 cup1_33 h1 h2 h3 h4 h5 h6 h7 h8 P
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro x ⟨b, hb, hb3⟩
    refine ⟨cup23 x b + cup1_33 b b, ?_⟩
    have e5 := h5 x x
    have e8 := h8 x b hb3
    simp only [P]
    rw [hb] at e5 e8 ⊢
    simp only [map_add, map_nsmul, AddMonoidHom.nsmul_apply] at e5 e8 ⊢
    rw [e5, e8]
    abel
  · rintro x y ⟨b, hb, hb3⟩
    refine ⟨2 • cup1_22 x y, cup22 x y - cup1_32 b y + cup1_23 x (δ2 y) + cup22 y y +
      cup1_23 y b + cup1_23 y (δ2 y), ?_⟩
    have e6 := h6 x y
    simp only [P]
    rw [hb] at e6
    simp only [map_add, map_nsmul, AddMonoidHom.nsmul_apply, AddMonoidHom.add_apply] at e6 ⊢
    rw [hb, e6]
    simp only [map_nsmul, AddMonoidHom.nsmul_apply]
    abel
  · rintro x z ⟨b, hb, hb3⟩
    refine ⟨cup21 x z + cup12 z x + cup12 z (δ1 z) + 2 • cup1_13 z b, cup13 z b, ?_⟩
    have e3 := h3 z x
    have e3' := h3 z (δ1 z)
    have e4 := h4 x z
    have e7 := h7 z b hb3
    rw [h1 z, map_zero, sub_zero] at e3'
    simp only [P]
    rw [hb] at e3 e4
    simp only [map_add, map_nsmul, AddMonoidHom.nsmul_apply, AddMonoidHom.add_apply] at e3 e4
    simp only [map_add, map_nsmul, AddMonoidHom.nsmul_apply, AddMonoidHom.add_apply, h1,
      map_zero, add_zero]
    rw [hb, e3, e3', e4, e7]
    simp only [map_nsmul, AddMonoidHom.nsmul_apply]
    abel
  · rintro x ⟨b, hb, hb3⟩
    refine ⟨cup1_23 x b, ?_⟩
    simp only [P]
    rw [hb, map_nsmul]
    abel
  · intro x y hx hy
    have e6 := h6 x y
    simp only [P]
    rw [hx, hy, map_zero, map_zero, AddMonoidHom.zero_apply, sub_zero, add_zero] at e6
    simp only [map_add, AddMonoidHom.add_apply, hx, hy, map_zero, add_zero]
    rw [e6]
    abel

theorem part2 : ∀ (C2 C3 C4 : Type) [AddCommGroup C2] [AddCommGroup C3] [AddCommGroup C4]
      (δ2 : C2 →+ C3) (δ3 : C3 →+ C4)
      (cup22 : C2 →+ C2 →+ C4) (cup1_23 : C2 →+ C3 →+ C4)
      (ev : C4 →+ ℤ) (ν2 : C2),
      (∀ c : C3, ev (δ3 c) = 0) →
      (∃ u : C2, ν2 = 2 • u) →
      (∀ x : C2, (∃ b : C3, δ2 x = 2 • b) →
        ∃ c : C3, ∃ d : C4, cup22 x x - cup22 x ν2 = δ3 c + 2 • d) →
      ∀ x : C2, (∃ b : C3, δ2 x = 2 • b) →
        let q : ZMod 4 := (ev (cup22 x x + cup1_23 x (δ2 x)) : ZMod 4)
        ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) q = 0 ∧
          ∃ k : ZMod 2, q = 2 * (k.val : ZMod 4) := by
  intro C2 C3 C4 _ _ _ δ2 δ3 cup22 cup1_23 ev ν2 hev hν hwu x hx q
  obtain ⟨u, hu⟩ := hν
  obtain ⟨b, hb⟩ := hx
  obtain ⟨c, d, hcd⟩ := hwu x ⟨b, hb⟩
  have hxx : cup22 x x = cup22 x ν2 + δ3 c + 2 • d := by rw [add_assoc, ← hcd]; abel
  set m : ℤ := ev (cup22 x u) + ev d + ev (cup1_23 x b) with hm
  have hval : ev (cup22 x x + cup1_23 x (δ2 x)) = 2 * m := by
    rw [hxx, hb, hu]
    simp only [map_add, map_nsmul, AddMonoidHom.nsmul_apply, hev, hm]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hq : q = ((2 * m : ℤ) : ZMod 4) := by
    show ((ev (cup22 x x + cup1_23 x (δ2 x)) : ℤ) : ZMod 4) = _
    rw [hval]
  refine ⟨?_, (m : ZMod 2), ?_⟩
  · rw [hq, map_intCast]
    push_cast
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]
  · rw [hq]
    have hk : (((m : ZMod 2).val : ℕ) : ℤ) = m % 2 := ZMod.val_intCast m
    have e : ((((m : ZMod 2).val : ℕ)) : ZMod 4) = ((m % 2 : ℤ) : ZMod 4) := by
      rw [← hk]; push_cast; rfl
    rw [e, show (2 : ZMod 4) * ((m % 2 : ℤ) : ZMod 4) = ((2 * (m % 2) : ℤ) : ZMod 4) by
      push_cast; ring]
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    push_cast
    omega

end OMA.X210w6_312788

open OMA.X210w6_312788 in
theorem OMA.solution : type_of% @OMA.S_mo_312788.main := by
  refine ⟨part1, part2, ?_, ?_, ?_⟩
  · refine ⟨ℤ, ℤ × ℤ, ℤ, ℤ, ℤ, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, 0, 0, 0, 0, 0, 0, 0, 0, hyp, 0, 0, 0, 0, 0, 0, 0, AddMonoidHom.id ℤ,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z; rfl
    · intro x; rfl
    · intro z x; simp [hyp_apply]
    · intro x z; simp [hyp_apply]
    · intro x y; simp
    · intro x y; simp [hyp_apply]; ring
    · intro z b _; simp
    · intro x b _; simp
    · intro c; rfl
    · intro x; rfl
    · intro x
      simp only [hyp_apply, AddMonoidHom.id_apply]
      rw [show x.1 * x.2 + x.2 * x.1 = 2 * (x.1 * x.2) by ring]
      push_cast
      rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]
    · refine ⟨(1, 0), (0, 1), ?_, ?_, ?_, ?_⟩ <;> simp [hyp_apply] <;> rfl
  · refine ⟨ℤ, ℤ, inferInstance, inferInstance, AddMonoidHom.mul, AddMonoidHom.id ℤ, 1, 1,
      ?_, ?_, ?_⟩
    · intro x
      simp only [AddMonoidHom.mul_apply, AddMonoidHom.id_apply, mul_one]
      push_cast
      generalize (x : ZMod 2) = a
      fin_cases a <;> rfl
    · simp
    · simp only [AddMonoidHom.mul_apply, AddMonoidHom.id_apply, mul_one]
      decide
  · refine ⟨ℤ, ℤ, ℤ, ℤ, ℤ, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, 0, AddMonoidHom.mulLeft 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      AddMonoidHom.mul, AddMonoidHom.mul, 0, AddMonoidHom.id ℤ,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z; simp
    · intro x; rfl
    · intro z x; simp
    · intro x z; simp
    · intro x y; simp
    · intro x y; simp; ring
    · intro z b _; simp
    · intro x b _; simp
    · intro c; rfl
    · intro x y; rfl
    · refine ⟨1, ⟨1, rfl, rfl⟩, ?_⟩
      simp
