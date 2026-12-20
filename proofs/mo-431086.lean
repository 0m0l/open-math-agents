import OMAStatements.S_mo_431086
import Mathlib

-- Problem: mo-431086
-- Upstream: https://mathoverflow.net/questions/431086
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_431086
open OMA.S_mo_431086

lemma solve {R : Type} [CommRing R] (n i a : R) (h : n * i = 1) :
    ∃ x : R, a + n * x = 0 ∧ ∀ y, a + n * y = 0 → y = x := by
  refine ⟨i * -a, by rw [← mul_assoc, h, one_mul, add_neg_cancel], ?_⟩
  intro y hy
  rw [← eq_neg_of_add_eq_zero_right hy, ← mul_assoc, mul_comm i, h, one_mul]

lemma jac {V : Type} [AddCommGroup V] (F : NonCommFGL3 V) (x y z : V) :
    fglBracket F (fglBracket F x y) z +
    fglBracket F (fglBracket F y z) x +
    fglBracket F (fglBracket F z x) y = 0 := by
  have l (a b c : V) : F.B (a - b) c = F.B a c - F.B b c := by
    rw [eq_sub_iff_add_eq, ← F.B_add_left, sub_add_cancel]
  have r (a b c : V) : F.B a (b - c) = F.B a b - F.B a c := by
    rw [eq_sub_iff_add_eq, ← F.B_add_right, sub_add_cancel]
  have e (a b c : V) := eq_add_of_sub_eq (F.assoc_111 a b c)
  simp only [fglBracket, l, r, e]
  rw [F.P12_symm x y z, F.P12_symm y z x, F.P12_symm z x y,
    F.P21_symm x y z, F.P21_symm y z x, F.P21_symm z x y]
  abel

variable {R L : Type} [CommRing R] [AddCommGroup L] [Module R L]

lemma skew (A : LieAlg R L) (x y : L) : A.bracket x y = -A.bracket y x := by
  have h := A.alt (x + y)
  rw [A.add_left, A.add_right, A.add_right, A.alt, A.alt, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

lemma scale (h t : R) (ht : 3 * t = 1) (X Y Z : L) (hj : X + Y + Z = 0) :
    h • h • X - h • h • (-Y) =
      (h * h * t) • (X - Z) - (h * h * t) • (Z - Y) := by
  rw [smul_neg, smul_neg, sub_neg_eq_add, ← smul_add, ← smul_add, smul_smul, ← smul_sub,
    eq_neg_of_add_eq_zero_right hj]
  have e : X - -(X + Y) - (-(X + Y) - Y) = (3 : R) • (X + Y) := by
    rw [show (3 : R) = 1 + 1 + 1 by ring, add_smul, add_smul, one_smul]
    abel
  rw [e, smul_smul, mul_assoc (h * h), mul_comm t, ht, mul_one]

def bch (A : LieAlg R L) (h t : R) (ht : 3 * t = 1) : NonCommFGL3 L where
  B x y := h • A.bracket x y
  B_add_left := by intros; rw [A.add_left, smul_add]
  B_add_right := by intros; rw [A.add_right, smul_add]
  P12 x y z := (h * h * t) •
    (A.bracket (A.bracket x y) z + A.bracket (A.bracket x z) y)
  P12_symm := by intros; rw [add_comm]
  P21 x y z := (h * h * t) •
    (A.bracket (A.bracket z x) y + A.bracket (A.bracket z y) x)
  P21_symm := by intros; rw [add_comm]
  assoc_111 := by
    intro x y z
    have rev (a b c : L) : A.bracket (A.bracket a b) c =
        -A.bracket (A.bracket b a) c := by
      rw [skew A a b, ← neg_one_smul R (A.bracket b a), A.smul_left, neg_one_smul]
    rw [A.smul_left, A.smul_right, skew A x (A.bracket y z), rev x z y, rev z y x,
      ← sub_eq_add_neg, ← sub_eq_add_neg]
    exact scale h t ht _ _ _ (A.jacobi x y z)

end OMA.Aux_mo_431086

open OMA.S_mo_431086 OMA.Aux_mo_431086

theorem OMA.solution : type_of% @OMA.S_mo_431086.main := by
  refine ⟨?_, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_, ?_⟩
  · rintro R _ ⟨h, hh⟩ ⟨t, ht⟩ F
    obtain ⟨x, hx, ux⟩ := solve 2 h (1 * F.a) hh
    obtain ⟨y, hy, uy⟩ := solve 3 t (1 * F.b + 2 * F.a * x) ht
    refine ⟨x, y, ⟨⟨1, one_mul _⟩, hx, hy⟩, ?_⟩
    rintro a b ⟨_, ha, hb⟩
    obtain rfl := ux a ha
    exact ⟨rfl, uy b hb⟩
  · decide
  · rintro ⟨u, a, b, ⟨v, hv⟩, ha, _⟩
    cases u <;> cases v <;> cases a <;> contradiction
  · decide
  · rintro ⟨u, a, b, ⟨v, hv⟩, _, hb⟩
    simp only [cubicF3FGL3, mul_zero, zero_mul, mul_one,
      show (3 : F3) = 0 by rfl, add_zero] at hb
    rw [hb, zero_mul] at hv
    contradiction
  · intro V _ F
    refine ⟨?_, ?_, ?_, ?_, jac F, ?_⟩
    · intros
      rw [fglBracket, F.B_add_left, F.B_add_right, fglBracket, fglBracket]
      abel
    · intros
      rw [fglBracket, F.B_add_left, F.B_add_right, fglBracket, fglBracket]
      abel
    · intro x
      exact sub_self _
    · intros
      unfold fglBracket
      abel
    · intro G S hs hg x y
      rw [fglBracket, hg, hg, hs x y, add_sub_add_right_eq_sub, fglBracket]
  · rintro R L _ _ _ ⟨h, hh⟩ ⟨t, ht⟩ A
    refine ⟨bch A h t ht, ?_, ?_⟩
    · intro x y
      change h • A.bracket x y - h • A.bracket y x = _
      rw [skew A y x, smul_neg, sub_neg_eq_add, ← add_smul, ← two_mul, hh, one_smul]
    · intro ha
      simp [bch, ha]
