import OMAStatements.S_mo_288338
import Mathlib

open OMA.S_mo_288338

namespace OMA.P_mo_288338

instance instAssoc (V : F2Space) : Std.Associative V.add := ⟨V.add_assoc⟩
instance instComm (V : F2Space) : Std.Commutative V.add := ⟨V.add_comm⟩

instance instDecEqF2 (n : Nat) : DecidableEq (f2VecSpace n).Carrier :=
  inferInstanceAs (DecidableEq (Fin n → Bool))

theorem add_zero' (V : F2Space) (x : V.Carrier) : V.add x V.zero = x := by
  rw [V.add_comm, V.zero_add]

theorem add_eq_zero_iff' (V : F2Space) (x y : V.Carrier) : V.add x y = V.zero ↔ x = y := by
  constructor
  · intro h
    have : V.add (V.add x y) y = x := by rw [V.add_assoc, V.add_self, add_zero']
    rw [h, V.zero_add] at this
    exact this.symm
  · rintro rfl; exact V.add_self x

theorem key (V : F2Space) (P Q X Y : V.Carrier) (h : V.add P Q = V.add X Y) :
    (P = Q ↔ X = Y) := by
  rw [← add_eq_zero_iff' V P Q, ← add_eq_zero_iff' V X Y, h]

theorem smul_false (V : F2Space) (v : V.Carrier) : f2Smul V false v = V.zero := rfl
theorem smul_true (V : F2Space) (v : V.Carrier) : f2Smul V true v = v := rfl

theorem smul_add (V : F2Space) (c : Bool) (x y : V.Carrier) :
    f2Smul V c (V.add x y) = V.add (f2Smul V c x) (f2Smul V c y) := by
  cases c
  · rw [smul_false, smul_false, smul_false, V.add_self]
  · rfl

theorem part1a (V : F2Space) (I : Type) (S : RybaAxisSystem V I) (lam : I → V.Carrier → V.Carrier) (t : I) :
      rybaMul S lam t t = V.zero ↔
      lam t (S.axis t) = f2Smul V (S.form.B (S.axis t) (S.axis t)) (S.axis t) := by
  unfold rybaMul
  rw [S.axis_fixed, V.add_self, V.zero_add, add_eq_zero_iff', eq_comm]

theorem part1b (V : F2Space) (I : Type) (S : RybaAxisSystem V I) (lam : I → V.Carrier → V.Carrier) (t t' : I) :
      rybaMul S lam t t' = rybaMul S lam t' t ↔
      V.add (lam t (S.axis t')) (lam t' (S.axis t)) =
        V.add (V.add (V.add (S.act t (S.axis t')) (S.act t' (S.axis t)))
                     (V.add (S.axis t') (S.axis t)))
              (f2Smul V (S.form.B (S.axis t') (S.axis t)) (V.add (S.axis t) (S.axis t'))) := by
  unfold rybaMul
  rw [S.form.symm (S.axis t) (S.axis t'), smul_add]
  generalize S.act t (S.axis t') = A'
  generalize S.act t' (S.axis t) = A
  generalize lam t (S.axis t') = L'
  generalize lam t' (S.axis t) = L
  generalize f2Smul V (S.form.B (S.axis t') (S.axis t)) (S.axis t) = c1
  generalize f2Smul V (S.form.B (S.axis t') (S.axis t)) (S.axis t') = c2
  apply key
  ac_rfl

theorem part2 (V : F2Space) (I : Type) (S : RybaAxisSystem V I) :
      ((∀ t, rybaMul S (zeroLam V I) t t = V.zero) ∧
       (∀ t t', rybaMul S (zeroLam V I) t t' = rybaMul S (zeroLam V I) t' t)) ↔
      ((∀ t, f2Smul V (S.form.B (S.axis t) (S.axis t)) (S.axis t) = V.zero) ∧
       (∀ t t',
         (S.form.B (S.axis t) (S.axis t') = false →
           V.add (S.act t (S.axis t')) (S.axis t') = V.add (S.act t' (S.axis t)) (S.axis t)) ∧
         (S.form.B (S.axis t) (S.axis t') = true →
           S.act t (S.axis t') = S.act t' (S.axis t)))) := by
  apply and_congr
  · apply forall_congr'
    intro t
    rw [part1a]
    simp only [zeroLam]
    exact eq_comm
  · apply forall_congr'; intro t
    apply forall_congr'; intro t'
    rw [part1b]
    simp only [zeroLam]
    rw [V.add_self, S.form.symm (S.axis t') (S.axis t)]
    generalize S.act t (S.axis t') = A'
    generalize S.act t' (S.axis t) = A
    generalize S.axis t' = a'
    generalize S.axis t = a
    cases S.form.B a a'
    · simp only [smul_false, add_zero', Bool.false_eq_true, false_implies, and_true,
        forall_const]
      rw [eq_comm]
      apply key
      rw [add_zero']
      ac_rfl
    · simp only [smul_true, Bool.true_eq_false, false_implies, true_and, forall_const]
      rw [V.add_comm a a', V.add_assoc _ (V.add a' a) (V.add a' a), V.add_self, add_zero', eq_comm]
      exact add_eq_zero_iff' V A' A

def v3 (a b c : Bool) : Fin 3 → Bool := fun i =>
  if i.val = 0 then a else if i.val = 1 then b else c

def v4 (a b c d : Bool) : Fin 4 → Bool := fun i =>
  if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else d

theorem eta3 (x : Fin 3 → Bool) : x = v3 (x 0) (x 1) (x 2) := by
  funext i; fin_cases i <;> rfl

theorem eta4 (x : Fin 4 → Bool) : x = v4 (x 0) (x 1) (x 2) (x 3) := by
  funext i; fin_cases i <;> rfl

theorem all3 {P : (Fin 3 → Bool) → Prop} (h : ∀ a b c, P (v3 a b c)) : ∀ x, P x := by
  intro x; rw [eta3 x]; exact h _ _ _

theorem all4 {P : (Fin 4 → Bool) → Prop} (h : ∀ a b c d, P (v4 a b c d)) : ∀ x, P x := by
  intro x; rw [eta4 x]; exact h _ _ _ _

theorem all3_2 {P : (Fin 3 → Bool) → (Fin 3 → Bool) → Prop}
    (h : ∀ a b c a' b' c', P (v3 a b c) (v3 a' b' c')) : ∀ x y, P x y := by
  intro x y; rw [eta3 x, eta3 y]; exact h _ _ _ _ _ _

theorem all4_2 {P : (Fin 4 → Bool) → (Fin 4 → Bool) → Prop}
    (h : ∀ a b c d a' b' c' d', P (v4 a b c d) (v4 a' b' c' d')) : ∀ x y, P x y := by
  intro x y; rw [eta4 x, eta4 y]; exact h _ _ _ _ _ _ _ _

theorem allt3_2 {P : Fin 3 → (Fin 3 → Bool) → (Fin 3 → Bool) → Prop}
    (h : ∀ t a b c a' b' c', P t (v3 a b c) (v3 a' b' c')) : ∀ t x y, P t x y := by
  intro t x y; rw [eta3 x, eta3 y]; exact h _ _ _ _ _ _ _

theorem allt4_2 {P : Fin 4 → (Fin 4 → Bool) → (Fin 4 → Bool) → Prop}
    (h : ∀ t a b c d a' b' c' d', P t (v4 a b c d) (v4 a' b' c' d')) : ∀ t x y, P t x y := by
  intro t x y; rw [eta4 x, eta4 y]; exact h _ _ _ _ _ _ _ _ _

abbrev M3 := rybaMul s3System (zeroLam (f2VecSpace 3) (Fin 3))
abbrev M4 := rybaMul d8System d8DirectLam

theorem s3_comm : ∀ x y, extMul M3 x y = extMul M3 y x := by
  apply all3_2; beta_reduce; decide +kernel
theorem s3_alt : ∀ x, extMul M3 x x = (fun _ => false : Fin 3 → Bool) := by
  apply all3; beta_reduce; decide +kernel
theorem s3_eqv : ∀ t x y, (fun i => extMul M3 x y (s3Swap t i)) =
    extMul M3 (fun i => x (s3Swap t i)) (fun i => y (s3Swap t i)) := by
  apply allt3_2; beta_reduce; decide +kernel
theorem s3_img : ∀ x y, extMul M3 x y = (fun _ => false : Fin 3 → Bool) ∨ extMul M3 x y = v3 true true true := by
  apply all3_2; beta_reduce; decide +kernel
theorem s3_ann : ∀ z, extMul M3 (fun _ => false : Fin 3 → Bool) z = (fun _ => false : Fin 3 → Bool) ∧
    extMul M3 (v3 true true true) z = (fun _ => false : Fin 3 → Bool) := by
  apply all3; beta_reduce; decide +kernel
theorem s3_nil : ∀ x y z, extMul M3 (extMul M3 x y) z = (fun _ => false : Fin 3 → Bool) := by
  intro x y z
  rcases s3_img x y with h | h <;> rw [h]
  · exact (s3_ann z).1
  · exact (s3_ann z).2

theorem d8_comm : ∀ x y, extMul M4 x y = extMul M4 y x := by
  apply all4_2; beta_reduce; decide +kernel
theorem d8_alt : ∀ x, extMul M4 x x = (fun _ => false : Fin 4 → Bool) := by
  apply all4; beta_reduce; decide +kernel
theorem d8_eqv : ∀ t x y, (fun i => extMul M4 x y (d8Refl t i)) =
    extMul M4 (fun i => x (d8Refl t i)) (fun i => y (d8Refl t i)) := by
  apply allt4_2; beta_reduce; decide +kernel
theorem d8_img : ∀ x y, extMul M4 x y = (fun _ => false : Fin 4 → Bool) ∨
    extMul M4 x y = v4 true true true true := by
  apply all4_2; beta_reduce; decide +kernel
theorem d8_ann : ∀ z, extMul M4 (fun _ => false : Fin 4 → Bool) z = (fun _ => false : Fin 4 → Bool) ∧
    extMul M4 (v4 true true true true) z = (fun _ => false : Fin 4 → Bool) := by
  apply all4; beta_reduce; decide +kernel
theorem d8_nil : ∀ x y z, extMul M4 (extMul M4 x y) z = (fun _ => false : Fin 4 → Bool) := by
  intro x y z
  rcases d8_img x y with h | h <;> rw [h]
  · exact (d8_ann z).1
  · exact (d8_ann z).2

end OMA.P_mo_288338

open OMA.P_mo_288338 in
theorem OMA.solution : type_of% @OMA.S_mo_288338.main := by
  refine ⟨part1a, part1b, part2, ?_, ?_⟩
  · exact ⟨s3_comm, s3_alt, s3_eqv, s3_nil, by decide +kernel⟩
  · refine ⟨⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide +kernel⟩, ?_⟩
    exact ⟨d8_comm, d8_alt, d8_eqv, d8_nil, by decide +kernel⟩
