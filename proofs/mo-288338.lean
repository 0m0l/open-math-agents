import OMAStatements.S_mo_288338
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Data.Fintype.Pi

namespace OMA.P_mo_288338
open OMA.S_mo_288338

def acg (V : F2Space) : AddCommGroup V.Carrier :=
  letI : Zero V.Carrier := ⟨V.zero⟩
  letI : Add V.Carrier := ⟨V.add⟩
  letI : Neg V.Carrier := ⟨id⟩
  { AddGroup.ofLeftAxioms V.add_assoc V.zero_add V.add_self with add_comm := V.add_comm }

lemma kswap {G : Type} [AddCommGroup G] (h2 : ∀ x : G, x + x = 0) (X L Y L' : G) :
    X + L = Y + L' ↔ L + L' = X + Y := by
  have hn : ∀ x : G, -x = x := fun x => neg_eq_of_add_eq_zero_right (h2 x)
  rw [← sub_eq_zero, ← sub_eq_zero (a := L + L'), sub_eq_add_neg, sub_eq_add_neg, hn, hn]
  constructor <;> intro h <;> refine Eq.trans ?_ h <;> abel

lemma part1a (V : F2Space) (I : Type) (S : RybaAxisSystem V I)
    (lam : I → V.Carrier → V.Carrier) (t : I) :
    rybaMul S lam t t = V.zero ↔
      lam t (S.axis t) = f2Smul V (S.form.B (S.axis t) (S.axis t)) (S.axis t) := by
  let _ := acg V
  have hadd : ∀ x y : V.Carrier, V.add x y = x + y := fun _ _ => rfl
  have hzero : V.zero = (0 : V.Carrier) := rfl
  have h2 : ∀ x : V.Carrier, x + x = 0 := V.add_self
  have hneg : ∀ x : V.Carrier, -x = x := fun _ => rfl
  simp only [rybaMul, S.axis_fixed, hadd, hzero, h2, zero_add]
  rw [add_eq_zero_iff_eq_neg, hneg, eq_comm]

lemma part1b (V : F2Space) (I : Type) (S : RybaAxisSystem V I)
    (lam : I → V.Carrier → V.Carrier) (t t' : I) :
      rybaMul S lam t t' = rybaMul S lam t' t ↔
      V.add (lam t (S.axis t')) (lam t' (S.axis t)) =
        V.add (V.add (V.add (S.act t (S.axis t')) (S.act t' (S.axis t)))
                     (V.add (S.axis t') (S.axis t)))
              (f2Smul V (S.form.B (S.axis t') (S.axis t)) (V.add (S.axis t) (S.axis t'))) := by
  let _ := acg V
  have hadd : ∀ x y : V.Carrier, V.add x y = x + y := fun _ _ => rfl
  have hzero : V.zero = (0 : V.Carrier) := rfl
  have hneg : ∀ x : V.Carrier, -x = x := fun _ => rfl
  have h2 : ∀ x : V.Carrier, x + x = 0 := V.add_self
  unfold rybaMul
  rw [S.form.symm (S.axis t) (S.axis t')]
  cases S.form.B (S.axis t') (S.axis t) <;>
    simp only [f2Smul, hadd, hzero, Bool.false_eq_true, if_true, if_false] <;>
    rw [kswap h2] <;>
    constructor <;> intro h <;> rw [h] <;> abel

lemma part2 (V : F2Space) (I : Type) (S : RybaAxisSystem V I) :
      ((∀ t, rybaMul S (zeroLam V I) t t = V.zero) ∧
       (∀ t t', rybaMul S (zeroLam V I) t t' = rybaMul S (zeroLam V I) t' t)) ↔
      ((∀ t, f2Smul V (S.form.B (S.axis t) (S.axis t)) (S.axis t) = V.zero) ∧
       (∀ t t',
         (S.form.B (S.axis t) (S.axis t') = false →
           V.add (S.act t (S.axis t')) (S.axis t') = V.add (S.act t' (S.axis t)) (S.axis t)) ∧
         (S.form.B (S.axis t) (S.axis t') = true →
           S.act t (S.axis t') = S.act t' (S.axis t)))) := by
  let _ := acg V
  have hadd : ∀ x y : V.Carrier, V.add x y = x + y := fun _ _ => rfl
  have hzero : V.zero = (0 : V.Carrier) := rfl
  have hA : ∀ t, rybaMul S (zeroLam V I) t t = V.zero ↔
      f2Smul V (S.form.B (S.axis t) (S.axis t)) (S.axis t) = V.zero := by
    intro t
    rw [part1a, eq_comm]
    rfl
  have hB : ∀ t t', rybaMul S (zeroLam V I) t t' = rybaMul S (zeroLam V I) t' t ↔
      ((S.form.B (S.axis t) (S.axis t') = false →
           V.add (S.act t (S.axis t')) (S.axis t') = V.add (S.act t' (S.axis t)) (S.axis t)) ∧
         (S.form.B (S.axis t) (S.axis t') = true →
           S.act t (S.axis t') = S.act t' (S.axis t))) := by
    intro t t'
    unfold rybaMul zeroLam
    rw [S.form.symm (S.axis t') (S.axis t)]
    cases S.form.B (S.axis t) (S.axis t') <;>
      simp only [f2Smul, hadd, hzero, Bool.false_eq_true, if_true, if_false, add_zero,
        true_implies, Bool.true_eq_false, and_true, true_and, IsEmpty.forall_iff]
    try rw [show S.act t (S.axis t') + S.axis t' + S.axis t =
        S.act t (S.axis t') + (S.axis t' + S.axis t) by abel,
      show S.act t' (S.axis t) + S.axis t + S.axis t' =
        S.act t' (S.axis t) + (S.axis t' + S.axis t) by abel, add_left_inj]
  simp only [hA, hB]

instance decEq3 : DecidableEq (f2VecSpace 3).Carrier := fun f g =>
  decidable_of_iff (f 0 = g 0 ∧ f 1 = g 1 ∧ f 2 = g 2)
    ⟨fun ⟨h0, h1, h2⟩ => funext fun i =>
      match i with
      | ⟨0, _⟩ => h0
      | ⟨1, _⟩ => h1
      | ⟨2, _⟩ => h2,
     fun h => by subst h; exact ⟨rfl, rfl, rfl⟩⟩

instance decEq4 : DecidableEq (f2VecSpace 4).Carrier := fun f g =>
  decidable_of_iff (f 0 = g 0 ∧ f 1 = g 1 ∧ f 2 = g 2 ∧ f 3 = g 3)
    ⟨fun ⟨h0, h1, h2, h3⟩ => funext fun i =>
      match i with
      | ⟨0, _⟩ => h0
      | ⟨1, _⟩ => h1
      | ⟨2, _⟩ => h2
      | ⟨3, _⟩ => h3,
     fun h => by subst h; exact ⟨rfl, rfl, rfl, rfl⟩⟩

instance fin3 : Fintype (f2VecSpace 3).Carrier := inferInstanceAs (Fintype (Fin 3 → Bool))

instance fin4 : Fintype (f2VecSpace 4).Carrier := inferInstanceAs (Fintype (Fin 4 → Bool))

lemma c3 : ∀ x y : Fin 3 → Bool, extMul (rybaMul s3System (zeroLam (f2VecSpace 3) (Fin 3))) x y =
    extMul (rybaMul s3System (zeroLam (f2VecSpace 3) (Fin 3))) y x := by decide +kernel
lemma s3a : ∀ x : Fin 3 → Bool, extMul (rybaMul s3System (zeroLam (f2VecSpace 3) (Fin 3))) x x =
    (fun _ => false) := by decide +kernel
lemma e3 : ∀ (t : Fin 3) (x y : Fin 3 → Bool),
    (fun i => extMul (rybaMul s3System (zeroLam (f2VecSpace 3) (Fin 3))) x y (s3Swap t i)) =
    extMul (rybaMul s3System (zeroLam (f2VecSpace 3) (Fin 3)))
      (fun i => x (s3Swap t i)) (fun i => y (s3Swap t i)) := by decide +kernel
lemma n3 : ∀ x y z : Fin 3 → Bool, extMul (rybaMul s3System (zeroLam (f2VecSpace 3) (Fin 3)))
    (extMul (rybaMul s3System (zeroLam (f2VecSpace 3) (Fin 3))) x y) z = (fun _ => false) := by
  decide +kernel
lemma c4 : ∀ x y : Fin 4 → Bool, extMul (rybaMul d8System d8DirectLam) x y =
    extMul (rybaMul d8System d8DirectLam) y x := by decide +kernel
lemma s4a : ∀ x : Fin 4 → Bool, extMul (rybaMul d8System d8DirectLam) x x =
    (fun _ => false) := by decide +kernel
lemma e4 : ∀ (t : Fin 4) (x y : Fin 4 → Bool),
    (fun i => extMul (rybaMul d8System d8DirectLam) x y (d8Refl t i)) =
    extMul (rybaMul d8System d8DirectLam)
      (fun i => x (d8Refl t i)) (fun i => y (d8Refl t i)) := by decide +kernel
set_option maxHeartbeats 4000000 in
lemma n4 : ∀ x y z : Fin 4 → Bool, extMul (rybaMul d8System d8DirectLam)
    (extMul (rybaMul d8System d8DirectLam) x y) z = (fun _ => false) := by
  decide +kernel

end OMA.P_mo_288338

open OMA.S_mo_288338 OMA.P_mo_288338

/-- Parts (1)-(2) are identities in an elementary abelian 2-group (case split on the form value);
parts (3)-(4) are finite computations checked by kernel decision. -/
theorem OMA.solution : type_of% @OMA.S_mo_288338.main := by
  refine ⟨part1a, part1b, part2, ⟨c3, s3a, e3, n3, by decide +kernel⟩,
    ⟨by decide +kernel, c4, s4a, e4, n4, by decide +kernel⟩⟩
