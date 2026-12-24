import OMAStatements.S_mo_361465

open OMA.S_mo_361465

namespace PAHelpers

variable {M : Type} (A : FullPA M)

lemma ind (P : M → Prop) (hz : P A.zero)
    (hs : ∀ x, P x → P (A.succ x)) : ∀ x, P x :=
  A.induction {x | P x} hz hs

def num : ℕ → M
  | 0 => A.zero
  | n + 1 => A.succ (num n)

lemma bij : Function.Bijective (num A) := by
  constructor
  · intro m n h
    induction m generalizing n with
    | zero =>
      cases n with
      | zero => rfl
      | succ n => exact (A.succ_ne_zero (num A n) h.symm).elim
    | succ m ih =>
      cases n with
      | zero => exact (A.succ_ne_zero (num A m) h).elim
      | succ n => exact congrArg Nat.succ (ih (A.succ_injective h))
  · refine ind A (fun x => ∃ n, num A n = x) ⟨0, rfl⟩ ?_
    rintro x ⟨n, rfl⟩
    exact ⟨n + 1, rfl⟩

noncomputable def enumPA : ℕ ≃ M := Equiv.ofBijective (num A) (bij A)

end PAHelpers

open PAHelpers

theorem OMA.solution : type_of% @OMA.S_mo_361465.main := by
  intro M N A B
  constructor
  · let e := (enumPA A).symm.trans (enumPA B)
    have he (n : ℕ) : e (num A n) = num B n := by
      change enumPA B ((enumPA A).symm (enumPA A n)) = enumPA B n
      rw [Equiv.symm_apply_apply]
    have hz : e A.zero = B.zero := he 0
    have hs (x : M) : e (A.succ x) = B.succ (e x) := by
      obtain ⟨n, rfl⟩ := (bij A).2 x
      rw [he]
      exact he (n + 1)
    have ha (x : M) : ∀ y, e (A.add x y) = B.add (e x) (e y) := by
      refine ind A (fun y => e (A.add x y) = B.add (e x) (e y)) ?_ ?_
      · rw [A.add_zero, hz, B.add_zero]
      · intro y ih
        rw [A.add_succ, hs, ih, hs, B.add_succ]
    refine ⟨⟨e, hz, hs, ha, ?_⟩⟩
    intro x
    refine ind A (fun y => e (A.mul x y) = B.mul (e x) (e y)) ?_ ?_
    · rw [A.mul_zero, hz, B.mul_zero]
    · intro y ih
      rw [A.mul_succ, ha, ih, hs, B.mul_succ]
  · intro f g
    refine ind A (fun x => f.toEquiv x = g.toEquiv x) (f.map_zero.trans g.map_zero.symm) ?_
    intro x ih
    rw [f.map_succ, g.map_succ, ih]
