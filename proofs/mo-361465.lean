import OMAStatements.S_mo_361465
import Mathlib

namespace OMA.S_mo_361465

def num {M : Type} (A : FullPA M) : ℕ → M
  | 0 => A.zero
  | n + 1 => A.succ (num A n)

theorem num_surj {M : Type} (A : FullPA M) : Function.Surjective (num A) := by
  intro x
  refine A.induction {x | ∃ n, num A n = x} ⟨0, rfl⟩ ?_ x
  intro y hy
  obtain ⟨n, hn⟩ := hy
  refine ⟨n + 1, ?_⟩
  show A.succ (num A n) = A.succ y
  rw [hn]

theorem num_inj {M : Type} (A : FullPA M) : Function.Injective (num A) := by
  intro m
  induction m with
  | zero =>
    intro n h
    cases n with
    | zero => rfl
    | succ n =>
      have h' : A.succ (num A n) = A.zero := h.symm
      exact absurd h' (A.succ_ne_zero _)
  | succ m ih =>
    intro n h
    cases n with
    | zero =>
      have h' : A.succ (num A m) = A.zero := h
      exact absurd h' (A.succ_ne_zero _)
    | succ n =>
      have h' : A.succ (num A m) = A.succ (num A n) := h
      exact congrArg Nat.succ (ih (A.succ_injective h'))

theorem num_add {M : Type} (A : FullPA M) (a b : ℕ) :
    num A (a + b) = A.add (num A a) (num A b) := by
  induction b with
  | zero => exact (A.add_zero _).symm
  | succ b ih =>
    show A.succ (num A (a + b)) = A.add (num A a) (A.succ (num A b))
    rw [A.add_succ, ih]

theorem num_mul {M : Type} (A : FullPA M) (a b : ℕ) :
    num A (a * b) = A.mul (num A a) (num A b) := by
  induction b with
  | zero => exact (A.mul_zero _).symm
  | succ b ih =>
    show num A (a * b + a) = A.mul (num A a) (A.succ (num A b))
    rw [A.mul_succ, num_add, ih]

theorem main_exists {M₁ M₂ : Type} (A : FullPA M₁) (B : FullPA M₂) :
    Nonempty (FullPAIso A B) := by
  let eA : ℕ ≃ M₁ := Equiv.ofBijective (num A) ⟨num_inj A, num_surj A⟩
  let eB : ℕ ≃ M₂ := Equiv.ofBijective (num B) ⟨num_inj B, num_surj B⟩
  have key : ∀ n, (eA.symm.trans eB) (num A n) = num B n := by
    intro n
    show eB (eA.symm (eA n)) = num B n
    rw [Equiv.symm_apply_apply]
    rfl
  refine ⟨⟨eA.symm.trans eB, ?_, ?_, ?_, ?_⟩⟩
  · exact key 0
  · intro x
    obtain ⟨n, rfl⟩ := num_surj A x
    rw [key n]
    exact key (n + 1)
  · intro x y
    obtain ⟨m, rfl⟩ := num_surj A x
    obtain ⟨n, rfl⟩ := num_surj A y
    rw [key m, key n, ← num_add, ← num_add]
    exact key (m + n)
  · intro x y
    obtain ⟨m, rfl⟩ := num_surj A x
    obtain ⟨n, rfl⟩ := num_surj A y
    rw [key m, key n, ← num_mul, ← num_mul]
    exact key (m * n)

theorem main_unique {M₁ M₂ : Type} (A : FullPA M₁) (B : FullPA M₂) (f g : FullPAIso A B)
    (x : M₁) : f.toEquiv x = g.toEquiv x := by
  refine A.induction {x | f.toEquiv x = g.toEquiv x} ?_ ?_ x
  · show f.toEquiv A.zero = g.toEquiv A.zero
    rw [f.map_zero, g.map_zero]
  · intro y hy
    show f.toEquiv (A.succ y) = g.toEquiv (A.succ y)
    have hy' : f.toEquiv y = g.toEquiv y := hy
    rw [f.map_succ, g.map_succ, hy']

end OMA.S_mo_361465

theorem OMA.solution : type_of% @OMA.S_mo_361465.main := by
  intro M₁ M₂ A B
  exact ⟨OMA.S_mo_361465.main_exists A B,
    fun f g x => OMA.S_mo_361465.main_unique A B f g x⟩
