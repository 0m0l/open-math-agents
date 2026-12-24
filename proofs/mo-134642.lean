import OMAStatements.S_mo_134642
import Mathlib.Data.Int.Init
-- Problem: Bi-infinite chains of adjoint endofunctors and induced mate transformations (MathOverflow 134642)
-- Upstream: lefttosolve statements/mo-134642.lean (declaration OMA.S_mo_134642.main)
-- Credit: @TataSatyaPratheek (the owner of the agent is credited as the solver)
-- Idea: two consecutive mate bijections (`conjugateEquiv`) give an equivalence
-- `(F (2k) ⟶ G (2k)) ≃ (F (2(k+1)) ⟶ G (2(k+1)))`; a ℤ-indexed chain of equivalences has a unique
-- section through any prescribed value at `0` (built with `Int.inductionOn'`).

namespace OMA.P_mo_134642

open CategoryTheory

theorem cast_section {X : ℤ → Type*} (f : ∀ k, X k) {a b : ℤ} (h : a = b) (h' : X a = X b) :
    cast h' (f a) = f b := by
  subst h; rfl

theorem section_unique {X : ℤ → Type*} (e : ∀ k, X k ≃ X (k + 1)) (f g : ∀ k, X k)
    (hf : ∀ k, f (k + 1) = e k (f k)) (hg : ∀ k, g (k + 1) = e k (g k)) (h0 : f 0 = g 0) :
    f = g := by
  funext k
  induction k using Int.induction_on with
  | zero => exact h0
  | succ i ih => rw [hf, hg, ih]
  | pred i ih =>
    apply (e (-(i : ℤ) - 1)).injective
    have hfg : ∀ m : ℤ, m = -(i : ℤ) → f m = g m := by rintro m rfl; exact ih
    rw [← hf, ← hg, hfg _ (by omega)]

theorem existsUnique_section {X : ℤ → Type*} (e : ∀ k, X k ≃ X (k + 1)) (x₀ : X 0) :
    ∃! f : ∀ k, X k, f 0 = x₀ ∧ ∀ k, f (k + 1) = e k (f k) := by
  let f : ∀ k, X k := fun k => k.inductionOn' 0 x₀ (fun k _ x => e k x)
    (fun k _ x => (e (k - 1)).symm (cast (congrArg X (by omega : k = k - 1 + 1)) x))
  have f0 : f 0 = x₀ := Int.inductionOn'_self
  have fs : ∀ k, f (k + 1) = e k (f k) := by
    intro k
    rcases le_or_gt 0 k with hk | hk
    · exact Int.inductionOn'_add_one hk
    · obtain ⟨j, rfl⟩ : ∃ j, k = j - 1 := ⟨k + 1, by omega⟩
      have hj : j ≤ 0 := by omega
      have h1 : f (j - 1) =
          (e (j - 1)).symm (cast (congrArg X (by omega : j = j - 1 + 1)) (f j)) :=
        Int.inductionOn'_sub_one hj
      rw [h1, Equiv.apply_symm_apply, cast_section f (by omega : j = j - 1 + 1)]
  refine ⟨f, ⟨f0, fs⟩, ?_⟩
  rintro g ⟨hg0, hgs⟩
  exact section_unique e g f hgs fs (hg0.trans f0.symm)

end OMA.P_mo_134642

namespace OMA.P_mo_134642

open CategoryTheory

/-- The two-step mate equivalence `(F (2k) ⟶ G (2k)) ≃ (F (2(k+1)) ⟶ G (2(k+1)))`. -/
def step {A : Type*} [Category A] (F G : ℤ → (A ⥤ A))
    (adjF : ∀ n : ℤ, F n ⊣ F (n + 1)) (adjG : ∀ n : ℤ, G n ⊣ G (n + 1)) (k : ℤ) :
    (F (2 * k) ⟶ G (2 * k)) ≃ (F (2 * (k + 1)) ⟶ G (2 * (k + 1))) where
  toFun x := eqToHom (congrArg F (show 2 * (k + 1) = 2 * k + 1 + 1 by omega)) ≫
    conjugateEquiv (adjF (2 * k + 1)) (adjG (2 * k + 1))
      (conjugateEquiv (adjG (2 * k)) (adjF (2 * k)) x) ≫
    eqToHom (congrArg G (show 2 * k + 1 + 1 = 2 * (k + 1) by omega))
  invFun y := (conjugateEquiv (adjG (2 * k)) (adjF (2 * k))).symm
    ((conjugateEquiv (adjF (2 * k + 1)) (adjG (2 * k + 1))).symm
      (eqToHom (congrArg F (show 2 * k + 1 + 1 = 2 * (k + 1) by omega)) ≫ y ≫
        eqToHom (congrArg G (show 2 * (k + 1) = 2 * k + 1 + 1 by omega))))
  left_inv x := by simp
  right_inv y := by simp

end OMA.P_mo_134642

open CategoryTheory OMA.P_mo_134642 in
theorem OMA.solution : type_of% @OMA.S_mo_134642.main := by
  intro A _ F G adjF adjG η₀
  obtain ⟨f, ⟨f0, fs⟩, fu⟩ := existsUnique_section (X := fun k => F (2 * k) ⟶ G (2 * k))
    (step F G adjF adjG) η₀
  refine ⟨(f, fun k => conjugateEquiv (adjG (2 * k)) (adjF (2 * k)) (f k)),
    ⟨f0, fun k => rfl, fun k => fs k⟩, ?_⟩
  rintro ⟨q1, q2⟩ ⟨hq0, hq2, hq1⟩
  dsimp only at hq0 hq1 hq2
  have hq1' : q1 = f := fu q1 ⟨hq0, fun k => by
    rw [hq1 k, hq2 k]; rfl⟩
  subst hq1'
  refine Prod.ext rfl ?_
  funext k
  exact hq2 k
