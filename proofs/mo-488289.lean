import OMAStatements.S_mo_488289
import Mathlib

universe u1

theorem Ydc : OMA.S_mo_488289.DependentChoice.{u1} := by
  intro α r h a
  choose g hg using h
  exact ⟨fun n => g^[n] a, rfl, fun n => by
    show r (g^[n] a) (g^[n + 1] a)
    rw [Function.iterate_succ_apply']; exact hg _⟩

theorem Ybr : ∀ (T : ℕ → Type u1) (parent : ∀ n, T (n + 1) → T n) (root : T 0),
    (∀ t : T 0, t = root) → OMA.S_mo_488289.Pruned parent →
    ∃ b : ∀ n, T n, b 0 = root ∧ ∀ n, parent n (b (n + 1)) = b n := by
  intro T parent root _ hP
  choose c hc using hP
  let b : ∀ n, T n := fun n => Nat.rec root (fun k x => c k x) n
  exact ⟨b, rfl, fun n => hc n (b n)⟩

theorem Ynoacc : ∀ (T : ℕ → Type u1) (parent : ∀ n, T (n + 1) → T n),
    OMA.S_mo_488289.Pruned parent → ∀ x : Sigma T, ¬ Acc (OMA.S_mo_488289.Child parent) x := by
  intro T parent hP x hacc
  induction hacc with
  | intro x _ ih =>
    obtain ⟨n, t⟩ := x
    obtain ⟨z, hz⟩ := hP n t
    exact ih ⟨n + 1, z⟩ ⟨n, z, rfl, by rw [hz]⟩

theorem OMA.solution : type_of% @OMA.S_mo_488289.main :=
  ⟨Ynoacc, iff_of_true Ydc Ybr⟩
