import OMAStatements.S_mo_223093
import Mathlib

namespace OMA.P_mo_223093

/-- Finite-stage solution of the adjacent constraints, built downward from stage `k`. -/
def fin (P : Nat → Type) (zero : ∀ n, P n) (set : ∀ n, P n → P (n+1) → P n)
    (z : ∀ n, P n) (k : Nat) : ∀ j, P j := fun j =>
  if k ≤ j then zero j else set j (z j) (fin P zero set z k (j+1))
termination_by j => k - j

theorem fin_lt (P : Nat → Type) (zero : ∀ n, P n) (set : ∀ n, P n → P (n+1) → P n)
    (z : ∀ n, P n) (k j : Nat) (h : j < k) :
    fin P zero set z k j = set j (z j) (fin P zero set z k (j+1)) := by
  rw [fin]; simp [Nat.not_le.mpr h]

end OMA.P_mo_223093

/-- Compactness plus a section of δ give surjectivity of δ, so π is injective; compose π⁻¹ with f. -/
theorem OMA.solution : type_of% @OMA.S_mo_223093.main := by
  intro A B P H a b f g zero δ set π hgf hfg hcomm hset hcpt hsurj hinj
  have hδ : ∀ z : ∀ j, P j, ∃ x : ∀ j, P j, ∀ n, δ n (x n) (x (n+1)) = z n := by
    intro z
    apply hcpt (fun n p q => δ n p q = z n)
    intro k
    refine ⟨OMA.P_mo_223093.fin P zero set z k, fun n hn => ?_⟩
    rw [OMA.P_mo_223093.fin_lt P zero set z k n hn, hset]
  have hπ := hinj hδ
  let img : OMA.S_mo_223093.Limit A a → OMA.S_mo_223093.Limit B b := fun x =>
    ⟨fun n => f n (x.val n), fun n => by rw [← hcomm, x.property]⟩
  refine ⟨fun x => Classical.choose (hsurj (img x)), ?_, ?_, ?_⟩
  · intro x n
    rw [Classical.choose_spec (hsurj (img x))]
  · intro x y hxy
    have h1 := Classical.choose_spec (hsurj (img x))
    have h2 := Classical.choose_spec (hsurj (img y))
    have : img x = img y := by rw [← h1, ← h2]; exact congrArg π hxy
    apply Subtype.ext; funext n
    have := congrArg (fun w => g n (w.val n)) this
    simpa [img, hgf] using this
  · intro h
    let y := π h
    let x : OMA.S_mo_223093.Limit A a := ⟨fun n => g n (y.val n), fun n => by
      have e : f n (a n (g (n+1) (y.val (n+1)))) = y.val n := by
        rw [hcomm, hfg, y.property]
      show a n (g (n+1) (y.val (n+1))) = g n (y.val n)
      rw [← e, hgf]⟩
    refine ⟨x, hπ _ _ ?_⟩
    rw [Classical.choose_spec (hsurj (img x))]
    apply Subtype.ext; funext n
    simp [img, x, hfg, y]
