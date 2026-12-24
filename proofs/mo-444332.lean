import OMAStatements.S_mo_444332
import Mathlib
-- Credit: @pankajarm

namespace OMA.X214W6G

universe u v

theorem degen (k : Type u) [Field k]
    (E : ℕ → ℤ → ℤ → Type v)
    [∀ r p q, AddCommGroup (E r p q)]
    [∀ r p q, Module k (E r p q)]
    (d : ∀ r p q, E r p q →ₗ[k] E r (p + r) (q - r + 1))
    (hsub : ∀ r p q, Subsingleton (E r p q) → Subsingleton (E (r + 1) p q))
    (hiso : ∀ r p q,
        d r p q = 0 →
        (∀ x : E r (p - r) (q + r - 1),
          (d r (p - r) (q + r - 1) x) = 0) →
        Nonempty (E (r + 1) p q ≃ₗ[k] E r p q))
    (Z : ℤ → ℤ → Prop) (hZ : ∀ p q, Z p q → Subsingleton (E 2 p q))
    (hcov : ∀ r : ℕ, 2 ≤ r → ∀ p q : ℤ, Z p q ∨ Z (p + r) (q - r + 1)) :
    (∀ r : ℕ, 2 ≤ r → ∀ p q : ℤ, d r p q = 0) ∧
      (∀ r : ℕ, 2 ≤ r → ∀ p q : ℤ, Nonempty (E r p q ≃ₗ[k] E 2 p q)) := by
  have hS : ∀ r : ℕ, 2 ≤ r → ∀ p q, Z p q → Subsingleton (E r p q) := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => exact hZ
    | succ n hn ih => exact fun p q h => hsub n p q (ih p q h)
  have hd : ∀ r : ℕ, 2 ≤ r → ∀ p q : ℤ, d r p q = 0 := by
    intro r hr p q
    rcases hcov r hr p q with h | h
    · haveI := hS r hr p q h
      ext x
      rw [Subsingleton.elim x 0, map_zero]
      rfl
    · haveI := hS r hr _ _ h
      ext x
      exact Subsingleton.elim _ _
  refine ⟨hd, ?_⟩
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => exact fun p q => ⟨LinearEquiv.refl k _⟩
  | succ n hn ih =>
    intro p q
    obtain ⟨e1⟩ := hiso n p q (hd n hn p q) (fun x => by rw [hd n hn]; rfl)
    obtain ⟨e2⟩ := ih p q
    exact ⟨e1.trans e2⟩

def nn (p q : ℤ) : ℕ := if (p = 0 ∧ q = 1) ∨ (p = 2 ∧ q = 0) then 1 else 0

def sumMap (k : Type) [Field k] (a b : ℕ) : (Fin a → k) →ₗ[k] (Fin b → k) where
  toFun v := fun _ => ∑ i, v i
  map_add' v w := by
    funext j
    simp [Finset.sum_add_distrib]
  map_smul' c v := by
    funext j
    simp [Finset.mul_sum]

theorem example_ss (k : Type) [Field k] :
    ∃ (E : ℕ → ℤ → ℤ → Type)
        (_ : ∀ r p q, AddCommGroup (E r p q))
        (_ : ∀ r p q, Module k (E r p q))
        (d : ∀ r p q, E r p q →ₗ[k] E r (p + r) (q - r + 1)),
        (∀ r p q, (p < 0 ∨ 2 < p ∨ q < 0 ∨ 1 < q) → Subsingleton (E r p q)) ∧
        d 2 0 1 ≠ 0 := by
  refine ⟨fun _ p q => Fin (nn p q) → k, fun _ _ _ => inferInstance, fun _ _ _ => inferInstance,
    fun r p q => sumMap k (nn p q) (nn (p + r) (q - r + 1)), ?_, ?_⟩
  · intro r p q h
    have h0 : nn p q = 0 := by
      unfold nn
      rw [if_neg]
      omega
    show Subsingleton (Fin (nn p q) → k)
    rw [h0]
    infer_instance
  · intro h
    have h1 : nn 0 1 = 1 := by unfold nn; rw [if_pos]; omega
    have h2 : 0 < nn ((0 : ℤ) + ((2 : ℕ) : ℤ)) (1 - ((2 : ℕ) : ℤ) + 1) := by
      unfold nn; rw [if_pos]; · omega
      omega
    have := congrFun (LinearMap.congr_fun h (fun _ => (1 : k))) ⟨0, h2⟩
    change (∑ _i : Fin (nn 0 1), (1 : k)) = 0 at this
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, h1] at this
    simp at this

end OMA.X214W6G

theorem OMA.solution : type_of% @OMA.S_mo_444332.main := by
  refine ⟨fun k _ E _ _ d hsub hiso => ⟨?_, ?_⟩, OMA.X214W6G.example_ss⟩
  · rintro ⟨q₀, hq⟩
    refine OMA.X214W6G.degen k E d hsub hiso (fun _ q => q ≠ q₀) (fun p q h => hq p q h) ?_
    intro r hr p q
    by_cases h : q = q₀
    · right; omega
    · left; exact h
  · rintro ⟨p₀, hp⟩
    refine OMA.X214W6G.degen k E d hsub hiso (fun p _ => p ≠ p₀ ∧ p ≠ p₀ + 1)
      (fun p q h => hp p q h.1 h.2) ?_
    intro r hr p q
    by_cases h : p ≠ p₀ ∧ p ≠ p₀ + 1
    · left; exact h
    · right; omega
