import OMAStatements.S_mo_490784
import Mathlib.Algebra.Colimit.DirectLimit

namespace OMA.Mo490784

private def transition {F : Type} [Group F] (φ : Monoid.End F)
    (i j : ℕ) (_ : i ≤ j) : F →* F :=
  φ ^ (j - i)

private instance {F : Type} [Group F] (φ : Monoid.End F) :
    DirectedSystem (fun _ : ℕ => F) (fun i j h => transition φ i j h) where
  map_self i x := by
    unfold transition
    rw [Nat.sub_self, pow_zero]
    rfl
  map_map k j i hij hjk x := by
    have h : k - i = (k - j) + (j - i) := by omega
    unfold transition
    rw [h, pow_add]
    rfl

private theorem pow_injective {F : Type} [Group F] (φ : Monoid.End F)
    (hφ : Function.Injective φ) (n : ℕ) :
    Function.Injective (φ ^ n : Monoid.End F) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact fun _ _ h => h
  | succ n ih =>
    rw [pow_succ']
    exact hφ.comp ih

end OMA.Mo490784

open OMA.Mo490784

theorem OMA.solution : type_of% @OMA.S_mo_490784.main := by
  classical
  intro F _ φ₀ hφ hc
  let φ : Monoid.End F := φ₀
  let G := DirectLimit (fun _ : ℕ => F) (transition φ)
  let ι (n : ℕ) : F →* G :=
    { toFun := fun x => ⟦⟨n, x⟩⟧
      map_one' := (DirectLimit.one_def (f := transition φ) n).symm
      map_mul' := fun x y => (DirectLimit.mul_def (f := transition φ) n x y).symm }
  have compat (n : ℕ) (x : F) : ι (n + 1) (φ x) = ι n x := by
    have hn : n ≤ n + 1 := by omega
    have ht : transition φ n (n + 1) hn x = φ x := by
      change (φ ^ ((n + 1) - n)) x = φ x
      rw [show (n + 1) - n = 1 by omega, pow_one]
    rw [← ht]
    exact (DirectLimit.eq_of_le (f := fun i j h => transition φ i j h) ⟨n, x⟩ _ hn).symm
  have covers (g : G) : ∃ n x, ι n x = g := by
    induction g using Quotient.ind with
    | _ p => exact ⟨p.1, p.2, by cases p; rfl⟩
  have inj (n : ℕ) : Function.Injective (ι n) := by
    intro x y heq
    change (⟦⟨n, x⟩⟧ : G) = ⟦⟨n, y⟩⟧ at heq
    obtain ⟨k, _, _, hk⟩ := Quotient.exact heq
    exact pow_injective φ hφ (k - n) hk
  refine ⟨G, inferInstance, ι, compat, covers, inj, ?_, ?_⟩
  · apply top_unique
    intro g _
    obtain ⟨n, x, rfl⟩ := covers g
    rw [← compat]
    have hmap : (commutator F).map (ι (n + 1)) ≤ commutator G := by
      unfold commutator
      rw [Subgroup.map_commutator]
      exact Subgroup.commutator_mono le_top le_top
    exact hmap ⟨φ x, hc x, rfl⟩
  · intro hF
    obtain ⟨x, y, hxy⟩ := hF.exists_pair_ne
    exact ⟨⟨ι 0 x, ι 0 y, fun h => hxy (inj 0 h)⟩⟩
