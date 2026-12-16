import OMAReductions.R_AndrewsCurtis_andrews_curtis_conjecture_R2
import Mathlib

/-! Minimal total length for tuples of conjugacy classes under changes of free basis. -/

open AndrewsCurtis Relation Function

namespace OMA.R_AndrewsCurtis_andrews_curtis_conjecture_R2_H2_R1

/-- Free bases can be returned to the standard basis by elementary moves. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ e : FreeGroup (Fin n) ≃* FreeGroup (Fin n),
    Equivalent (fun i => e (FreeGroup.of i)) (standardRelators n)

/-- The remaining tuples minimize total cyclic length over all changes of basis. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ r : RelatorTuple n, NormallyGenerates r →
    (∀ (e : FreeGroup (Fin n) ≃* FreeGroup (Fin n)) (w : RelatorTuple n),
      ∑ i, (r i).norm ≤ ∑ i, (w i * e (r i) * (w i)⁻¹).norm) →
    Equivalent r (standardRelators n)

lemma transport {n : ℕ} (e : FreeGroup (Fin n) ≃* FreeGroup (Fin n))
    {r s : RelatorTuple n} (h : Equivalent r s) :
    Equivalent (fun i => e (r i)) (fun i => e (s i)) := by
  have upd (t : RelatorTuple n) (i : Fin n) (a : FreeGroup (Fin n)) :
      (fun k => e (update t i a k)) = update (fun k => e (t k)) i (e a) := by
    funext k
    by_cases hk : k = i <;> simp [hk]
  induction h with
  | rel r s m =>
    apply EqvGen.rel
    cases m with
    | invert i => rw [upd, map_inv]; exact Move.invert _ i
    | multiply i j hij => rw [upd, map_mul]; exact Move.multiply _ i j hij
    | swap i j => exact Move.swap (fun k => e (r k)) i j
    | conjugate i w =>
      rw [upd, map_mul, map_mul, map_inv]
      exact Move.conjugate _ i (e w)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ik => exact .trans _ _ _ ih ik

lemma conjugateAll {n : ℕ} (r w : RelatorTuple n) :
    Equivalent r (fun i => w i * r i * (w i)⁻¹) := by
  suffices ∀ S : Finset (Fin n),
      Equivalent r (fun i => if i ∈ S then w i * r i * (w i)⁻¹ else r i) by
    simpa using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp only [Finset.notMem_empty, if_false]; exact .refl _
  | @insert i S hi ih =>
    let t : RelatorTuple n := fun j => if j ∈ S then w j * r j * (w j)⁻¹ else r j
    have he : (fun j => if j ∈ insert i S then w j * r j * (w j)⁻¹ else r j) =
        update t i (w i * t i * (w i)⁻¹) := by
      funext j
      by_cases hj : j = i <;> simp [hj, t, hi]
    rw [he]
    exact .trans _ _ _ ih (.rel _ _ (Move.conjugate t i (w i)))

theorem main : H1 → H2 → OMA.R_AndrewsCurtis_andrews_curtis_conjecture_R2.H2 := by
  classical
  intro basis minimal n hn r hr _
  let G := FreeGroup (Fin n)
  let P := fun k : ℕ => ∃ (e : G ≃* G) (w : RelatorTuple n),
    (∑ i, (w i * e (r i) * (w i)⁻¹).norm) = k
  have ex : ∃ k, P k := ⟨_, MulEquiv.refl G, fun _ => 1, rfl⟩
  obtain ⟨e, w, hw⟩ := Nat.find_spec ex
  let s : RelatorTuple n := fun i => w i * e (r i) * (w i)⁻¹
  have hs : NormallyGenerates s := by
    let N := Subgroup.normalClosure (Set.range s)
    have hN : N.Normal := inferInstance
    have hle : Subgroup.normalClosure (Set.range r) ≤ N.comap e.toMonoidHom := by
      apply Subgroup.normalClosure_le_normal
      rintro _ ⟨i, rfl⟩
      change e (r i) ∈ N
      have hi : s i ∈ N := Subgroup.subset_normalClosure ⟨i, rfl⟩
      simpa [s, mul_assoc] using hN.conj_mem _ hi (w i)⁻¹
    rw [show Subgroup.normalClosure (Set.range r) = ⊤ from hr] at hle
    apply top_unique
    intro x _
    obtain ⟨y, rfl⟩ := e.surjective x
    exact hle (show y ∈ (⊤ : Subgroup G) from trivial)
  have hsol : Equivalent s (standardRelators n) := by
    apply minimal n hn s hs
    intro f v
    change (∑ i, (w i * e (r i) * (w i)⁻¹).norm) ≤ _
    rw [hw]
    apply Nat.find_min' ex
    refine ⟨e.trans f, fun i => v i * f (w i), ?_⟩
    apply Finset.sum_congr rfl
    intro i _
    simp [s, mul_assoc]
  have h := transport e.symm (EqvGen.trans _ _ _ (conjugateAll (fun i => e (r i)) w) hsol)
  have h' : Equivalent r (fun i => e.symm (FreeGroup.of i)) := by
    simpa [standardRelators] using h
  exact .trans _ _ _ h' (basis n hn e.symm)

end OMA.R_AndrewsCurtis_andrews_curtis_conjecture_R2_H2_R1
