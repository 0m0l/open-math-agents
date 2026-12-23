import OMAStatements.S_arxiv_2608_11325
import Mathlib

open Polynomial OMA.S_arxiv_2608_11325

private lemma combine {A : Type*} [CommRing A] (x : A) (c b s : ℕ → ℕ) (n : ℕ)
    (hd : ∀ k, c k = b k + s k + s (k+1)) (h0 : s 0 = 0) (hn : s (n+1) = 0) :
    (∑ k ∈ Finset.range (n+1), (c k : A) * x^k) =
      (∑ k ∈ Finset.range (n+1), (b k : A) * x^k) + (1+x) * ∑ k ∈ Finset.range (n+1), (s (k+1) : A) * x^k := by
  have hs : (∑ k ∈ Finset.range (n+1), (s k : A) * x^k) = x * ∑ k ∈ Finset.range (n+1), (s (k+1) : A) * x^k := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ, h0, hn]
    simp only [Nat.cast_zero, zero_mul, add_zero, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ]; ring
  simp only [hd, Nat.cast_add, add_mul, Finset.sum_add_distrib, hs]
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_11325.main := by
  intro K _ C _ _ _ d hd n hn
  have hle (k : ℕ) : LinearMap.range (d k) ≤ Z C d k := by
    cases k with
    | zero => exact le_top
    | succ k =>
      rintro _ ⟨y, rfl⟩
      exact LinearMap.congr_fun (hd k) y
  have hdim (k : ℕ) : Module.finrank K (C k) = Module.finrank K (H C d k) + r C d k + r C d (k+1) := by
    let B := (LinearMap.range (d k)).comap (Z C d k).subtype
    let e : B ≃ₗ[K] LinearMap.range (d k) := {
      toFun := fun z => ⟨z.val.val, z.property⟩
      invFun := fun z => ⟨⟨z.val, hle k z.property⟩, z.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    have hq := B.finrank_quotient_add_finrank
    change Module.finrank K (H C d k) + Module.finrank K B = Module.finrank K (Z C d k) at hq
    rw [e.finrank_eq] at hq
    have hz : Module.finrank K (Z C d k) + r C d k = Module.finrank K (C k) := by
      cases k with
      | zero =>
        rw [show r C d 0 = 0 by rfl, add_zero]
        exact (Submodule.topEquiv : (⊤ : Submodule K (C 0)) ≃ₗ[K] C 0).finrank_eq
      | succ j =>
        rw [add_comm]
        exact (d j).finrank_range_add_finrank_ker
    change Module.finrank K (C k) = _ + Module.finrank K (LinearMap.range (d k))
    omega
  have hz : r C d (n+1) = 0 := by
    have hrange : LinearMap.range (d n) = ⊥ := by
      apply le_antisymm
      · rintro x ⟨y, rfl⟩
        have hy : y = 0 := (hn (n+1) (by omega)).elim _ _
        simp [hy]
      · exact bot_le
    rw [show r C d (n+1) = Module.finrank K (LinearMap.range (d n)) by rfl, hrange]
    simp
  refine ⟨hdim, combine (X : ℤ[X]) _ _ _ n hdim rfl hz, ?_⟩
  simpa using combine (-1 : ℤ) _ _ _ n hdim rfl hz
