import OMAReductions.R_oeis_a397445_R1_H2_R1_H2_R1
import Mathlib
open OMA.S_oeis_a397445

/-! Block and subset evaluation of Krawtchouk permanents. -/
namespace KrawFinite

open Matrix Equiv Finset

section
variable {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [CommSemiring R]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/052aae384babc286988973db5f57100fba00c07a/reductions/Green26.green_26.variants.open.R1.H2.R1.lean#L36-L73 (via LTS Wiki)
theorem permanent_fromBlocks_zero₂₁ (A : Matrix α α R) (B : Matrix α β R)
    (D : Matrix β β R) :
    (Matrix.fromBlocks A B 0 D).permanent = A.permanent * D.permanent := by
  classical
  simp_rw [Matrix.permanent]
  rw [sum_mul_sum, ← sum_product', univ_product_univ]
  symm
  let blockPerms := ((Perm.sumCongrHom α β).range : Set (Perm (α ⊕ β))).toFinset
  have hvanish (σ : Perm (α ⊕ β)) (hσ : σ ∉ blockPerms) :
      ∏ i, Matrix.fromBlocks A B 0 D (σ i) i = 0 := by
    have hcross : ¬ ∀ x, ∃ y, Sum.inl y = σ (Sum.inl x) := by
      intro h
      apply hσ
      apply Set.mem_toFinset.mpr
      apply Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl
      rintro _ ⟨x, rfl⟩
      exact h x
    obtain ⟨a, ha⟩ := not_forall.mp hcross
    rcases hx : σ (Sum.inl a) with a' | b
    · exact (ha ⟨a', hx.symm⟩).elim
    · refine prod_eq_zero (mem_univ (Sum.inl a)) ?_
      rw [hx, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
  rw [← sum_subset (subset_univ blockPerms) (fun σ _ hσ => hvanish σ hσ)]
  refine sum_nbij (fun σ : Perm α × Perm β => σ.1.sumCongr σ.2) ?_ ?_ ?_ ?_
  · intro σ _
    exact Set.mem_toFinset.mpr ⟨σ, rfl⟩
  · intro σ _ τ _ h
    have h' := DFunLike.congr_fun h
    apply Prod.ext
    · exact Equiv.ext fun i => Sum.inl.inj (h' (Sum.inl i))
    · exact Equiv.ext fun i => Sum.inr.inj (h' (Sum.inr i))
  · intro σ hσ
    obtain ⟨τ, rfl⟩ := Set.mem_toFinset.mp hσ
    exact ⟨τ, mem_univ _, rfl⟩
  · rintro ⟨σ, τ⟩ _
    rw [Fintype.prod_sum_type]
    simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₂₂]

end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/052aae384babc286988973db5f57100fba00c07a/reductions/oeis-a397445.R1.H2.R1.lean#L940-L951 (via LTS Wiki)
private lemma permanent_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : β ≃ α) (M : Matrix α α ℤ) :
    (M.submatrix e e).permanent = M.permanent := by
  classical
  unfold Matrix.permanent
  apply Fintype.sum_equiv e.permCongr
  intro σ
  calc
    (∏ i, M.submatrix e e (σ i) i) = ∏ i : β, M ((e.permCongr σ) (e i)) (e i) := by
      simp [Equiv.permCongr_apply]
    _ = ∏ i : α, M ((e.permCongr σ) i) i :=
      e.prod_comp (fun i : α => M ((e.permCongr σ) i) i)

theorem per_mod {α : Type} [Fintype α] [DecidableEq α] (p : ℕ) (M : Matrix α α ℤ) :
    M.permanent ≡ (M.map (· % (p:ℤ))).permanent [ZMOD p] := by
  apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
  simp only [Matrix.permanent,Int.cast_sum,Int.cast_prod,Matrix.map_apply]
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.prod_congr rfl
  intro i _
  exact (ZMod.intCast_eq_intCast_iff _ _ p).mpr (show _ % (p:ℤ) = _ % (p:ℤ) by simp)

open Finset Matrix Equiv

lemma divides_choose {p N t : ℕ} (hp : p.Prime) (hl : p ≤ N)
    (ht : t < p) (hu : N-t < p) : p ∣ N.choose t := by
  have h := hp.dvd_factorial.mpr hl
  rw [← Nat.choose_mul_factorial_mul_factorial (ht.le.trans hl)] at h
  rcases hp.dvd_mul.mp h with h|h
  · rcases hp.dvd_mul.mp h with h|h
    · exact h
    · exact (ht.not_ge (hp.dvd_factorial.mp h)).elim
  · exact (hu.not_ge (hp.dvd_factorial.mp h)).elim

theorem corner_zero {n p : ℕ} (hp : p.Prime) (i j : Fin n)
    (hi : n-p ≤ i.val ∧ i.val < p) (hj : j.val < n-p ∨ p ≤ j.val) :
    krawtchouk n i j % (p:ℤ) = 0 := by
  apply Int.emod_eq_zero_of_dvd
  apply Finset.dvd_sum
  intro t ht
  have ht' := mem_range.mp ht
  rcases hj with hj|hj
  · exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr
      (divides_choose hp (by omega) (by omega) (by omega))) _
  · by_cases h : n-1-j.val < i.val-t
    · simp [Nat.choose_eq_zero_of_lt h]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (Int.natCast_dvd_natCast.mpr (divides_choose hp (by omega) (by omega) (by omega))) _) _

theorem split_prime (n p : ℕ) (hp : p.Prime) :
    let edge (i : Fin n) := i.val < n-p ∨ p ≤ i.val
    let M := (krawtchouk n).map (· % (p:ℤ))
    let l := fun i : {i // edge i} => i.val
    let r := fun i : {i // ¬edge i} => i.val
    (krawtchouk n).permanent ≡
      (M.submatrix l l).permanent * (M.submatrix r r).permanent [ZMOD (p:ℤ)] := by
  intro edge M l r
  let e := Equiv.sumCompl edge
  have he : M.submatrix e e = Matrix.fromBlocks (M.submatrix l l)
      (M.submatrix l r) 0 (M.submatrix r r) := by
    ext i j
    cases i with
    | inl i => cases j <;> rfl
    | inr i =>
      cases j with
      | inr j => rfl
      | inl j =>
        have hi := i.property
        unfold edge at hi
        exact corner_zero hp i.val j.val (by omega) j.property
  have h := permanent_submatrix_equiv e M
  rw [he,permanent_fromBlocks_zero₂₁] at h
  rw [h]
  exact per_mod p (krawtchouk n)
end KrawFinite

theorem OMA.solution : OMA.R_oeis_a397445_R1_H2_R1_H2_R1.H1 := KrawFinite.split_prime
