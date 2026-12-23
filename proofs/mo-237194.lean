import OMAStatements.S_mo_237194

open OMA.S_mo_237194
open Coalgebra WithConv
open scoped Pointwise

namespace OMA.P_mo_237194

lemma nilpotent_conv {R B : Type} [CommRing R] [Ring B] [Bialgebra R B]
    (r : R) (N : ℕ) (hr : r ^ N = 0)
    (f : WithConv (B →ₗ[R] B)) (hf : ∀ b : B, ∃ x : B, r • x = f b) :
    IsNilpotent f := by
  classical
  have hp : ∀ m : ℕ, ∀ b : B, ∃ x : B, r ^ m • x = (f ^ m) b := by
    intro m
    induction m with
    | zero =>
        intro b
        exact ⟨(1 : WithConv (B →ₗ[R] B)) b, by simp⟩
    | succ m ih =>
        intro b
        choose g hg using ih
        choose h hh using hf
        let e := Coalgebra.Repr.arbitrary R b
        refine ⟨∑ i ∈ e.index, g (e.left i) * h (e.right i), ?_⟩
        rw [pow_succ f, e.convMul_apply, Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [← hg (e.left i), ← hh (e.right i), smul_mul_assoc,
          mul_smul_comm, smul_smul, pow_succ]
  refine ⟨N, WithConv.ofConv_injective (LinearMap.ext fun b => ?_)⟩
  obtain ⟨x, hx⟩ := hp N b
  rw [hr, zero_smul] at hx
  exact hx.symm

end OMA.P_mo_237194

theorem OMA.solution : type_of% @OMA.S_mo_237194.main := by
  intro k _ n B _ _ S0 hL hR
  classical
  let R := Trunc k n
  let r : R := Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial k) ^ (n + 1)}) Polynomial.X
  have hr : r ^ (n + 1) = 0 := by
    dsimp [r]
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  letI : Ring (WithConv (B →ₗ[R] B)) := LinearMap.convRing
  let d : WithConv (B →ₗ[R] B) := toConv LinearMap.id
  let s : WithConv (B →ₗ[R] B) := toConv S0
  have hMem (b : B) (hb : b ∈ hIdeal k n • (⊤ : Submodule R B)) :
      ∃ x : B, r • x = b := by
    change b ∈ (Ideal.span {r} : Ideal R) • (⊤ : Submodule R B) at hb
    rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at hb
    obtain ⟨x, _, hx⟩ := hb
    exact ⟨x, hx⟩
  have h₁ : IsNilpotent (s * d - 1) :=
    OMA.P_mo_237194.nilpotent_conv r (n + 1) hr _ fun b => hMem _ (hL b)
  have h₂ : IsNilpotent (d * s - 1) :=
    OMA.P_mo_237194.nilpotent_conv r (n + 1) hr _ fun b => hMem _ (hR b)
  have hu : IsUnit (s * d) := by simpa using (IsNilpotent.isUnit_add_one (R := WithConv (B →ₗ[R] B)) h₁)
  have hv : IsUnit (d * s) := by simpa using (IsNilpotent.isUnit_add_one (R := WithConv (B →ₗ[R] B)) h₂)
  obtain ⟨u, hu⟩ := hu
  obtain ⟨v, hv⟩ := hv
  let L := (↑u⁻¹ : WithConv (B →ₗ[R] B)) * s
  let T := s * (↑v⁻¹ : WithConv (B →ₗ[R] B))
  have hleft : L * d = 1 := by
    change ((↑u⁻¹ : WithConv (B →ₗ[R] B)) * s) * d = 1
    calc
      _ = (↑u⁻¹ : WithConv (B →ₗ[R] B)) * (s * d) := mul_assoc _ _ _
      _ = 1 := by rw [← hu, Units.inv_mul]
  have hright : d * T = 1 := by
    change d * (s * (↑v⁻¹ : WithConv (B →ₗ[R] B))) = 1
    calc
      _ = (d * s) * (↑v⁻¹ : WithConv (B →ₗ[R] B)) := (mul_assoc _ _ _).symm
      _ = 1 := by rw [← hv, Units.mul_inv]
  have hEq : L = T := left_inv_eq_right_inv hleft hright
  have hright' : d * L = 1 := hEq ▸ hright
  refine ⟨L.ofConv, ?_, ?_⟩
  · intro b
    exact congrArg (fun f : WithConv (B →ₗ[R] B) => f b) hleft
  · intro b
    exact congrArg (fun f : WithConv (B →ₗ[R] B) => f b) hright'
