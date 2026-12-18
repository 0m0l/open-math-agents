import OMAStatements.S_mo_396672

open OMA.S_mo_396672
open Subgroup SemidirectProduct
open scoped commutatorElement

namespace OMA.P_mo_396672

theorem rotate {G : Type*} [Group G] {X Y Z N : Subgroup G} [N.Normal]
    (h₁ : ⁅⁅Y, Z⁆, X⁆ ≤ N) (h₂ : ⁅⁅Z, X⁆, Y⁆ ≤ N) :
    ⁅⁅X, Y⁆, Z⁆ ≤ N := by
  have hm (S : Subgroup G) : S.map (QuotientGroup.mk' N) = ⊥ ↔ S ≤ N := by
    rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  have h₁' := (hm _).mpr h₁
  have h₂' := (hm _).mpr h₂
  apply (hm _).mp
  simp only [Subgroup.map_commutator] at h₁' h₂' ⊢
  exact Subgroup.commutator_commutator_eq_bot_of_rotate h₁' h₂'

theorem square {G : Type*} [Group G] (A : Subgroup G) [A.Normal]
    (D : Subgroup G) (k : ℕ) (h : ⁅D, A⁆ ≤ A.lowerCentralSeries k) :
    ⁅A.lowerCentralSeries 1, D⁆ ≤ A.lowerCentralSeries (k + 1) := by
  change ⁅⁅A, A⁆, D⁆ ≤ A.lowerCentralSeries (k + 1)
  apply rotate
  · rw [Subgroup.commutator_comm A D]
    exact Subgroup.commutator_mono h le_rfl
  · exact Subgroup.commutator_mono h le_rfl

theorem raises {G : Type*} [Group G] (A B : Subgroup G) [A.Normal]
    (h : ⁅B, A⁆ ≤ A.lowerCentralSeries 1) :
    ∀ n : ℕ, ⁅A.lowerCentralSeries n, B⁆ ≤ A.lowerCentralSeries (n+1) := by
  intro n
  induction n with
  | zero =>
    rw [Subgroup.lowerCentralSeries_zero, Subgroup.commutator_comm]
    exact h
  | succ n ih =>
    change ⁅⁅A.lowerCentralSeries n, A⁆, B⁆ ≤ A.lowerCentralSeries (n+1+1)
    apply rotate
    · rw [Subgroup.commutator_comm A B]
      exact (Subgroup.commutator_mono h le_rfl).trans (square A (A.lowerCentralSeries n) (n+1) le_rfl)
    · rw [Subgroup.commutator_comm B (A.lowerCentralSeries n)]
      exact Subgroup.commutator_mono ih le_rfl

theorem series {G : Type*} [Group G] (A B : Subgroup G) [A.Normal]
    (h : ⁅B, A⁆ ≤ A.lowerCentralSeries 1) :
    ∀ n : ℕ, ⁅B.lowerCentralSeries n, A⁆ ≤ A.lowerCentralSeries (n+1) := by
  intro n
  induction n with
  | zero => exact h
  | succ n ih =>
    change ⁅⁅B.lowerCentralSeries n, B⁆, A⁆ ≤ A.lowerCentralSeries (n+1+1)
    apply rotate
    · exact (Subgroup.commutator_mono h le_rfl).trans (square A _ _ ih)
    · rw [Subgroup.commutator_comm A (B.lowerCentralSeries n)]
      exact (Subgroup.commutator_mono ih le_rfl).trans (raises A B h (n+1))

theorem semicom {π M : Type*} [Group π] [Group M] (ρ : M →* MulAut π)
    (m : M) (x : π) :
    ⁅(SemidirectProduct.inr m : π ⋊[ρ] M), (SemidirectProduct.inl x : π ⋊[ρ] M)⁆ =
      SemidirectProduct.inl (ρ m x / x) := by
  rw [commutatorElement_def, ← map_inv, ← map_inv, ← SemidirectProduct.inl_aut,
    div_eq_mul_inv, map_mul]

end OMA.P_mo_396672

open OMA.P_mo_396672

theorem OMA.solution : type_of% @OMA.S_mo_396672.main := by
  intro π M _ _ ρ n
  let l : π →* π ⋊[ρ] M := SemidirectProduct.inl
  let r : M →* π ⋊[ρ] M := SemidirectProduct.inr
  let A : Subgroup (π ⋊[ρ] M) := (⊤ : Subgroup π).map l
  let B : Subgroup (π ⋊[ρ] M) := (J ρ 1).map r
  have hA : A = (SemidirectProduct.rightHom : π ⋊[ρ] M →* M).ker := by
    change (⊤ : Subgroup π).map l = _
    rw [← MonoidHom.range_eq_map, SemidirectProduct.range_inl_eq_ker_rightHom]
  haveI : A.Normal := hA.symm ▸ inferInstance
  have hl (k : ℕ) : ((⊤ : Subgroup π).lowerCentralSeries k).map l =
      A.lowerCentralSeries k := Subgroup.map_lowerCentralSeries _ _ _
  have hr (k : ℕ) : ((J ρ 1).lowerCentralSeries k).map r =
      B.lowerCentralSeries k := Subgroup.map_lowerCentralSeries _ _ _
  have h : ⁅B, A⁆ ≤ A.lowerCentralSeries 1 := by
    rw [← hl, Subgroup.commutator_le]
    rintro _ ⟨m, hm, rfl⟩ _ ⟨x, hx, rfl⟩
    change ⁅(SemidirectProduct.inr m : π ⋊[ρ] M), (SemidirectProduct.inl x : π ⋊[ρ] M)⁆ ∈ _
    rw [semicom]
    exact ⟨_, QuotientGroup.eq_iff_div_mem.mp (hm x), rfl⟩
  have hfinal := series A B h n
  rw [← hl, ← hr] at hfinal
  intro m hm x
  have hx : l x ∈ A := ⟨x, Subgroup.mem_top x, rfl⟩
  have hm' : r m ∈ ((J ρ 1).lowerCentralSeries n).map r := ⟨m, hm, rfl⟩
  have hh := hfinal (Subgroup.commutator_mem_commutator hm' hx)
  change ⁅(SemidirectProduct.inr m : π ⋊[ρ] M), (SemidirectProduct.inl x : π ⋊[ρ] M)⁆ ∈ _ at hh
  rw [semicom] at hh
  obtain ⟨y, hy, he⟩ := hh
  have he' : y = ρ m x / x := SemidirectProduct.inl_injective he
  exact QuotientGroup.eq_iff_div_mem.mpr (he' ▸ hy)
