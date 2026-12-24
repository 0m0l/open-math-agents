import OMAStatements.S_mo_126771
import Mathlib

-- Credit: @pankajarm

namespace OMA.P126771
open OMA.S_mo_126771 Polynomial

noncomputable def gens (n : ℕ) : Gen n → ℂ
  | .E _ => 0
  | .F _ => 0
  | .K _ => -1
  | .Kinv _ => -1

theorem rel_ok (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℕ) (q : ℂ) :
    ∀ ⦃a b⦄, UqRel n A d q a b → FreeAlgebra.lift ℂ (gens n) a = FreeAlgebra.lift ℂ (gens n) b := by
  intro a b h
  cases h <;> simp [gens, map_sum]

noncomputable def chi (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℕ) (q : ℂ) :
    Uq n A d q →ₐ[ℂ] ℂ :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ (gens n), rel_ok n A d q⟩

theorem chi_K (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℕ) (q : ℂ) (i : Fin n) :
    chi n A d q (Kel n A d q i) = -1 := by
  simp [chi, Kel, RingQuot.liftAlgHom_mkAlgHom_apply, gens]

section
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {d : Fin n → ℕ} {q : ℂ}

theorem hd_zero : (0 : Uq n A d q → ℂ) ∈ HopfDual n A d q :=
  ⟨ℂ, inferInstance, inferInstance, inferInstance, chi n A d q, 0, fun u => by simp⟩

theorem hd_add {f g : Uq n A d q → ℂ} (hf : f ∈ HopfDual n A d q) (hg : g ∈ HopfDual n A d q) :
    f + g ∈ HopfDual n A d q := by
  obtain ⟨B1, i1, a1, fd1, π1, g1, h1⟩ := hf
  obtain ⟨B2, i2, a2, fd2, π2, g2, h2⟩ := hg
  exact ⟨B1 × B2, inferInstance, inferInstance, inferInstance, π1.prod π2, g1.coprod g2,
    fun u => by simp [h1, h2]⟩

theorem hd_smul (c : ℂ) {f : Uq n A d q → ℂ} (hf : f ∈ HopfDual n A d q) :
    c • f ∈ HopfDual n A d q := by
  obtain ⟨B1, i1, a1, fd1, π1, g1, h1⟩ := hf
  exact ⟨B1, i1, a1, fd1, π1, c • g1, fun u => by simp [h1]⟩

def Good (i0 : Fin n) (c : Uq n A d q → ℂ) : Prop :=
  ∃ p : ℂ[X], p.eval (-1) ≠ 0 ∧ ∀ u, c (aeval (Kel n A d q i0) p * u) = 0

theorem zpow_ne_neg_one (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1) (k : ℤ) : q ^ k ≠ -1 := by
  intro hk
  have h2 : q ^ (2 * k) = 1 := by rw [mul_comm, zpow_mul, hk]; norm_num
  by_cases k0 : k = 0
  · subst k0; norm_num at hk
  obtain ⟨m, hm | hm⟩ := Int.eq_nat_or_neg (2 * k)
  · rw [hm, zpow_natCast] at h2
    exact hq m (by omega) h2
  · rw [hm, zpow_neg, inv_eq_one, zpow_natCast] at h2
    exact hq m (by omega) h2

theorem gen_good (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1) (i0 : Fin n) {V : Type} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Uq n A d q →ₐ[ℂ] Module.End ℂ V) (φ : V →ₗ[ℂ] ℂ)
    (v : V) (h1 : IsType1 n A d q ρ) : Good i0 (fun u => φ (ρ u v)) := by
  classical
  set Kρ := ρ (Kel n A d q i0)
  let T : Finset ℂ := (Module.End.finite_hasEigenvalue Kρ).toFinset.filter (· ≠ -1)
  refine ⟨∏ μ ∈ T, (X - C μ), ?_, ?_⟩
  · rw [eval_prod, Finset.prod_ne_zero_iff]
    intro μ hμ
    simp only [eval_sub, eval_X, eval_C]
    have : μ ≠ -1 := (Finset.mem_filter.mp hμ).2
    intro h; apply this; linear_combination -h
  have hz : aeval Kρ (∏ μ ∈ T, (X - C μ)) = 0 := by
    rw [← LinearMap.ker_eq_top, eq_top_iff, ← h1, Submodule.span_le]
    rintro w ⟨m, hm⟩
    show _ = _
    by_cases hw : w = 0
    · subst hw; simp
    have hl : q ^ ((d i0 : ℤ) * m i0) ∈ T := by
      simp only [T, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨Module.End.hasEigenvalue_of_hasEigenvector
        ⟨by rw [Module.End.mem_eigenspace_iff]; exact hm i0, hw⟩, zpow_ne_neg_one hq _⟩
    rw [← Finset.prod_erase_mul _ _ hl, map_mul, Module.End.mul_apply]
    simp [Kρ, hm i0]
  intro u
  show φ (ρ (aeval (Kel n A d q i0) _ * u) v) = 0
  rw [map_mul, ← Polynomial.aeval_algHom_apply, Module.End.mul_apply]
  change φ ((aeval Kρ _) _) = 0
  rw [hz]; simp

theorem good_of_mem (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1) (i0 : Fin n) {c : Uq n A d q → ℂ}
    (hc : c ∈ Oq n A d q) : Good i0 c := by
  induction hc using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨V, _, _, _, ρ, φ, v, h1, h2⟩ := hx
    have : x = fun u => φ (ρ u v) := funext h2
    subst this
    exact gen_good hq i0 ρ φ v h1
  | zero => exact ⟨1, by simp, fun u => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨p1, e1, k1⟩ := hx
    obtain ⟨p2, e2, k2⟩ := hy
    refine ⟨p1 * p2, by rw [eval_mul]; exact mul_ne_zero e1 e2, fun u => ?_⟩
    have a1 := k1 (aeval (Kel n A d q i0) p2 * u)
    have a2 := k2 (aeval (Kel n A d q i0) p1 * u)
    simp only [Pi.add_apply]
    rw [← mul_assoc, ← map_mul] at a1 a2
    rw [mul_comm p2 p1] at a2
    rw [a1, a2, add_zero]
  | smul a x _ hx =>
    obtain ⟨p, e, k⟩ := hx
    exact ⟨p, e, fun u => by simp [k u]⟩

theorem res : type_of% @OMA.S_mo_126771.main := by
  intro n hn A d hd hA q hq0 hq
  refine ⟨?_, ?_⟩
  · intro c hc
    induction hc using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨V, _, _, _, ρ, φ, v, h1, h2⟩ := hx
      exact ⟨Module.End ℂ V, inferInstance, inferInstance, inferInstance, ρ,
        φ ∘ₗ LinearMap.applyₗ v, fun u => by simp [h2]⟩
    | zero => exact hd_zero
    | add x y _ _ hx hy => exact hd_add hx hy
    | smul a x _ hx => exact hd_smul a hx
  · refine ⟨fun u => chi n A d q u, ⟨ℂ, inferInstance, inferInstance, inferInstance, chi n A d q,
      LinearMap.id, fun u => rfl⟩, fun hmem => ?_⟩
    obtain ⟨p, e, k⟩ := good_of_mem hq ⟨0, hn⟩ hmem
    apply e
    have := k 1
    simp only at this
    rw [mul_one, ← Polynomial.aeval_algHom_apply, chi_K] at this
    simpa [Polynomial.aeval_def] using this

end

end OMA.P126771

theorem OMA.solution : type_of% @OMA.S_mo_126771.main := OMA.P126771.res
