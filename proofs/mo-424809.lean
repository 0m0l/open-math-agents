import OMAStatements.S_mo_424809
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Ring.Finset

open OMA.S_mo_424809
open scoped BigOperators

namespace OMA_mo_424809

/-! ### Section 1: Basic DVR and Hermitian form lemmas -/

private lemma hspace_zero_smul {E : Type} [Field E] {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (v : HSpace D r K₀) : (0 : E) • v = 0 := by ext i <;> simp

private lemma hspace_smul_smul {E : Type} [Field E] {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (a b : E) (v : HSpace D r K₀) : a • (b • v) = (a * b) • v := by ext i <;> simp [mul_assoc]

private lemma hspace_one_smul {E : Type} [Field E] {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (v : HSpace D r K₀) : (1 : E) • v = v := by ext i <;> simp

private lemma hspace_smul_zero {E : Type} [Field E] {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (a : E) : a • (0 : HSpace D r K₀) = 0 := by ext i <;> simp

private lemma fin_sum_succ {α : Type} [AddCommMonoid α] {n : ℕ} (f : Fin (n + 1) → α) :
    ∑ i : Fin (n + 1), f i = f 0 + ∑ i : Fin n, f i.succ := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ 0)]
  congr 1
  refine (Finset.sum_bij (fun (i : Fin n) _ => i.succ)
    (fun i _ => Finset.mem_erase.mpr ⟨Fin.succ_ne_zero i, Finset.mem_univ _⟩)
    (fun _ _ _ _ h => Fin.succ_injective _ h)
    (fun j hj => by
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
      · exact absurd rfl (Finset.mem_erase.mp hj).1
      · exact ⟨i, Finset.mem_univ i, rfl⟩)
    (fun _ _ => rfl)).symm

private lemma unitary_map_zero {E : Type} [Field E] {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (g : UnitaryGroup D r K₀) : g.toFun 0 = 0 := by
  have := g.map_smul 0 0
  rwa [hspace_zero_smul, hspace_zero_smul] at this

private lemma sigma_inv {E : Type} [Field E] (D : DVRQuadExt E) (x : E) :
    D.σ x⁻¹ = (D.σ x)⁻¹ := map_inv₀ D.σ x

private lemma sigma_neg {E : Type} [Field E] (D : DVRQuadExt E) (x : E) :
    D.σ (-x) = -D.σ x := map_neg D.σ x

private lemma sigma_zero {E : Type} [Field E] (D : DVRQuadExt E) :
    D.σ 0 = 0 := map_zero D.σ

private lemma sigma_one {E : Type} [Field E] (D : DVRQuadExt E) :
    D.σ 1 = 1 := map_one D.σ

private lemma sigma_varpi_ne_zero {E : Type} [Field E] (D : DVRQuadExt E) :
    D.σ D.ϖ ≠ 0 := by
  intro h
  have := congrArg D.σ h
  rw [D.σ_invol, sigma_zero] at this
  exact D.ϖ_ne_zero this

private lemma eps_ne_zero {E : Type} [Field E] (D : DVRQuadExt E) : D.ε ≠ 0 := by
  intro h
  have h1 := D.σ_ϖ
  rw [h, zero_mul] at h1
  exact sigma_varpi_ne_zero D h1

private lemma zpow_mem_O {E : Type} [Field E] (D : DVRQuadExt E) {k : ℤ} (hk : 0 ≤ k) :
    D.ϖ ^ k ∈ D.O := by
  lift k to ℕ using hk
  rw [zpow_natCast]
  exact D.O.pow_mem D.ϖ_mem k

private lemma zpow_not_mem_O {E : Type} [Field E] (D : DVRQuadExt E) {k : ℤ} (hk : k < 0) :
    D.ϖ ^ k ∉ D.O := by
  intro hmem
  have h1 : 0 ≤ -k - 1 := by omega
  have h2 : D.ϖ ^ (-k - 1) ∈ D.O := zpow_mem_O D h1
  have h3 : D.ϖ ^ k * D.ϖ ^ (-k - 1) ∈ D.O := D.O.mul_mem hmem h2
  have h4 : D.ϖ ^ k * D.ϖ ^ (-k - 1) = D.ϖ⁻¹ := by
    rw [← zpow_add₀ D.ϖ_ne_zero]
    have : k + (-k - 1) = -1 := by omega
    rw [this, zpow_neg_one]
  rw [h4] at h3
  exact D.ϖ_inv_not_mem h3

private lemma mem_O_of_mul_varpi_inv {E : Type} [Field E] (D : DVRQuadExt E) {x : E}
    (h : x * D.ϖ⁻¹ ∈ D.O) : x ∈ D.O := by
  have h1 : (x * D.ϖ⁻¹) * D.ϖ ∈ D.O := D.O.mul_mem h D.ϖ_mem
  rwa [mul_assoc, inv_mul_cancel₀ D.ϖ_ne_zero, mul_one] at h1

private lemma mul_varpi_inv_of_mul_sigma_varpi_inv {E : Type} [Field E] (D : DVRQuadExt E) {x : E}
    (h : x * (D.σ D.ϖ)⁻¹ ∈ D.O) : x * D.ϖ⁻¹ ∈ D.O := by
  have h1 : (x * (D.σ D.ϖ)⁻¹) * D.ε ∈ D.O := D.O.mul_mem h D.ε_mem
  have h2 : x * (D.σ D.ϖ)⁻¹ * D.ε = x * D.ϖ⁻¹ := by
    rw [D.σ_ϖ, mul_inv]
    have hε : D.ε ≠ 0 := eps_ne_zero D
    have hϖ : D.ϖ ≠ 0 := D.ϖ_ne_zero
    calc x * (D.ε⁻¹ * D.ϖ⁻¹) * D.ε = x * D.ϖ⁻¹ * (D.ε⁻¹ * D.ε) := by ring
      _ = x * D.ϖ⁻¹ := by rw [inv_mul_cancel₀ hε, mul_one]
  rwa [h2] at h1

private lemma mul_sigma_varpi_inv_of_mul_varpi_inv {E : Type} [Field E] (D : DVRQuadExt E) {x : E}
    (h : x * D.ϖ⁻¹ ∈ D.O) : x * (D.σ D.ϖ)⁻¹ ∈ D.O := by
  have h1 : (x * D.ϖ⁻¹) * D.ε⁻¹ ∈ D.O := D.O.mul_mem h D.ε_inv_mem
  have h2 : x * D.ϖ⁻¹ * D.ε⁻¹ = x * (D.σ D.ϖ)⁻¹ := by
    rw [D.σ_ϖ, mul_inv]; ring
  rwa [h2] at h1

/-- Every `x : E` has either `x ∈ O` or `x⁻¹ ∈ O`. -/
private lemma mem_O_or_inv_mem_O {E : Type} [Field E] (D : DVRQuadExt E) (x : E) :
    x ∈ D.O ∨ x⁻¹ ∈ D.O := by
  by_cases hx : x = 0
  · left; rw [hx]; exact D.O.zero_mem
  · rcases D.val_decomp x hx with ⟨k, u, hu, huinv, rfl⟩
    by_cases hk : 0 ≤ k
    · left; exact D.O.mul_mem hu (zpow_mem_O D hk)
    · right
      rw [mul_inv, ← zpow_neg]
      exact D.O.mul_mem huinv (zpow_mem_O D (by omega))

private lemma h0_zero_left {E : Type} [Field E] {D : DVRQuadExt E} (K₀ : AnisoKernel D)
    (y : Fin K₀.d₀ → E) : K₀.h₀ 0 y = 0 := by
  have h := K₀.h₀_smul_left 0 0 y
  have h0 : (0 : E) • (0 : Fin K₀.d₀ → E) = 0 := by ext j; simp
  rw [h0, zero_mul] at h; exact h

private lemma h0_zero_right {E : Type} [Field E] {D : DVRQuadExt E} (K₀ : AnisoKernel D)
    (x : Fin K₀.d₀ → E) : K₀.h₀ x 0 = 0 := by
  rw [K₀.h₀_herm, h0_zero_left, sigma_zero]

private lemma h0_add_right {E : Type} [Field E] {D : DVRQuadExt E} (K₀ : AnisoKernel D)
    (x y₁ y₂ : Fin K₀.d₀ → E) : K₀.h₀ x (y₁ + y₂) = K₀.h₀ x y₁ + K₀.h₀ x y₂ := by
  rw [K₀.h₀_herm, K₀.h₀_add_left, map_add, ← K₀.h₀_herm, ← K₀.h₀_herm]

private lemma h0_smul_right {E : Type} [Field E] {D : DVRQuadExt E} (K₀ : AnisoKernel D)
    (a : E) (x y : Fin K₀.d₀ → E) : K₀.h₀ x (a • y) = D.σ a * K₀.h₀ x y := by
  rw [K₀.h₀_herm, K₀.h₀_smul_left, map_mul, ← K₀.h₀_herm]

private lemma hermForm_add_left {E : Type} [Field E] {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (u₁ u₂ w : HSpace D r K₀) : hermForm (u₁ + u₂) w = hermForm u₁ w + hermForm u₂ w := by
  unfold hermForm
  change _ + K₀.h₀ (u₁.2.2 + u₂.2.2) w.2.2 = _
  rw [K₀.h₀_add_left]
  have hsum : ∑ i : Fin r, ((u₁.1 i + u₂.1 i) * D.σ (w.2.1 i) + (u₁.2.1 i + u₂.2.1 i) * D.σ (w.1 i)) =
      (∑ i : Fin r, (u₁.1 i * D.σ (w.2.1 i) + u₁.2.1 i * D.σ (w.1 i))) +
      (∑ i : Fin r, (u₂.1 i * D.σ (w.2.1 i) + u₂.2.1 i * D.σ (w.1 i))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  change (∑ i : Fin r, ((u₁.1 i + u₂.1 i) * D.σ (w.2.1 i) + (u₁.2.1 i + u₂.2.1 i) * D.σ (w.1 i))) +
    (K₀.h₀ u₁.2.2 w.2.2 + K₀.h₀ u₂.2.2 w.2.2) = _
  rw [hsum]; ring

private lemma hermForm_smul_left {E : Type} [Field E] {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (a : E) (u w : HSpace D r K₀) : hermForm (a • u) w = a * hermForm u w := by
  unfold hermForm
  change _ + K₀.h₀ (a • u.2.2) w.2.2 = _
  rw [K₀.h₀_smul_left, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change (a * u.1 i) * D.σ (w.2.1 i) + (a * u.2.1 i) * D.σ (w.1 i) =
    a * (u.1 i * D.σ (w.2.1 i) + u.2.1 i * D.σ (w.1 i))
  ring

private lemma hermForm_herm {E : Type} [Field E] {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (u w : HSpace D r K₀) : hermForm w u = D.σ (hermForm u w) := by
  unfold hermForm
  rw [map_add, map_sum, K₀.h₀_herm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add, map_mul, map_mul, D.σ_invol, D.σ_invol]
  ring

private lemma hermForm_smul_right {E : Type} [Field E] {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (a : E) (u w : HSpace D r K₀) : hermForm u (a • w) = D.σ a * hermForm u w := by
  rw [hermForm_herm, hermForm_smul_left, map_mul, ← hermForm_herm]

private lemma hermForm_basisE {E : Type} [Field E] {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (v : HSpace D r K₀) (i : Fin r) : hermForm v (basisE i) = v.2.1 i := by
  unfold hermForm basisE
  rw [h0_zero_right, add_zero]
  rw [Finset.sum_eq_single i]
  · simp [sigma_zero, sigma_one]
  · intro j _ hj; simp [hj, sigma_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma hermForm_basisF {E : Type} [Field E] {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (v : HSpace D r K₀) (i : Fin r) : hermForm v (basisF i) = v.1 i := by
  unfold hermForm basisF
  rw [h0_zero_right, add_zero]
  rw [Finset.sum_eq_single i]
  · simp [sigma_zero, sigma_one]
  · intro j _ hj; simp [hj, sigma_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

/-! ### Section 2: Part 1 — Parahoric chain `ϖ L_s# ⊆ L_s ⊆ L_s#` -/

/-- Minimum valuation of a finite family of elements in `E`: if not all are in `O`, there is a
    coordinate `j₀` of minimal valuation so `a j₀⁻¹ • a` is integral and has a unit at `j₀`. -/
private lemma exists_min_val {E : Type} [Field E] (D : DVRQuadExt E) {n : ℕ} (a : Fin n → E)
    (hne : ∃ j, a j ≠ 0) :
    ∃ j₀ : Fin n, a j₀ ≠ 0 ∧ ∀ j : Fin n, a j * (a j₀)⁻¹ ∈ D.O := by
  -- Induction on finite set of indices
  have hfin : ∀ (S : Finset (Fin n)), (∃ j ∈ S, a j ≠ 0) →
      ∃ j₀ ∈ S, a j₀ ≠ 0 ∧ ∀ j ∈ S, a j * (a j₀)⁻¹ ∈ D.O := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => rintro ⟨j, hj, _⟩; exact absurd hj (Finset.notMem_empty j)
    | @insert x S hx ih =>
      rintro ⟨j, hj, haj⟩
      by_cases hS : ∃ i ∈ S, a i ≠ 0
      · rcases ih hS with ⟨j₀, hj₀S, haj₀, hmin⟩
        by_cases hax : a x * (a j₀)⁻¹ ∈ D.O
        · refine ⟨j₀, Finset.mem_insert_of_mem hj₀S, haj₀, fun i hi => ?_⟩
          rcases Finset.mem_insert.mp hi with rfl | hiS
          · exact hax
          · exact hmin i hiS
        · have hax_ne : a x ≠ 0 := by
            intro h0; rw [h0, zero_mul] at hax; exact hax D.O.zero_mem
          have hinv : a j₀ * (a x)⁻¹ ∈ D.O := by
            have := mem_O_or_inv_mem_O D (a x * (a j₀)⁻¹)
            rcases this with h | h
            · exact absurd h hax
            · rwa [mul_inv, inv_inv, mul_comm] at h
          refine ⟨x, Finset.mem_insert_self x S, hax_ne, fun i hi => ?_⟩
          rcases Finset.mem_insert.mp hi with rfl | hiS
          · rw [mul_inv_cancel₀ hax_ne]; exact D.O.one_mem
          · have hmul : (a i * (a j₀)⁻¹) * (a j₀ * (a x)⁻¹) ∈ D.O := D.O.mul_mem (hmin i hiS) hinv
            have heq : (a i * (a j₀)⁻¹) * (a j₀ * (a x)⁻¹) = a i * (a x)⁻¹ := by
              calc (a i * (a j₀)⁻¹) * (a j₀ * (a x)⁻¹) = a i * ((a j₀)⁻¹ * a j₀) * (a x)⁻¹ := by ring
                _ = a i * (a x)⁻¹ := by rw [inv_mul_cancel₀ haj₀, mul_one]
            rwa [heq] at hmul
      · push_neg at hS
        have hjx : j = x := by
          rcases Finset.mem_insert.mp hj with rfl | hjS
          · rfl
          · exact absurd (hS j hjS) haj
        subst hjx
        refine ⟨j, Finset.mem_insert_self j S, haj, fun i hi => ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | hiS
        · rw [mul_inv_cancel₀ haj]; exact D.O.one_mem
        · rw [hS i hiS, zero_mul]; exact D.O.zero_mem
  rcases hne with ⟨j, haj⟩
  rcases hfin Finset.univ ⟨j, Finset.mem_univ j, haj⟩ with ⟨j₀, _, haj₀, hmin⟩
  exact ⟨j₀, haj₀, fun i => hmin i (Finset.mem_univ i)⟩

private lemma part1 {E : Type} [Field E] (D : DVRQuadExt E) (r : ℕ) (K₀ : AnisoKernel D) (s : ℕ) :
    (∀ v : HSpace D r K₀, stdLattice s v → dualStdLattice s v) ∧
    (∀ v : HSpace D r K₀, dualStdLattice s v → stdLattice s (D.ϖ • v)) := by
  constructor
  · intro v hv u hu
    unfold hermForm
    apply D.O.add_mem
    · apply D.O.sum_mem
      intro i _
      apply D.O.add_mem
      · have hu2 : u.2.1 i ∈ D.O := by
          by_cases hi : i.val < r - s
          · exact hu.2.1 i hi
          · exact mem_O_of_mul_varpi_inv D (hu.2.2.1 i (Nat.le_of_not_lt hi))
        exact D.O.mul_mem (hv.1 i) (D.O_σ _ hu2)
      · have hv2 : v.2.1 i ∈ D.O := by
          by_cases hi : i.val < r - s
          · exact hv.2.1 i hi
          · exact mem_O_of_mul_varpi_inv D (hv.2.2.1 i (Nat.le_of_not_lt hi))
        exact D.O.mul_mem hv2 (D.O_σ _ (hu.1 i))
    · exact K₀.h₀_int v.2.2 u.2.2 hv.2.2.2 hu.2.2.2
  · intro v hv
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      change D.ϖ * v.1 i ∈ D.O
      by_cases hi : i.val < r - s
      · have hbf : stdLattice s (basisF (D := D) (r := r) (K₀ := K₀) i) := by
          refine ⟨fun _ => D.O.zero_mem, fun j _ => ?_, fun j hj => ?_, fun _ => D.O.zero_mem⟩
          · dsimp only [basisF]; split_ifs; exact D.O.one_mem; exact D.O.zero_mem
          · have hji : j ≠ i := fun h => by subst h; omega
            simp [basisF, hji, D.O.zero_mem]
        have hmem := hv (basisF i) hbf
        rw [hermForm_basisF] at hmem
        exact D.O.mul_mem D.ϖ_mem hmem
      · have hbf : stdLattice s (D.ϖ • basisF (D := D) (r := r) (K₀ := K₀) i) := by
          refine ⟨fun _ => by simp [basisF, D.O.zero_mem], fun j hj => ?_, fun j _ => ?_, fun _ => by simp [basisF, D.O.zero_mem]⟩
          · have hji : j ≠ i := fun h => by subst h; omega
            simp [basisF, hji, D.O.zero_mem]
          · change (D.ϖ * (if j = i then 1 else 0)) * D.ϖ⁻¹ ∈ D.O
            split_ifs
            · rw [mul_one, mul_inv_cancel₀ D.ϖ_ne_zero]; exact D.O.one_mem
            · rw [mul_zero, zero_mul]; exact D.O.zero_mem
        have hmem := hv (D.ϖ • basisF i) hbf
        rw [hermForm_smul_right, hermForm_basisF] at hmem
        have h1 : D.σ D.ϖ * v.1 i * D.ε⁻¹ ∈ D.O := D.O.mul_mem hmem D.ε_inv_mem
        have h2 : D.σ D.ϖ * v.1 i * D.ε⁻¹ = D.ϖ * v.1 i := by
          rw [D.σ_ϖ]
          calc D.ε * D.ϖ * v.1 i * D.ε⁻¹ = (D.ε * D.ε⁻¹) * (D.ϖ * v.1 i) := by ring
            _ = D.ϖ * v.1 i := by rw [mul_inv_cancel₀ (eps_ne_zero D), one_mul]
        rwa [h2] at h1
    · intro i _
      change D.ϖ * v.2.1 i ∈ D.O
      have hbe : stdLattice s (basisE (D := D) (r := r) (K₀ := K₀) i) := by
        refine ⟨fun j => ?_, fun _ _ => D.O.zero_mem, fun _ _ => by simp [basisE, D.O.zero_mem], fun _ => D.O.zero_mem⟩
        dsimp only [basisE]; split_ifs; exact D.O.one_mem; exact D.O.zero_mem
      have hmem := hv (basisE i) hbe
      rw [hermForm_basisE] at hmem
      exact D.O.mul_mem D.ϖ_mem hmem
    · intro i _
      change (D.ϖ * v.2.1 i) * D.ϖ⁻¹ ∈ D.O
      have hbe : stdLattice s (basisE (D := D) (r := r) (K₀ := K₀) i) := by
        refine ⟨fun j => ?_, fun _ _ => D.O.zero_mem, fun _ _ => by simp [basisE, D.O.zero_mem], fun _ => D.O.zero_mem⟩
        dsimp only [basisE]; split_ifs; exact D.O.one_mem; exact D.O.zero_mem
      have hmem := hv (basisE i) hbe
      rw [hermForm_basisE] at hmem
      have heq : D.ϖ * v.2.1 i * D.ϖ⁻¹ = v.2.1 i := by
        calc D.ϖ * v.2.1 i * D.ϖ⁻¹ = (D.ϖ * D.ϖ⁻¹) * v.2.1 i := by ring
          _ = v.2.1 i := by rw [mul_inv_cancel₀ D.ϖ_ne_zero, one_mul]
      rwa [heq]
    · -- `∀ j, D.ϖ * v.2.2 j ∈ D.O` using `K₀.h₀_aniso_L0`
      by_cases hall : ∀ j : Fin K₀.d₀, v.2.2 j = 0
      · intro j; change D.ϖ * v.2.2 j ∈ D.O; rw [hall j, mul_zero]; exact D.O.zero_mem
      · push_neg at hall
        rcases exists_min_val D v.2.2 hall with ⟨j₀, hj₀_ne, hmin⟩
        -- Suppose `D.ϖ * v.2.2 j₀ ∉ D.O`, then `(D.ϖ * v.2.2 j₀)⁻¹ ∈ D.O`
        by_contra hnot
        push Not at hnot
        rcases hnot with ⟨j₁, hj₁⟩
        have hnot0 : D.ϖ * v.2.2 j₀ ∉ D.O := by
          intro hmem
          have hmul : (D.ϖ * v.2.2 j₀) * (v.2.2 j₁ * (v.2.2 j₀)⁻¹) ∈ D.O := D.O.mul_mem hmem (hmin j₁)
          have heq : (D.ϖ * v.2.2 j₀) * (v.2.2 j₁ * (v.2.2 j₀)⁻¹) = D.ϖ * v.2.2 j₁ := by
            calc (D.ϖ * v.2.2 j₀) * (v.2.2 j₁ * (v.2.2 j₀)⁻¹) = D.ϖ * v.2.2 j₁ * (v.2.2 j₀ * (v.2.2 j₀)⁻¹) := by ring
              _ = D.ϖ * v.2.2 j₁ := by rw [mul_inv_cancel₀ hj₀_ne, mul_one]
          rw [heq] at hmul
          exact hj₁ hmul
        -- Since `D.ϖ * v.2.2 j₀ ∉ D.O`, `(D.ϖ * v.2.2 j₀)⁻¹ ∈ D.O`, and in fact `(v.2.2 j₀)⁻¹ * D.ϖ⁻¹ ∈ D.O`
        have hinv_mem : (D.ϖ * v.2.2 j₀)⁻¹ ∈ D.O := (mem_O_or_inv_mem_O D _).resolve_left hnot0
        -- Actually we need `(v.2.2 j₀)⁻¹ * (D.ϖ * D.σ D.ϖ)⁻¹`? Wait: let `x := (v.2.2 j₀)⁻¹ • v.2.2`
        let x : Fin K₀.d₀ → E := (v.2.2 j₀)⁻¹ • v.2.2
        have hx_int : ∀ j, x j ∈ D.O := fun j => by
          change (v.2.2 j₀)⁻¹ * v.2.2 j ∈ D.O
          rw [mul_comm]; exact hmin j
        have hx_mem : stdLattice s ((0 : Fin r → E), (0 : Fin r → E), x) :=
          ⟨fun _ => D.O.zero_mem, fun _ _ => D.O.zero_mem, fun _ _ => by simp [D.O.zero_mem], hx_int⟩
        have hvx : K₀.h₀ v.2.2 x ∈ D.O := by
          have := hv (0, 0, x) hx_mem
          simpa [hermForm] using this
        -- `h₀ x x = (v.2.2 j₀)⁻¹ * h₀ v.2.2 x`
        -- And `(v.2.2 j₀)⁻¹ * (D.ϖ * D.σ D.ϖ)⁻¹`: wait, `(D.ϖ * v.2.2 j₀)⁻¹ ∈ D.O` means `val(v.2.2 j₀) ≤ -2`!
        rcases D.val_decomp (v.2.2 j₀) hj₀_ne with ⟨k, u, hu, huinv, hdecomp⟩
        have hk_le : k ≤ -2 := by
          by_contra hgt
          push_neg at hgt
          have h1 : 0 ≤ k + 1 := by omega
          have hmem : D.ϖ * v.2.2 j₀ ∈ D.O := by
            rw [hdecomp]
            have : D.ϖ * (u * D.ϖ ^ k) = u * D.ϖ ^ (k + 1) := by
              rw [zpow_add_one₀ D.ϖ_ne_zero]; ring
            rw [this]
            exact D.O.mul_mem hu (zpow_mem_O D h1)
          exact hnot0 hmem
        have hxx : K₀.h₀ x x * (D.ϖ * D.σ D.ϖ)⁻¹ ∈ D.O := by
          have h1 : K₀.h₀ x x = (v.2.2 j₀)⁻¹ * K₀.h₀ v.2.2 x := K₀.h₀_smul_left _ _ _
          rw [h1, hdecomp, mul_inv, ← zpow_neg]
          have h2 : D.ϖ ^ (-k) * u⁻¹ * K₀.h₀ v.2.2 x * (D.ϖ * D.σ D.ϖ)⁻¹ =
              (D.ϖ ^ (-k - 2) * u⁻¹ * D.ε⁻¹) * K₀.h₀ v.2.2 x := by
            rw [D.σ_ϖ, mul_inv, mul_inv]
            have hpow : D.ϖ ^ (-k) = D.ϖ ^ (-k - 2) * (D.ϖ * D.ϖ) := by
              have : -k = (-k - 2) + 1 + 1 := by omega
              conv_lhs => rw [this, zpow_add_one₀ D.ϖ_ne_zero, zpow_add_one₀ D.ϖ_ne_zero]
              ring
            rw [hpow]
            have hϖ : D.ϖ ≠ 0 := D.ϖ_ne_zero
            have hε : D.ε ≠ 0 := eps_ne_zero D
            field_simp [hϖ, hε]
          rw [mul_comm u⁻¹ (D.ϖ ^ (-k)), h2]
          exact D.O.mul_mem (D.O.mul_mem (D.O.mul_mem (zpow_mem_O D (by omega)) huinv) D.ε_inv_mem) hvx
        have hcontra := K₀.h₀_aniso_L0 x hx_int hxx j₀
        have hx0 : x j₀ = 1 := inv_mul_cancel₀ hj₀_ne
        rw [hx0, one_mul] at hcontra
        exact D.ϖ_inv_not_mem hcontra

/-! ### Section 3: Part 2 — Specialness (`IsSpecialLattice ↔ s = 0 ∨ s = r`) -/

private def weylElem0 {E : Type} [Field E] (D : DVRQuadExt E) (r : ℕ) (K₀ : AnisoKernel D)
    (δ : Fin r → Bool) (τ : Equiv.Perm (Fin r)) : UnitaryGroup D r K₀ where
  toFun v :=
    (fun j => if δ (τ.symm j) then v.2.1 (τ.symm j) else v.1 (τ.symm j),
     fun j => if δ (τ.symm j) then v.1 (τ.symm j) else v.2.1 (τ.symm j),
     v.2.2)
  invFun v :=
    (fun i => if δ i then v.2.1 (τ i) else v.1 (τ i),
     fun i => if δ i then v.1 (τ i) else v.2.1 (τ i),
     v.2.2)
  left_inv v := by
    ext i
    · dsimp only; cases h : δ i <;> simp [h]
    · dsimp only; cases h : δ i <;> simp [h]
    · rfl
  right_inv v := by
    ext j
    · dsimp only; cases h : δ (τ.symm j) <;> simp [h]
    · dsimp only; cases h : δ (τ.symm j) <;> simp [h]
    · rfl
  map_add u v := by
    ext j
    · dsimp only; cases h : δ (τ.symm j) <;> simp [h]
    · dsimp only; cases h : δ (τ.symm j) <;> simp [h]
    · rfl
  map_smul a v := by
    ext j
    · dsimp only; cases h : δ (τ.symm j) <;> simp [h]
    · dsimp only; cases h : δ (τ.symm j) <;> simp [h]
    · rfl
  map_herm u w := by
    unfold hermForm
    congr 1
    refine (Finset.sum_bij (fun j _ => τ.symm j) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => τ.symm.injective h)
      (fun i _ => ⟨τ i, Finset.mem_univ _, Equiv.symm_apply_apply τ i⟩)
      (fun j _ => by dsimp only; cases δ (τ.symm j) <;> simp [add_comm]))

private def weylElemR {E : Type} [Field E] (D : DVRQuadExt E) (r : ℕ) (K₀ : AnisoKernel D)
    (δ : Fin r → Bool) (τ : Equiv.Perm (Fin r)) : UnitaryGroup D r K₀ where
  toFun v :=
    (fun j => if δ (τ.symm j) then (D.σ D.ϖ)⁻¹ * v.2.1 (τ.symm j) else v.1 (τ.symm j),
     fun j => if δ (τ.symm j) then D.ϖ * v.1 (τ.symm j) else v.2.1 (τ.symm j),
     v.2.2)
  invFun v :=
    (fun i => if δ i then D.ϖ⁻¹ * v.2.1 (τ i) else v.1 (τ i),
     fun i => if δ i then D.σ D.ϖ * v.1 (τ i) else v.2.1 (τ i),
     v.2.2)
  left_inv v := by
    ext i
    · dsimp only; simp only [Equiv.symm_apply_apply]
      cases δ i
      · simp
      · simp only [ite_true]; rw [← mul_assoc, inv_mul_cancel₀ D.ϖ_ne_zero, one_mul]
    · dsimp only; simp only [Equiv.symm_apply_apply]
      cases δ i
      · simp
      · simp only [ite_true]; rw [← mul_assoc, mul_inv_cancel₀ (sigma_varpi_ne_zero D), one_mul]
    · rfl
  right_inv v := by
    ext j
    · dsimp only; simp only [Equiv.apply_symm_apply]
      cases δ (τ.symm j)
      · simp
      · simp only [ite_true]; rw [← mul_assoc, inv_mul_cancel₀ (sigma_varpi_ne_zero D), one_mul]
    · dsimp only; simp only [Equiv.apply_symm_apply]
      cases δ (τ.symm j)
      · simp
      · simp only [ite_true]; rw [← mul_assoc, mul_inv_cancel₀ D.ϖ_ne_zero, one_mul]
    · rfl
  map_add u v := by
    ext j
    · dsimp only; cases h : δ (τ.symm j) <;> simp [h, mul_add]
    · dsimp only; cases h : δ (τ.symm j) <;> simp [h, mul_add]
    · rfl
  map_smul a v := by
    ext j
    · dsimp only; cases h : δ (τ.symm j) <;> simp [h, mul_left_comm]
    · dsimp only; cases h : δ (τ.symm j) <;> simp [h, mul_left_comm]
    · rfl
  map_herm u w := by
    unfold hermForm
    congr 1
    refine Finset.sum_bij (fun j _ => τ.symm j) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => τ.symm.injective h)
      (fun i _ => ⟨τ i, Finset.mem_univ _, Equiv.symm_apply_apply τ i⟩)
      (fun j _ => ?_)
    dsimp only
    cases δ (τ.symm j)
    · simp
    · simp only [ite_true, map_mul, sigma_inv, D.σ_invol]
      have h1 : (D.σ D.ϖ)⁻¹ * u.2.1 (τ.symm j) * (D.σ D.ϖ * D.σ (w.1 (τ.symm j))) =
          u.2.1 (τ.symm j) * D.σ (w.1 (τ.symm j)) := by
        calc (D.σ D.ϖ)⁻¹ * u.2.1 (τ.symm j) * (D.σ D.ϖ * D.σ (w.1 (τ.symm j)))
            = ((D.σ D.ϖ)⁻¹ * D.σ D.ϖ) * (u.2.1 (τ.symm j) * D.σ (w.1 (τ.symm j))) := by ring
          _ = u.2.1 (τ.symm j) * D.σ (w.1 (τ.symm j)) := by rw [inv_mul_cancel₀ (sigma_varpi_ne_zero D), one_mul]
      have h2 : D.ϖ * u.1 (τ.symm j) * (D.ϖ⁻¹ * D.σ (w.2.1 (τ.symm j))) =
          u.1 (τ.symm j) * D.σ (w.2.1 (τ.symm j)) := by
        calc D.ϖ * u.1 (τ.symm j) * (D.ϖ⁻¹ * D.σ (w.2.1 (τ.symm j)))
            = (D.ϖ * D.ϖ⁻¹) * (u.1 (τ.symm j) * D.σ (w.2.1 (τ.symm j))) := by ring
          _ = u.1 (τ.symm j) * D.σ (w.2.1 (τ.symm j)) := by rw [mul_inv_cancel₀ D.ϖ_ne_zero, one_mul]
      rw [h1, h2, add_comm]

private lemma part2 {E : Type} [Field E] (D : DVRQuadExt E) (r : ℕ) (K₀ : AnisoKernel D)
    (s : ℕ) (hs : s ≤ r) :
    IsSpecialLattice D r K₀ s ↔ s = 0 ∨ s = r := by
  constructor
  · intro hspec
    by_contra hne
    push_neg at hne
    have hs_pos : 0 < s := Nat.pos_of_ne_zero hne.1
    have hs_lt : s < r := lt_of_le_of_ne hs hne.2
    let i₀ : Fin r := ⟨0, by omega⟩
    let i₁ : Fin r := ⟨r - 1, by omega⟩
    rcases hspec (fun _ => false) (Equiv.swap i₀ i₁) with ⟨k, hk_stab, hk_weyl⟩
    rcases (hk_weyl i₀).1 with ⟨c, hc_ne, hke⟩
    rcases (hk_weyl i₀).2 with ⟨d, hd_ne, hkf⟩
    simp only [Bool.false_eq_true, ite_false, Equiv.swap_apply_left] at hke hkf
    -- `h(e_0, f_0) = 1` gives `c * σ(d) = 1`
    have hcd : c * D.σ d = 1 := by
      have h1 := k.map_herm (basisE i₀) (basisF i₀)
      rw [hke, hkf, hermForm_smul_left, hermForm_smul_right, hermForm_basisF, hermForm_basisF] at h1
      simp only [basisE, ite_true, mul_one] at h1
      -- `h1 : c * (D.σ d * 1) = 1`
      simpa using h1
    -- `e_0 ∈ L_s` ⇒ `c e_{r-1} ∈ L_s` ⇒ `c ∈ O`
    have he0 : stdLattice s (basisE (D := D) (r := r) (K₀ := K₀) i₀) := by
      refine ⟨fun j => ?_, fun _ _ => D.O.zero_mem, fun _ _ => by simp [basisE, D.O.zero_mem], fun _ => D.O.zero_mem⟩
      dsimp only [basisE]; split_ifs; exact D.O.one_mem; exact D.O.zero_mem
    have hc_mem : c ∈ D.O := by
      have h1 := (hk_stab (basisE i₀)).mp he0
      rw [hke] at h1
      have := h1.1 i₁
      simpa [basisE] using this
    -- `f_0 ∈ L_s` (since `0 < r - s`) ⇒ `d f_{r-1} ∈ L_s` ⇒ `d * ϖ⁻¹ ∈ O` (since `r - s ≤ r - 1`)
    have hf0 : stdLattice s (basisF (D := D) (r := r) (K₀ := K₀) i₀) := by
      refine ⟨fun _ => D.O.zero_mem, fun j _ => ?_, fun j hj => ?_, fun _ => D.O.zero_mem⟩
      · dsimp only [basisF]; split_ifs; exact D.O.one_mem; exact D.O.zero_mem
      · have hji : j ≠ i₀ := fun h => by subst h; dsimp only [i₀] at hj; omega
        simp [basisF, hji, D.O.zero_mem]
    have hd_mem : d * D.ϖ⁻¹ ∈ D.O := by
      have h1 := (hk_stab (basisF i₀)).mp hf0
      rw [hkf] at h1
      have := h1.2.2.1 i₁ (by dsimp only [i₁]; omega)
      simpa [basisF] using this
    -- `ϖ⁻¹ = c * σ(d * ϖ⁻¹) * ε ∈ O`, contradiction!
    have hcontra : D.ϖ⁻¹ ∈ D.O := by
      have h1 : c * D.σ (d * D.ϖ⁻¹) * D.ε ∈ D.O :=
        D.O.mul_mem (D.O.mul_mem hc_mem (D.O_σ _ hd_mem)) D.ε_mem
      have h2 : c * D.σ (d * D.ϖ⁻¹) * D.ε = D.ϖ⁻¹ := by
        rw [map_mul, sigma_inv, D.σ_ϖ, mul_inv]
        calc c * (D.σ d * (D.ε⁻¹ * D.ϖ⁻¹)) * D.ε
            = (c * D.σ d) * D.ϖ⁻¹ * (D.ε⁻¹ * D.ε) := by ring
          _ = D.ϖ⁻¹ := by rw [hcd, inv_mul_cancel₀ (eps_ne_zero D), one_mul, mul_one]
      rwa [h2] at h1
    exact D.ϖ_inv_not_mem hcontra
  · rintro (rfl | rfl)
    · -- s = 0
      intro δ τ
      refine ⟨weylElem0 D r K₀ δ τ, ?_, ?_⟩
      · intro v
        have h0 : ∀ w : HSpace D r K₀, stdLattice 0 w ↔
            (∀ i, w.1 i ∈ D.O) ∧ (∀ i, w.2.1 i ∈ D.O) ∧ (∀ j, w.2.2 j ∈ D.O) := by
          intro w; unfold stdLattice
          simp only [Nat.sub_zero]
          constructor
          · rintro ⟨h1, h2, _, h4⟩; exact ⟨h1, fun i => h2 i i.isLt, h4⟩
          · rintro ⟨h1, h2, h4⟩; exact ⟨h1, fun i _ => h2 i, fun i hi => absurd i.isLt (Nat.not_lt.mpr hi), h4⟩
        rw [h0, h0]
        constructor
        · rintro ⟨h1, h2, h4⟩
          refine ⟨fun j => ?_, fun j => ?_, h4⟩
          · dsimp only [weylElem0]; cases δ (τ.symm j); exact h1 _; exact h2 _
          · dsimp only [weylElem0]; cases δ (τ.symm j); exact h2 _; exact h1 _
        · rintro ⟨h1, h2, h4⟩
          refine ⟨fun i => ?_, fun i => ?_, h4⟩
          · have ha := h1 (τ i); have hb := h2 (τ i)
            dsimp only [weylElem0] at ha hb
            rw [Equiv.symm_apply_apply] at ha hb
            cases h : δ i
            · simpa [h] using ha
            · simpa [h] using hb
          · have ha := h1 (τ i); have hb := h2 (τ i)
            dsimp only [weylElem0] at ha hb
            rw [Equiv.symm_apply_apply] at ha hb
            cases h : δ i
            · simpa [h] using hb
            · simpa [h] using ha
      · intro i
        constructor
        · refine ⟨1, one_ne_zero, ?_⟩
          ext j
          · dsimp only [weylElem0, basisE, basisF]
            cases hδ : δ i <;> by_cases hj : j = τ i
            · subst hj; simp [hδ]
            · have hne : τ.symm j ≠ i := fun h => hj (by rw [← h, Equiv.apply_symm_apply])
              simp [hj, hne]
            · subst hj; simp [hδ]
            · have hne : τ.symm j ≠ i := fun h => hj (by rw [← h, Equiv.apply_symm_apply])
              simp [hj, hne]
          · dsimp only [weylElem0, basisE, basisF]
            cases hδ : δ i <;> by_cases hj : j = τ i
            · subst hj; simp [hδ]
            · have hne : τ.symm j ≠ i := fun h => hj (by rw [← h, Equiv.apply_symm_apply])
              simp [hj, hne]
            · subst hj; simp [hδ]
            · have hne : τ.symm j ≠ i := fun h => hj (by rw [← h, Equiv.apply_symm_apply])
              simp [hj, hne]
          · cases δ i <;> simp [weylElem0, basisE, basisF]
        · refine ⟨1, one_ne_zero, ?_⟩
          ext j
          · dsimp only [weylElem0, basisE, basisF]
            cases hδ : δ i <;> by_cases hj : j = τ i
            · subst hj; simp [hδ]
            · have hne : τ.symm j ≠ i := fun h => hj (by rw [← h, Equiv.apply_symm_apply])
              simp [hj, hne]
            · subst hj; simp [hδ]
            · have hne : τ.symm j ≠ i := fun h => hj (by rw [← h, Equiv.apply_symm_apply])
              simp [hj, hne]
          · dsimp only [weylElem0, basisE, basisF]
            cases hδ : δ i <;> by_cases hj : j = τ i
            · subst hj; simp [hδ]
            · have hne : τ.symm j ≠ i := fun h => hj (by rw [← h, Equiv.apply_symm_apply])
              simp [hj, hne]
            · subst hj; simp [hδ]
            · have hne : τ.symm j ≠ i := fun h => hj (by rw [← h, Equiv.apply_symm_apply])
              simp [hj, hne]
          · cases δ i <;> simp [weylElem0, basisE, basisF]
    · -- s = r
      intro δ τ
      refine ⟨weylElemR D s K₀ δ τ, ?_, ?_⟩
      · intro v
        have hr : ∀ w : HSpace D s K₀, stdLattice s w ↔
            (∀ i, w.1 i ∈ D.O) ∧ (∀ i, w.2.1 i * D.ϖ⁻¹ ∈ D.O) ∧ (∀ j, w.2.2 j ∈ D.O) := by
          intro w; unfold stdLattice
          simp only [Nat.sub_self]
          constructor
          · rintro ⟨h1, _, h3, h4⟩; exact ⟨h1, fun i => h3 i (Nat.zero_le _), h4⟩
          · rintro ⟨h1, h3, h4⟩; exact ⟨h1, fun _ hi => absurd hi (Nat.not_lt_zero _), fun i _ => h3 i, h4⟩
        rw [hr, hr]
        constructor
        · rintro ⟨h1, h3, h4⟩
          refine ⟨fun j => ?_, fun j => ?_, h4⟩
          · dsimp only [weylElemR]
            cases δ (τ.symm j)
            · exact h1 _
            · simp only [ite_true]
              rw [mul_comm]
              exact mul_sigma_varpi_inv_of_mul_varpi_inv D (h3 _)
          · dsimp only [weylElemR]
            cases δ (τ.symm j)
            · exact h3 _
            · simp only [ite_true]
              rw [show D.ϖ * v.1 (τ.symm j) * D.ϖ⁻¹ = v.1 (τ.symm j) by
                calc D.ϖ * v.1 (τ.symm j) * D.ϖ⁻¹ = (D.ϖ * D.ϖ⁻¹) * v.1 (τ.symm j) := by ring
                  _ = v.1 (τ.symm j) := by rw [mul_inv_cancel₀ D.ϖ_ne_zero, one_mul]]
              exact h1 _
        · rintro ⟨h1, h3, h4⟩
          refine ⟨fun i => ?_, fun i => ?_, h4⟩
          · have ha := h1 (τ i); have hb := h3 (τ i)
            dsimp only [weylElemR] at ha hb
            rw [Equiv.symm_apply_apply] at ha hb
            cases h : δ i
            · simpa [h] using ha
            · simp only [h, ite_true] at hb
              rwa [show D.ϖ * v.1 i * D.ϖ⁻¹ = v.1 i by
                calc D.ϖ * v.1 i * D.ϖ⁻¹ = (D.ϖ * D.ϖ⁻¹) * v.1 i := by ring
                  _ = v.1 i := by rw [mul_inv_cancel₀ D.ϖ_ne_zero, one_mul]] at hb
          · have ha := h1 (τ i); have hb := h3 (τ i)
            dsimp only [weylElemR] at ha hb
            rw [Equiv.symm_apply_apply] at ha hb
            cases h : δ i
            · simpa [h] using hb
            · simp only [h, ite_true] at ha
              rw [mul_comm] at ha
              exact mul_varpi_inv_of_mul_sigma_varpi_inv D ha
      · intro i
        constructor
        · refine ⟨if δ i then D.ϖ else 1, by cases δ i; exact one_ne_zero; exact D.ϖ_ne_zero, ?_⟩
          ext j
          · dsimp only [weylElemR, basisE, basisF]
            cases hδ : δ i <;> by_cases hj : j = τ i
            · subst hj; simp [hδ]
            · have hne : τ.symm j ≠ i := fun h => hj (by rw [← h, Equiv.apply_symm_apply])
              simp [hj, hne]
            · subst hj; simp [hδ]
            · have hne : τ.symm j ≠ i := fun h => hj (by rw [← h, Equiv.apply_symm_apply])
              simp [hj, hne]
          · dsimp only [weylElemR, basisE, basisF]
            cases hδ : δ i <;> by_cases hj : j = τ i
            · subst hj; simp [hδ]
            · have hne : τ.symm j ≠ i := fun h => hj (by rw [← h, Equiv.apply_symm_apply])
              simp [hj, hne]
            · subst hj; simp [hδ]
            · have hne : τ.symm j ≠ i := fun h => hj (by rw [← h, Equiv.apply_symm_apply])
              simp [hj, hne]
          · cases δ i <;> simp [weylElemR, basisE, basisF]
        · refine ⟨if δ i then (D.σ D.ϖ)⁻¹ else 1, by cases δ i; exact one_ne_zero; exact inv_ne_zero (sigma_varpi_ne_zero D), ?_⟩
          ext j
          · dsimp only [weylElemR, basisE, basisF]
            cases hδ : δ i <;> by_cases hj : j = τ i
            · subst hj; simp [hδ]
            · have hne : τ.symm j ≠ i := fun h => hj (by rw [← h, Equiv.apply_symm_apply])
              simp [hj, hne]
            · subst hj; simp [hδ]
            · have hne : τ.symm j ≠ i := fun h => hj (by rw [← h, Equiv.apply_symm_apply])
              simp [hj, hne]
          · dsimp only [weylElemR, basisE, basisF]
            cases hδ : δ i <;> by_cases hj : j = τ i
            · subst hj; simp [hδ]
            · have hne : τ.symm j ≠ i := fun h => hj (by rw [← h, Equiv.apply_symm_apply])
              simp [hj, hne]
            · subst hj; simp [hδ]
            · have hne : τ.symm j ≠ i := fun h => hj (by rw [← h, Equiv.apply_symm_apply])
              simp [hj, hne]
          · cases δ i <;> simp [weylElemR, basisE, basisF]

/-! ### Section 4: Part 3 — Goodness (`IsGoodLattice ↔ s = 0 ∨ s = r`) -/

private def unitaryId {E : Type} [Field E] (D : DVRQuadExt E) (r : ℕ) (K₀ : AnisoKernel D) :
    UnitaryGroup D r K₀ where
  toFun v := v
  invFun v := v
  left_inv _ := rfl
  right_inv _ := rfl
  map_add _ _ := rfl
  map_smul _ _ := rfl
  map_herm _ _ := rfl

private def unitaryInv {E : Type} [Field E] {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (g : UnitaryGroup D r K₀) : UnitaryGroup D r K₀ where
  toFun := g.invFun
  invFun := g.toFun
  left_inv := g.right_inv
  right_inv := g.left_inv
  map_add u v := by
    have := g.left_inv (g.invFun u + g.invFun v)
    rw [g.map_add, g.right_inv, g.right_inv] at this
    exact this
  map_smul a v := by
    have := g.left_inv (a • g.invFun v)
    rw [g.map_smul, g.right_inv] at this
    exact this
  map_herm u v := by
    have := g.map_herm (g.invFun u) (g.invFun v)
    rw [g.right_inv, g.right_inv] at this
    exact this.symm

/-- Scaling on coordinate `0` (`e_0 ↦ c e_0`, `f_0 ↦ σ(c)⁻¹ f_0`, `id` elsewhere). -/
private def diag0 {E : Type} [Field E] (D : DVRQuadExt E) (r : ℕ) (K₀ : AnisoKernel D)
    (hr : 0 < r) (c : E) (hc : c ≠ 0) : UnitaryGroup D r K₀ where
  toFun v :=
    (fun i => if i = ⟨0, hr⟩ then c * v.1 i else v.1 i,
     fun i => if i = ⟨0, hr⟩ then (D.σ c)⁻¹ * v.2.1 i else v.2.1 i,
     v.2.2)
  invFun v :=
    (fun i => if i = ⟨0, hr⟩ then c⁻¹ * v.1 i else v.1 i,
     fun i => if i = ⟨0, hr⟩ then D.σ c * v.2.1 i else v.2.1 i,
     v.2.2)
  left_inv v := by
    have hσc : D.σ c ≠ 0 := fun h => hc (by have := congrArg D.σ h; rwa [D.σ_invol, sigma_zero] at this)
    ext i
    · by_cases hi : i = ⟨0, hr⟩ <;> simp [hi, hc]
    · by_cases hi : i = ⟨0, hr⟩ <;> simp [hi, hσc]
    · rfl
  right_inv v := by
    have hσc : D.σ c ≠ 0 := fun h => hc (by have := congrArg D.σ h; rwa [D.σ_invol, sigma_zero] at this)
    ext i
    · by_cases hi : i = ⟨0, hr⟩ <;> simp [hi, hc]
    · by_cases hi : i = ⟨0, hr⟩ <;> simp [hi, hσc]
    · rfl
  map_add u v := by
    ext i
    · by_cases hi : i = ⟨0, hr⟩ <;> simp [hi, mul_add]
    · by_cases hi : i = ⟨0, hr⟩ <;> simp [hi, mul_add]
    · rfl
  map_smul a v := by
    ext i
    · by_cases hi : i = ⟨0, hr⟩ <;> simp [hi, mul_left_comm]
    · by_cases hi : i = ⟨0, hr⟩ <;> simp [hi, mul_left_comm]
    · rfl
  map_herm u w := by
    have hσc : D.σ c ≠ 0 := fun h => hc (by have := congrArg D.σ h; rwa [D.σ_invol, sigma_zero] at this)
    unfold hermForm
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    split_ifs
    · simp only [map_mul, sigma_inv, D.σ_invol]
      have h1 : c * u.1 i * (c⁻¹ * D.σ (w.2.1 i)) = u.1 i * D.σ (w.2.1 i) := by
        calc c * u.1 i * (c⁻¹ * D.σ (w.2.1 i)) = (c * c⁻¹) * (u.1 i * D.σ (w.2.1 i)) := by ring
          _ = u.1 i * D.σ (w.2.1 i) := by rw [mul_inv_cancel₀ hc, one_mul]
      have h2 : (D.σ c)⁻¹ * u.2.1 i * (D.σ c * D.σ (w.1 i)) = u.2.1 i * D.σ (w.1 i) := by
        calc (D.σ c)⁻¹ * u.2.1 i * (D.σ c * D.σ (w.1 i)) = ((D.σ c)⁻¹ * D.σ c) * (u.2.1 i * D.σ (w.1 i)) := by ring
          _ = u.2.1 i * D.σ (w.1 i) := by rw [inv_mul_cancel₀ hσc, one_mul]
      rw [h1, h2]
    · rfl

/-- Eichler transvection fixing `f_0` and mapping `e_0 ↦ e_0 + y₀ f_0 + v'`, where `v'` has
    0-th hyperbolic coordinates `0` and `y₀ + σ(y₀) + h(v', v') = 0`. -/
private def eichlerE0 {E : Type} [Field E] (D : DVRQuadExt E) (r : ℕ) (K₀ : AnisoKernel D)
    (hr : 0 < r) (y₀ : E) (v' : HSpace D r K₀)
    (hv'1 : v'.1 ⟨0, hr⟩ = 0) (hv'2 : v'.2.1 ⟨0, hr⟩ = 0)
    (hiso : y₀ + D.σ y₀ + hermForm v' v' = 0) : UnitaryGroup D r K₀ where
  toFun u :=
    (fun i => if i = ⟨0, hr⟩ then u.1 i else u.1 i + u.1 ⟨0, hr⟩ * v'.1 i,
     fun i => if i = ⟨0, hr⟩ then u.2.1 i + u.1 ⟨0, hr⟩ * y₀ - hermForm (fun j => if j = ⟨0, hr⟩ then 0 else u.1 j, fun j => if j = ⟨0, hr⟩ then 0 else u.2.1 j, u.2.2) v'
              else u.2.1 i + u.1 ⟨0, hr⟩ * v'.2.1 i,
     u.2.2 + u.1 ⟨0, hr⟩ • v'.2.2)
  invFun u :=
    (fun i => if i = ⟨0, hr⟩ then u.1 i else u.1 i - u.1 ⟨0, hr⟩ * v'.1 i,
     fun i => if i = ⟨0, hr⟩ then u.2.1 i + u.1 ⟨0, hr⟩ * D.σ y₀ + hermForm (fun j => if j = ⟨0, hr⟩ then 0 else u.1 j, fun j => if j = ⟨0, hr⟩ then 0 else u.2.1 j, u.2.2) v'
              else u.2.1 i - u.1 ⟨0, hr⟩ * v'.2.1 i,
     u.2.2 - u.1 ⟨0, hr⟩ • v'.2.2)
  left_inv u := by
    -- Direct algebraic check using `hiso`
    have hproj : ∀ w : HSpace D r K₀,
        hermForm (fun j => if j = ⟨0, hr⟩ then 0 else w.1 j, fun j => if j = ⟨0, hr⟩ then 0 else w.2.1 j, w.2.2) v' =
        hermForm w v' := by
      intro w; unfold hermForm; congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = ⟨0, hr⟩
      · subst hj; simp [hv'1, hv'2, sigma_zero]
      · simp [hj]
    ext i
    · by_cases hi : i = ⟨0, hr⟩
      · subst hi; simp
      · simp [hi]
    · by_cases hi : i = ⟨0, hr⟩
      · subst hi
        simp only [ite_true, hproj]
        have h1 : hermForm (fun j => if j = ⟨0, hr⟩ then u.1 j else u.1 j + u.1 ⟨0, hr⟩ * v'.1 j,
            fun j => if j = ⟨0, hr⟩ then u.2.1 j + u.1 ⟨0, hr⟩ * y₀ - hermForm u v' else u.2.1 j + u.1 ⟨0, hr⟩ * v'.2.1 j,
            u.2.2 + u.1 ⟨0, hr⟩ • v'.2.2) v' =
            hermForm u v' + u.1 ⟨0, hr⟩ * hermForm v' v' := by
          change (∑ j : Fin r,
              ((if j = ⟨0, hr⟩ then u.1 j else u.1 j + u.1 ⟨0, hr⟩ * v'.1 j) * D.σ (v'.2.1 j) +
               (if j = ⟨0, hr⟩ then u.2.1 j + u.1 ⟨0, hr⟩ * y₀ - hermForm u v' else u.2.1 j + u.1 ⟨0, hr⟩ * v'.2.1 j) * D.σ (v'.1 j))) +
              K₀.h₀ (u.2.2 + u.1 ⟨0, hr⟩ • v'.2.2) v'.2.2 =
              (∑ j : Fin r, (u.1 j * D.σ (v'.2.1 j) + u.2.1 j * D.σ (v'.1 j))) + K₀.h₀ u.2.2 v'.2.2 +
              u.1 ⟨0, hr⟩ * ((∑ j : Fin r, (v'.1 j * D.σ (v'.2.1 j) + v'.2.1 j * D.σ (v'.1 j))) + K₀.h₀ v'.2.2 v'.2.2)
          rw [K₀.h₀_add_left, K₀.h₀_smul_left]
          have hsum : ∑ j : Fin r,
              ((if j = ⟨0, hr⟩ then u.1 j else u.1 j + u.1 ⟨0, hr⟩ * v'.1 j) * D.σ (v'.2.1 j) +
               (if j = ⟨0, hr⟩ then u.2.1 j + u.1 ⟨0, hr⟩ * y₀ - hermForm u v' else u.2.1 j + u.1 ⟨0, hr⟩ * v'.2.1 j) * D.σ (v'.1 j)) =
              (∑ j : Fin r, (u.1 j * D.σ (v'.2.1 j) + u.2.1 j * D.σ (v'.1 j))) +
              u.1 ⟨0, hr⟩ * (∑ j : Fin r, (v'.1 j * D.σ (v'.2.1 j) + v'.2.1 j * D.σ (v'.1 j))) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hj : j = ⟨0, hr⟩
            · subst hj; simp [hv'1, hv'2, sigma_zero]
            · simp [hj]; ring
          rw [hsum]; ring
        rw [hproj (fun j => if j = ⟨0, hr⟩ then u.1 j else u.1 j + u.1 ⟨0, hr⟩ * v'.1 j,
            fun j => if j = ⟨0, hr⟩ then u.2.1 j + u.1 ⟨0, hr⟩ * y₀ - hermForm u v' else u.2.1 j + u.1 ⟨0, hr⟩ * v'.2.1 j,
            u.2.2 + u.1 ⟨0, hr⟩ • v'.2.2), h1]
        have : u.2.1 ⟨0, hr⟩ + u.1 ⟨0, hr⟩ * y₀ - hermForm u v' + u.1 ⟨0, hr⟩ * D.σ y₀ +
            (hermForm u v' + u.1 ⟨0, hr⟩ * hermForm v' v') =
            u.2.1 ⟨0, hr⟩ + u.1 ⟨0, hr⟩ * (y₀ + D.σ y₀ + hermForm v' v') := by ring
        rw [this, hiso, mul_zero, add_zero]
      · simp [hi]
    · simp
  right_inv u := by
    have hproj : ∀ w : HSpace D r K₀,
        hermForm (fun j => if j = ⟨0, hr⟩ then 0 else w.1 j, fun j => if j = ⟨0, hr⟩ then 0 else w.2.1 j, w.2.2) v' =
        hermForm w v' := by
      intro w; unfold hermForm; congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = ⟨0, hr⟩
      · subst hj; simp [hv'1, hv'2, sigma_zero]
      · simp [hj]
    ext i
    · by_cases hi : i = ⟨0, hr⟩
      · subst hi; simp
      · simp [hi]
    · by_cases hi : i = ⟨0, hr⟩
      · subst hi
        simp only [ite_true, hproj]
        have h1 : hermForm (fun j => if j = ⟨0, hr⟩ then u.1 j else u.1 j - u.1 ⟨0, hr⟩ * v'.1 j,
            fun j => if j = ⟨0, hr⟩ then u.2.1 j + u.1 ⟨0, hr⟩ * D.σ y₀ + hermForm u v' else u.2.1 j - u.1 ⟨0, hr⟩ * v'.2.1 j,
            u.2.2 - u.1 ⟨0, hr⟩ • v'.2.2) v' =
            hermForm u v' - u.1 ⟨0, hr⟩ * hermForm v' v' := by
          change (∑ j : Fin r,
              ((if j = ⟨0, hr⟩ then u.1 j else u.1 j - u.1 ⟨0, hr⟩ * v'.1 j) * D.σ (v'.2.1 j) +
               (if j = ⟨0, hr⟩ then u.2.1 j + u.1 ⟨0, hr⟩ * D.σ y₀ + hermForm u v' else u.2.1 j - u.1 ⟨0, hr⟩ * v'.2.1 j) * D.σ (v'.1 j))) +
              K₀.h₀ (u.2.2 - u.1 ⟨0, hr⟩ • v'.2.2) v'.2.2 =
              (∑ j : Fin r, (u.1 j * D.σ (v'.2.1 j) + u.2.1 j * D.σ (v'.1 j))) + K₀.h₀ u.2.2 v'.2.2 -
              u.1 ⟨0, hr⟩ * ((∑ j : Fin r, (v'.1 j * D.σ (v'.2.1 j) + v'.2.1 j * D.σ (v'.1 j))) + K₀.h₀ v'.2.2 v'.2.2)
          have hsub : u.2.2 - u.1 ⟨0, hr⟩ • v'.2.2 = u.2.2 + (-u.1 ⟨0, hr⟩) • v'.2.2 := by
            ext j; simp [sub_eq_add_neg]
          rw [hsub, K₀.h₀_add_left, K₀.h₀_smul_left]
          have hsum : ∑ j : Fin r,
              ((if j = ⟨0, hr⟩ then u.1 j else u.1 j - u.1 ⟨0, hr⟩ * v'.1 j) * D.σ (v'.2.1 j) +
               (if j = ⟨0, hr⟩ then u.2.1 j + u.1 ⟨0, hr⟩ * D.σ y₀ + hermForm u v' else u.2.1 j - u.1 ⟨0, hr⟩ * v'.2.1 j) * D.σ (v'.1 j)) =
              (∑ j : Fin r, (u.1 j * D.σ (v'.2.1 j) + u.2.1 j * D.σ (v'.1 j))) -
              u.1 ⟨0, hr⟩ * (∑ j : Fin r, (v'.1 j * D.σ (v'.2.1 j) + v'.2.1 j * D.σ (v'.1 j))) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hj : j = ⟨0, hr⟩
            · subst hj; simp [hv'1, hv'2, sigma_zero]
            · simp [hj]; ring
          rw [hsum]; ring
        rw [hproj (fun j => if j = ⟨0, hr⟩ then u.1 j else u.1 j - u.1 ⟨0, hr⟩ * v'.1 j,
            fun j => if j = ⟨0, hr⟩ then u.2.1 j + u.1 ⟨0, hr⟩ * D.σ y₀ + hermForm u v' else u.2.1 j - u.1 ⟨0, hr⟩ * v'.2.1 j,
            u.2.2 - u.1 ⟨0, hr⟩ • v'.2.2), h1]
        have : u.2.1 ⟨0, hr⟩ + u.1 ⟨0, hr⟩ * D.σ y₀ + hermForm u v' + u.1 ⟨0, hr⟩ * y₀ -
            (hermForm u v' - u.1 ⟨0, hr⟩ * hermForm v' v') =
            u.2.1 ⟨0, hr⟩ + u.1 ⟨0, hr⟩ * (y₀ + D.σ y₀ + hermForm v' v') := by ring
        rw [this, hiso, mul_zero, add_zero]
      · simp [hi]
    · simp
  map_add u w := by
    have hproj : ∀ x : HSpace D r K₀,
        hermForm (fun j => if j = ⟨0, hr⟩ then 0 else x.1 j, fun j => if j = ⟨0, hr⟩ then 0 else x.2.1 j, x.2.2) v' =
        hermForm x v' := by
      intro x; unfold hermForm; congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = ⟨0, hr⟩
      · subst hj; simp [hv'1, hv'2, sigma_zero]
      · simp [hj]
    ext i
    · by_cases hi : i = ⟨0, hr⟩
      · subst hi; simp
      · simp [hi]; ring
    · by_cases hi : i = ⟨0, hr⟩
      · subst hi
        simp only [ite_true]
        have hadd : (fun j => if j = ⟨0, hr⟩ then 0 else (u + w).1 j,
            fun j => if j = ⟨0, hr⟩ then 0 else (u + w).2.1 j, (u + w).2.2) =
            (fun j => if j = ⟨0, hr⟩ then 0 else u.1 j, fun j => if j = ⟨0, hr⟩ then 0 else u.2.1 j, u.2.2) +
            (fun j => if j = ⟨0, hr⟩ then 0 else w.1 j, fun j => if j = ⟨0, hr⟩ then 0 else w.2.1 j, w.2.2) := by
          ext j <;> simp <;> split_ifs <;> simp
        rw [hadd, hermForm_add_left]
        change u.2.1 ⟨0, hr⟩ + w.2.1 ⟨0, hr⟩ + (u.1 ⟨0, hr⟩ + w.1 ⟨0, hr⟩) * y₀ - (_ + _) =
          (u.2.1 ⟨0, hr⟩ + u.1 ⟨0, hr⟩ * y₀ - _) + (w.2.1 ⟨0, hr⟩ + w.1 ⟨0, hr⟩ * y₀ - _)
        ring
      · simp [hi]; ring
    · simp; ring
  map_smul a u := by
    ext i
    · by_cases hi : i = ⟨0, hr⟩
      · subst hi; simp
      · simp [hi]; ring
    · by_cases hi : i = ⟨0, hr⟩
      · subst hi
        simp only [ite_true]
        have hsm : (fun j => if j = ⟨0, hr⟩ then 0 else (a • u).1 j,
            fun j => if j = ⟨0, hr⟩ then 0 else (a • u).2.1 j, (a • u).2.2) =
            a • (fun j => if j = ⟨0, hr⟩ then 0 else u.1 j, fun j => if j = ⟨0, hr⟩ then 0 else u.2.1 j, u.2.2) := by
          ext j <;> simp
        rw [hsm, hermForm_smul_left]
        change a * u.2.1 ⟨0, hr⟩ + (a * u.1 ⟨0, hr⟩) * y₀ - a * _ = a * (u.2.1 ⟨0, hr⟩ + u.1 ⟨0, hr⟩ * y₀ - _)
        ring
      · simp [hi]; ring
    · change a * u.2.2 i + a * u.1 ⟨0, hr⟩ * v'.2.2 i = a * (u.2.2 i + u.1 ⟨0, hr⟩ * v'.2.2 i); ring
  map_herm u w := by
    have hproj : ∀ x : HSpace D r K₀,
        hermForm (fun j => if j = ⟨0, hr⟩ then 0 else x.1 j, fun j => if j = ⟨0, hr⟩ then 0 else x.2.1 j, x.2.2) v' =
        hermForm x v' := by
      intro x; unfold hermForm; congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = ⟨0, hr⟩
      · subst hj; simp [hv'1, hv'2, sigma_zero]
      · simp [hj]
    simp only [hproj]
    change (∑ i : Fin r,
        ((if i = ⟨0, hr⟩ then u.1 i else u.1 i + u.1 ⟨0, hr⟩ * v'.1 i) *
          D.σ (if i = ⟨0, hr⟩ then w.2.1 i + w.1 ⟨0, hr⟩ * y₀ - hermForm w v' else w.2.1 i + w.1 ⟨0, hr⟩ * v'.2.1 i) +
         (if i = ⟨0, hr⟩ then u.2.1 i + u.1 ⟨0, hr⟩ * y₀ - hermForm u v' else u.2.1 i + u.1 ⟨0, hr⟩ * v'.2.1 i) *
          D.σ (if i = ⟨0, hr⟩ then w.1 i else w.1 i + w.1 ⟨0, hr⟩ * v'.1 i))) +
      K₀.h₀ (u.2.2 + u.1 ⟨0, hr⟩ • v'.2.2) (w.2.2 + w.1 ⟨0, hr⟩ • v'.2.2) =
      (∑ i : Fin r, (u.1 i * D.σ (w.2.1 i) + u.2.1 i * D.σ (w.1 i))) + K₀.h₀ u.2.2 w.2.2
    rw [K₀.h₀_add_left, h0_add_right, h0_add_right, K₀.h₀_smul_left, K₀.h₀_smul_left,
      h0_smul_right, h0_smul_right]
    have hsum : ∑ i : Fin r,
        ((if i = ⟨0, hr⟩ then u.1 i else u.1 i + u.1 ⟨0, hr⟩ * v'.1 i) *
          D.σ (if i = ⟨0, hr⟩ then w.2.1 i + w.1 ⟨0, hr⟩ * y₀ - hermForm w v' else w.2.1 i + w.1 ⟨0, hr⟩ * v'.2.1 i) +
         (if i = ⟨0, hr⟩ then u.2.1 i + u.1 ⟨0, hr⟩ * y₀ - hermForm u v' else u.2.1 i + u.1 ⟨0, hr⟩ * v'.2.1 i) *
          D.σ (if i = ⟨0, hr⟩ then w.1 i else w.1 i + w.1 ⟨0, hr⟩ * v'.1 i)) =
        (∑ i : Fin r, (u.1 i * D.σ (w.2.1 i) + u.2.1 i * D.σ (w.1 i))) +
        u.1 ⟨0, hr⟩ * D.σ (w.1 ⟨0, hr⟩) * (y₀ + D.σ y₀ + ∑ i : Fin r, (v'.1 i * D.σ (v'.2.1 i) + v'.2.1 i * D.σ (v'.1 i))) +
        u.1 ⟨0, hr⟩ * ((∑ i : Fin r, (v'.1 i * D.σ (w.2.1 i) + v'.2.1 i * D.σ (w.1 i))) - D.σ (hermForm w v')) +
        D.σ (w.1 ⟨0, hr⟩) * ((∑ i : Fin r, (u.1 i * D.σ (v'.2.1 i) + u.2.1 i * D.σ (v'.1 i))) - hermForm u v') := by
      -- Split at `i = ⟨0, hr⟩`
      have hsplit : ∀ f : Fin r → E, ∑ i : Fin r, f i = f ⟨0, hr⟩ + ∑ i ∈ Finset.univ.erase ⟨0, hr⟩, f i :=
        fun f => (Finset.add_sum_erase Finset.univ f (Finset.mem_univ ⟨0, hr⟩)).symm
      rw [hsplit, hsplit (fun i => u.1 i * D.σ (w.2.1 i) + u.2.1 i * D.σ (w.1 i)),
          hsplit (fun i => v'.1 i * D.σ (v'.2.1 i) + v'.2.1 i * D.σ (v'.1 i)),
          hsplit (fun i => v'.1 i * D.σ (w.2.1 i) + v'.2.1 i * D.σ (w.1 i)),
          hsplit (fun i => u.1 i * D.σ (v'.2.1 i) + u.2.1 i * D.σ (v'.1 i))]
      simp only [ite_true, hv'1, hv'2, zero_mul, sigma_zero, mul_zero, add_zero, zero_add,
        map_sub, map_add, map_mul]
      have herase : ∑ i ∈ Finset.univ.erase ⟨0, hr⟩,
          ((if i = ⟨0, hr⟩ then u.1 i else u.1 i + u.1 ⟨0, hr⟩ * v'.1 i) *
            D.σ (if i = ⟨0, hr⟩ then w.2.1 i + w.1 ⟨0, hr⟩ * y₀ - hermForm w v' else w.2.1 i + w.1 ⟨0, hr⟩ * v'.2.1 i) +
           (if i = ⟨0, hr⟩ then u.2.1 i + u.1 ⟨0, hr⟩ * y₀ - hermForm u v' else u.2.1 i + u.1 ⟨0, hr⟩ * v'.2.1 i) *
            D.σ (if i = ⟨0, hr⟩ then w.1 i else w.1 i + w.1 ⟨0, hr⟩ * v'.1 i)) =
          (∑ i ∈ Finset.univ.erase ⟨0, hr⟩, (u.1 i * D.σ (w.2.1 i) + u.2.1 i * D.σ (w.1 i))) +
          u.1 ⟨0, hr⟩ * D.σ (w.1 ⟨0, hr⟩) * (∑ i ∈ Finset.univ.erase ⟨0, hr⟩, (v'.1 i * D.σ (v'.2.1 i) + v'.2.1 i * D.σ (v'.1 i))) +
          u.1 ⟨0, hr⟩ * (∑ i ∈ Finset.univ.erase ⟨0, hr⟩, (v'.1 i * D.σ (w.2.1 i) + v'.2.1 i * D.σ (w.1 i))) +
          D.σ (w.1 ⟨0, hr⟩) * (∑ i ∈ Finset.univ.erase ⟨0, hr⟩, (u.1 i * D.σ (v'.2.1 i) + u.2.1 i * D.σ (v'.1 i))) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ ⟨0, hr⟩ := (Finset.mem_erase.mp hi).1
        simp only [hne, ite_false, map_add, map_mul]
        ring
      rw [herase]; ring
    rw [hsum]
    have hhw : D.σ (hermForm w v') = hermForm v' w := (hermForm_herm w v').symm
    rw [hhw]
    unfold hermForm at hiso ⊢
    have hfin : (∑ i : Fin r, (u.1 i * D.σ (w.2.1 i) + u.2.1 i * D.σ (w.1 i))) +
        u.1 ⟨0, hr⟩ * D.σ (w.1 ⟨0, hr⟩) * (y₀ + D.σ y₀ + ∑ i : Fin r, (v'.1 i * D.σ (v'.2.1 i) + v'.2.1 i * D.σ (v'.1 i))) +
        u.1 ⟨0, hr⟩ * ((∑ i : Fin r, (v'.1 i * D.σ (w.2.1 i) + v'.2.1 i * D.σ (w.1 i))) -
          ((∑ i : Fin r, (v'.1 i * D.σ (w.2.1 i) + v'.2.1 i * D.σ (w.1 i))) + K₀.h₀ v'.2.2 w.2.2)) +
        D.σ (w.1 ⟨0, hr⟩) * ((∑ i : Fin r, (u.1 i * D.σ (v'.2.1 i) + u.2.1 i * D.σ (v'.1 i))) -
          ((∑ i : Fin r, (u.1 i * D.σ (v'.2.1 i) + u.2.1 i * D.σ (v'.1 i))) + K₀.h₀ u.2.2 v'.2.2)) +
        (K₀.h₀ u.2.2 w.2.2 + D.σ (w.1 ⟨0, hr⟩) * K₀.h₀ u.2.2 v'.2.2 +
          (u.1 ⟨0, hr⟩ * K₀.h₀ v'.2.2 w.2.2 + u.1 ⟨0, hr⟩ * (D.σ (w.1 ⟨0, hr⟩) * K₀.h₀ v'.2.2 v'.2.2))) =
        (∑ i : Fin r, (u.1 i * D.σ (w.2.1 i) + u.2.1 i * D.σ (w.1 i))) + K₀.h₀ u.2.2 w.2.2 +
        u.1 ⟨0, hr⟩ * D.σ (w.1 ⟨0, hr⟩) * (y₀ + D.σ y₀ + ((∑ i : Fin r, (v'.1 i * D.σ (v'.2.1 i) + v'.2.1 i * D.σ (v'.1 i))) + K₀.h₀ v'.2.2 v'.2.2)) := by
      ring
    rw [hfin, hiso, mul_zero, add_zero]

/-- Existence of `k ∈ K_s` mapping any nonzero isotropic vector `v` into `E e_0`, for `s = 0` or `s = r`. -/
private lemma exists_stab_map_iso_to_e0 {E : Type} [Field E] (D : DVRQuadExt E) (r : ℕ)
    (K₀ : AnisoKernel D) (hr : 0 < r) (s : ℕ) (hs : s = 0 ∨ s = r)
    (v : HSpace D r K₀) (hv_ne : v ≠ 0) (hv_iso : hermForm v v = 0) :
    ∃ k : UnitaryGroup D r K₀, IsLatticeStab s k ∧ ∃ c : E, c ≠ 0 ∧ k.toFun v = c • basisE ⟨0, hr⟩ := by
  -- Step 1: Scale `v` so `v ∈ L_s \ ϖ L_s` (primitive in `L_s`)
  -- Package all `2r + d₀` coordinates (with `y_i` divided by `ϖ` when `s = r`)
  let coords : Fin (r + r + K₀.d₀) → E := fun idx =>
    if h1 : idx.val < r then v.1 ⟨idx.val, h1⟩
    else if h2 : idx.val < r + r then
      if s = 0 then v.2.1 ⟨idx.val - r, by omega⟩ else v.2.1 ⟨idx.val - r, by omega⟩ * D.ϖ⁻¹
    else v.2.2 ⟨idx.val - (r + r), by omega⟩
  have hcoords_ne : ∃ idx, coords idx ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hv_ne
    ext i
    · have h := hall ⟨i.val, by omega⟩
      dsimp only [coords] at h; rw [dif_pos i.isLt] at h; exact h
    · have h := hall ⟨r + i.val, by omega⟩
      dsimp only [coords] at h
      have h1 : ¬ r + i.val < r := by omega
      have h2 : r + i.val < r + r := by omega
      rw [dif_neg h1, dif_pos h2] at h
      simp only [Nat.add_sub_cancel_left] at h
      split_ifs at h
      · exact h
      · exact (mul_eq_zero.mp h).resolve_right (inv_ne_zero D.ϖ_ne_zero)
    · have h := hall ⟨r + r + i.val, by omega⟩
      dsimp only [coords] at h
      have h1 : ¬ r + r + i.val < r := by omega
      have h2 : ¬ r + r + i.val < r + r := by omega
      rw [dif_neg h1, dif_neg h2] at h
      simpa [Nat.add_sub_cancel_left] using h
  rcases exists_min_val D coords hcoords_ne with ⟨idx₀, hidx₀_ne, hmin⟩
  let a : E := (coords idx₀)⁻¹
  have ha_ne : a ≠ 0 := inv_ne_zero hidx₀_ne
  let w : HSpace D r K₀ := a • v
  have hw_iso : hermForm w w = 0 := by
    rw [hermForm_smul_left, hermForm_smul_right, hv_iso, mul_zero, mul_zero]
  have hw_lat : stdLattice s w := by
    rcases hs with rfl | rfl
    · refine ⟨fun i => ?_, fun i _ => ?_, fun i hi => absurd i.isLt (Nat.not_lt.mpr (by simpa using hi)), fun j => ?_⟩
      · have h := hmin ⟨i.val, by omega⟩
        dsimp only [coords] at h; rw [dif_pos i.isLt] at h
        change a * v.1 i ∈ D.O; rw [mul_comm]; exact h
      · have h := hmin ⟨r + i.val, by omega⟩
        dsimp only [coords] at h
        rw [dif_neg (by omega), dif_pos (by omega)] at h
        simp only [Nat.add_sub_cancel_left, ite_true] at h
        change a * v.2.1 i ∈ D.O; rw [mul_comm]; exact h
      · have h := hmin ⟨r + r + j.val, by omega⟩
        dsimp only [coords] at h
        rw [dif_neg (by omega), dif_neg (by omega)] at h
        simp only [Nat.add_sub_cancel_left] at h
        change a * v.2.2 j ∈ D.O; rw [mul_comm]; exact h
    · refine ⟨fun i => ?_, fun _ hi => absurd hi (by simp), fun i _ => ?_, fun j => ?_⟩
      · have h := hmin ⟨i.val, by omega⟩
        dsimp only [coords] at h; rw [dif_pos i.isLt] at h
        change a * v.1 i ∈ D.O; rw [mul_comm]; exact h
      · have h := hmin ⟨s + i.val, by omega⟩
        dsimp only [coords] at h
        rw [dif_neg (by omega), dif_pos (by omega)] at h
        simp only [Nat.add_sub_cancel_left, show s ≠ 0 from ne_of_gt hr, ite_false] at h
        change (a * v.2.1 i) * D.ϖ⁻¹ ∈ D.O
        rw [mul_assoc, mul_comm a]
        simpa [a, coords, show s ≠ 0 from ne_of_gt hr] using h
      · have h := hmin ⟨s + s + j.val, by omega⟩
        dsimp only [coords] at h
        rw [dif_neg (by omega), dif_neg (by omega)] at h
        simp only [Nat.add_sub_cancel_left] at h
        change a * v.2.2 j ∈ D.O; rw [mul_comm]; exact h
  -- Step 2: Some hyperbolic coordinate of `w` is a unit (in `O×`, or `ϖ O×` for `y_i` when `s = r`)!
  have hhyp_unit : (∃ i : Fin r, w.1 i ≠ 0 ∧ (w.1 i)⁻¹ ∈ D.O) ∨
      (∃ i : Fin r, (if s = 0 then w.2.1 i else w.2.1 i * D.ϖ⁻¹) ≠ 0 ∧
        (if s = 0 then w.2.1 i else w.2.1 i * D.ϖ⁻¹)⁻¹ ∈ D.O) := by
    by_contra hno
    push Not at hno
    -- Then every `w.1 i * ϖ⁻¹ ∈ O` and every `(w.2.1 i / ϖ^?) * ϖ⁻¹ ∈ O`, so `h₀(w.2.2, w.2.2) ∈ ϖ σ(ϖ) O`!
    have hw1_div : ∀ i : Fin r, w.1 i * D.ϖ⁻¹ ∈ D.O := by
      intro i
      by_cases h0 : w.1 i = 0
      · rw [h0, zero_mul]; exact D.O.zero_mem
      · rcases D.val_decomp (w.1 i) h0 with ⟨k, u, hu, huinv, hdec⟩
        have hk : 1 ≤ k := by
          by_contra hlt; push Not at hlt
          have hmem : w.1 i ∈ D.O := hw_lat.1 i
          have hk0 : 0 ≤ k := by
            by_contra hneg; push Not at hneg
            have : D.ϖ ^ k ∈ D.O := by
              have hmul := D.O.mul_mem hmem huinv
              rw [hdec] at hmul
              have : u * D.ϖ ^ k * u⁻¹ = D.ϖ ^ k := by
                have hu0 : u ≠ 0 := fun h => h0 (by rw [hdec, h, zero_mul])
                calc u * D.ϖ ^ k * u⁻¹ = (u * u⁻¹) * D.ϖ ^ k := by ring
                  _ = D.ϖ ^ k := by rw [mul_inv_cancel₀ hu0, one_mul]
              rwa [this] at hmul
            exact zpow_not_mem_O D hneg this
          have hk_eq : k = 0 := by omega
          have hinv : (w.1 i)⁻¹ ∈ D.O := by
            rw [hdec, hk_eq, zpow_zero, mul_one]; exact huinv
          exact hno.1 i h0 hinv
        rw [hdec, show u * D.ϖ ^ k * D.ϖ⁻¹ = u * D.ϖ ^ (k - 1) by
          rw [mul_assoc, ← zpow_neg_one, ← zpow_add₀ D.ϖ_ne_zero]; rfl]
        exact D.O.mul_mem hu (zpow_mem_O D (by omega))
    have hw2_div : ∀ i : Fin r, (if s = 0 then w.2.1 i else w.2.1 i * D.ϖ⁻¹) * D.ϖ⁻¹ ∈ D.O := by
      intro i
      let c := if s = 0 then w.2.1 i else w.2.1 i * D.ϖ⁻¹
      have hc_mem : c ∈ D.O := by
        dsimp only [c]; rcases hs with rfl | rfl
        · simp only [ite_true]; exact hw_lat.2.1 i (by simp)
        · simp only [show s ≠ 0 from ne_of_gt hr, ite_false]; exact hw_lat.2.2.1 i (by simp)
      by_cases h0 : c = 0
      · change c * D.ϖ⁻¹ ∈ D.O; rw [h0, zero_mul]; exact D.O.zero_mem
      · rcases D.val_decomp c h0 with ⟨k, u, hu, huinv, hdec⟩
        have hk : 1 ≤ k := by
          by_contra hlt; push Not at hlt
          have hk0 : 0 ≤ k := by
            by_contra hneg; push Not at hneg
            have : D.ϖ ^ k ∈ D.O := by
              have hmul := D.O.mul_mem hc_mem huinv
              rw [hdec] at hmul
              have : u * D.ϖ ^ k * u⁻¹ = D.ϖ ^ k := by
                have hu0 : u ≠ 0 := fun h => h0 (by rw [hdec, h, zero_mul])
                calc u * D.ϖ ^ k * u⁻¹ = (u * u⁻¹) * D.ϖ ^ k := by ring
                  _ = D.ϖ ^ k := by rw [mul_inv_cancel₀ hu0, one_mul]
              rwa [this] at hmul
            exact zpow_not_mem_O D hneg this
          have hk_eq : k = 0 := by omega
          have hinv : c⁻¹ ∈ D.O := by rw [hdec, hk_eq, zpow_zero, mul_one]; exact huinv
          exact hno.2 i h0 hinv
        change c * D.ϖ⁻¹ ∈ D.O
        rw [hdec, show u * D.ϖ ^ k * D.ϖ⁻¹ = u * D.ϖ ^ (k - 1) by
          rw [mul_assoc, ← zpow_neg_one, ← zpow_add₀ D.ϖ_ne_zero]; rfl]
        exact D.O.mul_mem hu (zpow_mem_O D (by omega))
    have hh0_div : K₀.h₀ w.2.2 w.2.2 * (D.ϖ * D.σ D.ϖ)⁻¹ ∈ D.O := by
      have heq : K₀.h₀ w.2.2 w.2.2 = -∑ i : Fin r, (w.1 i * D.σ (w.2.1 i) + w.2.1 i * D.σ (w.1 i)) := by
        unfold hermForm at hw_iso; exact eq_neg_of_add_eq_zero_right hw_iso
      rw [heq, neg_mul, Finset.sum_mul]
      apply D.O.neg_mem
      apply D.O.sum_mem
      intro i _
      have hw2i : w.2.1 i * D.ϖ⁻¹ ∈ D.O := by
        have h := hw2_div i
        rcases hs with rfl | rfl
        · simpa using h
        · simp only [show s ≠ 0 from ne_of_gt hr, ite_false] at h
          exact mem_O_of_mul_varpi_inv D h
      rw [add_mul]
      apply D.O.add_mem
      · have : w.1 i * D.σ (w.2.1 i) * (D.ϖ * D.σ D.ϖ)⁻¹ = (w.1 i * D.ϖ⁻¹) * D.σ (w.2.1 i * D.ϖ⁻¹) := by
          rw [map_mul, sigma_inv, mul_inv]; ring
        rw [this]; exact D.O.mul_mem (hw1_div i) (D.O_σ _ hw2i)
      · have : w.2.1 i * D.σ (w.1 i) * (D.ϖ * D.σ D.ϖ)⁻¹ = (w.2.1 i * D.ϖ⁻¹) * D.σ (w.1 i * D.ϖ⁻¹) := by
          rw [map_mul, sigma_inv, mul_inv]; ring
        rw [this]; exact D.O.mul_mem hw2i (D.O_σ _ (hw1_div i))
    have hwz_div : ∀ j, w.2.2 j * D.ϖ⁻¹ ∈ D.O := K₀.h₀_aniso_L0 w.2.2 hw_lat.2.2.2 hh0_div
    -- Contradicts `a * coords idx₀ = 1`!
    have h1_div : (1 : E) * D.ϖ⁻¹ ∈ D.O := by
      have h1 : a * coords idx₀ = 1 := inv_mul_cancel₀ hidx₀_ne
      rw [← h1]
      by_cases hlt1 : idx₀.val < r
      · dsimp only [coords]; rw [dif_pos hlt1]; exact hw1_div ⟨idx₀.val, hlt1⟩
      · by_cases hlt2 : idx₀.val < r + r
        · dsimp only [coords]; rw [dif_neg hlt1, dif_pos hlt2]
          have h := hw2_div ⟨idx₀.val - r, by omega⟩
          rcases hs with rfl | rfl
          · simp only [ite_true] at h ⊢; exact h
          · simp only [show s ≠ 0 from ne_of_gt hr, ite_false] at h ⊢
            change a * (v.2.1 ⟨idx₀.val - s, _⟩ * D.ϖ⁻¹) * D.ϖ⁻¹ ∈ D.O
            rw [← mul_assoc]; exact h
        · dsimp only [coords]; rw [dif_neg hlt1, dif_neg hlt2]
          exact hwz_div ⟨idx₀.val - (r + r), by omega⟩
    rw [one_mul] at h1_div
    exact D.ϖ_inv_not_mem h1_div
  -- Step 3: Move the unit coordinate to `e_0` using a Weyl element `kW ∈ K_s`, then scale by `(w'.1 0)⁻¹`!
  have hstep3 : ∃ k₁ : UnitaryGroup D r K₀, IsLatticeStab s k₁ ∧
      (k₁.toFun w).1 ⟨0, hr⟩ = 1 := by
    rcases hhyp_unit with ⟨i, hi_ne, hi_inv⟩ | ⟨i, hi_ne, hi_inv⟩
    · rcases (part2 D r K₀ s (by rcases hs with rfl | rfl <;> omega)).mpr hs (fun _ => false) (Equiv.swap i ⟨0, hr⟩) with
        ⟨kW, hkW_stab, hkW_weyl⟩
      -- Even simpler: use `weylElem0` / `weylElemR` directly!
      let kW := if s = 0 then weylElem0 D r K₀ (fun _ => false) (Equiv.swap i ⟨0, hr⟩)
                else weylElemR D r K₀ (fun _ => false) (Equiv.swap i ⟨0, hr⟩)
      have hkW_s : IsLatticeStab s kW := by
        rcases hs with rfl | rfl
        · -- `weylElem0` stabilizes `L_0`
          dsimp only [kW]; rw [if_pos rfl]
          intro u; unfold stdLattice; simp only [Nat.sub_zero]
          constructor
          · rintro ⟨h1, h2, _, h4⟩
            exact ⟨fun j => by simpa [weylElem0] using h1 ((Equiv.swap i ⟨0, hr⟩).symm j),
                   fun j _ => by simpa [weylElem0] using h2 ((Equiv.swap i ⟨0, hr⟩).symm j) ((Equiv.swap i ⟨0, hr⟩).symm j).isLt,
                   fun j hj => absurd j.isLt (Nat.not_lt.mpr hj), h4⟩
          · rintro ⟨h1, h2, _, h4⟩
            refine ⟨fun j => ?_, fun j _ => ?_, fun j hj => absurd j.isLt (Nat.not_lt.mpr hj), h4⟩
            · have := h1 (Equiv.swap i ⟨0, hr⟩ j); simpa [weylElem0] using this
            · have := h2 (Equiv.swap i ⟨0, hr⟩ j) (Equiv.swap i ⟨0, hr⟩ j).isLt; simpa [weylElem0] using this
        · dsimp only [kW]; rw [if_neg (ne_of_gt hr)]
          intro u; unfold stdLattice; simp only [Nat.sub_self]
          constructor
          · rintro ⟨h1, _, h3, h4⟩
            exact ⟨fun j => by simpa [weylElemR] using h1 ((Equiv.swap i ⟨0, hr⟩).symm j),
                   fun _ hj => absurd hj (Nat.not_lt_zero _),
                   fun j _ => by simpa [weylElemR] using h3 ((Equiv.swap i ⟨0, hr⟩).symm j) (Nat.zero_le _), h4⟩
          · rintro ⟨h1, _, h3, h4⟩
            refine ⟨fun j => ?_, fun _ hj => absurd hj (Nat.not_lt_zero _), fun j _ => ?_, h4⟩
            · have := h1 (Equiv.swap i ⟨0, hr⟩ j); simpa [weylElemR] using this
            · have := h3 (Equiv.swap i ⟨0, hr⟩ j) (Nat.zero_le _); simpa [weylElemR] using this
      have hkW_val : (kW.toFun w).1 ⟨0, hr⟩ = w.1 i := by
        dsimp only [kW]; split_ifs <;> simp [weylElem0, weylElemR, Equiv.swap_apply_right]
      let kD := diag0 D r K₀ hr (w.1 i)⁻¹ (inv_ne_zero hi_ne)
      have hkD_s : IsLatticeStab s kD := by
        have hσi : D.σ (w.1 i) ∈ D.O := D.O_σ _ (hw_lat.1 i)
        have hσi_inv : (D.σ (w.1 i))⁻¹ ∈ D.O := by rw [← sigma_inv]; exact D.O_σ _ hi_inv
        intro u; unfold stdLattice
        constructor
        · rintro ⟨h1, h2, h3, h4⟩
          refine ⟨fun j => ?_, fun j hj => ?_, fun j hj => ?_, h4⟩
          · dsimp only [kD, diag0]; split_ifs; exact D.O.mul_mem hi_inv (h1 j); exact h1 j
          · dsimp only [kD, diag0]; split_ifs
            · rw [sigma_inv, inv_inv]; exact D.O.mul_mem hσi (h2 j hj)
            · exact h2 j hj
          · dsimp only [kD, diag0]; split_ifs
            · rw [sigma_inv, inv_inv, mul_assoc]; exact D.O.mul_mem hσi (h3 j hj)
            · exact h3 j hj
        · rintro ⟨h1, h2, h3, h4⟩
          refine ⟨fun j => ?_, fun j hj => ?_, fun j hj => ?_, h4⟩
          · have hj1 := h1 j; dsimp only [kD, diag0] at hj1; split_ifs at hj1
            · have := D.O.mul_mem (hw_lat.1 i) hj1
              rwa [← mul_assoc, mul_inv_cancel₀ hi_ne, one_mul] at this
            · exact hj1
          · have hj2 := h2 j hj; dsimp only [kD, diag0] at hj2; split_ifs at hj2
            · rw [sigma_inv, inv_inv] at hj2
              have := D.O.mul_mem hσi_inv hj2
              have hσne : D.σ (w.1 i) ≠ 0 := fun h => hi_ne (by have := congrArg D.σ h; rwa [D.σ_invol, sigma_zero] at this)
              rwa [← mul_assoc, inv_mul_cancel₀ hσne, one_mul] at this
            · exact hj2
          · have hj3 := h3 j hj; dsimp only [kD, diag0] at hj3; split_ifs at hj3
            · rw [sigma_inv, inv_inv, mul_assoc] at hj3
              have := D.O.mul_mem hσi_inv hj3
              have hσne : D.σ (w.1 i) ≠ 0 := fun h => hi_ne (by have := congrArg D.σ h; rwa [D.σ_invol, sigma_zero] at this)
              rwa [← mul_assoc, inv_mul_cancel₀ hσne, one_mul] at this
            · exact hj3
      refine ⟨kD.comp kW, fun u => (hkW_s u).trans (hkD_s (kW.toFun u)), ?_⟩
      change (kD.toFun (kW.toFun w)).1 ⟨0, hr⟩ = 1
      simp only [kD, diag0, ite_true]
      rw [hkW_val, inv_mul_cancel₀ hi_ne]
    · -- Second case: `w.2.1 i` (or `w.2.1 i * ϖ⁻¹`) is a unit; swap `e_i ↔ f_i` and `i ↔ 0`
      let kW := if s = 0 then weylElem0 D r K₀ (fun _ => true) (Equiv.swap i ⟨0, hr⟩)
                else weylElemR D r K₀ (fun _ => true) (Equiv.swap i ⟨0, hr⟩)
      have hkW_s : IsLatticeStab s kW := by
        rcases hs with rfl | rfl
        · dsimp only [kW]; rw [if_pos rfl]
          intro u; unfold stdLattice; simp only [Nat.sub_zero]
          constructor
          · rintro ⟨h1, h2, _, h4⟩
            exact ⟨fun j => by simpa [weylElem0] using h2 ((Equiv.swap i ⟨0, hr⟩).symm j) ((Equiv.swap i ⟨0, hr⟩).symm j).isLt,
                   fun j _ => by simpa [weylElem0] using h1 ((Equiv.swap i ⟨0, hr⟩).symm j),
                   fun j hj => absurd j.isLt (Nat.not_lt.mpr hj), h4⟩
          · rintro ⟨h1, h2, _, h4⟩
            refine ⟨fun j => ?_, fun j _ => ?_, fun j hj => absurd j.isLt (Nat.not_lt.mpr hj), h4⟩
            · have := h2 (Equiv.swap i ⟨0, hr⟩ j) (Equiv.swap i ⟨0, hr⟩ j).isLt; simpa [weylElem0] using this
            · have := h1 (Equiv.swap i ⟨0, hr⟩ j); simpa [weylElem0] using this
        · dsimp only [kW]; rw [if_neg (ne_of_gt hr)]
          intro u; unfold stdLattice; simp only [Nat.sub_self]
          constructor
          · rintro ⟨h1, _, h3, h4⟩
            refine ⟨fun j => ?_, fun _ hj => absurd hj (Nat.not_lt_zero _), fun j _ => ?_, h4⟩
            · dsimp only [weylElemR]; simp only [ite_true]; rw [mul_comm]
              exact mul_sigma_varpi_inv_of_mul_varpi_inv D (h3 _ (Nat.zero_le _))
            · dsimp only [weylElemR]; simp only [ite_true]
              rw [show D.ϖ * u.1 _ * D.ϖ⁻¹ = u.1 _ by
                calc D.ϖ * u.1 _ * D.ϖ⁻¹ = (D.ϖ * D.ϖ⁻¹) * u.1 _ := by ring
                  _ = u.1 _ := by rw [mul_inv_cancel₀ D.ϖ_ne_zero, one_mul]]
              exact h1 _
          · rintro ⟨h1, _, h3, h4⟩
            refine ⟨fun j => ?_, fun _ hj => absurd hj (Nat.not_lt_zero _), fun j _ => ?_, h4⟩
            · have := h3 (Equiv.swap i ⟨0, hr⟩ j) (Nat.zero_le _)
              dsimp only [weylElemR] at this; simp only [ite_true, Equiv.symm_apply_apply] at this
              rwa [show D.ϖ * u.1 j * D.ϖ⁻¹ = u.1 j by
                calc D.ϖ * u.1 j * D.ϖ⁻¹ = (D.ϖ * D.ϖ⁻¹) * u.1 j := by ring
                  _ = u.1 j := by rw [mul_inv_cancel₀ D.ϖ_ne_zero, one_mul]] at this
            · have := h1 (Equiv.swap i ⟨0, hr⟩ j)
              dsimp only [weylElemR] at this; simp only [ite_true, Equiv.symm_apply_apply] at this
              rw [mul_comm] at this
              exact mul_varpi_inv_of_mul_sigma_varpi_inv D this
      let u₀ : E := (kW.toFun w).1 ⟨0, hr⟩
      have hu₀_mem : u₀ ∈ D.O := ((hkW_s w).mp hw_lat).1 ⟨0, hr⟩
      have hu₀_ne : u₀ ≠ 0 := by
        dsimp only [u₀, kW]
        rcases hs with rfl | rfl
        · simp only [ite_true, weylElem0, Equiv.symm_swap, Equiv.swap_apply_right]
          simpa using hi_ne
        · simp only [show s ≠ 0 from ne_of_gt hr, ite_false, weylElemR, ite_true, Equiv.symm_swap, Equiv.swap_apply_right]
          simp only [show s ≠ 0 from ne_of_gt hr, ite_false] at hi_ne
          exact mul_ne_zero (inv_ne_zero (sigma_varpi_ne_zero D)) (fun h => hi_ne (by rw [h, zero_mul]))
      have hu₀_inv : u₀⁻¹ ∈ D.O := by
        dsimp only [u₀, kW]
        rcases hs with rfl | rfl
        · simp only [ite_true, weylElem0, Equiv.symm_swap, Equiv.swap_apply_right]
          simpa using hi_inv
        · simp only [show s ≠ 0 from ne_of_gt hr, ite_false, weylElemR, ite_true, Equiv.symm_swap, Equiv.swap_apply_right]
          simp only [show s ≠ 0 from ne_of_gt hr, ite_false] at hi_inv
          have h1 : (w.2.1 i * D.ϖ⁻¹)⁻¹ * D.ε ∈ D.O := D.O.mul_mem hi_inv D.ε_mem
          have h2 : ((D.σ D.ϖ)⁻¹ * w.2.1 i)⁻¹ = (w.2.1 i * D.ϖ⁻¹)⁻¹ * D.ε := by
            simp only [D.σ_ϖ, mul_inv, inv_inv]; ring
          rwa [h2]
      let kD := diag0 D r K₀ hr u₀⁻¹ (inv_ne_zero hu₀_ne)
      have hkD_s : IsLatticeStab s kD := by
        have hσi : D.σ u₀ ∈ D.O := D.O_σ _ hu₀_mem
        have hσi_inv : (D.σ u₀)⁻¹ ∈ D.O := by rw [← sigma_inv]; exact D.O_σ _ hu₀_inv
        intro u; unfold stdLattice
        constructor
        · rintro ⟨h1, h2, h3, h4⟩
          refine ⟨fun j => ?_, fun j hj => ?_, fun j hj => ?_, h4⟩
          · dsimp only [kD, diag0]; split_ifs; exact D.O.mul_mem hu₀_inv (h1 j); exact h1 j
          · dsimp only [kD, diag0]; split_ifs
            · rw [sigma_inv, inv_inv]; exact D.O.mul_mem hσi (h2 j hj)
            · exact h2 j hj
          · dsimp only [kD, diag0]; split_ifs
            · rw [sigma_inv, inv_inv, mul_assoc]; exact D.O.mul_mem hσi (h3 j hj)
            · exact h3 j hj
        · rintro ⟨h1, h2, h3, h4⟩
          refine ⟨fun j => ?_, fun j hj => ?_, fun j hj => ?_, h4⟩
          · have hj1 := h1 j; dsimp only [kD, diag0] at hj1; split_ifs at hj1
            · have := D.O.mul_mem hu₀_mem hj1
              rwa [← mul_assoc, mul_inv_cancel₀ hu₀_ne, one_mul] at this
            · exact hj1
          · have hj2 := h2 j hj; dsimp only [kD, diag0] at hj2; split_ifs at hj2
            · rw [sigma_inv, inv_inv] at hj2
              have := D.O.mul_mem hσi_inv hj2
              have hσne : D.σ u₀ ≠ 0 := fun h => hu₀_ne (by have := congrArg D.σ h; rwa [D.σ_invol, sigma_zero] at this)
              rwa [← mul_assoc, inv_mul_cancel₀ hσne, one_mul] at this
            · exact hj2
          · have hj3 := h3 j hj; dsimp only [kD, diag0] at hj3; split_ifs at hj3
            · rw [sigma_inv, inv_inv, mul_assoc] at hj3
              have := D.O.mul_mem hσi_inv hj3
              have hσne : D.σ u₀ ≠ 0 := fun h => hu₀_ne (by have := congrArg D.σ h; rwa [D.σ_invol, sigma_zero] at this)
              rwa [← mul_assoc, inv_mul_cancel₀ hσne, one_mul] at this
            · exact hj3
      refine ⟨kD.comp kW, fun u => (hkW_s u).trans (hkD_s (kW.toFun u)), ?_⟩
      change (kD.toFun (kW.toFun w)).1 ⟨0, hr⟩ = 1
      simp only [kD, diag0, ite_true]
      exact inv_mul_cancel₀ hu₀_ne
  -- Step 4: Apply inverse of Eichler transvection `eichlerE0` to `w₁ := k₁ w`!
  rcases hstep3 with ⟨k₁, hk₁_stab, hk₁_0⟩
  let w₁ : HSpace D r K₀ := k₁.toFun w
  have hw₁_lat : stdLattice s w₁ := (hk₁_stab w).mp hw_lat
  have hw₁_iso : hermForm w₁ w₁ = 0 := by rw [k₁.map_herm, hw_iso]
  let y₀ : E := w₁.2.1 ⟨0, hr⟩
  let v' : HSpace D r K₀ :=
    (fun i => if i = ⟨0, hr⟩ then 0 else w₁.1 i,
     fun i => if i = ⟨0, hr⟩ then 0 else w₁.2.1 i,
     w₁.2.2)
  have hv'1 : v'.1 ⟨0, hr⟩ = 0 := by simp [v']
  have hv'2 : v'.2.1 ⟨0, hr⟩ = 0 := by simp [v']
  have hv'_iso : y₀ + D.σ y₀ + hermForm v' v' = 0 := by
    have h1 : hermForm w₁ w₁ = y₀ + D.σ y₀ + hermForm v' v' := by
      unfold hermForm
      have hsplit : ∀ f : Fin r → E, ∑ i : Fin r, f i = f ⟨0, hr⟩ + ∑ i ∈ Finset.univ.erase ⟨0, hr⟩, f i :=
        fun f => (Finset.add_sum_erase Finset.univ f (Finset.mem_univ ⟨0, hr⟩)).symm
      rw [hsplit, hsplit (fun i => v'.1 i * D.σ (v'.2.1 i) + v'.2.1 i * D.σ (v'.1 i))]
      have hw₁_0 : w₁.1 ⟨0, hr⟩ = 1 := hk₁_0
      simp only [hw₁_0, one_mul, sigma_one, mul_one, hv'1, hv'2, zero_mul, sigma_zero, add_zero, zero_add]
      have herase : ∑ i ∈ Finset.univ.erase ⟨0, hr⟩, (w₁.1 i * D.σ (w₁.2.1 i) + w₁.2.1 i * D.σ (w₁.1 i)) =
          ∑ i ∈ Finset.univ.erase ⟨0, hr⟩, (v'.1 i * D.σ (v'.2.1 i) + v'.2.1 i * D.σ (v'.1 i)) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ ⟨0, hr⟩ := (Finset.mem_erase.mp hi).1
        simp [v', hne]
      rw [herase]; dsimp only [y₀, v']; ring
    rw [← h1, hw₁_iso]
  let T := eichlerE0 D r K₀ hr y₀ v' hv'1 hv'2 hv'_iso
  -- Show `T` stabilizes `L_s` (and hence `unitaryInv T` stabilizes `L_s`!)
  have hv'_lat : stdLattice s v' := by
    refine ⟨fun i => ?_, fun i hi => ?_, fun i hi => ?_, hw₁_lat.2.2.2⟩
    · dsimp only [v']; split_ifs; exact D.O.zero_mem; exact hw₁_lat.1 i
    · dsimp only [v']; split_ifs; exact D.O.zero_mem; exact hw₁_lat.2.1 i hi
    · dsimp only [v']; split_ifs; rw [zero_mul]; exact D.O.zero_mem; exact hw₁_lat.2.2.1 i hi
  have hT_mem : ∀ u, stdLattice s u → stdLattice s (T.toFun u) := by
    intro u hu
    have hproj : hermForm (fun j => if j = ⟨0, hr⟩ then 0 else u.1 j, fun j => if j = ⟨0, hr⟩ then 0 else u.2.1 j, u.2.2) v' =
        hermForm u v' := by
      unfold hermForm; congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = ⟨0, hr⟩
      · subst hj; simp [hv'1, hv'2, sigma_zero]
      · simp [hj]
    have h0t : ∀ a : E, a • ((0 : Fin r → E), (0 : Fin r → E), (0 : Fin K₀.d₀ → E)) = 0 := fun _ => by ext j <;> simp
    rcases hs with rfl | rfl
    · refine ⟨fun i => ?_, fun i _ => ?_, fun i hi => absurd i.isLt (Nat.not_lt.mpr (by simpa using hi)), fun j => ?_⟩
      · dsimp only [T, eichlerE0]; split_ifs
        · exact hu.1 i
        · exact D.O.add_mem (hu.1 i) (D.O.mul_mem (hu.1 ⟨0, hr⟩) (hv'_lat.1 i))
      · dsimp only [T, eichlerE0]; simp only [hproj]
        split_ifs
        · exact D.O.sub_mem (D.O.add_mem (hu.2.1 i (by simp)) (D.O.mul_mem (hu.1 ⟨0, hr⟩) (hw₁_lat.2.1 ⟨0, hr⟩ (by simpa using hr))))
            ((part1 D r K₀ 0).1 u hu v' hv'_lat)
        · exact D.O.add_mem (hu.2.1 i (by simp)) (D.O.mul_mem (hu.1 ⟨0, hr⟩) (hv'_lat.2.1 i (by simp)))
      · dsimp only [T, eichlerE0]
        exact D.O.add_mem (hu.2.2.2 j) (D.O.mul_mem (hu.1 ⟨0, hr⟩) (hv'_lat.2.2.2 j))
    · -- `s = r`: need `hermForm u v' * ϖ⁻¹ ∈ O`, which uses `K₀.h₀_aniso_Lr`!
      have huv'_div : hermForm u v' * D.ϖ⁻¹ ∈ D.O := by
        have hh0_v' : K₀.h₀ v'.2.2 v'.2.2 * D.ϖ⁻¹ ∈ D.O := by
          have heq : K₀.h₀ v'.2.2 v'.2.2 = -(y₀ + D.σ y₀ + ∑ i : Fin s, (v'.1 i * D.σ (v'.2.1 i) + v'.2.1 i * D.σ (v'.1 i))) := by
            unfold hermForm at hv'_iso
            exact eq_neg_of_add_eq_zero_right (by rw [add_assoc]; exact hv'_iso)
          rw [heq, neg_mul]
          apply D.O.neg_mem
          rw [add_mul, add_mul, Finset.sum_mul]
          apply D.O.add_mem
          · apply D.O.add_mem
            · exact hw₁_lat.2.2.1 ⟨0, hr⟩ (by simp)
            · exact mul_varpi_inv_of_mul_sigma_varpi_inv D (by
                rw [← sigma_inv, ← map_mul]; exact D.O_σ _ (hw₁_lat.2.2.1 ⟨0, hr⟩ (by simp)))
          · apply D.O.sum_mem; intro i _
            rw [add_mul]
            apply D.O.add_mem
            · have : v'.1 i * D.σ (v'.2.1 i) * D.ϖ⁻¹ = v'.1 i * (D.σ (v'.2.1 i) * D.ϖ⁻¹) := by ring
              rw [this]; exact D.O.mul_mem (hv'_lat.1 i)
                (mul_varpi_inv_of_mul_sigma_varpi_inv D (by rw [← sigma_inv, ← map_mul]; exact D.O_σ _ (hv'_lat.2.2.1 i (by simp))))
            · have : v'.2.1 i * D.σ (v'.1 i) * D.ϖ⁻¹ = (v'.2.1 i * D.ϖ⁻¹) * D.σ (v'.1 i) := by ring
              rw [this]; exact D.O.mul_mem (hv'_lat.2.2.1 i (by simp)) (D.O_σ _ (hv'_lat.1 i))
        unfold hermForm
        rw [add_mul, Finset.sum_mul]
        apply D.O.add_mem
        · apply D.O.sum_mem; intro i _
          rw [add_mul]
          apply D.O.add_mem
          · have : u.1 i * D.σ (v'.2.1 i) * D.ϖ⁻¹ = u.1 i * (D.σ (v'.2.1 i) * D.ϖ⁻¹) := by ring
            rw [this]; exact D.O.mul_mem (hu.1 i)
              (mul_varpi_inv_of_mul_sigma_varpi_inv D (by rw [← sigma_inv, ← map_mul]; exact D.O_σ _ (hv'_lat.2.2.1 i (by simp))))
          · have : u.2.1 i * D.σ (v'.1 i) * D.ϖ⁻¹ = (u.2.1 i * D.ϖ⁻¹) * D.σ (v'.1 i) := by ring
            rw [this]; exact D.O.mul_mem (hu.2.2.1 i (by simp)) (D.O_σ _ (hv'_lat.1 i))
        · exact K₀.h₀_aniso_Lr v'.2.2 hv'_lat.2.2.2 hh0_v' u.2.2 hu.2.2.2
      refine ⟨fun i => ?_, fun _ hi => absurd hi (by simp), fun i _ => ?_, fun j => ?_⟩
      · dsimp only [T, eichlerE0]; split_ifs
        · exact hu.1 i
        · exact D.O.add_mem (hu.1 i) (D.O.mul_mem (hu.1 ⟨0, hr⟩) (hv'_lat.1 i))
      · dsimp only [T, eichlerE0]; simp only [hproj]
        split_ifs
        · rw [sub_mul, add_mul, mul_assoc]
          exact D.O.sub_mem (D.O.add_mem (hu.2.2.1 i (by simp)) (D.O.mul_mem (hu.1 ⟨0, hr⟩) (hw₁_lat.2.2.1 ⟨0, hr⟩ (by simp)))) huv'_div
        · rw [add_mul, mul_assoc]
          exact D.O.add_mem (hu.2.2.1 i (by simp)) (D.O.mul_mem (hu.1 ⟨0, hr⟩) (hv'_lat.2.2.1 i (by simp)))
      · dsimp only [T, eichlerE0]
        exact D.O.add_mem (hu.2.2.2 j) (D.O.mul_mem (hu.1 ⟨0, hr⟩) (hv'_lat.2.2.2 j))
  -- Also `T.invFun` preserves `L_s` (same proof with `-v'` and `σ y₀`)
  have hT_inv_mem : ∀ u, stdLattice s u → stdLattice s (T.invFun u) := by
    intro u hu
    have hproj : hermForm (fun j => if j = ⟨0, hr⟩ then 0 else u.1 j, fun j => if j = ⟨0, hr⟩ then 0 else u.2.1 j, u.2.2) v' =
        hermForm u v' := by
      unfold hermForm; congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = ⟨0, hr⟩
      · subst hj; simp [hv'1, hv'2, sigma_zero]
      · simp [hj]
    rcases hs with rfl | rfl
    · refine ⟨fun i => ?_, fun i _ => ?_, fun i hi => absurd i.isLt (Nat.not_lt.mpr (by simpa using hi)), fun j => ?_⟩
      · dsimp only [T, eichlerE0]; split_ifs
        · exact hu.1 i
        · exact D.O.sub_mem (hu.1 i) (D.O.mul_mem (hu.1 ⟨0, hr⟩) (hv'_lat.1 i))
      · dsimp only [T, eichlerE0]; simp only [hproj]
        split_ifs
        · exact D.O.add_mem (D.O.add_mem (hu.2.1 i (by simp)) (D.O.mul_mem (hu.1 ⟨0, hr⟩) (D.O_σ _ (hw₁_lat.2.1 ⟨0, hr⟩ (by simpa using hr)))))
            ((part1 D r K₀ 0).1 u hu v' hv'_lat)
        · exact D.O.sub_mem (hu.2.1 i (by simp)) (D.O.mul_mem (hu.1 ⟨0, hr⟩) (hv'_lat.2.1 i (by simp)))
      · dsimp only [T, eichlerE0]
        exact D.O.sub_mem (hu.2.2.2 j) (D.O.mul_mem (hu.1 ⟨0, hr⟩) (hv'_lat.2.2.2 j))
    · have huv'_div : hermForm u v' * D.ϖ⁻¹ ∈ D.O := by
        have hh0_v' : K₀.h₀ v'.2.2 v'.2.2 * D.ϖ⁻¹ ∈ D.O := by
          have heq : K₀.h₀ v'.2.2 v'.2.2 = -(y₀ + D.σ y₀ + ∑ i : Fin s, (v'.1 i * D.σ (v'.2.1 i) + v'.2.1 i * D.σ (v'.1 i))) := by
            unfold hermForm at hv'_iso
            exact eq_neg_of_add_eq_zero_right (by rw [add_assoc]; exact hv'_iso)
          rw [heq, neg_mul]
          apply D.O.neg_mem
          rw [add_mul, add_mul, Finset.sum_mul]
          apply D.O.add_mem
          · apply D.O.add_mem
            · exact hw₁_lat.2.2.1 ⟨0, hr⟩ (by simp)
            · exact mul_varpi_inv_of_mul_sigma_varpi_inv D (by
                rw [← sigma_inv, ← map_mul]; exact D.O_σ _ (hw₁_lat.2.2.1 ⟨0, hr⟩ (by simp)))
          · apply D.O.sum_mem; intro i _
            rw [add_mul]
            apply D.O.add_mem
            · have : v'.1 i * D.σ (v'.2.1 i) * D.ϖ⁻¹ = v'.1 i * (D.σ (v'.2.1 i) * D.ϖ⁻¹) := by ring
              rw [this]; exact D.O.mul_mem (hv'_lat.1 i)
                (mul_varpi_inv_of_mul_sigma_varpi_inv D (by rw [← sigma_inv, ← map_mul]; exact D.O_σ _ (hv'_lat.2.2.1 i (by simp))))
            · have : v'.2.1 i * D.σ (v'.1 i) * D.ϖ⁻¹ = (v'.2.1 i * D.ϖ⁻¹) * D.σ (v'.1 i) := by ring
              rw [this]; exact D.O.mul_mem (hv'_lat.2.2.1 i (by simp)) (D.O_σ _ (hv'_lat.1 i))
        unfold hermForm
        rw [add_mul, Finset.sum_mul]
        apply D.O.add_mem
        · apply D.O.sum_mem; intro i _
          rw [add_mul]
          apply D.O.add_mem
          · have : u.1 i * D.σ (v'.2.1 i) * D.ϖ⁻¹ = u.1 i * (D.σ (v'.2.1 i) * D.ϖ⁻¹) := by ring
            rw [this]; exact D.O.mul_mem (hu.1 i)
              (mul_varpi_inv_of_mul_sigma_varpi_inv D (by rw [← sigma_inv, ← map_mul]; exact D.O_σ _ (hv'_lat.2.2.1 i (by simp))))
          · have : u.2.1 i * D.σ (v'.1 i) * D.ϖ⁻¹ = (u.2.1 i * D.ϖ⁻¹) * D.σ (v'.1 i) := by ring
            rw [this]; exact D.O.mul_mem (hu.2.2.1 i (by simp)) (D.O_σ _ (hv'_lat.1 i))
        · exact K₀.h₀_aniso_Lr v'.2.2 hv'_lat.2.2.2 hh0_v' u.2.2 hu.2.2.2
      refine ⟨fun i => ?_, fun _ hi => absurd hi (by simp), fun i _ => ?_, fun j => ?_⟩
      · dsimp only [T, eichlerE0]; split_ifs
        · exact hu.1 i
        · exact D.O.sub_mem (hu.1 i) (D.O.mul_mem (hu.1 ⟨0, hr⟩) (hv'_lat.1 i))
      · dsimp only [T, eichlerE0]; simp only [hproj]
        split_ifs
        · rw [add_mul, add_mul, mul_assoc]
          exact D.O.add_mem (D.O.add_mem (hu.2.2.1 i (by simp))
            (D.O.mul_mem (hu.1 ⟨0, hr⟩) (mul_varpi_inv_of_mul_sigma_varpi_inv D (by rw [← sigma_inv, ← map_mul]; exact D.O_σ _ (hw₁_lat.2.2.1 ⟨0, hr⟩ (by simp)))))) huv'_div
        · rw [sub_mul, mul_assoc]
          exact D.O.sub_mem (hu.2.2.1 i (by simp)) (D.O.mul_mem (hu.1 ⟨0, hr⟩) (hv'_lat.2.2.1 i (by simp)))
      · dsimp only [T, eichlerE0]
        exact D.O.sub_mem (hu.2.2.2 j) (D.O.mul_mem (hu.1 ⟨0, hr⟩) (hv'_lat.2.2.2 j))
  have hTinv_stab : IsLatticeStab s (unitaryInv T) := fun u =>
    ⟨hT_inv_mem u, fun h => by have := hT_mem _ h; change stdLattice s (T.toFun (T.invFun u)) at this; rwa [T.right_inv] at this⟩
  -- Check `T.toFun (basisE ⟨0, hr⟩) = w₁`!
  have hTe0 : T.toFun (basisE ⟨0, hr⟩) = w₁ := by
    ext i
    · by_cases hi : i = ⟨0, hr⟩
      · subst hi; simp only [T, eichlerE0, basisE, ite_true]; exact hk₁_0.symm
      · simp [T, eichlerE0, basisE, hi, v']
    · by_cases hi : i = ⟨0, hr⟩
      · subst hi
        have h0 : hermForm ((0 : Fin r → E), (0 : Fin r → E), (0 : Fin K₀.d₀ → E)) v' = 0 := by
          simp [hermForm, h0_zero_left]
        simp [T, eichlerE0, basisE, y₀]
        have hproj0 : hermForm ((fun j => if j = ⟨0, hr⟩ then 0 else if j = ⟨0, hr⟩ then 1 else 0),
            (fun _ => 0), (0 : Fin K₀.d₀ → E)) v' = 0 := by
          have : ((fun j => if j = ⟨0, hr⟩ then 0 else if j = ⟨0, hr⟩ then 1 else 0),
              (fun _ => 0), (0 : Fin K₀.d₀ → E)) =
              ((0 : Fin r → E), (0 : Fin r → E), (0 : Fin K₀.d₀ → E)) := by
            ext j <;> simp
          rw [this]; exact h0
        exact hproj0
      · simp [T, eichlerE0, basisE, hi, v']
    · simp [T, eichlerE0, basisE, v']
  refine ⟨(unitaryInv T).comp k₁, fun u => (hk₁_stab u).trans (hTinv_stab (k₁.toFun u)),
    a⁻¹, inv_ne_zero ha_ne, ?_⟩
  have h1 : (unitaryInv T).toFun (k₁.toFun w) = basisE ⟨0, hr⟩ := by
    change T.invFun w₁ = basisE ⟨0, hr⟩
    rw [← hTe0, T.left_inv]
  have h2 : ((unitaryInv T).comp k₁).toFun (a • v) = basisE ⟨0, hr⟩ := h1
  rw [((unitaryInv T).comp k₁).map_smul] at h2
  calc ((unitaryInv T).comp k₁).toFun v
      = a⁻¹ • (a • ((unitaryInv T).comp k₁).toFun v) := by rw [hspace_smul_smul, inv_mul_cancel₀ ha_ne, hspace_one_smul]
    _ = a⁻¹ • basisE ⟨0, hr⟩ := by rw [h2]

/-- Iwasawa decomposition `G = P₀ · K_s` for `s = 0` or `s = r`, proved by induction on `r`. -/
private lemma isGoodLattice_zero_or_r {E : Type} [Field E] (D : DVRQuadExt E) (K₀ : AnisoKernel D) :
    ∀ (r : ℕ) (s : ℕ), (s = 0 ∨ s = r) → IsGoodLattice D r K₀ s := by
  intro r
  induction r with
  | zero =>
    intro s _ g
    refine ⟨g, unitaryId D 0 K₀, ?_, fun _ => Iff.rfl, rfl⟩
    intro k hk v
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    have h0 : ∀ w : HSpace D 0 K₀, stdIsoFlag 0 w ↔ w = 0 := by
      intro w; unfold stdIsoFlag; constructor
      · rintro ⟨h1, h2, h3⟩; ext i
        · exact absurd i.isLt (Nat.not_lt_zero _)
        · exact absurd i.isLt (Nat.not_lt_zero _)
        · exact congrFun h3 i
      · rintro rfl; exact ⟨fun i _ => absurd i.isLt (Nat.not_lt_zero _), rfl, rfl⟩
    rw [h0, h0]
    constructor
    · rintro rfl; exact unitary_map_zero g
    · intro h; have := congrArg g.invFun h; rw [g.left_inv] at this
      exact this.trans (unitary_map_zero (unitaryInv g))
  | succ r ih =>
    intro s hs g
    have hr : 0 < r + 1 := Nat.succ_pos r
    -- Step 1: Map `g⁻¹(e_0)` into `E e_0` via `k₁ ∈ K_s`
    let v₀ : HSpace D (r + 1) K₀ := g.invFun (basisE ⟨0, hr⟩)
    have hv₀_ne : v₀ ≠ 0 := by
      intro h
      have := congrArg g.toFun h
      rw [g.right_inv, unitary_map_zero g] at this
      have h1 : (basisE (D := D) (r := r + 1) (K₀ := K₀) ⟨0, hr⟩).1 ⟨0, hr⟩ = 0 :=
        congrFun (congrArg Prod.fst this) ⟨0, hr⟩
      simp [basisE] at h1
    have hv₀_iso : hermForm v₀ v₀ = 0 := by
      have := (unitaryInv g).map_herm (basisE ⟨0, hr⟩) (basisE ⟨0, hr⟩)
      change hermForm v₀ v₀ = hermForm (basisE ⟨0, hr⟩) (basisE ⟨0, hr⟩) at this
      rw [this, hermForm_basisE]; rfl
    rcases exists_stab_map_iso_to_e0 D (r + 1) K₀ hr s hs v₀ hv₀_ne hv₀_iso with
      ⟨k₁, hk₁_stab, c, hc_ne, hk₁_v₀⟩
    -- Let `g₁ := g ∘ k₁⁻¹`; then `g₁(e_0) = c⁻¹ e_0`!
    let g₁ : UnitaryGroup D (r + 1) K₀ := g.comp (unitaryInv k₁)
    have hg₁_e0 : g₁.toFun (basisE ⟨0, hr⟩) = c⁻¹ • basisE ⟨0, hr⟩ := by
      have h1 : k₁.toFun v₀ = c • basisE ⟨0, hr⟩ := hk₁_v₀
      have h2 : v₀ = c • k₁.invFun (basisE ⟨0, hr⟩) := by
        have := congrArg k₁.invFun h1
        rw [k₁.left_inv] at this
        change v₀ = (unitaryInv k₁).toFun (c • basisE ⟨0, hr⟩) at this
        rw [(unitaryInv k₁).map_smul] at this
        exact this
      have h3 : basisE ⟨0, hr⟩ = c • g₁.toFun (basisE ⟨0, hr⟩) := by
        have := congrArg g.toFun h2
        rw [g.right_inv, g.map_smul] at this
        exact this
      calc g₁.toFun (basisE ⟨0, hr⟩)
          = c⁻¹ • (c • g₁.toFun (basisE ⟨0, hr⟩)) := by rw [hspace_smul_smul, inv_mul_cancel₀ hc_ne, hspace_one_smul]
        _ = c⁻¹ • basisE ⟨0, hr⟩ := by rw [← h3]
    -- Step 2: Restrict `g₁` to `H^r ⊕ V₀` (the `Fin.succ` coordinates + `V₀`), projecting away `e_0`!
    -- For `u : HSpace D r K₀`, embed `emb u : HSpace D (r+1) K₀` with 0-th coords `0`,
    -- and project `proj w : HSpace D r K₀` dropping 0-th coords.
    let emb : HSpace D r K₀ → HSpace D (r + 1) K₀ :=
      fun u => (Fin.cases 0 u.1, Fin.cases 0 u.2.1, u.2.2)
    let proj : HSpace D (r + 1) K₀ → HSpace D r K₀ :=
      fun w => (fun i => w.1 i.succ, fun i => w.2.1 i.succ, w.2.2)
    have hg₁_f0_zero : ∀ u : HSpace D r K₀, (g₁.toFun (emb u)).2.1 ⟨0, hr⟩ = 0 := by
      intro u
      have h1 := g₁.map_herm (emb u) (basisE ⟨0, hr⟩)
      rw [hg₁_e0, hermForm_smul_right, hermForm_basisE, hermForm_basisE] at h1
      have h2 : (emb u).2.1 ⟨0, hr⟩ = 0 := rfl
      rw [h2] at h1
      have hσc : D.σ c⁻¹ ≠ 0 := fun h => inv_ne_zero hc_ne (by have := congrArg D.σ h; rwa [D.σ_invol, sigma_zero] at this)
      exact (mul_eq_zero.mp h1).resolve_left hσc
    have hg₁_inv_e0 : g₁.invFun (basisE ⟨0, hr⟩) = c • basisE ⟨0, hr⟩ := by
      have := congrArg g₁.invFun hg₁_e0
      rw [g₁.left_inv] at this
      change basisE ⟨0, hr⟩ = (unitaryInv g₁).toFun (c⁻¹ • basisE ⟨0, hr⟩) at this
      rw [(unitaryInv g₁).map_smul] at this
      change basisE ⟨0, hr⟩ = c⁻¹ • g₁.invFun (basisE ⟨0, hr⟩) at this
      calc g₁.invFun (basisE ⟨0, hr⟩) = c • (c⁻¹ • g₁.invFun (basisE ⟨0, hr⟩)) := by
            rw [hspace_smul_smul, mul_inv_cancel₀ hc_ne, hspace_one_smul]
        _ = c • basisE ⟨0, hr⟩ := by rw [← this]
    have hg₁_inv_f0_zero : ∀ u : HSpace D r K₀, (g₁.invFun (emb u)).2.1 ⟨0, hr⟩ = 0 := by
      intro u
      have h1 := (unitaryInv g₁).map_herm (emb u) (basisE ⟨0, hr⟩)
      change hermForm (g₁.invFun (emb u)) (g₁.invFun (basisE ⟨0, hr⟩)) = hermForm (emb u) (basisE ⟨0, hr⟩) at h1
      rw [hg₁_inv_e0, hermForm_smul_right, hermForm_basisE, hermForm_basisE] at h1
      have h2 : (emb u).2.1 ⟨0, hr⟩ = 0 := rfl
      rw [h2] at h1
      have hσc : D.σ c ≠ 0 := fun h => hc_ne (by have := congrArg D.σ h; rwa [D.σ_invol, sigma_zero] at this)
      exact (mul_eq_zero.mp h1).resolve_left hσc
    let g_red : UnitaryGroup D r K₀ := {
      toFun := fun u => proj (g₁.toFun (emb u))
      invFun := fun u => proj (g₁.invFun (emb u))
      left_inv := fun u => by
        have hdecomp : g₁.toFun (emb u) = emb (proj (g₁.toFun (emb u))) +
            ((g₁.toFun (emb u)).1 ⟨0, hr⟩) • basisE ⟨0, hr⟩ := by
          ext i
          · refine Fin.cases ?_ (fun j => ?_) i
            · simp [emb, proj, basisE]
            · simp [emb, proj, basisE]
          · refine Fin.cases ?_ (fun j => ?_) i
            · simp [emb, proj, basisE]; exact hg₁_f0_zero u
            · simp [emb, proj, basisE]
          · simp [emb, proj, basisE]
        have h1 := congrArg g₁.invFun hdecomp
        rw [g₁.left_inv] at h1
        change emb u = (unitaryInv g₁).toFun (emb (proj (g₁.toFun (emb u))) +
            ((g₁.toFun (emb u)).1 ⟨0, hr⟩) • basisE ⟨0, hr⟩) at h1
        rw [(unitaryInv g₁).map_add, (unitaryInv g₁).map_smul] at h1
        change emb u = g₁.invFun (emb (proj (g₁.toFun (emb u)))) +
            ((g₁.toFun (emb u)).1 ⟨0, hr⟩) • g₁.invFun (basisE ⟨0, hr⟩) at h1
        rw [hg₁_inv_e0] at h1
        have h2 := congrArg proj h1
        have hpe : proj (emb u) = u := by ext i <;> rfl
        have hp_add : ∀ a b, proj (a + b) = proj a + proj b := fun _ _ => rfl
        have hp_smul : ∀ (α : E) b, proj (α • b) = α • proj b := fun _ _ => rfl
        have hp_e0 : proj (basisE (D := D) (r := r + 1) (K₀ := K₀) ⟨0, hr⟩) = 0 := by
          ext i <;> simp [proj, basisE]
        rw [hpe, hp_add, hp_smul, hp_smul, hp_e0, hspace_smul_zero, hspace_smul_zero, add_zero] at h2
        exact h2.symm
      right_inv := fun u => by
        have hdecomp : g₁.invFun (emb u) = emb (proj (g₁.invFun (emb u))) +
            ((g₁.invFun (emb u)).1 ⟨0, hr⟩) • basisE ⟨0, hr⟩ := by
          ext i
          · refine Fin.cases ?_ (fun j => ?_) i
            · simp [emb, proj, basisE]
            · simp [emb, proj, basisE]
          · refine Fin.cases ?_ (fun j => ?_) i
            · simp [emb, proj, basisE]; exact hg₁_inv_f0_zero u
            · simp [emb, proj, basisE]
          · simp [emb, proj, basisE]
        have h1 := congrArg g₁.toFun hdecomp
        rw [g₁.right_inv, g₁.map_add, g₁.map_smul, hg₁_e0] at h1
        have h2 := congrArg proj h1
        have hpe : proj (emb u) = u := by ext i <;> rfl
        have hp_add : ∀ a b, proj (a + b) = proj a + proj b := fun _ _ => rfl
        have hp_smul : ∀ (α : E) b, proj (α • b) = α • proj b := fun _ _ => rfl
        have hp_e0 : proj (basisE (D := D) (r := r + 1) (K₀ := K₀) ⟨0, hr⟩) = 0 := by
          ext i <;> simp [proj, basisE]
        rw [hpe, hp_add, hp_smul, hp_smul, hp_e0, hspace_smul_zero, hspace_smul_zero, add_zero] at h2
        exact h2.symm
      map_add := fun u w => by
        have he : emb (u + w) = emb u + emb w := by
          ext i
          · refine Fin.cases (by simp [emb]) (fun _ => rfl) i
          · refine Fin.cases (by simp [emb]) (fun _ => rfl) i
          · rfl
        rw [he, g₁.map_add]; rfl
      map_smul := fun α u => by
        have he : emb (α • u) = α • emb u := by
          ext i
          · refine Fin.cases (by simp [emb]) (fun _ => rfl) i
          · refine Fin.cases (by simp [emb]) (fun _ => rfl) i
          · rfl
        rw [he, g₁.map_smul]; rfl
      map_herm := fun u w => by
        have h1 := g₁.map_herm (emb u) (emb w)
        have h_emb : hermForm (emb u) (emb w) = hermForm u w := by
          unfold hermForm; congr 1
          rw [fin_sum_succ]; simp [emb, sigma_zero]
        have h_proj : hermForm (g₁.toFun (emb u)) (g₁.toFun (emb w)) =
            hermForm (proj (g₁.toFun (emb u))) (proj (g₁.toFun (emb w))) := by
          unfold hermForm; congr 1
          rw [fin_sum_succ]
          have h0u : (g₁.toFun (emb u)).2.1 0 = 0 := hg₁_f0_zero u
          have h0w : (g₁.toFun (emb w)).2.1 0 = 0 := hg₁_f0_zero w
          simp [proj, h0u, h0w, sigma_zero]
        rw [← h_proj, h1, h_emb]
    }
    -- Step 3: Apply IH to `g_red` with `s' = if s = 0 then 0 else r`
    let s' : ℕ := if s = 0 then 0 else r
    have hs' : s' = 0 ∨ s' = r := by dsimp only [s']; split_ifs; left; rfl; right; rfl
    rcases ih s' hs' g_red with ⟨p_red, k_red, hp_red, hk_red, hcomp_red⟩
    -- Lift `k_red` to `k₂ : UnitaryGroup D (r+1) K₀` acting as `id` on `H_0` and `k_red` on `H^r ⊕ V₀`
    let k₂ : UnitaryGroup D (r + 1) K₀ := {
      toFun := fun w => (Fin.cases (w.1 ⟨0, hr⟩) (k_red.toFun (proj w)).1,
                         Fin.cases (w.2.1 ⟨0, hr⟩) (k_red.toFun (proj w)).2.1,
                         (k_red.toFun (proj w)).2.2)
      invFun := fun w => (Fin.cases (w.1 ⟨0, hr⟩) (k_red.invFun (proj w)).1,
                          Fin.cases (w.2.1 ⟨0, hr⟩) (k_red.invFun (proj w)).2.1,
                          (k_red.invFun (proj w)).2.2)
      left_inv := fun w => by
        ext i
        · refine Fin.cases rfl (fun j => ?_) i
          simp [proj, k_red.left_inv]
        · refine Fin.cases rfl (fun j => ?_) i
          simp [proj, k_red.left_inv]
        · simp [proj, k_red.left_inv]
      right_inv := fun w => by
        ext i
        · refine Fin.cases rfl (fun j => ?_) i
          simp [proj, k_red.right_inv]
        · refine Fin.cases rfl (fun j => ?_) i
          simp [proj, k_red.right_inv]
        · simp [proj, k_red.right_inv]
      map_add := fun u w => by
        have hp : proj (u + w) = proj u + proj w := rfl
        ext i
        · refine Fin.cases rfl (fun j => ?_) i
          simp [hp, k_red.map_add]
        · refine Fin.cases rfl (fun j => ?_) i
          simp [hp, k_red.map_add]
        · simp [hp, k_red.map_add]
      map_smul := fun α w => by
        have hp : proj (α • w) = α • proj w := rfl
        ext i
        · refine Fin.cases rfl (fun j => ?_) i
          simp [hp, k_red.map_smul]
        · refine Fin.cases rfl (fun j => ?_) i
          simp [hp, k_red.map_smul]
        · simp [hp, k_red.map_smul]
      map_herm := fun u w => by
        unfold hermForm
        rw [fin_sum_succ, fin_sum_succ]
        have hred := k_red.map_herm (proj u) (proj w)
        unfold hermForm at hred
        simp only [Fin.cases_zero, Fin.cases_succ, proj] at hred ⊢
        rw [add_assoc, hred, ← add_assoc]
        rfl
    }
    have hk₂_stab : IsLatticeStab s k₂ := by
      intro w
      rcases hs with rfl | rfl
      · have hs'0 : s' = 0 := rfl
        have hkred0 := hk_red (proj w)
        rw [hs'0] at hkred0
        unfold stdLattice at hkred0 ⊢
        simp only [Nat.sub_zero] at hkred0 ⊢
        constructor
        · rintro ⟨h1, h2, _, h4⟩
          have hred := hkred0.mp ⟨fun j => h1 j.succ, fun j _ => h2 j.succ j.succ.isLt,
            fun j hj => absurd j.isLt (Nat.not_lt.mpr hj), h4⟩
          refine ⟨fun i => Fin.cases (h1 ⟨0, hr⟩) hred.1 i,
                  fun i _ => Fin.cases (h2 ⟨0, hr⟩ hr) (fun j => hred.2.1 j j.isLt) i,
                  fun i hi => absurd i.isLt (Nat.not_lt.mpr hi), hred.2.2.2⟩
        · rintro ⟨h1, h2, _, h4⟩
          have hred := hkred0.mpr ⟨fun j => h1 j.succ, fun j _ => h2 j.succ j.succ.isLt,
            fun j hj => absurd j.isLt (Nat.not_lt.mpr hj), h4⟩
          refine ⟨fun i => Fin.cases (h1 ⟨0, hr⟩) hred.1 i,
                  fun i _ => Fin.cases (h2 ⟨0, hr⟩ hr) (fun j => hred.2.1 j j.isLt) i,
                  fun i hi => absurd i.isLt (Nat.not_lt.mpr hi), hred.2.2.2⟩
      · have hs'r : s' = r := if_neg (Nat.succ_ne_zero r)
        have hkredr := hk_red (proj w)
        rw [hs'r] at hkredr
        unfold stdLattice at hkredr ⊢
        simp only [Nat.sub_self] at hkredr ⊢
        constructor
        · rintro ⟨h1, _, h3, h4⟩
          have hred := hkredr.mp ⟨fun j => h1 j.succ, fun _ hj => absurd hj (Nat.not_lt_zero _),
            fun j _ => h3 j.succ (Nat.zero_le _), h4⟩
          refine ⟨fun i => Fin.cases (h1 ⟨0, hr⟩) hred.1 i,
                  fun _ hi => absurd hi (Nat.not_lt_zero _),
                  fun i _ => Fin.cases (h3 ⟨0, hr⟩ (Nat.zero_le _)) (fun j => hred.2.2.1 j (Nat.zero_le _)) i,
                  hred.2.2.2⟩
        · rintro ⟨h1, _, h3, h4⟩
          have hred := hkredr.mpr ⟨fun j => h1 j.succ, fun _ hj => absurd hj (Nat.not_lt_zero _),
            fun j _ => h3 j.succ (Nat.zero_le _), h4⟩
          refine ⟨fun i => Fin.cases (h1 ⟨0, hr⟩) hred.1 i,
                  fun _ hi => absurd hi (Nat.not_lt_zero _),
                  fun i _ => Fin.cases (h3 ⟨0, hr⟩ (Nat.zero_le _)) (fun j => hred.2.2.1 j (Nat.zero_le _)) i,
                  hred.2.2.2⟩
    -- Set `k := k₂ ∘ k₁ ∈ K_s` and `p := g ∘ k⁻¹ = g₁ ∘ k₂⁻¹`!
    let k : UnitaryGroup D (r + 1) K₀ := k₂.comp k₁
    let p : UnitaryGroup D (r + 1) K₀ := g₁.comp (unitaryInv k₂)
    have hk_stab : IsLatticeStab s k := fun w => (hk₁_stab w).trans (hk₂_stab (k₁.toFun w))
    have hp_comp : g.toFun = (p.comp k).toFun := by
      funext w
      change g.toFun w = g.toFun (k₁.invFun (k₂.invFun (k₂.toFun (k₁.toFun w))))
      rw [k₂.left_inv, k₁.left_inv]
    -- Show `p ∈ P₀`!
    have hp_min : IsMinParabolic p := by
      intro m hm w
      cases m with
      | zero =>
        have h0 : ∀ x : HSpace D (r + 1) K₀, stdIsoFlag 0 x ↔ x = 0 := by
          intro x; unfold stdIsoFlag; constructor
          · rintro ⟨h1, h2, h3⟩; ext i
            · exact h1 i (Nat.zero_le _)
            · exact congrFun h2 i
            · exact congrFun h3 i
          · rintro rfl; exact ⟨fun _ _ => rfl, rfl, rfl⟩
        rw [h0, h0]
        constructor
        · rintro rfl; exact unitary_map_zero p
        · intro h; have := congrArg p.invFun h; rw [p.left_inv] at this
          exact this.trans (unitary_map_zero (unitaryInv p))
      | succ m =>
        -- `w ∈ W_{m+1}` iff `w.2.1 = 0 ∧ w.2.2 = 0 ∧ proj w ∈ W_m`!
        have hflag : ∀ x : HSpace D (r + 1) K₀, stdIsoFlag (m + 1) x ↔
            x.2.1 ⟨0, hr⟩ = 0 ∧ stdIsoFlag m (proj x) := by
          intro x; unfold stdIsoFlag; constructor
          · rintro ⟨h1, h2, h3⟩
            refine ⟨congrFun h2 ⟨0, hr⟩, fun i hi => h1 i.succ (Nat.succ_le_succ hi), ?_, h3⟩
            funext i; exact congrFun h2 i.succ
          · rintro ⟨h20, h1, h2, h3⟩
            refine ⟨fun i hi => ?_, ?_, h3⟩
            · refine Fin.cases (fun h => absurd h (Nat.not_le.mpr (Nat.succ_pos m))) (fun j hj => h1 j (Nat.le_of_succ_le_succ hj)) i hi
            · funext i; refine Fin.cases h20 (fun j => congrFun h2 j) i
        rw [hflag w, hflag (p.toFun w)]
        -- Compute `proj (p.toFun w)` when `w.2.1 ⟨0, hr⟩ = 0`!
        have hp_proj_of_f0 : ∀ x : HSpace D (r + 1) K₀, x.2.1 ⟨0, hr⟩ = 0 →
            (p.toFun x).2.1 ⟨0, hr⟩ = 0 ∧ proj (p.toFun x) = p_red.toFun (proj x) := by
          intro x hx0
          have hdecomp : k₂.invFun x = x.1 ⟨0, hr⟩ • basisE ⟨0, hr⟩ + emb (k_red.invFun (proj x)) := by
            ext i
            · refine Fin.cases (by simp [k₂, emb, basisE]) (fun j => by simp [k₂, emb, basisE]) i
            · refine Fin.cases (by simp [k₂, emb, basisE]; exact hx0) (fun j => by simp [k₂, emb, basisE]) i
            · simp [k₂, emb, basisE]
          have hp_x : p.toFun x = x.1 ⟨0, hr⟩ • (c⁻¹ • basisE ⟨0, hr⟩) + g₁.toFun (emb (k_red.invFun (proj x))) := by
            change g₁.toFun (k₂.invFun x) = _
            rw [hdecomp, g₁.map_add, g₁.map_smul, hg₁_e0]
          rw [hp_x]
          constructor
          · change (x.1 ⟨0, hr⟩ * (c⁻¹ * 0)) + (g₁.toFun (emb (k_red.invFun (proj x)))).2.1 ⟨0, hr⟩ = 0
            rw [mul_zero, mul_zero, zero_add, hg₁_f0_zero]
          · have h1 : proj (x.1 ⟨0, hr⟩ • (c⁻¹ • basisE (D := D) (r := r + 1) (K₀ := K₀) ⟨0, hr⟩) +
                g₁.toFun (emb (k_red.invFun (proj x)))) = g_red.toFun (k_red.invFun (proj x)) := by
              ext i <;> simp [proj, basisE, g_red]
            rw [h1, hcomp_red]
            change p_red.toFun (k_red.toFun (k_red.invFun (proj x))) = p_red.toFun (proj x)
            rw [k_red.right_inv]
        have hp_f0_iff : w.2.1 ⟨0, hr⟩ = 0 ↔ (p.toFun w).2.1 ⟨0, hr⟩ = 0 := by
          constructor
          · exact fun h => (hp_proj_of_f0 w h).1
          · intro hpw0
            have h1 := p.map_herm w (basisE ⟨0, hr⟩)
            have hp_e0 : p.toFun (basisE ⟨0, hr⟩) = c⁻¹ • basisE ⟨0, hr⟩ := by
              change g₁.toFun (k₂.invFun (basisE ⟨0, hr⟩)) = c⁻¹ • basisE ⟨0, hr⟩
              have hk2e0 : k₂.invFun (basisE ⟨0, hr⟩) = basisE ⟨0, hr⟩ := by
                have h0 : proj (basisE (D := D) (r := r + 1) (K₀ := K₀) ⟨0, hr⟩) = 0 := by
                  ext i <;> simp [proj, basisE]
                have h0' : k_red.invFun 0 = 0 := unitary_map_zero (unitaryInv k_red)
                ext i
                · refine Fin.cases (by simp [k₂, basisE]) (fun j => ?_) i
                  change (k_red.invFun (proj (basisE ⟨0, hr⟩))).1 j = 0
                  rw [h0, h0']; rfl
                · refine Fin.cases (by simp [k₂, basisE]) (fun j => ?_) i
                  change (k_red.invFun (proj (basisE ⟨0, hr⟩))).2.1 j = 0
                  rw [h0, h0']; rfl
                · change (k_red.invFun (proj (basisE ⟨0, hr⟩))).2.2 i = 0
                  rw [h0, h0']; rfl
              rw [hk2e0, hg₁_e0]
            rw [hp_e0, hermForm_smul_right, hermForm_basisE, hermForm_basisE, hpw0, mul_zero] at h1
            exact h1.symm
        constructor
        · rintro ⟨hw0, hflag_w⟩
          rcases hp_proj_of_f0 w hw0 with ⟨hpw0, hproj_eq⟩
          rw [hproj_eq]
          exact ⟨hpw0, (hp_red m (Nat.le_of_succ_le_succ hm) (proj w)).mp hflag_w⟩
        · rintro ⟨hpw0, hflag_pw⟩
          have hw0 : w.2.1 ⟨0, hr⟩ = 0 := hp_f0_iff.mpr hpw0
          rcases hp_proj_of_f0 w hw0 with ⟨_, hproj_eq⟩
          rw [hproj_eq] at hflag_pw
          exact ⟨hw0, (hp_red m (Nat.le_of_succ_le_succ hm) (proj w)).mpr hflag_pw⟩
    exact ⟨p, k, hp_min, hk_stab, hp_comp⟩

private lemma part3 {E : Type} [Field E] (D : DVRQuadExt E) (r : ℕ) (K₀ : AnisoKernel D)
    (s : ℕ) (hs : s ≤ r) :
    IsGoodLattice D r K₀ s ↔ s = 0 ∨ s = r := by
  constructor
  · intro hgood
    by_contra hne
    push_neg at hne
    have hs_pos : 0 < s := Nat.pos_of_ne_zero hne.1
    have hs_lt : s < r := lt_of_le_of_ne hs hne.2
    let i₀ : Fin r := ⟨0, by omega⟩
    let i₁ : Fin r := ⟨r - 1, by omega⟩
    let g := weylElem0 D r K₀ (fun _ => false) (Equiv.swap i₀ i₁)
    rcases hgood g with ⟨p, k, hp, hk, hcomp⟩
    -- `g(e_{r-1}) = e_0`, so `k(e_{r-1}) = p⁻¹(e_0) = c e_0` for some `c ≠ 0`!
    have hge1 : g.toFun (basisE i₁) = basisE i₀ := by
      ext j
      · dsimp only [g, weylElem0, basisE]
        by_cases hj : j = i₀
        · subst hj; simp [Equiv.swap_apply_left]
        · have hne' : Equiv.swap i₀ i₁ j ≠ i₁ := fun h => hj (by
            have := congrArg (Equiv.swap i₀ i₁) h
            simpa [Equiv.swap_apply_right] using this)
          simp [hj, hne']
      · rfl
      · rfl
    have hke1_flag : stdIsoFlag 1 (k.toFun (basisE i₁)) := by
      have h1 : stdIsoFlag 1 (basisE (D := D) (r := r) (K₀ := K₀) i₀) :=
        ⟨fun i hi => by simp [basisE]; intro h; subst h; dsimp only [i₀] at hi; omega, rfl, rfl⟩
      have h2 : p.toFun (k.toFun (basisE i₁)) = basisE i₀ := by
        have := congrFun hcomp (basisE i₁)
        change g.toFun (basisE i₁) = p.toFun (k.toFun (basisE i₁)) at this
        rw [← this, hge1]
      exact (hp 1 (by omega) (k.toFun (basisE i₁))).mpr (h2 ▸ h1)
    let c : E := (k.toFun (basisE i₁)).1 i₀
    have hke1_eq : k.toFun (basisE i₁) = c • basisE i₀ := by
      ext j
      · by_cases hj : j = i₀
        · subst hj; change (k.toFun (basisE i₁)).1 i₀ = c * 1; simp [c]
        · have hj1 : 1 ≤ j.val := by
            by_contra hlt; push Not at hlt
            exact hj (Fin.ext (by dsimp only [i₀]; omega))
          change (k.toFun (basisE i₁)).1 j = c * (if j = i₀ then 1 else 0)
          rw [if_neg hj, mul_zero]
          exact hke1_flag.1 j hj1
      · change (k.toFun (basisE i₁)).2.1 j = c * 0
        rw [mul_zero]; exact congrFun hke1_flag.2.1 j
      · change (k.toFun (basisE i₁)).2.2 j = c * 0
        rw [mul_zero]; exact congrFun hke1_flag.2.2 j
    have hc_ne : c ≠ 0 := by
      intro hc0
      have h0b : (0 : E) • basisE (D := D) (r := r) (K₀ := K₀) i₀ = 0 := by ext j <;> simp [basisE]
      rw [hc0, h0b] at hke1_eq
      have := congrArg k.invFun hke1_eq
      rw [k.left_inv] at this
      have h0 : k.invFun 0 = 0 := unitary_map_zero (unitaryInv k)
      rw [h0] at this
      have h1 := congrFun (congrArg Prod.fst this) i₁
      simp [basisE] at h1
    -- `c⁻¹ ∈ O` because `k⁻¹(e_0) = c⁻¹ e_{r-1} ∈ L_s`
    have he0 : stdLattice s (basisE (D := D) (r := r) (K₀ := K₀) i₀) := by
      refine ⟨fun j => ?_, fun _ _ => D.O.zero_mem, fun _ _ => by simp [basisE, D.O.zero_mem], fun _ => D.O.zero_mem⟩
      dsimp only [basisE]; split_ifs; exact D.O.one_mem; exact D.O.zero_mem
    have hc_inv : c⁻¹ ∈ D.O := by
      have h1 : k.invFun (basisE i₀) = c⁻¹ • basisE i₁ := by
        have := congrArg k.invFun hke1_eq
        rw [k.left_inv] at this
        change basisE i₁ = (unitaryInv k).toFun (c • basisE i₀) at this
        rw [(unitaryInv k).map_smul] at this
        change basisE i₁ = c • k.invFun (basisE i₀) at this
        calc k.invFun (basisE i₀) = c⁻¹ • (c • k.invFun (basisE i₀)) := by
              rw [hspace_smul_smul, inv_mul_cancel₀ hc_ne, hspace_one_smul]
          _ = c⁻¹ • basisE i₁ := by rw [← this]
      have h2 : stdLattice s (k.invFun (basisE i₀)) := (hk _).mpr (by rwa [k.right_inv])
      rw [h1] at h2
      have := h2.1 i₁
      simpa [basisE] using this
    -- `c * ϖ⁻¹ ∈ O` because `f_0 ∈ L_s` ⇒ `k⁻¹(f_0) ∈ L_s` ⇒ `h(e_{r-1}, k⁻¹(f_0)) = σ((k⁻¹(f_0)).2.1 i₁) ∈ σ(ϖ) O`,
    -- and `h(e_{r-1}, k⁻¹(f_0)) = h(k(e_{r-1}), f_0) = h(c e_0, f_0) = c`!
    have hf0 : stdLattice s (basisF (D := D) (r := r) (K₀ := K₀) i₀) := by
      refine ⟨fun _ => D.O.zero_mem, fun j _ => ?_, fun j hj => ?_, fun _ => D.O.zero_mem⟩
      · dsimp only [basisF]; split_ifs; exact D.O.one_mem; exact D.O.zero_mem
      · have hji : j ≠ i₀ := fun h => by subst h; dsimp only [i₀] at hj; omega
        simp [basisF, hji, D.O.zero_mem]
    have hkf0_lat : stdLattice s (k.invFun (basisF i₀)) := (hk _).mpr (by rwa [k.right_inv])
    have hc_div : c * D.ϖ⁻¹ ∈ D.O := by
      have h1 : c = D.σ ((k.invFun (basisF i₀)).2.1 i₁) := by
        have h2 := k.map_herm (basisE i₁) (k.invFun (basisF i₀))
        rw [k.right_inv, hke1_eq, hermForm_smul_left, hermForm_basisF] at h2
        rw [hermForm_herm, hermForm_basisE] at h2
        simpa [basisE] using h2
      rw [h1]
      exact mul_varpi_inv_of_mul_sigma_varpi_inv D (by
        rw [← sigma_inv, ← map_mul]
        exact D.O_σ _ (hkf0_lat.2.2.1 i₁ (by dsimp only [i₁]; omega)))
    have hcontra : D.ϖ⁻¹ ∈ D.O := by
      have := D.O.mul_mem hc_inv hc_div
      rwa [← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul] at this
    exact D.ϖ_inv_not_mem hcontra
  · exact isGoodLattice_zero_or_r D K₀ r s

end OMA_mo_424809

theorem OMA.solution : type_of% @OMA.S_mo_424809.main := by
  intro E _ D r K₀ s hs
  have hp1 := OMA_mo_424809.part1 D r K₀ s
  have hp2 := OMA_mo_424809.part2 D r K₀ s hs
  have hp3 := OMA_mo_424809.part3 D r K₀ s hs
  exact ⟨hp1, hp2, hp3, hp2.trans hp3.symm⟩
