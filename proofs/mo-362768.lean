import OMAStatements.S_mo_362768
import Mathlib

open scoped commutatorElement

namespace OMA.Aux362768

def c3 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

theorem order3 : ∀ σ : Equiv.Perm (Fin 3), σ ^ 3 = 1 → σ ≠ 1 → σ = c3 ∨ σ = c3⁻¹ := by
  decide +kernel

theorem c3_pow : c3 ^ 3 = 1 := by decide +kernel

theorem c3_ne : c3 ≠ 1 := by decide +kernel

theorem c3_noncomm : Equiv.swap (0 : Fin 3) 1 * c3 ≠ c3 * Equiv.swap (0 : Fin 3) 1 := by
  decide +kernel

theorem comm_centralizes {H : Type} [Group H] (X : H)
    (hA : ∀ h : H, h * X * h⁻¹ = X ∨ h * X * h⁻¹ = X⁻¹) (g h : H) :
    ⁅g, h⁆ * X = X * ⁅g, h⁆ := by
  have hP : ∀ z : H, ∃ s : ℤˣ, z * X * z⁻¹ = X ^ (s : ℤ) := by
    intro z
    rcases hA z with h | h
    · exact ⟨1, by simpa using h⟩
    · exact ⟨-1, by simpa using h⟩
  have mulP : ∀ (a b : H) (s t : ℤˣ), a * X * a⁻¹ = X ^ (s : ℤ) → b * X * b⁻¹ = X ^ (t : ℤ) →
      (a * b) * X * (a * b)⁻¹ = X ^ ((s * t : ℤˣ) : ℤ) := by
    intro a b s t ha hb
    have e : (a * b) * X * (a * b)⁻¹ = a * (b * X * b⁻¹) * a⁻¹ := by group
    rw [e, hb, ← conj_zpow, ha, ← zpow_mul, Units.val_mul]
  have invP : ∀ (a : H) (s : ℤˣ), a * X * a⁻¹ = X ^ (s : ℤ) →
      a⁻¹ * X * a⁻¹⁻¹ = X ^ (s : ℤ) := by
    intro a s ha
    have h1 : X = a⁻¹ * X ^ (s : ℤ) * a⁻¹⁻¹ := by rw [← ha]; group
    have h3 : X ^ (s : ℤ) = ((a⁻¹ * X * a⁻¹⁻¹) ^ (s : ℤ)) ^ (s : ℤ) := by
      rw [conj_zpow, ← h1]
    rw [h3, ← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one]
  obtain ⟨s, hs⟩ := hP g
  obtain ⟨t, ht⟩ := hP h
  have h1 := mulP _ _ _ _ (mulP _ _ _ _ (mulP _ _ _ _ hs ht) (invP _ _ hs)) (invP _ _ ht)
  have hst : s * t * s * t = 1 := by
    rw [mul_assoc (s * t) s t, Int.units_mul_self]
  rw [hst, Units.val_one, zpow_one] at h1
  rw [commutatorElement_def]
  exact mul_inv_eq_iff_eq_mul.mp h1

end OMA.Aux362768

open OMA.Aux362768 in
theorem OMA.solution : type_of% @OMA.S_mo_362768.main := by
  intro H _
  refine ⟨fun e => ?_⟩
  obtain ⟨x, hx⟩ : ∃ x : commutator H, x = e.symm c3 := ⟨_, rfl⟩
  have hex : e x = c3 := by rw [hx, MulEquiv.apply_symm_apply]
  have hx3 : x ^ 3 = 1 := e.injective (by rw [map_pow, hex, c3_pow, map_one])
  have hx1 : x ≠ 1 := by
    intro h
    apply c3_ne
    rw [← hex, h, map_one]
  have hX3 : (x : H) ^ 3 = 1 := by rw [← Subgroup.coe_pow, hx3, Subgroup.coe_one]
  have hA : ∀ h : H, h * (x : H) * h⁻¹ = (x : H) ∨ h * (x : H) * h⁻¹ = (x : H)⁻¹ := by
    intro h
    have hmem : h * (x : H) * h⁻¹ ∈ commutator H :=
      (inferInstance : (commutator H).Normal).conj_mem _ x.2 h
    obtain ⟨y, hy⟩ : ∃ y : commutator H, (y : H) = h * (x : H) * h⁻¹ := ⟨⟨_, hmem⟩, rfl⟩
    have hy3 : y ^ 3 = 1 := by
      apply Subtype.ext
      rw [Subgroup.coe_pow, Subgroup.coe_one, hy, conj_pow, hX3]
      group
    have hy1 : y ≠ 1 := by
      intro h1
      have h2 : (y : H) = 1 := by rw [h1, Subgroup.coe_one]
      rw [hy] at h2
      have hX : (x : H) = 1 := by
        have h4 : (x : H) = h⁻¹ * (h * (x : H) * h⁻¹) * h := by group
        rw [h4, h2]
        group
      exact hx1 (Subtype.ext (by rw [hX, Subgroup.coe_one]))
    have hey3 : e y ^ 3 = 1 := by rw [← map_pow, hy3, map_one]
    have hey1 : e y ≠ 1 := fun h => hy1 (e.injective (by rw [h, map_one]))
    rcases order3 (e y) hey3 hey1 with h | h
    · left
      have hyx : y = x := e.injective (h.trans hex.symm)
      rw [← hy, hyx]
    · right
      have hyx : y = x⁻¹ := e.injective (by rw [h, map_inv, hex])
      rw [← hy, hyx, Subgroup.coe_inv]
  have hle : Subgroup.closure (commutatorSet H) ≤ Subgroup.centralizer {(x : H)} := by
    rw [Subgroup.closure_le]
    rintro _ ⟨g, h, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    rw [hz]
    exact (comm_centralizes _ hA g h).symm
  have hcent : ∀ z : H, z ∈ commutator H → z ∈ Subgroup.centralizer {(x : H)} := by
    intro z hz
    apply hle
    rw [← commutator_eq_closure]
    exact hz
  apply c3_noncomm
  have h1 := Subgroup.mem_centralizer_iff.mp (hcent _ (e.symm (Equiv.swap 0 1)).2) (x : H) rfl
  have h2 : x * e.symm (Equiv.swap 0 1) = e.symm (Equiv.swap 0 1) * x :=
    Subtype.ext (by rw [Subgroup.coe_mul, Subgroup.coe_mul]; exact h1)
  have h3 := congrArg e h2
  rw [map_mul, map_mul, hex, MulEquiv.apply_symm_apply] at h3
  exact h3.symm
