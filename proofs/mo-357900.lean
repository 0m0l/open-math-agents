import OMAStatements.S_mo_357900
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_357900.main := by
  intro H G _ _ _ π hπ hker g hg x hx
  have hx2 : x ^ 2 ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_pow, hx, ← hg, pow_orderOf_eq_one]
  have gen : ∀ y : H, π y = g → orderOf y = 2 * orderOf (y ^ 2) := by
    intro y hy
    have h2 : 2 ∣ orderOf y := by
      rw [← hg, ← hy]; exact orderOf_map_dvd π y
    rw [orderOf_pow_of_dvd two_ne_zero h2, Nat.mul_div_cancel' h2]
  have sq : ∀ k ∈ π.ker, (x * k) ^ 2 = x ^ 2 * k ^ 2 := by
    intro k hk
    have hc : Commute x k := Subgroup.mem_center_iff.mp (hker hk) x
    exact hc.mul_pow 2
  refine ⟨hx2, gen x hx, ?_⟩
  ext n
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hk : x⁻¹ * y ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hx, hy, inv_mul_cancel]
    refine ⟨⟨x⁻¹ * y, hk⟩, ?_⟩
    rw [← sq _ hk, mul_inv_cancel_left, gen y hy]
  · rintro ⟨⟨k, hk⟩, rfl⟩
    have hy : π (x * k) = g := by rw [map_mul, hx, MonoidHom.mem_ker.mp hk, mul_one]
    exact ⟨x * k, hy, by rw [gen (x * k) hy, sq k hk]⟩
