import OMAStatements.S_mo_506709
import Mathlib

namespace R506709

noncomputable def S {F : Type*} [Field F] (u x : F) : F := u * (x - 1) / (x * (u - 1))
noncomputable def Hh {F : Type*} [Field F] (u x : F) : F := (x - 1) / (u - 1)

lemma ident {F : Type*} [Field F] (w z u f β γ δ : F) (hw : w ≠ 0) (hz : z ≠ 0)
    (hu : u - 1 ≠ 0) (h2 : (2:F) ≠ 0) :
    ((δ - β*γ*f/2) * Hh u w + β*γ*f/2 * S u w ^ 2) * z +
      ((δ - β*γ*f/2) * Hh u z + β*γ*f/2 * S u z ^ 2) +
      f * (β * S u z) * (γ * S u w) * z⁻¹ +
      (β * S u w * (γ * S u w) * (z - z⁻¹ ^ 2) +
        (β * S u w * (γ * S u z) - β * S u z * (γ * S u w)) * (w * z - z⁻¹)) * (-(f/2)) =
    (δ - β*γ*f/2) * Hh u (w * z) + β*γ*f/2 * S u (w * z) ^ 2 := by
  unfold S Hh
  field_simp
  ring

lemma identS {F : Type*} [Field F] (w z u : F) (hw : w ≠ 0) (hz : z ≠ 0) (hu : u - 1 ≠ 0) :
    S u w * z⁻¹ + S u z = S u (w * z) := by
  unfold S
  field_simp
  ring

lemma pow_sub_mul {F : Type*} [Field F] {m : F} {p : ℕ} (hm : m ^ p = 1) (a k : ℕ)
    (ha : a ≤ p) : m ^ ((p - a) * k) = ((m ^ k)⁻¹) ^ a := by
  have h : m ^ ((p - a) * k) * (m ^ k) ^ a = 1 := by
    rw [← pow_mul, ← pow_add, show (p - a) * k + k * a = p * k by
      rw [mul_comm k a, ← Nat.add_mul, Nat.sub_add_cancel ha], pow_mul, hm, one_pow]
  rw [inv_pow]
  exact eq_inv_of_mul_eq_one_left h

end R506709

open OMA.S_mo_506709 R506709 in
theorem OMA.solution : type_of% @OMA.S_mo_506709.main := by
  intro p q μ φ hp hq hp2 hq2 hdvd hμp hμ1 hcase x
  haveI := Fact.mk hp
  haveI := Fact.mk hq
  obtain ⟨α, β, γ, δ⟩ := x
  set m : ZMod q := (μ : ZMod q) with hm
  set f : ZMod q := (φ : ZMod q) with hf
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp this
    exact hq2 this
  have hm0 : m ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega)] at hμp
    exact zero_ne_one hμp
  by_cases hα : α = 0
  · subst hα
    by_cases hz : β = 0 ∧ γ = 0 ∧ δ = 0
    · obtain ⟨rfl, rfl, rfl⟩ := hz
      refine ⟨q, hq, fun i => (0, i, 0, 0), ?_, rfl, ?_, 0, rfl⟩
      · intro i j hij
        simpa using congrArg (fun e => e.2.1) hij
      · intro i j
        simp [rajahMul]
    · refine ⟨q, hq, fun i => (0, i * β, i * γ, i * δ + f * β * γ * (i * (i - 1) * 2⁻¹)),
        ?_, ?_, ?_, 1, ?_⟩
      · intro i j hij
        simp only [Prod.mk.injEq] at hij
        obtain ⟨-, hb, hc, hd⟩ := hij
        by_contra hne
        have hne' : i - j ≠ 0 := sub_ne_zero.mpr hne
        have hb0 : β = 0 := by
          have : (i - j) * β = 0 := by rw [sub_mul, hb, sub_self]
          exact (mul_eq_zero.mp this).resolve_left hne'
        have hc0 : γ = 0 := by
          have : (i - j) * γ = 0 := by rw [sub_mul, hc, sub_self]
          exact (mul_eq_zero.mp this).resolve_left hne'
        subst hb0 hc0
        have hd0 : δ = 0 := by
          have : (i - j) * δ = 0 := by
            simp only [mul_zero, zero_mul, add_zero] at hd
            rw [sub_mul, hd, sub_self]
          exact (mul_eq_zero.mp this).resolve_left hne'
        exact hz ⟨rfl, rfl, hd0⟩
      · simp [rajahOne]
      · intro i j
        simp only [rajahMul, add_zero, ZMod.val_zero, mul_zero, pow_zero, mul_one, sub_self,
          zero_mul, Prod.mk.injEq, true_and]
        refine ⟨by ring, by ring, ?_⟩
        have h2' : (2 : ZMod q) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
        linear_combination (-(f * β * γ * i * j)) * h2'
      · simp
  · -- α ≠ 0: a cyclic subgroup of order p
    have hord : orderOf m = p := orderOf_eq_prime hμp hμ1
    have hpow : ∀ n : ℕ, m ^ (n % p) = m ^ n := by
      intro n; rw [← hord, pow_mod_orderOf]
    set u := m ^ α.val with hu
    have hu1 : u - 1 ≠ 0 := by
      intro h
      have h' : m ^ α.val = 1 := by rw [← hu]; exact sub_eq_zero.mp h
      have := orderOf_dvd_of_pow_eq_one h'
      rw [hord] at this
      have hv : α.val ≠ 0 := by rwa [ne_eq, ZMod.val_eq_zero]
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hv) this
      have := ZMod.val_lt α
      omega
    let W : ZMod p → ZMod q := fun i => m ^ (i * α).val
    have hW0 : ∀ i, W i ≠ 0 := fun i => pow_ne_zero _ hm0
    have hWadd : ∀ i j, W (i + j) = W i * W j := by
      intro i j
      simp only [W]
      rw [add_mul, ZMod.val_add, hpow, pow_add]
    refine ⟨p, hp, fun i => (i * α, β * S u (W i), γ * S u (W i),
      (δ - β*γ*f/2) * Hh u (W i) + β*γ*f/2 * S u (W i) ^ 2), ?_, ?_, ?_, 1, ?_⟩
    · intro i j hij
      simp only [Prod.mk.injEq] at hij
      exact mul_right_cancel₀ hα hij.1
    · simp [W, rajahOne, S, Hh]
    · intro i j
      have e1 : m ^ ((p - 1) * (j * α).val) = (W j)⁻¹ := by
        rw [pow_sub_mul hμp 1 _ (by omega), pow_one]
      have e3 : m ^ ((p - 2) * (j * α).val) = (W j)⁻¹ ^ 2 := pow_sub_mul hμp 2 _ (by omega)
      have e4 : m ^ ((i * α).val + (j * α).val) = W i * W j := pow_add _ _ _
      have e2 : m ^ (j * α).val = W j := rfl
      have key : (m - 1)⁻¹ * (W j - (W j)⁻¹ ^ 2) = (-(f/2)) * (W j - (W j)⁻¹ ^ 2) := by
        rcases hcase with h3 | hc
        · subst h3
          have hz3 : W j ^ 3 = 1 := by
            simp only [W]
            rw [← pow_mul, mul_comm, pow_mul, hμp, one_pow]
          have : W j - (W j)⁻¹ ^ 2 = 0 := by
            have hz := hW0 j
            field_simp
            linear_combination hz3
          rw [this, mul_zero, mul_zero]
        · have hm1 : m - 1 ≠ 0 := by
            intro h; rw [h, mul_zero] at hc
            exact h2 (by linear_combination hc)
          congr 1
          field_simp
          linear_combination hc
      simp only [rajahMul, Prod.mk.injEq]
      rw [e1, e3, e4, e2, ← add_mul i j α]
      rw [hWadd]
      refine ⟨rfl, ?_, ?_, ?_⟩
      · rw [← identS _ _ _ (hW0 i) (hW0 j) hu1]; ring
      · rw [← identS _ _ _ (hW0 i) (hW0 j) hu1]; ring
      · rw [← ident (W i) (W j) u f β γ δ (hW0 i) (hW0 j) hu1 h2]
        linear_combination (β * S u (W i) * (γ * S u (W i))) * key
    · simp only [one_mul]
      have hu0 : u ≠ 0 := pow_ne_zero _ hm0
      have hSu : S u u = 1 := by
        unfold S; field_simp
      have hHu : Hh u u = 1 := by
        unfold Hh; field_simp
      simp only [W, one_mul, ← hu, hSu, hHu]
      ext <;> simp <;> ring
