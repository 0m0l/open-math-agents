import OMAStatements.S_mo_346395
import Mathlib

lemma K1 {k A : Type*} [Field k] [Ring A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] (B : A →ₗ[k] A →ₗ[k] k) (x y : A)
    (h : ∀ n : ℕ, 0 < n → ∀ z ∈ 𝒜 n, B x z = 0) :
    B x y = B x (DirectSum.decompose 𝒜 y 0 : A) := by
  classical
  conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 y]
  rw [map_sum]
  refine Finset.sum_eq_single 0 ?_ ?_
  · intro n _ hn
    exact h n (Nat.pos_of_ne_zero hn) _ (SetLike.coe_mem _)
  · intro h0
    rw [DFinsupp.notMem_support_iff.mp h0]
    simp

lemma K2 {k A : Type*} [Field k] [Ring A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] (B : A →ₗ[k] A →ₗ[k] k) (x y : A)
    (h0 : 𝒜 0 = Submodule.span k {(1 : A)})
    (_h : ∀ n : ℕ, 0 < n → ∀ z ∈ 𝒜 n, B x z = 0) :
    ∃ t : k, ∀ x' : A, (∀ n : ℕ, 0 < n → ∀ z ∈ 𝒜 n, B x' z = 0) → B x' y = t * B x' 1 := by
  have hm : (DirectSum.decompose 𝒜 y 0 : A) ∈ Submodule.span k {(1 : A)} := by
    rw [← h0]; exact SetLike.coe_mem _
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hm
  refine ⟨t, fun x' hx' => ?_⟩
  rw [K1 𝒜 B x' y hx', ← ht, map_smul, smul_eq_mul]

theorem OMA.solution : type_of% @OMA.S_mo_346395.main := by
  intro k A _ _ _ _ 𝒜 _ B m p h0 hm htop hassoc hnd hp _ hr
  obtain ⟨q, hqm, hq⟩ := (Submodule.ne_bot_iff _).mp hm
  have hP : ∀ n : ℕ, 0 < n → ∀ z ∈ 𝒜 n, B p z = 0 := by
    intro n hn z hz
    obtain ⟨c, hc⟩ := hr z
    have hpow : ∀ j : ℕ, p * z ^ j = c ^ j • p := by
      intro j
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, hc, smul_smul, pow_succ]
    have hz0 : z ^ (m + 1) = 0 := by
      have := SetLike.pow_mem_graded (m + 1) hz
      rw [htop _ (by rw [smul_eq_mul]; nlinarith)] at this
      simpa using this
    have hc0 : c = 0 := by
      have := hpow (m + 1)
      rw [hz0, mul_zero] at this
      have h2 := (smul_eq_zero.mp this.symm).resolve_right hp
      exact pow_eq_zero_iff (Nat.succ_ne_zero m) |>.mp h2
    have := hassoc p z 1
    rw [mul_one, hc, hc0, zero_smul, map_zero] at this
    rw [← this]; rfl
  have hQ : ∀ n : ℕ, 0 < n → ∀ z ∈ 𝒜 n, B q z = 0 := by
    intro n hn z hz
    have h1 := SetLike.mul_mem_graded hqm hz
    rw [htop _ (by omega)] at h1
    have h2 : q * z = 0 := by simpa using h1
    have := hassoc q z 1
    rw [mul_one, h2, map_zero] at this
    rw [← this]; rfl
  have hq1 : B q 1 ≠ 0 := by
    intro h1
    apply hq
    apply hnd
    intro y
    obtain ⟨t, ht⟩ := K2 𝒜 B q y h0 hQ
    rw [ht q hQ, h1, mul_zero]
  have key : p - (B p 1 / B q 1) • q = 0 := by
    apply hnd
    intro y
    obtain ⟨t, ht⟩ := K2 𝒜 B q y h0 hQ
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, ht p hP, ht q hQ, smul_eq_mul]
    field_simp
    ring
  rw [sub_eq_zero] at key
  rw [key]
  exact Submodule.smul_mem _ _ hqm
