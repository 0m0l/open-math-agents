import OMAStatements.S_mo_237194

open OMA.S_mo_237194 Coalgebra TensorProduct WithConv Polynomial

namespace Aux237194

variable {R B : Type*} [CommRing R] [Ring B] [Bialgebra R B]

/-- `I^a B` as a submodule. -/
def P (I : Ideal R) (a : ℕ) : Submodule R B := I ^ a • (⊤ : Submodule R B)

lemma P_mul (I : Ideal R) {a b : ℕ} {x y : B} (hx : x ∈ P I a) (hy : y ∈ P I b) :
    x * y ∈ P I (a + b) := by
  unfold P at hx hy ⊢
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro r hr x _
    refine Submodule.smul_induction_on hy ?_ ?_
    · intro s hs y _
      have : (r • x) * (s • y) = (r * s) • (x * y) := by
        rw [smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [this, pow_add]
      exact Submodule.smul_mem_smul (Ideal.mul_mem_mul hr hs) trivial
    · intro y1 y2 h1 h2
      rw [mul_add]
      exact add_mem h1 h2
  · intro x1 x2 h1 h2
    rw [add_mul]
    exact add_mem h1 h2

lemma conv_mem (I : Ideal R) {a b : ℕ} (f g : WithConv (B →ₗ[R] B))
    (hf : ∀ x, f x ∈ P I a) (hg : ∀ x, g x ∈ P I b) (x : B) : (f * g) x ∈ P I (a + b) := by
  rw [(ℛ R x).convMul_apply]
  exact Submodule.sum_mem _ fun i _ => P_mul I (hf _) (hg _)

lemma pow_mem (I : Ideal R) (d : WithConv (B →ₗ[R] B)) (hd : ∀ x, d x ∈ P I 1) :
    ∀ (k : ℕ) (x : B), (d ^ (k + 1)) x ∈ P I (k + 1)
  | 0, x => by simpa using hd x
  | k + 1, x => by
    rw [pow_succ]
    exact conv_mem I _ _ (pow_mem I d hd k) hd x

lemma isNil (I : Ideal R) (m : ℕ) (hm : I ^ m = ⊥) (d : WithConv (B →ₗ[R] B))
    (hd : ∀ x, d x ∈ P I 1) : IsNilpotent d := by
  refine ⟨m + 1, ?_⟩
  apply WithConv.ext
  apply LinearMap.ext
  intro x
  have h := pow_mem I d hd m x
  have h0 : P (R := R) (B := B) I (m + 1) = ⊥ := by
    unfold P
    rw [pow_succ, hm]
    simp
  rw [h0] at h
  simpa using h

lemma unit_of (I : Ideal R) (m : ℕ) (hm : I ^ m = ⊥) (S0 : B →ₗ[R] B)
    (h : ∀ b : B, LinearMap.mul' R B (S0.rTensor B (comul (R := R) b))
        - algebraMap R B (counit (R := R) b) ∈ I • (⊤ : Submodule R B)) :
    IsUnit (toConv S0 * toConv (LinearMap.id : B →ₗ[R] B)) := by
  have hn : IsNilpotent (toConv S0 * toConv (LinearMap.id : B →ₗ[R] B) - 1) := by
    refine isNil I m hm _ fun x => ?_
    have := h x
    unfold P
    rw [pow_one]
    convert this using 1
    simp [LinearMap.rTensor, sub_eq_add_neg]
  have := hn.isUnit_one_add
  simpa using this

lemma unit_of' (I : Ideal R) (m : ℕ) (hm : I ^ m = ⊥) (S0 : B →ₗ[R] B)
    (h : ∀ b : B, LinearMap.mul' R B (S0.lTensor B (comul (R := R) b))
        - algebraMap R B (counit (R := R) b) ∈ I • (⊤ : Submodule R B)) :
    IsUnit (toConv (LinearMap.id : B →ₗ[R] B) * toConv S0) := by
  have hn : IsNilpotent (toConv (LinearMap.id : B →ₗ[R] B) * toConv S0 - 1) := by
    refine isNil I m hm _ fun x => ?_
    have := h x
    unfold P
    rw [pow_one]
    convert this using 1
    simp [LinearMap.lTensor, sub_eq_add_neg]
  have := hn.isUnit_one_add
  simpa using this

lemma exists_inv (I : Ideal R) (m : ℕ) (hm : I ^ m = ⊥) (S0 : B →ₗ[R] B)
    (h1 : ∀ b : B, LinearMap.mul' R B (S0.rTensor B (comul (R := R) b))
        - algebraMap R B (counit (R := R) b) ∈ I • (⊤ : Submodule R B))
    (h2 : ∀ b : B, LinearMap.mul' R B (S0.lTensor B (comul (R := R) b))
        - algebraMap R B (counit (R := R) b) ∈ I • (⊤ : Submodule R B)) :
    ∃ S : B →ₗ[R] B, toConv S * toConv (LinearMap.id : B →ₗ[R] B) = 1 ∧
      toConv (LinearMap.id : B →ₗ[R] B) * toConv S = 1 := by
  obtain ⟨u, hu⟩ := unit_of I m hm S0 h1
  obtain ⟨v, hv⟩ := unit_of' I m hm S0 h2
  have hL : (↑u⁻¹ * toConv S0) * toConv (LinearMap.id : B →ₗ[R] B) = 1 := by
    rw [mul_assoc, ← hu]; simp
  have hT : toConv (LinearMap.id : B →ₗ[R] B) * (toConv S0 * ↑v⁻¹) = 1 := by
    rw [← mul_assoc, ← hv]; simp
  have heq : (↑u⁻¹ * toConv S0 : WithConv (B →ₗ[R] B)) = toConv S0 * ↑v⁻¹ :=
    left_inv_eq_right_inv hL hT
  refine ⟨(↑u⁻¹ * toConv S0 : WithConv (B →ₗ[R] B)).ofConv, ?_, ?_⟩
  · simpa using hL
  · rw [toConv_ofConv, heq]; exact hT

end Aux237194

theorem OMA.solution : type_of% @OMA.S_mo_237194.main := by
  intro k _ n B _ _ S0 h1 h2
  have hm : hIdeal k n ^ (n + 1) = ⊥ := by
    unfold hIdeal
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_eq_bot, ← map_pow,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  obtain ⟨S, hS1, hS2⟩ := Aux237194.exists_inv (hIdeal k n) (n + 1) hm S0 h1 h2
  refine ⟨S, fun b => ?_, fun b => ?_⟩
  · have := LinearMap.congr_fun (congrArg WithConv.ofConv hS1) b
    simpa [LinearMap.rTensor] using this
  · have := LinearMap.congr_fun (congrArg WithConv.ofConv hS2) b
    simpa [LinearMap.lTensor] using this
