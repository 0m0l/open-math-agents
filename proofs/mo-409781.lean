import OMAStatements.S_mo_409781

open OMA.S_mo_409781
open scoped BigOperators

lemma recurs_mul_409781 {F : Type*} [Field F] {n : ℕ} {b : ℕ → F}
    (v : F) (hb : Recurs n b) : Recurs n (fun x => v * b x) := by
  rcases hb with ⟨c, hc, hrec⟩
  refine ⟨c, hc, ?_⟩
  intro x hx
  change v * b (x + n) = ∑ i : Fin n, c i * (v * b (x + i.val))
  rw [hrec x hx, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

lemma norm_eq_one_of_power_409781 {z : ℂ} {m : ℕ} (hm : m ≠ 0)
    (hz : z ^ m = 1) : ‖z‖ = 1 := by
  apply (pow_eq_one_iff_of_nonneg (norm_nonneg z) hm).mp
  rw [← Complex.norm_pow, hz, norm_one]

lemma norm_sum_le_card_409781 (s : Finset ℕ) (f : ℕ → ℂ)
    (hf : ∀ x ∈ s, ‖f x‖ ≤ 1) : ‖∑ x ∈ s, f x‖ ≤ (s.card : ℝ) := by
  calc
    ‖∑ x ∈ s, f x‖ ≤ ∑ x ∈ s, ‖f x‖ := norm_sum_le s f
    _ ≤ ∑ _x ∈ s, (1 : ℝ) := Finset.sum_le_sum hf
    _ = (s.card : ℝ) := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one]

lemma norm_sum_eq_card_409781 (s : Finset ℕ) (f : ℕ → ℂ) (z : ℂ)
    (hf : ∀ x ∈ s, f x = z) (hz : ‖z‖ = 1) :
    ‖∑ x ∈ s, f x‖ = (s.card : ℝ) := by
  have hsum : (∑ x ∈ s, f x) = ∑ _x ∈ s, z := Finset.sum_congr rfl hf
  rw [hsum, Finset.sum_const, nsmul_eq_mul, Complex.norm_mul,
    Complex.norm_natCast, hz, mul_one]

theorem OMA.solution : type_of% @OMA.S_mo_409781.main := by
  intro F _ _ _ χ ψ _ _ n t b hbOrder hbPeriod
  have hχ (z : F) : ‖χ z‖ = 1 := by
    apply norm_eq_one_of_power_409781 (m := Fintype.card F) Fintype.card_ne_zero
    rw [← χ.map_nsmul_eq_pow, card_nsmul_eq_zero, AddChar.map_zero_eq_one]
  have hcard : 1 < Fintype.card F :=
    Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  have hψ (z : F) (hz : z ≠ 0) : ‖ψ z‖ = 1 := by
    apply norm_eq_one_of_power_409781 (m := Fintype.card F - 1) (by omega)
    calc
      ψ z ^ (Fintype.card F - 1) = ψ (z ^ (Fintype.card F - 1)) :=
        (map_pow ψ.toMonoidHom z _).symm
      _ = 1 := by rw [FiniteField.pow_card_sub_one_eq_one z hz, MulChar.map_one]
  constructor
  · intro a _ _
    constructor
    · refine norm_sum_le_card_409781 (support t b) (fun x => χ (a x / b x)) ?_
      intro x hx
      exact (hχ (a x / b x)).le
    · refine norm_sum_le_card_409781 (support t b) (fun x => ψ (a x / b x)) ?_
      intro x hx
      by_cases hz : a x / b x = 0
      · simp [hz, MulChar.map_zero]
      · exact (hψ (a x / b x) hz).le
  · intro v hv
    have hratio : ∀ x ∈ support t b, (v * b x) / b x = v := by
      intro x hx
      unfold support at hx
      exact mul_div_cancel_right₀ v (Finset.mem_filter.mp hx).2
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨recurs_mul_409781 v hbOrder.1, ?_⟩
      intro k hk hrec
      apply hbOrder.2 k hk
      simpa only [← mul_assoc, inv_mul_cancel₀ hv, one_mul] using
        (recurs_mul_409781 v⁻¹ hrec)
    · refine ⟨hbPeriod.1, ?_, ?_⟩
      · intro x hx
        exact congrArg (fun y => v * y) (hbPeriod.2.1 x hx)
      · intro s hs hst hperiod
        apply hbPeriod.2.2 s hs hst
        intro x hx
        exact mul_left_cancel₀ hv (hperiod x hx)
    · exact norm_sum_eq_card_409781 (support t b)
        (fun x => χ ((v * b x) / b x)) (χ v)
        (fun x hx => congrArg (fun z => χ z) (hratio x hx)) (hχ v)
    · exact norm_sum_eq_card_409781 (support t b)
        (fun x => ψ ((v * b x) / b x)) (ψ v)
        (fun x hx => congrArg (fun z => ψ z) (hratio x hx)) (hψ v hv)
