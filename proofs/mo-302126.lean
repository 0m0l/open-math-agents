import OMAStatements.S_mo_302126

namespace OMA_Helpers

open FormalMultilinearSeries

lemma series {a : ℕ → ℂ} {f : ℂ → ℂ}
    (h : ∀ z, HasSum (fun n => a n * z ^ n) (f z)) :
    HasFPowerSeriesAt f (ofScalars ℂ a) 0 := by
  refine ⟨↑(1 : NNReal), le_radius_of_summable _ ?_, by simp, ?_⟩
  · simpa [ofScalars_norm_eq_mul] using (h 1).summable.norm
  · intro y _
    simpa [ofScalars_apply_eq, mul_comm] using h y

lemma unique {a b : ℕ → ℂ} {f : ℂ → ℂ}
    (ha : ∀ z, HasSum (fun n => a n * z ^ n) (f z))
    (hb : ∀ z, HasSum (fun n => b n * z ^ n) (f z)) : a = b :=
  ofScalars_series_injective ℂ ℂ ((series ha).eq_formalMultilinearSeries (series hb))

def deg (p : ℕ × ℕ) := 2 * p.1 + p.2

def indices (n : ℕ) : Fin (n / 2 + 1) ≃ ↥(deg ⁻¹' {n}) where
  toFun j := ⟨(j, n - 2 * j.val), by
    change 2 * j.val + (n - 2 * j.val) = n
    omega⟩
  invFun p := ⟨p.val.1, by
    have hp : 2 * p.val.1 + p.val.2 = n := p.property
    omega⟩
  left_inv j := rfl
  right_inv p := by
    have hp : 2 * p.val.1 + p.val.2 = n := p.property
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change n - 2 * p.val.1 = p.val.2
      omega

lemma regroup (g : ℕ × ℕ → ℂ) (n : ℕ) :
    ∑' p : ↥(deg ⁻¹' {n}), g p.val =
    ∑ j ∈ Finset.range (n / 2 + 1), g (j, n - 2 * j) := by
  rw [← (indices n).tsum_eq, tsum_fintype, ← Fin.sum_univ_eq_sum_range]
  rfl

lemma product {a : ℕ → ℂ} {f : ℂ → ℂ}
    (h : ∀ z, HasSum (fun n => a n * z ^ n) (f z)) (c z : ℂ) :
    HasSum (fun n => (∑ j ∈ Finset.range (n / 2 + 1),
      c ^ j / (j.factorial : ℂ) * a (n - 2 * j)) * z ^ n)
      (Complex.exp (c * z ^ 2) * f z) := by
  rw [Complex.exp_eq_exp_ℂ]
  have he := NormedSpace.expSeries_div_hasSum_exp (c * z ^ 2)
  have hp := he.mul (h z) (summable_mul_of_summable_norm
    (f := fun j : ℕ => (c * z ^ 2) ^ j / (j.factorial : ℂ))
    (g := fun j => a j * z ^ j) he.summable.norm (h z).summable.norm)
  refine (hp.tsum_fiberwise deg).congr_fun fun n => ?_
  rw [regroup (fun p => (c * z ^ 2) ^ p.1 / (p.1.factorial : ℂ) * (a p.2 * z ^ p.2)) n, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_range] at hj
  rw [mul_pow, ← pow_mul, show z ^ n = z ^ (2 * j) * z ^ (n - 2 * j) by
    rw [← pow_add]; congr 1; omega]
  ring

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_302126.main := by
  intro k m φ hf ht coeff
  have hs (τ : UpperHalfPlane) (z : ℂ) :
      HasSum (fun n => coeff τ n * z ^ n) (φ τ z) := by
    refine (Complex.hasSum_taylorSeries_of_entire (hf τ) 0 z).congr_fun fun n => ?_
    simp only [coeff, sub_zero, smul_eq_mul]
    ring
  suffices H : ∀ (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (τ : UpperHalfPlane) (n : ℕ),
      let d := (γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ)
      coeff (γ • τ) n = d ^ (k + (n : ℤ)) *
        ∑ j ∈ Finset.range (n / 2 + 1),
          (2 * Real.pi * Complex.I * (m : ℂ) * (γ.1 1 0 : ℂ) / d) ^ j /
            (j.factorial : ℂ) * coeff τ (n - 2 * j) by
    refine ⟨H, ?_, ?_⟩
    · rintro rfl γ τ n
      dsimp only
      rw [H, Finset.sum_eq_single_of_mem 0 (by simp)]
      · simp
      · intro j _ hj
        simp [zero_pow hj]
    · intro τ he j
      have hh : coeff τ = fun n => coeff τ n * (-1 : ℂ) ^ n := by
        refine OMA_Helpers.unique (hs τ) fun z => ?_
        rw [← he z]
        refine (hs τ (-z)).congr_fun fun n => ?_
        rw [mul_assoc, ← mul_pow, neg_one_mul]
      have e := congrFun hh (2 * j + 1)
      simp [pow_add, pow_mul] at e
      linear_combination e / 2
  intro γ τ n d
  have hd : d ≠ 0 := by
    simpa [UpperHalfPlane.denom, d] using UpperHalfPlane.denom_ne_zero γ τ
  let c := 2 * Real.pi * Complex.I * (m : ℂ) * (γ.1 1 0 : ℂ) / d
  have eq : (fun r => coeff (γ • τ) r / d ^ r) =
      fun r => d ^ k * ∑ j ∈ Finset.range (r / 2 + 1),
        c ^ j / (j.factorial : ℂ) * coeff τ (r - 2 * j) := by
    apply OMA_Helpers.unique (f := fun z => φ (γ • τ) (z / d))
    · intro z
      refine (hs (γ • τ) (z / d)).congr_fun fun r => ?_
      rw [div_pow]
      ring
    · intro z
      rw [ht]
      rw [mul_assoc (d ^ k), mul_div_right_comm]
      refine ((product (hs τ) c z).mul_left (d ^ k)).congr_fun fun r => ?_
      rw [mul_assoc]
  have e := congrFun eq n
  rw [(div_eq_iff (pow_ne_zero n hd)).mp e, zpow_add₀ hd, zpow_natCast]
  unfold c
  ring
