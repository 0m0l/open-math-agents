import OMAStatements.S_mo_299162
import Mathlib

namespace OMA.W287.M299

open OMA.S_mo_299162 Matrix

noncomputable def ext {N : ℕ} (ψ : Fin N → ℝ) (z : ℤ) : ℝ :=
  if h : 0 ≤ z ∧ z < N then ψ ⟨z.toNat, by omega⟩ else 0

theorem ext_fin {N : ℕ} (ψ : Fin N → ℝ) (p : Fin N) : ext ψ (p : ℤ) = ψ p := by
  unfold ext
  rw [dif_pos ⟨by omega, by omega⟩]
  congr 1

theorem sum_ind {N : ℕ} (ψ : Fin N → ℝ) (P : Fin N → Prop) [DecidablePred P] (z : ℤ)
    (hP : ∀ k, P k ↔ (k : ℤ) = z) :
    ∑ k, (if P k then (1 : ℝ) else 0) * ψ k = ext ψ z := by
  unfold ext
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨z.toNat, by omega⟩]
    · rw [if_pos ((hP _).2 (by simp; omega)), one_mul]
    · intro k _ hk
      rw [if_neg, zero_mul]
      intro hk'
      apply hk
      ext; have := (hP k).1 hk'; simp; omega
    · simp
  · apply Finset.sum_eq_zero
    intro k _
    rw [if_neg, zero_mul]
    intro hk'
    have := (hP k).1 hk'
    omega

noncomputable def pot (v : ℝ → ℝ) (θ ω E : ℝ) (a : ℤ) (p : ℤ) : ℝ :=
  v (θ + ((a + p : ℤ) : ℝ) * ω) - E

theorem row (v : ℝ → ℝ) (θ ω E : ℝ) (a : ℤ) (N : ℕ) (ψ : Fin N → ℝ) (p : Fin N) :
    (schrodingerMat v θ ω E a N *ᵥ ψ) p =
      ext ψ ((p : ℤ) - 1) + ext ψ ((p : ℤ) + 1) + pot v θ ω E a p * ψ p := by
  simp only [mulVec, dotProduct, schrodingerMat, add_mul, Finset.sum_add_distrib]
  rw [sum_ind ψ _ ((p : ℤ) - 1) (fun k => by omega),
    sum_ind ψ _ ((p : ℤ) + 1) (fun k => by omega)]
  congr 1
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, pot]


theorem extW {N n s : ℕ} (ψ : Fin N → ℝ) (z : ℤ) :
    ext (fun i : Fin n => ext ψ ((s : ℤ) + (i : ℕ))) z =
      if 0 ≤ z ∧ z < n then ext ψ ((s : ℤ) + z) else 0 := by
  by_cases h : 0 ≤ z ∧ z < n
  · rw [if_pos h]
    conv_lhs => unfold ext
    rw [dif_pos h]
    have : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg h.1
    simp only [this]
    rfl
  · rw [if_neg h]
    unfold ext
    rw [dif_neg h]

theorem win (v : ℝ → ℝ) (θ ω E : ℝ) (a : ℤ) {N n s : ℕ} (hs : s + n ≤ N) (ψ : Fin N → ℝ)
    (i : Fin n) :
    (schrodingerMat v θ ω E (a + s) n *ᵥ (fun i : Fin n => ext ψ ((s : ℤ) + (i : ℕ)))) i =
      (schrodingerMat v θ ω E a N *ᵥ ψ) ⟨s + i, by omega⟩
        - (if (i : ℕ) = 0 then ext ψ ((s : ℤ) - 1) else 0)
        - (if (i : ℕ) + 1 = n then ext ψ ((s : ℤ) + n) else 0) := by
  rw [row, row, extW, extW]
  have hp : pot v θ ω E (a + s) (i : ℤ) = pot v θ ω E a ((⟨s + i, by omega⟩ : Fin N) : ℤ) := by
    unfold pot; congr 4; push_cast; ring
  have hc : ((⟨s + i, by omega⟩ : Fin N) : ℤ) = (s : ℤ) + (i : ℕ) := by simp
  rw [hp, hc, ← ext_fin ψ ⟨s + i, by omega⟩, hc]
  have i2 := i.2
  rw [show (s : ℤ) + ((i : ℕ) : ℤ) - 1 = s + (((i : ℕ) : ℤ) - 1) by ring,
    show (s : ℤ) + ((i : ℕ) : ℤ) + 1 = s + (((i : ℕ) : ℤ) + 1) by ring]
  split_ifs <;>
    first
    | (exfalso; omega)
    | skip
  all_goals
    try (rw [show (s : ℤ) + (((i : ℕ) : ℤ) - 1) = s - 1 by omega])
    try (rw [show (s : ℤ) + (((i : ℕ) : ℤ) + 1) = s + n by omega])
    ring


theorem key (v : ℝ → ℝ) (θ ω E c ηn : ℝ) (a : ℤ) {n N : ℕ} (hn : 0 < n)
    (hcov : ∀ x : Fin N, ∃ (s : ℕ) (hs : s + n ≤ N) (G' : Matrix (Fin n) (Fin n) ℝ),
          schrodingerMat v θ ω E (a + (s : ℤ)) n * G' = 1 ∧
          G' * schrodingerMat v θ ω E (a + (s : ℤ)) n = 1 ∧
          (∀ y : Fin N, |((x : ℕ) : ℝ) - ((y : ℕ) : ℝ)| < (n : ℝ) / 10 →
            s ≤ (y : ℕ) ∧ (y : ℕ) < s + n) ∧
          (∀ i j : Fin n,
            |G' i j| < Real.exp (-c * |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| + ηn)))
    (ψ : Fin N → ℝ) (y : Fin N) (κ : ℝ)
    (hφ : ∀ p, (schrodingerMat v θ ω E a N *ᵥ ψ) p = if p = y then κ else 0)
    (x : Fin N) :
    ∃ (w₁ w₂ : Fin N) (β₁ β₂ : ℝ),
      (β₁ = 0 ∨ ((n : ℝ) / 10 ≤ |((x : ℕ) : ℝ) - ((w₁ : ℕ) : ℝ)| ∧
        β₁ ≤ Real.exp (-c * (|((x : ℕ) : ℝ) - ((w₁ : ℕ) : ℝ)| - 1) + ηn))) ∧
      (β₂ = 0 ∨ ((n : ℝ) / 10 ≤ |((x : ℕ) : ℝ) - ((w₂ : ℕ) : ℝ)| ∧
        β₂ ≤ Real.exp (-c * (|((x : ℕ) : ℝ) - ((w₂ : ℕ) : ℝ)| - 1) + ηn))) ∧
      0 ≤ β₁ ∧ 0 ≤ β₂ ∧
      |ψ x| ≤ |κ| * Real.exp (-c * |((x : ℕ) : ℝ) - ((y : ℕ) : ℝ)| + ηn)
        + β₁ * |ψ w₁| + β₂ * |ψ w₂| := by
  obtain ⟨s, hs, G', h1, h2, hwin, hbd⟩ := hcov x
  have hxs := hwin x (by simp; positivity)
  set i0 : Fin n := ⟨(x : ℕ) - s, by omega⟩ with hi0
  set ψW : Fin n → ℝ := fun i : Fin n => ext ψ ((s : ℤ) + (i : ℕ)) with hψW
  have hW : ψW = G' *ᵥ (schrodingerMat v θ ω E (a + s) n *ᵥ ψW) := by
    rw [mulVec_mulVec, h2, one_mulVec]
  have hx : ψ x = ψW i0 := by
    rw [hψW]; simp only
    rw [← ext_fin ψ x]
    congr 1
    simp [hi0]; omega
  have hloc : ψ x = ∑ i, G' i0 i * ((schrodingerMat v θ ω E a N *ᵥ ψ) ⟨s + i, by omega⟩)
      - G' i0 ⟨0, hn⟩ * ext ψ ((s : ℤ) - 1) - G' i0 ⟨n - 1, by omega⟩ * ext ψ ((s : ℤ) + n) := by
    have hx2 : ψ x = ∑ i, G' i0 i * (schrodingerMat v θ ω E (a + s) n *ᵥ ψW) i := by
      rw [hx]; conv_lhs => rw [hW]
      rfl
    have win' : ∀ i : Fin n, (schrodingerMat v θ ω E (a + s) n *ᵥ ψW) i =
        (schrodingerMat v θ ω E a N *ᵥ ψ) ⟨s + i, by omega⟩
        - (if (i : ℕ) = 0 then ext ψ ((s : ℤ) - 1) else 0)
        - (if (i : ℕ) + 1 = n then ext ψ ((s : ℤ) + n) else 0) :=
      fun i => win v θ ω E a hs ψ i
    have e1 : ∑ i : Fin n, G' i0 i * (if (i : ℕ) = 0 then ext ψ ((s : ℤ) - 1) else 0)
        = G' i0 ⟨0, hn⟩ * ext ψ ((s : ℤ) - 1) := by
      rw [Finset.sum_eq_single ⟨0, hn⟩]
      · simp
      · intro b _ hb
        rw [if_neg (fun h => hb (Fin.ext h)), mul_zero]
      · simp
    have e2 : ∑ i : Fin n, G' i0 i * (if (i : ℕ) + 1 = n then ext ψ ((s : ℤ) + n) else 0)
        = G' i0 ⟨n - 1, by omega⟩ * ext ψ ((s : ℤ) + n) := by
      rw [Finset.sum_eq_single ⟨n - 1, by omega⟩]
      · rw [if_pos (by simp; omega)]
      · intro b _ hb
        rw [if_neg (fun h => hb (Fin.ext (by simp; omega))), mul_zero]
      · simp
    rw [hx2]
    simp only [win', mul_sub, Finset.sum_sub_distrib, e1, e2]
  have hxs1 : ((s : ℕ) : ℝ) ≤ ((x : ℕ) : ℝ) := by exact_mod_cast hxs.1
  have hxs2 : ((x : ℕ) : ℝ) < (s : ℝ) + n := by exact_mod_cast hxs.2
  have hxs3 : ((x : ℕ) : ℝ) + 1 ≤ (s : ℝ) + n := by
    have : (x : ℕ) + 1 ≤ s + n := hxs.2
    exact_mod_cast this
  have ci0 : (((i0 : Fin n) : ℕ) : ℝ) = ((x : ℕ) : ℝ) - s := by
    rw [hi0]; simp only; rw [Nat.cast_sub hxs.1]
  have hT : |∑ i, G' i0 i * ((schrodingerMat v θ ω E a N *ᵥ ψ) ⟨s + i, by omega⟩)| ≤
      |κ| * Real.exp (-c * |((x : ℕ) : ℝ) - ((y : ℕ) : ℝ)| + ηn) := by
    simp only [hφ, mul_ite, mul_zero]
    by_cases hy : s ≤ (y : ℕ) ∧ (y : ℕ) < s + n
    · rw [Finset.sum_eq_single ⟨(y : ℕ) - s, by omega⟩]
      · rw [if_pos (Fin.ext (by simp; omega)), abs_mul, mul_comm]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        refine (hbd i0 ⟨(y : ℕ) - s, by omega⟩).le.trans (le_of_eq ?_)
        congr 3
        rw [ci0]; simp only; rw [Nat.cast_sub hy.1]; ring
      · intro b _ hb
        rw [if_neg]
        intro h
        apply hb
        ext
        have := congrArg Fin.val h
        simp at this ⊢
        omega
      · simp
    · rw [Finset.sum_eq_zero, abs_zero]
      · positivity
      · intro i _
        rw [if_neg]
        intro h
        apply hy
        have := congrArg Fin.val h
        simp at this
        omega
  have hb1 : ∃ (w : Fin N) (β : ℝ), (β = 0 ∨ ((n : ℝ) / 10 ≤ |((x : ℕ) : ℝ) - ((w : ℕ) : ℝ)| ∧
        β ≤ Real.exp (-c * (|((x : ℕ) : ℝ) - ((w : ℕ) : ℝ)| - 1) + ηn))) ∧ 0 ≤ β ∧
      |G' i0 ⟨0, hn⟩ * ext ψ ((s : ℤ) - 1)| ≤ β * |ψ w| := by
    by_cases h : 1 ≤ s
    · refine ⟨⟨s - 1, by omega⟩, |G' i0 ⟨0, hn⟩|, Or.inr ⟨?_, ?_⟩, abs_nonneg _, ?_⟩
      · by_contra hlt
        push Not at hlt
        have := hwin ⟨s - 1, by omega⟩ hlt
        simp at this
        omega
      · refine (hbd i0 ⟨0, hn⟩).le.trans (le_of_eq ?_)
        congr 2
        rw [ci0]; simp only [Nat.cast_sub h, Nat.cast_one, Nat.cast_zero, sub_zero]
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        ring
      · rw [abs_mul]
        apply le_of_eq
        congr 2
        rw [← ext_fin ψ ⟨s - 1, by omega⟩]
        congr 1
        simp; omega
    · refine ⟨x, 0, Or.inl rfl, le_refl _, ?_⟩
      have : ext ψ ((s : ℤ) - 1) = 0 := by
        unfold ext; rw [dif_neg]; omega
      rw [this]; simp
  have hb2 : ∃ (w : Fin N) (β : ℝ), (β = 0 ∨ ((n : ℝ) / 10 ≤ |((x : ℕ) : ℝ) - ((w : ℕ) : ℝ)| ∧
        β ≤ Real.exp (-c * (|((x : ℕ) : ℝ) - ((w : ℕ) : ℝ)| - 1) + ηn))) ∧ 0 ≤ β ∧
      |G' i0 ⟨n - 1, by omega⟩ * ext ψ ((s : ℤ) + n)| ≤ β * |ψ w| := by
    by_cases h : s + n < N
    · refine ⟨⟨s + n, h⟩, |G' i0 ⟨n - 1, by omega⟩|, Or.inr ⟨?_, ?_⟩, abs_nonneg _, ?_⟩
      · by_contra hlt
        push Not at hlt
        have := hwin ⟨s + n, h⟩ hlt
        simp at this
      · refine (hbd i0 ⟨n - 1, by omega⟩).le.trans (le_of_eq ?_)
        congr 2
        rw [ci0]; simp only [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one, Nat.cast_add]
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        ring
      · rw [abs_mul]
        apply le_of_eq
        congr 2
        rw [← ext_fin ψ ⟨s + n, h⟩]
        rfl
    · refine ⟨x, 0, Or.inl rfl, le_refl _, ?_⟩
      have : ext ψ ((s : ℤ) + n) = 0 := by
        unfold ext; rw [dif_neg]; omega
      rw [this]; simp
  obtain ⟨w₁, β₁, hβ₁, hβ₁0, hA⟩ := hb1
  obtain ⟨w₂, β₂, hβ₂, hβ₂0, hB⟩ := hb2
  refine ⟨w₁, w₂, β₁, β₂, hβ₁, hβ₂, hβ₁0, hβ₂0, ?_⟩
  rw [hloc]
  calc _ ≤ |∑ i, G' i0 i * ((schrodingerMat v θ ω E a N *ᵥ ψ) ⟨s + i, by omega⟩)
      - G' i0 ⟨0, hn⟩ * ext ψ ((s : ℤ) - 1)| + |G' i0 ⟨n - 1, by omega⟩ * ext ψ ((s : ℤ) + n)| :=
        abs_sub _ _
    _ ≤ |∑ i, G' i0 i * ((schrodingerMat v θ ω E a N *ᵥ ψ) ⟨s + i, by omega⟩)|
      + |G' i0 ⟨0, hn⟩ * ext ψ ((s : ℤ) - 1)| + |G' i0 ⟨n - 1, by omega⟩ * ext ψ ((s : ℤ) + n)| := by
        gcongr; exact abs_sub _ _
    _ ≤ _ := by linarith


theorem beta_le (c ηn n D β : ℝ) (hc : 0 < c) (hL : ηn - c / 20 * n + c + 3 ≤ 0)
    (h : β = 0 ∨ (n / 10 ≤ D ∧ β ≤ Real.exp (-c * (D - 1) + ηn))) :
    β * Real.exp (c / 2 * D) ≤ 1 / 4 := by
  rcases h with h | ⟨hD, hβ⟩
  · rw [h]; norm_num
  · calc β * Real.exp (c / 2 * D) ≤ Real.exp (-c * (D - 1) + ηn) * Real.exp (c / 2 * D) := by
          gcongr
      _ = Real.exp (-(c / 2) * D + c + ηn) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-3) := by
          apply Real.exp_le_exp.2
          nlinarith
      _ ≤ 1 / 4 := by
          have h3 := Real.add_one_le_exp 3
          rw [Real.exp_neg]
          rw [inv_le_comm₀ (Real.exp_pos 3) (by norm_num)]
          linarith

end OMA.W287.M299

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_299162.main := by
  intro c hc η hη
  have ht : Filter.Tendsto (fun n : ℕ => η n / (n : ℝ) + (c + 3) / (n : ℝ)) Filter.atTop
      (nhds 0) := by
    simpa using hη.add (tendsto_const_div_atTop_nhds_zero_nat (c + 3))
  have hev := (ht.eventually (gt_mem_nhds (show (0 : ℝ) < c / 20 by positivity))).and
    (Filter.eventually_ge_atTop 1)
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 hev
  refine ⟨fun n => η n + 1, n₀, ?_, ?_⟩
  · have : (fun n : ℕ => (η n + 1) / (n : ℝ)) = fun n : ℕ => η n / (n : ℝ) + 1 / (n : ℝ) := by
      funext n; ring
    rw [this]
    simpa using hη.add (tendsto_const_div_atTop_nhds_zero_nat 1)
  intro n N hn hnN a v θ ω E hcov
  obtain ⟨hlt, hn1⟩ := hn₀ n hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hL : η n - c / 20 * n + c + 3 ≤ 0 := by
    have : (η n + (c + 3)) / n < c / 20 := by rw [add_div]; exact hlt
    rw [div_lt_iff₀ hnpos] at this
    linarith
  have hn0 : 0 < n := hn1
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  set M := OMA.S_mo_299162.schrodingerMat v θ ω E a N with hM
  -- injectivity
  have hinj : ∀ ψ : Fin N → ℝ, M *ᵥ ψ = 0 → ψ = 0 := by
    intro ψ hψ
    obtain ⟨x, hx⟩ := Finite.exists_max (fun x => |ψ x|)
    obtain ⟨w₁, w₂, β₁, β₂, hβ₁, hβ₂, hβ₁0, hβ₂0, hbd⟩ :=
      OMA.W287.M299.key v θ ω E c (η n) a hn0 hcov ψ x 0
        (fun p => by rw [hψ]; simp) x
    have e1 := OMA.W287.M299.beta_le c (η n) n _ β₁ hc hL hβ₁
    have e2 := OMA.W287.M299.beta_le c (η n) n _ β₂ hc hL hβ₂
    have f1 : 1 ≤ Real.exp (c / 2 * |((x : ℕ) : ℝ) - ((w₁ : ℕ) : ℝ)|) :=
      Real.one_le_exp (by positivity)
    have f2 : 1 ≤ Real.exp (c / 2 * |((x : ℕ) : ℝ) - ((w₂ : ℕ) : ℝ)|) :=
      Real.one_le_exp (by positivity)
    have g1 : β₁ ≤ 1 / 4 := by nlinarith
    have g2 : β₂ ≤ 1 / 4 := by nlinarith
    have k1 : β₁ * |ψ w₁| ≤ 1 / 4 * |ψ x| := by
      have := hx w₁
      have := abs_nonneg (ψ w₁)
      nlinarith
    have k2 : β₂ * |ψ w₂| ≤ 1 / 4 * |ψ x| := by
      have := hx w₂
      have := abs_nonneg (ψ w₂)
      nlinarith
    have hz : |ψ x| = 0 := by
      have := abs_nonneg (ψ x)
      simp only [abs_zero, zero_mul] at hbd
      linarith
    funext z
    have := hx z
    have := abs_nonneg (ψ z)
    have : |ψ z| = 0 := by linarith
    simpa using this
  have hunit : IsUnit M := by
    apply Matrix.mulVec_injective_iff_isUnit.1
    intro u w huw
    have : M *ᵥ (u - w) = 0 := by rw [Matrix.mulVec_sub, huw, sub_self]
    exact sub_eq_zero.1 (hinj _ this)
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).1 hunit
  refine ⟨M⁻¹, Matrix.mul_nonsing_inv M hdet, Matrix.nonsing_inv_mul M hdet, ?_⟩
  intro i y
  set ψ : Fin N → ℝ := fun k => M⁻¹ k y with hψ
  have hφ : ∀ p, (M *ᵥ ψ) p = if p = y then 1 else 0 := by
    intro p
    have := congrFun (congrFun (Matrix.mul_nonsing_inv M hdet) p) y
    rw [Matrix.mul_apply] at this
    rw [Matrix.one_apply] at this
    rw [← this]
    rfl
  let Wt : Fin N → ℝ := fun x => |ψ x| * Real.exp (c / 2 * |((x : ℕ) : ℝ) - ((y : ℕ) : ℝ)|)
  obtain ⟨x, hx⟩ := Finite.exists_max Wt
  obtain ⟨w₁, w₂, β₁, β₂, hβ₁, hβ₂, hβ₁0, hβ₂0, hbd⟩ :=
    OMA.W287.M299.key v θ ω E c (η n) a hn0 hcov ψ y 1 hφ x
  have e1 := OMA.W287.M299.beta_le c (η n) n _ β₁ hc hL hβ₁
  have e2 := OMA.W287.M299.beta_le c (η n) n _ β₂ hc hL hβ₂
  set dx := |((x : ℕ) : ℝ) - ((y : ℕ) : ℝ)| with hdx
  have tri : ∀ w : Fin N, dx ≤ |((x : ℕ) : ℝ) - ((w : ℕ) : ℝ)| + |((w : ℕ) : ℝ) - ((y : ℕ) : ℝ)| :=
    fun w => abs_sub_le _ _ _
  have term : ∀ w : Fin N, ∀ β : ℝ, 0 ≤ β →
      β * Real.exp (c / 2 * |((x : ℕ) : ℝ) - ((w : ℕ) : ℝ)|) ≤ 1 / 4 →
      β * |ψ w| * Real.exp (c / 2 * dx) ≤ 1 / 4 * Wt x := by
    intro w β hβ hb
    have h1 : Real.exp (c / 2 * dx) ≤ Real.exp (c / 2 * |((x : ℕ) : ℝ) - ((w : ℕ) : ℝ)|) *
        Real.exp (c / 2 * |((w : ℕ) : ℝ) - ((y : ℕ) : ℝ)|) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have := tri w
      nlinarith
    have h2 := hx w
    calc β * |ψ w| * Real.exp (c / 2 * dx)
        ≤ β * |ψ w| * (Real.exp (c / 2 * |((x : ℕ) : ℝ) - ((w : ℕ) : ℝ)|) *
          Real.exp (c / 2 * |((w : ℕ) : ℝ) - ((y : ℕ) : ℝ)|)) := by
          apply mul_le_mul_of_nonneg_left h1
          exact mul_nonneg hβ (abs_nonneg _)
      _ = (β * Real.exp (c / 2 * |((x : ℕ) : ℝ) - ((w : ℕ) : ℝ)|)) * Wt w := by
          simp only [Wt]; ring
      _ ≤ 1 / 4 * Wt x := by
          apply mul_le_mul hb h2 (by positivity) (by norm_num)
  have first : Real.exp (-c * dx + η n) * Real.exp (c / 2 * dx) ≤ Real.exp (η n) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have : 0 ≤ dx := abs_nonneg _
    nlinarith
  have hWx : Wt x ≤ 2 * Real.exp (η n) := by
    have t1 := term w₁ β₁ hβ₁0 e1
    have t2 := term w₂ β₂ hβ₂0 e2
    have hpos : 0 < Real.exp (c / 2 * dx) := Real.exp_pos _
    have : Wt x ≤ (|(1 : ℝ)| * Real.exp (-c * dx + η n) + β₁ * |ψ w₁| + β₂ * |ψ w₂|) *
        Real.exp (c / 2 * dx) := by
      simp only [Wt]
      exact mul_le_mul_of_nonneg_right hbd hpos.le
    rw [abs_one, one_mul, add_mul, add_mul] at this
    linarith
  have hi := hx i
  have hpos : 0 < Real.exp (c / 2 * |((i : ℕ) : ℝ) - ((y : ℕ) : ℝ)|) := Real.exp_pos _
  have hfin : |ψ i| ≤ 2 * Real.exp (η n) *
      Real.exp (-(c / 2) * |((i : ℕ) : ℝ) - ((y : ℕ) : ℝ)|) := by
    have h3 : |ψ i| * Real.exp (c / 2 * |((i : ℕ) : ℝ) - ((y : ℕ) : ℝ)|) ≤
        2 * Real.exp (η n) := hi.trans hWx
    have h4 : Real.exp (-(c / 2) * |((i : ℕ) : ℝ) - ((y : ℕ) : ℝ)|) *
        Real.exp (c / 2 * |((i : ℕ) : ℝ) - ((y : ℕ) : ℝ)|) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have h5 : |ψ i| = |ψ i| * Real.exp (c / 2 * |((i : ℕ) : ℝ) - ((y : ℕ) : ℝ)|) *
        Real.exp (-(c / 2) * |((i : ℕ) : ℝ) - ((y : ℕ) : ℝ)|) := by
      rw [mul_assoc, mul_comm (Real.exp (c / 2 * _)), h4, mul_one]
    rw [h5]
    exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
  have he : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num); linarith
  calc |M⁻¹ i y| = |ψ i| := rfl
    _ ≤ 2 * Real.exp (η n) * Real.exp (-(c / 2) * |((i : ℕ) : ℝ) - ((y : ℕ) : ℝ)|) := hfin
    _ < Real.exp 1 * Real.exp (η n) * Real.exp (-(c / 2) * |((i : ℕ) : ℝ) - ((y : ℕ) : ℝ)|) := by
        gcongr
    _ = Real.exp (-(c / 2) * |((i : ℕ) : ℝ) - ((y : ℕ) : ℝ)| + (η n + 1)) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
