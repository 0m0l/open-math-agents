import OMAStatements.S_mo_250128

-- Reduction mo-250128.R1 of integrality of a Riccati-type equation
-- Credit: @minimumnz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_250128_R1

open scoped BigOperators

/-- Nonvanishing of the real part of `∏_{k=1}^n (1 + k i)` in `ℤ[i]`
(Amdeberhan–Medina–Moll, J. Number Theory 128 (2008), certifying nonzero denominators). -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (∏ k ∈ Finset.range n, (⟨1, (k : ℤ) + 1⟩ : GaussianInt)).re ≠ 0

/-- Pure Gaussian-integer divisibility and Diophantine norm obstruction for `n ≥ 5`. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n →
    let z := ∏ k ∈ Finset.range n, (⟨1, (k : ℤ) + 1⟩ : GaussianInt)
    ¬ (z.re ∣ z.im ∧ ∃ m : ℤ, z.im = m * z.re ∧
      (m ^ 2 + 1) * z.re ^ 2 = ∏ k ∈ Finset.range n, (((k : ℤ) + 1) ^ 2 + 1))

lemma gauss_prod_norm_sq (n : ℕ) :
    (∏ k ∈ Finset.range n, (⟨1, (k : ℤ) + 1⟩ : GaussianInt)).re ^ 2 +
      (∏ k ∈ Finset.range n, (⟨1, (k : ℤ) + 1⟩ : GaussianInt)).im ^ 2 =
    ∏ k ∈ Finset.range n, (((k : ℤ) + 1) ^ 2 + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    set w := ∏ k ∈ Finset.range m, (⟨1, (k : ℤ) + 1⟩ : GaussianInt)
    have hre : (w * (⟨1, (m : ℤ) + 1⟩ : GaussianInt)).re = w.re - w.im * ((m : ℤ) + 1) := by
      simp [Zsqrtd.re_mul]
      ring
    have him : (w * (⟨1, (m : ℤ) + 1⟩ : GaussianInt)).im = w.re * ((m : ℤ) + 1) + w.im := by
      simp [Zsqrtd.im_mul, add_comm]
    rw [hre, him, ← ih]
    ring

lemma x_eq_im_div_re (h1 : H1) :
    ∀ n : ℕ, 1 ≤ n →
      OMA.S_mo_250128.x n =
        ((∏ k ∈ Finset.range n, (⟨1, (k : ℤ) + 1⟩ : GaussianInt)).im : ℚ) /
          ((∏ k ∈ Finset.range n, (⟨1, (k : ℤ) + 1⟩ : GaussianInt)).re : ℚ) := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero =>
    simp [OMA.S_mo_250128.x]
  | succ j ih =>
    have hj1 : 1 ≤ j + 1 := Nat.succ_le_succ (Nat.zero_le j)
    have hj2 : 1 ≤ j + 2 := Nat.succ_le_succ (Nat.zero_le (j + 1))
    have hre1_int : (∏ k ∈ Finset.range (j + 1), (⟨1, (k : ℤ) + 1⟩ : GaussianInt)).re ≠ 0 :=
      h1 (j + 1) hj1
    have hre2_int : (∏ k ∈ Finset.range (j + 2), (⟨1, (k : ℤ) + 1⟩ : GaussianInt)).re ≠ 0 :=
      h1 (j + 2) hj2
    have hre1 : ((∏ k ∈ Finset.range (j + 1), (⟨1, (k : ℤ) + 1⟩ : GaussianInt)).re : ℚ) ≠ 0 :=
      Int.cast_ne_zero.mpr hre1_int
    have hre2 : ((∏ k ∈ Finset.range (j + 2), (⟨1, (k : ℤ) + 1⟩ : GaussianInt)).re : ℚ) ≠ 0 :=
      Int.cast_ne_zero.mpr hre2_int
    set w := ∏ k ∈ Finset.range (j + 1), (⟨1, (k : ℤ) + 1⟩ : GaussianInt)
    change (OMA.S_mo_250128.x (j + 1) + ((j : ℚ) + 2)) /
        (1 - ((j : ℚ) + 2) * OMA.S_mo_250128.x (j + 1)) =
        ((∏ k ∈ Finset.range ((j + 1) + 1), (⟨1, (k : ℤ) + 1⟩ : GaussianInt)).im : ℚ) /
          ((∏ k ∈ Finset.range ((j + 1) + 1), (⟨1, (k : ℤ) + 1⟩ : GaussianInt)).re : ℚ)
    rw [ih hj1, Finset.prod_range_succ _ (j + 1)]
    have hre_step : (w * (⟨1, ((j + 1 : ℕ) : ℤ) + 1⟩ : GaussianInt)).re =
        w.re - ((j : ℤ) + 2) * w.im := by
      simp [Zsqrtd.re_mul]
      ring
    have him_step : (w * (⟨1, ((j + 1 : ℕ) : ℤ) + 1⟩ : GaussianInt)).im =
        w.im + ((j : ℤ) + 2) * w.re := by
      simp [Zsqrtd.im_mul]
      ring
    have hre2' : ((w.re : ℚ) - ((j : ℚ) + 2) * (w.im : ℚ)) ≠ 0 := by
      have hcast : ((w * (⟨1, ((j + 1 : ℕ) : ℤ) + 1⟩ : GaussianInt)).re : ℚ) =
          (w.re : ℚ) - ((j : ℚ) + 2) * (w.im : ℚ) := by
        rw [hre_step]
        push_cast
        ring
      rwa [Finset.prod_range_succ, hcast] at hre2
    have hden_ne : (1 : ℚ) - ((j : ℚ) + 2) * ((w.im : ℚ) / (w.re : ℚ)) ≠ 0 := by
      intro hzero
      have hmul : (w.re : ℚ) * (1 - ((j : ℚ) + 2) * ((w.im : ℚ) / (w.re : ℚ))) = 0 := by
        rw [hzero, mul_zero]
      have hsimp : (w.re : ℚ) * (1 - ((j : ℚ) + 2) * ((w.im : ℚ) / (w.re : ℚ))) =
          (w.re : ℚ) - ((j : ℚ) + 2) * (w.im : ℚ) := by
        field_simp [hre1]
      exact hre2' (hsimp ▸ hmul)
    rw [hre_step, him_step]
    push_cast
    field_simp [hre1, hre2', hden_ne]

theorem main : H1 → H2 → type_of% @OMA.S_mo_250128.main := by
  intro h1 h2 n hn ⟨m, hm⟩
  have hn1 : 1 ≤ n := le_trans (by decide : 1 ≤ 5) hn
  have hx := x_eq_im_div_re h1 n hn1
  set z := ∏ k ∈ Finset.range n, (⟨1, (k : ℤ) + 1⟩ : GaussianInt)
  have hre_ne : (z.re : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (h1 n hn1)
  have hdiv : (z.im : ℚ) / (z.re : ℚ) = (m : ℚ) := hx.symm.trans hm
  have him_q : (z.im : ℚ) = (m : ℚ) * (z.re : ℚ) := (div_eq_iff hre_ne).mp hdiv
  have him_z : z.im = m * z.re := by exact_mod_cast him_q
  have hdvd : z.re ∣ z.im := ⟨m, by rw [him_z, mul_comm]⟩
  have hnorm : (m ^ 2 + 1) * z.re ^ 2 = ∏ k ∈ Finset.range n, (((k : ℤ) + 1) ^ 2 + 1) := by
    calc (m ^ 2 + 1) * z.re ^ 2
        = z.re ^ 2 + (m * z.re) ^ 2 := by ring
      _ = z.re ^ 2 + z.im ^ 2 := by rw [him_z]
      _ = ∏ k ∈ Finset.range n, (((k : ℤ) + 1) ^ 2 + 1) := gauss_prod_norm_sq n
  exact h2 n hn ⟨hdvd, m, him_z, hnorm⟩

end OMA.R_mo_250128_R1
