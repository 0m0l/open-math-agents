import OMAStatements.S_mo_482736
import Mathlib

namespace OMA.S_mo_482736.Proof

open OMA.S_mo_482736

lemma pisot_iff (a b : ℤ) : IsPisot2 a b ↔ (1 + a + b < 0 ∧ 0 < 1 - a + b) := by
  constructor
  · rintro ⟨x₁, x₂, h1, h2, hf⟩
    have e1 := hf 1
    have em := hf (-1)
    have hx2 : x₂ = ((-a - x₁ : ℝ) : ℂ) := by
      push_cast
      linear_combination (1 / 2 : ℂ) * (e1 - em)
    set y : ℝ := -a - x₁ with hy_def
    have hy : |y| < 1 := by
      rw [hx2, Complex.norm_real, Real.norm_eq_abs] at h2
      exact h2
    rw [hx2] at e1 em
    have e1' := congrArg Complex.re e1
    have em' := congrArg Complex.re em
    simp at e1' em'
    have hy1 := abs_lt.1 hy
    constructor
    · have : (1 : ℝ) + a + b < 0 := by nlinarith
      exact_mod_cast this
    · have : (0 : ℝ) < 1 - a + b := by nlinarith
      exact_mod_cast this
  · rintro ⟨h1, h2⟩
    have h1' : (1 : ℝ) + a + b < 0 := by exact_mod_cast h1
    have h2' : (0 : ℝ) < 1 - a + b := by exact_mod_cast h2
    have hD1 : (2 + (a : ℝ)) ^ 2 < (a : ℝ) ^ 2 - 4 * b := by nlinarith
    have hD2 : (a : ℝ) ^ 2 - 4 * b < (2 - (a : ℝ)) ^ 2 := by nlinarith
    have hDpos : 0 < (a : ℝ) ^ 2 - 4 * b := lt_of_le_of_lt (sq_nonneg _) hD1
    set s := Real.sqrt ((a : ℝ) ^ 2 - 4 * b) with hs_def
    have hs : s ^ 2 = (a : ℝ) ^ 2 - 4 * b := Real.sq_sqrt hDpos.le
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have ha2 : 2 + (a : ℝ) < s := by nlinarith
    have ha3 : -(2 + (a : ℝ)) < s := by nlinarith
    have ha4 : s < 2 - (a : ℝ) := by nlinarith
    refine ⟨(-a + s) / 2, (((-a - s) / 2 : ℝ) : ℂ), by linarith, ?_, ?_⟩
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith
    · intro z
      have hsC : ((s : ℂ)) ^ 2 = (a : ℂ) ^ 2 - 4 * b := by exact_mod_cast hs
      push_cast
      linear_combination (1 / 4 : ℂ) * hsC

/-- The Pisot pairs with `|a|, |b| < M`, listed by `a = -(k + 1)`. -/
noncomputable def T (M : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.range (M - 1)).biUnion fun k =>
    (Finset.Icc (-((k : ℤ) + 1)) ((k : ℤ) - 1)).image fun b => (-((k : ℤ) + 1), b)

lemma card_T (M : ℕ) : (T M).card = (M - 1) ^ 2 := by
  rw [T, Finset.card_biUnion]
  · have h : ∀ k ∈ Finset.range (M - 1),
        ((Finset.Icc (-((k : ℤ) + 1)) ((k : ℤ) - 1)).image
          fun b => (-((k : ℤ) + 1), b)).card = 2 * k + 1 := by
      intro k _
      rw [Finset.card_image_of_injective _ (fun x y h => (Prod.ext_iff.1 h).2), Int.card_Icc]
      omega
    rw [Finset.sum_congr rfl h]
    generalize M - 1 = m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  · intro k _ l _ hkl
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp hq
    simp only [Finset.mem_image] at hp hq
    obtain ⟨b, -, rfl⟩ := hp
    obtain ⟨c, -, hc⟩ := hq
    have := (Prod.ext_iff.1 hc).1
    simp only at this
    omega

lemma set_eq (M : ℕ) :
    {p : ℤ × ℤ | |p.1| < (M : ℤ) ∧ |p.2| < (M : ℤ) ∧ IsPisot2 p.1 p.2} = ↑(T M) := by
  ext ⟨a, b⟩
  simp only [Set.mem_ofPred_eq, pisot_iff, T, Finset.coe_biUnion, Finset.coe_image,
    Set.mem_iUnion, Set.mem_image, Finset.mem_coe, Finset.mem_range, Finset.mem_Icc,
    Prod.mk.injEq, abs_lt]
  constructor
  · rintro ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩, h1, h2⟩
    refine ⟨(-a - 1).toNat, by omega, b, ⟨by omega, by omega⟩, by omega, rfl⟩
  · rintro ⟨k, hk, c, ⟨hc1, hc2⟩, h1, rfl⟩
    omega

end OMA.S_mo_482736.Proof

open OMA.S_mo_482736 OMA.S_mo_482736.Proof Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_482736.main := by
  have hcount : ∀ M : ℕ,
      (Set.ncard {p : ℤ × ℤ | |p.1| < (M : ℤ) ∧ |p.2| < (M : ℤ) ∧ IsPisot2 p.1 p.2} : ℝ) =
        ((M - 1 : ℕ) : ℝ) ^ 2 := by
    intro M
    rw [set_eq, Set.ncard_coe_finset, card_T]
    push_cast
    ring
  have h : Tendsto (fun M : ℕ => (M : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have key : Tendsto (fun M : ℕ => (1 - (M : ℝ)⁻¹) ^ 2 / (2 - (M : ℝ)⁻¹) ^ 2) atTop
      (𝓝 ((1 - 0) ^ 2 / (2 - 0) ^ 2)) :=
    ((tendsto_const_nhds.sub h).pow 2).div ((tendsto_const_nhds.sub h).pow 2) (by norm_num)
  norm_num at key
  refine key.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with M hM
  rw [hcount]
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h0 : (M : ℝ) ≠ 0 := by positivity
  have h1 : 2 * (M : ℝ) - 1 ≠ 0 := by linarith
  rw [Nat.cast_sub hM]
  push_cast
  field_simp
