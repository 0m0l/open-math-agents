import OMAStatements.S_mse_2993076
import Mathlib

open OMA.S_mse_2993076
open Set

namespace OMA.P_mse_2993076

lemma rates : thinRate = alpha ∧ fatRate = 1 - alpha := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have hp := Real.sqrt_nonneg 5
  have h0 : Real.sqrt 5 ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
  have ht : thinProjection = (Real.sqrt 5 - 1) / 4 := by
    unfold thinProjection
    rw [Real.cos_two_mul, Real.cos_pi_div_five]
    nlinarith
  have hf : fatProjection = (1 + Real.sqrt 5) / 4 := by
    unfold fatProjection
    rw [Real.cos_pi_sub, Real.cos_pi_div_five, neg_neg]
  unfold thinRate fatRate alpha
  rw [ht, hf]
  rw [show (Real.sqrt 5 - 1) / 4 + (1 + Real.sqrt 5) / 4 = Real.sqrt 5 / 2 by ring]
  constructor <;> apply (div_eq_iff (by positivity : Real.sqrt 5 / 2 ≠ 0)).2 <;> nlinarith

lemma alpha_bounds : 0 < alpha ∧ alpha < 1 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have hp := Real.sqrt_nonneg 5
  unfold alpha
  constructor <;> nlinarith

lemma alpha_irr : Irrational alpha := by
  have h : Irrational (Real.sqrt 5) := by norm_num
  simpa [alpha] using (h.ratCast_sub (5:ℚ)).div_ratCast (q := 10) (by norm_num)

lemma strict_floor (g : ℚ) (hg : 0 < g) (hg' : g < 1) (m : ℤ) :
    (⌊alpha * m + (g:ℝ)⌋ : ℝ) < alpha * m + g := by
  apply Int.floor_lt_self_iff.mpr
  rintro ⟨k, hk⟩
  by_cases h : m = 0
  · subst m
    have h1 : (0:ℝ) < (g:ℝ) := by exact_mod_cast hg
    have h2 : (g:ℝ) < 1 := by exact_mod_cast hg'
    simp at hk
    have h3 : 0 < k := by exact_mod_cast (show (0:ℝ) < k by linarith)
    have h4 : k < 1 := by exact_mod_cast (show (k:ℝ) < 1 by linarith)
    omega
  · exact ((alpha_irr.mul_intCast h).add_ratCast g).ne_int k hk.symm

lemma cross_floor (r p : ℝ) (m : ℤ) (hr : 0 < r) (hr' : r < 1)
    (hu : (⌊r * ((m:ℝ)+1) + p⌋ : ℝ) < r * ((m:ℝ)+1) + p) :
    crosses r p m ↔ ⌊r * ((m:ℝ)+1) + p⌋ - ⌊r * m + p⌋ = 1 := by
  have hle := Int.floor_le (r * m + p)
  have hlt := Int.lt_floor_add_one (r * m + p)
  have hle' := Int.floor_le (r * ((m:ℝ)+1) + p)
  have hlt' := Int.lt_floor_add_one (r * ((m:ℝ)+1) + p)
  constructor
  · rintro ⟨t, ht, ht', k, hk⟩
    have h1 : r * (m:ℝ) + p < (k:ℝ) := by nlinarith
    have h2 : (k:ℝ) < r * ((m:ℝ)+1) + p := by nlinarith
    have h3 : ⌊r * (m:ℝ) + p⌋ < k := by exact_mod_cast hle.trans_lt h1
    have h4 : k ≤ ⌊r * ((m:ℝ)+1) + p⌋ := Int.le_floor.mpr h2.le
    have h5 : ⌊r * ((m:ℝ)+1) + p⌋ < ⌊r * m + p⌋ + 2 := by
      exact_mod_cast (show (⌊r * ((m:ℝ)+1) + p⌋:ℝ) < (⌊r * m + p⌋:ℝ) + 2 by nlinarith)
    omega
  · intro h
    let k := ⌊r * ((m:ℝ)+1) + p⌋
    have hk : k = ⌊r * m + p⌋ + 1 := by dsimp [k]; omega
    have hk' : (r * (m:ℝ) + p) < k := by rw [hk, Int.cast_add, Int.cast_one]; exact hlt
    refine ⟨((k:ℝ)-p)/r, ?_, ?_, k, ?_⟩
    · apply (lt_div_iff₀ hr).2; nlinarith
    · apply (div_lt_iff₀ hr).2; dsimp [k]; nlinarith
    · field_simp; ring

lemma fat_floor (g : ℚ) (hg : 0 < g) (hg' : g < 1) (m : ℤ) :
    ⌊(1-alpha) * (m:ℝ) - (g:ℝ)⌋ = m - ⌊alpha * m + (g:ℝ)⌋ - 1 := by
  have h := strict_floor g hg hg' m
  have h' := Int.lt_floor_add_one (alpha * (m:ℝ) + (g:ℝ))
  apply Int.floor_eq_iff.mpr
  push_cast
  constructor <;> nlinarith

lemma fat_strict (g : ℚ) (hg : 0 < g) (hg' : g < 1) (m : ℤ) :
    (⌊(1-alpha) * (m:ℝ) - (g:ℝ)⌋ : ℝ) < (1-alpha) * m - (g:ℝ) := by
  rw [fat_floor g hg hg' m]
  push_cast
  have h := Int.lt_floor_add_one (alpha * (m:ℝ) + (g:ℝ))
  nlinarith

lemma match_floors (g : ℚ) (hg : 0 < g) (hg' : g < 1) (m : ℤ) (l : ℕ) :
    ∃ n : ℕ, ∃ z : ℤ, ∀ i : ℕ, i ≤ l →
      ⌊alpha * (n + i + 1 : ℕ)⌋ = ⌊alpha * (m + i : ℤ) + (g:ℝ)⌋ + z := by
  let x (i : ℕ) : ℝ := alpha * (m + i : ℤ) + (g:ℝ)
  let U : Set ℝ := ⋂ i : Fin (l+1),
    (fun y : ℝ => y + alpha * ((i:ℕ)+1)) ⁻¹' Ioo (⌊x i⌋ : ℝ) ((⌊x i⌋ : ℝ)+1)
  have ho : IsOpen U := by
    apply isOpen_iInter_of_finite
    intro i
    exact isOpen_Ioo.preimage (by fun_prop)
  have hn : U.Nonempty := by
    refine ⟨alpha * (m:ℝ)+(g:ℝ)-alpha, ?_⟩
    apply mem_iInter.mpr
    intro i
    have he : alpha * (m:ℝ)+(g:ℝ)-alpha + alpha * ((i:ℕ)+1) = x i := by
      dsimp [x]; push_cast; ring
    change (alpha * (m:ℝ)+(g:ℝ)-alpha + alpha * ((i:ℕ)+1)) ∈ Ioo _ _
    rw [he]
    exact ⟨strict_floor g hg hg' _, Int.lt_floor_add_one _⟩
  letI : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩
  have hd : DenseRange (fun n : ℤ => n • (alpha : AddCircle (1:ℝ))) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using alpha_irr)
  have hd' := denseRange_zsmul_iff_nsmul.mp hd
  let V : Set (AddCircle (1:ℝ)) := (fun y : ℝ => (y : AddCircle (1:ℝ))) '' U
  have hV : IsOpen V := QuotientAddGroup.isOpenMap_coe _ ho
  obtain ⟨n, y, hy, hey⟩ := hd'.exists_mem_open hV (hn.image _)
  have heq : (( (n:ℝ)*alpha - y : ℝ) : AddCircle (1:ℝ)) = 0 := by
    rw [AddCircle.coe_sub, sub_eq_zero, ← nsmul_eq_mul, AddCircle.coe_nsmul]
    exact hey.symm
  obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff _).mp heq
  simp [zsmul_eq_mul] at hz
  refine ⟨n, z, fun i hi => ?_⟩
  have hmem := mem_iInter.mp hy (⟨i, by omega⟩ : Fin (l+1))
  have hfloor : ⌊y + alpha * (i+1:ℕ)⌋ = ⌊x i⌋ := by
    apply Int.floor_eq_iff.mpr
    push_cast
    exact ⟨hmem.1.le, hmem.2⟩
  have he : alpha * (n+i+1:ℕ) = (y + alpha * (i+1:ℕ)) + z := by
    push_cast
    nlinarith
  rw [he, Int.floor_add_intCast, hfloor]

end OMA.P_mse_2993076

open OMA.P_mse_2993076

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mse_2993076.main := by
  intro g hg hg' m l
  obtain ⟨n, z, hn⟩ := match_floors g hg hg' m l
  refine ⟨n, fun i hi => ?_⟩
  have h0 := hn i (by omega)
  have h1 := hn (i+1) (by omega)
  have h2 : (m + (i+1:ℕ):ℤ) = m + i + 1 := by push_cast; ring
  rw [h2] at h1
  have h3 : n + (i+1) + 1 = n + i + 2 := by omega
  rw [h3] at h1
  have hab : fibonacciDigit (n+i) =
      ⌊alpha * ((m+i:ℤ)+1:ℤ) + (g:ℝ)⌋ - ⌊alpha * (m+i:ℤ) + (g:ℝ)⌋ := by
    unfold fibonacciDigit
    push_cast at h1 h0 ⊢
    rw [h1, h0]
    omega
  have ht := strict_floor g hg hg' (m+i+1)
  have hf := fat_strict g hg hg' (m+i+1)
  rw [rates.1, rates.2]
  have ht' : (⌊alpha * ((↑(m+i:ℤ):ℝ)+1) + (g:ℝ)⌋:ℝ) <
      alpha * ((↑(m+i:ℤ):ℝ)+1) + (g:ℝ) := by
    push_cast at ht ⊢
    exact ht
  have hf' : (⌊(1-alpha) * ((↑(m+i:ℤ):ℝ)+1) + -(g:ℝ)⌋:ℝ) <
      (1-alpha) * ((↑(m+i:ℤ):ℝ)+1) + -(g:ℝ) := by
    push_cast at hf ⊢
    simpa only [sub_eq_add_neg] using hf
  rw [cross_floor _ _ _ alpha_bounds.1 alpha_bounds.2 ht',
    cross_floor _ _ _ (by linarith [alpha_bounds.2]) (by linarith [alpha_bounds.1]) hf']
  push_cast at hab ⊢
  constructor
  · omega
  · have hh := fat_floor g hg hg' (m+i)
    have hh' := fat_floor g hg hg' (m+i+1)
    push_cast at hh hh'
    simp only [sub_eq_add_neg] at hh hh' ⊢
    rw [hh, hh']
    omega
