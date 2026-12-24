import OMAReductions.R_mo_266016_R1
import Mathlib

/-!
The case `n = 2`. Write `L = log₂ p > 0`. A generator `(log₂ [G : G_α])_α` for subspaces
`W₀, W₁` of `𝔽_p^d` equals `L` times `(codim W₀, codim W₁, codim (W₀ ⊓ W₁))`, and
`codim W_i ≤ codim (W₀ ⊓ W₁) ≤ codim W₀ + codim W₁` (dimension formula), so every generator, and
hence the cone, lies in `{x_a ≤ x_c, x_b ≤ x_c, x_c ≤ x_a + x_b}`. Conversely this cone is spanned
by `(1,0,1)`, `(0,1,1)`, `(1,1,1)`: `x = (x_c - x_b)(1,0,1) + (x_c - x_a)(0,1,1)
+ (x_a + x_b - x_c)(1,1,1)` with nonnegative coefficients, and these rays times `L` are the
generators of `𝔽_p^1` with `(W₀, W₁) = (0, 𝔽_p)`, `(𝔽_p, 0)`, `(0, 0)`.
-/

open OMA.S_mo_266016
open scoped NNReal

section
variable (p : ℕ) [Fact p.Prime]

theorem mo266016_inf_univ {d : ℕ} (W : Fin 2 → Submodule (ZMod p) (Fin d → ZMod p)) :
    (⨅ i ∈ (Finset.univ : Finset (Fin 2)), W i) = W 0 ⊓ W 1 := by
  apply le_antisymm
  · exact le_inf (biInf_le _ (Finset.mem_univ 0)) (biInf_le _ (Finset.mem_univ 1))
  · refine le_iInf₂ fun i _ => ?_
    fin_cases i
    · exact inf_le_left
    · exact inf_le_right

theorem mo266016_inf_single {d : ℕ} (W : Fin 2 → Submodule (ZMod p) (Fin d → ZMod p)) (j : Fin 2) :
    (⨅ i ∈ ({j} : Finset (Fin 2)), W i) = W j := by
  simp

omit [Fact p.Prime] in
theorem mo266016_logb (k : ℕ) : Real.logb 2 ((p : ℝ) ^ k) = (k : ℝ) * Real.logb 2 p := by
  rw [Real.logb_pow]

theorem mo266016_L_pos : 0 < Real.logb 2 (p : ℝ) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  exact Real.logb_pos (by norm_num) hp

end

theorem mo266016_H1 : ∀ (p : ℕ) [Fact p.Prime],
    let a : Idx 2 := ⟨{0}, by simp⟩
    let b : Idx 2 := ⟨{1}, by simp⟩
    let c : Idx 2 := ⟨Finset.univ, Finset.univ_nonempty⟩
    gamma p 2 = {x | x a ≤ x c ∧ x b ≤ x c ∧ x c ≤ x a + x b} := by
  intro p _ a b c
  set L := Real.logb 2 (p : ℝ) with hL
  have hLpos : 0 < L := mo266016_L_pos p
  -- values of a generator at a, b, c
  have hval : ∀ (d : ℕ) (W : Fin 2 → Submodule (ZMod p) (Fin d → ZMod p)),
      indexVector p 2 d W a = ((d - Module.finrank (ZMod p) (W 0) : ℕ) : ℝ) * L ∧
      indexVector p 2 d W b = ((d - Module.finrank (ZMod p) (W 1) : ℕ) : ℝ) * L ∧
      indexVector p 2 d W c = ((d - Module.finrank (ZMod p) ↥(W 0 ⊓ W 1) : ℕ) : ℝ) * L := by
    intro d W
    refine ⟨?_, ?_, ?_⟩
    · show Real.logb 2 _ = _
      rw [mo266016_inf_single p W 0, mo266016_logb]
    · show Real.logb 2 _ = _
      rw [mo266016_inf_single p W 1, mo266016_logb]
    · show Real.logb 2 _ = _
      rw [mo266016_inf_univ p W, mo266016_logb]
  -- the polyhedral cone as an ℝ≥0-submodule
  let P : Submodule ℝ≥0 (Idx 2 → ℝ) :=
    { carrier := {x | x a ≤ x c ∧ x b ≤ x c ∧ x c ≤ x a + x b}
      add_mem' := by
        intro x y hx hy
        simp only [Set.mem_ofPred_eq, Pi.add_apply] at hx hy ⊢
        refine ⟨by linarith [hx.1, hy.1], by linarith [hx.2.1, hy.2.1],
          by linarith [hx.2.2, hy.2.2]⟩
      zero_mem' := by simp
      smul_mem' := by
        intro r x hx
        simp only [Set.mem_ofPred_eq, Pi.smul_apply, NNReal.smul_def, smul_eq_mul] at hx ⊢
        have hr : (0 : ℝ) ≤ r := r.2
        refine ⟨mul_le_mul_of_nonneg_left hx.1 hr, mul_le_mul_of_nonneg_left hx.2.1 hr, ?_⟩
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left hx.2.2 hr }
  apply Set.Subset.antisymm
  · -- every generator lies in the cone
    show ((Submodule.span ℝ≥0 _ : Submodule ℝ≥0 (Idx 2 → ℝ)) : Set (Idx 2 → ℝ)) ⊆ (P : Set _)
    apply Submodule.span_le.mpr
    rintro x ⟨d, W, rfl⟩
    obtain ⟨ha, hb, hc⟩ := hval d W
    show indexVector p 2 d W a ≤ indexVector p 2 d W c ∧ indexVector p 2 d W b ≤
      indexVector p 2 d W c ∧ indexVector p 2 d W c ≤ indexVector p 2 d W a + indexVector p 2 d W b
    rw [ha, hb, hc]
    have h0 := Submodule.finrank_mono (inf_le_left : W 0 ⊓ W 1 ≤ W 0)
    have h1 := Submodule.finrank_mono (inf_le_right : W 0 ⊓ W 1 ≤ W 1)
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (W 0) (W 1)
    have hd : Module.finrank (ZMod p) (Fin d → ZMod p) = d := Module.finrank_fin_fun (ZMod p)
    have hs := Submodule.finrank_le (W 0 ⊔ W 1)
    have hw0 := Submodule.finrank_le (W 0)
    have hw1 := Submodule.finrank_le (W 1)
    rw [hd] at hs hw0 hw1
    have n1 : d - Module.finrank (ZMod p) (W 0) ≤ d - Module.finrank (ZMod p) ↥(W 0 ⊓ W 1) := by
      omega
    have n2 : d - Module.finrank (ZMod p) (W 1) ≤ d - Module.finrank (ZMod p) ↥(W 0 ⊓ W 1) := by
      omega
    have n3 : d - Module.finrank (ZMod p) ↥(W 0 ⊓ W 1) ≤
        (d - Module.finrank (ZMod p) (W 0)) + (d - Module.finrank (ZMod p) (W 1)) := by
      omega
    refine ⟨?_, ?_, ?_⟩
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast n1) hLpos.le
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast n2) hLpos.le
    · rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast n3) hLpos.le
  · -- the cone is spanned by three realised rays
    intro x hx
    obtain ⟨hac, hbc, hcab⟩ := hx
    -- the three generators, all with d = 1
    let W1 : Fin 2 → Submodule (ZMod p) (Fin 1 → ZMod p) := ![⊥, ⊤]
    let W2 : Fin 2 → Submodule (ZMod p) (Fin 1 → ZMod p) := ![⊤, ⊥]
    let W3 : Fin 2 → Submodule (ZMod p) (Fin 1 → ZMod p) := ![⊥, ⊥]
    have hone : Module.finrank (ZMod p) (Fin 1 → ZMod p) = 1 := Module.finrank_fin_fun (ZMod p)
    have z10 : Module.finrank (ZMod p) ↥(W1 0) = 0 := Submodule.finrank_eq_zero.mpr rfl
    have z11 : Module.finrank (ZMod p) ↥(W1 1) = 1 :=
      (finrank_top (ZMod p) (Fin 1 → ZMod p)).trans hone
    have z1i : Module.finrank (ZMod p) ↥(W1 0 ⊓ W1 1) = 0 :=
      Submodule.finrank_eq_zero.mpr (by simp [W1])
    have z20 : Module.finrank (ZMod p) ↥(W2 0) = 1 :=
      (finrank_top (ZMod p) (Fin 1 → ZMod p)).trans hone
    have z21 : Module.finrank (ZMod p) ↥(W2 1) = 0 := Submodule.finrank_eq_zero.mpr rfl
    have z2i : Module.finrank (ZMod p) ↥(W2 0 ⊓ W2 1) = 0 :=
      Submodule.finrank_eq_zero.mpr (by simp [W2])
    have z30 : Module.finrank (ZMod p) ↥(W3 0) = 0 := Submodule.finrank_eq_zero.mpr rfl
    have z31 : Module.finrank (ZMod p) ↥(W3 1) = 0 := Submodule.finrank_eq_zero.mpr rfl
    have z3i : Module.finrank (ZMod p) ↥(W3 0 ⊓ W3 1) = 0 :=
      Submodule.finrank_eq_zero.mpr (by simp [W3])
    have e1a : indexVector p 2 1 W1 a = L := by rw [(hval 1 W1).1, z10]; norm_num
    have e1b : indexVector p 2 1 W1 b = 0 := by rw [(hval 1 W1).2.1, z11]; norm_num
    have e1c : indexVector p 2 1 W1 c = L := by rw [(hval 1 W1).2.2, z1i]; norm_num
    have e2a : indexVector p 2 1 W2 a = 0 := by rw [(hval 1 W2).1, z20]; norm_num
    have e2b : indexVector p 2 1 W2 b = L := by rw [(hval 1 W2).2.1, z21]; norm_num
    have e2c : indexVector p 2 1 W2 c = L := by rw [(hval 1 W2).2.2, z2i]; norm_num
    have e3a : indexVector p 2 1 W3 a = L := by rw [(hval 1 W3).1, z30]; norm_num
    have e3b : indexVector p 2 1 W3 b = L := by rw [(hval 1 W3).2.1, z31]; norm_num
    have e3c : indexVector p 2 1 W3 c = L := by rw [(hval 1 W3).2.2, z3i]; norm_num
    have hL0 : L ≠ 0 := hLpos.ne'
    -- coefficients
    have l1 : 0 ≤ (x c - x b) / L := div_nonneg (by linarith) hLpos.le
    have l2 : 0 ≤ (x c - x a) / L := div_nonneg (by linarith) hLpos.le
    have l3 : 0 ≤ (x a + x b - x c) / L := div_nonneg (by linarith) hLpos.le
    have hmem : ∀ (W : Fin 2 → Submodule (ZMod p) (Fin 1 → ZMod p)),
        indexVector p 2 1 W ∈ (Submodule.span ℝ≥0 {x : Idx 2 → ℝ | ∃ (d : ℕ)
          (W : Fin 2 → Submodule (ZMod p) (Fin d → ZMod p)), x = indexVector p 2 d W}) :=
      fun W => Submodule.subset_span ⟨1, W, rfl⟩
    have hx_eq : x = (⟨_, l1⟩ : ℝ≥0) • indexVector p 2 1 W1 + (⟨_, l2⟩ : ℝ≥0) • indexVector p 2 1 W2 +
        (⟨_, l3⟩ : ℝ≥0) • indexVector p 2 1 W3 := by
      funext α
      obtain ⟨s, hs⟩ := α
      have hcases : s = {0} ∨ s = {1} ∨ s = Finset.univ := by
        have : s ∈ (Finset.univ : Finset (Finset (Fin 2))).filter (fun t => t.Nonempty) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
        have hlist : (Finset.univ : Finset (Finset (Fin 2))).filter (fun t => t.Nonempty) =
            {{0}, {1}, Finset.univ} := by decide
        rw [hlist] at this
        simpa using this
      simp only [Pi.add_apply, Pi.smul_apply]
      rcases hcases with rfl | rfl | rfl
      · change x a = (x c - x b) / L * indexVector p 2 1 W1 a +
          (x c - x a) / L * indexVector p 2 1 W2 a + (x a + x b - x c) / L * indexVector p 2 1 W3 a
        rw [e1a, e2a, e3a]
        field_simp
        ring
      · change x b = (x c - x b) / L * indexVector p 2 1 W1 b +
          (x c - x a) / L * indexVector p 2 1 W2 b + (x a + x b - x c) / L * indexVector p 2 1 W3 b
        rw [e1b, e2b, e3b]
        field_simp
        ring
      · change x c = (x c - x b) / L * indexVector p 2 1 W1 c +
          (x c - x a) / L * indexVector p 2 1 W2 c + (x a + x b - x c) / L * indexVector p 2 1 W3 c
        rw [e1c, e2c, e3c]
        field_simp
        ring
    rw [hx_eq]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (hmem W1))
      (Submodule.smul_mem _ _ (hmem W2))) (Submodule.smul_mem _ _ (hmem W3))

theorem OMA.solution : OMA.R_mo_266016_R1.H1 := mo266016_H1
