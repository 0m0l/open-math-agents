import OMAStatements.S_mo_282082

namespace OMA.S_mo_282082.Helper

open Matrix

private def matOfBool : Bool → Bool → Mat
  | false, false => 1
  | true, false => !![0, 1; 1, 0]
  | false, true => !![1, 0; 0, -1]
  | true, true => !![0, -1; 1, 0]

private def rep (g : LorentzPlane) : Mat :=
  matOfBool g.2.1 g.2.2

private lemma rep_continuous : Continuous rep := by
  have hc : Continuous (fun p : Bool × Bool => matOfBool p.1 p.2) :=
    continuous_of_discreteTopology
  exact hc.comp (continuous_snd : Continuous (Prod.snd : LorentzPlane → Bool × Bool))

private lemma rep_det_ne_zero (g : LorentzPlane) : (rep g).det ≠ 0 := by
  rcases g with ⟨t, s, r⟩
  cases s <;> cases r <;> simp [rep, matOfBool, Matrix.det_fin_two]

private lemma rep_mul (g h : LorentzPlane) :
    ∃ c : ℂˣ, rep g * rep h = (c : ℂ) • rep (lorentzMul g h) := by
  rcases g with ⟨t1, s1, r1⟩
  rcases h with ⟨t2, s2, r2⟩
  refine ⟨if r1 && s2 then -1 else 1, ?_⟩
  cases s1 <;> cases r1 <;> cases s2 <;> cases r2 <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [rep, matOfBool, lorentzMul, Matrix.mul_apply, Fin.sum_univ_two]

private lemma rep_irred (W : Submodule ℂ Vec)
    (hW : ∀ g v, v ∈ W → (rep g).mulVec v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨v, hv, hn⟩ : ∃ v ∈ W, v 0 ≠ 0 := by
    obtain ⟨u, hu, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    by_cases h0 : u 0 = 0
    · have h1 : u 1 ≠ 0 := by
        intro h
        apply hne
        funext i
        fin_cases i <;> assumption
      refine ⟨_, hW (0, true, false) u hu, ?_⟩
      change ((!![(0 : ℂ), 1; 1, 0] *ᵥ u) 0) ≠ 0
      simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul, zero_add] using h1
    · exact ⟨u, hu, h0⟩
  have hp : ![v 0, 0] ∈ W := by
    have hs := W.smul_mem (2 : ℂ)⁻¹ (W.add_mem hv (hW (0, false, true) v hv))
    convert hs using 1
    funext i
    fin_cases i <;>
      simp [rep, matOfBool, dotProduct, Fin.sum_univ_two, vecHead, vecTail] <;> ring
  have e0 : ![(1 : ℂ), 0] ∈ W := by
    convert W.smul_mem (v 0)⁻¹ hp using 1
    funext i
    fin_cases i <;> simp [hn]
  have e1 : ![(0 : ℂ), 1] ∈ W := by
    convert hW (0, true, false) ![1, 0] e0 using 1
    funext i
    fin_cases i <;> simp [rep, matOfBool, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [eq_top_iff]
  intro w _
  have hw : w = w 0 • ![(1 : ℂ), 0] + w 1 • ![(0 : ℂ), 1] := by
    funext i
    fin_cases i <;> simp
  rw [hw]
  exact W.add_mem (W.smul_mem _ e0) (W.smul_mem _ e1)

private lemma rep_nonsplit :
    ¬ ∃ c : LorentzPlane → ℂˣ, ∀ g h,
      ((c g : ℂ) • rep g) * ((c h : ℂ) • rep h) =
        (c (lorentzMul g h) : ℂ) • rep (lorentzMul g h) := by
  rintro ⟨c, hc⟩
  let g : LorentzPlane := (0, true, false)
  let h : LorentzPlane := (0, false, true)
  have hcomm : lorentzMul g h = lorentzMul h g := by
    simp [g, h, lorentzMul]
  have h1 := hc g h
  rw [hcomm] at h1
  have heq := h1.trans (hc h g).symm
  have hentry := congr_fun (congr_fun heq 0) 1
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two,
    g, h, rep, matOfBool, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hentry
  have hzero : (2 : ℂ) * ((c g : ℂ) * (c h : ℂ)) = 0 := by
    linear_combination -hentry
  exact mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0)
    (mul_ne_zero (c g).ne_zero (c h).ne_zero) hzero

end OMA.S_mo_282082.Helper

open OMA.S_mo_282082.Helper in
theorem OMA.solution : type_of% @OMA.S_mo_282082.main :=
  ⟨rep, rep_continuous, rep_det_ne_zero, rfl, rep_mul, fun _ => rfl,
    rep_irred, rep_nonsplit⟩
