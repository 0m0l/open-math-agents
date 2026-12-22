import OMAStatements.S_mo_125096
import Mathlib

private lemma weightTwo (a b : ℝ) (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) : |a| + |b-a/2| ≤ 3/2 := by
  rw [abs_of_nonneg ha.1]; cases abs_cases (b-a/2) <;> grind

noncomputable def shear (n : ℕ) : (Fin (n+2) → ℝ) ≃ₗ[ℝ] (Fin (n+2) → ℝ) where
  toFun x i := x i + if i = 1 then x 0 / 2 else 0
  invFun x i := x i - if i = 1 then x 0 / 2 else 0
  left_inv x := by ext i; by_cases h : i = 1 <;> simp [h]
  right_inv x := by ext i; by_cases h : i = 1 <;> simp [h]
  map_add' x y := by ext i; by_cases h : i = 1 <;> simp [h] <;> ring
  map_smul' c x := by ext i; by_cases h : i = 1 <;> simp [h] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_125096.main := by
  intro d hd
  constructor
  · intro h
    obtain ⟨n,rfl⟩ : ∃ n, d = n+2 := ⟨d-2, by omega⟩
    let b := (Pi.basisFun ℝ (Fin (n+2))).map (shear n)
    refine ⟨b, (n : ℝ) + 3/2, by push_cast; linarith, ?_, ?_⟩
    · intro i j
      simp only [b, Module.Basis.map_apply, Pi.basisFun_apply, shear, LinearEquiv.coe_mk, LinearMap.coe_mk]
      by_cases hij : i = j <;> by_cases hj : j = 1 <;> by_cases hi : i = 0 <;> simp [Pi.single_apply, hij, hj, hi]
      by_contra h_c; push_neg at h_c
      · linarith
      · grind
      · grind
    · intro v hv
      have hc (i) : b.repr v i = v i - if i = 1 then v 0 / 2 else 0 := by
        simp [b, Module.Basis.map_repr, shear]
      simp_rw [hc]
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.zero_ne_one, if_false, sub_zero, Fin.succ_zero_eq_one, if_true]
      have ht : (∑ i : Fin n, |v i.succ.succ - (if i.succ.succ = 1 then v 0 / 2 else 0)|) ≤ (n : ℝ) := by
        calc
          _ ≤ ∑ _i : Fin n, (1 : ℝ) := by
            apply Finset.sum_le_sum; intro i _
            have hi : i.succ.succ ≠ (1 : Fin (n+2)) := by
              intro he
              have hh := congrArg Fin.val he
              simp at hh
            simpa [hi, abs_of_nonneg (hv _).1] using (hv i.succ.succ).2
          _ = _ := by simp
      linarith [weightTwo _ _ (hv 0) (hv 1)]
  · rintro ⟨b,w,hw,hb,hv⟩
    by_contra hn
    have : d = 1 := by omega
    subst d
    let v : Fin 1 → ℝ := fun _ => 1
    have H := hv v (by simp [v])
    have K := congrFun (b.sum_repr v) 0
    simp only [Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul] at K H
    have M := abs_mul (b.repr v 0) (b 0 0)
    change b.repr v 0 * b 0 0 = 1 at K
    rw [K, abs_one, abs_of_nonneg (hb 0 0).1] at M
    have T := mul_le_mul_of_nonneg_left (hb 0 0).2 (abs_nonneg (b.repr v 0))
    norm_num at hw
    linarith
