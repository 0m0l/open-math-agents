import OMAStatements.S_mo_120916
import Mathlib

private lemma two_mul_le_two_pow (r : ℕ) : 2 * r ≤ 2 ^ r := by
  induction r with
  | zero => decide
  | succ k ih =>
    cases k with
    | zero => decide
    | succ j =>
      have : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by ring
      omega

theorem OMA.solution : type_of% @OMA.S_mo_120916.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r
    refine ⟨two_mul_le_two_pow r, ?_⟩
    constructor
    · intro heq
      by_contra hne
      cases r with
      | zero => norm_num at heq
      | succ k =>
        cases k with
        | zero => exact hne (Or.inl rfl)
        | succ j =>
          cases j with
          | zero => exact hne (Or.inr rfl)
          | succ m =>
            have hlt : ∀ u : ℕ, 2 * (u + 3) < 2 ^ (u + 3) := fun u ↦ by
              induction u with
              | zero => decide
              | succ v ih =>
                have h2p : 2 ^ (v + 1 + 3) = 2 * 2 ^ (v + 3) := by
                  rw [show v + 1 + 3 = (v + 3) + 1 by omega, pow_succ]; ring
                omega
            have hltm : 2 * (m + 3) < 2 ^ (m + 3) := hlt m
            exact absurd heq (ne_of_lt hltm)
    · rintro (rfl | rfl) <;> decide
  · intro n r s B hn hle havg
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hsum : 2 * ∑ i : Fin n, (r i : ℝ) ≤ ∑ i : Fin n, (s i : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hnat : 2 * r i ≤ s i := le_trans (two_mul_le_two_pow (r i)) (hle i)
      exact_mod_cast hnat
    have hdiv : (2 * ∑ i : Fin n, (r i : ℝ)) / (n : ℝ) ≤ (∑ i : Fin n, (s i : ℝ)) / (n : ℝ) :=
      div_le_div_of_nonneg_right hsum hn_pos.le
    rw [mul_div_assoc] at hdiv
    linarith
  · intro r T _ S _ ⟨ι, hι⟩
    let Q := ((Fin r → ℤ) × T) ⧸ (nsmulAddMonoidHom (α := (Fin r → ℤ) × T) 2).range
    let emb : (Fin r → ZMod 2) → Q :=
      fun x ↦ QuotientAddGroup.mk (fun i ↦ ((x i).val : ℤ), (0 : T))
    have hemb_inj : Function.Injective emb := by
      intro x y hxy
      rw [QuotientAddGroup.eq] at hxy
      obtain ⟨⟨w, t⟩, hwt⟩ := hxy
      funext i
      have hi := congrFun (congrArg Prod.fst hwt) i
      simp only [nsmulAddMonoidHom_apply, Prod.smul_fst, Pi.smul_apply, nsmul_eq_mul,
        Prod.fst_add, Prod.fst_neg, Pi.add_apply, Pi.neg_apply] at hi
      have hmod : ((x i).val : ℤ) ≡ ((y i).val : ℤ) [ZMOD 2] := by
        refine Int.modEq_iff_dvd.mpr ⟨w i, ?_⟩
        push_cast at hi; omega
      have hx2 : (x i).val < 2 := (x i).val_lt
      have hy2 : (y i).val < 2 := (y i).val_lt
      have hval : (x i).val = (y i).val := by
        have := Int.modEq_iff_dvd.mp hmod
        obtain ⟨k, hk⟩ := this
        omega
      exact ZMod.val_injective 2 hval
    have hcomp_inj : Function.Injective (ι ∘ emb) := hι.comp hemb_inj
    have hcard := Fintype.card_le_of_injective (ι ∘ emb) hcomp_inj
    simpa [Fintype.card_pi, ZMod.card] using hcard
  · refine ⟨?_, by norm_num, by norm_num⟩
    intro K V _ _ _ _ _ _ _ _
    have h := Module.finrank_mul_finrank ℚ K V
    exact ⟨Module.finrank K V, h.symm⟩
