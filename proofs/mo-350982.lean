import OMAStatements.S_mo_350982
import Mathlib

open OMA.S_mo_350982

theorem OMA.solution : type_of% @OMA.S_mo_350982.main := by
  have hreal : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
      Module.finrank ℝ V = 2 * Module.finrank ℂ V := fun V _ _ _ => by
    have h := Module.finrank_mul_finrank ℝ ℂ V
    rw [Complex.finrank_real_complex] at h
    exact h.symm
  refine ⟨hreal, ?_, ?_, ?_, ?_⟩
  · intro T0 T1 _ _ _ _ _ _
    have h0 := hreal T0
    have h1 := hreal T1
    refine ⟨by unfold vdim2; omega, ⟨vdim2 (Module.finrank ℂ T0) (Module.finrank ℂ T1), by unfold vdim2; omega⟩⟩
  · intro V _ _ _ σ hinv hconj
    let minusSub : Submodule ℝ V :=
      { carrier := {v | σ v = -v}
        add_mem' := fun {a b} ha hb => by change σ (a + b) = -(a + b); rw [map_add, ha, hb]; abel
        zero_mem' := by simp
        smul_mem' := fun c {a} ha => by change σ (c • a) = -(c • a); rw [map_smul, ha, smul_neg] }
    have hcompl : IsCompl (fixedSub σ) minusSub := by
      constructor
      · rw [Submodule.disjoint_def]
        intro v hv1 hv2
        have h1 : σ v = v := hv1
        have h2 : σ v = -v := hv2
        have h2v : (2 : ℝ) • v = 0 := by
          have : v + v = 0 :=
            (congrArg (· + v) (h1.symm.trans h2)).trans (neg_add_cancel v)
          rw [two_smul]; exact this
        exact (smul_eq_zero.mp h2v).resolve_left (by norm_num)
      · rw [codisjoint_iff, eq_top_iff]
        intro v _
        have hsplit : v = ((2 : ℝ)⁻¹ • (v + σ v)) + ((2 : ℝ)⁻¹ • (v - σ v)) := by
          rw [← smul_add, show (v + σ v) + (v - σ v) = (2 : ℝ) • v by rw [two_smul]; abel,
            smul_smul]; norm_num
        rw [hsplit]
        refine Submodule.add_mem_sup ?_ ?_
        · change σ ((2 : ℝ)⁻¹ • (v + σ v)) = (2 : ℝ)⁻¹ • (v + σ v)
          rw [map_smul, map_add, hinv v, add_comm]
        · change σ ((2 : ℝ)⁻¹ • (v - σ v)) = -((2 : ℝ)⁻¹ • (v - σ v))
          rw [map_smul, map_sub, hinv v, ← smul_neg, neg_sub]
    have hmulI : fixedSub σ ≃ₗ[ℝ] minusSub :=
      { toFun := fun v => ⟨Complex.I • v.1, by
          change σ (Complex.I • v.1) = -(Complex.I • v.1)
          rw [hconj Complex.I v.1, Complex.conj_I, show σ v.1 = v.1 from v.2, neg_smul]⟩
        invFun := fun w => ⟨(-Complex.I) • w.1, by
          change σ ((-Complex.I) • w.1) = (-Complex.I) • w.1
          rw [hconj (-Complex.I) w.1, map_neg, Complex.conj_I, neg_neg,
            show σ w.1 = -w.1 from w.2, smul_neg, neg_smul]⟩
        map_add' := fun a b => Subtype.ext (smul_add Complex.I a.1 b.1)
        map_smul' := fun r a => Subtype.ext (by
          change Complex.I • ((r : ℝ) • a.1) = (r : ℝ) • (Complex.I • a.1)
          rw [smul_comm])
        left_inv := fun a => Subtype.ext (by
          change (-Complex.I) • (Complex.I • a.1) = a.1
          rw [smul_smul]; simp [Complex.I_mul_I])
        right_inv := fun w => Subtype.ext (by
          change Complex.I • ((-Complex.I) • w.1) = w.1
          rw [smul_smul]; simp [Complex.I_mul_I]) }
    have hsum : Module.finrank ℝ (fixedSub σ) + Module.finrank ℝ minusSub = Module.finrank ℝ V := by
      have := Submodule.finrank_sup_add_finrank_inf_eq (fixedSub σ) minusSub
      rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero] at this
      exact this.symm
    have h2 : 2 * Module.finrank ℝ (fixedSub σ) = Module.finrank ℝ V := by
      rw [← hmulI.finrank_eq] at hsum; omega
    have hC := hreal V
    exact ⟨h2, by omega⟩
  · intro t e ⟨m, hm⟩
    have hdiv : e / 2 = m := by omega
    rw [hdiv]
    refine ⟨by omega, ?_⟩
    rintro ⟨rfl, he0⟩
    have hm0 : m = 0 := by omega
    rw [hm0]; exact ⟨by norm_num, ⟨0, by norm_num⟩⟩
  · intro d k; omega
