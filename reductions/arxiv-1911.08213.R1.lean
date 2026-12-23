import OMAStatements.S_arxiv_1911_08213

namespace OMA.R_arxiv_1911_08213_R1

def H1 : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (f g : OMA.S_arxiv_1911_08213.Ambient d → ℂ)
    (p q : FormalMultilinearSeries ℂ (OMA.S_arxiv_1911_08213.Ambient d) ℂ) (n : ℕ),
    2 ≤ n → f 0 = 0 → g 0 = 0 →
    OMA.S_arxiv_1911_08213.ReducedAtOrigin f → OMA.S_arxiv_1911_08213.ReducedAtOrigin g →
    OMA.S_arxiv_1911_08213.HasInitialTerm f p 1 → OMA.S_arxiv_1911_08213.HasInitialTerm g q n →
    OMA.S_arxiv_1911_08213.EmbeddedEquivalent f g →
    Nonempty (ContinuousMap.HomotopyEquiv
      {z : OMA.S_arxiv_1911_08213.Ambient d // p 1 (fun _ => z) = 1}
      {z : OMA.S_arxiv_1911_08213.Ambient d // q n (fun _ => z) = 1})

def H2 : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (f g : OMA.S_arxiv_1911_08213.Ambient d → ℂ)
    (p q : FormalMultilinearSeries ℂ (OMA.S_arxiv_1911_08213.Ambient d) ℂ) (m n : ℕ),
    2 ≤ m → m ≤ n → f 0 = 0 → g 0 = 0 →
    OMA.S_arxiv_1911_08213.ReducedAtOrigin f → OMA.S_arxiv_1911_08213.ReducedAtOrigin g →
    OMA.S_arxiv_1911_08213.HasInitialTerm f p m → OMA.S_arxiv_1911_08213.HasInitialTerm g q n →
    OMA.S_arxiv_1911_08213.EmbeddedEquivalent f g →
    Nonempty (ContinuousMap.HomotopyEquiv
      {z : OMA.S_arxiv_1911_08213.Ambient d // p m (fun _ => z) = 1}
      {z : OMA.S_arxiv_1911_08213.Ambient d // q n (fun _ => z) = 1})

section Helpers

open OMA.S_arxiv_1911_08213

private lemma embeddedEquivalent_symm {d : ℕ} {f g : Ambient d → ℂ}
    (h : EmbeddedEquivalent f g) : EmbeddedEquivalent g f := by
  rcases h with ⟨e, h0s, he0, hiff⟩
  refine ⟨e.symm, ?_, ?_, ?_⟩
  · change 0 ∈ e.target
    rw [← he0]
    exact e.map_source h0s
  · rw [show e.symm 0 = e.symm (e 0) by rw [he0]]
    exact e.left_inv h0s
  · intro w hw
    have hws : e.symm w ∈ e.source := e.map_target hw
    have hr : e (e.symm w) = w := e.right_inv hw
    have h1 := hiff (e.symm w) hws
    rw [hr] at h1
    exact h1.symm

private lemma linear_fiber_smul {d : ℕ}
    (L : ContinuousMultilinearMap ℂ (fun _ : Fin 1 => Ambient d) ℂ)
    (a : ℂ) (u : Ambient d) :
    L (fun _ => a • u) = a * L (fun _ => u) := by
  have h := L.map_smul_univ (fun _ : Fin 1 => a) (fun _ : Fin 1 => u)
  simpa using h

private lemma linear_fiber_add_smul {d : ℕ}
    (L : ContinuousMultilinearMap ℂ (fun _ : Fin 1 => Ambient d) ℂ)
    (a b : ℂ) (u v : Ambient d) :
    L (fun _ => a • u + b • v) = a * L (fun _ => u) + b * L (fun _ => v) := by
  have hupd : (fun _ : Fin 1 => a • u + b • v) =
      Function.update (fun _ : Fin 1 => a • u) 0 (a • u + b • v) := by
    funext i; fin_cases i; simp
  have hu : Function.update (fun _ : Fin 1 => a • u) 0 (a • u) = fun _ => a • u := by
    funext i; fin_cases i; simp
  have hv : Function.update (fun _ : Fin 1 => a • u) 0 (b • v) = fun _ => b • v := by
    funext i; fin_cases i; simp
  rw [hupd, L.map_update_add, hu, hv, linear_fiber_smul, linear_fiber_smul]

private lemma linear_fiber_nonempty {d : ℕ}
    (L : ContinuousMultilinearMap ℂ (fun _ : Fin 1 => Ambient d) ℂ)
    (hne : ∃ z, L (fun _ => z) ≠ 0) :
    Nonempty {z : Ambient d // L (fun _ => z) = 1} := by
  rcases hne with ⟨z0, hz0⟩
  refine ⟨⟨(L (fun _ => z0))⁻¹ • z0, ?_⟩⟩
  rw [linear_fiber_smul, inv_mul_cancel₀ hz0]

private lemma linear_fiber_homotopy_const {d : ℕ}
    (L : ContinuousMultilinearMap ℂ (fun _ : Fin 1 => Ambient d) ℂ)
    (x0 : {z : Ambient d // L (fun _ => z) = 1}) :
    ContinuousMap.Homotopic (ContinuousMap.const _ x0) (ContinuousMap.id _) := by
  refine ⟨{
    toFun := fun tx =>
      ⟨((1 - (tx.1 : ℝ) : ℝ) : ℂ) • x0.1 + ((tx.1 : ℝ) : ℂ) • tx.2.1, by
        rw [linear_fiber_add_smul, x0.2, tx.2.2]
        push_cast
        ring⟩
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      have hc1 : Continuous (fun tx : unitInterval × {z : Ambient d // L (fun _ => z) = 1} =>
          ((1 - (tx.1 : ℝ) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
      have hc2 : Continuous (fun tx : unitInterval × {z : Ambient d // L (fun _ => z) = 1} =>
          ((tx.1 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
      exact (hc1.smul continuous_const).add (hc2.smul (continuous_subtype_val.comp continuous_snd))
    map_zero_left := fun x => by
      apply Subtype.ext
      simp
    map_one_left := fun x => by
      apply Subtype.ext
      simp
  }⟩

private lemma smooth_smooth_homotopyEquiv {d : ℕ}
    {L1 L2 : ContinuousMultilinearMap ℂ (fun _ : Fin 1 => Ambient d) ℂ}
    (h1 : ∃ z, L1 (fun _ => z) ≠ 0) (h2 : ∃ z, L2 (fun _ => z) ≠ 0) :
    Nonempty (ContinuousMap.HomotopyEquiv
      {z : Ambient d // L1 (fun _ => z) = 1}
      {z : Ambient d // L2 (fun _ => z) = 1}) := by
  obtain ⟨x0⟩ := linear_fiber_nonempty L1 h1
  obtain ⟨y0⟩ := linear_fiber_nonempty L2 h2
  exact ⟨{
    toFun := ContinuousMap.const _ y0
    invFun := ContinuousMap.const _ x0
    left_inv := linear_fiber_homotopy_const L1 x0
    right_inv := linear_fiber_homotopy_const L2 y0
  }⟩

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1911_08213.main := by
  intro h1 h2 d hd f g p q m n hf0 hg0 hrf hrg hpm hqn heq
  have hm1 : 1 ≤ m := hpm.1
  have hn1 : 1 ≤ n := hqn.1
  rcases le_or_gt m n with hle | hlt
  · by_cases hm_eq : m = 1
    · subst hm_eq
      by_cases hn_eq : n = 1
      · subst hn_eq
        exact smooth_smooth_homotopyEquiv hpm.2.2.2 hqn.2.2.2
      · exact h1 d hd f g p q n (by omega) hf0 hg0 hrf hrg hpm hqn heq
    · exact h2 d hd f g p q m n (by omega) hle hf0 hg0 hrf hrg hpm hqn heq
  · by_cases hn_eq : n = 1
    · subst hn_eq
      exact (h1 d hd g f q p m (by omega) hg0 hf0 hrg hrf hqn hpm
        (embeddedEquivalent_symm heq)).map ContinuousMap.HomotopyEquiv.symm
    · exact (h2 d hd g f q p n m (by omega) hlt.le hg0 hf0 hrg hrf hqn hpm
        (embeddedEquivalent_symm heq)).map ContinuousMap.HomotopyEquiv.symm

end OMA.R_arxiv_1911_08213_R1
