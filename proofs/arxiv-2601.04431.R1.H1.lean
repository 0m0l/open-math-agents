import OMAReductions.R_arxiv_2601_04431_R1

-- Proof of H1 of arxiv-2601.04431.R1: predual descent to every MASA under separately
-- weak*-continuous multiplication via Banach quotient duality and MASA self-commutant equality.
-- Credit: @dynamicwebpaige

theorem OMA.solution : OMA.R_arxiv_2601_04431_R1.H1 := by
  intro A _ E _ _ _ e hmul S hS
  let N : Submodule ℂ E :=
    { carrier := {x : E | ∀ a ∈ S, e a x = 0}
      add_mem' := fun hx hy a ha => by simp [hx a ha, hy a ha]
      zero_mem' := fun a _ => by simp
      smul_mem' := fun c x hx a ha => by simp [hx a ha] }
  have hN_closed : IsClosed (N : Set E) := by
    have hEq : (N : Set E) = ⋂ a : S, (e a.1) ⁻¹' {(0 : ℂ)} := by
      ext x
      simp [N]
    rw [hEq]
    exact isClosed_iInter (fun a => isClosed_singleton.preimage (e a.1).continuous)
  have : IsClosed (N : Set E) := hN_closed
  have hker : ∀ a : S, N ≤ (e a.1).ker := fun a x hx => hx a.1 a.2
  let Φfun : S → ((E ⧸ N) →L[ℂ] ℂ) := fun a => N.liftQL (e a.1) (hker a)
  have hΦ_mk : ∀ (a : S) (x : E), Φfun a (Submodule.Quotient.mk x) = e a.1 x := fun _ _ => rfl
  have hΦ_norm : ∀ a : S, ‖Φfun a‖ = ‖a‖ := by
    intro a
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound (Φfun a) (norm_nonneg a) (fun q => ?_)
      have hnorm : ‖e a.1‖ = ‖a‖ := e.norm_map a.1
      rw [← hnorm]
      refine le_of_forall_pos_le_add (fun ε hε => ?_)
      have hden : 0 < ‖e a.1‖ + 1 := by positivity
      have hδ : 0 < ε / (‖e a.1‖ + 1) := div_pos hε hden
      obtain ⟨m, rfl, hm⟩ := Submodule.Quotient.norm_mk_lt q hδ
      rw [hΦ_mk]
      have h1 : ‖e a.1 m‖ ≤ ‖e a.1‖ * ‖m‖ := ContinuousLinearMap.le_opNorm (e a.1) m
      have h2 : ‖e a.1‖ * ‖m‖ ≤
          ‖e a.1‖ * (‖(Submodule.Quotient.mk m : E ⧸ N)‖ + ε / (‖e a.1‖ + 1)) :=
        mul_le_mul_of_nonneg_left hm.le (norm_nonneg _)
      have h3 : ‖e a.1‖ * (ε / (‖e a.1‖ + 1)) ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ hden]
        nlinarith [norm_nonneg (e a.1)]
      linarith
    · have hnorm : ‖a‖ = ‖e a.1‖ := (e.norm_map a.1).symm
      rw [hnorm]
      refine ContinuousLinearMap.opNorm_le_bound (e a.1) (norm_nonneg (Φfun a)) (fun x => ?_)
      rw [← hΦ_mk a x]
      exact (ContinuousLinearMap.le_opNorm (Φfun a) (Submodule.Quotient.mk x)).trans
        (mul_le_mul_of_nonneg_left (Submodule.Quotient.norm_mk_le N x) (norm_nonneg (Φfun a)))
  let Φ : S →ₗᵢ[ℂ] ((E ⧸ N) →L[ℂ] ℂ) :=
    { toFun := Φfun
      map_add' := fun a b => by
        ext q
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N q
        simp [hΦ_mk]
      map_smul' := fun c a => by
        ext q
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N q
        simp [hΦ_mk]
      norm_map' := hΦ_norm }
  have hΦ_surj : Function.Surjective Φ := by
    intro φ
    let ψ : E →L[ℂ] ℂ := φ.comp N.mkQL
    let a₀ : A := e.symm ψ
    have he_a₀ : e a₀ = ψ := e.apply_symm_apply ψ
    have ha₀_vanish : ∀ n ∈ N, e a₀ n = 0 := by
      intro n hn
      rw [he_a₀]
      change φ (Submodule.Quotient.mk n) = 0
      rw [(Submodule.Quotient.mk_eq_zero N).mpr hn, map_zero]
    have ha₀_mem : a₀ ∈ S := by
      rw [OMA.R_arxiv_2601_04431_R1.mem_iff_commute_of_isMASA S hS a₀]
      intro s hs
      apply e.injective
      ext x
      obtain ⟨y₁, y₂, hy⟩ := hmul s x
      have hy_mem : y₁ - y₂ ∈ N := by
        intro b hb
        have hcomm_bs : b * s = s * b := congrArg Subtype.val (hS.2.1 ⟨b, hb⟩ ⟨s, hs⟩)
        rw [map_sub, ← (hy b).1, ← (hy b).2, hcomm_bs, sub_self]
      have hzero : e a₀ (y₁ - y₂) = 0 := ha₀_vanish (y₁ - y₂) hy_mem
      rw [map_sub, sub_eq_zero] at hzero
      rw [(hy a₀).1, (hy a₀).2, hzero]
    refine ⟨⟨a₀, ha₀_mem⟩, ?_⟩
    ext q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N q
    change e a₀ x = φ (Submodule.Quotient.mk x)
    rw [he_a₀]
    rfl
  exact ⟨E ⧸ N, inferInstance, inferInstance, inferInstance,
    ⟨LinearIsometryEquiv.ofSurjective Φ hΦ_surj⟩⟩
