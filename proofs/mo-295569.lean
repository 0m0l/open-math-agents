import OMAStatements.S_mo_295569

open Set Topology
open scoped Manifold ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_295569.main) := by
  intro h
  let f : ℝ → ℝ × (ℝ × ℝ) := fun x => (x^3, 0)
  have hc : ContDiff ℝ ∞ f := by
    dsimp [f]
    fun_prop
  have hf : ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × (ℝ × ℝ))) ∞ f :=
    hc.contMDiff
  have hdim : 2 * Module.finrank ℝ ℝ < Module.finrank ℝ (ℝ × (ℝ × ℝ)) := by
    norm_num [Module.finrank_prod]
  have hmono : StrictMono (fun x : ℝ => x^3) := Odd.strictMono_pow (by decide)
  have hcont : Continuous fun x : ℝ => x^3 := by fun_prop
  have hconn : OrdConnected (range (fun x : ℝ => x^3)) := by
    apply isPreconnected_iff_ordConnected.mp
    rw [← image_univ]
    exact isPreconnected_univ.image _ hcont.continuousOn
  have he : IsEmbedding f :=
    (isEmbedding_prodMkLeft (0 : ℝ × ℝ)).comp (hmono.isEmbedding_of_ordConnected hconn)
  obtain ⟨g, _, _, hi, hg, _⟩ :=
    h ℝ (ℝ × (ℝ × ℝ)) ℝ (ℝ × (ℝ × ℝ)) hdim univ isClosed_univ f hf
      (he.comp IsEmbedding.subtypeVal)
  have hgf : g = f := funext fun x => hg (mem_univ x)
  subst g
  have hderiv : HasDerivAt (fun x : ℝ => x^3) 0 0 := by
    change HasDerivAt ((id : ℝ → ℝ)^3) 0 0
    simpa using (hasDerivAt_id (0 : ℝ)).pow 3
  have hzero : HasFDerivAt f (0 : ℝ →L[ℝ] (ℝ × (ℝ × ℝ))) 0 := by
    have hp : (0 : ℝ →L[ℝ] ℝ).prod (0 : ℝ →L[ℝ] (ℝ × ℝ)) = 0 := by
      ext <;> simp
    have hd := hderiv.hasFDerivAt.prodMk
      (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ × ℝ) (0 : ℝ))
    simpa [f, hp] using hd
  have hi0 := hi 0
  rw [mfderiv_eq_fderiv, hzero.fderiv] at hi0
  exact (zero_ne_one : (0 : ℝ) ≠ 1) (hi0 (a₁ := (0 : ℝ)) (a₂ := (1 : ℝ)) rfl)
