import OMAStatements.S_mo_134345

open OMA.S_mo_134345

theorem OMA.solution : type_of% @OMA.S_mo_134345.main := by
  intro m n _
  letI : Setoid (Fin m → Fin n → ℂ) := symProdSetoid m n
  let s := symProdSetoid m n
  let mk : (Fin m → Fin n → ℂ) → Quotient s := @Quotient.mk' _ s
  have hopen : IsOpenMap mk := by
    intro U hU
    rw [← (isQuotientMap_quotient_mk' (s := s)).isOpen_preimage]
    have hpre : mk ⁻¹' (mk '' U) = ⋃ σ : Equiv.Perm (Fin m), (fun (x : Fin m → Fin n → ℂ) i => x (σ i)) ⁻¹' U := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
      constructor
      · rintro ⟨y, hy, hEq⟩
        obtain ⟨σ, hσ⟩ := Quotient.exact hEq
        refine ⟨σ⁻¹, ?_⟩
        have hfun : (fun i => x (σ⁻¹ i)) = y := by
          funext i
          exact (hσ (σ⁻¹ i)).symm.trans (by simp)
        exact hfun.symm ▸ hy
      · rintro ⟨σ, hσ⟩
        refine ⟨fun i => x (σ i), hσ, Quotient.sound ⟨σ⁻¹, fun i => by simp⟩⟩
    rw [hpre]
    exact isOpen_iUnion fun σ => hU.preimage (continuous_pi fun i => continuous_apply (σ i))
  have hopenQ : IsOpenQuotientMap mk :=
    ⟨Quotient.mk_surjective, continuous_quotient_mk', hopen⟩
  have hprodQ : Topology.IsQuotientMap (Prod.map (id : unitInterval → unitInterval) mk) :=
    (IsOpenQuotientMap.id.prodMap hopenQ).isQuotientMap
  let scale : unitInterval → (Fin m → Fin n → ℂ) → (Fin m → Fin n → ℂ) :=
    fun t x i j => ((1 - (t : ℝ) : ℝ) : ℂ) * x i j
  have hwd : ∀ t : unitInterval, ∀ x y : Fin m → Fin n → ℂ,
      s.r x y → mk (scale t x) = mk (scale t y) := by
    rintro t x y ⟨σ, hσ⟩
    exact Quotient.sound ⟨σ, fun i => by
      funext j
      show ((1 - (t : ℝ) : ℝ) : ℂ) * x (σ i) j = ((1 - (t : ℝ) : ℝ) : ℂ) * y i j
      rw [hσ i]⟩
  let Hfun : unitInterval × Quotient s → Quotient s :=
    fun p => Quotient.liftOn p.2 (fun x => mk (scale p.1 x)) (hwd p.1)
  have hHcont : Continuous Hfun := by
    rw [hprodQ.continuous_iff]
    exact continuous_quotient_mk'.comp <| continuous_pi fun i => continuous_pi fun j =>
      (Complex.continuous_ofReal.comp (continuous_const.sub (continuous_subtype_val.comp continuous_fst))).mul
        ((continuous_apply j).comp ((continuous_apply i).comp continuous_snd))
  haveI : ContractibleSpace (Quotient s) := by
    rw [contractible_iff_id_nullhomotopic]
    refine ⟨mk 0, ⟨{ toFun := Hfun, continuous_toFun := hHcont, map_zero_left := ?_, map_one_left := ?_ }⟩⟩
    · intro q
      refine Quotient.inductionOn q fun x => ?_
      change mk (scale 0 x) = mk x
      congr 1
      funext i j
      simp [scale]
    · intro q
      refine Quotient.inductionOn q fun x => ?_
      change mk (scale 1 x) = mk 0
      congr 1
      funext i j
      simp [scale]
  infer_instance
