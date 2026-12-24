import OMAStatements.S_mo_134345

private lemma isOpenMap_symProd_mk (m n : ℕ) :
    IsOpenMap (Quotient.mk (OMA.S_mo_134345.symProdSetoid m n)) := by
  intro U hU
  rw [isOpen_coinduced]
  have hpre : Quotient.mk (OMA.S_mo_134345.symProdSetoid m n) ⁻¹'
      (Quotient.mk (OMA.S_mo_134345.symProdSetoid m n) '' U) =
      ⋃ σ : Equiv.Perm (Fin m), (fun x : Fin m → Fin n → ℂ => fun i => x (σ i)) ⁻¹' U := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨y, hy, hyx⟩
      rcases Quotient.exact hyx with ⟨σ, hσ⟩
      refine ⟨σ⁻¹, ?_⟩
      have heq : (fun i => x (σ⁻¹ i)) = y := by
        funext i
        simpa using (hσ (σ⁻¹ i)).symm
      rw [heq]
      exact hy
    · rintro ⟨σ, hσ⟩
      refine ⟨fun i => x (σ i), hσ, Quotient.sound ⟨σ⁻¹, fun i => by simp⟩⟩
  change IsOpen (Quotient.mk (OMA.S_mo_134345.symProdSetoid m n) ⁻¹' _)
  rw [hpre]
  refine isOpen_iUnion fun σ => hU.preimage ?_
  exact continuous_pi fun i => continuous_apply (σ i)

private lemma contractible_sym_prod (m n : ℕ) :
    ContractibleSpace (Quotient (OMA.S_mo_134345.symProdSetoid m n)) := by
  let r := OMA.S_mo_134345.symProdSetoid m n
  let Q := Quotient r
  let H_raw : unitInterval × (Fin m → Fin n → ℂ) → Q :=
    fun p => Quotient.mk r (fun i j => ((p.1 : ℝ) : ℂ) * p.2 i j)
  have hH_resp : ∀ (t : unitInterval) (x y : Fin m → Fin n → ℂ),
      r x y → H_raw (t, x) = H_raw (t, y) := by
    intro t x y hxy
    rcases hxy with ⟨σ, hσ⟩
    apply Quotient.sound
    refine ⟨σ, fun i => ?_⟩
    funext j
    simp [hσ i]
  let H_fn : unitInterval × Q → Q :=
    fun p => Quotient.liftOn p.2 (fun x => H_raw (p.1, x)) (fun x y h => hH_resp p.1 x y h)
  have hH_cont : Continuous H_fn := by
    have hopen : IsOpenMap (Prod.map (id : unitInterval → unitInterval) (Quotient.mk r)) :=
      IsOpenMap.id.prodMap (isOpenMap_symProd_mk m n)
    have hsurj : Function.Surjective (Prod.map (id : unitInterval → unitInterval) (Quotient.mk r)) :=
      Function.surjective_id.prodMap Quotient.mk_surjective
    have hq : Topology.IsQuotientMap (Prod.map (id : unitInterval → unitInterval) (Quotient.mk r)) :=
      hopen.isQuotientMap (continuous_id.prodMap continuous_quotient_mk') hsurj
    rw [hq.continuous_iff]
    change Continuous H_raw
    apply Continuous.comp continuous_quotient_mk'
    refine continuous_pi fun i => continuous_pi fun j => ?_
    have h1 : Continuous (fun p : unitInterval × (Fin m → Fin n → ℂ) => ((p.1 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
    have h2 : Continuous (fun p : unitInterval × (Fin m → Fin n → ℂ) => p.2 i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp continuous_snd)
    exact h1.mul h2
  refine ⟨⟨{
    toFun := ContinuousMap.const Q ()
    invFun := ContinuousMap.const Unit (Quotient.mk r 0)
    left_inv := ⟨{
      toFun := H_fn
      continuous_toFun := hH_cont
      map_zero_left := fun q => by
        refine Quotient.inductionOn q fun x => ?_
        change Quotient.mk r (fun i j => ((0 : ℝ) : ℂ) * x i j) = Quotient.mk r 0
        congr 1
        funext i j
        simp
      map_one_left := fun q => by
        refine Quotient.inductionOn q fun x => ?_
        change Quotient.mk r (fun i j => ((1 : ℝ) : ℂ) * x i j) = Quotient.mk r x
        congr 1
        funext i j
        simp
    }⟩
    right_inv := ⟨by
      have h : (ContinuousMap.const Q ()).comp (ContinuousMap.const Unit (Quotient.mk r 0)) =
          ContinuousMap.id Unit := by
        ext u
      rw [h]
      exact ContinuousMap.Homotopy.refl _⟩
  }⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_134345.main := by
  intro m n _
  have := contractible_sym_prod m n
  infer_instance
