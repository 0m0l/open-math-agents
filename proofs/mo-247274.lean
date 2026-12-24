import OMAStatements.S_mo_247274

open OMA.S_mo_247274

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_247274.main := by
  intro G L S H _ _ _ _ A
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro f hf
    refine ⟨fun g => ⟨_,hf.2 g,rfl⟩,?_⟩
    intro g p z
    have h : A.d (A.q p) • slice A f (g * p.val) =
        (fun l => slice A f g (A.q p * l)) := by
      funext l
      let r := (A.s (A.q p * l))⁻¹ * (p * A.s l)
      have hr : A.q r = 1 := by simp [r,A.split]
      have eq : g * (A.s (A.q p * l)).val * r.val = g * p.val * (A.s l).val := by
        simp [r,mul_assoc]
      have hh := hf.1 (g * (A.s (A.q p * l)).val) r hr
      rw [eq] at hh
      simp only [Pi.smul_apply,slice,smul_eq_mul]
      rw [hh,map_mul A.d,mul_assoc]
    unfold transform
    rw [← Pi.smul_apply, ← map_smul, h, A.intertwine _ _ (hf.2 g)]
  · intro f hf f' hf' he
    funext g
    have eq := A.faithful (hf.2 g) (hf'.2 g) (congrFun he g)
    simpa [slice] using congrFun eq 1
  · intro U hU
    choose u hu hw using hU.1
    have cov (g : G) (p : A.P) :
        A.d (A.q p) • u (g * p.val) = (fun t => u g (A.q p * t)) := by
      apply A.faithful (A.D.smul_mem _ (hu _)) (A.stable _ _ (hu _))
      funext z
      rw [map_smul,Pi.smul_apply,hw,A.intertwine _ _ (hu g),hw,hU.2]
    let f := fun g => u g 1
    have hs (g) : slice A f g = u g := by
      funext l
      simpa [slice,f,A.split] using congrFun (cov g (A.s l)) 1
    refine ⟨f,⟨?_,fun g => (hs g).symm ▸ hu g⟩,?_⟩
    · intro g p h
      simpa [f,h] using congrFun (cov g p) 1
    · funext g
      unfold transform
      rw [hs,hw]
  · intro f h g
    apply congrArg A.W
    funext l
    simp [slice,mul_assoc]
  · intro K _ _ _ κ μ ν _ _ k pl f hf hm
    calc
      _ = ∫⁻ t, ∫⁻ z, ‖transform A f (k t) z‖ₑ ^ 2 ∂ν ∂κ :=
        lintegral_congr fun t => pl _ (hf.2 _)
      _ = _ := lintegral_lintegral_swap
        (f := fun t z => ‖transform A f (k t) z‖ₑ ^ 2) hm
