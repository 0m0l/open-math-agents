import OMAStatements.S_mo_165736

open OMA.S_mo_165736

namespace OMA.P_mo_165736

noncomputable def e0 : Vec := ![1, 0, 0]
noncomputable def e1 : Vec := ![0, 1, 0]
noncomputable def e2 : Vec := ![0, 0, 1]

lemma e0_ne : e0 ≠ 0 := by
  intro h
  have h0 := congrFun h (0 : Fin 3)
  exact one_ne_zero h0

lemma e2_ne : e2 ≠ 0 := by
  intro h
  have h2 := congrFun h (2 : Fin 3)
  exact one_ne_zero h2

lemma pairing_e0 (x : Vec) : pairing e0 x = x 0 := by
  simp [pairing, e0, Fin.sum_univ_three]

lemma pairing_e2 (x : Vec) : pairing e2 x = x 2 := by
  simp [pairing, e2, Fin.sum_univ_three]

noncomputable def shear01 (t : ℂ) : Vec ≃ₗ[ℂ] Vec where
  toFun x := ![x 0, x 1 + t * x 0, x 2]
  invFun x := ![x 0, x 1 - t * x 0, x 2]
  left_inv x := by
    ext i
    fin_cases i <;> simp
  right_inv x := by
    ext i
    fin_cases i <;> simp
  map_add' x y := by
    ext i
    fin_cases i <;> simp [mul_add, add_assoc, add_left_comm, add_comm]
  map_smul' c x := by
    ext i
    fin_cases i <;> simp [mul_add, mul_left_comm]

noncomputable def shear12 (t : ℂ) : Vec ≃ₗ[ℂ] Vec where
  toFun x := ![x 0, x 1, x 2 + t * x 1]
  invFun x := ![x 0, x 1, x 2 - t * x 1]
  left_inv x := by
    ext i
    fin_cases i <;> simp
  right_inv x := by
    ext i
    fin_cases i <;> simp
  map_add' x y := by
    ext i
    fin_cases i <;> simp [mul_add, add_assoc, add_left_comm, add_comm]
  map_smul' c x := by
    ext i
    fin_cases i <;> simp [mul_add, mul_left_comm]

lemma cut_zero (g : Vec ≃ₗ[ℂ] Vec) (d : Fin 4) (hd : d.val = 0)
    {x : Vec} (hx : x ∈ cut g d) : x = 0 := by
  obtain ⟨v, hv, rfl⟩ := hx
  have hv0 : v = 0 := by
    ext i
    exact hv i (by omega)
  rw [hv0, map_zero]

lemma mem_cut_full (g : Vec ≃ₗ[ℂ] Vec) (d : Fin 4) (hd : d.val = 3)
    (x : Vec) : x ∈ cut g d := by
  refine ⟨g.symm x, ?_, g.apply_symm_apply x⟩
  intro i hi
  omega

lemma mem_cut_e0 (g : Vec ≃ₗ[ℂ] Vec) (d : Fin 4) (hd : 1 ≤ d.val) :
    g e0 ∈ cut g d := by
  refine ⟨e0, ?_, rfl⟩
  intro i hi
  fin_cases i <;> simp [e0] at hi ⊢ <;> omega

lemma mem_cut_e1 (g : Vec ≃ₗ[ℂ] Vec) :
    g e1 ∈ cut g 2 := by
  refine ⟨e1, ?_, rfl⟩
  intro i hi
  fin_cases i <;> simp [e1] at hi ⊢

lemma bounds {D : Finset (Fin 4)} {p q : D} (h : MapsOnto D p q) :
    1 ≤ p.val.val ∧ q.val.val ≤ 2 ∧ ¬ (p.val.val = 3 ∧ q.val.val = 0) := by
  have hInc : pairing e2 e0 = 0 := by simp [pairing_e2, e0]
  obtain ⟨F, ⟨g, hg⟩, ha, hb⟩ := (h e0 e2).mpr hInc
  refine ⟨?_, ?_, ?_⟩
  · by_contra! hp
    rw [hg p] at ha
    exact e0_ne (cut_zero g p.val (by omega) ha)
  · by_contra! hq
    have he : e2 ∈ F q := by
      rw [hg q]
      exact mem_cut_full g q.val (by omega) e2
    have hz := hb e2 he
    rw [pairing_e2] at hz
    exact one_ne_zero hz
  · rintro ⟨hp, hq⟩
    let g := LinearEquiv.refl ℂ Vec
    have hF : Nonempty (Fiber D p q e0 e0) := by
      refine ⟨⟨fun k => cut g k.val, ⟨g, fun _ => rfl⟩, ?_, ?_⟩⟩
      · exact mem_cut_full g p.val hp e0
      · intro x hx
        rw [cut_zero g q.val hq hx]
        simp [pairing_e0]
    have hz := (h e0 e0).mp hF
    rw [pairing_e0] at hz
    exact one_ne_zero hz

noncomputable def lineFamily (D : Finset (Fin 4)) (p q : D)
    (hq : q.val.val ≤ 2) (t : ℂ) : Fiber D p q 0 e2 := by
  refine ⟨fun k => cut (shear01 t) k.val, ⟨shear01 t, fun _ => rfl⟩, ?_, ?_⟩
  · exact ⟨0, by simp, map_zero _⟩
  · rintro x ⟨v, hv, rfl⟩
    rw [pairing_e2]
    change v 2 = 0
    exact hv 2 hq

noncomputable def planeFamily (D : Finset (Fin 4)) (p q : D)
    (hp : 1 ≤ p.val.val) (t : ℂ) : Fiber D p q e0 0 := by
  refine ⟨fun k => cut (shear12 t) k.val, ⟨shear12 t, fun _ => rfl⟩, ?_, ?_⟩
  · have he : shear12 t e0 = e0 := by
      ext i
      fin_cases i <;> simp [shear12, e0]
    rw [← he]
    exact mem_cut_e0 _ _ hp
  · intro x _
    simp [pairing]

lemma lineFamily_injective {D : Finset (Fin 4)} {p q : D}
    (hq : q.val.val ≤ 2) (h1 : 1 ∈ D) :
    Function.Injective (lineFamily D p q hq) := by
  intro s t h
  have hs : shear01 s e0 ∈ cut (shear01 s) 1 :=
    mem_cut_e0 _ _ (by decide)
  have he : cut (shear01 s) 1 = cut (shear01 t) 1 :=
    congrArg (fun F : Fiber D p q 0 e2 => F.val ⟨1, h1⟩) h
  rw [he] at hs
  obtain ⟨v, hv, heq⟩ := hs
  have hv0 : v 0 = 1 := congrFun heq (0 : Fin 3)
  have hv1 : v 1 = 0 := hv 1 (by decide)
  have ht : v 1 + t * v 0 = 0 + s * 1 := congrFun heq (1 : Fin 3)
  simpa [hv0, hv1, eq_comm] using ht

lemma planeFamily_injective {D : Finset (Fin 4)} {p q : D}
    (hp : 1 ≤ p.val.val) (h2 : 2 ∈ D) :
    Function.Injective (planeFamily D p q hp) := by
  intro s t h
  have hs : shear12 s e1 ∈ cut (shear12 s) 2 := mem_cut_e1 _
  have he : cut (shear12 s) 2 = cut (shear12 t) 2 :=
    congrArg (fun F : Fiber D p q e0 0 => F.val ⟨2, h2⟩) h
  rw [he] at hs
  obtain ⟨v, hv, heq⟩ := hs
  have hv1 : v 1 = 1 := congrFun heq (1 : Fin 3)
  have hv2 : v 2 = 0 := hv 2 (by decide)
  have ht : v 2 + t * v 1 = 0 + s * 1 := congrFun heq (2 : Fin 3)
  simpa [hv1, hv2, eq_comm] using ht

lemma middle_cut {D : Finset (Fin 4)} {p q : D}
    (hp : 1 ≤ p.val.val) (hq : q.val.val ≤ 2)
    (h : ¬ (p.val.val = 3 ∧ q.val.val = 0)) : 1 ∈ D ∨ 2 ∈ D := by
  by_contra! hnone
  have hne (k : D) (d : Fin 4) (hd : d ∉ D) : k.val.val ≠ d.val := by
    intro he
    exact hd (Fin.ext he ▸ k.property)
  have hp1 := hne p 1 hnone.1
  have hp2 := hne p 2 hnone.2
  have hq1 := hne q 1 hnone.1
  have hq2 := hne q 2 hnone.2
  exact h ⟨by omega, by omega⟩

end OMA.P_mo_165736

open OMA.P_mo_165736 in
theorem OMA.solution : type_of% @OMA.S_mo_165736.main := by
  intro D _ _ p q himage hsmall
  obtain ⟨hp, hq, he⟩ := bounds himage
  rcases middle_cut hp hq he with h1 | h2
  · let _ : Finite (Fiber D p q 0 e2) := hsmall 0 e2 (by simp [pairing_e2]) (by simp [orbitCodim, e2_ne])
    exact (not_finite_iff_infinite.mpr (inferInstance : Infinite ℂ))
      (Finite.of_injective (lineFamily D p q hq) (lineFamily_injective hq h1))
  · let _ : Finite (Fiber D p q e0 0) := hsmall e0 0 (by simp [pairing]) (by simp [orbitCodim, e0_ne])
    exact (not_finite_iff_infinite.mpr (inferInstance : Infinite ℂ))
      (Finite.of_injective (planeFamily D p q hp) (planeFamily_injective hp h2))
