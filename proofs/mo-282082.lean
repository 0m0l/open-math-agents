import OMAStatements.S_mo_282082

namespace OMA.S_mo_282082


def Zm : Mat := !![1, 0; 0, -1]
def Xm : Mat := !![0, 1; 1, 0]

def F0 (g : LorentzPlane) : Mat :=
  (if g.2.1 then Zm else 1) * (if g.2.2 then Xm else 1)

lemma F0_mul (g h : LorentzPlane) :
    F0 g * F0 h = ((if g.2.2 && h.2.1 then -1 else 1 : ℂ)) • F0 (lorentzMul g h) := by
  obtain ⟨t, a, b⟩ := g
  obtain ⟨u, a', b'⟩ := h
  cases a <;> cases b <;> cases a' <;> cases b' <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [F0, lorentzMul, Zm, Xm, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply])

lemma F0_det (g : LorentzPlane) : (F0 g).det ≠ 0 := by
  obtain ⟨t, a, b⟩ := g
  cases a <;> cases b <;> simp [F0, Zm, Xm, Matrix.det_fin_two]

theorem main_proof :
    ∃ F : LorentzPlane → Mat,
      Continuous F ∧
      (∀ g, (F g).det ≠ 0) ∧
      F (0, false, false) = 1 ∧
      (∀ g h, ∃ c : ℂˣ, F g * F h = (c : ℂ) • F (lorentzMul g h)) ∧
      (∀ t : ℝ, F (t, false, false) = 1) ∧
      (∀ W : Submodule ℂ Vec,
        (∀ g v, v ∈ W → (F g).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤) ∧
      ¬ ∃ c : LorentzPlane → ℂˣ, ∀ g h,
        ((c g : ℂ) • F g) * ((c h : ℂ) • F h) =
          (c (lorentzMul g h) : ℂ) • F (lorentzMul g h) := by
  refine ⟨F0, ?_, F0_det, by simp [F0], ?_, fun t => by simp [F0], ?_, ?_⟩
  · have : F0 = (fun p : Bool × Bool => (if p.1 then Zm else 1) * (if p.2 then Xm else 1)) ∘
        Prod.snd := rfl
    rw [this]
    exact continuous_of_discreteTopology.comp continuous_snd
  · intro g h
    refine ⟨if g.2.2 && h.2.1 then -1 else 1, ?_⟩
    rw [F0_mul]
    split_ifs <;> simp
  · intro W hW
    by_cases hb : W = ⊥
    · exact Or.inl hb
    right
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
    have hZ : ∀ w ∈ W, Zm.mulVec w ∈ W := fun w hw => by
      simpa [F0] using hW (0, true, false) w hw
    have hX : ∀ w ∈ W, Xm.mulVec w ∈ W := fun w hw => by
      simpa [F0] using hW (0, false, true) w hw
    have e0 : (Pi.single 0 1 : Vec) ∈ W ∨ (Pi.single 1 1 : Vec) ∈ W := by
      have h1 : v + Zm.mulVec v ∈ W := W.add_mem hv (hZ v hv)
      have h2 : v - Zm.mulVec v ∈ W := W.sub_mem hv (hZ v hv)
      by_cases h0 : v 0 = 0
      · right
        have hv1 : v 1 ≠ 0 := by
          intro h1'; apply hv0; ext i; fin_cases i <;> simp [h0, h1']
        have : (2 * v 1)⁻¹ • (v - Zm.mulVec v) = Pi.single 1 1 := by
          ext i; fin_cases i <;> simp [Zm, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0, Matrix.vecHead, Matrix.vecTail] <;>
            field_simp <;> ring
        rw [← this]; exact W.smul_mem _ h2
      · left
        have : (2 * v 0)⁻¹ • (v + Zm.mulVec v) = Pi.single 0 1 := by
          ext i; fin_cases i <;> simp [Zm, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail] <;>
            field_simp <;> ring
        rw [← this]; exact W.smul_mem _ h1
    have hXs0 : Xm.mulVec (Pi.single 0 1 : Vec) = Pi.single 1 1 := by
      ext i; fin_cases i <;> simp [Xm, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hXs1 : Xm.mulVec (Pi.single 1 1 : Vec) = Pi.single 0 1 := by
      ext i; fin_cases i <;> simp [Xm, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have both : (Pi.single 0 1 : Vec) ∈ W ∧ (Pi.single 1 1 : Vec) ∈ W := by
      rcases e0 with h | h
      · exact ⟨h, hXs0 ▸ hX _ h⟩
      · exact ⟨hXs1 ▸ hX _ h, h⟩
    rw [eq_top_iff]
    intro w _
    have : w = w 0 • (Pi.single 0 1 : Vec) + w 1 • (Pi.single 1 1 : Vec) := by
      ext i; fin_cases i <;> simp
    rw [this]
    exact W.add_mem (W.smul_mem _ both.1) (W.smul_mem _ both.2)
  · rintro ⟨c, hc⟩
    have h1 := hc (0, true, false) (0, false, true)
    have h2 := hc (0, false, true) (0, true, false)
    have hm1 : lorentzMul (0, true, false) (0, false, true) = (0, true, true) := by
      simp [lorentzMul]
    have hm2 : lorentzMul (0, false, true) (0, true, false) = (0, true, true) := by
      simp [lorentzMul]
    rw [hm1] at h1
    rw [hm2] at h2
    have h3 := congrFun (congrFun (h1.trans h2.symm) 0) 1
    simp only [F0, Zm, Xm, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, smul_eq_mul, if_true, if_false, Bool.false_eq_true, mul_one, one_mul,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.one_apply] at h3
    norm_num at h3
    have hu : (c (0, true, false) : ℂ) * (c (0, false, true) : ℂ) ≠ 0 :=
      mul_ne_zero (c _).ne_zero (c _).ne_zero
    apply hu
    linear_combination h3 / 2

end OMA.S_mo_282082

theorem OMA.solution : type_of% @OMA.S_mo_282082.main := OMA.S_mo_282082.main_proof
