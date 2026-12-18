import OMAReductions.R_mo_379999_R1

open Matrix UpperHalfPlane ModularForm EisensteinSeries
open scoped MatrixGroups ModularForm
namespace Twice
noncomputable section

def Q : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero !![2,0;0,1] (by norm_num [det_fin_two])

def A : GL (Fin 2) ℝ := GeneralLinearGroup.map (Rat.castHom ℝ) Q

lemma Am : A.val = !![2,0;0,1] := by
  change Matrix.map !![(2:ℚ),0;0,1] (Rat.castHom ℝ) = _
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

lemma Ad : A.det.val = 2 := by
  change A.val.det = _
  rw [Am]
  norm_num [det_fin_two]

lemma scale (z : ℍ) : ((A • z : ℍ) : ℂ) = 2 * z := by
  rw [coe_smul_of_det_pos (show 0 < A.det.val by rw [Ad]; norm_num)]
  simp [num,denom,Am]

lemma slashA (f : ℍ → ℂ) (k : ℕ) (z : ℍ) :
    (f ∣[(k:ℤ)+1] A) z = (2:ℂ)^k * f (A • z) := by
  rw [slash_apply]
  simp [σ,denom,Am,mul_comm]

lemma cusp {c : OnePoint ℝ} (hc : IsCusp c 𝒮ℒ) : IsCusp (A • c) 𝒮ℒ := by
  rw [isCusp_SL2Z_iff] at hc ⊢
  obtain ⟨x,rfl⟩ := hc
  refine ⟨Q • x, ?_⟩
  rw [← Rat.coe_castHom, OnePoint.map_smul]
  rfl

open scoped Manifold
open Matrix.SpecialLinearGroup

lemma conjugate (γ : SL(2,ℤ)) (hg : γ ∈ CongruenceSubgroup.Gamma0 2) :
    ∃ δ : SL(2,ℤ), A * mapGL ℝ γ = mapGL ℝ δ * A ∧
      γ 1 0 = 2 * δ 1 0 ∧ γ 1 1 = δ 1 1 := by
  obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
    (CongruenceSubgroup.Gamma0_mem.mp hg)
  norm_num at hc
  let δ : SL(2,ℤ) := ⟨!![γ 0 0, 2 * γ 0 1; c, γ 1 1], by
    have e : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      simpa only [det_fin_two] using γ.property
    rw [hc] at e
    simp [det_fin_two]
    linarith⟩
  refine ⟨δ, ?_, hc, rfl⟩
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, Am]
  ext i j
  change (!![(2:ℝ),0;0,1] * (Matrix.of fun i j => (γ i j : ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) i j =
    ((Matrix.of fun i j => (δ i j : ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * !![(2:ℝ),0;0,1]) i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two,Matrix.of_apply,δ,hc] <;> ring

lemma defect (γ δ : SL(2,ℤ)) (h : γ 1 0 = 2 * δ 1 0) (e : γ 1 1 = δ 1 1)
    (b : ℂ) : (b • D2 δ) ∣[(2:ℤ)] A = b • D2 γ := by
  funext z
  rw [show (2:ℤ) = (↑(1:ℕ) : ℤ)+1 by norm_num, slashA]
  simp only [Pi.smul_apply, smul_eq_mul, D2, ModularGroup.denom_apply, h,e,
    Int.cast_mul,Int.cast_ofNat,pow_one]
  rw [scale]
  erw [show (δ 1 0 : ℂ) * (2 * (z:ℂ)) = 2 * (δ 1 0 : ℂ) * (z:ℂ) by ring]
  ring

lemma bdD (γ : SL(2,ℤ)) : IsBoundedAtImInfty (D2 γ) := by
  rw [isBoundedAtImInfty_iff]
  refine ⟨‖(2 * Real.pi * Complex.I : ℂ)‖, 1, fun z hz => ?_⟩
  unfold D2
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (denom_ne_zero _ z)), norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have he := Complex.abs_im_le_norm (denom γ z)
  rw [ModularGroup.denom_apply] at he
  simp [Complex.mul_im,abs_mul,abs_of_pos z.im_pos] at he
  rw [Complex.norm_intCast]
  exact (le_mul_of_one_le_right (abs_nonneg _) hz).trans he

lemma bd2 {c : OnePoint ℝ} (hc : IsCusp c 𝒮ℒ) : c.IsBoundedAt E2 2 := by
  rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
  intro γ _
  rw [E2_slash_action, sub_eq_add_neg]
  exact Filter.BoundedAtFilter.add isBoundedAtImInfty_E2
    (Filter.BoundedAtFilter.neg (Filter.BoundedAtFilter.smul _ (bdD γ)))

lemma build (f : ℍ → ℂ) (w : ℤ) (hf : MDiff f)
    (hb : ∀ {c : OnePoint ℝ}, IsCusp c 𝒮ℒ → c.IsBoundedAt f w)
    (he : ∀ γ δ : SL(2,ℤ), γ 1 0 = 2 * δ 1 0 → γ 1 1 = δ 1 1 →
      (f ∣[w] γ) - ((f ∣[w] δ) ∣[w] A) = f - (f ∣[w] A)) :
    ∃ F : ModularForm (CongruenceSubgroup.Gamma0 2 : Subgroup (GL (Fin 2) ℝ)) w,
       (F : ℍ → ℂ) = f - (f ∣[w] A) := by
  refine ⟨⟨⟨f - (f ∣[w] A), ?_⟩, ?_, ?_⟩, rfl⟩
  · rintro _ ⟨γ,hg,rfl⟩
    obtain ⟨δ,hd,h,e⟩ := conjugate γ hg
    rw [sub_eq_add_neg, SlashAction.add_slash, SlashAction.neg_slash,
      ← SlashAction.slash_mul, hd, SlashAction.slash_mul, ← sub_eq_add_neg]
    exact he γ δ h e
  · exact hf.sub (hf.slash w A)
  · intro c hc
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    have hb' : c.IsBoundedAt (f ∣[w] A) w :=
      OnePoint.IsBoundedAt.smul_iff.mp (hb (cusp hc))
    intro g hg
    change IsBoundedAtImInfty ((f - (f ∣[w] A)) ∣[w] g)
    rw [sub_eq_add_neg, SlashAction.add_slash, SlashAction.neg_slash]
    exact Filter.BoundedAtFilter.add (hb hc g hg) (Filter.BoundedAtFilter.neg (hb' g hg))
end
end Twice

open Twice
set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_mo_379999_R1.H4 := by
  intro k hk
  let f : ℍ → ℂ := fun z => if h : 3 ≤ k+1 then ModularForm.E h z else E2 z
  have H : ∃ F : ModularForm (CongruenceSubgroup.Gamma0 2 : Subgroup (GL (Fin 2) ℝ))
      ((k:ℤ)+1), (F : ℍ → ℂ) = f - (f ∣[(k:ℤ)+1] A) := by
    by_cases h : 3 ≤ k+1
    · have eq : f = (ModularForm.E h : ℍ → ℂ) := by funext z; simp [f,h]
      rw [eq, ← Nat.cast_one (R := ℤ), ← Nat.cast_add]
      apply build (ModularForm.E h : ℍ → ℂ) _ (ModularForm.E h).holo' (fun hc => (ModularForm.E h).bdd_at_cusps' hc)
      intro γ δ _ _
      have hi (g : SL(2,ℤ)) : ((ModularForm.E h : ℍ → ℂ) ∣[(↑(k+1 : ℕ) : ℤ)] g) =
          ModularForm.E h := (ModularForm.E h).slash_action_eq' _ ⟨g,rfl⟩
      rw [hi γ, hi δ]
    · have h1 : k = 1 := by obtain ⟨n,hn⟩ := hk; omega
      have eq : f = E2 := by funext z; simp [f,h]
      rw [eq, h1, show (↑(1:ℕ) : ℤ)+1 = 2 by norm_num]
      apply build _ _ E2_mdifferentiable (fun hc => bd2 hc)
      intro γ δ hγ he
      rw [E2_slash_action, E2_slash_action, sub_eq_add_neg E2 (_ • D2 δ),
        SlashAction.add_slash, SlashAction.neg_slash, defect γ δ hγ he]
      abel
  obtain ⟨F,hF⟩ := H
  refine ⟨F, ?_⟩
  intro y z hy
  have ey : y = A • z := by apply UpperHalfPlane.ext; rw [hy,scale]
  rw [ey, hF, Pi.sub_apply, slashA]
