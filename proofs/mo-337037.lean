import OMAStatements.S_mo_337037
import Mathlib

namespace OMA_H_S
open UpperHalfPlane hiding I
open Complex Filter OMA.S_mo_337037
open scoped Topology ModularForm MatrixGroups

lemma nsq (a b c : ℝ) (ha : 0 < a) (hD : quadDisc a b c < 0) :
    let z := quadRoot a b c ha hD
    (a : ℂ) * (z : ℂ) ^ 2 + (b : ℂ) * (z : ℂ) + (c : ℂ) = 0 ∧
    z.im = Real.sqrt (-quadDisc a b c) / (2 * a) ∧
    (∀ m n : ℝ, binQuad a b c m n = a * Complex.normSq ((m : ℂ) - (n : ℂ) * (z : ℂ))) := by
  intro z
  have hs : Real.sqrt (-quadDisc a b c) ^ 2 = -(b^2 - 4*a*c) := by
    rw [Real.sq_sqrt (by linarith)]; rfl
  have hz : (z : ℂ) = ((-b/(2*a) : ℝ) : ℂ) + ((Real.sqrt (-quadDisc a b c) / (2*a) : ℝ) : ℂ) * Complex.I := by
    change (-(b : ℂ) + (Real.sqrt (-quadDisc a b c) : ℂ) * Complex.I) / (2 * (a : ℂ)) = _
    push_cast; ring
  have ha' : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hsC : (Real.sqrt (-quadDisc a b c) : ℂ) ^ 2 = -((b:ℂ)^2 - 4*a*c) := by exact_mod_cast hs
  refine ⟨?_, ?_, ?_⟩
  · rw [hz]; push_cast; field_simp
    ring_nf
    rw [Complex.I_sq, hsC]; ring
  · change (z : ℂ).im = _
    rw [hz, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im]; ring
  · intro m n
    rw [hz, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, binQuad]
    ring_nf
    rw [hs]
    field_simp
    ring

lemma pos (a b c : ℝ) (ha : 0 < a) (hD : quadDisc a b c < 0) (m n : ℝ) (h : m ≠ 0 ∨ n ≠ 0) :
    0 < binQuad a b c m n := by
  obtain ⟨_, h2, h3⟩ := nsq a b c ha hD
  rw [h3]
  refine mul_pos ha (Complex.normSq_pos.mpr fun h0 => ?_)
  have hi := congrArg Complex.im h0
  have hr := congrArg Complex.re h0
  simp at hi hr
  have him : 0 < (quadRoot a b c ha hD).im := (quadRoot a b c ha hD).im_pos
  have hn : n = 0 := by
    rcases hi with hi | hi
    · exact hi
    · exact absurd hi him.ne'
  subst hn
  simp at hr
  rcases h with h | h
  · exact h hr
  · exact h rfl

lemma uniq (a b c : ℝ) (ha : 0 < a) (w z : ℍ)
    (hw : (a : ℂ) * (w : ℂ) ^ 2 + (b : ℂ) * (w : ℂ) + (c : ℂ) = 0)
    (hz : (a : ℂ) * (z : ℂ) ^ 2 + (b : ℂ) * (z : ℂ) + (c : ℂ) = 0) : w = z := by
  have h : ((w:ℂ) - z) * ((a:ℂ) * ((w:ℂ) + z) + b) = 0 := by linear_combination hw - hz
  rcases mul_eq_zero.mp h with h | h
  · exact UpperHalfPlane.ext (sub_eq_zero.mp h)
  · have := congrArg Complex.im h
    simp at this
    rcases this with h1 | h1
    · exact absurd h1 ha.ne'
    · have h2 : 0 < (w:ℂ).im := w.im_pos
      have h3 : 0 < (z:ℂ).im := z.im_pos
      simp only [UpperHalfPlane.coe_im] at h2 h3 h1
      linarith

lemma eta24 (z : ℍ) : ‖ModularForm.eta (z:ℂ)‖ ^ 24 = ‖ModularForm.discriminant z‖ := by
  simp [ModularForm.discriminant]

lemma inv (γ : SL(2, ℤ)) (z : ℍ) : kroneckerH (γ • z) = kroneckerH z := by
  have h := SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant (show (γ : GL (Fin 2) ℝ) ∈ 𝒮ℒ from ⟨γ, rfl⟩) z
  have h' : ModularForm.discriminant (γ • z) = (denom γ z) ^ 12 * ModularForm.discriminant z := by
    have e : ⇑CuspForm.discriminant = ModularForm.discriminant := rfl
    rw [e] at h
    simpa [zpow_ofNat, ModularGroup.sl_moeb, Matrix.SpecialLinearGroup.det_coe] using h
  have hd : denom γ z ≠ 0 := denom_ne_zero _ z
  have hn : 0 < ‖denom γ z‖ := norm_pos_iff.mpr hd
  have key : ‖ModularForm.eta ((γ • z : ℍ):ℂ)‖ ^ 4 = ‖denom γ z‖ ^ 2 * ‖ModularForm.eta (z:ℂ)‖ ^ 4 := by
    refine (pow_left_inj₀ (by positivity) (by positivity) (show 6 ≠ 0 by norm_num)).mp ?_
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, eta24, eta24, h', norm_mul, norm_pow]
  unfold kroneckerH
  rw [key, ModularGroup.im_smul_eq_div_normSq, Complex.normSq_eq_norm_sq]
  congr 2
  field_simp

lemma form (z : ℍ) :
      0 < ‖∏' n : ℕ, (1 - ModularForm.eta_q n (z : ℂ)) ^ 24‖ ∧
      kroneckerH z = -Real.log z.im + Real.pi * z.im / 3 -
        (1 / 6) * Real.log ‖∏' n : ℕ, (1 - ModularForm.eta_q n (z : ℂ)) ^ 24‖ := by
  have h := ModularForm.discriminant_eq_q_prod z
  have hne := ModularForm.discriminant_ne_zero z
  rw [h] at hne
  have hP := norm_pos_iff.mpr (right_ne_zero_of_mul hne)
  refine ⟨hP, ?_⟩
  have hq : ‖Function.Periodic.qParam 1 (z:ℂ)‖ = Real.exp (-2 * Real.pi * z.im) := by
    rw [Function.Periodic.norm_qParam]; simp
  have hη : 0 < ‖ModularForm.eta (z:ℂ)‖ := norm_pos_iff.mpr (ModularForm.eta_ne_zero z.2)
  have h2 := congrArg (fun w => Real.log ‖w‖) h
  rw [← eta24, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (left_ne_zero_of_mul hne)) hP.ne', hq, Real.log_exp, Real.log_pow] at h2
  unfold kroneckerH
  rw [Real.log_mul z.im_pos.ne' (pow_pos hη 4).ne', Real.log_pow]
  push_cast at h2 ⊢
  linarith

end OMA_H_S

open UpperHalfPlane hiding I
open Complex Filter OMA.S_mo_337037
open scoped Topology ModularForm MatrixGroups

theorem OMA.solution : type_of% @OMA.S_mo_337037.main := by
  refine ⟨?_, OMA_H_S.inv, fun z => ⟨OMA_H_S.inv _ z, OMA_H_S.inv _ z⟩, OMA_H_S.form, ?_, ?_⟩
  · intro a b c ha hD zQ
    obtain ⟨h1, h2, h3⟩ := OMA_H_S.nsq a b c ha hD
    refine ⟨h1, h2, h3, OMA_H_S.pos a b c ha hD, ?_⟩
    intro γ p q r s a' b' c'
    have hdet : p * s - q * r = 1 := by
      have := γ.det_coe
      rw [Matrix.det_fin_two] at this
      simp only [p, q, r, s]
      exact_mod_cast this
    have hdisc : quadDisc a' b' c' = quadDisc a b c := by
      have : quadDisc a' b' c' = quadDisc a b c * (p * s - q * r) ^ 2 := by
        simp only [quadDisc, a', b', c', binQuad]; ring
      rw [this, hdet]; ring
    have hpr : p ≠ 0 ∨ r ≠ 0 := by
      by_contra h
      push Not at h
      rw [h.1, h.2] at hdet
      simp at hdet
    have hQ : ∀ x y : ℝ, binQuad a' b' c' x y = binQuad a b c (p * x + q * y) (r * x + s * y) := by
      intro x y; simp only [a', b', c', binQuad]; ring
    refine ⟨hdisc, OMA_H_S.pos a b c ha hD p r hpr, hQ, ?_⟩
    intro ha' hD'
    set z' := quadRoot a' b' c' ha' hD' with hz'
    have h' := (OMA_H_S.nsq a' b' c' ha' hD').1
    rw [← hz'] at h'
    refine OMA_H_S.uniq a b c ha _ _ ?_ h1
    have hd : denom γ z' ≠ 0 := denom_ne_zero _ z'
    have hco : ((γ • z' : ℍ) : ℂ) = ((p:ℂ) * z' + q) / ((r:ℂ) * z' + s) := by
      rw [ModularGroup.sl_moeb, UpperHalfPlane.coe_smul_of_det_pos (by simp)]
      simp [num, denom, p, q, r, s]
    have hd' : (r:ℂ) * z' + s ≠ 0 := by
      simpa [denom, r, s] using hd
    rw [hco]
    have e : ∀ N M : ℂ, M ≠ 0 → (a:ℂ) * (N/M)^2 + (b:ℂ) * (N/M) + (c:ℂ) = ((a:ℂ) * N^2 + (b:ℂ) * N * M + (c:ℂ) * M^2) / M^2 := by
      intro N M hM
      field_simp
    rw [e _ _ hd', div_eq_zero_iff]
    left
    simp only [a', b', c', binQuad] at h'
    push_cast at h'
    linear_combination h'
  · intro Cl _ _ χ hχ
    have h0 : (∑ A : Cl, (χ A : ℂ)) = 0 := by
      have := sum_hom_units_eq_zero ((Units.coeHom ℂ).comp χ) (by
        intro h
        obtain ⟨A, hA⟩ := hχ
        apply hA
        have := DFunLike.congr_fun h A
        exact Units.ext (by simpa using this))
      simpa using this
    refine ⟨h0, fun D C H ζA r hr hζ => ?_⟩
    have hlim : Tendsto (fun s : ℝ => ((2 * Real.pi / Real.sqrt (-D) : ℝ) : ℂ) * (∑ A : Cl, (χ A : ℂ) * (H A : ℂ)) + ∑ A : Cl, (χ A : ℂ) * (r A s : ℂ))
        (𝓝[>] (1:ℝ)) (𝓝 (((2 * Real.pi / Real.sqrt (-D) : ℝ) : ℂ) * (∑ A : Cl, (χ A : ℂ) * (H A : ℂ)) + ∑ A : Cl, (χ A : ℂ) * ((0:ℝ) : ℂ))) :=
      tendsto_const_nhds.add (tendsto_finsetSum _ fun A _ =>
        tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto 0).comp (hr A)))
    simp only [Complex.ofReal_zero, mul_zero, Finset.sum_const_zero, add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs1 : s ≠ 1 := ne_of_gt hs
    set K : ℝ := 2 * Real.pi / Real.sqrt (-D) with hK
    have : ∀ A, (χ A : ℂ) * (ζA A s : ℂ) = (χ A : ℂ) * ((K:ℂ) * ((1/(s-1) + (2*C - Real.log 4) : ℝ) : ℂ)) + (K:ℂ) * ((χ A : ℂ) * (H A : ℂ)) + (χ A : ℂ) * (r A s : ℂ) := by
      intro A
      rw [hζ A s hs1]; push_cast; ring
    simp only [this, Finset.sum_add_distrib, ← Finset.sum_mul, h0, zero_mul, zero_add, ← Finset.mul_sum]
  · constructor
    · change (-((0:ℝ):ℂ) + (Real.sqrt (-quadDisc 1 0 1) : ℂ) * Complex.I) / (2 * ((1:ℝ):ℂ)) = _
      have : Real.sqrt (-quadDisc 1 0 1) = 2 := by
        rw [show -quadDisc 1 0 1 = 2^2 by norm_num [quadDisc], Real.sqrt_sq (by norm_num)]
      rw [this]; push_cast; ring
    · change (-((1:ℝ):ℂ) + (Real.sqrt (-quadDisc 1 1 1) : ℂ) * Complex.I) / (2 * ((1:ℝ):ℂ)) = _
      rw [show -quadDisc 1 1 1 = 3 by norm_num [quadDisc]]
      push_cast; ring
