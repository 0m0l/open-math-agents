import OMAStatements.S_arxiv_1905_03369
import Mathlib

namespace OMA.S_arxiv_1905_03369

abbrev Sm (G : ℝ × ℝ → ℝ) : Prop := ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G

noncomputable def Dx (G : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := fun p => fderiv ℝ G p ((1 : ℝ), (0 : ℝ))
noncomputable def Dt (G : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := fun p => fderiv ℝ G p ((0 : ℝ), (1 : ℝ))

lemma Sm.Dx {G : ℝ × ℝ → ℝ} (hG : Sm G) : Sm (Dx G) := by
  unfold OMA.S_arxiv_1905_03369.Dx
  exact (hG.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const

lemma Sm.Dt {G : ℝ × ℝ → ℝ} (hG : Sm G) : Sm (Dt G) := by
  unfold OMA.S_arxiv_1905_03369.Dt
  exact (hG.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const

lemma hasDx {G : ℝ × ℝ → ℝ} (hG : Sm G) (y t : ℝ) :
    HasDerivAt (fun y => G (y, t)) (Dx G (y, t)) y := by
  have h1 : HasFDerivAt G (fderiv ℝ G (y, t)) (y, t) :=
    (hG.differentiable (by simp)).differentiableAt.hasFDerivAt
  have h2 : HasDerivAt (fun y : ℝ => (y, t)) ((1 : ℝ), (0 : ℝ)) y :=
    (hasDerivAt_id y).prodMk (hasDerivAt_const y t)
  exact h1.comp_hasDerivAt y h2

lemma hasDt {G : ℝ × ℝ → ℝ} (hG : Sm G) (x s : ℝ) :
    HasDerivAt (fun s => G (x, s)) (Dt G (x, s)) s := by
  have h1 : HasFDerivAt G (fderiv ℝ G (x, s)) (x, s) :=
    (hG.differentiable (by simp)).differentiableAt.hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ => (x, s)) ((0 : ℝ), (1 : ℝ)) s :=
    (hasDerivAt_const s x).prodMk (hasDerivAt_id s)
  exact h1.comp_hasDerivAt s h2

lemma Dsymm {G : ℝ × ℝ → ℝ} (hG : Sm G) (p : ℝ × ℝ) : Dt (Dx G) p = Dx (Dt G) p := by
  have hs := (hG.contDiffAt (x := p)).isSymmSndFDerivAt (by simp [minSmoothness]; exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  have hd : DifferentiableAt ℝ (fderiv ℝ G) p :=
    ((hG.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).differentiable (by simp)).differentiableAt
  have e1 : ∀ v : ℝ × ℝ, fderiv ℝ (fun p => fderiv ℝ G p v) p = (fderiv ℝ (fderiv ℝ G) p).flip v := by
    intro v
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  show fderiv ℝ (fun p => fderiv ℝ G p ((1 : ℝ), (0 : ℝ))) p ((0 : ℝ), (1 : ℝ)) =
    fderiv ℝ (fun p => fderiv ℝ G p ((0 : ℝ), (1 : ℝ))) p ((1 : ℝ), (0 : ℝ))
  rw [e1, e1]
  simp only [ContinuousLinearMap.flip_apply]
  exact hs _ _


lemma it3 (f : ℝ → ℝ) : iteratedDeriv 3 f = deriv (deriv (deriv f)) := by
  simp [iteratedDeriv_succ]

lemma it3chain {a0 a1 a2 a3 : ℝ → ℝ} (h0 : ∀ y, HasDerivAt a0 (a1 y) y)
    (h1 : ∀ y, HasDerivAt a1 (a2 y) y) (h2 : ∀ y, HasDerivAt a2 (a3 y) y) :
    iteratedDeriv 3 a0 = a3 := by
  rw [it3]
  have e0 : deriv a0 = a1 := funext fun y => (h0 y).deriv
  have e1 : deriv a1 = a2 := funext fun y => (h1 y).deriv
  have e2 : deriv a2 = a3 := funext fun y => (h2 y).deriv
  rw [e0, e1, e2]

lemma uder {a0 a1 a2 a3 a4 : ℝ → ℝ} (σ : ℝ) (h0 : ∀ y, HasDerivAt a0 (a1 y) y)
    (h1 : ∀ y, HasDerivAt a1 (a2 y) y) (h2 : ∀ y, HasDerivAt a2 (a3 y) y)
    (h3 : ∀ y, HasDerivAt a3 (a4 y) y) (x : ℝ) :
    deriv (fun y => a0 y ^ 2 + σ * a1 y) x = 2 * a0 x * a1 x + σ * a2 x ∧
    iteratedDeriv 3 (fun y => a0 y ^ 2 + σ * a1 y) x = 6 * a1 x * a2 x + 2 * a0 x * a3 x + σ * a4 x := by
  have d1 : ∀ y, HasDerivAt (fun y => a0 y ^ 2 + σ * a1 y) (2 * a0 y * a1 y + σ * a2 y) y := by
    intro y
    have := ((h0 y).pow 2).add ((h1 y).const_mul σ)
    exact this.congr_deriv (by norm_num <;> ring)
  have d2 : ∀ y, HasDerivAt (fun y => 2 * a0 y * a1 y + σ * a2 y)
      (2 * (a1 y * a1 y + a0 y * a2 y) + σ * a3 y) y := by
    intro y
    have := (((h0 y).const_mul 2).mul (h1 y)).add ((h2 y).const_mul σ)
    exact this.congr_deriv (by norm_num <;> ring)
  have d3 : ∀ y, HasDerivAt (fun y => 2 * (a1 y * a1 y + a0 y * a2 y) + σ * a3 y)
      (6 * a1 y * a2 y + 2 * a0 y * a3 y + σ * a4 y) y := by
    intro y
    have := ((((h1 y).mul (h1 y)).add ((h0 y).mul (h2 y))).const_mul 2).add ((h3 y).const_mul σ)
    exact this.congr_deriv (by norm_num <;> ring)
  refine ⟨(d1 x).deriv, ?_⟩
  rw [it3]
  have e0 : deriv (fun y => a0 y ^ 2 + σ * a1 y) = fun y => 2 * a0 y * a1 y + σ * a2 y :=
    funext fun y => (d1 y).deriv
  have e1 : deriv (fun y => 2 * a0 y * a1 y + σ * a2 y) =
      fun y => 2 * (a1 y * a1 y + a0 y * a2 y) + σ * a3 y := funext fun y => (d2 y).deriv
  rw [e0, e1]
  exact (d3 x).deriv


lemma kdv_sigma (q : ℝ → ℝ → ℝ)
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => q p.1 p.2)) (hM : IsMKdV q)
    (σ : ℝ) (hσ : σ * σ = 1) : IsKdV (fun x t => q x t ^ 2 + σ * dx q x t) := by
  set Q : ℝ × ℝ → ℝ := fun p => q p.1 p.2 with hQ
  have s1 : Sm (Dx Q) := Sm.Dx hq
  have s2 : Sm (Dx (Dx Q)) := Sm.Dx s1
  have s3 : Sm (Dx (Dx (Dx Q))) := Sm.Dx s2
  have s4 : Sm (Dx (Dx (Dx (Dx Q)))) := Sm.Dx s3
  have st : Sm (Dt Q) := Sm.Dt hq
  have hdx : ∀ x t, dx q x t = Dx Q (x, t) := fun x t => (hasDx hq x t).deriv
  have hdt : ∀ x t, dt q x t = Dt Q (x, t) := fun x t => (hasDt hq x t).deriv
  have hdxxx : ∀ x t, dxxx q x t = Dx (Dx (Dx Q)) (x, t) := by
    intro x t
    unfold dxxx
    have := it3chain (a0 := fun y => Q (y, t)) (a1 := fun y => Dx Q (y, t))
      (a2 := fun y => Dx (Dx Q) (y, t)) (a3 := fun y => Dx (Dx (Dx Q)) (y, t))
      (fun y => hasDx hq y t) (fun y => hasDx s1 y t) (fun y => hasDx s2 y t)
    exact congrFun this x
  have hM' : ∀ x t, Dt Q (x, t) = 6 * Q (x, t) ^ 2 * Dx Q (x, t) - Dx (Dx (Dx Q)) (x, t) := by
    intro x t
    have := hM x t
    rw [hdt, hdx, hdxxx] at this
    simp only [hQ] at this ⊢
    linarith
  have hMx : ∀ x t, Dx (Dt Q) (x, t) = 12 * Q (x, t) * Dx Q (x, t) ^ 2 + 6 * Q (x, t) ^ 2 * Dx (Dx Q) (x, t)
      - Dx (Dx (Dx (Dx Q))) (x, t) := by
    intro x t
    have h := hasDx st x t
    have e : (fun y => Dt Q (y, t)) =
        fun y => 6 * Q (y, t) ^ 2 * Dx Q (y, t) - Dx (Dx (Dx Q)) (y, t) :=
      funext fun y => hM' y t
    rw [e] at h
    have h' := ((((hasDx hq x t).pow 2).const_mul 6).mul (hasDx s1 x t)).sub (hasDx s3 x t)
    have h'' := h.unique h'
    rw [h'']
    simp only [Nat.cast_ofNat]
    norm_num
    ring
  intro x t
  have hu := uder (a0 := fun y => Q (y, t)) (a1 := fun y => Dx Q (y, t))
      (a2 := fun y => Dx (Dx Q) (y, t)) (a3 := fun y => Dx (Dx (Dx Q)) (y, t))
      (a4 := fun y => Dx (Dx (Dx (Dx Q))) (y, t)) σ
      (fun y => hasDx hq y t) (fun y => hasDx s1 y t) (fun y => hasDx s2 y t)
      (fun y => hasDx s3 y t) x
  have e1 : (fun y => q y t ^ 2 + σ * dx q y t) = fun y => Q (y, t) ^ 2 + σ * Dx Q (y, t) :=
    funext fun y => by simp [hdx, hQ]
  have hut : deriv (fun s => q x s ^ 2 + σ * dx q x s) t =
      2 * Q (x, t) * Dt Q (x, t) + σ * Dx (Dt Q) (x, t) := by
    have e2 : (fun s => q x s ^ 2 + σ * dx q x s) = fun s => Q (x, s) ^ 2 + σ * Dx Q (x, s) :=
      funext fun s => by simp [hdx, hQ]
    rw [e2, ← Dsymm hq]
    have := (((hasDt hq x t).pow 2).add ((hasDt s1 x t).const_mul σ))
    refine (this.congr_deriv ?_).deriv
    norm_num <;> ring
  show dt (fun x t => q x t ^ 2 + σ * dx q x t) x t -
      6 * (q x t ^ 2 + σ * dx q x t) * dx (fun x t => q x t ^ 2 + σ * dx q x t) x t +
      dxxx (fun x t => q x t ^ 2 + σ * dx q x t) x t = 0
  have hdt' : dt (fun x t => q x t ^ 2 + σ * dx q x t) x t =
      2 * Q (x, t) * Dt Q (x, t) + σ * Dx (Dt Q) (x, t) := hut
  have hdx' : dx (fun x t => q x t ^ 2 + σ * dx q x t) x t =
      2 * Q (x, t) * Dx Q (x, t) + σ * Dx (Dx Q) (x, t) := by
    unfold dx at *
    rw [e1]
    exact hu.1
  have hdxxx' : dxxx (fun x t => q x t ^ 2 + σ * dx q x t) x t =
      6 * Dx Q (x, t) * Dx (Dx Q) (x, t) + 2 * Q (x, t) * Dx (Dx (Dx Q)) (x, t) +
        σ * Dx (Dx (Dx (Dx Q))) (x, t) := by
    unfold dxxx
    rw [e1]
    exact hu.2
  rw [hdt', hdx', hdxxx', hMx, hM' x t, hdx x t]
  have hQe : q x t = Q (x, t) := rfl
  rw [hQe]
  linear_combination (-6 * Dx Q (x, t) * Dx (Dx Q) (x, t)) * hσ

theorem mainAux : ∀ q : ℝ → ℝ → ℝ,
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => q p.1 p.2) → IsMKdV q →
    IsKdV (fun x t => q x t ^ 2 - dx q x t) ∧ IsKdV (fun x t => q x t ^ 2 + dx q x t) := by
  intro q hq hM
  refine ⟨?_, ?_⟩
  · have := kdv_sigma q hq hM (-1) (by norm_num)
    have e : (fun x t => q x t ^ 2 - dx q x t) = fun x t => q x t ^ 2 + (-1) * dx q x t := by
      funext x t; ring
    rw [e]; exact this
  · have := kdv_sigma q hq hM 1 (by norm_num)
    have e : (fun x t => q x t ^ 2 + dx q x t) = fun x t => q x t ^ 2 + 1 * dx q x t := by
      funext x t; ring
    rw [e]; exact this


end OMA.S_arxiv_1905_03369

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_03369.main := OMA.S_arxiv_1905_03369.mainAux
