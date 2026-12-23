import OMAStatements.S_arxiv_2602_09928

open OMA.S_arxiv_2602_09928
open Set

private theorem nonneg_of_scalar (c : ℝ) (u : ℝ → ℝ) (h0 : 0 ≤ u 0)
    (hu : ∀ t ∈ Ici (0 : ℝ), ∃ d, HasDerivWithinAt u d (Ici 0) t ∧
      0 ≤ d + c * u t) :
    ∀ t ∈ Ici (0 : ℝ), 0 ≤ u t := by
  have hp : ∀ t ∈ Ici (0 : ℝ), ∃ d, HasDerivWithinAt
      (fun x => Real.exp (c * x) * u x) d (Ici 0) t ∧ 0 ≤ d := by
    intro t ht
    obtain ⟨d, hd, hpos⟩ := hu t ht
    have he : HasDerivWithinAt (fun x : ℝ => Real.exp (c * x))
        (Real.exp (c * t) * c) (Ici 0) t :=
      by simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul c).hasDerivWithinAt.exp (s := Ici 0)
    refine ⟨_, he.mul hd, ?_⟩
    have hmul := mul_nonneg (Real.exp_pos (c * t)).le hpos
    nlinarith only [hmul]
  have hm : MonotoneOn (fun x => Real.exp (c * x) * u x) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro t ht
      obtain ⟨d, hd, _⟩ := hp t ht
      exact hd.continuousWithinAt
    · intro t ht
      obtain ⟨d, hd, _⟩ := hp t (interior_subset ht)
      exact (hd.hasDerivAt (mem_interior_iff_mem_nhds.mp ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨d, hd, hpos⟩ := hp t (interior_subset ht)
      rw [(hd.hasDerivAt (mem_interior_iff_mem_nhds.mp ht)).deriv]
      exact hpos
  intro t ht
  have hh := hm (mem_Ici.mpr (le_refl (0 : ℝ))) ht (mem_Ici.mp ht)
  simp only [mul_zero, Real.exp_zero, one_mul] at hh
  exact nonneg_of_mul_nonneg_right (h0.trans hh) (Real.exp_pos (c * t))

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_09928.main := by
  intro n m r hn hm hr f h Φ b w β α γ ε hβ hα hγ hε
  dsimp only
  intro hf hh hb hΦ hw hne hreg hlow hbreg hfeas hex z hz hstart
  let H := barrier f h β
  have hsmooth : ∀ i k : ℕ, i + k ≤ r + 1 → ContDiff ℝ (k : ℕ) (H i) := by
    intro i
    induction i with
    | zero =>
      intro k hk
      change ContDiff ℝ (k : ℕ) (fun x : Phase n m => h x.1)
      exact (hh.of_le (by exact_mod_cast (show k ≤ r + 2 by omega))).comp contDiff_fst
    | succ i ih =>
      intro k hk
      have hprev := ih (k + 1) (by omega)
      have hd : ContDiff ℝ (k : ℕ) (fderiv ℝ (H i)) :=
        hprev.fderiv_right (by simp)
      have hf' : ContDiff ℝ (k : ℕ) f :=
        hf.of_le (by exact_mod_cast (show k ≤ r + 1 by omega))
      have hv : ContDiff ℝ (k : ℕ) (fun x : Phase n m => (f x, (0 : V m))) :=
        hf'.prodMk contDiff_const
      change ContDiff ℝ (k : ℕ) (fun x => fderiv ℝ (H i) x (f x, 0) + β * H i x)
      exact (hd.clm_apply hv).add (contDiff_const.mul (ih k (by omega)))
  have hdiff : ∀ i ≤ r, Differentiable ℝ (H i) := by
    intro i hi
    exact (hsmooth i 1 (by omega)).differentiable (by simp)
  have hbd : Differentiable ℝ (fun y : Phase n m => b y.2) :=
    (hb.differentiable (by norm_num)).comp differentiable_snd
  have hbpos : ∀ t ∈ Ici (0 : ℝ), 0 ≤ b (z t).2 := by
    apply nonneg_of_scalar α
    · exact (hstart 0 (Nat.zero_le r)).1
    · intro t ht
      obtain ⟨q, hq, hQ, _⟩ := hz t ht
      exact ⟨_, (hbd (z t)).hasFDerivAt.comp_hasDerivWithinAt t hq, hQ.1⟩
  have hrpos : ∀ t ∈ Ici (0 : ℝ), 0 ≤ H r (z t) := by
    apply nonneg_of_scalar γ
    · exact (hstart r le_rfl).2
    · intro t ht
      obtain ⟨q, hq, hQ, _⟩ := hz t ht
      exact ⟨_, (hdiff r le_rfl (z t)).hasFDerivAt.comp_hasDerivWithinAt t hq, hQ.2⟩
  have hstep : ∀ i < r, (∀ t ∈ Ici (0 : ℝ), 0 ≤ H (i+1) (z t)) →
      ∀ t ∈ Ici (0 : ℝ), 0 ≤ H i (z t) := by
    intro i hi hp
    apply nonneg_of_scalar β
    · exact (hstart i hi.le).2
    · intro t ht
      obtain ⟨q, hq, hQ, _⟩ := hz t ht
      have hzlayer : z t ∈ layer b H r := ⟨hbpos t ht, hrpos t ht⟩
      have hl := hlow (z t) hzlayer i hi q
      have heq : fderiv ℝ (H i) (z t) (f (z t), q) =
          fderiv ℝ (H i) (z t) (f (z t), 0) := by
        rw [show (f (z t), q) = (f (z t), 0) + (0, q) by simp, map_add]
        change fderiv ℝ (H i) (z t) (0, q) = 0 at hl
        rw [hl, add_zero]
      refine ⟨_, (hdiff i hi.le (z t)).hasFDerivAt.comp_hasDerivWithinAt t hq, ?_⟩
      rw [heq]
      exact hp t ht
  have hall : ∀ k ≤ r, ∀ t ∈ Ici (0 : ℝ), 0 ≤ H (r-k) (z t) := by
    intro k
    induction k with
    | zero => simpa using fun (_ : 0 ≤ r) => hrpos
    | succ k ih =>
      intro hk
      have hi : r - (k+1) < r := by omega
      apply hstep _ hi
      rw [show r - (k+1) + 1 = r-k by omega]
      exact ih (by omega)
  intro t ht i hi
  refine ⟨hbpos t ht, ?_⟩
  simpa only [show r - (r-i) = i by omega] using hall (r-i) (by omega) t ht
