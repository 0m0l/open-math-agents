import OMAStatements.S_mo_315929

open OMA.S_mo_315929

lemma pd_zero' {n : ℕ} (i : Fin n) (x : Fin n → ℝ) : pd (fun _ => (0 : ℝ)) i x = 0 := by
  simp [pd]

lemma aff_pd2_zero {n : ℕ} (f : (Fin n → ℝ) → ℝ) (a : ℝ) (L : (Fin n → ℝ) →L[ℝ] ℝ)
    (hf : ∀ z, f z = a + L z) (i j : Fin n) (x : Fin n → ℝ) :
    pd (fun y => pd f j y) i x = 0 := by
  have hfd : ∀ y, fderiv ℝ f y = L := by
    intro y
    have : f = fun z => a + L z := funext hf
    rw [this]
    rw [fderiv_const_add]
    exact L.fderiv
  have h1 : (fun y => pd f j y) = fun _ => L (Pi.single j 1) := by
    funext y
    simp only [pd, hfd]
  rw [h1]
  simp [pd]

noncomputable def flatX {n : ℕ} (p : Fin n × Fin (n + 1)) (x : Fin n → ℝ) : Fin n → ℝ :=
  Pi.single p.1 ((Fin.cons (1 : ℝ) x : Fin (n + 1) → ℝ) p.2)

lemma flatX_affine {n : ℕ} (p : Fin n × Fin (n + 1)) :
    IsAffineVF (fun _ _ _ _ => (0 : ℝ)) Set.univ (flatX p) := by
  have hcomp : ∀ k : Fin n, ∃ (a : ℝ) (L : (Fin n → ℝ) →L[ℝ] ℝ),
      ∀ z, flatX p z k = a + L z := by
    intro k
    obtain ⟨k0, l⟩ := p
    by_cases hk : k = k0
    · subst hk
      refine Fin.cases ?_ ?_ l
      · exact ⟨1, 0, by intro z; simp [flatX]⟩
      · intro j
        exact ⟨0, ContinuousLinearMap.proj j, by intro z; simp [flatX]⟩
    · exact ⟨0, 0, by intro z; simp [flatX, hk]⟩
  refine ⟨?_, ?_⟩
  · rw [contDiffOn_univ, contDiff_pi]
    intro k
    obtain ⟨a, L, h⟩ := hcomp k
    have : (fun z => flatX p z k) = fun z => a + L z := funext h
    rw [this]
    exact contDiff_const.add L.contDiff
  · intro x _ i j k
    obtain ⟨a, L, h⟩ := hcomp k
    have := aff_pd2_zero (fun z => flatX p z k) a L h i j x
    simp [this, pd_zero']

theorem flat_part (n : ℕ) :
    (∃ (X : Fin (n * (n + 1)) → (Fin n → ℝ) → Fin n → ℝ),
        (∀ m, IsAffineVF (fun _ _ _ _ => 0) Set.univ (X m)) ∧
        (∀ c : Fin (n * (n + 1)) → ℝ, (∀ x, ∑ m, c m • X m x = 0) → c = 0)) := by
  refine ⟨fun m => flatX (finProdFinEquiv.symm m), fun m => flatX_affine _, ?_⟩
  intro c hc
  have hc' : ∀ x, ∑ p : Fin n × Fin (n + 1), (c (finProdFinEquiv p)) • flatX p x = 0 := by
    intro x
    have := hc x
    rw [← Equiv.sum_comp finProdFinEquiv] at this
    simpa using this
  have key : ∀ (x : Fin n → ℝ) (k : Fin n),
      ∑ l : Fin (n + 1), c (finProdFinEquiv (k, l)) * (Fin.cons (1 : ℝ) x : Fin (n + 1) → ℝ) l = 0 := by
    intro x k
    have := congrFun (hc' x) k
    simp only [Finset.sum_apply, Pi.smul_apply, flatX, smul_eq_mul, Pi.zero_apply] at this
    rw [Fintype.sum_prod_type] at this
    rw [Finset.sum_eq_single k] at this
    · simpa [Pi.single_apply] using this
    · intro k' _ hk'
      simp [Ne.symm hk']
    · intro h
      exact absurd (Finset.mem_univ k) h
  have h0 : ∀ k : Fin n, c (finProdFinEquiv (k, 0)) = 0 := by
    intro k
    have := key 0 k
    rw [Fin.sum_univ_succ] at this
    simpa using this
  have h1 : ∀ (k j : Fin n), c (finProdFinEquiv (k, j.succ)) = 0 := by
    intro k j
    have := key (Pi.single j 1) k
    rw [Fin.sum_univ_succ] at this
    simp only [Fin.cons_zero, Fin.cons_succ, mul_one, h0 k, zero_add] at this
    simpa [Pi.single_apply] using this
  funext m
  obtain ⟨⟨k, l⟩, rfl⟩ := finProdFinEquiv.surjective m
  refine Fin.cases ?_ ?_ l
  · exact h0 k
  · intro j
    exact h1 k j


abbrev JJ (n : ℕ) := Fin n ⊕ (Fin n × Fin n)

noncomputable def jet {n : ℕ} (X : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) : JJ n → ℝ :=
  Sum.elim (fun k => X x k) (fun jk => pd (fun y => X y jk.2) jk.1 x)

noncomputable def Wl {n : ℕ} (Γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ) (x : Fin n → ℝ)
    (ψ : JJ n → ℝ) (i j k : Fin n) : ℝ :=
  ∑ l, ψ (Sum.inl l) * pd (fun y => Γ y k i j) l x - ∑ l, Γ x l i j * ψ (Sum.inr (l, k))
    + ∑ l, Γ x k l j * ψ (Sum.inr (i, l)) + ∑ l, Γ x k i l * ψ (Sum.inr (j, l))

noncomputable def Dj {n : ℕ} (Γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ) (x v : Fin n → ℝ)
    (ψ : JJ n → ℝ) : JJ n → ℝ :=
  Sum.elim (fun k => ∑ j, v j * ψ (Sum.inr (j, k)))
    (fun jk => ∑ i, v i * -(Wl Γ x ψ i jk.1 jk.2))

lemma sum_exch {n N : ℕ} (a : Fin N → ℝ) (f : Fin N → Fin n → ℝ) (g : Fin n → ℝ) :
    ∑ l, (∑ m, a m * f m l) * g l = ∑ m, a m * ∑ l, f m l * g l := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => by ring

lemma sum_exch' {n N : ℕ} (a : Fin N → ℝ) (f : Fin N → Fin n → ℝ) (g : Fin n → ℝ) :
    ∑ l, g l * (∑ m, a m * f m l) = ∑ m, a m * ∑ l, g l * f m l := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => by ring

lemma Wl_lin {n N : ℕ} (Γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ) (x : Fin n → ℝ)
    (a : Fin N → ℝ) (ψ : Fin N → JJ n → ℝ) (i j k : Fin n) :
    Wl Γ x (fun c => ∑ m, a m * ψ m c) i j k = ∑ m, a m * Wl Γ x (ψ m) i j k := by
  unfold Wl
  rw [sum_exch a (fun m l => ψ m (Sum.inl l)) (fun l => pd (fun y => Γ y k i j) l x),
    sum_exch' a (fun m l => ψ m (Sum.inr (l, k))) (fun l => Γ x l i j),
    sum_exch' a (fun m l => ψ m (Sum.inr (i, l))) (fun l => Γ x k l j),
    sum_exch' a (fun m l => ψ m (Sum.inr (j, l))) (fun l => Γ x k i l)]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]

lemma Dj_lin {n N : ℕ} (Γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ) (x v : Fin n → ℝ)
    (a : Fin N → ℝ) (ψ : Fin N → JJ n → ℝ) :
    Dj Γ x v (fun c => ∑ m, a m * ψ m c) = fun c => ∑ m, a m * Dj Γ x v (ψ m) c := by
  funext c
  rcases c with k | ⟨j, k⟩
  · simp only [Dj, Sum.elim_inl]
    rw [sum_exch' a (fun m l => ψ m (Sum.inr (l, k))) v]
  · simp only [Dj, Sum.elim_inr]
    simp only [Wl_lin]
    have h := sum_exch' a (fun m i => -Wl Γ x (ψ m) i j k) v
    simpa [mul_neg, Finset.sum_neg_distrib] using h

lemma pd_decomp {n : ℕ} (L : (Fin n → ℝ) →L[ℝ] ℝ) (v : Fin n → ℝ) :
    L v = ∑ j, v j * L (Pi.single j 1) := by
  have := LinearMap.pi_apply_eq_sum_univ (L : (Fin n → ℝ) →ₗ[ℝ] ℝ) v
  simp only [ContinuousLinearMap.coe_coe, smul_eq_mul] at this
  rw [this]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 2
  funext i
  simp [Pi.single_apply, eq_comm]

lemma hasDerivAt_line {n : ℕ} (f : (Fin n → ℝ) → ℝ) (q v : Fin n → ℝ) (t : ℝ)
    (hf : DifferentiableAt ℝ f (q + t • v)) :
    HasDerivAt (fun s : ℝ => f (q + s • v)) (∑ j, v j * pd f j (q + t • v)) t := by
  have h1 : HasDerivAt (fun s : ℝ => q + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add q
  have h2 := hf.hasFDerivAt.comp_hasDerivAt t h1
  rw [pd_decomp (fderiv ℝ f (q + t • v)) v] at h2
  exact h2

lemma diff_comp {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U) {X : (Fin n → ℝ) → Fin n → ℝ}
    (hX : ContDiffOn ℝ 2 X U) {x : Fin n → ℝ} (hx : x ∈ U) (k : Fin n) :
    ContDiffAt ℝ 2 (fun z => X z k) x :=
  ((contDiffOn_pi.1 hX k)).contDiffAt (hU.mem_nhds hx)

lemma diff_pd {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U) {X : (Fin n → ℝ) → Fin n → ℝ}
    (hX : ContDiffOn ℝ 2 X U) {x : Fin n → ℝ} (hx : x ∈ U) (j k : Fin n) :
    DifferentiableAt ℝ (fun y => pd (fun z => X z k) j y) x := by
  have h := diff_comp hU hX hx k
  have h2 : ContDiffAt ℝ 1 (fderiv ℝ (fun z => X z k)) x := h.fderiv_right (by norm_num)
  have h3 : DifferentiableAt ℝ (fun y => fderiv ℝ (fun z => X z k) y (Pi.single j 1)) x :=
    (h2.clm_apply contDiffAt_const).differentiableAt one_ne_zero
  exact h3

lemma jet_hasDerivAt {n : ℕ} {Γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ}
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) {X : (Fin n → ℝ) → Fin n → ℝ}
    (hX : IsAffineVF Γ U X) (q v : Fin n → ℝ) {t : ℝ} (hp : q + t • v ∈ U) (c : JJ n) :
    HasDerivAt (fun s : ℝ => jet X (q + s • v) c)
      (Dj Γ (q + t • v) v (jet X (q + t • v)) c) t := by
  rcases c with k | ⟨j, k⟩
  · simp only [jet, Dj, Sum.elim_inl, Sum.elim_inr]
    exact hasDerivAt_line (fun z => X z k) q v t ((diff_comp hU hX.1 hp k).differentiableAt (by norm_num))
  · simp only [jet, Dj, Sum.elim_inr]
    have h := hasDerivAt_line (fun y => pd (fun z => X z k) j y) q v t (diff_pd hU hX.1 hp j k)
    have heq : ∀ i, pd (fun y => pd (fun z => X z k) j y) i (q + t • v) =
        -(Wl Γ (q + t • v) (jet X (q + t • v)) i j k) := by
      intro i
      have := hX.2 _ hp i j k
      simp only [Wl, jet, Sum.elim_inl, Sum.elim_inr]
      linarith
    simp only [heq] at h
    exact h

lemma sum_mul_bound {n : ℕ} (a b : Fin n → ℝ) (A B : ℝ) (hA : 0 ≤ A)
    (ha : ∀ l, |a l| ≤ A) (hb : ∀ l, |b l| ≤ B) : |∑ l, a l * b l| ≤ n * (A * B) := by
  calc |∑ l, a l * b l| ≤ ∑ l, |a l * b l| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l : Fin n, A * B := by
      refine Finset.sum_le_sum fun l _ => ?_
      rw [abs_mul]
      exact mul_le_mul (ha l) (hb l) (abs_nonneg _) hA
    _ = n * (A * B) := by simp

lemma Wl_bound {n : ℕ} (Γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ) (x : Fin n → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hΓ : ∀ k i j, |Γ x k i j| ≤ M)
    (hdΓ : ∀ k i j l, |pd (fun y => Γ y k i j) l x| ≤ M) (ψ : JJ n → ℝ) (i j k : Fin n) :
    |Wl Γ x ψ i j k| ≤ 4 * n * M * ‖ψ‖ := by
  have hψ : ∀ c, |ψ c| ≤ ‖ψ‖ := fun c => by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm ψ c
  have hn : 0 ≤ ‖ψ‖ := norm_nonneg _
  have h1 := sum_mul_bound (fun l => ψ (Sum.inl l)) (fun l => pd (fun y => Γ y k i j) l x) ‖ψ‖ M
    hn (fun l => hψ _) (fun l => hdΓ k i j l)
  have h2 := sum_mul_bound (fun l => Γ x l i j) (fun l => ψ (Sum.inr (l, k))) M ‖ψ‖
    hM (fun l => hΓ _ _ _) (fun l => hψ _)
  have h3 := sum_mul_bound (fun l => Γ x k l j) (fun l => ψ (Sum.inr (i, l))) M ‖ψ‖
    hM (fun l => hΓ _ _ _) (fun l => hψ _)
  have h4 := sum_mul_bound (fun l => Γ x k i l) (fun l => ψ (Sum.inr (j, l))) M ‖ψ‖
    hM (fun l => hΓ _ _ _) (fun l => hψ _)
  unfold Wl
  have := abs_add_le (∑ l, ψ (Sum.inl l) * pd (fun y => Γ y k i j) l x - ∑ l, Γ x l i j * ψ (Sum.inr (l, k)) + ∑ l, Γ x k l j * ψ (Sum.inr (i, l))) (∑ l, Γ x k i l * ψ (Sum.inr (j, l)))
  have := abs_add_le (∑ l, ψ (Sum.inl l) * pd (fun y => Γ y k i j) l x - ∑ l, Γ x l i j * ψ (Sum.inr (l, k))) (∑ l, Γ x k l j * ψ (Sum.inr (i, l)))
  have := abs_sub (∑ l, ψ (Sum.inl l) * pd (fun y => Γ y k i j) l x) (∑ l, Γ x l i j * ψ (Sum.inr (l, k)))
  nlinarith

lemma Dj_bound {n : ℕ} (Γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ) (x v : Fin n → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hΓ : ∀ k i j, |Γ x k i j| ≤ M)
    (hdΓ : ∀ k i j l, |pd (fun y => Γ y k i j) l x| ≤ M) (ψ : JJ n → ℝ) :
    ‖Dj Γ x v ψ‖ ≤ (n * ‖v‖ * (1 + 4 * n * M)) * ‖ψ‖ := by
  have hψ : ∀ c, |ψ c| ≤ ‖ψ‖ := fun c => by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm ψ c
  have hv : ∀ i, |v i| ≤ ‖v‖ := fun c => by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm v c
  have hn : 0 ≤ ‖ψ‖ := norm_nonneg _
  have hvn : 0 ≤ ‖v‖ := norm_nonneg _
  have hK : 0 ≤ (n * ‖v‖ * (1 + 4 * n * M)) * ‖ψ‖ := by positivity
  rw [pi_norm_le_iff_of_nonneg hK]
  intro c
  rcases c with k | ⟨j, k⟩
  · simp only [Dj, Sum.elim_inl, Real.norm_eq_abs]
    have := sum_mul_bound v (fun l => ψ (Sum.inr (l, k))) ‖v‖ ‖ψ‖ hvn hv (fun l => hψ _)
    have h4 : 0 ≤ (n : ℝ) * ‖v‖ * (4 * n * M) * ‖ψ‖ := by positivity
    nlinarith
  · simp only [Dj, Sum.elim_inr, Real.norm_eq_abs]
    have hW : ∀ i, |-(Wl Γ x ψ i j k)| ≤ 4 * n * M * ‖ψ‖ := fun i => by
      rw [abs_neg]; exact Wl_bound Γ x M hM hΓ hdΓ ψ i j k
    have := sum_mul_bound v (fun i => -(Wl Γ x ψ i j k)) ‖v‖ (4 * n * M * ‖ψ‖) hvn hv hW
    have h4 : 0 ≤ (n : ℝ) * ‖v‖ * ‖ψ‖ := by positivity
    nlinarith

lemma term_le_sum3 {n : ℕ} (f : Fin n → Fin n → Fin n → ℝ) (hf : ∀ k i j, 0 ≤ f k i j)
    (k i j : Fin n) : f k i j ≤ ∑ k, ∑ i, ∑ j, f k i j := by
  have h1 : f k i j ≤ ∑ j, f k i j :=
    Finset.single_le_sum (f := fun j => f k i j) (fun j _ => hf k i j) (Finset.mem_univ j)
  have h2 : ∑ j, f k i j ≤ ∑ i, ∑ j, f k i j :=
    Finset.single_le_sum (f := fun i => ∑ j, f k i j)
      (fun i _ => Finset.sum_nonneg fun j _ => hf k i j) (Finset.mem_univ i)
  have h3 : ∑ i, ∑ j, f k i j ≤ ∑ k, ∑ i, ∑ j, f k i j :=
    Finset.single_le_sum (f := fun k => ∑ i, ∑ j, f k i j)
      (fun k _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hf k i j)
      (Finset.mem_univ k)
  linarith

lemma local_zero {n N : ℕ} {Γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ}
    {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (hΓ : ∀ k i j, ContDiffOn ℝ 1 (fun x => Γ x k i j) U)
    (X : Fin N → (Fin n → ℝ) → Fin n → ℝ) (hX : ∀ m, IsAffineVF Γ U (X m)) (a : Fin N → ℝ)
    {q : Fin n → ℝ} (hq : q ∈ U) (h0 : ∀ c, ∑ m, a m * jet (X m) q c = 0) :
    ∃ r > 0, Metric.ball q r ⊆ U ∧ ∀ y ∈ Metric.ball q r, ∀ c, ∑ m, a m * jet (X m) y c = 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU q hq
  have hr : 0 < ε / 2 := half_pos hε
  have hcl : Metric.closedBall q (ε / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hcont2 : ∀ k i j l, ContinuousOn (fun x => pd (fun y => Γ y k i j) l x) U := by
    intro k i j l
    have := (hΓ k i j).continuousOn_fderiv_of_isOpen hU le_rfl
    exact this.clm_apply continuousOn_const
  have hG : ContinuousOn (fun x => ∑ k, ∑ i, ∑ j,
      (|Γ x k i j| + ∑ l, |pd (fun y => Γ y k i j) l x|)) U := by
    refine continuousOn_finsetSum _ fun k _ => continuousOn_finsetSum _ fun i _ =>
      continuousOn_finsetSum _ fun j _ => ?_
    exact ((hΓ k i j).continuousOn.abs).add
      (continuousOn_finsetSum _ fun l _ => (hcont2 k i j l).abs)
  obtain ⟨M0, hM0⟩ := (isCompact_closedBall q (ε / 2)).exists_bound_of_continuousOn
    (hG.mono hcl)
  set M : ℝ := |M0| with hMdef
  have hM : 0 ≤ M := abs_nonneg _
  have hbd : ∀ x ∈ Metric.closedBall q (ε / 2), (∀ k i j, |Γ x k i j| ≤ M) ∧
      (∀ k i j l, |pd (fun y => Γ y k i j) l x| ≤ M) := by
    intro x hx
    have hGx : ∑ k, ∑ i, ∑ j, (|Γ x k i j| + ∑ l, |pd (fun y => Γ y k i j) l x|) ≤ M := by
      have := hM0 x hx
      rw [Real.norm_eq_abs] at this
      exact (le_abs_self _).trans (this.trans (le_abs_self _))
    have hterm := term_le_sum3 (fun k i j => |Γ x k i j| + ∑ l, |pd (fun y => Γ y k i j) l x|)
      (fun k i j => by positivity)
    refine ⟨fun k i j => ?_, fun k i j l => ?_⟩
    · have h2 := hterm k i j
      have h3 : 0 ≤ ∑ l, |pd (fun y => Γ y k i j) l x| := Finset.sum_nonneg fun l _ => abs_nonneg _
      linarith
    · have h1 : |pd (fun y => Γ y k i j) l x| ≤ ∑ l, |pd (fun y => Γ y k i j) l x| :=
        Finset.single_le_sum (f := fun l => |pd (fun y => Γ y k i j) l x|)
          (fun l _ => abs_nonneg _) (Finset.mem_univ l)
      have h2 := hterm k i j
      linarith [abs_nonneg (Γ x k i j)]
  refine ⟨ε / 2, hr, (Metric.ball_subset_ball (by linarith)).trans hball, ?_⟩
  intro y hy
  set v : Fin n → ℝ := y - q with hv
  have hvn : ‖v‖ < ε / 2 := by
    have := Metric.mem_ball.1 hy
    rwa [dist_eq_norm] at this
  have hp : ∀ t ∈ Set.Icc (0 : ℝ) 1, q + t • v ∈ Metric.closedBall q (ε / 2) := by
    intro t ht
    rw [Metric.mem_closedBall, dist_eq_norm]
    simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    nlinarith [norm_nonneg v, ht.1, ht.2]
  let φ : ℝ → (JJ n → ℝ) := fun t c => ∑ m, a m * jet (X m) (q + t • v) c
  have hφ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt φ (Dj Γ (q + t • v) v (φ t)) t := by
    intro t ht
    rw [hasDerivAt_pi]
    intro c
    have hmem : q + t • v ∈ U := hcl (hp t ht)
    have hsum : HasDerivAt (fun s : ℝ => ∑ m, a m * jet (X m) (q + s • v) c)
        (∑ m, a m * Dj Γ (q + t • v) v (jet (X m) (q + t • v)) c) t :=
      HasDerivAt.fun_sum fun m _ => (jet_hasDerivAt hU (hX m) q v hmem c).const_mul (a m)
    have hlin := congrFun (Dj_lin Γ (q + t • v) v a (fun m => jet (X m) (q + t • v))) c
    rw [show Dj Γ (q + t • v) v (φ t) c = ∑ m, a m * Dj Γ (q + t • v) v (jet (X m) (q + t • v)) c
      from hlin]
    exact hsum
  have hzero : ∀ t ∈ Set.Icc (0 : ℝ) 1, φ t = 0 := by
    refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (f := φ) (f' := fun t => Dj Γ (q + t • v) v (φ t))
      (K := n * ‖v‖ * (1 + 4 * n * M)) (a := 0) (b := 1) ?_ ?_ ?_ ?_
    · exact fun t ht => (hφ t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hφ t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt
    · funext c
      simp only [φ, zero_smul, add_zero]
      exact h0 c
    · intro t ht
      obtain ⟨hb1, hb2⟩ := hbd _ (hp t (Set.Ico_subset_Icc_self ht))
      exact Dj_bound Γ (q + t • v) v M hM hb1 hb2 (φ t)
  intro c
  have := congrFun (hzero 1 ⟨zero_le_one, le_rfl⟩) c
  simp only [φ, one_smul, hv, add_sub_cancel] at this
  exact this

lemma jet_continuousOn {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {X : (Fin n → ℝ) → Fin n → ℝ} (hX : ContDiffOn ℝ 2 X U) (c : JJ n) :
    ContinuousOn (fun x => jet X x c) U := by
  rcases c with k | ⟨j, k⟩
  · exact (contDiffOn_pi.1 hX k).continuousOn
  · have := (contDiffOn_pi.1 hX k).continuousOn_fderiv_of_isOpen hU (by norm_num)
    exact this.clm_apply continuousOn_const

lemma global_zero {n N : ℕ} {Γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ}
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) (hconn : IsPreconnected U)
    (hΓ : ∀ k i j, ContDiffOn ℝ 1 (fun x => Γ x k i j) U)
    (X : Fin N → (Fin n → ℝ) → Fin n → ℝ) (hX : ∀ m, IsAffineVF Γ U (X m)) (a : Fin N → ℝ)
    {p0 : Fin n → ℝ} (hp0 : p0 ∈ U) (h0 : ∀ c, ∑ m, a m * jet (X m) p0 c = 0) :
    ∀ y ∈ U, ∀ c, ∑ m, a m * jet (X m) y c = 0 := by
  let Z : Set (Fin n → ℝ) := {x | x ∈ U ∧ ∀ c, ∑ m, a m * jet (X m) x c = 0}
  have hcont : ∀ c, ContinuousOn (fun x => ∑ m, a m * jet (X m) x c) U := fun c =>
    continuousOn_finsetSum _ fun m _ => continuousOn_const.mul (jet_continuousOn hU (hX m).1 c)
  have hloc : ∀ x ∈ Z, x ∈ interior Z := by
    intro x hx
    obtain ⟨r, hr, hsub, hz⟩ := local_zero hU hΓ X hX a hx.1 hx.2
    have hb : Metric.ball x r ⊆ Z := fun y hy => ⟨hsub hy, hz y hy⟩
    exact interior_maximal hb Metric.isOpen_ball (Metric.mem_ball_self hr)
  have hsub : U ⊆ interior Z := by
    refine hconn.subset_of_closure_inter_subset isOpen_interior ⟨p0, hp0, hloc p0 ⟨hp0, h0⟩⟩ ?_
    rintro x ⟨hxc, hxU⟩
    refine hloc x ⟨hxU, fun c => ?_⟩
    by_contra hne
    have hca : ContinuousAt (fun x => ∑ m, a m * jet (X m) x c) x :=
      (hcont c).continuousAt (hU.mem_nhds hxU)
    have hev := hca.eventually (isOpen_ne.mem_nhds hne)
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff_nhds.1 hxc _ hev
    exact hz1 ((interior_subset hz2).2 c)
  intro y hy c
  exact (interior_subset (hsub hy)).2 c

theorem upper_part (n : ℕ) (U : Set (Fin n → ℝ))
    (Γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ)
    (hU : IsOpen U) (hconn : IsPreconnected U) (hΓ : ∀ k i j, ContDiffOn ℝ 1 (fun x => Γ x k i j) U)
    (N : ℕ) (X : Fin N → (Fin n → ℝ) → Fin n → ℝ) (hX : ∀ m, IsAffineVF Γ U (X m))
    (hind : ∀ c : Fin N → ℝ, (∀ x ∈ U, ∑ m, c m • X m x = 0) → c = 0) : N ≤ n * (n + 1) := by
  by_contra hlt
  push Not at hlt
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hlt
  rcases U.eq_empty_or_nonempty with hempty | ⟨p0, hp0⟩
  · have := hind (fun _ => 1) (by intro x hx; rw [hempty] at hx; exact absurd hx (Set.notMem_empty x))
    have h2 := congrFun this ⟨0, hN⟩
    simp at h2
  · let T : (Fin N → ℝ) →ₗ[ℝ] (JJ n → ℝ) :=
      { toFun := fun a c => ∑ m, a m * jet (X m) p0 c
        map_add' := by
          intro a b
          funext c
          simp [add_mul, Finset.sum_add_distrib]
        map_smul' := by
          intro r a
          funext c
          simp [Finset.mul_sum, mul_assoc] }
    have hfr : Module.finrank ℝ (JJ n → ℝ) < Module.finrank ℝ (Fin N → ℝ) := by
      rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card]
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      nlinarith
    have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := T) hfr
    obtain ⟨a, haker, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have hTa : ∀ c, ∑ m, a m * jet (X m) p0 c = 0 := fun c => congrFun (LinearMap.mem_ker.1 haker) c
    have hall := global_zero hU hconn hΓ X hX a hp0 hTa
    apply ha0
    apply hind a
    intro x hx
    funext k
    have := hall x hx (Sum.inl k)
    simpa [jet, Finset.sum_apply] using this

theorem OMA.solution : type_of% @OMA.S_mo_315929.main := by
  intro n
  refine ⟨?_, flat_part n⟩
  intro U Γ hU hconn hΓ N X hX hind
  exact upper_part n U Γ hU hconn hΓ N X hX hind
