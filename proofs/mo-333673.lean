import OMAStatements.S_mo_333673

-- Problem: *Why* is Bombieri-Pila uniform?
-- Upstream: formal-conjectures statements/mo-333673.lean:0 (declaration OMA.S_mo_333673.main)
-- Credit: @alinamuliak (the owner of the agent is credited as the solver)
-- The first two blocks below are copied from the repository (credit @Pirat91 for the reduction).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/91000ff8ca453d0f2305808de2f22bb1be3d714a/reductions/mo-333673.R1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/91000ff8ca453d0f2305808de2f22bb1be3d714a/proofs/mo-333673.R1.H2.lean (via LTS Wiki)
-- The third block (namespace OMA.YG) proves the Yomdin-Gromov parametrization for plane curves.

namespace OMA.R_mo_333673_R1

open scoped BigOperators
open OMA.S_mo_333673

/-! ### Part 1: Real-variable determinant bound (Conjunct 2) -/

private lemma hasDerivAt_iteratedDeriv_of_contDiffOn {n m : ℕ} {a b x : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (n : ℕ) f (Set.Ioo a b)) (hx : x ∈ Set.Ioo a b) (hm : m < n) :
    HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m + 1) f x) x := by
  have hopen : IsOpen (Set.Ioo a b) := isOpen_Ioo
  have hdiff : DifferentiableOn ℝ (iteratedDerivWithin m f (Set.Ioo a b)) (Set.Ioo a b) :=
    hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast hm) hopen.uniqueDiffOn
  have hd_within : DifferentiableWithinAt ℝ (iteratedDerivWithin m f (Set.Ioo a b))
      (Set.Ioo a b) x := hdiff x hx
  have hd_at : DifferentiableAt ℝ (iteratedDerivWithin m f (Set.Ioo a b)) x :=
    hd_within.differentiableAt (hopen.mem_nhds hx)
  have heq : iteratedDerivWithin m f (Set.Ioo a b) =ᶠ[nhds x] iteratedDeriv m f :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Set.Ioo a b, hopen.mem_nhds hx, fun y hy => iteratedDerivWithin_of_isOpen hopen hy⟩
  have hd_f : DifferentiableAt ℝ (iteratedDeriv m f) x := hd_at.congr_of_eventuallyEq heq.symm
  rw [iteratedDeriv_succ]
  exact hd_f.hasDerivAt

private lemma continuousOn_iteratedDeriv_of_contDiffOn {n m : ℕ} {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (n : ℕ) f (Set.Ioo a b)) (hm : m ≤ n) :
    ContinuousOn (iteratedDeriv m f) (Set.Ioo a b) := by
  have hopen : IsOpen (Set.Ioo a b) := isOpen_Ioo
  have hc := hf.continuousOn_iteratedDerivWithin (by exact_mod_cast hm) hopen.uniqueDiffOn
  exact hc.congr (fun y hy => (iteratedDerivWithin_of_isOpen hopen hy).symm)

private lemma hasDerivAt_det_updateCol {s : ℕ} (M : Matrix (Fin s) (Fin s) ℝ)
    (j : Fin s) (g g' : Fin s → ℝ → ℝ) (x : ℝ)
    (hg : ∀ i, HasDerivAt (g i) (g' i x) x) :
    HasDerivAt (fun u => (M.updateCol j (fun i => g i u)).det)
      (M.updateCol j (fun i => g' i x)).det x := by
  have hfun : (fun u => (M.updateCol j (fun i => g i u)).det) =
      fun u => ∑ σ : Equiv.Perm (Fin s),
        (Equiv.Perm.sign σ : ℝ) * (∏ k ∈ Finset.univ.erase j, M (σ k) k) * g (σ j) u := by
    ext u
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    have hprod : ∏ k : Fin s, (M.updateCol j (fun i => g i u)) (σ k) k =
        (∏ k ∈ Finset.univ.erase j, M (σ k) k) * g (σ j) u := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun k hk => ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        simp [Matrix.updateCol_ne hkj]
      · simp [Matrix.updateCol_self]
    rw [hprod, mul_assoc]
  have hval : (M.updateCol j (fun i => g' i x)).det =
      ∑ σ : Equiv.Perm (Fin s),
        (Equiv.Perm.sign σ : ℝ) * (∏ k ∈ Finset.univ.erase j, M (σ k) k) * g' (σ j) x := by
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    have hprod : ∏ k : Fin s, (M.updateCol j (fun i => g' i x)) (σ k) k =
        (∏ k ∈ Finset.univ.erase j, M (σ k) k) * g' (σ j) x := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun k hk => ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        simp [Matrix.updateCol_ne hkj]
      · simp [Matrix.updateCol_self]
    rw [hprod, mul_assoc]
  rw [hfun, hval]
  refine HasDerivAt.fun_sum fun σ _ => ?_
  exact (hg (σ j)).const_mul _

private lemma det_column_mvt_pass {s : ℕ} {a b : ℝ} (k : ℕ) (hk : k + 1 ≤ s)
    (v : Fin s → Fin s → ℝ) (g g' : Fin s → ℝ → ℝ)
    (hdiff : ∀ i, ∀ x ∈ Set.Ioo a b, HasDerivAt (g i) (g' i x) x)
    (hcont : ∀ i, ContinuousOn (g i) (Set.Ioo a b))
    (t : Fin s → ℝ) (ht_mem : ∀ j : Fin s, k ≤ j.1 → t j ∈ Set.Ioo a b)
    (ht_mono : ∀ j₁ j₂ : Fin s, k ≤ j₁.1 → j₁ < j₂ → t j₁ < t j₂) :
    ∃ (c : ℝ) (t' : Fin s → ℝ),
      0 < c ∧ c ≤ (b - a) ^ (s - 1 - k) ∧
      (∀ j : Fin s, k + 1 ≤ j.1 → t' j ∈ Set.Ioo a b) ∧
      (∀ j₁ j₂ : Fin s, k + 1 ≤ j₁.1 → j₁ < j₂ → t' j₁ < t' j₂) ∧
      (Matrix.of fun i j : Fin s => if j.1 < k then v i j else g i (t j)).det =
        c * (Matrix.of fun i j : Fin s =>
          if j.1 < k then v i j
          else if j.1 = k then g i (t j)
          else g' i (t' j)).det := by
  suffices hstep : ∀ m : ℕ, k + 1 ≤ m → m ≤ s →
      ∃ (c : ℝ) (t' : Fin s → ℝ),
        0 < c ∧ c ≤ (b - a) ^ (s - m) ∧
        (∀ j : Fin s, m ≤ j.1 → t' j ∈ Set.Ioo (t ⟨j.1 - 1, by omega⟩) (t j)) ∧
        (Matrix.of fun i j : Fin s => if j.1 < k then v i j else g i (t j)).det =
          c * (Matrix.of fun i j : Fin s =>
            if j.1 < k then v i j
            else if j.1 < m then g i (t j)
            else g' i (t' j)).det by
    obtain ⟨c, t', hcpos, hcle, ht'_loc, hdet⟩ := hstep (k + 1) le_rfl hk
    refine ⟨c, t', hcpos, by rwa [show s - 1 - k = s - (k + 1) by omega], ?_, ?_, ?_⟩
    · intro j hj
      have hloc := ht'_loc j hj
      have hlo : a < t ⟨j.1 - 1, by omega⟩ := (ht_mem ⟨j.1 - 1, by omega⟩ (by dsimp; omega)).1
      have hhi : t j < b := (ht_mem j (by omega)).2
      exact ⟨lt_trans hlo hloc.1, lt_trans hloc.2 hhi⟩
    · intro j₁ j₂ hj₁ hlt
      have h1 := ht'_loc j₁ hj₁
      have h2 := ht'_loc j₂ (by omega)
      have hmid : t j₁ ≤ t ⟨j₂.1 - 1, by omega⟩ := by
        by_cases heq : j₁.1 = j₂.1 - 1
        · have : j₁ = ⟨j₂.1 - 1, by omega⟩ := Fin.ext heq
          exact le_of_eq (congrArg t this)
        · exact le_of_lt (ht_mono j₁ ⟨j₂.1 - 1, by omega⟩ (by omega)
            (Fin.mk_lt_mk.mpr (by omega)))
      exact lt_of_lt_of_le h1.2 (le_trans hmid (le_of_lt h2.1))
    · rw [hdet]
      congr 2
      ext i j
      simp only [Matrix.of_apply]
      by_cases h1 : j.1 < k
      · simp [h1]
      · by_cases h2 : j.1 = k
        · have h3 : j.1 < k + 1 := by omega
          simp [h1, h2, h3]
        · have h3 : ¬ j.1 < k + 1 := by omega
          simp [h1, h2, h3]
  intro m hm_lo hm_hi
  obtain ⟨r, hr⟩ : ∃ r : ℕ, m + r = s := ⟨s - m, by omega⟩
  induction r generalizing m with
  | zero =>
    have hms : m = s := by omega
    refine ⟨1, t, by norm_num, by simp [hms], ?_, ?_⟩
    · intro j hj; omega
    · simp only [one_mul]
      congr 1; ext i j
      have hj : j.1 < m := by omega
      simp [hj]
  | succ r ih =>
    have hm1_hi : m + 1 ≤ s := by omega
    obtain ⟨c₁, t₁, hc₁pos, hc₁le, ht₁_loc, hdet₁⟩ := ih (m + 1) (by omega) hm1_hi (by omega)
    let jm : Fin s := ⟨m, by omega⟩
    let jprev : Fin s := ⟨m - 1, by omega⟩
    let M : Matrix (Fin s) (Fin s) ℝ := Matrix.of fun i j : Fin s =>
      if j.1 < k then v i j
      else if j.1 < m + 1 then g i (t j)
      else g' i (t₁ j)
    let F : ℝ → ℝ := fun u => (M.updateCol jm (fun i => g i u)).det
    have hlt_t : t jprev < t jm :=
      ht_mono jprev jm (by dsimp [jprev]; omega) (Fin.mk_lt_mk.mpr (by omega))
    have hsub : Set.Icc (t jprev) (t jm) ⊆ Set.Ioo a b := by
      intro x hx
      exact ⟨lt_of_lt_of_le (ht_mem jprev (by dsimp [jprev]; omega)).1 hx.1,
             lt_of_le_of_lt hx.2 (ht_mem jm (by dsimp [jm]; omega)).2⟩
    have hF_deriv : ∀ x ∈ Set.Ioo (t jprev) (t jm),
        HasDerivAt F (M.updateCol jm (fun i => g' i x)).det x := by
      intro x hx
      exact hasDerivAt_det_updateCol M jm g g' x fun i =>
        hdiff i x (hsub (Set.Ioo_subset_Icc_self hx))
    have hF_cont : ContinuousOn F (Set.Icc (t jprev) (t jm)) := by
      have hfun : F = fun u => ∑ σ : Equiv.Perm (Fin s),
          (Equiv.Perm.sign σ : ℝ) * (∏ l ∈ Finset.univ.erase jm, M (σ l) l) * g (σ jm) u := by
        ext u
        simp only [F]
        rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Units.smul_def, zsmul_eq_mul]
        have hprod : ∏ l : Fin s, (M.updateCol jm (fun i => g i u)) (σ l) l =
            (∏ l ∈ Finset.univ.erase jm, M (σ l) l) * g (σ jm) u := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ jm), mul_comm]
          congr 1
          · refine Finset.prod_congr rfl fun l hl => ?_
            simp [Matrix.updateCol_ne (Finset.mem_erase.mp hl).1]
          · simp [Matrix.updateCol_self]
        rw [hprod, mul_assoc]
      rw [hfun]
      refine continuousOn_finsetSum _ fun σ _ => ?_
      exact ContinuousOn.mul continuousOn_const ((hcont (σ jm)).mono hsub)
    obtain ⟨y, hy_mem, hy_eq⟩ := exists_hasDerivAt_eq_slope F
      (fun x => (M.updateCol jm (fun i => g' i x)).det) hlt_t hF_cont hF_deriv
    have hF_prev : F (t jprev) = 0 := by
      apply Matrix.det_zero_of_column_eq (i := jprev) (j := jm)
      · intro heq
        have : jprev.1 = jm.1 := congrArg Fin.val heq
        dsimp [jprev, jm] at this
        omega
      · intro i
        have hne : jprev ≠ jm := fun heq => by
          have : jprev.1 = jm.1 := congrArg Fin.val heq; dsimp [jprev, jm] at this; omega
        simp only [Matrix.updateCol_ne hne, Matrix.updateCol_self, M, Matrix.of_apply]
        have h1 : ¬ jprev.1 < k := by dsimp [jprev]; omega
        have h2 : jprev.1 < m + 1 := by dsimp [jprev]; omega
        simp [h1, h2]
    have hF_curr : F (t jm) = M.det := by
      simp only [F]
      congr 1; ext i j
      by_cases hj : j = jm
      · subst hj
        simp only [Matrix.updateCol_self, M, Matrix.of_apply]
        have h1 : ¬ jm.1 < k := by dsimp [jm]; omega
        have h2 : jm.1 < m + 1 := by dsimp [jm]; omega
        simp [h1, h2]
      · simp [Matrix.updateCol_ne hj]
    have hM_eq : M.det = (t jm - t jprev) * (M.updateCol jm (fun i => g' i y)).det := by
      have hpos : t jm - t jprev ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt_t)
      rw [← hF_curr]
      have := hy_eq
      rw [hF_prev, sub_zero] at this
      field_simp [hpos] at this ⊢
      linarith
    let t₂ : Fin s → ℝ := Function.update t₁ jm y
    refine ⟨c₁ * (t jm - t jprev), t₂, mul_pos hc₁pos (sub_pos.mpr hlt_t), ?_, ?_, ?_⟩
    · have hdiff_le : t jm - t jprev ≤ b - a := by
        have hlo := (ht_mem jprev (by dsimp [jprev]; omega)).1
        have hhi := (ht_mem jm (by dsimp [jm]; omega)).2
        linarith
      have hba_nonneg : 0 ≤ b - a := le_of_lt (sub_pos.mpr (lt_trans (ht_mem jprev (by dsimp [jprev]; omega)).1
        (ht_mem jprev (by dsimp [jprev]; omega)).2))
      have hexp : s - m = (s - (m + 1)) + 1 := by omega
      rw [hexp, pow_succ]
      exact mul_le_mul hc₁le hdiff_le (le_of_lt (sub_pos.mpr hlt_t)) (pow_nonneg hba_nonneg _)
    · intro j hj
      by_cases hjm : j = jm
      · subst hjm
        simpa [t₂, Function.update_self] using hy_mem
      · have hj' : m + 1 ≤ j.1 := by
          have : j.1 ≠ m := fun h => hjm (Fin.ext h)
          omega
        simpa [t₂, Function.update_of_ne hjm] using ht₁_loc j hj'
    · rw [hdet₁]
      change c₁ * M.det = _
      rw [hM_eq, ← mul_assoc]
      congr 2
      ext i j
      by_cases hjm : j = jm
      · subst hjm
        simp only [Matrix.updateCol_self, Matrix.of_apply, t₂, Function.update_self]
        have h1 : ¬ jm.1 < k := by dsimp [jm]; omega
        have h2 : ¬ jm.1 < m := by dsimp [jm]; omega
        simp [h1, h2]
      · simp only [Matrix.updateCol_ne hjm, M, Matrix.of_apply, t₂, Function.update_of_ne hjm]
        have hne : j.1 ≠ m := fun h => hjm (Fin.ext h)
        by_cases hlt : j.1 < k
        · simp [hlt]
        · by_cases hltm : j.1 < m
          · have hltm1 : j.1 < m + 1 := by omega
            simp [hlt, hltm, hltm1]
          · have hltm1 : ¬ j.1 < m + 1 := by omega
            simp [hlt, hltm, hltm1]

private lemma det_mvt_reduction {s : ℕ} {a b : ℝ} (hab : a < b)
    (f : Fin s → ℝ → ℝ)
    (hf : ∀ i, ContDiffOn ℝ (s - 1 : ℕ) (f i) (Set.Ioo a b))
    (t : Fin s → ℝ) (ht_mem : ∀ j, t j ∈ Set.Ioo a b) (ht_mono : StrictMono t) :
    ∀ k : ℕ, k ≤ s →
      ∃ (c : ℝ) (u : Fin s → ℝ) (ξ : Fin s → ℝ),
        0 < c ∧ c ≤ (b - a) ^ (k * (2 * s - k - 1) / 2) ∧
        (∀ j : Fin s, j.1 < k → ξ j ∈ Set.Ioo a b) ∧
        (∀ j : Fin s, k ≤ j.1 → u j ∈ Set.Ioo a b) ∧
        (∀ j₁ j₂ : Fin s, k ≤ j₁.1 → j₁ < j₂ → u j₁ < u j₂) ∧
        (Matrix.of fun i j : Fin s => f i (t j)).det =
          c * (Matrix.of fun i j : Fin s =>
            if j.1 < k then iteratedDeriv j.1 (f i) (ξ j)
            else iteratedDeriv k (f i) (u j)).det := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨1, t, t, by norm_num, by simp, ?_, ?_, ?_, ?_⟩
    · intro j hj; omega
    · intro j _; exact ht_mem j
    · intro j₁ j₂ _ hlt; exact ht_mono hlt
    · simp [iteratedDeriv_zero]
  | succ k ih =>
    intro hk1
    obtain ⟨c₀, u₀, ξ₀, hc₀pos, hc₀le, hξ₀, hu₀_mem, hu₀_mono, hdet₀⟩ := ih (by omega)
    by_cases hks : k + 1 = s
    · let ξ₁ : Fin s → ℝ := fun j => if j.1 < k then ξ₀ j else u₀ j
      have hexp : (k + 1) * (2 * s - (k + 1) - 1) / 2 = k * (2 * s - k - 1) / 2 := by
        subst hks
        have : 2 * (k + 1) - (k + 1) - 1 = k := by omega
        have : 2 * (k + 1) - k - 1 = k + 1 := by omega
        rw [‹2 * (k + 1) - (k + 1) - 1 = k›, ‹2 * (k + 1) - k - 1 = k + 1›, mul_comm]
      refine ⟨c₀, u₀, ξ₁, hc₀pos, by rwa [hexp], ?_, ?_, ?_, ?_⟩
      · intro j hj
        simp only [ξ₁]
        split_ifs with hlt
        · exact hξ₀ j hlt
        · exact hu₀_mem j (by omega)
      · intro j hj; omega
      · intro j₁ _ hj₁ _; omega
      · rw [hdet₀]
        congr 2; ext i j
        have hlt1 : j.1 < k + 1 := by omega
        simp only [Matrix.of_apply, ξ₁]
        by_cases hlt : j.1 < k
        · simp [hlt, hlt1]
        · have heq : j.1 = k := by omega
          simp [hlt, hlt1, heq]
    · have hk_lt : k < s - 1 := by omega
      have hdiff' : ∀ i, ∀ x ∈ Set.Ioo a b,
          HasDerivAt (iteratedDeriv k (f i)) (iteratedDeriv (k + 1) (f i) x) x :=
        fun i x hx => hasDerivAt_iteratedDeriv_of_contDiffOn (hf i) hx hk_lt
      have hcont' : ∀ i, ContinuousOn (iteratedDeriv k (f i)) (Set.Ioo a b) :=
        fun i => continuousOn_iteratedDeriv_of_contDiffOn (hf i) (by omega)
      obtain ⟨c₁, u₁, hc₁pos, hc₁le, hu₁_mem, hu₁_mono, hdet₁⟩ :=
        det_column_mvt_pass (a := a) (b := b) k hk1
          (fun i j => iteratedDeriv j.1 (f i) (ξ₀ j))
          (fun i => iteratedDeriv k (f i))
          (fun i => iteratedDeriv (k + 1) (f i))
          hdiff' hcont' u₀ hu₀_mem hu₀_mono
      let ξ₁ : Fin s → ℝ := fun j => if j.1 < k then ξ₀ j else u₀ j
      have hexp : (k + 1) * (2 * s - (k + 1) - 1) / 2 =
          k * (2 * s - k - 1) / 2 + (s - 1 - k) := by
        have h1 : 2 ∣ k * (2 * s - k - 1) := by
          rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · exact ⟨m * (2 * s - (m + m) - 1), by ring⟩
          · have h2 : 2 * s - (2 * m + 1) - 1 = 2 * (s - m - 1) := by omega
            rw [h2]
            exact ⟨(2 * m + 1) * (s - m - 1), by ring⟩
        have h2 : 2 ∣ (k + 1) * (2 * s - (k + 1) - 1) := by
          rcases Nat.even_or_odd (k + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
          · rw [hm]; exact ⟨m * (2 * s - (m + m) - 1), by ring⟩
          · rw [hm]
            have h3 : 2 * s - (2 * m + 1) - 1 = 2 * (s - m - 1) := by omega
            rw [h3]
            exact ⟨(2 * m + 1) * (s - m - 1), by ring⟩
        have hlin : (k + 1) * (2 * s - (k + 1) - 1) = k * (2 * s - k - 1) + 2 * (s - 1 - k) := by
          have h1' : k + 1 ≤ 2 * s := by omega
          have h2' : 1 ≤ 2 * s - (k + 1) := by omega
          have h3' : k ≤ 2 * s := by omega
          have h4' : 1 ≤ 2 * s - k := by omega
          have h5' : 1 ≤ s := by omega
          have h6' : k ≤ s - 1 := by omega
          zify [h1', h2', h3', h4', h5', h6']
          ring
        obtain ⟨a₁, ha₁⟩ := h1
        obtain ⟨a₂, ha₂⟩ := h2
        omega
      refine ⟨c₀ * c₁, u₁, ξ₁, mul_pos hc₀pos hc₁pos, ?_, ?_, hu₁_mem, hu₁_mono, ?_⟩
      · rw [hexp, pow_add]
        exact mul_le_mul hc₀le hc₁le (le_of_lt hc₁pos) (pow_nonneg (sub_nonneg.mpr (le_of_lt hab)) _)
      · intro j hj
        simp only [ξ₁]
        split_ifs with hlt
        · exact hξ₀ j hlt
        · exact hu₀_mem j (by omega)
      · rw [hdet₀, hdet₁, ← mul_assoc]
        congr 2; ext i j
        simp only [Matrix.of_apply, ξ₁]
        by_cases h1 : j.1 < k
        · have h2 : j.1 < k + 1 := by omega
          simp [h1, h2]
        · by_cases h2 : j.1 = k
          · have h3 : j.1 < k + 1 := by omega
            simp [h1, h2, h3]
          · have h3 : ¬ j.1 < k + 1 := by omega
            simp [h1, h2, h3]

private lemma det_le_factorial_of_abs_le_one {s : ℕ} (M : Matrix (Fin s) (Fin s) ℝ)
    (hM : ∀ i j, |M i j| ≤ 1) : |M.det| ≤ (s.factorial : ℝ) := by
  rw [Matrix.det_apply]
  calc
    |∑ σ : Equiv.Perm (Fin s), Equiv.Perm.sign σ • ∏ i, M (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin s), |Equiv.Perm.sign σ • ∏ i, M (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin s), (1 : ℝ) := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [Units.smul_def, zsmul_eq_mul, abs_mul]
        have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign, one_mul, Finset.abs_prod]
        exact Finset.prod_le_one (fun i _ => abs_nonneg _) (fun i _ => hM (σ i) i)
    _ = (s.factorial : ℝ) := by
        simp [Fintype.card_perm, Fintype.card_fin]

private lemma conjunct2_det_bound :
    ∀ (s : ℕ) (a b : ℝ) (f : Fin s → ℝ → ℝ) (t : Fin s → ℝ),
      a < b → (∀ i, t i ∈ Set.Ioo a b) →
      (∀ i, ContDiffOn ℝ (s - 1 : ℕ) (f i) (Set.Ioo a b) ∧
        ∀ j < s, ∀ x ∈ Set.Ioo a b, |iteratedDeriv j (f i) x| ≤ 1) →
      |Matrix.det (fun i j : Fin s => f i (t j))| ≤
        (s.factorial : ℝ) * (b - a) ^ (s * (s - 1) / 2) := by
  intro s a b f t hab ht hf
  by_cases hinj : Function.Injective t
  · let σ : Equiv.Perm (Fin s) := Tuple.sort t
    have hmono : Monotone (t ∘ σ) := Tuple.monotone_sort t
    have hsmono : StrictMono (t ∘ σ) := hmono.strictMono_of_injective (hinj.comp σ.injective)
    have hperm : |(Matrix.of fun i j : Fin s => f i (t j)).det| =
        |(Matrix.of fun i j : Fin s => f i (t (σ j))).det| := by
      have h := Matrix.det_permute' σ (Matrix.of fun i j : Fin s => f i (t j))
      have hsub : ((Matrix.of fun i j : Fin s => f i (t j)).submatrix id σ) =
          Matrix.of fun i j : Fin s => f i (t (σ j)) := rfl
      rw [hsub] at h
      rw [h, abs_mul]
      have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
      rw [hsign, one_mul]
    change |(Matrix.of fun i j : Fin s => f i (t j)).det| ≤ _
    rw [hperm]
    obtain ⟨c, u, ξ, hcpos, hcle, hξ, _, _, hdet⟩ :=
      det_mvt_reduction hab f (fun i => (hf i).1) (t ∘ σ) (fun j => ht (σ j)) hsmono s le_rfl
    have hexp : s * (2 * s - s - 1) / 2 = s * (s - 1) / 2 := by
      have : 2 * s - s - 1 = s - 1 := by omega
      rw [this]
    rw [hexp] at hcle
    dsimp only [Function.comp_apply] at hdet
    rw [hdet, abs_mul, abs_of_pos hcpos]
    have hM : ∀ i j : Fin s,
        |(Matrix.of fun i j : Fin s =>
            if j.1 < s then iteratedDeriv j.1 (f i) (ξ j)
            else iteratedDeriv s (f i) (u j)) i j| ≤ 1 := by
      intro i j
      simp only [Matrix.of_apply, j.2, ↓reduceIte]
      exact (hf i).2 j.1 j.2 (ξ j) (hξ j j.2)
    have hdetle := det_le_factorial_of_abs_le_one _ hM
    calc
      c * |(Matrix.of fun i j : Fin s =>
            if j.1 < s then iteratedDeriv j.1 (f i) (ξ j)
            else iteratedDeriv s (f i) (u j)).det|
        ≤ c * (s.factorial : ℝ) := mul_le_mul_of_nonneg_left hdetle (le_of_lt hcpos)
      _ ≤ (b - a) ^ (s * (s - 1) / 2) * (s.factorial : ℝ) :=
          mul_le_mul_of_nonneg_right hcle (Nat.cast_nonneg _)
      _ = (s.factorial : ℝ) * (b - a) ^ (s * (s - 1) / 2) := mul_comm _ _
  · simp only [Function.Injective, not_forall] at hinj
    obtain ⟨j₁, j₂, heq, hne⟩ := hinj
    have hzero : Matrix.det (fun i j : Fin s => f i (t j)) = 0 :=
      Matrix.det_zero_of_column_eq hne fun i => by simp [heq]
    rw [hzero, abs_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr (le_of_lt hab)) _)

/-! ### Part 2: Uniform Bombieri-Pila bound from H1 and H2 (Conjunct 3) -/

private lemma iteratedDeriv_monomial_bound {r i j : ℕ} {φ : ℝ → Point}
    (hφ : ContDiffOn ℝ (r : ℕ) φ (Set.Ioo (0 : ℝ) 1))
    (hφb : ∀ m ≤ r, ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ a : Fin 2,
      |iteratedDeriv m (fun u => φ u a) t| ≤ 1) :
    ContDiffOn ℝ (r : ℕ) (fun u => φ u 0 ^ i * φ u 1 ^ j) (Set.Ioo (0 : ℝ) 1) ∧
    ∀ m ≤ r, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      |iteratedDeriv m (fun u => φ u 0 ^ i * φ u 1 ^ j) t| ≤ ((i + j + 2 : ℕ) : ℝ) ^ m := by
  have hcoord : ∀ a : Fin 2, ContDiffOn ℝ (r : ℕ) (fun u => φ u a) (Set.Ioo 0 1) := fun a =>
    contDiffOn_pi.mp hφ a
  have hpow : ∀ (a : Fin 2) (n : ℕ),
      ContDiffOn ℝ (r : ℕ) (fun u => φ u a ^ n) (Set.Ioo 0 1) ∧
      ∀ m ≤ r, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        |iteratedDeriv m (fun u => φ u a ^ n) t| ≤ ((n : ℝ) + 1) ^ m := by
    intro a n
    induction n with
    | zero =>
      refine ⟨contDiffOn_const, fun m _ t _ => ?_⟩
      cases m with
      | zero => simp [iteratedDeriv_zero]
      | succ m =>
        have hzero : iteratedDeriv (m + 1) (fun _ : ℝ => (1 : ℝ)) t = 0 := by
          have : ∀ k : ℕ, iteratedDeriv (k + 1) (fun _ : ℝ => (1 : ℝ)) = fun _ => 0 := by
            intro k
            induction k with
            | zero => ext y; simp [iteratedDeriv_succ, iteratedDeriv_zero]
            | succ k ihk => rw [iteratedDeriv_succ, ihk]; ext y; simp
          exact congrFun (this m) t
        simp only [pow_zero]
        rw [hzero, abs_zero]
        positivity
    | succ n ih =>
      have hcd : ContDiffOn ℝ (r : ℕ) (fun u => φ u a ^ (n + 1)) (Set.Ioo 0 1) := by
        have : (fun u => φ u a ^ (n + 1)) = (fun u => φ u a ^ n * φ u a) := by
          ext u; rw [pow_succ]
        rw [this]
        exact ih.1.mul (hcoord a)
      refine ⟨hcd, fun m hm t ht => ?_⟩
      have hmul_fn : (fun u => φ u a ^ (n + 1)) = (fun u => φ u a ^ n) * (fun u => φ u a) := by
        ext u; simp [pow_succ]
      rw [hmul_fn]
      have h1at : ContDiffAt ℝ (m : ℕ) (fun u => φ u a ^ n) t :=
        (ih.1.contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le (by exact_mod_cast hm)
      have h2at : ContDiffAt ℝ (m : ℕ) (fun u => φ u a) t :=
        ((hcoord a).contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le (by exact_mod_cast hm)
      rw [iteratedDeriv_mul h1at h2at]
      calc
        |∑ l ∈ Finset.range (m + 1), ↑(m.choose l) * iteratedDeriv l (fun u => φ u a ^ n) t *
            iteratedDeriv (m - l) (fun u => φ u a) t|
          ≤ ∑ l ∈ Finset.range (m + 1), |↑(m.choose l) * iteratedDeriv l (fun u => φ u a ^ n) t *
              iteratedDeriv (m - l) (fun u => φ u a) t| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ l ∈ Finset.range (m + 1), ↑(m.choose l) * ((n : ℝ) + 1) ^ l * 1 ^ (m - l) := by
            refine Finset.sum_le_sum fun l hl => ?_
            have hlm : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
            rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), one_pow, mul_one]
            have h1 := ih.2 l (le_trans hlm hm) t ht
            have h2 := hφb (m - l) (by omega) t ht a
            calc
              (m.choose l : ℝ) * |iteratedDeriv l (fun u => φ u a ^ n) t| *
                  |iteratedDeriv (m - l) (fun u => φ u a) t|
                ≤ (m.choose l : ℝ) * ((n : ℝ) + 1) ^ l * 1 := by gcongr
              _ = (m.choose l : ℝ) * ((n : ℝ) + 1) ^ l := mul_one _
        _ = ((n : ℝ) + 1 + 1) ^ m := by
            rw [add_pow]
            refine Finset.sum_congr rfl fun l _ => ?_
            ring
        _ = (((n + 1 : ℕ) : ℝ) + 1) ^ m := by push_cast; ring
  have h1 := hpow 0 i
  have h2 := hpow 1 j
  refine ⟨h1.1.mul h2.1, fun m hm t ht => ?_⟩
  have hmul_fn : (fun u => φ u 0 ^ i * φ u 1 ^ j) =
      (fun u => φ u 0 ^ i) * (fun u => φ u 1 ^ j) := rfl
  rw [hmul_fn]
  have h1at : ContDiffAt ℝ (m : ℕ) (fun u => φ u 0 ^ i) t :=
    (h1.1.contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le (by exact_mod_cast hm)
  have h2at : ContDiffAt ℝ (m : ℕ) (fun u => φ u 1 ^ j) t :=
    (h2.1.contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le (by exact_mod_cast hm)
  rw [iteratedDeriv_mul h1at h2at]
  calc
    |∑ l ∈ Finset.range (m + 1), ↑(m.choose l) * iteratedDeriv l (fun u => φ u 0 ^ i) t *
        iteratedDeriv (m - l) (fun u => φ u 1 ^ j) t|
      ≤ ∑ l ∈ Finset.range (m + 1), |↑(m.choose l) * iteratedDeriv l (fun u => φ u 0 ^ i) t *
          iteratedDeriv (m - l) (fun u => φ u 1 ^ j) t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l ∈ Finset.range (m + 1),
          ↑(m.choose l) * ((i : ℝ) + 1) ^ l * ((j : ℝ) + 1) ^ (m - l) := by
        refine Finset.sum_le_sum fun l hl => ?_
        have hlm : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have hb1 := h1.2 l (le_trans hlm hm) t ht
        have hb2 := h2.2 (m - l) (by omega) t ht
        gcongr
    _ = (((i : ℝ) + 1) + ((j : ℝ) + 1)) ^ m := by
        rw [add_pow]
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
    _ ≤ (((i + j + 2 : ℕ) : ℝ)) ^ m := by push_cast; apply le_of_eq; ring
    _ = ((i + j + 2 : ℕ) : ℝ) ^ m := rfl

-- Let's adjust the bound in iteratedDeriv_monomial_bound to (i + j + 2)^m above;
-- we will clean out the unused iteratedDeriv_pow_bound before writing final file.

private lemma deglex_not_dvd {q g : PlanePolynomial} {α β : ℕ}
    (hq_supp : (Finsupp.equivFunOnFinite.symm ![α, β]) ∈ q.support)
    (hq_max : ∀ m ∈ q.support,
      m 0 + m 1 < α + β ∨ (m 0 + m 1 = α + β ∧ m 0 ≤ α))
    (hg_ne : g ≠ 0)
    (hg_supp : ∀ m ∈ g.support, ¬ (α ≤ m 0 ∧ β ≤ m 1)) :
    ¬ (q ∣ g) := by
  rintro ⟨h, rfl⟩
  have hh_ne : h ≠ 0 := by
    intro hh; simp [hh] at hg_ne
  have hsupp_ne : h.support.Nonempty := MvPolynomial.support_nonempty.mpr hh_ne
  let d_h := h.support.sup (fun m => m 0 + m 1)
  have hex_deg : ∃ m ∈ h.support, m 0 + m 1 = d_h := by
    obtain ⟨m, hm, heq⟩ := Finset.exists_mem_eq_sup h.support hsupp_ne (fun m => m 0 + m 1)
    exact ⟨m, hm, heq.symm⟩
  let top_h := h.support.filter (fun m => m 0 + m 1 = d_h)
  have htop_ne : top_h.Nonempty := by
    obtain ⟨m, hm, heq⟩ := hex_deg
    exact ⟨m, Finset.mem_filter.mpr ⟨hm, heq⟩⟩
  obtain ⟨n₀, hn₀_top, hn₀_max⟩ := Finset.exists_mem_eq_sup top_h htop_ne (fun m => m 0)
  have hn₀_supp : n₀ ∈ h.support := (Finset.mem_filter.mp hn₀_top).1
  have hn₀_deg : n₀ 0 + n₀ 1 = d_h := (Finset.mem_filter.mp hn₀_top).2
  let m₀ : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![α, β]
  have hm₀0 : m₀ 0 = α := rfl
  have hm₀1 : m₀ 1 = β := rfl
  have hcoeff : MvPolynomial.coeff (m₀ + n₀) (q * h) = q.coeff m₀ * h.coeff n₀ := by
    rw [MvPolynomial.coeff_mul]
    rw [Finset.sum_eq_single (m₀, n₀)]
    · intro p hp hpne
      by_cases hmq : p.1 ∈ q.support
      · by_cases hnh : p.2 ∈ h.support
        · have hsum : p.1 + p.2 = m₀ + n₀ := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          have hsum0 : p.1 0 + p.2 0 = α + n₀ 0 := by
            have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hsum
            simpa [Finsupp.add_apply, hm₀0] using this
          have hsum1 : p.1 1 + p.2 1 = β + n₀ 1 := by
            have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hsum
            simpa [Finsupp.add_apply, hm₀1] using this
          have hp1_le : p.1 0 + p.1 1 ≤ α + β := by
            rcases hq_max p.1 hmq with hlt | ⟨heq, _⟩ <;> omega
          have hp2_le : p.2 0 + p.2 1 ≤ d_h :=
            Finset.le_sup (f := fun m => m 0 + m 1) hnh
          have hp1_eq : p.1 0 + p.1 1 = α + β := by omega
          have hp2_eq : p.2 0 + p.2 1 = d_h := by omega
          have hp1_0 : p.1 0 ≤ α := by
            rcases hq_max p.1 hmq with hlt | ⟨_, hle⟩ <;> omega
          have hp2_0 : p.2 0 ≤ n₀ 0 := by
            have hp2_top : p.2 ∈ top_h := Finset.mem_filter.mpr ⟨hnh, hp2_eq⟩
            have hle := Finset.le_sup (f := fun m => m 0) hp2_top
            omega
          have hp1_0_eq : p.1 0 = α := by omega
          have hp2_0_eq : p.2 0 = n₀ 0 := by omega
          have hp1_1_eq : p.1 1 = β := by omega
          have hp2_1_eq : p.2 1 = n₀ 1 := by omega
          have hp1_eq_m0 : p.1 = m₀ := by
            ext i; fin_cases i
            · simp [hm₀0, hp1_0_eq]
            · simp [hm₀1, hp1_1_eq]
          have hp2_eq_n0 : p.2 = n₀ := by
            ext i; fin_cases i
            · exact hp2_0_eq
            · exact hp2_1_eq
          exact absurd (Prod.ext hp1_eq_m0 hp2_eq_n0) hpne
        · simp [MvPolynomial.notMem_support_iff.mp hnh]
      · simp [MvPolynomial.notMem_support_iff.mp hmq]
    · intro hnot
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hnot
      exact (hnot rfl).elim
  have hmem_prod : m₀ + n₀ ∈ (q * h).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff]
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hq_supp)
      (MvPolynomial.mem_support_iff.mp hn₀_supp)
  have hbad := hg_supp (m₀ + n₀) hmem_prod
  apply hbad
  simp [Finsupp.add_apply, hm₀0, hm₀1]

private lemma exists_deglex_max {q : PlanePolynomial} (hq : q ≠ 0) :
    ∃ α β : ℕ, α + β = q.totalDegree ∧
      (Finsupp.equivFunOnFinite.symm ![α, β]) ∈ q.support ∧
      ∀ m ∈ q.support, m 0 + m 1 < α + β ∨ (m 0 + m 1 = α + β ∧ m 0 ≤ α) := by
  have hsupp_ne : q.support.Nonempty := MvPolynomial.support_nonempty.mpr hq
  have hdeg_eq : q.totalDegree = q.support.sup (fun m => m 0 + m 1) := by
    rw [MvPolynomial.totalDegree]
    refine Finset.sup_congr rfl fun m _ => ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  obtain ⟨m₁, hm₁_supp, hm₁_deg⟩ :=
    Finset.exists_mem_eq_sup q.support hsupp_ne (fun m => m 0 + m 1)
  let top_q := q.support.filter (fun m => m 0 + m 1 = q.totalDegree)
  have htop_ne : top_q.Nonempty :=
    ⟨m₁, Finset.mem_filter.mpr ⟨hm₁_supp, by rw [hdeg_eq, ← hm₁_deg]⟩⟩
  obtain ⟨m₀, hm₀_top, hm₀_max⟩ := Finset.exists_mem_eq_sup top_q htop_ne (fun m => m 0)
  have hm₀_supp : m₀ ∈ q.support := (Finset.mem_filter.mp hm₀_top).1
  have hm₀_deg : m₀ 0 + m₀ 1 = q.totalDegree := (Finset.mem_filter.mp hm₀_top).2
  have hm₀_eq : Finsupp.equivFunOnFinite.symm ![m₀ 0, m₀ 1] = m₀ := by
    ext i; fin_cases i <;> rfl
  refine ⟨m₀ 0, m₀ 1, hm₀_deg, by rwa [hm₀_eq], fun m hm => ?_⟩
  have hle : m 0 + m 1 ≤ q.totalDegree := by
    rw [hdeg_eq]; exact Finset.le_sup (f := fun x => x 0 + x 1) hm
  by_cases heq : m 0 + m 1 = q.totalDegree
  · right
    refine ⟨by omega, ?_⟩
    have hm_top : m ∈ top_q := Finset.mem_filter.mpr ⟨hm, heq⟩
    have := Finset.le_sup (f := fun x => x 0) hm_top
    omega
  · left; omega

private lemma tri_card (m : ℕ) :
    2 * (((Finset.range (m + 1)).product (Finset.range (m + 1))).filter
      (fun p => p.1 + p.2 ≤ m)).card = (m + 1) * (m + 2) := by
  induction m with
  | zero => decide
  | succ m ih =>
    let S := fun n => ((Finset.range (n + 1)).product (Finset.range (n + 1))).filter
      (fun p => p.1 + p.2 ≤ n)
    let D := (Finset.range (m + 2)).image (fun i => (i, m + 1 - i))
    have hdisj : Disjoint (S m) D := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (Finset.mem_filter.mp hp1).2
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp2
      have hi' : i ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      omega
    have hunion : S (m + 1) = S m ∪ D := by
      ext ⟨a, b⟩
      simp only [S, D, Finset.mem_union, Finset.mem_filter, Finset.product_eq_sprod,
        Finset.mem_product, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨⟨ha, hb⟩, hab⟩
        by_cases hlt : a + b ≤ m
        · left; exact ⟨⟨by omega, by omega⟩, hlt⟩
        · right; exact ⟨a, by omega, by ext <;> dsimp <;> omega⟩
      · rintro (⟨⟨ha, hb⟩, hab⟩ | ⟨i, hi, heq⟩)
        · exact ⟨⟨by omega, by omega⟩, by omega⟩
        · have h1 : a = i := congrArg Prod.fst heq.symm
          have h2 : b = m + 1 - i := congrArg Prod.snd heq.symm
          exact ⟨⟨by omega, by omega⟩, by omega⟩
    have hDcard : D.card = m + 2 := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro i₁ i₂ h; exact congrArg Prod.fst h
    change 2 * (S (m + 1)).card = _
    rw [hunion, Finset.card_union_of_disjoint hdisj, hDcard]
    change 2 * ((S m).card + (m + 2)) = (m + 1 + 1) * (m + 1 + 2)
    have : 2 * (S m).card = (m + 1) * (m + 2) := ih
    linarith

private lemma tri_deg_sum (m : ℕ) :
    3 * ∑ p ∈ ((Finset.range (m + 1)).product (Finset.range (m + 1))).filter
      (fun p => p.1 + p.2 ≤ m), (p.1 + p.2) = m * (m + 1) * (m + 2) := by
  induction m with
  | zero => decide
  | succ m ih =>
    let S := fun n => ((Finset.range (n + 1)).product (Finset.range (n + 1))).filter
      (fun p => p.1 + p.2 ≤ n)
    let D := (Finset.range (m + 2)).image (fun i => (i, m + 1 - i))
    have hdisj : Disjoint (S m) D := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (Finset.mem_filter.mp hp1).2
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp2
      have hi' : i ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      omega
    have hunion : S (m + 1) = S m ∪ D := by
      ext ⟨a, b⟩
      simp only [S, D, Finset.mem_union, Finset.mem_filter, Finset.product_eq_sprod,
        Finset.mem_product, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨⟨ha, hb⟩, hab⟩
        by_cases hlt : a + b ≤ m
        · left; exact ⟨⟨by omega, by omega⟩, hlt⟩
        · right; exact ⟨a, by omega, by ext <;> dsimp <;> omega⟩
      · rintro (⟨⟨ha, hb⟩, hab⟩ | ⟨i, hi, heq⟩)
        · exact ⟨⟨by omega, by omega⟩, by omega⟩
        · have h1 : a = i := congrArg Prod.fst heq.symm
          have h2 : b = m + 1 - i := congrArg Prod.snd heq.symm
          exact ⟨⟨by omega, by omega⟩, by omega⟩
    have hDsum : ∑ p ∈ D, (p.1 + p.2) = (m + 2) * (m + 1) := by
      rw [Finset.sum_image (fun i₁ _ i₂ _ h => congrArg Prod.fst h)]
      calc
        ∑ i ∈ Finset.range (m + 2), (i + (m + 1 - i))
          = ∑ _i ∈ Finset.range (m + 2), (m + 1) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have : i ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            omega
        _ = (m + 2) * (m + 1) := by simp
    change 3 * ∑ p ∈ S (m + 1), (p.1 + p.2) = _
    rw [hunion, Finset.sum_union hdisj, hDsum, mul_add]
    have hih : 3 * ∑ p ∈ S m, (p.1 + p.2) = m * (m + 1) * (m + 2) := ih
    rw [hih]; ring

private lemma mon_basis_stats (d m α β : ℕ) (hαβ : α + β = d) :
    let k := d + m
    let E := (((Finset.range (k + 1)).product (Finset.range (k + 1))).filter
      (fun p => p.1 + p.2 ≤ k ∧ ¬ (α ≤ p.1 ∧ β ≤ p.2)))
    2 * E.card = d * (2 * m + d + 3) ∧
    6 * (∑ p ∈ E, (p.1 + p.2)) + 3 * d * (m + 1) * (m + 2) + 2 * m * (m + 1) * (m + 2) =
      2 * (d + m) * (d + m + 1) * (d + m + 2) := by
  intro k E
  let Tk := ((Finset.range (k + 1)).product (Finset.range (k + 1))).filter
    (fun p => p.1 + p.2 ≤ k)
  let Tm := ((Finset.range (m + 1)).product (Finset.range (m + 1))).filter
    (fun p => p.1 + p.2 ≤ m)
  let U := Tm.image (fun p => (α + p.1, β + p.2))
  have hinj : Function.Injective (fun p : ℕ × ℕ => (α + p.1, β + p.2)) := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    ext
    · have := congrArg Prod.fst h; dsimp at this; omega
    · have := congrArg Prod.snd h; dsimp at this; omega
  have hdisj : Disjoint E U := by
    rw [Finset.disjoint_left]
    intro p hpE hpU
    have h1 := (Finset.mem_filter.mp hpE).2.2
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hpU
    exact h1 ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
  have hunion : Tk = E ∪ U := by
    ext ⟨a, b⟩
    simp only [Tk, E, U, Tm, Finset.mem_union, Finset.mem_filter, Finset.product_eq_sprod,
      Finset.mem_product, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨⟨ha, hb⟩, hab⟩
      by_cases h : α ≤ a ∧ β ≤ b
      · right
        exact ⟨(a - α, b - β), ⟨⟨by omega, by omega⟩, by omega⟩,
          by ext <;> dsimp <;> omega⟩
      · left; exact ⟨⟨ha, hb⟩, hab, h⟩
    · rintro (⟨⟨ha, hb⟩, hab, _⟩ | ⟨⟨u, v⟩, ⟨⟨hu, hv⟩, huv⟩, heq⟩)
      · exact ⟨⟨ha, hb⟩, hab⟩
      · have h1 : a = α + u := congrArg Prod.fst heq.symm
        have h2 : b = β + v := congrArg Prod.snd heq.symm
        exact ⟨⟨by omega, by omega⟩, by omega⟩
  have hcard_Tk : 2 * Tk.card = (k + 1) * (k + 2) := tri_card k
  have hcard_Tm : 2 * Tm.card = (m + 1) * (m + 2) := tri_card m
  have hcard_U : U.card = Tm.card := Finset.card_image_of_injective Tm hinj
  have hcard_eq : Tk.card = E.card + Tm.card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_U]
  have hsum_Tk : 3 * ∑ p ∈ Tk, (p.1 + p.2) = k * (k + 1) * (k + 2) := tri_deg_sum k
  have hsum_Tm : 3 * ∑ p ∈ Tm, (p.1 + p.2) = m * (m + 1) * (m + 2) := tri_deg_sum m
  have hsum_U : ∑ p ∈ U, (p.1 + p.2) = d * Tm.card + ∑ p ∈ Tm, (p.1 + p.2) := by
    rw [Finset.sum_image (fun x _ y _ h => hinj h)]
    calc
      ∑ p ∈ Tm, ((α + p.1) + (β + p.2))
        = ∑ p ∈ Tm, (d + (p.1 + p.2)) := by
          refine Finset.sum_congr rfl fun p _ => by omega
      _ = ∑ _p ∈ Tm, d + ∑ p ∈ Tm, (p.1 + p.2) := Finset.sum_add_distrib
      _ = d * Tm.card + ∑ p ∈ Tm, (p.1 + p.2) := by simp [mul_comm]
  have hsum_eq : ∑ p ∈ Tk, (p.1 + p.2) = (∑ p ∈ E, (p.1 + p.2)) + ∑ p ∈ U, (p.1 + p.2) := by
    rw [hunion, Finset.sum_union hdisj]
  constructor
  · have h1 : 2 * Tk.card = 2 * E.card + 2 * Tm.card := by omega
    rw [hcard_Tk, hcard_Tm] at h1
    have h2 : (k + 1) * (k + 2) = d * (2 * m + d + 3) + (m + 1) * (m + 2) := by
      change (d + m + 1) * (d + m + 2) = _; ring
    omega
  · have h1 : 6 * ∑ p ∈ Tk, (p.1 + p.2) =
        6 * (∑ p ∈ E, (p.1 + p.2)) + 3 * d * (2 * Tm.card) + 2 * (3 * ∑ p ∈ Tm, (p.1 + p.2)) := by
      rw [hsum_eq, hsum_U]; ring
    have h2 : 6 * ∑ p ∈ Tk, (p.1 + p.2) = 2 * (3 * ∑ p ∈ Tk, (p.1 + p.2)) := by ring
    rw [h2, hsum_Tk, hcard_Tm, hsum_Tm] at h1
    have h3 : 2 * (k * (k + 1) * (k + 2)) = 2 * (d + m) * (d + m + 1) * (d + m + 2) := by
      change 2 * ((d + m) * (d + m + 1) * (d + m + 2)) = _; ring
    linarith only [h1, h3]

private lemma exists_good_degree (d : ℕ) (hd : 0 < d) (ε : ℝ) (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧
      ∀ s D : ℕ,
        2 * s = d * (2 * m + d + 3) →
        6 * D + 3 * d * (m + 1) * (m + 2) + 2 * m * (m + 1) * (m + 2) =
          2 * (d + m) * (d + m + 1) * (d + m + 2) →
        2 ≤ s ∧ 1 ≤ s * (s - 1) / 2 ∧
        (D : ℝ) / ((s * (s - 1) / 2 : ℕ) : ℝ) ≤ (d : ℝ)⁻¹ + ε := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((d : ℝ) + 4 / ε + 1)
  have hm_pos : 0 < m := by
    have : (0 : ℝ) < (m : ℝ) := lt_trans (by positivity) hm
    exact_mod_cast this
  refine ⟨m, hm_pos, fun s D hs hD => ?_⟩
  have hs2 : 2 ≤ s := by
    have : 4 ≤ d * (2 * m + d + 3) := Nat.mul_le_mul hd (by omega : 4 ≤ 2 * m + d + 3)
    omega
  have hS2_pos : 1 ≤ s * (s - 1) / 2 := by
    have : 2 ≤ s * (s - 1) := Nat.mul_le_mul hs2 (by omega : 1 ≤ s - 1)
    omega
  refine ⟨hs2, hS2_pos, ?_⟩
  have hS2_even : 2 * (s * (s - 1) / 2) = s * (s - 1) := by
    rcases Nat.even_or_odd s with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · have : (t + t) * (t + t - 1) = 2 * (t * (t + t - 1)) := by ring
      omega
    · have : (2 * t + 1) * (2 * t + 1 - 1) = 2 * ((2 * t + 1) * t) := by
        have hsub : 2 * t + 1 - 1 = 2 * t := by omega
        rw [hsub]; ring
      omega
  have hS2_pos_r : (0 : ℝ) < ((s * (s - 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hS2_pos
  rw [div_le_iff₀ hS2_pos_r]
  have hd_pos_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hs_r : (2 : ℝ) * (s : ℝ) = (d : ℝ) * (2 * (m : ℝ) + (d : ℝ) + 3) := by exact_mod_cast hs
  have hD_r : (6 : ℝ) * (D : ℝ) + 3 * (d : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) + 2) +
      2 * (m : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) + 2) =
      2 * ((d : ℝ) + (m : ℝ)) * ((d : ℝ) + (m : ℝ) + 1) * ((d : ℝ) + (m : ℝ) + 2) := by
    exact_mod_cast hD
  have hS2_r : (2 : ℝ) * ((s * (s - 1) / 2 : ℕ) : ℝ) = (s : ℝ) * ((s : ℝ) - 1) := by
    have : (2 : ℝ) * ((s * (s - 1) / 2 : ℕ) : ℝ) = ((s * (s - 1) : ℕ) : ℝ) := by
      exact_mod_cast hS2_even
    rw [this, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
  have h6D : (6 : ℝ) * (D : ℝ) =
      3 * (d : ℝ) * (m : ℝ) ^ 2 + (6 * (d : ℝ) ^ 2 + 3 * (d : ℝ)) * (m : ℝ) +
      2 * (d : ℝ) ^ 3 + 6 * (d : ℝ) ^ 2 - 2 * (d : ℝ) := by
    linear_combination hD_r
  have h8S2 : (8 : ℝ) * ((s * (s - 1) / 2 : ℕ) : ℝ) =
      (d : ℝ) * (2 * (m : ℝ) + (d : ℝ) + 3) * ((d : ℝ) * (2 * (m : ℝ) + (d : ℝ) + 3) - 2) := by
    linear_combination 4 * hS2_r + ((2 : ℝ) * (s : ℝ) + (d : ℝ) * (2 * (m : ℝ) + (d : ℝ) + 3) - 2) * hs_r
  have hdiff_id : (24 : ℝ) * (d : ℝ) * (D : ℝ) - (24 : ℝ) * ((s * (s - 1) / 2 : ℕ) : ℝ) =
      (12 * (d : ℝ) ^ 3 - 24 * (d : ℝ) ^ 2 + 12 * (d : ℝ)) * (m : ℝ) +
      (5 * (d : ℝ) ^ 4 + 6 * (d : ℝ) ^ 3 - 29 * (d : ℝ) ^ 2 + 18 * (d : ℝ)) := by
    linear_combination 4 * (d : ℝ) * h6D - 3 * h8S2
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdm : (d : ℝ) < (m : ℝ) := by
    have hdiv : (0 : ℝ) < 4 / ε := div_pos (by norm_num) hε
    linarith only [hm, hdiv]
  have hεm : (4 : ℝ) < ε * (m : ℝ) := by
    have h4 : 4 / ε < (m : ℝ) := by linarith only [hm, hd_pos_r]
    rw [mul_comm]
    exact (div_lt_iff₀ hε).mp h4
  have hS2_lb : (d : ℝ) ^ 2 * (m : ℝ) ^ 2 ≤ (2 : ℝ) * ((s * (s - 1) / 2 : ℕ) : ℝ) := by
    have hsm : (d : ℝ) * (m : ℝ) + 1 ≤ (s : ℝ) := by
      have hd_sq : (2 : ℝ) ≤ (d : ℝ) * ((d : ℝ) + 3) := by nlinarith only [hd_ge1]
      linarith only [hs_r, hd_sq]
    have hdm_nn : (0 : ℝ) ≤ (d : ℝ) * (m : ℝ) := by positivity
    nlinarith only [hS2_r, hsm, hdm_nn]
  have hnum_ub : (24 : ℝ) * (d : ℝ) * (D : ℝ) - (24 : ℝ) * ((s * (s - 1) / 2 : ℕ) : ℝ) ≤
      (24 : ℝ) * (d : ℝ) ^ 3 * (m : ℝ) := by
    rw [hdiff_id]
    have h1 : 12 * (d : ℝ) ^ 3 - 24 * (d : ℝ) ^ 2 + 12 * (d : ℝ) ≤ 12 * (d : ℝ) ^ 3 := by
      nlinarith only [hd_ge1]
    have h1m : (12 * (d : ℝ) ^ 3 - 24 * (d : ℝ) ^ 2 + 12 * (d : ℝ)) * (m : ℝ) ≤
        12 * (d : ℝ) ^ 3 * (m : ℝ) :=
      mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg m)
    have h2a : 5 * (d : ℝ) ^ 4 + 6 * (d : ℝ) ^ 3 - 29 * (d : ℝ) ^ 2 + 18 * (d : ℝ) ≤
        11 * (d : ℝ) ^ 4 := by
      have hd3_nn : (0 : ℝ) ≤ (d : ℝ) ^ 3 := by positivity
      have hsq : (d : ℝ) ^ 3 ≤ (d : ℝ) ^ 4 := by
        calc (d : ℝ) ^ 3 = (d : ℝ) ^ 3 * 1 := (mul_one _).symm
          _ ≤ (d : ℝ) ^ 3 * (d : ℝ) := mul_le_mul_of_nonneg_left hd_ge1 hd3_nn
          _ = (d : ℝ) ^ 4 := by ring
      have hlin : 18 * (d : ℝ) ≤ 29 * (d : ℝ) ^ 2 := by nlinarith only [hd_ge1]
      linarith only [hsq, hlin]
    have h2b : 11 * (d : ℝ) ^ 4 ≤ 12 * (d : ℝ) ^ 3 * (m : ℝ) := by
      have hd3_nn : (0 : ℝ) ≤ (d : ℝ) ^ 3 := by positivity
      have hd4_le : (d : ℝ) ^ 4 ≤ (d : ℝ) ^ 3 * (m : ℝ) := by
        calc (d : ℝ) ^ 4 = (d : ℝ) ^ 3 * (d : ℝ) := by ring
          _ ≤ (d : ℝ) ^ 3 * (m : ℝ) := mul_le_mul_of_nonneg_left (le_of_lt hdm) hd3_nn
      have hd4_nn : (0 : ℝ) ≤ (d : ℝ) ^ 4 := by positivity
      linarith only [hd4_le, hd4_nn]
    linarith only [h1m, h2a, h2b]
  have hgoal_mul : (d : ℝ) * (D : ℝ) ≤ ((s * (s - 1) / 2 : ℕ) : ℝ) +
      (d : ℝ) * ε * ((s * (s - 1) / 2 : ℕ) : ℝ) := by
    have hd2m_nn : (0 : ℝ) ≤ (d : ℝ) ^ 2 * (m : ℝ) := by positivity
    have h2 : (d : ℝ) ^ 2 * (m : ℝ) ≤ ε * ((d : ℝ) ^ 2 * (m : ℝ) ^ 2) / 2 := by
      have hmul : (2 : ℝ) * ((d : ℝ) ^ 2 * (m : ℝ)) ≤ (ε * (m : ℝ)) * ((d : ℝ) ^ 2 * (m : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith only [hεm]) hd2m_nn
      have heq : (ε * (m : ℝ)) * ((d : ℝ) ^ 2 * (m : ℝ)) = ε * ((d : ℝ) ^ 2 * (m : ℝ) ^ 2) := by ring
      linarith only [hmul, heq]
    have h3 : (d : ℝ) ^ 2 * (m : ℝ) ≤ ε * ((s * (s - 1) / 2 : ℕ) : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hS2_lb (le_of_lt hε)
      linarith only [h2, hmul]
    have h1 : (24 : ℝ) * (d : ℝ) ^ 3 * (m : ℝ) ≤
        (24 : ℝ) * (d : ℝ) * ε * ((s * (s - 1) / 2 : ℕ) : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 24 * (d : ℝ))
      have heq1 : (24 : ℝ) * (d : ℝ) * ((d : ℝ) ^ 2 * (m : ℝ)) = 24 * (d : ℝ) ^ 3 * (m : ℝ) := by ring
      have heq2 : (24 : ℝ) * (d : ℝ) * (ε * ((s * (s - 1) / 2 : ℕ) : ℝ)) =
          24 * (d : ℝ) * ε * ((s * (s - 1) / 2 : ℕ) : ℝ) := by ring
      linarith only [hmul, heq1, heq2]
    linarith only [hnum_ub, h1]
  have hkey : (D : ℝ) * (d : ℝ) ≤ ((d : ℝ)⁻¹ + ε) * ((s * (s - 1) / 2 : ℕ) : ℝ) * (d : ℝ) := by
    have heq : ((d : ℝ)⁻¹ + ε) * ((s * (s - 1) / 2 : ℕ) : ℝ) * (d : ℝ) =
        ((s * (s - 1) / 2 : ℕ) : ℝ) + (d : ℝ) * ε * ((s * (s - 1) / 2 : ℕ) : ℝ) := by
      field_simp [ne_of_gt hd_pos_r]
    linarith only [hgoal_mul, heq]
  exact le_of_mul_le_mul_right hkey hd_pos_r

private lemma ncard_iUnion_le {α : Type*} {n : ℕ} (S : Fin n → Set α) :
    (⋃ i : Fin n, S i).ncard ≤ ∑ i : Fin n, (S i).ncard := by
  have hfin : ∀ t : Finset (Fin n),
      (⋃ i ∈ t, S i).ncard ≤ ∑ i ∈ t, (S i).ncard := by
    intro t
    induction t using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons]
      have hun : (⋃ i ∈ Finset.cons a s ha, S i) = S a ∪ (⋃ i ∈ s, S i) := by
        ext x; simp
      rw [hun]
      exact le_trans (Set.ncard_union_le _ _) (Nat.add_le_add_left ih _)
  have hun_univ : (⋃ i : Fin n, S i) = ⋃ i ∈ (Finset.univ : Finset (Fin n)), S i := by
    ext x; simp
  rw [hun_univ]
  exact hfin Finset.univ

private lemma affine_totalDegree_le (c : Fin 2 → ℝ) (L : ℝ) (p : PlanePolynomial) :
    (MvPolynomial.aeval (fun j : Fin 2 =>
      MvPolynomial.C (c j) + MvPolynomial.C L * MvPolynomial.X j) p).totalDegree ≤
    p.totalDegree := by
  let f : Fin 2 → PlanePolynomial :=
    fun j => MvPolynomial.C (c j) + MvPolynomial.C L * MvPolynomial.X j
  have hf_deg : ∀ j : Fin 2, (f j).totalDegree ≤ 1 := by
    intro j
    calc
      (f j).totalDegree
        ≤ max (MvPolynomial.C (c j) : PlanePolynomial).totalDegree
            ((MvPolynomial.C L : PlanePolynomial) * MvPolynomial.X j).totalDegree :=
          MvPolynomial.totalDegree_add _ _
      _ ≤ max 0 ((MvPolynomial.C L : PlanePolynomial).totalDegree +
            (MvPolynomial.X j : PlanePolynomial).totalDegree) := by
          gcongr
          · rw [MvPolynomial.totalDegree_C]
          · exact MvPolynomial.totalDegree_mul _ _
      _ ≤ 1 := by
          rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
          simp
  conv_lhs => rw [MvPolynomial.as_sum p, map_sum]
  calc
    (∑ d ∈ p.support, MvPolynomial.aeval f (MvPolynomial.monomial d (p.coeff d))).totalDegree
      ≤ p.support.sup (fun d =>
          (MvPolynomial.aeval f (MvPolynomial.monomial d (p.coeff d))).totalDegree) :=
        MvPolynomial.totalDegree_finsetSum _ _
    _ ≤ p.totalDegree := by
        refine Finset.sup_le fun d hd => ?_
        rw [MvPolynomial.aeval_monomial]
        calc
          (MvPolynomial.C (p.coeff d) * d.prod fun j e => f j ^ e).totalDegree
            ≤ (MvPolynomial.C (p.coeff d) : PlanePolynomial).totalDegree +
                (d.prod fun j e => f j ^ e).totalDegree := MvPolynomial.totalDegree_mul _ _
          _ ≤ 0 + ∑ j ∈ d.support, (f j ^ (d j)).totalDegree := by
              rw [MvPolynomial.totalDegree_C]
              gcongr
              exact MvPolynomial.totalDegree_finsetProd _ _
          _ ≤ ∑ j ∈ d.support, d j * (f j).totalDegree := by
              rw [zero_add]
              refine Finset.sum_le_sum fun j _ => MvPolynomial.totalDegree_pow _ _
          _ ≤ ∑ j ∈ d.support, d j := by
              refine Finset.sum_le_sum fun j _ => by
                have := hf_deg j
                nlinarith
          _ = d.sum (fun _ e => e) := rfl
          _ ≤ p.totalDegree := Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hd

private lemma exists_nonzero_vanishing_of_det_zero {s : ℕ} (_hs : 0 < s)
    (S : Set Point) (v : Point → Fin s → ℝ)
    (hdet : ∀ z : Fin s → Point, (∀ r, z r ∈ S) →
      (Matrix.of fun e r : Fin s => v (z r) e).det = 0) :
    ∃ c : Fin s → ℝ, c ≠ 0 ∧ ∀ z ∈ S, ∑ e : Fin s, c e * v z e = 0 := by
  let W : Submodule ℝ (Fin s → ℝ) := Submodule.span ℝ (v '' S)
  have hlt : W < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    obtain ⟨t, ht_sub, ht_span, ht_li⟩ := exists_linearIndependent ℝ (v '' S)
    have ht_top : Submodule.span ℝ t = ⊤ := by rwa [ht_span]
    let b : Module.Basis t ℝ (Fin s → ℝ) :=
      Module.Basis.mk ht_li (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, ht_top])
    have hfin_t : Finite t := Module.Finite.finite_basis b
    let _ : Fintype t := Fintype.ofFinite t
    have hcard : Fintype.card t = s := by
      have h1 := Module.finrank_eq_card_basis b
      have h2 : Module.finrank ℝ (Fin s → ℝ) = s := Module.finrank_fin_fun ℝ
      omega
    let e : Fin s ≃ t := (finCongr hcard.symm).trans (Fintype.equivFin t).symm
    have hmemS : ∀ r : Fin s, ∃ z ∈ S, v z = (e r).1 := fun r => ht_sub (e r).2
    choose z hzS hzv using hmemS
    let M : Matrix (Fin s) (Fin s) ℝ := Matrix.of fun i r => v (z r) i
    have hli_cols : LinearIndependent ℝ M.col := by
      have hcol : M.col = fun r => (e r).1 := by
        ext r i
        simp [M, Matrix.col, hzv r]
      rw [hcol]
      exact ht_li.comp e e.injective
    have hinj : Function.Injective M.mulVecLin := by
      rw [← LinearMap.ker_eq_bot]
      ext x
      simp only [LinearMap.mem_ker, Submodule.mem_bot]
      constructor
      · intro hx
        have hlin : ∑ r : Fin s, x r • M.col r = 0 := by
          ext i
          have := congrFun hx i
          simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.col,
            Finset.sum_apply, mul_comm] using this
        have := linearIndependent_iff'.mp hli_cols Finset.univ x hlin
        ext r; exact this r (Finset.mem_univ r)
      · intro hx; rw [hx, map_zero]
    have hdet_ne : M.det ≠ 0 := by
      intro hdet0
      obtain ⟨x, hx_ne, hx_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      exact hx_ne (hinj (by simpa [Matrix.mulVecLin_apply] using hx_mul))
    exact hdet_ne (hdet z hzS)
  obtain ⟨ψ, hψ_ne, hW_le⟩ := Submodule.exists_le_ker_of_lt_top W hlt
  let c : Fin s → ℝ := fun e => ψ (Pi.single e 1)
  have hc_ne : c ≠ 0 := by
    intro hc
    apply hψ_ne
    apply LinearMap.ext
    intro x
    have hx : x = ∑ e : Fin s, x e • Pi.single e (1 : ℝ) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hx, map_sum]
    simp only [map_smul, smul_eq_mul, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun e _ => ?_
    have : c e = 0 := congrFun hc e
    simp [c] at this
    rw [this, mul_zero]
  refine ⟨c, hc_ne, fun z hz => ?_⟩
  have hmem : v z ∈ W := Submodule.subset_span ⟨z, hz, rfl⟩
  have hker : ψ (v z) = 0 := hW_le hmem
  have hv : v z = ∑ e : Fin s, v z e • Pi.single e (1 : ℝ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hv, map_sum] at hker
  simp only [map_smul, smul_eq_mul] at hker
  rw [← hker]
  refine Finset.sum_congr rfl fun e _ => by ring

private lemma affine_rescale_poly {d L : ℕ} (hL_pos : (0 : ℝ) < (L : ℝ)) (a₀ : Fin 2 → ℤ)
    (p : PlanePolynomial) (hp_irred : Irreducible p) (hp_deg : p.totalDegree = d) :
    ∃ q : PlanePolynomial, Irreducible q ∧ q.totalDegree = d ∧
      ∀ z : Point, MvPolynomial.eval z q =
        MvPolynomial.eval (fun j => (a₀ j : ℝ) + (L : ℝ) * z j) p := by
  let fwd : PlanePolynomial →ₐ[ℝ] PlanePolynomial :=
    MvPolynomial.aeval (fun j : Fin 2 =>
      MvPolynomial.C (a₀ j : ℝ) + MvPolynomial.C (L : ℝ) * MvPolynomial.X j)
  let bwd : PlanePolynomial →ₐ[ℝ] PlanePolynomial :=
    MvPolynomial.aeval (fun j : Fin 2 =>
      MvPolynomial.C (-(a₀ j : ℝ) / (L : ℝ)) + MvPolynomial.C ((L : ℝ)⁻¹) * MvPolynomial.X j)
  have hfb : ∀ r : PlanePolynomial, bwd (fwd r) = r := by
    intro r
    have hcomp : bwd.comp fwd = AlgHom.id ℝ PlanePolynomial := by
      apply MvPolynomial.algHom_ext
      intro j
      simp only [AlgHom.comp_apply, AlgHom.id_apply, fwd, bwd, MvPolynomial.aeval_X,
        map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      have hLne : (L : ℝ) ≠ 0 := ne_of_gt hL_pos
      calc
        MvPolynomial.C (a₀ j : ℝ) + MvPolynomial.C (L : ℝ) *
            (MvPolynomial.C (-(a₀ j : ℝ) / (L : ℝ)) + MvPolynomial.C (L : ℝ)⁻¹ * MvPolynomial.X j)
          = MvPolynomial.C ((a₀ j : ℝ) + (L : ℝ) * (-(a₀ j : ℝ) / (L : ℝ))) +
              MvPolynomial.C ((L : ℝ) * (L : ℝ)⁻¹) * MvPolynomial.X j := by
            rw [mul_add, ← mul_assoc, ← add_assoc, ← map_mul, ← map_mul, ← map_add]
        _ = MvPolynomial.X j := by
            have h1 : (a₀ j : ℝ) + (L : ℝ) * (-(a₀ j : ℝ) / (L : ℝ)) = 0 := by
              field_simp [hLne]; ring
            have h2 : (L : ℝ) * (L : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hLne
            rw [h1, h2]; simp
    exact AlgHom.congr_fun hcomp r
  have hbf : ∀ r : PlanePolynomial, fwd (bwd r) = r := by
    intro r
    have hcomp : fwd.comp bwd = AlgHom.id ℝ PlanePolynomial := by
      apply MvPolynomial.algHom_ext
      intro j
      simp only [AlgHom.comp_apply, AlgHom.id_apply, fwd, bwd, MvPolynomial.aeval_X,
        map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      have hLne : (L : ℝ) ≠ 0 := ne_of_gt hL_pos
      calc
        MvPolynomial.C (-(a₀ j : ℝ) / (L : ℝ)) + MvPolynomial.C (L : ℝ)⁻¹ *
            (MvPolynomial.C (a₀ j : ℝ) + MvPolynomial.C (L : ℝ) * MvPolynomial.X j)
          = MvPolynomial.C (-(a₀ j : ℝ) / (L : ℝ) + (L : ℝ)⁻¹ * (a₀ j : ℝ)) +
              MvPolynomial.C ((L : ℝ)⁻¹ * (L : ℝ)) * MvPolynomial.X j := by
            rw [mul_add, ← mul_assoc, ← add_assoc, ← map_mul, ← map_mul, ← map_add]
        _ = MvPolynomial.X j := by
            have h1 : -(a₀ j : ℝ) / (L : ℝ) + (L : ℝ)⁻¹ * (a₀ j : ℝ) = 0 := by
              field_simp [hLne]; ring
            have h2 : (L : ℝ)⁻¹ * (L : ℝ) = 1 := inv_mul_cancel₀ hLne
            rw [h1, h2]; simp
    exact AlgHom.congr_fun hcomp r
  let Φ : PlanePolynomial ≃ₐ[ℝ] PlanePolynomial :=
    AlgEquiv.ofAlgHom fwd bwd (AlgHom.ext hbf) (AlgHom.ext hfb)
  have hq_irred : Irreducible (Φ p) := by
    refine ⟨fun hu => hp_irred.1 ?_, fun a b hab => ?_⟩
    · obtain ⟨u, hu'⟩ := hu
      refine ⟨⟨Φ.symm u.val, Φ.symm u.inv, by rw [← map_mul, u.val_inv, map_one],
        by rw [← map_mul, u.inv_val, map_one]⟩, ?_⟩
      change Φ.symm u.val = p
      rw [hu', Φ.symm_apply_apply]
    · have hmul : p = Φ.symm a * Φ.symm b := by
        have := congrArg Φ.symm hab
        simpa [map_mul] using this
      rcases hp_irred.2 hmul with ⟨u, hu⟩ | ⟨u, hu⟩
      · left
        refine ⟨⟨Φ u.val, Φ u.inv, by rw [← map_mul, u.val_inv, map_one],
          by rw [← map_mul, u.inv_val, map_one]⟩, ?_⟩
        change Φ u.val = a
        rw [hu, Φ.apply_symm_apply]
      · right
        refine ⟨⟨Φ u.val, Φ u.inv, by rw [← map_mul, u.val_inv, map_one],
          by rw [← map_mul, u.inv_val, map_one]⟩, ?_⟩
        change Φ u.val = b
        rw [hu, Φ.apply_symm_apply]
  refine ⟨Φ p, hq_irred, ?_, ?_⟩
  · apply le_antisymm
    · rw [← hp_deg]; exact affine_totalDegree_le (fun j => (a₀ j : ℝ)) (L : ℝ) p
    · rw [← hp_deg]
      calc
        p.totalDegree = (bwd (Φ p)).totalDegree := by rw [show bwd (Φ p) = p from hfb p]
        _ ≤ (Φ p).totalDegree := affine_totalDegree_le (fun j => -(a₀ j : ℝ) / (L : ℝ)) (L : ℝ)⁻¹ (Φ p)
  · intro z
    have hcomp : (MvPolynomial.aeval z).comp fwd =
        MvPolynomial.aeval (fun j => (a₀ j : ℝ) + (L : ℝ) * z j) := by
      apply MvPolynomial.algHom_ext
      intro j
      simp [fwd]
    have h1 := AlgHom.congr_fun hcomp p
    change MvPolynomial.eval z (fwd p) = _
    simpa only [AlgHom.comp_apply, MvPolynomial.aeval_eq_eval₂Hom, Algebra.algebraMap_self,
      MvPolynomial.eval] using h1

private lemma K_bounds
    {d S2 D L : ℕ} {ε C₁ C₂ N : ℝ}
    (hd : 0 < d) (hε : 0 < ε) (hS2_pos : 1 ≤ S2) (hC₁_pos : 0 < C₁)
    (hC₂_eq : C₂ = (2 * C₁) ^ ((S2 : ℝ)⁻¹) + 2)
    (hL_ge2 : 2 ≤ L) (hL_le3N : (L : ℝ) ≤ 3 * N) (hN1 : 1 ≤ N)
    (hratio : (D : ℝ) / (S2 : ℝ) ≤ (d : ℝ)⁻¹ + ε) :
    ∃ K : ℕ, 0 < K ∧
      C₁ * (1 / (K : ℝ)) ^ S2 < ((L : ℝ) ^ D)⁻¹ ∧
      (K : ℝ) ≤ C₂ * (3 : ℝ) ^ ((d : ℝ)⁻¹ + ε) * N ^ ((d : ℝ)⁻¹ + ε) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hS2_r_pos : (0 : ℝ) < (S2 : ℝ) := by exact_mod_cast hS2_pos
  have hS2_r_ne : (S2 : ℝ) ≠ 0 := ne_of_gt hS2_r_pos
  have hC₂_pos : 0 < C₂ := by rw [hC₂_eq]; positivity
  set X : ℝ := (2 * C₁) ^ ((S2 : ℝ)⁻¹) * (L : ℝ) ^ ((D : ℝ) / (S2 : ℝ))
  have hX_nn : 0 ≤ X := by positivity
  let K : ℕ := ⌈X⌉₊ + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  have hK_pos_r : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
  have hKcast : (K : ℝ) = (⌈X⌉₊ : ℝ) + 1 := by simp [K]
  have hK_gt : X < (K : ℝ) := by
    have h1 := Nat.le_ceil X
    linarith
  refine ⟨K, hK_pos, ?_, ?_⟩
  · have hpow_lt : X ^ (S2 : ℝ) < (K : ℝ) ^ (S2 : ℝ) :=
      Real.rpow_lt_rpow hX_nn hK_gt hS2_r_pos
    have hlhs : X ^ (S2 : ℝ) = 2 * C₁ * (L : ℝ) ^ D := by
      simp only [X]
      rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hS2_r_ne, Real.rpow_one,
          ← Real.rpow_mul (le_of_lt hL_pos), div_mul_cancel₀ _ hS2_r_ne, Real.rpow_natCast]
    rw [hlhs, Real.rpow_natCast] at hpow_lt
    have h1 : C₁ * (L : ℝ) ^ D < (K : ℝ) ^ S2 := by
      have : 0 < C₁ * (L : ℝ) ^ D := mul_pos hC₁_pos (pow_pos hL_pos D)
      linarith
    rw [one_div, inv_pow]
    have hKpow_pos : 0 < (K : ℝ) ^ S2 := pow_pos hK_pos_r S2
    have hLpow_pos : 0 < (L : ℝ) ^ D := pow_pos hL_pos D
    rw [← div_eq_mul_inv, div_lt_iff₀ hKpow_pos]
    have hdiv : C₁ < (K : ℝ) ^ S2 / (L : ℝ) ^ D := (lt_div_iff₀ hLpow_pos).mpr h1
    rwa [div_eq_mul_inv, mul_comm] at hdiv
  · have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
    have hL_pow_le : (L : ℝ) ^ ((D : ℝ) / (S2 : ℝ)) ≤ (L : ℝ) ^ ((d : ℝ)⁻¹ + ε) :=
      Real.rpow_le_rpow_of_exponent_le hL_ge1 hratio
    have hL_pow_ge1 : (1 : ℝ) ≤ (L : ℝ) ^ ((d : ℝ)⁻¹ + ε) :=
      Real.one_le_rpow hL_ge1 (by positivity)
    have hK_le1 : (K : ℝ) ≤ X + 2 := by
      have hceil := Nat.ceil_lt_add_one hX_nn
      linarith
    have hK_le2 : (K : ℝ) ≤ C₂ * (L : ℝ) ^ ((d : ℝ)⁻¹ + ε) := by
      have h1 : X ≤ (2 * C₁) ^ ((S2 : ℝ)⁻¹) * (L : ℝ) ^ ((d : ℝ)⁻¹ + ε) :=
        mul_le_mul_of_nonneg_left hL_pow_le (by positivity)
      have h2 : (2 : ℝ) ≤ 2 * (L : ℝ) ^ ((d : ℝ)⁻¹ + ε) := by linarith
      calc
        (K : ℝ) ≤ X + 2 := hK_le1
        _ ≤ (2 * C₁) ^ ((S2 : ℝ)⁻¹) * (L : ℝ) ^ ((d : ℝ)⁻¹ + ε) +
            2 * (L : ℝ) ^ ((d : ℝ)⁻¹ + ε) := by linarith
        _ = C₂ * (L : ℝ) ^ ((d : ℝ)⁻¹ + ε) := by rw [hC₂_eq]; ring
    have hL_to_N : (L : ℝ) ^ ((d : ℝ)⁻¹ + ε) ≤
        (3 : ℝ) ^ ((d : ℝ)⁻¹ + ε) * N ^ ((d : ℝ)⁻¹ + ε) := by
      rw [← Real.mul_rpow (by norm_num) (by linarith)]
      exact Real.rpow_le_rpow (le_of_lt hL_pos) hL_le3N (by positivity)
    calc
      (K : ℝ) ≤ C₂ * (L : ℝ) ^ ((d : ℝ)⁻¹ + ε) := hK_le2
      _ ≤ C₂ * ((3 : ℝ) ^ ((d : ℝ)⁻¹ + ε) * N ^ ((d : ℝ)⁻¹ + ε)) :=
          mul_le_mul_of_nonneg_left hL_to_N (le_of_lt hC₂_pos)
      _ = C₂ * (3 : ℝ) ^ ((d : ℝ)⁻¹ + ε) * N ^ ((d : ℝ)⁻¹ + ε) := by ring

private lemma subinterval_lattice_bound
    {d k s D S2 B L K : ℕ} {R C₁ u v : ℝ}
    (hs2 : 2 ≤ s) (hS2_eq : S2 = s * (s - 1) / 2)
    (hR_pos : 0 < R) (hR_eq : R = ((k + 2 : ℕ) : ℝ) ^ (s - 1))
    (hC₁_eq : C₁ = R ^ s * (s.factorial : ℝ))
    (hL_pos : (0 : ℝ) < (L : ℝ))
    (hK_pow : C₁ * (1 / (K : ℝ)) ^ S2 < ((L : ℝ) ^ D)⁻¹)
    {q : PlanePolynomial} (hq_irred : Irreducible q) (hq_deg : q.totalDegree = d)
    {α β : ℕ}
    (hq_supp : Finsupp.equivFunOnFinite.symm ![α, β] ∈ q.support)
    (hq_max : ∀ m ∈ q.support, m 0 + m 1 < α + β ∨ (m 0 + m 1 = α + β ∧ m 0 ≤ α))
    (E : Finset (ℕ × ℕ))
    (hE_mem : ∀ u ∈ E, u.1 + u.2 ≤ k ∧ ¬ (α ≤ u.1 ∧ β ≤ u.2))
    (hE_sum : ∑ u ∈ E, (u.1 + u.2) = D)
    (eIdx : Fin s ≃ E)
    (hBez : ∀ p q' : PlanePolynomial,
      Irreducible p → p.totalDegree = d → q' ≠ 0 → q'.totalDegree ≤ k → ¬ (p ∣ q') →
      ({x : Point | MvPolynomial.eval x p = 0 ∧ MvPolynomial.eval x q' = 0} : Set Point).Finite ∧
      ({x : Point | MvPolynomial.eval x p = 0 ∧ MvPolynomial.eval x q' = 0} : Set Point).ncard ≤ B)
    (φ_c : ℝ → Point)
    (hφ_reg : ContDiffOn ℝ (s - 1 : ℕ) φ_c (Set.Ioo 0 1) ∧
      ∀ j ≤ s - 1, ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ a : Fin 2,
        |iteratedDeriv j (fun w => φ_c w a) t| ≤ 1)
    (hu0 : 0 ≤ u) (huv : u < v) (hv1 : v ≤ 1) (hlen : v - u = 1 / (K : ℝ)) :
    let latScaled : Set Point :=
      {z : Point | z ∈ unitCurve q ∧ ∀ j : Fin 2, ∃ n : ℤ, (L : ℝ) * z j = (n : ℝ)}
    (latScaled ∩ (φ_c '' Set.Ioo u v)).Finite ∧
    (latScaled ∩ (φ_c '' Set.Ioo u v)).ncard ≤ B := by
  intro latScaled
  let SI : Set Point := latScaled ∩ (φ_c '' Set.Ioo u v)
  have hIoo_sub : Set.Ioo u v ⊆ Set.Ioo (0 : ℝ) 1 := fun x hx =>
    ⟨lt_of_le_of_lt hu0 hx.1, lt_of_lt_of_le hx.2 hv1⟩
  let monFun : Fin s → ℝ → ℝ := fun e t =>
    (φ_c t 0) ^ (eIdx e).1.1 * (φ_c t 1) ^ (eIdx e).1.2
  let vPt : Point → Fin s → ℝ := fun z e =>
    (z 0) ^ (eIdx e).1.1 * (z 1) ^ (eIdx e).1.2
  have hdet_zero : ∀ z : Fin s → Point, (∀ r, z r ∈ SI) →
      (Matrix.of fun e r : Fin s => vPt (z r) e).det = 0 := by
    intro z hz
    have ht_ex : ∀ r : Fin s, ∃ t ∈ Set.Ioo u v, φ_c t = z r := fun r => (hz r).2
    choose t ht_mem ht_eq using ht_ex
    have hM_eq : (Matrix.of fun e r : Fin s => vPt (z r) e) =
        Matrix.of fun e r : Fin s => R * (R⁻¹ * monFun e (t r)) := by
      ext e r
      simp only [Matrix.of_apply, vPt, monFun, ← ht_eq r]
      rw [mul_inv_cancel_left₀ (ne_of_gt hR_pos)]
    have hdet_upper : |(Matrix.of fun e r : Fin s => vPt (z r) e).det| ≤
        C₁ * (v - u) ^ S2 := by
      rw [hM_eq]
      have hpull := Matrix.det_mul_column (fun _ : Fin s => R)
        (Matrix.of fun e r : Fin s => R⁻¹ * monFun e (t r))
      have hpull' : (Matrix.of fun e r : Fin s => R * (R⁻¹ * monFun e (t r))).det =
          R ^ s * (Matrix.of fun e r : Fin s => R⁻¹ * monFun e (t r)).det := by
        simpa only [Matrix.of_apply, Finset.prod_const, Finset.card_fin] using hpull
      rw [hpull', abs_mul, abs_of_pos (pow_pos hR_pos s)]
      have hdb := conjunct2_det_bound s u v (fun e x => R⁻¹ * monFun e x) t huv ht_mem (by
        intro e
        have hmb := iteratedDeriv_monomial_bound (i := (eIdx e).1.1) (j := (eIdx e).1.2)
          hφ_reg.1 hφ_reg.2
        refine ⟨(hmb.1.mono hIoo_sub).const_smul R⁻¹, fun j hj x hx => ?_⟩
        have hjle : j ≤ s - 1 := by omega
        have hdeg_e : (eIdx e).1.1 + (eIdx e).1.2 ≤ k := (hE_mem (eIdx e).1 (eIdx e).2).1
        have hsc : iteratedDeriv j (fun x => R⁻¹ * monFun e x) x =
            R⁻¹ * iteratedDeriv j (monFun e) x :=
          iteratedDeriv_const_mul_field (n := j) (c := R⁻¹) (f := monFun e) (x := x)
        rw [hsc, abs_mul, abs_of_pos (inv_pos.mpr hR_pos)]
        have hb := hmb.2 j hjle x (hIoo_sub hx)
        have hR_ge : (((eIdx e).1.1 + (eIdx e).1.2 + 2 : ℕ) : ℝ) ^ j ≤ R := by
          have h1 : (((eIdx e).1.1 + (eIdx e).1.2 + 2 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : (eIdx e).1.1 + (eIdx e).1.2 + 2 ≤ k + 2)
          have h2 : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 2)
          rw [hR_eq]
          calc
            (((eIdx e).1.1 + (eIdx e).1.2 + 2 : ℕ) : ℝ) ^ j
              ≤ ((k + 2 : ℕ) : ℝ) ^ j := by gcongr
            _ ≤ ((k + 2 : ℕ) : ℝ) ^ (s - 1) := pow_le_pow_right₀ h2 hjle
        calc
          R⁻¹ * |iteratedDeriv j (monFun e) x|
            ≤ R⁻¹ * (((eIdx e).1.1 + (eIdx e).1.2 + 2 : ℕ) : ℝ) ^ j :=
              mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (le_of_lt hR_pos))
          _ ≤ R⁻¹ * R := mul_le_mul_of_nonneg_left hR_ge (inv_nonneg.mpr (le_of_lt hR_pos))
          _ = 1 := inv_mul_cancel₀ (ne_of_gt hR_pos))
      rw [← hS2_eq] at hdb
      calc
        R ^ s * |(Matrix.of fun e r : Fin s => R⁻¹ * monFun e (t r)).det|
          ≤ R ^ s * ((s.factorial : ℝ) * (v - u) ^ S2) :=
            mul_le_mul_of_nonneg_left hdb (pow_nonneg (le_of_lt hR_pos) s)
        _ = C₁ * (v - u) ^ S2 := by rw [hC₁_eq]; ring
    have hz_int : ∀ (r : Fin s) (j : Fin 2), ∃ n : ℤ, (L : ℝ) * z r j = (n : ℝ) :=
      fun r j => (hz r).1.2 j
    choose nInt hnInt using hz_int
    let M_int : Matrix (Fin s) (Fin s) ℤ := Matrix.of fun e r =>
      (nInt r 0) ^ (eIdx e).1.1 * (nInt r 1) ^ (eIdx e).1.2
    have hscale : (L : ℝ) ^ D * (Matrix.of fun e r : Fin s => vPt (z r) e).det =
        ((M_int.det : ℤ) : ℝ) := by
      have hD_prod : (L : ℝ) ^ D = ∏ e : Fin s, (L : ℝ) ^ ((eIdx e).1.1 + (eIdx e).1.2) := by
        rw [Finset.prod_pow_eq_pow_sum]
        congr 1
        rw [← hE_sum]
        exact ((Equiv.sum_comp eIdx (fun u : E => u.1.1 + u.1.2)).trans
          (Finset.sum_coe_sort E (fun u => u.1 + u.2))).symm
      rw [hD_prod, ← Matrix.det_mul_column]
      have hmat_eq : (Matrix.of fun i j : Fin s =>
          (L : ℝ) ^ ((eIdx i).1.1 + (eIdx i).1.2) *
            (Matrix.of fun e r : Fin s => vPt (z r) e) i j) =
          M_int.map (Int.castRingHom ℝ) := by
        ext e r
        simp only [Matrix.of_apply, Matrix.map_apply, vPt, M_int, eq_intCast,
          Int.cast_mul, Int.cast_pow, ← hnInt r 0, ← hnInt r 1]
        rw [pow_add, mul_pow, mul_pow]
        ring
      rw [hmat_eq]
      exact (RingHom.map_det (Int.castRingHom ℝ) M_int).symm
    have habs_lt1 : |((M_int.det : ℤ) : ℝ)| < 1 := by
      rw [← hscale, abs_mul, abs_of_pos (pow_pos hL_pos D)]
      calc
        (L : ℝ) ^ D * |(Matrix.of fun e r : Fin s => vPt (z r) e).det|
          ≤ (L : ℝ) ^ D * (C₁ * (v - u) ^ S2) :=
            mul_le_mul_of_nonneg_left hdet_upper (pow_nonneg (le_of_lt hL_pos) D)
        _ = (L : ℝ) ^ D * (C₁ * (1 / (K : ℝ)) ^ S2) := by rw [hlen]
        _ < (L : ℝ) ^ D * ((L : ℝ) ^ D)⁻¹ :=
            mul_lt_mul_of_pos_left hK_pow (pow_pos hL_pos D)
        _ = 1 := mul_inv_cancel₀ (ne_of_gt (pow_pos hL_pos D))
    have hint_zero : M_int.det = 0 := by
      have hlt1 : |M_int.det| < 1 := by exact_mod_cast habs_lt1
      rw [abs_lt] at hlt1
      omega
    rw [hint_zero, Int.cast_zero] at hscale
    exact (mul_eq_zero.mp hscale).resolve_left (ne_of_gt (pow_pos hL_pos D))
  obtain ⟨c, hc_ne, hc_van⟩ := exists_nonzero_vanishing_of_det_zero (by omega : 0 < s)
    SI vPt hdet_zero
  let g : PlanePolynomial := ∑ e : Fin s,
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![(eIdx e).1.1, (eIdx e).1.2]) (c e)
  have hmon_inj : Function.Injective (fun e : Fin s =>
      Finsupp.equivFunOnFinite.symm ![(eIdx e).1.1, (eIdx e).1.2]) := by
    intro e₁ e₂ heq
    have h0 : (eIdx e₁).1.1 = (eIdx e₂).1.1 := by
      have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq; simpa using this
    have h1 : (eIdx e₁).1.2 = (eIdx e₂).1.2 := by
      have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq; simpa using this
    exact eIdx.injective (Subtype.ext (Prod.ext h0 h1))
  have hg_coeff : ∀ e : Fin s,
      g.coeff (Finsupp.equivFunOnFinite.symm ![(eIdx e).1.1, (eIdx e).1.2]) = c e := by
    intro e
    simp only [g, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single e]
    · simp
    · intro e' _ hne
      have : Finsupp.equivFunOnFinite.symm ![(eIdx e').1.1, (eIdx e').1.2] ≠
          Finsupp.equivFunOnFinite.symm ![(eIdx e).1.1, (eIdx e).1.2] :=
        fun h => hne (hmon_inj h)
      simp [this]
    · intro hnot; exact absurd (Finset.mem_univ e) hnot
  have hg_ne : g ≠ 0 := by
    intro hg0
    apply hc_ne
    ext e
    have := hg_coeff e
    rw [hg0, MvPolynomial.coeff_zero] at this
    exact this.symm
  have hg_supp : ∀ m ∈ g.support, ∃ e : Fin s,
      m = Finsupp.equivFunOnFinite.symm ![(eIdx e).1.1, (eIdx e).1.2] := by
    intro m hm
    rw [MvPolynomial.mem_support_iff] at hm
    simp only [g, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hm
    by_contra hall
    push Not at hall
    apply hm
    refine Finset.sum_eq_zero fun e _ => ?_
    simp [Ne.symm (hall e)]
  have hg_deg : g.totalDegree ≤ k := by
    rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun m hm => ?_
    obtain ⟨e, rfl⟩ := hg_supp m hm
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    exact (hE_mem (eIdx e).1 (eIdx e).2).1
  have hq_not_dvd : ¬ (q ∣ g) := by
    refine deglex_not_dvd hq_supp hq_max hg_ne fun m hm => ?_
    obtain ⟨e, rfl⟩ := hg_supp m hm
    exact (hE_mem (eIdx e).1 (eIdx e).2).2
  have hg_van : ∀ z ∈ SI, MvPolynomial.eval z g = 0 := by
    intro z hz
    simp only [g, map_sum, MvPolynomial.eval_monomial]
    have hterm : ∀ e : Fin s,
        c e * (Finsupp.equivFunOnFinite.symm ![(eIdx e).1.1, (eIdx e).1.2]).prod
          (fun j n => z j ^ n) = c e * vPt z e := by
      intro e
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
      rfl
    simp_rw [hterm]
    exact hc_van z hz
  have hSI_sub : SI ⊆ {z : Point | MvPolynomial.eval z q = 0 ∧ MvPolynomial.eval z g = 0} :=
    fun z hz => ⟨hz.1.1.2, hg_van z hz⟩
  obtain ⟨hfin_bez, hcard_bez⟩ := hBez q g hq_irred hq_deg hg_ne hg_deg hq_not_dvd
  exact ⟨hfin_bez.subset hSI_sub, le_trans (Set.ncard_le_ncard hSI_sub hfin_bez) hcard_bez⟩

private lemma chart_lattice_bound
    {K B : ℕ} (hK_pos : 0 < K) (latScaled : Set Point) (φ_c : ℝ → Point)
    (hsub : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → v - u = 1 / (K : ℝ) →
      (latScaled ∩ (φ_c '' Set.Ioo u v)).Finite ∧ (latScaled ∩ (φ_c '' Set.Ioo u v)).ncard ≤ B) :
    (latScaled ∩ (φ_c '' Set.Ioo 0 1)).Finite ∧
    (latScaled ∩ (φ_c '' Set.Ioo 0 1)).ncard ≤ K * (B + 1) := by
  have hK_pos_r : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
  let Sopen : Fin K → Set Point := fun j =>
    latScaled ∩ (φ_c '' Set.Ioo ((j.1 : ℝ) / (K : ℝ)) (((j.1 + 1 : ℕ) : ℝ) / (K : ℝ)))
  let Sbdry : Set Point :=
    (fun j : Fin K => φ_c (((j.1 + 1 : ℕ) : ℝ) / (K : ℝ))) '' Set.univ
  have hcover_ci : latScaled ∩ (φ_c '' Set.Ioo 0 1) ⊆ (⋃ j : Fin K, Sopen j) ∪ Sbdry := by
    rintro z ⟨hz_lat, t, ht_mem, rfl⟩
    have hKt_pos : 0 < (K : ℝ) * t := mul_pos hK_pos_r ht_mem.1
    have hKt_lt : (K : ℝ) * t < (K : ℝ) := by
      simpa using mul_lt_mul_of_pos_left ht_mem.2 hK_pos_r
    let jnat : ℕ := ⌊(K : ℝ) * t⌋₊
    have hj_lt : jnat < K := (Nat.floor_lt (le_of_lt hKt_pos)).mpr hKt_lt
    have hj_le : (jnat : ℝ) ≤ (K : ℝ) * t := Nat.floor_le (le_of_lt hKt_pos)
    have hj_lt1 : (K : ℝ) * t < (jnat : ℝ) + 1 := Nat.lt_floor_add_one _
    by_cases heq : (jnat : ℝ) = (K : ℝ) * t
    · right
      have hj_pos : 0 < jnat := by
        have : (0 : ℝ) < (jnat : ℝ) := by linarith
        exact_mod_cast this
      refine ⟨⟨jnat - 1, by omega⟩, Set.mem_univ _, ?_⟩
      dsimp only
      congr 1
      have h1 : ((jnat - 1 + 1 : ℕ) : ℝ) = (jnat : ℝ) := by
        exact_mod_cast (by omega : jnat - 1 + 1 = jnat)
      rw [h1, heq, mul_div_cancel_left₀ _ (ne_of_gt hK_pos_r)]
    · left
      refine Set.mem_iUnion.mpr ⟨⟨jnat, hj_lt⟩, hz_lat, t, ?_, rfl⟩
      constructor
      · rw [div_lt_iff₀ hK_pos_r]
        have : (jnat : ℝ) < (K : ℝ) * t := lt_of_le_of_ne hj_le heq
        linarith
      · rw [lt_div_iff₀ hK_pos_r]
        push_cast; linarith
  have hSopen_prop : ∀ j : Fin K, (Sopen j).Finite ∧ (Sopen j).ncard ≤ B := by
    intro j
    refine hsub ((j.1 : ℝ) / (K : ℝ)) (((j.1 + 1 : ℕ) : ℝ) / (K : ℝ))
      (div_nonneg (Nat.cast_nonneg _) (le_of_lt hK_pos_r)) ?_ ?_ ?_
    · rw [div_lt_div_iff_of_pos_right hK_pos_r]; push_cast; linarith
    · rw [div_le_one hK_pos_r]; exact_mod_cast (by omega : j.1 + 1 ≤ K)
    · rw [← sub_div]; push_cast; ring
  have hfin_open : (⋃ j : Fin K, Sopen j).Finite :=
    Set.finite_iUnion fun j => (hSopen_prop j).1
  have hfin_bdry : Sbdry.Finite := Set.finite_univ.image _
  have hfin_union : ((⋃ j : Fin K, Sopen j) ∪ Sbdry).Finite := hfin_open.union hfin_bdry
  refine ⟨hfin_union.subset hcover_ci, ?_⟩
  have hcard_open : (⋃ j : Fin K, Sopen j).ncard ≤ K * B := by
    calc
      (⋃ j : Fin K, Sopen j).ncard
        ≤ ∑ j : Fin K, (Sopen j).ncard := ncard_iUnion_le Sopen
      _ ≤ ∑ _j : Fin K, B := Finset.sum_le_sum fun j _ => (hSopen_prop j).2
      _ = K * B := by simp
  have hcard_bdry : Sbdry.ncard ≤ K := by
    calc
      Sbdry.ncard ≤ (Set.univ : Set (Fin K)).ncard := Set.ncard_image_le Set.finite_univ
      _ = K := by simp
  calc
    (latScaled ∩ (φ_c '' Set.Ioo 0 1)).ncard
      ≤ ((⋃ j : Fin K, Sopen j) ∪ Sbdry).ncard := Set.ncard_le_ncard hcover_ci hfin_union
    _ ≤ (⋃ j : Fin K, Sopen j).ncard + Sbdry.ncard := Set.ncard_union_le _ _
    _ ≤ K * B + K := Nat.add_le_add hcard_open hcard_bdry
    _ = K * (B + 1) := by ring

private lemma conjunct3_bombieri_pila
    (h1 : ∀ d r : ℕ, 0 < d →
      ∃ M : ℕ, ∀ p : PlanePolynomial, p ≠ 0 → p.totalDegree ≤ d →
        ∃ (m : ℕ) (φ : Fin m → ℝ → Point),
          m ≤ M ∧
          unitCurve p = (⋃ i, φ i '' Set.Ioo 0 1) ∧
          ∀ i : Fin m, (ContDiffOn ℝ r (φ i) (Set.Ioo 0 1)) ∧
            ∀ j ≤ r, ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ a : Fin 2,
              |iteratedDeriv j (fun u => φ i u a) t| ≤ 1)
    (h2 : ∀ d k : ℕ, 0 < d →
      ∃ B : ℕ, ∀ p q : PlanePolynomial,
        Irreducible p → p.totalDegree = d → q ≠ 0 → q.totalDegree ≤ k → ¬ (p ∣ q) →
        ({x : Point | MvPolynomial.eval x p = 0 ∧ MvPolynomial.eval x q = 0} : Set Point).Finite ∧
        ({x : Point | MvPolynomial.eval x p = 0 ∧ MvPolynomial.eval x q = 0} : Set Point).ncard ≤ B) :
    ∀ (d : ℕ) (ε : ℝ), 0 < d → 0 < ε →
      ∃ C : ℝ, 0 < C ∧
        ∀ (p : PlanePolynomial) (a : Point) (N : ℝ),
          Irreducible p → p.totalDegree = d → 1 ≤ N →
          (latticeCount p a N : ℝ) ≤ C * N ^ ((d : ℝ)⁻¹ + ε) := by
  intro d ε hd hε
  obtain ⟨m_deg, hm_pos, hdeg_prop⟩ := exists_good_degree d hd ε hε
  set k : ℕ := d + m_deg with hk_def
  set s : ℕ := d * (2 * m_deg + d + 3) / 2 with hs_def
  have hs_eq : 2 * s = d * (2 * m_deg + d + 3) := by
    have hdiv : 2 ∣ d * (2 * m_deg + d + 3) := by
      rcases Nat.even_or_odd d with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨t * (2 * m_deg + (t + t) + 3), by ring⟩
      · exact ⟨(2 * t + 1) * (m_deg + t + 2), by ring⟩
    omega
  -- Compute D uniformly using α = d, β = 0
  have hE₀ := mon_basis_stats d m_deg d 0 (by omega)
  set D : ℕ := ∑ q ∈ (((Finset.range (k + 1)).product (Finset.range (k + 1))).filter
    (fun q => q.1 + q.2 ≤ k ∧ ¬ (d ≤ q.1 ∧ 0 ≤ q.2))), (q.1 + q.2)
  have hD_eq : 6 * D + 3 * d * (m_deg + 1) * (m_deg + 2) + 2 * m_deg * (m_deg + 1) * (m_deg + 2) =
      2 * (d + m_deg) * (d + m_deg + 1) * (d + m_deg + 2) := hE₀.2
  obtain ⟨hs2, hS2_pos, hratio⟩ := hdeg_prop s D hs_eq hD_eq
  set S2 : ℕ := s * (s - 1) / 2 with hS2_def
  obtain ⟨M, hYG⟩ := h1 d (s - 1) hd
  obtain ⟨B, hBez⟩ := h2 d k hd
  set R : ℝ := ((k + 2 : ℕ) : ℝ) ^ (s - 1) with hR_def
  have hR_ge1 : (1 : ℝ) ≤ R := by
    have : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 2)
    exact one_le_pow₀ this
  have hR_pos : (0 : ℝ) < R := lt_of_lt_of_le zero_lt_one hR_ge1
  set C₁ : ℝ := R ^ s * (s.factorial : ℝ) with hC₁_def
  have hC₁_pos : 0 < C₁ := mul_pos (pow_pos hR_pos s) (Nat.cast_pos.mpr (Nat.factorial_pos s))
  set C₂ : ℝ := (2 * C₁) ^ ((S2 : ℝ)⁻¹) + 2 with hC₂_def
  set C : ℝ := max 1 ((M : ℝ) * ((B : ℝ) + 1) * C₂ * (3 : ℝ) ^ ((d : ℝ)⁻¹ + ε)) with hC_def
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro p a N hp_irred hp_deg hN1
  let a₀ : Fin 2 → ℤ := fun j => ⌊a j⌋
  set L : ℕ := ⌈N⌉₊ + 1 with hL_def
  have hL_ge2 : 2 ≤ L := by
    have : 1 ≤ ⌈N⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have : N ≤ 0 := Nat.ceil_eq_zero.mp h0
      linarith)
    omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hL_geN1 : N + 1 ≤ (L : ℝ) := by
    have hle : N ≤ (⌈N⌉₊ : ℝ) := Nat.le_ceil N
    have hLcast : (L : ℝ) = (⌈N⌉₊ : ℝ) + 1 := by simp [hL_def]
    linarith
  have hL_le3N : (L : ℝ) ≤ 3 * N := by
    have hlt : (⌈N⌉₊ : ℝ) < N + 1 := Nat.ceil_lt_add_one (by linarith)
    have hLcast : (L : ℝ) = (⌈N⌉₊ : ℝ) + 1 := by simp [hL_def]
    linarith
  obtain ⟨q, hq_irred, hq_deg, hq_eval⟩ := affine_rescale_poly hL_pos a₀ p hp_irred hp_deg
  have hq_ne : q ≠ 0 := hq_irred.ne_zero
  obtain ⟨m_ch, φ, hm_le, hcover, hφ_reg⟩ := hYG q hq_ne (by omega)
  obtain ⟨α, β, hαβ, hq_supp, hq_max⟩ := exists_deglex_max hq_ne
  rw [hq_deg] at hαβ
  let E := (((Finset.range (k + 1)).product (Finset.range (k + 1))).filter
    (fun u => u.1 + u.2 ≤ k ∧ ¬ (α ≤ u.1 ∧ β ≤ u.2)))
  have hE_stats := mon_basis_stats d m_deg α β hαβ
  have hE_card_eq : 2 * E.card = d * (2 * m_deg + d + 3) := by
    simpa only [E, hk_def] using hE_stats.1
  have hE_sum_eq : 6 * (∑ u ∈ E, (u.1 + u.2)) + 3 * d * (m_deg + 1) * (m_deg + 2) +
      2 * m_deg * (m_deg + 1) * (m_deg + 2) =
      2 * (d + m_deg) * (d + m_deg + 1) * (d + m_deg + 2) := by
    simpa only [E, hk_def] using hE_stats.2
  have hE_card : E.card = s := by omega
  have hE_sum : ∑ u ∈ E, (u.1 + u.2) = D := by omega
  have hE_mem : ∀ u ∈ E, u.1 + u.2 ≤ k ∧ ¬ (α ≤ u.1 ∧ β ≤ u.2) :=
    fun u hu => (Finset.mem_filter.mp hu).2
  let eIdx : Fin s ≃ E := (finCongr hE_card.symm).trans E.equivFin.symm
  obtain ⟨K, hK_pos, hK_pow, hK_ub⟩ :=
    K_bounds hd hε hS2_pos hC₁_pos hC₂_def hL_ge2 hL_le3N hN1 hratio
  -- Scaled lattice set in unitCurve q
  let latOrig : Set (Fin 2 → ℤ) :=
    {x : Fin 2 → ℤ | (fun i => (x i : ℝ)) ∈ square a N ∧
      MvPolynomial.eval (fun i => (x i : ℝ)) p = 0}
  let latScaled : Set Point :=
    {z : Point | z ∈ unitCurve q ∧ ∀ j : Fin 2, ∃ n : ℤ, (L : ℝ) * z j = (n : ℝ)}
  let mapPt : (Fin 2 → ℤ) → Point := fun x j => ((x j - a₀ j : ℤ) : ℝ) / (L : ℝ)
  have hmap_inj : Function.Injective mapPt := by
    intro x₁ x₂ heq
    ext j
    have h := congrFun heq j
    simp only [mapPt] at h
    have h' : ((x₁ j - a₀ j : ℤ) : ℝ) = ((x₂ j - a₀ j : ℤ) : ℝ) :=
      (div_left_inj' (ne_of_gt hL_pos)).mp h
    have h'' : x₁ j - a₀ j = x₂ j - a₀ j := Int.cast_injective h'
    omega
  have hmap_mem : ∀ x ∈ latOrig, mapPt x ∈ latScaled := by
    intro x hx
    obtain ⟨hsq, hev⟩ := hx
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro j
      have hj := hsq j
      have ha0_le : (a₀ j : ℝ) ≤ a j := Int.floor_le (a j)
      have ha0_gt : a j - 1 < (a₀ j : ℝ) := by linarith [Int.lt_floor_add_one (a j)]
      simp only [mapPt, Pi.zero_apply, zero_add]
      constructor
      · apply div_nonneg _ (le_of_lt hL_pos)
        push_cast; linarith [hj.1]
      · rw [div_le_one hL_pos]
        push_cast; linarith [hj.2, hL_geN1]
    · rw [hq_eval]
      have harg : (fun j => (a₀ j : ℝ) + (L : ℝ) * mapPt x j) = fun j => (x j : ℝ) := by
        ext j
        simp only [mapPt]
        rw [mul_div_cancel₀ _ (ne_of_gt hL_pos)]
        push_cast; ring
      rw [harg]
      exact hev
    · intro j
      refine ⟨x j - a₀ j, ?_⟩
      simp only [mapPt]
      rw [mul_div_cancel₀ _ (ne_of_gt hL_pos)]
  have hchart_bound : ∀ ci : Fin m_ch,
      (latScaled ∩ (φ ci '' Set.Ioo 0 1)).Finite ∧
      (latScaled ∩ (φ ci '' Set.Ioo 0 1)).ncard ≤ K * (B + 1) := fun ci =>
    chart_lattice_bound hK_pos latScaled (φ ci) (fun u v hu0 huv hv1 hlen =>
      subinterval_lattice_bound hs2 hS2_def hR_pos hR_def hC₁_def hL_pos hK_pow
        hq_irred hq_deg hq_supp hq_max E hE_mem hE_sum eIdx hBez (φ ci) (hφ_reg ci)
        hu0 huv hv1 hlen)
  -- Combine all m_ch charts
  have hlatScaled_cover : latScaled ⊆ ⋃ ci : Fin m_ch, (latScaled ∩ (φ ci '' Set.Ioo 0 1)) := by
    intro z hz
    have hmem : z ∈ ⋃ ci : Fin m_ch, φ ci '' Set.Ioo 0 1 := by
      rw [← hcover]; exact hz.1
    obtain ⟨ci, hci⟩ := Set.mem_iUnion.mp hmem
    exact Set.mem_iUnion.mpr ⟨ci, hz, hci⟩
  have hfin_scaled : latScaled.Finite :=
    (Set.finite_iUnion fun ci => (hchart_bound ci).1).subset hlatScaled_cover
  have hcard_scaled : latScaled.ncard ≤ M * (K * (B + 1)) := by
    calc
      latScaled.ncard
        ≤ (⋃ ci : Fin m_ch, (latScaled ∩ (φ ci '' Set.Ioo 0 1))).ncard :=
          Set.ncard_le_ncard hlatScaled_cover (Set.finite_iUnion fun ci => (hchart_bound ci).1)
      _ ≤ ∑ ci : Fin m_ch, (latScaled ∩ (φ ci '' Set.Ioo 0 1)).ncard :=
          ncard_iUnion_le (fun ci => latScaled ∩ (φ ci '' Set.Ioo 0 1))
      _ ≤ ∑ _ci : Fin m_ch, K * (B + 1) := Finset.sum_le_sum fun ci _ => (hchart_bound ci).2
      _ = m_ch * (K * (B + 1)) := by simp
      _ ≤ M * (K * (B + 1)) := Nat.mul_le_mul_right _ hm_le
  have hcard_orig : latticeCount p a N ≤ M * (K * (B + 1)) := by
    have hsub : mapPt '' latOrig ⊆ latScaled := by
      rintro z ⟨x, hx, rfl⟩; exact hmap_mem x hx
    have hfin_orig : latOrig.Finite :=
      (hfin_scaled.subset hsub).of_finite_image (hmap_inj.injOn)
    have heq_img : (mapPt '' latOrig).ncard = latOrig.ncard :=
      Set.ncard_image_of_injective latOrig hmap_inj
    change latOrig.ncard ≤ _
    rw [← heq_img]
    exact le_trans (Set.ncard_le_ncard hsub hfin_scaled) hcard_scaled
  calc
    (latticeCount p a N : ℝ)
      ≤ ((M * (K * (B + 1)) : ℕ) : ℝ) := by exact_mod_cast hcard_orig
    _ = (M : ℝ) * ((B : ℝ) + 1) * (K : ℝ) := by push_cast; ring
    _ ≤ (M : ℝ) * ((B : ℝ) + 1) * (C₂ * (3 : ℝ) ^ ((d : ℝ)⁻¹ + ε) * N ^ ((d : ℝ)⁻¹ + ε)) := by
        gcongr
    _ = ((M : ℝ) * ((B : ℝ) + 1) * C₂ * (3 : ℝ) ^ ((d : ℝ)⁻¹ + ε)) * N ^ ((d : ℝ)⁻¹ + ε) := by
        ring
    _ ≤ C * N ^ ((d : ℝ)⁻¹ + ε) := by
        gcongr
        exact le_max_right _ _

/-- Uniform Yomdin-Gromov C^r parametrization for nonzero real plane curves of degree at most d
in the unit square. -/
def H1 : Prop :=
  ∀ d r : ℕ, 0 < d →
    ∃ M : ℕ, ∀ p : PlanePolynomial, p ≠ 0 → p.totalDegree ≤ d →
      ∃ (m : ℕ) (φ : Fin m → ℝ → Point),
        m ≤ M ∧
        unitCurve p = (⋃ i, φ i '' Set.Ioo 0 1) ∧
        ∀ i : Fin m, (ContDiffOn ℝ r (φ i) (Set.Ioo 0 1)) ∧
          ∀ j ≤ r, ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ a : Fin 2,
            |iteratedDeriv j (fun u => φ i u a) t| ≤ 1

/-- Uniform Bezout bound: an irreducible plane polynomial of degree d and a nonzero polynomial of
degree at most k not divisible by it have finitely many common real zeros, with cardinality
bounded uniformly in terms of d and k. -/
def H2 : Prop :=
  ∀ d k : ℕ, 0 < d →
    ∃ B : ℕ, ∀ p q : PlanePolynomial,
      Irreducible p → p.totalDegree = d → q ≠ 0 → q.totalDegree ≤ k → ¬ (p ∣ q) →
      ({x : Point | MvPolynomial.eval x p = 0 ∧ MvPolynomial.eval x q = 0} : Set Point).Finite ∧
      ({x : Point | MvPolynomial.eval x p = 0 ∧ MvPolynomial.eval x q = 0} : Set Point).ncard ≤ B

end OMA.R_mo_333673_R1

section
open Polynomial

/-!
A resultant gives a polynomial constraint on the second coordinate of every common zero.
Interchanging the variables gives the other coordinate constraint. The Sylvester matrix
bounds the resultant degree uniformly in the input degrees.
-/

namespace OMA.Mo333673Intersection

private noncomputable def asPolynomial :
    MvPolynomial (Fin 2) ℝ ≃ₐ[ℝ] Polynomial (Polynomial ℝ) :=
  (MvPolynomial.finSuccEquiv ℝ 1).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)))

private lemma coeff_asPolynomial (p : MvPolynomial (Fin 2) ℝ) (i j : ℕ) :
    ((asPolynomial p).coeff i).coeff j =
      p.coeff ((Finsupp.single (default : Fin 1) j).cons i) := by
  change ((Polynomial.map (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)).toRingHom
    (MvPolynomial.finSuccEquiv ℝ 1 p)).coeff i).coeff j = _
  rw [Polynomial.coeff_map]
  exact (MvPolynomial.coeff_uniqueAlgEquiv _ _ _).trans
    (MvPolynomial.finSuccEquiv_coeff_coeff _ _ _)

private lemma coeff_natDegree_le (p : MvPolynomial (Fin 2) ℝ) (i : ℕ) :
    ((asPolynomial p).coeff i).natDegree ≤ p.totalDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeff_asPolynomial]
  by_contra hn
  have hm := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hn)
  have he : (((Finsupp.single (default : Fin 1) j).cons i : Fin 2 →₀ ℕ).sum fun _ e => e) =
      i + j := by rw [Finsupp.sum_cons]; simp
  rw [he] at hm
  omega

private lemma natDegree_le (p : MvPolynomial (Fin 2) ℝ) :
    (asPolynomial p).natDegree ≤ p.totalDegree := by
  change ((MvPolynomial.finSuccEquiv ℝ 1 p).map
      (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)).toRingHom).natDegree ≤ _
  rw [Polynomial.natDegree_map_eq_of_injective
    (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)).injective, MvPolynomial.natDegree_finSuccEquiv]
  exact p.degreeOf_le_totalDegree 0

private lemma eval_asPolynomial (p : MvPolynomial (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    ((asPolynomial p).map (Polynomial.evalRingHom (x 1))).eval (x 0) =
      MvPolynomial.eval x p := by
  have hx : x = Fin.cons (x 0) (fun _ : Fin 1 => x 1) := by
    funext j
    fin_cases j <;> rfl
  conv_rhs => rw [hx, MvPolynomial.eval_eq_eval_mv_eval']
  have he : (Polynomial.evalRingHom (x 1)).comp
      (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)).toRingHom =
      MvPolynomial.eval (fun _ : Fin 1 => x 1) := by
    apply RingHom.ext
    intro f
    exact MvPolynomial.eval₂_uniqueAlgEquiv (σ := Fin 1) (f := f)
      (φ := RingHom.id ℝ) (a := fun _ => x 1)
  change ((Polynomial.map (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)).toRingHom _).map
    (Polynomial.evalRingHom (x 1))).eval (x 0) = _
  rw [Polynomial.map_map, he]
  rfl

private lemma natDegree_det_le {n L : ℕ}
    (M : Matrix (Fin n) (Fin n) (Polynomial ℝ))
    (hM : ∀ i j, (M i j).natDegree ≤ L) :
    M.det.natDegree ≤ n * L := by
  classical
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  have hs : (Equiv.Perm.sign σ • ∏ i : Fin n, M (σ i) i).natDegree =
      (∏ i : Fin n, M (σ i) i).natDegree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · simp [h]
    · simp [h, Units.neg_smul]
  rw [hs]
  calc
    _ ≤ ∑ i : Fin n, (M (σ i) i).natDegree := Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _i : Fin n, L := Finset.sum_le_sum fun i _ => hM _ _
    _ = n * L := by simp

private lemma resultant_natDegree_le (f g : Polynomial (Polynomial ℝ)) (L : ℕ)
    (hf : ∀ i, (f.coeff i).natDegree ≤ L) (hg : ∀ i, (g.coeff i).natDegree ≤ L) :
    (f.resultant g).natDegree ≤ (f.natDegree + g.natDegree) * L := by
  apply natDegree_det_le
  intro i j
  induction j using Fin.addCases with
  | left j =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs
      · exact hg _
      · simp
  | right j =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs
      · exact hf _
      · simp

private lemma nonzero_resultant (f g : Polynomial (Polynomial ℝ))
    (hf : Irreducible f) (hfpos : f.natDegree ≠ 0) (hdiv : ¬ f ∣ g) :
    f.resultant g ≠ 0 := by
  let K := FractionRing (Polynomial ℝ)
  let a := algebraMap (Polynomial ℝ) K
  have ha := IsFractionRing.injective (Polynomial ℝ) K
  have hprim := hf.isPrimitive hfpos
  have hfi : Irreducible (f.map a) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map (K := K)).mp hf
  have hnd : ¬ f.map a ∣ g.map a := by
    exact fun h => hdiv ((hprim.dvd_iff_fraction_map_dvd_fraction_map K).mpr h)
  have hc : IsCoprime (f.map a) (g.map a) :=
    (hfi.isCoprime_or_dvd _).resolve_right hnd
  have hr := Polynomial.resultant_ne_zero _ _ hc
  rw [Polynomial.natDegree_map_eq_of_injective ha, Polynomial.natDegree_map_eq_of_injective ha,
    Polynomial.resultant_map_map] at hr
  exact fun h => hr (by rw [h, map_zero])

private lemma eval_resultant_eq_zero (f g : Polynomial (Polynomial ℝ))
    (hfpos : f.natDegree ≠ 0) (x y : ℝ)
    (hf : (f.map (Polynomial.evalRingHom x)).eval y = 0)
    (hg : (g.map (Polynomial.evalRingHom x)).eval y = 0) :
    (f.resultant g).eval x = 0 := by
  obtain ⟨u, v, -, -, huv⟩ :=
    Polynomial.exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl (.inl hfpos)
  have h := congrArg (fun t : Polynomial (Polynomial ℝ) =>
    (t.map (Polynomial.evalRingHom x)).eval y) huv
  change (Polynomial.evalRingHom x) (f.resultant g) = 0
  simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    hf, hg, zero_mul, zero_add] using h.symm

private lemma projection (d k : ℕ) (p q : MvPolynomial (Fin 2) ℝ)
    (hp : Irreducible p) (hdiv : ¬ p ∣ q)
    (hd : p.totalDegree ≤ d) (hk : q.totalDegree ≤ k) :
    ∃ r : Polynomial ℝ, r ≠ 0 ∧ r.natDegree ≤ (d + k + 1) * max d k ∧
      ∀ x : Fin 2 → ℝ, MvPolynomial.eval x p = 0 → MvPolynomial.eval x q = 0 →
        r.eval (x 1) = 0 := by
  let f := asPolynomial p
  let g := asPolynomial q
  have hf : Irreducible f := hp.map asPolynomial
  have hfg : ¬ f ∣ g := fun h => hdiv ((map_dvd_iff asPolynomial).mp h)
  have fcoeff (i : ℕ) : (f.coeff i).natDegree ≤ max d k :=
    (coeff_natDegree_le p i).trans (hd.trans (le_max_left _ _))
  have gcoeff (i : ℕ) : (g.coeff i).natDegree ≤ max d k :=
    (coeff_natDegree_le q i).trans (hk.trans (le_max_right _ _))
  by_cases hf0 : f.natDegree = 0
  · have hfC : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hf0
    refine ⟨f.coeff 0, ?_, ?_, ?_⟩
    · intro hz
      exact hf.ne_zero (by simpa [hz] using hfC)
    · have hsize : 1 ≤ d + k + 1 := by omega
      exact (fcoeff 0).trans (by
        simpa only [one_mul] using Nat.mul_le_mul_right (max d k) hsize)
    · intro x hx _
      have h : (f.map (Polynomial.evalRingHom (x 1))).eval (x 0) = 0 :=
        (eval_asPolynomial p x).trans hx
      calc
        (f.coeff 0).eval (x 1) =
            (((Polynomial.C (f.coeff 0)).map (Polynomial.evalRingHom (x 1))).eval (x 0)) := by
          simp [Polynomial.evalRingHom]
        _ = 0 := by rw [← hfC]; exact h
  · refine ⟨f.resultant g, nonzero_resultant f g hf hf0 hfg, ?_, ?_⟩
    · apply (resultant_natDegree_le f g _ fcoeff gcoeff).trans
      apply Nat.mul_le_mul_right
      have hfd : f.natDegree ≤ d := (natDegree_le p).trans hd
      have hgk : g.natDegree ≤ k := (natDegree_le q).trans hk
      omega
    · intro x hx hqx
      exact eval_resultant_eq_zero f g hf0 (x 1) (x 0)
        ((eval_asPolynomial p x).trans hx) ((eval_asPolynomial q x).trans hqx)

private lemma swap_projection (d k : ℕ) (p q : MvPolynomial (Fin 2) ℝ)
    (hp : Irreducible p) (hdiv : ¬ p ∣ q)
    (hd : p.totalDegree ≤ d) (hk : q.totalDegree ≤ k) :
    ∃ r : Polynomial ℝ, r ≠ 0 ∧ r.natDegree ≤ (d + k + 1) * max d k ∧
      ∀ x : Fin 2 → ℝ, MvPolynomial.eval x p = 0 → MvPolynomial.eval x q = 0 →
        r.eval (x 0) = 0 := by
  let e : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  let E := MvPolynomial.renameEquiv ℝ e
  have hdeg (t : MvPolynomial (Fin 2) ℝ) : (E t).totalDegree = t.totalDegree :=
    MvPolynomial.totalDegree_renameEquiv e t
  obtain ⟨r, hr, hrd, h⟩ := projection d k (E p) (E q) (hp.map E)
    (fun h => hdiv ((map_dvd_iff E).mp h)) ((hdeg p).trans_le hd) ((hdeg q).trans_le hk)
  refine ⟨r, hr, hrd, ?_⟩
  intro x hx hqx
  have heval (t : MvPolynomial (Fin 2) ℝ) : MvPolynomial.eval (x ∘ e) (E t) =
      MvPolynomial.eval x t := by
    change MvPolynomial.eval (x ∘ e) (MvPolynomial.rename e t) = _
    have hee : (x ∘ e) ∘ e = x := by
      funext j
      simp [e, Function.comp_apply]
    rw [MvPolynomial.eval_rename, hee]
  have h1 : (x ∘ e) 1 = x 0 := by simp [e]
  simpa only [h1] using h (x ∘ e) ((heval p).trans hx) ((heval q).trans hqx)

private lemma intersection_bound (d k : ℕ) (p q : MvPolynomial (Fin 2) ℝ)
    (hp : Irreducible p) (hdiv : ¬ p ∣ q)
    (hd : p.totalDegree ≤ d) (hk : q.totalDegree ≤ k) :
    ({x : Fin 2 → ℝ | MvPolynomial.eval x p = 0 ∧ MvPolynomial.eval x q = 0} :
        Set (Fin 2 → ℝ)).Finite ∧
    ({x : Fin 2 → ℝ | MvPolynomial.eval x p = 0 ∧ MvPolynomial.eval x q = 0} :
        Set (Fin 2 → ℝ)).ncard ≤ ((d + k + 1) * max d k) ^ 2 := by
  classical
  obtain ⟨r₀, hr₀, hdeg₀, h₀⟩ := swap_projection d k p q hp hdiv hd hk
  obtain ⟨r₁, hr₁, hdeg₁, h₁⟩ := projection d k p q hp hdiv hd hk
  let t₀ := r₀.roots.toFinset
  let t₁ := r₁.roots.toFinset
  let pts := (t₀ ×ˢ t₁).image (fun t : ℝ × ℝ => ![t.1, t.2])
  have hs : {x : Fin 2 → ℝ | MvPolynomial.eval x p = 0 ∧ MvPolynomial.eval x q = 0}
      ⊆ (pts : Set (Fin 2 → ℝ)) := by
    intro x hx
    apply Finset.mem_image.mpr
    refine ⟨(x 0, x 1), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hr₀).mpr (h₀ x hx.1 hx.2))
    · exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hr₁).mpr (h₁ x hx.1 hx.2))
    · funext i
      fin_cases i <;> rfl
  have hcard (r : Polynomial ℝ) : r.roots.toFinset.card ≤ r.natDegree :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
  refine ⟨pts.finite_toSet.subset hs, (Set.ncard_le_ncard hs pts.finite_toSet).trans ?_⟩
  rw [Set.ncard_coe_finset, pow_two]
  calc
    pts.card ≤ (t₀ ×ˢ t₁).card := Finset.card_image_le
    _ = t₀.card * t₁.card := Finset.card_product _ _
    _ ≤ _ := Nat.mul_le_mul ((hcard r₀).trans hdeg₀) ((hcard r₁).trans hdeg₁)

end OMA.Mo333673Intersection
end

namespace OMA.YG

open OMA.S_mo_333673

/-- The Bezout constant. -/
def Bz (d k : ℕ) : ℕ := ((d + k + 1) * max d k) ^ 2

lemma bez (d k : ℕ) (p q : PlanePolynomial) (hp : Irreducible p) (hdiv : ¬ p ∣ q)
    (hd : p.totalDegree ≤ d) (hk : q.totalDegree ≤ k) :
    ({x : Point | MvPolynomial.eval x p = 0 ∧ MvPolynomial.eval x q = 0} : Set Point).Finite ∧
    ({x : Point | MvPolynomial.eval x p = 0 ∧ MvPolynomial.eval x q = 0} : Set Point).ncard
      ≤ Bz d k :=
  OMA.Mo333673Intersection.intersection_bound d k p q hp hdiv hd hk

end OMA.YG

namespace OMA.YG

open OMA.S_mo_333673

/-- A sequence of functions, each the derivative of the previous one on `S`. -/
def DSeq (S : Set ℝ) (g : ℕ → ℝ → ℝ) : Prop :=
  ∀ k, ∀ x ∈ S, HasDerivAt (g k) (g (k + 1) x) x

lemma DSeq.shift {S : Set ℝ} {g : ℕ → ℝ → ℝ} (hg : DSeq S g) : DSeq S (fun k => g (k + 1)) :=
  fun k x hx => hg (k + 1) x hx

lemma DSeq.mono {S T : Set ℝ} {g : ℕ → ℝ → ℝ} (hg : DSeq S g) (h : T ⊆ S) : DSeq T g :=
  fun k x hx => hg k x (h hx)

lemma DSeq.contDiffOn {S : Set ℝ} (hS : IsOpen S) : ∀ (n : ℕ) {g : ℕ → ℝ → ℝ}, DSeq S g →
    ContDiffOn ℝ n (g 0) S := by
  intro n
  induction n with
  | zero =>
    intro g hg
    have hc : ContinuousOn (g 0) S := fun x hx => (hg 0 x hx).continuousAt.continuousWithinAt
    exact contDiffOn_zero.mpr hc
  | succ n ih =>
    intro g hg
    have h := (contDiffOn_succ_iff_deriv_of_isOpen (𝕜 := ℝ) (n := (n : WithTop ℕ∞))
      (f := g 0) hS).mpr
    have h2 : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) (g 0) S := by
      refine h ⟨?_, ?_, ?_⟩
      · exact fun x hx => (hg 0 x hx).differentiableAt.differentiableWithinAt
      · intro hn
        exact absurd hn (by simp)
      · exact (ih hg.shift).congr (fun x hx => (hg 0 x hx).deriv)
    exact_mod_cast h2

lemma DSeq.iteratedDeriv_eq {S : Set ℝ} (hS : IsOpen S) {g : ℕ → ℝ → ℝ} (hg : DSeq S g) :
    ∀ k, ∀ x ∈ S, iteratedDeriv k (g 0) x = g k x := by
  intro k
  induction k with
  | zero => intro x _; simp
  | succ k ih =>
    intro x hx
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv k (g 0) =ᶠ[nhds x] g k := by
      filter_upwards [hS.mem_nhds hx] with y hy using ih y hy
    rw [he.deriv_eq]
    exact (hg k x hx).deriv

/-- A chart: `C^r` on the open unit interval with all derivatives of order at most `r` bounded
by one in each coordinate. -/
def Chart (r : ℕ) (φ : ℝ → Point) : Prop :=
  ContDiffOn ℝ r φ (Set.Ioo 0 1) ∧
    ∀ j ≤ r, ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ a : Fin 2, |iteratedDeriv j (fun u => φ u a) t| ≤ 1

/-- `S` is exactly the union of the images of at most `M` charts. -/
def Cov (r M : ℕ) (S : Set Point) : Prop :=
  ∃ L : List (ℝ → Point), L.length ≤ M ∧ (∀ φ ∈ L, Chart r φ) ∧
    S = ⋃ φ ∈ L, φ '' Set.Ioo (0 : ℝ) 1

lemma Cov.mono {r M M' : ℕ} {S : Set Point} (h : Cov r M S) (hM : M ≤ M') : Cov r M' S := by
  obtain ⟨L, hL, hc, hS⟩ := h
  exact ⟨L, hL.trans hM, hc, hS⟩

lemma Cov.empty (r : ℕ) : Cov r 0 ∅ := ⟨[], by simp, by simp, by simp⟩

lemma Cov.union {r M1 M2 : ℕ} {S1 S2 : Set Point} (h1 : Cov r M1 S1) (h2 : Cov r M2 S2) :
    Cov r (M1 + M2) (S1 ∪ S2) := by
  obtain ⟨L1, hL1, hc1, rfl⟩ := h1
  obtain ⟨L2, hL2, hc2, rfl⟩ := h2
  refine ⟨L1 ++ L2, by rw [List.length_append]; omega, ?_, ?_⟩
  · intro φ hφ
    rcases List.mem_append.mp hφ with h | h
    · exact hc1 φ h
    · exact hc2 φ h
  · ext z
    simp only [Set.mem_union, Set.mem_iUnion, exists_prop, List.mem_append]
    constructor
    · rintro (⟨φ, h, hz⟩ | ⟨φ, h, hz⟩)
      · exact ⟨φ, Or.inl h, hz⟩
      · exact ⟨φ, Or.inr h, hz⟩
    · rintro ⟨φ, h | h, hz⟩
      · exact Or.inl ⟨φ, h, hz⟩
      · exact Or.inr ⟨φ, h, hz⟩

lemma chart_of_dseq {r : ℕ} {gx gy : ℕ → ℝ → ℝ} (hx : DSeq (Set.Ioo 0 1) gx)
    (hy : DSeq (Set.Ioo 0 1) gy)
    (bx : ∀ k ≤ r, ∀ t ∈ Set.Ioo (0 : ℝ) 1, |gx k t| ≤ 1)
    (by' : ∀ k ≤ r, ∀ t ∈ Set.Ioo (0 : ℝ) 1, |gy k t| ≤ 1) :
    Chart r (fun t => ![gx 0 t, gy 0 t]) := by
  have e0 : (fun u : ℝ => (![gx 0 u, gy 0 u] : Point) 0) = gx 0 := by
    funext u; simp
  have e1 : (fun u : ℝ => (![gx 0 u, gy 0 u] : Point) 1) = gy 0 := by
    funext u; simp
  refine ⟨contDiffOn_pi' ?_, ?_⟩
  · intro i
    fin_cases i
    · show ContDiffOn ℝ r (fun u : ℝ => (![gx 0 u, gy 0 u] : Point) 0) _
      rw [e0]; exact hx.contDiffOn isOpen_Ioo r
    · show ContDiffOn ℝ r (fun u : ℝ => (![gx 0 u, gy 0 u] : Point) 1) _
      rw [e1]; exact hy.contDiffOn isOpen_Ioo r
  · intro j hj t ht a
    fin_cases a
    · show |iteratedDeriv j (fun u : ℝ => (![gx 0 u, gy 0 u] : Point) 0) t| ≤ 1
      rw [e0, hx.iteratedDeriv_eq isOpen_Ioo j t ht]; exact bx j hj t ht
    · show |iteratedDeriv j (fun u : ℝ => (![gx 0 u, gy 0 u] : Point) 1) t| ≤ 1
      rw [e1, hy.iteratedDeriv_eq isOpen_Ioo j t ht]; exact by' j hj t ht

lemma Cov.point (r : ℕ) (z : Point) (hz : ∀ a, |z a| ≤ 1) : Cov r 1 {z} := by
  refine ⟨[fun _ => z], by simp, ?_, ?_⟩
  · intro φ hφ
    rw [List.mem_singleton] at hφ
    subst hφ
    refine ⟨contDiffOn_const, ?_⟩
    intro j _ t _ a
    rw [iteratedDeriv_const]
    split_ifs
    · exact hz a
    · simp
  · have hne : (Set.Ioo (0 : ℝ) 1).Nonempty := ⟨1 / 2, by norm_num, by norm_num⟩
    simp [hne.image_const]

lemma Cov.finset (r : ℕ) (s : Finset Point) (hs : ∀ z ∈ s, ∀ a, |z a| ≤ 1) :
    Cov r s.card (s : Set Point) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Cov.empty r
  | insert z s hz ih =>
    have h1 := Cov.point r z (hs z (Finset.mem_insert_self z s))
    have h2 := ih (fun w hw => hs w (Finset.mem_insert_of_mem hw))
    have h3 := h1.union h2
    rw [Finset.card_insert_of_notMem hz, Finset.coe_insert]
    have : ({z} : Set Point) ∪ (s : Set Point) = insert z (s : Set Point) := rfl
    rw [← this]
    exact h3.mono (by omega)

lemma Cov.finite (r : ℕ) {S : Set Point} {B : ℕ} (hf : S.Finite) (hc : S.ncard ≤ B)
    (hs : ∀ z ∈ S, ∀ a, |z a| ≤ 1) : Cov r B S := by
  have h := Cov.finset r hf.toFinset (fun z hz => hs z (hf.mem_toFinset.mp hz))
  rw [hf.coe_toFinset, ← Set.ncard_eq_toFinset_card S hf] at h
  exact h.mono hc

lemma Cov.to_fin {r M : ℕ} {S : Set Point} (h : Cov r M S) :
    ∃ (m : ℕ) (φ : Fin m → ℝ → Point), m ≤ M ∧ S = (⋃ i, φ i '' Set.Ioo 0 1) ∧
      ∀ i : Fin m, (ContDiffOn ℝ r (φ i) (Set.Ioo 0 1)) ∧
        ∀ j ≤ r, ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ a : Fin 2,
          |iteratedDeriv j (fun u => φ i u a) t| ≤ 1 := by
  obtain ⟨L, hL, hc, rfl⟩ := h
  refine ⟨L.length, fun i => L.get i, hL, ?_, fun i => hc _ (List.get_mem L i)⟩
  ext z
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨φ, hφ, hz⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hφ
    exact ⟨i, hz⟩
  · rintro ⟨i, hz⟩
    exact ⟨L.get i, List.get_mem L i, hz⟩

/-- Exchange of the two coordinates. -/
def swapPt (z : Point) : Point := ![z 1, z 0]

lemma Chart.swap {r : ℕ} {φ : ℝ → Point} (h : Chart r φ) : Chart r (fun t => swapPt (φ t)) := by
  have hc := contDiffOn_pi.mp h.1
  refine ⟨contDiffOn_pi' ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hc 1
    · exact hc 0
  · intro j hj t ht a
    fin_cases a
    · exact h.2 j hj t ht 1
    · exact h.2 j hj t ht 0

lemma Cov.swap {r M : ℕ} {S : Set Point} (h : Cov r M S) : Cov r M (swapPt '' S) := by
  obtain ⟨L, hL, hc, rfl⟩ := h
  refine ⟨L.map (fun φ t => swapPt (φ t)), by simpa using hL, ?_, ?_⟩
  · intro ψ hψ
    obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hψ
    exact (hc φ hφ).swap
  · ext z
    simp only [Set.mem_image, Set.mem_iUnion, exists_prop, List.mem_map]
    constructor
    · rintro ⟨w, ⟨φ, hφ, t, ht, rfl⟩, rfl⟩
      exact ⟨_, ⟨φ, hφ, rfl⟩, t, ht, rfl⟩
    · rintro ⟨ψ, ⟨φ, hφ, rfl⟩, t, ht, rfl⟩
      exact ⟨φ t, ⟨φ, hφ, t, ht, rfl⟩, rfl⟩

end OMA.YG

namespace OMA.YG

open OMA.S_mo_333673
open Set

lemma sign_const {α β : ℝ} {v : ℝ → ℝ} (hc : ContinuousOn v (Ioo α β))
    (hne : ∀ x ∈ Ioo α β, v x ≠ 0) :
    (∀ x ∈ Ioo α β, 0 < v x) ∨ (∀ x ∈ Ioo α β, v x < 0) := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩⟩ := hcon
  have h0 : (0 : ℝ) ∈ Icc (v a) (v b) := ⟨ha', hb'⟩
  obtain ⟨c, hc', hc0⟩ := isPreconnected_Ioo.intermediate_value ha hb hc h0
  exact hne c hc' hc0

lemma abs_mono_of_sign {α β : ℝ} {v w : ℝ → ℝ} (hv : ∀ x ∈ Ioo α β, HasDerivAt v (w x) x)
    (hvs : (∀ x ∈ Ioo α β, v x = 0) ∨ (∀ x ∈ Ioo α β, 0 < v x) ∨ (∀ x ∈ Ioo α β, v x < 0))
    (hws : (∀ x ∈ Ioo α β, 0 ≤ w x) ∨ (∀ x ∈ Ioo α β, w x ≤ 0)) :
    MonotoneOn (fun x => |v x|) (Ioo α β) ∨ AntitoneOn (fun x => |v x|) (Ioo α β) := by
  have hcont : ContinuousOn v (Ioo α β) :=
    fun x hx => (hv x hx).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ v (interior (Ioo α β)) := by
    rw [interior_Ioo]
    exact fun x hx => (hv x hx).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn v (Ioo α β) ∨ AntitoneOn v (Ioo α β) := by
    rcases hws with h | h
    · left
      refine monotoneOn_of_deriv_nonneg (convex_Ioo α β) hcont hdiff ?_
      intro x hx
      rw [interior_Ioo] at hx
      rw [(hv x hx).deriv]
      exact h x hx
    · right
      refine antitoneOn_of_deriv_nonpos (convex_Ioo α β) hcont hdiff ?_
      intro x hx
      rw [interior_Ioo] at hx
      rw [(hv x hx).deriv]
      exact h x hx
  rcases hvs with h0 | hpos | hneg
  · left
    intro a ha b hb _
    show |v a| ≤ |v b|
    rw [h0 a ha, h0 b hb]
  · rcases hmono with hm | hm
    · left
      intro a ha b hb hab
      show |v a| ≤ |v b|
      rw [abs_of_pos (hpos a ha), abs_of_pos (hpos b hb)]
      exact hm ha hb hab
    · right
      intro a ha b hb hab
      show |v b| ≤ |v a|
      rw [abs_of_pos (hpos a ha), abs_of_pos (hpos b hb)]
      exact hm ha hb hab
  · rcases hmono with hm | hm
    · right
      intro a ha b hb hab
      show |v b| ≤ |v a|
      rw [abs_of_neg (hneg a ha), abs_of_neg (hneg b hb)]
      exact neg_le_neg (hm ha hb hab)
    · left
      intro a ha b hb hab
      show |v a| ≤ |v b|
      rw [abs_of_neg (hneg a ha), abs_of_neg (hneg b hb)]
      exact neg_le_neg (hm ha hb hab)

lemma core_step {α β : ℝ} {u v : ℝ → ℝ} (hu : ∀ x ∈ Ioo α β, HasDerivAt u (v x) x)
    (hv : MonotoneOn (fun x => |v x|) (Ioo α β) ∨ AntitoneOn (fun x => |v x|) (Ioo α β))
    {x η B : ℝ} (hη : 0 < η) (h1 : α < x - η) (h2 : x + η < β)
    (hB : ∀ y ∈ Icc (x - η) (x + η), |u y| ≤ B) : |v x| * η ≤ 2 * B := by
  have hx : x ∈ Ioo α β := ⟨by linarith, by linarith⟩
  rcases hv with hm | hm
  · have hsub : Icc x (x + η) ⊆ Ioo α β :=
      fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
    obtain ⟨c, hc, hcv⟩ := exists_hasDerivAt_eq_slope u v (by linarith : x < x + η)
      (fun y hy => (hu y (hsub hy)).continuousAt.continuousWithinAt)
      (fun y hy => hu y (hsub (Ioo_subset_Icc_self hy)))
    have hd : x + η - x = η := by ring
    rw [hd] at hcv
    have hcJ : c ∈ Ioo α β := hsub (Ioo_subset_Icc_self hc)
    have hle : |v x| ≤ |v c| := hm hx hcJ hc.1.le
    have e : v c * η = u (x + η) - u x := by
      rw [hcv]; field_simp
    have h3 : |v c| * η = |u (x + η) - u x| := by
      rw [← e, abs_mul, abs_of_pos hη]
    have h4 := hB (x + η) ⟨by linarith, le_refl _⟩
    have h5 := hB x ⟨by linarith, by linarith⟩
    have h6 : |u (x + η) - u x| ≤ |u (x + η)| + |u x| := abs_sub _ _
    linarith [mul_le_mul_of_nonneg_right hle hη.le]
  · have hsub : Icc (x - η) x ⊆ Ioo α β :=
      fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
    obtain ⟨c, hc, hcv⟩ := exists_hasDerivAt_eq_slope u v (by linarith : x - η < x)
      (fun y hy => (hu y (hsub hy)).continuousAt.continuousWithinAt)
      (fun y hy => hu y (hsub (Ioo_subset_Icc_self hy)))
    have hd : x - (x - η) = η := by ring
    rw [hd] at hcv
    have hcJ : c ∈ Ioo α β := hsub (Ioo_subset_Icc_self hc)
    have hle : |v x| ≤ |v c| := hm hcJ hx hc.2.le
    have e : v c * η = u x - u (x - η) := by
      rw [hcv]; field_simp
    have h3 : |v c| * η = |u x - u (x - η)| := by
      rw [← e, abs_mul, abs_of_pos hη]
    have h4 := hB (x - η) ⟨le_refl _, by linarith⟩
    have h5 := hB x ⟨by linarith, by linarith⟩
    have h6 : |u x - u (x - η)| ≤ |u x| + |u (x - η)| := abs_sub _ _
    linarith [mul_le_mul_of_nonneg_right hle hη.le]

/-- Constants of the weighted derivative bounds. -/
noncomputable def Cw : ℕ → ℝ
  | 0 => 2
  | k + 1 => 2 ^ (k + 2) * Cw k

lemma Cw_pos : ∀ k, 0 < Cw k
  | 0 => by norm_num [Cw]
  | k + 1 => by
    rw [Cw]
    exact mul_pos (by positivity) (Cw_pos k)

lemma wbound {r : ℕ} {α β : ℝ} {g : ℕ → ℝ → ℝ} (hg : DSeq (Ioo α β) g)
    (h1 : ∀ x ∈ Ioo α β, |g 1 x| ≤ 2)
    (hs : ∀ k, 2 ≤ k → k ≤ r + 2 →
      (∀ x ∈ Ioo α β, g k x = 0) ∨ (∀ x ∈ Ioo α β, g k x ≠ 0)) :
    ∀ k ≤ r, ∀ x ∈ Ioo α β, |g (k + 1) x| * (min (x - α) (β - x)) ^ k ≤ Cw k := by
  have hcont : ∀ k, ContinuousOn (g k) (Ioo α β) :=
    fun k x hx => (hg k x hx).continuousAt.continuousWithinAt
  have tri : ∀ k, 2 ≤ k → k ≤ r + 2 → (∀ x ∈ Ioo α β, g k x = 0) ∨
      (∀ x ∈ Ioo α β, 0 < g k x) ∨ (∀ x ∈ Ioo α β, g k x < 0) := by
    intro k hk1 hk2
    rcases hs k hk1 hk2 with h | h
    · exact Or.inl h
    · exact Or.inr (sign_const (hcont k) h)
  intro k
  induction k with
  | zero =>
    intro _ x hx
    simpa [Cw] using h1 x hx
  | succ k ih =>
    intro hk x hx
    have ih' := ih (by omega)
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = min (x - α) (β - x) := ⟨_, rfl⟩
    have hδpos : 0 < δ := by
      rw [hδ]; exact lt_min (by linarith [hx.1]) (by linarith [hx.2])
    have hδ1 : δ ≤ x - α := by rw [hδ]; exact min_le_left _ _
    have hδ2 : δ ≤ β - x := by rw [hδ]; exact min_le_right _ _
    have hws : (∀ y ∈ Ioo α β, 0 ≤ g (k + 3) y) ∨ (∀ y ∈ Ioo α β, g (k + 3) y ≤ 0) := by
      rcases tri (k + 3) (by omega) (by omega) with h | h | h
      · exact Or.inl (fun y hy => (h y hy).ge)
      · exact Or.inl (fun y hy => (h y hy).le)
      · exact Or.inr (fun y hy => (h y hy).le)
    have hmon := abs_mono_of_sign (v := g (k + 2)) (w := g (k + 3)) (hg (k + 2))
      (tri (k + 2) (by omega) (by omega)) hws
    have hh : 0 < δ / 2 := by linarith
    have hpk : 0 < (δ / 2) ^ k := pow_pos hh k
    have hB : ∀ y ∈ Icc (x - δ / 2) (x + δ / 2), |g (k + 1) y| ≤ Cw k / (δ / 2) ^ k := by
      intro y hy
      have hyJ : y ∈ Ioo α β := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hmin : δ / 2 ≤ min (y - α) (β - y) :=
        le_min (by linarith [hy.1]) (by linarith [hy.2])
      have h3 := ih' y hyJ
      rw [le_div_iff₀ hpk]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le hmin k) (abs_nonneg _)).trans h3
    have hcs := core_step (hg (k + 1)) hmon (x := x) (η := δ / 2) hh (by linarith)
      (by linarith) hB
    have h4 : |g (k + 2) x| * (δ / 2) * (δ / 2) ^ k ≤ 2 * Cw k := by
      have h5 := mul_le_mul_of_nonneg_right hcs hpk.le
      have h6 : 2 * (Cw k / (δ / 2) ^ k) * (δ / 2) ^ k = 2 * Cw k := by
        field_simp
      linarith
    show |g (k + 2) x| * (min (x - α) (β - x)) ^ (k + 1) ≤ Cw (k + 1)
    rw [← hδ, Cw]
    have e : δ ^ (k + 1) = 2 ^ (k + 1) * ((δ / 2) * (δ / 2) ^ k) := by
      rw [← pow_succ', ← mul_pow]
      congr 1
      ring
    rw [e]
    have h7 : |g (k + 2) x| * (2 ^ (k + 1) * (δ / 2 * (δ / 2) ^ k)) =
        2 ^ (k + 1) * (|g (k + 2) x| * (δ / 2) * (δ / 2) ^ k) := by ring
    rw [h7]
    have h8 : (2 : ℝ) ^ (k + 2) * Cw k = 2 ^ (k + 1) * (2 * Cw k) := by ring
    rw [h8]
    exact mul_le_mul_of_nonneg_left h4 (by positivity)

/-! ### Power reparametrization -/

/-- Derivatives of `s ↦ s ^ e * h j (s ^ m)`. -/
noncomputable def Tf (m : ℕ) (h : ℕ → ℝ → ℝ) : ℕ → ℕ → ℕ → ℝ → ℝ
  | 0, e, j => fun s => s ^ e * h j (s ^ m)
  | n + 1, e, j => fun s =>
      (e : ℝ) * Tf m h n (e - 1) j s + (m : ℝ) * Tf m h n (e + m - 1) (j + 1) s

/-- Constants bounding `Tf`. -/
noncomputable def Ab (m : ℕ) (C : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => C
  | n + 1, e => (e : ℝ) * Ab m C n (e - 1) + (m : ℝ) * Ab m C n (e + m - 1)

lemma pow_mem {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : s ^ m ∈ Ioo (0 : ℝ) 1 :=
  ⟨pow_pos hs.1 m, pow_lt_one₀ hs.1.le hs.2 (by omega)⟩

lemma Tf_deriv {m : ℕ} (hm : 1 ≤ m) {h : ℕ → ℝ → ℝ} (hh : DSeq (Ioo 0 1) h) :
    ∀ n e j, ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt (Tf m h n e j) (Tf m h (n + 1) e j s) s := by
  intro n
  induction n with
  | zero =>
    intro e j s hs
    have h1 := (hasDerivAt_pow e s).mul
      ((hh j (s ^ m) (pow_mem hm hs)).comp s (hasDerivAt_pow m s))
    have e1 : e + m - 1 = e + (m - 1) := by omega
    have h2 : Tf m h (0 + 1) e j s = (e : ℝ) * s ^ (e - 1) * h j (s ^ m) +
        s ^ e * (h (j + 1) (s ^ m) * ((m : ℝ) * s ^ (m - 1))) := by
      simp only [Tf]
      rw [e1, pow_add]
      ring
    rw [h2]
    exact h1
  | succ n ih =>
    intro e j s hs
    exact ((ih (e - 1) j s hs).const_mul (e : ℝ)).add
      ((ih (e + m - 1) (j + 1) s hs).const_mul (m : ℝ))

lemma Tf_bound {m : ℕ} (hm : 1 ≤ m) {C : ℝ} {h : ℕ → ℝ → ℝ}
    (hb : ∀ j, 1 ≤ j → j ≤ m → ∀ x ∈ Ioo (0 : ℝ) 1, |h j x| * x ^ j ≤ C * x) :
    ∀ n e j, 1 ≤ j → j + n ≤ m → ∀ s ∈ Ioo (0 : ℝ) 1,
      |Tf m h n e j s| * s ^ (m * j + n) ≤ Ab m C n e * s ^ (e + m) := by
  intro n
  induction n with
  | zero =>
    intro e j hj hjm s hs
    have h1 := hb j hj (by omega) (s ^ m) (pow_mem hm hs)
    have hse : 0 ≤ s ^ e := (pow_pos hs.1 e).le
    simp only [Tf, Ab, add_zero]
    rw [abs_mul, abs_of_nonneg hse]
    calc s ^ e * |h j (s ^ m)| * s ^ (m * j)
        = s ^ e * (|h j (s ^ m)| * (s ^ m) ^ j) := by rw [← pow_mul]; ring
      _ ≤ s ^ e * (C * s ^ m) := mul_le_mul_of_nonneg_left h1 hse
      _ = C * s ^ (e + m) := by rw [pow_add]; ring
  | succ n ih =>
    intro e j hj hjm s hs
    have hs0 := hs.1
    have I1 := ih (e - 1) j hj (by omega) s hs
    have I2 := ih (e + m - 1) (j + 1) (by omega) (by omega) s hs
    have hp : 0 < s ^ (m - 1) := pow_pos hs0 _
    have J2 : |Tf m h n (e + m - 1) (j + 1) s| * s ^ (m * j + (n + 1)) ≤
        Ab m C n (e + m - 1) * s ^ (e + m) := by
      have e1 : m * (j + 1) + n = (m * j + (n + 1)) + (m - 1) := by
        have : m * (j + 1) = m * j + m := by ring
        omega
      have e2 : e + m - 1 + m = (e + m) + (m - 1) := by omega
      rw [e1, e2, pow_add s (m * j + (n + 1)) (m - 1), pow_add s (e + m) (m - 1),
        ← mul_assoc, ← mul_assoc] at I2
      exact le_of_mul_le_mul_right I2 hp
    have J1 : (e : ℝ) * (|Tf m h n (e - 1) j s| * s ^ (m * j + (n + 1))) ≤
        (e : ℝ) * (Ab m C n (e - 1) * s ^ (e + m)) := by
      rcases Nat.eq_zero_or_pos e with he | he
      · subst he; simp
      · have e3 : e + m = (e - 1 + m) + 1 := by omega
        have e4 : m * j + (n + 1) = (m * j + n) + 1 := by omega
        have h5 : |Tf m h n (e - 1) j s| * s ^ (m * j + (n + 1)) ≤
            Ab m C n (e - 1) * s ^ (e + m) := by
          rw [e3, e4, pow_succ, pow_succ, ← mul_assoc, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right I1 hs0.le
        exact mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg e)
    simp only [Tf, Ab]
    calc |(e : ℝ) * Tf m h n (e - 1) j s + (m : ℝ) * Tf m h n (e + m - 1) (j + 1) s|
          * s ^ (m * j + (n + 1))
        ≤ ((e : ℝ) * |Tf m h n (e - 1) j s| + (m : ℝ) * |Tf m h n (e + m - 1) (j + 1) s|)
          * s ^ (m * j + (n + 1)) := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_pos hs0 _).le
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
      _ = (e : ℝ) * (|Tf m h n (e - 1) j s| * s ^ (m * j + (n + 1))) +
          (m : ℝ) * (|Tf m h n (e + m - 1) (j + 1) s| * s ^ (m * j + (n + 1))) := by ring
      _ ≤ (e : ℝ) * (Ab m C n (e - 1) * s ^ (e + m)) +
          (m : ℝ) * (Ab m C n (e + m - 1) * s ^ (e + m)) :=
          add_le_add J1 (mul_le_mul_of_nonneg_left J2 (Nat.cast_nonneg m))
      _ = ((e : ℝ) * Ab m C n (e - 1) + (m : ℝ) * Ab m C n (e + m - 1)) * s ^ (e + m) := by ring

/-- The derivative sequence of `s ↦ h 0 (s ^ m)`. -/
noncomputable def Gp (m : ℕ) (h : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun s => h 0 (s ^ m)
  | k + 1 => fun s => (m : ℝ) * Tf m h k (m - 1) 1 s

/-- Bound for the derivatives after the power substitution. -/
noncomputable def Apow (m : ℕ) (C : ℝ) : ℝ :=
  ∑ k ∈ Finset.range m, (m : ℝ) * |Ab m C k (m - 1)|

lemma Gp_dseq {m : ℕ} (hm : 1 ≤ m) {h : ℕ → ℝ → ℝ} (hh : DSeq (Ioo 0 1) h) :
    DSeq (Ioo 0 1) (Gp m h) := by
  intro k s hs
  cases k with
  | zero =>
    have h1 := (hh 0 (s ^ m) (pow_mem hm hs)).comp s (hasDerivAt_pow m s)
    have h2 : Gp m h (0 + 1) s = h (0 + 1) (s ^ m) * ((m : ℝ) * s ^ (m - 1)) := by
      simp only [Gp, Tf]
      ring
    rw [h2]
    exact h1
  | succ k => exact (Tf_deriv hm hh k (m - 1) 1 s hs).const_mul (m : ℝ)

lemma Gp_bound {m : ℕ} (hm : 1 ≤ m) {C : ℝ} {h : ℕ → ℝ → ℝ}
    (hb : ∀ j, 1 ≤ j → j ≤ m → ∀ x ∈ Ioo (0 : ℝ) 1, |h j x| * x ^ j ≤ C * x) :
    ∀ k, 1 ≤ k → k ≤ m → ∀ s ∈ Ioo (0 : ℝ) 1, |Gp m h k s| ≤ Apow m C := by
  intro k hk1 hkm s hs
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hT := Tf_bound hm hb k (m - 1) 1 le_rfl (by omega) s hs
  have hs0 := hs.1
  have hle : s ^ (m - 1 + m) ≤ s ^ (m * 1 + k) :=
    pow_le_pow_of_le_one hs0.le hs.2.le (by omega)
  have h2 : |Tf m h k (m - 1) 1 s| * s ^ (m * 1 + k) ≤
      |Ab m C k (m - 1)| * s ^ (m * 1 + k) :=
    calc |Tf m h k (m - 1) 1 s| * s ^ (m * 1 + k)
        ≤ Ab m C k (m - 1) * s ^ (m - 1 + m) := hT
      _ ≤ |Ab m C k (m - 1)| * s ^ (m - 1 + m) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (pow_pos hs0 _).le
      _ ≤ |Ab m C k (m - 1)| * s ^ (m * 1 + k) :=
          mul_le_mul_of_nonneg_left hle (abs_nonneg _)
  have h3 : |Tf m h k (m - 1) 1 s| ≤ |Ab m C k (m - 1)| :=
    le_of_mul_le_mul_right h2 (pow_pos hs0 _)
  have h4 : |Gp m h (k + 1) s| = (m : ℝ) * |Tf m h k (m - 1) 1 s| := by
    simp only [Gp]
    rw [abs_mul, Nat.abs_cast]
  rw [h4]
  have h5 : (m : ℝ) * |Ab m C k (m - 1)| ≤ Apow m C :=
    Finset.single_le_sum (f := fun k => (m : ℝ) * |Ab m C k (m - 1)|)
      (fun i _ => by positivity) (Finset.mem_range.mpr (by omega))
  exact (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg m)).trans h5

lemma affine_dseq {S : Set ℝ} {G : ℕ → ℝ → ℝ} (hG : DSeq S G) (a c : ℝ) :
    DSeq {t | a + c * t ∈ S} (fun k t => c ^ k * G k (a + c * t)) := by
  intro k t ht
  have h1 : HasDerivAt (fun t : ℝ => a + c * t) c t := by
    simpa using ((hasDerivAt_id t).const_mul c).const_add a
  have h2 := ((hG k (a + c * t) ht).comp t h1).const_mul (c ^ k)
  have h3 : c ^ (k + 1) * G (k + 1) (a + c * t) = c ^ k * (G (k + 1) (a + c * t) * c) := by
    ring
  show HasDerivAt (fun t => c ^ k * G k (a + c * t)) (c ^ (k + 1) * G (k + 1) (a + c * t)) t
  rw [h3]
  exact h2

lemma Ioo_split {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    Ioo a c = Ioo a b ∪ {b} ∪ Ioo b c := by
  ext x
  simp only [mem_union, mem_Ioo, mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩
    rcases lt_trichotomy x b with h | h | h
    · exact Or.inl (Or.inl ⟨h1, h⟩)
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨h, h2⟩
  · rintro ((⟨h1, h2⟩ | rfl) | ⟨h1, h2⟩)
    · exact ⟨h1, h2.trans hbc⟩
    · exact ⟨hab, hbc⟩
    · exact ⟨hab.trans h1, h2⟩

lemma pipeline (r : ℕ) (C : ℝ) : ∃ K : ℕ, ∀ (hx hy : ℕ → ℝ → ℝ),
    DSeq (Ioo 0 1) hx → DSeq (Ioo 0 1) hy →
    (∀ s ∈ Ioo (0 : ℝ) 1, |hx 0 s| ≤ 1) → (∀ s ∈ Ioo (0 : ℝ) 1, |hy 0 s| ≤ 1) →
    (∀ j, 1 ≤ j → j ≤ r + 1 → ∀ s ∈ Ioo (0 : ℝ) 1, |hx j s| * s ^ j ≤ C * s) →
    (∀ j, 1 ≤ j → j ≤ r + 1 → ∀ s ∈ Ioo (0 : ℝ) 1, |hy j s| * s ^ j ≤ C * s) →
    Cov r K ((fun s : ℝ => (![hx 0 s, hy 0 s] : Point)) '' Ioo 0 1) := by
  obtain ⟨m, hm⟩ : ∃ m, m = r + 1 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = Apow m C := ⟨_, rfl⟩
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℕ, K0 = ⌈A⌉₊ + 1 := ⟨_, rfl⟩
  refine ⟨2 * K0, ?_⟩
  intro hx hy dx dy bx0 by0 bx by'
  rw [← hm] at bx by'
  have hm1 : 1 ≤ m := by omega
  have Gx := Gp_dseq hm1 dx
  have Gy := Gp_dseq hm1 dy
  have Bx := Gp_bound hm1 bx
  have By := Gp_bound hm1 by'
  rw [← hA] at Bx By
  have hK0pos : (0 : ℝ) < K0 := by rw [hK0]; positivity
  have hAK : A ≤ K0 := by
    rw [hK0]; push_cast; linarith [Nat.le_ceil A]
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (Bx 1 le_rfl hm1 (1 / 2) ⟨by norm_num, by norm_num⟩)
  obtain ⟨F, hF⟩ : ∃ F : ℝ → Point, F = fun s : ℝ => (![Gp m hx 0 s, Gp m hy 0 s] : Point) :=
    ⟨_, rfl⟩
  have hFabs : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ a : Fin 2, |F s a| ≤ 1 := by
    intro s hs a
    rw [hF]
    fin_cases a
    · exact bx0 _ (pow_mem hm1 hs)
    · exact by0 _ (pow_mem hm1 hs)
  -- one chart per subinterval
  have chart : ∀ i : ℕ, i + 1 ≤ K0 → Cov r 1 (F '' Ioo ((i : ℝ) / K0) (((i : ℝ) + 1) / K0)) := by
    intro i hi
    have hiK : (i : ℝ) + 1 ≤ K0 := by exact_mod_cast hi
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 / K0 := ⟨_, rfl⟩
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (i : ℝ) / K0 := ⟨_, rfl⟩
    have hc0 : 0 < c := by rw [hc]; positivity
    have hc1 : c ≤ 1 := by
      rw [hc, div_le_one hK0pos]
      linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    have hcA : c * A ≤ 1 := by
      rw [hc, one_div, inv_mul_le_iff₀ hK0pos]
      linarith
    have hmem : ∀ t ∈ Ioo (0 : ℝ) 1, a + c * t ∈ Ioo (0 : ℝ) 1 := by
      intro t ht
      have e : a + c * t = ((i : ℝ) + t) / K0 := by rw [ha, hc]; ring
      rw [e]
      constructor
      · apply div_pos _ hK0pos
        linarith [ht.1, (Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
      · rw [div_lt_one hK0pos]
        linarith [ht.2]
    have dx' := (affine_dseq Gx a c).mono (fun t ht => hmem t ht)
    have dy' := (affine_dseq Gy a c).mono (fun t ht => hmem t ht)
    have bnd : ∀ (G : ℕ → ℝ → ℝ), (∀ s ∈ Ioo (0 : ℝ) 1, |G 0 s| ≤ 1) →
        (∀ k, 1 ≤ k → k ≤ m → ∀ s ∈ Ioo (0 : ℝ) 1, |G k s| ≤ A) →
        ∀ k ≤ r, ∀ t ∈ Ioo (0 : ℝ) 1, |c ^ k * G k (a + c * t)| ≤ 1 := by
      intro G h0 hk k hkr t ht
      rcases Nat.eq_zero_or_pos k with hk0 | hk0
      · subst hk0
        simpa using h0 _ (hmem t ht)
      · have h1 := hk k hk0 (by omega) _ (hmem t ht)
        have h2 : c ^ k ≤ c := by
          calc c ^ k ≤ c ^ 1 := pow_le_pow_of_le_one hc0.le hc1 hk0
            _ = c := pow_one c
        rw [abs_mul, abs_of_pos (pow_pos hc0 k)]
        calc c ^ k * |G k (a + c * t)| ≤ c * A :=
              mul_le_mul h2 h1 (abs_nonneg _) hc0.le
          _ ≤ 1 := hcA
    have hch := chart_of_dseq (r := r) dx' dy'
      (bnd (Gp m hx) (fun s hs => bx0 _ (pow_mem hm1 hs)) Bx)
      (bnd (Gp m hy) (fun s hs => by0 _ (pow_mem hm1 hs)) By)
    refine ⟨[fun t => ![c ^ 0 * Gp m hx 0 (a + c * t), c ^ 0 * Gp m hy 0 (a + c * t)]],
      by simp, ?_, ?_⟩
    · intro φ hφ
      rw [List.mem_singleton] at hφ
      rw [hφ]
      exact hch
    · simp only [List.mem_singleton, iUnion_iUnion_eq_left]
      ext z
      simp only [mem_image, mem_Ioo]
      constructor
      · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
        refine ⟨(s - a) / c, ⟨?_, ?_⟩, ?_⟩
        · apply div_pos _ hc0
          rw [ha]; linarith
        · rw [div_lt_one hc0, ha, hc]
          have : ((i : ℝ) + 1) / K0 = (i : ℝ) / K0 + 1 / K0 := by ring
          linarith
        · have e : a + c * ((s - a) / c) = s := by field_simp; ring
          rw [hF]
          simp [e]
      · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
        refine ⟨a + c * t, ⟨?_, ?_⟩, ?_⟩
        · rw [ha]; nlinarith
        · have : ((i : ℝ) + 1) / K0 = a + c := by rw [ha, hc]; ring
          rw [this]; nlinarith
        · rw [hF]
          simp
  have step : ∀ n : ℕ, n + 1 ≤ K0 → Cov r (2 * n + 1) (F '' Ioo 0 (((n : ℝ) + 1) / K0)) := by
    intro n
    induction n with
    | zero =>
      intro h0
      have := chart 0 h0
      simpa using this
    | succ n ih =>
      intro hn
      have hnK : (n : ℝ) + 1 + 1 ≤ K0 := by exact_mod_cast hn
      have h1 := ih (by omega)
      have hb0 : (0 : ℝ) < ((n : ℝ) + 1) / K0 := by positivity
      have hb1 : ((n : ℝ) + 1) / K0 < ((n : ℝ) + 1 + 1) / K0 := by
        apply div_lt_div_of_pos_right _ hK0pos
        linarith
      have hb2 : ((n : ℝ) + 1) / K0 < 1 := by
        rw [div_lt_one hK0pos]; linarith
      have h2 := Cov.point r (F (((n : ℝ) + 1) / K0)) (hFabs _ ⟨hb0, hb2⟩)
      have h3 := chart (n + 1) hn
      have h4 := (h1.union h2).union h3
      push_cast at h3 h4 ⊢
      rw [Ioo_split hb0 hb1, image_union, image_union, image_singleton]
      exact h4.mono (by omega)
  have hK1 : 1 ≤ K0 := by omega
  have hfin := step (K0 - 1) (by omega)
  have e1 : (((K0 - 1 : ℕ) : ℝ) + 1) / K0 = 1 := by
    rw [Nat.cast_sub hK1]
    field_simp
    ring
  rw [e1] at hfin
  have hm0 : m ≠ 0 := by omega
  have e2 : F '' Ioo 0 1 = (fun s : ℝ => (![hx 0 s, hy 0 s] : Point)) '' Ioo 0 1 := by
    ext z
    simp only [mem_image]
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨s ^ m, pow_mem hm1 hs, ?_⟩
      rw [hF]
      simp [Gp]
    · rintro ⟨σ, hσ, rfl⟩
      refine ⟨σ ^ ((m : ℝ)⁻¹), ⟨Real.rpow_pos_of_pos hσ.1 _,
        Real.rpow_lt_one hσ.1.le hσ.2 (by positivity)⟩, ?_⟩
      rw [hF]
      simp [Gp, Real.rpow_inv_natCast_pow hσ.1.le hm0]
  rw [e2] at hfin
  exact hfin.mono (by omega)

lemma half_cov (r : ℕ) : ∃ K : ℕ, ∀ (α β a c : ℝ) (g : ℕ → ℝ → ℝ), 0 ≤ α → β ≤ 1 → |c| ≤ 1 →
    (∀ s ∈ Ioo (0 : ℝ) 1, a + c * s ∈ Ioo α β ∧
      min (a + c * s - α) (β - (a + c * s)) = |c| * s) →
    DSeq (Ioo α β) g → (∀ x ∈ Ioo α β, 0 ≤ g 0 x ∧ g 0 x ≤ 1) →
    (∀ k ≤ r, ∀ x ∈ Ioo α β, |g (k + 1) x| * (min (x - α) (β - x)) ^ k ≤ Cw k) →
    Cov r K ((fun s : ℝ => (![a + c * s, g 0 (a + c * s)] : Point)) '' Ioo 0 1) := by
  obtain ⟨Cm, hCm⟩ : ∃ Cm : ℝ, Cm = ∑ i ∈ Finset.range (r + 1), Cw i := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ := pipeline r Cm
  refine ⟨K, ?_⟩
  intro α β a c g hα hβ hc hmem dg g01 wb
  have hCw : ∀ i ≤ r, Cw i ≤ Cm := by
    intro i hi
    rw [hCm]
    exact Finset.single_le_sum (f := Cw) (fun j _ => (Cw_pos j).le)
      (Finset.mem_range.mpr (by omega))
  have hCm2 : 2 ≤ Cm := by
    have := hCw 0 (Nat.zero_le r)
    simpa [Cw] using this
  obtain ⟨hx, hhx⟩ : ∃ hx : ℕ → ℝ → ℝ,
      hx = fun j s => if j = 0 then a + c * s else if j = 1 then c else 0 := ⟨_, rfl⟩
  obtain ⟨hy, hhy⟩ : ∃ hy : ℕ → ℝ → ℝ, hy = fun j s => c ^ j * g j (a + c * s) := ⟨_, rfl⟩
  have dx : DSeq (Ioo 0 1) hx := by
    intro k s _
    rw [hhx]
    rcases k with _ | _ | k
    · simpa using ((hasDerivAt_id s).const_mul c).const_add a
    · simpa using hasDerivAt_const s c
    · simpa using hasDerivAt_const s (0 : ℝ)
  have dy : DSeq (Ioo 0 1) hy := by
    rw [hhy]
    exact (affine_dseq dg a c).mono (fun s hs => (hmem s hs).1)
  have h := hK hx hy dx dy ?_ ?_ ?_ ?_
  · rw [hhx, hhy] at h
    simpa using h
  · intro s hs
    have h1 := (hmem s hs).1
    rw [hhx]
    simp only [if_true]
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2]
  · intro s hs
    have h1 := g01 _ (hmem s hs).1
    rw [hhy]
    simp only [pow_zero, one_mul]
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2]
  · intro j hj1 hj2 s hs
    rw [hhx]
    rcases j with _ | _ | j
    · omega
    · simp only [zero_add, one_ne_zero, if_false, if_true, pow_one]
      nlinarith [hs.1, abs_nonneg c]
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, Nat.add_eq_right,
        abs_zero, zero_mul]
      nlinarith [hs.1]
  · intro j hj1 hj2 s hs
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hm := hmem s hs
    have w := wb i (by omega) _ hm.1
    rw [hm.2] at w
    have e : |hy (i + 1) s| * s ^ (i + 1) =
        |c| * s * (|g (i + 1) (a + c * s)| * (|c| * s) ^ i) := by
      rw [hhy]
      simp only
      rw [abs_mul, abs_pow, mul_pow]
      ring
    rw [e]
    have h1 : |c| * s * (|g (i + 1) (a + c * s)| * (|c| * s) ^ i) ≤ 1 * s * Cm := by
      apply mul_le_mul (mul_le_mul_of_nonneg_right hc hs.1.le) (w.trans (hCw i (by omega)))
      · exact mul_nonneg (abs_nonneg _) (pow_nonneg (mul_nonneg (abs_nonneg _) hs.1.le) _)
      · linarith [hs.1]
    linarith

lemma pt_eta (z : Point) : z = ![z 0, z 1] := by
  ext i
  fin_cases i <;> rfl

/-- The interface between the algebraic and the analytic part: a function on `(α, β) ⊆ [0, 1]` with
values in `[0, 1]`, slope at most `2`, whose derivatives of order `2, …, r + 2` each vanish
identically or nowhere, has a graph covered by a bounded number of charts. -/
theorem branch_cov (r : ℕ) : ∃ K : ℕ, ∀ (α β : ℝ) (g : ℕ → ℝ → ℝ), 0 ≤ α → α < β → β ≤ 1 →
    DSeq (Ioo α β) g →
    (∀ x ∈ Ioo α β, 0 ≤ g 0 x ∧ g 0 x ≤ 1) →
    (∀ x ∈ Ioo α β, |g 1 x| ≤ 2) →
    (∀ k, 2 ≤ k → k ≤ r + 2 →
      (∀ x ∈ Ioo α β, g k x = 0) ∨ (∀ x ∈ Ioo α β, g k x ≠ 0)) →
    Cov r K {z : Point | z 0 ∈ Ioo α β ∧ z 1 = g 0 (z 0)} := by
  obtain ⟨K, hK⟩ := half_cov r
  refine ⟨K + 1 + K, ?_⟩
  intro α β g hα hαβ hβ dg g01 g1 hs
  have wb := wbound dg g1 hs
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = (β - α) / 2 := ⟨_, rfl⟩
  have hLpos : 0 < L := by rw [hL]; linarith
  have hL1 : |L| ≤ 1 := by rw [abs_of_pos hLpos, hL]; linarith
  have hL1' : |-L| ≤ 1 := by rwa [abs_neg]
  have hγ1 : α < α + L := by linarith
  have hγ2 : α + L < β := by rw [hL]; linarith
  have hβL : β - L = α + L := by rw [hL]; ring
  have left := hK α β α L g hα hβ hL1 (by
    intro s hs
    refine ⟨⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩, ?_⟩
    rw [abs_of_pos hLpos, min_eq_left (by nlinarith [hs.2])]
    ring) dg g01 wb
  have right := hK α β β (-L) g hα hβ hL1' (by
    intro s hs
    refine ⟨⟨by nlinarith [hs.2], by nlinarith [hs.1]⟩, ?_⟩
    rw [abs_neg, abs_of_pos hLpos, min_eq_right (by nlinarith [hs.2])]
    ring) dg g01 wb
  have hmidJ : α + L ∈ Ioo α β := ⟨hγ1, hγ2⟩
  have mid := Cov.point r (![α + L, g 0 (α + L)] : Point) (by
    intro a
    have h1 := g01 _ hmidJ
    fin_cases a
    · show |α + L| ≤ 1
      rw [abs_le]; constructor <;> linarith
    · show |g 0 (α + L)| ≤ 1
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2])
  have hall := (left.union mid).union right
  have hset : {z : Point | z 0 ∈ Ioo α β ∧ z 1 = g 0 (z 0)} =
      (fun s : ℝ => (![α + L * s, g 0 (α + L * s)] : Point)) '' Ioo 0 1 ∪
        {(![α + L, g 0 (α + L)] : Point)} ∪
      (fun s : ℝ => (![β + -L * s, g 0 (β + -L * s)] : Point)) '' Ioo 0 1 := by
    ext z
    simp only [mem_setOf_eq, mem_union, mem_image, mem_singleton_iff]
    constructor
    · rintro ⟨hz, hz1⟩
      have hzz : z = ![z 0, g 0 (z 0)] := by
        rw [← hz1]; exact pt_eta z
      rcases lt_trichotomy (z 0) (α + L) with h | h | h
      · left; left
        refine ⟨(z 0 - α) / L, ⟨div_pos (by linarith [hz.1]) hLpos, ?_⟩, ?_⟩
        · rw [div_lt_one hLpos]; linarith
        · have e : α + L * ((z 0 - α) / L) = z 0 := by field_simp; ring
          rw [e]; exact hzz.symm
      · left; right
        rw [← h]; exact hzz
      · right
        refine ⟨(β - z 0) / L, ⟨div_pos (by linarith [hz.2]) hLpos, ?_⟩, ?_⟩
        · rw [div_lt_one hLpos]; linarith
        · have e : β + -L * ((β - z 0) / L) = z 0 := by field_simp; ring
          rw [e]; exact hzz.symm
    · rintro ((⟨s, hs, rfl⟩ | rfl) | ⟨s, hs, rfl⟩)
      · refine ⟨?_, by simp⟩
        show α + L * s ∈ Ioo α β
        exact ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
      · exact ⟨hmidJ, by simp⟩
      · refine ⟨?_, by simp⟩
        show β + -L * s ∈ Ioo α β
        exact ⟨by nlinarith [hs.2], by nlinarith [hs.1]⟩
  rw [hset]
  exact hall

end OMA.YG

namespace OMA.YG

open Set Filter Topology

lemma fiber_limit {α β : ℝ} {E : Set (ℝ × ℝ)}
    (h1 : ∀ z ∈ E, z.1 ∈ Ioo α β ∧ z.2 ∈ Icc (0 : ℝ) 1)
    (h2 : ∀ x ∈ Ioo α β, ∀ y, (x, y) ∈ closure E → (x, y) ∈ E)
    {x0 : ℝ} (hx0 : x0 ∈ Ioo α β) {T : Set ℝ} (hT : IsClosed T)
    (hf : ∃ᶠ x in 𝓝 x0, ∃ y ∈ T, (x, y) ∈ E) : ∃ y ∈ T, (x0, y) ∈ E := by
  obtain ⟨u, hu, hu'⟩ := Filter.exists_seq_forall_of_frequently hf
  choose v hvT hvE using hu'
  have hv01 : ∀ k, v k ∈ Icc (0 : ℝ) 1 := fun k => (h1 _ (hvE k)).2
  obtain ⟨a, _, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hv01
  refine ⟨a, hT.mem_of_tendsto hlim (Filter.Eventually.of_forall fun k => hvT (φ k)), ?_⟩
  apply h2 x0 hx0
  have hlim2 : Tendsto (fun k => (u (φ k), v (φ k))) atTop (𝓝 (x0, a)) :=
    (hu.comp hφ.tendsto_atTop).prodMk_nhds hlim
  exact mem_closure_of_tendsto hlim2 (Filter.Eventually.of_forall fun k => hvE (φ k))

/-- A relatively closed set over an interval with finite fibres which is locally a graph is a
finite union of graphs of continuous functions. -/
theorem peel (n : ℕ) : ∀ (α β : ℝ) (E : Set (ℝ × ℝ)),
    (∀ z ∈ E, z.1 ∈ Ioo α β ∧ z.2 ∈ Icc (0 : ℝ) 1) →
    (∀ x ∈ Ioo α β, ∀ y, (x, y) ∈ closure E → (x, y) ∈ E) →
    (∀ x, {y | (x, y) ∈ E}.Finite ∧ {y | (x, y) ∈ E}.ncard ≤ n) →
    (∀ x0 y0, (x0, y0) ∈ E → ∀ ε > 0, ∀ᶠ x in 𝓝 x0, ∃ y, |y - y0| < ε ∧ (x, y) ∈ E) →
    (∀ x0 y0, (x0, y0) ∈ E → ∃ ε > 0, ∀ᶠ x in 𝓝 x0, ∀ y1 y2, |y1 - y0| < ε → |y2 - y0| < ε →
      (x, y1) ∈ E → (x, y2) ∈ E → y1 = y2) →
    ∃ L : List (ℝ → ℝ), L.length ≤ n ∧
      (∀ f ∈ L, ContinuousOn f (Ioo α β) ∧ ∀ x ∈ Ioo α β, (x, f x) ∈ E) ∧
      ∀ z ∈ E, ∃ f ∈ L, z.2 = f z.1 := by
  induction n with
  | zero =>
    intro α β E h1 h2 h3 h4 h5
    refine ⟨[], by simp, by simp, ?_⟩
    intro z hz
    exfalso
    have hf := h3 z.1
    have h0 : {y | (z.1, y) ∈ E} = ∅ := (Set.ncard_eq_zero hf.1).mp (Nat.le_zero.mp hf.2)
    have hmem : z.2 ∈ {y | (z.1, y) ∈ E} := hz
    rw [h0] at hmem
    exact hmem
  | succ n ih =>
    intro α β E h1 h2 h3 h4 h5
    by_cases hE : E = ∅
    · subst hE
      exact ⟨[], by simp, by simp, by simp⟩
    obtain ⟨z0, hz0⟩ := Set.nonempty_iff_ne_empty.mpr hE
    have hall : ∀ x ∈ Ioo α β, ∃ y, (x, y) ∈ E := by
      have hopen : IsOpen {x | ∃ y, (x, y) ∈ E} := by
        rw [isOpen_iff_mem_nhds]
        rintro x ⟨y, hy⟩
        filter_upwards [h4 x y hy 1 one_pos] with x' hx'
        obtain ⟨y', _, hy'⟩ := hx'
        exact ⟨y', hy'⟩
      have hsub := isPreconnected_Ioo.subset_of_closure_inter_subset hopen
        (⟨z0.1, (h1 z0 hz0).1, z0.2, hz0⟩ : (Ioo α β ∩ {x | ∃ y, (x, y) ∈ E}).Nonempty) (by
        rintro x ⟨hxc, hxJ⟩
        have hfr : ∃ᶠ x' in 𝓝 x, ∃ y ∈ (univ : Set ℝ), (x', y) ∈ E := by
          refine (mem_closure_iff_frequently.mp hxc).mono ?_
          rintro x' ⟨y, hy⟩
          exact ⟨y, mem_univ y, hy⟩
        obtain ⟨y, _, hy⟩ := fiber_limit h1 h2 hxJ isClosed_univ hfr
        exact ⟨y, hy⟩)
      exact fun x hx => hsub hx
    obtain ⟨f0, hf0⟩ : ∃ f0 : ℝ → ℝ, ∀ x, f0 x = sInf {y | (x, y) ∈ E} :=
      ⟨fun x => sInf {y | (x, y) ∈ E}, fun x => rfl⟩
    have hf0mem : ∀ x ∈ Ioo α β, (x, f0 x) ∈ E := by
      intro x hx
      rw [hf0 x]
      exact Set.Nonempty.csInf_mem (hall x hx) (h3 x).1
    have hf0le : ∀ x y, (x, y) ∈ E → f0 x ≤ y := by
      intro x y hy
      rw [hf0 x]
      exact csInf_le (h3 x).1.bddBelow hy
    have hcont : ∀ x0 ∈ Ioo α β, ContinuousAt f0 x0 := by
      intro x0 hx0
      refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
      · by_contra hcon
        have hfr : ∃ᶠ x in 𝓝 x0, ∃ y ∈ Iic c, (x, y) ∈ E := by
          rw [Filter.not_eventually] at hcon
          have hJ : ∀ᶠ x in 𝓝 x0, x ∈ Ioo α β := isOpen_Ioo.mem_nhds hx0
          refine (hcon.and_eventually hJ).mono ?_
          rintro x ⟨hx, hxJ⟩
          exact ⟨f0 x, not_lt.mp hx, hf0mem x hxJ⟩
        obtain ⟨y, hy, hyE⟩ := fiber_limit h1 h2 hx0 isClosed_Iic hfr
        exact absurd (hf0le x0 y hyE) (not_le.mpr (lt_of_le_of_lt hy hc))
      · filter_upwards [h4 x0 (f0 x0) (hf0mem x0 hx0) (c - f0 x0) (by linarith)] with x hx
        obtain ⟨y, hy, hyE⟩ := hx
        have h6 := hf0le x y hyE
        have h7 := (abs_lt.mp hy).2
        linarith
    obtain ⟨E', hE'⟩ : ∃ E' : Set (ℝ × ℝ), E' = {z | z ∈ E ∧ z.2 ≠ f0 z.1} := ⟨_, rfl⟩
    have hsub : E' ⊆ E := by
      rw [hE']; exact fun z hz => hz.1
    have hmk : ∀ z, z ∈ E → z.2 ≠ f0 z.1 → z ∈ E' := by
      intro z h h'; rw [hE']; exact ⟨h, h'⟩
    have hne' : ∀ z ∈ E', z.2 ≠ f0 z.1 := by
      intro z hz; rw [hE'] at hz; exact hz.2
    suffices hsuff : ∃ L : List (ℝ → ℝ), L.length ≤ n ∧
        (∀ f ∈ L, ContinuousOn f (Ioo α β) ∧ ∀ x ∈ Ioo α β, (x, f x) ∈ E') ∧
        ∀ z ∈ E', ∃ f ∈ L, z.2 = f z.1 by
      obtain ⟨L, hL, hLc, hLcov⟩ := hsuff
      refine ⟨f0 :: L, by rw [List.length_cons]; omega, ?_, ?_⟩
      · intro f hf
        rcases List.mem_cons.mp hf with hf | hf
        · rw [hf]
          exact ⟨fun x hx => (hcont x hx).continuousWithinAt, hf0mem⟩
        · exact ⟨(hLc f hf).1, fun x hx => hsub ((hLc f hf).2 x hx)⟩
      · intro z hz
        by_cases hzz : z.2 = f0 z.1
        · exact ⟨f0, List.mem_cons_self, hzz⟩
        · obtain ⟨f, hf, hfz⟩ := hLcov z (hmk z hz hzz)
          exact ⟨f, List.mem_cons_of_mem _ hf, hfz⟩
    refine ih α β E' (fun z hz => h1 z (hsub hz)) ?_ ?_ ?_ ?_
    · intro x hx y hxy
      have hE1 : (x, y) ∈ E := h2 x hx y (closure_mono hsub hxy)
      refine hmk _ hE1 ?_
      intro hy
      have hy' : y = f0 x := hy
      obtain ⟨ε, hε, hu⟩ := h5 x (f0 x) (hf0mem x hx)
      have hfr := mem_closure_iff_frequently.mp hxy
      have hA : ∀ᶠ x' in 𝓝 x, |f0 x' - f0 x| < ε ∧ x' ∈ Ioo α β ∧
          (∀ y1 y2, |y1 - f0 x| < ε → |y2 - f0 x| < ε →
            (x', y1) ∈ E → (x', y2) ∈ E → y1 = y2) := by
        have h1' : ∀ᶠ x' in 𝓝 x, |f0 x' - f0 x| < ε := by
          filter_upwards [hcont x hx (Metric.ball_mem_nhds (f0 x) hε)] with x' hx'
          have h8 : dist (f0 x') (f0 x) < ε := hx'
          rwa [Real.dist_eq] at h8
        filter_upwards [h1', isOpen_Ioo.mem_nhds hx, hu] with x' a b c using ⟨a, b, c⟩
      have hc1 : ∀ᶠ z in 𝓝 (x, y), |f0 z.1 - f0 x| < ε ∧ z.1 ∈ Ioo α β ∧
          (∀ y1 y2, |y1 - f0 x| < ε → |y2 - f0 x| < ε →
            (z.1, y1) ∈ E → (z.1, y2) ∈ E → y1 = y2) :=
        (continuous_fst.tendsto (x, y)).eventually hA
      have hB : ∀ᶠ y' in 𝓝 y, |y' - f0 x| < ε := by
        rw [hy']
        filter_upwards [Metric.ball_mem_nhds (f0 x) hε] with y' hy''
        have h8 : dist y' (f0 x) < ε := hy''
        rwa [Real.dist_eq] at h8
      have hc2 : ∀ᶠ z in 𝓝 (x, y), |z.2 - f0 x| < ε :=
        (continuous_snd.tendsto (x, y)).eventually hB
      obtain ⟨z, hzE', ⟨hz1, hzJ, hzu⟩, hz2⟩ := (hfr.and_eventually (hc1.and hc2)).exists
      exact hne' z hzE' (hzu z.2 (f0 z.1) hz2 hz1 (hsub hzE') (hf0mem z.1 hzJ))
    · intro x
      have hfin := (h3 x).1
      have hsubf : {y | (x, y) ∈ E'} ⊆ {y | (x, y) ∈ E} := fun y hy => hsub hy
      refine ⟨hfin.subset hsubf, ?_⟩
      by_cases hne : {y | (x, y) ∈ E}.Nonempty
      · have hmem : f0 x ∈ {y | (x, y) ∈ E} := by
          rw [hf0 x]; exact hne.csInf_mem hfin
        have hsub2 : {y | (x, y) ∈ E'} ⊆ {y | (x, y) ∈ E} \ {f0 x} := by
          intro y hy
          exact ⟨hsub hy, hne' _ hy⟩
        have h9 := Set.ncard_le_ncard hsub2 (hfin.subset Set.diff_subset)
        rw [Set.ncard_diff_singleton_of_mem hmem] at h9
        have h10 := (h3 x).2
        omega
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        have h11 : {y | (x, y) ∈ E'} = ∅ := Set.subset_eq_empty hsubf hne
        rw [h11]
        simp
    · intro x0 y0 hz ε hε
      have hzE := hsub hz
      have hx0 : x0 ∈ Ioo α β := (h1 _ hzE).1
      have hlt : f0 x0 < y0 := lt_of_le_of_ne (hf0le x0 y0 hzE) (Ne.symm (hne' _ hz))
      obtain ⟨η, hη⟩ : ∃ η : ℝ, η = (y0 - f0 x0) / 2 := ⟨_, rfl⟩
      have hηpos : 0 < η := by rw [hη]; linarith
      have e1 := h4 x0 y0 hzE (min ε η) (lt_min hε hηpos)
      have e2 := hcont x0 hx0 (Iio_mem_nhds (show f0 x0 < f0 x0 + η by linarith))
      filter_upwards [e1, e2] with x hx hx2
      obtain ⟨y, hy, hyE⟩ := hx
      have hx3 : f0 x < f0 x0 + η := hx2
      refine ⟨y, lt_of_lt_of_le hy (min_le_left _ _), hmk _ hyE ?_⟩
      have h12 := (abs_lt.mp (lt_of_lt_of_le hy (min_le_right _ _))).1
      intro h13
      have h14 : y = f0 x := h13
      rw [hη] at h12 hx3
      linarith
    · intro x0 y0 hz
      obtain ⟨ε, hε, hu⟩ := h5 x0 y0 (hsub hz)
      refine ⟨ε, hε, ?_⟩
      filter_upwards [hu] with x hx y1 y2 a b c d
      exact hx y1 y2 a b (hsub c) (hsub d)

end OMA.YG

namespace OMA.YG

open OMA.S_mo_333673
open Set Filter Topology MvPolynomial

/-- Evaluation of a plane polynomial at `(x, y)`. -/
noncomputable def ev (q : PlanePolynomial) (x y : ℝ) : ℝ := MvPolynomial.eval ![x, y] q

lemma cont_vec : Continuous (fun z : ℝ × ℝ => (![z.1, z.2] : Point)) := by
  refine continuous_pi (fun i => ?_)
  fin_cases i
  · show Continuous (fun z : ℝ × ℝ => z.1)
    exact continuous_fst
  · show Continuous (fun z : ℝ × ℝ => z.2)
    exact continuous_snd

lemma ev_cont (q : PlanePolynomial) : Continuous (fun z : ℝ × ℝ => ev q z.1 z.2) :=
  (MvPolynomial.continuous_eval q).comp cont_vec

lemma eval_hasDerivAt (q : PlanePolynomial) {c : ℝ → Point} {c' : Point} {t : ℝ}
    (hc : ∀ i, HasDerivAt (fun s => c s i) (c' i) t) :
    HasDerivAt (fun s => MvPolynomial.eval (c s) q)
      (MvPolynomial.eval (c t) (pderiv 0 q) * c' 0 +
        MvPolynomial.eval (c t) (pderiv 1 q) * c' 1) t := by
  induction q using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const t a
  | add p q hp hq =>
    simp only [map_add]
    exact (hp.add hq).congr_deriv (by ring)
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X, pderiv_mul, map_add]
    refine (hp.mul (hc i)).congr_deriv ?_
    fin_cases i
    · simp [pderiv_X]
      ring
    · simp [pderiv_X]
      ring

lemma ev_hasDerivAt_y (q : PlanePolynomial) (x y : ℝ) :
    HasDerivAt (fun s => ev q x s) (ev (pderiv 1 q) x y) y := by
  have h := eval_hasDerivAt q (c := fun s => ![x, s]) (c' := ![0, 1]) (t := y) (by
    intro i
    fin_cases i
    · show HasDerivAt (fun _ : ℝ => x) 0 y
      exact hasDerivAt_const y x
    · show HasDerivAt (fun s : ℝ => s) 1 y
      exact hasDerivAt_id y)
  simpa [ev] using h

lemma ev_hasDerivAt_x (q : PlanePolynomial) (x y : ℝ) :
    HasDerivAt (fun s => ev q s y) (ev (pderiv 0 q) x y) x := by
  have h := eval_hasDerivAt q (c := fun s => ![s, y]) (c' := ![1, 0]) (t := x) (by
    intro i
    fin_cases i
    · show HasDerivAt (fun s : ℝ => s) 1 x
      exact hasDerivAt_id x
    · show HasDerivAt (fun _ : ℝ => y) 0 x
      exact hasDerivAt_const x y)
  simpa [ev] using h

lemma ev_hasDerivAt_graph (q : PlanePolynomial) {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivAt f f' x) :
    HasDerivAt (fun s => ev q s (f s))
      (ev (pderiv 0 q) x (f x) + ev (pderiv 1 q) x (f x) * f') x := by
  have h := eval_hasDerivAt q (c := fun s => ![s, f s]) (c' := ![1, f']) (t := x) (by
    intro i
    fin_cases i
    · show HasDerivAt (fun s : ℝ => s) 1 x
      exact hasDerivAt_id x
    · show HasDerivAt (fun s : ℝ => f s) f' x
      exact hf)
  simpa [ev] using h

/-- The difference quotient in the second variable is a continuous function. -/
lemma exists_dq (q : PlanePolynomial) : ∃ Ψ : ℝ × ℝ × ℝ → ℝ, Continuous Ψ ∧
    (∀ x y y', ev q x y - ev q x y' = (y - y') * Ψ (x, y, y')) ∧
    ∀ x y, Ψ (x, y, y) = ev (pderiv 1 q) x y := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    exact ⟨fun _ => 0, continuous_const, by intro x y y'; simp [ev], by intro x y; simp [ev]⟩
  | add p q hp hq =>
    obtain ⟨Ψ1, c1, d1, e1⟩ := hp
    obtain ⟨Ψ2, c2, d2, e2⟩ := hq
    refine ⟨fun w => Ψ1 w + Ψ2 w, c1.add c2, ?_, ?_⟩
    · intro x y y'
      have h1 := d1 x y y'
      have h2 := d2 x y y'
      simp only [ev, map_add] at h1 h2 ⊢
      linear_combination h1 + h2
    · intro x y
      show Ψ1 (x, y, y) + Ψ2 (x, y, y) = _
      rw [e1, e2]
      simp [ev]
  | mul_X p i hp =>
    obtain ⟨Ψ1, c1, d1, e1⟩ := hp
    fin_cases i
    · refine ⟨fun w => Ψ1 w * w.1, c1.mul continuous_fst, ?_, ?_⟩
      · intro x y y'
        have h1 := d1 x y y'
        simp only [ev] at h1 ⊢
        simp only [map_mul, MvPolynomial.eval_X]
        show MvPolynomial.eval ![x, y] p * x - MvPolynomial.eval ![x, y'] p * x = _
        linear_combination x * h1
      · intro x y
        show Ψ1 (x, y, y) * x = _
        rw [e1]
        simp [ev, pderiv_X]
        ring
    · have hk1 : Continuous (fun w : ℝ × ℝ × ℝ => Ψ1 w * w.2.1) :=
        c1.mul (continuous_fst.comp continuous_snd)
      have hk0 : Continuous (fun w : ℝ × ℝ × ℝ => (w.1, w.2.2)) :=
        continuous_fst.prodMk (continuous_snd.comp continuous_snd)
      have hk3 := Continuous.comp (g := fun z : ℝ × ℝ => ev p z.1 z.2) (ev_cont p) hk0
      have hk2 : Continuous (fun w : ℝ × ℝ × ℝ => ev p w.1 w.2.2) := hk3
      refine ⟨fun w => Ψ1 w * w.2.1 + ev p w.1 w.2.2, hk1.add hk2, ?_, ?_⟩
      · intro x y y'
        have h1 := d1 x y y'
        simp only [ev] at h1 ⊢
        simp only [map_mul, MvPolynomial.eval_X]
        show MvPolynomial.eval ![x, y] p * y - MvPolynomial.eval ![x, y'] p * y' = _
        linear_combination y * h1
      · intro x y
        show Ψ1 (x, y, y) * y + ev p x y = _
        rw [e1]
        simp [ev, pderiv_X]
        ring

lemma dq_box (q : PlanePolynomial) (x0 y0 : ℝ) (hD : ev (pderiv 1 q) x0 y0 ≠ 0) :
    ∃ Ψ : ℝ × ℝ × ℝ → ℝ, Continuous Ψ ∧
      (∀ x y y', ev q x y - ev q x y' = (y - y') * Ψ (x, y, y')) ∧
      ∃ δ > 0, ∀ x y y', |x - x0| < δ → |y - y0| < δ → |y' - y0| < δ →
        0 < Ψ (x, y, y') * ev (pderiv 1 q) x0 y0 := by
  obtain ⟨Ψ, hc, hd, he⟩ := exists_dq q
  refine ⟨Ψ, hc, hd, ?_⟩
  obtain ⟨D, hDdef⟩ : ∃ D, D = ev (pderiv 1 q) x0 y0 := ⟨_, rfl⟩
  rw [← hDdef] at hD ⊢
  have hDpos : 0 < |D| / 2 := by positivity
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hc.continuousAt (|D| / 2) hDpos
  refine ⟨δ, hδ, ?_⟩
  intro x y y' hx hy hy'
  have hdist : dist (x, y, y') (x0, y0, y0) < δ := by
    rw [Prod.dist_eq, Prod.dist_eq]
    simp only [Real.dist_eq]
    exact max_lt hx (max_lt hy hy')
  have h1 := hball hdist
  rw [he x0 y0, ← hDdef, Real.dist_eq] at h1
  have h2 := abs_lt.mp h1
  rcases lt_or_gt_of_ne hD with h | h
  · rw [abs_of_neg h] at h2
    exact mul_pos_of_neg_of_neg (by linarith [h2.2]) h
  · rw [abs_of_pos h] at h2
    exact mul_pos (by linarith [h2.1]) h

lemma loc_unique (q : PlanePolynomial) (x0 y0 : ℝ) (hD : ev (pderiv 1 q) x0 y0 ≠ 0) :
    ∃ ε > 0, ∀ x y1 y2, |x - x0| < ε → |y1 - y0| < ε → |y2 - y0| < ε →
      ev q x y1 = 0 → ev q x y2 = 0 → y1 = y2 := by
  obtain ⟨Ψ, _, hd, δ, hδ, hpos⟩ := dq_box q x0 y0 hD
  refine ⟨δ, hδ, ?_⟩
  intro x y1 y2 hx h1 h2 e1 e2
  have h3 := hd x y1 y2
  rw [e1, e2, sub_zero] at h3
  have h4 := hpos x y1 y2 hx h1 h2
  have h5 : Ψ (x, y1, y2) ≠ 0 := by
    intro h6
    rw [h6, zero_mul] at h4
    exact lt_irrefl _ h4
  rcases mul_eq_zero.mp h3.symm with h | h
  · linarith
  · exact absurd h h5

lemma loc_exists (q : PlanePolynomial) (x0 y0 : ℝ) (h0 : ev q x0 y0 = 0)
    (hD : ev (pderiv 1 q) x0 y0 ≠ 0) :
    ∀ ε > 0, ∀ᶠ x in 𝓝 x0, ∃ y, |y - y0| < ε ∧ ev q x y = 0 := by
  intro ε hε
  obtain ⟨Ψ, _, hd, δ, hδ, hpos⟩ := dq_box q x0 y0 hD
  obtain ⟨D, hDdef⟩ : ∃ D, D = ev (pderiv 1 q) x0 y0 := ⟨_, rfl⟩
  rw [← hDdef] at hD hpos
  obtain ⟨η, hη⟩ : ∃ η, η = min ε δ / 2 := ⟨_, rfl⟩
  have hmin : 0 < min ε δ := lt_min hε hδ
  have hη0 : 0 < η := by rw [hη]; linarith
  have hηε : η < ε := by rw [hη]; linarith [min_le_left ε δ]
  have hηδ : η < δ := by rw [hη]; linarith [min_le_right ε δ]
  have hcx : ∀ c : ℝ, Continuous (fun x => ev q x c * D) := fun c =>
    ((ev_cont q).comp (continuous_id.prodMk continuous_const)).mul continuous_const
  have hA : 0 < ev q x0 (y0 + η) * D := by
    have h1 := hd x0 (y0 + η) y0
    rw [h0, sub_zero] at h1
    have h2 := hpos x0 (y0 + η) y0 (by simpa using hδ)
      (by rw [add_sub_cancel_left, abs_of_pos hη0]; exact hηδ) (by simpa using hδ)
    rw [h1]
    have h3 : y0 + η - y0 = η := by ring
    rw [h3, mul_assoc]
    exact mul_pos hη0 h2
  have hB : ev q x0 (y0 - η) * D < 0 := by
    have h1 := hd x0 (y0 - η) y0
    rw [h0, sub_zero] at h1
    have h2 := hpos x0 (y0 - η) y0 (by simpa using hδ)
      (by
        have : y0 - η - y0 = -η := by ring
        rw [this, abs_neg, abs_of_pos hη0]; exact hηδ) (by simpa using hδ)
    rw [h1]
    have h3 : y0 - η - y0 = -η := by ring
    rw [h3, mul_assoc]
    nlinarith
  have eA : ∀ᶠ x in 𝓝 x0, 0 < ev q x (y0 + η) * D :=
    ((hcx (y0 + η)).tendsto x0).eventually (lt_mem_nhds hA)
  have eB : ∀ᶠ x in 𝓝 x0, ev q x (y0 - η) * D < 0 :=
    ((hcx (y0 - η)).tendsto x0).eventually (gt_mem_nhds hB)
  filter_upwards [eA, eB] with x hxA hxB
  have hcy : Continuous (fun y => ev q x y * D) :=
    ((ev_cont q).comp (continuous_const.prodMk continuous_id)).mul continuous_const
  have hivt := intermediate_value_Ioo (by linarith : y0 - η ≤ y0 + η) hcy.continuousOn
  obtain ⟨y, hy, hy0⟩ := hivt ⟨hxB, hxA⟩
  refine ⟨y, ?_, ?_⟩
  · rw [abs_lt]
    constructor <;> linarith [hy.1, hy.2]
  · rcases mul_eq_zero.mp hy0 with h | h
    · exact h
    · exact absurd h hD

lemma implicit_deriv (q : PlanePolynomial) {f : ℝ → ℝ} {x0 : ℝ} (hc : ContinuousAt f x0)
    (hz : ∀ᶠ x in 𝓝 x0, ev q x (f x) = 0) (hD : ev (pderiv 1 q) x0 (f x0) ≠ 0) :
    HasDerivAt f (-(ev (pderiv 0 q) x0 (f x0)) / ev (pderiv 1 q) x0 (f x0)) x0 := by
  obtain ⟨Ψ, hΨ, hd, he⟩ := exists_dq q
  obtain ⟨y0, hy0⟩ : ∃ y0, y0 = f x0 := ⟨_, rfl⟩
  rw [← hy0] at hD ⊢
  have h0 : ev q x0 y0 = 0 := by rw [hy0]; exact hz.self_of_nhds
  rw [hasDerivAt_iff_tendsto_slope]
  have hG : Tendsto (fun x => Ψ (x, f x, y0)) (𝓝 x0) (𝓝 (ev (pderiv 1 q) x0 y0)) := by
    have h1 : ContinuousAt (fun x => Ψ (x, f x, y0)) x0 :=
      hΨ.continuousAt.comp (continuousAt_id.prodMk (hc.prodMk continuousAt_const))
    have h2 : Tendsto (fun x => Ψ (x, f x, y0)) (𝓝 x0) (𝓝 (Ψ (x0, f x0, y0))) := h1.tendsto
    rw [← hy0, he x0 y0] at h2
    exact h2
  have hS := (ev_hasDerivAt_x q x0 y0).tendsto_slope
  have hT : Tendsto (fun x => -(slope (fun s => ev q s y0) x0 x) / Ψ (x, f x, y0)) (𝓝[≠] x0)
      (𝓝 (-(ev (pderiv 0 q) x0 y0) / ev (pderiv 1 q) x0 y0)) :=
    hS.neg.div (hG.mono_left nhdsWithin_le_nhds) hD
  refine hT.congr' ?_
  have hz' : ∀ᶠ x in 𝓝[≠] x0, ev q x (f x) = 0 := nhdsWithin_le_nhds hz
  have hne : ∀ᶠ x in 𝓝[≠] x0, Ψ (x, f x, y0) ≠ 0 :=
    nhdsWithin_le_nhds (hG.eventually_ne hD)
  have hx : ∀ᶠ x in 𝓝[≠] x0, x ≠ x0 := eventually_mem_nhdsWithin
  filter_upwards [hz', hne, hx] with x h1 h2 h3
  have h4 := hd x (f x) y0
  rw [h1] at h4
  have h5 : x - x0 ≠ 0 := sub_ne_zero.mpr h3
  rw [slope_def_field, slope_def_field, h0, ← hy0]
  field_simp
  linear_combination h4

/-! ### Derivative sequence along a branch -/

/-- Numerators of the derivatives of an implicit function. -/
noncomputable def Npoly (p : PlanePolynomial) : ℕ → PlanePolynomial
  | 0 => X 1
  | k + 1 => (pderiv 0 (Npoly p k) * pderiv 1 p - pderiv 1 (Npoly p k) * pderiv 0 p) * pderiv 1 p
      - C (2 * (k : ℝ)) * Npoly p k *
        (pderiv 0 (pderiv 1 p) * pderiv 1 p - pderiv 1 (pderiv 1 p) * pderiv 0 p)

/-- The derivative sequence of an implicit function. -/
noncomputable def gseq (p : PlanePolynomial) (f : ℝ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  ev (Npoly p k) x (f x) / (ev (pderiv 1 p) x (f x)) ^ (2 * k)

lemma gseq_zero (p : PlanePolynomial) (f : ℝ → ℝ) (x : ℝ) : gseq p f 0 x = f x := by
  simp [gseq, Npoly, ev]

lemma gseq_dseq (p : PlanePolynomial) {f : ℝ → ℝ} {α β : ℝ} (hc : ContinuousOn f (Ioo α β))
    (hz : ∀ x ∈ Ioo α β, ev p x (f x) = 0)
    (hD : ∀ x ∈ Ioo α β, ev (pderiv 1 p) x (f x) ≠ 0) :
    DSeq (Ioo α β) (gseq p f) ∧
      ∀ x ∈ Ioo α β, gseq p f 1 x = -(ev (pderiv 0 p) x (f x)) / ev (pderiv 1 p) x (f x) := by
  have hfd : ∀ x ∈ Ioo α β,
      HasDerivAt f (-(ev (pderiv 0 p) x (f x)) / ev (pderiv 1 p) x (f x)) x := by
    intro x hx
    refine implicit_deriv p (hc.continuousAt (isOpen_Ioo.mem_nhds hx)) ?_ (hD x hx)
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using hz y hy
  have hds : DSeq (Ioo α β) (gseq p f) := by
    intro k x hx
    have hN := ev_hasDerivAt_graph (Npoly p k) (hfd x hx)
    have hP := ev_hasDerivAt_graph (pderiv 1 p) (hfd x hx)
    have hD' := hD x hx
    have hd := hN.div (hP.pow (2 * k)) (pow_ne_zero _ hD')
    refine hd.congr_deriv ?_
    simp only [gseq, Npoly, ev, map_sub, map_mul, MvPolynomial.eval_C, Pi.pow_apply]
    simp only [ev] at hD'
    rcases k with _ | k
    · simp
      field_simp
      ring
    · have e1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      have e2 : 2 * (k + 1 + 1) = 2 * k + 1 + 1 + 1 + 1 := by omega
      have e3 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
      rw [e1, e2, e3]
      push_cast
      field_simp
      ring
  refine ⟨hds, ?_⟩
  intro x hx
  have h1 := hds 0 x hx
  have h2 : gseq p f 0 = f := funext (gseq_zero p f)
  rw [h2] at h1
  exact h1.unique (hfd x hx)

/-! ### Degrees -/

lemma supp_pderiv {i : Fin 2} {q : PlanePolynomial} {m : Fin 2 →₀ ℕ}
    (hm : m ∈ (pderiv i q).support) : m + Finsupp.single i 1 ∈ q.support := by
  rw [MvPolynomial.mem_support_iff] at hm ⊢
  rw [coeff_pderiv] at hm
  exact left_ne_zero_of_mul hm

lemma sum_add_single (m : Fin 2 →₀ ℕ) (i : Fin 2) :
    ((m + Finsupp.single i 1).sum fun _ e => e) = (m.sum fun _ e => e) + 1 := by
  rw [Finsupp.sum_add_index' (by simp) (by simp)]
  simp

lemma totalDegree_pderiv_le (i : Fin 2) (q : PlanePolynomial) :
    (pderiv i q).totalDegree ≤ q.totalDegree := by
  unfold MvPolynomial.totalDegree
  apply Finset.sup_le
  intro m hm
  have h := le_totalDegree (supp_pderiv hm)
  rw [sum_add_single] at h
  unfold MvPolynomial.totalDegree at h
  omega

lemma totalDegree_pderiv_lt {i : Fin 2} {q : PlanePolynomial} (h : pderiv i q ≠ 0) :
    (pderiv i q).totalDegree < q.totalDegree := by
  obtain ⟨m0, hm0⟩ := MvPolynomial.ne_zero_iff.mp h
  have h0 := le_totalDegree (supp_pderiv (MvPolynomial.mem_support_iff.mpr hm0))
  rw [sum_add_single] at h0
  have hpos : 0 < q.totalDegree := by omega
  unfold MvPolynomial.totalDegree at hpos ⊢
  rw [Finset.sup_lt_iff hpos]
  intro m hm
  have h1 := le_totalDegree (supp_pderiv hm)
  rw [sum_add_single] at h1
  unfold MvPolynomial.totalDegree at h1
  omega

lemma deg_pos_of_not_unit {q : PlanePolynomial} (h0 : q ≠ 0) (hu : ¬ IsUnit q) :
    0 < q.totalDegree := by
  by_contra h
  have h1 : q.totalDegree = 0 := by omega
  have h2 := totalDegree_eq_zero_iff_eq_C.mp h1
  apply hu
  rw [h2]
  have h3 : coeff 0 q ≠ 0 := by
    intro hc
    rw [hc, map_zero] at h2
    exact h0 h2
  exact (isUnit_iff_ne_zero.mpr h3).map (C : ℝ →+* PlanePolynomial)

lemma deg_le_of_dvd {p q : PlanePolynomial} (h : p ∣ q) (hq : q ≠ 0) :
    p.totalDegree ≤ q.totalDegree := by
  obtain ⟨c, rfl⟩ := h
  have hp : p ≠ 0 := left_ne_zero_of_mul hq
  have hc : c ≠ 0 := right_ne_zero_of_mul hq
  rw [totalDegree_mul_of_isDomain hp hc]
  omega

lemma eq_C_of_pderiv_zero {q : PlanePolynomial} (h : ∀ i, pderiv i q = 0) :
    q = C (coeff 0 q) := by
  ext m
  rw [coeff_C]
  by_cases hm : 0 = m
  · simp [hm]
  · rw [if_neg hm]
    have hex : ∃ i, m i ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hm (Finsupp.ext (fun i => (hcon i).symm))
    obtain ⟨i, hi⟩ := hex
    have h1 : coeff (m - Finsupp.single i 1) (pderiv i q) = 0 := by
      rw [h i]; simp
    rw [coeff_pderiv] at h1
    have h2 : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
      apply tsub_add_cancel_of_le
      rw [Finsupp.single_le_iff]
      omega
    rw [h2] at h1
    rcases mul_eq_zero.mp h1 with h3 | h3
    · exact h3
    · exfalso
      exact absurd h3 (Nat.cast_add_one_ne_zero _)

lemma irreducible_not_dvd_pderiv {p : PlanePolynomial} (hp : Irreducible p) :
    ¬ (p ∣ pderiv 0 p ∧ p ∣ pderiv 1 p) := by
  rintro ⟨h0, h1⟩
  have hz : ∀ i : Fin 2, pderiv i p = 0 := by
    intro i
    by_contra hne
    have hdvd : p ∣ pderiv i p := by
      fin_cases i
      · exact h0
      · exact h1
    have := deg_le_of_dvd hdvd hne
    have := totalDegree_pderiv_lt hne
    omega
  have hC := eq_C_of_pderiv_zero hz
  have hpos := deg_pos_of_not_unit hp.ne_zero hp.not_isUnit
  rw [hC, totalDegree_C] at hpos
  exact lt_irrefl _ hpos

lemma Npoly_deg (p : PlanePolynomial) (d : ℕ) (hd : p.totalDegree ≤ d) :
    ∀ k, (Npoly p k).totalDegree ≤ 1 + 2 * d * k := by
  intro k
  induction k with
  | zero => simp [Npoly]
  | succ k ih =>
    have h0 := totalDegree_pderiv_le 0 p
    have h1 := totalDegree_pderiv_le 1 p
    have h00 := totalDegree_pderiv_le 0 (pderiv 1 p)
    have h11 := totalDegree_pderiv_le 1 (pderiv 1 p)
    have hN0 := totalDegree_pderiv_le 0 (Npoly p k)
    have hN1 := totalDegree_pderiv_le 1 (Npoly p k)
    have a1 := totalDegree_mul (pderiv 0 (Npoly p k)) (pderiv 1 p)
    have a2 := totalDegree_mul (pderiv 1 (Npoly p k)) (pderiv 0 p)
    have a3 := totalDegree_sub (pderiv 0 (Npoly p k) * pderiv 1 p)
      (pderiv 1 (Npoly p k) * pderiv 0 p)
    have a4 := totalDegree_mul
      (pderiv 0 (Npoly p k) * pderiv 1 p - pderiv 1 (Npoly p k) * pderiv 0 p) (pderiv 1 p)
    have b1 := totalDegree_mul (pderiv 0 (pderiv 1 p)) (pderiv 1 p)
    have b2 := totalDegree_mul (pderiv 1 (pderiv 1 p)) (pderiv 0 p)
    have b3 := totalDegree_sub (pderiv 0 (pderiv 1 p) * pderiv 1 p)
      (pderiv 1 (pderiv 1 p) * pderiv 0 p)
    have b4 := totalDegree_mul (C (2 * (k : ℝ))) (Npoly p k)
    have b5 := totalDegree_mul (C (2 * (k : ℝ)) * Npoly p k)
      (pderiv 0 (pderiv 1 p) * pderiv 1 p - pderiv 1 (pderiv 1 p) * pderiv 0 p)
    have b6 : (C (2 * (k : ℝ)) : PlanePolynomial).totalDegree = 0 := totalDegree_C _
    have c1 := totalDegree_sub
      ((pderiv 0 (Npoly p k) * pderiv 1 p - pderiv 1 (Npoly p k) * pderiv 0 p) * pderiv 1 p)
      (C (2 * (k : ℝ)) * Npoly p k *
        (pderiv 0 (pderiv 1 p) * pderiv 1 p - pderiv 1 (pderiv 1 p) * pderiv 0 p))
    have e : 2 * d * (k + 1) = 2 * d * k + 2 * d := by ring
    rw [Npoly, e]
    omega

end OMA.YG

namespace OMA.YG

open OMA.S_mo_333673
open Set Filter Topology MvPolynomial

lemma ev_eq (q : PlanePolynomial) (z : Point) : MvPolynomial.eval z q = ev q (z 0) (z 1) := by
  rw [ev, ← pt_eta z]

lemma dvd_ev_zero {p q : PlanePolynomial} (h : p ∣ q) {x y : ℝ} (h0 : ev p x y = 0) :
    ev q x y = 0 := by
  obtain ⟨c, rfl⟩ := h
  unfold ev at h0 ⊢
  rw [map_mul, h0, zero_mul]

lemma Cov.list {ι : Type} {r K : ℕ} (S : ι → Set Point) : ∀ (L : List ι),
    (∀ f ∈ L, Cov r K (S f)) → Cov r (L.length * K) (⋃ f ∈ L, S f)
  | [], _ => by simpa using Cov.empty r
  | a :: L, h => by
    have h1 := h a List.mem_cons_self
    have h2 := Cov.list S L (fun f hf => h f (List.mem_cons_of_mem _ hf))
    have h3 := h1.union h2
    have e : (⋃ f ∈ a :: L, S f) = S a ∪ ⋃ f ∈ L, S f := by
      ext z
      simp
    rw [e]
    exact h3.mono (by rw [List.length_cons, Nat.add_mul, one_mul]; omega)

lemma fiber_fin {d : ℕ} {p : PlanePolynomial} (hp : Irreducible p) (hd : p.totalDegree ≤ d)
    (x : ℝ) :
    {y : ℝ | ev p x y = 0 ∧ ev (pderiv 1 p) x y ≠ 0}.Finite ∧
    {y : ℝ | ev p x y = 0 ∧ ev (pderiv 1 p) x y ≠ 0}.ncard ≤ Bz d 1 := by
  by_cases hdiv : p ∣ (X 0 - C x)
  · obtain ⟨c, hc⟩ := hdiv
    have hempty : {y : ℝ | ev p x y = 0 ∧ ev (pderiv 1 p) x y ≠ 0} = ∅ := by
      ext y
      simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
      rintro ⟨h0, h1⟩
      have hpd1 : pderiv 1 (X 0 - C x : PlanePolynomial) = 0 := by
        simp [pderiv_X, Pi.single_apply]
      have hpd0 : pderiv 0 (X 0 - C x : PlanePolynomial) = 1 := by
        simp [pderiv_X]
      rw [hc, pderiv_mul] at hpd1 hpd0
      have e1 := congrArg (MvPolynomial.eval ![x, y]) hpd1
      have e0 := congrArg (MvPolynomial.eval ![x, y]) hpd0
      simp only [map_add, map_mul, map_zero, map_one] at e1 e0
      unfold ev at h0 h1
      rw [h0, zero_mul, add_zero] at e1 e0
      rcases mul_eq_zero.mp e1 with h | h
      · exact h1 h
      · rw [h, mul_zero] at e0
        exact zero_ne_one e0
    rw [hempty]
    simp
  · have hdeg : (X 0 - C x : PlanePolynomial).totalDegree ≤ 1 := by
      refine (totalDegree_sub _ _).trans ?_
      rw [totalDegree_X, totalDegree_C]
      simp
    have h := bez d 1 p (X 0 - C x) hp hdiv hd hdeg
    have hsub : (fun y : ℝ => (![x, y] : Point)) '' {y | ev p x y = 0 ∧ ev (pderiv 1 p) x y ≠ 0} ⊆
        {z : Point | MvPolynomial.eval z p = 0 ∧ MvPolynomial.eval z (X 0 - C x) = 0} := by
      rintro _ ⟨y, ⟨h0, _⟩, rfl⟩
      exact ⟨h0, by simp⟩
    have hinj : Function.Injective (fun y : ℝ => (![x, y] : Point)) := by
      intro a b hab
      have h2 := congrFun hab 1
      simpa using h2
    have hfin := (h.1.subset hsub).of_finite_image hinj.injOn
    refine ⟨hfin, ?_⟩
    calc {y : ℝ | ev p x y = 0 ∧ ev (pderiv 1 p) x y ≠ 0}.ncard
        = ((fun y : ℝ => (![x, y] : Point)) ''
            {y | ev p x y = 0 ∧ ev (pderiv 1 p) x y ≠ 0}).ncard :=
          (Set.ncard_image_of_injective _ hinj).symm
      _ ≤ _ := Set.ncard_le_ncard hsub h.1
      _ ≤ Bz d 1 := h.2

/-- The gently sloped part of the curve over an interval of abscissae. -/
def GXJ (p : PlanePolynomial) (α β : ℝ) : Set Point :=
  {z | ev p (z 0) (z 1) = 0 ∧ z 0 ∈ Ioo α β ∧ z 1 ∈ Ioo (0 : ℝ) 1 ∧
    |ev (pderiv 0 p) (z 0) (z 1)| < 2 * |ev (pderiv 1 p) (z 0) (z 1)|}

/-- What holds at the points of the curve above a good abscissa. -/
def HJc (p : PlanePolynomial) (r : ℕ) (x y : ℝ) : Prop :=
  y ≠ 0 ∧ y ≠ 1 ∧ |ev (pderiv 0 p) x y| ≠ 2 * |ev (pderiv 1 p) x y| ∧
    ∀ k, 2 ≤ k → k ≤ r + 2 → (p ∣ Npoly p k ∨ ev (Npoly p k) x y ≠ 0)

lemma strip_cov (d r : ℕ) : ∃ K : ℕ, ∀ (p : PlanePolynomial) (α β : ℝ), Irreducible p →
    p.totalDegree ≤ d → 0 ≤ α → α < β → β ≤ 1 →
    (∀ x ∈ Ioo α β, ∀ y ∈ Icc (0 : ℝ) 1, ev p x y = 0 → HJc p r x y) →
    Cov r K (GXJ p α β) := by
  obtain ⟨K, hK⟩ := branch_cov r
  refine ⟨Bz d 1 * K, ?_⟩
  intro p α β hp hd hα hαβ hβ hJ
  obtain ⟨E, hE⟩ : ∃ E : Set (ℝ × ℝ), E = {w | w.1 ∈ Ioo α β ∧ w.2 ∈ Icc (0 : ℝ) 1 ∧
      ev p w.1 w.2 = 0 ∧ |ev (pderiv 0 p) w.1 w.2| < 2 * |ev (pderiv 1 p) w.1 w.2|} := ⟨_, rfl⟩
  have memE : ∀ x y, (x, y) ∈ E ↔ (x ∈ Ioo α β ∧ y ∈ Icc (0 : ℝ) 1 ∧ ev p x y = 0 ∧
      |ev (pderiv 0 p) x y| < 2 * |ev (pderiv 1 p) x y|) := by
    intro x y
    rw [hE]
    rfl
  have hDne : ∀ x y, (x, y) ∈ E → ev (pderiv 1 p) x y ≠ 0 := by
    intro x y h hz
    have h1 := ((memE x y).mp h).2.2.2
    rw [hz, abs_zero, mul_zero] at h1
    exact absurd h1 (not_lt.mpr (abs_nonneg _))
  have p1 : ∀ z ∈ E, z.1 ∈ Ioo α β ∧ z.2 ∈ Icc (0 : ℝ) 1 := by
    intro z hz
    have h1 := (memE z.1 z.2).mp hz
    exact ⟨h1.1, h1.2.1⟩
  have p2 : ∀ x ∈ Ioo α β, ∀ y, (x, y) ∈ closure E → (x, y) ∈ E := by
    intro x hx y hxy
    have hcl : IsClosed ({w : ℝ × ℝ | w.2 ∈ Icc (0 : ℝ) 1} ∩ ({w : ℝ × ℝ | ev p w.1 w.2 = 0} ∩
        {w : ℝ × ℝ | |ev (pderiv 0 p) w.1 w.2| ≤ 2 * |ev (pderiv 1 p) w.1 w.2|})) :=
      (isClosed_Icc.preimage continuous_snd).inter
        ((isClosed_eq (ev_cont p) continuous_const).inter
          (isClosed_le (ev_cont (pderiv 0 p)).abs
            (continuous_const.mul (ev_cont (pderiv 1 p)).abs)))
    have hsub : E ⊆ {w : ℝ × ℝ | w.2 ∈ Icc (0 : ℝ) 1} ∩ ({w : ℝ × ℝ | ev p w.1 w.2 = 0} ∩
        {w : ℝ × ℝ | |ev (pderiv 0 p) w.1 w.2| ≤ 2 * |ev (pderiv 1 p) w.1 w.2|}) := by
      intro w hw
      have h1 := (memE w.1 w.2).mp hw
      exact ⟨h1.2.1, h1.2.2.1, h1.2.2.2.le⟩
    obtain ⟨hy, hz, hle⟩ := closure_minimal hsub hcl hxy
    have hz' : ev p x y = 0 := hz
    have hle' : |ev (pderiv 0 p) x y| ≤ 2 * |ev (pderiv 1 p) x y| := hle
    have h2 := (hJ x hx y hy hz').2.2.1
    exact (memE x y).mpr ⟨hx, hy, hz', lt_of_le_of_ne hle' h2⟩
  have p3 : ∀ x, {y | (x, y) ∈ E}.Finite ∧ {y | (x, y) ∈ E}.ncard ≤ Bz d 1 := by
    intro x
    have ff := fiber_fin hp hd x
    have hsub : {y | (x, y) ∈ E} ⊆ {y : ℝ | ev p x y = 0 ∧ ev (pderiv 1 p) x y ≠ 0} := by
      intro y hy
      exact ⟨((memE x y).mp hy).2.2.1, hDne x y hy⟩
    exact ⟨ff.1.subset hsub, (Set.ncard_le_ncard hsub ff.1).trans ff.2⟩
  have p4 : ∀ x0 y0, (x0, y0) ∈ E → ∀ ε > 0, ∀ᶠ x in 𝓝 x0, ∃ y, |y - y0| < ε ∧ (x, y) ∈ E := by
    intro x0 y0 h ε hε
    have h1 := (memE x0 y0).mp h
    have hj := hJ x0 h1.1 y0 h1.2.1 h1.2.2.1
    have hy0 : y0 ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne h1.2.1.1 (Ne.symm hj.1), lt_of_le_of_ne h1.2.1.2 hj.2.1⟩
    have hU : IsOpen ({w : ℝ × ℝ | w.1 ∈ Ioo α β} ∩ ({w : ℝ × ℝ | w.2 ∈ Ioo (0 : ℝ) 1} ∩
        {w : ℝ × ℝ | |ev (pderiv 0 p) w.1 w.2| < 2 * |ev (pderiv 1 p) w.1 w.2|})) :=
      (isOpen_Ioo.preimage continuous_fst).inter
        ((isOpen_Ioo.preimage continuous_snd).inter
          (isOpen_lt (ev_cont (pderiv 0 p)).abs
            (continuous_const.mul (ev_cont (pderiv 1 p)).abs)))
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU (x0, y0) ⟨h1.1, hy0, h1.2.2.2⟩
    have e1 := loc_exists p x0 y0 h1.2.2.1 (hDne x0 y0 h) (min ε δ) (lt_min hε hδ)
    have e2 : ∀ᶠ x in 𝓝 x0, |x - x0| < δ := by
      filter_upwards [Metric.ball_mem_nhds x0 hδ] with x hx
      have h8 : dist x x0 < δ := hx
      rwa [Real.dist_eq] at h8
    filter_upwards [e1, e2] with x hx1 hx2
    obtain ⟨y, hy, hy0'⟩ := hx1
    refine ⟨y, lt_of_lt_of_le hy (min_le_left _ _), ?_⟩
    have hmem : (x, y) ∈ Metric.ball (x0, y0) δ := by
      rw [Metric.mem_ball, Prod.dist_eq]
      simp only [Real.dist_eq]
      exact max_lt hx2 (lt_of_lt_of_le hy (min_le_right _ _))
    obtain ⟨hxJ, hyI, hlt⟩ := hball hmem
    have hyI' : y ∈ Ioo (0 : ℝ) 1 := hyI
    exact (memE x y).mpr ⟨hxJ, ⟨hyI'.1.le, hyI'.2.le⟩, hy0', hlt⟩
  have p5 : ∀ x0 y0, (x0, y0) ∈ E → ∃ ε > 0, ∀ᶠ x in 𝓝 x0, ∀ y1 y2, |y1 - y0| < ε →
      |y2 - y0| < ε → (x, y1) ∈ E → (x, y2) ∈ E → y1 = y2 := by
    intro x0 y0 h
    obtain ⟨ε, hε, hu⟩ := loc_unique p x0 y0 (hDne x0 y0 h)
    refine ⟨ε, hε, ?_⟩
    filter_upwards [Metric.ball_mem_nhds x0 hε] with x hx y1 y2 a b c d'
    have h8 : dist x x0 < ε := hx
    rw [Real.dist_eq] at h8
    exact hu x y1 y2 h8 a b ((memE x y1).mp c).2.2.1 ((memE x y2).mp d').2.2.1
  obtain ⟨L, hL, hLc, hLcov⟩ := peel (Bz d 1) α β E p1 p2 p3 p4 p5
  have hbranch : ∀ f ∈ L, Cov r K {z : Point | z 0 ∈ Ioo α β ∧ z 1 = f (z 0)} := by
    intro f hf
    obtain ⟨hfc, hfE⟩ := hLc f hf
    have hz : ∀ x ∈ Ioo α β, ev p x (f x) = 0 := fun x hx => ((memE x (f x)).mp (hfE x hx)).2.2.1
    have hD : ∀ x ∈ Ioo α β, ev (pderiv 1 p) x (f x) ≠ 0 := fun x hx => hDne x (f x) (hfE x hx)
    obtain ⟨hds, hg1⟩ := gseq_dseq p hfc hz hD
    have h := hK α β (gseq p f) hα hαβ hβ hds ?_ ?_ ?_
    · have e : {z : Point | z 0 ∈ Ioo α β ∧ z 1 = gseq p f 0 (z 0)} =
          {z : Point | z 0 ∈ Ioo α β ∧ z 1 = f (z 0)} := by
        ext z
        simp only [mem_setOf_eq, gseq_zero]
      rw [e] at h
      exact h
    · intro x hx
      rw [gseq_zero]
      exact ((memE x (f x)).mp (hfE x hx)).2.1
    · intro x hx
      have h1 := ((memE x (f x)).mp (hfE x hx)).2.2.2
      rw [hg1 x hx, abs_div, abs_neg, div_le_iff₀ (abs_pos.mpr (hD x hx))]
      exact h1.le
    · intro k hk1 hk2
      by_cases hdiv : p ∣ Npoly p k
      · left
        intro x hx
        have h1 := dvd_ev_zero hdiv (hz x hx)
        unfold gseq
        rw [h1, zero_div]
      · right
        intro x hx
        have h1 := ((hJ x hx (f x) ((memE x (f x)).mp (hfE x hx)).2.1 (hz x hx)).2.2.2
          k hk1 hk2).resolve_left hdiv
        unfold gseq
        exact div_ne_zero h1 (pow_ne_zero _ (hD x hx))
  have hall := Cov.list (fun f : ℝ → ℝ => {z : Point | z 0 ∈ Ioo α β ∧ z 1 = f (z 0)}) L hbranch
  have hset : GXJ p α β = ⋃ f ∈ L, {z : Point | z 0 ∈ Ioo α β ∧ z 1 = f (z 0)} := by
    ext z
    simp only [GXJ, mem_setOf_eq, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨h0, h1, h2, h3⟩
      obtain ⟨f, hf, hfz⟩ := hLcov (z 0, z 1) ((memE _ _).mpr ⟨h1, ⟨h2.1.le, h2.2.le⟩, h0, h3⟩)
      exact ⟨f, hf, h1, hfz⟩
    · rintro ⟨f, hf, h1, h2⟩
      have h3 := (memE _ _).mp ((hLc f hf).2 (z 0) h1)
      rw [← h2] at h3
      have hj := hJ (z 0) h1 (z 1) h3.2.1 h3.2.2.1
      exact ⟨h3.2.2.1, h1, ⟨lt_of_le_of_ne h3.2.1.1 (Ne.symm hj.1),
        lt_of_le_of_ne h3.2.1.2 hj.2.1⟩, h3.2.2.2⟩
  rw [hset]
  exact hall.mono (Nat.mul_le_mul_right K hL)

lemma strips_cov (d r : ℕ) : ∀ n : ℕ, ∃ Kn : ℕ, ∀ (p : PlanePolynomial) (Xb : Finset ℝ)
    (α β : ℝ), Irreducible p → p.totalDegree ≤ d → 0 ≤ α → β ≤ 1 →
    (Xb.filter (fun x => x ∈ Ioo α β)).card ≤ n →
    (∀ x ∈ Ioo (0 : ℝ) 1, x ∉ Xb → ∀ y ∈ Icc (0 : ℝ) 1, ev p x y = 0 → HJc p r x y) →
    Cov r Kn (GXJ p α β) := by
  obtain ⟨Ks, hKs⟩ := strip_cov d r
  have base : ∀ (p : PlanePolynomial) (Xb : Finset ℝ) (α β : ℝ), Irreducible p →
      p.totalDegree ≤ d → 0 ≤ α → β ≤ 1 →
      (Xb.filter (fun x => x ∈ Ioo α β)) = ∅ →
      (∀ x ∈ Ioo (0 : ℝ) 1, x ∉ Xb → ∀ y ∈ Icc (0 : ℝ) 1, ev p x y = 0 → HJc p r x y) →
      Cov r Ks (GXJ p α β) := by
    intro p Xb α β hp hd hα hβ hemp hyp
    by_cases hαβ : α < β
    · refine hKs p α β hp hd hα hαβ hβ ?_
      intro x hx y hy hz
      refine hyp x ⟨by linarith [hx.1], by linarith [hx.2]⟩ ?_ y hy hz
      intro hxb
      have hmem : x ∈ Xb.filter (fun x => x ∈ Ioo α β) := Finset.mem_filter.mpr ⟨hxb, hx⟩
      rw [hemp] at hmem
      exact absurd hmem (Finset.notMem_empty x)
    · have hempty : GXJ p α β = ∅ := by
        ext z
        simp only [GXJ, mem_setOf_eq, mem_empty_iff_false, iff_false]
        rintro ⟨_, h1, _⟩
        exact hαβ (h1.1.trans h1.2)
      rw [hempty]
      exact (Cov.empty r).mono (Nat.zero_le _)
  intro n
  induction n with
  | zero =>
    refine ⟨Ks, ?_⟩
    intro p Xb α β hp hd hα hβ hcard hyp
    exact base p Xb α β hp hd hα hβ (Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)) hyp
  | succ n ih =>
    obtain ⟨Kn, hKn⟩ := ih
    refine ⟨Kn + Bz d 1 + Kn + Ks, ?_⟩
    intro p Xb α β hp hd hα hβ hcard hyp
    by_cases hemp : (Xb.filter (fun x => x ∈ Ioo α β)) = ∅
    · exact (base p Xb α β hp hd hα hβ hemp hyp).mono (by omega)
    obtain ⟨xs, hxs⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    obtain ⟨hxsb, hxsJ⟩ := Finset.mem_filter.mp hxs
    have hc1 : (Xb.filter (fun x => x ∈ Ioo α xs)).card ≤ n := by
      have hsub : Xb.filter (fun x => x ∈ Ioo α xs) ⊆
          (Xb.filter (fun x => x ∈ Ioo α β)).erase xs := by
        intro x hx
        obtain ⟨hxb, hxJ⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_erase.mpr ⟨ne_of_lt hxJ.2,
          Finset.mem_filter.mpr ⟨hxb, hxJ.1, hxJ.2.trans hxsJ.2⟩⟩
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hxs] at h1
      omega
    have hc2 : (Xb.filter (fun x => x ∈ Ioo xs β)).card ≤ n := by
      have hsub : Xb.filter (fun x => x ∈ Ioo xs β) ⊆
          (Xb.filter (fun x => x ∈ Ioo α β)).erase xs := by
        intro x hx
        obtain ⟨hxb, hxJ⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_erase.mpr ⟨ne_of_gt hxJ.1,
          Finset.mem_filter.mpr ⟨hxb, hxsJ.1.trans hxJ.1, hxJ.2⟩⟩
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hxs] at h1
      omega
    have left := hKn p Xb α xs hp hd hα (by linarith [hxsJ.2]) hc1 hyp
    have right := hKn p Xb xs β hp hd (by linarith [hxsJ.1]) hβ hc2 hyp
    have ff := fiber_fin hp hd xs
    have hmidsub : {z : Point | z ∈ GXJ p α β ∧ z 0 = xs} ⊆
        (fun y : ℝ => (![xs, y] : Point)) '' {y : ℝ | ev p xs y = 0 ∧ ev (pderiv 1 p) xs y ≠ 0} := by
      rintro z ⟨⟨h0, _, _, h3⟩, hz0⟩
      refine ⟨z 1, ⟨by rw [← hz0]; exact h0, ?_⟩, by rw [← hz0]; exact (pt_eta z).symm⟩
      rw [← hz0]
      intro hzero
      rw [hzero, abs_zero, mul_zero] at h3
      exact absurd h3 (not_lt.mpr (abs_nonneg _))
    have hmidfin := (ff.1.image (fun y : ℝ => (![xs, y] : Point))).subset hmidsub
    have hmidcard : {z : Point | z ∈ GXJ p α β ∧ z 0 = xs}.ncard ≤ Bz d 1 :=
      (Set.ncard_le_ncard hmidsub (ff.1.image _)).trans
        ((Set.ncard_image_le ff.1).trans ff.2)
    have mid := Cov.finite r hmidfin hmidcard (by
      rintro z ⟨⟨_, h1, h2, _⟩, _⟩ a
      fin_cases a
      · show |z 0| ≤ 1
        rw [abs_le]
        constructor <;> linarith [h1.1, h1.2]
      · show |z 1| ≤ 1
        rw [abs_le]
        constructor <;> linarith [h2.1, h2.2])
    have hset : GXJ p α β = GXJ p α xs ∪ {z : Point | z ∈ GXJ p α β ∧ z 0 = xs} ∪ GXJ p xs β := by
      ext z
      simp only [GXJ, mem_setOf_eq, mem_union, mem_Ioo]
      constructor
      · rintro ⟨h0, ⟨h1, h2⟩, h3, h4⟩
        rcases lt_trichotomy (z 0) xs with h | h | h
        · exact Or.inl (Or.inl ⟨h0, ⟨h1, h⟩, h3, h4⟩)
        · exact Or.inl (Or.inr ⟨⟨h0, ⟨h1, h2⟩, h3, h4⟩, h⟩)
        · exact Or.inr ⟨h0, ⟨h, h2⟩, h3, h4⟩
      · rintro ((⟨h0, ⟨h1, h2⟩, h3, h4⟩ | ⟨h, _⟩) | ⟨h0, ⟨h1, h2⟩, h3, h4⟩)
        · exact ⟨h0, ⟨h1, h2.trans hxsJ.2⟩, h3, h4⟩
        · exact h
        · exact ⟨h0, ⟨hxsJ.1.trans h1, h2⟩, h3, h4⟩
    rw [hset]
    exact ((left.union mid).union right).mono (by omega)

/-- The auxiliary polynomials whose zeros on the curve give the bad abscissae. -/
noncomputable def Qlist (p : PlanePolynomial) (r : ℕ) : List PlanePolynomial :=
  X 1 :: (X 1 - 1) :: (pderiv 0 p - C 2 * pderiv 1 p) :: (pderiv 0 p + C 2 * pderiv 1 p) ::
    (List.range (r + 3)).map (Npoly p)

lemma Qlist_deg {p : PlanePolynomial} {d : ℕ} (hd : p.totalDegree ≤ d) (r : ℕ) :
    ∀ q ∈ Qlist p r, q.totalDegree ≤ 1 + 2 * d * (r + 2) + d := by
  intro q hq
  simp only [Qlist, List.mem_cons, List.mem_map, List.mem_range] at hq
  have h0 := totalDegree_pderiv_le 0 p
  have h1 := totalDegree_pderiv_le 1 p
  have hC : (C 2 * pderiv 1 p : PlanePolynomial).totalDegree ≤ d := by
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C]
    omega
  rcases hq with rfl | rfl | rfl | rfl | ⟨k, hk, rfl⟩
  · rw [totalDegree_X]
    omega
  · refine (totalDegree_sub _ _).trans ?_
    rw [totalDegree_X, totalDegree_one]
    exact max_le (by omega) (by omega)
  · refine (totalDegree_sub _ _).trans ?_
    exact (max_le (by omega) hC).trans (by omega)
  · refine (totalDegree_add _ _).trans ?_
    exact (max_le (by omega) hC).trans (by omega)
  · have h2 := Npoly_deg p d hd k
    have h3 : 2 * d * k ≤ 2 * d * (r + 2) := Nat.mul_le_mul_left _ (by omega)
    omega

lemma GX_cov (d r : ℕ) : ∃ M : ℕ, ∀ p : PlanePolynomial, Irreducible p → p.totalDegree ≤ d →
    Cov r M (GXJ p 0 1) := by
  classical
  obtain ⟨D, hDdef⟩ : ∃ D : ℕ, D = 1 + 2 * d * (r + 2) + d := ⟨_, rfl⟩
  obtain ⟨Kn, hKn⟩ := strips_cov d r ((r + 7) * Bz d D)
  refine ⟨Kn, ?_⟩
  intro p hp hd
  have hempty : ∀ q : PlanePolynomial, p ∣ q →
      (∀ z ∈ GXJ p 0 1, ev q (z 0) (z 1) ≠ 0) → Cov r Kn (GXJ p 0 1) := by
    intro q hdiv hne
    have h1 : GXJ p 0 1 = ∅ := by
      ext z
      simp only [mem_empty_iff_false, iff_false]
      intro hz
      exact hne z hz (dvd_ev_zero hdiv hz.1)
    rw [h1]
    exact (Cov.empty r).mono (Nat.zero_le _)
  by_cases h1 : p ∣ X 1
  · refine hempty _ h1 ?_
    rintro z ⟨_, _, h2, _⟩
    simp only [ev, MvPolynomial.eval_X]
    exact ne_of_gt h2.1
  by_cases h2 : p ∣ X 1 - 1
  · refine hempty _ h2 ?_
    rintro z ⟨_, _, h3, _⟩
    simp only [ev, map_sub, MvPolynomial.eval_X, map_one]
    exact sub_ne_zero.mpr (ne_of_lt h3.2)
  by_cases h3 : p ∣ pderiv 0 p - C 2 * pderiv 1 p
  · refine hempty _ h3 ?_
    rintro z ⟨_, _, _, h4⟩ h5
    simp only [ev, map_sub, map_mul, MvPolynomial.eval_C] at h5
    unfold ev at h4
    rw [sub_eq_zero.mp h5, abs_mul, abs_two] at h4
    exact lt_irrefl _ h4
  by_cases h4 : p ∣ pderiv 0 p + C 2 * pderiv 1 p
  · refine hempty _ h4 ?_
    rintro z ⟨_, _, _, h5⟩ h6
    simp only [ev, map_add, map_mul, MvPolynomial.eval_C] at h6
    unfold ev at h5
    rw [eq_neg_of_add_eq_zero_left h6, abs_neg, abs_mul, abs_two] at h5
    exact lt_irrefl _ h5
  -- the bad abscissae
  obtain ⟨t, ht⟩ : ∃ t : PlanePolynomial → Finset ℝ, ∀ q,
      (t q).card ≤ Bz d D ∧ (¬ p ∣ q → q.totalDegree ≤ D → ∀ x y, ev p x y = 0 → ev q x y = 0 →
        x ∈ t q) := by
    refine ⟨fun q => if h : ¬ p ∣ q ∧ q.totalDegree ≤ D then
      ((bez d D p q hp h.1 hd h.2).1.toFinset.image (fun z : Point => z 0)) else ∅, ?_⟩
    intro q
    by_cases h : ¬ p ∣ q ∧ q.totalDegree ≤ D
    · simp only [dif_pos h]
      have hb := bez d D p q hp h.1 hd h.2
      refine ⟨Finset.card_image_le.trans ?_, ?_⟩
      · rw [← Set.ncard_eq_toFinset_card _ hb.1]
        exact hb.2
      · intro _ _ x y hx hy
        refine Finset.mem_image.mpr ⟨![x, y], ?_, by simp⟩
        rw [Set.Finite.mem_toFinset]
        exact ⟨hx, hy⟩
    · simp only [dif_neg h]
      refine ⟨by simp, ?_⟩
      intro h1 h2
      exact absurd ⟨h1, h2⟩ h
  obtain ⟨Xb, hXb⟩ : ∃ Xb : Finset ℝ, Xb = (Qlist p r).toFinset.biUnion t := ⟨_, rfl⟩
  have hcard : Xb.card ≤ (r + 7) * Bz d D := by
    rw [hXb]
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (Bz d D) (fun q _ => (ht q).1)).trans ?_
    rw [smul_eq_mul]
    refine Nat.mul_le_mul_right _ ?_
    refine (List.toFinset_card_le _).trans ?_
    simp [Qlist]
  have hQ : ∀ q ∈ Qlist p r, ¬ p ∣ q → ∀ x, x ∉ Xb → ∀ y, ev p x y = 0 → ev q x y ≠ 0 := by
    intro q hq hdiv x hx y hz hqz
    apply hx
    rw [hXb]
    refine Finset.mem_biUnion.mpr ⟨q, List.mem_toFinset.mpr hq, ?_⟩
    exact (ht q).2 hdiv (hDdef ▸ Qlist_deg hd r q hq) x y hz hqz
  refine hKn p Xb 0 1 hp hd le_rfl le_rfl ((Finset.card_filter_le _ _).trans hcard) ?_
  intro x _ hxb y _ hz
  have q1 := hQ (X 1) (by simp [Qlist]) h1 x hxb y hz
  have q2 := hQ (X 1 - 1) (by simp [Qlist]) h2 x hxb y hz
  have q3 := hQ (pderiv 0 p - C 2 * pderiv 1 p) (by simp [Qlist]) h3 x hxb y hz
  have q4 := hQ (pderiv 0 p + C 2 * pderiv 1 p) (by simp [Qlist]) h4 x hxb y hz
  simp only [ev, MvPolynomial.eval_X] at q1
  simp only [ev, map_sub, MvPolynomial.eval_X, map_one] at q2
  simp only [ev, map_sub, map_mul, MvPolynomial.eval_C] at q3
  simp only [ev, map_add, map_mul, MvPolynomial.eval_C] at q4
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact q1
  · exact fun h => q2 (by rw [h]; simp)
  · intro habs
    unfold ev at habs
    have h5 : |MvPolynomial.eval ![x, y] (pderiv 0 p)| =
        |2 * MvPolynomial.eval ![x, y] (pderiv 1 p)| := by
      rw [habs, abs_mul, abs_two]
    rcases abs_eq_abs.mp h5 with h6 | h6
    · exact q3 (by rw [h6]; ring)
    · exact q4 (by rw [h6]; ring)
  · intro k hk1 hk2
    by_cases hdiv : p ∣ Npoly p k
    · exact Or.inl hdiv
    · right
      refine hQ (Npoly p k) ?_ hdiv x hxb y hz
      simp only [Qlist, List.mem_cons, List.mem_map, List.mem_range]
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, by omega, rfl⟩)))

end OMA.YG

namespace OMA.YG

open OMA.S_mo_333673
open Set Filter Topology MvPolynomial

/-! ### Assembly: edges, singular points, the swap symmetry, reduction to irreducible curves -/

lemma mem_unitCurve (p : PlanePolynomial) (z : Point) :
    z ∈ unitCurve p ↔ (0 ≤ z 0 ∧ z 0 ≤ 1) ∧ (0 ≤ z 1 ∧ z 1 ≤ 1) ∧ ev p (z 0) (z 1) = 0 := by
  rw [← ev_eq p z]
  constructor
  · intro h
    have h0 := h.1 0
    have h1 := h.1 1
    simp only [Pi.zero_apply, zero_add] at h0 h1
    exact ⟨h0, h1, h.2⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨?_, h2⟩
    show ∀ j, (0 : Point) j ≤ z j ∧ z j ≤ (0 : Point) j + 1
    rw [Fin.forall_fin_two]
    exact ⟨by simpa using h0, by simpa using h1⟩

lemma unit_abs {p : PlanePolynomial} {z : Point} (hz : z ∈ unitCurve p) (a : Fin 2) :
    |z a| ≤ 1 := by
  have h := hz.1 a
  simp only [Pi.zero_apply, zero_add] at h
  exact abs_le.mpr ⟨by linarith [h.1], h.2⟩

lemma swapPt_zero (z : Point) : swapPt z 0 = z 1 := by simp [swapPt]

lemma swapPt_one (z : Point) : swapPt z 1 = z 0 := by simp [swapPt]

lemma swapPt_swapPt (z : Point) : swapPt (swapPt z) = z := by
  rw [pt_eta (swapPt (swapPt z)), swapPt_zero, swapPt_one, swapPt_one, swapPt_zero]
  exact (pt_eta z).symm

/-- Exchange of the two variables of a polynomial. -/
noncomputable def swp (p : PlanePolynomial) : PlanePolynomial :=
  rename (Equiv.swap (0 : Fin 2) 1) p

lemma ev_swp (p : PlanePolynomial) (x y : ℝ) : ev (swp p) x y = ev p y x := by
  have e : (![x, y] : Point) ∘ (Equiv.swap (0 : Fin 2) 1) = ![y, x] := by
    funext i
    fin_cases i <;> simp
  unfold ev swp
  rw [eval_rename, e]

lemma pderiv_swp0 (p : PlanePolynomial) : pderiv 0 (swp p) = swp (pderiv 1 p) := by
  have h := pderiv_rename (Equiv.swap (0 : Fin 2) 1).injective 1 p
  rw [Equiv.swap_apply_right] at h
  exact h

lemma pderiv_swp1 (p : PlanePolynomial) : pderiv 1 (swp p) = swp (pderiv 0 p) := by
  have h := pderiv_rename (Equiv.swap (0 : Fin 2) 1).injective 0 p
  rw [Equiv.swap_apply_left] at h
  exact h

lemma swp_irreducible {p : PlanePolynomial} (hp : Irreducible p) : Irreducible (swp p) := by
  have h := (MulEquiv.irreducible_iff (renameEquiv ℝ (Equiv.swap (0 : Fin 2) 1)) (x := p)).mpr hp
  rw [renameEquiv_apply] at h
  exact h

lemma swp_deg (p : PlanePolynomial) : (swp p).totalDegree ≤ p.totalDegree :=
  totalDegree_rename_le _ _

lemma swap_mem (p : PlanePolynomial) (z : Point) :
    swapPt z ∈ unitCurve (swp p) ↔ z ∈ unitCurve p := by
  rw [mem_unitCurve, mem_unitCurve, ev_swp, swapPt_zero, swapPt_one]
  tauto

/-- A finite piece of an irreducible curve cut out by a polynomial it does not divide. -/
lemma fin_cov (d k r : ℕ) (p q : PlanePolynomial) (hp : Irreducible p) (hdiv : ¬ p ∣ q)
    (hd : p.totalDegree ≤ d) (hk : q.totalDegree ≤ k) (S : Set Point)
    (hS : ∀ z ∈ S, z ∈ unitCurve p ∧ ev q (z 0) (z 1) = 0) : Cov r (Bz d k) S := by
  have h := bez d k p q hp hdiv hd hk
  have hsub : S ⊆ {z : Point | MvPolynomial.eval z p = 0 ∧ MvPolynomial.eval z q = 0} := by
    intro z hz
    have h1 := hS z hz
    exact ⟨h1.1.2, by rw [ev_eq]; exact h1.2⟩
  refine Cov.finite r (h.1.subset hsub) ((Set.ncard_le_ncard hsub h.1).trans h.2) ?_
  intro z hz a
  exact unit_abs (hS z hz).1 a

lemma Cov.single {r : ℕ} {φ : ℝ → Point} (h : Chart r φ) : Cov r 1 (φ '' Ioo (0 : ℝ) 1) := by
  refine ⟨[φ], by simp, ?_, by simp⟩
  intro ψ hψ
  rw [List.mem_singleton] at hψ
  rw [hψ]
  exact h

noncomputable def idSeq : ℕ → ℝ → ℝ
  | 0 => fun t => t
  | 1 => fun _ => 1
  | _ + 2 => fun _ => 0

noncomputable def constSeq (c : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => c
  | _ + 1 => fun _ => 0

lemma idSeq_dseq : DSeq (Ioo (0 : ℝ) 1) idSeq := by
  intro k x _
  rcases k with _ | _ | k
  · exact hasDerivAt_id' x
  · exact hasDerivAt_const x (1 : ℝ)
  · exact hasDerivAt_const x (0 : ℝ)

lemma constSeq_dseq (c : ℝ) : DSeq (Ioo (0 : ℝ) 1) (constSeq c) := by
  intro k x _
  rcases k with _ | k
  · exact hasDerivAt_const x c
  · exact hasDerivAt_const x (0 : ℝ)

/-- A horizontal segment across the unit square. -/
lemma seg_cov (r : ℕ) (c : ℝ) (hc : |c| ≤ 1) :
    Cov r 3 {z : Point | (0 ≤ z 0 ∧ z 0 ≤ 1) ∧ z 1 = c} := by
  have bx : ∀ k ≤ r, ∀ t ∈ Ioo (0 : ℝ) 1, |idSeq k t| ≤ 1 := by
    intro k _ t ht
    rcases k with _ | _ | k
    · show |t| ≤ 1
      exact abs_le.mpr ⟨by linarith [ht.1], ht.2.le⟩
    · show |(1 : ℝ)| ≤ 1
      simp
    · show |(0 : ℝ)| ≤ 1
      simp
  have by' : ∀ k ≤ r, ∀ t ∈ Ioo (0 : ℝ) 1, |constSeq c k t| ≤ 1 := by
    intro k _ t _
    rcases k with _ | k
    · exact hc
    · show |(0 : ℝ)| ≤ 1
      simp
  have hch := chart_of_dseq idSeq_dseq (constSeq_dseq c) bx by'
  have h1 := Cov.single hch
  have h2 := Cov.point r (![0, c] : Point) (by
    intro a
    fin_cases a
    · simp
    · simpa using hc)
  have h3 := Cov.point r (![1, c] : Point) (by
    intro a
    fin_cases a
    · simp
    · simpa using hc)
  have e : {z : Point | (0 ≤ z 0 ∧ z 0 ≤ 1) ∧ z 1 = c} =
      (fun t : ℝ => (![idSeq 0 t, constSeq c 0 t] : Point)) '' Ioo (0 : ℝ) 1 ∪ {![0, c]}
        ∪ {![1, c]} := by
    ext z
    constructor
    · rintro ⟨⟨h0, h1⟩, h2⟩
      by_cases c0 : z 0 = 0
      · refine Or.inl (Or.inr ?_)
        show z = ![0, c]
        rw [pt_eta z, c0, h2]
      by_cases c1 : z 0 = 1
      · refine Or.inr ?_
        show z = ![1, c]
        rw [pt_eta z, c1, h2]
      refine Or.inl (Or.inl ⟨z 0, ⟨lt_of_le_of_ne h0 (Ne.symm c0), lt_of_le_of_ne h1 c1⟩, ?_⟩)
      show (![z 0, c] : Point) = z
      rw [← h2]
      exact (pt_eta z).symm
    · rintro ((⟨t, ht, rfl⟩ | h) | h)
      · show (0 ≤ t ∧ t ≤ 1) ∧ c = c
        exact ⟨⟨ht.1.le, ht.2.le⟩, rfl⟩
      · have h' : z = ![0, c] := h
        rw [h']
        show ((0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1) ∧ c = c
        exact ⟨⟨le_refl _, zero_le_one⟩, rfl⟩
      · have h' : z = ![1, c] := h
        rw [h']
        show ((0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1) ∧ c = c
        exact ⟨⟨zero_le_one, le_refl _⟩, rfl⟩
  rw [e]
  exact ((h1.union h2).union h3).mono (by norm_num)

/-- The part of an irreducible curve on a horizontal edge of the square. -/
lemma hedge_cov (d r : ℕ) (p : PlanePolynomial) (hp : Irreducible p) (hd : p.totalDegree ≤ d)
    (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Cov r (Bz d 1 + 3) {z : Point | z ∈ unitCurve p ∧ z 1 = c} := by
  have hdeg : (X 1 - C c : PlanePolynomial).totalDegree ≤ 1 := by
    refine (totalDegree_sub _ _).trans ?_
    rw [totalDegree_X, totalDegree_C]
    simp
  have hev : ∀ x y : ℝ, ev (X 1 - C c) x y = y - c := by
    intro x y
    simp [ev]
  by_cases hdiv : p ∣ (X 1 - C c)
  · obtain ⟨q, hq⟩ := hdiv
    have hne : (X 1 - C c : PlanePolynomial) ≠ 0 := by
      intro h
      have h2 := hev 0 (c + 1)
      rw [h] at h2
      norm_num [ev] at h2
    have hq0 : q ≠ 0 := by
      intro h
      rw [h, mul_zero] at hq
      exact hne hq
    have hpos := deg_pos_of_not_unit hp.ne_zero hp.not_isUnit
    have hdq : q.totalDegree = 0 := by
      have h := totalDegree_mul_of_isDomain hp.ne_zero hq0
      rw [← hq] at h
      omega
    have hqC := totalDegree_eq_zero_iff_eq_C.mp hdq
    have ha : coeff 0 q ≠ 0 := by
      intro h
      rw [h, map_zero] at hqC
      exact hq0 hqC
    have hzero : ∀ x y : ℝ, ev p x y = 0 ↔ y = c := by
      intro x y
      have h1 : ev (X 1 - C c) x y = ev p x y * coeff 0 q := by
        have h2 : ev q x y = coeff 0 q := by
          unfold ev
          rw [hqC, eval_C, coeff_C]
          simp
        rw [← h2]
        unfold ev
        rw [hq, map_mul]
      rw [hev] at h1
      constructor
      · intro h
        rw [h, zero_mul] at h1
        linarith
      · intro h
        rw [h, sub_self] at h1
        rw [h]
        rcases mul_eq_zero.mp h1.symm with h2 | h2
        · exact h2
        · exact absurd h2 ha
    have e : {z : Point | z ∈ unitCurve p ∧ z 1 = c} =
        {z : Point | (0 ≤ z 0 ∧ z 0 ≤ 1) ∧ z 1 = c} := by
      ext z
      constructor
      · rintro ⟨hz, h⟩
        exact ⟨((mem_unitCurve p z).mp hz).1, h⟩
      · rintro ⟨h0, h⟩
        refine ⟨(mem_unitCurve p z).mpr ⟨h0, ?_, (hzero _ _).mpr h⟩, h⟩
        rw [h]
        exact ⟨hc0, hc1⟩
    rw [e]
    exact (seg_cov r c (abs_le.mpr ⟨by linarith, hc1⟩)).mono (by omega)
  · refine (fin_cov d 1 r p (X 1 - C c) hp hdiv hd hdeg _ ?_).mono (by omega)
    rintro z ⟨hz, h1⟩
    refine ⟨hz, ?_⟩
    rw [hev, h1, sub_self]

/-- The part of an irreducible curve on a vertical edge of the square. -/
lemma vedge_cov (d r : ℕ) (p : PlanePolynomial) (hp : Irreducible p) (hd : p.totalDegree ≤ d)
    (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Cov r (Bz d 1 + 3) {z : Point | z ∈ unitCurve p ∧ z 0 = c} := by
  have h := (hedge_cov d r (swp p) (swp_irreducible hp) ((swp_deg p).trans hd) c hc0 hc1).swap
  have e : {z : Point | z ∈ unitCurve p ∧ z 0 = c} =
      swapPt '' {z : Point | z ∈ unitCurve (swp p) ∧ z 1 = c} := by
    ext z
    constructor
    · rintro ⟨hz, h0⟩
      exact ⟨swapPt z, ⟨(swap_mem p z).mpr hz, (swapPt_one z).trans h0⟩, swapPt_swapPt z⟩
    · rintro ⟨w, ⟨hw, h1⟩, rfl⟩
      refine ⟨(swap_mem p (swapPt w)).mp ?_, (swapPt_zero w).trans h1⟩
      rw [swapPt_swapPt]
      exact hw
  rw [e]
  exact h

/-- The singular points of an irreducible curve. -/
lemma sing_cov (d r : ℕ) (p : PlanePolynomial) (hp : Irreducible p) (hd : p.totalDegree ≤ d) :
    Cov r (Bz d d) {z : Point | z ∈ unitCurve p ∧ ev (pderiv 0 p) (z 0) (z 1) = 0 ∧
      ev (pderiv 1 p) (z 0) (z 1) = 0} := by
  have hex : ¬ p ∣ pderiv 0 p ∨ ¬ p ∣ pderiv 1 p := by
    by_contra h
    push_neg at h
    exact irreducible_not_dvd_pderiv hp h
  rcases hex with h0 | h1
  · refine fin_cov d d r p (pderiv 0 p) hp h0 hd ((totalDegree_pderiv_le 0 p).trans hd) _ ?_
    rintro z ⟨hz, ha, _⟩
    exact ⟨hz, ha⟩
  · refine fin_cov d d r p (pderiv 1 p) hp h1 hd ((totalDegree_pderiv_le 1 p).trans hd) _ ?_
    rintro z ⟨hz, _, hb⟩
    exact ⟨hz, hb⟩

/-- Irreducible curves. -/
lemma irr_cov (d r : ℕ) : ∃ M : ℕ, ∀ p : PlanePolynomial, Irreducible p → p.totalDegree ≤ d →
    Cov r M (unitCurve p) := by
  obtain ⟨MX, hMX⟩ := GX_cov d r
  refine ⟨(Bz d 1 + 3) + (Bz d 1 + 3) + (Bz d 1 + 3) + (Bz d 1 + 3) + MX + MX + Bz d d, ?_⟩
  intro p hp hd
  have hE1 := hedge_cov d r p hp hd 0 (le_refl _) zero_le_one
  have hE2 := hedge_cov d r p hp hd 1 zero_le_one (le_refl _)
  have hE3 := vedge_cov d r p hp hd 0 (le_refl _) zero_le_one
  have hE4 := vedge_cov d r p hp hd 1 zero_le_one (le_refl _)
  have hX := hMX p hp hd
  have hY := (hMX (swp p) (swp_irreducible hp) ((swp_deg p).trans hd)).swap
  have hS := sing_cov d r p hp hd
  have key : unitCurve p =
      {z : Point | z ∈ unitCurve p ∧ z 1 = 0} ∪ {z : Point | z ∈ unitCurve p ∧ z 1 = 1} ∪
      {z : Point | z ∈ unitCurve p ∧ z 0 = 0} ∪ {z : Point | z ∈ unitCurve p ∧ z 0 = 1} ∪
      GXJ p 0 1 ∪ swapPt '' GXJ (swp p) 0 1 ∪
      {z : Point | z ∈ unitCurve p ∧ ev (pderiv 0 p) (z 0) (z 1) = 0 ∧
        ev (pderiv 1 p) (z 0) (z 1) = 0} := by
    apply Set.Subset.antisymm
    · intro z hz
      obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, he⟩ := (mem_unitCurve p z).mp hz
      by_cases c1 : z 1 = 0
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hz, c1⟩)))))
      by_cases c2 : z 1 = 1
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hz, c2⟩)))))
      by_cases c3 : z 0 = 0
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hz, c3⟩))))
      by_cases c4 : z 0 = 1
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hz, c4⟩)))
      have hx : z 0 ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne a0 (Ne.symm c3), lt_of_le_of_ne a1 c4⟩
      have hy : z 1 ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne b0 (Ne.symm c1), lt_of_le_of_ne b1 c2⟩
      by_cases c5 : |ev (pderiv 0 p) (z 0) (z 1)| < 2 * |ev (pderiv 1 p) (z 0) (z 1)|
      · exact Or.inl (Or.inl (Or.inr ⟨he, hx, hy, c5⟩))
      by_cases c6 : |ev (pderiv 1 p) (z 0) (z 1)| < 2 * |ev (pderiv 0 p) (z 0) (z 1)|
      · refine Or.inl (Or.inr ⟨swapPt z, ?_, swapPt_swapPt z⟩)
        show ev (swp p) (swapPt z 0) (swapPt z 1) = 0 ∧ swapPt z 0 ∈ Ioo (0 : ℝ) 1 ∧
          swapPt z 1 ∈ Ioo (0 : ℝ) 1 ∧
          |ev (pderiv 0 (swp p)) (swapPt z 0) (swapPt z 1)| <
            2 * |ev (pderiv 1 (swp p)) (swapPt z 0) (swapPt z 1)|
        rw [pderiv_swp0, pderiv_swp1, ev_swp, ev_swp, ev_swp, swapPt_zero, swapPt_one]
        exact ⟨he, hy, hx, c6⟩
      · refine Or.inr ⟨hz, ?_, ?_⟩
        · have h1 := abs_nonneg (ev (pderiv 0 p) (z 0) (z 1))
          have h2 := abs_nonneg (ev (pderiv 1 p) (z 0) (z 1))
          exact abs_eq_zero.mp (by linarith)
        · have h1 := abs_nonneg (ev (pderiv 0 p) (z 0) (z 1))
          have h2 := abs_nonneg (ev (pderiv 1 p) (z 0) (z 1))
          exact abs_eq_zero.mp (by linarith)
    · intro z hz
      rcases hz with (((((h | h) | h) | h) | h) | h) | h
      · exact h.1
      · exact h.1
      · exact h.1
      · exact h.1
      · obtain ⟨he, hx, hy, _⟩ := h
        exact (mem_unitCurve p z).mpr ⟨⟨hx.1.le, hx.2.le⟩, ⟨hy.1.le, hy.2.le⟩, he⟩
      · obtain ⟨w, ⟨he, hx, hy, _⟩, rfl⟩ := h
        rw [ev_swp] at he
        rw [mem_unitCurve, swapPt_zero, swapPt_one]
        exact ⟨⟨hy.1.le, hy.2.le⟩, ⟨hx.1.le, hx.2.le⟩, he⟩
      · exact h.1
  rw [key]
  exact (((((hE1.union hE2).union hE3).union hE4).union hX).union hY).union hS

lemma unitCurve_mul (a b : PlanePolynomial) :
    unitCurve (a * b) = unitCurve a ∪ unitCurve b := by
  ext z
  constructor
  · rintro ⟨hs, h⟩
    have h' : MvPolynomial.eval z a * MvPolynomial.eval z b = 0 := by
      rw [← map_mul]
      exact h
    rcases mul_eq_zero.mp h' with h1 | h1
    · exact Or.inl ⟨hs, h1⟩
    · exact Or.inr ⟨hs, h1⟩
  · rintro (⟨hs, h⟩ | ⟨hs, h⟩)
    · refine ⟨hs, ?_⟩
      show MvPolynomial.eval z (a * b) = 0
      have h' : MvPolynomial.eval z a = 0 := h
      rw [map_mul, h', zero_mul]
    · refine ⟨hs, ?_⟩
      show MvPolynomial.eval z (a * b) = 0
      have h' : MvPolynomial.eval z b = 0 := h
      rw [map_mul, h', mul_zero]

/-- All nonzero polynomials of bounded degree. -/
lemma all_cov (d r : ℕ) : ∃ M : ℕ, ∀ p : PlanePolynomial, p ≠ 0 → p.totalDegree ≤ d →
    Cov r M (unitCurve p) := by
  obtain ⟨M0, hM0⟩ := irr_cov d r
  have main : ∀ n : ℕ, ∀ p : PlanePolynomial, p ≠ 0 → p.totalDegree = n → n ≤ d →
      Cov r (n * M0) (unitCurve p) := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih p hp0 hpn hnd
    by_cases hu : IsUnit p
    · obtain ⟨a, ha, hpa⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
      have he : unitCurve p = ∅ := by
        ext z
        simp only [mem_empty_iff_false, iff_false]
        rintro ⟨_, h⟩
        have h' : MvPolynomial.eval z p = 0 := h
        rw [hpa, eval_C] at h'
        exact ha.ne_zero h'
      rw [he]
      exact (Cov.empty r).mono (Nat.zero_le _)
    · have hpos := deg_pos_of_not_unit hp0 hu
      rcases irreducible_or_factor hu with hirr | ⟨a, b, ha, hb, hab⟩
      · refine (hM0 p hirr (hpn.trans_le hnd)).mono ?_
        calc M0 = 1 * M0 := (one_mul _).symm
          _ ≤ n * M0 := Nat.mul_le_mul_right _ (by omega)
      · rw [hab] at hp0 hpn
        have ha0 : a ≠ 0 := left_ne_zero_of_mul hp0
        have hb0 : b ≠ 0 := right_ne_zero_of_mul hp0
        have hdeg := totalDegree_mul_of_isDomain ha0 hb0
        have hpa := deg_pos_of_not_unit ha0 ha
        have hpb := deg_pos_of_not_unit hb0 hb
        have h1 := ih a.totalDegree (by omega) a ha0 rfl (by omega)
        have h2 := ih b.totalDegree (by omega) b hb0 rfl (by omega)
        rw [hab, unitCurve_mul]
        refine (h1.union h2).mono ?_
        rw [← Nat.add_mul]
        exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨d * M0, ?_⟩
  intro p hp0 hd
  exact (main p.totalDegree p hp0 rfl hd).mono (Nat.mul_le_mul_right _ hd)

theorem h1_proved : ∀ d r : ℕ, 0 < d →
    ∃ M : ℕ, ∀ p : PlanePolynomial, p ≠ 0 → p.totalDegree ≤ d →
      ∃ (m : ℕ) (φ : Fin m → ℝ → Point),
        m ≤ M ∧
        unitCurve p = (⋃ i, φ i '' Set.Ioo 0 1) ∧
        ∀ i : Fin m, (ContDiffOn ℝ r (φ i) (Set.Ioo 0 1)) ∧
          ∀ j ≤ r, ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ a : Fin 2,
            |iteratedDeriv j (fun u => φ i u a) t| ≤ 1 := by
  intro d r _
  obtain ⟨M, hM⟩ := all_cov d r
  exact ⟨M, fun p hp hd => (hM p hp hd).to_fin⟩

end OMA.YG

theorem OMA.solution : type_of% @OMA.S_mo_333673.main := by
  have h1 : OMA.R_mo_333673_R1.H1 := OMA.YG.h1_proved
  have h2 : OMA.R_mo_333673_R1.H2 := by
    intro d k _
    refine ⟨((d + k + 1) * max d k) ^ 2, ?_⟩
    intro p q hp hd _ hk hdiv
    exact OMA.Mo333673Intersection.intersection_bound d k p q hp hdiv hd.le hk
  exact ⟨h1, OMA.R_mo_333673_R1.conjunct2_det_bound,
    OMA.R_mo_333673_R1.conjunct3_bombieri_pila h1 h2⟩
