import OMAStatements.S_mo_327780

/-!
# Convergence of entropically regularised Wasserstein optimisation (MO 327780)

Proves `OMA.S_mo_327780.main` by compactness of the simplex and coupling polytopes together with
a uniform bound on the entropic penalty `-2 n^2 ≤ ∑_{i,j} π_{ij} (log π_{ij} - 1) ≤ 0` on
`[0, 1]^{n × n}`:
1. Nonpositivity of `ent` implies `Wreg p ε P Q ≤ W p P Q`, so `feasible p c Q ⊆ feasibleReg p ε c Q`,
   and taking the diagonal coupling shows `Q ∈ feasible p c Q`.
2. Compactness of coupling sets yields attainment of `W` and `Wreg`, and sequential compactness
   in `[0, 1]^{n × n}` shows both `feasible` and `feasibleReg` are compact, as well as the
   limit-feasibility property: if `ε_k → 0⁺`, `P_k ∈ feasibleReg p ε_k c Q`, and `P_k → P_*`,
   then `P_* ∈ feasible p c Q`.
3. Continuity of `f` on compact `feasibleReg p ε c Q` yields minimisers for every `ε > 0`, and
   every sequence `ε_k → 0⁺` has a convergent subsequence of minimisers landing in the optimal set
   of the unregularised problem, yielding value convergence, `infDist` convergence, and pointwise
   convergence when the unregularised minimiser is unique.
-/

namespace OMA.P_mo_327780

open Filter Set Topology OMA.S_mo_327780

def cubeVec (n : ℕ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1)

def cubeMat (n : ℕ) : Set (Fin n → Fin n → ℝ) :=
  Set.pi Set.univ (fun _ => cubeVec n)

lemma isCompact_cubeVec (n : ℕ) : IsCompact (cubeVec n) :=
  isCompact_univ_pi (fun _ => isCompact_Icc)

lemma isCompact_cubeMat (n : ℕ) : IsCompact (cubeMat n) :=
  isCompact_univ_pi (fun _ => isCompact_cubeVec n)

lemma mem_cubeVec_of_mem_simplex {n : ℕ} {P : Fin n → ℝ} (hP : P ∈ simplex n) :
    P ∈ cubeVec n := by
  intro i _
  refine ⟨hP.1 i, ?_⟩
  calc
    P i ≤ ∑ j, P j := Finset.single_le_sum (fun j _ => hP.1 j) (Finset.mem_univ i)
    _ = 1 := hP.2

lemma isCompact_simplex (n : ℕ) : IsCompact (simplex n) := by
  refine (isCompact_cubeVec n).of_isClosed_subset ?_ (fun _ => mem_cubeVec_of_mem_simplex)
  have h1 : IsClosed {P : Fin n → ℝ | ∀ i, 0 ≤ P i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))
  have h2 : IsClosed {P : Fin n → ℝ | ∑ i, P i = 1} :=
    isClosed_eq (continuous_finsetSum Finset.univ (fun i _ => continuous_apply i)) continuous_const
  exact h1.inter h2

lemma mem_cubeMat_of_mem_couplings {n : ℕ} {P Q : Fin n → ℝ}
    (hP : P ∈ simplex n) {π : Fin n → Fin n → ℝ} (hπ : π ∈ couplings P Q) :
    π ∈ cubeMat n := by
  intro i _ j _
  refine ⟨hπ.1 i j, ?_⟩
  calc
    π i j ≤ ∑ j', π i j' := Finset.single_le_sum (fun j' _ => hπ.1 i j') (Finset.mem_univ j)
    _ = P i := hπ.2.1 i
    _ ≤ 1 := (mem_cubeVec_of_mem_simplex hP i (Set.mem_univ i)).2

lemma isCompact_couplings {n : ℕ} {P Q : Fin n → ℝ}
    (hP : P ∈ simplex n) (_ : Q ∈ simplex n) : IsCompact (couplings P Q) := by
  refine (isCompact_cubeMat n).of_isClosed_subset ?_
    (fun _ hπ => mem_cubeMat_of_mem_couplings hP hπ)
  have h1 : IsClosed {π : Fin n → Fin n → ℝ | ∀ i j, 0 ≤ π i j} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le continuous_const ((continuous_apply j).comp (continuous_apply i))
  have h2 : IsClosed {π : Fin n → Fin n → ℝ | ∀ i, ∑ j, π i j = P i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq
      (continuous_finsetSum Finset.univ fun j _ => (continuous_apply j).comp (continuous_apply i))
      continuous_const
  have h3 : IsClosed {π : Fin n → Fin n → ℝ | ∀ j, ∑ i, π i j = Q j} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_eq
      (continuous_finsetSum Finset.univ fun i _ => (continuous_apply j).comp (continuous_apply i))
      continuous_const
  exact h1.inter (h2.inter h3)

lemma couplings_nonempty {n : ℕ} {P Q : Fin n → ℝ}
    (hP : P ∈ simplex n) (hQ : Q ∈ simplex n) : (couplings P Q).Nonempty := by
  refine ⟨fun i j => P i * Q j, fun i j => mul_nonneg (hP.1 i) (hQ.1 j), ?_, ?_⟩
  · intro i
    rw [← Finset.mul_sum, hQ.2, mul_one]
  · intro j
    rw [← Finset.sum_mul, hP.2, one_mul]

noncomputable def obj {n : ℕ} (p : ℝ) (π : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, cost p i j * π i j

noncomputable def ent {n : ℕ} (π : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, π i j * (Real.log (π i j) - 1)

noncomputable def objReg {n : ℕ} (p ε : ℝ) (π : Fin n → Fin n → ℝ) : ℝ :=
  obj p π + ε * ent π

lemma continuous_obj {n : ℕ} (p : ℝ) : Continuous (obj (n := n) p) := by
  unfold obj
  fun_prop

lemma continuous_ent {n : ℕ} : Continuous (ent (n := n)) := by
  unfold ent
  refine continuous_finsetSum Finset.univ fun i _ =>
    continuous_finsetSum Finset.univ fun j _ => ?_
  have hterm : (fun π : Fin n → Fin n → ℝ => π i j * (Real.log (π i j) - 1)) =
      (fun π : Fin n → Fin n → ℝ => π i j * Real.log (π i j) - π i j) := by
    ext π
    ring
  rw [hterm]
  exact (Real.continuous_mul_log.comp ((continuous_apply j).comp (continuous_apply i))).sub
    ((continuous_apply j).comp (continuous_apply i))

lemma continuous_objReg {n : ℕ} (p ε : ℝ) : Continuous (objReg (n := n) p ε) :=
  (continuous_obj p).add (continuous_const.mul continuous_ent)

lemma mul_log_sub_one_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    -2 ≤ x * (Real.log x - 1) ∧ x * (Real.log x - 1) ≤ 0 := by
  rcases eq_or_lt_of_le hx0 with rfl | hxpos
  · norm_num
  · have hlog_le : Real.log x ≤ 0 := Real.log_nonpos hx0 hx1
    have hupper : x * (Real.log x - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hx0 (by linarith)
    have hinv : Real.log x⁻¹ ≤ x⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hxpos)
    rw [Real.log_inv] at hinv
    have hmul : x * (-Real.log x) ≤ x * (x⁻¹ - 1) := mul_le_mul_of_nonneg_left hinv hx0
    have hmul' : -(x * Real.log x) ≤ 1 - x := by
      calc
        -(x * Real.log x) = x * (-Real.log x) := by ring
        _ ≤ x * (x⁻¹ - 1) := hmul
        _ = 1 - x := by rw [mul_sub, mul_inv_cancel₀ hxpos.ne', mul_one]
    have hlower : -2 ≤ x * (Real.log x - 1) := by linarith
    exact ⟨hlower, hupper⟩

lemma ent_bounds {n : ℕ} {π : Fin n → Fin n → ℝ} (hπ : π ∈ cubeMat n) :
    -(2 * (n : ℝ) ^ 2) ≤ ent π ∧ ent π ≤ 0 := by
  have hterm : ∀ i j, -(2 : ℝ) ≤ π i j * (Real.log (π i j) - 1) ∧
      π i j * (Real.log (π i j) - 1) ≤ 0 := by
    intro i j
    have hij := hπ i (Set.mem_univ i) j (Set.mem_univ j)
    exact mul_log_sub_one_bounds hij.1 hij.2
  constructor
  · have hsum : ∑ _i : Fin n, ∑ _j : Fin n, -(2 : ℝ) ≤ ent π :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hterm i j).1
    have hconst : ∑ _i : Fin n, ∑ _j : Fin n, -(2 : ℝ) = -(2 * (n : ℝ) ^ 2) := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    linarith
  · exact Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => (hterm i j).2

lemma W_eq_obj_attained {n : ℕ} {p : ℝ} {P Q : Fin n → ℝ}
    (hP : P ∈ simplex n) (hQ : Q ∈ simplex n) :
    ∃ π ∈ couplings P Q, obj p π = W p P Q := by
  have hcomp := isCompact_couplings hP hQ
  obtain ⟨π, hπmem, hπmin⟩ := hcomp.exists_isMinOn (couplings_nonempty hP hQ)
    (continuous_obj p).continuousOn
  refine ⟨π, hπmem, ?_⟩
  have hW : W p P Q = sInf (obj p '' couplings P Q) := rfl
  rw [hW]
  refine le_antisymm ?_ ?_
  · refine le_csInf ((couplings_nonempty hP hQ).image _) ?_
    rintro _ ⟨π', hπ', rfl⟩
    exact hπmin hπ'
  · exact csInf_le (hcomp.image (continuous_obj p)).bddBelow ⟨π, hπmem, rfl⟩

lemma objReg_eq_formula {n : ℕ} (p ε : ℝ) (π : Fin n → Fin n → ℝ) :
    objReg p ε π = ∑ i, ∑ j, (cost p i j * π i j + ε * (π i j * (Real.log (π i j) - 1))) := by
  unfold objReg obj ent
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]

lemma Wreg_eq_objReg_attained {n : ℕ} {p ε : ℝ} {P Q : Fin n → ℝ}
    (hP : P ∈ simplex n) (hQ : Q ∈ simplex n) :
    ∃ π ∈ couplings P Q, objReg p ε π = Wreg p ε P Q := by
  have hcomp := isCompact_couplings hP hQ
  obtain ⟨π, hπmem, hπmin⟩ := hcomp.exists_isMinOn (couplings_nonempty hP hQ)
    (continuous_objReg p ε).continuousOn
  refine ⟨π, hπmem, ?_⟩
  have hW : Wreg p ε P Q = sInf (objReg p ε '' couplings P Q) := by
    unfold Wreg
    congr 1
    ext _
    simp [objReg_eq_formula]
  rw [hW]
  refine le_antisymm ?_ ?_
  · refine le_csInf ((couplings_nonempty hP hQ).image _) ?_
    rintro _ ⟨π', hπ', rfl⟩
    exact hπmin hπ'
  · exact csInf_le (hcomp.image (continuous_objReg p ε)).bddBelow ⟨π, hπmem, rfl⟩

lemma Wreg_le_W {n : ℕ} {p ε : ℝ} {P Q : Fin n → ℝ}
    (hε : 0 ≤ ε) (hP : P ∈ simplex n) (hQ : Q ∈ simplex n) :
    Wreg p ε P Q ≤ W p P Q := by
  obtain ⟨π, hπmem, hπW⟩ := W_eq_obj_attained (p := p) hP hQ
  have hbound : objReg p ε π ≤ obj p π := by
    have hent := (ent_bounds (mem_cubeMat_of_mem_couplings hP hπmem)).2
    unfold objReg
    linarith [mul_nonpos_of_nonneg_of_nonpos hε hent]
  have hWreg : Wreg p ε P Q ≤ objReg p ε π := by
    have hcomp := isCompact_couplings hP hQ
    have hW : Wreg p ε P Q = sInf (objReg p ε '' couplings P Q) := by
      unfold Wreg
      congr 1
      ext _
      simp [objReg_eq_formula]
    rw [hW]
    exact csInf_le (hcomp.image (continuous_objReg p ε)).bddBelow ⟨π, hπmem, rfl⟩
  linarith

lemma feasible_subset_feasibleReg {n : ℕ} {p ε c : ℝ} {Q : Fin n → ℝ}
    (hε : 0 ≤ ε) (hQ : Q ∈ simplex n) :
    feasible p c Q ⊆ feasibleReg p ε c Q := by
  intro P hP
  exact ⟨hP.1, (Wreg_le_W hε hP.1 hQ).trans hP.2⟩

lemma self_mem_feasible {n : ℕ} {p c : ℝ} {Q : Fin n → ℝ}
    (hp : 1 ≤ p) (hc : 0 < c) (hQ : Q ∈ simplex n) :
    Q ∈ feasible p c Q := by
  refine ⟨hQ, ?_⟩
  let π0 : Fin n → Fin n → ℝ := fun i j => if i = j then Q i else 0
  have hπ0 : π0 ∈ couplings Q Q := by
    refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
    · dsimp [π0]
      split_ifs
      · exact hQ.1 i
      · exact le_rfl
    · simp [π0]
    · simp [π0]
  have hobj0 : obj p π0 = 0 := by
    unfold obj
    refine Finset.sum_eq_zero fun i _ => ?_
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      have hcost : cost p i i = 0 := by
        unfold cost
        simp [Real.zero_rpow (by linarith : p ≠ 0)]
      simp [π0, hcost]
    · simp [π0, hij]
  have hW : W p Q Q ≤ obj p π0 := by
    have hcomp := isCompact_couplings hQ hQ
    exact csInf_le (hcomp.image (continuous_obj p)).bddBelow ⟨π0, hπ0, rfl⟩
  linarith

lemma mem_couplings_of_tendsto {n : ℕ} {Q : Fin n → ℝ}
    {Pseq : ℕ → Fin n → ℝ} {πseq : ℕ → Fin n → Fin n → ℝ}
    {Pstar : Fin n → ℝ} {πstar : Fin n → Fin n → ℝ}
    (hmem : ∀ k, πseq k ∈ couplings (Pseq k) Q)
    (hP : Tendsto Pseq atTop (𝓝 Pstar))
    (hπ : Tendsto πseq atTop (𝓝 πstar)) :
    πstar ∈ couplings Pstar Q := by
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · have hlim : Tendsto (fun k => πseq k i j) atTop (𝓝 (πstar i j)) :=
      (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hπ) i)) j
    exact ge_of_tendsto hlim (Eventually.of_forall fun k => (hmem k).1 i j)
  · have hlim : Tendsto (fun k => ∑ j, πseq k i j) atTop (𝓝 (∑ j, πstar i j)) :=
      tendsto_finsetSum Finset.univ fun j _ =>
        (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hπ) i)) j
    have hlim' : Tendsto (fun k => Pseq k i) atTop (𝓝 (∑ j, πstar i j)) := by
      refine hlim.congr' (Eventually.of_forall fun k => ?_)
      exact (hmem k).2.1 i
    exact (tendsto_nhds_unique (tendsto_pi_nhds.mp hP i) hlim').symm
  · have hlim : Tendsto (fun k => ∑ i, πseq k i j) atTop (𝓝 (∑ i, πstar i j)) :=
      tendsto_finsetSum Finset.univ fun i _ =>
        (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hπ) i)) j
    have hconst : (fun k => ∑ i, πseq k i j) = fun _ => Q j := by
      ext k
      exact (hmem k).2.2 j
    rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds

lemma exists_limit_coupling {n : ℕ} {Q : Fin n → ℝ}
    {Pseq : ℕ → Fin n → ℝ} {πseq : ℕ → Fin n → Fin n → ℝ} {Pstar : Fin n → ℝ}
    (hPsimp : ∀ k, Pseq k ∈ simplex n) (hπmem : ∀ k, πseq k ∈ couplings (Pseq k) Q)
    (hPtend : Tendsto Pseq atTop (𝓝 Pstar)) :
    ∃ (πstar : Fin n → Fin n → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧ πstar ∈ couplings Pstar Q ∧ Tendsto (πseq ∘ φ) atTop (𝓝 πstar) := by
  have hπcube : ∀ k, πseq k ∈ cubeMat n := fun k =>
    mem_cubeMat_of_mem_couplings (hPsimp k) (hπmem k)
  obtain ⟨πstar, _, φ, hφmono, hπtend⟩ := (isCompact_cubeMat n).tendsto_subseq hπcube
  exact ⟨πstar, φ, hφmono, mem_couplings_of_tendsto (fun k => hπmem (φ k))
    (hPtend.comp hφmono.tendsto_atTop) hπtend, hπtend⟩

lemma feasible_limit_of_feasibleReg {n : ℕ} {p c : ℝ} {Q : Fin n → ℝ}
    (hQ : Q ∈ simplex n) {εseq : ℕ → ℝ} {Pseq : ℕ → Fin n → ℝ} {Pstar : Fin n → ℝ}
    (hεpos : ∀ k, 0 < εseq k) (hε0 : Tendsto εseq atTop (𝓝 0))
    (hPmem : ∀ k, Pseq k ∈ feasibleReg p (εseq k) c Q)
    (hPtend : Tendsto Pseq atTop (𝓝 Pstar)) :
    Pstar ∈ feasible p c Q := by
  have hPstar_simp : Pstar ∈ simplex n :=
    (isCompact_simplex n).isClosed.mem_of_tendsto hPtend (Eventually.of_forall fun k => (hPmem k).1)
  choose πseq hπmem hπval using fun k =>
    Wreg_eq_objReg_attained (p := p) (ε := εseq k) (hPmem k).1 hQ
  obtain ⟨πstar, φ, hφmono, hπstar_coup, hπtend⟩ :=
    exists_limit_coupling (fun k => (hPmem k).1) hπmem hPtend
  have hobj_bound : ∀ k, obj p (πseq (φ k)) ≤ c + εseq (φ k) * (2 * (n : ℝ) ^ 2) := by
    intro k
    have hw : objReg p (εseq (φ k)) (πseq (φ k)) ≤ c := by
      rw [hπval (φ k)]
      exact (hPmem (φ k)).2
    have hent := (ent_bounds (mem_cubeMat_of_mem_couplings (hPmem (φ k)).1 (hπmem (φ k)))).1
    have hε := (hεpos (φ k)).le
    have hmul : -(εseq (φ k) * (2 * (n : ℝ) ^ 2)) ≤ εseq (φ k) * ent (πseq (φ k)) := by
      calc
        -(εseq (φ k) * (2 * (n : ℝ) ^ 2)) = εseq (φ k) * (-(2 * (n : ℝ) ^ 2)) := by ring
        _ ≤ εseq (φ k) * ent (πseq (φ k)) := mul_le_mul_of_nonneg_left hent hε
    unfold objReg at hw
    linarith
  have hlim_obj : Tendsto (fun k => obj p (πseq (φ k))) atTop (𝓝 (obj p πstar)) :=
    (continuous_obj p).continuousAt.tendsto.comp hπtend
  have hlim_rhs : Tendsto (fun k => c + εseq (φ k) * (2 * (n : ℝ) ^ 2)) atTop (𝓝 c) := by
    have h := (tendsto_const_nhds (x := c)).add
      ((hε0.comp hφmono.tendsto_atTop).mul_const (2 * (n : ℝ) ^ 2))
    simpa using h
  have hobj_le : obj p πstar ≤ c := le_of_tendsto_of_tendsto' hlim_obj hlim_rhs hobj_bound
  refine ⟨hPstar_simp, ?_⟩
  have hcomp := isCompact_couplings hPstar_simp hQ
  exact (csInf_le (hcomp.image (continuous_obj p)).bddBelow ⟨πstar, hπstar_coup, rfl⟩).trans hobj_le

lemma isCompact_feasibleReg {n : ℕ} {p ε c : ℝ} {Q : Fin n → ℝ}
    (hQ : Q ∈ simplex n) : IsCompact (feasibleReg p ε c Q) := by
  refine (isCompact_simplex n).of_isClosed_subset ?_ (fun _ h => h.1)
  refine IsSeqClosed.isClosed fun Pseq Pstar hPmem hPtend => ?_
  have hPstar_simp : Pstar ∈ simplex n :=
    (isCompact_simplex n).isClosed.mem_of_tendsto hPtend (Eventually.of_forall fun k => (hPmem k).1)
  choose πseq hπmem hπval using fun k =>
    Wreg_eq_objReg_attained (p := p) (ε := ε) (hPmem k).1 hQ
  obtain ⟨πstar, φ, _, hπstar_coup, hπtend⟩ :=
    exists_limit_coupling (fun k => (hPmem k).1) hπmem hPtend
  have hlim_obj : Tendsto (fun k => objReg p ε (πseq (φ k))) atTop (𝓝 (objReg p ε πstar)) :=
    (continuous_objReg p ε).continuousAt.tendsto.comp hπtend
  have hobj_le : objReg p ε πstar ≤ c := by
    refine le_of_tendsto hlim_obj (Eventually.of_forall fun k => ?_)
    rw [hπval (φ k)]
    exact (hPmem (φ k)).2
  refine ⟨hPstar_simp, ?_⟩
  have hcomp := isCompact_couplings hPstar_simp hQ
  have hW : Wreg p ε Pstar Q = sInf (objReg p ε '' couplings Pstar Q) := by
    unfold Wreg
    congr 1
    ext _
    simp [objReg_eq_formula]
  rw [hW]
  exact (csInf_le (hcomp.image (continuous_objReg p ε)).bddBelow ⟨πstar, hπstar_coup, rfl⟩).trans
    hobj_le

lemma isCompact_feasible {n : ℕ} {p c : ℝ} {Q : Fin n → ℝ}
    (hQ : Q ∈ simplex n) : IsCompact (feasible p c Q) := by
  refine (isCompact_simplex n).of_isClosed_subset ?_ (fun _ h => h.1)
  refine IsSeqClosed.isClosed fun Pseq Pstar hPmem hPtend => ?_
  have hPstar_simp : Pstar ∈ simplex n :=
    (isCompact_simplex n).isClosed.mem_of_tendsto hPtend (Eventually.of_forall fun k => (hPmem k).1)
  choose πseq hπmem hπval using fun k =>
    W_eq_obj_attained (p := p) (hPmem k).1 hQ
  obtain ⟨πstar, φ, _, hπstar_coup, hπtend⟩ :=
    exists_limit_coupling (fun k => (hPmem k).1) hπmem hPtend
  have hlim_obj : Tendsto (fun k => obj p (πseq (φ k))) atTop (𝓝 (obj p πstar)) :=
    (continuous_obj p).continuousAt.tendsto.comp hπtend
  have hobj_le : obj p πstar ≤ c := by
    refine le_of_tendsto hlim_obj (Eventually.of_forall fun k => ?_)
    rw [hπval (φ k)]
    exact (hPmem (φ k)).2
  refine ⟨hPstar_simp, ?_⟩
  have hcomp := isCompact_couplings hPstar_simp hQ
  exact (csInf_le (hcomp.image (continuous_obj p)).bddBelow ⟨πstar, hπstar_coup, rfl⟩).trans hobj_le

lemma sInf_image_eq_of_isMinOn {α : Type*} {s : Set α} {f : α → ℝ} {x : α}
    (hx : x ∈ s) (hmin : IsMinOn f s x) : sInf (f '' s) = f x := by
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨f x, ?_⟩ ⟨x, hx, rfl⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hmin hy
  · refine le_csInf ⟨f x, x, hx, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hmin hy

lemma subseq_extract (P : ℕ → Prop) (hfreq : ∃ᶠ k in atTop, P k) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j, P (φ j) := by
  rw [frequently_atTop] at hfreq
  choose next hnext_ge hnext_P using hfreq
  let φ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev => next (prev + 1))
  have hmono : StrictMono φ := strictMono_nat_of_lt_succ fun j =>
    lt_of_lt_of_le (Nat.lt_succ_self (φ j)) (hnext_ge (φ j + 1))
  have hP : ∀ j, P (φ j) := by
    intro j
    cases j with
    | zero => exact hnext_P 0
    | succ j => exact hnext_P (φ j + 1)
  exact ⟨φ, hmono, hP⟩

end OMA.P_mo_327780

open Filter Topology OMA.S_mo_327780 OMA.P_mo_327780 in
theorem OMA.solution : type_of% @OMA.S_mo_327780.main := by
  intro n hn p hp c hc Q hQ f _hfconv hfcont
  have hQfeas : Q ∈ feasible p c Q := self_mem_feasible hp hc hQ
  have hcomp_feas : IsCompact (feasible p c Q) := isCompact_feasible hQ
  have hcont_feas : ContinuousOn f (feasible p c Q) :=
    hfcont.mono (fun _ h => h.1)
  obtain ⟨P0, hP0mem, hP0min⟩ := hcomp_feas.exists_isMinOn ⟨Q, hQfeas⟩ hcont_feas
  have hvstar : sInf (f '' feasible p c Q) = f P0 := sInf_image_eq_of_isMinOn hP0mem hP0min
  have hpart1 : ∀ ε : ℝ, 0 < ε → ∃ P ∈ feasibleReg p ε c Q, IsMinOn f (feasibleReg p ε c Q) P := by
    intro ε hε
    have hcomp_reg : IsCompact (feasibleReg p ε c Q) := isCompact_feasibleReg hQ
    have hne_reg : (feasibleReg p ε c Q).Nonempty :=
      ⟨Q, feasible_subset_feasibleReg hε.le hQ hQfeas⟩
    exact hcomp_reg.exists_isMinOn hne_reg (hfcont.mono (fun _ h => h.1))
  have hval_le : ∀ ε : ℝ, 0 < ε → sInf (f '' feasibleReg p ε c Q) ≤ f P0 := by
    intro ε hε
    obtain ⟨Pε, hPεmem, hPεmin⟩ := hpart1 ε hε
    rw [sInf_image_eq_of_isMinOn hPεmem hPεmin]
    exact hPεmin (feasible_subset_feasibleReg hε.le hQ hP0mem)
  refine ⟨hpart1, ?_, ?_⟩
  · rw [hvstar]
    refine tendsto_iff_seq_tendsto.mpr fun εseq hεseq => ?_
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hεseq.eventually eventually_mem_nhdsWithin)
    let ε' : ℕ → ℝ := fun k => εseq (k + K)
    have hε'pos : ∀ k, 0 < ε' k := fun k => hK (k + K) (Nat.le_add_left K k)
    have hε'0 : Tendsto ε' atTop (𝓝 0) :=
      (tendsto_nhds_of_tendsto_nhdsWithin hεseq).comp (tendsto_add_atTop_nat K)
    rw [← tendsto_add_atTop_iff_nat K]
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨δ, hδpos, hfreq⟩ := hnot
    have hfreq' : ∃ᶠ k in atTop, δ ≤ f P0 - sInf (f '' feasibleReg p (ε' k) c Q) := by
      rw [frequently_atTop]
      intro N
      obtain ⟨k, hkN, hkdist⟩ := hfreq N
      refine ⟨k, hkN, ?_⟩
      have hle := hval_le (ε' k) (hε'pos k)
      change δ ≤ |sInf (f '' feasibleReg p (ε' k) c Q) - f P0| at hkdist
      rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at hkdist
      exact hkdist
    obtain ⟨φ, hφmono, hφbad⟩ := subseq_extract _ hfreq'
    choose Pseq hPmem hPmin using fun j => hpart1 (ε' (φ j)) (hε'pos (φ j))
    have hPsimp : ∀ j, Pseq j ∈ simplex n := fun j => (hPmem j).1
    obtain ⟨Pstar, hPstarsimp, ψ, hψmono, hPtend⟩ := (isCompact_simplex n).tendsto_subseq hPsimp
    have hPstar_feas : Pstar ∈ feasible p c Q :=
      feasible_limit_of_feasibleReg hQ (fun j => hε'pos (φ (ψ j)))
        ((hε'0.comp hφmono.tendsto_atTop).comp hψmono.tendsto_atTop)
        (fun j => hPmem (ψ j)) hPtend
    have hf_lim : Tendsto (fun j => f (Pseq (ψ j))) atTop (𝓝 (f Pstar)) :=
      (hfcont.continuousWithinAt hPstarsimp).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hPtend, Eventually.of_forall fun j => hPsimp (ψ j)⟩)
    have hbad_le : ∀ j, f (Pseq (ψ j)) ≤ f P0 - δ := by
      intro j
      have heq := sInf_image_eq_of_isMinOn (hPmem (ψ j)) (hPmin (ψ j))
      have hb := hφbad (ψ j)
      linarith
    have hle_lim : f Pstar ≤ f P0 - δ := le_of_tendsto hf_lim (Eventually.of_forall hbad_le)
    have hge_min : f P0 ≤ f Pstar := hP0min hPstar_feas
    linarith
  · intro Pε hPε
    let Mstar : Set (Fin n → ℝ) := {P | P ∈ feasible p c Q ∧ IsMinOn f (feasible p c Q) P}
    have hinf_tendsto : Tendsto (fun ε => Metric.infDist (Pε ε) Mstar) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_iff_seq_tendsto.mpr fun εseq hεseq => ?_
      obtain ⟨K, hK⟩ := eventually_atTop.mp (hεseq.eventually eventually_mem_nhdsWithin)
      let ε' : ℕ → ℝ := fun k => εseq (k + K)
      have hε'pos : ∀ k, 0 < ε' k := fun k => hK (k + K) (Nat.le_add_left K k)
      have hε'0 : Tendsto ε' atTop (𝓝 0) :=
        (tendsto_nhds_of_tendsto_nhdsWithin hεseq).comp (tendsto_add_atTop_nat K)
      rw [← tendsto_add_atTop_iff_nat K]
      by_contra hnot
      rw [Metric.tendsto_atTop] at hnot
      push Not at hnot
      obtain ⟨δ, hδpos, hfreq⟩ := hnot
      have hfreq' : ∃ᶠ k in atTop, δ ≤ Metric.infDist (Pε (ε' k)) Mstar := by
        rw [frequently_atTop]
        intro N
        obtain ⟨k, hkN, hkdist⟩ := hfreq N
        refine ⟨k, hkN, ?_⟩
        change δ ≤ dist (Metric.infDist (Pε (ε' k)) Mstar) 0 at hkdist
        rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hkdist
        exact hkdist
      obtain ⟨φ, hφmono, hφbad⟩ := subseq_extract _ hfreq'
      have hPsimp : ∀ j, Pε (ε' (φ j)) ∈ simplex n := fun j =>
        (hPε (ε' (φ j)) (hε'pos (φ j))).1.1
      obtain ⟨Pstar, hPstarsimp, ψ, hψmono, hPtend⟩ := (isCompact_simplex n).tendsto_subseq hPsimp
      have hPstar_feas : Pstar ∈ feasible p c Q :=
        feasible_limit_of_feasibleReg hQ (fun j => hε'pos (φ (ψ j)))
          ((hε'0.comp hφmono.tendsto_atTop).comp hψmono.tendsto_atTop)
          (fun j => (hPε (ε' (φ (ψ j))) (hε'pos (φ (ψ j)))).1) hPtend
      have hf_lim : Tendsto (fun j => f (Pε (ε' (φ (ψ j))))) atTop (𝓝 (f Pstar)) :=
        (hfcont.continuousWithinAt hPstarsimp).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨hPtend, Eventually.of_forall fun j => hPsimp (ψ j)⟩)
      have hf_le : ∀ j, f (Pε (ε' (φ (ψ j)))) ≤ f P0 := by
        intro j
        exact (hPε (ε' (φ (ψ j))) (hε'pos (φ (ψ j)))).2
          (feasible_subset_feasibleReg (hε'pos (φ (ψ j))).le hQ hP0mem)
      have hfstar_le : f Pstar ≤ f P0 := le_of_tendsto hf_lim (Eventually.of_forall hf_le)
      have hPstar_min : IsMinOn f (feasible p c Q) Pstar := by
        intro P hP
        exact hfstar_le.trans (hP0min hP)
      have hPstar_M : Pstar ∈ Mstar := ⟨hPstar_feas, hPstar_min⟩
      have hdist_lim : Tendsto (fun j => Metric.infDist (Pε (ε' (φ (ψ j)))) Mstar)
          atTop (𝓝 (Metric.infDist Pstar Mstar)) :=
        (Metric.continuous_infDist_pt (s := Mstar)).continuousAt.tendsto.comp hPtend
      rw [Metric.infDist_zero_of_mem hPstar_M] at hdist_lim
      have hlim_ge : δ ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds hdist_lim
        (fun j => hφbad (ψ j))
      linarith
    refine ⟨hinf_tendsto, ?_⟩
    intro Pstar huniq
    have hdist_tendsto : Tendsto (fun ε => dist (Pε ε) Pstar) (𝓝[>] 0) (𝓝 0) := by
      refine hinf_tendsto.congr' (Eventually.of_forall fun ε => ?_)
      simp [Mstar, huniq, Metric.infDist_singleton]
    exact tendsto_iff_dist_tendsto_zero.mpr hdist_tendsto
