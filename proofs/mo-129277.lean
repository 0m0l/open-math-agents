import OMAStatements.S_mo_129277

/-
Crux: For every n : ℕ, A : Matrix (Fin n) (Fin n) ℝ with A.PosDef,
b x0 : Fin n → ℝ, and k : ℕ, let (x,r,p) = cgState A b x0 k and let
K j = krylov A (b - A *ᵥ x0) j for each j : ℕ. Then
  x - x0 ∈ K k ∧ r = b - A *ᵥ x ∧
  (∀ u : Fin n → ℝ, u ∈ K k → r ⬝ᵥ u = 0) ∧
  (r ≠ 0 → (K (k+1) = K k ⊔ ℝ ∙ p) ∧ p - r ∈ K k ∧
    ∀ u : Fin n → ℝ, u ∈ K k → (A *ᵥ p) ⬝ᵥ u = 0).
-/

open Matrix OMA.S_mo_129277

namespace OMA

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}

private theorem cg_krylov_power (v : Fin n → ℝ) {j k : ℕ} (h : j < k) :
    (fun w : Fin n → ℝ => A *ᵥ w)^[j] v ∈ krylov A v k :=
  Submodule.subset_span ⟨j, h, rfl⟩

private theorem cg_krylov_zero (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    krylov A v 0 = ⊥ := by
  simp [krylov]

private theorem cg_krylov_mono (v : Fin n → ℝ) (k : ℕ) :
    krylov A v k ≤ krylov A v (k + 1) := by
  apply Submodule.span_mono
  rintro _ ⟨j, hj, rfl⟩
  exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩

private theorem cg_krylov_head (v : Fin n → ℝ) (k : ℕ) :
    v ∈ krylov A v (k + 1) :=
  cg_krylov_power (A := A) v (j := 0) (Nat.zero_lt_succ k)

private theorem cg_krylov_succ (v : Fin n → ℝ) (k : ℕ) :
    krylov A v (k + 1) = (ℝ ∙ v) ⊔ (krylov A v k).map A.mulVecLin := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    change j < k + 1 at hj
    cases j with
    | zero =>
      exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self v)
    | succ j =>
      change (fun w : Fin n → ℝ => A *ᵥ w)^[j.succ] v ∈ _
      rw [Function.iterate_succ_apply']
      exact Submodule.mem_sup_right
        ⟨_, cg_krylov_power v (Nat.lt_of_succ_lt_succ hj), rfl⟩
  · apply sup_le
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (cg_krylov_head v k)
    · rw [Submodule.map_le_iff_le_comap]
      apply Submodule.span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      change j < k at hj
      change A *ᵥ ((fun w : Fin n → ℝ => A *ᵥ w)^[j] v) ∈ krylov A v (k + 1)
      simpa only [Function.iterate_succ_apply'] using
        (cg_krylov_power (A := A) v (Nat.succ_lt_succ hj))

private theorem cg_krylov_mulVec {v u : Fin n → ℝ} {k : ℕ}
    (hu : u ∈ krylov A v k) : A *ᵥ u ∈ krylov A v (k + 1) := by
  rw [cg_krylov_succ]
  exact Submodule.mem_sup_right ⟨u, hu, rfl⟩

private theorem cg_dot_symm (hA : A.PosDef) (u v : Fin n → ℝ) :
    u ⬝ᵥ (A *ᵥ v) = (A *ᵥ u) ⬝ᵥ v := by
  have hs : Aᵀ = A := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  rw [dotProduct_mulVec, ← hs, vecMul_transpose, hs]

private theorem cg_mem_sup {K : Submodule ℝ (Fin n → ℝ)} {p v : Fin n → ℝ}
    (hv : v ∈ K ⊔ ℝ ∙ p) : ∃ u ∈ K, ∃ c : ℝ, v = u + c • p := by
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  exact ⟨u, hu, c, rfl⟩

private theorem cg_dot_sup {K : Submodule ℝ (Fin n → ℝ)} {p r : Fin n → ℝ}
    (hK : ∀ u ∈ K, r ⬝ᵥ u = 0) (hp : r ⬝ᵥ p = 0) :
    ∀ u ∈ K ⊔ ℝ ∙ p, r ⬝ᵥ u = 0 := by
  intro u hu
  obtain ⟨v, hv, c, rfl⟩ := cg_mem_sup hu
  simp [dotProduct_add, dotProduct_smul, hK v hv, hp]

private structure CGInvariant (A : Matrix (Fin n) (Fin n) ℝ) (b x0 : Fin n → ℝ)
    (k : ℕ) (s : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) : Prop where
  iterate_mem : s.1 - x0 ∈ krylov A (b - A *ᵥ x0) k
  residual_eq : s.2.1 = b - A *ᵥ s.1
  residual_orthogonal : ∀ u ∈ krylov A (b - A *ᵥ x0) k, s.2.1 ⬝ᵥ u = 0
  active : s.2.1 ≠ 0 →
    krylov A (b - A *ᵥ x0) (k + 1) =
      krylov A (b - A *ᵥ x0) k ⊔ ℝ ∙ s.2.2 ∧
    s.2.2 - s.2.1 ∈ krylov A (b - A *ᵥ x0) k ∧
    ∀ u ∈ krylov A (b - A *ᵥ x0) k, (A *ᵥ s.2.2) ⬝ᵥ u = 0

private theorem cg_invariant_step (hA : A.PosDef) (b x0 : Fin n → ℝ) (k : ℕ)
    (s : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ))
    (hs : CGInvariant A b x0 k s) :
    CGInvariant A b x0 (k + 1) (cgStep A s) := by
  obtain ⟨x, r, p⟩ := s
  let v := b - A *ᵥ x0
  let K := krylov A v k
  let L := krylov A v (k + 1)
  let α := (r ⬝ᵥ r) / (p ⬝ᵥ (A *ᵥ p))
  let r' := r - α • (A *ᵥ p)
  let β := (r' ⬝ᵥ r') / (r ⬝ᵥ r)
  let p' := r' + β • p
  change CGInvariant A b x0 (k + 1) (x + α • p, r', p')
  have hKL : K ≤ L := cg_krylov_mono v k
  have hx : x - x0 ∈ K := hs.iterate_mem
  have hres : r = b - A *ᵥ x := hs.residual_eq
  have hres' : r' = b - A *ᵥ (x + α • p) := by
    dsimp only [r']
    rw [hres, mulVec_add, mulVec_smul]
    abel
  -- A zero residual makes the step size zero and leaves the iterate fixed.
  by_cases hr : r = 0
  · have hα : α = 0 := by simp [α, hr]
    have hr' : r' = 0 := by simp [r', hr, hα]
    refine ⟨?_, hres', ?_, ?_⟩
    · change (x + α • p) - x0 ∈ L
      simpa [hα] using hKL hx
    · intro u _
      change r' ⬝ᵥ u = 0
      simp [hr']
    · intro h
      exact (h hr').elim
  obtain ⟨hspan, hdiff, hconj⟩ := hs.active hr
  change L = K ⊔ ℝ ∙ p at hspan
  change p - r ∈ K at hdiff
  have horth : ∀ u ∈ K, r ⬝ᵥ u = 0 := hs.residual_orthogonal
  have hp : p ∈ L := by
    rw [hspan]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self p)
  have hrL : r ∈ L := by
    have he : r = p - (p - r) := by abel
    rw [he]
    exact L.sub_mem hp (hKL hdiff)
  have hrp : r ⬝ᵥ p = r ⬝ᵥ r := by
    have h := horth (p - r) hdiff
    rw [dotProduct_sub] at h
    exact sub_eq_zero.mp h
  have hρ : r ⬝ᵥ r ≠ 0 := fun h => hr (dotProduct_self_eq_zero.mp h)
  have hpne : p ≠ 0 := by
    intro h
    apply hρ
    rw [← hrp, h, dotProduct_zero]
  have hδ : p ⬝ᵥ (A *ᵥ p) ≠ 0 := ne_of_gt (hA.dotProduct_mulVec_pos hpne)
  have hα : α ≠ 0 := div_ne_zero hρ hδ
  have hαδ : α * (p ⬝ᵥ (A *ᵥ p)) = r ⬝ᵥ r := div_mul_cancel₀ _ hδ
  have hβρ : β * (r ⬝ᵥ r) = r' ⬝ᵥ r' := div_mul_cancel₀ _ hρ
  have horth' : ∀ u ∈ L, r' ⬝ᵥ u = 0 := by
    rw [hspan]
    apply cg_dot_sup
    · intro u hu
      simp only [r', sub_dotProduct, smul_dotProduct, smul_eq_mul,
        horth u hu, hconj u hu, mul_zero, sub_zero]
    · rw [show r' = r - α • (A *ᵥ p) from rfl, sub_dotProduct, smul_dotProduct,
        smul_eq_mul, dotProduct_comm (A *ᵥ p) p, hrp, hαδ, sub_self]
  have hx' : (x + α • p) - x0 ∈ L := by
    have he : (x + α • p) - x0 = (x - x0) + α • p := by abel
    rw [he]
    exact L.add_mem (hKL hx) (L.smul_mem α hp)
  refine ⟨hx', hres', horth', ?_⟩
  intro _
  change krylov A v (k + 1 + 1) = L ⊔ ℝ ∙ p' ∧ p' - r' ∈ L ∧
    ∀ u ∈ L, (A *ᵥ p') ⬝ᵥ u = 0
  have hdiff' : p' - r' ∈ L := by
    have he : p' - r' = β • p := by dsimp only [p']; abel
    rw [he]
    exact L.smul_mem β hp
  refine ⟨?_, hdiff', ?_⟩
  · have hLL : L ≤ krylov A v (k + 1 + 1) := cg_krylov_mono v (k + 1)
    have hp' : p' ∈ krylov A v (k + 1 + 1) := by
      exact Submodule.add_mem _
        (Submodule.sub_mem _ (hLL hrL) (Submodule.smul_mem _ α (cg_krylov_mulVec hp)))
        (Submodule.smul_mem _ β (hLL hp))
    apply le_antisymm
    · let T := L ⊔ ℝ ∙ p'
      change krylov A v (k + 1 + 1) ≤ T
      have hr'T : r' ∈ T := by
        have he : r' = p' - β • p := by dsimp only [p']; abel
        rw [he]
        exact T.sub_mem (Submodule.mem_sup_right (Submodule.mem_span_singleton_self p'))
          (T.smul_mem β (Submodule.mem_sup_left hp))
      -- The residual update expresses A *ᵥ p in the new span.
      have hAp : A *ᵥ p ∈ T := by
        have he : α • (A *ᵥ p) = r - r' := by dsimp only [r']; abel
        have he' : A *ᵥ p = α⁻¹ • (r - r') := by
          rw [← he, smul_smul, inv_mul_cancel₀ hα, one_smul]
        rw [he']
        exact T.smul_mem _ (T.sub_mem (Submodule.mem_sup_left hrL) hr'T)
      rw [cg_krylov_succ v (k + 1)]
      apply sup_le
      · exact (Submodule.span_singleton_le_iff_mem _ _).mpr
          (Submodule.mem_sup_left (cg_krylov_head v k))
      · rintro _ ⟨w, hw, rfl⟩
        change w ∈ L at hw
        rw [hspan] at hw
        obtain ⟨u, hu, c, rfl⟩ := cg_mem_sup hw
        change A *ᵥ (u + c • p) ∈ T
        rw [mulVec_add, mulVec_smul]
        exact T.add_mem (Submodule.mem_sup_left (cg_krylov_mulVec hu))
          (T.smul_mem c hAp)
    · exact sup_le hLL ((Submodule.span_singleton_le_iff_mem _ _).mpr hp')
  · rw [hspan]
    apply cg_dot_sup
    · intro u hu
      rw [← cg_dot_symm hA, show p' = r' + β • p from rfl, add_dotProduct,
        smul_dotProduct, smul_eq_mul, cg_dot_symm hA p u, hconj u hu,
        horth' _ (cg_krylov_mulVec hu), mul_zero, add_zero]
    · -- Test the residual update against the new residual to get conjugacy with p.
      have hrr : r' ⬝ᵥ r' = -(α * (r' ⬝ᵥ (A *ᵥ p))) := by
        calc
          r' ⬝ᵥ r' = r' ⬝ᵥ (r - α • (A *ᵥ p)) := rfl
          _ = _ := by
            rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, horth' r hrL, zero_sub]
      rw [← cg_dot_symm hA, show p' = r' + β • p from rfl, add_dotProduct,
        smul_dotProduct, smul_eq_mul]
      apply mul_left_cancel₀ hα
      calc
        α * (r' ⬝ᵥ (A *ᵥ p) + β * (p ⬝ᵥ (A *ᵥ p))) =
            α * (r' ⬝ᵥ (A *ᵥ p)) + β * (α * (p ⬝ᵥ (A *ᵥ p))) := by ring
        _ = α * 0 := by rw [hαδ, hβρ, hrr, add_neg_cancel, mul_zero]

private theorem cg_invariant (hA : A.PosDef) (b x0 : Fin n → ℝ) (k : ℕ) :
    CGInvariant A b x0 k (cgState A b x0 k) := by
  induction k with
  | zero =>
    let v := b - A *ᵥ x0
    change CGInvariant A b x0 0 (x0, v, v)
    refine ⟨?_, rfl, ?_, ?_⟩
    · change x0 - x0 ∈ krylov A v 0
      rw [sub_self]
      exact Submodule.zero_mem _
    · intro u hu
      change u ∈ krylov A v 0 at hu
      rw [cg_krylov_zero, Submodule.mem_bot] at hu
      simp [hu]
    · intro _
      change krylov A v (0 + 1) = krylov A v 0 ⊔ ℝ ∙ v ∧
        v - v ∈ krylov A v 0 ∧ ∀ u ∈ krylov A v 0, (A *ᵥ v) ⬝ᵥ u = 0
      rw [cg_krylov_succ, cg_krylov_zero]
      simp
  | succ k ih =>
    rw [cgState, Function.iterate_succ_apply']
    exact cg_invariant_step hA b x0 k (cgState A b x0 k) ih

private theorem cg_gmres (K : Submodule ℝ (Fin n → ℝ)) (b x0 : Fin n → ℝ) :
    ∃ g : Fin n → ℝ, g - x0 ∈ K ∧
      ∀ y : Fin n → ℝ, y - x0 ∈ K →
        (b - A *ᵥ g) ⬝ᵥ (b - A *ᵥ g) ≤ (b - A *ᵥ y) ⬝ᵥ (b - A *ᵥ y) := by
  let e : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  let M := e.toLinearMap.comp A.mulVecLin
  -- Project the initial residual onto the image of the feasible directions.
  let U := K.map M
  let v := e (b - A *ᵥ x0)
  obtain ⟨d, hd, hproj⟩ := Submodule.mem_map.mp (U.starProjection_apply_mem v)
  have hd' : x0 + d - x0 = d := by abel
  refine ⟨x0 + d, by simpa only [hd'] using hd, ?_⟩
  intro y hy
  have hres (z : Fin n → ℝ) : e (b - A *ᵥ z) = v - M (z - x0) := by
    change e (b - A *ᵥ z) = e (b - A *ᵥ x0) - e (A *ᵥ (z - x0))
    rw [← map_sub, mulVec_sub]
    congr 1
    abel
  have hnorm (u : Fin n → ℝ) : ‖e u‖ ^ 2 = u ⬝ᵥ u := by
    simpa only [dotProduct, pow_two, e, WithLp.coe_symm_linearEquiv, WithLp.ofLp_toLp]
      using EuclideanSpace.real_norm_sq_eq (e u)
  simp only [← hnorm, hres, hd', hproj]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  rw [Submodule.starProjection_minimal]
  exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩
    (⟨M (y - x0), Submodule.mem_map_of_mem hy⟩ : U)

end OMA

open OMA

theorem OMA.solution : type_of% @OMA.S_mo_129277.main := by
  intro n A hA b x0 xs hxs k
  let x := (cgState A b x0 k).1
  let K := krylov A (b - A *ᵥ x0) k
  have hcg := cg_invariant hA b x0 k
  have hx : x - x0 ∈ K := hcg.iterate_mem
  have hmin (y : Fin n → ℝ) (hy : y - x0 ∈ K) :
      (xs - x) ⬝ᵥ (A *ᵥ (xs - x)) ≤ (xs - y) ⬝ᵥ (A *ᵥ (xs - y)) := by
    let d := x - y
    let e := xs - x
    have hd : d ∈ K := by
      have heq : d = (x - x0) - (y - x0) := by dsimp only [d]; abel
      rw [heq]
      exact K.sub_mem hx hy
    have he : A *ᵥ e = (cgState A b x0 k).2.1 := by
      rw [show e = xs - x from rfl, mulVec_sub, hxs, hcg.residual_eq]
    have hc : (A *ᵥ e) ⬝ᵥ d = 0 := by
      rw [he]
      exact hcg.residual_orthogonal d hd
    have hy' : xs - y = e + d := by dsimp only [e, d]; abel
    change e ⬝ᵥ (A *ᵥ e) ≤ (xs - y) ⬝ᵥ (A *ᵥ (xs - y))
    rw [hy', mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      cg_dot_symm hA e d, hc, dotProduct_comm d (A *ᵥ e), hc]
    have hnn : 0 ≤ d ⬝ᵥ (A *ᵥ d) := by
      simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg d
    simpa only [add_zero, zero_add] using le_add_of_nonneg_right hnn
  exact ⟨hx, hmin, cg_gmres (A := A) K b x0,
    fun g hg hm => ⟨hm x hx, hmin g hg⟩⟩
