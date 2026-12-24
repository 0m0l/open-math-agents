import OMAStatements.S_mo_270431
namespace OMA.P_mo_270431
open TopologicalSpace OMA.S_mo_270431
open scoped Distributions

theorem green_iff {D : Type} [Ring D] {Ω : Opens ℝ} [Module D (Kern Ω)] (P : D) (δ G : Kern Ω)
    (hδ : Diagonal δ) : Green P G ↔ P • G = δ := by
  constructor
  · intro h
    exact DFunLike.ext _ _ fun f => DFunLike.ext _ _ fun g => by
      rw [h f g, hδ f g]
  · intro h f g
    rw [h, hδ f g]

theorem key {D : Type} [Ring D] {Ω : Opens ℝ} [Module D (Kern Ω)] (P : D) (δ G : Kern Ω)
    (r : ((Kern Ω × D) ⧸ Rel P δ) →ₗ[D] Kern Ω) (hr : Retracts P δ G r) (x : Kern Ω × D) :
    r ((Rel P δ).mkQ x) = x.1 + x.2 • G := by
  obtain ⟨h1, h2⟩ := hr
  obtain ⟨u, Q⟩ := x
  have : ((u, Q) : Kern Ω × D) = (u, 0) + Q • ((0 : Kern Ω), (1 : D)) := by
    ext <;> simp
  have e : r ((Rel P δ).mkQ (u, Q)) = u + Q • G := by
    rw [this, map_add, map_smul, map_add, map_smul, h1, h2]
  exact e

end OMA.P_mo_270431

open TopologicalSpace OMA.S_mo_270431 OMA.P_mo_270431 in
/-- Green P G iff P•G = δ; then u + Q•G is the unique retraction, and differences of Green
kernels are exactly the images of 1 under maps out of D/DP. -/
theorem OMA.solution : type_of% @OMA.S_mo_270431.main := by
  intro D _ Ω _ P δ hδ
  refine ⟨?_, ?_⟩
  · intro G
    rw [green_iff P δ G hδ]
    constructor
    · intro hG
      let φ : (Kern Ω × D) →ₗ[D] Kern Ω :=
        LinearMap.fst D (Kern Ω) D + (LinearMap.toSpanSingleton D (Kern Ω) G).comp
          (LinearMap.snd D (Kern Ω) D)
      have hle : Rel P δ ≤ LinearMap.ker φ := by
        rw [Submodule.span_le, Set.singleton_subset_iff]
        change φ (δ, -P) = 0
        simp [φ, neg_smul, hG]
      refine ⟨(Rel P δ).liftQ φ hle, ⟨fun u => by simp [φ], by simp [φ]⟩, ?_⟩
      intro r' hr'
      apply Submodule.linearMap_qext
      refine LinearMap.ext fun x => ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, key P δ G r' hr']
      simp [φ]
    · rintro ⟨r, hr, -⟩
      have h0 : (Rel P δ).mkQ (δ, -P) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span rfl)
      have := key P δ G r hr (δ, -P)
      rw [h0, map_zero] at this
      simp only [neg_smul] at this
      exact (sub_eq_zero.1 (by rw [this]; abel)).symm
  · intro G hG H
    rw [green_iff P δ G hδ] at hG
    rw [green_iff P δ H hδ]
    have hP : (Cyclic P).mkQ P = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_span_singleton_self P)
    constructor
    · intro hH
      have hle : Cyclic P ≤ LinearMap.ker (LinearMap.toSpanSingleton D (Kern Ω) (H - G)) := by
        rw [Submodule.span_le, Set.singleton_subset_iff]
        change P • (H - G) = 0
        rw [smul_sub, hH, hG, sub_self]
      refine ⟨(Cyclic P).liftQ _ hle, by simp, ?_⟩
      intro f hf
      apply Submodule.linearMap_qext
      apply LinearMap.ext_ring
      rw [LinearMap.comp_apply, LinearMap.comp_apply]
      have e : f ((Cyclic P).mkQ 1) = H - G := by rw [hf]; abel
      rw [e]; simp
    · rintro ⟨f, hf, -⟩
      have h1 : P • (Cyclic P).mkQ 1 = (Cyclic P).mkQ P := by
        rw [← map_smul, smul_eq_mul, mul_one]
      rw [hf, smul_add, hG, ← map_smul, h1, hP, map_zero, add_zero]
