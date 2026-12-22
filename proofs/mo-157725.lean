import OMAStatements.S_mo_157725

-- Problem: Homeomorphisms between infinite-dimensional Banach spaces and their spheres
-- Upstream: formal-conjectures statements/mo-157725.lean:0 (declaration OMA.S_mo_157725.main)
-- Credit: @zianyan233 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- Provenance note (standard Lean axioms only: propext, Classical.choice, Quot.sound):
--   Modules 1-6 (Complex-to-Real reduction, Mazur basic sequence, Bessaga incomplete norm,
--   Bartle-Graves splitting, Coordinate Kadec norm, Keller theorem via Brown inverse limit)
--   are independent proofs.
--   Modules 7-8 follow Bessaga-Pelczynski (1970) and Anderson (1967), with local engineering
--   patterns where noted adapted from axiom-free PaperLib modules
--   (TorunczykCompactCore, HilbertCubeHomogeneous, CapSetUniqueness); zero megatheorem axioms
--   or TorunczykCharacterization axioms are used anywhere.

namespace MO157725

noncomputable section

-- Independent proof (Module 1): Complex-to-Real scalar restriction & Hyperplane splitting
section Module1

lemma real_of_complex (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (h_inf : ¬ FiniteDimensional ℂ E) :
    letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
    ¬ FiniteDimensional ℝ E := by
  intro hfin
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  have _ : IsScalarTower ℝ ℂ E := RestrictScalars.isScalarTower ℝ ℂ E
  obtain ⟨s, hs⟩ := Module.finite_def.mp hfin
  have htop : Submodule.span ℂ (s : Set E) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Submodule.span ℝ (s : Set E) := by rw [hs]; trivial
    exact Submodule.span_le_restrictScalars ℝ ℂ (s : Set E) hx
  have hfc : FiniteDimensional ℂ E :=
    Module.finite_def.mpr ⟨s, htop⟩
  exact h_inf hfc

lemma exists_hyperplane_cle (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (h_inf : ¬ FiniteDimensional ℝ E) :
    ∃ (H : Submodule ℝ E) (_ : CompleteSpace H),
      Nonempty (E ≃L[ℝ] H × ℝ) ∧ ¬ FiniteDimensional ℝ H := by
  have _ : Nontrivial E := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact h_inf (Module.finite_def.mpr ⟨∅, by
      rw [eq_top_iff]
      intro x _
      rw [Subsingleton.elim x 0]
      exact Submodule.zero_mem _⟩)
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  have hx₀_norm : ‖x₀‖ ≠ 0 := norm_ne_zero_iff.mpr hx₀
  obtain ⟨ψ, _, hψ_val⟩ := exists_dual_vector ℝ x₀ hx₀_norm
  let φ : StrongDual ℝ E := (‖x₀‖⁻¹ : ℝ) • ψ
  have hφx₀ : φ x₀ = 1 := by
    simp [φ, hψ_val, hx₀_norm]
  let H : Submodule ℝ E := LinearMap.ker φ.toLinearMap
  have hH_closed : IsClosed (H : Set E) :=
    (isClosed_singleton (x := (0 : ℝ))).preimage φ.continuous
  have hH_comp : CompleteSpace H := hH_closed.completeSpace_coe
  let leqv : E ≃ₗ[ℝ] H × ℝ :=
    { toFun := fun x =>
        (⟨x - φ x • x₀, by simp [H, map_sub, map_smul, hφx₀]⟩, φ x)
      map_add' := fun x y => by
        ext
        · simp [map_add, add_smul]; abel_nf
        · simp [map_add]
      map_smul' := fun r x => by
        ext
        · simp [map_smul, smul_sub, smul_smul]
        · simp [map_smul]
      invFun := fun p => (p.1 : E) + p.2 • x₀
      left_inv := fun x => by simp
      right_inv := fun ⟨⟨y, hy⟩, t⟩ => by
        have hy0 : φ y = 0 := hy
        ext
        · simp [map_add, map_smul, hy0, hφx₀]
        · simp [map_add, map_smul, hy0, hφx₀] }
  let cleqv : E ≃L[ℝ] H × ℝ :=
    { toLinearEquiv := leqv
      continuous_toFun := by
        refine Continuous.prodMk ?_ φ.continuous
        refine Continuous.subtype_mk ?_ _
        exact continuous_id.sub (φ.continuous.smul continuous_const)
      continuous_invFun := continuous_subtype_val.comp continuous_fst |>.add
        (continuous_snd.smul continuous_const) }
  have hH_inf : ¬ FiniteDimensional ℝ H := by
    intro hfinH
    have _ : FiniteDimensional ℝ H := hfinH
    exact h_inf (Module.Finite.equiv leqv.symm)
  exact ⟨H, hH_comp, ⟨cleqv⟩, hH_inf⟩

end Module1

-- Independent proof (Module 2): Mazur basic sequence construction via Hahn-Banach
section Module2

structure BasicSeq (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] where
  Y : Submodule ℝ E
  closedY : IsClosed (Y : Set E)
  compY : CompleteSpace Y
  e : ℕ → Y
  norm_e : ∀ n, ‖e n‖ = 1
  P : ℕ → (Y →L[ℝ] Y)
  norm_P : ∀ n y, ‖P n y‖ ≤ 2 * ‖y‖
  f : ℕ → StrongDual ℝ Y
  biorth : ∀ n m, f n (e m) = if n = m then 1 else 0
  norm_f : ∀ n, ‖f n‖ ≤ 4
  P_eq : ∀ n y, P n y = ∑ k ∈ Finset.range n, f k y • e k
  tendsto_P : ∀ y : Y, Filter.Tendsto (fun n => P n y) Filter.atTop (nhds y)

lemma exists_mazur_next (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h_inf : ¬ FiniteDimensional ℝ E) (S : Finset E) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : E, ‖v‖ = 1 ∧ ∀ u ∈ Submodule.span ℝ (S : Set E), ∀ t : ℝ,
      (1 - ε) * ‖u‖ ≤ ‖u + t • v‖ := by
  let V : Submodule ℝ E := Submodule.span ℝ (S : Set E)
  have _ : FiniteDimensional ℝ V := Module.Finite.span_of_finite ℝ S.finite_toSet
  have hcomp : IsCompact (Metric.sphere (0 : V) 1) := isCompact_sphere (0 : V) 1
  have hcov : Metric.sphere (0 : V) 1 ⊆ ⋃ y ∈ Metric.sphere (0 : V) 1, Metric.ball y ε := by
    intro u hu
    exact Set.mem_biUnion hu (Metric.mem_ball_self hε)
  obtain ⟨T, hT_sub, hT_fin, hT_cov⟩ := hcomp.elim_finite_subcover_image
    (fun y _ => Metric.isOpen_ball) hcov
  have _ : Finite T := hT_fin.to_subtype
  let ψ : T → StrongDual ℝ E := fun y =>
    (exists_dual_vector'' ℝ (y.1 : E)).choose
  have hψ_norm : ∀ y : T, ‖ψ y‖ ≤ 1 := fun y =>
    (exists_dual_vector'' ℝ (y.1 : E)).choose_spec.1
  have hψ_val : ∀ y : T, ψ y (y.1 : E) = ‖(y.1 : E)‖ := fun y =>
    (exists_dual_vector'' ℝ (y.1 : E)).choose_spec.2
  let L : E →ₗ[ℝ] (T → ℝ) :=
    { toFun := fun x y => ψ y x
      map_add' := fun x₁ x₂ => funext fun y => (ψ y).map_add x₁ x₂
      map_smul' := fun r x => funext fun y => (ψ y).map_smul r x }
  have hK_ne : LinearMap.ker L ≠ ⊥ := by
    intro hker
    have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp hker
    have _ : FiniteDimensional ℝ (T → ℝ) := Module.Finite.pi
    exact h_inf (Module.Finite.of_injective L hinj)
  rw [Submodule.ne_bot_iff] at hK_ne
  obtain ⟨w, hw_mem, hw_ne⟩ := hK_ne
  have hw_norm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw_ne
  let v : E := ‖w‖⁻¹ • w
  have hv_norm : ‖v‖ = 1 := by
    simp [v, norm_smul, inv_mul_cancel₀ hw_norm]
  have hv_ker : ∀ y : T, ψ y v = 0 := fun y => by
    have hwy : ψ y w = 0 := congr_fun hw_mem y
    simp [v, map_smul, hwy]
  refine ⟨v, hv_norm, fun u hu t => ?_⟩
  by_cases hu0 : u = 0
  · subst hu0; simp
  · have hu_norm : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    let u₀ : V := ‖u‖⁻¹ • ⟨u, hu⟩
    have hu₀_mem : u₀ ∈ Metric.sphere (0 : V) 1 := by
      simp [u₀, norm_smul, inv_mul_cancel₀ hu_norm.ne']
    have hu₀_cov := hT_cov hu₀_mem
    simp only [Set.mem_iUnion, exists_prop] at hu₀_cov
    obtain ⟨y, hyT, hy_ball⟩ := hu₀_cov
    have hy_sph : y ∈ Metric.sphere (0 : V) 1 := hT_sub hyT
    have hy_norm : ‖(y : E)‖ = 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hy_sph
    have hdiff_lt : ‖(u₀ : E) - (y : E)‖ < ε := by
      simpa [Metric.mem_ball, dist_eq_norm] using hy_ball
    let yt : T := ⟨y, hyT⟩
    have hψ_u₀ : 1 - ε ≤ ψ yt (u₀ : E) := by
      have h2 : |ψ yt ((y : E) - (u₀ : E))| ≤ ε := by
        calc |ψ yt ((y : E) - (u₀ : E))|
            = ‖ψ yt ((y : E) - (u₀ : E))‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖ψ yt‖ * ‖(y : E) - (u₀ : E)‖ := (ψ yt).le_opNorm _
          _ ≤ 1 * ‖(u₀ : E) - (y : E)‖ := by
              rw [norm_sub_rev]
              gcongr
              exact hψ_norm yt
          _ ≤ ε := by linarith
      have h3 : ψ yt (y : E) = 1 := by rw [hψ_val yt, hy_norm]
      have h4 : ψ yt (y : E) - ψ yt (u₀ : E) = ψ yt ((y : E) - (u₀ : E)) :=
        ((ψ yt).map_sub (y : E) (u₀ : E)).symm
      linarith [(abs_le.mp h2).2]
    have hψ_sum : ψ yt (u₀ : E) ≤ ‖(u₀ : E) + (‖u‖⁻¹ * t) • v‖ := by
      have heq : ψ yt ((u₀ : E) + (‖u‖⁻¹ * t) • v) = ψ yt (u₀ : E) := by
        simp [map_add, map_smul, hv_ker yt]
      rw [← heq]
      calc ψ yt ((u₀ : E) + (‖u‖⁻¹ * t) • v)
          ≤ |ψ yt ((u₀ : E) + (‖u‖⁻¹ * t) • v)| := le_abs_self _
        _ = ‖ψ yt ((u₀ : E) + (‖u‖⁻¹ * t) • v)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖ψ yt‖ * ‖(u₀ : E) + (‖u‖⁻¹ * t) • v‖ := (ψ yt).le_opNorm _
        _ ≤ 1 * ‖(u₀ : E) + (‖u‖⁻¹ * t) • v‖ := by gcongr; exact hψ_norm yt
        _ = ‖(u₀ : E) + (‖u‖⁻¹ * t) • v‖ := one_mul _
    have hres : 1 - ε ≤ ‖(u₀ : E) + (‖u‖⁻¹ * t) • v‖ := hψ_u₀.trans hψ_sum
    have hscale : (u₀ : E) + (‖u‖⁻¹ * t) • v = ‖u‖⁻¹ • (u + t • v) := by
      simp [u₀, smul_add, smul_smul]
    rw [hscale, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_norm.le)] at hres
    calc (1 - ε) * ‖u‖
        ≤ (‖u‖⁻¹ * ‖u + t • v‖) * ‖u‖ := by gcongr
      _ = ‖u + t • v‖ := by
          rw [mul_comm ‖u‖⁻¹ ‖u + t • v‖, mul_assoc, inv_mul_cancel₀ hu_norm.ne', mul_one]

open Classical in
private def mazurSeqStep (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h_inf : ¬ FiniteDimensional ℝ E) :
    (n : ℕ) → { f : Fin n → E //
      (∀ i, ‖f i‖ = 1) ∧
      ∀ (i : Fin n) (u : E),
        u ∈ Submodule.span ℝ (Set.range (fun j : Fin i.1 => f ⟨j.1, lt_trans j.2 i.2⟩)) →
        ∀ t : ℝ, (1 - (2 : ℝ) ^ (-(i.1 + 3 : ℤ))) * ‖u‖ ≤ ‖u + t • f i‖ }
  | 0 => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | n + 1 =>
    let prev := mazurSeqStep E h_inf n
    let S : Finset E := Finset.univ.image prev.1
    have hnext := exists_mazur_next E h_inf S (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(n + 3 : ℤ)))
    let v := hnext.choose
    have hv := hnext.choose_spec
    let g : Fin (n + 1) → E := Fin.snoc prev.1 v
    have hg_last : g (Fin.last n) = v := Fin.snoc_last _ _
    have hg_cast (j : Fin n) : g j.castSucc = prev.1 j := Fin.snoc_castSucc _ _ j
    have hnorm : ∀ i : Fin (n + 1), ‖g i‖ = 1 :=
      Fin.lastCases
        (by rw [hg_last]; exact hv.1)
        (fun j => by rw [hg_cast j]; exact prev.2.1 j)
    have hmazur : ∀ (i : Fin (n + 1)) (u : E),
        u ∈ Submodule.span ℝ (Set.range (fun j : Fin i.1 => g ⟨j.1, lt_trans j.2 i.2⟩)) →
        ∀ t : ℝ, (1 - (2 : ℝ) ^ (-(i.1 + 3 : ℤ))) * ‖u‖ ≤ ‖u + t • g i‖ :=
      Fin.lastCases
        (fun u hu' t => by
          have hS : Set.range (fun j : Fin n => g ⟨j.1, lt_trans j.2 (Nat.lt_succ_self n)⟩) =
              (S : Set E) := by
            ext x
            simp only [Set.mem_range, Finset.mem_coe, S, Finset.mem_image, Finset.mem_univ,
              true_and]
            constructor
            · rintro ⟨k, rfl⟩
              exact ⟨k, (hg_cast k).symm⟩
            · rintro ⟨k, rfl⟩
              exact ⟨k, hg_cast k⟩
          simp only [Fin.val_last] at hu' ⊢
          rw [hS] at hu'
          rw [hg_last]
          exact hv.2 u hu' t)
        (fun j u hu' t => by
          simp only [Fin.val_castSucc] at hu' ⊢
          have hu'' : u ∈ Submodule.span ℝ (Set.range (fun k : Fin j.1 => prev.1 ⟨k.1, lt_trans k.2 j.2⟩)) := by
            convert hu' using 3
            ext k
            exact (hg_cast ⟨k.1, lt_trans k.2 j.2⟩).symm
          rw [hg_cast j]
          exact prev.2.2 j u hu'' t)
    ⟨g, hnorm, hmazur⟩

private lemma mazurSeqStep_eq_of_lt (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h_inf : ¬ FiniteDimensional ℝ E) {k n : ℕ} (hk : k < n) :
    (mazurSeqStep E h_inf n).1 ⟨k, hk⟩ =
      (mazurSeqStep E h_inf (k + 1)).1 (Fin.last k) := by
  induction n with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkm | rfl
    · have := ih hkm
      rw [← this]
      have hcast : (⟨k, hk⟩ : Fin (m + 1)) = (⟨k, hkm⟩ : Fin m).castSucc := rfl
      rw [hcast]
      change (Fin.snoc (α := fun _ => E) (mazurSeqStep E h_inf m).1 _ (⟨k, hkm⟩ : Fin m).castSucc) = _
      exact Fin.snoc_castSucc _ _ ⟨k, hkm⟩
    · rfl

private lemma geom_tail_quarter (n m : ℕ) :
    ∑ k ∈ Finset.Ico n m, (2 : ℝ) ^ (-(k + 3 : ℤ)) ≤ 1 / 4 := by
  have h1 : ∀ M : ℕ, ∑ k ∈ Finset.range M, (2 : ℝ) ^ (-(k + 3 : ℤ)) =
      (1 / 4 : ℝ) * (1 - (2 : ℝ) ^ (-(M : ℤ))) := by
    intro M
    induction M with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have hz : (2 : ℝ) ^ (-(k + 3 : ℤ)) = (1 / 8 : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) := by
        rw [show (-(k + 3 : ℤ) : ℤ) = (-3 : ℤ) + (-(k : ℤ)) by ring, zpow_add₀ (by norm_num)]
        norm_num
      have hz1 : (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) := by
        rw [show (-((k + 1 : ℕ) : ℤ)) = (-1 : ℤ) + (-(k : ℤ)) by push_cast; ring,
          zpow_add₀ (by norm_num)]
        norm_num
      rw [hz, hz1]
      ring
  calc ∑ k ∈ Finset.Ico n m, (2 : ℝ) ^ (-(k + 3 : ℤ))
      ≤ ∑ k ∈ Finset.range m, (2 : ℝ) ^ (-(k + 3 : ℤ)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun _ _ _ => by positivity)
        exact Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
    _ = (1 / 4 : ℝ) * (1 - (2 : ℝ) ^ (-(m : ℤ))) := h1 m
    _ ≤ 1 / 4 := by
        have hp : 0 ≤ (2 : ℝ) ^ (-(m : ℤ)) := by positivity
        linarith

theorem exists_basicSeq (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (h_inf : ¬ FiniteDimensional ℝ E) :
    Nonempty (BasicSeq E) := by
  let e₀ : ℕ → E := fun n => (mazurSeqStep E h_inf (n + 1)).1 (Fin.last n)
  have he₀_norm : ∀ n, ‖e₀ n‖ = 1 := fun n =>
    (mazurSeqStep E h_inf (n + 1)).2.1 (Fin.last n)
  have he₀_mazur : ∀ (n : ℕ) (u : E),
      u ∈ Submodule.span ℝ (Set.range (fun j : Fin n => e₀ j)) → ∀ t : ℝ,
      (1 - (2 : ℝ) ^ (-(n + 3 : ℤ))) * ‖u‖ ≤ ‖u + t • e₀ n‖ := by
    intro n u hu t
    have hsub : (fun j : Fin n => e₀ j.1) =
        fun j : Fin n => (mazurSeqStep E h_inf (n + 1)).1 ⟨j.1, lt_trans j.2 (Nat.lt_succ_self n)⟩ := by
      ext j
      exact (mazurSeqStep_eq_of_lt E h_inf (lt_trans j.2 (Nat.lt_succ_self n))).symm
    have hu' : u ∈ Submodule.span ℝ (Set.range (fun j : Fin (Fin.last n).1 =>
        (mazurSeqStep E h_inf (n + 1)).1 ⟨j.1, lt_trans j.2 (Fin.last n).2⟩)) := by
      simpa [hsub] using hu
    simpa [e₀] using (mazurSeqStep E h_inf (n + 1)).2.2 (Fin.last n) u hu' t
  have hpartial_le : ∀ (c : ℕ → ℝ) {n m : ℕ}, n ≤ m →
      ‖∑ i ∈ Finset.range n, c i • e₀ i‖ ≤ 2 * ‖∑ i ∈ Finset.range m, c i • e₀ i‖ := by
    intro c n m hnm
    have hind : ∀ k : ℕ, n ≤ k →
        (1 - ∑ j ∈ Finset.Ico n k, (2 : ℝ) ^ (-(j + 3 : ℤ))) *
          ‖∑ i ∈ Finset.range n, c i • e₀ i‖ ≤
          ‖∑ i ∈ Finset.range k, c i • e₀ i‖ := by
      intro k hk
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      induction d with
      | zero => simp
      | succ d ih =>
        have ih' := ih (Nat.le_add_right n d)
        set k' := n + d
        have hmem : ∑ i ∈ Finset.range k', c i • e₀ i ∈
            Submodule.span ℝ (Set.range (fun j : Fin k' => e₀ j)) := by
          refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
          exact Submodule.subset_span ⟨⟨i, Finset.mem_range.mp hi⟩, rfl⟩
        have hstep := he₀_mazur k' (∑ i ∈ Finset.range k', c i • e₀ i) hmem (c k')
        rw [← Finset.sum_range_succ] at hstep
        set α : ℝ := (2 : ℝ) ^ (-(k' + 3 : ℤ))
        set r : ℝ := ∑ j ∈ Finset.Ico n k', (2 : ℝ) ^ (-(j + 3 : ℤ))
        have hα0 : 0 ≤ α := by positivity
        have hα1 : α ≤ 1 := by
          calc α = (2 : ℝ) ^ (-(k' + 3 : ℤ)) := rfl
            _ ≤ (2 : ℝ) ^ (-3 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
            _ ≤ 1 := by norm_num
        have hr0 : 0 ≤ r := Finset.sum_nonneg fun _ _ => by positivity
        have hr_next : ∑ j ∈ Finset.Ico n (k' + 1), (2 : ℝ) ^ (-(j + 3 : ℤ)) = r + α := by
          rw [Finset.sum_Ico_succ_top (Nat.le_add_right n d)]
        rw [show n + (d + 1) = k' + 1 by ring]
        rw [hr_next]
        have hprod : (1 - (r + α)) * ‖∑ i ∈ Finset.range n, c i • e₀ i‖ ≤
            (1 - α) * ((1 - r) * ‖∑ i ∈ Finset.range n, c i • e₀ i‖) := by
          have h0 : 0 ≤ r * α * ‖∑ i ∈ Finset.range n, c i • e₀ i‖ := by positivity
          nlinarith
        calc (1 - (r + α)) * ‖∑ i ∈ Finset.range n, c i • e₀ i‖
            ≤ (1 - α) * ((1 - r) * ‖∑ i ∈ Finset.range n, c i • e₀ i‖) := hprod
          _ ≤ (1 - α) * ‖∑ i ∈ Finset.range k', c i • e₀ i‖ :=
              mul_le_mul_of_nonneg_left ih' (by linarith)
          _ ≤ ‖∑ i ∈ Finset.range (k' + 1), c i • e₀ i‖ := hstep
    have hq := geom_tail_quarter n m
    have h1 := hind m hnm
    have hnorm0 : 0 ≤ ‖∑ i ∈ Finset.range n, c i • e₀ i‖ := norm_nonneg _
    nlinarith
  let Y : Submodule ℝ E := (Submodule.span ℝ (Set.range e₀)).topologicalClosure
  have hY_closed : IsClosed (Y : Set E) := Submodule.isClosed_topologicalClosure _
  have hY_comp : CompleteSpace Y := hY_closed.completeSpace_coe
  let e : ℕ → Y := fun n =>
    ⟨e₀ n, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)⟩
  have he_norm : ∀ n, ‖e n‖ = 1 := fun n => he₀_norm n
  let emap : (ℕ →₀ ℝ) →ₗ[ℝ] Y := Finsupp.linearCombination ℝ e
  have hdense : DenseRange emap := by
    intro y
    rw [Metric.mem_closure_range_iff]
    intro ε hε
    have hy_mem : (y : E) ∈ closure (Submodule.span ℝ (Set.range e₀) : Set E) := y.2
    rw [Metric.mem_closure_iff] at hy_mem
    obtain ⟨w, hw_mem, hdist⟩ := hy_mem ε hε
    rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hw_mem
    obtain ⟨c, rfl⟩ := hw_mem
    refine ⟨c, ?_⟩
    have hcoe : (emap c : E) = Finsupp.linearCombination ℝ e₀ c := by
      simp [emap, Finsupp.linearCombination_apply, Finsupp.sum, e]
    change dist (y : E) (emap c : E) < ε
    rw [hcoe]
    exact hdist
  let p_lin : ℕ → (ℕ →₀ ℝ) →ₗ[ℝ] Y := fun n =>
    { toFun := fun c => ∑ i ∈ Finset.range n, c i • e i
      map_add' := fun c₁ c₂ => by
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp [Finset.smul_sum, smul_smul] }
  have hp_bound : ∀ n c, ‖p_lin n c‖ ≤ 2 * ‖emap c‖ := fun n c => by
    let M := max n (c.support.sup id + 1)
    have hnM : n ≤ M := le_max_left _ _
    have hsum : (emap c : E) = ∑ i ∈ Finset.range M, c i • e₀ i := by
      simp only [emap, Finsupp.linearCombination_apply, Finsupp.sum]
      push_cast
      refine Finset.sum_subset (fun i hi => ?_) (fun i _ hi => ?_)
      · exact Finset.mem_range.mpr (lt_of_le_of_lt (Finset.le_sup (f := id) hi)
          (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)))
      · simp [Finsupp.notMem_support_iff.mp hi]
    have hp_coe : (p_lin n c : E) = ∑ i ∈ Finset.range n, c i • e₀ i := by
      simp [p_lin, e]
    show ‖(p_lin n c : E)‖ ≤ 2 * ‖(emap c : E)‖
    rw [hp_coe, hsum]
    exact hpartial_le c hnM
  let P : ℕ → (Y →L[ℝ] Y) := fun n => (p_lin n).extendOfNorm emap
  have hP_norm : ∀ n y, ‖P n y‖ ≤ 2 * ‖y‖ := fun n y =>
    LinearMap.norm_extendOfNorm_apply_le hdense 2 (hp_bound n) y
  have hP_emap : ∀ n c, P n (emap c) = p_lin n c := fun n c =>
    LinearMap.extendOfNorm_eq hdense ⟨2, hp_bound n⟩ c
  let g_dual : ℕ → StrongDual ℝ Y := fun n =>
    (exists_dual_vector ℝ (e n) (by simp [he_norm n])).choose
  have hg_norm : ∀ n, ‖g_dual n‖ = 1 := fun n =>
    (exists_dual_vector ℝ (e n) (by simp [he_norm n])).choose_spec.1
  have hg_val : ∀ n, g_dual n (e n) = 1 := fun n => by
    have h := (exists_dual_vector ℝ (e n) (by simp [he_norm n])).choose_spec.2
    have he1 : (‖e n‖ : ℝ) = 1 := he_norm n
    exact h.trans he1
  let f : ℕ → StrongDual ℝ Y := fun n => (g_dual n).comp (P (n + 1) - P n)
  have hf_norm : ∀ n, ‖f n‖ ≤ 4 := fun n => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y => ?_
    calc ‖f n y‖ = ‖g_dual n (P (n + 1) y - P n y)‖ := rfl
      _ ≤ ‖g_dual n‖ * ‖P (n + 1) y - P n y‖ := (g_dual n).le_opNorm _
      _ ≤ 1 * (‖P (n + 1) y‖ + ‖P n y‖) := by
          rw [hg_norm n]; gcongr; exact norm_sub_le _ _
      _ ≤ 1 * (2 * ‖y‖ + 2 * ‖y‖) := by
          gcongr; exact hP_norm _ _; exact hP_norm _ _
      _ = 4 * ‖y‖ := by ring
  have hf_emap : ∀ n c, f n (emap c) = c n := fun n c => by
    simp only [f, ContinuousLinearMap.comp_apply, sub_apply, hP_emap]
    have hdiff : p_lin (n + 1) c - p_lin n c = c n • e n := by
      change (∑ i ∈ Finset.range (n + 1), c i • e i) - (∑ i ∈ Finset.range n, c i • e i) = c n • e n
      rw [Finset.sum_range_succ]
      abel
    rw [hdiff, map_smul, hg_val n, smul_eq_mul, mul_one]
  have hbiorth : ∀ n m, f n (e m) = if n = m then 1 else 0 := fun n m => by
    have he_eq : e m = emap (Finsupp.single m 1) := by
      simp [emap]
    rw [he_eq, hf_emap]
    simp [Finsupp.single_apply, eq_comm]
  have hP_eq : ∀ n y, P n y = ∑ k ∈ Finset.range n, f k y • e k := fun n y => by
    have hcl : IsClosed { y : Y | P n y = ∑ k ∈ Finset.range n, f k y • e k } :=
      isClosed_eq (P n).continuous (continuous_finsetSum _ fun k _ =>
        ((f k).continuous.smul continuous_const))
    have hd := hdense.closure_eq
    have hsub : Set.range emap ⊆ { y : Y | P n y = ∑ k ∈ Finset.range n, f k y • e k } := by
      rintro _ ⟨c, rfl⟩
      show P n (emap c) = ∑ k ∈ Finset.range n, f k (emap c) • e k
      rw [hP_emap]
      change ∑ i ∈ Finset.range n, c i • e i = ∑ k ∈ Finset.range n, f k (emap c) • e k
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hf_emap]
    have hclos := closure_minimal hsub hcl
    rw [hd] at hclos
    exact hclos trivial
  have htend : ∀ y : Y, Filter.Tendsto (fun n => P n y) Filter.atTop (nhds y) := by
    intro y
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hyc : y ∈ closure (Set.range emap) := by rw [hdense.closure_eq]; trivial
    rw [Metric.mem_closure_iff] at hyc
    obtain ⟨_, ⟨c, rfl⟩, hdist⟩ := hyc (ε / 4) (by linarith)
    refine ⟨c.support.sup id + 1, fun n hn => ?_⟩
    have hp_id : P n (emap c) = emap c := by
      rw [hP_emap]
      simp only [p_lin, emap, Finsupp.linearCombination_apply, Finsupp.sum]
      refine (Finset.sum_subset (fun i hi => Finset.mem_range.mpr
        (lt_of_le_of_lt (Finset.le_sup (f := id) hi) hn)) (fun i _ hi => ?_)).symm
      simp [Finsupp.notMem_support_iff.mp hi]
    rw [dist_eq_norm] at hdist ⊢
    calc ‖P n y - y‖
        = ‖P n (y - emap c) + (emap c - y)‖ := by
          rw [map_sub, hp_id]; abel
      _ ≤ ‖P n (y - emap c)‖ + ‖emap c - y‖ := norm_add_le _ _
      _ ≤ 2 * ‖y - emap c‖ + ‖y - emap c‖ := by
          gcongr
          · exact hP_norm n _
          · rw [norm_sub_rev]
      _ = 3 * ‖y - emap c‖ := by ring
      _ < 3 * (ε / 4) := by linarith
      _ < ε := by linarith
  exact ⟨⟨Y, hY_closed, hY_comp, e, he_norm, P, hP_norm, f, hbiorth, hf_norm, hP_eq, htend⟩⟩

end Module2

section Module3

private lemma abs_clamp_sub_le (x y : ℝ) :
    |max 0 (min 1 x) - max 0 (min 1 y)| ≤ |x - y| := by
  grind

private lemma finsupp_sum_le_add {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) (t₁ t₂ : ℕ →₀ ℝ) :
    ((t₁ + t₂).sum fun k a => c k * |a|) ≤
      (t₁.sum fun k a => c k * |a|) + (t₂.sum fun k a => c k * |a|) := by
  classical
  let S := t₁.support ∪ t₂.support
  have h12 : ((t₁ + t₂).sum fun k a => c k * |a|) = ∑ k ∈ S, c k * |(t₁ + t₂) k| := by
    refine Finsupp.sum_of_support_subset _ ?_ _ (fun k _ => by simp)
    intro k hk
    exact Finsupp.support_add hk
  have h1 : (t₁.sum fun k a => c k * |a|) = ∑ k ∈ S, c k * |t₁ k| :=
    Finsupp.sum_of_support_subset _ Finset.subset_union_left _ (fun k _ => by simp)
  have h2 : (t₂.sum fun k a => c k * |a|) = ∑ k ∈ S, c k * |t₂ k| :=
    Finsupp.sum_of_support_subset _ Finset.subset_union_right _ (fun k _ => by simp)
  rw [h12, h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  calc c k * |(t₁ + t₂) k|
      = c k * |t₁ k + t₂ k| := rfl
    _ ≤ c k * (|t₁ k| + |t₂ k|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) (hc k)
    _ = c k * |t₁ k| + c k * |t₂ k| := by ring

private lemma finsupp_sum_smul {c : ℕ → ℝ} (r : ℝ) (t : ℕ →₀ ℝ) :
    ((r • t).sum fun k a => c k * |a|) = |r| * (t.sum fun k a => c k * |a|) := by
  classical
  have h1 : ((r • t).sum fun k a => c k * |a|) = ∑ k ∈ t.support, c k * |(r • t) k| :=
    Finsupp.sum_of_support_subset _ Finsupp.support_smul _ (fun k _ => by simp)
  rw [h1, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, abs_mul]
  ring

private structure BessagaOmega (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (b : BasicSeq H) where
  F : ℕ → StrongDual ℝ H
  hF_ext : ∀ n (y : b.Y), F n (y : H) = b.f n y
  a : ℕ → ℝ
  ha_pos : ∀ n, 0 < a n
  c : ℕ → ℝ
  hc_pos : ∀ n, 0 < c n
  hca_le : ∀ n, c n * a n ≤ (2 : ℝ) ^ (-(2 * n + 4 : ℤ))
  ω : H → ℝ
  hω_nonneg : ∀ x, 0 ≤ ω x
  hω_le_norm : ∀ x, ω x ≤ ‖x‖
  hω_add : ∀ x y, ω (x + y) ≤ ω x + ω y
  hω_smul : ∀ (r : ℝ) (x : H), ω (r • x) = |r| * ω x
  hω_e : ∀ n, ω (b.e n : H) ≤ c n
  hω_cont : Continuous ω
  hω_eq_zero : ∀ x, ω x = 0 → x = 0
  hno_limit : ∀ z : H, ¬ Filter.Tendsto (fun n => ω ((∑ k ∈ Finset.range n, a k • (b.e k : H)) - z))
    Filter.atTop (nhds 0)

private def mkBessagaOmega {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (b : BasicSeq H) : BessagaOmega H b :=
  let F : ℕ → StrongDual ℝ H := fun n => (exists_extension_norm_eq b.Y (b.f n)).choose
  have hF_ext : ∀ n (y : b.Y), F n (y : H) = b.f n y := fun n y =>
    (exists_extension_norm_eq b.Y (b.f n)).choose_spec.1 y
  let a : ℕ → ℝ := fun n => (n + 1 : ℝ) * (‖F n‖ + 1)
  have ha_pos : ∀ n, 0 < a n := fun n => by positivity
  let c : ℕ → ℝ := fun n => (2 : ℝ) ^ (-(2 * n + 4 : ℤ)) / (a n + 1)
  have hc_pos : ∀ n, 0 < c n := fun n => by positivity
  have hc_nonneg : ∀ n, 0 ≤ c n := fun n => (hc_pos n).le
  have hca_le : ∀ n, c n * a n ≤ (2 : ℝ) ^ (-(2 * n + 4 : ℤ)) := fun n => by
    have ha0 : 0 ≤ a n := (ha_pos n).le
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (-(2 * n + 4 : ℤ)) by positivity]
  let lcombY : (ℕ →₀ ℝ) →ₗ[ℝ] b.Y := Finsupp.linearCombination ℝ b.e
  let lcomb : (ℕ →₀ ℝ) →ₗ[ℝ] H := (b.Y.subtype).comp lcombY
  let ωterm (x : H) (t : ℕ →₀ ℝ) : ℝ := ‖x - lcomb t‖ + t.sum fun k r => c k * |r|
  let ω (x : H) : ℝ := sInf (Set.range (ωterm x))
  have hω_bdd : ∀ x, BddBelow (Set.range (ωterm x)) := fun x => ⟨0, by
    rintro _ ⟨t, rfl⟩
    exact add_nonneg (norm_nonneg _) (Finsupp.sum_nonneg fun k _ =>
      mul_nonneg (hc_nonneg k) (abs_nonneg _))⟩
  have hω_le : ∀ x t, ω x ≤ ωterm x t := fun x t => csInf_le (hω_bdd x) ⟨t, rfl⟩
  have hω_le_norm : ∀ x, ω x ≤ ‖x‖ := fun x => by
    have h0 := hω_le x 0
    simpa [ωterm] using h0
  have hω_nonneg : ∀ x, 0 ≤ ω x := fun x => by
    refine le_csInf ⟨‖x‖, 0, by simp [ωterm]⟩ ?_
    rintro _ ⟨t, rfl⟩
    exact add_nonneg (norm_nonneg _) (Finsupp.sum_nonneg fun k _ =>
      mul_nonneg (hc_nonneg k) (abs_nonneg _))
  have hω_add : ∀ x y, ω (x + y) ≤ ω x + ω y := fun x y => by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨_, ⟨tx, rfl⟩, htx⟩ := exists_lt_of_csInf_lt
      (Set.range_nonempty _) (lt_add_of_pos_right (ω x) (half_pos hε))
    obtain ⟨_, ⟨ty, rfl⟩, hty⟩ := exists_lt_of_csInf_lt
      (Set.range_nonempty _) (lt_add_of_pos_right (ω y) (half_pos hε))
    calc ω (x + y) ≤ ωterm (x + y) (tx + ty) := hω_le _ _
      _ = ‖(x - lcomb tx) + (y - lcomb ty)‖ +
          ((tx + ty).sum fun k r => c k * |r|) := by
          change ‖x + y - lcomb (tx + ty)‖ + _ = _
          rw [map_add]; congr 2; abel
      _ ≤ (‖x - lcomb tx‖ + ‖y - lcomb ty‖) +
          ((tx.sum fun k r => c k * |r|) + (ty.sum fun k r => c k * |r|)) :=
          add_le_add (norm_add_le _ _) (finsupp_sum_le_add hc_nonneg tx ty)
      _ = ωterm x tx + ωterm y ty := by ring
      _ ≤ (ω x + ε / 2) + (ω y + ε / 2) := add_le_add htx.le hty.le
      _ = ω x + ω y + ε := by ring
  have hω_smul : ∀ (r : ℝ) (x : H), ω (r • x) = |r| * ω x := fun r x => by
    by_cases hr : r = 0
    · subst hr
      have h0 : ω 0 ≤ 0 := (hω_le_norm 0).trans (by simp)
      simp [le_antisymm h0 (hω_nonneg 0)]
    · have hle : ∀ s : ℝ, s ≠ 0 → ∀ z : H, ω (s • z) ≤ |s| * ω z := fun s hs z => by
        have hs_pos : 0 < |s| := abs_pos.mpr hs
        refine le_of_mul_le_mul_left ?_ (inv_pos.mpr hs_pos)
        rw [← mul_assoc, inv_mul_cancel₀ hs_pos.ne', one_mul]
        refine le_csInf (Set.range_nonempty _) ?_
        rintro _ ⟨t, rfl⟩
        have hsm : ω (s • z) ≤ ωterm (s • z) (s • t) := hω_le _ _
        have heq : ωterm (s • z) (s • t) = |s| * ωterm z t := by
          simp only [ωterm, map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, finsupp_sum_smul]
          ring
        rw [heq] at hsm
        calc |s|⁻¹ * ω (s • z) ≤ |s|⁻¹ * (|s| * ωterm z t) := by gcongr
          _ = ωterm z t := by rw [← mul_assoc, inv_mul_cancel₀ hs_pos.ne', one_mul]
      refine le_antisymm (hle r hr x) ?_
      have hinv := hle r⁻¹ (inv_ne_zero hr) (r • x)
      rw [inv_smul_smul₀ hr, abs_inv] at hinv
      calc ω (r • x) = |r| * (|r|⁻¹ * ω (r • x)) := by
            rw [← mul_assoc, mul_inv_cancel₀ (abs_pos.mpr hr).ne', one_mul]
        _ ≥ |r| * ω x := by gcongr
  have hω_e : ∀ n, ω (b.e n : H) ≤ c n := fun n => by
    have hle_n := hω_le (b.e n : H) (Finsupp.single n 1)
    have hlt : lcomb (Finsupp.single n 1) = (b.e n : H) := by
      simp [lcomb, lcombY, Finsupp.linearCombination_single]
    have hsum1 : ((Finsupp.single n (1 : ℝ)).sum fun k r => c k * |r|) = c n := by simp
    simpa [ωterm, hlt, hsum1] using hle_n
  have hω_neg : ∀ x, ω (-x) = ω x := fun x => by
    simpa [neg_one_smul] using hω_smul (-1) x
  have hω_sub_abs : ∀ x y, |ω x - ω y| ≤ ω (x - y) := fun x y => by
    rw [abs_sub_le_iff]
    constructor
    · have h1 := hω_add (x - y) y; rw [sub_add_cancel] at h1; linarith
    · have h1 := hω_add (y - x) x
      rw [sub_add_cancel, show y - x = -(x - y) by abel, hω_neg] at h1; linarith
  have hω_cont : Continuous ω :=
    continuous_iff_continuousAt.mpr fun x => Metric.continuousAt_iff.mpr fun ε hε =>
      ⟨ε, hε, fun {y} hy => by
        rw [Real.dist_eq]
        rw [dist_eq_norm] at hy
        exact lt_of_le_of_lt ((hω_sub_abs y x).trans (hω_le_norm (y - x))) hy⟩
  have hω_eq_zero : ∀ x, ω x = 0 → x = 0 := fun x hx => by
    have happrox : ∀ m : ℕ, ∃ t : ℕ →₀ ℝ, ωterm x t < ((m + 1 : ℝ)⁻¹) := fun m => by
      have hm : ω x < ((m + 1 : ℝ)⁻¹) := by rw [hx]; positivity
      obtain ⟨_, ⟨t, rfl⟩, ht⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hm
      exact ⟨t, ht⟩
    choose tm htm using happrox
    have hx_Y : x ∈ (b.Y : Set H) := by
      refine b.closedY.mem_of_tendsto (b := Filter.atTop) (f := fun m => lcomb (tm m)) ?_
        (Filter.Eventually.of_forall fun m => (lcombY (tm m)).2)
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
      refine ⟨M, fun m hm => ?_⟩
      rw [dist_comm, dist_eq_norm]
      have hsum_nonneg : 0 ≤ (tm m).sum fun k r => c k * |r| :=
        Finsupp.sum_nonneg fun k _ => mul_nonneg (hc_nonneg k) (abs_nonneg _)
      have hnorm_lt : ‖x - lcomb (tm m)‖ < (m + 1 : ℝ)⁻¹ := by linarith [htm m]
      have hle_M : (m + 1 : ℝ)⁻¹ ≤ 1 / ((M : ℝ) + 1) := by rw [one_div]; gcongr
      exact lt_of_lt_of_le hnorm_lt (hle_M.trans hM.le)
    let xY : b.Y := ⟨x, hx_Y⟩
    have hx_fk : ∀ k : ℕ, b.f k xY = 0 := fun k => by
      have htend_fk : Filter.Tendsto (fun m => b.f k (lcombY (tm m)))
          Filter.atTop (nhds (b.f k xY)) := by
        refine (b.f k).continuous.continuousAt.tendsto.comp ?_
        rw [tendsto_subtype_rng]
        change Filter.Tendsto (fun m => lcomb (tm m)) Filter.atTop (nhds x)
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
        refine ⟨M, fun m hm => ?_⟩
        rw [dist_comm, dist_eq_norm]
        have hsum_nonneg : 0 ≤ (tm m).sum fun k r => c k * |r| :=
          Finsupp.sum_nonneg fun k _ => mul_nonneg (hc_nonneg k) (abs_nonneg _)
        have hnorm_lt : ‖x - lcomb (tm m)‖ < (m + 1 : ℝ)⁻¹ := by linarith [htm m]
        have hle_M : (m + 1 : ℝ)⁻¹ ≤ 1 / ((M : ℝ) + 1) := by rw [one_div]; gcongr
        exact lt_of_lt_of_le hnorm_lt (hle_M.trans hM.le)
      have hval_tm : ∀ m, b.f k (lcombY (tm m)) = tm m k := fun m => by
        simp only [lcombY, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
        classical
        calc ∑ i ∈ (tm m).support, b.f k (tm m i • b.e i)
            = ∑ i ∈ (tm m).support, tm m i * b.f k (b.e i) := by
              refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
          _ = ∑ i ∈ (tm m).support, tm m i * (if k = i then 1 else 0) := by
              refine Finset.sum_congr rfl fun i _ => by rw [b.biorth k i]
          _ = tm m k := by
              by_cases hk : k ∈ (tm m).support
              · simp [hk]
              · have hk0 : tm m k = 0 := Finsupp.notMem_support_iff.mp hk
                rw [hk0]
                refine Finset.sum_eq_zero fun i hi => ?_
                have hne : k ≠ i := fun heq => hk (heq ▸ hi)
                simp [hne]
      have htend_tm0 : Filter.Tendsto (fun m => tm m k) Filter.atTop (nhds 0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨M, hM⟩ := exists_nat_one_div_lt (mul_pos (hc_pos k) hε)
        refine ⟨M, fun m hm => ?_⟩
        rw [Real.dist_eq, sub_zero]
        have hck : c k * |tm m k| ≤ (tm m).sum fun j r => c j * |r| := by
          classical
          by_cases hk : k ∈ (tm m).support
          · exact Finset.single_le_sum (fun j _ => mul_nonneg (hc_nonneg j) (abs_nonneg _)) hk
          · have hk0 : tm m k = 0 := Finsupp.notMem_support_iff.mp hk
            rw [hk0, abs_zero, mul_zero]
            exact Finsupp.sum_nonneg fun j _ => mul_nonneg (hc_nonneg j) (abs_nonneg _)
        have hnorm0 : 0 ≤ ‖x - lcomb (tm m)‖ := norm_nonneg _
        have hck_lt : c k * |tm m k| < (m + 1 : ℝ)⁻¹ := by linarith [htm m]
        have hlt : c k * |tm m k| < c k * ε :=
          hck_lt.trans_le ((by rw [one_div]; gcongr : (m + 1 : ℝ)⁻¹ ≤ 1 / ((M : ℝ) + 1)).trans hM.le)
        exact lt_of_mul_lt_mul_left hlt (hc_nonneg k)
      have hfx : Filter.Tendsto (fun m => tm m k) Filter.atTop (nhds (b.f k xY)) := by
        simpa [hval_tm] using htend_fk
      exact tendsto_nhds_unique hfx htend_tm0
    have hP0 : ∀ n, b.P n xY = 0 := fun n => by
      rw [b.P_eq n xY]
      exact Finset.sum_eq_zero fun k _ => by simp [hx_fk k]
    have htend0 : Filter.Tendsto (fun n => b.P n xY) Filter.atTop (nhds (0 : b.Y)) := by
      simp [hP0]
    have hxY0 : xY = 0 := tendsto_nhds_unique (b.tendsto_P xY) htend0
    exact congr_arg Subtype.val hxY0
  have hno_limit : ∀ z : H, ¬ Filter.Tendsto (fun n => ω ((∑ k ∈ Finset.range n, a k • (b.e k : H)) - z))
      Filter.atTop (nhds 0) := by
    intro z hlim
    obtain ⟨k, hk⟩ := exists_nat_gt ‖z‖
    have hFz : |F k z| < a k := by
      calc |F k z| = ‖F k z‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖F k‖ * ‖z‖ := (F k).le_opNorm z
        _ < (‖F k‖ + 1) * (k + 1 : ℝ) := by
            have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
            nlinarith [norm_nonneg (F k)]
        _ = a k := by ring
    let C : ℝ := max ((c k)⁻¹) (‖F k‖ + 1)
    have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    have hlower : ∀ n, k < n → (a k - |F k z|) / C ≤ ω ((∑ j ∈ Finset.range n, a j • (b.e j : H)) - z) := by
      intro n hkn
      rw [div_le_iff₀ hC_pos]
      refine le_of_mul_le_mul_right ?_ (inv_pos.mpr hC_pos)
      rw [mul_assoc, mul_inv_cancel₀ hC_pos.ne', mul_one]
      have hdiv : (a k - |F k z|) * C⁻¹ = (a k - |F k z|) / C := div_eq_mul_inv _ _ |>.symm
      rw [hdiv]
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨t, rfl⟩
      rw [div_le_iff₀ hC_pos]
      have hFk_s : F k (∑ j ∈ Finset.range n, a j • (b.e j : H)) = a k := by
        calc F k (∑ j ∈ Finset.range n, a j • (b.e j : H))
              = ∑ j ∈ Finset.range n, a j * F k (b.e j : H) := by
                simp [map_sum, map_smul, smul_eq_mul]
          _ = ∑ j ∈ Finset.range n, a j * (if k = j then 1 else 0) := by
              refine Finset.sum_congr rfl fun j _ => by rw [hF_ext k (b.e j), b.biorth k j]
          _ = a k := by simp [Finset.mem_range.mpr hkn]
      have hFk_t : F k (lcomb t) = t k := by
        change F k (b.Y.subtype (lcombY t)) = t k
        rw [b.Y.coe_subtype, hF_ext k]
        simp only [lcombY, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
        classical
        calc ∑ j ∈ t.support, b.f k (t j • b.e j)
            = ∑ j ∈ t.support, t j * b.f k (b.e j) := by
              refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
          _ = ∑ j ∈ t.support, t j * (if k = j then 1 else 0) := by
              refine Finset.sum_congr rfl fun j _ => by rw [b.biorth k j]
          _ = t k := by
              by_cases hk_sup : k ∈ t.support
              · simp [hk_sup]
              · have hk0 : t k = 0 := Finsupp.notMem_support_iff.mp hk_sup
                rw [hk0]
                refine Finset.sum_eq_zero fun j hj => ?_
                have hne : k ≠ j := fun heq => hk_sup (heq ▸ hj)
                simp [hne]
      have hdiff : |a k - F k z - t k| ≤ ‖F k‖ * ‖((∑ j ∈ Finset.range n, a j • (b.e j : H)) - z) - lcomb t‖ := by
        have heq : a k - F k z - t k = F k (((∑ j ∈ Finset.range n, a j • (b.e j : H)) - z) - lcomb t) := by
          rw [map_sub, map_sub, hFk_s, hFk_t]
        rw [heq]
        exact (Real.norm_eq_abs _).symm ▸ (F k).le_opNorm _
      have htk_le : |t k| ≤ (c k)⁻¹ * (t.sum fun j r => c j * |r|) := by
        have h1 : c k * |t k| ≤ t.sum fun j r => c j * |r| := by
          classical
          by_cases hk_sup : k ∈ t.support
          · exact Finset.single_le_sum (fun j _ => mul_nonneg (hc_nonneg j) (abs_nonneg _)) hk_sup
          · have hk0 : t k = 0 := Finsupp.notMem_support_iff.mp hk_sup
            rw [hk0, abs_zero, mul_zero]
            exact Finsupp.sum_nonneg fun j _ => mul_nonneg (hc_nonneg j) (abs_nonneg _)
        calc |t k| = (c k)⁻¹ * (c k * |t k|) := by
              rw [← mul_assoc, inv_mul_cancel₀ (hc_pos k).ne', one_mul]
          _ ≤ (c k)⁻¹ * (t.sum fun j r => c j * |r|) := by gcongr
      have hsum_nn : 0 ≤ t.sum fun j r => c j * |r| :=
        Finsupp.sum_nonneg fun j _ => mul_nonneg (hc_nonneg j) (abs_nonneg _)
      have hC1 : ‖F k‖ ≤ C := (le_add_of_nonneg_right (by norm_num)).trans (le_max_right _ _)
      have hC2 : (c k)⁻¹ ≤ C := le_max_left _ _
      calc a k - |F k z| ≤ |a k - F k z| := by
            linarith [le_abs_self (a k - F k z), le_abs_self (F k z),
              neg_le_abs (F k z), sub_le_sub_left (le_abs_self (F k z)) (a k)]
        _ ≤ |a k - F k z - t k| + |t k| := by
            have := abs_add_le (a k - F k z - t k) (t k)
            simpa [sub_add_cancel] using this
        _ ≤ ‖F k‖ * ‖((∑ j ∈ Finset.range n, a j • (b.e j : H)) - z) - lcomb t‖ + (c k)⁻¹ * (t.sum fun j r => c j * |r|) :=
            add_le_add hdiff htk_le
        _ ≤ C * ‖((∑ j ∈ Finset.range n, a j • (b.e j : H)) - z) - lcomb t‖ + C * (t.sum fun j r => c j * |r|) := by
            gcongr
        _ = ωterm ((∑ j ∈ Finset.range n, a j • (b.e j : H)) - z) t * C := by dsimp [ωterm]; ring
    have heps : 0 < (a k - |F k z|) / C := div_pos (sub_pos.mpr hFz) hC_pos
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨N, hN⟩ := hlim ((a k - |F k z|) / C) heps
    have hn_lt := hN (max N (k + 1)) (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hω_nonneg _)] at hn_lt
    have hn_ge := hlower (max N (k + 1)) (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_right _ _))
    linarith
  ⟨F, hF_ext, a, ha_pos, c, hc_pos, hca_le, ω, hω_nonneg, hω_le_norm, hω_add, hω_smul,
    hω_e, hω_cont, hω_eq_zero, hno_limit⟩

private lemma bω_sub_abs {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {b : BasicSeq H} (bo : BessagaOmega H b) (x y : H) : |bo.ω x - bo.ω y| ≤ bo.ω (x - y) := by
  have hneg : bo.ω (-x + y) = bo.ω (x - y) := by
    have heq : -x + y = -(x - y) := by abel
    rw [heq, show -(x - y) = (-1 : ℝ) • (x - y) by simp, bo.hω_smul]
    simp
  rw [abs_sub_le_iff]
  constructor
  · have h1 := bo.hω_add (x - y) y; rw [sub_add_cancel] at h1; linarith
  · have h1 := bo.hω_add (y - x) x
    rw [sub_add_cancel] at h1
    have hneg2 : bo.ω (y - x) = bo.ω (x - y) := by
      rw [show y - x = (-1 : ℝ) • (x - y) by rw [neg_one_smul, neg_sub], bo.hω_smul]
      simp
    linarith

private def bessagaCurve {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {b : BasicSeq H} (bo : BessagaOmega H b) (t : ℝ) : H :=
  if t ≤ 0 then 0 else ∑' n : ℕ,
    (max 0 (min 1 ((2 : ℝ) ^ (n + 1 : ℤ) * ((2 : ℝ) ^ (-(n : ℤ)) - t))) * bo.a n) • (b.e n : H)

private lemma bessagaCurve_fin {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {b : BasicSeq H} (bo : BessagaOmega H b) (N : ℕ) {t : ℝ} (ht : (2 : ℝ) ^ (-(N : ℤ)) ≤ t) :
    bessagaCurve bo t = ∑ n ∈ Finset.range N,
      (max 0 (min 1 ((2 : ℝ) ^ (n + 1 : ℤ) * ((2 : ℝ) ^ (-(n : ℤ)) - t))) * bo.a n) • (b.e n : H) := by
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht
  unfold bessagaCurve
  rw [if_neg (not_le.mpr ht_pos)]
  refine tsum_eq_sum fun n hn => ?_
  have hn_ge : N ≤ n := not_lt.mp (Finset.mem_range.not.mp hn)
  have h2 : (2 : ℝ) ^ (-(n : ℤ)) ≤ (2 : ℝ) ^ (-(N : ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hle : (2 : ℝ) ^ (n + 1 : ℤ) * ((2 : ℝ) ^ (-(n : ℤ)) - t) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [h2.trans ht])
  rw [min_eq_right (hle.trans zero_le_one), max_eq_left hle, zero_mul, zero_smul]

private lemma bessagaCurve_at_pow {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {b : BasicSeq H} (bo : BessagaOmega H b) (N : ℕ) :
    bessagaCurve bo ((2 : ℝ) ^ (-(N : ℤ))) = ∑ k ∈ Finset.range N, bo.a k • (b.e k : H) := by
  rw [bessagaCurve_fin bo N (le_refl _)]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn_lt : n + 1 ≤ N := Finset.mem_range.mp hn
  have h2 : (2 : ℝ) ^ (-(N : ℤ)) ≤ (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hpow : (2 : ℝ) ^ (n + 1 : ℤ) * ((2 : ℝ) ^ (-(n : ℤ)) - (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))) = 1 := by
    rw [mul_sub, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
    rw [show (n + 1 : ℤ) + -(n : ℤ) = 1 by ring,
        show (n + 1 : ℤ) + -((n + 1 : ℕ) : ℤ) = 0 by push_cast; ring]
    norm_num
  have hge : 1 ≤ (2 : ℝ) ^ (n + 1 : ℤ) * ((2 : ℝ) ^ (-(n : ℤ)) - (2 : ℝ) ^ (-(N : ℤ))) := by
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1 : ℤ) := by positivity
    calc (1 : ℝ) = _ := hpow.symm
      _ ≤ (2 : ℝ) ^ (n + 1 : ℤ) * ((2 : ℝ) ^ (-(n : ℤ)) - (2 : ℝ) ^ (-(N : ℤ))) := by gcongr
  rw [min_eq_left hge, max_eq_right zero_le_one, one_mul]

private lemma bessagaCurve_ge_one {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {b : BasicSeq H} (bo : BessagaOmega H b) {t : ℝ} (ht : 1 ≤ t) :
    bessagaCurve bo t = 0 := by
  simpa using bessagaCurve_fin bo 0 (by simpa using ht)

private lemma bessagaCurve_contOn {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {b : BasicSeq H} (bo : BessagaOmega H b) :
    ContinuousOn (bessagaCurve bo) (Set.Ioi 0) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  rintro ⟨t, ht⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one ht (by norm_num : (1 : ℝ) / 2 < 1)
  have h2N : (2 : ℝ) ^ (-(N : ℤ)) < t := by
    simpa [inv_zpow, zpow_natCast, one_div] using hN
  let g_fin : Set.Ioi (0 : ℝ) → H := fun u => ∑ n ∈ Finset.range N,
    (max 0 (min 1 ((2 : ℝ) ^ (n + 1 : ℤ) * ((2 : ℝ) ^ (-(n : ℤ)) - u.1))) * bo.a n) • (b.e n : H)
  have hg_cont : Continuous g_fin :=
    continuous_finsetSum _ fun n _ => by fun_prop
  have hev : (Set.Ioi (0 : ℝ)).domRestrict (bessagaCurve bo) =ᶠ[nhds ⟨t, ht⟩] g_fin := by
    have hopen : IsOpen { u : Set.Ioi (0 : ℝ) | (2 : ℝ) ^ (-(N : ℤ)) < u.1 } :=
      isOpen_lt continuous_const continuous_subtype_val
    filter_upwards [hopen.mem_nhds h2N] with u hu
    exact bessagaCurve_fin bo N (le_of_lt hu)
  exact hg_cont.continuousAt.congr hev.symm

private lemma bessagaCurve_lip {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {b : BasicSeq H} (bo : BessagaOmega H b) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    bo.ω (bessagaCurve bo s - bessagaCurve bo t) ≤ (1 / 2 : ℝ) * |s - t| := by
  obtain ⟨Ns, hNs⟩ := exists_pow_lt_of_lt_one hs (by norm_num : (1 : ℝ) / 2 < 1)
  obtain ⟨Nt, hNt⟩ := exists_pow_lt_of_lt_one ht (by norm_num : (1 : ℝ) / 2 < 1)
  let N := max Ns Nt
  have h2s : (2 : ℝ) ^ (-(N : ℤ)) ≤ s := by
    have h1 : (2 : ℝ) ^ (-(N : ℤ)) ≤ (2 : ℝ) ^ (-(Ns : ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℝ) ^ (-(Ns : ℤ)) < s := by simpa [inv_zpow, zpow_natCast, one_div] using hNs
    exact h1.trans h2.le
  have h2t : (2 : ℝ) ^ (-(N : ℤ)) ≤ t := by
    have h1 : (2 : ℝ) ^ (-(N : ℤ)) ≤ (2 : ℝ) ^ (-(Nt : ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℝ) ^ (-(Nt : ℤ)) < t := by simpa [inv_zpow, zpow_natCast, one_div] using hNt
    exact h1.trans h2.le
  let ψ : ℕ → ℝ → ℝ := fun n u => max 0 (min 1 ((2 : ℝ) ^ (n + 1 : ℤ) * ((2 : ℝ) ^ (-(n : ℤ)) - u)))
  rw [bessagaCurve_fin bo N h2s, bessagaCurve_fin bo N h2t, ← Finset.sum_sub_distrib]
  have hsum_eq : ∑ n ∈ Finset.range N, ((ψ n s * bo.a n) • (b.e n : H) - (ψ n t * bo.a n) • (b.e n : H)) =
      ∑ n ∈ Finset.range N, ((ψ n s - ψ n t) * bo.a n) • (b.e n : H) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← sub_smul]; ring_nf
  rw [hsum_eq]
  have hω_fin : ∀ (S : Finset ℕ) (d : ℕ → H), bo.ω (∑ n ∈ S, d n) ≤ ∑ n ∈ S, bo.ω (d n) := by
    intro S d
    classical
    induction S using Finset.induction_on with
    | empty =>
      simp
      have h0 := bo.hω_le_norm 0
      rw [norm_zero] at h0
      exact h0
    | @insert i S hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (bo.hω_add _ _).trans (add_le_add (le_refl _) ih)
  have hψ_lip : ∀ n, |ψ n s - ψ n t| ≤ (2 : ℝ) ^ (n + 1 : ℤ) * |s - t| := fun n => by
    refine (abs_clamp_sub_le _ _).trans ?_
    have hmul : (2 : ℝ) ^ (n + 1 : ℤ) * ((2 : ℝ) ^ (-(n : ℤ)) - s) -
        (2 : ℝ) ^ (n + 1 : ℤ) * ((2 : ℝ) ^ (-(n : ℤ)) - t) =
        -(2 : ℝ) ^ (n + 1 : ℤ) * (s - t) := by ring
    rw [hmul, abs_mul, abs_neg, abs_of_pos (by positivity)]
  calc bo.ω (∑ n ∈ Finset.range N, ((ψ n s - ψ n t) * bo.a n) • (b.e n : H))
      ≤ ∑ n ∈ Finset.range N, bo.ω (((ψ n s - ψ n t) * bo.a n) • (b.e n : H)) := hω_fin _ _
    _ = ∑ n ∈ Finset.range N, |(ψ n s - ψ n t) * bo.a n| * bo.ω (b.e n : H) := by
        refine Finset.sum_congr rfl fun n _ => bo.hω_smul _ _
    _ ≤ ∑ n ∈ Finset.range N, (bo.c n * bo.a n * |ψ n s - ψ n t|) := by
        refine Finset.sum_le_sum fun n _ => ?_
        have habs : |(ψ n s - ψ n t) * bo.a n| = |ψ n s - ψ n t| * bo.a n := by
          rw [abs_mul, abs_of_pos (bo.ha_pos n)]
        rw [habs]
        calc |ψ n s - ψ n t| * bo.a n * bo.ω (b.e n : H)
            ≤ |ψ n s - ψ n t| * bo.a n * bo.c n :=
              mul_le_mul_of_nonneg_left (bo.hω_e n) (mul_nonneg (abs_nonneg _) (bo.ha_pos n).le)
          _ = bo.c n * bo.a n * |ψ n s - ψ n t| := by ring
    _ ≤ ∑ n ∈ Finset.range N, ((2 : ℝ) ^ (-(2 * n + 4 : ℤ)) * ((2 : ℝ) ^ (n + 1 : ℤ) * |s - t|)) := by
        refine Finset.sum_le_sum fun n _ => ?_
        have hc_pos' : 0 ≤ bo.c n * bo.a n := mul_nonneg (bo.hc_pos n).le (bo.ha_pos n).le
        calc bo.c n * bo.a n * |ψ n s - ψ n t|
            ≤ (2 : ℝ) ^ (-(2 * n + 4 : ℤ)) * |ψ n s - ψ n t| := by gcongr; exact bo.hca_le n
          _ ≤ (2 : ℝ) ^ (-(2 * n + 4 : ℤ)) * ((2 : ℝ) ^ (n + 1 : ℤ) * |s - t|) := by
              gcongr; exact hψ_lip n
    _ = (∑ n ∈ Finset.range N, (2 : ℝ) ^ (-(n + 3 : ℤ))) * |s - t| := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ => ?_
        have hz : (2 : ℝ) ^ (-(2 * n + 4 : ℤ)) * (2 : ℝ) ^ (n + 1 : ℤ) = (2 : ℝ) ^ (-(n + 3 : ℤ)) := by
          rw [← zpow_add₀ (by norm_num)]; congr 1; ring
        rw [← mul_assoc, hz]
    _ ≤ (1 / 4 : ℝ) * |s - t| := by
        have hq := geom_tail_quarter 0 N
        rw [Nat.Ico_zero_eq_range] at hq
        gcongr
    _ ≤ (1 / 2 : ℝ) * |s - t| := by gcongr; norm_num

private def mkPointDeletingHomeo {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {b : BasicSeq H} (bo : BessagaOmega H b) :
    { w : H // w ≠ 0 } ≃ₜ H :=
  let seqF (y : H) (n : ℕ) : ℝ := bo.ω (y + bessagaCurve bo ((2 : ℝ) ^ (-(n : ℤ))))
  have hseq_cauchy : ∀ y : H, CauchySeq (seqF y) := fun y => by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 : ℝ) / 2 < 1)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    have hdiff : |seqF y m - seqF y n| ≤ (1 / 2 : ℝ) * |(2 : ℝ) ^ (-(m : ℤ)) - (2 : ℝ) ^ (-(n : ℤ))| :=
      (bω_sub_abs bo _ _).trans (by
        have heq : (y + bessagaCurve bo ((2 : ℝ) ^ (-(m : ℤ)))) -
            (y + bessagaCurve bo ((2 : ℝ) ^ (-(n : ℤ)))) =
            bessagaCurve bo ((2 : ℝ) ^ (-(m : ℤ))) - bessagaCurve bo ((2 : ℝ) ^ (-(n : ℤ))) := by abel
        rw [heq]; exact bessagaCurve_lip bo (by positivity) (by positivity))
    have hpow_m : (2 : ℝ) ^ (-(m : ℤ)) ≤ (2 : ℝ) ^ (-(N : ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hpow_n : (2 : ℝ) ^ (-(n : ℤ)) ≤ (2 : ℝ) ^ (-(N : ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hgap : |(2 : ℝ) ^ (-(m : ℤ)) - (2 : ℝ) ^ (-(n : ℤ))| ≤ (2 : ℝ) ^ (-(N : ℤ)) := by
      rw [abs_le]
      constructor <;> linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-(m : ℤ)) by positivity,
        show (0 : ℝ) ≤ (2 : ℝ) ^ (-(n : ℤ)) by positivity]
    have h2N_lt : (2 : ℝ) ^ (-(N : ℤ)) < ε := by simpa [inv_zpow, zpow_natCast, one_div] using hN
    calc |seqF y m - seqF y n| ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(N : ℤ)) :=
          hdiff.trans (mul_le_mul_of_nonneg_left hgap (by norm_num))
      _ < ε := by linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-(N : ℤ)) by positivity]
  let L0 (y : H) : ℝ := (cauchySeq_tendsto_of_complete (hseq_cauchy y)).choose
  have hL0_tend : ∀ y : H, Filter.Tendsto (seqF y) Filter.atTop (nhds (L0 y)) := fun y =>
    (cauchySeq_tendsto_of_complete (hseq_cauchy y)).choose_spec
  have hL0_pos : ∀ y : H, 0 < L0 y := fun y => by
    have hnonneg : 0 ≤ L0 y := ge_of_tendsto (hL0_tend y) (Filter.Eventually.of_forall fun n => bo.hω_nonneg _)
    rcases lt_or_eq_of_le hnonneg with hpos | heq0
    · exact hpos
    · exfalso
      apply bo.hno_limit (-y)
      have hseq_eq : (fun n => bo.ω ((∑ k ∈ Finset.range n, bo.a k • (b.e k : H)) - (-y))) = seqF y := by
        ext n
        dsimp only [seqF]
        rw [bessagaCurve_at_pow bo n, sub_neg_eq_add, add_comm]
      rw [hseq_eq, heq0]
      exact hL0_tend y
  let G (y : H) (t : Set.Ici (0 : ℝ)) : Set.Ici (0 : ℝ) :=
    if ht : 0 < t.1 then ⟨bo.ω (y + bessagaCurve bo t.1), bo.hω_nonneg _⟩ else ⟨L0 y, (hL0_pos y).le⟩
  have hG_lip : ∀ (y : H) (t₁ t₂ : Set.Ici (0 : ℝ)),
      dist (G y t₁) (G y t₂) ≤ (1 / 2 : ℝ) * dist t₁ t₂ := by
    intro y ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
    change |((G y ⟨t₁, ht₁⟩).1) - ((G y ⟨t₂, ht₂⟩).1)| ≤ (1 / 2 : ℝ) * |t₁ - t₂|
    by_cases h1 : 0 < t₁ <;> by_cases h2 : 0 < t₂
    · simp only [G, dif_pos h1, dif_pos h2]
      refine (bω_sub_abs bo _ _).trans ?_
      have heq : (y + bessagaCurve bo t₁) - (y + bessagaCurve bo t₂) = bessagaCurve bo t₁ - bessagaCurve bo t₂ := by abel
      rw [heq]; exact bessagaCurve_lip bo h1 h2
    · have ht2_0 : t₂ = 0 := le_antisymm (not_lt.mp h2) ht₂
      subst ht2_0
      simp only [G, dif_pos h1, dif_neg (lt_irrefl (0 : ℝ)), sub_zero]
      have hbd : ∀ n : ℕ, |bo.ω (y + bessagaCurve bo t₁) - seqF y n| ≤ (1 / 2 : ℝ) * |t₁ - (2 : ℝ) ^ (-(n : ℤ))| :=
        fun n => (bω_sub_abs bo _ _).trans (by
          have heq : (y + bessagaCurve bo t₁) - (y + bessagaCurve bo ((2 : ℝ) ^ (-(n : ℤ)))) =
              bessagaCurve bo t₁ - bessagaCurve bo ((2 : ℝ) ^ (-(n : ℤ))) := by abel
          rw [heq]; exact bessagaCurve_lip bo h1 (by positivity))
      have htend_rhs : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) * |t₁ - (2 : ℝ) ^ (-(n : ℤ))|)
          Filter.atTop (nhds ((1 / 2 : ℝ) * |t₁ - 0|)) := by
        refine Filter.Tendsto.const_mul _ (continuous_abs.continuousAt.tendsto.comp (tendsto_const_nhds.sub ?_))
        simpa [inv_zpow, zpow_natCast, one_div] using tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1)
      have htend_lhs : Filter.Tendsto (fun n : ℕ => |bo.ω (y + bessagaCurve bo t₁) - seqF y n|)
          Filter.atTop (nhds |bo.ω (y + bessagaCurve bo t₁) - L0 y|) :=
        continuous_abs.continuousAt.tendsto.comp (tendsto_const_nhds.sub (hL0_tend y))
      simpa [sub_zero, abs_of_pos h1] using le_of_tendsto_of_tendsto' htend_lhs htend_rhs hbd
    · have ht1_0 : t₁ = 0 := le_antisymm (not_lt.mp h1) ht₁
      subst ht1_0
      simp only [G, dif_neg (lt_irrefl (0 : ℝ)), dif_pos h2, zero_sub, abs_neg]
      have hbd : ∀ n : ℕ, |seqF y n - bo.ω (y + bessagaCurve bo t₂)| ≤ (1 / 2 : ℝ) * |(2 : ℝ) ^ (-(n : ℤ)) - t₂| :=
        fun n => (bω_sub_abs bo _ _).trans (by
          have heq : (y + bessagaCurve bo ((2 : ℝ) ^ (-(n : ℤ)))) - (y + bessagaCurve bo t₂) =
              bessagaCurve bo ((2 : ℝ) ^ (-(n : ℤ))) - bessagaCurve bo t₂ := by abel
          rw [heq]; exact bessagaCurve_lip bo (by positivity) h2)
      have htend_rhs : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) * |(2 : ℝ) ^ (-(n : ℤ)) - t₂|)
          Filter.atTop (nhds ((1 / 2 : ℝ) * |0 - t₂|)) := by
        refine Filter.Tendsto.const_mul _ (continuous_abs.continuousAt.tendsto.comp ((?_ : Filter.Tendsto _ _ _).sub tendsto_const_nhds))
        simpa [inv_zpow, zpow_natCast, one_div] using tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1)
      have htend_lhs : Filter.Tendsto (fun n : ℕ => |seqF y n - bo.ω (y + bessagaCurve bo t₂)|)
          Filter.atTop (nhds |L0 y - bo.ω (y + bessagaCurve bo t₂)|) :=
        continuous_abs.continuousAt.tendsto.comp ((hL0_tend y).sub tendsto_const_nhds)
      simpa [zero_sub, abs_neg, abs_of_pos h2] using le_of_tendsto_of_tendsto' htend_lhs htend_rhs hbd
    · have ht1_0 : t₁ = 0 := le_antisymm (not_lt.mp h1) ht₁
      have ht2_0 : t₂ = 0 := le_antisymm (not_lt.mp h2) ht₂
      subst ht1_0; subst ht2_0
      simp [G]
  have hG_contr : ∀ y : H, ContractingWith (1 / 2 : NNReal) (G y) := fun y =>
    ⟨by norm_num, LipschitzWith.of_dist_le_mul (hG_lip y)⟩
  let _ : Nonempty (Set.Ici (0 : ℝ)) := ⟨⟨0, Set.mem_Ici.mpr (le_refl 0)⟩⟩
  let _ : CompleteSpace (Set.Ici (0 : ℝ)) := isClosed_Ici.completeSpace_coe
  let τ_sub (y : H) : Set.Ici (0 : ℝ) := (hG_contr y).fixedPoint (G y)
  let τ (y : H) : ℝ := (τ_sub y).1
  have hτ_fixed : ∀ y : H, G y (τ_sub y) = τ_sub y := fun y =>
    (hG_contr y).fixedPoint_isFixedPt
  have hτ_pos : ∀ y : H, 0 < τ y := fun y => by
    rcases lt_or_eq_of_le (show (0 : ℝ) ≤ (τ_sub y).1 from (τ_sub y).2) with hpos | heq0
    · exact hpos
    · exfalso
      have h0 := congr_arg Subtype.val (hτ_fixed y)
      have ht0 : ¬ (0 < (τ_sub y).1) := by linarith
      simp only [G, dif_neg ht0] at h0
      linarith [hL0_pos y]
  have hτ_eq : ∀ y : H, bo.ω (y + bessagaCurve bo (τ y)) = τ y := fun y => by
    have h0 := congr_arg Subtype.val (hτ_fixed y)
    dsimp only [G] at h0
    rw [dif_pos (hτ_pos y)] at h0
    exact h0
  have hτ_lip : ∀ y₁ y₂ : H, |τ y₁ - τ y₂| ≤ 2 * ‖y₁ - y₂‖ := fun y₁ y₂ => by
    have h1 : |τ y₁ - τ y₂| = |bo.ω (y₁ + bessagaCurve bo (τ y₁)) - bo.ω (y₂ + bessagaCurve bo (τ y₂))| := by
      rw [hτ_eq y₁, hτ_eq y₂]
    have h2 : |bo.ω (y₁ + bessagaCurve bo (τ y₁)) - bo.ω (y₂ + bessagaCurve bo (τ y₂))| ≤
        bo.ω (y₁ - y₂) + bo.ω (bessagaCurve bo (τ y₁) - bessagaCurve bo (τ y₂)) := by
      refine (bω_sub_abs bo _ _).trans ?_
      have heq : (y₁ + bessagaCurve bo (τ y₁)) - (y₂ + bessagaCurve bo (τ y₂)) =
          (y₁ - y₂) + (bessagaCurve bo (τ y₁) - bessagaCurve bo (τ y₂)) := by abel
      rw [heq]; exact bo.hω_add _ _
    have h3 : bo.ω (y₁ - y₂) + bo.ω (bessagaCurve bo (τ y₁) - bessagaCurve bo (τ y₂)) ≤
        ‖y₁ - y₂‖ + (1 / 2 : ℝ) * |τ y₁ - τ y₂| :=
      add_le_add (bo.hω_le_norm _) (bessagaCurve_lip bo (hτ_pos y₁) (hτ_pos y₂))
    linarith
  have hτ_cont : Continuous τ :=
    continuous_iff_continuousAt.mpr fun y => Metric.continuousAt_iff.mpr fun ε hε =>
      ⟨ε / 2, half_pos hε, fun {y'} hy' => by
        rw [Real.dist_eq]
        rw [dist_eq_norm] at hy'
        calc |τ y' - τ y| ≤ 2 * ‖y' - y‖ := hτ_lip y' y
          _ < 2 * (ε / 2) := by linarith
          _ = ε := by ring⟩
  { toFun := fun w => w.1 - bessagaCurve bo (bo.ω w.1)
    invFun := fun y => ⟨y + bessagaCurve bo (τ y), fun h0 => by
      have h1 := hτ_eq y
      rw [h0] at h1
      have h00 : bo.ω (0 : H) = 0 := by
        have h1 := bo.hω_le_norm 0
        rw [norm_zero] at h1
        exact le_antisymm h1 (bo.hω_nonneg 0)
      linarith [hτ_pos y]⟩
    left_inv := fun ⟨w, hw⟩ => by
      ext
      have hωw : 0 < bo.ω w := by
        rcases lt_or_eq_of_le (bo.hω_nonneg w) with hp | h0
        · exact hp
        · exact absurd (bo.hω_eq_zero w h0.symm) hw
      let y := w - bessagaCurve bo (bo.ω w)
      have hy_fix : Function.IsFixedPt (G y) ⟨bo.ω w, hωw.le⟩ := by
        show G y ⟨bo.ω w, hωw.le⟩ = ⟨bo.ω w, hωw.le⟩
        ext
        simp only [G, dif_pos hωw]
        congr 1
        dsimp [y]; abel
      have huniq := (hG_contr y).fixedPoint_unique hy_fix
      have hτw : τ y = bo.ω w := congr_arg Subtype.val huniq.symm
      dsimp [y]
      rw [hτw]
      abel
    right_inv := fun y => by
      dsimp only
      rw [hτ_eq y]
      abel
    continuous_toFun := by
      refine continuous_subtype_val.sub ((bessagaCurve_contOn bo).comp_continuous (bo.hω_cont.comp continuous_subtype_val) ?_)
      intro ⟨w, hw⟩
      rcases lt_or_eq_of_le (bo.hω_nonneg w) with hp | h0
      · exact hp
      · exact absurd (bo.hω_eq_zero w h0.symm) hw
    continuous_invFun := by
      refine Continuous.subtype_mk ?_ _
      exact continuous_id.add ((bessagaCurve_contOn bo).comp_continuous hτ_cont fun y => hτ_pos y) }

private lemma bessaga_omega_zero {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {b : BasicSeq H} (bo : BessagaOmega H b) : bo.ω (0 : H) = 0 := by
  have h1 := bo.hω_le_norm 0
  rw [norm_zero] at h1
  exact le_antisymm h1 (bo.hω_nonneg 0)

private lemma bessagaΦ_eq {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {b : BasicSeq H} (bo : BessagaOmega H b) (w : { w : H // w ≠ 0 }) :
    mkPointDeletingHomeo bo w = w.1 - bessagaCurve bo (bo.ω w.1) := rfl

private lemma bessagaΦ_id {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {b : BasicSeq H} (bo : BessagaOmega H b) (w : { w : H // w ≠ 0 }) (hw : 1 ≤ bo.ω w.1) :
    mkPointDeletingHomeo bo w = w.1 := by
  rw [bessagaΦ_eq bo w, bessagaCurve_ge_one bo hw, sub_zero]

private lemma bessagaΦ_symm_id {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {b : BasicSeq H} (bo : BessagaOmega H b) {y : H} (hy : 1 ≤ bo.ω y) :
    (mkPointDeletingHomeo bo).symm y = ⟨y, fun h0 => by
      have h00 := bessaga_omega_zero bo
      rw [h0, h00] at hy
      linarith⟩ := by
  refine (mkPointDeletingHomeo bo).injective ?_
  rw [(mkPointDeletingHomeo bo).apply_symm_apply]
  exact (bessagaΦ_id bo ⟨y, fun h0 => by
    have h00 := bessaga_omega_zero bo
    rw [h0, h00] at hy
    linarith⟩ hy).symm

private def bessagaPairNorm {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {b : BasicSeq H} (bo : BessagaOmega H b) (z : H × ℝ) : ℝ :=
  Real.sqrt (bo.ω z.1 ^ 2 + z.2 ^ 2)

private lemma bessagaPairNorm_zero {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {b : BasicSeq H} (bo : BessagaOmega H b) : bessagaPairNorm bo (0 : H × ℝ) = 0 := by
  simp [bessagaPairNorm, bessaga_omega_zero bo]

private lemma bessagaPairNorm_pos {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {b : BasicSeq H} (bo : BessagaOmega H b) {z : H × ℝ} (hz : z ≠ 0) :
    0 < bessagaPairNorm bo z := by
  rcases z with ⟨y, t⟩
  dsimp [bessagaPairNorm]
  refine Real.sqrt_pos.mpr ?_
  by_cases ht : t = 0
  · have hy : y ≠ 0 := fun hy0 => hz (by ext <;> simp [hy0, ht])
    have hωy : 0 < bo.ω y :=
      lt_of_le_of_ne (bo.hω_nonneg y) (fun h0 => hy (bo.hω_eq_zero y h0.symm))
    positivity
  · positivity

private lemma bessagaPairNorm_smul {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {b : BasicSeq H} (bo : BessagaOmega H b) (r : ℝ) (z : H × ℝ) :
    bessagaPairNorm bo (r • z) = |r| * bessagaPairNorm bo z := by
  rcases z with ⟨y, t⟩
  dsimp [bessagaPairNorm, Prod.smul_fst, Prod.smul_snd]
  rw [bo.hω_smul r y]
  have heq : (|r| * bo.ω y) ^ 2 + (r * t) ^ 2 = |r| ^ 2 * (bo.ω y ^ 2 + t ^ 2) := by
    rw [mul_pow, mul_pow, sq_abs]; ring
  rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg r)]

private lemma bessagaPairNorm_cont {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {b : BasicSeq H} (bo : BessagaOmega H b) : Continuous (bessagaPairNorm bo) :=
  Continuous.sqrt (((bo.hω_cont.comp continuous_fst).pow 2).add (continuous_snd.pow 2))

private abbrev BessagaSphere {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {b : BasicSeq H} (bo : BessagaOmega H b) :=
  { z : H × ℝ // bessagaPairNorm bo z = 1 }

private def bessagaNorth {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {b : BasicSeq H} (bo : BessagaOmega H b) : BessagaSphere bo :=
  ⟨(0, 1), by simp [bessagaPairNorm, bessaga_omega_zero bo]⟩

private def bessagaSouth {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {b : BasicSeq H} (bo : BessagaOmega H b) : BessagaSphere bo :=
  ⟨(0, -1), by simp [bessagaPairNorm, bessaga_omega_zero bo]⟩

private lemma bessagaNS_ne {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {b : BasicSeq H} (bo : BessagaOmega H b) : bessagaNorth bo ≠ bessagaSouth bo := by
  intro h
  have := congr_arg (fun z : BessagaSphere bo => z.1.2) h
  norm_num [bessagaNorth, bessagaSouth] at this

private lemma bessagaSphere_sq {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {b : BasicSeq H} (bo : BessagaOmega H b) (z : BessagaSphere bo) :
    bo.ω z.1.1 ^ 2 + z.1.2 ^ 2 = 1 := by
  rcases z with ⟨⟨y, t⟩, hz⟩
  have := congr_arg (fun r : ℝ => r ^ 2) hz
  dsimp [bessagaPairNorm] at this
  rwa [Real.sq_sqrt (by positivity), one_pow] at this

private lemma bessagaSphere_snd_le {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {b : BasicSeq H} (bo : BessagaOmega H b) (z : BessagaSphere bo) : |z.1.2| ≤ 1 := by
  have ht2 : z.1.2 ^ 2 ≤ 1 := by linarith [bessagaSphere_sq bo z, sq_nonneg (bo.ω z.1.1)]
  rw [← sq_abs] at ht2
  nlinarith [abs_nonneg z.1.2]

private lemma bessagaSphere_eq_north {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {b : BasicSeq H} (bo : BessagaOmega H b) (z : BessagaSphere bo) (ht : z.1.2 = 1) :
    z = bessagaNorth bo := by
  have hsq := bessagaSphere_sq bo z
  rw [ht, one_pow] at hsq
  have hy0 : z.1.1 = 0 := bo.hω_eq_zero z.1.1
    (by nlinarith [sq_nonneg (bo.ω z.1.1), bo.hω_nonneg z.1.1])
  ext <;> simp [bessagaNorth, hy0, ht]

private lemma bessagaSphere_eq_south {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {b : BasicSeq H} (bo : BessagaOmega H b) (z : BessagaSphere bo) (ht : z.1.2 = -1) :
    z = bessagaSouth bo := by
  have hsq := bessagaSphere_sq bo z
  rw [ht] at hsq
  have hy0 : z.1.1 = 0 := bo.hω_eq_zero z.1.1
    (by nlinarith [sq_nonneg (bo.ω z.1.1), bo.hω_nonneg z.1.1])
  ext <;> simp [bessagaSouth, hy0, ht]

private def radialSphereEquiv {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {b : BasicSeq H} (bo : BessagaOmega H b) (eH : E ≃L[ℝ] H × ℝ) :
    Metric.sphere (0 : E) 1 ≃ₜ BessagaSphere bo where
  toFun := fun x =>
    have hx0 : x.1 ≠ 0 := fun h0 => by have := x.2; simp [h0] at this
    have hex0 : eH x.1 ≠ 0 := fun h0 => hx0 (eH.injective (by simpa using h0))
    have hpos : 0 < bessagaPairNorm bo (eH x.1) := bessagaPairNorm_pos bo hex0
    ⟨(bessagaPairNorm bo (eH x.1))⁻¹ • eH x.1, by
      rw [bessagaPairNorm_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']⟩
  invFun := fun z =>
    have hz0 : z.1 ≠ 0 := fun h0 => by
      have : bessagaPairNorm bo z.1 = 0 := by rw [h0]; exact bessagaPairNorm_zero bo
      linarith [z.2]
    have hn : 0 < ‖eH.symm z.1‖ :=
      norm_pos_iff.mpr fun h0 => hz0 (by simpa using congr_arg eH h0)
    ⟨‖eH.symm z.1‖⁻¹ • eH.symm z.1, by simp [norm_smul, inv_mul_cancel₀ hn.ne']⟩
  left_inv := fun ⟨x, hx⟩ => by
    ext
    dsimp only
    have hx_norm : ‖x‖ = 1 := by simpa using hx
    have hx0 : x ≠ 0 := fun h0 => by simp [h0] at hx_norm
    have hpos : 0 < bessagaPairNorm bo (eH x) :=
      bessagaPairNorm_pos bo fun h0 => hx0 (eH.injective (by simpa using h0))
    have h1 : eH.symm ((bessagaPairNorm bo (eH x))⁻¹ • eH x) =
        (bessagaPairNorm bo (eH x))⁻¹ • x := by
      rw [map_smul, ContinuousLinearEquiv.symm_apply_apply]
    rw [h1, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hpos).le, hx_norm, mul_one,
      inv_inv, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  right_inv := fun ⟨z, hz⟩ => by
    apply Subtype.ext
    dsimp only
    have hz0 : z ≠ 0 := fun h0 => by
      have : bessagaPairNorm bo z = 0 := by rw [h0]; exact bessagaPairNorm_zero bo
      linarith
    have hpos : 0 < ‖eH.symm z‖ :=
      norm_pos_iff.mpr fun h0 => hz0 (by simpa using congr_arg eH h0)
    have h1 : eH (‖eH.symm z‖⁻¹ • eH.symm z) = ‖eH.symm z‖⁻¹ • z := by
      rw [map_smul, ContinuousLinearEquiv.apply_symm_apply]
    rw [h1, bessagaPairNorm_smul, abs_of_pos (inv_pos.mpr hpos), hz, mul_one,
      inv_inv, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.smul (Continuous.inv₀
      (f := fun x : Metric.sphere (0 : E) 1 => bessagaPairNorm bo (eH x.1))
      ((bessagaPairNorm_cont bo).comp (eH.continuous.comp continuous_subtype_val)) fun x => ?_)
      (eH.continuous.comp continuous_subtype_val)
    have hx0 : x.1 ≠ 0 := fun h0 => by have := x.2; simp [h0] at this
    exact (bessagaPairNorm_pos bo fun h0 => hx0 (eH.injective (by simpa using h0))).ne'
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.smul (Continuous.inv₀
      (f := fun z : BessagaSphere bo => ‖eH.symm z.1‖)
      (continuous_norm.comp (eH.symm.continuous.comp continuous_subtype_val)) fun z => ?_)
      (eH.symm.continuous.comp continuous_subtype_val)
    have hz0 : z.1 ≠ 0 := fun h0 => by
      have : bessagaPairNorm bo z.1 = 0 := by rw [h0]; exact bessagaPairNorm_zero bo
      linarith [z.2]
    exact norm_ne_zero_iff.mpr fun h0 => hz0 (by simpa using congr_arg eH h0)

private def stereoNorthEquiv {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {b : BasicSeq H} (bo : BessagaOmega H b) :
    { z : BessagaSphere bo // z ≠ bessagaNorth bo } ≃ₜ H where
  toFun := fun ⟨z, _⟩ => (1 - z.1.2)⁻¹ • z.1.1
  invFun := fun w =>
    let d : ℝ := bo.ω w ^ 2 + 1
    have hd : 0 < d := add_pos_of_nonneg_of_pos (sq_nonneg _) zero_lt_one
    ⟨⟨((2 / d) • w, (bo.ω w ^ 2 - 1) / d), by
      dsimp [bessagaPairNorm]
      rw [bo.hω_smul, abs_of_pos (div_pos (by norm_num) hd)]
      have heq : ((2 / d) * bo.ω w) ^ 2 + ((bo.ω w ^ 2 - 1) / d) ^ 2 = 1 := by
        field_simp [d]; ring
      rw [heq, Real.sqrt_one]⟩, fun h => by
      have := congr_arg (fun z : BessagaSphere bo => z.1.2) h
      have h1 : (bo.ω w ^ 2 - 1) / d = 1 := by simpa [bessagaNorth] using this
      rw [div_eq_iff hd.ne'] at h1
      linarith⟩
  left_inv := fun ⟨⟨⟨y, t⟩, hz⟩, hne⟩ => by
    have ht_ne : 1 - t ≠ 0 := fun h0 => hne (bessagaSphere_eq_north bo ⟨⟨y, t⟩, hz⟩ (by linarith))
    have hsq := bessagaSphere_sq bo ⟨⟨y, t⟩, hz⟩
    have ht_pos : 0 < 1 - t :=
      lt_of_le_of_ne (sub_nonneg.mpr (abs_le.mp (bessagaSphere_snd_le bo ⟨⟨y, t⟩, hz⟩)).2) (Ne.symm ht_ne)
    have hd_eq : bo.ω ((1 - t)⁻¹ • y) ^ 2 + 1 = 2 / (1 - t) := by
      rw [bo.hω_smul, abs_of_pos (inv_pos.mpr ht_pos), mul_pow, inv_pow]
      have hy2 : bo.ω y ^ 2 = 1 - t ^ 2 := by linarith
      rw [hy2]; field_simp [ht_ne.symm]; ring
    ext
    · change (2 / (bo.ω ((1 - t)⁻¹ • y) ^ 2 + 1)) • (1 - t)⁻¹ • y = y
      rw [hd_eq, smul_smul]
      have hc : 2 / (2 / (1 - t)) * (1 - t)⁻¹ = 1 := by field_simp [ht_ne]
      rw [hc, one_smul]
    · change (bo.ω ((1 - t)⁻¹ • y) ^ 2 - 1) / (bo.ω ((1 - t)⁻¹ • y) ^ 2 + 1) = t
      have hω2 : bo.ω ((1 - t)⁻¹ • y) ^ 2 = 2 / (1 - t) - 1 := by linarith [hd_eq]
      rw [hd_eq, hω2]; field_simp [ht_ne]; ring
  right_inv := fun w => by
    dsimp only
    have hd : 0 < bo.ω w ^ 2 + 1 := add_pos_of_nonneg_of_pos (sq_nonneg _) zero_lt_one
    have hc : 1 - (bo.ω w ^ 2 - 1) / (bo.ω w ^ 2 + 1) = 2 / (bo.ω w ^ 2 + 1) := by
      field_simp [hd.ne']; ring
    rw [hc, smul_smul, inv_mul_cancel₀ (div_pos (by norm_num) hd).ne', one_smul]
  continuous_toFun := by
    refine Continuous.smul ?_ (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))
    refine Continuous.inv₀ (continuous_const.sub (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))) ?_
    rintro ⟨z, hz⟩ h0
    exact hz (bessagaSphere_eq_north bo z (by linarith))
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine Continuous.prodMk ?_ ?_
    · exact (continuous_const.div ((bo.hω_cont.pow 2).add continuous_const)
        (fun w => ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) zero_lt_one))).smul continuous_id
    · exact ((bo.hω_cont.pow 2).sub continuous_const).div ((bo.hω_cont.pow 2).add continuous_const)
        (fun w => ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) zero_lt_one))

private def stereoSouthEquiv {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {b : BasicSeq H} (bo : BessagaOmega H b) :
    { z : BessagaSphere bo // z ≠ bessagaSouth bo } ≃ₜ H where
  toFun := fun ⟨z, _⟩ => (1 + z.1.2)⁻¹ • z.1.1
  invFun := fun w =>
    let d : ℝ := bo.ω w ^ 2 + 1
    have hd : 0 < d := add_pos_of_nonneg_of_pos (sq_nonneg _) zero_lt_one
    ⟨⟨((2 / d) • w, (1 - bo.ω w ^ 2) / d), by
      dsimp [bessagaPairNorm]
      rw [bo.hω_smul, abs_of_pos (div_pos (by norm_num) hd)]
      have heq : ((2 / d) * bo.ω w) ^ 2 + ((1 - bo.ω w ^ 2) / d) ^ 2 = 1 := by
        field_simp [d]; ring
      rw [heq, Real.sqrt_one]⟩, fun h => by
      have := congr_arg (fun z : BessagaSphere bo => z.1.2) h
      have h1 : (1 - bo.ω w ^ 2) / d = -1 := by simpa [bessagaSouth] using this
      rw [div_eq_iff hd.ne'] at h1
      linarith⟩
  left_inv := fun ⟨⟨⟨y, t⟩, hz⟩, hne⟩ => by
    have ht_ne : 1 + t ≠ 0 := fun h0 => hne (bessagaSphere_eq_south bo ⟨⟨y, t⟩, hz⟩ (by linarith))
    have hsq := bessagaSphere_sq bo ⟨⟨y, t⟩, hz⟩
    have ht_pos : 0 < 1 + t :=
      lt_of_le_of_ne (by linarith [(abs_le.mp (bessagaSphere_snd_le bo ⟨⟨y, t⟩, hz⟩)).1]) (Ne.symm ht_ne)
    have hd_eq : bo.ω ((1 + t)⁻¹ • y) ^ 2 + 1 = 2 / (1 + t) := by
      rw [bo.hω_smul, abs_of_pos (inv_pos.mpr ht_pos), mul_pow, inv_pow]
      have hy2 : bo.ω y ^ 2 = 1 - t ^ 2 := by linarith
      rw [hy2]; field_simp [ht_ne.symm]; ring
    ext
    · change (2 / (bo.ω ((1 + t)⁻¹ • y) ^ 2 + 1)) • (1 + t)⁻¹ • y = y
      rw [hd_eq, smul_smul]
      have hc : 2 / (2 / (1 + t)) * (1 + t)⁻¹ = 1 := by field_simp [ht_ne]
      rw [hc, one_smul]
    · change (1 - bo.ω ((1 + t)⁻¹ • y) ^ 2) / (bo.ω ((1 + t)⁻¹ • y) ^ 2 + 1) = t
      have hω2 : bo.ω ((1 + t)⁻¹ • y) ^ 2 = 2 / (1 + t) - 1 := by linarith [hd_eq]
      rw [hd_eq, hω2]; field_simp [ht_ne]; ring
  right_inv := fun w => by
    change (1 + (1 - bo.ω w ^ 2) / (bo.ω w ^ 2 + 1))⁻¹ • (2 / (bo.ω w ^ 2 + 1)) • w = w
    have hd : 0 < bo.ω w ^ 2 + 1 := add_pos_of_nonneg_of_pos (sq_nonneg _) zero_lt_one
    have hc : 1 + (1 - bo.ω w ^ 2) / (bo.ω w ^ 2 + 1) = 2 / (bo.ω w ^ 2 + 1) := by
      field_simp [hd.ne']; ring
    rw [hc, smul_smul, inv_mul_cancel₀ (div_pos (by norm_num) hd).ne', one_smul]
  continuous_toFun := by
    refine Continuous.smul ?_ (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))
    refine Continuous.inv₀ (continuous_const.add (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))) ?_
    rintro ⟨z, hz⟩ h0
    exact hz (bessagaSphere_eq_south bo z (by linarith))
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine Continuous.prodMk ?_ ?_
    · exact (continuous_const.div ((bo.hω_cont.pow 2).add continuous_const)
        (fun w => ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) zero_lt_one))).smul continuous_id
    · exact (continuous_const.sub (bo.hω_cont.pow 2)).div ((bo.hω_cont.pow 2).add continuous_const)
        (fun w => ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) zero_lt_one))

private lemma stereoSouth_north {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {b : BasicSeq H} (bo : BessagaOmega H b) :
    stereoSouthEquiv bo ⟨bessagaNorth bo, bessagaNS_ne bo⟩ = 0 := by
  simp [stereoSouthEquiv, bessagaNorth]

private lemma stereoSouth_zero_iff {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {b : BasicSeq H} (bo : BessagaOmega H b) (z : { z : BessagaSphere bo // z ≠ bessagaSouth bo }) :
    stereoSouthEquiv bo z = 0 ↔ z.1 = bessagaNorth bo := by
  rcases z with ⟨z, hzs⟩
  constructor
  · intro h0
    have h1 := congr_arg (stereoSouthEquiv bo).symm h0
    rw [(stereoSouthEquiv bo).symm_apply_apply, ← stereoSouth_north bo,
      (stereoSouthEquiv bo).symm_apply_apply] at h1
    exact congr_arg Subtype.val h1
  · intro hpn
    have : (⟨z, hzs⟩ : { z : BessagaSphere bo // z ≠ bessagaSouth bo }) =
        ⟨bessagaNorth bo, bessagaNS_ne bo⟩ := Subtype.ext hpn
    rw [this, stereoSouth_north bo]

private lemma stereoSouth_le_zero {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {b : BasicSeq H} (bo : BessagaOmega H b) (z : { z : BessagaSphere bo // z ≠ bessagaSouth bo })
    (ht : z.1.1.2 ≤ 0) : 1 ≤ bo.ω (stereoSouthEquiv bo z) := by
  rcases z with ⟨⟨⟨y, t⟩, hz⟩, hzs⟩
  have hsq := bessagaSphere_sq bo ⟨⟨y, t⟩, hz⟩
  have ht_pos : 0 < 1 + t :=
    lt_of_le_of_ne (by linarith [(abs_le.mp (bessagaSphere_snd_le bo ⟨⟨y, t⟩, hz⟩)).1])
      (fun h0 => hzs (bessagaSphere_eq_south bo ⟨⟨y, t⟩, hz⟩ (by linarith)))
  have hsq2 : bo.ω (stereoSouthEquiv bo ⟨⟨⟨y, t⟩, hz⟩, hzs⟩) ^ 2 = (1 - t ^ 2) / (1 + t) ^ 2 := by
    dsimp [stereoSouthEquiv]
    rw [bo.hω_smul, abs_of_pos (inv_pos.mpr ht_pos), mul_pow, inv_pow,
      show bo.ω y ^ 2 = 1 - t ^ 2 by linarith, div_eq_mul_inv]
    ring
  have h12 : (1 - t ^ 2) / (1 + t) ^ 2 = (1 - t) / (1 + t) := by
    have : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
    rw [this, sq, mul_div_mul_right _ _ ht_pos.ne']
  have hge1 : 1 ≤ (1 - t) / (1 + t) := by rw [le_div_iff₀ ht_pos]; linarith
  have hsq1 : 1 ≤ bo.ω (stereoSouthEquiv bo ⟨⟨⟨y, t⟩, hz⟩, hzs⟩) ^ 2 := by linarith
  nlinarith [bo.hω_nonneg (stereoSouthEquiv bo ⟨⟨⟨y, t⟩, hz⟩, hzs⟩)]

private def stereoGlueFun {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {b : BasicSeq H} (bo : BessagaOmega H b)
    (u : { z : BessagaSphere bo // z ≠ bessagaNorth bo }) : BessagaSphere bo := by
  classical
  exact if hu : u.1 = bessagaSouth bo then bessagaSouth bo
    else ((stereoSouthEquiv bo).symm (mkPointDeletingHomeo bo
      ⟨stereoSouthEquiv bo ⟨u.1, hu⟩, fun h0 => u.2 ((stereoSouth_zero_iff bo ⟨u.1, hu⟩).mp h0)⟩)).1

private def stereoGlueInv {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {b : BasicSeq H} (bo : BessagaOmega H b)
    (v : BessagaSphere bo) : { z : BessagaSphere bo // z ≠ bessagaNorth bo } := by
  classical
  exact if hv : v = bessagaSouth bo then ⟨bessagaSouth bo, (bessagaNS_ne bo).symm⟩
    else
      let w0 := (mkPointDeletingHomeo bo).symm (stereoSouthEquiv bo ⟨v, hv⟩)
      ⟨((stereoSouthEquiv bo).symm w0.1).1, fun hpn => by
        have h1 := (stereoSouth_zero_iff bo ((stereoSouthEquiv bo).symm w0.1)).mpr hpn
        have h2 : stereoSouthEquiv bo ((stereoSouthEquiv bo).symm w0.1) = w0.1 :=
          (stereoSouthEquiv bo).apply_symm_apply w0.1
        exact w0.2 (h2.symm.trans h1)⟩

private lemma stereoGlueFun_eq_id {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {b : BasicSeq H} (bo : BessagaOmega H b)
    (u : { z : BessagaSphere bo // z ≠ bessagaNorth bo }) (hu : u.1.1.2 ≤ 0) :
    stereoGlueFun bo u = u.1 := by
  classical
  by_cases hus : u.1 = bessagaSouth bo
  · simp [stereoGlueFun, hus]
  · simp only [stereoGlueFun, dif_neg hus]
    rw [bessagaΦ_id bo ⟨stereoSouthEquiv bo ⟨u.1, hus⟩,
        fun h0 => u.2 ((stereoSouth_zero_iff bo ⟨u.1, hus⟩).mp h0)⟩
      (stereoSouth_le_zero bo ⟨u.1, hus⟩ hu),
      (stereoSouthEquiv bo).symm_apply_apply]

private lemma stereoGlueInv_eq_id {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {b : BasicSeq H} (bo : BessagaOmega H b) (v : BessagaSphere bo) (hv : v.1.2 ≤ 0) :
    (stereoGlueInv bo v).1 = v := by
  classical
  by_cases hvs : v = bessagaSouth bo
  · simp [stereoGlueInv, hvs]
  · simp only [stereoGlueInv, dif_neg hvs]
    rw [bessagaΦ_symm_id bo (stereoSouth_le_zero bo ⟨v, hvs⟩ hv),
      (stereoSouthEquiv bo).symm_apply_apply]

private lemma stereoGlueFun_left_inv {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {b : BasicSeq H} (bo : BessagaOmega H b) (u : { z : BessagaSphere bo // z ≠ bessagaNorth bo }) :
    stereoGlueInv bo (stereoGlueFun bo u) = u := by
  classical
  apply Subtype.ext
  by_cases hus : u.1 = bessagaSouth bo
  · simp [stereoGlueFun, stereoGlueInv, hus]
  · simp only [stereoGlueFun, dif_neg hus]
    set z := (stereoSouthEquiv bo).symm (mkPointDeletingHomeo bo
      ⟨stereoSouthEquiv bo ⟨u.1, hus⟩, fun h0 => u.2 ((stereoSouth_zero_iff bo ⟨u.1, hus⟩).mp h0)⟩)
    have hzs : z.1 ≠ bessagaSouth bo := z.2
    have hinv_eq : (stereoGlueInv bo z.1).1 =
        ((stereoSouthEquiv bo).symm ((mkPointDeletingHomeo bo).symm (stereoSouthEquiv bo ⟨z.1, hzs⟩)).1).1 := by
      simp [stereoGlueInv, dif_neg hzs]
    rw [hinv_eq]
    have h1 : stereoSouthEquiv bo ⟨z.1, hzs⟩ = mkPointDeletingHomeo bo
        ⟨stereoSouthEquiv bo ⟨u.1, hus⟩, fun h0 => u.2 ((stereoSouth_zero_iff bo ⟨u.1, hus⟩).mp h0)⟩ :=
      (stereoSouthEquiv bo).apply_symm_apply _
    rw [h1, (mkPointDeletingHomeo bo).symm_apply_apply]
    change ((stereoSouthEquiv bo).symm (stereoSouthEquiv bo ⟨u.1, hus⟩)).1 = u.1
    rw [(stereoSouthEquiv bo).symm_apply_apply]

private lemma stereoGlueFun_right_inv {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {b : BasicSeq H} (bo : BessagaOmega H b) (v : BessagaSphere bo) :
    stereoGlueFun bo (stereoGlueInv bo v) = v := by
  classical
  by_cases hvs : v = bessagaSouth bo
  · simp [stereoGlueFun, stereoGlueInv, hvs]
  · simp only [stereoGlueInv, dif_neg hvs]
    set w0 := (mkPointDeletingHomeo bo).symm (stereoSouthEquiv bo ⟨v, hvs⟩)
    set z := (stereoSouthEquiv bo).symm w0.1
    have hzs : z.1 ≠ bessagaSouth bo := z.2
    have hzn : z.1 ≠ bessagaNorth bo := fun hpn =>
      w0.2 (((stereoSouthEquiv bo).apply_symm_apply w0.1).symm.trans
        ((stereoSouth_zero_iff bo z).mpr hpn))
    have hfun_eq : stereoGlueFun bo ⟨z.1, hzn⟩ =
        ((stereoSouthEquiv bo).symm (mkPointDeletingHomeo bo
          ⟨stereoSouthEquiv bo ⟨z.1, hzs⟩,
            fun h0 => hzn ((stereoSouth_zero_iff bo ⟨z.1, hzs⟩).mp h0)⟩)).1 := by
      simp [stereoGlueFun, dif_neg hzs]
    rw [hfun_eq]
    have h1 : stereoSouthEquiv bo ⟨z.1, hzs⟩ = w0.1 := (stereoSouthEquiv bo).apply_symm_apply _
    have hsub : (⟨stereoSouthEquiv bo ⟨z.1, hzs⟩,
        fun h0 => hzn ((stereoSouth_zero_iff bo ⟨z.1, hzs⟩).mp h0)⟩ :
        { w : H // w ≠ 0 }) = w0 := Subtype.ext h1
    rw [hsub, (mkPointDeletingHomeo bo).apply_symm_apply]
    change ((stereoSouthEquiv bo).symm (stereoSouthEquiv bo ⟨v, hvs⟩)).1 = v
    rw [(stereoSouthEquiv bo).symm_apply_apply]

private lemma stereoGlueFun_cont {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {b : BasicSeq H} (bo : BessagaOmega H b) : Continuous (stereoGlueFun bo) := by
  classical
  rw [continuous_iff_continuousAt]
  intro u
  by_cases hu_neg : u.1.1.2 < 0
  · have hopen : IsOpen { x : { z : BessagaSphere bo // z ≠ bessagaNorth bo } | x.1.1.2 < 0 } :=
      isOpen_lt (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)) continuous_const
    have hev : stereoGlueFun bo =ᶠ[nhds u] Subtype.val := by
      filter_upwards [hopen.mem_nhds hu_neg] with x hx
      exact stereoGlueFun_eq_id bo x hx.le
    exact continuous_subtype_val.continuousAt.congr hev.symm
  · have hu_ne : u.1 ≠ bessagaSouth bo := fun h => hu_neg (by rw [h]; norm_num [bessagaSouth])
    let U : Set { z : BessagaSphere bo // z ≠ bessagaNorth bo } := { x | x.1 ≠ bessagaSouth bo }
    have hU : IsOpen U := (isClosed_singleton (x := bessagaSouth bo)).isOpen_compl.preimage continuous_subtype_val
    let emb : U → BessagaSphere bo := fun x =>
      ((stereoSouthEquiv bo).symm (mkPointDeletingHomeo bo
        ⟨stereoSouthEquiv bo ⟨x.1.1, x.2⟩, fun h0 => x.1.2 ((stereoSouth_zero_iff bo ⟨x.1.1, x.2⟩).mp h0)⟩)).1
    have hemb_cont : Continuous emb := by
      refine continuous_subtype_val.comp ((stereoSouthEquiv bo).symm.continuous.comp ((mkPointDeletingHomeo bo).continuous.comp ?_))
      refine Continuous.subtype_mk ?_ _
      exact (stereoSouthEquiv bo).continuous.comp (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _)
    have hfU : ContinuousOn (stereoGlueFun bo) U := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine hemb_cont.congr ?_
      rintro ⟨x, hx⟩
      change emb ⟨x, hx⟩ = stereoGlueFun bo x
      simp [stereoGlueFun, dif_neg hx, emb]
    exact hfU.continuousAt (hU.mem_nhds hu_ne)

private lemma stereoGlueInv_cont {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {b : BasicSeq H} (bo : BessagaOmega H b) : Continuous (stereoGlueInv bo) := by
  classical
  rw [continuous_iff_continuousAt]
  intro v
  by_cases hv_neg : v.1.2 < 0
  · have hopen : IsOpen { y : BessagaSphere bo | y.1.2 < 0 } :=
      isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const
    have h_val_cont : ContinuousAt (fun y : BessagaSphere bo => (stereoGlueInv bo y).1) v := by
      have hev : (fun y : BessagaSphere bo => (stereoGlueInv bo y).1) =ᶠ[nhds v] id := by
        filter_upwards [hopen.mem_nhds hv_neg] with y hy
        exact stereoGlueInv_eq_id bo y hy.le
      exact continuousAt_id.congr hev.symm
    exact Topology.IsInducing.subtypeVal.continuousAt_iff.mpr h_val_cont
  · have hv_ne : v ≠ bessagaSouth bo := fun h => hv_neg (by rw [h]; norm_num [bessagaSouth])
    let V : Set (BessagaSphere bo) := { y | y ≠ bessagaSouth bo }
    have hV : IsOpen V := (isClosed_singleton (x := bessagaSouth bo)).isOpen_compl
    let emb : V → BessagaSphere bo := fun y =>
      ((stereoSouthEquiv bo).symm ((mkPointDeletingHomeo bo).symm (stereoSouthEquiv bo ⟨y.1, y.2⟩)).1).1
    have hemb_cont : Continuous emb := by
      refine continuous_subtype_val.comp ((stereoSouthEquiv bo).symm.continuous.comp ?_)
      exact continuous_subtype_val.comp ((mkPointDeletingHomeo bo).symm.continuous.comp
        ((stereoSouthEquiv bo).continuous.comp (Continuous.subtype_mk continuous_subtype_val _)))
    have hgV : ContinuousOn (fun y : BessagaSphere bo => (stereoGlueInv bo y).1) V := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine hemb_cont.congr ?_
      rintro ⟨y, hy⟩
      change emb ⟨y, hy⟩ = (stereoGlueInv bo y).1
      simp [stereoGlueInv, dif_neg hy, emb]
    exact Topology.IsInducing.subtypeVal.continuousAt_iff.mpr (hgV.continuousAt (hV.mem_nhds hv_ne))

private def stereoGlueEquiv {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {b : BasicSeq H} (bo : BessagaOmega H b) :
    { z : BessagaSphere bo // z ≠ bessagaNorth bo } ≃ₜ BessagaSphere bo where
  toFun := stereoGlueFun bo
  invFun := stereoGlueInv bo
  left_inv := stereoGlueFun_left_inv bo
  right_inv := stereoGlueFun_right_inv bo
  continuous_toFun := stereoGlueFun_cont bo
  continuous_invFun := stereoGlueInv_cont bo

theorem sphere_homeomorph_hyperplane
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (hH_inf : ¬ FiniteDimensional ℝ H) (eH : E ≃L[ℝ] H × ℝ) :
    Nonempty (Metric.sphere (0 : E) 1 ≃ₜ H) := by
  obtain ⟨b⟩ := exists_basicSeq H hH_inf
  let bo := mkBessagaOmega b
  exact ⟨(radialSphereEquiv bo eH).trans ((stereoGlueEquiv bo).symm.trans (stereoNorthEquiv bo))⟩

end Module3

-- Independent proof (Module 4): Real Bartle-Graves continuous homogeneous splitting
section Module4

theorem bartle_graves_split (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] (Y : Submodule ℝ H) (hY_closed : IsClosed (Y : Set H)) :
    Nonempty (H ≃ₜ Y × (H ⧸ Y)) := by
  classical
  have _ : IsClosed (Y : Set H) := hY_closed
  let Q := H ⧸ Y
  let q : H →L[ℝ] Q :=
    Y.mkQ.mkContinuous 1 fun m => by simpa using Submodule.Quotient.norm_mk_le Y m
  have hq_mk : ∀ m : H, q m = Submodule.Quotient.mk m := fun m => rfl
  let Q₀ := { z : Q // z ≠ 0 }
  have hQ₀_lift : ∀ w : Q₀, ∃ x : H, q x = w.1 ∧ ‖x‖ < 2 * ‖w.1‖ := fun ⟨w, hw⟩ => by
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    obtain ⟨x, hx_eq, hx_lt⟩ := Submodule.Quotient.norm_mk_lt w hw_pos
    exact ⟨x, hx_eq, by linarith⟩
  let xw : Q₀ → H := fun w => (hQ₀_lift w).choose
  have hxw_eq : ∀ w : Q₀, q (xw w) = w.1 := fun w => (hQ₀_lift w).choose_spec.1
  have hxw_norm : ∀ w : Q₀, ‖xw w‖ ≤ 2 * ‖w.1‖ := fun w => (hQ₀_lift w).choose_spec.2.le
  let U : Q₀ → Set Q₀ := fun w => Metric.ball w ((1 / 4 : ℝ) * ‖w.1‖)
  have hU_open : ∀ w : Q₀, IsOpen (U w) := fun w => Metric.isOpen_ball
  have hU_cov : Set.univ ⊆ ⋃ w : Q₀, U w := fun z _ =>
    Set.mem_iUnion.mpr ⟨z, Metric.mem_ball_self (by
      have hz : 0 < ‖z.1‖ := norm_pos_iff.mpr z.2
      positivity)⟩
  obtain ⟨ρ, hρ_sub⟩ := PartitionOfUnity.exists_isSubordinate (X := Q₀) isClosed_univ U hU_open hU_cov
  let g₀ : Q₀ → H := fun z => ∑ᶠ w : Q₀, ρ w z • xw w
  have hg₀_cont : Continuous g₀ :=
    ρ.continuous_finsum_smul fun _ _ _ => continuousAt_const
  let g (z : Q) : H := if hz : z = 0 then 0 else g₀ ⟨z, hz⟩
  have hg_zero : g 0 = 0 := by dsimp [g]; exact dif_pos rfl
  have hg_bounds : ∀ z : Q, ‖g z‖ ≤ 4 * ‖z‖ ∧ ‖q (g z) - z‖ ≤ (1 / 2 : ℝ) * ‖z‖ := by
    intro z
    by_cases hz : z = 0
    · subst hz; simp [hg_zero]
    · let z₀ : Q₀ := ⟨z, hz⟩
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hsub_pt : ∀ w ∈ ρ.finsupport z₀, ‖w.1‖ ≤ (4 / 3 : ℝ) * ‖z‖ ∧ ‖w.1 - z‖ ≤ (1 / 3 : ℝ) * ‖z‖ := by
        intro w hw
        have hw_mem : z₀ ∈ tsupport (ρ w) := subset_closure ((ρ.mem_finsupport z₀).mp hw)
        have hw_ball : z₀ ∈ U w := hρ_sub w hw_mem
        rw [Metric.mem_ball] at hw_ball
        have hdist : ‖z - w.1‖ < (1 / 4 : ℝ) * ‖w.1‖ := by
          change dist z₀.1 w.1 < (1 / 4 : ℝ) * ‖w.1‖ at hw_ball
          rwa [dist_eq_norm] at hw_ball
        have h1 : ‖w.1‖ - ‖z‖ ≤ ‖w.1 - z‖ := norm_sub_norm_le w.1 z
        rw [norm_sub_rev] at h1
        have hw_le : ‖w.1‖ ≤ (4 / 3 : ℝ) * ‖z‖ := by linarith
        have hdiff_le : ‖w.1 - z‖ ≤ (1 / 3 : ℝ) * ‖z‖ := by
          rw [norm_sub_rev]; linarith
        exact ⟨hw_le, hdiff_le⟩
      have hg_fin : g z = ∑ w ∈ ρ.finsupport z₀, ρ w z₀ • xw w := by
        change (if hz' : z = 0 then 0 else g₀ ⟨z, hz'⟩) = _
        rw [dif_neg hz]
        exact (ρ.sum_finsupport_smul_eq_finsum (fun w _ => xw w)).symm
      have hsum1 : ∑ w ∈ ρ.finsupport z₀, ρ w z₀ = 1 := ρ.sum_finsupport (Set.mem_univ z₀)
      constructor
      · rw [hg_fin]
        calc ‖∑ w ∈ ρ.finsupport z₀, ρ w z₀ • xw w‖
            ≤ ∑ w ∈ ρ.finsupport z₀, ‖ρ w z₀ • xw w‖ := norm_sum_le _ _
          _ = ∑ w ∈ ρ.finsupport z₀, ρ w z₀ * ‖xw w‖ := by
              refine Finset.sum_congr rfl fun w _ => ?_
              rw [norm_smul, Real.norm_of_nonneg (ρ.nonneg w z₀)]
          _ ≤ ∑ w ∈ ρ.finsupport z₀, ρ w z₀ * (4 * ‖z‖) := by
              refine Finset.sum_le_sum fun w hw => ?_
              have hρ0 : 0 ≤ ρ w z₀ := ρ.nonneg w z₀
              have hxw_w : ‖xw w‖ ≤ 4 * ‖z‖ :=
                (hxw_norm w).trans (by linarith [(hsub_pt w hw).1])
              exact mul_le_mul_of_nonneg_left hxw_w hρ0
          _ = (∑ w ∈ ρ.finsupport z₀, ρ w z₀) * (4 * ‖z‖) := (Finset.sum_mul _ _ _).symm
          _ = 4 * ‖z‖ := by rw [hsum1, one_mul]
      · rw [hg_fin, map_sum]
        have hq_sub : ∑ w ∈ ρ.finsupport z₀, q (ρ w z₀ • xw w) - z =
            ∑ w ∈ ρ.finsupport z₀, ρ w z₀ • (w.1 - z) := by
          have hz_eq : z = ∑ w ∈ ρ.finsupport z₀, ρ w z₀ • z := by
            rw [← Finset.sum_smul, hsum1, one_smul]
          calc ∑ w ∈ ρ.finsupport z₀, q (ρ w z₀ • xw w) - z
              = ∑ w ∈ ρ.finsupport z₀, ρ w z₀ • w.1 - ∑ w ∈ ρ.finsupport z₀, ρ w z₀ • z := by
                  conv_lhs => rhs; rw [hz_eq]
                  congr 1
                  refine Finset.sum_congr rfl fun w _ => by rw [map_smul, hxw_eq w]
            _ = ∑ w ∈ ρ.finsupport z₀, (ρ w z₀ • w.1 - ρ w z₀ • z) :=
                  Finset.sum_sub_distrib (f := fun w => ρ w z₀ • w.1) (g := fun w => ρ w z₀ • z) |>.symm
            _ = ∑ w ∈ ρ.finsupport z₀, ρ w z₀ • (w.1 - z) := by
                  refine Finset.sum_congr rfl fun w _ => (smul_sub _ _ _).symm
        rw [hq_sub]
        calc ‖∑ w ∈ ρ.finsupport z₀, ρ w z₀ • (w.1 - z)‖
            ≤ ∑ w ∈ ρ.finsupport z₀, ‖ρ w z₀ • (w.1 - z)‖ := norm_sum_le _ _
          _ = ∑ w ∈ ρ.finsupport z₀, ρ w z₀ * ‖w.1 - z‖ := by
              refine Finset.sum_congr rfl fun w _ => ?_
              rw [norm_smul, Real.norm_of_nonneg (ρ.nonneg w z₀)]
          _ ≤ ∑ w ∈ ρ.finsupport z₀, ρ w z₀ * ((1 / 2 : ℝ) * ‖z‖) := by
              refine Finset.sum_le_sum fun w hw => ?_
              have hρ0 : 0 ≤ ρ w z₀ := ρ.nonneg w z₀
              have hle : ‖w.1 - z‖ ≤ (1 / 2 : ℝ) * ‖z‖ := (hsub_pt w hw).2.trans (by linarith)
              exact mul_le_mul_of_nonneg_left hle hρ0
          _ = (∑ w ∈ ρ.finsupport z₀, ρ w z₀) * ((1 / 2 : ℝ) * ‖z‖) := (Finset.sum_mul _ _ _).symm
          _ = (1 / 2 : ℝ) * ‖z‖ := by rw [hsum1, one_mul]
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z = 0
    · subst hz
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε / 4, by linarith, fun {y} hy => ?_⟩
      rw [dist_eq_norm, hg_zero, sub_zero]
      rw [dist_zero_right] at hy
      exact (hg_bounds y).1.trans_lt (by linarith)
    · have hopen : IsOpen { y : Q | y ≠ 0 } := (isClosed_singleton (x := (0 : Q))).isOpen_compl
      let U₀ : Set Q := { y : Q | y ≠ 0 }
      have hgU : ContinuousOn g U₀ := by
        rw [continuousOn_iff_continuous_domRestrict]
        have heq : U₀.domRestrict g = g₀ ∘ fun y : U₀ => (⟨y.1, y.2⟩ : Q₀) := by
          ext y
          change (if hy' : y.1 = 0 then 0 else g₀ ⟨y.1, hy'⟩) = g₀ ⟨y.1, y.2⟩
          rw [dif_neg y.2]
        rw [heq]
        exact hg₀_cont.comp (Continuous.subtype_mk continuous_subtype_val _)
      exact hgU.continuousAt (hopen.mem_nhds hz)
  let step_r (w : Q) : Q := w - q (g w)
  have hstep_cont : Continuous step_r := continuous_id.sub (q.continuous.comp hg_cont)
  let r (n : ℕ) (z : Q) : Q := step_r^[n] z
  have hr_cont : ∀ n : ℕ, Continuous (r n) := fun n => hstep_cont.iterate n
  have hr_norm : ∀ n z, ‖r n z‖ ≤ (1 / 2 : ℝ) ^ n * ‖z‖ := fun n z => by
    induction n with
    | zero => simp [r]
    | succ n ih =>
      have hsucc : r (n + 1) z = r n z - q (g (r n z)) := Function.iterate_succ_apply' step_r n z
      calc ‖r (n + 1) z‖
          = ‖q (g (r n z)) - r n z‖ := by rw [hsucc, norm_sub_rev]
        _ ≤ (1 / 2 : ℝ) * ‖r n z‖ := (hg_bounds (r n z)).2
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * ‖z‖) := by gcongr
        _ = (1 / 2 : ℝ) ^ (n + 1) * ‖z‖ := by ring
  let s (z : Q) : H := ∑' n : ℕ, g (r n z)
  have hs_summable : ∀ z : Q, Summable (fun n => g (r n z)) := fun z => by
    refine Summable.of_norm_bounded (g := fun n => (4 * ‖z‖) * (1 / 2 : ℝ) ^ n) ?_ (fun n => ?_)
    · exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    · calc ‖g (r n z)‖ ≤ 4 * ‖r n z‖ := (hg_bounds _).1
        _ ≤ 4 * ((1 / 2 : ℝ) ^ n * ‖z‖) := by gcongr; exact hr_norm n z
        _ = (4 * ‖z‖) * (1 / 2 : ℝ) ^ n := by ring
  have hs_cont : Continuous s := by
    rw [continuous_iff_continuousAt]
    intro z
    let R := ‖z‖ + 1
    let B := Metric.ball z 1
    have hB_open : IsOpen B := Metric.isOpen_ball
    have hcontOn : ContinuousOn s B := by
      refine continuousOn_tsum (u := fun n => (4 * R) * (1 / 2 : ℝ) ^ n)
        (fun n => (hg_cont.comp (hr_cont n)).continuousOn) ?_ (fun n y hy => ?_)
      · exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      · have hy_norm : ‖y‖ ≤ R := by
          rw [Metric.mem_ball, dist_eq_norm] at hy
          have := norm_le_norm_sub_add y z
          linarith
        calc ‖g (r n y)‖ ≤ 4 * ‖r n y‖ := (hg_bounds _).1
          _ ≤ 4 * ((1 / 2 : ℝ) ^ n * ‖y‖) := by gcongr; exact hr_norm n y
          _ ≤ 4 * ((1 / 2 : ℝ) ^ n * R) := by gcongr
          _ = (4 * R) * (1 / 2 : ℝ) ^ n := by ring
    exact hcontOn.continuousAt (hB_open.mem_nhds (Metric.mem_ball_self one_pos))
  have hs_sec : ∀ z : Q, q (s z) = z := fun z => by
    have hq_tsum : q (s z) = ∑' n : ℕ, q (g (r n z)) :=
      q.map_tsum (hs_summable z)
    rw [hq_tsum]
    have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, q (g (r n z)) = z - r N z := fun N => by
      induction N with
      | zero => simp [r]
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        have hr_step : r (n + 1) z = r n z - q (g (r n z)) := Function.iterate_succ_apply' step_r n z
        rw [hr_step]; abel
    have htend_part : Filter.Tendsto (fun N => ∑ n ∈ Finset.range N, q (g (r n z)))
        Filter.atTop (nhds (∑' n : ℕ, q (g (r n z)))) := by
      have h1 := (q.hasSum (hs_summable z).hasSum).tendsto_sum_nat
      rwa [hq_tsum] at h1
    have htend_rhs : Filter.Tendsto (fun N => z - r N z) Filter.atTop (nhds z) := by
      have hr0 : Filter.Tendsto (fun N => r N z) Filter.atTop (nhds (0 : Q)) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hlim0 : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * ‖z‖) Filter.atTop (nhds 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 : ℝ) / 2 < 1)).mul_const ‖z‖
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim0
          (fun _ => norm_nonneg _) (fun n => hr_norm n z)
      simpa using tendsto_const_nhds.sub hr0
    have heq_part : (fun N => ∑ n ∈ Finset.range N, q (g (r n z))) = fun N => z - r N z :=
      funext hpart
    rw [heq_part] at htend_part
    exact tendsto_nhds_unique htend_part htend_rhs
  let eqv : H ≃ₜ Y × Q :=
    { toFun := fun x =>
        (⟨x - s (q x), by
          rw [← Submodule.Quotient.mk_eq_zero, ← hq_mk]
          simp [map_sub, hs_sec]⟩, q x)
      invFun := fun ⟨y, z⟩ => (y : H) + s z
      left_inv := fun x => by simp
      right_inv := fun ⟨⟨y, hy⟩, z⟩ => by
        have hy0 : q y = 0 := by
          rw [hq_mk, Submodule.Quotient.mk_eq_zero]
          exact hy
        ext <;> simp [map_add, hy0, hs_sec]
      continuous_toFun := by
        refine Continuous.prodMk ?_ q.continuous
        refine Continuous.subtype_mk ?_ _
        exact continuous_id.sub (hs_cont.comp q.continuous)
      continuous_invFun := continuous_subtype_val.comp continuous_fst |>.add
        (hs_cont.comp continuous_snd) }
  exact ⟨eqv⟩

end Module4

-- Independent proof (Module 5): Hilbert cube and Coordinate Kadec norm
section Module5

structure HilbertCube where
  val : ℕ → ℝ
  bound : ∀ n, |val n| ≤ 1

private lemma HilbertCube.ext {x y : HilbertCube} (h : ∀ n, x.val n = y.val n) : x = y := by
  cases x; cases y; congr; exact funext h

lemma qDist_term_nonneg (x y : HilbertCube) (n : ℕ) :
    0 ≤ (2 : ℝ) ^ (-(n : ℤ)) * |x.val n - y.val n| := by
  positivity

private lemma qDist_term_le (x y : HilbertCube) (n : ℕ) :
    (2 : ℝ) ^ (-(n : ℤ)) * |x.val n - y.val n| ≤ 2 * (1 / 2 : ℝ) ^ n := by
  have hdiff : |x.val n - y.val n| ≤ 2 := by
    calc |x.val n - y.val n| ≤ |x.val n| + |y.val n| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (x.bound n) (y.bound n)
      _ = 2 := by norm_num
  have hpow : (2 : ℝ) ^ (-(n : ℤ)) = (1 / 2 : ℝ) ^ n := by
    rw [zpow_neg, zpow_natCast, inv_eq_one_div, one_div_pow]
  rw [hpow, mul_comm]
  exact mul_le_mul_of_nonneg_right hdiff (by positivity)

lemma qDist_summable (x y : HilbertCube) :
    Summable (fun n : ℕ => (2 : ℝ) ^ (-(n : ℤ)) * |x.val n - y.val n|) := by
  refine Summable.of_nonneg_of_le (qDist_term_nonneg x y) (qDist_term_le x y) ?_
  exact (summable_geometric_two).mul_left 2

def qDist (x y : HilbertCube) : ℝ :=
  ∑' n : ℕ, (2 : ℝ) ^ (-(n : ℤ)) * |x.val n - y.val n|

private lemma qDist_self (x : HilbertCube) : qDist x x = 0 := by
  simp [qDist]

private lemma qDist_comm (x y : HilbertCube) : qDist x y = qDist y x := by
  simp only [qDist, abs_sub_comm]

private lemma qDist_triangle (x y z : HilbertCube) : qDist x z ≤ qDist x y + qDist y z := by
  unfold qDist
  rw [← (qDist_summable x y).tsum_add (qDist_summable y z)]
  refine (qDist_summable x z).tsum_le_tsum (fun n => ?_)
    ((qDist_summable x y).add (qDist_summable y z))
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (by positivity)

private lemma qDist_eq_zero {x y : HilbertCube} (h : qDist x y = 0) : x = y := by
  apply HilbertCube.ext; intro n
  have hle : (2 : ℝ) ^ (-(n : ℤ)) * |x.val n - y.val n| ≤ 0 := by
    calc (2 : ℝ) ^ (-(n : ℤ)) * |x.val n - y.val n|
        ≤ qDist x y := (qDist_summable x y).le_tsum n (fun k _ => qDist_term_nonneg x y k)
      _ = 0 := h
  have hz : (2 : ℝ) ^ (-(n : ℤ)) * |x.val n - y.val n| = 0 :=
    le_antisymm hle (qDist_term_nonneg x y n)
  have hpow : (2 : ℝ) ^ (-(n : ℤ)) ≠ 0 := by positivity
  rcases mul_eq_zero.mp hz with h0 | hdiff
  · exact absurd h0 hpow
  · exact sub_eq_zero.mp (abs_eq_zero.mp hdiff)

instance : MetricSpace HilbertCube where
  dist := qDist
  dist_self := qDist_self
  dist_comm := qDist_comm
  dist_triangle := qDist_triangle
  eq_of_dist_eq_zero := qDist_eq_zero

private lemma qDist_le_four (x y : HilbertCube) : dist x y ≤ 4 := by
  change qDist x y ≤ 4
  unfold qDist
  calc ∑' n : ℕ, (2 : ℝ) ^ (-(n : ℤ)) * |x.val n - y.val n|
      ≤ ∑' n : ℕ, 2 * (1 / 2 : ℝ) ^ n :=
        (qDist_summable x y).tsum_le_tsum (qDist_term_le x y) ((summable_geometric_two).mul_left 2)
    _ = 2 * ∑' n : ℕ, (1 / 2 : ℝ) ^ n := tsum_mul_left
    _ = 4 := by rw [tsum_geometric_two]; norm_num

lemma abs_coord_sub_le_dist (x y : HilbertCube) (n : ℕ) :
    |x.val n - y.val n| ≤ (2 : ℝ) ^ n * dist x y := by
  have hterm : (2 : ℝ) ^ (-(n : ℤ)) * |x.val n - y.val n| ≤ dist x y :=
    (qDist_summable x y).le_tsum n (fun k _ => qDist_term_nonneg x y k)
  calc |x.val n - y.val n|
      = (2 : ℝ) ^ n * ((2 : ℝ) ^ (-(n : ℤ)) * |x.val n - y.val n|) := by
        rw [← mul_assoc, zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity), one_mul]
    _ ≤ (2 : ℝ) ^ n * dist x y := mul_le_mul_of_nonneg_left hterm (by positivity)

lemma continuous_hilbertCube_coord (n : ℕ) : Continuous (fun x : HilbertCube => x.val n) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε / (2 : ℝ) ^ n, div_pos hε (by positivity), fun {y} hy => ?_⟩
  rw [Real.dist_eq]
  calc |y.val n - x.val n| ≤ (2 : ℝ) ^ n * dist y x := abs_coord_sub_le_dist y x n
    _ < (2 : ℝ) ^ n * (ε / (2 : ℝ) ^ n) := mul_lt_mul_of_pos_left hy (by positivity)
    _ = ε := mul_div_cancel₀ _ (by positivity)

lemma qDist_tail_le (x y : HilbertCube) (N : ℕ) :
    dist x y ≤ (∑ n ∈ Finset.range N, (2 : ℝ) ^ (-(n : ℤ)) * |x.val n - y.val n|) +
      4 * (1 / 2 : ℝ) ^ N := by
  change qDist x y ≤ _
  unfold qDist
  rw [← (qDist_summable x y).sum_add_tsum_nat_add N]
  refine add_le_add (le_refl _) ?_
  have hshift : Summable (fun k : ℕ => 2 * (1 / 2 : ℝ) ^ (k + N)) := by
    refine (summable_geometric_two.mul_left 2).comp_injective (fun a b h => by omega)
  calc ∑' k : ℕ, (2 : ℝ) ^ (-((k + N : ℕ) : ℤ)) * |x.val (k + N) - y.val (k + N)|
      ≤ ∑' k : ℕ, 2 * (1 / 2 : ℝ) ^ (k + N) :=
        ((qDist_summable x y).comp_injective (fun a b h => by omega)).tsum_le_tsum
          (fun k => qDist_term_le x y (k + N)) hshift
    _ = ∑' k : ℕ, (2 * (1 / 2 : ℝ) ^ N) * (1 / 2 : ℝ) ^ k := by
        congr 1; ext k; rw [pow_add]; ring
    _ = (2 * (1 / 2 : ℝ) ^ N) * ∑' k : ℕ, (1 / 2 : ℝ) ^ k := tsum_mul_left
    _ = 4 * (1 / 2 : ℝ) ^ N := by rw [tsum_geometric_two]; ring

def hilbertCubeEquivProd : HilbertCube ≃ₜ (ℕ → Set.Icc (-1 : ℝ) 1) where
  toFun x n := ⟨x.val n, abs_le.mp (x.bound n)⟩
  invFun y := ⟨fun n => (y n).1, fun n => abs_le.mpr (Set.mem_Icc.mp (y n).2)⟩
  left_inv x := HilbertCube.ext fun n => rfl
  right_inv y := by ext n; rfl
  continuous_toFun :=
    continuous_pi fun n => Continuous.subtype_mk (continuous_hilbertCube_coord n) _
  continuous_invFun := by
    rw [continuous_iff_continuousAt]
    intro y
    change Filter.Tendsto (fun z : ℕ → Set.Icc (-1 : ℝ) 1 =>
        (⟨fun n => (z n).1, fun n => abs_le.mpr (Set.mem_Icc.mp (z n).2)⟩ : HilbertCube))
      (nhds y) (nhds ⟨fun n => (y n).1, fun n => abs_le.mpr (Set.mem_Icc.mp (y n).2)⟩)
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε (by norm_num : (0 : ℝ) < 8))
      (by norm_num : (1 / 2 : ℝ) < 1)
    have htail : 4 * (1 / 2 : ℝ) ^ N < ε / 2 := by linarith
    have hopen : ∀ n ∈ Finset.range N,
        { z : ℕ → Set.Icc (-1 : ℝ) 1 | dist (z n) (y n) < ε / (2 * (N + 1 : ℝ)) } ∈ nhds y := by
      intro n _
      exact (isOpen_lt (continuous_apply n |>.dist continuous_const) continuous_const).mem_nhds
        (by simp [dist_self]; positivity)
    filter_upwards [(Filter.biInter_finset_mem (Finset.range N)).mpr hopen] with z hz
    have hlt := qDist_tail_le ⟨fun n => (z n).1, fun n => abs_le.mpr (Set.mem_Icc.mp (z n).2)⟩
      ⟨fun n => (y n).1, fun n => abs_le.mpr (Set.mem_Icc.mp (y n).2)⟩ N
    have hfin : ∑ n ∈ Finset.range N,
        (2 : ℝ) ^ (-(n : ℤ)) * |(z n).1 - (y n).1| < ε / 2 := by
      have hsum_le : ∑ n ∈ Finset.range N, (2 : ℝ) ^ (-(n : ℤ)) * |(z n).1 - (y n).1| ≤
          ∑ _ ∈ Finset.range N, (ε / (2 * (N + 1 : ℝ))) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hpow : (2 : ℝ) ^ (-(n : ℤ)) ≤ 1 := by
          rw [zpow_neg, zpow_natCast]
          exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
        have hdn : |(z n).1 - (y n).1| < ε / (2 * (N + 1 : ℝ)) := by
          have hzn := Set.mem_iInter₂.mp hz n hn
          simpa [Subtype.dist_eq, Real.dist_eq] using hzn
        calc (2 : ℝ) ^ (-(n : ℤ)) * |(z n).1 - (y n).1|
            ≤ 1 * |(z n).1 - (y n).1| := mul_le_mul_of_nonneg_right hpow (abs_nonneg _)
          _ = |(z n).1 - (y n).1| := one_mul _
          _ ≤ ε / (2 * (N + 1 : ℝ)) := hdn.le
      have hconst : ∑ _ ∈ Finset.range N, (ε / (2 * (N + 1 : ℝ))) =
          (N : ℝ) * (ε / (2 * (N + 1 : ℝ))) := by simp
      have hlt2 : (N : ℝ) * (ε / (2 * (N + 1 : ℝ))) < ε / 2 := by
        calc (N : ℝ) * (ε / (2 * (N + 1 : ℝ)))
            = (ε / 2) * ((N : ℝ) / ((N : ℝ) + 1)) := by field_simp
          _ < (ε / 2) * 1 := by
              refine mul_lt_mul_of_pos_left ?_ (half_pos hε)
              rw [div_lt_one (by positivity)]
              linarith
          _ = ε / 2 := mul_one _
      exact lt_of_le_of_lt (hsum_le.trans_eq hconst) hlt2
    linarith

instance : CompactSpace HilbertCube :=
  hilbertCubeEquivProd.symm.compactSpace

instance : CompleteSpace HilbertCube :=
  completeSpace_iff_isComplete_univ.mpr isCompact_univ.isComplete

lemma hilbertCube_continuous_iff {X : Type*} [TopologicalSpace X] {g : X → HilbertCube} :
    Continuous g ↔ ∀ n : ℕ, Continuous (fun x => (g x).val n) := by
  constructor
  · intro hg n
    exact (continuous_hilbertCube_coord n).comp hg
  · intro hg
    have heq : g = hilbertCubeEquivProd.symm ∘ (fun x n => ⟨(g x).val n, abs_le.mp ((g x).bound n)⟩) := by
      funext x; apply HilbertCube.ext; intro n; rfl
    rw [heq]
    exact hilbertCubeEquivProd.symm.continuous.comp
      (continuous_pi fun n => Continuous.subtype_mk (hg n) _)

def qZero : HilbertCube := ⟨fun _ => 0, fun _ => by norm_num⟩

def qSmul (r : ℝ) (hr : |r| ≤ 1) (x : HilbertCube) : HilbertCube :=
  ⟨fun n => r * x.val n, fun n => by
    rw [abs_mul]
    calc |r| * |x.val n| ≤ 1 * 1 := mul_le_mul hr (x.bound n) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1⟩

lemma continuous_qSmul {r : ℝ} (hr : |r| ≤ 1) : Continuous (qSmul r hr) :=
  hilbertCube_continuous_iff.mpr fun n => continuous_const.mul (continuous_hilbertCube_coord n)

def qNeg (x : HilbertCube) : HilbertCube :=
  ⟨fun n => -x.val n, fun n => by rw [abs_neg]; exact x.bound n⟩

lemma continuous_qNeg : Continuous qNeg :=
  hilbertCube_continuous_iff.mpr fun n => (continuous_hilbertCube_coord n).neg

def qConvex (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (x y : HilbertCube) : HilbertCube :=
  ⟨fun n => (1 - t) * x.val n + t * y.val n, fun n => by
    calc |(1 - t) * x.val n + t * y.val n|
        ≤ |(1 - t) * x.val n| + |t * y.val n| := abs_add_le _ _
      _ = (1 - t) * |x.val n| + t * |y.val n| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0]
      _ ≤ (1 - t) * 1 + t * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (x.bound n) (sub_nonneg.mpr ht1))
            (mul_le_mul_of_nonneg_left (y.bound n) ht0)
      _ = 1 := by ring⟩

def qBasis (n : ℕ) (r : ℝ) (hr : |r| ≤ 1) : HilbertCube :=
  ⟨fun k => if k = n then r else 0, fun k => by
    split_ifs
    · exact hr
    · norm_num⟩

section KadecPart

private lemma b_f_P {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (b : BasicSeq E) (N k : ℕ) (y : b.Y) :
    b.f k (b.P N y) = if k < N then b.f k y else 0 := by
  rw [b.P_eq N y, map_sum]
  simp_rw [map_smul, smul_eq_mul, b.biorth]
  by_cases hk : k < N
  · rw [if_pos hk]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      rw [if_neg (Ne.symm hjk), mul_zero]
    · intro hkn
      exact absurd (Finset.mem_range.mpr hk) hkn
  · rw [if_neg hk]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hkj : k ≠ j := fun h => hk (h ▸ Finset.mem_range.mp hj)
    rw [if_neg hkj, mul_zero]

private lemma b_P_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (b : BasicSeq E) (N M : ℕ) (y : b.Y) :
    b.P N (b.P M y) = b.P (min N M) y := by
  rw [b.P_eq N (b.P M y), b.P_eq (min N M) y]
  simp_rw [b_f_P]
  calc ∑ k ∈ Finset.range N, (if k < M then b.f k y else 0) • b.e k
      = ∑ k ∈ Finset.range N, (if k < M then b.f k y • b.e k else 0) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs <;> simp
    _ = ∑ k ∈ (Finset.range N).filter (· < M), b.f k y • b.e k := by
        rw [Finset.sum_filter]
    _ = ∑ k ∈ Finset.range (min N M), b.f k y • b.e k := by
        congr 1; ext k; simp

private lemma b_eq_zero_of_coord {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (b : BasicSeq E) {y : b.Y} (hy : ∀ n, b.f n y = 0) : y = 0 := by
  have hP0 : ∀ n, b.P n y = 0 := fun n => by
    rw [b.P_eq]
    exact Finset.sum_eq_zero fun k _ => by rw [hy k, zero_smul]
  have ht : Filter.Tendsto (fun n => b.P n y) Filter.atTop (nhds 0) := by
    simp [hP0]
  exact tendsto_nhds_unique (b.tendsto_P y) ht

private def bimonotoneNorm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (b : BasicSeq E) (y : b.Y) : ℝ :=
  ⨆ N : ℕ, ‖b.P N y‖

private lemma bimonotoneNorm_bddAbove {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (b : BasicSeq E) (y : b.Y) :
    BddAbove (Set.range fun N : ℕ => ‖b.P N y‖) :=
  ⟨2 * ‖y‖, by rintro _ ⟨N, rfl⟩; exact b.norm_P N y⟩

private lemma norm_le_bimonotoneNorm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (b : BasicSeq E) (y : b.Y) :
    ‖y‖ ≤ bimonotoneNorm b y := by
  have ht : Filter.Tendsto (fun N => ‖b.P N y‖) Filter.atTop (nhds ‖y‖) :=
    continuous_norm.continuousAt.tendsto.comp (b.tendsto_P y)
  refine le_of_tendsto ht (Filter.Eventually.of_forall fun N => ?_)
  exact le_ciSup (bimonotoneNorm_bddAbove b y) N

private lemma bimonotoneNorm_le_two_norm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (b : BasicSeq E) (y : b.Y) :
    bimonotoneNorm b y ≤ 2 * ‖y‖ :=
  ciSup_le fun N => b.norm_P N y

private lemma bimonotoneNorm_nonneg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (b : BasicSeq E) (y : b.Y) :
    0 ≤ bimonotoneNorm b y :=
  (norm_nonneg y).trans (norm_le_bimonotoneNorm b y)

private lemma bimonotoneNorm_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (b : BasicSeq E) (x y : b.Y) :
    bimonotoneNorm b (x + y) ≤ bimonotoneNorm b x + bimonotoneNorm b y := by
  refine ciSup_le fun N => ?_
  calc ‖b.P N (x + y)‖ = ‖b.P N x + b.P N y‖ := by rw [map_add]
    _ ≤ ‖b.P N x‖ + ‖b.P N y‖ := norm_add_le _ _
    _ ≤ bimonotoneNorm b x + bimonotoneNorm b y :=
        add_le_add (le_ciSup (bimonotoneNorm_bddAbove b x) N)
          (le_ciSup (bimonotoneNorm_bddAbove b y) N)

private lemma bimonotoneNorm_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (b : BasicSeq E) (r : ℝ) (y : b.Y) :
    bimonotoneNorm b (r • y) = |r| * bimonotoneNorm b y := by
  by_cases hr : r = 0
  · subst hr
    simp only [zero_smul, abs_zero, zero_mul]
    have hle : bimonotoneNorm b (0 : b.Y) ≤ 0 := by
      simpa using bimonotoneNorm_le_two_norm b (0 : b.Y)
    exact le_antisymm hle (bimonotoneNorm_nonneg b 0)
  · refine le_antisymm ?_ ?_
    · refine ciSup_le fun N => ?_
      rw [map_smul, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (le_ciSup (bimonotoneNorm_bddAbove b y) N) (abs_nonneg r)
    · have hrpos : 0 < |r| := abs_pos.mpr hr
      have hdiv : bimonotoneNorm b y ≤ |r|⁻¹ * bimonotoneNorm b (r • y) := by
        refine ciSup_le fun N => ?_
        have h1 : ‖b.P N y‖ = |r|⁻¹ * ‖b.P N (r • y)‖ := by
          rw [map_smul, norm_smul, Real.norm_eq_abs, inv_mul_cancel_left₀ hrpos.ne']
        rw [h1]
        exact mul_le_mul_of_nonneg_left (le_ciSup (bimonotoneNorm_bddAbove b (r • y)) N) (by positivity)
      calc |r| * bimonotoneNorm b y
          ≤ |r| * (|r|⁻¹ * bimonotoneNorm b (r • y)) := mul_le_mul_of_nonneg_left hdiv hrpos.le
        _ = bimonotoneNorm b (r • y) := mul_inv_cancel_left₀ hrpos.ne' _

private lemma bimonotoneNorm_P_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (b : BasicSeq E) (M : ℕ) (y : b.Y) :
    bimonotoneNorm b (b.P M y) ≤ bimonotoneNorm b y := by
  refine ciSup_le fun N => ?_
  rw [b_P_comp b N M y]
  exact le_ciSup (bimonotoneNorm_bddAbove b y) (min N M)

private lemma bimonotoneNorm_lsc {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (b : BasicSeq E) {u : ℕ → b.Y} {y : b.Y}
    (hu : ∀ n, Filter.Tendsto (fun k => b.f n (u k)) Filter.atTop (nhds (b.f n y)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in Filter.atTop, bimonotoneNorm b y - ε ≤ bimonotoneNorm b (u k) := by
  have hlt : bimonotoneNorm b y - ε / 2 < bimonotoneNorm b y := by linarith
  obtain ⟨N, hN⟩ := exists_lt_of_lt_ciSup hlt
  have htP : Filter.Tendsto (fun k => b.P N (u k)) Filter.atTop (nhds (b.P N y)) := by
    simp_rw [b.P_eq N]
    exact tendsto_finsetSum _ fun j _ => (hu j).smul tendsto_const_nhds
  have htNorm : Filter.Tendsto (fun k => ‖b.P N (u k)‖) Filter.atTop (nhds ‖b.P N y‖) :=
    continuous_norm.continuousAt.tendsto.comp htP
  have hev : ∀ᶠ k in Filter.atTop, dist ‖b.P N (u k)‖ ‖b.P N y‖ < ε / 2 :=
    Filter.eventually_atTop.mpr ((Metric.tendsto_atTop.mp htNorm) (ε / 2) (half_pos hε))
  refine hev.mono fun k hk => ?_
  rw [Real.dist_eq, abs_lt] at hk
  have hle : ‖b.P N (u k)‖ ≤ bimonotoneNorm b (u k) :=
    le_ciSup (bimonotoneNorm_bddAbove b (u k)) N
  linarith

private lemma kadecNorm_term_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (b : BasicSeq E) (y : b.Y) (N : ℕ) :
    (2 : ℝ) ^ (-(N + 1 : ℤ)) * bimonotoneNorm b (y - b.P N y) ≤
      (4 * ‖y‖) * (1 / 2 : ℝ) ^ (N + 1) := by
  have hbm : bimonotoneNorm b (y - b.P N y) ≤ 4 * ‖y‖ := by
    calc bimonotoneNorm b (y - b.P N y)
        = bimonotoneNorm b (y + (-1 : ℝ) • b.P N y) := by rw [neg_one_smul, sub_eq_add_neg]
      _ ≤ bimonotoneNorm b y + bimonotoneNorm b ((-1 : ℝ) • b.P N y) := bimonotoneNorm_add b _ _
      _ = bimonotoneNorm b y + bimonotoneNorm b (b.P N y) := by
          rw [bimonotoneNorm_smul]; norm_num
      _ ≤ 2 * ‖y‖ + 2 * ‖y‖ :=
          add_le_add (bimonotoneNorm_le_two_norm b y)
            ((bimonotoneNorm_P_le b N y).trans (bimonotoneNorm_le_two_norm b y))
      _ = 4 * ‖y‖ := by ring
  have hpow : (2 : ℝ) ^ (-(N + 1 : ℤ)) = (1 / 2 : ℝ) ^ (N + 1) := by
    rw [show -(N + 1 : ℤ) = -((N + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, inv_eq_one_div, one_div_pow]
  rw [hpow, mul_comm (4 * ‖y‖)]
  exact mul_le_mul_of_nonneg_left hbm (by positivity)

private lemma kadecNorm_summable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (b : BasicSeq E) (y : b.Y) :
    Summable (fun N : ℕ => (2 : ℝ) ^ (-(N + 1 : ℤ)) * bimonotoneNorm b (y - b.P N y)) := by
  refine Summable.of_nonneg_of_le
    (fun N => mul_nonneg (by positivity) (bimonotoneNorm_nonneg b _))
    (kadecNorm_term_le b y) ?_
  exact ((summable_geometric_two.comp_injective (fun a b h => by omega)).mul_left (4 * ‖y‖))

def kadecNorm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (b : BasicSeq E) (y : b.Y) : ℝ :=
  bimonotoneNorm b y + ∑' N : ℕ, (2 : ℝ) ^ (-(N + 1 : ℤ)) * bimonotoneNorm b (y - b.P N y)

lemma norm_le_kadecNorm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (b : BasicSeq E) (y : b.Y) : ‖y‖ ≤ kadecNorm b y := by
  have htail : 0 ≤ ∑' N : ℕ, (2 : ℝ) ^ (-(N + 1 : ℤ)) * bimonotoneNorm b (y - b.P N y) :=
    tsum_nonneg fun N => mul_nonneg (by positivity) (bimonotoneNorm_nonneg b _)
  unfold kadecNorm
  linarith [norm_le_bimonotoneNorm b y]

lemma kadecNorm_le_six_norm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (b : BasicSeq E) (y : b.Y) : kadecNorm b y ≤ 6 * ‖y‖ := by
  unfold kadecNorm
  have hsum_half : ∑' N : ℕ, (1 / 2 : ℝ) ^ (N + 1) = 1 := by
    have h1 := tsum_geometric_two
    rw [← summable_geometric_two.sum_add_tsum_nat_add 1] at h1
    simp only [Finset.sum_range_one, pow_zero] at h1
    have h2 : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) = ∑' k : ℕ, (1 / 2 : ℝ) ^ (1 + k) := by
      congr 1; ext k; ring_nf
    linarith
  have hshift : Summable (fun N : ℕ => (4 * ‖y‖) * (1 / 2 : ℝ) ^ (N + 1)) :=
    ((summable_geometric_two.comp_injective (fun a b h => by omega)).mul_left (4 * ‖y‖))
  have hts : ∑' N : ℕ, (2 : ℝ) ^ (-(N + 1 : ℤ)) * bimonotoneNorm b (y - b.P N y) ≤ 4 * ‖y‖ := by
    calc ∑' N : ℕ, (2 : ℝ) ^ (-(N + 1 : ℤ)) * bimonotoneNorm b (y - b.P N y)
        ≤ ∑' N : ℕ, (4 * ‖y‖) * (1 / 2 : ℝ) ^ (N + 1) :=
          (kadecNorm_summable b y).tsum_le_tsum (kadecNorm_term_le b y) hshift
      _ = (4 * ‖y‖) * ∑' N : ℕ, (1 / 2 : ℝ) ^ (N + 1) := tsum_mul_left
      _ = 4 * ‖y‖ := by rw [hsum_half, mul_one]
  linarith [bimonotoneNorm_le_two_norm b y]

lemma kadecNorm_nonneg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (b : BasicSeq E) (y : b.Y) : 0 ≤ kadecNorm b y :=
  (norm_nonneg y).trans (norm_le_kadecNorm b y)

lemma kadecNorm_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (b : BasicSeq E) (x y : b.Y) : kadecNorm b (x + y) ≤ kadecNorm b x + kadecNorm b y := by
  unfold kadecNorm
  have h1 := bimonotoneNorm_add b x y
  have h2 : ∑' N : ℕ, (2 : ℝ) ^ (-(N + 1 : ℤ)) * bimonotoneNorm b ((x + y) - b.P N (x + y)) ≤
      (∑' N : ℕ, (2 : ℝ) ^ (-(N + 1 : ℤ)) * bimonotoneNorm b (x - b.P N x)) +
      (∑' N : ℕ, (2 : ℝ) ^ (-(N + 1 : ℤ)) * bimonotoneNorm b (y - b.P N y)) := by
    rw [← (kadecNorm_summable b x).tsum_add (kadecNorm_summable b y)]
    refine (kadecNorm_summable b (x + y)).tsum_le_tsum (fun N => ?_)
      ((kadecNorm_summable b x).add (kadecNorm_summable b y))
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [map_add, show (x + y) - (b.P N x + b.P N y) = (x - b.P N x) + (y - b.P N y) by abel]
    exact bimonotoneNorm_add b _ _
  linarith

lemma kadecNorm_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (b : BasicSeq E) (r : ℝ) (y : b.Y) : kadecNorm b (r • y) = |r| * kadecNorm b y := by
  unfold kadecNorm
  rw [bimonotoneNorm_smul, mul_add, ← tsum_mul_left]
  congr 1; congr 1; ext N
  rw [map_smul, ← smul_sub, bimonotoneNorm_smul]
  ring

lemma kadecNorm_P_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (b : BasicSeq E) (M : ℕ) (y : b.Y) : kadecNorm b (b.P M y) ≤ kadecNorm b y := by
  unfold kadecNorm
  have htail : ∑' N : ℕ, (2 : ℝ) ^ (-(N + 1 : ℤ)) * bimonotoneNorm b (b.P M y - b.P N (b.P M y)) ≤
      ∑' N : ℕ, (2 : ℝ) ^ (-(N + 1 : ℤ)) * bimonotoneNorm b (y - b.P N y) := by
    refine (kadecNorm_summable b (b.P M y)).tsum_le_tsum (fun N => ?_) (kadecNorm_summable b y)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    by_cases hMN : M ≤ N
    · rw [b_P_comp b N M y, min_eq_right hMN, sub_self]
      have hz : bimonotoneNorm b (0 : b.Y) = 0 :=
        le_antisymm (by simpa using bimonotoneNorm_le_two_norm b 0) (bimonotoneNorm_nonneg b 0)
      rw [hz]
      exact bimonotoneNorm_nonneg b _
    · have hNM : N ≤ M := by omega
      have heq : b.P M y - b.P N (b.P M y) = b.P M (y - b.P N y) := by
        rw [map_sub, b_P_comp b N M y, b_P_comp b M N y, min_eq_left hNM, min_eq_right hNM]
      rw [heq]
      exact bimonotoneNorm_P_le b M _
  exact add_le_add (bimonotoneNorm_P_le b M y) htail

lemma kadecNorm_lsc {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (b : BasicSeq E) {u : ℕ → b.Y} {y : b.Y}
    (hu : ∀ n, Filter.Tendsto (fun k => b.f n (u k)) Filter.atTop (nhds (b.f n y)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in Filter.atTop, kadecNorm b y - ε ≤ kadecNorm b (u k) := by
  have hsum : Filter.Tendsto (fun L : ℕ =>
      ∑ N ∈ Finset.range L, (2 : ℝ) ^ (-(N + 1 : ℤ)) * bimonotoneNorm b (y - b.P N y))
      Filter.atTop (nhds (∑' N : ℕ, (2 : ℝ) ^ (-(N + 1 : ℤ)) * bimonotoneNorm b (y - b.P N y))) :=
    (kadecNorm_summable b y).hasSum.tendsto_sum_nat
  obtain ⟨L, hL⟩ := (Metric.tendsto_atTop.mp hsum) (ε / 4) (by positivity)
  have hL_ge := hL L (le_refl L)
  rw [Real.dist_eq, abs_lt] at hL_ge
  have hu_tail : ∀ N : ℕ, ∀ n : ℕ,
      Filter.Tendsto (fun k => b.f n (u k - b.P N (u k))) Filter.atTop (nhds (b.f n (y - b.P N y))) := by
    intro N n
    simp_rw [map_sub, b_f_P]
    by_cases hnN : n < N
    · simp [hnN]
    · simp only [hnN, ↓reduceIte, sub_zero]
      exact hu n
  have hbm0 := bimonotoneNorm_lsc b hu (by positivity : 0 < ε / 4)
  have hbmN : ∀ N ∈ Finset.range L, ∀ᶠ k in Filter.atTop,
      bimonotoneNorm b (y - b.P N y) - ε / (4 * (L + 1 : ℝ)) ≤
        bimonotoneNorm b (u k - b.P N (u k)) := by
    intro N _
    exact bimonotoneNorm_lsc b (hu_tail N) (by positivity)
  filter_upwards [hbm0, (Filter.eventually_all_finset (Finset.range L)).mpr hbmN] with k hk0 hkN
  have hfin_u : ∑ N ∈ Finset.range L,
      (2 : ℝ) ^ (-(N + 1 : ℤ)) * bimonotoneNorm b (u k - b.P N (u k)) ≤
      ∑' N : ℕ, (2 : ℝ) ^ (-(N + 1 : ℤ)) * bimonotoneNorm b (u k - b.P N (u k)) :=
    (kadecNorm_summable b (u k)).sum_le_tsum (Finset.range L)
      (fun N _ => mul_nonneg (by positivity) (bimonotoneNorm_nonneg b _))
  have hfin_diff : (∑ N ∈ Finset.range L, (2 : ℝ) ^ (-(N + 1 : ℤ)) * bimonotoneNorm b (y - b.P N y)) -
      ε / 4 ≤ ∑ N ∈ Finset.range L,
        (2 : ℝ) ^ (-(N + 1 : ℤ)) * bimonotoneNorm b (u k - b.P N (u k)) := by
    have hsum_le : ∑ N ∈ Finset.range L,
        (2 : ℝ) ^ (-(N + 1 : ℤ)) * (bimonotoneNorm b (y - b.P N y) - ε / (4 * (L + 1 : ℝ))) ≤
        ∑ N ∈ Finset.range L,
          (2 : ℝ) ^ (-(N + 1 : ℤ)) * bimonotoneNorm b (u k - b.P N (u k)) :=
      Finset.sum_le_sum fun N hN =>
        mul_le_mul_of_nonneg_left (hkN N hN) (by positivity)
    have hsub_le : ∑ N ∈ Finset.range L, (2 : ℝ) ^ (-(N + 1 : ℤ)) * (ε / (4 * (L + 1 : ℝ))) ≤ ε / 4 := by
      calc ∑ N ∈ Finset.range L, (2 : ℝ) ^ (-(N + 1 : ℤ)) * (ε / (4 * (L + 1 : ℝ)))
          ≤ ∑ _ ∈ Finset.range L, (ε / (4 * (L + 1 : ℝ))) := by
            refine Finset.sum_le_sum fun N _ => ?_
            have hp : (2 : ℝ) ^ (-(N + 1 : ℤ)) ≤ 1 := by
              rw [show -(N + 1 : ℤ) = -((N + 1 : ℕ) : ℤ) by push_cast; ring,
                zpow_neg, zpow_natCast]
              exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
            calc (2 : ℝ) ^ (-(N + 1 : ℤ)) * (ε / (4 * (L + 1 : ℝ)))
                ≤ 1 * (ε / (4 * (L + 1 : ℝ))) := mul_le_mul_of_nonneg_right hp (by positivity)
              _ = ε / (4 * (L + 1 : ℝ)) := one_mul _
        _ = (L : ℝ) * (ε / (4 * (L + 1 : ℝ))) := by simp
        _ ≤ ε / 4 := by
            have hle1 : (L : ℝ) / ((L : ℝ) + 1) ≤ 1 := by
              rw [div_le_one (by positivity)]; linarith
            calc (L : ℝ) * (ε / (4 * (L + 1 : ℝ)))
                = (ε / 4) * ((L : ℝ) / ((L : ℝ) + 1)) := by field_simp
              _ ≤ (ε / 4) * 1 := mul_le_mul_of_nonneg_left hle1 (by positivity)
              _ = ε / 4 := mul_one _
    have hsplit : ∑ N ∈ Finset.range L,
        (2 : ℝ) ^ (-(N + 1 : ℤ)) * (bimonotoneNorm b (y - b.P N y) - ε / (4 * (L + 1 : ℝ))) =
        (∑ N ∈ Finset.range L, (2 : ℝ) ^ (-(N + 1 : ℤ)) * bimonotoneNorm b (y - b.P N y)) -
        (∑ N ∈ Finset.range L, (2 : ℝ) ^ (-(N + 1 : ℤ)) * (ε / (4 * (L + 1 : ℝ)))) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    linarith
  unfold kadecNorm
  linarith [hL_ge.1]

lemma kadecNorm_tendsto_of_coord {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (b : BasicSeq E) {u : ℕ → b.Y} {y : b.Y}
    (hu : ∀ n, Filter.Tendsto (fun k => b.f n (u k)) Filter.atTop (nhds (b.f n y)))
    (hk : Filter.Tendsto (fun k => kadecNorm b (u k)) Filter.atTop (nhds (kadecNorm b y))) :
    Filter.Tendsto u Filter.atTop (nhds y) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hP_tail : Filter.Tendsto (fun N => ‖y - b.P N y‖) Filter.atTop (nhds 0) := by
    have ht : Filter.Tendsto (fun N => y - b.P N y) Filter.atTop (nhds (y - y)) :=
      tendsto_const_nhds.sub (b.tendsto_P y)
    have ht2 : Filter.Tendsto (fun N => ‖y - b.P N y‖) Filter.atTop (nhds ‖y - y‖) :=
      continuous_norm.continuousAt.tendsto.comp ht
    simpa using ht2
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hP_tail) (ε / 32) (by positivity)
  have hN_le := hN N (le_refl N)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hN_le
  have hbm_y_tail : bimonotoneNorm b (y - b.P N y) ≤ ε / 16 := by
    calc bimonotoneNorm b (y - b.P N y) ≤ 2 * ‖y - b.P N y‖ := bimonotoneNorm_le_two_norm b _
      _ ≤ 2 * (ε / 32) := by linarith
      _ = ε / 16 := by ring
  let term : b.Y → ℕ → ℝ := fun z j =>
    (2 : ℝ) ^ (-(j + 1 : ℤ)) * bimonotoneNorm b (z - b.P j z)
  have hsum : Filter.Tendsto (fun L : ℕ => ∑ j ∈ Finset.range L, term y j)
      Filter.atTop (nhds (∑' j : ℕ, term y j)) :=
    (kadecNorm_summable b y).hasSum.tendsto_sum_nat
  let w : ℝ := (2 : ℝ) ^ (-(N + 1 : ℤ))
  have hw_pos : 0 < w := by positivity
  obtain ⟨L0, hL0⟩ := (Metric.tendsto_atTop.mp hsum) (w * (ε / 16)) (by positivity)
  let L := max L0 (N + 1)
  have hL_ge := hL0 L (le_max_left _ _)
  rw [Real.dist_eq, abs_lt] at hL_ge
  have hu_tail : ∀ j : ℕ, ∀ n : ℕ,
      Filter.Tendsto (fun k => b.f n (u k - b.P j (u k))) Filter.atTop (nhds (b.f n (y - b.P j y))) := by
    intro j n
    simp_rw [map_sub, b_f_P]
    by_cases hnj : n < j
    · simp [hnj]
    · simp only [hnj, ↓reduceIte, sub_zero]
      exact hu n
  let η : ℝ := (w * (ε / 16)) / (L + 2 : ℝ)
  have hη_pos : 0 < η := by positivity
  have hbm0 := bimonotoneNorm_lsc b hu hη_pos
  have hbmj : ∀ j ∈ Finset.range L, ∀ᶠ k in Filter.atTop,
      term y j - η ≤ term (u k) j := by
    intro j _
    have hbmj' := bimonotoneNorm_lsc b (hu_tail j) hη_pos
    refine hbmj'.mono fun k hk => ?_
    have hp : (2 : ℝ) ^ (-(j + 1 : ℤ)) ≤ 1 := by
      rw [show -(j + 1 : ℤ) = -((j + 1 : ℕ) : ℤ) by push_cast; ring,
        zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    calc term y j - η
        ≤ (2 : ℝ) ^ (-(j + 1 : ℤ)) * bimonotoneNorm b (y - b.P j y) -
            (2 : ℝ) ^ (-(j + 1 : ℤ)) * η := by
          gcongr
          calc (2 : ℝ) ^ (-(j + 1 : ℤ)) * η ≤ 1 * η := mul_le_mul_of_nonneg_right hp hη_pos.le
            _ = η := one_mul η
      _ = (2 : ℝ) ^ (-(j + 1 : ℤ)) * (bimonotoneNorm b (y - b.P j y) - η) := by ring
      _ ≤ term (u k) j := mul_le_mul_of_nonneg_left hk (by positivity)
  have hk_top : ∀ᶠ k in Filter.atTop, dist (kadecNorm b (u k)) (kadecNorm b y) < η :=
    Filter.eventually_atTop.mpr ((Metric.tendsto_atTop.mp hk) η hη_pos)
  have hP_diff : Filter.Tendsto (fun k => b.P N (u k)) Filter.atTop (nhds (b.P N y)) := by
    simp_rw [b.P_eq N]
    exact tendsto_finsetSum _ fun j _ => (hu j).smul tendsto_const_nhds
  have hP_norm : ∀ᶠ k in Filter.atTop, dist (b.P N (u k)) (b.P N y) < ε / 4 :=
    Filter.eventually_atTop.mpr ((Metric.tendsto_atTop.mp hP_diff) (ε / 4) (by positivity))
  have hev := (hbm0.and ((Filter.eventually_all_finset (Finset.range L)).mpr hbmj)).and (hk_top.and hP_norm)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
  refine ⟨M, fun k hkM => ?_⟩
  obtain ⟨⟨hk0, hkj⟩, ⟨hkk, hkP⟩⟩ := hM k hkM
  rw [Real.dist_eq, abs_lt] at hkk
  have hNL : N ∈ Finset.range L := Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self N) (le_max_right _ _))
  have hsum_erase_u : term (u k) N + (∑ j ∈ (Finset.range L).erase N, term (u k) j) =
      ∑ j ∈ Finset.range L, term (u k) j := Finset.add_sum_erase _ _ hNL
  have hsum_erase_y : term y N + (∑ j ∈ (Finset.range L).erase N, term y j) =
      ∑ j ∈ Finset.range L, term y j := Finset.add_sum_erase _ _ hNL
  have hfin_u : ∑ j ∈ Finset.range L, term (u k) j ≤
      ∑' j : ℕ, term (u k) j :=
    (kadecNorm_summable b (u k)).sum_le_tsum (Finset.range L)
      (fun j _ => mul_nonneg (by positivity) (bimonotoneNorm_nonneg b _))
  have herase_lb : (∑ j ∈ (Finset.range L).erase N, term y j) - (L : ℝ) * η ≤
      ∑ j ∈ (Finset.range L).erase N, term (u k) j := by
    calc (∑ j ∈ (Finset.range L).erase N, term y j) - (L : ℝ) * η
        ≤ (∑ j ∈ (Finset.range L).erase N, term y j) -
            (((Finset.range L).erase N).card : ℝ) * η := by
          gcongr
          exact_mod_cast (Finset.card_erase_le.trans (by simp))
      _ = ∑ j ∈ (Finset.range L).erase N, (term y j - η) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ (Finset.range L).erase N, term (u k) j :=
          Finset.sum_le_sum fun j hj => hkj j (Finset.mem_of_mem_erase hj)
  have htermN_le : term (u k) N ≤ term y N + w * (ε / 16) + (L + 2 : ℝ) * η := by
    have hk_ub : kadecNorm b (u k) ≤ kadecNorm b y + η := by linarith [hkk.2]
    have hkd_u : kadecNorm b (u k) = bimonotoneNorm b (u k) + ∑' j : ℕ, term (u k) j := rfl
    have hkd_y : kadecNorm b y = bimonotoneNorm b y + ∑' j : ℕ, term y j := rfl
    linarith [hL_ge.1, hk0, hsum_erase_u, hsum_erase_y, hfin_u, herase_lb]
  have htermN_y : term y N ≤ w * (ε / 16) := by
    change w * bimonotoneNorm b (y - b.P N y) ≤ w * (ε / 16)
    exact mul_le_mul_of_nonneg_left hbm_y_tail hw_pos.le
  have hL2 : (L + 2 : ℝ) * η = w * (ε / 16) := by
    dsimp [η]; field_simp
  have hw_u : w * bimonotoneNorm b (u k - b.P N (u k)) ≤ w * (3 * ε / 16) := by
    change term (u k) N ≤ _
    linarith
  have hbm_u : bimonotoneNorm b (u k - b.P N (u k)) ≤ 3 * ε / 16 :=
    (mul_le_mul_iff_right₀ hw_pos).mp hw_u
  have hnorm_u_tail : ‖u k - b.P N (u k)‖ ≤ 3 * ε / 16 :=
    (norm_le_bimonotoneNorm b _).trans hbm_u
  rw [dist_eq_norm] at hkP ⊢
  calc ‖u k - y‖
      = ‖(u k - b.P N (u k)) + (b.P N (u k) - b.P N y) + (b.P N y - y)‖ := by congr 1; abel
    _ ≤ ‖u k - b.P N (u k)‖ + ‖b.P N (u k) - b.P N y‖ + ‖b.P N y - y‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))
    _ = ‖u k - b.P N (u k)‖ + ‖b.P N (u k) - b.P N y‖ + ‖y - b.P N y‖ := by
        rw [norm_sub_rev (b.P N y) y]
    _ < 3 * ε / 16 + ε / 4 + ε / 32 := by linarith
    _ < ε := by linarith

structure WithKadecNorm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (b : BasicSeq E) where
  val : b.Y

private lemma WithKadecNorm.ext {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {b : BasicSeq E} {x y : WithKadecNorm b} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

section WithKadecInst

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (b : BasicSeq E)

instance : AddCommGroup (WithKadecNorm b) where
  add x y := ⟨x.val + y.val⟩
  add_assoc x y z := congrArg WithKadecNorm.mk (add_assoc x.val y.val z.val)
  zero := ⟨0⟩
  zero_add x := congrArg WithKadecNorm.mk (zero_add x.val)
  add_zero x := congrArg WithKadecNorm.mk (add_zero x.val)
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero x := congrArg WithKadecNorm.mk (zero_nsmul x.val)
  nsmul_succ n x := WithKadecNorm.ext (by
    change (n + 1) • x.val = n • x.val + x.val
    exact succ_nsmul x.val n)
  neg x := ⟨-x.val⟩
  zsmul z x := ⟨z • x.val⟩
  zsmul_zero' x := congrArg WithKadecNorm.mk (zero_zsmul x.val)
  zsmul_succ' n x := WithKadecNorm.ext (by
    change (Int.ofNat (Nat.succ n) • x.val) = (n : ℤ) • x.val + x.val
    rw [Int.ofNat_eq_natCast, Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n x := WithKadecNorm.ext (by
    change (Int.negSucc n • x.val) = -(((n + 1 : ℕ) : ℤ) • x.val)
    rw [negSucc_zsmul, natCast_zsmul])
  neg_add_cancel x := congrArg WithKadecNorm.mk (neg_add_cancel x.val)
  add_comm x y := congrArg WithKadecNorm.mk (add_comm x.val y.val)

instance : Module ℝ (WithKadecNorm b) where
  smul r x := ⟨r • x.val⟩
  one_smul x := congrArg WithKadecNorm.mk (one_smul ℝ x.val)
  mul_smul r s x := congrArg WithKadecNorm.mk (mul_smul r s x.val)
  smul_zero r := congrArg WithKadecNorm.mk (smul_zero r)
  smul_add r x y := congrArg WithKadecNorm.mk (smul_add r x.val y.val)
  add_smul r s x := congrArg WithKadecNorm.mk (add_smul r s x.val)
  zero_smul x := congrArg WithKadecNorm.mk (zero_smul ℝ x.val)

instance : Norm (WithKadecNorm b) where
  norm x := kadecNorm b x.val

private lemma kadecCore : NormedSpace.Core ℝ (WithKadecNorm b) where
  norm_nonneg x := kadecNorm_nonneg b x.val
  norm_smul r x := by
    change kadecNorm b (r • x.val) = ‖r‖ * kadecNorm b x.val
    rw [kadecNorm_smul, Real.norm_eq_abs]
  norm_triangle x y := kadecNorm_add b x.val y.val
  norm_eq_zero_iff x := by
    constructor
    · intro h
      have h0 : ‖x.val‖ ≤ 0 := by
        calc ‖x.val‖ ≤ kadecNorm b x.val := norm_le_kadecNorm b x.val
          _ = 0 := h
      apply WithKadecNorm.ext
      exact norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _))
    · intro h
      rw [h]
      change kadecNorm b (0 : b.Y) = 0
      have h1 : kadecNorm b (0 : b.Y) ≤ 0 := by simpa using kadecNorm_le_six_norm b (0 : b.Y)
      exact le_antisymm h1 (kadecNorm_nonneg b 0)

noncomputable instance : NormedAddCommGroup (WithKadecNorm b) :=
  NormedAddCommGroup.ofCore (kadecCore b)

noncomputable instance : NormedSpace ℝ (WithKadecNorm b) :=
  NormedSpace.ofCore (kadecCore b)

private lemma withKadec_sub_val (x y : WithKadecNorm b) : (x - y).val = x.val - y.val := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; rfl

private lemma withKadec_mk_sub (x y : b.Y) : (⟨x⟩ : WithKadecNorm b) - ⟨y⟩ = ⟨x - y⟩ :=
  WithKadecNorm.ext (withKadec_sub_val b ⟨x⟩ ⟨y⟩)

def withKadecNormCLE : WithKadecNorm b ≃L[ℝ] b.Y where
  toFun x := x.val
  invFun y := ⟨y⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε, hε, fun {y} hy => ?_⟩
    rw [dist_eq_norm] at hy ⊢
    change kadecNorm b (y - x).val < ε at hy
    rw [withKadec_sub_val] at hy
    exact (norm_le_kadecNorm b (y.val - x.val)).trans_lt hy
  continuous_invFun := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / 6, div_pos hε (by norm_num), fun {y} hy => ?_⟩
    rw [dist_eq_norm] at hy ⊢
    rw [withKadec_mk_sub]
    change kadecNorm b (y - x) < ε
    calc kadecNorm b (y - x) ≤ 6 * ‖y - x‖ := kadecNorm_le_six_norm b (y - x)
      _ < 6 * (ε / 6) := mul_lt_mul_of_pos_left hy (by norm_num)
      _ = ε := by ring

instance : CompleteSpace (WithKadecNorm b) := by
  have _ : CompleteSpace b.Y := b.compY
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have h_uc : UniformContinuous ((withKadecNormCLE b : WithKadecNorm b →L[ℝ] b.Y)) :=
    (withKadecNormCLE b : WithKadecNorm b →L[ℝ] b.Y).uniformContinuous
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (h_uc.comp_cauchySeq hu)
  refine ⟨⟨y⟩, ?_⟩
  exact (withKadecNormCLE b).symm.continuous.continuousAt.tendsto.comp hy

abbrev kadecSphere : Type := Metric.sphere (0 : WithKadecNorm b) 1

end WithKadecInst

end KadecPart

section CompactConvexKY

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (b : BasicSeq E)

def kadecEmbed (y : { y : WithKadecNorm b // ‖y‖ ≤ 1 }) : HilbertCube :=
  ⟨fun n => (1 / 4 : ℝ) * b.f n y.1.val, fun n => by
    have hnorm : ‖y.1.val‖ ≤ 1 := (norm_le_kadecNorm b y.1.val).trans y.2
    have hf : |b.f n y.1.val| ≤ 4 := by
      calc |b.f n y.1.val| = ‖b.f n y.1.val‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖b.f n‖ * ‖y.1.val‖ := (b.f n).le_opNorm _
        _ ≤ 4 * 1 := mul_le_mul (b.norm_f n) hnorm (norm_nonneg _) (by norm_num)
        _ = 4 := mul_one 4
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    linarith⟩

def K_Y : Set HilbertCube :=
  closure (Set.range (kadecEmbed b))

private lemma kadecSphere_norm (y : kadecSphere b) : ‖y.1‖ = 1 :=
  (dist_zero_right y.1).symm.trans (Metric.mem_sphere.mp y.2)

def S_img : Set HilbertCube :=
  Set.range (fun y : kadecSphere b =>
    kadecEmbed b ⟨y.1, le_of_eq (kadecSphere_norm b y)⟩)

lemma S_img_subset_K_Y : S_img b ⊆ K_Y b := by
  rintro _ ⟨y, rfl⟩
  exact subset_closure ⟨⟨y.1, le_of_eq (kadecSphere_norm b y)⟩, rfl⟩

lemma isCompact_K_Y : IsCompact (K_Y b) :=
  isClosed_closure.isCompact

lemma K_Y_convex_comb {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {x y : HilbertCube}
    (hx : x ∈ K_Y b) (hy : y ∈ K_Y b) : qConvex t ht0 ht1 x y ∈ K_Y b := by
  have hrange : ∀ u v : { z : WithKadecNorm b // ‖z‖ ≤ 1 },
      qConvex t ht0 ht1 (kadecEmbed b u) (kadecEmbed b v) ∈ Set.range (kadecEmbed b) := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    have hnorm : kadecNorm b ((1 - t) • u.val + t • v.val) ≤ 1 := by
      calc kadecNorm b ((1 - t) • u.val + t • v.val)
          ≤ kadecNorm b ((1 - t) • u.val) + kadecNorm b (t • v.val) := kadecNorm_add b _ _
        _ = (1 - t) * kadecNorm b u.val + t * kadecNorm b v.val := by
            rw [kadecNorm_smul, kadecNorm_smul, abs_of_nonneg (sub_nonneg.mpr ht1),
              abs_of_nonneg ht0]
        _ ≤ (1 - t) * 1 + t * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ht1))
              (mul_le_mul_of_nonneg_left hv ht0)
        _ = 1 := by ring
    refine ⟨⟨(1 - t) • u + t • v, hnorm⟩, ?_⟩
    apply HilbertCube.ext; intro n
    change (1 / 4 : ℝ) * b.f n ((1 - t) • u.val + t • v.val) =
      (1 - t) * ((1 / 4 : ℝ) * b.f n u.val) + t * ((1 / 4 : ℝ) * b.f n v.val)
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hcont_left : ∀ a ∈ Set.range (kadecEmbed b),
      (fun z : HilbertCube => qConvex t ht0 ht1 a z) '' closure (Set.range (kadecEmbed b)) ⊆
        closure (Set.range (kadecEmbed b)) := by
    rintro _ ⟨u, rfl⟩
    refine (image_closure_subset_closure_image ?_).trans (closure_minimal ?_ isClosed_closure)
    · exact hilbertCube_continuous_iff.mpr fun n =>
        continuous_const.add (continuous_const.mul (continuous_hilbertCube_coord n))
    · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      exact subset_closure (hrange u v)
  have hcont_right : (fun w : HilbertCube => qConvex t ht0 ht1 w y) '' closure (Set.range (kadecEmbed b)) ⊆
      closure (Set.range (kadecEmbed b)) := by
    refine (image_closure_subset_closure_image ?_).trans (closure_minimal ?_ isClosed_closure)
    · exact hilbertCube_continuous_iff.mpr fun n =>
        (continuous_const.mul (continuous_hilbertCube_coord n)).add continuous_const
    · rintro _ ⟨a, ha, rfl⟩
      exact hcont_left a ha ⟨y, hy, rfl⟩
  exact hcont_right ⟨x, hx, rfl⟩

lemma K_Y_qSmul_mem {r : ℝ} (hr : |r| ≤ 1) {x : HilbertCube} (hx : x ∈ K_Y b) :
    qSmul r hr x ∈ K_Y b := by
  have hrange : ∀ u : { z : WithKadecNorm b // ‖z‖ ≤ 1 },
      qSmul r hr (kadecEmbed b u) ∈ Set.range (kadecEmbed b) := by
    rintro ⟨u, hu⟩
    have hnorm : kadecNorm b (r • u.val) ≤ 1 := by
      rw [kadecNorm_smul]
      calc |r| * kadecNorm b u.val ≤ 1 * 1 := mul_le_mul hr hu (kadecNorm_nonneg b _) zero_le_one
        _ = 1 := one_mul 1
    refine ⟨⟨r • u, hnorm⟩, ?_⟩
    apply HilbertCube.ext; intro n
    change (1 / 4 : ℝ) * b.f n (r • u.val) = r * ((1 / 4 : ℝ) * b.f n u.val)
    rw [map_smul, smul_eq_mul]; ring
  have himg : qSmul r hr '' closure (Set.range (kadecEmbed b)) ⊆
      closure (qSmul r hr '' Set.range (kadecEmbed b)) :=
    image_closure_subset_closure_image (continuous_qSmul hr)
  refine closure_minimal (fun _ hz => ?_) isClosed_closure (himg ⟨x, hx, rfl⟩)
  rcases hz with ⟨_, ⟨u, rfl⟩, rfl⟩
  exact subset_closure (hrange u)

lemma K_Y_zero_mem : qZero ∈ K_Y b := by
  refine subset_closure ⟨⟨0, by simp⟩, ?_⟩
  apply HilbertCube.ext; intro n
  change (1 / 4 : ℝ) * b.f n (0 : b.Y) = 0
  simp [map_zero]

private lemma kadecNorm_basis_le (n : ℕ) : kadecNorm b ((1 / 6 : ℝ) • b.e n) ≤ 1 := by
  rw [kadecNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
  have h6 : kadecNorm b (b.e n) ≤ 6 := by
    calc kadecNorm b (b.e n) ≤ 6 * ‖b.e n‖ := kadecNorm_le_six_norm b _
      _ = 6 := by rw [b.norm_e n, mul_one]
  linarith

lemma K_Y_basis_mem (n : ℕ) : qBasis n (1 / 24 : ℝ) (by norm_num) ∈ K_Y b := by
  refine subset_closure ⟨⟨⟨(1 / 6 : ℝ) • b.e n⟩, kadecNorm_basis_le b n⟩, ?_⟩
  apply HilbertCube.ext; intro k
  change (1 / 4 : ℝ) * b.f k ((1 / 6 : ℝ) • b.e n) = if k = n then (1 / 24 : ℝ) else 0
  rw [map_smul, smul_eq_mul, b.biorth]
  split_ifs <;> ring

private lemma kadecEmbed_continuous :
    Continuous (kadecEmbed b) := by
  refine hilbertCube_continuous_iff.mpr fun n => ?_
  refine continuous_const.mul ?_
  exact (b.f n).continuous.comp ((withKadecNormCLE b).continuous.comp continuous_subtype_val)

private lemma kadecEmbed_inj : Function.Injective (kadecEmbed b) := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
  have hcoord : ∀ n, b.f n x.val = b.f n y.val := fun n => by
    have := congr_arg (fun q : HilbertCube => q.val n) hxy
    change (1 / 4 : ℝ) * b.f n x.val = (1 / 4 : ℝ) * b.f n y.val at this
    linarith
  have hzero : x.val - y.val = 0 := b_eq_zero_of_coord b fun n => by
    rw [map_sub, hcoord n, sub_self]
  have hxy_val : x = y := by
    apply WithKadecNorm.ext
    exact sub_eq_zero.mp hzero
  exact Subtype.ext hxy_val

private lemma kadecEmbed_tendsto_of_tendsto {u : ℕ → { y : WithKadecNorm b // ‖y‖ ≤ 1 }}
    {y : kadecSphere b}
    (ht : Filter.Tendsto (fun k => kadecEmbed b (u k)) Filter.atTop
      (nhds (kadecEmbed b ⟨y.1, le_of_eq (kadecSphere_norm b y)⟩)))
    (hlim : Filter.Tendsto (fun k => ‖(u k).1‖) Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun k => (u k).1) Filter.atTop (nhds y.1) := by
  have hcoord : ∀ n, Filter.Tendsto (fun k => b.f n (u k).1.val) Filter.atTop (nhds (b.f n y.1.val)) := by
    intro n
    have hq := (continuous_hilbertCube_coord n).continuousAt.tendsto.comp ht
    have h4 : ∀ k, b.f n (u k).1.val = 4 * (kadecEmbed b (u k)).val n := fun k => by
      change b.f n (u k).1.val = 4 * ((1 / 4 : ℝ) * b.f n (u k).1.val); ring
    have hy4 : b.f n y.1.val = 4 * (kadecEmbed b ⟨y.1, le_of_eq (kadecSphere_norm b y)⟩).val n := by
      change b.f n y.1.val = 4 * ((1 / 4 : ℝ) * b.f n y.1.val); ring
    simp_rw [h4, hy4]
    exact tendsto_const_nhds.mul hq
  have hk_eq : ‖y.1‖ = 1 := kadecSphere_norm b y
  have hk : Filter.Tendsto (fun k => kadecNorm b (u k).1.val) Filter.atTop (nhds (kadecNorm b y.1.val)) := by
    change Filter.Tendsto (fun k => ‖(u k).1‖) Filter.atTop (nhds ‖y.1‖)
    rwa [hk_eq]
  have hy_val : Filter.Tendsto (fun k => (u k).1.val) Filter.atTop (nhds y.1.val) :=
    kadecNorm_tendsto_of_coord b hcoord hk
  exact (withKadecNormCLE b).symm.continuous.continuousAt.tendsto.comp hy_val

def kadecSphereHomeomorph : kadecSphere b ≃ₜ S_img b where
  toFun y := ⟨kadecEmbed b ⟨y.1, le_of_eq (kadecSphere_norm b y)⟩, ⟨y, rfl⟩⟩
  invFun z := z.2.choose
  left_inv y := by
    have hspec := (⟨kadecEmbed b ⟨y.1, le_of_eq (kadecSphere_norm b y)⟩, ⟨y, rfl⟩⟩ : S_img b).2.choose_spec
    have hinj := kadecEmbed_inj b hspec
    ext1
    exact congrArg (fun z : { z : WithKadecNorm b // ‖z‖ ≤ 1 } => z.1) hinj
  right_inv z := Subtype.ext z.2.choose_spec
  continuous_toFun :=
    ((kadecEmbed_continuous b).comp (Continuous.subtype_mk continuous_subtype_val _)).subtype_mk _
  continuous_invFun := by
    rw [continuous_iff_seqContinuous]
    intro u z hu
    let invF : S_img b → kadecSphere b := fun s => s.2.choose
    have hinv_eq : ∀ s : S_img b,
        kadecEmbed b ⟨(invF s).1, le_of_eq (kadecSphere_norm b (invF s))⟩ = s.1 :=
      fun s => s.2.choose_spec
    have ht1 : Filter.Tendsto (fun k =>
        kadecEmbed b ⟨(invF (u k)).1, le_of_eq (kadecSphere_norm b (invF (u k)))⟩)
        Filter.atTop (nhds (kadecEmbed b ⟨(invF z).1, le_of_eq (kadecSphere_norm b (invF z))⟩)) := by
      simp_rw [hinv_eq]
      exact continuous_subtype_val.continuousAt.tendsto.comp hu
    have hlim : Filter.Tendsto (fun k => ‖(invF (u k)).1‖) Filter.atTop (nhds 1) := by
      have h1 : ∀ k, ‖(invF (u k)).1‖ = 1 := fun k => kadecSphere_norm b (invF (u k))
      simp_rw [h1]
      exact tendsto_const_nhds
    have ht2 := kadecEmbed_tendsto_of_tendsto b ht1 hlim
    exact Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr ht2

lemma S_img_dense_K_Y : closure (S_img b) = K_Y b := by
  refine subset_antisymm (closure_minimal (S_img_subset_K_Y b) isClosed_closure) ?_
  refine closure_minimal ?_ isClosed_closure
  rintro _ ⟨y, rfl⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε (by norm_num : (0 : ℝ) < 5))
    (by norm_num : (1 / 2 : ℝ) < 1)
  let eN : WithKadecNorm b := ⟨b.e N⟩
  have heN_ge : 1 ≤ ‖eN‖ := by
    change 1 ≤ kadecNorm b (b.e N)
    calc (1 : ℝ) = ‖b.e N‖ := (b.norm_e N).symm
      _ ≤ kadecNorm b (b.e N) := norm_le_kadecNorm b _
  let g : ℝ → ℝ := fun t => ‖y.1 + t • eN‖
  have hg_cont : Continuous g :=
    (continuous_const.add (continuous_id.smul continuous_const)).norm
  have hg0 : g 0 ≤ 1 := by simpa [g] using y.2
  have hg2 : 1 ≤ g 2 := by
    dsimp [g]
    have h1 : ‖(2 : ℝ) • eN‖ - ‖-y.1‖ ≤ ‖(2 : ℝ) • eN - (-y.1)‖ := norm_sub_norm_le _ _
    have h2 : ‖(2 : ℝ) • eN‖ = 2 * ‖eN‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    rw [sub_neg_eq_add, add_comm, norm_neg] at h1
    linarith [y.2]
  have hivt := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 2) hg_cont.continuousOn
  obtain ⟨t, _, ht⟩ := hivt ⟨hg0, hg2⟩
  let w : kadecSphere b := ⟨y.1 + t • eN, Metric.mem_sphere.mpr (by rw [dist_zero_right]; exact ht)⟩
  refine ⟨kadecEmbed b ⟨w.1, le_of_eq (kadecSphere_norm b w)⟩, ⟨w, rfl⟩, ?_⟩
  rw [dist_comm]
  have hq := qDist_tail_le (kadecEmbed b ⟨w.1, le_of_eq (kadecSphere_norm b w)⟩) (kadecEmbed b y) N
  have hsum0 : ∑ n ∈ Finset.range N, (2 : ℝ) ^ (-(n : ℤ)) *
      |(kadecEmbed b ⟨w.1, le_of_eq (kadecSphere_norm b w)⟩).val n - (kadecEmbed b y).val n| = 0 := by
    refine Finset.sum_eq_zero fun n hn => ?_
    have hn_ne : n ≠ N := (Finset.mem_range.mp hn).ne
    have hfn : b.f n (y.1.val + t • b.e N) = b.f n y.1.val := by
      rw [map_add, map_smul, smul_eq_mul, b.biorth n N, if_neg hn_ne, mul_zero, add_zero]
    change (2 : ℝ) ^ (-(n : ℤ)) * |(1 / 4 : ℝ) * b.f n (y.1.val + t • b.e N) -
      (1 / 4 : ℝ) * b.f n y.1.val| = 0
    rw [hfn, sub_self, abs_zero, mul_zero]
  linarith

lemma S_img_Gdelta_K_Y :
    ∃ U : ℕ → Set HilbertCube, (∀ k, IsOpen (U k)) ∧ K_Y b ∩ (⋂ k, U k) = S_img b := by
  let ψ := (kadecSphereHomeomorph b).symm
  have hr : ∀ k : ℕ, ∀ x : S_img b, ∃ r > 0,
      ∀ y : S_img b, dist y x < r → dist (ψ y) (ψ x) < 1 / (2 * (k + 1 : ℝ)) := by
    intro k x
    exact Metric.continuousAt_iff.mp ψ.continuous.continuousAt (1 / (2 * (k + 1 : ℝ))) (by positivity)
  let rad : ℕ → S_img b → ℝ := fun k x => (hr k x).choose
  have hrad_pos : ∀ k x, 0 < rad k x := fun k x => (hr k x).choose_spec.1
  have hrad_spec : ∀ k x y, dist y x < rad k x → dist (ψ y) (ψ x) < 1 / (2 * (k + 1 : ℝ)) :=
    fun k x => (hr k x).choose_spec.2
  let U : ℕ → Set HilbertCube := fun k => ⋃ x : S_img b, Metric.ball x.1 (rad k x / 2)
  refine ⟨U, fun k => isOpen_iUnion fun x => Metric.isOpen_ball, Set.ext fun z => ?_⟩
  constructor
  · rintro ⟨hzK, hzU⟩
    rw [← S_img_dense_K_Y b, mem_closure_iff_seq_limit] at hzK
    obtain ⟨u_val, hu_mem, hu_tend⟩ := hzK
    let u : ℕ → S_img b := fun m => ⟨u_val m, hu_mem m⟩
    have hcauchy : CauchySeq (fun m => (ψ (u m)).1) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      have hzUk : z ∈ U k := (Set.mem_iInter.mp hzU) k
      obtain ⟨x₀, hx₀⟩ := Set.mem_iUnion.mp hzUk
      rw [Metric.mem_ball] at hx₀
      obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hu_tend) (rad k x₀ / 2) (half_pos (hrad_pos k x₀))
      refine ⟨M, fun m hm n hn => ?_⟩
      have hm1 : dist (u m) x₀ < rad k x₀ := by
        change dist (u_val m) x₀.1 < rad k x₀
        calc dist (u_val m) x₀.1 ≤ dist (u_val m) z + dist z x₀.1 := dist_triangle _ _ _
          _ < rad k x₀ / 2 + rad k x₀ / 2 := add_lt_add (hM m hm) hx₀
          _ = rad k x₀ := add_halves _
      have hn1 : dist (u n) x₀ < rad k x₀ := by
        change dist (u_val n) x₀.1 < rad k x₀
        calc dist (u_val n) x₀.1 ≤ dist (u_val n) z + dist z x₀.1 := dist_triangle _ _ _
          _ < rad k x₀ / 2 + rad k x₀ / 2 := add_lt_add (hM n hn) hx₀
          _ = rad k x₀ := add_halves _
      have dm := hrad_spec k x₀ (u m) hm1
      have dn := hrad_spec k x₀ (u n) hn1
      calc dist (ψ (u m)).1 (ψ (u n)).1
          = dist (ψ (u m)) (ψ (u n)) := rfl
        _ ≤ dist (ψ (u m)) (ψ x₀) + dist (ψ x₀) (ψ (u n)) := dist_triangle _ _ _
        _ = dist (ψ (u m)) (ψ x₀) + dist (ψ (u n)) (ψ x₀) := by rw [dist_comm (ψ x₀)]
        _ < 1 / (2 * (k + 1 : ℝ)) + 1 / (2 * (k + 1 : ℝ)) := add_lt_add dm dn
        _ = 1 / ((k : ℝ) + 1) := by field_simp; ring
        _ < ε := hk
    obtain ⟨w₀, hw₀⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hw₀_norm : ‖w₀‖ = 1 := by
      have htn : Filter.Tendsto (fun m => ‖(ψ (u m)).1‖) Filter.atTop (nhds ‖w₀‖) :=
        continuous_norm.continuousAt.tendsto.comp hw₀
      have h1 : ∀ m, ‖(ψ (u m)).1‖ = 1 := fun m => kadecSphere_norm b (ψ (u m))
      simp_rw [h1] at htn
      exact tendsto_nhds_unique htn tendsto_const_nhds
    let w : kadecSphere b := ⟨w₀, Metric.mem_sphere.mpr (by rw [dist_zero_right]; exact hw₀_norm)⟩
    have ht_img : Filter.Tendsto (fun m => (kadecSphereHomeomorph b (ψ (u m))).1) Filter.atTop
        (nhds (kadecSphereHomeomorph b w).1) := by
      refine continuous_subtype_val.continuousAt.tendsto.comp
        ((kadecSphereHomeomorph b).continuous.continuousAt.tendsto.comp ?_)
      exact Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr hw₀
    have hu_eq : ∀ m, (kadecSphereHomeomorph b (ψ (u m))).1 = u_val m := fun m => by
      change ((kadecSphereHomeomorph b) ((kadecSphereHomeomorph b).symm (u m))).1 = u_val m
      rw [(kadecSphereHomeomorph b).apply_symm_apply]
    simp_rw [hu_eq] at ht_img
    have hzw : z = (kadecSphereHomeomorph b w).1 := tendsto_nhds_unique hu_tend ht_img
    rw [hzw]
    exact (kadecSphereHomeomorph b w).2
  · intro hzS
    refine ⟨S_img_subset_K_Y b hzS, Set.mem_iInter.mpr fun k => Set.mem_iUnion.mpr ?_⟩
    refine ⟨⟨z, hzS⟩, ?_⟩
    rw [Metric.mem_ball, dist_self]
    exact half_pos (hrad_pos k ⟨z, hzS⟩)

lemma K_Y_qSmul_notMem_S_img {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {x : HilbertCube}
    (hx : x ∈ K_Y b) : qSmul r (abs_le.mpr ⟨by linarith, by linarith⟩) x ∉ S_img b := by
  rintro ⟨y, hy⟩
  have hy_norm : kadecNorm b y.1.val = 1 := kadecSphere_norm b y
  by_cases hr_zero : r = 0
  · subst hr_zero
    have hq0 : qSmul 0 (abs_le.mpr ⟨by norm_num, by norm_num⟩) x =
        kadecEmbed b ⟨0, by simp⟩ := by
      apply HilbertCube.ext; intro n
      change 0 * x.val n = (1 / 4 : ℝ) * b.f n (0 : b.Y)
      simp [map_zero]
    rw [hq0] at hy
    have h0 : (0 : WithKadecNorm b) = y.1 :=
      congrArg (fun z : { z : WithKadecNorm b // ‖z‖ ≤ 1 } => z.1) (kadecEmbed_inj b hy.symm)
    have h0' : (0 : b.Y) = y.1.val := congrArg WithKadecNorm.val h0
    rw [← h0'] at hy_norm
    have hnorm0 : kadecNorm b (0 : b.Y) = 0 :=
      le_antisymm (by simpa using kadecNorm_le_six_norm b (0 : b.Y)) (kadecNorm_nonneg b 0)
    linarith
  · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
    unfold K_Y at hx
    rw [mem_closure_iff_seq_limit] at hx
    obtain ⟨u_val, hu_range, hu_tend⟩ := hx
    choose u hu_eq using hu_range
    have hcoord : ∀ n : ℕ, Filter.Tendsto (fun k => b.f n (r • (u k).1.val)) Filter.atTop
        (nhds (b.f n y.1.val)) := by
      intro n
      have hqt : Filter.Tendsto (fun k => (u_val k).val n) Filter.atTop (nhds (x.val n)) :=
        (continuous_hilbertCube_coord n).continuousAt.tendsto.comp hu_tend
      have hmul : Filter.Tendsto (fun k => 4 * r * (u_val k).val n) Filter.atTop
          (nhds (4 * r * x.val n)) :=
        tendsto_const_nhds.mul hqt
      have hlhs : ∀ k, b.f n (r • (u k).1.val) = 4 * r * (u_val k).val n := fun k => by
        rw [← hu_eq k, map_smul, smul_eq_mul]
        change r * b.f n (u k).1.val = 4 * r * ((1 / 4 : ℝ) * b.f n (u k).1.val)
        ring
      have hrhs : b.f n y.1.val = 4 * r * x.val n := by
        have hyn := congrArg (fun q : HilbertCube => q.val n) hy
        change (1 / 4 : ℝ) * b.f n y.1.val = r * x.val n at hyn
        linarith
      simp_rw [hlhs, hrhs]
      exact hmul
    have hlsc := kadecNorm_lsc b hcoord (by linarith : 0 < (1 - r) / 2)
    obtain ⟨k, hk⟩ := hlsc.exists
    have hkd_le : kadecNorm b (r • (u k).1.val) ≤ r := by
      rw [kadecNorm_smul, abs_of_pos hr_pos]
      have huk : kadecNorm b (u k).1.val ≤ 1 := (u k).2
      calc r * kadecNorm b (u k).1.val ≤ r * 1 := mul_le_mul_of_nonneg_left huk hr_pos.le
        _ = r := mul_one r
    linarith

lemma K_Y_approx_into_S_img {ε : ℝ} (hε : 0 < ε) :
    ∃ f : K_Y b → K_Y b, Continuous f ∧ (∀ x, (f x).1 ∈ S_img b) ∧ (∀ x, dist (f x) x < ε) := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε (by norm_num : (0 : ℝ) < 9))
    (by norm_num : (1 / 2 : ℝ) < 1)
  let δ : ℝ := min (1 / 4) (ε / 8)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_eps : 2 * δ ≤ ε / 4 := by linarith [min_le_right (1 / 4 : ℝ) (ε / 8)]
  let R : HilbertCube → WithKadecNorm b :=
    fun x => ⟨∑ k ∈ Finset.range N, (4 * x.val k) • b.e k⟩
  have hR_cont : Continuous R := by
    have hval : Continuous (fun x : HilbertCube => ∑ k ∈ Finset.range N, (4 * x.val k) • b.e k) :=
      continuous_finsetSum _ fun k _ =>
        (continuous_const.mul (continuous_hilbertCube_coord k)).smul continuous_const
    exact (withKadecNormCLE b).symm.continuous.comp hval
  have hR_bound : ∀ x ∈ K_Y b, ‖R x‖ ≤ 1 := by
    intro x hx
    have hsub : ∀ z ∈ Set.range (kadecEmbed b), ‖R z‖ ≤ 1 := by
      rintro _ ⟨u, rfl⟩
      have hRu : R (kadecEmbed b u) = ⟨b.P N u.1.val⟩ := by
        apply WithKadecNorm.ext
        change ∑ k ∈ Finset.range N, (4 * ((1 / 4 : ℝ) * b.f k u.1.val)) • b.e k = b.P N u.1.val
        rw [b.P_eq N u.1.val]
        refine Finset.sum_congr rfl fun k _ => by ring_nf
      rw [hRu]
      change kadecNorm b (b.P N u.1.val) ≤ 1
      exact (kadecNorm_P_le b N u.1.val).trans u.2
    have hcl : K_Y b ⊆ R ⁻¹' Metric.closedBall 0 1 :=
      closure_minimal (fun z hz => by simpa using hsub z hz)
        (Metric.isClosed_closedBall.preimage hR_cont)
    simpa using hcl hx
  let eN : WithKadecNorm b := ⟨b.e N⟩
  have heN_ge : 1 ≤ ‖eN‖ := by
    change 1 ≤ kadecNorm b (b.e N)
    calc (1 : ℝ) = ‖b.e N‖ := (b.norm_e N).symm
      _ ≤ kadecNorm b (b.e N) := norm_le_kadecNorm b _
  let v : K_Y b → WithKadecNorm b := fun x => (1 - δ) • R x.1
  have hv_cont : Continuous v :=
    (continuous_const : Continuous (fun _ : K_Y b => (1 - δ : ℝ))).smul (hR_cont.comp continuous_subtype_val)
  have hv_norm : ∀ x : K_Y b, ‖v x‖ ≤ 1 - δ := fun x => by
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    calc (1 - δ) * ‖R x.1‖ ≤ (1 - δ) * 1 := mul_le_mul_of_nonneg_left (hR_bound x.1 x.2) (by linarith)
      _ = 1 - δ := mul_one _
  let g : K_Y b → ℝ → ℝ := fun x t => ‖v x + t • eN‖
  have hg_cont : Continuous (fun p : K_Y b × ℝ => g p.1 p.2) :=
    ((hv_cont.comp continuous_fst).add (continuous_snd.smul continuous_const)).norm
  have hex_t : ∀ x : K_Y b, ∃ t ∈ Set.Icc (0 : ℝ) 2, g x t = 1 := by
    intro x
    have hg0 : g x 0 ≤ 1 - δ := by simpa [g] using hv_norm x
    have hg2 : 1 ≤ g x 2 := by
      dsimp [g]
      have h1 : ‖(2 : ℝ) • eN‖ - ‖-v x‖ ≤ ‖(2 : ℝ) • eN - (-v x)‖ := norm_sub_norm_le _ _
      have h2 : ‖(2 : ℝ) • eN‖ = 2 * ‖eN‖ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      rw [sub_neg_eq_add, add_comm, norm_neg] at h1
      linarith [hv_norm x]
    have hg_cont_x : Continuous (fun t : ℝ => g x t) :=
      ((continuous_const : Continuous (fun _ : ℝ => v x)).add
        (continuous_id.smul continuous_const)).norm
    exact intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 2) hg_cont_x.continuousOn
      ⟨by linarith [hv_norm x], hg2⟩
  have huniq_t : ∀ (x : K_Y b) {t₁ t₂ : ℝ}, 0 ≤ t₁ → 0 ≤ t₂ → g x t₁ = 1 → g x t₂ = 1 → t₁ = t₂ := by
    intro x t₁ t₂ ht1 ht2 hg1 hg2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have ht1_pos : 0 < t₁ := by
        rcases eq_or_lt_of_le ht1 with rfl | hp
        · dsimp [g] at hg1; rw [zero_smul, add_zero] at hg1; linarith [hv_norm x]
        · exact hp
      have ht2_pos : 0 < t₂ := lt_trans ht1_pos hlt
      let s : ℝ := t₁ / t₂
      have hs0 : 0 < s := div_pos ht1_pos ht2_pos
      have hs1 : s < 1 := (div_lt_one ht2_pos).mpr hlt
      have hst : s * t₂ = t₁ := div_mul_cancel₀ t₁ ht2_pos.ne'
      have hsplit : v x + t₁ • eN = (1 - s) • v x + s • (v x + t₂ • eN) := by
        rw [smul_add s (v x) (t₂ • eN), smul_smul s t₂ eN, hst]
        calc v x + t₁ • eN = ((1 - s) + s) • v x + t₁ • eN := by rw [sub_add_cancel, one_smul]
          _ = (1 - s) • v x + (s • v x + t₁ • eN) := by rw [add_smul, add_assoc]
      have hle : g x t₁ ≤ (1 - s) * ‖v x‖ + s * g x t₂ := by
        dsimp [g]
        rw [hsplit]
        calc ‖(1 - s) • v x + s • (v x + t₂ • eN)‖
            ≤ ‖(1 - s) • v x‖ + ‖s • (v x + t₂ • eN)‖ := norm_add_le _ _
          _ = (1 - s) * ‖v x‖ + s * ‖v x + t₂ • eN‖ := by
              rw [norm_smul (1 - s) (v x), norm_smul s (v x + t₂ • eN),
                Real.norm_of_nonneg (sub_nonneg.mpr hs1.le), Real.norm_of_nonneg hs0.le]
      rw [hg1, hg2, mul_one] at hle
      have h1 : (1 - s) * ‖v x‖ < (1 - s) * 1 :=
        mul_lt_mul_of_pos_left (by linarith [hv_norm x]) (sub_pos.mpr hs1)
      linarith
    · have ht2_pos : 0 < t₂ := by
        rcases eq_or_lt_of_le ht2 with rfl | hp
        · dsimp [g] at hg2; rw [zero_smul, add_zero] at hg2; linarith [hv_norm x]
        · exact hp
      have ht1_pos : 0 < t₁ := lt_trans ht2_pos hlt
      let s : ℝ := t₂ / t₁
      have hs0 : 0 < s := div_pos ht2_pos ht1_pos
      have hs1 : s < 1 := (div_lt_one ht1_pos).mpr hlt
      have hst : s * t₁ = t₂ := div_mul_cancel₀ t₂ ht1_pos.ne'
      have hsplit : v x + t₂ • eN = (1 - s) • v x + s • (v x + t₁ • eN) := by
        rw [smul_add s (v x) (t₁ • eN), smul_smul s t₁ eN, hst]
        calc v x + t₂ • eN = ((1 - s) + s) • v x + t₂ • eN := by rw [sub_add_cancel, one_smul]
          _ = (1 - s) • v x + (s • v x + t₂ • eN) := by rw [add_smul, add_assoc]
      have hle : g x t₂ ≤ (1 - s) * ‖v x‖ + s * g x t₁ := by
        dsimp [g]
        rw [hsplit]
        calc ‖(1 - s) • v x + s • (v x + t₁ • eN)‖
            ≤ ‖(1 - s) • v x‖ + ‖s • (v x + t₁ • eN)‖ := norm_add_le _ _
          _ = (1 - s) * ‖v x‖ + s * ‖v x + t₁ • eN‖ := by
              rw [norm_smul (1 - s) (v x), norm_smul s (v x + t₁ • eN),
                Real.norm_of_nonneg (sub_nonneg.mpr hs1.le), Real.norm_of_nonneg hs0.le]
      rw [hg1, hg2, mul_one] at hle
      have h1 : (1 - s) * ‖v x‖ < (1 - s) * 1 :=
        mul_lt_mul_of_pos_left (by linarith [hv_norm x]) (sub_pos.mpr hs1)
      linarith
  choose t_val ht_mem ht_eq using hex_t
  have ht_cont : Continuous t_val := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [Metric.continuousAt_iff]
    intro η hη
    let Kη : Set ℝ := Set.Icc (0 : ℝ) 2 \ Metric.ball (t_val x) η
    by_cases hK_ne : Kη.Nonempty
    · have hK_comp : IsCompact Kη := isCompact_Icc.diff Metric.isOpen_ball
      have hf_cont : ContinuousOn (fun t : ℝ => |g x t - 1|) Kη :=
        (((hg_cont.comp (continuous_const.prodMk continuous_id)).sub continuous_const).abs).continuousOn
      obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := hK_comp.exists_isMinOn hK_ne hf_cont
      let m : ℝ := |g x t₀ - 1|
      have hm_pos : 0 < m := by
        refine abs_pos.mpr (sub_ne_zero.mpr fun heq => ?_)
        have hteq := huniq_t x ht₀_mem.1.1 (ht_mem x).1 heq (ht_eq x)
        have hnot : t₀ ∉ Metric.ball (t_val x) η := ht₀_mem.2
        rw [hteq] at hnot
        exact hnot (Metric.mem_ball_self hη)
      obtain ⟨r, hr_pos, hr_spec⟩ := Metric.continuousAt_iff.mp hv_cont.continuousAt m hm_pos
      refine ⟨r, hr_pos, fun {y} hy => ?_⟩
      by_contra hnot
      have hyK : t_val y ∈ Kη := ⟨ht_mem y, hnot⟩
      have hmin : m ≤ |g x (t_val y) - 1| := ht₀_min hyK
      have hdiff : |g y (t_val y) - g x (t_val y)| ≤ dist (v y) (v x) := by
        rw [dist_eq_norm]
        exact abs_norm_sub_norm_le _ _ |>.trans (by
          have heq : (v y + t_val y • eN) - (v x + t_val y • eN) = v y - v x := by abel
          rw [heq])
      have hlt : |g y (t_val y) - g x (t_val y)| < m := lt_of_le_of_lt hdiff (hr_spec hy)
      rw [ht_eq y] at hlt
      rw [abs_sub_comm] at hlt
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hK_ne
      refine ⟨1, one_pos, fun {y} _ => ?_⟩
      by_contra hnot
      have : t_val y ∈ Kη := ⟨ht_mem y, hnot⟩
      rw [hK_ne] at this
      exact this
  let φ : K_Y b → WithKadecNorm b := fun x => v x + t_val x • eN
  have hφ_cont : Continuous φ := hv_cont.add (ht_cont.smul continuous_const)
  have hφ_norm : ∀ x : K_Y b, ‖φ x‖ = 1 := fun x => ht_eq x
  let f : K_Y b → K_Y b := fun x =>
    ⟨kadecEmbed b ⟨φ x, le_of_eq (hφ_norm x)⟩,
      S_img_subset_K_Y b ⟨⟨φ x, Metric.mem_sphere.mpr (by rw [dist_zero_right]; exact hφ_norm x)⟩, rfl⟩⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · refine Continuous.subtype_mk ?_ _
    exact (kadecEmbed_continuous b).comp (hφ_cont.subtype_mk _)
  · intro x
    exact ⟨⟨φ x, Metric.mem_sphere.mpr (by rw [dist_zero_right]; exact hφ_norm x)⟩, rfl⟩
  · intro x
    have hq := qDist_tail_le (f x).1 x.1 N
    have hfin : ∑ k ∈ Finset.range N, (2 : ℝ) ^ (-(k : ℤ)) * |(f x).1.val k - x.1.val k| ≤ ε / 4 := by
      have hterm : ∀ k ∈ Finset.range N, (f x).1.val k = (1 - δ) * x.1.val k := by
        intro k hk
        have hk_ne : k ≠ N := (Finset.mem_range.mp hk).ne
        change (1 / 4 : ℝ) * b.f k ((1 - δ) • (R x.1).val + t_val x • b.e N) = (1 - δ) * x.1.val k
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, b.biorth k N, if_neg hk_ne,
          mul_zero, add_zero]
        dsimp [R]
        rw [map_sum]
        simp_rw [map_smul, smul_eq_mul, b.biorth k]
        rw [Finset.sum_eq_single k]
        · simp; ring
        · intro j _ hjk; rw [if_neg (Ne.symm hjk), mul_zero]
        · intro hkn; exact absurd hk hkn
      calc ∑ k ∈ Finset.range N, (2 : ℝ) ^ (-(k : ℤ)) * |(f x).1.val k - x.1.val k|
          = ∑ k ∈ Finset.range N, (2 : ℝ) ^ (-(k : ℤ)) * |((1 - δ) * x.1.val k) - x.1.val k| := by
            refine Finset.sum_congr rfl fun k hk => by rw [hterm k hk]
        _ = ∑ k ∈ Finset.range N, (2 : ℝ) ^ (-(k : ℤ)) * (δ * |x.1.val k|) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [show ((1 - δ) * x.1.val k) - x.1.val k = (-δ) * x.1.val k by ring,
              abs_mul, abs_neg, abs_of_pos hδ_pos]
        _ ≤ ∑ k ∈ Finset.range N, δ * (1 / 2 : ℝ) ^ k := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hxk : |x.1.val k| ≤ 1 := x.1.bound k
            have hpow : (2 : ℝ) ^ (-(k : ℤ)) = (1 / 2 : ℝ) ^ k := by
              rw [zpow_neg, zpow_natCast, inv_eq_one_div, one_div_pow]
            rw [hpow]
            calc (1 / 2 : ℝ) ^ k * (δ * |x.1.val k|)
                ≤ (1 / 2 : ℝ) ^ k * (δ * 1) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxk hδ_pos.le) (by positivity)
              _ = δ * (1 / 2 : ℝ) ^ k := by ring
        _ = δ * ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k := (Finset.mul_sum _ _ _).symm
        _ ≤ δ * 2 := by
            refine mul_le_mul_of_nonneg_left ?_ hδ_pos.le
            calc ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k
                ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ k :=
                  summable_geometric_two.sum_le_tsum (Finset.range N) (fun _ _ => by positivity)
              _ = 2 := tsum_geometric_two
        _ ≤ ε / 4 := by linarith
    change dist (f x).1 x.1 < ε
    linarith


end CompactConvexKY

end Module5

-- Independent proof (Module 6): Keller theorem via Minkowski gauges and Brown inverse limit
section Module6

structure QBody (K : Set HilbertCube) : Prop where
  compact : IsCompact K
  convex : ∀ {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {x y : HilbertCube},
    x ∈ K → y ∈ K → qConvex t ht0 ht1 x y ∈ K
  smul_mem : ∀ {r : ℝ} (hr : |r| ≤ 1) {x : HilbertCube}, x ∈ K → qSmul r hr x ∈ K
  zero_mem : qZero ∈ K
  basis_mem : ∀ n : ℕ, qBasis n (1 / 24 : ℝ) (by norm_num) ∈ K

def projFin (n : ℕ) (x : HilbertCube) : Fin n → ℝ :=
  fun i => x.val i.1

lemma continuous_projFin (n : ℕ) : Continuous (projFin n) :=
  continuous_pi fun i => continuous_hilbertCube_coord i.1

def K_fin (K : Set HilbertCube) (n : ℕ) : Set (Fin n → ℝ) :=
  projFin n '' K

def dropLast (n : ℕ) (z : Fin (n + 1) → ℝ) : Fin n → ℝ :=
  fun i => z i.castSucc

lemma continuous_dropLast (n : ℕ) : Continuous (dropLast n) :=
  continuous_pi fun i => continuous_apply i.castSucc

private lemma norm_dropLast_le (n : ℕ) (z : Fin (n + 1) → ℝ) :
    ‖dropLast n z‖ ≤ ‖z‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg z)]
  intro i
  change ‖z i.castSucc‖ ≤ ‖z‖
  exact norm_le_pi_norm z i.castSucc

lemma isCompact_K_fin {K : Set HilbertCube} (hK : QBody K) (n : ℕ) :
    IsCompact (K_fin K n) :=
  hK.compact.image (continuous_projFin n)

lemma isClosed_K_fin {K : Set HilbertCube} (hK : QBody K) (n : ℕ) :
    IsClosed (K_fin K n) :=
  (isCompact_K_fin hK n).isClosed

lemma K_fin_convex {K : Set HilbertCube} (hK : QBody K) (n : ℕ) :
    Convex ℝ (K_fin K n) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  have ha1 : a ≤ 1 := by linarith
  refine ⟨qConvex b hb (by linarith) x y, hK.convex hb (by linarith) hx hy, ?_⟩
  ext i
  change (1 - b) * x.val i.1 + b * y.val i.1 = a * x.val i.1 + b * y.val i.1
  rw [show 1 - b = a by linarith]

lemma K_fin_zero_mem {K : Set HilbertCube} (hK : QBody K) (n : ℕ) :
    (0 : Fin n → ℝ) ∈ K_fin K n :=
  ⟨qZero, hK.zero_mem, by ext i; rfl⟩

lemma K_fin_neg_mem {K : Set HilbertCube} (hK : QBody K) (n : ℕ) {u : Fin n → ℝ}
    (hu : u ∈ K_fin K n) : -u ∈ K_fin K n := by
  rcases hu with ⟨x, hx, rfl⟩
  refine ⟨qSmul (-1) (by norm_num) x, hK.smul_mem (by norm_num) hx, ?_⟩
  ext i
  change -1 * x.val i.1 = -(x.val i.1)
  ring

lemma K_fin_norm_le_one {K : Set HilbertCube} (_hK : QBody K) (n : ℕ) {u : Fin n → ℝ}
    (hu : u ∈ K_fin K n) : ‖u‖ ≤ 1 := by
  rcases hu with ⟨x, _, rfl⟩
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  simpa [Real.norm_eq_abs, projFin] using x.bound i.1

lemma K_fin_ball_subset {K : Set HilbertCube} (hK : QBody K) (n : ℕ) :
    Metric.closedBall (0 : Fin n → ℝ) (1 / (24 * (n + 1 : ℝ))) ⊆ K_fin K n := by
  intro u hu
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)] at hu
  let α : Fin n → ℝ := fun i => 24 * |u i|
  have hα_nonneg : ∀ i : Fin n, 0 ≤ α i := fun i => mul_nonneg (by norm_num) (abs_nonneg _)
  have hα_le : ∀ i : Fin n, α i ≤ 1 / (n + 1 : ℝ) := fun i => by
    have hi : |u i| ≤ 1 / (24 * (n + 1 : ℝ)) := by
      simpa [Real.norm_eq_abs] using hu i
    calc α i = 24 * |u i| := rfl
      _ ≤ 24 * (1 / (24 * (n + 1 : ℝ))) := mul_le_mul_of_nonneg_left hi (by norm_num)
      _ = 1 / (n + 1 : ℝ) := by field_simp
  have hsum_le : ∑ i : Fin n, α i ≤ 1 := by
    calc ∑ i : Fin n, α i
        ≤ ∑ _ : Fin n, (1 / (n + 1 : ℝ)) := Finset.sum_le_sum fun i _ => hα_le i
      _ = (n : ℝ) / ((n : ℝ) + 1) := by simp; ring
      _ ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  let v : Option (Fin n) → Fin n → ℝ := fun o =>
    match o with
    | none => 0
    | some i => (if 0 ≤ u i then (1 / 24 : ℝ) else -(1 / 24 : ℝ)) • Pi.single i (1 : ℝ)
  have hv_mem : ∀ o ∈ (Finset.univ : Finset (Option (Fin n))), v o ∈ K_fin K n := by
    intro o _
    cases o with
    | none => exact K_fin_zero_mem hK n
    | some i =>
      have hpos : ((1 / 24 : ℝ) • Pi.single i (1 : ℝ) : Fin n → ℝ) ∈ K_fin K n := by
        refine ⟨qBasis i.1 (1 / 24 : ℝ) (by norm_num), hK.basis_mem i.1, ?_⟩
        ext j
        change (if j.1 = i.1 then (1 / 24 : ℝ) else 0) =
          (1 / 24 : ℝ) * Pi.single (M := fun _ => ℝ) i (1 : ℝ) j
        by_cases hij : j = i
        · subst hij; simp
        · have hne : j.1 ≠ i.1 := fun h => hij (Fin.ext h)
          simp [hne, hij]
      by_cases hi : 0 ≤ u i
      · dsimp [v]; rw [if_pos hi]; exact hpos
      · dsimp [v]; rw [if_neg hi, neg_smul]; exact K_fin_neg_mem hK n hpos
  let w : Option (Fin n) → ℝ := fun o =>
    match o with
    | none => 1 - ∑ i : Fin n, α i
    | some i => α i
  have hw_nonneg : ∀ o ∈ (Finset.univ : Finset (Option (Fin n))), 0 ≤ w o := by
    intro o _
    cases o with
    | none => linarith
    | some i => exact hα_nonneg i
  have hw_sum : ∑ o ∈ (Finset.univ : Finset (Option (Fin n))), w o = 1 := by
    rw [Fintype.sum_option]
    dsimp [w]
    ring
  have hu_eq : ∑ o ∈ (Finset.univ : Finset (Option (Fin n))), w o • v o = u := by
    rw [Fintype.sum_option]
    dsimp [w, v]
    rw [smul_zero, zero_add]
    ext j
    rw [Finset.sum_apply]
    rw [Finset.sum_eq_single j]
    · simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one, α]
      by_cases hj : 0 ≤ u j
      · simp only [hj, ↓reduceIte, abs_of_nonneg hj]; ring
      · simp only [hj, ↓reduceIte, abs_of_neg (lt_of_not_ge hj)]; ring
    · intro i _ hij
      simp only [Pi.smul_apply, smul_eq_mul]
      split_ifs <;> simp [Pi.single_eq_of_ne hij.symm]
    · intro hjn; exact absurd (Finset.mem_univ j) hjn
  rw [← hu_eq]
  exact (K_fin_convex hK n).sum_mem hw_nonneg hw_sum hv_mem

lemma K_fin_dropLast_surj {K : Set HilbertCube} (n : ℕ) {z : Fin (n + 1) → ℝ}
    (hz : z ∈ K_fin K (n + 1)) : dropLast n z ∈ K_fin K n := by
  rcases hz with ⟨x, hx, rfl⟩
  exact ⟨x, hx, rfl⟩

section MinkowskiGauge

structure ConvexBody (m : ℕ) (C : Set (Fin m → ℝ)) (r : ℝ) : Prop where
  r_pos : 0 < r
  closed : IsClosed C
  convex : Convex ℝ C
  ball_sub : Metric.closedBall (0 : Fin m → ℝ) r ⊆ C
  sub_ball : C ⊆ Metric.closedBall (0 : Fin m → ℝ) 1

private lemma convexBody_zero_mem {m : ℕ} {C : Set (Fin m → ℝ)} {r : ℝ}
    (hC : ConvexBody m C r) : (0 : Fin m → ℝ) ∈ C :=
  hC.ball_sub (Metric.mem_closedBall_self hC.r_pos.le)

private def gaugeSet {m : ℕ} (C : Set (Fin m → ℝ)) (z : Fin m → ℝ) : Set ℝ :=
  { t : ℝ | 0 < t ∧ ∃ c ∈ C, z = t • c }

private lemma gaugeSet_nonempty {m : ℕ} {C : Set (Fin m → ℝ)} {r : ℝ}
    (hC : ConvexBody m C r) (z : Fin m → ℝ) : (gaugeSet C z).Nonempty := by
  let t : ℝ := r⁻¹ * ‖z‖ + 1
  have ht : 0 < t := add_pos_of_nonneg_of_pos (mul_nonneg (inv_nonneg.mpr hC.r_pos.le) (norm_nonneg _)) zero_lt_one
  refine ⟨t, ht, t⁻¹ • z, hC.ball_sub ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_pos.mpr ht).le]
    rw [inv_mul_le_iff₀ ht]
    have h1 : ‖z‖ ≤ t * r := by
      dsimp [t]
      calc ‖z‖ = r * (r⁻¹ * ‖z‖) := (mul_inv_cancel_left₀ hC.r_pos.ne' _).symm
        _ ≤ r * (r⁻¹ * ‖z‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) hC.r_pos.le
        _ = (r⁻¹ * ‖z‖ + 1) * r := mul_comm _ _
    exact h1
  · rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]

private lemma gaugeSet_bddBelow {m : ℕ} (C : Set (Fin m → ℝ)) (z : Fin m → ℝ) :
    BddBelow (gaugeSet C z) :=
  ⟨0, fun _ ht => ht.1.le⟩

private def minkowskiGauge {m : ℕ} (C : Set (Fin m → ℝ)) (z : Fin m → ℝ) : ℝ :=
  sInf (gaugeSet C z)

private lemma minkowskiGauge_nonneg {m : ℕ} (C : Set (Fin m → ℝ)) (z : Fin m → ℝ) :
    0 ≤ minkowskiGauge C z :=
  Real.sInf_nonneg fun _ ht => ht.1.le

private lemma norm_le_of_mem_gaugeSet {m : ℕ} {C : Set (Fin m → ℝ)} {r : ℝ}
    (hC : ConvexBody m C r) {z : Fin m → ℝ} {t : ℝ} (ht : t ∈ gaugeSet C z) :
    ‖z‖ ≤ t := by
  rcases ht with ⟨ht0, c, hc, rfl⟩
  have hnc : ‖c‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hC.sub_ball hc
  rw [norm_smul, Real.norm_of_nonneg ht0.le]
  calc t * ‖c‖ ≤ t * 1 := mul_le_mul_of_nonneg_left hnc ht0.le
    _ = t := mul_one t

private lemma norm_le_minkowskiGauge {m : ℕ} {C : Set (Fin m → ℝ)} {r : ℝ}
    (hC : ConvexBody m C r) (z : Fin m → ℝ) :
    ‖z‖ ≤ minkowskiGauge C z :=
  le_csInf (gaugeSet_nonempty hC z) fun _ ht => norm_le_of_mem_gaugeSet hC ht

private lemma minkowskiGauge_le_div {m : ℕ} {C : Set (Fin m → ℝ)} {r : ℝ}
    (hC : ConvexBody m C r) (z : Fin m → ℝ) :
    minkowskiGauge C z ≤ r⁻¹ * ‖z‖ := by
  by_cases hz : z = 0
  · subst hz
    rw [norm_zero, mul_zero]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    exact csInf_le (gaugeSet_bddBelow C 0) ⟨hε, 0, convexBody_zero_mem hC, (smul_zero ε).symm⟩
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let t : ℝ := r⁻¹ * ‖z‖
    have ht : 0 < t := mul_pos (inv_pos.mpr hC.r_pos) hz_pos
    refine csInf_le (gaugeSet_bddBelow C z) ⟨ht, t⁻¹ • z, hC.ball_sub ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_pos.mpr ht).le]
      dsimp [t]
      rw [inv_mul_le_iff₀ (mul_pos (inv_pos.mpr hC.r_pos) hz_pos)]
      exact le_of_eq (by rw [mul_comm r⁻¹ ‖z‖, mul_assoc, inv_mul_cancel₀ hC.r_pos.ne', mul_one])
    · rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]

private lemma mem_gaugeSet_of_gt {m : ℕ} {C : Set (Fin m → ℝ)} {r : ℝ}
    (hC : ConvexBody m C r) {z : Fin m → ℝ} {t : ℝ} (ht : minkowskiGauge C z < t) :
    t ∈ gaugeSet C z := by
  obtain ⟨s, hs_mem, hs_lt⟩ := exists_lt_of_csInf_lt (gaugeSet_nonempty hC z) ht
  rcases hs_mem with ⟨hs0, c, hc, rfl⟩
  have ht0 : 0 < t := lt_trans hs0 hs_lt
  have hratio : 0 ≤ s / t := (div_pos hs0 ht0).le
  have hratio1 : s / t ≤ 1 := (div_le_one ht0).mpr hs_lt.le
  let c' : Fin m → ℝ := (s / t) • c + (1 - s / t) • (0 : Fin m → ℝ)
  have hc' : c' ∈ C := hC.convex hc (convexBody_zero_mem hC) hratio (sub_nonneg.mpr hratio1) (by ring)
  refine ⟨ht0, c', hc', ?_⟩
  dsimp [c']
  rw [smul_zero, add_zero, smul_smul, mul_div_cancel₀ _ ht0.ne']

private lemma minkowskiGauge_smul {m : ℕ} {C : Set (Fin m → ℝ)} {r : ℝ}
    (hC : ConvexBody m C r) {a : ℝ} (ha : 0 ≤ a) (z : Fin m → ℝ) :
    minkowskiGauge C (a • z) = a * minkowskiGauge C z := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_smul, zero_mul]
    have h0 := minkowskiGauge_le_div hC 0
    rw [norm_zero, mul_zero] at h0
    exact le_antisymm h0 (minkowskiGauge_nonneg C 0)
  · refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      have ht : minkowskiGauge C z < minkowskiGauge C z + ε / a := by linarith [div_pos hε ha_pos]
      obtain ⟨ht0, c, hc, hzc⟩ := mem_gaugeSet_of_gt hC ht
      refine le_trans (csInf_le (gaugeSet_bddBelow C (a • z))
        ⟨mul_pos ha_pos ht0, c, hc, ?_⟩) ?_
      · rw [mul_smul, ← hzc]
      · exact le_of_eq (by field_simp [ha_pos.ne'])
    · rw [← le_div_iff₀' ha_pos]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have ht : minkowskiGauge C (a • z) < minkowskiGauge C (a • z) + a * ε := by
        linarith [mul_pos ha_pos hε]
      obtain ⟨ht0, c, hc, haz⟩ := mem_gaugeSet_of_gt hC ht
      have h1 : minkowskiGauge C z ≤ a⁻¹ * (minkowskiGauge C (a • z) + a * ε) := by
        refine csInf_le (gaugeSet_bddBelow C z) ⟨mul_pos (inv_pos.mpr ha_pos) ht0, c, hc, ?_⟩
        have hz_eq : z = a⁻¹ • (a • z) := by rw [smul_smul, inv_mul_cancel₀ ha_pos.ne', one_smul]
        calc z = a⁻¹ • (a • z) := hz_eq
          _ = a⁻¹ • ((minkowskiGauge C (a • z) + a * ε) • c) := congrArg (a⁻¹ • ·) haz
          _ = (a⁻¹ * (minkowskiGauge C (a • z) + a * ε)) • c := smul_smul _ _ _
      calc minkowskiGauge C z
          ≤ a⁻¹ * (minkowskiGauge C (a • z) + a * ε) := h1
        _ = minkowskiGauge C (a • z) / a + ε := by field_simp [ha_pos.ne']

private lemma minkowskiGauge_add {m : ℕ} {C : Set (Fin m → ℝ)} {r : ℝ}
    (hC : ConvexBody m C r) (x y : Fin m → ℝ) :
    minkowskiGauge C (x + y) ≤ minkowskiGauge C x + minkowskiGauge C y := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hx : minkowskiGauge C x < minkowskiGauge C x + ε / 2 := by linarith
  have hy : minkowskiGauge C y < minkowskiGauge C y + ε / 2 := by linarith
  obtain ⟨tx0, cx, hcx, hxeq⟩ := mem_gaugeSet_of_gt hC hx
  obtain ⟨ty0, cy, hcy, hyeq⟩ := mem_gaugeSet_of_gt hC hy
  let tx := minkowskiGauge C x + ε / 2
  let ty := minkowskiGauge C y + ε / 2
  have hs0 : 0 < tx + ty := add_pos tx0 ty0
  let c : Fin m → ℝ := (tx / (tx + ty)) • cx + (ty / (tx + ty)) • cy
  have hc : c ∈ C := hC.convex hcx hcy (div_pos tx0 hs0).le (div_pos ty0 hs0).le
    (by field_simp [hs0.ne'])
  have hxy_mem : tx + ty ∈ gaugeSet C (x + y) := by
    refine ⟨hs0, c, hc, ?_⟩
    dsimp [c]
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs0.ne', mul_div_cancel₀ _ hs0.ne',
      ← hxeq, ← hyeq]
  calc minkowskiGauge C (x + y) ≤ tx + ty := csInf_le (gaugeSet_bddBelow C (x + y)) hxy_mem
    _ = minkowskiGauge C x + minkowskiGauge C y + ε := by dsimp [tx, ty]; ring

private lemma minkowskiGauge_lipschitz {m : ℕ} {C : Set (Fin m → ℝ)} {r : ℝ}
    (hC : ConvexBody m C r) (x y : Fin m → ℝ) :
    |minkowskiGauge C x - minkowskiGauge C y| ≤ r⁻¹ * ‖x - y‖ := by
  rw [abs_sub_le_iff]
  constructor
  · have h1 := minkowskiGauge_add hC (x - y) y
    rw [sub_add_cancel] at h1
    linarith [minkowskiGauge_le_div hC (x - y)]
  · have h1 := minkowskiGauge_add hC (y - x) x
    rw [sub_add_cancel] at h1
    have hrev : ‖y - x‖ = ‖x - y‖ := norm_sub_rev y x
    have hdiv := minkowskiGauge_le_div hC (y - x)
    rw [hrev] at hdiv
    linarith

private lemma continuous_minkowskiGauge {m : ℕ} {C : Set (Fin m → ℝ)} {r : ℝ}
    (hC : ConvexBody m C r) : Continuous (minkowskiGauge C) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨r * ε, mul_pos hC.r_pos hε, fun {y} hy => ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hy
  calc |minkowskiGauge C y - minkowskiGauge C x|
      ≤ r⁻¹ * ‖y - x‖ := minkowskiGauge_lipschitz hC y x
    _ < r⁻¹ * (r * ε) := mul_lt_mul_of_pos_left hy (inv_pos.mpr hC.r_pos)
    _ = ε := by rw [← mul_assoc, inv_mul_cancel₀ hC.r_pos.ne', one_mul]

private lemma mem_iff_minkowskiGauge_le_one {m : ℕ} {C : Set (Fin m → ℝ)} {r : ℝ}
    (hC : ConvexBody m C r) (z : Fin m → ℝ) :
    z ∈ C ↔ minkowskiGauge C z ≤ 1 := by
  constructor
  · intro hz
    exact csInf_le (gaugeSet_bddBelow C z) ⟨zero_lt_one, z, hz, (one_smul ℝ z).symm⟩
  · intro hle
    by_cases hz : z = 0
    · subst hz; exact convexBody_zero_mem hC
    · have hg_pos : 0 < minkowskiGauge C z :=
        lt_of_lt_of_le (norm_pos_iff.mpr hz) (norm_le_minkowskiGauge hC z)
      have hseq : ∀ k : ℕ, ∃ c ∈ C, (minkowskiGauge C z + ((k + 1 : ℝ)⁻¹)) • c = z := by
        intro k
        obtain ⟨_, c, hc, heq⟩ := mem_gaugeSet_of_gt hC
          (by linarith [inv_pos.mpr (by positivity : (0 : ℝ) < k + 1)] :
            minkowskiGauge C z < minkowskiGauge C z + (k + 1 : ℝ)⁻¹)
        exact ⟨c, hc, heq.symm⟩
      choose ck hck_mem hck_eq using hseq
      have hct : Filter.Tendsto ck Filter.atTop (nhds ((minkowskiGauge C z)⁻¹ • z)) := by
        have hadd0 : Filter.Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp
            (Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop)
        have ht_inv : Filter.Tendsto (fun k : ℕ => (minkowskiGauge C z + (k + 1 : ℝ)⁻¹)⁻¹)
            Filter.atTop (nhds (minkowskiGauge C z + 0)⁻¹) := by
          refine Filter.Tendsto.inv₀ ?_ (by linarith)
          exact tendsto_const_nhds.add hadd0
        have ht_inv' : Filter.Tendsto (fun k : ℕ => (minkowskiGauge C z + (k + 1 : ℝ)⁻¹)⁻¹)
            Filter.atTop (nhds (minkowskiGauge C z)⁻¹) := by
          simpa using ht_inv
        have hck_smul : ∀ k : ℕ, ck k = (minkowskiGauge C z + (k + 1 : ℝ)⁻¹)⁻¹ • z := fun k => by
          calc ck k = ((minkowskiGauge C z + (k + 1 : ℝ)⁻¹)⁻¹ *
                (minkowskiGauge C z + (k + 1 : ℝ)⁻¹)) • ck k := by
                rw [inv_mul_cancel₀ (by positivity), one_smul]
            _ = (minkowskiGauge C z + (k + 1 : ℝ)⁻¹)⁻¹ • z := by
                rw [mul_smul, hck_eq k]
        change Filter.Tendsto (fun k : ℕ => ck k) Filter.atTop (nhds ((minkowskiGauge C z)⁻¹ • z))
        rw [show (fun k : ℕ => ck k) = fun k : ℕ => (minkowskiGauge C z + (k + 1 : ℝ)⁻¹)⁻¹ • z from funext hck_smul]
        exact ht_inv'.smul tendsto_const_nhds
      have hmem_unit : (minkowskiGauge C z)⁻¹ • z ∈ C :=
        hC.closed.mem_of_tendsto hct (Filter.Eventually.of_forall hck_mem)
      have hz_conv : z = (minkowskiGauge C z) • ((minkowskiGauge C z)⁻¹ • z) +
          (1 - minkowskiGauge C z) • (0 : Fin m → ℝ) := by
        rw [smul_zero, add_zero, smul_smul, mul_inv_cancel₀ hg_pos.ne', one_smul]
      rw [hz_conv]
      exact hC.convex hmem_unit (convexBody_zero_mem hC) hg_pos.le (sub_nonneg.mpr hle) (by ring)

private def radialGaugeHomeo {m : ℕ} {C₁ C₂ : Set (Fin m → ℝ)} {r₁ r₂ δ : ℝ}
    (hC₁ : ConvexBody m C₁ r₁) (hC₂ : ConvexBody m C₂ r₂)
    (_hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hsub : C₂ ⊆ C₁) (hshrink : ∀ z ∈ C₁, (1 - δ) • z ∈ C₂) :
    { e : C₁ ≃ₜ C₂ // ∀ z : C₁, ‖(e z).1 - z.1‖ ≤ δ * ‖z.1‖ } := by
  classical
  have hgauge_le : ∀ z : Fin m → ℝ, minkowskiGauge C₁ z ≤ minkowskiGauge C₂ z := fun z => by
    refine le_csInf (gaugeSet_nonempty hC₂ z) ?_
    rintro t ⟨ht0, c, hc, rfl⟩
    exact csInf_le (gaugeSet_bddBelow C₁ (t • c)) ⟨ht0, c, hsub hc, rfl⟩
  have hgauge_ub : ∀ z : Fin m → ℝ, (1 - δ) * minkowskiGauge C₂ z ≤ minkowskiGauge C₁ z := fun z => by
    by_cases hz : z = 0
    · subst hz
      have h1 := minkowskiGauge_le_div hC₁ 0
      have h2 := minkowskiGauge_le_div hC₂ 0
      rw [norm_zero, mul_zero] at h1 h2
      have g1 : minkowskiGauge C₁ 0 = 0 := le_antisymm h1 (minkowskiGauge_nonneg C₁ 0)
      have g2 : minkowskiGauge C₂ 0 = 0 := le_antisymm h2 (minkowskiGauge_nonneg C₂ 0)
      rw [g1, g2, mul_zero]
    · have hg2_pos : 0 < minkowskiGauge C₂ z :=
        lt_of_lt_of_le (norm_pos_iff.mpr hz) (norm_le_minkowskiGauge hC₂ z)
      have hm : minkowskiGauge C₂ ((1 - δ) • z) ≤ minkowskiGauge C₁ z := by
        refine le_csInf (gaugeSet_nonempty hC₁ z) ?_
        rintro t ⟨ht0, c, hc, rfl⟩
        refine csInf_le (gaugeSet_bddBelow C₂ ((1 - δ) • t • c)) ?_
        refine ⟨ht0, (1 - δ) • c, hshrink c hc, ?_⟩
        rw [smul_smul, smul_smul, mul_comm]
      rwa [minkowskiGauge_smul hC₂ (sub_nonneg.mpr hδ1.le)] at hm
  let fwd : (Fin m → ℝ) → (Fin m → ℝ) := fun z =>
    if z = 0 then 0 else (minkowskiGauge C₁ z / minkowskiGauge C₂ z) • z
  let bwd : (Fin m → ℝ) → (Fin m → ℝ) := fun z =>
    if z = 0 then 0 else (minkowskiGauge C₂ z / minkowskiGauge C₁ z) • z
  have hpos1 : ∀ z : Fin m → ℝ, z ≠ 0 → 0 < minkowskiGauge C₁ z := fun z hz =>
    lt_of_lt_of_le (norm_pos_iff.mpr hz) (norm_le_minkowskiGauge hC₁ z)
  have hpos2 : ∀ z : Fin m → ℝ, z ≠ 0 → 0 < minkowskiGauge C₂ z := fun z hz =>
    lt_of_lt_of_le (norm_pos_iff.mpr hz) (norm_le_minkowskiGauge hC₂ z)
  have hfwd_gauge : ∀ z : Fin m → ℝ, minkowskiGauge C₂ (fwd z) = minkowskiGauge C₁ z := fun z => by
    by_cases hz : z = 0
    · subst hz
      dsimp [fwd]; rw [if_pos rfl]
      have h1 : minkowskiGauge C₁ 0 = 0 :=
        le_antisymm (by simpa using minkowskiGauge_le_div hC₁ 0) (minkowskiGauge_nonneg C₁ 0)
      have h2 : minkowskiGauge C₂ 0 = 0 :=
        le_antisymm (by simpa using minkowskiGauge_le_div hC₂ 0) (minkowskiGauge_nonneg C₂ 0)
      rw [h1, h2]
    · dsimp [fwd]; rw [if_neg hz]
      have hg1 := hpos1 z hz
      have hg2 := hpos2 z hz
      rw [minkowskiGauge_smul hC₂ (div_pos hg1 hg2).le, div_mul_cancel₀ _ hg2.ne']
  have hbwd_gauge : ∀ z : Fin m → ℝ, minkowskiGauge C₁ (bwd z) = minkowskiGauge C₂ z := fun z => by
    by_cases hz : z = 0
    · subst hz
      dsimp [bwd]; rw [if_pos rfl]
      have h1 : minkowskiGauge C₁ 0 = 0 :=
        le_antisymm (by simpa using minkowskiGauge_le_div hC₁ 0) (minkowskiGauge_nonneg C₁ 0)
      have h2 : minkowskiGauge C₂ 0 = 0 :=
        le_antisymm (by simpa using minkowskiGauge_le_div hC₂ 0) (minkowskiGauge_nonneg C₂ 0)
      rw [h1, h2]
    · dsimp [bwd]; rw [if_neg hz]
      have hg1 := hpos1 z hz
      have hg2 := hpos2 z hz
      rw [minkowskiGauge_smul hC₁ (div_pos hg2 hg1).le, div_mul_cancel₀ _ hg1.ne']
  have hfwd_left : ∀ z : Fin m → ℝ, bwd (fwd z) = z := fun z => by
    by_cases hz : z = 0
    · subst hz; dsimp [fwd, bwd]; rw [if_pos rfl, if_pos rfl]
    · have hg1 := hpos1 z hz
      have hg2 := hpos2 z hz
      have hfwd_ne : fwd z ≠ 0 := by
        dsimp [fwd]; rw [if_neg hz]
        exact smul_ne_zero (div_pos hg1 hg2).ne' hz
      have hc_eq : minkowskiGauge C₁ (fwd z) =
          (minkowskiGauge C₁ z / minkowskiGauge C₂ z) * minkowskiGauge C₁ z := by
        dsimp [fwd]; rw [if_neg hz]
        rw [minkowskiGauge_smul hC₁ (div_pos hg1 hg2).le]
      dsimp [bwd]; rw [if_neg hfwd_ne, hfwd_gauge, hc_eq]
      dsimp [fwd]; rw [if_neg hz, smul_smul]
      have hr : (minkowskiGauge C₁ z / ((minkowskiGauge C₁ z / minkowskiGauge C₂ z) * minkowskiGauge C₁ z)) *
          (minkowskiGauge C₁ z / minkowskiGauge C₂ z) = 1 := by
        field_simp [hg1.ne', hg2.ne']
      rw [hr, one_smul]
  have hfwd_right : ∀ z : Fin m → ℝ, fwd (bwd z) = z := fun z => by
    by_cases hz : z = 0
    · subst hz; dsimp [fwd, bwd]; rw [if_pos rfl, if_pos rfl]
    · have hg1 := hpos1 z hz
      have hg2 := hpos2 z hz
      have hbwd_ne : bwd z ≠ 0 := by
        dsimp [bwd]; rw [if_neg hz]
        exact smul_ne_zero (div_pos hg2 hg1).ne' hz
      have hc_eq : minkowskiGauge C₂ (bwd z) =
          (minkowskiGauge C₂ z / minkowskiGauge C₁ z) * minkowskiGauge C₂ z := by
        dsimp [bwd]; rw [if_neg hz]
        rw [minkowskiGauge_smul hC₂ (div_pos hg2 hg1).le]
      dsimp [fwd]; rw [if_neg hbwd_ne, hbwd_gauge, hc_eq]
      dsimp [bwd]; rw [if_neg hz, smul_smul]
      have hr : (minkowskiGauge C₂ z / ((minkowskiGauge C₂ z / minkowskiGauge C₁ z) * minkowskiGauge C₂ z)) *
          (minkowskiGauge C₂ z / minkowskiGauge C₁ z) = 1 := by
        field_simp [hg1.ne', hg2.ne']
      rw [hr, one_smul]
  have hfwd_cont : Continuous fwd := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z = 0
    · subst hz
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε, hε, fun {w} hw => ?_⟩
      have hfwd0 : fwd 0 = 0 := if_pos rfl
      rw [hfwd0, dist_zero_right]
      rw [dist_zero_right] at hw
      change ‖fwd w‖ < ε
      by_cases hw0 : w = 0
      · simp [fwd, hw0, hε]
      · simp only [fwd, if_neg hw0]
        have hg1 := hpos1 w hw0
        have hg2 := hpos2 w hw0
        have hratio_le : minkowskiGauge C₁ w / minkowskiGauge C₂ w ≤ 1 :=
          (div_le_one hg2).mpr (hgauge_le w)
        rw [norm_smul, Real.norm_of_nonneg (div_pos hg1 hg2).le]
        calc (minkowskiGauge C₁ w / minkowskiGauge C₂ w) * ‖w‖ ≤ 1 * ‖w‖ :=
              mul_le_mul_of_nonneg_right hratio_le (norm_nonneg w)
          _ = ‖w‖ := one_mul _
          _ < ε := hw
    · have hopen : IsOpen { w : Fin m → ℝ | w ≠ 0 } := isClosed_singleton.isOpen_compl
      have hev : fwd =ᶠ[nhds z] fun w => (minkowskiGauge C₁ w / minkowskiGauge C₂ w) • w := by
        filter_upwards [hopen.mem_nhds hz] with w hw
        simp [fwd, hw]
      refine ContinuousAt.congr ?_ hev.symm
      refine ((continuous_minkowskiGauge hC₁).continuousAt.div
        (continuous_minkowskiGauge hC₂).continuousAt (hpos2 z hz).ne').smul continuousAt_id
  have hbwd_cont : Continuous bwd := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z = 0
    · subst hz
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨(1 - δ) * ε, mul_pos (sub_pos.mpr hδ1) hε, fun {w} hw => ?_⟩
      have hbwd0 : bwd 0 = 0 := if_pos rfl
      rw [hbwd0, dist_zero_right]
      rw [dist_zero_right] at hw
      change ‖bwd w‖ < ε
      by_cases hw0 : w = 0
      · simp [bwd, hw0, hε]
      · simp only [bwd, if_neg hw0]
        have hg1 := hpos1 w hw0
        have hg2 := hpos2 w hw0
        have hratio_le : minkowskiGauge C₂ w / minkowskiGauge C₁ w ≤ (1 - δ)⁻¹ := by
          rw [div_le_iff₀ hg1]
          calc minkowskiGauge C₂ w = (1 - δ)⁻¹ * ((1 - δ) * minkowskiGauge C₂ w) :=
                (inv_mul_cancel_left₀ (sub_pos.mpr hδ1).ne' _).symm
            _ ≤ (1 - δ)⁻¹ * minkowskiGauge C₁ w :=
                mul_le_mul_of_nonneg_left (hgauge_ub w) (inv_nonneg.mpr (sub_pos.mpr hδ1).le)
        rw [norm_smul, Real.norm_of_nonneg (div_pos hg2 hg1).le]
        calc (minkowskiGauge C₂ w / minkowskiGauge C₁ w) * ‖w‖
            ≤ (1 - δ)⁻¹ * ‖w‖ := mul_le_mul_of_nonneg_right hratio_le (norm_nonneg w)
          _ < (1 - δ)⁻¹ * ((1 - δ) * ε) :=
              mul_lt_mul_of_pos_left hw (inv_pos.mpr (sub_pos.mpr hδ1))
          _ = ε := inv_mul_cancel_left₀ (sub_pos.mpr hδ1).ne' _
    · have hopen : IsOpen { w : Fin m → ℝ | w ≠ 0 } := isClosed_singleton.isOpen_compl
      have hev : bwd =ᶠ[nhds z] fun w => (minkowskiGauge C₂ w / minkowskiGauge C₁ w) • w := by
        filter_upwards [hopen.mem_nhds hz] with w hw
        simp [bwd, hw]
      refine ContinuousAt.congr ?_ hev.symm
      refine ((continuous_minkowskiGauge hC₂).continuousAt.div
        (continuous_minkowskiGauge hC₁).continuousAt (hpos1 z hz).ne').smul continuousAt_id
  refine ⟨
    { toFun := fun z => ⟨fwd z.1, (mem_iff_minkowskiGauge_le_one hC₂ _).mpr
        (by rw [hfwd_gauge]; exact (mem_iff_minkowskiGauge_le_one hC₁ _).mp z.2)⟩,
      invFun := fun z => ⟨bwd z.1, (mem_iff_minkowskiGauge_le_one hC₁ _).mpr
        (by rw [hbwd_gauge]; exact (mem_iff_minkowskiGauge_le_one hC₂ _).mp z.2)⟩,
      left_inv := fun z => Subtype.ext (hfwd_left z.1),
      right_inv := fun z => Subtype.ext (hfwd_right z.1),
      continuous_toFun := (hfwd_cont.comp continuous_subtype_val).subtype_mk _,
      continuous_invFun := (hbwd_cont.comp continuous_subtype_val).subtype_mk _ }, fun z => ?_⟩
  change ‖fwd z.1 - z.1‖ ≤ δ * ‖z.1‖
  by_cases hz : z.1 = 0
  · simp [fwd, hz]
  · simp only [fwd, if_neg hz]
    have hg1 := hpos1 z.1 hz
    have hg2 := hpos2 z.1 hz
    have hratio_le : minkowskiGauge C₁ z.1 / minkowskiGauge C₂ z.1 ≤ 1 :=
      (div_le_one hg2).mpr (hgauge_le z.1)
    have hratio_ge : 1 - δ ≤ minkowskiGauge C₁ z.1 / minkowskiGauge C₂ z.1 := by
      rw [le_div_iff₀ hg2]
      exact hgauge_ub z.1
    rw [show (minkowskiGauge C₁ z.1 / minkowskiGauge C₂ z.1) • z.1 - z.1 =
        (minkowskiGauge C₁ z.1 / minkowskiGauge C₂ z.1 - 1) • z.1 by rw [sub_smul, one_smul]]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    calc -(minkowskiGauge C₁ z.1 / minkowskiGauge C₂ z.1 - 1) * ‖z.1‖
        ≤ δ * ‖z.1‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

end MinkowskiGauge

private lemma convexOn_continuousOn_shrink {n : ℕ} {C : Set (Fin n → ℝ)} {r δ : ℝ}
    (hC : ConvexBody n C r) (hδ0 : 0 < δ) (hδ1 : δ < 1) (g : (Fin n → ℝ) → ℝ)
    (hg_conv : ∀ x ∈ C, ∀ y ∈ C, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      g ((1 - t) • x + t • y) ≤ (1 - t) * g x + t * g y)
    (hg_bd : ∀ x ∈ C, |g x| ≤ 1) :
    ContinuousOn g ((fun u : Fin n → ℝ => (1 - δ) • u) '' C) := by
  let S : Set (Fin n → ℝ) := (fun u : Fin n → ℝ => (1 - δ) • u) '' C
  have hS_sub : S ⊆ C := by
    rintro _ ⟨u, hu, rfl⟩
    have h0 := convexBody_zero_mem hC
    have heq : (1 - δ) • u = (1 - δ) • u + δ • (0 : Fin n → ℝ) := by rw [smul_zero, add_zero]
    change (1 - δ) • u ∈ C
    rw [heq]
    exact hC.convex hu h0 (sub_nonneg.mpr hδ1.le) hδ0.le (by ring)
  have hlip : ∀ u ∈ S, ∀ v ∈ S, |g v - g u| ≤ (2 / (δ * r)) * ‖v - u‖ := by
    have hone : ∀ u ∈ S, ∀ v ∈ S, g v - g u ≤ (2 / (δ * r)) * ‖v - u‖ := by
      intro u hu v hv
      by_cases huv : u = v
      · subst huv; simp
      · rcases hv with ⟨v₀, hv₀, rfl⟩
        have huv' : (1 - δ) • v₀ - u ≠ 0 := sub_ne_zero.mpr (Ne.symm huv)
        have hd_pos : 0 < ‖(1 - δ) • v₀ - u‖ := norm_pos_iff.mpr huv'
        let d : ℝ := ‖(1 - δ) • v₀ - u‖
        let z : Fin n → ℝ := (r / d) • ((1 - δ) • v₀ - u)
        have hz_mem : z ∈ C := by
          refine hC.ball_sub ?_
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (div_pos hC.r_pos hd_pos).le]
          change (r / d) * d ≤ r
          rw [div_mul_cancel₀ _ hd_pos.ne']
        let w : Fin n → ℝ := (1 - δ) • v₀ + δ • z
        have hw_mem : w ∈ C := hC.convex hv₀ hz_mem (sub_nonneg.mpr hδ1.le) hδ0.le (by ring)
        let θ : ℝ := d / (d + δ * r)
        have hdr_pos : 0 < d + δ * r := add_pos hd_pos (mul_pos hδ0 hC.r_pos)
        have hθ0 : 0 ≤ θ := (div_pos hd_pos hdr_pos).le
        have hθ1 : θ ≤ 1 := (div_le_one hdr_pos).mpr (by linarith [mul_pos hδ0 hC.r_pos])
        have hcomb : (1 - θ) • u + θ • w = (1 - δ) • v₀ := by
          have h1 : 1 - θ = (δ * r) / (d + δ * r) := by
            dsimp [θ]; field_simp [hdr_pos.ne']; ring
          have h2 : θ * δ * (r / d) = (δ * r) / (d + δ * r) := by
            calc θ * δ * (r / d) = (d / (d + δ * r)) * δ * (r / d) := rfl
              _ = (δ * r) / (d + δ * r) * (d / d) := by ring
              _ = (δ * r) / (d + δ * r) := by rw [div_self hd_pos.ne', mul_one]
          dsimp [w, z]
          rw [smul_add, smul_smul θ δ ((r / d) • ((1 - δ) • v₀ - u)),
            smul_smul (θ * δ) (r / d) ((1 - δ) • v₀ - u), h2, ← h1]
          module
        have hg_le := hg_conv u (hS_sub hu) w hw_mem θ ⟨hθ0, hθ1⟩
        rw [hcomb] at hg_le
        have hdiff_bd : g w - g u ≤ 2 := by
          have hw2 := abs_le.mp (hg_bd w hw_mem)
          have hu2 := abs_le.mp (hg_bd u (hS_sub hu))
          linarith
        have hθ_le : θ ≤ d / (δ * r) := div_le_div_of_nonneg_left hd_pos.le
          (mul_pos hδ0 hC.r_pos) (by linarith)
        calc g ((1 - δ) • v₀) - g u
            ≤ θ * (g w - g u) := by linarith
          _ ≤ θ * 2 := mul_le_mul_of_nonneg_left hdiff_bd hθ0
          _ ≤ (d / (δ * r)) * 2 := mul_le_mul_of_nonneg_right hθ_le (by norm_num)
          _ = (2 / (δ * r)) * d := by ring
    intro u hu v hv
    rw [abs_sub_le_iff]
    refine ⟨hone u hu v hv, ?_⟩
    rw [norm_sub_rev v u]
    exact hone v hv u hu
  rw [Metric.continuousOn_iff]
  intro u hu ε hε
  let L : ℝ := 2 / (δ * r)
  have hL_pos : 0 < L := div_pos (by norm_num) (mul_pos hδ0 hC.r_pos)
  refine ⟨ε / L, div_pos hε hL_pos, fun v hv hdist => ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hdist
  calc |g v - g u| ≤ L * ‖v - u‖ := hlip u hu v hv
    _ < L * (ε / L) := mul_lt_mul_of_pos_left hdist hL_pos
    _ = ε := mul_div_cancel₀ _ hL_pos.ne'

private lemma concaveOn_continuousOn_shrink {n : ℕ} {C : Set (Fin n → ℝ)} {r δ : ℝ}
    (hC : ConvexBody n C r) (hδ0 : 0 < δ) (hδ1 : δ < 1) (g : (Fin n → ℝ) → ℝ)
    (hg_conc : ∀ x ∈ C, ∀ y ∈ C, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) * g x + t * g y ≤ g ((1 - t) • x + t • y))
    (hg_bd : ∀ x ∈ C, |g x| ≤ 1) :
    ContinuousOn g ((fun u : Fin n → ℝ => (1 - δ) • u) '' C) := by
  have hneg := convexOn_continuousOn_shrink hC hδ0 hδ1 (fun u => -g u)
    (fun x hx y hy t ht => by linarith [hg_conc x hx y hy t ht])
    (fun x hx => by rw [abs_neg]; exact hg_bd x hx)
  have heq : (fun u => -(-g u)) = g := funext fun u => neg_neg (g u)
  rw [← heq]
  exact hneg.neg

private lemma dropLast_snoc {n : ℕ} (u : Fin n → ℝ) (t : ℝ) :
    dropLast n (Fin.snoc (α := fun _ => ℝ) u t) = u := by
  ext i
  exact Fin.snoc_castSucc (α := fun _ => ℝ) t u i

private lemma snoc_dropLast {n : ℕ} (z : Fin (n + 1) → ℝ) :
    Fin.snoc (α := fun _ => ℝ) (dropLast n z) (z (Fin.last n)) = z := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · exact Fin.snoc_last _ _
  · intro j; exact Fin.snoc_castSucc _ _ j

private lemma snoc_comb {n : ℕ} (a b : ℝ) (u v : Fin n → ℝ) (t s : ℝ) :
    a • Fin.snoc (α := fun _ => ℝ) u t + b • Fin.snoc (α := fun _ => ℝ) v s =
      Fin.snoc (α := fun _ => ℝ) (a • u + b • v) (a * t + b * s) := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp [Fin.snoc_last]
  · intro j; simp [Fin.snoc_castSucc]

private lemma continuous_snoc {n : ℕ} :
    Continuous (fun p : (Fin n → ℝ) × ℝ => Fin.snoc (α := fun _ => ℝ) p.1 p.2) := by
  refine continuous_pi fun i => ?_
  refine Fin.lastCases ?_ ?_ i
  · simp [Fin.snoc_last]; exact continuous_snd
  · intro j; simp [Fin.snoc_castSucc]; exact (continuous_apply j).comp continuous_fst

private def shrinkScaleEquiv {n : ℕ} (C : Set (Fin n → ℝ)) {δ : ℝ} (_hδ0 : 0 < δ) (hδ1 : δ < 1) :
    { u : Fin n → ℝ // u ∈ (fun v : Fin n → ℝ => (1 - δ) • v) '' C } ≃ₜ C where
  toFun u := ⟨(1 - δ)⁻¹ • u.1, by
    rcases u.2 with ⟨v, hv, heq⟩
    rw [← heq, smul_smul, inv_mul_cancel₀ (by linarith), one_smul]
    exact hv⟩
  invFun v := ⟨(1 - δ) • v.1, ⟨v.1, v.2, rfl⟩⟩
  left_inv u := Subtype.ext (by dsimp only; rw [smul_smul, mul_inv_cancel₀ (by linarith), one_smul])
  right_inv v := Subtype.ext (by dsimp only; rw [smul_smul, inv_mul_cancel₀ (by linarith), one_smul])
  continuous_toFun :=
    ((continuous_const : Continuous (fun _ : { u : Fin n → ℝ // u ∈ (fun v : Fin n → ℝ => (1 - δ) • v) '' C } => (1 - δ)⁻¹)).smul continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((continuous_const : Continuous (fun _ : C => (1 - δ))).smul continuous_subtype_val).subtype_mk _

private def kellerStep {K : Set HilbertCube} (hK : QBody K) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    { φ : K_fin K (n + 1) ≃ₜ (K_fin K n × Set.Icc (-1 : ℝ) 1) //
      ∀ z : K_fin K (n + 1), ‖(φ z).1.1 - dropLast n z.1‖ < ε } := by
  let C₁ : Set (Fin (n + 1) → ℝ) := K_fin K (n + 1)
  let C₀ : Set (Fin n → ℝ) := K_fin K n
  let r₁ : ℝ := 1 / (24 * (n + 2 : ℝ))
  let r₀ : ℝ := 1 / (24 * (n + 1 : ℝ))
  have hC₁ : ConvexBody (n + 1) C₁ r₁ :=
    { r_pos := by positivity
      closed := isClosed_K_fin hK (n + 1)
      convex := K_fin_convex hK (n + 1)
      ball_sub := by
        have hEq : (1 : ℝ) / (24 * ((n + 1 : ℕ) + 1 : ℝ)) = r₁ := by
          dsimp [r₁]; push_cast; ring
        rw [← hEq]
        exact K_fin_ball_subset hK (n + 1)
      sub_ball := fun u hu => by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact K_fin_norm_le_one hK (n + 1) hu }
  have hC₀ : ConvexBody n C₀ r₀ :=
    { r_pos := by positivity
      closed := isClosed_K_fin hK n
      convex := K_fin_convex hK n
      ball_sub := K_fin_ball_subset hK n
      sub_ball := fun u hu => by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact K_fin_norm_le_one hK n hu }
  let δ : ℝ := min (1 / 4) (ε / 4)
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ14 : δ ≤ 1 / 4 := min_le_left _ _
  have hδ1 : δ < 1 := by linarith
  have hδε : 2 * δ < ε := by linarith [min_le_right (1 / 4 : ℝ) (ε / 4)]
  let Sδ : Set (Fin n → ℝ) := (fun u : Fin n → ℝ => (1 - δ) • u) '' C₀
  have hSδ_comp : IsCompact Sδ :=
    (isCompact_K_fin hK n).image
      ((continuous_const : Continuous (fun _ : (Fin n → ℝ) => (1 - δ : ℝ))).smul continuous_id)
  have hSδ_conv : Convex ℝ Sδ := (K_fin_convex hK n).linear_image
    ({ toFun := fun u => (1 - δ) • u
       map_add' := fun u v => smul_add _ _ _
       map_smul' := fun r u => smul_comm _ _ _ } : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
  let Cδ : Set (Fin (n + 1) → ℝ) := { z | z ∈ C₁ ∧ dropLast n z ∈ Sδ }
  have hCδ : ConvexBody (n + 1) Cδ ((1 - δ) * r₁) :=
    { r_pos := mul_pos (sub_pos.mpr hδ1) hC₁.r_pos
      closed := hC₁.closed.inter (hSδ_comp.isClosed.preimage (continuous_dropLast n))
      convex := hC₁.convex.inter (hSδ_conv.linear_preimage
        ({ toFun := dropLast n
           map_add' := fun _ _ => rfl
           map_smul' := fun _ _ => rfl } : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ)))
      ball_sub := fun z hz => by
        rw [Metric.mem_closedBall, dist_zero_right] at hz
        have hinv : (1 - δ)⁻¹ • z ∈ C₁ := by
          refine hC₁.ball_sub ?_
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (inv_pos.mpr (sub_pos.mpr hδ1)).le,
            inv_mul_le_iff₀ (sub_pos.mpr hδ1)]
          linarith
        have hmem1 : z ∈ C₁ := by
          have heq : z = (1 - δ) • ((1 - δ)⁻¹ • z) + δ • (0 : Fin (n + 1) → ℝ) := by
            rw [smul_zero, add_zero, smul_smul, mul_inv_cancel₀ (by linarith), one_smul]
          rw [heq]
          exact hC₁.convex hinv (convexBody_zero_mem hC₁) (sub_nonneg.mpr hδ1.le) hδ0.le (by ring)
        refine ⟨hmem1, dropLast n ((1 - δ)⁻¹ • z), K_fin_dropLast_surj n hinv, ?_⟩
        ext i
        change (1 - δ) * ((1 - δ)⁻¹ * z i.castSucc) = z i.castSucc
        rw [← mul_assoc, mul_inv_cancel₀ (by linarith), one_mul]
      sub_ball := fun z hz => hC₁.sub_ball hz.1 }
  have hshrink : ∀ z ∈ C₁, (1 - δ) • z ∈ Cδ := fun z hz => by
    have h0 := convexBody_zero_mem hC₁
    have hz1 : (1 - δ) • z ∈ C₁ := by
      have heq : (1 - δ) • z = (1 - δ) • z + δ • (0 : Fin (n + 1) → ℝ) := by
        rw [smul_zero, add_zero]
      rw [heq]
      exact hC₁.convex hz h0 (sub_nonneg.mpr hδ1.le) hδ0.le (by ring)
    exact ⟨hz1, dropLast n z, K_fin_dropLast_surj n hz, rfl⟩
  obtain ⟨ρ, hρ_move⟩ := radialGaugeHomeo hC₁ hCδ hδ0 hδ1 (fun _ hz => hz.1) hshrink
  let fiber : (Fin n → ℝ) → Set ℝ := fun u =>
    { t : ℝ | Fin.snoc (α := fun _ => ℝ) u t ∈ C₁ }
  have hfiber_sub : ∀ u : Fin n → ℝ, fiber u ⊆ Set.Icc (-1 : ℝ) 1 := fun u t ht => by
    have hn : ‖Fin.snoc (α := fun _ => ℝ) u t‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hC₁.sub_ball ht
    have hlast : |t| ≤ 1 := by
      simpa [Real.norm_eq_abs, Fin.snoc_last] using norm_le_pi_norm (Fin.snoc (α := fun _ => ℝ) u t) (Fin.last n) |>.trans hn
    exact abs_le.mp hlast
  have hfiber_ne : ∀ u ∈ C₀, (fiber u).Nonempty := fun u hu => by
    rcases hu with ⟨x, hx, rfl⟩
    refine ⟨x.val n, ?_⟩
    refine ⟨x, hx, ?_⟩
    ext i
    refine Fin.lastCases ?_ ?_ i
    · exact (Fin.snoc_last (α := fun _ => ℝ) (x.val n) (projFin n x)).symm
    · intro j; exact (Fin.snoc_castSucc (α := fun _ => ℝ) (x.val n) (projFin n x) j).symm
  have hfiber_comp : ∀ u : Fin n → ℝ, IsCompact (fiber u) := fun u => by
    have hcl : IsClosed (fiber u) :=
      hC₁.closed.preimage (continuous_snoc.comp (continuous_const.prodMk continuous_id))
    exact isCompact_Icc.of_isClosed_subset hcl (hfiber_sub u)
  let a : (Fin n → ℝ) → ℝ := fun u => sInf (fiber u)
  let bf : (Fin n → ℝ) → ℝ := fun u => sSup (fiber u)
  have ha_mem : ∀ u ∈ C₀, a u ∈ fiber u := fun u hu =>
    (hfiber_comp u).sInf_mem (hfiber_ne u hu)
  have hbf_mem : ∀ u ∈ C₀, bf u ∈ fiber u := fun u hu =>
    (hfiber_comp u).sSup_mem (hfiber_ne u hu)
  have ha_bd : ∀ u ∈ C₀, |a u| ≤ 1 := fun u hu => abs_le.mpr (hfiber_sub u (ha_mem u hu))
  have hbf_bd : ∀ u ∈ C₀, |bf u| ≤ 1 := fun u hu => abs_le.mpr (hfiber_sub u (hbf_mem u hu))
  have ha_conv : ∀ x ∈ C₀, ∀ y ∈ C₀, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      a ((1 - θ) • x + θ • y) ≤ (1 - θ) * a x + θ * a y := by
    intro x hx y hy θ hθ
    have hcomb : (1 - θ) * a x + θ * a y ∈ fiber ((1 - θ) • x + θ • y) := by
      change Fin.snoc (α := fun _ => ℝ) ((1 - θ) • x + θ • y) ((1 - θ) * a x + θ * a y) ∈ C₁
      rw [← snoc_comb]
      exact hC₁.convex (ha_mem x hx) (ha_mem y hy) (sub_nonneg.mpr hθ.2) hθ.1 (by ring)
    exact csInf_le (hfiber_comp _).bddBelow hcomb
  have hbf_conc : ∀ x ∈ C₀, ∀ y ∈ C₀, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      (1 - θ) * bf x + θ * bf y ≤ bf ((1 - θ) • x + θ • y) := by
    intro x hx y hy θ hθ
    have hcomb : (1 - θ) * bf x + θ * bf y ∈ fiber ((1 - θ) • x + θ • y) := by
      change Fin.snoc (α := fun _ => ℝ) ((1 - θ) • x + θ • y) ((1 - θ) * bf x + θ * bf y) ∈ C₁
      rw [← snoc_comb]
      exact hC₁.convex (hbf_mem x hx) (hbf_mem y hy) (sub_nonneg.mpr hθ.2) hθ.1 (by ring)
    exact le_csSup (hfiber_comp _).bddAbove hcomb
  have ha_cont : ContinuousOn a Sδ := convexOn_continuousOn_shrink hC₀ hδ0 hδ1 a ha_conv ha_bd
  have hbf_cont : ContinuousOn bf Sδ := concaveOn_continuousOn_shrink hC₀ hδ0 hδ1 bf hbf_conc hbf_bd
  have hgap : ∀ u ∈ Sδ, 2 * δ * r₁ ≤ bf u - a u := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨t₀, ht₀⟩ := hfiber_ne v hv
    have hpos_snoc : Fin.snoc (α := fun _ => ℝ) (0 : Fin n → ℝ) r₁ ∈ C₁ := by
      refine hC₁.ball_sub ?_
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hC₁.r_pos.le]
      intro i
      refine Fin.lastCases ?_ ?_ i
      · simp [Fin.snoc_last, Real.norm_eq_abs, abs_of_pos hC₁.r_pos]
      · intro j; simp [Fin.snoc_castSucc, hC₁.r_pos.le]
    have hneg_snoc : Fin.snoc (α := fun _ => ℝ) (0 : Fin n → ℝ) (-r₁) ∈ C₁ := by
      refine hC₁.ball_sub ?_
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hC₁.r_pos.le]
      intro i
      refine Fin.lastCases ?_ ?_ i
      · simp [Fin.snoc_last, Real.norm_eq_abs, abs_of_pos hC₁.r_pos]
      · intro j; simp [Fin.snoc_castSucc, hC₁.r_pos.le]
    have hplus : (1 - δ) * t₀ + δ * r₁ ∈ fiber ((1 - δ) • v) := by
      change Fin.snoc (α := fun _ => ℝ) ((1 - δ) • v) ((1 - δ) * t₀ + δ * r₁) ∈ C₁
      have heq : Fin.snoc (α := fun _ => ℝ) ((1 - δ) • v) ((1 - δ) * t₀ + δ * r₁) =
          (1 - δ) • Fin.snoc (α := fun _ => ℝ) v t₀ +
            δ • Fin.snoc (α := fun _ => ℝ) (0 : Fin n → ℝ) r₁ := by
        rw [snoc_comb, smul_zero, add_zero]
      rw [heq]
      exact hC₁.convex ht₀ hpos_snoc (sub_nonneg.mpr hδ1.le) hδ0.le (by ring)
    have hminus : (1 - δ) * t₀ - δ * r₁ ∈ fiber ((1 - δ) • v) := by
      change Fin.snoc (α := fun _ => ℝ) ((1 - δ) • v) ((1 - δ) * t₀ - δ * r₁) ∈ C₁
      have heq : Fin.snoc (α := fun _ => ℝ) ((1 - δ) • v) ((1 - δ) * t₀ - δ * r₁) =
          (1 - δ) • Fin.snoc (α := fun _ => ℝ) v t₀ +
            δ • Fin.snoc (α := fun _ => ℝ) (0 : Fin n → ℝ) (-r₁) := by
        rw [snoc_comb, smul_zero, add_zero]; congr 1; ring
      rw [heq]
      exact hC₁.convex ht₀ hneg_snoc (sub_nonneg.mpr hδ1.le) hδ0.le (by ring)
    have h1 : a ((1 - δ) • v) ≤ (1 - δ) * t₀ - δ * r₁ := csInf_le (hfiber_comp _).bddBelow hminus
    have h2 : (1 - δ) * t₀ + δ * r₁ ≤ bf ((1 - δ) • v) := le_csSup (hfiber_comp _).bddAbove hplus
    linarith
  have hSδ_sub_C₀ : Sδ ⊆ C₀ := by
    rintro _ ⟨v, hv, rfl⟩
    have heq : (1 - δ) • v = (1 - δ) • v + δ • (0 : Fin n → ℝ) := by rw [smul_zero, add_zero]
    change (1 - δ) • v ∈ C₀
    rw [heq]
    exact hC₀.convex hv (convexBody_zero_mem hC₀) (sub_nonneg.mpr hδ1.le) hδ0.le (by ring)
  have hfiber_iff : ∀ u ∈ C₀, ∀ t : ℝ, t ∈ fiber u ↔ a u ≤ t ∧ t ≤ bf u := by
    intro u hu t
    constructor
    · intro ht
      exact ⟨csInf_le (hfiber_comp u).bddBelow ht, le_csSup (hfiber_comp u).bddAbove ht⟩
    · rintro ⟨h1, h2⟩
      by_cases hab : a u = bf u
      · have hteq : t = a u := le_antisymm (by linarith) h1
        rw [hteq]; exact ha_mem u hu
      · have hlt : a u < bf u := lt_of_le_of_ne (csInf_le (hfiber_comp u).bddBelow (hbf_mem u hu)) hab
        let θ : ℝ := (t - a u) / (bf u - a u)
        have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
        have hθ1 : θ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        have ht_eq : (1 - θ) * a u + θ * bf u = t := by
          dsimp [θ]; field_simp [(by linarith : bf u - a u ≠ 0)]; ring
        change Fin.snoc (α := fun _ => ℝ) u t ∈ C₁
        rw [← ht_eq]
        have hu_eq : (1 - θ) • u + θ • u = u := by rw [← add_smul, sub_add_cancel, one_smul]
        nth_rw 1 [← hu_eq]
        rw [← snoc_comb]
        exact hC₁.convex (ha_mem u hu) (hbf_mem u hu) (sub_nonneg.mpr hθ1) hθ0 (by ring)
  have ha_sub_cont : Continuous (fun u : Sδ => a u.1) :=
    continuousOn_iff_continuous_domRestrict.mp ha_cont
  have hbf_sub_cont : Continuous (fun u : Sδ => bf u.1) :=
    continuousOn_iff_continuous_domRestrict.mp hbf_cont
  have hgap_pos : ∀ u : Sδ, 0 < bf u.1 - a u.1 := fun u =>
    lt_of_lt_of_le (by positivity) (hgap u.1 u.2)
  let fibMap : Cδ ≃ₜ (Sδ × Set.Icc (-1 : ℝ) 1) :=
    { toFun := fun z =>
        let u : Sδ := ⟨dropLast n z.1, z.2.2⟩
        let t := z.1 (Fin.last n)
        have ht_mem : t ∈ fiber u.1 := by
          change Fin.snoc (α := fun _ => ℝ) (dropLast n z.1) (z.1 (Fin.last n)) ∈ C₁
          rw [snoc_dropLast]; exact z.2.1
        have hbd := (hfiber_iff u.1 (hSδ_sub_C₀ u.2) t).mp ht_mem
        have hgu := hgap_pos u
        ⟨u, ⟨2 * (t - a u.1) / (bf u.1 - a u.1) - 1, by
          rw [Set.mem_Icc]
          constructor
          · rw [le_sub_iff_add_le]; norm_num
            exact div_nonneg (by linarith) hgu.le
          · rw [sub_le_iff_le_add, div_le_iff₀ hgu]
            linarith⟩⟩
      invFun := fun ⟨u, s⟩ =>
        let t := a u.1 + ((s.1 + 1) / 2) * (bf u.1 - a u.1)
        have hs := Set.mem_Icc.mp s.2
        have hgu := hgap_pos u
        have ht_bd : a u.1 ≤ t ∧ t ≤ bf u.1 := by
          dsimp [t]
          constructor <;> nlinarith
        have ht_mem : Fin.snoc (α := fun _ => ℝ) u.1 t ∈ C₁ :=
          (hfiber_iff u.1 (hSδ_sub_C₀ u.2) t).mpr ht_bd
        ⟨Fin.snoc (α := fun _ => ℝ) u.1 t, ht_mem, by rw [dropLast_snoc]; exact u.2⟩
      left_inv := fun z => by
        apply Subtype.ext
        dsimp only
        have hgu := hgap_pos ⟨dropLast n z.1, z.2.2⟩
        have hteq : a (dropLast n z.1) +
            ((2 * (z.1 (Fin.last n) - a (dropLast n z.1)) /
              (bf (dropLast n z.1) - a (dropLast n z.1)) - 1 + 1) / 2) *
            (bf (dropLast n z.1) - a (dropLast n z.1)) = z.1 (Fin.last n) := by
          field_simp [hgu.ne']; ring
        rw [hteq, snoc_dropLast]
      right_inv := fun ⟨u, s⟩ => by
        apply Prod.ext
        · exact Subtype.ext (dropLast_snoc u.1 _)
        · apply Subtype.ext
          dsimp only
          have hgu := hgap_pos u
          rw [dropLast_snoc, Fin.snoc_last]
          field_simp [hgu.ne']; ring
      continuous_toFun := by
        let ufn : Cδ → Sδ := fun z => ⟨dropLast n z.1, z.2.2⟩
        have hufn : Continuous ufn := (continuous_dropLast n).comp continuous_subtype_val |>.subtype_mk _
        refine Continuous.prodMk hufn (Continuous.subtype_mk ?_ _)
        have hnum : Continuous (fun z : Cδ => 2 * (z.1 (Fin.last n) - a (ufn z).1)) :=
          continuous_const.mul (((continuous_apply (Fin.last n)).comp continuous_subtype_val).sub
            (ha_sub_cont.comp hufn))
        have hden : Continuous (fun z : Cδ => bf (ufn z).1 - a (ufn z).1) :=
          (hbf_sub_cont.comp hufn).sub (ha_sub_cont.comp hufn)
        exact (hnum.div hden (fun z => (hgap_pos (ufn z)).ne')).sub continuous_const
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        refine continuous_snoc.comp (Continuous.prodMk (continuous_subtype_val.comp continuous_fst) ?_)
        have h1 : Continuous (fun p : Sδ × Set.Icc (-1 : ℝ) 1 => a p.1.1) :=
          ha_sub_cont.comp continuous_fst
        have h2 : Continuous (fun p : Sδ × Set.Icc (-1 : ℝ) 1 => (p.2.1 + 1) / 2) :=
          ((continuous_subtype_val.comp continuous_snd).add continuous_const).div_const 2
        have h3 : Continuous (fun p : Sδ × Set.Icc (-1 : ℝ) 1 => bf p.1.1 - a p.1.1) :=
          (hbf_sub_cont.comp continuous_fst).sub (ha_sub_cont.comp continuous_fst)
        exact h1.add (h2.mul h3) }
  let φ : K_fin K (n + 1) ≃ₜ (K_fin K n × Set.Icc (-1 : ℝ) 1) :=
    (ρ.trans fibMap).trans ((shrinkScaleEquiv C₀ hδ0 hδ1).prodCongr (Homeomorph.refl _))
  refine ⟨φ, fun z => ?_⟩
  have h1 : ‖(φ z).1.1 - dropLast n (ρ z).1‖ ≤ δ := by
    let u := dropLast n (ρ z).1
    have hu_mem : (1 - δ)⁻¹ • u ∈ C₀ := by
      rcases (ρ z).2.2 with ⟨v, hv, heq⟩
      dsimp [u]
      rw [← heq, smul_smul, inv_mul_cancel₀ (by linarith), one_smul]
      exact hv
    have hu_norm : ‖(1 - δ)⁻¹ • u‖ ≤ 1 := K_fin_norm_le_one hK n hu_mem
    have hdiff : (1 - δ)⁻¹ • u - u = δ • ((1 - δ)⁻¹ • u) := by
      calc (1 - δ)⁻¹ • u - u = ((1 - δ)⁻¹ - 1) • u := by rw [sub_smul, one_smul]
        _ = (δ * (1 - δ)⁻¹) • u := by
            congr 1; field_simp [(sub_pos.mpr hδ1).ne']; ring
        _ = δ • ((1 - δ)⁻¹ • u) := (smul_smul _ _ _).symm
    change ‖(1 - δ)⁻¹ • u - u‖ ≤ δ
    rw [hdiff, norm_smul, Real.norm_of_nonneg hδ0.le]
    calc δ * ‖(1 - δ)⁻¹ • u‖ ≤ δ * 1 := mul_le_mul_of_nonneg_left hu_norm hδ0.le
      _ = δ := mul_one δ
  have h2 : ‖dropLast n (ρ z).1 - dropLast n z.1‖ ≤ δ := by
    have hz1 : ‖z.1‖ ≤ 1 := K_fin_norm_le_one hK (n + 1) z.2
    calc ‖dropLast n (ρ z).1 - dropLast n z.1‖
        = ‖dropLast n ((ρ z).1 - z.1)‖ := rfl
      _ ≤ ‖(ρ z).1 - z.1‖ := norm_dropLast_le n _
      _ ≤ δ * ‖z.1‖ := hρ_move z
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hz1 hδ0.le
      _ = δ := mul_one δ
  calc ‖(φ z).1.1 - dropLast n z.1‖
      ≤ ‖(φ z).1.1 - dropLast n (ρ z).1‖ + ‖dropLast n (ρ z).1 - dropLast n z.1‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ δ + δ := add_le_add h1 h2
    _ < ε := by linarith

private def finSnocHomeo (X : Type*) [TopologicalSpace X] (n : ℕ) :
    (Fin n → X) × X ≃ₜ (Fin (n + 1) → X) where
  toFun p := Fin.snoc p.1 p.2
  invFun f := (fun i => f i.castSucc, f (Fin.last n))
  left_inv p := by
    ext
    · simp [Fin.snoc_castSucc]
    · simp [Fin.snoc_last]
  right_inv f := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp [Fin.snoc_last]
    · intro j; simp [Fin.snoc_castSucc]
  continuous_toFun := by
    refine continuous_pi fun i => ?_
    refine Fin.lastCases ?_ ?_ i
    · simp [Fin.snoc_last]; exact continuous_snd
    · intro j; simp [Fin.snoc_castSucc]; exact (continuous_apply j).comp continuous_fst
  continuous_invFun :=
    (continuous_pi fun j => continuous_apply j.castSucc).prodMk (continuous_apply (Fin.last n))

private structure KellerNode (K : Set HilbertCube) (n : ℕ) where
  H : K_fin K n ≃ₜ (Fin n → Set.Icc (-1 : ℝ) 1)
  α : ℝ
  hα0 : 0 < α
  hα1 : α ≤ 1
  hsep : ∀ u v : K_fin K n, 1 / (n + 1 : ℝ) ≤ ‖u.1 - v.1‖ → 3 * α ≤ dist (H u) (H v)

private def kellerNodeZero {K : Set HilbertCube} (hK : QBody K) : KellerNode K 0 where
  H :=
    { toFun := fun _ i => Fin.elim0 i
      invFun := fun _ => ⟨0, K_fin_zero_mem hK 0⟩
      left_inv := fun _ => Subtype.ext (Subsingleton.elim _ _)
      right_inv := fun _ => Subsingleton.elim _ _
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  α := 1
  hα0 := zero_lt_one
  hα1 := le_refl 1
  hsep := fun u v h => by
    have huv : u.1 = v.1 := Subsingleton.elim _ _
    rw [huv, sub_self, norm_zero] at h
    norm_num at h

private lemma dist_K_fin_eq_norm {K : Set HilbertCube} {n : ℕ} (u v : K_fin K n) :
    dist u v = ‖u.1 - v.1‖ :=
  dist_eq_norm u.1 v.1

private def kellerNodeNext {K : Set HilbertCube} (hK : QBody K) (n : ℕ)
    (prev : KellerNode K n) :
    { next : KellerNode K (n + 1) //
      next.α ≤ prev.α ∧
      ∀ (z : K_fin K (n + 1)) (j : Fin n),
        |((next.H z) j.castSucc).1 - ((prev.H ⟨dropLast n z.1, K_fin_dropLast_surj n z.2⟩) j).1| ≤
          (2 : ℝ) ^ (-(n + 2 : ℤ)) * prev.α } := by
  have _ : CompactSpace (K_fin K n) := isCompact_iff_compactSpace.mp (isCompact_K_fin hK n)
  have huc : UniformContinuous prev.H := CompactSpace.uniformContinuous_of_continuous prev.H.continuous
  let η : ℝ := (2 : ℝ) ^ (-(n + 2 : ℤ)) * prev.α
  have hη : 0 < η := mul_pos (by positivity) prev.hα0
  let hε_ex := Metric.uniformContinuous_iff.mp huc η hη
  let ε := hε_ex.choose
  have hε0 : 0 < ε := hε_ex.choose_spec.1
  have hε_uc := hε_ex.choose_spec.2
  let kstep := kellerStep hK n hε0
  let φ := kstep.1
  have hφ_move := kstep.2
  let Hnext : K_fin K (n + 1) ≃ₜ (Fin (n + 1) → Set.Icc (-1 : ℝ) 1) :=
    φ.trans (prev.H.prodCongr (Homeomorph.refl _) |>.trans (finSnocHomeo _ n))
  have _ : CompactSpace (K_fin K (n + 1)) :=
    isCompact_iff_compactSpace.mp (isCompact_K_fin hK (n + 1))
  have huc_symm : UniformContinuous Hnext.symm :=
    CompactSpace.uniformContinuous_of_continuous Hnext.symm.continuous
  let hβ_ex := Metric.uniformContinuous_iff.mp huc_symm (1 / (n + 2 : ℝ)) (by positivity)
  let β := hβ_ex.choose
  have hβ0 : 0 < β := hβ_ex.choose_spec.1
  have hβ_uc := hβ_ex.choose_spec.2
  let α_next : ℝ := min prev.α (β / 3)
  have hα0 : 0 < α_next := lt_min prev.hα0 (by positivity)
  have hα_le_prev : α_next ≤ prev.α := min_le_left _ _
  have hα1 : α_next ≤ 1 := hα_le_prev.trans prev.hα1
  have hsep : ∀ u v : K_fin K (n + 1), 1 / ((n + 1 : ℕ) + 1 : ℝ) ≤ ‖u.1 - v.1‖ →
      3 * α_next ≤ dist (Hnext u) (Hnext v) := by
    intro u v huv
    by_contra hlt
    have hlt' : dist (Hnext u) (Hnext v) < β := by
      have : 3 * α_next ≤ β := by linarith [min_le_right prev.α (β / 3)]
      linarith
    have hback := hβ_uc hlt'
    rw [Hnext.symm_apply_apply, Hnext.symm_apply_apply, dist_K_fin_eq_norm] at hback
    have hcast : ((n + 1 : ℕ) + 1 : ℝ) = (n + 2 : ℝ) := by push_cast; ring
    rw [hcast] at huv
    linarith
  refine ⟨⟨Hnext, α_next, hα0, hα1, hsep⟩, hα_le_prev, fun z j => ?_⟩
  let qz : K_fin K n := ⟨dropLast n z.1, K_fin_dropLast_surj n z.2⟩
  have hd_lt : dist (φ z).1 qz < ε := by
    rw [dist_K_fin_eq_norm]
    exact hφ_move z
  have hH_lt : dist (prev.H (φ z).1) (prev.H qz) < η := hε_uc hd_lt
  have hcoord := (dist_le_pi_dist (prev.H (φ z).1) (prev.H qz) j).trans hH_lt.le
  have heq : (Hnext z) j.castSucc = (prev.H (φ z).1) j := by
    change (Fin.snoc (α := fun _ => Set.Icc (-1 : ℝ) 1) (prev.H (φ z).1) (φ z).2) j.castSucc = (prev.H (φ z).1) j
    exact Fin.snoc_castSucc (α := fun _ => Set.Icc (-1 : ℝ) 1) _ _ j
  rw [heq]
  change |((prev.H (φ z).1) j).1 - ((prev.H qz) j).1| ≤ η
  simpa [Subtype.dist_eq, Real.dist_eq] using hcoord

private def kellerSeqRec {K : Set HilbertCube} (hK : QBody K) :
    (n : ℕ) → Σ _node : KellerNode K n, PLift True
  | 0 => ⟨kellerNodeZero hK, ⟨trivial⟩⟩
  | n + 1 => ⟨(kellerNodeNext hK n (kellerSeqRec hK n).1).1, ⟨trivial⟩⟩

private def kellerSeq {K : Set HilbertCube} (hK : QBody K) (n : ℕ) : KellerNode K n :=
  (kellerSeqRec hK n).1

private lemma kellerSeq_alpha_le {K : Set HilbertCube} (hK : QBody K) {k m : ℕ} (hkm : k ≤ m) :
    (kellerSeq hK m).α ≤ (kellerSeq hK k).α := by
  induction m, hkm using Nat.le_induction with
  | base => exact le_refl _
  | succ m _ ih =>
    exact ((kellerNodeNext hK m (kellerSeq hK m)).2.1).trans ih

private lemma kellerSeq_step_diff {K : Set HilbertCube} (hK : QBody K) (n : ℕ)
    (x : K) (j : Fin n) :
    |((kellerSeq hK (n + 1)).H ⟨projFin (n + 1) x.1, x.1, x.2, rfl⟩ j.castSucc).1 -
      ((kellerSeq hK n).H ⟨projFin n x.1, x.1, x.2, rfl⟩ j).1| ≤
      (2 : ℝ) ^ (-(n + 2 : ℤ)) * (kellerSeq hK n).α := by
  have h := (kellerNodeNext hK n (kellerSeq hK n)).2.2
    ⟨projFin (n + 1) x.1, x.1, x.2, rfl⟩ j
  have hdl : dropLast n (projFin (n + 1) x.1) = projFin n x.1 := rfl
  simpa [kellerSeq, kellerSeqRec, hdl] using h

private lemma kellerSeq_tail_diff {K : Set HilbertCube} (hK : QBody K) {k m : ℕ} (hkm : k ≤ m)
    (x : K) (j : ℕ) (hjk : j < k) :
    |((kellerSeq hK m).H ⟨projFin m x.1, x.1, x.2, rfl⟩ ⟨j, lt_of_lt_of_le hjk hkm⟩).1 -
      ((kellerSeq hK k).H ⟨projFin k x.1, x.1, x.2, rfl⟩ ⟨j, hjk⟩).1| ≤
      (1 / 2 : ℝ) * (kellerSeq hK k).α := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  have hind : ∀ t : ℕ,
      |((kellerSeq hK (k + t)).H ⟨projFin (k + t) x.1, x.1, x.2, rfl⟩
        ⟨j, lt_of_lt_of_le hjk (Nat.le_add_right k t)⟩).1 -
        ((kellerSeq hK k).H ⟨projFin k x.1, x.1, x.2, rfl⟩ ⟨j, hjk⟩).1| ≤
        (∑ i ∈ Finset.range t, (2 : ℝ) ^ (-(k + i + 2 : ℤ))) * (kellerSeq hK k).α := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hkt : k ≤ k + t := Nat.le_add_right k t
      have hs := kellerSeq_step_diff hK (k + t) x ⟨j, lt_of_lt_of_le hjk hkt⟩
      have hα := kellerSeq_alpha_le hK hkt
      have hs' : |((kellerSeq hK (k + (t + 1))).H
            ⟨projFin (k + (t + 1)) x.1, x.1, x.2, rfl⟩
            ⟨j, lt_of_lt_of_le hjk (Nat.le_add_right k (t + 1))⟩).1 -
          ((kellerSeq hK (k + t)).H ⟨projFin (k + t) x.1, x.1, x.2, rfl⟩
            ⟨j, lt_of_lt_of_le hjk hkt⟩).1| ≤
          (2 : ℝ) ^ (-(k + t + 2 : ℤ)) * (kellerSeq hK k).α := by
        have hm1 : (2 : ℝ) ^ (-((k + t : ℕ) + 2 : ℤ)) * (kellerSeq hK (k + t)).α ≤
            (2 : ℝ) ^ (-(k + t + 2 : ℤ)) * (kellerSeq hK k).α := by
          have hp : -(k + t + 2 : ℤ) = -((k + t : ℕ) + 2 : ℤ) := by push_cast; ring
          rw [hp]
          exact mul_le_mul_of_nonneg_left hα (by positivity)
        exact hs.trans hm1
      have htr := (abs_sub_le _ (((kellerSeq hK (k + t)).H ⟨projFin (k + t) x.1, x.1, x.2, rfl⟩
        ⟨j, lt_of_lt_of_le hjk hkt⟩).1) _).trans (add_le_add hs' ih)
      rw [Finset.sum_range_succ, add_mul]
      linarith
  have hsum : ∑ i ∈ Finset.range d, (2 : ℝ) ^ (-(k + i + 2 : ℤ)) ≤ 1 / 2 := by
    have hle : ∑ i ∈ Finset.range d, (2 : ℝ) ^ (-(k + i + 2 : ℤ)) ≤
        ∑ i ∈ Finset.range d, (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ i := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 : (2 : ℝ) ^ (-(k + i + 2 : ℤ)) ≤ (2 : ℝ) ^ (-(i + 2 : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h2 : (2 : ℝ) ^ (-(i + 2 : ℤ)) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ i := by
        rw [show -(i + 2 : ℤ) = (-2 : ℤ) + -(i : ℤ) by ring, zpow_add₀ (by norm_num)]
        rw [show (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 by norm_num,
          show (2 : ℝ) ^ (-(i : ℤ)) = (1 / 2 : ℝ) ^ i by
            rw [zpow_neg, zpow_natCast, inv_eq_one_div, one_div_pow]]
      linarith
    calc ∑ i ∈ Finset.range d, (2 : ℝ) ^ (-(k + i + 2 : ℤ))
        ≤ ∑ i ∈ Finset.range d, (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ i := hle
      _ = (1 / 4 : ℝ) * ∑ i ∈ Finset.range d, (1 / 2 : ℝ) ^ i := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / 4 : ℝ) * ∑' i : ℕ, (1 / 2 : ℝ) ^ i :=
          mul_le_mul_of_nonneg_left
            (summable_geometric_two.sum_le_tsum (Finset.range d) (fun _ _ => by positivity))
            (by norm_num)
      _ = 1 / 2 := by rw [tsum_geometric_two]; norm_num
  exact (hind d).trans (mul_le_mul_of_nonneg_right hsum (kellerSeq hK k).hα0.le)

private def kellerApprox {K : Set HilbertCube} (hK : QBody K) (n : ℕ) (x : K) : HilbertCube :=
  ⟨fun j => if hj : j < n then
      ((kellerSeq hK n).H ⟨projFin n x.1, x.1, x.2, rfl⟩ ⟨j, hj⟩).1
    else 0,
   fun j => by
    split_ifs with hj
    · exact abs_le.mpr (Set.mem_Icc.mp ((kellerSeq hK n).H _ ⟨j, hj⟩).2)
    · norm_num⟩

private lemma kellerApprox_continuous {K : Set HilbertCube} (hK : QBody K) (n : ℕ) :
    Continuous (kellerApprox hK n) := by
  refine hilbertCube_continuous_iff.mpr fun j => ?_
  by_cases hj : j < n
  · have heq : (fun x : K => (kellerApprox hK n x).val j) = fun x : K =>
        ((kellerSeq hK n).H ⟨projFin n x.1, x.1, x.2, rfl⟩ ⟨j, hj⟩).1 := by
      ext x; simp [kellerApprox, hj]
    rw [heq]
    refine continuous_subtype_val.comp ((continuous_apply ⟨j, hj⟩).comp
      ((kellerSeq hK n).H.continuous.comp ?_))
    exact ((continuous_projFin n).comp continuous_subtype_val).subtype_mk _
  · have heq : (fun x : K => (kellerApprox hK n x).val j) = fun _ => 0 := by
      ext x; simp [kellerApprox, hj]
    rw [heq]
    exact continuous_const

private lemma kellerApprox_dist_succ {K : Set HilbertCube} (hK : QBody K) (n : ℕ) (x : K) :
    dist (kellerApprox hK (n + 1) x) (kellerApprox hK n x) ≤ 2 * (1 / 2 : ℝ) ^ n := by
  change qDist (kellerApprox hK (n + 1) x) (kellerApprox hK n x) ≤ 2 * (1 / 2 : ℝ) ^ n
  unfold qDist
  have hsum : ∑' m : ℕ, (2 : ℝ) ^ (-(m : ℤ)) *
        |(kellerApprox hK (n + 1) x).val m - (kellerApprox hK n x).val m| =
      ∑ m ∈ Finset.range (n + 1), (2 : ℝ) ^ (-(m : ℤ)) *
        |(kellerApprox hK (n + 1) x).val m - (kellerApprox hK n x).val m| := by
    refine tsum_eq_sum fun m hm => ?_
    have hm_ge : n + 1 ≤ m := not_lt.mp (Finset.mem_range.not.mp hm)
    have hm1 : (kellerApprox hK (n + 1) x).val m = 0 := by
      dsimp [kellerApprox]; rw [dif_neg (by omega)]
    have hm2 : (kellerApprox hK n x).val m = 0 := by
      dsimp [kellerApprox]; rw [dif_neg (by omega)]
    rw [hm1, hm2, sub_self, abs_zero, mul_zero]
  rw [hsum, Finset.sum_range_succ]
  have hlast : (2 : ℝ) ^ (-(n : ℤ)) *
      |(kellerApprox hK (n + 1) x).val n - (kellerApprox hK n x).val n| ≤ (1 / 2 : ℝ) ^ n := by
    have h0 : (kellerApprox hK n x).val n = 0 := by dsimp [kellerApprox]; rw [dif_neg (lt_irrefl n)]
    have hb : |(kellerApprox hK (n + 1) x).val n| ≤ 1 := (kellerApprox hK (n + 1) x).bound n
    have hp : (2 : ℝ) ^ (-(n : ℤ)) = (1 / 2 : ℝ) ^ n := by
      rw [zpow_neg, zpow_natCast, inv_eq_one_div, one_div_pow]
    rw [h0, sub_zero, hp]
    calc (1 / 2 : ℝ) ^ n * |(kellerApprox hK (n + 1) x).val n| ≤ (1 / 2 : ℝ) ^ n * 1 :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (1 / 2 : ℝ) ^ n := mul_one _
  have hhead : ∑ m ∈ Finset.range n, (2 : ℝ) ^ (-(m : ℤ)) *
      |(kellerApprox hK (n + 1) x).val m - (kellerApprox hK n x).val m| ≤ (1 / 2 : ℝ) ^ n := by
    calc ∑ m ∈ Finset.range n, (2 : ℝ) ^ (-(m : ℤ)) *
          |(kellerApprox hK (n + 1) x).val m - (kellerApprox hK n x).val m|
        ≤ ∑ m ∈ Finset.range n, (1 / 2 : ℝ) ^ m * (2 : ℝ) ^ (-(n + 2 : ℤ)) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hmn : m < n := Finset.mem_range.mp hm
          have hs := kellerSeq_step_diff hK n x ⟨m, hmn⟩
          have hm_eq1 : (kellerApprox hK (n + 1) x).val m =
              ((kellerSeq hK (n + 1)).H ⟨projFin (n + 1) x.1, x.1, x.2, rfl⟩
                (⟨m, hmn⟩ : Fin n).castSucc).1 := by
            dsimp [kellerApprox]; rw [dif_pos (Nat.lt_trans hmn (Nat.lt_succ_self n))]
          have hm_eq2 : (kellerApprox hK n x).val m =
              ((kellerSeq hK n).H ⟨projFin n x.1, x.1, x.2, rfl⟩ ⟨m, hmn⟩).1 := by
            dsimp [kellerApprox]; rw [dif_pos hmn]
          rw [hm_eq1, hm_eq2]
          have hs' : |((kellerSeq hK (n + 1)).H ⟨projFin (n + 1) x.1, x.1, x.2, rfl⟩
                (⟨m, hmn⟩ : Fin n).castSucc).1 -
              ((kellerSeq hK n).H ⟨projFin n x.1, x.1, x.2, rfl⟩ ⟨m, hmn⟩).1| ≤
              (2 : ℝ) ^ (-(n + 2 : ℤ)) := by
            calc _ ≤ (2 : ℝ) ^ (-(n + 2 : ℤ)) * (kellerSeq hK n).α := hs
              _ ≤ (2 : ℝ) ^ (-(n + 2 : ℤ)) * 1 :=
                  mul_le_mul_of_nonneg_left (kellerSeq hK n).hα1 (by positivity)
              _ = (2 : ℝ) ^ (-(n + 2 : ℤ)) := mul_one _
          have hp : (2 : ℝ) ^ (-(m : ℤ)) = (1 / 2 : ℝ) ^ m := by
            rw [zpow_neg, zpow_natCast, inv_eq_one_div, one_div_pow]
          rw [hp]
          exact mul_le_mul_of_nonneg_left hs' (by positivity)
      _ = (∑ m ∈ Finset.range n, (1 / 2 : ℝ) ^ m) * (2 : ℝ) ^ (-(n + 2 : ℤ)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ 2 * (2 : ℝ) ^ (-(n + 2 : ℤ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc ∑ m ∈ Finset.range n, (1 / 2 : ℝ) ^ m
              ≤ ∑' m : ℕ, (1 / 2 : ℝ) ^ m :=
                summable_geometric_two.sum_le_tsum (Finset.range n) (fun _ _ => by positivity)
            _ = 2 := tsum_geometric_two
      _ ≤ (1 / 2 : ℝ) ^ n := by
          have hp : (2 : ℝ) ^ (-(n + 2 : ℤ)) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n := by
            rw [show -(n + 2 : ℤ) = (-2 : ℤ) + -(n : ℤ) by ring, zpow_add₀ (by norm_num)]
            rw [show (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 by norm_num,
              show (2 : ℝ) ^ (-(n : ℤ)) = (1 / 2 : ℝ) ^ n by
                rw [zpow_neg, zpow_natCast, inv_eq_one_div, one_div_pow]]
          rw [hp]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
  linarith

theorem keller_of_QBody {K : Set HilbertCube} (hK : QBody K) :
    Nonempty (K ≃ₜ HilbertCube) := by
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK.compact
  have hcauchy : ∀ x : K, CauchySeq (fun n => kellerApprox hK n x) := fun x =>
    cauchySeq_of_dist_le_of_summable (fun n => 2 * (1 / 2 : ℝ) ^ n)
      (fun n => by rw [dist_comm]; exact kellerApprox_dist_succ hK n x)
      (summable_geometric_two.mul_left 2)
  have hconv : ∀ x : K, ∃ q : HilbertCube,
      Filter.Tendsto (fun n => kellerApprox hK n x) Filter.atTop (nhds q) := fun x =>
    cauchySeq_tendsto_of_complete (hcauchy x)
  choose F hF_tend using hconv
  have hF_dist_tail : ∀ (x : K) (N : ℕ), dist (kellerApprox hK N x) (F x) ≤ 4 * (1 / 2 : ℝ) ^ N := by
    intro x N
    have hsum_tail : ∀ d : ℕ,
        dist (kellerApprox hK N x) (kellerApprox hK (N + d) x) ≤
          ∑ k ∈ Finset.range d, 2 * (1 / 2 : ℝ) ^ (N + k) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        have hstep := kellerApprox_dist_succ hK (N + d) x
        rw [Nat.add_assoc] at hstep
        rw [dist_comm] at hstep
        have htr := dist_triangle (kellerApprox hK N x) (kellerApprox hK (N + d) x)
          (kellerApprox hK (N + (d + 1)) x)
        rw [Finset.sum_range_succ]
        linarith
    have hbd : ∀ d : ℕ, dist (kellerApprox hK N x) (kellerApprox hK (N + d) x) ≤ 4 * (1 / 2 : ℝ) ^ N := by
      intro d
      refine (hsum_tail d).trans ?_
      calc ∑ k ∈ Finset.range d, 2 * (1 / 2 : ℝ) ^ (N + k)
          = (2 * (1 / 2 : ℝ) ^ N) * ∑ k ∈ Finset.range d, (1 / 2 : ℝ) ^ k := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by rw [pow_add]; ring
        _ ≤ (2 * (1 / 2 : ℝ) ^ N) * 2 := mul_le_mul_of_nonneg_left
            ((summable_geometric_two.sum_le_tsum (Finset.range d) (fun _ _ => by positivity)).trans_eq
              tsum_geometric_two) (by positivity)
        _ = 4 * (1 / 2 : ℝ) ^ N := by ring
    have hshift : Filter.Tendsto (fun d => dist (kellerApprox hK N x) (kellerApprox hK (N + d) x))
        Filter.atTop (nhds (dist (kellerApprox hK N x) (F x))) :=
      (continuous_const.dist continuous_id).continuousAt.tendsto.comp
        ((hF_tend x).comp ((Filter.tendsto_add_atTop_nat N).congr fun a => Nat.add_comm a N))
    exact le_of_tendsto hshift (Filter.Eventually.of_forall hbd)
  have hF_cont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε (by norm_num : (0 : ℝ) < 16))
      (by norm_num : (1 / 2 : ℝ) < 1)
    have hN_le : 4 * (1 / 2 : ℝ) ^ N < ε / 3 := by linarith
    obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp
      (kellerApprox_continuous hK N).continuousAt (ε / 3) (by positivity)
    refine ⟨δ, hδ0, fun {y} hy => ?_⟩
    have hy1 := hF_dist_tail y N
    have hx1 := hF_dist_tail x N
    have hmid := hδ hy
    calc dist (F y) (F x)
        ≤ dist (F y) (kellerApprox hK N y) + dist (kellerApprox hK N y) (F x) := dist_triangle _ _ _
      _ ≤ dist (kellerApprox hK N y) (F y) +
            (dist (kellerApprox hK N y) (kellerApprox hK N x) + dist (kellerApprox hK N x) (F x)) := by
          rw [dist_comm (F y)]; linarith [dist_triangle (kellerApprox hK N y) (kellerApprox hK N x) (F x)]
      _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
      _ = ε := by ring
  have hF_inj : Function.Injective F := by
    intro x y hFxy
    by_contra hne
    have hne_val : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
    have hpos_dist : 0 < dist x.1 y.1 := dist_pos.mpr hne_val
    obtain ⟨k0, hk0⟩ := exists_pow_lt_of_lt_one (div_pos hpos_dist (by norm_num : (0 : ℝ) < 8))
      (by norm_num : (1 / 2 : ℝ) < 1)
    let k := max k0 1
    have hfin_pos : 0 < ‖projFin k x.1 - projFin k y.1‖ := by
      have htail := qDist_tail_le x.1 y.1 k
      have hhk : 4 * (1 / 2 : ℝ) ^ k < dist x.1 y.1 := by
        have h1 : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ k0 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left _ _)
        linarith
      by_contra h0
      have hnorm0 : ‖projFin k x.1 - projFin k y.1‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
      have hproj : projFin k x.1 = projFin k y.1 := sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
      have hsum0 : ∑ n ∈ Finset.range k, (2 : ℝ) ^ (-(n : ℤ)) * |x.1.val n - y.1.val n| = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        have hn_eq : x.1.val n = y.1.val n :=
          congrFun hproj ⟨n, Finset.mem_range.mp hn⟩
        simp [hn_eq]
      linarith
    obtain ⟨m0, hm0⟩ := exists_nat_one_div_lt hfin_pos
    let N := max k (m0 + 1)
    have hsep_N : 1 / ((N : ℝ) + 1) ≤ ‖projFin N x.1 - projFin N y.1‖ := by
      have hk_le : ‖projFin k x.1 - projFin k y.1‖ ≤ ‖projFin N x.1 - projFin N y.1‖ := by
        rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
        intro i
        have hiN : i.1 < N := lt_of_lt_of_le i.2 (le_max_left _ _)
        exact norm_le_pi_norm (projFin N x.1 - projFin N y.1) ⟨i.1, hiN⟩
      have hm_le : (1 : ℝ) / ((N : ℝ) + 1) ≤ 1 / ((m0 : ℝ) + 1) := by
        gcongr
        exact_mod_cast (le_trans (Nat.le_succ m0) (le_max_right k (m0 + 1)))
      linarith [hm0.le]
    let ux : K_fin K N := ⟨projFin N x.1, x.1, x.2, rfl⟩
    let uy : K_fin K N := ⟨projFin N y.1, y.1, y.2, rfl⟩
    have h3α := (kellerSeq hK N).hsep ux uy hsep_N
    have hne_img : (kellerSeq hK N).H ux ≠ (kellerSeq hK N).H uy := by
      intro heq
      rw [heq, dist_self] at h3α
      linarith [(kellerSeq hK N).hα0]
    obtain ⟨j, hj_bd⟩ : ∃ j : Fin N, 3 * (kellerSeq hK N).α ≤
        |(((kellerSeq hK N).H ux) j).1 - (((kellerSeq hK N).H uy) j).1| := by
      by_contra hno
      push Not at hno
      have hN_pos : 0 < N :=
        lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right k0 1) (le_max_left k (m0 + 1)))
      let _ : Nonempty (Fin N) := ⟨⟨0, hN_pos⟩⟩
      let M := Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin N => |(((kellerSeq hK N).H ux) j).1 - (((kellerSeq hK N).H uy) j).1|)
      have hM_lt : M < 3 * (kellerSeq hK N).α := by
        rw [Finset.sup'_lt_iff]
        intro j _
        exact hno j
      have hdist_le : dist ((kellerSeq hK N).H ux) ((kellerSeq hK N).H uy) ≤ M := by
        rw [dist_pi_le_iff (le_trans (abs_nonneg _)
          (Finset.le_sup' (fun j : Fin N => |(((kellerSeq hK N).H ux) j).1 - (((kellerSeq hK N).H uy) j).1|)
            (Finset.mem_univ ⟨0, hN_pos⟩)))]
        intro j
        exact Finset.le_sup' (fun j : Fin N => |(((kellerSeq hK N).H ux) j).1 - (((kellerSeq hK N).H uy) j).1|)
          (Finset.mem_univ j)
      linarith
    have hx_diff : ∀ m ≥ N,
        |(kellerApprox hK m x).val j.1 - (kellerApprox hK N x).val j.1| ≤
          (1 / 2 : ℝ) * (kellerSeq hK N).α := by
      intro m hm
      have htd := kellerSeq_tail_diff hK hm x j.1 j.2
      simpa [kellerApprox, j.2, lt_of_lt_of_le j.2 hm] using htd
    have hy_diff : ∀ m ≥ N,
        |(kellerApprox hK m y).val j.1 - (kellerApprox hK N y).val j.1| ≤
          (1 / 2 : ℝ) * (kellerSeq hK N).α := by
      intro m hm
      have htd := kellerSeq_tail_diff hK hm y j.1 j.2
      simpa [kellerApprox, j.2, lt_of_lt_of_le j.2 hm] using htd
    have hx_tend : Filter.Tendsto (fun m => |(kellerApprox hK m x).val j.1 - (kellerApprox hK N x).val j.1|)
        Filter.atTop (nhds |(F x).val j.1 - (kellerApprox hK N x).val j.1|) :=
      (((continuous_hilbertCube_coord j.1).continuousAt.tendsto.comp (hF_tend x)).sub tendsto_const_nhds).abs
    have hy_tend : Filter.Tendsto (fun m => |(kellerApprox hK m y).val j.1 - (kellerApprox hK N y).val j.1|)
        Filter.atTop (nhds |(F y).val j.1 - (kellerApprox hK N y).val j.1|) :=
      (((continuous_hilbertCube_coord j.1).continuousAt.tendsto.comp (hF_tend y)).sub tendsto_const_nhds).abs
    have hx_lim : |(F x).val j.1 - (kellerApprox hK N x).val j.1| ≤ (1 / 2 : ℝ) * (kellerSeq hK N).α :=
      le_of_tendsto hx_tend (Filter.eventually_atTop.mpr ⟨N, hx_diff⟩)
    have hy_lim : |(F y).val j.1 - (kellerApprox hK N y).val j.1| ≤ (1 / 2 : ℝ) * (kellerSeq hK N).α :=
      le_of_tendsto hy_tend (Filter.eventually_atTop.mpr ⟨N, hy_diff⟩)
    have hkx : (kellerApprox hK N x).val j.1 = (((kellerSeq hK N).H ux) j).1 := by
      simp only [kellerApprox, j.2, ↓reduceDIte]; rfl
    have hky : (kellerApprox hK N y).val j.1 = (((kellerSeq hK N).H uy) j).1 := by
      simp only [kellerApprox, j.2, ↓reduceDIte]; rfl
    rw [hkx] at hx_lim
    rw [hky] at hy_lim
    have hFx_Fy : |(F x).val j.1 - (F y).val j.1| = 0 := by rw [hFxy, sub_self, abs_zero]
    have htri := abs_sub_le (((kellerSeq hK N).H ux) j).1 ((F x).val j.1) (((kellerSeq hK N).H uy) j).1
    have htri2 := abs_sub_le ((F x).val j.1) ((F y).val j.1) (((kellerSeq hK N).H uy) j).1
    rw [abs_sub_comm (((kellerSeq hK N).H ux) j).1 ((F x).val j.1)] at htri
    linarith [(kellerSeq hK N).hα0]
  have hF_surj : Function.Surjective F := by
    intro q
    have hcl : IsClosed (Set.range F) := (isCompact_range hF_cont).isClosed
    suffices hmem : q ∈ closure (Set.range F) by
      rw [hcl.closure_eq] at hmem; exact hmem
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε (by norm_num : (0 : ℝ) < 10))
      (by norm_num : (1 / 2 : ℝ) < 1)
    let q_fin : Fin N → Set.Icc (-1 : ℝ) 1 := fun i => ⟨q.val i.1, abs_le.mp (q.bound i.1)⟩
    let u_fin := (kellerSeq hK N).H.symm q_fin
    obtain ⟨x_val, hx_mem, hx_proj⟩ := u_fin.2
    let x : K := ⟨x_val, hx_mem⟩
    have hu_eq : (⟨projFin N x.1, x.1, x.2, rfl⟩ : K_fin K N) = u_fin := Subtype.ext hx_proj
    have hmatch : ∀ j : Fin N, (kellerApprox hK N x).val j.1 = q.val j.1 := fun j => by
      simp only [kellerApprox, j.2, ↓reduceDIte]
      rw [hu_eq]
      change (((kellerSeq hK N).H ((kellerSeq hK N).H.symm q_fin)) j).1 = q.val j.1
      rw [(kellerSeq hK N).H.apply_symm_apply]
    have htail_q : dist (kellerApprox hK N x) q ≤ 4 * (1 / 2 : ℝ) ^ N := by
      have hqt := qDist_tail_le (kellerApprox hK N x) q N
      have hsum0 : ∑ n ∈ Finset.range N,
          (2 : ℝ) ^ (-(n : ℤ)) * |(kellerApprox hK N x).val n - q.val n| = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        rw [hmatch ⟨n, Finset.mem_range.mp hn⟩, sub_self, abs_zero, mul_zero]
      linarith
    have htail_F := hF_dist_tail x N
    refine ⟨F x, Set.mem_range_self x, ?_⟩
    rw [dist_comm]
    calc dist (F x) q ≤ dist (F x) (kellerApprox hK N x) + dist (kellerApprox hK N x) q :=
          dist_triangle _ _ _
      _ ≤ 4 * (1 / 2 : ℝ) ^ N + 4 * (1 / 2 : ℝ) ^ N := by
          rw [dist_comm (F x)]; exact add_le_add htail_F htail_q
      _ < ε := by linarith
  exact ⟨hF_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hF_inj, hF_surj⟩)⟩

end Module6

lemma K_Y_QBody {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (b : BasicSeq E) : QBody (K_Y b) where
  compact := isCompact_K_Y b
  convex := fun {_} ht0 ht1 {_ _} hx hy => K_Y_convex_comb b ht0 ht1 hx hy
  smul_mem := fun {_} hr {_} hx => K_Y_qSmul_mem b hr hx
  zero_mem := K_Y_zero_mem b
  basis_mem n := K_Y_basis_mem b n

theorem keller_theorem {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (b : BasicSeq E) : Nonempty (K_Y b ≃ₜ HilbertCube) :=
  keller_of_QBody (K_Y_QBody b)

end

noncomputable section
-- Module 7: Compact Z-sets, homeomorphism sequence limit, elementary PL/radial homeomorphisms,
-- Z-set pushing into pseudo-interior, and Bessaga-Pelczynski 3-shear Estimated Extension Theorem.
-- Engineering patterns for IsCompactZSet.union and homeo_seq_limit adapted from axiom-free PaperLib
-- (TorunczykCompactCore and HilbertCubeHomogeneous).
section Module7

def IsCompactZSet {X : Type*} [MetricSpace X] (A : Set X) : Prop :=
  IsCompact A ∧ ∀ ε > 0, ∃ f : X → X, Continuous f ∧ (∀ x, dist (f x) x < ε) ∧ Disjoint (Set.range f) A

lemma IsCompactZSet.empty (X : Type*) [MetricSpace X] : IsCompactZSet (∅ : Set X) :=
  ⟨isCompact_empty, fun _ hε => ⟨id, continuous_id, fun _ => by simpa using hε, Set.disjoint_empty _⟩⟩

lemma IsCompactZSet.mono {X : Type*} [MetricSpace X] {A B : Set X}
    (hB : IsCompactZSet B) (hAB : A ⊆ B) (hA : IsClosed A) : IsCompactZSet A :=
  ⟨hB.1.of_isClosed_subset hA hAB, fun ε hε => by
    obtain ⟨f, hf_cont, hf_move, hf_disj⟩ := hB.2 ε hε
    exact ⟨f, hf_cont, hf_move, hf_disj.mono_right hAB⟩⟩

lemma IsCompactZSet.image_homeomorph {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y] {A : Set X} (hA : IsCompactZSet A) (h : X ≃ₜ Y) :
    IsCompactZSet (h '' A) := by
  refine ⟨hA.1.image h.continuous, fun ε hε => ?_⟩
  have huc : UniformContinuous h := CompactSpace.uniformContinuous_of_continuous h.continuous
  obtain ⟨δ, hδ0, hδ⟩ := Metric.uniformContinuous_iff.mp huc ε hε
  obtain ⟨f, hf_cont, hf_move, hf_disj⟩ := hA.2 δ hδ0
  refine ⟨fun y => h (f (h.symm y)), h.continuous.comp (hf_cont.comp h.symm.continuous), fun y => ?_, ?_⟩
  · have hmove := hf_move (h.symm y)
    have h2 := hδ hmove
    simpa [h.apply_symm_apply] using h2
  · rw [Set.disjoint_left]
    rintro _ ⟨y, rfl⟩ ⟨a, ha, heq⟩
    have ha' : f (h.symm y) = a := h.injective heq.symm
    exact Set.disjoint_left.mp hf_disj ⟨h.symm y, rfl⟩ (ha' ▸ ha)

-- Adapted from axiom-free PaperLib (TorunczykCompactCore.IsZSet.union) using compactness gap
lemma IsCompactZSet.union {X : Type*} [MetricSpace X] [CompactSpace X] {A₁ A₂ : Set X}
    (hA₁ : IsCompactZSet A₁) (hA₂ : IsCompactZSet A₂) : IsCompactZSet (A₁ ∪ A₂) := by
  refine ⟨hA₁.1.union hA₂.1, fun ε hε => ?_⟩
  rcases A₁.eq_empty_or_nonempty with rfl | hA₁_ne
  · simpa using hA₂.2 ε hε
  · obtain ⟨f₁, hf₁_cont, hf₁_move, hf₁_disj⟩ := hA₁.2 (ε / 2) (half_pos hε)
    have hK₁ : IsCompact (Set.range f₁) := isCompact_range hf₁_cont
    rcases (Set.range f₁).eq_empty_or_nonempty with hK₁_empty | hK₁_ne
    · refine ⟨f₁, hf₁_cont, fun x => (hf₁_move x).trans (half_lt_self hε), ?_⟩
      rw [hK₁_empty]; exact Set.empty_disjoint _
    · have hprod : IsCompact (Set.range f₁ ×ˢ A₁) := hK₁.prod hA₁.1
      have hprod_ne : (Set.range f₁ ×ˢ A₁).Nonempty := hK₁_ne.prod hA₁_ne
      have hdist_cont : Continuous (fun p : X × X => dist p.1 p.2) :=
        continuous_fst.dist continuous_snd
      obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := hprod.exists_isMinOn hprod_ne hdist_cont.continuousOn
      have hp₀_pos : 0 < dist p₀.1 p₀.2 := by
        rw [dist_pos]
        intro heq
        exact Set.disjoint_left.mp hf₁_disj hp₀_mem.1 (heq ▸ hp₀_mem.2)
      let δ : ℝ := min (ε / 2) (dist p₀.1 p₀.2)
      have hδ0 : 0 < δ := lt_min (half_pos hε) hp₀_pos
      obtain ⟨f₂, hf₂_cont, hf₂_move, hf₂_disj⟩ := hA₂.2 δ hδ0
      refine ⟨f₂ ∘ f₁, hf₂_cont.comp hf₁_cont, fun x => ?_, ?_⟩
      · calc dist ((f₂ ∘ f₁) x) x
            ≤ dist (f₂ (f₁ x)) (f₁ x) + dist (f₁ x) x := dist_triangle _ _ _
          _ < δ + ε / 2 := add_lt_add (hf₂_move (f₁ x)) (hf₁_move x)
          _ ≤ ε / 2 + ε / 2 := by linarith [min_le_left (ε / 2) (dist p₀.1 p₀.2)]
          _ = ε := add_halves ε
      · rw [Set.disjoint_left]
        rintro _ ⟨x, rfl⟩ (ha₁ | ha₂)
        · have hle : dist p₀.1 p₀.2 ≤ dist (f₁ x) (f₂ (f₁ x)) :=
            hp₀_min (show (f₁ x, f₂ (f₁ x)) ∈ Set.range f₁ ×ˢ A₁ from ⟨⟨x, rfl⟩, ha₁⟩)
          have hlt : dist (f₂ (f₁ x)) (f₁ x) < dist p₀.1 p₀.2 :=
            lt_of_lt_of_le (hf₂_move (f₁ x)) (min_le_right _ _)
          rw [dist_comm] at hlt
          linarith
        · exact Set.disjoint_left.mp hf₂_disj ⟨f₁ x, rfl⟩ ha₂

-- Inductive homeomorphism sequence limit (pattern adapted from axiom-free PaperLib
-- HilbertCubeHomogeneous.exists_homeomorph_tendstoUniformly_of_step using separation moduli)
private structure HomeoSeqNode (X : Type*) [MetricSpace X] (I : ℕ → (X ≃ₜ X) → Prop) (n : ℕ) where
  H : X ≃ₜ X
  invI : I n H
  α : ℝ
  hα0 : 0 < α
  hα1 : α ≤ 1
  hsep : ∀ u v : X, 1 / (n + 1 : ℝ) ≤ dist u v → 3 * α ≤ dist (H u) (H v)

private def homeoSeq_step {X : Type*} [MetricSpace X] [CompactSpace X]
    (I : ℕ → (X ≃ₜ X) → Prop)
    (stepCap : ℕ → (X ≃ₜ X) → ℝ)
    (hCap_pos : ∀ n H, I n H → 0 < stepCap n H)
    (hstep : ∀ (n : ℕ) (H : X ≃ₜ X) {η : ℝ}, I n H → 0 < η →
      ∃ h : X ≃ₜ X, (∀ x, dist (h x) x ≤ η) ∧ I (n + 1) (H.trans h))
    {η_tot : ℝ} (hη : 0 < η_tot)
    (n : ℕ) (prev : HomeoSeqNode X I n) :
    { next : HomeoSeqNode X I (n + 1) //
      next.α ≤ prev.α ∧
      ∀ x : X, dist (next.H x) (prev.H x) ≤
        min ((η_tot / 4) * (1 / 2 : ℝ) ^ n) (min (stepCap n prev.H) ((2 : ℝ) ^ (-(n + 2 : ℤ)) * prev.α)) } := by
  let η : ℝ := min ((η_tot / 4) * (1 / 2 : ℝ) ^ n) (min (stepCap n prev.H) ((2 : ℝ) ^ (-(n + 2 : ℤ)) * prev.α))
  have hη_pos : 0 < η :=
    lt_min (mul_pos (by positivity) (by positivity))
      (lt_min (hCap_pos n prev.H prev.invI) (mul_pos (by positivity) prev.hα0))
  have hex := hstep n prev.H prev.invI hη_pos
  let h := hex.choose
  have hh_move := hex.choose_spec.1
  have hI_next := hex.choose_spec.2
  let Hnext : X ≃ₜ X := prev.H.trans h
  have huc : UniformContinuous Hnext.symm := CompactSpace.uniformContinuous_of_continuous Hnext.symm.continuous
  have hβ_ex := Metric.uniformContinuous_iff.mp huc (1 / (n + 2 : ℝ)) (by positivity)
  let β := hβ_ex.choose
  have hβ0 : 0 < β := hβ_ex.choose_spec.1
  have hβ_uc := hβ_ex.choose_spec.2
  let α_next : ℝ := min prev.α (β / 3)
  have hα0 : 0 < α_next := lt_min prev.hα0 (by positivity)
  have hα_le : α_next ≤ prev.α := min_le_left _ _
  have hα1 : α_next ≤ 1 := hα_le.trans prev.hα1
  have hsep : ∀ u v : X, 1 / ((n + 1 : ℕ) + 1 : ℝ) ≤ dist u v → 3 * α_next ≤ dist (Hnext u) (Hnext v) := by
    intro u v huv
    by_contra hlt
    have hlt' : dist (Hnext u) (Hnext v) < β := by
      have : 3 * α_next ≤ β := by linarith [min_le_right prev.α (β / 3)]
      linarith
    have hback := hβ_uc hlt'
    rw [Hnext.symm_apply_apply, Hnext.symm_apply_apply] at hback
    have hcast : ((n + 1 : ℕ) + 1 : ℝ) = (n + 2 : ℝ) := by push_cast; ring
    rw [hcast] at huv
    linarith
  exact ⟨⟨Hnext, hI_next, α_next, hα0, hα1, hsep⟩, hα_le, fun x => hh_move (prev.H x)⟩

private def homeoSeqRec {X : Type*} [MetricSpace X] [CompactSpace X]
    (I : ℕ → (X ≃ₜ X) → Prop)
    (stepCap : ℕ → (X ≃ₜ X) → ℝ)
    (hCap_pos : ∀ n H, I n H → 0 < stepCap n H)
    (hstep : ∀ (n : ℕ) (H : X ≃ₜ X) {η : ℝ}, I n H → 0 < η →
      ∃ h : X ≃ₜ X, (∀ x, dist (h x) x ≤ η) ∧ I (n + 1) (H.trans h))
    (hI0 : I 0 (Homeomorph.refl X)) {η_tot : ℝ} (hη : 0 < η_tot) :
    (n : ℕ) → Σ _node : HomeoSeqNode X I n, PLift True
  | 0 => ⟨{
      H := Homeomorph.refl X
      invI := hI0
      α := 1 / 3
      hα0 := by norm_num
      hα1 := by norm_num
      hsep := fun u v h => by
        have h1 : 1 ≤ dist u v := by simpa using h
        have h3 : 3 * (1 / 3 : ℝ) = 1 := by norm_num
        simpa [h3] using h1 }, ⟨trivial⟩⟩
  | n + 1 => ⟨(homeoSeq_step I stepCap hCap_pos hstep hη n (homeoSeqRec I stepCap hCap_pos hstep hI0 hη n).1).1, ⟨trivial⟩⟩

private lemma homeoSeq_alpha_le {X : Type*} [MetricSpace X] [CompactSpace X]
    (I : ℕ → (X ≃ₜ X) → Prop) (stepCap : ℕ → (X ≃ₜ X) → ℝ)
    (hCap_pos : ∀ n H, I n H → 0 < stepCap n H)
    (hstep : ∀ (n : ℕ) (H : X ≃ₜ X) {η : ℝ}, I n H → 0 < η →
      ∃ h : X ≃ₜ X, (∀ x, dist (h x) x ≤ η) ∧ I (n + 1) (H.trans h))
    (hI0 : I 0 (Homeomorph.refl X)) {η_tot : ℝ} (hη : 0 < η_tot)
    {k m : ℕ} (hkm : k ≤ m) :
    (homeoSeqRec I stepCap hCap_pos hstep hI0 hη m).1.α ≤
      (homeoSeqRec I stepCap hCap_pos hstep hI0 hη k).1.α := by
  induction m, hkm using Nat.le_induction with
  | base => exact le_refl _
  | succ m _ ih =>
    exact ((homeoSeq_step I stepCap hCap_pos hstep hη m
      (homeoSeqRec I stepCap hCap_pos hstep hI0 hη m).1).2.1).trans ih

lemma homeo_seq_limit {X : Type*} [MetricSpace X] [CompactSpace X]
    (I : ℕ → (X ≃ₜ X) → Prop)
    (stepCap : ℕ → (X ≃ₜ X) → ℝ)
    (hCap_pos : ∀ n H, I n H → 0 < stepCap n H)
    (hstep : ∀ (n : ℕ) (H : X ≃ₜ X) {η : ℝ}, I n H → 0 < η →
      ∃ h : X ≃ₜ X, (∀ x, dist (h x) x ≤ η) ∧ I (n + 1) (H.trans h))
    (hI0 : I 0 (Homeomorph.refl X)) {η_tot : ℝ} (hη : 0 < η_tot) :
    ∃ (H_seq : ℕ → (X ≃ₜ X)) (H : X ≃ₜ X),
      (∀ n, I n (H_seq n)) ∧
      (∀ n x, dist (H_seq (n + 1) x) (H_seq n x) ≤ stepCap n (H_seq n)) ∧
      (∀ x, dist (H x) x < η_tot) ∧
      (∀ x, Filter.Tendsto (fun m => H_seq m x) Filter.atTop (nhds (H x))) := by
  let node : (n : ℕ) → HomeoSeqNode X I n := fun n =>
    (homeoSeqRec I stepCap hCap_pos hstep hI0 hη n).1
  let H_seq : ℕ → (X ≃ₜ X) := fun n => (node n).H
  have hstep_bd : ∀ n x,
      dist (H_seq (n + 1) x) (H_seq n x) ≤
        min ((η_tot / 4) * (1 / 2 : ℝ) ^ n)
          (min (stepCap n (H_seq n)) ((2 : ℝ) ^ (-(n + 2 : ℤ)) * (node n).α)) := fun n x =>
    (homeoSeq_step I stepCap hCap_pos hstep hη n (node n)).2.2 x
  have hstep_eta : ∀ n x, dist (H_seq (n + 1) x) (H_seq n x) ≤ (η_tot / 4) * (1 / 2 : ℝ) ^ n :=
    fun n x => (hstep_bd n x).trans (min_le_left _ _)
  have hstep_cap : ∀ n x, dist (H_seq (n + 1) x) (H_seq n x) ≤ stepCap n (H_seq n) :=
    fun n x => (hstep_bd n x).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hstep_alpha : ∀ n x,
      dist (H_seq (n + 1) x) (H_seq n x) ≤ (2 : ℝ) ^ (-(n + 2 : ℤ)) * (node n).α :=
    fun n x => (hstep_bd n x).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hcauchy : ∀ x : X, CauchySeq (fun n => H_seq n x) := fun x =>
    cauchySeq_of_dist_le_of_summable (fun n => (η_tot / 4) * (1 / 2 : ℝ) ^ n)
      (fun n => by rw [dist_comm]; exact hstep_eta n x)
      (summable_geometric_two.mul_left _)
  choose F hF_mem hF_tend using fun x =>
    cauchySeq_tendsto_of_isComplete isCompact_univ.isComplete (fun _ => Set.mem_univ _) (hcauchy x)
  have h_tail_eta : ∀ (N : ℕ) (x : X), dist (H_seq N x) (F x) ≤ (η_tot / 2) * (1 / 2 : ℝ) ^ N := by
    intro N x
    have hsum : ∀ d : ℕ, dist (H_seq N x) (H_seq (N + d) x) ≤ (η_tot / 2) * (1 / 2 : ℝ) ^ N := by
      intro d
      have h1 : dist (H_seq N x) (H_seq (N + d) x) ≤
          ∑ k ∈ Finset.range d, (η_tot / 4) * (1 / 2 : ℝ) ^ (N + k) := by
        induction d with
        | zero => simp
        | succ d ih =>
          have hs := hstep_eta (N + d) x
          rw [Nat.add_assoc, dist_comm] at hs
          have htr := dist_triangle (H_seq N x) (H_seq (N + d) x) (H_seq (N + (d + 1)) x)
          rw [Finset.sum_range_succ]
          linarith
      refine h1.trans ?_
      calc ∑ k ∈ Finset.range d, (η_tot / 4) * (1 / 2 : ℝ) ^ (N + k)
          = ((η_tot / 4) * (1 / 2 : ℝ) ^ N) * ∑ k ∈ Finset.range d, (1 / 2 : ℝ) ^ k := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by rw [pow_add]; ring
        _ ≤ ((η_tot / 4) * (1 / 2 : ℝ) ^ N) * 2 := mul_le_mul_of_nonneg_left
            ((summable_geometric_two.sum_le_tsum (Finset.range d) (fun _ _ => by positivity)).trans_eq
              tsum_geometric_two) (by positivity)
        _ = (η_tot / 2) * (1 / 2 : ℝ) ^ N := by ring
    have hsh : Filter.Tendsto (fun d => dist (H_seq N x) (H_seq (N + d) x))
        Filter.atTop (nhds (dist (H_seq N x) (F x))) :=
      (continuous_const.dist continuous_id).continuousAt.tendsto.comp
        ((hF_tend x).comp ((Filter.tendsto_add_atTop_nat N).congr fun a => Nat.add_comm a N))
    exact le_of_tendsto hsh (Filter.Eventually.of_forall hsum)
  have h_tail_alpha : ∀ (k : ℕ) (x : X), dist (H_seq k x) (F x) ≤ (1 / 2 : ℝ) * (node k).α := by
    intro k x
    have hsum : ∀ d : ℕ, dist (H_seq k x) (H_seq (k + d) x) ≤ (1 / 2 : ℝ) * (node k).α := by
      intro d
      have h1 : dist (H_seq k x) (H_seq (k + d) x) ≤
          (∑ i ∈ Finset.range d, (2 : ℝ) ^ (-(k + i + 2 : ℤ))) * (node k).α := by
        induction d with
        | zero => simp
        | succ d ih =>
          have hkd : k ≤ k + d := Nat.le_add_right k d
          have hs := hstep_alpha (k + d) x
          have hα := homeoSeq_alpha_le I stepCap hCap_pos hstep hI0 hη hkd
          have hs' : dist (H_seq (k + (d + 1)) x) (H_seq (k + d) x) ≤
              (2 : ℝ) ^ (-(k + d + 2 : ℤ)) * (node k).α := by
            have hp : -(k + d + 2 : ℤ) = -((k + d : ℕ) + 2 : ℤ) := by push_cast; ring
            rw [Nat.add_assoc] at hs
            rw [hp]
            exact hs.trans (mul_le_mul_of_nonneg_left hα (by positivity))
          rw [dist_comm] at hs'
          have htr := dist_triangle (H_seq k x) (H_seq (k + d) x) (H_seq (k + (d + 1)) x)
          rw [Finset.sum_range_succ, add_mul]
          linarith
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (node k).hα0.le)
      calc ∑ i ∈ Finset.range d, (2 : ℝ) ^ (-(k + i + 2 : ℤ))
          ≤ ∑ i ∈ Finset.range d, (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ i := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h1' : (2 : ℝ) ^ (-(k + i + 2 : ℤ)) ≤ (2 : ℝ) ^ (-(i + 2 : ℤ)) :=
              zpow_le_zpow_right₀ (by norm_num) (by omega)
            have h2' : (2 : ℝ) ^ (-(i + 2 : ℤ)) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ i := by
              rw [show -(i + 2 : ℤ) = (-2 : ℤ) + -(i : ℤ) by ring, zpow_add₀ (by norm_num)]
              rw [show (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 by norm_num,
                show (2 : ℝ) ^ (-(i : ℤ)) = (1 / 2 : ℝ) ^ i by
                  rw [zpow_neg, zpow_natCast, inv_eq_one_div, one_div_pow]]
            linarith
        _ = (1 / 4 : ℝ) * ∑ i ∈ Finset.range d, (1 / 2 : ℝ) ^ i := (Finset.mul_sum _ _ _).symm
        _ ≤ (1 / 4 : ℝ) * 2 := mul_le_mul_of_nonneg_left
            ((summable_geometric_two.sum_le_tsum (Finset.range d) (fun _ _ => by positivity)).trans_eq
              tsum_geometric_two) (by norm_num)
        _ = 1 / 2 := by norm_num
    have hsh : Filter.Tendsto (fun d => dist (H_seq k x) (H_seq (k + d) x))
        Filter.atTop (nhds (dist (H_seq k x) (F x))) :=
      (continuous_const.dist continuous_id).continuousAt.tendsto.comp
        ((hF_tend x).comp ((Filter.tendsto_add_atTop_nat k).congr fun a => Nat.add_comm a k))
    exact le_of_tendsto hsh (Filter.Eventually.of_forall hsum)
  have hF_cont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε (by positivity : (0 : ℝ) < 4 * η_tot))
      (by norm_num : (1 / 2 : ℝ) < 1)
    have hN_lt : (η_tot / 2) * (1 / 2 : ℝ) ^ N < ε / 3 := by
      have hmul : η_tot * (1 / 2 : ℝ) ^ N < ε / 4 := by
        calc η_tot * (1 / 2 : ℝ) ^ N < η_tot * (ε / (4 * η_tot)) := mul_lt_mul_of_pos_left hN hη
          _ = ε / 4 := by field_simp [hη.ne']
      linarith
    obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp (H_seq N).continuous.continuousAt (ε / 3) (by positivity)
    refine ⟨δ, hδ0, fun {y} hy => ?_⟩
    have hy1 := h_tail_eta N y
    have hx1 := h_tail_eta N x
    have hmid := hδ hy
    calc dist (F y) (F x)
        ≤ dist (F y) (H_seq N y) + dist (H_seq N y) (F x) := dist_triangle _ _ _
      _ ≤ dist (H_seq N y) (F y) + (dist (H_seq N y) (H_seq N x) + dist (H_seq N x) (F x)) := by
          rw [dist_comm (F y)]; linarith [dist_triangle (H_seq N y) (H_seq N x) (F x)]
      _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
      _ = ε := by ring
  have hF_inj : Function.Injective F := by
    intro u v hFuv
    by_contra huv
    have hpos : 0 < dist u v := dist_pos.mpr huv
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
    have hsep := (node k).hsep u v hk.le
    have hu := h_tail_alpha k u
    have hv := h_tail_alpha k v
    have h0 : dist (F u) (F v) = 0 := by rw [hFuv, dist_self]
    have htr := dist_triangle (H_seq k u) (F u) (H_seq k v)
    have htr2 := dist_triangle (F u) (F v) (H_seq k v)
    rw [dist_comm (F v) (H_seq k v)] at htr2
    linarith [(node k).hα0]
  have hF_surj : Function.Surjective F := by
    intro y
    have hcl : IsClosed (Set.range F) := (isCompact_range hF_cont).isClosed
    suffices hmem : y ∈ closure (Set.range F) by rw [hcl.closure_eq] at hmem; exact hmem
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hη) (by norm_num : (1 / 2 : ℝ) < 1)
    let x := (H_seq N).symm y
    have htail := h_tail_eta N x
    have hHx : H_seq N x = y := (H_seq N).apply_symm_apply y
    rw [hHx] at htail
    refine ⟨F x, Set.mem_range_self x, lt_of_le_of_lt htail ?_⟩
    calc (η_tot / 2) * (1 / 2 : ℝ) ^ N < (η_tot / 2) * (ε / η_tot) := mul_lt_mul_of_pos_left hN (by positivity)
      _ = ε / 2 := by field_simp [hη.ne']
      _ < ε := half_lt_self hε
  let H : X ≃ₜ X := hF_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hF_inj, hF_surj⟩)
  refine ⟨H_seq, H, fun n => (node n).invI, hstep_cap, fun x => ?_, hF_tend⟩
  have h0 := h_tail_eta 0 x
  have hH0 : H_seq 0 x = x := rfl
  change dist (F x) x < η_tot
  rw [hH0, dist_comm] at h0
  linarith

section PLAndRadialHomeos

private def thetaFun (a b t : ℝ) : ℝ :=
  if t ≤ a then -1 + (t + 1) * (b + 1) / (a + 1)
  else 1 - (1 - t) * (1 - b) / (1 - a)

private lemma continuous_thetaFun {Y : Type*} [TopologicalSpace Y]
    {a b : Y → ℝ} (ha : Continuous a) (hb : Continuous b)
    (ha_bd : ∀ y, |a y| < 1) :
    Continuous (fun p : Y × ℝ => thetaFun (a p.1) (b p.1) p.2) := by
  let fa : Y × ℝ → ℝ := fun p => a p.1
  let fb : Y × ℝ → ℝ := fun p => b p.1
  let ft : Y × ℝ → ℝ := fun p => p.2
  have hfa : Continuous fa := ha.comp continuous_fst
  have hfb : Continuous fb := hb.comp continuous_fst
  have hft : Continuous ft := continuous_snd
  refine Continuous.if_le ?_ ?_ hft hfa ?_
  · refine continuous_const.add ?_
    refine ((hft.add continuous_const).mul (hfb.add continuous_const)).div
      (hfa.add continuous_const) fun p => ?_
    have hlt := (abs_lt.mp (ha_bd p.1)).1
    linarith
  · refine continuous_const.sub ?_
    refine ((continuous_const.sub hft).mul (continuous_const.sub hfb)).div
      (continuous_const.sub hfa) fun p => ?_
    have hlt := (abs_lt.mp (ha_bd p.1)).2
    linarith
  · intro p hp
    have hpa : p.2 = a p.1 := hp
    have h1 : a p.1 + 1 ≠ 0 := by linarith [(abs_lt.mp (ha_bd p.1)).1]
    have h2 : 1 - a p.1 ≠ 0 := by linarith [(abs_lt.mp (ha_bd p.1)).2]
    change -1 + (p.2 + 1) * (b p.1 + 1) / (a p.1 + 1) = 1 - (1 - p.2) * (1 - b p.1) / (1 - a p.1)
    rw [hpa]
    field_simp [h1, h2]
    ring

private lemma thetaFun_self (a b : ℝ) (ha : |a| < 1) : thetaFun a b a = b := by
  have h1 : a + 1 ≠ 0 := by linarith [(abs_lt.mp ha).1]
  simp only [thetaFun, le_refl, ↓reduceIte]
  field_simp [h1]
  ring

private lemma thetaFun_mem_Icc {a b t : ℝ} (ha : |a| < 1) (hb : |b| < 1) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    thetaFun a b t ∈ Set.Icc (-1 : ℝ) 1 := by
  have ha1 : 0 < a + 1 := by linarith [(abs_lt.mp ha).1]
  have ha2 : 0 < 1 - a := by linarith [(abs_lt.mp ha).2]
  have hb1 : 0 < b + 1 := by linarith [(abs_lt.mp hb).1]
  have hb2 : 0 < 1 - b := by linarith [(abs_lt.mp hb).2]
  rcases Set.mem_Icc.mp ht with ⟨ht1, ht2⟩
  dsimp [thetaFun]
  split_ifs with hta
  · constructor
    · have : 0 ≤ (t + 1) * (b + 1) / (a + 1) := div_nonneg (mul_nonneg (by linarith) hb1.le) ha1.le
      linarith
    · have hle : (t + 1) * (b + 1) / (a + 1) ≤ (a + 1) * (b + 1) / (a + 1) := by
        gcongr
      rw [mul_div_cancel_left₀ _ ha1.ne'] at hle
      linarith
  · push Not at hta
    constructor
    · have hle : (1 - t) * (1 - b) / (1 - a) ≤ (1 - a) * (1 - b) / (1 - a) := by
        gcongr
      rw [mul_div_cancel_left₀ _ ha2.ne'] at hle
      linarith
    · have : 0 ≤ (1 - t) * (1 - b) / (1 - a) := div_nonneg (mul_nonneg (by linarith) hb2.le) ha2.le
      linarith

private lemma thetaFun_left_inv {a b t : ℝ} (ha : |a| < 1) (hb : |b| < 1) :
    thetaFun b a (thetaFun a b t) = t := by
  have ha1 : 0 < a + 1 := by linarith [(abs_lt.mp ha).1]
  have ha2 : 0 < 1 - a := by linarith [(abs_lt.mp ha).2]
  have hb1 : 0 < b + 1 := by linarith [(abs_lt.mp hb).1]
  have hb2 : 0 < 1 - b := by linarith [(abs_lt.mp hb).2]
  dsimp [thetaFun]
  split_ifs with h1 h2 h2
  · field_simp [ha1.ne', hb1.ne']; ring
  · exfalso
    have hlt : -1 + (t + 1) * (b + 1) / (a + 1) ≤ b := by
      have : (t + 1) * (b + 1) / (a + 1) ≤ (a + 1) * (b + 1) / (a + 1) := by
        gcongr
      rw [mul_div_cancel_left₀ _ ha1.ne'] at this
      linarith
    linarith
  · exfalso
    push Not at h1
    have hlt : b < 1 - (1 - t) * (1 - b) / (1 - a) := by
      have : (1 - t) * (1 - b) / (1 - a) < (1 - a) * (1 - b) / (1 - a) := by
        gcongr
      rw [mul_div_cancel_left₀ _ ha2.ne'] at this
      linarith
    linarith
  · field_simp [ha2.ne', hb2.ne']; ring

private lemma abs_thetaFun_sub_le {a b t : ℝ} (ha : |a| < 1) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |thetaFun a b t - t| ≤ |b - a| := by
  have ha1 : 0 < a + 1 := by linarith [(abs_lt.mp ha).1]
  have ha2 : 0 < 1 - a := by linarith [(abs_lt.mp ha).2]
  rcases Set.mem_Icc.mp ht with ⟨ht1, ht2⟩
  dsimp [thetaFun]
  split_ifs with hta
  · have heq : -1 + (t + 1) * (b + 1) / (a + 1) - t = ((t + 1) / (a + 1)) * (b - a) := by
      field_simp [ha1.ne']; ring
    have hq0 : 0 ≤ (t + 1) / (a + 1) := div_nonneg (by linarith) ha1.le
    have hq1 : (t + 1) / (a + 1) ≤ 1 := (div_le_one ha1).mpr (by linarith)
    rw [heq, abs_mul, abs_of_nonneg hq0]
    exact mul_le_of_le_one_left (abs_nonneg _) hq1
  · push Not at hta
    have heq : 1 - (1 - t) * (1 - b) / (1 - a) - t = ((1 - t) / (1 - a)) * (b - a) := by
      field_simp [ha2.ne']; ring
    have hq0 : 0 ≤ (1 - t) / (1 - a) := div_nonneg (by linarith) ha2.le
    have hq1 : (1 - t) / (1 - a) ≤ 1 := (div_le_one ha2).mpr (by linarith)
    rw [heq, abs_mul, abs_of_nonneg hq0]
    exact mul_le_of_le_one_left (abs_nonneg _) hq1

private def thetaHomeo (a b : ℝ) (ha : |a| < 1) (hb : |b| < 1) :
    Set.Icc (-1 : ℝ) 1 ≃ₜ Set.Icc (-1 : ℝ) 1 where
  toFun t := ⟨thetaFun a b t.1, thetaFun_mem_Icc ha hb t.2⟩
  invFun t := ⟨thetaFun b a t.1, thetaFun_mem_Icc hb ha t.2⟩
  left_inv _t := Subtype.ext (thetaFun_left_inv ha hb)
  right_inv _t := Subtype.ext (thetaFun_left_inv hb ha)
  continuous_toFun :=
    (Continuous.comp (continuous_thetaFun (Y := Unit) continuous_const continuous_const (fun _ => ha))
      ((continuous_const : Continuous (fun _ : Set.Icc (-1 : ℝ) 1 => ())).prodMk continuous_subtype_val)).subtype_mk _
  continuous_invFun :=
    (Continuous.comp (continuous_thetaFun (Y := Unit) continuous_const continuous_const (fun _ => hb))
      ((continuous_const : Continuous (fun _ : Set.Icc (-1 : ℝ) 1 => ())).prodMk continuous_subtype_val)).subtype_mk _

private lemma continuous_of_three_closed {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {F₀ F₁ F₂ : Set X} (hF₀ : IsClosed F₀) (hF₁ : IsClosed F₁) (hF₂ : IsClosed F₂)
    (hcov : F₀ ∪ F₁ ∪ F₂ = Set.univ) {f g₀ g₁ g₂ : X → Y}
    (hg₀ : Continuous g₀) (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (heq₀ : ∀ x ∈ F₀, f x = g₀ x) (heq₁ : ∀ x ∈ F₁, f x = g₁ x) (heq₂ : ∀ x ∈ F₂, f x = g₂ x) :
    Continuous f := by
  rw [continuous_iff_isClosed]
  intro C hC
  have hpre : f ⁻¹' C = (F₀ ∩ g₀ ⁻¹' C) ∪ (F₁ ∩ g₁ ⁻¹' C) ∪ (F₂ ∩ g₂ ⁻¹' C) := by
    ext x
    constructor
    · intro hx
      have hmem : x ∈ F₀ ∪ F₁ ∪ F₂ := hcov.symm ▸ Set.mem_univ x
      rcases hmem with (h | h) | h
      · exact Or.inl (Or.inl ⟨h, by simpa [heq₀ x h] using hx⟩)
      · exact Or.inl (Or.inr ⟨h, by simpa [heq₁ x h] using hx⟩)
      · exact Or.inr ⟨h, by simpa [heq₂ x h] using hx⟩
    · rintro ((⟨h, hg⟩ | ⟨h, hg⟩) | ⟨h, hg⟩)
      · simpa [heq₀ x h] using hg
      · simpa [heq₁ x h] using hg
      · simpa [heq₂ x h] using hg
  rw [hpre]
  exact ((hF₀.inter (hC.preimage hg₀)).union (hF₁.inter (hC.preimage hg₁))).union
    (hF₂.inter (hC.preimage hg₂))

private def shrinkBoxFun (r s t : ℝ) : ℝ :=
  if t ≤ -r then -1 + (t + 1) * (1 - s) / (1 - r)
  else if t ≤ r then (s / r) * t
  else 1 - (1 - t) * (1 - s) / (1 - r)

private lemma continuous_shrinkBoxFun {r s : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Continuous (shrinkBoxFun r s) := by
  have hne : (1 - r : ℝ) ≠ 0 := by linarith
  have hne_r : r ≠ 0 := hr0.ne'
  refine Continuous.if_le ?_ ?_ continuous_id continuous_const fun t ht => ?_
  · exact continuous_const.add (((continuous_id.add continuous_const).mul continuous_const).div_const _)
  · refine Continuous.if_le ?_ ?_ continuous_id continuous_const fun u hu => ?_
    · exact continuous_const.mul continuous_id
    · exact continuous_const.sub (((continuous_const.sub continuous_id).mul continuous_const).div_const _)
    · rw [show u = r from hu]; field_simp [hne, hne_r]; ring
  · rw [show t = -r from ht]
    have hlt : -r ≤ r := by linarith
    rw [if_pos hlt]
    field_simp [hne, hne_r]; ring

private lemma shrinkBoxFun_mem_Icc {r s t : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hs0 : 0 < s) (hs1 : s < 1) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    shrinkBoxFun r s t ∈ Set.Icc (-1 : ℝ) 1 := by
  rcases Set.mem_Icc.mp ht with ⟨ht1, ht2⟩
  have h1r : 0 < 1 - r := by linarith
  have h1s : 0 < 1 - s := by linarith
  dsimp [shrinkBoxFun]
  split_ifs with h1 h2
  · constructor
    · have : 0 ≤ (t + 1) * (1 - s) / (1 - r) := div_nonneg (mul_nonneg (by linarith) h1s.le) h1r.le
      linarith
    · have : (t + 1) * (1 - s) / (1 - r) ≤ (1 - r) * (1 - s) / (1 - r) := by gcongr; linarith
      rw [mul_div_cancel_left₀ _ h1r.ne'] at this
      linarith
  · push Not at h1
    constructor
    · have : -s ≤ (s / r) * t := by
        calc -s = (s / r) * (-r) := by field_simp [hr0.ne']
          _ ≤ (s / r) * t := mul_le_mul_of_nonneg_left h1.le (div_nonneg hs0.le hr0.le)
      linarith
    · have : (s / r) * t ≤ s := by
        calc (s / r) * t ≤ (s / r) * r := mul_le_mul_of_nonneg_left h2 (div_nonneg hs0.le hr0.le)
          _ = s := by field_simp [hr0.ne']
      linarith
  · push Not at h2
    constructor
    · have : (1 - t) * (1 - s) / (1 - r) ≤ (1 - r) * (1 - s) / (1 - r) := by gcongr
      rw [mul_div_cancel_left₀ _ h1r.ne'] at this
      linarith
    · have : 0 ≤ (1 - t) * (1 - s) / (1 - r) := div_nonneg (mul_nonneg (by linarith) h1s.le) h1r.le
      linarith

private lemma shrinkBoxFun_left_inv {r s t : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hs0 : 0 < s) (hs1 : s < 1) : shrinkBoxFun s r (shrinkBoxFun r s t) = t := by
  have h1r : 0 < 1 - r := by linarith
  have h1s : 0 < 1 - s := by linarith
  by_cases h1 : t ≤ -r
  · have hv : shrinkBoxFun r s t = -1 + (t + 1) * (1 - s) / (1 - r) := if_pos h1
    have hle : shrinkBoxFun r s t ≤ -s := by
      rw [hv]
      have : (t + 1) * (1 - s) / (1 - r) ≤ (1 - r) * (1 - s) / (1 - r) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) h1s.le) h1r.le
      rw [mul_div_cancel_left₀ _ h1r.ne'] at this; linarith
    rw [hv, shrinkBoxFun, if_pos (hv ▸ hle)]
    field_simp [h1r.ne', h1s.ne']; ring
  · push Not at h1
    by_cases h2 : t ≤ r
    · have hv : shrinkBoxFun r s t = (s / r) * t := by rw [shrinkBoxFun, if_neg (not_le.mpr h1), if_pos h2]
      have hgt : -s < shrinkBoxFun r s t := by
        rw [hv]; calc -s = (s / r) * (-r) := by field_simp [hr0.ne']
          _ < (s / r) * t := mul_lt_mul_of_pos_left h1 (div_pos hs0 hr0)
      have hle : shrinkBoxFun r s t ≤ s := by
        rw [hv]; calc (s / r) * t ≤ (s / r) * r := mul_le_mul_of_nonneg_left h2 (div_nonneg hs0.le hr0.le)
          _ = s := by field_simp [hr0.ne']
      rw [hv, shrinkBoxFun, if_neg (not_le.mpr (hv ▸ hgt)), if_pos (hv ▸ hle)]
      field_simp [hr0.ne', hs0.ne']
    · push Not at h2
      have hv : shrinkBoxFun r s t = 1 - (1 - t) * (1 - s) / (1 - r) := by
        rw [shrinkBoxFun, if_neg (not_le.mpr h1), if_neg (not_le.mpr h2)]
      have hgt : s < shrinkBoxFun r s t := by
        rw [hv]
        have : (1 - t) * (1 - s) / (1 - r) < (1 - r) * (1 - s) / (1 - r) := by gcongr
        rw [mul_div_cancel_left₀ _ h1r.ne'] at this; linarith
      have hgt0 : -s < shrinkBoxFun r s t := by linarith
      rw [hv, shrinkBoxFun, if_neg (not_le.mpr (hv ▸ hgt0)), if_neg (not_le.mpr (hv ▸ hgt))]
      field_simp [h1r.ne', h1s.ne']; ring

private def shrinkBoxHomeo (r s : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (hs0 : 0 < s) (hs1 : s < 1) :
    Set.Icc (-1 : ℝ) 1 ≃ₜ Set.Icc (-1 : ℝ) 1 where
  toFun t := ⟨shrinkBoxFun r s t.1, shrinkBoxFun_mem_Icc hr0 hr1 hs0 hs1 t.2⟩
  invFun t := ⟨shrinkBoxFun s r t.1, shrinkBoxFun_mem_Icc hs0 hs1 hr0 hr1 t.2⟩
  left_inv _t := Subtype.ext (shrinkBoxFun_left_inv hr0 hr1 hs0 hs1)
  right_inv _t := Subtype.ext (shrinkBoxFun_left_inv hs0 hs1 hr0 hr1)
  continuous_toFun := ((continuous_shrinkBoxFun hr0 hr1).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_shrinkBoxFun hs0 hs1).comp continuous_subtype_val).subtype_mk _

private def shiftBoxFun (c t : ℝ) : ℝ :=
  if t ≤ -1 / 4 then -1 + (t + 1) * (3 + 4 * c) / 3
  else if t ≤ 1 / 4 then t + c
  else 1 - (1 - t) * (3 - 4 * c) / 3

private def shiftBoxInvFun (c t : ℝ) : ℝ :=
  if t ≤ -1 / 4 + c then -1 + (t + 1) * 3 / (3 + 4 * c)
  else if t ≤ 1 / 4 + c then t - c
  else 1 - (1 - t) * 3 / (3 - 4 * c)

private lemma continuous_shiftBoxFun {Y : Type*} [TopologicalSpace Y] {c : Y → ℝ}
    (hc : Continuous c) : Continuous (fun p : Y × ℝ => shiftBoxFun (c p.1) p.2) := by
  let fc : Y × ℝ → ℝ := fun p => c p.1
  let ft : Y × ℝ → ℝ := fun p => p.2
  have hfc : Continuous fc := hc.comp continuous_fst
  have hft : Continuous ft := continuous_snd
  refine Continuous.if_le ?_ ?_ hft continuous_const fun p hp => ?_
  · exact continuous_const.add (((hft.add continuous_const).mul
      (continuous_const.add (continuous_const.mul hfc))).div_const 3)
  · refine Continuous.if_le ?_ ?_ hft continuous_const fun q hq => ?_
    · exact hft.add hfc
    · exact continuous_const.sub (((continuous_const.sub hft).mul
        (continuous_const.sub (continuous_const.mul hfc))).div_const 3)
    · rw [show q.2 = (1 / 4 : ℝ) from hq]; ring
  · rw [show p.2 = -1 / 4 from hp, if_pos (by norm_num)]; ring

private lemma continuous_shiftBoxInvFun {Y : Type*} [TopologicalSpace Y] {c : Y → ℝ}
    (hc : Continuous c) (hc_bd : ∀ y, |c y| ≤ 1 / 2) :
    Continuous (fun p : Y × ℝ => shiftBoxInvFun (c p.1) p.2) := by
  let fc : Y × ℝ → ℝ := fun p => c p.1
  let ft : Y × ℝ → ℝ := fun p => p.2
  have hfc : Continuous fc := hc.comp continuous_fst
  have hft : Continuous ft := continuous_snd
  refine Continuous.if_le ?_ ?_ hft (continuous_const.add hfc) fun p hp => ?_
  · refine continuous_const.add (((hft.add continuous_const).mul continuous_const).div
      (continuous_const.add (continuous_const.mul hfc)) fun p => ?_)
    have h := (abs_le.mp (hc_bd p.1)).1
    linarith
  · refine Continuous.if_le ?_ ?_ hft (continuous_const.add hfc) fun q hq => ?_
    · exact hft.sub hfc
    · refine continuous_const.sub (((continuous_const.sub hft).mul continuous_const).div
        (continuous_const.sub (continuous_const.mul hfc)) fun q => ?_)
      have h := (abs_le.mp (hc_bd q.1)).2
      linarith
    · rw [show q.2 = 1 / 4 + c q.1 from hq]
      have h2 : (3 : ℝ) - 4 * c q.1 ≠ 0 := by linarith [(abs_le.mp (hc_bd q.1)).2]
      field_simp [h2]; ring
  · rw [show p.2 = -1 / 4 + c p.1 from hp, if_pos (by linarith)]
    have h1 : (3 : ℝ) + 4 * c p.1 ≠ 0 := by linarith [(abs_le.mp (hc_bd p.1)).1]
    field_simp [h1]; ring

private lemma shiftBoxFun_mem_Icc {c t : ℝ} (hc : |c| ≤ 1 / 2) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    shiftBoxFun c t ∈ Set.Icc (-1 : ℝ) 1 := by
  rcases Set.mem_Icc.mp ht with ⟨ht1, ht2⟩
  rcases abs_le.mp hc with ⟨hc1, hc2⟩
  dsimp [shiftBoxFun]
  split_ifs with h1 h2
  · constructor <;> nlinarith
  · constructor <;> linarith
  · constructor <;> nlinarith

private lemma shiftBoxInvFun_mem_Icc {c t : ℝ} (hc : |c| ≤ 1 / 2) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    shiftBoxInvFun c t ∈ Set.Icc (-1 : ℝ) 1 := by
  rcases Set.mem_Icc.mp ht with ⟨ht1, ht2⟩
  rcases abs_le.mp hc with ⟨hc1, hc2⟩
  have hp : 0 < (3 : ℝ) + 4 * c := by linarith
  have hm : 0 < (3 : ℝ) - 4 * c := by linarith
  dsimp [shiftBoxInvFun]
  split_ifs with h1 h2
  · constructor
    · have : 0 ≤ (t + 1) * 3 / (3 + 4 * c) := div_nonneg (mul_nonneg (by linarith) (by norm_num)) hp.le
      linarith
    · have : (t + 1) * 3 / (3 + 4 * c) ≤ (3 / 4 + c) * 3 / (3 + 4 * c) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by norm_num)) hp.le
      have heq : (3 / 4 + c) * 3 / (3 + 4 * c) = 3 / 4 := by field_simp [hp.ne']
      linarith
  · constructor <;> linarith
  · push Not at h2
    constructor
    · have : (1 - t) * 3 / (3 - 4 * c) ≤ (3 / 4 - c) * 3 / (3 - 4 * c) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by norm_num)) hm.le
      have heq : (3 / 4 - c) * 3 / (3 - 4 * c) = 3 / 4 := by field_simp [hm.ne']
      linarith
    · have : 0 ≤ (1 - t) * 3 / (3 - 4 * c) := div_nonneg (mul_nonneg (by linarith) (by norm_num)) hm.le
      linarith

private lemma shiftBox_left_inv {c t : ℝ} (hc : |c| ≤ 1 / 2) :
    shiftBoxInvFun c (shiftBoxFun c t) = t := by
  rcases abs_le.mp hc with ⟨hc1, hc2⟩
  have hp : 0 < (3 : ℝ) + 4 * c := by linarith
  have hm : 0 < (3 : ℝ) - 4 * c := by linarith
  by_cases h1 : t ≤ -1 / 4
  · have hv : shiftBoxFun c t = -1 + (t + 1) * (3 + 4 * c) / 3 := if_pos h1
    have hle : shiftBoxFun c t ≤ -1 / 4 + c := by rw [hv]; nlinarith
    rw [hv, shiftBoxInvFun, if_pos (hv ▸ hle)]
    field_simp [hp.ne']; ring
  · push Not at h1
    by_cases h2 : t ≤ 1 / 4
    · have hv : shiftBoxFun c t = t + c := by rw [shiftBoxFun, if_neg (not_le.mpr h1), if_pos h2]
      rw [hv, shiftBoxInvFun, if_neg (by linarith), if_pos (by linarith)]
      ring
    · push Not at h2
      have hv : shiftBoxFun c t = 1 - (1 - t) * (3 - 4 * c) / 3 := by
        rw [shiftBoxFun, if_neg (not_le.mpr h1), if_neg (not_le.mpr h2)]
      have hgt : 1 / 4 + c < shiftBoxFun c t := by rw [hv]; nlinarith
      rw [hv, shiftBoxInvFun, if_neg (by linarith), if_neg (not_le.mpr (hv ▸ hgt))]
      field_simp [hm.ne']; ring

private lemma shiftBox_right_inv {c t : ℝ} (hc : |c| ≤ 1 / 2) :
    shiftBoxFun c (shiftBoxInvFun c t) = t := by
  rcases abs_le.mp hc with ⟨hc1, hc2⟩
  have hp : 0 < (3 : ℝ) + 4 * c := by linarith
  have hm : 0 < (3 : ℝ) - 4 * c := by linarith
  by_cases h1 : t ≤ -1 / 4 + c
  · have hv : shiftBoxInvFun c t = -1 + (t + 1) * 3 / (3 + 4 * c) := if_pos h1
    have hle : shiftBoxInvFun c t ≤ -1 / 4 := by
      rw [hv]
      have : (t + 1) * 3 / (3 + 4 * c) ≤ (3 / 4 + c) * 3 / (3 + 4 * c) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by norm_num)) hp.le
      have heq : (3 / 4 + c) * 3 / (3 + 4 * c) = 3 / 4 := by field_simp [hp.ne']
      linarith
    rw [hv, shiftBoxFun, if_pos (hv ▸ hle)]
    field_simp [hp.ne']; ring
  · push Not at h1
    by_cases h2 : t ≤ 1 / 4 + c
    · have hv : shiftBoxInvFun c t = t - c := by
        rw [shiftBoxInvFun, if_neg (not_le.mpr h1), if_pos h2]
      rw [hv, shiftBoxFun, if_neg (by linarith), if_pos (by linarith)]
      ring
    · push Not at h2
      have hv : shiftBoxInvFun c t = 1 - (1 - t) * 3 / (3 - 4 * c) := by
        rw [shiftBoxInvFun, if_neg (not_le.mpr h1), if_neg (not_le.mpr h2)]
      have hgt : 1 / 4 < shiftBoxInvFun c t := by
        rw [hv]
        have : (1 - t) * 3 / (3 - 4 * c) < (3 / 4 - c) * 3 / (3 - 4 * c) :=
          div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) (by norm_num)) hm
        have heq : (3 / 4 - c) * 3 / (3 - 4 * c) = 3 / 4 := by field_simp [hm.ne']
        linarith
      rw [hv, shiftBoxFun, if_neg (by linarith), if_neg (not_le.mpr (hv ▸ hgt))]
      field_simp [hm.ne']; ring

private lemma shiftBoxFun_mid {c t : ℝ} (ht : |t| ≤ 1 / 4) :
    shiftBoxFun c t = t + c := by
  rcases abs_le.mp ht with ⟨ht1, ht2⟩
  dsimp [shiftBoxFun]
  by_cases he : t = -1 / 4
  · rw [if_pos (le_of_eq he), he]; ring
  · rw [if_neg (fun h => he (le_antisymm h (by linarith))), if_pos ht2]

private def tauCorner (α s : ℝ) : ℝ :=
  if s ≤ α then (2 / 3 : ℝ) * (s - α) else 2 * (s - α)

private def tauCornerInv (α u : ℝ) : ℝ :=
  if u ≤ 0 then α + (3 / 2 : ℝ) * u else α + u / 2

private lemma continuous_tauCorner (α : ℝ) : Continuous (tauCorner α) :=
  Continuous.if_le (continuous_const.mul (continuous_id.sub continuous_const))
    (continuous_const.mul (continuous_id.sub continuous_const)) continuous_id continuous_const
    fun s hs => by rw [show s = α from hs]; ring

private lemma continuous_tauCornerInv (α : ℝ) : Continuous (tauCornerInv α) :=
  Continuous.if_le (continuous_const.add (continuous_const.mul continuous_id))
    (continuous_const.add (continuous_id.div_const 2)) continuous_id continuous_const
    fun u hu => by rw [show u = 0 from hu]; ring

private lemma tauCorner_left_inv (α s : ℝ) : tauCornerInv α (tauCorner α s) = s := by
  dsimp [tauCorner, tauCornerInv]
  split_ifs with h1 h2 h2
  · ring
  · exfalso; linarith
  · exfalso; linarith
  · ring

private lemma tauCorner_right_inv (α u : ℝ) : tauCorner α (tauCornerInv α u) = u := by
  dsimp [tauCorner, tauCornerInv]
  split_ifs with h1 h2 h2
  · ring
  · exfalso; linarith
  · exfalso; linarith
  · ring

private lemma tauCorner_mem_Icc {α s : ℝ} (_hα : 0 < α) (hs : s ∈ Set.Icc (-2 * α) (2 * α)) :
    tauCorner α s ∈ Set.Icc (-2 * α) (2 * α) := by
  rcases Set.mem_Icc.mp hs with ⟨hs1, hs2⟩
  dsimp [tauCorner]
  split_ifs <;> constructor <;> linarith

private lemma tauCornerInv_mem_Icc {α u : ℝ} (_hα : 0 < α) (hu : u ∈ Set.Icc (-2 * α) (2 * α)) :
    tauCornerInv α u ∈ Set.Icc (-2 * α) (2 * α) := by
  rcases Set.mem_Icc.mp hu with ⟨hu1, hu2⟩
  dsimp [tauCornerInv]
  split_ifs <;> constructor <;> linarith

private lemma tauCorner_fixes_bdy {α s : ℝ} (hα : 0 < α) (h : s = -2 * α ∨ s = 2 * α) :
    tauCorner α s = s ∧ tauCornerInv α s = s := by
  rcases h with rfl | rfl <;> dsimp [tauCorner, tauCornerInv]
  · constructor <;> [rw [if_pos (by linarith)]; rw [if_pos (by linarith)]] <;> ring
  · constructor <;> [rw [if_neg (by linarith)]; rw [if_neg (by linarith)]] <;> ring

private def tauCornerDir (α : ℝ) (fwd : Bool) (s : ℝ) : ℝ :=
  if fwd then tauCorner α s else tauCornerInv α s

private def cornerRightFun (α : ℝ) (fwd : Bool) (p : ℝ × ℝ) : ℝ × ℝ :=
  let u := tauCornerDir α fwd (p.2 - p.1)
  if u ≤ 0 then (1, 1 + u) else (1 - u, 1)

private def cornerLeftFun (α : ℝ) (fwd : Bool) (p : ℝ × ℝ) : ℝ × ℝ :=
  -(cornerRightFun α fwd (-p))

private lemma continuous_cornerRightFun (α : ℝ) (fwd : Bool) : Continuous (cornerRightFun α fwd) := by
  let ufn : ℝ × ℝ → ℝ := fun p => tauCornerDir α fwd (p.2 - p.1)
  have hufn : Continuous ufn := by
    cases fwd
    · exact (continuous_tauCornerInv α).comp (continuous_snd.sub continuous_fst)
    · exact (continuous_tauCorner α).comp (continuous_snd.sub continuous_fst)
  refine Continuous.if_le ?_ ?_ hufn continuous_const fun p hp => ?_
  · exact continuous_const.prodMk (continuous_const.add hufn)
  · exact (continuous_const.sub hufn).prodMk continuous_const
  · have h0 : ufn p = 0 := hp
    change (1, 1 + ufn p) = (1 - ufn p, 1)
    rw [h0]; simp

private lemma cornerRightFun_norm_eq_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 4) (fwd : Bool)
    {p : ℝ × ℝ} (hp : ‖p‖ = 1) (hp1 : 1 - 2 * α ≤ p.1) (hp2 : 1 - 2 * α ≤ p.2) :
    ‖cornerRightFun α fwd p‖ = 1 ∧
      1 - 2 * α ≤ (cornerRightFun α fwd p).1 ∧ 1 - 2 * α ≤ (cornerRightFun α fwd p).2 ∧
      cornerRightFun α (!fwd) (cornerRightFun α fwd p) = p := by
  have hn : max |p.1| |p.2| = 1 := hp
  have hp1_nonneg : 0 ≤ p.1 := by linarith
  have hp2_nonneg : 0 ≤ p.2 := by linarith
  rw [abs_of_nonneg hp1_nonneg, abs_of_nonneg hp2_nonneg] at hn
  have hmax : p.1 = 1 ∨ p.2 = 1 := max_eq_iff.mp hn |>.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hp_le : p.1 ≤ 1 ∧ p.2 ≤ 1 := by
    constructor <;> [exact (le_max_left _ _).trans hn.le; exact (le_max_right _ _).trans hn.le]
  have hs_mem : p.2 - p.1 ∈ Set.Icc (-2 * α) (2 * α) := ⟨by linarith, by linarith⟩
  have hu_mem : tauCornerDir α fwd (p.2 - p.1) ∈ Set.Icc (-2 * α) (2 * α) := by
    cases fwd
    · exact tauCornerInv_mem_Icc hα0 hs_mem
    · exact tauCorner_mem_Icc hα0 hs_mem
  rcases Set.mem_Icc.mp hu_mem with ⟨hu1, hu2⟩
  have hdiff_id : (if p.2 - p.1 ≤ 0 then ((1 : ℝ), 1 + (p.2 - p.1)) else (1 - (p.2 - p.1), 1)) = p := by
    by_cases hle : p.2 - p.1 ≤ 0
    · rw [if_pos hle]
      have hp1_eq : p.1 = 1 := by
        rcases hmax with h1 | h2
        · exact h1
        · rw [h2] at hle; linarith [hp_le.1]
      ext
      · exact hp1_eq.symm
      · change 1 + (p.2 - p.1) = p.2; rw [hp1_eq]; ring
    · push Not at hle
      rw [if_neg (not_le.mpr hle)]
      have hp2_eq : p.2 = 1 := hmax.resolve_left (fun h1 => by rw [h1] at hle; linarith [hp_le.2])
      ext
      · change 1 - (p.2 - p.1) = p.1; rw [hp2_eq]; ring
      · exact hp2_eq.symm
  set u := tauCornerDir α fwd (p.2 - p.1)
  have hu_inv : tauCornerDir α (!fwd) u = p.2 - p.1 := by
    cases fwd <;> dsimp [tauCornerDir]
    · exact tauCorner_right_inv α (p.2 - p.1)
    · exact tauCorner_left_inv α (p.2 - p.1)
  by_cases hu0 : u ≤ 0
  · have hcr : cornerRightFun α fwd p = (1, 1 + u) := by
      dsimp [cornerRightFun]; exact if_pos hu0
    have hn' : ‖((1 : ℝ), 1 + u)‖ = 1 := by
      change max |(1 : ℝ)| |1 + u| = 1
      rw [abs_of_pos zero_lt_one, abs_of_nonneg (by linarith)]
      exact max_eq_left (by linarith)
    rw [hcr]
    refine ⟨hn', by linarith, by linarith, ?_⟩
    dsimp [cornerRightFun]
    rw [show ((1 : ℝ), 1 + u).2 - ((1 : ℝ), 1 + u).1 = u from by ring, hu_inv]
    exact hdiff_id
  · have hu_pos : 0 < u := not_le.mp hu0
    have hcr : cornerRightFun α fwd p = (1 - u, 1) := by
      dsimp [cornerRightFun]; exact if_neg hu0
    have hn' : ‖(1 - u, (1 : ℝ))‖ = 1 := by
      change max |1 - u| |(1 : ℝ)| = 1
      rw [abs_of_pos zero_lt_one, abs_of_nonneg (by linarith)]
      exact max_eq_right (by linarith)
    rw [hcr]
    refine ⟨hn', by linarith, by linarith, ?_⟩
    dsimp [cornerRightFun]
    rw [show (1 - u, (1 : ℝ)).2 - (1 - u, (1 : ℝ)).1 = u from by ring, hu_inv]
    exact hdiff_id

private lemma cornerRightFun_eq_self_of_bdy {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 4) (fwd : Bool)
    {p : ℝ × ℝ} (hp : ‖p‖ = 1) (hp1 : 1 - 2 * α ≤ p.1) (hp2 : 1 - 2 * α ≤ p.2)
    (hb : p.1 ≤ 1 - 2 * α ∨ p.2 ≤ 1 - 2 * α) :
    cornerRightFun α fwd p = p := by
  have hn : max |p.1| |p.2| = 1 := hp
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at hn
  have hle1 : p.1 ≤ 1 := (le_max_left _ _).trans hn.le
  have hle2 : p.2 ≤ 1 := (le_max_right _ _).trans hn.le
  have hmax : p.1 = 1 ∨ p.2 = 1 := max_eq_iff.mp hn |>.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hs : p.2 - p.1 = -2 * α ∨ p.2 - p.1 = 2 * α := by
    rcases hb with hb1 | hb2
    · have hp1eq : p.1 = 1 - 2 * α := le_antisymm hb1 hp1
      have hp2eq : p.2 = 1 := hmax.resolve_left (by linarith)
      right; linarith
    · have hp2eq : p.2 = 1 - 2 * α := le_antisymm hb2 hp2
      have hp1eq : p.1 = 1 := hmax.resolve_right (by linarith)
      left; linarith
  have hfix : tauCornerDir α fwd (p.2 - p.1) = p.2 - p.1 := by
    cases fwd <;> dsimp [tauCornerDir]
    · exact (tauCorner_fixes_bdy hα0 hs).2
    · exact (tauCorner_fixes_bdy hα0 hs).1
  dsimp [cornerRightFun]
  rw [hfix]
  rcases hmax with hp1_eq | hp2_eq
  · rw [if_pos (by rw [hp1_eq]; linarith)]
    ext <;> [exact hp1_eq.symm; (change 1 + (p.2 - p.1) = p.2; rw [hp1_eq]; ring)]
  · by_cases h1 : p.1 = 1
    · rw [h1, hp2_eq, sub_self, if_pos (le_refl 0)]
      ext <;> [exact h1.symm; (change (1 : ℝ) + 0 = p.2; rw [hp2_eq]; ring)]
    · have hpos : 0 < p.2 - p.1 := by rw [hp2_eq]; exact sub_pos.mpr (lt_of_le_of_ne hle1 h1)
      rw [if_neg (not_le.mpr hpos)]
      ext <;> [(change 1 - (p.2 - p.1) = p.1; rw [hp2_eq]; ring); exact hp2_eq.symm]

private def sigmaCornerFun (α : ℝ) (fwd : Bool) (p : ℝ × ℝ) : ℝ × ℝ :=
  if 1 - 2 * α ≤ p.1 ∧ 1 - 2 * α ≤ p.2 then cornerRightFun α fwd p
  else if p.1 ≤ -(1 - 2 * α) ∧ p.2 ≤ -(1 - 2 * α) then cornerLeftFun α fwd p
  else p

private lemma sigmaCornerFun_sphere {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 4) (fwd : Bool)
    {p : ℝ × ℝ} (hp : p ∈ Metric.sphere (0 : ℝ × ℝ) 1) :
    sigmaCornerFun α fwd p ∈ Metric.sphere (0 : ℝ × ℝ) 1 ∧
      sigmaCornerFun α (!fwd) (sigmaCornerFun α fwd p) = p := by
  rw [Metric.mem_sphere, dist_zero_right] at hp ⊢
  by_cases h1 : 1 - 2 * α ≤ p.1 ∧ 1 - 2 * α ≤ p.2
  · have hsig : sigmaCornerFun α fwd p = cornerRightFun α fwd p := if_pos h1
    obtain ⟨hn, h1', h2', hinv⟩ := cornerRightFun_norm_eq_one hα0 hα1 fwd hp h1.1 h1.2
    refine ⟨hsig ▸ hn, ?_⟩
    rw [hsig, sigmaCornerFun, if_pos ⟨h1', h2'⟩]
    exact hinv
  · by_cases h2 : p.1 ≤ -(1 - 2 * α) ∧ p.2 ≤ -(1 - 2 * α)
    · have hsig : sigmaCornerFun α fwd p = cornerLeftFun α fwd p := by
        rw [sigmaCornerFun, if_neg h1, if_pos h2]
      have hp_neg : ‖-p‖ = 1 := (norm_neg p).symm ▸ hp
      obtain ⟨hn, h1', h2', hinv⟩ := cornerRightFun_norm_eq_one hα0 hα1 fwd hp_neg
          (by change 1 - 2 * α ≤ -p.1; linarith [h2.1])
          (by change 1 - 2 * α ≤ -p.2; linarith [h2.2])
      have hn' : ‖cornerLeftFun α fwd p‖ = 1 := by
        dsimp [cornerLeftFun]; rw [norm_neg]; exact hn
      have hleft : (cornerLeftFun α fwd p).1 ≤ -(1 - 2 * α) ∧ (cornerLeftFun α fwd p).2 ≤ -(1 - 2 * α) := by
        dsimp [cornerLeftFun]; exact ⟨by linarith, by linarith⟩
      have hnot : ¬ (1 - 2 * α ≤ (cornerLeftFun α fwd p).1 ∧ 1 - 2 * α ≤ (cornerLeftFun α fwd p).2) :=
        fun h => by linarith [h.1, hleft.1]
      refine ⟨hsig ▸ hn', ?_⟩
      rw [hsig, sigmaCornerFun, if_neg hnot, if_pos hleft]
      change -(cornerRightFun α (!fwd) (-(-(cornerRightFun α fwd (-p))))) = p
      rw [neg_neg, hinv, neg_neg]
    · have hsig : sigmaCornerFun α fwd p = p := by
        rw [sigmaCornerFun, if_neg h1, if_neg h2]
      rw [hsig]
      exact ⟨hp, by rw [sigmaCornerFun, if_neg h1, if_neg h2]⟩

private lemma sigmaCornerFun_continuousOn {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 4) (fwd : Bool) :
    Continuous (fun p : Metric.sphere (0 : ℝ × ℝ) 1 => sigmaCornerFun α fwd p.1) := by
  let S := Metric.sphere (0 : ℝ × ℝ) 1
  let F₁ : Set S := { p | 1 - 2 * α ≤ p.1.1 ∧ 1 - 2 * α ≤ p.1.2 }
  let F₂ : Set S := { p | p.1.1 ≤ -(1 - 2 * α) ∧ p.1.2 ≤ -(1 - 2 * α) }
  let F₀ : Set S := { p | (p.1.1 ≤ 1 - 2 * α ∨ p.1.2 ≤ 1 - 2 * α) ∧
    (-(1 - 2 * α) ≤ p.1.1 ∨ -(1 - 2 * α) ≤ p.1.2) }
  have hF₁ : IsClosed F₁ :=
    (isClosed_le continuous_const (continuous_fst.comp continuous_subtype_val)).inter
      (isClosed_le continuous_const (continuous_snd.comp continuous_subtype_val))
  have hF₂ : IsClosed F₂ :=
    (isClosed_le (continuous_fst.comp continuous_subtype_val) continuous_const).inter
      (isClosed_le (continuous_snd.comp continuous_subtype_val) continuous_const)
  have hF₀ : IsClosed F₀ :=
    ((isClosed_le (continuous_fst.comp continuous_subtype_val) continuous_const).union
      (isClosed_le (continuous_snd.comp continuous_subtype_val) continuous_const)).inter
      ((isClosed_le continuous_const (continuous_fst.comp continuous_subtype_val)).union
      (isClosed_le continuous_const (continuous_snd.comp continuous_subtype_val)))
  have hcov : F₀ ∪ F₁ ∪ F₂ = Set.univ := by
    ext p
    simp only [Set.mem_union, Set.mem_univ, iff_true, Set.mem_ofPred_eq, F₀, F₁, F₂]
    by_cases h1 : 1 - 2 * α ≤ p.1.1 ∧ 1 - 2 * α ≤ p.1.2
    · exact Or.inl (Or.inr h1)
    · by_cases h2 : p.1.1 ≤ -(1 - 2 * α) ∧ p.1.2 ≤ -(1 - 2 * α)
      · exact Or.inr h2
      · left; left
        rw [not_and_or] at h1 h2
        exact ⟨h1.imp not_le.mp not_le.mp |>.imp le_of_lt le_of_lt,
          h2.imp not_le.mp not_le.mp |>.imp le_of_lt le_of_lt⟩
  refine continuous_of_three_closed hF₀ hF₁ hF₂ hcov continuous_subtype_val
    ((continuous_cornerRightFun α fwd).comp continuous_subtype_val)
    (((continuous_cornerRightFun α fwd).comp continuous_neg).neg.comp continuous_subtype_val)
    (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_)
  · have hpnorm : ‖p.1‖ = 1 := by
      have hm := p.2; rw [Metric.mem_sphere, dist_zero_right] at hm; exact hm
    by_cases h1 : 1 - 2 * α ≤ p.1.1 ∧ 1 - 2 * α ≤ p.1.2
    · rw [sigmaCornerFun, if_pos h1]
      exact cornerRightFun_eq_self_of_bdy hα0 hα1 fwd hpnorm h1.1 h1.2 hp.1
    · by_cases h2 : p.1.1 ≤ -(1 - 2 * α) ∧ p.1.2 ≤ -(1 - 2 * α)
      · rw [sigmaCornerFun, if_neg h1, if_pos h2]
        have hpneg : ‖-p.1‖ = 1 := by rw [norm_neg]; exact hpnorm
        have hneg := cornerRightFun_eq_self_of_bdy hα0 hα1 fwd hpneg
          (by change 1 - 2 * α ≤ -p.1.1; linarith [h2.1])
          (by change 1 - 2 * α ≤ -p.1.2; linarith [h2.2])
          (by rcases hp.2 with hb1 | hb2
              · left; change -p.1.1 ≤ 1 - 2 * α; linarith
              · right; change -p.1.2 ≤ 1 - 2 * α; linarith)
        dsimp [cornerLeftFun]; rw [hneg, neg_neg]
      · rw [sigmaCornerFun, if_neg h1, if_neg h2]
  · rcases hp with ⟨hp1, hp2⟩
    rw [sigmaCornerFun, if_pos ⟨hp1, hp2⟩]; rfl
  · rcases hp with ⟨hp1, hp2⟩
    have hnot : ¬ (1 - 2 * α ≤ p.1.1 ∧ 1 - 2 * α ≤ p.1.2) := fun h => by linarith [h.1, hp1]
    rw [sigmaCornerFun, if_neg hnot, if_pos ⟨hp1, hp2⟩]; rfl

private def sigmaCornerHomeo (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 4) :
    Metric.sphere (0 : ℝ × ℝ) 1 ≃ₜ Metric.sphere (0 : ℝ × ℝ) 1 where
  toFun p := ⟨sigmaCornerFun α true p.1, (sigmaCornerFun_sphere hα0 hα1 true p.2).1⟩
  invFun p := ⟨sigmaCornerFun α false p.1, (sigmaCornerFun_sphere hα0 hα1 false p.2).1⟩
  left_inv p := Subtype.ext (sigmaCornerFun_sphere hα0 hα1 true p.2).2
  right_inv p := Subtype.ext (sigmaCornerFun_sphere hα0 hα1 false p.2).2
  continuous_toFun := Continuous.subtype_mk (sigmaCornerFun_continuousOn hα0 hα1 true) _
  continuous_invFun := Continuous.subtype_mk (sigmaCornerFun_continuousOn hα0 hα1 false) _

private lemma unit_smul_sphere {p : ℝ × ℝ} (hp : p ≠ 0) :
    ‖p‖⁻¹ • p ∈ Metric.sphere (0 : ℝ × ℝ) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)]

private def coneFun (σ : Metric.sphere (0 : ℝ × ℝ) 1 ≃ₜ Metric.sphere (0 : ℝ × ℝ) 1)
    (p : ℝ × ℝ) : ℝ × ℝ :=
  if hp : p = 0 then 0 else ‖p‖ • (σ ⟨‖p‖⁻¹ • p, unit_smul_sphere hp⟩).1

private lemma coneFun_norm (σ : Metric.sphere (0 : ℝ × ℝ) 1 ≃ₜ Metric.sphere (0 : ℝ × ℝ) 1)
    (p : ℝ × ℝ) : ‖coneFun σ p‖ = ‖p‖ := by
  by_cases hp : p = 0
  · simp [coneFun, hp]
  · simp only [coneFun, dif_neg hp, norm_smul, norm_norm]
    have h1 : ‖(σ ⟨‖p‖⁻¹ • p, unit_smul_sphere hp⟩).1‖ = 1 := by
      have hm := (σ ⟨‖p‖⁻¹ • p, unit_smul_sphere hp⟩).2
      rw [Metric.mem_sphere, dist_zero_right] at hm
      exact hm
    rw [h1, mul_one]

private lemma coneFun_left_inv (σ : Metric.sphere (0 : ℝ × ℝ) 1 ≃ₜ Metric.sphere (0 : ℝ × ℝ) 1)
    (p : ℝ × ℝ) : coneFun σ.symm (coneFun σ p) = p := by
  by_cases hp : p = 0
  · simp [coneFun, hp]
  · have hnz : coneFun σ p ≠ 0 := by
      rw [← norm_ne_zero_iff, coneFun_norm]
      exact norm_ne_zero_iff.mpr hp
    have hn : ‖coneFun σ p‖ = ‖p‖ := coneFun_norm σ p
    have hu : ‖coneFun σ p‖⁻¹ • coneFun σ p = (σ ⟨‖p‖⁻¹ • p, unit_smul_sphere hp⟩).1 := by
      calc ‖coneFun σ p‖⁻¹ • coneFun σ p
          = ‖p‖⁻¹ • (‖p‖ • (σ ⟨‖p‖⁻¹ • p, unit_smul_sphere hp⟩).1) := by
            rw [hn]; simp only [coneFun, dif_neg hp]
        _ = (‖p‖⁻¹ * ‖p‖) • (σ ⟨‖p‖⁻¹ • p, unit_smul_sphere hp⟩).1 := smul_smul _ _ _
        _ = (σ ⟨‖p‖⁻¹ • p, unit_smul_sphere hp⟩).1 := by
            rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp), one_smul]
    have hsub : (⟨‖coneFun σ p‖⁻¹ • coneFun σ p, unit_smul_sphere hnz⟩ : Metric.sphere (0 : ℝ × ℝ) 1) =
        σ ⟨‖p‖⁻¹ • p, unit_smul_sphere hp⟩ := Subtype.ext hu
    change (if hnz' : coneFun σ p = 0 then 0
      else ‖coneFun σ p‖ • (σ.symm ⟨‖coneFun σ p‖⁻¹ • coneFun σ p, unit_smul_sphere hnz'⟩).1) = p
    rw [dif_neg hnz, hsub, σ.symm_apply_apply, hn, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hp), one_smul]

private lemma continuous_coneFun (σ : Metric.sphere (0 : ℝ × ℝ) 1 ≃ₜ Metric.sphere (0 : ℝ × ℝ) 1) :
    Continuous (coneFun σ) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p = 0
  · subst hp
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun {q} hq => ?_⟩
    rw [dist_zero_right] at hq
    have hc0 : coneFun σ 0 = 0 := dif_pos rfl
    rw [hc0, dist_zero_right, coneFun_norm]
    exact hq
  · have hopen : IsOpen { q : ℝ × ℝ | q ≠ 0 } := isClosed_singleton.isOpen_compl
    have hg : Continuous (fun q : { q : ℝ × ℝ // q ≠ 0 } =>
        ‖q.1‖ • (σ ⟨‖q.1‖⁻¹ • q.1, unit_smul_sphere q.2⟩).1) := by
      refine (continuous_norm.comp continuous_subtype_val).smul ?_
      refine continuous_subtype_val.comp (σ.continuous.comp (Continuous.subtype_mk ?_ _))
      exact ((continuous_norm.comp continuous_subtype_val).inv₀
        (fun q => norm_ne_zero_iff.mpr q.2)).smul continuous_subtype_val
    have hcont_sub : ContinuousAt (coneFun σ ∘ Subtype.val) (⟨p, hp⟩ : { q : ℝ × ℝ // q ≠ 0 }) :=
      (hg.congr fun q => by simp [coneFun, q.2]).continuousAt
    exact hopen.isOpenEmbedding_subtypeVal.continuousAt_iff.mp hcont_sub

private lemma mem_Icc_prod_iff_norm_le_one (p : ℝ × ℝ) :
    (p.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ p.2 ∈ Set.Icc (-1 : ℝ) 1) ↔ ‖p‖ ≤ 1 := by
  change (p.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ p.2 ∈ Set.Icc (-1 : ℝ) 1) ↔ max |p.1| |p.2| ≤ 1
  rw [max_le_iff, abs_le, abs_le, Set.mem_Icc, Set.mem_Icc]

private def coneBoxHomeo (σ : Metric.sphere (0 : ℝ × ℝ) 1 ≃ₜ Metric.sphere (0 : ℝ × ℝ) 1) :
    (Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1) ≃ₜ (Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1) where
  toFun p :=
    let q := coneFun σ (p.1.1, p.2.1)
    have hq : ‖q‖ ≤ 1 := by
      rw [coneFun_norm]
      exact (mem_Icc_prod_iff_norm_le_one (p.1.1, p.2.1)).mp ⟨p.1.2, p.2.2⟩
    have hmem := (mem_Icc_prod_iff_norm_le_one q).mpr hq
    (⟨q.1, hmem.1⟩, ⟨q.2, hmem.2⟩)
  invFun p :=
    let q := coneFun σ.symm (p.1.1, p.2.1)
    have hq : ‖q‖ ≤ 1 := by
      rw [coneFun_norm]
      exact (mem_Icc_prod_iff_norm_le_one (p.1.1, p.2.1)).mp ⟨p.1.2, p.2.2⟩
    have hmem := (mem_Icc_prod_iff_norm_le_one q).mpr hq
    (⟨q.1, hmem.1⟩, ⟨q.2, hmem.2⟩)
  left_inv p := by
    ext <;> simp [coneFun_left_inv]
  right_inv p := by
    have h1 := coneFun_left_inv σ.symm (p.1.1, p.2.1)
    rw [σ.symm_symm] at h1
    ext <;> [exact congrArg Prod.fst h1; exact congrArg Prod.snd h1]
  continuous_toFun := by
    have hc : Continuous (fun p : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1 =>
        coneFun σ (p.1.1, p.2.1)) :=
      (continuous_coneFun σ).comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
    exact (Continuous.subtype_mk (continuous_fst.comp hc) _).prodMk
      (Continuous.subtype_mk (continuous_snd.comp hc) _)
  continuous_invFun := by
    have hc : Continuous (fun p : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1 =>
        coneFun σ.symm (p.1.1, p.2.1)) :=
      (continuous_coneFun σ.symm).comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
    exact (Continuous.subtype_mk (continuous_fst.comp hc) _).prodMk
      (Continuous.subtype_mk (continuous_snd.comp hc) _)

private def chiHomeo (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 4) :
    (Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1) ≃ₜ (Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1) :=
  coneBoxHomeo (sigmaCornerHomeo α hα0 hα1)

private lemma chiHomeo_diag {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 4) (v : Set.Icc (-1 : ℝ) 1) :
    let u : Set.Icc (-1 : ℝ) 1 := ⟨(1 - α) * v.1, by
      rcases Set.mem_Icc.mp v.2 with ⟨hv1, hv2⟩
      constructor <;> nlinarith⟩
    chiHomeo α hα0 hα1 (u, v) = (v, v) := by
  intro u
  rcases lt_trichotomy v.1 0 with hv_neg | hv0 | hv_pos
  · have hp_nz : ((1 - α) * v.1, v.1) ≠ (0 : ℝ × ℝ) := by
      intro h; exact hv_neg.ne (congrArg Prod.snd h)
    have hn : ‖((1 - α) * v.1, v.1)‖ = -v.1 := by
      change max |(1 - α) * v.1| |v.1| = -v.1
      rw [abs_mul, abs_of_pos (by linarith), abs_of_neg hv_neg]
      exact max_eq_right (by nlinarith)
    have hunit : ‖((1 - α) * v.1, v.1)‖⁻¹ • ((1 - α) * v.1, v.1) = (-(1 - α), -1) := by
      rw [hn]; ext <;> [change (-v.1)⁻¹ * ((1 - α) * v.1) = -(1 - α); change (-v.1)⁻¹ * v.1 = -1]
      · field_simp [hv_neg.ne]
      · field_simp [hv_neg.ne]
    have hsig : sigmaCornerFun α true (-(1 - α), -1) = (-1, -1) := by
      have hnot : ¬ (1 - 2 * α ≤ -(1 - α) ∧ 1 - 2 * α ≤ (-1 : ℝ)) := fun h => by linarith [h.2]
      have hleft : -(1 - α) ≤ -(1 - 2 * α) ∧ (-1 : ℝ) ≤ -(1 - 2 * α) := ⟨by linarith, by linarith⟩
      rw [sigmaCornerFun, if_neg hnot, if_pos hleft]
      dsimp [cornerLeftFun, cornerRightFun]
      have htau : tauCornerDir α true ((-(-(1 : ℝ))) - (-(-(1 - α)))) = 0 := by
        dsimp [tauCornerDir, tauCorner]
        rw [show ((-(-(1 : ℝ))) - (-(-(1 - α)))) = α from by ring, if_pos (le_refl α)]
        ring
      rw [htau, if_pos (le_refl 0)]
      norm_num
    have hcone : coneFun (sigmaCornerHomeo α hα0 hα1) ((1 - α) * v.1, v.1) = (v.1, v.1) := by
      simp only [coneFun, dif_neg hp_nz]
      have hsub : (⟨‖((1 - α) * v.1, v.1)‖⁻¹ • ((1 - α) * v.1, v.1), unit_smul_sphere hp_nz⟩ :
          Metric.sphere (0 : ℝ × ℝ) 1) = ⟨(-(1 - α), -1), by rw [← hunit]; exact unit_smul_sphere hp_nz⟩ :=
        Subtype.ext hunit
      rw [hsub]
      change ‖((1 - α) * v.1, v.1)‖ • sigmaCornerFun α true (-(1 - α), -1) = (v.1, v.1)
      rw [hsig, hn]
      ext <;> [change (-v.1) * (-1) = v.1; change (-v.1) * (-1) = v.1] <;> ring
    ext
    · exact congrArg Prod.fst hcone
    · exact congrArg Prod.snd hcone
  · ext
    · change (coneFun (sigmaCornerHomeo α hα0 hα1) ((1 - α) * v.1, v.1)).1 = v.1
      rw [hv0]; simp [coneFun]
    · change (coneFun (sigmaCornerHomeo α hα0 hα1) ((1 - α) * v.1, v.1)).2 = v.1
      rw [hv0]; simp [coneFun]
  · have hp_nz : ((1 - α) * v.1, v.1) ≠ (0 : ℝ × ℝ) := by
      intro h; exact hv_pos.ne' (congrArg Prod.snd h)
    have hn : ‖((1 - α) * v.1, v.1)‖ = v.1 := by
      change max |(1 - α) * v.1| |v.1| = v.1
      rw [abs_mul, abs_of_pos (by linarith), abs_of_pos hv_pos]
      exact max_eq_right (by nlinarith)
    have hunit : ‖((1 - α) * v.1, v.1)‖⁻¹ • ((1 - α) * v.1, v.1) = (1 - α, 1) := by
      rw [hn]; ext <;> [change v.1⁻¹ * ((1 - α) * v.1) = 1 - α; change v.1⁻¹ * v.1 = 1]
      · field_simp [hv_pos.ne']
      · field_simp [hv_pos.ne']
    have hsig : sigmaCornerFun α true (1 - α, 1) = (1, 1) := by
      rw [sigmaCornerFun, if_pos ⟨by linarith, by linarith⟩]
      dsimp [cornerRightFun]
      have hdiff : ((1 - α, (1 : ℝ)).2 - (1 - α, (1 : ℝ)).1) = α := by ring
      have htau : tauCornerDir α true α = 0 := by
        dsimp [tauCornerDir, tauCorner]; rw [if_pos (le_refl α)]; ring
      rw [hdiff, htau, if_pos (le_refl 0)]
      norm_num
    have hcone : coneFun (sigmaCornerHomeo α hα0 hα1) ((1 - α) * v.1, v.1) = (v.1, v.1) := by
      simp only [coneFun, dif_neg hp_nz]
      have hsub : (⟨‖((1 - α) * v.1, v.1)‖⁻¹ • ((1 - α) * v.1, v.1), unit_smul_sphere hp_nz⟩ :
          Metric.sphere (0 : ℝ × ℝ) 1) = ⟨(1 - α, 1), by rw [← hunit]; exact unit_smul_sphere hp_nz⟩ :=
        Subtype.ext hunit
      rw [hsub]
      change ‖((1 - α) * v.1, v.1)‖ • sigmaCornerFun α true (1 - α, 1) = (v.1, v.1)
      rw [hsig, hn]
      ext <;> [change v.1 * 1 = v.1; change v.1 * 1 = v.1] <;> ring
    ext
    · exact congrArg Prod.fst hcone
    · exact congrArg Prod.snd hcone

private lemma norm_chiHomeo_sub_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 4)
    (p : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1) :
    ‖((chiHomeo α hα0 hα1 p).1.1, (chiHomeo α hα0 hα1 p).2.1) - (p.1.1, p.2.1)‖ ≤ 2 * α := by
  let q : ℝ × ℝ := (p.1.1, p.2.1)
  change ‖coneFun (sigmaCornerHomeo α hα0 hα1) q - q‖ ≤ 2 * α
  by_cases hq : q = 0
  · rw [hq]; simp [coneFun]; linarith
  · have hq_le : ‖q‖ ≤ 1 := (mem_Icc_prod_iff_norm_le_one q).mp ⟨p.1.2, p.2.2⟩
    let u := ‖q‖⁻¹ • q
    have hu_sph : u ∈ Metric.sphere (0 : ℝ × ℝ) 1 := unit_smul_sphere hq
    have hsig_bd : ‖sigmaCornerFun α true u - u‖ ≤ 2 * α := by
      have hu_norm : ‖u‖ = 1 := by rw [Metric.mem_sphere, dist_zero_right] at hu_sph; exact hu_sph
      have hu_le : |u.1| ≤ 1 ∧ |u.2| ≤ 1 :=
        max_le_iff.mp (by change max |u.1| |u.2| ≤ 1; exact le_of_eq hu_norm)
      rcases abs_le.mp hu_le.1 with ⟨hu1l, hu1r⟩
      rcases abs_le.mp hu_le.2 with ⟨hu2l, hu2r⟩
      by_cases h1 : 1 - 2 * α ≤ u.1 ∧ 1 - 2 * α ≤ u.2
      · rw [sigmaCornerFun, if_pos h1]
        obtain ⟨hn', h1', h2', _⟩ := cornerRightFun_norm_eq_one hα0 hα1 true hu_norm h1.1 h1.2
        have hr_le : |(cornerRightFun α true u).1| ≤ 1 ∧ |(cornerRightFun α true u).2| ≤ 1 :=
          max_le_iff.mp (by change max |(cornerRightFun α true u).1| |(cornerRightFun α true u).2| ≤ 1; exact le_of_eq hn')
        have hr1 : (cornerRightFun α true u).1 ≤ 1 := (abs_le.mp hr_le.1).2
        have hr2 : (cornerRightFun α true u).2 ≤ 1 := (abs_le.mp hr_le.2).2
        change max |((cornerRightFun α true u).1 - u.1)| |((cornerRightFun α true u).2 - u.2)| ≤ 2 * α
        rw [max_le_iff, abs_le, abs_le]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · by_cases h2 : u.1 ≤ -(1 - 2 * α) ∧ u.2 ≤ -(1 - 2 * α)
        · rw [sigmaCornerFun, if_neg h1, if_pos h2]
          have hu_neg : ‖-u‖ = 1 := (norm_neg u).symm ▸ hu_norm
          obtain ⟨hn', h1', h2', _⟩ := cornerRightFun_norm_eq_one hα0 hα1 true hu_neg
            (by change 1 - 2 * α ≤ -u.1; linarith [h2.1])
            (by change 1 - 2 * α ≤ -u.2; linarith [h2.2])
          have hr_le : |(cornerRightFun α true (-u)).1| ≤ 1 ∧ |(cornerRightFun α true (-u)).2| ≤ 1 :=
            max_le_iff.mp (by change max |(cornerRightFun α true (-u)).1| |(cornerRightFun α true (-u)).2| ≤ 1; exact le_of_eq hn')
          have hr1 : -1 ≤ (cornerLeftFun α true u).1 ∧ (cornerLeftFun α true u).1 ≤ -(1 - 2 * α) := by
            dsimp [cornerLeftFun]
            exact ⟨by linarith [(abs_le.mp hr_le.1).2], by linarith⟩
          have hr2 : -1 ≤ (cornerLeftFun α true u).2 ∧ (cornerLeftFun α true u).2 ≤ -(1 - 2 * α) := by
            dsimp [cornerLeftFun]
            exact ⟨by linarith [(abs_le.mp hr_le.2).2], by linarith⟩
          change max |((cornerLeftFun α true u).1 - u.1)| |((cornerLeftFun α true u).2 - u.2)| ≤ 2 * α
          rw [max_le_iff, abs_le, abs_le]
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        · rw [sigmaCornerFun, if_neg h1, if_neg h2, sub_self, norm_zero]
          positivity
    have hdiff : coneFun (sigmaCornerHomeo α hα0 hα1) q - q =
        ‖q‖ • (sigmaCornerFun α true u - u) := by
      simp only [coneFun, dif_neg hq]
      rw [smul_sub, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hq), one_smul]
      rfl
    rw [hdiff, norm_smul, norm_norm]
    calc ‖q‖ * ‖sigmaCornerFun α true u - u‖ ≤ 1 * (2 * α) :=
          mul_le_mul hq_le hsig_bd (norm_nonneg _) zero_le_one
      _ = 2 * α := one_mul _

private def tauCap (θ s : ℝ) : ℝ :=
  if s ≤ θ then s / θ else 1 + (s - θ) / (2 - θ)

private def tauCapInv (θ u : ℝ) : ℝ :=
  if u ≤ 1 then θ * u else θ + (2 - θ) * (u - 1)

private lemma continuous_tauCap {θ : ℝ} (hθ0 : θ ≠ 0) : Continuous (tauCap θ) :=
  Continuous.if_le (continuous_id.div_const _)
    (continuous_const.add ((continuous_id.sub continuous_const).div_const _))
    continuous_id continuous_const fun s hs => by rw [hs, div_self hθ0]; ring

private lemma continuous_tauCapInv {θ : ℝ} : Continuous (tauCapInv θ) :=
  Continuous.if_le (continuous_const.mul continuous_id)
    (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))
    continuous_id continuous_const fun u hu => by rw [hu]; ring

private lemma tauCap_mem_Icc {θ s : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hs : s ∈ Set.Icc (0 : ℝ) 2) :
    tauCap θ s ∈ Set.Icc (0 : ℝ) 2 := by
  rcases Set.mem_Icc.mp hs with ⟨hs0, hs2⟩
  dsimp [tauCap]
  split_ifs with h
  · exact ⟨div_nonneg hs0 hθ0.le, (div_le_one hθ0).mpr h |>.trans (by norm_num)⟩
  · push Not at h
    have h2 : 0 < 2 - θ := by linarith
    constructor
    · have : 0 ≤ (s - θ) / (2 - θ) := div_nonneg (by linarith) h2.le
      linarith
    · have : (s - θ) / (2 - θ) ≤ 1 := (div_le_one h2).mpr (by linarith)
      linarith

private lemma tauCapInv_mem_Icc {θ u : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hu : u ∈ Set.Icc (0 : ℝ) 2) :
    tauCapInv θ u ∈ Set.Icc (0 : ℝ) 2 := by
  rcases Set.mem_Icc.mp hu with ⟨hu0, hu2⟩
  dsimp [tauCapInv]
  split_ifs with h
  · constructor <;> nlinarith
  · constructor <;> nlinarith

private lemma tauCap_left_inv {θ s : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    tauCapInv θ (tauCap θ s) = s := by
  have h2 : 0 < 2 - θ := by linarith
  by_cases h : s ≤ θ
  · have hv : tauCap θ s = s / θ := if_pos h
    have hle : s / θ ≤ 1 := (div_le_one hθ0).mpr h
    rw [hv, tauCapInv, if_pos hle, mul_div_cancel₀ _ hθ0.ne']
  · push Not at h
    have hv : tauCap θ s = 1 + (s - θ) / (2 - θ) := by rw [tauCap, if_neg (not_le.mpr h)]
    have hgt : 1 < 1 + (s - θ) / (2 - θ) := by
      have : 0 < (s - θ) / (2 - θ) := div_pos (by linarith) h2
      linarith
    rw [hv, tauCapInv, if_neg (not_le.mpr hgt)]
    field_simp [h2.ne']; ring

private lemma tauCap_right_inv {θ u : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    tauCap θ (tauCapInv θ u) = u := by
  have h2 : 0 < 2 - θ := by linarith
  by_cases h : u ≤ 1
  · have hv : tauCapInv θ u = θ * u := if_pos h
    have hle : θ * u ≤ θ := by nlinarith
    rw [hv, tauCap, if_pos hle, mul_div_cancel_left₀ _ hθ0.ne']
  · push Not at h
    have hv : tauCapInv θ u = θ + (2 - θ) * (u - 1) := by rw [tauCapInv, if_neg (not_le.mpr h)]
    have hgt : θ < θ + (2 - θ) * (u - 1) := by nlinarith
    rw [hv, tauCap, if_neg (not_le.mpr hgt)]
    field_simp [h2.ne']; ring

private def gammaCap (s : ℝ) : ℝ × ℝ :=
  if s ≤ 1 then (1, s) else (2 - s, 1)

private def gammaCapInv (p : ℝ × ℝ) : ℝ :=
  1 + p.2 - p.1

private lemma continuous_gammaCap : Continuous gammaCap :=
  Continuous.if_le (continuous_const.prodMk continuous_id)
    ((continuous_const.sub continuous_id).prodMk continuous_const)
    continuous_id continuous_const fun s hs => by rw [hs]; ext <;> ring

private lemma continuous_gammaCapInv : Continuous gammaCapInv :=
  (continuous_const.add continuous_snd).sub continuous_fst

private lemma gammaCap_prop {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 2) :
    0 ≤ (gammaCap s).1 ∧ 0 ≤ (gammaCap s).2 ∧
      max (gammaCap s).1 (gammaCap s).2 = 1 ∧ gammaCapInv (gammaCap s) = s := by
  rcases Set.mem_Icc.mp hs with ⟨hs0, hs2⟩
  by_cases h : s ≤ 1
  · have hg : gammaCap s = (1, s) := if_pos h
    rw [hg]
    refine ⟨zero_le_one, hs0, max_eq_left h, ?_⟩
    dsimp [gammaCapInv]; ring
  · push Not at h
    have hg : gammaCap s = (2 - s, 1) := by rw [gammaCap, if_neg (not_le.mpr h)]
    rw [hg]
    refine ⟨by linarith, zero_le_one, max_eq_right (by linarith), ?_⟩
    dsimp [gammaCapInv]; ring

private lemma gammaCapInv_prop {p : ℝ × ℝ} (hp1 : 0 ≤ p.1) (hp2 : 0 ≤ p.2)
    (hmax : max p.1 p.2 = 1) :
    gammaCapInv p ∈ Set.Icc (0 : ℝ) 2 ∧ gammaCap (gammaCapInv p) = p := by
  have hle1 : p.1 ≤ 1 := (le_max_left _ _).trans hmax.le
  have hle2 : p.2 ≤ 1 := (le_max_right _ _).trans hmax.le
  by_cases h : p.2 ≤ p.1
  · have hp1_eq : p.1 = 1 := by
      have hm := max_eq_left h
      rw [hm] at hmax; exact hmax
    have hg : gammaCapInv p = p.2 := by dsimp [gammaCapInv]; rw [hp1_eq]; ring
    rw [hg]
    refine ⟨⟨hp2, by linarith⟩, ?_⟩
    rw [gammaCap, if_pos hle2]
    ext <;> [exact hp1_eq.symm; rfl]
  · push Not at h
    have hp2_eq : p.2 = 1 := by
      have hm := max_eq_right h.le
      rw [hm] at hmax; exact hmax
    have hg : gammaCapInv p = 2 - p.1 := by dsimp [gammaCapInv]; rw [hp2_eq]; ring
    rw [hg]
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rw [gammaCap, if_neg (by linarith)]
    ext <;> [ring; exact hp2_eq.symm]

private def pushCapRaw (θ : ℝ) (fwd : Bool) (p : ℝ × ℝ) : ℝ × ℝ :=
  let r := max p.1 p.2
  if r = 0 then (0, 0)
  else
    let u := (1 / r) • p
    let s := gammaCapInv u
    r • gammaCap (if fwd then tauCap θ s else tauCapInv θ s)

private lemma pushCapRaw_of_ne_zero {θ : ℝ} {fwd : Bool} {p : ℝ × ℝ} (h : max p.1 p.2 ≠ 0) :
    pushCapRaw θ fwd p = max p.1 p.2 • gammaCap
      (if fwd then tauCap θ (gammaCapInv ((1 / max p.1 p.2) • p))
       else tauCapInv θ (gammaCapInv ((1 / max p.1 p.2) • p))) := if_neg h

private lemma pushCapRaw_prop {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (fwd : Bool)
    {p : ℝ × ℝ} (hp1 : p.1 ∈ Set.Icc (0 : ℝ) 1) (hp2 : p.2 ∈ Set.Icc (0 : ℝ) 1) :
    (pushCapRaw θ fwd p).1 ∈ Set.Icc (0 : ℝ) 1 ∧ (pushCapRaw θ fwd p).2 ∈ Set.Icc (0 : ℝ) 1 ∧
      max (pushCapRaw θ fwd p).1 (pushCapRaw θ fwd p).2 = max p.1 p.2 ∧
      pushCapRaw θ (!fwd) (pushCapRaw θ fwd p) = p := by
  rcases Set.mem_Icc.mp hp1 with ⟨hp1l, hp1r⟩
  rcases Set.mem_Icc.mp hp2 with ⟨hp2l, hp2r⟩
  set r := max p.1 p.2
  have hr0 : 0 ≤ r := le_max_of_le_left hp1l
  have hr1 : r ≤ 1 := max_le hp1r hp2r
  by_cases hrz : r = 0
  · have hp0 : p = (0, 0) := by
      have h1 : p.1 ≤ 0 := (le_max_left _ _).trans hrz.le
      have h2 : p.2 ≤ 0 := (le_max_right _ _).trans hrz.le
      ext <;> linarith
    have hraw : pushCapRaw θ fwd p = (0, 0) := by dsimp [pushCapRaw]; exact if_pos hrz
    rw [hraw, hp0]
    refine ⟨⟨le_refl 0, zero_le_one⟩, ⟨le_refl 0, zero_le_one⟩, by simp [hrz], ?_⟩
    dsimp [pushCapRaw]; exact if_pos (by simp)
  · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hrz)
    have hraw : pushCapRaw θ fwd p = r • gammaCap (if fwd then tauCap θ (gammaCapInv ((1 / r) • p))
        else tauCapInv θ (gammaCapInv ((1 / r) • p))) := by
      dsimp [pushCapRaw]; exact if_neg hrz
    have hu1 : 0 ≤ ((1 / r) • p).1 := mul_nonneg (div_nonneg zero_le_one hr0) hp1l
    have hu2 : 0 ≤ ((1 / r) • p).2 := mul_nonneg (div_nonneg zero_le_one hr0) hp2l
    have humax : max ((1 / r) • p).1 ((1 / r) • p).2 = 1 := by
      change max ((1 / r) * p.1) ((1 / r) * p.2) = 1
      rw [← mul_max_of_nonneg _ _ (div_nonneg zero_le_one hr0)]
      change (1 / r) * r = 1
      field_simp [hr_pos.ne']
    obtain ⟨hs_mem, hs_inv⟩ := gammaCapInv_prop hu1 hu2 humax
    let t := if fwd then tauCap θ (gammaCapInv ((1 / r) • p))
      else tauCapInv θ (gammaCapInv ((1 / r) • p))
    have ht_mem : t ∈ Set.Icc (0 : ℝ) 2 := by
      cases fwd
      · exact tauCapInv_mem_Icc hθ0 hθ1 hs_mem
      · exact tauCap_mem_Icc hθ0 hθ1 hs_mem
    obtain ⟨hg1, hg2, hgmax, hginv⟩ := gammaCap_prop ht_mem
    have hgle1 : (gammaCap t).1 ≤ 1 := (le_max_left _ _).trans hgmax.le
    have hgle2 : (gammaCap t).2 ≤ 1 := (le_max_right _ _).trans hgmax.le
    rw [hraw]
    have hmax' : max (r • gammaCap t).1 (r • gammaCap t).2 = r := by
      change max (r * (gammaCap t).1) (r * (gammaCap t).2) = r
      rw [← mul_max_of_nonneg _ _ hr0, hgmax, mul_one]
    have hbd1 : (r • gammaCap t).1 ≤ 1 := by
      change r * (gammaCap t).1 ≤ 1
      calc r * (gammaCap t).1 ≤ 1 * 1 := mul_le_mul hr1 hgle1 hg1 zero_le_one
        _ = 1 := one_mul 1
    have hbd2 : (r • gammaCap t).2 ≤ 1 := by
      change r * (gammaCap t).2 ≤ 1
      calc r * (gammaCap t).2 ≤ 1 * 1 := mul_le_mul hr1 hgle2 hg2 zero_le_one
        _ = 1 := one_mul 1
    refine ⟨⟨mul_nonneg hr0 hg1, hbd1⟩, ⟨mul_nonneg hr0 hg2, hbd2⟩, hmax', ?_⟩
    have hinv_t : (if !fwd then tauCap θ t else tauCapInv θ t) = gammaCapInv ((1 / r) • p) := by
      cases fwd <;> dsimp [t]
      · exact tauCap_right_inv hθ0 hθ1
      · exact tauCap_left_inv hθ0 hθ1
    have hrz' : max (r • gammaCap t).1 (r • gammaCap t).2 ≠ 0 := by rw [hmax']; exact hrz
    rw [pushCapRaw_of_ne_zero hrz', hmax']
    have hunit : (1 / r) • (r • gammaCap t) = gammaCap t := by
      rw [smul_smul]; change ((1 / r) * r) • gammaCap t = gammaCap t
      rw [one_div_mul_cancel hr_pos.ne', one_smul]
    rw [hunit, hginv, hinv_t, hs_inv, smul_smul]
    change (r * (1 / r)) • p = p
    rw [mul_one_div_cancel hr_pos.ne', one_smul]

private lemma continuous_pushCapRaw {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (fwd : Bool) :
    Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 =>
      pushCapRaw θ fwd (p.1.1, p.2.1)) := by
  let D := Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1
  let f : D → ℝ × ℝ := fun p => pushCapRaw θ fwd (p.1.1, p.2.1)
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hrz : max p.1.1 p.2.1 = 0
  · have hp0 : (p.1.1, p.2.1) = (0, 0) := by
      have h1 : p.1.1 ≤ 0 := (le_max_left _ _).trans hrz.le
      have h2 : p.2.1 ≤ 0 := (le_max_right _ _).trans hrz.le
      ext <;> linarith [p.1.2.1, p.2.2.1]
    have hfp0 : f p = (0, 0) := by dsimp [f, pushCapRaw]; exact if_pos hrz
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun {q} hq => ?_⟩
    change dist (f q) (f p) < ε
    rw [hfp0]
    have hq_norm : max |q.1.1 - p.1.1| |q.2.1 - p.2.1| < ε := by
      simpa [Prod.dist_eq, Subtype.dist_eq, Real.dist_eq] using hq
    have hq_max : max q.1.1 q.2.1 < ε := by
      have h1 : p.1.1 = 0 := congrArg Prod.fst hp0
      have h2 : p.2.1 = 0 := congrArg Prod.snd hp0
      rw [h1, h2, sub_zero, sub_zero, abs_of_nonneg q.1.2.1, abs_of_nonneg q.2.2.1] at hq_norm
      exact hq_norm
    obtain ⟨hfq1, hfq2, hfqmax, _⟩ := pushCapRaw_prop hθ0 hθ1 fwd (p := (q.1.1, q.2.1)) q.1.2 q.2.2
    change max |(f q).1 - 0| |(f q).2 - 0| < ε
    simp only [sub_zero]
    rw [abs_of_nonneg hfq1.1, abs_of_nonneg hfq2.1]
    exact hfqmax.trans_lt hq_max
  · have hr_pos : 0 < max p.1.1 p.2.1 := lt_of_le_of_ne (le_max_of_le_left p.1.2.1) (Ne.symm hrz)
    let U : Set D := { q | (0 : ℝ) < max q.1.1 q.2.1 }
    have hU : IsOpen U :=
      isOpen_lt continuous_const ((continuous_subtype_val.comp continuous_fst).max
        (continuous_subtype_val.comp continuous_snd))
    let g : U → ℝ × ℝ := fun q =>
      let r := max q.1.1.1 q.1.2.1
      let u := (1 / r) • (q.1.1.1, q.1.2.1)
      let s := gammaCapInv u
      r • gammaCap (if fwd then tauCap θ s else tauCapInv θ s)
    have hg_cont : Continuous g := by
      let rfn : U → ℝ := fun q => max q.1.1.1 q.1.2.1
      have hrfn : Continuous rfn :=
        (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).max
          (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
      have hinvr : Continuous (fun q : U => 1 / rfn q) :=
        continuous_const.div hrfn (fun q => ne_of_gt q.2)
      have hufn : Continuous (fun q : U => (1 / rfn q) • (q.1.1.1, q.1.2.1)) :=
        hinvr.smul ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
      have hsfn : Continuous (fun q : U => gammaCapInv ((1 / rfn q) • (q.1.1.1, q.1.2.1))) :=
        continuous_gammaCapInv.comp hufn
      have htfn : Continuous (fun q : U =>
          if fwd then tauCap θ (gammaCapInv ((1 / rfn q) • (q.1.1.1, q.1.2.1)))
          else tauCapInv θ (gammaCapInv ((1 / rfn q) • (q.1.1.1, q.1.2.1)))) := by
        cases fwd
        · exact continuous_tauCapInv.comp hsfn
        · exact (continuous_tauCap hθ0.ne').comp hsfn
      exact hrfn.smul (continuous_gammaCap.comp htfn)
    have hsub : ContinuousAt (f ∘ Subtype.val) (⟨p, hr_pos⟩ : U) :=
      (hg_cont.congr fun q => by
        have hne : max q.1.1.1 q.1.2.1 ≠ 0 := ne_of_gt q.2
        dsimp [f, pushCapRaw]; rw [if_neg hne]; rfl).continuousAt
    exact hU.isOpenEmbedding_subtypeVal.continuousAt_iff.mp hsub

private lemma pushCapRaw_zero_snd {θ : ℝ} (hθ0 : 0 < θ) (_hθ1 : θ < 1) (fwd : Bool)
    {x : ℝ} (hx0 : 0 ≤ x) : pushCapRaw θ fwd (x, 0) = (x, 0) := by
  by_cases hx : x = 0
  · subst hx; dsimp [pushCapRaw]; simp
  · have hx_pos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx)
    have hmax : max x (0 : ℝ) = x := max_eq_left hx0
    have hne : max x (0 : ℝ) ≠ 0 := by rw [hmax]; exact hx
    have hunit : (1 / x) • (x, (0 : ℝ)) = (1, 0) := by
      ext <;> [change (1 / x) * x = 1; change (1 / x) * 0 = 0]
      · exact one_div_mul_cancel hx_pos.ne'
      · ring
    have hg0 : gammaCapInv (1, (0 : ℝ)) = 0 := by dsimp [gammaCapInv]; ring
    have ht0 : (if fwd then tauCap θ 0 else tauCapInv θ 0) = 0 := by
      cases fwd
      · dsimp [tauCapInv]; rw [if_pos zero_le_one, mul_zero]
      · dsimp [tauCap]; rw [if_pos hθ0.le, zero_div]
    rw [pushCapRaw_of_ne_zero hne, hmax, hunit, hg0, ht0]
    have hgc : gammaCap 0 = (1, 0) := by dsimp [gammaCap]; rw [if_pos zero_le_one]
    rw [hgc]; ext <;> [change x * 1 = x; change x * 0 = 0] <;> ring

private lemma pushCapRaw_zero_fst {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (fwd : Bool)
    {y : ℝ} (hy0 : 0 ≤ y) : pushCapRaw θ fwd (0, y) = (0, y) := by
  by_cases hy : y = 0
  · subst hy; dsimp [pushCapRaw]; simp
  · have hy_pos : 0 < y := lt_of_le_of_ne hy0 (Ne.symm hy)
    have hmax : max (0 : ℝ) y = y := max_eq_right hy0
    have hne : max (0 : ℝ) y ≠ 0 := by rw [hmax]; exact hy
    have hunit : (1 / y) • ((0 : ℝ), y) = (0, 1) := by
      ext <;> [change (1 / y) * 0 = 0; change (1 / y) * y = 1]
      · ring
      · exact one_div_mul_cancel hy_pos.ne'
    have hg2 : gammaCapInv ((0 : ℝ), 1) = 2 := by dsimp [gammaCapInv]; ring
    have ht2 : (if fwd then tauCap θ 2 else tauCapInv θ 2) = 2 := by
      cases fwd
      · dsimp [tauCapInv]; rw [if_neg (by norm_num)]; ring
      · dsimp [tauCap]; rw [if_neg (by linarith)]; field_simp [(by linarith : 2 - θ ≠ 0)]; ring
    rw [pushCapRaw_of_ne_zero hne, hmax, hunit, hg2, ht2]
    have hgc : gammaCap 2 = (0, 1) := by
      dsimp [gammaCap]; rw [if_neg (by norm_num)]; ext <;> norm_num
    rw [hgc]; ext <;> [change y * 0 = 0; change y * 1 = y] <;> ring

private lemma pushCapRaw_fst_pos {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (fwd : Bool)
    {x y : ℝ} (hx0 : 0 < x) (_hx1 : x ≤ 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    0 < (pushCapRaw θ fwd (x, y)).1 := by
  rcases Set.mem_Icc.mp hy with ⟨hy0, hy1⟩
  set r := max x y
  have hr_pos : 0 < r := lt_of_lt_of_le hx0 (le_max_left x y)
  set u : ℝ × ℝ := (1 / r) • (x, y)
  have hraw : pushCapRaw θ fwd (x, y) = r • gammaCap (if fwd then tauCap θ (gammaCapInv u)
      else tauCapInv θ (gammaCapInv u)) := by
    exact pushCapRaw_of_ne_zero hr_pos.ne'
  have hu1 : 0 < u.1 := mul_pos (div_pos zero_lt_one hr_pos) hx0
  have hu2 : 0 ≤ u.2 := mul_nonneg (div_nonneg zero_le_one hr_pos.le) hy0
  have humax : max u.1 u.2 = 1 := by
    change max ((1 / r) * x) ((1 / r) * y) = 1
    rw [← mul_max_of_nonneg _ _ (div_nonneg zero_le_one hr_pos.le)]
    change (1 / r) * r = 1
    exact one_div_mul_cancel hr_pos.ne'
  have hu_le2 : u.2 ≤ 1 := (le_max_right _ _).trans humax.le
  have hs_lt : gammaCapInv u < 2 := by
    change 1 + u.2 - u.1 < 2; linarith
  have hs_nonneg : 0 ≤ gammaCapInv u :=
    (gammaCapInv_prop hu1.le hu2 humax).1.1
  set t := if fwd then tauCap θ (gammaCapInv u)
    else tauCapInv θ (gammaCapInv u)
  have ht_nonneg : 0 ≤ t := by
    cases fwd
    · exact (tauCapInv_mem_Icc hθ0 hθ1 ⟨hs_nonneg, hs_lt.le⟩).1
    · exact (tauCap_mem_Icc hθ0 hθ1 ⟨hs_nonneg, hs_lt.le⟩).1
  have ht_lt : t < 2 := by
    cases fwd
    · change tauCapInv θ (gammaCapInv u) < 2
      dsimp [tauCapInv]
      by_cases hle : gammaCapInv u ≤ 1
      · rw [if_pos hle]; nlinarith
      · rw [if_neg hle]; push Not at hle; nlinarith
    · change tauCap θ (gammaCapInv u) < 2
      dsimp [tauCap]
      by_cases hsθ : gammaCapInv u ≤ θ
      · rw [if_pos hsθ]; exact (div_le_one hθ0).mpr hsθ |>.trans_lt (by norm_num)
      · rw [if_neg hsθ]; push Not at hsθ
        have : (gammaCapInv u - θ) / (2 - θ) < 1 :=
          (div_lt_one (by linarith)).mpr (by linarith)
        linarith
  rw [hraw]
  change 0 < r * (gammaCap t).1
  refine mul_pos hr_pos ?_
  dsimp [gammaCap]
  by_cases ht1 : t ≤ 1
  · rw [if_pos ht1]; exact zero_lt_one
  · rw [if_neg ht1]; linarith

private lemma pushCapRaw_snd_pos {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (fwd : Bool)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy0 : 0 < y) (_hy1 : y ≤ 1) :
    0 < (pushCapRaw θ fwd (x, y)).2 := by
  rcases Set.mem_Icc.mp hx with ⟨hx0, hx1⟩
  set r := max x y
  have hr_pos : 0 < r := lt_of_lt_of_le hy0 (le_max_right x y)
  set u : ℝ × ℝ := (1 / r) • (x, y)
  have hraw : pushCapRaw θ fwd (x, y) = r • gammaCap (if fwd then tauCap θ (gammaCapInv u)
      else tauCapInv θ (gammaCapInv u)) := by
    exact pushCapRaw_of_ne_zero hr_pos.ne'
  have hu1 : 0 ≤ u.1 := mul_nonneg (div_nonneg zero_le_one hr_pos.le) hx0
  have hu2 : 0 < u.2 := mul_pos (div_pos zero_lt_one hr_pos) hy0
  have humax : max u.1 u.2 = 1 := by
    change max ((1 / r) * x) ((1 / r) * y) = 1
    rw [← mul_max_of_nonneg _ _ (div_nonneg zero_le_one hr_pos.le)]
    change (1 / r) * r = 1
    exact one_div_mul_cancel hr_pos.ne'
  have hu_le1 : u.1 ≤ 1 := (le_max_left _ _).trans humax.le
  have hs_pos : 0 < gammaCapInv u := by
    change 0 < 1 + u.2 - u.1; linarith
  have hs_le2 : gammaCapInv u ≤ 2 :=
    (gammaCapInv_prop hu1 hu2.le humax).1.2
  set t := if fwd then tauCap θ (gammaCapInv u)
    else tauCapInv θ (gammaCapInv u)
  have ht_pos : 0 < t := by
    cases fwd
    · change 0 < tauCapInv θ (gammaCapInv u)
      dsimp [tauCapInv]
      by_cases hle : gammaCapInv u ≤ 1
      · rw [if_pos hle]; exact mul_pos hθ0 hs_pos
      · rw [if_neg hle]; push Not at hle; nlinarith
    · change 0 < tauCap θ (gammaCapInv u)
      dsimp [tauCap]
      by_cases hsθ : gammaCapInv u ≤ θ
      · rw [if_pos hsθ]; exact div_pos hs_pos hθ0
      · rw [if_neg hsθ]; push Not at hsθ
        have : 0 < (gammaCapInv u - θ) / (2 - θ) :=
          div_pos (by linarith) (by linarith)
        linarith
  rw [hraw]
  change 0 < r * (gammaCap t).2
  refine mul_pos hr_pos ?_
  dsimp [gammaCap]
  by_cases ht1 : t ≤ 1
  · rw [if_pos ht1]; exact ht_pos
  · rw [if_neg ht1]; exact zero_lt_one

private lemma pushCapRaw_fst_eq_one_iff {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (pushCapRaw θ true (x, y)).1 = 1 ↔ x = 1 ∧ y ≤ θ := by
  rcases Set.mem_Icc.mp hx with ⟨hx0, hx1⟩
  rcases Set.mem_Icc.mp hy with ⟨hy0, hy1⟩
  constructor
  · intro heq
    have hmax1 : max x y = 1 := by
      have hprop := pushCapRaw_prop hθ0 hθ1 true (p := (x, y)) hx hy
      have h1le : 1 ≤ max x y := by
        rw [← hprop.2.2.1, ← heq]
        exact le_max_left _ _
      exact le_antisymm (max_le hx1 hy1) h1le
    have hne : max x y ≠ 0 := hmax1 ▸ one_ne_zero
    have hraw : pushCapRaw θ true (x, y) = gammaCap (tauCap θ (gammaCapInv (x, y))) := by
      rw [pushCapRaw_of_ne_zero hne, hmax1, one_div_one, one_smul]
      simp only [ite_true, one_smul]
    have hgc1 : (gammaCap (tauCap θ (gammaCapInv (x, y)))).1 = 1 := by
      rw [← hraw]; exact heq
    have ht1 : tauCap θ (gammaCapInv (x, y)) ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have hg : gammaCap (tauCap θ (gammaCapInv (x, y))) = (2 - tauCap θ (gammaCapInv (x, y)), 1) := by
        dsimp [gammaCap]; exact if_neg (not_le.mpr hgt)
      rw [hg] at hgc1
      linarith
    have hsθ : gammaCapInv (x, y) ≤ θ := by
      by_contra hgt
      push Not at hgt
      have htau : tauCap θ (gammaCapInv (x, y)) = 1 + (gammaCapInv (x, y) - θ) / (2 - θ) := by
        dsimp [tauCap]; exact if_neg (not_le.mpr hgt)
      have hpos : 0 < (gammaCapInv (x, y) - θ) / (2 - θ) := div_pos (by linarith) (by linarith)
      linarith
    have hyx : y ≤ x := by
      by_contra hgt
      push Not at hgt
      have hy1_eq : y = 1 := (max_eq_right hgt.le).symm.trans hmax1
      have hinv : gammaCapInv (x, y) = 2 - x := by dsimp [gammaCapInv]; rw [hy1_eq]; ring
      linarith
    have hx_eq : x = 1 := (max_eq_left hyx).symm.trans hmax1
    have hinv : gammaCapInv (x, y) = y := by dsimp [gammaCapInv]; rw [hx_eq]; ring
    rw [hinv] at hsθ
    exact ⟨hx_eq, hsθ⟩
  · rintro ⟨rfl, hyθ⟩
    have hmax1 : max (1 : ℝ) y = 1 := max_eq_left hy1
    have hne : max (1 : ℝ) y ≠ 0 := by rw [hmax1]; exact one_ne_zero
    have hraw : pushCapRaw θ true (1, y) = gammaCap (tauCap θ (gammaCapInv (1, y))) := by
      rw [pushCapRaw_of_ne_zero hne, hmax1, one_div_one, one_smul]
      simp only [ite_true, one_smul]
    have hinv : gammaCapInv (1, y) = y := by dsimp [gammaCapInv]; ring
    have htau1 : tauCap θ y ≤ 1 := by
      dsimp [tauCap]; rw [if_pos hyθ]; exact (div_le_one hθ0).mpr hyθ
    rw [hraw, hinv]
    dsimp [gammaCap]; rw [if_pos htau1]

private def boxGauge (M : ℕ) (hM : 0 < M) (c v : Fin M → ℝ) : ℝ :=
  let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  Finset.univ.sup' Finset.univ_nonempty
    (fun i : Fin M => max ((v i - c i) / (1 - c i)) ((c i - v i) / (1 + c i)))

private lemma continuous_boxGauge {Y : Type*} [TopologicalSpace Y] (M : ℕ) (hM : 0 < M)
    {c v : Y → Fin M → ℝ} (hc : Continuous c) (hv : Continuous v)
    (hc_bd : ∀ y i, |c y i| < 1) :
    Continuous (fun y => boxGauge M hM (c y) (v y)) := by
  let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  rw [continuous_iff_continuousAt]
  intro y
  refine ContinuousAt.finset_sup'_apply Finset.univ_nonempty fun i _ => ?_
  have h1 : ContinuousAt (fun z => (v z i - c z i) / (1 - c z i)) y :=
    (((continuous_apply i).comp hv |>.sub ((continuous_apply i).comp hc)).div
      (continuous_const.sub ((continuous_apply i).comp hc))
      (fun z => by change 1 - c z i ≠ 0; linarith [(abs_lt.mp (hc_bd z i)).2])).continuousAt
  have h2 : ContinuousAt (fun z => (c z i - v z i) / (1 + c z i)) y :=
    ((((continuous_apply i).comp hc).sub ((continuous_apply i).comp hv)).div
      (continuous_const.add ((continuous_apply i).comp hc))
      (fun z => by change 1 + c z i ≠ 0; linarith [(abs_lt.mp (hc_bd z i)).1])).continuousAt
  exact h1.max h2

private lemma boxGauge_nonneg (M : ℕ) (hM : 0 < M) {c v : Fin M → ℝ} (hc : ∀ i, |c i| < 1) :
    0 ≤ boxGauge M hM c v := by
  let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let i₀ : Fin M := ⟨0, hM⟩
  refine le_trans ?_ (Finset.le_sup' (f := fun i : Fin M =>
      max ((v i - c i) / (1 - c i)) ((c i - v i) / (1 + c i))) (Finset.mem_univ i₀))
  rcases le_or_gt (c i₀) (v i₀) with h | h
  · exact le_max_of_le_left (div_nonneg (by linarith) (by linarith [(abs_lt.mp (hc i₀)).2]))
  · exact le_max_of_le_right (div_nonneg (by linarith) (by linarith [(abs_lt.mp (hc i₀)).1]))

private lemma boxGauge_le_one (M : ℕ) (hM : 0 < M) {c v : Fin M → ℝ}
    (hc : ∀ i, |c i| < 1) (hv : ∀ i, v i ∈ Set.Icc (-1 : ℝ) 1) :
    boxGauge M hM c v ≤ 1 := by
  let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  refine Finset.sup'_le Finset.univ_nonempty _ fun i _ => ?_
  have hc1 : 0 < 1 - c i := by linarith [(abs_lt.mp (hc i)).2]
  have hc2 : 0 < 1 + c i := by linarith [(abs_lt.mp (hc i)).1]
  rcases Set.mem_Icc.mp (hv i) with ⟨hv1, hv2⟩
  exact max_le ((div_le_one hc1).mpr (by linarith)) ((div_le_one hc2).mpr (by linarith))

private lemma boxGauge_eq_zero_iff (M : ℕ) (hM : 0 < M) {c v : Fin M → ℝ} (hc : ∀ i, |c i| < 1) :
    boxGauge M hM c v = 0 ↔ v = c := by
  let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  constructor
  · intro hz
    ext i
    have hi : max ((v i - c i) / (1 - c i)) ((c i - v i) / (1 + c i)) ≤ 0 := by
      calc _ ≤ boxGauge M hM c v := Finset.le_sup' (f := fun j : Fin M =>
            max ((v j - c j) / (1 - c j)) ((c j - v j) / (1 + c j))) (Finset.mem_univ i)
        _ = 0 := hz
    have hc1 : 0 < 1 - c i := by linarith [(abs_lt.mp (hc i)).2]
    have hc2 : 0 < 1 + c i := by linarith [(abs_lt.mp (hc i)).1]
    have h1 : v i - c i ≤ 0 := by
      rcases div_nonpos_iff.mp ((le_max_left _ _).trans hi) with ⟨_, hb⟩ | ⟨ha, _⟩
      · linarith
      · exact ha
    have h2 : c i - v i ≤ 0 := by
      rcases div_nonpos_iff.mp ((le_max_right _ _).trans hi) with ⟨_, hb⟩ | ⟨ha, _⟩
      · linarith
      · exact ha
    linarith
  · rintro rfl
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ => by simp)
      (boxGauge_nonneg M hM hc)

private lemma boxGauge_smul (M : ℕ) (hM : 0 < M) (c v : Fin M → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    boxGauge M hM c (c + t • (v - c)) = t * boxGauge M hM c v := by
  let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  dsimp [boxGauge]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ => ?_
    have heq1 : ((c + t • (v - c)) i - c i) / (1 - c i) = t * ((v i - c i) / (1 - c i)) := by
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have heq2 : (c i - (c + t • (v - c)) i) / (1 + c i) = t * ((c i - v i) / (1 + c i)) := by
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    calc max (((c + t • (v - c)) i - c i) / (1 - c i)) ((c i - (c + t • (v - c)) i) / (1 + c i))
        = t * max ((v i - c i) / (1 - c i)) ((c i - v i) / (1 + c i)) := by
          rw [heq1, heq2, ← mul_max_of_nonneg _ _ ht]
      _ ≤ t * Finset.univ.sup' Finset.univ_nonempty
            (fun j : Fin M => max ((v j - c j) / (1 - c j)) ((c j - v j) / (1 + c j))) :=
          mul_le_mul_of_nonneg_left (Finset.le_sup' (f := fun j : Fin M =>
            max ((v j - c j) / (1 - c j)) ((c j - v j) / (1 + c j))) (Finset.mem_univ i)) ht
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [zero_mul]
      have hsub : (0 : ℝ) ≤ max (((c + (0 : ℝ) • (v - c)) ⟨0, hM⟩ - c ⟨0, hM⟩) / (1 - c ⟨0, hM⟩))
          ((c ⟨0, hM⟩ - (c + (0 : ℝ) • (v - c)) ⟨0, hM⟩) / (1 + c ⟨0, hM⟩)) := by
        simp [Pi.add_apply]
      exact hsub.trans (Finset.le_sup' (f := fun i : Fin M =>
        max (((c + (0 : ℝ) • (v - c)) i - c i) / (1 - c i))
          ((c i - (c + (0 : ℝ) • (v - c)) i) / (1 + c i))) (Finset.mem_univ ⟨0, hM⟩))
    · rw [← le_div_iff₀' ht_pos]
      refine Finset.sup'_le Finset.univ_nonempty _ fun i _ => ?_
      rw [le_div_iff₀' ht_pos]
      have heq1 : t * ((v i - c i) / (1 - c i)) = ((c + t • (v - c)) i - c i) / (1 - c i) := by
        simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have heq2 : t * ((c i - v i) / (1 + c i)) = (c i - (c + t • (v - c)) i) / (1 + c i) := by
        simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      calc t * max ((v i - c i) / (1 - c i)) ((c i - v i) / (1 + c i))
          = max (((c + t • (v - c)) i - c i) / (1 - c i))
              ((c i - (c + t • (v - c)) i) / (1 + c i)) := by
            rw [mul_max_of_nonneg _ _ ht, heq1, heq2]
        _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun j : Fin M =>
              max (((c + t • (v - c)) j - c j) / (1 - c j)) ((c j - (c + t • (v - c)) j) / (1 + c j))) :=
            Finset.le_sup' (f := fun j : Fin M =>
              max (((c + t • (v - c)) j - c j) / (1 - c j)) ((c j - (c + t • (v - c)) j) / (1 + c j)))
              (Finset.mem_univ i)

private def pushFaceBoxRaw (β θ : ℝ) (M : ℕ) (hM : 0 < M) (fwd : Bool) (c : Fin M → ℝ)
    (x : ℝ) (v : Fin M → ℝ) : ℝ × (Fin M → ℝ) :=
  if x ≤ 1 - β then (x, v)
  else
    let s := (x - (1 - β)) / β
    let μ := boxGauge M hM c v
    let q := pushCapRaw θ fwd (s, μ)
    (1 - β + β * q.1, if μ = 0 then c else c + (q.2 / μ) • (v - c))

private lemma pushFaceBoxRaw_prop {β θ : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 4)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (M : ℕ) (hM : 0 < M) (fwd : Bool)
    {c : Fin M → ℝ} (hc : ∀ i, |c i| < 1) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    {v : Fin M → ℝ} (hv : ∀ i, v i ∈ Set.Icc (-1 : ℝ) 1) :
    (pushFaceBoxRaw β θ M hM fwd c x v).1 ∈ Set.Icc (-1 : ℝ) 1 ∧
      (∀ i, (pushFaceBoxRaw β θ M hM fwd c x v).2 i ∈ Set.Icc (-1 : ℝ) 1) ∧
      |(pushFaceBoxRaw β θ M hM fwd c x v).1 - x| ≤ β ∧
      pushFaceBoxRaw β θ M hM (!fwd) c
        (pushFaceBoxRaw β θ M hM fwd c x v).1 (pushFaceBoxRaw β θ M hM fwd c x v).2 = (x, v) := by
  by_cases hxle : x ≤ 1 - β
  · have hr : pushFaceBoxRaw β θ M hM fwd c x v = (x, v) := if_pos hxle
    rw [hr]
    refine ⟨hx, hv, by simp [hβ0.le], ?_⟩
    dsimp [pushFaceBoxRaw]; exact if_pos hxle
  · push Not at hxle
    have hr : pushFaceBoxRaw β θ M hM fwd c x v =
        (1 - β + β * (pushCapRaw θ fwd ((x - (1 - β)) / β, boxGauge M hM c v)).1,
         if boxGauge M hM c v = 0 then c else c +
           ((pushCapRaw θ fwd ((x - (1 - β)) / β, boxGauge M hM c v)).2 / boxGauge M hM c v) • (v - c)) := by
      dsimp [pushFaceBoxRaw]; exact if_neg (not_le.mpr hxle)
    set s := (x - (1 - β)) / β
    set μ := boxGauge M hM c v
    set q := pushCapRaw θ fwd (s, μ)
    have hs_pos : 0 < s := div_pos (by linarith) hβ0
    have hs_le : s ≤ 1 := (div_le_one hβ0).mpr (by linarith [hx.2])
    have hμ0 : 0 ≤ μ := boxGauge_nonneg M hM hc
    have hμ1 : μ ≤ 1 := boxGauge_le_one M hM hc hv
    obtain ⟨hq1, hq2, hqmax, hqinv⟩ :=
      pushCapRaw_prop hθ0 hθ1 fwd (p := (s, μ)) ⟨hs_pos.le, hs_le⟩ ⟨hμ0, hμ1⟩
    have hq1_pos : 0 < q.1 := pushCapRaw_fst_pos hθ0 hθ1 fwd hs_pos hs_le ⟨hμ0, hμ1⟩
    have hx'_mem : 1 - β + β * q.1 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by nlinarith [hq1.1], by nlinarith [hq1.2]⟩
    have hv'_mem : ∀ i, (if μ = 0 then c else c + (q.2 / μ) • (v - c)) i ∈ Set.Icc (-1 : ℝ) 1 := by
      intro i
      by_cases hμz : μ = 0
      · rw [if_pos hμz]; exact Set.mem_Icc.mpr ⟨by linarith [(abs_lt.mp (hc i)).1], by linarith [(abs_lt.mp (hc i)).2]⟩
      · rw [if_neg hμz, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
        have hμ_pos : 0 < μ := lt_of_le_of_ne hμ0 (Ne.symm hμz)
        let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
        have hgi : max ((v i - c i) / (1 - c i)) ((c i - v i) / (1 + c i)) ≤ μ :=
          Finset.le_sup' (f := fun j : Fin M => max ((v j - c j) / (1 - c j)) ((c j - v j) / (1 + c j)))
            (Finset.mem_univ i)
        have hc1 : 0 < 1 - c i := by linarith [(abs_lt.mp (hc i)).2]
        have hc2 : 0 < 1 + c i := by linarith [(abs_lt.mp (hc i)).1]
        have hup : v i - c i ≤ μ * (1 - c i) := (div_le_iff₀ hc1).mp ((le_max_left _ _).trans hgi)
        have hdn : c i - v i ≤ μ * (1 + c i) := (div_le_iff₀ hc2).mp ((le_max_right _ _).trans hgi)
        have hq2μ : 0 ≤ q.2 / μ := div_nonneg hq2.1 hμ0
        constructor
        · have h1 : (q.2 / μ) * (c i - v i) ≤ 1 + c i := by
            calc (q.2 / μ) * (c i - v i) ≤ (q.2 / μ) * (μ * (1 + c i)) := mul_le_mul_of_nonneg_left hdn hq2μ
              _ = q.2 * (1 + c i) := by field_simp [hμ_pos.ne']
              _ ≤ 1 * (1 + c i) := mul_le_mul_of_nonneg_right hq2.2 hc2.le
              _ = 1 + c i := one_mul _
          have hneg : (q.2 / μ) * (v i - c i) = -((q.2 / μ) * (c i - v i)) := by ring
          linarith
        · have h2 : (q.2 / μ) * (v i - c i) ≤ 1 - c i := by
            calc (q.2 / μ) * (v i - c i) ≤ (q.2 / μ) * (μ * (1 - c i)) := mul_le_mul_of_nonneg_left hup hq2μ
              _ = q.2 * (1 - c i) := by field_simp [hμ_pos.ne']
              _ ≤ 1 * (1 - c i) := mul_le_mul_of_nonneg_right hq2.2 hc1.le
              _ = 1 - c i := one_mul _
          linarith
    have hdiff_x : |1 - β + β * q.1 - x| ≤ β := by
      rw [abs_le]; constructor <;> nlinarith [hx.2, hq1.1, hq1.2]
    rw [hr]
    refine ⟨hx'_mem, hv'_mem, hdiff_x, ?_⟩
    have hx'_gt : 1 - β < 1 - β + β * q.1 := by nlinarith
    dsimp [pushFaceBoxRaw]
    rw [if_neg (not_le.mpr hx'_gt)]
    have hs'_eq : ((1 - β + β * q.1) - (1 - β)) / β = q.1 := by field_simp [hβ0.ne']; ring
    rw [hs'_eq]
    by_cases hμz : μ = 0
    · rw [if_pos hμz]
      have hvc : v = c := (boxGauge_eq_zero_iff M hM hc).mp hμz
      have hμ' : boxGauge M hM c c = 0 := (boxGauge_eq_zero_iff M hM hc).mpr rfl
      have hq_z : q = (s, 0) := by
        dsimp [q]; rw [hμz]; exact pushCapRaw_zero_snd hθ0 hθ1 fwd hs_pos.le
      rw [hμ', hq_z]
      have hqinv0 : pushCapRaw θ (!fwd) (s, 0) = (s, 0) := pushCapRaw_zero_snd hθ0 hθ1 (!fwd) hs_pos.le
      have hq_eta : ((s, (0 : ℝ)).1, (s, (0 : ℝ)).2) = (s, (0 : ℝ)) := rfl
      rw [hq_eta, hqinv0, if_pos rfl]
      have hx_back : 1 - β + β * s = x := by dsimp [s]; field_simp [hβ0.ne']; ring
      ext <;> [exact hx_back; exact (congrFun hvc _).symm]
    · rw [if_neg hμz]
      have hμ_pos : 0 < μ := lt_of_le_of_ne hμ0 (Ne.symm hμz)
      have hq2_pos : 0 < q.2 := pushCapRaw_snd_pos hθ0 hθ1 fwd ⟨hs_pos.le, hs_le⟩ hμ_pos hμ1
      have hμ'_eq : boxGauge M hM c (c + (q.2 / μ) • (v - c)) = q.2 := by
        rw [boxGauge_smul M hM c v (div_nonneg hq2_pos.le hμ0)]
        change (q.2 / μ) * μ = q.2
        exact div_mul_cancel₀ _ hμ_pos.ne'
      have hq_eta : (q.1, q.2) = q := Prod.eta q
      rw [hμ'_eq, if_neg hq2_pos.ne', hq_eta, hqinv]
      have hx_back : 1 - β + β * s = x := by dsimp [s]; field_simp [hβ0.ne']; ring
      have hv_back : c + (μ / q.2) • (c + (q.2 / μ) • (v - c) - c) = v := by
        rw [add_sub_cancel_left, smul_smul, div_mul_div_cancel₀ hq2_pos.ne', div_self hμ_pos.ne',
          one_smul, add_sub_cancel]
      ext <;> [exact hx_back; exact congrFun hv_back _]

private lemma pushFaceBoxRaw_fst_lt_one_of_gt {β θ : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 4)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (M : ℕ) (hM : 0 < M)
    {c : Fin M → ℝ} (hc : ∀ i, |c i| < 1) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    {v : Fin M → ℝ} (hv : ∀ i, v i ∈ Set.Icc (-1 : ℝ) 1) (hgt : θ < boxGauge M hM c v) :
    (pushFaceBoxRaw β θ M hM true c x v).1 < 1 := by
  by_cases hxle : x ≤ 1 - β
  · have hr : pushFaceBoxRaw β θ M hM true c x v = (x, v) := if_pos hxle
    rw [hr]; linarith
  · push Not at hxle
    have hx'_le : (pushFaceBoxRaw β θ M hM true c x v).1 ≤ 1 :=
      (pushFaceBoxRaw_prop hβ0 hβ1 hθ0 hθ1 M hM true hc hx hv).1.2
    refine lt_of_le_of_ne hx'_le fun heq => ?_
    have hr : (pushFaceBoxRaw β θ M hM true c x v).1 =
        1 - β + β * (pushCapRaw θ true ((x - (1 - β)) / β, boxGauge M hM c v)).1 := by
      dsimp [pushFaceBoxRaw]; rw [if_neg (not_le.mpr hxle)]
    rw [hr] at heq
    have hq1 : (pushCapRaw θ true ((x - (1 - β)) / β, boxGauge M hM c v)).1 = 1 := by
      have : β * ((pushCapRaw θ true ((x - (1 - β)) / β, boxGauge M hM c v)).1 - 1) = 0 := by
        linarith
      rcases mul_eq_zero.mp this with hβz | hqz
      · exact (hβ0.ne' hβz).elim
      · linarith
    have hs_mem : (x - (1 - β)) / β ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(div_nonneg (by linarith) hβ0.le), (div_le_one hβ0).mpr (by linarith [hx.2])⟩
    have hμ_mem : boxGauge M hM c v ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨boxGauge_nonneg M hM hc, boxGauge_le_one M hM hc hv⟩
    have hleθ := ((pushCapRaw_fst_eq_one_iff hθ0 hθ1 hs_mem hμ_mem).mp hq1).2
    linarith

private lemma boxGauge_gt_of_norm_sub {M : ℕ} (hM : 0 < M) {u v : Fin M → ℝ}
    (hu : ∀ i, u i ∈ Set.Icc (-1 : ℝ) 1) {ε₁ : ℝ} (hε0 : 0 < ε₁) (hε1 : ε₁ < 1 / 2)
    (hgap : ∃ j : Fin M, ε₁ ≤ |v j - u j|) :
    ε₁ / 8 < boxGauge M hM ((1 - ε₁ / 2) • u) v := by
  let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  rcases hgap with ⟨j, hj⟩
  set c := (1 - ε₁ / 2) • u
  have hc : ∀ i, |c i| < 1 := fun i => by
    change |(1 - ε₁ / 2) * u i| < 1
    rw [abs_mul, abs_of_pos (by linarith)]
    have hui : |u i| ≤ 1 := abs_le.mpr (hu i)
    nlinarith
  have huc : |u j - c j| ≤ ε₁ / 2 := by
    change |u j - (1 - ε₁ / 2) * u j| ≤ ε₁ / 2
    rw [show u j - (1 - ε₁ / 2) * u j = (ε₁ / 2) * u j by ring, abs_mul, abs_of_pos (by linarith)]
    have huj : |u j| ≤ 1 := abs_le.mpr (hu j)
    nlinarith
  have hvc : ε₁ / 2 ≤ |v j - c j| := by
    have htr : |v j - u j| ≤ |v j - c j| + |c j - u j| := by
      simpa [sub_eq_add_neg, add_assoc] using abs_add_le (v j - c j) (c j - u j)
    rw [abs_sub_comm (c j) (u j)] at htr
    linarith
  have hc1 : 0 < 1 - c j := by linarith [(abs_lt.mp (hc j)).2]
  have hc2 : 0 < 1 + c j := by linarith [(abs_lt.mp (hc j)).1]
  have hc1_le : 1 - c j ≤ 2 := by linarith [(abs_lt.mp (hc j)).1]
  have hc2_le : 1 + c j ≤ 2 := by linarith [(abs_lt.mp (hc j)).2]
  have hterm : ε₁ / 4 ≤ max ((v j - c j) / (1 - c j)) ((c j - v j) / (1 + c j)) := by
    rcases le_or_gt (c j) (v j) with hle | hlt
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hvc
      refine le_max_of_le_left ?_
      rw [le_div_iff₀ hc1]
      nlinarith
    · rw [abs_of_neg (sub_neg.mpr hlt), neg_sub] at hvc
      refine le_max_of_le_right ?_
      rw [le_div_iff₀ hc2]
      nlinarith
  have hlt : ε₁ / 8 < ε₁ / 4 := by linarith
  exact hlt.trans_le (hterm.trans (Finset.le_sup' (f := fun i : Fin M =>
    max ((v i - c i) / (1 - c i)) ((c i - v i) / (1 + c i))) (Finset.mem_univ j)))

private lemma continuous_pushFaceBoxRaw {Y : Type*} [TopologicalSpace Y]
    {β θ : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 4) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (M : ℕ) (hM : 0 < M) (fwd : Bool)
    {c : Y → Fin M → ℝ} (hc : Continuous c) (hc_bd : ∀ y i, |c y i| < 1) :
    Continuous (fun p : Y × Set.Icc (-1 : ℝ) 1 × (Fin M → Set.Icc (-1 : ℝ) 1) =>
      pushFaceBoxRaw β θ M hM fwd (c p.1) p.2.1.1 (fun i => (p.2.2 i).1)) := by
  let D := Y × Set.Icc (-1 : ℝ) 1 × (Fin M → Set.Icc (-1 : ℝ) 1)
  let xfn : D → ℝ := fun p => p.2.1.1
  let vfn : D → Fin M → ℝ := fun p i => (p.2.2 i).1
  let cfn : D → Fin M → ℝ := fun p => c p.1
  have hxfn : Continuous xfn := continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have hvfn : Continuous vfn := continuous_pi fun i =>
    continuous_subtype_val.comp ((continuous_apply i).comp (continuous_snd.comp continuous_snd))
  have hcfn : Continuous cfn := hc.comp continuous_fst
  let sfn : D → ℝ := fun p => min 1 (max 0 ((xfn p - (1 - β)) / β))
  have hsfn : Continuous sfn :=
    continuous_const.min (continuous_const.max ((hxfn.sub continuous_const).div_const β))
  have hsfn_mem : ∀ p, sfn p ∈ Set.Icc (0 : ℝ) 1 := fun p => ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  let μfn : D → ℝ := fun p => boxGauge M hM (cfn p) (vfn p)
  have hμfn : Continuous μfn := continuous_boxGauge M hM hcfn hvfn (fun p i => hc_bd p.1 i)
  have hμfn_mem : ∀ p, μfn p ∈ Set.Icc (0 : ℝ) 1 := fun p =>
    ⟨boxGauge_nonneg M hM (fun i => hc_bd p.1 i),
     boxGauge_le_one M hM (fun i => hc_bd p.1 i) (fun i => (p.2.2 i).2)⟩
  let qfn : D → ℝ × ℝ := fun p => pushCapRaw θ fwd (sfn p, μfn p)
  have hqfn : Continuous qfn := (continuous_pushCapRaw hθ0 hθ1 fwd).comp
    ((Continuous.subtype_mk hsfn hsfn_mem).prodMk (Continuous.subtype_mk hμfn hμfn_mem))
  let right1 : D → ℝ := fun p => 1 - β + β * (qfn p).1
  have hright1 : Continuous right1 := continuous_const.add (continuous_const.mul (continuous_fst.comp hqfn))
  let right2 : D → Fin M → ℝ := fun p =>
    if μfn p = 0 then cfn p else cfn p + ((qfn p).2 / μfn p) • (vfn p - cfn p)
  have hright2 : Continuous right2 := by
    rw [continuous_iff_continuousAt]
    intro p₀
    by_cases hμz : μfn p₀ = 0
    · have hval0 : right2 p₀ = cfn p₀ := by dsimp [right2]; exact if_pos hμz
      have hq2_zero : (qfn p₀).2 = 0 := by
        dsimp [qfn]; rw [hμz]; exact congrArg Prod.snd (pushCapRaw_zero_snd hθ0 hθ1 fwd (hsfn_mem p₀).1)
      have hq2_tend : Filter.Tendsto (fun p => (qfn p).2) (nhds p₀) (nhds 0) := by
        rw [← hq2_zero]; exact (continuous_snd.comp hqfn).continuousAt.tendsto
      rw [ContinuousAt, hval0]
      refine tendsto_pi_nhds.mpr fun i => Metric.tendsto_nhds.mpr fun ε hε => ?_
      have h1 : ∀ᶠ p in nhds p₀, dist (cfn p i) (cfn p₀ i) < ε / 2 :=
        (Metric.tendsto_nhds.mp (((continuous_apply i).comp hcfn).continuousAt.tendsto)) (ε / 2) (by linarith)
      have h2 : ∀ᶠ p in nhds p₀, (qfn p).2 < ε / 4 :=
        hq2_tend.eventually (Iio_mem_nhds (by linarith))
      filter_upwards [h1, h2] with p hp1 hp2
      change |right2 p i - cfn p₀ i| < ε
      by_cases hμp : μfn p = 0
      · have hvp : right2 p = cfn p := if_pos hμp
        rw [hvp]
        exact lt_trans hp1 (by linarith)
      · have hvp : right2 p = cfn p + ((qfn p).2 / μfn p) • (vfn p - cfn p) := if_neg hμp
        rw [hvp, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
        have hμ_pos : 0 < μfn p := lt_of_le_of_ne (hμfn_mem p).1 (Ne.symm hμp)
        have hq2_nn : 0 ≤ (qfn p).2 :=
          (pushCapRaw_prop hθ0 hθ1 fwd (hsfn_mem p) (hμfn_mem p)).2.1.1
        let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
        have hgi : max ((vfn p i - cfn p i) / (1 - cfn p i))
            ((cfn p i - vfn p i) / (1 + cfn p i)) ≤ μfn p :=
          Finset.le_sup' (f := fun j : Fin M => max ((vfn p j - cfn p j) / (1 - cfn p j))
            ((cfn p j - vfn p j) / (1 + cfn p j))) (Finset.mem_univ i)
        have hc1 : 0 < 1 - cfn p i := by linarith [(abs_lt.mp (hc_bd p.1 i)).2]
        have hc2 : 0 < 1 + cfn p i := by linarith [(abs_lt.mp (hc_bd p.1 i)).1]
        have hc1_le : 1 - cfn p i ≤ 2 := by linarith [(abs_lt.mp (hc_bd p.1 i)).1]
        have hc2_le : 1 + cfn p i ≤ 2 := by linarith [(abs_lt.mp (hc_bd p.1 i)).2]
        have hup : vfn p i - cfn p i ≤ 2 * μfn p := by
          have := (div_le_iff₀ hc1).mp ((le_max_left _ _).trans hgi)
          nlinarith [(hμfn_mem p).1]
        have hdn : cfn p i - vfn p i ≤ 2 * μfn p := by
          have := (div_le_iff₀ hc2).mp ((le_max_right _ _).trans hgi)
          nlinarith [(hμfn_mem p).1]
        have habs_diff : |vfn p i - cfn p i| ≤ 2 * μfn p := abs_le.mpr ⟨by linarith, by linarith⟩
        have hstep_bd : |((qfn p).2 / μfn p) * (vfn p i - cfn p i)| ≤ 2 * (qfn p).2 := by
          rw [abs_mul, abs_of_nonneg (div_nonneg hq2_nn hμ_pos.le)]
          calc ((qfn p).2 / μfn p) * |vfn p i - cfn p i| ≤ ((qfn p).2 / μfn p) * (2 * μfn p) :=
                mul_le_mul_of_nonneg_left habs_diff (div_nonneg hq2_nn hμ_pos.le)
            _ = 2 * (qfn p).2 := by field_simp [hμ_pos.ne']
        have htr : |cfn p i + ((qfn p).2 / μfn p) * (vfn p i - cfn p i) - cfn p₀ i| ≤
            |cfn p i - cfn p₀ i| + |((qfn p).2 / μfn p) * (vfn p i - cfn p i)| := by
          simpa [add_sub_right_comm] using abs_add_le (cfn p i - cfn p₀ i)
            (((qfn p).2 / μfn p) * (vfn p i - cfn p i))
        have hcfn_lt : |cfn p i - cfn p₀ i| < ε / 2 := hp1
        linarith
    · have hopen : { p : D | μfn p ≠ 0 } ∈ nhds p₀ :=
        isOpen_ne.preimage hμfn |>.mem_nhds hμz
      have hcont_at : ContinuousAt (fun p : D => cfn p + ((qfn p).2 / μfn p) • (vfn p - cfn p)) p₀ :=
        hcfn.continuousAt.add
          (((continuous_snd.comp hqfn).continuousAt.div hμfn.continuousAt hμz).smul
            (hvfn.continuousAt.sub hcfn.continuousAt))
      refine hcont_at.congr_of_eventuallyEq ?_
      filter_upwards [hopen] with p hp
      dsimp [right2]; exact if_neg hp
  have hglobal : Continuous (fun p : D =>
      if xfn p ≤ 1 - β then (xfn p, vfn p) else (right1 p, right2 p)) := by
    refine Continuous.if_le (hxfn.prodMk hvfn) (hright1.prodMk hright2) hxfn continuous_const ?_
    intro p hxp
    have hsp : sfn p = 0 := by
      dsimp [sfn]
      have hnonpos : (xfn p - (1 - β)) / β ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hβ0.le
      rw [max_eq_left hnonpos, min_eq_right zero_le_one]
    have hqp : qfn p = (0, μfn p) := by
      dsimp [qfn]; rw [hsp]; exact pushCapRaw_zero_fst hθ0 hθ1 fwd (hμfn_mem p).1
    have hr1 : right1 p = xfn p := by dsimp [right1]; rw [hqp]; dsimp; linarith
    have hr2 : right2 p = vfn p := by
      dsimp [right2]; rw [hqp]
      by_cases hμz : μfn p = 0
      · rw [if_pos hμz]
        exact ((boxGauge_eq_zero_iff M hM (fun i => hc_bd p.1 i)).mp hμz).symm
      · rw [if_neg hμz, div_self hμz, one_smul, add_sub_cancel]
    ext1 <;> [exact hr1.symm; exact hr2.symm]
  refine hglobal.congr fun p => ?_
  by_cases hxle : xfn p ≤ 1 - β
  · rw [if_pos hxle]; dsimp [pushFaceBoxRaw]; exact (if_pos hxle).symm
  · rw [if_neg hxle]; dsimp [pushFaceBoxRaw]; rw [if_neg hxle]
    have hxgt : 1 - β < xfn p := not_le.mp hxle
    have hsp : sfn p = (xfn p - (1 - β)) / β := by
      dsimp [sfn]
      have hs0 : 0 ≤ (xfn p - (1 - β)) / β := div_nonneg (by linarith) hβ0.le
      have hs1 : (xfn p - (1 - β)) / β ≤ 1 := (div_le_one hβ0).mpr (by linarith [p.2.1.2.2])
      rw [max_eq_right hs0, min_eq_right hs1]
    have hqp : qfn p = pushCapRaw θ fwd ((xfn p - (1 - β)) / β, μfn p) := by dsimp [qfn]; rw [hsp]
    change (right1 p, right2 p) = _
    dsimp [right1, right2]; rw [hqp]

private lemma pushFaceBoxRaw_fst_lt_one_of_lt {β θ : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 4)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (M : ℕ) (hM : 0 < M)
    {c : Fin M → ℝ} (hc : ∀ i, |c i| < 1) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    {v : Fin M → ℝ} (hv : ∀ i, v i ∈ Set.Icc (-1 : ℝ) 1) (hxlt : x < 1) :
    (pushFaceBoxRaw β θ M hM true c x v).1 < 1 := by
  by_cases hxle : x ≤ 1 - β
  · have hr : pushFaceBoxRaw β θ M hM true c x v = (x, v) := if_pos hxle
    rw [hr]; linarith
  · push Not at hxle
    have hx'_le : (pushFaceBoxRaw β θ M hM true c x v).1 ≤ 1 :=
      (pushFaceBoxRaw_prop hβ0 hβ1 hθ0 hθ1 M hM true hc hx hv).1.2
    refine lt_of_le_of_ne hx'_le fun heq => ?_
    have hr : (pushFaceBoxRaw β θ M hM true c x v).1 =
        1 - β + β * (pushCapRaw θ true ((x - (1 - β)) / β, boxGauge M hM c v)).1 := by
      dsimp [pushFaceBoxRaw]; rw [if_neg (not_le.mpr hxle)]
    rw [hr] at heq
    have hq1 : (pushCapRaw θ true ((x - (1 - β)) / β, boxGauge M hM c v)).1 = 1 := by
      have : β * ((pushCapRaw θ true ((x - (1 - β)) / β, boxGauge M hM c v)).1 - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with hβz | hqz
      · exact (hβ0.ne' hβz).elim
      · linarith
    have hs_mem : (x - (1 - β)) / β ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) hβ0.le, (div_le_one hβ0).mpr (by linarith [hx.2])⟩
    have hμ_mem : boxGauge M hM c v ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨boxGauge_nonneg M hM hc, boxGauge_le_one M hM hc hv⟩
    have hs1 := ((pushCapRaw_fst_eq_one_iff hθ0 hθ1 hs_mem hμ_mem).mp hq1).1
    have hlt1 : (x - (1 - β)) / β < 1 := (div_lt_one hβ0).mpr (by linarith)
    linarith

end PLAndRadialHomeos

section ZSetIntoPseudoInterior

private lemma exists_pow_half_lt {c : ℝ} (hc : 0 < c) :
    ∃ N : ℕ, 4 * (1 / 2 : ℝ) ^ N < c := by
  have ht : Filter.Tendsto (fun n : ℕ => (4 : ℝ) * (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 4
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht c hc
  refine ⟨N, ?_⟩
  have h1 := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
  exact h1

private lemma qDist_le_sum_of_eq_ge {x y : HilbertCube} {N : ℕ}
    (heq : ∀ n ≥ N, x.val n = y.val n) :
    dist x y ≤ ∑ n ∈ Finset.range N, (2 : ℝ) ^ (-(n : ℤ)) * |x.val n - y.val n| := by
  change qDist x y ≤ _
  unfold qDist
  rw [← (qDist_summable x y).sum_add_tsum_nat_add N]
  have htail : (∑' k : ℕ, (2 : ℝ) ^ (-((k + N : ℕ) : ℤ)) * |x.val (k + N) - y.val (k + N)|) = 0 := by
    convert tsum_zero with k
    rw [heq (k + N) (by omega), sub_self, abs_zero, mul_zero]
  rw [htail, add_zero]

private lemma sum_zpow_neg_le_two (N : ℕ) :
    (∑ n ∈ Finset.range N, (2 : ℝ) ^ (-(n : ℤ))) ≤ 2 := by
  have hsum : ∀ n ∈ Finset.range N, (2 : ℝ) ^ (-(n : ℤ)) = (1 / 2 : ℝ) ^ n := fun n _ => by
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  rw [Finset.sum_congr rfl hsum]
  exact (summable_geometric_two.sum_le_tsum (Finset.range N) (fun _ _ => by positivity)).trans
    (le_of_eq tsum_geometric_two)

private def projFinQ (M : ℕ) (q : HilbertCube) : Fin M → ℝ := fun j => q.val j.1

private lemma continuous_projFinQ (M : ℕ) : Continuous (projFinQ M) :=
  continuous_pi fun j => continuous_hilbertCube_coord j.1

private def embedFinQ (M : ℕ) (v : Fin M → Set.Icc (-1 : ℝ) 1) : HilbertCube :=
  ⟨fun n => if h : n < M then (v ⟨n, h⟩).1 else 0, fun n => by
    split_ifs with h
    · exact abs_le.mpr (v ⟨n, h⟩).2
    · norm_num⟩

private lemma continuous_embedFinQ (M : ℕ) : Continuous (embedFinQ M) := by
  rw [hilbertCube_continuous_iff]
  intro n
  dsimp [embedFinQ]
  split_ifs with h
  · exact continuous_subtype_val.comp (continuous_apply (⟨n, h⟩ : Fin M))
  · exact continuous_const

private def block2Q (M : ℕ) (q : HilbertCube) : Fin M → Set.Icc (-1 : ℝ) 1 :=
  fun j => ⟨q.val (M + j.1), abs_le.mp (q.bound (M + j.1))⟩

private lemma continuous_block2Q (M : ℕ) : Continuous (block2Q M) :=
  continuous_pi fun j => Continuous.subtype_mk (continuous_hilbertCube_coord (M + j.1)) _

private def phi1BlockHomeo (M : ℕ) {α : ℝ} (_hα0 : 0 < α) (hα1 : α < 1 / 4)
    (g₁ : (Fin M → Set.Icc (-1 : ℝ) 1) → Fin M → ℝ) (hg₁_cont : Continuous g₁)
    (hg₁_bd : ∀ v j, |g₁ v j| < 1) : HilbertCube ≃ₜ HilbertCube :=
  have hscaled_bd : ∀ (q : HilbertCube) (j : Fin M), |(1 - α) * q.val (M + j.1)| < 1 := fun q j => by
    rw [abs_mul, abs_of_pos (by linarith)]
    have hqb := q.bound (M + j.1)
    nlinarith
  let fwdFn : HilbertCube → HilbertCube := fun q => ⟨fun n =>
    if h : n < M then thetaFun ((1 - α) * q.val (M + n)) (g₁ (block2Q M q) ⟨n, h⟩) (q.val n)
    else q.val n, fun n => by
      split_ifs with h
      · exact abs_le.mpr (thetaFun_mem_Icc (hscaled_bd q ⟨n, h⟩) (hg₁_bd (block2Q M q) ⟨n, h⟩)
          (Set.mem_Icc.mpr (abs_le.mp (q.bound n))))
      · exact q.bound n⟩
  let invFn : HilbertCube → HilbertCube := fun q => ⟨fun n =>
    if h : n < M then thetaFun (g₁ (block2Q M q) ⟨n, h⟩) ((1 - α) * q.val (M + n)) (q.val n)
    else q.val n, fun n => by
      split_ifs with h
      · exact abs_le.mpr (thetaFun_mem_Icc (hg₁_bd (block2Q M q) ⟨n, h⟩) (hscaled_bd q ⟨n, h⟩)
          (Set.mem_Icc.mpr (abs_le.mp (q.bound n))))
      · exact q.bound n⟩
  have hfwd_ge : ∀ q n, M ≤ n → (fwdFn q).val n = q.val n := fun q n hn => by
    dsimp [fwdFn]; exact dif_neg (not_lt.mpr hn)
  have hinv_ge : ∀ q n, M ≤ n → (invFn q).val n = q.val n := fun q n hn => by
    dsimp [invFn]; exact dif_neg (not_lt.mpr hn)
  have hfwd_b2 : ∀ q, block2Q M (fwdFn q) = block2Q M q := fun q => by
    ext j; exact hfwd_ge q (M + j.1) (by omega)
  have hinv_b2 : ∀ q, block2Q M (invFn q) = block2Q M q := fun q => by
    ext j; exact hinv_ge q (M + j.1) (by omega)
  { toFun := fwdFn
    invFun := invFn
    left_inv := fun q => by
      apply HilbertCube.ext; intro n
      by_cases h : n < M
      · have h1 : (invFn (fwdFn q)).val n =
            thetaFun (g₁ (block2Q M (fwdFn q)) ⟨n, h⟩) ((1 - α) * (fwdFn q).val (M + n)) ((fwdFn q).val n) :=
          dif_pos h
        have h2 : (fwdFn q).val n =
            thetaFun ((1 - α) * q.val (M + n)) (g₁ (block2Q M q) ⟨n, h⟩) (q.val n) :=
          dif_pos h
        rw [h1, hfwd_b2 q, hfwd_ge q (M + n) (by omega), h2]
        exact thetaFun_left_inv (hscaled_bd q ⟨n, h⟩) (hg₁_bd (block2Q M q) ⟨n, h⟩)
      · rw [hinv_ge _ n (not_lt.mp h), hfwd_ge q n (not_lt.mp h)]
    right_inv := fun q => by
      apply HilbertCube.ext; intro n
      by_cases h : n < M
      · have h1 : (fwdFn (invFn q)).val n =
            thetaFun ((1 - α) * (invFn q).val (M + n)) (g₁ (block2Q M (invFn q)) ⟨n, h⟩) ((invFn q).val n) :=
          dif_pos h
        have h2 : (invFn q).val n =
            thetaFun (g₁ (block2Q M q) ⟨n, h⟩) ((1 - α) * q.val (M + n)) (q.val n) :=
          dif_pos h
        rw [h1, hinv_b2 q, hinv_ge q (M + n) (by omega), h2]
        exact thetaFun_left_inv (hg₁_bd (block2Q M q) ⟨n, h⟩) (hscaled_bd q ⟨n, h⟩)
      · rw [hfwd_ge _ n (not_lt.mp h), hinv_ge q n (not_lt.mp h)]
    continuous_toFun := by
      rw [hilbertCube_continuous_iff]
      intro n
      dsimp [fwdFn]
      split_ifs with h
      · exact (continuous_thetaFun
          (continuous_const.mul (continuous_hilbertCube_coord (M + n)))
          ((continuous_apply ⟨n, h⟩).comp (hg₁_cont.comp (continuous_block2Q M)))
          (fun q => hscaled_bd q ⟨n, h⟩)).comp
          (continuous_id.prodMk (continuous_hilbertCube_coord n))
      · exact continuous_hilbertCube_coord n
    continuous_invFun := by
      rw [hilbertCube_continuous_iff]
      intro n
      dsimp [invFn]
      split_ifs with h
      · exact (continuous_thetaFun
          ((continuous_apply ⟨n, h⟩).comp (hg₁_cont.comp (continuous_block2Q M)))
          (continuous_const.mul (continuous_hilbertCube_coord (M + n)))
          (fun q => hg₁_bd (block2Q M q) ⟨n, h⟩)).comp
          (continuous_id.prodMk (continuous_hilbertCube_coord n))
      · exact continuous_hilbertCube_coord n }

private def chiBlockHomeo (M : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 4) :
    HilbertCube ≃ₜ HilbertCube :=
  let χ := chiHomeo α hα0 hα1
  let fwdFn : HilbertCube → HilbertCube := fun q => ⟨fun n =>
    if h1 : n < M then (χ (⟨q.val n, Set.mem_Icc.mpr (abs_le.mp (q.bound n))⟩,
      ⟨q.val (M + n), Set.mem_Icc.mpr (abs_le.mp (q.bound (M + n)))⟩)).1.1
    else if h2 : n < 2 * M then (χ (⟨q.val (n - M), Set.mem_Icc.mpr (abs_le.mp (q.bound (n - M)))⟩,
      ⟨q.val n, Set.mem_Icc.mpr (abs_le.mp (q.bound n))⟩)).2.1
    else q.val n, fun n => by
      split_ifs with h1 h2
      · exact abs_le.mpr (χ _).1.2
      · exact abs_le.mpr (χ _).2.2
      · exact q.bound n⟩
  let invFn : HilbertCube → HilbertCube := fun q => ⟨fun n =>
    if h1 : n < M then (χ.symm (⟨q.val n, Set.mem_Icc.mpr (abs_le.mp (q.bound n))⟩,
      ⟨q.val (M + n), Set.mem_Icc.mpr (abs_le.mp (q.bound (M + n)))⟩)).1.1
    else if h2 : n < 2 * M then (χ.symm (⟨q.val (n - M), Set.mem_Icc.mpr (abs_le.mp (q.bound (n - M)))⟩,
      ⟨q.val n, Set.mem_Icc.mpr (abs_le.mp (q.bound n))⟩)).2.1
    else q.val n, fun n => by
      split_ifs with h1 h2
      · exact abs_le.mpr (χ.symm _).1.2
      · exact abs_le.mpr (χ.symm _).2.2
      · exact q.bound n⟩
  have hfwd_lt : ∀ q n, n < M → (fwdFn q).val n =
      (χ (⟨q.val n, Set.mem_Icc.mpr (abs_le.mp (q.bound n))⟩,
        ⟨q.val (M + n), Set.mem_Icc.mpr (abs_le.mp (q.bound (M + n)))⟩)).1.1 := fun q n h1 => by
    dsimp [fwdFn]; exact if_pos h1
  have hfwd_mid : ∀ q n, M ≤ n → n < 2 * M → (fwdFn q).val n =
      (χ (⟨q.val (n - M), Set.mem_Icc.mpr (abs_le.mp (q.bound (n - M)))⟩,
        ⟨q.val n, Set.mem_Icc.mpr (abs_le.mp (q.bound n))⟩)).2.1 := fun q n h1 h2 => by
    dsimp [fwdFn]; rw [if_neg (not_lt.mpr h1), if_pos h2]
  have hfwd_ge : ∀ q n, 2 * M ≤ n → (fwdFn q).val n = q.val n := fun q n h2 => by
    dsimp [fwdFn]; rw [if_neg (by omega), if_neg (not_lt.mpr h2)]
  have hinv_lt : ∀ q n, n < M → (invFn q).val n =
      (χ.symm (⟨q.val n, Set.mem_Icc.mpr (abs_le.mp (q.bound n))⟩,
        ⟨q.val (M + n), Set.mem_Icc.mpr (abs_le.mp (q.bound (M + n)))⟩)).1.1 := fun q n h1 => by
    dsimp [invFn]; exact if_pos h1
  have hinv_mid : ∀ q n, M ≤ n → n < 2 * M → (invFn q).val n =
      (χ.symm (⟨q.val (n - M), Set.mem_Icc.mpr (abs_le.mp (q.bound (n - M)))⟩,
        ⟨q.val n, Set.mem_Icc.mpr (abs_le.mp (q.bound n))⟩)).2.1 := fun q n h1 h2 => by
    dsimp [invFn]; rw [if_neg (not_lt.mpr h1), if_pos h2]
  have hinv_ge : ∀ q n, 2 * M ≤ n → (invFn q).val n = q.val n := fun q n h2 => by
    dsimp [invFn]; rw [if_neg (by omega), if_neg (not_lt.mpr h2)]
  { toFun := fwdFn
    invFun := invFn
    left_inv := fun q => by
      apply HilbertCube.ext; intro n
      by_cases h1 : n < M
      · have hsub : M + n - M = n := by omega
        have hpair : (⟨(fwdFn q).val n, Set.mem_Icc.mpr (abs_le.mp ((fwdFn q).bound n))⟩,
            ⟨(fwdFn q).val (M + n), Set.mem_Icc.mpr (abs_le.mp ((fwdFn q).bound (M + n)))⟩) =
            χ (⟨q.val n, Set.mem_Icc.mpr (abs_le.mp (q.bound n))⟩,
              ⟨q.val (M + n), Set.mem_Icc.mpr (abs_le.mp (q.bound (M + n)))⟩) := by
          ext
          · change (fwdFn q).val n = _; rw [hfwd_lt q n h1]
          · change (fwdFn q).val (M + n) = _; rw [hfwd_mid q (M + n) (by omega) (by omega)]; simp only [hsub]
        rw [hinv_lt _ n h1, hpair, χ.symm_apply_apply]
      · by_cases h2 : n < 2 * M
        · have hadd : M + (n - M) = n := by omega
          have hpair : (⟨(fwdFn q).val (n - M), Set.mem_Icc.mpr (abs_le.mp ((fwdFn q).bound (n - M)))⟩,
              ⟨(fwdFn q).val n, Set.mem_Icc.mpr (abs_le.mp ((fwdFn q).bound n))⟩) =
              χ (⟨q.val (n - M), Set.mem_Icc.mpr (abs_le.mp (q.bound (n - M)))⟩,
                ⟨q.val n, Set.mem_Icc.mpr (abs_le.mp (q.bound n))⟩) := by
            ext
            · change (fwdFn q).val (n - M) = _; rw [hfwd_lt q (n - M) (by omega)]; simp only [hadd]
            · change (fwdFn q).val n = _; rw [hfwd_mid q n (not_lt.mp h1) h2]
          rw [hinv_mid _ n (not_lt.mp h1) h2, hpair, χ.symm_apply_apply]
        · rw [hinv_ge _ n (not_lt.mp h2), hfwd_ge q n (not_lt.mp h2)]
    right_inv := fun q => by
      apply HilbertCube.ext; intro n
      by_cases h1 : n < M
      · have hsub : M + n - M = n := by omega
        have hpair : (⟨(invFn q).val n, Set.mem_Icc.mpr (abs_le.mp ((invFn q).bound n))⟩,
            ⟨(invFn q).val (M + n), Set.mem_Icc.mpr (abs_le.mp ((invFn q).bound (M + n)))⟩) =
            χ.symm (⟨q.val n, Set.mem_Icc.mpr (abs_le.mp (q.bound n))⟩,
              ⟨q.val (M + n), Set.mem_Icc.mpr (abs_le.mp (q.bound (M + n)))⟩) := by
          ext
          · change (invFn q).val n = _; rw [hinv_lt q n h1]
          · change (invFn q).val (M + n) = _; rw [hinv_mid q (M + n) (by omega) (by omega)]; simp only [hsub]
        rw [hfwd_lt _ n h1, hpair, χ.apply_symm_apply]
      · by_cases h2 : n < 2 * M
        · have hadd : M + (n - M) = n := by omega
          have hpair : (⟨(invFn q).val (n - M), Set.mem_Icc.mpr (abs_le.mp ((invFn q).bound (n - M)))⟩,
              ⟨(invFn q).val n, Set.mem_Icc.mpr (abs_le.mp ((invFn q).bound n))⟩) =
              χ.symm (⟨q.val (n - M), Set.mem_Icc.mpr (abs_le.mp (q.bound (n - M)))⟩,
                ⟨q.val n, Set.mem_Icc.mpr (abs_le.mp (q.bound n))⟩) := by
            ext
            · change (invFn q).val (n - M) = _; rw [hinv_lt q (n - M) (by omega)]; simp only [hadd]
            · change (invFn q).val n = _; rw [hinv_mid q n (not_lt.mp h1) h2]
          rw [hfwd_mid _ n (not_lt.mp h1) h2, hpair, χ.apply_symm_apply]
        · rw [hfwd_ge _ n (not_lt.mp h2), hinv_ge q n (not_lt.mp h2)]
    continuous_toFun := by
      rw [hilbertCube_continuous_iff]
      intro n
      dsimp [fwdFn]
      split_ifs with h1 h2
      · exact continuous_subtype_val.comp (continuous_fst.comp (χ.continuous.comp
          ((Continuous.subtype_mk (continuous_hilbertCube_coord n) _).prodMk
            (Continuous.subtype_mk (continuous_hilbertCube_coord (M + n)) _))))
      · exact continuous_subtype_val.comp (continuous_snd.comp (χ.continuous.comp
          ((Continuous.subtype_mk (continuous_hilbertCube_coord (n - M)) _).prodMk
            (Continuous.subtype_mk (continuous_hilbertCube_coord n) _))))
      · exact continuous_hilbertCube_coord n
    continuous_invFun := by
      rw [hilbertCube_continuous_iff]
      intro n
      dsimp [invFn]
      split_ifs with h1 h2
      · exact continuous_subtype_val.comp (continuous_fst.comp (χ.symm.continuous.comp
          ((Continuous.subtype_mk (continuous_hilbertCube_coord n) _).prodMk
            (Continuous.subtype_mk (continuous_hilbertCube_coord (M + n)) _))))
      · exact continuous_subtype_val.comp (continuous_snd.comp (χ.symm.continuous.comp
          ((Continuous.subtype_mk (continuous_hilbertCube_coord (n - M)) _).prodMk
            (Continuous.subtype_mk (continuous_hilbertCube_coord n) _))))
      · exact continuous_hilbertCube_coord n }

private def pushFaceQHomeo (M k : ℕ) (hM_gt : k < M) {β ε₁ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 4) (hε₁0 : 0 < ε₁) (hε₁1 : ε₁ < 1 / 2) :
    HilbertCube ≃ₜ HilbertCube :=
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le k) hM_gt
  have hθ0 : 0 < ε₁ / 8 := by linarith
  have hθ1 : ε₁ / 8 < 1 := by linarith
  let u_face : HilbertCube → Fin M → ℝ := fun q j => if j.1 = k then 1 else q.val j.1
  let c_face : HilbertCube → Fin M → ℝ := fun q => (1 - ε₁ / 2) • u_face q
  have hc_cont : Continuous c_face := continuous_pi fun j => by
    change Continuous (fun q : HilbertCube => (1 - ε₁ / 2) * (if j.1 = k then 1 else q.val j.1))
    by_cases hjk : j.1 = k
    · simp only [if_pos hjk]; exact continuous_const
    · simp only [if_neg hjk]; exact continuous_const.mul (continuous_hilbertCube_coord j.1)
  have hc_bd : ∀ q j, |c_face q j| < 1 := fun q j => by
    change |(1 - ε₁ / 2) * u_face q j| < 1
    rw [abs_mul, abs_of_pos (by linarith)]
    have hub : |u_face q j| ≤ 1 := by
      dsimp [u_face]; split_ifs
      · norm_num
      · exact q.bound j.1
    nlinarith
  let rawP : Bool → HilbertCube → ℝ × (Fin M → ℝ) := fun fwd q =>
    pushFaceBoxRaw β (ε₁ / 8) M hM fwd (c_face q) (q.val k) (fun j => q.val (M + j.1))
  have hrawP_cont : ∀ fwd : Bool, Continuous (rawP fwd) := fun fwd =>
    (continuous_pushFaceBoxRaw hβ0 hβ1 hθ0 hθ1 M hM fwd hc_cont hc_bd).comp
      (continuous_id.prodMk ((Continuous.subtype_mk (continuous_hilbertCube_coord k)
        (fun q => abs_le.mp (q.bound k))).prodMk (continuous_block2Q M)))
  have hrawP_prop : ∀ fwd q,
      (rawP fwd q).1 ∈ Set.Icc (-1 : ℝ) 1 ∧ (∀ j, (rawP fwd q).2 j ∈ Set.Icc (-1 : ℝ) 1) ∧
      |(rawP fwd q).1 - q.val k| ≤ β ∧
      pushFaceBoxRaw β (ε₁ / 8) M hM (!fwd) (c_face q) (rawP fwd q).1 (rawP fwd q).2 =
        (q.val k, fun j => q.val (M + j.1)) := fun fwd q =>
    pushFaceBoxRaw_prop hβ0 hβ1 hθ0 hθ1 M hM fwd (hc_bd q) (abs_le.mp (q.bound k))
      (fun j => abs_le.mp (q.bound (M + j.1)))
  let liftP : Bool → HilbertCube → HilbertCube := fun fwd q =>
    ⟨fun n => if n = k then (rawP fwd q).1
      else if h2 : M ≤ n ∧ n < 2 * M then (rawP fwd q).2 ⟨n - M, by omega⟩
      else q.val n, fun n => by
        split_ifs with h1 h2
        · exact abs_le.mpr (hrawP_prop fwd q).1
        · exact abs_le.mpr ((hrawP_prop fwd q).2.1 _)
        · exact q.bound n⟩
  have hliftP_c : ∀ fwd q, c_face (liftP fwd q) = c_face q := fun fwd q => by
    ext j
    change (1 - ε₁ / 2) * (if j.1 = k then 1 else (liftP fwd q).val j.1) =
      (1 - ε₁ / 2) * (if j.1 = k then 1 else q.val j.1)
    by_cases hjk : j.1 = k
    · simp only [if_pos hjk]
    · simp only [if_neg hjk]
      have hval : (liftP fwd q).val j.1 = q.val j.1 := by
        dsimp [liftP]; rw [if_neg hjk, dif_neg (by omega)]
      rw [hval]
  have hliftP_inv : ∀ fwd q, liftP (!fwd) (liftP fwd q) = q := fun fwd q => by
    have hq_k : (liftP fwd q).val k = (rawP fwd q).1 := by dsimp [liftP]; rw [if_pos rfl]
    have hq_v : (fun j : Fin M => (liftP fwd q).val (M + j.1)) = (rawP fwd q).2 := by
      ext j; dsimp [liftP]
      rw [if_neg (by omega : M + j.1 ≠ k), dif_pos (by omega : M ≤ M + j.1 ∧ M + j.1 < 2 * M)]
      have hsub : M + j.1 - M = j.1 := by omega
      simp [hsub]
    have hback : rawP (!fwd) (liftP fwd q) = (q.val k, fun j => q.val (M + j.1)) := by
      dsimp [rawP]; rw [hliftP_c, hq_k, hq_v]; exact (hrawP_prop fwd q).2.2.2
    apply HilbertCube.ext; intro n
    dsimp [liftP]
    by_cases h1 : n = k
    · subst h1; rw [if_pos rfl, hback]
    · rw [if_neg h1]
      by_cases h2 : M ≤ n ∧ n < 2 * M
      · rw [dif_pos h2, hback]
        change q.val (M + (n - M)) = q.val n
        congr 1; omega
      · rw [dif_neg h2, if_neg h1, dif_neg h2]
  have hliftP_cont : ∀ fwd, Continuous (liftP fwd) := fun fwd => by
    rw [hilbertCube_continuous_iff]
    intro n
    dsimp [liftP]
    split_ifs with h1 h2
    · exact continuous_fst.comp (hrawP_cont fwd)
    · exact (continuous_apply ⟨n - M, by omega⟩).comp (continuous_snd.comp (hrawP_cont fwd))
    · exact continuous_hilbertCube_coord n
  { toFun := liftP true
    invFun := liftP false
    left_inv := hliftP_inv true
    right_inv := hliftP_inv false
    continuous_toFun := hliftP_cont true
    continuous_invFun := hliftP_cont false }

lemma Zset_push_off_pos_face {A : Set HilbertCube} (hA : IsCompactZSet A) (k : ℕ)
    {η : ℝ} (hη : 0 < η) :
    ∃ h : HilbertCube ≃ₜ HilbertCube,
      (∀ q : HilbertCube, dist (h q) q < η) ∧
      (∀ a ∈ A, (h a).val k < 1) := by
  by_cases hAempty : A = ∅
  · subst hAempty
    exact ⟨Homeomorph.refl _, fun q => by simpa using hη, fun _ ha => ha.elim⟩
  have hAne : A.Nonempty := Set.nonempty_iff_ne_empty.mpr hAempty
  obtain ⟨f, hf_cont, hf_dist, hf_disj⟩ := hA.2 (η / 8) (by linarith)
  have hγ_ex : ∃ γ > 0, ∀ q : HilbertCube, ∀ a ∈ A, γ ≤ dist (f q) a := by
    have hK : IsCompact ((Set.univ : Set HilbertCube) ×ˢ A) := isCompact_univ.prod hA.1
    have hKne : ((Set.univ : Set HilbertCube) ×ˢ A).Nonempty :=
      ⟨(qZero, hAne.some), Set.mem_univ _, hAne.some_mem⟩
    have hcont : Continuous (fun p : HilbertCube × HilbertCube => dist (f p.1) p.2) :=
      (hf_cont.comp continuous_fst).dist continuous_snd
    obtain ⟨p₀, hp₀, hmin⟩ := hK.exists_isMinOn hKne hcont.continuousOn
    have hne : f p₀.1 ≠ p₀.2 := fun heq =>
      Set.disjoint_left.mp hf_disj ⟨p₀.1, heq⟩ hp₀.2
    refine ⟨dist (f p₀.1) p₀.2, dist_pos.mpr hne, fun q a ha => ?_⟩
    exact hmin (show (q, a) ∈ (Set.univ : Set HilbertCube) ×ˢ A from ⟨Set.mem_univ _, ha⟩)
  obtain ⟨γ, hγ0, hγ⟩ := hγ_ex
  obtain ⟨M, hM_gt, hM_tail⟩ : ∃ M : ℕ, k < M ∧ 4 * (1 / 2 : ℝ) ^ M < min (η / 16) (γ / 4) := by
    obtain ⟨M₀, hM₀⟩ := exists_pow_half_lt (lt_min (show 0 < η / 16 by linarith) (show 0 < γ / 4 by linarith))
    refine ⟨max M₀ (k + 1), lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_right _ _), ?_⟩
    have hpow : (1 / 2 : ℝ) ^ (max M₀ (k + 1)) ≤ (1 / 2 : ℝ) ^ M₀ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left _ _)
    linarith
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le k) hM_gt
  have hM_tail_η : 4 * (1 / 2 : ℝ) ^ M < η / 16 := lt_of_lt_of_le hM_tail (min_le_left _ _)
  have hM_tail_γ : 4 * (1 / 2 : ℝ) ^ M < γ / 4 := lt_of_lt_of_le hM_tail (min_le_right _ _)
  let g : (Fin M → Set.Icc (-1 : ℝ) 1) → Fin M → ℝ := fun v => projFinQ M (f (embedFinQ M v))
  have hg_cont : Continuous g := (continuous_projFinQ M).comp (hf_cont.comp (continuous_embedFinQ M))
  have hg_ne : ∀ v, ∀ a ∈ A, g v ≠ projFinQ M a := by
    intro v a ha heq
    have h1 : dist (f (embedFinQ M v)) a ≤ 4 * (1 / 2 : ℝ) ^ M := by
      have htail := qDist_tail_le (f (embedFinQ M v)) a M
      have hzero : (∑ n ∈ Finset.range M, (2 : ℝ) ^ (-(n : ℤ)) *
          |(f (embedFinQ M v)).val n - a.val n|) = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        have hlt : n < M := Finset.mem_range.mp hn
        have hcoord : (f (embedFinQ M v)).val n = a.val n := congrFun heq ⟨n, hlt⟩
        rw [hcoord, sub_self, abs_zero, mul_zero]
      linarith
    have h2 := hγ (embedFinQ M v) a ha
    linarith
  have hρ_ex : ∃ ρ > 0, ∀ v, ∀ a ∈ A, ρ ≤ dist (g v) (projFinQ M a) := by
    have hK : IsCompact ((Set.univ : Set (Fin M → Set.Icc (-1 : ℝ) 1)) ×ˢ A) :=
      isCompact_univ.prod hA.1
    have hKne : ((Set.univ : Set (Fin M → Set.Icc (-1 : ℝ) 1)) ×ˢ A).Nonempty :=
      ⟨(fun _ => ⟨0, by norm_num⟩, hAne.some), Set.mem_univ _, hAne.some_mem⟩
    have hcont : Continuous (fun p : (Fin M → Set.Icc (-1 : ℝ) 1) × HilbertCube =>
        dist (g p.1) (projFinQ M p.2)) :=
      (hg_cont.comp continuous_fst).dist ((continuous_projFinQ M).comp continuous_snd)
    obtain ⟨p₀, hp₀, hmin⟩ := hK.exists_isMinOn hKne hcont.continuousOn
    refine ⟨dist (g p₀.1) (projFinQ M p₀.2), dist_pos.mpr (hg_ne p₀.1 p₀.2 hp₀.2), fun v a ha => ?_⟩
    exact hmin (show (v, a) ∈ (Set.univ : Set (Fin M → Set.Icc (-1 : ℝ) 1)) ×ˢ A from ⟨Set.mem_univ _, ha⟩)
  obtain ⟨ρ, hρ0, hρ⟩ := hρ_ex
  set α := min (1 / 8 : ℝ) (min (η / 64) (ρ / 2))
  have hα0 : 0 < α := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
  have hα1 : α < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hα_η : α ≤ η / 64 := (min_le_right _ _).trans (min_le_left _ _)
  have hα_ρ : α ≤ ρ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let g₁ : (Fin M → Set.Icc (-1 : ℝ) 1) → Fin M → ℝ := fun v j => (1 - α) * g v j
  have hg₁_cont : Continuous g₁ := continuous_pi fun j =>
    continuous_const.mul ((continuous_apply j).comp hg_cont)
  have hg₁_bd : ∀ v j, |g₁ v j| < 1 := fun v j => by
    change |(1 - α) * (f (embedFinQ M v)).val j.1| < 1
    rw [abs_mul, abs_of_pos (by linarith)]
    have hfb : |(f (embedFinQ M v)).val j.1| ≤ 1 := (f (embedFinQ M v)).bound j.1
    nlinarith
  have hg₁_ne : ∀ v, ∀ a ∈ A, g₁ v ≠ projFinQ M a := by
    intro v a ha heq
    have hdg : dist (g₁ v) (g v) ≤ α := by
      rw [dist_pi_le_iff hα0.le]
      intro j
      change |(1 - α) * g v j - g v j| ≤ α
      rw [show (1 - α) * g v j - g v j = -(α * g v j) by ring, abs_neg, abs_mul, abs_of_pos hα0]
      have hgb : |g v j| ≤ 1 := (f (embedFinQ M v)).bound j.1
      nlinarith
    rw [heq, dist_comm] at hdg
    linarith [hρ v a ha]
  have hscaled_bd : ∀ (q : HilbertCube) (j : Fin M), |(1 - α) * q.val (M + j.1)| < 1 := fun q j => by
    rw [abs_mul, abs_of_pos (by linarith)]
    have hqb := q.bound (M + j.1)
    nlinarith
  let Φ₁ : HilbertCube ≃ₜ HilbertCube := phi1BlockHomeo M hα0 hα1 g₁ hg₁_cont hg₁_bd
  have hΦ₁_symm_dist : ∀ q : HilbertCube, dist (Φ₁.symm q) q < η / 8 := by
    intro q
    have hle := qDist_le_sum_of_eq_ge (x := Φ₁.symm q) (y := q) (N := M) fun n hn => by
      change (if h : n < M then _ else q.val n) = q.val n
      rw [dif_neg (not_lt.mpr hn)]
    have hsum_le : (∑ n ∈ Finset.range M, (2 : ℝ) ^ (-(n : ℤ)) * |(Φ₁.symm q).val n - q.val n|) ≤
        dist (f (embedFinQ M (block2Q M q))) (embedFinQ M (block2Q M q)) := by
      calc (∑ n ∈ Finset.range M, (2 : ℝ) ^ (-(n : ℤ)) * |(Φ₁.symm q).val n - q.val n|)
          ≤ ∑ n ∈ Finset.range M, (2 : ℝ) ^ (-(n : ℤ)) *
              |(f (embedFinQ M (block2Q M q))).val n - (embedFinQ M (block2Q M q)).val n| := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hlt : n < M := Finset.mem_range.mp hn
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hval : (Φ₁.symm q).val n =
                thetaFun (g₁ (block2Q M q) ⟨n, hlt⟩) ((1 - α) * q.val (M + n)) (q.val n) := by
              change (if h : n < M then _ else _) = _; exact dif_pos hlt
            rw [hval]
            have hth := abs_thetaFun_sub_le (b := (1 - α) * q.val (M + n))
              (hg₁_bd (block2Q M q) ⟨n, hlt⟩)
              (Set.mem_Icc.mpr (abs_le.mp (q.bound n)))
            have hemb : (embedFinQ M (block2Q M q)).val n = q.val (M + n) := by
              dsimp [embedFinQ, block2Q]; exact dif_pos hlt
            rw [hemb]
            have hdiff : |(1 - α) * q.val (M + n) - g₁ (block2Q M q) ⟨n, hlt⟩| =
                (1 - α) * |(f (embedFinQ M (block2Q M q))).val n - q.val (M + n)| := by
              change |(1 - α) * q.val (M + n) - (1 - α) * (f (embedFinQ M (block2Q M q))).val n| = _
              rw [show (1 - α) * q.val (M + n) - (1 - α) * (f (embedFinQ M (block2Q M q))).val n =
                -(1 - α) * ((f (embedFinQ M (block2Q M q))).val n - q.val (M + n)) by ring,
                abs_mul, abs_neg, abs_of_pos (by linarith)]
            calc |thetaFun (g₁ (block2Q M q) ⟨n, hlt⟩) ((1 - α) * q.val (M + n)) (q.val n) - q.val n|
                ≤ |(1 - α) * q.val (M + n) - g₁ (block2Q M q) ⟨n, hlt⟩| := hth
              _ = (1 - α) * |(f (embedFinQ M (block2Q M q))).val n - q.val (M + n)| := hdiff
              _ ≤ 1 * |(f (embedFinQ M (block2Q M q))).val n - q.val (M + n)| :=
                  mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
              _ = |(f (embedFinQ M (block2Q M q))).val n - q.val (M + n)| := one_mul _
        _ ≤ qDist (f (embedFinQ M (block2Q M q))) (embedFinQ M (block2Q M q)) :=
            (qDist_summable _ _).sum_le_tsum (Finset.range M)
              (fun n _ => qDist_term_nonneg _ _ n)
    exact (hle.trans hsum_le).trans_lt (hf_dist (embedFinQ M (block2Q M q)))
  have hΦ₁_avoid : ∀ a ∈ A, ∃ j : Fin M, (Φ₁.symm a).val j.1 ≠ (1 - α) * (Φ₁.symm a).val (M + j.1) := by
    intro a ha
    by_contra h
    push Not at h
    have heq : g₁ (block2Q M (Φ₁.symm a)) = projFinQ M a := by
      ext j
      have h1 : a.val j.1 = (Φ₁ (Φ₁.symm a)).val j.1 := by rw [Φ₁.apply_symm_apply]
      have h2 : (Φ₁ (Φ₁.symm a)).val j.1 =
          thetaFun ((1 - α) * (Φ₁.symm a).val (M + j.1)) (g₁ (block2Q M (Φ₁.symm a)) j)
            ((Φ₁.symm a).val j.1) := by
        change (if hlt : j.1 < M then _ else _) = _; exact dif_pos j.2
      rw [h j, thetaFun_self _ _ (hscaled_bd (Φ₁.symm a) j)] at h2
      exact (h1.trans h2).symm
    exact hg₁_ne (block2Q M (Φ₁.symm a)) a ha heq
  let χ := chiHomeo α hα0 hα1
  let X_α : HilbertCube ≃ₜ HilbertCube := chiBlockHomeo M hα0 hα1
  have hX_dist : ∀ q : HilbertCube, dist (X_α q) q < η / 8 := by
    intro q
    have htail := qDist_tail_le (X_α q) q M
    have hsum_le : (∑ n ∈ Finset.range M, (2 : ℝ) ^ (-(n : ℤ)) * |(X_α q).val n - q.val n|) ≤ 4 * α := by
      calc (∑ n ∈ Finset.range M, (2 : ℝ) ^ (-(n : ℤ)) * |(X_α q).val n - q.val n|)
          ≤ ∑ n ∈ Finset.range M, (2 : ℝ) ^ (-(n : ℤ)) * (2 * α) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hlt : n < M := Finset.mem_range.mp hn
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hval : (X_α q).val n =
                (χ (⟨q.val n, Set.mem_Icc.mpr (abs_le.mp (q.bound n))⟩,
                  ⟨q.val (M + n), Set.mem_Icc.mpr (abs_le.mp (q.bound (M + n)))⟩)).1.1 := by
              change (if n < M then _ else _) = _; exact if_pos hlt
            rw [hval]
            exact (le_max_left _ _).trans (norm_chiHomeo_sub_le hα0 hα1 _)
        _ = (∑ n ∈ Finset.range M, (2 : ℝ) ^ (-(n : ℤ))) * (2 * α) := (Finset.sum_mul _ _ _).symm
        _ ≤ 2 * (2 * α) := mul_le_mul_of_nonneg_right (sum_zpow_neg_le_two M) (by linarith)
        _ = 4 * α := by ring
    linarith
  let A₁ : Set HilbertCube := (X_α ∘ Φ₁.symm) '' A
  have hA₁_comp : IsCompact A₁ := hA.1.image (X_α.continuous.comp Φ₁.symm.continuous)
  have hA₁_ne : A₁.Nonempty := hAne.image _
  have hA₁_off_diag : ∀ q ∈ A₁, projFinQ M q ≠ fun j : Fin M => q.val (M + j.1) := by
    rintro q ⟨a, ha, rfl⟩ heq
    obtain ⟨j, hj⟩ := hΦ₁_avoid a ha
    have hpair : χ (⟨(Φ₁.symm a).val j.1, abs_le.mp ((Φ₁.symm a).bound j.1)⟩,
        ⟨(Φ₁.symm a).val (M + j.1), abs_le.mp ((Φ₁.symm a).bound (M + j.1))⟩) =
        (⟨(X_α (Φ₁.symm a)).val (M + j.1), abs_le.mp ((X_α (Φ₁.symm a)).bound (M + j.1))⟩,
         ⟨(X_α (Φ₁.symm a)).val (M + j.1), abs_le.mp ((X_α (Φ₁.symm a)).bound (M + j.1))⟩) := by
      have h1 : (X_α (Φ₁.symm a)).val j.1 =
          (χ (⟨(Φ₁.symm a).val j.1, Set.mem_Icc.mpr (abs_le.mp ((Φ₁.symm a).bound j.1))⟩,
            ⟨(Φ₁.symm a).val (M + j.1), Set.mem_Icc.mpr (abs_le.mp ((Φ₁.symm a).bound (M + j.1)))⟩)).1.1 := by
        change (if j.1 < M then _ else _) = _; exact if_pos j.2
      have h2 : (X_α (Φ₁.symm a)).val (M + j.1) =
          (χ (⟨(Φ₁.symm a).val j.1, Set.mem_Icc.mpr (abs_le.mp ((Φ₁.symm a).bound j.1))⟩,
            ⟨(Φ₁.symm a).val (M + j.1), Set.mem_Icc.mpr (abs_le.mp ((Φ₁.symm a).bound (M + j.1)))⟩)).2.1 := by
        change (if M + j.1 < M then _ else if M + j.1 < 2 * M then _ else _) = _
        rw [if_neg (by omega), if_pos (by omega)]
        have hsub : M + j.1 - M = j.1 := by omega
        dsimp [χ]; simp [hsub]
      have hdiag : (X_α (Φ₁.symm a)).val j.1 = (X_α (Φ₁.symm a)).val (M + j.1) := congrFun heq j
      ext
      · change (χ _).1.1 = (X_α (Φ₁.symm a)).val (M + j.1); rw [← h1, hdiag]
      · change (χ _).2.1 = (X_α (Φ₁.symm a)).val (M + j.1); rw [← h2]
    have hdiag_eq := chiHomeo_diag hα0 hα1
      ⟨(X_α (Φ₁.symm a)).val (M + j.1), abs_le.mp ((X_α (Φ₁.symm a)).bound (M + j.1))⟩
    have hinj := χ.injective (hpair.trans hdiag_eq.symm)
    have hfst : (Φ₁.symm a).val j.1 = (1 - α) * (X_α (Φ₁.symm a)).val (M + j.1) :=
      congrArg (fun p => p.1.1) hinj
    have hsnd : (Φ₁.symm a).val (M + j.1) = (X_α (Φ₁.symm a)).val (M + j.1) :=
      congrArg (fun p => p.2.1) hinj
    exact hj (by rw [hfst, hsnd])
  have hε₁_ex : ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ < 1 / 2 ∧
      ∀ q ∈ A₁, ∃ j : Fin M, ε₁ ≤ |q.val (M + j.1) - q.val j.1| := by
    have hcont : Continuous (fun q : HilbertCube =>
        dist (projFinQ M q) (fun j : Fin M => q.val (M + j.1))) :=
      (continuous_projFinQ M).dist (continuous_pi fun j => continuous_hilbertCube_coord (M + j.1))
    obtain ⟨q₀, hq₀, hmin⟩ := hA₁_comp.exists_isMinOn hA₁_ne hcont.continuousOn
    set d₀ := dist (projFinQ M q₀) (fun j : Fin M => q₀.val (M + j.1))
    have hd₀ : 0 < d₀ := dist_pos.mpr (hA₁_off_diag q₀ hq₀)
    refine ⟨min (1 / 4 : ℝ) (d₀ / 2), lt_min (by norm_num) (by linarith),
      lt_of_le_of_lt (min_le_left _ _) (by norm_num), fun q hq => ?_⟩
    have hdq : d₀ ≤ dist (projFinQ M q) (fun j : Fin M => q.val (M + j.1)) := hmin hq
    by_contra hnone
    push Not at hnone
    have hlt : dist (projFinQ M q) (fun j : Fin M => q.val (M + j.1)) ≤ min (1 / 4 : ℝ) (d₀ / 2) := by
      rw [dist_pi_le_iff (le_min (by norm_num) (by linarith))]
      intro j
      change |q.val j.1 - q.val (M + j.1)| ≤ _
      rw [abs_sub_comm]
      exact (hnone j).le
    linarith [min_le_right (1 / 4 : ℝ) (d₀ / 2)]
  obtain ⟨ε₁, hε₁0, hε₁1, hA₁_gap⟩ := hε₁_ex
  set β := min (1 / 4 : ℝ) (η / 16)
  have hβ0 : 0 < β := lt_min (by norm_num) (by linarith)
  have hβ1 : β ≤ 1 / 4 := min_le_left _ _
  have hβ_η : β ≤ η / 16 := min_le_right _ _
  set θ := ε₁ / 8
  have hθ0 : 0 < θ := by change 0 < ε₁ / 8; linarith
  have hθ1 : θ < 1 := by change ε₁ / 8 < 1; linarith
  let u_face : HilbertCube → Fin M → ℝ := fun q j => if j.1 = k then 1 else q.val j.1
  let c_face : HilbertCube → Fin M → ℝ := fun q => (1 - ε₁ / 2) • u_face q
  have hu_mem : ∀ q j, u_face q j ∈ Set.Icc (-1 : ℝ) 1 := fun q j => by
    dsimp [u_face]; split_ifs
    · norm_num
    · exact abs_le.mp (q.bound j.1)
  have hc_bd : ∀ q j, |c_face q j| < 1 := fun q j => by
    change |(1 - ε₁ / 2) * u_face q j| < 1
    rw [abs_mul, abs_of_pos (by linarith)]
    have hub : |u_face q j| ≤ 1 := abs_le.mpr (hu_mem q j)
    nlinarith
  let P : HilbertCube ≃ₜ HilbertCube := pushFaceQHomeo M k hM_gt hβ0 hβ1 hε₁0 hε₁1
  have hP_dist : ∀ q : HilbertCube, dist (P q) q < η / 8 := by
    intro q
    have htail := qDist_tail_le (P q) q M
    have hsum_le : (∑ n ∈ Finset.range M, (2 : ℝ) ^ (-(n : ℤ)) * |(P q).val n - q.val n|) ≤ β := by
      have hsingle : ∀ n ∈ Finset.range M, n ≠ k →
          (2 : ℝ) ^ (-(n : ℤ)) * |(P q).val n - q.val n| = 0 := fun n hn hnk => by
        have hlt : n < M := Finset.mem_range.mp hn
        have hval : (P q).val n = q.val n := by
          change (if n = k then _ else if h2 : M ≤ n ∧ n < 2 * M then _ else q.val n) = q.val n
          rw [if_neg hnk, dif_neg (by omega)]
        rw [hval, sub_self, abs_zero, mul_zero]
      rw [Finset.sum_eq_single k hsingle (fun hk => (hk (Finset.mem_range.mpr hM_gt)).elim)]
      have hkval : (P q).val k = (pushFaceBoxRaw β θ M hM true (c_face q) (q.val k) (fun j => q.val (M + j.1))).1 := by
        change (if k = k then _ else _) = _; exact if_pos rfl
      rw [hkval]
      have hzpow : (2 : ℝ) ^ (-(k : ℤ)) ≤ 1 := by
        rw [zpow_neg, zpow_natCast]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      have hdiff := (pushFaceBoxRaw_prop hβ0 hβ1 hθ0 hθ1 M hM true (hc_bd q) (abs_le.mp (q.bound k))
        (fun j => abs_le.mp (q.bound (M + j.1)))).2.2.1
      calc (2 : ℝ) ^ (-(k : ℤ)) * |(pushFaceBoxRaw β θ M hM true (c_face q) (q.val k) (fun j => q.val (M + j.1))).1 - q.val k|
          ≤ 1 * β := mul_le_mul hzpow hdiff (abs_nonneg _) zero_le_one
        _ = β := one_mul β
    linarith
  refine ⟨Φ₁.symm.trans (X_α.trans P), fun q => ?_, fun a ha => ?_⟩
  · change dist (P (X_α (Φ₁.symm q))) q < η
    linarith [dist_triangle (P (X_α (Φ₁.symm q))) (X_α (Φ₁.symm q)) q,
      dist_triangle (X_α (Φ₁.symm q)) (Φ₁.symm q) q,
      hP_dist (X_α (Φ₁.symm q)), hX_dist (Φ₁.symm q), hΦ₁_symm_dist q]
  · set q := X_α (Φ₁.symm a)
    have hqA₁ : q ∈ A₁ := ⟨a, ha, rfl⟩
    change (P q).val k < 1
    have hkval : (P q).val k = (pushFaceBoxRaw β θ M hM true (c_face q) (q.val k) (fun j => q.val (M + j.1))).1 := by
      change (if k = k then _ else _) = _; exact if_pos rfl
    rw [hkval]
    rcases lt_or_eq_of_le (abs_le.mp (q.bound k)).2 with hlt | heq
    · exact pushFaceBoxRaw_fst_lt_one_of_lt hβ0 hβ1 hθ0 hθ1 M hM (hc_bd q) (abs_le.mp (q.bound k))
        (fun j => abs_le.mp (q.bound (M + j.1))) hlt
    · have hu_eq : u_face q = projFinQ M q := by
        ext j; dsimp [u_face, projFinQ]; split_ifs with hjk
        · rw [hjk, heq]
        · rfl
      have hgap_u : ∃ j : Fin M, ε₁ ≤ |q.val (M + j.1) - u_face q j| := by
        rw [hu_eq]; exact hA₁_gap q hqA₁
      have hgt : θ < boxGauge M hM (c_face q) (fun j => q.val (M + j.1)) :=
        boxGauge_gt_of_norm_sub hM (hu_mem q) hε₁0 hε₁1 hgap_u
      exact pushFaceBoxRaw_fst_lt_one_of_gt hβ0 hβ1 hθ0 hθ1 M hM (hc_bd q) (abs_le.mp (q.bound k))
        (fun j => abs_le.mp (q.bound (M + j.1))) hgt

private def negCoordHomeo (k : ℕ) : HilbertCube ≃ₜ HilbertCube where
  toFun q := ⟨fun n => if n = k then -q.val n else q.val n, fun n => by
    split_ifs <;> [simpa using q.bound n; exact q.bound n]⟩
  invFun q := ⟨fun n => if n = k then -q.val n else q.val n, fun n => by
    split_ifs <;> [simpa using q.bound n; exact q.bound n]⟩
  left_inv q := by apply HilbertCube.ext; intro n; dsimp; split_ifs <;> simp
  right_inv q := by apply HilbertCube.ext; intro n; dsimp; split_ifs <;> simp
  continuous_toFun := by
    rw [hilbertCube_continuous_iff]; intro n; dsimp
    split_ifs
    · exact (continuous_hilbertCube_coord n).neg
    · exact continuous_hilbertCube_coord n
  continuous_invFun := by
    rw [hilbertCube_continuous_iff]; intro n; dsimp
    split_ifs
    · exact (continuous_hilbertCube_coord n).neg
    · exact continuous_hilbertCube_coord n

private lemma dist_negCoordHomeo (k : ℕ) (x y : HilbertCube) :
    dist (negCoordHomeo k x) (negCoordHomeo k y) = dist x y := by
  change qDist _ _ = qDist _ _
  unfold qDist
  congr 1; ext n
  dsimp [negCoordHomeo]
  split_ifs
  · rw [show -x.val n - -y.val n = -(x.val n - y.val n) by ring, abs_neg]
  · rfl

lemma Zset_push_off_neg_face {A : Set HilbertCube} (hA : IsCompactZSet A) (k : ℕ)
    {η : ℝ} (hη : 0 < η) :
    ∃ h : HilbertCube ≃ₜ HilbertCube,
      (∀ q : HilbertCube, dist (h q) q < η) ∧
      (∀ a ∈ A, -1 < (h a).val k) := by
  let s := negCoordHomeo k
  obtain ⟨h₀, hh₀_dist, hh₀_lt⟩ := Zset_push_off_pos_face (hA.image_homeomorph s) k hη
  refine ⟨s.trans (h₀.trans s), fun q => ?_, fun a ha => ?_⟩
  · change dist (s (h₀ (s q))) q < η
    have hss : s (s q) = q := s.left_inv q
    have h1 : dist (s (h₀ (s q))) (s (s q)) = dist (h₀ (s q)) (s q) := dist_negCoordHomeo k (h₀ (s q)) (s q)
    rw [hss] at h1
    rw [h1]; exact hh₀_dist (s q)
  · have hlt : (h₀ (s a)).val k < 1 := hh₀_lt (s a) ⟨a, ha, rfl⟩
    change (s (h₀ (s a))).val k > -1
    have hval : (s (h₀ (s a))).val k = -(h₀ (s a)).val k := by dsimp [s, negCoordHomeo]; exact if_pos rfl
    linarith

lemma Zset_into_pseudoInterior {A : Set HilbertCube} (hA : IsCompactZSet A)
    {η : ℝ} (hη : 0 < η) :
    ∃ h : HilbertCube ≃ₜ HilbertCube,
      (∀ q : HilbertCube, dist (h q) q < η) ∧
      (∀ a ∈ A, ∀ n : ℕ, |(h a).val n| < 1) := by
  by_cases hAempty : A = ∅
  · subst hAempty
    exact ⟨Homeomorph.refl _, fun q => by simpa using hη, fun _ ha => ha.elim⟩
  have hAne : A.Nonempty := Set.nonempty_iff_ne_empty.mpr hAempty
  let I : ℕ → (HilbertCube ≃ₜ HilbertCube) → Prop :=
    fun n H => ∀ k < n, ∀ a ∈ A, |(H a).val k| < 1
  let gapAt : ℕ → (HilbertCube ≃ₜ HilbertCube) → ℝ :=
    fun k H => sInf ((fun a : HilbertCube => 1 - |(H a).val k|) '' A)
  have hgap_pos : ∀ k H, (∀ a ∈ A, |(H a).val k| < 1) →
      0 < gapAt k H ∧ ∀ a ∈ A, gapAt k H ≤ 1 - |(H a).val k| := by
    intro k H hk
    have hcont : Continuous (fun a : HilbertCube => 1 - |(H a).val k|) :=
      continuous_const.sub ((continuous_hilbertCube_coord k).comp H.continuous).abs
    obtain ⟨a₀, ha₀, hmin⟩ := hA.1.exists_isMinOn hAne hcont.continuousOn
    have hbdd : BddBelow ((fun a : HilbertCube => 1 - |(H a).val k|) '' A) :=
      ⟨1 - |(H a₀).val k|, fun y ⟨a, ha, hy⟩ => hy ▸ hmin ha⟩
    have hmem : 1 - |(H a₀).val k| ∈ (fun a : HilbertCube => 1 - |(H a).val k|) '' A := ⟨a₀, ha₀, rfl⟩
    have hle : gapAt k H ≤ 1 - |(H a₀).val k| := csInf_le hbdd hmem
    have hge : 1 - |(H a₀).val k| ≤ gapAt k H := le_csInf (hAne.image _) (fun y ⟨a, ha, hy⟩ => hy ▸ hmin ha)
    have heq : gapAt k H = 1 - |(H a₀).val k| := le_antisymm hle hge
    exact ⟨by rw [heq]; linarith [hk a₀ ha₀], fun a ha => by rw [heq]; exact hmin ha⟩
  let stepCap : ℕ → (HilbertCube ≃ₜ HilbertCube) → ℝ := fun n H =>
    if h : n = 0 then 1
    else (Finset.range n).inf' (Finset.nonempty_range_iff.mpr h)
      (fun k => (1 / 2 : ℝ) ^ (n + 2) * gapAt k H / (2 : ℝ) ^ k)
  have hCap_pos : ∀ n H, I n H → 0 < stepCap n H := by
    intro n H hI
    dsimp [stepCap]
    by_cases hn : n = 0
    · rw [dif_pos hn]; exact zero_lt_one
    · rw [dif_neg hn, Finset.lt_inf'_iff]
      intro k hk
      have hlt : k < n := Finset.mem_range.mp hk
      have hgp := (hgap_pos k H (hI k hlt)).1
      positivity
  have hstep : ∀ (n : ℕ) (H : HilbertCube ≃ₜ HilbertCube) {δ : ℝ}, I n H → 0 < δ →
      ∃ u : HilbertCube ≃ₜ HilbertCube, (∀ q, dist (u q) q ≤ δ) ∧ I (n + 1) (H.trans u) := by
    intro n H δ hI hδ
    have hδ' : ∃ δ' > 0, δ' ≤ δ ∧ ∀ k < n, 2 ^ k * δ' < gapAt k H / 2 := by
      by_cases hn : n = 0
      · exact ⟨δ, hδ, le_rfl, fun k hk => by omega⟩
      · let m := (Finset.range n).inf' (Finset.nonempty_range_iff.mpr hn)
          (fun k => gapAt k H / (4 * (2 : ℝ) ^ k))
        have hm : 0 < m := by
          rw [Finset.lt_inf'_iff]; intro k hk
          have hgp := (hgap_pos k H (hI k (Finset.mem_range.mp hk))).1
          positivity
        refine ⟨min δ m, lt_min hδ hm, min_le_left _ _, fun k hk => ?_⟩
        have hle1 : min δ m ≤ gapAt k H / (4 * (2 : ℝ) ^ k) :=
          (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_range.mpr hk))
        have hgp := (hgap_pos k H (hI k hk)).1
        have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        have hmul : (2 : ℝ) ^ k * min δ m ≤ gapAt k H / 4 := by
          calc (2 : ℝ) ^ k * min δ m ≤ (2 : ℝ) ^ k * (gapAt k H / (4 * (2 : ℝ) ^ k)) :=
                mul_le_mul_of_nonneg_left hle1 h2k.le
            _ = gapAt k H / 4 := by field_simp [h2k.ne']
        linarith
    obtain ⟨δ', hδ'0, hδ'_le, hδ'_gap⟩ := hδ'
    obtain ⟨u₁, hu₁_dist, hu₁_lt⟩ := Zset_push_off_pos_face (hA.image_homeomorph H) n (show 0 < δ' / 2 by linarith)
    have hpos_gap : ∃ r₁ > 0, ∀ a ∈ A, (u₁ (H a)).val n ≤ 1 - r₁ := by
      have hcont : Continuous (fun a : HilbertCube => 1 - (u₁ (H a)).val n) :=
        continuous_const.sub ((continuous_hilbertCube_coord n).comp (u₁.continuous.comp H.continuous))
      obtain ⟨a₀, ha₀, hmin⟩ := hA.1.exists_isMinOn hAne hcont.continuousOn
      refine ⟨1 - (u₁ (H a₀)).val n, by linarith [hu₁_lt (H a₀) ⟨a₀, ha₀, rfl⟩], fun a ha => ?_⟩
      have hm := hmin ha
      dsimp at hm
      linarith
    obtain ⟨r₁, hr₁0, hr₁⟩ := hpos_gap
    set δ₂ := min (δ' / 2) (r₁ / (2 * (2 : ℝ) ^ n))
    have hδ₂0 : 0 < δ₂ := lt_min (by linarith) (by positivity)
    obtain ⟨u₂, hu₂_dist, hu₂_gt⟩ := Zset_push_off_neg_face
      ((hA.image_homeomorph H).image_homeomorph u₁) n hδ₂0
    refine ⟨u₁.trans u₂, fun q => ?_, fun k hk a ha => ?_⟩
    · have hδ₂_le : δ₂ ≤ δ' / 2 := min_le_left _ _
      calc dist (u₂ (u₁ q)) q ≤ dist (u₂ (u₁ q)) (u₁ q) + dist (u₁ q) q := dist_triangle _ _ _
        _ ≤ δ₂ + δ' / 2 := add_le_add (hu₂_dist (u₁ q)).le (hu₁_dist q).le
        _ ≤ δ := by linarith
    · change |(u₂ (u₁ (H a))).val k| < 1
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · have hδ₂_le : δ₂ ≤ δ' / 2 := min_le_left _ _
        have hdist : dist (u₂ (u₁ (H a))) (H a) < δ' := by
          calc dist (u₂ (u₁ (H a))) (H a)
              ≤ dist (u₂ (u₁ (H a))) (u₁ (H a)) + dist (u₁ (H a)) (H a) := dist_triangle _ _ _
            _ < δ₂ + δ' / 2 := add_lt_add (hu₂_dist _) (hu₁_dist _)
            _ ≤ δ' := by linarith
        have hcoord : |(u₂ (u₁ (H a))).val k - (H a).val k| < gapAt k H / 2 := by
          have h1 := abs_coord_sub_le_dist (u₂ (u₁ (H a))) (H a) k
          have h2 : (2 : ℝ) ^ k * dist (u₂ (u₁ (H a))) (H a) < (2 : ℝ) ^ k * δ' :=
            mul_lt_mul_of_pos_left hdist (by positivity)
          linarith [hδ'_gap k hlt]
        have hgp_le := (hgap_pos k H (hI k hlt)).2 a ha
        have hgp_pos := (hgap_pos k H (hI k hlt)).1
        have htr : |(u₂ (u₁ (H a))).val k| ≤ |(H a).val k| + |(u₂ (u₁ (H a))).val k - (H a).val k| := by
          simpa [add_sub_cancel] using abs_add_le ((H a).val k) ((u₂ (u₁ (H a))).val k - (H a).val k)
        linarith
      · have hgt : -1 < (u₂ (u₁ (H a))).val k := hu₂_gt (u₁ (H a)) ⟨H a, ⟨a, ha, rfl⟩, rfl⟩
        have hcoord : |(u₂ (u₁ (H a))).val k - (u₁ (H a)).val k| < r₁ / 2 := by
          have h1 := abs_coord_sub_le_dist (u₂ (u₁ (H a))) (u₁ (H a)) k
          have h2 : (2 : ℝ) ^ k * dist (u₂ (u₁ (H a))) (u₁ (H a)) < (2 : ℝ) ^ k * δ₂ :=
            mul_lt_mul_of_pos_left (hu₂_dist _) (by positivity)
          have h3 : (2 : ℝ) ^ k * δ₂ ≤ r₁ / 2 := by
            have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
            calc (2 : ℝ) ^ k * δ₂ ≤ (2 : ℝ) ^ k * (r₁ / (2 * (2 : ℝ) ^ k)) :=
                  mul_le_mul_of_nonneg_left (min_le_right _ _) h2k.le
              _ = r₁ / 2 := by field_simp [h2k.ne']
          linarith
        have hlt1 : (u₂ (u₁ (H a))).val k < 1 := by
          have := (abs_lt.mp hcoord).2
          linarith [hr₁ a ha]
        exact abs_lt.mpr ⟨hgt, hlt1⟩
  obtain ⟨H_seq, H, hI_seq, hcap_seq, hH_dist, hH_tend⟩ :=
    homeo_seq_limit I stepCap hCap_pos hstep (fun k hk => by omega) hη
  refine ⟨H, hH_dist, fun a ha k => ?_⟩
  have hgeom : ∀ j : ℕ, gapAt k (H_seq (k + 1 + j)) ≥ gapAt k (H_seq (k + 1)) * (1 / 2 + (1 / 2 : ℝ) ^ (j + 1)) := by
    intro j
    induction j with
    | zero =>
      simp only [Nat.add_zero, Nat.zero_add, pow_one]
      have : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
      rw [this, mul_one]
    | succ j ih =>
      set m := k + 1 + j
      have hkm : k < m := by omega
      have hmn : m ≠ 0 := by omega
      have hcap_le : stepCap m (H_seq m) ≤ (1 / 2 : ℝ) ^ (m + 2) * gapAt k (H_seq m) / (2 : ℝ) ^ k := by
        dsimp [stepCap]; rw [dif_neg hmn]
        exact Finset.inf'_le _ (Finset.mem_range.mpr hkm)
      have hgm_pos := (hgap_pos k (H_seq m) (hI_seq m k hkm)).1
      have hstep_gap : gapAt k (H_seq m) * (1 - (1 / 2 : ℝ) ^ (m + 2)) ≤ gapAt k (H_seq (m + 1)) := by
        refine le_csInf (hAne.image _) ?_
        rintro _ ⟨b, hb, rfl⟩
        have hdb : dist (H_seq (m + 1) b) (H_seq m b) ≤ stepCap m (H_seq m) := hcap_seq m b
        have hcb : |(H_seq (m + 1) b).val k - (H_seq m b).val k| ≤ (1 / 2 : ℝ) ^ (m + 2) * gapAt k (H_seq m) := by
          have h1 := abs_coord_sub_le_dist (H_seq (m + 1) b) (H_seq m b) k
          have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
          calc |(H_seq (m + 1) b).val k - (H_seq m b).val k|
              ≤ (2 : ℝ) ^ k * dist (H_seq (m + 1) b) (H_seq m b) := h1
            _ ≤ (2 : ℝ) ^ k * stepCap m (H_seq m) := mul_le_mul_of_nonneg_left hdb h2k.le
            _ ≤ (2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ (m + 2) * gapAt k (H_seq m) / (2 : ℝ) ^ k) :=
                mul_le_mul_of_nonneg_left hcap_le h2k.le
            _ = (1 / 2 : ℝ) ^ (m + 2) * gapAt k (H_seq m) := by field_simp [h2k.ne']
        have htr : |(H_seq (m + 1) b).val k| ≤ |(H_seq m b).val k| + |(H_seq (m + 1) b).val k - (H_seq m b).val k| := by
          simpa [add_sub_cancel] using abs_add_le ((H_seq m b).val k) ((H_seq (m + 1) b).val k - (H_seq m b).val k)
        have hgm_le := (hgap_pos k (H_seq m) (hI_seq m k hkm)).2 b hb
        linarith
      have hfactor : (1 / 2 + (1 / 2 : ℝ) ^ (j + 2)) ≤
          (1 / 2 + (1 / 2 : ℝ) ^ (j + 1)) * (1 - (1 / 2 : ℝ) ^ (m + 2)) := by
        have hpow_le : (1 / 2 : ℝ) ^ (m + 2) ≤ (1 / 2 : ℝ) ^ (j + 3) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have h12 : (1 / 2 : ℝ) ^ (j + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        rw [pow_one] at h12
        have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (j + 1) := by positivity
        have hpow2 : (1 / 2 : ℝ) ^ (j + 2) = (1 / 2 : ℝ) ^ (j + 1) * (1 / 2) := by rw [pow_succ]
        have hpow3 : (1 / 2 : ℝ) ^ (j + 3) = (1 / 2 : ℝ) ^ (j + 1) * (1 / 4) := by
          rw [show j + 3 = (j + 1) + 2 by omega, pow_add]; norm_num
        nlinarith
      have hgk1_pos := (hgap_pos k (H_seq (k + 1)) (hI_seq (k + 1) k (Nat.lt_succ_self k))).1
      have h1sub_nn : 0 ≤ 1 - (1 / 2 : ℝ) ^ (m + 2) := by
        have : (1 / 2 : ℝ) ^ (m + 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      calc gapAt k (H_seq (k + 1 + (j + 1)))
          = gapAt k (H_seq (m + 1)) := by rfl
        _ ≥ gapAt k (H_seq m) * (1 - (1 / 2 : ℝ) ^ (m + 2)) := hstep_gap
        _ ≥ (gapAt k (H_seq (k + 1)) * (1 / 2 + (1 / 2 : ℝ) ^ (j + 1))) * (1 - (1 / 2 : ℝ) ^ (m + 2)) :=
            mul_le_mul_of_nonneg_right ih h1sub_nn
        _ = gapAt k (H_seq (k + 1)) * ((1 / 2 + (1 / 2 : ℝ) ^ (j + 1)) * (1 - (1 / 2 : ℝ) ^ (m + 2))) := by ring
        _ ≥ gapAt k (H_seq (k + 1)) * (1 / 2 + (1 / 2 : ℝ) ^ (j + 2)) :=
            mul_le_mul_of_nonneg_left hfactor hgk1_pos.le
  have hgk1_pos := (hgap_pos k (H_seq (k + 1)) (hI_seq (k + 1) k (Nat.lt_succ_self k))).1
  have hlim_le : |(H a).val k| ≤ 1 - gapAt k (H_seq (k + 1)) / 2 := by
    have htend : Filter.Tendsto (fun j : ℕ => |(H_seq (j + (k + 1)) a).val k|) Filter.atTop (nhds |(H a).val k|) :=
      (((continuous_hilbertCube_coord k).abs.continuousAt.tendsto.comp (hH_tend a)).comp
        (Filter.tendsto_add_atTop_nat (k + 1)))
    refine le_of_tendsto htend (Filter.Eventually.of_forall fun j => ?_)
    have hgj := hgeom j
    have hcomm : j + (k + 1) = k + 1 + j := Nat.add_comm j (k + 1)
    rw [hcomm]
    have hle := (hgap_pos k (H_seq (k + 1 + j)) (hI_seq (k + 1 + j) k (by omega))).2 a ha
    have hpow_pos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (j + 1) := by positivity
    nlinarith
  linarith

end ZSetIntoPseudoInterior

section PseudoInteriorFlattenAndEET

private lemma shrinkBoxFun_of_abs_le {r s t : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hs0 : 0 < s) (_hs1 : s < 1) (ht : |t| ≤ r) :
    shrinkBoxFun r s t = (s / r) * t ∧ |shrinkBoxFun r s t| ≤ s := by
  rcases abs_le.mp ht with ⟨ht1, ht2⟩
  have heq : shrinkBoxFun r s t = (s / r) * t := by
    dsimp [shrinkBoxFun]
    by_cases hneg : t = -r
    · rw [if_pos (le_of_eq hneg), hneg]
      have hne : (1 - r : ℝ) ≠ 0 := by linarith
      field_simp [hne, hr0.ne']; ring
    · rw [if_neg (fun h => hneg (le_antisymm h ht1)), if_pos ht2]
  refine ⟨heq, ?_⟩
  rw [heq, abs_mul, abs_of_pos (div_pos hs0 hr0)]
  calc (s / r) * |t| ≤ (s / r) * r := mul_le_mul_of_nonneg_left ht (div_nonneg hs0.le hr0.le)
    _ = s := div_mul_cancel₀ _ hr0.ne'

private lemma compactInjExtension {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] {s : Set X} (hs : IsCompact s) {π : X → Y} (hπ_cont : Continuous π)
    (hπ_inj : Set.InjOn π s) (φ : C(s, ℝ)) {a b : ℝ} (hab : a ≤ b)
    (hφ_mem : ∀ x : s, φ x ∈ Set.Icc a b) :
    ∃ g : C(Y, ℝ), (∀ y, g y ∈ Set.Icc a b) ∧ (∀ x : s, g (π x.1) = φ x) := by
  have : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let Z : Set Y := π '' s
  have hZ_closed : IsClosed Z := (hs.image hπ_cont).isClosed
  let pFun : s → Z := fun x => ⟨π x.1, x.1, x.2, rfl⟩
  have hp_bij : Function.Bijective pFun := by
    refine ⟨fun x₁ x₂ h => Subtype.ext (hπ_inj x₁.2 x₂.2 (congrArg Subtype.val h)), ?_⟩
    rintro ⟨y, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hp_cont : Continuous pFun := (hπ_cont.comp continuous_subtype_val).subtype_mk _
  let pHomeo : s ≃ₜ Z := hp_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective pFun hp_bij)
  let ψ : C(Z, ℝ) := φ.comp ⟨pHomeo.symm, pHomeo.symm.continuous⟩
  have hψ_mem : ∀ z : Z, ψ z ∈ Set.Icc a b := fun z => hφ_mem (pHomeo.symm z)
  obtain ⟨g, hg_mem, hg_res⟩ := ContinuousMap.exists_restrict_eq_forall_mem_of_closed ψ hψ_mem
    ⟨a, Set.left_mem_Icc.mpr hab⟩ hZ_closed
  refine ⟨g, hg_mem, fun x => ?_⟩
  have h1 : g (π x.1) = (g.restrict Z) (pFun x) := rfl
  rw [h1, hg_res]
  exact congrArg φ (pHomeo.symm_apply_apply x)

private def thetaShearHomeo (mask : ℕ → Prop) [DecidablePred mask]
    (a b : ℕ → HilbertCube → ℝ)
    (ha_cont : ∀ n, Continuous (a n)) (hb_cont : ∀ n, Continuous (b n))
    (ha_bd : ∀ n q, |a n q| < 1) (hb_bd : ∀ n q, |b n q| < 1)
    (ha_inv : ∀ n q₁ q₂, (∀ m, ¬ mask m → q₁.val m = q₂.val m) → a n q₁ = a n q₂)
    (hb_inv : ∀ n q₁ q₂, (∀ m, ¬ mask m → q₁.val m = q₂.val m) → b n q₁ = b n q₂) :
    HilbertCube ≃ₜ HilbertCube :=
  let fwdFn : HilbertCube → HilbertCube := fun q => ⟨fun n =>
    if mask n then thetaFun (a n q) (b n q) (q.val n) else q.val n, fun n => by
      split_ifs
      · exact abs_le.mpr (thetaFun_mem_Icc (ha_bd n q) (hb_bd n q) (Set.mem_Icc.mpr (abs_le.mp (q.bound n))))
      · exact q.bound n⟩
  let invFn : HilbertCube → HilbertCube := fun q => ⟨fun n =>
    if mask n then thetaFun (b n q) (a n q) (q.val n) else q.val n, fun n => by
      split_ifs
      · exact abs_le.mpr (thetaFun_mem_Icc (hb_bd n q) (ha_bd n q) (Set.mem_Icc.mpr (abs_le.mp (q.bound n))))
      · exact q.bound n⟩
  have hfwd_off : ∀ q m, ¬ mask m → (fwdFn q).val m = q.val m := fun q m hm => by
    dsimp [fwdFn]; exact if_neg hm
  have hinv_off : ∀ q m, ¬ mask m → (invFn q).val m = q.val m := fun q m hm => by
    dsimp [invFn]; exact if_neg hm
  { toFun := fwdFn
    invFun := invFn
    left_inv := fun q => by
      apply HilbertCube.ext; intro n
      by_cases hn : mask n
      · have h1 : (invFn (fwdFn q)).val n =
            thetaFun (b n (fwdFn q)) (a n (fwdFn q)) ((fwdFn q).val n) := if_pos hn
        have h2 : (fwdFn q).val n = thetaFun (a n q) (b n q) (q.val n) := if_pos hn
        rw [h1, hb_inv n (fwdFn q) q (hfwd_off q), ha_inv n (fwdFn q) q (hfwd_off q), h2]
        exact thetaFun_left_inv (ha_bd n q) (hb_bd n q)
      · rw [hinv_off _ n hn, hfwd_off q n hn]
    right_inv := fun q => by
      apply HilbertCube.ext; intro n
      by_cases hn : mask n
      · have h1 : (fwdFn (invFn q)).val n =
            thetaFun (a n (invFn q)) (b n (invFn q)) ((invFn q).val n) := if_pos hn
        have h2 : (invFn q).val n = thetaFun (b n q) (a n q) (q.val n) := if_pos hn
        rw [h1, ha_inv n (invFn q) q (hinv_off q), hb_inv n (invFn q) q (hinv_off q), h2]
        exact thetaFun_left_inv (hb_bd n q) (ha_bd n q)
      · rw [hfwd_off _ n hn, hinv_off q n hn]
    continuous_toFun := by
      rw [hilbertCube_continuous_iff]; intro n; dsimp [fwdFn]
      split_ifs
      · exact (continuous_thetaFun (ha_cont n) (hb_cont n) (ha_bd n)).comp
          (continuous_id.prodMk (continuous_hilbertCube_coord n))
      · exact continuous_hilbertCube_coord n
    continuous_invFun := by
      rw [hilbertCube_continuous_iff]; intro n; dsimp [invFn]
      split_ifs
      · exact (continuous_thetaFun (hb_cont n) (ha_cont n) (hb_bd n)).comp
          (continuous_id.prodMk (continuous_hilbertCube_coord n))
      · exact continuous_hilbertCube_coord n }

private def injIdx (N : ℕ) (parity : Bool) (k : ℕ) : ℕ :=
  N + 2 * k + (if parity then 0 else 1)

private def zeroIdx (N : ℕ) (parity : Bool) (k : ℕ) : ℕ :=
  N + 2 * k + (if parity then 1 else 0)

private def zeroHeadIdx (N : ℕ) (parity : Bool) (r : ℕ) : ℕ :=
  if r < N then r else zeroIdx N parity (r - N)

private abbrev isInjCoord (N : ℕ) (parity : Bool) (n : ℕ) : Prop :=
  N ≤ n ∧ (n - N) % 2 = (if parity then 0 else 1)

private abbrev isZeroCoord (N : ℕ) (parity : Bool) (n : ℕ) : Prop :=
  N ≤ n ∧ (n - N) % 2 = (if parity then 1 else 0)

private lemma isInjCoord_injIdx (N : ℕ) (parity : Bool) (k : ℕ) :
    isInjCoord N parity (injIdx N parity k) ∧ (injIdx N parity k - N) / 2 = k := by
  cases parity <;> dsimp [isInjCoord, injIdx] <;> omega

private lemma isZeroCoord_zeroIdx (N : ℕ) (parity : Bool) (k : ℕ) :
    isZeroCoord N parity (zeroIdx N parity k) ∧ (zeroIdx N parity k - N) / 2 = k := by
  cases parity <;> dsimp [isZeroCoord, zeroIdx] <;> omega

private lemma not_isInjCoord_zeroHeadIdx (N : ℕ) (parity : Bool) (r : ℕ) :
    ¬ isInjCoord N parity (zeroHeadIdx N parity r) := by
  dsimp [isInjCoord, zeroHeadIdx, zeroIdx]; split_ifs <;> cases parity <;> omega

private lemma not_isZeroCoord_injIdx (N : ℕ) (parity : Bool) (k : ℕ) :
    ¬ isZeroCoord N parity (injIdx N parity k) := by
  cases parity <;> dsimp [isZeroCoord, injIdx] <;> omega

private lemma not_isInjCoord_zeroIdx (N : ℕ) (parity : Bool) (k : ℕ) :
    ¬ isInjCoord N parity (zeroIdx N parity k) := by
  cases parity <;> dsimp [isInjCoord, zeroIdx] <;> omega

private lemma isZeroCoord_or_lt_iff_not_isInjCoord (N : ℕ) (parity : Bool) (n : ℕ) :
    (n < N ∨ isZeroCoord N parity n) ↔ ¬ isInjCoord N parity n := by
  cases parity <;> dsimp [isZeroCoord, isInjCoord] <;> omega

private lemma zeroHeadIdx_cases (N : ℕ) (parity : Bool) (n : ℕ) :
    (n < N ∨ isZeroCoord N parity n) → ∃ r : ℕ, n = zeroHeadIdx N parity r := by
  intro h
  rcases h with hlt | hz
  · exact ⟨n, by dsimp [zeroHeadIdx]; exact (if_pos hlt).symm⟩
  · refine ⟨N + (n - N) / 2, ?_⟩
    have hge : ¬ (N + (n - N) / 2 < N) := by omega
    rw [zeroHeadIdx, if_neg hge]
    cases parity <;> dsimp [isZeroCoord, zeroIdx] at hz ⊢ <;> omega

lemma pseudoInterior_flatten {X' : Set HilbertCube} (hX'c : IsCompact X')
    (hX's : ∀ a ∈ X', ∀ n : ℕ, |a.val n| < 1) (N : ℕ) (parity : Bool) :
    ∃ h : HilbertCube ≃ₜ HilbertCube,
      (∀ q : HilbertCube, ∀ n < N, (h q).val n = q.val n) ∧
      (∀ a ∈ X', ∀ n : ℕ, |(h a).val n| < 1) ∧
      (∀ a ∈ X', ∀ k : ℕ, (h a).val (zeroIdx N parity k) = 0) ∧
      Set.InjOn (fun q k => q.val (injIdx N parity k)) (h '' X') := by
  by_cases hX'e : X' = ∅
  · subst hX'e
    exact ⟨Homeomorph.refl _, fun _ _ _ => rfl, fun _ ha => ha.elim,
      fun _ ha => ha.elim, fun _ ⟨_, ha, _⟩ => ha.elim⟩
  have hAne : X'.Nonempty := Set.nonempty_iff_ne_empty.mpr hX'e
  have hr_ex : ∀ n : ℕ, ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ a ∈ X', |a.val n| ≤ r := by
    intro n
    have hcont : Continuous (fun a : HilbertCube => |a.val n|) :=
      (continuous_hilbertCube_coord n).abs
    obtain ⟨a₀, ha₀, hmax⟩ := hX'c.exists_isMaxOn hAne hcont.continuousOn
    refine ⟨max (1 / 2 : ℝ) |a₀.val n|, lt_of_lt_of_le (by norm_num) (le_max_left _ _),
      max_lt (by norm_num) (hX's a₀ ha₀ n), fun a ha => (hmax ha).trans (le_max_right _ _)⟩
  choose r_fn hr_pos hr_lt1 hr_bd using hr_ex
  let s_fn : ℕ → ℝ := fun n =>
    if isInjCoord N parity n then (1 / 2 : ℝ) ^ ((n - N) / 2 + 3) else 1 / 2
  have hs_pos : ∀ n, 0 < s_fn n := fun n => by
    dsimp [s_fn]; split_ifs <;> positivity
  have hs_lt1 : ∀ n, s_fn n < 1 := fun n => by
    dsimp [s_fn]; split_ifs
    · have : (1 / 2 : ℝ) ^ ((n - N) / 2 + 3) ≤ (1 / 2 : ℝ) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      rw [pow_one] at this; linarith
    · norm_num
  let α_prod : HilbertCube ≃ₜ HilbertCube :=
    { toFun := fun q => ⟨fun n =>
        if n < N then q.val n else shrinkBoxFun (r_fn n) (s_fn n) (q.val n), fun n => by
          split_ifs
          · exact q.bound n
          · exact abs_le.mpr (shrinkBoxFun_mem_Icc (hr_pos n) (hr_lt1 n) (hs_pos n) (hs_lt1 n)
              (Set.mem_Icc.mpr (abs_le.mp (q.bound n))))⟩
      invFun := fun q => ⟨fun n =>
        if n < N then q.val n else shrinkBoxFun (s_fn n) (r_fn n) (q.val n), fun n => by
          split_ifs
          · exact q.bound n
          · exact abs_le.mpr (shrinkBoxFun_mem_Icc (hs_pos n) (hs_lt1 n) (hr_pos n) (hr_lt1 n)
              (Set.mem_Icc.mpr (abs_le.mp (q.bound n))))⟩
      left_inv := fun q => by
        apply HilbertCube.ext; intro n; dsimp; split_ifs
        · rfl
        · exact shrinkBoxFun_left_inv (hr_pos n) (hr_lt1 n) (hs_pos n) (hs_lt1 n)
      right_inv := fun q => by
        apply HilbertCube.ext; intro n; dsimp; split_ifs
        · rfl
        · exact shrinkBoxFun_left_inv (hs_pos n) (hs_lt1 n) (hr_pos n) (hr_lt1 n)
      continuous_toFun := by
        rw [hilbertCube_continuous_iff]; intro n; dsimp; split_ifs
        · exact continuous_hilbertCube_coord n
        · exact (continuous_shrinkBoxFun (hr_pos n) (hr_lt1 n)).comp (continuous_hilbertCube_coord n)
      continuous_invFun := by
        rw [hilbertCube_continuous_iff]; intro n; dsimp; split_ifs
        · exact continuous_hilbertCube_coord n
        · exact (continuous_shrinkBoxFun (hs_pos n) (hs_lt1 n)).comp (continuous_hilbertCube_coord n) }
  have hα_lt : ∀ q, ∀ n < N, (α_prod q).val n = q.val n := fun q n hn => by
    change (if n < N then q.val n else _) = q.val n; exact if_pos hn
  have hα_ge : ∀ q n, N ≤ n → (α_prod q).val n = shrinkBoxFun (r_fn n) (s_fn n) (q.val n) :=
    fun q n hn => by change (if n < N then _ else _) = _; exact if_neg (not_lt.mpr hn)
  have hX₁_inj_bd : ∀ a ∈ X', ∀ k, |(α_prod a).val (injIdx N parity k)| ≤ (1 / 2 : ℝ) ^ (k + 3) := by
    intro a ha k
    have hspec := isInjCoord_injIdx N parity k
    rw [hα_ge a (injIdx N parity k) hspec.1.1]
    have hsb := (shrinkBoxFun_of_abs_le (hr_pos (injIdx N parity k)) (hr_lt1 (injIdx N parity k))
      (hs_pos (injIdx N parity k)) (hs_lt1 (injIdx N parity k)) (hr_bd (injIdx N parity k) a ha)).2
    have hseq : s_fn (injIdx N parity k) = (1 / 2 : ℝ) ^ (k + 3) := by
      dsimp [s_fn]; rw [if_pos hspec.1, hspec.2]
    rw [hseq] at hsb ⊢; exact hsb
  have hX₁_zero_bd : ∀ a ∈ X', ∀ k, |(α_prod a).val (zeroIdx N parity k)| ≤ 1 / 2 := by
    intro a ha k
    have hspec := isZeroCoord_zeroIdx N parity k
    rw [hα_ge a (zeroIdx N parity k) hspec.1.1]
    have hsb := (shrinkBoxFun_of_abs_le (hr_pos (zeroIdx N parity k)) (hr_lt1 (zeroIdx N parity k))
      (hs_pos (zeroIdx N parity k)) (hs_lt1 (zeroIdx N parity k)) (hr_bd (zeroIdx N parity k) a ha)).2
    have hseq : s_fn (zeroIdx N parity k) = 1 / 2 := by
      dsimp [s_fn]; rw [if_neg (not_isInjCoord_zeroIdx N parity k)]
    rw [hseq] at hsb ⊢; exact hsb
  let targetIdx : ℕ → ℕ := fun n => zeroHeadIdx N parity (Nat.unpair ((n - N) / 2)).1
  have htarget_not_inj : ∀ n, ¬ isInjCoord N parity (targetIdx n) :=
    fun n => not_isInjCoord_zeroHeadIdx N parity _
  let S₁_fwd : HilbertCube → HilbertCube := fun q => ⟨fun n =>
    if isInjCoord N parity n then shiftBoxFun ((1 / 2 : ℝ) * q.val (targetIdx n)) (q.val n)
    else q.val n, fun n => by
      split_ifs
      · exact abs_le.mpr (shiftBoxFun_mem_Icc (by have := q.bound (targetIdx n); rw [abs_mul, abs_of_pos (by norm_num)]; linarith)
          (Set.mem_Icc.mpr (abs_le.mp (q.bound n))))
      · exact q.bound n⟩
  let S₁_inv : HilbertCube → HilbertCube := fun q => ⟨fun n =>
    if isInjCoord N parity n then shiftBoxInvFun ((1 / 2 : ℝ) * q.val (targetIdx n)) (q.val n)
    else q.val n, fun n => by
      split_ifs
      · exact abs_le.mpr (shiftBoxInvFun_mem_Icc (by have := q.bound (targetIdx n); rw [abs_mul, abs_of_pos (by norm_num)]; linarith)
          (Set.mem_Icc.mpr (abs_le.mp (q.bound n))))
      · exact q.bound n⟩
  have hS₁_off : ∀ q m, ¬ isInjCoord N parity m → (S₁_fwd q).val m = q.val m := fun q m hm => by
    dsimp [S₁_fwd]; exact if_neg hm
  have hS₁_inv_off : ∀ q m, ¬ isInjCoord N parity m → (S₁_inv q).val m = q.val m := fun q m hm => by
    dsimp [S₁_inv]; exact if_neg hm
  let S₁ : HilbertCube ≃ₜ HilbertCube :=
    { toFun := S₁_fwd
      invFun := S₁_inv
      left_inv := fun q => by
        apply HilbertCube.ext; intro n; by_cases hn : isInjCoord N parity n
        · have h1 : (S₁_inv (S₁_fwd q)).val n =
              shiftBoxInvFun ((1 / 2 : ℝ) * (S₁_fwd q).val (targetIdx n)) ((S₁_fwd q).val n) := by
            dsimp [S₁_inv]; exact if_pos hn
          have h2 : (S₁_fwd q).val n =
              shiftBoxFun ((1 / 2 : ℝ) * q.val (targetIdx n)) (q.val n) := by
            dsimp [S₁_fwd]; exact if_pos hn
          rw [h1, hS₁_off q (targetIdx n) (htarget_not_inj n), h2]
          exact shiftBox_left_inv (by have := q.bound (targetIdx n); rw [abs_mul, abs_of_pos (by norm_num)]; linarith)
        · rw [hS₁_inv_off _ n hn, hS₁_off q n hn]
      right_inv := fun q => by
        apply HilbertCube.ext; intro n; by_cases hn : isInjCoord N parity n
        · have h1 : (S₁_fwd (S₁_inv q)).val n =
              shiftBoxFun ((1 / 2 : ℝ) * (S₁_inv q).val (targetIdx n)) ((S₁_inv q).val n) := by
            dsimp [S₁_fwd]; exact if_pos hn
          have h2 : (S₁_inv q).val n =
              shiftBoxInvFun ((1 / 2 : ℝ) * q.val (targetIdx n)) (q.val n) := by
            dsimp [S₁_inv]; exact if_pos hn
          rw [h1, hS₁_inv_off q (targetIdx n) (htarget_not_inj n), h2]
          exact shiftBox_right_inv (by have := q.bound (targetIdx n); rw [abs_mul, abs_of_pos (by norm_num)]; linarith)
        · rw [hS₁_off _ n hn, hS₁_inv_off q n hn]
      continuous_toFun := by
        rw [hilbertCube_continuous_iff]; intro n; dsimp [S₁_fwd]
        split_ifs
        · exact (continuous_shiftBoxFun (continuous_const.mul (continuous_hilbertCube_coord (targetIdx n)))).comp
            (continuous_id.prodMk (continuous_hilbertCube_coord n))
        · exact continuous_hilbertCube_coord n
      continuous_invFun := by
        rw [hilbertCube_continuous_iff]; intro n; dsimp [S₁_inv]
        split_ifs
        · exact (continuous_shiftBoxInvFun (continuous_const.mul (continuous_hilbertCube_coord (targetIdx n)))
            (fun q => by
              change |(1 / 2 : ℝ) * q.val (targetIdx n)| ≤ 1 / 2
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
              linarith [q.bound (targetIdx n)])).comp
            (continuous_id.prodMk (continuous_hilbertCube_coord n))
        · exact continuous_hilbertCube_coord n }
  let X₂ : Set HilbertCube := (α_prod.trans S₁) '' X'
  have hX₂_comp : IsCompact X₂ := hX'c.image (α_prod.trans S₁).continuous
  have hX₂_mid : ∀ a ∈ X', ∀ k,
      (S₁ (α_prod a)).val (injIdx N parity k) =
        (α_prod a).val (injIdx N parity k) +
          (1 / 2 : ℝ) * (α_prod a).val (zeroHeadIdx N parity (Nat.unpair k).1) := by
    intro a ha k
    have hspec := isInjCoord_injIdx N parity k
    have hmid : |(α_prod a).val (injIdx N parity k)| ≤ 1 / 4 := by
      have h1 := hX₁_inj_bd a ha k
      have h2 : (1 / 2 : ℝ) ^ (k + 3) ≤ (1 / 2 : ℝ) ^ 3 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith
    have hval : (S₁ (α_prod a)).val (injIdx N parity k) =
        shiftBoxFun ((1 / 2 : ℝ) * (α_prod a).val (targetIdx (injIdx N parity k)))
          ((α_prod a).val (injIdx N parity k)) := by
      change (S₁_fwd (α_prod a)).val (injIdx N parity k) = _
      dsimp [S₁_fwd]; exact if_pos hspec.1
    rw [hval, shiftBoxFun_mid hmid]
    dsimp [targetIdx]
    rw [hspec.2]
  have hX₂_inj : Set.InjOn (fun q k => q.val (injIdx N parity k)) X₂ := by
    rintro _ ⟨a₁, ha₁, rfl⟩ _ ⟨a₂, ha₂, rfl⟩ heq
    have hoff : ∀ n, ¬ isInjCoord N parity n → (S₁ (α_prod a₁)).val n = (S₁ (α_prod a₂)).val n := by
      intro n hn
      obtain ⟨r, rfl⟩ := zeroHeadIdx_cases N parity n ((isZeroCoord_or_lt_iff_not_isInjCoord N parity n).mpr hn)
      have heq_r : (α_prod a₁).val (zeroHeadIdx N parity r) = (α_prod a₂).val (zeroHeadIdx N parity r) := by
        by_contra hne
        have hpos : 0 < |(α_prod a₁).val (zeroHeadIdx N parity r) - (α_prod a₂).val (zeroHeadIdx N parity r)| :=
          abs_sub_pos.mpr hne
        obtain ⟨m, hm⟩ := exists_pow_half_lt hpos
        set k := Nat.pair r m
        have hk_eq : (S₁ (α_prod a₁)).val (injIdx N parity k) = (S₁ (α_prod a₂)).val (injIdx N parity k) :=
          congrFun heq k
        rw [hX₂_mid a₁ ha₁ k, hX₂_mid a₂ ha₂ k, Nat.unpair_pair] at hk_eq
        have hdiff : |(α_prod a₁).val (zeroHeadIdx N parity r) - (α_prod a₂).val (zeroHeadIdx N parity r)| ≤
            4 * (1 / 2 : ℝ) ^ (k + 3) := by
          have h1 : |(α_prod a₁).val (injIdx N parity k)| ≤ (1 / 2 : ℝ) ^ (k + 3) := hX₁_inj_bd a₁ ha₁ k
          have h2 : |(α_prod a₂).val (injIdx N parity k)| ≤ (1 / 2 : ℝ) ^ (k + 3) := hX₁_inj_bd a₂ ha₂ k
          have hsub : (1 / 2 : ℝ) * ((α_prod a₁).val (zeroHeadIdx N parity r) -
              (α_prod a₂).val (zeroHeadIdx N parity r)) =
              (α_prod a₂).val (injIdx N parity k) - (α_prod a₁).val (injIdx N parity k) := by linarith
          have habs := congrArg abs hsub
          rw [abs_mul, abs_of_pos (by norm_num)] at habs
          have htr := abs_sub ((α_prod a₂).val (injIdx N parity k)) ((α_prod a₁).val (injIdx N parity k))
          linarith
        have hm_le : m ≤ k := Nat.right_le_pair r m
        have hpow : (1 / 2 : ℝ) ^ (k + 3) ≤ (1 / 2 : ℝ) ^ m :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        linarith
      change (S₁_fwd (α_prod a₁)).val (zeroHeadIdx N parity r) =
        (S₁_fwd (α_prod a₂)).val (zeroHeadIdx N parity r)
      rw [hS₁_off _ _ (not_isInjCoord_zeroHeadIdx N parity r),
        hS₁_off _ _ (not_isInjCoord_zeroHeadIdx N parity r)]
      exact heq_r
    apply HilbertCube.ext; intro n
    by_cases hn : isInjCoord N parity n
    · let k := (n - N) / 2
      have hk : injIdx N parity k = n := by
        cases parity <;> dsimp [isInjCoord, injIdx, k] at hn ⊢ <;> omega
      rw [← hk]
      exact congrFun heq k
    · exact hoff n hn
  let InjQ := ℕ → Set.Icc (-1 : ℝ) 1
  let π_inj : HilbertCube → InjQ := fun q k =>
    ⟨q.val (injIdx N parity k), Set.mem_Icc.mpr (abs_le.mp (q.bound _))⟩
  have hπ_cont : Continuous π_inj := continuous_pi fun k =>
    (continuous_hilbertCube_coord (injIdx N parity k)).subtype_mk _
  have hπ_inj : Set.InjOn π_inj X₂ := by
    intro q₁ hq₁ q₂ hq₂ heq
    refine hX₂_inj hq₁ hq₂ ?_
    ext k; exact congrArg Subtype.val (congrFun heq k)
  have hext : ∀ k : ℕ, ∃ g : C(InjQ, ℝ),
      (∀ z, g z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) ∧
      (∀ x : X₂, g (π_inj x.1) = x.1.val (zeroIdx N parity k)) := by
    intro k
    refine compactInjExtension hX₂_comp hπ_cont hπ_inj
      ⟨fun x => x.1.val (zeroIdx N parity k),
        (continuous_hilbertCube_coord _).comp continuous_subtype_val⟩
      (by norm_num) ?_
    rintro ⟨q, a, ha, rfl⟩
    change (S₁_fwd (α_prod a)).val (zeroIdx N parity k) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
    rw [hS₁_off _ _ (not_isInjCoord_zeroIdx N parity k)]
    exact Set.mem_Icc.mpr (by simpa [neg_div] using abs_le.mp (hX₁_zero_bd a ha k))
  choose g_fn hg_mem hg_eq using hext
  let a_coef : ℕ → HilbertCube → ℝ := fun n q =>
    if isZeroCoord N parity n then g_fn ((n - N) / 2) (π_inj q) else 0
  have ha_cont : ∀ n, Continuous (a_coef n) := fun n => by
    dsimp [a_coef]; split_ifs
    · exact (g_fn _).continuous.comp hπ_cont
    · exact continuous_const
  have ha_bd : ∀ n q, |a_coef n q| < 1 := fun n q => by
    dsimp [a_coef]; split_ifs
    · have := Set.mem_Icc.mp (hg_mem ((n - N) / 2) (π_inj q))
      rw [abs_lt]; constructor <;> linarith
    · norm_num
  have ha_inv : ∀ n q₁ q₂, (∀ m, ¬ isZeroCoord N parity m → q₁.val m = q₂.val m) →
      a_coef n q₁ = a_coef n q₂ := fun n q₁ q₂ hq => by
    dsimp [a_coef]; split_ifs with h
    · have hπeq : π_inj q₁ = π_inj q₂ := by
        ext k; exact hq (injIdx N parity k) (not_isZeroCoord_injIdx N parity k)
      rw [hπeq]
    · rfl
  let S₂ : HilbertCube ≃ₜ HilbertCube :=
    thetaShearHomeo (isZeroCoord N parity) a_coef (fun _ _ => 0) ha_cont (fun _ => continuous_const)
      ha_bd (fun _ _ => by norm_num) ha_inv (fun _ _ _ _ => rfl)
  have hS₂_off : ∀ q n, ¬ isZeroCoord N parity n → (S₂ q).val n = q.val n := fun q n hn => by
    change (if isZeroCoord N parity n then _ else q.val n) = q.val n; exact if_neg hn
  refine ⟨α_prod.trans (S₁.trans S₂), fun q n hn => ?_, fun a ha n => ?_, fun a ha k => ?_, ?_⟩
  · have hnz : ¬ isZeroCoord N parity n := fun hz => by
      dsimp [isZeroCoord] at hz; omega
    have hni : ¬ isInjCoord N parity n := fun hi => by
      dsimp [isInjCoord] at hi; omega
    change (S₂ (S₁ (α_prod q))).val n = q.val n
    rw [hS₂_off _ n hnz]
    change (S₁_fwd (α_prod q)).val n = q.val n
    rw [hS₁_off _ n hni, hα_lt q n hn]
  · by_cases hn : n < N
    · have hnz : ¬ isZeroCoord N parity n := fun hz => by dsimp [isZeroCoord] at hz; omega
      have hni : ¬ isInjCoord N parity n := fun hi => by dsimp [isInjCoord] at hi; omega
      change |(S₂ (S₁ (α_prod a))).val n| < 1
      rw [hS₂_off _ n hnz]
      change |(S₁_fwd (α_prod a)).val n| < 1
      rw [hS₁_off _ n hni, hα_lt a n hn]
      exact hX's a ha n
    · by_cases hiz : isZeroCoord N parity n
      · have hk_spec : zeroIdx N parity ((n - N) / 2) = n := by
          cases parity <;> dsimp [isZeroCoord, zeroIdx] at hiz ⊢ <;> omega
        have hzero : (S₂ (S₁ (α_prod a))).val n = 0 := by
          have ha_val : a_coef n (S₁ (α_prod a)) = (S₁ (α_prod a)).val n := by
            dsimp [a_coef]; rw [if_pos hiz]
            have := hg_eq ((n - N) / 2) ⟨S₁ (α_prod a), a, ha, rfl⟩
            simpa [hk_spec] using this
          change (if isZeroCoord N parity n then _ else _) = 0
          rw [if_pos hiz, ha_val]
          exact thetaFun_self _ _ (by rw [← ha_val]; exact ha_bd n _)
        change |(S₂ (S₁ (α_prod a))).val n| < 1
        rw [hzero]; norm_num
      · have hii : isInjCoord N parity n := by
          cases parity <;> dsimp [isZeroCoord, isInjCoord] at hiz ⊢ <;> omega
        set k := (n - N) / 2
        have hk_spec : injIdx N parity k = n := by
          cases parity <;> dsimp [isInjCoord, injIdx] at hii ⊢ <;> omega
        change |(S₂ (S₁ (α_prod a))).val n| < 1
        rw [hS₂_off _ n hiz]
        change |(S₁_fwd (α_prod a)).val n| < 1
        rw [← hk_spec]
        change |(S₁ (α_prod a)).val (injIdx N parity k)| < 1
        rw [hX₂_mid a ha k]
        have h1 : |(α_prod a).val (injIdx N parity k)| ≤ (1 / 2 : ℝ) ^ (k + 3) := hX₁_inj_bd a ha k
        have h2 : (1 / 2 : ℝ) ^ (k + 3) ≤ 1 / 8 := by
          calc (1 / 2 : ℝ) ^ (k + 3) ≤ (1 / 2 : ℝ) ^ 3 :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            _ = 1 / 8 := by norm_num
        have h3 : |(α_prod a).val (zeroHeadIdx N parity (Nat.unpair k).1)| ≤ 1 := (α_prod a).bound _
        have h4 : |(1 / 2 : ℝ) * (α_prod a).val (zeroHeadIdx N parity (Nat.unpair k).1)| ≤ 1 / 2 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
        have htr := abs_add_le ((α_prod a).val (injIdx N parity k))
          ((1 / 2 : ℝ) * (α_prod a).val (zeroHeadIdx N parity (Nat.unpair k).1))
        linarith
  · have hspec := isZeroCoord_zeroIdx N parity k
    change (S₂ (S₁ (α_prod a))).val (zeroIdx N parity k) = 0
    have ha_val : a_coef (zeroIdx N parity k) (S₁ (α_prod a)) = (S₁ (α_prod a)).val (zeroIdx N parity k) := by
      dsimp [a_coef]; rw [if_pos hspec.1, hspec.2]
      exact hg_eq k ⟨S₁ (α_prod a), a, ha, rfl⟩
    change (if isZeroCoord N parity (zeroIdx N parity k) then _ else _) = 0
    rw [if_pos hspec.1, ha_val]
    exact thetaFun_self _ _ (by rw [← ha_val]; exact ha_bd _ _)
  · rintro _ ⟨a₁, ha₁, rfl⟩ _ ⟨a₂, ha₂, rfl⟩ heq
    have hπeq : (fun k => (S₁ (α_prod a₁)).val (injIdx N parity k)) =
        (fun k => (S₁ (α_prod a₂)).val (injIdx N parity k)) := by
      ext k
      have h1 := congrFun heq k
      dsimp at h1
      change (S₂ (S₁ (α_prod a₁))).val (injIdx N parity k) =
        (S₂ (S₁ (α_prod a₂))).val (injIdx N parity k) at h1
      rwa [hS₂_off _ _ (not_isZeroCoord_injIdx N parity k),
        hS₂_off _ _ (not_isZeroCoord_injIdx N parity k)] at h1
    have hs1_eq := hX₂_inj ⟨a₁, ha₁, rfl⟩ ⟨a₂, ha₂, rfl⟩ hπeq
    change (α_prod.trans (S₁.trans S₂)) a₁ = (α_prod.trans (S₁.trans S₂)) a₂
    dsimp [Homeomorph.trans]
    exact congrArg S₂ hs1_eq

private lemma abs_boxClamp_sub_le {a d r μ : ℝ} (har : |a| ≤ r) (hd : |d| ≤ μ) (hμ : 0 ≤ μ) :
    |max (-r) (min r (a + d)) - a| ≤ μ := by
  rcases abs_le.mp har with ⟨har1, har2⟩
  rcases abs_le.mp hd with ⟨hd1, hd2⟩
  rw [abs_le]
  constructor
  · have h1 : a - μ ≤ min r (a + d) := le_min (by linarith) (by linarith)
    linarith [le_max_right (-r) (min r (a + d))]
  · have h2 : max (-r) (min r (a + d)) ≤ a + μ :=
      max_le (by linarith) ((min_le_right r (a + d)).trans (by linarith))
    linarith

lemma estimated_extension_theorem {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {X Y : Set HilbertCube}, IsCompactZSet X → IsCompactZSet Y →
      ∀ f : X ≃ₜ Y, (∀ x : X, dist (f x).1 x.1 < δ) →
      ∃ h : HilbertCube ≃ₜ HilbertCube,
        (∀ x : X, h x.1 = (f x).1) ∧ (∀ q : HilbertCube, dist (h q) q < ε) := by
  obtain ⟨N, hN⟩ := exists_pow_half_lt (show 0 < ε / 16 by linarith)
  set η : ℝ := min (ε / 16) (ε / (128 * (2 : ℝ) ^ N))
  set δ : ℝ := ε / (128 * (2 : ℝ) ^ N)
  have hη0 : 0 < η := lt_min (by linarith) (by positivity)
  have hη_ε : η ≤ ε / 16 := min_le_left _ _
  have hη_pow : η ≤ ε / (128 * (2 : ℝ) ^ N) := min_le_right _ _
  have hδ0 : 0 < δ := by positivity
  refine ⟨δ, hδ0, fun {X Y} hX hY f hf_dist => ?_⟩
  by_cases hXe : X = ∅
  · subst hXe
    exact ⟨Homeomorph.refl _, fun x => x.2.elim, fun q => by simpa using hε⟩
  have hXne : X.Nonempty := Set.nonempty_iff_ne_empty.mpr hXe
  have hYne : Y.Nonempty := ⟨(f ⟨hXne.some, hXne.some_mem⟩).1, (f ⟨hXne.some, hXne.some_mem⟩).2⟩
  obtain ⟨u₀, hu₀_dist, hu₀_int⟩ := Zset_into_pseudoInterior hX hη0
  obtain ⟨v₀, hv₀_dist, hv₀_int⟩ := Zset_into_pseudoInterior hY hη0
  have hX₁_c : IsCompact (u₀ '' X) := hX.1.image u₀.continuous
  have hY₁_c : IsCompact (v₀ '' Y) := hY.1.image v₀.continuous
  have hX₁_int : ∀ a ∈ u₀ '' X, ∀ n : ℕ, |a.val n| < 1 := by
    rintro _ ⟨x, hx, rfl⟩ n; exact hu₀_int x hx n
  have hY₁_int : ∀ b ∈ v₀ '' Y, ∀ n : ℕ, |b.val n| < 1 := by
    rintro _ ⟨y, hy, rfl⟩ n; exact hv₀_int y hy n
  obtain ⟨u₁, hu₁_fix, hu₁_int, hu₁_zero, hu₁_inj⟩ :=
    pseudoInterior_flatten hX₁_c hX₁_int N true
  obtain ⟨v₁, hv₁_fix, hv₁_int, hv₁_zero, hv₁_inj⟩ :=
    pseudoInterior_flatten hY₁_c hY₁_int N false
  let u : HilbertCube ≃ₜ HilbertCube := u₀.trans u₁
  let v : HilbertCube ≃ₜ HilbertCube := v₀.trans v₁
  let X₂ : Set HilbertCube := u '' X
  let Y₂ : Set HilbertCube := v '' Y
  have hX₂_c : IsCompact X₂ := hX.1.image u.continuous
  have hY₂_c : IsCompact Y₂ := hY.1.image v.continuous
  have hu_fix : ∀ x ∈ X, ∀ n < N, (u x).val n = (u₀ x).val n :=
    fun x _ n hn => hu₁_fix (u₀ x) n hn
  have hv_fix : ∀ y ∈ Y, ∀ n < N, (v y).val n = (v₀ y).val n :=
    fun y _ n hn => hv₁_fix (v₀ y) n hn
  have htail_dist : ∀ (w : HilbertCube ≃ₜ HilbertCube),
      (∀ q, ∀ n < N, (w q).val n = q.val n) → ∀ q : HilbertCube, dist (w q) q < ε / 16 := by
    intro w hw q
    have h1 := qDist_tail_le (w q) q N
    have hzero : (∑ n ∈ Finset.range N, (2 : ℝ) ^ (-(n : ℤ)) * |(w q).val n - q.val n|) = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      rw [hw q n (Finset.mem_range.mp hn), sub_self, abs_zero, mul_zero]
    linarith
  have hv₀_symm_dist : ∀ q : HilbertCube, dist (v₀.symm q) q < ε / 16 := fun q => by
    have h := hv₀_dist (v₀.symm q)
    rw [v₀.apply_symm_apply, dist_comm] at h
    exact h.trans_le hη_ε
  have hu₁_symm_fix : ∀ q, ∀ n < N, (u₁.symm q).val n = q.val n := fun q n hn => by
    have := hu₁_fix (u₁.symm q) n hn
    rw [u₁.apply_symm_apply] at this
    exact this.symm
  have hv₁_symm_fix : ∀ q, ∀ n < N, (v₁.symm q).val n = q.val n := fun q n hn => by
    have := hv₁_fix (v₁.symm q) n hn
    rw [v₁.apply_symm_apply] at this
    exact this.symm
  have hu₁_inj' : Set.InjOn (fun q k => q.val (injIdx N true k)) X₂ := by
    have hX₂_eq : X₂ = u₁ '' (u₀ '' X) := by
      ext q; exact ⟨fun ⟨x, hx, hux⟩ => ⟨u₀ x, ⟨x, hx, rfl⟩, hux⟩,
        fun ⟨_, ⟨x, hx, rfl⟩, hu⟩ => ⟨x, hx, hu⟩⟩
    rwa [hX₂_eq]
  have hv₁_inj' : Set.InjOn (fun q k => q.val (injIdx N false k)) Y₂ := by
    have hY₂_eq : Y₂ = v₁ '' (v₀ '' Y) := by
      ext q; exact ⟨fun ⟨y, hy, hvy⟩ => ⟨v₀ y, ⟨y, hy, rfl⟩, hvy⟩,
        fun ⟨_, ⟨y, hy, rfl⟩, hv⟩ => ⟨y, hy, hv⟩⟩
    rwa [hY₂_eq]
  have hinj_false_eq_zero_true : ∀ k : ℕ, injIdx N false k = zeroIdx N true k := fun k => rfl
  have hisZero_false_not_true : ∀ n, isZeroCoord N false n → ¬ isZeroCoord N true n := fun n h => by
    dsimp [isZeroCoord] at h ⊢; omega
  let f'Fun : X₂ → Y₂ := fun a =>
    ⟨v (f ⟨u.symm a.1, by rcases a.2 with ⟨x, hx, hux⟩; rw [← hux, u.symm_apply_apply]; exact hx⟩).1,
      (f _).1, (f _).2, rfl⟩
  let f'Inv : Y₂ → X₂ := fun b =>
    ⟨u (f.symm ⟨v.symm b.1, by rcases b.2 with ⟨y, hy, hvy⟩; rw [← hvy, v.symm_apply_apply]; exact hy⟩).1,
      (f.symm _).1, (f.symm _).2, rfl⟩
  let f' : X₂ ≃ₜ Y₂ :=
    { toFun := f'Fun
      invFun := f'Inv
      left_inv := fun ⟨a, ha⟩ => by
        rcases ha with ⟨x, hx, rfl⟩
        ext1; change u (f.symm ⟨v.symm (v (f ⟨u.symm (u x), _⟩).1), _⟩).1 = u x
        simp [u.symm_apply_apply, v.symm_apply_apply]
      right_inv := fun ⟨b, hb⟩ => by
        rcases hb with ⟨y, hy, rfl⟩
        ext1; change v (f ⟨u.symm (u (f.symm ⟨v.symm (v y), _⟩).1), _⟩).1 = v y
        simp [u.symm_apply_apply, v.symm_apply_apply]
      continuous_toFun := by
        refine Continuous.subtype_mk (v.continuous.comp (continuous_subtype_val.comp (f.continuous.comp ?_))) _
        exact (u.symm.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := by
        refine Continuous.subtype_mk (u.continuous.comp (continuous_subtype_val.comp (f.symm.continuous.comp ?_))) _
        exact (v.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  have hf'_eq : ∀ (x : X), (f' ⟨u x.1, x.1, x.2, rfl⟩).1 = v (f x).1 := fun x => by
    dsimp [f', f'Fun]; congr 1
    exact congrArg (fun z : X => (f z).1) (Subtype.ext (u.symm_apply_apply x.1))
  have hf'_symm_eq : ∀ (x : X), (f'.symm ⟨v (f x).1, (f x).1, (f x).2, rfl⟩).1 = u x.1 := fun x => by
    have hpair : (⟨v (f x).1, (f x).1, (f x).2, rfl⟩ : Y₂) = f' ⟨u x.1, x.1, x.2, rfl⟩ :=
      Subtype.ext (hf'_eq x).symm
    rw [hpair, f'.symm_apply_apply]
  have hX₂_ne : X₂.Nonempty := ⟨u hXne.some, hXne.some, hXne.some_mem, rfl⟩
  have hY₂_ne : Y₂.Nonempty := ⟨v hYne.some, hYne.some, hYne.some_mem, rfl⟩
  have hX₂_int : ∀ a ∈ X₂, ∀ n : ℕ, |a.val n| < 1 := by
    rintro _ ⟨x, hx, rfl⟩ n; exact hu₁_int (u₀ x) ⟨x, hx, rfl⟩ n
  have hY₂_int : ∀ b ∈ Y₂, ∀ n : ℕ, |b.val n| < 1 := by
    rintro _ ⟨y, hy, rfl⟩ n; exact hv₁_int (v₀ y) ⟨y, hy, rfl⟩ n
  let SubQ := ℕ → Set.Icc (-1 : ℝ) 1
  let π_even : HilbertCube → SubQ := fun q k =>
    ⟨q.val (injIdx N true k), Set.mem_Icc.mpr (abs_le.mp (q.bound _))⟩
  let π_odd : HilbertCube → SubQ := fun q k =>
    ⟨q.val (injIdx N false k), Set.mem_Icc.mpr (abs_le.mp (q.bound _))⟩
  have hπ_even_cont : Continuous π_even := continuous_pi fun k =>
    (continuous_hilbertCube_coord (injIdx N true k)).subtype_mk _
  have hπ_odd_cont : Continuous π_odd := continuous_pi fun k =>
    (continuous_hilbertCube_coord (injIdx N false k)).subtype_mk _
  have hπ_even_inj : Set.InjOn π_even X₂ := fun q₁ hq₁ q₂ hq₂ heq =>
    hu₁_inj' hq₁ hq₂ (funext fun k => congrArg Subtype.val (congrFun heq k))
  have hπ_odd_inj : Set.InjOn π_odd Y₂ := fun q₁ hq₁ q₂ hq₂ heq =>
    hv₁_inj' hq₁ hq₂ (funext fun k => congrArg Subtype.val (congrFun heq k))
  -- T₁: moves oddTail (isZeroCoord N true), controlled by evenTail (π_even)
  have hr₁_ex : ∀ k : ℕ, ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ b ∈ Y₂, |b.val (zeroIdx N true k)| ≤ r := by
    intro k
    have hcont : Continuous (fun b : HilbertCube => |b.val (zeroIdx N true k)|) :=
      (continuous_hilbertCube_coord _).abs
    obtain ⟨b₀, hb₀, hmax⟩ := hY₂_c.exists_isMaxOn hY₂_ne hcont.continuousOn
    refine ⟨max (1 / 2 : ℝ) |b₀.val (zeroIdx N true k)|, lt_of_lt_of_le (by norm_num) (le_max_left _ _),
      max_lt (by norm_num) (hY₂_int b₀ hb₀ _), fun b hb => (hmax hb).trans (le_max_right _ _)⟩
  choose r₁ hr₁_pos hr₁_lt1 hr₁_bd using hr₁_ex
  have hψ₁_ex : ∀ k : ℕ, ∃ g : C(SubQ, ℝ),
      (∀ z, g z ∈ Set.Icc (-r₁ k) (r₁ k)) ∧
      (∀ a : X₂, g (π_even a.1) = (f' a).1.val (zeroIdx N true k)) := by
    intro k
    refine compactInjExtension hX₂_c hπ_even_cont hπ_even_inj
      ⟨fun a => (f' a).1.val (zeroIdx N true k),
        (continuous_hilbertCube_coord _).comp (continuous_subtype_val.comp f'.continuous)⟩
      (by linarith [hr₁_pos k]) ?_
    intro a; exact abs_le.mp (hr₁_bd k (f' a).1 (f' a).2)
  choose ψ₁ hψ₁_mem hψ₁_eq using hψ₁_ex
  let b₁_coef : ℕ → HilbertCube → ℝ := fun n q =>
    if isZeroCoord N true n then ψ₁ ((n - N) / 2) (π_even q) else 0
  have hb₁_cont : ∀ n, Continuous (b₁_coef n) := fun n => by
    dsimp [b₁_coef]; split_ifs
    · exact (ψ₁ _).continuous.comp hπ_even_cont
    · exact continuous_const
  have hb₁_bd : ∀ n q, |b₁_coef n q| < 1 := fun n q => by
    dsimp [b₁_coef]; split_ifs
    · exact (abs_le.mpr (hψ₁_mem _ (π_even q))).trans_lt (hr₁_lt1 _)
    · norm_num
  have hb₁_inv : ∀ n q₁ q₂, (∀ m, ¬ isZeroCoord N true m → q₁.val m = q₂.val m) →
      b₁_coef n q₁ = b₁_coef n q₂ := fun n q₁ q₂ hq => by
    dsimp [b₁_coef]; split_ifs
    · have heq : π_even q₁ = π_even q₂ := by
        ext k; exact hq (injIdx N true k) (not_isZeroCoord_injIdx N true k)
      rw [heq]
    · rfl
  let T₁ : HilbertCube ≃ₜ HilbertCube :=
    thetaShearHomeo (isZeroCoord N true) (fun _ _ => 0) b₁_coef
      (fun _ => continuous_const) hb₁_cont (fun _ _ => by norm_num) hb₁_bd
      (fun _ _ _ _ => rfl) hb₁_inv
  have hT₁_dist : ∀ q : HilbertCube, dist (T₁ q) q < ε / 16 :=
    htail_dist T₁ (fun q n hn => by
      have hnz : ¬ isZeroCoord N true n := fun h => by dsimp [isZeroCoord] at h; omega
      change (if isZeroCoord N true n then _ else q.val n) = q.val n; exact if_neg hnz)
  -- T₂: moves < N, controlled by oddTail (π_odd)
  have hr₂_ex : ∀ n : ℕ, ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      ∀ b ∈ Y₂, ∀ a ∈ X₂, |a.val n| ≤ r ∧ |b.val n| ≤ r := by
    intro n
    have hca : Continuous (fun a : HilbertCube => |a.val n|) := (continuous_hilbertCube_coord n).abs
    have hcb : Continuous (fun b : HilbertCube => |b.val n|) := (continuous_hilbertCube_coord n).abs
    obtain ⟨a₀, ha₀, hmax_a⟩ := hX₂_c.exists_isMaxOn hX₂_ne hca.continuousOn
    obtain ⟨b₀, hb₀, hmax_b⟩ := hY₂_c.exists_isMaxOn hY₂_ne hcb.continuousOn
    refine ⟨max (1 / 2 : ℝ) (max |a₀.val n| |b₀.val n|),
      lt_of_lt_of_le (by norm_num) (le_max_left _ _),
      max_lt (by norm_num) (max_lt (hX₂_int a₀ ha₀ n) (hY₂_int b₀ hb₀ n)), fun b hb a ha =>
      ⟨(hmax_a ha).trans ((le_max_left _ _).trans (le_max_right _ _)),
       (hmax_b hb).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩
  choose r₂ hr₂_pos hr₂_lt1 hr₂_bd using hr₂_ex
  have hy_diff_bd : ∀ (b : Y₂) (n : ℕ), n < N →
      |b.1.val n - (f'.symm b).1.val n| ≤ ε / 32 := by
    intro ⟨b, y, hy, hvy⟩ n hn
    set x : X := f.symm ⟨y, hy⟩
    have hfx : f x = ⟨y, hy⟩ := f.apply_symm_apply ⟨y, hy⟩
    have hbfx : b = v (f x).1 := by rw [hfx, ← hvy]
    have hinv_eq : (f'.symm ⟨b, y, hy, hvy⟩).1 = u x.1 := by
      have hb_eq : (⟨b, y, hy, hvy⟩ : Y₂) = ⟨v (f x).1, (f x).1, (f x).2, rfl⟩ := by
        ext1; exact hbfx
      rw [hb_eq, hf'_symm_eq x]
    rw [hinv_eq]
    change |b.val n - (u x.1).val n| ≤ ε / 32
    rw [← hvy]
    rw [hv_fix y hy n hn, hu_fix x.1 x.2 n hn]
    have h2n' : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ N :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn.le
    have hd1 : |(v₀ y).val n - y.val n| ≤ (2 : ℝ) ^ N * η := by
      have h1 := abs_coord_sub_le_dist (v₀ y) y n
      have h2 := mul_le_mul_of_nonneg_left (hv₀_dist y).le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)
      have h3 := mul_le_mul_of_nonneg_right h2n' hη0.le
      linarith
    have hd2 : |y.val n - x.1.val n| ≤ (2 : ℝ) ^ N * δ := by
      have h1 := abs_coord_sub_le_dist (f x) x.1 n
      have hfy : (f x).1 = y := congrArg Subtype.val hfx
      rw [hfy] at h1
      have h2 := mul_le_mul_of_nonneg_left (hf_dist x).le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)
      rw [hfy] at h2
      have h3 := mul_le_mul_of_nonneg_right h2n' hδ0.le
      linarith
    have hd3 : |x.1.val n - (u₀ x.1).val n| ≤ (2 : ℝ) ^ N * η := by
      have h1 := abs_coord_sub_le_dist (u₀ x.1) x.1 n
      rw [abs_sub_comm] at h1
      have h2 := mul_le_mul_of_nonneg_left (hu₀_dist x.1).le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)
      have h3 := mul_le_mul_of_nonneg_right h2n' hη0.le
      linarith
    have htr1 : |(v₀ y).val n - (u₀ x.1).val n| ≤
        |(v₀ y).val n - y.val n| + |y.val n - x.1.val n| + |x.1.val n - (u₀ x.1).val n| := by
      have ha1 := abs_add_le ((v₀ y).val n - y.val n) (y.val n - (u₀ x.1).val n)
      have ha2 := abs_add_le (y.val n - x.1.val n) (x.1.val n - (u₀ x.1).val n)
      rw [sub_add_sub_cancel] at ha1 ha2
      linarith
    have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    have hmul1 : (2 : ℝ) ^ N * η ≤ ε / 128 := by
      calc (2 : ℝ) ^ N * η ≤ (2 : ℝ) ^ N * (ε / (128 * (2 : ℝ) ^ N)) :=
            mul_le_mul_of_nonneg_left hη_pow h2N.le
        _ = ε / 128 := by field_simp [h2N.ne']
    have hmul2 : (2 : ℝ) ^ N * δ = ε / 128 := by
      dsimp [δ]; field_simp [h2N.ne']
    linarith
  have ha₂_ex : ∀ n : ℕ, ∃ a : C(SubQ, ℝ),
      (∀ z, a z ∈ Set.Icc (-r₂ n) (r₂ n)) ∧
      (∀ b : Y₂, a (π_odd b.1) = (f'.symm b).1.val n) := by
    intro n
    refine compactInjExtension hY₂_c hπ_odd_cont hπ_odd_inj
      ⟨fun b => (f'.symm b).1.val n,
        (continuous_hilbertCube_coord n).comp (continuous_subtype_val.comp f'.symm.continuous)⟩
      (by linarith [hr₂_pos n]) ?_
    intro b; exact abs_le.mp (hr₂_bd n b.1 b.2 (f'.symm b).1 (f'.symm b).2).1
  choose a₂ ha₂_mem ha₂_eq using ha₂_ex
  have hd₂_ex : ∀ n : ℕ, ∃ d : C(SubQ, ℝ),
      (∀ z, d z ∈ Set.Icc (-(if n < N then ε / 32 else 0)) (if n < N then ε / 32 else 0)) ∧
      (∀ b : Y₂, n < N → d (π_odd b.1) = b.1.val n - (f'.symm b).1.val n) := by
    intro n
    by_cases hn : n < N
    · obtain ⟨d, hd_mem, hd_eq⟩ := compactInjExtension hY₂_c hπ_odd_cont hπ_odd_inj
        ⟨fun b => b.1.val n - (f'.symm b).1.val n,
          ((continuous_hilbertCube_coord n).comp continuous_subtype_val).sub
            ((continuous_hilbertCube_coord n).comp (continuous_subtype_val.comp f'.symm.continuous))⟩
        (by linarith) (fun b => abs_le.mp (hy_diff_bd b n hn))
      refine ⟨d, fun z => by simpa [if_pos hn] using hd_mem z, fun b _ => hd_eq b⟩
    · refine ⟨ContinuousMap.const _ 0, fun z => by simp [if_neg hn], fun b h => (hn h).elim⟩
  choose d₂ hd₂_mem hd₂_eq using hd₂_ex
  let b₂_fun : ℕ → HilbertCube → ℝ := fun n q =>
    if n < N then max (-r₂ n) (min (r₂ n) (a₂ n (π_odd q) + d₂ n (π_odd q))) else 0
  let a₂_fun : ℕ → HilbertCube → ℝ := fun n q => if n < N then a₂ n (π_odd q) else 0
  have ha₂_cont : ∀ n, Continuous (a₂_fun n) := fun n => by
    dsimp [a₂_fun]; split_ifs
    · exact (a₂ n).continuous.comp hπ_odd_cont
    · exact continuous_const
  have hb₂_cont : ∀ n, Continuous (b₂_fun n) := fun n => by
    dsimp [b₂_fun]; split_ifs
    · exact continuous_const.max (continuous_const.min
        (((a₂ n).continuous.comp hπ_odd_cont).add ((d₂ n).continuous.comp hπ_odd_cont)))
    · exact continuous_const
  have ha₂_bd : ∀ n q, |a₂_fun n q| < 1 := fun n q => by
    dsimp [a₂_fun]; split_ifs
    · exact (abs_le.mpr (ha₂_mem n (π_odd q))).trans_lt (hr₂_lt1 n)
    · norm_num
  have hb₂_bd : ∀ n q, |b₂_fun n q| < 1 := fun n q => by
    dsimp [b₂_fun]; split_ifs
    · have h1 : -r₂ n ≤ max (-r₂ n) (min (r₂ n) (a₂ n (π_odd q) + d₂ n (π_odd q))) := le_max_left _ _
      have h2 : max (-r₂ n) (min (r₂ n) (a₂ n (π_odd q) + d₂ n (π_odd q))) ≤ r₂ n :=
        max_le (by linarith [hr₂_pos n]) (min_le_left _ _)
      exact (abs_le.mpr ⟨h1, h2⟩).trans_lt (hr₂_lt1 n)
    · norm_num
  have ha₂_inv : ∀ n q₁ q₂, (∀ m, ¬ m < N → q₁.val m = q₂.val m) → a₂_fun n q₁ = a₂_fun n q₂ :=
    fun n q₁ q₂ hq => by
      dsimp [a₂_fun]; split_ifs
      · have heq : π_odd q₁ = π_odd q₂ := by
          ext k; refine hq (injIdx N false k) ?_
          dsimp [injIdx]; omega
        rw [heq]
      · rfl
  have hb₂_inv : ∀ n q₁ q₂, (∀ m, ¬ m < N → q₁.val m = q₂.val m) → b₂_fun n q₁ = b₂_fun n q₂ :=
    fun n q₁ q₂ hq => by
      dsimp [b₂_fun]; split_ifs
      · have heq : π_odd q₁ = π_odd q₂ := by
          ext k; refine hq (injIdx N false k) ?_
          dsimp [injIdx]; omega
        rw [heq]
      · rfl
  let T₂ : HilbertCube ≃ₜ HilbertCube :=
    thetaShearHomeo (fun n => n < N) a₂_fun b₂_fun ha₂_cont hb₂_cont ha₂_bd hb₂_bd ha₂_inv hb₂_inv
  have hT₂_dist : ∀ q : HilbertCube, dist (T₂ q) q ≤ ε / 16 := by
    intro q
    have hle := qDist_le_sum_of_eq_ge (x := T₂ q) (y := q) (N := N) fun n hn => by
      change (if n < N then _ else q.val n) = q.val n; exact if_neg (not_lt.mpr hn)
    have hsum : (∑ n ∈ Finset.range N, (2 : ℝ) ^ (-(n : ℤ)) * |(T₂ q).val n - q.val n|) ≤
        ∑ n ∈ Finset.range N, (2 : ℝ) ^ (-(n : ℤ)) * (ε / 32) := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hlt : n < N := Finset.mem_range.mp hn
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hval : (T₂ q).val n = thetaFun (a₂_fun n q) (b₂_fun n q) (q.val n) := if_pos hlt
      rw [hval]
      have hth := abs_thetaFun_sub_le (b := b₂_fun n q) (ha₂_bd n q) (Set.mem_Icc.mpr (abs_le.mp (q.bound n)))
      have hdiff : |b₂_fun n q - a₂_fun n q| ≤ ε / 32 := by
        dsimp [a₂_fun, b₂_fun]; rw [if_pos hlt, if_pos hlt]
        have har : |a₂ n (π_odd q)| ≤ r₂ n := abs_le.mpr (ha₂_mem n (π_odd q))
        have hd : |d₂ n (π_odd q)| ≤ ε / 32 := by simpa [if_pos hlt] using abs_le.mpr (hd₂_mem n (π_odd q))
        exact abs_boxClamp_sub_le har hd (by linarith)
      exact hth.trans hdiff
    have hsum2 : (∑ n ∈ Finset.range N, (2 : ℝ) ^ (-(n : ℤ)) * (ε / 32)) ≤ ε / 16 := by
      rw [← Finset.sum_mul]
      calc (∑ n ∈ Finset.range N, (2 : ℝ) ^ (-(n : ℤ))) * (ε / 32)
          ≤ 2 * (ε / 32) := mul_le_mul_of_nonneg_right (sum_zpow_neg_le_two N) (by linarith)
        _ = ε / 16 := by ring
    exact hle.trans (hsum.trans hsum2)
  -- T₃: moves evenTail (isZeroCoord N false), controlled by oddTail (π_odd)
  have hr₃_ex : ∀ k : ℕ, ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ a ∈ X₂, |a.val (zeroIdx N false k)| ≤ r := by
    intro k
    have hcont : Continuous (fun a : HilbertCube => |a.val (zeroIdx N false k)|) :=
      (continuous_hilbertCube_coord _).abs
    obtain ⟨a₀, ha₀, hmax⟩ := hX₂_c.exists_isMaxOn hX₂_ne hcont.continuousOn
    refine ⟨max (1 / 2 : ℝ) |a₀.val (zeroIdx N false k)|, lt_of_lt_of_le (by norm_num) (le_max_left _ _),
      max_lt (by norm_num) (hX₂_int a₀ ha₀ _), fun a ha => (hmax ha).trans (le_max_right _ _)⟩
  choose r₃ hr₃_pos hr₃_lt1 hr₃_bd using hr₃_ex
  have hψ₃_ex : ∀ k : ℕ, ∃ g : C(SubQ, ℝ),
      (∀ z, g z ∈ Set.Icc (-r₃ k) (r₃ k)) ∧
      (∀ b : Y₂, g (π_odd b.1) = (f'.symm b).1.val (zeroIdx N false k)) := by
    intro k
    refine compactInjExtension hY₂_c hπ_odd_cont hπ_odd_inj
      ⟨fun b => (f'.symm b).1.val (zeroIdx N false k),
        (continuous_hilbertCube_coord _).comp (continuous_subtype_val.comp f'.symm.continuous)⟩
      (by linarith [hr₃_pos k]) ?_
    intro b; exact abs_le.mp (hr₃_bd k (f'.symm b).1 (f'.symm b).2)
  choose ψ₃ hψ₃_mem hψ₃_eq using hψ₃_ex
  let a₃_coef : ℕ → HilbertCube → ℝ := fun n q =>
    if isZeroCoord N false n then ψ₃ ((n - N) / 2) (π_odd q) else 0
  have ha₃_cont : ∀ n, Continuous (a₃_coef n) := fun n => by
    dsimp [a₃_coef]; split_ifs
    · exact (ψ₃ _).continuous.comp hπ_odd_cont
    · exact continuous_const
  have ha₃_bd : ∀ n q, |a₃_coef n q| < 1 := fun n q => by
    dsimp [a₃_coef]; split_ifs
    · exact (abs_le.mpr (hψ₃_mem _ (π_odd q))).trans_lt (hr₃_lt1 _)
    · norm_num
  have ha₃_inv : ∀ n q₁ q₂, (∀ m, ¬ isZeroCoord N false m → q₁.val m = q₂.val m) →
      a₃_coef n q₁ = a₃_coef n q₂ := fun n q₁ q₂ hq => by
    dsimp [a₃_coef]; split_ifs
    · have heq : π_odd q₁ = π_odd q₂ := by
        ext k; exact hq (injIdx N false k) (not_isZeroCoord_injIdx N false k)
      rw [heq]
    · rfl
  let T₃ : HilbertCube ≃ₜ HilbertCube :=
    thetaShearHomeo (isZeroCoord N false) a₃_coef (fun _ _ => 0) ha₃_cont
      (fun _ => continuous_const) ha₃_bd (fun _ _ => by norm_num) ha₃_inv (fun _ _ _ _ => rfl)
  have hT₃_dist : ∀ q : HilbertCube, dist (T₃ q) q < ε / 16 :=
    htail_dist T₃ (fun q n hn => by
      have hnz : ¬ isZeroCoord N false n := fun h => by dsimp [isZeroCoord] at h; omega
      change (if isZeroCoord N false n then _ else q.val n) = q.val n; exact if_neg hnz)
  let h : HilbertCube ≃ₜ HilbertCube := u.trans (T₁.trans (T₂.trans (T₃.trans v.symm)))
  refine ⟨h, fun x => ?_, fun q => ?_⟩
  · have hmain : T₃ (T₂ (T₁ (u x.1))) = v (f x).1 := by
      set ax := u x.1
      set byy := v (f x).1
      have hax_mem : ax ∈ X₂ := ⟨x.1, x.2, rfl⟩
      have hby_mem : byy ∈ Y₂ := ⟨(f x).1, (f x).2, rfl⟩
      have hf'_val : f' ⟨ax, hax_mem⟩ = ⟨byy, hby_mem⟩ := by
        ext1; exact hf'_eq x
      have hf'_symm_val : f'.symm ⟨byy, hby_mem⟩ = ⟨ax, hax_mem⟩ := by
        ext1; exact hf'_symm_eq x
      have hT₁_odd : ∀ k, (T₁ ax).val (injIdx N false k) = byy.val (injIdx N false k) := by
        intro k
        have hk_spec := isZeroCoord_zeroIdx N true k
        have hax_z : ax.val (zeroIdx N true k) = 0 := hu₁_zero (u₀ x.1) ⟨x.1, x.2, rfl⟩ k
        have hb_val : b₁_coef (zeroIdx N true k) ax = byy.val (zeroIdx N true k) := by
          dsimp [b₁_coef]; rw [if_pos hk_spec.1, hk_spec.2, hψ₁_eq k ⟨ax, hax_mem⟩, hf'_val]
        rw [hinj_false_eq_zero_true k]
        change (if isZeroCoord N true (zeroIdx N true k) then _ else _) = _
        rw [if_pos hk_spec.1, hb_val, hax_z]
        exact thetaFun_self 0 (byy.val (zeroIdx N true k)) (by norm_num)
      have hπ_odd_T₁ : π_odd (T₁ ax) = π_odd byy := by
        ext k; exact hT₁_odd k
      have hT₂_lt : ∀ n < N, (T₂ (T₁ ax)).val n = byy.val n := by
        intro n hn
        have hT₁_fix : (T₁ ax).val n = ax.val n := by
          have hnz : ¬ isZeroCoord N true n := fun hz => by dsimp [isZeroCoord] at hz; omega
          change (if isZeroCoord N true n then _ else ax.val n) = ax.val n; exact if_neg hnz
        have ha_eq : a₂_fun n (T₁ ax) = ax.val n := by
          dsimp [a₂_fun]; rw [if_pos hn, hπ_odd_T₁, ha₂_eq n ⟨byy, hby_mem⟩, hf'_symm_val]
        have hb_eq : b₂_fun n (T₁ ax) = byy.val n := by
          dsimp [b₂_fun]; rw [if_pos hn, hπ_odd_T₁, ha₂_eq n ⟨byy, hby_mem⟩,
            hd₂_eq n ⟨byy, hby_mem⟩ hn, hf'_symm_val]
          have heq1 : ax.val n + (byy.val n - ax.val n) = byy.val n := by ring
          rw [heq1]
          have hbd := abs_le.mp (hr₂_bd n byy hby_mem ax hax_mem).2
          rw [min_eq_right hbd.2, max_eq_right hbd.1]
        change (if n < N then _ else _) = byy.val n
        rw [if_pos hn, ha_eq, hb_eq, hT₁_fix]
        exact thetaFun_self (ax.val n) (byy.val n) (hX₂_int ax hax_mem n)
      apply HilbertCube.ext; intro n
      by_cases hn : n < N
      · have hnz : ¬ isZeroCoord N false n := fun hz => by dsimp [isZeroCoord] at hz; omega
        change (if isZeroCoord N false n then _ else (T₂ (T₁ ax)).val n) = byy.val n
        rw [if_neg hnz, hT₂_lt n hn]
      · by_cases hiz : isZeroCoord N false n
        · set k := (n - N) / 2
          have hk_eq : zeroIdx N false k = n := by
            dsimp [isZeroCoord, zeroIdx] at hiz ⊢; omega
          have hT₂_ge : (T₂ (T₁ ax)).val n = (T₁ ax).val n := by
            change (if n < N then _ else _) = _; exact if_neg hn
          have hT₁_ge : (T₁ ax).val n = ax.val n := by
            change (if isZeroCoord N true n then _ else ax.val n) = ax.val n
            exact if_neg (hisZero_false_not_true n hiz)
          have hπ_odd_T₂ : π_odd (T₂ (T₁ ax)) = π_odd byy := by
            ext m
            have hT₂_m : (T₂ (T₁ ax)).val (injIdx N false m) = (T₁ ax).val (injIdx N false m) := by
              change (if injIdx N false m < N then _ else _) = _
              exact if_neg (by dsimp [injIdx]; omega)
            change (T₂ (T₁ ax)).val (injIdx N false m) = byy.val (injIdx N false m)
            rw [hT₂_m]; exact hT₁_odd m
          have ha₃_eq : a₃_coef n (T₂ (T₁ ax)) = ax.val n := by
            dsimp [a₃_coef]; rw [if_pos hiz, hπ_odd_T₂, hψ₃_eq k ⟨byy, hby_mem⟩, hk_eq, hf'_symm_val]
          have hzero : (T₃ (T₂ (T₁ ax))).val n = 0 := by
            change (if isZeroCoord N false n then _ else _) = 0
            rw [if_pos hiz, ha₃_eq, hT₂_ge, hT₁_ge]
            exact thetaFun_self _ _ (hX₂_int ax hax_mem n)
          have hby_z : byy.val n = 0 := by
            rw [← hk_eq]; exact hv₁_zero (v₀ (f x).1) ⟨(f x).1, (f x).2, rfl⟩ k
          rw [hzero, hby_z]
        · have hk_spec : injIdx N false ((n - N) / 2) = n := by
            dsimp [isZeroCoord, injIdx] at hiz ⊢; omega
          have hT₂_ge : (T₂ (T₁ ax)).val n = (T₁ ax).val n := by
            change (if n < N then _ else _) = _; exact if_neg hn
          change (if isZeroCoord N false n then _ else (T₂ (T₁ ax)).val n) = byy.val n
          rw [if_neg hiz, hT₂_ge, ← hk_spec, hT₁_odd ((n - N) / 2)]
    change v.symm (T₃ (T₂ (T₁ (u x.1)))) = (f x).1
    rw [hmain, v.symm_apply_apply]
  · change dist (v₀.symm (v₁.symm (T₃ (T₂ (T₁ (u₁ (u₀ q))))))) q < ε
    have hv₁s := htail_dist v₁.symm hv₁_symm_fix
    have hu₁d := htail_dist u₁ hu₁_fix
    have d1 : dist (u₀ q) q < ε / 16 := (hu₀_dist q).trans_le hη_ε
    have d2 : dist (u₁ (u₀ q)) (u₀ q) < ε / 16 := hu₁d (u₀ q)
    have d3 : dist (T₁ (u₁ (u₀ q))) (u₁ (u₀ q)) < ε / 16 := hT₁_dist _
    have d4 : dist (T₂ (T₁ (u₁ (u₀ q)))) (T₁ (u₁ (u₀ q))) ≤ ε / 16 := hT₂_dist _
    have d5 : dist (T₃ (T₂ (T₁ (u₁ (u₀ q))))) (T₂ (T₁ (u₁ (u₀ q)))) < ε / 16 := hT₃_dist _
    have d6 : dist (v₁.symm (T₃ (T₂ (T₁ (u₁ (u₀ q)))))) (T₃ (T₂ (T₁ (u₁ (u₀ q))))) < ε / 16 := hv₁s _
    have d7 : dist (v₀.symm (v₁.symm (T₃ (T₂ (T₁ (u₁ (u₀ q)))))))
        (v₁.symm (T₃ (T₂ (T₁ (u₁ (u₀ q)))))) < ε / 16 := hv₀_symm_dist _
    linarith [
      dist_triangle (v₀.symm (v₁.symm (T₃ (T₂ (T₁ (u₁ (u₀ q)))))))
        (v₁.symm (T₃ (T₂ (T₁ (u₁ (u₀ q)))))) q,
      dist_triangle (v₁.symm (T₃ (T₂ (T₁ (u₁ (u₀ q))))))
        (T₃ (T₂ (T₁ (u₁ (u₀ q))))) q,
      dist_triangle (T₃ (T₂ (T₁ (u₁ (u₀ q)))))
        (T₂ (T₁ (u₁ (u₀ q)))) q,
      dist_triangle (T₂ (T₁ (u₁ (u₀ q))))
        (T₁ (u₁ (u₀ q))) q,
      dist_triangle (T₁ (u₁ (u₀ q)))
        (u₁ (u₀ q)) q,
      dist_triangle (u₁ (u₀ q))
        (u₀ q) q]

end PseudoInteriorFlattenAndEET

end Module7

-- Module 8: Cap-Set Uniqueness, L2 shift equivalence, and Top-Level Banach Sphere Homeomorphism
-- Adapted from axiom-free PaperLib patterns (CapSetUniqueness.BackForthState / backForth_halfStep)
-- combined with Bartle-Graves splitting (Module 4), Coordinate Kadec norm (Module 5),
-- Keller theorem (Module 6), and Estimated Extension Theorem (Module 7).
section Module8

private lemma seq_uniform_limit {X : Type*} [MetricSpace X] [CompactSpace X]
    (u : ℕ → X → X) (hu_cont : ∀ n, Continuous (u n))
    (hu_step : ∀ n x, dist (u (n + 1) x) (u n x) ≤ (1 / 2 : ℝ) ^ n) :
    ∃ f : X → X, Continuous f ∧
      (∀ x, Filter.Tendsto (fun n => u n x) Filter.atTop (nhds (f x))) ∧
      (∀ n x, dist (u n x) (f x) ≤ 2 * (1 / 2 : ℝ) ^ n) := by
  have hcauchy : ∀ x : X, CauchySeq (fun n => u n x) := fun x =>
    cauchySeq_of_dist_le_of_summable (fun n => (1 / 2 : ℝ) ^ n)
      (fun n => by rw [dist_comm]; exact hu_step n x) summable_geometric_two
  choose f _ hf_tend using fun x =>
    cauchySeq_tendsto_of_isComplete isCompact_univ.isComplete (fun _ => Set.mem_univ _) (hcauchy x)
  have hbound : ∀ (N : ℕ) (x : X), dist (u N x) (f x) ≤ 2 * (1 / 2 : ℝ) ^ N := fun N x => by
    have hsum : ∀ d : ℕ, dist (u N x) (u (N + d) x) ≤ 2 * (1 / 2 : ℝ) ^ N := fun d => by
      have h1 : dist (u N x) (u (N + d) x) ≤ ∑ k ∈ Finset.range d, (1 / 2 : ℝ) ^ (N + k) := by
        induction d with
        | zero => simp
        | succ d ih =>
          have hs := hu_step (N + d) x
          rw [Nat.add_assoc, dist_comm] at hs
          have htr := dist_triangle (u N x) (u (N + d) x) (u (N + (d + 1)) x)
          rw [Finset.sum_range_succ]; linarith
      refine h1.trans ?_
      calc ∑ k ∈ Finset.range d, (1 / 2 : ℝ) ^ (N + k)
          = (1 / 2 : ℝ) ^ N * ∑ k ∈ Finset.range d, (1 / 2 : ℝ) ^ k := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => pow_add _ _ _
        _ ≤ (1 / 2 : ℝ) ^ N * 2 := mul_le_mul_of_nonneg_left
            ((summable_geometric_two.sum_le_tsum (Finset.range d) (fun _ _ => by positivity)).trans_eq
              tsum_geometric_two) (by positivity)
        _ = 2 * (1 / 2 : ℝ) ^ N := by ring
    have hsh : Filter.Tendsto (fun d => dist (u N x) (u (N + d) x)) Filter.atTop (nhds (dist (u N x) (f x))) :=
      (continuous_const.dist continuous_id).continuousAt.tendsto.comp
        ((hf_tend x).comp ((Filter.tendsto_add_atTop_nat N).congr fun a => Nat.add_comm a N))
    exact le_of_tendsto hsh (Filter.Eventually.of_forall hsum)
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x; rw [Metric.continuousAt_iff]; intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε (by norm_num : (0 : ℝ) < 7))
      (by norm_num : (1 / 2 : ℝ) < 1)
    have htail : 2 * (1 / 2 : ℝ) ^ N < ε / 3 := by linarith
    obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp (hu_cont N).continuousAt (ε / 3) (by positivity)
    refine ⟨δ, hδ0, fun {y} hy => ?_⟩
    have d1 : dist (f y) (u N y) ≤ 2 * (1 / 2 : ℝ) ^ N := by rw [dist_comm]; exact hbound N y
    have d2 : dist (u N y) (u N x) < ε / 3 := hδ hy
    have d3 : dist (u N x) (f x) ≤ 2 * (1 / 2 : ℝ) ^ N := hbound N x
    linarith [dist_triangle (f y) (u N y) (f x), dist_triangle (u N y) (u N x) (f x)]
  exact ⟨f, hf_cont, hf_tend, hbound⟩

private lemma limit_inv_aux {X : Type*} [MetricSpace X]
    (u v : ℕ → X → X) (huv : ∀ n x, v n (u n x) = x)
    (f g : X → X) (hg_cont : Continuous g)
    (hf_tend : ∀ x, Filter.Tendsto (fun n => u n x) Filter.atTop (nhds (f x)))
    (hg_bd : ∀ n x, dist (v n x) (g x) ≤ 2 * (1 / 2 : ℝ) ^ n) (q : X) :
    g (f q) = q := by
  rw [← dist_eq_zero]; refine le_antisymm ?_ dist_nonneg
  have hle : ∀ N : ℕ, dist (g (f q)) q ≤ dist (g (f q)) (g (u N q)) + 2 * (1 / 2 : ℝ) ^ N := fun N => by
    have htri := dist_triangle (g (f q)) (g (u N q)) q
    have hsymm : dist (g (u N q)) q ≤ 2 * (1 / 2 : ℝ) ^ N := by
      calc dist (g (u N q)) q = dist (g (u N q)) (v N (u N q)) := by rw [huv]
        _ = dist (v N (u N q)) (g (u N q)) := dist_comm _ _
        _ ≤ 2 * (1 / 2 : ℝ) ^ N := hg_bd N (u N q)
    linarith
  have ht1 : Filter.Tendsto (fun N => dist (g (f q)) (g (u N q))) Filter.atTop (nhds 0) := by
    have hcg : Continuous (fun z : X => dist (g (f q)) (g z)) := Continuous.dist continuous_const hg_cont
    have ht : Filter.Tendsto (fun N => dist (g (f q)) (g (u N q))) Filter.atTop (nhds (dist (g (f q)) (g (f q)))) :=
      hcg.continuousAt.tendsto.comp (hf_tend q)
    simpa [dist_self] using ht
  have ht2 : Filter.Tendsto (fun N : ℕ => 2 * (1 / 2 : ℝ) ^ N) Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  have hzero : dist (g (f q)) q ≤ 0 + 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds (ht1.add ht2) (Filter.Eventually.of_forall hle)
  simpa using hzero

private lemma exists_uniformLimit_homeo (H : ℕ → HilbertCube ≃ₜ HilbertCube)
    (h_fwd : ∀ n q, dist (H (n + 1) q) (H n q) ≤ (1 / 2 : ℝ) ^ n)
    (h_inv : ∀ n q, dist ((H (n + 1)).symm q) ((H n).symm q) ≤ (1 / 2 : ℝ) ^ n) :
    ∃ L : HilbertCube ≃ₜ HilbertCube,
      (∀ q, Filter.Tendsto (fun n => H n q) Filter.atTop (nhds (L q))) ∧
      (∀ q, Filter.Tendsto (fun n => (H n).symm q) Filter.atTop (nhds (L.symm q))) := by
  obtain ⟨f, hf_cont, hf_tend, hf_bd⟩ := seq_uniform_limit (fun n q => H n q) (fun n => (H n).continuous) h_fwd
  obtain ⟨g, hg_cont, hg_tend, hg_bd⟩ := seq_uniform_limit (fun n q => (H n).symm q) (fun n => (H n).symm.continuous) h_inv
  have hgf := limit_inv_aux (fun n q => H n q) (fun n q => (H n).symm q) (fun n q => (H n).symm_apply_apply q) f g hg_cont hf_tend hg_bd
  have hfg := limit_inv_aux (fun n q => (H n).symm q) (fun n q => H n q) (fun n q => (H n).apply_symm_apply q) g f hf_cont hg_tend hf_bd
  exact ⟨⟨⟨f, g, hgf, hfg⟩, hf_cont, hg_cont⟩, hf_tend, hg_tend⟩

private lemma isCompactZSet_biUnion {X : Type*} [MetricSpace X] [CompactSpace X]
    {ι : Type*} (s : Finset ι) (f : ι → Set X) (hf : ∀ i ∈ s, IsCompactZSet (f i)) :
    IsCompactZSet (⋃ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsCompactZSet.empty X
  | @insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact IsCompactZSet.union (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

def IsQCapSet (M : Set HilbertCube) : Prop :=
  (∃ A : ℕ → Set HilbertCube, (∀ n, IsCompactZSet (A n)) ∧ M = ⋃ n, A n) ∧
  (∀ {X K : Set HilbertCube}, IsCompactZSet X → IsCompact K → K ⊆ X → K ⊆ M →
    ∀ ε > 0, ∃ Y : Set HilbertCube, IsCompactZSet Y ∧ Y ⊆ M ∧
      ∃ e : X ≃ₜ Y, (∀ x : X, x.1 ∈ K → (e x).1 = x.1) ∧ (∀ x : X, dist (e x).1 x.1 < ε))

private lemma bfHalfStep {M₂ : Set HilbertCube} (hM₂ : IsQCapSet M₂)
    {X Z : Set HilbertCube} (hX : IsCompactZSet X) (hZ : IsCompactZSet Z)
    (hZM₂ : Z ⊆ M₂) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : HilbertCube ≃ₜ HilbertCube, (∀ z ∈ Z, h z = z) ∧ h '' X ⊆ M₂ ∧ (∀ q : HilbertCube, dist (h q) q < ε) := by
  obtain ⟨δ, hδ0, hEET⟩ := estimated_extension_theorem hε
  have hXZ : IsCompactZSet (X ∪ Z) := hX.union hZ
  obtain ⟨Y, hY, hYM₂, e, he_fix, he_dist⟩ := hM₂.2 hXZ hZ.1 Set.subset_union_right hZM₂ δ hδ0
  obtain ⟨h, hh_ext, hh_dist⟩ := hEET hXZ hY e he_dist
  refine ⟨h, fun z hz => ?_, ?_, hh_dist⟩
  · rw [hh_ext ⟨z, Or.inr hz⟩]; exact he_fix ⟨z, Or.inr hz⟩ hz
  · rintro _ ⟨x, hx, rfl⟩; rw [hh_ext ⟨x, Or.inl hx⟩]; exact hYM₂ (e ⟨x, Or.inl hx⟩).2

private structure BFState (A B : ℕ → Set HilbertCube) (M₁ M₂ : Set HilbertCube) (n : ℕ) where
  H : HilbertCube ≃ₜ HilbertCube
  hF : ∀ k, k < (n + 1) / 2 → H '' A k ⊆ M₂
  hB : ∀ k, k < n / 2 → H.symm '' B k ⊆ M₁

private def bfStep {M₁ M₂ : Set HilbertCube} (hM₁ : IsQCapSet M₁) (hM₂ : IsQCapSet M₂)
    (A B : ℕ → Set HilbertCube) (hA : ∀ k, IsCompactZSet (A k)) (hB : ∀ k, IsCompactZSet (B k))
    (hA_sub : ∀ k, A k ⊆ M₁) (hB_sub : ∀ k, B k ⊆ M₂) (n : ℕ) (s : BFState A B M₁ M₂ n) :
    { s' : BFState A B M₁ M₂ (n + 1) //
      (∀ q, dist (s'.H q) (s.H q) ≤ (1 / 2 : ℝ) ^ n) ∧
      (∀ q, dist (s'.H.symm q) (s.H.symm q) ≤ (1 / 2 : ℝ) ^ n) ∧
      (∀ k, k < (n + 1) / 2 → ∀ x ∈ A k, s'.H x = s.H x) ∧
      (∀ k, k < n / 2 → ∀ y ∈ B k, s'.H.symm y = s.H.symm y) } := by
  have huc_inv : UniformContinuous s.H.symm := CompactSpace.uniformContinuous_of_continuous s.H.symm.continuous
  let hδ_ex := Metric.uniformContinuous_iff.mp huc_inv ((1 / 2 : ℝ) ^ n) (by positivity)
  let δ := hδ_ex.choose; have hδ0 : 0 < δ := hδ_ex.choose_spec.1; have hδ := hδ_ex.choose_spec.2
  let η : ℝ := min ((1 / 2 : ℝ) ^ n) δ
  have hη0 : 0 < η := lt_min (by positivity) hδ0
  let Z : Set HilbertCube := (⋃ k ∈ Finset.range ((n + 1) / 2), s.H '' A k) ∪ (⋃ k ∈ Finset.range (n / 2), B k)
  have hZ : IsCompactZSet Z := IsCompactZSet.union
    (isCompactZSet_biUnion _ _ fun k _ => (hA k).image_homeomorph s.H)
    (isCompactZSet_biUnion _ _ fun k _ => hB k)
  have hZM₂ : Z ⊆ M₂ := by
    rintro z (hzA | hzB)
    · rw [Set.mem_iUnion₂] at hzA; obtain ⟨k, hk, hzk⟩ := hzA; exact s.hF k (Finset.mem_range.mp hk) hzk
    · rw [Set.mem_iUnion₂] at hzB; obtain ⟨k, _, hzk⟩ := hzB; exact hB_sub k hzk
  let m := n / 2
  by_cases hpar : n % 2 = 0
  · let hh_ex := bfHalfStep hM₂ ((hA m).image_homeomorph s.H) hZ hZM₂ hη0
    let h := hh_ex.choose
    have hh_fix := hh_ex.choose_spec.1; have hh_img := hh_ex.choose_spec.2.1; have hh_dist := hh_ex.choose_spec.2.2
    let H' : HilbertCube ≃ₜ HilbertCube := s.H.trans h
    have hfixA : ∀ k, k < (n + 1) / 2 → ∀ x ∈ A k, H' x = s.H x := fun k hk x hx =>
      hh_fix (s.H x) (Or.inl (Set.mem_biUnion (Finset.mem_range.mpr hk) ⟨x, hx, rfl⟩))
    have hfixB : ∀ k, k < n / 2 → ∀ y ∈ B k, H'.symm y = s.H.symm y := fun k hk y hy => by
      have hhy : h y = y := hh_fix y (Or.inr (Set.mem_biUnion (Finset.mem_range.mpr hk) hy))
      have hsy : h.symm y = y := h.injective (by simpa using hhy.symm)
      change s.H.symm (h.symm y) = s.H.symm y; rw [hsy]
    have hF' : ∀ k, k < (n + 1 + 1) / 2 → H' '' A k ⊆ M₂ := by
      intro k hk; rintro _ ⟨x, hx, rfl⟩
      by_cases hk_lt : k < m
      · rw [hfixA k (by omega) x hx]; exact s.hF k (by omega) ⟨x, hx, rfl⟩
      · have hkeq : k = m := by omega
        subst hkeq; exact hh_img ⟨s.H x, ⟨x, hx, rfl⟩, rfl⟩
    have hB' : ∀ k, k < (n + 1) / 2 → H'.symm '' B k ⊆ M₁ := by
      intro k hk; rintro _ ⟨y, hy, rfl⟩
      rw [hfixB k (by omega) y hy]; exact s.hB k (by omega) ⟨y, hy, rfl⟩
    refine ⟨⟨H', hF', hB'⟩, fun q => ((hh_dist (s.H q)).le).trans (min_le_left _ _), fun q => ?_, hfixA, hfixB⟩
    have hq_dist : dist (h.symm q) q < δ := by
      have h1 := hh_dist (h.symm q); rw [h.apply_symm_apply, dist_comm] at h1
      exact h1.trans_le (min_le_right _ _)
    exact (hδ hq_dist).le
  · have huc_H : UniformContinuous s.H := CompactSpace.uniformContinuous_of_continuous s.H.continuous
    let hδ₁_ex := Metric.uniformContinuous_iff.mp huc_H η hη0
    let δ₁ := hδ₁_ex.choose; have hδ₁0 : 0 < δ₁ := hδ₁_ex.choose_spec.1; have hδ₁ := hδ₁_ex.choose_spec.2
    let η₁ : ℝ := min ((1 / 2 : ℝ) ^ n) δ₁
    have hη₁0 : 0 < η₁ := lt_min (by positivity) hδ₁0
    let Z₁ : Set HilbertCube := s.H.symm '' Z
    have hZ₁ : IsCompactZSet Z₁ := hZ.image_homeomorph s.H.symm
    have hZ₁M₁ : Z₁ ⊆ M₁ := by
      rintro _ ⟨z, hzA | hzB, rfl⟩
      · rw [Set.mem_iUnion₂] at hzA; obtain ⟨k, _, x, hx, rfl⟩ := hzA
        rw [s.H.symm_apply_apply]; exact hA_sub k hx
      · rw [Set.mem_iUnion₂] at hzB; obtain ⟨k, hk, hzk⟩ := hzB
        exact s.hB k (Finset.mem_range.mp hk) ⟨z, hzk, rfl⟩
    let hh₁_ex := bfHalfStep hM₁ ((hB m).image_homeomorph s.H.symm) hZ₁ hZ₁M₁ hη₁0
    let h₁ := hh₁_ex.choose
    have hh₁_fix := hh₁_ex.choose_spec.1; have hh₁_img := hh₁_ex.choose_spec.2.1; have hh₁_dist := hh₁_ex.choose_spec.2.2
    let h : HilbertCube ≃ₜ HilbertCube := s.H.symm.trans (h₁.symm.trans s.H)
    let H' : HilbertCube ≃ₜ HilbertCube := s.H.trans h
    have hH'_symm : ∀ q, H'.symm q = h₁ (s.H.symm q) := fun q => by
      show s.H.symm (s.H (h₁ (s.H.symm q))) = h₁ (s.H.symm q)
      rw [s.H.symm_apply_apply]
    have hfixZ : ∀ z ∈ Z, h z = z := fun z hz => by
      have h1z : h₁ (s.H.symm z) = s.H.symm z := hh₁_fix (s.H.symm z) ⟨z, hz, rfl⟩
      have h1sz : h₁.symm (s.H.symm z) = s.H.symm z := h₁.injective (by simpa using h1z.symm)
      change s.H (h₁.symm (s.H.symm z)) = z; rw [h1sz, s.H.apply_symm_apply]
    have hfixA : ∀ k, k < (n + 1) / 2 → ∀ x ∈ A k, H' x = s.H x := fun k hk x hx =>
      hfixZ (s.H x) (Or.inl (Set.mem_biUnion (Finset.mem_range.mpr hk) ⟨x, hx, rfl⟩))
    have hfixB : ∀ k, k < n / 2 → ∀ y ∈ B k, H'.symm y = s.H.symm y := fun k hk y hy => by
      rw [hH'_symm y]; exact hh₁_fix (s.H.symm y) ⟨y, Or.inr (Set.mem_biUnion (Finset.mem_range.mpr hk) hy), rfl⟩
    have hF' : ∀ k, k < (n + 1 + 1) / 2 → H' '' A k ⊆ M₂ := by
      intro k hk; rintro _ ⟨x, hx, rfl⟩
      rw [hfixA k (by omega) x hx]; exact s.hF k (by omega) ⟨x, hx, rfl⟩
    have hB' : ∀ k, k < (n + 1) / 2 → H'.symm '' B k ⊆ M₁ := by
      intro k hk; rintro _ ⟨y, hy, rfl⟩
      by_cases hk_lt : k < n / 2
      · rw [hfixB k hk_lt y hy]; exact s.hB k hk_lt ⟨y, hy, rfl⟩
      · have hkeq : k = m := by omega
        subst hkeq; rw [hH'_symm y]; exact hh₁_img ⟨s.H.symm y, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨⟨H', hF', hB'⟩, fun q => ?_, fun q => ?_, hfixA, hfixB⟩
    · have h1 : dist (h₁.symm (s.H.symm (s.H q))) (s.H.symm (s.H q)) < δ₁ := by
        have h' := hh₁_dist (h₁.symm (s.H.symm (s.H q)))
        rw [h₁.apply_symm_apply, dist_comm] at h'; exact h'.trans_le (min_le_right _ _)
      have h2 := hδ₁ h1; rw [s.H.apply_symm_apply] at h2; exact h2.le.trans (min_le_left _ _)
    · rw [hH'_symm q]; exact (hh₁_dist (s.H.symm q)).le.trans (min_le_left _ _)

private def bfRec {M₁ M₂ : Set HilbertCube} (hM₁ : IsQCapSet M₁) (hM₂ : IsQCapSet M₂)
    (A B : ℕ → Set HilbertCube) (hA : ∀ k, IsCompactZSet (A k)) (hB : ∀ k, IsCompactZSet (B k))
    (hA_sub : ∀ k, A k ⊆ M₁) (hB_sub : ∀ k, B k ⊆ M₂) :
    (n : ℕ) → Σ _s : BFState A B M₁ M₂ n, PLift True
  | 0 => ⟨⟨Homeomorph.refl HilbertCube, fun k hk => by omega, fun k hk => by omega⟩, ⟨trivial⟩⟩
  | n + 1 => ⟨(bfStep hM₁ hM₂ A B hA hB hA_sub hB_sub n (bfRec hM₁ hM₂ A B hA hB hA_sub hB_sub n).1).1, ⟨trivial⟩⟩

theorem isPairHomeomorphic_of_isQCapSet {M₁ M₂ : Set HilbertCube}
    (hM₁ : IsQCapSet M₁) (hM₂ : IsQCapSet M₂) :
    ∃ H : HilbertCube ≃ₜ HilbertCube, H '' M₁ = M₂ := by
  obtain ⟨A, hA, hM₁_eq⟩ := hM₁.1
  obtain ⟨B, hB, hM₂_eq⟩ := hM₂.1
  have hA_sub : ∀ k, A k ⊆ M₁ := fun k _ hx => by rw [hM₁_eq]; exact Set.mem_iUnion.mpr ⟨k, hx⟩
  have hB_sub : ∀ k, B k ⊆ M₂ := fun k _ hx => by rw [hM₂_eq]; exact Set.mem_iUnion.mpr ⟨k, hx⟩
  let s : (n : ℕ) → BFState A B M₁ M₂ n := fun n => (bfRec hM₁ hM₂ A B hA hB hA_sub hB_sub n).1
  have hstep : ∀ n,
      (∀ q, dist ((s (n + 1)).H q) ((s n).H q) ≤ (1 / 2 : ℝ) ^ n) ∧
      (∀ q, dist ((s (n + 1)).H.symm q) ((s n).H.symm q) ≤ (1 / 2 : ℝ) ^ n) ∧
      (∀ k, k < (n + 1) / 2 → ∀ x ∈ A k, (s (n + 1)).H x = (s n).H x) ∧
      (∀ k, k < n / 2 → ∀ y ∈ B k, (s (n + 1)).H.symm y = (s n).H.symm y) :=
    fun n => (bfStep hM₁ hM₂ A B hA hB hA_sub hB_sub n (s n)).2
  obtain ⟨L, hL_tend, hLs_tend⟩ := exists_uniformLimit_homeo (fun n => (s n).H) (fun n => (hstep n).1) (fun n => (hstep n).2.1)
  have hfwd : ∀ k (x : HilbertCube), x ∈ A k → L x ∈ M₂ := fun k x hx => by
    have hconst : ∀ d : ℕ, (s (2 * k + 1 + d)).H x = (s (2 * k + 1)).H x := fun d => by
      induction d with
      | zero => rfl
      | succ d ih => rw [← ih, ← Nat.add_assoc]; exact (hstep (2 * k + 1 + d)).2.2.1 k (by omega) x hx
    have hLim : Filter.Tendsto (fun _ : ℕ => (s (2 * k + 1)).H x) Filter.atTop (nhds (L x)) :=
      ((hL_tend x).comp ((Filter.tendsto_add_atTop_nat (2 * k + 1)).congr fun a => Nat.add_comm a _)).congr hconst
    rw [tendsto_nhds_unique hLim tendsto_const_nhds]
    exact (s (2 * k + 1)).hF k (by omega) ⟨x, hx, rfl⟩
  have hbwd : ∀ k (y : HilbertCube), y ∈ B k → L.symm y ∈ M₁ := fun k y hy => by
    have hconst : ∀ d : ℕ, (s (2 * k + 2 + d)).H.symm y = (s (2 * k + 2)).H.symm y := fun d => by
      induction d with
      | zero => rfl
      | succ d ih => rw [← ih, ← Nat.add_assoc]; exact (hstep (2 * k + 2 + d)).2.2.2 k (by omega) y hy
    have hLim : Filter.Tendsto (fun _ : ℕ => (s (2 * k + 2)).H.symm y) Filter.atTop (nhds (L.symm y)) :=
      ((hLs_tend y).comp ((Filter.tendsto_add_atTop_nat (2 * k + 2)).congr fun a => Nat.add_comm a _)).congr hconst
    rw [tendsto_nhds_unique hLim tendsto_const_nhds]
    exact (s (2 * k + 2)).hB k (by omega) ⟨y, hy, rfl⟩
  refine ⟨L, Set.ext fun y => ?_⟩
  constructor
  · rintro ⟨x, hx, rfl⟩; rw [hM₁_eq, Set.mem_iUnion] at hx; obtain ⟨k, hxk⟩ := hx; exact hfwd k x hxk
  · intro hy; rw [hM₂_eq, Set.mem_iUnion] at hy; obtain ⟨k, hyk⟩ := hy; exact ⟨L.symm y, hbwd k y hyk, L.apply_symm_apply y⟩

private lemma isCompactZSet_of_subset_kadecComplement {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (b : BasicSeq E) (Φ : K_Y b ≃ₜ HilbertCube)
    {C : Set HilbertCube} (hC_comp : IsCompact C)
    (hC_sub : C ⊆ Φ '' { x : K_Y b | x.1 ∉ S_img b }) :
    IsCompactZSet C := by
  refine ⟨hC_comp, fun ε hε => ?_⟩
  haveI : CompactSpace (K_Y b) := isCompact_iff_compactSpace.mp (isCompact_K_Y b)
  have huc : UniformContinuous Φ := CompactSpace.uniformContinuous_of_continuous Φ.continuous
  obtain ⟨δ, hδ0, hδ⟩ := Metric.uniformContinuous_iff.mp huc ε hε
  obtain ⟨f₀, hf₀_cont, hf₀_img, hf₀_dist⟩ := K_Y_approx_into_S_img b hδ0
  refine ⟨fun q => Φ (f₀ (Φ.symm q)), Φ.continuous.comp (hf₀_cont.comp Φ.symm.continuous), fun q => ?_, ?_⟩
  · simpa [Φ.apply_symm_apply] using hδ (hf₀_dist (Φ.symm q))
  · rw [Set.disjoint_left]; rintro _ ⟨q, rfl⟩ hqC
    obtain ⟨x, hx, hxq⟩ := hC_sub hqC
    exact hx ((Φ.injective hxq.symm) ▸ hf₀_img (Φ.symm q))

private lemma dist_qSmul_le {r : ℝ} (hr1 : r ≤ 1) (hr : |r| ≤ 1) (x : HilbertCube) :
    dist (qSmul r hr x) x ≤ 2 * (1 - r) := by
  change qDist (qSmul r hr x) x ≤ 2 * (1 - r)
  unfold qDist
  have hsum : Summable (fun n : ℕ => (1 - r) * (1 / 2 : ℝ) ^ n) := summable_geometric_two.mul_left (1 - r)
  have hle : ∀ n : ℕ, (2 : ℝ) ^ (-(n : ℤ)) * |(qSmul r hr x).val n - x.val n| ≤
      (1 - r) * (1 / 2 : ℝ) ^ n := fun n => by
    have hpow : (2 : ℝ) ^ (-(n : ℤ)) = (1 / 2 : ℝ) ^ n := by rw [zpow_neg, zpow_natCast, inv_eq_one_div, one_div_pow]
    have hdiff : |(qSmul r hr x).val n - x.val n| ≤ 1 - r := by
      change |r * x.val n - x.val n| ≤ 1 - r
      rw [show r * x.val n - x.val n = -((1 - r) * x.val n) by ring, abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.mpr hr1)]
      calc (1 - r) * |x.val n| ≤ (1 - r) * 1 := mul_le_mul_of_nonneg_left (x.bound n) (sub_nonneg.mpr hr1)
        _ = 1 - r := mul_one _
    calc (2 : ℝ) ^ (-(n : ℤ)) * |(qSmul r hr x).val n - x.val n|
        = (1 / 2 : ℝ) ^ n * |(qSmul r hr x).val n - x.val n| := by rw [hpow]
      _ ≤ (1 / 2 : ℝ) ^ n * (1 - r) := mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = (1 - r) * (1 / 2 : ℝ) ^ n := mul_comm _ _
  calc ∑' n : ℕ, (2 : ℝ) ^ (-(n : ℤ)) * |(qSmul r hr x).val n - x.val n|
      ≤ ∑' n : ℕ, (1 - r) * (1 / 2 : ℝ) ^ n := (qDist_summable (qSmul r hr x) x).tsum_le_tsum hle hsum
    _ = (1 - r) * ∑' n : ℕ, (1 / 2 : ℝ) ^ n := tsum_mul_left
    _ = 2 * (1 - r) := by rw [tsum_geometric_two]; ring

private lemma hilbertCube_diam_le (x y : HilbertCube) : dist x y ≤ 4 := by
  simpa using qDist_tail_le x y 0

lemma kadecComplement_isQCapSet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (b : BasicSeq E) (Φ : K_Y b ≃ₜ HilbertCube) :
    IsQCapSet (Φ '' { x : K_Y b | x.1 ∉ S_img b }) := by
  let M : Set HilbertCube := Φ '' { x : K_Y b | x.1 ∉ S_img b }
  haveI : CompactSpace (K_Y b) := isCompact_iff_compactSpace.mp (isCompact_K_Y b)
  constructor
  · obtain ⟨U, hU_open, hU_eq⟩ := S_img_Gdelta_K_Y b
    let A : ℕ → Set HilbertCube := fun n => Φ '' { x : K_Y b | x.1 ∉ U n }
    refine ⟨A, fun n => ?_, Set.ext fun q => ?_⟩
    · refine isCompactZSet_of_subset_kadecComplement b Φ ?_ ?_
      · have hcl : IsClosed { x : K_Y b | x.1 ∉ U n } :=
          (hU_open n).isClosed_compl.preimage continuous_subtype_val
        exact hcl.isCompact.image Φ.continuous
      · rintro _ ⟨x, hx, rfl⟩; refine ⟨x, fun hxS => ?_, rfl⟩
        exact hx (Set.mem_iInter.mp (hU_eq.symm ▸ hxS).2 n)
    · constructor
      · rintro ⟨x, hx, rfl⟩
        have hxU : x.1 ∉ K_Y b ∩ ⋂ k, U k := hU_eq.symm ▸ hx
        have hnot : ¬ ∀ k, x.1 ∈ U k := fun hall => hxU ⟨x.2, Set.mem_iInter.mpr hall⟩
        push Not at hnot; obtain ⟨n, hn⟩ := hnot; exact Set.mem_iUnion.mpr ⟨n, ⟨x, hn, rfl⟩⟩
      · intro hq; rw [Set.mem_iUnion] at hq; obtain ⟨n, x, hx, rfl⟩ := hq
        exact ⟨x, fun hxS => hx (Set.mem_iInter.mp (hU_eq.symm ▸ hxS).2 n), rfl⟩
  · intro X K hX hK hKX hKM ε hε
    have huc : UniformContinuous Φ := CompactSpace.uniformContinuous_of_continuous Φ.continuous
    obtain ⟨δ, hδ0, hδ⟩ := Metric.uniformContinuous_iff.mp huc ε hε
    let K₀ : Set HilbertCube := Subtype.val '' (Φ.symm '' K)
    have hK₀_closed : IsClosed K₀ := ((hK.image Φ.symm.continuous).image continuous_subtype_val).isClosed
    have hK₀_disj : ∀ z ∈ K₀, z ∉ S_img b := by
      rintro _ ⟨y, ⟨k, hk, hy⟩, rfl⟩
      obtain ⟨x, hx, hxk⟩ := hKM hk
      have hyx : y = x := by rw [← hy, ← hxk, Φ.symm_apply_apply]
      exact hyx ▸ hx
    let c : ℝ := min (1 / 32 : ℝ) (δ / 16)
    have hc_pos : 0 < c := lt_min (by norm_num) (by positivity)
    have hc_32 : c ≤ 1 / 32 := min_le_left _ _
    have hc_δ : c ≤ δ / 16 := min_le_right _ _
    let lam : HilbertCube → ℝ := fun q => if K₀ = ∅ then 1 - c else 1 - c * Metric.infDist q K₀
    have hlam_lo : ∀ q, (1 / 2 : ℝ) ≤ lam q := fun q => by
      by_cases hK₀e : K₀ = ∅
      · simp [lam, hK₀e]; linarith
      · obtain ⟨k₀, hk₀⟩ := Set.nonempty_iff_ne_empty.mpr hK₀e
        have hinf : Metric.infDist q K₀ ≤ 4 := (Metric.infDist_le_dist_of_mem hk₀).trans (hilbertCube_diam_le q k₀)
        have hprod : c * Metric.infDist q K₀ ≤ 1 / 8 :=
          (mul_le_mul hc_32 hinf Metric.infDist_nonneg (by norm_num)).trans (by norm_num)
        dsimp [lam]; rw [if_neg hK₀e]; linarith
    have hlam_hi : ∀ q, lam q ≤ 1 := fun q => by
      by_cases hK₀e : K₀ = ∅
      · simp [lam, hK₀e]; linarith
      · dsimp [lam]; rw [if_neg hK₀e]
        linarith [mul_nonneg hc_pos.le (Metric.infDist_nonneg (x := q) (s := K₀))]
    have hlam_abs : ∀ q, |lam q| ≤ 1 := fun q => abs_le.mpr ⟨by linarith [hlam_lo q], hlam_hi q⟩
    have hlam_cont : Continuous lam := by
      by_cases hK₀e : K₀ = ∅
      · simp only [lam, if_pos hK₀e]; exact continuous_const
      · simp only [lam, if_neg hK₀e]; exact continuous_const.sub (continuous_const.mul (Metric.continuous_infDist_pt K₀))
    let g₀ : HilbertCube → HilbertCube := fun q => qSmul (lam q) (hlam_abs q) q
    have hg₀_cont : Continuous g₀ := hilbertCube_continuous_iff.mpr fun n => hlam_cont.mul (continuous_hilbertCube_coord n)
    have hg₀_K_Y : ∀ q ∈ K_Y b, g₀ q ∈ K_Y b := fun q hq => K_Y_qSmul_mem b (hlam_abs q) hq
    have hg₀_fix : ∀ q ∈ K₀, g₀ q = q := fun q hq => by
      have hne : K₀ ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨q, hq⟩
      have hlam1 : lam q = 1 := by dsimp [lam]; rw [if_neg hne, Metric.infDist_zero_of_mem hq, mul_zero, sub_zero]
      apply HilbertCube.ext; intro n; change lam q * q.val n = q.val n; rw [hlam1, one_mul]
    have hg₀_notS : ∀ q ∈ K_Y b, g₀ q ∉ S_img b := fun q hq => by
      by_cases hqK : q ∈ K₀
      · rw [hg₀_fix q hqK]; exact hK₀_disj q hqK
      · have hlt1 : lam q < 1 := by
          by_cases hK₀e : K₀ = ∅
          · dsimp [lam]; rw [if_pos hK₀e]; linarith
          · have hne : K₀.Nonempty := Set.nonempty_iff_ne_empty.mpr hK₀e
            have hnz : Metric.infDist q K₀ ≠ 0 := fun hz => hqK ((hK₀_closed.mem_iff_infDist_zero hne).mpr hz)
            have hpos : 0 < Metric.infDist q K₀ := lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm hnz)
            dsimp [lam]; rw [if_neg hK₀e]; nlinarith
        exact K_Y_qSmul_notMem_S_img b (by linarith [hlam_lo q]) hlt1 hq
    have hg₀_dist : ∀ q, dist (g₀ q) q < δ := fun q => by
      have h1 : 1 - lam q ≤ δ / 4 := by
        by_cases hK₀e : K₀ = ∅
        · dsimp [lam]; rw [if_pos hK₀e]; linarith
        · obtain ⟨k₀, hk₀⟩ := Set.nonempty_iff_ne_empty.mpr hK₀e
          have hinf : Metric.infDist q K₀ ≤ 4 := (Metric.infDist_le_dist_of_mem hk₀).trans (hilbertCube_diam_le q k₀)
          dsimp [lam]; rw [if_neg hK₀e]
          calc 1 - (1 - c * Metric.infDist q K₀) = c * Metric.infDist q K₀ := by ring
            _ ≤ (δ / 16) * 4 := mul_le_mul hc_δ hinf Metric.infDist_nonneg (by positivity)
            _ = δ / 4 := by ring
      calc dist (g₀ q) q ≤ 2 * (1 - lam q) := dist_qSmul_le (hlam_hi q) (hlam_abs q) q
        _ ≤ 2 * (δ / 4) := by linarith
        _ < δ := by linarith
    have hg₀_inj_aux : ∀ {x₁ x₂ : HilbertCube}, lam x₁ ≤ lam x₂ → g₀ x₁ = g₀ x₂ → x₁ = x₂ := by
      intro x₁ x₂ hle heq
      rcases eq_or_lt_of_le hle with heq_lam | hlt_lam
      · apply HilbertCube.ext; intro n
        have hcoord : lam x₁ * x₁.val n = lam x₂ * x₂.val n := congrArg (fun q : HilbertCube => q.val n) heq
        rw [heq_lam] at hcoord; exact mul_left_cancel₀ (by linarith [hlam_lo x₂]) hcoord
      · have hK₀_ne : K₀ ≠ ∅ := fun hK₀e => by
          have h1 : lam x₁ = 1 - c := by simp [lam, hK₀e]
          have h2 : lam x₂ = 1 - c := by simp [lam, hK₀e]
          linarith
        have hdist_le : dist x₁ x₂ ≤ 4 * (lam x₂ - lam x₁) := by
          change qDist x₁ x₂ ≤ 4 * (lam x₂ - lam x₁); unfold qDist
          have hcoord_le : ∀ n : ℕ, |x₁.val n - x₂.val n| ≤ 2 * (lam x₂ - lam x₁) := fun n => by
            have hc_eq : lam x₁ * x₁.val n = lam x₂ * x₂.val n := congrArg (fun q : HilbertCube => q.val n) heq
            have hdiff_eq : lam x₂ * (x₁.val n - x₂.val n) = (lam x₂ - lam x₁) * x₁.val n := by linarith
            have hhalf : (1 / 2 : ℝ) * |x₁.val n - x₂.val n| ≤ lam x₂ - lam x₁ := by
              calc (1 / 2 : ℝ) * |x₁.val n - x₂.val n|
                  ≤ lam x₂ * |x₁.val n - x₂.val n| := mul_le_mul_of_nonneg_right (hlam_lo x₂) (abs_nonneg _)
                _ = |lam x₂ * (x₁.val n - x₂.val n)| := by
                    rw [abs_mul, abs_of_nonneg (by linarith [hlam_lo x₂] : 0 ≤ lam x₂)]
                _ = |(lam x₂ - lam x₁) * x₁.val n| := by rw [hdiff_eq]
                _ = (lam x₂ - lam x₁) * |x₁.val n| := by rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hlt_lam.le)]
                _ ≤ (lam x₂ - lam x₁) * 1 := mul_le_mul_of_nonneg_left (x₁.bound n) (sub_nonneg.mpr hlt_lam.le)
                _ = lam x₂ - lam x₁ := mul_one _
            linarith
          have hsum : Summable (fun n : ℕ => (2 * (lam x₂ - lam x₁)) * (1 / 2 : ℝ) ^ n) := summable_geometric_two.mul_left _
          have hterm : ∀ n : ℕ, (2 : ℝ) ^ (-(n : ℤ)) * |x₁.val n - x₂.val n| ≤
              (2 * (lam x₂ - lam x₁)) * (1 / 2 : ℝ) ^ n := fun n => by
            have hpow : (2 : ℝ) ^ (-(n : ℤ)) = (1 / 2 : ℝ) ^ n := by rw [zpow_neg, zpow_natCast, inv_eq_one_div, one_div_pow]
            calc (2 : ℝ) ^ (-(n : ℤ)) * |x₁.val n - x₂.val n| = (1 / 2 : ℝ) ^ n * |x₁.val n - x₂.val n| := by rw [hpow]
              _ ≤ (1 / 2 : ℝ) ^ n * (2 * (lam x₂ - lam x₁)) := mul_le_mul_of_nonneg_left (hcoord_le n) (by positivity)
              _ = (2 * (lam x₂ - lam x₁)) * (1 / 2 : ℝ) ^ n := mul_comm _ _
          calc ∑' n : ℕ, (2 : ℝ) ^ (-(n : ℤ)) * |x₁.val n - x₂.val n|
              ≤ ∑' n : ℕ, (2 * (lam x₂ - lam x₁)) * (1 / 2 : ℝ) ^ n := (qDist_summable x₁ x₂).tsum_le_tsum hterm hsum
            _ = (2 * (lam x₂ - lam x₁)) * ∑' n : ℕ, (1 / 2 : ℝ) ^ n := tsum_mul_left
            _ = 4 * (lam x₂ - lam x₁) := by rw [tsum_geometric_two]; ring
        have hlam_diff : lam x₂ - lam x₁ ≤ c * dist x₁ x₂ := by
          simp only [lam, if_neg hK₀_ne]
          have hinf := Metric.infDist_le_infDist_add_dist (x := x₁) (y := x₂) (s := K₀)
          calc (1 - c * Metric.infDist x₂ K₀) - (1 - c * Metric.infDist x₁ K₀)
              = c * (Metric.infDist x₁ K₀ - Metric.infDist x₂ K₀) := by ring
            _ ≤ c * dist x₁ x₂ := mul_le_mul_of_nonneg_left (by linarith) hc_pos.le
        have hcontra : lam x₂ - lam x₁ ≤ (1 / 8 : ℝ) * (lam x₂ - lam x₁) := by
          calc lam x₂ - lam x₁ ≤ c * dist x₁ x₂ := hlam_diff
            _ ≤ (1 / 32) * (4 * (lam x₂ - lam x₁)) := mul_le_mul hc_32 hdist_le dist_nonneg (by norm_num)
            _ = (1 / 8 : ℝ) * (lam x₂ - lam x₁) := by ring
        linarith
    have hg₀_inj : Function.Injective g₀ := fun x₁ x₂ heq => by
      rcases le_total (lam x₁) (lam x₂) with h | h
      · exact hg₀_inj_aux h heq
      · exact (hg₀_inj_aux h heq.symm).symm
    let G : HilbertCube → HilbertCube := fun q => Φ ⟨g₀ (Φ.symm q).1, hg₀_K_Y _ (Φ.symm q).2⟩
    have hG_cont : Continuous G :=
      Φ.continuous.comp (Continuous.subtype_mk (hg₀_cont.comp (continuous_subtype_val.comp Φ.symm.continuous)) _)
    have hG_inj : Function.Injective G := fun q₁ q₂ heq =>
      Φ.symm.injective (Subtype.ext (hg₀_inj (congrArg Subtype.val (Φ.injective heq))))
    let Y : Set HilbertCube := G '' X
    have hY_sub : Y ⊆ M := by
      rintro _ ⟨x, _, rfl⟩
      exact ⟨⟨g₀ (Φ.symm x).1, hg₀_K_Y _ (Φ.symm x).2⟩, hg₀_notS _ (Φ.symm x).2, rfl⟩
    have hY_z : IsCompactZSet Y := isCompactZSet_of_subset_kadecComplement b Φ (hX.1.image hG_cont) hY_sub
    let e_fun : X → Y := fun x => ⟨G x.1, Set.mem_image_of_mem G x.2⟩
    have he_bij : Function.Bijective e_fun :=
      ⟨fun _ _ h => Subtype.ext (hG_inj (congrArg Subtype.val h)), fun ⟨_, x, hx, rfl⟩ => ⟨⟨x, hx⟩, rfl⟩⟩
    have hcompX : CompactSpace X := isCompact_iff_compactSpace.mp hX.1
    let e : X ≃ₜ Y := (hG_cont.comp continuous_subtype_val |>.subtype_mk _).homeoOfEquivCompactToT2 (f := Equiv.ofBijective e_fun he_bij)
    refine ⟨Y, hY_z, hY_sub, e, fun x hxK => ?_, fun x => ?_⟩
    · change Φ ⟨g₀ (Φ.symm x.1).1, hg₀_K_Y _ (Φ.symm x.1).2⟩ = x.1
      have hfix := hg₀_fix (Φ.symm x.1).1 ⟨Φ.symm x.1, ⟨x.1, hxK, rfl⟩, rfl⟩
      have hsub : (⟨g₀ (Φ.symm x.1).1, hg₀_K_Y _ (Φ.symm x.1).2⟩ : K_Y b) = Φ.symm x.1 := Subtype.ext hfix
      rw [hsub, Φ.apply_symm_apply]
    · change dist (Φ ⟨g₀ (Φ.symm x.1).1, hg₀_K_Y _ (Φ.symm x.1).2⟩) x.1 < ε
      have hdt := hδ (show dist (⟨g₀ (Φ.symm x.1).1, hg₀_K_Y _ (Φ.symm x.1).2⟩ : K_Y b) (Φ.symm x.1) < δ from hg₀_dist (Φ.symm x.1).1)
      simpa [Φ.apply_symm_apply] using hdt

private def topCLE (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : (⊤ : Submodule ℝ E) ≃L[ℝ] E where
  toFun x := x.1
  invFun x := ⟨x, trivial⟩
  left_inv x := by ext; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := Continuous.subtype_mk continuous_id _

private def sphere_homeo_of_cle {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X ≃L[ℝ] Y) :
    Metric.sphere (0 : X) 1 ≃ₜ Metric.sphere (0 : Y) 1 := by
  have hTx_nz : ∀ x : Metric.sphere (0 : X) 1, ‖T x.1‖ ≠ 0 := fun ⟨x, hx⟩ h0 => by
    have hx1 : ‖x‖ = 1 := by simpa using hx
    have hx0 : x = 0 := T.injective (by simp [norm_eq_zero.mp h0])
    simp [hx0] at hx1
  have hTy_nz : ∀ y : Metric.sphere (0 : Y) 1, ‖T.symm y.1‖ ≠ 0 := fun ⟨y, hy⟩ h0 => by
    have hy1 : ‖y‖ = 1 := by simpa using hy
    have hy0 : y = 0 := T.symm.injective (by simp [norm_eq_zero.mp h0])
    simp [hy0] at hy1
  exact
    { toFun := fun x => ⟨‖T x.1‖⁻¹ • T x.1, by simp [norm_smul, inv_mul_cancel₀ (hTx_nz x)]⟩
      invFun := fun y => ⟨‖T.symm y.1‖⁻¹ • T.symm y.1, by simp [norm_smul, inv_mul_cancel₀ (hTy_nz y)]⟩
      left_inv := fun ⟨x, hx⟩ => by
        have hx1 : ‖x‖ = 1 := by simpa using hx
        have hpos : 0 < ‖T x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm (hTx_nz ⟨x, hx⟩))
        ext1; change ‖T.symm (‖T x‖⁻¹ • T x)‖⁻¹ • T.symm (‖T x‖⁻¹ • T x) = x
        rw [map_smul, T.symm_apply_apply, norm_smul, hx1, mul_one, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hpos), inv_inv, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
      right_inv := fun ⟨y, hy⟩ => by
        have hy1 : ‖y‖ = 1 := by simpa using hy
        have hpos : 0 < ‖T.symm y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm (hTy_nz ⟨y, hy⟩))
        ext1; change ‖T (‖T.symm y‖⁻¹ • T.symm y)‖⁻¹ • T (‖T.symm y‖⁻¹ • T.symm y) = y
        rw [map_smul, T.apply_symm_apply, norm_smul, hy1, mul_one, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hpos), inv_inv, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
      continuous_toFun := Continuous.subtype_mk (((T.continuous.comp continuous_subtype_val).norm.inv₀ hTx_nz).smul
        (T.continuous.comp continuous_subtype_val)) (fun x => by simp [norm_smul, inv_mul_cancel₀ (hTx_nz x)])
      continuous_invFun := Continuous.subtype_mk (((T.symm.continuous.comp continuous_subtype_val).norm.inv₀ hTy_nz).smul
        (T.symm.continuous.comp continuous_subtype_val)) (fun y => by simp [norm_smul, inv_mul_cancel₀ (hTy_nz y)]) }

private def subImgEquiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (b : BasicSeq E) : { x : K_Y b | x.1 ∈ S_img b } ≃ₜ S_img b where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨⟨y.1, S_img_subset_K_Y b y.2⟩, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

theorem kadecSphere_homeomorph {E₁ E₂ : Type}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
    (b₁ : BasicSeq E₁) (b₂ : BasicSeq E₂) :
    Nonempty (kadecSphere b₁ ≃ₜ kadecSphere b₂) := by
  obtain ⟨Φ₁⟩ := keller_theorem b₁; obtain ⟨Φ₂⟩ := keller_theorem b₂
  obtain ⟨H, hH⟩ := isPairHomeomorphic_of_isQCapSet (kadecComplement_isQCapSet b₁ Φ₁) (kadecComplement_isQCapSet b₂ Φ₂)
  let hSub₁ := subImgEquiv b₁; let hSub₂ := subImgEquiv b₂
  have himg : H '' (Φ₁ '' { x : K_Y b₁ | x.1 ∈ S_img b₁ }) = Φ₂ '' { x : K_Y b₂ | x.1 ∈ S_img b₂ } := by
    ext q; constructor
    · rintro ⟨p, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨y, hy⟩ := Φ₂.surjective (H (Φ₁ x))
      refine ⟨y, ?_, hy⟩
      by_contra hy_not
      have hpM₂ : Φ₂ y ∈ Φ₂ '' { z : K_Y b₂ | z.1 ∉ S_img b₂ } := ⟨y, hy_not, rfl⟩
      rw [hy, ← hH] at hpM₂; obtain ⟨_, ⟨x', hx', rfl⟩, hxx'⟩ := hpM₂
      exact hx' (Φ₁.injective (H.injective hxx') ▸ hx)
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, hx⟩ := Φ₁.surjective (H.symm (Φ₂ y))
      refine ⟨Φ₁ x, ⟨x, ?_, rfl⟩, by rw [hx, H.apply_symm_apply]⟩
      by_contra hx_not
      have hpM₁ : H (Φ₁ x) ∈ H '' (Φ₁ '' { z : K_Y b₁ | z.1 ∉ S_img b₁ }) := ⟨Φ₁ x, ⟨x, hx_not, rfl⟩, rfl⟩
      rw [hx, H.apply_symm_apply, hH] at hpM₁; obtain ⟨y', hy', hyy'⟩ := hpM₁
      exact hy' (Φ₂.injective hyy' ▸ hy)
  let φ_fun : kadecSphere b₁ → kadecSphere b₂ := fun u =>
    (kadecSphereHomeomorph b₂).symm (hSub₂ ⟨Φ₂.symm (H (Φ₁ (hSub₁.symm (kadecSphereHomeomorph b₁ u)).1)), by
      have hp : H (Φ₁ (hSub₁.symm (kadecSphereHomeomorph b₁ u)).1) ∈ Φ₂ '' { x : K_Y b₂ | x.1 ∈ S_img b₂ } := by
        rw [← himg]; exact ⟨_, ⟨_, (hSub₁.symm (kadecSphereHomeomorph b₁ u)).2, rfl⟩, rfl⟩
      obtain ⟨y, hy, hyq⟩ := hp; simpa [← hyq, Φ₂.symm_apply_apply] using hy⟩)
  let ψ_fun : kadecSphere b₂ → kadecSphere b₁ := fun v =>
    (kadecSphereHomeomorph b₁).symm (hSub₁ ⟨Φ₁.symm (H.symm (Φ₂ (hSub₂.symm (kadecSphereHomeomorph b₂ v)).1)), by
      have hp : Φ₂ (hSub₂.symm (kadecSphereHomeomorph b₂ v)).1 ∈ H '' (Φ₁ '' { x : K_Y b₁ | x.1 ∈ S_img b₁ }) := by
        rw [himg]; exact ⟨_, (hSub₂.symm (kadecSphereHomeomorph b₂ v)).2, rfl⟩
      obtain ⟨_, ⟨x, hx, rfl⟩, hxq⟩ := hp
      have heq : Φ₁.symm (H.symm (Φ₂ (hSub₂.symm (kadecSphereHomeomorph b₂ v)).1)) = x := by
        rw [← hxq, H.symm_apply_apply, Φ₁.symm_apply_apply]
      simpa [heq] using hx⟩)
  refine ⟨⟨⟨φ_fun, ψ_fun, fun u => ?_, fun v => ?_⟩, ?_, ?_⟩⟩
  · dsimp [φ_fun, ψ_fun]; simp [hSub₂.symm_apply_apply, H.symm_apply_apply, Φ₁.symm_apply_apply, Φ₂.apply_symm_apply]
  · dsimp [φ_fun, ψ_fun]; simp [hSub₁.symm_apply_apply, H.apply_symm_apply, Φ₂.symm_apply_apply, Φ₁.apply_symm_apply]
  · exact (kadecSphereHomeomorph b₂).symm.continuous.comp (hSub₂.continuous.comp (Continuous.subtype_mk
      (Φ₂.symm.continuous.comp (H.continuous.comp (Φ₁.continuous.comp
        (continuous_subtype_val.comp (hSub₁.symm.continuous.comp (kadecSphereHomeomorph b₁).continuous))))) _))
  · exact (kadecSphereHomeomorph b₁).symm.continuous.comp (hSub₁.continuous.comp (Continuous.subtype_mk
      (Φ₁.symm.continuous.comp (H.symm.continuous.comp (Φ₂.continuous.comp
        (continuous_subtype_val.comp (hSub₂.symm.continuous.comp (kadecSphereHomeomorph b₂).continuous))))) _))

private lemma not_finiteDimensional_of_basicSeq {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (b : BasicSeq E) : ¬ FiniteDimensional ℝ b.Y := by
  intro hfin
  have hcomp : CompleteSpace b.Y := b.compY
  let N : ℕ := Module.finrank ℝ b.Y + 1
  let L : (Fin N → ℝ) →ₗ[ℝ] b.Y :=
    { toFun := fun c => ∑ i : Fin N, c i • b.e i
      map_add' := fun c₁ c₂ => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]; intro c hc; ext i
    have hfi : b.f i (L c) = 0 := by rw [hc, map_zero]
    have hsum : b.f i (L c) = c i := by
      change b.f i (∑ j : Fin N, c j • b.e j) = c i; rw [map_sum]
      have : ∑ j : Fin N, b.f i (c j • b.e j) = ∑ j : Fin N, (if i = j then c j else 0) :=
        Finset.sum_congr rfl fun j _ => by simp only [map_smul, smul_eq_mul, b.biorth, Fin.val_inj]; split_ifs <;> simp
      rw [this]; simp [Finset.sum_ite_eq]
    exact hsum.symm.trans hfi
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi, Fintype.card_fin] at hle; omega

private abbrev L2 := lp (fun _ : ℕ => ℝ) 2

private noncomputable def l2_basicSeq : BasicSeq L2 := by
  haveI : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  let Y : Submodule ℝ L2 := ⊤
  have hcl : IsClosed (Y : Set L2) := isClosed_univ
  haveI hcomp : CompleteSpace Y := hcl.completeSpace_coe
  let e : ℕ → Y := fun n => ⟨lp.single (E := fun _ : ℕ => ℝ) 2 n 1, trivial⟩
  have he_norm : ∀ n, ‖e n‖ = 1 := fun n => by
    change ‖lp.single (E := fun _ : ℕ => ℝ) 2 n (1 : ℝ)‖ = 1
    rw [lp.norm_single (by norm_num : (0 : ENNReal) < 2), norm_one]
  let f : ℕ → StrongDual ℝ Y := fun n => (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 n).comp (Submodule.subtypeL Y)
  have hf_biorth : ∀ n m, f n (e m) = if n = m then 1 else 0 := fun n m => by
    change lp.single (E := fun _ : ℕ => ℝ) 2 m (1 : ℝ) n = if n = m then 1 else 0
    simp [lp.single_apply, Pi.single_apply]
  have hf_norm : ∀ n, ‖f n‖ ≤ 4 := fun n => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y => ?_
    change ‖y.1 n‖ ≤ 4 * ‖y.1‖
    exact (lp.norm_apply_le_norm (by norm_num) y.1 n).trans (le_mul_of_one_le_left (norm_nonneg _) (by norm_num))
  let Pₗ : ℕ → Y →ₗ[ℝ] Y := fun n =>
    { toFun := fun y => ∑ k ∈ Finset.range n, (f k y) • e k
      map_add' := fun _ _ => by simp [map_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by simp [map_smul, smul_eq_mul, smul_smul, Finset.smul_sum] }
  have hsingle_eq : ∀ n (y : Y),
      (∑ k ∈ Finset.range n, (f k y) • e k).1 = ∑ k ∈ Finset.range n, lp.single (E := fun _ : ℕ => ℝ) 2 k (y.1 k) :=
    fun n y => by
      rw [AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun k _ => ?_
      change (y.1 k) • lp.single (E := fun _ : ℕ => ℝ) 2 k (1 : ℝ) = lp.single (E := fun _ : ℕ => ℝ) 2 k (y.1 k)
      rw [← lp.single_smul, smul_eq_mul, mul_one]
  have hP_bd : ∀ n (y : Y), ‖Pₗ n y‖ ≤ 1 * ‖y‖ := fun n y => by
    rw [one_mul]; change ‖(Pₗ n y).1‖ ≤ ‖y.1‖; dsimp [Pₗ]; rw [hsingle_eq]
    refine lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg _) fun s => ?_
    have hcoord : ∀ i : ℕ, (∑ k ∈ Finset.range n, lp.single (E := fun _ : ℕ => ℝ) 2 k (y.1 k)) i =
        if i ∈ Finset.range n then y.1 i else 0 := fun i => by
      rw [lp.coeFn_sum, Finset.sum_apply]; simp only [lp.coeFn_single]; rw [Finset.sum_pi_single]
    calc ∑ i ∈ s, ‖(∑ k ∈ Finset.range n, lp.single (E := fun _ : ℕ => ℝ) 2 k (y.1 k)) i‖ ^ (2 : ENNReal).toReal
        = ∑ i ∈ s, (if i ∈ Finset.range n then ‖y.1 i‖ ^ (2 : ENNReal).toReal else 0) :=
          Finset.sum_congr rfl fun i _ => by rw [hcoord]; split_ifs <;> simp
      _ = ∑ i ∈ s.filter (· ∈ Finset.range n), ‖y.1 i‖ ^ (2 : ENNReal).toReal := (Finset.sum_filter _ _).symm
      _ = ∑ i ∈ s ∩ Finset.range n, ‖y.1 i‖ ^ (2 : ENNReal).toReal := by rw [Finset.filter_mem_eq_inter]
      _ ≤ ‖y.1‖ ^ (2 : ENNReal).toReal := lp.sum_rpow_le_norm_rpow (by norm_num) y.1 _
  let P : ℕ → (Y →L[ℝ] Y) := fun n => (Pₗ n).mkContinuous 1 (hP_bd n)
  have hP_norm : ∀ n (y : Y), ‖P n y‖ ≤ 2 * ‖y‖ := fun n y => (hP_bd n y).trans (by linarith [norm_nonneg y])
  have hP_eq : ∀ n (y : Y), P n y = ∑ k ∈ Finset.range n, f k y • e k := fun _ _ => rfl
  have hP_tend : ∀ y : Y, Filter.Tendsto (fun n => P n y) Filter.atTop (nhds y) := fun y => by
    rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
    exact ((lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) y.1).tendsto_sum_nat).congr fun n => (hsingle_eq n y).symm
  exact ⟨Y, hcl, hcomp, e, he_norm, P, hP_norm, f, hf_biorth, hf_norm, hP_eq, hP_tend⟩

private def l2ConsSeq (r : ℝ) (y : L2) : ℕ → ℝ
  | 0 => r
  | n + 1 => y n

private lemma l2Tail_sum_le (x : L2) (s : Finset ℕ) :
    ∑ i ∈ s, ‖x (i + 1)‖ ^ (2 : ENNReal).toReal ≤ ‖x‖ ^ (2 : ENNReal).toReal := by
  haveI : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  calc ∑ i ∈ s, ‖x (i + 1)‖ ^ (2 : ENNReal).toReal
      = ∑ j ∈ s.image (· + 1), ‖x j‖ ^ (2 : ENNReal).toReal :=
        (Finset.sum_image (f := fun j => ‖x j‖ ^ (2 : ENNReal).toReal) (fun _ _ _ _ h => Nat.add_right_cancel h)).symm
    _ ≤ ‖x‖ ^ (2 : ENNReal).toReal := lp.sum_rpow_le_norm_rpow (by norm_num) x _

private lemma l2Cons_sum_le (p : L2 × ℝ) (s : Finset ℕ) :
    ∑ i ∈ s, ‖l2ConsSeq p.2 p.1 i‖ ^ (2 : ENNReal).toReal ≤ (2 * ‖p‖) ^ (2 : ENNReal).toReal := by
  haveI : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  let N := s.sup id + 1
  have hs : s ⊆ Finset.range (N + 1) := fun i hi =>
    Finset.mem_range.mpr (by have := Finset.le_sup (f := id) hi; dsimp at this; omega)
  calc ∑ i ∈ s, ‖l2ConsSeq p.2 p.1 i‖ ^ (2 : ENNReal).toReal
      ≤ ∑ i ∈ Finset.range (N + 1), ‖l2ConsSeq p.2 p.1 i‖ ^ (2 : ENNReal).toReal :=
        Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
    _ = (∑ i ∈ Finset.range N, ‖p.1 i‖ ^ (2 : ENNReal).toReal) + ‖p.2‖ ^ (2 : ENNReal).toReal := by
        rw [Finset.sum_range_succ']; rfl
    _ ≤ ‖p.1‖ ^ (2 : ENNReal).toReal + ‖p.2‖ ^ (2 : ENNReal).toReal :=
        add_le_add (lp.sum_rpow_le_norm_rpow (by norm_num) p.1 _) (le_refl _)
    _ = ‖p.1‖ ^ (2 : ℝ) + ‖p.2‖ ^ (2 : ℝ) := by norm_num
    _ ≤ ‖p‖ ^ (2 : ℝ) + ‖p‖ ^ (2 : ℝ) := by gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]
    _ ≤ (2 * ‖p‖) ^ (2 : ENNReal).toReal := by norm_num; nlinarith [sq_nonneg ‖p‖]

private noncomputable def l2_shift_cle : L2 ≃L[ℝ] L2 × ℝ := by
  haveI : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  let toL : L2 →ₗ[ℝ] L2 × ℝ :=
    { toFun := fun x => (⟨fun n => x (n + 1), memℓp_gen' (l2Tail_sum_le x)⟩, x 0)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let invL : L2 × ℝ →ₗ[ℝ] L2 :=
    { toFun := fun p => ⟨l2ConsSeq p.2 p.1, memℓp_gen' (l2Cons_sum_le p)⟩
      map_add' := fun _ _ => by ext n; cases n <;> rfl
      map_smul' := fun _ _ => by ext n; cases n <;> rfl }
  let toCLM := toL.mkContinuous 1 fun x => by
    rw [one_mul, Prod.norm_def]
    exact max_le (lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg x) (l2Tail_sum_le x))
      (lp.norm_apply_le_norm (by norm_num) x 0)
  let invCLM := invL.mkContinuous 2 fun p =>
    lp.norm_le_of_forall_sum_le (by norm_num) (by positivity) (l2Cons_sum_le p)
  exact
    { toLinearEquiv :=
        { toFun := toCLM
          invFun := invCLM
          left_inv := fun x => by ext n; cases n <;> rfl
          right_inv := fun p => Prod.ext (by ext n; rfl) rfl
          map_add' := toCLM.map_add
          map_smul' := toCLM.map_smul }
      continuous_toFun := toCLM.continuous
      continuous_invFun := invCLM.continuous }

private noncomputable def prodReal_basicSeq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (b : BasicSeq E) [CompleteSpace b.Y] : BasicSeq (b.Y × ℝ) := by
  let Y : Submodule ℝ (b.Y × ℝ) := ⊤
  have hcl : IsClosed (Y : Set (b.Y × ℝ)) := isClosed_univ
  have hcomp : CompleteSpace Y := hcl.completeSpace_coe
  let e : ℕ → Y
    | 0 => ⟨(0, 1), trivial⟩
    | n + 1 => ⟨(b.e n, 0), trivial⟩
  have he_norm : ∀ n, ‖e n‖ = 1 := fun n => by
    cases n with
    | zero => change ‖((0 : b.Y), (1 : ℝ))‖ = 1; simp
    | succ n => change ‖(b.e n, (0 : ℝ))‖ = 1; simp [b.norm_e n]
  let f : ℕ → StrongDual ℝ Y
    | 0 => (ContinuousLinearMap.snd ℝ b.Y ℝ).comp (Submodule.subtypeL Y)
    | n + 1 => (b.f n).comp ((ContinuousLinearMap.fst ℝ b.Y ℝ).comp (Submodule.subtypeL Y))
  have hf_biorth : ∀ n m, f n (e m) = if n = m then 1 else 0 := fun n m => by
    cases n <;> cases m
    · rfl
    · rfl
    · simp [f, e, map_zero]
    · simpa [f, e] using b.biorth _ _
  have hf_norm : ∀ n, ‖f n‖ ≤ 4 := fun n => by
    cases n with
    | zero =>
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y => ?_
      change |y.1.2| ≤ 4 * ‖y.1‖
      exact (le_max_right _ _).trans (le_mul_of_one_le_left (norm_nonneg y.1) (by norm_num))
    | succ n =>
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y => ?_
      change ‖b.f n y.1.1‖ ≤ 4 * ‖y.1‖
      exact ((b.f n).le_opNorm y.1.1).trans (mul_le_mul (b.norm_f n) (le_max_left _ _) (norm_nonneg _) (by norm_num))
  let P_fun : ℕ → Y →ₗ[ℝ] Y
    | 0 => 0
    | n + 1 =>
      { toFun := fun y => ⟨(b.P n y.1.1, y.1.2), trivial⟩
        map_add' := fun _ _ => by ext <;> simp [map_add]
        map_smul' := fun _ _ => by ext <;> simp [map_smul] }
  have hP_bd : ∀ n (y : Y), ‖P_fun n y‖ ≤ 2 * ‖y‖ := fun n y => by
    cases n with
    | zero => simp [P_fun]
    | succ n =>
      change max ‖b.P n y.1.1‖ |y.1.2| ≤ 2 * max ‖y.1.1‖ |y.1.2|
      exact max_le ((b.norm_P n y.1.1).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)))
        ((le_max_right _ _).trans (le_mul_of_one_le_left (by positivity) (by norm_num)))
  let P : ℕ → (Y →L[ℝ] Y) := fun n => (P_fun n).mkContinuous 2 (hP_bd n)
  have hP_eq : ∀ n (y : Y), P n y = ∑ k ∈ Finset.range n, f k y • e k := fun n y => by
    cases n with
    | zero => rfl
    | succ n =>
      rw [Finset.sum_range_succ']
      refine Subtype.ext (Prod.ext ?_ ?_)
      · have hcoe : (∑ k ∈ Finset.range n, f (k + 1) y • e (k + 1)).1 =
            ∑ k ∈ Finset.range n, (f (k + 1) y • e (k + 1)).1 := AddSubmonoidClass.coe_finsetSum _ _
        change b.P n y.1.1 = (∑ k ∈ Finset.range n, f (k + 1) y • e (k + 1)).1.1 + (f 0 y • e 0).1.1
        rw [hcoe, Prod.fst_sum]
        have hzero : (f 0 y • e 0).1.1 = 0 := by simp [e]
        rw [hzero, add_zero, b.P_eq n y.1.1]
        exact Finset.sum_congr rfl fun k _ => rfl
      · have hcoe : (∑ k ∈ Finset.range n, f (k + 1) y • e (k + 1)).1 =
            ∑ k ∈ Finset.range n, (f (k + 1) y • e (k + 1)).1 := AddSubmonoidClass.coe_finsetSum _ _
        change y.1.2 = (∑ k ∈ Finset.range n, f (k + 1) y • e (k + 1)).1.2 + (f 0 y • e 0).1.2
        rw [hcoe, Prod.snd_sum]
        have hzero : ∑ k ∈ Finset.range n, (f (k + 1) y • e (k + 1)).1.2 = 0 :=
          Finset.sum_eq_zero fun k _ => by simp [e]
        rw [hzero, zero_add]; change y.1.2 = y.1.2 * 1; ring
  have hP_tend : ∀ y : Y, Filter.Tendsto (fun n => P n y) Filter.atTop (nhds y) := fun y => by
    rw [← Filter.tendsto_add_atTop_iff_nat 1, Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
    exact (b.tendsto_P y.1.1).prodMk_nhds tendsto_const_nhds
  exact ⟨Y, hcl, hcomp, e, he_norm, P, hP_bd, f, hf_biorth, hf_norm, hP_eq, hP_tend⟩

theorem real_sphere_homeomorph (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (h_inf : ¬ FiniteDimensional ℝ E) :
    Nonempty (E ≃ₜ Metric.sphere (0 : E) 1) := by
  obtain ⟨H, hH_comp, ⟨eH⟩, hH_inf⟩ := exists_hyperplane_cle E h_inf
  obtain ⟨hSE_H⟩ := sphere_homeomorph_hyperplane E H hH_inf eH
  obtain ⟨b⟩ := exists_basicSeq H hH_inf
  haveI : CompleteSpace b.Y := b.compY
  obtain ⟨hSplit⟩ := bartle_graves_split H b.Y b.closedY
  have hY_inf : ¬ FiniteDimensional ℝ b.Y := not_finiteDimensional_of_basicSeq b
  obtain ⟨hS_Y_prod⟩ := sphere_homeomorph_hyperplane (b.Y × ℝ) b.Y hY_inf (ContinuousLinearEquiv.refl ℝ (b.Y × ℝ))
  let h1 : b.Y ≃ₜ Metric.sphere (0 : b.Y × ℝ) 1 := hS_Y_prod.symm
  let b_prod := prodReal_basicSeq b
  let h2 : Metric.sphere (0 : b.Y × ℝ) 1 ≃ₜ Metric.sphere (0 : b_prod.Y) 1 := (sphere_homeo_of_cle (topCLE (b.Y × ℝ))).symm
  let h3 : Metric.sphere (0 : b_prod.Y) 1 ≃ₜ kadecSphere b_prod := (sphere_homeo_of_cle (withKadecNormCLE b_prod)).symm
  obtain ⟨h4⟩ := kadecSphere_homeomorph b_prod l2_basicSeq
  let h5 : kadecSphere l2_basicSeq ≃ₜ Metric.sphere (0 : l2_basicSeq.Y) 1 := sphere_homeo_of_cle (withKadecNormCLE l2_basicSeq)
  let h6 : Metric.sphere (0 : l2_basicSeq.Y) 1 ≃ₜ Metric.sphere (0 : L2) 1 := sphere_homeo_of_cle (topCLE L2)
  have hL2_inf : ¬ FiniteDimensional ℝ L2 := fun _ => by
    have : FiniteDimensional ℝ l2_basicSeq.Y := (topCLE L2).symm.toLinearEquiv.finiteDimensional
    exact not_finiteDimensional_of_basicSeq l2_basicSeq this
  obtain ⟨h7⟩ := sphere_homeomorph_hyperplane L2 L2 hL2_inf l2_shift_cle
  let hSL : Metric.sphere (0 : b.Y × ℝ) 1 ≃ₜ L2 := h2.trans (h3.trans (h4.trans (h5.trans (h6.trans h7))))
  let hY_prod : b.Y ≃ₜ b.Y × ℝ := h1.trans (hSL.trans (l2_shift_cle.toHomeomorph.trans
    ((hSL.symm.prodCongr (Homeomorph.refl ℝ)).trans (h1.symm.prodCongr (Homeomorph.refl ℝ)))))
  let hAssoc : (b.Y × ℝ) × (H ⧸ b.Y) ≃ₜ (b.Y × (H ⧸ b.Y)) × ℝ :=
    { toFun := fun p => ((p.1.1, p.2), p.1.2)
      invFun := fun p => ((p.1.1, p.2), p.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := ((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk (continuous_snd.comp continuous_fst)
      continuous_invFun := ((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk (continuous_snd.comp continuous_fst) }
  let hH_prod : H ≃ₜ H × ℝ := hSplit.trans ((hY_prod.prodCongr (Homeomorph.refl _)).trans (hAssoc.trans (hSplit.symm.prodCongr (Homeomorph.refl _))))
  exact ⟨eH.toHomeomorph.trans (hH_prod.symm.trans hSE_H.symm)⟩

end Module8

end

end MO157725

theorem OMA.solution : type_of% @OMA.S_mo_157725.main := by
  refine ⟨fun E _ _ _ h_inf => MO157725.real_sphere_homeomorph E h_inf, ?_⟩
  intro E _ _ _ h_inf
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  exact MO157725.real_sphere_homeomorph E (MO157725.real_of_complex E h_inf)
