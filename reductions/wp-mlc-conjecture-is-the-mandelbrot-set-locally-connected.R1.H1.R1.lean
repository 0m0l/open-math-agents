import OMAReductions.R_wp_mlc_conjecture_is_the_mandelbrot_set_locally_connected_R1

-- Reduction wp-mlc-conjecture-is-the-mandelbrot-set-locally-connected.R1.H1.R1 of step wp-mlc-conjecture-is-the-mandelbrot-set-locally-connected.R1.H1
-- Credit: @NotAnonymous33

namespace OMA.R_wp_mlc_conjecture_is_the_mandelbrot_set_locally_connected_R1_H1_R1

/-
Finite critical-orbit tests for the real slice.

For upper-half-plane endpoints y near a real boundary point c, look
for paths from c to y at arbitrarily large depths n. Each path only
needs to satisfy the terminal polynomial inequality |P_z^n(0)| ≤ 3.
The path may depend on n. It must stay in a common compact subset of
the chosen open window, which may depend on the endpoint.

No continuity or convergence of the paths as a family is required.
The escape estimate bounds every earlier iterate. Take the closures
of the components containing c at the successive finite levels. Their
intersection is a continuum containing c and y inside the window. Use
complex conjugation to treat the lower half and assemble a relatively
open connected neighborhood. The remaining geometric inputs separate
nonrecurrent and recurrent critical orbits.
-/

open Set Topology OMA.S_wp_mlc_conjecture_is_the_mandelbrot_set_locally_connected
open scoped ComplexConjugate


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos910.erdos_910.parts.i.R3.H1.lean#L14-L28 (via LTS Wiki)
private theorem preconnected_iInter_of_directed {A : Type*} [TopologicalSpace A] [T2Space A] [NormalSpace A]
    {ι : Type*} [Nonempty ι] {K : ι → Set A} (hdir : Directed (· ⊇ ·) K)
    (hcompact : ∀ i, IsCompact (K i)) (hconn : ∀ i, IsConnected (K i)) :
    IsPreconnected (⋂ i, K i) := by
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed
    (isClosed_iInter fun i => (hcompact i).isClosed)]
  intro S T hS hT hcover hdisj
  obtain ⟨U, V, hU, hV, hSU, hTV, hUV⟩ := normal_separation hS hT hdisj
  obtain ⟨i, hi⟩ := exists_subset_nhds_of_isCompact hdir hcompact fun x hx =>
    (hU.union hV).mem_nhds (union_subset_union hSU hTV (hcover hx))
  rcases (hconn i).isPreconnected.subset_or_subset hU hV hUV hi with hiU | hiV
  · exact Or.inl (Disjoint.left_le_of_le_sup_right hcover
      (hUV.mono ((iInter_subset K i).trans hiU) hTV))
  · exact Or.inr (Disjoint.left_le_of_le_sup_left hcover
      (hUV.symm.mono ((iInter_subset K i).trans hiV) hSU))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/wp-mlc-conjecture-is-the-mandelbrot-set-locally-connected.R1.lean#L33-L37 (via LTS Wiki)
private lemma norm_quadratic_ge (c z : ℂ) : ‖z‖ ^ 2 - ‖c‖ ≤ ‖quadratic c z‖ := by
  have htri : ‖(z ^ 2 + c) + (-c)‖ ≤ ‖z ^ 2 + c‖ + ‖-c‖ := norm_add_le (z ^ 2 + c) (-c)
  rw [add_neg_cancel_right, norm_pow, norm_neg] at htri
  unfold quadratic
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/wp-mlc-conjecture-is-the-mandelbrot-set-locally-connected.R1.lean#L101-L111 (via LTS Wiki)
private lemma continuous_iterate_quadratic :
    ∀ n : ℕ, Continuous fun c : ℂ => (quadratic c)^[n] 0
  | 0 => continuous_const
  | n + 1 => by
    have heq : (fun c : ℂ => (quadratic c)^[n + 1] 0) =
        fun c : ℂ => ((quadratic c)^[n] 0) ^ 2 + c := by
      ext c
      rw [Function.iterate_succ_apply']
      rfl
    rw [heq]
    exact ((continuous_iterate_quadratic n).pow 2).add continuous_id

private lemma backward (z : ℂ) (hz : ‖z‖ ≤ 3) {j n : ℕ} (hjn : j ≤ n)
    (hn : ‖(quadratic z)^[n] 0‖ ≤ 3) : ‖(quadratic z)^[j] 0‖ ≤ 3 := by
  induction n, hjn using Nat.le_induction with
  | base => exact hn
  | succ n _ ih =>
    apply ih
    rw [Function.iterate_succ_apply'] at hn
    have h := norm_quadratic_ge z ((quadratic z)^[n] 0)
    by_contra! big
    nlinarith

private lemma finite_bridge (c y : ℂ) (D K : Set ℂ) (hK : IsCompact K) (hKD : K ⊆ D)
    (bound : ∀ z ∈ D, ‖z‖ ≤ 3)
    (paths : ∀ N : ℕ, ∃ n ≥ N, ∃ γ : Path c y, ∀ t,
        γ t ∈ K ∧ ‖(quadratic (γ t))^[n] 0‖ ≤ 3) :
    ∃ T : Set ℂ, T ⊆ mandelbrot ∩ D ∧ c ∈ T ∧ y ∈ T ∧ IsPreconnected T := by
  let F (j : ℕ) := K ∩ {z : ℂ | ‖(quadratic z)^[j] 0‖ ≤ 3}
  let L (j : ℕ) := closure (connectedComponentIn (F j) c)
  have sub (j : ℕ) : L j ⊆ F j :=
    closure_minimal (connectedComponentIn_subset _ _) (hK.isClosed.inter
      (isClosed_le (continuous_iterate_quadratic j).norm continuous_const))
  have endpoints (j : ℕ) : c ∈ L j ∧ y ∈ L j := by
    obtain ⟨n,hn,γ,hγ⟩ := paths j
    have inside : range γ ⊆ F j := by
      rintro _ ⟨t,rfl⟩
      exact ⟨(hγ t).1,backward _ (bound _ (hKD (hγ t).1)) hn (hγ t).2⟩
    have lift : range γ ⊆ L j :=
      ((isConnected_range γ.continuous).isPreconnected.subset_connectedComponentIn
        γ.source_mem_range inside).trans subset_closure
    exact ⟨lift γ.source_mem_range,lift γ.target_mem_range⟩
  have anti : Antitone L := by
    intro i j hij
    apply closure_mono
    apply connectedComponentIn_mono
    intro z hz
    exact ⟨hz.1,backward _ (bound _ (hKD hz.1)) hij hz.2⟩
  have compact (j : ℕ) : IsCompact (L j) :=
    hK.of_isClosed_subset isClosed_closure (fun _ h => (sub j h).1)
  have conn (j : ℕ) : IsConnected (L j) :=
    ⟨⟨c,(endpoints j).1⟩,isPreconnected_connectedComponentIn.closure⟩
  have dir : Directed (· ⊇ ·) L := fun i j =>
    ⟨max i j,anti (le_max_left _ _),anti (le_max_right _ _)⟩
  refine ⟨⋂ j, L j, ?_, mem_iInter.mpr (fun j => (endpoints j).1),
    mem_iInter.mpr (fun j => (endpoints j).2),
    preconnected_iInter_of_directed dir compact conn⟩
  intro z hz
  have all (j : ℕ) := sub j (mem_iInter.mp hz j)
  exact ⟨⟨3,fun j => (all j).2⟩,hKD (all 0).1⟩

private lemma reflect_mem {z : ℂ} (hz : z ∈ mandelbrot) : conj z ∈ mandelbrot := by
  obtain ⟨R,hR⟩ := hz
  have commute (n : ℕ) : (quadratic (conj z))^[n] 0 = conj ((quadratic z)^[n] 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      simp [quadratic]
  refine ⟨R, fun n => ?_⟩
  rw [commute,Complex.norm_conj]
  exact hR n

private lemma basis (x : ↥mandelbrot) (xr : x.1.im = 0) (bd : ‖x.1‖ ≤ 2)
    (test : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
  ∃ D : Set ℂ, IsOpen D ∧ x.1 ∈ D ∧ D ⊆ Metric.ball x.1 ε ∧ (∀ z ∈ D, conj z ∈ D) ∧
    ∀ y ∈ mandelbrot ∩ D, 0 ≤ y.im →
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ D ∧
      ∀ N : ℕ, ∃ n ≥ N, ∃ γ : Path x.1 y, ∀ t,
        γ t ∈ K ∧ ‖(quadratic (γ t))^[n] 0‖ ≤ 3) :
    ∀ U ∈ 𝓝 x, ∃ V : Set ↥mandelbrot, V ⊆ U ∧ IsOpen V ∧ x ∈ V ∧ IsConnected V := by
  intro U hU
  obtain ⟨r,hr,ball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨D,op,center,small,sym,arcs⟩ :=
    test (min r 1) (lt_min hr (by norm_num)) (min_le_right _ _)
  have bound (z : ℂ) (hz : z ∈ D) : ‖z‖ ≤ 3 := by
    have dz := lt_of_lt_of_le (Metric.mem_ball.mp (small hz)) (min_le_right r 1)
    rw [dist_eq_norm] at dz
    have h := norm_add_le (z-x.1) x.1
    rw [sub_add_cancel] at h
    linarith
  have upper (y : ℂ) (hy : y ∈ mandelbrot ∩ D) (im : 0 ≤ y.im) :
      ∃ T : Set ℂ, T ⊆ mandelbrot ∩ D ∧ x.1 ∈ T ∧ y ∈ T ∧ IsPreconnected T := by
    obtain ⟨K,hK,ksub,paths⟩ := arcs y hy im
    exact finite_bridge _ _ _ _ hK ksub bound paths
  have whole : IsPreconnected (mandelbrot ∩ D) := by
    apply isPreconnected_of_forall x.1
    intro y hy
    by_cases im : 0 ≤ y.im
    · exact upper y hy im
    obtain ⟨T,sub,hx,hy',pc⟩ :=
      upper (conj y) ⟨reflect_mem hy.1,sym y hy.2⟩ (by rw [Complex.conj_im]; linarith)
    refine ⟨conj '' T, ?_, ⟨x.1,hx,Complex.conj_eq_iff_im.mpr xr⟩,
      ⟨conj y,hy',by simp⟩,pc.image _ Complex.continuous_conj.continuousOn⟩
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨reflect_mem (sub hz).1, sym z (sub hz).2⟩
  let V := ((↑) : ↥mandelbrot → ℂ) ⁻¹' D
  refine ⟨V, ?_, op.preimage continuous_subtype_val, center, ⟨⟨x,center⟩,?_⟩⟩
  · intro y hy
    apply ball
    exact (Metric.ball_subset_ball (min_le_left r 1) (small hy) : y.1 ∈ Metric.ball x.1 r)
  · apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    rw [show V = ((↑) : ↥mandelbrot → ℂ) ⁻¹' D from rfl, Subtype.image_preimage_coe]
    exact whole

-- The critical orbit stays a positive distance from zero after time zero.
def H1 : Prop :=
  ∀ c ∈ frontier mandelbrot, 1 / 4 ≤ ‖c‖ → ‖c‖ ≤ 2 → c.im = 0 →
  (∃ δ : ℝ, 0 < δ ∧ ∀ j : ℕ, 0 < j → δ ≤ ‖(quadratic c)^[j] 0‖) →
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
  ∃ D : Set ℂ, IsOpen D ∧ c ∈ D ∧ D ⊆ Metric.ball c ε ∧ (∀ z ∈ D, conj z ∈ D) ∧
    ∀ y ∈ mandelbrot ∩ D, 0 ≤ y.im →
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ D ∧
      ∀ N : ℕ, ∃ n ≥ N, ∃ γ : Path c y, ∀ t,
        γ t ∈ K ∧ ‖(quadratic (γ t))^[n] 0‖ ≤ 3

-- The critical point is recurrent.
def H2 : Prop :=
  ∀ c ∈ frontier mandelbrot, 1 / 4 ≤ ‖c‖ → ‖c‖ ≤ 2 → c.im = 0 →
  (∀ δ : ℝ, 0 < δ → ∃ j : ℕ, 0 < j ∧ ‖(quadratic c)^[j] 0‖ < δ) →
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
  ∃ D : Set ℂ, IsOpen D ∧ c ∈ D ∧ D ⊆ Metric.ball c ε ∧ (∀ z ∈ D, conj z ∈ D) ∧
    ∀ y ∈ mandelbrot ∩ D, 0 ≤ y.im →
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ D ∧
      ∀ N : ℕ, ∃ n ≥ N, ∃ γ : Path c y, ∀ t,
        γ t ∈ K ∧ ‖(quadratic (γ t))^[n] 0‖ ≤ 3

theorem main : H1 → H2 → OMA.R_wp_mlc_conjecture_is_the_mandelbrot_set_locally_connected_R1.H1 := by
  intro away returns _ x frontierX lo hi xr
  apply basis x xr hi
  by_cases h : ∃ δ : ℝ, 0 < δ ∧ ∀ j : ℕ, 0 < j → δ ≤ ‖(quadratic x.1)^[j] 0‖
  · exact away x.1 frontierX lo hi xr h
  · push Not at h
    exact returns x.1 frontierX lo hi xr h

end OMA.R_wp_mlc_conjecture_is_the_mandelbrot_set_locally_connected_R1_H1_R1
