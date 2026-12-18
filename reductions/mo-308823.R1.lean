import OMAStatements.S_mo_308823

-- Credit: @para1lel
-- Eventual boxes describe the quotient by finite coordinate changes.
namespace OMA.R_mo_308823_R1

open OMA.S_mo_308823 Set

/-- Point-countable label selection on the quotient. A label a chosen at y
covers y by its eventual box and persists throughout an eventual neighborhood. -/
def H1 : Prop :=
  ∀ U : (ℕ → ℝ) → ℕ → Set ℝ, (∀ a i, IsOpen (U a i) ∧ a i ∈ U a i) →
    ∃ A : (ℕ → ℝ) → Set (ℕ → ℝ),
      (∀ y, (A y).Nonempty ∧ (A y).Countable) ∧
      (∀ y a, a ∈ A y → ∃ N, ∀ i ≥ N, y i ∈ U a i) ∧
      ∀ y a, a ∈ A y → ∃ V : ℕ → Set ℝ,
        (∀ i, IsOpen (V i) ∧ y i ∈ V i) ∧ ∀ z : ℕ → ℝ, (∃ N, ∀ i ≥ N, z i ∈ V i) → a ∈ A z

/-- Finite thinning for countable labels that persist simultaneously on
an eventual neighborhood. No prescribed cover or metric data are needed. -/
def H2 : Prop :=
  ∀ A : (ℕ → ℝ) → Set (ℕ → ℝ), (∀ y, (A y).Nonempty ∧ (A y).Countable) →
    (∀ y, ∃ V : ℕ → Set ℝ,
      (∀ i, IsOpen (V i) ∧ y i ∈ V i) ∧ ∀ z : ℕ → ℝ, (∃ N, ∀ i ≥ N, z i ∈ V i) → A y ⊆ A z) →
    ∃ B : (ℕ → ℝ) → Set (ℕ → ℝ), (∀ y, (B y).Nonempty ∧ (B y).Finite ∧ B y ⊆ A y) ∧
      ∀ y, ∃ W : ℕ → Set ℝ,
        (∀ i, IsOpen (W i) ∧ y i ∈ W i) ∧ ∀ z : ℕ → ℝ, (∃ N, ∀ i ≥ N, z i ∈ W i) → B y ⊆ B z

/-- At coordinate i, impose the first i+1 requirements. -/
lemma diag (y : ℕ → ℝ) (V : ℕ → ℕ → Set ℝ)
    (hV : ∀ n i, IsOpen (V n i) ∧ y i ∈ V n i) :
    ∃ W : ℕ → Set ℝ, (∀ i, IsOpen (W i) ∧ y i ∈ W i) ∧
      ∀ i n, n ≤ i → W i ⊆ V n i := by
  refine ⟨fun i => ⋂ n ∈ Finset.range (i + 1), V n i, fun i => ⟨?_, ?_⟩, ?_⟩
  · exact isOpen_biInter_finset fun n _ => (hV n i).1
  · exact mem_iInter₂.mpr fun n _ => (hV n i).2
  · exact fun i n hn => iInter₂_subset n (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))

private lemma thin (h₁ : H1) (h₂ : H2) (U : (ℕ → ℝ) → ℕ → Set ℝ)
    (hU : ∀ a i, IsOpen (U a i) ∧ a i ∈ U a i) :
    ∃ B : (ℕ → ℝ) → Set (ℕ → ℝ), (∀ y, (B y).Nonempty ∧ (B y).Finite) ∧
      (∀ y a, a ∈ B y → ∃ N, ∀ i ≥ N, y i ∈ U a i) ∧
      ∀ a, @IsOpen (ℕ → ℝ) boxTopology {y | a ∈ B y} := by
  obtain ⟨A, hA, hcov, hp⟩ := h₁ U hU
  have hs (y) : ∃ W : ℕ → Set ℝ,
      (∀ i, IsOpen (W i) ∧ y i ∈ W i) ∧ ∀ z : ℕ → ℝ, (∃ N, ∀ i ≥ N, z i ∈ W i) → A y ⊆ A z := by
    obtain ⟨f, hf⟩ := Set.Countable.exists_surjective (hA y).1 (hA y).2
    choose V hV h using fun n => hp y (f n).val (f n).property
    obtain ⟨W, hw, hw'⟩ := diag y V hV
    refine ⟨W, hw, ?_⟩
    rintro z ⟨N, hz⟩ a ha
    obtain ⟨n, he⟩ := hf ⟨a, ha⟩
    rw [← show (f n).val = a from congrArg Subtype.val he]
    exact h n z ⟨max N n, fun i hi => hw' i n ((le_max_right _ _).trans hi)
      (hz i ((le_max_left _ _).trans hi))⟩
  obtain ⟨B, hb, hw⟩ := h₂ A hA hs
  refine ⟨B, fun y => ⟨(hb y).1, (hb y).2.1⟩,
    fun y a ha => hcov y a ((hb y).2.2 ha), fun a => ?_⟩
  let _ : TopologicalSpace (ℕ → ℝ) := boxTopology
  apply isOpen_iff_forall_mem_open.mpr
  intro y hy
  obtain ⟨W, hW, hw'⟩ := hw y
  exact ⟨Set.univ.pi W, fun z hz => hw' z ⟨0, fun i _ => hz i trivial⟩ hy,
    TopologicalSpace.GenerateOpen.basic _ ⟨W, fun i => (hW i).1, rfl⟩, fun i _ => (hW i).2⟩

private lemma open_box {L : Set (ℕ → ℝ)} (hL : @IsOpen (ℕ → ℝ) boxTopology L) (x : ℕ → ℝ) (hx : x ∈ L) :
    ∃ U : ℕ → Set ℝ, (∀ i, IsOpen (U i) ∧ x i ∈ U i) ∧ Set.univ.pi U ⊆ L := by
  change TopologicalSpace.GenerateOpen
    {B : Set (ℕ → ℝ) | ∃ U : ℕ → Set ℝ, (∀ i, IsOpen (U i)) ∧ B = Set.univ.pi U} L at hL
  induction hL with
  | basic L h =>
    obtain ⟨U, hu, rfl⟩ := h
    exact ⟨U, fun i => ⟨hu i, hx i trivial⟩, Subset.rfl⟩
  | univ => exact ⟨fun _ => univ, fun _ => ⟨isOpen_univ, trivial⟩, subset_univ _⟩
  | inter L M _ _ ih jh =>
    obtain ⟨U, hu, hu'⟩ := ih hx.1
    obtain ⟨V, hv, hv'⟩ := jh hx.2
    exact ⟨fun i => U i ∩ V i, fun i => ⟨(hu i).1.inter (hv i).1, (hu i).2, (hv i).2⟩,
      fun _ h => ⟨hu' (fun i hi => (h i hi).1), hv' (fun i hi => (h i hi).2)⟩⟩
  | sUnion S _ ih =>
    obtain ⟨M, hm, hx⟩ := mem_sUnion.mp hx
    obtain ⟨U, hu, hu'⟩ := ih M hm hx
    exact ⟨U, hu, hu'.trans (subset_sUnion_of_mem hm)⟩

/-- Around each finite-change class choose one eventual box covered by
countably many closed boxes, grouped into finite layers. We use compactness
only in the ordinary product topology on the prefix cubes. -/
private lemma layers (r : (ℕ → ℝ) → ℕ → ℝ) (hr : ∀ x i, 0 < r x i) (a : ℕ → ℝ) :
    ∃ (U : ℕ → Set ℝ) (F : ℕ → Finset (ℕ → ℝ)),
      (∀ i, IsOpen (U i) ∧ a i ∈ U i) ∧
      ∀ y : ℕ → ℝ, (∃ N, ∀ i ≥ N, y i ∈ U i) → ∃ n, ∃ x ∈ F n, ∀ i, dist (y i) (x i) ≤ r x i := by
  let K (n : ℕ) := {x : (ℕ → ℝ) | ∀ i, x i ∈ Metric.closedBall (a i) (if i < n then (n : ℝ) else 0)}
  let D (n : ℕ) (x : ℕ → ℝ) := ⋂ i ∈ Finset.range n, {y : (ℕ → ℝ) | y i ∈ Metric.ball (x i) (r x i)}
  have compact (n) : IsCompact (K n) := isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  have sub (n) : ∃ t : Finset (ℕ → ℝ), (∀ x ∈ t, x ∈ K n) ∧ K n ⊆ ⋃ x ∈ t, D n x := by
    apply (compact n).elim_nhds_subcover
    intro x _
    apply IsOpen.mem_nhds
    · exact isOpen_biInter_finset fun i _ => Metric.isOpen_ball.preimage (continuous_apply i)
    · exact mem_iInter₂.mpr fun i _ => Metric.mem_ball_self (hr x i)
  choose F hf hf' using sub
  let V (n i : ℕ) : Set ℝ := if n ≤ i then
    ⋂ x ∈ F n, Metric.ball (x i) (r x i) else univ
  have hv (n i) : IsOpen (V n i) ∧ a i ∈ V n i := by
    unfold V
    split_ifs with hi
    · refine ⟨isOpen_biInter_finset (fun _ _ => Metric.isOpen_ball), mem_iInter₂.mpr ?_⟩
      intro x hx
      have h := Metric.mem_closedBall.mp (hf n x hx i)
      rw [if_neg hi.not_gt] at h
      exact Metric.mem_ball.mpr ((dist_comm _ _).trans_lt (h.trans_lt (hr x i)))
    · exact ⟨isOpen_univ, trivial⟩
  obtain ⟨W, hW, hV⟩ := diag a V hv
  refine ⟨fun i => W i ∩ Metric.ball (a i) 1, F, fun i => ⟨(hW i).1.inter Metric.isOpen_ball,
      (hW i).2, Metric.mem_ball_self zero_lt_one⟩, ?_⟩
  rintro y ⟨N, hy⟩
  obtain ⟨b, hb⟩ := (((Finset.range N).finite_toSet).image (fun i => dist (y i) (a i))).bddAbove
  obtain ⟨m, hm⟩ := exists_nat_gt (max b 1)
  let n := max m N
  have hN : N ≤ n := le_max_right _ _
  have hmn : max b 1 < (n : ℝ) := hm.trans_le (Nat.cast_le.mpr (le_max_left _ _))
  let z (i : ℕ) := if i < n then y i else a i
  have hz : z ∈ K n := by
    intro i
    apply Metric.mem_closedBall.mpr
    dsimp only [z]
    split_ifs
    · refine le_trans ?_ hmn.le
      by_cases hi : i < N
      · exact le_trans (hb (mem_image_of_mem _ (Finset.mem_range.mpr hi))) (le_max_left _ _)
      · exact le_trans (Metric.mem_ball.mp (hy i (le_of_not_gt hi)).2).le (le_max_right _ _)
    · exact (dist_self _).le
  obtain ⟨x, hx, hx'⟩ := mem_iUnion₂.mp (hf' n hz)
  refine ⟨n, x, hx, fun i => ?_⟩
  by_cases hi : i < n
  · have h : z i ∈ Metric.ball (x i) (r x i) := mem_iInter₂.mp hx' i (Finset.mem_range.mpr hi)
    rw [show z i = y i from if_pos hi] at h
    exact (Metric.mem_ball.mp h).le
  · have h := hV i n (le_of_not_gt hi) (hy i (hN.trans (le_of_not_gt hi))).1
    unfold V at h
    rw [if_pos (le_of_not_gt hi)] at h
    exact (Metric.mem_ball.mp (mem_iInter₂.mp h x hx)).le

private lemma closed_box (x : ℕ → ℝ) (s : ℕ → ℝ) :
    @IsClosed (ℕ → ℝ) boxTopology {y : (ℕ → ℝ) | ∀ i, dist (y i) (x i) ≤ s i} := by
  let _ : TopologicalSpace (ℕ → ℝ) := boxTopology
  have eq : {y : (ℕ → ℝ) | ∀ i, dist (y i) (x i) ≤ s i} =
      ⋂ i : ℕ, {y : (ℕ → ℝ) | dist (y i) (x i) ≤ s i} := by ext y; simp
  rw [eq]
  apply isClosed_iInter
  intro i
  apply isOpen_compl_iff.mp
  let U (j : ℕ) : Set ℝ := if j = i then (Metric.closedBall (x i) (s i))ᶜ else univ
  refine TopologicalSpace.GenerateOpen.basic _ ⟨U, fun j => ?_, ?_⟩
  · unfold U
    split_ifs
    · exact Metric.isClosed_closedBall.isOpen_compl
    · exact isOpen_univ
  · ext y
    constructor
    · intro hy j _
      by_cases hj : j = i
      · subst j
        simpa [U, Metric.mem_closedBall] using hy
      · simp [U, hj]
    · intro hy
      simpa [U, Metric.mem_closedBall] using hy i trivial

/-- The open members surviving at level n avoid all earlier closed boxes.
At any point covered by a closed box at level n only levels 0 through n
can contribute. -/
private lemma local_refine {𝒰 : Set (Set (ℕ → ℝ))}
    (hu : ∀ U ∈ 𝒰, @IsOpen (ℕ → ℝ) boxTopology U) (hc : ⋃₀ 𝒰 = univ) (a : ℕ → ℝ) :
    ∃ (U : ℕ → Set ℝ) (P : Set (Set (ℕ → ℝ))), (∀ i, IsOpen (U i) ∧ a i ∈ U i) ∧
      (∀ V ∈ P, @IsOpen (ℕ → ℝ) boxTopology V ∧ ∃ L ∈ 𝒰, V ⊆ L) ∧
      ∀ y : ℕ → ℝ, (∃ N, ∀ i ≥ N, y i ∈ U i) → (∃ V ∈ P, y ∈ V) ∧ {V ∈ P | y ∈ V}.Finite := by
  have h (x : ℕ → ℝ) : ∃ L ∈ 𝒰, x ∈ L := mem_sUnion.mp (hc.symm.subset (mem_univ x))
  choose L hL hL' using h
  choose D hD hd using fun x => open_box (hu _ (hL x)) x (hL' x)
  choose r hr hsub using fun x i => Metric.nhds_basis_closedBall.mem_iff.mp
    ((hD x i).1.mem_nhds (hD x i).2)
  obtain ⟨U, F, hU, hy⟩ := layers r hr a
  let C (x : ℕ → ℝ) := {y : (ℕ → ℝ) | ∀ i, dist (y i) (x i) ≤ r x i}
  let piece (n : ℕ) (x : ℕ → ℝ) := L x ∩ (⋃ m ∈ Finset.range n, ⋃ z ∈ F m, C z)ᶜ
  let P := ⋃ n, piece n '' (F n : Set (ℕ → ℝ))
  refine ⟨U, P, hU, ?_, ?_⟩
  · let _ : TopologicalSpace (ℕ → ℝ) := boxTopology
    intro V hv
    obtain ⟨n, x, _, rfl⟩ := mem_iUnion.mp hv
    exact ⟨(hu _ (hL x)).inter (isClosed_biUnion_finset (fun m _ =>
      isClosed_biUnion_finset (fun z _ => closed_box z (r z)))).isOpen_compl,
      L x, hL x, inter_subset_left⟩
  intro y hyt
  have hit : ∃ n, ∃ x ∈ F n, y ∈ C x := hy y hyt
  classical
  let n := Nat.find hit
  obtain ⟨x, hx, hxy⟩ := Nat.find_spec hit
  constructor
  · refine ⟨piece n x, mem_iUnion.mpr ⟨n, x, hx, rfl⟩, hd x ?_, ?_⟩
    · exact fun i _ => hsub x i (Metric.mem_closedBall.mpr (hxy i))
    · intro hbad
      obtain ⟨m, hm, hm'⟩ := mem_iUnion₂.mp hbad
      obtain ⟨z, hz, hzy⟩ := mem_iUnion₂.mp hm'
      exact Nat.find_min hit (Finset.mem_range.mp hm) ⟨z, hz, hzy⟩
  · apply Set.Finite.subset (((Finset.range (n+1)).finite_toSet).biUnion
      (t := fun m => piece m '' (F m : Set (ℕ → ℝ))) fun m _ => (F m).finite_toSet.image _)
    rintro V ⟨hv, hv'⟩
    obtain ⟨m, z, hz, rfl⟩ := mem_iUnion.mp hv
    have hm : m ≤ n := by
      by_contra! hlt
      exact hv'.2 (mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr hlt, mem_iUnion₂.mpr ⟨x, hx, hxy⟩⟩)
    exact mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le hm), z, hz, rfl⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_308823.main := by
  intro h₁ h₂ 𝒰 hu hc
  choose U P hU hp hcover using local_refine hu hc
  obtain ⟨B, hb, hb', ho⟩ := thin h₁ h₂ U hU
  let cut (a : ℕ → ℝ) (V : Set (ℕ → ℝ)) := V ∩ {y | a ∈ B y}
  let 𝒱 := ⋃ a, cut a '' P a
  refine ⟨𝒱, ?_, ?_, ?_, ?_⟩
  · intro W hw
    obtain ⟨a, V, hv, rfl⟩ := mem_iUnion.mp hw
    let _ : TopologicalSpace (ℕ → ℝ) := boxTopology
    exact (hp a V hv).1.inter (ho a)
  · apply eq_univ_of_forall
    intro y
    obtain ⟨a, ha⟩ := (hb y).1
    obtain ⟨V, hv, hv'⟩ := (hcover a y (hb' y a ha)).1
    exact mem_sUnion.mpr ⟨cut a V, mem_iUnion.mpr ⟨a, V, hv, rfl⟩, hv', ha⟩
  · intro W hw
    obtain ⟨a, V, hv, rfl⟩ := mem_iUnion.mp hw
    obtain ⟨L, hl, hl'⟩ := (hp a V hv).2
    exact ⟨L, hl, inter_subset_left.trans hl'⟩
  · intro y
    apply Set.Finite.subset ((hb y).2.biUnion
      (t := fun a => cut a '' {V ∈ P a | y ∈ V}) fun a ha =>
        (hcover a y (hb' y a ha)).2.image _)
    rintro W ⟨hw, hw'⟩
    obtain ⟨a, V, hv, rfl⟩ := mem_iUnion.mp hw
    exact mem_iUnion₂.mpr ⟨a, hw'.2, V, ⟨hv, hw'.1⟩, rfl⟩

end OMA.R_mo_308823_R1
