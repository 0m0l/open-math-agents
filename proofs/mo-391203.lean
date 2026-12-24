import OMAStatements.S_mo_391203
import Mathlib

/-!
# Proof of mo-391203: Existence of a certain Morse function

We construct the explicit rational function
`g_ε(x) = G(x₀² + x₁², x₂², x₃²) + ε (1 - ‖x‖²) x₀`
where `G(s, v, u) = (s - v - u) / 2 + (1 - s - v - u) * H(s, v, u)` and
`H(s, v, u) = -(1 / 20 + (2 / 5) / (1 + 400 * (s + v - 9 / 25)² + 200 * u))`.
For sufficiently small `ε > 0`, `g_ε` is smooth and Morse on `B^4`, agrees with `modelMorse` on
`∂B^4` and on all extremal level sets (`|t| ≥ 1/2`), has `0` as a regular value, and neither
generator `γ₀¹`, `γ₀²` of `π₁(σ₀)` is contractible in `Γ₀ = {x ∈ B^4 | g_ε x = 0}`
(established via discrete grid holonomy in `S₂` and `S₃`).
-/

namespace MO391203

open OMA.S_mo_391203


/-! ### Part 1: Generic Grid-Holonomy Non-Contractibility Theorem -/

/-- Transition function `c_i(p)⁻¹ * c_j(p)` is locally constant on `V i ∩ V j`. -/
def HasLocallyConstantTransitions {X G : Type*} [TopologicalSpace X] [Group G] {k : ℕ}
    (V : Fin k → Set X) (c : Fin k → X → G) : Prop :=
  ∀ (i j : Fin k) (p : X), p ∈ V i ∩ V j →
    ∃ W : Set X, IsOpen W ∧ p ∈ W ∧
      ∀ q ∈ W ∩ (V i ∩ V j), (c i q)⁻¹ * c j q = (c i p)⁻¹ * c j p

/-- On any connected subset `K ⊆ V i ∩ V j`, the relative holonomy `c_i(p) * c_i(q)⁻¹` is
independent of the chart index `i`. -/
lemma chart_transition_eq_of_isConnected {X G : Type*} [TopologicalSpace X] [Group G] {k : ℕ}
    {V : Fin k → Set X} {c : Fin k → X → G}
    (hlc : HasLocallyConstantTransitions V c) {i j : Fin k} {K : Set X}
    (hK : IsConnected K) (hKi : K ⊆ V i) (hKj : K ⊆ V j) {p q : X} (hp : p ∈ K) (hq : q ∈ K) :
    c i p * (c i q)⁻¹ = c j p * (c j q)⁻¹ := by
  let g0 : G := (c i p)⁻¹ * c j p
  let A : Set X := { x ∈ K | (c i x)⁻¹ * c j x = g0 }
  let B : Set X := { x ∈ K | (c i x)⁻¹ * c j x ≠ g0 }
  have hA_open : ∃ U : Set X, IsOpen U ∧ A = K ∩ U := by
    refine ⟨⋃ (x : X) (hx : x ∈ A), (hlc i j x ⟨hKi hx.1, hKj hx.1⟩).choose,
      isOpen_iUnion fun x => isOpen_iUnion fun (hx : x ∈ A) =>
        (hlc i j x ⟨hKi hx.1, hKj hx.1⟩).choose_spec.1, ?_⟩
    ext y
    constructor
    · intro hy
      refine ⟨hy.1, Set.mem_iUnion₂.mpr ⟨y, hy, ?_⟩⟩
      exact (hlc i j y ⟨hKi hy.1, hKj hy.1⟩).choose_spec.2.1
    · rintro ⟨hyK, hyU⟩
      obtain ⟨x, hxA, hyW⟩ := Set.mem_iUnion₂.mp hyU
      have heq := (hlc i j x ⟨hKi hxA.1, hKj hxA.1⟩).choose_spec.2.2 y ⟨hyW, hKi hyK, hKj hyK⟩
      exact ⟨hyK, heq.trans hxA.2⟩
  have hB_open : ∃ U : Set X, IsOpen U ∧ B = K ∩ U := by
    refine ⟨⋃ (x : X) (hx : x ∈ B), (hlc i j x ⟨hKi hx.1, hKj hx.1⟩).choose,
      isOpen_iUnion fun x => isOpen_iUnion fun (hx : x ∈ B) =>
        (hlc i j x ⟨hKi hx.1, hKj hx.1⟩).choose_spec.1, ?_⟩
    ext y
    constructor
    · intro hy
      refine ⟨hy.1, Set.mem_iUnion₂.mpr ⟨y, hy, ?_⟩⟩
      exact (hlc i j y ⟨hKi hy.1, hKj hy.1⟩).choose_spec.2.1
    · rintro ⟨hyK, hyU⟩
      obtain ⟨x, hxB, hyW⟩ := Set.mem_iUnion₂.mp hyU
      have heq := (hlc i j x ⟨hKi hxB.1, hKj hxB.1⟩).choose_spec.2.2 y ⟨hyW, hKi hyK, hKj hyK⟩
      exact ⟨hyK, fun h => hxB.2 (heq.symm.trans h)⟩
  obtain ⟨UA, hUA_open, hUA_eq⟩ := hA_open
  obtain ⟨UB, hUB_open, hUB_eq⟩ := hB_open
  have hsub : K ⊆ UA ∪ UB := fun x hx => by
    by_cases h : (c i x)⁻¹ * c j x = g0
    · left; exact (hUA_eq.subset ⟨hx, h⟩).2
    · right; exact (hUB_eq.subset ⟨hx, h⟩).2
  have hdisj : (K ∩ (UA ∩ UB)).Nonempty → False := by
    rintro ⟨x, hxK, hxA, hxB⟩
    have h1 : x ∈ A := hUA_eq.symm.subset ⟨hxK, hxA⟩
    have h2 : x ∈ B := hUB_eq.symm.subset ⟨hxK, hxB⟩
    exact h2.2 h1.2
  have hqA : q ∈ A := by
    by_contra hq_notA
    have hqB : q ∈ B := ⟨hq, fun h => hq_notA ⟨hq, h⟩⟩
    have hneA : (K ∩ UA).Nonempty := ⟨p, hUA_eq.subset ⟨hp, rfl⟩⟩
    have hneB : (K ∩ UB).Nonempty := ⟨q, hUB_eq.subset hqB⟩
    exact hdisj (hK.isPreconnected UA UB hUA_open hUB_open hsub hneA hneB)
  have hrel : (c i q)⁻¹ * c j q = (c i p)⁻¹ * c j p := hqA.2
  calc c i p * (c i q)⁻¹
      = c i p * ((c i q)⁻¹ * c j q) * (c j q)⁻¹ := by group
    _ = c i p * ((c i p)⁻¹ * c j p) * (c j q)⁻¹ := by rw [hrel]
    _ = c j p * (c j q)⁻¹ := by group

/-- Subdivision of `[0, 1]^2` into `N × N` grid squares (with `N = m * M`, `M ≥ 1`) each mapping
into a single open set `V i` of the finite open cover. -/
lemma exists_grid_subdivision {X : Type*} [TopologicalSpace X] {k : ℕ}
    {V : Fin k → Set X} (hV_open : ∀ i, IsOpen (V i))
    {F : ℝ × ℝ → X} (hF_cont : ContinuousOn F (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (hF_mem : ∀ z ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, ∃ i, F z ∈ V i)
    (m : ℕ) (hm : 0 < m) :
    ∃ M : ℕ, 0 < M ∧
      ∀ (a b : ℕ), a < m * M → b < m * M →
        ∃ i : Fin k,
          F '' (Set.Icc ((a : ℝ) / ((m * M : ℕ) : ℝ)) (((a : ℝ) + 1) / ((m * M : ℕ) : ℝ)) ×ˢ
            Set.Icc ((b : ℝ) / ((m * M : ℕ) : ℝ)) (((b : ℝ) + 1) / ((m * M : ℕ) : ℝ))) ⊆ V i := by
  let S : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hS_comp : IsCompact S := isCompact_Icc.prod isCompact_Icc
  let U : Fin k → Set (ℝ × ℝ) := fun i =>
    { z | ∃ W : Set (ℝ × ℝ), IsOpen W ∧ z ∈ W ∧ S ∩ W ⊆ F ⁻¹' V i }
  have hU_open : ∀ i, IsOpen (U i) := by
    intro i
    rw [isOpen_iff_forall_mem_open]
    rintro z ⟨W, hW_open, hzW, hSW⟩
    exact ⟨W, fun y hy => ⟨W, hW_open, hy, hSW⟩, hW_open, hzW⟩
  have hS_cov : S ⊆ ⋃ i, U i := by
    intro z hz
    obtain ⟨i, hi⟩ := hF_mem z hz
    have hnhds : F ⁻¹' V i ∈ nhdsWithin z S :=
      (hF_cont z hz) ((hV_open i).mem_nhds hi)
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hnhds
    obtain ⟨t, ht_nhds, htsub⟩ := hnhds
    obtain ⟨W, hWt, hW_open, hzW⟩ := mem_nhds_iff.mp ht_nhds
    refine Set.mem_iUnion.mpr ⟨i, W, hW_open, hzW, ?_⟩
    intro y ⟨hyS, hyW⟩
    exact htsub ⟨hWt hyW, hyS⟩
  obtain ⟨δ, hδ_pos, hleb⟩ := lebesgue_number_lemma_of_metric hS_comp hU_open hS_cov
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / (δ * (m : ℝ)))
  have hM_pos : 0 < M := by
    by_contra h
    have hM0 : M = 0 := Nat.eq_zero_of_not_pos h
    subst hM0
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hpos : (0 : ℝ) < 2 / (δ * (m : ℝ)) := by positivity
    linarith
  refine ⟨M, hM_pos, fun a b ha hb => ?_⟩
  let N : ℕ := m * M
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hm hM_pos)
  have hinv_lt : (1 : ℝ) / (N : ℝ) < δ := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hN_eq : (N : ℝ) = (m : ℝ) * (M : ℝ) := by push_cast [N]; ring
    rw [div_lt_iff₀ hN_pos, hN_eq]
    have h1 : 2 < (M : ℝ) * (δ * (m : ℝ)) := by
      rwa [div_lt_iff₀ (mul_pos hδ_pos hm_pos)] at hM
    nlinarith
  let z0 : ℝ × ℝ := ((a : ℝ) / (N : ℝ), (b : ℝ) / (N : ℝ))
  have hz0_S : z0 ∈ S := by
    refine ⟨⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩⟩
    · exact (div_le_one hN_pos).mpr (by exact_mod_cast le_of_lt ha)
    · exact (div_le_one hN_pos).mpr (by exact_mod_cast le_of_lt hb)
  obtain ⟨i, hi⟩ := hleb z0 hz0_S
  refine ⟨i, ?_⟩
  rintro _ ⟨z, ⟨⟨hz1_lo, hz1_hi⟩, ⟨hz2_lo, hz2_hi⟩⟩, rfl⟩
  have hz_S : z ∈ S := by
    refine ⟨⟨le_trans (by positivity) hz1_lo, ?_⟩, ⟨le_trans (by positivity) hz2_lo, ?_⟩⟩
    · refine le_trans hz1_hi ((div_le_one hN_pos).mpr ?_)
      exact_mod_cast Nat.succ_le_of_lt ha
    · refine le_trans hz2_hi ((div_le_one hN_pos).mpr ?_)
      exact_mod_cast Nat.succ_le_of_lt hb
  have hz_ball : z ∈ Metric.ball z0 δ := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    constructor
    · rw [Real.dist_eq, abs_lt]
      have hsub1 : z.1 - (a : ℝ) / (N : ℝ) ≤ 1 / (N : ℝ) := by
        have : (((a : ℝ) + 1) / (N : ℝ)) - (a : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by ring
        linarith
      constructor <;> linarith
    · rw [Real.dist_eq, abs_lt]
      have hsub2 : z.2 - (b : ℝ) / (N : ℝ) ≤ 1 / (N : ℝ) := by
        have : (((b : ℝ) + 1) / (N : ℝ)) - (b : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by ring
        linarith
      constructor <;> linarith
  obtain ⟨W, _, hzW, hSW⟩ := hi hz_ball
  exact hSW ⟨hz_S, hzW⟩

/-- Holonomy of a continuous path segment `[t₁, t₂] → X` contained in some chart `V i`. -/
noncomputable def segHol {X G : Type*} [Group G] {k : ℕ} (V : Fin k → Set X) (c : Fin k → X → G)
    (α : ℝ → X) (t₁ t₂ : ℝ) (h : ∃ i, α '' Set.Icc t₁ t₂ ⊆ V i) : G :=
  c h.choose (α t₁) * (c h.choose (α t₂))⁻¹

lemma segHol_eq_of_subset {X G : Type*} [TopologicalSpace X] [Group G] {k : ℕ}
    {V : Fin k → Set X} {c : Fin k → X → G}
    (hlc : HasLocallyConstantTransitions V c) {α : ℝ → X} {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (hα : ContinuousOn α (Set.Icc t₁ t₂)) {i : Fin k} (hi : α '' Set.Icc t₁ t₂ ⊆ V i)
    (h : ∃ j, α '' Set.Icc t₁ t₂ ⊆ V j) :
    segHol V c α t₁ t₂ h = c i (α t₁) * (c i (α t₂))⁻¹ := by
  unfold segHol
  have hK : IsConnected (α '' Set.Icc t₁ t₂) := (isConnected_Icc ht).image α hα
  exact chart_transition_eq_of_isConnected hlc hK h.choose_spec hi
    ⟨t₁, Set.left_mem_Icc.mpr ht, rfl⟩ ⟨t₂, Set.right_mem_Icc.mpr ht, rfl⟩

/-- Product of a list of group elements. -/
def listProd {G : Type*} [Group G] : List G → G
  | [] => 1
  | a :: l => a * listProd l

lemma listProd_append {G : Type*} [Group G] (l₁ l₂ : List G) :
    listProd (l₁ ++ l₂) = listProd l₁ * listProd l₂ := by
  induction l₁ with
  | nil => simp [listProd]
  | cons a l ih => simp [listProd, ih, mul_assoc]

lemma listProd_eq_one_of_forall {G : Type*} [Group G] (l : List G) (h : ∀ x ∈ l, x = 1) :
    listProd l = 1 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp [listProd, h a (List.mem_cons_self), ih fun x hx => h x (List.mem_cons_of_mem a hx)]

/-- Row-to-row conjugation identity on a rectangular `N × N` grid. -/
lemma grid_row_conjugate {G : Type*} [Group G] (N : ℕ)
    (eh0 eh1 ev : ℕ → G)
    (hsq : ∀ a < N, eh0 a * ev (a + 1) = ev a * eh1 a) :
    listProd ((List.range N).map eh0) * ev N = ev 0 * listProd ((List.range N).map eh1) := by
  induction N with
  | zero => simp [listProd]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_append, listProd_append, listProd_append]
    simp only [List.map_singleton, listProd, mul_one]
    have hih := ih (fun a ha => hsq a (Nat.lt_succ_of_lt ha))
    have hlast := hsq n (Nat.lt_succ_self n)
    calc listProd ((List.range n).map eh0) * eh0 n * ev (n + 1)
        = listProd ((List.range n).map eh0) * (eh0 n * ev (n + 1)) := by rw [mul_assoc]
      _ = listProd ((List.range n).map eh0) * (ev n * eh1 n) := by rw [hlast]
      _ = (listProd ((List.range n).map eh0) * ev n) * eh1 n := by rw [mul_assoc]
      _ = (ev 0 * listProd ((List.range n).map eh1)) * eh1 n := by rw [hih]
      _ = ev 0 * (listProd ((List.range n).map eh1) * eh1 n) := by rw [mul_assoc]

/-- Telescoping product of `c(f k) * c(f (k+1))⁻¹` over a contiguous range. -/
lemma listProd_telescope {G : Type*} [Group G] (g : ℕ → G) (start len : ℕ) :
    listProd ((List.range len).map fun j => g (start + j) * (g (start + j + 1))⁻¹) =
      g start * (g (start + len))⁻¹ := by
  induction len with
  | zero => simp [listProd]
  | succ n ih =>
    rw [List.range_succ, List.map_append, listProd_append, ih]
    simp only [List.map_singleton, listProd, mul_one]
    have h1 : start + n + 1 = start + (n + 1) := by omega
    rw [h1]
    group

/-- Master grid-holonomy theorem: if a loop `γ : [0, 1] → X` admits a free null-homotopy
`F : [0, 1]^2 → ⋃ i, V i`, and `γ` maps each coarse interval `[r/m, (r+1)/m]` into `V (chart r)`,
then the coarse holonomy product around `γ` equals `1 ∈ G`. -/
lemma coarse_holonomy_eq_one_of_nullhomotopic {X G : Type*} [TopologicalSpace X] [Group G] {k : ℕ}
    {V : Fin k → Set X} (hV_open : ∀ i, IsOpen (V i)) {c : Fin k → X → G}
    (hlc : HasLocallyConstantTransitions V c)
    {F : ℝ × ℝ → X} (hF_cont : ContinuousOn F (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (hF_mem : ∀ z ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, ∃ i, F z ∈ V i)
    (hF_top : ∃ x0, ∀ s ∈ Set.Icc (0 : ℝ) 1, F (s, 1) = x0)
    (hF_side : ∀ τ ∈ Set.Icc (0 : ℝ) 1, F (0, τ) = F (1, τ))
    (m : ℕ) (hm : 0 < m) (chart : ℕ → Fin k)
    (hchart : ∀ r < m,
      (fun s => F (s, 0)) '' Set.Icc ((r : ℝ) / m) (((r : ℝ) + 1) / m) ⊆ V (chart r)) :
    listProd ((List.range m).map fun r =>
      c (chart r) (F ((r : ℝ) / m, 0)) * (c (chart r) (F (((r : ℝ) + 1) / m, 0)))⁻¹) = 1 := by
  obtain ⟨M, hM_pos, hgrid⟩ := exists_grid_subdivision hV_open hF_cont hF_mem m hm
  let N : ℕ := m * M
  have hN_pos : 0 < N := Nat.mul_pos hm hM_pos
  have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  -- Horizontal edge holonomy for a < N, b ≤ N
  have hH_ex : ∀ (a b : ℕ), a < N → b ≤ N →
      ∃ i, (fun s => F (s, (b : ℝ) / N)) ''
        Set.Icc ((a : ℝ) / N) (((a : ℝ) + 1) / N) ⊆ V i := by
    intro a b ha hb
    by_cases hblt : b < N
    · obtain ⟨i, hi⟩ := hgrid a b ha hblt
      refine ⟨i, ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      exact hi ⟨(s, (b : ℝ) / N), ⟨hs, Set.left_mem_Icc.mpr (by
        have : (b : ℝ) ≤ (b : ℝ) + 1 := by linarith
        exact div_le_div_of_nonneg_right this hN_rpos.le)⟩, rfl⟩
    · have hbN : b = N := le_antisymm hb (Nat.le_of_not_lt hblt)
      subst hbN
      obtain ⟨i, hi⟩ := hgrid a (N - 1) ha (Nat.sub_lt hN_pos Nat.one_pos)
      refine ⟨i, ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      have hN1 : (((N - 1 : ℕ) : ℝ) + 1) / (N : ℝ) = (N : ℝ) / (N : ℝ) := by
        congr 1
        have h1 : (N - 1 : ℕ) + 1 = N := Nat.sub_add_cancel hN_pos
        exact_mod_cast h1
      refine hi ⟨(s, (N : ℝ) / (N : ℝ)), ⟨hs, ?_⟩, rfl⟩
      rw [← hN1]
      exact Set.right_mem_Icc.mpr (div_le_div_of_nonneg_right (by linarith) hN_rpos.le)
  -- Vertical edge holonomy for a ≤ N, b < N
  have hV_ex : ∀ (a b : ℕ), a ≤ N → b < N →
      ∃ i, (fun τ => F ((a : ℝ) / N, τ)) ''
        Set.Icc ((b : ℝ) / N) (((b : ℝ) + 1) / N) ⊆ V i := by
    intro a b ha hb
    by_cases halt : a < N
    · obtain ⟨i, hi⟩ := hgrid a b halt hb
      refine ⟨i, ?_⟩
      rintro _ ⟨τ, hτ, rfl⟩
      exact hi ⟨((a : ℝ) / N, τ), ⟨Set.left_mem_Icc.mpr
        (div_le_div_of_nonneg_right (by linarith) hN_rpos.le), hτ⟩, rfl⟩
    · have haN : a = N := le_antisymm ha (Nat.le_of_not_lt halt)
      subst haN
      obtain ⟨i, hi⟩ := hgrid (N - 1) b (Nat.sub_lt hN_pos Nat.one_pos) hb
      refine ⟨i, ?_⟩
      rintro _ ⟨τ, hτ, rfl⟩
      have hN1 : (((N - 1 : ℕ) : ℝ) + 1) / (N : ℝ) = (N : ℝ) / (N : ℝ) := by
        congr 1
        have h1 : (N - 1 : ℕ) + 1 = N := Nat.sub_add_cancel hN_pos
        exact_mod_cast h1
      refine hi ⟨((N : ℝ) / (N : ℝ), τ), ⟨?_, hτ⟩, rfl⟩
      rw [← hN1]
      exact Set.right_mem_Icc.mpr (div_le_div_of_nonneg_right (by linarith) hN_rpos.le)
  let eh (b a : ℕ) : G :=
    if h : a < N ∧ b ≤ N then
      segHol V c (fun s => F (s, (b : ℝ) / N)) ((a : ℝ) / N) (((a : ℝ) + 1) / N) (hH_ex a b h.1 h.2)
    else 1
  let ev (b a : ℕ) : G :=
    if h : a ≤ N ∧ b < N then
      segHol V c (fun τ => F ((a : ℝ) / N, τ)) ((b : ℝ) / N) (((b : ℝ) + 1) / N) (hV_ex a b h.1 h.2)
    else 1
  have hcontH : ∀ (a b : ℕ), a < N → b ≤ N →
      ContinuousOn (fun s => F (s, (b : ℝ) / N)) (Set.Icc ((a : ℝ) / N) (((a : ℝ) + 1) / N)) := by
    intro a b ha hb
    refine hF_cont.comp (continuous_id.prodMk continuous_const).continuousOn ?_
    rintro s ⟨hs1, hs2⟩
    refine ⟨⟨le_trans (by positivity) hs1, le_trans hs2 ((div_le_one hN_rpos).mpr
      (by exact_mod_cast Nat.succ_le_of_lt ha))⟩,
      ⟨by positivity, (div_le_one hN_rpos).mpr (by exact_mod_cast hb)⟩⟩
  have hcontV : ∀ (a b : ℕ), a ≤ N → b < N →
      ContinuousOn (fun τ => F ((a : ℝ) / N, τ)) (Set.Icc ((b : ℝ) / N) (((b : ℝ) + 1) / N)) := by
    intro a b ha hb
    refine hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn ?_
    rintro τ ⟨hτ1, hτ2⟩
    refine ⟨⟨by positivity, (div_le_one hN_rpos).mpr (by exact_mod_cast ha)⟩,
      ⟨le_trans (by positivity) hτ1, le_trans hτ2 ((div_le_one hN_rpos).mpr
        (by exact_mod_cast Nat.succ_le_of_lt hb))⟩⟩
  -- Every grid square commutes
  have hsq : ∀ (b a : ℕ), b < N → a < N → eh b a * ev b (a + 1) = ev b a * eh (b + 1) a := by
    intro b a hb ha
    obtain ⟨i, hi⟩ := hgrid a b ha hb
    have hle_a : (a : ℝ) / N ≤ ((a : ℝ) + 1) / N :=
      div_le_div_of_nonneg_right (by linarith) hN_rpos.le
    have hle_b : (b : ℝ) / N ≤ ((b : ℝ) + 1) / N :=
      div_le_div_of_nonneg_right (by linarith) hN_rpos.le
    have heh0 : eh b a =
        c i (F ((a : ℝ) / N, (b : ℝ) / N)) * (c i (F (((a : ℝ) + 1) / N, (b : ℝ) / N)))⁻¹ := by
      simp only [eh, ha, le_of_lt hb, and_self, ↓reduceDIte]
      exact segHol_eq_of_subset hlc hle_a (hcontH a b ha (le_of_lt hb))
        (by
          rintro _ ⟨s, hs, rfl⟩
          exact hi ⟨(s, (b : ℝ) / N), ⟨hs, Set.left_mem_Icc.mpr hle_b⟩, rfl⟩) _
    have heh1 : eh (b + 1) a =
        c i (F ((a : ℝ) / N, ((b : ℝ) + 1) / N)) *
          (c i (F (((a : ℝ) + 1) / N, ((b : ℝ) + 1) / N)))⁻¹ := by
      have hb1 : b + 1 ≤ N := Nat.succ_le_of_lt hb
      simp only [eh, ha, hb1, and_self, ↓reduceDIte, Nat.cast_add, Nat.cast_one]
      exact segHol_eq_of_subset hlc hle_a (by simpa using hcontH a (b + 1) ha hb1)
        (by
          rintro _ ⟨s, hs, rfl⟩
          exact hi ⟨(s, ((b : ℝ) + 1) / N), ⟨hs, Set.right_mem_Icc.mpr hle_b⟩, rfl⟩) _
    have hev0 : ev b a =
        c i (F ((a : ℝ) / N, (b : ℝ) / N)) * (c i (F ((a : ℝ) / N, ((b : ℝ) + 1) / N)))⁻¹ := by
      simp only [ev, le_of_lt ha, hb, and_self, ↓reduceDIte]
      exact segHol_eq_of_subset hlc hle_b (hcontV a b (le_of_lt ha) hb)
        (by
          rintro _ ⟨τ, hτ, rfl⟩
          exact hi ⟨((a : ℝ) / N, τ), ⟨Set.left_mem_Icc.mpr hle_a, hτ⟩, rfl⟩) _
    have hev1 : ev b (a + 1) =
        c i (F (((a : ℝ) + 1) / N, (b : ℝ) / N)) *
          (c i (F (((a : ℝ) + 1) / N, ((b : ℝ) + 1) / N)))⁻¹ := by
      have ha1 : a + 1 ≤ N := Nat.succ_le_of_lt ha
      simp only [ev, ha1, hb, and_self, ↓reduceDIte, Nat.cast_add, Nat.cast_one]
      exact segHol_eq_of_subset hlc hle_b (by simpa using hcontV (a + 1) b ha1 hb)
        (by
          rintro _ ⟨τ, hτ, rfl⟩
          exact hi ⟨(((a : ℝ) + 1) / N, τ), ⟨Set.right_mem_Icc.mpr hle_a, hτ⟩, rfl⟩) _
    rw [heh0, heh1, hev0, hev1]
    group
  -- Left and right vertical edges agree
  have hev_side : ∀ b < N, ev b N = ev b 0 := by
    intro b hb
    have hle_b : (b : ℝ) / N ≤ ((b : ℝ) + 1) / N :=
      div_le_div_of_nonneg_right (by linarith) hN_rpos.le
    obtain ⟨i, hi⟩ := hV_ex 0 b (Nat.zero_le N) hb
    have hfun_eq : ∀ τ ∈ Set.Icc ((b : ℝ) / N) (((b : ℝ) + 1) / N),
        F ((N : ℝ) / N, τ) = F ((0 : ℝ) / N, τ) := by
      intro τ ⟨hτ1, hτ2⟩
      rw [div_self hN_rpos.ne', zero_div]
      exact (hF_side τ ⟨le_trans (by positivity) hτ1,
        le_trans hτ2 ((div_le_one hN_rpos).mpr (by exact_mod_cast Nat.succ_le_of_lt hb))⟩).symm
    have hsubN : (fun τ => F ((N : ℝ) / N, τ)) ''
        Set.Icc ((b : ℝ) / N) (((b : ℝ) + 1) / N) ⊆ V i := by
      rintro _ ⟨τ, hτ, rfl⟩
      dsimp only
      rw [hfun_eq τ hτ]
      exact hi ⟨τ, hτ, by simp⟩
    have hi0 : (fun τ => F (0 / (N : ℝ), τ)) ''
        Set.Icc ((b : ℝ) / N) (((b : ℝ) + 1) / N) ⊆ V i := by
      simpa using hi
    simp only [ev, le_refl, Nat.zero_le, hb, and_self, ↓reduceDIte, Nat.cast_zero]
    rw [segHol_eq_of_subset hlc hle_b (hcontV N b le_rfl hb) hsubN,
      segHol_eq_of_subset hlc hle_b (by simpa using hcontV 0 b (Nat.zero_le N) hb) hi0,
      hfun_eq _ (Set.left_mem_Icc.mpr hle_b), hfun_eq _ (Set.right_mem_Icc.mpr hle_b)]
  -- Top row holonomy is 1
  have htop_row : listProd ((List.range N).map (eh N)) = 1 := by
    obtain ⟨x0, hx0⟩ := hF_top
    apply listProd_eq_one_of_forall
    intro g hg
    obtain ⟨a, ha_mem, rfl⟩ := List.mem_map.mp hg
    have ha : a < N := List.mem_range.mp ha_mem
    simp only [eh, ha, le_refl, and_self, ↓reduceDIte]
    have h1 : F ((a : ℝ) / N, (N : ℝ) / N) = x0 := by
      rw [div_self hN_rpos.ne']
      exact hx0 _ ⟨by positivity,
        (div_le_one hN_rpos).mpr (by exact_mod_cast le_of_lt ha)⟩
    have h2 : F (((a : ℝ) + 1) / N, (N : ℝ) / N) = x0 := by
      rw [div_self hN_rpos.ne']
      exact hx0 _ ⟨by positivity,
        (div_le_one hN_rpos).mpr (by exact_mod_cast Nat.succ_le_of_lt ha)⟩
    unfold segHol
    dsimp only
    rw [h1, h2, mul_inv_cancel]
  -- Downward induction gives rowHol b = 1 for all b ≤ N, hence rowHol 0 = 1
  have hrow_one : ∀ d ≤ N, listProd ((List.range N).map (eh (N - d))) = 1 := by
    intro d hd
    induction d with
    | zero => simpa using htop_row
    | succ d' ih =>
      have hb : N - (d' + 1) < N := by omega
      have hb1 : N - (d' + 1) + 1 = N - d' := by omega
      have hconj := grid_row_conjugate N (eh (N - (d' + 1))) (eh (N - (d' + 1) + 1))
        (ev (N - (d' + 1))) (fun a ha => hsq (N - (d' + 1)) a hb ha)
      rw [hb1, ih (Nat.le_of_succ_le hd), hev_side _ hb, mul_one] at hconj
      exact mul_right_cancel (hconj.trans (one_mul _).symm)
  have hbot_fine : listProd ((List.range N).map (eh 0)) = 1 := by
    have := hrow_one N le_rfl
    simpa using this
  -- Relate fine bottom row (length m * M) to coarse bottom row (length m)
  have hfine_eq_coarse :
      ∀ r ≤ m,
        listProd ((List.range (r * M)).map (eh 0)) =
          listProd ((List.range r).map fun q =>
            c (chart q) (F ((q : ℝ) / m, 0)) * (c (chart q) (F (((q : ℝ) + 1) / m, 0)))⁻¹) := by
    intro r hr
    induction r with
    | zero => simp [listProd]
    | succ q ih =>
      have hq : q < m := Nat.lt_of_succ_le hr
      have hsplit : List.range ((q + 1) * M) =
          List.range (q * M) ++ (List.range M).map (fun j => q * M + j) := by
        have hmul : (q + 1) * M = q * M + M := by ring
        rw [hmul, List.range_add]
      rw [hsplit, List.map_append, listProd_append, ih (le_of_lt hq),
        List.range_succ, List.map_append, listProd_append]
      congr 1
      simp only [List.map_singleton, listProd, mul_one, List.map_map]
      have hblock :
          ((List.range M).map (eh 0 ∘ fun j => q * M + j)) =
            (List.range M).map fun j =>
              c (chart q) (F (((q * M + j : ℕ) : ℝ) / N, 0)) *
                (c (chart q) (F (((q * M + j + 1 : ℕ) : ℝ) / N, 0)))⁻¹ := by
        refine List.map_congr_left fun j hj => ?_
        have hjM : j < M := List.mem_range.mp hj
        have haN : q * M + j < N := by
          change q * M + j < m * M
          calc q * M + j < q * M + M := Nat.add_lt_add_left hjM _
            _ = (q + 1) * M := by ring
            _ ≤ m * M := Nat.mul_le_mul_right M (Nat.succ_le_of_lt hq)
        simp only [Function.comp_apply, eh, haN, Nat.zero_le, and_self, ↓reduceDIte,
          Nat.cast_zero, zero_div]
        have hle_a : ((q * M + j : ℕ) : ℝ) / N ≤ (((q * M + j : ℕ) : ℝ) + 1) / N :=
          div_le_div_of_nonneg_right (by linarith) hN_rpos.le
        have hsub : (fun s => F (s, 0)) ''
            Set.Icc (((q * M + j : ℕ) : ℝ) / N) ((((q * M + j : ℕ) : ℝ) + 1) / N) ⊆
              V (chart q) := by
          refine Set.Subset.trans (Set.image_mono ?_) (hchart q hq)
          intro s ⟨hs1, hs2⟩
          have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
          have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
          have hlo : (q : ℝ) / (m : ℝ) ≤ ((q * M + j : ℕ) : ℝ) / (N : ℝ) := by
            rw [div_le_div_iff₀ hm_rpos hN_rpos]
            push_cast [N]
            have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
            nlinarith
          have hhi : (((q * M + j : ℕ) : ℝ) + 1) / (N : ℝ) ≤ ((q : ℝ) + 1) / (m : ℝ) := by
            rw [div_le_div_iff₀ hN_rpos hm_rpos]
            push_cast [N]
            have hj1 : (j : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hjM
            nlinarith
          exact ⟨le_trans hlo hs1, le_trans hs2 hhi⟩
        rw [segHol_eq_of_subset hlc hle_a
          (by simpa using hcontH (q * M + j) 0 haN (Nat.zero_le N)) hsub]
        simp [Nat.cast_add, Nat.cast_one]
      rw [hblock]
      have htel := listProd_telescope (fun n => c (chart q) (F ((n : ℝ) / N, 0))) (q * M) M
      rw [htel]
      have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hM_pos)
      have heq1 : ((q * M : ℕ) : ℝ) / (N : ℝ) = (q : ℝ) / (m : ℝ) := by
        push_cast [N]; field_simp [hM_ne]
      have heq2 : ((q * M + M : ℕ) : ℝ) / (N : ℝ) = ((q : ℝ) + 1) / (m : ℝ) := by
        push_cast [N]; field_simp [hM_ne]
      rw [heq1, heq2]
  rw [← hfine_eq_coarse m le_rfl]
  exact hbot_fine

/-! ### Part 2: Non-Contractibility of `gamma1` and `gamma2` -/

/-- Auxiliary trig bound: `|Real.sin θ| / Real.sqrt 2 < 1 / 5` whenever `|θ| ≤ Real.pi / 16`. -/
lemma abs_sin_div_sqrt_two_lt_fifth {θ : ℝ} (hθ : |θ| ≤ Real.pi / 16) :
    |Real.sin θ| / Real.sqrt 2 < 1 / 5 := by
  have hsq2 : (14 / 10 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq2_pos : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hsin : |Real.sin θ| ≤ |θ| := Real.abs_sin_le_abs
  rw [div_lt_iff₀ hsq2_pos]
  nlinarith

lemma gamma1_not_contractible {S : Set (Fin 4 → ℝ)}
    (hS : ∀ x ∈ S, 0 < (x 0) ^ 2 + (x 1) ^ 2)
    (H : ℝ × ℝ → Fin 4 → ℝ)
    (hH_cont : ContinuousOn H (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (hH_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ τ ∈ Set.Icc (0 : ℝ) 1, H (s, τ) ∈ S)
    (hH_bot : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      H (s, 0) = ![Real.cos (2 * Real.pi * s) / Real.sqrt 2,
        Real.sin (2 * Real.pi * s) / Real.sqrt 2, 1 / Real.sqrt 2, 0])
    (hH_top : ∃ c ∈ S, ∀ s ∈ Set.Icc (0 : ℝ) 1, H (s, 1) = c)
    (hH_side : ∀ τ ∈ Set.Icc (0 : ℝ) 1, H (0, τ) = H (1, τ)) : False := by
  let W : Fin 2 → Set (Fin 4 → ℝ) :=
    ![{ x | ¬ (x 1 = 0 ∧ 0 ≤ x 0) }, { x | 0 < x 0 }]
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let c : Fin 2 → (Fin 4 → ℝ) → Equiv.Perm (Fin 2) :=
    ![fun _ => 1, fun x => if 0 < x 1 then σ else 1]
  have hW_open : ∀ i, IsOpen (W i) := by
    intro i; fin_cases i
    · change IsOpen { x : Fin 4 → ℝ | ¬ (x 1 = 0 ∧ 0 ≤ x 0) }
      have hcl : IsClosed { x : Fin 4 → ℝ | x 1 = 0 ∧ 0 ≤ x 0 } :=
        (isClosed_eq (continuous_apply 1) continuous_const).inter
          (isClosed_le continuous_const (continuous_apply 0))
      exact hcl.isOpen_compl
    · exact isOpen_lt continuous_const (continuous_apply 0)
  have hlc : HasLocallyConstantTransitions W c := by
    intro i j p ⟨hpi, hpj⟩
    fin_cases i <;> fin_cases j
    · exact ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun _ _ => rfl⟩
    · have hp1 : p 1 ≠ 0 := fun h0 => hpi ⟨h0, le_of_lt hpj⟩
      by_cases hpos : 0 < p 1
      · refine ⟨{ q | 0 < q 1 }, isOpen_lt continuous_const (continuous_apply 1), hpos,
          fun q ⟨hqpos, _⟩ => by
            change 0 < q 1 at hqpos
            simp [c, hpos, hqpos]⟩
      · have hneg : p 1 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hp1
        refine ⟨{ q | q 1 < 0 }, isOpen_lt (continuous_apply 1) continuous_const, hneg,
          fun q ⟨hqneg, _⟩ => by
            change q 1 < 0 at hqneg
            have h1 : ¬ (0 < q 1) := not_lt.mpr (le_of_lt hqneg)
            simp [c, hpos, h1]⟩
    · have hp1 : p 1 ≠ 0 := fun h0 => hpj ⟨h0, le_of_lt hpi⟩
      by_cases hpos : 0 < p 1
      · refine ⟨{ q | 0 < q 1 }, isOpen_lt continuous_const (continuous_apply 1), hpos,
          fun q ⟨hqpos, _⟩ => by
            change 0 < q 1 at hqpos
            simp [c, hpos, hqpos]⟩
      · have hneg : p 1 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hp1
        refine ⟨{ q | q 1 < 0 }, isOpen_lt (continuous_apply 1) continuous_const, hneg,
          fun q ⟨hqneg, _⟩ => by
            change q 1 < 0 at hqneg
            have h1 : ¬ (0 < q 1) := not_lt.mpr (le_of_lt hqneg)
            simp [c, hpos, h1]⟩
    · exact ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun _ _ => by simp⟩
  have hmem : ∀ z ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, ∃ i, H z ∈ W i := by
    rintro ⟨s, τ⟩ ⟨hs, hτ⟩
    have hpos := hS _ (hH_mem s hs τ hτ)
    by_cases h0 : 0 < H (s, τ) 0
    · exact ⟨1, h0⟩
    · refine ⟨0, fun ⟨h1, h0le⟩ => ?_⟩
      have h0eq : H (s, τ) 0 = 0 := le_antisymm (not_lt.mp h0) h0le
      rw [h0eq, h1] at hpos; norm_num at hpos
  let chart : ℕ → Fin 2 := fun r => if r = 0 ∨ r = 7 then 1 else 0
  have hsq2_pos : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hchart : ∀ (r : ℕ), r < 8 →
      (fun s => H (s, 0)) '' Set.Icc ((r : ℝ) / 8) (((r : ℝ) + 1) / 8) ⊆ W (chart r) := by
    intro r hr
    rintro _ ⟨s, ⟨hs1, hs2⟩, rfl⟩
    have hs01 : s ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_trans (by positivity) hs1, le_trans hs2 (by
        have : (r : ℝ) + 1 ≤ 8 := by exact_mod_cast Nat.succ_le_of_lt hr
        linarith)⟩
    dsimp only
    rw [hH_bot s hs01]
    have hrc : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
    rcases hrc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change 0 < Real.cos (2 * Real.pi * s) / Real.sqrt 2
      refine div_pos (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩) hsq2_pos <;>
        norm_num at hs1 hs2 <;> nlinarith
    · change ¬ (Real.sin (2 * Real.pi * s) / Real.sqrt 2 = 0 ∧
        0 ≤ Real.cos (2 * Real.pi * s) / Real.sqrt 2)
      intro ⟨hsin, _⟩
      have hpos : 0 < Real.sin (2 * Real.pi * s) :=
        Real.sin_pos_of_pos_of_lt_pi (by norm_num at hs1; nlinarith) (by norm_num at hs2; nlinarith)
      exact ne_of_gt (div_pos hpos hsq2_pos) hsin
    · change ¬ (Real.sin (2 * Real.pi * s) / Real.sqrt 2 = 0 ∧
        0 ≤ Real.cos (2 * Real.pi * s) / Real.sqrt 2)
      intro ⟨hsin, _⟩
      have hpos : 0 < Real.sin (2 * Real.pi * s) :=
        Real.sin_pos_of_pos_of_lt_pi (by norm_num at hs1; nlinarith) (by norm_num at hs2; nlinarith)
      exact ne_of_gt (div_pos hpos hsq2_pos) hsin
    · change ¬ (Real.sin (2 * Real.pi * s) / Real.sqrt 2 = 0 ∧
        0 ≤ Real.cos (2 * Real.pi * s) / Real.sqrt 2)
      intro ⟨hsin, hcos⟩
      by_cases hs_half : s = 1 / 2
      · subst hs_half
        have : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
        rw [this, Real.cos_pi] at hcos
        have : (-1 : ℝ) / Real.sqrt 2 < 0 := div_neg_of_neg_of_pos (by norm_num) hsq2_pos
        linarith
      · have hslt : s < 1 / 2 := lt_of_le_of_ne (by norm_num at hs2; linarith) hs_half
        have hpos : 0 < Real.sin (2 * Real.pi * s) :=
          Real.sin_pos_of_pos_of_lt_pi (by norm_num at hs1; nlinarith) (by nlinarith)
        exact ne_of_gt (div_pos hpos hsq2_pos) hsin
    · change ¬ (Real.sin (2 * Real.pi * s) / Real.sqrt 2 = 0 ∧
        0 ≤ Real.cos (2 * Real.pi * s) / Real.sqrt 2)
      intro ⟨hsin, hcos⟩
      by_cases hs_half : s = 1 / 2
      · subst hs_half
        have : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
        rw [this, Real.cos_pi] at hcos
        have : (-1 : ℝ) / Real.sqrt 2 < 0 := div_neg_of_neg_of_pos (by norm_num) hsq2_pos
        linarith
      · have hsgt : 1 / 2 < s := lt_of_le_of_ne (by norm_num at hs1; linarith) (Ne.symm hs_half)
        have hneg : Real.sin (2 * Real.pi * s) < 0 := by
          have : Real.sin (2 * Real.pi * s) = Real.sin (2 * Real.pi * s - 2 * Real.pi) := by
            rw [Real.sin_sub_two_pi]
          rw [this]
          exact Real.sin_neg_of_neg_of_neg_pi_lt (by norm_num at hs2; nlinarith) (by nlinarith)
        exact ne_of_lt (div_neg_of_neg_of_pos hneg hsq2_pos) hsin
    · change ¬ (Real.sin (2 * Real.pi * s) / Real.sqrt 2 = 0 ∧
        0 ≤ Real.cos (2 * Real.pi * s) / Real.sqrt 2)
      intro ⟨hsin, _⟩
      have hneg : Real.sin (2 * Real.pi * s) < 0 := by
        rw [← Real.sin_sub_two_pi]
        exact Real.sin_neg_of_neg_of_neg_pi_lt (by norm_num at hs2; nlinarith)
          (by norm_num at hs1; nlinarith)
      exact ne_of_lt (div_neg_of_neg_of_pos hneg hsq2_pos) hsin
    · change ¬ (Real.sin (2 * Real.pi * s) / Real.sqrt 2 = 0 ∧
        0 ≤ Real.cos (2 * Real.pi * s) / Real.sqrt 2)
      intro ⟨hsin, _⟩
      have hneg : Real.sin (2 * Real.pi * s) < 0 := by
        rw [← Real.sin_sub_two_pi]
        exact Real.sin_neg_of_neg_of_neg_pi_lt (by norm_num at hs2; nlinarith)
          (by norm_num at hs1; nlinarith)
      exact ne_of_lt (div_neg_of_neg_of_pos hneg hsq2_pos) hsin
    · change 0 < Real.cos (2 * Real.pi * s) / Real.sqrt 2
      have hcos_eq : Real.cos (2 * Real.pi * s) = Real.cos (2 * Real.pi * s - 2 * Real.pi) := by
        rw [Real.cos_sub_two_pi]
      rw [hcos_eq]
      refine div_pos (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩) hsq2_pos <;>
        norm_num at hs1 hs2 <;> nlinarith
  have htop : ∃ x0, ∀ s ∈ Set.Icc (0 : ℝ) 1, H (s, 1) = x0 := by
    obtain ⟨x0, _, hx0⟩ := hH_top; exact ⟨x0, hx0⟩
  have hhol := coarse_holonomy_eq_one_of_nullhomotopic hW_open hlc hH_cont hmem htop hH_side
    8 (by norm_num) chart hchart
  have hval0 : c 1 (H (0, 0)) = 1 := by
    rw [hH_bot 0 ⟨le_rfl, zero_le_one⟩]
    simp [c]
  have hval18 : c 1 (H (1 / 8, 0)) = σ := by
    rw [hH_bot (1 / 8) ⟨by norm_num, by norm_num⟩]
    have hpos : 0 < Real.sin (2 * Real.pi * (1 / 8)) / Real.sqrt 2 :=
      div_pos (Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)) hsq2_pos
    change (if 0 < Real.sin (2 * Real.pi * (1 / 8)) / Real.sqrt 2 then σ else 1) = σ
    exact if_pos hpos
  have hval78 : c 1 (H (7 / 8, 0)) = 1 := by
    rw [hH_bot (7 / 8) ⟨by norm_num, by norm_num⟩]
    have hneg : Real.sin (2 * Real.pi * (7 / 8)) / Real.sqrt 2 < 0 := by
      refine div_neg_of_neg_of_pos ?_ hsq2_pos
      rw [← Real.sin_sub_two_pi]
      exact Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith) (by nlinarith)
    have hnot : ¬ (0 < Real.sin (2 * Real.pi * (7 / 8)) / Real.sqrt 2) := not_lt.mpr hneg.le
    change (if 0 < Real.sin (2 * Real.pi * (7 / 8)) / Real.sqrt 2 then σ else 1) = 1
    exact if_neg hnot
  have hval1 : c 1 (H (1, 0)) = 1 := by
    rw [hH_bot 1 ⟨zero_le_one, le_rfl⟩]
    have : 2 * Real.pi * 1 = 2 * Real.pi := by ring
    simp [c, this]
  have hcalc : listProd ((List.range 8).map fun r =>
      c (chart r) (H ((r : ℝ) / 8, 0)) * (c (chart r) (H (((r : ℝ) + 1) / 8, 0)))⁻¹) = σ⁻¹ := by
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append,
      List.map_singleton, listProd_append, listProd, chart]
    have h0 : ((0 : ℕ) : ℝ) / 8 = 0 := by norm_num
    have h1 : (((0 : ℕ) : ℝ) + 1) / 8 = 1 / 8 := by norm_num
    have h7 : ((7 : ℕ) : ℝ) / 8 = 7 / 8 := by norm_num
    have h8 : (((7 : ℕ) : ℝ) + 1) / 8 = 1 := by norm_num
    simp only [OfNat.ofNat_ne_zero, or_self, ↓reduceIte, true_or, or_true,
      (by decide : (1 : ℕ) ≠ 7), (by decide : (2 : ℕ) ≠ 7), (by decide : (3 : ℕ) ≠ 7),
      (by decide : (4 : ℕ) ≠ 7), (by decide : (5 : ℕ) ≠ 7), (by decide : (6 : ℕ) ≠ 7),
      h0, h1, h7, h8, hval0, hval18, hval78, hval1]
    simp [c]
  simp only [Nat.cast_ofNat] at hhol
  rw [hcalc] at hhol
  have hne : σ⁻¹ ≠ (1 : Equiv.Perm (Fin 2)) := by decide
  exact hne hhol

/-- Projection `Π(x) = (x₀² + x₁², x₂, x₃) ∈ ℝ³`. -/
def proj3 (x : Fin 4 → ℝ) : ℝ × ℝ × ℝ :=
  ((x 0) ^ 2 + (x 1) ^ 2, x 2, x 3)

lemma continuous_proj3 : Continuous proj3 :=
  (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)).prodMk
    ((continuous_apply 2).prodMk (continuous_apply 3))

lemma gamma2_not_contractible {S : Set (Fin 4 → ℝ)}
    (hL1 : ∀ x ∈ S, ¬ (x 2 = 0 ∧ (x 0) ^ 2 + (x 1) ^ 2 = 9 / 50 + 39 / 50 * (x 3) ^ 2))
    (hL2 : ∀ x ∈ S, ¬ (x 3 = 0 ∧ (x 0) ^ 2 + (x 1) ^ 2 = 9 / 25 - (x 2) ^ 2))
    (H : ℝ × ℝ → Fin 4 → ℝ)
    (hH_cont : ContinuousOn H (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (hH_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ τ ∈ Set.Icc (0 : ℝ) 1, H (s, τ) ∈ S)
    (hH_bot : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      H (s, 0) = ![1 / Real.sqrt 2, 0,
        Real.cos (2 * Real.pi * s) / Real.sqrt 2,
        Real.sin (2 * Real.pi * s) / Real.sqrt 2])
    (hH_top : ∃ c ∈ S, ∀ s ∈ Set.Icc (0 : ℝ) 1, H (s, 1) = c)
    (hH_side : ∀ τ ∈ Set.Icc (0 : ℝ) 1, H (0, τ) = H (1, τ)) : False := by
  let V : Fin 3 → Set (ℝ × ℝ × ℝ) :=
    ![{ p | ¬ (p.2.1 = 0 ∧ p.1 ≤ 9 / 50 + 39 / 50 * p.2.2 ^ 2) ∧
            ¬ (p.2.2 = 0 ∧ 9 / 25 - p.2.1 ^ 2 ≤ p.1) },
      { p | |p.2.1| < 1 / 5 ∧ p.1 < 9 / 50 + 39 / 50 * p.2.2 ^ 2 },
      { p | |p.2.2| < 1 / 5 ∧ 9 / 25 - p.2.1 ^ 2 < p.1 }]
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let c : Fin 3 → (ℝ × ℝ × ℝ) → Equiv.Perm (Fin 3) :=
    ![fun _ => 1,
      fun p => if 0 < p.2.1 then σ else 1,
      fun p => if 0 < p.2.2 then τ else 1]
  have hV_open : ∀ i, IsOpen (V i) := by
    intro i; fin_cases i
    · have hcl1 : IsClosed { p : ℝ × ℝ × ℝ | p.2.1 = 0 ∧ p.1 ≤ 9 / 50 + 39 / 50 * p.2.2 ^ 2 } :=
        (isClosed_eq (continuous_fst.comp continuous_snd) continuous_const).inter
          (isClosed_le continuous_fst (continuous_const.add
            (continuous_const.mul ((continuous_snd.comp continuous_snd).pow 2))))
      have hcl2 : IsClosed { p : ℝ × ℝ × ℝ | p.2.2 = 0 ∧ 9 / 25 - p.2.1 ^ 2 ≤ p.1 } :=
        (isClosed_eq (continuous_snd.comp continuous_snd) continuous_const).inter
          (isClosed_le (continuous_const.sub ((continuous_fst.comp continuous_snd).pow 2))
            continuous_fst)
      exact hcl1.isOpen_compl.inter hcl2.isOpen_compl
    · exact (isOpen_lt (continuous_abs.comp (continuous_fst.comp continuous_snd))
          continuous_const).inter
        (isOpen_lt continuous_fst (continuous_const.add
          (continuous_const.mul ((continuous_snd.comp continuous_snd).pow 2))))
    · exact (isOpen_lt (continuous_abs.comp (continuous_snd.comp continuous_snd))
          continuous_const).inter
        (isOpen_lt (continuous_const.sub ((continuous_fst.comp continuous_snd).pow 2))
          continuous_fst)
  have hV12_disj : ∀ p, ¬ (p ∈ V 1 ∧ p ∈ V 2) := by
    intro p ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
    have hsq1 : p.2.1 ^ 2 < 1 / 25 := by
      have := abs_lt.mp h1a; nlinarith
    have hsq2 : p.2.2 ^ 2 < 1 / 25 := by
      have := abs_lt.mp h2a; nlinarith
    nlinarith
  have hlc : HasLocallyConstantTransitions V c := by
    intro i j p ⟨hpi, hpj⟩
    fin_cases i <;> fin_cases j
    · exact ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun _ _ => rfl⟩
    · have hp1 : p.2.1 ≠ 0 := fun h0 => hpi.1 ⟨h0, le_of_lt hpj.2⟩
      by_cases hpos : 0 < p.2.1
      · refine ⟨{ q | 0 < q.2.1 }, isOpen_lt continuous_const (continuous_fst.comp continuous_snd),
          hpos, fun q ⟨hq, _⟩ => by
            change 0 < q.2.1 at hq
            simp [c, hpos, hq]⟩
      · have hneg : p.2.1 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hp1
        refine ⟨{ q | q.2.1 < 0 }, isOpen_lt (continuous_fst.comp continuous_snd) continuous_const,
          hneg, fun q ⟨hq, _⟩ => by
            change q.2.1 < 0 at hq
            have h1 : ¬ (0 < q.2.1) := not_lt.mpr hq.le
            simp [c, hpos, h1]⟩
    · have hp2 : p.2.2 ≠ 0 := fun h0 => hpi.2 ⟨h0, le_of_lt hpj.2⟩
      by_cases hpos : 0 < p.2.2
      · refine ⟨{ q | 0 < q.2.2 }, isOpen_lt continuous_const (continuous_snd.comp continuous_snd),
          hpos, fun q ⟨hq, _⟩ => by
            change 0 < q.2.2 at hq
            simp [c, hpos, hq]⟩
      · have hneg : p.2.2 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hp2
        refine ⟨{ q | q.2.2 < 0 }, isOpen_lt (continuous_snd.comp continuous_snd) continuous_const,
          hneg, fun q ⟨hq, _⟩ => by
            change q.2.2 < 0 at hq
            have h1 : ¬ (0 < q.2.2) := not_lt.mpr hq.le
            simp [c, hpos, h1]⟩
    · have hp1 : p.2.1 ≠ 0 := fun h0 => hpj.1 ⟨h0, le_of_lt hpi.2⟩
      by_cases hpos : 0 < p.2.1
      · refine ⟨{ q | 0 < q.2.1 }, isOpen_lt continuous_const (continuous_fst.comp continuous_snd),
          hpos, fun q ⟨hq, _⟩ => by
            change 0 < q.2.1 at hq
            simp [c, hpos, hq]⟩
      · have hneg : p.2.1 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hp1
        refine ⟨{ q | q.2.1 < 0 }, isOpen_lt (continuous_fst.comp continuous_snd) continuous_const,
          hneg, fun q ⟨hq, _⟩ => by
            change q.2.1 < 0 at hq
            have h1 : ¬ (0 < q.2.1) := not_lt.mpr hq.le
            simp [c, hpos, h1]⟩
    · exact ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun _ _ => by simp⟩
    · exact False.elim (hV12_disj p ⟨hpi, hpj⟩)
    · have hp2 : p.2.2 ≠ 0 := fun h0 => hpj.2 ⟨h0, le_of_lt hpi.2⟩
      by_cases hpos : 0 < p.2.2
      · refine ⟨{ q | 0 < q.2.2 }, isOpen_lt continuous_const (continuous_snd.comp continuous_snd),
          hpos, fun q ⟨hq, _⟩ => by
            change 0 < q.2.2 at hq
            simp [c, hpos, hq]⟩
      · have hneg : p.2.2 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hp2
        refine ⟨{ q | q.2.2 < 0 }, isOpen_lt (continuous_snd.comp continuous_snd) continuous_const,
          hneg, fun q ⟨hq, _⟩ => by
            change q.2.2 < 0 at hq
            have h1 : ¬ (0 < q.2.2) := not_lt.mpr hq.le
            simp [c, hpos, h1]⟩
    · exact False.elim (hV12_disj p ⟨hpj, hpi⟩)
    · exact ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun _ _ => by simp⟩
  let F : ℝ × ℝ → ℝ × ℝ × ℝ := proj3 ∘ H
  have hF_cont : ContinuousOn F (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
    continuous_proj3.comp_continuousOn hH_cont
  have hF_mem : ∀ z ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, ∃ i, F z ∈ V i := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    have hxS := hH_mem s hs t ht
    by_cases h1 : (F (s, t)).2.1 = 0 ∧ (F (s, t)).1 ≤ 9 / 50 + 39 / 50 * (F (s, t)).2.2 ^ 2
    · refine ⟨1, ?_, ?_⟩
      · rw [h1.1, abs_zero]; norm_num
      · exact lt_of_le_of_ne h1.2 fun heq => by
          dsimp only [F, Function.comp_apply, proj3] at h1 heq
          exact hL1 _ hxS ⟨h1.1, heq⟩
    · by_cases h2 : (F (s, t)).2.2 = 0 ∧ 9 / 25 - (F (s, t)).2.1 ^ 2 ≤ (F (s, t)).1
      · refine ⟨2, ?_, ?_⟩
        · rw [h2.1, abs_zero]; norm_num
        · exact lt_of_le_of_ne h2.2 fun heq => by
            dsimp only [F, Function.comp_apply, proj3] at h2 heq
            exact hL2 _ hxS ⟨h2.1, heq.symm⟩
      · exact ⟨0, h1, h2⟩
  have hF_top : ∃ x0, ∀ s ∈ Set.Icc (0 : ℝ) 1, F (s, 1) = x0 := by
    obtain ⟨c0, _, hc0⟩ := hH_top
    exact ⟨proj3 c0, fun s hs => by simp [F, hc0 s hs]⟩
  have hF_side : ∀ t ∈ Set.Icc (0 : ℝ) 1, F (0, t) = F (1, t) :=
    fun t ht => by simp [F, hH_side t ht]
  have hF_bot : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      F (s, 0) = (1 / 2, Real.cos (2 * Real.pi * s) / Real.sqrt 2,
        Real.sin (2 * Real.pi * s) / Real.sqrt 2) := by
    intro s hs
    dsimp only [F, Function.comp_apply, proj3]
    rw [hH_bot s hs]
    simp
  let chart : ℕ → Fin 3 := fun r =>
    if r = 0 ∨ r = 15 ∨ r = 16 ∨ r = 31 then 2
    else if r = 7 ∨ r = 8 ∨ r = 23 ∨ r = 24 then 1
    else 0
  have hsq2_pos : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  -- Helper for V 1 membership on circle points
  have hmemV1 : ∀ s : ℝ, |Real.cos (2 * Real.pi * s)| / Real.sqrt 2 < 1 / 5 →
      ((1 / 2 : ℝ), Real.cos (2 * Real.pi * s) / Real.sqrt 2,
        Real.sin (2 * Real.pi * s) / Real.sqrt 2) ∈ V 1 := by
    intro s hlt
    have habs : |Real.cos (2 * Real.pi * s) / Real.sqrt 2| < 1 / 5 := by
      rwa [abs_div, abs_of_pos hsq2_pos]
    refine ⟨habs, ?_⟩
    have hsq_sum : (Real.cos (2 * Real.pi * s) / Real.sqrt 2) ^ 2 +
        (Real.sin (2 * Real.pi * s) / Real.sqrt 2) ^ 2 = 1 / 2 := by
      rw [div_pow, div_pow, ← add_div, Real.cos_sq_add_sin_sq, Real.sq_sqrt (by norm_num)]
    have hcos_sq : (Real.cos (2 * Real.pi * s) / Real.sqrt 2) ^ 2 < 1 / 25 := by
      have := abs_lt.mp habs; nlinarith
    nlinarith
  have hmemV2 : ∀ s : ℝ, |Real.sin (2 * Real.pi * s)| / Real.sqrt 2 < 1 / 5 →
      ((1 / 2 : ℝ), Real.cos (2 * Real.pi * s) / Real.sqrt 2,
        Real.sin (2 * Real.pi * s) / Real.sqrt 2) ∈ V 2 := by
    intro s hlt
    have habs : |Real.sin (2 * Real.pi * s) / Real.sqrt 2| < 1 / 5 := by
      rwa [abs_div, abs_of_pos hsq2_pos]
    refine ⟨habs, ?_⟩
    have := sq_nonneg (Real.cos (2 * Real.pi * s) / Real.sqrt 2)
    nlinarith
  have hchart : ∀ (r : ℕ), r < 32 →
      (fun s => F (s, 0)) '' Set.Icc ((r : ℝ) / 32) (((r : ℝ) + 1) / 32) ⊆ V (chart r) := by
    intro r hr
    rintro _ ⟨s, ⟨hs1, hs2⟩, rfl⟩
    have hs01 : s ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_trans (by positivity) hs1, le_trans hs2 (by
        have : (r : ℝ) + 1 ≤ 32 := by exact_mod_cast Nat.succ_le_of_lt hr
        linarith)⟩
    dsimp only
    rw [hF_bot s hs01]
    by_cases h2 : r = 0 ∨ r = 15 ∨ r = 16 ∨ r = 31
    · have hc : chart r = 2 := by simp [chart, h2]
      rw [hc]
      apply hmemV2
      rcases h2 with rfl | rfl | rfl | rfl
      · apply abs_sin_div_sqrt_two_lt_fifth
        rw [abs_le]; norm_num at hs1 hs2; constructor <;> nlinarith
      · have heq : |Real.sin (2 * Real.pi * s)| = |Real.sin (2 * Real.pi * s - Real.pi)| := by
          rw [Real.sin_sub_pi, abs_neg]
        rw [heq]; apply abs_sin_div_sqrt_two_lt_fifth
        rw [abs_le]; norm_num at hs1 hs2; constructor <;> nlinarith
      · have heq : |Real.sin (2 * Real.pi * s)| = |Real.sin (2 * Real.pi * s - Real.pi)| := by
          rw [Real.sin_sub_pi, abs_neg]
        rw [heq]; apply abs_sin_div_sqrt_two_lt_fifth
        rw [abs_le]; norm_num at hs1 hs2; constructor <;> nlinarith
      · have heq : |Real.sin (2 * Real.pi * s)| = |Real.sin (2 * Real.pi * s - 2 * Real.pi)| := by
          rw [Real.sin_sub_two_pi]
        rw [heq]; apply abs_sin_div_sqrt_two_lt_fifth
        rw [abs_le]; norm_num at hs1 hs2; constructor <;> nlinarith
    · by_cases h1 : r = 7 ∨ r = 8 ∨ r = 23 ∨ r = 24
      · have hc : chart r = 1 := by simp [chart, h2, h1]
        rw [hc]
        apply hmemV1
        rcases h1 with rfl | rfl | rfl | rfl
        · have heq : Real.cos (2 * Real.pi * s) = Real.sin (Real.pi / 2 - 2 * Real.pi * s) :=
            (Real.sin_pi_div_two_sub _).symm
          rw [heq]; apply abs_sin_div_sqrt_two_lt_fifth
          rw [abs_le]; norm_num at hs1 hs2; constructor <;> nlinarith
        · have heq : Real.cos (2 * Real.pi * s) = Real.sin (Real.pi / 2 - 2 * Real.pi * s) :=
            (Real.sin_pi_div_two_sub _).symm
          rw [heq]; apply abs_sin_div_sqrt_two_lt_fifth
          rw [abs_le]; norm_num at hs1 hs2; constructor <;> nlinarith
        · have heq : |Real.cos (2 * Real.pi * s)| =
              |Real.sin (2 * Real.pi * s - 3 * Real.pi / 2)| := by
            have hsub : Real.sin (2 * Real.pi * s - 3 * Real.pi / 2) =
                Real.sin (2 * Real.pi * s - Real.pi / 2 - Real.pi) := by ring_nf
            rw [hsub, Real.sin_sub_pi, abs_neg, Real.sin_sub_pi_div_two, abs_neg]
          rw [heq]; apply abs_sin_div_sqrt_two_lt_fifth
          rw [abs_le]; norm_num at hs1 hs2; constructor <;> nlinarith
        · have heq : |Real.cos (2 * Real.pi * s)| =
              |Real.sin (2 * Real.pi * s - 3 * Real.pi / 2)| := by
            have hsub : Real.sin (2 * Real.pi * s - 3 * Real.pi / 2) =
                Real.sin (2 * Real.pi * s - Real.pi / 2 - Real.pi) := by ring_nf
            rw [hsub, Real.sin_sub_pi, abs_neg, Real.sin_sub_pi_div_two, abs_neg]
          rw [heq]; apply abs_sin_div_sqrt_two_lt_fifth
          rw [abs_le]; norm_num at hs1 hs2; constructor <;> nlinarith
      · have hc : chart r = 0 := by simp [chart, h2, h1]
        rw [hc]
        -- In all remaining 24 intervals, s lies strictly in one of the 4 open quadrants
        have hq : (1 ≤ r ∧ r ≤ 6) ∨ (9 ≤ r ∧ r ≤ 14) ∨ (17 ≤ r ∧ r ≤ 22) ∨ (25 ≤ r ∧ r ≤ 30) := by
          omega
        have hcos_ne : Real.cos (2 * Real.pi * s) ≠ 0 := by
          rcases hq with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
          · have hlo' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hlo
            have hhi' : (r : ℝ) + 1 ≤ 7 := by exact_mod_cast Nat.succ_le_succ hhi
            exact ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩)
          · have hlo' : (9 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hlo
            have hhi' : (r : ℝ) + 1 ≤ 15 := by exact_mod_cast Nat.succ_le_succ hhi
            rw [← neg_ne_zero, ← Real.cos_sub_pi]
            exact ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩)
          · have hlo' : (17 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hlo
            have hhi' : (r : ℝ) + 1 ≤ 23 := by exact_mod_cast Nat.succ_le_succ hhi
            rw [← neg_ne_zero, ← Real.cos_sub_pi]
            exact ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩)
          · have hlo' : (25 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hlo
            have hhi' : (r : ℝ) + 1 ≤ 31 := by exact_mod_cast Nat.succ_le_succ hhi
            rw [← Real.cos_sub_two_pi]
            exact ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩)
        have hsin_ne : Real.sin (2 * Real.pi * s) ≠ 0 := by
          rcases hq with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
          · have hlo' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hlo
            have hhi' : (r : ℝ) + 1 ≤ 7 := by exact_mod_cast Nat.succ_le_succ hhi
            exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith))
          · have hlo' : (9 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hlo
            have hhi' : (r : ℝ) + 1 ≤ 15 := by exact_mod_cast Nat.succ_le_succ hhi
            exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith))
          · have hlo' : (17 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hlo
            have hhi' : (r : ℝ) + 1 ≤ 23 := by exact_mod_cast Nat.succ_le_succ hhi
            rw [← Real.sin_sub_two_pi]
            exact ne_of_lt (Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith) (by nlinarith))
          · have hlo' : (25 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hlo
            have hhi' : (r : ℝ) + 1 ≤ 31 := by exact_mod_cast Nat.succ_le_succ hhi
            rw [← Real.sin_sub_two_pi]
            exact ne_of_lt (Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith) (by nlinarith))
        exact ⟨fun ⟨h0, _⟩ => hcos_ne (div_eq_zero_iff.mp h0 |>.resolve_right hsq2_pos.ne'),
          fun ⟨h0, _⟩ => hsin_ne (div_eq_zero_iff.mp h0 |>.resolve_right hsq2_pos.ne')⟩
  have hhol := coarse_holonomy_eq_one_of_nullhomotopic hV_open hlc hF_cont hF_mem hF_top hF_side
    32 (by norm_num) chart hchart
  -- Evaluate the 12 boundary values on the transition intervals
  have hc2_0 : c 2 (F (0, 0)) = 1 := by
    rw [hF_bot 0 ⟨le_rfl, zero_le_one⟩]; simp [c]
  have hc2_1 : c 2 (F (1 / 32, 0)) = τ := by
    rw [hF_bot (1 / 32) ⟨by norm_num, by norm_num⟩]
    have hpos : 0 < Real.sin (2 * Real.pi * (1 / 32)) / Real.sqrt 2 :=
      div_pos (Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)) hsq2_pos
    change (if 0 < Real.sin (2 * Real.pi * (1 / 32)) / Real.sqrt 2 then τ else 1) = τ
    exact if_pos hpos
  have hc1_7 : c 1 (F (7 / 32, 0)) = σ := by
    rw [hF_bot (7 / 32) ⟨by norm_num, by norm_num⟩]
    have hpos : 0 < Real.cos (2 * Real.pi * (7 / 32)) / Real.sqrt 2 :=
      div_pos (Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩) hsq2_pos
    change (if 0 < Real.cos (2 * Real.pi * (7 / 32)) / Real.sqrt 2 then σ else 1) = σ
    exact if_pos hpos
  have hc1_8 : c 1 (F (8 / 32, 0)) = 1 := by
    rw [hF_bot (8 / 32) ⟨by norm_num, by norm_num⟩]
    have : 2 * Real.pi * (8 / 32 : ℝ) = Real.pi / 2 := by ring
    change (if 0 < Real.cos (2 * Real.pi * (8 / 32)) / Real.sqrt 2 then σ else 1) = 1
    rw [this, Real.cos_pi_div_two, zero_div]
    exact if_neg (lt_irrefl 0)
  have hc1_9 : c 1 (F (9 / 32, 0)) = 1 := by
    rw [hF_bot (9 / 32) ⟨by norm_num, by norm_num⟩]
    have hneg : Real.cos (2 * Real.pi * (9 / 32)) / Real.sqrt 2 < 0 := by
      refine div_neg_of_neg_of_pos ?_ hsq2_pos
      have : -Real.cos (2 * Real.pi * (9 / 32)) = Real.cos (2 * Real.pi * (9 / 32) - Real.pi) :=
        (Real.cos_sub_pi _).symm
      linarith [Real.cos_pos_of_mem_Ioo (x := 2 * Real.pi * (9 / 32) - Real.pi)
        ⟨by nlinarith, by nlinarith⟩]
    have hnot : ¬ (0 < Real.cos (2 * Real.pi * (9 / 32)) / Real.sqrt 2) := not_lt.mpr hneg.le
    change (if 0 < Real.cos (2 * Real.pi * (9 / 32)) / Real.sqrt 2 then σ else 1) = 1
    exact if_neg hnot
  have hc2_15 : c 2 (F (15 / 32, 0)) = τ := by
    rw [hF_bot (15 / 32) ⟨by norm_num, by norm_num⟩]
    have hpos : 0 < Real.sin (2 * Real.pi * (15 / 32)) / Real.sqrt 2 :=
      div_pos (Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)) hsq2_pos
    change (if 0 < Real.sin (2 * Real.pi * (15 / 32)) / Real.sqrt 2 then τ else 1) = τ
    exact if_pos hpos
  have hc2_16 : c 2 (F (16 / 32, 0)) = 1 := by
    rw [hF_bot (16 / 32) ⟨by norm_num, by norm_num⟩]
    have : 2 * Real.pi * (16 / 32 : ℝ) = Real.pi := by ring
    change (if 0 < Real.sin (2 * Real.pi * (16 / 32)) / Real.sqrt 2 then τ else 1) = 1
    rw [this, Real.sin_pi, zero_div]
    exact if_neg (lt_irrefl 0)
  have hc2_17 : c 2 (F (17 / 32, 0)) = 1 := by
    rw [hF_bot (17 / 32) ⟨by norm_num, by norm_num⟩]
    have hneg : Real.sin (2 * Real.pi * (17 / 32)) / Real.sqrt 2 < 0 := by
      refine div_neg_of_neg_of_pos ?_ hsq2_pos
      rw [← Real.sin_sub_two_pi]
      exact Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith) (by nlinarith)
    have hnot : ¬ (0 < Real.sin (2 * Real.pi * (17 / 32)) / Real.sqrt 2) := not_lt.mpr hneg.le
    change (if 0 < Real.sin (2 * Real.pi * (17 / 32)) / Real.sqrt 2 then τ else 1) = 1
    exact if_neg hnot
  have hc1_23 : c 1 (F (23 / 32, 0)) = 1 := by
    rw [hF_bot (23 / 32) ⟨by norm_num, by norm_num⟩]
    have hneg : Real.cos (2 * Real.pi * (23 / 32)) / Real.sqrt 2 < 0 := by
      refine div_neg_of_neg_of_pos ?_ hsq2_pos
      have : -Real.cos (2 * Real.pi * (23 / 32)) = Real.cos (2 * Real.pi * (23 / 32) - Real.pi) :=
        (Real.cos_sub_pi _).symm
      linarith [Real.cos_pos_of_mem_Ioo (x := 2 * Real.pi * (23 / 32) - Real.pi)
        ⟨by nlinarith, by nlinarith⟩]
    have hnot : ¬ (0 < Real.cos (2 * Real.pi * (23 / 32)) / Real.sqrt 2) := not_lt.mpr hneg.le
    change (if 0 < Real.cos (2 * Real.pi * (23 / 32)) / Real.sqrt 2 then σ else 1) = 1
    exact if_neg hnot
  have hc1_24 : c 1 (F (24 / 32, 0)) = 1 := by
    rw [hF_bot (24 / 32) ⟨by norm_num, by norm_num⟩]
    have hcos0 : Real.cos (2 * Real.pi * (24 / 32)) = 0 := by
      have : 2 * Real.pi * (24 / 32 : ℝ) = Real.pi / 2 + Real.pi := by ring
      rw [this, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
    change (if 0 < Real.cos (2 * Real.pi * (24 / 32)) / Real.sqrt 2 then σ else 1) = 1
    rw [hcos0, zero_div]
    exact if_neg (lt_irrefl 0)
  have hc1_25 : c 1 (F (25 / 32, 0)) = σ := by
    rw [hF_bot (25 / 32) ⟨by norm_num, by norm_num⟩]
    have hpos : 0 < Real.cos (2 * Real.pi * (25 / 32)) / Real.sqrt 2 := by
      refine div_pos ?_ hsq2_pos
      rw [← Real.cos_sub_two_pi]
      exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
    change (if 0 < Real.cos (2 * Real.pi * (25 / 32)) / Real.sqrt 2 then σ else 1) = σ
    exact if_pos hpos
  have hc2_31 : c 2 (F (31 / 32, 0)) = 1 := by
    rw [hF_bot (31 / 32) ⟨by norm_num, by norm_num⟩]
    have hneg : Real.sin (2 * Real.pi * (31 / 32)) / Real.sqrt 2 < 0 := by
      refine div_neg_of_neg_of_pos ?_ hsq2_pos
      rw [← Real.sin_sub_two_pi]
      exact Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith) (by nlinarith)
    have hnot : ¬ (0 < Real.sin (2 * Real.pi * (31 / 32)) / Real.sqrt 2) := not_lt.mpr hneg.le
    change (if 0 < Real.sin (2 * Real.pi * (31 / 32)) / Real.sqrt 2 then τ else 1) = 1
    exact if_neg hnot
  have hc2_32 : c 2 (F (1, 0)) = 1 := by
    rw [hF_bot 1 ⟨zero_le_one, le_rfl⟩]
    have : 2 * Real.pi * 1 = 2 * Real.pi := by ring
    simp [c, this]
  -- Evaluate each term of the 32-element list cleanly
  have hterm : ∀ (r : ℕ), r < 32 →
      c (chart r) (F ((r : ℝ) / 32, 0)) * (c (chart r) (F (((r : ℝ) + 1) / 32, 0)))⁻¹ =
        if r = 0 then τ⁻¹
        else if r = 7 then σ
        else if r = 15 then τ
        else if r = 24 then σ⁻¹
        else 1 := by
    intro r _
    by_cases h0 : r = 0
    · subst h0
      have hc : chart 0 = 2 := by decide
      rw [hc, show ((0 : ℕ) : ℝ) / 32 = 0 by norm_num,
        show (((0 : ℕ) : ℝ) + 1) / 32 = 1 / 32 by norm_num, hc2_0, hc2_1]
      simp
    · by_cases h7 : r = 7
      · subst h7
        have hc : chart 7 = 1 := by decide
        rw [hc, show ((7 : ℕ) : ℝ) / 32 = 7 / 32 by norm_num,
          show (((7 : ℕ) : ℝ) + 1) / 32 = 8 / 32 by norm_num, hc1_7, hc1_8]
        simp
      · by_cases h8 : r = 8
        · subst h8
          have hc : chart 8 = 1 := by decide
          rw [hc, show ((8 : ℕ) : ℝ) / 32 = 8 / 32 by norm_num,
            show (((8 : ℕ) : ℝ) + 1) / 32 = 9 / 32 by norm_num, hc1_8, hc1_9]
          simp
        · by_cases h15 : r = 15
          · subst h15
            have hc : chart 15 = 2 := by decide
            rw [hc, show ((15 : ℕ) : ℝ) / 32 = 15 / 32 by norm_num,
              show (((15 : ℕ) : ℝ) + 1) / 32 = 16 / 32 by norm_num, hc2_15, hc2_16]
            simp
          · by_cases h16 : r = 16
            · subst h16
              have hc : chart 16 = 2 := by decide
              rw [hc, show ((16 : ℕ) : ℝ) / 32 = 16 / 32 by norm_num,
                show (((16 : ℕ) : ℝ) + 1) / 32 = 17 / 32 by norm_num, hc2_16, hc2_17]
              simp
            · by_cases h23 : r = 23
              · subst h23
                have hc : chart 23 = 1 := by decide
                rw [hc, show ((23 : ℕ) : ℝ) / 32 = 23 / 32 by norm_num,
                  show (((23 : ℕ) : ℝ) + 1) / 32 = 24 / 32 by norm_num, hc1_23, hc1_24]
                simp
              · by_cases h24 : r = 24
                · subst h24
                  have hc : chart 24 = 1 := by decide
                  rw [hc, show ((24 : ℕ) : ℝ) / 32 = 24 / 32 by norm_num,
                    show (((24 : ℕ) : ℝ) + 1) / 32 = 25 / 32 by norm_num, hc1_24, hc1_25]
                  simp
                · by_cases h31 : r = 31
                  · subst h31
                    have hc : chart 31 = 2 := by decide
                    rw [hc, show ((31 : ℕ) : ℝ) / 32 = 31 / 32 by norm_num,
                      show (((31 : ℕ) : ℝ) + 1) / 32 = 1 by norm_num, hc2_31, hc2_32]
                    simp
                  · have hc : chart r = 0 := by simp [chart, h0, h7, h8, h15, h16, h23, h24, h31]
                    simp [hc, c, h0, h7, h15, h24]
  have hlist_eq : ((List.range 32).map fun r =>
      c (chart r) (F ((r : ℝ) / 32, 0)) * (c (chart r) (F (((r : ℝ) + 1) / 32, 0)))⁻¹) =
      (List.range 32).map (fun r =>
        if r = 0 then τ⁻¹
        else if r = 7 then σ
        else if r = 15 then τ
        else if r = 24 then σ⁻¹
        else 1) :=
    List.map_congr_left fun r hr => hterm r (List.mem_range.mp hr)
  simp only [Nat.cast_ofNat] at hhol
  rw [hlist_eq] at hhol
  have hne : listProd ((List.range 32).map (fun r =>
        if r = 0 then τ⁻¹
        else if r = 7 then σ
        else if r = 15 then τ
        else if r = 24 then σ⁻¹
        else 1)) ≠ (1 : Equiv.Perm (Fin 3)) := by
    decide
  exact hne hhol


noncomputable def DFun (s v u : ℝ) : ℝ :=
  1 + 400 * (s + v - 9 / 25) ^ 2 + 200 * u

noncomputable def HFun (s v u : ℝ) : ℝ :=
  -(1 / 20 + (2 / 5) / DFun s v u)

noncomputable def GFun (s v u : ℝ) : ℝ :=
  (s - v - u) / 2 + (1 - s - v - u) * HFun s v u

noncomputable def gEps (ε : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  GFun ((x 0) ^ 2 + (x 1) ^ 2) ((x 2) ^ 2) ((x 3) ^ 2) + ε * (1 - normSq x) * x 0

noncomputable def GsFun (s v u : ℝ) : ℝ :=
  11 / 20 + (2 / 5) / DFun s v u + (1 - s - v - u) * 320 * (s + v - 9 / 25) / (DFun s v u) ^ 2

noncomputable def GvFun (s v u : ℝ) : ℝ :=
  -(9 / 20) + (2 / 5) / DFun s v u + (1 - s - v - u) * 320 * (s + v - 9 / 25) / (DFun s v u) ^ 2

noncomputable def GuFun (s v u : ℝ) : ℝ :=
  -(9 / 20) + (2 / 5) / DFun s v u + (1 - s - v - u) * 80 / (DFun s v u) ^ 2

noncomputable def GssFun (s v u : ℝ) : ℝ :=
  (-640 * (s + v - 9 / 25) + 320 * (1 - s - v - u)) / (DFun s v u) ^ 2 -
    512000 * (1 - s - v - u) * (s + v - 9 / 25) ^ 2 / (DFun s v u) ^ 3

noncomputable def GsuFun (s v u : ℝ) : ℝ :=
  (-80 - 320 * (s + v - 9 / 25)) / (DFun s v u) ^ 2 -
    128000 * (1 - s - v - u) * (s + v - 9 / 25) / (DFun s v u) ^ 3

noncomputable def GuuFun (s v u : ℝ) : ℝ :=
  -(160 / (DFun s v u) ^ 2) - 32000 * (1 - s - v - u) / (DFun s v u) ^ 3

lemma DFun_ge_one {s v u : ℝ} (hu : 0 ≤ u) : 1 ≤ DFun s v u := by
  unfold DFun; nlinarith [sq_nonneg (s + v - 9 / 25)]

lemma DFun_pos {s v u : ℝ} (hu : 0 ≤ u) : 0 < DFun s v u :=
  lt_of_lt_of_le zero_lt_one (DFun_ge_one hu)

lemma DFun_ne_zero {s v u : ℝ} (hu : 0 ≤ u) : DFun s v u ≠ 0 :=
  ne_of_gt (DFun_pos hu)

lemma Gs_sub_Gv (s v u : ℝ) : GsFun s v u - GvFun s v u = 1 := by
  unfold GsFun GvFun; ring

lemma HFun_bounds {s v u : ℝ} (hu : 0 ≤ u) :
    -(9 / 20 : ℝ) ≤ HFun s v u ∧ HFun s v u ≤ -(1 / 20 : ℝ) := by
  have hD : 1 ≤ DFun s v u := DFun_ge_one hu
  have hDpos : 0 < DFun s v u := lt_of_lt_of_le zero_lt_one hD
  have h1 : (2 / 5 : ℝ) / DFun s v u ≤ 2 / 5 := by
    rw [div_le_iff₀ hDpos]; linarith
  have h2 : (0 : ℝ) ≤ (2 / 5 : ℝ) / DFun s v u := by positivity
  unfold HFun; constructor <;> linarith

lemma GFun_s_zero_neg {v u : ℝ} (hv : 0 ≤ v) (hu : 0 ≤ u) (hvu : v + u ≤ 1) :
    GFun 0 v u ≤ -(1 / 20 : ℝ) := by
  have hH := (HFun_bounds (s := 0) (v := v) hu).2
  unfold GFun; nlinarith

lemma GFun_L1_ge {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    (1 / 1000 : ℝ) ≤ GFun (9 / 50 + 39 / 50 * u) 0 u := by
  let s : ℝ := 9 / 50 + 39 / 50 * u
  have hD_pos : 0 < DFun s 0 u := DFun_pos hu
  have hexp : DFun s 0 u = 1396 / 100 + 8768 / 100 * u + 24336 / 100 * u ^ 2 := by
    unfold DFun; dsimp only [s]; ring
  have hD_ge : (1396 / 100 : ℝ) ≤ DFun s 0 u := by rw [hexp]; nlinarith [sq_nonneg u]
  have hD_le : DFun s 0 u ≤ 350 := by rw [hexp]; nlinarith [sq_nonneg u]
  have hGD : (35 / 100 : ℝ) ≤ GFun s 0 u * DFun s 0 u := by
    have hmul : GFun s 0 u * DFun s 0 u =
        (11 / 20 * s - 9 / 20 * u - 1 / 20) * DFun s 0 u - 2 / 5 * (1 - s - u) := by
      unfold GFun HFun; field_simp [hD_pos.ne']; ring
    rw [hmul]
    have hcoeff : 11 / 20 * s - 9 / 20 * u - 1 / 20 = 49 / 1000 - 21 / 1000 * u := by
      dsimp only [s]; ring
    have hrem : 1 - s - u = 41 / 50 - 89 / 50 * u := by dsimp only [s]; ring
    rw [hcoeff, hrem]
    have hpos_c : 0 ≤ 49 / 1000 - 21 / 1000 * u := by linarith
    nlinarith
  have h1 : (1 / 1000 : ℝ) * DFun s 0 u ≤ GFun s 0 u * DFun s 0 u := by linarith
  exact le_of_mul_le_mul_right h1 hD_pos

lemma GFun_L2_le {v : ℝ} (hv : 0 ≤ v) :
    GFun (9 / 25 - v) v 0 ≤ -(27 / 250 : ℝ) := by
  have hD1 : DFun (9 / 25 - v) v 0 = 1 := by unfold DFun; ring
  unfold GFun HFun
  rw [hD1]
  linarith

/-! #### Algebraic Critical-Point Analysis of `GFun` -/

/-- `GuFun 0 0 u < 0` for all `0 ≤ u ≤ 1` (eliminates Case 1c). -/
lemma GuFun_0_0_neg {u : ℝ} (hu : 0 ≤ u) : GuFun 0 0 u < 0 := by
  have hD_ge : (52 : ℝ) ≤ DFun 0 0 u := by unfold DFun; nlinarith
  have hD_pos : 0 < DFun 0 0 u := by linarith
  unfold GuFun
  have h1 : (2 / 5 : ℝ) / DFun 0 0 u ≤ (2 / 5) / 52 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hD_ge
  have h2 : (1 - 0 - 0 - u) * 80 / (DFun 0 0 u) ^ 2 ≤ 80 / 52 ^ 2 := by
    have hsq : (52 : ℝ) ^ 2 ≤ (DFun 0 0 u) ^ 2 := by nlinarith
    have hnum : (1 - 0 - 0 - u) * 80 ≤ 80 := by linarith
    calc (1 - 0 - 0 - u) * 80 / (DFun 0 0 u) ^ 2
        ≤ 80 / (DFun 0 0 u) ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg _)
      _ ≤ 80 / 52 ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsq
  linarith

/-- Cannot have `GvFun 0 v u = 0` and `GuFun 0 v u = 0` for `0 ≤ v, 0 ≤ u, v + u ≤ 1` (Case 1d). -/
lemma not_Gv_and_Gu_zero {v u : ℝ} (_hv : 0 ≤ v) (hu : 0 ≤ u) (_hvu : v + u ≤ 1)
    (hGv : GvFun 0 v u = 0) (hGu : GuFun 0 v u = 0) : False := by
  have hD_pos : 0 < DFun 0 v u := DFun_pos hu
  have hsub : GvFun 0 v u - GuFun 0 v u = 0 := by linarith
  have hrem_ne : 1 - 0 - v - u ≠ 0 := by
    intro h0
    have hD_ge : 1 ≤ DFun 0 v u := DFun_ge_one hu
    unfold GuFun at hGu
    rw [h0, zero_mul, zero_div, add_zero] at hGu
    have : (2 / 5 : ℝ) / DFun 0 v u ≤ 2 / 5 := by rw [div_le_iff₀ hD_pos]; linarith
    linarith
  have hw : v - 9 / 25 = 1 / 4 := by
    unfold GvFun GuFun at hsub
    have hmul : ((1 - 0 - v - u) * (320 * (0 + v - 9 / 25) - 80)) / (DFun 0 v u) ^ 2 = 0 := by
      have : (1 - 0 - v - u) * 320 * (0 + v - 9 / 25) / (DFun 0 v u) ^ 2 -
          (1 - 0 - v - u) * 80 / (DFun 0 v u) ^ 2 =
          ((1 - 0 - v - u) * (320 * (0 + v - 9 / 25) - 80)) / (DFun 0 v u) ^ 2 := by ring
      linarith
    have hnum : (1 - 0 - v - u) * (320 * (0 + v - 9 / 25) - 80) = 0 :=
      (div_eq_zero_iff.mp hmul).resolve_right (pow_ne_zero 2 hD_pos.ne')
    have := (mul_eq_zero.mp hnum).resolve_left hrem_ne
    linarith
  have hD_ge : (26 : ℝ) ≤ DFun 0 v u := by
    unfold DFun; rw [zero_add, hw]; nlinarith
  unfold GuFun at hGu
  have h1 : (2 / 5 : ℝ) / DFun 0 v u ≤ (2 / 5) / 26 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hD_ge
  have h2 : (1 - 0 - v - u) * 80 / (DFun 0 v u) ^ 2 ≤ 80 / 26 ^ 2 := by
    have hsq : (26 : ℝ) ^ 2 ≤ (DFun 0 v u) ^ 2 := by nlinarith
    have hnum : (1 - 0 - v - u) * 80 ≤ 80 := by linarith
    calc (1 - 0 - v - u) * 80 / (DFun 0 v u) ^ 2
        ≤ 80 / (DFun 0 v u) ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg _)
      _ ≤ 80 / 26 ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsq
  linarith

/-- Whenever `GsFun s 0 u = 0` (`0 ≤ s, 0 ≤ u, s + u ≤ 1`), we have `GuFun s 0 u > 0`
(eliminates Case 2b AND proves `Gu ≠ 0` on Case 2a!). -/
lemma Gu_pos_of_Gs_zero {s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) (hsu : s + u ≤ 1)
    (hGs : GsFun s 0 u = 0) : 0 < GuFun s 0 u := by
  have hD_pos : 0 < DFun s 0 u := DFun_pos hu
  have hD2_pos : 0 < (DFun s 0 u) ^ 2 := sq_pos_of_pos hD_pos
  have hD_ge1 : 1 ≤ DFun s 0 u := DFun_ge_one hu
  have hrem_nonneg : 0 ≤ 1 - s - 0 - u := by linarith
  by_contra hGu_le
  push Not at hGu_le
  -- From Gs = 0: (1 - s - u) * 320 * (-(s - 9/25)) / D^2 = 11/20 + (2/5)/D > 11/20
  have hGs_eq : (1 - s - 0 - u) * 320 * (9 / 25 - s) / (DFun s 0 u) ^ 2 =
      11 / 20 + (2 / 5) / DFun s 0 u := by
    unfold GsFun at hGs
    have : (1 - s - 0 - u) * 320 * (s + 0 - 9 / 25) / (DFun s 0 u) ^ 2 =
        -((1 - s - 0 - u) * 320 * (9 / 25 - s) / (DFun s 0 u) ^ 2) := by ring
    linarith
  have hGs_lb : (11 / 20 : ℝ) < (1 - s - 0 - u) * 320 * (9 / 25 - s) / (DFun s 0 u) ^ 2 := by
    have : (0 : ℝ) < (2 / 5) / DFun s 0 u := by positivity
    linarith
  have hrem_pos : 0 < 1 - s - 0 - u := by
    by_contra h
    have h0 : 1 - s - 0 - u = 0 := le_antisymm (not_lt.mp h) hrem_nonneg
    rw [h0] at hGs_lb; norm_num at hGs_lb
  -- From Gu ≤ 0: (1 - s - u) * 80 / D^2 ≤ 9/20
  have hGu_ub : (1 - s - 0 - u) * 80 / (DFun s 0 u) ^ 2 ≤ 9 / 20 := by
    unfold GuFun at hGu_le
    have : (0 : ℝ) ≤ (2 / 5) / DFun s 0 u := by positivity
    linarith
  -- Compare the two: 4 * (9/25 - s) > 11/9 => 9/25 - s > 11/36 => 9/25 - s > 3/10
  have hw_lb : (3 / 10 : ℝ) < 9 / 25 - s := by
    have h1 : (11 / 20 : ℝ) * (DFun s 0 u) ^ 2 < (1 - s - 0 - u) * 320 * (9 / 25 - s) :=
      (lt_div_iff₀ hD2_pos).mp hGs_lb
    have h2 : (1 - s - 0 - u) * 80 ≤ (9 / 20 : ℝ) * (DFun s 0 u) ^ 2 :=
      (div_le_iff₀ hD2_pos).mp hGu_ub
    have h3 : (1 - s - 0 - u) * 320 * (9 / 25 - s) =
        ((1 - s - 0 - u) * 80) * (4 * (9 / 25 - s)) := by ring
    have hpos_w : 0 < 9 / 25 - s := by nlinarith
    nlinarith
  -- Then D ≥ 1 + 400*(3/10)^2 = 37, and (1-s-u)*320*(9/25-s)/D^2 ≤ 320*(9/25)/37^2 < 11/20
  have hD_ge37 : (37 : ℝ) ≤ DFun s 0 u := by
    unfold DFun
    have hsq : (3 / 10 : ℝ) ^ 2 ≤ (s + 0 - 9 / 25) ^ 2 := by nlinarith
    nlinarith
  have hGs_ub : (1 - s - 0 - u) * 320 * (9 / 25 - s) / (DFun s 0 u) ^ 2 ≤ 120 / 37 ^ 2 := by
    have hnum : (1 - s - 0 - u) * 320 * (9 / 25 - s) ≤ 120 := by nlinarith
    have hsq : (37 : ℝ) ^ 2 ≤ (DFun s 0 u) ^ 2 := by nlinarith
    calc (1 - s - 0 - u) * 320 * (9 / 25 - s) / (DFun s 0 u) ^ 2
        ≤ 120 / (DFun s 0 u) ^ 2 := div_le_div_of_nonneg_right hnum hD2_pos.le
      _ ≤ 120 / 37 ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsq
  linarith

/-- Properties of critical points on the `v`-axis (`s = 0, u = 0, GvFun 0 v 0 = 0`):
`GFun < 0`, `GuFun > 0`, and `GssFun ≠ 0`. -/
lemma crit_v_axis_props {v : ℝ} (hv : 0 ≤ v) (hv1 : v ≤ 1) (hGv : GvFun 0 v 0 = 0) :
    GFun 0 v 0 < 0 ∧ 0 < GuFun 0 v 0 ∧ GssFun 0 v 0 ≠ 0 := by
  have hD_pos : 0 < DFun 0 v 0 := DFun_pos le_rfl
  have hD2_pos : 0 < (DFun 0 v 0) ^ 2 := sq_pos_of_pos hD_pos
  have hGneg : GFun 0 v 0 < 0 :=
    lt_of_le_of_lt (GFun_s_zero_neg hv le_rfl (by linarith)) (by norm_num)
  let w : ℝ := v - 9 / 25
  have hD_eq : DFun 0 v 0 = 1 + 400 * w ^ 2 := by unfold DFun; dsimp only [w]; ring
  have hrem_eq : 1 - 0 - v - 0 = 16 / 25 - w := by dsimp only [w]; ring
  have hPv : -(9 / 20 : ℝ) * (DFun 0 v 0) ^ 2 + (2 / 5) * DFun 0 v 0 +
      320 * (16 / 25 - w) * w = 0 := by
    unfold GvFun at hGv
    have hmul : (-(9 / 20 : ℝ) + (2 / 5) / DFun 0 v 0 +
        (1 - 0 - v - 0) * 320 * (0 + v - 9 / 25) / (DFun 0 v 0) ^ 2) * (DFun 0 v 0) ^ 2 = 0 := by
      rw [hGv, zero_mul]
    have hw_eq : 0 + v - 9 / 25 = w := by dsimp only [w]; ring
    rw [hrem_eq, hw_eq] at hmul
    field_simp [hD_pos.ne'] at hmul
    linarith
  have hw_pos : 0 < w := by
    by_contra hw_le
    push Not at hw_le
    have hD_ge : 1 ≤ DFun 0 v 0 := DFun_ge_one le_rfl
    have hrem_nn : 0 ≤ 16 / 25 - w := by linarith
    nlinarith only [hPv, hD_ge, hw_le, hrem_nn]
  have hw_lt : w < 1 / 4 := by
    by_contra hw_ge
    push Not at hw_ge
    have hD_ge26 : (26 : ℝ) ≤ DFun 0 v 0 := by rw [hD_eq]; nlinarith
    -- At w ≥ 1/4: 0.45*D^2 - 0.40*D ≥ 0.40*D^2, and D^2 ≥ 26*400*w^2 ≥ 2600*w > 320*0.64*w
    have h1 : (400 : ℝ) * w ^ 2 ≤ DFun 0 v 0 := by rw [hD_eq]; linarith
    have h2 : (100 : ℝ) * w ≤ DFun 0 v 0 := by nlinarith
    have h3 : (2600 : ℝ) * w ≤ (DFun 0 v 0) ^ 2 := by nlinarith
    nlinarith
  have hGu_pos : 0 < GuFun 0 v 0 := by
    have hdiff : GuFun 0 v 0 = GuFun 0 v 0 - GvFun 0 v 0 := by linarith
    rw [hdiff]; unfold GuFun GvFun
    have : (1 - 0 - v - 0) * 80 / (DFun 0 v 0) ^ 2 -
        (1 - 0 - v - 0) * 320 * (0 + v - 9 / 25) / (DFun 0 v 0) ^ 2 =
        (16 / 25 - w) * (80 - 320 * w) / (DFun 0 v 0) ^ 2 := by
      rw [hrem_eq]; dsimp only [w]; ring
    have hpos_num : 0 < (16 / 25 - w) * (80 - 320 * w) := by nlinarith
    have := div_pos hpos_num hD2_pos
    linarith
  -- Relate D^2 * GssFun 0 v 0 = Pv'(w) at Gv = 0
  have hGss_eq : (DFun 0 v 0) ^ 2 * GssFun 0 v 0 =
      (-(9 / 10 : ℝ) * DFun 0 v 0 + 2 / 5) * (800 * w) + 320 * (16 / 25 - 2 * w) := by
    unfold GssFun
    have hD3 : (DFun 0 v 0) ^ 3 ≠ 0 := pow_ne_zero 3 hD_pos.ne'
    have hrel : 512000 * (1 - 0 - v - 0) * (0 + v - 9 / 25) ^ 2 =
        (1600 * w) * (320 * (16 / 25 - w) * w) := by
      rw [hrem_eq]; dsimp only [w]; ring
    have hsub : 320 * (16 / 25 - w) * w =
        (9 / 20 : ℝ) * (DFun 0 v 0) ^ 2 - (2 / 5) * DFun 0 v 0 := by linarith
    have hw_eq : 0 + v - 9 / 25 = w := by dsimp only [w]; ring
    have hclear : (DFun 0 v 0) ^ 2 *
        ((-640 * (0 + v - 9 / 25) + 320 * (1 - 0 - v - 0)) / (DFun 0 v 0) ^ 2 -
          512000 * (1 - 0 - v - 0) * (0 + v - 9 / 25) ^ 2 / (DFun 0 v 0) ^ 3) =
        (-640 * w + 320 * (16 / 25 - w)) -
          512000 * (1 - 0 - v - 0) * (0 + v - 9 / 25) ^ 2 / DFun 0 v 0 := by
      rw [hrem_eq, hw_eq]; field_simp [hD_pos.ne']
    rw [hclear, hrel, hsub]
    field_simp [hD_pos.ne']
    ring
  have hGss_ne : GssFun 0 v 0 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hGss_eq
    -- Split w ∈ (0, 1/4) into [0, 3/100], [3/100, 9/100], [9/100, 1/4]
    by_cases h1 : w ≤ 3 / 100
    · have hD_ub : DFun 0 v 0 ≤ 136 / 100 := by rw [hD_eq]; nlinarith only [hw_pos, h1]
      nlinarith only [hGss_eq, hw_pos, h1, hD_ub]
    · push Not at h1
      by_cases h2 : w ≤ 9 / 100
      · have hD_ub : DFun 0 v 0 ≤ 424 / 100 := by rw [hD_eq]; nlinarith only [h1, h2]
        have hD_lb : (136 / 100 : ℝ) ≤ DFun 0 v 0 := by rw [hD_eq]; nlinarith only [h1, h2]
        by_cases h2a : w ≤ 6 / 100
        · have hD_ub2 : DFun 0 v 0 ≤ 244 / 100 := by rw [hD_eq]; nlinarith only [h1, h2a]
          have hw_prod : (183 / 10000 : ℝ) ≤ (16 / 25 - w) * w := by nlinarith only [h1, h2a]
          nlinarith only [hPv, hD_lb, hD_ub2, hw_prod]
        · push Not at h2a
          have hD_lb2 : (244 / 100 : ℝ) ≤ DFun 0 v 0 := by rw [hD_eq]; nlinarith only [h2a, h2]
          have hw_prod : (330 / 10000 : ℝ) ≤ (16 / 25 - w) * w := by nlinarith only [h2a, h2]
          nlinarith only [hPv, hD_lb2, hD_ub, hw_prod]
      · push Not at h2
        have hD_lb : (424 / 100 : ℝ) ≤ DFun 0 v 0 := by rw [hD_eq]; nlinarith only [h2, hw_lt]
        nlinarith only [hGss_eq, h2, hw_lt, hD_lb]
  exact ⟨hGneg, hGu_pos, hGss_ne⟩

/-- Properties of critical points on the `s`-axis (`v = 0, u = 0, GsFun s 0 0 = 0`):
`GFun ≠ 0`, `GuFun > 0`, and `GssFun ≠ 0`. -/
lemma crit_s_axis_props {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hGs : GsFun s 0 0 = 0) :
    GFun s 0 0 ≠ 0 ∧ 0 < GuFun s 0 0 ∧ GssFun s 0 0 ≠ 0 := by
  have hD_pos : 0 < DFun s 0 0 := DFun_pos le_rfl
  have hGu_pos : 0 < GuFun s 0 0 := Gu_pos_of_Gs_zero hs le_rfl (by linarith) hGs
  let w : ℝ := s - 9 / 25
  have hD_eq : DFun s 0 0 = 1 + 400 * w ^ 2 := by unfold DFun; dsimp only [w]; ring
  have hrem_eq : 1 - s - 0 - 0 = 16 / 25 - w := by dsimp only [w]; ring
  have hPs : (11 / 20 : ℝ) * (DFun s 0 0) ^ 2 + (2 / 5) * DFun s 0 0 +
      320 * (16 / 25 - w) * w = 0 := by
    unfold GsFun at hGs
    have hmul : ((11 / 20 : ℝ) + (2 / 5) / DFun s 0 0 +
        (1 - s - 0 - 0) * 320 * (s + 0 - 9 / 25) / (DFun s 0 0) ^ 2) * (DFun s 0 0) ^ 2 = 0 := by
      rw [hGs, zero_mul]
    have hw_eq : s + 0 - 9 / 25 = w := by dsimp only [w]; ring
    rw [hrem_eq, hw_eq] at hmul
    field_simp [hD_pos.ne'] at hmul
    linarith
  have hw_neg : w < 0 := by
    by_contra hw_nn
    push Not at hw_nn
    have hD_ge : 1 ≤ DFun s 0 0 := DFun_ge_one le_rfl
    have hrem_nn : 0 ≤ 16 / 25 - w := by dsimp only [w]; linarith
    nlinarith
  have hw_lb : -(9 / 25 : ℝ) ≤ w := by dsimp only [w]; linarith
  -- Relate D^2 * GssFun s 0 0 = Ps'(w) at Gs = 0
  have hGss_eq : (DFun s 0 0) ^ 2 * GssFun s 0 0 =
      ((11 / 10 : ℝ) * DFun s 0 0 + 2 / 5) * (800 * w) + 320 * (16 / 25 - 2 * w) := by
    unfold GssFun
    have hrel : 512000 * (1 - s - 0 - 0) * (s + 0 - 9 / 25) ^ 2 =
        (1600 * w) * (320 * (16 / 25 - w) * w) := by
      rw [hrem_eq]; dsimp only [w]; ring
    have hsub : 320 * (16 / 25 - w) * w =
        -((11 / 20 : ℝ) * (DFun s 0 0) ^ 2 + (2 / 5) * DFun s 0 0) := by linarith
    have hw_eq : s + 0 - 9 / 25 = w := by dsimp only [w]; ring
    have hclear : (DFun s 0 0) ^ 2 *
        ((-640 * (s + 0 - 9 / 25) + 320 * (1 - s - 0 - 0)) / (DFun s 0 0) ^ 2 -
          512000 * (1 - s - 0 - 0) * (s + 0 - 9 / 25) ^ 2 / (DFun s 0 0) ^ 3) =
        (-640 * w + 320 * (16 / 25 - w)) -
          512000 * (1 - s - 0 - 0) * (s + 0 - 9 / 25) ^ 2 / DFun s 0 0 := by
      rw [hrem_eq, hw_eq]; field_simp [hD_pos.ne']
    rw [hclear, hrel, hsub]
    field_simp [hD_pos.ne']
    ring
  -- Show w ∈ (-15/100, -9/100) ∪ (-2/100, 0)
  have hw_cases : (-(15 / 100 : ℝ) < w ∧ w < -(9 / 100 : ℝ)) ∨
      (-(2 / 100 : ℝ) < w ∧ w < 0) := by
    by_cases h1 : w ≤ -(15 / 100 : ℝ)
    · -- On [-0.36, -0.15]: D ≥ 10 and D ≥ -60*w give D^2 ≥ -600*w, so Ps(w) > 0.
      -- Actually D = 1 + 400*w^2 ≥ 400*w^2, so for w ≤ -0.15: D ≥ 10 and D ≥ -60*w => D^2 ≥ -600*w!
      -- Wait: 0.55 * (-600*w) = -330*w ≥ 320*(0.64 - w)*(-w) since 0.64 - w ≤ 1.00!
      have hD_lb1 : (10 : ℝ) ≤ DFun s 0 0 := by rw [hD_eq]; nlinarith
      have hD_lb2 : -(60 : ℝ) * w ≤ DFun s 0 0 := by rw [hD_eq]; nlinarith
      have hD2_lb : -(600 : ℝ) * w ≤ (DFun s 0 0) ^ 2 := by nlinarith
      have hrem_ub : 16 / 25 - w ≤ 1 := by linarith
      nlinarith
    · push Not at h1
      by_cases h2 : w < -(9 / 100 : ℝ)
      · exact Or.inl ⟨h1, h2⟩
      · push Not at h2
        by_cases h3 : w ≤ -(2 / 100 : ℝ)
        · -- On [-0.09, -0.02]: Ps(w) < 0, contradicting hPs = 0!
          by_cases h3a : w ≤ -(7 / 100 : ℝ)
          · have hD_ub : DFun s 0 0 ≤ 424 / 100 := by rw [hD_eq]; nlinarith only [h2, h3a]
            nlinarith only [hPs, h2, h3a, hD_ub, hD_pos]
          · push Not at h3a
            by_cases h3b : w ≤ -(5 / 100 : ℝ)
            · have hD_ub : DFun s 0 0 ≤ 296 / 100 := by rw [hD_eq]; nlinarith only [h3a, h3b]
              nlinarith only [hPs, h3a, h3b, hD_ub, hD_pos]
            · push Not at h3b
              have hD_ub : DFun s 0 0 ≤ 2 := by rw [hD_eq]; nlinarith only [h3b, h3]
              nlinarith only [hPs, h3b, h3, hD_ub, hD_pos]
        · push Not at h3
          exact Or.inr ⟨h3, hw_neg⟩
  rcases hw_cases with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
  · -- w ∈ (-0.15, -0.09): G > 0 and Gss < 0
    have hD_lb : (424 / 100 : ℝ) ≤ DFun s 0 0 := by rw [hD_eq]; nlinarith only [hlo, hhi]
    have hG_pos : 0 < GFun s 0 0 := by
      have hGD : 0 < GFun s 0 0 * DFun s 0 0 := by
        have hmul : GFun s 0 0 * DFun s 0 0 =
            (11 / 20 * s - 1 / 20) * DFun s 0 0 - 2 / 5 * (1 - s) := by
          unfold GFun HFun; field_simp [hD_pos.ne']; ring
        rw [hmul]
        by_cases hmid : w ≤ -(11 / 100 : ℝ)
        · have hs_lb : (21 / 100 : ℝ) < s := by dsimp only [w] at hlo; linarith
          have hD_lb2 : (584 / 100 : ℝ) ≤ DFun s 0 0 := by rw [hD_eq]; nlinarith only [hlo, hmid]
          nlinarith only [hs_lb, hD_lb2]
        · push Not at hmid
          have hs_lb : (25 / 100 : ℝ) < s := by dsimp only [w] at hmid; linarith
          nlinarith only [hs_lb, hD_lb]
      exact pos_of_mul_pos_left hGD hD_pos.le
    have hGss_ne : GssFun s 0 0 ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hGss_eq
      nlinarith only [hGss_eq, hlo, hhi, hD_lb]
    exact ⟨ne_of_gt hG_pos, hGu_pos, hGss_ne⟩
  · -- w ∈ (-0.02, 0): G < 0 and Gss > 0
    have hD_ub : DFun s 0 0 ≤ 116 / 100 := by rw [hD_eq]; nlinarith only [hlo, hhi]
    have hG_neg : GFun s 0 0 < 0 := by
      have hGD : GFun s 0 0 * DFun s 0 0 < 0 := by
        have hmul : GFun s 0 0 * DFun s 0 0 =
            (11 / 20 * s - 1 / 20) * DFun s 0 0 - 2 / 5 * (1 - s) := by
          unfold GFun HFun; field_simp [hD_pos.ne']; ring
        rw [hmul]
        have hs_lb : (34 / 100 : ℝ) < s := by dsimp only [w] at hlo; linarith
        have hs_ub : s < 36 / 100 := by dsimp only [w] at hhi; linarith
        nlinarith only [hs_lb, hs_ub, hD_ub, hD_pos]
      exact neg_of_mul_neg_left hGD hD_pos.le
    have hGss_ne : GssFun s 0 0 ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hGss_eq
      nlinarith only [hGss_eq, hlo, hhi, hD_ub, hD_pos]
    exact ⟨ne_of_lt hG_neg, hGu_pos, hGss_ne⟩

/-! #### Fréchet Derivatives, Hessian Matrix, and Smoothness of `gEps` -/

noncomputable def gradComp (ε : ℝ) (i : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  let s := (x 0) ^ 2 + (x 1) ^ 2
  let v := (x 2) ^ 2
  let u := (x 3) ^ 2
  match i with
  | 0 => 2 * x 0 * GsFun s v u + ε * (1 - 3 * (x 0) ^ 2 - (x 1) ^ 2 - (x 2) ^ 2 - (x 3) ^ 2)
  | 1 => 2 * x 1 * (GsFun s v u - ε * x 0)
  | 2 => 2 * x 2 * (GvFun s v u - ε * x 0)
  | 3 => 2 * x 3 * (GuFun s v u - ε * x 0)

noncomputable abbrev proj4 (i : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i

noncomputable def lin4 (a0 a1 a2 a3 : ℝ) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  a0 • proj4 0 + a1 • proj4 1 + a2 • proj4 2 + a3 • proj4 3

lemma lin4_apply (a0 a1 a2 a3 : ℝ) (v : Fin 4 → ℝ) :
    lin4 a0 a1 a2 a3 v = a0 * v 0 + a1 * v 1 + a2 * v 2 + a3 * v 3 := by
  simp [lin4, smul_eq_mul]

lemma lin4_eq_zero_iff (a0 a1 a2 a3 : ℝ) :
    lin4 a0 a1 a2 a3 = 0 ↔ a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 := by
  constructor
  · intro h
    have h0 := congrArg (fun L : (Fin 4 → ℝ) →L[ℝ] ℝ => L (Pi.single 0 1)) h
    have h1 := congrArg (fun L : (Fin 4 → ℝ) →L[ℝ] ℝ => L (Pi.single 1 1)) h
    have h2 := congrArg (fun L : (Fin 4 → ℝ) →L[ℝ] ℝ => L (Pi.single 2 1)) h
    have h3 := congrArg (fun L : (Fin 4 → ℝ) →L[ℝ] ℝ => L (Pi.single 3 1)) h
    simp [lin4_apply] at h0 h1 h2 h3
    exact ⟨h0, h1, h2, h3⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    ext v; simp [lin4_apply]

noncomputable def hessMat (ε : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let s := (x 0) ^ 2 + (x 1) ^ 2
  let v := (x 2) ^ 2
  let u := (x 3) ^ 2
  let Gs := GsFun s v u
  let Gv := GvFun s v u
  let Gu := GuFun s v u
  let Gss := GssFun s v u
  let Gsu := GsuFun s v u
  let Guu := GuuFun s v u
  !![2 * Gs + 4 * (x 0) ^ 2 * Gss - 6 * ε * x 0,
     4 * x 0 * x 1 * Gss - 2 * ε * x 1,
     4 * x 0 * x 2 * Gss - 2 * ε * x 2,
     4 * x 0 * x 3 * Gsu - 2 * ε * x 3;
     4 * x 0 * x 1 * Gss - 2 * ε * x 1,
     2 * (Gs - ε * x 0) + 4 * (x 1) ^ 2 * Gss,
     4 * x 1 * x 2 * Gss,
     4 * x 1 * x 3 * Gsu;
     4 * x 0 * x 2 * Gss - 2 * ε * x 2,
     4 * x 1 * x 2 * Gss,
     2 * (Gv - ε * x 0) + 4 * (x 2) ^ 2 * Gss,
     4 * x 2 * x 3 * Gsu;
     4 * x 0 * x 3 * Gsu - 2 * ε * x 3,
     4 * x 1 * x 3 * Gsu,
     4 * x 2 * x 3 * Gsu,
     2 * (Gu - ε * x 0) + 4 * (x 3) ^ 2 * Guu]

noncomputable def hessMat3 (ε : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let M := hessMat ε x
  !![M 0 0, M 0 2, M 0 3;
     M 2 0, M 2 2, M 2 3;
     M 3 0, M 3 2, M 3 3]

noncomputable def matCLM (M : Matrix (Fin 4) (Fin 4) ℝ) :
    (Fin 4 → ℝ) →L[ℝ] ((Fin 4 → ℝ) →L[ℝ] ℝ) :=
  (lin4 (M 0 0) (M 0 1) (M 0 2) (M 0 3)).smulRight (proj4 0) +
    (lin4 (M 1 0) (M 1 1) (M 1 2) (M 1 3)).smulRight (proj4 1) +
    (lin4 (M 2 0) (M 2 1) (M 2 2) (M 2 3)).smulRight (proj4 2) +
    (lin4 (M 3 0) (M 3 1) (M 3 2) (M 3 3)).smulRight (proj4 3)

lemma matCLM_apply_single (M : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 4 → ℝ) (i : Fin 4) :
    matCLM M v (Pi.single i 1) = M.mulVec v i := by
  fin_cases i <;>
    simp [matCLM, lin4_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

lemma matCLM_injective_of_det_ne_zero {M : Matrix (Fin 4) (Fin 4) ℝ} (hdet : M.det ≠ 0) :
    Function.Injective (matCLM M) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hmv : M.mulVec v = 0 := by
    ext i
    rw [← matCLM_apply_single M v i, hv]
    rfl
  have hinv := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet)
  calc v = (1 : Matrix (Fin 4) (Fin 4) ℝ).mulVec v := (Matrix.one_mulVec v).symm
    _ = (M⁻¹ * M).mulVec v := by rw [hinv]
    _ = M⁻¹.mulVec (M.mulVec v) := (Matrix.mulVec_mulVec v M⁻¹ M).symm
    _ = M⁻¹.mulVec 0 := by rw [hmv]
    _ = 0 := Matrix.mulVec_zero _

lemma hessMat_det_of_x1_zero (ε : ℝ) (x : Fin 4 → ℝ) (hx1 : x 1 = 0) :
    (hessMat ε x).det = hessMat ε x 1 1 * (hessMat3 ε x).det := by
  have h10 : hessMat ε x 1 0 = 0 := by simp [hessMat, hx1]
  have h12 : hessMat ε x 1 2 = 0 := by simp [hessMat, hx1]
  have h13 : hessMat ε x 1 3 = 0 := by simp [hessMat, hx1]
  rw [Matrix.det_succ_row (hessMat ε x) 1, Fin.sum_univ_four]
  simp only [h10, h12, h13, mul_zero, zero_mul, add_zero, zero_add]
  have hpow : (-1 : ℝ) ^ ((1 : Fin 4).val + (1 : Fin 4).val) = 1 := by norm_num
  rw [hpow, one_mul]
  congr 1

/-- Smoothness `C^∞` of `gEps ε`. -/
lemma contDiff_gEps (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (gEps ε) := by
  have hproj : ∀ i : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 4 → ℝ => x i) :=
    fun i => (proj4 i).contDiff
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 4 → ℝ => (x 0) ^ 2 + (x 1) ^ 2) :=
    ((hproj 0).pow 2).add ((hproj 1).pow 2)
  have hv : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 4 → ℝ => (x 2) ^ 2) := (hproj 2).pow 2
  have hu : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 4 → ℝ => (x 3) ^ 2) := (hproj 3).pow 2
  have hD : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : Fin 4 → ℝ => DFun ((x 0) ^ 2 + (x 1) ^ 2) ((x 2) ^ 2) ((x 3) ^ 2)) := by
    unfold DFun
    exact (contDiff_const.add
      (contDiff_const.mul (((hs.add hv).sub contDiff_const).pow 2))).add
      (contDiff_const.mul hu)
  have hD_ne : ∀ x : Fin 4 → ℝ, DFun ((x 0) ^ 2 + (x 1) ^ 2) ((x 2) ^ 2) ((x 3) ^ 2) ≠ 0 :=
    fun x => DFun_ne_zero (sq_nonneg (x 3))
  have hH : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : Fin 4 → ℝ => HFun ((x 0) ^ 2 + (x 1) ^ 2) ((x 2) ^ 2) ((x 3) ^ 2)) := by
    unfold HFun
    exact (contDiff_const.add (contDiff_const.div hD hD_ne)).neg
  have hG : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : Fin 4 → ℝ => GFun ((x 0) ^ 2 + (x 1) ^ 2) ((x 2) ^ 2) ((x 3) ^ 2)) := by
    unfold GFun
    exact (((hs.sub hv).sub hu).div_const 2).add
      ((((contDiff_const.sub hs).sub hv).sub hu).mul hH)
  have hnorm : ContDiff ℝ (⊤ : ℕ∞) normSq := by
    unfold normSq
    exact ((((hproj 0).pow 2).add ((hproj 1).pow 2)).add ((hproj 2).pow 2)).add ((hproj 3).pow 2)
  unfold gEps
  exact hG.add ((contDiff_const.mul (contDiff_const.sub hnorm)).mul (hproj 0))

/-- Helper: congruence for `HasFDerivAt` avoiding typeclass-argument splitting. -/
lemma hasFDerivAt_congr {f g : (Fin 4 → ℝ) → ℝ} {f' g' : (Fin 4 → ℝ) →L[ℝ] ℝ} {x : Fin 4 → ℝ}
    (hg : HasFDerivAt g g' x) (hfun : f = g) (hder : f' = g') : HasFDerivAt f f' x := by
  subst hfun; subst hder; exact hg

/-- Helper: `HasFDerivAt` of `x ↦ (g x)⁻¹` and `x ↦ f x / g x`. -/
lemma hasFDerivAt_inv_real {g : (Fin 4 → ℝ) → ℝ} {g' : (Fin 4 → ℝ) →L[ℝ] ℝ} {x : Fin 4 → ℝ}
    (hg : HasFDerivAt g g' x) (hgnz : g x ≠ 0) :
    HasFDerivAt (fun y => (g y)⁻¹) ((-(g x ^ 2)⁻¹) • g') x := by
  have h : HasFDerivAt (fun y => (g y)⁻¹) _ x := (hasDerivAt_inv hgnz).hasFDerivAt.comp x hg
  refine hasFDerivAt_congr h rfl ?_
  ext z
  simp [smul_eq_mul]
  ring

lemma hasFDerivAt_div_real {f g : (Fin 4 → ℝ) → ℝ} {f' g' : (Fin 4 → ℝ) →L[ℝ] ℝ} {x : Fin 4 → ℝ}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hgnz : g x ≠ 0) :
    HasFDerivAt (fun y => f y / g y) ((g x)⁻¹ • f' + (-(f x / (g x) ^ 2)) • g') x := by
  have h := hf.mul (hasFDerivAt_inv_real hg hgnz)
  refine hasFDerivAt_congr h (by ext y; simp [div_eq_mul_inv]) ?_
  ext z
  simp [smul_eq_mul]
  field_simp [hgnz]
  ring

/-- Helper: `HasFDerivAt` of `x ↦ (x i)^2`. -/
lemma hasFDerivAt_coord_sq (i : Fin 4) (x : Fin 4 → ℝ) :
    HasFDerivAt (fun y : Fin 4 → ℝ => (y i) ^ 2) ((2 * x i) • proj4 i) x := by
  have h : HasFDerivAt (fun y : Fin 4 → ℝ => (y i) ^ 2) _ x :=
    ((proj4 i).hasFDerivAt (x := x)).pow 2
  refine hasFDerivAt_congr h rfl ?_
  ext v
  simp [smul_eq_mul]

/-- Helper: `HasFDerivAt` of `x ↦ DFun (s x) (v x) (u x)`. -/
lemma hasFDerivAt_DFun (x : Fin 4 → ℝ) :
    let s := (x 0) ^ 2 + (x 1) ^ 2
    let v := (x 2) ^ 2
    let w := s + v - 9 / 25
    HasFDerivAt (fun y : Fin 4 → ℝ => DFun ((y 0) ^ 2 + (y 1) ^ 2) ((y 2) ^ 2) ((y 3) ^ 2))
      (lin4 (1600 * w * x 0) (1600 * w * x 1) (1600 * w * x 2) (400 * x 3)) x := by
  intro s v w
  have hs := (hasFDerivAt_coord_sq 0 x).add (hasFDerivAt_coord_sq 1 x)
  have hv := hasFDerivAt_coord_sq 2 x
  have hu := hasFDerivAt_coord_sq 3 x
  have hw := (hs.add hv).sub (hasFDerivAt_const (9 / 25 : ℝ) x)
  have hD := ((hasFDerivAt_const (1 : ℝ) x).add ((hw.pow 2).const_mul 400)).add (hu.const_mul 200)
  refine hasFDerivAt_congr hD (by ext y; simp [DFun]) ?_
  ext z
  dsimp only [s, v, w]
  simp [lin4_apply]
  ring

/-- Explicit first Fréchet derivative of `gEps ε`. -/
lemma hasFDerivAt_gEps (ε : ℝ) (x : Fin 4 → ℝ) :
    HasFDerivAt (gEps ε)
      (lin4 (gradComp ε 0 x) (gradComp ε 1 x) (gradComp ε 2 x) (gradComp ε 3 x)) x := by
  have hs := (hasFDerivAt_coord_sq 0 x).add (hasFDerivAt_coord_sq 1 x)
  have hv := hasFDerivAt_coord_sq 2 x
  have hu := hasFDerivAt_coord_sq 3 x
  have hD := hasFDerivAt_DFun x
  have hD_ne : DFun ((x 0) ^ 2 + (x 1) ^ 2) ((x 2) ^ 2) ((x 3) ^ 2) ≠ 0 :=
    DFun_ne_zero (sq_nonneg (x 3))
  have hH : HasFDerivAt (fun y => HFun ((y 0) ^ 2 + (y 1) ^ 2) ((y 2) ^ 2) ((y 3) ^ 2)) _ x :=
    ((hasFDerivAt_const (1 / 20 : ℝ) x).add
      (hasFDerivAt_div_real (hasFDerivAt_const (2 / 5 : ℝ) x) hD hD_ne)).neg
  have hG := (((hs.sub hv).sub hu).mul_const (1 / 2 : ℝ)).add
      (((((hasFDerivAt_const (1 : ℝ) x).sub hs).sub hv).sub hu).mul hH)
  have hnorm : HasFDerivAt normSq _ x := (hs.add hv).add hu
  have hpert :=
    (((hasFDerivAt_const (1 : ℝ) x).sub hnorm).const_mul ε).mul ((proj4 0).hasFDerivAt (x := x))
  have htot := hG.add hpert
  refine hasFDerivAt_congr htot (by ext y; simp [gEps, GFun, normSq]; ring) ?_
  ext z
  simp [lin4_apply, gradComp, GsFun, GvFun, GuFun, HFun, normSq]
  field_simp [hD_ne]
  ring

lemma fderiv_gEps (ε : ℝ) (x : Fin 4 → ℝ) :
    fderiv ℝ (gEps ε) x =
      lin4 (gradComp ε 0 x) (gradComp ε 1 x) (gradComp ε 2 x) (gradComp ε 3 x) :=
  (hasFDerivAt_gEps ε x).fderiv

/-- Explicit Fréchet derivatives of `GsFun`, `GvFun`, `GuFun` composed with `(s, v, u)`. -/
lemma hasFDerivAt_Gs (x : Fin 4 → ℝ) :
    let s := (x 0) ^ 2 + (x 1) ^ 2
    let v := (x 2) ^ 2
    let u := (x 3) ^ 2
    HasFDerivAt (fun y : Fin 4 → ℝ => GsFun ((y 0) ^ 2 + (y 1) ^ 2) ((y 2) ^ 2) ((y 3) ^ 2))
      (lin4 (2 * x 0 * GssFun s v u) (2 * x 1 * GssFun s v u)
            (2 * x 2 * GssFun s v u) (2 * x 3 * GsuFun s v u)) x := by
  intro s v u
  have hs := (hasFDerivAt_coord_sq 0 x).add (hasFDerivAt_coord_sq 1 x)
  have hv := hasFDerivAt_coord_sq 2 x
  have hu := hasFDerivAt_coord_sq 3 x
  have hD := hasFDerivAt_DFun x
  have hD_ne : DFun s v u ≠ 0 := DFun_ne_zero (sq_nonneg (x 3))
  have hD2_ne : (DFun s v u) ^ 2 ≠ 0 := pow_ne_zero 2 hD_ne
  have hw := (hs.add hv).sub (hasFDerivAt_const (9 / 25 : ℝ) x)
  have hrem := (((hasFDerivAt_const (1 : ℝ) x).sub hs).sub hv).sub hu
  have htot := ((hasFDerivAt_const (11 / 20 : ℝ) x).add
    (hasFDerivAt_div_real (hasFDerivAt_const (2 / 5 : ℝ) x) hD hD_ne)).add
    (hasFDerivAt_div_real ((hrem.mul_const (320 : ℝ)).mul hw) (hD.pow 2) hD2_ne)
  refine hasFDerivAt_congr htot (by ext y; simp [GsFun]) ?_
  ext z
  dsimp only [s, v, u]
  simp [lin4_apply, GssFun, GsuFun]
  field_simp [hD_ne]
  ring

lemma hasFDerivAt_Gv (x : Fin 4 → ℝ) :
    let s := (x 0) ^ 2 + (x 1) ^ 2
    let v := (x 2) ^ 2
    let u := (x 3) ^ 2
    HasFDerivAt (fun y : Fin 4 → ℝ => GvFun ((y 0) ^ 2 + (y 1) ^ 2) ((y 2) ^ 2) ((y 3) ^ 2))
      (lin4 (2 * x 0 * GssFun s v u) (2 * x 1 * GssFun s v u)
            (2 * x 2 * GssFun s v u) (2 * x 3 * GsuFun s v u)) x := by
  have heq : (fun y : Fin 4 → ℝ => GvFun ((y 0) ^ 2 + (y 1) ^ 2) ((y 2) ^ 2) ((y 3) ^ 2)) =
      fun y => GsFun ((y 0) ^ 2 + (y 1) ^ 2) ((y 2) ^ 2) ((y 3) ^ 2) - 1 := by
    ext y; linarith [Gs_sub_Gv ((y 0) ^ 2 + (y 1) ^ 2) ((y 2) ^ 2) ((y 3) ^ 2)]
  rw [heq]
  have h := (hasFDerivAt_Gs x).sub (hasFDerivAt_const (1 : ℝ) x)
  exact hasFDerivAt_congr h rfl (by simp)

lemma hasFDerivAt_Gu (x : Fin 4 → ℝ) :
    let s := (x 0) ^ 2 + (x 1) ^ 2
    let v := (x 2) ^ 2
    let u := (x 3) ^ 2
    HasFDerivAt (fun y : Fin 4 → ℝ => GuFun ((y 0) ^ 2 + (y 1) ^ 2) ((y 2) ^ 2) ((y 3) ^ 2))
      (lin4 (2 * x 0 * GsuFun s v u) (2 * x 1 * GsuFun s v u)
            (2 * x 2 * GsuFun s v u) (2 * x 3 * GuuFun s v u)) x := by
  intro s v u
  have hs := (hasFDerivAt_coord_sq 0 x).add (hasFDerivAt_coord_sq 1 x)
  have hv := hasFDerivAt_coord_sq 2 x
  have hu := hasFDerivAt_coord_sq 3 x
  have hD := hasFDerivAt_DFun x
  have hD_ne : DFun s v u ≠ 0 := DFun_ne_zero (sq_nonneg (x 3))
  have hD2_ne : (DFun s v u) ^ 2 ≠ 0 := pow_ne_zero 2 hD_ne
  have hrem := (((hasFDerivAt_const (1 : ℝ) x).sub hs).sub hv).sub hu
  have htot := ((hasFDerivAt_const (-(9 / 20 : ℝ)) x).add
    (hasFDerivAt_div_real (hasFDerivAt_const (2 / 5 : ℝ) x) hD hD_ne)).add
    (hasFDerivAt_div_real (hrem.mul_const (80 : ℝ)) (hD.pow 2) hD2_ne)
  refine hasFDerivAt_congr htot (by ext y; simp [GuFun]) ?_
  ext z
  dsimp only [s, v, u]
  simp [lin4_apply, GsuFun, GuuFun]
  field_simp [hD_ne]
  ring

/-- Explicit second Fréchet derivative of `gEps ε`. -/
lemma hasFDerivAt_fderiv_gEps (ε : ℝ) (x : Fin 4 → ℝ) :
    HasFDerivAt (fderiv ℝ (gEps ε)) (matCLM (hessMat ε x)) x := by
  have heq : fderiv ℝ (gEps ε) =
      fun y => lin4 (gradComp ε 0 y) (gradComp ε 1 y) (gradComp ε 2 y) (gradComp ε 3 y) :=
    funext (fderiv_gEps ε)
  rw [heq]
  have h0 : HasFDerivAt (gradComp ε 0)
      (lin4 (hessMat ε x 0 0) (hessMat ε x 0 1) (hessMat ε x 0 2) (hessMat ε x 0 3)) x := by
    have hgs := hasFDerivAt_Gs x
    have h0sq := hasFDerivAt_coord_sq 0 x
    have h1sq := hasFDerivAt_coord_sq 1 x
    have h2sq := hasFDerivAt_coord_sq 2 x
    have h3sq := hasFDerivAt_coord_sq 3 x
    have h := ((((proj4 0).hasFDerivAt (x := x)).const_mul 2).mul hgs).add
      ((((((hasFDerivAt_const (1 : ℝ) x).sub (h0sq.const_mul 3)).sub h1sq).sub h2sq).sub
        h3sq).const_mul ε)
    refine hasFDerivAt_congr h (by ext y; simp [gradComp]) ?_
    ext z; simp [hessMat, lin4_apply]; ring
  have h1 : HasFDerivAt (gradComp ε 1)
      (lin4 (hessMat ε x 1 0) (hessMat ε x 1 1) (hessMat ε x 1 2) (hessMat ε x 1 3)) x := by
    have h := (((proj4 1).hasFDerivAt (x := x)).const_mul 2).mul
      ((hasFDerivAt_Gs x).sub (((proj4 0).hasFDerivAt (x := x)).const_mul ε))
    refine hasFDerivAt_congr h (by ext y; simp [gradComp]) ?_
    ext z; simp [hessMat, lin4_apply]; ring
  have h2 : HasFDerivAt (gradComp ε 2)
      (lin4 (hessMat ε x 2 0) (hessMat ε x 2 1) (hessMat ε x 2 2) (hessMat ε x 2 3)) x := by
    have h := (((proj4 2).hasFDerivAt (x := x)).const_mul 2).mul
      ((hasFDerivAt_Gv x).sub (((proj4 0).hasFDerivAt (x := x)).const_mul ε))
    refine hasFDerivAt_congr h (by ext y; simp [gradComp]) ?_
    ext z; simp [hessMat, lin4_apply]; ring
  have h3 : HasFDerivAt (gradComp ε 3)
      (lin4 (hessMat ε x 3 0) (hessMat ε x 3 1) (hessMat ε x 3 2) (hessMat ε x 3 3)) x := by
    have h := (((proj4 3).hasFDerivAt (x := x)).const_mul 2).mul
      ((hasFDerivAt_Gu x).sub (((proj4 0).hasFDerivAt (x := x)).const_mul ε))
    refine hasFDerivAt_congr h (by ext y; simp [gradComp]) ?_
    ext z; simp [hessMat, lin4_apply]; ring
  have htot := (((h0.smul_const (proj4 0)).add
    (h1.smul_const (proj4 1))).add
    (h2.smul_const (proj4 2))).add
    (h3.smul_const (proj4 3))
  exact htot

lemma fderiv_fderiv_gEps (ε : ℝ) (x : Fin 4 → ℝ) :
    fderiv ℝ (fderiv ℝ (gEps ε)) x = matCLM (hessMat ε x) :=
  (hasFDerivAt_fderiv_gEps ε x).fderiv

/-! #### Complete Critical-Point Classification of `gEps 0` and Compactness Perturbation -/

lemma crit_g0_classification {x : Fin 4 → ℝ} (hx : x ∈ unitBall4)
    (hcrit : fderiv ℝ (gEps 0) x = 0) :
    normSq x < 1 ∧
    gEps 0 x ≠ 0 ∧
    (x 0 = 0 ∧ x 1 = 0 → (hessMat 0 x).det ≠ 0) ∧
    (x 1 = 0 ∧ x 0 ≠ 0 → (hessMat3 0 x).det ≠ 0) := by
  rw [fderiv_gEps, lin4_eq_zero_iff] at hcrit
  rcases hcrit with ⟨hc0, hc1, hc2, hc3⟩
  simp only [gradComp, zero_mul, add_zero, sub_zero] at hc0 hc1 hc2 hc3
  let s := (x 0) ^ 2 + (x 1) ^ 2
  let v := (x 2) ^ 2
  let u := (x 3) ^ 2
  have hs_nn : 0 ≤ s := by dsimp only [s]; positivity
  have hv_nn : 0 ≤ v := sq_nonneg (x 2)
  have hu_nn : 0 ≤ u := sq_nonneg (x 3)
  have hball : s + v + u ≤ 1 := by simpa [unitBall4, normSq, s, v, u, add_assoc] using hx
  -- Step 1: normSq x < 1 (no critical point on S^3)
  have hlt1 : normSq x < 1 := by
    refine lt_of_le_of_ne hx fun h1 => ?_
    have hrem : 1 - s - v - u = 0 := by
      have : s + v + u = 1 := by simpa [normSq, s, v, u, add_assoc] using h1
      linarith
    have hD_ge : 1 ≤ DFun s v u := DFun_ge_one hu_nn
    have hD_pos : 0 < DFun s v u := lt_of_lt_of_le zero_lt_one hD_ge
    have hdiv_le : (2 / 5 : ℝ) / DFun s v u ≤ 2 / 5 := by rw [div_le_iff₀ hD_pos]; linarith
    have hdiv_nn : (0 : ℝ) ≤ (2 / 5 : ℝ) / DFun s v u := by positivity
    have hGs_pos : 0 < GsFun s v u := by
      unfold GsFun; rw [hrem, zero_mul, zero_mul, zero_div, add_zero]; linarith
    have hGv_neg : GvFun s v u < 0 := by
      unfold GvFun; rw [hrem, zero_mul, zero_mul, zero_div, add_zero]; linarith
    have hGu_neg : GuFun s v u < 0 := by
      unfold GuFun; rw [hrem, zero_mul, zero_div, add_zero]; linarith
    have hx0 : x 0 = 0 := by nlinarith
    have hx1 : x 1 = 0 := by nlinarith
    have hx2 : x 2 = 0 := by nlinarith
    have hx3 : x 3 = 0 := by nlinarith
    rw [normSq, hx0, hx1, hx2, hx3] at h1; norm_num at h1
  -- Step 2: Either s = 0 or v = 0 (since Gs - Gv = 1)
  have hsv : s = 0 ∨ v = 0 := by
    by_contra h
    push Not at h
    have hGs0 : GsFun s v u = 0 := by
      by_cases hx0 : x 0 = 0
      · have hx1 : x 1 ≠ 0 := by intro hx1; apply h.1; simp [s, hx0, hx1]
        exact (mul_eq_zero.mp hc1).resolve_left (mul_ne_zero two_ne_zero hx1)
      · exact (mul_eq_zero.mp hc0).resolve_left (mul_ne_zero two_ne_zero hx0)
    have hGv0 : GvFun s v u = 0 := by
      have hx2 : x 2 ≠ 0 := fun hx2 => h.2 (by simp [v, hx2])
      exact (mul_eq_zero.mp hc2).resolve_left (mul_ne_zero two_ne_zero hx2)
    linarith [Gs_sub_Gv s v u]
  -- Step 3: x 3 = 0 (so u = 0)
  have hx3_zero : x 3 = 0 := by
    by_contra hx3
    have hGu0 : GuFun s v u = 0 := (mul_eq_zero.mp hc3).resolve_left (mul_ne_zero two_ne_zero hx3)
    rcases hsv with hs0 | hv0
    · by_cases hv0' : v = 0
      · rw [hs0, hv0'] at hGu0
        exact ne_of_lt (GuFun_0_0_neg hu_nn) hGu0
      · have hx2 : x 2 ≠ 0 := fun h2 => hv0' (by simp [v, h2])
        have hGv0 : GvFun s v u = 0 :=
          (mul_eq_zero.mp hc2).resolve_left (mul_ne_zero two_ne_zero hx2)
        rw [hs0] at hGv0 hGu0
        exact not_Gv_and_Gu_zero hv_nn hu_nn (by linarith) hGv0 hGu0
    · by_cases hs0' : s = 0
      · rw [hs0', hv0] at hGu0
        exact ne_of_lt (GuFun_0_0_neg hu_nn) hGu0
      · have hGs0 : GsFun s v u = 0 := by
          by_cases hx0 : x 0 = 0
          · have hx1 : x 1 ≠ 0 := fun h1 => hs0' (by simp [s, hx0, h1])
            exact (mul_eq_zero.mp hc1).resolve_left (mul_ne_zero two_ne_zero hx1)
          · exact (mul_eq_zero.mp hc0).resolve_left (mul_ne_zero two_ne_zero hx0)
        rw [hv0] at hGs0 hGu0
        exact ne_of_gt (Gu_pos_of_Gs_zero hs_nn hu_nn (by linarith) hGs0) hGu0
  have hu0 : u = 0 := by simp [u, hx3_zero]
  -- Step 4: Analyze the remaining 2 branches (s = 0 vs v = 0) with u = 0
  refine ⟨hlt1, ?_, ?_, ?_⟩
  · -- gEps 0 x ≠ 0
    simp only [gEps, zero_mul, add_zero]
    change GFun s v u ≠ 0
    rcases hsv with hs0 | hv0
    · have : GFun s v u < 0 := by
        rw [hs0, hu0]
        exact lt_of_le_of_lt (GFun_s_zero_neg hv_nn le_rfl (by linarith)) (by norm_num)
      exact ne_of_lt this
    · by_cases hs0' : s = 0
      · have : GFun s v u < 0 := by
          rw [hs0', hu0]
          exact lt_of_le_of_lt (GFun_s_zero_neg hv_nn le_rfl (by linarith)) (by norm_num)
        exact ne_of_lt this
      · have hGs0 : GsFun s v u = 0 := by
          by_cases hx0 : x 0 = 0
          · have hx1 : x 1 ≠ 0 := fun h1 => hs0' (by simp [s, hx0, h1])
            exact (mul_eq_zero.mp hc1).resolve_left (mul_ne_zero two_ne_zero hx1)
          · exact (mul_eq_zero.mp hc0).resolve_left (mul_ne_zero two_ne_zero hx0)
        rw [hv0, hu0] at hGs0 ⊢
        exact (crit_s_axis_props hs_nn (by linarith) hGs0).1
  · -- If x 0 = 0 ∧ x 1 = 0 then det (hessMat 0 x) ≠ 0
    rintro ⟨hx0, hx1⟩
    have hs0 : s = 0 := by simp [s, hx0, hx1]
    have hdet_diag : (hessMat 0 x).det =
        (2 * GsFun 0 v 0) * (2 * GsFun 0 v 0) *
          (2 * GvFun 0 v 0 + 4 * v * GssFun 0 v 0) * (2 * GuFun 0 v 0) := by
      have hdiag : hessMat 0 x = Matrix.diagonal
          ![2 * GsFun 0 v 0, 2 * GsFun 0 v 0,
            2 * GvFun 0 v 0 + 4 * v * GssFun 0 v 0, 2 * GuFun 0 v 0] := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [hessMat, hx0, hx1, hx3_zero, v]
      rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_four]
      simp [mul_assoc]
    rw [hdet_diag]
    by_cases hx2 : x 2 = 0
    · have hv0 : v = 0 := by simp [v, hx2]
      rw [hv0]
      have hGu_neg : GuFun 0 0 0 < 0 := GuFun_0_0_neg le_rfl
      have hD0 : DFun 0 0 0 = 5284 / 100 := by unfold DFun; norm_num
      have hGs_pos : 0 < GsFun 0 0 0 := by unfold GsFun; rw [hD0]; norm_num
      have hGv_neg : GvFun 0 0 0 < 0 := by unfold GvFun; rw [hD0]; norm_num
      have h1 : 2 * GsFun 0 0 0 ≠ 0 := by linarith
      have h2 : 2 * GvFun 0 0 0 + 4 * 0 * GssFun 0 0 0 ≠ 0 := by linarith
      have h3 : 2 * GuFun 0 0 0 ≠ 0 := by linarith
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h1) h2) h3
    · have hGv0 : GvFun 0 v 0 = 0 := by
        have htmp : GvFun s v u = 0 :=
          (mul_eq_zero.mp hc2).resolve_left (mul_ne_zero two_ne_zero hx2)
        rwa [hs0, hu0] at htmp
      have hGs1 : GsFun 0 v 0 = 1 := by linarith [Gs_sub_Gv 0 v 0]
      have ⟨_, hGu_pos, hGss_ne⟩ := crit_v_axis_props hv_nn (by linarith) hGv0
      have hv_pos : 0 < v := sq_pos_of_ne_zero hx2
      rw [hGs1, hGv0]
      have h1 : 2 * (1 : ℝ) ≠ 0 := by norm_num
      have h2 : 2 * (0 : ℝ) + 4 * v * GssFun 0 v 0 ≠ 0 := by
        rw [mul_zero, zero_add]; exact mul_ne_zero (by linarith) hGss_ne
      have h3 : 2 * GuFun 0 v 0 ≠ 0 := by linarith
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h1) h2) h3
  · -- If x 1 = 0 ∧ x 0 ≠ 0 then det (hessMat3 0 x) ≠ 0
    rintro ⟨hx1, hx0⟩
    have hs_pos : 0 < s := by
      have : 0 < (x 0) ^ 2 := sq_pos_of_ne_zero hx0
      dsimp only [s]; linarith [sq_nonneg (x 1)]
    have hv0 : v = 0 := hsv.resolve_left (ne_of_gt hs_pos)
    have hx2 : x 2 = 0 := sq_eq_zero_iff.mp hv0
    have hGs0 : GsFun s 0 0 = 0 := by
      have htmp : GsFun s v u = 0 :=
        (mul_eq_zero.mp hc0).resolve_left (mul_ne_zero two_ne_zero hx0)
      rwa [hv0, hu0] at htmp
    have hGv_neg1 : GvFun s 0 0 = -1 := by linarith [Gs_sub_Gv s 0 0]
    have ⟨_, hGu_pos, hGss_ne⟩ := crit_s_axis_props hs_nn (by linarith) hGs0
    have hdet3_diag : (hessMat3 0 x).det =
        (4 * (x 0) ^ 2 * GssFun s 0 0) * (2 * GvFun s 0 0) * (2 * GuFun s 0 0) := by
      have hs0' : GsFun ((x 0) ^ 2) 0 0 = 0 := by simpa [s, hx1] using hGs0
      have hv0' : GvFun ((x 0) ^ 2) 0 0 = GvFun s 0 0 := by simp [s, hx1]
      have hu0' : GuFun ((x 0) ^ 2) 0 0 = GuFun s 0 0 := by simp [s, hx1]
      have hss0' : GssFun ((x 0) ^ 2) 0 0 = GssFun s 0 0 := by simp [s, hx1]
      have hdiag3 : hessMat3 0 x = Matrix.diagonal
          ![4 * (x 0) ^ 2 * GssFun s 0 0, 2 * GvFun s 0 0, 2 * GuFun s 0 0] := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [hessMat3, hessMat, hx1, hx2, hx3_zero, hs0', hv0', hu0', hss0']
      rw [hdiag3, Matrix.det_diagonal, Fin.prod_univ_three]
      simp [mul_assoc]
    rw [hdet3_diag, hGv_neg1]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by positivity) hGss_ne) (by norm_num))
      (by linarith)

/-! #### Exact Algebraic Identity for Critical Points of `gEps ε` (`ε > 0`) -/

lemma crit_gEps_x1_zero {ε : ℝ} (hε : 0 < ε) {x : Fin 4 → ℝ} (hx_lt : normSq x < 1)
    (hcrit : fderiv ℝ (gEps ε) x = 0) :
    x 1 = 0 ∧
      (x 0 ≠ 0 → hessMat ε x 1 1 = -(ε * (1 - normSq x) / x 0)) := by
  rw [fderiv_gEps, lin4_eq_zero_iff] at hcrit
  rcases hcrit with ⟨hc0, hc1, _, _⟩
  simp only [gradComp] at hc0 hc1
  let s := (x 0) ^ 2 + (x 1) ^ 2
  let v := (x 2) ^ 2
  let u := (x 3) ^ 2
  have hx1_zero : x 1 = 0 := by
    by_contra hx1
    have hGs_eq : GsFun s v u = ε * x 0 := by
      have := (mul_eq_zero.mp hc1).resolve_left (mul_ne_zero two_ne_zero hx1)
      linarith
    have hplug : ε * (1 - normSq x) = 0 := by
      have : 2 * x 0 * GsFun s v u +
          ε * (1 - 3 * (x 0) ^ 2 - (x 1) ^ 2 - (x 2) ^ 2 - (x 3) ^ 2) =
          ε * (1 - normSq x) := by
        rw [hGs_eq]; unfold normSq; ring
      linarith
    have hpos : 0 < ε * (1 - normSq x) := mul_pos hε (by linarith)
    linarith
  refine ⟨hx1_zero, fun hx0 => ?_⟩
  simp only [hessMat, hx1_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 : 2 * x 0 * (GsFun ((x 0) ^ 2) ((x 2) ^ 2) ((x 3) ^ 2) - ε * x 0) =
      -(ε * (1 - normSq x)) := by
    have hc0' : 2 * x 0 * GsFun ((x 0) ^ 2) ((x 2) ^ 2) ((x 3) ^ 2) +
        ε * (1 - 3 * (x 0) ^ 2 - 0 ^ 2 - (x 2) ^ 2 - (x 3) ^ 2) = 0 := by
      simpa [hx1_zero] using hc0
    unfold normSq; rw [hx1_zero]; linarith
  rw [zero_mul, add_zero, ← neg_div, eq_div_iff hx0]
  have : 2 * (GsFun ((x 0) ^ 2) ((x 2) ^ 2) ((x 3) ^ 2) - ε * x 0) * x 0 =
      2 * x 0 * (GsFun ((x 0) ^ 2) ((x 2) ^ 2) ((x 3) ^ 2) - ε * x 0) := by ring
  linarith

/-! #### Continuity of `gradComp`, `hessMat`, `hessMat3`, and Compactness Perturbation -/

lemma isCompact_unitBall4 : IsCompact unitBall4 := by
  have hcl : IsClosed unitBall4 := by
    have hcont : Continuous normSq := by
      unfold normSq; fun_prop
    exact isClosed_le hcont continuous_const
  have hbdd : Bornology.IsBounded unitBall4 := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin 4 → ℝ)]
    refine ⟨1, fun x hx => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hsq : (x i) ^ 2 ≤ 1 := by
      change (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 ≤ 1 at hx
      fin_cases i
      · exact (by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)] : (x 0) ^ 2 ≤ 1)
      · exact (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 2), sq_nonneg (x 3)] : (x 1) ^ 2 ≤ 1)
      · exact (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 3)] : (x 2) ^ 2 ≤ 1)
      · exact (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)] : (x 3) ^ 2 ≤ 1)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith
  exact Metric.isCompact_of_isClosed_isBounded hcl hbdd

lemma continuous_gradComp_pair (i : Fin 4) :
    Continuous (fun p : ℝ × (Fin 4 → ℝ) => gradComp p.1 i p.2) := by
  have hD : Continuous (fun p : ℝ × (Fin 4 → ℝ) =>
      DFun ((p.2 0) ^ 2 + (p.2 1) ^ 2) ((p.2 2) ^ 2) ((p.2 3) ^ 2)) := by
    unfold DFun; fun_prop
  have hD_ne : ∀ p : ℝ × (Fin 4 → ℝ),
      DFun ((p.2 0) ^ 2 + (p.2 1) ^ 2) ((p.2 2) ^ 2) ((p.2 3) ^ 2) ≠ 0 :=
    fun p => DFun_ne_zero (sq_nonneg (p.2 3))
  have hGs : Continuous (fun p : ℝ × (Fin 4 → ℝ) =>
      GsFun ((p.2 0) ^ 2 + (p.2 1) ^ 2) ((p.2 2) ^ 2) ((p.2 3) ^ 2)) := by
    unfold GsFun
    exact (continuous_const.add (continuous_const.div hD hD_ne)).add
      ((by fun_prop : Continuous fun p : ℝ × (Fin 4 → ℝ) =>
          (1 - ((p.2 0) ^ 2 + (p.2 1) ^ 2) - (p.2 2) ^ 2 - (p.2 3) ^ 2) * 320 *
            (((p.2 0) ^ 2 + (p.2 1) ^ 2) + (p.2 2) ^ 2 - 9 / 25)).div
        (hD.pow 2) (fun p => pow_ne_zero 2 (hD_ne p)))
  have hGv : Continuous (fun p : ℝ × (Fin 4 → ℝ) =>
      GvFun ((p.2 0) ^ 2 + (p.2 1) ^ 2) ((p.2 2) ^ 2) ((p.2 3) ^ 2)) := by
    have : (fun p : ℝ × (Fin 4 → ℝ) =>
        GvFun ((p.2 0) ^ 2 + (p.2 1) ^ 2) ((p.2 2) ^ 2) ((p.2 3) ^ 2)) =
        fun p => GsFun ((p.2 0) ^ 2 + (p.2 1) ^ 2) ((p.2 2) ^ 2) ((p.2 3) ^ 2) - 1 := by
      ext p; linarith [Gs_sub_Gv ((p.2 0) ^ 2 + (p.2 1) ^ 2) ((p.2 2) ^ 2) ((p.2 3) ^ 2)]
    rw [this]; exact hGs.sub continuous_const
  have hGu : Continuous (fun p : ℝ × (Fin 4 → ℝ) =>
      GuFun ((p.2 0) ^ 2 + (p.2 1) ^ 2) ((p.2 2) ^ 2) ((p.2 3) ^ 2)) := by
    unfold GuFun
    exact (continuous_const.add (continuous_const.div hD hD_ne)).add
      ((by fun_prop : Continuous fun p : ℝ × (Fin 4 → ℝ) =>
          (1 - ((p.2 0) ^ 2 + (p.2 1) ^ 2) - (p.2 2) ^ 2 - (p.2 3) ^ 2) * 80).div
        (hD.pow 2) (fun p => pow_ne_zero 2 (hD_ne p)))
  fin_cases i
  · unfold gradComp; dsimp only
    exact ((continuous_const.mul ((continuous_apply 0).comp continuous_snd)).mul hGs).add
      (by fun_prop)
  · unfold gradComp; dsimp only
    exact (continuous_const.mul ((continuous_apply 1).comp continuous_snd)).mul
      (hGs.sub (continuous_fst.mul ((continuous_apply 0).comp continuous_snd)))
  · unfold gradComp; dsimp only
    exact (continuous_const.mul ((continuous_apply 2).comp continuous_snd)).mul
      (hGv.sub (continuous_fst.mul ((continuous_apply 0).comp continuous_snd)))
  · unfold gradComp; dsimp only
    exact (continuous_const.mul ((continuous_apply 3).comp continuous_snd)).mul
      (hGu.sub (continuous_fst.mul ((continuous_apply 0).comp continuous_snd)))

lemma continuous_hessMat_entry (i j : Fin 4) :
    Continuous (fun p : ℝ × (Fin 4 → ℝ) => hessMat p.1 p.2 i j) := by
  have hD : Continuous (fun p : ℝ × (Fin 4 → ℝ) =>
      DFun ((p.2 0) ^ 2 + (p.2 1) ^ 2) ((p.2 2) ^ 2) ((p.2 3) ^ 2)) := by
    unfold DFun; fun_prop
  have hD_ne : ∀ p : ℝ × (Fin 4 → ℝ),
      DFun ((p.2 0) ^ 2 + (p.2 1) ^ 2) ((p.2 2) ^ 2) ((p.2 3) ^ 2) ≠ 0 :=
    fun p => DFun_ne_zero (sq_nonneg (p.2 3))
  have hGs : Continuous (fun p : ℝ × (Fin 4 → ℝ) =>
      GsFun ((p.2 0) ^ 2 + (p.2 1) ^ 2) ((p.2 2) ^ 2) ((p.2 3) ^ 2)) := by
    unfold GsFun
    exact (continuous_const.add (continuous_const.div hD hD_ne)).add
      ((by fun_prop : Continuous fun p : ℝ × (Fin 4 → ℝ) =>
          (1 - ((p.2 0) ^ 2 + (p.2 1) ^ 2) - (p.2 2) ^ 2 - (p.2 3) ^ 2) * 320 *
            (((p.2 0) ^ 2 + (p.2 1) ^ 2) + (p.2 2) ^ 2 - 9 / 25)).div
        (hD.pow 2) (fun p => pow_ne_zero 2 (hD_ne p)))
  have hGv : Continuous (fun p : ℝ × (Fin 4 → ℝ) =>
      GvFun ((p.2 0) ^ 2 + (p.2 1) ^ 2) ((p.2 2) ^ 2) ((p.2 3) ^ 2)) := by
    unfold GvFun
    exact (continuous_const.add (continuous_const.div hD hD_ne)).add
      ((by fun_prop : Continuous fun p : ℝ × (Fin 4 → ℝ) =>
          (1 - ((p.2 0) ^ 2 + (p.2 1) ^ 2) - (p.2 2) ^ 2 - (p.2 3) ^ 2) * 320 *
            (((p.2 0) ^ 2 + (p.2 1) ^ 2) + (p.2 2) ^ 2 - 9 / 25)).div
        (hD.pow 2) (fun p => pow_ne_zero 2 (hD_ne p)))
  have hGu : Continuous (fun p : ℝ × (Fin 4 → ℝ) =>
      GuFun ((p.2 0) ^ 2 + (p.2 1) ^ 2) ((p.2 2) ^ 2) ((p.2 3) ^ 2)) := by
    unfold GuFun
    exact (continuous_const.add (continuous_const.div hD hD_ne)).add
      ((by fun_prop : Continuous fun p : ℝ × (Fin 4 → ℝ) =>
          (1 - ((p.2 0) ^ 2 + (p.2 1) ^ 2) - (p.2 2) ^ 2 - (p.2 3) ^ 2) * 80).div
        (hD.pow 2) (fun p => pow_ne_zero 2 (hD_ne p)))
  have hGss : Continuous (fun p : ℝ × (Fin 4 → ℝ) =>
      GssFun ((p.2 0) ^ 2 + (p.2 1) ^ 2) ((p.2 2) ^ 2) ((p.2 3) ^ 2)) := by
    unfold GssFun
    exact ((by fun_prop : Continuous fun p : ℝ × (Fin 4 → ℝ) =>
          -640 * (((p.2 0) ^ 2 + (p.2 1) ^ 2) + (p.2 2) ^ 2 - 9 / 25) +
            320 * (1 - ((p.2 0) ^ 2 + (p.2 1) ^ 2) - (p.2 2) ^ 2 - (p.2 3) ^ 2)).div
        (hD.pow 2) (fun p => pow_ne_zero 2 (hD_ne p))).sub
      ((by fun_prop : Continuous fun p : ℝ × (Fin 4 → ℝ) =>
          512000 * (1 - ((p.2 0) ^ 2 + (p.2 1) ^ 2) - (p.2 2) ^ 2 - (p.2 3) ^ 2) *
            (((p.2 0) ^ 2 + (p.2 1) ^ 2) + (p.2 2) ^ 2 - 9 / 25) ^ 2).div
        (hD.pow 3) (fun p => pow_ne_zero 3 (hD_ne p)))
  have hGsu : Continuous (fun p : ℝ × (Fin 4 → ℝ) =>
      GsuFun ((p.2 0) ^ 2 + (p.2 1) ^ 2) ((p.2 2) ^ 2) ((p.2 3) ^ 2)) := by
    unfold GsuFun
    exact ((by fun_prop : Continuous fun p : ℝ × (Fin 4 → ℝ) =>
          -80 - 320 * (((p.2 0) ^ 2 + (p.2 1) ^ 2) + (p.2 2) ^ 2 - 9 / 25)).div
        (hD.pow 2) (fun p => pow_ne_zero 2 (hD_ne p))).sub
      ((by fun_prop : Continuous fun p : ℝ × (Fin 4 → ℝ) =>
          128000 * (1 - ((p.2 0) ^ 2 + (p.2 1) ^ 2) - (p.2 2) ^ 2 - (p.2 3) ^ 2) *
            (((p.2 0) ^ 2 + (p.2 1) ^ 2) + (p.2 2) ^ 2 - 9 / 25)).div
        (hD.pow 3) (fun p => pow_ne_zero 3 (hD_ne p)))
  have hGuu : Continuous (fun p : ℝ × (Fin 4 → ℝ) =>
      GuuFun ((p.2 0) ^ 2 + (p.2 1) ^ 2) ((p.2 2) ^ 2) ((p.2 3) ^ 2)) := by
    unfold GuuFun
    exact ((continuous_const.div (hD.pow 2) (fun p => pow_ne_zero 2 (hD_ne p))).neg).sub
      ((by fun_prop : Continuous fun p : ℝ × (Fin 4 → ℝ) =>
          32000 * (1 - ((p.2 0) ^ 2 + (p.2 1) ^ 2) - (p.2 2) ^ 2 - (p.2 3) ^ 2)).div
        (hD.pow 3) (fun p => pow_ne_zero 3 (hD_ne p)))
  fin_cases i <;> fin_cases j <;>
    simp only [hessMat, Matrix.of_apply, Matrix.cons_val'] <;> fun_prop

lemma continuous_gEps_pair : Continuous (fun p : ℝ × (Fin 4 → ℝ) => gEps p.1 p.2) := by
  have hD : Continuous (fun p : ℝ × (Fin 4 → ℝ) =>
      DFun ((p.2 0) ^ 2 + (p.2 1) ^ 2) ((p.2 2) ^ 2) ((p.2 3) ^ 2)) := by
    unfold DFun; fun_prop
  have hD_ne : ∀ p : ℝ × (Fin 4 → ℝ),
      DFun ((p.2 0) ^ 2 + (p.2 1) ^ 2) ((p.2 2) ^ 2) ((p.2 3) ^ 2) ≠ 0 :=
    fun p => DFun_ne_zero (sq_nonneg (p.2 3))
  have hH : Continuous (fun p : ℝ × (Fin 4 → ℝ) =>
      HFun ((p.2 0) ^ 2 + (p.2 1) ^ 2) ((p.2 2) ^ 2) ((p.2 3) ^ 2)) := by
    unfold HFun; exact (continuous_const.add (continuous_const.div hD hD_ne)).neg
  unfold gEps GFun normSq
  fun_prop

lemma exists_small_eps_regular_and_morse :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2000 ∧
      (∀ x ∈ unitBall4, gEps ε x = 0 → fderiv ℝ (gEps ε) x ≠ 0) ∧
      (∀ x ∈ unitBall4, fderiv ℝ (gEps ε) x = 0 →
        Function.Injective (fderiv ℝ (fderiv ℝ (gEps ε)) x)) := by
  -- Step A: Regularity of 0 for all sufficiently small ε > 0
  have hreg : ∃ δ₁ : ℝ, 0 < δ₁ ∧
      ∀ ε, 0 < ε → ε < δ₁ → ∀ x ∈ unitBall4, gEps ε x = 0 → fderiv ℝ (gEps ε) x ≠ 0 := by
    by_contra h
    push Not at h
    have hseq : ∀ n : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε < 1 / ((n : ℝ) + 1) ∧
        ∃ x ∈ unitBall4, gEps ε x = 0 ∧ fderiv ℝ (gEps ε) x = 0 := fun n =>
      h (1 / ((n : ℝ) + 1)) (by positivity)
    choose εseq hε_pos hε_lt xseq hx_mem hg0 hfd0 using hseq
    obtain ⟨xstar, hxstar, φ, hφ_mono, hx_tend⟩ :=
      isCompact_unitBall4.tendsto_subseq hx_mem
    have hε_tend : Filter.Tendsto (fun k => εseq (φ k)) Filter.atTop (nhds 0) := by
      refine squeeze_zero (fun k => le_of_lt (hε_pos (φ k))) (fun k => le_of_lt (hε_lt (φ k))) ?_
      have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      exact h1.comp hφ_mono.tendsto_atTop
    have hp_tend := hε_tend.prodMk_nhds hx_tend
    have hg_lim : gEps 0 xstar = 0 := by
      have ht := (continuous_gEps_pair.tendsto (0, xstar)).comp hp_tend
      have ht' : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (nhds (gEps 0 xstar)) :=
        ht.congr (fun k => by simpa [Function.comp_apply] using hg0 (φ k))
      exact tendsto_nhds_unique ht' tendsto_const_nhds
    have hfd_lim : fderiv ℝ (gEps 0) xstar = 0 := by
      rw [fderiv_gEps, lin4_eq_zero_iff]
      have hcomp : ∀ i : Fin 4, gradComp 0 i xstar = 0 := by
        intro i
        have ht := ((continuous_gradComp_pair i).tendsto (0, xstar)).comp hp_tend
        have ht' : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (nhds (gradComp 0 i xstar)) :=
          ht.congr fun k => by
            dsimp only [Function.comp_apply]
            have hk := hfd0 (φ k)
            rw [fderiv_gEps, lin4_eq_zero_iff] at hk
            fin_cases i <;> tauto
        exact tendsto_nhds_unique ht' tendsto_const_nhds
      exact ⟨hcomp 0, hcomp 1, hcomp 2, hcomp 3⟩
    exact (crit_g0_classification hxstar hfd_lim).2.1 hg_lim
  -- Step B: Nondegeneracy of all critical points for all sufficiently small ε > 0
  have hmorse : ∃ δ₂ : ℝ, 0 < δ₂ ∧
      ∀ ε, 0 < ε → ε < δ₂ → ∀ x ∈ unitBall4, fderiv ℝ (gEps ε) x = 0 →
        Function.Injective (fderiv ℝ (fderiv ℝ (gEps ε)) x) := by
    by_contra h
    push Not at h
    have hseq : ∀ n : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε < 1 / ((n : ℝ) + 1) ∧
        ∃ x ∈ unitBall4, fderiv ℝ (gEps ε) x = 0 ∧
          ¬ Function.Injective (fderiv ℝ (fderiv ℝ (gEps ε)) x) := fun n =>
      h (1 / ((n : ℝ) + 1)) (by positivity)
    choose εseq hε_pos hε_lt xseq hx_mem hfd0 hnotinj using hseq
    have hdet0 : ∀ n : ℕ, (hessMat (εseq n) (xseq n)).det = 0 := by
      intro n
      by_contra hne
      apply hnotinj n
      rw [fderiv_fderiv_gEps]
      exact matCLM_injective_of_det_ne_zero hne
    obtain ⟨xstar, hxstar, φ, hφ_mono, hx_tend⟩ :=
      isCompact_unitBall4.tendsto_subseq hx_mem
    have hε_tend : Filter.Tendsto (fun k => εseq (φ k)) Filter.atTop (nhds 0) := by
      refine squeeze_zero (fun k => le_of_lt (hε_pos (φ k))) (fun k => le_of_lt (hε_lt (φ k))) ?_
      exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
    have hp_tend := hε_tend.prodMk_nhds hx_tend
    have hfd_lim : fderiv ℝ (gEps 0) xstar = 0 := by
      rw [fderiv_gEps, lin4_eq_zero_iff]
      have hcomp : ∀ i : Fin 4, gradComp 0 i xstar = 0 := by
        intro i
        have ht := ((continuous_gradComp_pair i).tendsto (0, xstar)).comp hp_tend
        have ht' : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (nhds (gradComp 0 i xstar)) :=
          ht.congr fun k => by
            dsimp only [Function.comp_apply]
            have hk := hfd0 (φ k)
            rw [fderiv_gEps, lin4_eq_zero_iff] at hk
            fin_cases i <;> tauto
        exact tendsto_nhds_unique ht' tendsto_const_nhds
      exact ⟨hcomp 0, hcomp 1, hcomp 2, hcomp 3⟩
    have hcls := crit_g0_classification hxstar hfd_lim
    -- Eventually normSq (xseq (φ k)) < 1, so xseq (φ k) 1 = 0, hence xstar 1 = 0
    have hcont_norm : Continuous normSq := by unfold normSq; fun_prop
    have hlt_ev : ∀ᶠ k in Filter.atTop, normSq (xseq (φ k)) < 1 :=
      (hcont_norm.tendsto xstar |>.comp hx_tend).eventually (gt_mem_nhds hcls.1)
    have hx1_ev : ∀ᶠ k in Filter.atTop, xseq (φ k) 1 = 0 :=
      hlt_ev.mono fun k hk => (crit_gEps_x1_zero (hε_pos (φ k)) hk (hfd0 (φ k))).1
    have hxstar1 : xstar 1 = 0 := by
      have ht := ((continuous_apply 1).tendsto xstar).comp hx_tend
      have ht0 : Filter.Tendsto (fun k => xseq (φ k) 1) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.congr' (hx1_ev.mono fun k hk => hk.symm)
      exact tendsto_nhds_unique ht ht0
    have hcont_det4 : Continuous (fun p : ℝ × (Fin 4 → ℝ) => (hessMat p.1 p.2).det) :=
      Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j =>
        continuous_hessMat_entry i j)
    by_cases hxstar0 : xstar 0 = 0
    · -- Case 1: xstar 0 = 0 ∧ xstar 1 = 0 → det (hessMat 0 xstar) ≠ 0
      have hdet_lim : (hessMat 0 xstar).det = 0 := by
        have ht := (hcont_det4.tendsto (0, xstar)).comp hp_tend
        have ht' : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop
            (nhds (hessMat 0 xstar).det) :=
          ht.congr (fun k => by simpa [Function.comp_apply] using hdet0 (φ k))
        exact tendsto_nhds_unique ht' tendsto_const_nhds
      exact hcls.2.2.1 ⟨hxstar0, hxstar1⟩ hdet_lim
    · -- Case 2: xstar 0 ≠ 0 ∧ xstar 1 = 0 → eventually det (hessMat3) = 0
      have hx0_ev : ∀ᶠ k in Filter.atTop, xseq (φ k) 0 ≠ 0 :=
        (((continuous_apply 0).tendsto xstar).comp hx_tend).eventually (isOpen_ne.mem_nhds hxstar0)
      have hdet3_ev : ∀ᶠ k in Filter.atTop, (hessMat3 (εseq (φ k)) (xseq (φ k))).det = 0 := by
        filter_upwards [hlt_ev, hx0_ev] with k hlt hx0k
        have hcx := crit_gEps_x1_zero (hε_pos (φ k)) hlt (hfd0 (φ k))
        have hbd := hessMat_det_of_x1_zero (εseq (φ k)) (xseq (φ k)) hcx.1
        rw [hdet0 (φ k), hcx.2 hx0k] at hbd
        have hfac_ne : -(εseq (φ k) * (1 - normSq (xseq (φ k))) / xseq (φ k) 0) ≠ 0 := by
          apply neg_ne_zero.mpr
          apply div_ne_zero _ hx0k
          exact ne_of_gt (mul_pos (hε_pos (φ k)) (by linarith))
        exact (mul_eq_zero.mp hbd.symm).resolve_left hfac_ne
      have hcont_det3 : Continuous (fun p : ℝ × (Fin 4 → ℝ) => (hessMat3 p.1 p.2).det) := by
        refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
        fin_cases i <;> fin_cases j <;>
          simp only [hessMat3, Matrix.of_apply, Matrix.cons_val'] <;>
          exact continuous_hessMat_entry _ _
      have hdet3_lim : (hessMat3 0 xstar).det = 0 := by
        have ht := (hcont_det3.tendsto (0, xstar)).comp hp_tend
        have ht0 : Filter.Tendsto (fun k => (hessMat3 (εseq (φ k)) (xseq (φ k))).det)
            Filter.atTop (nhds 0) :=
          tendsto_const_nhds.congr' (hdet3_ev.mono fun k hk => hk.symm)
        exact tendsto_nhds_unique ht ht0
      exact hcls.2.2.2 ⟨hxstar1, hxstar0⟩ hdet3_lim
  obtain ⟨δ₁, hδ₁, hreg'⟩ := hreg
  obtain ⟨δ₂, hδ₂, hmorse'⟩ := hmorse
  let ε : ℝ := min (1 / 4000) (min (δ₁ / 2) (δ₂ / 2))
  have hε_pos : 0 < ε := lt_min (by norm_num) (lt_min (half_pos hδ₁) (half_pos hδ₂))
  have hε_lt_2000 : ε < 1 / 2000 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_lt_1 : ε < δ₁ :=
    lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (half_lt_self hδ₁)
  have hε_lt_2 : ε < δ₂ :=
    lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (half_lt_self hδ₂)
  exact ⟨ε, hε_pos, hε_lt_2000, hreg' ε hε_pos hε_lt_1, hmorse' ε hε_pos hε_lt_2⟩


/-! ### Part 4: Boundary, Extremal Level-Set, and Loop Non-Contractibility Glue -/

lemma gEps_eq_modelMorse_of_normSq_eq_one (ε : ℝ) {x : Fin 4 → ℝ} (hx : normSq x = 1) :
    gEps ε x = modelMorse x := by
  have hrem : 1 - ((x 0) ^ 2 + (x 1) ^ 2) - (x 2) ^ 2 - (x 3) ^ 2 = 0 := by
    unfold normSq at hx; linarith
  unfold gEps GFun modelMorse
  rw [hx, hrem]
  ring

lemma abs_gEps_lt_half_of_normSq_lt_one {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2000)
    {x : Fin 4 → ℝ} (hx : normSq x < 1) :
    -(1 / 2 : ℝ) < gEps ε x ∧ gEps ε x < 1 / 2 := by
  have hx0_sq : (x 0) ^ 2 ≤ 1 := by
    unfold normSq at hx
    nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
  have hx0_lo : (-1 : ℝ) ≤ x 0 := by nlinarith
  have hx0_hi : x 0 ≤ 1 := by nlinarith
  have hH := HFun_bounds (s := (x 0) ^ 2 + (x 1) ^ 2) (v := (x 2) ^ 2) (sq_nonneg (x 3))
  have hHpert_lo :
      -(1 / 2 : ℝ) < HFun ((x 0) ^ 2 + (x 1) ^ 2) ((x 2) ^ 2) ((x 3) ^ 2) + ε * x 0 := by
    nlinarith
  have hHpert_hi : HFun ((x 0) ^ 2 + (x 1) ^ 2) ((x 2) ^ 2) ((x 3) ^ 2) + ε * x 0 < 1 / 2 := by
    nlinarith
  have hg_eq : gEps ε x = modelMorse x +
      (1 - normSq x) * (HFun ((x 0) ^ 2 + (x 1) ^ 2) ((x 2) ^ 2) ((x 3) ^ 2) + ε * x 0) := by
    unfold gEps GFun modelMorse normSq; ring
  have hm_lo : -(normSq x) / 2 ≤ modelMorse x := by
    unfold modelMorse normSq; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hm_hi : modelMorse x ≤ normSq x / 2 := by
    unfold modelMorse normSq; nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]
  have hrem_pos : 0 < 1 - normSq x := by linarith
  rw [hg_eq]
  constructor <;> nlinarith

lemma abs_modelMorse_lt_half_of_normSq_lt_one {x : Fin 4 → ℝ} (hx : normSq x < 1) :
    -(1 / 2 : ℝ) < modelMorse x ∧ modelMorse x < 1 / 2 := by
  unfold normSq at hx
  unfold modelMorse
  constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]

lemma levelSet_gEps_eq_of_half_le_abs {ε t : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2000)
    (ht : 1 / 2 ≤ |t|) :
    levelSet (gEps ε) t = levelSet modelMorse t := by
  ext x
  constructor
  · rintro ⟨hxB, hxt⟩
    have hx1 : normSq x = 1 := by
      refine le_antisymm hxB ?_
      by_contra hlt
      push Not at hlt
      have hb := abs_gEps_lt_half_of_normSq_lt_one hε0 hε1 hlt
      rw [hxt] at hb
      rcases le_abs.mp ht with hpos | hneg <;> linarith
    exact ⟨hxB, (gEps_eq_modelMorse_of_normSq_eq_one ε hx1).symm.trans hxt⟩
  · rintro ⟨hxB, hxt⟩
    have hx1 : normSq x = 1 := by
      refine le_antisymm hxB ?_
      by_contra hlt
      push Not at hlt
      have hb := abs_modelMorse_lt_half_of_normSq_lt_one hlt
      rw [hxt] at hb
      rcases le_abs.mp ht with hpos | hneg <;> linarith
    exact ⟨hxB, (gEps_eq_modelMorse_of_normSq_eq_one ε hx1).trans hxt⟩

lemma boundaryLevelSet_gEps_eq (ε t : ℝ) :
    boundaryLevelSet (gEps ε) t = boundaryLevelSet modelMorse t := by
  ext x
  constructor
  · rintro ⟨hxS, hxt⟩
    exact ⟨hxS, (gEps_eq_modelMorse_of_normSq_eq_one ε hxS).symm.trans hxt⟩
  · rintro ⟨hxS, hxt⟩
    exact ⟨hxS, (gEps_eq_modelMorse_of_normSq_eq_one ε hxS).trans hxt⟩

lemma abs_pert_lt {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2000)
    {x : Fin 4 → ℝ} (hx : x ∈ unitBall4) :
    -(1 / 2000 : ℝ) < ε * (1 - normSq x) * x 0 ∧ ε * (1 - normSq x) * x 0 < 1 / 2000 := by
  have hxB : normSq x ≤ 1 := hx
  have hnorm_nn : 0 ≤ normSq x := by unfold normSq; positivity
  have hrem_nn : 0 ≤ 1 - normSq x := by linarith
  have hrem_le : 1 - normSq x ≤ 1 := by linarith
  have hx0_sq : (x 0) ^ 2 ≤ 1 := by
    unfold normSq at hxB
    nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
  have hx0_lo : (-1 : ℝ) ≤ x 0 := by nlinarith
  have hx0_hi : x 0 ≤ 1 := by nlinarith
  have h1 : ε * (1 - normSq x) ≤ ε := by nlinarith
  have h2 : 0 ≤ ε * (1 - normSq x) := mul_nonneg hε0.le hrem_nn
  constructor <;> nlinarith

lemma mo391203_proof :
    ∃ g : (Fin 4 → ℝ) → ℝ,
      IsMorseOnBall g ∧
      levelSet g (1 / 2) = levelSet modelMorse (1 / 2) ∧
      levelSet g (-(1 / 2)) = levelSet modelMorse (-(1 / 2)) ∧
      levelSet g 1 = levelSet modelMorse 1 ∧
      levelSet g (-1) = levelSet modelMorse (-1) ∧
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, boundaryLevelSet g t = boundaryLevelSet modelMorse t) ∧
      IsRegularValueOnBall g 0 ∧
      ¬ IsContractibleIn (levelSet g 0) gamma1 ∧
      ¬ IsContractibleIn (levelSet g 0) gamma2 := by
  obtain ⟨ε, hε0, hε1, hreg, hmorse⟩ := exists_small_eps_regular_and_morse
  refine ⟨gEps ε, ⟨contDiff_gEps ε, hmorse⟩,
    levelSet_gEps_eq_of_half_le_abs hε0 hε1 (by norm_num),
    levelSet_gEps_eq_of_half_le_abs hε0 hε1 (by norm_num),
    levelSet_gEps_eq_of_half_le_abs hε0 hε1 (by norm_num),
    levelSet_gEps_eq_of_half_le_abs hε0 hε1 (by norm_num),
    fun t _ => boundaryLevelSet_gEps_eq ε t,
    hreg, ?_, ?_⟩
  · rintro ⟨H, hH_cont, hH_mem, hH_bot, hH_top, hH_side⟩
    refine gamma1_not_contractible ?_ H hH_cont hH_mem hH_bot hH_top hH_side
    intro x ⟨hxB, hxg0⟩
    by_contra hs_le
    push Not at hs_le
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hvu : (x 2) ^ 2 + (x 3) ^ 2 ≤ 1 := by
      have : normSq x ≤ 1 := hxB
      unfold normSq at this; rw [hx0, hx1] at this; linarith
    have hG := GFun_s_zero_neg (sq_nonneg (x 2)) (sq_nonneg (x 3)) hvu
    have hg : gEps ε x = GFun 0 ((x 2) ^ 2) ((x 3) ^ 2) := by
      unfold gEps; rw [hx0, hx1]; ring_nf
    linarith
  · rintro ⟨H, hH_cont, hH_mem, hH_bot, hH_top, hH_side⟩
    refine gamma2_not_contractible ?_ ?_ H hH_cont hH_mem hH_bot hH_top hH_side
    · intro x ⟨hxB, hxg0⟩ ⟨hx2, hs_eq⟩
      have hu1 : (x 3) ^ 2 ≤ 1 := by
        have : normSq x ≤ 1 := hxB
        unfold normSq at this
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
      have hG := GFun_L1_ge (sq_nonneg (x 3)) hu1
      have hp := (abs_pert_lt hε0 hε1 hxB).1
      have hg : gEps ε x =
          GFun (9 / 50 + 39 / 50 * (x 3) ^ 2) 0 ((x 3) ^ 2) + ε * (1 - normSq x) * x 0 := by
        unfold gEps; rw [hs_eq, hx2]; norm_num
      linarith
    · intro x ⟨hxB, hxg0⟩ ⟨hx3, hs_eq⟩
      have hG := GFun_L2_le (sq_nonneg (x 2))
      have hp := (abs_pert_lt hε0 hε1 hxB).2
      have hg : gEps ε x =
          GFun (9 / 25 - (x 2) ^ 2) ((x 2) ^ 2) 0 + ε * (1 - normSq x) * x 0 := by
        unfold gEps; rw [hs_eq, hx3]; norm_num
      linarith

end MO391203

theorem OMA.solution : type_of% @OMA.S_mo_391203.main :=
  MO391203.mo391203_proof
