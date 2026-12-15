import OMAStatements.S_mo_337132

/-!
# Proof of mo-337132

Credit: @Andyi955

We construct the Polish (complete separable) non-compact metric space
`Space = {pt} ⊔ ⨆_{k : ℕ} (ℤ → Fin (2 ^ ((k + 1) ^ 2)))` with an ultrametric on each two-sided
full shift component bounded by `1/2` and distance `1` between distinct components.
The left shift homeomorphism `shiftHomeo` (fixing `pt`) is 2-Lipschitz (with 2-Lipschitz inverse)
and expansive with expansivity constant `δ = 1/4`.

For each `k`, let `ν_k` be the uniform i.i.d. Bernoulli product measure on the `k`-th shift
component, and let `μ_k = (1 - 1/(k+1)) δ_{pt} + (1/(k+1)) ν_k`. Then each `μ_k` and `μ_0 = δ_{pt}`
are `shiftHomeo`-invariant Borel probability measures, `μ_k → μ_0` weakly, `h_{μ_0}(T) = 0`,
and evaluating the coordinate-0 partition on component `k` yields `h_{μ_k}(T) ≥ (k + 1) log 2 > 1`
for all `k ≥ 1`, contradicting upper semicontinuity at `μ_0`.
-/

namespace MO337132Proof

open MeasureTheory Filter Topology

/-- Alphabet size `2 ^ ((k + 1) ^ 2)` of the `k`-th full shift component. -/
private def alphaSize (k : ℕ) : ℕ := 2 ^ ((k + 1) ^ 2)

private lemma alphaSize_pos (k : ℕ) : 0 < alphaSize k :=
  Nat.pow_pos (by norm_num)

private lemma two_le_alphaSize (k : ℕ) : 2 ≤ alphaSize k := by
  unfold alphaSize
  have h1 : 1 ≤ (k + 1) ^ 2 := Nat.one_le_pow 2 (k + 1) (Nat.succ_pos k)
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ ((k + 1) ^ 2) := Nat.pow_le_pow_right (by norm_num) h1

/-- The underlying space: an isolated fixed point `pt` together with a countable disjoint union
of two-sided full shifts `ℤ → Fin (alphaSize k)`. -/
private inductive Space : Type
  | pt : Space
  | shift (k : ℕ) (x : ℤ → Fin (alphaSize k)) : Space

/-! ### Ultrametric on each shift component -/

private lemma exists_diff_nat {k : ℕ} {x y : ℤ → Fin (alphaSize k)} (h : x ≠ y) :
    ∃ r : ℕ, x (r : ℤ) ≠ y (r : ℤ) ∨ x (-(r : ℤ)) ≠ y (-(r : ℤ)) := by
  have ⟨n, hn⟩ := Function.ne_iff.mp h
  refine ⟨n.natAbs, ?_⟩
  rcases Int.natAbs_eq n with hpos | hneg
  · left
    rwa [← hpos]
  · right
    have : -(n.natAbs : ℤ) = n := by omega
    rwa [this]

private noncomputable def firstDiff {k : ℕ} {x y : ℤ → Fin (alphaSize k)} (h : x ≠ y) : ℕ := by
  classical
  exact Nat.find (exists_diff_nat h)

private lemma eq_of_natAbs_lt_firstDiff {k : ℕ} {x y : ℤ → Fin (alphaSize k)} (h : x ≠ y)
    {n : ℤ} (hn : n.natAbs < firstDiff h) : x n = y n := by
  classical
  have hmin := Nat.find_min (exists_diff_nat h) hn
  push Not at hmin
  rcases Int.natAbs_eq n with hpos | hneg
  · rw [hpos]
    exact hmin.1
  · have : n = -(n.natAbs : ℤ) := by omega
    rw [this]
    exact hmin.2

private lemma firstDiff_le_of_ne {k : ℕ} {x y : ℤ → Fin (alphaSize k)} (h : x ≠ y)
    {n : ℤ} (hn : x n ≠ y n) : firstDiff h ≤ n.natAbs := by
  classical
  apply Nat.find_min' (exists_diff_nat h)
  rcases Int.natAbs_eq n with hpos | hneg
  · left
    rwa [← hpos]
  · right
    have : -(n.natAbs : ℤ) = n := by omega
    rwa [this]

private lemma firstDiff_symm {k : ℕ} {x y : ℤ → Fin (alphaSize k)} (h : x ≠ y) :
    firstDiff h = firstDiff h.symm := by
  classical
  apply le_antisymm
  · apply Nat.find_min'
    rcases Nat.find_spec (exists_diff_nat h.symm) with h1 | h2
    · exact Or.inl h1.symm
    · exact Or.inr h2.symm
  · apply Nat.find_min'
    rcases Nat.find_spec (exists_diff_nat h) with h1 | h2
    · exact Or.inl h1.symm
    · exact Or.inr h2.symm

private noncomputable def shiftDist {k : ℕ} (x y : ℤ → Fin (alphaSize k)) : ℝ := by
  classical
  exact if h : x = y then 0 else (1 / 2 : ℝ) ^ (firstDiff h + 1)

private lemma shiftDist_self {k : ℕ} (x : ℤ → Fin (alphaSize k)) : shiftDist x x = 0 := by
  classical
  simp [shiftDist]

private lemma shiftDist_nonneg {k : ℕ} (x y : ℤ → Fin (alphaSize k)) : 0 ≤ shiftDist x y := by
  classical
  unfold shiftDist
  split_ifs
  · exact le_rfl
  · positivity

private lemma shiftDist_le_half {k : ℕ} (x y : ℤ → Fin (alphaSize k)) :
    shiftDist x y ≤ 1 / 2 := by
  classical
  unfold shiftDist
  split_ifs with h
  · norm_num
  · calc (1 / 2 : ℝ) ^ (firstDiff h + 1)
        ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_pos _)
      _ = 1 / 2 := pow_one _

private lemma shiftDist_comm {k : ℕ} (x y : ℤ → Fin (alphaSize k)) :
    shiftDist x y = shiftDist y x := by
  classical
  unfold shiftDist
  by_cases h : x = y
  · subst h
    simp
  · have h' : y ≠ x := Ne.symm h
    simp [h, h', firstDiff_symm h]

private lemma shiftDist_eq_zero {k : ℕ} {x y : ℤ → Fin (alphaSize k)}
    (h : shiftDist x y = 0) : x = y := by
  classical
  by_contra hne
  simp [shiftDist, hne] at h

private lemma shiftDist_triangle {k : ℕ} (x y z : ℤ → Fin (alphaSize k)) :
    shiftDist x z ≤ shiftDist x y + shiftDist y z := by
  classical
  by_cases hxz : x = z
  · subst hxz
    rw [shiftDist_self]
    exact add_nonneg (shiftDist_nonneg _ _) (shiftDist_nonneg _ _)
  by_cases hxy : x = y
  · subst hxy
    rw [shiftDist_self, zero_add]
  by_cases hyz : y = z
  · subst hyz
    rw [shiftDist_self, add_zero]
  have hmin : min (firstDiff hxy) (firstDiff hyz) ≤ firstDiff hxz := by
    by_contra hlt
    push Not at hlt
    have hlt1 : firstDiff hxz < firstDiff hxy := lt_of_lt_of_le hlt (min_le_left _ _)
    have hlt2 : firstDiff hxz < firstDiff hyz := lt_of_lt_of_le hlt (min_le_right _ _)
    have hspec := Nat.find_spec (exists_diff_nat hxz)
    rcases hspec with hpos | hneg
    · have h1 := eq_of_natAbs_lt_firstDiff hxy (n := (firstDiff hxz : ℤ)) (by simpa using hlt1)
      have h2 := eq_of_natAbs_lt_firstDiff hyz (n := (firstDiff hxz : ℤ)) (by simpa using hlt2)
      exact hpos (h1.trans h2)
    · have h1 := eq_of_natAbs_lt_firstDiff hxy (n := -(firstDiff hxz : ℤ)) (by simpa using hlt1)
      have h2 := eq_of_natAbs_lt_firstDiff hyz (n := -(firstDiff hxz : ℤ)) (by simpa using hlt2)
      exact hneg (h1.trans h2)
  have hpow : shiftDist x z ≤ max (shiftDist x y) (shiftDist y z) := by
    simp only [shiftDist, hxz, hxy, hyz, ↓reduceDIte]
    rcases le_total (firstDiff hxy) (firstDiff hyz) with hle | hle
    · rw [min_eq_left hle] at hmin
      exact le_trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_succ hmin))
        (le_max_left _ _)
    · rw [min_eq_right hle] at hmin
      exact le_trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_succ hmin))
        (le_max_right _ _)
  exact le_trans hpow (max_le
    (le_add_of_nonneg_right (shiftDist_nonneg y z))
    (le_add_of_nonneg_left (shiftDist_nonneg x y)))

private lemma shiftDist_le_of_eq_on {k : ℕ} {x y : ℤ → Fin (alphaSize k)} {r : ℕ}
    (h : ∀ n : ℤ, n.natAbs ≤ r → x n = y n) :
    shiftDist x y ≤ (1 / 2 : ℝ) ^ (r + 2) := by
  classical
  unfold shiftDist
  split_ifs with heq
  · positivity
  · have hge : r + 1 ≤ firstDiff heq := by
      by_contra hlt
      push Not at hlt
      have hle : firstDiff heq ≤ r := Nat.lt_succ_iff.mp hlt
      rcases Nat.find_spec (exists_diff_nat heq) with h1 | h2
      · exact h1 (h (firstDiff heq : ℤ) (by simpa using hle))
      · exact h2 (h (-(firstDiff heq : ℤ)) (by simpa using hle))
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_succ hge)

private lemma eq_of_shiftDist_lt {k : ℕ} {x y : ℤ → Fin (alphaSize k)} {n : ℤ}
    (h : shiftDist x y < (1 / 2 : ℝ) ^ (n.natAbs + 1)) : x n = y n := by
  classical
  by_contra hne
  have hxy : x ≠ y := fun heq => hne (congrFun heq n)
  have hle : firstDiff hxy ≤ n.natAbs := firstDiff_le_of_ne hxy hne
  have hge : (1 / 2 : ℝ) ^ (n.natAbs + 1) ≤ shiftDist x y := by
    simp only [shiftDist, hxy, ↓reduceDIte]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_succ hle)
  linarith

/-! ### Metric space structure on `Space` -/

private noncomputable def spaceDist : Space → Space → ℝ
  | .pt, .pt => 0
  | .shift k x, .shift k' y =>
      if h : k = k' then shiftDist x (h ▸ y) else 1
  | _, _ => 1

private lemma spaceDist_nonneg (a b : Space) : 0 ≤ spaceDist a b := by
  cases a <;> cases b <;> simp only [spaceDist]
  · exact le_rfl
  · norm_num
  · norm_num
  · split_ifs
    · exact shiftDist_nonneg _ _
    · norm_num

private lemma spaceDist_self (a : Space) : spaceDist a a = 0 := by
  cases a with
  | pt => rfl
  | shift k x => simp [spaceDist, shiftDist_self]

private lemma spaceDist_comm (a b : Space) : spaceDist a b = spaceDist b a := by
  cases a with
  | pt =>
    cases b <;> rfl
  | shift k x =>
    cases b with
    | pt => rfl
    | shift k' y =>
      by_cases h : k = k'
      · subst h
        simp [spaceDist, shiftDist_comm]
      · have h' : k' ≠ k := Ne.symm h
        simp [spaceDist, h, h']

private lemma spaceDist_triangle (a b c : Space) :
    spaceDist a c ≤ spaceDist a b + spaceDist b c := by
  cases a with
  | pt =>
    cases c with
    | pt =>
      rw [spaceDist_self]
      exact add_nonneg (spaceDist_nonneg _ _) (spaceDist_nonneg _ _)
    | shift kc z =>
      cases b with
      | pt => simp [spaceDist]
      | shift kb y =>
        have hnn := spaceDist_nonneg (Space.shift kb y) (Space.shift kc z)
        simp only [spaceDist] at hnn ⊢
        linarith
  | shift ka x =>
    cases c with
    | pt =>
      cases b with
      | pt => simp [spaceDist]
      | shift kb y =>
        have hnn := spaceDist_nonneg (Space.shift ka x) (Space.shift kb y)
        simp only [spaceDist] at hnn ⊢
        linarith
    | shift kc z =>
      cases b with
      | pt =>
        simp only [spaceDist]
        split_ifs
        · linarith [shiftDist_le_half x (by assumption ▸ z)]
        · norm_num
      | shift kb y =>
        by_cases hac : ka = kc
        · subst hac
          by_cases hab : ka = kb
          · subst hab
            simp only [spaceDist, ↓reduceDIte]
            exact shiftDist_triangle x y z
          · have hba : kb ≠ ka := Ne.symm hab
            simp only [spaceDist, ↓reduceDIte, hab, hba]
            linarith [shiftDist_le_half x z]
        · simp only [spaceDist, hac, ↓reduceDIte]
          by_cases hab : ka = kb
          · subst hab
            simp only [↓reduceDIte, hac]
            linarith [shiftDist_nonneg x y]
          · simp only [hab, ↓reduceDIte]
            split_ifs
            · linarith [shiftDist_nonneg y (by assumption ▸ z)]
            · norm_num

private lemma eq_of_spaceDist_eq_zero {a b : Space} (h : spaceDist a b = 0) : a = b := by
  cases a with
  | pt =>
    cases b with
    | pt => rfl
    | shift k y => simp [spaceDist] at h
  | shift k x =>
    cases b with
    | pt => simp [spaceDist] at h
    | shift k' y =>
      simp only [spaceDist] at h
      split_ifs at h with hk
      · subst hk
        congr 1
        exact shiftDist_eq_zero h
      · norm_num at h

private noncomputable instance instMetricSpaceSpace : MetricSpace Space where
  dist := spaceDist
  dist_self := spaceDist_self
  dist_comm := spaceDist_comm
  dist_triangle := spaceDist_triangle
  eq_of_dist_eq_zero := eq_of_spaceDist_eq_zero

private noncomputable instance instMeasurableSpaceSpace : MeasurableSpace Space := borel Space

private instance instBorelSpaceSpace : BorelSpace Space := ⟨rfl⟩

/-! ### Topological properties: continuity of embeddings, Polishness, non-compactness -/

private lemma continuous_shift_emb (k : ℕ) : Continuous (Space.shift k) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  let I : Finset ℤ := Finset.Icc (-(r : ℤ)) (r : ℤ)
  let U : Set (ℤ → Fin (alphaSize k)) := ⋂ n ∈ I, (fun y => y n) ⁻¹' {x n}
  have hU_open : IsOpen U :=
    isOpen_biInter_finset fun n _ => (isOpen_discrete {x n}).preimage (continuous_apply n)
  have hxU : x ∈ U := by
    simp [U]
  filter_upwards [hU_open.mem_nhds hxU] with y hy
  have heq : ∀ n : ℤ, n.natAbs ≤ r → y n = x n := by
    intro n hn
    have hnI : n ∈ I := by
      simp only [I, Finset.mem_Icc]
      omega
    have := Set.mem_iInter₂.mp hy n hnI
    simpa using this
  change spaceDist (Space.shift k y) (Space.shift k x) < ε
  simp only [spaceDist, ↓reduceDIte]
  calc shiftDist y x
      ≤ (1 / 2 : ℝ) ^ (r + 2) := shiftDist_le_of_eq_on heq
    _ ≤ (1 / 2 : ℝ) ^ r := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ < ε := hr

private def extractShift (k : ℕ) : Space → (ℤ → Fin (alphaSize k))
  | .shift k' x => if h : k' = k then h ▸ x else fun _ => ⟨0, alphaSize_pos k⟩
  | .pt => fun _ => ⟨0, alphaSize_pos k⟩

private lemma eq_shift_extract_of_dist_lt_one {k : ℕ} {x : ℤ → Fin (alphaSize k)} {a : Space}
    (h : dist a (Space.shift k x) < 1) : a = Space.shift k (extractShift k a) := by
  cases a with
  | pt =>
    change spaceDist Space.pt (Space.shift k x) < 1 at h
    simp [spaceDist] at h
  | shift k' y =>
    change spaceDist (Space.shift k' y) (Space.shift k x) < 1 at h
    simp only [spaceDist] at h
    by_cases hk : k' = k
    · subst hk
      simp [extractShift]
    · simp [hk] at h

private lemma completeSpace_space : CompleteSpace Space := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (1 / 2) (by norm_num)
  cases hNu : u N with
  | pt =>
    refine ⟨Space.pt, ?_⟩
    apply tendsto_atTop_of_eventually_const (i₀ := N)
    intro n hn
    have hlt : dist (u n) Space.pt < 1 / 2 := by
      rw [← hNu]
      exact hN n hn N le_rfl
    cases hun : u n with
    | pt => rfl
    | shift k y =>
      rw [hun] at hlt
      change spaceDist (Space.shift k y) Space.pt < 1 / 2 at hlt
      simp [spaceDist] at hlt
      norm_num at hlt
  | shift k x₀ =>
    have hcomp : ∀ n ≥ N, u n = Space.shift k (extractShift k (u n)) := by
      intro n hn
      apply eq_shift_extract_of_dist_lt_one (x := x₀)
      rw [← hNu]
      exact lt_trans (hN n hn N le_rfl) (by norm_num)
    have hcoord : ∀ j : ℤ, ∃ M : ℕ, N ≤ M ∧
        ∀ m ≥ M, ∀ n ≥ M, extractShift k (u m) j = extractShift k (u n) j := by
      intro j
      obtain ⟨M₀, hM₀⟩ := Metric.cauchySeq_iff.mp hu ((1 / 2 : ℝ) ^ (j.natAbs + 1)) (by positivity)
      refine ⟨max N M₀, le_max_left _ _, fun m hm n hn => ?_⟩
      have hdist : dist (u m) (u n) < (1 / 2 : ℝ) ^ (j.natAbs + 1) :=
        hM₀ m (le_trans (le_max_right _ _) hm) n (le_trans (le_max_right _ _) hn)
      rw [hcomp m (le_trans (le_max_left _ _) hm), hcomp n (le_trans (le_max_left _ _) hn)] at hdist
      change spaceDist (Space.shift k (extractShift k (u m)))
        (Space.shift k (extractShift k (u n))) < (1 / 2 : ℝ) ^ (j.natAbs + 1) at hdist
      simp only [spaceDist, ↓reduceDIte] at hdist
      exact eq_of_shiftDist_lt hdist
    choose M hNM hMeq using hcoord
    let x : ℤ → Fin (alphaSize k) := fun j => extractShift k (u (M j)) j
    refine ⟨Space.shift k x, ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    let I : Finset ℤ := Finset.Icc (-(r : ℤ)) (r : ℤ)
    refine ⟨max N (I.sup M), fun n hn => ?_⟩
    rw [hcomp n (le_trans (le_max_left _ _) hn)]
    change spaceDist (Space.shift k (extractShift k (u n))) (Space.shift k x) < ε
    simp only [spaceDist, ↓reduceDIte]
    have heq : ∀ j : ℤ, j.natAbs ≤ r → extractShift k (u n) j = x j := by
      intro j hj
      have hjI : j ∈ I := by
        simp only [I, Finset.mem_Icc]
        omega
      have hMj : M j ≤ n := le_trans (Finset.le_sup (f := M) hjI) (le_trans (le_max_right _ _) hn)
      exact hMeq j n hMj (M j) le_rfl
    calc shiftDist (extractShift k (u n)) x
        ≤ (1 / 2 : ℝ) ^ (r + 2) := shiftDist_le_of_eq_on heq
      _ ≤ (1 / 2 : ℝ) ^ r := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ < ε := hr

private lemma separableSpace_space : TopologicalSpace.SeparableSpace Space := by
  have hsep : ∀ k : ℕ, ∃ D : Set (ℤ → Fin (alphaSize k)), D.Countable ∧ Dense D :=
    fun k => TopologicalSpace.exists_countable_dense (ℤ → Fin (alphaSize k))
  choose D hD_count hD_dense using hsep
  refine ⟨⟨{Space.pt} ∪ ⋃ k : ℕ, Space.shift k '' D k, ?_, ?_⟩⟩
  · exact (Set.countable_singleton _).union (Set.countable_iUnion fun k => (hD_count k).image _)
  · intro a
    cases a with
    | pt =>
      exact subset_closure (Or.inl rfl)
    | shift k x =>
      have hx : x ∈ closure (D k) := hD_dense k x
      have h1 : Space.shift k x ∈ closure (Space.shift k '' D k) :=
        image_closure_subset_closure_image (continuous_shift_emb k) ⟨x, hx, rfl⟩
      exact closure_mono (Set.subset_union_of_subset_right (Set.subset_iUnion _ k) _) h1

private lemma not_compactSpace_space : ¬ CompactSpace Space := by
  intro hcomp
  let U : Option ℕ → Set Space
    | none => {Space.pt}
    | some k => Set.range (Space.shift k)
  have hU_open : ∀ i : Option ℕ, IsOpen (U i) := by
    intro i
    rw [Metric.isOpen_iff]
    cases i with
    | none =>
      intro a ha
      rw [Set.mem_singleton_iff] at ha
      subst ha
      refine ⟨1 / 2, by norm_num, fun b hb => ?_⟩
      cases b with
      | pt => rfl
      | shift k y =>
        change spaceDist (Space.shift k y) Space.pt < 1 / 2 at hb
        simp [spaceDist] at hb
        norm_num at hb
    | some k =>
      intro a ha
      rcases ha with ⟨x, rfl⟩
      refine ⟨1 / 2, by norm_num, fun b hb => ?_⟩
      exact ⟨extractShift k b, (eq_shift_extract_of_dist_lt_one (lt_trans hb (by norm_num))).symm⟩
  have hcov : (Set.univ : Set Space) ⊆ ⋃ i : Option ℕ, U i := by
    intro a _
    cases a with
    | pt => exact Set.mem_iUnion.mpr ⟨none, rfl⟩
    | shift k x => exact Set.mem_iUnion.mpr ⟨some k, ⟨x, rfl⟩⟩
  obtain ⟨t, ht⟩ := hcomp.isCompact_univ.elim_finite_subcover U hU_open hcov
  let K : ℕ := t.sup (fun i => i.getD 0) + 1
  have hmem : Space.shift K (fun _ => ⟨0, alphaSize_pos K⟩) ∈ ⋃ i ∈ t, U i := ht (Set.mem_univ _)
  simp only [Set.mem_iUnion] at hmem
  obtain ⟨i, hi, hUi⟩ := hmem
  cases i with
  | none =>
    simp [U] at hUi
  | some k =>
    simp only [U, Set.mem_range] at hUi
    obtain ⟨x, hx⟩ := hUi
    have hkK : k = K := by
      cases hx
      rfl
    have hle : k ≤ t.sup (fun i => i.getD 0) :=
      Finset.le_sup (f := fun i : Option ℕ => i.getD 0) hi
    omega

/-! ### The shift homeomorphism and its expansivity -/

private def shiftFun (k : ℕ) (x : ℤ → Fin (alphaSize k)) : ℤ → Fin (alphaSize k) :=
  fun n => x (n + 1)

private def shiftInvFun (k : ℕ) (x : ℤ → Fin (alphaSize k)) : ℤ → Fin (alphaSize k) :=
  fun n => x (n - 1)

private def TFun : Space → Space
  | .pt => .pt
  | .shift k x => .shift k (shiftFun k x)

private def TInvFun : Space → Space
  | .pt => .pt
  | .shift k x => .shift k (shiftInvFun k x)

private lemma shiftDist_shiftFun_le {k : ℕ} (x y : ℤ → Fin (alphaSize k)) :
    shiftDist (shiftFun k x) (shiftFun k y) ≤ 2 * shiftDist x y := by
  classical
  by_cases hxy : x = y
  · subst hxy
    simp [shiftDist_self]
  by_cases hT : shiftFun k x = shiftFun k y
  · rw [hT, shiftDist_self]
    linarith [shiftDist_nonneg x y]
  simp only [shiftDist, hT, hxy, ↓reduceDIte]
  have hle : firstDiff hxy ≤ firstDiff hT + 1 := by
    rcases Nat.find_spec (exists_diff_nat hT) with h1 | h2
    · have h1' : x ((firstDiff hT : ℤ) + 1) ≠ y ((firstDiff hT : ℤ) + 1) := h1
      have hfd := firstDiff_le_of_ne hxy h1'
      have habs : ((firstDiff hT : ℤ) + 1).natAbs = firstDiff hT + 1 := by omega
      omega
    · have h2' : x (-(firstDiff hT : ℤ) + 1) ≠ y (-(firstDiff hT : ℤ) + 1) := h2
      have hfd := firstDiff_le_of_ne hxy h2'
      have habs : (-(firstDiff hT : ℤ) + 1).natAbs ≤ firstDiff hT + 1 := by omega
      omega
  calc (1 / 2 : ℝ) ^ (firstDiff hT + 1)
      = 2 * (1 / 2 : ℝ) ^ (firstDiff hT + 2) := by ring
    _ ≤ 2 * (1 / 2 : ℝ) ^ (firstDiff hxy + 1) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

private lemma shiftDist_shiftInvFun_le {k : ℕ} (x y : ℤ → Fin (alphaSize k)) :
    shiftDist (shiftInvFun k x) (shiftInvFun k y) ≤ 2 * shiftDist x y := by
  classical
  by_cases hxy : x = y
  · subst hxy
    simp [shiftDist_self]
  by_cases hT : shiftInvFun k x = shiftInvFun k y
  · rw [hT, shiftDist_self]
    linarith [shiftDist_nonneg x y]
  simp only [shiftDist, hT, hxy, ↓reduceDIte]
  have hle : firstDiff hxy ≤ firstDiff hT + 1 := by
    rcases Nat.find_spec (exists_diff_nat hT) with h1 | h2
    · have h1' : x ((firstDiff hT : ℤ) - 1) ≠ y ((firstDiff hT : ℤ) - 1) := h1
      have hfd := firstDiff_le_of_ne hxy h1'
      have habs : ((firstDiff hT : ℤ) - 1).natAbs ≤ firstDiff hT + 1 := by omega
      omega
    · have h2' : x (-(firstDiff hT : ℤ) - 1) ≠ y (-(firstDiff hT : ℤ) - 1) := h2
      have hfd := firstDiff_le_of_ne hxy h2'
      have habs : (-(firstDiff hT : ℤ) - 1).natAbs = firstDiff hT + 1 := by omega
      omega
  calc (1 / 2 : ℝ) ^ (firstDiff hT + 1)
      = 2 * (1 / 2 : ℝ) ^ (firstDiff hT + 2) := by ring
    _ ≤ 2 * (1 / 2 : ℝ) ^ (firstDiff hxy + 1) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

private lemma dist_TFun_le (a b : Space) : dist (TFun a) (TFun b) ≤ 2 * dist a b := by
  cases a with
  | pt =>
    cases b with
    | pt => simp [TFun]
    | shift k y =>
      change spaceDist Space.pt (Space.shift k (shiftFun k y)) ≤ 2 * spaceDist Space.pt (Space.shift k y)
      simp [spaceDist]
  | shift k x =>
    cases b with
    | pt =>
      change spaceDist (Space.shift k (shiftFun k x)) Space.pt ≤ 2 * spaceDist (Space.shift k x) Space.pt
      simp [spaceDist]
    | shift k' y =>
      change spaceDist (Space.shift k (shiftFun k x)) (Space.shift k' (shiftFun k' y)) ≤
        2 * spaceDist (Space.shift k x) (Space.shift k' y)
      by_cases hk : k = k'
      · subst hk
        simp only [spaceDist, ↓reduceDIte]
        exact shiftDist_shiftFun_le x y
      · simp [spaceDist, hk]

private lemma dist_TInvFun_le (a b : Space) : dist (TInvFun a) (TInvFun b) ≤ 2 * dist a b := by
  cases a with
  | pt =>
    cases b with
    | pt => simp [TInvFun]
    | shift k y =>
      change spaceDist Space.pt (Space.shift k (shiftInvFun k y)) ≤
        2 * spaceDist Space.pt (Space.shift k y)
      simp [spaceDist]
  | shift k x =>
    cases b with
    | pt =>
      change spaceDist (Space.shift k (shiftInvFun k x)) Space.pt ≤
        2 * spaceDist (Space.shift k x) Space.pt
      simp [spaceDist]
    | shift k' y =>
      change spaceDist (Space.shift k (shiftInvFun k x)) (Space.shift k' (shiftInvFun k' y)) ≤
        2 * spaceDist (Space.shift k x) (Space.shift k' y)
      by_cases hk : k = k'
      · subst hk
        simp only [spaceDist, ↓reduceDIte]
        exact shiftDist_shiftInvFun_le x y
      · simp [spaceDist, hk]

private noncomputable def shiftHomeo : Space ≃ₜ Space where
  toFun := TFun
  invFun := TInvFun
  left_inv a := by
    cases a with
    | pt => rfl
    | shift k x =>
      simp only [TFun, TInvFun]
      congr 1
      funext n
      simp [shiftFun, shiftInvFun]
  right_inv a := by
    cases a with
    | pt => rfl
    | shift k x =>
      simp only [TFun, TInvFun]
      congr 1
      funext n
      simp [shiftFun, shiftInvFun]
  continuous_toFun :=
    (LipschitzWith.of_dist_le_mul (K := 2) dist_TFun_le).continuous
  continuous_invFun :=
    (LipschitzWith.of_dist_le_mul (K := 2) dist_TInvFun_le).continuous

private lemma shiftHomeo_zpow_pt (m : ℤ) : (shiftHomeo ^ m) Space.pt = Space.pt := by
  induction m using Int.induction_on with
  | zero => rfl
  | succ i ih =>
    rw [zpow_add, zpow_one, Homeomorph.mul_apply]
    have : shiftHomeo Space.pt = Space.pt := rfl
    rw [this, ih]
  | pred i ih =>
    rw [zpow_sub, zpow_one, Homeomorph.mul_apply, Homeomorph.inv_apply]
    have : shiftHomeo.symm Space.pt = Space.pt := rfl
    rw [this, ih]

private lemma shiftHomeo_zpow_shift (m : ℤ) (k : ℕ) (x : ℤ → Fin (alphaSize k)) :
    (shiftHomeo ^ m) (Space.shift k x) = Space.shift k (fun n => x (n + m)) := by
  induction m using Int.induction_on generalizing x with
  | zero =>
    simp
  | succ i ih =>
    rw [zpow_add, zpow_one, Homeomorph.mul_apply]
    change (shiftHomeo ^ (i : ℤ)) (Space.shift k (shiftFun k x)) = _
    rw [ih (shiftFun k x)]
    congr 1
    funext n
    simp only [shiftFun]
    congr 1
    ring
  | pred i ih =>
    rw [zpow_sub, zpow_one, Homeomorph.mul_apply, Homeomorph.inv_apply]
    change (shiftHomeo ^ (-(i : ℤ))) (Space.shift k (shiftInvFun k x)) = _
    rw [ih (shiftInvFun k x)]
    congr 1
    funext n
    simp only [shiftInvFun]
    congr 1
    ring

private lemma shiftHomeo_iterate_pt (n : ℕ) : (shiftHomeo^[n]) Space.pt = Space.pt := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    rfl

private lemma shiftHomeo_iterate_shift (n : ℕ) (k : ℕ) (x : ℤ → Fin (alphaSize k)) :
    (shiftHomeo^[n]) (Space.shift k x) = Space.shift k (fun i => x (i + (n : ℤ))) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    change Space.shift k (fun i => x ((i + 1) + (n : ℤ))) = Space.shift k (fun i => x (i + ((n + 1 : ℕ) : ℤ)))
    congr 1
    ext i
    push_cast
    ring_nf

private lemma isExpansive_shiftHomeo : OMA.S_mo_337132.IsExpansive shiftHomeo := by
  refine ⟨1 / 4, by norm_num, fun a b h => ?_⟩
  have h0 := h 0
  rw [zpow_zero, Homeomorph.one_apply, Homeomorph.one_apply] at h0
  cases a with
  | pt =>
    cases b with
    | pt => rfl
    | shift k y =>
      change spaceDist Space.pt (Space.shift k y) ≤ 1 / 4 at h0
      simp [spaceDist] at h0
      norm_num at h0
  | shift k x =>
    cases b with
    | pt =>
      change spaceDist (Space.shift k x) Space.pt ≤ 1 / 4 at h0
      simp [spaceDist] at h0
      norm_num at h0
    | shift k' y =>
      change spaceDist (Space.shift k x) (Space.shift k' y) ≤ 1 / 4 at h0
      by_cases hk : k = k'
      · subst hk
        congr 1
        funext n
        have hn := h n
        rw [shiftHomeo_zpow_shift, shiftHomeo_zpow_shift] at hn
        change spaceDist (Space.shift k (fun i => x (i + n)))
          (Space.shift k (fun i => y (i + n))) ≤ 1 / 4 at hn
        simp only [spaceDist, ↓reduceDIte] at hn
        have hlt : shiftDist (fun i => x (i + n)) (fun i => y (i + n)) < (1 / 2 : ℝ) ^ ((0 : ℤ).natAbs + 1) := by
          norm_num
          linarith
        simpa using eq_of_shiftDist_lt (n := 0) hlt
      · simp [spaceDist, hk] at h0
        norm_num at h0

/-! ### Invariant Borel probability measures -/

private noncomputable def uniformFin (k : ℕ) : Measure (Fin (alphaSize k)) :=
  ((alphaSize k : ENNReal)⁻¹) • Measure.count

private instance instIsProbabilityMeasureUniformFin (k : ℕ) :
    IsProbabilityMeasure (uniformFin k) := by
  constructor
  simp only [uniformFin, Measure.smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin]
  have hne : (alphaSize k : ENNReal) ≠ 0 := by
    exact_mod_cast (alphaSize_pos k).ne'
  exact ENNReal.inv_mul_cancel hne (ENNReal.natCast_ne_top _)

private lemma uniformFin_singleton (k : ℕ) (i : Fin (alphaSize k)) :
    uniformFin k {i} = (alphaSize k : ENNReal)⁻¹ := by
  simp [uniformFin]

private noncomputable def bernoulli (k : ℕ) : Measure (ℤ → Fin (alphaSize k)) :=
  Measure.infinitePi (fun _ : ℤ => uniformFin k)

private instance instIsProbabilityMeasureBernoulli (k : ℕ) :
    IsProbabilityMeasure (bernoulli k) := by
  unfold bernoulli
  infer_instance

private lemma measurePreserving_shiftFun (k : ℕ) :
    MeasurePreserving (shiftFun k) (bernoulli k) (bernoulli k) := by
  have hEq : shiftFun k = MeasurableEquiv.piCongrLeft (fun _ : ℤ => Fin (alphaSize k)) (Equiv.subRight (1 : ℤ)) := by
    funext x i
    simp [shiftFun, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
  refine ⟨?_, ?_⟩
  · rw [hEq]
    exact (MeasurableEquiv.piCongrLeft _ _).measurable
  · rw [hEq]
    unfold bernoulli
    simpa using Measure.infinitePi_map_piCongrLeft (μ := fun _ : ℤ => uniformFin k) (Equiv.subRight (1 : ℤ))

private noncomputable def nuMeasure (k : ℕ) : Measure Space :=
  Measure.map (Space.shift k) (bernoulli k)

private instance instIsProbabilityMeasureNuMeasure (k : ℕ) :
    IsProbabilityMeasure (nuMeasure k) :=
  Measure.isProbabilityMeasure_map (continuous_shift_emb k).measurable.aemeasurable

private lemma measurePreserving_nuMeasure (k : ℕ) :
    MeasurePreserving shiftHomeo (nuMeasure k) (nuMeasure k) := by
  refine ⟨shiftHomeo.continuous.measurable, ?_⟩
  unfold nuMeasure
  rw [Measure.map_map shiftHomeo.continuous.measurable (continuous_shift_emb k).measurable]
  have hcomp : (shiftHomeo : Space → Space) ∘ Space.shift k = Space.shift k ∘ shiftFun k := rfl
  rw [hcomp, ← Measure.map_map (continuous_shift_emb k).measurable (measurePreserving_shiftFun k).measurable,
    (measurePreserving_shiftFun k).map_eq]

private noncomputable def weight (k : ℕ) : ENNReal := ((k + 1 : ℕ) : ENNReal)⁻¹

private lemma weight_le_one (k : ℕ) : weight k ≤ 1 := by
  unfold weight
  exact ENNReal.inv_le_one.mpr (by exact_mod_cast Nat.succ_pos k)

private noncomputable def muMeasure (k : ℕ) : Measure Space :=
  (1 - weight k) • Measure.dirac Space.pt + weight k • nuMeasure k

private instance instIsProbabilityMeasureMuMeasure (k : ℕ) :
    IsProbabilityMeasure (muMeasure k) := by
  constructor
  simp only [muMeasure, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact tsub_add_cancel_of_le (weight_le_one k)

private lemma measurePreserving_dirac_pt :
    MeasurePreserving shiftHomeo (Measure.dirac Space.pt) (Measure.dirac Space.pt) := by
  refine ⟨shiftHomeo.continuous.measurable, ?_⟩
  rw [Measure.map_dirac' shiftHomeo.continuous.measurable]
  rfl

private lemma measurePreserving_muMeasure (k : ℕ) :
    MeasurePreserving shiftHomeo (muMeasure k) (muMeasure k) := by
  refine ⟨shiftHomeo.continuous.measurable, ?_⟩
  unfold muMeasure
  rw [Measure.map_add _ _ shiftHomeo.continuous.measurable, Measure.map_smul, Measure.map_smul,
    measurePreserving_dirac_pt.map_eq, (measurePreserving_nuMeasure k).map_eq]

private noncomputable def mu0 : ProbabilityMeasure Space :=
  ⟨Measure.dirac Space.pt, inferInstance⟩

private noncomputable def muProb (k : ℕ) : ProbabilityMeasure Space :=
  ⟨muMeasure k, inferInstance⟩

/-! ### Weak convergence `muProb k → mu0` -/

private lemma tendsto_weight_zero : Tendsto weight atTop (𝓝 0) := by
  have hreal : Tendsto (fun k : ℕ => ((k + 1 : ℝ))⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_inv_atTop_zero.comp h1
  have hof : Tendsto (fun k : ℕ => ENNReal.ofReal (((k + 1 : ℝ))⁻¹)) atTop (𝓝 (ENNReal.ofReal 0)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  rw [ENNReal.ofReal_zero] at hof
  refine hof.congr fun k => ?_
  unfold weight
  rw [ENNReal.ofReal_inv_of_pos (by positivity)]
  congr 1
  rw [ENNReal.ofReal_add (Nat.cast_nonneg k) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  simp

private lemma tendsto_muProb : Tendsto muProb atTop (𝓝 mu0) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto]
  intro f
  have hbdd : ∃ C : ENNReal, C ≠ ⊤ ∧ ∀ x : Space, (f x : ENNReal) ≤ C := by
    obtain ⟨M, hM⟩ := f.map_bounded'
    refine ⟨ENNReal.ofReal ((f Space.pt : ℝ) + M), ENNReal.ofReal_ne_top, fun x => ?_⟩
    have hdist : dist (f x) (f Space.pt) ≤ M := hM x Space.pt
    have hle : (f x : ℝ) ≤ (f Space.pt : ℝ) + M := by
      have h1 : |(f x : ℝ) - (f Space.pt : ℝ)| ≤ M := by
        simpa [NNReal.dist_eq] using hdist
      linarith [(abs_le.mp h1).2]
    calc (f x : ENNReal) = ENNReal.ofReal (f x : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
      _ ≤ ENNReal.ofReal ((f Space.pt : ℝ) + M) := ENNReal.ofReal_le_ofReal hle
  obtain ⟨C, hCtop, hC⟩ := hbdd
  have hfmeas : Measurable (fun a : Space => (f a : ENNReal)) :=
    (ENNReal.continuous_coe.comp f.continuous).measurable
  have heq : ∀ k : ℕ, ∫⁻ x, (f x : ENNReal) ∂(muProb k : Measure Space) =
      (1 - weight k) * (f Space.pt : ENNReal) +
        weight k * ∫⁻ x, (f x : ENNReal) ∂(nuMeasure k) := by
    intro k
    change ∫⁻ x, (f x : ENNReal) ∂(muMeasure k) = _
    unfold muMeasure
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      smul_eq_mul, smul_eq_mul, lintegral_dirac' Space.pt hfmeas]
  have h1 : Tendsto (fun k : ℕ => (1 - weight k) * (f Space.pt : ENNReal)) atTop
      (𝓝 ((1 - 0) * (f Space.pt : ENNReal))) := by
    have hsub : Tendsto (fun k : ℕ => (1 : ENNReal) - weight k) atTop (𝓝 ((1 : ENNReal) - 0)) :=
      ENNReal.Tendsto.sub tendsto_const_nhds tendsto_weight_zero (Or.inl ENNReal.one_ne_top)
    exact ENNReal.Tendsto.mul_const hsub (Or.inr ENNReal.coe_ne_top)
  have h2 : Tendsto (fun k : ℕ => weight k * ∫⁻ x, (f x : ENNReal) ∂(nuMeasure k)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun k : ℕ => weight k * C) atTop (𝓝 0) by
        simpa using ENNReal.Tendsto.mul_const tendsto_weight_zero (Or.inr hCtop))
    · intro k
      exact zero_le
    · intro k
      exact mul_le_mul' le_rfl (calc ∫⁻ x, (f x : ENNReal) ∂(nuMeasure k)
          ≤ ∫⁻ _, C ∂(nuMeasure k) := lintegral_mono hC
        _ = C := by simp)
  have hsum : Tendsto (fun k : ℕ => (1 - weight k) * (f Space.pt : ENNReal) +
      weight k * ∫⁻ x, (f x : ENNReal) ∂(nuMeasure k)) atTop (𝓝 (f Space.pt : ENNReal)) := by
    simpa using h1.add h2
  have hdirac : ∫⁻ x, (f x : ENNReal) ∂(mu0 : Measure Space) = (f Space.pt : ENNReal) :=
    lintegral_dirac' Space.pt hfmeas
  rw [hdirac]
  exact hsum.congr fun k => (heq k).symm

/-! ### Entropy of `mu0` is zero -/

private lemma ksEntropy_mu0 :
    OMA.S_mo_337132.ksEntropy shiftHomeo (mu0 : Measure Space) = 0 := by
  unfold OMA.S_mo_337132.ksEntropy
  rw [← bot_eq_zero, iSup_eq_bot]
  intro m
  rw [iSup_eq_bot]
  intro P
  rw [iSup_eq_bot]
  intro hP
  rw [bot_eq_zero]
  unfold OMA.S_mo_337132.partitionEntropyRate
  have hzero : ∀ n : ℕ,
      OMA.S_mo_337132.partitionEntropy (mu0 : Measure Space)
        (OMA.S_mo_337132.joinPartition shiftHomeo P n) = 0 := by
    intro n
    unfold OMA.S_mo_337132.partitionEntropy
    apply Finset.sum_eq_zero
    intro w _
    have hjoin : Measurable (OMA.S_mo_337132.joinPartition shiftHomeo P n) :=
      measurable_pi_lambda _ fun j => hP.comp (shiftHomeo.continuous.measurable.iterate j.val)
    have hset_meas : MeasurableSet (OMA.S_mo_337132.joinPartition shiftHomeo P n ⁻¹' {w}) :=
      hjoin (measurableSet_singleton w)
    by_cases hw : w = fun _ : Fin n => P Space.pt
    · have hmem : Space.pt ∈ OMA.S_mo_337132.joinPartition shiftHomeo P n ⁻¹' {w} := by
        rw [Set.mem_preimage, Set.mem_singleton_iff, hw]
        funext j
        exact congrArg P (shiftHomeo_iterate_pt j.val)
      have hmeas : (mu0 : Measure Space).real (OMA.S_mo_337132.joinPartition shiftHomeo P n ⁻¹' {w}) = 1 := by
        change (Measure.dirac Space.pt (OMA.S_mo_337132.joinPartition shiftHomeo P n ⁻¹' {w})).toReal = 1
        rw [Measure.dirac_apply' _ hset_meas, Set.indicator_of_mem hmem]
        simp
      rw [hmeas]
      simp [Real.negMulLog]
    · have hnmem : Space.pt ∉ OMA.S_mo_337132.joinPartition shiftHomeo P n ⁻¹' {w} := by
        intro hmem
        apply hw
        funext j
        have := congrFun hmem j
        simpa [OMA.S_mo_337132.joinPartition, shiftHomeo_iterate_pt] using this.symm
      have hmeas : (mu0 : Measure Space) (OMA.S_mo_337132.joinPartition shiftHomeo P n ⁻¹' {w}) = 0 := by
        change Measure.dirac Space.pt _ = 0
        rw [Measure.dirac_apply' _ hset_meas, Set.indicator_of_notMem hnmem]
      simp [Measure.real, hmeas, Real.negMulLog]
  simp [hzero]

/-! ### Lower bound on entropy of `muProb k` -/

private def coordPartition (k : ℕ) : Space → Fin (alphaSize k + 1)
  | .pt => 0
  | .shift k' x => if h : k' = k then (h ▸ x 0).succ else 0

private lemma measurable_coordPartition (k : ℕ) : Measurable (coordPartition k) := by
  apply Continuous.measurable
  rw [continuous_discrete_rng]
  intro i
  rw [Metric.isOpen_iff]
  intro a ha
  refine ⟨1 / 2, by norm_num, fun b hb => ?_⟩
  change coordPartition k b = i
  have ha' : coordPartition k a = i := ha
  rw [← ha']
  cases a with
  | pt =>
    cases b with
    | pt => rfl
    | shift kb y =>
      change spaceDist (Space.shift kb y) Space.pt < 1 / 2 at hb
      simp [spaceDist] at hb
      norm_num at hb
  | shift ka x =>
    cases b with
    | pt =>
      change spaceDist Space.pt (Space.shift ka x) < 1 / 2 at hb
      simp [spaceDist] at hb
      norm_num at hb
    | shift kb y =>
      change spaceDist (Space.shift kb y) (Space.shift ka x) < 1 / 2 at hb
      by_cases hba : kb = ka
      · subst hba
        simp only [spaceDist, ↓reduceDIte] at hb
        have h0 : y 0 = x 0 := eq_of_shiftDist_lt (n := 0) (by simpa using hb)
        simp only [coordPartition]
        split_ifs with hka
        · subst hka
          simp [h0]
        · rfl
      · simp [spaceDist, hba] at hb
        norm_num at hb

private lemma ksEntropy_muProb_ge (k : ℕ) :
    ENNReal.ofReal ((k + 1 : ℝ) * Real.log 2) ≤
      OMA.S_mo_337132.ksEntropy shiftHomeo (muProb k : Measure Space) := by
  let P := coordPartition k
  have hP : Measurable P := measurable_coordPartition k
  refine le_trans ?_ (le_iSup_of_le (alphaSize k + 1)
    (le_iSup_of_le P (le_iSup_of_le hP le_rfl)))
  unfold OMA.S_mo_337132.partitionEntropyRate
  have hterm : ∀ n : ℕ, 1 ≤ n →
      ENNReal.ofReal ((k + 1 : ℝ) * Real.log 2) ≤
        ENNReal.ofReal (OMA.S_mo_337132.partitionEntropy (muProb k : Measure Space)
          (OMA.S_mo_337132.joinPartition shiftHomeo P n) / (n : ℝ)) := by
    intro n hn
    apply ENNReal.ofReal_le_ofReal
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [le_div_iff₀ hn_pos]
    unfold OMA.S_mo_337132.partitionEntropy
    let emb : (Fin n → Fin (alphaSize k)) → (Fin n → Fin (alphaSize k + 1)) :=
      fun v j => (v j).succ
    have hemb_inj : Function.Injective emb := by
      intro v₁ v₂ hv
      funext j
      exact Fin.succ_injective _ (congrFun hv j)
    have hsum_ge :
        ∑ v : Fin n → Fin (alphaSize k),
          Real.negMulLog ((muProb k : Measure Space).real
            (OMA.S_mo_337132.joinPartition shiftHomeo P n ⁻¹' {emb v})) ≤
        ∑ w : Fin n → Fin (alphaSize k + 1),
          Real.negMulLog ((muProb k : Measure Space).real
            (OMA.S_mo_337132.joinPartition shiftHomeo P n ⁻¹' {w})) := by
      rw [← Finset.sum_image (f := fun w => Real.negMulLog ((muProb k : Measure Space).real
        (OMA.S_mo_337132.joinPartition shiftHomeo P n ⁻¹' {w})))
        (fun a _ b _ h => hemb_inj h)]
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro w _ _
      have hle1 : (muProb k : Measure Space).real
          (OMA.S_mo_337132.joinPartition shiftHomeo P n ⁻¹' {w}) ≤ 1 := by
        rw [Measure.real]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
      exact Real.negMulLog_nonneg measureReal_nonneg hle1
    have hval : ∀ v : Fin n → Fin (alphaSize k),
        (muProb k : Measure Space).real
          (OMA.S_mo_337132.joinPartition shiftHomeo P n ⁻¹' {emb v}) =
        (((k + 1 : ℝ) * (alphaSize k : ℝ) ^ n))⁻¹ := by
      intro v
      let A : Set Space := OMA.S_mo_337132.joinPartition shiftHomeo P n ⁻¹' {emb v}
      have hA_meas : MeasurableSet A := by
        have hjoin : Measurable (OMA.S_mo_337132.joinPartition shiftHomeo P n) :=
          measurable_pi_lambda _ fun j => hP.comp (shiftHomeo.continuous.measurable.iterate j.val)
        exact hjoin (measurableSet_singleton (emb v))
      have hpt : Space.pt ∉ A := by
        intro hmem
        have h0 := congrFun hmem ⟨0, hn⟩
        simp only [OMA.S_mo_337132.joinPartition, shiftHomeo_iterate_pt, P, coordPartition, emb] at h0
        exact Fin.succ_ne_zero _ h0.symm
      have hpre : Space.shift k ⁻¹' A =
          Set.pi ((Finset.univ.image (fun j : Fin n => (j.val : ℤ)) : Finset ℤ) : Set ℤ)
            (fun i => if hi : 0 ≤ i ∧ i < n then {v ⟨i.toNat, by omega⟩} else Set.univ) := by
        ext x
        simp only [Set.mem_preimage, A, Set.mem_singleton_iff,
          Set.mem_pi, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro hx i ⟨j, rfl⟩
          have hj := congrFun hx j
          simp only [OMA.S_mo_337132.joinPartition, shiftHomeo_iterate_shift, zero_add, P,
            coordPartition, ↓reduceDIte, emb] at hj
          have hcond : 0 ≤ (j.val : ℤ) ∧ (j.val : ℤ) < n := ⟨Int.natCast_nonneg _, by exact_mod_cast j.isLt⟩
          simp only [hcond, and_self, ↓reduceDIte, Set.mem_singleton_iff]
          have hfin : (⟨(j.val : ℤ).toNat, by omega⟩ : Fin n) = j := by
            ext
            simp
          rw [hfin]
          exact Fin.succ_injective _ hj
        · intro hx
          funext j
          have hcond : 0 ≤ (j.val : ℤ) ∧ (j.val : ℤ) < n := ⟨Int.natCast_nonneg _, by exact_mod_cast j.isLt⟩
          have hj := hx (j.val : ℤ) ⟨j, rfl⟩
          simp only [hcond, and_self, ↓reduceDIte, Set.mem_singleton_iff] at hj
          have hfin : (⟨(j.val : ℤ).toNat, by omega⟩ : Fin n) = j := by
            ext
            simp
          rw [hfin] at hj
          simp only [OMA.S_mo_337132.joinPartition, shiftHomeo_iterate_shift, zero_add, P,
            coordPartition, ↓reduceDIte, emb, hj]
      have hnu : nuMeasure k A = ((alphaSize k : ENNReal)⁻¹) ^ n := by
        unfold nuMeasure
        rw [Measure.map_apply (continuous_shift_emb k).measurable hA_meas, hpre]
        unfold bernoulli
        rw [Measure.infinitePi_pi]
        · have hcard : (Finset.univ.image (fun j : Fin n => (j.val : ℤ))).card = n := by
            rw [Finset.card_image_of_injective]
            · simp
            · intro a b hab
              exact Fin.ext (Int.ofNat.inj hab)
          have hprod : ∏ i ∈ Finset.univ.image (fun j : Fin n => (j.val : ℤ)),
              uniformFin k (if hi : 0 ≤ i ∧ i < n then {v ⟨i.toNat, by omega⟩} else Set.univ) =
              ∏ _i ∈ Finset.univ.image (fun j : Fin n => (j.val : ℤ)), (alphaSize k : ENNReal)⁻¹ := by
            apply Finset.prod_congr rfl
            intro i hi
            rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
            have hcond : 0 ≤ (j.val : ℤ) ∧ (j.val : ℤ) < n := ⟨Int.natCast_nonneg _, by exact_mod_cast j.isLt⟩
            simp [hcond, uniformFin_singleton]
          rw [hprod, Finset.prod_const, hcard]
        · intro i _
          split_ifs <;> simp
      have hmu : (muProb k : Measure Space) A = weight k * ((alphaSize k : ENNReal)⁻¹) ^ n := by
        change muMeasure k A = _
        unfold muMeasure
        rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
          Measure.dirac_apply' _ hA_meas, Set.indicator_of_notMem hpt, mul_zero, zero_add, hnu]
      rw [Measure.real, hmu, ENNReal.toReal_mul, ENNReal.toReal_pow]
      unfold weight
      rw [ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
      push_cast
      rw [mul_inv, inv_pow]
    have hcard_fn : (Fintype.card (Fin n → Fin (alphaSize k)) : ℝ) = (alphaSize k : ℝ) ^ n := by
      simp
    have hcalc :
        ∑ v : Fin n → Fin (alphaSize k),
          Real.negMulLog ((muProb k : Measure Space).real
            (OMA.S_mo_337132.joinPartition shiftHomeo P n ⁻¹' {emb v})) =
        (Real.log (k + 1 : ℝ) + (n : ℝ) * Real.log (alphaSize k : ℝ)) / (k + 1 : ℝ) := by
      simp_rw [hval, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_fn]
      have hk1 : (0 : ℝ) < (k + 1 : ℝ) := by positivity
      have ha_pos : (0 : ℝ) < (alphaSize k : ℝ) := by exact_mod_cast alphaSize_pos k
      have hpow_pos : (0 : ℝ) < (alphaSize k : ℝ) ^ n := pow_pos ha_pos n
      rw [Real.negMulLog, Real.log_inv, Real.log_mul hk1.ne' hpow_pos.ne', Real.log_pow]
      field_simp
    have hlog_alpha : Real.log (alphaSize k : ℝ) = ((k + 1 : ℝ) ^ 2) * Real.log 2 := by
      unfold alphaSize
      rw [Nat.cast_pow, Real.log_pow]
      push_cast
      ring
    have hlog_k1 : 0 ≤ Real.log (k + 1 : ℝ) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])
    calc (k + 1 : ℝ) * Real.log 2 * (n : ℝ)
        = (n : ℝ) * Real.log (alphaSize k : ℝ) / (k + 1 : ℝ) := by
            rw [hlog_alpha]
            have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
            field_simp
      _ ≤ (Real.log (k + 1 : ℝ) + (n : ℝ) * Real.log (alphaSize k : ℝ)) / (k + 1 : ℝ) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            linarith
      _ = ∑ v : Fin n → Fin (alphaSize k),
            Real.negMulLog ((muProb k : Measure Space).real
              (OMA.S_mo_337132.joinPartition shiftHomeo P n ⁻¹' {emb v})) := hcalc.symm
      _ ≤ _ := hsum_ge
  refine le_trans ?_ (Filter.liminf_le_limsup (f := atTop))
  exact Filter.le_liminf_of_le (by isBoundedDefault) (Filter.eventually_atTop.mpr ⟨1, hterm⟩)

private lemma one_lt_ksEntropy_muProb {k : ℕ} (hk : 1 ≤ k) :
    (1 : ENNReal) < OMA.S_mo_337132.ksEntropy shiftHomeo (muProb k : Measure Space) := by
  have hlog2 : (1 : ℝ) < 2 * Real.log 2 := by
    have h4 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hlog4 : 1 < Real.log 4 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) h4
    have h22 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h22, Real.log_pow] at hlog4
    simpa using hlog4
  have hge : (2 : ℝ) ≤ (k + 1 : ℝ) := by
    exact_mod_cast Nat.succ_le_succ hk
  have hgt : (1 : ℝ) < (k + 1 : ℝ) * Real.log 2 := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    calc (1 : ℝ) < 2 * Real.log 2 := hlog2
      _ ≤ (k + 1 : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_right hge hlog2_pos.le
  calc (1 : ENNReal) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
    _ < ENNReal.ofReal ((k + 1 : ℝ) * Real.log 2) :=
        ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr hgt
    _ ≤ OMA.S_mo_337132.ksEntropy shiftHomeo (muProb k : Measure Space) :=
        ksEntropy_muProb_ge k

/-! ### Putting everything together -/

private lemma not_upperSemicontinuousOn_ksEntropy :
    ¬ UpperSemicontinuousOn
      (fun μ : ProbabilityMeasure Space =>
        OMA.S_mo_337132.ksEntropy shiftHomeo (μ : Measure Space))
      {μ : ProbabilityMeasure Space |
        MeasurePreserving shiftHomeo (μ : Measure Space) (μ : Measure Space)} := by
  intro husc
  let invSet : Set (ProbabilityMeasure Space) :=
    {μ : ProbabilityMeasure Space |
      MeasurePreserving shiftHomeo (μ : Measure Space) (μ : Measure Space)}
  have hmu0_mem : mu0 ∈ invSet := measurePreserving_dirac_pt
  have hlt0 : OMA.S_mo_337132.ksEntropy shiftHomeo (mu0 : Measure Space) < (1 : ENNReal) := by
    rw [ksEntropy_mu0]
    exact zero_lt_one
  have hev : ∀ᶠ (μ : ProbabilityMeasure Space) in 𝓝[invSet] mu0,
      OMA.S_mo_337132.ksEntropy shiftHomeo (μ : Measure Space) < (1 : ENNReal) :=
    husc mu0 hmu0_mem 1 hlt0
  have htend : Tendsto muProb atTop (𝓝[invSet] mu0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within muProb tendsto_muProb
      (Eventually.of_forall measurePreserving_muMeasure)
  have hev_nat : ∀ᶠ k : ℕ in atTop,
      OMA.S_mo_337132.ksEntropy shiftHomeo (muProb k : Measure Space) < (1 : ENNReal) :=
    htend.eventually hev
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hev_nat
  have h1 := hK (max K 1) (le_max_left _ _)
  have h2 := one_lt_ksEntropy_muProb (k := max K 1) (le_max_right _ _)
  exact (lt_asymm h1 h2)

end MO337132Proof

theorem OMA.solution : type_of% @OMA.S_mo_337132.main :=
  ⟨MO337132Proof.Space,
   MO337132Proof.instMetricSpaceSpace,
   MO337132Proof.completeSpace_space,
   MO337132Proof.separableSpace_space,
   MO337132Proof.instMeasurableSpaceSpace,
   MO337132Proof.instBorelSpaceSpace,
   MO337132Proof.shiftHomeo,
   MO337132Proof.not_compactSpace_space,
   MO337132Proof.isExpansive_shiftHomeo,
   MO337132Proof.not_upperSemicontinuousOn_ksEntropy⟩
