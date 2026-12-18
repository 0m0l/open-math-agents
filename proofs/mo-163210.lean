import OMAStatements.S_mo_163210

-- Problem: Products of spaces containing no copies of $\ell_2(\Gamma)$
-- Upstream: formal-conjectures statements/mo-163210.lean:0 (declaration OMA.S_mo_163210.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)

open OMA.S_mo_163210

namespace OMA.Mo163210

private lemma nonempty_lp_nonzero (𝕜 : Type) [RCLike 𝕜] (Γ : Type) [Infinite Γ] :
    ∃ w : lp (fun _ : Γ => 𝕜) 2, 0 < ‖w‖ := by
  classical
  obtain ⟨γ⟩ := ‹Infinite Γ›.nonempty
  have hmem : Memℓp (fun x : Γ => if x = γ then (1 : 𝕜) else 0) 2 := by
    refine memℓp_gen ?_
    have hs : Summable (fun x : Γ => if x = γ then (1 : ℝ) else 0) :=
      (hasSum_ite_eq γ (1 : ℝ)).summable
    refine hs.congr fun x => ?_
    by_cases hx : x = γ
    · subst hx; simp
    · simp [hx]
  refine ⟨⟨fun x : Γ => if x = γ then (1 : 𝕜) else 0, hmem⟩, ?_⟩
  rw [norm_pos_iff]
  intro h0
  have h1 : (⟨fun x : Γ => if x = γ then (1 : 𝕜) else 0, hmem⟩ : lp (fun _ : Γ => 𝕜) 2) γ = 0 := by
    simpa using congrArg (fun f : lp (fun _ : Γ => 𝕜) 2 => f γ) h0
  simp at h1

private lemma empty_prod_no_copy (𝕜 : Type) [RCLike 𝕜] (Γ : Type) [Infinite Γ]
    (ι : Type) [Fintype ι] [IsEmpty ι] (X : ι → Type)
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)] :
    ¬ ContainsCopy 𝕜 (lp (fun _ : Γ => 𝕜) 2) ((i : ι) → X i) := by
  rintro ⟨T, c, hc, hT⟩
  obtain ⟨w, hw⟩ := nonempty_lp_nonzero 𝕜 Γ
  have h0 : ‖T w‖ = 0 := by
    have : T w = 0 := Subsingleton.elim (T w) 0
    rw [this, norm_zero]
  have hpos : 0 < c * ‖w‖ := mul_pos hc hw
  linarith [hT w]

private lemma containsCopy_of_cle (𝕜 : Type) [RCLike 𝕜] (W Z₁ Z₂ : Type)
    [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    [NormedAddCommGroup Z₁] [NormedSpace 𝕜 Z₁]
    [NormedAddCommGroup Z₂] [NormedSpace 𝕜 Z₂]
    (e : Z₁ ≃L[𝕜] Z₂) (h : ContainsCopy 𝕜 W Z₁) :
    ContainsCopy 𝕜 W Z₂ := by
  rcases h with ⟨T, c, hc, hT⟩
  have hK' : ∃ K : ℝ, 0 < K ∧ ∀ z : Z₂, ‖e.symm z‖ ≤ K * ‖z‖ := by
    refine ⟨max ‖(e.symm : Z₂ →L[𝕜] Z₁)‖ 1, by positivity, fun z => ?_⟩
    exact ((e.symm : Z₂ →L[𝕜] Z₁).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg z))
  rcases hK' with ⟨M, hM, hMle⟩
  refine ⟨(e : Z₁ →L[𝕜] Z₂).comp T, c / M, div_pos hc hM, fun w => ?_⟩
  have h1 : c * ‖w‖ ≤ ‖T w‖ := hT w
  have h2 : ‖T w‖ = ‖e.symm (e (T w))‖ := by simp
  have h3 : ‖e.symm (e (T w))‖ ≤ M * ‖e (T w)‖ := hMle (e (T w))
  have h4 : c * ‖w‖ ≤ M * ‖((e : Z₁ →L[𝕜] Z₂).comp T) w‖ := h1.trans (h2 ▸ h3)
  exact (div_mul_eq_mul_div c M ‖w‖).symm ▸ (div_le_iff₀' hM).mpr h4

-- The finite induction reduces the assertion to binary stability.
-- We keep this as a hypothesis because the example below refutes it.
private def BinaryStability : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (Γ : Type) [Infinite Γ]
    (Y Z : Type) [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [CompleteSpace Z],
    (¬ ContainsCopy 𝕜 (lp (fun _ : Γ => 𝕜) 2) Y) →
    (¬ ContainsCopy 𝕜 (lp (fun _ : Γ => 𝕜) 2) Z) →
    ¬ ContainsCopy 𝕜 (lp (fun _ : Γ => 𝕜) 2) (Y × Z)

private lemma finset_prod_no_copy (binary_product_no_copy : BinaryStability)
    (𝕜 : Type) [RCLike 𝕜] (Γ : Type) [Infinite Γ]
    (ι : Type) [DecidableEq ι] (X : ι → Type)
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)] [∀ i, CompleteSpace (X i)]
    (hX : ∀ i, ¬ ContainsCopy 𝕜 (lp (fun _ : Γ => 𝕜) 2) (X i))
    (s : Finset ι) :
    ¬ ContainsCopy 𝕜 (lp (fun _ : Γ => 𝕜) 2) ((i : s) → X i) := by
  induction s using Finset.induction_on with
  | empty =>
    exact empty_prod_no_copy 𝕜 Γ (↑(∅ : Finset ι)) (fun i => X i)
  | insert a s ha ih =>
    intro hcopy
    let e : ((i : (insert a s : Finset ι)) → X i) ≃L[𝕜] X a × ((i : s) → X i) :=
      { toFun := fun f => (f ⟨a, Finset.mem_insert_self a s⟩,
          fun i => f ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
        invFun := fun p i =>
          if h : i.1 = a then cast (congrArg X h.symm) p.1
          else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
        left_inv := fun f => by
          ext i
          rcases i with ⟨j, hj⟩
          dsimp
          split_ifs with h
          · subst h; rfl
          · rfl
        right_inv := fun p => by
          refine Prod.ext ?_ (funext fun i => ?_)
          · simp
          · have hne : i.1 ≠ a := fun h => ha (h ▸ i.2)
            simp [hne]
        map_add' := fun f g => by
          refine Prod.ext rfl (funext fun i => rfl)
        map_smul' := fun c f => by
          refine Prod.ext rfl (funext fun i => rfl)
        continuous_toFun := by fun_prop
        continuous_invFun := by
          apply continuous_pi
          intro i
          rcases i with ⟨j, hj⟩
          dsimp
          split_ifs with h
          · subst h; exact continuous_fst
          · exact (continuous_apply _).comp continuous_snd }
    exact binary_product_no_copy 𝕜 Γ (X a) ((i : s) → X i) (hX a) ih
      (containsCopy_of_cle 𝕜 _ _ _ e hcopy)

private lemma finite_of_binary (binary_product_no_copy : BinaryStability) :
    ∀ (𝕜 : Type) [RCLike 𝕜] (Γ : Type) [Infinite Γ] (ι : Type) [Fintype ι]
      (X : ι → Type) [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)]
      [∀ i, CompleteSpace (X i)],
      (∀ i, ¬ ContainsCopy 𝕜 (lp (fun _ : Γ => 𝕜) 2) (X i)) →
        ¬ ContainsCopy 𝕜 (lp (fun _ : Γ => 𝕜) 2) ((i : ι) → X i) := by
  classical
  intro 𝕜 _ Γ _ ι _ X _ _ _ hX
  let e : ((i : ι) → X i) ≃L[𝕜] ((i : (Finset.univ : Finset ι)) → X i) :=
    { toFun := fun f i => f i.1
      invFun := fun g i => g ⟨i, Finset.mem_univ i⟩
      left_inv := fun f => rfl
      right_inv := fun g => rfl
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  intro hcopy
  exact OMA.Mo163210.finset_prod_no_copy binary_product_no_copy 𝕜 Γ ι X hX Finset.univ
    (OMA.Mo163210.containsCopy_of_cle 𝕜 _ _ _ e hcopy)

/-
Use real scalars and the uncountable index set ℝ. Split the sizes of
coefficients into two colors. Each factor tests a vector against finite
Euclidean unit vectors using only one color, together with unit atoms.
The diagonal is bounded below by splitting a norming vector by color.

For a map into one factor, countability of rows and columns lets us
choose disjoint columns. On intervals of permitted sizes we can repeat
finite tests to bound column energies. On the intervening gaps, a sum
of many such columns has small norm compared with its Euclidean length.
-/
noncomputable section

private abbrev H := lp (fun _ : ℝ => ℝ) 2
private abbrev V := ℝ → ℝ

private lemma sq_bound (x : H) (s : Finset ℝ) :
    ∑ i ∈ s, x i ^ 2 ≤ ‖x‖ ^ 2 := by
  simpa [Real.norm_eq_abs] using lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) x s

private lemma support_H (x : H) : {i | x i ≠ 0}.Countable := by
  have hs : Summable (fun i => x i ^ 2) := by
    simpa [Real.norm_eq_abs] using (lp.memℓp x).summable (by norm_num)
  simpa [Function.support] using hs.countable_support

private def basisVec (i : ℝ) : H := lp.single 2 i 1

private lemma norm_basis_sum (s : Finset ℝ) (n : ℕ) (hs : s.card = n ^ 2) :
    ‖∑ j ∈ s, basisVec j‖ = (n : ℝ) := by
  have h : ‖∑ j ∈ s, basisVec j‖ ^ 2 = (n : ℝ) ^ 2 := by
    simpa [basisVec, hs] using lp.norm_sum_single (E := fun _ : ℝ => ℝ) (p := 2)
      (by norm_num) (fun _ => 1) s
  exact (sq_eq_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).mp h

private lemma countable_row (L : H →L[ℝ] ℝ) : {i | L (basisVec i) ≠ 0}.Countable := by
  let z := (InnerProductSpace.toDual ℝ H).symm L
  refine (support_H z).mono ?_
  intro i
  have h : L (basisVec i) = z i := by
    rw [← InnerProductSpace.toDual_symm_apply, basisVec, lp.inner_single_right]
    simp [z]
  change L (basisVec i) ≠ 0 → z i ≠ 0
  rw [h]
  exact id

private lemma cauchy_bound (s : Finset ℝ) (d x : V) {C : ℝ} (hC : 0 ≤ C)
    (hd : ∑ i ∈ s, d i ^ 2 ≤ 1) (hx : ∑ i ∈ s, x i ^ 2 ≤ C ^ 2) :
    |∑ i ∈ s, d i * x i| ≤ C := by
  apply (sq_le_sq₀ (abs_nonneg _) hC).mp
  rw [sq_abs]
  exact (Finset.sum_mul_sq_le_sq_mul_sq s d x).trans
    ((mul_le_mul hd hx (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_one).trans
      (by rw [one_mul]))


-- Split the possible test coefficients into two sets. Each set and its
-- complement contain intervals of arbitrarily large multiplicative width.
private def Wide (A : ℝ → Prop) : Prop :=
  ∀ M : ℝ, ∃ (n : ℕ) (k : ℝ), 0 < n ∧ M < k ∧ 1 ≤ k ∧
    ∀ r : ℝ, 1 ≤ k * ((n : ℝ) * r) → (n : ℝ) * r ≤ k → A r

private def scale : ℕ → ℕ
  | 0 => 2
  | j + 1 => (j + 2) * (scale j * (j + 1) + 1)

private lemma scale_big (j : ℕ) : j + 1 < scale j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [scale]
    have hp : 0 < scale j := by omega
    exact lt_mul_of_one_lt_right (by omega)
      (Nat.succ_lt_succ (Nat.mul_pos hp (Nat.succ_pos j)))

private lemma scale_incr : StrictMono scale := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [scale]
  calc
    scale j ≤ scale j * (j + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    _ < scale j * (j + 1) + 1 := by omega
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)

private def Band (j : ℕ) (r : ℝ) : Prop :=
  1 ≤ (j + 1 : ℝ) * ((scale j : ℝ) * r) ∧ (scale j : ℝ) * r ≤ (j + 1 : ℝ)

private lemma band_sep {i j : ℕ} {r : ℝ} (hij : i < j)
    (hi : Band i r) (hj : Band j r) : False := by
  have h : (j + 1) * (scale i * (i + 1)) < scale j := by
    obtain _ | j := j
    · omega
    rw [scale]
    apply Nat.mul_lt_mul_of_pos_left _ (by omega)
    exact Nat.lt_succ_of_le (Nat.mul_le_mul (scale_incr.monotone (by omega)) (by omega))
  have hr : 0 < r := by
    by_contra! hc
    have := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ i + 1 by positivity)
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (scale i)) hc)
    linarith [hi.1]
  have h' : (j + 1 : ℝ) * (scale i * (i + 1 : ℝ)) < scale j := by exact_mod_cast h
  have he := mul_lt_mul_of_pos_right h' hr
  have hl := mul_le_mul_of_nonneg_left hi.1 (show 0 ≤ (j + 1 : ℝ) by positivity)
  linarith [hj.2]

private def tint (i : ℕ) : Bool := decide (Even i)

private def color (r : ℝ) : Bool := by
  classical
  exact if h : ∃ i, Band i r then tint h.choose else false

private lemma color_eq {i : ℕ} {r : ℝ} (hi : Band i r) : color r = tint i := by
  have h : ∃ j, Band j r := ⟨i, hi⟩
  have he : h.choose = i := le_antisymm
    (le_of_not_gt fun hlt => band_sep hlt hi h.choose_spec)
    (le_of_not_gt fun hlt => band_sep hlt h.choose_spec hi)
  unfold color
  rw [dif_pos h, he]

private def allowed (b : Bool) (r : ℝ) : Prop := r = 1 ∨ color r = b

private lemma wide_color (b : Bool) :
    Wide (fun r => color r = b ∧ r ≠ 1) := by
  intro M
  obtain ⟨l, hl⟩ := exists_nat_gt M
  have hex : ∃ i : ℕ, l ≤ i ∧ tint i = b := by
    cases b
    · exact ⟨2 * l + 1, by omega, by simp [tint]⟩
    · exact ⟨2 * l, by omega, by simp [tint]⟩
  obtain ⟨i, hli, hi⟩ := hex
  have hle : (l : ℝ) ≤ i := by exact_mod_cast hli
  refine ⟨scale i, i + 1, by have := scale_big i; omega, by linarith,
    by linarith [Nat.cast_nonneg (α := ℝ) i], fun r hr hr' => ?_⟩
  refine ⟨(color_eq (i := i) ⟨hr, hr'⟩).trans hi, fun hone => ?_⟩
  rw [hone, mul_one] at hr'
  exact (not_le.mpr (show (i + 1 : ℝ) < scale i by exact_mod_cast scale_big i)) hr'

private lemma Wide.weaken {A B : ℝ → Prop} (ha : Wide A)
    (h : ∀ r, A r → B r) : Wide B := by
  intro M
  obtain ⟨n, k, hn, hk, hk', hw⟩ := ha M
  exact ⟨n, k, hn, hk, hk', fun r hl hu => h r (hw r hl hu)⟩

private lemma wide_allowed (b : Bool) : Wide (allowed b) :=
  (wide_color b).weaken fun _ h => Or.inr h.1

private lemma wide_gap (b : Bool) : Wide (fun r => ¬ allowed b r) := by
  apply (wide_color (!b)).weaken
  rintro r ⟨h, h'⟩ (he | he)
  · exact h' he
  · cases b <;> simp_all


-- Each factor is the closure of the evaluation map on its finite tests.
private structure Test (b : Bool) where
  s : Finset ℝ
  d : V
  unit : ∑ i ∈ s, d i ^ 2 ≤ 1
  valid : ∀ i ∈ s, allowed b |d i|

private abbrev Ambient (b : Bool) := lp (fun _ : Test b => ℝ) ⊤

private def atom (b : Bool) (i : ℝ) : Test b :=
  ⟨{i}, fun _ => 1, by simp, fun _ _ => Or.inl (abs_one)⟩

private def evalMap (b : Bool) : H →L[ℝ] Ambient b :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun t => ∑ i ∈ t.s, t.d i * x i, by
        apply memℓp_infty
        refine ⟨‖x‖, ?_⟩
        rintro _ ⟨t, rfl⟩
        exact (Real.norm_eq_abs _).trans_le
          (cauchy_bound _ _ x (norm_nonneg x) t.unit (sq_bound x t.s))⟩
      map_add' := fun x y => by
        apply lp.ext
        funext t
        change (∑ i ∈ t.s, t.d i * (x i + y i)) =
          (∑ i ∈ t.s, t.d i * x i) + ∑ i ∈ t.s, t.d i * y i
        simp only [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        apply lp.ext
        funext t
        change (∑ i ∈ t.s, t.d i * (c * x i)) = c * ∑ i ∈ t.s, t.d i * x i
        simp only [Finset.mul_sum, mul_left_comm c] }
    1 (fun x => by
      rw [one_mul]
      apply lp.norm_le_of_forall_le (norm_nonneg _)
      intro t
      exact (Real.norm_eq_abs _).trans_le
        (cauchy_bound _ _ x (norm_nonneg x) t.unit (sq_bound x t.s)))

private abbrev space (b : Bool) := (evalMap b).range.topologicalClosure

private def incl (b : Bool) : H →L[ℝ] space b :=
  (evalMap b).codRestrict (space b) fun x => subset_closure ⟨x, rfl⟩

private def ev {b : Bool} (t : Test b) : Ambient b →L[ℝ] ℝ :=
  lp.evalCLM ℝ (fun _ : Test b => ℝ) ⊤ t

private def coord {b : Bool} (i : ℝ) : space b →L[ℝ] ℝ :=
  (ev (atom b i)).comp (space b).subtypeL

private lemma atom_eval (b : Bool) (x : H) (i : ℝ) :
    ev (atom b i) (evalMap b x) = x i := by
  change (∑ j ∈ ({i} : Finset ℝ), (1 : ℝ) * x j) = _
  simp

private lemma eval_coord {b : Bool} (y : space b) (t : Test b) :
    y.val t = ∑ i ∈ t.s, t.d i * coord i y := by
  have h : IsClosed {z : Ambient b | ev t z =
      ∑ i ∈ t.s, t.d i * ev (atom b i) z} :=
    isClosed_eq (ev t).continuous (continuous_finsetSum _ fun i _ =>
      continuous_const.mul (ev (atom b i)).continuous)
  apply show (closure (Set.range (evalMap b))) ⊆
    {z : Ambient b | ev t z = ∑ i ∈ t.s, t.d i * ev (atom b i) z} from
      closure_minimal (by
        rintro _ ⟨x, rfl⟩
        change (∑ i ∈ t.s, t.d i * x i) = ∑ i ∈ t.s, t.d i * ev (atom b i) (evalMap b x)
        simp only [atom_eval]) h
  exact y.property

private lemma coord_countable {b : Bool} (y : space b) :
    {i | coord i y ≠ 0}.Countable := by
  have hy : y.val ∈ closure (Set.range (evalMap b)) := y.property
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hy
  choose x hx using hu
  refine (Set.countable_iUnion fun n => support_H (x n)).mono ?_
  intro i hi
  by_contra h
  apply hi
  have hz (n : ℕ) : ev (atom b i) (u n) = 0 := by
    rw [← hx n, atom_eval]
    exact of_not_not fun hne => h (Set.mem_iUnion.mpr ⟨n, hne⟩)
  have ht := ((ev (atom b i)).continuous.tendsto y.val).comp hlim
  exact tendsto_nhds_unique ht (by
    simpa only [Function.comp_def, hz] using
      (tendsto_const_nhds (x := (0 : ℝ)) (f := Filter.atTop (α := ℕ))))

private lemma test_bound {b : Bool} (y : space b) (t : Test b) :
    |∑ i ∈ t.s, t.d i * coord i y| ≤ ‖y‖ := by
  rw [← eval_coord, ← Real.norm_eq_abs]
  exact lp.norm_apply_le_norm (by simp) y.val t


private def diagonal : H →L[ℝ] ((b : Bool) → space b) :=
  ContinuousLinearMap.pi incl

private lemma part_bound (x : H) (hx : 0 < ‖x‖) (b : Bool) (s : Finset ℝ)
    (h : ∀ i ∈ s, color |x i / ‖x‖| = b) :
    ∑ i ∈ s, x i ^ 2 ≤ ‖diagonal x‖ * ‖x‖ := by
  let t : Test b := ⟨s, fun i => x i / ‖x‖, by
    simp only [div_pow, ← Finset.sum_div]
    exact (div_le_one (by positivity)).mpr (sq_bound x s),
    fun i hi => Or.inr (h i hi)⟩
  have hc : ‖incl b x‖ ≤ ‖diagonal x‖ := norm_le_pi_norm (diagonal x) b
  have ht := (lp.norm_apply_le_norm (p := ⊤) (by simp) (evalMap b x) t).trans hc
  change ‖∑ i ∈ s, x i / ‖x‖ * x i‖ ≤ ‖diagonal x‖ at ht
  rw [Real.norm_eq_abs] at ht
  have he (i : ℝ) : x i / ‖x‖ * x i = x i ^ 2 / ‖x‖ := by ring
  simp only [he, ← Finset.sum_div] at ht
  exact (div_le_iff₀ hx).mp ((le_abs_self _).trans ht)

private lemma diagonal_copy : ContainsCopy ℝ H ((b : Bool) → space b) := by
  refine ⟨diagonal, 1 / 2, by norm_num, fun x => ?_⟩
  by_cases hx : x = 0
  · conv_lhs => rw [hx, norm_zero, mul_zero]
    exact norm_nonneg _
  have hp := norm_pos_iff.mpr hx
  have h (s : Finset ℝ) : ∑ i ∈ s, x i ^ 2 ≤ 2 * ‖diagonal x‖ * ‖x‖ := by
    let P := fun i => color |x i / ‖x‖| = true
    have h₁ := part_bound x hp true (s.filter P) fun i hi => (Finset.mem_filter.mp hi).2
    have h₂ := part_bound x hp false (s.filter fun i => ¬ P i) fun i hi =>
      Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2
    rw [← Finset.sum_filter_add_sum_filter_not s P]
    linarith
  have hsq : ‖x‖ ^ 2 ≤ 2 * ‖diagonal x‖ * ‖x‖ := by
    have hs : HasSum (fun i => x i ^ 2) (‖x‖ ^ 2) := by
      simpa [Real.norm_eq_abs] using lp.hasSum_norm (p := 2) (by norm_num) x
    rw [← hs.tsum_eq]
    exact hs.summable.tsum_le_of_sum_le h
  rw [sq] at hsq
  linarith [le_of_mul_le_mul_right hsq hp]


-- Coordinates of the images of distinct unit vectors can be separated.
private def col {b : Bool} (T : H →L[ℝ] space b) (j : ℝ) : V :=
  fun i => coord i (T (basisVec j))

private def Apart (x : ℝ → V) (J : Finset ℝ) : Prop :=
  ∀ j ∈ J, ∀ l ∈ J, j ≠ l → ∀ i, x j i ≠ 0 → x l i = 0

private lemma thin {S : Set ℝ} (hS : ¬ S.Countable) (P : ℝ → ℕ → Prop)
    (h : ∀ j ∈ S, ∃ m, P j m) :
    ∃ m, ¬ {j | j ∈ S ∧ P j m}.Countable := by
  by_contra! hh
  apply hS
  refine (Set.countable_iUnion hh).mono ?_
  intro j hj
  obtain ⟨m, hm⟩ := h j hj
  exact Set.mem_iUnion.mpr ⟨m, hj, hm⟩

private lemma separate {b : Bool} (T : H →L[ℝ] space b)
    {S : Set ℝ} (hS : ¬ S.Countable) (N : ℕ) :
    ∃ J : Finset ℝ, J.card = N ∧ (↑J : Set ℝ) ⊆ S ∧ Apart (col T) J := by
  classical
  induction N with
  | zero => exact ⟨∅, rfl, by simp, by simp [Apart]⟩
  | succ N ih =>
    obtain ⟨J, hJ, hs, ha⟩ := ih
    let U := ⋃ j ∈ (↑J : Set ℝ), {i | col T j i ≠ 0}
    have hc : U.Countable :=
      J.countable_toSet.biUnion fun j _ => coord_countable (T (basisVec j))
    let B := ⋃ i ∈ U, {l | col T l i ≠ 0}
    have hB : B.Countable :=
      hc.biUnion fun i _ => countable_row ((coord i).comp T)
    obtain ⟨l, hl, hout⟩ : ∃ l ∈ S, l ∉ (↑J : Set ℝ) ∪ B := by
      by_contra! hex
      exact hS ((J.countable_toSet.union hB).mono hex)
    have hne : l ∉ J := fun h => hout (Or.inl h)
    have hz (j) (hj : j ∈ J) (i) (hi : col T j i ≠ 0) : col T l i = 0 := by
      by_contra hnl
      exact hout (Or.inr (Set.mem_biUnion (Set.mem_biUnion hj hi) hnl))
    refine ⟨insert l J, by rw [Finset.card_insert_of_notMem hne, hJ], ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hl
      · exact hs hj
    · intro j hj k hk hjk i hi
      rcases Finset.mem_insert.mp hj with rfl | hj0 <;>
        rcases Finset.mem_insert.mp hk with rfl | hk0
      · exact (hjk rfl).elim
      · exact of_not_not fun h => hi (hz k hk0 i h)
      · exact hz j hj0 i hi
      · exact ha j hj0 k hk0 hjk i hi

private lemma single_coord {b : Bool} (T : H →L[ℝ] space b) {J : Finset ℝ}
    (ha : Apart (col T) J) {j i : ℝ} (hj : j ∈ J) (hi : col T j i ≠ 0) :
    coord i (T (∑ l ∈ J, basisVec l)) = col T j i := by
  rw [map_sum, map_sum]
  exact Finset.sum_eq_single_of_mem j hj fun l hl hne => ha j hj l hl (Ne.symm hne) i hi

private lemma sum_energy {b : Bool} (T : H →L[ℝ] space b) {J : Finset ℝ}
    (ha : Apart (col T) J) (i : ℝ) :
    (coord i (T (∑ l ∈ J, basisVec l))) ^ 2 = ∑ l ∈ J, (col T l i) ^ 2 := by
  by_cases h : ∃ j ∈ J, col T j i ≠ 0
  · obtain ⟨j, hj, hi⟩ := h
    rw [single_coord T ha hj hi]
    symm
    apply Finset.sum_eq_single_of_mem j hj
    intro l hl hne
    rw [ha j hj l hl (Ne.symm hne) i hi, zero_pow (by decide : 2 ≠ 0)]
  · push Not at h
    rw [map_sum, map_sum]
    change (∑ l ∈ J, col T l i) ^ 2 = _
    rw [Finset.sum_eq_zero h, zero_pow (by decide : 2 ≠ 0)]
    exact (Finset.sum_eq_zero fun j hj => by rw [h j hj]; norm_num).symm


-- Finite Euclidean tests that detect a large column. A common integer
-- bounds their nonzero coefficients away from zero after thinning.
private def Large (x : V) (C : ℝ) (m : ℕ) : Prop :=
  ∃ (s : Finset ℝ) (d : V), (∑ i ∈ s, d i ^ 2) ≤ 1 ∧
    (∀ i ∈ s, x i ≠ 0 ∧ 1 ≤ (m : ℝ) * |d i| ∧ |d i| ≤ 1) ∧
    C < ∑ i ∈ s, d i * x i

private lemma large_of_energy (x : V) {C : ℝ} (hC : 0 ≤ C) (s : Finset ℝ)
    (hs : C ^ 2 < ∑ i ∈ s, x i ^ 2) : ∃ m, Large x C m := by
  classical
  let t := s.filter fun i => x i ≠ 0
  have ht : C ^ 2 < ∑ i ∈ t, x i ^ 2 := by
    rw [Finset.sum_subset (show t ⊆ s from Finset.filter_subset _ _) (by
      intro i hi hni
      have hz : x i = 0 := by
        by_contra hn
        exact hni (Finset.mem_filter.mpr ⟨hi, hn⟩)
      simp [hz])]
    exact hs
  let a := Real.sqrt (∑ i ∈ t, x i ^ 2)
  have hsq : a ^ 2 = ∑ i ∈ t, x i ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have ha : C < a := (sq_lt_sq₀ hC (Real.sqrt_nonneg _)).mp (by rw [hsq]; exact ht)
  have hp := hC.trans_lt ha
  let d : V := fun i => x i / a
  obtain ⟨m, hm⟩ := exists_nat_gt (∑ i ∈ t, |d i|⁻¹)
  have hd : (∑ i ∈ t, d i ^ 2) = 1 := by
    simp only [d, div_pow, ← Finset.sum_div, ← hsq]
    exact div_self (by positivity)
  refine ⟨m, t, d, hd.le, ?_, ?_⟩
  · intro i hi
    have hx := (Finset.mem_filter.mp hi).2
    have hi' : 0 < |d i| := abs_pos.mpr (div_ne_zero hx hp.ne')
    refine ⟨hx, ?_, ?_⟩
    · have hb : |d i|⁻¹ ≤ m :=
        (Finset.single_le_sum (f := fun i => |d i|⁻¹) (fun _ _ => by positivity) hi).trans hm.le
      rw [← one_div] at hb
      exact (div_le_iff₀ hi').mp hb
    · have hb : d i ^ 2 ≤ 1 := (Finset.single_le_sum (f := fun i => d i ^ 2)
        (fun _ _ => sq_nonneg _) hi).trans hd.le
      exact (sq_le_sq₀ hi'.le zero_le_one).mp (by rwa [sq_abs, one_pow])
  · have he (i : ℝ) : d i * x i = x i ^ 2 / a := by unfold d; ring
    simp only [he, ← Finset.sum_div, ← hsq]
    rw [sq, mul_div_cancel_right₀ _ hp.ne']
    exact ha

private lemma disjoint_tests {x : ℝ → V} {J : Finset ℝ} (ha : Apart x J)
    (s : ℝ → Finset ℝ) (hs : ∀ j ∈ J, ∀ i ∈ s j, x j i ≠ 0) :
    (↑J : Set ℝ).PairwiseDisjoint s := by
  intro j hj l hl hjl
  exact Finset.disjoint_left.mpr fun i hi hi' =>
    hs l hl i hi' (ha j hj l hl hjl i (hs j hj i hi))


-- Put n² disjoint finite tests together, dividing each by n. In an
-- allowed interval the resulting test belongs to the same factor.
private lemma combine_large {b : Bool} (T : H →L[ℝ] space b) (m n : ℕ)
    (hn : 0 < n) (k : ℝ) (hm : (m : ℝ) < k) (hk : 1 ≤ k)
    (hw : ∀ r : ℝ, 1 ≤ k * ((n : ℝ) * r) → (n : ℝ) * r ≤ k → allowed b r)
    (J : Finset ℝ) (hJ : J.card = n ^ 2) (ha : Apart (col T) J)
    (hl : ∀ j ∈ J, Large (col T j) ‖T‖ m) : False := by
  classical
  unfold Large at hl
  choose! s d hd using hl
  have hdis := disjoint_tests ha s (fun j hj i hi => ((hd j hj).2.1 i hi).1)
  let S := J.biUnion s
  let f : V := fun i => (∑ l ∈ J, if i ∈ s l then d l i else 0) / (n : ℝ)
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hf (j : ℝ) (hj : j ∈ J) (i : ℝ) (hi : i ∈ s j) :
      f i = d j i / (n : ℝ) := by
    unfold f
    rw [Finset.sum_eq_single_of_mem j hj, if_pos hi]
    intro l hl hlj
    exact if_neg (Finset.disjoint_left.mp (hdis hj hl (Ne.symm hlj)) hi)
  have hunit : ∑ i ∈ S, f i ^ 2 ≤ 1 := by
    unfold S
    rw [Finset.sum_biUnion hdis]
    calc
      _ ≤ ∑ _j ∈ J, (1 : ℝ) / (n : ℝ) ^ 2 := by
        apply Finset.sum_le_sum
        intro j hj
        rw [Finset.sum_congr rfl (fun i hi => congrArg (fun z : ℝ => z ^ 2) (hf j hj i hi))]
        simp only [div_pow, ← Finset.sum_div]
        exact div_le_div_of_nonneg_right (hd j hj).1 (sq_nonneg _)
      _ = 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, hJ, Nat.cast_pow]
        field_simp
  have hvalid : ∀ i ∈ S, allowed b |f i| := by
    intro i hi
    obtain ⟨j, hj, hij⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨_, hmin, hmax⟩ := (hd j hj).2.1 i hij
    have he : (n : ℝ) * |f i| = |d j i| := by
      rw [hf j hj i hij, abs_div, abs_of_pos hp, mul_div_cancel₀ _ hp.ne']
    apply hw
    · rw [he]
      exact hmin.trans (mul_le_mul_of_nonneg_right hm.le (abs_nonneg _))
    · rw [he]
      exact hmax.trans hk
  let y := T (∑ j ∈ J, basisVec j)
  have hub : ‖y‖ ≤ ‖T‖ * (n : ℝ) := by
    have ht := T.le_opNorm (∑ j ∈ J, basisVec j)
    rwa [norm_basis_sum J n hJ] at ht
  have htest : (∑ i ∈ S, f i * coord i y) ≤ ‖T‖ * (n : ℝ) :=
    (le_abs_self _).trans ((test_bound y ⟨S, f, hunit, hvalid⟩).trans hub)
  apply (not_lt.mpr htest)
  unfold S
  rw [Finset.sum_biUnion hdis]
  have hne : J.Nonempty := Finset.card_pos.mp (by rw [hJ]; positivity)
  calc
    ‖T‖ * (n : ℝ) = ∑ _j ∈ J, ‖T‖ / (n : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, hJ, Nat.cast_pow]
      field_simp
    _ < _ := by
      apply Finset.sum_lt_sum_of_nonempty hne
      intro j hj
      have he (i : ℝ) (hi : i ∈ s j) : f i * coord i y = d j i * col T j i / (n : ℝ) := by
        rw [hf j hj i hi, show coord i y = col T j i from
          single_coord T ha hj ((hd j hj).2.1 i hi).1, div_mul_eq_mul_div]
      rw [Finset.sum_congr rfl he, ← Finset.sum_div]
      exact div_lt_div_of_pos_right (hd j hj).2.2 hp

private lemma energy_good {b : Bool} (T : H →L[ℝ] space b) :
    ¬ {j | ∀ s : Finset ℝ, ∑ i ∈ s, col T j i ^ 2 ≤ ‖T‖ ^ 2}.Countable := by
  classical
  let G := {j | ∀ s : Finset ℝ, ∑ i ∈ s, col T j i ^ 2 ≤ ‖T‖ ^ 2}
  intro hc
  have hbad : ¬ Gᶜ.Countable :=
    fun h => Set.not_countable_univ (α := ℝ) (by
      rw [← Set.union_compl_self G]
      exact Set.Countable.union hc h)
  have hlarge (j : ℝ) (hj : j ∈ Gᶜ) : ∃ m, Large (col T j) ‖T‖ m := by
    change ¬ ∀ s : Finset ℝ, ∑ i ∈ s, col T j i ^ 2 ≤ ‖T‖ ^ 2 at hj
    push Not at hj
    obtain ⟨s, hs⟩ := hj
    exact large_of_energy _ (norm_nonneg T) s hs
  obtain ⟨m, hm⟩ := thin hbad (fun j => Large (col T j) ‖T‖) hlarge
  obtain ⟨n, k, hn, hk, hk', hw⟩ := wide_allowed b m
  obtain ⟨J, hJ, hsub, ha⟩ := separate T hm (n ^ 2)
  exact combine_large T m n hn k hk hk' hw J hJ ha fun j hj => (hsub hj).2


-- Keep a finite part of each column and bound the remaining energy.
private def Tight (x : V) (ε : ℝ) (m : ℕ) : Prop :=
  ∃ s : Finset ℝ, (∀ i ∈ s, x i ≠ 0) ∧ (∑ i ∈ s, |x i|) ≤ (m : ℝ) ∧
    ∀ t : Finset ℝ, Disjoint t s → ∑ i ∈ t, x i ^ 2 ≤ ε ^ 2

private lemma tight_of_energy (x : V) {C : ℝ}
    (hx : ∀ t : Finset ℝ, ∑ i ∈ t, x i ^ 2 ≤ C) {ε : ℝ} (he : 0 < ε) :
    ∃ m, Tight x ε m := by
  classical
  have hs : Summable (fun i => x i ^ 2) := summable_of_sum_le (fun i => sq_nonneg _) hx
  obtain ⟨s, h⟩ := summable_iff_vanishing.mp hs (Set.Iio (ε ^ 2)) (gt_mem_nhds (by positivity))
  let u := s.filter fun i => x i ≠ 0
  obtain ⟨m, hm⟩ := exists_nat_gt (∑ i ∈ u, |x i|)
  refine ⟨m, u, fun i hi => (Finset.mem_filter.mp hi).2, hm.le, ?_⟩
  intro t ht
  have hsame : ∑ i ∈ t \ s, x i ^ 2 = ∑ i ∈ t, x i ^ 2 := by
    apply Finset.sum_subset Finset.sdiff_subset
    intro i hi hn
    have hmem : i ∈ s := of_not_not fun hi' => hn (Finset.mem_sdiff.mpr ⟨hi, hi'⟩)
    have hz : x i = 0 := of_not_not fun hx' =>
      Finset.disjoint_left.mp ht hi (Finset.mem_filter.mpr ⟨hmem, hx'⟩)
    simp [hz]
  rw [← hsame]
  exact le_of_lt (h _ Finset.sdiff_disjoint)

private lemma gap_point {d x C n k : ℝ} (hn : 0 < n) (hk : 0 < k)
    (hx : |x| ≤ C) (hgap : 1 ≤ k * (n * |d|) → n * |d| ≤ k → False) :
    |d * x| ≤ |x| / (n * k) + (C * n / k) * d ^ 2 := by
  have hC := (abs_nonneg x).trans hx
  rw [abs_mul]
  by_cases hd : 1 ≤ k * (n * |d|)
  · have hbig := lt_of_not_ge (hgap hd)
    have hbound : |d| ≤ n / k * d ^ 2 := by
      rw [← sq_abs, div_mul_eq_mul_div, le_div_iff₀ hk]
      nlinarith [mul_le_mul_of_nonneg_right hbig.le (abs_nonneg d)]
    calc
      |d| * |x| ≤ |d| * C := mul_le_mul_of_nonneg_left hx (abs_nonneg _)
      _ ≤ n / k * d ^ 2 * C := mul_le_mul_of_nonneg_right hbound hC
      _ = C * n / k * d ^ 2 := by ring
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  · have hsmall : |d| ≤ 1 / (n * k) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    calc
      |d| * |x| ≤ 1 / (n * k) * |x| := mul_le_mul_of_nonneg_right hsmall (abs_nonneg _)
      _ = |x| / (n * k) := by ring
      _ ≤ _ := le_add_of_nonneg_right (by positivity)

private lemma gap_sum {b : Bool} {n k C m : ℝ} (hn : 0 < n) (hk : 0 < k)
    (hC : 0 ≤ C) (hw : ∀ r : ℝ, 1 ≤ k * (n * r) → n * r ≤ k → ¬ allowed b r)
    (t : Test b) (s : Finset ℝ) (hsub : s ⊆ t.s) (x : V)
    (hx : ∀ i ∈ s, |x i| ≤ C) (hm : ∑ i ∈ s, |x i| ≤ n ^ 2 * m) :
    |∑ i ∈ s, t.d i * x i| ≤ (m + C) / k * n := by
  have hsq : ∑ i ∈ s, t.d i ^ 2 ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans t.unit
  calc
    _ ≤ ∑ i ∈ s, |t.d i * x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, (|x i| / (n * k) + C * n / k * t.d i ^ 2) :=
      Finset.sum_le_sum fun i hi =>
        gap_point hn hk (hx i hi) (fun hl hu => hw _ hl hu (t.valid i (hsub hi)))
    _ = (∑ i ∈ s, |x i|) / (n * k) + C * n / k * ∑ i ∈ s, t.d i ^ 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
    _ ≤ n ^ 2 * m / (n * k) + C * n / k * 1 :=
      add_le_add (div_le_div_of_nonneg_right hm (by positivity))
        (mul_le_mul_of_nonneg_left hsq (by positivity))
    _ = _ := by field_simp


private lemma approximate_sum {b : Bool} (T : H →L[ℝ] space b)
    (n m : ℕ) {ε : ℝ} (J : Finset ℝ) (hJ : J.card = n ^ 2)
    (ha : Apart (col T) J) (ht : ∀ j ∈ J, Tight (col T j) ε m) :
    ∃ U : Finset ℝ,
      (∀ i ∈ U, |coord i (T (∑ l ∈ J, basisVec l))| ≤ ‖T‖) ∧
      (∑ i ∈ U, |coord i (T (∑ l ∈ J, basisVec l))|) ≤ (n : ℝ) ^ 2 * m ∧
      ∀ u : Finset ℝ, Disjoint u U →
        ∑ i ∈ u, (coord i (T (∑ l ∈ J, basisVec l))) ^ 2 ≤ (ε * (n : ℝ)) ^ 2 := by
  classical
  unfold Tight at ht
  choose! s hs using ht
  have hdis := disjoint_tests ha s fun j hj => (hs j hj).1
  let y := T (∑ l ∈ J, basisVec l)
  have hcoord (j : ℝ) (hj : j ∈ J) (i : ℝ) (hi : i ∈ s j) :
      coord i y = col T j i := single_coord T ha hj ((hs j hj).1 i hi)
  refine ⟨J.biUnion s, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, hj, hij⟩ := Finset.mem_biUnion.mp hi
    rw [hcoord j hj i hij]
    have hc : |col T j i| ≤ ‖T (basisVec j)‖ := by
      rw [← Real.norm_eq_abs]
      exact lp.norm_apply_le_norm (p := ⊤) (by simp) (T (basisVec j)).val (atom b i)
    refine hc.trans ((T.le_opNorm _).trans ?_)
    rw [basisVec, lp.norm_single (by norm_num), norm_one, mul_one]
  · rw [Finset.sum_biUnion hdis]
    calc
      _ ≤ ∑ _j ∈ J, (m : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [Finset.sum_congr rfl (fun i hi => congrArg abs (hcoord j hj i hi))]
        exact (hs j hj).2.1
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hJ, Nat.cast_pow]
  · intro u hu
    simp only [sum_energy T ha]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _j ∈ J, ε ^ 2 := Finset.sum_le_sum fun j hj =>
        (hs j hj).2.2 u (Disjoint.mono_right (Finset.subset_biUnion_of_mem s hj) hu)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hJ, Nat.cast_pow, mul_pow, mul_comm]

private lemma small_sum {b : Bool} (T : H →L[ℝ] space b) {ε : ℝ} (he : 0 < ε) :
    ∃ x : H, 0 < ‖x‖ ∧ ‖T x‖ ≤ (ε + ε) * ‖x‖ := by
  classical
  obtain ⟨m, hm⟩ := thin (energy_good T) (fun j => Tight (col T j) ε)
    (fun j hj => tight_of_energy (col T j) hj he)
  obtain ⟨n, k, hn, hk, hk1, hw⟩ := wide_gap b (((m : ℝ) + ‖T‖) / ε)
  obtain ⟨J, hJ, hsub, ha⟩ := separate T hm (n ^ 2)
  obtain ⟨U, hU, hsum, htail⟩ :=
    approximate_sum T n m (ε := ε) J hJ ha (fun j hj => (hsub hj).2)
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hkp : 0 < k := by linarith
  have hdiv : ((m : ℝ) + ‖T‖) / k ≤ ε := by
    rw [div_le_iff₀ hkp, mul_comm]
    exact ((div_lt_iff₀ he).mp hk).le
  let x := ∑ l ∈ J, basisVec l
  let z : V := fun i => coord i (T x)
  refine ⟨x, ?_, ?_⟩
  · rwa [show ‖x‖ = (n : ℝ) from norm_basis_sum J n hJ]
  rw [show ‖x‖ = (n : ℝ) from norm_basis_sum J n hJ, add_mul]
  change ‖(T x).val‖ ≤ _
  apply lp.norm_le_of_forall_le (by positivity)
  intro t
  rw [Real.norm_eq_abs, eval_coord]
  have hhead : |∑ i ∈ t.s ∩ U, t.d i * z i| ≤ ε * (n : ℝ) := by
    have hsum' : ∑ i ∈ t.s ∩ U, |z i| ≤ (n : ℝ) ^ 2 * m :=
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        (fun _ _ _ => abs_nonneg _)).trans hsum
    exact (gap_sum hp hkp (norm_nonneg T) hw t _ Finset.inter_subset_left z
      (fun i hi => hU i (Finset.mem_inter.mp hi).2) hsum').trans
        (mul_le_mul_of_nonneg_right hdiv hp.le)
  have hrest : |∑ i ∈ t.s \ U, t.d i * z i| ≤ ε * (n : ℝ) := by
    apply cauchy_bound _ _ _ (by positivity) _ (htail _ Finset.sdiff_disjoint)
    exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      (fun _ _ _ => sq_nonneg _)).trans t.unit
  rw [← Finset.sum_inter_add_sum_sdiff t.s U]
  exact (abs_add_le _ _).trans (add_le_add hhead hrest)

private lemma factor_no_copy (b : Bool) : ¬ ContainsCopy ℝ H (space b) := by
  rintro ⟨T, c, hc, hT⟩
  obtain ⟨x, hx, hsmall⟩ := small_sum T (show 0 < c / 3 by positivity)
  exact (not_lt.mpr ((hT x).trans hsmall))
    (mul_lt_mul_of_pos_right (by linarith : c / 3 + c / 3 < c) hx)

-- This also refutes stability for ordinary binary products.
private theorem binary_failure : ¬ BinaryStability := by
  intro h
  exact finite_of_binary h ℝ ℝ Bool (fun b => space b) factor_no_copy diagonal_copy

end
end OMA.Mo163210

open OMA.Mo163210

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_163210.main) := by
  intro h
  exact h ℝ ℝ Bool (fun b => space b) factor_no_copy diagonal_copy

