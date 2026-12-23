import OMAReductions.R_Margulis_conjecture_1_1_R1

-- Reduction Margulis.conjecture_1_1.R1.H1.R1 of step Margulis.conjecture_1_1.R1.H1
-- Credit: @para1lel

/-
# Reduction of Minimal Compact Diagonal Sets via Connected Positive Diagonal Flow and Stabilizer Rank

This reduction of `Margulis.conjecture_1_1.R1.H1` proves three unconditional theorems in
homogeneous dynamics on `SL(n, ℝ) / SL(n, ℤ)` (`n ≥ 3`) and splits the remaining open rigidity
problem cleanly by positive-diagonal stabilizer rank:

1. **Hausdorff Quotient (`t2_quotient_SL_Z`):**
   `SL(n, ℤ)` is a closed subgroup of `SL(n, ℝ)` (characterized entrywise by membership in the
   closed discrete set `range (Int.cast : ℤ → ℝ)`), so `SL(n, ℝ) ⧸ SL(n, ℤ)` is Hausdorff
   (`T2Space`), and every compact subset is closed.
2. **Connected Positive-Diagonal Reduction (`pos_diag_minimal_reduction`):**
   Every diagonal matrix `d ∈ D = diagonalSubgroup (Fin n) ℝ` factors uniquely as `d = s * p`
   with `s` in the finite `2^(n-1)` sign subgroup `S_±` (`s i i ∈ {1, -1}`) and `p` in the
   connected positive diagonal subgroup `D₀` (`∀ i, 0 < p i i`). By Zorn's lemma, every compact
   `D`-minimal subset `K` contains a compact `D₀`-minimal subset `K₀ ⊆ K`; whenever `K₀` is a
   single compact `D₀`-orbit `D₀ • y`, `D • y = ⋃_{s ∈ S_±} s • K₀` is a finite union of compact
   sets, hence closed, hence `K = closure (D • y) = D • y`.
3. **Full-Rank Stabilizer Compactness Criterion (`full_rank_stab_imp_compact_orbit`):**
   The traceless hyperplane `H_n = {v : Fin n → ℝ // ∑ i, v i = 0}` has real dimension `n - 1`
   and maps continuously and surjectively onto `D₀` via `v ↦ diag(exp ∘ v)`. Any `n - 1`
   log-linearly-independent positive-diagonal stabilizers `d : Fin (n - 1) → D` of `y ∈ K₀`
   form a basis of `H_n`, so reducing coordinates modulo `ℤ` exhibits `D₀ • y` as the continuous
   image of the compact fundamental parallelepiped `[0, 1]^(n - 1)`, forcing `D₀ • y` to be
   compact and closed.

What remains splits orthogonally into two strictly-implied hypotheses on compact minimal
`D₀`-invariant subsets `K₀ ⊆ SL(n, ℝ) ⧸ SL(n, ℤ)` (`n ≥ 3`):
- `H1`: existence of at least one nontrivial positive-diagonal stabilizer (`rank ≥ 1`),
  ruling out totally aperiodic minimal sets;
- `H2`: stabilizer rank upgrade from `rank ≥ 1` to full rank `n - 1` (`n - 1` log-linearly-
  independent positive-diagonal stabilizers).
-/

namespace OMA.R_Margulis_conjecture_1_1_R1_H1_R1

open Matrix SpecialLinearGroup
open scoped MatrixGroups

/- ### Section 1: Closedness of `SL(n, ℤ)` and Hausdorffness of `SL(n, ℝ) ⧸ SL(n, ℤ)` -/

private lemma isClosed_SL_Z (n : ℕ) :
    IsClosed ((Subgroup.map (map (Int.castRingHom ℝ)) ⊤ : Subgroup SL(n, ℝ)) : Set SL(n, ℝ)) := by
  have heq :
      ((Subgroup.map (map (Int.castRingHom ℝ)) ⊤ : Subgroup SL(n, ℝ)) : Set SL(n, ℝ)) =
        ⋂ (i : Fin n) (j : Fin n),
          (fun g : SL(n, ℝ) => g.1 i j) ⁻¹' Set.range (Int.cast : ℤ → ℝ) := by
    ext g
    simp only [SetLike.mem_coe, Subgroup.mem_map, Subgroup.mem_top, true_and, Set.mem_iInter,
      Set.mem_preimage, Set.mem_range]
    constructor
    · rintro ⟨m, rfl⟩ i j
      exact ⟨m.1 i j, rfl⟩
    · intro h
      choose m hm using h
      let M : Matrix (Fin n) (Fin n) ℤ := m
      have hmap : Matrix.map M (Int.castRingHom ℝ) = g.1 := by
        ext i j
        exact hm i j
      have hdet : M.det = 1 := by
        apply Int.cast_injective (α := ℝ)
        calc ((M.det : ℤ) : ℝ) = (Int.castRingHom ℝ) M.det := rfl
          _ = (Matrix.map M (Int.castRingHom ℝ)).det := RingHom.map_det (Int.castRingHom ℝ) M
          _ = g.1.det := by rw [hmap]
          _ = 1 := g.2
          _ = ((1 : ℤ) : ℝ) := by norm_num
      refine ⟨⟨M, hdet⟩, ?_⟩
      ext i j
      exact hm i j
  rw [heq]
  refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
  have hcont : Continuous (fun g : SL(n, ℝ) => g.1 i j) :=
    (_root_.continuous_apply j).comp ((_root_.continuous_apply i).comp continuous_subtype_val)
  exact Int.isClosedEmbedding_coe_real.isClosed_range.preimage hcont

private lemma t2_quotient_SL_Z (n : ℕ) :
    T2Space (SL(n, ℝ) ⧸ Subgroup.map (map (Int.castRingHom ℝ)) ⊤) := by
  have : IsClosed ((Subgroup.map (map (Int.castRingHom ℝ)) ⊤ : Subgroup SL(n, ℝ)) : Set SL(n, ℝ)) :=
    isClosed_SL_Z n
  exact QuotientGroup.instT2Space

/- ### Section 2: Diagonal structure and positive-diagonal factorization -/

private lemma diag_eq_diagonal {n : ℕ} (d : diagonalSubgroup (Fin n) ℝ) :
    d.1.1 = Matrix.diagonal (fun i => d.1.1 i i) := by
  obtain ⟨u, _, hu⟩ := d.2
  have hmat : d.1.1 = Matrix.diagonal (fun i => (u i : ℝ)) := by
    have h1 := congrArg (fun x : GL (Fin n) ℝ => (x : Matrix (Fin n) (Fin n) ℝ)) hu
    simpa [Matrix.GeneralLinearGroup.diagonalHom] using h1.symm
  rw [hmat]
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.diagonal_apply_ne _ hij]

private lemma diag_off_eq_zero {n : ℕ} (d : diagonalSubgroup (Fin n) ℝ) {i j : Fin n} (h : i ≠ j) :
    d.1.1 i j = 0 := by
  rw [diag_eq_diagonal d, Matrix.diagonal_apply_ne _ h]

private lemma diag_mul_apply {n : ℕ} (a b : diagonalSubgroup (Fin n) ℝ) (i : Fin n) :
    (a * b).1.1 i i = a.1.1 i i * b.1.1 i i := by
  change (a.1.1 * b.1.1) i i = a.1.1 i i * b.1.1 i i
  conv_lhs => rw [diag_eq_diagonal a, diag_eq_diagonal b]
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq]

private lemma diag_inv_apply {n : ℕ} (a : diagonalSubgroup (Fin n) ℝ) (i : Fin n) :
    (a⁻¹).1.1 i i = (a.1.1 i i)⁻¹ := by
  have hmul : a.1.1 i i * (a⁻¹).1.1 i i = 1 := by
    rw [← diag_mul_apply a a⁻¹ i, mul_inv_cancel]
    simp
  exact eq_inv_of_mul_eq_one_right hmul

private lemma diag_zpow_apply {n : ℕ} (a : diagonalSubgroup (Fin n) ℝ) (k : ℤ) (i : Fin n) :
    (a ^ k).1.1 i i = (a.1.1 i i) ^ k := by
  have hne : a.1.1 i i ≠ 0 := by
    intro h0
    have hdet : ∏ j : Fin n, a.1.1 j j = 1 := by
      rw [← Matrix.det_diagonal, ← diag_eq_diagonal a]
      exact a.1.2
    have hzero : ∏ j : Fin n, a.1.1 j j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) h0
    linarith
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [zpow_add_one₀ hne, ← ih, _root_.zpow_add, zpow_one, diag_mul_apply]
  | pred m ih =>
    rw [zpow_sub_one₀ hne, ← ih, _root_.zpow_sub, zpow_one, diag_mul_apply, diag_inv_apply]

private lemma diag_prod_eq_one {n : ℕ} (d : diagonalSubgroup (Fin n) ℝ) :
    ∏ i : Fin n, d.1.1 i i = 1 := by
  rw [← Matrix.det_diagonal, ← diag_eq_diagonal d]
  exact d.1.2

private lemma diag_entry_ne_zero {n : ℕ} (d : diagonalSubgroup (Fin n) ℝ) (i : Fin n) :
    d.1.1 i i ≠ 0 := by
  intro h0
  have h1 := diag_prod_eq_one d
  have h2 : ∏ j : Fin n, d.1.1 j j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
  linarith

private lemma diag_ext {n : ℕ} {a b : diagonalSubgroup (Fin n) ℝ}
    (h : ∀ i, a.1.1 i i = b.1.1 i i) : a = b := by
  apply Subtype.ext
  apply Subtype.ext
  rw [diag_eq_diagonal a, diag_eq_diagonal b]
  congr 1
  ext i
  exact h i

private def mkDiag {n : ℕ} (f : Fin n → ℝ) (hprod : ∏ i : Fin n, f i = 1) :
    diagonalSubgroup (Fin n) ℝ :=
  have hne : ∀ i, f i ≠ 0 := fun i hi => by
    have : ∏ j : Fin n, f j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
    linarith
  have hdet : (Matrix.diagonal f).det = 1 := by rw [Matrix.det_diagonal, hprod]
  ⟨⟨Matrix.diagonal f, hdet⟩, by
    refine ⟨fun i => Units.mk0 (f i) (hne i), trivial, ?_⟩
    apply Units.ext
    ext i j
    simp [Matrix.GeneralLinearGroup.diagonalHom, SpecialLinearGroup.toGL]⟩

private lemma mkDiag_apply {n : ℕ} (f : Fin n → ℝ) (hprod : ∏ i : Fin n, f i = 1) (i : Fin n) :
    (mkDiag f hprod).1.1 i i = f i := by
  simp [mkDiag]

private lemma sign_pos_factor {n : ℕ} (d : diagonalSubgroup (Fin n) ℝ) :
    ∃ (s : diagonalSubgroup (Fin n) ℝ) (p : diagonalSubgroup (Fin n) ℝ),
      (∀ i, s.1.1 i i = 1 ∨ s.1.1 i i = -1) ∧
      (∀ i, 0 < p.1.1 i i) ∧
      d = s * p := by
  let sf : Fin n → ℝ := fun i => if 0 < d.1.1 i i then 1 else -1
  let pf : Fin n → ℝ := fun i => |d.1.1 i i|
  have hmul_pt : ∀ i, sf i * pf i = d.1.1 i i := by
    intro i
    dsimp only [sf, pf]
    split_ifs with h
    · rw [one_mul, abs_of_pos h]
    · rw [abs_of_nonpos (not_lt.mp h)]; ring
  have hp_prod : ∏ i : Fin n, pf i = 1 := by
    calc ∏ i : Fin n, |d.1.1 i i| = |∏ i : Fin n, d.1.1 i i| := (Finset.abs_prod _ _).symm
      _ = |(1 : ℝ)| := by rw [diag_prod_eq_one d]
      _ = 1 := abs_one
  have hs_prod : ∏ i : Fin n, sf i = 1 := by
    have h1 : (∏ i : Fin n, sf i) * (∏ i : Fin n, pf i) = 1 := by
      rw [← Finset.prod_mul_distrib]
      simpa [hmul_pt] using diag_prod_eq_one d
    rw [hp_prod, mul_one] at h1
    exact h1
  refine ⟨mkDiag sf hs_prod, mkDiag pf hp_prod, ?_, ?_, ?_⟩
  · intro i
    rw [mkDiag_apply]
    dsimp only [sf]
    split_ifs <;> simp
  · intro i
    rw [mkDiag_apply]
    exact abs_pos.mpr (diag_entry_ne_zero d i)
  · apply diag_ext
    intro i
    rw [diag_mul_apply, mkDiag_apply, mkDiag_apply, hmul_pt i]

private lemma finite_sign_set (n : ℕ) :
    ({s : diagonalSubgroup (Fin n) ℝ | ∀ i, s.1.1 i i = 1 ∨ s.1.1 i i = -1}).Finite := by
  let enc : diagonalSubgroup (Fin n) ℝ → (Fin n → Bool) := fun s i => decide (0 < s.1.1 i i)
  refine Set.Finite.of_finite_image (f := enc) (Set.toFinite _) ?_
  intro s₁ hs₁ s₂ hs₂ heq
  apply diag_ext
  intro i
  have hi : decide (0 < s₁.1.1 i i) = decide (0 < s₂.1.1 i i) := congrFun heq i
  rcases hs₁ i with h1 | h1 <;> rcases hs₂ i with h2 | h2
  · rw [h1, h2]
  · rw [h1, h2] at hi; norm_num at hi
  · rw [h1, h2] at hi; norm_num at hi
  · rw [h1, h2]

/- ### Section 3: Traceless hyperplane, `expDiag`, and fundamental-parallelepiped compactness -/

private def sumLin (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun := fun v => ∑ i : Fin n, v i
  map_add' := fun v w => Finset.sum_add_distrib
  map_smul' := fun r v => by simp [Finset.mul_sum]

private lemma finrank_ker_sumLin {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℝ (LinearMap.ker (sumLin n)) = n - 1 := by
  have hsurj : Function.Surjective (sumLin n) := by
    intro r
    refine ⟨Pi.single ⟨0, by omega⟩ r, ?_⟩
    simp [sumLin]
  have hrange : LinearMap.range (sumLin n) = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrn := LinearMap.finrank_range_add_finrank_ker (sumLin n)
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_pi, Fintype.card_fin] at hrn
  omega

private noncomputable def expDiag {n : ℕ} (v : LinearMap.ker (sumLin n)) :
    diagonalSubgroup (Fin n) ℝ :=
  mkDiag (fun i => Real.exp (v.1 i)) (by
    rw [← Real.exp_sum]
    have h0 : ∑ i : Fin n, v.1 i = 0 := v.2
    rw [h0, Real.exp_zero])

private lemma expDiag_apply {n : ℕ} (v : LinearMap.ker (sumLin n)) (i : Fin n) :
    (expDiag v).1.1 i i = Real.exp (v.1 i) :=
  mkDiag_apply _ _ i

private lemma expDiag_pos {n : ℕ} (v : LinearMap.ker (sumLin n)) (i : Fin n) :
    0 < (expDiag v).1.1 i i := by
  rw [expDiag_apply]
  exact Real.exp_pos _

private lemma expDiag_add {n : ℕ} (v w : LinearMap.ker (sumLin n)) :
    expDiag (v + w) = expDiag v * expDiag w := by
  apply diag_ext
  intro i
  rw [diag_mul_apply, expDiag_apply, expDiag_apply, expDiag_apply]
  exact Real.exp_add (v.1 i) (w.1 i)

private lemma expDiag_zero {n : ℕ} : expDiag (0 : LinearMap.ker (sumLin n)) = 1 := by
  apply diag_ext
  intro i
  rw [expDiag_apply]
  simp

private lemma exp_int_mul_eq_zpow (k : ℤ) (x : ℝ) : Real.exp ((k : ℝ) * x) = (Real.exp x) ^ k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    push_cast at ih ⊢
    rw [add_mul, one_mul, Real.exp_add, ih, zpow_add_one₀ (Real.exp_pos x).ne']
  | pred m ih =>
    push_cast at ih ⊢
    rw [sub_mul, one_mul, Real.exp_sub, ih, zpow_sub_one₀ (Real.exp_pos x).ne', div_eq_mul_inv]

private lemma expDiag_int_smul {n : ℕ} (k : ℤ) (v : LinearMap.ker (sumLin n)) :
    expDiag ((k : ℝ) • v) = (expDiag v) ^ k := by
  apply diag_ext
  intro i
  rw [diag_zpow_apply, expDiag_apply, expDiag_apply]
  exact exp_int_mul_eq_zpow k (v.1 i)

private lemma expDiag_log_eq {n : ℕ} (a : diagonalSubgroup (Fin n) ℝ)
    (hpos : ∀ i, 0 < a.1.1 i i) :
    ∃ v : LinearMap.ker (sumLin n), expDiag v = a := by
  have hsum : ∑ i : Fin n, Real.log (a.1.1 i i) = 0 := by
    rw [← Real.log_prod (fun i _ => (hpos i).ne'), diag_prod_eq_one a, Real.log_one]
  refine ⟨⟨fun i => Real.log (a.1.1 i i), hsum⟩, ?_⟩
  apply diag_ext
  intro i
  rw [expDiag_apply]
  exact Real.exp_log (hpos i)

private lemma continuous_expDiag_val (n : ℕ) :
    Continuous (fun v : LinearMap.ker (sumLin n) => (expDiag v).1) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun i => continuous_pi fun j => ?_
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq]
    exact Real.continuous_exp.comp ((_root_.continuous_apply i).comp continuous_subtype_val)
  · simp only [Matrix.diagonal_apply_ne _ hij]
    exact continuous_const

private lemma expDiag_int_sum_smul_eq {n m : ℕ} {Γ : Subgroup SL(n, ℝ)} {y : SL(n, ℝ) ⧸ Γ}
    (w : Fin m → LinearMap.ker (sumLin n))
    (hfix : ∀ j, expDiag (w j) • y = y) (k : Fin m → ℤ) :
    expDiag (∑ j : Fin m, (k j : ℝ) • w j) • y = y := by
  have hfix_zpow : ∀ (j : Fin m) (r : ℤ), (expDiag (w j) ^ r) • y = y := by
    intro j r
    induction r using Int.induction_on with
    | zero => simp
    | succ a ih =>
      rw [_root_.zpow_add, zpow_one, mul_smul, hfix j, ih]
    | pred a ih =>
      rw [_root_.zpow_sub, zpow_one, mul_smul]
      have hinv : (expDiag (w j))⁻¹ • y = y := by
        calc (expDiag (w j))⁻¹ • y = (expDiag (w j))⁻¹ • (expDiag (w j) • y) := by rw [hfix j]
          _ = y := inv_smul_smul (expDiag (w j)) y
      rw [hinv, ih]
  suffices ∀ s : Finset (Fin m), expDiag (∑ j ∈ s, (k j : ℝ) • w j) • y = y from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [expDiag_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, expDiag_add, mul_smul, ih, expDiag_int_smul, hfix_zpow a (k a)]

private lemma full_rank_stab_imp_compact_posOrbit {n : ℕ} (hn : 3 ≤ n)
    {y : SL(n, ℝ) ⧸ Subgroup.map (map (Int.castRingHom ℝ)) ⊤}
    (d : Fin (n - 1) → diagonalSubgroup (Fin n) ℝ)
    (hpos : ∀ j i, 0 < (d j).1.1 i i)
    (hli : LinearIndependent ℝ (fun j i => Real.log ((d j).1.1 i i)))
    (hfix : ∀ j, d j • y = y) :
    IsCompact {z | ∃ a : diagonalSubgroup (Fin n) ℝ, (∀ i, 0 < a.1.1 i i) ∧ a • y = z} := by
  let H := LinearMap.ker (sumLin n)
  have hmem : ∀ j : Fin (n - 1), (fun i => Real.log ((d j).1.1 i i)) ∈ H := by
    intro j
    change ∑ i : Fin n, Real.log ((d j).1.1 i i) = 0
    rw [← Real.log_prod (fun i _ => (hpos j i).ne'), diag_prod_eq_one (d j), Real.log_one]
  let w : Fin (n - 1) → H := fun j => ⟨fun i => Real.log ((d j).1.1 i i), hmem j⟩
  have hw_exp : ∀ j, expDiag (w j) = d j := by
    intro j
    apply diag_ext
    intro i
    rw [expDiag_apply]
    exact Real.exp_log (hpos j i)
  have hw_li : LinearIndependent ℝ w :=
    LinearIndependent.of_comp H.subtype hli
  have hcard : Fintype.card (Fin (n - 1)) = Module.finrank ℝ H := by
    rw [Fintype.card_fin, finrank_ker_sumLin (by omega)]
  have : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  let b : Module.Basis (Fin (n - 1)) ℝ H := basisOfLinearIndependentOfCardEqFinrank hw_li hcard
  have hb_eq : ∀ j, b j = w j := fun j => by
    simp [b]
  let cube : Set (Fin (n - 1) → ℝ) := Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1
  have hcube_comp : IsCompact cube := isCompact_univ_pi fun _ => isCompact_Icc
  let Φ : (Fin (n - 1) → ℝ) → SL(n, ℝ) ⧸ Subgroup.map (map (Int.castRingHom ℝ)) ⊤ :=
    fun t => (expDiag (∑ j : Fin (n - 1), t j • w j)).1 • y
  have hΦ_cont : Continuous Φ := by
    have hlin : Continuous (fun t : Fin (n - 1) → ℝ => ∑ j : Fin (n - 1), t j • w j) :=
      continuous_finsetSum Finset.univ fun j _ => (_root_.continuous_apply j).smul continuous_const
    have hexp : Continuous (fun t : Fin (n - 1) → ℝ => (expDiag (∑ j : Fin (n - 1), t j • w j)).1) :=
      (continuous_expDiag_val n).comp hlin
    exact hexp.smul continuous_const
  have himg : Φ '' cube =
      {z | ∃ a : diagonalSubgroup (Fin n) ℝ, (∀ i, 0 < a.1.1 i i) ∧ a • y = z} := by
    ext z
    constructor
    · rintro ⟨t, _, rfl⟩
      exact ⟨expDiag (∑ j : Fin (n - 1), t j • w j), expDiag_pos _, rfl⟩
    · rintro ⟨a, ha_pos, rfl⟩
      obtain ⟨u, rfl⟩ := expDiag_log_eq a ha_pos
      let c : Fin (n - 1) → ℝ := b.repr u
      let t : Fin (n - 1) → ℝ := fun j => Int.fract (c j)
      let k : Fin (n - 1) → ℤ := fun j => ⌊c j⌋
      have ht_mem : t ∈ cube := fun j _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      refine ⟨t, ht_mem, ?_⟩
      have hu_eq : u = (∑ j : Fin (n - 1), t j • w j) + ∑ j : Fin (n - 1), (k j : ℝ) • w j := by
        calc u = ∑ j : Fin (n - 1), c j • b j := (b.sum_repr u).symm
          _ = ∑ j : Fin (n - 1), (t j + (k j : ℝ)) • w j := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [hb_eq j, add_comm, Int.floor_add_fract (c j)]
          _ = ∑ j : Fin (n - 1), (t j • w j + (k j : ℝ) • w j) :=
              Finset.sum_congr rfl fun j _ => add_smul _ _ _
          _ = (∑ j : Fin (n - 1), t j • w j) + ∑ j : Fin (n - 1), (k j : ℝ) • w j :=
              Finset.sum_add_distrib
      have hfix_w : ∀ j, expDiag (w j) • y = y := fun j => by rw [hw_exp j]; exact hfix j
      change (expDiag (∑ j : Fin (n - 1), t j • w j)) • y = expDiag u • y
      rw [hu_eq, expDiag_add, mul_smul, expDiag_int_sum_smul_eq w hfix_w k]
  rw [← himg]
  exact hcube_comp.image hΦ_cont

/- ### Section 4: Zorn extraction of compact `D₀`-minimal subset and transfer to `D`-orbit -/

private lemma exists_posDiag_minimal {n : ℕ}
    {K : Set (SL(n, ℝ) ⧸ Subgroup.map (map (Int.castRingHom ℝ)) ⊤)}
    (hKne : K.Nonempty) (hKcomp : IsCompact K)
    (hKinv : ∀ d : diagonalSubgroup (Fin n) ℝ, ∀ x ∈ K, d • x ∈ K) :
    ∃ K₀ : Set (SL(n, ℝ) ⧸ Subgroup.map (map (Int.castRingHom ℝ)) ⊤),
      K₀ ⊆ K ∧ K₀.Nonempty ∧ IsCompact K₀ ∧
      (∀ d : diagonalSubgroup (Fin n) ℝ, (∀ i, 0 < d.1.1 i i) → ∀ x ∈ K₀, d • x ∈ K₀) ∧
      (∀ y ∈ K₀, closure {z | ∃ d : diagonalSubgroup (Fin n) ℝ,
        (∀ i, 0 < d.1.1 i i) ∧ d • y = z} = K₀) := by
  have : T2Space (SL(n, ℝ) ⧸ Subgroup.map (map (Int.castRingHom ℝ)) ⊤) := t2_quotient_SL_Z n
  let Γ : Subgroup SL(n, ℝ) := Subgroup.map (map (Int.castRingHom ℝ)) ⊤
  let posOrb : (SL(n, ℝ) ⧸ Γ) → Set (SL(n, ℝ) ⧸ Γ) := fun y =>
    {z | ∃ d : diagonalSubgroup (Fin n) ℝ, (∀ i, 0 < d.1.1 i i) ∧ d • y = z}
  have hmaps : ∀ (d : diagonalSubgroup (Fin n) ℝ), (∀ i, 0 < d.1.1 i i) →
      ∀ y : SL(n, ℝ) ⧸ Γ, Set.MapsTo (fun z => (d : SL(n, ℝ)) • z) (posOrb y) (posOrb y) := by
    rintro d hd y z ⟨e, he, rfl⟩
    refine ⟨d * e, fun i => ?_, mul_smul (d : SL(n, ℝ)) (e : SL(n, ℝ)) y⟩
    rw [diag_mul_apply]
    exact mul_pos (hd i) (he i)
  let S : Set (Set (SL(n, ℝ) ⧸ Γ)) :=
    {M | M.Nonempty ∧ IsClosed M ∧ M ⊆ K ∧
      ∀ d : diagonalSubgroup (Fin n) ℝ, (∀ i, 0 < d.1.1 i i) → ∀ x ∈ M, d • x ∈ M}
  have hK_in : K ∈ S :=
    ⟨hKne, hKcomp.isClosed, Set.Subset.rfl, fun d _ x hx => hKinv d x hx⟩
  have hzorn : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ lb ∈ S, ∀ s ∈ c, lb ⊆ s := by
    intro c hcS hchain hc_ne
    refine ⟨⋂₀ c, ⟨?_, ?_, ?_, ?_⟩, fun s hs => Set.sInter_subset_of_mem hs⟩
    · have : Nonempty c := hc_ne.to_subtype
      refine IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
        ?_ (fun U hU => (hcS hU).1) ?_ (fun U hU => (hcS hU).2.1)
      · intro U hU V hV
        by_cases hUV : U = V
        · subst hUV; exact ⟨U, hU, Set.Subset.rfl, Set.Subset.rfl⟩
        · rcases hchain hU hV hUV with h | h
          · exact ⟨U, hU, Set.Subset.rfl, h⟩
          · exact ⟨V, hV, h, Set.Subset.rfl⟩
      · intro U hU
        exact hKcomp.of_isClosed_subset (hcS hU).2.1 (hcS hU).2.2.1
    · exact isClosed_sInter fun U hU => (hcS hU).2.1
    · obtain ⟨U₀, hU₀⟩ := hc_ne
      exact (Set.sInter_subset_of_mem hU₀).trans (hcS hU₀).2.2.1
    · intro d hd x hx
      rw [Set.mem_sInter] at hx ⊢
      intro U hU
      exact (hcS hU).2.2.2 d hd x (hx U hU)
  obtain ⟨K₀, hK₀K, hK₀_min⟩ := zorn_superset_nonempty S hzorn K hK_in
  obtain ⟨hK₀ne, hK₀cl, _, hK₀inv⟩ := hK₀_min.prop
  have hK₀comp : IsCompact K₀ := hKcomp.of_isClosed_subset hK₀cl hK₀K
  refine ⟨K₀, hK₀K, hK₀ne, hK₀comp, hK₀inv, fun y hy => ?_⟩
  have hsub : closure (posOrb y) ⊆ K₀ := by
    refine closure_minimal ?_ hK₀cl
    rintro z ⟨d, hd, rfl⟩
    exact hK₀inv d hd y hy
  have hy_in : y ∈ posOrb y := ⟨1, fun i => by simp, one_smul _ y⟩
  have hin : closure (posOrb y) ∈ S :=
    ⟨⟨y, subset_closure hy_in⟩, isClosed_closure, hsub.trans hK₀K,
      fun d hd x hx => (hmaps d hd y).closure (continuous_const_smul (d : SL(n, ℝ))) hx⟩
  exact Set.Subset.antisymm hsub (hK₀_min.le_of_le hin hsub)

private lemma compact_posOrbit_imp_closed_orbit {n : ℕ}
    {y : SL(n, ℝ) ⧸ Subgroup.map (map (Int.castRingHom ℝ)) ⊤}
    (hcomp : IsCompact {z | ∃ a : diagonalSubgroup (Fin n) ℝ, (∀ i, 0 < a.1.1 i i) ∧ a • y = z}) :
    IsClosed (MulAction.orbit (diagonalSubgroup (Fin n) ℝ) y) := by
  have : T2Space (SL(n, ℝ) ⧸ Subgroup.map (map (Int.castRingHom ℝ)) ⊤) := t2_quotient_SL_Z n
  let P : Set (SL(n, ℝ) ⧸ Subgroup.map (map (Int.castRingHom ℝ)) ⊤) :=
    {z | ∃ a : diagonalSubgroup (Fin n) ℝ, (∀ i, 0 < a.1.1 i i) ∧ a • y = z}
  let signs : Set (diagonalSubgroup (Fin n) ℝ) :=
    {s | ∀ i, s.1.1 i i = 1 ∨ s.1.1 i i = -1}
  have horb : MulAction.orbit (diagonalSubgroup (Fin n) ℝ) y =
      ⋃ s ∈ signs, (fun z => (s : SL(n, ℝ)) • z) '' P := by
    ext z
    simp only [MulAction.mem_orbit_iff, Set.mem_iUnion, Set.mem_image, P, signs]
    constructor
    · rintro ⟨d, rfl⟩
      obtain ⟨s, p, hs, hp, rfl⟩ := sign_pos_factor d
      exact ⟨s, hs, p • y, ⟨p, hp, rfl⟩, (mul_smul (s : SL(n, ℝ)) (p : SL(n, ℝ)) y).symm⟩
    · rintro ⟨s, _, _, ⟨p, _, rfl⟩, rfl⟩
      exact ⟨s * p, mul_smul (s : SL(n, ℝ)) (p : SL(n, ℝ)) y⟩
  rw [horb]
  refine Set.Finite.isClosed_biUnion (finite_sign_set n) fun s _ => ?_
  exact (hcomp.image (continuous_const_smul (s : SL(n, ℝ)))).isClosed

/- ### Section 5: Main hypotheses and reduction theorem -/

/-- Every nonempty compact minimal positive-diagonal-invariant subset of `SL(n, ℝ) / SL(n, ℤ)`
(`n ≥ 3`) contains a point with a nontrivial positive-diagonal stabilizer element. -/
def H1 : Prop :=
  ∀ {n : ℕ}, 3 ≤ n →
    ∀ K : Set (SL(n, ℝ) ⧸ Subgroup.map (map (Int.castRingHom ℝ)) ⊤),
      K.Nonempty → IsCompact K →
      (∀ d : diagonalSubgroup (Fin n) ℝ, (∀ i, 0 < d.1.1 i i) → ∀ x ∈ K, d • x ∈ K) →
      (∀ y ∈ K, closure {z | ∃ d : diagonalSubgroup (Fin n) ℝ,
        (∀ i, 0 < d.1.1 i i) ∧ d • y = z} = K) →
      ∃ y ∈ K, ∃ d : diagonalSubgroup (Fin n) ℝ,
        (∀ i, 0 < d.1.1 i i) ∧ d ≠ 1 ∧ d • y = y

/-- Stabilizer rank upgrade: every nonempty compact minimal positive-diagonal-invariant subset
of `SL(n, ℝ) / SL(n, ℤ)` (`n ≥ 3`) containing a point with a nontrivial positive-diagonal
stabilizer contains a point with `n - 1` log-linearly-independent positive-diagonal stabilizers. -/
def H2 : Prop :=
  ∀ {n : ℕ}, 3 ≤ n →
    ∀ K : Set (SL(n, ℝ) ⧸ Subgroup.map (map (Int.castRingHom ℝ)) ⊤),
      K.Nonempty → IsCompact K →
      (∀ d : diagonalSubgroup (Fin n) ℝ, (∀ i, 0 < d.1.1 i i) → ∀ x ∈ K, d • x ∈ K) →
      (∀ y ∈ K, closure {z | ∃ d : diagonalSubgroup (Fin n) ℝ,
        (∀ i, 0 < d.1.1 i i) ∧ d • y = z} = K) →
      (∃ y₀ ∈ K, ∃ d₀ : diagonalSubgroup (Fin n) ℝ,
        (∀ i, 0 < d₀.1.1 i i) ∧ d₀ ≠ 1 ∧ d₀ • y₀ = y₀) →
      ∃ y ∈ K, ∃ d : Fin (n - 1) → diagonalSubgroup (Fin n) ℝ,
        (∀ j i, 0 < (d j).1.1 i i) ∧
        LinearIndependent ℝ (fun j i => Real.log ((d j).1.1 i i)) ∧
        ∀ j, d j • y = y

theorem main : H1 → H2 → OMA.R_Margulis_conjecture_1_1_R1.H1 := by
  intro h1 h2 n hn K hKne hKcomp hKinv hKmin
  obtain ⟨K₀, hK₀K, hK₀ne, hK₀comp, hK₀inv, hK₀min⟩ :=
    exists_posDiag_minimal hKne hKcomp hKinv
  have hrank1 := h1 hn K₀ hK₀ne hK₀comp hK₀inv hK₀min
  obtain ⟨y, hyK₀, d, hd_pos, hd_li, hd_fix⟩ :=
    h2 hn K₀ hK₀ne hK₀comp hK₀inv hK₀min hrank1
  have hpos_comp := full_rank_stab_imp_compact_posOrbit hn d hd_pos hd_li hd_fix
  have horb_cl := compact_posOrbit_imp_closed_orbit hpos_comp
  refine ⟨y, hK₀K hyK₀, ?_⟩
  rw [← hKmin y (hK₀K hyK₀), horb_cl.closure_eq]

end OMA.R_Margulis_conjecture_1_1_R1_H1_R1
