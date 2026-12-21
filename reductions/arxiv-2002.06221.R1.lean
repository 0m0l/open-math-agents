-- Credit: @dynamicwebpaige
import OMAStatements.S_arxiv_2002_06221

/-!
# Dirichlet Regime and Dimension Reduction for Alvey (arXiv:2002.06221)

Reduction of `OMA.S_arxiv_2002_06221.main` (the Khintchine divergence conjecture on
positive-dimensional affine subspaces `L ⊆ ℝ^d`, Daniel C. Alvey, arXiv:2002.06221).

We first prove unconditionally (`dirichlet_regime`) that for every ambient dimension `d ≥ 1`,
every positive-dimensional affine subspace `L ⊆ ℝ^d`, and every positive approximation function
`ψ : ℕ+ → ℝ` satisfying `∀ᶠ q, (q : ℝ) ^ (-1 / (d : ℝ)) ≤ ψ q` (the simultaneous Dirichlet
regime), every point `x : EuclideanSpace ℝ (Fin d)` is simultaneously `ψ`-approximable.
Consequently the exceptional set `{x ∈ L | ¬ Approximable ψ x}` is empty and has Hausdorff
measure `0`.

We then split the remaining problem into two hypotheses:
* `H1`: ambient dimension `d = 1` (the classical 1924 Khintchine divergence theorem for all
  positive antitone `ψ : ℕ+ → ℝ` with `¬ Summable ψ`).
* `H2`: higher ambient dimensions `2 ≤ d` outside the simultaneous Dirichlet regime
  (`¬ ∀ᶠ q, (q : ℝ) ^ (-1 / (d : ℝ)) ≤ ψ q`), capturing the genuine open higher-dimensional
  conjecture on affine subspaces.
-/

namespace OMA.R_arxiv_2002_06221_R1

open Filter MeasureTheory
open OMA.S_arxiv_2002_06221 (Approximable)

/-- Simultaneous Dirichlet pigeonhole principle: for any `d ≥ 1`, any `x : EuclideanSpace ℝ (Fin d)`,
and any `N ≥ 1`, there exist `q : ℕ+` with `q ≤ N ^ d` and `p : Fin d → ℤ` such that
`|q * x i - p i| < 1 / N` for every coordinate `i`. -/
private lemma dirichlet_pigeonhole {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    {N : ℕ} (hN : 0 < N) :
    ∃ q : ℕ+, (q : ℕ) ≤ N ^ d ∧
      ∃ p : Fin d → ℤ, ∀ i : Fin d, |((q : ℕ) : ℝ) * x i - (p i : ℝ)| < 1 / (N : ℝ) := by
  have hNreal : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let box : Fin (N ^ d + 1) → (Fin d → Fin N) := fun k i =>
    ⟨⌊(N : ℝ) * Int.fract ((k.val : ℝ) * x i)⌋₊, by
      rw [Nat.floor_lt (mul_nonneg (Nat.cast_nonneg N) (Int.fract_nonneg _))]
      calc
        (N : ℝ) * Int.fract ((k.val : ℝ) * x i) < (N : ℝ) * 1 :=
          mul_lt_mul_of_pos_left (Int.fract_lt_one _) hNreal
        _ = (N : ℝ) := mul_one _⟩
  have hcard : Fintype.card (Fin d → Fin N) < Fintype.card (Fin (N ^ d + 1)) := by
    simp
  obtain ⟨k₁, k₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt box hcard
  have hval_ne : k₁.val ≠ k₂.val := fun h => hne (Fin.ext h)
  wlog hlt : k₁.val < k₂.val generalizing k₁ k₂
  · exact this k₂ k₁ hne.symm heq.symm hval_ne.symm
      (lt_of_le_of_ne (not_lt.mp hlt) hval_ne.symm)
  let q : ℕ+ := ⟨k₂.val - k₁.val, Nat.sub_pos_of_lt hlt⟩
  have hq_le : (q : ℕ) ≤ N ^ d := by
    have hk₂ : k₂.val ≤ N ^ d := Nat.lt_succ_iff.mp k₂.isLt
    exact Nat.le_trans (Nat.sub_le _ _) hk₂
  refine ⟨q, hq_le, fun i => ⌊(k₂.val : ℝ) * x i⌋ - ⌊(k₁.val : ℝ) * x i⌋, fun i => ?_⟩
  have hbox_i : ⌊(N : ℝ) * Int.fract ((k₁.val : ℝ) * x i)⌋₊ =
      ⌊(N : ℝ) * Int.fract ((k₂.val : ℝ) * x i)⌋₊ :=
    congrArg Fin.val (congrFun heq i)
  set m : ℕ := ⌊(N : ℝ) * Int.fract ((k₁.val : ℝ) * x i)⌋₊
  have hu_lo : (m : ℝ) ≤ (N : ℝ) * Int.fract ((k₁.val : ℝ) * x i) :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (Int.fract_nonneg _))
  have hu_hi : (N : ℝ) * Int.fract ((k₁.val : ℝ) * x i) < (m : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hv_lo : (m : ℝ) ≤ (N : ℝ) * Int.fract ((k₂.val : ℝ) * x i) := by
    rw [hbox_i]
    exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (Int.fract_nonneg _))
  have hv_hi : (N : ℝ) * Int.fract ((k₂.val : ℝ) * x i) < (m : ℝ) + 1 := by
    rw [hbox_i]
    exact Nat.lt_floor_add_one _
  have hdiff : |(N : ℝ) * Int.fract ((k₂.val : ℝ) * x i) -
      (N : ℝ) * Int.fract ((k₁.val : ℝ) * x i)| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  have hfract_diff :
      Int.fract ((k₂.val : ℝ) * x i) - Int.fract ((k₁.val : ℝ) * x i) =
      ((q : ℕ) : ℝ) * x i - ((⌊(k₂.val : ℝ) * x i⌋ - ⌊(k₁.val : ℝ) * x i⌋ : ℤ) : ℝ) := by
    have hq_cast : ((q : ℕ) : ℝ) = (k₂.val : ℝ) - (k₁.val : ℝ) := by
      change ((k₂.val - k₁.val : ℕ) : ℝ) = (k₂.val : ℝ) - (k₁.val : ℝ)
      exact Nat.cast_sub (le_of_lt hlt)
    rw [Int.fract, Int.fract, hq_cast, Int.cast_sub]
    ring
  rw [← hfract_diff]
  have hmul_lt : (N : ℝ) * |Int.fract ((k₂.val : ℝ) * x i) -
      Int.fract ((k₁.val : ℝ) * x i)| < 1 := by
    calc
      (N : ℝ) * |Int.fract ((k₂.val : ℝ) * x i) - Int.fract ((k₁.val : ℝ) * x i)|
          = |(N : ℝ)| * |Int.fract ((k₂.val : ℝ) * x i) - Int.fract ((k₁.val : ℝ) * x i)| := by
            rw [abs_of_pos hNreal]
      _ = |(N : ℝ) * (Int.fract ((k₂.val : ℝ) * x i) - Int.fract ((k₁.val : ℝ) * x i))| := by
            rw [← abs_mul]
      _ = |(N : ℝ) * Int.fract ((k₂.val : ℝ) * x i) -
            (N : ℝ) * Int.fract ((k₁.val : ℝ) * x i)| := by ring_nf
      _ < 1 := hdiff
  rw [lt_div_iff₀ hNreal, mul_comm]
  exact hmul_lt

/-- Distance from a non-integer real number `y` to `ℤ` is bounded below by
`min (Int.fract y) (1 - Int.fract y) > 0`. -/
private lemma dist_int_ge_min_fract (y : ℝ) (m : ℤ) :
    min (Int.fract y) (1 - Int.fract y) ≤ |y - (m : ℝ)| := by
  by_cases hm : m ≤ ⌊y⌋
  · have h1 : (m : ℝ) ≤ (⌊y⌋ : ℝ) := Int.cast_le.mpr hm
    have h2 : Int.fract y ≤ y - (m : ℝ) := by
      rw [Int.fract]
      linarith
    have h3 : 0 ≤ y - (m : ℝ) := le_trans (Int.fract_nonneg y) h2
    rw [abs_of_nonneg h3]
    exact le_trans (min_le_left _ _) h2
  · have hm' : ⌊y⌋ + 1 ≤ m := by omega
    have h1 : (⌊y⌋ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm'
    have h2 : 1 - Int.fract y ≤ (m : ℝ) - y := by
      rw [Int.fract]
      linarith
    have h3 : 0 ≤ (m : ℝ) - y := le_trans (sub_nonneg.mpr (le_of_lt (Int.fract_lt_one y))) h2
    rw [abs_sub_comm, abs_of_nonneg h3]
    exact le_trans (min_le_right _ _) h2

/-- If `y` is not an integer, then `min (Int.fract y) (1 - Int.fract y) > 0`. -/
private lemma min_fract_pos_of_ne_int (y : ℝ) (hy : ∀ m : ℤ, y ≠ (m : ℝ)) :
    0 < min (Int.fract y) (1 - Int.fract y) := by
  refine lt_min ?_ (sub_pos.mpr (Int.fract_lt_one y))
  refine lt_of_le_of_ne (Int.fract_nonneg y) ?_
  intro hzero
  apply hy ⌊y⌋
  have : y - (⌊y⌋ : ℝ) = 0 := by rw [← Int.fract]; exact hzero.symm
  linarith

/-- For `1 ≤ q ≤ N ^ d` and `0 < d`, `1 / N ≤ q ^ (-1 / d)`. -/
private lemma one_div_le_rpow_neg_inv {d N : ℕ} (hd : 0 < d) (hN : 0 < N)
    {q : ℕ+} (hq : (q : ℕ) ≤ N ^ d) :
    1 / (N : ℝ) ≤ ((q : ℕ) : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hq_pos : (0 : ℝ) < ((q : ℕ) : ℝ) := Nat.cast_pos.mpr q.pos
  have hq_le : ((q : ℕ) : ℝ) ≤ (N : ℝ) ^ (d : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hq
  have hpow : ((q : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤ (N : ℝ) := by
    calc
      ((q : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ))
          ≤ ((N : ℝ) ^ (d : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) :=
            Real.rpow_le_rpow (le_of_lt hq_pos) hq_le (by positivity)
      _ = (N : ℝ) ^ ((d : ℝ) * ((1 : ℝ) / (d : ℝ))) :=
            (Real.rpow_mul (le_of_lt hN_pos) _ _).symm
      _ = (N : ℝ) ^ (1 : ℝ) := by field_simp [ne_of_gt hd_pos]
      _ = (N : ℝ) := Real.rpow_one _
  have hrpow_neg : ((q : ℕ) : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) =
      (((q : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ)))⁻¹ := by
    rw [neg_div, Real.rpow_neg (le_of_lt hq_pos)]
  rw [hrpow_neg, one_div]
  exact inv_anti₀ (Real.rpow_pos_of_pos hq_pos _) hpow

/-- Every point `x ∈ ℝ^d` is simultaneously `ψ`-approximable in the Dirichlet regime
`∀ᶠ q, q ^ (-1 / d) ≤ ψ q`. -/
private lemma approximable_of_dirichlet {d : ℕ} (hd : 0 < d) (ψ : ℕ+ → ℝ)
    (hψ : ∀ q, 0 < ψ q)
    (hdir : ∀ᶠ q : ℕ+ in atTop, ((q : ℕ) : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) ≤ ψ q)
    (x : EuclideanSpace ℝ (Fin d)) :
    Approximable ψ x := by
  unfold Approximable
  refine Set.infinite_of_forall_exists_gt (fun Q₀ => ?_)
  by_cases hrat : ∀ i : Fin d, ∃ r : ℚ, x i = (r : ℝ)
  · choose r hr using hrat
    let D : ℕ+ := ⟨∏ i : Fin d, (r i).den, Finset.prod_pos (fun i _ => (r i).pos)⟩
    let q : ℕ+ := (Q₀ + 1) * D
    have hq_gt : Q₀ < q := by
      change (Q₀ : ℕ) < ((Q₀ : ℕ) + 1) * (D : ℕ)
      have hD : 1 ≤ (D : ℕ) := D.pos
      nlinarith
    refine ⟨q, ?_, hq_gt⟩
    refine ⟨fun i => (((Q₀ : ℕ) + 1 : ℕ) : ℤ) * (((D : ℕ) / (r i).den : ℕ) : ℤ) * (r i).num,
      fun i => ?_⟩
    have hdvd : (r i).den ∣ (D : ℕ) :=
      Finset.dvd_prod_of_mem (fun j => (r j).den) (Finset.mem_univ i)
    have hDmul : ((D : ℕ) : ℝ) * x i =
        ((((D : ℕ) / (r i).den : ℕ) : ℤ) * (r i).num : ℤ) := by
      rw [hr i, Rat.cast_def]
      have hden_ne : ((r i).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (r i).pos)
      have hdiv_cast : (((D : ℕ) / (r i).den : ℕ) : ℝ) * ((r i).den : ℝ) = ((D : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      rw [Int.cast_mul, Int.cast_natCast]
      field_simp [hden_ne]
      linear_combination ((r i).num : ℝ) * hdiv_cast.symm
    have hq_eq : ((q : ℕ) : ℝ) * x i =
        ((((Q₀ : ℕ) + 1 : ℕ) : ℤ) * (((D : ℕ) / (r i).den : ℕ) : ℤ) * (r i).num : ℤ) := by
      have hq_cast : ((q : ℕ) : ℝ) = (((Q₀ : ℕ) + 1 : ℕ) : ℝ) * ((D : ℕ) : ℝ) := by
        change ((((Q₀ : ℕ) + 1) * (D : ℕ) : ℕ) : ℝ) = _
        push_cast
        ring
      rw [hq_cast, mul_assoc, hDmul]
      push_cast
      ring
    rw [hq_eq, sub_self, abs_zero]
    exact hψ q
  · push Not at hrat
    obtain ⟨i₀, hi₀⟩ := hrat
    obtain ⟨Q₁, hQ₁⟩ := eventually_atTop.mp hdir
    let Q : ℕ+ := max Q₀ Q₁
    let δ : ℕ → ℝ := fun r =>
      min (Int.fract ((r : ℝ) * x i₀)) (1 - Int.fract ((r : ℝ) * x i₀))
    have hne : (Finset.Icc 1 (Q : ℕ)).Nonempty := Finset.nonempty_Icc.mpr Q.pos
    let δmin : ℝ := (Finset.Icc 1 (Q : ℕ)).inf' hne δ
    have hδmin_pos : 0 < δmin := by
      rw [Finset.lt_inf'_iff]
      intro r hr
      have hr_pos : 0 < r := (Finset.mem_Icc.mp hr).1
      apply min_fract_pos_of_ne_int
      intro m hm
      apply hi₀ ((m : ℚ) / (r : ℚ))
      have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hr_pos)
      rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
      field_simp [hr_ne]
      linarith
    let N : ℕ := ⌊1 / δmin⌋₊ + 1
    have hN_pos : 0 < N := Nat.succ_pos _
    have hN_inv : 1 / (N : ℝ) < δmin := by
      have hlt : 1 / δmin < (N : ℝ) := by
        change 1 / δmin < (⌊1 / δmin⌋₊ + 1 : ℕ)
        push_cast
        exact Nat.lt_floor_add_one _
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)]
      rw [div_lt_iff₀ hδmin_pos] at hlt
      linarith
    obtain ⟨q, hq_le, p, hp⟩ := dirichlet_pigeonhole x hN_pos
    have hq_gt_Q : Q < q := by
      by_contra hle
      push Not at hle
      have hmem : (q : ℕ) ∈ Finset.Icc 1 (Q : ℕ) :=
        Finset.mem_Icc.mpr ⟨q.pos, hle⟩
      have h1 : δmin ≤ δ (q : ℕ) := Finset.inf'_le δ hmem
      have h2 : δ (q : ℕ) ≤ |((q : ℕ) : ℝ) * x i₀ - (p i₀ : ℝ)| :=
        dist_int_ge_min_fract _ (p i₀)
      have h3 := hp i₀
      linarith
    have hq_gt_Q₀ : Q₀ < q := lt_of_le_of_lt (le_max_left Q₀ Q₁) hq_gt_Q
    have hq_ge_Q₁ : Q₁ ≤ q := le_of_lt (lt_of_le_of_lt (le_max_right Q₀ Q₁) hq_gt_Q)
    refine ⟨q, ⟨p, fun i => ?_⟩, hq_gt_Q₀⟩
    calc
      |((q : ℕ) : ℝ) * x i - (p i : ℝ)| < 1 / (N : ℝ) := hp i
      _ ≤ ((q : ℕ) : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := one_div_le_rpow_neg_inv hd hN_pos hq_le
      _ ≤ ψ q := hQ₁ q hq_ge_Q₁

/-- Unconditional resolution of the simultaneous Dirichlet regime for all `d ≥ 1` and all
positive-dimensional affine subspaces `L ⊆ ℝ^d`. -/
private lemma dirichlet_regime (d : ℕ) (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (hdim : 0 < Module.finrank ℝ L.direction)
    (ψ : ℕ+ → ℝ) (hψ : ∀ q, 0 < ψ q)
    (hdir : ∀ᶠ q : ℕ+ in atTop, ((q : ℕ) : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) ≤ ψ q) :
    Measure.hausdorffMeasure (Module.finrank ℝ L.direction : ℝ)
      {x ∈ (L : Set (EuclideanSpace ℝ (Fin d))) | ¬ Approximable ψ x} = 0 := by
  have hd : 0 < d := by
    have hle : Module.finrank ℝ L.direction ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) :=
      Submodule.finrank_le L.direction
    rw [finrank_euclideanSpace_fin] at hle
    exact lt_of_lt_of_le hdim hle
  have hempty : {x ∈ (L : Set (EuclideanSpace ℝ (Fin d))) | ¬ Approximable ψ x} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
    intro _
    exact approximable_of_dirichlet hd ψ hψ hdir x
  rw [hempty, measure_empty]

/-- Classical one-dimensional Khintchine divergence theorem (1924): for every positive antitone
approximation function `ψ : ℕ+ → ℝ` with `¬ Summable ψ`, almost every point of a
positive-dimensional affine subspace of `ℝ^1` is `ψ`-approximable. -/
def H1 : Prop :=
  ∀ (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 1))),
    0 < Module.finrank ℝ L.direction →
    ∀ ψ : ℕ+ → ℝ, (∀ q, 0 < ψ q) → Antitone ψ →
    ¬ Summable ψ →
    Measure.hausdorffMeasure (Module.finrank ℝ L.direction : ℝ)
      {x ∈ (L : Set (EuclideanSpace ℝ (Fin 1))) | ¬ Approximable ψ x} = 0

/-- Higher-dimensional non-Dirichlet regime (`2 ≤ d`): the Khintchine divergence conjecture on
positive-dimensional affine subspaces `L ⊆ ℝ^d` for positive antitone `ψ` with
`¬ Summable (fun q => (ψ q) ^ d)` lying outside the simultaneous Dirichlet regime. -/
def H2 : Prop :=
  ∀ (d : ℕ), 2 ≤ d →
  ∀ (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))),
    0 < Module.finrank ℝ L.direction →
    ∀ ψ : ℕ+ → ℝ, (∀ q, 0 < ψ q) → Antitone ψ →
    ¬ Summable (fun q : ℕ+ => (ψ q) ^ d) →
    (¬ ∀ᶠ q : ℕ+ in atTop, ((q : ℕ) : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) ≤ ψ q) →
    Measure.hausdorffMeasure (Module.finrank ℝ L.direction : ℝ)
      {x ∈ (L : Set (EuclideanSpace ℝ (Fin d))) | ¬ Approximable ψ x} = 0

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2002_06221.main := by
  intro h1 h2 d L hdim ψ hψ hanti hnsum
  have hd : 1 ≤ d := by
    have hle : Module.finrank ℝ L.direction ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) :=
      Submodule.finrank_le L.direction
    rw [finrank_euclideanSpace_fin] at hle
    omega
  by_cases hdir : ∀ᶠ q : ℕ+ in atTop, ((q : ℕ) : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) ≤ ψ q
  · exact dirichlet_regime d L hdim ψ hψ hdir
  · rcases lt_or_ge d 2 with hd1 | hd2
    · have heq : d = 1 := by omega
      subst heq
      simp only [pow_one] at hnsum
      exact h1 L hdim ψ hψ hanti hnsum
    · exact h2 d hd2 L hdim ψ hψ hanti hnsum hdir

end OMA.R_arxiv_2002_06221_R1
