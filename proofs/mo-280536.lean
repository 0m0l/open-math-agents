import OMAStatements.S_mo_280536
import Mathlib

/-!
# Proof for mo-280536: Polynomial blocks with robust zeros

At each step `k`, given lower degree bound `B` and `L¹`-budget `ε > 0`, we place `N = a (4 * B)`
simple roots strictly inside `(0, 1)` and define
`Q(X) = X^(B + 1) * ∏ m < N, (X - c_m)`.
Scaling `Q` by `ε / ‖Q‖₁` yields a polynomial `p_k` supported in `(B, b_{k+1}]` with `L¹`-norm at
most `ε` and strict sign alternations at `N + 1` interleaved sample points in `(0, 1)`. Taking `η_k`
to be half the minimum magnitude of `p_k` on these sample points guarantees at least `N` zeros in
`(0, 1)` under any continuous perturbation bounded by `η_k`. Choosing `ε_{k+1} = min (ε_k / 2)
(η_k / 3)` makes `ε` summable and ensures every strict tail `∑' j, ε_{n + 1 + j} ≤ (2 / 3) η_n < η_n`.
-/

open Set

private structure RawStep where
  b : ℕ
  bNext : ℕ
  ε : ℝ
  η : ℝ
  p : Polynomial ℝ

private noncomputable def stepRoot (N m : ℕ) : ℝ :=
  ((2 * m + 3 : ℕ) : ℝ) / ((2 * (N + 2) : ℕ) : ℝ)

private noncomputable def stepPt (N i : ℕ) : ℝ :=
  ((2 * i + 2 : ℕ) : ℝ) / ((2 * (N + 2) : ℕ) : ℝ)

private noncomputable def stepQ (B N : ℕ) : Polynomial ℝ :=
  Polynomial.X ^ (B + 1) * ∏ m ∈ Finset.range N, (Polynomial.X - Polynomial.C (stepRoot N m))

private noncomputable def stepNorm (Q : Polynomial ℝ) : ℝ :=
  ∑ j ∈ Q.support, |Q.coeff j|

private noncomputable def mkRawStep (a : ℕ → ℕ) (B : ℕ) (ε : ℝ) : RawStep :=
  let N := a (4 * B)
  let Q := stepQ B N
  let S := stepNorm Q
  let P := (ε / S) • Q
  let M := (Finset.range (N + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
    fun i => |P.eval (stepPt N i)|
  { b := B
    bNext := max (B + 1) Q.natDegree
    ε := ε
    η := M / 2
    p := P }

private noncomputable def rawSeq (a : ℕ → ℕ) : ℕ → RawStep
  | 0 => mkRawStep a 1 1
  | k + 1 =>
    let s := rawSeq a k
    mkRawStep a s.bNext (min (s.ε / 2) (s.η / 3))

private lemma mkRawStep_spec (a : ℕ → ℕ) (B : ℕ) (ε : ℝ) (hε : 0 < ε) :
    let s := mkRawStep a B ε
    s.b < s.bNext ∧
    0 < s.η ∧
    (∀ j ∈ s.p.support, s.b < j ∧ j ≤ s.bNext) ∧
    (∑ j ∈ s.p.support, |s.p.coeff j| ≤ s.ε) ∧
    (∀ r : ℝ → ℝ, ContinuousOn r (Ioo 0 1) →
      (∀ t ∈ Ioo 0 1, |r t| ≤ s.η) →
      (a (4 * s.b) : ℕ∞) ≤ {t ∈ Ioo (0 : ℝ) 1 | s.p.eval t + r t = 0}.encard) := by
  dsimp only
  set N : ℕ := a (4 * B)
  set c : ℕ → ℝ := stepRoot N
  set t : ℕ → ℝ := stepPt N
  have hden : (0 : ℝ) < ((2 * (N + 2) : ℕ) : ℝ) := by positivity
  have ht_pos : ∀ i, 0 < t i := fun i => by
    dsimp [t, stepPt]
    positivity
  have ht_lt_one : ∀ i ≤ N, t i < 1 := fun i hi => by
    dsimp [t, stepPt]
    rw [div_lt_one hden]
    exact_mod_cast (by omega : 2 * i + 2 < 2 * (N + 2))
  have ht_mono : StrictMono t := fun i j hij => by
    dsimp [t, stepPt]
    refine div_lt_div_of_pos_right ?_ hden
    exact_mod_cast (by omega : 2 * i + 2 < 2 * j + 2)
  have htc_lt : ∀ i m, i ≤ m → t i < c m := fun i m him => by
    dsimp [t, c, stepPt, stepRoot]
    refine div_lt_div_of_pos_right ?_ hden
    exact_mod_cast (by omega : 2 * i + 2 < 2 * m + 3)
  have hct_lt : ∀ i m, m < i → c m < t i := fun i m hmi => by
    dsimp [t, c, stepPt, stepRoot]
    refine div_lt_div_of_pos_right ?_ hden
    exact_mod_cast (by omega : 2 * m + 3 < 2 * i + 2)
  set Q : Polynomial ℝ := stepQ B N
  have hQ_eval : ∀ x : ℝ,
      Q.eval x = x ^ (B + 1) * ∏ m ∈ Finset.range N, (x - c m) := by
    intro x
    simp [Q, stepQ, c, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_prod]
  have hQ_t_ne : ∀ i ≤ N, Q.eval (t i) ≠ 0 := by
    intro i _
    rw [hQ_eval]
    refine mul_ne_zero (pow_ne_zero _ (ht_pos i).ne') ?_
    rw [Finset.prod_ne_zero_iff]
    intro m _
    rcases le_or_gt i m with him | hmi
    · exact sub_ne_zero.mpr (htc_lt i m him).ne
    · exact sub_ne_zero.mpr (hct_lt i m hmi).ne'
  have hQ_ne : Q ≠ 0 := by
    intro h0
    apply hQ_t_ne 0 (Nat.zero_le N)
    simp [h0]
  set S : ℝ := stepNorm Q
  have hS_pos : 0 < S := by
    dsimp [S, stepNorm]
    have hne : Q.support.Nonempty := Polynomial.support_nonempty.mpr hQ_ne
    refine Finset.sum_pos (fun j hj => abs_pos.mpr (Polynomial.mem_support_iff.mp hj)) hne
  set P : Polynomial ℝ := (ε / S) • Q
  have hscale_pos : 0 < ε / S := div_pos hε hS_pos
  set B' : ℕ := max (B + 1) Q.natDegree
  have hB' : B < B' := lt_of_lt_of_le (Nat.lt_succ_self B) (le_max_left _ _)
  have hsuppP : ∀ j ∈ P.support, B < j ∧ j ≤ B' := by
    intro j hj
    have hjQ : j ∈ Q.support := Polynomial.support_smul _ _ hj
    constructor
    · by_contra hle
      have hlt : j < B + 1 := Nat.lt_succ_of_le (Nat.not_lt.mp hle)
      have hzero : Q.coeff j = 0 := by
        dsimp [Q, stepQ]
        rw [Polynomial.coeff_X_pow_mul']
        simp [hlt.not_ge]
      exact Polynomial.mem_support_iff.mp hjQ hzero
    · exact le_trans (Polynomial.le_natDegree_of_mem_supp j hjQ) (le_max_right _ _)
  have hnormP : ∑ j ∈ P.support, |P.coeff j| ≤ ε := by
    calc
      ∑ j ∈ P.support, |P.coeff j| ≤ ∑ j ∈ Q.support, |P.coeff j| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Polynomial.support_smul _ _) fun _ _ _ => abs_nonneg _
      _ = ∑ j ∈ Q.support, (ε / S) * |Q.coeff j| := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Polynomial.coeff_smul, smul_eq_mul, abs_mul, abs_of_pos hscale_pos]
      _ = (ε / S) * S := by rw [← Finset.mul_sum]; rfl
      _ = ε := div_mul_cancel₀ ε hS_pos.ne'
  have hP_eval : ∀ x, P.eval x = (ε / S) * Q.eval x := fun x => by
    simp [P, Polynomial.eval_smul, smul_eq_mul]
  have hP_opp : ∀ i < N, P.eval (t i) * P.eval (t (i + 1)) < 0 := by
    intro i hiN
    rw [hP_eval, hP_eval]
    have hcoeff_pos : 0 < (ε / S) * (ε / S) * ((t i) ^ (B + 1) * (t (i + 1)) ^ (B + 1)) := by
      have h1 : 0 < t i := ht_pos i
      have h2 : 0 < t (i + 1) := ht_pos (i + 1)
      positivity
    have hprod_neg :
        (∏ m ∈ Finset.range N, (t i - c m)) * (∏ m ∈ Finset.range N, (t (i + 1) - c m)) < 0 := by
      rw [← Finset.prod_mul_distrib]
      have hi_mem : i ∈ Finset.range N := Finset.mem_range.mpr hiN
      rw [← Finset.mul_prod_erase (Finset.range N) (fun m => (t i - c m) * (t (i + 1) - c m)) hi_mem]
      have hneg_i : (t i - c i) * (t (i + 1) - c i) < 0 := by
        have h1 : t i - c i < 0 := sub_lt_zero.mpr (htc_lt i i le_rfl)
        have h2 : 0 < t (i + 1) - c i := sub_pos.mpr (hct_lt (i + 1) i (Nat.lt_succ_self i))
        exact mul_neg_of_neg_of_pos h1 h2
      have hpos_rest :
          0 < ∏ m ∈ (Finset.range N).erase i, (t i - c m) * (t (i + 1) - c m) := by
        refine Finset.prod_pos fun m hm => ?_
        have hne : m ≠ i := (Finset.mem_erase.mp hm).1
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 : 0 < t i - c m := sub_pos.mpr (hct_lt i m hlt)
          have h2 : 0 < t (i + 1) - c m := sub_pos.mpr (hct_lt (i + 1) m (lt_trans hlt (Nat.lt_succ_self i)))
          exact mul_pos h1 h2
        · have h1 : t i - c m < 0 := sub_lt_zero.mpr (htc_lt i m hgt.le)
          have h2 : t (i + 1) - c m < 0 := sub_lt_zero.mpr (htc_lt (i + 1) m hgt)
          exact mul_pos_of_neg_of_neg h1 h2
      exact mul_neg_of_neg_of_pos hneg_i hpos_rest
    calc
      ((ε / S) * Q.eval (t i)) * ((ε / S) * Q.eval (t (i + 1))) =
          ((ε / S) * (ε / S) * ((t i) ^ (B + 1) * (t (i + 1)) ^ (B + 1))) *
            ((∏ m ∈ Finset.range N, (t i - c m)) * (∏ m ∈ Finset.range N, (t (i + 1) - c m))) := by
        rw [hQ_eval, hQ_eval]
        ring
      _ < 0 := mul_neg_of_pos_of_neg hcoeff_pos hprod_neg
  set M : ℝ := (Finset.range (N + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
    fun i => |P.eval (t i)|
  have hM_pos : 0 < M :=
    (Finset.lt_inf'_iff (⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ :
      (Finset.range (N + 1)).Nonempty)).mpr fun i hi => by
      rw [hP_eval]
      exact abs_pos.mpr
        (mul_ne_zero hscale_pos.ne' (hQ_t_ne i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))
  set η : ℝ := M / 2
  have hη_pos : 0 < η := half_pos hM_pos
  have hη_lt : ∀ i ≤ N, η < |P.eval (t i)| := fun i hi => by
    have hle : M ≤ |P.eval (t i)| := Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    linarith [show η < M by dsimp [η]; linarith]
  refine ⟨hB', hη_pos, hsuppP, hnormP, ?_⟩
  intro r hr_cont hr_bd
  have hroot : ∀ i ∈ Finset.range N, ∃ z ∈ Ioo (t i) (t (i + 1)), P.eval z + r z = 0 := by
    intro i hi
    have hiN : i < N := Finset.mem_range.mp hi
    have hti_mem : t i ∈ Ioo (0 : ℝ) 1 := ⟨ht_pos i, ht_lt_one i hiN.le⟩
    have hti1_mem : t (i + 1) ∈ Ioo (0 : ℝ) 1 := ⟨ht_pos (i + 1), ht_lt_one (i + 1) hiN⟩
    have hIcc_sub : Icc (t i) (t (i + 1)) ⊆ Ioo (0 : ℝ) 1 := fun x hx =>
      ⟨lt_of_lt_of_le (ht_pos i) hx.1, lt_of_le_of_lt hx.2 (ht_lt_one (i + 1) hiN)⟩
    have hcont : ContinuousOn (fun x => P.eval x + r x) (Icc (t i) (t (i + 1))) :=
      (P.continuous.continuousOn.add (hr_cont.mono hIcc_sub))
    have hti_gt : η < |P.eval (t i)| := hη_lt i hiN.le
    have hti1_gt : η < |P.eval (t (i + 1))| := hη_lt (i + 1) hiN
    have hri : |r (t i)| ≤ η := hr_bd (t i) hti_mem
    have hri1 : |r (t (i + 1))| ≤ η := hr_bd (t (i + 1)) hti1_mem
    have hle_t : t i ≤ t (i + 1) := (ht_mono (Nat.lt_succ_self i)).le
    have hopp : P.eval (t i) * P.eval (t (i + 1)) < 0 := hP_opp i hiN
    rcases lt_trichotomy (P.eval (t i)) 0 with hneg | hzero | hpos
    · have hpos1 : 0 < P.eval (t (i + 1)) := by
        by_contra hle0
        have hge : 0 ≤ P.eval (t i) * P.eval (t (i + 1)) := mul_nonneg_of_nonpos_of_nonpos hneg.le (not_lt.mp hle0)
        linarith
      have hleft : P.eval (t i) + r (t i) < 0 := by
        have := (abs_le.mp hri).2
        have : |P.eval (t i)| = -P.eval (t i) := abs_of_neg hneg
        linarith
      have hright : 0 < P.eval (t (i + 1)) + r (t (i + 1)) := by
        have := (abs_le.mp hri1).1
        have : |P.eval (t (i + 1))| = P.eval (t (i + 1)) := abs_of_pos hpos1
        linarith
      obtain ⟨z, hz, hzeq⟩ := intermediate_value_Icc hle_t hcont ⟨hleft.le, hright.le⟩
      refine ⟨z, ⟨lt_of_le_of_ne hz.1 ?_, lt_of_le_of_ne hz.2 ?_⟩, hzeq⟩
      · intro heq; rw [← heq] at hzeq; linarith
      · intro heq; rw [heq] at hzeq; linarith
    · exfalso; rw [hzero, zero_mul] at hopp; exact lt_irrefl 0 hopp
    · have hneg1 : P.eval (t (i + 1)) < 0 := by
        by_contra hge0
        have hge : 0 ≤ P.eval (t i) * P.eval (t (i + 1)) := mul_nonneg hpos.le (not_lt.mp hge0)
        linarith
      have hleft : 0 < P.eval (t i) + r (t i) := by
        have := (abs_le.mp hri).1
        have : |P.eval (t i)| = P.eval (t i) := abs_of_pos hpos
        linarith
      have hright : P.eval (t (i + 1)) + r (t (i + 1)) < 0 := by
        have := (abs_le.mp hri1).2
        have : |P.eval (t (i + 1))| = -P.eval (t (i + 1)) := abs_of_neg hneg1
        linarith
      obtain ⟨z, hz, hzeq⟩ := intermediate_value_Icc' hle_t hcont ⟨hright.le, hleft.le⟩
      refine ⟨z, ⟨lt_of_le_of_ne hz.1 ?_, lt_of_le_of_ne hz.2 ?_⟩, hzeq⟩
      · intro heq; rw [← heq] at hzeq; linarith
      · intro heq; rw [heq] at hzeq; linarith
  choose z hz_mem hz_eq using hroot
  let g : ℕ → ℝ := fun i => if h : i ∈ Finset.range N then z i h else 0
  have hg_mem : ∀ i ∈ Finset.range N, g i ∈ {x ∈ Ioo (0 : ℝ) 1 | P.eval x + r x = 0} := by
    intro i hi
    have hiN : i < N := Finset.mem_range.mp hi
    have hzm := hz_mem i hi
    have hze := hz_eq i hi
    simp only [g, hi, ↓reduceDIte]
    exact ⟨⟨lt_trans (ht_pos i) hzm.1, lt_trans hzm.2 (ht_lt_one (i + 1) hiN)⟩, hze⟩
  have hg_inj : Set.InjOn g (Finset.range N) := by
    intro i hi j hj hij
    have hi' : i ∈ Finset.range N := Finset.mem_coe.mp hi
    have hj' : j ∈ Finset.range N := Finset.mem_coe.mp hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hzi := hz_mem i hi'
      have hzj := hz_mem j hj'
      have hle : t (i + 1) ≤ t j := ht_mono.monotone (Nat.succ_le_of_lt hlt)
      have hlt_g : g i < g j := by
        simp only [g, hi', hj', ↓reduceDIte]
        exact lt_trans hzi.2 (lt_of_le_of_lt hle hzj.1)
      exact hlt_g.ne hij
    · have hzi := hz_mem i hi'
      have hzj := hz_mem j hj'
      have hle : t (j + 1) ≤ t i := ht_mono.monotone (Nat.succ_le_of_lt hgt)
      have hlt_g : g j < g i := by
        simp only [g, hi', hj', ↓reduceDIte]
        exact lt_trans hzj.2 (lt_of_le_of_lt hle hzi.1)
      exact hlt_g.ne hij.symm
  have hsub : ((Finset.image g (Finset.range N) : Finset ℝ) : Set ℝ) ⊆
      {x ∈ Ioo (0 : ℝ) 1 | P.eval x + r x = 0} := by
    intro x hx
    simp only [Finset.coe_image, Finset.coe_range, mem_image, mem_Iio] at hx
    rcases hx with ⟨i, hi, rfl⟩
    exact hg_mem i (Finset.mem_range.mpr hi)
  have hcard : (Finset.image g (Finset.range N)).card = N := by
    rw [Finset.card_image_of_injOn hg_inj, Finset.card_range]
  calc
    (N : ℕ∞) = ((Finset.image g (Finset.range N)).card : ℕ∞) := by rw [hcard]
    _ = ((Finset.image g (Finset.range N) : Finset ℝ) : Set ℝ).encard :=
      (Set.encard_coe_eq_coe_finsetCard _).symm
    _ ≤ {x ∈ Ioo (0 : ℝ) 1 | P.eval x + r x = 0}.encard := Set.encard_mono hsub

private lemma rawSeq_pos (a : ℕ → ℕ) (k : ℕ) :
    0 < (rawSeq a k).ε ∧ 0 < (rawSeq a k).η := by
  induction k with
  | zero =>
    have hs := mkRawStep_spec a 1 1 zero_lt_one
    exact ⟨zero_lt_one, hs.2.1⟩
  | succ k ih =>
    have hε : 0 < min ((rawSeq a k).ε / 2) ((rawSeq a k).η / 3) :=
      lt_min (half_pos ih.1) (div_pos ih.2 (by norm_num))
    have hs := mkRawStep_spec a (rawSeq a k).bNext _ hε
    exact ⟨hε, hs.2.1⟩

theorem OMA.solution : type_of% @OMA.S_mo_280536.main := by
  intro a
  let b : ℕ → ℕ := fun k => (rawSeq a k).b
  let ε : ℕ → ℝ := fun k => (rawSeq a k).ε
  let η : ℕ → ℝ := fun k => (rawSeq a k).η
  let p : ℕ → Polynomial ℝ := fun k => (rawSeq a k).p
  have hb_succ : ∀ k, b (k + 1) = (rawSeq a k).bNext := fun k => rfl
  have hε_step : ∀ k, ε (k + 1) = min (ε k / 2) (η k / 3) := fun k => rfl
  have hpos : ∀ k, 0 < ε k ∧ 0 < η k := fun k => rawSeq_pos a k
  have hspec : ∀ k,
      (rawSeq a k).b < (rawSeq a k).bNext ∧
      0 < (rawSeq a k).η ∧
      (∀ j ∈ (rawSeq a k).p.support, (rawSeq a k).b < j ∧ j ≤ (rawSeq a k).bNext) ∧
      (∑ j ∈ (rawSeq a k).p.support, |(rawSeq a k).p.coeff j| ≤ (rawSeq a k).ε) ∧
      (∀ r : ℝ → ℝ, ContinuousOn r (Ioo 0 1) →
        (∀ t ∈ Ioo 0 1, |r t| ≤ (rawSeq a k).η) →
        (a (4 * (rawSeq a k).b) : ℕ∞) ≤
          {t ∈ Ioo (0 : ℝ) 1 | (rawSeq a k).p.eval t + r t = 0}.encard) := by
    intro k
    cases k with
    | zero => exact mkRawStep_spec a 1 1 zero_lt_one
    | succ k =>
      exact mkRawStep_spec a (rawSeq a k).bNext _
        (lt_min (half_pos (hpos k).1) (div_pos (hpos k).2 (by norm_num)))
  have hε_geom : ∀ k, ε k ≤ (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero =>
      change (1 : ℝ) ≤ (1 / 2 : ℝ) ^ 0
      simp
    | succ k ih =>
      calc
        ε (k + 1) ≤ ε k / 2 := by rw [hε_step]; exact min_le_left _ _
        _ ≤ (1 / 2 : ℝ) ^ k / 2 := by linarith
        _ = (1 / 2 : ℝ) ^ (k + 1) := by ring
  have hε_summable : Summable ε :=
    Summable.of_nonneg_of_le (fun k => (hpos k).1.le) hε_geom summable_geometric_two
  refine ⟨b, ε, η, p, ?_, hpos, ?_, ?_, ?_, hε_summable, ?_⟩
  · exact strictMono_nat_of_lt_succ fun k => by rw [hb_succ]; exact (hspec k).1
  · exact fun k => by rw [hb_succ]; exact (hspec k).2.2.1
  · exact fun k => (hspec k).2.2.2.1
  · exact fun k => (hspec k).2.2.2.2
  · intro n
    have htail_le : ∀ j : ℕ, ε (n + 1 + j) ≤ (η n / 3) * (1 / 2 : ℝ) ^ j := by
      intro j
      induction j with
      | zero =>
        simp only [add_zero, pow_zero, mul_one, hε_step]
        exact min_le_right _ _
      | succ j ih =>
        have hstep : ε (n + 1 + (j + 1)) ≤ ε (n + 1 + j) / 2 := by
          have hadd : n + 1 + (j + 1) = (n + 1 + j) + 1 := (Nat.add_assoc (n + 1) j 1).symm
          rw [hadd, hε_step (n + 1 + j)]
          exact min_le_left _ _
        calc
          ε (n + 1 + (j + 1)) ≤ ε (n + 1 + j) / 2 := hstep
          _ ≤ ((η n / 3) * (1 / 2 : ℝ) ^ j) / 2 := by linarith
          _ = (η n / 3) * (1 / 2 : ℝ) ^ (j + 1) := by ring
    have hs1 : Summable (fun j => ε (n + 1 + j)) := by
      have h' : Summable (fun j => ε (j + (n + 1))) := (summable_nat_add_iff (n + 1)).mpr hε_summable
      exact h'.congr fun j => congrArg ε (Nat.add_comm j (n + 1))
    have hs2 : Summable (fun j : ℕ => (η n / 3) * (1 / 2 : ℝ) ^ j) :=
      summable_geometric_two.mul_left (η n / 3)
    calc
      ∑' j : ℕ, ε (n + 1 + j) ≤ ∑' j : ℕ, (η n / 3) * (1 / 2 : ℝ) ^ j :=
        Summable.tsum_le_tsum htail_le hs1 hs2
      _ = (η n / 3) * ∑' j : ℕ, (1 / 2 : ℝ) ^ j := by rw [tsum_mul_left]
      _ = (η n / 3) * 2 := by rw [tsum_geometric_two]
      _ < η n := by linarith [(hpos n).2]
