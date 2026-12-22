import OMAStatements.S_mo_326830
import Mathlib

/-!
# Proof of mo-326830: A new characterization of Riemann-Integrability

Credit: @Andyi955

We prove that if `f : ℝ → ℝ` is bounded on `[a, b]`, `θ : (0, b - a] → [0, 1]`,
and the `θ`-tagged Riemann sums converge to a finite limit `A` as the mesh tends
to `0`, then `f` is Riemann-integrable on `[a, b]` (with integral `A`).

The proof has two parts:
1. If for every `α > 0` and `c > 0` the closed oscillation set `OscGe f a b α` can
   be covered by finitely many open intervals of total length `< c`, then arbitrary
   tagged Riemann sums are uniformly close to the `θ`-tagged Riemann sum on the same
   partition for small mesh, hence converge to `A`.
2. Conversely, if some `OscGe f a b α` cannot be covered by finitely many open
   intervals of total length `< c`, we greedily pack `N` points of `OscGe f a b α`
   inside `[a + 2h, b - 2h]` separated by `≥ 3(h + 2r)` and construct two partitions
   `P⁺` and `P⁻` of mesh `< δ` that agree outside `N` disjoint boxes of length
   `h + 2r` and place a middle subinterval of exact length `h` whose `θ(h)`-tag
   lands on `s_k` (for `P⁺`) versus `t_k` (for `P⁻`), yielding a contradiction.
-/

namespace OMA.MO326830Proof

open OMA.S_mo_326830

/-! ### Section 1: Basic properties of partitions -/

private lemma step_pos {a b : ℝ} (P : Partition a b) (i : Fin P.n) : 0 < P.step i := by
  unfold Partition.step
  have h : i.castSucc < i.succ := Fin.castSucc_lt_succ
  linarith [P.strictMono h]

private lemma pts_mem_Icc {a b : ℝ} (P : Partition a b) (k : Fin (P.n + 1)) :
    P.pts k ∈ Set.Icc a b := by
  constructor
  · calc a = P.pts 0 := P.left_eq.symm
      _ ≤ P.pts k := P.strictMono.monotone (Fin.zero_le k)
  · calc P.pts k ≤ P.pts (Fin.last P.n) := P.strictMono.monotone (Fin.le_last k)
      _ = b := P.right_eq

private lemma step_le_sub {a b : ℝ} (P : Partition a b) (i : Fin P.n) :
    P.step i ≤ b - a := by
  unfold Partition.step
  have h1 := (pts_mem_Icc P i.castSucc).1
  have h2 := (pts_mem_Icc P i.succ).2
  linarith

private lemma fin_telescope : ∀ (m : ℕ) (g : Fin (m + 1) → ℝ),
    ∑ i : Fin m, (g i.succ - g i.castSucc) = g (Fin.last m) - g 0
  | 0, g => by simp
  | m + 1, g => by
    rw [Fin.sum_univ_castSucc]
    have ih := fin_telescope m (fun j => g j.castSucc)
    change (∑ i : Fin m, (g i.succ.castSucc - g i.castSucc.castSucc)) +
        (g (Fin.last m).succ - g (Fin.last m).castSucc) = g (Fin.last (m + 1)) - g 0
    rw [ih]
    have h1 : (Fin.last m).succ = Fin.last (m + 1) := rfl
    have h2 : (0 : Fin (m + 1)).castSucc = 0 := rfl
    rw [h1, h2]
    ring

private lemma sum_step {a b : ℝ} (P : Partition a b) :
    ∑ i : Fin P.n, P.step i = b - a := by
  unfold Partition.step
  rw [fin_telescope P.n P.pts, P.left_eq, P.right_eq]

private lemma mesh_lt_iff {a b : ℝ} (P : Partition a b) (δ : ℝ) :
    P.mesh < δ ↔ ∀ i : Fin P.n, P.step i < δ := by
  unfold Partition.mesh
  exact (Finset.sup'_lt_iff (H := ⟨⟨0, P.n_pos⟩, Finset.mem_univ _⟩)).trans (by simp)

private lemma theta_tag_mem {a b : ℝ} {θ : ℝ → ℝ}
    (hθ : ∀ x ∈ Set.Ioc 0 (b - a), θ x ∈ Set.Icc 0 1)
    (P : Partition a b) (i : Fin P.n) :
    P.pts i.castSucc ≤ P.pts i.castSucc + θ (P.step i) * P.step i ∧
    P.pts i.castSucc + θ (P.step i) * P.step i ≤ P.pts i.succ := by
  have hpos : 0 < P.step i := step_pos P i
  have hle : P.step i ≤ b - a := step_le_sub P i
  have hθi := hθ (P.step i) ⟨hpos, hle⟩
  unfold Partition.step at *
  constructor
  · nlinarith [hθi.1]
  · nlinarith [hθi.2]

/-! ### Section 2: Partition constructors (`uniform`, `three`, `append`) -/

private noncomputable def mkUniform (a b : ℝ) (hab : a < b) (m : ℕ) (hm : 0 < m) :
    Partition a b where
  n := m
  n_pos := hm
  pts k := a + (k.val : ℝ) / (m : ℝ) * (b - a)
  strictMono := by
    intro i j hij
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hba : 0 < b - a := sub_pos.mpr hab
    have hlt : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
    have hdiv : (i.val : ℝ) / (m : ℝ) < (j.val : ℝ) / (m : ℝ) :=
      div_lt_div_of_pos_right hlt hm_pos
    nlinarith
  left_eq := by simp
  right_eq := by
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
    simp [Fin.last, div_self hm_ne]

private lemma mkUniform_step (a b : ℝ) (hab : a < b) (m : ℕ) (hm : 0 < m)
    (i : Fin (mkUniform a b hab m hm).n) :
    (mkUniform a b hab m hm).step i = (b - a) / (m : ℝ) := by
  change (a + ((i.val + 1 : ℕ) : ℝ) / (m : ℝ) * (b - a)) -
    (a + (i.val : ℝ) / (m : ℝ) * (b - a)) = (b - a) / (m : ℝ)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  push_cast
  field_simp [hm_ne]
  ring

private lemma exists_partition_mesh_lt (a b : ℝ) (hab : a < b) (δ : ℝ) (hδ : 0 < δ) :
    ∃ P : Partition a b, P.mesh < δ := by
  let m : ℕ := Nat.floor ((b - a) / δ) + 1
  have hm : 0 < m := Nat.succ_pos _
  refine ⟨mkUniform a b hab m hm, (mesh_lt_iff _ _).mpr fun i => ?_⟩
  rw [mkUniform_step]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [div_lt_iff₀ hm_pos]
  have hfl : (b - a) / δ < (m : ℝ) := by
    dsimp only [m]
    push_cast
    exact Nat.lt_floor_add_one ((b - a) / δ)
  have hmul := (div_lt_iff₀ hδ).mp hfl
  linarith

private def mkThree (p v w q : ℝ) (hpv : p < v) (hvw : v < w) (hwq : w < q) :
    Partition p q where
  n := 3
  n_pos := by omega
  pts := ![p, v, w, q]
  strictMono := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all <;> linarith
  left_eq := by rfl
  right_eq := by rfl

private lemma mkThree_mesh_lt (p v w q : ℝ) (hpv : p < v) (hvw : v < w) (hwq : w < q)
    (δ : ℝ) (h1 : v - p < δ) (h2 : w - v < δ) (h3 : q - w < δ) :
    (mkThree p v w q hpv hvw hwq).mesh < δ := by
  rw [mesh_lt_iff]
  intro i
  fin_cases i
  · simpa [Partition.step, mkThree] using h1
  · simpa [Partition.step, mkThree] using h2
  · simpa [Partition.step, mkThree] using h3

private lemma mkThree_thetaRiemannSum (f θ : ℝ → ℝ)
    (p v w q : ℝ) (hpv : p < v) (hvw : v < w) (hwq : w < q) :
    thetaRiemannSum f θ (mkThree p v w q hpv hvw hwq) =
      f (p + θ (v - p) * (v - p)) * (v - p) +
      f (v + θ (w - v) * (w - v)) * (w - v) +
      f (w + θ (q - w) * (q - w)) * (q - w) := by
  unfold thetaRiemannSum Partition.step mkThree
  rw [Fin.sum_univ_three]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one]

private def appendPart {a c b : ℝ} (P : Partition a c) (Q : Partition c b) :
    Partition a b where
  n := P.n + Q.n
  n_pos := Nat.add_pos_left P.n_pos Q.n
  pts k :=
    if h : k.val ≤ P.n then
      P.pts ⟨k.val, Nat.lt_succ_of_le h⟩
    else
      Q.pts ⟨k.val - P.n, by omega⟩
  strictMono := by
    intro i j hij
    have hij_val : i.val < j.val := hij
    by_cases hi : i.val ≤ P.n
    · by_cases hj : j.val ≤ P.n
      · simp only [dif_pos hi, dif_pos hj]
        exact P.strictMono (show (⟨i.val, Nat.lt_succ_of_le hi⟩ : Fin (P.n + 1)) <
          ⟨j.val, Nat.lt_succ_of_le hj⟩ from hij_val)
      · simp only [dif_pos hi, dif_neg hj]
        have hP : P.pts ⟨i.val, Nat.lt_succ_of_le hi⟩ ≤ c := by
          calc P.pts ⟨i.val, Nat.lt_succ_of_le hi⟩ ≤ P.pts (Fin.last P.n) :=
                P.strictMono.monotone (show (⟨i.val, Nat.lt_succ_of_le hi⟩ : Fin (P.n + 1)) ≤
                  Fin.last P.n from hi)
            _ = c := P.right_eq
        have hQ : c < Q.pts ⟨j.val - P.n, by omega⟩ := by
          calc c = Q.pts 0 := Q.left_eq.symm
            _ < Q.pts ⟨j.val - P.n, by omega⟩ :=
                Q.strictMono (show (0 : Fin (Q.n + 1)) < ⟨j.val - P.n, by omega⟩ by
                  change 0 < j.val - P.n; omega)
        linarith
    · have hj : ¬ j.val ≤ P.n := by omega
      simp only [dif_neg hi, dif_neg hj]
      exact Q.strictMono (show (⟨i.val - P.n, by omega⟩ : Fin (Q.n + 1)) <
        ⟨j.val - P.n, by omega⟩ by change i.val - P.n < j.val - P.n; omega)
  left_eq := by
    simp [P.left_eq]
  right_eq := by
    have h1 : ¬ (P.n + Q.n ≤ P.n) := by have := Q.n_pos; omega
    simp only [Fin.val_last, dif_neg h1]
    have hidx : (⟨P.n + Q.n - P.n, by omega⟩ : Fin (Q.n + 1)) = Fin.last Q.n := by
      ext; simp [Fin.last]
    rw [hidx, Q.right_eq]

private lemma appendPart_pts_left {a c b : ℝ} (P : Partition a c) (Q : Partition c b)
    (k : Fin (P.n + 1)) (hk : k.val < (appendPart P Q).n + 1) :
    (appendPart P Q).pts ⟨k.val, hk⟩ = P.pts k := by
  have hle : k.val ≤ P.n := Nat.le_of_lt_succ k.isLt
  simp [appendPart, hle]

private lemma appendPart_pts_right {a c b : ℝ} (P : Partition a c) (Q : Partition c b)
    (k : Fin (Q.n + 1)) (hk : P.n + k.val < (appendPart P Q).n + 1) :
    (appendPart P Q).pts ⟨P.n + k.val, hk⟩ = Q.pts k := by
  by_cases h0 : k.val = 0
  · have hle : P.n + k.val ≤ P.n := by omega
    simp only [appendPart, dif_pos hle]
    have h1 : (⟨P.n + k.val, Nat.lt_succ_of_le hle⟩ : Fin (P.n + 1)) = Fin.last P.n := by
      ext; simp [Fin.last, h0]
    have h2 : k = 0 := by ext; exact h0
    rw [h1, P.right_eq, h2, Q.left_eq]
  · have hnot : ¬ (P.n + k.val ≤ P.n) := by omega
    simp only [appendPart, dif_neg hnot]
    congr 1
    ext
    simp

private lemma appendPart_step_castAdd {a c b : ℝ} (P : Partition a c) (Q : Partition c b)
    (i : Fin P.n) :
    (appendPart P Q).step (Fin.castAdd Q.n i) = P.step i := by
  unfold Partition.step
  have hk1 : i.succ.val < (appendPart P Q).n + 1 :=
    Nat.lt_of_lt_of_le i.succ.isLt (Nat.add_le_add_right (Nat.le_add_right _ _) 1)
  have hk2 : i.castSucc.val < (appendPart P Q).n + 1 :=
    Nat.lt_of_lt_of_le i.castSucc.isLt (Nat.add_le_add_right (Nat.le_add_right _ _) 1)
  have h1 : (appendPart P Q).pts (Fin.castAdd Q.n i).succ = P.pts i.succ :=
    appendPart_pts_left P Q i.succ hk1
  have h2 : (appendPart P Q).pts (Fin.castAdd Q.n i).castSucc = P.pts i.castSucc :=
    appendPart_pts_left P Q i.castSucc hk2
  exact congrArg₂ (· - ·) h1 h2

private lemma appendPart_step_natAdd {a c b : ℝ} (P : Partition a c) (Q : Partition c b)
    (j : Fin Q.n) :
    (appendPart P Q).step (Fin.natAdd P.n j) = Q.step j := by
  unfold Partition.step
  have hk1 : P.n + j.succ.val < (appendPart P Q).n + 1 := by
    change P.n + j.succ.val < P.n + Q.n + 1
    have := j.succ.isLt
    omega
  have hk2 : P.n + j.castSucc.val < (appendPart P Q).n + 1 := by
    change P.n + j.castSucc.val < P.n + Q.n + 1
    have := j.castSucc.isLt
    omega
  have heq1 : (Fin.natAdd P.n j).succ =
      (⟨P.n + j.succ.val, hk1⟩ : Fin ((appendPart P Q).n + 1)) := by
    ext; change P.n + j.val + 1 = P.n + (j.val + 1); omega
  have h1 : (appendPart P Q).pts (Fin.natAdd P.n j).succ = Q.pts j.succ :=
    (congrArg (appendPart P Q).pts heq1).trans (appendPart_pts_right P Q j.succ hk1)
  have h2 : (appendPart P Q).pts (Fin.natAdd P.n j).castSucc = Q.pts j.castSucc :=
    appendPart_pts_right P Q j.castSucc hk2
  exact congrArg₂ (· - ·) h1 h2

private lemma appendPart_mesh_lt {a c b : ℝ} (P : Partition a c) (Q : Partition c b)
    (δ : ℝ) (hP : P.mesh < δ) (hQ : Q.mesh < δ) :
    (appendPart P Q).mesh < δ := by
  rw [mesh_lt_iff] at hP hQ ⊢
  intro k
  have hklt : k.val < P.n + Q.n := k.isLt
  by_cases hk : k.val < P.n
  · have eqk : k = Fin.castAdd Q.n ⟨k.val, hk⟩ := by ext; rfl
    rw [eqk, appendPart_step_castAdd]
    exact hP ⟨k.val, hk⟩
  · have hq : k.val - P.n < Q.n := by omega
    have eqk : k = Fin.natAdd P.n ⟨k.val - P.n, hq⟩ := by ext; change k.val = P.n + (k.val - P.n); omega
    rw [eqk, appendPart_step_natAdd]
    exact hQ ⟨k.val - P.n, hq⟩

private lemma appendPart_thetaRiemannSum {a c b : ℝ} (f θ : ℝ → ℝ)
    (P : Partition a c) (Q : Partition c b) :
    thetaRiemannSum f θ (appendPart P Q) =
      thetaRiemannSum f θ P + thetaRiemannSum f θ Q := by
  unfold thetaRiemannSum
  change ∑ k : Fin (P.n + Q.n), _ = _
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hk : i.castSucc.val < (appendPart P Q).n + 1 :=
      Nat.lt_of_lt_of_le i.castSucc.isLt (Nat.add_le_add_right (Nat.le_add_right _ _) 1)
    have hpt : (appendPart P Q).pts (Fin.castAdd Q.n i).castSucc = P.pts i.castSucc :=
      appendPart_pts_left P Q i.castSucc hk
    have hst : (appendPart P Q).step (Fin.castAdd Q.n i) = P.step i :=
      appendPart_step_castAdd P Q i
    exact congrArg₂ (fun x d => f (x + θ d * d) * d) hpt hst
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hk : P.n + j.castSucc.val < (appendPart P Q).n + 1 := by
      change P.n + j.castSucc.val < P.n + Q.n + 1
      have := j.castSucc.isLt
      omega
    have hpt : (appendPart P Q).pts (Fin.natAdd P.n j).castSucc = Q.pts j.castSucc :=
      appendPart_pts_right P Q j.castSucc hk
    have hst : (appendPart P Q).step (Fin.natAdd P.n j) = Q.step j :=
      appendPart_step_natAdd P Q j
    exact congrArg₂ (fun x d => f (x + θ d * d) * d) hpt hst

/-! ### Section 3: Oscillation set and finite open covers -/

private def OscGe (f : ℝ → ℝ) (a b α : ℝ) : Set ℝ :=
  {x ∈ Set.Icc a b | ∀ ρ > 0, ∃ s ∈ Set.Icc a b, ∃ t ∈ Set.Icc a b,
    |s - x| < ρ ∧ |t - x| < ρ ∧ α ≤ f s - f t}

private def SmallCover (S : Set ℝ) (c : ℝ) : Prop :=
  ∃ (m : ℕ) (l u : Fin m → ℝ),
    (∀ j, l j < u j) ∧ S ⊆ ⋃ j, Set.Ioo (l j) (u j) ∧ ∑ j, (u j - l j) < c

private lemma isClosed_oscGe (f : ℝ → ℝ) (a b α : ℝ) : IsClosed (OscGe f a b α) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro y hy
  by_cases hyI : y ∈ Set.Icc a b
  · simp only [Set.mem_compl_iff, OscGe, Set.mem_ofPred_eq, hyI, true_and, not_forall,
      not_exists, not_and, not_le] at hy
    rcases hy with ⟨ρ, hρ, hlt⟩
    refine ⟨ρ / 2, half_pos hρ, fun z hz => ?_⟩
    simp only [Set.mem_compl_iff, OscGe, Set.mem_ofPred_eq, not_and, not_forall,
      not_exists, not_le]
    intro _
    refine ⟨ρ / 2, half_pos hρ, fun s hs t ht hsz htz => ?_⟩
    have hzy : |z - y| < ρ / 2 := by simpa [Real.dist_eq] using hz
    have hsy : |s - y| < ρ := by
      calc |s - y| = |(s - z) + (z - y)| := by ring_nf
        _ ≤ |s - z| + |z - y| := abs_add_le _ _
        _ < ρ / 2 + ρ / 2 := add_lt_add hsz hzy
        _ = ρ := add_halves ρ
    have hty : |t - y| < ρ := by
      calc |t - y| = |(t - z) + (z - y)| := by ring_nf
        _ ≤ |t - z| + |z - y| := abs_add_le _ _
        _ < ρ / 2 + ρ / 2 := add_lt_add htz hzy
        _ = ρ := add_halves ρ
    exact hlt s hs t ht hsy hty
  · have hopen : IsOpen (Set.Icc a b)ᶜ := isClosed_Icc.isOpen_compl
    rcases Metric.isOpen_iff.mp hopen y hyI with ⟨ρ, hρ, hball⟩
    refine ⟨ρ, hρ, fun z hz => ?_⟩
    intro hzOsc
    exact hball hz hzOsc.1

/-! ### Section 4: Small covers of oscillation sets imply Riemann-integrability -/

private lemma sum_bad_steps_le {a b : ℝ} (P : Partition a b) (bad : Finset (Fin P.n))
    {m : ℕ} (l u : Fin m → ℝ) (hlu : ∀ j, l j < u j)
    (hcov : ∀ i ∈ bad, Set.Ioo (P.pts i.castSucc) (P.pts i.succ) ⊆ ⋃ j, Set.Ioo (l j) (u j)) :
    ∑ i ∈ bad, P.step i ≤ ∑ j : Fin m, (u j - l j) := by
  have hdisj : Set.PairwiseDisjoint (bad : Set (Fin P.n))
      (fun i => Set.Ioo (P.pts i.castSucc) (P.pts i.succ)) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : i.succ ≤ j.castSucc := by
        show i.val + 1 ≤ j.val
        exact Nat.succ_le_of_lt hlt
      have hpts := P.strictMono.monotone hle
      linarith [hxi.2, hxj.1]
    · have hle : j.succ ≤ i.castSucc := by
        show j.val + 1 ≤ i.val
        exact Nat.succ_le_of_lt hgt
      have hpts := P.strictMono.monotone hle
      linarith [hxj.2, hxi.1]
  have hsub : (⋃ i ∈ bad, Set.Ioo (P.pts i.castSucc) (P.pts i.succ)) ⊆
      ⋃ j : Fin m, Set.Ioo (l j) (u j) := by
    intro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨i, hi, hxi⟩
    exact hcov i hi hxi
  have hvol1 : MeasureTheory.volume (⋃ i ∈ bad, Set.Ioo (P.pts i.castSucc) (P.pts i.succ)) =
      ∑ i ∈ bad, ENNReal.ofReal (P.step i) := by
    rw [MeasureTheory.measure_biUnion_finset hdisj (fun i _ => measurableSet_Ioo)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.volume_Ioo]
    rfl
  have hvol2 : MeasureTheory.volume (⋃ j : Fin m, Set.Ioo (l j) (u j)) ≤
      ∑ j : Fin m, ENNReal.ofReal (u j - l j) := by
    calc MeasureTheory.volume (⋃ j : Fin m, Set.Ioo (l j) (u j))
        ≤ ∑' j : Fin m, MeasureTheory.volume (Set.Ioo (l j) (u j)) :=
          MeasureTheory.measure_iUnion_le _
      _ = ∑ j : Fin m, MeasureTheory.volume (Set.Ioo (l j) (u j)) := tsum_fintype _
      _ = ∑ j : Fin m, ENNReal.ofReal (u j - l j) := by
          refine Finset.sum_congr rfl fun j _ => Real.volume_Ioo
  have hle_enn : ENNReal.ofReal (∑ i ∈ bad, P.step i) ≤
      ENNReal.ofReal (∑ j : Fin m, (u j - l j)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => le_of_lt (step_pos P i)),
      ENNReal.ofReal_sum_of_nonneg (fun j _ => le_of_lt (sub_pos.mpr (hlu j)))]
    rw [← hvol1]
    exact (MeasureTheory.measure_mono hsub).trans hvol2
  have hnonneg : 0 ≤ ∑ j : Fin m, (u j - l j) :=
    Finset.sum_nonneg fun j _ => le_of_lt (sub_pos.mpr (hlu j))
  exact (ENNReal.ofReal_le_ofReal_iff hnonneg).mp hle_enn

private lemma integrable_of_smallCover {a b : ℝ} (hab : a < b) {f θ : ℝ → ℝ}
    {M : ℝ} (hM_pos : 0 < M) (hf : ∀ x ∈ Set.Icc a b, |f x| ≤ M)
    (hθ : ∀ x ∈ Set.Ioc 0 (b - a), θ x ∈ Set.Icc 0 1)
    {A : ℝ} (hlim : ∀ ε > 0, ∃ δ > 0, ∀ (P : Partition a b), P.mesh < δ →
      |thetaRiemannSum f θ P - A| < ε)
    (hcov : ∀ α > 0, ∀ c > 0, SmallCover (OscGe f a b α) c) :
    IsRiemannIntegrable f a b := by
  classical
  refine ⟨A, fun ε hε => ?_⟩
  rcases hlim (ε / 2) (half_pos hε) with ⟨δ₁, hδ₁, hP₁⟩
  have hba : 0 < b - a := sub_pos.mpr hab
  let α : ℝ := ε / (4 * (b - a))
  have hα : 0 < α := div_pos hε (by linarith)
  let c : ℝ := ε / (16 * M)
  have hc : 0 < c := div_pos hε (by linarith)
  rcases hcov α hα c hc with ⟨m, l, u, hlu, hOsc_sub, hsum_lt⟩
  let U : Set ℝ := ⋃ j : Fin m, Set.Ioo (l j) (u j)
  have hU_open : IsOpen U := isOpen_iUnion fun j => isOpen_Ioo
  let K : Set ℝ := Set.Icc a b \ U
  have hK_compact : IsCompact K := isCompact_Icc.diff hU_open
  have hK_osc : ∀ x ∈ K, ∃ ρ > 0, ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      |s - x| < ρ → |t - x| < ρ → |f s - f t| < α := by
    intro x hx
    have hx_not : x ∉ OscGe f a b α := fun hmem => hx.2 (hOsc_sub hmem)
    simp only [OscGe, Set.mem_ofPred_eq, hx.1, true_and, not_forall, not_exists,
      not_and, not_le] at hx_not
    rcases hx_not with ⟨ρ, hρ, hlt⟩
    refine ⟨ρ, hρ, fun s hs t ht hsx htx => ?_⟩
    rw [abs_lt]
    constructor
    · have h1 := hlt t ht s hs htx hsx
      linarith
    · exact hlt s hs t ht hsx htx
  choose ρ hρ_pos hρ_osc using hK_osc
  let ρ' : ℝ → ℝ := fun x => if hx : x ∈ K then ρ x hx else 1
  have hρ'_eq : ∀ (x : ℝ) (hx : x ∈ K), ρ' x = ρ x hx := fun x hx => dif_pos hx
  have hK_cov : K ⊆ ⋃ x ∈ K, Metric.ball x (ρ' x / 2) := by
    intro x hx
    refine Set.mem_iUnion₂.mpr ⟨x, hx, ?_⟩
    rw [hρ'_eq x hx]
    exact Metric.mem_ball_self (half_pos (hρ_pos x hx))
  rcases hK_compact.elim_finite_subcover_image
      (fun x _ => Metric.isOpen_ball (x := x) (ε := ρ' x / 2)) hK_cov with
      ⟨F, hFK, hF_fin, hK_subF⟩
  let Fset : Finset ℝ := hF_fin.toFinset
  have hFset_sub : ∀ x ∈ Fset, x ∈ K := fun x hx => hFK (hF_fin.mem_toFinset.mp hx)
  have hδ₂_ex : ∃ δ₂ > 0, ∀ x ∈ Fset, (hx : x ∈ K) → δ₂ ≤ ρ x hx / 2 := by
    by_cases hne : Fset.Nonempty
    · refine ⟨Fset.inf' hne (fun x => ρ' x / 2), ?_, ?_⟩
      · show 0 < Fset.inf' hne (fun x => ρ' x / 2)
        rw [Finset.lt_inf'_iff]
        intro x hx
        have hxK := hFset_sub x hx
        rw [hρ'_eq x hxK]
        exact half_pos (hρ_pos x hxK)
      · intro x hx hxK
        have hle := Finset.inf'_le (f := fun x => ρ' x / 2) hx
        rwa [hρ'_eq x hxK] at hle
    · refine ⟨1, one_pos, fun x hx _ => False.elim (hne ⟨x, hx⟩)⟩
  rcases hδ₂_ex with ⟨δ₂, hδ₂, hδ₂_le⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun P hP t ht => ?_⟩
  have hP₁' : P.mesh < δ₁ := lt_of_lt_of_le hP (min_le_left _ _)
  have hP₂' : P.mesh < δ₂ := lt_of_lt_of_le hP (min_le_right _ _)
  have htheta_err : |thetaRiemannSum f θ P - A| < ε / 2 := hP₁ P hP₁'
  let t' : Fin P.n → ℝ := fun i => P.pts i.castSucc + θ (P.step i) * P.step i
  have ht' : ∀ i : Fin P.n, P.pts i.castSucc ≤ t' i ∧ t' i ≤ P.pts i.succ :=
    theta_tag_mem hθ P
  have hdiff_eq : taggedRiemannSum f P t - thetaRiemannSum f θ P =
      ∑ i : Fin P.n, (f (t i) - f (t' i)) * P.step i := by
    unfold taggedRiemannSum thetaRiemannSum
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [t']
    ring
  let good : Finset (Fin P.n) := Finset.univ.filter fun i =>
    (Set.Icc (P.pts i.castSucc) (P.pts i.succ) ∩ K).Nonempty
  let bad : Finset (Fin P.n) := Finset.univ.filter fun i =>
    ¬ (Set.Icc (P.pts i.castSucc) (P.pts i.succ) ∩ K).Nonempty
  have hdiff_le : |taggedRiemannSum f P t - thetaRiemannSum f θ P| ≤
      ∑ i ∈ good, |f (t i) - f (t' i)| * P.step i +
      ∑ i ∈ bad, |f (t i) - f (t' i)| * P.step i := by
    rw [hdiff_eq]
    calc |∑ i : Fin P.n, (f (t i) - f (t' i)) * P.step i|
        ≤ ∑ i : Fin P.n, |(f (t i) - f (t' i)) * P.step i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin P.n, |f (t i) - f (t' i)| * P.step i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [abs_mul, abs_of_pos (step_pos P i)]
      _ = ∑ i ∈ good, |f (t i) - f (t' i)| * P.step i +
          ∑ i ∈ bad, |f (t i) - f (t' i)| * P.step i := by
          exact (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
  have hgood_bound : ∑ i ∈ good, |f (t i) - f (t' i)| * P.step i ≤ ε / 4 := by
    have hterm : ∀ i ∈ good, |f (t i) - f (t' i)| * P.step i ≤ α * P.step i := by
      intro i hi
      have hne : (Set.Icc (P.pts i.castSucc) (P.pts i.succ) ∩ K).Nonempty :=
        (Finset.mem_filter.mp hi).2
      rcases hne with ⟨y, hyI, hyK⟩
      rcases Set.mem_iUnion₂.mp (hK_subF hyK) with ⟨x, hxF, hyx⟩
      have hxFset : x ∈ Fset := hF_fin.mem_toFinset.mpr hxF
      have hxK : x ∈ K := hFK hxF
      have hstep_lt : P.step i < ρ x hxK / 2 :=
        lt_of_lt_of_le ((mesh_lt_iff P δ₂).mp hP₂' i) (hδ₂_le x hxFset hxK)
      have hyx_abs : |y - x| < ρ x hxK / 2 := by
        rw [← hρ'_eq x hxK]
        simpa [Real.dist_eq] using hyx
      have ht_mem : t i ∈ Set.Icc a b :=
        ⟨le_trans (pts_mem_Icc P i.castSucc).1 (ht i).1,
         le_trans (ht i).2 (pts_mem_Icc P i.succ).2⟩
      have ht'_mem : t' i ∈ Set.Icc a b :=
        ⟨le_trans (pts_mem_Icc P i.castSucc).1 (ht' i).1,
         le_trans (ht' i).2 (pts_mem_Icc P i.succ).2⟩
      have hty : |t i - y| ≤ P.step i := by
        unfold Partition.step
        rw [abs_le]
        constructor <;> linarith [(ht i).1, (ht i).2, hyI.1, hyI.2]
      have ht'y : |t' i - y| ≤ P.step i := by
        unfold Partition.step
        rw [abs_le]
        constructor <;> linarith [(ht' i).1, (ht' i).2, hyI.1, hyI.2]
      have htx : |t i - x| < ρ x hxK := by
        calc |t i - x| = |(t i - y) + (y - x)| := by ring_nf
          _ ≤ |t i - y| + |y - x| := abs_add_le _ _
          _ < ρ x hxK / 2 + ρ x hxK / 2 := by linarith
          _ = ρ x hxK := add_halves _
      have ht'x : |t' i - x| < ρ x hxK := by
        calc |t' i - x| = |(t' i - y) + (y - x)| := by ring_nf
          _ ≤ |t' i - y| + |y - x| := abs_add_le _ _
          _ < ρ x hxK / 2 + ρ x hxK / 2 := by linarith
          _ = ρ x hxK := add_halves _
      have hosc := hρ_osc x hxK (t i) ht_mem (t' i) ht'_mem htx ht'x
      exact mul_le_mul_of_nonneg_right (le_of_lt hosc) (le_of_lt (step_pos P i))
    calc ∑ i ∈ good, |f (t i) - f (t' i)| * P.step i
        ≤ ∑ i ∈ good, α * P.step i := Finset.sum_le_sum hterm
      _ = α * ∑ i ∈ good, P.step i := (Finset.mul_sum good _ _).symm
      _ ≤ α * ∑ i : Fin P.n, P.step i := by
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hα)
          exact Finset.sum_le_univ_sum_of_nonneg fun i => le_of_lt (step_pos P i)
      _ = α * (b - a) := by rw [sum_step P]
      _ = ε / 4 := by
          dsimp only [α]
          field_simp [ne_of_gt hba]
  have hbad_bound : ∑ i ∈ bad, |f (t i) - f (t' i)| * P.step i ≤ ε / 8 := by
    have hterm : ∀ i ∈ bad, |f (t i) - f (t' i)| * P.step i ≤ (2 * M) * P.step i := by
      intro i _
      have ht_mem : t i ∈ Set.Icc a b :=
        ⟨le_trans (pts_mem_Icc P i.castSucc).1 (ht i).1,
         le_trans (ht i).2 (pts_mem_Icc P i.succ).2⟩
      have ht'_mem : t' i ∈ Set.Icc a b :=
        ⟨le_trans (pts_mem_Icc P i.castSucc).1 (ht' i).1,
         le_trans (ht' i).2 (pts_mem_Icc P i.succ).2⟩
      have hbd : |f (t i) - f (t' i)| ≤ 2 * M := by
        calc |f (t i) - f (t' i)| ≤ |f (t i)| + |f (t' i)| := abs_sub _ _
          _ ≤ M + M := add_le_add (hf _ ht_mem) (hf _ ht'_mem)
          _ = 2 * M := by ring
      exact mul_le_mul_of_nonneg_right hbd (le_of_lt (step_pos P i))
    have hbad_cov : ∀ i ∈ bad,
        Set.Ioo (P.pts i.castSucc) (P.pts i.succ) ⊆ ⋃ j : Fin m, Set.Ioo (l j) (u j) := by
      intro i hi y hy
      have hdisj : ¬ (Set.Icc (P.pts i.castSucc) (P.pts i.succ) ∩ K).Nonempty :=
        (Finset.mem_filter.mp hi).2
      have hyIcc : y ∈ Set.Icc (P.pts i.castSucc) (P.pts i.succ) :=
        ⟨le_of_lt hy.1, le_of_lt hy.2⟩
      have hyab : y ∈ Set.Icc a b :=
        ⟨le_trans (pts_mem_Icc P i.castSucc).1 hyIcc.1,
         le_trans hyIcc.2 (pts_mem_Icc P i.succ).2⟩
      by_contra hyU
      exact hdisj ⟨y, hyIcc, hyab, hyU⟩
    have hsum_bad : ∑ i ∈ bad, P.step i ≤ c :=
      le_trans (sum_bad_steps_le P bad l u hlu hbad_cov) (le_of_lt hsum_lt)
    calc ∑ i ∈ bad, |f (t i) - f (t' i)| * P.step i
        ≤ ∑ i ∈ bad, (2 * M) * P.step i := Finset.sum_le_sum hterm
      _ = (2 * M) * ∑ i ∈ bad, P.step i := (Finset.mul_sum bad _ _).symm
      _ ≤ (2 * M) * c := mul_le_mul_of_nonneg_left hsum_bad (by linarith)
      _ = ε / 8 := by
          dsimp only [c]
          field_simp [ne_of_gt hM_pos]
          ring
  calc |taggedRiemannSum f P t - A|
      = |(taggedRiemannSum f P t - thetaRiemannSum f θ P) + (thetaRiemannSum f θ P - A)| := by
        ring_nf
    _ ≤ |taggedRiemannSum f P t - thetaRiemannSum f θ P| + |thetaRiemannSum f θ P - A| :=
        abs_add_le _ _
    _ < ε := by linarith

/-! ### Section 5: Greedy packing and two-partition contradiction -/

private lemma greedy_packing {S : Set ℝ} (hS_closed : IsClosed S)
    {b' D : ℝ} (hD : 0 < D) :
    ∀ (n : ℕ) (t : ℝ), b' - t < (n : ℝ) * D →
      ∃ xs : List ℝ,
        (∀ x ∈ xs, x ∈ S ∩ Set.Icc t b') ∧
        xs.Pairwise (fun x y => x + D ≤ y) ∧
        (∀ y ∈ S ∩ Set.Icc t b', ∃ x ∈ xs, x ≤ y ∧ y < x + D)
  | 0, t, hlt => by
    refine ⟨[], by simp, by simp, fun y hy => ?_⟩
    have : b' - t < 0 := by simpa using hlt
    linarith [hy.2.1, hy.2.2]
  | n + 1, t, hlt => by
    by_cases hne : (S ∩ Set.Icc t b').Nonempty
    · have hclosed : IsClosed (S ∩ Set.Icc t b') := hS_closed.inter isClosed_Icc
      have hbdd : BddBelow (S ∩ Set.Icc t b') := ⟨t, fun y hy => hy.2.1⟩
      let x₀ : ℝ := sInf (S ∩ Set.Icc t b')
      have hx₀_mem : x₀ ∈ S ∩ Set.Icc t b' := hclosed.csInf_mem hne hbdd
      have hlt' : b' - (x₀ + D) < (n : ℝ) * D := by
        push_cast at hlt
        linarith [hx₀_mem.2.1]
      rcases greedy_packing hS_closed hD n (x₀ + D) hlt' with
        ⟨rest, hrest_mem, hrest_pw, hrest_cov⟩
      refine ⟨x₀ :: rest, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hxr
        · exact hx₀_mem
        · have hm := hrest_mem x hxr
          exact ⟨hm.1, by linarith [hx₀_mem.2.1, hm.2.1], hm.2.2⟩
      · rw [List.pairwise_cons]
        exact ⟨fun y hy => (hrest_mem y hy).2.1, hrest_pw⟩
      · intro y hy
        have hx₀_le : x₀ ≤ y := csInf_le hbdd hy
        by_cases hy_lt : y < x₀ + D
        · exact ⟨x₀, List.mem_cons_self, hx₀_le, hy_lt⟩
        · have hy' : y ∈ S ∩ Set.Icc (x₀ + D) b' :=
            ⟨hy.1, le_of_not_gt hy_lt, hy.2.2⟩
          rcases hrest_cov y hy' with ⟨x, hxr, hxy, hyx⟩
          exact ⟨x, List.mem_cons_of_mem x₀ hxr, hxy, hyx⟩
    · refine ⟨[], by simp, by simp, fun y hy => False.elim (hne ⟨y, hy⟩)⟩

private lemma trim_not_smallCover {a b α c h : ℝ} {f : ℝ → ℝ}
    (hc : 0 < c) (hh : 0 < h) (hhc : h < c / 10)
    (hno : ¬ SmallCover (OscGe f a b α) c) :
    ¬ SmallCover (OscGe f a b α ∩ Set.Icc (a + 2 * h) (b - 2 * h)) (c / 2) := by
  rintro ⟨m, l, u, hlu, hsub, hsum⟩
  apply hno
  let η : ℝ := c / 20
  have hη : 0 < η := by positivity
  let l' : Fin (m + 2) → ℝ := fun j =>
    if h1 : j.val < m then l ⟨j.val, h1⟩
    else if j.val = m then a - η
    else b - 2 * h
  let u' : Fin (m + 2) → ℝ := fun j =>
    if h1 : j.val < m then u ⟨j.val, h1⟩
    else if j.val = m then a + 2 * h
    else b + η
  refine ⟨m + 2, l', u', ?_, ?_, ?_⟩
  · intro j
    dsimp only [l', u']
    split_ifs with h1 h2
    · exact hlu ⟨j.val, h1⟩
    · linarith
    · linarith
  · intro x hx
    by_cases h1 : x < a + 2 * h
    · refine Set.mem_iUnion.mpr ⟨⟨m, by omega⟩, ?_⟩
      dsimp only [l', u']
      simp only [lt_self_iff_false, ↓reduceDIte, ↓reduceIte]
      exact ⟨by linarith [hx.1.1], h1⟩
    · by_cases h2 : b - 2 * h < x
      · refine Set.mem_iUnion.mpr ⟨⟨m + 1, by omega⟩, ?_⟩
        dsimp only [l', u']
        have hn1 : ¬ m + 1 < m := by omega
        have hn2 : ¬ m + 1 = m := by omega
        simp only [hn1, ↓reduceDIte, hn2, ↓reduceIte]
        exact ⟨h2, by linarith [hx.1.2]⟩
      · have hxS : x ∈ OscGe f a b α ∩ Set.Icc (a + 2 * h) (b - 2 * h) :=
          ⟨hx, le_of_not_gt h1, le_of_not_gt h2⟩
        rcases Set.mem_iUnion.mp (hsub hxS) with ⟨j, hj⟩
        refine Set.mem_iUnion.mpr ⟨⟨j.val, by omega⟩, ?_⟩
        dsimp only [l', u']
        simp only [j.isLt, ↓reduceDIte]
        exact hj
  · rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hfirst : ∑ j : Fin m, (u' j.castSucc.castSucc - l' j.castSucc.castSucc) =
        ∑ j : Fin m, (u j - l j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [l', u']
      simp [j.isLt]
    have hm1 : u' (Fin.last m).castSucc - l' (Fin.last m).castSucc = 2 * h + η := by
      dsimp only [l', u']
      simp only [Fin.val_castSucc, Fin.val_last, lt_self_iff_false, ↓reduceDIte, ↓reduceIte]
      ring
    have hm2 : u' (Fin.last (m + 1)) - l' (Fin.last (m + 1)) = 2 * h + η := by
      dsimp only [l', u']
      have hn1 : ¬ m + 1 < m := by omega
      have hn2 : ¬ m + 1 = m := by omega
      simp only [Fin.val_last, hn1, ↓reduceDIte, hn2, ↓reduceIte]
      ring
    rw [hfirst, hm1, hm2]
    dsimp only [η]
    linarith

private lemma build_two_partitions {a b δ M α h r : ℝ} {f θ : ℝ → ℝ}
    (hδ : 0 < δ) (hM : 0 < M) (hf : ∀ x ∈ Set.Icc a b, |f x| ≤ M)
    (hθ : ∀ x ∈ Set.Ioc 0 (b - a), θ x ∈ Set.Icc 0 1)
    (hh : 0 < h) (hr : 0 < r) (hr4 : r ≤ h / 8)
    (hhδ : h < δ / 2) (hhba : h < (b - a) / 10)
    (hMr : 4 * M * r = α * h / 4) :
    ∀ (xs : List ℝ) (lo : ℝ),
      a ≤ lo → lo < b →
      (∀ x ∈ xs, x ∈ OscGe f a b α ∩ Set.Icc (a + 2 * h) (b - 2 * h)) →
      xs.Pairwise (fun x y => x + 3 * (h + 2 * r) ≤ y) →
      (∀ x ∈ xs, lo < x - θ h * h - r) →
      ∃ (P₁ P₂ : Partition lo b),
        P₁.mesh < δ ∧ P₂.mesh < δ ∧
        thetaRiemannSum f θ P₁ - thetaRiemannSum f θ P₂ ≥
          (xs.length : ℝ) * (α * h / 2)
  | [], lo, _, hlob, _, _, _ => by
    rcases exists_partition_mesh_lt lo b hlob δ hδ with ⟨G, hG⟩
    exact ⟨G, G, hG, hG, by simp⟩
  | x :: rest, lo, halo, _, hmem, hpw, hlo_lt => by
    have hθh : θ h ∈ Set.Icc 0 1 := hθ h ⟨hh, by linarith⟩
    have hxS := hmem x List.mem_cons_self
    have hx_osc := hxS.1
    have hx_Icc := hxS.2
    let u : ℝ := x - θ h * h
    let p : ℝ := u - r
    let q : ℝ := u + h + r
    have hlo_p : lo < p := hlo_lt x List.mem_cons_self
    have hap : a < p := lt_of_le_of_lt halo hlo_p
    have hqb : q < b := by
      dsimp only [q, u]
      have : 0 ≤ θ h * h := mul_nonneg hθh.1 (le_of_lt hh)
      linarith [hx_Icc.2]
    have haq : a ≤ q := by
      dsimp only [q, p] at *
      linarith
    have hrest_mem : ∀ y ∈ rest, y ∈ OscGe f a b α ∩ Set.Icc (a + 2 * h) (b - 2 * h) :=
      fun y hy => hmem y (List.mem_cons_of_mem x hy)
    have hpw_cons := List.pairwise_cons.mp hpw
    have hq_lt : ∀ y ∈ rest, q < y - θ h * h - r := by
      intro y hy
      have hsep := hpw_cons.1 y hy
      dsimp only [q, u]
      linarith
    rcases build_two_partitions hδ hM hf hθ hh hr hr4 hhδ hhba hMr
        rest q haq hqb hrest_mem hpw_cons.2 hq_lt with
        ⟨R₁, R₂, hR₁, hR₂, hRdiff⟩
    rcases exists_partition_mesh_lt lo p hlo_p δ hδ with ⟨G, hG⟩
    rcases hx_osc.2 r hr with ⟨s, _, t, _, hsx, htx, hfst⟩
    let v₁ : ℝ := u + (s - x)
    let w₁ : ℝ := u + (s - x) + h
    let v₂ : ℝ := u + (t - x)
    let w₂ : ℝ := u + (t - x) + h
    have hsx_lt := abs_lt.mp hsx
    have htx_lt := abs_lt.mp htx
    have hpv₁ : p < v₁ := by dsimp only [p, v₁]; linarith
    have hv₁w₁ : v₁ < w₁ := by dsimp only [v₁, w₁]; linarith
    have hw₁q : w₁ < q := by dsimp only [w₁, q]; linarith
    have hpv₂ : p < v₂ := by dsimp only [p, v₂]; linarith
    have hv₂w₂ : v₂ < w₂ := by dsimp only [v₂, w₂]; linarith
    have hw₂q : w₂ < q := by dsimp only [w₂, q]; linarith
    let T₁ : Partition p q := mkThree p v₁ w₁ q hpv₁ hv₁w₁ hw₁q
    let T₂ : Partition p q := mkThree p v₂ w₂ q hpv₂ hv₂w₂ hw₂q
    have hT₁_mesh : T₁.mesh < δ :=
      mkThree_mesh_lt p v₁ w₁ q hpv₁ hv₁w₁ hw₁q δ
        (by dsimp only [p, v₁]; linarith)
        (by dsimp only [v₁, w₁]; linarith)
        (by dsimp only [w₁, q]; linarith)
    have hT₂_mesh : T₂.mesh < δ :=
      mkThree_mesh_lt p v₂ w₂ q hpv₂ hv₂w₂ hw₂q δ
        (by dsimp only [p, v₂]; linarith)
        (by dsimp only [v₂, w₂]; linarith)
        (by dsimp only [w₂, q]; linarith)
    have hflank_bound : ∀ (y₁ y₂ : ℝ), p ≤ y₁ → y₁ < y₂ → y₂ ≤ q →
        |f (y₁ + θ (y₂ - y₁) * (y₂ - y₁))| ≤ M := by
      intro y₁ y₂ hy₁ hy₁₂ hy₂
      have hlen_pos : 0 < y₂ - y₁ := sub_pos.mpr hy₁₂
      have hlen_le : y₂ - y₁ ≤ b - a := by
        dsimp only [p, q] at *
        linarith
      have hθy := hθ (y₂ - y₁) ⟨hlen_pos, hlen_le⟩
      have hmem_ab : y₁ + θ (y₂ - y₁) * (y₂ - y₁) ∈ Set.Icc a b := by
        have hm1 : 0 ≤ θ (y₂ - y₁) * (y₂ - y₁) := mul_nonneg hθy.1 (le_of_lt hlen_pos)
        have hm2 : θ (y₂ - y₁) * (y₂ - y₁) ≤ 1 * (y₂ - y₁) :=
          mul_le_mul_of_nonneg_right hθy.2 (le_of_lt hlen_pos)
        constructor
        · linarith [hap, hy₁, hm1]
        · linarith [hqb, hy₂, hm2]
      exact hf _ hmem_ab
    have hb1 := abs_le.mp (hflank_bound p v₁ le_rfl hpv₁ (by linarith))
    have hb2 := abs_le.mp (hflank_bound w₁ q (by linarith) hw₁q le_rfl)
    have hb3 := abs_le.mp (hflank_bound p v₂ le_rfl hpv₂ (by linarith))
    have hb4 := abs_le.mp (hflank_bound w₂ q (by linarith) hw₂q le_rfl)
    have hwv₁ : w₁ - v₁ = h := by dsimp only [v₁, w₁]; ring
    have hwv₂ : w₂ - v₂ = h := by dsimp only [v₂, w₂]; ring
    have htag₁ : v₁ + θ (w₁ - v₁) * (w₁ - v₁) = s := by
      rw [hwv₁]; dsimp only [v₁, u]; ring
    have htag₂ : v₂ + θ (w₂ - v₂) * (w₂ - v₂) = t := by
      rw [hwv₂]; dsimp only [v₂, u]; ring
    have hTdiff : thetaRiemannSum f θ T₁ - thetaRiemannSum f θ T₂ ≥ α * h / 2 := by
      rw [mkThree_thetaRiemannSum, mkThree_thetaRiemannSum, htag₁, htag₂, hwv₁, hwv₂]
      have h1 : -M * (v₁ - p) ≤ f (p + θ (v₁ - p) * (v₁ - p)) * (v₁ - p) :=
        mul_le_mul_of_nonneg_right hb1.1 (by linarith)
      have h2 : -M * (q - w₁) ≤ f (w₁ + θ (q - w₁) * (q - w₁)) * (q - w₁) :=
        mul_le_mul_of_nonneg_right hb2.1 (by linarith)
      have h3 : f (p + θ (v₂ - p) * (v₂ - p)) * (v₂ - p) ≤ M * (v₂ - p) :=
        mul_le_mul_of_nonneg_right hb3.2 (by linarith)
      have h4 : f (w₂ + θ (q - w₂) * (q - w₂)) * (q - w₂) ≤ M * (q - w₂) :=
        mul_le_mul_of_nonneg_right hb4.2 (by linarith)
      have hfl₁ : (v₁ - p) + (q - w₁) = 2 * r := by dsimp only [p, q, v₁, w₁]; ring
      have hfl₂ : (v₂ - p) + (q - w₂) = 2 * r := by dsimp only [p, q, v₂, w₂]; ring
      have hfl_m1 : -M * (v₁ - p) + -M * (q - w₁) = -(2 * M * r) := by
        rw [← mul_add, hfl₁]; ring
      have hfl_m2 : M * (v₂ - p) + M * (q - w₂) = 2 * M * r := by
        rw [← mul_add, hfl₂]; ring
      have hmid : α * h ≤ (f s - f t) * h :=
        mul_le_mul_of_nonneg_right hfst (le_of_lt hh)
      have hmid_eq : (f s - f t) * h = f s * h - f t * h := by ring
      have hαh : 0 < α * h / 4 := by rw [← hMr]; positivity
      linarith [h1, h2, h3, h4, hfl_m1, hfl_m2, hmid, hmid_eq, hMr, hαh]
    refine ⟨appendPart (appendPart G T₁) R₁, appendPart (appendPart G T₂) R₂,
      appendPart_mesh_lt _ _ δ (appendPart_mesh_lt _ _ δ hG hT₁_mesh) hR₁,
      appendPart_mesh_lt _ _ δ (appendPart_mesh_lt _ _ δ hG hT₂_mesh) hR₂, ?_⟩
    rw [appendPart_thetaRiemannSum, appendPart_thetaRiemannSum,
      appendPart_thetaRiemannSum, appendPart_thetaRiemannSum]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

private lemma smallCover_of_thetaLimit {a b : ℝ} (hab : a < b) {f θ : ℝ → ℝ}
    {M : ℝ} (hM_pos : 0 < M) (hf : ∀ x ∈ Set.Icc a b, |f x| ≤ M)
    (hθ : ∀ x ∈ Set.Ioc 0 (b - a), θ x ∈ Set.Icc 0 1)
    {A : ℝ} (hlim : ∀ ε > 0, ∃ δ > 0, ∀ (P : Partition a b), P.mesh < δ →
      |thetaRiemannSum f θ P - A| < ε)
    (α : ℝ) (hα : 0 < α) (c : ℝ) (hc : 0 < c) :
    SmallCover (OscGe f a b α) c := by
  by_contra hno
  have hα_le : α ≤ 2 * M := by
    by_cases hne : (OscGe f a b α).Nonempty
    · rcases hne with ⟨x, hx⟩
      rcases hx.2 1 one_pos with ⟨s, hs, t, ht, _, _, hfst⟩
      have h1 := (abs_le.mp (hf s hs)).2
      have h2 := (abs_le.mp (hf t ht)).1
      linarith
    · exfalso
      apply hno
      refine ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, ?_, by simpa using hc⟩
      intro x hx
      exact False.elim (hne ⟨x, hx⟩)
  let ε : ℝ := α * c / 100
  have hε : 0 < ε := by positivity
  rcases hlim ε hε with ⟨δ, hδ, hPδ⟩
  let h : ℝ := min (min (δ / 2) (c / 10)) ((b - a) / 10) / 2
  have hh : 0 < h := by
    dsimp only [h]
    have h1 : 0 < δ / 2 := by linarith
    have h2 : 0 < c / 10 := by linarith
    have h3 : 0 < (b - a) / 10 := by linarith
    positivity
  have hhδ : h < δ / 2 := by
    have : min (min (δ / 2) (c / 10)) ((b - a) / 10) ≤ δ / 2 :=
      le_trans (min_le_left _ _) (min_le_left _ _)
    dsimp only [h] at *
    linarith
  have hhc : h < c / 10 := by
    have : min (min (δ / 2) (c / 10)) ((b - a) / 10) ≤ c / 10 :=
      le_trans (min_le_left _ _) (min_le_right _ _)
    dsimp only [h] at *
    linarith
  have hhba : h < (b - a) / 10 := by
    have : min (min (δ / 2) (c / 10)) ((b - a) / 10) ≤ (b - a) / 10 := min_le_right _ _
    dsimp only [h] at *
    linarith
  let r : ℝ := α / (16 * M) * h
  have hr : 0 < r := by positivity
  have hr4 : r ≤ h / 8 := by
    dsimp only [r]
    have h1 : α / (16 * M) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    nlinarith
  have hMr : 4 * M * r = α * h / 4 := by
    dsimp only [r]
    field_simp [ne_of_gt hM_pos]
    ring
  let L : ℝ := h + 2 * r
  have hL_pos : 0 < L := by dsimp only [L]; linarith
  have hL_le : L ≤ 5 / 4 * h := by dsimp only [L]; linarith
  let S : Set ℝ := OscGe f a b α ∩ Set.Icc (a + 2 * h) (b - 2 * h)
  have hS_no : ¬ SmallCover S (c / 2) := trim_not_smallCover hc hh hhc hno
  have hS_closed : IsClosed S := (isClosed_oscGe f a b α).inter isClosed_Icc
  let D : ℝ := 3 * L
  have hD : 0 < D := by dsimp only [D]; linarith
  let n0 : ℕ := Nat.floor (((b - 2 * h) - (a + 2 * h)) / D) + 1
  have hn0_lt : (b - 2 * h) - (a + 2 * h) < (n0 : ℝ) * D := by
    have hfl : ((b - 2 * h) - (a + 2 * h)) / D < (n0 : ℝ) := by
      dsimp only [n0]
      push_cast
      exact Nat.lt_floor_add_one _
    exact (div_lt_iff₀ hD).mp hfl
  rcases greedy_packing hS_closed hD n0 (a + 2 * h) hn0_lt with
    ⟨xs, hxs_mem, hxs_pw, hxs_cov⟩
  have hN_bound : c / 2 ≤ (xs.length : ℝ) * D := by
    by_contra hlt
    have hlt' : (xs.length : ℝ) * D < c / 2 := lt_of_not_ge hlt
    apply hS_no
    let η : ℝ := (c / 2 - (xs.length : ℝ) * D) / (2 * ((xs.length : ℝ) + 1))
    have hη : 0 < η := div_pos (sub_pos.mpr hlt') (by positivity)
    refine ⟨xs.length, fun j => xs.get j - η, fun j => xs.get j + D, ?_, ?_, ?_⟩
    · intro j; linarith
    · intro y hy
      have hy' : y ∈ S ∩ Set.Icc (a + 2 * h) (b - 2 * h) := ⟨hy, hy.2⟩
      rcases hxs_cov y hy' with ⟨x, hxm, hxy, hyx⟩
      rcases List.mem_iff_get.mp hxm with ⟨j, rfl⟩
      refine Set.mem_iUnion.mpr ⟨j, ?_, ?_⟩
      · linarith
      · linarith
    · have hsum_eq : ∑ j : Fin xs.length, ((xs.get j + D) - (xs.get j - η)) =
          (xs.length : ℝ) * (D + η) := by
        have h1 : ∀ j : Fin xs.length, (xs.get j + D) - (xs.get j - η) = D + η := fun _ => by ring
        simp_rw [h1]
        simp
        ring
      rw [hsum_eq]
      have hNη : (xs.length : ℝ) * η ≤ (c / 2 - (xs.length : ℝ) * D) / 2 := by
        dsimp only [η]
        have hpos : (0 : ℝ) < (xs.length : ℝ) + 1 := by positivity
        have hle1 : (xs.length : ℝ) / ((xs.length : ℝ) + 1) ≤ 1 := by
          rw [div_le_one hpos]
          linarith
        have hrem : 0 ≤ c / 2 - (xs.length : ℝ) * D := by linarith
        calc (xs.length : ℝ) * ((c / 2 - (xs.length : ℝ) * D) / (2 * ((xs.length : ℝ) + 1)))
            = ((xs.length : ℝ) / ((xs.length : ℝ) + 1)) *
              ((c / 2 - (xs.length : ℝ) * D) / 2) := by
                field_simp [ne_of_gt hpos]
          _ ≤ 1 * ((c / 2 - (xs.length : ℝ) * D) / 2) :=
              mul_le_mul_of_nonneg_right hle1 (by linarith)
          _ = (c / 2 - (xs.length : ℝ) * D) / 2 := one_mul _
      linarith [hNη, hlt', mul_add (xs.length : ℝ) D η]
  have hθh : θ h ∈ Set.Icc 0 1 := hθ h ⟨hh, by linarith⟩
  have hxs_S : ∀ x ∈ xs, x ∈ OscGe f a b α ∩ Set.Icc (a + 2 * h) (b - 2 * h) :=
    fun x hx => (hxs_mem x hx).1
  have hlo_lt : ∀ x ∈ xs, a < x - θ h * h - r := by
    intro x hx
    have hxI := (hxs_S x hx).2
    have h1 : θ h * h ≤ h := by nlinarith [hθh.2]
    linarith [hxI.1]
  rcases build_two_partitions hδ hM_pos hf hθ hh hr hr4 hhδ hhba hMr
      xs a le_rfl hab hxs_S hxs_pw hlo_lt with
      ⟨P₁, P₂, hP₁, hP₂, hdiff⟩
  have he1 : |thetaRiemannSum f θ P₁ - A| < ε := hPδ P₁ hP₁
  have he2 : |thetaRiemannSum f θ P₂ - A| < ε := hPδ P₂ hP₂
  have hdiff_lt : thetaRiemannSum f θ P₁ - thetaRiemannSum f θ P₂ < 2 * ε := by
    have h1 := (abs_lt.mp he1).2
    have h2 := (abs_lt.mp he2).1
    linarith
  have hNh : 2 * c / 15 ≤ (xs.length : ℝ) * h := by
    have hD_le : D ≤ 15 / 4 * h := by dsimp only [D]; linarith
    have h1 : c / 2 ≤ (xs.length : ℝ) * (15 / 4 * h) :=
      le_trans hN_bound (mul_le_mul_of_nonneg_left hD_le (Nat.cast_nonneg _))
    linarith
  have hlow : α * c / 15 ≤ (xs.length : ℝ) * (α * h / 2) := by
    have h1 : α / 2 * (2 * c / 15) ≤ α / 2 * ((xs.length : ℝ) * h) :=
      mul_le_mul_of_nonneg_left hNh (by linarith)
    linarith
  dsimp only [ε] at hdiff_lt
  have hαc : 0 < α * c := mul_pos hα hc
  linarith

end OMA.MO326830Proof

theorem OMA.solution : type_of% @OMA.S_mo_326830.main := by
  intro a b hab f θ ⟨M₀, hf₀⟩ hθ ⟨A, hlim⟩
  let M : ℝ := max M₀ 0 + 1
  have hM_pos : 0 < M := by dsimp only [M]; linarith [le_max_right M₀ 0]
  have hf : ∀ x ∈ Set.Icc a b, |f x| ≤ M := fun x hx => by
    dsimp only [M]
    linarith [hf₀ x hx, le_max_left M₀ 0]
  exact OMA.MO326830Proof.integrable_of_smallCover hab hM_pos hf hθ hlim
    (OMA.MO326830Proof.smallCover_of_thetaLimit hab hM_pos hf hθ hlim)
