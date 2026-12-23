import OMAStatements.S_mo_238324

open Filter Topology Metric

namespace MO238324

/-! ### Module 1: Real James space J -/

abbrev Chain := Σ k : ℕ, {p : Fin (k + 1) → ℕ // StrictMono p}

noncomputable def varSq (x : ℕ → ℝ) (k : ℕ) (p : Fin (k + 1) → ℕ) : ℝ :=
  ∑ i : Fin k, (x (p i.succ) - x (p i.castSucc)) ^ 2

noncomputable def varSqChain (x : ℕ → ℝ) (c : Chain) : ℝ :=
  varSq x c.1 c.2.1

def emptyChain : Chain :=
  ⟨0, ⟨fun _ => 0, fun i j hij => absurd hij (by omega)⟩⟩

instance : Nonempty Chain := ⟨emptyChain⟩

lemma varSqChain_empty (x : ℕ → ℝ) : varSqChain x emptyChain = 0 := by
  simp [varSqChain, varSq, emptyChain]

lemma varSqChain_nonneg (x : ℕ → ℝ) (c : Chain) : 0 ≤ varSqChain x c := by
  unfold varSqChain varSq
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

def pairChain {n m : ℕ} (h : n < m) : Chain :=
  ⟨1, ⟨fun i => if i = 0 then n else m, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩⟩

lemma varSqChain_pair (x : ℕ → ℝ) {n m : ℕ} (h : n < m) :
    varSqChain x (pairChain h) = (x m - x n) ^ 2 := by
  change ∑ i : Fin 1, (x ((pairChain h).2.1 i.succ) - x ((pairChain h).2.1 i.castSucc)) ^ 2 = (x m - x n) ^ 2
  rw [Fin.sum_univ_one]
  simp [pairChain]

structure James where
  toFun : ℕ → ℝ
  tendsto_zero : Tendsto toFun atTop (nhds 0)
  bdd_var : BddAbove (Set.range (varSqChain toFun))

namespace James

lemma ext {x y : James} (h : ∀ n, x.toFun n = y.toFun n) : x = y := by
  cases x; cases y; simp only [mk.injEq]; funext n; exact h n

lemma varSq_add_le (x y : ℕ → ℝ) (k : ℕ) (p : Fin (k + 1) → ℕ) {Cx Cy : ℝ}
    (hCx : 0 ≤ Cx) (hCy : 0 ≤ Cy)
    (hx : varSq x k p ≤ Cx ^ 2) (hy : varSq y k p ≤ Cy ^ 2) :
    varSq (fun n => x n + y n) k p ≤ (Cx + Cy) ^ 2 := by
  unfold varSq at hx hy ⊢
  set a : Fin k → ℝ := fun i => x (p i.succ) - x (p i.castSucc)
  set b : Fin k → ℝ := fun i => y (p i.succ) - y (p i.castSucc)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k)) a b
  have hab_sq : (∑ i : Fin k, a i * b i) ^ 2 ≤ (Cx * Cy) ^ 2 := by
    calc (∑ i : Fin k, a i * b i) ^ 2
        ≤ (∑ i : Fin k, a i ^ 2) * (∑ i : Fin k, b i ^ 2) := hcs
      _ ≤ Cx ^ 2 * Cy ^ 2 := mul_le_mul hx hy (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
      _ = (Cx * Cy) ^ 2 := by ring
  have hab : ∑ i : Fin k, a i * b i ≤ Cx * Cy := by
    nlinarith [sq_nonneg (∑ i : Fin k, a i * b i - Cx * Cy), mul_nonneg hCx hCy]
  have hsum : ∑ i : Fin k, (x (p i.succ) + y (p i.succ) - (x (p i.castSucc) + y (p i.castSucc))) ^ 2
      = (∑ i : Fin k, a i ^ 2) + 2 * (∑ i : Fin k, a i * b i) + (∑ i : Fin k, b i ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [a, b]; ring
  rw [hsum]
  nlinarith

lemma varSq_smul (r : ℝ) (x : ℕ → ℝ) (k : ℕ) (p : Fin (k + 1) → ℕ) :
    varSq (fun n => r * x n) k p = r ^ 2 * varSq x k p := by
  unfold varSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma varSq_neg (x : ℕ → ℝ) (k : ℕ) (p : Fin (k + 1) → ℕ) :
    varSq (fun n => -x n) k p = varSq x k p := by
  unfold varSq
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma iSup_varSq_nonneg (x : James) : 0 ≤ ⨆ c : Chain, varSqChain x.toFun c := by
  calc (0 : ℝ) = varSqChain x.toFun emptyChain := (varSqChain_empty _).symm
    _ ≤ ⨆ c : Chain, varSqChain x.toFun c := le_ciSup x.bdd_var emptyChain

noncomputable instance : Zero James where
  zero := ⟨fun _ => 0, tendsto_const_nhds, ⟨0, by rintro _ ⟨c, rfl⟩; simp [varSqChain, varSq]⟩⟩

noncomputable instance : Neg James where
  neg x := ⟨fun n => -x.toFun n, by simpa using x.tendsto_zero.neg, by
    rcases x.bdd_var with ⟨C, hC⟩
    refine ⟨C, ?_⟩
    rintro _ ⟨c, rfl⟩
    have : varSqChain (fun n => -x.toFun n) c = varSqChain x.toFun c := varSq_neg _ _ _
    rw [this]; exact hC ⟨c, rfl⟩⟩

noncomputable instance : Add James where
  add x y := ⟨fun n => x.toFun n + y.toFun n, by simpa using x.tendsto_zero.add y.tendsto_zero, by
    set Cx := Real.sqrt (⨆ c : Chain, varSqChain x.toFun c)
    set Cy := Real.sqrt (⨆ c : Chain, varSqChain y.toFun c)
    refine ⟨(Cx + Cy) ^ 2, ?_⟩
    rintro _ ⟨c, rfl⟩
    refine varSq_add_le x.toFun y.toFun c.1 c.2.1 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) ?_ ?_
    · rw [Real.sq_sqrt (iSup_varSq_nonneg x)]; exact le_ciSup x.bdd_var c
    · rw [Real.sq_sqrt (iSup_varSq_nonneg y)]; exact le_ciSup y.bdd_var c⟩

noncomputable instance : SMul ℝ James where
  smul r x := ⟨fun n => r * x.toFun n, by simpa using x.tendsto_zero.const_mul r, by
    rcases x.bdd_var with ⟨C, hC⟩
    refine ⟨r ^ 2 * max C 0, ?_⟩
    rintro _ ⟨c, rfl⟩
    have : varSqChain (fun n => r * x.toFun n) c = r ^ 2 * varSqChain x.toFun c := varSq_smul _ _ _ _
    rw [this]
    exact mul_le_mul_of_nonneg_left ((hC ⟨c, rfl⟩).trans (le_max_left _ _)) (sq_nonneg _)⟩

noncomputable instance : Sub James where
  sub x y := x + -y

@[simp] lemma zero_toFun (n : ℕ) : (0 : James).toFun n = 0 := rfl
@[simp] lemma neg_toFun (x : James) (n : ℕ) : (-x).toFun n = -x.toFun n := rfl
@[simp] lemma add_toFun (x y : James) (n : ℕ) : (x + y).toFun n = x.toFun n + y.toFun n := rfl
@[simp] lemma sub_toFun (x y : James) (n : ℕ) : (x - y).toFun n = x.toFun n - y.toFun n := by
  change x.toFun n + -y.toFun n = x.toFun n - y.toFun n; ring
@[simp] lemma smul_toFun (r : ℝ) (x : James) (n : ℕ) : (r • x).toFun n = r * x.toFun n := rfl

noncomputable def jNorm (x : James) : ℝ :=
  Real.sqrt (⨆ c : Chain, varSqChain x.toFun c)

lemma jNorm_nonneg (x : James) : 0 ≤ jNorm x := Real.sqrt_nonneg _

lemma jNorm_sq (x : James) : (jNorm x) ^ 2 = ⨆ c : Chain, varSqChain x.toFun c :=
  Real.sq_sqrt (iSup_varSq_nonneg x)

lemma varSqChain_le_jNorm_sq (x : James) (c : Chain) :
    varSqChain x.toFun c ≤ (jNorm x) ^ 2 := by
  rw [jNorm_sq]; exact le_ciSup x.bdd_var c

lemma jNorm_le_iff {x : James} {C : ℝ} (hC : 0 ≤ C) :
    jNorm x ≤ C ↔ ∀ c : Chain, varSqChain x.toFun c ≤ C ^ 2 := by
  constructor
  · intro h c
    calc varSqChain x.toFun c ≤ (jNorm x) ^ 2 := varSqChain_le_jNorm_sq x c
      _ ≤ C ^ 2 := sq_le_sq' (by linarith [jNorm_nonneg x]) h
  · intro h
    rw [jNorm, Real.sqrt_le_iff]
    exact ⟨hC, ciSup_le h⟩

lemma abs_toFun_le_jNorm (x : James) (n : ℕ) : |x.toFun n| ≤ jNorm x := by
  have hle : ∀ m > n, |x.toFun m - x.toFun n| ≤ jNorm x := by
    intro m hm
    have h1 := varSqChain_le_jNorm_sq x (pairChain hm)
    rw [varSqChain_pair] at h1
    have h2 : |x.toFun m - x.toFun n| ^ 2 ≤ (jNorm x) ^ 2 := by simpa [sq_abs] using h1
    nlinarith [abs_nonneg (x.toFun m - x.toFun n), jNorm_nonneg x]
  have ht : Tendsto (fun m => |x.toFun m - x.toFun n|) atTop (nhds |0 - x.toFun n|) :=
    (x.tendsto_zero.sub tendsto_const_nhds).abs
  have hlim : |0 - x.toFun n| ≤ jNorm x :=
    le_of_tendsto ht (eventually_atTop.mpr ⟨n + 1, fun m hm => hle m (by omega)⟩)
  simpa using hlim

lemma jNorm_eq_zero_iff (x : James) : jNorm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    refine ext fun n => ?_
    have h1 := abs_toFun_le_jNorm x n
    rw [h] at h1
    exact abs_nonpos_iff.mp h1
  · rintro rfl
    have : jNorm 0 ≤ 0 := (jNorm_le_iff le_rfl).mpr fun c => by simp [varSqChain, varSq]
    linarith [jNorm_nonneg 0]

lemma jNorm_add_le (x y : James) : jNorm (x + y) ≤ jNorm x + jNorm y := by
  refine (jNorm_le_iff (add_nonneg (jNorm_nonneg x) (jNorm_nonneg y))).mpr fun c => ?_
  exact varSq_add_le x.toFun y.toFun c.1 c.2.1 (jNorm_nonneg x) (jNorm_nonneg y)
    (varSqChain_le_jNorm_sq x c) (varSqChain_le_jNorm_sq y c)

lemma jNorm_neg (x : James) : jNorm (-x) = jNorm x := by
  unfold jNorm
  congr 1
  refine le_antisymm (ciSup_le fun c => ?_) (ciSup_le fun c => ?_)
  · rw [show varSqChain (-x).toFun c = varSqChain x.toFun c from varSq_neg _ _ _]
    exact le_ciSup x.bdd_var c
  · rw [← show varSqChain (-x).toFun c = varSqChain x.toFun c from varSq_neg _ _ _]
    exact le_ciSup (-x).bdd_var c

lemma jNorm_smul (r : ℝ) (x : James) : jNorm (r • x) = |r| * jNorm x := by
  refine le_antisymm ?_ ?_
  · refine (jNorm_le_iff (mul_nonneg (abs_nonneg r) (jNorm_nonneg x))).mpr fun c => ?_
    have h1 : varSqChain (r • x).toFun c = r ^ 2 * varSqChain x.toFun c := varSq_smul _ _ _ _
    rw [h1, mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_left (varSqChain_le_jNorm_sq x c) (sq_nonneg r)
  · by_cases hr : r = 0
    · simp [hr, jNorm_nonneg]
    · have h1 : jNorm x ≤ |r⁻¹| * jNorm (r • x) := by
        have h2 : jNorm (r⁻¹ • (r • x)) ≤ |r⁻¹| * jNorm (r • x) := by
          refine (jNorm_le_iff (mul_nonneg (abs_nonneg r⁻¹) (jNorm_nonneg _))).mpr fun c => ?_
          have h3 : varSqChain (r⁻¹ • (r • x)).toFun c = r⁻¹ ^ 2 * varSqChain (r • x).toFun c :=
            varSq_smul _ _ _ _
          rw [h3, mul_pow, sq_abs]
          exact mul_le_mul_of_nonneg_left (varSqChain_le_jNorm_sq _ c) (sq_nonneg _)
        have hinv : r⁻¹ • (r • x) = x :=
          ext fun n => by simp [smul_toFun, inv_mul_cancel_left₀ hr]
        rwa [hinv] at h2
      have habs : 0 < |r| := abs_pos.mpr hr
      rw [abs_inv] at h1
      calc |r| * jNorm x ≤ |r| * (|r|⁻¹ * jNorm (r • x)) := mul_le_mul_of_nonneg_left h1 habs.le
        _ = jNorm (r • x) := by field_simp

noncomputable instance : NormedAddCommGroup James where
  add_assoc a b c := ext fun n => by simp [add_assoc]
  zero_add a := ext fun n => by simp
  add_zero a := ext fun n => by simp
  add_comm a b := ext fun n => by simp [add_comm]
  neg_add_cancel a := ext fun n => by simp
  sub_eq_add_neg a b := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec
  norm := jNorm
  dist x y := jNorm (x - y)
  dist_self x := by
    have : x - x = 0 := ext fun n => by simp
    rw [this]; exact (jNorm_eq_zero_iff 0).mpr rfl
  dist_comm x y := by
    have : x - y = -(y - x) := ext fun n => by simp
    rw [this, jNorm_neg]
  dist_triangle x y z := by
    have : x - z = (x - y) + (y - z) := ext fun n => by simp
    rw [this]; exact jNorm_add_le _ _
  eq_of_dist_eq_zero {x y} h := by
    have h0 : x - y = 0 := (jNorm_eq_zero_iff _).mp h
    refine ext fun n => ?_
    have := congrArg (fun z : James => z.toFun n) h0
    simp at this
    linarith
  dist_eq x y := by
    have : x - y = -(-x + y) := ext fun n => by simp [add_comm, sub_eq_add_neg]
    change jNorm (x - y) = jNorm (-x + y)
    rw [this, jNorm_neg]

lemma norm_eq (x : James) : ‖x‖ = jNorm x := rfl

lemma varSqChain_le_norm_sq (x : James) (c : Chain) :
    varSqChain x.toFun c ≤ ‖x‖ ^ 2 :=
  varSqChain_le_jNorm_sq x c

lemma norm_le_iff {x : James} {C : ℝ} (hC : 0 ≤ C) :
    ‖x‖ ≤ C ↔ ∀ c : Chain, varSqChain x.toFun c ≤ C ^ 2 :=
  jNorm_le_iff hC

lemma abs_toFun_le_norm (x : James) (n : ℕ) : |x.toFun n| ≤ ‖x‖ :=
  abs_toFun_le_jNorm x n

noncomputable instance : NormedSpace ℝ James where
  one_smul x := ext fun n => by simp
  mul_smul r s x := ext fun n => by simp [mul_assoc]
  smul_zero r := ext fun n => by simp
  smul_add r x y := ext fun n => by simp [mul_add]
  add_smul r s x := ext fun n => by simp [add_mul]
  zero_smul x := ext fun n => by simp
  norm_smul_le r x := by
    change jNorm (r • x) ≤ ‖r‖ * jNorm x
    rw [jNorm_smul, Real.norm_eq_abs]

lemma sum_toFun {ι : Type*} (s : Finset ι) (g : ι → James) (n : ℕ) :
    (∑ i ∈ s, g i).toFun n = ∑ i ∈ s, (g i).toFun n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

instance : CompleteSpace James := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hpt : ∀ n : ℕ, CauchySeq (fun m => (u m).toFun n) := by
    intro n
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    rcases hu ε hε with ⟨N, hN⟩
    refine ⟨N, fun a ha b hb => ?_⟩
    rw [Real.dist_eq]
    calc |(u a).toFun n - (u b).toFun n| = |(u a - u b).toFun n| := by simp
      _ ≤ ‖u a - u b‖ := abs_toFun_le_norm _ n
      _ = dist (u a) (u b) := (dist_eq_norm _ _).symm
      _ < ε := hN a ha b hb
  choose lim hlim using fun n => cauchySeq_tendsto_of_complete (hpt n)
  have hdiff_var : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ c : Chain,
      varSqChain (fun n => (u m).toFun n - lim n) c ≤ ε ^ 2 := by
    intro ε hε
    rw [Metric.cauchySeq_iff] at hu
    rcases hu ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm c => ?_⟩
    have ht : Tendsto (fun r => varSqChain (u m - u r).toFun c) atTop
        (nhds (varSqChain (fun n => (u m).toFun n - lim n) c)) := by
      unfold varSqChain varSq
      refine tendsto_finsetSum _ fun i _ => ?_
      have h1 : Tendsto (fun r => (u m - u r).toFun (c.2.1 i.succ) - (u m - u r).toFun (c.2.1 i.castSucc))
          atTop (nhds (((u m).toFun (c.2.1 i.succ) - lim (c.2.1 i.succ)) -
            ((u m).toFun (c.2.1 i.castSucc) - lim (c.2.1 i.castSucc)))) := by
        simpa [sub_toFun] using (tendsto_const_nhds.sub (hlim (c.2.1 i.succ))).sub
          (tendsto_const_nhds.sub (hlim (c.2.1 i.castSucc)))
      exact h1.pow 2
    refine le_of_tendsto ht (eventually_atTop.mpr ⟨N, fun r hr => ?_⟩)
    calc varSqChain (u m - u r).toFun c ≤ ‖u m - u r‖ ^ 2 := varSqChain_le_norm_sq _ c
      _ ≤ ε ^ 2 := by
        have hlt : ‖u m - u r‖ < ε := by simpa [dist_eq_norm] using hN m hm r hr
        exact sq_le_sq' (by linarith [norm_nonneg (u m - u r)]) hlt.le
  have hdiff_pt : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n, |(u m).toFun n - lim n| ≤ ε := by
    intro ε hε
    rw [Metric.cauchySeq_iff] at hu
    rcases hu ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm n => ?_⟩
    have ht : Tendsto (fun r => |(u m).toFun n - (u r).toFun n|) atTop
        (nhds |(u m).toFun n - lim n|) :=
      (tendsto_const_nhds.sub (hlim n)).abs
    refine le_of_tendsto ht (eventually_atTop.mpr ⟨N, fun r hr => ?_⟩)
    calc |(u m).toFun n - (u r).toFun n| = |(u m - u r).toFun n| := by simp
      _ ≤ ‖u m - u r‖ := abs_toFun_le_norm _ n
      _ ≤ ε := by simpa [dist_eq_norm] using (hN m hm r hr).le
  have hlim_zero : Tendsto lim atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases hdiff_pt (ε / 2) (by linarith) with ⟨N, hN⟩
    have h0 := Metric.tendsto_atTop.mp (u N).tendsto_zero (ε / 2) (by linarith)
    rcases h0 with ⟨M, hM⟩
    refine ⟨M, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero]
    have h1 := hN N le_rfl n
    have h2 : |(u N).toFun n| < ε / 2 := by simpa [Real.dist_eq] using hM n hn
    have h3 : |lim n| ≤ |(u N).toFun n - lim n| + |(u N).toFun n| := by
      calc |lim n| = |-((u N).toFun n - lim n) + (u N).toFun n| := by congr 1; ring
        _ ≤ |-((u N).toFun n - lim n)| + |(u N).toFun n| := abs_add_le _ _
        _ = |(u N).toFun n - lim n| + |(u N).toFun n| := by rw [abs_neg]
    linarith
  have hlim_bdd : BddAbove (Set.range (varSqChain lim)) := by
    rcases hdiff_var 1 zero_lt_one with ⟨N, hN⟩
    refine ⟨(‖u N‖ + 1) ^ 2, ?_⟩
    rintro _ ⟨c, rfl⟩
    have hEq : lim = fun n => (u N).toFun n + (lim n - (u N).toFun n) := by funext n; ring
    rw [hEq]
    refine varSq_add_le (u N).toFun (fun n => lim n - (u N).toFun n) c.1 c.2.1 (norm_nonneg _) zero_le_one
      (varSqChain_le_norm_sq (u N) c) ?_
    have : varSq (fun n => lim n - (u N).toFun n) c.1 c.2.1 =
        varSq (fun n => -((u N).toFun n - lim n)) c.1 c.2.1 := by
      congr 1; funext n; ring
    rw [this, varSq_neg]
    exact hN N le_rfl c
  let x : James := ⟨lim, hlim_zero, hlim_bdd⟩
  refine ⟨x, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  rcases hdiff_var (ε / 2) (by linarith) with ⟨N, hN⟩
  refine ⟨N, fun m hm => ?_⟩
  rw [dist_eq_norm]
  have hle : ‖u m - x‖ ≤ ε / 2 := (norm_le_iff (by linarith)).mpr fun c => hN m hm c
  linarith

/-! #### Basis vectors e_n, f_n, and projections Q_l, R_l in James -/

noncomputable def e (n : ℕ) : James where
  toFun k := if k = n then 1 else 0
  tendsto_zero := tendsto_atTop_of_eventually_const (i₀ := n + 1) fun k hk => by
    simp [show k ≠ n by omega]
  bdd_var := by
    refine ⟨2, ?_⟩
    rintro _ ⟨⟨k, ⟨p, hp⟩⟩, rfl⟩
    unfold varSqChain varSq
    have hle : ∑ i : Fin k, ((if p i.succ = n then (1 : ℝ) else 0) -
        (if p i.castSucc = n then 1 else 0)) ^ 2 ≤
        ∑ i : Fin k, ((if p i.succ = n then (1 : ℝ) else 0) + (if p i.castSucc = n then 1 else 0)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs <;> norm_num
    have h1 : ∑ i : Fin k, (if p i.succ = n then (1 : ℝ) else 0) ≤ 1 := by
      rw [Finset.sum_boole]
      have hcard : (Finset.univ.filter (fun i : Fin k => p i.succ = n)).card ≤ 1 :=
        Finset.card_le_one.mpr fun a ha b hb => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          exact Fin.succ_injective _ (hp.injective (ha.trans hb.symm))
      exact_mod_cast hcard
    have h2 : ∑ i : Fin k, (if p i.castSucc = n then (1 : ℝ) else 0) ≤ 1 := by
      rw [Finset.sum_boole]
      have hcard : (Finset.univ.filter (fun i : Fin k => p i.castSucc = n)).card ≤ 1 :=
        Finset.card_le_one.mpr fun a ha b hb => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          exact Fin.castSucc_injective _ (hp.injective (ha.trans hb.symm))
      exact_mod_cast hcard
    rw [Finset.sum_add_distrib] at hle
    linarith

lemma norm_e_le (n : ℕ) : ‖e n‖ ≤ Real.sqrt 2 := by
  refine (norm_le_iff (Real.sqrt_nonneg 2)).mpr fun ⟨k, ⟨p, hp⟩⟩ => ?_
  rw [Real.sq_sqrt (by norm_num)]
  unfold varSqChain varSq
  have hle : ∑ i : Fin k, ((e n).toFun (p i.succ) - (e n).toFun (p i.castSucc)) ^ 2 ≤
      ∑ i : Fin k, ((if p i.succ = n then (1 : ℝ) else 0) + (if p i.castSucc = n then 1 else 0)) := by
    refine Finset.sum_le_sum fun i _ => ?_
    dsimp [e]; split_ifs <;> norm_num
  have h1 : ∑ i : Fin k, (if p i.succ = n then (1 : ℝ) else 0) ≤ 1 := by
    rw [Finset.sum_boole]
    exact_mod_cast (Finset.card_le_one.mpr fun a ha b hb => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Fin.succ_injective _ (hp.injective (ha.trans hb.symm)))
  have h2 : ∑ i : Fin k, (if p i.castSucc = n then (1 : ℝ) else 0) ≤ 1 := by
    rw [Finset.sum_boole]
    exact_mod_cast (Finset.card_le_one.mpr fun a ha b hb => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Fin.castSucc_injective _ (hp.injective (ha.trans hb.symm)))
  rw [Finset.sum_add_distrib] at hle
  linarith

noncomputable def f (n : ℕ) : James where
  toFun k := if k ≤ n then 1 else 0
  tendsto_zero := tendsto_atTop_of_eventually_const (i₀ := n + 1) fun k hk => by
    simp [show ¬(k ≤ n) by omega]
  bdd_var := by
    refine ⟨1, ?_⟩
    rintro _ ⟨⟨k, ⟨p, hp⟩⟩, rfl⟩
    unfold varSqChain varSq
    have hle : ∑ i : Fin k, ((if p i.succ ≤ n then (1 : ℝ) else 0) -
        (if p i.castSucc ≤ n then 1 else 0)) ^ 2 ≤
        ∑ i : Fin k, (if p i.castSucc ≤ n ∧ ¬(p i.succ ≤ n) then (1 : ℝ) else 0) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hlt : p i.castSucc < p i.succ := hp Fin.castSucc_lt_succ
      by_cases h1 : p i.castSucc ≤ n <;> by_cases h2 : p i.succ ≤ n
      · simp [h1, h2]
      · simp [h1, h2]
      · omega
      · simp [h1, h2]
    rw [Finset.sum_boole] at hle
    have hcard : (Finset.univ.filter (fun i : Fin k => p i.castSucc ≤ n ∧ ¬(p i.succ ≤ n))).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle1 : a.succ ≤ b.castSucc := by exact_mod_cast Nat.succ_le_of_lt hlt
        have := hp.monotone hle1
        omega
      · have hle1 : b.succ ≤ a.castSucc := by exact_mod_cast Nat.succ_le_of_lt hgt
        have := hp.monotone hle1
        omega
    have hcast : ((Finset.univ.filter (fun i : Fin k => p i.castSucc ≤ n ∧ ¬(p i.succ ≤ n))).card : ℝ) ≤ 1 := by
      exact_mod_cast hcard
    linarith

lemma norm_f_le_one (n : ℕ) : ‖f n‖ ≤ 1 := by
  refine (norm_le_iff zero_le_one).mpr fun ⟨k, ⟨p, hp⟩⟩ => ?_
  rw [one_pow]
  unfold varSqChain varSq
  have hle : ∑ i : Fin k, ((f n).toFun (p i.succ) - (f n).toFun (p i.castSucc)) ^ 2 ≤
      ∑ i : Fin k, (if p i.castSucc ≤ n ∧ ¬(p i.succ ≤ n) then (1 : ℝ) else 0) := by
    refine Finset.sum_le_sum fun i _ => ?_
    dsimp [f]
    have hlt : p i.castSucc < p i.succ := hp Fin.castSucc_lt_succ
    by_cases h1 : p i.castSucc ≤ n <;> by_cases h2 : p i.succ ≤ n
    · simp [h1, h2]
    · simp [h1, h2]
    · omega
    · simp [h1, h2]
  rw [Finset.sum_boole] at hle
  have hcard : (Finset.univ.filter (fun i : Fin k => p i.castSucc ≤ n ∧ ¬(p i.succ ≤ n))).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle1 : a.succ ≤ b.castSucc := by exact_mod_cast Nat.succ_le_of_lt hlt
      have := hp.monotone hle1; omega
    · have hle1 : b.succ ≤ a.castSucc := by exact_mod_cast Nat.succ_le_of_lt hgt
      have := hp.monotone hle1; omega
  have hcast : ((Finset.univ.filter (fun i : Fin k => p i.castSucc ≤ n ∧ ¬(p i.succ ≤ n))).card : ℝ) ≤ 1 := by
    exact_mod_cast hcard
  linarith

lemma f_sub_f_norm_le {n m : ℕ} (hnm : n ≤ m) : ‖f m - f n‖ ≤ Real.sqrt 2 := by
  refine (norm_le_iff (Real.sqrt_nonneg 2)).mpr fun ⟨k, ⟨p, hp⟩⟩ => ?_
  rw [Real.sq_sqrt (by norm_num)]
  unfold varSqChain varSq
  have hval : ∀ j, (f m - f n).toFun j = if n < j ∧ j ≤ m then 1 else 0 := by
    intro j; simp only [sub_toFun, f]
    by_cases h1 : j ≤ n <;> by_cases h2 : j ≤ m
    · simp [h1, h2]
    · omega
    · simp [h1, h2, show n < j ∧ j ≤ m by omega]
    · simp [h1, h2]
  have hle : ∑ i : Fin k, ((f m - f n).toFun (p i.succ) - (f m - f n).toFun (p i.castSucc)) ^ 2 ≤
      ∑ i : Fin k, ((if p i.castSucc ≤ n ∧ n < p i.succ then (1 : ℝ) else 0) +
        (if p i.castSucc ≤ m ∧ m < p i.succ then 1 else 0)) := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hval, hval]
    have hlt : p i.castSucc < p i.succ := hp Fin.castSucc_lt_succ
    by_cases h1 : p i.castSucc ≤ n <;> by_cases h2 : p i.succ ≤ n <;>
    by_cases h3 : p i.castSucc ≤ m <;> by_cases h4 : p i.succ ≤ m
    all_goals
      first
      | omega
      | (simp only [show (n < p i.succ) ↔ ¬(p i.succ ≤ n) from lt_iff_not_ge,
          show (n < p i.castSucc) ↔ ¬(p i.castSucc ≤ n) from lt_iff_not_ge,
          show (m < p i.succ) ↔ ¬(p i.succ ≤ m) from lt_iff_not_ge,
          h1, h2, h3, h4, not_true_eq_false, not_false_eq_true, and_self, and_false,
          and_true, ↓reduceIte]; norm_num)
  have hcross : ∀ N : ℕ, ∑ i : Fin k, (if p i.castSucc ≤ N ∧ N < p i.succ then (1 : ℝ) else 0) ≤ 1 := by
    intro N
    rw [Finset.sum_boole]
    have hcard : (Finset.univ.filter (fun i : Fin k => p i.castSucc ≤ N ∧ N < p i.succ)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle1 : a.succ ≤ b.castSucc := by exact_mod_cast Nat.succ_le_of_lt hlt
        have := hp.monotone hle1; omega
      · have hle1 : b.succ ≤ a.castSucc := by exact_mod_cast Nat.succ_le_of_lt hgt
        have := hp.monotone hle1; omega
    exact_mod_cast hcard
  rw [Finset.sum_add_distrib] at hle
  linarith [hcross n, hcross m]

/-! #### Monotone tail projection Q_l : (Q_l x)(n) = x(max n (l + 1)) -/

lemma varSq_comp_monotone (x : ℕ → ℝ) (g : ℕ → ℕ) (hg : Monotone g)
    (k : ℕ) (p : Fin (k + 1) → ℕ) (hp : StrictMono p) :
    ∃ c : Chain, varSq (x ∘ g) k p = varSqChain x c ∧
      c.2.1 (Fin.last c.1) = g (p (Fin.last k)) ∧
      (∀ i, g (p 0) ≤ c.2.1 i) := by
  induction k with
  | zero =>
    refine ⟨⟨0, ⟨fun _ => g (p 0), fun i j hij => absurd hij (by omega)⟩⟩, ?_, by simp, fun i => by simp⟩
    simp [varSq, varSqChain]
  | succ k ih =>
    let p' : Fin (k + 1) → ℕ := fun i => p i.castSucc
    have hp' : StrictMono p' := fun i j hij => hp (Fin.castSucc_lt_castSucc_iff.mpr hij)
    rcases ih p' hp' with ⟨⟨r, ⟨q, hq⟩⟩, hvar, hlast, hge⟩
    have hsplit : varSq (x ∘ g) (k + 1) p =
        varSq (x ∘ g) k p' + (x (g (p (Fin.last (k + 1)))) - x (g (p (Fin.last k).castSucc))) ^ 2 := by
      unfold varSq
      rw [Fin.sum_univ_castSucc]
      rfl
    have hlast_le : g (p (Fin.last k).castSucc) ≤ g (p (Fin.last (k + 1))) :=
      hg (hp.monotone (Fin.le_last _))
    rcases eq_or_lt_of_le hlast_le with heq | hlt
    · refine ⟨⟨r, ⟨q, hq⟩⟩, ?_, ?_, ?_⟩
      · rw [hsplit, hvar, heq, sub_self, zero_pow (by norm_num), add_zero]
      · simpa [p', heq] using hlast
      · intro i; exact hge i
    · let q' : Fin (r + 2) → ℕ := Fin.snoc q (g (p (Fin.last (k + 1))))
      have hq' : StrictMono q' := by
        intro i j
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · refine Fin.lastCases ?_ (fun i' => ?_) i
          · intro hij; exact absurd hij (lt_irrefl _)
          · intro _
            simp only [q', Fin.snoc_castSucc, Fin.snoc_last]
            calc q i' ≤ q (Fin.last r) := hq.monotone (Fin.le_last i')
              _ = g (p (Fin.last k).castSucc) := hlast
              _ < g (p (Fin.last (k + 1))) := hlt
        · refine Fin.lastCases ?_ (fun i' => ?_) i
          · intro hij; exact absurd hij (not_lt.mpr (Fin.le_last _))
          · intro hij
            simp only [q', Fin.snoc_castSucc]
            exact hq (Fin.castSucc_lt_castSucc_iff.mp hij)
      refine ⟨⟨r + 1, ⟨q', hq'⟩⟩, ?_, ?_, ?_⟩
      · rw [hsplit, hvar]
        unfold varSqChain varSq
        rw [Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          have h1 : q' i.castSucc.succ = q i.succ := by
            dsimp [q']
            rw [show i.castSucc.succ = i.succ.castSucc from (Fin.succ_castSucc i).symm]
            exact Fin.snoc_castSucc _ _ _
          have h2 : q' i.castSucc.castSucc = q i.castSucc := by
            simp [q']
          change (x (q i.succ) - x (q i.castSucc)) ^ 2 =
            (x (q' i.castSucc.succ) - x (q' i.castSucc.castSucc)) ^ 2
          rw [h1, h2]
        · simp only [q', Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
          have hlast' : q (Fin.last r) = g (p (Fin.last k).castSucc) := hlast
          rw [hlast']
      · simp [q']
      · intro i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · simp only [q', Fin.snoc_last]
          exact hg (hp.monotone (Fin.zero_le _))
        · simp only [q', Fin.snoc_castSucc]
          exact hge i'

lemma varSq_tail_le (x : James) (l : ℕ) :
    ∀ c : Chain, varSqChain (fun n => x.toFun (max n (l + 1))) c ≤ ‖x‖ ^ 2 := by
  intro ⟨k, ⟨p, hp⟩⟩
  have hmono : Monotone (fun n => max n (l + 1)) := fun a b hab => max_le_max_right _ hab
  rcases varSq_comp_monotone x.toFun (fun n => max n (l + 1)) hmono k p hp with ⟨c', hvar, _, _⟩
  show varSq (x.toFun ∘ fun n => max n (l + 1)) k p ≤ ‖x‖ ^ 2
  rw [hvar]
  exact varSqChain_le_norm_sq x c'

noncomputable def QFun (l : ℕ) (x : James) : James where
  toFun n := x.toFun (max n (l + 1))
  tendsto_zero := x.tendsto_zero.comp (tendsto_atTop_mono (fun n => le_max_left n (l + 1)) tendsto_id)
  bdd_var := ⟨‖x‖ ^ 2, by rintro _ ⟨c, rfl⟩; exact varSq_tail_le x l c⟩

lemma norm_QFun_le (l : ℕ) (x : James) : ‖QFun l x‖ ≤ ‖x‖ :=
  (norm_le_iff (norm_nonneg x)).mpr (varSq_tail_le x l)

noncomputable def Q (l : ℕ) : James →L[ℝ] James :=
  LinearMap.mkContinuous
    { toFun := QFun l
      map_add' := fun x y => ext fun n => by simp [QFun]
      map_smul' := fun r x => ext fun n => by simp [QFun] }
    1
    (fun x => by simpa using norm_QFun_le l x)

@[simp] lemma Q_toFun (l : ℕ) (x : James) (n : ℕ) : (Q l x).toFun n = x.toFun (max n (l + 1)) := rfl

lemma norm_Q_le (l : ℕ) (x : James) : ‖Q l x‖ ≤ ‖x‖ := norm_QFun_le l x

lemma opNorm_Q_le_one (l : ℕ) : ‖Q l‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simpa using norm_Q_le l x

lemma Q_f_of_gt {l k : ℕ} (h : l < k) : Q l (f k) = f k := by
  refine ext fun n => ?_
  simp only [Q_toFun, f]
  by_cases hn : n ≤ l + 1
  · rw [max_eq_right hn]
    have h1 : n ≤ k := by omega
    have h2 : l + 1 ≤ k := by omega
    simp [h1, h2]
  · rw [max_eq_left (by omega)]

lemma Q_f_of_le {l k : ℕ} (h : k ≤ l) : Q l (f k) = 0 := by
  refine ext fun n => ?_
  simp only [Q_toFun, f, zero_toFun]
  have h1 : ¬(max n (l + 1) ≤ k) := by omega
  simp [h1]

lemma Q_comp_Q {l₁ l₂ : ℕ} (h : l₁ ≤ l₂) (x : James) : Q l₂ (Q l₁ x) = Q l₂ x := by
  refine ext fun n => ?_
  simp only [Q_toFun]
  congr 1
  omega

lemma norm_Q_anti {l₁ l₂ : ℕ} (h : l₁ ≤ l₂) (x : James) : ‖Q l₂ x‖ ≤ ‖Q l₁ x‖ := by
  rw [← Q_comp_Q h x]
  exact norm_Q_le l₂ (Q l₁ x)

def concatChain (c₁ c₂ : Chain) (h : c₁.2.1 (Fin.last c₁.1) < c₂.2.1 0) : Chain :=
  ⟨c₁.1 + c₂.1 + 1, ⟨fun i =>
    if hi : i.1 ≤ c₁.1 then c₁.2.1 ⟨i.1, by omega⟩
    else c₂.2.1 ⟨i.1 - (c₁.1 + 1), by omega⟩, by
    intro i j hij
    by_cases hi : i.1 ≤ c₁.1 <;> by_cases hj : j.1 ≤ c₁.1
    · simp only [hi, hj, ↓reduceDIte]
      exact c₁.2.2 (show (⟨i.1, _⟩ : Fin (c₁.1 + 1)) < ⟨j.1, _⟩ from hij)
    · simp only [hi, hj, ↓reduceDIte]
      calc c₁.2.1 ⟨i.1, by omega⟩ ≤ c₁.2.1 (Fin.last c₁.1) := c₁.2.2.monotone (Fin.le_last _)
        _ < c₂.2.1 0 := h
        _ ≤ c₂.2.1 ⟨j.1 - (c₁.1 + 1), by omega⟩ := c₂.2.2.monotone (Fin.zero_le _)
    · omega
    · simp only [hi, hj, ↓reduceDIte]
      exact c₂.2.2 (show (⟨i.1 - (c₁.1 + 1), _⟩ : Fin (c₂.1 + 1)) < ⟨j.1 - (c₁.1 + 1), _⟩ by
        change i.1 - (c₁.1 + 1) < j.1 - (c₁.1 + 1); omega)⟩⟩

lemma varSqChain_concat_ge (x : ℕ → ℝ) (c₁ c₂ : Chain)
    (h : c₁.2.1 (Fin.last c₁.1) < c₂.2.1 0) :
    varSqChain x c₁ + varSqChain x c₂ ≤ varSqChain x (concatChain c₁ c₂ h) := by
  unfold varSqChain varSq concatChain
  set q : Fin (c₁.1 + c₂.1 + 2) → ℕ := fun i =>
    if hi : i.1 ≤ c₁.1 then c₁.2.1 ⟨i.1, by omega⟩
    else c₂.2.1 ⟨i.1 - (c₁.1 + 1), by omega⟩
  set s₁ : Finset (Fin (c₁.1 + c₂.1 + 1)) :=
    Finset.univ.image (fun i : Fin c₁.1 => (⟨i.1, by omega⟩ : Fin (c₁.1 + c₂.1 + 1)))
  set s₂ : Finset (Fin (c₁.1 + c₂.1 + 1)) :=
    Finset.univ.image (fun i : Fin c₂.1 => (⟨c₁.1 + 1 + i.1, by omega⟩ : Fin (c₁.1 + c₂.1 + 1)))
  have hdisj : Disjoint s₁ s₂ := by
    rw [Finset.disjoint_left]
    intro a ha hb
    rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨j, _, hEq⟩
    have := congrArg Fin.val hEq
    dsimp at this
    omega
  have hle : ∑ i ∈ s₁ ∪ s₂, (x (q i.succ) - x (q i.castSucc)) ^ 2 ≤
      ∑ i : Fin (c₁.1 + c₂.1 + 1), (x (q i.succ) - x (q i.castSucc)) ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  rw [Finset.sum_union hdisj] at hle
  have hs1 : ∑ i ∈ s₁, (x (q i.succ) - x (q i.castSucc)) ^ 2 =
      ∑ i : Fin c₁.1, (x (c₁.2.1 i.succ) - x (c₁.2.1 i.castSucc)) ^ 2 := by
    rw [Finset.sum_image (by intro a _ b _ hEq; ext; simpa using congrArg Fin.val hEq)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : i.1 + 1 ≤ c₁.1 := by omega
    have h2 : i.1 ≤ c₁.1 := by omega
    simp only [q, Fin.val_succ, Fin.val_castSucc, h1, h2, ↓reduceDIte]
    rfl
  have hs2 : ∑ i ∈ s₂, (x (q i.succ) - x (q i.castSucc)) ^ 2 =
      ∑ i : Fin c₂.1, (x (c₂.2.1 i.succ) - x (c₂.2.1 i.castSucc)) ^ 2 := by
    rw [Finset.sum_image (by intro a _ b _ hEq; ext; have := congrArg Fin.val hEq; dsimp at this; omega)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ¬(c₁.1 + 1 + i.1 + 1 ≤ c₁.1) := by omega
    have h2 : ¬(c₁.1 + 1 + i.1 ≤ c₁.1) := by omega
    simp only [q, Fin.val_succ, Fin.val_castSucc, h1, h2, ↓reduceDIte]
    have e1 : (⟨c₁.1 + 1 + i.1 + 1 - (c₁.1 + 1), by omega⟩ : Fin (c₂.1 + 1)) = i.succ := by
      ext; simp; omega
    have e2 : (⟨c₁.1 + 1 + i.1 - (c₁.1 + 1), by omega⟩ : Fin (c₂.1 + 1)) = i.castSucc := by
      ext; simp
    rw [e1, e2]
  rw [hs1, hs2] at hle
  exact hle

lemma tendsto_norm_Q (x : James) : Tendsto (fun l => ‖Q l x‖) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hnot
  push Not at hnot
  have hge : ∀ l, ε ≤ ‖Q l x‖ := by
    intro l
    rcases hnot l with ⟨m, hm, hdist⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdist
    exact hdist.trans (norm_Q_anti hm x)
  have hstep : ∀ L : ℕ, ∃ c : Chain, (∀ i, L < c.2.1 i) ∧ ε ^ 2 / 2 ≤ varSqChain x.toFun c := by
    intro L
    have hnorm : ε ^ 2 ≤ (‖Q L x‖) ^ 2 := sq_le_sq' (by linarith [norm_nonneg (Q L x)]) (hge L)
    rw [norm_eq, jNorm_sq] at hnorm
    have hlt : ε ^ 2 / 2 < ⨆ c : Chain, varSqChain (Q L x).toFun c := by nlinarith
    rcases exists_lt_of_lt_ciSup hlt with ⟨c, hc⟩
    have hmono : Monotone (fun n => max n (L + 1)) := fun a b hab => max_le_max_right _ hab
    rcases varSq_comp_monotone x.toFun (fun n => max n (L + 1)) hmono c.1 c.2.1 c.2.2 with
      ⟨c', hvar, _, hc'ge⟩
    refine ⟨c', fun i => ?_, ?_⟩
    · have := hc'ge i
      omega
    · have hEq : varSqChain (Q L x).toFun c = varSqChain x.toFun c' := hvar
      linarith
  have hiter : ∀ N : ℕ, ∃ c : Chain, (N : ℝ) * (ε ^ 2 / 2) ≤ varSqChain x.toFun c := by
    intro N
    induction N with
    | zero => exact ⟨emptyChain, by simp [varSqChain_empty]⟩
    | succ N ih =>
      rcases ih with ⟨c₁, hc₁⟩
      rcases hstep (c₁.2.1 (Fin.last c₁.1)) with ⟨c₂, hc₂gt, hc₂⟩
      refine ⟨concatChain c₁ c₂ (hc₂gt 0), ?_⟩
      have hcat := varSqChain_concat_ge x.toFun c₁ c₂ (hc₂gt 0)
      push_cast
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (‖x‖ ^ 2 / (ε ^ 2 / 2))
  rcases hiter N with ⟨c, hc⟩
  have hle := varSqChain_le_norm_sq x c
  have hpos : 0 < ε ^ 2 / 2 := by positivity
  have hgt : ‖x‖ ^ 2 < (N : ℝ) * (ε ^ 2 / 2) := (div_lt_iff₀ hpos).mp hN
  linarith

/-! #### Standard basis tail projection R_l : (R_l x)(n) = if n < l then 0 else x(n) -/

lemma varSq_RFun_le (x : James) (l : ℕ) (c : Chain) :
    varSqChain (fun n => if n < l then 0 else x.toFun n) c ≤
      (if l = 0 then ‖x‖ ^ 2 else ‖Q (l - 1) x‖ ^ 2) +
        (⨆ n : {n : ℕ // l ≤ n}, |x.toFun n.1|) ^ 2 := by
  set y : ℕ → ℝ := fun n => if n < l then 0 else x.toFun n
  set M : ℝ := ⨆ n : {n : ℕ // l ≤ n}, |x.toFun n.1|
  have hMbdd : BddAbove (Set.range (fun n : {n : ℕ // l ≤ n} => |x.toFun n.1|)) :=
    ⟨‖x‖, by rintro _ ⟨n, rfl⟩; exact abs_toFun_le_norm x n.1⟩
  have hM_ge : ∀ n ≥ l, |x.toFun n| ≤ M := fun n hn => le_ciSup hMbdd ⟨n, hn⟩
  have hM_nonneg : 0 ≤ M := (abs_nonneg _).trans (hM_ge l le_rfl)
  rcases c with ⟨k, ⟨p, hp⟩⟩
  unfold varSqChain varSq
  set sCross : Finset (Fin k) := Finset.univ.filter fun i => p i.castSucc < l ∧ l ≤ p i.succ
  set sTail : Finset (Fin k) := Finset.univ.filter fun i => l ≤ p i.castSucc
  have hsplit : ∑ i : Fin k, (y (p i.succ) - y (p i.castSucc)) ^ 2 ≤
      ∑ i ∈ sTail, (y (p i.succ) - y (p i.castSucc)) ^ 2 +
      ∑ i ∈ sCross, (y (p i.succ) - y (p i.castSucc)) ^ 2 := by
    have hsub : ∀ i : Fin k, (y (p i.succ) - y (p i.castSucc)) ^ 2 =
        (if i ∈ sTail then (y (p i.succ) - y (p i.castSucc)) ^ 2 else 0) +
        (if i ∈ sCross then (y (p i.succ) - y (p i.castSucc)) ^ 2 else 0) := by
      intro i
      have hlt : p i.castSucc < p i.succ := hp Fin.castSucc_lt_succ
      by_cases h1 : l ≤ p i.castSucc
      · have h2 : l ≤ p i.succ := by omega
        simp [sTail, sCross, h1, show ¬(p i.castSucc < l) by omega]
      · by_cases h2 : l ≤ p i.succ
        · simp [sTail, sCross, h1, h2, show p i.castSucc < l by omega]
        · have h3 : p i.castSucc < l := by omega
          have h4 : p i.succ < l := by omega
          simp [sTail, sCross, y, h1, h2, h3, h4]
    calc ∑ i : Fin k, (y (p i.succ) - y (p i.castSucc)) ^ 2
        = ∑ i : Fin k, ((if i ∈ sTail then (y (p i.succ) - y (p i.castSucc)) ^ 2 else 0) +
            (if i ∈ sCross then (y (p i.succ) - y (p i.castSucc)) ^ 2 else 0)) :=
          Finset.sum_congr rfl fun i _ => hsub i
      _ = (∑ i : Fin k, if i ∈ sTail then (y (p i.succ) - y (p i.castSucc)) ^ 2 else 0) +
          (∑ i : Fin k, if i ∈ sCross then (y (p i.succ) - y (p i.castSucc)) ^ 2 else 0) :=
          Finset.sum_add_distrib
      _ = ∑ i ∈ sTail, (y (p i.succ) - y (p i.castSucc)) ^ 2 +
          ∑ i ∈ sCross, (y (p i.succ) - y (p i.castSucc)) ^ 2 := by
          simp
      _ ≤ _ := le_rfl
  have hcross_card : sCross.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    simp only [sCross, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : a.succ ≤ b.castSucc := by exact_mod_cast Nat.succ_le_of_lt hlt
      have := hp.monotone this; omega
    · have : b.succ ≤ a.castSucc := by exact_mod_cast Nat.succ_le_of_lt hgt
      have := hp.monotone this; omega
  have hcross_le : ∑ i ∈ sCross, (y (p i.succ) - y (p i.castSucc)) ^ 2 ≤ M ^ 2 := by
    have hterm : ∀ i ∈ sCross, (y (p i.succ) - y (p i.castSucc)) ^ 2 ≤ M ^ 2 := by
      intro i hi
      simp only [sCross, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [y, hi.1, ↓reduceIte, show ¬(p i.succ < l) by omega, sub_zero]
      have h1 := hM_ge (p i.succ) hi.2
      rw [← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (x.toFun (p i.succ))]) h1
    calc ∑ i ∈ sCross, (y (p i.succ) - y (p i.castSucc)) ^ 2
        ≤ ∑ _i ∈ sCross, M ^ 2 := Finset.sum_le_sum hterm
      _ = (sCross.card : ℝ) * M ^ 2 := by simp
      _ ≤ 1 * M ^ 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcross_card) (sq_nonneg _)
      _ = M ^ 2 := one_mul _
  have htail_le : ∑ i ∈ sTail, (y (p i.succ) - y (p i.castSucc)) ^ 2 ≤
      if l = 0 then ‖x‖ ^ 2 else ‖Q (l - 1) x‖ ^ 2 := by
    split_ifs with hl
    · calc ∑ i ∈ sTail, (y (p i.succ) - y (p i.castSucc)) ^ 2
          = ∑ i ∈ sTail, (x.toFun (p i.succ) - x.toFun (p i.castSucc)) ^ 2 := by
            refine Finset.sum_congr rfl fun i hi => ?_
            simp [y, hl]
        _ ≤ ∑ i : Fin k, (x.toFun (p i.succ) - x.toFun (p i.castSucc)) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
        _ ≤ ‖x‖ ^ 2 := varSqChain_le_norm_sq x ⟨k, ⟨p, hp⟩⟩
    · have hl1 : l - 1 + 1 = l := by omega
      calc ∑ i ∈ sTail, (y (p i.succ) - y (p i.castSucc)) ^ 2
          = ∑ i ∈ sTail, ((Q (l - 1) x).toFun (p i.succ) - (Q (l - 1) x).toFun (p i.castSucc)) ^ 2 := by
            refine Finset.sum_congr rfl fun i hi => ?_
            simp only [sTail, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            have h2 : l ≤ p i.succ := hi.trans (hp.monotone (Fin.castSucc_lt_succ (i := i)).le)
            simp only [y, Q_toFun, hl1, show ¬(p i.castSucc < l) by omega, show ¬(p i.succ < l) by omega,
              ↓reduceIte, max_eq_left hi, max_eq_left h2]
        _ ≤ ∑ i : Fin k, ((Q (l - 1) x).toFun (p i.succ) - (Q (l - 1) x).toFun (p i.castSucc)) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
        _ ≤ ‖Q (l - 1) x‖ ^ 2 := varSqChain_le_norm_sq (Q (l - 1) x) ⟨k, ⟨p, hp⟩⟩
  linarith

noncomputable def RFun (l : ℕ) (x : James) : James where
  toFun n := if n < l then 0 else x.toFun n
  tendsto_zero := by
    refine x.tendsto_zero.congr' (eventually_atTop.mpr ⟨l, fun n hn => ?_⟩)
    simp [show ¬(n < l) by omega]
  bdd_var := ⟨2 * ‖x‖ ^ 2, by
    rintro _ ⟨c, rfl⟩
    have h1 := varSq_RFun_le x l c
    have h2 : (if l = 0 then ‖x‖ ^ 2 else ‖Q (l - 1) x‖ ^ 2) ≤ ‖x‖ ^ 2 := by
      split_ifs
      · exact le_rfl
      · exact sq_le_sq' (by linarith [norm_nonneg (Q (l - 1) x), norm_nonneg x]) (norm_Q_le _ x)
    have h3 : (⨆ n : {n : ℕ // l ≤ n}, |x.toFun n.1|) ≤ ‖x‖ :=
      ciSup_le fun n => abs_toFun_le_norm x n.1
    have h4 : 0 ≤ ⨆ n : {n : ℕ // l ≤ n}, |x.toFun n.1| := by
      have hbdd : BddAbove (Set.range (fun n : {n : ℕ // l ≤ n} => |x.toFun n.1|)) :=
        ⟨‖x‖, by rintro _ ⟨n, rfl⟩; exact abs_toFun_le_norm x n.1⟩
      exact (abs_nonneg _).trans (le_ciSup hbdd ⟨l, le_rfl⟩)
    have h5 : (⨆ n : {n : ℕ // l ≤ n}, |x.toFun n.1|) ^ 2 ≤ ‖x‖ ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg x]) h3
    linarith⟩

lemma norm_RFun_le (l : ℕ) (x : James) : ‖RFun l x‖ ≤ Real.sqrt 2 * ‖x‖ := by
  refine (norm_le_iff (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg x))).mpr fun c => ?_
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have h1 := varSq_RFun_le x l c
  have h2 : (if l = 0 then ‖x‖ ^ 2 else ‖Q (l - 1) x‖ ^ 2) ≤ ‖x‖ ^ 2 := by
    split_ifs
    · exact le_rfl
    · exact sq_le_sq' (by linarith [norm_nonneg (Q (l - 1) x), norm_nonneg x]) (norm_Q_le _ x)
  have h3 : (⨆ n : {n : ℕ // l ≤ n}, |x.toFun n.1|) ≤ ‖x‖ :=
    ciSup_le fun n => abs_toFun_le_norm x n.1
  have h4 : 0 ≤ ⨆ n : {n : ℕ // l ≤ n}, |x.toFun n.1| := by
    have hbdd : BddAbove (Set.range (fun n : {n : ℕ // l ≤ n} => |x.toFun n.1|)) :=
      ⟨‖x‖, by rintro _ ⟨n, rfl⟩; exact abs_toFun_le_norm x n.1⟩
    exact (abs_nonneg _).trans (le_ciSup hbdd ⟨l, le_rfl⟩)
  have h5 : (⨆ n : {n : ℕ // l ≤ n}, |x.toFun n.1|) ^ 2 ≤ ‖x‖ ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg x]) h3
  change varSqChain (fun n => if n < l then 0 else x.toFun n) c ≤ 2 * ‖x‖ ^ 2
  linarith

noncomputable def R (l : ℕ) : James →L[ℝ] James :=
  LinearMap.mkContinuous
    { toFun := RFun l
      map_add' := fun x y => ext fun n => by dsimp [RFun]; split_ifs <;> simp
      map_smul' := fun r x => ext fun n => by dsimp [RFun]; split_ifs <;> simp }
    (Real.sqrt 2)
    (fun x => norm_RFun_le l x)

@[simp] lemma R_toFun (l : ℕ) (x : James) (n : ℕ) :
    (R l x).toFun n = if n < l then 0 else x.toFun n := rfl

lemma tendsto_norm_R (x : James) : Tendsto (fun l => ‖R l x‖) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hQ := Metric.tendsto_atTop.mp (tendsto_norm_Q x) (ε / 2) (by linarith)
  have h0 := Metric.tendsto_atTop.mp x.tendsto_zero (ε / 2) (by linarith)
  rcases hQ with ⟨L₁, hL₁⟩
  rcases h0 with ⟨L₂, hL₂⟩
  refine ⟨max (L₁ + 1) L₂, fun l hl => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hlpos : l ≠ 0 := by omega
  have hQle : ‖Q (l - 1) x‖ < ε / 2 := by
    have := hL₁ (l - 1) (by omega)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
  have hMle : (⨆ n : {n : ℕ // l ≤ n}, |x.toFun n.1|) ≤ ε / 2 := by
    refine ciSup_le fun ⟨n, hn⟩ => ?_
    have := hL₂ n (by omega)
    rw [Real.dist_eq, sub_zero] at this
    exact this.le
  have hMnn : 0 ≤ ⨆ n : {n : ℕ // l ≤ n}, |x.toFun n.1| := by
    have hbdd : BddAbove (Set.range (fun n : {n : ℕ // l ≤ n} => |x.toFun n.1|)) :=
      ⟨‖x‖, by rintro _ ⟨n, rfl⟩; exact abs_toFun_le_norm x n.1⟩
    exact (abs_nonneg _).trans (le_ciSup hbdd ⟨l, le_rfl⟩)
  have hnorm : ‖R l x‖ ≤ Real.sqrt ((ε / 2) ^ 2 + (ε / 2) ^ 2) := by
    refine (norm_le_iff (Real.sqrt_nonneg _)).mpr fun c => ?_
    rw [Real.sq_sqrt (by positivity)]
    have h1 := varSq_RFun_le x l c
    rw [if_neg hlpos] at h1
    have h2 : ‖Q (l - 1) x‖ ^ 2 ≤ (ε / 2) ^ 2 := sq_le_sq' (by linarith [norm_nonneg (Q (l - 1) x)]) hQle.le
    have h3 : (⨆ n : {n : ℕ // l ≤ n}, |x.toFun n.1|) ^ 2 ≤ (ε / 2) ^ 2 :=
      sq_le_sq' (by linarith) hMle
    change varSqChain (fun n => if n < l then 0 else x.toFun n) c ≤ (ε / 2) ^ 2 + (ε / 2) ^ 2
    linarith
  have hsq : Real.sqrt ((ε / 2) ^ 2 + (ε / 2) ^ 2) < ε := by
    rw [Real.sqrt_lt' hε]
    nlinarith
  exact hnorm.trans_lt hsq

lemma sub_R_eq_sum_e (l : ℕ) (x : James) :
    x - R l x = ∑ n ∈ Finset.range l, x.toFun n • e n := by
  refine ext fun k => ?_
  rw [sub_toFun, R_toFun, sum_toFun]
  by_cases hk : k < l
  · rw [if_pos hk, sub_zero]
    rw [Finset.sum_eq_single k]
    · simp [e]
    · intro b _ hbk; simp [e, Ne.symm hbk]
    · intro hmem; exact absurd (Finset.mem_range.mpr hk) hmem
  · rw [if_neg hk, sub_self]
    symm
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbl : b < l := Finset.mem_range.mp hb
    simp [e, show k ≠ b by omega]

/-! ### Module 2: Shrinking basis and J** = J ⊕ ℝ·one -/

noncomputable def evalCLM (n : ℕ) : StrongDual ℝ James :=
  LinearMap.mkContinuous
    { toFun := fun x => x.toFun n
      map_add' := fun x y => add_toFun x y n
      map_smul' := fun r x => smul_toFun r x n }
    1
    (fun x => by simpa [Real.norm_eq_abs] using abs_toFun_le_norm x n)

@[simp] lemma evalCLM_apply (n : ℕ) (x : James) : evalCLM n x = x.toFun n := rfl

lemma opNorm_evalCLM_le_one (n : ℕ) : ‖evalCLM n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    simpa [Real.norm_eq_abs] using abs_toFun_le_norm x n

lemma disjoint_blocks_norm_sq_le {N : ℕ} (a b : Fin N → ℕ) (u : Fin N → James)
    (_hab : ∀ k, a k ≤ b k)
    (hgap : ∀ k₁ k₂ : Fin N, k₁ < k₂ → b k₁ + 1 < a k₂)
    (hsupp : ∀ k n, (u k).toFun n ≠ 0 → a k ≤ n ∧ n ≤ b k)
    (hunit : ∀ k, ‖u k‖ ≤ 1) :
    ‖∑ k : Fin N, u k‖ ^ 2 ≤ 5 * (N : ℝ) := by
  have hle : ‖∑ k : Fin N, u k‖ ≤ Real.sqrt (5 * (N : ℝ)) := by
    refine (norm_le_iff (Real.sqrt_nonneg _)).mpr fun ⟨m, ⟨p, hp⟩⟩ => ?_
    rw [Real.sq_sqrt (by positivity)]
    unfold varSqChain varSq
    set S := ∑ k : Fin N, u k
    have hS : ∀ n, S.toFun n = ∑ k : Fin N, (u k).toFun n := fun n => sum_toFun _ _ n
    -- For each n, at most one k has (u k).toFun n ≠ 0
    have huniq : ∀ n k₁ k₂, (u k₁).toFun n ≠ 0 → (u k₂).toFun n ≠ 0 → k₁ = k₂ := by
      intro n k₁ k₂ h1 h2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hsupp k₁ n h1; have := hsupp k₂ n h2; have := hgap k₁ k₂ hlt; omega
      · have := hsupp k₁ n h1; have := hsupp k₂ n h2; have := hgap k₂ k₁ hgt; omega
    -- Classify each step i : Fin m into:
    -- (1) inside a single block k: a k ≤ p i.castSucc ∧ p i.succ ≤ b k
    -- (2) cross-block or outside: contribute at most 2 * S(p i.succ)^2 + 2 * S(p i.castSucc)^2
    -- Wait: even simpler! Every step i is EITHER:
    --   inBlock k i : (a k ≤ p i.castSucc ∧ p i.succ ≤ b k)  (for a unique k)
    --   or NOT in any block: then either S(p i.castSucc) = 0, or p i.castSucc is in block k and p i.succ > b k (AT MOST ONE i per k!)
    --   and either S(p i.succ) = 0, or p i.succ is in block k and p i.castSucc < a k (AT MOST ONE i per k!).
    let exitBlock (k : Fin N) (i : Fin m) : Prop :=
      a k ≤ p i.castSucc ∧ p i.castSucc ≤ b k ∧ b k < p i.succ
    let enterBlock (k : Fin N) (i : Fin m) : Prop :=
      p i.castSucc < a k ∧ a k ≤ p i.succ ∧ p i.succ ≤ b k
    let inBlock (k : Fin N) (i : Fin m) : Prop :=
      a k ≤ p i.castSucc ∧ p i.succ ≤ b k
    classical
    have hstep_bound : ∀ i : Fin m, (S.toFun (p i.succ) - S.toFun (p i.castSucc)) ^ 2 ≤
        ∑ k : Fin N,
          ((if inBlock k i then ((u k).toFun (p i.succ) - (u k).toFun (p i.castSucc)) ^ 2 else 0) +
           (if exitBlock k i then (2 : ℝ) else 0) +
           (if enterBlock k i then (2 : ℝ) else 0)) := by
      intro i
      have hlt : p i.castSucc < p i.succ := hp Fin.castSucc_lt_succ
      by_cases hex : ∃ k, inBlock k i
      · rcases hex with ⟨k₀, hk₀⟩
        have hS1 : S.toFun (p i.castSucc) = (u k₀).toFun (p i.castSucc) := by
          rw [hS]
          refine Finset.sum_eq_single k₀ (fun k _ hkk => ?_) (fun h => absurd (Finset.mem_univ _) h)
          by_contra hne
          have h1 := hsupp k (p i.castSucc) hne
          rcases lt_or_gt_of_ne hkk with hlt' | hgt'
          · have := hgap k k₀ hlt'; omega
          · have := hgap k₀ k hgt'; omega
        have hS2 : S.toFun (p i.succ) = (u k₀).toFun (p i.succ) := by
          rw [hS]
          refine Finset.sum_eq_single k₀ (fun k _ hkk => ?_) (fun h => absurd (Finset.mem_univ _) h)
          by_contra hne
          have h1 := hsupp k (p i.succ) hne
          rcases lt_or_gt_of_ne hkk with hlt' | hgt'
          · have := hgap k k₀ hlt'; omega
          · have := hgap k₀ k hgt'; omega
        rw [hS1, hS2]
        have hmem : ((u k₀).toFun (p i.succ) - (u k₀).toFun (p i.castSucc)) ^ 2 ≤
            (if inBlock k₀ i then ((u k₀).toFun (p i.succ) - (u k₀).toFun (p i.castSucc)) ^ 2 else 0) +
            (if exitBlock k₀ i then (2 : ℝ) else 0) + (if enterBlock k₀ i then (2 : ℝ) else 0) := by
          rw [if_pos hk₀]
          have : 0 ≤ (if exitBlock k₀ i then (2 : ℝ) else 0) := by split_ifs <;> norm_num
          have : 0 ≤ (if enterBlock k₀ i then (2 : ℝ) else 0) := by split_ifs <;> norm_num
          linarith
        refine hmem.trans (Finset.single_le_sum (f := fun k : Fin N =>
            (if inBlock k i then ((u k).toFun (p i.succ) - (u k).toFun (p i.castSucc)) ^ 2 else 0) +
            (if exitBlock k i then (2 : ℝ) else 0) +
            (if enterBlock k i then (2 : ℝ) else 0)) (fun k _ => ?_) (Finset.mem_univ k₀))
        have h1 : 0 ≤ (if inBlock k i then ((u k).toFun (p i.succ) - (u k).toFun (p i.castSucc)) ^ 2 else 0) := by
          split_ifs; exact sq_nonneg _; exact le_rfl
        have h2 : 0 ≤ (if exitBlock k i then (2 : ℝ) else 0) := by split_ifs <;> norm_num
        have h3 : 0 ≤ (if enterBlock k i then (2 : ℝ) else 0) := by split_ifs <;> norm_num
        linarith
      · push Not at hex
        have h2a : 2 * (S.toFun (p i.castSucc)) ^ 2 ≤ ∑ k : Fin N, (if exitBlock k i then (2 : ℝ) else 0) := by
          by_cases h0 : S.toFun (p i.castSucc) = 0
          · rw [h0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
            exact Finset.sum_nonneg fun k _ => by split_ifs <;> norm_num
          · rw [hS] at h0
            have ⟨k₀, _, hk₀ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
            have h1 := hsupp k₀ (p i.castSucc) hk₀ne
            have hexit : exitBlock k₀ i := by
              refine ⟨h1.1, h1.2, ?_⟩
              by_contra hle
              exact hex k₀ ⟨h1.1, by omega⟩
            have hS1 : S.toFun (p i.castSucc) = (u k₀).toFun (p i.castSucc) := by
              rw [hS]
              refine Finset.sum_eq_single k₀ (fun k _ hkk => ?_) (fun h => absurd (Finset.mem_univ _) h)
              by_contra hne; exact hkk (huniq _ k k₀ hne hk₀ne)
            have habs : |S.toFun (p i.castSucc)| ≤ 1 := by
              rw [hS1]; exact (abs_toFun_le_norm (u k₀) _).trans (hunit k₀)
            have hsq : (S.toFun (p i.castSucc)) ^ 2 ≤ 1 := by
              rw [← sq_abs]; nlinarith [abs_nonneg (S.toFun (p i.castSucc))]
            calc 2 * (S.toFun (p i.castSucc)) ^ 2 ≤ 2 := by linarith
              _ = if exitBlock k₀ i then (2 : ℝ) else 0 := (if_pos hexit).symm
              _ ≤ ∑ k : Fin N, (if exitBlock k i then (2 : ℝ) else 0) :=
                Finset.single_le_sum (f := fun k : Fin N => if exitBlock k i then (2 : ℝ) else 0)
                  (fun k _ => by split_ifs <;> norm_num) (Finset.mem_univ k₀)
        have h2b : 2 * (S.toFun (p i.succ)) ^ 2 ≤ ∑ k : Fin N, (if enterBlock k i then (2 : ℝ) else 0) := by
          by_cases h0 : S.toFun (p i.succ) = 0
          · rw [h0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
            exact Finset.sum_nonneg fun k _ => by split_ifs <;> norm_num
          · rw [hS] at h0
            have ⟨k₀, _, hk₀ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
            have h1 := hsupp k₀ (p i.succ) hk₀ne
            have henter : enterBlock k₀ i := by
              refine ⟨?_, h1.1, h1.2⟩
              by_contra hge
              exact hex k₀ ⟨by omega, h1.2⟩
            have hS2 : S.toFun (p i.succ) = (u k₀).toFun (p i.succ) := by
              rw [hS]
              refine Finset.sum_eq_single k₀ (fun k _ hkk => ?_) (fun h => absurd (Finset.mem_univ _) h)
              by_contra hne; exact hkk (huniq _ k k₀ hne hk₀ne)
            have habs : |S.toFun (p i.succ)| ≤ 1 := by
              rw [hS2]; exact (abs_toFun_le_norm (u k₀) _).trans (hunit k₀)
            have hsq : (S.toFun (p i.succ)) ^ 2 ≤ 1 := by
              rw [← sq_abs]; nlinarith [abs_nonneg (S.toFun (p i.succ))]
            calc 2 * (S.toFun (p i.succ)) ^ 2 ≤ 2 := by linarith
              _ = if enterBlock k₀ i then (2 : ℝ) else 0 := (if_pos henter).symm
              _ ≤ ∑ k : Fin N, (if enterBlock k i then (2 : ℝ) else 0) :=
                Finset.single_le_sum (f := fun k : Fin N => if enterBlock k i then (2 : ℝ) else 0)
                  (fun k _ => by split_ifs <;> norm_num) (Finset.mem_univ k₀)
        have hsum_add : ∑ k : Fin N,
            ((if inBlock k i then ((u k).toFun (p i.succ) - (u k).toFun (p i.castSucc)) ^ 2 else 0) +
             (if exitBlock k i then (2 : ℝ) else 0) +
             (if enterBlock k i then (2 : ℝ) else 0)) ≥
            (∑ k : Fin N, if exitBlock k i then (2 : ℝ) else 0) +
            (∑ k : Fin N, if enterBlock k i then (2 : ℝ) else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          have hnn : 0 ≤ ∑ k : Fin N, if inBlock k i then
              ((u k).toFun (p i.succ) - (u k).toFun (p i.castSucc)) ^ 2 else 0 :=
            Finset.sum_nonneg fun k _ => by split_ifs; exact sq_nonneg _; exact le_rfl
          linarith
        nlinarith [sq_nonneg (S.toFun (p i.succ) + S.toFun (p i.castSucc))]
    calc ∑ i : Fin m, (S.toFun (p i.succ) - S.toFun (p i.castSucc)) ^ 2
        ≤ ∑ i : Fin m, ∑ k : Fin N,
            ((if inBlock k i then ((u k).toFun (p i.succ) - (u k).toFun (p i.castSucc)) ^ 2 else 0) +
             (if exitBlock k i then (2 : ℝ) else 0) +
             (if enterBlock k i then (2 : ℝ) else 0)) := Finset.sum_le_sum fun i _ => hstep_bound i
      _ = ∑ k : Fin N, ∑ i : Fin m,
            ((if inBlock k i then ((u k).toFun (p i.succ) - (u k).toFun (p i.castSucc)) ^ 2 else 0) +
             (if exitBlock k i then (2 : ℝ) else 0) +
             (if enterBlock k i then (2 : ℝ) else 0)) := Finset.sum_comm
      _ ≤ ∑ k : Fin N, (5 : ℝ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          have h1 : ∑ i : Fin m, (if inBlock k i then
              ((u k).toFun (p i.succ) - (u k).toFun (p i.castSucc)) ^ 2 else 0) ≤ 1 := by
            calc ∑ i : Fin m, (if inBlock k i then
                  ((u k).toFun (p i.succ) - (u k).toFun (p i.castSucc)) ^ 2 else 0)
                ≤ ∑ i : Fin m, ((u k).toFun (p i.succ) - (u k).toFun (p i.castSucc)) ^ 2 :=
                  Finset.sum_le_sum fun i _ => by split_ifs; exact le_rfl; exact sq_nonneg _
              _ ≤ ‖u k‖ ^ 2 := varSqChain_le_norm_sq (u k) ⟨m, ⟨p, hp⟩⟩
              _ ≤ 1 := by nlinarith [hunit k, norm_nonneg (u k)]
          have h2 : ∑ i : Fin m, (if exitBlock k i then (2 : ℝ) else 0) ≤ 2 := by
            have hcard : (Finset.univ.filter (fun i : Fin m => exitBlock k i)).card ≤ 1 := by
              refine Finset.card_le_one.mpr fun i hi j hj => ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, exitBlock] at hi hj
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have : i.succ ≤ j.castSucc := by exact_mod_cast Nat.succ_le_of_lt hlt
                have := hp.monotone this; omega
              · have : j.succ ≤ i.castSucc := by exact_mod_cast Nat.succ_le_of_lt hgt
                have := hp.monotone this; omega
            rw [← Finset.sum_filter]
            simp only [Finset.sum_const, nsmul_eq_mul]
            have : ((Finset.univ.filter (fun i : Fin m => exitBlock k i)).card : ℝ) ≤ 1 := by
              exact_mod_cast hcard
            linarith
          have h3 : ∑ i : Fin m, (if enterBlock k i then (2 : ℝ) else 0) ≤ 2 := by
            have hcard : (Finset.univ.filter (fun i : Fin m => enterBlock k i)).card ≤ 1 := by
              refine Finset.card_le_one.mpr fun i hi j hj => ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, enterBlock] at hi hj
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have : i.succ ≤ j.castSucc := by exact_mod_cast Nat.succ_le_of_lt hlt
                have := hp.monotone this; omega
              · have : j.succ ≤ i.castSucc := by exact_mod_cast Nat.succ_le_of_lt hgt
                have := hp.monotone this; omega
            rw [← Finset.sum_filter]
            simp only [Finset.sum_const, nsmul_eq_mul]
            have : ((Finset.univ.filter (fun i : Fin m => enterBlock k i)).card : ℝ) ≤ 1 := by
              exact_mod_cast hcard
            linarith
          linarith
      _ = 5 * (N : ℝ) := by simp [mul_comm]
  calc ‖∑ k : Fin N, u k‖ ^ 2 ≤ (Real.sqrt (5 * (N : ℝ))) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (∑ k : Fin N, u k), Real.sqrt_nonneg (5 * (N : ℝ))]) hle
    _ = 5 * (N : ℝ) := Real.sq_sqrt (by positivity)

lemma tendsto_opNorm_comp_R (φ : StrongDual ℝ James) :
    Tendsto (fun l => ‖φ.comp (R l)‖) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hnot
  push Not at hnot
  have hge : ∀ L : ℕ, ∃ l ≥ L, ε ≤ ‖φ.comp (R l)‖ := by
    intro L
    rcases hnot L with ⟨l, hl, hdist⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdist
    exact ⟨l, hl, hdist⟩
  have hblock : ∀ L : ℕ, ∃ (a b : ℕ) (u : James),
      L ≤ a ∧ a ≤ b ∧ (∀ n, u.toFun n ≠ 0 → a ≤ n ∧ n ≤ b) ∧ ‖u‖ ≤ 1 ∧ ε / 8 ≤ φ u := by
    intro L
    rcases hge L with ⟨l, hl, hnorm⟩
    have hlt : ε / 2 < ‖φ.comp (R l)‖ := by linarith
    have hex : ∃ x : James, ‖x‖ ≤ 1 ∧ ε / 2 < |(φ.comp (R l)) x| := by
      by_contra hall
      push Not at hall
      have : ‖φ.comp (R l)‖ ≤ ε / 2 :=
        ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun x => by
          by_cases hx : x = 0
          · simp [hx]
          · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
            have h1 := hall (‖x‖⁻¹ • x) (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos), inv_mul_cancel₀ hxpos.ne'])
            rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hxpos)] at h1
            have h2 : |(φ.comp (R l)) x| ≤ ε / 2 * ‖x‖ := by
              calc |(φ.comp (R l)) x| = ‖x‖ * (‖x‖⁻¹ * |(φ.comp (R l)) x|) := by field_simp
                _ ≤ ‖x‖ * (ε / 2) := mul_le_mul_of_nonneg_left h1 hxpos.le
                _ = ε / 2 * ‖x‖ := mul_comm _ _
            simpa [Real.norm_eq_abs] using h2
      linarith
    rcases hex with ⟨x, hxnorm, hxval⟩
    set x' : James := if 0 ≤ φ (R l x) then x else -x
    have hx'norm : ‖x'‖ ≤ 1 := by dsimp [x']; split_ifs <;> simpa
    have hx'val : ε / 2 < φ (R l x') := by
      dsimp [x']; split_ifs with h
      · simpa [abs_of_nonneg h] using hxval
      · push Not at h; simp only [map_neg] at hxval ⊢; simpa [abs_of_neg h] using hxval
    set y : James := R l x'
    have hynorm : ‖y‖ ≤ Real.sqrt 2 := (norm_RFun_le l x').trans (by nlinarith [Real.sqrt_nonneg 2])
    have hyR : Tendsto (fun m => ‖R m y‖) atTop (nhds 0) := tendsto_norm_R y
    have hδ : 0 < min (ε / (4 * (‖φ‖ + 1))) (1 / 2) := lt_min (by positivity) (by norm_num)
    rcases (Metric.tendsto_atTop.mp hyR _ hδ) with ⟨M, hM⟩
    set b := max M (l + 1)
    have hRb : ‖R (b + 1) y‖ < min (ε / (4 * (‖φ‖ + 1))) (1 / 2) := by
      have := hM (b + 1) (by omega)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
    set v : James := y - R (b + 1) y
    have hv_norm : ‖v‖ ≤ 2 := by
      have h1 : ‖v‖ ≤ ‖y‖ + ‖R (b + 1) y‖ := norm_sub_le _ _
      have hsq : Real.sqrt 2 ≤ 3 / 2 := by
        rw [Real.sqrt_le_iff]; constructor <;> norm_num
      have h2 : ‖R (b + 1) y‖ < 1 / 2 := hRb.trans_le (min_le_right _ _)
      linarith
    have hφRb : |φ (R (b + 1) y)| ≤ ε / 4 := by
      have h1 : |φ (R (b + 1) y)| ≤ ‖φ‖ * ‖R (b + 1) y‖ := by
        simpa [Real.norm_eq_abs] using φ.le_opNorm (R (b + 1) y)
      have h2 : ‖R (b + 1) y‖ ≤ ε / (4 * (‖φ‖ + 1)) := (hRb.trans_le (min_le_left _ _)).le
      have h3 : ‖φ‖ * (ε / (4 * (‖φ‖ + 1))) ≤ ε / 4 := by
        have hpos : (0 : ℝ) < ‖φ‖ + 1 := by linarith [norm_nonneg φ]
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [norm_nonneg φ]
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 (norm_nonneg φ)).trans h3)
    have hφv : ε / 4 ≤ φ v := by
      rw [map_sub]
      have := (abs_le.mp hφRb).2
      linarith
    refine ⟨l, b, (1 / 2 : ℝ) • v, hl, by omega, ?_, ?_, ?_⟩
    · intro n hn
      simp only [smul_toFun, v, sub_toFun, R_toFun, y] at hn
      by_cases h1 : n < l
      · simp [h1, show n < b + 1 by omega] at hn
      · by_cases h2 : n < b + 1
        · omega
        · simp [h1, h2] at hn
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
    · rw [map_smul, smul_eq_mul]; linarith
  have hbuild : ∀ N : ℕ, ∃ (a b : Fin N → ℕ) (u : Fin N → James),
      (∀ k, a k ≤ b k) ∧
      (∀ k₁ k₂ : Fin N, k₁ < k₂ → b k₁ + 1 < a k₂) ∧
      (∀ k n, (u k).toFun n ≠ 0 → a k ≤ n ∧ n ≤ b k) ∧
      (∀ k, ‖u k‖ ≤ 1) ∧
      (∀ k, ε / 8 ≤ φ (u k)) := by
    intro N
    induction N with
    | zero =>
      exact ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun k => k.elim0, fun k => k.elim0,
        fun k => k.elim0, fun k => k.elim0, fun k => k.elim0⟩
    | succ N ih =>
      rcases ih with ⟨a, b, u, hab, hgap, hsupp, hunit, hval⟩
      let L : ℕ := if hN : N = 0 then 0 else b ⟨N - 1, by omega⟩ + 2
      rcases hblock L with ⟨a', b', u', ha'L, ha'b', hu'supp, hu'unit, hu'val⟩
      refine ⟨Fin.snoc a a', Fin.snoc b b', Fin.snoc u u', ?_, ?_, ?_, ?_, ?_⟩
      · intro k; refine Fin.lastCases ?_ (fun k' => ?_) k
        · simpa using ha'b'
        · simpa using hab k'
      · intro k₁ k₂
        refine Fin.lastCases ?_ (fun k₂' => ?_) k₂
        · refine Fin.lastCases ?_ (fun k₁' => ?_) k₁
          · intro hlt; exact absurd hlt (lt_irrefl _)
          · intro _
            simp only [Fin.snoc_castSucc, Fin.snoc_last]
            have hNpos : N ≠ 0 := by omega
            have hbk : b k₁' ≤ b ⟨N - 1, by omega⟩ := by
              by_cases heq : k₁' = ⟨N - 1, by omega⟩
              · exact le_of_eq (congrArg b heq)
              · have hlt' : k₁' < ⟨N - 1, by omega⟩ := by
                  change k₁'.1 < N - 1; have := k₁'.2
                  have : k₁'.1 ≠ N - 1 := fun h => heq (Fin.ext h)
                  omega
                have := hgap k₁' ⟨N - 1, by omega⟩ hlt'
                have := hab ⟨N - 1, by omega⟩
                omega
            have : L = b ⟨N - 1, by omega⟩ + 2 := dif_neg hNpos
            omega
        · refine Fin.lastCases ?_ (fun k₁' => ?_) k₁
          · intro hlt; exact absurd hlt (not_lt.mpr (Fin.le_last _))
          · intro hlt
            simp only [Fin.snoc_castSucc]
            exact hgap k₁' k₂' (Fin.castSucc_lt_castSucc_iff.mp hlt)
      · intro k; refine Fin.lastCases ?_ (fun k' => ?_) k
        · simpa using hu'supp
        · simpa using hsupp k'
      · intro k; refine Fin.lastCases ?_ (fun k' => ?_) k
        · simpa using hu'unit
        · simpa using hunit k'
      · intro k; refine Fin.lastCases ?_ (fun k' => ?_) k
        · simpa using hu'val
        · simpa using hval k'
  obtain ⟨N, hN⟩ := exists_nat_gt (5 * ‖φ‖ ^ 2 / (ε / 8) ^ 2 + 1)
  have hNpos : 0 < (N : ℝ) := by
    have : (0 : ℝ) ≤ 5 * ‖φ‖ ^ 2 / (ε / 8) ^ 2 := by positivity
    linarith
  rcases hbuild N with ⟨a, b, u, hab, hgap, hsupp, hunit, hval⟩
  have hnorm_sq := disjoint_blocks_norm_sq_le a b u hab hgap hsupp hunit
  have hsum_val : (N : ℝ) * (ε / 8) ≤ φ (∑ k : Fin N, u k) := by
    rw [map_sum]
    calc (N : ℝ) * (ε / 8) = ∑ _k : Fin N, (ε / 8) := by simp
      _ ≤ ∑ k : Fin N, φ (u k) := Finset.sum_le_sum fun k _ => hval k
  have hbound : φ (∑ k : Fin N, u k) ≤ ‖φ‖ * ‖∑ k : Fin N, u k‖ :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using φ.le_opNorm (∑ k : Fin N, u k))
  have hsq : ((N : ℝ) * (ε / 8)) ^ 2 ≤ (‖φ‖ * ‖∑ k : Fin N, u k‖) ^ 2 :=
    sq_le_sq' (by nlinarith) (hsum_val.trans hbound)
  rw [mul_pow, mul_pow] at hsq
  have hsq2 : (N : ℝ) ^ 2 * (ε / 8) ^ 2 ≤ ‖φ‖ ^ 2 * (5 * (N : ℝ)) :=
    hsq.trans (mul_le_mul_of_nonneg_left hnorm_sq (sq_nonneg _))
  have hdiv : (N : ℝ) * (ε / 8) ^ 2 ≤ 5 * ‖φ‖ ^ 2 := by nlinarith
  have hdiv2 : (N : ℝ) ≤ 5 * ‖φ‖ ^ 2 / (ε / 8) ^ 2 := (le_div_iff₀ (by positivity)).mpr hdiv
  linarith

lemma dual_sub_partial_sum (φ : StrongDual ℝ James) (l : ℕ) :
    φ - ∑ n ∈ Finset.range l, φ (e n) • evalCLM n = φ.comp (R l) := by
  ext x
  simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, evalCLM_apply, ContinuousLinearMap.comp_apply]
  have hx := sub_R_eq_sum_e l x
  have hmap := congrArg φ hx
  rw [map_sub, map_sum] at hmap
  simp only [map_smul, smul_eq_mul] at hmap
  have hcomm : ∑ n ∈ Finset.range l, x.toFun n * φ (e n) = ∑ n ∈ Finset.range l, φ (e n) * x.toFun n :=
    Finset.sum_congr rfl fun n _ => mul_comm _ _
  linarith

lemma tendsto_dual_partial_sum (φ : StrongDual ℝ James) :
    Tendsto (fun l => ∑ n ∈ Finset.range l, φ (e n) • evalCLM n) atTop (nhds φ) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases Metric.tendsto_atTop.mp (tendsto_opNorm_comp_R φ) ε hε with ⟨L, hL⟩
  refine ⟨L, fun l hl => ?_⟩
  rw [dist_eq_norm, norm_sub_rev, dual_sub_partial_sum]
  have := hL l hl
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this

lemma R_f_sub_f {n m : ℕ} (hnm : n ≤ m) : R (n + 1) (f m - f n) = f m - f n := by
  refine ext fun k => ?_
  simp only [R_toFun, sub_toFun, f]
  by_cases hk : k < n + 1
  · have h1 : k ≤ n := by omega
    have h2 : k ≤ m := by omega
    simp [hk, h1, h2]
  · simp [hk]

lemma cauchySeq_eval_f (φ : StrongDual ℝ James) : CauchySeq (fun n => φ (f n)) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  rcases Metric.tendsto_atTop.mp (tendsto_opNorm_comp_R φ) (ε / 2) (by linarith) with ⟨L, hL⟩
  refine ⟨L, fun a ha b hb => ?_⟩
  wlog hab : a ≤ b generalizing a b
  · rw [dist_comm]; exact this b hb a ha (le_of_not_ge hab)
  rw [Real.dist_eq, abs_sub_comm, ← map_sub, ← R_f_sub_f hab]
  have h1 : |φ (R (a + 1) (f b - f a))| ≤ ‖φ.comp (R (a + 1))‖ * ‖f b - f a‖ := by
    simpa [Real.norm_eq_abs] using (φ.comp (R (a + 1))).le_opNorm (f b - f a)
  have h2 : ‖φ.comp (R (a + 1))‖ < ε / 2 := by
    have := hL (a + 1) (by omega)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
  have h3 : ‖f b - f a‖ ≤ Real.sqrt 2 := f_sub_f_norm_le hab
  have hsq : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
  nlinarith [norm_nonneg (φ.comp (R (a + 1))), norm_nonneg (f b - f a)]

noncomputable def oneFun (φ : StrongDual ℝ James) : ℝ :=
  limUnder atTop (fun n => φ (f n))

lemma tendsto_eval_f_oneFun (φ : StrongDual ℝ James) :
    Tendsto (fun n => φ (f n)) atTop (nhds (oneFun φ)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (cauchySeq_eval_f φ))

lemma abs_oneFun_le (φ : StrongDual ℝ James) : |oneFun φ| ≤ ‖φ‖ := by
  have ht := (tendsto_eval_f_oneFun φ).abs
  refine le_of_tendsto ht (Eventually.of_forall fun n => ?_)
  calc |φ (f n)| ≤ ‖φ‖ * ‖f n‖ := by simpa [Real.norm_eq_abs] using φ.le_opNorm (f n)
    _ ≤ ‖φ‖ * 1 := mul_le_mul_of_nonneg_left (norm_f_le_one n) (norm_nonneg φ)
    _ = ‖φ‖ := mul_one _

noncomputable def one : StrongDual ℝ (StrongDual ℝ James) :=
  LinearMap.mkContinuous
    { toFun := oneFun
      map_add' := fun φ ψ => by
        have h1 := (tendsto_eval_f_oneFun φ).add (tendsto_eval_f_oneFun ψ)
        have h2 := tendsto_eval_f_oneFun (φ + ψ)
        exact tendsto_nhds_unique h2 h1
      map_smul' := fun r φ => by
        have h1 := (tendsto_eval_f_oneFun φ).const_mul r
        have h2 := tendsto_eval_f_oneFun (r • φ)
        simpa [smul_eq_mul] using tendsto_nhds_unique h2 h1 }
    1
    (fun φ => by simpa [Real.norm_eq_abs] using abs_oneFun_le φ)

lemma tendsto_eval_f_one (φ : StrongDual ℝ James) :
    Tendsto (fun n => φ (f n)) atTop (nhds (one φ)) :=
  tendsto_eval_f_oneFun φ

lemma opNorm_one_le_one : ‖one‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ => by
    change |oneFun φ| ≤ 1 * ‖φ‖
    rw [one_mul]; exact abs_oneFun_le φ

@[simp] lemma one_evalCLM (n : ℕ) : one (evalCLM n) = 1 := by
  have h1 := tendsto_eval_f_one (evalCLM n)
  have h2 : Tendsto (fun m => evalCLM n (f m)) atTop (nhds (1 : ℝ)) :=
    tendsto_atTop_of_eventually_const (i₀ := n) fun m hm => by simp [evalCLM, f, hm]
  exact tendsto_nhds_unique h1 h2

lemma bidual_varSq_le (ξ : StrongDual ℝ (StrongDual ℝ James)) (c : Chain) :
    varSqChain (fun n => ξ (evalCLM n)) c ≤ ‖ξ‖ ^ 2 := by
  rcases c with ⟨k, ⟨p, hp⟩⟩
  unfold varSqChain varSq
  set d : Fin k → ℝ := fun i => ξ (evalCLM (p i.succ)) - ξ (evalCLM (p i.castSucc))
  set S := ∑ i : Fin k, d i ^ 2
  by_cases hS : S = 0
  · rw [hS]
    exact sq_nonneg _
  have hSpos : 0 < S := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hS)
  set ψ : StrongDual ℝ James := ∑ i : Fin k, d i • (evalCLM (p i.succ) - evalCLM (p i.castSucc))
  have hψ_norm : ‖ψ‖ ≤ Real.sqrt S := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg S) fun x => ?_
    rw [Real.norm_eq_abs]
    simp only [ψ, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, FunLike.coe_sub, Pi.sub_apply, smul_eq_mul, evalCLM_apply]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k)) d
      (fun i => x.toFun (p i.succ) - x.toFun (p i.castSucc))
    have hvar : ∑ i : Fin k, (x.toFun (p i.succ) - x.toFun (p i.castSucc)) ^ 2 ≤ ‖x‖ ^ 2 :=
      varSqChain_le_norm_sq x ⟨k, ⟨p, hp⟩⟩
    have hsq : (∑ i : Fin k, d i * (x.toFun (p i.succ) - x.toFun (p i.castSucc))) ^ 2 ≤
        (Real.sqrt S * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hSpos.le]
      exact hcs.trans (mul_le_mul_of_nonneg_left hvar hSpos.le)
    rw [← sq_abs] at hsq
    nlinarith [sq_nonneg (|∑ i : Fin k, d i * (x.toFun (p i.succ) - x.toFun (p i.castSucc))| - Real.sqrt S * ‖x‖),
      abs_nonneg (∑ i : Fin k, d i * (x.toFun (p i.succ) - x.toFun (p i.castSucc))),
      mul_nonneg (Real.sqrt_nonneg S) (norm_nonneg x)]
  have hξψ : ξ ψ = S := by
    simp only [ψ, map_sum, map_smul, map_sub, smul_eq_mul, S, d]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hle : S ≤ ‖ξ‖ * Real.sqrt S := by
    calc S = ξ ψ := hξψ.symm
      _ ≤ |ξ ψ| := le_abs_self _
      _ ≤ ‖ξ‖ * ‖ψ‖ := by simpa [Real.norm_eq_abs] using ξ.le_opNorm ψ
      _ ≤ ‖ξ‖ * Real.sqrt S := mul_le_mul_of_nonneg_left hψ_norm (norm_nonneg ξ)
  have hsqrt : Real.sqrt S ≤ ‖ξ‖ := by
    have hpos : 0 < Real.sqrt S := Real.sqrt_pos.mpr hSpos
    have hmul : Real.sqrt S * Real.sqrt S ≤ ‖ξ‖ * Real.sqrt S := by
      rwa [Real.mul_self_sqrt hSpos.le]
    exact le_of_mul_le_mul_right hmul hpos
  calc S = (Real.sqrt S) ^ 2 := (Real.sq_sqrt hSpos.le).symm
    _ ≤ ‖ξ‖ ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg S, norm_nonneg ξ]) hsqrt

lemma cauchySeq_bidual_eval (ξ : StrongDual ℝ (StrongDual ℝ James)) :
    CauchySeq (fun n => ξ (evalCLM n)) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  by_contra hnot
  push Not at hnot
  have hstep : ∀ L : ℕ, ∃ a b : ℕ, L ≤ a ∧ a < b ∧ ε ≤ |ξ (evalCLM b) - ξ (evalCLM a)| := by
    intro L
    rcases hnot L with ⟨a, ha, b, hb, hdist⟩
    rw [Real.dist_eq] at hdist
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact ⟨a, b, ha, hlt, by rwa [abs_sub_comm]⟩
    · simp at hdist; linarith
    · exact ⟨b, a, hb, hgt, hdist⟩
  have hiter : ∀ N : ℕ, ∃ c : Chain, (N : ℝ) * ε ^ 2 ≤ varSqChain (fun n => ξ (evalCLM n)) c := by
    intro N
    induction N with
    | zero => exact ⟨emptyChain, by simp [varSqChain_empty]⟩
    | succ N ih =>
      rcases ih with ⟨c₁, hc₁⟩
      rcases hstep (c₁.2.1 (Fin.last c₁.1) + 1) with ⟨a, b, ha, hab, hdiff⟩
      let c₂ := pairChain hab
      have hgt : c₁.2.1 (Fin.last c₁.1) < c₂.2.1 0 := by
        change c₁.2.1 (Fin.last c₁.1) < if (0 : Fin 2) = 0 then a else b
        simp; omega
      refine ⟨concatChain c₁ c₂ hgt, ?_⟩
      have hcat := varSqChain_concat_ge (fun n => ξ (evalCLM n)) c₁ c₂ hgt
      have hc₂ : ε ^ 2 ≤ varSqChain (fun n => ξ (evalCLM n)) c₂ := by
        rw [varSqChain_pair, ← sq_abs (ξ (evalCLM b) - ξ (evalCLM a))]
        nlinarith [abs_nonneg (ξ (evalCLM b) - ξ (evalCLM a))]
      push_cast
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (‖ξ‖ ^ 2 / ε ^ 2)
  rcases hiter N with ⟨c, hc⟩
  have hle := bidual_varSq_le ξ c
  have hgt : ‖ξ‖ ^ 2 < (N : ℝ) * ε ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hN
  linarith

noncomputable def jLimFun (ξ : StrongDual ℝ (StrongDual ℝ James)) : ℝ :=
  limUnder atTop (fun n => ξ (evalCLM n))

lemma tendsto_bidual_eval_jLim (ξ : StrongDual ℝ (StrongDual ℝ James)) :
    Tendsto (fun n => ξ (evalCLM n)) atTop (nhds (jLimFun ξ)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (cauchySeq_bidual_eval ξ))

lemma abs_jLimFun_le (ξ : StrongDual ℝ (StrongDual ℝ James)) : |jLimFun ξ| ≤ ‖ξ‖ := by
  have ht := (tendsto_bidual_eval_jLim ξ).abs
  refine le_of_tendsto ht (Eventually.of_forall fun n => ?_)
  calc |ξ (evalCLM n)| ≤ ‖ξ‖ * ‖evalCLM n‖ := by simpa [Real.norm_eq_abs] using ξ.le_opNorm (evalCLM n)
    _ ≤ ‖ξ‖ * 1 := mul_le_mul_of_nonneg_left (opNorm_evalCLM_le_one n) (norm_nonneg ξ)
    _ = ‖ξ‖ := mul_one _

noncomputable def jLim : StrongDual ℝ (StrongDual ℝ James) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := jLimFun
      map_add' := fun ξ η => by
        have h1 := (tendsto_bidual_eval_jLim ξ).add (tendsto_bidual_eval_jLim η)
        have h2 := tendsto_bidual_eval_jLim (ξ + η)
        exact tendsto_nhds_unique h2 h1
      map_smul' := fun r ξ => by
        have h1 := (tendsto_bidual_eval_jLim ξ).const_mul r
        have h2 := tendsto_bidual_eval_jLim (r • ξ)
        simpa [smul_eq_mul] using tendsto_nhds_unique h2 h1 }
    1
    (fun ξ => by simpa [Real.norm_eq_abs] using abs_jLimFun_le ξ)

lemma tendsto_bidual_eval (ξ : StrongDual ℝ (StrongDual ℝ James)) :
    Tendsto (fun n => ξ (evalCLM n)) atTop (nhds (jLim ξ)) :=
  tendsto_bidual_eval_jLim ξ

@[simp] lemma jLim_one : jLim one = 1 := by
  have h1 := tendsto_bidual_eval one
  have h2 : Tendsto (fun n => one (evalCLM n)) atTop (nhds (1 : ℝ)) := by
    simp
  exact tendsto_nhds_unique h1 h2

@[simp] lemma jLim_incl (y : James) :
    jLim (NormedSpace.inclusionInDoubleDual ℝ James y) = 0 := by
  have h1 := tendsto_bidual_eval (NormedSpace.inclusionInDoubleDual ℝ James y)
  have h2 : Tendsto (fun n => (NormedSpace.inclusionInDoubleDual ℝ James y) (evalCLM n)) atTop (nhds 0) :=
    y.tendsto_zero
  exact tendsto_nhds_unique h1 h2

noncomputable def bidualPart (ξ : StrongDual ℝ (StrongDual ℝ James)) : James where
  toFun n := ξ (evalCLM n) - jLim ξ
  tendsto_zero := by
    have h := (tendsto_bidual_eval ξ).sub (tendsto_const_nhds (x := jLim ξ))
    simpa [sub_self] using h
  bdd_var := ⟨‖ξ‖ ^ 2, by
    rintro _ ⟨c, rfl⟩
    have hEq : varSqChain (fun n => ξ (evalCLM n) - jLim ξ) c =
        varSqChain (fun n => ξ (evalCLM n)) c := by
      unfold varSqChain varSq
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hEq]
    exact bidual_varSq_le ξ c⟩

lemma norm_bidualPart_le (ξ : StrongDual ℝ (StrongDual ℝ James)) :
    ‖bidualPart ξ‖ ≤ ‖ξ‖ := by
  refine (norm_le_iff (norm_nonneg ξ)).mpr fun c => ?_
  have hEq : varSqChain (bidualPart ξ).toFun c = varSqChain (fun n => ξ (evalCLM n)) c := by
    unfold varSqChain varSq bidualPart
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hEq]
  exact bidual_varSq_le ξ c

lemma bidual_decomp (ξ : StrongDual ℝ (StrongDual ℝ James)) :
    ξ = jLim ξ • one + NormedSpace.inclusionInDoubleDual ℝ James (bidualPart ξ) := by
  ext φ
  have hconv : Tendsto (fun l => ∑ n ∈ Finset.range l, φ (e n) • evalCLM n) atTop (nhds φ) :=
    tendsto_dual_partial_sum φ
  have hL := ξ.continuous.continuousAt.tendsto.comp hconv
  have hR := (jLim ξ • one + NormedSpace.inclusionInDoubleDual ℝ James (bidualPart ξ)).continuous.continuousAt.tendsto.comp hconv
  have hEq : ∀ l, ξ (∑ n ∈ Finset.range l, φ (e n) • evalCLM n) =
      (jLim ξ • one + NormedSpace.inclusionInDoubleDual ℝ James (bidualPart ξ))
        (∑ n ∈ Finset.range l, φ (e n) • evalCLM n) := by
    intro l
    simp only [map_sum, map_smul, FunLike.coe_add, Pi.add_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, one_evalCLM]
    refine Finset.sum_congr rfl fun n _ => ?_
    change φ (e n) * ξ (evalCLM n) = φ (e n) * (jLim ξ * 1 + (ξ (evalCLM n) - jLim ξ))
    ring
  exact tendsto_nhds_unique hL (hR.congr (fun l => (hEq l).symm))

end James

/-! ### Module 3: X = ℓ²(J), bidual quotient ≅ ℓ², and Walsh operator T -/

abbrev Idx := Σ k : ℕ, Fin (2 ^ k)

def finTwoPowEquiv (k : ℕ) : Fin (2 ^ k) ⊕ Fin (2 ^ k) ≃ Fin (2 ^ (k + 1)) :=
  finSumFinEquiv.trans (finCongr (by ring))

def walsh : ∀ k : ℕ, Fin (2 ^ k) → Fin (2 ^ k) → ℝ
  | 0, _, _ => 1
  | k + 1, i, j =>
    match (finTwoPowEquiv k).symm i, (finTwoPowEquiv k).symm j with
    | Sum.inl i', Sum.inl j' => walsh k i' j'
    | Sum.inl i', Sum.inr j' => walsh k i' j'
    | Sum.inr i', Sum.inl j' => walsh k i' j'
    | Sum.inr i', Sum.inr j' => -walsh k i' j'

lemma walsh_sq (k : ℕ) (i j : Fin (2 ^ k)) : (walsh k i j) ^ 2 = 1 := by
  induction k with
  | zero => simp [walsh]
  | succ k ih =>
    unfold walsh
    cases (finTwoPowEquiv k).symm i <;> cases (finTwoPowEquiv k).symm j <;>
      simp [ih]

lemma walsh_abs (k : ℕ) (i j : Fin (2 ^ k)) : |walsh k i j| = 1 := by
  have h := walsh_sq k i j
  rw [← sq_abs] at h
  nlinarith [abs_nonneg (walsh k i j)]

lemma walsh_ortho (k : ℕ) (i₁ i₂ : Fin (2 ^ k)) :
    ∑ j : Fin (2 ^ k), walsh k i₁ j * walsh k i₂ j = if i₁ = i₂ then (2 ^ k : ℝ) else 0 := by
  induction k with
  | zero =>
    have h : i₁ = i₂ := Fin.ext (by omega)
    simp [walsh, h]
  | succ k ih =>
    rw [← (finTwoPowEquiv k).sum_comp]
    rw [Fintype.sum_sum_type]
    have heq : (i₁ = i₂) ↔ ((finTwoPowEquiv k).symm i₁ = (finTwoPowEquiv k).symm i₂) :=
      (finTwoPowEquiv k).symm.injective.eq_iff.symm
    simp only [heq]
    unfold walsh
    cases hi1 : (finTwoPowEquiv k).symm i₁ with
    | inl a =>
      cases hi2 : (finTwoPowEquiv k).symm i₂ with
      | inl b =>
        simp only [Equiv.symm_apply_apply, Sum.inl.injEq, ih a b]
        split_ifs <;> ring
      | inr b =>
        simp only [Equiv.symm_apply_apply, mul_neg, Finset.sum_neg_distrib,
          reduceCtorEq, ↓reduceIte]
        ring
    | inr a =>
      cases hi2 : (finTwoPowEquiv k).symm i₂ with
      | inl b =>
        simp only [Equiv.symm_apply_apply, neg_mul, Finset.sum_neg_distrib,
          reduceCtorEq, ↓reduceIte]
        ring
      | inr b =>
        simp only [Equiv.symm_apply_apply, neg_mul_neg, Sum.inr.injEq, ih a b]
        split_ifs <;> ring

lemma walsh_l2_norm_sq (k : ℕ) (v : Fin (2 ^ k) → ℝ) :
    ∑ i : Fin (2 ^ k), (∑ j : Fin (2 ^ k), walsh k i j * v j) ^ 2 =
      (2 ^ k : ℝ) * ∑ j : Fin (2 ^ k), (v j) ^ 2 := by
  calc ∑ i : Fin (2 ^ k), (∑ j : Fin (2 ^ k), walsh k i j * v j) ^ 2
      = ∑ i : Fin (2 ^ k), (∑ j₁ : Fin (2 ^ k), walsh k i j₁ * v j₁) *
          (∑ j₂ : Fin (2 ^ k), walsh k i j₂ * v j₂) := by
        refine Finset.sum_congr rfl fun i _ => sq _
    _ = ∑ i : Fin (2 ^ k), ∑ j₁ : Fin (2 ^ k), ∑ j₂ : Fin (2 ^ k),
          (walsh k i j₁ * walsh k i j₂) * (v j₁ * v j₂) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j₂ _ => by ring
    _ = ∑ j₁ : Fin (2 ^ k), ∑ j₂ : Fin (2 ^ k),
          (∑ i : Fin (2 ^ k), walsh k i j₁ * walsh k i j₂) * (v j₁ * v j₂) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j₂ _ => ?_
        rw [Finset.sum_mul]
    _ = ∑ j₁ : Fin (2 ^ k), ∑ j₂ : Fin (2 ^ k),
          (if j₁ = j₂ then (2 ^ k : ℝ) else 0) * (v j₁ * v j₂) := by
        -- walsh is symmetric: walsh k i j = walsh k j i
        have hsym : ∀ (m : ℕ) (a b : Fin (2 ^ m)), walsh m a b = walsh m b a := by
          intro m
          induction m with
          | zero => intro a b; simp [walsh]
          | succ m ihm =>
            intro a b; unfold walsh
            cases (finTwoPowEquiv m).symm a <;> cases (finTwoPowEquiv m).symm b <;>
              simp [ihm]
        refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
        congr 1
        calc ∑ i : Fin (2 ^ k), walsh k i j₁ * walsh k i j₂
            = ∑ i : Fin (2 ^ k), walsh k j₁ i * walsh k j₂ i :=
              Finset.sum_congr rfl fun i _ => by rw [hsym k i j₁, hsym k i j₂]
          _ = if j₁ = j₂ then (2 ^ k : ℝ) else 0 := walsh_ortho k j₁ j₂
    _ = (2 ^ k : ℝ) * ∑ j : Fin (2 ^ k), (v j) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        simp [sq]

noncomputable abbrev X : Type := ↥(lp (fun _ : Idx => James) 2)

lemma X_ext {x y : X} (h : ∀ idx, x idx = y idx) : x = y :=
  Subtype.ext (funext h)

lemma norm_sq_X (x : X) : ‖x‖ ^ 2 = ∑' idx : Idx, ‖x idx‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := (2 : ENNReal)) (by norm_num) x
  simpa using h

lemma hasSum_norm_sq_X (x : X) : HasSum (fun idx : Idx => ‖x idx‖ ^ 2) (‖x‖ ^ 2) := by
  have h := lp.hasSum_norm (p := (2 : ENNReal)) (by norm_num) x
  simpa using h

lemma sum_norm_sq_le_X (x : X) (s : Finset Idx) : ∑ idx ∈ s, ‖x idx‖ ^ 2 ≤ ‖x‖ ^ 2 :=
  sum_le_hasSum s (fun _ _ => sq_nonneg _) (hasSum_norm_sq_X x)

lemma norm_apply_le_X (x : X) (idx : Idx) : ‖x idx‖ ≤ ‖x‖ := by
  have h := sum_norm_sq_le_X x {idx}
  simp only [Finset.sum_singleton] at h
  nlinarith [norm_nonneg (x idx), norm_nonneg x]

lemma memLp_two_of_sum_le {f : Idx → James} {C : ℝ}
    (h : ∀ s : Finset Idx, ∑ idx ∈ s, ‖f idx‖ ^ 2 ≤ C) : Memℓp f 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
  have h1 : ∀ s : Finset Idx, ∑ idx ∈ s, ‖f idx‖ ^ (2 : ℝ) ≤ C := by
    simpa using h
  exact summable_of_sum_le (fun idx => by positivity) h1

lemma norm_X_le_of_sum_le {x : X} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ s : Finset Idx, ∑ idx ∈ s, ‖x idx‖ ^ 2 ≤ C ^ 2) : ‖x‖ ≤ C := by
  refine lp.norm_le_of_forall_sum_le (by norm_num) hC ?_
  simpa using h

noncomputable def inclX (idx : Idx) : James →L[ℝ] X :=
  LinearMap.mkContinuous
    { toFun := fun a => lp.single 2 idx a
      map_add' := fun a b => X_ext fun j => by
        change (lp.single (E := fun _ : Idx => James) 2 idx (a + b)) j =
          (lp.single (E := fun _ : Idx => James) 2 idx a) j + (lp.single (E := fun _ : Idx => James) 2 idx b) j
        simp only [lp.single_apply, Pi.single_apply]
        split_ifs <;> simp
      map_smul' := fun r a => X_ext fun j => by
        change (lp.single (E := fun _ : Idx => James) 2 idx (r • a)) j =
          r • (lp.single (E := fun _ : Idx => James) 2 idx a) j
        simp only [lp.single_apply, Pi.single_apply]
        split_ifs <;> simp }
    1
    (fun a => by
      rw [one_mul]
      exact (lp.norm_single (E := fun _ : Idx => James) (p := 2) (by norm_num) idx a).le)

@[simp] lemma inclX_apply (idx j : Idx) (a : James) :
    (inclX idx a) j = if j = idx then a else 0 := by
  change (lp.single (E := fun _ : Idx => James) 2 idx a) j = _
  simp [lp.single_apply, Pi.single_apply]

lemma norm_inclX_apply (idx : Idx) (a : James) : ‖inclX idx a‖ = ‖a‖ :=
  lp.norm_single (E := fun _ : Idx => James) (p := 2) (by norm_num) idx a

lemma opNorm_inclX_le (idx : Idx) : ‖inclX idx‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => by
    rw [one_mul, norm_inclX_apply]

noncomputable def projX (idx : Idx) : X →L[ℝ] James :=
  LinearMap.mkContinuous
    { toFun := fun x => x idx
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun x => by rw [one_mul]; exact norm_apply_le_X x idx)

@[simp] lemma projX_apply (idx : Idx) (x : X) : projX idx x = x idx := rfl

lemma opNorm_projX_le (idx : Idx) : ‖projX idx‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]; exact norm_apply_le_X x idx

lemma projX_inclX (idx₁ idx₂ : Idx) (a : James) :
    projX idx₁ (inclX idx₂ a) = if idx₁ = idx₂ then a else 0 := by
  simp only [projX_apply, inclX_apply]

lemma sum_apply_X {ι : Type*} (t : Finset ι) (g : ι → X) (j : Idx) :
    (∑ i ∈ t, g i) j = ∑ i ∈ t, (g i) j := by
  classical
  induction t using Finset.induction_on with
  | empty => rfl
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (g a) j + (∑ i ∈ t, g i) j = _
    rw [ih]

lemma sum_inclX_norm_sq (s : Finset Idx) (v : Idx → James) :
    ‖∑ idx ∈ s, inclX idx (v idx)‖ ^ 2 = ∑ idx ∈ s, ‖v idx‖ ^ 2 := by
  rw [norm_sq_X]
  have hcoord : ∀ j : Idx, (∑ idx ∈ s, inclX idx (v idx)) j = if j ∈ s then v j else 0 := by
    intro j
    rw [sum_apply_X]
    by_cases hj : j ∈ s
    · rw [if_pos hj, Finset.sum_eq_single j]
      · simp
      · intro b _ hbj; simp [inclX_apply, Ne.symm hbj]
      · intro h; exact absurd hj h
    · rw [if_neg hj]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hne : j ≠ b := fun h => hj (h ▸ hb)
      simp [inclX_apply, hne]
  rw [tsum_eq_sum (s := s) (fun j hj => by rw [hcoord j, if_neg hj]; simp)]
  refine Finset.sum_congr rfl fun j hj => by rw [hcoord j, if_pos hj]

noncomputable def pushBidual {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) :
    StrongDual ℝ (StrongDual ℝ E) →L[ℝ] StrongDual ℝ (StrongDual ℝ F) :=
  (ContinuousLinearMap.compL ℝ (StrongDual ℝ F) (StrongDual ℝ E) ℝ).flip
    ((ContinuousLinearMap.compL ℝ E F ℝ).flip L)

@[simp] lemma pushBidual_apply {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    (ξ : StrongDual ℝ (StrongDual ℝ E)) :
    pushBidual L ξ = ξ.comp ((ContinuousLinearMap.compL ℝ E F ℝ).flip L) := rfl

lemma pushBidual_apply_apply {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    (ξ : StrongDual ℝ (StrongDual ℝ E)) (φ : StrongDual ℝ F) :
    pushBidual L ξ φ = ξ (φ.comp L) := rfl

lemma pushBidual_incl {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (x : E) :
    pushBidual L (NormedSpace.inclusionInDoubleDual ℝ E x) =
      NormedSpace.inclusionInDoubleDual ℝ F (L x) := by
  ext φ; rfl

lemma norm_pushBidual_le {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    (ξ : StrongDual ℝ (StrongDual ℝ E)) :
    ‖pushBidual L ξ‖ ≤ ‖ξ‖ * ‖L‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg ξ) (norm_nonneg L)) fun φ => ?_
  rw [pushBidual_apply_apply]
  calc ‖ξ (φ.comp L)‖ ≤ ‖ξ‖ * ‖φ.comp L‖ := ξ.le_opNorm _
    _ ≤ ‖ξ‖ * (‖φ‖ * ‖L‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le φ L) (norm_nonneg ξ)
    _ = ‖ξ‖ * ‖L‖ * ‖φ‖ := by ring

noncomputable def coord (idx : Idx) : StrongDual ℝ (StrongDual ℝ X) →L[ℝ] ℝ :=
  James.jLim.comp (pushBidual (projX idx))

lemma coord_incl (idx : Idx) (w : X) :
    coord idx (NormedSpace.inclusionInDoubleDual ℝ X w) = 0 := by
  rw [coord, ContinuousLinearMap.comp_apply, pushBidual_incl, James.jLim_incl]

lemma coord_incl_one (idx₁ idx₂ : Idx) :
    coord idx₁ (pushBidual (inclX idx₂) James.one) = if idx₁ = idx₂ then 1 else 0 := by
  simp only [coord, ContinuousLinearMap.comp_apply]
  have h : pushBidual (projX idx₁) (pushBidual (inclX idx₂) James.one) =
      if idx₁ = idx₂ then James.one else 0 := by
    ext φ
    split_ifs with heq
    · subst heq
      rw [pushBidual_apply_apply, pushBidual_apply_apply]
      congr 1; ext a
      simp [ContinuousLinearMap.comp_apply, projX_apply, inclX_apply]
    · rw [pushBidual_apply_apply, pushBidual_apply_apply]
      change James.one ((φ.comp (projX idx₁)).comp (inclX idx₂)) = 0
      have h0 : (φ.comp (projX idx₁)).comp (inclX idx₂) = 0 := by
        ext a; simp [ContinuousLinearMap.comp_apply, projX_apply, inclX_apply, heq]
      rw [h0, map_zero]
  rw [h]
  split_ifs <;> simp

lemma sum_sq_coord_le_norm_sq (ξ : StrongDual ℝ (StrongDual ℝ X)) (s : Finset Idx) :
    ∑ idx ∈ s, (coord idx ξ) ^ 2 ≤ ‖ξ‖ ^ 2 := by
  set c : Idx → ℝ := fun idx => coord idx ξ
  set S := ∑ idx ∈ s, (c idx) ^ 2
  by_cases hS : S = 0
  · rw [hS]; exact sq_nonneg _
  have hSpos : 0 < S := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hS)
  have hbound : ∀ n : ℕ, |∑ idx ∈ s, c idx * pushBidual (projX idx) ξ (James.evalCLM n)| ≤
      ‖ξ‖ * Real.sqrt S := by
    intro n
    set ψ : StrongDual ℝ X := ∑ idx ∈ s, c idx • ((James.evalCLM n).comp (projX idx))
    have hψ_norm : ‖ψ‖ ≤ Real.sqrt S := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg S) fun x => ?_
      rw [Real.norm_eq_abs]
      simp only [ψ, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, ContinuousLinearMap.comp_apply, projX_apply, James.evalCLM_apply]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq s c (fun idx => (x idx).toFun n)
      have hx : ∑ idx ∈ s, ((x idx).toFun n) ^ 2 ≤ ‖x‖ ^ 2 := by
        calc ∑ idx ∈ s, ((x idx).toFun n) ^ 2
            ≤ ∑ idx ∈ s, ‖x idx‖ ^ 2 := Finset.sum_le_sum fun idx _ => by
              rw [← sq_abs]
              exact sq_le_sq' (by linarith [abs_nonneg ((x idx).toFun n), norm_nonneg (x idx)])
                (James.abs_toFun_le_norm (x idx) n)
          _ ≤ ‖x‖ ^ 2 := sum_norm_sq_le_X x s
      have hsq : |∑ idx ∈ s, c idx * (x idx).toFun n| ^ 2 ≤ (Real.sqrt S * ‖x‖) ^ 2 := by
        rw [sq_abs, mul_pow, Real.sq_sqrt hSpos.le]
        exact hcs.trans (mul_le_mul_of_nonneg_left hx hSpos.le)
      nlinarith [sq_nonneg (|∑ idx ∈ s, c idx * (x idx).toFun n| - Real.sqrt S * ‖x‖),
        abs_nonneg (∑ idx ∈ s, c idx * (x idx).toFun n),
        mul_nonneg (Real.sqrt_nonneg S) (norm_nonneg x)]
    have hξψ : ξ ψ = ∑ idx ∈ s, c idx * pushBidual (projX idx) ξ (James.evalCLM n) := by
      simp only [ψ, map_sum, map_smul, smul_eq_mul, pushBidual_apply_apply]
    rw [← hξψ]
    have h1 : |ξ ψ| ≤ ‖ξ‖ * ‖ψ‖ := by simpa [Real.norm_eq_abs] using ξ.le_opNorm ψ
    exact h1.trans (mul_le_mul_of_nonneg_left hψ_norm (norm_nonneg ξ))
  have ht : Tendsto (fun n => |∑ idx ∈ s, c idx * pushBidual (projX idx) ξ (James.evalCLM n)|)
      atTop (nhds |∑ idx ∈ s, c idx * c idx|) := by
    refine (tendsto_finsetSum s fun idx _ => ?_).abs
    exact (James.tendsto_bidual_eval (pushBidual (projX idx) ξ)).const_mul (c idx)
  have hlim : |∑ idx ∈ s, c idx * c idx| ≤ ‖ξ‖ * Real.sqrt S :=
    le_of_tendsto ht (Eventually.of_forall hbound)
  have hSeq : ∑ idx ∈ s, c idx * c idx = S :=
    Finset.sum_congr rfl fun idx _ => (sq _).symm
  rw [hSeq, abs_of_pos hSpos] at hlim
  have hsqrt : Real.sqrt S ≤ ‖ξ‖ := by
    have hpos : 0 < Real.sqrt S := Real.sqrt_pos.mpr hSpos
    have : Real.sqrt S * Real.sqrt S ≤ ‖ξ‖ * Real.sqrt S := by rwa [Real.mul_self_sqrt hSpos.le]
    exact le_of_mul_le_mul_right this hpos
  change S ≤ ‖ξ‖ ^ 2
  calc S = (Real.sqrt S) ^ 2 := (Real.sq_sqrt hSpos.le).symm
    _ ≤ ‖ξ‖ ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg S, norm_nonneg ξ]) hsqrt

lemma summable_coord_sq (ξ : StrongDual ℝ (StrongDual ℝ X)) :
    Summable (fun idx : Idx => (coord idx ξ) ^ 2) :=
  summable_of_sum_le (fun _ => sq_nonneg _) (fun s => sum_sq_coord_le_norm_sq ξ s)

lemma coord_sub (idx : Idx) (ξ η : StrongDual ℝ (StrongDual ℝ X)) :
    coord idx (ξ - η) = coord idx ξ - coord idx η := by
  have h : ξ = (ξ - η) + η := (sub_add_cancel ξ η).symm
  have h1 := congrArg (coord idx) h
  rw [map_add] at h1
  linarith

lemma dist_bidual (ξ η : StrongDual ℝ (StrongDual ℝ X)) : dist ξ η = ‖ξ - η‖ :=
  @dist_eq_norm (StrongDual ℝ (StrongDual ℝ X)) ContinuousLinearMap.toSeminormedAddCommGroup ξ η

lemma tsum_coord_sq_le_infDist_sq (ξ : StrongDual ℝ (StrongDual ℝ X)) :
    ∑' idx : Idx, (coord idx ξ) ^ 2 ≤
      (infDist ξ (Set.range (NormedSpace.inclusionInDoubleDual ℝ X))) ^ 2 := by
  have hle_all : ∀ w : X, Real.sqrt (∑' idx : Idx, (coord idx ξ) ^ 2) ≤
      ‖ξ - NormedSpace.inclusionInDoubleDual ℝ X w‖ := by
    intro w
    rw [Real.sqrt_le_iff]
    refine ⟨ContinuousLinearMap.opNorm_nonneg _, ?_⟩
    refine Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) fun s => ?_
    have h1 := sum_sq_coord_le_norm_sq (ξ - NormedSpace.inclusionInDoubleDual ℝ X w) s
    have hEq : ∀ idx, coord idx (ξ - NormedSpace.inclusionInDoubleDual ℝ X w) = coord idx ξ := by
      intro idx; rw [coord_sub, coord_incl, sub_zero]
    simpa [hEq] using h1
  have hsqrt_le : Real.sqrt (∑' idx : Idx, (coord idx ξ) ^ 2) ≤
      infDist ξ (Set.range (NormedSpace.inclusionInDoubleDual ℝ X)) := by
    refine (le_infDist (Set.range_nonempty _)).mpr fun η hη => ?_
    rcases hη with ⟨w, rfl⟩
    rw [dist_bidual]
    exact hle_all w
  have hnn : 0 ≤ ∑' idx : Idx, (coord idx ξ) ^ 2 := tsum_nonneg fun _ => sq_nonneg _
  calc ∑' idx : Idx, (coord idx ξ) ^ 2
      = (Real.sqrt (∑' idx : Idx, (coord idx ξ) ^ 2)) ^ 2 := (Real.sq_sqrt hnn).symm
    _ ≤ (infDist ξ (Set.range (NormedSpace.inclusionInDoubleDual ℝ X))) ^ 2 :=
      sq_le_sq' (by linarith [Real.sqrt_nonneg (∑' idx : Idx, (coord idx ξ) ^ 2),
        infDist_nonneg (x := ξ) (s := Set.range (NormedSpace.inclusionInDoubleDual ℝ X))]) hsqrt_le

lemma dual_sum_opNorm_sq_le (φ : StrongDual ℝ X) (s : Finset Idx) :
    ∑ idx ∈ s, ‖φ.comp (inclX idx)‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
  by_contra hlt
  push Not at hlt
  set S := ∑ idx ∈ s, ‖φ.comp (inclX idx)‖ ^ 2
  have hSpos : 0 < S := lt_of_le_of_lt (sq_nonneg _) hlt
  set δ := (S - ‖φ‖ ^ 2) / (2 * (∑ idx ∈ s, ‖φ.comp (inclX idx)‖ + 1))
  have hδpos : 0 < δ := by
    have h1 : 0 < S - ‖φ‖ ^ 2 := sub_pos.mpr hlt
    have h2 : 0 < ∑ idx ∈ s, ‖φ.comp (inclX idx)‖ + 1 := by
      have : 0 ≤ ∑ idx ∈ s, ‖φ.comp (inclX idx)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      linarith
    positivity
  have hv_ex : ∀ idx : Idx, ∃ v : James, ‖v‖ ≤ 1 ∧ ‖φ.comp (inclX idx)‖ - δ ≤ φ (inclX idx v) := by
    intro idx
    by_cases h0 : ‖φ.comp (inclX idx)‖ = 0
    · exact ⟨0, by simp, by simp [h0]; linarith⟩
    have hpos : 0 < ‖φ.comp (inclX idx)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hex : ∃ v : James, ‖v‖ ≤ 1 ∧ ‖φ.comp (inclX idx)‖ - δ < |φ (inclX idx v)| := by
      by_contra hall
      push Not at hall
      have hle : ‖φ.comp (inclX idx)‖ ≤ max (‖φ.comp (inclX idx)‖ - δ) 0 := by
        refine ContinuousLinearMap.opNorm_le_bound _ (le_max_right _ _) fun v => ?_
        by_cases hv : v = 0
        · simp [hv]
        have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        have h1 := hall (‖v‖⁻¹ • v) (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvpos), inv_mul_cancel₀ hvpos.ne'])
        rw [map_smul, map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hvpos)] at h1
        have h2 : |φ (inclX idx v)| ≤ (‖φ.comp (inclX idx)‖ - δ) * ‖v‖ := by
          calc |φ (inclX idx v)| = ‖v‖ * (‖v‖⁻¹ * |φ (inclX idx v)|) := by field_simp
            _ ≤ ‖v‖ * (‖φ.comp (inclX idx)‖ - δ) := mul_le_mul_of_nonneg_left h1 hvpos.le
            _ = (‖φ.comp (inclX idx)‖ - δ) * ‖v‖ := mul_comm _ _
        have h3 : (‖φ.comp (inclX idx)‖ - δ) * ‖v‖ ≤ max (‖φ.comp (inclX idx)‖ - δ) 0 * ‖v‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hvpos.le
        simpa [Real.norm_eq_abs] using h2.trans h3
      rcases max_cases (‖φ.comp (inclX idx)‖ - δ) 0 with ⟨hmax, _⟩ | ⟨hmax, _⟩ <;> linarith
    rcases hex with ⟨v, hvnorm, hvval⟩
    refine ⟨if 0 ≤ φ (inclX idx v) then v else -v, ?_, ?_⟩
    · split_ifs <;> simpa
    · split_ifs with h
      · have hlt' : ‖φ.comp (inclX idx)‖ - δ < φ (inclX idx v) := by simpa [abs_of_nonneg h] using hvval
        exact hlt'.le
      · push Not at h
        have hlt' : ‖φ.comp (inclX idx)‖ - δ < -φ (inclX idx v) := by simpa [abs_of_neg h] using hvval
        simpa [map_neg] using hlt'.le
  choose v hvnorm hvval using hv_ex
  set x : X := ∑ idx ∈ s, inclX idx (‖φ.comp (inclX idx)‖ • v idx)
  have hx_norm_sq : ‖x‖ ^ 2 ≤ S := by
    rw [sum_inclX_norm_sq]
    refine Finset.sum_le_sum fun idx _ => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), mul_pow]
    have h1 : ‖v idx‖ ^ 2 ≤ 1 := by nlinarith [hvnorm idx, norm_nonneg (v idx)]
    nlinarith [sq_nonneg ‖φ.comp (inclX idx)‖]
  have hφx : S - δ * ∑ idx ∈ s, ‖φ.comp (inclX idx)‖ ≤ φ x := by
    simp only [x, map_sum, map_smul, smul_eq_mul]
    calc S - δ * ∑ idx ∈ s, ‖φ.comp (inclX idx)‖
        = ∑ idx ∈ s, ‖φ.comp (inclX idx)‖ * (‖φ.comp (inclX idx)‖ - δ) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun idx _ => by ring
      _ ≤ ∑ idx ∈ s, ‖φ.comp (inclX idx)‖ * φ (inclX idx (v idx)) :=
          Finset.sum_le_sum fun idx _ => mul_le_mul_of_nonneg_left (hvval idx) (norm_nonneg _)
  have hδ_mul : δ * ∑ idx ∈ s, ‖φ.comp (inclX idx)‖ ≤ (S - ‖φ‖ ^ 2) / 2 := by
    have hsum_nn : 0 ≤ ∑ idx ∈ s, ‖φ.comp (inclX idx)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hden : 0 < ∑ idx ∈ s, ‖φ.comp (inclX idx)‖ + 1 := by linarith
    dsimp [δ]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hφx2 : (S + ‖φ‖ ^ 2) / 2 ≤ φ x := by linarith
  have hbound : φ x ≤ ‖φ‖ * Real.sqrt S := by
    calc φ x ≤ |φ x| := le_abs_self _
      _ ≤ ‖φ‖ * ‖x‖ := by simpa [Real.norm_eq_abs] using φ.le_opNorm x
      _ ≤ ‖φ‖ * Real.sqrt S := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg φ)
        rw [Real.le_sqrt (norm_nonneg x) hSpos.le]
        exact hx_norm_sq
  have hcontra : (S + ‖φ‖ ^ 2) / 2 ≤ ‖φ‖ * Real.sqrt S := hφx2.trans hbound
  have hamgm : ‖φ‖ * Real.sqrt S ≤ (‖φ‖ ^ 2 + S) / 2 := by
    nlinarith [sq_nonneg (‖φ‖ - Real.sqrt S), Real.sq_sqrt hSpos.le]
  have heq : (‖φ‖ - Real.sqrt S) ^ 2 = 0 := by nlinarith [Real.sq_sqrt hSpos.le]
  have hnorm_eq : ‖φ‖ = Real.sqrt S := sub_eq_zero.mp (sq_eq_zero_iff.mp heq)
  have hsq_eq : ‖φ‖ ^ 2 = S := by rw [hnorm_eq, Real.sq_sqrt hSpos.le]
  linarith

lemma summable_dual_opNorm_sq (φ : StrongDual ℝ X) :
    Summable (fun idx : Idx => ‖φ.comp (inclX idx)‖ ^ 2) :=
  summable_of_sum_le (fun _ => sq_nonneg _) (fun s => dual_sum_opNorm_sq_le φ s)

lemma tsum_dual_opNorm_sq_le (φ : StrongDual ℝ X) :
    ∑' idx : Idx, ‖φ.comp (inclX idx)‖ ^ 2 ≤ ‖φ‖ ^ 2 :=
  Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) (fun s => dual_sum_opNorm_sq_le φ s)

lemma summable_mul_of_sq {f g : Idx → ℝ}
    (hf : Summable (fun idx => (f idx) ^ 2)) (hg : Summable (fun idx => (g idx) ^ 2)) :
    Summable (fun idx => f idx * g idx) := by
  refine Summable.of_norm_bounded (g := fun idx => ((f idx) ^ 2 + (g idx) ^ 2) / 2)
    ((hf.add hg).div_const 2) fun idx => ?_
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|f idx| - |g idx|), sq_abs (f idx), sq_abs (g idx)]

lemma abs_tsum_mul_le {f g : Idx → ℝ}
    (hf : Summable (fun idx => (f idx) ^ 2)) (hg : Summable (fun idx => (g idx) ^ 2)) :
    |∑' idx : Idx, f idx * g idx| ≤ Real.sqrt (∑' idx : Idx, (f idx) ^ 2) *
      Real.sqrt (∑' idx : Idx, (g idx) ^ 2) := by
  have hsum : Summable (fun idx => f idx * g idx) := summable_mul_of_sq hf hg
  have habs_sum : Summable (fun idx => |f idx * g idx|) := hsum.abs
  have h1 : |∑' idx : Idx, f idx * g idx| ≤ ∑' idx : Idx, |f idx * g idx| := by
    have hnorm := norm_tsum_le_tsum_norm hsum.norm
    simpa [Real.norm_eq_abs] using hnorm
  refine h1.trans (Real.tsum_le_of_sum_le (fun _ => abs_nonneg _) fun s => ?_)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun idx => |f idx|) (fun idx => |g idx|)
  have hf_le : ∑ idx ∈ s, |f idx| ^ 2 ≤ ∑' idx : Idx, (f idx) ^ 2 := by
    simp only [sq_abs]
    exact hf.sum_le_tsum s fun _ _ => sq_nonneg _
  have hg_le : ∑ idx ∈ s, |g idx| ^ 2 ≤ ∑' idx : Idx, (g idx) ^ 2 := by
    simp only [sq_abs]
    exact hg.sum_le_tsum s fun _ _ => sq_nonneg _
  have hf_nn : 0 ≤ ∑' idx : Idx, (f idx) ^ 2 := tsum_nonneg fun _ => sq_nonneg _
  have hg_nn : 0 ≤ ∑' idx : Idx, (g idx) ^ 2 := tsum_nonneg fun _ => sq_nonneg _
  have hsq : (∑ idx ∈ s, |f idx * g idx|) ^ 2 ≤
      (Real.sqrt (∑' idx : Idx, (f idx) ^ 2) * Real.sqrt (∑' idx : Idx, (g idx) ^ 2)) ^ 2 := by
    have hmul : ∑ idx ∈ s, |f idx * g idx| = ∑ idx ∈ s, |f idx| * |g idx| :=
      Finset.sum_congr rfl fun idx _ => abs_mul _ _
    rw [hmul, mul_pow, Real.sq_sqrt hf_nn, Real.sq_sqrt hg_nn]
    exact hcs.trans (mul_le_mul hf_le hg_le (Finset.sum_nonneg fun _ _ => sq_nonneg _) hf_nn)
  nlinarith [sq_nonneg ((∑ idx ∈ s, |f idx * g idx|) -
      Real.sqrt (∑' idx : Idx, (f idx) ^ 2) * Real.sqrt (∑' idx : Idx, (g idx) ^ 2)),
    Finset.sum_nonneg (s := s) (fun idx _ => abs_nonneg (f idx * g idx)),
    mul_nonneg (Real.sqrt_nonneg (∑' idx : Idx, (f idx) ^ 2)) (Real.sqrt_nonneg (∑' idx : Idx, (g idx) ^ 2))]

noncomputable def bidualLift (c : Idx → ℝ) (hc : Summable (fun idx => (c idx) ^ 2)) :
    StrongDual ℝ (StrongDual ℝ X) :=
  LinearMap.mkContinuous
    { toFun := fun φ => ∑' idx : Idx, c idx * James.one (φ.comp (inclX idx))
      map_add' := fun φ ψ => by
        have h1 : Summable (fun idx => (James.one (φ.comp (inclX idx))) ^ 2) :=
          Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun idx => by
            have hle : |James.one (φ.comp (inclX idx))| ≤ ‖φ.comp (inclX idx)‖ :=
              James.abs_oneFun_le _
            rw [← sq_abs]
            exact sq_le_sq' (by linarith [abs_nonneg (James.one (φ.comp (inclX idx))), norm_nonneg (φ.comp (inclX idx))]) hle)
            (summable_dual_opNorm_sq φ)
        have h2 : Summable (fun idx => (James.one (ψ.comp (inclX idx))) ^ 2) :=
          Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun idx => by
            have hle : |James.one (ψ.comp (inclX idx))| ≤ ‖ψ.comp (inclX idx)‖ :=
              James.abs_oneFun_le _
            rw [← sq_abs]
            exact sq_le_sq' (by linarith [abs_nonneg (James.one (ψ.comp (inclX idx))), norm_nonneg (ψ.comp (inclX idx))]) hle)
            (summable_dual_opNorm_sq ψ)
        have hEq : ∀ idx, c idx * James.one ((φ + ψ).comp (inclX idx)) =
            c idx * James.one (φ.comp (inclX idx)) + c idx * James.one (ψ.comp (inclX idx)) := by
          intro idx
          rw [ContinuousLinearMap.add_comp, map_add, mul_add]
        simp_rw [hEq]
        exact (summable_mul_of_sq hc h1).tsum_add (summable_mul_of_sq hc h2)
      map_smul' := fun r φ => by
        simp only [RingHom.id_apply, smul_eq_mul, ContinuousLinearMap.smul_comp, map_smul]
        rw [← tsum_mul_left]
        congr 1; funext idx; ring }
    (Real.sqrt (∑' idx : Idx, (c idx) ^ 2))
    (fun φ => by
      rw [Real.norm_eq_abs]
      have h1 : Summable (fun idx => (James.one (φ.comp (inclX idx))) ^ 2) :=
        Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun idx => by
          have hle : |James.one (φ.comp (inclX idx))| ≤ ‖φ.comp (inclX idx)‖ :=
            James.abs_oneFun_le _
          rw [← sq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (James.one (φ.comp (inclX idx))), norm_nonneg (φ.comp (inclX idx))]) hle)
          (summable_dual_opNorm_sq φ)
      have h2 := abs_tsum_mul_le hc h1
      have h3 : ∑' idx : Idx, (James.one (φ.comp (inclX idx))) ^ 2 ≤ ‖φ‖ ^ 2 := by
        refine (Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) fun s => ?_)
        calc ∑ idx ∈ s, (James.one (φ.comp (inclX idx))) ^ 2
            ≤ ∑ idx ∈ s, ‖φ.comp (inclX idx)‖ ^ 2 := Finset.sum_le_sum fun idx _ => by
              have hle : |James.one (φ.comp (inclX idx))| ≤ ‖φ.comp (inclX idx)‖ :=
                James.abs_oneFun_le _
              rw [← sq_abs]
              exact sq_le_sq' (by linarith [abs_nonneg (James.one (φ.comp (inclX idx))), norm_nonneg (φ.comp (inclX idx))]) hle
          _ ≤ ‖φ‖ ^ 2 := dual_sum_opNorm_sq_le φ s
      have h4 : Real.sqrt (∑' idx : Idx, (James.one (φ.comp (inclX idx))) ^ 2) ≤ ‖φ‖ := by
        rw [Real.sqrt_le_iff]; exact ⟨norm_nonneg φ, h3⟩
      exact h2.trans (mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg _)))

lemma norm_bidualLift_le (c : Idx → ℝ) (hc : Summable (fun idx => (c idx) ^ 2)) :
    ‖bidualLift c hc‖ ≤ Real.sqrt (∑' idx : Idx, (c idx) ^ 2) :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

lemma xBidualPart_sum_sq_le (ξ : StrongDual ℝ (StrongDual ℝ X)) (s : Finset Idx) :
    ∑ idx ∈ s, ‖James.bidualPart (pushBidual (projX idx) ξ)‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
  by_contra hlt
  push Not at hlt
  set y : Idx → James := fun idx => James.bidualPart (pushBidual (projX idx) ξ)
  set S := ∑ idx ∈ s, ‖y idx‖ ^ 2
  have hSpos : 0 < S := lt_of_le_of_lt (sq_nonneg _) hlt
  set δ := (S - ‖ξ‖ ^ 2) / (2 * (s.card + 1))
  have hδpos : 0 < δ := by
    have : 0 < S - ‖ξ‖ ^ 2 := sub_pos.mpr hlt
    positivity
  have hch : ∀ idx : Idx, ∃ c : Chain, ‖y idx‖ ^ 2 - δ ≤ varSqChain (y idx).toFun c := by
    intro idx
    rw [James.norm_eq, James.jNorm_sq]
    have hlt' : (⨆ c : Chain, varSqChain (y idx).toFun c) - δ < ⨆ c : Chain, varSqChain (y idx).toFun c := by linarith
    rcases exists_lt_of_lt_ciSup hlt' with ⟨c, hc⟩
    exact ⟨c, hc.le⟩
  choose ch hch using hch
  -- For each idx ∈ s, build ψ_idx ∈ J* with ‖ψ_idx‖ ≤ √(varSqChain (y idx) (ch idx)), ψ_idx(y idx) = varSqChain, and one(ψ_idx) = 0
  let d : (idx : Idx) → Fin (ch idx).1 → ℝ := fun idx i =>
    (y idx).toFun ((ch idx).2.1 i.succ) - (y idx).toFun ((ch idx).2.1 i.castSucc)
  let ψ : Idx → StrongDual ℝ James := fun idx =>
    ∑ i : Fin (ch idx).1, d idx i • (James.evalCLM ((ch idx).2.1 i.succ) - James.evalCLM ((ch idx).2.1 i.castSucc))
  have hψ_one : ∀ idx, James.one (ψ idx) = 0 := by
    intro idx
    simp only [ψ, map_sum, map_smul, map_sub, James.one_evalCLM, sub_self, smul_zero, Finset.sum_const_zero]
  have hψ_y : ∀ idx, ψ idx (y idx) = varSqChain (y idx).toFun (ch idx) := by
    intro idx
    simp only [ψ, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      FunLike.coe_sub, Pi.sub_apply, smul_eq_mul, James.evalCLM_apply, varSqChain, varSq, d]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hψ_norm : ∀ idx, ‖ψ idx‖ ≤ Real.sqrt (varSqChain (y idx).toFun (ch idx)) := by
    intro idx
    set V := varSqChain (y idx).toFun (ch idx)
    have hVnn : 0 ≤ V := varSqChain_nonneg _ _
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg V) fun x => ?_
    rw [Real.norm_eq_abs]
    simp only [ψ, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      FunLike.coe_sub, Pi.sub_apply, smul_eq_mul, James.evalCLM_apply]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (ch idx).1)) (d idx)
      (fun i => x.toFun ((ch idx).2.1 i.succ) - x.toFun ((ch idx).2.1 i.castSucc))
    have hvar : ∑ i : Fin (ch idx).1, (x.toFun ((ch idx).2.1 i.succ) - x.toFun ((ch idx).2.1 i.castSucc)) ^ 2 ≤ ‖x‖ ^ 2 :=
      James.varSqChain_le_norm_sq x (ch idx)
    have hsq : |∑ i : Fin (ch idx).1, d idx i * (x.toFun ((ch idx).2.1 i.succ) - x.toFun ((ch idx).2.1 i.castSucc))| ^ 2 ≤
        (Real.sqrt V * ‖x‖) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt hVnn]
      exact hcs.trans (mul_le_mul_of_nonneg_left hvar hVnn)
    nlinarith [sq_nonneg (|∑ i : Fin (ch idx).1, d idx i * (x.toFun ((ch idx).2.1 i.succ) - x.toFun ((ch idx).2.1 i.castSucc))| -
        Real.sqrt V * ‖x‖),
      abs_nonneg (∑ i : Fin (ch idx).1, d idx i * (x.toFun ((ch idx).2.1 i.succ) - x.toFun ((ch idx).2.1 i.castSucc))),
      mul_nonneg (Real.sqrt_nonneg V) (norm_nonneg x)]
  set Ψ : StrongDual ℝ X := ∑ idx ∈ s, (ψ idx).comp (projX idx)
  set Tsum := ∑ idx ∈ s, varSqChain (y idx).toFun (ch idx)
  have hTnn : 0 ≤ Tsum := Finset.sum_nonneg fun idx _ => varSqChain_nonneg _ _
  have hΨ_norm : ‖Ψ‖ ≤ Real.sqrt Tsum := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg Tsum) fun x => ?_
    rw [Real.norm_eq_abs]
    simp only [Ψ, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply, projX_apply]
    have h1 : |∑ idx ∈ s, ψ idx (x idx)| ≤ ∑ idx ∈ s, ‖ψ idx‖ * ‖x idx‖ := by
      calc |∑ idx ∈ s, ψ idx (x idx)| ≤ ∑ idx ∈ s, |ψ idx (x idx)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ idx ∈ s, ‖ψ idx‖ * ‖x idx‖ := Finset.sum_le_sum fun idx _ => by
          simpa [Real.norm_eq_abs] using (ψ idx).le_opNorm (x idx)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun idx => ‖ψ idx‖) (fun idx => ‖x idx‖)
    have h2 : ∑ idx ∈ s, ‖ψ idx‖ ^ 2 ≤ Tsum := by
      refine Finset.sum_le_sum fun idx _ => ?_
      have hn := hψ_norm idx
      have hnn := varSqChain_nonneg (y idx).toFun (ch idx)
      calc ‖ψ idx‖ ^ 2 ≤ (Real.sqrt (varSqChain (y idx).toFun (ch idx))) ^ 2 :=
            sq_le_sq' (by linarith [norm_nonneg (ψ idx), Real.sqrt_nonneg (varSqChain (y idx).toFun (ch idx))]) hn
        _ = varSqChain (y idx).toFun (ch idx) := Real.sq_sqrt hnn
    have h3 : ∑ idx ∈ s, ‖x idx‖ ^ 2 ≤ ‖x‖ ^ 2 := sum_norm_sq_le_X x s
    have hsq : (∑ idx ∈ s, ‖ψ idx‖ * ‖x idx‖) ^ 2 ≤ (Real.sqrt Tsum * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hTnn]
      exact hcs.trans (mul_le_mul h2 h3 (Finset.sum_nonneg fun _ _ => sq_nonneg _) hTnn)
    have h4 : ∑ idx ∈ s, ‖ψ idx‖ * ‖x idx‖ ≤ Real.sqrt Tsum * ‖x‖ := by
      nlinarith [sq_nonneg ((∑ idx ∈ s, ‖ψ idx‖ * ‖x idx‖) - Real.sqrt Tsum * ‖x‖),
        Finset.sum_nonneg (s := s) (fun idx _ => mul_nonneg (norm_nonneg (ψ idx)) (norm_nonneg (x idx))),
        mul_nonneg (Real.sqrt_nonneg Tsum) (norm_nonneg x)]
    exact h1.trans h4
  have hξΨ : ξ Ψ = Tsum := by
    simp only [Ψ, map_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    change pushBidual (projX idx) ξ (ψ idx) = varSqChain (y idx).toFun (ch idx)
    rw [James.bidual_decomp (pushBidual (projX idx) ξ)]
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      hψ_one idx, mul_zero, zero_add]
    exact hψ_y idx
  have hTle : Tsum ≤ ‖ξ‖ ^ 2 := by
    have h1 : Tsum ≤ ‖ξ‖ * Real.sqrt Tsum := by
      have hle1 : |ξ Ψ| ≤ ‖ξ‖ * ‖Ψ‖ := by simpa [Real.norm_eq_abs] using ξ.le_opNorm Ψ
      rw [hξΨ] at hle1
      exact (le_abs_self _).trans (hle1.trans (mul_le_mul_of_nonneg_left hΨ_norm (norm_nonneg ξ)))
    by_cases hT0 : Tsum = 0
    · rw [hT0]; exact sq_nonneg _
    have hTpos : 0 < Tsum := lt_of_le_of_ne hTnn (Ne.symm hT0)
    have hsqrt : Real.sqrt Tsum ≤ ‖ξ‖ := by
      have hpos : 0 < Real.sqrt Tsum := Real.sqrt_pos.mpr hTpos
      have : Real.sqrt Tsum * Real.sqrt Tsum ≤ ‖ξ‖ * Real.sqrt Tsum := by rwa [Real.mul_self_sqrt hTnn]
      exact le_of_mul_le_mul_right this hpos
    calc Tsum = (Real.sqrt Tsum) ^ 2 := (Real.sq_sqrt hTnn).symm
      _ ≤ ‖ξ‖ ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg Tsum, norm_nonneg ξ]) hsqrt
  have hTge : S - (s.card : ℝ) * δ ≤ Tsum := by
    calc S - (s.card : ℝ) * δ = ∑ idx ∈ s, (‖y idx‖ ^ 2 - δ) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ idx ∈ s, varSqChain (y idx).toFun (ch idx) := Finset.sum_le_sum fun idx _ => hch idx
  have hδmul : (s.card : ℝ) * δ ≤ (S - ‖ξ‖ ^ 2) / 2 := by
    dsimp [δ]
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

noncomputable def xBidualPart (ξ : StrongDual ℝ (StrongDual ℝ X)) : X :=
  ⟨fun idx => James.bidualPart (pushBidual (projX idx) ξ),
    memLp_two_of_sum_le (xBidualPart_sum_sq_le ξ)⟩

lemma dual_approx_finset (φ : StrongDual ℝ X) (ε : ℝ) (hε : 0 < ε) :
    ∃ s : Finset Idx, ‖φ - ∑ idx ∈ s, (φ.comp (inclX idx)).comp (projX idx)‖ < ε := by
  have hsum := summable_dual_opNorm_sq φ
  have hhas : Tendsto (fun s : Finset Idx => ∑ idx ∈ s, ‖φ.comp (inclX idx)‖ ^ 2) atTop
      (nhds (∑' idx : Idx, ‖φ.comp (inclX idx)‖ ^ 2)) := hsum.hasSum
  rw [Metric.tendsto_atTop] at hhas
  rcases hhas ((ε / 2) ^ 2) (by positivity) with ⟨s, hs⟩
  refine ⟨s, ?_⟩
  have htail : ∀ t : Finset Idx, Disjoint s t → ∑ idx ∈ t, ‖φ.comp (inclX idx)‖ ^ 2 ≤ (ε / 2) ^ 2 := by
    intro t hdisj
    have h1 := hs (s ∪ t) Finset.subset_union_left
    rw [Real.dist_eq, abs_lt] at h1
    have h2 : ∑ idx ∈ s ∪ t, ‖φ.comp (inclX idx)‖ ^ 2 ≤ ∑' idx : Idx, ‖φ.comp (inclX idx)‖ ^ 2 :=
      hsum.sum_le_tsum (s ∪ t) fun _ _ => sq_nonneg _
    have h3 : ∑ idx ∈ s, ‖φ.comp (inclX idx)‖ ^ 2 > ∑' idx : Idx, ‖φ.comp (inclX idx)‖ ^ 2 - (ε / 2) ^ 2 := by
      have h0 := hs s subset_rfl
      rw [Real.dist_eq, abs_lt] at h0
      linarith
    rw [Finset.sum_union hdisj] at h2
    linarith
  have hle : ‖φ - ∑ idx ∈ s, (φ.comp (inclX idx)).comp (projX idx)‖ ≤ ε / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun x => ?_
    rw [Real.norm_eq_abs]
    -- Show x = lim_{t ⊇ s} ∑_{idx ∈ t} inclX idx (x idx) in X
    have hhasX : Tendsto (fun t : Finset Idx => ∑ idx ∈ t, ‖x idx‖ ^ 2) atTop (nhds (‖x‖ ^ 2)) :=
      hasSum_norm_sq_X x
    have hconv : Tendsto (fun t : Finset Idx => ∑ idx ∈ t, inclX idx (x idx)) atTop (nhds x) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      rw [Metric.tendsto_atTop] at hhasX
      rcases hhasX ((δ / 2) ^ 2) (by positivity) with ⟨t₀, ht₀⟩
      refine ⟨t₀, fun t ht => ?_⟩
      rw [dist_eq_norm]
      have hsub : ‖x - ∑ idx ∈ t, inclX idx (x idx)‖ ≤ δ / 2 := by
        refine norm_X_le_of_sum_le (by linarith) fun u => ?_
        have hcoord : ∀ j : Idx, (x - ∑ idx ∈ t, inclX idx (x idx)) j = if j ∈ t then 0 else x j := by
          intro j
          change x j - (∑ idx ∈ t, inclX idx (x idx)) j = if j ∈ t then 0 else x j
          rw [sum_apply_X]
          by_cases hj : j ∈ t
          · rw [if_pos hj, Finset.sum_eq_single j]
            · simp
            · intro b _ hbj; simp [inclX_apply, Ne.symm hbj]
            · intro h; exact absurd hj h
          · rw [if_neg hj, Finset.sum_eq_zero]
            · simp
            · intro b hb; have hne : j ≠ b := fun h => hj (h ▸ hb); simp [inclX_apply, hne]
        calc ∑ j ∈ u, ‖(x - ∑ idx ∈ t, inclX idx (x idx)) j‖ ^ 2
            = ∑ j ∈ u, (if j ∉ t then ‖x j‖ ^ 2 else 0) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [hcoord j]; split_ifs <;> simp_all
          _ = ∑ j ∈ u \ t, ‖x j‖ ^ 2 := by
              rw [← Finset.sum_filter]
              congr 1; ext j; simp
          _ ≤ (δ / 2) ^ 2 := by
              have hdisj' : Disjoint t (u \ t) := Finset.disjoint_sdiff
              have hle1 : ∑ j ∈ t ∪ (u \ t), ‖x j‖ ^ 2 ≤ ‖x‖ ^ 2 := sum_norm_sq_le_X x _
              rw [Finset.sum_union hdisj'] at hle1
              have hge1 := ht₀ t ht
              rw [Real.dist_eq, abs_lt] at hge1
              linarith
      linarith [norm_sub_rev x (∑ idx ∈ t, inclX idx (x idx))]
    set ψ := φ - ∑ idx ∈ s, (φ.comp (inclX idx)).comp (projX idx)
    have hψconv : Tendsto (fun t : Finset Idx => |ψ (∑ idx ∈ t, inclX idx (x idx))|) atTop (nhds |ψ x|) :=
      (ψ.continuous.continuousAt.tendsto.comp hconv).abs
    refine le_of_tendsto hψconv (eventually_atTop.mpr ⟨s, fun t ht => ?_⟩)
    have hψeval : ψ (∑ idx ∈ t, inclX idx (x idx)) = ∑ idx ∈ t \ s, φ (inclX idx (x idx)) := by
      rw [map_sum]
      have hterm : ∀ j : Idx, ψ (inclX j (x j)) = if j ∉ s then φ (inclX j (x j)) else 0 := by
        intro j
        simp only [ψ, FunLike.coe_sub, Pi.sub_apply, FunLike.coe_sum, Finset.sum_apply,
          ContinuousLinearMap.comp_apply, projX_apply, inclX_apply]
        by_cases hj : j ∈ s
        · rw [if_neg (not_not.mpr hj)]
          rw [Finset.sum_eq_single j]
          · simp
          · intro b _ hbj; rw [if_neg hbj, map_zero, map_zero]
          · intro h; exact absurd hj h
        · rw [if_pos hj]
          have h0 : ∑ b ∈ s, φ (inclX b (if b = j then x j else 0)) = 0 := by
            refine Finset.sum_eq_zero fun b hb => ?_
            have hne : b ≠ j := fun h => hj (h ▸ hb)
            rw [if_neg hne, map_zero, map_zero]
          rw [h0, sub_zero]
      calc ∑ idx ∈ t, ψ (inclX idx (x idx))
          = ∑ idx ∈ t, (if idx ∉ s then φ (inclX idx (x idx)) else 0) :=
            Finset.sum_congr rfl fun idx _ => hterm idx
        _ = ∑ idx ∈ t \ s, φ (inclX idx (x idx)) := by
            rw [← Finset.sum_filter]; congr 1; ext j; simp
    rw [hψeval]
    have h1 : |∑ idx ∈ t \ s, φ (inclX idx (x idx))| ≤ ∑ idx ∈ t \ s, ‖φ.comp (inclX idx)‖ * ‖x idx‖ := by
      calc |∑ idx ∈ t \ s, φ (inclX idx (x idx))|
          ≤ ∑ idx ∈ t \ s, |φ (inclX idx (x idx))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ idx ∈ t \ s, ‖φ.comp (inclX idx)‖ * ‖x idx‖ := Finset.sum_le_sum fun idx _ => by
          simpa [Real.norm_eq_abs] using (φ.comp (inclX idx)).le_opNorm (x idx)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (t \ s) (fun idx => ‖φ.comp (inclX idx)‖) (fun idx => ‖x idx‖)
    have h2 : ∑ idx ∈ t \ s, ‖φ.comp (inclX idx)‖ ^ 2 ≤ (ε / 2) ^ 2 :=
      htail (t \ s) Finset.disjoint_sdiff
    have h3 : ∑ idx ∈ t \ s, ‖x idx‖ ^ 2 ≤ ‖x‖ ^ 2 := sum_norm_sq_le_X x (t \ s)
    have hsq : (∑ idx ∈ t \ s, ‖φ.comp (inclX idx)‖ * ‖x idx‖) ^ 2 ≤ (ε / 2 * ‖x‖) ^ 2 := by
      rw [mul_pow]
      exact hcs.trans (mul_le_mul h2 h3 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    have h4 : ∑ idx ∈ t \ s, ‖φ.comp (inclX idx)‖ * ‖x idx‖ ≤ ε / 2 * ‖x‖ := by
      nlinarith [sq_nonneg ((∑ idx ∈ t \ s, ‖φ.comp (inclX idx)‖ * ‖x idx‖) - ε / 2 * ‖x‖),
        Finset.sum_nonneg (s := t \ s) (fun idx _ => mul_nonneg (norm_nonneg (φ.comp (inclX idx))) (norm_nonneg (x idx))),
        mul_nonneg (show (0 : ℝ) ≤ ε / 2 by linarith) (norm_nonneg x)]
    exact h1.trans h4
  linarith

lemma xBidual_decomp (ξ : StrongDual ℝ (StrongDual ℝ X)) :
    ξ = bidualLift (fun idx => coord idx ξ) (summable_coord_sq ξ) +
      NormedSpace.inclusionInDoubleDual ℝ X (xBidualPart ξ) := by
  ext φ
  set η : StrongDual ℝ (StrongDual ℝ X) :=
    bidualLift (fun idx => coord idx ξ) (summable_coord_sq ξ) +
      NormedSpace.inclusionInDoubleDual ℝ X (xBidualPart ξ)
  -- Show ξ = η on every (ψ.comp (projX idx))
  have hcomp : ∀ (idx : Idx) (ψ : StrongDual ℝ James),
      ξ (ψ.comp (projX idx)) = η (ψ.comp (projX idx)) := by
    intro idx ψ
    have hL : ξ (ψ.comp (projX idx)) = pushBidual (projX idx) ξ ψ := rfl
    rw [hL, James.bidual_decomp (pushBidual (projX idx) ξ)]
    simp only [η, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    congr 1
    · change coord idx ξ * James.one ψ = ∑' j : Idx, coord j ξ * James.one ((ψ.comp (projX idx)).comp (inclX j))
      rw [tsum_eq_single idx]
      · congr 1; congr 1; ext a; simp [ContinuousLinearMap.comp_apply, projX_apply, inclX_apply]
      · intro j hj
        have h0 : (ψ.comp (projX idx)).comp (inclX j) = 0 := by
          ext a; simp [ContinuousLinearMap.comp_apply, projX_apply, inclX_apply, Ne.symm hj]
        rw [h0, map_zero, mul_zero]
  -- Approximate φ in norm by finite sums ∑_{idx ∈ s} (φ ∘ inclX idx) ∘ projX idx
  by_contra hne
  have hpos : 0 < |ξ φ - η φ| := abs_pos.mpr (sub_ne_zero.mpr hne)
  set ε := |ξ φ - η φ| / (‖ξ - η‖ + 1)
  have hε : 0 < ε := by
    have : 0 < ‖ξ - η‖ + 1 := by linarith [norm_nonneg (ξ - η)]
    positivity
  rcases dual_approx_finset φ ε hε with ⟨s, hs⟩
  set φs := ∑ idx ∈ s, (φ.comp (inclX idx)).comp (projX idx)
  have hEqs : ξ φs = η φs := by
    simp only [φs, map_sum]
    exact Finset.sum_congr rfl fun idx _ => hcomp idx (φ.comp (inclX idx))
  have hdiff : ξ φ - η φ = (ξ - η) (φ - φs) := by
    simp only [FunLike.coe_sub, Pi.sub_apply, map_sub, hEqs]
    ring
  have hle : |ξ φ - η φ| ≤ ‖ξ - η‖ * ‖φ - φs‖ := by
    rw [hdiff]
    simpa [Real.norm_eq_abs] using (ξ - η).le_opNorm (φ - φs)
  have hlt : ‖ξ - η‖ * ‖φ - φs‖ < |ξ φ - η φ| := by
    calc ‖ξ - η‖ * ‖φ - φs‖ ≤ ‖ξ - η‖ * ε := by
          by_cases h0 : ‖ξ - η‖ = 0
          · simp [h0]
          · have hpos' : 0 < ‖ξ - η‖ := lt_of_le_of_ne (ContinuousLinearMap.opNorm_nonneg _) (Ne.symm h0)
            exact (mul_lt_mul_of_pos_left hs hpos').le
      _ < |ξ φ - η φ| := by
          dsimp [ε]
          rw [mul_div_assoc', div_lt_iff₀ (by linarith [norm_nonneg (ξ - η)])]
          nlinarith [norm_nonneg (ξ - η)]
  linarith

/-! #### Block-diagonal Walsh operator T on X and proof that T satisfies RHS -/

noncomputable def walshOpFun (x : X) : Idx → James := fun ⟨k, i⟩ =>
  ((1 : ℝ) / (2 ^ k : ℝ)) • ∑ j : Fin (2 ^ k), walsh k i j • x ⟨k, j⟩

lemma walshOpFun_block_sum_le (x : X) (k : ℕ) :
    ∑ i : Fin (2 ^ k), ‖walshOpFun x ⟨k, i⟩‖ ^ 2 ≤ ∑ j : Fin (2 ^ k), ‖x ⟨k, j⟩‖ ^ 2 := by
  have h2k : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  have h1 : ∀ i : Fin (2 ^ k), ‖walshOpFun x ⟨k, i⟩‖ ≤
      ((1 : ℝ) / (2 ^ k : ℝ)) * ∑ j : Fin (2 ^ k), ‖x ⟨k, j⟩‖ := by
    intro i
    dsimp [walshOpFun]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖∑ j : Fin (2 ^ k), walsh k i j • x ⟨k, j⟩‖
        ≤ ∑ j : Fin (2 ^ k), ‖walsh k i j • x ⟨k, j⟩‖ := norm_sum_le _ _
      _ = ∑ j : Fin (2 ^ k), ‖x ⟨k, j⟩‖ := Finset.sum_congr rfl fun j _ => by
          rw [norm_smul, Real.norm_eq_abs, walsh_abs, one_mul]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (2 ^ k)))
    (fun _ => (1 : ℝ)) (fun j => ‖x ⟨k, j⟩‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat] at hcs
  calc ∑ i : Fin (2 ^ k), ‖walshOpFun x ⟨k, i⟩‖ ^ 2
      ≤ ∑ _i : Fin (2 ^ k), (((1 : ℝ) / (2 ^ k : ℝ)) * ∑ j : Fin (2 ^ k), ‖x ⟨k, j⟩‖) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hnn : 0 ≤ ((1 : ℝ) / (2 ^ k : ℝ)) * ∑ j : Fin (2 ^ k), ‖x ⟨k, j⟩‖ :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => norm_nonneg (x ⟨k, j⟩))
        exact sq_le_sq' (by linarith [norm_nonneg (walshOpFun x ⟨k, i⟩)]) (h1 i)
    _ = (2 ^ k : ℝ) * (((1 : ℝ) / (2 ^ k : ℝ)) * ∑ j : Fin (2 ^ k), ‖x ⟨k, j⟩‖) ^ 2 := by
        simp [Nat.cast_pow]
    _ = (∑ j : Fin (2 ^ k), ‖x ⟨k, j⟩‖) ^ 2 / (2 ^ k : ℝ) := by field_simp
    _ ≤ ((2 ^ k : ℝ) * ∑ j : Fin (2 ^ k), ‖x ⟨k, j⟩‖ ^ 2) / (2 ^ k : ℝ) :=
        div_le_div_of_nonneg_right hcs h2k.le
    _ = ∑ j : Fin (2 ^ k), ‖x ⟨k, j⟩‖ ^ 2 := by field_simp

lemma walshOpFun_sum_le (x : X) (s : Finset Idx) :
    ∑ idx ∈ s, ‖walshOpFun x idx‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  classical
  let ks : Finset ℕ := s.image Sigma.fst
  let sBig : Finset Idx := ks.sigma fun k => Finset.univ
  have hsub : s ⊆ sBig := by
    intro ⟨k, i⟩ hmem
    exact Finset.mem_sigma.mpr ⟨Finset.mem_image.mpr ⟨⟨k, i⟩, hmem, rfl⟩, Finset.mem_univ i⟩
  calc ∑ idx ∈ s, ‖walshOpFun x idx‖ ^ 2
      ≤ ∑ idx ∈ sBig, ‖walshOpFun x idx‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    _ = ∑ k ∈ ks, ∑ i : Fin (2 ^ k), ‖walshOpFun x ⟨k, i⟩‖ ^ 2 := Finset.sum_sigma _ _ _
    _ ≤ ∑ k ∈ ks, ∑ j : Fin (2 ^ k), ‖x ⟨k, j⟩‖ ^ 2 :=
        Finset.sum_le_sum fun k _ => walshOpFun_block_sum_le x k
    _ = ∑ idx ∈ sBig, ‖x idx‖ ^ 2 := (Finset.sum_sigma ks (fun _ => Finset.univ) (fun idx : Idx => ‖x idx‖ ^ 2)).symm
    _ ≤ ‖x‖ ^ 2 := sum_norm_sq_le_X x sBig

noncomputable def walshOp : X →L[ℝ] X :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨walshOpFun x, memLp_two_of_sum_le (walshOpFun_sum_le x)⟩
      map_add' := fun x y => X_ext fun ⟨k, i⟩ => by
        change walshOpFun (x + y) ⟨k, i⟩ = walshOpFun x ⟨k, i⟩ + walshOpFun y ⟨k, i⟩
        simp only [walshOpFun, ← smul_add, ← Finset.sum_add_distrib]
        rfl
      map_smul' := fun r x => X_ext fun ⟨k, i⟩ => by
        change walshOpFun (r • x) ⟨k, i⟩ = r • walshOpFun x ⟨k, i⟩
        simp only [walshOpFun, smul_comm r, Finset.smul_sum]
        rfl }
    1
    (fun x => by
      rw [one_mul]
      exact norm_X_le_of_sum_le (norm_nonneg x) (walshOpFun_sum_le x))

lemma walshOp_incl (k : ℕ) (j : Fin (2 ^ k)) (a : James) :
    walshOp (inclX ⟨k, j⟩ a) =
      ∑ i : Fin (2 ^ k), inclX ⟨k, i⟩ (((1 : ℝ) / (2 ^ k : ℝ) * walsh k i j) • a) := by
  refine X_ext fun ⟨k', i'⟩ => ?_
  rw [sum_apply_X]
  change walshOpFun (inclX ⟨k, j⟩ a) ⟨k', i'⟩ = _
  dsimp [walshOpFun]
  by_cases hk : k' = k
  · subst hk
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i']
      · simp [inclX_apply, mul_smul]
      · intro b _ hbi
        have hne : (⟨k', i'⟩ : Idx) ≠ ⟨k', b⟩ := by intro h; exact hbi (by cases h; rfl)
        simp [inclX_apply, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hbj
      have hne : (⟨k', b⟩ : Idx) ≠ ⟨k', j⟩ := by intro h; exact hbj (by cases h; rfl)
      simp [inclX_apply, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hL : ∑ b : Fin (2 ^ k'), walsh k' i' b • (inclX ⟨k, j⟩ a) ⟨k', b⟩ = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      have hne : (⟨k', b⟩ : Idx) ≠ ⟨k, j⟩ := fun h => hk (congrArg Sigma.fst h)
      simp [inclX_apply, hne]
    have hR : ∑ i : Fin (2 ^ k), (inclX ⟨k, i⟩ (((1 : ℝ) / (2 ^ k : ℝ) * walsh k i j) • a)) ⟨k', i'⟩ = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : (⟨k', i'⟩ : Idx) ≠ ⟨k, i⟩ := fun h => hk (congrArg Sigma.fst h)
      simp [inclX_apply, hne]
    rw [hL, smul_zero, hR]

lemma walshOp_coord (ξ : StrongDual ℝ (StrongDual ℝ X)) (k : ℕ) (i : Fin (2 ^ k)) :
    coord ⟨k, i⟩ (pushBidual walshOp ξ) =
      ((1 : ℝ) / (2 ^ k : ℝ)) * ∑ j : Fin (2 ^ k), walsh k i j * coord ⟨k, j⟩ ξ := by
  have hcomp : (projX ⟨k, i⟩).comp walshOp =
      ((1 : ℝ) / (2 ^ k : ℝ)) • ∑ j : Fin (2 ^ k), walsh k i j • projX ⟨k, j⟩ := by
    ext x
    refine James.ext fun n => ?_
    simp only [ContinuousLinearMap.comp_apply, projX_apply, FunLike.coe_smul, Pi.smul_apply,
      FunLike.coe_sum, Finset.sum_apply]
    change (walshOpFun x ⟨k, i⟩).toFun n = _
    simp [walshOpFun, James.sum_toFun]
  have hpb : pushBidual (projX ⟨k, i⟩) (pushBidual walshOp ξ) =
      ((1 : ℝ) / (2 ^ k : ℝ)) • ∑ j : Fin (2 ^ k), walsh k i j • pushBidual (projX ⟨k, j⟩) ξ := by
    ext φ
    simp only [pushBidual_apply_apply, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum,
      Finset.sum_apply, smul_eq_mul]
    rw [ContinuousLinearMap.comp_assoc, hcomp]
    have hφc : φ.comp (((1 : ℝ) / (2 ^ k : ℝ)) • ∑ j : Fin (2 ^ k), walsh k i j • projX ⟨k, j⟩) =
        ((1 : ℝ) / (2 ^ k : ℝ)) • ∑ j : Fin (2 ^ k), walsh k i j • (φ.comp (projX ⟨k, j⟩)) := by
      ext x
      simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum,
        Finset.sum_apply, map_smul, map_sum, smul_eq_mul]
    rw [hφc, map_smul, map_sum]
    simp [smul_eq_mul]
  change James.jLim (pushBidual (projX ⟨k, i⟩) (pushBidual walshOp ξ)) = _
  rw [hpb, map_smul, map_sum]
  simp [coord, smul_eq_mul]

lemma walshOp_satisfies_rhs :
    ∀ ε > (0 : ℝ), ∃ G : StrongDual ℝ (StrongDual ℝ X) →L[ℝ] StrongDual ℝ (StrongDual ℝ X),
      (∃ (m : ℕ) (v : Fin m → StrongDual ℝ (StrongDual ℝ X)),
        ∀ ξ : StrongDual ℝ (StrongDual ℝ X), ∃ c : Fin m → ℝ, G ξ = ∑ i, c i • v i) ∧
      (∀ x : X, ∃ y : X,
        G (NormedSpace.inclusionInDoubleDual ℝ X x) = NormedSpace.inclusionInDoubleDual ℝ X y) ∧
      ∀ ξ : StrongDual ℝ (StrongDual ℝ X),
        infDist (ξ.comp ((ContinuousLinearMap.compL ℝ X X ℝ).flip walshOp) - G ξ)
            (Set.range (NormedSpace.inclusionInDoubleDual ℝ X)) ≤
          ε * infDist ξ (Set.range (NormedSpace.inclusionInDoubleDual ℝ X)) := by
  intro ε hε
  -- Pick M such that (1 / 2^M) ≤ ε^2
  obtain ⟨M, hM⟩ : ∃ M : ℕ, (1 : ℝ) / (2 ^ M : ℝ) ≤ ε ^ 2 := by
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε ^ 2)
    refine ⟨M, ?_⟩
    have hpow : (M : ℝ) ≤ (2 ^ M : ℝ) := by
      exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := M))
    have hgt : 1 / ε ^ 2 < (2 ^ M : ℝ) := hM.trans_le hpow
    rw [div_le_iff₀ (by positivity)]
    have := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hgt
    linarith
  let FM : Finset Idx := (Finset.range M).sigma fun k => Finset.univ
  let coeffG (idx : Idx) (ξ : StrongDual ℝ (StrongDual ℝ X)) : ℝ :=
    ((1 : ℝ) / (2 ^ idx.1 : ℝ)) * ∑ j : Fin (2 ^ idx.1), walsh idx.1 idx.2 j * coord ⟨idx.1, j⟩ ξ
  have hcoeffG_add : ∀ idx ξ₁ ξ₂, coeffG idx (ξ₁ + ξ₂) = coeffG idx ξ₁ + coeffG idx ξ₂ := by
    intro idx ξ₁ ξ₂
    simp only [coeffG, map_add, mul_add, Finset.sum_add_distrib]
  have hcoeffG_smul : ∀ idx (r : ℝ) ξ, coeffG idx (r • ξ) = r * coeffG idx ξ := by
    intro idx r ξ
    simp only [coeffG, map_smul, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hcoeffG_bound : ∀ idx ξ, |coeffG idx ξ| ≤ ‖ξ‖ := by
    intro idx ξ
    dsimp [coeffG]
    rw [abs_mul, abs_of_pos (by positivity)]
    have h1 : |∑ j : Fin (2 ^ idx.1), walsh idx.1 idx.2 j * coord ⟨idx.1, j⟩ ξ| ≤
        ∑ j : Fin (2 ^ idx.1), |coord ⟨idx.1, j⟩ ξ| := by
      calc |∑ j : Fin (2 ^ idx.1), walsh idx.1 idx.2 j * coord ⟨idx.1, j⟩ ξ|
          ≤ ∑ j : Fin (2 ^ idx.1), |walsh idx.1 idx.2 j * coord ⟨idx.1, j⟩ ξ| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin (2 ^ idx.1), |coord ⟨idx.1, j⟩ ξ| := Finset.sum_congr rfl fun j _ => by
            rw [abs_mul, walsh_abs, one_mul]
    have h2 : ∀ j : Fin (2 ^ idx.1), |coord ⟨idx.1, j⟩ ξ| ≤ ‖ξ‖ := fun j => by
      have hsq := sum_sq_coord_le_norm_sq ξ {⟨idx.1, j⟩}
      simp only [Finset.sum_singleton] at hsq
      rw [← sq_abs] at hsq
      nlinarith [abs_nonneg (coord ⟨idx.1, j⟩ ξ), ContinuousLinearMap.opNorm_nonneg ξ]
    have h3 : ∑ j : Fin (2 ^ idx.1), |coord ⟨idx.1, j⟩ ξ| ≤ (2 ^ idx.1 : ℝ) * ‖ξ‖ := by
      calc ∑ j : Fin (2 ^ idx.1), |coord ⟨idx.1, j⟩ ξ|
          ≤ ∑ _j : Fin (2 ^ idx.1), ‖ξ‖ := Finset.sum_le_sum fun j _ => h2 j
        _ = (2 ^ idx.1 : ℝ) * ‖ξ‖ := by simp [Nat.cast_pow]
    calc (1 : ℝ) / (2 ^ idx.1 : ℝ) * |∑ j : Fin (2 ^ idx.1), walsh idx.1 idx.2 j * coord ⟨idx.1, j⟩ ξ|
        ≤ (1 : ℝ) / (2 ^ idx.1 : ℝ) * ((2 ^ idx.1 : ℝ) * ‖ξ‖) :=
          mul_le_mul_of_nonneg_left (h1.trans h3) (by positivity)
      _ = ‖ξ‖ := by field_simp
  let G : StrongDual ℝ (StrongDual ℝ X) →L[ℝ] StrongDual ℝ (StrongDual ℝ X) :=
    LinearMap.mkContinuous
      { toFun := fun ξ => ∑ idx ∈ FM, coeffG idx ξ • pushBidual (inclX idx) James.one
        map_add' := fun ξ₁ ξ₂ => by
          simp_rw [hcoeffG_add, add_smul, Finset.sum_add_distrib]
        map_smul' := fun r ξ => by
          simp_rw [hcoeffG_smul, RingHom.id_apply, mul_smul, Finset.smul_sum] }
      (FM.card : ℝ)
      (fun ξ => by
        refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Nat.cast_nonneg _) (ContinuousLinearMap.opNorm_nonneg _)) fun φ => ?_
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
        calc |∑ idx ∈ FM, coeffG idx ξ * pushBidual (inclX idx) James.one φ|
            ≤ ∑ idx ∈ FM, |coeffG idx ξ * pushBidual (inclX idx) James.one φ| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _idx ∈ FM, ‖ξ‖ * ‖φ‖ := Finset.sum_le_sum fun idx _ => by
              rw [abs_mul]
              have hpb : |pushBidual (inclX idx) James.one φ| ≤ ‖φ‖ := by
                have h1 : |James.one (φ.comp (inclX idx))| ≤ ‖φ.comp (inclX idx)‖ := James.abs_oneFun_le _
                have h2 : ‖φ.comp (inclX idx)‖ ≤ ‖φ‖ * ‖inclX idx‖ := ContinuousLinearMap.opNorm_comp_le _ _
                have h3 : ‖inclX idx‖ ≤ 1 := opNorm_inclX_le idx
                calc |pushBidual (inclX idx) James.one φ|
                    = |James.one (φ.comp (inclX idx))| := rfl
                  _ ≤ ‖φ.comp (inclX idx)‖ := h1
                  _ ≤ ‖φ‖ * ‖inclX idx‖ := h2
                  _ ≤ ‖φ‖ * 1 := mul_le_mul_of_nonneg_left h3 (norm_nonneg φ)
                  _ = ‖φ‖ := mul_one _
              exact mul_le_mul (hcoeffG_bound idx ξ) hpb (abs_nonneg _) (ContinuousLinearMap.opNorm_nonneg _)
          _ = (FM.card : ℝ) * ‖ξ‖ * ‖φ‖ := by simp [mul_assoc])
  refine ⟨G, ?_, ?_, ?_⟩
  · -- Finite rank
    let eFM : Fin FM.card ≃ FM := (Fintype.equivFinOfCardEq (by simp)).symm
    refine ⟨FM.card, fun t => pushBidual (inclX (eFM t).1) James.one, fun ξ => ?_⟩
    refine ⟨fun t => coeffG (eFM t).1 ξ, ?_⟩
    change ∑ idx ∈ FM, coeffG idx ξ • pushBidual (inclX idx) James.one = _
    rw [← Finset.sum_attach FM]
    exact (Equiv.sum_comp eFM (fun idx : FM => coeffG idx.1 ξ • pushBidual (inclX idx.1) James.one)).symm
  · -- Maps J_X(X) into J_X(X): in fact G(J_X x) = 0 = J_X 0
    intro x
    refine ⟨0, ?_⟩
    change ∑ idx ∈ FM, coeffG idx (NormedSpace.inclusionInDoubleDual ℝ X x) • pushBidual (inclX idx) James.one =
      NormedSpace.inclusionInDoubleDual ℝ X 0
    rw [map_zero]
    refine Finset.sum_eq_zero fun idx _ => ?_
    simp [coeffG, coord_incl]
  · -- Quotient approximation bound
    intro ξ
    have hη_eq : ξ.comp ((ContinuousLinearMap.compL ℝ X X ℝ).flip walshOp) - G ξ =
        pushBidual walshOp ξ - G ξ := rfl
    rw [hη_eq]
    set η := pushBidual walshOp ξ - G ξ
    have hcoord_G : ∀ idx : Idx, coord idx (G ξ) =
        if idx.1 < M then coeffG idx ξ else 0 := by
      intro idx
      change coord idx (∑ b ∈ FM, coeffG b ξ • pushBidual (inclX b) James.one) = _
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, coord_incl_one]
      by_cases hlt : idx.1 < M
      · rw [if_pos hlt]
        have hmem : idx ∈ FM := Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hlt, Finset.mem_univ _⟩
        rw [Finset.sum_eq_single idx]
        · simp
        · intro b _ hbi; simp [Ne.symm hbi]
        · intro h; exact absurd hmem h
      · rw [if_neg hlt]
        refine Finset.sum_eq_zero fun b hb => ?_
        have hb1 : b.1 < M := Finset.mem_range.mp (Finset.mem_sigma.mp hb).1
        have hne : idx ≠ b := fun h => hlt (h ▸ hb1)
        simp [hne]
    have hcoord_η : ∀ idx : Idx, coord idx η =
        if idx.1 < M then 0 else ((1 : ℝ) / (2 ^ idx.1 : ℝ)) *
          ∑ j : Fin (2 ^ idx.1), walsh idx.1 idx.2 j * coord ⟨idx.1, j⟩ ξ := by
      intro ⟨k, i⟩
      change coord ⟨k, i⟩ (pushBidual walshOp ξ - G ξ) = _
      rw [coord_sub, walshOp_coord, hcoord_G]
      dsimp [coeffG]
      split_ifs <;> ring
    have hinf_le : infDist η (Set.range (NormedSpace.inclusionInDoubleDual ℝ X)) ≤
        Real.sqrt (∑' idx : Idx, (coord idx η) ^ 2) := by
      calc infDist η (Set.range (NormedSpace.inclusionInDoubleDual ℝ X))
          ≤ dist η (NormedSpace.inclusionInDoubleDual ℝ X (xBidualPart η)) :=
            infDist_le_dist_of_mem ⟨xBidualPart η, rfl⟩
        _ = ‖bidualLift (fun idx => coord idx η) (summable_coord_sq η)‖ := by
            rw [dist_bidual]
            have : η - NormedSpace.inclusionInDoubleDual ℝ X (xBidualPart η) =
                bidualLift (fun idx => coord idx η) (summable_coord_sq η) := by
              ext φ
              have h := congrArg (fun f : StrongDual ℝ (StrongDual ℝ X) => f φ) (xBidual_decomp η)
              change η φ - (NormedSpace.inclusionInDoubleDual ℝ X (xBidualPart η)) φ = _
              change η φ = bidualLift (fun idx => coord idx η) (summable_coord_sq η) φ +
                (NormedSpace.inclusionInDoubleDual ℝ X (xBidualPart η)) φ at h
              linarith
            rw [this]
        _ ≤ Real.sqrt (∑' idx : Idx, (coord idx η) ^ 2) := norm_bidualLift_le _ _
    -- Bound ∑' idx, (coord idx η)^2 ≤ ε^2 * ∑' idx, (coord idx ξ)^2
    have htsum_le : ∑' idx : Idx, (coord idx η) ^ 2 ≤
        ε ^ 2 * ∑' idx : Idx, (coord idx ξ) ^ 2 := by
      refine Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) fun s => ?_
      classical
      let ks : Finset ℕ := s.image Sigma.fst
      let sBig : Finset Idx := ks.sigma fun k => Finset.univ
      have hsub : s ⊆ sBig := fun ⟨k, i⟩ hmem =>
        Finset.mem_sigma.mpr ⟨Finset.mem_image.mpr ⟨⟨k, i⟩, hmem, rfl⟩, Finset.mem_univ i⟩
      calc ∑ idx ∈ s, (coord idx η) ^ 2
          ≤ ∑ idx ∈ sBig, (coord idx η) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
        _ = ∑ k ∈ ks, ∑ i : Fin (2 ^ k), (coord ⟨k, i⟩ η) ^ 2 := Finset.sum_sigma _ _ _
        _ ≤ ∑ k ∈ ks, ε ^ 2 * ∑ j : Fin (2 ^ k), (coord ⟨k, j⟩ ξ) ^ 2 := by
            refine Finset.sum_le_sum fun k _ => ?_
            by_cases hk : k < M
            · simp only [hcoord_η, hk, ↓reduceIte, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero]
              exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            · have hkge : M ≤ k := Nat.le_of_not_lt hk
              have hblock : ∑ i : Fin (2 ^ k), (coord ⟨k, i⟩ η) ^ 2 =
                  ((1 : ℝ) / (2 ^ k : ℝ)) * ∑ j : Fin (2 ^ k), (coord ⟨k, j⟩ ξ) ^ 2 := by
                have h2k : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
                calc ∑ i : Fin (2 ^ k), (coord ⟨k, i⟩ η) ^ 2
                    = ∑ i : Fin (2 ^ k), (((1 : ℝ) / (2 ^ k : ℝ)) ^ 2 *
                        (∑ j : Fin (2 ^ k), walsh k i j * coord ⟨k, j⟩ ξ) ^ 2) := by
                      refine Finset.sum_congr rfl fun i _ => ?_
                      rw [hcoord_η ⟨k, i⟩, if_neg hk, mul_pow]
                  _ = ((1 : ℝ) / (2 ^ k : ℝ)) ^ 2 *
                        ∑ i : Fin (2 ^ k), (∑ j : Fin (2 ^ k), walsh k i j * coord ⟨k, j⟩ ξ) ^ 2 := by
                      rw [← Finset.mul_sum]
                  _ = ((1 : ℝ) / (2 ^ k : ℝ)) ^ 2 *
                        ((2 ^ k : ℝ) * ∑ j : Fin (2 ^ k), (coord ⟨k, j⟩ ξ) ^ 2) := by
                      rw [walsh_l2_norm_sq]
                  _ = ((1 : ℝ) / (2 ^ k : ℝ)) * ∑ j : Fin (2 ^ k), (coord ⟨k, j⟩ ξ) ^ 2 := by
                      field_simp
              rw [hblock]
              have hpow_le : (1 : ℝ) / (2 ^ k : ℝ) ≤ (1 : ℝ) / (2 ^ M : ℝ) := by
                refine one_div_le_one_div_of_le (by positivity) ?_
                exact_mod_cast Nat.pow_le_pow_right (by norm_num) hkge
              exact mul_le_mul_of_nonneg_right (hpow_le.trans hM)
                (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        _ = ε ^ 2 * ∑ idx ∈ sBig, (coord idx ξ) ^ 2 := by
            rw [← Finset.mul_sum, ← Finset.sum_sigma ks (fun _ => Finset.univ) (fun idx : Idx => (coord idx ξ) ^ 2)]
        _ ≤ ε ^ 2 * ∑' idx : Idx, (coord idx ξ) ^ 2 :=
            mul_le_mul_of_nonneg_left ((summable_coord_sq ξ).sum_le_tsum sBig fun _ _ => sq_nonneg _)
              (sq_nonneg _)
    calc infDist η (Set.range (NormedSpace.inclusionInDoubleDual ℝ X))
        ≤ Real.sqrt (∑' idx : Idx, (coord idx η) ^ 2) := hinf_le
      _ ≤ Real.sqrt (ε ^ 2 * (infDist ξ (Set.range (NormedSpace.inclusionInDoubleDual ℝ X))) ^ 2) := by
          refine Real.sqrt_le_sqrt (htsum_le.trans ?_)
          exact mul_le_mul_of_nonneg_left (tsum_coord_sq_le_infDist_sq ξ) (sq_nonneg _)
      _ = ε * infDist ξ (Set.range (NormedSpace.inclusionInDoubleDual ℝ X)) := by
          rw [← mul_pow, Real.sqrt_sq (mul_nonneg hε.le infDist_nonneg)]

/-! ### Module 5: List/Finset 2-variation and Monotone Interpolation Isometry (Lemma 2.9) -/

def varSqList (x : ℕ → ℝ) : List ℕ → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: t => (x b - x a) ^ 2 + varSqList x (b :: t)

lemma varSqList_nonneg (x : ℕ → ℝ) (l : List ℕ) : 0 ≤ varSqList x l := by
  induction l with
  | nil => simp [varSqList]
  | cons a t ih =>
    cases t with
    | nil => simp [varSqList]
    | cons b t' =>
      simp only [varSqList]
      exact add_nonneg (sq_nonneg _) ih

lemma varSqList_append_cons (x : ℕ → ℝ) (l₁ : List ℕ) (m : ℕ) (l₂ : List ℕ) :
    varSqList x (l₁ ++ m :: l₂) = varSqList x (l₁ ++ [m]) + varSqList x (m :: l₂) := by
  induction l₁ with
  | nil => simp [varSqList]
  | cons a t ih =>
    cases t with
    | nil => simp [varSqList]
    | cons b t' =>
      simp only [List.cons_append, varSqList] at ih ⊢
      linarith

lemma varSqList_ofFn (x : ℕ → ℝ) (k : ℕ) (p : Fin (k + 1) → ℕ) :
    varSqList x (List.ofFn p) = varSq x k p := by
  induction k with
  | zero =>
    simp [List.ofFn_succ, varSqList, varSq]
  | succ k ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    simp only [varSqList]
    have hih := ih (fun i => p i.succ)
    rw [List.ofFn_succ] at hih
    rw [hih]
    unfold varSq
    rw [Fin.sum_univ_succ]
    simp

lemma list_split_last {α : Type*} (l : List α) (h : l ≠ []) :
    ∃ p : List α, ∃ a : α, p ++ [a] = l :=
  ⟨l.dropLast, l.getLast h, List.dropLast_append_getLast h⟩

lemma sq_sub_le_max_of_between {a b c d : ℝ} (h1 : a ≤ b) (h2 : b ≤ c) :
    (d - b) ^ 2 ≤ (d - a) ^ 2 ∨ (d - b) ^ 2 ≤ (d - c) ^ 2 := by
  by_cases h : b ≤ d
  · left; nlinarith
  · right; nlinarith

lemma varSqList_le_norm_sq (x : James) (l : List ℕ) (hl : l.Pairwise (· < ·)) :
    varSqList x.toFun l ≤ ‖x‖ ^ 2 := by
  cases l with
  | nil => simp [varSqList]
  | cons a t =>
    let p : Fin (t.length + 1) → ℕ := fun i => (a :: t)[i.1]'(by simpa using i.2)
    have hp : StrictMono p := by
      intro i j hij
      exact List.pairwise_iff_getElem.mp hl i.1 j.1 (by simpa using i.2) (by simpa using j.2) hij
    have hofFn : List.ofFn p = a :: t := by
      refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
      rw [List.getElem_ofFn]
    rw [← hofFn, varSqList_ofFn]
    exact James.varSqChain_le_norm_sq x ⟨t.length, ⟨p, hp⟩⟩

lemma norm_le_iff_varSqList {x : James} {C : ℝ} (hC : 0 ≤ C) :
    ‖x‖ ≤ C ↔ ∀ l : List ℕ, l.Pairwise (· < ·) → varSqList x.toFun l ≤ C ^ 2 := by
  constructor
  · intro h l hl
    exact (varSqList_le_norm_sq x l hl).trans (sq_le_sq' (by linarith [norm_nonneg x]) h)
  · intro h
    refine (James.norm_le_iff hC).mpr fun ⟨k, ⟨p, hp⟩⟩ => ?_
    unfold varSqChain
    rw [← varSqList_ofFn]
    refine h (List.ofFn p) ?_
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn]
    exact hp (show (⟨i, by simpa using hi⟩ : Fin (k + 1)) < ⟨j, by simpa using hj⟩ from hij)

noncomputable def varSqFinset (x : ℕ → ℝ) (s : Finset ℕ) : ℝ :=
  varSqList x (s.sort (· ≤ ·))

lemma sort_pairwise_lt (s : Finset ℕ) : (s.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle : (s.sort (· ≤ ·)).Pairwise (· ≤ ·) := s.pairwise_sort (· ≤ ·)
  have hnd : (s.sort (· ≤ ·)).Nodup := s.sort_nodup (· ≤ ·)
  exact (hle.and hnd).imp fun h => lt_of_le_of_ne h.1 h.2

lemma varSqFinset_le_norm_sq (x : James) (s : Finset ℕ) :
    varSqFinset x.toFun s ≤ ‖x‖ ^ 2 :=
  varSqList_le_norm_sq x _ (sort_pairwise_lt s)

lemma varSqList_eq_varSqFinset (x : ℕ → ℝ) (l : List ℕ) (hl : l.Pairwise (· < ·)) :
    varSqList x l = varSqFinset x l.toFinset := by
  unfold varSqFinset
  congr 1
  have h1 : (l.toFinset.sort (· ≤ ·)).Pairwise (· < ·) := sort_pairwise_lt _
  have hperm : l.Perm (l.toFinset.sort (· ≤ ·)) := by
    refine (List.perm_ext_iff_of_nodup (hl.imp ne_of_lt) (l.toFinset.sort_nodup _)).mpr fun a => ?_
    simp
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) (hl.imp le_of_lt) (h1.imp le_of_lt)

/-! #### Monotone interpolation theorem (covers both Lemma 2.9 and stretch T_n) -/

structure MonotoneInterp (m : ℕ) (knots : Fin (m + 1) → ℕ) (x z : ℕ → ℝ) : Prop where
  knots_strictMono : StrictMono knots
  at_knots : ∀ k : Fin (m + 1), z (knots k) = x k.1
  before_zero : ∀ n < knots 0, z n = x 0
  after_last : ∀ n ≥ knots (Fin.last m), z n = x m
  mono_seg : ∀ (k : Fin m) (a b : ℕ),
    knots k.castSucc ≤ a → a ≤ b → b ≤ knots k.succ →
    (x k.1 ≤ x (k.1 + 1) → z a ≤ z b) ∧ (x (k.1 + 1) ≤ x k.1 → z b ≤ z a)

lemma strictMono_locate {m : ℕ} (knots : Fin (m + 1) → ℕ) (hsm : StrictMono knots) (n : ℕ)
    (hge : knots 0 ≤ n) (hle : n ≤ knots (Fin.last m)) (hnot : n ∉ Set.range knots) :
    ∃ k : Fin m, knots k.castSucc < n ∧ n < knots k.succ := by
  induction m with
  | zero =>
    have heq : n = knots 0 := le_antisymm (by simpa using hle) hge
    exact absurd ⟨0, heq.symm⟩ hnot
  | succ m ih =>
    by_cases hlt : n ≤ knots (Fin.last m).castSucc
    · have hnot' : n ∉ Set.range (fun i : Fin (m + 1) => knots i.castSucc) := by
        rintro ⟨i, hi⟩; exact hnot ⟨i.castSucc, hi⟩
      rcases ih (fun i => knots i.castSucc) (fun i j hij => hsm (Fin.castSucc_lt_castSucc_iff.mpr hij))
        hge hlt hnot' with ⟨k, hk1, hk2⟩
      exact ⟨k.castSucc, hk1, hk2⟩
    · refine ⟨Fin.last m, by omega, ?_⟩
      have hne : n ≠ knots (Fin.last (m + 1)) := fun h => hnot ⟨Fin.last (m + 1), h.symm⟩
      exact lt_of_le_of_ne hle hne

lemma MonotoneInterp.between {m : ℕ} {knots : Fin (m + 1) → ℕ} {x z : ℕ → ℝ}
    (hI : MonotoneInterp m knots x z) (k : Fin m) {n : ℕ}
    (h1 : knots k.castSucc ≤ n) (h2 : n ≤ knots k.succ) :
    (z (knots k.castSucc) ≤ z n ∧ z n ≤ z (knots k.succ)) ∨
    (z (knots k.succ) ≤ z n ∧ z n ≤ z (knots k.castSucc)) := by
  rcases le_total (x k.1) (x (k.1 + 1)) with hle | hle
  · left
    exact ⟨(hI.mono_seg k _ _ le_rfl h1 h2).1 hle,
           (hI.mono_seg k _ _ h1 h2 le_rfl).1 hle⟩
  · right
    exact ⟨(hI.mono_seg k _ _ h1 h2 le_rfl).2 hle,
           (hI.mono_seg k _ _ le_rfl h1 h2).2 hle⟩

lemma MonotoneInterp.varSqList_le {m : ℕ} {knots : Fin (m + 1) → ℕ} {x z : ℕ → ℝ}
    (hI : MonotoneInterp m knots x z) :
    ∀ l : List ℕ, l.Pairwise (· < ·) →
      ∃ l' : List ℕ, l'.Pairwise (· < ·) ∧ (∀ a ∈ l', a ∈ Set.range knots) ∧
        varSqList z l ≤ varSqList z l' := by
  classical
  let badCount (l : List ℕ) : ℕ := (l.filter (fun a => decide (a ∉ Set.range knots))).length
  have hmain : ∀ N : ℕ, ∀ l : List ℕ, l.Pairwise (· < ·) → badCount l ≤ N →
      ∃ l' : List ℕ, l'.Pairwise (· < ·) ∧ (∀ a ∈ l', a ∈ Set.range knots) ∧
        varSqList z l ≤ varSqList z l' := by
    intro N
    induction N with
    | zero =>
      intro l hl hbad
      refine ⟨l, hl, ?_, le_rfl⟩
      intro a ha
      by_contra hnot
      have hmem : a ∈ l.filter (fun a => decide (a ∉ Set.range knots)) :=
        List.mem_filter.mpr ⟨ha, by simp [hnot]⟩
      have hpos : 0 < badCount l := List.length_pos_of_mem hmem
      omega
    | succ N ih =>
      intro l hl hbad
      by_cases h0 : badCount l = 0
      · exact ih l hl (by omega)
      have hpos : 0 < badCount l := Nat.pos_of_ne_zero h0
      have ⟨t, ht_mem⟩ := List.exists_mem_of_length_pos hpos
      have ⟨ht_in, ht_not⟩ := List.mem_filter.mp ht_mem
      have ht_bad : t ∉ Set.range knots := by simpa using ht_not
      rcases List.append_of_mem ht_in with ⟨l₁, l₂, rfl⟩
      -- Helper: badCount of (l₁ ++ mid ++ l₂) when all elements of mid are in range knots is < badCount (l₁ ++ t :: l₂)
      have hbad_lt : ∀ mid : List ℕ, (∀ u ∈ mid, u ∈ Set.range knots) →
          badCount (l₁ ++ mid ++ l₂) ≤ N := by
        intro mid hmid
        have h1 : badCount (l₁ ++ t :: l₂) = badCount l₁ + 1 + badCount l₂ := by
          simp only [badCount, List.filter_append, List.filter_cons, List.length_append,
            ht_bad, not_false_eq_true, decide_true, ↓reduceIte, List.length_cons]
          omega
        have h2 : badCount (l₁ ++ mid ++ l₂) = badCount l₁ + badCount mid + badCount l₂ := by
          simp only [badCount, List.filter_append, List.length_append]
        have h3 : badCount mid = 0 := by
          simp only [badCount, List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro u hu; simp [hmid u hu]
        omega
      -- Helper for deleting t: l₁ ++ l₂ is strictly increasing!
      have hdel_pw : (l₁ ++ l₂).Pairwise (· < ·) :=
        hl.sublist (List.Sublist.append_left (List.sublist_cons_self t l₂) l₁)
      -- Helper for replacing t by u when all l₁ < u and u < all l₂:
      have hrep_pw : ∀ u : ℕ, (∀ a ∈ l₁, a < u) → (∀ b ∈ l₂, u < b) →
          (l₁ ++ u :: l₂).Pairwise (· < ·) := by
        intro u hlt1 hlt2
        rw [List.pairwise_append] at hl ⊢
        refine ⟨hl.1, List.pairwise_cons.mpr ⟨hlt2, (List.pairwise_cons.mp hl.2.1).2⟩, ?_⟩
        intro a ha b hb
        rcases List.mem_cons.mp hb with rfl | hb2
        · exact hlt1 a ha
        · exact hl.2.2 a ha b (List.mem_cons_of_mem t hb2)
      -- Helper: varSqList of l₁ ++ [a] when l₁ ends with last₁
      -- Even cleaner: split on l₁.reverse and l₂!
      -- Notice: varSqList z (l₁ ++ t :: l₂) = varSqList z (l₁ ++ [t]) + varSqList z (t :: l₂)
      have hlt_l1 : ∀ a ∈ l₁, a < t := fun a ha =>
        (List.pairwise_append.mp hl).2.2 a ha t List.mem_cons_self
      have hlt_l2 : ∀ b ∈ l₂, t < b := fun b hb =>
        (List.pairwise_cons.mp (List.pairwise_append.mp hl).2.1).1 b hb
      -- Case 1: t < knots 0
      by_cases hbefore : t < knots 0
      · have hzt : z t = x 0 := hI.before_zero t hbefore
        have hzk0 : z (knots 0) = x 0 := hI.at_knots 0
        cases l₁ with
        | nil =>
          cases l₂ with
          | nil =>
            refine ih [knots 0] (by simp) (by simpa using hbad_lt [knots 0] (by simp)) |> fun ⟨l', h1, h2, h3⟩ =>
              ⟨l', h1, h2, by simpa [varSqList] using h3⟩
          | cons b rest =>
            by_cases hb : b ≤ knots 0
            · -- z b = x 0 = z t, so deleting t loses 0!
              have hzb : z b = x 0 := by
                rcases eq_or_lt_of_le hb with rfl | hblt
                · exact hzk0
                · exact hI.before_zero b hblt
              rcases ih (b :: rest) hdel_pw (by simpa using hbad_lt [] (by simp)) with ⟨l', h1, h2, h3⟩
              refine ⟨l', h1, h2, ?_⟩
              simp only [List.nil_append, varSqList, hzt, hzb, sub_self, zero_pow (by norm_num : 2 ≠ 0), zero_add]
              exact h3
            · -- knots 0 < b, so replace t by knots 0!
              have hpw' := hrep_pw (knots 0) (by simp) (fun y hy => by
                rcases List.mem_cons.mp hy with rfl | hy'
                · omega
                · have h1 := (List.pairwise_cons.mp (List.pairwise_cons.mp hl).2).1 y hy'
                  omega)
              rcases ih (knots 0 :: b :: rest) hpw' (by simpa using hbad_lt [knots 0] (by simp)) with ⟨l', h1, h2, h3⟩
              refine ⟨l', h1, h2, ?_⟩
              simp only [List.nil_append, varSqList, hzt, hzk0] at h3 ⊢
              exact h3
        | cons a₁ rest₁ =>
          -- l₁ is nonempty, let a = last of (a₁ :: rest₁); a < t < knots 0 so z a = x 0 = z t!
          -- Deleting t leaves varSqList UNCHANGED!
          have hdel_eq : varSqList z ((a₁ :: rest₁) ++ t :: l₂) = varSqList z ((a₁ :: rest₁) ++ l₂) := by
            have hne : (a₁ :: rest₁) ≠ [] := List.cons_ne_nil _ _
            rcases list_split_last (a₁ :: rest₁) hne with ⟨pref, a, hpref⟩
            rw [← hpref]
            have ha_mem : a ∈ a₁ :: rest₁ := by rw [← hpref]; simp
            have ha_lt : a < t := hlt_l1 a ha_mem
            have hza : z a = x 0 := hI.before_zero a (ha_lt.trans hbefore)
            rw [List.append_assoc, List.append_assoc, List.singleton_append, List.singleton_append]
            rw [varSqList_append_cons z pref a (t :: l₂), varSqList_append_cons z pref a l₂]
            congr 1
            cases l₂ with
            | nil => simp [varSqList, hza, hzt]
            | cons b rest₂ => simp [varSqList, hza, hzt]
          rcases ih ((a₁ :: rest₁) ++ l₂) hdel_pw (by simpa using hbad_lt [] (by simp)) with ⟨l', h1, h2, h3⟩
          exact ⟨l', h1, h2, hdel_eq.le.trans h3⟩
      · -- Case 2: knots (Fin.last m) < t
        by_cases hafter : knots (Fin.last m) < t
        · have hzt : z t = x m := hI.after_last t hafter.le
          have hzkm : z (knots (Fin.last m)) = x m := hI.at_knots (Fin.last m)
          cases l₂ with
          | nil =>
            cases l₁ with
            | nil =>
              rcases ih [knots (Fin.last m)] (by simp) (by simpa using hbad_lt [knots (Fin.last m)] (by simp)) with ⟨l', h1, h2, h3⟩
              exact ⟨l', h1, h2, by simpa [varSqList] using h3⟩
            | cons a₁ rest₁ =>
              have hne : (a₁ :: rest₁) ≠ [] := List.cons_ne_nil _ _
              rcases list_split_last (a₁ :: rest₁) hne with ⟨pref, a, hpref⟩
              by_cases ha : knots (Fin.last m) ≤ a
              · have hza : z a = x m := hI.after_last a ha
                have hdel_eq : varSqList z ((a₁ :: rest₁) ++ [t]) = varSqList z (a₁ :: rest₁) := by
                  rw [← hpref, List.append_assoc, List.singleton_append, varSqList_append_cons z pref a [t]]
                  simp [varSqList, hza, hzt]
                rcases ih (a₁ :: rest₁) (by simpa using hdel_pw) (by simpa using hbad_lt [] (by simp)) with ⟨l', h1, h2, h3⟩
                exact ⟨l', h1, h2, hdel_eq.le.trans h3⟩
              · -- a < knots (Fin.last m), replace t by knots (Fin.last m)
                have hlt1 : ∀ u ∈ a₁ :: rest₁, u < knots (Fin.last m) := by
                  intro u hu
                  rw [← hpref] at hu
                  rcases List.mem_append.mp hu with hu' | hu'
                  · have hpw1 := (List.pairwise_append.mp hl).1
                    rw [← hpref] at hpw1
                    have hu_a : u < a := (List.pairwise_append.mp hpw1).2.2 u hu' a List.mem_cons_self
                    omega
                  · have : u = a := List.mem_singleton.mp hu'
                    omega
                have hpw' := hrep_pw (knots (Fin.last m)) hlt1 (by simp)
                have hrep_eq : varSqList z ((a₁ :: rest₁) ++ [t]) = varSqList z ((a₁ :: rest₁) ++ [knots (Fin.last m)]) := by
                  rw [← hpref, List.append_assoc, List.append_assoc, List.singleton_append, List.singleton_append]
                  rw [varSqList_append_cons z pref a [t], varSqList_append_cons z pref a [knots (Fin.last m)]]
                  simp [varSqList, hzt, hzkm]
                rcases ih ((a₁ :: rest₁) ++ [knots (Fin.last m)]) hpw'
                    (by simpa using hbad_lt [knots (Fin.last m)] (by simp)) with ⟨l', h1, h2, h3⟩
                exact ⟨l', h1, h2, hrep_eq.le.trans h3⟩
          | cons b rest₂ =>
            -- b > t > knots (Fin.last m), so z b = x m = z t; delete t!
            have hzb : z b = x m := hI.after_last b (hafter.trans (hlt_l2 b List.mem_cons_self)).le
            have hdel_eq : varSqList z (l₁ ++ t :: b :: rest₂) = varSqList z (l₁ ++ b :: rest₂) := by
              cases l₁ with
              | nil => simp [varSqList, hzt, hzb]
              | cons a₁ rest₁ =>
                have hne : (a₁ :: rest₁) ≠ [] := List.cons_ne_nil _ _
                rcases list_split_last (a₁ :: rest₁) hne with ⟨pref, a, hpref⟩
                rw [← hpref, List.append_assoc, List.append_assoc, List.singleton_append, List.singleton_append]
                rw [varSqList_append_cons z pref a (t :: b :: rest₂), varSqList_append_cons z pref a (b :: rest₂)]
                simp [varSqList, hzt, hzb]
            rcases ih (l₁ ++ b :: rest₂) hdel_pw (by simpa using hbad_lt [] (by simp)) with ⟨l', h1, h2, h3⟩
            exact ⟨l', h1, h2, hdel_eq.le.trans h3⟩
        · -- Case 3: knots 0 ≤ t ≤ knots (Fin.last m) and t ∉ range knots
          rcases strictMono_locate knots hI.knots_strictMono t (by omega) (by omega) ht_bad with ⟨k₀, hkL, hkR⟩
          set L := knots k₀.castSucc
          set R := knots k₀.succ
          have hL_mem : L ∈ Set.range knots := ⟨k₀.castSucc, rfl⟩
          have hR_mem : R ∈ Set.range knots := ⟨k₀.succ, rfl⟩
          have hbtw := hI.between k₀ hkL.le hkR.le
          -- Split on whether l₁ is empty and whether l₂ is empty
          cases l₁ with
          | nil =>
            cases l₂ with
            | nil =>
              have hmb : badCount [L] ≤ N := by
                simpa using hbad_lt [L] (fun u hu => by rw [List.mem_singleton.mp hu]; exact hL_mem)
              rcases ih [L] (by simp) hmb with ⟨l', h1, h2, h3⟩
              exact ⟨l', h1, h2, by simpa [varSqList] using h3⟩
            | cons b rest₂ =>
              by_cases hLbetter : (z b - z t) ^ 2 ≤ (z b - z L) ^ 2
              · have hpw' := hrep_pw L (by simp) (fun y hy => hkL.trans (hlt_l2 y hy))
                have hmb : badCount (L :: b :: rest₂) ≤ N := by
                  simpa using hbad_lt [L] (fun u hu => by rw [List.mem_singleton.mp hu]; exact hL_mem)
                rcases ih (L :: b :: rest₂) hpw' hmb with ⟨l', h1, h2, h3⟩
                refine ⟨l', h1, h2, le_trans ?_ h3⟩
                simp only [List.nil_append, varSqList]
                linarith
              · -- Then (z b - z t)^2 ≤ (z b - z R)^2 AND R < b!
                have hRbetter : (z b - z t) ^ 2 ≤ (z b - z R) ^ 2 := by
                  rcases hbtw with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · rcases sq_sub_le_max_of_between (d := z b) h1 h2 with hL | hR
                    · exact absurd hL hLbetter
                    · exact hR
                  · rcases sq_sub_le_max_of_between (d := z b) h1 h2 with hR | hL
                    · exact hR
                    · exact absurd hL hLbetter
                have hRltb : R < b := by
                  by_contra hble
                  push Not at hble
                  have htb : t < b := hlt_l2 b List.mem_cons_self
                  rcases le_total (x k₀.1) (x (k₀.1 + 1)) with hle | hle
                  · have h1 := (hI.mono_seg k₀ L t le_rfl hkL.le hkR.le).1 hle
                    have h2 := (hI.mono_seg k₀ t b hkL.le htb.le hble).1 hle
                    nlinarith
                  · have h1 := (hI.mono_seg k₀ L t le_rfl hkL.le hkR.le).2 hle
                    have h2 := (hI.mono_seg k₀ t b hkL.le htb.le hble).2 hle
                    nlinarith
                have hpw' := hrep_pw R (by simp) (fun y hy => by
                  rcases List.mem_cons.mp hy with rfl | hy'
                  · exact hRltb
                  · exact hRltb.trans ((List.pairwise_cons.mp (List.pairwise_cons.mp hl).2).1 y hy'))
                have hmb : badCount (R :: b :: rest₂) ≤ N := by
                  simpa using hbad_lt [R] (fun u hu => by rw [List.mem_singleton.mp hu]; exact hR_mem)
                rcases ih (R :: b :: rest₂) hpw' hmb with ⟨l', h1, h2, h3⟩
                refine ⟨l', h1, h2, le_trans ?_ h3⟩
                simp only [List.nil_append, varSqList]
                linarith
          | cons a₁ rest₁ =>
            have hne : (a₁ :: rest₁) ≠ [] := List.cons_ne_nil _ _
            rcases list_split_last (a₁ :: rest₁) hne with ⟨pref, a, hpref⟩
            have ha_lt_t : a < t := hlt_l1 a (by rw [← hpref]; simp)
            have hle_a : ∀ u ∈ a₁ :: rest₁, u ≤ a := by
              intro u hu
              rw [← hpref] at hu
              rcases List.mem_append.mp hu with hu' | hu'
              · have hpw1 := (List.pairwise_append.mp hl).1
                rw [← hpref] at hpw1
                exact ((List.pairwise_append.mp hpw1).2.2 u hu' a List.mem_cons_self).le
              · exact (List.mem_singleton.mp hu').le
            cases l₂ with
            | nil =>
              by_cases hRbetter : (z t - z a) ^ 2 ≤ (z R - z a) ^ 2
              · have hpw' := hrep_pw R (fun u hu => (hlt_l1 u hu).trans hkR) (by simp)
                have hmb : badCount ((a₁ :: rest₁) ++ [R]) ≤ N := by
                  simpa using hbad_lt [R] (fun u hu => by rw [List.mem_singleton.mp hu]; exact hR_mem)
                rcases ih ((a₁ :: rest₁) ++ [R]) hpw' hmb with ⟨l', h1, h2, h3⟩
                refine ⟨l', h1, h2, le_trans ?_ h3⟩
                rw [← hpref, List.append_assoc, List.append_assoc, List.singleton_append, List.singleton_append]
                rw [varSqList_append_cons z pref a [t], varSqList_append_cons z pref a [R]]
                simp only [varSqList, add_zero]
                linarith
              · have hLbetter : (z t - z a) ^ 2 ≤ (z L - z a) ^ 2 := by
                  have hR' : ¬((z a - z t) ^ 2 ≤ (z a - z R) ^ 2) := by
                    intro h; exact hRbetter (by linarith)
                  rcases hbtw with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · rcases sq_sub_le_max_of_between (d := z a) h1 h2 with hL | hR
                    · linarith
                    · exact absurd hR hR'
                  · rcases sq_sub_le_max_of_between (d := z a) h1 h2 with hR | hL
                    · exact absurd hR hR'
                    · linarith
                have ha_lt_L : a < L := by
                  by_contra hale
                  push Not at hale
                  rcases le_total (x k₀.1) (x (k₀.1 + 1)) with hle | hle
                  · have h1 := (hI.mono_seg k₀ a t hale ha_lt_t.le hkR.le).1 hle
                    have h2 := (hI.mono_seg k₀ t R hkL.le hkR.le le_rfl).1 hle
                    nlinarith
                  · have h1 := (hI.mono_seg k₀ a t hale ha_lt_t.le hkR.le).2 hle
                    have h2 := (hI.mono_seg k₀ t R hkL.le hkR.le le_rfl).2 hle
                    nlinarith
                have hpw' := hrep_pw L (fun u hu => (hle_a u hu).trans_lt ha_lt_L) (by simp)
                have hmb : badCount ((a₁ :: rest₁) ++ [L]) ≤ N := by
                  simpa using hbad_lt [L] (fun u hu => by rw [List.mem_singleton.mp hu]; exact hL_mem)
                rcases ih ((a₁ :: rest₁) ++ [L]) hpw' hmb with ⟨l', h1, h2, h3⟩
                refine ⟨l', h1, h2, le_trans ?_ h3⟩
                rw [← hpref, List.append_assoc, List.append_assoc, List.singleton_append, List.singleton_append]
                rw [varSqList_append_cons z pref a [t], varSqList_append_cons z pref a [L]]
                simp only [varSqList, add_zero]
                linarith
            | cons b rest₂ =>
              have ht_lt_b : t < b := hlt_l2 b List.mem_cons_self
              have hge_b : ∀ y ∈ b :: rest₂, b ≤ y := by
                intro y hy
                rcases List.mem_cons.mp hy with rfl | hy'
                · exact le_rfl
                · have hpw2 := (List.pairwise_cons.mp (List.pairwise_append.mp hl).2.1).2
                  exact ((List.pairwise_cons.mp hpw2).1 y hy').le
              -- Interior point: neighbors a and b!
              by_cases hmid : 0 ≤ (z t - z a) * (z b - z t)
              · -- Delete t!
                rcases ih ((a₁ :: rest₁) ++ b :: rest₂) hdel_pw (by simpa using hbad_lt [] (by simp)) with ⟨l', h1, h2, h3⟩
                refine ⟨l', h1, h2, le_trans ?_ h3⟩
                rw [← hpref, List.append_assoc, List.append_assoc, List.singleton_append, List.singleton_append]
                rw [varSqList_append_cons z pref a (t :: b :: rest₂), varSqList_append_cons z pref a (b :: rest₂)]
                simp only [varSqList]
                nlinarith
              · push Not at hmid
                -- Either (z t > z a ∧ z t > z b) or (z t < z a ∧ z t < z b)
                have hextr : (z a < z t ∧ z b < z t) ∨ (z t < z a ∧ z t < z b) := by
                  have hne : z a ≠ z t := fun h => by rw [h, sub_self, zero_mul] at hmid; linarith
                  by_cases h1 : z a < z t
                  · left; exact ⟨h1, by nlinarith⟩
                  · right
                    have hlt : z t < z a := lt_of_le_of_ne (not_lt.mp h1) hne.symm
                    exact ⟨hlt, by nlinarith⟩
                have hdoL : a < L →
                    (z t - z a) ^ 2 + (z b - z t) ^ 2 ≤ (z L - z a) ^ 2 + (z b - z L) ^ 2 →
                    ∃ l' : List ℕ, l'.Pairwise (· < ·) ∧ (∀ u ∈ l', u ∈ Set.range knots) ∧
                      varSqList z ((a₁ :: rest₁) ++ t :: b :: rest₂) ≤ varSqList z l' := by
                  intro haL himp
                  have hpw' := hrep_pw L (fun u hu => (hle_a u hu).trans_lt haL) (fun y hy => (hkL.trans ht_lt_b).trans_le (hge_b y hy))
                  have hmb : badCount ((a₁ :: rest₁) ++ L :: b :: rest₂) ≤ N := by
                    simpa using hbad_lt [L] (fun u hu => by rw [List.mem_singleton.mp hu]; exact hL_mem)
                  rcases ih ((a₁ :: rest₁) ++ L :: b :: rest₂) hpw' hmb with ⟨l', h1, h2, h3⟩
                  refine ⟨l', h1, h2, le_trans ?_ h3⟩
                  rw [← hpref, List.append_assoc, List.append_assoc, List.singleton_append, List.singleton_append]
                  rw [varSqList_append_cons z pref a (t :: b :: rest₂), varSqList_append_cons z pref a (L :: b :: rest₂)]
                  simp only [varSqList]
                  linarith
                have hdoR : R < b →
                    (z t - z a) ^ 2 + (z b - z t) ^ 2 ≤ (z R - z a) ^ 2 + (z b - z R) ^ 2 →
                    ∃ l' : List ℕ, l'.Pairwise (· < ·) ∧ (∀ u ∈ l', u ∈ Set.range knots) ∧
                      varSqList z ((a₁ :: rest₁) ++ t :: b :: rest₂) ≤ varSqList z l' := by
                  intro hRb himp
                  have hpw' := hrep_pw R (fun u hu => (hle_a u hu).trans_lt (ha_lt_t.trans hkR)) (fun y hy => hRb.trans_le (hge_b y hy))
                  have hmb : badCount ((a₁ :: rest₁) ++ R :: b :: rest₂) ≤ N := by
                    simpa using hbad_lt [R] (fun u hu => by rw [List.mem_singleton.mp hu]; exact hR_mem)
                  rcases ih ((a₁ :: rest₁) ++ R :: b :: rest₂) hpw' hmb with ⟨l', h1, h2, h3⟩
                  refine ⟨l', h1, h2, le_trans ?_ h3⟩
                  rw [← hpref, List.append_assoc, List.append_assoc, List.singleton_append, List.singleton_append]
                  rw [varSqList_append_cons z pref a (t :: b :: rest₂), varSqList_append_cons z pref a (R :: b :: rest₂)]
                  simp only [varSqList]
                  linarith
                rcases hextr with ⟨ha_lt, hb_lt⟩ | ⟨ha_gt, hb_gt⟩
                · -- z t > max(z a, z b)
                  rcases hbtw with ⟨hLt, htR⟩ | ⟨hRt, htL⟩
                  · -- z L ≤ z t ≤ z R, so move t to R!
                    have hRb : R < b := by
                      by_contra hble; push Not at hble
                      rcases le_total (x k₀.1) (x (k₀.1 + 1)) with hle | hle
                      · have := (hI.mono_seg k₀ t b hkL.le ht_lt_b.le hble).1 hle; linarith
                      · have h1 := (hI.mono_seg k₀ L t le_rfl hkL.le hkR.le).2 hle
                        have h2 := (hI.mono_seg k₀ t R hkL.le hkR.le le_rfl).2 hle
                        have h3 := (hI.mono_seg k₀ t b hkL.le ht_lt_b.le hble).2 hle
                        have h4 := (hI.mono_seg k₀ b R (hkL.le.trans ht_lt_b.le) hble le_rfl).2 hle
                        linarith
                    exact hdoR hRb (by nlinarith)
                  · -- z R ≤ z t ≤ z L, so move t to L!
                    have haL : a < L := by
                      by_contra hale; push Not at hale
                      rcases le_total (x k₀.1) (x (k₀.1 + 1)) with hle | hle
                      · have h1 := (hI.mono_seg k₀ L t le_rfl hkL.le hkR.le).1 hle
                        have h2 := (hI.mono_seg k₀ t R hkL.le hkR.le le_rfl).1 hle
                        have h3 := (hI.mono_seg k₀ L a le_rfl hale (ha_lt_t.le.trans hkR.le)).1 hle
                        have h4 := (hI.mono_seg k₀ a t hale ha_lt_t.le hkR.le).1 hle
                        linarith
                      · have := (hI.mono_seg k₀ a t hale ha_lt_t.le hkR.le).2 hle; linarith
                    exact hdoL haL (by nlinarith)
                · -- z t < min(z a, z b)
                  rcases hbtw with ⟨hLt, htR⟩ | ⟨hRt, htL⟩
                  · -- z L ≤ z t ≤ z R, so move t to L!
                    have haL : a < L := by
                      by_contra hale; push Not at hale
                      rcases le_total (x k₀.1) (x (k₀.1 + 1)) with hle | hle
                      · have := (hI.mono_seg k₀ a t hale ha_lt_t.le hkR.le).1 hle; linarith
                      · have h1 := (hI.mono_seg k₀ L t le_rfl hkL.le hkR.le).2 hle
                        have h2 := (hI.mono_seg k₀ t R hkL.le hkR.le le_rfl).2 hle
                        have h3 := (hI.mono_seg k₀ L a le_rfl hale (ha_lt_t.le.trans hkR.le)).2 hle
                        have h4 := (hI.mono_seg k₀ a t hale ha_lt_t.le hkR.le).2 hle
                        linarith
                    exact hdoL haL (by nlinarith)
                  · -- z R ≤ z t ≤ z L, so move t to R!
                    have hRb : R < b := by
                      by_contra hble; push Not at hble
                      rcases le_total (x k₀.1) (x (k₀.1 + 1)) with hle | hle
                      · have h1 := (hI.mono_seg k₀ L t le_rfl hkL.le hkR.le).1 hle
                        have h2 := (hI.mono_seg k₀ t R hkL.le hkR.le le_rfl).1 hle
                        have h3 := (hI.mono_seg k₀ t b hkL.le ht_lt_b.le hble).1 hle
                        have h4 := (hI.mono_seg k₀ b R (hkL.le.trans ht_lt_b.le) hble le_rfl).1 hle
                        linarith
                      · have := (hI.mono_seg k₀ t b hkL.le ht_lt_b.le hble).2 hle; linarith
                    exact hdoR hRb (by nlinarith)
  exact fun l hl => hmain (badCount l) l hl le_rfl

lemma varSqList_map (x z : ℕ → ℝ) (g : ℕ → ℕ) (l : List ℕ) (h : ∀ a ∈ l, z (g a) = x a) :
    varSqList z (l.map g) = varSqList x l := by
  induction l with
  | nil => simp [varSqList]
  | cons a rest ih =>
    cases rest with
    | nil => simp [varSqList]
    | cons b rest' =>
      simp only [List.map_cons, varSqList]
      rw [h a List.mem_cons_self, h b (List.mem_cons_of_mem a List.mem_cons_self)]
      congr 1
      exact ih fun u hu => h u (List.mem_cons_of_mem a hu)

lemma MonotoneInterp.norm_eq {m : ℕ} {knots : Fin (m + 1) → ℕ} {x z : James}
    (hI : MonotoneInterp m knots x.toFun z.toFun)
    (hx_supp : ∀ n ≥ m, x.toFun n = 0) :
    ‖z‖ = ‖x‖ := by
  classical
  refine le_antisymm ?_ ?_
  · refine (norm_le_iff_varSqList (norm_nonneg x)).mpr fun l hl => ?_
    rcases hI.varSqList_le l hl with ⟨l', hl', hmem, hle⟩
    let invK (a : ℕ) : ℕ := if h : a ∈ Set.range knots then (Classical.choose h).1 else 0
    have hinv_eq : ∀ a ∈ l', z.toFun a = x.toFun (invK a) := by
      intro a ha
      have h : a ∈ Set.range knots := hmem a ha
      simp only [invK, dif_pos h]
      rw [← hI.at_knots (Classical.choose h), Classical.choose_spec h]
    have hpw_q : (l'.map invK).Pairwise (· < ·) := by
      rw [List.pairwise_map]
      refine hl'.imp_of_mem fun {a b} ha hb hab => ?_
      have h1 : a ∈ Set.range knots := hmem a ha
      have h2 : b ∈ Set.range knots := hmem b hb
      simp only [invK, dif_pos h1, dif_pos h2]
      have hspec1 : knots (Classical.choose h1) = a := Classical.choose_spec h1
      have hspec2 : knots (Classical.choose h2) = b := Classical.choose_spec h2
      have hlt : Classical.choose h1 < Classical.choose h2 :=
        hI.knots_strictMono.lt_iff_lt.mp (by rw [hspec1, hspec2]; exact hab)
      exact hlt
    have hvar_eq : varSqList x.toFun (l'.map invK) = varSqList z.toFun l' := by
      have h' : ∀ a ∈ l', x.toFun (invK a) = z.toFun a := fun a ha => (hinv_eq a ha).symm
      exact varSqList_map z.toFun x.toFun invK l' h'
    calc varSqList z.toFun l ≤ varSqList z.toFun l' := hle
      _ = varSqList x.toFun (l'.map invK) := hvar_eq.symm
      _ ≤ ‖x‖ ^ 2 := varSqList_le_norm_sq x (l'.map invK) hpw_q
  · refine (norm_le_iff_varSqList (norm_nonneg z)).mpr fun l hl => ?_
    -- Clamp any index ≥ m to m (since x is 0 on ≥ m), then push forward via knots!
    have hclamp : ∀ u : List ℕ, u.Pairwise (· < ·) →
        ∃ u' : List ℕ, u'.Pairwise (· < ·) ∧ (∀ a ∈ u', a ≤ m) ∧ varSqList x.toFun u ≤ varSqList x.toFun u' := by
      intro u hu
      -- Take all elements < m, plus m if u had any element ≥ m
      let u_lt := u.filter (fun a => decide (a < m))
      let u_ge := u.filter (fun a => decide (m ≤ a))
      have hsplit : u = u_lt ++ u_ge := by
        induction u with
        | nil => simp [u_lt, u_ge]
        | cons a rest ih =>
          have hpw := List.pairwise_cons.mp hu
          by_cases ha : a < m
          · have h1 : (a :: rest).filter (fun b => decide (b < m)) = a :: rest.filter (fun b => decide (b < m)) := by
              simp [ha]
            have h2 : (a :: rest).filter (fun b => decide (m ≤ b)) = rest.filter (fun b => decide (m ≤ b)) := by
              simp [show ¬(m ≤ a) by omega]
            dsimp only [u_lt, u_ge]
            rw [h1, h2, List.cons_append]
            congr 1
            exact ih hpw.2
          · have hall : ∀ b ∈ rest, m ≤ b := fun b hb => by have := hpw.1 b hb; omega
            have h1 : (a :: rest).filter (fun b => decide (b < m)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro b hb
              rcases List.mem_cons.mp hb with rfl | hb'
              · simp [ha]
              · have := hall b hb'; simp; omega
            have h2 : (a :: rest).filter (fun b => decide (m ≤ b)) = a :: rest := by
              rw [List.filter_eq_self]
              intro b hb
              rcases List.mem_cons.mp hb with rfl | hb'
              · simp; omega
              · simp [hall b hb']
            dsimp only [u_lt, u_ge]
            rw [h1, h2, List.nil_append]
      have hpw_lt : u_lt.Pairwise (· < ·) := hu.sublist (List.filter_sublist)
      cases hge_eq : u_ge with
      | nil =>
        rw [hge_eq, List.append_nil] at hsplit
        refine ⟨u_lt, hpw_lt, fun a ha => ?_, by rw [hsplit]⟩
        have := (List.mem_filter.mp ha).2
        simp only [decide_eq_true_eq] at this; omega
      | cons g rest_g =>
        have hpw_u' : (u_lt ++ [m]).Pairwise (· < ·) := by
          rw [List.pairwise_append]
          refine ⟨hpw_lt, by simp, fun a ha b hb => ?_⟩
          have hb_eq : b = m := List.mem_singleton.mp hb
          have ha_lt := (List.mem_filter.mp ha).2
          simp only [decide_eq_true_eq] at ha_lt; omega
        have hall_ge : ∀ b ∈ g :: rest_g, m ≤ b := by
          intro b hb
          have hb' : b ∈ u_ge := by rw [hge_eq]; exact hb
          have := (List.mem_filter.mp hb').2
          simpa using this
        have hvar_ge : varSqList x.toFun (g :: rest_g) = 0 := by
          have hzero : ∀ l₀ : List ℕ, (∀ b ∈ l₀, x.toFun b = 0) → varSqList x.toFun l₀ = 0 := by
            intro l₀ hl₀
            induction l₀ with
            | nil => simp [varSqList]
            | cons a t ih =>
              cases t with
              | nil => simp [varSqList]
              | cons b t' =>
                simp only [varSqList, hl₀ a List.mem_cons_self, hl₀ b (List.mem_cons_of_mem a List.mem_cons_self),
                  sub_self, zero_pow (by norm_num : 2 ≠ 0), zero_add]
                exact ih fun v hv => hl₀ v (List.mem_cons_of_mem a hv)
          exact hzero _ fun b hb => hx_supp b (hall_ge b hb)
        have hvar_eq : varSqList x.toFun u = varSqList x.toFun (u_lt ++ [m]) := by
          rw [hsplit, hge_eq, varSqList_append_cons, hvar_ge, add_zero]
          cases u_lt with
          | nil => simp [varSqList]
          | cons a₁ rest₁ =>
            rcases list_split_last (a₁ :: rest₁) (List.cons_ne_nil a₁ rest₁) with ⟨pref, a, hpref⟩
            rw [← hpref, List.append_assoc, List.append_assoc, List.singleton_append, List.singleton_append]
            rw [varSqList_append_cons x.toFun pref a [g], varSqList_append_cons x.toFun pref a [m]]
            simp [varSqList, hx_supp g (hall_ge g List.mem_cons_self), hx_supp m le_rfl]
        refine ⟨u_lt ++ [m], hpw_u', fun a ha => ?_, hvar_eq.le⟩
        rcases List.mem_append.mp ha with ha1 | ha2
        · have := (List.mem_filter.mp ha1).2; simp only [decide_eq_true_eq] at this; omega
        · have := List.mem_singleton.mp ha2; omega
    rcases hclamp l hl with ⟨u', hu', hle_m, hvar_le⟩
    let liftK (a : ℕ) : ℕ := if h : a ≤ m then knots ⟨a, Nat.lt_succ_of_le h⟩ else 0
    have hpw_z : (u'.map liftK).Pairwise (· < ·) := by
      rw [List.pairwise_map]
      refine hu'.imp_of_mem fun {a b} ha hb hab => ?_
      have h1 : a ≤ m := hle_m a ha
      have h2 : b ≤ m := hle_m b hb
      simp only [liftK, dif_pos h1, dif_pos h2]
      exact hI.knots_strictMono (show (⟨a, Nat.lt_succ_of_le h1⟩ : Fin (m + 1)) < ⟨b, Nat.lt_succ_of_le h2⟩ from hab)
    have hvar_z : varSqList z.toFun (u'.map liftK) = varSqList x.toFun u' := by
      refine varSqList_map x.toFun z.toFun liftK u' fun a ha => ?_
      have h1 : a ≤ m := hle_m a ha
      simp only [liftK, dif_pos h1]
      exact hI.at_knots ⟨a, Nat.lt_succ_of_le h1⟩
    calc varSqList x.toFun l ≤ varSqList x.toFun u' := hvar_le
      _ = varSqList z.toFun (u'.map liftK) := hvar_z.symm
      _ ≤ ‖z‖ ^ 2 := varSqList_le_norm_sq z (u'.map liftK) hpw_z

/-! #### Corollary 5A: Disjoint convex blocks of (f_k) are isometric to (f_k) (Lemma 2.9) -/

structure ConvexBlocks (m : ℕ) where
  starts : Fin (m + 1) → ℕ
  starts_strictMono : StrictMono starts
  weights : ℕ → ℝ
  weights_nonneg : ∀ j, 0 ≤ weights j
  weights_sum : ∀ k : Fin m, ∑ j ∈ Finset.Ico (starts k.castSucc) (starts k.succ), weights j = 1

noncomputable def ConvexBlocks.block {m : ℕ} (cb : ConvexBlocks m) (k : Fin m) : James :=
  ∑ j ∈ Finset.Ico (cb.starts k.castSucc) (cb.starts k.succ), cb.weights j • James.f j

lemma ConvexBlocks.norm_sum_eq {m : ℕ} (cb : ConvexBlocks m) (b : Fin m → ℝ) :
    ‖∑ k : Fin m, b k • cb.block k‖ = ‖∑ k : Fin m, b k • James.f k.1‖ := by
  set x : James := ∑ k : Fin m, b k • James.f k.1
  set z : James := ∑ k : Fin m, b k • cb.block k
  have hx_val : ∀ n : ℕ, x.toFun n = ∑ k : Fin m, if n ≤ k.1 then b k else 0 := by
    intro n
    simp only [x, James.sum_toFun, James.smul_toFun, James.f]
    refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
  have hx_supp : ∀ n ≥ m, x.toFun n = 0 := by
    intro n hn
    rw [hx_val]
    refine Finset.sum_eq_zero fun k _ => by rw [if_neg (by omega)]
  have hblk_val : ∀ (k : Fin m) (n : ℕ),
      (cb.block k).toFun n = ∑ j ∈ Finset.Ico (cb.starts k.castSucc) (cb.starts k.succ),
        if n ≤ j then cb.weights j else 0 := by
    intro k n
    simp only [ConvexBlocks.block, James.sum_toFun, James.smul_toFun, James.f]
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  have hblk_le : ∀ (k : Fin m) (n : ℕ), n ≤ cb.starts k.castSucc → (cb.block k).toFun n = 1 := by
    intro k n hn
    rw [hblk_val]
    have h1 : ∀ j ∈ Finset.Ico (cb.starts k.castSucc) (cb.starts k.succ),
        (if n ≤ j then cb.weights j else 0) = cb.weights j := by
      intro j hj
      have hj1 := (Finset.mem_Ico.mp hj).1
      rw [if_pos (hn.trans hj1)]
    rw [Finset.sum_congr rfl h1]
    exact cb.weights_sum k
  have hblk_ge : ∀ (k : Fin m) (n : ℕ), cb.starts k.succ ≤ n → (cb.block k).toFun n = 0 := by
    intro k n hn
    rw [hblk_val]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj2 := (Finset.mem_Ico.mp hj).2
    rw [if_neg (by omega)]
  have hz_val : ∀ n : ℕ, z.toFun n = ∑ k : Fin m, b k * (cb.block k).toFun n := by
    intro n; simp [z, James.sum_toFun, James.smul_toFun]
  have hI : MonotoneInterp m cb.starts x.toFun z.toFun := by
    refine ⟨cb.starts_strictMono, ?_, ?_, ?_, ?_⟩
    · intro r
      rw [hz_val, hx_val]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hrk : r.1 ≤ k.1
      · have hle : cb.starts r ≤ cb.starts k.castSucc :=
          cb.starts_strictMono.monotone (show r ≤ k.castSucc from hrk)
        rw [hblk_le k _ hle, if_pos hrk, mul_one]
      · have hge : cb.starts k.succ ≤ cb.starts r :=
          cb.starts_strictMono.monotone (show k.succ ≤ r by change k.1 + 1 ≤ r.1; omega)
        rw [hblk_ge k _ hge, if_neg hrk, mul_zero]
    · intro n hn
      rw [hz_val, hx_val]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hle : n ≤ cb.starts k.castSucc :=
        hn.le.trans (cb.starts_strictMono.monotone (Fin.zero_le _))
      rw [hblk_le k n hle, if_pos (Nat.zero_le _), mul_one]
    · intro n hn
      rw [hz_val, hx_supp m le_rfl]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hge : cb.starts k.succ ≤ n :=
        (cb.starts_strictMono.monotone (Fin.le_last _)).trans hn
      rw [hblk_ge k n hge, mul_zero]
    · intro k₀ u v hu huv hv
      -- On [starts k₀.castSucc, starts k₀.succ], z(n) = x(k₀+1) + b k₀ * θ(n) where θ(n) = (block k₀)(n) is decreasing!
      have hdiff_x : x.toFun k₀.1 - x.toFun (k₀.1 + 1) = b k₀ := by
        rw [hx_val, hx_val, ← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single k₀]
        · simp [show ¬(k₀.1 + 1 ≤ k₀.1) by omega]
        · intro k _ hk
          have hne : k.1 ≠ k₀.1 := fun h => hk (Fin.ext h)
          by_cases h1 : k₀.1 ≤ k.1
          · have h2 : k₀.1 + 1 ≤ k.1 := by omega
            simp [h1, h2]
          · have h2 : ¬(k₀.1 + 1 ≤ k.1) := by omega
            simp [h1, h2]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hdiff_z : z.toFun v - z.toFun u = b k₀ * ((cb.block k₀).toFun v - (cb.block k₀).toFun u) := by
        rw [hz_val, hz_val, ← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single k₀]
        · ring
        · intro k _ hk
          rcases lt_or_gt_of_ne hk with hlt | hgt
          · have hk1 : cb.starts k.succ ≤ u :=
              (cb.starts_strictMono.monotone (show k.succ ≤ k₀.castSucc by change k.1 + 1 ≤ k₀.1; exact hlt)).trans hu
            rw [hblk_ge k v (hk1.trans huv), hblk_ge k u hk1]; ring
          · have hk2 : v ≤ cb.starts k.castSucc :=
              hv.trans (cb.starts_strictMono.monotone (show k₀.succ ≤ k.castSucc by change k₀.1 + 1 ≤ k.1; exact hgt))
            rw [hblk_le k v hk2, hblk_le k u (huv.trans hk2)]; ring
        · intro h; exact absurd (Finset.mem_univ _) h
      have hθ_anti : (cb.block k₀).toFun v ≤ (cb.block k₀).toFun u := by
        rw [hblk_val, hblk_val]
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases h1 : v ≤ j
        · rw [if_pos h1, if_pos (huv.trans h1)]
        · rw [if_neg h1]; split_ifs; exact cb.weights_nonneg j; exact le_rfl
      constructor
      · intro hle; have hb_nonpos : b k₀ ≤ 0 := by linarith
        have : 0 ≤ b k₀ * ((cb.block k₀).toFun v - (cb.block k₀).toFun u) :=
          mul_nonneg_of_nonpos_of_nonpos hb_nonpos (sub_nonpos.mpr hθ_anti)
        linarith
      · intro hge; have hb_nonneg : 0 ≤ b k₀ := by linarith
        have : b k₀ * ((cb.block k₀).toFun v - (cb.block k₀).toFun u) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hb_nonneg (sub_nonpos.mpr hθ_anti)
        linarith
  exact hI.norm_eq hx_supp

/-! #### Corollary 5B: Linear stretch operator T_n on finite-support James vectors -/

noncomputable def stretchFun (n : ℕ) (x : ℕ → ℝ) (j : ℕ) : ℝ :=
  if n = 0 then x j
  else
    let q := j / n
    let r := j % n
    (((n - r : ℕ) : ℝ) / (n : ℝ)) * x q + ((r : ℝ) / (n : ℝ)) * x (q + 1)

lemma stretchFun_mul {n : ℕ} (hn : 0 < n) (x : ℕ → ℝ) (k : ℕ) :
    stretchFun n x (k * n) = x k := by
  have hne : n ≠ 0 := hn.ne'
  simp only [stretchFun, if_neg hne, Nat.mul_div_cancel k hn, Nat.mul_mod_left, Nat.sub_zero,
    Nat.cast_zero, zero_div, zero_mul, add_zero]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne
  rw [div_self hnR, one_mul]

lemma stretchFun_step {n : ℕ} (hn : 0 < n) (x : ℕ → ℝ) (k r : ℕ) (hr : r < n) :
    stretchFun n x (k * n + r + 1) - stretchFun n x (k * n + r) = (x (k + 1) - x k) / (n : ℝ) := by
  have hne : n ≠ 0 := hn.ne'
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne
  have hq1 : (k * n + r) / n = k := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hr, zero_add]
  have hr1 : (k * n + r) % n = r := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  have hv1 : stretchFun n x (k * n + r) =
      (((n - r : ℕ) : ℝ) / (n : ℝ)) * x k + ((r : ℝ) / (n : ℝ)) * x (k + 1) := by
    simp only [stretchFun, if_neg hne, hq1, hr1]
  by_cases hlast : r + 1 < n
  · have hq2 : (k * n + r + 1) / n = k := by
      rw [Nat.add_assoc, Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hlast, zero_add]
    have hr2 : (k * n + r + 1) % n = r + 1 := by
      rw [Nat.add_assoc, Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlast]
    have hv2 : stretchFun n x (k * n + r + 1) =
        (((n - (r + 1) : ℕ) : ℝ) / (n : ℝ)) * x k + (((r + 1 : ℕ) : ℝ) / (n : ℝ)) * x (k + 1) := by
      simp only [stretchFun, if_neg hne, hq2, hr2]
    rw [hv2, hv1]
    have hsub1 : ((n - r : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := Nat.cast_sub hr.le
    have hsub2 : ((n - (r + 1) : ℕ) : ℝ) = (n : ℝ) - ((r : ℝ) + 1) := by
      rw [Nat.cast_sub hlast.le]; push_cast; ring
    rw [hsub1, hsub2]; push_cast; field_simp; ring
  · have heq : r + 1 = n := by omega
    have hkn : k * n + r + 1 = (k + 1) * n := by rw [Nat.add_assoc, heq]; ring
    rw [hkn, stretchFun_mul hn, hv1]
    have hsub1 : ((n - r : ℕ) : ℝ) = 1 := by
      have : n - r = 1 := by omega
      simp [this]
    have hrR : (r : ℝ) = (n : ℝ) - 1 := by
      have : (r : ℝ) + 1 = (n : ℝ) := by exact_mod_cast heq
      linarith
    rw [hsub1, hrR]; field_simp; ring

lemma stretchFun_monotone_interp {m n : ℕ} (hn : 0 < n) (x : ℕ → ℝ) (hx_supp : ∀ j ≥ m, x j = 0) :
    MonotoneInterp m (fun k : Fin (m + 1) => k.1 * n) x (stretchFun n x) := by
  refine ⟨fun i j hij => Nat.mul_lt_mul_of_pos_right hij hn, ?_, ?_, ?_, ?_⟩
  · intro k; exact stretchFun_mul hn x k.1
  · intro j hj; simp at hj
  · intro j hj
    have hge : m * n ≤ j := by simpa using hj
    have hq : m ≤ j / n := (Nat.le_div_iff_mul_le hn).mpr hge
    simp only [stretchFun, if_neg hn.ne', hx_supp (j / n) hq, hx_supp (j / n + 1) (by omega),
      hx_supp m le_rfl, mul_zero, add_zero]
  · intro k a b ha hab hb
    -- On [k*n, (k+1)*n], step difference is constant = (x(k+1) - x k) / n
    have hval : ∀ j, k.1 * n ≤ j → j ≤ (k.1 + 1) * n →
        stretchFun n x j = x k.1 + (((j - k.1 * n : ℕ) : ℝ) / (n : ℝ)) * (x (k.1 + 1) - x k.1) := by
      intro j hj1 hj2
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hj1
      have hrle : r ≤ n := by
        have : k.1 * n + r ≤ k.1 * n + n := by simpa [Nat.add_mul] using hj2
        omega
      have hsub : k.1 * n + r - k.1 * n = r := Nat.add_sub_cancel_left _ _
      rw [hsub]
      clear hj1 hj2 hsub
      induction r with
      | zero => simp [stretchFun_mul hn]
      | succ r ih =>
        have hrlt : r < n := by omega
        have hstep := stretchFun_step hn x k.1 r hrlt
        have hprev := ih (by omega)
        have h1 : stretchFun n x (k.1 * n + (r + 1)) = stretchFun n x (k.1 * n + r) + (x (k.1 + 1) - x k.1) / (n : ℝ) := by
          have : k.1 * n + (r + 1) = k.1 * n + r + 1 := by omega
          rw [this]; linarith
        rw [h1, hprev]
        push_cast
        have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        field_simp; ring
    have ha_eq := hval a ha (hab.trans hb)
    have hb_eq := hval b (ha.trans hab) hb
    have hdiff_nat : ((a - k.1 * n : ℕ) : ℝ) ≤ ((b - k.1 * n : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le_sub_right hab (k.1 * n)
    have hdiff_div : 0 ≤ (((b - k.1 * n : ℕ) : ℝ) - ((a - k.1 * n : ℕ) : ℝ)) / (n : ℝ) :=
      div_nonneg (sub_nonneg.mpr hdiff_nat) (Nat.cast_nonneg n)
    have hdiff : stretchFun n x b - stretchFun n x a =
        ((((b - k.1 * n : ℕ) : ℝ) - ((a - k.1 * n : ℕ) : ℝ)) / (n : ℝ)) * (x (k.1 + 1) - x k.1) := by
      rw [hb_eq, ha_eq]; ring
    constructor
    · intro hle
      have := mul_nonneg hdiff_div (sub_nonneg.mpr hle)
      linarith
    · intro hge
      have := mul_nonpos_of_nonneg_of_nonpos hdiff_div (sub_nonpos.mpr hge)
      linarith

noncomputable def stretch {m n : ℕ} (hn : 0 < n) (x : James) (hx_supp : ∀ j ≥ m, x.toFun j = 0) : James where
  toFun := stretchFun n x.toFun
  tendsto_zero := tendsto_atTop_of_eventually_const (i₀ := m * n) fun j hj => by
    have hq : m ≤ j / n := (Nat.le_div_iff_mul_le hn).mpr hj
    simp only [stretchFun, if_neg hn.ne', hx_supp (j / n) hq, hx_supp (j / n + 1) (by omega),
      mul_zero, add_zero]
  bdd_var := by
    refine ⟨‖x‖ ^ 2, ?_⟩
    rintro _ ⟨⟨k, ⟨p, hp⟩⟩, rfl⟩
    unfold varSqChain
    rw [← varSqList_ofFn]
    have hpw : (List.ofFn p).Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.getElem_ofFn]
      exact hp (show (⟨i, by simpa using hi⟩ : Fin (k + 1)) < ⟨j, by simpa using hj⟩ from hij)
    have hI := stretchFun_monotone_interp (m := m) hn x.toFun hx_supp
    rcases hI.varSqList_le (List.ofFn p) hpw with ⟨l', hl', hmem, hle⟩
    classical
    let invK (a : ℕ) : ℕ := if h : a ∈ Set.range (fun k : Fin (m + 1) => k.1 * n) then (Classical.choose h).1 else 0
    have hinv_eq : ∀ a ∈ l', x.toFun (invK a) = stretchFun n x.toFun a := by
      intro a ha
      have h : a ∈ Set.range (fun k : Fin (m + 1) => k.1 * n) := hmem a ha
      simp only [invK, dif_pos h]
      have hspec : (Classical.choose h).1 * n = a := Classical.choose_spec h
      exact (stretchFun_mul hn x.toFun (Classical.choose h).1).symm.trans
        (congrArg (stretchFun n x.toFun) hspec)
    have hpw_q : (l'.map invK).Pairwise (· < ·) := by
      rw [List.pairwise_map]
      refine hl'.imp_of_mem fun {a b} ha hb hab => ?_
      have h1 : a ∈ Set.range (fun k : Fin (m + 1) => k.1 * n) := hmem a ha
      have h2 : b ∈ Set.range (fun k : Fin (m + 1) => k.1 * n) := hmem b hb
      simp only [invK, dif_pos h1, dif_pos h2]
      have hspec1 : (Classical.choose h1).1 * n = a := Classical.choose_spec h1
      have hspec2 : (Classical.choose h2).1 * n = b := Classical.choose_spec h2
      exact (Nat.mul_lt_mul_right hn).mp (by rw [hspec1, hspec2]; exact hab)
    calc varSqList (stretchFun n x.toFun) (List.ofFn p)
        ≤ varSqList (stretchFun n x.toFun) l' := hle
      _ = varSqList x.toFun (l'.map invK) := (varSqList_map (stretchFun n x.toFun) x.toFun invK l' hinv_eq).symm
      _ ≤ ‖x‖ ^ 2 := varSqList_le_norm_sq x (l'.map invK) hpw_q

lemma norm_stretch {m n : ℕ} (hn : 0 < n) (x : James) (hx_supp : ∀ j ≥ m, x.toFun j = 0) :
    ‖stretch hn x hx_supp‖ = ‖x‖ :=
  (stretchFun_monotone_interp (m := m) hn x.toFun hx_supp).norm_eq hx_supp

/-! ### Module 6: Giesy-James Theorem (p = 2) -/

lemma varSqList_range' (x : ℕ → ℝ) (a len : ℕ) :
    varSqList x (List.range' a (len + 1)) = ∑ r ∈ Finset.range len, (x (a + r + 1) - x (a + r)) ^ 2 := by
  induction len generalizing a with
  | zero => simp [varSqList]
  | succ len ih =>
    rw [List.range'_succ, List.range'_succ]
    simp only [varSqList]
    have h1 := ih (a + 1)
    rw [List.range'_succ] at h1
    rw [h1, Finset.sum_range_succ']
    simp only [Nat.add_zero]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    have e1 : a + 1 + r + 1 = a + (r + 1) + 1 := by omega
    have e2 : a + 1 + r = a + (r + 1) := by omega
    rw [e1, e2]

lemma varSqList_range (x : ℕ → ℝ) (N : ℕ) :
    varSqList x (List.range (N + 1)) = ∑ r ∈ Finset.range N, (x (r + 1) - x r) ^ 2 := by
  rw [List.range_eq_range', varSqList_range']
  simp

noncomputable def spikyFun (k : ℕ) (j : ℕ) : ℝ :=
  if j < 2 * k ∧ j % 2 = 1 then 1 / Real.sqrt (2 * k : ℝ) else 0

lemma spikyFun_supp (k j : ℕ) (hj : 2 * k ≤ j) : spikyFun k j = 0 := by
  simp [spikyFun, show ¬(j < 2 * k) by omega]

lemma spikyFun_pair_sq {k : ℕ} (hk : 0 < k) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ 2 * k) :
    (spikyFun k b - spikyFun k a) ^ 2 = if (b - a) % 2 = 1 then 1 / (2 * k : ℝ) else 0 := by
  have h2k : (0 : ℝ) < (2 * k : ℝ) := by positivity
  have hsq : (1 / Real.sqrt (2 * k : ℝ)) ^ 2 = 1 / (2 * k : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt h2k.le]
  have hneg_sq : (0 - 1 / Real.sqrt (2 * k : ℝ)) ^ 2 = 1 / (2 * k : ℝ) := by
    rw [zero_sub, neg_sq, hsq]
  have hpos_sq : (1 / Real.sqrt (2 * k : ℝ) - 0) ^ 2 = 1 / (2 * k : ℝ) := by
    rw [sub_zero, hsq]
  dsimp only [spikyFun]
  by_cases ha : a < 2 * k ∧ a % 2 = 1 <;> by_cases hb' : b < 2 * k ∧ b % 2 = 1
  · rw [if_pos ha, if_pos hb', if_neg (by omega), sub_self, zero_pow (by norm_num)]
  · have hodd : (b - a) % 2 = 1 := by
      by_cases hblt : b < 2 * k
      · have : ¬(b % 2 = 1) := fun h => hb' ⟨hblt, h⟩
        omega
      · have hbeq : b = 2 * k := by omega
        omega
    rw [if_pos ha, if_neg hb', if_pos hodd, hneg_sq]
  · have hodd : (b - a) % 2 = 1 := by
      have halt : a < 2 * k := by omega
      have : ¬(a % 2 = 1) := fun h => ha ⟨halt, h⟩
      omega
    rw [if_neg ha, if_pos hb', if_pos hodd, hpos_sq]
  · have heven : ¬((b - a) % 2 = 1) := by
      by_cases hblt : b < 2 * k
      · have halt : a < 2 * k := by omega
        have : ¬(a % 2 = 1) := fun h => ha ⟨halt, h⟩
        have : ¬(b % 2 = 1) := fun h => hb' ⟨hblt, h⟩
        omega
      · have hbeq : b = 2 * k := by omega
        by_cases halt : a < 2 * k
        · have : ¬(a % 2 = 1) := fun h => ha ⟨halt, h⟩
          omega
        · omega
    rw [if_neg ha, if_neg hb', if_neg heven, sub_self, zero_pow (by norm_num)]

lemma spikyFun_varSq_range {k : ℕ} (hk : 0 < k) :
    varSqList (spikyFun k) (List.range (2 * k + 1)) = 1 := by
  rw [varSqList_range]
  have hterm : ∀ r ∈ Finset.range (2 * k), (spikyFun k (r + 1) - spikyFun k r) ^ 2 = 1 / (2 * k : ℝ) := by
    intro r hr
    have hlt := Finset.mem_range.mp hr
    rw [spikyFun_pair_sq hk (by omega) (by omega)]
    simp
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  have hne : (2 * k : ℝ) ≠ 0 := by positivity
  field_simp

lemma varSqList_spiky_insert {k : ℕ} (hk : 0 < k) (c : ℕ) :
    ∀ l : List ℕ, l.Pairwise (· < ·) → (∀ a ∈ l, a ≤ 2 * k) → c ≤ 2 * k →
      varSqList (spikyFun k) l ≤ varSqList (spikyFun k) (List.orderedInsert (· ≤ ·) c l) := by
  intro l hl hle hc
  induction l with
  | nil => simp [varSqList]
  | cons a t ih =>
    by_cases hca : c ≤ a
    · simp only [List.orderedInsert, hca, ↓reduceIte, varSqList]
      linarith [sq_nonneg (spikyFun k a - spikyFun k c)]
    · simp only [List.orderedInsert, hca, ↓reduceIte]
      cases t with
      | nil =>
        simp only [List.orderedInsert, varSqList]
        linarith [sq_nonneg (spikyFun k c - spikyFun k a)]
      | cons b rest =>
        have hab : a < b := (List.pairwise_cons.mp hl).1 b List.mem_cons_self
        have ha_le : a ≤ 2 * k := hle a List.mem_cons_self
        have hb_le : b ≤ 2 * k := hle b (List.mem_cons_of_mem a List.mem_cons_self)
        by_cases hcb : c ≤ b
        · simp only [List.orderedInsert, hcb, ↓reduceIte, varSqList]
          have htri : (spikyFun k b - spikyFun k a) ^ 2 ≤
              (spikyFun k c - spikyFun k a) ^ 2 + (spikyFun k b - spikyFun k c) ^ 2 := by
            rw [spikyFun_pair_sq hk hab.le hb_le, spikyFun_pair_sq hk (by omega) hc,
              spikyFun_pair_sq hk hcb hb_le]
            have hnn : (0 : ℝ) ≤ 1 / (2 * k : ℝ) := by positivity
            by_cases h1 : (b - a) % 2 = 1
            · rw [if_pos h1]
              by_cases h2 : (c - a) % 2 = 1
              · rw [if_pos h2]; split_ifs <;> linarith
              · have h3 : (b - c) % 2 = 1 := by omega
                rw [if_neg h2, if_pos h3]; linarith
            · rw [if_neg h1]; split_ifs <;> linarith
          linarith
        · simp only [List.orderedInsert, hcb, ↓reduceIte, varSqList]
          have hih := ih (List.pairwise_cons.mp hl).2 (fun u hu => hle u (List.mem_cons_of_mem a hu))
          simp only [List.orderedInsert, hcb, ↓reduceIte] at hih
          linarith

lemma spikyFun_varSqFinset_mono {k : ℕ} (hk : 0 < k) {A B : Finset ℕ}
    (hAB : A ⊆ B) (hB : ∀ a ∈ B, a ≤ 2 * k) :
    varSqFinset (spikyFun k) A ≤ varSqFinset (spikyFun k) B := by
  classical
  have hdiff : ∀ d : Finset ℕ, Disjoint A d → (∀ a ∈ d, a ≤ 2 * k) →
      varSqFinset (spikyFun k) A ≤ varSqFinset (spikyFun k) (A ∪ d) := by
    intro d
    induction d using Finset.induction_on with
    | empty => intro _ _; simp
    | insert c s hc ih =>
      intro hdisj hle
      have hdisj' : Disjoint A s := hdisj.mono_right (Finset.subset_insert c s)
      have hle' : ∀ a ∈ s, a ≤ 2 * k := fun a ha => hle a (Finset.mem_insert_of_mem ha)
      have h1 := ih hdisj' hle'
      have hcnot : c ∉ A ∪ s := by
        rw [Finset.mem_union]; push Not
        exact ⟨Finset.disjoint_right.mp hdisj (Finset.mem_insert_self c s), hc⟩
      have hEq : A ∪ insert c s = insert c (A ∪ s) := by ext u; simp
      rw [hEq]
      have hsort : ((insert c (A ∪ s)).sort (· ≤ ·)) =
          List.orderedInsert (· ≤ ·) c ((A ∪ s).sort (· ≤ ·)) := by
        have hperm : ((insert c (A ∪ s)).sort (· ≤ ·)).Perm (List.orderedInsert (· ≤ ·) c ((A ∪ s).sort (· ≤ ·))) := by
          have h1' : ((insert c (A ∪ s)).sort (· ≤ ·)).Perm (c :: (A ∪ s).sort (· ≤ ·)) := by
            refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) ?_).mpr fun u => ?_
            · exact List.nodup_cons.mpr ⟨by simp [hcnot], Finset.sort_nodup _ _⟩
            · simp
          exact h1'.trans (List.perm_orderedInsert (· ≤ ·) c _).symm
        exact hperm.eq_of_pairwise (fun _ _ _ _ x y => le_antisymm x y)
          (Finset.pairwise_sort _ _)
          (List.Pairwise.orderedInsert c _ (Finset.pairwise_sort _ _))
      have hle_As : ∀ a ∈ (A ∪ s).sort (· ≤ ·), a ≤ 2 * k := by
        intro a ha
        rcases Finset.mem_union.mp ((Finset.mem_sort _).mp ha) with haA | has
        · exact hB a (hAB haA)
        · exact hle' a has
      refine h1.trans ?_
      unfold varSqFinset
      rw [hsort]
      exact varSqList_spiky_insert hk c _ (sort_pairwise_lt _) hle_As (hle c (Finset.mem_insert_self c s))
  have hEq : B = A ∪ (B \ A) := (Finset.union_sdiff_of_subset hAB).symm
  rw [hEq]
  exact hdiff (B \ A) Finset.disjoint_sdiff fun a ha => hB a (Finset.mem_sdiff.mp ha).1

noncomputable def spiky {k : ℕ} (hk : 0 < k) : James where
  toFun := spikyFun k
  tendsto_zero := tendsto_atTop_of_eventually_const (i₀ := 2 * k) fun j hj => spikyFun_supp k j hj
  bdd_var := by
    refine ⟨1, ?_⟩
    rintro _ ⟨⟨r, ⟨p, hp⟩⟩, rfl⟩
    unfold varSqChain
    rw [← varSqList_ofFn]
    have hpw : (List.ofFn p).Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.getElem_ofFn]
      exact hp (show (⟨i, by simpa using hi⟩ : Fin (r + 1)) < ⟨j, by simpa using hj⟩ from hij)
    -- Clamp indices ≥ 2*k to 2*k, then apply spikyFun_varSqFinset_mono!
    have hclamp : varSqList (spikyFun k) (List.ofFn p) ≤ varSqFinset (spikyFun k) (Finset.range (2 * k + 1)) := by
      have hlt : ∃ s : Finset ℕ, (∀ a ∈ s, a ≤ 2 * k) ∧ varSqList (spikyFun k) (List.ofFn p) ≤ varSqFinset (spikyFun k) s := by
        -- Keep elements < 2*k, plus 2*k if any ≥ 2*k
        let u := List.ofFn p
        let u_lt := u.filter (fun a => decide (a < 2 * k))
        let u_ge := u.filter (fun a => decide (2 * k ≤ a))
        have hpw_lt : u_lt.Pairwise (· < ·) := hpw.sublist List.filter_sublist
        have hsplit : u = u_lt ++ u_ge := by
          have hgen : ∀ (w : List ℕ), w.Pairwise (· < ·) →
              w = w.filter (fun a => decide (a < 2 * k)) ++ w.filter (fun a => decide (2 * k ≤ a)) := by
            intro w
            induction w with
            | nil => intro _; simp
            | cons a rest ih =>
              intro hw
              have hpw' := List.pairwise_cons.mp hw
              by_cases ha : a < 2 * k
              · rw [List.filter_cons_of_pos (by simp [ha]), List.filter_cons_of_neg (by simp; omega), List.cons_append]
                congr 1; exact ih hpw'.2
              · have hall : ∀ b ∈ rest, 2 * k ≤ b := fun b hb => by have := hpw'.1 b hb; omega
                rw [List.filter_eq_nil_iff.mpr (fun b hb => by
                      rcases List.mem_cons.mp hb with rfl | hb'
                      · simp [ha]
                      · have := hall b hb'; simp; omega),
                    List.filter_eq_self.mpr (fun b hb => by
                      rcases List.mem_cons.mp hb with rfl | hb'
                      · simp; omega
                      · simp [hall b hb']),
                    List.nil_append]
          exact hgen u hpw
        cases hge : u_ge with
        | nil =>
          refine ⟨u_lt.toFinset, fun a ha => ?_, ?_⟩
          · have := (List.mem_filter.mp (List.mem_toFinset.mp ha)).2; simp only [decide_eq_true_eq] at this; omega
          · rw [← varSqList_eq_varSqFinset _ _ hpw_lt]
            change varSqList (spikyFun k) u ≤ _
            rw [hsplit, hge, List.append_nil]
        | cons g rest_g =>
          have hall_ge : ∀ b ∈ g :: rest_g, 2 * k ≤ b := by
            intro b hb; have hb' : b ∈ u_ge := by rw [hge]; exact hb
            have := (List.mem_filter.mp hb').2; simpa using this
          have hpw' : (u_lt ++ [2 * k]).Pairwise (· < ·) := by
            rw [List.pairwise_append]
            refine ⟨hpw_lt, by simp, fun a ha b hb => ?_⟩
            have := (List.mem_filter.mp ha).2; simp only [decide_eq_true_eq] at this
            have := List.mem_singleton.mp hb; omega
          have hvar_ge : varSqList (spikyFun k) (g :: rest_g) = 0 := by
            have hz : ∀ l₀ : List ℕ, (∀ b ∈ l₀, spikyFun k b = 0) → varSqList (spikyFun k) l₀ = 0 := by
              intro l₀ hl₀; induction l₀ with
              | nil => simp [varSqList]
              | cons a t ih =>
                cases t with
                | nil => simp [varSqList]
                | cons b t' =>
                  simp only [varSqList, hl₀ a List.mem_cons_self, hl₀ b (List.mem_cons_of_mem a List.mem_cons_self),
                    sub_self, zero_pow (by norm_num : 2 ≠ 0), zero_add]
                  exact ih fun v hv => hl₀ v (List.mem_cons_of_mem a hv)
            exact hz _ fun b hb => spikyFun_supp k b (hall_ge b hb)
          have hEq : varSqList (spikyFun k) u = varSqList (spikyFun k) (u_lt ++ [2 * k]) := by
            rw [hsplit, hge, varSqList_append_cons, hvar_ge, add_zero]
            cases u_lt with
            | nil => simp [varSqList]
            | cons a₁ rest₁ =>
              rcases list_split_last (a₁ :: rest₁) (List.cons_ne_nil a₁ rest₁) with ⟨pref, a, hpref⟩
              rw [← hpref, List.append_assoc, List.append_assoc, List.singleton_append, List.singleton_append]
              rw [varSqList_append_cons (spikyFun k) pref a [g], varSqList_append_cons (spikyFun k) pref a [2 * k]]
              simp [varSqList, spikyFun_supp k g (hall_ge g List.mem_cons_self), spikyFun_supp k (2 * k) le_rfl]
          refine ⟨(u_lt ++ [2 * k]).toFinset, fun a ha => ?_, ?_⟩
          · rcases List.mem_append.mp (List.mem_toFinset.mp ha) with ha1 | ha2
            · have := (List.mem_filter.mp ha1).2; simp only [decide_eq_true_eq] at this; omega
            · have := List.mem_singleton.mp ha2; omega
          · rw [← varSqList_eq_varSqFinset _ _ hpw']
            change varSqList (spikyFun k) u ≤ _
            rw [hEq]
      rcases hlt with ⟨s, hs, hle⟩
      refine hle.trans (spikyFun_varSqFinset_mono hk ?_ fun a ha => Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
      intro a ha; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hs a ha))
    have hrange_eq : varSqFinset (spikyFun k) (Finset.range (2 * k + 1)) = 1 := by
      have hpw_r : (List.range (2 * k + 1)).Pairwise (· < ·) := List.pairwise_lt_range
      have htf : (List.range (2 * k + 1)).toFinset = Finset.range (2 * k + 1) := by ext a; simp
      rw [← htf, ← varSqList_eq_varSqFinset _ _ hpw_r]
      exact spikyFun_varSq_range hk
    linarith

lemma norm_spiky_ge_one {k : ℕ} (hk : 0 < k) : 1 ≤ ‖spiky hk‖ := by
  have h1 : (1 : ℝ) = varSqList (spiky hk).toFun (List.range (2 * k + 1)) :=
    (spikyFun_varSq_range hk).symm
  have h2 : varSqList (spiky hk).toFun (List.range (2 * k + 1)) ≤ ‖spiky hk‖ ^ 2 :=
    varSqList_le_norm_sq (spiky hk) (List.range (2 * k + 1)) List.pairwise_lt_range
  nlinarith [norm_nonneg (spiky hk)]

/-! #### Lemma 2.7 (p = 2) and disjoint-shortcut telescoping (Lemma 2.8) -/

lemma lemma_2_7_p2 (y : ℕ → ℝ) {c b₁ b₂ c' : ℕ} (mid : List ℕ) (hmid : mid ≠ [])
    (hord : (y c ≤ y b₁ ∧ y b₁ ≤ y (mid.head hmid) ∧ y (mid.head hmid) ≤ y b₂ ∧
              y b₁ ≤ y (mid.getLast hmid) ∧ y (mid.getLast hmid) ≤ y b₂ ∧ y b₂ ≤ y c') ∨
            (y c' ≤ y b₂ ∧ y b₂ ≤ y (mid.head hmid) ∧ y (mid.head hmid) ≤ y b₁ ∧
              y b₂ ≤ y (mid.getLast hmid) ∧ y (mid.getLast hmid) ≤ y b₁ ∧ y b₁ ≤ y c)) :
    (y b₂ - y b₁) ^ 2 - varSqList y (b₁ :: mid ++ [b₂]) ≤
      (y c' - y c) ^ 2 - varSqList y (c :: mid ++ [c']) := by
  rcases list_split_last mid hmid with ⟨pref, d_last, hpref⟩
  have hlast_eq : mid.getLast hmid = d_last := by
    have h1 := List.getLast_append_singleton (a := d_last) pref
    have h2 : (pref ++ [d_last]).getLast (List.append_ne_nil_of_right_ne_nil pref (List.cons_ne_nil _ _)) =
        mid.getLast hmid := by congr 1
    exact h2.symm.trans h1
  cases mid with
  | nil => exact absurd rfl hmid
  | cons d₁ rest =>
    have hhead_eq : (d₁ :: rest).head hmid = d₁ := rfl
    have hsplit_b : varSqList y (b₁ :: (d₁ :: rest) ++ [b₂]) =
        (y d₁ - y b₁) ^ 2 + varSqList y (d₁ :: rest) + (y b₂ - y d_last) ^ 2 := by
      have h1 : varSqList y (b₁ :: (d₁ :: rest) ++ [b₂]) =
          (y d₁ - y b₁) ^ 2 + varSqList y ((d₁ :: rest) ++ [b₂]) := rfl
      rw [h1, ← hpref, List.append_assoc, List.singleton_append, varSqList_append_cons y pref d_last [b₂]]
      simp only [varSqList, add_zero]
      ring
    have hsplit_c : varSqList y (c :: (d₁ :: rest) ++ [c']) =
        (y d₁ - y c) ^ 2 + varSqList y (d₁ :: rest) + (y c' - y d_last) ^ 2 := by
      have h1 : varSqList y (c :: (d₁ :: rest) ++ [c']) =
          (y d₁ - y c) ^ 2 + varSqList y ((d₁ :: rest) ++ [c']) := rfl
      rw [h1, ← hpref, List.append_assoc, List.singleton_append, varSqList_append_cons y pref d_last [c']]
      simp only [varSqList, add_zero]
      ring
    rw [hsplit_b, hsplit_c]
    rw [hhead_eq, hlast_eq] at hord
    rcases hord with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
    · have hid : ((y c' - y c) ^ 2 - ((y d₁ - y c) ^ 2 + varSqList y (d₁ :: rest) + (y c' - y d_last) ^ 2)) -
          ((y b₂ - y b₁) ^ 2 - ((y d₁ - y b₁) ^ 2 + varSqList y (d₁ :: rest) + (y b₂ - y d_last) ^ 2)) =
          2 * (y b₁ - y c) * (y c' - y d₁) + 2 * (y c' - y b₂) * (y d_last - y b₁) := by ring
      have hpos : 0 ≤ 2 * (y b₁ - y c) * (y c' - y d₁) + 2 * (y c' - y b₂) * (y d_last - y b₁) := by nlinarith
      linarith
    · have hid : ((y c' - y c) ^ 2 - ((y d₁ - y c) ^ 2 + varSqList y (d₁ :: rest) + (y c' - y d_last) ^ 2)) -
          ((y b₂ - y b₁) ^ 2 - ((y d₁ - y b₁) ^ 2 + varSqList y (d₁ :: rest) + (y b₂ - y d_last) ^ 2)) =
          2 * (y b₁ - y c) * (y c' - y d₁) + 2 * (y c' - y b₂) * (y d_last - y b₁) := by ring
      have hpos : 0 ≤ 2 * (y b₁ - y c) * (y c' - y d₁) + 2 * (y c' - y b₂) * (y d_last - y b₁) := by nlinarith
      linarith

lemma varSqList_shortcut_single (y : ℕ → ℝ) (N : List ℕ) (hN : N.Pairwise (· < ·))
    {c c' : ℕ} (hc : c ∈ N) (hc' : c' ∈ N) (hlt : c < c') :
    let N' := N.filter (fun d => decide (d ≤ c ∨ c' ≤ d))
    let seg := N.filter (fun d => decide (c ≤ d ∧ d ≤ c'))
    N'.Pairwise (· < ·) ∧
    (∀ d ∈ N', d ∈ N) ∧
    (∀ d ∈ N, c' ≤ d → d ∈ N') ∧
    varSqList y N' - varSqList y N = (y c' - y c) ^ 2 - varSqList y seg := by
  intro N' seg
  -- Split N at c and c': N = L₁ ++ c :: M ++ c' :: L₂
  rcases List.append_of_mem hc with ⟨L₁, R₁, hN1⟩
  have hpw1 : (L₁ ++ c :: R₁).Pairwise (· < ·) := hN1 ▸ hN
  have hlt1 : ∀ a ∈ L₁, a < c := fun a ha => (List.pairwise_append.mp hpw1).2.2 a ha c List.mem_cons_self
  have hc'_R1 : c' ∈ R₁ := by
    have hmem : c' ∈ L₁ ++ c :: R₁ := hN1 ▸ hc'
    rcases List.mem_append.mp hmem with hL | hR
    · exfalso; have := hlt1 c' hL; omega
    · rcases List.mem_cons.mp hR with rfl | hR'
      · omega
      · exact hR'
  rcases List.append_of_mem hc'_R1 with ⟨M, L₂, hR1⟩
  have hN_full : N = L₁ ++ c :: M ++ c' :: L₂ := by
    rw [hN1, hR1]; simp [List.append_assoc]
  have hpw_full : (L₁ ++ c :: M ++ c' :: L₂).Pairwise (· < ·) := hN_full ▸ hN
  have hM_gt : ∀ d ∈ M, c < d := fun d hd => by
    have h1 := (List.pairwise_append.mp hpw1).2.1
    rw [hR1] at h1
    exact (List.pairwise_cons.mp h1).1 d (List.mem_append_left _ hd)
  have hM_lt : ∀ d ∈ M, d < c' := fun d hd => by
    have h1 := (List.pairwise_cons.mp (List.pairwise_append.mp hpw1).2.1).2
    rw [hR1] at h1
    exact (List.pairwise_append.mp h1).2.2 d hd c' List.mem_cons_self
  have hL2_gt : ∀ d ∈ L₂, c' < d := fun d hd => by
    have h1 := (List.pairwise_cons.mp (List.pairwise_append.mp hpw1).2.1).2
    rw [hR1] at h1
    exact (List.pairwise_cons.mp (List.pairwise_append.mp h1).2.1).1 d hd
  have hN'_eq : N' = L₁ ++ c :: c' :: L₂ := by
    dsimp only [N']
    rw [hN_full, List.filter_append, List.filter_append, List.filter_cons, List.filter_cons]
    have hL1f : L₁.filter (fun d => decide (d ≤ c ∨ c' ≤ d)) = L₁ :=
      List.filter_eq_self.mpr fun a ha => by simp [(hlt1 a ha).le]
    have hMf : M.filter (fun d => decide (d ≤ c ∨ c' ≤ d)) = [] :=
      List.filter_eq_nil_iff.mpr fun a ha => by have := hM_gt a ha; have := hM_lt a ha; simp; omega
    have hL2f : L₂.filter (fun d => decide (d ≤ c ∨ c' ≤ d)) = L₂ :=
      List.filter_eq_self.mpr fun a ha => by simp [(hL2_gt a ha).le]
    rw [hL1f, hMf, hL2f]
    simp
  have hseg_eq : seg = c :: M ++ [c'] := by
    dsimp only [seg]
    rw [hN_full, List.filter_append, List.filter_append, List.filter_cons, List.filter_cons]
    have hL1f : L₁.filter (fun d => decide (c ≤ d ∧ d ≤ c')) = [] :=
      List.filter_eq_nil_iff.mpr fun a ha => by have := hlt1 a ha; simp; omega
    have hMf : M.filter (fun d => decide (c ≤ d ∧ d ≤ c')) = M :=
      List.filter_eq_self.mpr fun a ha => by simp [(hM_gt a ha).le, (hM_lt a ha).le]
    have hL2f : L₂.filter (fun d => decide (c ≤ d ∧ d ≤ c')) = [] :=
      List.filter_eq_nil_iff.mpr fun a ha => by have := hL2_gt a ha; simp; omega
    rw [hL1f, hMf, hL2f]
    simp [hlt.le]
  refine ⟨hN.sublist List.filter_sublist, fun d hd => (List.mem_filter.mp hd).1,
    fun d hd hge => List.mem_filter.mpr ⟨hd, by simp [hge]⟩, ?_⟩
  rw [hN'_eq, hN_full, hseg_eq]
  rw [varSqList_append_cons y L₁ c (c' :: L₂)]
  have hN_assoc : (L₁ ++ c :: M) ++ c' :: L₂ = L₁ ++ c :: (M ++ c' :: L₂) := by simp [List.append_assoc]
  rw [hN_assoc, varSqList_append_cons y L₁ c (M ++ c' :: L₂)]
  have hsplit : varSqList y (c :: (M ++ c' :: L₂)) = varSqList y (c :: M ++ [c']) + varSqList y (c' :: L₂) := by
    have : c :: (M ++ c' :: L₂) = (c :: M) ++ c' :: L₂ := rfl
    rw [this, varSqList_append_cons y (c :: M) c' L₂]
  rw [hsplit]
  simp only [varSqList]
  ring

lemma varSqList_disjoint_shortcuts (y : ℕ → ℝ) (N : List ℕ) (hN : N.Pairwise (· < ·))
    (ivs : List (ℕ × ℕ))
    (hmem : ∀ p ∈ ivs, p.1 ∈ N ∧ p.2 ∈ N ∧ p.1 < p.2)
    (hdisj : ivs.Pairwise (fun p q => p.2 ≤ q.1)) :
    ∃ N' : List ℕ, N'.Pairwise (· < ·) ∧ (∀ d ∈ N', d ∈ N) ∧
      varSqList y N' - varSqList y N =
        (ivs.map fun p => (y p.2 - y p.1) ^ 2 - varSqList y (N.filter fun d => decide (p.1 ≤ d ∧ d ≤ p.2))).sum := by
  induction ivs generalizing N with
  | nil => exact ⟨N, hN, fun _ h => h, by simp⟩
  | cons p rest ih =>
    have hp := hmem p List.mem_cons_self
    have hsc := varSqList_shortcut_single y N hN hp.1 hp.2.1 hp.2.2
    set N₁ := N.filter (fun d => decide (d ≤ p.1 ∨ p.2 ≤ d))
    have hrest_mem : ∀ q ∈ rest, q.1 ∈ N₁ ∧ q.2 ∈ N₁ ∧ q.1 < q.2 := by
      intro q hq
      have hqm := hmem q (List.mem_cons_of_mem p hq)
      have hpq : p.2 ≤ q.1 := (List.pairwise_cons.mp hdisj).1 q hq
      exact ⟨hsc.2.2.1 q.1 hqm.1 hpq, hsc.2.2.1 q.2 hqm.2.1 (hpq.trans hqm.2.2.le), hqm.2.2⟩
    rcases ih N₁ hsc.1 hrest_mem (List.pairwise_cons.mp hdisj).2 with ⟨N', hN'pw, hN'sub, hdiff⟩
    have hfilt_eq : ∀ q ∈ rest,
        N₁.filter (fun d => decide (q.1 ≤ d ∧ d ≤ q.2)) = N.filter (fun d => decide (q.1 ≤ d ∧ d ≤ q.2)) := by
      intro q hq
      have hpq : p.2 ≤ q.1 := (List.pairwise_cons.mp hdisj).1 q hq
      dsimp only [N₁]
      rw [List.filter_filter]
      refine List.filter_congr fun d _ => ?_
      by_cases h1 : q.1 ≤ d ∧ d ≤ q.2
      · simp [h1, show p.2 ≤ d by omega]
      · simp [h1]
    have hsum_eq : (rest.map fun q => (y q.2 - y q.1) ^ 2 - varSqList y (N₁.filter fun d => decide (q.1 ≤ d ∧ d ≤ q.2))).sum =
        (rest.map fun q => (y q.2 - y q.1) ^ 2 - varSqList y (N.filter fun d => decide (q.1 ≤ d ∧ d ≤ q.2))).sum := by
      congr 1
      refine List.map_congr_left fun q hq => by rw [hfilt_eq q hq]
    refine ⟨N', hN'pw, fun d hd => hsc.2.1 d (hN'sub d hd), ?_⟩
    simp only [List.map_cons, List.sum_cons]
    have h1 := hsc.2.2.2
    linarith

/-! #### Giesy-James inductive step (Lemma 2.1 for p = 2) -/

def consecPairs : List ℕ → List (ℕ × ℕ)
  | [] => []
  | [_] => []
  | a :: b :: t => (a, b) :: consecPairs (b :: t)

lemma varSqList_eq_sum_consec (y : ℕ → ℝ) (l : List ℕ) :
    varSqList y l = ((consecPairs l).map fun p => (y p.2 - y p.1) ^ 2).sum := by
  induction l with
  | nil => simp [varSqList, consecPairs]
  | cons a t ih =>
    cases t with
    | nil => simp [varSqList, consecPairs]
    | cons b t' => simp [varSqList, consecPairs, ih]

lemma consecPairs_pairwise (l : List ℕ) (hl : l.Pairwise (· < ·)) :
    (consecPairs l).Pairwise (fun p q => p.2 ≤ q.1) := by
  induction l with
  | nil => simp [consecPairs]
  | cons a t ih =>
    cases t with
    | nil => simp [consecPairs]
    | cons b t' =>
      simp only [consecPairs, List.pairwise_cons]
      refine ⟨fun q hq => ?_, ih (List.pairwise_cons.mp hl).2⟩
      have hmem : ∀ (u : List ℕ), u.Pairwise (· < ·) → ∀ p ∈ consecPairs u, ∀ x ∈ u, x ≤ p.1 ∨ x ∈ u := by
        intro _ _ _ _ _ hx; right; exact hx
      -- Every pair q ∈ consecPairs (b :: t') has b ≤ q.1
      have hge : ∀ (u : List ℕ) (hd : ℕ), (hd :: u).Pairwise (· < ·) → ∀ p ∈ consecPairs (hd :: u), hd ≤ p.1 := by
        intro u
        induction u with
        | nil => intro _ _ _ h; simp [consecPairs] at h
        | cons c rest ihu =>
          intro hd hpw p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact le_rfl
          · have hlt : hd < c := (List.pairwise_cons.mp hpw).1 c List.mem_cons_self
            exact hlt.le.trans (ihu c (List.pairwise_cons.mp hpw).2 p hp')
      exact hge t' b (List.pairwise_cons.mp hl).2 q hq

lemma consecPairs_lt (l : List ℕ) (hl : l.Pairwise (· < ·)) :
    ∀ p ∈ consecPairs l, p.1 < p.2 := by
  induction l with
  | nil => intro _ h; simp [consecPairs] at h
  | cons a t ih =>
    cases t with
    | nil => intro _ h; simp [consecPairs] at h
    | cons b t' =>
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact (List.pairwise_cons.mp hl).1 b List.mem_cons_self
      · exact ih (List.pairwise_cons.mp hl).2 p hp'

lemma consecPairs_mem (l : List ℕ) :
    ∀ p ∈ consecPairs l, p.1 ∈ l ∧ p.2 ∈ l := by
  induction l with
  | nil => intro _ h; simp [consecPairs] at h
  | cons a t ih =>
    cases t with
    | nil => intro _ h; simp [consecPairs] at h
    | cons b t' =>
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨List.mem_cons_self, List.mem_cons_of_mem a List.mem_cons_self⟩
      · have h := ih p hp'
        exact ⟨List.mem_cons_of_mem a h.1, List.mem_cons_of_mem a h.2⟩

lemma consecPairs_sum_diff (l : List ℕ) (hl : l.Pairwise (· < ·)) (h0 : ∃ a, l.head? = some a)
    (hlast : ∃ b, l.getLast? = some b) :
    ∀ a b, l.head? = some a → l.getLast? = some b →
      ((consecPairs l).map fun p => ((p.2 - p.1 : ℕ) : ℝ)).sum = (b : ℝ) - (a : ℝ) := by
  induction l with
  | nil => intro _ _ h; simp at h
  | cons x t ih =>
    intro a b ha hb
    have hxa : x = a := Option.some.inj ha
    subst hxa
    cases t with
    | nil =>
      have hxb : x = b := Option.some.inj (by simpa using hb)
      subst hxb; simp [consecPairs]
    | cons y rest =>
      have hlt : x < y := (List.pairwise_cons.mp hl).1 y List.mem_cons_self
      have hih := ih (List.pairwise_cons.mp hl).2 ⟨y, rfl⟩ ⟨b, by simpa using hb⟩ y b rfl (by simpa using hb)
      simp only [consecPairs, List.map_cons, List.sum_cons, hih]
      rw [Nat.cast_sub hlt.le]
      ring

lemma varSqFinset_union_split (y : ℕ → ℝ) (A B : Finset ℕ) (hAB : A ⊆ B)
    (_hmin : ∀ a ∈ A, ∀ b ∈ B, a ∈ A → True)
    (hhead : ∀ b ∈ B, ∃ a ∈ A, a ≤ b) (hlast : ∀ b ∈ B, ∃ a ∈ A, b ≤ a) :
    varSqFinset y B =
      ((consecPairs (A.sort (· ≤ ·))).map fun p =>
        varSqFinset y (B.filter fun d => p.1 ≤ d ∧ d ≤ p.2)).sum := by
  -- Prove by induction on A.sort (· ≤ ·)!
  have hgen : ∀ (l : List ℕ), l.Pairwise (· < ·) → (∀ a ∈ l, a ∈ B) →
      ∀ (lo hi : ℕ), l.head? = some lo → l.getLast? = some hi →
      varSqFinset y (B.filter fun d => lo ≤ d ∧ d ≤ hi) =
        ((consecPairs l).map fun p => varSqFinset y (B.filter fun d => p.1 ≤ d ∧ d ≤ p.2)).sum := by
    intro l
    induction l with
    | nil => intro _ _ _ _ h; simp at h
    | cons a t ih =>
      intro hpw hsub lo hi hlo hhi
      have halo : a = lo := Option.some.inj hlo
      subst a
      cases t with
      | nil =>
        have hahi : hi = lo := (Option.some.inj (by simpa using hhi)).symm
        rw [hahi]
        simp only [consecPairs, List.map_nil, List.sum_nil]
        have hsing : B.filter (fun d => lo ≤ d ∧ d ≤ lo) = {lo} := by
          ext d; simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · intro h; omega
          · rintro rfl; exact ⟨hsub d List.mem_cons_self, le_rfl, le_rfl⟩
        rw [hsing]; simp [varSqFinset, varSqList]
      | cons b rest =>
        have hab : lo < b := (List.pairwise_cons.mp hpw).1 b List.mem_cons_self
        have hih := ih (List.pairwise_cons.mp hpw).2 (fun u hu => hsub u (List.mem_cons_of_mem lo hu))
          b hi rfl (by simpa using hhi)
        simp only [consecPairs, List.map_cons, List.sum_cons, ← hih]
        have hb_le_hi : b ≤ hi := by
          have hmem_hi : hi ∈ b :: rest := List.mem_of_getLast? (by simpa using hhi)
          rcases List.mem_cons.mp hmem_hi with rfl | hmem'
          · exact le_rfl
          · exact ((List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 hi hmem').le
        set S := B.filter fun d => lo ≤ d ∧ d ≤ hi
        set S₁ := B.filter fun d => lo ≤ d ∧ d ≤ b
        set S₂ := B.filter fun d => b ≤ d ∧ d ≤ hi
        have hbS : b ∈ S.sort (· ≤ ·) := (Finset.mem_sort _).mpr
          (Finset.mem_filter.mpr ⟨hsub b (List.mem_cons_of_mem lo List.mem_cons_self), hab.le, hb_le_hi⟩)
        rcases List.append_of_mem hbS with ⟨L₁, L₂, hS⟩
        have hSpw : (L₁ ++ b :: L₂).Pairwise (· < ·) := hS ▸ sort_pairwise_lt S
        have hL1lt : ∀ u ∈ L₁, u < b := fun u hu => (List.pairwise_append.mp hSpw).2.2 u hu b List.mem_cons_self
        have hL2gt : ∀ u ∈ L₂, b < u := fun u hu => (List.pairwise_cons.mp (List.pairwise_append.mp hSpw).2.1).1 u hu
        have hS1_eq : S₁.sort (· ≤ ·) = L₁ ++ [b] := by
          have hpw1 : (L₁ ++ [b]).Pairwise (· < ·) := by
            rw [List.pairwise_append]
            exact ⟨(List.pairwise_append.mp hSpw).1, by simp, fun u hu v hv => by rw [List.mem_singleton.mp hv]; exact hL1lt u hu⟩
          have hperm : (S₁.sort (· ≤ ·)).Perm (L₁ ++ [b]) := by
            refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (hpw1.imp ne_of_lt)).mpr fun u => ?_
            rw [Finset.mem_sort, List.mem_append, List.mem_singleton]
            constructor
            · intro hu
              have huS : u ∈ S := by
                have := Finset.mem_filter.mp hu
                exact Finset.mem_filter.mpr ⟨this.1, this.2.1, this.2.2.trans hb_le_hi⟩
              have huL : u ∈ L₁ ++ b :: L₂ := hS ▸ (Finset.mem_sort _).mpr huS
              rcases List.mem_append.mp huL with h1 | h2
              · left; exact h1
              · rcases List.mem_cons.mp h2 with rfl | h2'
                · right; rfl
                · exfalso; have := hL2gt u h2'; have := (Finset.mem_filter.mp hu).2.2; omega
            · rintro (h1 | h2)
              · have huS : u ∈ S := (Finset.mem_sort _).mp (hS.symm ▸ List.mem_append_left _ h1)
                have := Finset.mem_filter.mp huS
                exact Finset.mem_filter.mpr ⟨this.1, this.2.1, (hL1lt u h1).le⟩
              · rw [h2]; exact Finset.mem_filter.mpr ⟨hsub b (List.mem_cons_of_mem lo List.mem_cons_self), hab.le, le_rfl⟩
          exact hperm.eq_of_pairwise (fun _ _ _ _ x y => le_antisymm x y) (Finset.pairwise_sort _ _) (hpw1.imp le_of_lt)
        have hS2_eq : S₂.sort (· ≤ ·) = b :: L₂ := by
          have hpw2 : (b :: L₂).Pairwise (· < ·) := (List.pairwise_append.mp hSpw).2.1
          have hperm : (S₂.sort (· ≤ ·)).Perm (b :: L₂) := by
            refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (hpw2.imp ne_of_lt)).mpr fun u => ?_
            rw [Finset.mem_sort, List.mem_cons]
            constructor
            · intro hu
              have huS : u ∈ S := by
                have := Finset.mem_filter.mp hu
                exact Finset.mem_filter.mpr ⟨this.1, hab.le.trans this.2.1, this.2.2⟩
              have huL : u ∈ L₁ ++ b :: L₂ := hS ▸ (Finset.mem_sort _).mpr huS
              rcases List.mem_append.mp huL with h1 | h2
              · exfalso; have := hL1lt u h1; have := (Finset.mem_filter.mp hu).2.1; omega
              · exact List.mem_cons.mp h2
            · rintro (h1 | h2)
              · rw [h1]; exact Finset.mem_filter.mpr ⟨hsub b (List.mem_cons_of_mem lo List.mem_cons_self), le_rfl, hb_le_hi⟩
              · have huS : u ∈ S := (Finset.mem_sort _).mp (hS.symm ▸ List.mem_append_right _ (List.mem_cons_of_mem b h2))
                have := Finset.mem_filter.mp huS
                exact Finset.mem_filter.mpr ⟨this.1, (hL2gt u h2).le, this.2.2⟩
          exact hperm.eq_of_pairwise (fun _ _ _ _ x y => le_antisymm x y) (Finset.pairwise_sort _ _) (hpw2.imp le_of_lt)
        unfold varSqFinset
        change varSqList y (S.sort (· ≤ ·)) = varSqList y (S₁.sort (· ≤ ·)) + varSqList y (S₂.sort (· ≤ ·))
        rw [hS, hS1_eq, hS2_eq, varSqList_append_cons]
  -- Now apply hgen to l = A.sort (· ≤ ·)
  cases hl : A.sort (· ≤ ·) with
  | nil =>
    have hAempty : A = ∅ := by
      ext a; simp only [Finset.notMem_empty, iff_false]
      intro ha; have : a ∈ A.sort (· ≤ ·) := (Finset.mem_sort _).mpr ha; rw [hl] at this; simp at this
    have hBempty : B = ∅ := by
      ext b; simp only [Finset.notMem_empty, iff_false]
      intro hb; rcases hhead b hb with ⟨a, ha, _⟩; rw [hAempty] at ha; simp at ha
    simp [hBempty, varSqFinset, varSqList, consecPairs]
  | cons lo rest =>
    have hne : lo :: rest ≠ [] := List.cons_ne_nil _ _
    set hi := (lo :: rest).getLast hne
    have hhi : (lo :: rest).getLast? = some hi := List.getLast?_eq_some_getLast hne
    have hpw : (lo :: rest).Pairwise (· < ·) := hl ▸ sort_pairwise_lt A
    have hB_filt : B.filter (fun d => lo ≤ d ∧ d ≤ hi) = B := by
      ext d; simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hd
      rcases hhead d hd with ⟨a₁, ha₁, hle1⟩
      rcases hlast d hd with ⟨a₂, ha₂, hle2⟩
      have ha₁m : a₁ ∈ lo :: rest := hl ▸ (Finset.mem_sort _).mpr ha₁
      have ha₂m : a₂ ∈ lo :: rest := hl ▸ (Finset.mem_sort _).mpr ha₂
      have hlo_le : lo ≤ a₁ := by
        rcases List.mem_cons.mp ha₁m with rfl | h'
        · exact le_rfl
        · exact ((List.pairwise_cons.mp hpw).1 a₁ h').le
      have hhi_ge : a₂ ≤ hi := by
        rcases list_split_last (lo :: rest) hne with ⟨pref, lst, hpref⟩
        have hlst : lst = hi := by
          have h1 := List.getLast_append_singleton (a := lst) pref
          have h2 : (pref ++ [lst]).getLast (List.append_ne_nil_of_right_ne_nil pref (List.cons_ne_nil _ _)) = hi := by
            dsimp only [hi]; congr 1
          exact h1.symm.trans h2
        subst hlst
        have hmem' : a₂ ∈ pref ++ [hi] := hpref.symm ▸ ha₂m
        rcases List.mem_append.mp hmem' with h1 | h2
        · have hpw' : (pref ++ [hi]).Pairwise (· < ·) := hpref ▸ hpw
          exact ((List.pairwise_append.mp hpw').2.2 a₂ h1 hi List.mem_cons_self).le
        · exact (List.mem_singleton.mp h2).le
      exact ⟨hlo_le.trans hle1, hle2.trans hhi_ge⟩
    conv_lhs => rw [← hB_filt]
    exact hgen (lo :: rest) hpw (fun a ha => hAB ((Finset.mem_sort _).mp (hl.symm ▸ ha))) lo hi rfl hhi

/-! #### Even/odd sublist splitting for Lemma 2.8 -/

def evenSublist {α : Type*} : List α → List α
  | [] => []
  | [a] => [a]
  | a :: _ :: t => a :: evenSublist t

def oddSublist {α : Type*} : List α → List α
  | [] => []
  | [_] => []
  | _ :: b :: t => b :: oddSublist t

lemma sum_even_add_odd (l : List ℝ) :
    (evenSublist l).sum + (oddSublist l).sum = l.sum := by
  match l with
  | [] => simp [evenSublist, oddSublist]
  | [a] => simp [evenSublist, oddSublist]
  | a :: b :: t =>
    simp only [evenSublist, oddSublist, List.sum_cons]
    have ih := sum_even_add_odd t
    linarith

lemma evenSublist_map {α β : Type*} (f : α → β) (l : List α) :
    evenSublist (l.map f) = (evenSublist l).map f := by
  match l with
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => simp [evenSublist, evenSublist_map f t]

lemma oddSublist_map {α β : Type*} (f : α → β) (l : List α) :
    oddSublist (l.map f) = (oddSublist l).map f := by
  match l with
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => simp [oddSublist, oddSublist_map f t]

lemma evenSublist_sublist {α : Type*} (l : List α) : (evenSublist l).Sublist l := by
  match l with
  | [] => exact List.Sublist.slnil
  | [_] => exact List.Sublist.refl _
  | a :: b :: t =>
    exact List.Sublist.cons_cons a (List.Sublist.cons b (evenSublist_sublist t))

lemma oddSublist_sublist {α : Type*} (l : List α) : (oddSublist l).Sublist l := by
  match l with
  | [] => exact List.Sublist.slnil
  | [_] => exact List.Sublist.cons _ List.Sublist.slnil
  | a :: b :: t =>
    exact List.Sublist.cons a (List.Sublist.cons_cons b (oddSublist_sublist t))

lemma oddSublist_cons {α : Type*} (a : α) (t : List α) : oddSublist (a :: t) = evenSublist t := by
  match t with
  | [] => rfl
  | [b] => rfl
  | b :: c :: rest =>
    show b :: oddSublist (c :: rest) = b :: evenSublist rest
    rw [oddSublist_cons c rest]

lemma evenSublist_pairwise_step2_pairs (l : List (ℕ × ℕ))
    (hle : ∀ p ∈ l, p.1 ≤ p.2)
    (h : ∀ i (hi : i + 2 < l.length), l[i].2 ≤ l[i + 2].1) :
    (evenSublist l).Pairwise (fun p q => p.2 ≤ q.1) := by
  match l with
  | [] => simp [evenSublist]
  | [a] => simp [evenSublist]
  | a :: b :: t =>
    simp only [evenSublist, List.pairwise_cons]
    have ht : (evenSublist t).Pairwise (fun p q => p.2 ≤ q.1) :=
      evenSublist_pairwise_step2_pairs t (fun p hp => hle p (List.mem_cons_of_mem a (List.mem_cons_of_mem b hp)))
        fun i hi => by
          have := h (i + 2) (by simp; omega)
          simpa using this
    refine ⟨?_, ht⟩
    cases t with
    | nil => simp [evenSublist]
    | cons c t' =>
      have hac : a.2 ≤ c.1 := h 0 (by dsimp [List.length]; omega)
      have hc12 : c.1 ≤ c.2 := hle c (List.mem_cons_of_mem a (List.mem_cons_of_mem b List.mem_cons_self))
      cases t' with
      | nil =>
        intro x hx
        simp only [evenSublist, List.mem_singleton] at hx
        rw [hx]; exact hac
      | cons d t'' =>
        intro x hx
        simp only [evenSublist, List.mem_cons] at hx ht
        rcases hx with rfl | hx'
        · exact hac
        · have htpw := List.pairwise_cons.mp ht
          exact hac.trans (hc12.trans (htpw.1 x hx'))

lemma oddSublist_pairwise_step2_pairs (l : List (ℕ × ℕ))
    (hle : ∀ p ∈ l, p.1 ≤ p.2)
    (h : ∀ i (hi : i + 2 < l.length), l[i].2 ≤ l[i + 2].1) :
    (oddSublist l).Pairwise (fun p q => p.2 ≤ q.1) := by
  cases l with
  | nil => simp [oddSublist]
  | cons a t =>
    rw [oddSublist_cons]
    exact evenSublist_pairwise_step2_pairs t (fun p hp => hle p (List.mem_cons_of_mem a hp))
      fun i hi => by
        have := h (i + 1) (by simp at hi ⊢; omega)
        simpa using this

lemma stretch_step_bound {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {γ : ℝ} (hγ : 0 ≤ γ)
    (x : ℕ → ℝ) (hstep : ∀ j < 2 * m, (x (j + 1) - x j) ^ 2 ≤ γ / (2 * m : ℝ)) :
    ∀ j < 2 * (m * n),
      |stretchFun n x (j + 1) - stretchFun n x j| ≤
        (1 / (n : ℝ)) * Real.sqrt (γ / (2 * m : ℝ)) := by
  intro j hj
  have hq : j / n < 2 * m := (Nat.div_lt_iff_lt_mul hn).mpr (by linarith [show (2 * m) * n = 2 * (m * n) by ring])
  have hr : j % n < n := Nat.mod_lt j hn
  have hdivmod : j / n * n + j % n = j := by rw [Nat.mul_comm]; exact Nat.div_add_mod j n
  have hdiff : stretchFun n x (j + 1) - stretchFun n x j =
      (x (j / n + 1) - x (j / n)) / (n : ℝ) := by
    have h1 := stretchFun_step hn x (j / n) (j % n) hr
    rwa [hdivmod] at h1
  rw [hdiff, abs_div, abs_of_pos (a := (n : ℝ)) (Nat.cast_pos.mpr hn), div_eq_inv_mul, one_div]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Real.le_sqrt (abs_nonneg _) (by positivity), sq_abs]
  exact hstep (j / n) hq

lemma stretch_diff_bound {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {γ : ℝ} (hγ : 0 ≤ γ)
    (x : ℕ → ℝ) (hstep : ∀ j < 2 * m, (x (j + 1) - x j) ^ 2 ≤ γ / (2 * m : ℝ))
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ 2 * (m * n)) :
    |stretchFun n x b - stretchFun n x a| ≤
      (((b - a : ℕ) : ℝ) / (n : ℝ)) * Real.sqrt (γ / (2 * m : ℝ)) := by
  obtain ⟨len, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [Nat.add_sub_cancel_left]
  clear hab
  induction len with
  | zero => simp
  | succ len ih =>
    have hprev := ih (by omega)
    have h1 := stretch_step_bound hm hn hγ x hstep (a + len) (by omega)
    have htri : |stretchFun n x (a + (len + 1)) - stretchFun n x a| ≤
        |stretchFun n x (a + len + 1) - stretchFun n x (a + len)| +
        |stretchFun n x (a + len) - stretchFun n x a| := by
      have : stretchFun n x (a + (len + 1)) - stretchFun n x a =
          (stretchFun n x (a + len + 1) - stretchFun n x (a + len)) +
          (stretchFun n x (a + len) - stretchFun n x a) := by
        rw [Nat.add_assoc]; ring
      rw [this]; exact abs_add_le _ _
    have hadd : (((len + 1 : ℕ) : ℝ) / (n : ℝ)) * Real.sqrt (γ / (2 * m : ℝ)) =
        (1 / (n : ℝ)) * Real.sqrt (γ / (2 * m : ℝ)) + ((len : ℝ) / (n : ℝ)) * Real.sqrt (γ / (2 * m : ℝ)) := by
      push_cast; ring
    linarith

lemma consecPairs_no_between (l : List ℕ) (hl : l.Pairwise (· < ·)) :
    ∀ q ∈ consecPairs l, ∀ u ∈ l, ¬(q.1 < u ∧ u < q.2) := by
  induction l with
  | nil => intro _ h; simp [consecPairs] at h
  | cons a t ih =>
    intro q hq u hu
    cases t with
    | nil => simp [consecPairs] at hq
    | cons b rest =>
      rcases List.mem_cons.mp hq with rfl | hq'
      · intro ⟨h1', h2'⟩
        rcases List.mem_cons.mp hu with rfl | hu'
        · omega
        · rcases List.mem_cons.mp hu' with rfl | hu''
          · omega
          · have := (List.pairwise_cons.mp (List.pairwise_cons.mp hl).2).1 u hu''; omega
      · rcases List.mem_cons.mp hu with hua | hu'
        · have hba := (List.pairwise_cons.mp hl).1 b List.mem_cons_self
          have hbq : b ≤ q.1 := by
            have := consecPairs_pairwise (a :: b :: rest) hl
            simp only [consecPairs, List.pairwise_cons] at this
            exact this.1 q hq'
          omega
        · exact ih (List.pairwise_cons.mp hl).2 q hq' u hu'

lemma consecPairs_split (l : List ℕ) :
    ∀ q ∈ consecPairs l, ∃ L₁ L₂, l = L₁ ++ q.1 :: q.2 :: L₂ := by
  induction l with
  | nil => intro _ h; simp [consecPairs] at h
  | cons a t ih =>
    intro q hq
    cases t with
    | nil => simp [consecPairs] at hq
    | cons b rest =>
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact ⟨[], rest, rfl⟩
      · rcases ih q hq' with ⟨L₁, L₂, hEq⟩
        exact ⟨a :: L₁, L₂, by rw [hEq]; rfl⟩

lemma list_map_sum_add {α : Type*} (l : List α) (f₁ f₂ : α → ℝ) :
    (l.map f₁).sum + (l.map f₂).sum = (l.map fun a => f₁ a + f₂ a).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ← ih]; ring

lemma list_map_sum_sub {α : Type*} (l : List α) (f₁ f₂ : α → ℝ) :
    (l.map f₁).sum - (l.map f₂).sum = (l.map fun a => f₁ a - f₂ a).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ← ih]; ring

lemma list_map_sum_le {α : Type*} (l : List α) (f₁ f₂ : α → ℝ) (h : ∀ a ∈ l, f₁ a ≤ f₂ a) :
    (l.map f₁).sum ≤ (l.map f₂).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a List.mem_cons_self) (ih fun u hu => h u (List.mem_cons_of_mem a hu))

lemma list_map_sum_filter_eq {α : Type*} (l : List α) (P : α → Bool) (f : α → ℝ)
    (hzero : ∀ a ∈ l, P a = false → f a = 0) :
    (l.map f).sum = ((l.filter P).map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases hPa : P a
    · rw [List.filter_cons_of_neg (by simp [hPa]), List.map_cons, List.sum_cons,
        hzero a List.mem_cons_self hPa, zero_add]
      exact ih fun u hu => hzero u (List.mem_cons_of_mem a hu)
    · rw [List.filter_cons_of_pos hPa, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
      congr 1; exact ih fun u hu => hzero u (List.mem_cons_of_mem a hu)

lemma stretchFun_val_diff {n : ℕ} (hn0 : 0 < n) (x : ℕ → ℝ) (k : ℕ) :
    ∀ t ≤ n, stretchFun n x (k * n + t) - stretchFun n x (k * n) =
      ((t : ℝ) / (n : ℝ)) * (x (k + 1) - x k) := by
  intro t ht
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  induction t with
  | zero => simp
  | succ t iht =>
    have hstep := stretchFun_step hn0 x k t (by omega)
    have hprev := iht (by omega)
    have h1' : stretchFun n x (k * n + (t + 1)) - stretchFun n x (k * n + t) = (x (k + 1) - x k) / (n : ℝ) := hstep
    have hadd : ((t + 1 : ℕ) : ℝ) / (n : ℝ) = (t : ℝ) / (n : ℝ) + 1 / (n : ℝ) := by push_cast; ring
    rw [hadd, add_mul, one_div_mul_eq_div]
    linarith

lemma giesy_james_expand_pair {m n : ℕ} (hm : 0 < m) (hn0 : 0 < n)
    (x : James) (hx_supp : ∀ j ≥ 2 * m, x.toFun j = 0)
    (A' : Finset ℕ) (hA'le : ∀ a ∈ A', a ≤ 2 * (m * n))
    (p : ℕ × ℕ) (hp_consec : p ∈ consecPairs (A'.sort (· ≤ ·)))
    (hp_has : ∃ d ∈ (Finset.range (2 * m + 1)).image (· * n), p.1 < d ∧ d < p.2)
    (hA'_between : ∀ d ∈ (Finset.range (2 * m + 1)).image (· * n), p.1 < d → d < p.2 →
      ((stretch hn0 x hx_supp).toFun p.1 ≤ (stretch hn0 x hx_supp).toFun d ∧
        (stretch hn0 x hx_supp).toFun d ≤ (stretch hn0 x hx_supp).toFun p.2) ∨
      ((stretch hn0 x hx_supp).toFun p.2 ≤ (stretch hn0 x hx_supp).toFun d ∧
        (stretch hn0 x hx_supp).toFun d ≤ (stretch hn0 x hx_supp).toFun p.1)) :
    let y : James := stretch hn0 x hx_supp
    let Nset : Finset ℕ := (Finset.range (2 * m + 1)).image (· * n)
    let q : ℕ × ℕ := ((p.1 / n) * n, ((p.2 + n - 1) / n) * n)
    q.1 ∈ Nset.sort (· ≤ ·) ∧ q.2 ∈ Nset.sort (· ≤ ·) ∧ q.1 < q.2 ∧
    (y.toFun p.2 - y.toFun p.1) ^ 2 -
      varSqFinset y.toFun ((A' ∪ Nset).filter fun d => p.1 ≤ d ∧ d ≤ p.2) ≤
    (y.toFun q.2 - y.toFun q.1) ^ 2 -
      varSqList y.toFun ((Nset.sort (· ≤ ·)).filter fun d => decide (q.1 ≤ d ∧ d ≤ q.2)) := by
  intro y Nset q
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  have hp_lt : p.1 < p.2 := consecPairs_lt _ (sort_pairwise_lt A') p hp_consec
  have hp2_le : p.2 ≤ 2 * (m * n) := hA'le p.2 ((Finset.mem_sort _).mp (consecPairs_mem _ p hp_consec).2)
  set c := (p.1 / n) * n
  set c' := ((p.2 + n - 1) / n) * n
  have hc_le : c ≤ p.1 := by dsimp only [c]; rw [Nat.mul_comm]; exact Nat.mul_div_le p.1 n
  have hc_next : p.1 < c + n := Nat.lt_div_mul_add hn0
  have hc'_ge : p.2 ≤ c' := by
    have h1 : p.2 + n - 1 < c' + n := Nat.lt_div_mul_add hn0
    omega
  have hc'_prev : c' - n < p.2 := by
    have h1 : c' ≤ p.2 + n - 1 := by dsimp only [c']; rw [Nat.mul_comm]; exact Nat.mul_div_le (p.2 + n - 1) n
    omega
  have hc_le_2m : p.1 / n ≤ 2 * m := by
    have : (p.1 / n) * n ≤ 2 * m * n := by
      calc (p.1 / n) * n ≤ p.1 := hc_le
        _ ≤ 2 * (m * n) := by omega
        _ = 2 * m * n := by ring
    exact Nat.le_of_mul_le_mul_right this hn0
  have hc'_le_2m : (p.2 + n - 1) / n ≤ 2 * m := by
    have h2mn : (2 * m) * n = 2 * (m * n) := by ring
    have : p.2 + n - 1 < (2 * m + 1) * n := by rw [Nat.add_mul, Nat.one_mul, h2mn]; omega
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hn0).mpr this)
  have hc_mem : c ∈ Nset.sort (· ≤ ·) :=
    (Finset.mem_sort _).mpr (Finset.mem_image.mpr ⟨p.1 / n, Finset.mem_range.mpr (by omega), rfl⟩)
  have hc'_mem : c' ∈ Nset.sort (· ≤ ·) :=
    (Finset.mem_sort _).mpr (Finset.mem_image.mpr ⟨(p.2 + n - 1) / n, Finset.mem_range.mpr (by omega), rfl⟩)
  have hc_lt_c' : c < c' := by omega
  refine ⟨hc_mem, hc'_mem, hc_lt_c', ?_⟩
  set mid := (Nset.sort (· ≤ ·)).filter fun d => decide (p.1 < d ∧ d < p.2)
  have hmid_ne : mid ≠ [] := by
    rcases hp_has with ⟨d, hdN, h1, h2⟩
    intro hemp
    have hmem : d ∈ mid := List.mem_filter.mpr ⟨(Finset.mem_sort _).mpr hdN, by simp [h1, h2]⟩
    rw [hemp] at hmem; simp at hmem
  have hmid_pw : mid.Pairwise (· < ·) := (sort_pairwise_lt Nset).sublist List.filter_sublist
  have hmid_in : ∀ d ∈ mid, d ∈ Nset ∧ p.1 < d ∧ d < p.2 := by
    intro d hd
    have := List.mem_filter.mp hd
    exact ⟨(Finset.mem_sort _).mp this.1, by simpa using this.2⟩
  have hsort_p : (((A' ∪ Nset).filter fun d => p.1 ≤ d ∧ d ≤ p.2).sort (· ≤ ·)) = p.1 :: mid ++ [p.2] := by
    have hnoA' : ∀ u ∈ A', ¬(p.1 < u ∧ u < p.2) := fun u hu =>
      consecPairs_no_between (A'.sort (· ≤ ·)) (sort_pairwise_lt A') p hp_consec u ((Finset.mem_sort _).mpr hu)
    have hpw_r : (p.1 :: mid ++ [p.2]).Pairwise (· < ·) := by
      rw [List.cons_append, List.pairwise_cons]
      refine ⟨fun u hu => ?_, ?_⟩
      · rcases List.mem_append.mp hu with h1 | h2
        · exact (hmid_in u h1).2.1
        · rw [List.mem_singleton.mp h2]; exact hp_lt
      · rw [List.pairwise_append]
        exact ⟨hmid_pw, by simp, fun u hu v hv => by rw [List.mem_singleton.mp hv]; exact (hmid_in u hu).2.2⟩
    have hperm : ((((A' ∪ Nset).filter fun d => p.1 ≤ d ∧ d ≤ p.2).sort (· ≤ ·))).Perm (p.1 :: mid ++ [p.2]) := by
      refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (hpw_r.imp ne_of_lt)).mpr fun u => ?_
      rw [Finset.mem_sort, Finset.mem_filter, Finset.mem_union, List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton]
      constructor
      · rintro ⟨huA | huN, h1, h2⟩
        · by_cases he1 : u = p.1
          · left; exact he1
          · by_cases he2 : u = p.2
            · right; right; exact he2
            · exact absurd ⟨by omega, by omega⟩ (hnoA' u huA)
        · by_cases he1 : u = p.1
          · left; exact he1
          · by_cases he2 : u = p.2
            · right; right; exact he2
            · right; left; exact List.mem_filter.mpr ⟨(Finset.mem_sort _).mpr huN, by simp; omega⟩
      · rintro (rfl | hmidu | rfl)
        · exact ⟨Or.inl ((Finset.mem_sort _).mp (consecPairs_mem _ p hp_consec).1), le_rfl, hp_lt.le⟩
        · have h := hmid_in u hmidu
          exact ⟨Or.inr h.1, h.2.1.le, h.2.2.le⟩
        · exact ⟨Or.inl ((Finset.mem_sort _).mp (consecPairs_mem _ p hp_consec).2), hp_lt.le, le_rfl⟩
    exact hperm.eq_of_pairwise (fun _ _ _ _ a b => le_antisymm a b) (Finset.pairwise_sort _ _) (hpw_r.imp le_of_lt)
  have hsort_c : ((Nset.sort (· ≤ ·)).filter fun d => decide (c ≤ d ∧ d ≤ c')) = c :: mid ++ [c'] := by
    have hpw_r : (c :: mid ++ [c']).Pairwise (· < ·) := by
      rw [List.cons_append, List.pairwise_cons]
      refine ⟨fun u hu => ?_, ?_⟩
      · rcases List.mem_append.mp hu with h1 | h2
        · exact hc_le.trans_lt (hmid_in u h1).2.1
        · rw [List.mem_singleton.mp h2]; exact hc_lt_c'
      · rw [List.pairwise_append]
        exact ⟨hmid_pw, by simp, fun u hu v hv => by rw [List.mem_singleton.mp hv]; exact (hmid_in u hu).2.2.trans_le hc'_ge⟩
    have hpw_l : ((Nset.sort (· ≤ ·)).filter fun d => decide (c ≤ d ∧ d ≤ c')).Pairwise (· < ·) :=
      (sort_pairwise_lt Nset).sublist List.filter_sublist
    have hperm : ((Nset.sort (· ≤ ·)).filter fun d => decide (c ≤ d ∧ d ≤ c')).Perm (c :: mid ++ [c']) := by
      refine (List.perm_ext_iff_of_nodup (hpw_l.imp ne_of_lt) (hpw_r.imp ne_of_lt)).mpr fun u => ?_
      rw [List.mem_filter, List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton]
      constructor
      · rintro ⟨huN, hcond⟩
        simp only [decide_eq_true_eq] at hcond
        have hu_mult : ∃ k, k * n = u := by
          rcases Finset.mem_image.mp ((Finset.mem_sort _).mp huN) with ⟨k, _, rfl⟩
          exact ⟨k, rfl⟩
        rcases hu_mult with ⟨k, rfl⟩
        by_cases h1 : k * n = c
        · left; exact h1
        · by_cases h2 : k * n = c'
          · right; right; exact h2
          · right; left
            have hlt1 : p.1 < k * n := by
              have : p.1 / n < k := by
                by_contra hle; push Not at hle
                have : k * n ≤ c := Nat.mul_le_mul_right n hle
                omega
              have : (p.1 / n + 1) * n ≤ k * n := Nat.mul_le_mul_right n (by omega)
              linarith [show (p.1 / n + 1) * n = c + n by ring]
            have hlt2 : k * n < p.2 := by
              have : k < (p.2 + n - 1) / n := by
                by_contra hge; push Not at hge
                have : c' ≤ k * n := Nat.mul_le_mul_right n hge
                omega
              have : k * n ≤ ((p.2 + n - 1) / n - 1) * n := Nat.mul_le_mul_right n (by omega)
              have : ((p.2 + n - 1) / n - 1) * n = c' - n := by rw [Nat.sub_mul, Nat.one_mul]
              omega
            exact List.mem_filter.mpr ⟨huN, by simp [hlt1, hlt2]⟩
      · rintro (rfl | hmidu | rfl)
        · exact ⟨hc_mem, by simp [hc_lt_c'.le]⟩
        · have h := hmid_in u hmidu
          exact ⟨(Finset.mem_sort _).mpr h.1, by simp [hc_le.trans h.2.1.le, h.2.2.le.trans hc'_ge]⟩
        · exact ⟨hc'_mem, by simp [hc_lt_c'.le]⟩
    exact hperm.eq_of_pairwise (fun _ _ _ _ a b => le_antisymm a b) (hpw_l.imp le_of_lt) (hpw_r.imp le_of_lt)
  have hd1_in := hmid_in (mid.head hmid_ne) (List.head_mem hmid_ne)
  have hdL_in := hmid_in (mid.getLast hmid_ne) (List.getLast_mem hmid_ne)
  have hd1_eq : mid.head hmid_ne = c + n := by
    have hcn_mem : c + n ∈ mid := by
      have hcn_lt : c + n < p.2 := by
        rcases hp_has with ⟨d, hdN, h1, h2⟩
        rcases Finset.mem_image.mp hdN with ⟨k, _, rfl⟩
        have : p.1 / n + 1 ≤ k := by
          by_contra hle; push Not at hle
          have : k * n ≤ c := Nat.mul_le_mul_right n (by omega)
          omega
        have : c + n ≤ k * n := by
          calc c + n = (p.1 / n + 1) * n := by ring
            _ ≤ k * n := Nat.mul_le_mul_right n this
        omega
      have hcn_N : c + n ∈ Nset := Finset.mem_image.mpr ⟨p.1 / n + 1, Finset.mem_range.mpr (by
        have : (p.1 / n + 1) * n < 2 * (m * n) := by linarith [show (p.1 / n + 1) * n = c + n by ring]
        have : (p.1 / n + 1) * n < (2 * m) * n := by linarith
        have := Nat.lt_of_mul_lt_mul_right this; omega), by ring⟩
      exact List.mem_filter.mpr ⟨(Finset.mem_sort _).mpr hcn_N, by simp [hc_next, hcn_lt]⟩
    have hle1 : mid.head hmid_ne ≤ c + n := by
      have hgen : ∀ (l : List ℕ) (hl : l ≠ []), l.Pairwise (· < ·) → c + n ∈ l → l.head hl ≤ c + n := by
        rintro (_ | ⟨a, rest⟩) hl hpw hmem
        · exact absurd rfl hl
        · simp only [List.head_cons]
          rcases List.mem_cons.mp hmem with rfl | h'
          · exact le_rfl
          · exact ((List.pairwise_cons.mp hpw).1 (c + n) h').le
      exact hgen mid hmid_ne hmid_pw hcn_mem
    have hge1 : c + n ≤ mid.head hmid_ne := by
      rcases Finset.mem_image.mp hd1_in.1 with ⟨k, _, hk⟩
      have : p.1 / n + 1 ≤ k := by
        by_contra hlt'; push Not at hlt'
        have : k * n ≤ c := Nat.mul_le_mul_right n (by omega)
        omega
      calc c + n = (p.1 / n + 1) * n := by ring
        _ ≤ k * n := Nat.mul_le_mul_right n this
        _ = mid.head hmid_ne := hk
    omega
  have hdL_eq : mid.getLast hmid_ne = c' - n := by
    have hc'pos : n ≤ c' := by
      have : 1 ≤ (p.2 + n - 1) / n := (Nat.le_div_iff_mul_le hn0).mpr (by omega)
      calc n = 1 * n := (one_mul n).symm
        _ ≤ ((p.2 + n - 1) / n) * n := Nat.mul_le_mul_right n this
    have hcn_mem : c' - n ∈ mid := by
      have hcn_gt : p.1 < c' - n := by
        rcases hp_has with ⟨d, hdN, h1, h2⟩
        rcases Finset.mem_image.mp hdN with ⟨k, _, rfl⟩
        have : k ≤ (p.2 + n - 1) / n - 1 := by
          by_contra hgt'; push Not at hgt'
          have : c' ≤ k * n := Nat.mul_le_mul_right n (by omega)
          omega
        have : k * n ≤ c' - n := by
          have hsub : ((p.2 + n - 1) / n - 1) * n = c' - n := by rw [Nat.sub_mul, Nat.one_mul]
          calc k * n ≤ ((p.2 + n - 1) / n - 1) * n := Nat.mul_le_mul_right n this
            _ = c' - n := hsub
        omega
      have hcn_N : c' - n ∈ Nset := Finset.mem_image.mpr ⟨(p.2 + n - 1) / n - 1, Finset.mem_range.mpr (by omega),
        by rw [Nat.sub_mul, Nat.one_mul]⟩
      exact List.mem_filter.mpr ⟨(Finset.mem_sort _).mpr hcn_N, by simp [hcn_gt, hc'_prev]⟩
    have hge1 : c' - n ≤ mid.getLast hmid_ne := by
      have hdrop := List.dropLast_append_getLast hmid_ne
      have hmem' : c' - n ∈ mid.dropLast ++ [mid.getLast hmid_ne] := hdrop.symm ▸ hcn_mem
      rcases List.mem_append.mp hmem' with h1 | h2
      · have hpw' : (mid.dropLast ++ [mid.getLast hmid_ne]).Pairwise (· < ·) := by rw [hdrop]; exact hmid_pw
        exact ((List.pairwise_append.mp hpw').2.2 (c' - n) h1 (mid.getLast hmid_ne) List.mem_cons_self).le
      · exact (List.mem_singleton.mp h2).le
    have hle1 : mid.getLast hmid_ne ≤ c' - n := by
      rcases Finset.mem_image.mp hdL_in.1 with ⟨k, _, hk⟩
      have : k ≤ (p.2 + n - 1) / n - 1 := by
        by_contra hgt'; push Not at hgt'
        have : c' ≤ k * n := Nat.mul_le_mul_right n (by omega)
        omega
      have hsub : ((p.2 + n - 1) / n - 1) * n = c' - n := by rw [Nat.sub_mul, Nat.one_mul]
      calc mid.getLast hmid_ne = k * n := hk.symm
        _ ≤ ((p.2 + n - 1) / n - 1) * n := Nat.mul_le_mul_right n this
        _ = c' - n := hsub
    omega
  have hy_lin_left : (y.toFun p.1 ≤ y.toFun (c + n) → y.toFun c ≤ y.toFun p.1) ∧
      (y.toFun (c + n) ≤ y.toFun p.1 → y.toFun p.1 ≤ y.toFun c) := by
    set k₀ := p.1 / n
    have hfull : y.toFun (c + n) - y.toFun c = x.toFun (k₀ + 1) - x.toFun k₀ := by
      have h1 := stretchFun_val_diff hn0 x.toFun k₀ n le_rfl
      rw [div_self hnR.ne', one_mul] at h1
      exact h1
    have hpart : y.toFun p.1 - y.toFun c = ((p.1 - c : ℕ) : ℝ) / (n : ℝ) * (x.toFun (k₀ + 1) - x.toFun k₀) := by
      have h1 := stretchFun_val_diff hn0 x.toFun k₀ (p.1 - c) (by omega)
      rwa [Nat.add_sub_cancel' hc_le] at h1
    have hpos_r : (0 : ℝ) < (((n - (p.1 - c) : ℕ) : ℝ)) / (n : ℝ) := by
      have : 0 < n - (p.1 - c) := by omega
      positivity
    have hnn_l : (0 : ℝ) ≤ (((p.1 - c : ℕ) : ℝ)) / (n : ℝ) := by positivity
    have hsub : y.toFun (c + n) - y.toFun p.1 = ((((n - (p.1 - c) : ℕ) : ℝ)) / (n : ℝ)) * (x.toFun (k₀ + 1) - x.toFun k₀) := by
      rw [Nat.cast_sub (by omega), sub_div, div_self hnR.ne', sub_mul, one_mul]
      linarith
    constructor
    · intro hle
      have hx_nn : 0 ≤ x.toFun (k₀ + 1) - x.toFun k₀ := by
        have : 0 ≤ ((((n - (p.1 - c) : ℕ) : ℝ)) / (n : ℝ)) * (x.toFun (k₀ + 1) - x.toFun k₀) := by linarith
        exact nonneg_of_mul_nonneg_right this hpos_r
      have : 0 ≤ (((p.1 - c : ℕ) : ℝ) / (n : ℝ)) * (x.toFun (k₀ + 1) - x.toFun k₀) := mul_nonneg hnn_l hx_nn
      linarith
    · intro hge
      have hx_np : x.toFun (k₀ + 1) - x.toFun k₀ ≤ 0 := by
        have : ((((n - (p.1 - c) : ℕ) : ℝ)) / (n : ℝ)) * (x.toFun (k₀ + 1) - x.toFun k₀) ≤ 0 := by linarith
        exact nonpos_of_mul_nonpos_right this hpos_r
      have : (((p.1 - c : ℕ) : ℝ) / (n : ℝ)) * (x.toFun (k₀ + 1) - x.toFun k₀) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hnn_l hx_np
      linarith
  have hy_lin_right : (y.toFun (c' - n) ≤ y.toFun p.2 → y.toFun p.2 ≤ y.toFun c') ∧
      (y.toFun p.2 ≤ y.toFun (c' - n) → y.toFun c' ≤ y.toFun p.2) := by
    have hk_pos : 1 ≤ (p.2 + n - 1) / n := (Nat.le_div_iff_mul_le hn0).mpr (by omega)
    set k₁ := (p.2 + n - 1) / n - 1
    have hc'_prev_eq : k₁ * n = c' - n := by dsimp [k₁, c']; rw [Nat.sub_mul, Nat.one_mul]
    have hc'_eq : (k₁ + 1) * n = c' := by dsimp [k₁, c']; rw [Nat.sub_add_cancel hk_pos]
    have hpart : y.toFun p.2 - y.toFun (k₁ * n) =
        ((p.2 - k₁ * n : ℕ) : ℝ) / (n : ℝ) * (x.toFun (k₁ + 1) - x.toFun k₁) := by
      have h1 := stretchFun_val_diff hn0 x.toFun k₁ (p.2 - k₁ * n) (by omega)
      rwa [Nat.add_sub_cancel' (by omega)] at h1
    have hfull' : y.toFun c' - y.toFun (k₁ * n) = x.toFun (k₁ + 1) - x.toFun k₁ := by
      have h1 := stretchFun_val_diff hn0 x.toFun k₁ n le_rfl
      have hkn_n : k₁ * n + n = c' := by rw [← hc'_eq]; ring
      rw [hkn_n, div_self hnR.ne', one_mul] at h1
      exact h1
    have hpos_r : (0 : ℝ) < (((p.2 - k₁ * n : ℕ) : ℝ)) / (n : ℝ) := by
      have : 0 < p.2 - k₁ * n := by omega
      positivity
    have hle_r : (((p.2 - k₁ * n : ℕ) : ℝ)) / (n : ℝ) ≤ 1 := by
      rw [div_le_one hnR]; exact_mod_cast (show p.2 - k₁ * n ≤ n by omega)
    rw [← hc'_prev_eq]
    constructor
    · intro hle
      have hx_nn : 0 ≤ x.toFun (k₁ + 1) - x.toFun k₁ := by
        have : 0 ≤ (((p.2 - k₁ * n : ℕ) : ℝ) / (n : ℝ)) * (x.toFun (k₁ + 1) - x.toFun k₁) := by linarith
        exact nonneg_of_mul_nonneg_right this hpos_r
      have hmul : (((p.2 - k₁ * n : ℕ) : ℝ) / (n : ℝ)) * (x.toFun (k₁ + 1) - x.toFun k₁) ≤
          1 * (x.toFun (k₁ + 1) - x.toFun k₁) := mul_le_mul_of_nonneg_right hle_r hx_nn
      linarith
    · intro hge
      have hx_np : x.toFun (k₁ + 1) - x.toFun k₁ ≤ 0 := by
        have : (((p.2 - k₁ * n : ℕ) : ℝ) / (n : ℝ)) * (x.toFun (k₁ + 1) - x.toFun k₁) ≤ 0 := by linarith
        exact nonpos_of_mul_nonpos_right this hpos_r
      have hmul : 1 * (x.toFun (k₁ + 1) - x.toFun k₁) ≤
          (((p.2 - k₁ * n : ℕ) : ℝ) / (n : ℝ)) * (x.toFun (k₁ + 1) - x.toFun k₁) :=
        mul_le_mul_of_nonpos_right hle_r hx_np
      linarith
  have hord : (y.toFun c ≤ y.toFun p.1 ∧ y.toFun p.1 ≤ y.toFun (mid.head hmid_ne) ∧
        y.toFun (mid.head hmid_ne) ≤ y.toFun p.2 ∧ y.toFun p.1 ≤ y.toFun (mid.getLast hmid_ne) ∧
        y.toFun (mid.getLast hmid_ne) ≤ y.toFun p.2 ∧ y.toFun p.2 ≤ y.toFun c') ∨
      (y.toFun c' ≤ y.toFun p.2 ∧ y.toFun p.2 ≤ y.toFun (mid.head hmid_ne) ∧
        y.toFun (mid.head hmid_ne) ≤ y.toFun p.1 ∧ y.toFun p.2 ≤ y.toFun (mid.getLast hmid_ne) ∧
        y.toFun (mid.getLast hmid_ne) ≤ y.toFun p.1 ∧ y.toFun p.1 ≤ y.toFun c) := by
    have hb1 := hA'_between (mid.head hmid_ne) hd1_in.1 hd1_in.2.1 hd1_in.2.2
    have hbL := hA'_between (mid.getLast hmid_ne) hdL_in.1 hdL_in.2.1 hdL_in.2.2
    rcases le_total (y.toFun p.1) (y.toFun p.2) with h12 | h21
    · left
      have h1 : y.toFun p.1 ≤ y.toFun (mid.head hmid_ne) ∧ y.toFun (mid.head hmid_ne) ≤ y.toFun p.2 := by
        rcases hb1 with h | h; exact h; exact ⟨by linarith, by linarith⟩
      have hL : y.toFun p.1 ≤ y.toFun (mid.getLast hmid_ne) ∧ y.toFun (mid.getLast hmid_ne) ≤ y.toFun p.2 := by
        rcases hbL with h | h; exact h; exact ⟨by linarith, by linarith⟩
      refine ⟨hy_lin_left.1 (hd1_eq ▸ h1.1), h1.1, h1.2, hL.1, hL.2, hy_lin_right.1 (hdL_eq ▸ hL.2)⟩
    · right
      have h1 : y.toFun p.2 ≤ y.toFun (mid.head hmid_ne) ∧ y.toFun (mid.head hmid_ne) ≤ y.toFun p.1 := by
        rcases hb1 with h | h; exact ⟨by linarith, by linarith⟩; exact h
      have hL : y.toFun p.2 ≤ y.toFun (mid.getLast hmid_ne) ∧ y.toFun (mid.getLast hmid_ne) ≤ y.toFun p.1 := by
        rcases hbL with h | h; exact ⟨by linarith, by linarith⟩; exact h
      refine ⟨hy_lin_right.2 (hdL_eq ▸ hL.1), h1.1, h1.2, hL.1, hL.2, hy_lin_left.2 (hd1_eq ▸ h1.2)⟩
  unfold varSqFinset
  rw [hsort_p, hsort_c]
  exact lemma_2_7_p2 y.toFun mid hmid_ne hord

lemma giesy_james_step_2b {m n : ℕ} (hm : 0 < m) (hn0 : 0 < n) {ε : ℝ}
    (x : James) (hx_supp : ∀ j ≥ 2 * m, x.toFun j = 0)
    (hgap_x : ‖x‖ ^ 2 - varSqList x.toFun (List.range (2 * m + 1)) ≤ ε)
    (A : Finset ℕ) (hAle : ∀ a ∈ A, a ≤ 2 * (m * n)) (hA0 : 0 ∈ A) (hAlast : 2 * (m * n) ∈ A) :
    let y : James := stretch hn0 x hx_supp
    let Nset : Finset ℕ := (Finset.range (2 * m + 1)).image (· * n)
    varSqFinset y.toFun A - varSqFinset y.toFun (A ∪ Nset) ≤ 2 * ε := by
  classical
  intro y Nset
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  have hNset_sub : ∀ d ∈ Nset, d ≤ 2 * (m * n) := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨k, hk, rfl⟩
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    calc k * n ≤ (2 * m) * n := Nat.mul_le_mul_right n this
      _ = 2 * (m * n) := by ring
  have hNset_sort : Nset.sort (· ≤ ·) = (List.range (2 * m + 1)).map (· * n) := by
    have hpw : ((List.range (2 * m + 1)).map (· * n)).Pairwise (· < ·) := by
      rw [List.pairwise_map]
      exact List.pairwise_lt_range.imp fun h => Nat.mul_lt_mul_of_pos_right h hn0
    have hperm : (Nset.sort (· ≤ ·)).Perm ((List.range (2 * m + 1)).map (· * n)) := by
      refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (hpw.imp ne_of_lt)).mpr fun u => ?_
      simp [Nset]
    exact hperm.eq_of_pairwise (fun _ _ _ _ a b => le_antisymm a b) (Finset.pairwise_sort _ _) (hpw.imp le_of_lt)
  have hvar_y_Nset : varSqFinset y.toFun Nset = varSqList x.toFun (List.range (2 * m + 1)) := by
    unfold varSqFinset
    rw [hNset_sort]
    exact varSqList_map x.toFun y.toFun (· * n) (List.range (2 * m + 1)) fun k _ => stretchFun_mul hn0 x.toFun k
  let cands : Finset (Finset ℕ) := (A ∪ Nset).powerset.filter fun S => A ⊆ S
  have hcands_ne : cands.Nonempty := ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.subset_union_left, subset_rfl⟩⟩
  rcases Finset.exists_max_image cands (varSqFinset y.toFun) hcands_ne with ⟨A', hA'mem, hA'max⟩
  have hA'_sub : A' ⊆ A ∪ Nset := Finset.mem_powerset.mp (Finset.mem_filter.mp hA'mem).1
  have hA_sub_A' : A ⊆ A' := (Finset.mem_filter.mp hA'mem).2
  have hA'union : A' ∪ Nset = A ∪ Nset := by
    ext u; simp only [Finset.mem_union]
    constructor
    · rintro (h | h)
      · exact Finset.mem_union.mp (hA'_sub h)
      · right; exact h
    · rintro (h | h)
      · left; exact hA_sub_A' h
      · right; exact h
  have hA_le_A' : varSqFinset y.toFun A ≤ varSqFinset y.toFun A' :=
    hA'max A (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.subset_union_left, subset_rfl⟩)
  have hA'0 : 0 ∈ A' := hA_sub_A' hA0
  have hA'last : 2 * (m * n) ∈ A' := hA_sub_A' hAlast
  have hA'le : ∀ a ∈ A', a ≤ 2 * (m * n) := fun a ha => by
    rcases Finset.mem_union.mp (hA'_sub ha) with h1 | h2
    · exact hAle a h1
    · exact hNset_sub a h2
  have hA'_between : ∀ p ∈ consecPairs (A'.sort (· ≤ ·)), ∀ d ∈ Nset, p.1 < d → d < p.2 →
      (y.toFun p.1 ≤ y.toFun d ∧ y.toFun d ≤ y.toFun p.2) ∨
      (y.toFun p.2 ≤ y.toFun d ∧ y.toFun d ≤ y.toFun p.1) := by
    intro p hp d hd h1 h2
    have hins_mem : insert d A' ∈ cands := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hA_sub_A'.trans (Finset.subset_insert d A')⟩
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact Finset.mem_union_right _ hd
      · exact hA'_sub hu'
    have hmax_le := hA'max (insert d A') hins_mem
    have hdiff_ins : varSqFinset y.toFun (insert d A') - varSqFinset y.toFun A' =
        (y.toFun d - y.toFun p.1) ^ 2 + (y.toFun p.2 - y.toFun d) ^ 2 - (y.toFun p.2 - y.toFun p.1) ^ 2 := by
      rcases consecPairs_split (A'.sort (· ≤ ·)) p hp with ⟨L₁, L₂, hL⟩
      have hpw : (L₁ ++ p.1 :: p.2 :: L₂).Pairwise (· < ·) := hL ▸ sort_pairwise_lt A'
      have hpw_ins : (L₁ ++ p.1 :: d :: p.2 :: L₂).Pairwise (· < ·) := by
        rw [List.pairwise_append] at hpw ⊢
        have hp12 := List.pairwise_cons.mp hpw.2.1
        have hp2 := List.pairwise_cons.mp hp12.2
        refine ⟨hpw.1, List.pairwise_cons.mpr ⟨fun u hu => ?_, List.pairwise_cons.mpr ⟨fun u hu => ?_, hp12.2⟩⟩, fun a ha b hb => ?_⟩
        · rcases List.mem_cons.mp hu with rfl | hu'
          · exact h1
          · exact hp12.1 u hu'
        · rcases List.mem_cons.mp hu with rfl | hu'
          · exact h2
          · exact h2.trans (hp2.1 u hu')
        · rcases List.mem_cons.mp hb with rfl | hb'
          · exact hpw.2.2 a ha p.1 List.mem_cons_self
          · rcases List.mem_cons.mp hb' with rfl | hb''
            · exact (hpw.2.2 a ha p.1 List.mem_cons_self).trans h1
            · exact hpw.2.2 a ha b (List.mem_cons_of_mem p.1 hb'')
      have hsort_ins : (insert d A').sort (· ≤ ·) = L₁ ++ p.1 :: d :: p.2 :: L₂ := by
        have hperm : ((insert d A').sort (· ≤ ·)).Perm (L₁ ++ p.1 :: d :: p.2 :: L₂) := by
          refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (hpw_ins.imp ne_of_lt)).mpr fun u => ?_
          rw [Finset.mem_sort, Finset.mem_insert]
          have hmemA' : u ∈ A' ↔ u ∈ L₁ ++ p.1 :: p.2 :: L₂ := by rw [← hL, Finset.mem_sort]
          rw [hmemA']
          simp only [List.mem_append, List.mem_cons]
          tauto
        exact hperm.eq_of_pairwise (fun _ _ _ _ a b => le_antisymm a b) (Finset.pairwise_sort _ _) (hpw_ins.imp le_of_lt)
      unfold varSqFinset
      rw [hsort_ins, hL, varSqList_append_cons y.toFun L₁ p.1 (d :: p.2 :: L₂),
        varSqList_append_cons y.toFun L₁ p.1 (p.2 :: L₂)]
      simp only [varSqList]
      ring
    have hnonpos : (y.toFun d - y.toFun p.1) ^ 2 + (y.toFun p.2 - y.toFun d) ^ 2 - (y.toFun p.2 - y.toFun p.1) ^ 2 ≤ 0 := by
      linarith
    have hprod : 0 ≤ (y.toFun d - y.toFun p.1) * (y.toFun p.2 - y.toFun d) := by nlinarith
    rcases lt_trichotomy (y.toFun p.1) (y.toFun d) with hlt | heq | hgt
    · left; exact ⟨hlt.le, by nlinarith⟩
    · rcases le_total (y.toFun d) (y.toFun p.2) with h | h
      · left; exact ⟨heq.le, h⟩
      · right; exact ⟨h, heq.ge⟩
    · right; exact ⟨by nlinarith, hgt.le⟩
  rw [← hA'union]
  have hsplit_A' : varSqFinset y.toFun (A' ∪ Nset) =
      ((consecPairs (A'.sort (· ≤ ·))).map fun p =>
        varSqFinset y.toFun ((A' ∪ Nset).filter fun d => p.1 ≤ d ∧ d ≤ p.2)).sum :=
    varSqFinset_union_split y.toFun A' (A' ∪ Nset) Finset.subset_union_left
      (fun _ _ _ _ _ => trivial)
      (fun b _ => ⟨0, hA'0, Nat.zero_le b⟩)
      (fun b hb => ⟨2 * (m * n), hA'last, by
        rcases Finset.mem_union.mp hb with h1 | h2
        · exact hA'le b h1
        · exact hNset_sub b h2⟩)
  have hdiff_sum : varSqFinset y.toFun A' - varSqFinset y.toFun (A' ∪ Nset) =
      ((consecPairs (A'.sort (· ≤ ·))).map fun p =>
        (y.toFun p.2 - y.toFun p.1) ^ 2 -
          varSqFinset y.toFun ((A' ∪ Nset).filter fun d => p.1 ≤ d ∧ d ≤ p.2)).sum := by
    rw [hsplit_A', show varSqFinset y.toFun A' = ((consecPairs (A'.sort (· ≤ ·))).map fun p => (y.toFun p.2 - y.toFun p.1) ^ 2).sum from
      varSqList_eq_sum_consec y.toFun (A'.sort (· ≤ ·)), list_map_sum_sub]
  let hasN (p : ℕ × ℕ) : Bool := decide (∃ d ∈ Nset, p.1 < d ∧ d < p.2)
  let activePairs : List (ℕ × ℕ) := (consecPairs (A'.sort (· ≤ ·))).filter hasN
  have hzero_inactive : ∀ p ∈ consecPairs (A'.sort (· ≤ ·)), hasN p = false →
      (y.toFun p.2 - y.toFun p.1) ^ 2 -
        varSqFinset y.toFun ((A' ∪ Nset).filter fun d => p.1 ≤ d ∧ d ≤ p.2) = 0 := by
    intro p hp hfalse
    have hnone : ∀ d ∈ Nset, ¬(p.1 < d ∧ d < p.2) := by simpa [hasN] using hfalse
    have hlt : p.1 < p.2 := consecPairs_lt _ (sort_pairwise_lt A') p hp
    have hnoA' : ∀ u ∈ A', ¬(p.1 < u ∧ u < p.2) := fun u hu =>
      consecPairs_no_between (A'.sort (· ≤ ·)) (sort_pairwise_lt A') p hp u ((Finset.mem_sort _).mpr hu)
    have hfilt_pair : ((A' ∪ Nset).filter fun d => p.1 ≤ d ∧ d ≤ p.2) = {p.1, p.2} := by
      ext d; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hdA | hdN, h1', h2'⟩
        · by_cases he1 : d = p.1
          · left; exact he1
          · by_cases he2 : d = p.2
            · right; exact he2
            · exact absurd ⟨by omega, by omega⟩ (hnoA' d hdA)
        · by_cases he1 : d = p.1
          · left; exact he1
          · by_cases he2 : d = p.2
            · right; exact he2
            · exact absurd ⟨by omega, by omega⟩ (hnone d hdN)
      · rintro (rfl | rfl)
        · exact ⟨Or.inl ((Finset.mem_sort _).mp (consecPairs_mem _ p hp).1), le_rfl, hlt.le⟩
        · exact ⟨Or.inl ((Finset.mem_sort _).mp (consecPairs_mem _ p hp).2), hlt.le, le_rfl⟩
    rw [hfilt_pair]
    have hpw2 : ([p.1, p.2]).Pairwise (· < ·) := by simp [hlt]
    have htf2 : ([p.1, p.2] : List ℕ).toFinset = {p.1, p.2} := by ext u; simp
    rw [← htf2, ← varSqList_eq_varSqFinset _ _ hpw2]
    simp [varSqList]
  have hsum_active : varSqFinset y.toFun A' - varSqFinset y.toFun (A' ∪ Nset) =
      (activePairs.map fun p =>
        (y.toFun p.2 - y.toFun p.1) ^ 2 -
          varSqFinset y.toFun ((A' ∪ Nset).filter fun d => p.1 ≤ d ∧ d ≤ p.2)).sum := by
    rw [hdiff_sum]
    exact list_map_sum_filter_eq (consecPairs (A'.sort (· ≤ ·))) hasN _ hzero_inactive
  let expandPair (p : ℕ × ℕ) : ℕ × ℕ := ((p.1 / n) * n, ((p.2 + n - 1) / n) * n)
  have hexpand_props : ∀ p ∈ activePairs,
      let q := expandPair p
      q.1 ∈ Nset.sort (· ≤ ·) ∧ q.2 ∈ Nset.sort (· ≤ ·) ∧ q.1 < q.2 ∧
      (y.toFun p.2 - y.toFun p.1) ^ 2 -
        varSqFinset y.toFun ((A' ∪ Nset).filter fun d => p.1 ≤ d ∧ d ≤ p.2) ≤
      (y.toFun q.2 - y.toFun q.1) ^ 2 -
        varSqList y.toFun ((Nset.sort (· ≤ ·)).filter fun d => decide (q.1 ≤ d ∧ d ≤ q.2)) := fun p hp =>
    giesy_james_expand_pair hm hn0 x hx_supp A' hA'le p (List.mem_filter.mp hp).1
      (by have h := (List.mem_filter.mp hp).2; simp only [hasN, decide_eq_true_eq] at h; exact h) (hA'_between p (List.mem_filter.mp hp).1)
  let ivs := activePairs.map expandPair
  have hivs_step2 : ∀ i (hi : i + 2 < ivs.length), ivs[i].2 ≤ ivs[i + 2].1 := by
    intro i hi
    have hi' : i + 2 < activePairs.length := by simpa [ivs] using hi
    have hpw_act : activePairs.Pairwise (fun p q => p.2 ≤ q.1) :=
      (consecPairs_pairwise (A'.sort (· ≤ ·)) (sort_pairwise_lt A')).sublist List.filter_sublist
    have hp01 : activePairs[i].2 ≤ activePairs[i + 1].1 :=
      List.pairwise_iff_getElem.mp hpw_act i (i + 1) (by omega) (by omega) (by omega)
    have hp12 : activePairs[i + 1].2 ≤ activePairs[i + 2].1 :=
      List.pairwise_iff_getElem.mp hpw_act (i + 1) (i + 2) (by omega) (by omega) (by omega)
    have hhas1 : ∃ d ∈ Nset, activePairs[i + 1].1 < d ∧ d < activePairs[i + 1].2 := by
      have hmem : activePairs[i + 1] ∈ activePairs := List.getElem_mem (by omega)
      simpa [hasN] using (List.mem_filter.mp hmem).2
    rcases hhas1 with ⟨d, hdN, hd1, hd2⟩
    rcases Finset.mem_image.mp hdN with ⟨k, _, rfl⟩
    simp only [ivs, List.getElem_map, expandPair]
    have hleft : (activePairs[i].2 + n - 1) / n ≤ k := by
      have : activePairs[i].2 + n - 1 < (k + 1) * n := by rw [Nat.add_mul, Nat.one_mul]; omega
      exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hn0).mpr this)
    have hright : k ≤ activePairs[i + 2].1 / n :=
      (Nat.le_div_iff_mul_le hn0).mpr (by omega)
    exact Nat.mul_le_mul_right n (hleft.trans hright)
  have hbound_sub : ∀ sub : List (ℕ × ℕ), sub.Sublist ivs → sub.Pairwise (fun p q => p.2 ≤ q.1) →
      (sub.map fun q => (y.toFun q.2 - y.toFun q.1) ^ 2 -
        varSqList y.toFun ((Nset.sort (· ≤ ·)).filter fun d => decide (q.1 ≤ d ∧ d ≤ q.2))).sum ≤ ε := by
    intro sub hsub hpw_sub
    have hmem_sub : ∀ q ∈ sub, q.1 ∈ Nset.sort (· ≤ ·) ∧ q.2 ∈ Nset.sort (· ≤ ·) ∧ q.1 < q.2 := by
      intro q hq
      rcases List.mem_map.mp (hsub.subset hq) with ⟨p, hp, rfl⟩
      have h := hexpand_props p hp
      exact ⟨h.1, h.2.1, h.2.2.1⟩
    rcases varSqList_disjoint_shortcuts y.toFun (Nset.sort (· ≤ ·)) (sort_pairwise_lt Nset) sub hmem_sub hpw_sub with
      ⟨N', hN'pw, _, hdiff⟩
    rw [← hdiff]
    have h1 : varSqList y.toFun N' ≤ ‖y‖ ^ 2 := varSqList_le_norm_sq y N' hN'pw
    have h2 : ‖y‖ = ‖x‖ := norm_stretch hn0 x hx_supp
    have h3 : varSqList y.toFun (Nset.sort (· ≤ ·)) = varSqList x.toFun (List.range (2 * m + 1)) := hvar_y_Nset
    rw [h2] at h1
    linarith
  have hivs_le : ∀ q ∈ ivs, q.1 ≤ q.2 := by
    intro q hq
    rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
    exact (hexpand_props p hp).2.2.1.le
  have heven_le := hbound_sub (evenSublist ivs) (evenSublist_sublist ivs)
    (evenSublist_pairwise_step2_pairs ivs hivs_le hivs_step2)
  have hodd_le := hbound_sub (oddSublist ivs) (oddSublist_sublist ivs)
    (oddSublist_pairwise_step2_pairs ivs hivs_le hivs_step2)
  have hact_le_ivs : varSqFinset y.toFun A' - varSqFinset y.toFun (A' ∪ Nset) ≤
      (ivs.map fun q => (y.toFun q.2 - y.toFun q.1) ^ 2 -
        varSqList y.toFun ((Nset.sort (· ≤ ·)).filter fun d => decide (q.1 ≤ d ∧ d ≤ q.2))).sum := by
    rw [hsum_active]
    dsimp only [ivs]
    rw [List.map_map]
    exact list_map_sum_le activePairs _ _ fun p hp => (hexpand_props p hp).2.2.2
  have hsplit_eo := sum_even_add_odd (ivs.map fun q => (y.toFun q.2 - y.toFun q.1) ^ 2 -
    varSqList y.toFun ((Nset.sort (· ≤ ·)).filter fun d => decide (q.1 ≤ d ∧ d ≤ q.2)))
  rw [evenSublist_map, oddSublist_map] at hsplit_eo
  linarith

lemma giesy_james_step {m n : ℕ} (hm : 0 < m) (hn : 2 ≤ n) (heven : 2 ∣ n)
    {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε)
    (x : James) (hx_supp : ∀ j ≥ 2 * m, x.toFun j = 0)
    (hstep_x : ∀ j < 2 * m, (x.toFun (j + 1) - x.toFun j) ^ 2 ≤ γ / (2 * m : ℝ))
    (hgap_x : ‖x‖ ^ 2 - varSqList x.toFun (List.range (2 * m + 1)) ≤ ε) :
    let hn0 : 0 < n := by omega
    let hmn : 0 < m * n := Nat.mul_pos hm hn0
    let y : James := stretch hn0 x hx_supp
    let z : James := Real.sqrt γ • spiky hmn
    let w : James := y + z
    (∀ j ≥ 2 * (m * n), w.toFun j = 0) ∧
    (∀ j < 2 * (m * n),
      (w.toFun (j + 1) - w.toFun j) ^ 2 ≤
        (γ * (1 + 1 / Real.sqrt (n : ℝ)) ^ 2) / (2 * (m * n) : ℝ)) ∧
    ‖w‖ ^ 2 - varSqList w.toFun (List.range (2 * (m * n) + 1)) ≤
      2 * ε + 2 * γ / Real.sqrt (n : ℝ) := by
  intro hn0 hmn y z w
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h2mnR : (0 : ℝ) < (2 * (m * n) : ℝ) := by positivity
  have hsqrt_n : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR
  have hy_supp : ∀ j ≥ 2 * (m * n), y.toFun j = 0 := by
    intro j hj
    have hq : 2 * m ≤ j / n := (Nat.le_div_iff_mul_le hn0).mpr (by linarith [show (2 * m) * n = 2 * (m * n) by ring])
    change stretchFun n x.toFun j = 0
    simp only [stretchFun, if_neg hn0.ne', hx_supp (j / n) hq, hx_supp (j / n + 1) (by omega),
      mul_zero, add_zero]
  have hz_supp : ∀ j ≥ 2 * (m * n), z.toFun j = 0 := by
    intro j hj
    change Real.sqrt γ * spikyFun (m * n) j = 0
    rw [spikyFun_supp (m * n) j hj, mul_zero]
  have hw_supp : ∀ j ≥ 2 * (m * n), w.toFun j = 0 := fun j hj => by
    change y.toFun j + z.toFun j = 0
    rw [hy_supp j hj, hz_supp j hj, add_zero]
  -- Bound on single step of z
  have hz_step : ∀ {a b : ℕ}, a ≤ b → b ≤ 2 * (m * n) →
      (z.toFun b - z.toFun a) ^ 2 = if (b - a) % 2 = 1 then γ / (2 * (m * n) : ℝ) else 0 := by
    intro a b hab hb
    change (Real.sqrt γ * spikyFun (m * n) b - Real.sqrt γ * spikyFun (m * n) a) ^ 2 = _
    rw [← mul_sub, mul_pow, Real.sq_sqrt hγ.le, spikyFun_pair_sq hmn hab hb]
    split_ifs
    · simp [Nat.cast_mul]; ring
    · simp
  have hz_abs_le : ∀ {a b : ℕ}, a ≤ b → b ≤ 2 * (m * n) →
      |z.toFun b - z.toFun a| ≤ Real.sqrt (γ / (2 * (m * n) : ℝ)) := by
    intro a b hab hb
    rw [Real.le_sqrt (abs_nonneg _) (by positivity), sq_abs, hz_step hab hb]
    split_ifs
    · exact le_rfl
    · positivity
  -- Single step bound for w
  have hw_step : ∀ j < 2 * (m * n),
      (w.toFun (j + 1) - w.toFun j) ^ 2 ≤
        (γ * (1 + 1 / Real.sqrt (n : ℝ)) ^ 2) / (2 * (m * n) : ℝ) := by
    intro j hj
    have h1 := stretch_step_bound hm hn0 hγ.le x.toFun hstep_x j hj
    have h2 := hz_abs_le (a := j) (b := j + 1) (by omega) (by omega)
    have htri : |w.toFun (j + 1) - w.toFun j| ≤
        |y.toFun (j + 1) - y.toFun j| + |z.toFun (j + 1) - z.toFun j| := by
      have : w.toFun (j + 1) - w.toFun j = (y.toFun (j + 1) - y.toFun j) + (z.toFun (j + 1) - z.toFun j) := by
        change (y.toFun (j + 1) + z.toFun (j + 1)) - (y.toFun j + z.toFun j) = _; ring
      rw [this]; exact abs_add_le _ _
    have hrhs_eq : (1 / (n : ℝ)) * Real.sqrt (γ / (2 * m : ℝ)) + Real.sqrt (γ / (2 * (m * n) : ℝ)) =
        (1 + 1 / Real.sqrt (n : ℝ)) * Real.sqrt (γ / (2 * (m * n) : ℝ)) := by
      have h1 : Real.sqrt (γ / (2 * m : ℝ)) = Real.sqrt (n : ℝ) * Real.sqrt (γ / (2 * (m * n) : ℝ)) := by
        rw [← Real.sqrt_mul hnR.le]; congr 1; field_simp
      rw [h1]
      have h1n : (1 / (n : ℝ)) * Real.sqrt (n : ℝ) = 1 / Real.sqrt (n : ℝ) := by
        rw [div_mul_eq_mul_div, one_mul, div_eq_div_iff hnR.ne' hsqrt_n.ne', Real.mul_self_sqrt hnR.le, one_mul]
      rw [← mul_assoc, h1n]; ring
    have habs_le : |w.toFun (j + 1) - w.toFun j| ≤
        (1 + 1 / Real.sqrt (n : ℝ)) * Real.sqrt (γ / (2 * (m * n) : ℝ)) := by
      have h1' : |y.toFun (j + 1) - y.toFun j| ≤ (1 / (n : ℝ)) * Real.sqrt (γ / (2 * m : ℝ)) := h1
      linarith
    have h1nn : (0 : ℝ) ≤ 1 + 1 / Real.sqrt (n : ℝ) := by positivity
    have hmul_nn : 0 ≤ (1 + 1 / Real.sqrt (n : ℝ)) * Real.sqrt (γ / (2 * (m * n) : ℝ)) :=
      mul_nonneg h1nn (Real.sqrt_nonneg _)
    rw [← sq_abs]
    calc |w.toFun (j + 1) - w.toFun j| ^ 2
        ≤ ((1 + 1 / Real.sqrt (n : ℝ)) * Real.sqrt (γ / (2 * (m * n) : ℝ))) ^ 2 :=
          sq_le_sq' (by linarith [abs_nonneg (w.toFun (j + 1) - w.toFun j)]) habs_le
      _ = (1 + 1 / Real.sqrt (n : ℝ)) ^ 2 * (γ / (2 * (m * n) : ℝ)) := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
      _ = (γ * (1 + 1 / Real.sqrt (n : ℝ)) ^ 2) / (2 * (m * n) : ℝ) := by ring
  refine ⟨hw_supp, hw_step, ?_⟩
  -- Main inequality: for every Finset A ⊆ [0, 2mn] with 0 ∈ A, 2mn ∈ A,
  -- varSqFinset w A ≤ varSqList w (List.range (2mn + 1)) + 2ε + 2γ/√n!
  set Nset : Finset ℕ := (Finset.range (2 * m + 1)).image (· * n)
  have hNset_sub : ∀ d ∈ Nset, d ≤ 2 * (m * n) := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨k, hk, rfl⟩
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    calc k * n ≤ (2 * m) * n := Nat.mul_le_mul_right n this
      _ = 2 * (m * n) := by ring
  have hNset_zero : 0 ∈ Nset := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
  have hNset_last : 2 * (m * n) ∈ Nset :=
    Finset.mem_image.mpr ⟨2 * m, Finset.mem_range.mpr (by omega), by ring⟩
  have hNset_sort : Nset.sort (· ≤ ·) = (List.range (2 * m + 1)).map (· * n) := by
    have hpw : ((List.range (2 * m + 1)).map (· * n)).Pairwise (· < ·) := by
      rw [List.pairwise_map]
      exact List.pairwise_lt_range.imp fun h => Nat.mul_lt_mul_of_pos_right h hn0
    have hperm : (Nset.sort (· ≤ ·)).Perm ((List.range (2 * m + 1)).map (· * n)) := by
      refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (hpw.imp ne_of_lt)).mpr fun u => ?_
      simp [Nset]
    exact hperm.eq_of_pairwise (fun _ _ _ _ a b => le_antisymm a b) (Finset.pairwise_sort _ _) (hpw.imp le_of_lt)
  have hvar_y_Nset : varSqFinset y.toFun Nset = varSqList x.toFun (List.range (2 * m + 1)) := by
    unfold varSqFinset
    rw [hNset_sort]
    exact varSqList_map x.toFun y.toFun (· * n) (List.range (2 * m + 1)) fun k _ => stretchFun_mul hn0 x.toFun k
  -- Step 4: varSqList w (range (2mn+1)) = varSqList y (range (2mn+1)) + varSqList z (range (2mn+1))
  have hstep4 : varSqList y.toFun (List.range (2 * (m * n) + 1)) +
      varSqList z.toFun (List.range (2 * (m * n) + 1)) =
      varSqList w.toFun (List.range (2 * (m * n) + 1)) := by
    rw [varSqList_range, varSqList_range, varSqList_range]
    rcases heven with ⟨q, hnq⟩
    have hblock : ∀ k < 2 * m,
        ∑ r ∈ Finset.range n, (y.toFun (k * n + r + 1) - y.toFun (k * n + r)) ^ 2 +
        ∑ r ∈ Finset.range n, (z.toFun (k * n + r + 1) - z.toFun (k * n + r)) ^ 2 =
        ∑ r ∈ Finset.range n, (w.toFun (k * n + r + 1) - w.toFun (k * n + r)) ^ 2 := by
      intro k hk
      set α := (x.toFun (k + 1) - x.toFun k) / (n : ℝ)
      set c := Real.sqrt γ * (1 / Real.sqrt (2 * (m * n) : ℝ))
      have hyr : ∀ r < n, y.toFun (k * n + r + 1) - y.toFun (k * n + r) = α :=
        fun r hr => stretchFun_step hn0 x.toFun k r hr
      have hkn_even : (k * n) % 2 = 0 := by
        rw [hnq, show k * (2 * q) = 2 * (k * q) by ring]; omega
      have hzr_even : ∀ t < q, z.toFun (k * n + (2 * t) + 1) - z.toFun (k * n + (2 * t)) = c := by
        intro t ht
        change Real.sqrt γ * spikyFun (m * n) _ - Real.sqrt γ * spikyFun (m * n) _ = c
        have hlt1 : k * n + (2 * t) + 1 < 2 * (m * n) := by
          have : (k + 1) * n ≤ 2 * m * n := Nat.mul_le_mul_right n (by omega)
          nlinarith
        have hlt2 : k * n + (2 * t) < 2 * (m * n) := by omega
        have hmod1 : (k * n + (2 * t) + 1) % 2 = 1 := by omega
        simp [spikyFun, hlt1, hlt2, hmod1, hkn_even, c]
      have hzr_odd : ∀ t < q, z.toFun (k * n + (2 * t + 1) + 1) - z.toFun (k * n + (2 * t + 1)) = -c := by
        intro t ht
        change Real.sqrt γ * spikyFun (m * n) _ - Real.sqrt γ * spikyFun (m * n) _ = -c
        have hlt1 : k * n + (2 * t + 1) < 2 * (m * n) := by
          have : (k + 1) * n ≤ 2 * m * n := Nat.mul_le_mul_right n (by omega)
          nlinarith
        have hmod1 : (k * n + (2 * t + 1)) % 2 = 1 := by omega
        have hmod2 : ¬((k * n + (2 * t + 1) + 1) % 2 = 1) := by omega
        simp [spikyFun, hlt1, hmod1, hmod2, c]
      have hpair : ∀ (q' : ℕ) (g : ℕ → ℝ), ∑ r ∈ Finset.range (2 * q'), g r =
          ∑ t ∈ Finset.range q', (g (2 * t) + g (2 * t + 1)) := by
        intro q' g
        induction q' with
        | zero => simp
        | succ q' ihq =>
          rw [show 2 * (q' + 1) = 2 * q' + 1 + 1 by omega]
          rw [Finset.sum_range_succ, Finset.sum_range_succ, ihq, Finset.sum_range_succ]
          ring
      have hrng : Finset.range n = Finset.range (2 * q) := by rw [hnq]
      rw [hrng, hpair q, hpair q, hpair q, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      have htq : t < q := Finset.mem_range.mp ht
      have hy1 := hyr (2 * t) (by omega)
      have hy2 := hyr (2 * t + 1) (by omega)
      have hz1 := hzr_even t htq
      have hz2 := hzr_odd t htq
      have hw1 : w.toFun (k * n + (2 * t) + 1) - w.toFun (k * n + (2 * t)) = α + c := by
        change (y.toFun _ + z.toFun _) - (y.toFun _ + z.toFun _) = _; linarith
      have hw2 : w.toFun (k * n + (2 * t + 1) + 1) - w.toFun (k * n + (2 * t + 1)) = α - c := by
        change (y.toFun _ + z.toFun _) - (y.toFun _ + z.toFun _) = _; linarith
      rw [hy1, hy2, hz1, hz2, hw1, hw2]
      ring
    -- Sum hblock over k ∈ Finset.range (2 * m)
    have hsplit_sum : ∀ (g : ℕ → ℝ), ∑ j ∈ Finset.range (2 * (m * n)), g j =
        ∑ k ∈ Finset.range (2 * m), ∑ r ∈ Finset.range n, g (k * n + r) := by
      intro g
      rw [show 2 * (m * n) = (2 * m) * n by ring]
      generalize 2 * m = K
      induction K with
      | zero => simp
      | succ K ihK =>
        rw [Nat.succ_mul, Finset.sum_range_add, ihK, Finset.sum_range_succ]
    rw [hsplit_sum, hsplit_sum, hsplit_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => hblock k (Finset.mem_range.mp hk)
  -- Step 3: for any B with Nset ⊆ B and ∀ a ∈ B, a ≤ 2mn:
  -- varSqFinset y B + varSqFinset z B ≤ varSqList y (range (2mn+1)) + varSqList z (range (2mn+1))
  have hstep3 : ∀ B : Finset ℕ, Nset ⊆ B → (∀ a ∈ B, a ≤ 2 * (m * n)) →
      varSqFinset y.toFun B + varSqFinset z.toFun B ≤
        varSqList y.toFun (List.range (2 * (m * n) + 1)) +
        varSqList z.toFun (List.range (2 * (m * n) + 1)) := by
    intro B hNB hBle
    have hB0 : 0 ∈ B := hNB hNset_zero
    have hBlast : 2 * (m * n) ∈ B := hNB hNset_last
    have hB_sort_ne : B.sort (· ≤ ·) ≠ [] := by
      intro hemp; have := (Finset.mem_sort (· ≤ ·)).mpr hB0; rw [hemp] at this; simp at this
    have hB_head : (B.sort (· ≤ ·)).head? = some 0 := by
      cases h : B.sort (· ≤ ·) with
      | nil => exact absurd h hB_sort_ne
      | cons a rest =>
        simp only [List.head?_cons, Option.some.injEq]
        have h0m : 0 ∈ a :: rest := h ▸ (Finset.mem_sort _).mpr hB0
        rcases List.mem_cons.mp h0m with h0 | h0
        · exact h0.symm
        · have := (List.pairwise_cons.mp (h ▸ sort_pairwise_lt B)).1 0 h0; omega
    have hB_last : (B.sort (· ≤ ·)).getLast? = some (2 * (m * n)) := by
      rw [List.getLast?_eq_some_getLast hB_sort_ne, Option.some.injEq]
      have hdrop := List.dropLast_append_getLast hB_sort_ne
      set lst := (B.sort (· ≤ ·)).getLast hB_sort_ne
      have hlst_le : lst ≤ 2 * (m * n) := hBle lst ((Finset.mem_sort _).mp (List.getLast_mem hB_sort_ne))
      have hmem : 2 * (m * n) ∈ (B.sort (· ≤ ·)).dropLast ++ [lst] := hdrop.symm ▸ (Finset.mem_sort _).mpr hBlast
      rcases List.mem_append.mp hmem with h1 | h2
      · have hpw : ((B.sort (· ≤ ·)).dropLast ++ [lst]).Pairwise (· < ·) := by rw [hdrop]; exact sort_pairwise_lt B
        have := (List.pairwise_append.mp hpw).2.2 (2 * (m * n)) h1 lst List.mem_cons_self
        omega
      · exact (List.mem_singleton.mp h2).symm
    -- Every consecutive pair (a, b) of B.sort lies inside [k*n, (k+1)*n] for k = a / n!
    have hsub_full : ∀ (g : ℕ → ℝ),
        varSqList g (List.range (2 * (m * n) + 1)) =
          ((consecPairs (B.sort (· ≤ ·))).map fun p => varSqList g (List.range' p.1 (p.2 - p.1 + 1))).sum := by
      intro g
      have hR_eq : varSqList g (List.range (2 * (m * n) + 1)) =
          varSqFinset g (Finset.range (2 * (m * n) + 1)) := by
        have htf : (List.range (2 * (m * n) + 1)).toFinset = Finset.range (2 * (m * n) + 1) := by ext u; simp
        rw [← htf, ← varSqList_eq_varSqFinset _ _ List.pairwise_lt_range]
      rw [hR_eq]
      rw [varSqFinset_union_split g B (Finset.range (2 * (m * n) + 1))
        (fun a ha => Finset.mem_range.mpr (Nat.lt_succ_of_le (hBle a ha)))
        (fun _ _ _ _ _ => trivial)
        (fun b _ => ⟨0, hB0, Nat.zero_le b⟩)
        (fun b hb => ⟨2 * (m * n), hBlast, Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)⟩)]
      congr 1
      refine List.map_congr_left fun p hp => ?_
      have hlt : p.1 < p.2 := consecPairs_lt _ (sort_pairwise_lt B) p hp
      have hp2 : p.2 ≤ 2 * (m * n) := hBle p.2 ((Finset.mem_sort _).mp (consecPairs_mem _ p hp).2)
      have htf : (List.range' p.1 (p.2 - p.1 + 1)).toFinset =
          (Finset.range (2 * (m * n) + 1)).filter fun d => p.1 ≤ d ∧ d ≤ p.2 := by
        ext d
        simp only [List.mem_toFinset, List.mem_range', Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨i, hi, rfl⟩; omega
        · intro ⟨_, h1, h2⟩; exact ⟨d - p.1, by omega, by omega⟩
      have hpw_r : (List.range' p.1 (p.2 - p.1 + 1)).Pairwise (· < ·) := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        simp [List.getElem_range', hij]
      rw [← htf, ← varSqList_eq_varSqFinset _ _ hpw_r]
    rw [hsub_full y.toFun, hsub_full z.toFun]
    unfold varSqFinset
    rw [varSqList_eq_sum_consec y.toFun, varSqList_eq_sum_consec z.toFun]
    -- Compare pair by pair!
    rw [list_map_sum_add, list_map_sum_add]
    refine list_map_sum_le (consecPairs (B.sort (· ≤ ·))) _ _ fun p hp => ?_
    have hlt : p.1 < p.2 := consecPairs_lt _ (sort_pairwise_lt B) p hp
    have hp2 : p.2 ≤ 2 * (m * n) := hBle p.2 ((Finset.mem_sort _).mp (consecPairs_mem _ p hp).2)
    -- No multiple of n lies strictly between p.1 and p.2!
    have hno_mult : ∀ d ∈ Nset, ¬(p.1 < d ∧ d < p.2) := fun d hd =>
      consecPairs_no_between (B.sort (· ≤ ·)) (sort_pairwise_lt B) p hp d ((Finset.mem_sort _).mpr (hNB hd))
    set k := p.1 / n
    have hk_lt : k < 2 * m := (Nat.div_lt_iff_lt_mul hn0).mpr (by linarith [show (2 * m) * n = 2 * (m * n) by ring])
    have hp1_ge : k * n ≤ p.1 := by dsimp only [k]; rw [Nat.mul_comm]; exact Nat.mul_div_le p.1 n
    have hp2_le : p.2 ≤ (k + 1) * n := by
      by_contra hgt; push Not at hgt
      have hmemN : (k + 1) * n ∈ Nset := Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr (by omega), rfl⟩
      have hp1_lt : p.1 < (k + 1) * n := by
        rw [Nat.add_mul, Nat.one_mul]; exact Nat.lt_div_mul_add hn0
      exact hno_mult _ hmemN ⟨hp1_lt, hgt⟩
    set ℓ := p.2 - p.1
    have hℓ_pos : 1 ≤ ℓ := by omega
    have hℓ_le : ℓ ≤ n := by
      have : p.2 - p.1 ≤ (k + 1) * n - k * n := by omega
      have : (k + 1) * n - k * n = n := by rw [Nat.add_mul, Nat.one_mul]; omega
      omega
    set d := (x.toFun (k + 1) - x.toFun k) / (n : ℝ)
    have hy_steps : ∀ r < ℓ, y.toFun (p.1 + r + 1) - y.toFun (p.1 + r) = d := by
      intro r hr
      have hq : (p.1 + r) / n = k := by
        have h1 : k * n ≤ p.1 + r := by omega
        have h2 : p.1 + r < (k + 1) * n := by omega
        exact Nat.div_eq_of_lt_le h1 h2
      have hrm : (p.1 + r) % n < n := Nat.mod_lt _ hn0
      have hdm : k * n + (p.1 + r) % n = p.1 + r := by
        rw [← hq, Nat.mul_comm]; exact Nat.div_add_mod _ _
      have hst := stretchFun_step hn0 x.toFun k ((p.1 + r) % n) hrm
      rwa [hdm] at hst
    have hy_total : y.toFun p.2 - y.toFun p.1 = (ℓ : ℝ) * d := by
      have htele : ∀ t ≤ ℓ, y.toFun (p.1 + t) - y.toFun p.1 = (t : ℝ) * d := by
        intro t ht
        induction t with
        | zero => simp
        | succ t iht =>
          have h1 := hy_steps t (by omega)
          have h2 := iht (by omega)
          have : p.1 + (t + 1) = p.1 + t + 1 := by omega
          rw [this]; push_cast; linarith
      have := htele ℓ le_rfl
      rwa [Nat.add_sub_cancel' hlt.le] at this
    have hy_range : varSqList y.toFun (List.range' p.1 (ℓ + 1)) = (ℓ : ℝ) * d ^ 2 := by
      rw [varSqList_range']
      have hcongr : ∑ r ∈ Finset.range ℓ, (y.toFun (p.1 + r + 1) - y.toFun (p.1 + r)) ^ 2 =
          ∑ _r ∈ Finset.range ℓ, d ^ 2 :=
        Finset.sum_congr rfl fun r hr => by rw [hy_steps r (Finset.mem_range.mp hr)]
      rw [hcongr]; simp
    have hz_range : varSqList z.toFun (List.range' p.1 (ℓ + 1)) = (ℓ : ℝ) * (γ / (2 * (m * n) : ℝ)) := by
      rw [varSqList_range']
      have hcongr : ∑ r ∈ Finset.range ℓ, (z.toFun (p.1 + r + 1) - z.toFun (p.1 + r)) ^ 2 =
          ∑ _r ∈ Finset.range ℓ, (γ / (2 * (m * n) : ℝ)) := by
        refine Finset.sum_congr rfl fun r hr => ?_
        have hlt' := Finset.mem_range.mp hr
        rw [hz_step (by omega) (by omega)]
        simp
      rw [hcongr]; simp
    have hd_sq : (n : ℝ) * d ^ 2 ≤ γ / (2 * (m * n) : ℝ) := by
      dsimp only [d]
      rw [div_pow, show (n : ℝ) * ((x.toFun (k + 1) - x.toFun k) ^ 2 / (n : ℝ) ^ 2) =
        (x.toFun (k + 1) - x.toFun k) ^ 2 / (n : ℝ) by field_simp]
      have h1 := hstep_x k hk_lt
      calc (x.toFun (k + 1) - x.toFun k) ^ 2 / (n : ℝ)
          ≤ (γ / (2 * m : ℝ)) / (n : ℝ) := div_le_div_of_nonneg_right h1 hnR.le
        _ = γ / (2 * (m * n) : ℝ) := by field_simp
    rw [hy_total, mul_pow, hy_range, hz_range, hz_step hlt.le hp2]
    set csq := γ / (2 * (m * n) : ℝ)
    have hcsq_nn : 0 ≤ csq := by positivity
    by_cases hℓn : ℓ = n
    · have hmod0 : ¬(ℓ % 2 = 1) := by rw [hℓn]; rcases heven with ⟨q, hq⟩; omega
      rw [if_neg hmod0, hℓn]
      nlinarith [sq_nonneg d]
    · have hℓlt : ℓ ≤ n - 1 := by omega
      have hℓ_le_n : (ℓ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hℓ_le
      have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ_pos
      have hif_le : (if ℓ % 2 = 1 then csq else 0) ≤ csq := by split_ifs <;> linarith
      have hmain : ((ℓ : ℝ) - (ℓ : ℝ) ^ 2) * d ^ 2 + ((ℓ : ℝ) - 1) * csq ≥ 0 := by
        calc ((ℓ : ℝ) - (ℓ : ℝ) ^ 2) * d ^ 2 + ((ℓ : ℝ) - 1) * csq
            ≥ ((ℓ : ℝ) - (ℓ : ℝ) ^ 2) * d ^ 2 + ((ℓ : ℝ) - 1) * ((n : ℝ) * d ^ 2) := by
              nlinarith [sub_nonneg.mpr hℓ1]
          _ = ((ℓ : ℝ) - 1) * ((n : ℝ) - (ℓ : ℝ)) * d ^ 2 := by ring
          _ ≥ 0 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hℓ1) (sub_nonneg.mpr hℓ_le_n)) (sq_nonneg d)
      linarith
  -- Now prove the main bound: for every l : List ℕ with l.Pairwise (· < ·),
  -- varSqList w l ≤ varSqList w (List.range (2mn + 1)) + 2ε + 2γ/√n
  have hnorm_w_le : ‖w‖ ^ 2 ≤ varSqList w.toFun (List.range (2 * (m * n) + 1)) + 2 * ε + 2 * γ / Real.sqrt (n : ℝ) := by
    have hrhs_nn : 0 ≤ varSqList w.toFun (List.range (2 * (m * n) + 1)) + 2 * ε + 2 * γ / Real.sqrt (n : ℝ) := by
      have := varSqList_nonneg w.toFun (List.range (2 * (m * n) + 1))
      positivity
    have hsqrt_le : ‖w‖ ≤ Real.sqrt (varSqList w.toFun (List.range (2 * (m * n) + 1)) + 2 * ε + 2 * γ / Real.sqrt (n : ℝ)) := by
      refine (norm_le_iff_varSqList (Real.sqrt_nonneg _)).mpr fun l hl => ?_
      rw [Real.sq_sqrt hrhs_nn]
      -- Step 0: replace l by a Finset A ⊆ range (2mn+1) with 0 ∈ A, 2mn ∈ A and varSqList w l ≤ varSqFinset w A
      have hA_ex : ∃ A : Finset ℕ, (∀ a ∈ A, a ≤ 2 * (m * n)) ∧ 0 ∈ A ∧ 2 * (m * n) ∈ A ∧
          varSqList w.toFun l ≤ varSqFinset w.toFun A := by
        -- First clamp elements ≥ 2mn to 2mn (same as in MonotoneInterp.norm_eq)
        let u_lt := l.filter (fun a => decide (a < 2 * (m * n)))
        let u_ge := l.filter (fun a => decide (2 * (m * n) ≤ a))
        have hpw_lt : u_lt.Pairwise (· < ·) := hl.sublist List.filter_sublist
        have hsplit : l = u_lt ++ u_ge := by
          clear hpw_lt
          induction l with
          | nil => simp [u_lt, u_ge]
          | cons a rest ih =>
            have hpw := List.pairwise_cons.mp hl
            by_cases ha : a < 2 * (m * n)
            · dsimp only [u_lt, u_ge]
              rw [List.filter_cons_of_pos (by simp [ha]), List.filter_cons_of_neg (by simp; omega), List.cons_append]
              congr 1; exact ih hpw.2
            · have hall : ∀ b ∈ rest, 2 * (m * n) ≤ b := fun b hb => by have := hpw.1 b hb; omega
              dsimp only [u_lt, u_ge]
              rw [List.filter_eq_nil_iff.mpr (fun b hb => by
                    rcases List.mem_cons.mp hb with rfl | hb'
                    · simp [ha]
                    · have := hall b hb'; simp; omega),
                  List.filter_eq_self.mpr (fun b hb => by
                    rcases List.mem_cons.mp hb with rfl | hb'
                    · simp; omega
                    · simp [hall b hb']),
                  List.nil_append]
        have hvar_lt_le : varSqList w.toFun l ≤ varSqList w.toFun (u_lt ++ [2 * (m * n)]) := by
          cases hge : u_ge with
          | nil =>
            rw [hsplit, hge, List.append_nil]
            cases u_lt with
            | nil => simp [varSqList]
            | cons a₁ rest₁ =>
              rcases list_split_last (a₁ :: rest₁) (List.cons_ne_nil a₁ rest₁) with ⟨pref, a, hpref⟩
              rw [← hpref, List.append_assoc, List.singleton_append, varSqList_append_cons w.toFun pref a [2 * (m * n)]]
              simp [varSqList]; exact sq_nonneg _
          | cons g rest_g =>
            have hall_ge : ∀ b ∈ g :: rest_g, 2 * (m * n) ≤ b := by
              intro b hb; have hb' : b ∈ u_ge := by rw [hge]; exact hb
              have := (List.mem_filter.mp hb').2; simpa using this
            have hvar_ge : varSqList w.toFun (g :: rest_g) = 0 := by
              have hz : ∀ l₀ : List ℕ, (∀ b ∈ l₀, w.toFun b = 0) → varSqList w.toFun l₀ = 0 := by
                intro l₀ hl₀; induction l₀ with
                | nil => simp [varSqList]
                | cons a t ih =>
                  cases t with
                  | nil => simp [varSqList]
                  | cons b t' =>
                    simp only [varSqList, hl₀ a List.mem_cons_self, hl₀ b (List.mem_cons_of_mem a List.mem_cons_self),
                      sub_self, zero_pow (by norm_num : 2 ≠ 0), zero_add]
                    exact ih fun v hv => hl₀ v (List.mem_cons_of_mem a hv)
              exact hz _ fun b hb => hw_supp b (hall_ge b hb)
            rw [hsplit, hge, varSqList_append_cons, hvar_ge, add_zero]
            cases u_lt with
            | nil => simp [varSqList]
            | cons a₁ rest₁ =>
              rcases list_split_last (a₁ :: rest₁) (List.cons_ne_nil a₁ rest₁) with ⟨pref, a, hpref⟩
              rw [← hpref, List.append_assoc, List.append_assoc, List.singleton_append, List.singleton_append]
              rw [varSqList_append_cons w.toFun pref a [g], varSqList_append_cons w.toFun pref a [2 * (m * n)]]
              simp [varSqList, hw_supp g (hall_ge g List.mem_cons_self), hw_supp (2 * (m * n)) le_rfl]
        let u' := if 0 ∈ u_lt then u_lt ++ [2 * (m * n)] else 0 :: (u_lt ++ [2 * (m * n)])
        have hpw_u' : u'.Pairwise (· < ·) := by
          have hpw1 : (u_lt ++ [2 * (m * n)]).Pairwise (· < ·) := by
            rw [List.pairwise_append]
            refine ⟨hpw_lt, by simp, fun a ha b hb => ?_⟩
            have := (List.mem_filter.mp ha).2; simp only [decide_eq_true_eq] at this
            have := List.mem_singleton.mp hb; omega
          dsimp only [u']
          split_ifs with h0
          · exact hpw1
          · refine List.pairwise_cons.mpr ⟨fun a ha => ?_, hpw1⟩
            rcases List.mem_append.mp ha with ha1 | ha2
            · exact Nat.pos_of_ne_zero fun h => h0 (h ▸ ha1)
            · have := List.mem_singleton.mp ha2; omega
        have hvar_u' : varSqList w.toFun (u_lt ++ [2 * (m * n)]) ≤ varSqList w.toFun u' := by
          dsimp only [u']
          split_ifs
          · exact le_rfl
          · cases h : u_lt ++ [2 * (m * n)] with
            | nil => simp [varSqList]
            | cons b rest => simp [varSqList]; exact sq_nonneg _
        refine ⟨u'.toFinset, ?_, ?_, ?_, ?_⟩
        · intro a ha
          have ha' : a ∈ u' := List.mem_toFinset.mp ha
          dsimp only [u'] at ha'
          split_ifs at ha' with h0
          · rcases List.mem_append.mp ha' with ha1 | ha2
            · have := (List.mem_filter.mp ha1).2; simp only [decide_eq_true_eq] at this; omega
            · have := List.mem_singleton.mp ha2; omega
          · rcases List.mem_cons.mp ha' with rfl | ha''
            · exact Nat.zero_le _
            · rcases List.mem_append.mp ha'' with ha1 | ha2
              · have := (List.mem_filter.mp ha1).2; simp only [decide_eq_true_eq] at this; omega
              · have := List.mem_singleton.mp ha2; omega
        · rw [List.mem_toFinset]; dsimp only [u']; split_ifs with h0 <;> simp [h0]
        · rw [List.mem_toFinset]; dsimp only [u']; split_ifs <;> simp
        · rw [← varSqList_eq_varSqFinset _ _ hpw_u']
          exact hvar_lt_le.trans hvar_u'
      rcases hA_ex with ⟨A, hAle, hA0, hAlast, hAvar⟩
      -- Step 1: varSqFinset w A ≤ varSqFinset y A + varSqFinset z A + 2γ/√n
      have hstep1 : varSqFinset w.toFun A ≤
          varSqFinset y.toFun A + varSqFinset z.toFun A + 2 * γ / Real.sqrt (n : ℝ) := by
        unfold varSqFinset
        rw [varSqList_eq_sum_consec w.toFun, varSqList_eq_sum_consec y.toFun, varSqList_eq_sum_consec z.toFun]
        have hA_ne : A.sort (· ≤ ·) ≠ [] := by
          intro h; have := (Finset.mem_sort (· ≤ ·)).mpr hA0; rw [h] at this; simp at this
        have hA_head : (A.sort (· ≤ ·)).head? = some 0 := by
          cases h : A.sort (· ≤ ·) with
          | nil => exact absurd h hA_ne
          | cons a rest =>
            simp only [List.head?_cons, Option.some.injEq]
            have h0m : 0 ∈ a :: rest := h ▸ (Finset.mem_sort _).mpr hA0
            rcases List.mem_cons.mp h0m with h0 | h0
            · exact h0.symm
            · have := (List.pairwise_cons.mp (h ▸ sort_pairwise_lt A)).1 0 h0; omega
        have hA_last : (A.sort (· ≤ ·)).getLast? = some (2 * (m * n)) := by
          rw [List.getLast?_eq_some_getLast hA_ne, Option.some.injEq]
          have hdrop := List.dropLast_append_getLast hA_ne
          set lst := (A.sort (· ≤ ·)).getLast hA_ne
          have hlst_le : lst ≤ 2 * (m * n) := hAle lst ((Finset.mem_sort _).mp (List.getLast_mem hA_ne))
          have hmem : 2 * (m * n) ∈ (A.sort (· ≤ ·)).dropLast ++ [lst] := hdrop.symm ▸ (Finset.mem_sort _).mpr hAlast
          rcases List.mem_append.mp hmem with h1 | h2
          · have hpw : ((A.sort (· ≤ ·)).dropLast ++ [lst]).Pairwise (· < ·) := by rw [hdrop]; exact sort_pairwise_lt A
            have := (List.pairwise_append.mp hpw).2.2 (2 * (m * n)) h1 lst List.mem_cons_self
            omega
          · exact (List.mem_singleton.mp h2).symm
        set C := (2 / (n : ℝ)) * Real.sqrt (γ / (2 * m : ℝ)) * Real.sqrt (γ / (2 * (m * n) : ℝ))
        have hC_sum : ((consecPairs (A.sort (· ≤ ·))).map fun p => ((p.2 - p.1 : ℕ) : ℝ) * C).sum =
            2 * γ / Real.sqrt (n : ℝ) := by
          have hmul : ∀ (l : List (ℕ × ℕ)), (l.map fun p => ((p.2 - p.1 : ℕ) : ℝ) * C).sum =
              (l.map fun p => ((p.2 - p.1 : ℕ) : ℝ)).sum * C := by
            intro l; induction l with
            | nil => simp
            | cons p t ih => simp only [List.map_cons, List.sum_cons, ih]; ring
          rw [hmul, consecPairs_sum_diff _ (sort_pairwise_lt A) ⟨0, hA_head⟩ ⟨2 * (m * n), hA_last⟩
            0 (2 * (m * n)) hA_head hA_last]
          dsimp only [C]
          have hprod : Real.sqrt (γ / (2 * m : ℝ)) * Real.sqrt (γ / (2 * (m * n) : ℝ)) =
              γ / (2 * m * Real.sqrt (n : ℝ)) := by
            have h1 : γ / (2 * (m * n) : ℝ) = (γ / (2 * m : ℝ)) / (n : ℝ) := by field_simp
            have h2 : Real.sqrt (γ / (2 * (m * n) : ℝ)) = Real.sqrt (γ / (2 * m : ℝ)) / Real.sqrt (n : ℝ) := by
              rw [h1, Real.sqrt_div (by positivity)]
            rw [h2, mul_div_assoc', Real.mul_self_sqrt (by positivity)]
            field_simp
          rw [mul_assoc (2 / (n : ℝ)), hprod]
          push_cast
          field_simp
          ring
        rw [← hC_sum]
        rw [list_map_sum_add, list_map_sum_add]
        refine list_map_sum_le _ _ _ fun p hp => ?_
        have hlt : p.1 < p.2 := consecPairs_lt _ (sort_pairwise_lt A) p hp
        have hp2 : p.2 ≤ 2 * (m * n) := hAle p.2 ((Finset.mem_sort _).mp (consecPairs_mem _ p hp).2)
        have hy_d := stretch_diff_bound hm hn0 hγ.le x.toFun hstep_x hlt.le hp2
        have hz_d := hz_abs_le hlt.le hp2
        have hw_d : w.toFun p.2 - w.toFun p.1 = (y.toFun p.2 - y.toFun p.1) + (z.toFun p.2 - z.toFun p.1) := by
          change (y.toFun p.2 + z.toFun p.2) - (y.toFun p.1 + z.toFun p.1) = _; ring
        have hcross : (y.toFun p.2 - y.toFun p.1) * (z.toFun p.2 - z.toFun p.1) ≤
            |y.toFun p.2 - y.toFun p.1| * |z.toFun p.2 - z.toFun p.1| := by
          rw [← abs_mul]; exact le_abs_self _
        have hmul_le : |y.toFun p.2 - y.toFun p.1| * |z.toFun p.2 - z.toFun p.1| ≤
            ((((p.2 - p.1 : ℕ) : ℝ) / (n : ℝ)) * Real.sqrt (γ / (2 * m : ℝ))) *
              Real.sqrt (γ / (2 * (m * n) : ℝ)) :=
          mul_le_mul hy_d hz_d (abs_nonneg _) (by positivity)
        rw [hw_d]
        have hC_eq : ((p.2 - p.1 : ℕ) : ℝ) * C =
            2 * ((((p.2 - p.1 : ℕ) : ℝ) / (n : ℝ)) * Real.sqrt (γ / (2 * m : ℝ)) * Real.sqrt (γ / (2 * (m * n) : ℝ))) := by
          dsimp only [C]; ring
        rw [hC_eq]
        nlinarith
      -- Step 2a: varSqFinset z A ≤ varSqFinset z (A ∪ Nset)
      have hstep2a : varSqFinset z.toFun A ≤ varSqFinset z.toFun (A ∪ Nset) := by
        have hsmul_var : ∀ s : Finset ℕ, varSqFinset z.toFun s = γ * varSqFinset (spikyFun (m * n)) s := by
          intro s; unfold varSqFinset
          have hgl : ∀ u : List ℕ, varSqList z.toFun u = γ * varSqList (spikyFun (m * n)) u := by
            intro u; induction u with
            | nil => simp [varSqList]
            | cons a t ih =>
              cases t with
              | nil => simp [varSqList]
              | cons b rest =>
                simp only [varSqList, ih]
                change (Real.sqrt γ * spikyFun (m * n) b - Real.sqrt γ * spikyFun (m * n) a) ^ 2 + _ = _
                rw [← mul_sub, mul_pow, Real.sq_sqrt hγ.le]; ring
          exact hgl _
        rw [hsmul_var, hsmul_var]
        refine mul_le_mul_of_nonneg_left (spikyFun_varSqFinset_mono hmn Finset.subset_union_left ?_) hγ.le
        intro a ha
        rcases Finset.mem_union.mp ha with ha1 | ha2
        · exact hAle a ha1
        · exact hNset_sub a ha2
      -- Step 2b: varSqFinset y A - varSqFinset y (A ∪ Nset) ≤ 2ε
      have hstep2b : varSqFinset y.toFun A - varSqFinset y.toFun (A ∪ Nset) ≤ 2 * ε :=
        giesy_james_step_2b hm hn0 x hx_supp hgap_x A hAle hA0 hAlast
      linarith [hAvar, hstep1, hstep2a, hstep2b, hstep3 (A ∪ Nset) Finset.subset_union_right (fun a ha => by
        rcases Finset.mem_union.mp ha with h1 | h2; exact hAle a h1; exact hNset_sub a h2), hstep4]
    calc ‖w‖ ^ 2 ≤ (Real.sqrt (varSqList w.toFun (List.range (2 * (m * n) + 1)) + 2 * ε + 2 * γ / Real.sqrt (n : ℝ))) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg w, Real.sqrt_nonneg (varSqList w.toFun (List.range (2 * (m * n) + 1)) + 2 * ε + 2 * γ / Real.sqrt (n : ℝ))]) hsqrt_le
      _ = varSqList w.toFun (List.range (2 * (m * n) + 1)) + 2 * ε + 2 * γ / Real.sqrt (n : ℝ) := Real.sq_sqrt hrhs_nn
  linarith

/-! #### Theorem 1.1: (3/4, 5/4)-embedding of ℓ_∞^K into span{f_0, ..., f_{M-1}} -/

lemma norm_sum_le_of_signs' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} (u : Fin K → E) {C : ℝ} (_hC : 0 ≤ C)
    (hsigns : ∀ δ : Fin K → ℝ, (∀ r, δ r = 1 ∨ δ r = -1) → ‖∑ r : Fin K, δ r • u r‖ ≤ C) :
    ∀ a : Fin K → ℝ, (∀ r, |a r| ≤ 1) → ‖∑ r : Fin K, a r • u r‖ ≤ C := by
  classical
  let nonSign (a : Fin K → ℝ) : ℕ := (Finset.univ.filter fun r : Fin K => ¬(a r = 1 ∨ a r = -1)).card
  have hmain : ∀ N : ℕ, ∀ a : Fin K → ℝ, (∀ r, |a r| ≤ 1) → nonSign a ≤ N →
      ‖∑ r : Fin K, a r • u r‖ ≤ C := by
    intro N
    induction N with
    | zero =>
      intro a _ h0
      refine hsigns a fun r => ?_
      by_contra hnot
      have hpos : 0 < nonSign a := Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩⟩
      omega
    | succ N ih =>
      intro a ha hle
      by_cases h0 : nonSign a = 0
      · exact ih a ha (by omega)
      have ⟨r₀, hr₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
      have hr₀_not : ¬(a r₀ = 1 ∨ a r₀ = -1) := (Finset.mem_filter.mp hr₀).2
      let a₁ : Fin K → ℝ := Function.update a r₀ 1
      let a₂ : Fin K → ℝ := Function.update a r₀ (-1)
      have ha₁ : ∀ r, |a₁ r| ≤ 1 := fun r => by
        dsimp [a₁]; by_cases h : r = r₀; · subst h; simp
        · simp [Function.update_of_ne h, ha r]
      have ha₂ : ∀ r, |a₂ r| ≤ 1 := fun r => by
        dsimp [a₂]; by_cases h : r = r₀; · subst h; simp
        · simp [Function.update_of_ne h, ha r]
      have hns₁ : nonSign a₁ ≤ N := by
        have hss : (Finset.univ.filter fun r : Fin K => ¬(a₁ r = 1 ∨ a₁ r = -1)) ⊂
            (Finset.univ.filter fun r : Fin K => ¬(a r = 1 ∨ a r = -1)) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun r hr => ?_, fun hEq => ?_⟩
          · have hnot := (Finset.mem_filter.mp hr).2
            have hne : r ≠ r₀ := fun h => hnot (by subst h; simp [a₁])
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [a₁, Function.update_of_ne hne] using hnot⟩
          · have : r₀ ∈ Finset.univ.filter (fun r : Fin K => ¬(a₁ r = 1 ∨ a₁ r = -1)) := by rw [hEq]; exact hr₀
            exact (Finset.mem_filter.mp this).2 (by simp [a₁])
        have := Finset.card_lt_card hss; dsimp only [nonSign] at *; omega
      have hns₂ : nonSign a₂ ≤ N := by
        have hss : (Finset.univ.filter fun r : Fin K => ¬(a₂ r = 1 ∨ a₂ r = -1)) ⊂
            (Finset.univ.filter fun r : Fin K => ¬(a r = 1 ∨ a r = -1)) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun r hr => ?_, fun hEq => ?_⟩
          · have hnot := (Finset.mem_filter.mp hr).2
            have hne : r ≠ r₀ := fun h => hnot (by subst h; simp [a₂])
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [a₂, Function.update_of_ne hne] using hnot⟩
          · have : r₀ ∈ Finset.univ.filter (fun r : Fin K => ¬(a₂ r = 1 ∨ a₂ r = -1)) := by rw [hEq]; exact hr₀
            exact (Finset.mem_filter.mp this).2 (by simp [a₂])
        have := Finset.card_lt_card hss; dsimp only [nonSign] at *; omega
      have hconv : ∑ r : Fin K, a r • u r =
          ((1 + a r₀) / 2) • (∑ r : Fin K, a₁ r • u r) +
          ((1 - a r₀) / 2) • (∑ r : Fin K, a₂ r • u r) := by
        rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [smul_smul, smul_smul, ← add_smul]
        congr 1
        by_cases h : r = r₀
        · subst h; simp [a₁, a₂]; ring
        · simp [a₁, a₂, Function.update_of_ne h]; ring
      have hw1 : 0 ≤ (1 + a r₀) / 2 := by have := (abs_le.mp (ha r₀)).1; linarith
      have hw2 : 0 ≤ (1 - a r₀) / 2 := by have := (abs_le.mp (ha r₀)).2; linarith
      rw [hconv]
      calc ‖((1 + a r₀) / 2) • ∑ r, a₁ r • u r + ((1 - a r₀) / 2) • ∑ r, a₂ r • u r‖
          ≤ ‖((1 + a r₀) / 2) • ∑ r, a₁ r • u r‖ + ‖((1 - a r₀) / 2) • ∑ r, a₂ r • u r‖ := norm_add_le _ _
        _ = ((1 + a r₀) / 2) * ‖∑ r, a₁ r • u r‖ + ((1 - a r₀) / 2) * ‖∑ r, a₂ r • u r‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hw1, abs_of_nonneg hw2]
        _ ≤ ((1 + a r₀) / 2) * C + ((1 - a r₀) / 2) * C :=
            add_le_add (mul_le_mul_of_nonneg_left (ih a₁ ha₁ hns₁) hw1)
              (mul_le_mul_of_nonneg_left (ih a₂ ha₂ hns₂) hw2)
        _ = C := by ring
  exact fun a ha => hmain (nonSign a) a ha le_rfl

lemma james_eq_sum_f {M : ℕ} (x : James) (hx_supp : ∀ j ≥ M, x.toFun j = 0) :
    x = ∑ j : Fin M, (x.toFun j.1 - x.toFun (j.1 + 1)) • James.f j.1 := by
  refine James.ext fun n => ?_
  rw [James.sum_toFun]
  have hterm : ∀ j : Fin M, ((x.toFun j.1 - x.toFun (j.1 + 1)) • James.f j.1).toFun n =
      if n ≤ j.1 then x.toFun j.1 - x.toFun (j.1 + 1) else 0 := by
    intro j; simp [James.smul_toFun, James.f]
  simp_rw [hterm]
  by_cases hn : n < M
  · -- Telescoping sum from j = n to M - 1!
    have htele : ∀ k ≤ M, ∑ j : Fin M, (if k ≤ j.1 then x.toFun j.1 - x.toFun (j.1 + 1) else 0) = x.toFun k := by
      intro k hk
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
      induction d generalizing k with
      | zero =>
        have hkM : k = M := by omega
        rw [hkM, hx_supp M le_rfl]
        refine Finset.sum_eq_zero fun j _ => by rw [if_neg (by omega)]
      | succ d ihd =>
        have hklt : k < M := by omega
        have hnext := ihd (k + 1) (by omega) (by omega)
        have hdiff : ∑ j : Fin M, (if k ≤ j.1 then x.toFun j.1 - x.toFun (j.1 + 1) else 0) -
            ∑ j : Fin M, (if k + 1 ≤ j.1 then x.toFun j.1 - x.toFun (j.1 + 1) else 0) =
            x.toFun k - x.toFun (k + 1) := by
          rw [← Finset.sum_sub_distrib]
          rw [Finset.sum_eq_single (⟨k, hklt⟩ : Fin M)]
          · simp
          · intro j _ hjk
            have hne : j.1 ≠ k := fun h => hjk (Fin.ext h)
            by_cases h1 : k ≤ j.1
            · have h2 : k + 1 ≤ j.1 := by omega
              simp [h1, h2]
            · have h2 : ¬(k + 1 ≤ j.1) := by omega
              simp [h1, h2]
          · intro h; exact absurd (Finset.mem_univ _) h
        linarith
    exact (htele n hn.le).symm
  · rw [hx_supp n (by omega)]
    symm
    refine Finset.sum_eq_zero fun j _ => by rw [if_neg (by omega)]

lemma exists_linfty_in_james (K : ℕ) :
    ∃ (M : ℕ) (b : Fin K → Fin M → ℝ),
      let u : Fin K → James := fun r => ∑ j : Fin M, b r j • James.f j.1
      (∀ a : Fin K → ℝ, (∀ r, |a r| ≤ 1) → ‖∑ r : Fin K, a r • u r‖ ≤ 5 / 4) ∧
      (∀ (a : Fin K → ℝ) (r₀ : Fin K), (3 / 4 : ℝ) * |a r₀| ≤ ‖∑ r : Fin K, a r • u r‖) := by
  -- Prove by induction on k ≤ K with ε_0 = 1/8, ε_k = (1/8) / 3^(K - k), γ_k ≤ 1 + (1/8) * (k / (K + 1))
  have hbuild : ∀ (k : ℕ) (ε_step γ_max : ℝ), 0 < ε_step → 1 < γ_max →
      ∃ (m : ℕ) (γ : ℝ) (u : Fin k → James),
        0 < m ∧ 1 ≤ γ ∧ γ ≤ γ_max ∧
        (∀ r, ∀ j ≥ 2 * m, (u r).toFun j = 0) ∧
        (∀ r, 1 ≤ ‖u r‖) ∧
        (∀ δ : Fin k → ℝ, (∀ r, δ r = 1 ∨ δ r = -1) →
          let y := ∑ r : Fin k, δ r • u r
          (∀ j < 2 * m, (y.toFun (j + 1) - y.toFun j) ^ 2 ≤ γ / (2 * m : ℝ)) ∧
          ‖y‖ ^ 2 - varSqList y.toFun (List.range (2 * m + 1)) ≤ ε_step) := by
    intro k
    induction k with
    | zero =>
      intro ε_step γ_max hε hγ
      exact ⟨1, 1, Fin.elim0, Nat.zero_lt_one, le_rfl, hγ.le, fun r => r.elim0, fun r => r.elim0,
        fun _ _ => ⟨fun _ _ => by simp, by simp; linarith [varSqList_nonneg (0 : James).toFun (List.range 3)]⟩⟩
    | succ k ih =>
      intro ε_step γ_max hε hγ
      set γ_prev_max := (1 + γ_max) / 2
      have hγ_prev : 1 < γ_prev_max := by dsimp [γ_prev_max]; linarith
      rcases ih (ε_step / 3) γ_prev_max (by positivity) hγ_prev with
        ⟨m, γ, u, hm, hγ1, hγle, hsupp, hnorm1, hsigns⟩
      -- Choose even n ≥ 2 large enough that:
      -- (1) γ * (1 + 1/√n)^2 ≤ γ_max
      -- (2) 2 * γ / √n ≤ ε_step / 3
      have hgap_γ : 0 < γ_max / γ - 1 := by
        have h1 : γ < γ_max := lt_of_le_of_lt hγle (by dsimp [γ_prev_max]; linarith)
        rw [sub_pos, one_lt_div (by linarith)]; exact h1
      set η := min (Real.sqrt (γ_max / γ) - 1) (ε_step / (6 * γ))
      have hη_pos : 0 < η := by
        refine lt_min ?_ (by positivity)
        have h1 : 1 < Real.sqrt (γ_max / γ) := by
          rw [Real.lt_sqrt zero_le_one, one_pow]
          linarith
        linarith
      obtain ⟨q, hq⟩ := exists_nat_gt (1 / (2 * η ^ 2) + 1)
      set n := 2 * (q + 1)
      have hn2 : 2 ≤ n := by omega
      have hn0 : 0 < n := by omega
      have heven : 2 ∣ n := ⟨q + 1, rfl⟩
      have hsqrt_n_gt : 1 / η < Real.sqrt (n : ℝ) := by
        rw [Real.lt_sqrt (by positivity), div_pow, one_pow]
        have hqR : 1 / (2 * η ^ 2) + 1 < (q : ℝ) := hq
        have hnR : (n : ℝ) = 2 * ((q : ℝ) + 1) := by dsimp [n]; push_cast; ring
        have hmul : 1 / η ^ 2 < 2 * ((q : ℝ) + 1) := by
          have : 1 / η ^ 2 = 2 * (1 / (2 * η ^ 2)) := by field_simp
          linarith
        linarith
      have hinv_sqrt_le : 1 / Real.sqrt (n : ℝ) < η := by
        have hpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn0)
        rw [div_lt_iff₀ hpos]
        have := (div_lt_iff₀ hη_pos).mp hsqrt_n_gt
        linarith
      have hγ_new_le : γ * (1 + 1 / Real.sqrt (n : ℝ)) ^ 2 ≤ γ_max := by
        have h1 : 1 + 1 / Real.sqrt (n : ℝ) ≤ Real.sqrt (γ_max / γ) := by
          have := hinv_sqrt_le.trans_le (min_le_left _ _)
          linarith
        have h2 : (1 + 1 / Real.sqrt (n : ℝ)) ^ 2 ≤ γ_max / γ := by
          calc (1 + 1 / Real.sqrt (n : ℝ)) ^ 2 ≤ (Real.sqrt (γ_max / γ)) ^ 2 :=
                sq_le_sq' (by linarith [Real.sqrt_nonneg (γ_max / γ), show (0 : ℝ) ≤ 1 + 1 / Real.sqrt (n : ℝ) by positivity]) h1
            _ = γ_max / γ := Real.sq_sqrt (by positivity)
        calc γ * (1 + 1 / Real.sqrt (n : ℝ)) ^ 2 ≤ γ * (γ_max / γ) := mul_le_mul_of_nonneg_left h2 (by linarith)
          _ = γ_max := by field_simp
      have herr_le : 2 * γ / Real.sqrt (n : ℝ) ≤ ε_step / 3 := by
        have h1 : 1 / Real.sqrt (n : ℝ) ≤ ε_step / (6 * γ) := (hinv_sqrt_le.trans_le (min_le_right _ _)).le
        calc 2 * γ / Real.sqrt (n : ℝ) = (2 * γ) * (1 / Real.sqrt (n : ℝ)) := by ring
          _ ≤ (2 * γ) * (ε_step / (6 * γ)) := mul_le_mul_of_nonneg_left h1 (by linarith)
          _ = ε_step / 3 := by field_simp; ring
      have hmn : 0 < m * n := Nat.mul_pos hm hn0
      let u' : Fin (k + 1) → James :=
        Fin.snoc (fun r : Fin k => stretch hn0 (u r) (hsupp r)) (Real.sqrt γ • spiky hmn)
      refine ⟨m * n, γ * (1 + 1 / Real.sqrt (n : ℝ)) ^ 2, u', hmn, ?_, hγ_new_le, ?_, ?_, ?_⟩
      · have hpos : (0 : ℝ) ≤ 1 / Real.sqrt (n : ℝ) := by positivity
        nlinarith
      · intro r j hj
        refine Fin.lastCases ?_ (fun r' => ?_) r
        · simp only [u', Fin.snoc_last, James.smul_toFun]
          change Real.sqrt γ * spikyFun (m * n) j = 0
          rw [spikyFun_supp (m * n) j hj, mul_zero]
        · simp only [u', Fin.snoc_castSucc]
          have hq : 2 * m ≤ j / n := (Nat.le_div_iff_mul_le hn0).mpr (by linarith [show (2 * m) * n = 2 * (m * n) by ring])
          change stretchFun n (u r').toFun j = 0
          simp only [stretchFun, if_neg hn0.ne', hsupp r' (j / n) hq, hsupp r' (j / n + 1) (by omega),
            mul_zero, add_zero]
      · intro r
        refine Fin.lastCases ?_ (fun r' => ?_) r
        · simp only [u', Fin.snoc_last, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg γ)]
          have h1 : 1 ≤ Real.sqrt γ := by rw [Real.le_sqrt zero_le_one (by linarith)]; linarith
          have h2 : 1 ≤ ‖spiky hmn‖ := norm_spiky_ge_one hmn
          nlinarith
        · simp only [u', Fin.snoc_castSucc, norm_stretch]
          exact hnorm1 r'
      · intro δ hδ
        -- By symmetry (negate δ if δ (Fin.last k) = -1), reduce to δ (Fin.last k) = 1!
        have hpos_last : ∀ δ' : Fin (k + 1) → ℝ, (∀ r, δ' r = 1 ∨ δ' r = -1) → δ' (Fin.last k) = 1 →
            let y' := ∑ r : Fin (k + 1), δ' r • u' r
            (∀ j < 2 * (m * n), (y'.toFun (j + 1) - y'.toFun j) ^ 2 ≤
              (γ * (1 + 1 / Real.sqrt (n : ℝ)) ^ 2) / (2 * (m * n) : ℝ)) ∧
            ‖y'‖ ^ 2 - varSqList y'.toFun (List.range (2 * (m * n) + 1)) ≤ ε_step := by
          intro δ' hδ' hlast
          set δ_init : Fin k → ℝ := fun r => δ' r.castSucc
          have hδ_init : ∀ r, δ_init r = 1 ∨ δ_init r = -1 := fun r => hδ' r.castSucc
          set x₀ : James := ∑ r : Fin k, δ_init r • u r
          have hx₀_supp : ∀ j ≥ 2 * m, x₀.toFun j = 0 := by
            intro j hj
            simp only [x₀, James.sum_toFun, James.smul_toFun]
            refine Finset.sum_eq_zero fun r _ => by rw [hsupp r j hj, mul_zero]
          have hprev := hsigns δ_init hδ_init
          have hstep := giesy_james_step hm hn2 heven (by linarith) (by positivity) x₀ hx₀_supp hprev.1 hprev.2
          -- Verify ∑ r, δ' r • u' r = stretch hn0 x₀ hx₀_supp + Real.sqrt γ • spiky hmn!
          have hy'_eq : ∑ r : Fin (k + 1), δ' r • u' r = stretch hn0 x₀ hx₀_supp + Real.sqrt γ • spiky hmn := by
            rw [Fin.sum_univ_castSucc]
            simp only [u', Fin.snoc_castSucc, Fin.snoc_last, hlast, one_smul]
            congr 1
            refine James.ext fun j => ?_
            simp only [James.sum_toFun, James.smul_toFun]
            change ∑ r : Fin k, δ_init r * stretchFun n (u r).toFun j = stretchFun n x₀.toFun j
            simp only [stretchFun, if_neg hn0.ne', x₀, James.sum_toFun, James.smul_toFun,
              Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun r _ => by ring
          rw [hy'_eq]
          exact ⟨hstep.2.1, by linarith [hstep.2.2]⟩
        rcases hδ (Fin.last k) with h1 | hneg1
        · have hres := hpos_last δ hδ h1
          exact ⟨fun j hj => by simpa [Nat.cast_mul] using hres.1 j hj, hres.2⟩
        · set δ' : Fin (k + 1) → ℝ := fun r => -δ r
          have hδ' : ∀ r, δ' r = 1 ∨ δ' r = -1 := fun r => by
            rcases hδ r with h | h <;> simp [δ', h]
          have hlast' : δ' (Fin.last k) = 1 := by simp [δ', hneg1]
          have hres := hpos_last δ' hδ' hlast'
          have hneg_eq : ∑ r : Fin (k + 1), δ r • u' r = -(∑ r : Fin (k + 1), δ' r • u' r) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun r _ => by simp [δ']
          rw [hneg_eq]
          constructor
          · intro j hj
            have h1 := hres.1 j hj
            have hsq : ((-(∑ r, δ' r • u' r)).toFun (j + 1) - (-(∑ r, δ' r • u' r)).toFun j) ^ 2 =
                ((∑ r, δ' r • u' r).toFun (j + 1) - (∑ r, δ' r • u' r).toFun j) ^ 2 := by
              simp only [James.neg_toFun]; ring
            rw [hsq]
            simpa [Nat.cast_mul] using h1
          · have hvar_neg : varSqList (-(∑ r : Fin (k + 1), δ' r • u' r)).toFun (List.range (2 * (m * n) + 1)) =
                varSqList (∑ r : Fin (k + 1), δ' r • u' r).toFun (List.range (2 * (m * n) + 1)) := by
              rw [varSqList_range, varSqList_range]
              refine Finset.sum_congr rfl fun j _ => by simp only [James.neg_toFun]; ring
            rw [norm_neg, hvar_neg]
            exact hres.2
  -- Instantiate hbuild with K, ε_step = 1/4, γ_max = 5/4 (so γ + ε_step ≤ 3/2 ≤ (5/4)^2 = 25/16!)
  rcases hbuild K (1 / 4) (5 / 4) (by norm_num) (by norm_num) with
    ⟨m, γ, u, hm, hγ1, hγle, hsupp, hnorm1, hsigns⟩
  refine ⟨2 * m, fun r j => (u r).toFun j.1 - (u r).toFun (j.1 + 1), ?_, ?_⟩
  · have hu_eq : ∀ r : Fin K, (∑ j : Fin (2 * m), ((u r).toFun j.1 - (u r).toFun (j.1 + 1)) • James.f j.1) = u r :=
      fun r => (james_eq_sum_f (u r) (hsupp r)).symm
    simp_rw [hu_eq]
    refine norm_sum_le_of_signs' u (by norm_num) fun δ hδ => ?_
    have hres := hsigns δ hδ
    have hrange_le : varSqList (∑ r : Fin K, δ r • u r).toFun (List.range (2 * m + 1)) ≤ γ := by
      rw [varSqList_range]
      calc ∑ j ∈ Finset.range (2 * m), ((∑ r, δ r • u r).toFun (j + 1) - (∑ r, δ r • u r).toFun j) ^ 2
          ≤ ∑ _j ∈ Finset.range (2 * m), (γ / (2 * m : ℝ)) :=
            Finset.sum_le_sum fun j hj => hres.1 j (Finset.mem_range.mp hj)
        _ = (2 * m : ℝ) * (γ / (2 * m : ℝ)) := by simp [Nat.cast_mul]
        _ = γ := by
          have hne : (2 * (m : ℝ)) ≠ 0 := by positivity
          field_simp
    have hsq_le : ‖∑ r : Fin K, δ r • u r‖ ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by
      have : ‖∑ r : Fin K, δ r • u r‖ ^ 2 ≤ γ + 1 / 4 := by linarith [hres.2]
      nlinarith
    nlinarith [norm_nonneg (∑ r : Fin K, δ r • u r)]
  · have hu_eq : ∀ r : Fin K, (∑ j : Fin (2 * m), ((u r).toFun j.1 - (u r).toFun (j.1 + 1)) • James.f j.1) = u r :=
      fun r => (james_eq_sum_f (u r) (hsupp r)).symm
    simp_rw [hu_eq]
    have hupper : ∀ a : Fin K → ℝ, (∀ r, |a r| ≤ 1) → ‖∑ r : Fin K, a r • u r‖ ≤ 5 / 4 := by
      refine norm_sum_le_of_signs' u (by norm_num) fun δ hδ => ?_
      have hres := hsigns δ hδ
      have hrange_le : varSqList (∑ r : Fin K, δ r • u r).toFun (List.range (2 * m + 1)) ≤ γ := by
        rw [varSqList_range]
        calc ∑ j ∈ Finset.range (2 * m), ((∑ r, δ r • u r).toFun (j + 1) - (∑ r, δ r • u r).toFun j) ^ 2
            ≤ ∑ _j ∈ Finset.range (2 * m), (γ / (2 * m : ℝ)) :=
              Finset.sum_le_sum fun j hj => hres.1 j (Finset.mem_range.mp hj)
          _ = (2 * m : ℝ) * (γ / (2 * m : ℝ)) := by simp [Nat.cast_mul]
          _ = γ := by
            have hne : (2 * (m : ℝ)) ≠ 0 := by positivity
            field_simp
      have hsq_le : ‖∑ r : Fin K, δ r • u r‖ ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by
        have : ‖∑ r : Fin K, δ r • u r‖ ^ 2 ≤ γ + 1 / 4 := by linarith [hres.2]
        nlinarith
      nlinarith [norm_nonneg (∑ r : Fin K, δ r • u r)]
    intro a r₀
    by_cases ha0 : ∀ r, a r = 0
    · simp [ha0]
    · classical
      have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨r₀, Finset.mem_univ r₀⟩
      rcases Finset.exists_max_image Finset.univ (fun r : Fin K => |a r|) hne with ⟨r₁, _, hr₁max⟩
      set M := |a r₁|
      have hMpos : 0 < M := by
        by_contra hMle; push Not at hMle
        apply ha0; intro r
        have := hr₁max r (Finset.mem_univ r)
        exact abs_nonpos_iff.mp (this.trans hMle)
      set lam : Fin K → ℝ := fun r => a r / M
      have hlam_le : ∀ r, |lam r| ≤ 1 := fun r => by
        dsimp [lam]; rw [abs_div, abs_of_pos hMpos, div_le_one hMpos]; exact hr₁max r (Finset.mem_univ r)
      have hlam_r1 : |lam r₁| = 1 := by
        dsimp [lam]; rw [abs_div, abs_of_pos hMpos, div_self hMpos.ne']
      let lam' : Fin K → ℝ := Function.update lam r₁ (-lam r₁)
      have hlam'_le : ∀ r, |lam' r| ≤ 1 := fun r => by
        dsimp [lam']; by_cases h : r = r₁
        · subst h; simp [abs_neg, hlam_r1]
        · simp [Function.update_of_ne h, hlam_le r]
      have hdiff : ∑ r : Fin K, lam r • u r - ∑ r : Fin K, lam' r • u r = (2 * lam r₁) • u r₁ := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single r₁]
        · simp only [lam', Function.update_self, ← sub_smul]; congr 1; ring
        · intro r _ hr; simp [lam', Function.update_of_ne hr]
        · intro h; exact absurd (Finset.mem_univ _) h
      have htri : ‖(2 * lam r₁) • u r₁‖ ≤ ‖∑ r, lam r • u r‖ + ‖∑ r, lam' r • u r‖ := by
        rw [← hdiff]; exact norm_sub_le _ _
      have h2u : 2 ≤ ‖(2 * lam r₁) • u r₁‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hlam_r1, mul_one]
        linarith [hnorm1 r₁]
      have hlam_norm : (3 / 4 : ℝ) ≤ ‖∑ r : Fin K, lam r • u r‖ := by
        linarith [hupper lam' hlam'_le]
      have hscale : ∑ r : Fin K, a r • u r = M • ∑ r : Fin K, lam r • u r := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun r _ => by
          rw [smul_smul]; congr 1; dsimp [lam]; field_simp
      rw [hscale, norm_smul, Real.norm_eq_abs, abs_of_pos hMpos]
      have h1 : |a r₀| ≤ M := hr₁max r₀ (Finset.mem_univ r₀)
      nlinarith

/-! ### Module 4: Mazur approximation and Proposition 2.8 -/

lemma mazur_convex_approx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℕ → E) (v : E)
    (hweak : ∀ φ : StrongDual ℝ E, Tendsto (fun n => φ (u n)) atTop (nhds (φ v)))
    (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (c : ℕ → ℝ), M < N ∧ (∀ j, 0 ≤ c j) ∧
      (∑ j ∈ Finset.Ico M N, c j = 1) ∧
      ‖∑ j ∈ Finset.Ico M N, c j • u j - v‖ < ε := by
  let S : Set E := { y | ∃ (N : ℕ) (c : ℕ → ℝ), M < N ∧ (∀ j, 0 ≤ c j) ∧
    (∀ j, j ∉ Finset.Ico M N → c j = 0) ∧
    (∑ j ∈ Finset.Ico M N, c j = 1) ∧ y = ∑ j ∈ Finset.Ico M N, c j • u j }
  have hS_conv : Convex ℝ S := by
    rintro y₁ ⟨N₁, c₁, hMN₁, hc₁nn, hc₁z, hc₁sum, rfl⟩ y₂ ⟨N₂, c₂, hMN₂, hc₂nn, hc₂z, hc₂sum, rfl⟩
      a b ha hb hab
    set N := max N₁ N₂
    have hMN : M < N := lt_of_lt_of_le hMN₁ (le_max_left _ _)
    let c : ℕ → ℝ := fun j => a * c₁ j + b * c₂ j
    have hsub1 : Finset.Ico M N₁ ⊆ Finset.Ico M N :=
      Finset.Ico_subset_Ico_right (le_max_left _ _)
    have hsub2 : Finset.Ico M N₂ ⊆ Finset.Ico M N :=
      Finset.Ico_subset_Ico_right (le_max_right _ _)
    refine ⟨N, c, hMN, fun j => add_nonneg (mul_nonneg ha (hc₁nn j)) (mul_nonneg hb (hc₂nn j)), fun j hj => ?_, ?_, ?_⟩
    · have hj1 : j ∉ Finset.Ico M N₁ := fun h => hj (hsub1 h)
      have hj2 : j ∉ Finset.Ico M N₂ := fun h => hj (hsub2 h)
      simp [c, hc₁z j hj1, hc₂z j hj2]
    · simp only [c, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [← Finset.sum_subset hsub1 (fun j _ hj => hc₁z j hj),
        ← Finset.sum_subset hsub2 (fun j _ hj => hc₂z j hj), hc₁sum, hc₂sum]
      linarith
    · simp only [c, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
      rw [← Finset.sum_subset hsub1 (fun j _ hj => by simp [hc₁z j hj]),
        ← Finset.sum_subset hsub2 (fun j _ hj => by simp [hc₂z j hj])]
  have hu_mem : ∀ n ≥ M, u n ∈ S := by
    intro n hn
    classical
    refine ⟨n + 1, fun j => if j = n then 1 else 0, by omega,
      fun j => by dsimp only; split_ifs <;> norm_num,
      fun j hj => by
        dsimp only
        rw [Finset.mem_Ico] at hj
        rw [if_neg (by omega)],
      ?_, ?_⟩
    · rw [Finset.sum_eq_single n]
      · simp
      · intro j _ hjn; simp [hjn]
      · intro h; exact absurd (Finset.mem_Ico.mpr ⟨hn, by omega⟩) h
    · rw [Finset.sum_eq_single n]
      · simp
      · intro j _ hjn; simp [hjn]
      · intro h; exact absurd (Finset.mem_Ico.mpr ⟨hn, by omega⟩) h
  have hv_cl : v ∈ closure S := by
    by_contra hv
    rcases geometric_hahn_banach_closed_point hS_conv.closure isClosed_closure hv with ⟨φ, t, hφS, hφv⟩
    have hle : φ v ≤ t :=
      le_of_tendsto (hweak φ) (eventually_atTop.mpr ⟨M, fun n hn => (hφS (u n) (subset_closure (hu_mem n hn))).le⟩)
    linarith
  rcases Metric.mem_closure_iff.mp hv_cl ε hε with ⟨y, ⟨N, c, hMN, hcnn, _, hcsum, rfl⟩, hdist⟩
  rw [dist_eq_norm, norm_sub_rev] at hdist
  exact ⟨N, c, hMN, hcnn, hcsum, hdist⟩

lemma tendsto_weak_of_jLim_zero (W : James →L[ℝ] James)
    (hW : James.jLim (pushBidual W James.one) = 0) :
    ∀ φ : StrongDual ℝ James,
      Tendsto (fun n => φ (W (James.f n))) atTop
        (nhds (φ (James.bidualPart (pushBidual W James.one)))) := by
  intro φ
  have h1 : Tendsto (fun n => (φ.comp W) (James.f n)) atTop (nhds (James.one (φ.comp W))) :=
    James.tendsto_eval_f_one (φ.comp W)
  have h2 : James.one (φ.comp W) = φ (James.bidualPart (pushBidual W James.one)) := by
    have hdecomp := James.bidual_decomp (pushBidual W James.one)
    rw [hW, zero_smul, zero_add] at hdecomp
    have hval := congr_arg (fun ξ : StrongDual ℝ (StrongDual ℝ James) => ξ φ) hdecomp
    simpa [pushBidual_apply_apply] using hval
  simpa [h2] using h1

lemma prop_2_8 {ι : Type*} [Fintype ι] (W : ι → (James →L[ℝ] James))
    (hW : ∀ t : ι, James.jLim (pushBidual (W t) James.one) = 0)
    (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (l : ℕ) (cb : ConvexBlocks m), l < cb.starts 0 ∧
      ∀ (t : ι) (k : Fin m), ‖James.Q l (W t (cb.block k))‖ < δ := by
  classical
  let v : ι → James := fun t => James.bidualPart (pushBidual (W t) James.one)
  have hl_each : ∀ t : ι, ∃ l₀ : ℕ, ∀ l ≥ l₀, ‖James.Q l (v t)‖ < δ / 2 := by
    intro t
    have ht := (Metric.tendsto_atTop.mp (James.tendsto_norm_Q (v t))) (δ / 2) (by positivity)
    rcases ht with ⟨l₀, hl₀⟩
    exact ⟨l₀, fun l hl => by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hl₀ l hl⟩
  choose l_of hl_of using hl_each
  let l : ℕ := Finset.univ.sup l_of
  have hQv : ∀ t : ι, ‖James.Q l (v t)‖ < δ / 2 := fun t =>
    hl_of t l (Finset.le_sup (Finset.mem_univ t))
  -- Weak convergence in the finite product ι → James
  have hweak_prod : ∀ Φ : StrongDual ℝ (ι → James),
      Tendsto (fun n => Φ (fun t => W t (James.f n))) atTop (nhds (Φ v)) := by
    intro Φ
    have hdecomp : ∀ x : ι → James,
        Φ x = ∑ t : ι, (Φ.comp (ContinuousLinearMap.single ℝ (fun _ : ι => James) t)) (x t) := by
      intro x
      have hx : x = ∑ t : ι, ContinuousLinearMap.single ℝ (fun _ : ι => James) t (x t) := by
        ext t'
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx]
      rw [map_sum]
      rfl
    simp_rw [hdecomp]
    exact tendsto_finsetSum Finset.univ fun t _ =>
      tendsto_weak_of_jLim_zero (W t) (hW t)
        (Φ.comp (ContinuousLinearMap.single ℝ (fun _ : ι => James) t))
  -- Build m disjoint convex blocks inductively starting above l
  have hbuild : ∀ (k : ℕ), ∃ (cb : ConvexBlocks k), l < cb.starts 0 ∧
      ∀ (t : ι) (j : Fin k), ‖James.Q l (W t (cb.block j))‖ < δ := by
    intro k
    induction k with
    | zero =>
      exact ⟨{ starts := fun _ => l + 1
               starts_strictMono := fun a b hab => by omega
               weights := fun _ => 0
               weights_nonneg := fun _ => le_rfl
               weights_sum := fun j => j.elim0 }, Nat.lt_succ_self l, fun _ j => j.elim0⟩
    | succ k ih =>
      rcases ih with ⟨cb, hcb0, hcb_bd⟩
      set M := cb.starts (Fin.last k)
      rcases mazur_convex_approx (fun n (t : ι) => W t (James.f n)) v hweak_prod M (by positivity : 0 < δ / 2) with
        ⟨N, c, hMN, hcnn, hcsum, happrox⟩
      let starts' : Fin (k + 2) → ℕ := Fin.snoc cb.starts N
      let weights' : ℕ → ℝ := fun j => if j < M then cb.weights j else c j
      have hsm' : StrictMono starts' := by
        intro a b
        refine Fin.lastCases ?_ (fun b' => ?_) b
        · refine Fin.lastCases ?_ (fun a' => ?_) a
          · intro hab; exact absurd hab (lt_irrefl _)
          · intro _
            simp only [starts', Fin.snoc_castSucc, Fin.snoc_last]
            exact lt_of_le_of_lt (cb.starts_strictMono.monotone (Fin.le_last a')) hMN
        · refine Fin.lastCases ?_ (fun a' => ?_) a
          · intro hab; exfalso; exact not_lt_of_ge (Fin.le_last b'.castSucc) hab
          · intro hab
            simp only [starts', Fin.snoc_castSucc]
            exact cb.starts_strictMono (Fin.castSucc_lt_castSucc_iff.mp hab)
      have hw_sum' : ∀ j : Fin (k + 1),
          ∑ r ∈ Finset.Ico (starts' j.castSucc) (starts' j.succ), weights' r = 1 := by
        intro j
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · have h1 : starts' (Fin.last k).castSucc = M := by simp [starts', M]
          have h2 : starts' (Fin.last k).succ = N := by simp [starts']
          rw [h1, h2]
          have hcongr : ∑ r ∈ Finset.Ico M N, weights' r = ∑ r ∈ Finset.Ico M N, c r :=
            Finset.sum_congr rfl fun r hr => by
              dsimp [weights']; rw [if_neg (not_lt.mpr (Finset.mem_Ico.mp hr).1)]
          rw [hcongr, hcsum]
        · have h1 : starts' j'.castSucc.castSucc = cb.starts j'.castSucc := by simp [starts']
          have h2 : starts' j'.castSucc.succ = cb.starts j'.succ := by
            have hsucc : j'.castSucc.succ = j'.succ.castSucc := rfl
            dsimp only [starts']; rw [hsucc, Fin.snoc_castSucc]
          rw [h1, h2]
          have hcongr : ∑ r ∈ Finset.Ico (cb.starts j'.castSucc) (cb.starts j'.succ), weights' r =
              ∑ r ∈ Finset.Ico (cb.starts j'.castSucc) (cb.starts j'.succ), cb.weights r :=
            Finset.sum_congr rfl fun r hr => by
              have hltM : r < M := lt_of_lt_of_le (Finset.mem_Ico.mp hr).2
                (cb.starts_strictMono.monotone (Fin.le_last j'.succ))
              dsimp [weights']; rw [if_pos hltM]
          rw [hcongr, cb.weights_sum j']
      let cb' : ConvexBlocks (k + 1) :=
        { starts := starts'
          starts_strictMono := hsm'
          weights := weights'
          weights_nonneg := fun j => by
            dsimp [weights']; split_ifs; exact cb.weights_nonneg j; exact hcnn j
          weights_sum := hw_sum' }
      refine ⟨cb', ?_, ?_⟩
      · have h0 : cb'.starts 0 = cb.starts 0 := by
          change starts' (0 : Fin (k + 1)).castSucc = cb.starts 0
          simp [starts']
        rw [h0]; exact hcb0
      · intro t j
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · have hblk : cb'.block (Fin.last k) = ∑ r ∈ Finset.Ico M N, c r • James.f r := by
            unfold ConvexBlocks.block
            have h1 : cb'.starts (Fin.last k).castSucc = M := by simp [cb', starts', M]
            have h2 : cb'.starts (Fin.last k).succ = N := by simp [cb', starts']
            rw [h1, h2]
            refine Finset.sum_congr rfl fun r hr => by
              dsimp [cb', weights']; rw [if_neg (not_lt.mpr (Finset.mem_Ico.mp hr).1)]
          rw [hblk, map_sum]
          have hWt : ‖∑ r ∈ Finset.Ico M N, W t (c r • James.f r) - v t‖ < δ / 2 := by
            have hpi : ‖(∑ r ∈ Finset.Ico M N, c r • (fun s : ι => W s (James.f r)) - v) t‖ ≤
                ‖∑ r ∈ Finset.Ico M N, c r • (fun s : ι => W s (James.f r)) - v‖ :=
              norm_le_pi_norm _ t
            have heval : (∑ r ∈ Finset.Ico M N, c r • (fun s : ι => W s (James.f r)) - v) t =
                ∑ r ∈ Finset.Ico M N, W t (c r • James.f r) - v t := by
              simp [Finset.sum_apply, map_smul]
            rw [heval] at hpi
            exact lt_of_le_of_lt hpi happrox
          have hsplit : James.Q l (∑ r ∈ Finset.Ico M N, W t (c r • James.f r)) =
              James.Q l (∑ r ∈ Finset.Ico M N, W t (c r • James.f r) - v t) + James.Q l (v t) := by
            rw [← map_add, sub_add_cancel]
          rw [hsplit]
          calc ‖James.Q l (∑ r ∈ Finset.Ico M N, W t (c r • James.f r) - v t) + James.Q l (v t)‖
              ≤ ‖James.Q l (∑ r ∈ Finset.Ico M N, W t (c r • James.f r) - v t)‖ + ‖James.Q l (v t)‖ :=
                norm_add_le _ _
            _ ≤ ‖∑ r ∈ Finset.Ico M N, W t (c r • James.f r) - v t‖ + ‖James.Q l (v t)‖ :=
                add_le_add (James.norm_Q_le l _) le_rfl
            _ < δ / 2 + δ / 2 := add_lt_add hWt (hQv t)
            _ = δ := by ring
        · have hblk : cb'.block j'.castSucc = cb.block j' := by
            unfold ConvexBlocks.block
            have h1 : cb'.starts j'.castSucc.castSucc = cb.starts j'.castSucc := by simp [cb', starts']
            have h2 : cb'.starts j'.castSucc.succ = cb.starts j'.succ := by
              have hsucc : j'.castSucc.succ = j'.succ.castSucc := rfl
              dsimp only [cb', starts']; rw [hsucc, Fin.snoc_castSucc]
            rw [h1, h2]
            refine Finset.sum_congr rfl fun r hr => by
              have hltM : r < M := lt_of_lt_of_le (Finset.mem_Ico.mp hr).2
                (cb.starts_strictMono.monotone (Fin.le_last j'.succ))
              dsimp [cb', weights']; rw [if_pos hltM]
          rw [hblk]
          exact hcb_bd t j'
  rcases hbuild m with ⟨cb, hcb0, hcb_bd⟩
  exact ⟨l, cb, hcb0, hcb_bd⟩

lemma Q_convexBlock_eq {m : ℕ} {l : ℕ} (cb : ConvexBlocks m) (hl : l < cb.starts 0) (k : Fin m) :
    James.Q l (cb.block k) = cb.block k := by
  unfold ConvexBlocks.block
  rw [map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [map_smul]
  congr 1
  have hgt : l < j := lt_of_lt_of_le hl
    ((cb.starts_strictMono.monotone (Fin.zero_le k.castSucc)).trans (Finset.mem_Ico.mp hj).1)
  exact James.Q_f_of_gt hgt

/-! ### Module 7: Walsh block lower bound, finite-rank upper bound, and final disproof -/

lemma walsh_block_corr_le (U : X →L[ℝ] X) (k : ℕ) :
    let u : Fin (2 ^ k) → Fin (2 ^ k) → ℝ := fun i j =>
      coord ⟨k, i⟩ (pushBidual U (pushBidual (inclX ⟨k, j⟩) James.one))
    (1 / (2 ^ k : ℝ)) * |∑ i : Fin (2 ^ k), ∑ j : Fin (2 ^ k), walsh k i j * u i j| ≤
      (5 / 3 : ℝ) * ‖U‖ := by
  intro u
  have hKR : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  have hsqrtK : 0 < Real.sqrt (2 ^ k : ℝ) := Real.sqrt_pos.mpr hKR
  -- Prove (3/4) * (1/2^k) * |∑ i j, walsh k i j * u i j| ≤ (5/4) * ‖U‖ + η for all η > 0
  suffices hmain : ∀ η : ℝ, 0 < η →
      (3 / 4 : ℝ) * ((1 / (2 ^ k : ℝ)) * |∑ i : Fin (2 ^ k), ∑ j : Fin (2 ^ k), walsh k i j * u i j|) ≤
        (5 / 4 : ℝ) * ‖U‖ + η by
    have hle : (3 / 4 : ℝ) * ((1 / (2 ^ k : ℝ)) * |∑ i : Fin (2 ^ k), ∑ j : Fin (2 ^ k), walsh k i j * u i j|) ≤
        (5 / 4 : ℝ) * ‖U‖ :=
      le_of_forall_pos_le_add fun η hη => hmain η hη
    linarith
  intro η hη
  rcases exists_linfty_in_james (2 ^ k) with ⟨M, b, hup_e, hlo_e⟩
  set B : ℝ := ∑ r : Fin (2 ^ k), ∑ t : Fin M, |b r t| + 1
  have hBpos : 0 < B := by
    have hnn : 0 ≤ ∑ r : Fin (2 ^ k), ∑ t : Fin M, |b r t| :=
      Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun t _ => abs_nonneg _
    linarith
  let Uij : Fin (2 ^ k) × Fin (2 ^ k) → (James →L[ℝ] James) := fun p =>
    (projX ⟨k, p.1⟩).comp (U.comp (inclX ⟨k, p.2⟩))
  let Wij : Fin (2 ^ k) × Fin (2 ^ k) → (James →L[ℝ] James) := fun p =>
    Uij p - u p.1 p.2 • ContinuousLinearMap.id ℝ James
  have hWij_zero : ∀ p : Fin (2 ^ k) × Fin (2 ^ k), James.jLim (pushBidual (Wij p) James.one) = 0 := by
    intro p
    have hpb : pushBidual (Wij p) James.one + u p.1 p.2 • James.one = pushBidual (Uij p) James.one := by
      ext φ
      simp [Wij]
    have hj1 : James.jLim (pushBidual (Uij p) James.one) = u p.1 p.2 := rfl
    have hadd := congr_arg James.jLim hpb
    rw [map_add, map_smul, James.jLim_one, hj1, smul_eq_mul, mul_one] at hadd
    linarith
  set δ : ℝ := η / ((2 ^ k : ℝ) * B)
  have hδ : 0 < δ := by positivity
  rcases prop_2_8 Wij hWij_zero M hδ with ⟨l, cb, hcb0, hQ_bd⟩
  let v : Fin (2 ^ k) → James := fun r => ∑ t : Fin M, b r t • cb.block t
  have hv_iso : ∀ a : Fin (2 ^ k) → ℝ,
      ‖∑ r : Fin (2 ^ k), a r • v r‖ = ‖∑ r : Fin (2 ^ k), a r • (∑ t : Fin M, b r t • James.f t.1)‖ := by
    intro a
    have hL : ∑ r : Fin (2 ^ k), a r • v r = ∑ t : Fin M, (∑ r : Fin (2 ^ k), a r * b r t) • cb.block t := by
      simp only [v, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => by rw [Finset.sum_smul]
    have hR : ∑ r : Fin (2 ^ k), a r • (∑ t : Fin M, b r t • James.f t.1) =
        ∑ t : Fin M, (∑ r : Fin (2 ^ k), a r * b r t) • James.f t.1 := by
      simp only [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => by rw [Finset.sum_smul]
    rw [hL, hR]
    exact cb.norm_sum_eq _
  have hup_v : ∀ a : Fin (2 ^ k) → ℝ, (∀ r, |a r| ≤ 1) → ‖∑ r : Fin (2 ^ k), a r • v r‖ ≤ 5 / 4 :=
    fun a ha => by rw [hv_iso]; exact hup_e a ha
  have hlo_v : ∀ (a : Fin (2 ^ k) → ℝ) (r₀ : Fin (2 ^ k)), (3 / 4 : ℝ) * |a r₀| ≤ ‖∑ r : Fin (2 ^ k), a r • v r‖ :=
    fun a r₀ => by rw [hv_iso]; exact hlo_e a r₀
  have hQv : ∀ r : Fin (2 ^ k), James.Q l (v r) = v r := fun r => by
    dsimp [v]; rw [map_sum]
    refine Finset.sum_congr rfl fun t _ => by rw [map_smul, Q_convexBlock_eq cb hcb0 t]
  have hQW_v : ∀ (i j r : Fin (2 ^ k)), ‖James.Q l (Wij (i, j) (v r))‖ ≤ (∑ t : Fin M, |b r t|) * δ := by
    intro i j r
    dsimp [v]; rw [map_sum, map_sum]
    calc ‖∑ t : Fin M, James.Q l (Wij (i, j) (b r t • cb.block t))‖
        ≤ ∑ t : Fin M, ‖James.Q l (Wij (i, j) (b r t • cb.block t))‖ := norm_sum_le _ _
      _ = ∑ t : Fin M, |b r t| * ‖James.Q l (Wij (i, j) (cb.block t))‖ := by
          refine Finset.sum_congr rfl fun t _ => by
            rw [map_smul, map_smul, norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ t : Fin M, |b r t| * δ :=
          Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hQ_bd (i, j) t).le (abs_nonneg _)
      _ = (∑ t : Fin M, |b r t|) * δ := by rw [← Finset.sum_mul]
  -- Define test vector y supported on block k
  let yj : Fin (2 ^ k) → James := fun j => (1 / Real.sqrt (2 ^ k : ℝ)) • ∑ r : Fin (2 ^ k), walsh k r j • v r
  let blockFinset : Finset Idx := Finset.univ.image fun j : Fin (2 ^ k) => (⟨k, j⟩ : Idx)
  let y : X := ∑ j : Fin (2 ^ k), inclX ⟨k, j⟩ (yj j)
  have hy_norm : ‖y‖ ≤ 5 / 4 := by
    have hnorm_yj : ∀ j : Fin (2 ^ k), ‖yj j‖ ≤ (5 / 4 : ℝ) / Real.sqrt (2 ^ k : ℝ) := by
      intro j
      dsimp [yj]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.sqrt (2 ^ k : ℝ))]
      have hle := hup_v (fun r => walsh k r j) (fun r => by rw [walsh_abs])
      calc (1 / Real.sqrt (2 ^ k : ℝ)) * ‖∑ r : Fin (2 ^ k), walsh k r j • v r‖
          ≤ (1 / Real.sqrt (2 ^ k : ℝ)) * (5 / 4 : ℝ) := mul_le_mul_of_nonneg_left hle (by positivity)
        _ = (5 / 4 : ℝ) / Real.sqrt (2 ^ k : ℝ) := by ring
    let yExt : Idx → James := fun idx => if h : idx.1 = k then yj (h ▸ idx.2) else 0
    have hyExt_k : ∀ j : Fin (2 ^ k), yExt ⟨k, j⟩ = yj j := fun j => by simp [yExt]
    have hsum_eq : y = ∑ idx ∈ blockFinset, inclX idx (yExt idx) := by
      dsimp [y, blockFinset]
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun j _ => by rw [hyExt_k j]
      · intro a _ b _ h; exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
    have hsq : ‖y‖ ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by
      rw [hsum_eq, sum_inclX_norm_sq, Finset.sum_image]
      · calc ∑ j : Fin (2 ^ k), ‖yExt ⟨k, j⟩‖ ^ 2
            = ∑ j : Fin (2 ^ k), ‖yj j‖ ^ 2 := Finset.sum_congr rfl fun j _ => by rw [hyExt_k j]
          _ ≤ ∑ _j : Fin (2 ^ k), ((5 / 4 : ℝ) / Real.sqrt (2 ^ k : ℝ)) ^ 2 :=
              Finset.sum_le_sum fun j _ =>
                sq_le_sq' (by linarith [norm_nonneg (yj j), show (0 : ℝ) ≤ (5 / 4 : ℝ) / Real.sqrt (2 ^ k : ℝ) by positivity])
                  (hnorm_yj j)
          _ = (2 ^ k : ℝ) * (((5 / 4 : ℝ) ^ 2) / (2 ^ k : ℝ)) := by
              simp [div_pow, Real.sq_sqrt hKR.le]
          _ = (5 / 4 : ℝ) ^ 2 := by field_simp
      · intro a _ b _ h; exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
    nlinarith [norm_nonneg y]
  -- Coordinatewise lower bound on ‖(U y) ⟨k, i⟩‖
  have hcoord_lo : ∀ i : Fin (2 ^ k),
      (3 / 4 : ℝ) * (1 / Real.sqrt (2 ^ k : ℝ)) * |∑ j : Fin (2 ^ k), walsh k i j * u i j| - η / Real.sqrt (2 ^ k : ℝ) ≤
        ‖(U y) ⟨k, i⟩‖ := by
    intro i
    have hQ_Uy : James.Q l (projX ⟨k, i⟩ (U y)) =
        (∑ j : Fin (2 ^ k), u i j • yj j) + (∑ j : Fin (2 ^ k), James.Q l (Wij (i, j) (yj j))) := by
      have h1 : projX ⟨k, i⟩ (U y) = ∑ j : Fin (2 ^ k), Uij (i, j) (yj j) := by
        simp only [y, map_sum, Uij, ContinuousLinearMap.comp_apply]
      rw [h1, map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hQyj : James.Q l (yj j) = yj j := by
        dsimp [yj]; rw [map_smul, map_sum]
        congr 1; refine Finset.sum_congr rfl fun r _ => by rw [map_smul, hQv r]
      have hsplit : Uij (i, j) (yj j) = u i j • yj j + Wij (i, j) (yj j) := by
        simp [Wij]
      rw [hsplit, map_add, map_smul, hQyj]
    have hmain_lo : (3 / 4 : ℝ) * (1 / Real.sqrt (2 ^ k : ℝ)) * |∑ j : Fin (2 ^ k), walsh k i j * u i j| ≤
        ‖∑ j : Fin (2 ^ k), u i j • yj j‖ := by
      have hrew : ∑ j : Fin (2 ^ k), u i j • yj j =
          ∑ r : Fin (2 ^ k), ((1 / Real.sqrt (2 ^ k : ℝ)) * ∑ j : Fin (2 ^ k), walsh k r j * u i j) • v r := by
        simp only [yj, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun j _ => by congr 1; ring
      rw [hrew]
      have h := hlo_v (fun r => (1 / Real.sqrt (2 ^ k : ℝ)) * ∑ j : Fin (2 ^ k), walsh k r j * u i j) i
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.sqrt (2 ^ k : ℝ))] at h
      linarith
    have herr_le : ‖∑ j : Fin (2 ^ k), James.Q l (Wij (i, j) (yj j))‖ ≤ η / Real.sqrt (2 ^ k : ℝ) := by
      have heach : ∀ j : Fin (2 ^ k), ‖James.Q l (Wij (i, j) (yj j))‖ ≤ (1 / Real.sqrt (2 ^ k : ℝ)) * (B * δ) := by
        intro j
        dsimp [yj]
        rw [map_smul, map_smul, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.sqrt (2 ^ k : ℝ))]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [map_sum, map_sum]
        calc ‖∑ r : Fin (2 ^ k), James.Q l (Wij (i, j) (walsh k r j • v r))‖
            ≤ ∑ r : Fin (2 ^ k), ‖James.Q l (Wij (i, j) (walsh k r j • v r))‖ := norm_sum_le _ _
          _ = ∑ r : Fin (2 ^ k), ‖James.Q l (Wij (i, j) (v r))‖ := by
              refine Finset.sum_congr rfl fun r _ => by
                rw [map_smul, map_smul, norm_smul, Real.norm_eq_abs, walsh_abs, one_mul]
          _ ≤ ∑ r : Fin (2 ^ k), (∑ t : Fin M, |b r t|) * δ :=
              Finset.sum_le_sum fun r _ => hQW_v i j r
          _ = (∑ r : Fin (2 ^ k), ∑ t : Fin M, |b r t|) * δ := by rw [← Finset.sum_mul]
          _ ≤ B * δ := mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) hδ.le
      calc ‖∑ j : Fin (2 ^ k), James.Q l (Wij (i, j) (yj j))‖
          ≤ ∑ j : Fin (2 ^ k), ‖James.Q l (Wij (i, j) (yj j))‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin (2 ^ k), (1 / Real.sqrt (2 ^ k : ℝ)) * (B * δ) := Finset.sum_le_sum fun j _ => heach j
        _ = (2 ^ k : ℝ) * ((1 / Real.sqrt (2 ^ k : ℝ)) * (B * δ)) := by simp
        _ = η / Real.sqrt (2 ^ k : ℝ) := by dsimp [δ]; field_simp
    have htri : ‖∑ j : Fin (2 ^ k), u i j • yj j‖ - ‖∑ j : Fin (2 ^ k), James.Q l (Wij (i, j) (yj j))‖ ≤
        ‖James.Q l (projX ⟨k, i⟩ (U y))‖ := by
      have h1 : ‖∑ j : Fin (2 ^ k), u i j • yj j‖ ≤
          ‖James.Q l (projX ⟨k, i⟩ (U y))‖ + ‖∑ j : Fin (2 ^ k), James.Q l (Wij (i, j) (yj j))‖ := by
        have : ∑ j : Fin (2 ^ k), u i j • yj j =
            James.Q l (projX ⟨k, i⟩ (U y)) - ∑ j : Fin (2 ^ k), James.Q l (Wij (i, j) (yj j)) := by
          rw [hQ_Uy]; abel
        rw [this]; exact norm_sub_le _ _
      linarith
    have hQle : ‖James.Q l (projX ⟨k, i⟩ (U y))‖ ≤ ‖(U y) ⟨k, i⟩‖ := James.norm_Q_le l _
    linarith
  -- Sum over i ∈ Fin (2^k) and apply Cauchy-Schwarz
  have hsum_abs : |∑ i : Fin (2 ^ k), ∑ j : Fin (2 ^ k), walsh k i j * u i j| ≤
      ∑ i : Fin (2 ^ k), |∑ j : Fin (2 ^ k), walsh k i j * u i j| := Finset.abs_sum_le_sum_abs _ _
  have hsum_norm : ∑ i : Fin (2 ^ k), ‖(U y) ⟨k, i⟩‖ ≤ Real.sqrt (2 ^ k : ℝ) * ‖U y‖ := by
    have hcs : (∑ i : Fin (2 ^ k), ‖(U y) ⟨k, i⟩‖) ^ 2 ≤ (2 ^ k : ℝ) * ∑ i : Fin (2 ^ k), ‖(U y) ⟨k, i⟩‖ ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (2 ^ k)))
        (fun _ => (1 : ℝ)) (fun i => ‖(U y) ⟨k, i⟩‖)
      simpa using h
    have hblock_le : ∑ i : Fin (2 ^ k), ‖(U y) ⟨k, i⟩‖ ^ 2 ≤ ‖U y‖ ^ 2 := by
      have h := sum_norm_sq_le_X (U y) blockFinset
      dsimp [blockFinset] at h
      rw [Finset.sum_image] at h
      · exact h
      · intro a _ b _ heq; exact eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    have hsq : (∑ i : Fin (2 ^ k), ‖(U y) ⟨k, i⟩‖) ^ 2 ≤ (Real.sqrt (2 ^ k : ℝ) * ‖U y‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hKR.le]
      exact hcs.trans (mul_le_mul_of_nonneg_left hblock_le hKR.le)
    have hnn1 : 0 ≤ ∑ i : Fin (2 ^ k), ‖(U y) ⟨k, i⟩‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hnn2 : 0 ≤ Real.sqrt (2 ^ k : ℝ) * ‖U y‖ := mul_nonneg hsqrtK.le (norm_nonneg _)
    nlinarith
  have hUy_le : ‖U y‖ ≤ (5 / 4 : ℝ) * ‖U‖ :=
    (U.le_opNorm y).trans (by nlinarith [norm_nonneg U])
  have hsum_lo : (3 / 4 : ℝ) * (1 / Real.sqrt (2 ^ k : ℝ)) * (∑ i : Fin (2 ^ k), |∑ j : Fin (2 ^ k), walsh k i j * u i j|) -
      (2 ^ k : ℝ) * (η / Real.sqrt (2 ^ k : ℝ)) ≤ ∑ i : Fin (2 ^ k), ‖(U y) ⟨k, i⟩‖ := by
    calc (3 / 4 : ℝ) * (1 / Real.sqrt (2 ^ k : ℝ)) * (∑ i : Fin (2 ^ k), |∑ j : Fin (2 ^ k), walsh k i j * u i j|) -
            (2 ^ k : ℝ) * (η / Real.sqrt (2 ^ k : ℝ))
        = ∑ i : Fin (2 ^ k), ((3 / 4 : ℝ) * (1 / Real.sqrt (2 ^ k : ℝ)) * |∑ j : Fin (2 ^ k), walsh k i j * u i j| -
            η / Real.sqrt (2 ^ k : ℝ)) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; simp
      _ ≤ ∑ i : Fin (2 ^ k), ‖(U y) ⟨k, i⟩‖ := Finset.sum_le_sum fun i _ => hcoord_lo i
  have hdiv_step : (1 / Real.sqrt (2 ^ k : ℝ)) *
      ((3 / 4 : ℝ) * (1 / Real.sqrt (2 ^ k : ℝ)) * (∑ i : Fin (2 ^ k), |∑ j : Fin (2 ^ k), walsh k i j * u i j|) -
        (2 ^ k : ℝ) * (η / Real.sqrt (2 ^ k : ℝ))) ≤
      (1 / Real.sqrt (2 ^ k : ℝ)) * (Real.sqrt (2 ^ k : ℝ) * ‖U y‖) :=
    mul_le_mul_of_nonneg_left (hsum_lo.trans hsum_norm) (by positivity)
  have hL_simp : (1 / Real.sqrt (2 ^ k : ℝ)) *
      ((3 / 4 : ℝ) * (1 / Real.sqrt (2 ^ k : ℝ)) * (∑ i : Fin (2 ^ k), |∑ j : Fin (2 ^ k), walsh k i j * u i j|) -
        (2 ^ k : ℝ) * (η / Real.sqrt (2 ^ k : ℝ))) =
      (3 / 4 : ℝ) * ((1 / (2 ^ k : ℝ)) * (∑ i : Fin (2 ^ k), |∑ j : Fin (2 ^ k), walsh k i j * u i j|)) - η := by
    field_simp
    rw [Real.sq_sqrt hKR.le]
  have hR_simp : (1 / Real.sqrt (2 ^ k : ℝ)) * (Real.sqrt (2 ^ k : ℝ) * ‖U y‖) = ‖U y‖ := by
    field_simp
  rw [hL_simp, hR_simp] at hdiv_step
  have hmono : (3 / 4 : ℝ) * ((1 / (2 ^ k : ℝ)) * |∑ i : Fin (2 ^ k), ∑ j : Fin (2 ^ k), walsh k i j * u i j|) ≤
      (3 / 4 : ℝ) * ((1 / (2 ^ k : ℝ)) * (∑ i : Fin (2 ^ k), |∑ j : Fin (2 ^ k), walsh k i j * u i j|)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_abs (by positivity)) (by norm_num)
  linarith

/-! #### Elementary Gram-Schmidt in ℓ_2(Idx) and finite-rank correlation upper bound -/

lemma summable_sub_sq {f g : Idx → ℝ}
    (hf : Summable fun idx => (f idx) ^ 2) (hg : Summable fun idx => (g idx) ^ 2) :
    Summable fun idx => (f idx - g idx) ^ 2 := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun idx => ?_)
    ((hf.mul_left 2).add (hg.mul_left 2))
  nlinarith [sq_nonneg (f idx + g idx)]

lemma summable_finset_sum_sq {ι : Type*} (s : Finset ι) (f : ι → Idx → ℝ)
    (hf : ∀ i ∈ s, Summable fun idx => (f i idx) ^ 2) :
    Summable fun idx => (∑ i ∈ s, f i idx) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun idx => ?_)
      ((h1.mul_left 2).add (h2.mul_left 2))
    rw [Finset.sum_insert ha]
    nlinarith [sq_nonneg (f a idx - ∑ i ∈ t, f i idx)]

lemma gram_schmidt_l2 :
    ∀ (r : ℕ) (w : Fin r → Idx → ℝ), (∀ t, Summable fun idx => (w t idx) ^ 2) →
      ∃ (d : ℕ) (e : Fin d → Idx → ℝ), d ≤ r ∧
        (∀ a, Summable fun idx => (e a idx) ^ 2) ∧
        (∀ a b, ∑' idx, e a idx * e b idx = if a = b then 1 else 0) ∧
        (∀ t : Fin r, ∃ coeff : Fin d → ℝ, ∀ idx, w t idx = ∑ a : Fin d, coeff a * e a idx) := by
  intro r
  induction r with
  | zero =>
    intro _ _
    exact ⟨0, Fin.elim0, le_rfl, fun a => a.elim0, fun a => a.elim0, fun t => t.elim0⟩
  | succ r ih =>
    intro w hw
    rcases ih (fun t : Fin r => w t.castSucc) (fun t => hw t.castSucc) with
      ⟨d, e, hdr, he_sum, he_ortho, he_span⟩
    let g : Idx → ℝ := w (Fin.last r)
    have hg_sum : Summable fun idx => (g idx) ^ 2 := hw (Fin.last r)
    let ip : Fin d → ℝ := fun a => ∑' idx, g idx * e a idx
    let proj : Idx → ℝ := fun idx => g idx - ∑ a : Fin d, ip a * e a idx
    have hproj_sum : Summable fun idx => (proj idx) ^ 2 := by
      refine summable_sub_sq hg_sum (summable_finset_sum_sq Finset.univ (fun a idx => ip a * e a idx) fun a _ => ?_)
      simpa [mul_pow] using (he_sum a).mul_left ((ip a) ^ 2)
    have hproj_ortho : ∀ b : Fin d, ∑' idx, proj idx * e b idx = 0 := by
      intro b
      have hterm_sum : ∀ a : Fin d, Summable fun idx => (ip a * e a idx) * e b idx := fun a => by
        have := (summable_mul_of_sq (he_sum a) (he_sum b)).mul_left (ip a)
        simpa [mul_assoc] using this
      have hsum_sum : Summable fun idx => (∑ a : Fin d, ip a * e a idx) * e b idx := by
        simpa [Finset.sum_mul] using summable_sum (s := Finset.univ) fun a _ => hterm_sum a
      have hge_sum : Summable fun idx => g idx * e b idx := summable_mul_of_sq hg_sum (he_sum b)
      have hsub : (fun idx => proj idx * e b idx) =
          fun idx => g idx * e b idx - (∑ a : Fin d, ip a * e a idx) * e b idx := by
        ext idx; dsimp [proj]; ring
      rw [hsub, hge_sum.tsum_sub hsum_sum]
      have htsum_eq : ∑' idx, (∑ a : Fin d, ip a * e a idx) * e b idx =
          ∑ a : Fin d, ip a * (∑' idx, e a idx * e b idx) := by
        simp_rw [Finset.sum_mul]
        rw [Summable.tsum_finsetSum (fun a _ => hterm_sum a)]
        refine Finset.sum_congr rfl fun a _ => by
          simp_rw [mul_assoc]; rw [tsum_mul_left]
      rw [htsum_eq]
      have hcoll : ∑ a : Fin d, ip a * (∑' idx, e a idx * e b idx) = ip b := by
        rw [Finset.sum_eq_single b]
        · rw [he_ortho b b]; simp
        · intro a _ hab; rw [he_ortho a b, if_neg hab, mul_zero]
        · intro h; exact absurd (Finset.mem_univ b) h
      rw [hcoll]; dsimp [ip]; ring
    set N : ℝ := ∑' idx, (proj idx) ^ 2
    have hN_nn : 0 ≤ N := tsum_nonneg fun _ => sq_nonneg _
    by_cases hN0 : N = 0
    · -- proj = 0 everywhere, so g is already in span(e)
      have hproj0 : ∀ idx, proj idx = 0 := by
        intro idx
        have hle : (proj idx) ^ 2 ≤ N := hproj_sum.le_tsum idx fun _ _ => sq_nonneg _
        rw [hN0] at hle
        exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
      refine ⟨d, e, by omega, he_sum, he_ortho, fun t => ?_⟩
      refine Fin.lastCases ?_ (fun t' => he_span t') t
      refine ⟨ip, fun idx => ?_⟩
      have h0 := hproj0 idx
      dsimp [proj, g] at h0
      linarith
    · -- Normalize proj and append
      have hNpos : 0 < N := lt_of_le_of_ne hN_nn (Ne.symm hN0)
      have hsqrtN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
      let enew : Idx → ℝ := fun idx => proj idx / Real.sqrt N
      let e' : Fin (d + 1) → Idx → ℝ := Fin.snoc e enew
      have henew_sum : Summable fun idx => (enew idx) ^ 2 := by
        have h1 : (fun idx => (enew idx) ^ 2) = fun idx => (1 / N) * (proj idx) ^ 2 := by
          ext idx; dsimp [enew]; rw [div_pow, Real.sq_sqrt hNpos.le]; ring
        rw [h1]; exact hproj_sum.mul_left _
      have he'_sum : ∀ a : Fin (d + 1), Summable fun idx => (e' a idx) ^ 2 := fun a =>
        Fin.lastCases (by simpa [e'] using henew_sum) (fun a' => by simpa [e'] using he_sum a') a
      have he'_ortho : ∀ a b : Fin (d + 1), ∑' idx, e' a idx * e' b idx = if a = b then 1 else 0 := by
        intro a b
        refine Fin.lastCases ?_ (fun a' => ?_) a
        · refine Fin.lastCases ?_ (fun b' => ?_) b
          · simp only [e', Fin.snoc_last, ↓reduceIte]
            have h1 : (fun idx => enew idx * enew idx) = fun idx => (1 / N) * (proj idx) ^ 2 := by
              ext idx; dsimp [enew]; rw [div_mul_div_comm, Real.mul_self_sqrt hNpos.le]; ring
            rw [h1, tsum_mul_left, one_div_mul_eq_div]; exact div_self hNpos.ne'
          · simp only [e', Fin.snoc_last, Fin.snoc_castSucc, if_neg (Fin.castSucc_lt_last b').ne']
            have h1 : (fun idx => enew idx * e b' idx) = fun idx => (1 / Real.sqrt N) * (proj idx * e b' idx) := by
              ext idx; dsimp [enew]; ring
            rw [h1, tsum_mul_left, hproj_ortho b', mul_zero]
        · refine Fin.lastCases ?_ (fun b' => ?_) b
          · simp only [e', Fin.snoc_last, Fin.snoc_castSucc, if_neg (Fin.castSucc_lt_last a').ne]
            have h1 : (fun idx => e a' idx * enew idx) = fun idx => (1 / Real.sqrt N) * (proj idx * e a' idx) := by
              ext idx; dsimp [enew]; ring
            rw [h1, tsum_mul_left, hproj_ortho a', mul_zero]
          · simp only [e', Fin.snoc_castSucc, Fin.castSucc_inj]
            exact he_ortho a' b'
      refine ⟨d + 1, e', by omega, he'_sum, he'_ortho, fun t => ?_⟩
      refine Fin.lastCases ?_ (fun t' => ?_) t
      · refine ⟨Fin.snoc ip (Real.sqrt N), fun idx => ?_⟩
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, e', enew]
        have hmul : Real.sqrt N * (proj idx / Real.sqrt N) = proj idx := mul_div_cancel₀ _ hsqrtN.ne'
        rw [hmul]; dsimp [proj, g]; ring
      · rcases he_span t' with ⟨coeff, hcoeff⟩
        refine ⟨Fin.snoc coeff 0, fun idx => ?_⟩
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, e', zero_mul, add_zero]
        exact hcoeff idx

lemma finite_rank_corr_bound (S : X →L[ℝ] X) (r : ℕ)
    (v : Fin r → StrongDual ℝ (StrongDual ℝ X))
    (hS : ∀ ξ : StrongDual ℝ (StrongDual ℝ X), ∃ (c : Fin r → ℝ) (y : X),
      ξ.comp ((ContinuousLinearMap.compL ℝ X X ℝ).flip S) =
        ∑ t, c t • v t + NormedSpace.inclusionInDoubleDual ℝ X y) (k : ℕ) :
    let s : Fin (2 ^ k) → Fin (2 ^ k) → ℝ := fun i j =>
      coord ⟨k, i⟩ (pushBidual S (pushBidual (inclX ⟨k, j⟩) James.one))
    (1 / (2 ^ k : ℝ)) * |∑ i : Fin (2 ^ k), ∑ j : Fin (2 ^ k), walsh k i j * s i j| ≤
      (r : ℝ) * ‖S‖ / Real.sqrt (2 ^ k : ℝ) := by
  intro s
  have hKR : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  have hsqrtK : 0 < Real.sqrt (2 ^ k : ℝ) := Real.sqrt_pos.mpr hKR
  let w : Fin r → Idx → ℝ := fun t idx => coord idx (v t)
  rcases gram_schmidt_l2 r w (fun t => summable_coord_sq (v t)) with
    ⟨d, e, hdr, he_sum, he_ortho, he_span⟩
  let ξj : Fin (2 ^ k) → StrongDual ℝ (StrongDual ℝ X) := fun j => pushBidual (inclX ⟨k, j⟩) James.one
  let α : Fin d → Fin (2 ^ k) → ℝ := fun a j => ∑' idx, e a idx * coord idx (pushBidual S (ξj j))
  -- Expand coord idx (pushBidual S (ξj j)) in the orthonormal basis e
  have hexpand : ∀ (j : Fin (2 ^ k)) (idx : Idx),
      coord idx (pushBidual S (ξj j)) = ∑ a : Fin d, α a j * e a idx := by
    intro j
    rcases hS (ξj j) with ⟨c, y, hEq⟩
    have hcoord_eq : ∀ idx, coord idx (pushBidual S (ξj j)) = ∑ t : Fin r, c t * w t idx := by
      intro idx
      have hpb : pushBidual S (ξj j) = ∑ t : Fin r, c t • v t + NormedSpace.inclusionInDoubleDual ℝ X y := hEq
      rw [hpb, map_add, coord_incl, add_zero, map_sum]
      refine Finset.sum_congr rfl fun t _ => by rw [map_smul, smul_eq_mul]
    choose coeff hcoeff using he_span
    let β : Fin d → ℝ := fun a => ∑ t : Fin r, c t * coeff t a
    have hrepr : ∀ idx, coord idx (pushBidual S (ξj j)) = ∑ a : Fin d, β a * e a idx := by
      intro idx
      rw [hcoord_eq idx]
      simp_rw [hcoeff, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => by rw [← Finset.sum_mul]
    have hα_eq : ∀ a : Fin d, α a j = β a := by
      intro a
      dsimp only [α]
      simp_rw [hrepr, Finset.mul_sum]
      have hterm : ∀ b : Fin d, Summable fun idx => e a idx * (β b * e b idx) := fun b => by
        have h1 : (fun idx => e a idx * (β b * e b idx)) = fun idx => β b * (e a idx * e b idx) := by
          ext idx; ring
        rw [h1]; exact (summable_mul_of_sq (he_sum a) (he_sum b)).mul_left _
      rw [Summable.tsum_finsetSum (fun b _ => hterm b)]
      rw [Finset.sum_eq_single a]
      · have h1 : (fun idx => e a idx * (β a * e a idx)) = fun idx => β a * (e a idx * e a idx) := by
          ext idx; ring
        rw [h1, tsum_mul_left, he_ortho a a]; simp
      · intro b _ hba
        have h1 : (fun idx => e a idx * (β b * e b idx)) = fun idx => β b * (e a idx * e b idx) := by
          ext idx; ring
        rw [h1, tsum_mul_left, he_ortho a b, if_neg (Ne.symm hba), mul_zero]
      · intro h; exact absurd (Finset.mem_univ a) h
    intro idx
    rw [hrepr idx]
    refine Finset.sum_congr rfl fun a _ => by rw [hα_eq a]
  -- Bound ∑ j, (α a j)^2 ≤ ‖S‖^2 for every a : Fin d
  have hα_l2 : ∀ a : Fin d, ∑ j : Fin (2 ^ k), (α a j) ^ 2 ≤ ‖S‖ ^ 2 := by
    intro a
    let ξ : StrongDual ℝ (StrongDual ℝ X) := ∑ j : Fin (2 ^ k), α a j • ξj j
    have hξ_norm : ‖ξ‖ ≤ Real.sqrt (∑ j : Fin (2 ^ k), (α a j) ^ 2) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun φ => ?_
      have hval : ξ φ = ∑ j : Fin (2 ^ k), α a j * James.one (φ.comp (inclX ⟨k, j⟩)) := by
        simp only [ξ, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
          Pi.smul_apply, smul_eq_mul, ξj, pushBidual_apply_apply]
      rw [Real.norm_eq_abs, hval]
      calc |∑ j : Fin (2 ^ k), α a j * James.one (φ.comp (inclX ⟨k, j⟩))|
          ≤ ∑ j : Fin (2 ^ k), |α a j| * |James.one (φ.comp (inclX ⟨k, j⟩))| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by rw [abs_mul])
        _ ≤ ∑ j : Fin (2 ^ k), |α a j| * ‖φ.comp (inclX ⟨k, j⟩)‖ := by
            refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have h1 := James.one.le_opNorm (φ.comp (inclX ⟨k, j⟩))
            have h2 := James.opNorm_one_le_one
            rw [Real.norm_eq_abs] at h1
            nlinarith [norm_nonneg (φ.comp (inclX ⟨k, j⟩))]
        _ ≤ Real.sqrt (∑ j : Fin (2 ^ k), |α a j| ^ 2) * Real.sqrt (∑ j : Fin (2 ^ k), ‖φ.comp (inclX ⟨k, j⟩)‖ ^ 2) := by
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (2 ^ k)))
              (fun j => |α a j|) (fun j => ‖φ.comp (inclX ⟨k, j⟩)‖)
            have hnn1 : 0 ≤ ∑ j : Fin (2 ^ k), |α a j| * ‖φ.comp (inclX ⟨k, j⟩)‖ :=
              Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)
            have hnn2 : 0 ≤ Real.sqrt (∑ j : Fin (2 ^ k), |α a j| ^ 2) *
                Real.sqrt (∑ j : Fin (2 ^ k), ‖φ.comp (inclX ⟨k, j⟩)‖ ^ 2) :=
              mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
            have hsq : (∑ j : Fin (2 ^ k), |α a j| * ‖φ.comp (inclX ⟨k, j⟩)‖) ^ 2 ≤
                (Real.sqrt (∑ j : Fin (2 ^ k), |α a j| ^ 2) *
                  Real.sqrt (∑ j : Fin (2 ^ k), ‖φ.comp (inclX ⟨k, j⟩)‖ ^ 2)) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
                Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
              exact hcs
            nlinarith
        _ ≤ Real.sqrt (∑ j : Fin (2 ^ k), (α a j) ^ 2) * ‖φ‖ := by
            simp_rw [sq_abs]
            refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
            rw [Real.sqrt_le_iff]
            refine ⟨norm_nonneg φ, ?_⟩
            let sK : Finset Idx := Finset.univ.image fun j : Fin (2 ^ k) => (⟨k, j⟩ : Idx)
            have h := dual_sum_opNorm_sq_le φ sK
            dsimp [sK] at h
            rw [Finset.sum_image] at h
            · exact h
            · intro j₁ _ j₂ _ heq; exact eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    have hsum_eq : ∑ j : Fin (2 ^ k), (α a j) ^ 2 = ∑' idx, e a idx * coord idx (pushBidual S ξ) := by
      have hterm : ∀ j : Fin (2 ^ k), Summable fun idx => α a j * (e a idx * coord idx (pushBidual S (ξj j))) := fun j =>
        (summable_mul_of_sq (he_sum a) (summable_coord_sq (pushBidual S (ξj j)))).mul_left _
      have h1 : ∑ j : Fin (2 ^ k), (α a j) ^ 2 = ∑ j : Fin (2 ^ k), ∑' idx, α a j * (e a idx * coord idx (pushBidual S (ξj j))) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [sq, tsum_mul_left]
      rw [h1, ← Summable.tsum_finsetSum (fun j _ => hterm j)]
      congr 1; ext idx
      simp only [ξ, map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hcs_tsum : |∑' idx, e a idx * coord idx (pushBidual S ξ)| ≤
        Real.sqrt (∑' idx, (e a idx) ^ 2) * Real.sqrt (∑' idx, (coord idx (pushBidual S ξ)) ^ 2) :=
      abs_tsum_mul_le (he_sum a) (summable_coord_sq (pushBidual S ξ))
    have he_norm1 : ∑' idx, (e a idx) ^ 2 = 1 := by
      simpa [sq] using he_ortho a a
    have hcoord_le : ∑' idx, (coord idx (pushBidual S ξ)) ^ 2 ≤ ‖pushBidual S ξ‖ ^ 2 :=
      (summable_coord_sq (pushBidual S ξ)).tsum_le_of_sum_le fun s' =>
        sum_sq_coord_le_norm_sq (pushBidual S ξ) s'
    have hpb_nn : 0 ≤ ‖pushBidual S ξ‖ := ContinuousLinearMap.opNorm_nonneg (pushBidual S ξ)
    have hmain_ineq : ∑ j : Fin (2 ^ k), (α a j) ^ 2 ≤ ‖S‖ * Real.sqrt (∑ j : Fin (2 ^ k), (α a j) ^ 2) := by
      calc ∑ j : Fin (2 ^ k), (α a j) ^ 2
          = ∑' idx, e a idx * coord idx (pushBidual S ξ) := hsum_eq
        _ ≤ |∑' idx, e a idx * coord idx (pushBidual S ξ)| := le_abs_self _
        _ ≤ Real.sqrt (∑' idx, (e a idx) ^ 2) * Real.sqrt (∑' idx, (coord idx (pushBidual S ξ)) ^ 2) := hcs_tsum
        _ = Real.sqrt (∑' idx, (coord idx (pushBidual S ξ)) ^ 2) := by rw [he_norm1, Real.sqrt_one, one_mul]
        _ ≤ ‖pushBidual S ξ‖ := Real.sqrt_le_iff.mpr ⟨hpb_nn, hcoord_le⟩
        _ ≤ ‖S‖ * ‖ξ‖ := (norm_pushBidual_le S ξ).trans_eq (mul_comm _ _)
        _ ≤ ‖S‖ * Real.sqrt (∑ j : Fin (2 ^ k), (α a j) ^ 2) := mul_le_mul_of_nonneg_left hξ_norm (norm_nonneg S)
    set T := ∑ j : Fin (2 ^ k), (α a j) ^ 2
    have hTnn : 0 ≤ T := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsqrt_le : Real.sqrt T ≤ ‖S‖ := by
      by_cases hT0 : T = 0
      · rw [hT0, Real.sqrt_zero]; exact norm_nonneg S
      · have hTpos : 0 < Real.sqrt T := Real.sqrt_pos.mpr (lt_of_le_of_ne hTnn (Ne.symm hT0))
        have hTsq : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hTnn
        nlinarith
    calc T = (Real.sqrt T) ^ 2 := (Real.sq_sqrt hTnn).symm
      _ ≤ ‖S‖ ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg T, norm_nonneg S]) hsqrt_le
  -- Bound the double sum via rank-1 decomposition + Walsh orthogonality
  have hsum_decomp : ∑ i : Fin (2 ^ k), ∑ j : Fin (2 ^ k), walsh k i j * s i j =
      ∑ a : Fin d, ∑ i : Fin (2 ^ k), e a ⟨k, i⟩ * (∑ j : Fin (2 ^ k), walsh k i j * α a j) := by
    have hs_eq : ∀ i j : Fin (2 ^ k), s i j = ∑ a : Fin d, α a j * e a ⟨k, i⟩ := fun i j => hexpand j ⟨k, i⟩
    calc ∑ i : Fin (2 ^ k), ∑ j : Fin (2 ^ k), walsh k i j * s i j
        = ∑ i : Fin (2 ^ k), ∑ j : Fin (2 ^ k), ∑ a : Fin d, walsh k i j * (α a j * e a ⟨k, i⟩) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hs_eq i j, Finset.mul_sum]
      _ = ∑ i : Fin (2 ^ k), ∑ a : Fin d, ∑ j : Fin (2 ^ k), walsh k i j * (α a j * e a ⟨k, i⟩) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ a : Fin d, ∑ i : Fin (2 ^ k), ∑ j : Fin (2 ^ k), walsh k i j * (α a j * e a ⟨k, i⟩) := Finset.sum_comm
      _ = ∑ a : Fin d, ∑ i : Fin (2 ^ k), e a ⟨k, i⟩ * (∑ j : Fin (2 ^ k), walsh k i j * α a j) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
  have heach_a : ∀ a : Fin d,
      |∑ i : Fin (2 ^ k), e a ⟨k, i⟩ * (∑ j : Fin (2 ^ k), walsh k i j * α a j)| ≤ Real.sqrt (2 ^ k : ℝ) * ‖S‖ := by
    intro a
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (2 ^ k)))
      (fun i => e a ⟨k, i⟩) (fun i => ∑ j : Fin (2 ^ k), walsh k i j * α a j)
    have he_le1 : ∑ i : Fin (2 ^ k), (e a ⟨k, i⟩) ^ 2 ≤ 1 := by
      let sK : Finset Idx := Finset.univ.image fun i : Fin (2 ^ k) => (⟨k, i⟩ : Idx)
      have h1 : ∑ idx ∈ sK, (e a idx) ^ 2 ≤ ∑' idx, (e a idx) ^ 2 :=
        (he_sum a).sum_le_tsum sK fun _ _ => sq_nonneg _
      have h2 : ∑' idx, (e a idx) ^ 2 = 1 := by simpa [sq] using he_ortho a a
      dsimp [sK] at h1
      rw [Finset.sum_image] at h1
      · linarith
      · intro i₁ _ i₂ _ heq; exact eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    have hwalsh : ∑ i : Fin (2 ^ k), (∑ j : Fin (2 ^ k), walsh k i j * α a j) ^ 2 ≤ (2 ^ k : ℝ) * ‖S‖ ^ 2 := by
      rw [walsh_l2_norm_sq k (fun j => α a j)]
      exact mul_le_mul_of_nonneg_left (hα_l2 a) hKR.le
    have hsq : |∑ i : Fin (2 ^ k), e a ⟨k, i⟩ * (∑ j : Fin (2 ^ k), walsh k i j * α a j)| ^ 2 ≤
        (Real.sqrt (2 ^ k : ℝ) * ‖S‖) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt hKR.le]
      calc (∑ i : Fin (2 ^ k), e a ⟨k, i⟩ * (∑ j : Fin (2 ^ k), walsh k i j * α a j)) ^ 2
          ≤ (∑ i : Fin (2 ^ k), (e a ⟨k, i⟩) ^ 2) * (∑ i : Fin (2 ^ k), (∑ j : Fin (2 ^ k), walsh k i j * α a j) ^ 2) := hcs
        _ ≤ 1 * ((2 ^ k : ℝ) * ‖S‖ ^ 2) :=
            mul_le_mul he_le1 hwalsh (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_one
        _ = (2 ^ k : ℝ) * ‖S‖ ^ 2 := one_mul _
    nlinarith [abs_nonneg (∑ i : Fin (2 ^ k), e a ⟨k, i⟩ * (∑ j : Fin (2 ^ k), walsh k i j * α a j)),
      mul_nonneg hsqrtK.le (norm_nonneg S)]
  have htotal : |∑ i : Fin (2 ^ k), ∑ j : Fin (2 ^ k), walsh k i j * s i j| ≤ (r : ℝ) * (Real.sqrt (2 ^ k : ℝ) * ‖S‖) := by
    rw [hsum_decomp]
    calc |∑ a : Fin d, ∑ i : Fin (2 ^ k), e a ⟨k, i⟩ * (∑ j : Fin (2 ^ k), walsh k i j * α a j)|
        ≤ ∑ a : Fin d, |∑ i : Fin (2 ^ k), e a ⟨k, i⟩ * (∑ j : Fin (2 ^ k), walsh k i j * α a j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : Fin d, (Real.sqrt (2 ^ k : ℝ) * ‖S‖) := Finset.sum_le_sum fun a _ => heach_a a
      _ = (d : ℝ) * (Real.sqrt (2 ^ k : ℝ) * ‖S‖) := by simp
      _ ≤ (r : ℝ) * (Real.sqrt (2 ^ k : ℝ) * ‖S‖) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hdr) (mul_nonneg hsqrtK.le (norm_nonneg S))
  calc (1 / (2 ^ k : ℝ)) * |∑ i : Fin (2 ^ k), ∑ j : Fin (2 ^ k), walsh k i j * s i j|
      ≤ (1 / (2 ^ k : ℝ)) * ((r : ℝ) * (Real.sqrt (2 ^ k : ℝ) * ‖S‖)) :=
        mul_le_mul_of_nonneg_left htotal (by positivity)
    _ = (r : ℝ) * ‖S‖ / Real.sqrt (2 ^ k : ℝ) := by
        field_simp
        rw [Real.sq_sqrt hKR.le]
        ring

end MO238324

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_238324.main) := by
  intro hmain
  have hiff := hmain ℝ MO238324.X MO238324.X MO238324.walshOp
  have hlhs := hiff.mpr MO238324.walshOp_satisfies_rhs
  rcases hlhs (1 / 4 : ℝ) (by norm_num) with ⟨S, hdist, r, v, hS⟩
  -- Choose k large enough that (r : ℝ) * ‖S‖ / √(2^k) < 1 / 2
  obtain ⟨m, hm⟩ := exists_nat_gt ((2 * (r : ℝ) * ‖S‖ + 1) ^ 2)
  set k := m
  have hpow : (m : ℝ) < (2 ^ k : ℝ) := by exact_mod_cast Nat.lt_two_pow_self (n := m)
  have hsqrt_gt : 2 * (r : ℝ) * ‖S‖ + 1 < Real.sqrt (2 ^ k : ℝ) := by
    have hnn : 0 ≤ 2 * (r : ℝ) * ‖S‖ + 1 := by positivity
    rw [Real.lt_sqrt hnn]
    linarith
  have hsqrt_pos : 0 < Real.sqrt (2 ^ k : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hS_corr := MO238324.finite_rank_corr_bound S r v hS k
  have hU_corr := MO238324.walsh_block_corr_le (MO238324.walshOp - S) k
  -- Compute walshOp's correlation on block k: equals 1!
  have hW_corr : (1 / (2 ^ k : ℝ)) *
      (∑ i : Fin (2 ^ k), ∑ j : Fin (2 ^ k), MO238324.walsh k i j *
        MO238324.coord ⟨k, i⟩ (MO238324.pushBidual MO238324.walshOp
          (MO238324.pushBidual (MO238324.inclX ⟨k, j⟩) MO238324.James.one))) = 1 := by
    have hentry : ∀ i j : Fin (2 ^ k),
        MO238324.coord ⟨k, i⟩ (MO238324.pushBidual MO238324.walshOp
          (MO238324.pushBidual (MO238324.inclX ⟨k, j⟩) MO238324.James.one)) =
          MO238324.walsh k i j / (2 ^ k : ℝ) := by
      intro i j
      rw [MO238324.walshOp_coord]
      simp_rw [MO238324.coord_incl_one]
      rw [Finset.sum_eq_single j]
      · simp [div_eq_inv_mul]
      · intro j' _ hne
        have hne' : (⟨k, j'⟩ : MO238324.Idx) ≠ ⟨k, j⟩ := fun h => hne (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
        simp [hne']
      · intro h; exact absurd (Finset.mem_univ j) h
    simp_rw [hentry]
    have hsum : ∑ i : Fin (2 ^ k), ∑ j : Fin (2 ^ k),
        MO238324.walsh k i j * (MO238324.walsh k i j / (2 ^ k : ℝ)) = (2 ^ k : ℝ) := by
      have hterm : ∀ i j : Fin (2 ^ k),
          MO238324.walsh k i j * (MO238324.walsh k i j / (2 ^ k : ℝ)) = 1 / (2 ^ k : ℝ) := by
        intro i j
        rw [mul_div_assoc', ← sq, MO238324.walsh_sq]
      simp_rw [hterm]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      field_simp
    rw [hsum]
    field_simp
  -- Relate walshOp - S correlation to walshOp correlation minus S correlation
  have hdiff_corr :
      ∑ i : Fin (2 ^ k), ∑ j : Fin (2 ^ k), MO238324.walsh k i j *
        MO238324.coord ⟨k, i⟩ (MO238324.pushBidual (MO238324.walshOp - S)
          (MO238324.pushBidual (MO238324.inclX ⟨k, j⟩) MO238324.James.one)) =
      (∑ i : Fin (2 ^ k), ∑ j : Fin (2 ^ k), MO238324.walsh k i j *
        MO238324.coord ⟨k, i⟩ (MO238324.pushBidual MO238324.walshOp
          (MO238324.pushBidual (MO238324.inclX ⟨k, j⟩) MO238324.James.one))) -
      (∑ i : Fin (2 ^ k), ∑ j : Fin (2 ^ k), MO238324.walsh k i j *
        MO238324.coord ⟨k, i⟩ (MO238324.pushBidual S
          (MO238324.pushBidual (MO238324.inclX ⟨k, j⟩) MO238324.James.one))) := by
    simp_rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hpb : MO238324.pushBidual (MO238324.walshOp - S)
          (MO238324.pushBidual (MO238324.inclX ⟨k, j⟩) MO238324.James.one) =
        MO238324.pushBidual MO238324.walshOp
          (MO238324.pushBidual (MO238324.inclX ⟨k, j⟩) MO238324.James.one) -
        MO238324.pushBidual S
          (MO238324.pushBidual (MO238324.inclX ⟨k, j⟩) MO238324.James.one) := by
      ext φ; simp
    rw [hpb, MO238324.coord_sub, mul_sub]
  have hS_lt_half : (r : ℝ) * ‖S‖ / Real.sqrt (2 ^ k : ℝ) < 1 / 2 := by
    rw [div_lt_iff₀ hsqrt_pos]
    linarith
  have hU_lt : (1 / (2 ^ k : ℝ)) *
      |∑ i : Fin (2 ^ k), ∑ j : Fin (2 ^ k), MO238324.walsh k i j *
        MO238324.coord ⟨k, i⟩ (MO238324.pushBidual (MO238324.walshOp - S)
          (MO238324.pushBidual (MO238324.inclX ⟨k, j⟩) MO238324.James.one))| < 5 / 12 := by
    calc _ ≤ (5 / 3 : ℝ) * ‖MO238324.walshOp - S‖ := hU_corr
      _ < (5 / 3 : ℝ) * (1 / 4 : ℝ) := mul_lt_mul_of_pos_left hdist (by norm_num)
      _ = 5 / 12 := by norm_num
  have htri : 1 - (1 / (2 ^ k : ℝ)) *
      |∑ i : Fin (2 ^ k), ∑ j : Fin (2 ^ k), MO238324.walsh k i j *
        MO238324.coord ⟨k, i⟩ (MO238324.pushBidual S
          (MO238324.pushBidual (MO238324.inclX ⟨k, j⟩) MO238324.James.one))| ≤
      (1 / (2 ^ k : ℝ)) *
      |∑ i : Fin (2 ^ k), ∑ j : Fin (2 ^ k), MO238324.walsh k i j *
        MO238324.coord ⟨k, i⟩ (MO238324.pushBidual (MO238324.walshOp - S)
          (MO238324.pushBidual (MO238324.inclX ⟨k, j⟩) MO238324.James.one))| := by
    rw [hdiff_corr]
    set A := ∑ i : Fin (2 ^ k), ∑ j : Fin (2 ^ k), MO238324.walsh k i j *
      MO238324.coord ⟨k, i⟩ (MO238324.pushBidual MO238324.walshOp
        (MO238324.pushBidual (MO238324.inclX ⟨k, j⟩) MO238324.James.one))
    set B := ∑ i : Fin (2 ^ k), ∑ j : Fin (2 ^ k), MO238324.walsh k i j *
      MO238324.coord ⟨k, i⟩ (MO238324.pushBidual S
        (MO238324.pushBidual (MO238324.inclX ⟨k, j⟩) MO238324.James.one))
    have hA : (1 / (2 ^ k : ℝ)) * A = 1 := hW_corr
    have hab : A - |B| ≤ |A - B| := by
      have h1 : A - B ≤ |A - B| := le_abs_self _
      have h2 : B ≤ |B| := le_abs_self _
      linarith
    have hmul : (1 / (2 ^ k : ℝ)) * (A - |B|) ≤ (1 / (2 ^ k : ℝ)) * |A - B| :=
      mul_le_mul_of_nonneg_left hab (by positivity)
    linarith
  linarith
