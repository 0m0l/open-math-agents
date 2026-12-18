import OMAReductions.R_Catalan_pillais_conjecture_R2
import Mathlib

/-
# A uniform bound for the weighted diagonal in Pillai's conjecture

The equal-exponent case is classical. See the parent reduction and
Shorey, Publ. Math. Debrecen 56 (2000), section 2. This proof uses a
two-block interpolation argument. The alternant and perturbation
lemmas are adapted from the author's A387890 R1.H3 solution.

After interchanging the sides if necessary, take 0 < a < b. The result
in DiagP.ordered applies to every positive exponent, including composite
ones, and needs neither coprimality condition.

Write L = log(b/a), z = (b/a)^(1/p), n = ceil(log y) and choose m of
order sqrt(p) with a large constant depending on the coefficients.
Use nodes ip+j with 0 ≤ i < n and 0 ≤ j < 2m. Start with two blocks of
binomial rows at the nodes, the second weighted by z^(ip+j).

* A Schur polynomial estimate bounds the determinant. Deleting two
  nodes controls the minors for a one-column replacement.
* Replacing the exact weight by (b/a)^i (x/y)^j perturbs the matrix
  by an idempotent projection times a small diagonal, after a basis
  change. The new determinant remains nonzero.
* Clearing denominators gives a nonzero integer of absolute value
  below one for all sufficiently large p.
-/

section
noncomputable section
namespace Alternant

def mat {k : ℕ} (S : Fin (2*k) → ℕ) (y : ℝ) :
    Matrix (Bool × Fin k) (Fin (2*k)) ℝ :=
  Matrix.of fun i j => ((S j).choose i.2.val : ℝ) * if i.1 then y ^ S j else 1

def index (k : ℕ) : (Bool × Fin k) ≃ Fin (2*k) :=
  (Equiv.prodCongr (Fintype.equivFinOfCardEq (α := Bool) (show Fintype.card Bool = 2 by simp)) (Equiv.refl _)).trans finProdFinEquiv

def matD {k : ℕ} (S : Fin (2*k) → ℕ) (y : ℝ) : Matrix (Fin (2*k)) (Fin (2*k)) ℝ :=
  (mat S y).submatrix (index k).symm id

def block (k : ℕ) (y : ℝ) (i : Fin (2*k)) : ℝ := if i.val < k then 1 else y
end Alternant
end
end

section
noncomputable section

namespace Alternant

variable {n : ℕ}

def vand (X : Fin n → ℝ) : ℝ := ∏ j, ∏ i ∈ Finset.Iio j, (X j-X i)

def branches (S : Fin (n+1) → ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset (fun i => Finset.Ico (S i.castSucc) (S i.succ))

def degree (S : Fin (n+1) → ℕ) (Z : Fin n → ℕ) : ℕ :=
  S 0 + ∑ i, (S i.succ - 1 - Z i)

def schur : {n : ℕ} → (Fin n → ℕ) → (Fin n → ℝ) → ℝ
  | 0, _, _ => 1
  | n+1, S, X => ∑ Z ∈ branches S, X (Fin.last n) ^ degree S Z * schur Z (X ∘ Fin.castSucc)

theorem vand_succ (X : Fin (n+1) → ℝ) :
    vand X = vand (X ∘ Fin.castSucc) * ∏ j : Fin n, (X (Fin.last n) - X j.castSucc) := by
  unfold vand
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.prod_Iio_castSucc, Fin.Iio_last_eq_map, Finset.prod_map,
    Fin.coe_castSuccEmb, Function.comp_apply]

theorem mem_branches {S : Fin (n+1) → ℕ} {Z : Fin n → ℕ} :
    Z ∈ branches S ↔ ∀ i, S i.castSucc ≤ Z i ∧ Z i < S i.succ := by
  simp [branches, Fintype.mem_piFinset]

theorem strict_branch {S : Fin (n+1) → ℕ} {Z : Fin n → ℕ}
    (hs : StrictMono S) (hz : Z ∈ branches S) : StrictMono Z := by
  intro i j hij
  have hh : i.succ ≤ j.castSucc := Fin.le_def.mpr hij
  exact lt_of_lt_of_le ((mem_branches.mp hz) i).2
    ((hs.monotone hh).trans ((mem_branches.mp hz) j).1)

open Matrix

/-- Subtract a multiple of each preceding row, so the last column has only one entry. -/
private theorem det_step (S : Fin (n+1) → ℕ) (X : Fin (n+1) → ℝ) (hs : StrictMono S) :
    let x := X (Fin.last n)
    (Matrix.of fun i j => X j ^ S i).det =
      x ^ S 0 * (∏ j : Fin n, (x-X j.castSucc)) *
        (Matrix.of fun i j : Fin n =>
          ∑ z ∈ Finset.Ico (S i.castSucc) (S i.succ),
            X j.castSucc ^ z * x ^ (S i.succ - 1 - z)).det := by
  let x := X (Fin.last n)
  let A := Matrix.of fun i j => X j ^ S i
  let G := Matrix.of fun (i : Fin n) (j : Fin (n+1)) =>
      ∑ z ∈ Finset.Ico (S i.castSucc) (S i.succ), X j ^ z * x ^ (S i.succ - 1 - z)
  let B : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
    Matrix.of (Fin.cons (A 0) (fun i j => (X j-x)*G i j))
  have hd : A.det = B.det := by
    refine det_eq_of_forall_row_eq_smul_add_pred
      (fun i => x ^ (S i.succ - S i.castSucc)) (fun _ => by simp [B]) ?_
    intro i j
    simp only [B, A, G, of_apply, Fin.cons_succ]
    rw [mul_geom_sum₂_Ico _ _ (hs (show i.castSucc < i.succ from Fin.castSucc_lt_succ)).le]
    ring
  have hm : B.submatrix Fin.succ Fin.castSucc =
      Matrix.of (fun i j => (X j.castSucc-x) * G i j.castSucc) := by
    ext i j
    simp [B]
  have hprod : (-1:ℝ)^n * (∏ j : Fin n, (X j.castSucc-x)) =
      ∏ j : Fin n, (x-X j.castSucc) := by
    rw [show (-1:ℝ)^n = ∏ _j : Fin n, (-1:ℝ) by simp, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    ring
  have hrow : (B.submatrix Fin.succ Fin.castSucc).det =
      (∏ j : Fin n, (X j.castSucc-x)) * (Matrix.of fun i j : Fin n => G i j.castSucc).det := by
    rw [hm]
    exact det_mul_row (fun j : Fin n => X j.castSucc-x) (Matrix.of (fun i j => G i j.castSucc))
  dsimp only
  rw [hd, det_succ_column B (Fin.last n), Finset.sum_eq_single 0 _ (by simp)]
  · rw [Fin.succAbove_zero, Fin.succAbove_last, hrow,
      show B 0 (Fin.last n) = x ^ S 0 by simp [B,A,x],
      Fin.val_zero, Fin.val_last, zero_add]
    rw [← hprod]
    simp only [G, of_apply, x]
    ring
  · intro i _ hi
    obtain ⟨j,rfl⟩ := i.eq_succ_of_ne_zero hi
    simp [B,x]

private theorem det_expand (S : Fin (n+1) → ℕ) (X : Fin n → ℝ) (x : ℝ) :
    (Matrix.of fun i j : Fin n =>
        ∑ z ∈ Finset.Ico (S i.castSucc) (S i.succ), X j ^ z * x ^ (S i.succ - 1 - z)).det =
      ∑ Z ∈ branches S, x ^ (∑ i, (S i.succ - 1 - Z i)) *
        (Matrix.of fun i j => X j ^ Z i).det := by
  let f (i : Fin n) (z : ℕ) (j : Fin n) := X j ^ z * x ^ (S i.succ - 1 - z)
  have he := (detRowAlternating (n := Fin n) (R := ℝ)).toMultilinearMap.map_sum_finset
    (α := fun _ => ℕ) f (fun i => Finset.Ico (S i.castSucc) (S i.succ))
  have hs : (fun i => ∑ z ∈ Finset.Ico (S i.castSucc) (S i.succ), f i z) =
      fun i j => ∑ z ∈ Finset.Ico (S i.castSucc) (S i.succ), f i z j := by
    ext i j
    rw [Finset.sum_apply]
  rw [hs] at he
  refine he.trans (Finset.sum_congr rfl ?_)
  intro Z _
  have hf : (Matrix.of fun i j => f i (Z i) j).det =
      (∏ i, x ^ (S i.succ - 1 - Z i)) * (Matrix.of fun i j => X j ^ Z i).det := by
    simp only [f, mul_comm (X _ ^ _)]
    exact det_mul_column (fun i => x ^ (S i.succ - 1 - Z i)) (Matrix.of fun i j => X j ^ Z i)
  rw [Finset.prod_pow_eq_pow_sum] at hf
  exact hf

/-- The branching identity holds even when some of the real variables vanish or coincide. -/
theorem det_schur_all (S : Fin n → ℕ) (X : Fin n → ℝ) (hs : StrictMono S) :
    (Matrix.of fun i j => X j ^ S i).det = vand X * schur S X := by
  induction n with
  | zero => simp [vand, schur]
  | succ n ih =>
    rw [det_step S X hs, vand_succ, schur]
    have he := det_expand S (X ∘ Fin.castSucc) (X (Fin.last n))
    simp only [Function.comp_apply] at he
    rw [he, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro Z hZ
    have hu := ih Z (X ∘ Fin.castSucc) (strict_branch hs hZ)
    simp only [Function.comp_apply] at hu
    rw [hu, degree, pow_add]
    ring

theorem det_schur (S : Fin n → ℕ) (X : Fin n → ℝ) (hs : StrictMono S) (_hx : ∀ i, 0 < X i) :
    (Matrix.of fun i j => X j ^ S i).det = vand X * schur S X :=
  det_schur_all S X hs

theorem degree_le {L : ℕ} {S : Fin (n+1) → ℕ} {Z : Fin n → ℕ}
    (hL : ∀ i, S i ≤ L + i.val) (hz : Z ∈ branches S) : degree S Z ≤ L := by
  have hm := mem_branches.mp hz
  have he : ∑ i : Fin n, ((S i.succ - 1 - Z i) + 1 + Z i) =
      ∑ i : Fin n, S i.succ := by
    apply Finset.sum_congr rfl
    intro i _
    have := (hm i).2
    omega
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one] at he
  have hsum : ∑ i : Fin n, S i.castSucc ≤ ∑ i, Z i :=
    Finset.sum_le_sum (fun i _ => (hm i).1)
  have he' := (Fin.sum_univ_succ S).symm.trans (Fin.sum_univ_castSucc S)
  have hlast := hL (Fin.last n)
  rw [Fin.val_last] at hlast
  unfold degree
  omega

theorem branch_le {L : ℕ} {S : Fin (n+1) → ℕ} {Z : Fin n → ℕ}
    (hL : ∀ i, S i ≤ L + i.val) (hz : Z ∈ branches S) : ∀ i, Z i ≤ L + i.val := by
  intro i
  have he := lt_of_lt_of_le ((mem_branches.mp hz) i).2 (hL i.succ)
  rw [Fin.val_succ] at he
  omega

theorem schur_pos (S : Fin n → ℕ) (X : Fin n → ℝ) (hs : StrictMono S)
    (hx : ∀ i, 0 < X i) : 0 < schur S X := by
  induction n with
  | zero => simp [schur]
  | succ n ih =>
    rw [schur]
    refine Finset.sum_pos (fun Z hz => mul_pos (pow_pos (hx _) _)
      (ih Z _ (strict_branch hs hz) (fun i => hx i.castSucc))) ?_
    exact ⟨S ∘ Fin.castSucc, mem_branches.mpr fun i => ⟨le_rfl, hs Fin.castSucc_lt_succ⟩⟩

theorem schur_le {L : ℕ} (S : Fin n → ℕ) (X Y R : Fin n → ℝ) (hs : StrictMono S)
    (hL : ∀ i, S i ≤ L + i.val) (hx : ∀ i, 0 < X i) (hy : ∀ i, 0 < Y i)
    (hr : ∀ i, 1 ≤ R i) (h : ∀ i, X i ≤ R i * Y i) :
    schur S X ≤ (∏ i, R i ^ L) * schur S Y := by
  induction n with
  | zero => simp [schur]
  | succ n ih =>
    rw [schur, schur, Finset.mul_sum, Fin.prod_univ_castSucc]
    apply Finset.sum_le_sum
    intro Z hZ
    have hu := strict_branch hs hZ
    have hpre := ih Z (X ∘ Fin.castSucc) (Y ∘ Fin.castSucc) (R ∘ Fin.castSucc)
      hu (branch_le hL hZ) (fun i => hx _) (fun i => hy _) (fun i => hr _) (fun i => h _)
    have hlast : X (Fin.last n) ^ degree S Z ≤
        R (Fin.last n) ^ L * Y (Fin.last n) ^ degree S Z := by
      refine (pow_le_pow_left₀ (hx _).le (h _) _).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (hr _) (degree_le hL hZ)) (pow_pos (hy _) _).le
    have hr' : 0 ≤ R (Fin.last n) := zero_le_one.trans (hr _)
    have hy' := (hy (Fin.last n)).le
    refine (mul_le_mul hlast hpre
      (schur_pos Z _ hu (fun i => hx _)).le (by positivity)).trans_eq ?_
    simp only [Function.comp_apply]
    ring

theorem continuous_schur (S : Fin n → ℕ) : Continuous (schur S) := by
  induction n with
  | zero =>
    simp only [show schur S = fun _ => 1 by ext; simp [schur]]
    exact continuous_const
  | succ n ih =>
    change Continuous (fun X => schur S X)
    simp only [schur]
    apply continuous_finsetSum
    intro Z _
    apply Continuous.mul
    · exact (continuous_apply _).pow _
    · exact (ih Z).comp (continuous_pi fun i => continuous_apply i.castSucc)

end Alternant

end
end

section
noncomputable section

namespace Alternant
open Filter Topology
variable {n : ℕ}

private theorem v_pos {X : Fin n → ℝ} (h : StrictMono X) : 0 < vand X :=
  Finset.prod_pos fun _ _ => Finset.prod_pos fun _ hi =>
    sub_pos.mpr (h (Finset.mem_Iio.mp hi))

private theorem v_pos_pow {S : Fin n → ℕ} {q : ℝ} (hs : StrictMono S) (hq : 1 < q) :
    0 < vand (fun i => q ^ S i) :=
  v_pos fun _ _ hij => pow_lt_pow_right₀ hq (hs hij)

private theorem v_pos_nat {S : Fin n → ℕ} (hs : StrictMono S) :
    0 < vand (fun i => (S i:ℝ)) :=
  v_pos fun _ _ hij => Nat.cast_lt.mpr (hs hij)

private def vGeom (S : Fin n → ℕ) (q : ℝ) : ℝ :=
  vand (fun i => ∑ j ∈ Finset.range (S i), q ^ j)

private theorem vGeom_one (S : Fin n → ℕ) :
    vGeom S 1 = vand (fun i => (S i:ℝ)) := by
  simp [vGeom]

private theorem vGeom_eq (S : Fin n → ℕ) (q : ℝ) :
    vand (fun i => q ^ S i) = (∏ j : Fin n, ∏ _i ∈ Finset.Iio j, (q-1)) * vGeom S q := by
  unfold vGeom vand
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [mul_sub, mul_geom_sum, mul_geom_sum]
  ring

/-- Cancel the same vanishing factors in both Vandermondes, by geometric summation. -/
theorem tendsto_vand_ratio (S Z : Fin n → ℕ) (hz : StrictMono Z) :
    Tendsto (fun q : ℝ => vand (fun i => q ^ S i) / vand (fun i => q ^ Z i))
      (𝓝[>] 1) (𝓝 (vand (fun i => (S i:ℝ)) / vand (fun i => (Z i:ℝ)))) := by
  have hc (T : Fin n → ℕ) :
      Tendsto (vGeom T) (𝓝[>] 1) (𝓝 (vand (fun i => (T i:ℝ)))) := by
    have hh : Continuous (vGeom T) := by
      unfold vGeom vand
      fun_prop
    rw [← vGeom_one]
    exact (hh.tendsto 1).mono_left nhdsWithin_le_nhds
  apply ((hc S).div (hc Z) (v_pos_nat hz).ne').congr'
  filter_upwards [self_mem_nhdsWithin] with q hq
  have hc' : 0 < (∏ j : Fin n, ∏ _i ∈ Finset.Iio j, (q-1)) :=
    Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => sub_pos.mpr hq
  rw [vGeom_eq, vGeom_eq, mul_div_mul_left _ _ hc'.ne']
  rfl

private theorem transpose_powers (S Z : Fin n → ℕ) (q : ℝ)
    (hs : StrictMono S) (hz : StrictMono Z) (hq : 1 < q) :
    vand (fun i => q ^ Z i) * schur S (fun i => q ^ Z i) =
    vand (fun i => q ^ S i) * schur Z (fun i => q ^ S i) := by
  have hp := zero_lt_one.trans hq
  rw [← det_schur S _ hs (fun _ => pow_pos hp _),
    ← det_schur Z _ hz (fun _ => pow_pos hp _), ← Matrix.det_transpose]
  apply congrArg Matrix.det
  ext i j
  simp only [Matrix.transpose_apply, Matrix.of_apply, ← pow_mul, mul_comm]

private theorem schur_initial (X : Fin n → ℝ) :
    schur (fun i : Fin n => i.val) X = 1 := by
  induction n with
  | zero => simp [schur]
  | succ n ih =>
    have hb : branches (fun i : Fin (n+1) => i.val) = {fun i : Fin n => i.val} := by
      ext Z
      rw [mem_branches, Finset.mem_singleton]
      simp only [Fin.val_castSucc, Fin.val_succ]
      constructor
      · intro hh
        ext i
        have := hh i
        omega
      · rintro rfl
        simp
    rw [schur, hb, Finset.sum_singleton, ih]
    simp [degree]

theorem schur_ones (S : Fin n → ℕ) (hs : StrictMono S) :
    schur S (fun _ => 1) = vand (fun i => (S i:ℝ)) / vand (fun i : Fin n => (i.val:ℝ)) := by
  have hval : StrictMono (fun i : Fin n => i.val) := fun _ _ h => h
  have hlim : Tendsto (fun q : ℝ => schur S (fun i => q ^ i.val)) (𝓝[>] 1)
      (𝓝 (schur S (fun _ => 1))) := by
    have ht : Tendsto (fun q : ℝ => fun i : Fin n => q ^ i.val) (𝓝[>] 1)
        (𝓝 (fun _ => 1)) := by
      refine tendsto_pi_nhds.mpr fun i => ?_
      have hq : Tendsto id (𝓝[>] (1:ℝ)) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using hq.pow i.val
    exact ((continuous_schur S).tendsto _).comp ht
  refine tendsto_nhds_unique_of_eventuallyEq hlim (tendsto_vand_ratio S _ hval) ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  have he := transpose_powers S _ q hs hval hq
  rw [schur_initial, mul_one, mul_comm] at he
  exact (eq_div_iff (v_pos_pow hval hq).ne').mpr he

/-- For distinct variable powers, transposition lets us use the degree bound
on the other index list. The changing Schur polynomial then cancels. -/
private theorem compare_finite (S Z T : Fin n → ℕ) {q y : ℝ} {L : ℕ}
    (hs : StrictMono S) (hz : StrictMono Z) (ht : StrictMono T) (hq : 1 < q)
    (hqL : q^L = y) (hL : ∀ i, T i ≤ L + i.val) :
    schur S (fun i => q ^ T i) * (vand (fun i => q ^ Z i) / vand (fun i => q ^ S i)) ≤
      y ^ (∑ i, (S i - Z i)) * schur Z (fun i => q ^ T i) := by
  have hp := zero_lt_one.trans hq
  have hh := schur_le T (fun i => q ^ S i) (fun i => q ^ Z i)
    (fun i => q ^ (S i - Z i)) ht hL (fun _ => pow_pos hp _) (fun _ => pow_pos hp _)
    (fun _ => one_le_pow₀ hq.le) (fun i => by
      rw [← pow_add]
      exact pow_le_pow_right₀ hq.le (by omega))
  have he : (∏ i, (q ^ (S i - Z i)) ^ L) = y ^ (∑ i, (S i - Z i)) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl
    intro i _
    rw [← pow_mul, mul_comm, pow_mul, hqL]
  rw [he] at hh
  apply (mul_le_mul_iff_right₀ (v_pos_pow ht hq)).mp
  calc
    _ = vand (fun i => q ^ Z i) * schur T (fun i => q ^ S i) := by
      rw [← mul_assoc, transpose_powers S T q hs ht hq]
      have hv := v_pos_pow hs hq
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (v_pos_pow hz hq).le
    _ = _ := by
      rw [mul_left_comm (vand (fun i => q ^ T i)), transpose_powers Z T q hz ht hq]
      ring

private theorem close_powers (X : Fin n → ℝ) (y : ℝ) (hy : 1 < y)
    (hm : Monotone X) (hx : ∀ i, X i = 1 ∨ X i = y) :
    ∃ (q : ℕ → ℝ) (T : ℕ → Fin n → ℕ),
      Tendsto q atTop (𝓝[>] 1) ∧
      Tendsto (fun L i => q L ^ T L i) atTop (𝓝 X) ∧
      ∀ L > 0, StrictMono (T L) ∧ 1 < q L ∧ q L ^ L = y ∧
        ∀ i, T L i ≤ L + i.val := by
  let q (L : ℕ) := y ^ (1 / (L:ℝ))
  let T (L : ℕ) (i : Fin n) := (if X i = 1 then 0 else L) + i.val
  have hp := zero_lt_one.trans hy
  have hlim : Tendsto q atTop (𝓝 1) := by
    have hh := ((Real.continuous_const_rpow hp.ne').tendsto 0).comp
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [q, Function.comp_def] using hh
  have hq (L : ℕ) (hL : 0 < L) : 1 < q L :=
    Real.one_lt_rpow hy (by positivity)
  have he (L : ℕ) (hL : 0 < L) : q L ^ L = y := by
    unfold q
    rw [← Real.rpow_mul_natCast hp.le, one_div, inv_mul_cancel₀ (by positivity),
      Real.rpow_one]
  refine ⟨q, T, tendsto_nhdsWithin_iff.mpr ⟨hlim, ?_⟩, ?_, ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with L hL
    exact hq L hL
  · apply tendsto_pi_nhds.mpr
    intro i
    have hh : Tendsto (fun L => X i * q L ^ i.val) atTop (𝓝 (X i)) := by
      simpa using (hlim.pow i.val).const_mul (X i)
    apply hh.congr'
    filter_upwards [eventually_gt_atTop 0] with L hL
    unfold T
    rw [pow_add]
    by_cases h : X i = 1
    · rw [if_pos h, pow_zero, h]
    · rw [if_neg h, he L hL, (hx i).resolve_left h]
  · intro L hL
    refine ⟨?_, hq L hL, he L hL, fun i => Nat.add_le_add_right (by split <;> omega) _⟩
    intro i j hij
    apply add_lt_add_of_le_of_lt _ (show i.val < j.val from hij)
    split_ifs with hi hj hj
    · exact le_rfl
    · exact Nat.zero_le L
    · have h := hm hij.le
      rw [(hx i).resolve_left hi, hj] at h
      exact (hy.not_ge h).elim
    · exact le_rfl

/-- Comparison of normalized Schur values at the two repeated points.
Perturb both blocks by powers of the same root of y, and pass to the limit. -/
theorem schur_compare (S Z : Fin n → ℕ) (X : Fin n → ℝ) (y : ℝ)
    (hs : StrictMono S) (hz : StrictMono Z) (hy : 1 < y)
    (hm : Monotone X) (hx : ∀ i, X i = 1 ∨ X i = y) :
    schur S X * schur Z (fun _ => 1) ≤
      y ^ (∑ i, (S i - Z i)) * schur Z X * schur S (fun _ => 1) := by
  obtain ⟨q,T,hq,hX,hT⟩ := close_powers X y hy hm hx
  have hh : schur S X * (vand (fun i => (Z i:ℝ)) / vand (fun i => (S i:ℝ))) ≤
      y ^ (∑ i, (S i - Z i)) * schur Z X := by
    refine le_of_tendsto_of_tendsto
      ((((continuous_schur S).tendsto X).comp hX).mul ((tendsto_vand_ratio Z S hs).comp hq))
      ((((continuous_schur Z).tendsto X).comp hX).const_mul _) ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    obtain ⟨ht,hp,he,hb⟩ := hT L hL
    exact compare_finite S Z (T L) hs hz ht hp he hb
  rw [← mul_div_assoc, div_le_iff₀ (v_pos_nat hs)] at hh
  have hval : StrictMono (fun i : Fin n => i.val) := fun _ _ h => h
  rw [schur_ones Z hz, schur_ones S hs, ← mul_div_assoc, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hh (v_pos_nat hval).le

end Alternant
end
end

section
noncomputable section

namespace Alternant
open Filter Topology

variable {n : ℕ}

private theorem vand_matrix (X : Fin n → ℝ) : vand X = (Matrix.vandermonde X).det := by
  rw [Matrix.det_vandermonde, vand]
  exact Finset.prod_comm' (by simp)

private theorem perm_inj (S : Fin n → ℕ) (X : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (hs : StrictMono S) (hx : Function.Injective X) :
    schur S (X ∘ σ) = schur S X := by
  have hn : vand (X ∘ σ) ≠ 0 := by
    rw [vand_matrix, Matrix.det_vandermonde_ne_zero_iff]
    exact hx.comp σ.injective
  have hv : vand (X ∘ σ) = (σ.sign : ℝ) * vand X := by
    rw [vand_matrix, vand_matrix]
    exact Matrix.det_permute σ (Matrix.vandermonde X)
  apply mul_left_cancel₀ hn
  rw [← det_schur_all S (X ∘ σ) hs, hv, mul_assoc, ← det_schur_all S X hs]
  exact Matrix.det_permute' σ (Matrix.of fun i j => X j ^ S i)

/-- Separate coincident entries by adding a small increasing linear function. -/
theorem schur_perm_mono (S : Fin n → ℕ) (X : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (hs : StrictMono S) (hx : Monotone X) : schur S (X ∘ σ) = schur S X := by
  let V (t : ℝ) (i : Fin n) := X i + t * i.val
  have hv : Tendsto V (𝓝[>] 0) (𝓝 X) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have hc : Continuous (fun t : ℝ => V t i) := by unfold V; fun_prop
    simpa [V] using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) (hc.tendsto 0)
  have hw : Tendsto (fun t => V t ∘ σ) (𝓝[>] 0) (𝓝 (X ∘ σ)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mp hv (σ i)
  apply tendsto_nhds_unique_of_eventuallyEq
    (((continuous_schur S).tendsto _).comp hw) (((continuous_schur S).tendsto _).comp hv)
  refine eventually_nhdsWithin_of_forall (fun t ht => perm_inj S (V t) σ hs ?_)
  apply StrictMono.injective
  intro i j hij
  exact add_lt_add_of_le_of_lt (hx hij.le)
    (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hij) ht)

private theorem block_mono_del (k : ℕ) {y : ℝ} (hy : 1 < y) : Monotone (block k y) := by
  intro i j hij
  unfold block
  split_ifs with h₁ h₂ h₃
  · exact le_rfl
  · exact hy.le
  · exact False.elim (by omega)
  · exact le_rfl

private theorem gap_sum {M : ℕ} (S : Fin (n+1) → ℕ) (hs : StrictMono S)
    (hM : ∀ i, S i ≤ M) :
    ∑ i : Fin n, (S i.succ - S i.castSucc) ≤ M := by
  rw [Finset.sum_tsub_distrib _ (fun i _ => (hs Fin.castSucc_lt_succ).le)]
  have he := (Fin.sum_univ_succ S).symm.trans (Fin.sum_univ_castSucc S)
  have := hM (Fin.last n)
  omega

private theorem gap_two {M : ℕ} (S : Fin (n+2) → ℕ) (Z U : Fin n → ℕ)
    (hs : StrictMono S) (hM : ∀ i, S i ≤ M) (hz : ∀ i, Z i ≤ S i.succ.succ)
    (hu : ∀ i, S i.castSucc.castSucc ≤ U i) :
    ∑ i, (Z i - U i) ≤ 2*M := by
  have h₁ := gap_sum (S ∘ Fin.succ) (hs.comp Fin.strictMono_succ) (fun i => hM _)
  have h₂ := gap_sum (S ∘ Fin.castSucc) (hs.comp Fin.strictMono_castSucc) (fun i => hM _)
  rw [two_mul]
  refine le_trans ?_ (Nat.add_le_add h₁ h₂)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [Function.comp_apply, Fin.castSucc_succ]
  have := hz i
  have := hu i
  omega

private theorem twice (S : Fin (n+2) → ℕ) (X : Fin (n+2) → ℝ)
    (hx : X (Fin.last n).castSucc = 1) :
    schur S X = ∑ V ∈ branches S, X (Fin.last (n+1)) ^ degree S V *
      ∑ U ∈ branches V, schur U (fun i => X i.castSucc.castSucc) := by
  rw [schur]
  apply Finset.sum_congr rfl
  intro V _
  rw [schur]
  simp [Function.comp_def, hx]

/-- Exchange the extra 1 with the first y so that two successive branches remove
one copy of each evaluation point. -/
private theorem twice_block {k : ℕ} (S : Fin (2*(k+1)) → ℕ)
    (hs : StrictMono S) {y : ℝ} (hy : 1 < y) :
    schur S (block (k+1) y) = ∑ V ∈ branches S, y ^ degree S V *
      ∑ U ∈ branches V, schur U (block k y) := by
  let a : Fin (2*k+2) := ⟨k,by omega⟩
  let b : Fin (2*k+2) := (Fin.last (2*k)).castSucc
  let σ := Equiv.swap a b
  let X : Fin (2*k+2) → ℝ := block (k+1) y ∘ σ
  have ha : X (Fin.last (2*k+1)) = y := by
    simp only [X, σ, Equiv.swap_apply_def, Function.comp_apply, block]
    unfold a b
    split_ifs <;> first | rfl | (simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_last] at *; omega)
  have hb : X (Fin.last (2*k)).castSucc = 1 := by
    change block (k+1) y (Equiv.swap a b b) = 1
    rw [Equiv.swap_apply_right]
    simp [block,a]
  have hc : (fun i : Fin (2*k) => X i.castSucc.castSucc) = block k y := by
    funext i
    simp only [X, σ, Equiv.swap_apply_def, Function.comp_apply, block]
    unfold a b
    split_ifs <;> first | rfl | (simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_last] at *; omega)
  rw [← schur_perm_mono S _ σ hs (block_mono_del _ hy)]
  change schur S X = _
  erw [twice (n := 2*k) S X hb, ha, hc]
  rfl

private theorem twice_one (S : Fin (n+2) → ℕ) :
    schur S (fun _ => 1) = ∑ V ∈ branches S, ∑ U ∈ branches V, schur U (fun _ => 1) := by
  simpa only [one_pow,one_mul] using twice S (fun _ => 1) rfl

private theorem deletion_aux {k M : ℕ} (S : Fin (2*(k+1)) → ℕ) (Z : Fin (2*k) → ℕ)
    (hs : StrictMono S) (hz : StrictMono Z) (hM : ∀ i, S i ≤ M)
    (hzs : ∀ i, Z i ≤ S ⟨i.val + 2, by omega⟩) {y : ℝ} (hy : 1 < y)
    (hc : ∀ U : Fin (2*k) → ℕ, StrictMono U →
      schur Z (block k y) * schur U (fun _ => 1) ≤
        y ^ (∑ i, (Z i - U i)) * schur U (block k y) * schur Z (fun _ => 1)) :
    schur Z (block k y) * schur S (fun _ => 1) ≤
      y^(2*M) * schur S (block (k+1) y) * schur Z (fun _ => 1) := by
  erw [twice_one (n := 2*k) S, twice_block S hs hy, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro V hv
  rw [Finset.mul_sum, ← mul_assoc, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro U hu
  have hU := strict_branch (strict_branch hs hv) hu
  have hsize : ∑ i, (Z i - U i) ≤ 2*M :=
    gap_two S Z U hs hM hzs (fun i =>
      ((mem_branches.mp hv) i.castSucc).1.trans ((mem_branches.mp hu) i).1)
  have hlo : y ^ (∑ i, (Z i - U i)) ≤ y^(2*M) * y ^ degree S V :=
    le_trans (pow_le_pow_right₀ hy.le hsize)
      (le_mul_of_one_le_right (pow_nonneg (by linarith : 0 ≤ y) _) (one_le_pow₀ hy.le))
  have hupos : 0 < schur U (block k y) := by
    apply schur_pos _ _ hU
    intro i
    unfold block
    split <;> linarith
  exact le_trans (hc U hU) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hlo hupos.le)
    (schur_pos Z _ hz (fun _ => zero_lt_one)).le)

theorem deletion {k M : ℕ} (S : Fin (2*(k+1)) → ℕ) (Z : Fin (2*k) → ℕ)
    (hs : StrictMono S) (hz : StrictMono Z) (hM : ∀ i, S i ≤ M)
    (hzs : ∀ i, Z i ≤ S ⟨i.val + 2, by omega⟩) {y : ℝ} (hy : 1 < y) :
    schur Z (block k y) * schur S (fun _ => 1) ≤
      y^(2*M) * schur S (block (k+1) y) * schur Z (fun _ => 1) := by
  refine deletion_aux S Z hs hz hM hzs hy (fun U hu =>
    schur_compare Z U _ y hz hu hy (block_mono_del _ hy) ?_)
  intro i
  simp only [block]
  split <;> simp

end Alternant

end
end

section
noncomputable section

namespace Alternant

open Matrix Finset Filter Topology

variable {k : ℕ}

private def ordBlock (k : ℕ) : (Bool × Fin k) ≃ Fin (2*k) :=
  Equiv.ofBijective
    (fun p => ⟨if p.1 then k+p.2.val else p.2.val, by split <;> omega⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      rintro ⟨a,i⟩ ⟨b,j⟩ h
      have hh := congrArg Fin.val h
      cases a <;> cases b <;> simp at hh ⊢ <;> omega
      , by simp⟩)

private theorem ord_val (p : Bool × Fin k) :
    (ordBlock k p).val = (if p.1 then k+p.2.val else p.2.val) := rfl

private def npoly (x : ℕ → ℝ) (z : ℝ) (d : ℕ) :=
  ∏ i ∈ range d, (z-x i)

private def newton (x : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, d => if d=0 then 1 else 0
  | s+1, 0 => x 0 * newton x s 0
  | s+1, d+1 => x (d+1) * newton x s (d+1) + newton x s d

private theorem newton_one (s d : ℕ) :
    newton (fun _ => 1) s d = (s.choose d : ℝ) := by
  induction s generalizing d with
  | zero => cases d <;> simp [newton]
  | succ s ih =>
    cases d with
    | zero => simp [newton, ih]
    | succ d => rw [newton,ih,ih,Nat.choose_succ_succ,Nat.cast_add,one_mul,add_comm]

private theorem newton_step (x : ℕ → ℝ) (z : ℝ) (s d : ℕ) :
    (∑ a ∈ range (d+1), npoly x z a * newton x (s+1) a) =
      z * (∑ a ∈ range (d+1), npoly x z a * newton x s a) -
        npoly x z (d+1) * newton x s d := by
  induction d with
  | zero => simp [npoly,newton]; ring
  | succ d ih =>
    rw [sum_range_succ, ih, sum_range_succ (n := d+1), newton]
    rw [show npoly x z (d+1+1) = npoly x z (d+1)*(z-x (d+1)) from prod_range_succ _ _]
    ring

private theorem newton_eval (x : ℕ → ℝ) (s : ℕ) (i : Fin k) :
    ∑ d : Fin k, npoly x (x i.val) d.val * newton x s d.val = x i.val ^ s := by
  rw [Fin.sum_univ_eq_sum_range (fun d => npoly x (x i.val) d * newton x s d)]
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    have h0 : npoly x (x i.val) (k+1) = 0 :=
      prod_eq_zero (mem_range.mpr i.isLt) (sub_self _)
    induction s with
    | zero => simp [newton, npoly]
    | succ s ih => rw [newton_step, h0, zero_mul, sub_zero, ih, pow_succ']

private theorem nprod (f : ℕ → ℝ) (j : Fin k) :
    (∏ i : Fin k, if i < j then f i.val else 1) = ∏ a ∈ range j.val, f a := by
  rw [← prod_filter]
  refine prod_bij (fun i _ => i.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    exact mem_range.mpr (mem_filter.mp hi).2
  · intro i _ l _ h
    exact Fin.ext h
  · intro i hi
    have hh := mem_range.mp hi
    exact ⟨⟨i, by omega⟩, mem_filter.mpr ⟨mem_univ _,hh⟩,rfl⟩

private def twin (k : ℕ) (x : ℕ → ℝ) (y : ℝ) (i : Fin (2*k)) : ℝ :=
  (if ((ordBlock k).symm i).1 then y else 1) * x ((ordBlock k).symm i).2.val

private def confl (S : Fin (2*k) → ℕ) (x : ℕ → ℝ) (y : ℝ) :
    Matrix (Fin (2*k)) (Fin (2*k)) ℝ :=
  Matrix.of fun i j =>
    newton x (S j) ((ordBlock k).symm i).2.val *
      if ((ordBlock k).symm i).1 then y ^ S j else 1

private def ncMatrix (k : ℕ) (x : ℕ → ℝ) :
    Matrix (Fin (2*k)) (Fin (2*k)) ℝ :=
  Matrix.of fun i j =>
    if ((ordBlock k).symm i).1 = ((ordBlock k).symm j).1 then
      npoly x (x ((ordBlock k).symm i).2.val) ((ordBlock k).symm j).2.val
    else 0

private theorem nc_mul (S : Fin (2*k) → ℕ) (x : ℕ → ℝ) (y : ℝ) :
    ncMatrix k x * confl S x y =
      Matrix.of (fun i j => twin k x y i ^ S j) := by
  ext i j
  obtain ⟨⟨b,i⟩,rfl⟩ := (ordBlock k).surjective i
  rw [Matrix.mul_apply, ← (ordBlock k).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  cases b
  · simp [ncMatrix,confl,twin,newton_eval]
  · simp [ncMatrix,confl,twin,← mul_assoc,← Finset.sum_mul,newton_eval,mul_pow]
    ring

private theorem nc_det (x : ℕ → ℝ) :
    (ncMatrix k x).det = (∏ j : Fin k, npoly x (x j.val) j.val)^2 := by
  rw [det_of_isLowerTriangular]
  · rw [← (ordBlock k).prod_comp, Fintype.prod_prod_type, Fintype.prod_bool]
    simp [ncMatrix, sq]
  · intro i j hij
    change i < j at hij
    obtain ⟨⟨b,i⟩,rfl⟩ := (ordBlock k).surjective i
    obtain ⟨⟨c,j⟩,rfl⟩ := (ordBlock k).surjective j
    simp only [ncMatrix, Matrix.of_apply, Equiv.symm_apply_apply]
    split
    · rename_i h
      subst c
      rw [Fin.lt_def, ord_val,ord_val] at hij
      have hh : i.val < j.val := by cases b <;> simp at hij <;> exact hij
      exact prod_eq_zero (mem_range.mpr hh) (sub_self _)
    · rfl

private def crossing (k : ℕ) (x : ℕ → ℝ) (y : ℝ) :=
  ∏ j : Fin k, ∏ i : Fin k, (y*x j.val - x i.val)

private theorem vand_first (x : ℕ → ℝ) (y : ℝ) (j : Fin k) :
    (∏ i ∈ Iio (ordBlock k (false,j)),
      (twin k x y (ordBlock k (false,j)) - twin k x y i)) =
    npoly x (x j.val) j.val := by
  let t := ordBlock k (false,j)
  rw [show Iio t = univ.filter (· < t) by ext; simp, prod_filter, ← (ordBlock k).prod_comp,
    Fintype.prod_prod_type, Fintype.prod_bool]
  have h (i : Fin k) : ¬ordBlock k (true,i) < t := by
    dsimp [t]
    rw [Fin.lt_def, ord_val,ord_val]
    simp
    omega
  have he (i : Fin k) : ordBlock k (false,i) < t ↔ i < j := by
    dsimp [t]
    rw [Fin.lt_def, ord_val,ord_val,Fin.lt_def]; simp
  simp only [h,he,if_false,prod_const_one,one_mul,twin, Equiv.symm_apply_apply, Bool.false_eq_true]
  exact nprod (fun i => x j.val - x i) j

private theorem vand_second (x : ℕ → ℝ) (y : ℝ) (j : Fin k) :
    (∏ i ∈ Iio (ordBlock k (true,j)),
      (twin k x y (ordBlock k (true,j)) - twin k x y i)) =
    (y ^ j.val * npoly x (x j.val) j.val) * ∏ i : Fin k, (y*x j.val - x i.val) := by
  let t := ordBlock k (true,j)
  rw [show Iio t = univ.filter (· < t) by ext; simp, prod_filter, ← (ordBlock k).prod_comp,
    Fintype.prod_prod_type, Fintype.prod_bool]
  have h (i : Fin k) : ordBlock k (false,i) < t := by
    dsimp [t]
    rw [Fin.lt_def, ord_val,ord_val]
    simp
    omega
  have he (i : Fin k) : ordBlock k (true,i) < t ↔ i < j := by
    dsimp [t]
    rw [Fin.lt_def, ord_val,ord_val,Fin.lt_def]; simp
  simp only [h,he,if_true,if_false,twin, Equiv.symm_apply_apply,Bool.false_eq_true,one_mul]
  congr 1
  rw [nprod (fun i => y*x j.val-y*x i) j]
  simp only [← mul_sub, prod_mul_distrib, prod_const,card_range,npoly]

private theorem vand_twin (x : ℕ → ℝ) (y : ℝ) :
    vand (twin k x y) = (ncMatrix k x).det * (y ^ (k*(k-1)/2) * crossing k x y) := by
  rw [vand, ← (ordBlock k).prod_comp,Fintype.prod_prod_type,Fintype.prod_bool]
  simp_rw [vand_first,vand_second]
  rw [prod_mul_distrib,prod_mul_distrib,prod_pow_eq_pow_sum,
    Fin.sum_univ_eq_sum_range (fun i => i) k,sum_range_id, nc_det, crossing]
  ring

private theorem confl_schur_aux (S : Fin (2*k) → ℕ) (x : ℕ → ℝ) (y : ℝ)
    (hs : StrictMono S) (hx : StrictMono x) :
    (confl S x y).det = y ^ (k*(k-1)/2) * crossing k x y * schur S (twin k x y) := by
  have hnc : (ncMatrix k x).det ≠ 0 := by
    rw [nc_det]
    exact pow_ne_zero _ (prod_ne_zero_iff.mpr (fun j _ =>
      prod_ne_zero_iff.mpr (fun i hi => (sub_pos.mpr (hx (mem_range.mp hi))).ne')))
  apply mul_left_cancel₀ hnc
  rw [← det_mul,nc_mul,←det_transpose]
  change (Matrix.of fun i j => twin k x y j ^ S i).det = _
  rw [det_schur_all S (twin k x y) hs, vand_twin, mul_assoc]

private def approach (h : ℝ) (i : ℕ) := 1 + h * (i:ℝ)

private theorem continuous_newton (s d : ℕ) :
    Continuous (fun h => newton (approach h) s d) := by
  induction s generalizing d with
  | zero => simp only [newton]; exact continuous_const
  | succ s ih =>
    cases d with
    | zero =>
      simp only [newton]
      exact Continuous.mul (by unfold approach; fun_prop) (ih 0)
    | succ d =>
      simp only [newton]
      exact Continuous.add (Continuous.mul (by unfold approach; fun_prop) (ih (d+1))) (ih d)

private theorem confl_schur (S : Fin (2*k) → ℕ) (y : ℝ) (hs : StrictMono S) :
    (confl S (fun _ => 1) y).det =
      y ^ (k*(k-1)/2) * (y-1)^(k*k) * schur S (block k y) := by
  let f := fun h => (confl S (approach h) y).det
  let g := fun h => y ^ (k*(k-1)/2) * crossing k (approach h) y *
    schur S (twin k (approach h) y)
  have hf : Continuous f := by
    refine Continuous.matrix_det (A := fun h => confl S (approach h) y) ?_
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (continuous_newton _ _).mul continuous_const
  have hg : Continuous g := by
    refine (continuous_const.mul ?_).mul ((continuous_schur S).comp ?_)
    · unfold crossing approach
      fun_prop
    · apply continuous_pi
      intro i
      unfold twin approach
      fun_prop
  have hfg : f =ᶠ[𝓝[>] (0:ℝ)] g := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    apply confl_schur_aux S _ y hs
    intro i j hij
    change 0 < h at hh
    exact add_lt_add_right (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hij) hh) _
  have heq : f 0 = g 0 := tendsto_nhds_unique_of_eventuallyEq
    ((hf.tendsto 0).mono_left nhdsWithin_le_nhds)
    ((hg.tendsto 0).mono_left nhdsWithin_le_nhds) hfg
  have ht : twin k (fun _ => 1) y = block k y := by
    funext i
    obtain ⟨⟨b,i⟩,rfl⟩ := (ordBlock k).surjective i
    cases b <;> simp [twin,block,ord_val,i.isLt]
  have hc : crossing k (fun _ => 1) y = (y-1)^(k*k) := by
    simp [crossing, pow_mul]
  have ha : approach 0 = fun _ => 1 := by ext; simp [approach]
  simpa only [f,g,ha,ht,hc] using heq

/-- The confluent determinant for two equal blocks. We replace each Vandermonde
basis by its Newton basis before letting the interpolation points coalesce. -/
theorem confluent (S : Fin (2*k) → ℕ) (y : ℝ) (hs : StrictMono S) (hy : 1 < y) :
    |(matD S y).det| = y ^ (k*(k-1)/2) * (y-1)^(k*k) * schur S (block k y) := by
  let σ : Equiv.Perm (Fin (2*k)) := (ordBlock k).symm.trans (index k)
  have he : confl S (fun _ => 1) y = (matD S y).submatrix σ id := by
    ext i j
    simp [confl,matD,mat,newton_one,σ]
  have hp : 0 < schur S (block k y) := schur_pos S _ hs (fun i => by
    unfold block
    split <;> linarith)
  have hy0 : 0 < y := by linarith
  have hy1 : 0 < y-1 := by linarith
  have h := congrArg (fun z : ℝ => |z|) (confl_schur S y hs)
  rw [he,det_permute] at h
  change |_ * _| = |_| at h
  rw [abs_of_pos (by positivity : 0 < y ^ (k*(k-1)/2) * (y-1)^(k*k) * schur S (block k y))] at h
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with ht|ht <;> simpa [ht] using h

end Alternant
end
end

section
noncomputable section
namespace Alternant
open Matrix

variable {k : ℕ}

theorem eraseTwo_card (s t : Fin (2*(k+1))) (hst : s ≠ t) :
    ((Finset.univ.erase s).erase t).card = 2*k := by
  rw [Finset.card_erase_of_mem (by simp [hst.symm]),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

/-- The order embedding that omits the two replaced columns. -/
def eraseTwo (s t : Fin (2*(k+1))) (hst : s ≠ t) : Fin (2*k) ↪o Fin (2*(k+1)) :=
  ((Finset.univ.erase s).erase t).orderEmbOfFin (eraseTwo_card s t hst)

theorem eraseTwo_mem (s t : Fin (2*(k+1))) (hst : s ≠ t) (j : Fin (2*k)) :
    eraseTwo s t hst j ≠ t ∧ eraseTwo s t hst j ≠ s := by
  simpa only [eraseTwo,Finset.mem_erase,Finset.mem_univ,and_true] using ((Finset.univ.erase s).erase t).orderEmbOfFin_mem
    (eraseTwo_card s t hst) j

theorem eraseTwo_map (s t : Fin (2*(k+1))) (hst : s ≠ t) :
    Finset.univ.map (eraseTwo s t hst).toEmbedding = (Finset.univ.erase s).erase t :=
  Finset.map_orderEmbOfFin_univ _ _

namespace CramerAux

def rowEquiv (k : ℕ) : (Bool ⊕ Fin (2*k)) ≃ (Fin (k+1) × Bool) :=
  Equiv.ofBijective (Sum.elim (fun b => (0,b)) (fun j =>
    (((index k).symm j).2.succ, ((index k).symm j).1))) (by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp; omega⟩
      rintro (a|a) (b|b) h
      · simpa using h
      · simp at h
        exact (Fin.succ_ne_zero _ h.1.symm).elim
      · simp at h
      · simp only [Sum.elim_inr, Prod.mk.injEq, Fin.succ_inj] at h
        exact congrArg Sum.inr ((index k).symm.injective (Prod.ext h.2 h.1)))

def colEquiv (s t : Fin (2*(k+1))) (hst : s ≠ t) :
    (Bool ⊕ Fin (2*k)) ≃ Fin (2*(k+1)) :=
  Equiv.ofBijective (Sum.elim (fun b => if b then t else s) (eraseTwo s t hst)) (by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp; omega⟩
    rintro (a|a) (b|b) h
    · cases a <;> cases b <;> simp_all [Ne.symm hst]
    · cases a
      · exact ((eraseTwo_mem s t hst b).2 h.symm).elim
      · exact ((eraseTwo_mem s t hst b).1 h.symm).elim
    · cases b
      · exact ((eraseTwo_mem s t hst a).2 h).elim
      · exact ((eraseTwo_mem s t hst a).1 h).elim
    · exact congrArg Sum.inr ((eraseTwo s t hst).injective h))

def flip (k : ℕ) : (Fin (k+1) × Bool) ≃ Fin (2*(k+1)) :=
  (Equiv.prodComm _ _).trans (index (k+1))

/-- Multiplying row d by d and adding (d-1-u) times row d-1
pulls out one factor z-u at each node z. -/
def op (k u : ℕ) : Matrix (Fin (k+1)) (Fin (k+1)) ℝ :=
  Matrix.of fun i j => Fin.cases (if j=0 then (1:ℝ) else 0)
    (fun d => (if j=d.succ then (d.val:ℝ)+1 else 0) +
      (if j=d.castSucc then (d.val:ℝ)-u else 0)) i

theorem op_det (k u : ℕ) : (op k u).det = (k.factorial:ℝ) := by
  have hl : (op k u).IsLowerTriangular := by
    intro i j h
    change i < j at h
    cases i using Fin.cases with
    | zero => simp [op,ne_of_gt h]
    | succ i =>
      have h' : i.castSucc < j := lt_trans Fin.castSucc_lt_succ h
      simp [op,ne_of_gt h,ne_of_gt h']
  rw [det_of_isLowerTriangular _ hl, Fin.prod_univ_succ]
  have hdiag (i : Fin k) : op k u i.succ i.succ = ((i.val+1:ℕ):ℝ) := by
    simp [op,ne_of_gt (Fin.castSucc_lt_succ (i := i))]
  simp_rw [hdiag]
  rw [show op k u 0 0 = 1 by simp [op], one_mul, ← Nat.cast_prod,
    Fin.prod_univ_eq_prod_range (fun n => n+1), Finset.prod_range_add_one_eq_factorial]

def both (k u : ℕ) := blockDiagonal (fun _ : Bool => op k u)

theorem both_det (k u : ℕ) : (both k u).det = (k.factorial:ℝ)^2 := by
  rw [both,det_blockDiagonal,Fintype.prod_bool,op_det,sq]

theorem both_mul (u : ℕ) (M : Matrix (Fin (k+1) × Bool) (Fin (k+1) × Bool) ℝ)
    (i : Fin (k+1)) (b : Bool) (j : Fin (k+1) × Bool) :
    (both k u * M) (i,b) j = ∑ d, op k u i d * M (d,b) j := by
  rw [mul_apply, Fintype.sum_prod_type]
  cases b <;> simp [both, blockDiagonal_apply]

theorem both_zero (u : ℕ) (M : Matrix (Fin (k+1) × Bool) (Fin (k+1) × Bool) ℝ)
    (b : Bool) (j : Fin (k+1) × Bool) :
    (both k u * M) (0,b) j = M (0,b) j := by
  rw [both_mul]
  simp [op,ite_mul]

theorem both_succ (u : ℕ) (M : Matrix (Fin (k+1) × Bool) (Fin (k+1) × Bool) ℝ)
    (i : Fin k) (b : Bool) (j : Fin (k+1) × Bool) :
    (both k u * M) (i.succ,b) j = ((i.val:ℝ)+1)*M (i.succ,b) j +
      ((i.val:ℝ)-u)*M (i.castSucc,b) j := by
  rw [both_mul]
  simp [op,add_mul,ite_mul,Finset.sum_add_distrib]

theorem choose_step (z d u : ℕ) (c : ℝ) :
    ((d:ℝ)+1)*((z.choose (d+1):ℝ)*c)+((d:ℝ)-u)*((z.choose d:ℝ)*c) =
    ((z.choose d:ℝ)*c)*((z:ℝ)-u) := by
  have h := Nat.add_one_mul_choose_eq z d
  rw [Nat.choose_succ_succ'] at h
  have hh : ((z:ℝ)+1)*(z.choose d:ℝ) = ((z.choose d:ℝ)+z.choose (d+1))*((d:ℝ)+1) := by
    exact_mod_cast h
  linear_combination -c*hh

variable (S : Fin (2*(k+1)) → ℕ) (y : ℝ) (s t : Fin (2*(k+1)))

def repl := (matD S y).updateCol t
  (fun i => if ((index (k+1)).symm i).1 then matD S y i s else 0)

def swapM := (repl S y s t).submatrix (flip k) (flip k)

theorem swap_entry (i : Fin (k+1)) (b : Bool) (j : Fin (2*(k+1))) :
    swapM S y s t (i,b) ((flip k).symm j) =
    if j = t then (if b then ((S s).choose i.val : ℝ)*y^(S s) else 0) else
      ((S j).choose i.val : ℝ)*(if b then y^(S j) else 1) := by
  simp only [swapM, submatrix_apply, Equiv.apply_symm_apply, repl, updateCol_apply]
  have h : (index (k+1)).symm (flip k (i,b)) = (b,i) :=
    (index _).symm_apply_apply _
  simp only [matD,mat, submatrix_apply, of_apply, h, id_eq]
  cases b <;> simp

def transformed := both k (S s) * swapM S y s t

theorem entry_zero (b : Bool) (j : Fin (2*(k+1))) :
    transformed S y s t (0,b) ((flip k).symm j) =
    if j = t then (if b then y^(S s) else 0) else (if b then y^(S j) else 1) := by
  rw [transformed,both_zero,swap_entry]
  simp

theorem entry_succ (i : Fin k) (b : Bool) (j : Fin (2*(k+1))) :
    transformed S y s t (i.succ,b) ((flip k).symm j) =
    if j = t then 0 else
      (((S j).choose i.val : ℝ)*(if b then y^(S j) else 1)) * ((S j:ℝ) - S s) := by
  rw [transformed,both_succ,swap_entry,swap_entry]
  simp only [Fin.val_succ, Fin.val_castSucc]
  by_cases hj : j = t
  · rw [if_pos hj, if_pos hj, if_pos hj]
    cases b
    · simp
    · simpa using choose_step (S s) i.val (S s) (y^(S s))
  · simp only [if_neg hj]
    exact choose_step _ _ _ _

def top (z : ℝ) : Matrix Bool Bool ℝ :=
  Matrix.of fun b c => if b then z else if c then 0 else 1

theorem top_det (z : ℝ) : (top z).det = z := by
  have hl : (top z).IsLowerTriangular := by
    intro i j h
    change i < j at h
    cases i <;> cases j <;> simp_all [top]
    exact ((by decide : ¬ true < false) h).elim
  rw [det_of_isLowerTriangular _ hl, Fintype.prod_bool]
  simp [top]

variable (hst : s ≠ t)

def minorScale (hst : s ≠ t) := fun j : Fin (2*k) => (S (eraseTwo s t hst j):ℝ) - S s

def minor (hst : s ≠ t) :=
  matD (S ∘ eraseTwo s t hst) y * diagonal (minorScale S s t hst)

def cutMatrix (hst : s ≠ t) := (transformed S y s t).submatrix
  (rowEquiv k) ((colEquiv s t hst).trans (flip k).symm)

theorem cut_blocks :
    cutMatrix S y s t hst =
    fromBlocks (top (y^S s)) ((cutMatrix S y s t hst).submatrix Sum.inl Sum.inr)
      0 (minor S y s t hst) := by
  ext i j
  rcases i with b|i <;> rcases j with c|j
  · rw [fromBlocks_apply₁₁]
    change transformed S y s t (0,b) ((flip k).symm (if c then t else s)) = _
    rw [entry_zero]
    cases b <;> cases c <;> simp [top,hst]
  · rw [fromBlocks_apply₁₂]
    rfl
  · rw [fromBlocks_apply₂₁]
    change transformed S y s t (((index k).symm i).2.succ,((index k).symm i).1)
      ((flip k).symm (if c then t else s)) = 0
    rw [entry_succ]
    cases c <;> simp [hst]
  · rw [fromBlocks_apply₂₂]
    change transformed S y s t (((index k).symm i).2.succ,((index k).symm i).1)
      ((flip k).symm (eraseTwo s t hst j)) = _
    rw [entry_succ, if_neg (eraseTwo_mem s t hst j).1, minor, mul_diagonal]
    rfl

theorem cut_det :
    |(cutMatrix S y s t hst).det| = |(repl S y s t).det| * (k.factorial:ℝ)^2 := by
  rw [cutMatrix,abs_det_submatrix_equiv_equiv, transformed, det_mul, swapM,
    det_submatrix_equiv_self,both_det,abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm]

end CramerAux

open CramerAux in
/-- Removing the node at s and the replaced column t leaves a smaller
alternant with one gap factor for each surviving column. -/
theorem cramer_det {k : ℕ} (S : Fin (2*(k+1)) → ℕ) {y : ℝ} (hy : 1 < y)
    (s t : Fin (2*(k+1))) (hst : s ≠ t) :
    |((matD S y).updateCol t
       (fun i => if ((index (k+1)).symm i).1 then matD S y i s else 0)).det| *
       (k.factorial:ℝ)^2 =
    y^(S s) * (∏ i ∈ (Finset.univ.erase s).erase t, |(S i:ℝ) - S s|) *
      |(matD (S ∘ eraseTwo s t hst) y).det| := by
  have hp := Finset.prod_map Finset.univ (eraseTwo s t hst).toEmbedding
    (fun i => |(S i : ℝ) - S s|)
  rw [eraseTwo_map] at hp
  change |(repl S y s t).det| * (k.factorial:ℝ)^2 = _
  rw [← cut_det S y s t hst, cut_blocks, det_fromBlocks_zero₂₁, top_det,
      minor, det_mul, det_diagonal, abs_mul, abs_mul, Finset.abs_prod,
      abs_of_nonneg (pow_nonneg (show 0 ≤ y by linarith) _), hp]
  change y^S s * (|(matD (S ∘ eraseTwo s t hst) y).det| *
    ∏ j, |minorScale S s t hst j|) =
    y^S s * (∏ j, |minorScale S s t hst j|) * |(matD (S ∘ eraseTwo s t hst) y).det|
  ring

/-- No remaining node moves more than two places to the left. -/
theorem eraseTwo_val_le {k : ℕ} (s t : Fin (2*(k+1))) (hst : s ≠ t)
    (j : Fin (2*k)) : (eraseTwo s t hst j).val ≤ j.val + 2 := by
  suffices hh : ∀ a : ℕ, ∀ i : Fin (2*k), 2*k ≤ i.val+a →
      (eraseTwo s t hst i).val ≤ i.val + 2 from hh (2*k) j (by omega)
  intro a
  induction a with
  | zero => intro i hi; omega
  | succ a ih =>
    intro i hi
    by_cases h : i.val + 1 < 2*k
    · let u : Fin (2*k) := ⟨i.val + 1, h⟩
      have hu : u.val = i.val+1 := rfl
      have hl := (eraseTwo s t hst).strictMono (show i < u from Nat.lt_succ_self _)
      have := ih u (by omega)
      omega
    · omega

theorem eraseTwo_le {k : ℕ} (S : Fin (2*(k+1)) → ℕ) (hs : StrictMono S)
    (s t : Fin (2*(k+1))) (hst : s ≠ t) (i : Fin (2*k)) :
    (S ∘ eraseTwo s t hst) i ≤ S ⟨i.val + 2, by omega⟩ :=
  hs.monotone (eraseTwo_val_le s t hst i)

end Alternant
end
end

section
noncomputable section
namespace Alternant
open Finset

variable {m n : ℕ}

private def vandOn (X : Fin n → ℝ) (U : Finset (Fin n)) : ℝ :=
  ∏ j ∈ U, ∏ i ∈ U, if i < j then X j - X i else 1

private theorem vandOn_full (X : Fin n → ℝ) : vandOn X univ = vand X := by
  apply prod_congr rfl
  intro j _
  rw [← prod_filter, show univ.filter (fun i => i < j) = Iio j by ext; simp]

private theorem vandOn_map (X : Fin n → ℝ) (e : Fin m ↪o Fin n) :
    vandOn X (univ.map e.toEmbedding) = vand (X ∘ e) := by
  rw [← vandOn_full, vandOn, vandOn, prod_map]
  apply prod_congr rfl
  intro j _
  rw [prod_map]
  apply prod_congr rfl
  intro i _
  change (if e i < e j then X (e j) - X (e i) else 1) = _
  simp only [e.lt_iff_lt, Function.comp_apply]

/-- Deleting a node removes exactly one factor for each other node. -/
private theorem vandOn_erase (X : Fin n → ℝ) (h : StrictMono X)
    (U : Finset (Fin n)) (t : Fin n) (ht : t ∈ U) :
    vandOn X U = vandOn X (U.erase t) * ∏ i ∈ U.erase t, |X i - X t| := by
  let F (i j : Fin n) := if i < j then X j - X i else 1
  have E : (∏ i ∈ U, F i t) = ∏ i ∈ U.erase t, F i t := by
    rw [← prod_erase_mul _ _ ht, show F t t = 1 by simp [F], mul_one]
  change (∏ j ∈ U, ∏ i ∈ U, F i j) =
    (∏ j ∈ U.erase t, ∏ i ∈ U.erase t, F i j) * ∏ i ∈ U.erase t, |X i - X t|
  rw [← prod_erase_mul U _ ht, E, ← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro j hj
  rw [← prod_erase_mul U _ ht, mul_assoc]
  have hne := (mem_erase.mp hj).1
  rcases hne.lt_or_gt with hjt | htj
  · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (h hjt))]
    simp [F, hjt, hjt.not_gt]
  · rw [abs_of_pos (sub_pos.mpr (h htj))]
    simp [F, htj, htj.not_gt]

private theorem vandTwo {k : ℕ} (X : Fin (2*(k+1)) → ℝ) (h : StrictMono X)
    (s t : Fin (2*(k+1))) (hst : s ≠ t) :
    vand X = vand (X ∘ eraseTwo s t hst) *
      (∏ i ∈ (univ.erase s).erase t, |X i - X s|) *
      (∏ i ∈ univ.erase t, |X i - X t|) := by
  rw [← vandOn_full, vandOn_erase X h univ t (mem_univ t),
    vandOn_erase X h (univ.erase t) s (by simp [hst]),
    erase_right_comm (a := t) (b := s), ← eraseTwo_map s t hst, vandOn_map]

private theorem vand_succ_id (n : ℕ) :
    vand (fun i : Fin (n+1) => (i.val:ℝ)) =
    vand (fun i : Fin n => (i.val:ℝ)) * (n.factorial:ℝ) := by
  rw [vand_succ]
  apply congrArg (fun r => vand (fun i : Fin n => (i.val:ℝ)) * r)
  calc
    (∏ j : Fin n, (((Fin.last n).val:ℝ) - j.castSucc.val)) =
        ∏ j : Fin n, (((Fin.revPerm j).val + 1:ℕ):ℝ) := by
      apply prod_congr rfl
      intro i _
      rw [Fin.val_last, Fin.val_castSucc, Fin.revPerm_apply, Fin.val_rev,
        show n - (i.val+1) + 1 = n - i.val by omega, Nat.cast_sub i.isLt.le]
    _ = _ := by
      rw [Equiv.prod_comp Fin.revPerm (fun j => ((j.val + 1 : ℕ):ℝ)), ← Nat.cast_prod,
        Fin.prod_univ_eq_prod_range (fun j => j+1), prod_range_add_one_eq_factorial]

/-- At all ones the Schur ratio for a double deletion separates into
the two incident gap products and the last two factorials. -/
theorem ones_delete {k : ℕ} (S : Fin (2*(k+1)) → ℕ) (hs : StrictMono S)
    (s t : Fin (2*(k+1))) (hst : s ≠ t) :
    schur (S ∘ eraseTwo s t hst) (fun _ => 1) *
      (∏ i ∈ (univ.erase s).erase t, |(S i:ℝ)-S s|) *
      (∏ i ∈ univ.erase t, |(S i:ℝ)-S t|) =
    schur S (fun _ => 1) * ((2*k+1).factorial:ℝ) * ((2*k).factorial:ℝ) := by
  have hv := vandTwo (fun i => (S i:ℝ)) (fun _ _ h => Nat.cast_lt.mpr (hs h)) s t hst
  simp only [Function.comp_def] at hv
  have h1 : (0:ℝ) < (2*k+1).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h2 : (0:ℝ) < (2*k).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have he : vand (fun i : Fin (2*(k+1)) => (i.val:ℝ)) =
      vand (fun i : Fin (2*k) => (i.val:ℝ)) *
        ((2*k).factorial:ℝ) * ((2*k+1).factorial:ℝ) := by
    rw [show 2*(k+1) = 2*k+1+1 by omega, vand_succ_id, vand_succ_id]
  rw [schur_ones _ (hs.comp (eraseTwo s t hst).strictMono), schur_ones S hs,
    he, hv, div_mul_eq_mul_div, div_mul_eq_mul_div]
  rw [← div_div, div_mul_cancel₀ _ h1.ne', ← div_div, div_mul_cancel₀ _ h2.ne']
  rfl

end Alternant
end
end

section
namespace PowerGap

open Matrix Finset

section Perturbation
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Expand the absolute determinant over permutations, then extend the sum to all maps. -/
theorem det_row_bound (M : Matrix ι ι ℝ) :
    |M.det| ≤ ∏ i, ∑ j, |M i j| := by
  classical
  let f : (ι → ι) → ℝ := fun σ => ∏ i, |M i (σ i)|
  let g : Equiv.Perm ι → (ι → ι) := fun σ => σ
  have hg : Function.Injective g := fun _ _ h => Equiv.ext (congrFun h)
  calc
    |M.det| = |∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M i (σ i)| := by
      rw [← det_transpose, det_apply']
      rfl
    _ ≤ ∑ σ : Equiv.Perm ι, |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M i (σ i)| :=
      abs_sum_le_sum_abs _ _
    _ = ∑ σ : Equiv.Perm ι, f (g σ) := by
      refine sum_congr rfl fun σ _ => ?_
      dsimp [f,g]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs|hs <;>
        simp [hs, Finset.abs_prod]
    _ = ∑ σ ∈ univ.image g, f σ := (sum_image hg.injOn).symm
    _ ≤ ∑ σ, f σ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => prod_nonneg (fun _ _ => abs_nonneg _))
    _ = _ := (Fintype.prod_sum (κ := fun _ : ι => ι) (fun i j => |M i j|)).symm

/-- A perturbation by a matrix with small absolute row sums preserves invertibility. -/
theorem one_add_det (F : Matrix ι ι ℝ) (h : ∀ i, ∑ j, |F i j| < 1) :
    (1+F).det ≠ 0 ∧ |(1+F).det| ≤ 2 ^ Fintype.card ι := by
  constructor
  · apply det_ne_zero_of_sum_row_lt_diag
    intro i
    simp only [Real.norm_eq_abs, Matrix.add_apply, Matrix.one_apply, if_true]
    have he : ∑ j ∈ univ.erase i, |(if i = j then (1:ℝ) else 0)+F i j| =
        ∑ j ∈ univ.erase i, |F i j| := by
      refine sum_congr rfl fun j hj => ?_
      rw [if_neg (mem_erase.mp hj).1.symm, zero_add]
    rw [he, sum_erase_eq_sub (mem_univ i)]
    linarith [h i, neg_le_abs (F i i), le_abs_self (1+F i i)]
  · apply (det_row_bound _).trans
    calc
      _ ≤ ∏ _i : ι, (2:ℝ) := by
        refine prod_le_prod (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
          (fun i _ => ?_)
        calc
          _ ≤ ∑ j, (|(1 : Matrix ι ι ℝ) i j| + |F i j|) :=
            sum_le_sum fun _ _ => abs_add_le _ _
          _ ≤ 2 := by
            rw [sum_add_distrib]
            have h1 : ∑ j, |(1 : Matrix ι ι ℝ) i j| = 1 := by simp [Matrix.one_apply, apply_ite abs]
            linarith [h i]
      _ = _ := by simp

theorem perturb_det (M P : Matrix ι ι ℝ) (δ : ι → ℝ) {B : ℝ}
    (hd : M.det ≠ 0) (hB : 0 < B) (hP : ∀ i, ∑ j, |P i j| < B)
    (hδ : ∀ i, |δ i| * B ≤ 1) :
    (M + M * P * diagonal δ).det ≠ 0 ∧
    |(M + M * P * diagonal δ).det| ≤ 2 ^ Fintype.card ι * |M.det| := by
  have h : ∀ i, ∑ j, |(P * diagonal δ) i j| < 1 := by
    intro i
    apply lt_of_mul_lt_mul_right _ hB.le
    rw [one_mul, sum_mul]
    refine lt_of_le_of_lt (sum_le_sum ?_) (hP i)
    intro j _
    rw [Matrix.mul_diagonal, abs_mul, mul_assoc]
    exact mul_le_of_le_one_right (abs_nonneg _) (hδ j)
  obtain ⟨hne,hle⟩ := one_add_det _ h
  have he : M + M * P * diagonal δ = M * (1 + P * diagonal δ) := by
    rw [mul_add,mul_one,mul_assoc]
  rw [he,det_mul,abs_mul,mul_comm (2 ^ Fintype.card ι)]
  exact ⟨mul_ne_zero hd hne, mul_le_mul_of_nonneg_left hle (abs_nonneg _)⟩

end Perturbation
end PowerGap
end

section
namespace PowerGap

open Matrix Finset

section Projection
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem sum_bound_erase (f : ι → ℝ) (i : ι) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ j, i ≠ j → f j ≤ c) :
    ∑ j ∈ univ.erase i, f j ≤ (Fintype.card ι : ℝ)*c := by
  calc
    _ ≤ ∑ _j ∈ univ.erase i, c :=
      sum_le_sum (fun j hj => h j (mem_erase.mp hj).1.symm)
    _ ≤ ∑ _j : ι, c :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => hc)
    _ = _ := by simp

/-- An idempotent's absolute row sums are controlled by its off-diagonal entries. -/
theorem projection_row (P : Matrix ι ι ℝ) {B : ℝ} (hb : 1 ≤ B)
    (hid : P*P = P) (hoff : ∀ i j, i ≠ j → |P i j| ≤ B) (i : ι) :
    ∑ j, |P i j| ≤ 3 * Fintype.card ι * B := by
  let L : ℝ := Fintype.card ι * B
  have hb' : 0 ≤ B := le_trans zero_le_one hb
  have hbl : B ≤ L := le_mul_of_one_le_left hb'
    (by exact_mod_cast Fintype.card_pos_iff.mpr (Nonempty.intro i))
  have hl : 1 ≤ L := hb.trans hbl
  have he : ∑ j ∈ univ.erase i, P i j * P j i = P i i - P i i ^ 2 := by
    rw [sum_erase_eq_sub (mem_univ i), ← Matrix.mul_apply, hid, sq]
  have hs : P i i ^ 2 - P i i ≤ L^2 := by
    calc
      _ ≤ |P i i - P i i^2| := by rw [abs_sub_comm]; exact le_abs_self _
      _ ≤ (Fintype.card ι : ℝ)*(B*B) := by
        rw [← he]
        apply (abs_sum_le_sum_abs _ _).trans
        apply sum_bound_erase _ _ _ (by positivity)
        intro j hj
        rw [abs_mul]
        exact mul_le_mul (hoff i j hj) (hoff j i hj.symm) (abs_nonneg _) hb'
      _ = L * B := by dsimp [L]; ring
      _ ≤ L^2 := by rw [sq]; exact mul_le_mul_of_nonneg_left hbl (by linarith)
  have hd : |P i i| ≤ 2*L := by
    by_contra! h
    have hh : 0 < (|P i i|-2*L)*(|P i i|+2*L-1) := by
      exact mul_pos (by linarith) (by linarith)
    nlinarith [sq_abs (P i i), le_abs_self (P i i)]
  have hu := sum_bound_erase (fun j => |P i j|) i B hb' (hoff i)
  rw [sum_erase_eq_sub (mem_univ i)] at hu
  dsimp [L] at hd
  linarith

/-- Cramer's rule transfers one-column determinant bounds to the projection. -/
theorem projected_perturbation (M E : Matrix ι ι ℝ) (δ : ι → ℝ) {B L : ℝ}
    (hd : M.det ≠ 0) (he : E*E = E) (hb : 1 ≤ B)
    (hl : 3 * Fintype.card ι * B < L)
    (hoff : ∀ i j, i ≠ j → |(M.updateCol i (fun k => (E*M) k j)).det| ≤ B * |M.det|)
    (hδ : ∀ i, |δ i| * L ≤ 1) :
    (M + E*M * diagonal δ).det ≠ 0 ∧
    |(M + E*M * diagonal δ).det| ≤ 2 ^ Fintype.card ι * |M.det| := by
  let P := M⁻¹ * (E*M)
  have hx : M*P = E*M := by
    dsimp [P]
    rw [← mul_assoc, mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hd), one_mul]
  have hid : P*P=P := by
    calc
      _ = M⁻¹ * (E*(M*P)) := by
        change M⁻¹ * (E*M) * P = _
        rw [mul_assoc, mul_assoc]
      _ = P := by rw [hx, ← mul_assoc E E, he]
  have hp : ∀ i j, i ≠ j → |P i j| ≤ B := by
    intro i j hij
    have ha : M.adjugate * (E*M) = M.det • P := by
      rw [← hx, ← mul_assoc, adjugate_mul, smul_mul_assoc, one_mul]
    have hm : (M.updateCol i (fun k => (E*M) k j)).det = M.det * P i j := by
      rw [← cramer_apply, cramer_eq_adjugate_mulVec]
      change (M.adjugate * (E*M)) i j = _
      rw [ha]
      rfl
    have hi := hoff i j hij
    rw [hm,abs_mul,mul_comm B] at hi
    exact le_of_mul_le_mul_left hi (abs_pos.mpr hd)
  have hL : 0 < L := lt_of_le_of_lt (by positivity) hl
  have hr : ∀ i, ∑ j, |P i j| < L := fun i =>
    lt_of_le_of_lt (projection_row P hb hid hp i) hl
  rw [← hx]
  exact perturb_det M P δ hd hL hr hδ

end Projection
end PowerGap
end

section
namespace Alternant
open Finset Real

namespace PillUpper

section
variable {N p m n : ℕ}

private def extVal (S : Fin N → ℕ) (i : ℕ) : ℝ :=
  if h : i < N then (S ⟨i,h⟩ : ℝ) else 0

private lemma extVal_fin (S : Fin N → ℕ) (i : Fin N) : extVal S i.val = (S i : ℝ) := by
  simp [extVal]

/-- Group the pairs by the number of intervening indices. -/
private theorem pair_reindex (f : ℕ → ℕ → ℝ) :
    (∑ j : Fin N, ∑ i ∈ Iio j, f i.val j.val) =
      ∑ l ∈ range N, ∑ i ∈ range (N - 1 - l), f i (l+1+i) := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij (fun a _ => ⟨a.1.val - 1 - a.2.val, a.2.val⟩) ?_ ?_ ?_ ?_
  · rintro ⟨j,i⟩ hi
    simp only [mem_sigma, mem_univ, true_and, mem_Iio, mem_range] at *
    omega
  · rintro ⟨j,i⟩ hi ⟨v,u⟩ hu e
    simp only [mem_sigma, mem_univ, true_and, mem_Iio, Sigma.mk.injEq, heq_eq_eq] at *
    have : i = u := Fin.ext e.2
    have : j = v := Fin.ext (by omega)
    simp_all
  · rintro ⟨l,i⟩ hi
    simp only [mem_sigma, mem_range] at hi
    refine ⟨⟨⟨l+1+i, by omega⟩, ⟨i, by omega⟩⟩, ?_, ?_⟩
    · simp [Fin.lt_def]
    · dsimp; rw [show l+1+i-1-i=l by omega]
  · rintro ⟨j,i⟩ hi
    simp only [mem_sigma, mem_univ, true_and, mem_Iio] at hi
    dsimp
    rw [show j.val - 1 - i.val + 1 + i.val = j.val by omega]

/-- Shifting an interval by a steps changes its sum by the difference of two sums
of length a. This also applies when the shifted intervals are disjoint. -/
private theorem dev_sum (E : ℕ → ℝ) (B : ℝ)
    (h : ∀ i j, i < N → j < N → E j - E i ≤ B) (a b : ℕ) (hab : a+b = N) :
    (∑ i ∈ range b, (E (a+i) - E i)) ≤ a * B := by
  have he : (∑ i ∈ range (a+b), E i) = ∑ i ∈ range (b+a), E i := by rw [add_comm]
  rw [sum_range_add, sum_range_add] at he
  calc
    _ = ∑ i ∈ range a, (E (b+i) - E i) := by rw [sum_sub_distrib, sum_sub_distrib]; linarith
    _ ≤ ∑ _i ∈ range a, B := by
      apply sum_le_sum
      intro i hi
      simp only [mem_range] at hi
      exact h _ _ (by omega) (by omega)
    _ = _ := by simp

private theorem scale_log (x h l : ℝ) (hx : 0 < x) (hh : 0 < h) (hl : 0 < l) :
    log (x / l) ≤ log h + (x - h*l) / (h*l) := by
  have hc := log_le_sub_one_of_pos (show 0 < x / (h*l) by positivity)
  rw [log_div hx.ne' (by positivity), log_mul hh.ne' hl.ne', ← div_self (show h*l ≠ 0 by positivity), ← sub_div] at hc
  rw [log_div hx.ne' hl.ne']
  linarith

/-- Bound the logarithm of the Vandermonde ratio by the linear mesh contribution
plus the error from the two ends of each shifted interval. -/
private theorem spacing_upper (S : Fin N → ℕ) (hS : StrictMono S)
    (hN : N = m*n) (hm : 0 < m) (hn : 0 < n) (hp : 0 < p)
    (hmp : m < p)
    (hd : ∀ i j : Fin N, |((S j : ℝ) - (p : ℝ)/m * j.val) -
      ((S i : ℝ) - (p : ℝ)/m * i.val)| ≤ (p : ℝ) - m) :
    (∑ j : Fin N, ∑ i ∈ Iio j, log (((S j : ℝ) - S i) / ((j.val : ℝ) - i.val))) ≤
      (N : ℝ)^2 / 2 * log ((p : ℝ)/m) + (m:ℝ) * N := by

  let h := (p : ℝ) / m
  have hh : 0 < h := by unfold h; positivity
  have hl : 1 ≤ h := by
    unfold h
    rw [le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast hmp.le
  have hnlog : 0 ≤ log h := log_nonneg hl
  have ht : 0 < N := by rw [hN]; positivity
  let E := fun i => extVal S i - h * i
  have hE (i j : ℕ) (hi : i < N) (hj : j < N) : E j - E i ≤ (p : ℝ) - m := by
    simpa [E, h, extVal, hi, hj] using
      (abs_le.mp (hd ⟨i,hi⟩ ⟨j,hj⟩)).2
  have hpv : (p : ℝ) - m ≤ (m:ℝ) * h := by
    have eq : h * m = (p : ℝ) := div_mul_cancel₀ _ (by positivity)
    linarith only [eq,Nat.cast_nonneg (α := ℝ) m]
  let F := fun i j : ℕ => log ((extVal S j - extVal S i) / ((j : ℝ) - i))
  have hsum : (∑ l ∈ range N, ((N-1-l : ℕ) : ℝ)) * 2 = (N : ℝ) * (N-1) := by
    rw [sum_range_reflect (fun l : ℕ => (l : ℝ))]
    have e := congrArg (Nat.cast : ℕ → ℝ) (sum_range_id_mul_two N)
    push_cast [Nat.cast_sub (show 1 ≤ N from ht)] at e
    exact e

  simp_rw [← extVal_fin S]
  change (∑ j : Fin N, ∑ i ∈ Iio j, F i.val j.val) ≤ _
  rw [pair_reindex]
  calc
    _ ≤ ∑ l ∈ range N, (((N - 1 - l : ℕ) : ℝ) * log h + (m:ℝ)) := by
      apply sum_le_sum
      intro l hmem
      have lh := mem_range.mp hmem
      let a := l+1
      let b := N-1-l
      have ha' : 0 < a := by unfold a; omega
      have hab : a+b = N := by unfold a b; omega
      have hdev := dev_sum E _ hE a b hab
      calc
        _ ≤ ∑ i ∈ range b, (log h + (E (a+i) - E i) / (h * a)) := by
          apply sum_le_sum
          intro i hi
          have ib := mem_range.mp hi
          have ia : i < a+i := by omega
          have ij : a+i < N := by omega
          have hx : 0 < extVal S (a+i) - extVal S i := by
            simp only [extVal, dif_pos ij, dif_pos (ia.trans ij), sub_pos, Nat.cast_lt]
            exact hS (show (⟨i,_⟩ : Fin N) < ⟨a+i,_⟩ from ia)
          have e : E (a+i) - E i = (extVal S (a+i) - extVal S i) - h * a := by
            simp only [E, Nat.cast_add]; ring
          change F i (a+i) ≤ _
          unfold F
          rw [e, Nat.cast_add, add_sub_cancel_right]
          exact scale_log _ _ _ hx hh (by positivity)
        _ ≤ _ := by
          rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_div]
          apply add_le_add (le_refl _)
          rw [div_le_iff₀ (by positivity)]
          apply hdev.trans
          convert mul_le_mul_of_nonneg_left hpv (Nat.cast_nonneg (α := ℝ) a) using 1
          ring
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, sum_const, card_range, nsmul_eq_mul]
      change _ ≤ (N : ℝ)^2 / 2 * log h + _
      have hbound : (∑ l ∈ range N, ((N-1-l : ℕ) : ℝ)) ≤ (N : ℝ)^2/2 := by linarith
      linarith [mul_le_mul_of_nonneg_right hbound hnlog]

private theorem spacing_log_ratio (S : Fin N → ℕ) (hS : StrictMono S) :
    log ((∏ j : Fin N, ∏ i ∈ Iio j, ((S j : ℝ) - S i)) /
      (∏ j : Fin N, ∏ i ∈ Iio j, ((j.val : ℝ) - i.val))) =
    ∑ j : Fin N, ∑ i ∈ Iio j, log (((S j : ℝ) - S i) / ((j.val : ℝ) - i.val)) := by
  have hn (j i : Fin N) (hi : i ∈ Iio j) :
      ((S j : ℝ) - S i) / ((j.val : ℝ) - i.val) ≠ 0 := by
    have hij := mem_Iio.mp hi
    apply div_ne_zero <;> apply (sub_pos.mpr _).ne'
    · exact_mod_cast hS hij
    · exact_mod_cast (show i.val < j.val from hij)
  simp_rw [← prod_div_distrib]
  rw [log_prod (fun j _ => prod_ne_zero_iff.mpr (hn j))]
  exact sum_congr rfl fun j _ => log_prod (hn j)


end

private lemma degree_bound {N M : ℕ} (S : Fin N → ℕ) (hS : StrictMono S)
    (hM : ∀ i, S i < M) (i : Fin N) : S i ≤ M-N+i.val := by
  have move (d : ℕ) (h : i.val + d < N) : S i + d ≤ S ⟨i.val+d,h⟩ := by
    induction d with
    | zero => simp
    | succ d ih =>
      have h' : i.val + d < N := by omega
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih h')
        (hS (show (⟨i.val+d,h'⟩:Fin N) < ⟨i.val + d.succ,h⟩ by rw [Fin.lt_def]; simp)))
  have ht : i.val + (N-1-i.val) < N := by omega
  have := (move _ ht).trans_lt (hM _)
  omega

private lemma block_prod_aux (N k d : ℕ) (hN : N = k+k) (y : ℝ) :
    (∏ i : Fin N, (if i.val < k then (1:ℝ) else y)^d) = y^(k*d) := by
  subst N
  rw [Fin.prod_univ_add]
  simp [Fin.val_castAdd, pow_mul']

private lemma schur_bound {k M : ℕ} (S : Fin (2*k) → ℕ) (hS : StrictMono S)
    (hM : ∀ i, S i < M) {y : ℝ} (hy : 1 < y) :
    log (schur S (block k y)) ≤ k*((M-2*k:ℕ):ℝ)*log y + log (schur S (fun _ => 1)) := by
  have hby (i : Fin (2*k)) : 1 ≤ block k y i := by
    unfold block
    split <;> linarith
  have hp (i : Fin (2*k)) : 0 < block k y i := zero_lt_one.trans_le (hby i)
  have ho : 0 < schur S (fun _ => 1) := schur_pos S _ hS (fun _ => zero_lt_one)
  have hc := schur_le S (block k y) (fun _ => 1) (block k y) hS
    (degree_bound S hS hM) hp (fun _ => zero_lt_one) hby (fun _ => by simp)
  have hprod : (∏ i, block k y i ^ (M-2*k)) = y^(k*(M-2*k)) :=
    block_prod_aux _ k _ (two_mul k) y
  rw [hprod] at hc
  have hlog := log_le_log (schur_pos S _ hS hp) hc
  rw [log_mul (pow_pos (zero_lt_one.trans hy) _).ne' ho.ne', log_pow, Nat.cast_mul] at hlog
  exact hlog

private lemma small_gap {y : ℝ} {p : ℕ} (hy : 1 < y) (hp : 0 < p) :
    log (y-1) ≤ log y + log (log (y^p)/p) := by
  have hy' := zero_lt_one.trans hy
  have h : log (y^p) / p = log y := by
    rw [log_pow, mul_div_cancel_left₀ _ (by positivity)]
  have he := log_le_sub_one_of_pos (inv_pos.mpr hy')
  rw [log_inv] at he
  rw [h, ← log_mul hy'.ne' (log_pos hy).ne']
  apply log_le_log (sub_pos.mpr hy)
  have h1 := mul_le_mul_of_nonneg_left he hy'.le
  rw [mul_sub, mul_inv_cancel₀ hy'.ne', mul_one] at h1
  linarith

private lemma log_det {p n k : ℕ} (S : Fin (2*k) → ℕ) (hS : StrictMono S)
    (hN : 2*k ≤ n*p) (hp : 0 < p) (hM : ∀ i, S i < n*p)
    {y : ℝ} (hy : 1 < y) :
    (matD S y).det ≠ 0 ∧ log |(matD S y).det| ≤
      (k:ℝ)*n*log (y^p) + (k:ℝ)^2*log (log (y^p)/p) + log (schur S (fun _ => 1)) := by
  have hy' := zero_lt_one.trans hy
  have hy1 := sub_pos.mpr hy
  have hs : 0 < schur S (block k y) := schur_pos S _ hS (fun i => by
    unfold block
    split <;> linarith)
  rw [← abs_pos, confluent S y hS hy]
  refine ⟨by positivity, ?_⟩
  rw [log_mul (by positivity) hs.ne',log_mul (by positivity) (by positivity),log_pow,log_pow]
  have hl := schur_bound S hS hM hy
  have hpow : ((k*(k-1)/2:ℕ):ℝ) ≤ (k:ℝ)^2 := by
    exact_mod_cast (show k*(k-1)/2 ≤ k^2 by
      exact (Nat.div_le_self _ _).trans (by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
  rw [Nat.cast_sub hN, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at hl
  have hp2 : (p:ℝ)*log y = log (y^p) := by rw [log_pow]
  rw [Nat.cast_mul]
  linarith only [hl, mul_le_mul_of_nonneg_right hpow (log_pos hy).le,
    mul_le_mul_of_nonneg_left (small_gap hy hp) (sq_nonneg (k:ℝ)),
    congrArg (fun x : ℝ => (k:ℝ)*n*x) hp2]

-- The denominator contributes 2*A/m + 4*Y/n after division by k².
-- The two remaining error terms contribute at most 4/n + 2*log(2)/k.
private lemma scale {m n k A Y Z L : ℝ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hk : k = m*n)
    (ha : 0 ≤ A) (hy : Y ≤ n) (hz : 0 ≤ Z) (h : 2*A+Z+11 < L) :
    2*k*(n*A+2*m*Y) + (2*k*log 2 + (k*n*Z - k^2*L + 2*m*(2*k))) < 0 := by
  have hn' : 0 < n := by linarith
  have hm' : 0 < m := by linarith
  have hnk : n ≤ k := by rw [hk]; exact le_mul_of_one_le_left hn'.le hm
  have hmk : m ≤ k := by rw [hk]; exact le_mul_of_one_le_right hm'.le hn
  have hk' : 0 < k := hn'.trans_le hnk
  have h₂ : log 2 ≤ k := by linarith only [log_two_lt_d9, hn, hnk]
  have hb : n*A + 2*m*Y ≤ k*A + 2*k := by
    linarith only [mul_le_mul_of_nonneg_right hnk ha, mul_le_mul_of_nonneg_left hy hm'.le, hk]
  have h₁ := mul_le_mul_of_nonneg_left hb hk'.le
  have h₃ := mul_le_mul_of_nonneg_left hnk (mul_nonneg hk'.le hz)
  have h₄ := mul_le_mul_of_nonneg_left hmk hk'.le
  have h₅ := mul_le_mul_of_nonneg_left h₂ hk'.le
  linarith only [mul_lt_mul_of_pos_left h (show 0 < k^2 by positivity),
    sq_nonneg k, h₁, h₃, h₄, h₅]

private lemma combine {p n m k : ℕ} {D z a y : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hp : 0 < p) (hN : 2*k = (2*m)*n)
    (hD : 0 < D) (hz : 1 < z) (ha : 1 ≤ a) (hy : 1 < y) (hn' : log y ≤ n)
    (hnum : 2*log a + log (z^p) + 11 < log (((2*m:ℕ):ℝ)^2/((p:ℝ)*log (z^p))))
    (hdet : log D ≤ (k:ℝ)*n*log (z^p) + (k:ℝ)^2*log (log (z^p)/p) +
      (((2*k:ℕ):ℝ)^2 / 2 * log ((p : ℝ)/((2*m:ℕ):ℝ)) + ((2*m:ℕ):ℝ) * ((2*k:ℕ):ℝ))) :
    (a^n*y^(2*m))^(2*k) * (2^(2*k) * D) < 1 := by
  have hmn : k = m*n := by rw [mul_assoc] at hN; omega
  have hk : (k:ℝ) = (m:ℝ)*n := by exact_mod_cast hmn
  have hZ : 0 < log (z^p) := log_pos (one_lt_pow₀ hz hp.ne')
  have ha' := zero_lt_one.trans_le ha
  have hy' := zero_lt_one.trans hy
  push_cast at hnum hdet
  have hc := scale (by exact_mod_cast hm) (by exact_mod_cast hn) hk
    (log_nonneg ha) hn' hZ.le hnum
  have hlog : log (((2:ℝ)*m)^2/(p*log (z^p))) =
      -(log (log (z^p)/p) + 2*log ((p:ℝ)/(2*m))) := by
    rw [log_div (by positivity) (by positivity),log_pow,log_mul (by positivity) hZ.ne',
      log_div hZ.ne' (by positivity),log_div (by positivity) (by positivity)]
    push_cast
    ring
  rw [hlog] at hc
  rw [← log_lt_log_iff (by positivity) zero_lt_one, log_one,
    log_mul (by positivity) (by positivity), log_pow, log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_mul (by positivity) hD.ne', log_pow]
  push_cast
  linarith only [hc,hdet]

end PillUpper

/-- The weighted denominator and the analytic determinant bound force a contradiction
when the interpolation columns are sufficiently numerous. -/
theorem psmall {p m n k : ℕ} (S : Fin (2*k) → ℕ) (hS : StrictMono S)
    (hN : 2*k = (2*m)*n) (hm : 0 < m) (hn : 0 < n) (hp : 2*m < p)
    (hd : ∀ i j : Fin (2*k), |((S j : ℝ) - (p : ℝ)/((2*m:ℕ):ℝ) * j.val) -
      ((S i : ℝ) - (p : ℝ)/((2*m:ℕ):ℝ) * i.val)| ≤ (p : ℝ) - ((2*m:ℕ):ℝ))
    (hM : ∀ i, S i < n*p) {z a y : ℝ} (hz : 1 < z) (ha : 1 ≤ a)
    (hy : 1 < y) (hn' : log y ≤ n)
    (hnum : 2*log a + log (z^p) + 11 < log (((2*m:ℕ):ℝ)^2/((p:ℝ)*log (z^p)))) :
    (matD S z).det ≠ 0 ∧ (a^n*y^(2*m))^(2*k) * (2^(2*k) * |(matD S z).det|) < 1 := by
  have hp' : 0 < p := by omega
  have hupper : 2*k ≤ n*p := by
    rw [hN,mul_comm n]
    exact Nat.mul_le_mul_right n hp.le
  obtain ⟨hne,hdet⟩ := PillUpper.log_det S hS hupper hp' hM hz
  refine ⟨hne, PillUpper.combine hm hn hp' hN (abs_pos.mpr hne) hz ha hy hn' hnum ?_⟩
  apply hdet.trans
  apply add_le_add_right
  rw [schur_ones S hS]
  unfold vand
  rw [PillUpper.spacing_log_ratio S hS]
  exact PillUpper.spacing_upper S hS hN (by positivity) hn hp' hp hd

end Alternant
end

section
noncomputable section
namespace Alternant

open Finset

private theorem poff_middle_bound (k : ℕ) :
    ((2*k).factorial : ℝ) ≤ 2^(2*k) * (k.factorial : ℝ)^2 := by
  have he := Nat.choose_mul_factorial_mul_factorial (n := 2*k) (k := k) (by omega)
  rw [show 2*k-k=k by omega, mul_assoc, ← sq] at he
  rw [← he]
  exact_mod_cast Nat.mul_le_mul_right (k.factorial^2) (Nat.choose_le_two_pow (2*k) k)

private theorem poff_power {k M p u : ℕ} (hu : u ≤ M) {y : ℝ}
    (hy : 1 < y) (hp : 0 < p) :
    y^u * y^(k*(k-1)/2) * y^(2*M) * (y-1)^(k*k) ≤
      y^(3*M) * y^((k+1)*(k+1-1)/2) *
        (((p:ℝ)/Real.log (y^p))^(2*k+1) * (y-1)^((k+1)*(k+1))) := by
  have hy0 : 0 < y := by linarith
  have hy1 : 0 < y-1 := by linarith
  have hL : 0 < Real.log (y^p) := Real.log_pos (one_lt_pow₀ hy hp.ne')
  have he : Real.log (y^p) = p * Real.log y := Real.log_pow _ _
  have hl : 1 ≤ ((p:ℝ)/Real.log (y^p))*(y-1) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hL, one_mul]
    rw [he]
    exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hy0) (by positivity)
  have he' : (y-1)^(k*k) ≤
      ((p:ℝ)/Real.log (y^p))^(2*k+1) * (y-1)^((k+1)*(k+1)) := by
    rw [show (k+1)*(k+1) = 2*k+1+k*k by ring,pow_add (y-1), ← mul_assoc, ← mul_pow]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hl)
  have ht : k*(k-1)/2 ≤ (k+1)*(k+1-1)/2 :=
    Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
  apply mul_le_mul _ he' (by positivity) (by positivity)
  rw [← pow_add, ← pow_add, ← pow_add]
  exact pow_le_pow_right₀ hy.le (by omega)

private theorem poff_schur_aux {ds dt z u Z U H a b : ℝ}
    (hu : 0 < u) (hs : 0 ≤ ds) (ht : 0 ≤ dt)
    (hy : Z * u ≤ H * U * z) (he : z * ds * dt = u * a * b) :
    ds * Z * dt ≤ H * U * a * b := by
  apply le_of_mul_le_mul_right _ hu
  calc
    _ = Z * u * (ds*dt) := by ring
    _ ≤ H * U * z * (ds*dt) := mul_le_mul_of_nonneg_right hy (mul_nonneg hs ht)
    _ = H * U * (z*ds*dt) := by ring
    _ = _ := by rw [he]; ring

private theorem poff_combine {c d f a b ds dt Y Z W X H R T U L : ℝ}
    (hdt : 0 < dt) (hf : 0 < f) (hy : 0 ≤ Y) (hz : 0 ≤ W) (hx : 0 ≤ X)
    (hu : 0 ≤ U) (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ R) (hd : 0 ≤ d)
    (hcr : c * f^2 = Y * ds * (W * X * Z)) (hdet : d = T * U)
    (hs : ds * Z * dt ≤ H * U * a * b)
    (hpow : Y * W * H * X ≤ R * T) (hfac : b ≤ L * f^2) :
    c ≤ (a/dt * L * R) * d := by
  apply le_of_mul_le_mul_right _ (show 0 < f^2 * dt by positivity)
  rw [← mul_assoc c, hcr]
  calc
    _ = (Y * W * X) * (ds * Z * dt) := by ring
    _ ≤ (Y * W * X) * (H * U * a * b) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (Y * W * H * X) * (U * a * b) := by ring
    _ ≤ (R * T) * (U * a * b) :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = R * d * a * b := by rw [hdet]; ring
    _ ≤ R * d * a * (L * f^2) := by
      exact mul_le_mul_of_nonneg_left hfac (by positivity)
    _ = _ := by field_simp

/-- The off-diagonal Cramer determinants for an arbitrary integral node set. -/
private theorem poff_bound {k M p : ℕ} (S : Fin (2*(k+1)) → ℕ) (hs : StrictMono S)
    (hM : ∀ i, S i ≤ M) {y : ℝ} (hy : 1 < y) (hp : 0 < p)
    (s t : Fin (2*(k+1))) (hst : s ≠ t) :
    |((matD S y).updateCol t
       (fun i => if ((index _).symm i).1 then matD S y i s else 0)).det| ≤
      ((((2*k+1).factorial:ℝ) / (∏ i ∈ Finset.univ.erase t, |(S i:ℝ)-S t|)) *
      2^(2*k) * ((p:ℝ)/Real.log (y^p))^(2*k+1) * y^(3*M)) * |(matD S y).det| := by
  let Z := S ∘ eraseTwo s t hst
  have hz : StrictMono Z := hs.comp (eraseTwo s t hst).strictMono
  have hdt : 0 < ∏ i ∈ univ.erase t, |(S i:ℝ)-S t| := by
    refine prod_pos fun i hi => abs_pos.mpr (sub_ne_zero.mpr ?_)
    exact_mod_cast hs.injective.ne (mem_erase.mp hi).1
  have hds : 0 ≤ ∏ i ∈ (univ.erase s).erase t, |(S i:ℝ)-S s| :=
    prod_nonneg (fun _ _ => abs_nonneg _)
  have hsch := poff_schur_aux (schur_pos S _ hs (fun _ => zero_lt_one)) hds hdt.le
    (deletion S Z hs hz hM (eraseTwo_le S hs s t hst) hy) (ones_delete S hs s t hst)
  have hy0 : 0 < y := by linarith
  have hy1 : 0 < y-1 := by linarith
  have hL : 0 < Real.log (y^p) := Real.log_pos (one_lt_pow₀ hy hp.ne')
  have hU : 0 < schur S (block (k+1) y) := schur_pos S _ hs (by
    intro i
    unfold block
    split <;> linarith)
  have hf : 0 < (k.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hpow := poff_power (k := k) (hM s) hy hp
  rw [show y^(3*M) * y^((k+1)*(k+1-1)/2) * (((p:ℝ)/Real.log (y^p))^(2*k+1) * (y-1)^((k+1)*(k+1))) =
      (((p:ℝ)/Real.log (y^p))^(2*k+1) * y^(3*M)) *
        (y^((k+1)*(k+1-1)/2) * (y-1)^((k+1)*(k+1))) by ring] at hpow
  have hcr := cramer_det S hy s t hst
  rw [confluent Z y hz hy] at hcr
  rw [mul_assoc (_ * (2:ℝ)^(2*k)) (((p:ℝ)/Real.log (y^p))^(2*k+1)) (y^(3*M))]
  refine poff_combine hdt hf ?_ ?_ ?_ hU.le ?_ ?_ ?_ (abs_nonneg _) hcr
    (confluent S y hs hy) hsch hpow (poff_middle_bound k) <;> positivity

variable {N : ℕ}

private theorem poff_index_gap (S : Fin N → ℕ) (hS : StrictMono S)
    {i j : Fin N} (h : i < j) : j.val - i.val ≤ S j - S i := by
  suffices ∀ l : ℕ, ∀ k : Fin N, k.val = i.val + l → S i + l ≤ S k by
    have := this (j.val-i.val) j (by omega)
    omega
  intro l
  induction l with
  | zero =>
    intro k hk
    simp [Fin.ext (show k.val = i.val by omega)]
  | succ l ih =>
    intro k hk
    let u : Fin N := ⟨i.val + l, by omega⟩
    have := ih u rfl
    have := hS (show u < k by simp only [Fin.lt_def, u]; omega)
    omega

private theorem poff_left (t : Fin N) (f : Fin N → ℝ) (g : ℕ → ℝ)
    (hf : ∀ j : Fin N, ∀ l : ℕ, t.val = j.val + (l+1) → f j = g l) :
    (∏ j ∈ Iio t, f j) = ∏ l ∈ range t.val, g l := by
  apply prod_bij (fun j _ => t.val-1-j.val)
  · intro j hj
    rw [mem_Iio] at hj
    rw [mem_range]
    omega
  · intro j hj i hi e
    rw [mem_Iio] at hj hi
    omega
  · intro l hl
    rw [mem_range] at hl
    refine ⟨⟨t.val-1-l, by omega⟩, ?_, ?_⟩
    · simp only [mem_Iio, Fin.lt_def]; omega
    · dsimp; omega
  · intro j hj
    rw [mem_Iio] at hj
    apply hf
    omega

private theorem poff_right (t : Fin N) (f : Fin N → ℝ) (g : ℕ → ℝ)
    (hf : ∀ j : Fin N, ∀ l : ℕ, j.val = t.val + (l+1) → f j = g l) :
    (∏ j ∈ Ioi t, f j) = ∏ l ∈ range (N-1-t.val), g l := by
  apply prod_bij (fun j _ => j.val-1-t.val)
  · intro j hj
    rw [mem_Ioi] at hj
    rw [mem_range]
    omega
  · intro j hj i hi e
    rw [mem_Ioi] at hj hi
    omega
  · intro l hl
    rw [mem_range] at hl
    refine ⟨⟨t.val+(l+1), by omega⟩, ?_, ?_⟩
    · simp only [mem_Ioi, Fin.lt_def]; omega
    · dsimp; omega
  · intro j hj
    rw [mem_Ioi] at hj
    apply hf
    omega

private theorem poff_gap_le (S : Fin N → ℕ) (hS : StrictMono S)
    {i j : Fin N} (h : i < j) : (j.val : ℝ) - i.val ≤ (S j : ℝ) - S i := by
  have hw := poff_index_gap S hS h
  rw [← Nat.cast_sub (show i.val ≤ j.val from h.le), ← Nat.cast_sub (hS h).le]
  exact_mod_cast hw

/-- Distinct integer nodes have distances at least as large as their index gaps.
The products on the two sides of one node yield two factorials. -/
private theorem poff_spacing (S : Fin N → ℕ) (hs : StrictMono S) (t : Fin N) :
    ((N-1).factorial : ℝ) / (∏ i ∈ univ.erase t, |(S i:ℝ)-S t|) ≤ 2^(N-1) := by
  have hp : 0 < ∏ i ∈ univ.erase t, |(S i:ℝ)-S t| := by
    refine prod_pos fun i hi => abs_pos.mpr (sub_ne_zero.mpr ?_)
    exact_mod_cast hs.injective.ne (mem_erase.mp hi).1
  let f (i : Fin N) := |(i.val : ℝ) - t.val|
  let g (l : ℕ) := ((l+1:ℕ) : ℝ)
  have he (r : ℕ) : ∏ l ∈ range r, g l = (r.factorial : ℝ) := by
    unfold g
    rw [← Nat.cast_prod, prod_range_add_one_eq_factorial]
  have hL : (∏ i ∈ Iio t, f i) = (t.val.factorial : ℝ) := by
    rw [← he]
    apply poff_left
    intro i l e
    unfold f g
    rw [e, Nat.cast_add, abs_sub_comm, add_sub_cancel_left, abs_of_nonneg (by positivity)]
  have hR : (∏ i ∈ Ioi t, f i) = ((N-1-t.val).factorial : ℝ) := by
    rw [← he]
    apply poff_right
    intro i l e
    unfold f g
    rw [e, Nat.cast_add, add_sub_cancel_left, abs_of_nonneg (by positivity)]
  have hprod : (∏ i ∈ univ.erase t, f i) ≤ (∏ i ∈ univ.erase t, |(S i:ℝ)-S t|) := by
    apply prod_le_prod (fun _ _ => abs_nonneg _)
    intro i hi
    unfold f
    rcases (mem_erase.mp hi).1.lt_or_gt with h | h
    · have hlt : (i.val:ℝ) < t.val := by exact_mod_cast h
      rw [abs_sub_comm, abs_sub_comm (S i:ℝ), abs_of_pos (sub_pos.mpr hlt)]
      exact (poff_gap_le S hs h).trans (le_abs_self _)
    · have hlt : (t.val:ℝ) < i.val := by exact_mod_cast h
      rw [abs_of_pos (sub_pos.mpr hlt)]
      exact (poff_gap_le S hs h).trans (le_abs_self _)
  have heq : univ.erase t = Iio t ∪ Ioi t := by
    ext x
    simp only [mem_erase, mem_univ, and_true, mem_union, mem_Iio, mem_Ioi, lt_or_lt_iff_ne]
  have hd : Disjoint (Iio t) (Ioi t) :=
    disjoint_left.mpr fun _ hi hj => (not_lt_of_ge (mem_Iio.mp hi).le) (mem_Ioi.mp hj)
  rw [div_le_iff₀ hp]
  apply le_trans _ (mul_le_mul_of_nonneg_left hprod (by positivity))
  rw [heq, prod_union hd, hL, hR]
  have hc := Nat.choose_mul_factorial_mul_factorial (n := N-1) (k := t.val) (by omega)
  rw [← hc, mul_assoc]
  exact_mod_cast Nat.mul_le_mul_right (t.val.factorial * (N-1-t.val).factorial)
    (Nat.choose_le_two_pow (N-1) t.val)

open Real

private theorem poff_factor {r p n : ℕ} (hp : 0 < p) {z : ℝ} (hz : 1 < z)
    (hl : log (z^p) ≤ p) {F : ℝ} (hf : F ≤ 2^(r+1)) :
    F * 2^r * ((p:ℝ)/log (z^p))^(r+1) * z^(3*(n*p)) ≤
      exp (((r+2:ℕ):ℝ)*log (4*(p:ℝ)/log (z^p)) + 3*(n:ℝ)*log (z^p)) := by
  have hz0 : 0 < z := by linarith
  have hL : 0 < log (z^p) := log_pos (one_lt_pow₀ hz hp.ne')
  have he : 1 ≤ (p:ℝ)/log (z^p) := (one_le_div hL).mpr hl
  have h3 : 3*(n:ℝ)*log (z^p) = log ((z^p)^(3*n)) := by
    conv_rhs => rw [log_pow, Nat.cast_mul]
    norm_num
  rw [h3, ← log_pow, exp_add, exp_log (by positivity), exp_log (by positivity),
    show 3*(n*p) = p*(3*n) by ring, pow_mul z,
    show 4*(p:ℝ)/log (z^p) = 2*2*((p:ℝ)/log (z^p)) by ring, mul_pow, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul _ (pow_le_pow_right₀ he (by omega)) (by positivity) (by positivity)
  exact mul_le_mul (hf.trans (pow_le_pow_right₀ (by norm_num) (by omega)))
    (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity)

/-- The off-diagonal determinant bound uses only strict ordering and
integrality of the nodes. No distribution hypothesis is needed. -/
theorem poff {p n k : ℕ} (S : Fin (2*k) → ℕ) (hS : StrictMono S)
    (hp : 0 < p) (hM : ∀ i, S i < n*p) {z : ℝ}
    (hz : 1 < z) (hl : Real.log (z^p) ≤ p) (s t : Fin (2*k)) (hst : s ≠ t) :
    |((matD S z).updateCol t (fun i => if ((index _).symm i).1 then matD S z i s else 0)).det| ≤
      Real.exp (((2*k:ℕ):ℝ)*Real.log (4*(p:ℝ)/Real.log (z^p)) + 3*(n:ℝ)*Real.log (z^p)) *
        |(matD S z).det| := by
  cases k with
  | zero => exact Fin.elim0 s
  | succ k =>
    have hf := poff_spacing S hS t
    rw [show 2*(k+1)-1=2*k+1 by omega] at hf
    apply (poff_bound (M := n*p) S hS (fun i => (hM i).le) hz hp s t hst).trans
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have hcard : ((2*(k+1):ℕ):ℝ) = ((2*k+2:ℕ):ℝ) := by
      exact_mod_cast (show 2*(k+1) = 2*k+2 by omega)
    rw [hcard]
    exact poff_factor (r := 2*k) hp hz hl hf

end Alternant
end
end

section
namespace DiagP
open Real

/-- Writing p = s⁴, bound the logarithm by a linear function of s. -/
private theorem log_budget {s L : ℝ} (hs : 1 ≤ s) (hl : 0 < L) :
    log (4*s^4/L) ≤ (|log (4/L)| + 4)*s := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  rw [show 4*s^4/L = (4/L)*s^4 by ring,
    log_mul (by positivity) (by positivity), log_pow]
  norm_num
  linarith only [log_le_sub_one_of_pos hs0, le_abs_self (log (4/L)),
    le_mul_of_one_le_right (abs_nonneg (log (4/L))) hs]

private theorem budget_aux {s L C K m : ℝ} (hs : 1 ≤ s) (hl : 0 < L) (hc : 0 ≤ C)
    (hk : 0 < K) (hm : 0 ≤ m) (hm' : m ≤ (K+1)*s^2)
    (hb : 18*(K+1) + 6*(K+1)*(|log (4/L)|+4) + 9*L + 2*C < s) :
    18*m + 6*m*log (4*s^4/L) + 9*L + 2*C < s^4 := by
  have hs0 := zero_lt_one.trans_le hs
  have hu : m ≤ (K+1)*s^3 :=
    hm'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by decide : 2 ≤ 3)) (by positivity))
  have hv : m*log (4*s^4/L) ≤ (K+1)*s^2*((|log (4/L)| + 4)*s) :=
    (mul_le_mul_of_nonneg_left (log_budget hs hl) hm).trans
      (mul_le_mul_of_nonneg_right hm' (by positivity))
  have hw : 9*L + 2*C ≤ (9*L + 2*C)*s^3 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ hs)
  linarith only [hu, hv, hw, mul_lt_mul_of_pos_right hb (show 0 < s^3 by positivity)]

private theorem lower_bound {A L K s m : ℝ} (hl : 0 < L) (hk : 1 ≤ K)
    (he : exp (2*A+L+11)*L ≤ K) (hs : 0 < s) (hm : K*s^2 ≤ m) :
    2*A+L+11 < log ((2*m)^2/(s^4*L)) := by
  have hk0 := zero_lt_one.trans_le hk
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  rw [lt_log_iff_exp_lt (by positivity), lt_div_iff₀ (by positivity)]
  have he' : exp (2*A+L+11)*L < 4*K^2 := by nlinarith only [he,hk]
  linarith only [mul_lt_mul_of_pos_right he' (show 0 < s^4 by positivity),
    pow_le_pow_left₀ (by positivity) hm 2]

/-- Choose m just above a constant multiple of √p. A fourth-root estimate
absorbs the logarithm into the eventual linear budget_aux. -/
theorem params (A L C : ℝ) (ha : 0 ≤ A) (hl : 0 < L) (hc : 0 ≤ C) :
    ∃ D : ℕ, ∀ p : ℕ, D < p → ∃ m : ℕ, 0 < m ∧ 2*m < p ∧ L ≤ (p:ℝ) ∧
      2*A+L+11 < log (((2*m:ℕ):ℝ)^2/((p:ℝ)*L)) ∧
      18*(m:ℝ) + 6*m*log (4*(p:ℝ)/L) + 9*L + 2*C < p := by
  let K := exp (2*A+L+11) * max L 1
  have hk : 1 ≤ K :=
    one_le_mul_of_one_le_of_one_le (one_le_exp_iff.mpr (by positivity)) (le_max_right _ _)
  have he : exp (2*A+L+11)*L ≤ K :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (exp_pos _).le
  have hk0 := zero_lt_one.trans_le hk
  let B := 18*(K+1) + 6*(K+1)*(|log (4/L)|+4) + 9*L + 2*C
  have hb : 1 ≤ B := by
    have hu : 0 ≤ (K+1)*(|log (4/L)|+4) := by positivity
    unfold B
    linarith only [hu,hk,hl,hc]
  refine ⟨⌈max L (B^4)⌉₊, fun p hp => ?_⟩
  have hd : max L (B^4) < (p:ℝ) := lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hp)
  obtain ⟨hlp,hbp⟩ := max_lt_iff.mp hd
  let s := √(√(p:ℝ))
  have hs0 : 0 < s := by unfold s; exact sqrt_pos.mpr (sqrt_pos.mpr (hl.trans hlp))
  have hsp : s^4 = (p:ℝ) := by
    unfold s
    rw [show 4 = 2*2 by decide, pow_mul, sq_sqrt (by positivity), sq_sqrt (by positivity)]
  have hbs : B < s := by
    by_contra! h
    exact hbp.not_ge (hsp ▸ pow_le_pow_left₀ hs0.le h 4)
  have hs := hb.trans hbs.le
  let m := ⌈K*s^2⌉₊
  have hm : K*s^2 ≤ (m:ℝ) := Nat.le_ceil _
  have hm0 : (0:ℝ) < m := lt_of_lt_of_le (by positivity) hm
  have hm' : (m:ℝ) ≤ (K+1)*s^2 := by
    apply (Nat.ceil_lt_add_one (by positivity : 0 ≤ K*s^2)).le.trans
    linarith only [one_le_pow₀ hs (n := 2)]
  have hu := budget_aux hs hl hc hk0 hm0.le hm' hbs
  have hv := lower_bound hl hk he hs0 hm
  rw [hsp] at hu hv
  refine ⟨m, by exact_mod_cast hm0, ?_, hlp.le, by push_cast; exact hv, hu⟩
  have hx : 1 ≤ 4*(p:ℝ)/L := by rw [le_div_iff₀ hl]; linarith only [hlp,hl]
  have hmp : 2*(m:ℝ) < p := by
    linarith only [hu,hm0,hl,hc,mul_nonneg hm0.le (log_nonneg hx)]
  exact_mod_cast hmp

end DiagP
end

section
namespace DiagP
open Real

theorem node_bounds {k w n p : ℕ} (hw : 0 < w) (hwp : w < p) (hN : 2*k = w*n)
    (S : Fin (2*k) → ℕ) (hS : ∀ i, S i = i.val/w*p+i.val%w) :
    StrictMono S ∧ (∀ i, S i < n*p) ∧ (∀ i j,
      |((S j:ℝ) - p/(w:ℝ)*j.val) - ((S i:ℝ) - p/(w:ℝ)*i.val)| ≤ (p:ℝ) - w) := by

  have hpw : (w:ℝ) ≤ p := by exact_mod_cast hwp.le
  have hw0 : (0:ℝ) < w := by positivity
  have hform (i : Fin (2*k)) :
      S i = i.val + i.val/w * (p-w) := by
    have hh := Nat.mod_add_div i.val w
    have hmul := congrArg (i.val/w * ·) (Nat.sub_add_cancel hwp.le)
    rw [mul_add,mul_comm (i.val/w) w] at hmul
    rw [hS]
    omega
  have hdev (i : Fin (2*k)) :
      (w:ℝ) - p ≤ (S i:ℝ) - p/(w:ℝ)*i.val ∧ (S i:ℝ) - p/(w:ℝ)*i.val ≤ 0 := by
    have hi : ((i.val%w : ℕ):ℝ) ≤ w := by exact_mod_cast (Nat.mod_lt i.val hw).le
    have hs : (S i:ℝ) = ((i.val/w:ℕ):ℝ)*p + ((i.val%w:ℕ):ℝ) := by exact_mod_cast hS i
    have he : ((i.val%w:ℕ):ℝ) + w*((i.val/w:ℕ):ℝ) = i.val := by
      exact_mod_cast Nat.mod_add_div i.val w
    have heq : (S i:ℝ) - p/(w:ℝ)*i.val =
        - ((p:ℝ)-w)*((i.val%w:ℕ):ℝ)/w := by
      rw [hs]
      conv_lhs => rhs; rhs; rw [← he]
      field_simp
      ring
    rw [heq,le_div_iff₀ hw0,div_le_iff₀ hw0]
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hpw)]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hpw) (Nat.cast_nonneg (α:=ℝ) (i.val%w))]
  refine ⟨?_,?_,?_⟩
  · intro i j hij
    rw [hform,hform]
    exact Nat.add_lt_add_of_lt_of_le hij
      (Nat.mul_le_mul_right _ (Nat.div_le_div_right (show i.val ≤ j.val from hij.le)))
  · intro i
    have hi : i.val/w < n := by
      rw [Nat.div_lt_iff_lt_mul hw, mul_comm n, ← hN]
      exact i.isLt
    calc
      S i = i.val/w*p + i.val%w := hS i
      _ < i.val/w*p + p := Nat.add_lt_add_left ((Nat.mod_lt i.val hw).trans hwp) _
      _ = (i.val/w+1)*p := by ring
      _ ≤ n*p := Nat.mul_le_mul_right _ hi
  · intro i j
    rw [abs_le]
    constructor <;> linarith [hdev i,hdev j]

theorem budget {m n p : ℕ} {L c y : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hl : 0 < L) (hlp : L ≤ p) (hc : 1 ≤ c) (hy : 2 ≤ y)
    (hn' : (n:ℝ) ≤ 3 * log y)
    (hnum : 18*(m:ℝ) + 6*m*log (4*(p:ℝ)/L) + 9*L + 2*log c < p) :
    let N := 2*(m*n)
    let B := exp (((N:ℝ)*log (4*(p:ℝ)/L) + 3*(n:ℝ)*L))
    1 ≤ B ∧ 3*(N:ℝ)*B*c < y^p := by
  intro N B
  have hN : (N:ℝ) = 2*(m:ℝ)*n := by dsimp [N]; push_cast; ring
  have hN0 : (0:ℝ) < N := by rw [hN]; positivity
  have hc0 := zero_lt_one.trans_le hc
  have hy0 : 0 < y := by linarith
  have hH : 1 ≤ 2*log y := by
    linarith only [log_two_gt_d9, log_le_log (by norm_num : (0:ℝ)<2) hy]
  have hH0 : 0 < log y := by linarith
  have hq : 0 ≤ log (4*(p:ℝ)/L) := by
    apply log_nonneg
    rw [le_div_iff₀ hl]
    linarith
  have hB : 1 ≤ B := one_le_exp_iff.mpr (by positivity)
  have hB0 := zero_lt_one.trans_le hB
  refine ⟨hB, (log_lt_log_iff (by positivity) (pow_pos hy0 p)).mp ?_⟩
  rw [log_mul (by positivity) hc0.ne',log_mul (by positivity) hB0.ne',log_pow]
  have he : log B = (N:ℝ)*log (4*(p:ℝ)/L) + 3*(n:ℝ)*L := log_exp _
  have h₁ := log_le_sub_one_of_pos (show 0 < 3*(N:ℝ) by positivity)
  rw [he, hN]
  rw [hN] at h₁
  linarith only [h₁, mul_lt_mul_of_pos_right hnum hH0,
    mul_le_mul_of_nonneg_left hn' (show 0 ≤ (m:ℝ) by positivity),
    mul_le_mul_of_nonneg_left hn' (show 0 ≤ m*log (4*(p:ℝ)/L) by positivity),
    mul_le_mul_of_nonneg_left hn' hl.le,
    mul_le_mul_of_nonneg_left hH (log_nonneg hc)]

end DiagP
end

section
namespace Alternant

open Matrix

/-- At each exponent at most p the relative change is bounded by the relative
change at p. The integral coefficient b is at least one. -/
private theorem pill_relative_error {p j : ℕ} {a b c x y z : ℝ}
    (ha : 0 < a) (hb : 1 ≤ b) (hc : 0 < c) (hx : 0 < x) (hy : 0 < y)
    (hz : 1 < z) (hzp : z^p = b/a) (eq : |a*x^p-b*y^p| = c) (hj : j ≤ p) :
    |(x/y/z)^j-1| * (y^p/c) ≤ 1 := by
  let q := x/y/z
  have hz0 : 0 < z := by linarith
  have hb0 : 0 < b := by linarith
  have hq : 0 < q := by dsimp [q]; positivity
  have he : b * (q^p*y^p) = a*x^p := by
    dsimp [q]
    rw [div_pow,div_pow,hzp]
    field_simp
  have h1 : |q^p - 1| * (y^p/c) ≤ 1 := by
    have hg : b * (|q^p - 1| * y^p) = c := by
      calc
        _ = |b * ((q^p - 1) * y^p)| := by
          rw [abs_mul,abs_mul,abs_of_pos hb0,abs_of_pos (pow_pos hy p)]
        _ = c := by rw [sub_mul,one_mul,mul_sub,he,eq]
    rw [← mul_div_assoc, div_le_iff₀ hc, one_mul, ← hg]
    exact le_mul_of_one_le_left (by positivity) hb
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) h1
  change |q^j-1| ≤ _
  rcases le_total q 1 with hq1|hq1
  · have h2 := pow_le_pow_of_le_one hq.le hq1 hj
    have h3 := pow_le_one₀ hq.le hq1 (n := j)
    rw [abs_of_nonpos (by linarith : q^j-1 ≤ 0), abs_of_nonpos (by linarith : q^p-1 ≤ 0)]
    linarith
  · have h2 := pow_le_pow_right₀ hq1 hj
    have h3 := one_le_pow₀ hq1 (n := j)
    rw [abs_of_nonneg (by linarith : 0 ≤ q^j-1), abs_of_nonneg (by linarith : 0 ≤ q^p-1)]
    linarith

private theorem pill_scale {p m n i j : ℕ} {a b x y z : ℝ}
    (ha : 0 < a) (hy : 0 < y) (hz : 1 < z) (hzp : z^p = b/a)
    (hi : i ≤ n) (hj : j ≤ m) :
    a^n * y^m * (z^(i*p+j) * (x/y/z)^j) = a^(n-i)*b^i*x^j*y^(m-j) := by
  have hz0 : 0 < z := by linarith
  have h1 : a^n = a^(n-i)*a^i := by rw [← pow_add, Nat.sub_add_cancel hi]
  have h2 : y^m = y^(m-j)*y^j := by rw [← pow_add, Nat.sub_add_cancel hj]
  rw [h1,h2,pow_add,mul_comm i p,pow_mul,hzp,div_pow,div_pow,div_pow]
  field_simp

private theorem pill_integral {p m n i j u : ℕ} {a b x y : ℕ} {z : ℝ}
    (ha : 0 < a) (hy : 1 < y) (hz : 1 < z) (hzp : z^p = b/(a:ℝ))
    (hi : i ≤ n) (hj : j ≤ m) (w : Bool) :
    let r : ℝ := ((x:ℝ)/y/z)^j-1
    let e : ℝ := (u : ℝ) * if w then z^(i*p+j) else 1
    ∃ d : ℤ, (d:ℝ) = (a:ℝ)^n * (y:ℝ)^m * (e + ((if w then (1:ℝ) else 0)*e)*r) := by
  intro r e
  have ha0 : (0:ℝ) < a := by exact_mod_cast ha
  have hy0 : (0:ℝ) < y := by exact_mod_cast (show 0 < y by omega)
  cases w
  · exact ⟨(a:ℤ)^n * (y:ℤ)^m * (u:ℤ), by simp [e]⟩
  · refine ⟨(a:ℤ)^(n-i)*(b:ℤ)^i*(x:ℤ)^j*(y:ℤ)^(m-j)*(u:ℤ), ?_⟩
    push_cast
    rw [← pill_scale (x := (x : ℝ)) ha0 hy0 hz hzp hi hj]
    simp only [r,e,if_true]
    ring

private theorem pill_det_lower {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) {D : ℝ}
    (hD : 0 < D) (hne : M.det ≠ 0) (hint : ∀ i j, ∃ d : ℤ, (d : ℝ) = D * M i j) :
    1 ≤ D^N * |M.det| := by
  choose d hd using hint
  let Z := Matrix.of d
  have hZ : (Z.map (fun x => (x : ℝ))) = D • M := Matrix.ext fun i j => hd i j
  have hZd : (Z.det : ℝ) = D^N * M.det := by
    rw [Int.cast_det,hZ,det_smul,Fintype.card_fin]
  have hn : (Z.det : ℝ) ≠ 0 := by
    rw [hZd]
    exact mul_ne_zero (pow_pos hD _).ne' hne
  have hi : Z.det ≠ 0 := by exact_mod_cast hn
  have h1 : (1:ℝ) ≤ |(Z.det : ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |Z.det| by have := abs_pos.mpr hi; omega)
  rwa [hZd,abs_mul,abs_of_pos (pow_pos hD N)] at h1

/-- The gap equation perturbs only the residue part of each exponential
weight. The perturbed determinant remains nonzero, and clearing the
denominator in every entry gives a lower bound for the original determinant. -/
theorem pbridge {p m n k a b c x y : ℕ} (S : Fin (2*k) → ℕ)
    (hS : ∀ i, S i = i.val/(2*m)*p+i.val%(2*m)) (hN : 2*k = (2*m)*n)
    (hm : 0 < m) (hp : 2*m < p) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : 1 < x) (hy : 1 < y) (eq : |(a:ℝ)*x^p-(b:ℝ)*y^p| = c)
    {z B : ℝ} (hz : 1 < z) (hzp : z^p = b/(a:ℝ)) (hB : 1 ≤ B)
    (hL : 3*((2*k:ℕ):ℝ)*B*c < (y:ℝ)^p) (hne : (matD S z).det ≠ 0)
    (hoff : ∀ s t, s ≠ t → |((matD S z).updateCol t
       (fun i => if ((index _).symm i).1 then matD S z i s else 0)).det| ≤ B * |(matD S z).det|) :
    1 ≤ ((a:ℝ)^n*(y:ℝ)^(2*m))^(2*k) * (2^(2*k) * |(matD S z).det|) := by
  let M := matD S z
  let E := diagonal (fun i : Fin (2*k) => if ((index k).symm i).1 then (1:ℝ) else 0)
  let δ : Fin (2*k) → ℝ := fun j => ((x:ℝ)/y/z)^(j.val%(2*m))-1
  have hc' : (0:ℝ) < c := by exact_mod_cast hc
  have hE : E * E = E := by
    dsimp only [E]
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    cases ((index k).symm i).1 <;> simp
  have hl : 3 * Fintype.card (Fin (2*k)) * B < (y:ℝ)^p/c := by
    rw [Fintype.card_fin,lt_div_iff₀ hc']
    exact hL
  have hh : ∀ i j, i ≠ j → |(M.updateCol i (fun k => (E*M) k j)).det| ≤ B * |M.det| := by
    intro i j hij
    have he : (fun k => (E*M) k j) = fun t => if ((index k).symm t).1 then M t j else 0 := by
      funext t
      dsimp only [E]
      rw [diagonal_mul]
      cases ((index k).symm t).1 <;> simp
    rw [he]
    exact hoff j i hij.symm
  have hδ : ∀ j, |δ j| * ((y:ℝ)^p/c) ≤ 1 := by
    intro j
    have hb' : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b from hb)
    exact pill_relative_error (by positivity) hb' hc' (by positivity) (by positivity) hz hzp eq
      (le_trans (Nat.mod_lt j.val (by omega : 0 < 2*m)).le hp.le)
  obtain ⟨hn, hu⟩ := PowerGap.projected_perturbation M E δ hne hE hB hl hh hδ
  rw [Fintype.card_fin] at hu
  refine le_trans (pill_det_lower _ (by positivity) hn ?_)
    (mul_le_mul_of_nonneg_left hu (by positivity))
  intro i j
  dsimp only [E, M, δ]
  rw [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hi : j.val / (2*m) < n := by
    rw [Nat.div_lt_iff_lt_mul (by omega), mul_comm n, ← hN]
    exact j.isLt
  have hj : j.val % (2*m) < 2*m := Nat.mod_lt _ (by omega)
  simp only [matD,mat,Matrix.submatrix_apply,Matrix.of_apply,id_eq,hS j]
  exact pill_integral ha hy hz hzp hi.le hj.le _

end Alternant
end

section
namespace DiagP
open Real Alternant

/-- All positive exponents are covered, with no coprimality hypotheses. -/
theorem ordered (a b c : ℕ) (ha : 0 < a) (hab : a < b) (hc : 0 < c) :
    ∃ D : ℕ, ∀ x y p : ℕ, 1 < x → 1 < y →
      |(a:ℝ)*x^p-(b:ℝ)*y^p| = c → p ≤ D := by
  have ha' : 1 ≤ (a:ℝ) := by exact_mod_cast ha
  have hc' : 1 ≤ (c:ℝ) := by exact_mod_cast hc
  have hb : 0 < b := ha.trans hab
  have ha0 : (0:ℝ) < a := by positivity
  have hb' : (1:ℝ) < b/(a:ℝ) := (one_lt_div ha0).mpr (by exact_mod_cast hab)
  let L := log (b/(a:ℝ))
  have hl : 0 < L := log_pos hb'
  obtain ⟨D,hD⟩ := params _ _ _ (log_nonneg ha') hl (log_nonneg hc')
  refine ⟨D,?_⟩
  intro x y p hx hy he
  by_contra! h
  obtain ⟨m,hm,hmp,hlp,hlow,hhigh⟩ := hD p h
  have hp : 0 < p := by omega
  have hy2 : (2:ℝ) ≤ y := by exact_mod_cast hy
  have hy' : (1:ℝ) < y := by linarith
  let z := ((b:ℝ)/a) ^ (1/(p:ℝ))
  have hzp : z^p = b/(a:ℝ) := by
    unfold z
    rw [← rpow_mul_natCast (by positivity), div_mul_cancel₀ _ (by positivity : (p:ℝ) ≠ 0),
      rpow_one]
  have hz : 1 < z := one_lt_rpow hb' (by positivity)
  have heq : log (z^p) = L := by rw [hzp]
  let n := ⌈log y⌉₊
  have hn : 0 < n := Nat.ceil_pos.mpr (log_pos hy')
  have hn' : log y ≤ n := Nat.le_ceil _
  have hn'' : (n:ℝ) ≤ 3 * log y := by
    linarith only [Nat.ceil_lt_add_one (log_pos hy').le, log_le_log (by norm_num) hy2,
      log_two_gt_d9]
  let k := m*n
  let S (i : Fin (2*k)) := i.val/(2*m)*p+i.val%(2*m)
  have hN : 2*k = (2*m)*n := (mul_assoc 2 m n).symm
  obtain ⟨hs,hmx,hd⟩ := node_bounds (by positivity) hmp hN S (fun _ => rfl)
  obtain ⟨hne,hsm⟩ := psmall S hs hN hm hn hmp hd hmx hz ha' hy' hn'
    (by rw [heq]; exact hlow)
  obtain ⟨hB,hL⟩ := budget hm hn hl hlp hc' hy2 hn'' hhigh
  refine (not_le_of_gt hsm) (pbridge S (fun _ => rfl) hN hm hmp ha hb hc hx hy he hz hzp hB hL hne ?_)
  intro s t hst
  have hh := poff S hs hp hmx hz (by rwa [heq]) s t hst
  rw [heq] at hh
  exact hh

end DiagP

theorem OMA.solution : OMA.R_Catalan_pillais_conjecture_R2.H2 := by
  intro a b c ha hb hc _ hab
  rcases lt_or_gt_of_ne hab with h|h
  · obtain ⟨D,hD⟩ := DiagP.ordered a b c ha h hc
    refine ⟨D,?_⟩
    intro x y p hx hy _ _ _ he
    apply hD x y p hx hy
    rw [abs_of_pos (by exact sub_pos.mpr (by exact_mod_cast (show b*y^p < a*x^p by omega)))]
    exact sub_eq_of_eq_add' (by exact_mod_cast he)
  · obtain ⟨D,hD⟩ := DiagP.ordered b a c hb h hc
    refine ⟨D,?_⟩
    intro x y p hx hy _ _ _ he
    apply hD y x p hy hx
    rw [abs_sub_comm, abs_of_pos (by exact sub_pos.mpr (by exact_mod_cast (show b*y^p < a*x^p by omega)))]
    exact sub_eq_of_eq_add' (by exact_mod_cast he)
end
