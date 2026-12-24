import OMAStatements.S_mo_270984
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Order.Zorn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

namespace MO270984Proof

open OMA.S_mo_270984 MeasureTheory
open scoped Manifold ContDiff

universe u

abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)
abbrev E4 : Type := E2 × E2

/-! ### Section 1: Fiber linear algebra on `ℝ²` and `ℝ² ⊕ ℝ²` and `M² < N⁴` grid avoidance -/

def mkE2 (a b : ℝ) : E2 := WithLp.toLp 2 ![a, b]

lemma mkE2_zero (a b : ℝ) : (mkE2 a b).ofLp 0 = a := rfl
lemma mkE2_one (a b : ℝ) : (mkE2 a b).ofLp 1 = b := rfl

lemma contDiff_ofLp (i : Fin 2) : ContDiff ℝ ∞ (fun y : E2 => y.ofLp i) :=
  (EuclideanSpace.proj i : E2 →L[ℝ] ℝ).contDiff

lemma contDiffOn_mkE2 {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {f g : α → ℝ} {s : Set α} (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) :
    ContDiffOn ℝ ∞ (fun y => mkE2 (f y) (g y)) s := by
  have h : ContDiffOn ℝ ∞
      (fun y => f y • (EuclideanSpace.single 0 (1 : ℝ) : E2) +
        g y • (EuclideanSpace.single 1 (1 : ℝ) : E2)) s :=
    (hf.smul contDiffOn_const).add (hg.smul contDiffOn_const)
  refine h.congr fun y _ => ?_
  ext i; fin_cases i <;> simp [mkE2]

lemma contDiffOn_sqrt_pos {f : E2 → ℝ} {s : Set E2}
    (hf : ContDiffOn ℝ ∞ f s) (hpos : ∀ y ∈ s, f y ≠ 0) :
    ContDiffOn ℝ ∞ (fun y => Real.sqrt (f y)) s := fun y hy =>
  ((Real.contDiffAt_sqrt (hpos y hy)).of_le le_top).comp_contDiffWithinAt y (hf y hy)

lemma e2_decomp (v : E2) :
    v = v.ofLp 0 • EuclideanSpace.single 0 1 + v.ofLp 1 • EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp

lemma inner_e2 (u v : E2) :
    @inner ℝ E2 _ u v = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

lemma stdProdInner_eq (u v : E4) :
    stdProdInner u v =
      u.1.ofLp 0 * v.1.ofLp 0 + u.1.ofLp 1 * v.1.ofLp 1 +
        (u.2.ofLp 0 * v.2.ofLp 0 + u.2.ofLp 1 * v.2.ofLp 1) := by
  simp only [stdProdInner, inner_e2]

lemma stdProdInner_symm (u v : E4) : stdProdInner u v = stdProdInner v u := by
  simp only [stdProdInner_eq]; ring

lemma stdProdInner_self_nonneg (u : E4) : 0 ≤ stdProdInner u u := by
  rw [stdProdInner_eq]
  nlinarith [sq_nonneg (u.1.ofLp 0), sq_nonneg (u.1.ofLp 1),
    sq_nonneg (u.2.ofLp 0), sq_nonneg (u.2.ofLp 1)]

lemma stdProdInner_self_eq_zero {u : E4} (h : stdProdInner u u = 0) : u = 0 := by
  rw [stdProdInner_eq] at h
  have h0 : u.1.ofLp 0 = 0 := by
    nlinarith [sq_nonneg (u.1.ofLp 0), sq_nonneg (u.1.ofLp 1),
      sq_nonneg (u.2.ofLp 0), sq_nonneg (u.2.ofLp 1)]
  have h1 : u.1.ofLp 1 = 0 := by
    nlinarith [sq_nonneg (u.1.ofLp 0), sq_nonneg (u.1.ofLp 1),
      sq_nonneg (u.2.ofLp 0), sq_nonneg (u.2.ofLp 1)]
  have h2 : u.2.ofLp 0 = 0 := by
    nlinarith [sq_nonneg (u.1.ofLp 0), sq_nonneg (u.1.ofLp 1),
      sq_nonneg (u.2.ofLp 0), sq_nonneg (u.2.ofLp 1)]
  have h3 : u.2.ofLp 1 = 0 := by
    nlinarith [sq_nonneg (u.1.ofLp 0), sq_nonneg (u.1.ofLp 1),
      sq_nonneg (u.2.ofLp 0), sq_nonneg (u.2.ofLp 1)]
  refine Prod.ext ?_ ?_
  · ext i; fin_cases i; exact h0; exact h1
  · ext i; fin_cases i; exact h2; exact h3

lemma stdProdInner_cauchy_schwarz (u v : E4) :
    (stdProdInner u v) ^ 2 ≤ stdProdInner u u * stdProdInner v v := by
  simp only [stdProdInner_eq]
  nlinarith [sq_nonneg (u.1.ofLp 0 * v.1.ofLp 1 - u.1.ofLp 1 * v.1.ofLp 0),
    sq_nonneg (u.1.ofLp 0 * v.2.ofLp 0 - u.2.ofLp 0 * v.1.ofLp 0),
    sq_nonneg (u.1.ofLp 0 * v.2.ofLp 1 - u.2.ofLp 1 * v.1.ofLp 0),
    sq_nonneg (u.1.ofLp 1 * v.2.ofLp 0 - u.2.ofLp 0 * v.1.ofLp 1),
    sq_nonneg (u.1.ofLp 1 * v.2.ofLp 1 - u.2.ofLp 1 * v.1.ofLp 1),
    sq_nonneg (u.2.ofLp 0 * v.2.ofLp 1 - u.2.ofLp 1 * v.2.ofLp 0)]

/-- The standard orthogonal complex structure `J₀(u₁, u₂) = (-u₂, u₁)` on `ℝ² ⊕ ℝ²`. -/
def stdJ : E4 →ₗ[ℝ] E4 where
  toFun u := (-u.2, u.1)
  map_add' u v := by ext i <;> simp [add_comm]
  map_smul' r u := by ext i <;> simp

lemma stdJ_sq (u : E4) : stdJ (stdJ u) = -u := by
  change (-u.1, -u.2) = -u; rfl

lemma stdProdInner_stdJ (u v : E4) : stdProdInner (stdJ u) (stdJ v) = stdProdInner u v := by
  simp only [stdJ, stdProdInner_eq, LinearMap.coe_mk, AddHom.coe_mk, PiLp.neg_apply]; ring

lemma stdSymplectic_eq_stdJ (u v : E4) : stdSymplectic u v = stdProdInner (stdJ u) v := by
  simp only [stdSymplectic, stdJ, stdProdInner_eq, inner_e2, LinearMap.coe_mk, AddHom.coe_mk,
    PiLp.neg_apply]; ring

lemma stdSymplectic_skew (u v : E4) : stdSymplectic u v = -stdSymplectic v u := by
  simp only [stdSymplectic, inner_e2]; ring

lemma stdSymplectic_self (u : E4) : stdSymplectic u u = 0 := by
  simp only [stdSymplectic, inner_e2]; ring

lemma stdSymplectic_diagOrth {L : E4 →ₗ[ℝ] E4} (hL : InDiagOrthGroup L) (u v : E4) :
    stdSymplectic (L u) (L v) = stdSymplectic u v := by
  obtain ⟨A, hA, hLu⟩ := hL
  unfold stdSymplectic; rw [hLu u, hLu v]; dsimp only; rw [hA u.1 v.2, hA u.2 v.1]

lemma stdJ_comm_diagOrth {L : E4 →ₗ[ℝ] E4} (hL : InDiagOrthGroup L) (u : E4) :
    L (stdJ u) = stdJ (L u) := by
  obtain ⟨A, _, hLu⟩ := hL
  simp only [stdJ, LinearMap.coe_mk, AddHom.coe_mk, hLu, map_neg]

lemma stdSymplectic_abs_le (u v : E4) (hu : stdProdInner u u = 1) (hv : stdProdInner v v = 1) :
    |stdSymplectic u v| ≤ 1 := by
  rw [stdSymplectic_eq_stdJ]
  have hcs := stdProdInner_cauchy_schwarz (stdJ u) v
  rw [stdProdInner_stdJ, hu, hv, one_mul] at hcs
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

def packE4 (c : Fin 4 → ℝ) : E4 := (mkE2 (c 0) (c 1), mkE2 (c 2) (c 3))

def unpackE4 (u : E4) : Fin 4 → ℝ
  | 0 => u.1.ofLp 0
  | 1 => u.1.ofLp 1
  | 2 => u.2.ofLp 0
  | 3 => u.2.ofLp 1

lemma packE4_unpackE4 (u : E4) : packE4 (unpackE4 u) = u := by
  refine Prod.ext ?_ ?_ <;> (ext i; fin_cases i <;> rfl)

lemma unpackE4_add (u v : E4) (a : Fin 4) :
    unpackE4 (u + v) a = unpackE4 u a + unpackE4 v a := by
  fin_cases a <;> rfl

lemma abs_unpackE4_le_norm (u : E4) (a : Fin 4) : |unpackE4 u a| ≤ ‖u‖ := by
  fin_cases a
  · exact (PiLp.norm_apply_le u.1 0).trans (norm_fst_le u)
  · exact (PiLp.norm_apply_le u.1 1).trans (norm_fst_le u)
  · exact (PiLp.norm_apply_le u.2 0).trans (norm_snd_le u)
  · exact (PiLp.norm_apply_le u.2 1).trans (norm_snd_le u)

/-- Elementary `M² < N⁴` grid-pigeonhole avoidance (codimension `4 - 2 = 2 > 0`): any Lipschitz
map `h : closedBall y₀ r → ℝ² ⊕ ℝ²` on a closed disk in `ℝ²` misses `-c` for some arbitrarily
small shift `c ∈ ℝ² ⊕ ℝ²` with `stdProdInner c c ≤ ε²`. -/
lemma exists_small_shift_avoiding_disk (y₀ : E2) {r : ℝ} (hr : 0 < r)
    (h : E2 → E4) {C : ℝ} (_hC : 0 ≤ C)
    (hlip : ∀ y₁ ∈ Metric.closedBall y₀ r, ∀ y₂ ∈ Metric.closedBall y₀ r,
      ‖h y₁ - h y₂‖ ≤ C * ‖y₁ - y₂‖)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : E4, stdProdInner c c ≤ ε ^ 2 ∧
      ∀ y ∈ Metric.closedBall y₀ r, h y + c ≠ 0 := by
  let L : ℝ := max C 1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hCL : C ≤ L := le_max_left C 1
  let K : ℕ := Nat.ceil (16 * L * r / ε) + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  have hK_gt : 16 * L * r / ε < (K : ℝ) := by
    have hle : 16 * L * r / ε ≤ (Nat.ceil (16 * L * r / ε) : ℝ) := Nat.le_ceil _
    push_cast [K]; linarith
  let N : ℕ := K + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_r : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let M : ℕ := K * N
  have hM_pos : 0 < M := Nat.mul_pos hK_pos hN_pos
  have hM_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hcard : M ^ 2 < N ^ 4 := by
    have hKN : K < N := Nat.lt_succ_self K
    have hK2 : K * K < N * N := Nat.mul_lt_mul_of_lt_of_lt hKN hKN
    calc M ^ 2 = (K * K) * (N * N) := by dsimp [M]; ring
      _ < (N * N) * (N * N) := Nat.mul_lt_mul_of_pos_right hK2 (Nat.mul_pos hN_pos hN_pos)
      _ = N ^ 4 := by ring
  let grid : (Fin 4 → Fin N) → E4 := fun κ =>
    packE4 fun a => ((κ a : ℕ) : ℝ) / (N : ℝ) * (ε / 2)
  have hgrid_norm : ∀ κ : Fin 4 → Fin N, stdProdInner (grid κ) (grid κ) ≤ ε ^ 2 := fun κ => by
    have hbd : ∀ a : Fin 4, 0 ≤ ((κ a : ℕ) : ℝ) / (N : ℝ) * (ε / 2) ∧
        ((κ a : ℕ) : ℝ) / (N : ℝ) * (ε / 2) ≤ ε / 2 := fun a => by
      have hlt : ((κ a : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_of_lt (κ a).2)
      have hdiv : ((κ a : ℕ) : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_r).mpr hlt
      exact ⟨by positivity, by nlinarith⟩
    have hsq : ∀ a : Fin 4, (((κ a : ℕ) : ℝ) / (N : ℝ) * (ε / 2)) ^ 2 ≤ (ε / 2) ^ 2 :=
      fun a => by nlinarith [(hbd a).1, (hbd a).2]
    simp only [grid, packE4, stdProdInner_eq, mkE2_zero, mkE2_one]
    nlinarith [hsq 0, hsq 1, hsq 2, hsq 3]
  by_contra hall
  have hex : ∀ κ : Fin 4 → Fin N, ∃ y ∈ Metric.closedBall y₀ r, h y + grid κ = 0 := fun κ => by
    by_contra hκ
    exact hall ⟨grid κ, hgrid_norm κ, fun y hy he => hκ ⟨y, hy, he⟩⟩
  choose ypt hy_mem hy_eq using hex
  let binCoord : ℝ → ℝ → Fin M := fun t t₀ =>
    ⟨min (Nat.floor ((t - (t₀ - r)) / (2 * r) * (M : ℝ))) (M - 1),
      lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hM_pos zero_lt_one)⟩
  have hbin_close : ∀ (t₁ t₂ t₀ : ℝ), |t₁ - t₀| ≤ r → |t₂ - t₀| ≤ r →
      binCoord t₁ t₀ = binCoord t₂ t₀ → |t₁ - t₂| ≤ 2 * r / (M : ℝ) := by
    intro t₁ t₂ t₀ ht₁ ht₂ hbeq
    have hval : ∀ t : ℝ, |t - t₀| ≤ r →
        let k : ℕ := (binCoord t t₀).1
        (k : ℝ) ≤ (t - (t₀ - r)) / (2 * r) * (M : ℝ) ∧
        (t - (t₀ - r)) / (2 * r) * (M : ℝ) ≤ (k : ℝ) + 1 := by
      intro t ht
      have htl : t₀ - r ≤ t := by linarith [(abs_le.mp ht).1]
      have htu : t ≤ t₀ + r := by linarith [(abs_le.mp ht).2]
      set u : ℝ := (t - (t₀ - r)) / (2 * r) * (M : ℝ)
      have hu0 : 0 ≤ u := by
        have hsub : 0 ≤ t - (t₀ - r) := by linarith
        positivity
      have huM : u ≤ (M : ℝ) := by
        have hdiv : (t - (t₀ - r)) / (2 * r) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        nlinarith
      set fl : ℕ := Nat.floor u
      rcases le_or_gt fl (M - 1) with hle | hgt
      · have hmin : min fl (M - 1) = fl := Nat.min_eq_left hle
        change ((min fl (M - 1) : ℕ) : ℝ) ≤ u ∧ u ≤ ((min fl (M - 1) : ℕ) : ℝ) + 1
        rw [hmin]
        exact ⟨Nat.floor_le hu0, (Nat.lt_floor_add_one u).le⟩
      · have hmin : min fl (M - 1) = M - 1 := Nat.min_eq_right hgt.le
        have hfl_ge : M ≤ fl := by omega
        have hM_le_u : (M : ℝ) ≤ u :=
          (Nat.cast_le.mpr hfl_ge).trans (Nat.floor_le hu0)
        have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
          rw [Nat.cast_sub hM_pos, Nat.cast_one]
        change ((min fl (M - 1) : ℕ) : ℝ) ≤ u ∧ u ≤ ((min fl (M - 1) : ℕ) : ℝ) + 1
        rw [hmin, hcast]
        exact ⟨by linarith, by linarith⟩
    obtain ⟨hl1, hu1⟩ := hval t₁ ht₁
    obtain ⟨hl2, hu2⟩ := hval t₂ ht₂
    rw [hbeq] at hl1 hu1
    have hdiff : |(t₁ - (t₀ - r)) / (2 * r) * (M : ℝ) -
        (t₂ - (t₀ - r)) / (2 * r) * (M : ℝ)| ≤ 1 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hrew : (t₁ - (t₀ - r)) / (2 * r) * (M : ℝ) -
        (t₂ - (t₀ - r)) / (2 * r) * (M : ℝ) = (t₁ - t₂) * ((M : ℝ) / (2 * r)) := by
      field_simp [hr.ne']; ring
    rw [hrew, abs_mul, abs_of_pos (div_pos hM_r (by positivity))] at hdiff
    have h2r : (0 : ℝ) < 2 * r := by positivity
    rw [le_div_iff₀ hM_r]
    have := mul_le_mul_of_nonneg_right hdiff h2r.le
    have hsimp : (M : ℝ) / (2 * r) * (2 * r) = (M : ℝ) := div_mul_cancel₀ _ h2r.ne'
    linarith [show |t₁ - t₂| * ((M : ℝ) / (2 * r)) * (2 * r) = |t₁ - t₂| * (M : ℝ) by
      rw [mul_assoc, hsimp]]
  let cell : (Fin 4 → Fin N) → Fin M × Fin M := fun κ =>
    (binCoord ((ypt κ).ofLp 0) (y₀.ofLp 0), binCoord ((ypt κ).ofLp 1) (y₀.ofLp 1))
  have hcard_ft : Fintype.card (Fin M × Fin M) < Fintype.card (Fin 4 → Fin N) := by
    simpa [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, sq] using hcard
  obtain ⟨κ₁, κ₂, hne, hceq⟩ := Fintype.exists_ne_map_eq_of_card_lt cell hcard_ft
  have hex_a : ∃ a : Fin 4, κ₁ a ≠ κ₂ a := by
    by_contra ha; exact hne (funext fun a => not_not.mp fun h => ha ⟨a, h⟩)
  obtain ⟨a, ha⟩ := hex_a
  have hsep : ε / (2 * (N : ℝ)) ≤ |unpackE4 (grid κ₁) a - unpackE4 (grid κ₂) a| := by
    have hgap : (1 : ℝ) ≤ |((κ₁ a : ℕ) : ℝ) - ((κ₂ a : ℕ) : ℝ)| := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne ha) with hlt | hgt
      · have h1 : ((κ₁ a : ℕ) : ℝ) + 1 ≤ ((κ₂ a : ℕ) : ℝ) := by exact_mod_cast hlt
        rw [abs_of_nonpos (by linarith)]; linarith
      · have h1 : ((κ₂ a : ℕ) : ℝ) + 1 ≤ ((κ₁ a : ℕ) : ℝ) := by exact_mod_cast hgt
        rw [abs_of_nonneg (by linarith)]; linarith
    have hunp : ∀ κ : Fin 4 → Fin N,
        unpackE4 (grid κ) a = ((κ a : ℕ) : ℝ) / (N : ℝ) * (ε / 2) := fun κ => by
      fin_cases a <;> rfl
    rw [hunp κ₁, hunp κ₂,
      show ((κ₁ a : ℕ) : ℝ) / (N : ℝ) * (ε / 2) - ((κ₂ a : ℕ) : ℝ) / (N : ℝ) * (ε / 2) =
        (((κ₁ a : ℕ) : ℝ) - ((κ₂ a : ℕ) : ℝ)) * (ε / (2 * (N : ℝ))) by
        field_simp [hN_r.ne'],
      abs_mul, abs_of_pos (div_pos hε (by positivity))]
    exact le_mul_of_one_le_left (by positivity) hgap
  have hcoord_le : ∀ y ∈ Metric.closedBall y₀ r, ∀ i : Fin 2,
      |y.ofLp i - y₀.ofLp i| ≤ r := fun y hy i =>
    (PiLp.norm_apply_le (y - y₀) i).trans (Metric.mem_closedBall.mp hy)
  have hd0 : |(ypt κ₁).ofLp 0 - (ypt κ₂).ofLp 0| ≤ 2 * r / (M : ℝ) :=
    hbin_close _ _ _ (hcoord_le _ (hy_mem κ₁) 0) (hcoord_le _ (hy_mem κ₂) 0)
      (congrArg Prod.fst hceq)
  have hd1 : |(ypt κ₁).ofLp 1 - (ypt κ₂).ofLp 1| ≤ 2 * r / (M : ℝ) :=
    hbin_close _ _ _ (hcoord_le _ (hy_mem κ₁) 1) (hcoord_le _ (hy_mem κ₂) 1)
      (congrArg Prod.snd hceq)
  have hdist : ‖ypt κ₁ - ypt κ₂‖ ≤ 4 * r / (M : ℝ) := by
    rw [e2_decomp (ypt κ₁ - ypt κ₂)]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul, Real.norm_eq_abs, PiLp.sub_apply, PiLp.norm_single,
      norm_one, mul_one]
    have h4 : 2 * r / (M : ℝ) + 2 * r / (M : ℝ) = 4 * r / (M : ℝ) := by ring
    linarith
  have hgrid_eq : unpackE4 (grid κ₁) a - unpackE4 (grid κ₂) a =
      unpackE4 (h (ypt κ₂) - h (ypt κ₁)) a := by
    have h1 : unpackE4 (h (ypt κ₁)) a + unpackE4 (grid κ₁) a = 0 := by
      rw [← unpackE4_add, hy_eq κ₁]; fin_cases a <;> rfl
    have h2 : unpackE4 (h (ypt κ₂)) a + unpackE4 (grid κ₂) a = 0 := by
      rw [← unpackE4_add, hy_eq κ₂]; fin_cases a <;> rfl
    have h3 : unpackE4 (h (ypt κ₂) - h (ypt κ₁)) a =
        unpackE4 (h (ypt κ₂)) a - unpackE4 (h (ypt κ₁)) a := by fin_cases a <;> rfl
    linarith
  have hup : |unpackE4 (grid κ₁) a - unpackE4 (grid κ₂) a| ≤ 4 * L * r / (M : ℝ) := by
    rw [hgrid_eq]
    calc |unpackE4 (h (ypt κ₂) - h (ypt κ₁)) a|
        ≤ ‖h (ypt κ₂) - h (ypt κ₁)‖ := abs_unpackE4_le_norm _ a
      _ ≤ C * ‖ypt κ₂ - ypt κ₁‖ := hlip _ (hy_mem κ₂) _ (hy_mem κ₁)
      _ = C * ‖ypt κ₁ - ypt κ₂‖ := by rw [norm_sub_rev]
      _ ≤ L * (4 * r / (M : ℝ)) :=
          mul_le_mul hCL hdist (norm_nonneg _) hL_pos.le
      _ = 4 * L * r / (M : ℝ) := by ring
  have hlt_up : 4 * L * r / (M : ℝ) < ε / (2 * (N : ℝ)) := by
    have hMcast : (M : ℝ) = (K : ℝ) * (N : ℝ) := by push_cast [M]; rfl
    rw [hMcast, div_lt_div_iff₀ (mul_pos (Nat.cast_pos.mpr hK_pos) hN_r) (by positivity)]
    have hKε : 16 * L * r < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hK_gt
    nlinarith
  linarith [hsep, hup, hlt_up]

/-! ### Section 2: Chart calculus, complex structures `j_g` and `J_𝒜`, and canonical atlas -/

section Surface

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace E2 M] [IsManifold (𝓡 2) ∞ M]

/-- Coordinate tangent vector `∂_i|_y = d(e⁻¹)_y(e_i) ∈ T_{e⁻¹(y)} M`. -/
def cVec (e : OpenPartialHomeomorph M E2) (y : E2) (i : Fin 2) :
    TangentSpace (𝓡 2) (e.symm y) :=
  mfderiv (𝓡 2) (𝓡 2) e.symm y (EuclideanSpace.single i 1)

/-- Transition smooth map on `(e₁.symm ≫ₕ e₂).source`. -/
lemma contDiffOn_trans {e₁ e₂ : OpenPartialHomeomorph M E2}
    (he₁ : e₁ ∈ atlas E2 M) (he₂ : e₂ ∈ atlas E2 M) :
    ContDiffOn ℝ ∞ (e₂ ∘ e₁.symm) (e₁.symm ≫ₕ e₂).source := by
  have hmem : e₁.symm ≫ₕ e₂ ∈ contDiffGroupoid ∞ (𝓡 2) :=
    HasGroupoid.compatible he₁ he₂
  rcases hmem with ⟨h1, _⟩
  intro y hy
  have hrange : Set.range (𝓡 2) = Set.univ := by simp
  have h := h1 y ⟨hy, by rw [hrange]; trivial⟩
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, Set.preimage_id_eq, id_eq, Set.range_id, hrange, Set.inter_univ,
    OpenPartialHomeomorph.coe_trans] using h

omit [ChartedSpace E2 M] [IsManifold (𝓡 2) ∞ M] in
lemma isOpen_trans_source (e₁ e₂ : OpenPartialHomeomorph M E2) :
    IsOpen (e₁.symm ≫ₕ e₂).source :=
  (e₁.symm ≫ₕ e₂).open_source

omit [ChartedSpace E2 M] [IsManifold (𝓡 2) ∞ M] in
lemma trans_source_eq (e₁ e₂ : OpenPartialHomeomorph M E2) :
    (e₁.symm ≫ₕ e₂).source = e₁.target ∩ e₁.symm ⁻¹' e₂.source := rfl

lemma mfderiv_trans_comp {e₁ e₂ : OpenPartialHomeomorph M E2}
    (he₁ : e₁ ∈ atlas E2 M) (he₂ : e₂ ∈ atlas E2 M)
    {y : E2} (hy : y ∈ (e₁.symm ≫ₕ e₂).source) :
    (mfderiv (𝓡 2) (𝓡 2) e₂ (e₁.symm y)).comp (mfderiv (𝓡 2) (𝓡 2) e₁.symm y) =
      fderiv ℝ (e₂ ∘ e₁.symm) y := by
  have hmd1 : MDifferentiableAt (𝓡 2) (𝓡 2) e₁.symm y :=
    mdifferentiableAt_atlas_symm (I := 𝓡 2) he₁ hy.1
  have hmd2 : MDifferentiableAt (𝓡 2) (𝓡 2) e₂ (e₁.symm y) :=
    mdifferentiableAt_atlas (I := 𝓡 2) he₂ hy.2
  rw [← mfderiv_comp y hmd2 hmd1, mfderiv_eq_fderiv]

lemma mfderiv_chart_comp_symm {e : OpenPartialHomeomorph M E2} (he : e ∈ atlas E2 M)
    {y : E2} (hy : y ∈ e.target) (u : E2) :
    mfderiv (𝓡 2) (𝓡 2) e (e.symm y) (mfderiv (𝓡 2) (𝓡 2) e.symm y u) = u := by
  have hmem : y ∈ (e.symm ≫ₕ e).source := ⟨hy, e.map_target hy⟩
  have hc := congrArg (fun L => L u) (mfderiv_trans_comp he he hmem)
  have hev : (e ∘ e.symm) =ᶠ[nhds y] id :=
    Filter.eventually_of_mem (e.open_target.mem_nhds hy) fun z hz => e.right_inv hz
  change mfderiv (𝓡 2) (𝓡 2) e (e.symm y) (mfderiv (𝓡 2) (𝓡 2) e.symm y u) =
    fderiv ℝ (e ∘ e.symm) y u at hc
  rw [hev.fderiv_eq] at hc
  exact hc.trans (by rw [fderiv_id]; rfl)

lemma mfderiv_symm_comp_chart {e : OpenPartialHomeomorph M E2} (he : e ∈ atlas E2 M)
    {x : M} (hx : x ∈ e.source) (v : TangentSpace (𝓡 2) x) :
    mfderiv (𝓡 2) (𝓡 2) e.symm (e x) (mfderiv (𝓡 2) (𝓡 2) e x v) = v := by
  have hmd1 : MDifferentiableAt (𝓡 2) (𝓡 2) e x := mdifferentiableAt_atlas (I := 𝓡 2) he hx
  have hmd2 : MDifferentiableAt (𝓡 2) (𝓡 2) e.symm (e x) :=
    mdifferentiableAt_atlas_symm (I := 𝓡 2) he (e.map_source hx)
  have hc := congrArg (fun L => L v) (mfderiv_comp x hmd2 hmd1).symm
  have hev : (e.symm ∘ e) =ᶠ[nhds x] id :=
    Filter.eventually_of_mem (e.open_source.mem_nhds hx) fun z hz => e.left_inv hz
  rw [ContinuousLinearMap.comp_apply, hev.mfderiv_eq, mfderiv_id] at hc
  exact hc

lemma mfderiv_symm_comp_chart' {e : OpenPartialHomeomorph M E2} (he : e ∈ atlas E2 M)
    {y : E2} (hy : y ∈ e.target) (v : TangentSpace (𝓡 2) (e.symm y)) :
    v = ((mfderiv (𝓡 2) (𝓡 2) e (e.symm y) v).ofLp 0) • cVec e y 0 +
        ((mfderiv (𝓡 2) (𝓡 2) e (e.symm y) v).ofLp 1) • cVec e y 1 := by
  let cv : E2 := mfderiv (𝓡 2) (𝓡 2) e (e.symm y) v
  have h1 : mfderiv (𝓡 2) (𝓡 2) e.symm y cv = v := by
    have h0 := mfderiv_symm_comp_chart he (e.map_target hy) v
    have heq : (mfderiv (𝓡 2) (𝓡 2) e.symm (e (e.symm y)) cv : E2) =
        (mfderiv (𝓡 2) (𝓡 2) e.symm y cv : E2) :=
      congrArg (fun z => (mfderiv (𝓡 2) (𝓡 2) e.symm z cv : E2)) (e.right_inv hy)
    exact heq.symm.trans h0
  have hd : cv = cv.ofLp 0 • EuclideanSpace.single 0 1 + cv.ofLp 1 • EuclideanSpace.single 1 1 :=
    e2_decomp cv
  calc v = mfderiv (𝓡 2) (𝓡 2) e.symm y cv := h1.symm
    _ = cv.ofLp 0 • cVec e y 0 + cv.ofLp 1 • cVec e y 1 := by
        let L : E2 →L[ℝ] TangentSpace (𝓡 2) (e.symm y) := mfderiv (𝓡 2) (𝓡 2) e.symm y
        exact (congrArg L hd).trans (by rw [L.map_add, L.map_smul, L.map_smul]; rfl)

lemma cVec_transition {e₁ e₂ : OpenPartialHomeomorph M E2}
    (he₁ : e₁ ∈ atlas E2 M) (he₂ : e₂ ∈ atlas E2 M)
    {y : E2} (hy : y ∈ (e₁.symm ≫ₕ e₂).source) (i : Fin 2) :
    let J := fderiv ℝ (e₂ ∘ e₁.symm) y
    mfderiv (𝓡 2) (𝓡 2) e₂ (e₁.symm y) (cVec e₁ y i) = J (EuclideanSpace.single i 1) := by
  exact congrArg (fun L => L (EuclideanSpace.single i 1)) (mfderiv_trans_comp he₁ he₂ hy)

/-- Local metric coefficients `g_{ij}(y)` and determinant `Δ(y) = g_{00} g_{11} - g_{01}²`. -/
def gMat (g : SmoothRiemannianMetric M) (e : OpenPartialHomeomorph M E2) (y : E2) (i j : Fin 2) :
    ℝ :=
  g.inner (e.symm y) (cVec e y i) (cVec e y j)

def gDet (g : SmoothRiemannianMetric M) (e : OpenPartialHomeomorph M E2) (y : E2) : ℝ :=
  gMat g e y 0 0 * gMat g e y 1 1 - gMat g e y 0 1 ^ 2

omit [IsManifold (𝓡 2) ∞ M] in
lemma gMat_symm (g : SmoothRiemannianMetric M) (e : OpenPartialHomeomorph M E2) (y : E2)
    (i j : Fin 2) : gMat g e y i j = gMat g e y j i :=
  g.symm _ _ _

omit [IsManifold (𝓡 2) ∞ M] in
lemma gMat_smooth (g : SmoothRiemannianMetric M) {e : OpenPartialHomeomorph M E2}
    (he : e ∈ atlas E2 M) (i j : Fin 2) : ContDiffOn ℝ ∞ (fun y => gMat g e y i j) e.target :=
  g.smooth_in_chart e he i j

omit [IsManifold (𝓡 2) ∞ M] in
lemma gDet_smooth (g : SmoothRiemannianMetric M) {e : OpenPartialHomeomorph M E2}
    (he : e ∈ atlas E2 M) : ContDiffOn ℝ ∞ (gDet g e) e.target :=
  ((gMat_smooth g he 0 0).mul (gMat_smooth g he 1 1)).sub ((gMat_smooth g he 0 1).pow 2)

lemma g_inner_in_chart (g : SmoothRiemannianMetric M) {e : OpenPartialHomeomorph M E2}
    (he : e ∈ atlas E2 M) {y : E2} (hy : y ∈ e.target)
    (u v : TangentSpace (𝓡 2) (e.symm y)) :
    let cu := mfderiv (𝓡 2) (𝓡 2) e (e.symm y) u
    let cv := mfderiv (𝓡 2) (𝓡 2) e (e.symm y) v
    g.inner (e.symm y) u v =
      cu.ofLp 0 * cv.ofLp 0 * gMat g e y 0 0 +
        (cu.ofLp 0 * cv.ofLp 1 + cu.ofLp 1 * cv.ofLp 0) * gMat g e y 0 1 +
        cu.ofLp 1 * cv.ofLp 1 * gMat g e y 1 1 := by
  intro cu cv
  conv_lhs => rw [mfderiv_symm_comp_chart' he hy u, mfderiv_symm_comp_chart' he hy v]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  unfold gMat; rw [g.symm _ (cVec e y 1) (cVec e y 0)]; ring

omit [IsManifold (𝓡 2) ∞ M] in
lemma inner_congr_pt (g : SmoothRiemannianMetric M) {x₁ x₂ : M} (h : x₁ = x₂) (u v : E2) :
    (g.inner x₁ : E2 →ₗ[ℝ] E2 →ₗ[ℝ] ℝ) u v = (g.inner x₂ : E2 →ₗ[ℝ] E2 →ₗ[ℝ] ℝ) u v := by
  subst h; rfl

omit [IsManifold (𝓡 2) ∞ M] in
lemma mfderiv_congr_pt (e : OpenPartialHomeomorph M E2) {x₁ x₂ : M} (h : x₁ = x₂) (u : E2) :
    (mfderiv (𝓡 2) (𝓡 2) e x₁ u : E2) = (mfderiv (𝓡 2) (𝓡 2) e x₂ u : E2) := by
  subst h; rfl

lemma g_inner_at_source (g : SmoothRiemannianMetric M) {e : OpenPartialHomeomorph M E2}
    (he : e ∈ atlas E2 M) {x : M} (hx : x ∈ e.source) (u v : TangentSpace (𝓡 2) x) :
    let cu : E2 := mfderiv (𝓡 2) (𝓡 2) e x u
    let cv : E2 := mfderiv (𝓡 2) (𝓡 2) e x v
    g.inner x u v =
      cu.ofLp 0 * cv.ofLp 0 * gMat g e (e x) 0 0 +
        (cu.ofLp 0 * cv.ofLp 1 + cu.ofLp 1 * cv.ofLp 0) * gMat g e (e x) 0 1 +
        cu.ofLp 1 * cv.ofLp 1 * gMat g e (e x) 1 1 := by
  have hsym : e.symm (e x) = x := e.left_inv hx
  have hg := g_inner_in_chart g he (e.map_source hx) (u : E2) (v : E2)
  have h1 := inner_congr_pt g hsym (u : E2) (v : E2)
  have h2 := mfderiv_congr_pt e hsym (u : E2)
  have h3 := mfderiv_congr_pt e hsym (v : E2)
  exact h1.symm.trans (hg.trans (by rw [h2, h3]))

lemma gMat_pos_quad (g : SmoothRiemannianMetric M) {e : OpenPartialHomeomorph M E2}
    (he : e ∈ atlas E2 M) {y : E2} (hy : y ∈ e.target) {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    0 < a ^ 2 * gMat g e y 0 0 + 2 * a * b * gMat g e y 0 1 + b ^ 2 * gMat g e y 1 1 := by
  let v : TangentSpace (𝓡 2) (e.symm y) := mfderiv (𝓡 2) (𝓡 2) e.symm y (mkE2 a b)
  have hcv : mfderiv (𝓡 2) (𝓡 2) e (e.symm y) v = mkE2 a b :=
    mfderiv_chart_comp_symm he hy (mkE2 a b)
  have hv : v ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hcv
    rcases hab with ha | hb
    · exact ha (congrArg (fun u : E2 => u.ofLp 0) hcv.symm)
    · exact hb (congrArg (fun u : E2 => u.ofLp 1) hcv.symm)
  have hp := g.pos (e.symm y) v hv
  rw [g_inner_in_chart g he hy v v, hcv] at hp
  dsimp [mkE2] at hp; linarith

lemma gMat00_pos (g : SmoothRiemannianMetric M) {e : OpenPartialHomeomorph M E2}
    (he : e ∈ atlas E2 M) {y : E2} (hy : y ∈ e.target) : 0 < gMat g e y 0 0 := by
  have := gMat_pos_quad g he hy (a := 1) (b := 0) (Or.inl one_ne_zero); linarith

lemma gDet_pos (g : SmoothRiemannianMetric M) {e : OpenPartialHomeomorph M E2}
    (he : e ∈ atlas E2 M) {y : E2} (hy : y ∈ e.target) : 0 < gDet g e y := by
  have h00 := gMat00_pos g he hy
  have hq := gMat_pos_quad g he hy (a := -gMat g e y 0 1) (b := gMat g e y 0 0)
    (Or.inr h00.ne')
  unfold gDet; nlinarith

lemma lin_det_e2 (L : E2 →ₗ[ℝ] E2) :
    LinearMap.det L =
      (L (EuclideanSpace.single 0 1)).ofLp 0 * (L (EuclideanSpace.single 1 1)).ofLp 1 -
        (L (EuclideanSpace.single 1 1)).ofLp 0 * (L (EuclideanSpace.single 0 1)).ofLp 1 := by
  let b : Module.Basis (Fin 2) ℝ E2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have hb : ∀ i j : Fin 2, LinearMap.toMatrix b b L i j =
      (L (EuclideanSpace.single j 1)).ofLp i := fun i j => by
    simp [b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
  simp only [hb]

/-- Oriented Gram-Schmidt orthonormal trivialization `φ_e(x) : (T_x M, g_x) → (ℝ², ⟨·,·⟩)`. -/
def gramSchmidt (g : SmoothRiemannianMetric M) (e : OpenPartialHomeomorph M E2) (x : M) :
    TangentSpace (𝓡 2) x →ₗ[ℝ] E2 where
  toFun v :=
    let y := e x
    let cv := mfderiv (𝓡 2) (𝓡 2) e x v
    mkE2 ((gMat g e y 0 0 * cv.ofLp 0 + gMat g e y 0 1 * cv.ofLp 1) / Real.sqrt (gMat g e y 0 0))
      (Real.sqrt (gDet g e y / gMat g e y 0 0) * cv.ofLp 1)
  map_add' v₁ v₂ := by
    have h0 : (mfderiv (𝓡 2) (𝓡 2) e x (v₁ + v₂)).ofLp 0 =
        (mfderiv (𝓡 2) (𝓡 2) e x v₁).ofLp 0 + (mfderiv (𝓡 2) (𝓡 2) e x v₂).ofLp 0 :=
      congrArg (fun z : E2 => z.ofLp 0) ((mfderiv (𝓡 2) (𝓡 2) e x).map_add v₁ v₂)
    have h1 : (mfderiv (𝓡 2) (𝓡 2) e x (v₁ + v₂)).ofLp 1 =
        (mfderiv (𝓡 2) (𝓡 2) e x v₁).ofLp 1 + (mfderiv (𝓡 2) (𝓡 2) e x v₂).ofLp 1 :=
      congrArg (fun z : E2 => z.ofLp 1) ((mfderiv (𝓡 2) (𝓡 2) e x).map_add v₁ v₂)
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, mkE2_zero, mkE2_one,
      PiLp.add_apply, h0, h1] <;> ring
  map_smul' r v := by
    have h0 : (mfderiv (𝓡 2) (𝓡 2) e x (r • v)).ofLp 0 =
        r * (mfderiv (𝓡 2) (𝓡 2) e x v).ofLp 0 :=
      congrArg (fun z : E2 => z.ofLp 0) ((mfderiv (𝓡 2) (𝓡 2) e x).map_smul r v)
    have h1 : (mfderiv (𝓡 2) (𝓡 2) e x (r • v)).ofLp 1 =
        r * (mfderiv (𝓡 2) (𝓡 2) e x v).ofLp 1 :=
      congrArg (fun z : E2 => z.ofLp 1) ((mfderiv (𝓡 2) (𝓡 2) e x).map_smul r v)
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, mkE2_zero, mkE2_one,
      PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, h0, h1] <;> ring

lemma gramSchmidt_isom (g : SmoothRiemannianMetric M) {e : OpenPartialHomeomorph M E2}
    (he : e ∈ atlas E2 M) {x : M} (hx : x ∈ e.source)
    (u v : TangentSpace (𝓡 2) x) :
    @inner ℝ E2 _ (gramSchmidt g e x u) (gramSchmidt g e x v) = g.inner x u v := by
  set y := e x
  have hy : y ∈ e.target := e.map_source hx
  have h00 : 0 < gMat g e y 0 0 := gMat00_pos g he hy
  have hd : 0 < gDet g e y := gDet_pos g he hy
  have hsq00 : Real.sqrt (gMat g e y 0 0) ^ 2 = gMat g e y 0 0 := Real.sq_sqrt h00.le
  have hsqd : Real.sqrt (gDet g e y / gMat g e y 0 0) ^ 2 = gDet g e y / gMat g e y 0 0 :=
    Real.sq_sqrt (div_pos hd h00).le
  have hlhs : @inner ℝ E2 _ (gramSchmidt g e x u) (gramSchmidt g e x v) =
      (mfderiv (𝓡 2) (𝓡 2) e x u).ofLp 0 * (mfderiv (𝓡 2) (𝓡 2) e x v).ofLp 0 *
          gMat g e y 0 0 +
        ((mfderiv (𝓡 2) (𝓡 2) e x u).ofLp 0 * (mfderiv (𝓡 2) (𝓡 2) e x v).ofLp 1 +
            (mfderiv (𝓡 2) (𝓡 2) e x u).ofLp 1 * (mfderiv (𝓡 2) (𝓡 2) e x v).ofLp 0) *
          gMat g e y 0 1 +
        (mfderiv (𝓡 2) (𝓡 2) e x u).ofLp 1 * (mfderiv (𝓡 2) (𝓡 2) e x v).ofLp 1 *
          gMat g e y 1 1 := by
    rw [inner_e2]
    set cu0 : ℝ := (mfderiv (𝓡 2) (𝓡 2) e x u).ofLp 0
    set cu1 : ℝ := (mfderiv (𝓡 2) (𝓡 2) e x u).ofLp 1
    set cv0 : ℝ := (mfderiv (𝓡 2) (𝓡 2) e x v).ofLp 0
    set cv1 : ℝ := (mfderiv (𝓡 2) (𝓡 2) e x v).ofLp 1
    change ((gMat g e y 0 0 * cu0 + gMat g e y 0 1 * cu1) / Real.sqrt (gMat g e y 0 0)) *
        ((gMat g e y 0 0 * cv0 + gMat g e y 0 1 * cv1) / Real.sqrt (gMat g e y 0 0)) +
      (Real.sqrt (gDet g e y / gMat g e y 0 0) * cu1) *
        (Real.sqrt (gDet g e y / gMat g e y 0 0) * cv1) = _
    have hne : Real.sqrt (gMat g e y 0 0) ≠ 0 := (Real.sqrt_pos.mpr h00).ne'
    have hmul2 : ∀ a b : ℝ, Real.sqrt (gDet g e y / gMat g e y 0 0) * a *
        (Real.sqrt (gDet g e y / gMat g e y 0 0) * b) =
        (gDet g e y / gMat g e y 0 0) * (a * b) := fun a b => by
      calc Real.sqrt (gDet g e y / gMat g e y 0 0) * a *
            (Real.sqrt (gDet g e y / gMat g e y 0 0) * b)
          = Real.sqrt (gDet g e y / gMat g e y 0 0) ^ 2 * (a * b) := by ring
        _ = (gDet g e y / gMat g e y 0 0) * (a * b) := by rw [hsqd]
    rw [hmul2]
    field_simp [hne, h00.ne']
    rw [hsq00]; unfold gDet; ring
  exact hlhs.trans (g_inner_at_source g he hx u v).symm

lemma gramSchmidt_bijective (g : SmoothRiemannianMetric M) {e : OpenPartialHomeomorph M E2}
    (he : e ∈ atlas E2 M) {x : M} (hx : x ∈ e.source) :
    Function.Bijective (gramSchmidt g e x) := by
  have hinj : Function.Injective (gramSchmidt g e x) := fun u v huv => by
    have hsub : gramSchmidt g e x (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have hg0 : g.inner x (u - v) (u - v) = 0 := by
      rw [← gramSchmidt_isom g he hx, hsub, inner_zero_left]
    by_contra hne
    exact (g.pos x (u - v) (sub_ne_zero.mpr hne)).ne' hg0
  let L : E2 →ₗ[ℝ] E2 :=
    { toFun := fun u => gramSchmidt g e x u
      map_add' := fun u v => (gramSchmidt g e x).map_add u v
      map_smul' := fun r u => (gramSchmidt g e x).map_smul r u }
  have hL : Function.Injective L := hinj
  have hsurj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hL
  exact ⟨hinj, fun w => hsurj w⟩

lemma gramSchmidt_smooth (g : SmoothRiemannianMetric M)
    {e e' : OpenPartialHomeomorph M E2} (he : e ∈ atlas E2 M) (he' : e' ∈ atlas E2 M)
    (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun z => gramSchmidt g e (e'.symm z) (cVec e' z i))
      (e'.target ∩ e'.symm ⁻¹' e.source) := by
  let W : Set E2 := e'.target ∩ e'.symm ⁻¹' e.source
  have hWopen : IsOpen W := isOpen_trans_source e' e
  have htr : ContDiffOn ℝ ∞ (e ∘ e'.symm) W := contDiffOn_trans he' he
  have hmap : Set.MapsTo (e ∘ e'.symm) W e.target := fun z hz => e.map_source hz.2
  have hfd : ContDiffOn ℝ ∞ (fun z => fderiv ℝ (e ∘ e'.symm) z (EuclideanSpace.single i 1)) W := by
    have h1 : ContDiffOn ℝ ∞ (fderivWithin ℝ (e ∘ e'.symm) W) W :=
      htr.fderivWithin hWopen.uniqueDiffOn (by simp)
    have h2 : ContDiffOn ℝ ∞ (fderiv ℝ (e ∘ e'.symm)) W :=
      h1.congr fun z hz => (fderivWithin_of_isOpen hWopen hz).symm
    exact (ContinuousLinearMap.apply ℝ E2 (EuclideanSpace.single i 1)).contDiff.comp_contDiffOn h2
  have hc0 : ContDiffOn ℝ ∞
      (fun z => (fderiv ℝ (e ∘ e'.symm) z (EuclideanSpace.single i 1)).ofLp 0) W :=
    (contDiff_ofLp 0).comp_contDiffOn hfd
  have hc1 : ContDiffOn ℝ ∞
      (fun z => (fderiv ℝ (e ∘ e'.symm) z (EuclideanSpace.single i 1)).ofLp 1) W :=
    (contDiff_ofLp 1).comp_contDiffOn hfd
  have hg00 : ContDiffOn ℝ ∞ (fun z => gMat g e (e (e'.symm z)) 0 0) W :=
    (gMat_smooth g he 0 0).comp htr hmap
  have hg01 : ContDiffOn ℝ ∞ (fun z => gMat g e (e (e'.symm z)) 0 1) W :=
    (gMat_smooth g he 0 1).comp htr hmap
  have hgd : ContDiffOn ℝ ∞ (fun z => gDet g e (e (e'.symm z))) W :=
    (gDet_smooth g he).comp htr hmap
  have hg00_ne : ∀ z ∈ W, gMat g e (e (e'.symm z)) 0 0 ≠ 0 :=
    fun z hz => (gMat00_pos g he (hmap hz)).ne'
  have hquot_ne : ∀ z ∈ W, gDet g e (e (e'.symm z)) / gMat g e (e (e'.symm z)) 0 0 ≠ 0 :=
    fun z hz => (div_pos (gDet_pos g he (hmap hz)) (gMat00_pos g he (hmap hz))).ne'
  have hsq00 : ContDiffOn ℝ ∞ (fun z => Real.sqrt (gMat g e (e (e'.symm z)) 0 0)) W :=
    contDiffOn_sqrt_pos hg00 hg00_ne
  have hsqq : ContDiffOn ℝ ∞
      (fun z => Real.sqrt (gDet g e (e (e'.symm z)) / gMat g e (e (e'.symm z)) 0 0)) W :=
    contDiffOn_sqrt_pos (hgd.div hg00 hg00_ne) hquot_ne
  have hform : ContDiffOn ℝ ∞ (fun z => mkE2
      ((gMat g e (e (e'.symm z)) 0 0 *
          (fderiv ℝ (e ∘ e'.symm) z (EuclideanSpace.single i 1)).ofLp 0 +
        gMat g e (e (e'.symm z)) 0 1 *
          (fderiv ℝ (e ∘ e'.symm) z (EuclideanSpace.single i 1)).ofLp 1) /
        Real.sqrt (gMat g e (e (e'.symm z)) 0 0))
      (Real.sqrt (gDet g e (e (e'.symm z)) / gMat g e (e (e'.symm z)) 0 0) *
        (fderiv ℝ (e ∘ e'.symm) z (EuclideanSpace.single i 1)).ofLp 1)) W :=
    contDiffOn_mkE2
      (((hg00.mul hc0).add (hg01.mul hc1)).div hsq00 fun z hz =>
        (Real.sqrt_pos.mpr (gMat00_pos g he (hmap hz))).ne')
      (hsqq.mul hc1)
  refine hform.congr fun z hz => ?_
  have hcv := cVec_transition he' he hz i
  simp only [gramSchmidt, LinearMap.coe_mk, AddHom.coe_mk, hcv]

/-- Canonical diagonal orthonormal trivialization `φ_e ⊕ φ_e` of `TM ⊕ TM` over `e.source`. -/
def diagTriv (g : SmoothRiemannianMetric M) {e : OpenPartialHomeomorph M E2}
    (he : e ∈ atlas E2 M) : DoubleTangentTriv M where
  baseSet := e.source
  isOpen_baseSet := e.open_source
  toFun x := (gramSchmidt g e x).prodMap (gramSchmidt g e x)
  bijective x hx := Function.Bijective.prodMap
    (gramSchmidt_bijective g he hx) (gramSchmidt_bijective g he hx)
  smooth_fst e' he' i := by
    have h0 : ContDiffOn ℝ ∞ (fun _ : E2 => (0 : E2)) (e'.target ∩ e'.symm ⁻¹' e.source) :=
      contDiffOn_const
    refine ((gramSchmidt_smooth g he he' i).prodMk h0).congr fun z _ => ?_
    simp [LinearMap.prodMap_apply, cVec]
  smooth_snd e' he' i := by
    have h0 : ContDiffOn ℝ ∞ (fun _ : E2 => (0 : E2)) (e'.target ∩ e'.symm ⁻¹' e.source) :=
      contDiffOn_const
    refine (h0.prodMk (gramSchmidt_smooth g he he' i)).congr fun z _ => ?_
    simp [LinearMap.prodMap_apply, cVec]

/-- Every smooth Riemannian surface admits a maximal orthonormal `D(O(2) ⊕ O(2))`-atlas (extending
the canonical diagonal Gram-Schmidt atlas `{φ_e ⊕ φ_e | e ∈ atlas M}`). -/
lemma exists_maximalDiagOrthAtlas (g : SmoothRiemannianMetric M) :
    ∃ 𝒜 : Set (DoubleTangentTriv M), IsMaximalDiagOrthAtlas g 𝒜 := by
  let 𝒜₀ : Set (DoubleTangentTriv M) :=
    Set.range fun e : {e // e ∈ atlas E2 M} => diagTriv g e.2
  have h𝒜₀ : IsDiagOrthAtlas g 𝒜₀ := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨⟨e, he⟩, rfl⟩ x hx u v
      simp only [diagTriv, stdProdInner, prodInner, LinearMap.prodMap_apply,
        gramSchmidt_isom g he hx]
    · intro x
      exact ⟨diagTriv g (chart_mem_atlas E2 x), ⟨⟨chartAt E2 x, chart_mem_atlas E2 x⟩, rfl⟩,
        mem_chart_source E2 x⟩
    · rintro _ ⟨⟨e₁, he₁⟩, rfl⟩ _ ⟨⟨e₂, he₂⟩, rfl⟩ x ⟨hx₁, hx₂⟩
      let eq₁ : TangentSpace (𝓡 2) x ≃ₗ[ℝ] E2 :=
        LinearEquiv.ofBijective (gramSchmidt g e₁ x) (gramSchmidt_bijective g he₁ hx₁)
      let A : E2 →ₗ[ℝ] E2 := (gramSchmidt g e₂ x).comp eq₁.symm.toLinearMap
      have hA : IsOrthogonal2 A := fun a b => by
        simp only [A, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          gramSchmidt_isom g he₂ hx₂]
        have h1 := gramSchmidt_isom g he₁ hx₁ (eq₁.symm a) (eq₁.symm b)
        have ha : gramSchmidt g e₁ x (eq₁.symm a) = a := eq₁.apply_symm_apply a
        have hb : gramSchmidt g e₁ x (eq₁.symm b) = b := eq₁.apply_symm_apply b
        rw [ha, hb] at h1; exact h1.symm
      refine ⟨A.prodMap A, ⟨A, hA, fun _ => rfl⟩, fun u => ?_⟩
      have hcomp : ∀ v, A (gramSchmidt g e₁ x v) = gramSchmidt g e₂ x v := fun v => by
        simp only [A, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        exact congrArg (gramSchmidt g e₂ x) (eq₁.symm_apply_apply v)
      simp only [diagTriv, LinearMap.prodMap_apply, hcomp]
  let S : Set (Set (DoubleTangentTriv M)) := {ℬ | IsDiagOrthAtlas g ℬ}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch ⟨b₀, hb₀⟩
    refine ⟨⋃₀ c, ⟨?_, ?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · rintro ψ ⟨b, hb, hψ⟩; exact (hc hb).1 ψ hψ
    · intro x
      obtain ⟨ψ, hψ, hx⟩ := (hc hb₀).2.1 x
      exact ⟨ψ, ⟨b₀, hb₀, hψ⟩, hx⟩
    · rintro ψ₁ ⟨b₁, hb₁, hψ₁⟩ ψ₂ ⟨b₂, hb₂, hψ₂⟩
      rcases hch.total hb₁ hb₂ with h12 | h21
      · exact (hc hb₂).2.2 ψ₁ (h12 hψ₁) ψ₂ hψ₂
      · exact (hc hb₁).2.2 ψ₁ hψ₁ ψ₂ (h21 hψ₂)
  obtain ⟨𝒜, h𝒜₀_sub, hmax⟩ := zorn_subset_nonempty S hchain 𝒜₀ h𝒜₀
  let _ := h𝒜₀_sub
  exact ⟨𝒜, hmax.prop, fun 𝒜' h𝒜' hsub => (hmax.le_of_ge h𝒜' hsub).antisymm' hsub⟩

-- Chart-independence of `atlasSymplectic` and induced orthogonal complex structure `J_𝒜`.
omit [IsManifold (𝓡 2) ∞ M] in
lemma atlasSymplectic_eq {g : SmoothRiemannianMetric M} {𝒜 : Set (DoubleTangentTriv M)}
    (h𝒜 : IsDiagOrthAtlas g 𝒜) {ψ : DoubleTangentTriv M} (hψ : ψ ∈ 𝒜)
    {x : M} (hx : x ∈ ψ.baseSet) (u v : TangentSpace (𝓡 2) x × TangentSpace (𝓡 2) x) :
    atlasSymplectic 𝒜 x u v = stdSymplectic (ψ.toFun x u) (ψ.toFun x v) := by
  have hex : ∃ ψ' ∈ 𝒜, x ∈ ψ'.baseSet := ⟨ψ, hψ, hx⟩
  unfold atlasSymplectic; rw [dif_pos hex]
  obtain ⟨hψ₀, hx₀⟩ := Classical.choose_spec hex
  obtain ⟨L, hL, hLu⟩ := h𝒜.2.2 (Classical.choose hex) hψ₀ ψ hψ x ⟨hx₀, hx⟩
  rw [hLu u, hLu v, stdSymplectic_diagOrth hL]

/-- Linear equivalence of a trivialization `ψ` at `x ∈ ψ.baseSet`. -/
def trivEquiv (ψ : DoubleTangentTriv M) (x : M) (hx : x ∈ ψ.baseSet) :
    (TangentSpace (𝓡 2) x × TangentSpace (𝓡 2) x) ≃ₗ[ℝ] E4 :=
  LinearEquiv.ofBijective (ψ.toFun x) (ψ.bijective x hx)

/-- Smoothness of `(ψ.toFun x)⁻¹` via the `(g ⊕ g)`-orthogonal adjoint `G⁻¹ ψᵀ`. -/
lemma trivEquiv_symm_coords (g : SmoothRiemannianMetric M) {ψ : DoubleTangentTriv M}
    (hψ : IsOrthonormalTriv g ψ) {e : OpenPartialHomeomorph M E2} (he : e ∈ atlas E2 M)
    {y : E2} (hy : y ∈ e.target) (hx : e.symm y ∈ ψ.baseSet) (c : E4) :
    let w := (trivEquiv ψ (e.symm y) hx).symm c
    let a₀ := stdProdInner c (ψ.toFun (e.symm y) (cVec e y 0, 0))
    let a₁ := stdProdInner c (ψ.toFun (e.symm y) (cVec e y 1, 0))
    let b₀ := stdProdInner c (ψ.toFun (e.symm y) (0, cVec e y 0))
    let b₁ := stdProdInner c (ψ.toFun (e.symm y) (0, cVec e y 1))
    let G00 := gMat g e y 0 0
    let G01 := gMat g e y 0 1
    let G11 := gMat g e y 1 1
    let D := gDet g e y
    (mfderiv (𝓡 2) (𝓡 2) e (e.symm y) w.1, mfderiv (𝓡 2) (𝓡 2) e (e.symm y) w.2) =
      (mkE2 ((G11 * a₀ - G01 * a₁) / D) ((-G01 * a₀ + G00 * a₁) / D),
       mkE2 ((G11 * b₀ - G01 * b₁) / D) ((-G01 * b₀ + G00 * b₁) / D)) := by
  intro w a₀ a₁ b₀ b₁ G00 G01 G11 D
  have hD : D ≠ 0 := (gDet_pos g he hy).ne'
  have hpw : ψ.toFun (e.symm y) w = c := (trivEquiv ψ (e.symm y) hx).apply_symm_apply c
  have hsolve : ∀ (v : TangentSpace (𝓡 2) (e.symm y)) (r₀ r₁ : ℝ),
      g.inner (e.symm y) v (cVec e y 0) = r₀ →
      g.inner (e.symm y) v (cVec e y 1) = r₁ →
      mfderiv (𝓡 2) (𝓡 2) e (e.symm y) v =
        mkE2 ((G11 * r₀ - G01 * r₁) / D) ((-G01 * r₀ + G00 * r₁) / D) := by
    intro v r₀ r₁ hr₀ hr₁
    have hc0 : mfderiv (𝓡 2) (𝓡 2) e (e.symm y) (cVec e y 0) = EuclideanSpace.single 0 1 :=
      mfderiv_chart_comp_symm he hy _
    have hc1 : mfderiv (𝓡 2) (𝓡 2) e (e.symm y) (cVec e y 1) = EuclideanSpace.single 1 1 :=
      mfderiv_chart_comp_symm he hy _
    rw [g_inner_in_chart g he hy v (cVec e y 0), hc0] at hr₀
    rw [g_inner_in_chart g he hy v (cVec e y 1), hc1] at hr₁
    simp only [PiLp.single_apply, if_true, if_false, Fin.zero_ne_one, Fin.zero_ne_one.symm,
      mul_one, mul_zero, add_zero, zero_add] at hr₀ hr₁
    have h0 : (mfderiv (𝓡 2) (𝓡 2) e (e.symm y) v).ofLp 0 = (G11 * r₀ - G01 * r₁) / D := by
      rw [eq_div_iff hD]; dsimp only [D, gDet, G00, G01, G11]
      linear_combination gMat g e y 1 1 * hr₀ - gMat g e y 0 1 * hr₁
    have h1 : (mfderiv (𝓡 2) (𝓡 2) e (e.symm y) v).ofLp 1 = (-G01 * r₀ + G00 * r₁) / D := by
      rw [eq_div_iff hD]; dsimp only [D, gDet, G00, G01, G11]
      linear_combination -gMat g e y 0 1 * hr₀ + gMat g e y 0 0 * hr₁
    refine PiLp.ext fun i => ?_
    fin_cases i; exact h0; exact h1
  have ha₀ : g.inner (e.symm y) w.1 (cVec e y 0) = a₀ := by
    have h := hψ (e.symm y) hx w (cVec e y 0, 0)
    rw [hpw] at h; simpa [prodInner, a₀] using h.symm
  have ha₁ : g.inner (e.symm y) w.1 (cVec e y 1) = a₁ := by
    have h := hψ (e.symm y) hx w (cVec e y 1, 0)
    rw [hpw] at h; simpa [prodInner, a₁] using h.symm
  have hb₀ : g.inner (e.symm y) w.2 (cVec e y 0) = b₀ := by
    have h := hψ (e.symm y) hx w (0, cVec e y 0)
    rw [hpw] at h; simpa [prodInner, b₀] using h.symm
  have hb₁ : g.inner (e.symm y) w.2 (cVec e y 1) = b₁ := by
    have h := hψ (e.symm y) hx w (0, cVec e y 1)
    rw [hpw] at h; simpa [prodInner, b₁] using h.symm
  exact Prod.ext (hsolve w.1 a₀ a₁ ha₀ ha₁) (hsolve w.2 b₀ b₁ hb₀ hb₁)

lemma contDiffOn_stdProdInner {f₁ f₂ : E2 → E4} {s : Set E2}
    (hf₁ : ContDiffOn ℝ ∞ f₁ s) (hf₂ : ContDiffOn ℝ ∞ f₂ s) :
    ContDiffOn ℝ ∞ (fun y => stdProdInner (f₁ y) (f₂ y)) s := by
  have hp : ∀ (f : E2 → E4) (hf : ContDiffOn ℝ ∞ f s) (b : Bool) (i : Fin 2),
      ContDiffOn ℝ ∞ (fun y => (if b then (f y).1 else (f y).2).ofLp i) s := by
    intro f hf b i
    cases b
    · exact (contDiff_ofLp i).comp_contDiffOn hf.snd
    · exact (contDiff_ofLp i).comp_contDiffOn hf.fst
  have h1 := ((hp f₁ hf₁ true 0).mul (hp f₂ hf₂ true 0)).add
    ((hp f₁ hf₁ true 1).mul (hp f₂ hf₂ true 1))
  have h2 := ((hp f₁ hf₁ false 0).mul (hp f₂ hf₂ false 0)).add
    ((hp f₁ hf₁ false 1).mul (hp f₂ hf₂ false 1))
  exact (h1.add h2).congr fun y _ => by simp [stdProdInner_eq]

lemma trivEquiv_symm_smooth (g : SmoothRiemannianMetric M) {ψ : DoubleTangentTriv M}
    (hψ : IsOrthonormalTriv g ψ) {e : OpenPartialHomeomorph M E2} (he : e ∈ atlas E2 M)
    {s : Set E2} (hs : s ⊆ e.target ∩ e.symm ⁻¹' ψ.baseSet)
    {c : E2 → E4} (hc : ContDiffOn ℝ ∞ c s) :
    ContDiffOn ℝ ∞
      (fun y =>
        @dite E4 (e.symm y ∈ ψ.baseSet) (Classical.propDecidable _)
          (fun h =>
            let w := (trivEquiv ψ (e.symm y) h).symm (c y)
            (mfderiv (𝓡 2) (𝓡 2) e (e.symm y) w.1, mfderiv (𝓡 2) (𝓡 2) e (e.symm y) w.2))
          (fun _ => 0)) s := by
  have ha₀ := contDiffOn_stdProdInner hc ((ψ.smooth_fst e he 0).mono hs)
  have ha₁ := contDiffOn_stdProdInner hc ((ψ.smooth_fst e he 1).mono hs)
  have hb₀ := contDiffOn_stdProdInner hc ((ψ.smooth_snd e he 0).mono hs)
  have hb₁ := contDiffOn_stdProdInner hc ((ψ.smooth_snd e he 1).mono hs)
  have hG00 := (gMat_smooth g he 0 0).mono (fun y hy => (hs hy).1)
  have hG01 := (gMat_smooth g he 0 1).mono (fun y hy => (hs hy).1)
  have hG11 := (gMat_smooth g he 1 1).mono (fun y hy => (hs hy).1)
  have hD := (gDet_smooth g he).mono (fun y hy => (hs hy).1)
  have hDne : ∀ y ∈ s, gDet g e y ≠ 0 := fun y hy => (gDet_pos g he (hs hy).1).ne'
  have hfst := contDiffOn_mkE2
    (((hG11.mul ha₀).sub (hG01.mul ha₁)).div hD hDne)
    (((hG01.neg.mul ha₀).add (hG00.mul ha₁)).div hD hDne)
  have hsnd := contDiffOn_mkE2
    (((hG11.mul hb₀).sub (hG01.mul hb₁)).div hD hDne)
    (((hG01.neg.mul hb₀).add (hG00.mul hb₁)).div hD hDne)
  refine (hfst.prodMk hsnd).congr fun y hy => ?_
  obtain ⟨hyt, hys⟩ := hs hy
  have hys' : e.symm y ∈ ψ.baseSet := hys
  rw [dif_pos hys']
  exact trivEquiv_symm_coords g hψ he hyt hys' (c y)

/-- Global orthogonal complex structure `J_𝒜` on `(TM ⊕ TM, g ⊕ g)` induced by `𝒜`. -/
def atlasJ {g : SmoothRiemannianMetric M} {𝒜 : Set (DoubleTangentTriv M)}
    (h𝒜 : IsDiagOrthAtlas g 𝒜) (x : M) :
    (TangentSpace (𝓡 2) x × TangentSpace (𝓡 2) x) →ₗ[ℝ]
      (TangentSpace (𝓡 2) x × TangentSpace (𝓡 2) x) :=
  let h := h𝒜.2.1 x
  let eq := trivEquiv (Classical.choose h) x (Classical.choose_spec h).2
  eq.symm.toLinearMap.comp (stdJ.comp eq.toLinearMap)

omit [IsManifold (𝓡 2) ∞ M] in
lemma atlasJ_eq_in_triv {g : SmoothRiemannianMetric M} {𝒜 : Set (DoubleTangentTriv M)}
    (h𝒜 : IsDiagOrthAtlas g 𝒜) {ψ : DoubleTangentTriv M} (hψ : ψ ∈ 𝒜)
    {x : M} (hx : x ∈ ψ.baseSet) (u : TangentSpace (𝓡 2) x × TangentSpace (𝓡 2) x) :
    ψ.toFun x (atlasJ h𝒜 x u) = stdJ (ψ.toFun x u) := by
  obtain ⟨hψ₀, hx₀⟩ := Classical.choose_spec (h𝒜.2.1 x)
  obtain ⟨L, hL, hLu⟩ := h𝒜.2.2 (Classical.choose (h𝒜.2.1 x)) hψ₀ ψ hψ x ⟨hx₀, hx⟩
  let eq := trivEquiv (Classical.choose (h𝒜.2.1 x)) x hx₀
  have happ : (Classical.choose (h𝒜.2.1 x)).toFun x (atlasJ h𝒜 x u) =
      stdJ ((Classical.choose (h𝒜.2.1 x)).toFun x u) := eq.apply_symm_apply _
  rw [hLu (atlasJ h𝒜 x u), happ, stdJ_comm_diagOrth hL, ← hLu u]

omit [IsManifold (𝓡 2) ∞ M] in
lemma atlasJ_sq {g : SmoothRiemannianMetric M} {𝒜 : Set (DoubleTangentTriv M)}
    (h𝒜 : IsDiagOrthAtlas g 𝒜) (x : M) (u : TangentSpace (𝓡 2) x × TangentSpace (𝓡 2) x) :
    atlasJ h𝒜 x (atlasJ h𝒜 x u) = -u := by
  obtain ⟨ψ, hψ, hx⟩ := h𝒜.2.1 x
  refine (ψ.bijective x hx).1 ?_
  rw [atlasJ_eq_in_triv h𝒜 hψ hx, atlasJ_eq_in_triv h𝒜 hψ hx, stdJ_sq, map_neg]

omit [IsManifold (𝓡 2) ∞ M] in
lemma atlasJ_isom {g : SmoothRiemannianMetric M} {𝒜 : Set (DoubleTangentTriv M)}
    (h𝒜 : IsDiagOrthAtlas g 𝒜) (x : M) (u v : TangentSpace (𝓡 2) x × TangentSpace (𝓡 2) x) :
    prodInner g x (atlasJ h𝒜 x u) (atlasJ h𝒜 x v) = prodInner g x u v := by
  obtain ⟨ψ, hψ, hx⟩ := h𝒜.2.1 x
  rw [← h𝒜.1 ψ hψ x hx, atlasJ_eq_in_triv h𝒜 hψ hx, atlasJ_eq_in_triv h𝒜 hψ hx,
    stdProdInner_stdJ, h𝒜.1 ψ hψ x hx]

omit [IsManifold (𝓡 2) ∞ M] in
lemma atlasJ_orth {g : SmoothRiemannianMetric M} {𝒜 : Set (DoubleTangentTriv M)}
    (h𝒜 : IsDiagOrthAtlas g 𝒜) (x : M) (u : TangentSpace (𝓡 2) x × TangentSpace (𝓡 2) x) :
    prodInner g x u (atlasJ h𝒜 x u) = 0 := by
  have h := atlasJ_isom h𝒜 x u (atlasJ h𝒜 x u)
  rw [atlasJ_sq] at h
  have hneg : prodInner g x (atlasJ h𝒜 x u) (-u) = -prodInner g x u (atlasJ h𝒜 x u) := by
    change g.inner x (atlasJ h𝒜 x u).1 (-u.1) + g.inner x (atlasJ h𝒜 x u).2 (-u.2) =
      -(g.inner x u.1 (atlasJ h𝒜 x u).1 + g.inner x u.2 (atlasJ h𝒜 x u).2)
    rw [map_neg, map_neg, g.symm x _ u.1, g.symm x _ u.2]; ring
  linarith

omit [IsManifold (𝓡 2) ∞ M] in
lemma atlasSymplectic_eq_atlasJ {g : SmoothRiemannianMetric M} {𝒜 : Set (DoubleTangentTriv M)}
    (h𝒜 : IsDiagOrthAtlas g 𝒜) (x : M) (u v : TangentSpace (𝓡 2) x × TangentSpace (𝓡 2) x) :
    atlasSymplectic 𝒜 x u v = prodInner g x (atlasJ h𝒜 x u) v := by
  obtain ⟨ψ, hψ, hx⟩ := h𝒜.2.1 x
  rw [atlasSymplectic_eq h𝒜 hψ hx, stdSymplectic_eq_stdJ, ← atlasJ_eq_in_triv h𝒜 hψ hx,
    h𝒜.1 ψ hψ x hx]

/-- Global area `2`-form `dvol_g` and orthogonal complex structure `j_g` on oriented `(M, g)`. -/
def areaFormChart (g : SmoothRiemannianMetric M) (e : OpenPartialHomeomorph M E2) (x : M)
    (u v : TangentSpace (𝓡 2) x) : ℝ :=
  let cu : E2 := mfderiv (𝓡 2) (𝓡 2) e x u
  let cv := mfderiv (𝓡 2) (𝓡 2) e x v
  Real.sqrt (gDet g e (e x)) * (cu.ofLp 0 * cv.ofLp 1 - cu.ofLp 1 * cv.ofLp 0)

def areaForm (g : SmoothRiemannianMetric M) (x : M) (u v : TangentSpace (𝓡 2) x) : ℝ :=
  areaFormChart g (chartAt E2 x) x u v

lemma areaFormChart_indep (horient : IsOrientedSurface M) (g : SmoothRiemannianMetric M)
    {e₁ e₂ : OpenPartialHomeomorph M E2} (he₁ : e₁ ∈ atlas E2 M) (he₂ : e₂ ∈ atlas E2 M)
    {x : M} (hx₁ : x ∈ e₁.source) (hx₂ : x ∈ e₂.source)
    (u v : TangentSpace (𝓡 2) x) :
    areaFormChart g e₁ x u v = areaFormChart g e₂ x u v := by
  set y₁ := e₁ x
  set y₂ := e₂ x
  have hy₁ : y₁ ∈ e₁.target := e₁.map_source hx₁
  have hsym₁ : e₁.symm y₁ = x := e₁.left_inv hx₁
  have hmem : y₁ ∈ (e₁.symm ≫ₕ e₂).source := ⟨hy₁, by change e₁.symm y₁ ∈ e₂.source; rwa [hsym₁]⟩
  let J : E2 →L[ℝ] E2 := fderiv ℝ (e₂ ∘ e₁.symm) y₁
  have hdet_pos : 0 < LinearMap.det J.toLinearMap := horient e₁ he₁ e₂ he₂ y₁ hmem
  set J00 := (J (EuclideanSpace.single 0 1)).ofLp 0
  set J10 := (J (EuclideanSpace.single 0 1)).ofLp 1
  set J01 := (J (EuclideanSpace.single 1 1)).ofLp 0
  set J11 := (J (EuclideanSpace.single 1 1)).ofLp 1
  have hdetJ : LinearMap.det J.toLinearMap = J00 * J11 - J01 * J10 := lin_det_e2 J.toLinearMap
  have hcoord : ∀ z : TangentSpace (𝓡 2) x,
      (mfderiv (𝓡 2) (𝓡 2) e₂ x z : E2) =
        ((mfderiv (𝓡 2) (𝓡 2) e₁ x z).ofLp 0) • J (EuclideanSpace.single 0 1) +
          ((mfderiv (𝓡 2) (𝓡 2) e₁ x z).ofLp 1) • J (EuclideanSpace.single 1 1) := by
    intro z
    let cz : E2 := mfderiv (𝓡 2) (𝓡 2) e₁ x z
    have hc : (mfderiv (𝓡 2) (𝓡 2) e₁.symm y₁ cz : E2) = (z : E2) :=
      mfderiv_symm_comp_chart he₁ hx₁ z
    have htr : (mfderiv (𝓡 2) (𝓡 2) e₂ (e₁.symm y₁) (mfderiv (𝓡 2) (𝓡 2) e₁.symm y₁ cz) : E2) =
        J cz := congrArg (fun L => L cz) (mfderiv_trans_comp he₁ he₂ hmem)
    have htr' : (mfderiv (𝓡 2) (𝓡 2) e₂ x z : E2) = J cz := by
      have hm := mfderiv_congr_pt e₂ hsym₁ (mfderiv (𝓡 2) (𝓡 2) e₁.symm y₁ cz : E2)
      have hm' : (mfderiv (𝓡 2) (𝓡 2) e₂ (e₁.symm y₁) (mfderiv (𝓡 2) (𝓡 2) e₁.symm y₁ cz) : E2) =
          (mfderiv (𝓡 2) (𝓡 2) e₂ x z : E2) := by
        refine hm.trans ?_
        exact congrArg (fun w : E2 => (mfderiv (𝓡 2) (𝓡 2) e₂ x w : E2)) hc
      exact hm'.symm.trans htr
    rw [htr', e2_decomp cz, map_add, map_smul, map_smul]
  have hdet_rel : gDet g e₁ y₁ = (LinearMap.det J.toLinearMap) ^ 2 * gDet g e₂ y₂ := by
    have hG : ∀ i j : Fin 2, gMat g e₁ y₁ i j =
        (J (EuclideanSpace.single i 1)).ofLp 0 * (J (EuclideanSpace.single j 1)).ofLp 0 *
            gMat g e₂ y₂ 0 0 +
          ((J (EuclideanSpace.single i 1)).ofLp 0 * (J (EuclideanSpace.single j 1)).ofLp 1 +
              (J (EuclideanSpace.single i 1)).ofLp 1 * (J (EuclideanSpace.single j 1)).ofLp 0) *
            gMat g e₂ y₂ 0 1 +
          (J (EuclideanSpace.single i 1)).ofLp 1 * (J (EuclideanSpace.single j 1)).ofLp 1 *
            gMat g e₂ y₂ 1 1 := by
      intro i j
      have hci : (mfderiv (𝓡 2) (𝓡 2) e₂ x (cVec e₁ y₁ i : E2) : E2) =
          J (EuclideanSpace.single i 1) :=
        (mfderiv_congr_pt e₂ hsym₁ _).symm.trans (cVec_transition he₁ he₂ hmem i)
      have hcj : (mfderiv (𝓡 2) (𝓡 2) e₂ x (cVec e₁ y₁ j : E2) : E2) =
          J (EuclideanSpace.single j 1) :=
        (mfderiv_congr_pt e₂ hsym₁ _).symm.trans (cVec_transition he₁ he₂ hmem j)
      have hgij := g_inner_at_source g he₂ hx₂ (cVec e₁ y₁ i : E2) (cVec e₁ y₁ j : E2)
      exact (inner_congr_pt g hsym₁ _ _).trans (hgij.trans (by rw [hci, hcj]))
    simp only [gDet, hG 0 0, hG 0 1, hG 1 1, hdetJ]
    ring
  have hsqrt : Real.sqrt (gDet g e₁ y₁) =
      LinearMap.det J.toLinearMap * Real.sqrt (gDet g e₂ y₂) := by
    rw [hdet_rel, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hdet_pos.le]
  simp only [areaFormChart]
  change Real.sqrt (gDet g e₁ y₁) * _ = Real.sqrt (gDet g e₂ y₂) * _
  rw [hsqrt, hcoord u, hcoord v, hdetJ]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma areaForm_eq_chart (horient : IsOrientedSurface M) (g : SmoothRiemannianMetric M)
    {e : OpenPartialHomeomorph M E2} (he : e ∈ atlas E2 M) {x : M} (hx : x ∈ e.source)
    (u v : TangentSpace (𝓡 2) x) :
    areaForm g x u v = areaFormChart g e x u v :=
  areaFormChart_indep horient g (chart_mem_atlas E2 x) he (mem_chart_source E2 x) hx u v

lemma areaForm_basis (horient : IsOrientedSurface M) (g : SmoothRiemannianMetric M)
    {e : OpenPartialHomeomorph M E2} (he : e ∈ atlas E2 M) {y : E2} (hy : y ∈ e.target) :
    areaForm g (e.symm y) (cVec e y 0) (cVec e y 1) = Real.sqrt (gDet g e y) := by
  rw [areaForm_eq_chart horient g he (e.map_target hy)]
  simp only [areaFormChart, e.right_inv hy, mfderiv_chart_comp_symm he hy, cVec,
    PiLp.single_apply, if_true, if_false, Fin.zero_ne_one, Fin.zero_ne_one.symm]
  ring

/-- Local formula for the `90°` rotation `j_g` in an oriented chart `e`. -/
def surfJChart (g : SmoothRiemannianMetric M) (e : OpenPartialHomeomorph M E2) (x : M) :
    TangentSpace (𝓡 2) x →ₗ[ℝ] TangentSpace (𝓡 2) x where
  toFun v :=
    let y := e x
    let cv := mfderiv (𝓡 2) (𝓡 2) e x v
    let D := Real.sqrt (gDet g e y)
    let w0 := (-gMat g e y 0 1 * cv.ofLp 0 - gMat g e y 1 1 * cv.ofLp 1) / D
    let w1 := (gMat g e y 0 0 * cv.ofLp 0 + gMat g e y 0 1 * cv.ofLp 1) / D
    mfderiv (𝓡 2) (𝓡 2) e.symm y (mkE2 w0 w1)
  map_add' v₁ v₂ := by
    let L : E2 →L[ℝ] TangentSpace (𝓡 2) (e.symm (e x)) := mfderiv (𝓡 2) (𝓡 2) e.symm (e x)
    have h0 : (mfderiv (𝓡 2) (𝓡 2) e x (v₁ + v₂)).ofLp 0 =
        (mfderiv (𝓡 2) (𝓡 2) e x v₁).ofLp 0 + (mfderiv (𝓡 2) (𝓡 2) e x v₂).ofLp 0 :=
      congrArg (fun z : E2 => z.ofLp 0) ((mfderiv (𝓡 2) (𝓡 2) e x).map_add v₁ v₂)
    have h1 : (mfderiv (𝓡 2) (𝓡 2) e x (v₁ + v₂)).ofLp 1 =
        (mfderiv (𝓡 2) (𝓡 2) e x v₁).ofLp 1 + (mfderiv (𝓡 2) (𝓡 2) e x v₂).ofLp 1 :=
      congrArg (fun z : E2 => z.ofLp 1) ((mfderiv (𝓡 2) (𝓡 2) e x).map_add v₁ v₂)
    refine (congrArg L ?_).trans (L.map_add _ _)
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, mkE2_zero, mkE2_one,
      PiLp.add_apply, h0, h1] <;> ring
  map_smul' r v := by
    let L : E2 →L[ℝ] TangentSpace (𝓡 2) (e.symm (e x)) := mfderiv (𝓡 2) (𝓡 2) e.symm (e x)
    have h0 : (mfderiv (𝓡 2) (𝓡 2) e x (r • v)).ofLp 0 =
        r * (mfderiv (𝓡 2) (𝓡 2) e x v).ofLp 0 :=
      congrArg (fun z : E2 => z.ofLp 0) ((mfderiv (𝓡 2) (𝓡 2) e x).map_smul r v)
    have h1 : (mfderiv (𝓡 2) (𝓡 2) e x (r • v)).ofLp 1 =
        r * (mfderiv (𝓡 2) (𝓡 2) e x v).ofLp 1 :=
      congrArg (fun z : E2 => z.ofLp 1) ((mfderiv (𝓡 2) (𝓡 2) e x).map_smul r v)
    refine (congrArg L ?_).trans (L.map_smul r _)
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, mkE2_zero, mkE2_one,
      PiLp.smul_apply, smul_eq_mul, h0, h1] <;> ring

lemma surfJChart_spec (g : SmoothRiemannianMetric M) {e : OpenPartialHomeomorph M E2}
    (he : e ∈ atlas E2 M) {x : M} (hx : x ∈ e.source) (u v : TangentSpace (𝓡 2) x) :
    g.inner x (surfJChart g e x u) v = areaFormChart g e x u v := by
  set y := e x
  have hy : y ∈ e.target := e.map_source hx
  have hsym : e.symm y = x := e.left_inv hx
  have hd : 0 < gDet g e y := gDet_pos g he hy
  have hsq : Real.sqrt (gDet g e y) ^ 2 = gDet g e y := Real.sq_sqrt hd.le
  have hne : Real.sqrt (gDet g e y) ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  let cu := mfderiv (𝓡 2) (𝓡 2) e x u
  let cv := mfderiv (𝓡 2) (𝓡 2) e x v
  let w : E2 := mkE2
    ((-gMat g e y 0 1 * cu.ofLp 0 - gMat g e y 1 1 * cu.ofLp 1) / Real.sqrt (gDet g e y))
    ((gMat g e y 0 0 * cu.ofLp 0 + gMat g e y 0 1 * cu.ofLp 1) / Real.sqrt (gDet g e y))
  have hcw : mfderiv (𝓡 2) (𝓡 2) e (e.symm y) (mfderiv (𝓡 2) (𝓡 2) e.symm y w) = w :=
    mfderiv_chart_comp_symm he hy w
  have hg := g_inner_at_source g he hx (surfJChart g e x u) v
  dsimp only at hg
  have hcw' : (mfderiv (𝓡 2) (𝓡 2) e x (surfJChart g e x u) : E2) = w :=
    (mfderiv_congr_pt e hsym _).symm.trans hcw
  rw [hcw'] at hg
  rw [hg]; simp only [areaFormChart, w, mkE2_zero, mkE2_one]
  change _ = Real.sqrt (gDet g e y) * (cu.ofLp 0 * cv.ofLp 1 - cu.ofLp 1 * cv.ofLp 0)
  field_simp [hne]; rw [hsq]; unfold gDet; ring

/-- The global orthogonal complex structure `j_g` on `(TM, g)`. -/
def surfJ (g : SmoothRiemannianMetric M) (x : M) :
    TangentSpace (𝓡 2) x →ₗ[ℝ] TangentSpace (𝓡 2) x :=
  surfJChart g (chartAt E2 x) x

lemma surfJ_inner (_horient : IsOrientedSurface M) (g : SmoothRiemannianMetric M)
    (x : M) (u v : TangentSpace (𝓡 2) x) :
    g.inner x (surfJ g x u) v = areaForm g x u v :=
  surfJChart_spec g (chart_mem_atlas E2 x) (mem_chart_source E2 x) u v

lemma surfJ_eq_chart (horient : IsOrientedSurface M) (g : SmoothRiemannianMetric M)
    {e : OpenPartialHomeomorph M E2} (he : e ∈ atlas E2 M) {x : M} (hx : x ∈ e.source)
    (u : TangentSpace (𝓡 2) x) :
    surfJ g x u = surfJChart g e x u := by
  by_contra hne
  have hpos := g.pos x (surfJ g x u - surfJChart g e x u) (sub_ne_zero.mpr hne)
  have hzero : ∀ v, g.inner x (surfJ g x u - surfJChart g e x u) v = 0 := fun v => by
    rw [map_sub, LinearMap.sub_apply, surfJ_inner horient g, surfJChart_spec g he hx,
      areaForm_eq_chart horient g he hx, sub_self]
  exact hpos.ne' (hzero _)

lemma surfJ_orth (horient : IsOrientedSurface M) (g : SmoothRiemannianMetric M)
    (x : M) (u : TangentSpace (𝓡 2) x) : g.inner x (surfJ g x u) u = 0 := by
  rw [surfJ_inner horient g]; unfold areaForm areaFormChart; dsimp only; ring

lemma surfJ_skew (horient : IsOrientedSurface M) (g : SmoothRiemannianMetric M)
    (x : M) (u v : TangentSpace (𝓡 2) x) :
    g.inner x (surfJ g x u) v = -g.inner x u (surfJ g x v) := by
  rw [g.symm x u, surfJ_inner horient g, surfJ_inner horient g]
  unfold areaForm areaFormChart; dsimp only; ring

lemma surfJ_sq (horient : IsOrientedSurface M) (g : SmoothRiemannianMetric M)
    (x : M) (u : TangentSpace (𝓡 2) x) : surfJ g x (surfJ g x u) = -u := by
  let e := chartAt E2 x
  have he : e ∈ atlas E2 M := chart_mem_atlas E2 x
  have hx : x ∈ e.source := mem_chart_source E2 x
  set y := e x
  have hy : y ∈ e.target := e.map_source hx
  have hd : 0 < gDet g e y := gDet_pos g he hy
  have hsq : Real.sqrt (gDet g e y) ^ 2 = gDet g e y := Real.sq_sqrt hd.le
  have hne : Real.sqrt (gDet g e y) ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  rw [surfJ_eq_chart horient g he hx, surfJ_eq_chart horient g he hx]
  let cu := mfderiv (𝓡 2) (𝓡 2) e x u
  let w : E2 := mkE2
    ((-gMat g e y 0 1 * cu.ofLp 0 - gMat g e y 1 1 * cu.ofLp 1) / Real.sqrt (gDet g e y))
    ((gMat g e y 0 0 * cu.ofLp 0 + gMat g e y 0 1 * cu.ofLp 1) / Real.sqrt (gDet g e y))
  have hcw : (mfderiv (𝓡 2) (𝓡 2) e x (surfJChart g e x u) : E2) = w :=
    (mfderiv_congr_pt e (e.left_inv hx) _).symm.trans (mfderiv_chart_comp_symm he hy w)
  have hw2 : mkE2
      ((-gMat g e y 0 1 * w.ofLp 0 - gMat g e y 1 1 * w.ofLp 1) / Real.sqrt (gDet g e y))
      ((gMat g e y 0 0 * w.ofLp 0 + gMat g e y 0 1 * w.ofLp 1) / Real.sqrt (gDet g e y)) =
      -cu := by
    have hw0 : w.ofLp 0 =
        (-gMat g e y 0 1 * cu.ofLp 0 - gMat g e y 1 1 * cu.ofLp 1) / Real.sqrt (gDet g e y) :=
      mkE2_zero _ _
    have hw1 : w.ofLp 1 =
        (gMat g e y 0 0 * cu.ofLp 0 + gMat g e y 0 1 * cu.ofLp 1) / Real.sqrt (gDet g e y) :=
      mkE2_one _ _
    refine PiLp.ext fun i => ?_
    have hn0 : (-cu).ofLp 0 = -cu.ofLp 0 := rfl
    have hn1 : (-cu).ofLp 1 = -cu.ofLp 1 := rfl
    fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, mkE2_zero, mkE2_one,
      hw0, hw1, hn0, hn1] <;>
      field_simp [hne] <;> rw [hsq] <;> unfold gDet <;> ring
  have harg : mkE2
      ((-gMat g e y 0 1 * (mfderiv (𝓡 2) (𝓡 2) e x (surfJChart g e x u)).ofLp 0 -
          gMat g e y 1 1 * (mfderiv (𝓡 2) (𝓡 2) e x (surfJChart g e x u)).ofLp 1) /
        Real.sqrt (gDet g e y))
      ((gMat g e y 0 0 * (mfderiv (𝓡 2) (𝓡 2) e x (surfJChart g e x u)).ofLp 0 +
          gMat g e y 0 1 * (mfderiv (𝓡 2) (𝓡 2) e x (surfJChart g e x u)).ofLp 1) /
        Real.sqrt (gDet g e y)) = -cu := by rw [hcw]; exact hw2
  change mfderiv (𝓡 2) (𝓡 2) e.symm y _ = -u
  rw [harg, map_neg, mfderiv_symm_comp_chart he hx]; rfl

lemma surfJ_isom (horient : IsOrientedSurface M) (g : SmoothRiemannianMetric M)
    (x : M) (u v : TangentSpace (𝓡 2) x) :
    g.inner x (surfJ g x u) (surfJ g x v) = g.inner x u v := by
  rw [surfJ_skew horient g, surfJ_sq horient g, map_neg, neg_neg]

/-! ### Section 3: Nowhere-vanishing `ℂ`-linear bundle morphism `TM → TM ⊕ TM` and attainment -/

/-- A smooth `ℂ`-linear bundle morphism `σ : (TM, j_g) → (TM ⊕ TM, J_𝒜)`. -/
structure SmoothComplexHom (g : SmoothRiemannianMetric M) {𝒜 : Set (DoubleTangentTriv M)}
    (h𝒜 : IsDiagOrthAtlas g 𝒜) where
  toFun : ∀ x : M,
    TangentSpace (𝓡 2) x →ₗ[ℝ] (TangentSpace (𝓡 2) x × TangentSpace (𝓡 2) x)
  comm_J : ∀ (x : M) (v : TangentSpace (𝓡 2) x),
    toFun x (surfJ g x v) = atlasJ h𝒜 x (toFun x v)
  smooth_in_chart :
    ∀ e ∈ atlas E2 M, ∀ i : Fin 2,
      ContDiffOn ℝ ∞
        (fun y =>
          let w := toFun (e.symm y) (cVec e y i)
          (mfderiv (𝓡 2) (𝓡 2) e (e.symm y) w.1, mfderiv (𝓡 2) (𝓡 2) e (e.symm y) w.2))
        e.target

def zeroComplexHom (g : SmoothRiemannianMetric M) {𝒜 : Set (DoubleTangentTriv M)}
    (h𝒜 : IsDiagOrthAtlas g 𝒜) : SmoothComplexHom g h𝒜 where
  toFun _ := 0
  comm_J _ _ := by simp
  smooth_in_chart e _ _ := by
    have h0 : ContDiffOn ℝ ∞ (fun _ : E2 => (0 : E4)) e.target := contDiffOn_const
    exact h0.congr fun y _ => by simp; rfl

def addComplexHom {g : SmoothRiemannianMetric M} {𝒜 : Set (DoubleTangentTriv M)}
    {h𝒜 : IsDiagOrthAtlas g 𝒜} (σ₁ σ₂ : SmoothComplexHom g h𝒜) :
    SmoothComplexHom g h𝒜 where
  toFun x := σ₁.toFun x + σ₂.toFun x
  comm_J x v := by simp [σ₁.comm_J, σ₂.comm_J]
  smooth_in_chart e he i := by
    refine ((σ₁.smooth_in_chart e he i).add (σ₂.smooth_in_chart e he i)).congr fun y _ => ?_
    change _ = (_, _)
    simp only [LinearMap.add_apply, Prod.fst_add, Prod.snd_add, map_add]; rfl

/-- Conformal-norm identity: for any `ℂ`-linear `σ_x : (T_x M, j_g) → (T_x M ⊕ T_x M, J_𝒜)` and
unit vector `e₁ ∈ T_x M`, `‖σ_x(v)‖² = ‖σ_x(e₁)‖² · g_x(v, v)` for all `v ∈ T_x M`. -/
lemma complexHom_conformal (horient : IsOrientedSurface M) {g : SmoothRiemannianMetric M}
    {𝒜 : Set (DoubleTangentTriv M)} {h𝒜 : IsDiagOrthAtlas g 𝒜}
    (σ : SmoothComplexHom g h𝒜) (x : M) {e₁ : TangentSpace (𝓡 2) x}
    (he₁ : g.inner x e₁ e₁ = 1) (v : TangentSpace (𝓡 2) x) :
    prodInner g x (σ.toFun x v) (σ.toFun x v) =
      prodInner g x (σ.toFun x e₁) (σ.toFun x e₁) * g.inner x v v := by
  let e₂ := surfJ g x e₁
  have he₂ : g.inner x e₂ e₂ = 1 := by rw [surfJ_isom horient g, he₁]
  have he12 : g.inner x e₁ e₂ = 0 := by rw [g.symm x e₁, surfJ_orth horient g]
  let a := g.inner x v e₁
  let b := g.inner x v e₂
  have hv : v = a • e₁ + b • e₂ := by
    -- Verify in `chartAt E2 x` via nondegeneracy of the orthonormal basis `(e₁, e₂)`.
    let d := v - (a • e₁ + b • e₂)
    have hd1 : g.inner x d e₁ = 0 := by
      simp [d, map_sub, map_add, map_smul, he₁, he12, g.symm x e₂ e₁, a]
    have hd2 : g.inner x d e₂ = 0 := by
      simp [d, map_sub, map_add, map_smul, he₂, he12, b]
    have hspan : ∃ s t : ℝ, d = s • e₁ + t • e₂ := by
      let e₁' : E2 := e₁; let e₂' : E2 := e₂
      have hli : LinearIndependent ℝ ![e₁', e₂'] := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hc0 : (c 0 • e₁' + c 1 • e₂' : E2) = 0 := by simpa [Fin.sum_univ_two] using hc
        have hc' : (c 0 • e₁ + c 1 • e₂ : TangentSpace (𝓡 2) x) = 0 := hc0
        have h0 : g.inner x (c 0 • e₁ + c 1 • e₂) e₁ = 0 := by rw [hc', map_zero]; rfl
        have h1 : g.inner x (c 0 • e₁ + c 1 • e₂) e₂ = 0 := by rw [hc', map_zero]; rfl
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          he₁, he₂, he12, g.symm x e₂ e₁, mul_one, mul_zero, add_zero, zero_add] at h0 h1
        intro i; fin_cases i; exact h0; exact h1
      have hcard : Fintype.card (Fin 2) = Module.finrank ℝ E2 := by simp
      let bas : Module.Basis (Fin 2) ℝ E2 := basisOfLinearIndependentOfCardEqFinrank hli hcard
      refine ⟨bas.repr d 0, bas.repr d 1, ?_⟩
      have hsum : (d : E2) = bas.repr (d : E2) 0 • e₁' + bas.repr (d : E2) 1 • e₂' := by
        have hs := (bas.sum_repr (d : E2)).symm
        simp only [Fin.sum_univ_two, bas, coe_basisOfLinearIndependentOfCardEqFinrank,
          Matrix.cons_val_zero, Matrix.cons_val_one] at hs
        exact hs
      exact hsum
    obtain ⟨s, t, hst⟩ := hspan
    have hs : s = 0 := by
      rw [hst] at hd1
      simpa [map_add, map_smul, he₁, he12, g.symm x e₂ e₁] using hd1
    have ht : t = 0 := by
      rw [hst] at hd2
      simpa [map_add, map_smul, he₂, he12] using hd2
    have hd0 : d = 0 := by rw [hst, hs, ht, zero_smul, zero_smul, add_zero]
    exact sub_eq_zero.mp hd0
  have hgv : g.inner x v v = a ^ 2 + b ^ 2 := by
    conv_lhs => rw [hv]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      he₁, he₂, he12, g.symm x e₂ e₁]; ring
  have hσv : σ.toFun x v = a • σ.toFun x e₁ + b • atlasJ h𝒜 x (σ.toFun x e₁) := by
    conv_lhs => rw [hv]; rw [map_add, map_smul, map_smul, σ.comm_J]
  rw [hσv, hgv]
  have hJnorm := atlasJ_isom h𝒜 x (σ.toFun x e₁) (σ.toFun x e₁)
  have hJorth := atlasJ_orth h𝒜 x (σ.toFun x e₁)
  have hsymp : prodInner g x (atlasJ h𝒜 x (σ.toFun x e₁)) (σ.toFun x e₁) = 0 := by
    simp only [prodInner, g.symm x _ (σ.toFun x e₁).1, g.symm x _ (σ.toFun x e₁).2]
    exact hJorth
  let u := σ.toFun x e₁
  let Ju := atlasJ h𝒜 x u
  change prodInner g x (a • u + b • Ju) (a • u + b • Ju) =
    prodInner g x u u * (a ^ 2 + b ^ 2)
  have hexp : prodInner g x (a • u + b • Ju) (a • u + b • Ju) =
      a ^ 2 * prodInner g x u u + a * b * prodInner g x u Ju +
        a * b * prodInner g x Ju u + b ^ 2 * prodInner g x Ju Ju := by
    simp only [prodInner, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]; ring
  rw [hexp, hJorth, hsymp, hJnorm]; ring

/-- Global conformal scale squared `‖σ_x‖² = ‖σ_x(∂_0)‖² / g_{00}` of a `SmoothComplexHom`. -/
def complexHomSqNorm {g : SmoothRiemannianMetric M} {𝒜 : Set (DoubleTangentTriv M)}
    {h𝒜 : IsDiagOrthAtlas g 𝒜} (σ : SmoothComplexHom g h𝒜) (x : M) : ℝ :=
  let e := chartAt E2 x
  let u : TangentSpace (𝓡 2) x :=
    (mfderiv (𝓡 2) (𝓡 2) e.symm (e x) (EuclideanSpace.single 0 1) : E2)
  prodInner g x (σ.toFun x u) (σ.toFun x u) / gMat g e (e x) 0 0

lemma complexHomSqNorm_spec (horient : IsOrientedSurface M) {g : SmoothRiemannianMetric M}
    {𝒜 : Set (DoubleTangentTriv M)} {h𝒜 : IsDiagOrthAtlas g 𝒜}
    (σ : SmoothComplexHom g h𝒜) (x : M) (v : TangentSpace (𝓡 2) x) :
    prodInner g x (σ.toFun x v) (σ.toFun x v) = complexHomSqNorm σ x * g.inner x v v := by
  let e := chartAt E2 x
  have he : e ∈ atlas E2 M := chart_mem_atlas E2 x
  have hx : x ∈ e.source := mem_chart_source E2 x
  let u0 : TangentSpace (𝓡 2) x := (cVec e (e x) 0 : E2)
  have hu0 : g.inner x u0 u0 = gMat g e (e x) 0 0 :=
    (inner_congr_pt g (e.left_inv hx) _ _).symm
  have h00 : 0 < gMat g e (e x) 0 0 := gMat00_pos g he (e.map_source hx)
  let e₁ : TangentSpace (𝓡 2) x := (1 / Real.sqrt (gMat g e (e x) 0 0)) • u0
  have he₁ : g.inner x e₁ e₁ = 1 := by
    simp only [e₁, map_smul, LinearMap.smul_apply, smul_eq_mul, hu0]
    have hsq : Real.sqrt (gMat g e (e x) 0 0) ^ 2 = gMat g e (e x) 0 0 := Real.sq_sqrt h00.le
    have hne : Real.sqrt (gMat g e (e x) 0 0) ≠ 0 := (Real.sqrt_pos.mpr h00).ne'
    field_simp [hne]; linarith
  have h1 := complexHom_conformal horient σ x he₁ v
  have h2 : prodInner g x (σ.toFun x e₁) (σ.toFun x e₁) = complexHomSqNorm σ x := by
    simp only [e₁, map_smul, prodInner, Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply,
      smul_eq_mul, complexHomSqNorm]
    have hsq : Real.sqrt (gMat g e (e x) 0 0) ^ 2 = gMat g e (e x) 0 0 := Real.sq_sqrt h00.le
    have hne : Real.sqrt (gMat g e (e x) 0 0) ≠ 0 := (Real.sqrt_pos.mpr h00).ne'
    change (1 / Real.sqrt (gMat g e (e x) 0 0) *
          (1 / Real.sqrt (gMat g e (e x) 0 0) * g.inner x (σ.toFun x u0).1 (σ.toFun x u0).1) +
        1 / Real.sqrt (gMat g e (e x) 0 0) *
          (1 / Real.sqrt (gMat g e (e x) 0 0) * g.inner x (σ.toFun x u0).2 (σ.toFun x u0).2)) =
      (g.inner x (σ.toFun x u0).1 (σ.toFun x u0).1 +
        g.inner x (σ.toFun x u0).2 (σ.toFun x u0).2) / gMat g e (e x) 0 0
    field_simp [hne, h00.ne']; rw [hsq]; ring
  rw [h1, h2]

lemma complexHomSqNorm_eq_in_chart (horient : IsOrientedSurface M)
    {g : SmoothRiemannianMetric M} {𝒜 : Set (DoubleTangentTriv M)} {h𝒜 : IsDiagOrthAtlas g 𝒜}
    (σ : SmoothComplexHom g h𝒜) {e : OpenPartialHomeomorph M E2} (he : e ∈ atlas E2 M)
    {y : E2} (hy : y ∈ e.target) :
    complexHomSqNorm σ (e.symm y) =
      prodInner g (e.symm y) (σ.toFun (e.symm y) (cVec e y 0))
          (σ.toFun (e.symm y) (cVec e y 0)) /
        gMat g e y 0 0 := by
  have h := complexHomSqNorm_spec horient σ (e.symm y) (cVec e y 0)
  have h00 : 0 < gMat g e y 0 0 := gMat00_pos g he hy
  exact (eq_div_iff h00.ne').mpr h.symm

lemma complexHomSqNorm_smooth (horient : IsOrientedSurface M)
    {g : SmoothRiemannianMetric M} {𝒜 : Set (DoubleTangentTriv M)} {h𝒜 : IsDiagOrthAtlas g 𝒜}
    (σ : SmoothComplexHom g h𝒜) {e : OpenPartialHomeomorph M E2} (he : e ∈ atlas E2 M) :
    ContDiffOn ℝ ∞ (fun y => complexHomSqNorm σ (e.symm y)) e.target := by
  have hw := σ.smooth_in_chart e he 0
  have hG00 := gMat_smooth g he 0 0
  have hG01 := gMat_smooth g he 0 1
  have hG11 := gMat_smooth g he 1 1
  have hquad : ∀ f : E2 → E2, ContDiffOn ℝ ∞ f e.target →
      ContDiffOn ℝ ∞ (fun y =>
        (f y).ofLp 0 * (f y).ofLp 0 * gMat g e y 0 0 +
          ((f y).ofLp 0 * (f y).ofLp 1 + (f y).ofLp 1 * (f y).ofLp 0) * gMat g e y 0 1 +
          (f y).ofLp 1 * (f y).ofLp 1 * gMat g e y 1 1) e.target := fun f hf => by
    have h0 := (contDiff_ofLp 0).comp_contDiffOn hf
    have h1 := (contDiff_ofLp 1).comp_contDiffOn hf
    exact (((h0.mul h0).mul hG00).add (((h0.mul h1).add (h1.mul h0)).mul hG01)).add
      ((h1.mul h1).mul hG11)
  have hnum := (hquad _ hw.fst).add (hquad _ hw.snd)
  refine (hnum.div hG00 fun y hy => (gMat00_pos g he hy).ne').congr fun y hy => ?_
  rw [complexHomSqNorm_eq_in_chart horient σ he hy]
  unfold prodInner
  rw [g_inner_in_chart g he hy, g_inner_in_chart g he hy]; rfl

lemma complexHomSqNorm_continuous (horient : IsOrientedSurface M)
    {g : SmoothRiemannianMetric M} {𝒜 : Set (DoubleTangentTriv M)} {h𝒜 : IsDiagOrthAtlas g 𝒜}
    (σ : SmoothComplexHom g h𝒜) : Continuous (complexHomSqNorm σ) := by
  rw [continuous_iff_continuousAt]
  intro x
  let e := chartAt E2 x
  have he : e ∈ atlas E2 M := chart_mem_atlas E2 x
  have hx : x ∈ e.source := mem_chart_source E2 x
  have hca : ContinuousAt (fun y => complexHomSqNorm σ (e.symm y)) (e x) :=
    (complexHomSqNorm_smooth horient σ he).continuousOn.continuousAt
      (e.open_target.mem_nhds (e.map_source hx))
  have hcomp : ContinuousAt (fun z => complexHomSqNorm σ (e.symm (e z))) x :=
    hca.comp (e.continuousOn.continuousAt (e.open_source.mem_nhds hx))
  exact hcomp.congr (Filter.eventually_of_mem (e.open_source.mem_nhds hx)
    fun z hz => congrArg (complexHomSqNorm σ) (e.left_inv hz))

/-- Unit first Gram-Schmidt vector `e₁(x) = g_{00}(e x)^{-1/2} ∂_0` in chart `e`. -/
def unitVec0 (g : SmoothRiemannianMetric M) (e : OpenPartialHomeomorph M E2) (x : M) :
    TangentSpace (𝓡 2) x :=
  (1 / Real.sqrt (gMat g e (e x) 0 0)) •
    mfderiv (𝓡 2) (𝓡 2) e.symm (e x) (EuclideanSpace.single 0 1)

lemma unitVec0_norm (g : SmoothRiemannianMetric M) {e : OpenPartialHomeomorph M E2}
    (he : e ∈ atlas E2 M) {x : M} (hx : x ∈ e.source) :
    g.inner x (unitVec0 g e x) (unitVec0 g e x) = 1 := by
  have hy : e x ∈ e.target := e.map_source hx
  have h00 : 0 < gMat g e (e x) 0 0 := gMat00_pos g he hy
  have hsym : e.symm (e x) = x := e.left_inv hx
  let u0 : TangentSpace (𝓡 2) x := (cVec e (e x) 0 : E2)
  have hu : g.inner x u0 u0 = gMat g e (e x) 0 0 :=
    (inner_congr_pt g hsym _ _).symm
  change g.inner x ((1 / Real.sqrt (gMat g e (e x) 0 0)) • u0)
    ((1 / Real.sqrt (gMat g e (e x) 0 0)) • u0) = 1
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hu]
  have hne : Real.sqrt (gMat g e (e x) 0 0) ≠ 0 := (Real.sqrt_pos.mpr h00).ne'
  have hsq : Real.sqrt (gMat g e (e x) 0 0) ^ 2 = gMat g e (e x) 0 0 := Real.sq_sqrt h00.le
  field_simp [hne]; linarith

/-- Bump-supported smooth `ℂ`-linear perturbation `τ : TM → TM ⊕ TM` parameterized by `c ∈ ℝ⁴`. -/
def bumpComplexHom [T2Space M] (horient : IsOrientedSurface M) (g : SmoothRiemannianMetric M)
    {𝒜 : Set (DoubleTangentTriv M)} (h𝒜 : IsDiagOrthAtlas g 𝒜)
    {e : OpenPartialHomeomorph M E2} (he : e ∈ atlas E2 M)
    {ψ : DoubleTangentTriv M} (hψ : ψ ∈ 𝒜)
    (y₀ : E2) {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall y₀ (2 * r) ⊆ e.target ∩ e.symm ⁻¹' ψ.baseSet)
    (c : E4) : SmoothComplexHom g h𝒜 :=
  let χ : ContDiffBump y₀ := ⟨r, 2 * r, hr, by linarith⟩
  { toFun := fun x =>
      @dite (TangentSpace (𝓡 2) x →ₗ[ℝ] TangentSpace (𝓡 2) x × TangentSpace (𝓡 2) x)
        (x ∈ e.source ∧ x ∈ ψ.baseSet) (Classical.propDecidable _)
        (fun h =>
          let e₁ : TangentSpace (𝓡 2) x := unitVec0 g e x
          let uc : TangentSpace (𝓡 2) x × TangentSpace (𝓡 2) x := (trivEquiv ψ x h.2).symm c
          χ (e x) •
            ((g.inner x).flip e₁ |>.smulRight uc) +
          χ (e x) •
            ((g.inner x).flip (surfJ g x e₁) |>.smulRight (atlasJ h𝒜 x uc)))
        (fun _ => 0)
    comm_J := fun x v => by
      by_cases h : x ∈ e.source ∧ x ∈ ψ.baseSet
      · simp only [dif_pos h, LinearMap.add_apply, LinearMap.smul_apply,
          LinearMap.smulRight_apply, LinearMap.flip_apply]
        set e₁ := unitVec0 g e x
        set uc := (trivEquiv ψ x h.2).symm c
        have ha : g.inner x (surfJ g x v) e₁ = -g.inner x v (surfJ g x e₁) :=
          surfJ_skew horient g x v e₁
        have hb : g.inner x (surfJ g x v) (surfJ g x e₁) = g.inner x v e₁ :=
          surfJ_isom horient g x v e₁
        rw [ha, hb, map_add, map_smul, map_smul, map_smul, map_smul, atlasJ_sq,
          smul_neg, neg_smul, smul_neg, add_comm]
      · simp [dif_neg h]
    smooth_in_chart := fun e' he' i => by
      let χ : ContDiffBump y₀ := ⟨r, 2 * r, hr, by linarith⟩
      let K : Set M := e.symm '' Metric.closedBall y₀ (2 * r)
      have hK_closed : IsClosed K :=
        ((isCompact_closedBall y₀ (2 * r)).image_of_continuousOn
          (e.continuousOn_invFun.mono fun y hy => (hball hy).1)).isClosed
      have hK_sub : K ⊆ e.source ∩ ψ.baseSet := by
        rintro _ ⟨y, hy, rfl⟩
        exact ⟨e.map_target (hball hy).1, (hball hy).2⟩
      -- Case 1: smoothness on open set `W = e'.target ∩ e'.symm ⁻¹' (e.source ∩ ψ.baseSet)`.
      let W : Set E2 := e'.target ∩ e'.symm ⁻¹' (e.source ∩ ψ.baseSet)
      have hW_open : IsOpen W :=
        e'.continuousOn_invFun.isOpen_inter_preimage e'.open_target
          (e.open_source.inter ψ.isOpen_baseSet)
      have hW_e : W ⊆ e'.target ∩ e'.symm ⁻¹' e.source := fun z hz => ⟨hz.1, hz.2.1⟩
      have hW_ψ : W ⊆ e'.target ∩ e'.symm ⁻¹' ψ.baseSet := fun z hz => ⟨hz.1, hz.2.2⟩
      have htr : ContDiffOn ℝ ∞ (e ∘ e'.symm) W := (contDiffOn_trans he' he).mono hW_e
      have hmap : Set.MapsTo (e ∘ e'.symm) W e.target := fun z hz => e.map_source hz.2.1
      have hχ_sm : ContDiffOn ℝ ∞ (fun z => χ (e (e'.symm z))) W :=
        χ.contDiff.comp_contDiffOn htr
      have hfd : ContDiffOn ℝ ∞
          (fun z => fderiv ℝ (e ∘ e'.symm) z (EuclideanSpace.single i 1)) W := by
        have hW1 : IsOpen (e'.target ∩ e'.symm ⁻¹' e.source) := isOpen_trans_source e' e
        have h1 : ContDiffOn ℝ ∞ (fderiv ℝ (e ∘ e'.symm)) (e'.target ∩ e'.symm ⁻¹' e.source) :=
          ((contDiffOn_trans he' he).fderivWithin hW1.uniqueDiffOn (by simp)).congr
            fun z hz => (fderivWithin_of_isOpen hW1 hz).symm
        exact ((ContinuousLinearMap.apply ℝ E2
          (EuclideanSpace.single i 1)).contDiff.comp_contDiffOn h1).mono hW_e
      have hc0 := (contDiff_ofLp 0).comp_contDiffOn hfd
      have hc1 := (contDiff_ofLp 1).comp_contDiffOn hfd
      have hg00 := (gMat_smooth g he 0 0).comp htr hmap
      have hg01 := (gMat_smooth g he 0 1).comp htr hmap
      have hgd := (gDet_smooth g he).comp htr hmap
      have hsq00 := contDiffOn_sqrt_pos hg00 fun z hz => (gMat00_pos g he (hmap hz)).ne'
      have hsqd := contDiffOn_sqrt_pos hgd fun z hz => (gDet_pos g he (hmap hz)).ne'
      -- Coefficient `g_x(∂'_i, e₁) = (J_{0i} g_{00} + J_{1i} g_{01}) / √g_{00}` is `C^∞` on `W`.
      have hcoef1 : ContDiffOn ℝ ∞
          (fun z => g.inner (e'.symm z) (cVec e' z i) (unitVec0 g e (e'.symm z))) W := by
        refine (((hc0.mul hg00).add (hc1.mul hg01)).div hsq00
          fun z hz => (Real.sqrt_pos.mpr (gMat00_pos g he (hmap hz))).ne').congr fun z hz => ?_
        set x := e'.symm z
        set y := e x
        have hy : y ∈ e.target := hmap hz
        have hsym : e.symm y = x := e.left_inv hz.2.1
        have hci := cVec_transition he' he (hW_e hz) i
        have hne : Real.sqrt (gMat g e y 0 0) ≠ 0 := (Real.sqrt_pos.mpr (gMat00_pos g he hy)).ne'
        have hce1 : (mfderiv (𝓡 2) (𝓡 2) e x (unitVec0 g e x) : E2) =
            mkE2 (1 / Real.sqrt (gMat g e y 0 0)) 0 := by
          let u0 : TangentSpace (𝓡 2) x := (cVec e y 0 : E2)
          change (mfderiv (𝓡 2) (𝓡 2) e x ((1 / Real.sqrt (gMat g e y 0 0)) • u0) : E2) = _
          have h0 : (mfderiv (𝓡 2) (𝓡 2) e x u0 : E2) = EuclideanSpace.single 0 1 :=
            (mfderiv_congr_pt e hsym _).symm.trans
              (mfderiv_chart_comp_symm he hy (EuclideanSpace.single 0 1))
          rw [map_smul, h0]
          refine PiLp.ext fun k => ?_
          fin_cases k
          · change (1 / Real.sqrt (gMat g e y 0 0)) *
                (EuclideanSpace.single 0 (1 : ℝ) : E2).ofLp 0 =
              (mkE2 (1 / Real.sqrt (gMat g e y 0 0)) 0).ofLp 0
            simp [mkE2_zero]
          · change (1 / Real.sqrt (gMat g e y 0 0)) *
                (EuclideanSpace.single 0 (1 : ℝ) : E2).ofLp 1 =
              (mkE2 (1 / Real.sqrt (gMat g e y 0 0)) 0).ofLp 1
            simp [mkE2_one]
        have hg := g_inner_at_source g he hz.2.1 (cVec e' z i) (unitVec0 g e x)
        dsimp only at hg
        rw [hci, hce1] at hg
        rw [hg]; simp only [mkE2_zero, mkE2_one, Pi.div_apply, Function.comp_apply]
        dsimp only [y, x] at hne ⊢; field_simp [hne]; ring
      -- Coefficient `g_x(∂'_i, j_g e₁) = -areaForm(e₁, ∂'_i) = -√Δ * J_{1i} / √g_{00}` is `C^∞`.
      have hcoef2 : ContDiffOn ℝ ∞
          (fun z => g.inner (e'.symm z) (cVec e' z i)
            (surfJ g (e'.symm z) (unitVec0 g e (e'.symm z)))) W := by
        refine ((hsqd.mul hc1).div hsq00
          fun z hz => (Real.sqrt_pos.mpr (gMat00_pos g he (hmap hz))).ne').congr fun z hz => ?_
        set x := e'.symm z
        set y := e x
        have hy : y ∈ e.target := hmap hz
        have hsym : e.symm y = x := e.left_inv hz.2.1
        have hci := cVec_transition he' he (hW_e hz) i
        have hce1 : (mfderiv (𝓡 2) (𝓡 2) e x (unitVec0 g e x) : E2) =
            mkE2 (1 / Real.sqrt (gMat g e y 0 0)) 0 := by
          let u0 : TangentSpace (𝓡 2) x := (cVec e y 0 : E2)
          change (mfderiv (𝓡 2) (𝓡 2) e x ((1 / Real.sqrt (gMat g e y 0 0)) • u0) : E2) = _
          have h0 : (mfderiv (𝓡 2) (𝓡 2) e x u0 : E2) = EuclideanSpace.single 0 1 :=
            (mfderiv_congr_pt e hsym _).symm.trans
              (mfderiv_chart_comp_symm he hy (EuclideanSpace.single 0 1))
          rw [map_smul, h0]
          refine PiLp.ext fun k => ?_
          fin_cases k
          · change (1 / Real.sqrt (gMat g e y 0 0)) *
                (EuclideanSpace.single 0 (1 : ℝ) : E2).ofLp 0 =
              (mkE2 (1 / Real.sqrt (gMat g e y 0 0)) 0).ofLp 0
            simp [mkE2_zero]
          · change (1 / Real.sqrt (gMat g e y 0 0)) *
                (EuclideanSpace.single 0 (1 : ℝ) : E2).ofLp 1 =
              (mkE2 (1 / Real.sqrt (gMat g e y 0 0)) 0).ofLp 1
            simp [mkE2_one]
        rw [g.symm x, surfJ_inner horient g, areaForm_eq_chart horient g he hz.2.1]
        unfold areaFormChart; dsimp only; rw [hce1, hci]
        simp only [mkE2_zero, mkE2_one]
        have hne : Real.sqrt (gMat g e y 0 0) ≠ 0 :=
          (Real.sqrt_pos.mpr (gMat00_pos g he hy)).ne'
        simp only [Pi.div_apply, Function.comp_apply]
        dsimp only [y, x] at hne ⊢; field_simp [hne]; ring
      -- Both `ψ⁻¹(c)` and `J_𝒜(ψ⁻¹(c)) = ψ⁻¹(J₀ c)` are `C^∞` on `W`.
      have huc1 := trivEquiv_symm_smooth g (h𝒜.1 ψ hψ) he' hW_ψ (contDiffOn_const (c := c))
      have huc2 := trivEquiv_symm_smooth g (h𝒜.1 ψ hψ) he' hW_ψ (contDiffOn_const (c := stdJ c))
      let F : ∀ z : E2, TangentSpace (𝓡 2) (e'.symm z) →ₗ[ℝ]
          TangentSpace (𝓡 2) (e'.symm z) × TangentSpace (𝓡 2) (e'.symm z) := fun z =>
        @dite (TangentSpace (𝓡 2) (e'.symm z) →ₗ[ℝ]
            TangentSpace (𝓡 2) (e'.symm z) × TangentSpace (𝓡 2) (e'.symm z))
          (e'.symm z ∈ e.source ∧ e'.symm z ∈ ψ.baseSet) (Classical.propDecidable _)
          (fun h =>
            let e₁ : TangentSpace (𝓡 2) (e'.symm z) := unitVec0 g e (e'.symm z)
            let uc : TangentSpace (𝓡 2) (e'.symm z) × TangentSpace (𝓡 2) (e'.symm z) :=
              (trivEquiv ψ (e'.symm z) h.2).symm c
            χ (e (e'.symm z)) • ((g.inner (e'.symm z)).flip e₁ |>.smulRight uc) +
            χ (e (e'.symm z)) •
              ((g.inner (e'.symm z)).flip (surfJ g (e'.symm z) e₁) |>.smulRight
                (atlasJ h𝒜 (e'.symm z) uc)))
          (fun _ => 0)
      let fn : E2 → E4 := fun z =>
        let w := F z (cVec e' z i)
        (mfderiv (𝓡 2) (𝓡 2) e' (e'.symm z) w.1, mfderiv (𝓡 2) (𝓡 2) e' (e'.symm z) w.2)
      have hsm_W : ContDiffOn ℝ ∞ fn W := by
        refine ((hχ_sm.smul (hcoef1.smul huc1)).add
          (hχ_sm.smul (hcoef2.smul huc2))).congr fun z hz => ?_
        have hJuc : atlasJ h𝒜 (e'.symm z) ((trivEquiv ψ (e'.symm z) hz.2.2).symm c) =
            (trivEquiv ψ (e'.symm z) hz.2.2).symm (stdJ c) := by
          refine (ψ.bijective (e'.symm z) hz.2.2).1 ?_
          have happ1 : ψ.toFun (e'.symm z) ((trivEquiv ψ (e'.symm z) hz.2.2).symm c) = c :=
            (trivEquiv ψ (e'.symm z) hz.2.2).apply_symm_apply c
          have happ2 : ψ.toFun (e'.symm z) ((trivEquiv ψ (e'.symm z) hz.2.2).symm (stdJ c)) =
              stdJ c := (trivEquiv ψ (e'.symm z) hz.2.2).apply_symm_apply (stdJ c)
          rw [atlasJ_eq_in_triv h𝒜 hψ hz.2.2, happ1, happ2]
        have hfnz : fn z =
            χ (e (e'.symm z)) • (g.inner (e'.symm z) (cVec e' z i)
                (unitVec0 g e (e'.symm z)) •
              (let w := (trivEquiv ψ (e'.symm z) hz.2.2).symm c
               (mfderiv (𝓡 2) (𝓡 2) e' (e'.symm z) w.1,
                mfderiv (𝓡 2) (𝓡 2) e' (e'.symm z) w.2))) +
            χ (e (e'.symm z)) • (g.inner (e'.symm z) (cVec e' z i)
                (surfJ g (e'.symm z) (unitVec0 g e (e'.symm z))) •
              (let w := (trivEquiv ψ (e'.symm z) hz.2.2).symm (stdJ c)
               (mfderiv (𝓡 2) (𝓡 2) e' (e'.symm z) w.1,
                mfderiv (𝓡 2) (𝓡 2) e' (e'.symm z) w.2))) := by
          have hFz : F z (cVec e' z i) =
              (χ (e (e'.symm z)) *
                  g.inner (e'.symm z) (cVec e' z i) (unitVec0 g e (e'.symm z))) •
                (trivEquiv ψ (e'.symm z) hz.2.2).symm c +
              (χ (e (e'.symm z)) *
                  g.inner (e'.symm z) (cVec e' z i)
                    (surfJ g (e'.symm z) (unitVec0 g e (e'.symm z)))) •
                (trivEquiv ψ (e'.symm z) hz.2.2).symm (stdJ c) := by
            have hz2 : e'.symm z ∈ e.source ∧ e'.symm z ∈ ψ.baseSet := hz.2
            dsimp only [F]; rw [dif_pos hz2]
            simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
              LinearMap.flip_apply, hJuc, smul_smul]
          dsimp only [fn]; rw [hFz]
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, map_add, map_smul,
            smul_smul, Prod.mk_add_mk, Prod.smul_mk]; rfl
        have hz22 : e'.symm z ∈ ψ.baseSet := hz.2.2
        rw [hfnz]
        have hd1 : (@dite E4 (e'.symm z ∈ ψ.baseSet) (Classical.propDecidable _)
            (fun h =>
              let w := (trivEquiv ψ (e'.symm z) h).symm c
              (mfderiv (𝓡 2) (𝓡 2) e' (e'.symm z) w.1, mfderiv (𝓡 2) (𝓡 2) e' (e'.symm z) w.2))
            (fun _ => 0)) =
            (let w := (trivEquiv ψ (e'.symm z) hz22).symm c
             (mfderiv (𝓡 2) (𝓡 2) e' (e'.symm z) w.1,
              mfderiv (𝓡 2) (𝓡 2) e' (e'.symm z) w.2)) := dif_pos hz22
        have hd2 : (@dite E4 (e'.symm z ∈ ψ.baseSet) (Classical.propDecidable _)
            (fun h =>
              let w := (trivEquiv ψ (e'.symm z) h).symm (stdJ c)
              (mfderiv (𝓡 2) (𝓡 2) e' (e'.symm z) w.1, mfderiv (𝓡 2) (𝓡 2) e' (e'.symm z) w.2))
            (fun _ => 0)) =
            (let w := (trivEquiv ψ (e'.symm z) hz22).symm (stdJ c)
             (mfderiv (𝓡 2) (𝓡 2) e' (e'.symm z) w.1,
              mfderiv (𝓡 2) (𝓡 2) e' (e'.symm z) w.2)) := dif_pos hz22
        exact congrArg₂ (· + ·)
          (congrArg (fun u : E4 => χ (e (e'.symm z)) •
            (g.inner (e'.symm z) (cVec e' z i) (unitVec0 g e (e'.symm z)) • u)) hd1.symm)
          (congrArg (fun u : E4 => χ (e (e'.symm z)) •
            (g.inner (e'.symm z) (cVec e' z i)
              (surfJ g (e'.symm z) (unitVec0 g e (e'.symm z))) • u)) hd2.symm)
      -- Case 2: vanishes identically on open set `W₂ = e'.target ∩ e'.symm ⁻¹' Kᶜ`.
      let W₂ : Set E2 := e'.target ∩ e'.symm ⁻¹' Kᶜ
      have hW₂_open : IsOpen W₂ :=
        e'.continuousOn_invFun.isOpen_inter_preimage e'.open_target hK_closed.isOpen_compl
      intro z hz
      by_cases hmem : e'.symm z ∈ e.source ∧ e'.symm z ∈ ψ.baseSet
      · have hzW : z ∈ W := ⟨hz, hmem⟩
        exact ((hsm_W.contDiffAt (hW_open.mem_nhds hzW)).contDiffWithinAt).congr_of_eventuallyEq
          (Filter.eventually_of_mem (nhdsWithin_le_nhds (hW_open.mem_nhds hzW)) fun _ _ => rfl)
          rfl
      · have hzW₂ : z ∈ W₂ := ⟨hz, fun hK => hmem (hK_sub hK)⟩
        have hzero : ContDiffOn ℝ ∞ (fun _ : E2 => (0 : E4)) W₂ := contDiffOn_const
        refine ((hzero.contDiffAt (hW₂_open.mem_nhds hzW₂)).contDiffWithinAt).congr_of_eventuallyEq
          (Filter.eventually_of_mem (nhdsWithin_le_nhds (hW₂_open.mem_nhds hzW₂)) fun w hw => ?_)
          ?_
        · by_cases hw' : e'.symm w ∈ e.source ∧ e'.symm w ∈ ψ.baseSet
          · have hnot : e (e'.symm w) ∉ Metric.ball y₀ (2 * r) := fun hb =>
              hw.2 ⟨e (e'.symm w), Metric.ball_subset_closedBall hb, e.left_inv hw'.1⟩
            have hχ0 : χ (e (e'.symm w)) = 0 :=
              Function.notMem_support.mp (by rwa [χ.support_eq])
            change fn w = 0
            have hFw : F w (cVec e' w i) = 0 := by
              dsimp only [F]; rw [dif_pos hw']; simp [hχ0]
            dsimp only [fn]; rw [hFw]; exact Prod.ext (map_zero _) (map_zero _)
          · change fn w = 0
            have hFw : F w (cVec e' w i) = 0 := by dsimp only [F]; rw [dif_neg hw']; rfl
            dsimp only [fn]; rw [hFw]; exact Prod.ext (map_zero _) (map_zero _)
        · change fn z = 0
          have hFz : F z (cVec e' z i) = 0 := by dsimp only [F]; rw [dif_neg hmem]; rfl
          dsimp only [fn]; rw [hFz]; exact Prod.ext (map_zero _) (map_zero _) }

lemma bumpComplexHom_sqNorm_le [T2Space M] (horient : IsOrientedSurface M) (g : SmoothRiemannianMetric M)
    {𝒜 : Set (DoubleTangentTriv M)} (h𝒜 : IsDiagOrthAtlas g 𝒜)
    {e : OpenPartialHomeomorph M E2} (he : e ∈ atlas E2 M)
    {ψ : DoubleTangentTriv M} (hψ : ψ ∈ 𝒜)
    (y₀ : E2) {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall y₀ (2 * r) ⊆ e.target ∩ e.symm ⁻¹' ψ.baseSet)
    (c : E4) (x : M) :
    complexHomSqNorm (bumpComplexHom horient g h𝒜 he hψ y₀ hr hball c) x ≤
      stdProdInner c c := by
  let τ := bumpComplexHom horient g h𝒜 he hψ y₀ hr hball c
  by_cases h : x ∈ e.source ∧ x ∈ ψ.baseSet
  · have he₁ : g.inner x (unitVec0 g e x) (unitVec0 g e x) = 1 := unitVec0_norm g he h.1
    have hspec := complexHomSqNorm_spec horient τ x (unitVec0 g e x)
    rw [he₁, mul_one] at hspec
    rw [← hspec]
    let χ : ContDiffBump y₀ := ⟨r, 2 * r, hr, by linarith⟩
    have he12 : g.inner x (unitVec0 g e x) (surfJ g x (unitVec0 g e x)) = 0 := by
      rw [g.symm x, surfJ_orth horient g]
    have hτe : τ.toFun x (unitVec0 g e x) =
        χ (e x) • (trivEquiv ψ x h.2).symm c := by
      have hτx : τ.toFun x =
          χ (e x) • (((g.inner x).flip (unitVec0 g e x)).smulRight ((trivEquiv ψ x h.2).symm c)) +
          χ (e x) • (((g.inner x).flip (surfJ g x (unitVec0 g e x))).smulRight
            (atlasJ h𝒜 x ((trivEquiv ψ x h.2).symm c))) := dif_pos h
      rw [hτx]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
        LinearMap.flip_apply, he₁, he12, one_smul, zero_smul, smul_zero, add_zero]
    rw [hτe]
    have huc : prodInner g x ((trivEquiv ψ x h.2).symm c) ((trivEquiv ψ x h.2).symm c) =
        stdProdInner c c := by
      have happ : ψ.toFun x ((trivEquiv ψ x h.2).symm c) = c :=
        (trivEquiv ψ x h.2).apply_symm_apply c
      rw [← h𝒜.1 ψ hψ x h.2, happ]
    have hsm : prodInner g x (χ (e x) • (trivEquiv ψ x h.2).symm c)
        (χ (e x) • (trivEquiv ψ x h.2).symm c) =
        (χ (e x)) ^ 2 * prodInner g x ((trivEquiv ψ x h.2).symm c)
          ((trivEquiv ψ x h.2).symm c) := by
      simp only [prodInner, Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply,
        smul_eq_mul]; ring
    rw [hsm, huc]
    have hχ2 : (χ (e x)) ^ 2 ≤ 1 := by nlinarith [χ.nonneg' (e x), χ.le_one (x := e x)]
    exact mul_le_of_le_one_left (stdProdInner_self_nonneg c) hχ2
  · have hτ0 : τ.toFun x = 0 := dif_neg h
    have h0 : complexHomSqNorm τ x = 0 := by
      let v0 : TangentSpace (𝓡 2) x := (cVec (chartAt E2 x) (chartAt E2 x x) 0 : E2)
      change prodInner g x (τ.toFun x v0) (τ.toFun x v0) /
          gMat g (chartAt E2 x) (chartAt E2 x x) 0 0 = 0
      have hv0 : τ.toFun x v0 = 0 := by rw [hτ0]; rfl
      rw [hv0]; simp [prodInner]
    rw [h0]; exact stdProdInner_self_nonneg c

lemma bumpComplexHom_on_inner_ball [T2Space M] (horient : IsOrientedSurface M) (g : SmoothRiemannianMetric M)
    {𝒜 : Set (DoubleTangentTriv M)} (h𝒜 : IsDiagOrthAtlas g 𝒜)
    {e : OpenPartialHomeomorph M E2} (he : e ∈ atlas E2 M)
    {ψ : DoubleTangentTriv M} (hψ : ψ ∈ 𝒜)
    (y₀ : E2) {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall y₀ (2 * r) ⊆ e.target ∩ e.symm ⁻¹' ψ.baseSet)
    (c : E4) {y : E2} (hy : y ∈ Metric.closedBall y₀ r) :
    ψ.toFun (e.symm y)
      ((bumpComplexHom horient g h𝒜 he hψ y₀ hr hball c).toFun (e.symm y)
        (unitVec0 g e (e.symm y))) = c := by
  have hy2 : y ∈ Metric.closedBall y₀ (2 * r) :=
    Metric.closedBall_subset_closedBall (by linarith) hy
  obtain ⟨hyt, hys⟩ := hball hy2
  have h : e.symm y ∈ e.source ∧ e.symm y ∈ ψ.baseSet := ⟨e.map_target hyt, hys⟩
  have he₁ := unitVec0_norm g he h.1
  have he12 : g.inner (e.symm y) (unitVec0 g e (e.symm y))
      (surfJ g (e.symm y) (unitVec0 g e (e.symm y))) = 0 := by
    rw [g.symm (e.symm y), surfJ_orth horient g]
  let χ : ContDiffBump y₀ := ⟨r, 2 * r, hr, by linarith⟩
  have hχ1 : χ (e (e.symm y)) = 1 := by
    rw [e.right_inv hyt]; exact χ.one_of_mem_closedBall hy
  have hτe : (bumpComplexHom horient g h𝒜 he hψ y₀ hr hball c).toFun (e.symm y)
      (unitVec0 g e (e.symm y)) = (trivEquiv ψ (e.symm y) hys).symm c := by
    simp only [bumpComplexHom, dif_pos h, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smulRight_apply, LinearMap.flip_apply, he₁, he12, one_smul, zero_smul,
      smul_zero, add_zero]
    change χ (e (e.symm y)) • (trivEquiv ψ (e.symm y) hys).symm c = _
    rw [hχ1, one_smul]
  rw [hτe]; exact (trivEquiv ψ (e.symm y) hys).apply_symm_apply c

/-- Inductive perturbation step: extend nonvanishing of a `SmoothComplexHom` from any compact set
`K_prev` to `K_prev ∪ e.symm '' closedBall y₀ r`. -/
lemma perturb_complexHom_step [T2Space M] (horient : IsOrientedSurface M) (g : SmoothRiemannianMetric M)
    {𝒜 : Set (DoubleTangentTriv M)} (h𝒜 : IsDiagOrthAtlas g 𝒜)
    {e : OpenPartialHomeomorph M E2} (he : e ∈ atlas E2 M)
    {ψ : DoubleTangentTriv M} (hψ : ψ ∈ 𝒜)
    (y₀ : E2) {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall y₀ (2 * r) ⊆ e.target ∩ e.symm ⁻¹' ψ.baseSet)
    {Kprev : Set M} (hKprev : IsCompact Kprev)
    (σ : SmoothComplexHom g h𝒜) (hσ : ∀ x ∈ Kprev, 0 < complexHomSqNorm σ x) :
    ∃ σ' : SmoothComplexHom g h𝒜,
      ∀ x ∈ Kprev ∪ e.symm '' Metric.closedBall y₀ r, 0 < complexHomSqNorm σ' x := by
  -- Pick `ε > 0` strictly smaller than `min_{Kprev} √(complexHomSqNorm σ) / 2` (or `1` if empty).
  have hε_ex : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ Kprev, (2 * ε) ^ 2 ≤ complexHomSqNorm σ x := by
    rcases Kprev.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, zero_lt_one, fun _ h => False.elim h⟩
    · obtain ⟨x₀, hx₀, hmin⟩ :=
        hKprev.exists_isMinOn hne (complexHomSqNorm_continuous horient σ).continuousOn
      have hm : 0 < complexHomSqNorm σ x₀ := hσ x₀ hx₀
      refine ⟨Real.sqrt (complexHomSqNorm σ x₀) / 2, by positivity, fun x hx => ?_⟩
      have hsq : (2 * (Real.sqrt (complexHomSqNorm σ x₀) / 2)) ^ 2 = complexHomSqNorm σ x₀ := by
        ring_nf; exact Real.sq_sqrt hm.le
      rw [hsq]; exact hmin hx
  obtain ⟨ε, hε, hε_bd⟩ := hε_ex
  -- `h(y) = ψ(e⁻¹ y)(σ(e⁻¹ y)(e₁(e⁻¹ y)))` is `C^∞` on `ball y₀ (2r)`, hence Lipschitz on `closedBall y₀ r`.
  let h : E2 → E4 := fun y =>
    ψ.toFun (e.symm y) (σ.toFun (e.symm y) (unitVec0 g e (e.symm y)))
  let U : Set E2 := Metric.ball y₀ (2 * r)
  have hU_sub : U ⊆ e.target ∩ e.symm ⁻¹' ψ.baseSet :=
    Metric.ball_subset_closedBall.trans hball
  have hh_sm : ContDiffOn ℝ ∞ h U := by
    have hw := (σ.smooth_in_chart e he 0).mono fun y hy => (hU_sub hy).1
    have hψf0 := (ψ.smooth_fst e he 0).mono hU_sub
    have hψf1 := (ψ.smooth_fst e he 1).mono hU_sub
    have hψs0 := (ψ.smooth_snd e he 0).mono hU_sub
    have hψs1 := (ψ.smooth_snd e he 1).mono hU_sub
    have hsq00 := contDiffOn_sqrt_pos
      ((gMat_smooth g he 0 0).mono fun y hy => (hU_sub hy).1)
      fun y hy => (gMat00_pos g he (hU_sub hy).1).ne'
    have hinv : ContDiffOn ℝ ∞ (fun y => 1 / Real.sqrt (gMat g e y 0 0)) U :=
      contDiffOn_const.div hsq00 fun y hy =>
        (Real.sqrt_pos.mpr (gMat00_pos g he (hU_sub hy).1)).ne'
    have hsum : ContDiffOn ℝ ∞ (fun y =>
        (1 / Real.sqrt (gMat g e y 0 0)) •
          ((((mfderiv (𝓡 2) (𝓡 2) e (e.symm y)
              (σ.toFun (e.symm y) (cVec e y 0)).1).ofLp 0) •
              ψ.toFun (e.symm y) (cVec e y 0, 0) +
            ((mfderiv (𝓡 2) (𝓡 2) e (e.symm y)
              (σ.toFun (e.symm y) (cVec e y 0)).1).ofLp 1) •
              ψ.toFun (e.symm y) (cVec e y 1, 0)) +
           (((mfderiv (𝓡 2) (𝓡 2) e (e.symm y)
              (σ.toFun (e.symm y) (cVec e y 0)).2).ofLp 0) •
              ψ.toFun (e.symm y) (0, cVec e y 0) +
            ((mfderiv (𝓡 2) (𝓡 2) e (e.symm y)
              (σ.toFun (e.symm y) (cVec e y 0)).2).ofLp 1) •
              ψ.toFun (e.symm y) (0, cVec e y 1)))) U :=
      hinv.smul
        (((((contDiff_ofLp 0).comp_contDiffOn hw.fst).smul hψf0).add
          (((contDiff_ofLp 1).comp_contDiffOn hw.fst).smul hψf1)).add
         ((((contDiff_ofLp 0).comp_contDiffOn hw.snd).smul hψs0).add
          (((contDiff_ofLp 1).comp_contDiffOn hw.snd).smul hψs1)))
    refine hsum.congr fun y hy => ?_
    have hyt : y ∈ e.target := (hU_sub hy).1
    have hu : unitVec0 g e (e.symm y) = (1 / Real.sqrt (gMat g e y 0 0)) • cVec e y 0 := by
      unfold unitVec0; rw [e.right_inv hyt]; rfl
    dsimp only [h]; rw [hu, map_smul, map_smul]; congr 1
    set w := σ.toFun (e.symm y) (cVec e y 0)
    have hpair : w = (w.1, 0) + (0, w.2) := by simp
    conv_lhs => rw [hpair, map_add, mfderiv_symm_comp_chart' he hyt w.1,
      mfderiv_symm_comp_chart' he hyt w.2]
    have hp1 : ∀ (a b : ℝ) (v₀ v₁ : TangentSpace (𝓡 2) (e.symm y)),
        (a • v₀ + b • v₁, (0 : TangentSpace (𝓡 2) (e.symm y))) =
          a • (v₀, 0) + b • (v₁, 0) := fun _ _ _ _ => by simp
    have hp2 : ∀ (a b : ℝ) (v₀ v₁ : TangentSpace (𝓡 2) (e.symm y)),
        ((0 : TangentSpace (𝓡 2) (e.symm y)), a • v₀ + b • v₁) =
          a • (0, v₀) + b • (0, v₁) := fun _ _ _ _ => by simp
    rw [hp1, hp2, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
  -- Bound `‖fderiv ℝ h‖` on the compact convex disk `closedBall y₀ r ⊆ ball y₀ (2r)`.
  have hsub_r : Metric.closedBall y₀ r ⊆ U := fun y hy =>
    lt_of_le_of_lt (Metric.mem_closedBall.mp hy) (by linarith)
  have hfd_cont : ContinuousOn (fun y => ‖fderiv ℝ h y‖) (Metric.closedBall y₀ r) := by
    have h1 : ContDiffOn ℝ ∞ (fderiv ℝ h) U :=
      (hh_sm.fderivWithin Metric.isOpen_ball.uniqueDiffOn (by simp)).congr
        fun y hy => (fderivWithin_of_isOpen Metric.isOpen_ball hy).symm
    exact h1.continuousOn.norm.mono hsub_r
  obtain ⟨ym, hym, hmax⟩ := (isCompact_closedBall y₀ r).exists_isMaxOn
    ⟨y₀, Metric.mem_closedBall_self hr.le⟩ hfd_cont
  set C : ℝ := ‖fderiv ℝ h ym‖
  have hC : 0 ≤ C := norm_nonneg _
  have hdiff : ∀ y ∈ Metric.closedBall y₀ r, DifferentiableAt ℝ h y := fun y hy =>
    (hh_sm.contDiffAt (Metric.isOpen_ball.mem_nhds (hsub_r hy))).differentiableAt
      (by simp)
  have hlip : ∀ y₁ ∈ Metric.closedBall y₀ r, ∀ y₂ ∈ Metric.closedBall y₀ r,
      ‖h y₁ - h y₂‖ ≤ C * ‖y₁ - y₂‖ := fun y₁ hy₁ y₂ hy₂ =>
    (convex_closedBall y₀ r).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy => hdiff y hy) (fun y hy => hmax hy) hy₂ hy₁
  obtain ⟨c, hc_norm, hc_avoid⟩ := exists_small_shift_avoiding_disk y₀ hr h hC hlip hε
  let τ := bumpComplexHom horient g h𝒜 he hψ y₀ hr hball c
  refine ⟨addComplexHom σ τ, ?_⟩
  rintro x (hxK | ⟨y, hy, rfl⟩)
  · -- On `Kprev`, `‖σ_x‖ ≥ 2ε` and `‖τ_x‖ ≤ ε`, so `‖(σ + τ)_x‖ ≥ ε > 0`.
    let e' := chartAt E2 x
    have he' : e' ∈ atlas E2 M := chart_mem_atlas E2 x
    have hx' : x ∈ e'.source := mem_chart_source E2 x
    let e₁ := unitVec0 g e' x
    have he₁ : g.inner x e₁ e₁ = 1 := unitVec0_norm g he' hx'
    have hσn : (2 * ε) ^ 2 ≤ prodInner g x (σ.toFun x e₁) (σ.toFun x e₁) := by
      have hs := complexHomSqNorm_spec horient σ x e₁; rw [he₁, mul_one] at hs
      rw [hs]; exact hε_bd x hxK
    have hτn : prodInner g x (τ.toFun x e₁) (τ.toFun x e₁) ≤ ε ^ 2 := by
      have hs := complexHomSqNorm_spec horient τ x e₁; rw [he₁, mul_one] at hs
      rw [hs]; exact (bumpComplexHom_sqNorm_le horient g h𝒜 he hψ y₀ hr hball c x).trans hc_norm
    have hsum_n : 0 < prodInner g x ((addComplexHom σ τ).toFun x e₁)
        ((addComplexHom σ τ).toFun x e₁) := by
      obtain ⟨ψ', hψ', hxψ'⟩ := h𝒜.2.1 x
      have hiso := h𝒜.1 ψ' hψ' x hxψ'
      let u := ψ'.toFun x (σ.toFun x e₁)
      let v := ψ'.toFun x (τ.toFun x e₁)
      rw [← hiso] at hσn hτn ⊢
      change 0 < stdProdInner (ψ'.toFun x (σ.toFun x e₁ + τ.toFun x e₁))
        (ψ'.toFun x (σ.toFun x e₁ + τ.toFun x e₁))
      rw [map_add]
      have hexp : stdProdInner (u + v) (u + v) =
          stdProdInner u u + 2 * stdProdInner u v + stdProdInner v v := by
        simp only [stdProdInner_eq, Prod.fst_add, Prod.snd_add, PiLp.add_apply]; ring
      have hcs := stdProdInner_cauchy_schwarz u v
      have hu_ge : 2 * ε ≤ Real.sqrt (stdProdInner u u) :=
        Real.le_sqrt_of_sq_le hσn
      have hv_le : Real.sqrt (stdProdInner v v) ≤ ε :=
        Real.sqrt_le_iff.mpr ⟨hε.le, hτn⟩
      have habs : |stdProdInner u v| ≤
          Real.sqrt (stdProdInner u u) * Real.sqrt (stdProdInner v v) := by
        rw [← Real.sqrt_mul (stdProdInner_self_nonneg u)]
        exact Real.le_sqrt_of_sq_le (by rwa [sq_abs])
      have hsq_u : Real.sqrt (stdProdInner u u) ^ 2 = stdProdInner u u :=
        Real.sq_sqrt (stdProdInner_self_nonneg u)
      have hsq_v : Real.sqrt (stdProdInner v v) ^ 2 = stdProdInner v v :=
        Real.sq_sqrt (stdProdInner_self_nonneg v)
      have hge_diff : (Real.sqrt (stdProdInner u u) - Real.sqrt (stdProdInner v v)) ^ 2 ≤
          stdProdInner (u + v) (u + v) := by
        rw [hexp]; nlinarith [(abs_le.mp habs).1, hsq_u, hsq_v]
      have hdiff_ge : ε ≤ Real.sqrt (stdProdInner u u) - Real.sqrt (stdProdInner v v) := by
        linarith
      nlinarith [sq_pos_of_pos hε]
    have hs := complexHomSqNorm_spec horient (addComplexHom σ τ) x e₁
    rw [he₁, mul_one] at hs; rwa [← hs]
  · -- On `e.symm '' closedBall y₀ r`, `ψ((σ + τ)(e₁)) = h(y) + c ≠ 0`.
    have hy2 : y ∈ Metric.closedBall y₀ (2 * r) :=
      Metric.closedBall_subset_closedBall (by linarith) hy
    obtain ⟨hyt, hys⟩ := hball hy2
    let e₁ := unitVec0 g e (e.symm y)
    have he₁ : g.inner (e.symm y) e₁ e₁ = 1 := unitVec0_norm g he (e.map_target hyt)
    have hval : ψ.toFun (e.symm y) ((addComplexHom σ τ).toFun (e.symm y) e₁) = h y + c := by
      change ψ.toFun (e.symm y) (σ.toFun (e.symm y) e₁ + τ.toFun (e.symm y) e₁) = h y + c
      rw [map_add, bumpComplexHom_on_inner_ball horient g h𝒜 he hψ y₀ hr hball c hy]
    have hne : h y + c ≠ 0 := hc_avoid y hy
    have hpos : 0 < stdProdInner (h y + c) (h y + c) :=
      lt_of_le_of_ne (stdProdInner_self_nonneg _)
        (fun h0 => hne (stdProdInner_self_eq_zero h0.symm))
    rw [← hval, h𝒜.1 ψ hψ (e.symm y) hys,
      complexHomSqNorm_spec horient (addComplexHom σ τ) (e.symm y) e₁, he₁, mul_one] at hpos
    exact hpos

/-- Every compact oriented smooth Riemannian surface `(M, g)` with an orthonormal
`D(O(2) ⊕ O(2))`-atlas `𝒜` admits a smooth global isometric embedding `T : TM → TM ⊕ TM` that is
`ℂ`-linear (`T ∘ j_g = J_𝒜 ∘ T`), hence satisfies `T*(ω_𝒜) = dvol_g` everywhere on `M`. -/
lemma exists_complex_isometricEmbedding [T2Space M] [CompactSpace M] (horient : IsOrientedSurface M)
    (g : SmoothRiemannianMetric M) {𝒜 : Set (DoubleTangentTriv M)} (h𝒜 : IsDiagOrthAtlas g 𝒜) :
    ∃ T : SmoothIsometricEmbedding g,
      ∀ (x : M) (v : TangentSpace (𝓡 2) x),
        T.toFun x (surfJ g x v) = atlasJ h𝒜 x (T.toFun x v) := by
  -- For each `x : M`, pick a small coordinate disk `closedBall (e_x x) (2 r_x)` inside `e_x.target ∩ e_x.symm ⁻¹' ψ_x.baseSet`.
  have hdisk : ∀ x : M, ∃ (e : OpenPartialHomeomorph M E2) (he : e ∈ atlas E2 M)
      (ψ : DoubleTangentTriv M) (_ : ψ ∈ 𝒜) (r : ℝ) (_ : 0 < r),
      x ∈ e.source ∧
      Metric.closedBall (e x) (2 * r) ⊆ e.target ∩ e.symm ⁻¹' ψ.baseSet := by
    intro x
    obtain ⟨ψ, hψ, hxψ⟩ := h𝒜.2.1 x
    let e := chartAt E2 x
    have he : e ∈ atlas E2 M := chart_mem_atlas E2 x
    have hxe : x ∈ e.source := mem_chart_source E2 x
    have hopen : IsOpen (e.target ∩ e.symm ⁻¹' ψ.baseSet) :=
      e.continuousOn_invFun.isOpen_inter_preimage e.open_target ψ.isOpen_baseSet
    have hmem : e x ∈ e.target ∩ e.symm ⁻¹' ψ.baseSet :=
      ⟨e.map_source hxe, by change e.symm (e x) ∈ ψ.baseSet; rwa [e.left_inv hxe]⟩
    obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.mp hopen (e x) hmem
    refine ⟨e, he, ψ, hψ, R / 3, by linarith, hxe, ?_⟩
    exact (Metric.closedBall_subset_ball (by linarith)).trans hsub
  choose ex hex ψx hψx rx hrx hxe hballx using hdisk
  let Uopen : M → Set M := fun x => (ex x).source ∩ (ex x) ⁻¹' Metric.ball (ex x x) (rx x)
  have hU_open : ∀ x : M, IsOpen (Uopen x) := fun x =>
    (ex x).continuousOn.isOpen_inter_preimage (ex x).open_source Metric.isOpen_ball
  have hU_mem : ∀ x : M, x ∈ Uopen x := fun x =>
    ⟨hxe x, Metric.mem_ball_self (hrx x)⟩
  have hU_sub : ∀ x : M, Uopen x ⊆ (ex x).symm '' Metric.closedBall (ex x x) (rx x) := by
    intro x z ⟨hzs, hzb⟩
    exact ⟨ex x z, Metric.ball_subset_closedBall hzb, (ex x).left_inv hzs⟩
  obtain ⟨S, hScover⟩ := isCompact_univ.elim_finite_subcover Uopen hU_open
    fun x _ => Set.mem_iUnion.mpr ⟨x, hU_mem x⟩
  have hind : ∀ F : Finset M, ∃ σ : SmoothComplexHom g h𝒜,
      ∀ z ∈ ⋃ x ∈ F, (ex x).symm '' Metric.closedBall (ex x x) (rx x),
        0 < complexHomSqNorm σ z := by
    intro F
    classical
    refine Finset.induction_on F ?_ ?_
    · exact ⟨zeroComplexHom g h𝒜, fun _ h => by simp at h⟩
    · intro a t _ ⟨σ, hσ⟩
      let Kt : Set M := ⋃ x ∈ t, (ex x).symm '' Metric.closedBall (ex x x) (rx x)
      have hKt : IsCompact Kt := t.isCompact_biUnion fun x _ =>
        (isCompact_closedBall (ex x x) (rx x)).image_of_continuousOn
          ((ex x).continuousOn_invFun.mono fun y hy =>
            (hballx x (Metric.closedBall_subset_closedBall (by linarith [hrx x]) hy)).1)
      obtain ⟨σ', hσ'⟩ := perturb_complexHom_step horient g h𝒜 (hex a) (hψx a)
        (ex a a) (hrx a) (hballx a) hKt σ hσ
      refine ⟨σ', fun z hz => hσ' z ?_⟩
      simp only [Finset.mem_insert, Set.mem_iUnion] at hz
      rcases hz with ⟨x, rfl | hxt, hzx⟩
      · exact Or.inr hzx
      · exact Or.inl (Set.mem_iUnion₂.mpr ⟨x, hxt, hzx⟩)
  obtain ⟨σ, hσ_S⟩ := hind S
  have hσ_pos : ∀ x : M, 0 < complexHomSqNorm σ x := fun x => by
    have hx := hScover (Set.mem_univ x)
    simp only [Set.mem_iUnion] at hx
    obtain ⟨a, haS, hxa⟩ := hx
    exact hσ_S x (Set.mem_iUnion₂.mpr ⟨a, haS, hU_sub a hxa⟩)
  -- Normalize `T_x(v) = (complexHomSqNorm σ x)^{-1/2} • σ_x(v)`.
  refine ⟨{
    toFun := fun x => (1 / Real.sqrt (complexHomSqNorm σ x)) • σ.toFun x
    isometric := fun x v w => by
      have hp : 0 < complexHomSqNorm σ x := hσ_pos x
      have hsq : Real.sqrt (complexHomSqNorm σ x) ^ 2 = complexHomSqNorm σ x :=
        Real.sq_sqrt hp.le
      have hne : Real.sqrt (complexHomSqNorm σ x) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
      have hnorm : ∀ z : TangentSpace (𝓡 2) x,
          prodInner g x ((1 / Real.sqrt (complexHomSqNorm σ x)) • σ.toFun x z)
            ((1 / Real.sqrt (complexHomSqNorm σ x)) • σ.toFun x z) = g.inner x z z := fun z => by
        have hsm : prodInner g x ((1 / Real.sqrt (complexHomSqNorm σ x)) • σ.toFun x z)
            ((1 / Real.sqrt (complexHomSqNorm σ x)) • σ.toFun x z) =
            (1 / Real.sqrt (complexHomSqNorm σ x)) ^ 2 *
              prodInner g x (σ.toFun x z) (σ.toFun x z) := by
          simp only [prodInner, Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply,
            smul_eq_mul]; ring
        rw [hsm, complexHomSqNorm_spec horient σ x z]
        field_simp [hne]; rw [hsq]
      -- Polarize `hnorm (v + w) - hnorm v - hnorm w`.
      have hvw := hnorm (v + w)
      have hv := hnorm v
      have hw := hnorm w
      let Tv := (1 / Real.sqrt (complexHomSqNorm σ x)) • σ.toFun x v
      let Tw := (1 / Real.sqrt (complexHomSqNorm σ x)) • σ.toFun x w
      have hadd : (1 / Real.sqrt (complexHomSqNorm σ x)) • σ.toFun x (v + w) = Tv + Tw := by
        simp [Tv, Tw, map_add, smul_add]
      rw [hadd] at hvw
      have hpol1 : prodInner g x (Tv + Tw) (Tv + Tw) =
          prodInner g x Tv Tv + 2 * prodInner g x Tv Tw + prodInner g x Tw Tw := by
        simp only [prodInner, Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply,
          g.symm x Tw.1 Tv.1, g.symm x Tw.2 Tv.2]; ring
      have hpol2 : g.inner x (v + w) (v + w) =
          g.inner x v v + 2 * g.inner x v w + g.inner x w w := by
        simp only [map_add, LinearMap.add_apply, g.symm x w v]; ring
      change prodInner g x Tv Tw = g.inner x v w
      linarith
    smooth_in_chart := fun e he i => by
      have hsc : ContDiffOn ℝ ∞
          (fun y => 1 / Real.sqrt (complexHomSqNorm σ (e.symm y))) e.target :=
        contDiffOn_const.div
          (contDiffOn_sqrt_pos (complexHomSqNorm_smooth horient σ he)
            fun y _ => (hσ_pos (e.symm y)).ne')
          fun y _ => (Real.sqrt_pos.mpr (hσ_pos (e.symm y))).ne'
      refine (hsc.smul (σ.smooth_in_chart e he i)).congr fun y _ => ?_
      let r := 1 / Real.sqrt (complexHomSqNorm σ (e.symm y))
      let w := σ.toFun (e.symm y) (cVec e y i)
      exact Prod.ext ((mfderiv (𝓡 2) (𝓡 2) e (e.symm y)).map_smul r w.1)
        ((mfderiv (𝓡 2) (𝓡 2) e (e.symm y)).map_smul r w.2) },
    fun x v => by simp [σ.comm_J]⟩

/-! ### Section 4: Smooth partition of unity, exact formula `q(M, g) = Area(M, g)`, and `main` -/

lemma exists_chartPartitionOfUnity [T2Space M] [CompactSpace M] : Nonempty (ChartPartitionOfUnity M) := by
  have hball : ∀ x : M, ∃ r : ℝ, 0 < r ∧
      Metric.closedBall (chartAt E2 x x) (2 * r) ⊆ (chartAt E2 x).target := fun x => by
    obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.mp (chartAt E2 x).open_target (chartAt E2 x x)
      (mem_chart_target E2 x)
    exact ⟨R / 3, by linarith, (Metric.closedBall_subset_ball (by linarith)).trans hsub⟩
  choose rx hrx hsubx using hball
  let χx : ∀ x : M, ContDiffBump (chartAt E2 x x) :=
    fun x => ⟨rx x, 2 * rx x, hrx x, by linarith [hrx x]⟩
  let β : M → M → ℝ := fun x p =>
    @ite ℝ (p ∈ (chartAt E2 x).source) (Classical.propDecidable _) (χx x (chartAt E2 x p)) 0
  have hβ_pos : ∀ {x p : M}, p ∈ (chartAt E2 x).source → β x p = χx x (chartAt E2 x p) :=
    fun h => if_pos h
  have hβ_neg : ∀ {x p : M}, p ∉ (chartAt E2 x).source → β x p = 0 :=
    fun h => if_neg h
  let Kx : M → Set M := fun x =>
    (chartAt E2 x).symm '' Metric.closedBall (chartAt E2 x x) (2 * rx x)
  have hKx_closed : ∀ x : M, IsClosed (Kx x) := fun x =>
    ((isCompact_closedBall _ _).image_of_continuousOn
      ((chartAt E2 x).continuousOn_invFun.mono (hsubx x))).isClosed
  have hKx_sub : ∀ x : M, Kx x ⊆ (chartAt E2 x).source := by
    rintro x _ ⟨y, hy, rfl⟩; exact (chartAt E2 x).map_target (hsubx x hy)
  have hβ_supp : ∀ x : M, tsupport (β x) ⊆ (chartAt E2 x).source := fun x => by
    refine (closure_minimal ?_ (hKx_closed x)).trans (hKx_sub x)
    intro p hp
    rw [Function.mem_support] at hp
    by_cases hps : p ∈ (chartAt E2 x).source
    · rw [hβ_pos hps] at hp
      have hb : chartAt E2 x p ∈ Metric.ball (chartAt E2 x x) (2 * rx x) := by
        rw [← (χx x).support_eq]; exact hp
      exact ⟨chartAt E2 x p, Metric.ball_subset_closedBall hb, (chartAt E2 x).left_inv hps⟩
    · rw [hβ_neg hps] at hp; exact False.elim (hp rfl)
  have hβ_smooth : ∀ x : M, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (β x) := fun x p => by
    by_cases hps : p ∈ (chartAt E2 x).source
    · have hch : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (chartAt E2 x) p :=
        contMDiffOn_chart.contMDiffAt ((chartAt E2 x).open_source.mem_nhds hps)
      have hχm : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ (χx x) (chartAt E2 x p) :=
        (χx x).contDiff.contDiffAt.contMDiffAt
      have h1 : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ ((χx x : E2 → ℝ) ∘ chartAt E2 x) p :=
        ContMDiffAt.comp (I' := 𝓡 2) p hχm hch
      exact h1.congr_of_eventuallyEq
        (Filter.eventually_of_mem ((chartAt E2 x).open_source.mem_nhds hps)
          fun q hq => hβ_pos hq)
    · have hpK : p ∈ (Kx x)ᶜ := fun hK => hps (hKx_sub x hK)
      exact contMDiffAt_const.congr_of_eventuallyEq
        (Filter.eventually_of_mem ((hKx_closed x).isOpen_compl.mem_nhds hpK) fun q hq => by
          by_cases hqs : q ∈ (chartAt E2 x).source
          · have hnb : chartAt E2 x q ∉ Metric.ball (chartAt E2 x x) (2 * rx x) := fun hb =>
              hq ⟨chartAt E2 x q, Metric.ball_subset_closedBall hb, (chartAt E2 x).left_inv hqs⟩
            have h0 : χx x (chartAt E2 x q) = 0 :=
              Function.notMem_support.mp (by rwa [(χx x).support_eq])
            exact (hβ_pos hqs).trans h0
          · exact hβ_neg hqs)
  have hβ_nonneg : ∀ x p : M, 0 ≤ β x p := fun x p => by
    by_cases hps : p ∈ (chartAt E2 x).source
    · rw [hβ_pos hps]; exact (χx x).nonneg
    · rw [hβ_neg hps]
  let Uopen : M → Set M := fun x =>
    (chartAt E2 x).source ∩ (chartAt E2 x) ⁻¹' Metric.ball (chartAt E2 x x) (rx x)
  have hU_open : ∀ x : M, IsOpen (Uopen x) := fun x =>
    (chartAt E2 x).continuousOn.isOpen_inter_preimage (chartAt E2 x).open_source
      Metric.isOpen_ball
  obtain ⟨S, hScover⟩ := isCompact_univ.elim_finite_subcover Uopen hU_open fun x _ =>
    Set.mem_iUnion.mpr ⟨x, mem_chart_source E2 x, Metric.mem_ball_self (hrx x)⟩
  let eqv : Fin S.card ≃ S := S.equivFin.symm
  let pt : Fin S.card → M := fun k => (eqv k).1
  let tot : M → ℝ := fun p => ∑ k : Fin S.card, β (pt k) p
  have htot_pos : ∀ p : M, 0 < tot p := fun p => by
    have hp := hScover (Set.mem_univ p)
    simp only [Set.mem_iUnion] at hp
    obtain ⟨x, hxS, hxs, hxb⟩ := hp
    let k₀ : Fin S.card := S.equivFin ⟨x, hxS⟩
    have hpk : pt k₀ = x := by simp [pt, eqv, k₀]
    have h1 : β (pt k₀) p = 1 := by
      rw [hpk, hβ_pos hxs]
      exact (χx x).one_of_mem_closedBall (Metric.ball_subset_closedBall hxb)
    have hle : β (pt k₀) p ≤ tot p :=
      Finset.single_le_sum (fun k _ => hβ_nonneg (pt k) p) (Finset.mem_univ k₀)
    linarith
  have htot_sm : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ tot := fun p => by
    have : ∀ F : Finset (Fin S.card),
        ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun q => ∑ k ∈ F, β (pt k) q) p := by
      intro F; refine Finset.induction_on F contMDiffAt_const fun a t ha ih => ?_
      exact ((hβ_smooth (pt a) p).add ih).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q => Finset.sum_insert ha)
    exact this Finset.univ
  refine ⟨{
    len := S.card
    chart := fun k => chartAt E2 (pt k)
    chart_mem := fun k => chart_mem_atlas E2 (pt k)
    weight := fun k p => β (pt k) p / tot p
    smooth_weight := fun k p => by
      have hpair : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ (fun q => (β (pt k) q, tot q)) p :=
        (hβ_smooth (pt k) p).prodMk_space (htot_sm p)
      have hdiv : ContDiffAt ℝ ∞ (fun ab : ℝ × ℝ => ab.1 / ab.2) (β (pt k) p, tot p) :=
        contDiffAt_fst.div contDiffAt_snd (htot_pos p).ne'
      exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ × ℝ)) p hdiv.contMDiffAt hpair
    nonneg_weight := fun k p => div_nonneg (hβ_nonneg (pt k) p) (htot_pos p).le
    supp_subset := fun k => (closure_minimal
      (fun p hp => by
        rw [Function.mem_support] at hp
        exact subset_closure
          (Function.mem_support.mpr fun h0 : β (pt k) p = 0 => hp (by rw [h0, zero_div])))
      isClosed_closure).trans (hβ_supp (pt k))
    sum_eq_one := fun p => by
      rw [← Finset.sum_div]; exact div_self (htot_pos p).ne' }⟩

/-- Pointwise bound `|(T* ω_𝒜)(∂_0, ∂_1)| ≤ √(det G)` for every isometric embedding `T`. -/
lemma pullbackTwoForm_abs_le {g : SmoothRiemannianMetric M} {𝒜 : Set (DoubleTangentTriv M)}
    (h𝒜 : IsDiagOrthAtlas g 𝒜) (T : SmoothIsometricEmbedding g)
    {e : OpenPartialHomeomorph M E2} (he : e ∈ atlas E2 M) {y : E2} (hy : y ∈ e.target) :
    |pullbackTwoForm 𝒜 T (e.symm y) (cVec e y 0) (cVec e y 1)| ≤ Real.sqrt (gDet g e y) := by
  set x := e.symm y
  have h00 : 0 < gMat g e y 0 0 := gMat00_pos g he hy
  have hd : 0 < gDet g e y := gDet_pos g he hy
  have hs00 : 0 < Real.sqrt (gMat g e y 0 0) := Real.sqrt_pos.mpr h00
  have hsd : 0 < Real.sqrt (gDet g e y) := Real.sqrt_pos.mpr hd
  -- Orthonormal basis `e₁, e₂` of `(T_x M, g_x)`.
  let e₁ : TangentSpace (𝓡 2) x := (1 / Real.sqrt (gMat g e y 0 0)) • cVec e y 0
  let e₂ : TangentSpace (𝓡 2) x :=
    (-gMat g e y 0 1 / (Real.sqrt (gMat g e y 0 0) * Real.sqrt (gDet g e y))) • cVec e y 0 +
      (Real.sqrt (gMat g e y 0 0) / Real.sqrt (gDet g e y)) • cVec e y 1
  have hsq00 : Real.sqrt (gMat g e y 0 0) ^ 2 = gMat g e y 0 0 := Real.sq_sqrt h00.le
  have hsqd : Real.sqrt (gDet g e y) ^ 2 = gDet g e y := Real.sq_sqrt hd.le
  have he₁ : g.inner x e₁ e₁ = 1 := by
    simp only [e₁, map_smul, LinearMap.smul_apply, smul_eq_mul]
    change 1 / Real.sqrt (gMat g e y 0 0) *
      (1 / Real.sqrt (gMat g e y 0 0) * gMat g e y 0 0) = 1
    field_simp [hs00.ne']; linarith
  have he₂ : g.inner x e₂ e₂ = 1 := by
    simp only [e₂, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    set a := -gMat g e y 0 1 / (Real.sqrt (gMat g e y 0 0) * Real.sqrt (gDet g e y))
    set b := Real.sqrt (gMat g e y 0 0) / Real.sqrt (gDet g e y)
    change a * (a * gMat g e y 0 0 + b * gMat g e y 1 0) +
        b * (a * gMat g e y 0 1 + b * gMat g e y 1 1) = 1
    rw [gMat_symm g e y 1 0]; dsimp only [a, b]
    field_simp [hs00.ne', hsd.ne']
    rw [hsq00, hsqd]; unfold gDet; ring
  obtain ⟨ψ, hψ, hxψ⟩ := h𝒜.2.1 x
  have h1 : |stdSymplectic (ψ.toFun x (T.toFun x e₁)) (ψ.toFun x (T.toFun x e₂))| ≤ 1 := by
    refine stdSymplectic_abs_le _ _ ?_ ?_
    · rw [h𝒜.1 ψ hψ x hxψ, T.isometric, he₁]
    · rw [h𝒜.1 ψ hψ x hxψ, T.isometric, he₂]
  have hexp : stdSymplectic (ψ.toFun x (T.toFun x e₁)) (ψ.toFun x (T.toFun x e₂)) =
      (1 / Real.sqrt (gDet g e y)) *
        stdSymplectic (ψ.toFun x (T.toFun x (cVec e y 0)))
          (ψ.toFun x (T.toFun x (cVec e y 1))) := by
    simp only [e₁, e₂, map_add, map_smul, stdSymplectic, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, inner_add_right, inner_smul_left, inner_smul_right,
      conj_trivial]
    rw [real_inner_comm (ψ.toFun x (T.toFun x (cVec e y 0))).2
      (ψ.toFun x (T.toFun x (cVec e y 0))).1]
    field_simp [hs00.ne', hsd.ne']; ring
  rw [pullbackTwoForm, atlasSymplectic_eq h𝒜 hψ hxψ]
  rw [hexp, abs_mul, abs_of_pos (one_div_pos.mpr hsd), one_div] at h1
  have := mul_le_mul_of_nonneg_left h1 hsd.le
  rwa [← mul_assoc, mul_inv_cancel₀ hsd.ne', one_mul, mul_one] at this

-- Continuous pullback density in every atlas chart.
lemma pullbackTwoForm_continuousOn {g : SmoothRiemannianMetric M} {𝒜 : Set (DoubleTangentTriv M)}
    (h𝒜 : IsDiagOrthAtlas g 𝒜) (T : SmoothIsometricEmbedding g)
    {e : OpenPartialHomeomorph M E2} (he : e ∈ atlas E2 M) :
    ContinuousOn
      (fun y => pullbackTwoForm 𝒜 T (e.symm y) (cVec e y 0) (cVec e y 1)) e.target := by
  intro y hy
  obtain ⟨ψ, hψ, hxψ⟩ := h𝒜.2.1 (e.symm y)
  let W : Set E2 := e.target ∩ e.symm ⁻¹' ψ.baseSet
  have hW_open : IsOpen W :=
    e.continuousOn_invFun.isOpen_inter_preimage e.open_target ψ.isOpen_baseSet
  have hvec : ∀ i : Fin 2,
      ContinuousOn (fun z => ψ.toFun (e.symm z) (T.toFun (e.symm z) (cVec e z i))) W := by
    intro i
    have hw := (T.smooth_in_chart e he i).continuousOn.mono (fun z (hz : z ∈ W) => hz.1)
    have hf0 := (ψ.smooth_fst e he 0).continuousOn
    have hf1 := (ψ.smooth_fst e he 1).continuousOn
    have hs0 := (ψ.smooth_snd e he 0).continuousOn
    have hs1 := (ψ.smooth_snd e he 1).continuousOn
    have hc : ∀ (f : E2 → E2) (_ : ContinuousOn f W) (j : Fin 2),
        ContinuousOn (fun z => (f z).ofLp j) W :=
      fun _ hf j => (contDiff_ofLp j).continuous.comp_continuousOn hf
    refine ((((hc _ hw.fst 0).smul hf0).add ((hc _ hw.fst 1).smul hf1)).add
      (((hc _ hw.snd 0).smul hs0).add ((hc _ hw.snd 1).smul hs1))).congr fun z hz => ?_
    set w := T.toFun (e.symm z) (cVec e z i)
    have hpair : w = (w.1, 0) + (0, w.2) := by simp
    conv_lhs => rw [hpair, map_add, mfderiv_symm_comp_chart' he hz.1 w.1,
      mfderiv_symm_comp_chart' he hz.1 w.2]
    have hp1 : ∀ (a b : ℝ) (v₀ v₁ : TangentSpace (𝓡 2) (e.symm z)),
        (a • v₀ + b • v₁, (0 : TangentSpace (𝓡 2) (e.symm z))) =
          a • (v₀, 0) + b • (v₁, 0) := fun _ _ _ _ => by simp
    have hp2 : ∀ (a b : ℝ) (v₀ v₁ : TangentSpace (𝓡 2) (e.symm z)),
        ((0 : TangentSpace (𝓡 2) (e.symm z)), a • v₀ + b • v₁) =
          a • (0, v₀) + b • (0, v₁) := fun _ _ _ _ => by simp
    rw [hp1, hp2, map_add, map_add, map_smul, map_smul, map_smul, map_smul]; rfl
  have hsymp : ContinuousOn
      (fun z => stdSymplectic (ψ.toFun (e.symm z) (T.toFun (e.symm z) (cVec e z 0)))
        (ψ.toFun (e.symm z) (T.toFun (e.symm z) (cVec e z 1)))) W :=
    ((hvec 0).fst.inner (hvec 1).snd).sub ((hvec 0).snd.inner (hvec 1).fst)
  have hcongr : ContinuousOn
      (fun z => pullbackTwoForm 𝒜 T (e.symm z) (cVec e z 0) (cVec e z 1)) W :=
    hsymp.congr fun z hz => by rw [pullbackTwoForm, atlasSymplectic_eq h𝒜 hψ hz.2]
  exact (hcongr.continuousAt (hW_open.mem_nhds ⟨hy, hxψ⟩)).continuousWithinAt

-- Integrability of `y ↦ weight(e⁻¹ y) * f(y)` on `e.target` for continuous `f` and
-- compactly-supported partition-of-unity weight.
omit [IsManifold (𝓡 2) ∞ M] in
lemma integrableOn_chart_weight [T2Space M] [CompactSpace M] (P : ChartPartitionOfUnity M)
    (k : Fin P.len) {f : E2 → ℝ} (hf : ContinuousOn f (P.chart k).target) :
    IntegrableOn (fun y => P.weight k ((P.chart k).symm y) * f y) (P.chart k).target volume := by
  let e := P.chart k
  let K : Set E2 := e '' tsupport (P.weight k)
  have hK_compact : IsCompact K :=
    (isClosed_tsupport (P.weight k)).isCompact.image_of_continuousOn
      (e.continuousOn.mono (P.supp_subset k))
  have hK_sub : K ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩; exact e.map_source (P.supp_subset k hx)
  have hcont : ContinuousOn (fun y => P.weight k (e.symm y) * f y) e.target :=
    ((P.smooth_weight k).continuous.comp_continuousOn e.continuousOn_invFun).mul hf
  have hintK : IntegrableOn (fun y => P.weight k (e.symm y) * f y) K volume :=
    (hcont.mono hK_sub).integrableOn_compact hK_compact
  refine IntegrableOn.of_forall_sdiff_eq_zero hintK e.open_target.measurableSet ?_
  rintro y ⟨hyt, hyK⟩
  have h0 : P.weight k (e.symm y) = 0 := by
    by_contra hne
    have hmem : e.symm y ∈ tsupport (P.weight k) := subset_tsupport _ hne
    exact hyK ⟨e.symm y, hmem, e.right_inv hyt⟩
  rw [h0, zero_mul]

/-- Exact evaluation: for every compact oriented smooth Riemannian surface `(M, g)` and every
orthonormal `D(O(2) ⊕ O(2))`-atlas `𝒜` of `TM ⊕ TM`, `pullbackIntegralSet g 𝒜` is nonempty and
bounded above, and `surfaceQuantity g 𝒜 = integrateTwoForm M (areaForm g)` (= `Area(M, g)`). -/
lemma surfaceQuantity_eq_area [T2Space M] [CompactSpace M] (horient : IsOrientedSurface M)
    (g : SmoothRiemannianMetric M) {𝒜 : Set (DoubleTangentTriv M)} (h𝒜 : IsDiagOrthAtlas g 𝒜) :
    (pullbackIntegralSet g 𝒜).Nonempty ∧
      BddAbove (pullbackIntegralSet g 𝒜) ∧
      surfaceQuantity g 𝒜 = integrateTwoForm M (areaForm g) := by
  have hneP : Nonempty (ChartPartitionOfUnity M) := exists_chartPartitionOfUnity
  let P : ChartPartitionOfUnity M := Classical.choice hneP
  have hint_eq : ∀ η, integrateTwoForm M η = integrateTwoFormWith P η :=
    fun η => dif_pos hneP
  have harea_nonneg : 0 ≤ integrateTwoFormWith P (areaForm g) := by
    refine Finset.sum_nonneg fun k _ => setIntegral_nonneg (P.chart k).open_target.measurableSet
      fun y hy => mul_nonneg (P.nonneg_weight k _) ?_
    change 0 ≤ areaForm g ((P.chart k).symm y) (cVec (P.chart k) y 0) (cVec (P.chart k) y 1)
    rw [areaForm_basis horient g (P.chart_mem k) hy]
    exact Real.sqrt_nonneg _
  -- Upper bound: `|∫_M T*(ω_𝒜)| ≤ Area(M, g)` for every smooth isometric embedding `T`.
  have hub : ∀ T : SmoothIsometricEmbedding g,
      |integrateTwoForm M (pullbackTwoForm 𝒜 T)| ≤ integrateTwoFormWith P (areaForm g) := by
    intro T
    rw [hint_eq]
    unfold integrateTwoFormWith
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    let e := P.chart k
    have he : e ∈ atlas E2 M := P.chart_mem k
    have hint1 : IntegrableOn
        (fun y => |P.weight k (e.symm y) *
          pullbackTwoForm 𝒜 T (e.symm y) (cVec e y 0) (cVec e y 1)|) e.target volume :=
      (integrableOn_chart_weight P k (pullbackTwoForm_continuousOn h𝒜 T he)).norm
    have hint2 : IntegrableOn
        (fun y => P.weight k (e.symm y) *
          areaForm g (e.symm y) (cVec e y 0) (cVec e y 1)) e.target volume := by
      have hc : ContinuousOn (fun y => areaForm g (e.symm y) (cVec e y 0) (cVec e y 1))
          e.target :=
        ((gDet_smooth g he).continuousOn.sqrt).congr
          fun y hy => areaForm_basis horient g he hy
      exact integrableOn_chart_weight P k hc
    calc |∫ y in e.target, P.weight k (e.symm y) *
            pullbackTwoForm 𝒜 T (e.symm y) (cVec e y 0) (cVec e y 1)|
        ≤ ∫ y in e.target, |P.weight k (e.symm y) *
            pullbackTwoForm 𝒜 T (e.symm y) (cVec e y 0) (cVec e y 1)| := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun y => P.weight k (e.symm y) *
              pullbackTwoForm 𝒜 T (e.symm y) (cVec e y 0) (cVec e y 1))
      _ ≤ ∫ y in e.target, P.weight k (e.symm y) *
            areaForm g (e.symm y) (cVec e y 0) (cVec e y 1) := by
          refine setIntegral_mono_on hint1 hint2 e.open_target.measurableSet fun y hy => ?_
          rw [abs_mul, abs_of_nonneg (P.nonneg_weight k _), areaForm_basis horient g he hy]
          exact mul_le_mul_of_nonneg_left (pullbackTwoForm_abs_le h𝒜 T he hy)
            (P.nonneg_weight k _)
  -- Exact attainment by a `ℂ`-linear smooth isometric embedding `T₀`.
  obtain ⟨T₀, hT₀⟩ := exists_complex_isometricEmbedding horient g h𝒜
  have hpull₀ : ∀ x u v, pullbackTwoForm 𝒜 T₀ x u v = areaForm g x u v := fun x u v => by
    rw [pullbackTwoForm, atlasSymplectic_eq_atlasJ h𝒜, ← hT₀, T₀.isometric,
      surfJ_inner horient g]
  have hatt : |integrateTwoForm M (pullbackTwoForm 𝒜 T₀)| =
      integrateTwoFormWith P (areaForm g) := by
    have heq : pullbackTwoForm 𝒜 T₀ = areaForm g := funext fun x => funext fun u => funext (hpull₀ x u)
    rw [heq, hint_eq, abs_of_nonneg harea_nonneg]
  have hmem : integrateTwoFormWith P (areaForm g) ∈ pullbackIntegralSet g 𝒜 := ⟨T₀, hatt⟩
  have hbdd : BddAbove (pullbackIntegralSet g 𝒜) :=
    ⟨integrateTwoFormWith P (areaForm g), by rintro _ ⟨T, rfl⟩; exact hub T⟩
  refine ⟨⟨_, hmem⟩, hbdd, ?_⟩
  rw [surfaceQuantity, hint_eq]
  exact le_antisymm (csSup_le ⟨_, hmem⟩ (by rintro _ ⟨T, rfl⟩; exact hub T)) (le_csSup hbdd hmem)

end Surface

theorem solution : type_of% @OMA.S_mo_270984.main.{u} := by
  intro M _ _ _ _ _ horient g
  refine ⟨exists_maximalDiagOrthAtlas g, fun 𝒜 h𝒜 => ?_, fun 𝒜₁ 𝒜₂ h𝒜₁ h𝒜₂ => ?_⟩
  · obtain ⟨hne, hbdd, _⟩ := surfaceQuantity_eq_area horient g h𝒜.1
    exact ⟨hne, hbdd⟩
  · rw [(surfaceQuantity_eq_area horient g h𝒜₁.1).2.2,
      (surfaceQuantity_eq_area horient g h𝒜₂.1).2.2]

end MO270984Proof

end

theorem OMA.solution : type_of% @OMA.S_mo_270984.main := MO270984Proof.solution
