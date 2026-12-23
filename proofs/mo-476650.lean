/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @romechenko (upstream commit 1a8270eaada8f279cd15f55c350bc437fb279e26).
Proof from @apullin (PR #186015, commit 3d60d8cc6d4ac42015dbb6beda60bfb55f771421).
Source: https://github.com/apullin/open-math-agents/blob/3d60d8cc6d4ac42015dbb6beda60bfb55f771421/proofs/mo-476650.lean
Changes: added source attribution, normalized line endings, and addressed Lean warnings.
-/

import OMAStatements.S_mo_476650

open Filter Topology
open OMA.S_mo_476650

namespace OMA.Mo476650

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (b : SchauderBasis ℝ X)

theorem basis_ne_zero (n : ℕ) : b n ≠ 0 := b.linearIndependent.ne_zero n

theorem proj_mem_diagonal (s : Finset ℕ) : GeneralSchauderBasis.proj b s ∈ diagonal b := by
  classical
  intro n
  exact ⟨if n ∈ s then 1 else 0, by
    rw [GeneralSchauderBasis.proj_apply_basis_mem]
    split <;> simp_all⟩

theorem hasSum_of_uniform_proj_bound (C : ℝ)
    (hC : ∀ s : Finset ℕ, ‖GeneralSchauderBasis.proj b s‖ ≤ C) (x : X) :
    HasSum (fun n : ℕ => b.coord n x • b n) x := by
  classical
  change Tendsto (fun s : Finset ℕ => ∑ i ∈ s, b.coord i x • b i) atTop (𝓝 x)
  simp_rw [← GeneralSchauderBasis.proj_apply]
  apply Metric.tendsto_atTop.2
  intro ε hε
  have hC0 := (norm_nonneg _).trans (hC ∅)
  have hp : 0 < C + 1 := by positivity
  obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.1 (b.tendsto_proj x) (ε / (C + 1))
    (div_pos hε hp))
  refine ⟨Finset.range n, fun s hs => ?_⟩
  have he : GeneralSchauderBasis.proj b s (b.proj n x) = b.proj n x := by
    let : DecidableEq ℕ := fun a b => Classical.propDecidable (a = b)
    rw [SchauderBasis.proj, GeneralSchauderBasis.proj_comp, Finset.inter_eq_right.mpr hs]
  have he' : GeneralSchauderBasis.proj b s x - x =
      GeneralSchauderBasis.proj b s (x - b.proj n x) + (b.proj n x - x) := by
    rw [map_sub, he, sub_add_sub_cancel]
  have hh : ‖x - b.proj n x‖ < ε / (C + 1) := by
    simpa [dist_eq_norm, norm_sub_rev] using hn n le_rfl
  rw [dist_eq_norm, he']
  calc
    _ ≤ ‖GeneralSchauderBasis.proj b s (x - b.proj n x)‖ + ‖b.proj n x - x‖ := norm_add_le _ _
    _ ≤ C * ‖x - b.proj n x‖ + ‖x - b.proj n x‖ := by
      rw [norm_sub_rev (b.proj n x) x]
      exact add_le_add_left ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hC s) (norm_nonneg _))) _
    _ = ‖x - b.proj n x‖ * (C + 1) := by ring
    _ < ε := (lt_div_iff₀ hp).mp hh

end OMA.Mo476650

open scoped BigOperators
noncomputable section
namespace OMA.Mo476650

private def signB (b : Bool) : ℝ := if b then 1 else -1

private def av (n : ℕ) (f : (Fin n → Bool) → ℝ) : ℝ :=
  (∑ s, f s) / (2 : ℝ)^n

private theorem av_succ (n : ℕ) (f : (Fin (n+1) → Bool) → ℝ) :
    av (n+1) f = av n (fun s => (f (Fin.cons true s) + f (Fin.cons false s)) / 2) := by
  classical
  have hs : (∑ s, f s) = ∑ bs : Bool × (Fin n → Bool), f (Fin.cons bs.1 bs.2) :=
    (Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n+1) => Bool) f).symm
  rw [av, av, hs, Fintype.sum_prod_type, Fintype.sum_bool, pow_succ,
    ← Finset.sum_add_distrib]
  simp only [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  ring

private def rnd {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (x : Fin n → E) (s : Fin n → Bool) : E := ∑ i, signB (s i) • x i

private theorem rnd_cons {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (x : Fin (n+1) → E) (d : Bool) (s : Fin n → Bool) :
    rnd x (Fin.cons d s) = signB d • x 0 + rnd (fun i => x i.succ) s := by
  simp [rnd, Fin.sum_univ_succ]

private theorem av_const (n : ℕ) (r : ℝ) : av n (fun _ => r) = r := by
  simp [av, mul_comm]

private theorem av_add (n : ℕ) (f g : (Fin n → Bool) → ℝ) :
    av n (fun s => f s + g s) = av n f + av n g := by
  simp [av, Finset.sum_add_distrib, add_div]

private theorem av_mul (n : ℕ) (c : ℝ) (f : (Fin n → Bool) → ℝ) :
    av n (fun s => c * f s) = c * av n f := by
  rw [av, av, ← Finset.mul_sum, mul_div_assoc]

private theorem av_mono (n : ℕ) {f g : (Fin n → Bool) → ℝ} (h : ∀ s, f s ≤ g s) :
    av n f ≤ av n g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun s _ => h s)) (by positivity)

private theorem av_bilinear {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (n : ℕ) (x y : Fin n → E) :
    av n (fun s => B (rnd x s) (rnd y s)) = ∑ i, B (x i) (y i) := by
  induction n with
  | zero => simp [av, rnd]
  | succ n ih =>
    rw [av_succ, Fin.sum_univ_succ]
    have he (a b c d : E) : (B (a + b) (c + d) + B (-a + b) (-c + d)) / 2 =
        B a c + B b d := by
      simp only [map_add, map_neg, LinearMap.neg_apply, LinearMap.add_apply]
      ring
    simp only [rnd_cons, signB, ite_true, Bool.false_eq_true, ite_false,
      one_smul, neg_smul, he]
    rw [av_add, av_const, ih]

private theorem av_sq (n : ℕ) (x : Fin n → ℝ) :
    av n (fun s => (rnd x s)^2) = ∑ i, (x i)^2 := by
  simpa only [LinearMap.mul_apply', pow_two] using av_bilinear (LinearMap.mul ℝ ℝ) n x x

private theorem av_four (n : ℕ) (x : Fin n → ℝ) :
    av n (fun s => (rnd x s)^4) ≤ 3 * (∑ i, (x i)^2)^2 := by
  induction n with
  | zero => simp [av, rnd]
  | succ n ih =>
    rw [av_succ, Fin.sum_univ_succ]
    simp only [rnd_cons, signB, ite_true, Bool.false_eq_true, ite_false, one_smul, neg_smul]
    have he (s : Fin n → Bool) :
        ((x 0 + rnd (fun i => x i.succ) s)^4 + (-x 0 + rnd (fun i => x i.succ) s)^4) / 2 =
          (x 0)^4 + (6 * (x 0)^2 * (rnd (fun i => x i.succ) s)^2 +
            (rnd (fun i => x i.succ) s)^4) := by ring
    simp_rw [he]
    rw [av_add, av_const, av_add, av_mul, av_sq]
    specialize ih (fun i => x i.succ)
    nlinarith [sq_nonneg ((x 0)^2)]


private def cut (r : ℝ) : ℝ := if |r| ≤ 8 then r else 0

private theorem cut_bounds (r : ℝ) :
    |cut r| ≤ 8 ∧ (cut r)^2 ≤ r^2 ∧ (r - cut r)^2 ≤ r^4 / 64 := by
  by_cases h : |r| ≤ 8
  · simp [cut, h, show 0 ≤ r^4 / 64 by positivity]
  · simp only [cut, if_neg h, abs_zero, zero_pow, OfNat.ofNat_ne_zero, ne_eq,
      not_false_eq_true, sub_zero]
    have ht : (8 : ℝ)^2 ≤ r^2 := by
      rw [sq_le_sq, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]
      exact (lt_of_not_ge h).le
    refine ⟨by norm_num, sq_nonneg _, ?_⟩
    nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr ht)]

private def scl (n : ℕ) : ℝ := (Real.sqrt ((2 : ℝ)^n))⁻¹

private theorem scl_sq (n : ℕ) : scl n ^ 2 = ((2 : ℝ)^n)⁻¹ := by
  rw [scl, inv_pow, Real.sq_sqrt (by positivity)]

private theorem scl_sum (n : ℕ) (h : (Fin n → Bool) → ℝ) :
    (∑ s, scl n ^ 2 * h s) = av n h := by
  rw [← Finset.mul_sum, scl_sq, av, div_eq_mul_inv, mul_comm]

-- The real Grothendieck estimate, by Rademacher truncation and a finite supremum.
-- See Mike Jury, Why is Grothendieck's inequality true?,
-- https://mike-jury.github.io/blog/grothendiecks-inequality/
private theorem gFin {α : Type} [Fintype α]
    (B : (α → ℝ) →ₗ[ℝ] (α → ℝ) →ₗ[ℝ] ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hB : ∀ x y, |B x y| ≤ M * ‖x‖ * ‖y‖) :
    ∀ (n : ℕ) (x y : Fin n → α → ℝ),
      (∀ t, (∑ i, (x i t)^2) ≤ 1) → (∀ t, (∑ i, (y i t)^2) ≤ 1) →
      |∑ i, B (x i) (y i)| ≤ 128 * M := by
  classical
  let S : Set ℝ := {a | ∃ (n : ℕ) (x y : Fin n → α → ℝ),
    (∀ t, (∑ i, (x i t)^2) ≤ 1) ∧ (∀ t, (∑ i, (y i t)^2) ≤ 1) ∧
    a = |∑ i, B (x i) (y i)|}
  have h0 : 0 ∈ S := ⟨0, fun _ => 0, fun _ => 0, by simp, by simp, by simp⟩
  have hbdd : BddAbove S := by
    use M * Fintype.card α
    rintro r ⟨n, x, y, hx, hy, rfl⟩
    have hsum (z : Fin n → α → ℝ) (hz : ∀ t, (∑ i, (z i t)^2) ≤ 1) :
        (∑ i, ‖z i‖^2) ≤ (Fintype.card α : ℝ) := by
      have hsingle (i : Fin n) : ‖z i‖^2 ≤ ∑ j, (z i j)^2 := by
        have hnn : 0 ≤ ∑ j, (z i j)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        apply (Real.le_sqrt (norm_nonneg _) hnn).mp
        rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
        intro t
        apply (Real.le_sqrt (norm_nonneg _) hnn).mpr
        rw [Real.norm_eq_abs, sq_abs]
        exact Finset.single_le_sum (fun j _ => sq_nonneg (z i j)) (Finset.mem_univ t)
      calc
        _ ≤ ∑ i, ∑ t, (z i t)^2 := Finset.sum_le_sum fun i _ => hsingle i
        _ = ∑ t, ∑ i, (z i t)^2 := Finset.sum_comm
        _ ≤ ∑ _ : α, (1 : ℝ) := Finset.sum_le_sum fun t _ => hz t
        _ = _ := by simp
    calc
      _ ≤ ∑ i, |B (x i) (y i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, M * (‖x i‖^2 + ‖y i‖^2) / 2 := by
        apply Finset.sum_le_sum
        intro i hi
        apply (hB _ _).trans
        have hxy : ‖x i‖ * ‖y i‖ ≤ (‖x i‖^2 + ‖y i‖^2) / 2 := by
          nlinarith [sq_nonneg (‖x i‖ - ‖y i‖)]
        linarith [mul_le_mul_of_nonneg_left hxy hM]
      _ = M * ((∑ i, ‖x i‖^2) + (∑ i, ‖y i‖^2)) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div]
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left
          (add_le_add (hsum x hx) (hsum y hy)) hM
        linarith
  let D := sSup S
  have hD : 0 ≤ D := le_csSup hbdd h0
  have hscaled {ι : Type} [Fintype ι] (x y : ι → α → ℝ) {R T : ℝ}
      (hR : 0 < R) (hT : 0 < T)
      (hx : ∀ t, (∑ i, (x i t)^2) ≤ R^2) (hy : ∀ t, (∑ i, (y i t)^2) ≤ T^2) :
      |∑ i, B (x i) (y i)| ≤ R * T * D := by
    let e := (Fintype.equivFin ι).symm
    let x' (i : Fin (Fintype.card ι)) := R⁻¹ • x (e i)
    let y' (i : Fin (Fintype.card ι)) := T⁻¹ • y (e i)
    have hscale (z : ι → α → ℝ) (A : ℝ) (hA : 0 < A)
        (hz : ∀ t, (∑ i, (z i t)^2) ≤ A^2) (t : α) :
        (∑ i, ((A⁻¹ • z (e i)) t)^2) ≤ 1 := by
      change (∑ i, (A⁻¹ * z (e i) t)^2) ≤ 1
      simp_rw [mul_pow, ← Finset.mul_sum, e.sum_comp (fun i => (z i t)^2)]
      calc
        _ ≤ (A⁻¹)^2 * A^2 := mul_le_mul_of_nonneg_left (hz t) (sq_nonneg _)
        _ = _ := by rw [← mul_pow, inv_mul_cancel₀ hA.ne', one_pow]
    have hp := le_csSup hbdd (show |∑ i, B (x' i) (y' i)| ∈ S from
      ⟨_, x', y', hscale x R hR hx, hscale y T hT hy, rfl⟩)
    have heq : (∑ i, B (x' i) (y' i)) = (R*T)⁻¹ * ∑ i, B (x i) (y i) := by
      rw [Finset.mul_sum, ← e.sum_comp (fun i => (R*T)⁻¹ * B (x i) (y i))]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [x', y', map_smul, LinearMap.smul_apply, smul_eq_mul]
      field_simp
    rw [heq, abs_mul, abs_of_pos (inv_pos.mpr (mul_pos hR hT)), ← div_eq_inv_mul] at hp
    linarith [(div_le_iff₀ (mul_pos hR hT)).mp hp]
  have hImprove : D ≤ 64 * M + (1/4 : ℝ) * D + (1/4 : ℝ) * D := by
    apply csSup_le ⟨0, h0⟩
    rintro r ⟨n, x, y, hx, hy, rfl⟩
    let x' := rnd x
    let y' := rnd y
    let cx (s : Fin n → Bool) (t : α) := cut (x' s t)
    let cy (s : Fin n → Bool) (t : α) := cut (y' s t)
    have hraw (z : Fin n → α → ℝ) (s : Fin n → Bool) (t : α) :
        rnd z s t = rnd (fun i => z i t) s := by simp [rnd]
    have hnorm (z : Fin n → α → ℝ) (s : Fin n → Bool) :
        ‖fun t => cut (rnd z s t)‖ ≤ 8 :=
      (pi_norm_le_iff_of_nonneg (by norm_num)).2
        (fun t => (cut_bounds (rnd z s t)).1)
    have hmoment (z : Fin n → α → ℝ) (hz : ∀ t, (∑ i, (z i t)^2) ≤ 1)
        (t : α) :
        (∑ s, ((scl n) • rnd z s) t ^ 2) ≤ 1 ∧
        (∑ s, (scl n * cut (rnd z s t))^2) ≤ 1 ∧
        (∑ s, (scl n * (rnd z s t - cut (rnd z s t)))^2) ≤ (1/4 : ℝ)^2 := by
      have hsq : av n (fun s => rnd z s t ^ 2) ≤ 1 := by
        simp_rw [hraw, av_sq]
        exact hz t
      have hfour : av n (fun s => rnd z s t ^ 4) ≤ 3 := by
        simp_rw [hraw]
        have hz0 : 0 ≤ ∑ i, (z i t)^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
        have hs : (∑ i, (z i t)^2)^2 ≤ 1 := by nlinarith [hz t]
        exact (av_four _ _).trans (by linarith)
      constructor
      · simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
        rwa [scl_sum]
      · constructor
        · simp only [mul_pow]
          rw [scl_sum]
          exact (av_mono _ (fun s => (cut_bounds (rnd z s t)).2.1)).trans hsq
        · simp only [mul_pow]
          rw [scl_sum]
          calc
            _ ≤ av n (fun s => (1 / 64 : ℝ) * (rnd z s t)^4) := by
              apply av_mono
              intro s
              linarith [(cut_bounds (rnd z s t)).2.2]
            _ ≤ _ := by rw [av_mul]; linarith
    have hX := hmoment x hx
    have hY := hmoment y hy
    have hb1 := hscaled (fun s => scl n • (x' s - cx s)) (fun s => scl n • y' s)
      (show 0 < (1/4 : ℝ) by norm_num) zero_lt_one
      (fun t => (hX t).2.2) (fun t => by rw [one_pow]; exact (hY t).1)
    have hb2 := hscaled (fun s => scl n • cx s) (fun s => scl n • (y' s - cy s))
      zero_lt_one (show 0 < (1/4 : ℝ) by norm_num)
      (fun t => by rw [one_pow]; exact (hX t).2.1) (fun t => (hY t).2.2)
    have hsa (z w : (Fin n → Bool) → α → ℝ) :
        (∑ s, B (scl n • z s) (scl n • w s)) = av n (fun s => B (z s) (w s)) := by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc, ← pow_two]
      exact scl_sum n _
    rw [hsa] at hb1 hb2
    have hb0 : |av n (fun s => B (cx s) (cy s))| ≤ 64 * M := by
      have he (s : Fin n → Bool) : |B (cx s) (cy s)| ≤ 64 * M := by
        apply (hB _ _).trans
        calc
          _ ≤ (M * 8) * 8 := mul_le_mul
            (mul_le_mul_of_nonneg_left (hnorm x s) hM) (hnorm y s)
            (norm_nonneg _) (by positivity)
          _ = _ := by ring
      have hl := av_mono n (fun s => (abs_le.mp (he s)).1)
      have hu := av_mono n (fun s => (abs_le.mp (he s)).2)
      rw [av_const] at hl hu
      exact abs_le.mpr ⟨hl, hu⟩
    rw [← av_bilinear]
    change |av n (fun s => B (x' s) (y' s))| ≤ _
    have hd (s) : B (x' s) (y' s) =
        B (cx s) (cy s) + (B (x' s - cx s) (y' s) + B (cx s) (y' s - cy s)) := by
      simp only [map_sub, LinearMap.sub_apply]; ring
    simp_rw [hd, av_add]
    simp only [mul_one, one_mul] at hb1 hb2
    exact (abs_add_le _ _).trans (by
      have hab := (abs_add_le (av n fun s => B (x' s - cx s) (y' s))
        (av n fun s => B (cx s) (y' s - cy s)))
      linarith)
  intro n x y hx hy
  have hfirst : |∑ i, B (x i) (y i)| ≤ D := le_csSup hbdd
    (show |∑ i, B (x i) (y i)| ∈ S from ⟨n,x,y,hx,hy,rfl⟩)
  linarith


private abbrev LInf := lp (fun _ : ℕ => ℝ) ⊤

private theorem linf_apply (x : LInf) (t : ℕ) : |x t| ≤ ‖x‖ :=
  lp.norm_apply_le_norm (by simp) x t

private theorem linf_bound (x : LInf) {C : ℝ} (h : ∀ t, |x t| ≤ C) :
    ‖x‖ ≤ C := by
  apply (lp.isLUB_norm x).2
  rintro _ ⟨t, rfl⟩
  exact h t

private def average (v : ℕ → LInf) : ℕ → ℕ → LInf
  | 0, k => v k
  | d+1, k => (1/2 : ℝ) • (average v d k + average v d (k + 2^d))

-- These are the dyadic differences of averages, scaled to sum their squared sizes.
private def testing (u v : ℕ → LInf) : ℕ → ℕ → List (LInf × LInf)
  | 0, _ => []
  | d+1, k =>
      (u (k + 2^d), average v d (k + 2^d) - average v d k) ::
      ((testing u v d k ++ testing u v d (k + 2^d)).map
        (fun w => (w.1, Real.sqrt (1/2) • w.2)))

private theorem testing_norm (u v : ℕ → LInf) (R : ℝ) (hu : ∀ j, ‖u j‖ ≤ R)
    (d k : ℕ) : ∀ w ∈ testing u v d k, ‖w.1‖ ≤ R := by
  induction d generalizing k with
  | zero => simp [testing]
  | succ d ih =>
    intro w hw
    rw [testing, List.mem_cons, List.mem_map] at hw
    rcases hw with rfl | ⟨p, hp, rfl⟩
    · exact hu _
    · rcases List.mem_append.mp hp with h | h
      · exact ih _ p h
      · exact ih _ p h

private theorem testing_square (u v : ℕ → LInf) (P : ℝ) (hv : ∀ j, ‖v j‖ ≤ P)
    (d k t : ℕ) :
    ((testing u v d k).map (fun p => (p.2 t)^2)).sum +
      4 * (average v d k t)^2 ≤ 4 * P^2 := by
  induction d generalizing k with
  | zero =>
    have hh := (linf_apply (v k) t).trans (hv k)
    have hp : 0 ≤ P := (abs_nonneg _).trans hh
    simp only [testing, average, List.map_nil, List.sum_nil, zero_add]
    have hs : (v k t)^2 ≤ P^2 := by rwa [sq_le_sq, abs_of_nonneg hp]
    linarith
  | succ d ih =>
    have hl := ih k
    have hr := ih (k + 2^d)
    simp only [testing, average, List.map_cons, List.map_map, List.map_append, List.sum_cons,
      List.sum_append, Function.comp_def, lp.coeFn_sub, Pi.sub_apply,
      lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1/2)]
    rw [List.sum_map_mul_left, List.sum_map_mul_left]
    nlinarith

private theorem average_const (v : ℕ → LInf) (f : LInf →ₗ[ℝ] ℝ) (a : ℝ) (d k : ℕ)
    (h : ∀ j, k ≤ j → j < k + 2^d → f (v j) = a) :
    f (average v d k) = a := by
  induction d generalizing k with
  | zero => simpa [average] using h k le_rfl (by simp)
  | succ d ih =>
    simp only [average, map_smul, map_add, smul_eq_mul]
    have hl := ih k (fun j hj hk => h j hj (by rw [pow_succ]; omega))
    have hr := ih (k + 2^d) (fun j hj hk => h j (by omega) (by rw [pow_succ]; omega))
    rw [hl, hr]
    ring

private theorem testing_value (B : LInf →ₗ[ℝ] LInf →ₗ[ℝ] ℝ) (u v : ℕ → LInf)
    (d k : ℕ) (h : ∀ i j, k ≤ i → i < k + 2^d → k ≤ j → j < k + 2^d →
      B (u i) (v j) = if i ≤ j then 1 else 0) :
    ((testing u v d k).map (fun p => (B p.1 p.2)^2)).sum = d := by
  induction d generalizing k with
  | zero => simp [testing]
  | succ d ih =>
    let c := k + 2^d
    have hL : (B (u c)) (average v d k) = 0 := by
      apply average_const
      intro j hj hj'
      have hc : c < k + 2^(d+1) := by
        dsimp [c]
        rw [pow_succ]
        have hp : 0 < (2 : ℕ)^d := by positivity
        omega
      rw [h c j (by dsimp [c]; omega) hc hj (hj'.trans hc), if_neg (by omega)]
    have hR : (B (u c)) (average v d c) = 1 := by
      apply average_const
      intro j hj hj'
      rw [h c j (by dsimp [c]; omega) (by dsimp [c] at *; rw [pow_succ] at *; omega)
        (by dsimp [c] at *; omega) (by dsimp [c] at *; rw [pow_succ] at *; omega), if_pos hj]
    have hleft := ih k (fun i j hi hi' hj hj' =>
      h i j hi (by rw [pow_succ]; omega) hj (by rw [pow_succ]; omega))
    have hright := ih c (fun i j hi hi' hj hj' =>
      h i j (by dsimp [c] at *; omega) (by dsimp [c] at *; rw [pow_succ] at *; omega)
        (by dsimp [c] at *; omega) (by dsimp [c] at *; rw [pow_succ] at *; omega))
    change ((testing u v (d+1) k).map (fun p => (B p.1 p.2)^2)).sum = ((d+1 : ℕ) : ℝ)
    simp only [testing, List.map_cons, List.map_map, List.map_append, List.sum_cons,
      List.sum_append, Function.comp_def, map_sub, map_smul, smul_eq_mul, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1/2), c, hL, hR]
    dsimp [c] at hL hR hright
    rw [List.sum_map_mul_left, List.sum_map_mul_left, hleft, hright]
    push_cast
    ring

private theorem triangle_depth_bound
    (B : LInf →ₗ[ℝ] LInf →ₗ[ℝ] ℝ) (D R P : ℝ)
    (hSq : ∀ (n : ℕ) (x y : Fin n → LInf),
      (∀ i, ‖x i‖ ≤ R) → (∀ t, (∑ i, (y i t)^2) ≤ 4*P^2) →
      (∑ i, (B (x i) (y i))^2) ≤ D)
    (u v : ℕ → LInf) (hu : ∀ j, ‖u j‖ ≤ R) (hv : ∀ j, ‖v j‖ ≤ P)
    (d : ℕ) (h : ∀ i j, i < 2^d → j < 2^d → B (u i) (v j) = if i ≤ j then 1 else 0) :
    (d : ℝ) ≤ D := by
  let l := testing u v d 0
  have heq (f : LInf × LInf → ℝ) :
      (∑ i : Fin l.length, f (l.get i)) = (l.map f).sum := by
    rw [← List.sum_ofFn]
    exact congrArg List.sum (List.ofFn_getElem_eq_map l f)
  have H := hSq l.length (fun i => (l.get i).1) (fun i => (l.get i).2)
    (fun i => testing_norm u v R hu d 0 _ (List.get_mem _ _))
    (fun t => by
      rw [heq (fun p => (p.2 t)^2)]
      linarith [testing_square u v P hv d 0 t, mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
        (sq_nonneg (average v d 0 t))])
  rw [heq (fun p => (B p.1 p.2)^2)] at H
  rw [testing_value B u v d 0 (fun i j _ hi _ hj => h i j (by simpa using hi) (by simpa using hj))] at H
  exact H


private def pullLP {α : Type} [Fintype α] (q : ℕ → α) : (α → ℝ) →ₗ[ℝ] LInf where
  toFun f := ⟨fun t => f (q t), memℓp_infty ⟨‖f‖, by
    rintro _ ⟨t, rfl⟩
    exact norm_le_pi_norm f (q t)⟩⟩
  map_add' f g := by ext t; rfl
  map_smul' a f := by ext t; rfl

private theorem pullLP_norm {α : Type} [Fintype α] (q : ℕ → α) (f : α → ℝ) :
    ‖pullLP q f‖ ≤ ‖f‖ :=
  linf_bound _ (fun t => norm_le_pi_norm f (q t))

private theorem abs_coord_of_square {n : ℕ} (f : Fin n → ℝ)
    (h : (∑ i, (f i)^2) ≤ 1) (i : Fin n) : |f i| ≤ 1 := by
  have hi := (Finset.single_le_sum (fun j _ => sq_nonneg (f j)) (Finset.mem_univ i)).trans h
  nlinarith [sq_abs (f i), abs_nonneg (f i)]

private theorem gLpUnit (B : LInf →ₗ[ℝ] LInf →ₗ[ℝ] ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hB : ∀ u v, |B u v| ≤ M*‖u‖*‖v‖)
    (n : ℕ) (x y : Fin n → LInf) (hx : ∀ t, (∑ i, (x i t)^2) ≤ 1)
    (hy : ∀ t, (∑ i, (y i t)^2) ≤ 1) :
    |∑ i, B (x i) (y i)| ≤ 128*M := by
  classical
  apply le_of_forall_pos_le_add
  intro δ hδ
  let ε := δ / (2 * M * n + 1)
  have hε : 0 < ε := div_pos hδ (by positivity)
  let f (t : ℕ) : (Fin n → ℝ) × (Fin n → ℝ) := (fun i => x i t, fun i => y i t)
  have hf : TotallyBounded (Set.range f) := by
    apply (isCompact_closedBall (0 : (Fin n → ℝ) × (Fin n → ℝ)) 1).totallyBounded.subset
    rintro _ ⟨t, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    exact ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2
      (abs_coord_of_square (fun i => x i t) (hx t)),
      (pi_norm_le_iff_of_nonneg zero_le_one).2
      (abs_coord_of_square (fun i => y i t) (hy t))⟩
  obtain ⟨s, hss, hs, hcov⟩ := Metric.finite_approx_of_totallyBounded hf ε hε
  let : Fintype s := hs.fintype
  have hnear (t : ℕ) : ∃ a : s, dist (f t) a.1 < ε := by
    have h := hcov (Set.mem_range_self t)
    simpa only [Set.mem_iUnion, Metric.mem_ball, Subtype.exists] using h
  choose q hq using hnear
  let L := pullLP q
  let B' : (s → ℝ) →ₗ[ℝ] (s → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun a b => B (L a) (L b))
      (by intro a a' b; simp) (by intro a r b; simp)
      (by intro a b b'; simp) (by intro a b r; simp)
  let x' (i : Fin n) (a : s) := a.1.1 i
  let y' (i : Fin n) (a : s) := a.1.2 i
  have hcoords (a : s) : (∑ i, (x' i a)^2) ≤ 1 ∧ (∑ i, (y' i a)^2) ≤ 1 := by
    obtain ⟨t, ht⟩ := hss a.2
    have H : a.1 = f t := ht.symm
    simpa only [x', y', H, f] using And.intro (hx t) (hy t)
  have hg := gFin B' M hM (fun a b => (hB _ _).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (pullLP_norm q a) hM) (pullLP_norm q b)
      (norm_nonneg _) (by positivity))) n x' y'
      (fun a => (hcoords a).1) (fun a => (hcoords a).2)
  change |∑ i, B (L (x' i)) (L (y' i))| ≤ _ at hg
  have hX (i : Fin n) : ‖x i - L (x' i)‖ ≤ ε := by
    apply linf_bound
    intro t
    have h := hq t
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm] at h
    exact ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).1 le_rfl i).trans h.1.le
  have hY (i : Fin n) : ‖y i - L (y' i)‖ ≤ ε := by
    apply linf_bound
    intro t
    have h := hq t
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm] at h
    rw [dist_eq_norm] at h
    exact ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).1 le_rfl i).trans h.2.le
  have herr (i : Fin n) : |B (x i) (y i) - B (L (x' i)) (L (y' i))| ≤ 2*M*ε := by
    have he : B (x i) (y i) - B (L (x' i)) (L (y' i)) =
        B (x i - L (x' i)) (y i) + B (L (x' i)) (y i - L (y' i)) := by
      simp only [map_sub, LinearMap.sub_apply]; ring
    rw [he]
    have hyn : ‖y i‖ ≤ 1 :=
      linf_bound _ fun t => abs_coord_of_square (fun j => y j t) (hy t) i
    have hxn : ‖L (x' i)‖ ≤ 1 :=
      linf_bound _ fun t => abs_coord_of_square (fun j => x' j (q t)) (hcoords (q t)).1 i
    have h1 := (hB _ _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (hX i) hM) hyn (norm_nonneg _) (by positivity))
    have h2 := (hB _ _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hxn hM) (hY i) (norm_nonneg _) (by positivity))
    exact (abs_add_le _ _).trans (by linarith)
  have hsum : |(∑ i, B (x i) (y i)) - ∑ i, B (L (x' i)) (L (y' i))| ≤ δ := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i, |B (x i) (y i) - B (L (x' i)) (L (y' i))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin n, 2*M*ε := Finset.sum_le_sum (fun i _ => herr i)
      _ = (2 * M * n) * ε := by simp; ring
      _ ≤ δ := by
        have he : (2 * M * n + 1) * ε = δ := by
          dsimp [ε]
          field_simp
        linarith [hε.le]
  have := abs_add_le ((∑ i, B (x i) (y i)) - ∑ i, B (L (x' i)) (L (y' i)))
    (∑ i, B (L (x' i)) (L (y' i)))
  rw [sub_add_cancel] at this
  linarith

private theorem gLp (B : LInf →ₗ[ℝ] LInf →ₗ[ℝ] ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hB : ∀ u v, |B u v| ≤ M*‖u‖*‖v‖)
    {ι : Type} [Fintype ι] (x y : ι → LInf) {R P : ℝ}
    (hR : 0 < R) (hP : 0 < P)
    (hx : ∀ t, (∑ i, (x i t)^2) ≤ R^2)
    (hy : ∀ t, (∑ i, (y i t)^2) ≤ P^2) :
    (∑ i, |B (x i) (y i)|) ≤ 128 * M * R * P := by
  let e := (Fintype.equivFin ι).symm
  let s (i : Fin (Fintype.card ι)) : ℝ := if 0 ≤ B (x (e i)) (y (e i)) then 1 else -1
  have hs (i) : (s i)^2 = 1 := by dsimp [s]; split <;> norm_num
  have hsa (i) : s i * B (x (e i)) (y (e i)) = |B (x (e i)) (y (e i))| := by
    dsimp [s]
    split <;> rename_i h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (lt_of_not_ge h)]
  let x' (i) := (R⁻¹ * s i) • x (e i)
  let y' (i) := P⁻¹ • y (e i)
  have hx' (t : ℕ) : (∑ i, (x' i t)^2) ≤ 1 := by
    change (∑ i, ((R⁻¹ * s i) * x (e i) t)^2) ≤ 1
    simp_rw [mul_pow, hs, mul_one, ← Finset.mul_sum, e.sum_comp (fun i => (x i t)^2)]
    calc
      _ ≤ (R⁻¹)^2 * R^2 := mul_le_mul_of_nonneg_left (hx t) (sq_nonneg _)
      _ = _ := by rw [← mul_pow, inv_mul_cancel₀ hR.ne', one_pow]
  have hy' (t : ℕ) : (∑ i, (y' i t)^2) ≤ 1 := by
    change (∑ i, (P⁻¹ * y (e i) t)^2) ≤ 1
    simp_rw [mul_pow, ← Finset.mul_sum, e.sum_comp (fun i => (y i t)^2)]
    calc
      _ ≤ (P⁻¹)^2 * P^2 := mul_le_mul_of_nonneg_left (hy t) (sq_nonneg _)
      _ = _ := by rw [← mul_pow, inv_mul_cancel₀ hP.ne', one_pow]
  have H := (le_abs_self _).trans (gLpUnit B M hM hB _ x' y' hx' hy')
  have heq : (∑ i, B (x' i) (y' i)) = (R * P)⁻¹ * ∑ i, |B (x i) (y i)| := by
    rw [Finset.mul_sum, ← e.sum_comp (fun i => (R * P)⁻¹ * |B (x i) (y i)|)]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [x', y', map_smul, LinearMap.smul_apply, smul_eq_mul, ← hsa i]
    field_simp
  rw [heq, ← div_eq_inv_mul] at H
  have := (div_le_iff₀ (mul_pos hR hP)).mp H
  linarith

private theorem gLpSq (B : LInf →ₗ[ℝ] LInf →ₗ[ℝ] ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hB : ∀ u v, |B u v| ≤ M*‖u‖*‖v‖)
    (n : ℕ) (u v : Fin n → LInf) (R P : ℝ) (hR : 0 < R) (hP : 0 < P)
    (hu : ∀ i, ‖u i‖ ≤ R) (hv : ∀ t, (∑ i, (v i t)^2) ≤ P^2) :
    (∑ i, (B (u i) (v i))^2) ≤ (128*M*R*P)^2 := by
  let S := ∑ i, (B (u i) (v i))^2
  have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  rcases hS.eq_or_lt with hzero | hpos
  · change S ≤ _
    rw [← hzero]
    positivity
  let w (i : Fin n) := B (u i) (v i) • u i
  have hw (t : ℕ) : (∑ i, (w i t)^2) ≤ (R * Real.sqrt S)^2 := by
    change (∑ i, (B (u i) (v i) * u i t)^2) ≤ _
    rw [mul_pow, Real.sq_sqrt hS]
    calc
      _ ≤ ∑ i, R^2 * (B (u i) (v i))^2 := by
        apply Finset.sum_le_sum
        intro i hi
        have ha : (u i t)^2 ≤ R^2 := by
          rw [sq_le_sq, abs_of_pos hR]
          exact (linf_apply _ _).trans (hu i)
        rw [mul_pow, mul_comm]
        exact mul_le_mul_of_nonneg_right ha (sq_nonneg _)
      _ = _ := (Finset.mul_sum ..).symm
  have H := gLp B M hM hB w v (mul_pos hR (Real.sqrt_pos.2 hpos)) hP hw hv
  have hBw (i) : |B (w i) (v i)| = (B (u i) (v i))^2 := by
    have he : B (w i) (v i) = (B (u i) (v i))^2 := by
      simp only [w, map_smul, LinearMap.smul_apply, smul_eq_mul, pow_two]
    rw [he, abs_of_nonneg (sq_nonneg _)]
  simp_rw [hBw] at H
  change S ≤ _ at H
  have hh : Real.sqrt S ≤ 128*M*R*P := by
    have ht := Real.sq_sqrt hS
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.2 hpos)
    calc
      _ = S := by rw [← pow_two, ht]
      _ ≤ _ := H.trans_eq (by ring)
  calc
    S = (Real.sqrt S)^2 := (Real.sq_sqrt hS).symm
    _ ≤ _ := by gcongr

private theorem uniform_of_triangular
    (a c : ℕ → LInf) (B : ℕ → LInf →ₗ[ℝ] LInf →ₗ[ℝ] ℝ)
    (M L P : ℝ) (hM : 0 < M) (hL : 0 < L) (hP : 0 < P)
    (ha : ∀ i, ‖a i‖ ≤ L) (hc : ∀ i, ‖c i‖ ≤ P)
    (hb : ∀ t x y, |B t x y| ≤ M*‖x‖*‖y‖)
    (hid : ∀ t i, B t (a i) (a i) = a i t)
    (htri : ∀ t i j, B t (a i) (c j) = if i ≤ j then a i t else 0) :
    ∃ C : ℝ, ∀ s : Finset ℕ, ‖∑ i ∈ s, a i‖ ≤ C := by
  classical
  let δ : ℝ := (256*M)⁻¹
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let R := L / δ
  have hR : 0 < R := div_pos hL hδ
  let D := (128*M*R*(2*P))^2
  obtain ⟨d, hd⟩ := exists_nat_gt D
  -- Each coordinate can see only a bounded number of large singleton projections.
  have hcard (s : Finset ℕ) (t : ℕ) : (s.filter (fun i => δ ≤ |a i t|)).card ≤ 2^d := by
    by_contra! hn
    obtain ⟨w, hw, hsize⟩ := Finset.exists_subset_card_eq hn.le
    let g := w.orderEmbOfFin hsize
    have hg (i : Fin (2^d)) : δ ≤ |a (g i) t| :=
      (Finset.mem_filter.mp (hw (Finset.orderEmbOfFin_mem w hsize i))).2
    let u (i : ℕ) : LInf := if hi : i < 2^d then (a (g ⟨i,hi⟩) t)⁻¹ • a (g ⟨i,hi⟩) else 0
    let v (i : ℕ) : LInf := if hi : i < 2^d then c (g ⟨i,hi⟩) else 0
    have hu (i : ℕ) : ‖u i‖ ≤ R := by
      dsimp [u]
      split <;> rename_i hi
      · rw [norm_smul, Real.norm_eq_abs, abs_inv, ← div_eq_inv_mul]
        exact (div_le_div_of_nonneg_right (ha _) (abs_nonneg _)).trans
          (div_le_div_of_nonneg_left hL.le hδ (hg ⟨i,hi⟩))
      · simp [hR.le]
    have hv (i : ℕ) : ‖v i‖ ≤ P := by
      dsimp [v]
      split
      · exact hc _
      · simp [hP.le]
    have ht (i j : ℕ) (hi : i < 2^d) (hj : j < 2^d) :
        B t (u i) (v j) = if i ≤ j then 1 else 0 := by
      have hle : g ⟨i,hi⟩ ≤ g ⟨j,hj⟩ ↔ i ≤ j := g.le_iff_le
      have hnz : a (g ⟨i,hi⟩) t ≠ 0 := abs_pos.mp (hδ.trans_le (hg ⟨i,hi⟩))
      simp only [u, v, dif_pos hi, dif_pos hj, map_smul, LinearMap.smul_apply,
        smul_eq_mul, htri, hle]
      split
      · exact inv_mul_cancel₀ hnz
      · simp
    have hsquare (n : ℕ) (x y : Fin n → LInf) (hx : ∀ i, ‖x i‖ ≤ R)
        (hy : ∀ t, (∑ i, (y i t)^2) ≤ 4*P^2) :
        (∑ i, (B t (x i) (y i))^2) ≤ D := by
      apply gLpSq (B t) M hM.le (hb t) n x y R (2*P) hR (by positivity) hx
      intro t
      simpa only [mul_pow, show (2:ℝ)^2 = 4 by norm_num] using hy t
    exact (not_le_of_gt hd) (triangle_depth_bound (B t) D R P hsquare u v hu hv d ht)
  -- Small coordinates contribute at most half of the eventual variation bound.
  let K : ℝ := L^2 * ((2 : ℕ)^d : ℝ)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨2*(128*M)*K, fun s => ?_⟩
  let S (t : ℕ) := ∑ i ∈ s, |a i t|
  have hbound : BddAbove (Set.range S) := by
    refine ⟨∑ _i ∈ s, L, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact Finset.sum_le_sum fun i _ => (linf_apply _ _).trans (ha i)
  let U := sSup (Set.range S)
  have hU (t : ℕ) : S t ≤ U := le_csSup hbound (Set.mem_range_self t)
  have hU0 : 0 ≤ U := (Finset.sum_nonneg (fun _ _ => abs_nonneg _)).trans (hU 0)
  have hδUK : 0 < δ * U + K := by positivity
  have hsquare (t : ℕ) : (∑ i ∈ s, (a i t)^2) ≤ δ*U + K := by
    let bad := s.filter (fun i => δ ≤ |a i t|)
    have hsq (i : ℕ) : (a i t)^2 ≤ δ * |a i t| + if δ ≤ |a i t| then L^2 else 0 := by
      rw [← sq_abs]
      split <;> rename_i h
      · have h1 : (|a i t|)^2 ≤ L^2 := by
          rw [sq_le_sq, abs_abs, abs_of_pos hL]
          exact (linf_apply _ _).trans (ha i)
        linarith [mul_nonneg hδ.le (abs_nonneg (a i t))]
      · rw [add_zero, pow_two]
        exact mul_le_mul_of_nonneg_right (lt_of_not_ge h).le (abs_nonneg _)
    have hb' : (∑ i ∈ s, if δ ≤ |a i t| then L^2 else 0) ≤ K := by
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul]
      have hcast : ((s.filter (fun i => δ ≤ |a i t|)).card : ℝ) ≤ ((2 : ℕ)^d : ℝ) := by
        exact_mod_cast hcard s t
      exact (mul_le_mul_of_nonneg_right hcast (sq_nonneg L)).trans_eq (mul_comm _ _)
    calc
      _ ≤ ∑ i ∈ s, (δ * |a i t| + (if δ ≤ |a i t| then L^2 else 0)) :=
        Finset.sum_le_sum fun i _ => hsq i
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        exact add_le_add (mul_le_mul_of_nonneg_left (hU t) hδ.le) hb'
  have hmain (t : ℕ) : S t ≤ 128*M*(δ*U+K) := by
    let Q := Real.sqrt (δ*U+K)
    have hQ : 0 < Q := Real.sqrt_pos.2 hδUK
    have hq : Q^2 = δ*U+K := Real.sq_sqrt hδUK.le
    have hsum (j : ℕ) : (∑ i : s, (a i j)^2) ≤ Q^2 := by
      rw [hq, Finset.sum_coe_sort s (fun i : ℕ => (a i j)^2)]
      exact hsquare j
    have H := gLp (B t) M hM.le (hb t) (fun i : s => a i) (fun i : s => a i) hQ hQ hsum hsum
    simp_rw [hid] at H
    rw [Finset.sum_coe_sort s (fun i : ℕ => |a i t|)] at H
    calc
      S t ≤ 128*M*Q*Q := H
      _ = 128*M*(δ*U+K) := by rw [← hq]; ring
  have hU' : U ≤ 128*M*(δ*U+K) :=
    csSup_le (Set.range_nonempty S) (Set.forall_mem_range.mpr hmain)
  have hprod : 128*M*δ = 1/2 := by
    dsimp [δ]
    field_simp
    ring
  have hUb : U ≤ 2*(128*M)*K := by
    rw [mul_add, ← mul_assoc, hprod] at hU'
    linarith
  apply linf_bound
  intro t
  change |lp.evalₗ (𝕜 := ℝ) (fun _ : ℕ => ℝ) ⊤ t (∑ i ∈ s, a i)| ≤ _
  rw [map_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((hU t).trans hUb)

section Application

open OMA.S_mo_476650

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (b : SchauderBasis ℝ X)

private def dProj (s : Finset ℕ) : diagonal b :=
  ⟨GeneralSchauderBasis.proj b s, proj_mem_diagonal b s⟩

private theorem dProj_sum (s : Finset ℕ) : (∑ i ∈ s, dProj b {i}) = dProj b s := by
  apply Subtype.ext
  change (diagonal b).subtype (∑ i ∈ s, dProj b {i}) = _
  rw [map_sum]
  ext x
  simp [dProj, _root_.sum_apply]

private theorem dProj_diff (i : ℕ) :
    dProj b {i} = dProj b (Finset.range (i+1)) - dProj b (Finset.range i) := by
  have h := dProj_sum b (Finset.range (i+1))
  rw [Finset.sum_range_succ, dProj_sum b (Finset.range i)] at h
  rw [← h]
  abel

private def dProd (a c : diagonal b) : diagonal b :=
  ⟨a.1.comp c.1, by
    intro i
    obtain ⟨x, hx⟩ := a.2 i
    obtain ⟨y, hy⟩ := c.2 i
    exact ⟨y*x, by rw [ContinuousLinearMap.comp_apply, hy, map_smul, hx, mul_smul]⟩⟩

private theorem dProd_proj (s t : Finset ℕ) :
    dProd b (dProj b s) (dProj b t) = dProj b (s ∩ t) := by
  apply Subtype.ext
  ext x
  change GeneralSchauderBasis.proj b s (GeneralSchauderBasis.proj b t x) =
    GeneralSchauderBasis.proj b (s ∩ t) x
  convert GeneralSchauderBasis.proj_comp b s t x using 3 ; (ext i; simp)

private theorem dProd_zero_proj : dProj b ∅ = 0 := by
  apply Subtype.ext
  exact GeneralSchauderBasis.proj_empty b

private theorem dProd_bound (a c : diagonal b) : ‖dProd b a c‖ ≤ ‖a‖ * ‖c‖ :=
  a.1.opNorm_comp_le c.1

private theorem dProd_add_left (a a' c : diagonal b) :
    dProd b (a+a') c = dProd b a c + dProd b a' c := by
  apply Subtype.ext
  exact ContinuousLinearMap.add_comp a.1 a'.1 c.1

private theorem dProd_add_right (a c c' : diagonal b) :
    dProd b a (c+c') = dProd b a c + dProd b a c' := by
  apply Subtype.ext
  exact ContinuousLinearMap.comp_add a.1 c.1 c'.1

private theorem dProd_smul_left (r : ℝ) (a c : diagonal b) :
    dProd b (r • a) c = r • dProd b a c := by
  apply Subtype.ext
  exact ContinuousLinearMap.smul_comp r a.1 c.1

private theorem dProd_smul_right (r : ℝ) (a c : diagonal b) :
    dProd b a (r • c) = r • dProd b a c := by
  apply Subtype.ext
  ext x
  simp [dProd]

private def transported (e : diagonal b ≃L[ℝ] LInf) (t : ℕ) :
    LInf →ₗ[ℝ] LInf →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => e (dProd b (e.symm x) (e.symm y)) t)
    (by intro x z y; simp [dProd_add_left])
    (by intro r x y; simp [dProd_smul_left])
    (by intro x y z; simp [dProd_add_right])
    (by intro r x y; simp [dProd_smul_right])

private theorem transported_eval (e : diagonal b ≃L[ℝ] LInf) (t : ℕ) (a c : diagonal b) :
    transported b e t (e a) (e c) = e (dProd b a c) t := by
  simp [transported]

set_option maxHeartbeats 1200000 in
private theorem projected_bound [CompleteSpace X] (e : diagonal b ≃L[ℝ] LInf) :
    ∃ C : ℝ, ∀ s : Finset ℕ, ‖GeneralSchauderBasis.proj b s‖ ≤ C := by
  classical
  obtain ⟨K, hK⟩ := b.exists_norm_proj_le
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  obtain ⟨N, hN, hNe⟩ := ContinuousLinearMap.bound
    (σ₁₂ := RingHom.id ℝ) (E := diagonal b) (F := lp (fun _ : ℕ => ℝ) ⊤) e.toContinuousLinearMap
  obtain ⟨N', hN', hNe'⟩ := ContinuousLinearMap.bound
    (σ₁₂ := RingHom.id ℝ) (E := lp (fun _ : ℕ => ℝ) ⊤) (F := diagonal b) e.symm.toContinuousLinearMap
  let P := N*K+1
  have hP : 0 < P := by dsimp [P]; positivity
  let M := N*(N')^2 + 1
  have hM : 0 < M := by dsimp [M]; positivity
  let a (i : ℕ) := e (dProj b {i})
  let c (i : ℕ) := e (dProj b (Finset.range (i+1)))
  have hnorm (i : ℕ) : ‖e (dProj b (Finset.range i))‖ ≤ P := by
    have h : ‖dProj b (Finset.range i)‖ ≤ K := hK i
    calc
      _ ≤ N * ‖dProj b (Finset.range i)‖ := hNe _
      _ ≤ N*K := mul_le_mul_of_nonneg_left h hN.le
      _ ≤ _ := by dsimp [P]; linarith
  have ha (i : ℕ) : ‖a i‖ ≤ 2*P := by
    dsimp [a]
    rw [dProj_diff, map_sub]
    exact (norm_sub_le _ _).trans (by linarith [hnorm (i+1), hnorm i])
  have hc (i : ℕ) : ‖c i‖ ≤ P := hnorm (i+1)
  have hB (t : ℕ) (x y : LInf) : |transported b e t x y| ≤ M*‖x‖*‖y‖ := by
    let u := e.symm x
    let v := e.symm y
    have hu : ‖u‖ ≤ N' * ‖x‖ := hNe' x
    have hv : ‖v‖ ≤ N' * ‖y‖ := hNe' y
    change |e (dProd b u v) t| ≤ _
    calc
      _ ≤ ‖e (dProd b u v)‖ := linf_apply _ _
      _ ≤ N * ‖dProd b u v‖ := hNe _
      _ ≤ N * (‖u‖*‖v‖) := mul_le_mul_of_nonneg_left (dProd_bound b u v) hN.le
      _ ≤ N * ((N'*‖x‖)*(N'*‖y‖)) := by gcongr
      _ = (N*(N')^2)*‖x‖*‖y‖ := by ring
      _ ≤ _ := by
        have hh : N * (N')^2 ≤ M := by dsimp [M]; linarith
        gcongr
  have hi (t i : ℕ) : transported b e t (a i) (a i) = a i t := by
    simp only [a, transported_eval, dProd_proj, Finset.inter_self]
  have ht (t i j : ℕ) :
      transported b e t (a i) (c j) = if i ≤ j then a i t else 0 := by
    simp only [a, c, transported_eval, dProd_proj]
    by_cases h : i ≤ j
    · have h' : ({i} : Finset ℕ) ∩ Finset.range (j+1) = {i} := by
        apply Finset.inter_eq_left.mpr
        intro k hk
        simp only [Finset.mem_singleton] at hk
        subst k
        exact Finset.mem_range.mpr (by omega)
      rw [h', if_pos h]
    · have h' : ({i} : Finset ℕ) ∩ Finset.range (j+1) = ∅ := by
        apply Finset.disjoint_iff_inter_eq_empty.mp
        rw [Finset.disjoint_singleton_left]
        simp only [Finset.mem_range]
        omega
      simp [h', h, dProd_zero_proj]
  obtain ⟨C, hC⟩ := uniform_of_triangular a c (transported b e) M (2*P) P
    hM (by positivity) hP ha hc hB hi ht
  refine ⟨N'*C, fun s => ?_⟩
  have hs : ‖e (dProj b s)‖ ≤ C := by
    rw [← dProj_sum b s, map_sum]
    exact hC s
  change ‖dProj b s‖ ≤ _
  calc
    _ = ‖e.symm (e (dProj b s))‖ := by rw [e.symm_apply_apply]
    _ ≤ N' * ‖e (dProj b s)‖ := hNe' _
    _ ≤ _ := mul_le_mul_of_nonneg_left hs hN'.le

end Application
end OMA.Mo476650

-- Problem: mo-476650
-- Credit: @apullin

theorem OMA.solution : type_of% @OMA.S_mo_476650.main := by
  intro X _ _ _ b he x
  obtain ⟨e⟩ := he
  obtain ⟨C, hC⟩ := OMA.Mo476650.projected_bound b e
  exact OMA.Mo476650.hasSum_of_uniform_proj_bound b C hC x
