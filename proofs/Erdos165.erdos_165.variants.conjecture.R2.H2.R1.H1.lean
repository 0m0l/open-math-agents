import OMAReductions.R_Erdos165_erdos_165_variants_conjecture_R2_H2_R1
import Mathlib

-- Adapted from the Apache-2.0 open batch PR #183459 by NOELOO6.

/-!
# Proof of `Erdos165.erdos_165.variants.conjecture.R2.H2.R1.H1`

Shearer average-degree bound for triangle-free graphs on `Fin n`:
if `d >= 2` and `2 * |E(G)| <= n * d`, then there is an independent set `S`
with `n * (log d - 1) <= |S| * d`.

The core Shearer integral machinery and `shearer_indep` induction are adapted
under Apache-2.0 from `proofs/Erdos165.erdos_165.variants.upper.lean`
(credit: @TheWaler, lefttosolve2/open-math-agents), and specialized here to
`OMA.R_Erdos165_erdos_165_variants_conjecture_R2_H2_R1.H1`.
-/

-- Credit: @NOELOO6 (Shearer induction adapted from @TheWaler in Erdos165.erdos_165.variants.upper, Apache-2.0)

namespace Erdos165UpperProof

open Filter MeasureTheory

open scoped Classical

private noncomputable def shearerF (d : ℝ) : ℝ :=
  if d = 0 then 1 else ∫ t in (0 : ℝ)..1, (1 - t) / (1 - t + d * t)

private noncomputable def shearerP (d : ℝ) : ℝ :=
  -∫ t in (0 : ℝ)..1, t * (1 - t) / (1 - t + d * t) ^ 2

private lemma denom_pos {d t : ℝ} (hd : 0 < d) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < 1 - t + d * t := by
  by_cases h1 : t = 1
  · subst h1
    linarith
  · have hlt : t < 1 := lt_of_le_of_ne ht.2 h1
    have hdt : 0 ≤ d * t := mul_nonneg hd.le ht.1
    linarith

private lemma denom_ne_zero {d t : ℝ} (hd : 0 < d) (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
    1 - t + d * t ≠ 0 := by
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
  exact (denom_pos hd ht).ne'

private lemma shearerF_integrable {d : ℝ} (hd : 0 < d) :
    IntervalIntegrable (fun t : ℝ => (1 - t) / (1 - t + d * t)) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  refine ContinuousOn.div (continuous_const.sub continuous_id).continuousOn ?_ (fun t ht =>
    denom_ne_zero hd ht)
  exact ((continuous_const.sub continuous_id).add (continuous_const.mul continuous_id)).continuousOn

private lemma shearerP_integrable {d : ℝ} (hd : 0 < d) :
    IntervalIntegrable (fun t : ℝ => t * (1 - t) / (1 - t + d * t) ^ 2) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  refine ContinuousOn.div (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn ?_
    (fun t ht => pow_ne_zero 2 (denom_ne_zero hd ht))
  exact (((continuous_const.sub continuous_id).add
    (continuous_const.mul continuous_id)).pow 2).continuousOn

private lemma shearerF_zero : shearerF 0 = 1 := if_pos rfl

private lemma shearerF_of_pos {d : ℝ} (hd : 0 < d) :
    shearerF d = ∫ t in (0 : ℝ)..1, (1 - t) / (1 - t + d * t) :=
  if_neg hd.ne'

private lemma shearerP_nonpos (d : ℝ) : shearerP d ≤ 0 := by
  dsimp only [shearerP]
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..1, t * (1 - t) / (1 - t + d * t) ^ 2 := by
    refine intervalIntegral.integral_nonneg (by norm_num : (0 : ℝ) ≤ 1) ?_
    intro t ht
    exact div_nonneg (mul_nonneg ht.1 (by linarith [ht.2])) (sq_nonneg _)
  linarith

private lemma shearerF_antitone {d₁ d₂ : ℝ} (hd₁ : 0 ≤ d₁) (hle : d₁ ≤ d₂) :
    shearerF d₂ ≤ shearerF d₁ := by
  by_cases h0 : d₁ = 0
  · subst h0
    rw [shearerF_zero]
    by_cases h2 : d₂ = 0
    · subst h2
      rw [shearerF_zero]
    · have hd₂ : 0 < d₂ := lt_of_le_of_ne hle (Ne.symm h2)
      rw [shearerF_of_pos hd₂]
      calc
        (∫ t in (0 : ℝ)..1, (1 - t) / (1 - t + d₂ * t))
            ≤ ∫ _t in (0 : ℝ)..1, (1 : ℝ) := by
              refine intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
                (shearerF_integrable hd₂) intervalIntegrable_const ?_
              intro t ht
              have hden : 0 < 1 - t + d₂ * t := denom_pos hd₂ ht
              rw [div_le_iff₀ hden]
              have hdt : 0 ≤ d₂ * t := mul_nonneg hd₂.le ht.1
              linarith
        _ = 1 := by simp
  · have hd₁' : 0 < d₁ := lt_of_le_of_ne hd₁ (Ne.symm h0)
    have hd₂' : 0 < d₂ := lt_of_lt_of_le hd₁' hle
    rw [shearerF_of_pos hd₁', shearerF_of_pos hd₂']
    refine intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      (shearerF_integrable hd₂') (shearerF_integrable hd₁') ?_
    intro t ht
    have hden1 : 0 < 1 - t + d₁ * t := denom_pos hd₁' ht
    have hden_le : 1 - t + d₁ * t ≤ 1 - t + d₂ * t := by
      have : d₁ * t ≤ d₂ * t := mul_le_mul_of_nonneg_right hle ht.1
      linarith
    exact div_le_div_of_nonneg_left (by linarith [ht.2]) hden1 hden_le

private lemma shearerF_supporting {d y : ℝ} (hd : 0 < d) (hy : 0 ≤ y) :
    shearerF d + shearerP d * (y - d) ≤ shearerF y := by
  have hintF := shearerF_integrable hd
  have hintP := shearerP_integrable hd
  have hcomb : shearerF d + shearerP d * (y - d) =
      ∫ t in (0 : ℝ)..1,
        ((1 - t) / (1 - t + d * t) - (y - d) * (t * (1 - t) / (1 - t + d * t) ^ 2)) := by
    rw [shearerF_of_pos hd, shearerP]
    rw [intervalIntegral.integral_sub hintF (hintP.const_mul (y - d)),
      intervalIntegral.integral_const_mul]
    ring
  have hintL : IntervalIntegrable
      (fun t : ℝ => (1 - t) / (1 - t + d * t) - (y - d) * (t * (1 - t) / (1 - t + d * t) ^ 2))
      volume 0 1 :=
    hintF.sub (hintP.const_mul (y - d))
  rw [hcomb]
  by_cases hy0 : y = 0
  · subst hy0
    rw [shearerF_zero]
    calc
      (∫ t in (0 : ℝ)..1,
          ((1 - t) / (1 - t + d * t) - (0 - d) * (t * (1 - t) / (1 - t + d * t) ^ 2)))
          ≤ ∫ _t in (0 : ℝ)..1, (1 : ℝ) := by
            refine intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
              hintL intervalIntegrable_const ?_
            intro t ht
            have hA : 0 < 1 - t + d * t := denom_pos hd ht
            set A : ℝ := 1 - t + d * t
            have hA' : A ≠ 0 := hA.ne'
            have hdiff : (1 : ℝ) -
                ((1 - t) / A - (0 - d) * (t * (1 - t) / A ^ 2)) =
                (d * t) ^ 2 / A ^ 2 := by
              field_simp [hA']
              dsimp only [A]
              ring
            have hge : 0 ≤ (d * t) ^ 2 / A ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
            linarith
      _ = 1 := by simp
  · have hy_pos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
    rw [shearerF_of_pos hy_pos]
    refine intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      hintL (shearerF_integrable hy_pos) ?_
    intro t ht
    have hA : 0 < 1 - t + d * t := denom_pos hd ht
    have hB : 0 < 1 - t + y * t := denom_pos hy_pos ht
    set A : ℝ := 1 - t + d * t
    set B : ℝ := 1 - t + y * t
    have hA' : A ≠ 0 := hA.ne'
    have hB' : B ≠ 0 := hB.ne'
    have hdiff : (1 - t) / B -
        ((1 - t) / A - (y - d) * (t * (1 - t) / A ^ 2)) =
        (1 - t) * (t * (y - d)) ^ 2 / (A ^ 2 * B) := by
      field_simp [hA', hB']
      dsimp only [A, B]
      ring
    have hge : 0 ≤ (1 - t) * (t * (y - d)) ^ 2 / (A ^ 2 * B) :=
      div_nonneg (mul_nonneg (by linarith [ht.2]) (sq_nonneg _)) (mul_nonneg (sq_nonneg _) hB.le)
    linarith

private lemma shearer_ode {d : ℝ} (hd : 0 < d) :
    (d + 1) * shearerF d - (d - d ^ 2) * shearerP d = 1 := by
  have hintF := shearerF_integrable hd
  have hintP := shearerP_integrable hd
  have hlhs : (d + 1) * shearerF d - (d - d ^ 2) * shearerP d =
      ∫ t in (0 : ℝ)..1,
        ((d + 1) * ((1 - t) / (1 - t + d * t)) +
          (d - d ^ 2) * (t * (1 - t) / (1 - t + d * t) ^ 2)) := by
    rw [shearerF_of_pos hd, shearerP]
    rw [intervalIntegral.integral_add (hintF.const_mul (d + 1)) (hintP.const_mul (d - d ^ 2)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  rw [hlhs]
  let H : ℝ → ℝ := fun t => t * (1 + d - t) / (1 - t + d * t)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt H ((d + 1) * ((1 - t) / (1 - t + d * t)) +
        (d - d ^ 2) * (t * (1 - t) / (1 - t + d * t) ^ 2)) t := by
    intro t ht
    have hden : 1 - t + d * t ≠ 0 := denom_ne_zero hd ht
    have hnum : HasDerivAt (fun x : ℝ => x * (1 + d - x))
        (1 * (1 + d - t) + t * (0 - 1)) t :=
      (hasDerivAt_id t).mul ((hasDerivAt_const t (1 + d)).sub (hasDerivAt_id t))
    have hdenom : HasDerivAt (fun x : ℝ => 1 - x + d * x) (0 - 1 + d * 1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
        ((hasDerivAt_id t).const_mul d)
    have hq := hnum.div hdenom hden
    refine hq.congr_deriv ?_
    field_simp [hden]
    ring
  have hintH : IntervalIntegrable
      (fun t : ℝ => (d + 1) * ((1 - t) / (1 - t + d * t)) +
        (d - d ^ 2) * (t * (1 - t) / (1 - t + d * t) ^ 2)) volume 0 1 :=
    (hintF.const_mul (d + 1)).add (hintP.const_mul (d - d ^ 2))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hintH]
  dsimp only [H]
  field_simp [hd.ne']
  ring

private lemma shearerF_formula {d : ℝ} (hd : 1 < d) :
    shearerF d = (d * Real.log d - d + 1) / (d - 1) ^ 2 := by
  have hd0 : 0 < d := by linarith
  have hd1 : d - 1 ≠ 0 := by linarith
  rw [shearerF_of_pos hd0]
  let F : ℝ → ℝ := fun t => d / (d - 1) ^ 2 * Real.log (1 - t + d * t) - t / (d - 1)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((1 - t) / (1 - t + d * t)) t := by
    intro t ht
    have hden : 1 - t + d * t ≠ 0 := denom_ne_zero hd0 ht
    have hdenom : HasDerivAt (fun x : ℝ => 1 - x + d * x) (0 - 1 + d * 1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
        ((hasDerivAt_id t).const_mul d)
    have hlog : HasDerivAt (fun x : ℝ => Real.log (1 - x + d * x))
        ((0 - 1 + d * 1) / (1 - t + d * t)) t :=
      hdenom.log hden
    have hF : HasDerivAt F
        (d / (d - 1) ^ 2 * ((0 - 1 + d * 1) / (1 - t + d * t)) - 1 / (d - 1)) t :=
      (hlog.const_mul (d / (d - 1) ^ 2)).sub ((hasDerivAt_id t).div_const (d - 1))
    refine hF.congr_deriv ?_
    field_simp [hden, hd1]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (shearerF_integrable hd0)]
  dsimp only [F]
  have h1 : (1 : ℝ) - 1 + d * 1 = d := by ring
  have h0 : (1 : ℝ) - 0 + d * 0 = 1 := by ring
  rw [h1, h0, Real.log_one]
  field_simp [hd1]
  ring

private def IsIndep {V : Type*} (G : SimpleGraph V) (I : Finset V) : Prop :=
  ∀ u ∈ I, ∀ w ∈ I, ¬ G.Adj u w

private noncomputable def degIn {V : Type*} (G : SimpleGraph V) (S : Finset V) (v : V) : ℕ :=
  (S.filter (G.Adj v)).card

private noncomputable def edgeSum {V : Type*} (G : SimpleGraph V) (S : Finset V) : ℕ :=
  ∑ v ∈ S, degIn G S v

private lemma degIn_eq_sum {V : Type*} (G : SimpleGraph V) (S : Finset V) (v : V) :
    degIn G S v = ∑ w ∈ S, if G.Adj v w then 1 else 0 := by
  rw [degIn, Finset.card_filter]

private lemma edgeSum_eq_sum {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    edgeSum G S = ∑ a ∈ S, ∑ b ∈ S, if G.Adj a b then 1 else 0 := by
  simp [edgeSum, degIn_eq_sum]

private lemma edgeSum_sub_closedNbr {V : Type*} (G : SimpleGraph V)
    (htf : ∀ a b c : V, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj a c))
    (S : Finset V) {v : V} (hv : v ∈ S) :
    edgeSum G (S \ insert v (S.filter (G.Adj v))) +
        2 * ∑ u ∈ S.filter (G.Adj v), degIn G S u =
      edgeSum G S := by
  let N : Finset V := S.filter (G.Adj v)
  let D : Finset V := insert v N
  let Sv : Finset V := S \ D
  let f : V → V → ℕ := fun a b => if G.Adj a b then 1 else 0
  have hv_not_N : v ∉ N := by
    simp only [N, Finset.mem_filter, not_and]
    exact fun _ h => G.loopless.irrefl v h
  have hD_sub : D ⊆ S := by
    intro x hx
    simp only [D, N, Finset.mem_insert, Finset.mem_filter] at hx
    rcases hx with rfl | ⟨hxS, _⟩
    · exact hv
    · exact hxS
  have hdisj : Disjoint Sv D := Finset.sdiff_disjoint
  have hunion : Sv ∪ D = S := Finset.sdiff_union_of_subset hD_sub
  have hf_symm : ∀ a b, f a b = f b a := by
    intro a b
    simp only [f]
    by_cases h : G.Adj a b
    · simp [h, h.symm]
    · have h' : ¬ G.Adj b a := fun hba => h hba.symm
      simp [h, h']
  have hSvD_eq : (∑ a ∈ Sv, ∑ b ∈ D, f a b) = ∑ a ∈ D, ∑ b ∈ Sv, f a b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hf_symm b a
  have hDD : (∑ a ∈ D, ∑ b ∈ D, f a b) = 2 * degIn G S v := by
    have hD_split : ∀ g : V → ℕ, ∑ x ∈ D, g x = g v + ∑ x ∈ N, g x :=
      fun g => Finset.sum_insert hv_not_N
    rw [hD_split]
    have hvv : f v v = 0 := by simp [f]
    have hvN : (∑ b ∈ N, f v b) = degIn G S v := by
      have : ∀ b ∈ N, f v b = 1 := fun b hb => by
        simp [f, (Finset.mem_filter.mp hb).2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one]
      rfl
    have hNv : (∑ a ∈ N, f a v) = degIn G S v := by
      have : ∀ a ∈ N, f a v = 1 := fun a ha => by
        simp [f, (Finset.mem_filter.mp ha).2.symm]
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one]
      rfl
    have hNN : (∑ a ∈ N, ∑ b ∈ N, f a b) = 0 := by
      refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
      have hva : G.Adj v a := (Finset.mem_filter.mp ha).2
      have hvb : G.Adj v b := (Finset.mem_filter.mp hb).2
      have hnab : ¬ G.Adj a b := fun hab => htf v a b ⟨hva, hab, hvb⟩
      simp [f, hnab]
    calc
      (∑ b ∈ D, f v b) + ∑ a ∈ N, ∑ b ∈ D, f a b
          = (f v v + ∑ b ∈ N, f v b) + ∑ a ∈ N, (f a v + ∑ b ∈ N, f a b) := by
            rw [hD_split]
            congr 1
            exact Finset.sum_congr rfl fun a _ => hD_split (f a)
      _ = (0 + degIn G S v) + ((∑ a ∈ N, f a v) + ∑ a ∈ N, ∑ b ∈ N, f a b) := by
            rw [hvv, hvN, Finset.sum_add_distrib]
      _ = 2 * degIn G S v := by rw [hNv, hNN]; omega
  have hDS : (∑ a ∈ D, ∑ b ∈ S, f a b) = degIn G S v + ∑ u ∈ N, degIn G S u := by
    have : ∀ a ∈ D, (∑ b ∈ S, f a b) = degIn G S a := fun a _ => (degIn_eq_sum G S a).symm
    rw [Finset.sum_congr rfl this, Finset.sum_insert hv_not_N]
  have hDS_split : (∑ a ∈ D, ∑ b ∈ S, f a b) =
      (∑ a ∈ D, ∑ b ∈ Sv, f a b) + ∑ a ∈ D, ∑ b ∈ D, f a b := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_union hdisj, hunion]
  have hSS_split : edgeSum G S = edgeSum G Sv + (∑ a ∈ Sv, ∑ b ∈ D, f a b) +
      (∑ a ∈ D, ∑ b ∈ Sv, f a b) + ∑ a ∈ D, ∑ b ∈ D, f a b := by
    have hS_eq : edgeSum G S = ∑ a ∈ S, ∑ b ∈ S, f a b := edgeSum_eq_sum G S
    have hSv_eq : edgeSum G Sv = ∑ a ∈ Sv, ∑ b ∈ Sv, f a b := edgeSum_eq_sum G Sv
    rw [hS_eq, hSv_eq, ← hunion, Finset.sum_union hdisj]
    have h1 : (∑ a ∈ Sv, ∑ b ∈ Sv ∪ D, f a b) =
        (∑ a ∈ Sv, ∑ b ∈ Sv, f a b) + ∑ a ∈ Sv, ∑ b ∈ D, f a b := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_union hdisj
    have h2 : (∑ a ∈ D, ∑ b ∈ Sv ∪ D, f a b) =
        (∑ a ∈ D, ∑ b ∈ Sv, f a b) + ∑ a ∈ D, ∑ b ∈ D, f a b := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_union hdisj
    rw [h1, h2]
    omega
  change edgeSum G Sv + 2 * ∑ u ∈ N, degIn G S u = edgeSum G S
  omega

private lemma sum_nbr_degIn_eq_sum_sq {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    (∑ v ∈ S, ∑ u ∈ S.filter (G.Adj v), degIn G S u) = ∑ u ∈ S, (degIn G S u) ^ 2 := by
  calc
    (∑ v ∈ S, ∑ u ∈ S.filter (G.Adj v), degIn G S u)
        = ∑ v ∈ S, ∑ u ∈ S, if G.Adj v u then degIn G S u else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_filter]
    _ = ∑ u ∈ S, ∑ v ∈ S, if G.Adj v u then degIn G S u else 0 := Finset.sum_comm
    _ = ∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then degIn G S u else 0 := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          by_cases h : G.Adj v u
          · simp [h, h.symm]
          · have h' : ¬ G.Adj u v := fun huv => h huv.symm
            simp [h, h']
    _ = ∑ u ∈ S, (degIn G S u) ^ 2 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, sq]
          rfl

private lemma shearer_indep {V : Type*} (G : SimpleGraph V)
    (htf : ∀ a b c : V, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj a c)) :
    ∀ (m : ℕ) (S : Finset V), S.card = m → S.Nonempty →
      ∃ I ⊆ S, IsIndep G I ∧
        (S.card : ℝ) * shearerF ((edgeSum G S : ℝ) / (S.card : ℝ)) ≤ (I.card : ℝ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro S hcard hne
    have hn_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
    set n : ℝ := (S.card : ℝ)
    set d : ℝ := (edgeSum G S : ℝ) / n
    by_cases hd0 : edgeSum G S = 0
    · have hS_indep : IsIndep G S := by
        intro u hu w hw hadj
        have hzero : degIn G S u = 0 :=
          (Finset.sum_eq_zero_iff.mp hd0) u hu
        have hpos : 0 < degIn G S u :=
          Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hadj⟩⟩
        omega
      refine ⟨S, Finset.Subset.refl S, hS_indep, ?_⟩
      have hd_zero : d = 0 := by
        dsimp only [d]
        rw [hd0, Nat.cast_zero, zero_div]
      rw [hd_zero, shearerF_zero, mul_one]
    · have hd_pos : 0 < d := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)) hn_pos
      have hedg_eq : (edgeSum G S : ℝ) = n * d := by
        dsimp only [d]
        field_simp [hn_pos.ne']
      let indepSets : Finset (Finset V) := S.powerset.filter (IsIndep G)
      have hEmpty_mem : (∅ : Finset V) ∈ indepSets := by
        simp [indepSets, IsIndep]
      have hcard_ne : (indepSets.image Finset.card).Nonempty :=
        ⟨0, Finset.mem_image.mpr ⟨∅, hEmpty_mem, Finset.card_empty⟩⟩
      let α : ℕ := (indepSets.image Finset.card).max' hcard_ne
      obtain ⟨Imax, hImax_mem, hImax_card⟩ :=
        Finset.mem_image.mp (Finset.max'_mem _ hcard_ne)
      have hImax_sub : Imax ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hImax_mem).1
      have hImax_indep : IsIndep G Imax := (Finset.mem_filter.mp hImax_mem).2
      have hα_ge : ∀ I : Finset V, I ⊆ S → IsIndep G I → I.card ≤ α := fun I hIsub hIind =>
        Finset.le_max' _ _ (Finset.mem_image.mpr ⟨I,
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hIsub, hIind⟩, rfl⟩)
      have hvertex : ∀ v ∈ S,
          1 + (n - 1 - (degIn G S v : ℝ)) * shearerF d +
            shearerP d * ((1 + (degIn G S v : ℝ)) * d -
              2 * ∑ u ∈ S.filter (G.Adj v), (degIn G S u : ℝ)) ≤ (α : ℝ) := by
        intro v hv
        let N : Finset V := S.filter (G.Adj v)
        let D : Finset V := insert v N
        let Sv : Finset V := S \ D
        have hv_not_N : v ∉ N := by
          simp only [N, Finset.mem_filter, not_and]
          exact fun _ h => G.loopless.irrefl v h
        have hD_sub : D ⊆ S := by
          intro x hx
          simp only [D, N, Finset.mem_insert, Finset.mem_filter] at hx
          rcases hx with rfl | ⟨hxS, _⟩
          · exact hv
          · exact hxS
        have hD_card : D.card = 1 + degIn G S v := by
          rw [Finset.card_insert_of_notMem hv_not_N]
          dsimp only [N, degIn]
          omega
        have hSv_card_nat : Sv.card + (1 + degIn G S v) = S.card := by
          have := Finset.card_sdiff_add_card_eq_card hD_sub
          rw [hD_card] at this
          exact this
        have hSv_card_real : (Sv.card : ℝ) = n - 1 - (degIn G S v : ℝ) := by
          have : (Sv.card : ℝ) + (1 + (degIn G S v : ℝ)) = (S.card : ℝ) := by
            exact_mod_cast hSv_card_nat
          linarith
        have hSv_edg_nat := edgeSum_sub_closedNbr G htf S hv
        have hSv_edg_real : (edgeSum G Sv : ℝ) =
            n * d - 2 * ∑ u ∈ N, (degIn G S u : ℝ) := by
          have hcast : (edgeSum G Sv : ℝ) + 2 * ∑ u ∈ N, (degIn G S u : ℝ) =
              (edgeSum G S : ℝ) := by
            have := congrArg (Nat.cast (R := ℝ)) hSv_edg_nat
            push_cast at this
            exact this
          linarith [hedg_eq]
        have hdiff_eq : (edgeSum G Sv : ℝ) - (Sv.card : ℝ) * d =
            (1 + (degIn G S v : ℝ)) * d - 2 * ∑ u ∈ N, (degIn G S u : ℝ) := by
          rw [hSv_edg_real, hSv_card_real]
          ring
        by_cases hSv_ne : Sv.Nonempty
        · have hSv_lt : Sv.card < m := by omega
          obtain ⟨Iv, hIv_sub, hIv_indep, hIv_bound⟩ := ih Sv.card hSv_lt Sv rfl hSv_ne
          have hv_not_Iv : v ∉ Iv := fun hvIv => by
            have := hIv_sub hvIv
            simp [Sv, D] at this
          have hIv_ins_sub : insert v Iv ⊆ S := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxIv
            · exact hv
            · exact (Finset.mem_sdiff.mp (hIv_sub hxIv)).1
          have hIv_ins_indep : IsIndep G (insert v Iv) := by
            intro a ha b hb hab
            rcases Finset.mem_insert.mp ha with rfl | haIv <;>
            rcases Finset.mem_insert.mp hb with rfl | hbIv
            · exact G.loopless.irrefl _ hab
            · have hbSv := Finset.mem_sdiff.mp (hIv_sub hbIv)
              exact hbSv.2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hbSv.1, hab⟩))
            · have haSv := Finset.mem_sdiff.mp (hIv_sub haIv)
              exact haSv.2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨haSv.1, hab.symm⟩))
            · exact hIv_indep a haIv b hbIv hab
          have hα_Iv : (1 : ℝ) + (Iv.card : ℝ) ≤ (α : ℝ) := by
            have hle_nat := hα_ge (insert v Iv) hIv_ins_sub hIv_ins_indep
            rw [Finset.card_insert_of_notMem hv_not_Iv] at hle_nat
            have : (Iv.card : ℝ) + 1 ≤ (α : ℝ) := by exact_mod_cast hle_nat
            linarith
          have hSv_pos : (0 : ℝ) < (Sv.card : ℝ) := Nat.cast_pos.mpr hSv_ne.card_pos
          have hdv_nonneg : 0 ≤ (edgeSum G Sv : ℝ) / (Sv.card : ℝ) :=
            div_nonneg (Nat.cast_nonneg _) hSv_pos.le
          have hsupp := shearerF_supporting hd_pos hdv_nonneg
          have hmul := mul_le_mul_of_nonneg_left hsupp hSv_pos.le
          have hdiv : (Sv.card : ℝ) * ((edgeSum G Sv : ℝ) / (Sv.card : ℝ)) = (edgeSum G Sv : ℝ) :=
            mul_div_cancel₀ _ hSv_pos.ne'
          have hlin : (Sv.card : ℝ) * (shearerF d + shearerP d * ((edgeSum G Sv : ℝ) / (Sv.card : ℝ) - d)) =
              (Sv.card : ℝ) * shearerF d + shearerP d * ((edgeSum G Sv : ℝ) - (Sv.card : ℝ) * d) := by
            linear_combination shearerP d * hdiv
          have hle1 : (Sv.card : ℝ) * shearerF d +
              shearerP d * ((edgeSum G Sv : ℝ) - (Sv.card : ℝ) * d) ≤ (Iv.card : ℝ) := by
            linarith [hmul, hlin, hIv_bound]
          rw [hdiff_eq, hSv_card_real] at hle1
          linarith
        · rw [Finset.not_nonempty_iff_eq_empty] at hSv_ne
          have hSv_card0 : (Sv.card : ℝ) = 0 := by simp [hSv_ne]
          have hSv_edg0 : (edgeSum G Sv : ℝ) = 0 := by simp [hSv_ne, edgeSum]
          have h1_le_α : (1 : ℝ) ≤ (α : ℝ) := by
            have hsing_sub : ({v} : Finset V) ⊆ S := Finset.singleton_subset_iff.mpr hv
            have hsing_indep : IsIndep G ({v} : Finset V) := by
              intro a ha b hb hab
              rw [Finset.mem_singleton] at ha hb
              subst ha; subst hb
              exact G.loopless.irrefl _ hab
            have := hα_ge {v} hsing_sub hsing_indep
            simp only [Finset.card_singleton] at this
            exact_mod_cast this
          rw [← hSv_card_real, ← hdiff_eq, hSv_card0, hSv_edg0]
          linarith
      have hsum_ineq := Finset.sum_le_sum hvertex
      have hsum_rhs : (∑ _v ∈ S, (α : ℝ)) = n * (α : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      have hsum_deg : (∑ v ∈ S, (degIn G S v : ℝ)) = n * d := by
        have : (∑ v ∈ S, (degIn G S v : ℝ)) = (edgeSum G S : ℝ) := by
          dsimp only [edgeSum]
          push_cast
          rfl
        rw [this, hedg_eq]
      have hsum_sq_nat := sum_nbr_degIn_eq_sum_sq G S
      have hsum_nbr : (∑ v ∈ S, ∑ u ∈ S.filter (G.Adj v), (degIn G S u : ℝ)) =
          ∑ u ∈ S, (degIn G S u : ℝ) ^ 2 := by
        have := congrArg (Nat.cast (R := ℝ)) hsum_sq_nat
        push_cast at this
        exact this
      have hcs : (n * d) ^ 2 ≤ n * ∑ u ∈ S, (degIn G S u : ℝ) ^ 2 := by
        rw [← hsum_deg]
        simpa [n] using sq_sum_le_card_mul_sum_sq (s := S) (f := fun u => (degIn G S u : ℝ))
      have hsq_ge : n * d ^ 2 ≤ ∑ u ∈ S, (degIn G S u : ℝ) ^ 2 := by
        nlinarith
      have hsum_lhs : (∑ v ∈ S, (1 + (n - 1 - (degIn G S v : ℝ)) * shearerF d +
          shearerP d * ((1 + (degIn G S v : ℝ)) * d -
            2 * ∑ u ∈ S.filter (G.Adj v), (degIn G S u : ℝ)))) =
          n + (n * (n - 1) - n * d) * shearerF d +
            shearerP d * ((n + n * d) * d - 2 * ∑ u ∈ S, (degIn G S u : ℝ) ^ 2) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.mul_sum, ← Finset.sum_mul, hsum_deg, hsum_nbr]
        ring
      rw [hsum_lhs, hsum_rhs] at hsum_ineq
      have hP_nonpos := shearerP_nonpos d
      have hP_cs : shearerP d * (-2 * (n * d ^ 2)) ≤
          shearerP d * (-2 * ∑ u ∈ S, (degIn G S u : ℝ) ^ 2) := by
        nlinarith
      have hode := shearer_ode hd_pos
      have hfinal : n * (n * shearerF d) ≤ n * (α : ℝ) := by
        have hstep1 : n + (n * (n - 1) - n * d) * shearerF d +
            shearerP d * ((n + n * d) * d - 2 * (n * d ^ 2)) ≤ n * (α : ℝ) := by
          linarith
        have hident : n + (n * (n - 1) - n * d) * shearerF d +
            shearerP d * ((n + n * d) * d - 2 * (n * d ^ 2)) =
            n * (n * shearerF d) +
              n * (1 - ((d + 1) * shearerF d - (d - d ^ 2) * shearerP d)) := by
          ring
        rw [hident, hode] at hstep1
        linarith
      have hα_bound : n * shearerF d ≤ (α : ℝ) := by nlinarith
      refine ⟨Imax, hImax_sub, hImax_indep, ?_⟩
      rw [hImax_card]
      exact hα_bound


private lemma edgeSum_univ_eq_twice_ncard {n : ℕ} (G : SimpleGraph (Fin n)) :
    edgeSum G Finset.univ = 2 * G.edgeSet.ncard := by
  classical
  have hdeg : ∀ v : Fin n, degIn G Finset.univ v = G.degree v := by
    intro v
    dsimp only [degIn]
    rw [← G.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp [SimpleGraph.mem_neighborFinset]
  have hsum : edgeSum G Finset.univ = ∑ v : Fin n, G.degree v := by
    dsimp only [edgeSum]
    exact Finset.sum_congr rfl fun v _ => hdeg v
  rw [hsum, G.sum_degrees_eq_twice_card_edges, ← G.coe_edgeFinset, Set.ncard_coe_finset]

private lemma triangle_free_of_cliqueFree3 {n : ℕ} {G : SimpleGraph (Fin n)}
    (htf : G.CliqueFree 3) :
    ∀ a b c : Fin n, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj a c) := by
  intro a b c ⟨hab, hbc, hac⟩
  have hne_ab : a ≠ b := G.ne_of_adj hab
  have hne_bc : b ≠ c := G.ne_of_adj hbc
  have hne_ac : a ≠ c := G.ne_of_adj hac
  have hcl : G.IsNClique 3 ({a, b, c} : Finset (Fin n)) := by
    rw [SimpleGraph.isNClique_iff]
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact hab
      · exact hac
      · exact hab.symm
      · exact absurd rfl hxy
      · exact hbc
      · exact hac.symm
      · exact hbc.symm
      · exact absurd rfl hxy
    · rw [Finset.card_insert_of_notMem (by simp [hne_ab, hne_ac]),
          Finset.card_insert_of_notMem (by simp [hne_bc]), Finset.card_singleton]
  exact htf ({a, b, c} : Finset (Fin n)) hcl

private lemma shearer_weak_bound :
    OMA.R_Erdos165_erdos_165_variants_conjecture_R2_H2_R1.H1 := by
  intro d hd n G htf hedge
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨∅, ?_, by simp⟩
    simp
  by_cases hlog1 : Real.log d ≤ 1
  · refine ⟨∅, by simp, ?_⟩
    have hnonpos : (n : ℝ) * (Real.log d - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (by linarith)
    simpa using hnonpos
  push_neg at hlog1
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hd_pos : (0 : ℝ) < d := by linarith
  have hd_gt1 : (1 : ℝ) < d := by linarith
  have hS_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hn_pos⟩⟩
  obtain ⟨I, _, hI_indep, hI_bound⟩ :=
    shearer_indep G (triangle_free_of_cliqueFree3 htf) n Finset.univ (by simp) hS_ne
  have hcard_univ : ((Finset.univ : Finset (Fin n)).card : ℝ) = (n : ℝ) := by simp
  rw [hcard_univ] at hI_bound
  have hedge_eq : (edgeSum G Finset.univ : ℝ) = 2 * (G.edgeSet.ncard : ℝ) := by
    have h := edgeSum_univ_eq_twice_ncard G
    exact_mod_cast h
  have havg_nonneg : 0 ≤ (edgeSum G Finset.univ : ℝ) / (n : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hn_real_pos.le
  have havg_le : (edgeSum G Finset.univ : ℝ) / (n : ℝ) ≤ d := by
    rw [div_le_iff₀ hn_real_pos, hedge_eq]
    linarith
  have hf_ge : shearerF d ≤ shearerF ((edgeSum G Finset.univ : ℝ) / (n : ℝ)) :=
    shearerF_antitone havg_nonneg havg_le
  have hf_lower : (Real.log d - 1) / d ≤ shearerF d := by
    rw [shearerF_formula hd_gt1]
    have hd1_pos : (0 : ℝ) < d - 1 := by linarith
    have hsq_pos : (0 : ℝ) < (d - 1) ^ 2 := sq_pos_of_pos hd1_pos
    rw [div_le_div_iff₀ hd_pos hsq_pos]
    have hsq_le : (d - 1) ^ 2 ≤ d ^ 2 := by nlinarith
    have hnum_pos : 0 ≤ Real.log d - 1 := by linarith
    nlinarith
  have hmul : (n : ℝ) * ((Real.log d - 1) / d) ≤ (I.card : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left (le_trans hf_lower hf_ge) hn_real_pos.le) hI_bound
  have hfinal : (n : ℝ) * (Real.log d - 1) ≤ (I.card : ℝ) * d := by
    rw [← mul_div_assoc, div_le_iff₀ hd_pos] at hmul
    exact hmul
  refine ⟨I, ?_, hfinal⟩
  intro u hu w hw _
  exact hI_indep u hu w hw

end Erdos165UpperProof

theorem OMA.solution :
    OMA.R_Erdos165_erdos_165_variants_conjecture_R2_H2_R1.H1 :=
  Erdos165UpperProof.shearer_weak_bound
