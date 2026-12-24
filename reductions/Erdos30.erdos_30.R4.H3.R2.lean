import OMAReductions.R_Erdos30_erdos_30_R4
import Mathlib

/-!
# Folding the positive differences at a movable midpoint

For a ruler inside a period of length 2M, write D for its positive differences.
Compare the total distance above M of the long differences with the total
distance below M of the missing short differences. The excess bounds the
size of the ruler by a quadratic inequality.

The first step is proved here. Each mark gets a sign vector from the M cuts
into semicircles. Two marks at distance d have inner product 2|M-d| - M.
Summing gives a sum of squares, with no loss at the two endpoints.
The second step asks for one even period in a short range where the excess
is small. It concerns only the support of the ordinary differences.
-/

namespace OMA.R_Erdos30_erdos_30_R4_H3_R2

open Finset Filter

/-- The semicircle inequality, before imposing distinct differences. -/
def H1 : Prop :=
  ∀ (M : ℕ) (A : Finset ℕ), A ⊆ Icc 1 (2 * M) →
    (M : ℝ) * A.card ^ 2 ≤ 2 * M * (A.card : ℝ) +
      4 * ∑ p ∈ (A ×ˢ A).filter (fun p => p.1 < p.2), |(M : ℝ) - ↑(p.2 - p.1)|

/-- A weighted comparison of reflected long gaps and absent short gaps.
The midpoint may be chosen separately for each ruler. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∀ᶠ s : ℕ in atTop,
    let m := 6 * s
    ∀ A : Finset ℕ, A ⊆ Icc 1 (m ^ 2) → IsSidon (A : Set ℕ) →
      let D := ((A ×ˢ A).filter (fun p => p.1 < p.2)).image (fun p => p.2 - p.1)
      ∃ M : ℕ, m ^ 2 ≤ 2 * M ∧ 2 * (M : ℝ) ≤ (m : ℝ) ^ 2 + m * (m : ℝ) ^ δ / 2 ∧
        4 * ((∑ d ∈ D.filter (fun d => M ≤ d), ((d : ℝ) - M)) -
          ∑ d ∈ Ico 1 M \ D, ((M : ℝ) - d)) ≤ (M : ℝ) * m * (m : ℝ) ^ δ

lemma step_dot {M x y : ℕ} (hxy : x ≤ y) (hy : y ≤ M) :
    (∑ i ∈ range M, (if i < x then (1 : ℝ) else -1) *
      (if i < y then (1 : ℝ) else -1)) = M - 2 * ((y : ℝ) - x) := by
  have h (z : ℕ) (hz : z ≤ M) : (∑ i ∈ range M, if i < z then (1 : ℝ) else 0) = z := by
    have he : (range M).filter (fun i => i < z) = range z := by
      ext i
      simp only [mem_filter, mem_range]
      omega
    rw [← sum_filter, he]
    simp
  calc
    _ = ∑ i ∈ range M, ((1 : ℝ) - 2 * ((if i < y then (1 : ℝ) else 0) -
        (if i < x then (1 : ℝ) else 0))) := by
      refine sum_congr rfl fun i _ => ?_
      split_ifs <;> first | norm_num1; done | omega
    _ = _ := by
      rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib, h y hy, h x (hxy.trans hy)]
      simp

private lemma cut_dot {M x y : ℕ} (hxy : x ≤ y) (hy : y ≤ 2 * M) :
    let v := fun a i : ℕ => if a ≤ M then (if i < a then (1 : ℝ) else -1)
      else -(if i < a - M then (1 : ℝ) else -1)
    (∑ i ∈ range M, v x i * v y i) = 2 * |(M : ℝ) - ↑(y - x)| - M := by
  dsimp only
  rw [Nat.cast_sub hxy]
  by_cases h : y ≤ M
  · simp only [if_pos h, if_pos (hxy.trans h)]
    have hreal : (y : ℝ) ≤ M := by exact_mod_cast h
    rw [step_dot hxy h, abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) x])]
    ring
  by_cases hx : x ≤ M
  · simp only [if_pos hx, if_neg h, mul_neg, sum_neg_distrib]
    have he : ((y - M : ℕ) : ℝ) = y - (M : ℝ) := Nat.cast_sub (by omega)
    rcases le_total x (y - M) with hl | hl
    · rw [step_dot hl (by omega), abs_of_nonpos (by
        linarith [show (x : ℝ) ≤ ↑(y - M) by exact_mod_cast hl])]
      rw [he]
      ring
    · rw [sum_congr rfl (fun i _ => mul_comm (if i < x then (1 : ℝ) else -1)
        (if i < y - M then (1 : ℝ) else -1)), step_dot hl hx, abs_of_nonneg (by
          linarith [show (↑(y - M) : ℝ) ≤ x by exact_mod_cast hl])]
      rw [he]
      ring
  · simp only [if_neg hx, if_neg h, neg_mul_neg]
    have hl : y ≤ M + x := by omega
    rw [step_dot (Nat.sub_le_sub_right hxy M) (by omega), Nat.cast_sub (by omega : M ≤ y),
      Nat.cast_sub (by omega : M ≤ x), abs_of_nonneg (by
        linarith [show (y : ℝ) ≤ M + (x : ℝ) by exact_mod_cast hl])]
    ring

/-- Summing the Gram matrix also retains the nonnegative squared cut imbalances. -/
theorem semicircle : H1 := by
  intro M A hA
  let v := fun a i : ℕ => if a ≤ M then (if i < a then (1 : ℝ) else -1)
    else -(if i < a - M then (1 : ℝ) else -1)
  let g := fun x y : ℕ => ∑ i ∈ range M, v x i * v y i
  let w := fun x y : ℕ => if x < y then |(M : ℝ) - ↑(y - x)| else 0
  have symm (x y : ℕ) : g x y = g y x :=
    sum_congr rfl fun i _ => mul_comm _ _
  have gram : 0 ≤ ∑ x ∈ A, ∑ y ∈ A, g x y := by
    unfold g
    simp_rw [show ∀ x : ℕ, (∑ y ∈ A, ∑ i ∈ range M, v x i * v y i) =
      ∑ i ∈ range M, v x i * (∑ y ∈ A, v y i) from fun x => by
        rw [sum_comm]
        simp_rw [mul_sum]]
    rw [sum_comm]
    refine sum_nonneg fun i _ => ?_
    rw [← sum_mul]
    exact mul_self_nonneg _
  have pair (x y : ℕ) (hx : x ∈ A) (hy : y ∈ A) :
      g x y = 2 * w x y + 2 * w y x + (if x = y then 2 * (M : ℝ) else 0) - M := by
    rcases lt_trichotomy x y with hl | rfl | hl
    · have he : g x y = 2 * |(M : ℝ) - ↑(y - x)| - M :=
        cut_dot hl.le (mem_Icc.mp (hA hy)).2
      simp [he, w, hl, hl.ne, hl.not_gt]
    · have he : g x x = 2 * |(M : ℝ) - ↑(x - x)| - M :=
        cut_dot le_rfl (mem_Icc.mp (hA hx)).2
      simp [he, w]
    · have he : g y x = 2 * |(M : ℝ) - ↑(x - y)| - M :=
        cut_dot hl.le (mem_Icc.mp (hA hx)).2
      rw [symm]
      simp [he, w, hl, hl.ne', hl.not_gt]
  have expand : (∑ x ∈ A, ∑ y ∈ A, g x y) =
      ∑ x ∈ A, ∑ y ∈ A, (2 * w x y + 2 * w y x + (if x = y then 2 * (M : ℝ) else 0) - M) :=
    sum_congr rfl fun x hx => sum_congr rfl fun y hy => pair x y hx hy
  have diag : (∑ x ∈ A, ∑ y ∈ A, if x = y then 2 * (M : ℝ) else 0) =
      A.card * (2 * (M : ℝ)) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun x hx => by simp [hx]
  rw [expand] at gram
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, diag] at gram
  have flip : (∑ x ∈ A, ∑ y ∈ A, w y x) = ∑ x ∈ A, ∑ y ∈ A, w x y := sum_comm
  rw [flip] at gram
  simp only [sum_const, nsmul_eq_mul] at gram
  rw [sum_filter, sum_product]
  change (M : ℝ) * A.card ^ 2 ≤ 2 * M * (A.card : ℝ) + 4 * ∑ x ∈ A, ∑ y ∈ A, w x y
  linarith

private lemma triangular {M : ℕ} (hM : 1 ≤ M) :
    2 * (∑ d ∈ Ico 1 M, ((M : ℝ) - d)) = (M : ℝ) * (M - 1 : ℝ) := by
  have h : (∑ d ∈ range M, (d : ℝ)) * 2 = (M : ℝ) * ↑(M - 1) := by
    have he := congrArg (Nat.cast : ℕ → ℝ) (sum_range_id_mul_two M)
    simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat] using he
  rw [Nat.cast_sub hM, Nat.cast_one] at h
  rw [sum_Ico_eq_sub _ hM, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  simp only [range_one, sum_singleton, Nat.cast_zero, sub_zero]
  linarith

/-- The weight of the difference support is the full short triangle plus the excess. -/
private lemma fold_support {M : ℕ} (hM : 1 ≤ M) (D : Finset ℕ) (hD : ∀ d ∈ D, 0 < d) :
    4 * (∑ d ∈ D, |(M : ℝ) - d|) =
      2 * (M : ℝ) * (M - 1 : ℝ) +
      4 * ((∑ d ∈ D.filter (fun d => M ≤ d), ((d : ℝ) - M)) -
        ∑ d ∈ Ico 1 M \ D, ((M : ℝ) - d)) := by
  let S := D.filter (fun d => d < M)
  have hs : S ⊆ Ico 1 M := by
    intro d hd
    obtain ⟨hd, hlt⟩ := mem_filter.mp hd
    exact mem_Ico.mpr ⟨hD d hd, hlt⟩
  have diff : Ico 1 M \ S = Ico 1 M \ D := by
    ext d
    simp only [S, Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_filter]
    tauto
  have cap := Finset.sum_sdiff (f := fun d : ℕ => (M : ℝ) - d) hs
  rw [diff] at cap
  have part : (∑ d ∈ D, |(M : ℝ) - d|) =
      (∑ d ∈ S, ((M : ℝ) - d)) + ∑ d ∈ D.filter (fun d => M ≤ d), ((d : ℝ) - M) := by
    unfold S
    rw [sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    rcases lt_or_ge d M with hd | hd
    · rw [if_pos hd, if_neg hd.not_ge, add_zero, abs_of_nonneg (sub_nonneg.mpr
        (by exact_mod_cast hd.le))]
    · rw [if_neg hd.not_gt, if_pos hd, zero_add, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hd))]
  linarith [triangular hM]

private lemma positive_inj {A : Finset ℕ} (hA : IsSidon (A : Set ℕ)) :
    Set.InjOn (fun p : ℕ × ℕ => p.2 - p.1)
      ↑((A ×ˢ A).filter (fun p => p.1 < p.2)) := by
  rintro ⟨x,y⟩ hp ⟨u,v⟩ hq he
  simp only [mem_coe, mem_filter, mem_product] at hp hq
  change y - x = v - u at he
  rcases hA y hp.1.2 x hp.1.1 u hq.1.1 v hq.1.2 (by omega) with h | h
  · omega
  · exact Prod.ext h.2.symm h.1

private lemma size_bound {M m k t : ℝ} (hM : 0 < M) (hm : 1 ≤ m) (ht : 4 ≤ t)
    (hp : 2 * M ≤ m ^ 2 + m * t / 2)
    (hk : M * k ^ 2 ≤ 2 * M * k + 2 * M * (M - 1) + M * m * t) :
    k ≤ m + t := by
  have h : k ^ 2 ≤ 2 * k + 2 * (M - 1) + m * t := by
    apply le_of_mul_le_mul_left _ hM
    linarith only [hk]
  by_contra! hlt
  have he := mul_nonneg (show 0 ≤ k - (m + t) by linarith)
    (show 0 ≤ k + (m + t) - 2 by linarith)
  nlinarith [mul_nonneg (by linarith : 0 ≤ m) (by linarith : 0 ≤ t - 4),
    mul_nonneg (by linarith : 0 ≤ t) (by linarith : 0 ≤ t - 2)]

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R4.H3 := by
  intro h₁ h₂ δ hδ hhalf
  have ht : Tendsto (fun s : ℕ => ((↑(6 * s) : ℝ) ^ δ)) atTop atTop := by
    apply (tendsto_rpow_atTop hδ).comp
      (tendsto_natCast_atTop_atTop.comp (show Tendsto (fun s : ℕ => 6 * s) atTop atTop from
        tendsto_atTop_mono (fun s => by dsimp; omega) tendsto_id))
  obtain ⟨K, hK⟩ := eventually_atTop.1
    ((h₂ δ hδ hhalf).and ((ht.eventually (eventually_ge_atTop 4)).and (eventually_ge_atTop 1)))
  refine ⟨K, fun s hs => ?_⟩
  obtain ⟨hperiod, ht', hs'⟩ := hK s hs
  let m := 6 * s
  have hm : 1 ≤ m := by unfold m; omega
  let C := (Icc 1 (m ^ 2)).powerset.filter (fun A : Finset ℕ => IsSidon (A : Set ℕ))
  have hc : C.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), ?_⟩⟩
    simp [IsSidon]
  obtain ⟨A, ha, he⟩ := exists_mem_eq_sup C hc Finset.card
  have hmax : Erdos30.h (m ^ 2) = A.card := he
  obtain ⟨ha, hsid⟩ := mem_filter.mp ha
  have hsub := mem_powerset.mp ha
  let P := (A ×ˢ A).filter (fun p => p.1 < p.2)
  let D := P.image (fun p => p.2 - p.1)
  obtain ⟨M, hlo, hup, hgap⟩ := hperiod A hsub hsid
  have hM : 1 ≤ M := by nlinarith
  have hd : ∀ d ∈ D, 0 < d := by
    intro d h
    obtain ⟨p, hp, rfl⟩ := mem_image.mp h
    exact Nat.sub_pos_of_lt (mem_filter.mp hp).2
  have hmass := fold_support hM D hd
  have hsum : (∑ d ∈ D, |(M : ℝ) - d|) =
      ∑ p ∈ P, |(M : ℝ) - ↑(p.2 - p.1)| := sum_image (positive_inj hsid)
  have hcut := h₁ M A (hsub.trans (Icc_subset_Icc_right hlo))
  change (Erdos30.h (m ^ 2) : ℝ) ≤ 6 * (s : ℝ) + (6 * (s : ℝ)) ^ δ
  rw [hmax, ← show (m : ℝ) = 6 * (s : ℝ) by simp [m]]
  refine size_bound (M := M) (by exact_mod_cast (show 0 < M from hM))
    (by exact_mod_cast hm) ht' hup ?_
  rw [hsum] at hmass
  linarith only [hcut, hmass, hgap]

end OMA.R_Erdos30_erdos_30_R4_H3_R2
