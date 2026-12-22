import OMAStatements.S_mo_485384
import Mathlib

/-!
# Counterexample to MO-485384: weighted irrational rotation Sobolev-Hilbert algebra

We construct a counterexample to `OMA.S_mo_485384.main` as an infinite-dimensional, simple,
unital complex Banach algebra `A` (realized as a closed subalgebra of bounded operators on
`H := lp (fun _ : ℤ × ℤ => ℂ) 2`, so `NormOneClass A` holds automatically) with an
injective continuous `A`-bimodule map `D : A →L[ℂ] StrongDual ℂ A` having dense range.
-/

noncomputable section

namespace OMA.P_mo_485384

open scoped BigOperators
open Filter Topology

abbrev G := ℤ × ℤ
abbrev H := lp (fun _ : G => ℂ) 2

/-! ### Weight and cocycle -/

def w (k : G) : ℝ := (1 + |(k.1 : ℝ)| + |(k.2 : ℝ)|) ^ 2

lemma w_pos (k : G) : 0 < w k := by
  unfold w
  positivity

lemma one_le_w (k : G) : 1 ≤ w k := by
  unfold w
  have h1 : (0 : ℝ) ≤ |(k.1 : ℝ)| := abs_nonneg _
  have h2 : (0 : ℝ) ≤ |(k.2 : ℝ)| := abs_nonneg _
  nlinarith

@[simp]
lemma w_zero : w 0 = 1 := by
  simp [w]

@[simp]
lemma w_neg (k : G) : w (-k) = w k := by
  simp [w, Prod.fst_neg, Prod.snd_neg, Int.cast_neg, abs_neg]

lemma w_add_le (j m : G) : w (j + m) ≤ 2 * (w j + w m) := by
  unfold w
  set a : ℝ := 1 + |(j.1 : ℝ)| + |(j.2 : ℝ)|
  set b : ℝ := 1 + |(m.1 : ℝ)| + |(m.2 : ℝ)|
  have h1 : |((j.1 + m.1 : ℤ) : ℝ)| ≤ |(j.1 : ℝ)| + |(m.1 : ℝ)| := by
    rw [Int.cast_add]; exact abs_add_le _ _
  have h2 : |((j.2 + m.2 : ℤ) : ℝ)| ≤ |(j.2 : ℝ)| + |(m.2 : ℝ)| := by
    rw [Int.cast_add]; exact abs_add_le _ _
  have hsum : 1 + |((j + m).1 : ℝ)| + |((j + m).2 : ℝ)| ≤ a + b := by
    dsimp [a, b]
    linarith
  have hnonneg : 0 ≤ 1 + |((j + m).1 : ℝ)| + |((j + m).2 : ℝ)| := by positivity
  have hsq1 : (1 + |((j + m).1 : ℝ)| + |((j + m).2 : ℝ)|) ^ 2 ≤ (a + b) ^ 2 :=
    pow_le_pow_left₀ hnonneg hsum 2
  have hsq2 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
    nlinarith [sq_nonneg (a - b)]
  have hres := hsq1.trans hsq2
  simpa only [w, Prod.fst_add, Prod.snd_add] using hres

lemma w_ratio_le (j m : G) : w (j + m) / (w j * w m) ≤ 2 / w m + 2 / w j := by
  have hj : 0 < w j := w_pos j
  have hm : 0 < w m := w_pos m
  have hjm : 0 < w j * w m := mul_pos hj hm
  rw [div_add_div _ _ hm.ne' hj.ne', div_le_div_iff₀ hjm (mul_pos hm hj)]
  have h := w_add_le j m
  nlinarith

lemma w_sq_inv_le (k : G) :
    1 / w k ^ 2 ≤ (1 / (1 + |(k.1 : ℝ)|) ^ 2) * (1 / (1 + |(k.2 : ℝ)|) ^ 2) := by
  set a : ℝ := |(k.1 : ℝ)|
  set b : ℝ := |(k.2 : ℝ)|
  have ha : 0 ≤ a := abs_nonneg _
  have hb : 0 ≤ b := abs_nonneg _
  have h1 : (1 + a) * (1 + b) ≤ 1 + a + b + a * b := by linarith
  have h2 : 1 + a + b + a * b ≤ (1 + a + b) ^ 2 := by nlinarith
  have h3 : 0 < (1 + a) * (1 + b) := by positivity
  have h4 : ((1 + a) * (1 + b)) ^ 2 ≤ ((1 + a + b) ^ 2) ^ 2 :=
    pow_le_pow_left₀ h3.le (h1.trans h2) 2
  have h5 : (1 + a) ^ 2 * (1 + b) ^ 2 ≤ w k ^ 2 := by
    simpa [w, a, b, mul_pow] using h4
  have hpos : 0 < (1 + a) ^ 2 * (1 + b) ^ 2 := by positivity
  rw [one_div_mul_one_div]
  exact one_div_le_one_div_of_le hpos h5

lemma summable_one_div_one_add_abs_sq :
    Summable (fun n : ℤ => 1 / (1 + |(n : ℝ)|) ^ 2) := by
  have hnat : Summable (fun n : ℕ => 1 / (1 + (n : ℝ)) ^ 2) := by
    have h0 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.2 (by norm_num)
    have h1 : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ 2) :=
      (summable_nat_add_iff 1).2 h0
    refine h1.congr fun n => ?_
    push_cast; ring
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · refine hnat.congr fun n => ?_
    simp [abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n)]
  · refine hnat.congr fun n => ?_
    simp [abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n)]

lemma summable_inv_w_sq : Summable (fun k : G => 1 / w k ^ 2) := by
  let f : ℤ → ℝ := fun n => 1 / (1 + |(n : ℝ)|) ^ 2
  have hf : Summable f := summable_one_div_one_add_abs_sq
  have hf0 : ∀ n, 0 ≤ f n := fun n => by positivity
  set S : ℝ := ∑' n, f n
  have hS0 : 0 ≤ S := tsum_nonneg hf0
  have hprod : Summable (fun k : G => f k.1 * f k.2) := by
    refine summable_of_sum_le (c := S * S) (fun k => mul_nonneg (hf0 k.1) (hf0 k.2)) fun F => ?_
    let F1 := F.image Prod.fst
    let F2 := F.image Prod.snd
    have hsub : F ⊆ F1 ×ˢ F2 := fun k hk =>
      Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hk, Finset.mem_image_of_mem _ hk⟩
    calc ∑ k ∈ F, f k.1 * f k.2
        ≤ ∑ k ∈ F1 ×ˢ F2, f k.1 * f k.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => mul_nonneg (hf0 k.1) (hf0 k.2)
      _ = (∑ m ∈ F1, f m) * (∑ n ∈ F2, f n) := by
          rw [Finset.sum_product, Finset.sum_mul_sum]
      _ ≤ S * S := by
          refine mul_le_mul (hf.sum_le_tsum F1 (fun _ _ => hf0 _))
            (hf.sum_le_tsum F2 (fun _ _ => hf0 _))
            (Finset.sum_nonneg fun _ _ => hf0 _) hS0
  refine hprod.of_nonneg_of_le (fun k => by positivity) (fun k => w_sq_inv_le k)

def θ : ℝ := Real.sqrt 2

def σ (j m : G) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * θ * (j.2 : ℂ) * (m.1 : ℂ))

lemma norm_σ (j m : G) : ‖σ j m‖ = 1 := by
  unfold σ
  have h : 2 * Real.pi * Complex.I * θ * (j.2 : ℂ) * (m.1 : ℂ) =
      (((2 * Real.pi * θ * (j.2 : ℝ) * (m.1 : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

@[simp]
lemma σ_zero_left (m : G) : σ 0 m = 1 := by simp [σ]

@[simp]
lemma σ_zero_right (j : G) : σ j 0 = 1 := by simp [σ]

lemma σ_cocycle (u v z : G) : σ u v * σ (u + v) z = σ u (v + z) * σ v z := by
  simp only [σ, ← Complex.exp_add, Prod.fst_add, Prod.snd_add]
  congr 1
  push_cast
  ring

lemma σ_symm (j : G) : σ j (-j) = σ (-j) j := by
  simp only [σ, Prod.fst_neg, Prod.snd_neg]
  congr 1
  push_cast
  ring

/-! ### `H = ℓ²(ℤ × ℤ)` helpers and Young's convolution inequality -/

lemma h_norm_sq (u : H) : ‖u‖ ^ 2 = ∑' k, ‖u k‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) u
  simpa [Real.rpow_two] using h

lemma h_summable (u : H) : Summable fun k => ‖u k‖ ^ 2 := by
  have h := (lp.memℓp u).summable (p := 2) (by norm_num)
  simpa [Real.rpow_two] using h

lemma memℓp_of (f : G → ℂ) (hf : Summable fun k => ‖f k‖ ^ 2) : Memℓp f 2 := by
  apply memℓp_gen
  simpa [Real.rpow_two] using hf

lemma h_norm_le (u : H) (C : ℝ) (hC : 0 ≤ C) (h : ∑' k, ‖u k‖ ^ 2 ≤ C ^ 2) : ‖u‖ ≤ C := by
  apply lp.norm_le_of_tsum_le (p := 2) (by norm_num) hC
  simpa [Real.rpow_two] using h

lemma h_apply_norm_le (u : H) (k : G) : ‖u k‖ ≤ ‖u‖ := by
  have h1 : ‖u k‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [h_norm_sq]
    exact (h_summable u).le_tsum k (fun _ _ => sq_nonneg _)
  nlinarith [norm_nonneg (u k), norm_nonneg u]

lemma young_l1_l2 (α β : G → ℝ) (hα0 : ∀ j, 0 ≤ α j) (hβ0 : ∀ j, 0 ≤ β j)
    (hα : Summable α) (hβ : Summable fun j => β j ^ 2) :
    (∀ k, Summable fun j => α j * β (k - j)) ∧
    Summable (fun k => (∑' j, α j * β (k - j)) ^ 2) ∧
    ∑' k, (∑' j, α j * β (k - j)) ^ 2 ≤ (∑' j, α j) ^ 2 * ∑' j, β j ^ 2 := by
  set S : ℝ := ∑' j, α j
  set T : ℝ := ∑' j, β j ^ 2
  have hS0 : 0 ≤ S := tsum_nonneg hα0
  have hT0 : 0 ≤ T := tsum_nonneg (fun j => sq_nonneg _)
  have hpt : ∀ k, Summable fun j => α j * β (k - j) := by
    intro k
    refine (hα.mul_left (Real.sqrt T)).of_nonneg_of_le
      (fun j => mul_nonneg (hα0 j) (hβ0 (k - j))) fun j => ?_
    have hsq : β (k - j) ^ 2 ≤ T := hβ.le_tsum (k - j) (fun _ _ => sq_nonneg _)
    have hle : β (k - j) ≤ Real.sqrt T := Real.le_sqrt_of_sq_le hsq
    calc α j * β (k - j) ≤ α j * Real.sqrt T := mul_le_mul_of_nonneg_left hle (hα0 j)
      _ = Real.sqrt T * α j := mul_comm _ _
  have hfin : ∀ K : Finset G, ∑ k ∈ K, (∑' j, α j * β (k - j)) ^ 2 ≤ S ^ 2 * T := by
    intro K
    have htend : Tendsto (fun F : Finset G => ∑ k ∈ K, (∑ j ∈ F, α j * β (k - j)) ^ 2)
        atTop (𝓝 (∑ k ∈ K, (∑' j, α j * β (k - j)) ^ 2)) :=
      tendsto_finsetSum K fun k _ => ((hpt k).hasSum).pow 2
    refine le_of_tendsto htend (Eventually.of_forall fun F => ?_)
    have hcs : ∀ k ∈ K, (∑ j ∈ F, α j * β (k - j)) ^ 2 ≤ S * ∑ j ∈ F, α j * β (k - j) ^ 2 := by
      intro k _
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq F (fun j => Real.sqrt (α j))
        (fun j => Real.sqrt (α j) * β (k - j))
      have e1 : (∑ j ∈ F, Real.sqrt (α j) * (Real.sqrt (α j) * β (k - j))) =
          ∑ j ∈ F, α j * β (k - j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_assoc, Real.mul_self_sqrt (hα0 j)]
      have e2 : (∑ j ∈ F, Real.sqrt (α j) ^ 2) = ∑ j ∈ F, α j := by
        refine Finset.sum_congr rfl fun j _ => Real.sq_sqrt (hα0 j)
      have e3 : (∑ j ∈ F, (Real.sqrt (α j) * β (k - j)) ^ 2) =
          ∑ j ∈ F, α j * β (k - j) ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_pow, Real.sq_sqrt (hα0 j)]
      rw [e1, e2, e3] at hsq
      exact hsq.trans (mul_le_mul_of_nonneg_right (hα.sum_le_tsum F (fun _ _ => hα0 _))
        (Finset.sum_nonneg fun j _ => mul_nonneg (hα0 j) (sq_nonneg _)))
    calc ∑ k ∈ K, (∑ j ∈ F, α j * β (k - j)) ^ 2
        ≤ ∑ k ∈ K, S * ∑ j ∈ F, α j * β (k - j) ^ 2 := Finset.sum_le_sum hcs
      _ = S * ∑ j ∈ F, α j * ∑ k ∈ K, β (k - j) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.mul_sum]
      _ ≤ S * ∑ j ∈ F, α j * T := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hS0
          refine mul_le_mul_of_nonneg_left ?_ (hα0 j)
          have hinj : Function.Injective (fun k : G => k - j) := fun a b hab => sub_left_inj.mp hab
          calc ∑ k ∈ K, β (k - j) ^ 2
              = ∑ m ∈ K.image (fun k => k - j), β m ^ 2 := by
                rw [Finset.sum_image (fun a _ b _ h => hinj h)]
            _ ≤ T := hβ.sum_le_tsum _ (fun _ _ => sq_nonneg _)
      _ = (S * T) * ∑ j ∈ F, α j := by rw [← Finset.sum_mul]; ring
      _ ≤ (S * T) * S := mul_le_mul_of_nonneg_left (hα.sum_le_tsum F (fun _ _ => hα0 _))
            (mul_nonneg hS0 hT0)
      _ = S ^ 2 * T := by ring
  have hs : Summable fun k => (∑' j, α j * β (k - j)) ^ 2 :=
    summable_of_sum_le (fun _ => sq_nonneg _) hfin
  exact ⟨hpt, hs, hs.tsum_le_of_sum_le hfin⟩

lemma summable_norm_div_w (u : H) :
    Summable (fun j : G => ‖u j‖ / w j) ∧
    ∑' j : G, ‖u j‖ / w j ≤ ‖u‖ * Real.sqrt (∑' k : G, 1 / w k ^ 2) := by
  have hu := h_summable u
  have hw := summable_inv_w_sq
  have hfin : ∀ F : Finset G, ∑ j ∈ F, ‖u j‖ / w j ≤ ‖u‖ * Real.sqrt (∑' k : G, 1 / w k ^ 2) := by
    intro F
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq F (fun j => ‖u j‖) (fun j => 1 / w j)
    have e1 : (∑ j ∈ F, ‖u j‖ * (1 / w j)) = ∑ j ∈ F, ‖u j‖ / w j := by
      refine Finset.sum_congr rfl fun j _ => by ring
    have e2 : (∑ j ∈ F, (1 / w j) ^ 2) = ∑ j ∈ F, 1 / w j ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [e1, e2] at hcs
    have huF : ∑ j ∈ F, ‖u j‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [h_norm_sq]; exact hu.sum_le_tsum F (fun _ _ => sq_nonneg _)
    have hwF : ∑ j ∈ F, 1 / w j ^ 2 ≤ ∑' k, 1 / w k ^ 2 :=
      hw.sum_le_tsum F (fun _ _ => by positivity)
    have hsq : (∑ j ∈ F, ‖u j‖ / w j) ^ 2 ≤ (‖u‖ * Real.sqrt (∑' k : G, 1 / w k ^ 2)) ^ 2 := by
      calc (∑ j ∈ F, ‖u j‖ / w j) ^ 2
          ≤ (∑ j ∈ F, ‖u j‖ ^ 2) * (∑ j ∈ F, 1 / w j ^ 2) := hcs
        _ ≤ ‖u‖ ^ 2 * (∑' k, 1 / w k ^ 2) :=
            mul_le_mul huF hwF (Finset.sum_nonneg fun _ _ => by positivity) (sq_nonneg _)
        _ = (‖u‖ * Real.sqrt (∑' k : G, 1 / w k ^ 2)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (tsum_nonneg fun _ => by positivity)]
    have hR : 0 ≤ ‖u‖ * Real.sqrt (∑' k : G, 1 / w k ^ 2) := by positivity
    nlinarith [Finset.sum_nonneg (s := F) (fun j _ => div_nonneg (norm_nonneg (u j)) (w_pos j).le)]
  have hs : Summable fun j => ‖u j‖ / w j :=
    summable_of_sum_le (fun j => div_nonneg (norm_nonneg _) (w_pos j).le) hfin
  exact ⟨hs, hs.tsum_le_of_sum_le hfin⟩

/-! ### Weighted twisted convolution multiplication on `H` -/

def C_w : ℝ := 4 * Real.sqrt (∑' k : G, 1 / w k ^ 2)

lemma C_w_pos : 0 < C_w := by
  unfold C_w
  have h1 : 0 < 1 / w 0 ^ 2 := by rw [w_zero]; norm_num
  have h2 : 0 < ∑' k : G, 1 / w k ^ 2 :=
    lt_of_lt_of_le h1 (summable_inv_w_sq.le_tsum 0 (fun _ _ => by positivity))
  positivity

def mulTerm (u v : H) (k j : G) : ℂ :=
  u j * v (k - j) * ((w k / (w j * w (k - j)) : ℝ) : ℂ) * σ j (k - j)

lemma norm_mulTerm (u v : H) (k j : G) :
    ‖mulTerm u v k j‖ ≤
      2 * ((‖u j‖ / w j) * ‖v (k - j)‖) + 2 * (‖u j‖ * (‖v (k - j)‖ / w (k - j))) := by
  unfold mulTerm
  rw [norm_mul, norm_mul, norm_mul, norm_σ, mul_one, Complex.norm_real, Real.norm_of_nonneg]
  · have hr := w_ratio_le j (k - j)
    have hjmk : j + (k - j) = k := by abel
    rw [hjmk] at hr
    have hmul : 0 ≤ ‖u j‖ * ‖v (k - j)‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    calc ‖u j‖ * ‖v (k - j)‖ * (w k / (w j * w (k - j)))
        ≤ ‖u j‖ * ‖v (k - j)‖ * (2 / w (k - j) + 2 / w j) := mul_le_mul_of_nonneg_left hr hmul
      _ = 2 * ((‖u j‖ / w j) * ‖v (k - j)‖) + 2 * (‖u j‖ * (‖v (k - j)‖ / w (k - j))) := by
          ring
  · exact div_nonneg (w_pos k).le (mul_pos (w_pos j) (w_pos (k - j))).le

lemma hmul_summable_bound (u v : H) :
    (∀ k, Summable fun j => mulTerm u v k j) ∧
    Summable (fun k => ‖∑' j, mulTerm u v k j‖ ^ 2) ∧
    ∑' k, ‖∑' j, mulTerm u v k j‖ ^ 2 ≤ (C_w * ‖u‖ * ‖v‖) ^ 2 := by
  set M : ℝ := Real.sqrt (∑' k : G, 1 / w k ^ 2)
  obtain ⟨hu1s, hu1b⟩ := summable_norm_div_w u
  obtain ⟨hv1s, hv1b⟩ := summable_norm_div_w v
  have y1 := young_l1_l2 (fun j => ‖u j‖ / w j) (fun j => ‖v j‖)
    (fun j => div_nonneg (norm_nonneg _) (w_pos j).le) (fun j => norm_nonneg _)
    hu1s (h_summable v)
  have y2 := young_l1_l2 (fun j => ‖v j‖ / w j) (fun j => ‖u j‖)
    (fun j => div_nonneg (norm_nonneg _) (w_pos j).le) (fun j => norm_nonneg _)
    hv1s (h_summable u)
  have hpt : ∀ k, Summable fun j => ‖mulTerm u v k j‖ := by
    intro k
    have hs2 : Summable fun j => ‖u j‖ * (‖v (k - j)‖ / w (k - j)) := by
      rw [← (Equiv.subLeft k).summable_iff]
      refine (y2.1 k).congr fun j => ?_
      simp [Equiv.subLeft_apply, sub_sub_cancel, mul_comm]
    refine ((y1.1 k).mul_left 2 |>.add (hs2.mul_left 2)).of_nonneg_of_le
      (fun j => norm_nonneg _) (norm_mulTerm u v k)
  have hptC : ∀ k, Summable fun j => mulTerm u v k j := fun k => (hpt k).of_norm
  have hle_k : ∀ k, ‖∑' j, mulTerm u v k j‖ ^ 2 ≤
      8 * (∑' j, (‖u j‖ / w j) * ‖v (k - j)‖) ^ 2 +
      8 * (∑' m, (‖v m‖ / w m) * ‖u (k - m)‖) ^ 2 := by
    intro k
    have hnorm : ‖∑' j, mulTerm u v k j‖ ≤ ∑' j, ‖mulTerm u v k j‖ :=
      norm_tsum_le_tsum_norm (hpt k)
    have hs2 : Summable fun j => ‖u j‖ * (‖v (k - j)‖ / w (k - j)) := by
      rw [← (Equiv.subLeft k).summable_iff]
      exact (y2.1 k).congr fun j => by simp [Equiv.subLeft_apply, sub_sub_cancel, mul_comm]
    have e2 : ∑' j, ‖u j‖ * (‖v (k - j)‖ / w (k - j)) = ∑' m, (‖v m‖ / w m) * ‖u (k - m)‖ := by
      rw [← (Equiv.subLeft k).tsum_eq]
      congr 1; funext j; simp [Equiv.subLeft_apply, sub_sub_cancel, mul_comm]
    have hsum : ∑' j, ‖mulTerm u v k j‖ ≤
        2 * (∑' j, (‖u j‖ / w j) * ‖v (k - j)‖) + 2 * (∑' m, (‖v m‖ / w m) * ‖u (k - m)‖) := by
      calc ∑' j, ‖mulTerm u v k j‖
          ≤ ∑' j, (2 * ((‖u j‖ / w j) * ‖v (k - j)‖) +
              2 * (‖u j‖ * (‖v (k - j)‖ / w (k - j)))) :=
            (hpt k).tsum_le_tsum (norm_mulTerm u v k)
              (((y1.1 k).mul_left 2).add (hs2.mul_left 2))
        _ = 2 * (∑' j, (‖u j‖ / w j) * ‖v (k - j)‖) +
              2 * (∑' j, ‖u j‖ * (‖v (k - j)‖ / w (k - j))) := by
            rw [Summable.tsum_add ((y1.1 k).mul_left 2) (hs2.mul_left 2),
              tsum_mul_left, tsum_mul_left]
        _ = 2 * (∑' j, (‖u j‖ / w j) * ‖v (k - j)‖) +
              2 * (∑' m, (‖v m‖ / w m) * ‖u (k - m)‖) := by rw [e2]
    have h0 : 0 ≤ ‖∑' j, mulTerm u v k j‖ := norm_nonneg _
    have h1 := hnorm.trans hsum
    have ha : 0 ≤ ∑' j, (‖u j‖ / w j) * ‖v (k - j)‖ :=
      tsum_nonneg fun j => mul_nonneg (div_nonneg (norm_nonneg _) (w_pos j).le) (norm_nonneg _)
    have hb : 0 ≤ ∑' m, (‖v m‖ / w m) * ‖u (k - m)‖ :=
      tsum_nonneg fun m => mul_nonneg (div_nonneg (norm_nonneg _) (w_pos m).le) (norm_nonneg _)
    nlinarith [sq_nonneg ((∑' j, (‖u j‖ / w j) * ‖v (k - j)‖) -
      (∑' m, (‖v m‖ / w m) * ‖u (k - m)‖))]
  have hs_final : Summable fun k => ‖∑' j, mulTerm u v k j‖ ^ 2 :=
    ((y1.2.1.mul_left 8).add (y2.2.1.mul_left 8)).of_nonneg_of_le (fun _ => sq_nonneg _) hle_k
  have htsum : ∑' k, ‖∑' j, mulTerm u v k j‖ ^ 2 ≤ (C_w * ‖u‖ * ‖v‖) ^ 2 := by
    have h1 : ∑' k, ‖∑' j, mulTerm u v k j‖ ^ 2 ≤
        8 * ∑' k, (∑' j, (‖u j‖ / w j) * ‖v (k - j)‖) ^ 2 +
        8 * ∑' k, (∑' m, (‖v m‖ / w m) * ‖u (k - m)‖) ^ 2 := by
      calc ∑' k, ‖∑' j, mulTerm u v k j‖ ^ 2
          ≤ ∑' k, (8 * (∑' j, (‖u j‖ / w j) * ‖v (k - j)‖) ^ 2 +
              8 * (∑' m, (‖v m‖ / w m) * ‖u (k - m)‖) ^ 2) :=
            hs_final.tsum_le_tsum hle_k ((y1.2.1.mul_left 8).add (y2.2.1.mul_left 8))
        _ = _ := by
            rw [Summable.tsum_add (y1.2.1.mul_left 8) (y2.2.1.mul_left 8),
              tsum_mul_left, tsum_mul_left]
    have b1 : (∑' j, ‖u j‖ / w j) ^ 2 * (∑' j, ‖v j‖ ^ 2) ≤ (‖u‖ * M) ^ 2 * ‖v‖ ^ 2 := by
      rw [← h_norm_sq]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (tsum_nonneg fun _ => div_nonneg (norm_nonneg _) (w_pos _).le) hu1b 2)
        (sq_nonneg _)
    have b2 : (∑' j, ‖v j‖ / w j) ^ 2 * (∑' j, ‖u j‖ ^ 2) ≤ (‖v‖ * M) ^ 2 * ‖u‖ ^ 2 := by
      rw [← h_norm_sq]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (tsum_nonneg fun _ => div_nonneg (norm_nonneg _) (w_pos _).le) hv1b 2)
        (sq_nonneg _)
    have h4 : C_w = 4 * M := rfl
    calc ∑' k, ‖∑' j, mulTerm u v k j‖ ^ 2
        ≤ 8 * ((‖u‖ * M) ^ 2 * ‖v‖ ^ 2) + 8 * ((‖v‖ * M) ^ 2 * ‖u‖ ^ 2) := by
          linarith [y1.2.2, y2.2.2, b1, b2]
      _ = (4 * M * ‖u‖ * ‖v‖) ^ 2 := by ring
      _ = (C_w * ‖u‖ * ‖v‖) ^ 2 := by rw [← h4]
  exact ⟨hptC, hs_final, htsum⟩

def hmul (u v : H) : H :=
  ⟨fun k => ∑' j, mulTerm u v k j, memℓp_of _ (hmul_summable_bound u v).2.1⟩

lemma hmul_apply_term (u v : H) (k : G) :
    hmul u v k = ∑' j, mulTerm u v k j := rfl

lemma hmul_apply (u v : H) (k : G) :
    hmul u v k = ∑' j, u j * v (k - j) * ((w k / (w j * w (k - j)) : ℝ) : ℂ) * σ j (k - j) :=
  rfl

lemma hmul_norm_le (u v : H) : ‖hmul u v‖ ≤ C_w * ‖u‖ * ‖v‖ := by
  refine h_norm_le (hmul u v) (C_w * ‖u‖ * ‖v‖) ?_ (hmul_summable_bound u v).2.2
  exact mul_nonneg (mul_nonneg C_w_pos.le (norm_nonneg _)) (norm_nonneg _)

def deltaFun (k m : G) : ℂ := if m = k then 1 else 0

lemma delta_mem (k : G) : Memℓp (deltaFun k) 2 := by
  refine memℓp_of _ (summable_of_ne_finset_zero (s := {k}) fun m hm => ?_)
  simp [deltaFun, Finset.mem_singleton.not.mp hm]

def δ (k : G) : H := ⟨deltaFun k, delta_mem k⟩

@[simp]
lemma δ_apply (k m : G) : δ k m = if m = k then 1 else 0 := rfl

lemma norm_δ (k : G) : ‖δ k‖ = 1 := by
  have hsq : ‖δ k‖ ^ 2 = 1 := by
    rw [h_norm_sq]
    have : (fun m => ‖δ k m‖ ^ 2) = fun m => if m = k then (1 : ℝ) else 0 := by
      funext m
      by_cases hm : m = k <;> simp [δ_apply, hm]
    rw [this, tsum_ite_eq]
  nlinarith [norm_nonneg (δ k)]

abbrev e0 : H := δ 0

lemma e0_hmul (u : H) : hmul e0 u = u := by
  ext k
  rw [hmul_apply]
  have : (fun j : G => e0 j * u (k - j) * ((w k / (w j * w (k - j)) : ℝ) : ℂ) * σ j (k - j)) =
      fun j => if j = 0 then u k else 0 := by
    funext j
    by_cases hj : j = 0
    · subst hj; simp [e0, w_zero, div_self (w_pos k).ne']
    · simp [e0, hj]
  rw [this, tsum_ite_eq]

lemma hmul_e0 (u : H) : hmul u e0 = u := by
  ext k
  rw [hmul_apply]
  have : (fun j : G => u j * e0 (k - j) * ((w k / (w j * w (k - j)) : ℝ) : ℂ) * σ j (k - j)) =
      fun j => if j = k then u k else 0 := by
    funext j
    by_cases hj : j = k
    · subst hj; simp [e0, w_zero, div_self (w_pos j).ne']
    · have hne : k - j ≠ 0 := sub_ne_zero.2 (Ne.symm hj)
      simp [e0, hj, hne]
  rw [this, tsum_ite_eq]

lemma hmul_add (u v z : H) : hmul u (v + z) = hmul u v + hmul u z := by
  ext k
  rw [lp.coeFn_add, Pi.add_apply, hmul_apply_term, hmul_apply_term, hmul_apply_term]
  have hs1 := (hmul_summable_bound u v).1 k
  have hs2 := (hmul_summable_bound u z).1 k
  rw [← hs1.tsum_add hs2]
  congr 1; funext j
  simp only [mulTerm, lp.coeFn_add, Pi.add_apply]
  ring

lemma add_hmul (u v z : H) : hmul (u + v) z = hmul u z + hmul v z := by
  ext k
  rw [lp.coeFn_add, Pi.add_apply, hmul_apply_term, hmul_apply_term, hmul_apply_term]
  have hs1 := (hmul_summable_bound u z).1 k
  have hs2 := (hmul_summable_bound v z).1 k
  rw [← hs1.tsum_add hs2]
  congr 1; funext j
  simp only [mulTerm, lp.coeFn_add, Pi.add_apply]
  ring

lemma smul_hmul (c : ℂ) (u v : H) : hmul (c • u) v = c • hmul u v := by
  ext k
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hmul_apply, hmul_apply, ← tsum_mul_left]
  congr 1; funext j
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  ring

lemma hmul_smul (c : ℂ) (u v : H) : hmul u (c • v) = c • hmul u v := by
  ext k
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hmul_apply, hmul_apply, ← tsum_mul_left]
  congr 1; funext j
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  ring

lemma hmul_assoc (u v z : H) : hmul (hmul u v) z = hmul u (hmul v z) := by
  ext k
  let F : G × G → ℂ := fun p =>
    u p.1 * v p.2 * z (k - p.1 - p.2) *
      ((w k / (w p.1 * w p.2 * w (k - p.1 - p.2)) : ℝ) : ℂ) *
      σ p.1 p.2 * σ (p.1 + p.2) (k - p.1 - p.2)
  obtain ⟨hu1s, _⟩ := summable_norm_div_w u
  obtain ⟨hv1s, _⟩ := summable_norm_div_w v
  have hprod : Summable fun p : G × G => (‖u p.1‖ / w p.1) * (‖v p.2‖ / w p.2) := by
    set Su := ∑' j, ‖u j‖ / w j
    set Sv := ∑' m, ‖v m‖ / w m
    have hSu : 0 ≤ Su := tsum_nonneg fun j => div_nonneg (norm_nonneg _) (w_pos j).le
    refine summable_of_sum_le (c := Su * Sv)
      (fun p => mul_nonneg (div_nonneg (norm_nonneg _) (w_pos p.1).le)
        (div_nonneg (norm_nonneg _) (w_pos p.2).le)) fun S => ?_
    let S1 := S.image Prod.fst
    let S2 := S.image Prod.snd
    calc ∑ p ∈ S, (‖u p.1‖ / w p.1) * (‖v p.2‖ / w p.2)
        ≤ ∑ p ∈ S1 ×ˢ S2, (‖u p.1‖ / w p.1) * (‖v p.2‖ / w p.2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun p hp =>
            Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩)
            (fun p _ _ => mul_nonneg (div_nonneg (norm_nonneg _) (w_pos p.1).le)
              (div_nonneg (norm_nonneg _) (w_pos p.2).le))
      _ = (∑ j ∈ S1, ‖u j‖ / w j) * (∑ m ∈ S2, ‖v m‖ / w m) := by
          rw [Finset.sum_product, Finset.sum_mul_sum]
      _ ≤ Su * Sv := mul_le_mul
          (hu1s.sum_le_tsum S1 fun _ _ => div_nonneg (norm_nonneg _) (w_pos _).le)
          (hv1s.sum_le_tsum S2 fun _ _ => div_nonneg (norm_nonneg _) (w_pos _).le)
          (Finset.sum_nonneg fun _ _ => div_nonneg (norm_nonneg _) (w_pos _).le) hSu
  have hF_summable : Summable F := by
    refine (hprod.mul_left (w k * ‖z‖)).of_norm_bounded fun p => ?_
    dsimp [F]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_σ, norm_σ, mul_one, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (div_nonneg (w_pos k).le
        (mul_pos (mul_pos (w_pos p.1) (w_pos p.2)) (w_pos (k - p.1 - p.2))).le)]
    have hz : ‖z (k - p.1 - p.2)‖ ≤ ‖z‖ := h_apply_norm_le z _
    have hw : 1 ≤ w (k - p.1 - p.2) := one_le_w _
    have hdiv : w k / (w p.1 * w p.2 * w (k - p.1 - p.2)) ≤ w k / (w p.1 * w p.2) := by
      refine div_le_div_of_nonneg_left (w_pos k).le (mul_pos (w_pos p.1) (w_pos p.2)) ?_
      exact le_mul_of_one_le_right (mul_pos (w_pos p.1) (w_pos p.2)).le hw
    calc ‖u p.1‖ * ‖v p.2‖ * ‖z (k - p.1 - p.2)‖ * (w k / (w p.1 * w p.2 * w (k - p.1 - p.2)))
        ≤ ‖u p.1‖ * ‖v p.2‖ * ‖z‖ * (w k / (w p.1 * w p.2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hz (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
            hdiv (div_nonneg (w_pos k).le
              (mul_pos (mul_pos (w_pos p.1) (w_pos p.2)) (w_pos _)).le)
            (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
      _ = w k * ‖z‖ * ((‖u p.1‖ / w p.1) * (‖v p.2‖ / w p.2)) := by ring
  have hL : hmul (hmul u v) z k = ∑' p : G × G, F p := by
    rw [hmul_apply]
    have e1 : (fun r => hmul u v r * z (k - r) * ((w k / (w r * w (k - r)) : ℝ) : ℂ) * σ r (k - r)) =
        fun r => ∑' j, u j * v (r - j) * z (k - r) *
          ((w k / (w j * w (r - j) * w (k - r)) : ℝ) : ℂ) * σ j (r - j) * σ r (k - r) := by
      funext r
      rw [hmul_apply, ← tsum_mul_right, ← tsum_mul_right, ← tsum_mul_right]
      congr 1; funext j
      have hwr : (w r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (w_pos r).ne'
      calc u j * v (r - j) * ((w r / (w j * w (r - j)) : ℝ) : ℂ) * σ j (r - j) *
              z (k - r) * ((w k / (w r * w (k - r)) : ℝ) : ℂ) * σ r (k - r)
          = u j * v (r - j) * z (k - r) *
              (((w r / (w j * w (r - j)) : ℝ) : ℂ) * ((w k / (w r * w (k - r)) : ℝ) : ℂ)) *
              σ j (r - j) * σ r (k - r) := by ring
        _ = _ := by
              congr 3
              push_cast
              field_simp [hwr]
    rw [e1]
    let Φ : G × G ≃ G × G :=
      { toFun := fun p => (p.1 + p.2, p.1)
        invFun := fun q => (q.2, q.1 - q.2)
        left_inv := fun p => by ext <;> simp
        right_inv := fun q => by ext <;> simp }
    have hF_Φ : Summable (fun q : G × G => F (Φ.symm q)) := Φ.symm.summable_iff.2 hF_summable
    have hF_eq : (fun q : G × G => F (Φ.symm q)) = fun q : G × G =>
        u q.2 * v (q.1 - q.2) * z (k - q.1) *
          ((w k / (w q.2 * w (q.1 - q.2) * w (k - q.1)) : ℝ) : ℂ) *
          σ q.2 (q.1 - q.2) * σ q.1 (k - q.1) := by
      funext q
      dsimp [F, Φ]
      have hsub : k - q.2 - (q.1 - q.2) = k - q.1 := by abel
      have hadd : q.2 + (q.1 - q.2) = q.1 := by abel
      rw [hsub, hadd]
    have hF_pt : ∀ r j : G, u j * v (r - j) * z (k - r) *
        ((w k / (w j * w (r - j) * w (k - r)) : ℝ) : ℂ) * σ j (r - j) * σ r (k - r) =
        F (Φ.symm (r, j)) := fun r j => (congrFun hF_eq (r, j)).symm
    calc ∑' r, ∑' j, u j * v (r - j) * z (k - r) *
            ((w k / (w j * w (r - j) * w (k - r)) : ℝ) : ℂ) * σ j (r - j) * σ r (k - r)
        = ∑' r, ∑' j, F (Φ.symm (r, j)) := by
          refine tsum_congr fun r => tsum_congr fun j => hF_pt r j
      _ = ∑' q : G × G, F (Φ.symm q) := hF_Φ.tsum_prod.symm
      _ = ∑' p : G × G, F p := Φ.symm.tsum_eq F
  have hR : hmul u (hmul v z) k = ∑' p : G × G, F p := by
    rw [hmul_apply]
    have e2 : (fun j => u j * hmul v z (k - j) * ((w k / (w j * w (k - j)) : ℝ) : ℂ) * σ j (k - j)) =
        fun j => ∑' m, F (j, m) := by
      funext j
      rw [hmul_apply, ← tsum_mul_left, ← tsum_mul_right, ← tsum_mul_right]
      congr 1; funext m
      dsimp [F]
      have hwkj : (w (k - j) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (w_pos (k - j)).ne'
      have hcoc := σ_cocycle j m (k - j - m)
      have hsub : m + (k - j - m) = k - j := by abel
      rw [hsub] at hcoc
      have hphase : σ j (k - j) * σ m (k - j - m) = σ j m * σ (j + m) (k - j - m) := hcoc.symm
      calc u j * (v m * z (k - j - m) * ((w (k - j) / (w m * w (k - j - m)) : ℝ) : ℂ) *
              σ m (k - j - m)) * ((w k / (w j * w (k - j)) : ℝ) : ℂ) * σ j (k - j)
          = u j * v m * z (k - j - m) *
              (((w (k - j) / (w m * w (k - j - m)) : ℝ) : ℂ) *
                ((w k / (w j * w (k - j)) : ℝ) : ℂ)) *
              (σ j (k - j) * σ m (k - j - m)) := by ring
        _ = u j * v m * z (k - j - m) *
              ((w k / (w j * w m * w (k - j - m)) : ℝ) : ℂ) *
              (σ j m * σ (j + m) (k - j - m)) := by
              rw [hphase]
              congr 1; congr 1
              push_cast
              field_simp [hwkj]
        _ = _ := by ring
    rw [e2, ← hF_summable.tsum_prod]
  rw [hL, hR]

lemma hmul_sum_right {ι : Type*} (s : Finset ι) (u : H) (f : ι → H) :
    hmul u (∑ i ∈ s, f i) = ∑ i ∈ s, hmul u (f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    ext k; simp [hmul_apply]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, hmul_add, ih, Finset.sum_insert hi]

lemma sum_hmul_left {ι : Type*} (s : Finset ι) (f : ι → H) (v : H) :
    hmul (∑ i ∈ s, f i) v = ∑ i ∈ s, hmul (f i) v := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    ext k; simp [hmul_apply]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, add_hmul, ih, Finset.sum_insert hi]

/-! ### Realization of `A` as a closed subalgebra of `H →L[ℂ] H` -/

def L_op (u : H) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := hmul u
      map_add' := hmul_add u
      map_smul' := fun c v => by simp [hmul_smul] }
    (C_w * ‖u‖)
    (fun v => hmul_norm_le u v)

@[simp]
lemma L_op_apply (u v : H) : L_op u v = hmul u v := rfl

lemma L_op_add (u v : H) : L_op (u + v) = L_op u + L_op v := by
  ext w' k; simp [add_hmul]

lemma L_op_smul (c : ℂ) (u : H) : L_op (c • u) = c • L_op u := by
  ext w' k; simp [smul_hmul]

lemma L_op_mul (u v : H) : L_op (hmul u v) = (L_op u).comp (L_op v) := by
  ext w' k; simp [hmul_assoc]

lemma L_op_e0 : L_op e0 = 1 := by
  ext v k; simp [e0_hmul]

def L : H →L[ℂ] (H →L[ℂ] H) :=
  LinearMap.mkContinuous
    { toFun := L_op
      map_add' := L_op_add
      map_smul' := fun c u => by simp [L_op_smul] }
    C_w
    (fun u => ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg C_w_pos.le (norm_nonneg u))
      (fun v => hmul_norm_le u v))

lemma L_norm_ge (u : H) : ‖u‖ ≤ ‖L u‖ := by
  calc ‖u‖ = ‖L u e0‖ := by simp [L, hmul_e0]
    _ ≤ ‖L u‖ * ‖e0‖ := ContinuousLinearMap.le_opNorm (L u) e0
    _ = ‖L u‖ := by rw [norm_δ, mul_one]

def A_sub : Subalgebra ℂ (H →L[ℂ] H) where
  carrier := Set.range L
  mul_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨hmul u v, L_op_mul u v⟩
  one_mem' := ⟨e0, L_op_e0⟩
  add_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨u + v, L.map_add u v⟩
  zero_mem' := ⟨0, L.map_zero⟩
  algebraMap_mem' c := ⟨c • e0, by
    rw [L.map_smul, show L e0 = (1 : H →L[ℂ] H) from L_op_e0]
    ext v; simp [Algebra.smul_def]⟩

lemma isClosed_A_sub : IsClosed (A_sub : Set (H →L[ℂ] H)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro T_seq T hmem htend
  choose u_seq hu_seq using hmem
  have hcauchyT : CauchySeq T_seq := htend.cauchySeq
  have hcauchyU : CauchySeq u_seq := by
    rw [Metric.cauchySeq_iff] at hcauchyT ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchyT ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have hle : dist (u_seq m) (u_seq n) ≤ dist (T_seq m) (T_seq n) := by
      rw [dist_eq_norm, dist_eq_norm, ← hu_seq m, ← hu_seq n, ← map_sub]
      exact L_norm_ge _
    exact lt_of_le_of_lt hle (hN m hm n hn)
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hcauchyU
  have hlu : Tendsto (fun n => L (u_seq n)) atTop (𝓝 (L u)) :=
    L.continuous.continuousAt.tendsto.comp hu
  have hT : Tendsto T_seq atTop (𝓝 (L u)) := by
    simpa only [hu_seq] using hlu
  have hT_eq : T = L u := tendsto_nhds_unique htend hT
  exact ⟨u, hT_eq.symm⟩

abbrev A := ↥A_sub

instance : CompleteSpace A := isClosed_A_sub.completeSpace_coe

instance : Nontrivial A :=
  ⟨⟨1, 0, fun h => by
    have h1 := congrArg (fun a : A => (a : H →L[ℂ] H) e0) h
    have he0 : e0 ≠ 0 := fun hz => by simpa [hz] using norm_δ 0
    exact he0 (by simpa using h1)⟩⟩

lemma norm_one_A : ‖(1 : A)‖ = 1 := by
  have h1 : ‖(1 : H →L[ℂ] H)‖ = 1 := by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp) ?_
    have h := ContinuousLinearMap.le_opNorm (1 : H →L[ℂ] H) e0
    simpa [norm_δ] using h
  exact h1

instance : NormOneClass A := ⟨norm_one_A⟩

def L_A : H →L[ℂ] A :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨L u, u, rfl⟩
      map_add' := fun u v => Subtype.ext (L.map_add u v)
      map_smul' := fun c u => Subtype.ext (L.map_smul c u) }
    C_w
    (fun u => by
      change ‖L u‖ ≤ C_w * ‖u‖
      exact ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg C_w_pos.le (norm_nonneg u))
        (fun v => hmul_norm_le u v))

@[simp]
lemma L_A_coe (u : H) : ((L_A u : A) : H →L[ℂ] H) = L u := rfl

lemma L_A_e0 : L_A e0 = 1 := Subtype.ext L_op_e0

lemma L_A_mul (u v : H) : L_A (hmul u v) = L_A u * L_A v := Subtype.ext (L_op_mul u v)

lemma L_A_norm_ge (u : H) : ‖u‖ ≤ ‖L_A u‖ := L_norm_ge u

lemma L_A_norm_le (u : H) : ‖L_A u‖ ≤ C_w * ‖u‖ := by
  change ‖L u‖ ≤ C_w * ‖u‖
  exact ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg C_w_pos.le (norm_nonneg u))
    (fun v => hmul_norm_le u v)

def getH (a : A) : H := Classical.choose a.2

lemma L_A_getH (a : A) : L_A (getH a) = a :=
  Subtype.ext (Classical.choose_spec a.2)

lemma getH_L_A (u : H) : getH (L_A u) = u := by
  have h1 : L (getH (L_A u)) = L u := congrArg Subtype.val (L_A_getH (L_A u))
  have h2 : ‖getH (L_A u) - u‖ = 0 := by
    have := L_norm_ge (getH (L_A u) - u)
    rw [map_sub, h1, sub_self, norm_zero] at this
    exact le_antisymm this (norm_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 h2)

lemma getH_add (a b : A) : getH (a + b) = getH a + getH b := by
  have h := congrArg getH (show L_A (getH a + getH b) = a + b by
    rw [L_A.map_add, L_A_getH, L_A_getH])
  rw [getH_L_A] at h
  exact h.symm

lemma getH_smul (c : ℂ) (a : A) : getH (c • a) = c • getH a := by
  have h := congrArg getH (show L_A (c • getH a) = c • a by
    rw [L_A.map_smul, L_A_getH])
  rw [getH_L_A] at h
  exact h.symm

def getH_lin : A →ₗ[ℂ] H where
  toFun := getH
  map_add' := getH_add
  map_smul' := fun c a => getH_smul c a

def L_equiv : H ≃L[ℂ] A where
  toLinearMap := L_A.toLinearMap
  invFun := getH
  left_inv := getH_L_A
  right_inv := L_A_getH
  continuous_toFun := L_A.continuous
  continuous_invFun :=
    (LinearMap.mkContinuous getH_lin 1
      (fun a => by
        rw [one_mul]
        calc ‖getH_lin a‖ = ‖getH a‖ := rfl
          _ ≤ ‖L_A (getH a)‖ := L_A_norm_ge _
          _ = ‖a‖ := by rw [L_A_getH])).continuous

/-! ### Simplicity of `A` -/

lemma isUnit_of_norm_sub_one_lt_one_gen {R : Type*} [NormedRing R] [CompleteSpace R]
    (h1norm : ‖(1 : R)‖ = 1) {a : R} (h : ‖a - 1‖ < 1) : IsUnit a := by
  set r : R := 1 - a
  have hr : ‖r‖ < 1 := by
    dsimp [r]
    rwa [norm_sub_rev]
  have hpow : ∀ n : ℕ, ‖r ^ n‖ ≤ ‖r‖ ^ n := by
    intro n
    induction n with
    | zero => simp [h1norm]
    | succ k ih =>
      rw [pow_succ, pow_succ]
      exact (norm_mul_le (r ^ k) r).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg r))
  have hs : Summable fun n : ℕ => r ^ n :=
    ((summable_geometric_of_lt_one (norm_nonneg r) hr).of_nonneg_of_le
      (fun _ => norm_nonneg _) hpow).of_norm
  set s : R := ∑' n : ℕ, r ^ n
  have hs_mul_left : r * s = ∑' n : ℕ, r ^ (n + 1) := by
    rw [← hs.tsum_mul_left]
    exact tsum_congr fun n => (pow_succ' r n).symm
  have hs_mul_right : s * r = ∑' n : ℕ, r ^ (n + 1) := by
    rw [← hs.tsum_mul_right]
    exact tsum_congr fun n => (pow_succ r n).symm
  have hsplit : s = 1 + ∑' n : ℕ, r ^ (n + 1) := by
    simpa using hs.tsum_eq_zero_add
  have ha : a = 1 - r := by simp [r]
  have h1 : a * s = 1 := by
    calc a * s = (1 - r) * s := by rw [ha]
      _ = s - r * s := by rw [sub_mul, one_mul]
      _ = (1 + ∑' n : ℕ, r ^ (n + 1)) - ∑' n : ℕ, r ^ (n + 1) := by
          rw [← hsplit, hs_mul_left]
      _ = 1 := add_sub_cancel_right _ _
  have h2 : s * a = 1 := by
    calc s * a = s * (1 - r) := by rw [ha]
      _ = s - s * r := by rw [mul_sub, mul_one]
      _ = (1 + ∑' n : ℕ, r ^ (n + 1)) - ∑' n : ℕ, r ^ (n + 1) := by
          rw [← hsplit, hs_mul_right]
      _ = 1 := add_sub_cancel_right _ _
  exact ⟨⟨a, s, h1, h2⟩, rfl⟩

lemma isUnit_of_norm_sub_one_lt_one {a : A} (h : ‖a - 1‖ < 1) : IsUnit a :=
  isUnit_of_norm_sub_one_lt_one_gen norm_one_A h

def adjFun (u : H) (k : G) : ℂ :=
  star (u (-k)) * Complex.exp (2 * Real.pi * Complex.I * θ * (k.2 : ℂ) * (k.1 : ℂ))

lemma adj_mem (u : H) : Memℓp (adjFun u) 2 := by
  refine memℓp_of _ ?_
  have hs : Summable fun k : G => ‖u (-k)‖ ^ 2 := (Equiv.neg G).summable_iff.2 (h_summable u)
  refine hs.congr fun k => ?_
  dsimp [adjFun]
  have hnorm : ‖Complex.exp (2 * Real.pi * Complex.I * θ * (k.2 : ℂ) * (k.1 : ℂ))‖ = 1 := by
    have h : 2 * Real.pi * Complex.I * θ * (k.2 : ℂ) * (k.1 : ℂ) =
        (((2 * Real.pi * θ * (k.2 : ℝ) * (k.1 : ℝ) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [h, Complex.norm_exp_ofReal_mul_I]
  simp [hnorm]

def adj (u : H) : H := ⟨adjFun u, adj_mem u⟩

lemma star_mul_self_eq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.star_def]
  apply Complex.ext
  · simp [Complex.normSq_apply]
  · simp [Complex.normSq_apply]; ring

lemma hmul_adj_zero (u : H) :
    hmul (adj u) u 0 = ((∑' j : G, ‖u j‖ ^ 2 / w j ^ 2 : ℝ) : ℂ) := by
  rw [hmul_apply]
  have h1 : (fun j : G => (adj u) j * u (0 - j) * ((w 0 / (w j * w (0 - j)) : ℝ) : ℂ) *
      σ j (0 - j)) = fun j => ((‖u (-j)‖ ^ 2 / w j ^ 2 : ℝ) : ℂ) := by
    funext j
    have e_exp : Complex.exp (2 * Real.pi * Complex.I * θ * (j.2 : ℂ) * (j.1 : ℂ)) * σ j (-j) = 1 := by
      rw [σ, ← Complex.exp_add]
      have hz : 2 * Real.pi * Complex.I * θ * (j.2 : ℂ) * (j.1 : ℂ) +
          2 * Real.pi * Complex.I * θ * (j.2 : ℂ) * ((-j).1 : ℂ) = 0 := by
        simp only [Prod.fst_neg]; push_cast; ring
      rw [hz, Complex.exp_zero]
    change adjFun u j * u (0 - j) * ((w 0 / (w j * w (0 - j)) : ℝ) : ℂ) * σ j (0 - j) = _
    rw [zero_sub, w_zero, w_neg]
    dsimp [adjFun]
    calc star (u (-j)) * Complex.exp (2 * Real.pi * Complex.I * θ * (j.2 : ℂ) * (j.1 : ℂ)) *
            u (-j) * ((1 / (w j * w j) : ℝ) : ℂ) * σ j (-j)
        = (star (u (-j)) * u (-j)) *
            (Complex.exp (2 * Real.pi * Complex.I * θ * (j.2 : ℂ) * (j.1 : ℂ)) * σ j (-j)) *
            ((1 / w j ^ 2 : ℝ) : ℂ) := by
            push_cast; ring
      _ = ((‖u (-j)‖ ^ 2 : ℝ) : ℂ) * 1 * ((1 / w j ^ 2 : ℝ) : ℂ) := by
            rw [star_mul_self_eq, e_exp]
      _ = ((‖u (-j)‖ ^ 2 / w j ^ 2 : ℝ) : ℂ) := by
            push_cast; ring
  rw [h1]
  have h2 : (fun j : G => ((‖u (-j)‖ ^ 2 / w j ^ 2 : ℝ) : ℂ)) =
      fun j => ((‖u (-j)‖ ^ 2 / w (-j) ^ 2 : ℝ) : ℂ) := by
    funext j; rw [w_neg]
  have h3 : (∑' j : G, ((‖u (-j)‖ ^ 2 / w (-j) ^ 2 : ℝ) : ℂ)) =
      ∑' j : G, ((‖u j‖ ^ 2 / w j ^ 2 : ℝ) : ℂ) :=
    (Equiv.neg G).tsum_eq (fun j => ((‖u j‖ ^ 2 / w j ^ 2 : ℝ) : ℂ))
  rw [h2, h3]
  have hs : Summable fun j : G => ‖u j‖ ^ 2 / w j ^ 2 := by
    refine (h_summable u).of_nonneg_of_le (fun j => by positivity) fun j => ?_
    have hw2 : 1 ≤ w j ^ 2 := by nlinarith [one_le_w j]
    exact div_le_self (sq_nonneg _) hw2
  have hhas : HasSum (fun j : G => ((‖u j‖ ^ 2 / w j ^ 2 : ℝ) : ℂ))
      ((∑' j : G, ‖u j‖ ^ 2 / w j ^ 2 : ℝ) : ℂ) := by
    change Tendsto (fun s : Finset G => ∑ j ∈ s, ((‖u j‖ ^ 2 / w j ^ 2 : ℝ) : ℂ))
      atTop (𝓝 ((∑' j : G, ‖u j‖ ^ 2 / w j ^ 2 : ℝ) : ℂ))
    have ht : Tendsto (fun s : Finset G => ∑ j ∈ s, ‖u j‖ ^ 2 / w j ^ 2)
        atTop (𝓝 (∑' j : G, ‖u j‖ ^ 2 / w j ^ 2)) := hs.hasSum
    have hc : (fun s : Finset G => ∑ j ∈ s, ((‖u j‖ ^ 2 / w j ^ 2 : ℝ) : ℂ)) =
        Complex.ofReal ∘ fun s : Finset G => ∑ j ∈ s, ‖u j‖ ^ 2 / w j ^ 2 := by
      funext s; simp [Complex.ofReal_sum]
    rw [hc]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp ht
  exact hhas.tsum_eq

lemma hmul_adj_zero_pos {u : H} (hu : u ≠ 0) : 0 < ∑' j : G, ‖u j‖ ^ 2 / w j ^ 2 := by
  have hne : ∃ j₀ : G, u j₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (by ext j; exact h j)
  obtain ⟨j₀, hj₀⟩ := hne
  have hs : Summable fun j : G => ‖u j‖ ^ 2 / w j ^ 2 := by
    refine (h_summable u).of_nonneg_of_le (fun j => by positivity) fun j => ?_
    have hw2 : 1 ≤ w j ^ 2 := by nlinarith [one_le_w j]
    exact div_le_self (sq_nonneg _) hw2
  have hpos : 0 < ‖u j₀‖ ^ 2 / w j₀ ^ 2 :=
    div_pos (pow_pos (norm_pos_iff.2 hj₀) 2) (pow_pos (w_pos j₀) 2)
  exact lt_of_lt_of_le hpos (hs.le_tsum j₀ (fun _ _ => by positivity))

def unitOp (k : G) : H := (w k : ℂ) • δ k

lemma hmul_unitOp_left (k : G) (z : H) (m : G) :
    hmul (unitOp k) z m = z (m - k) * ((w m / w (m - k) : ℝ) : ℂ) * σ k (m - k) := by
  rw [hmul_apply]
  have h1 : (fun j : G => (unitOp k) j * z (m - j) * ((w m / (w j * w (m - j)) : ℝ) : ℂ) *
      σ j (m - j)) = fun j =>
      if j = k then z (m - k) * ((w m / w (m - k) : ℝ) : ℂ) * σ k (m - k) else 0 := by
    funext j
    by_cases hj : j = k
    · subst hj
      have hwk : (w j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (w_pos j).ne'
      simp only [unitOp, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, δ_apply, if_true, mul_one]
      push_cast
      field_simp [hwk]
    · rw [if_neg hj]
      change ((w k : ℂ) • δ k) j * z (m - j) * ((w m / (w j * w (m - j)) : ℝ) : ℂ) *
        σ j (m - j) = 0
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, δ_apply, if_neg hj, mul_zero, zero_mul,
        zero_mul, zero_mul]
  rw [h1, tsum_ite_eq]

lemma hmul_unitOp_right (z : H) (k : G) (m : G) :
    hmul z (unitOp (-k)) m = z (m + k) * ((w m / w (m + k) : ℝ) : ℂ) * σ (m + k) (-k) := by
  rw [hmul_apply]
  have h1 : (fun j : G => z j * (unitOp (-k)) (m - j) * ((w m / (w j * w (m - j)) : ℝ) : ℂ) *
      σ j (m - j)) = fun j =>
      if j = m + k then z (m + k) * ((w m / w (m + k) : ℝ) : ℂ) * σ (m + k) (-k) else 0 := by
    funext j
    by_cases hj : j = m + k
    · subst hj
      have hsub : m - (m + k) = -k := by abel
      have hwmk : (w (-k) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (w_pos (-k)).ne'
      simp only [unitOp, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, δ_apply, hsub, if_true,
        mul_one]
      push_cast
      field_simp [hwmk]
    · have hne : m - j ≠ -k := by
        intro heq
        apply hj
        have : j = m - (m - j) := by abel
        rw [this, heq]
        abel
      rw [if_neg hj]
      change z j * ((w (-k) : ℂ) • δ (-k)) (m - j) * ((w m / (w j * w (m - j)) : ℝ) : ℂ) *
        σ j (m - j) = 0
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, δ_apply, if_neg hne, mul_zero, mul_zero,
        zero_mul, zero_mul]
  rw [h1, tsum_ite_eq]

def conjX (p : ℤ) (v : H) : H := hmul (unitOp (p, 0)) (hmul v (unitOp (-(p, 0))))

def conjY (q : ℤ) (v : H) : H := hmul (unitOp (0, q)) (hmul v (unitOp (-(0, q))))

lemma conjX_apply (p : ℤ) (v : H) (m : G) :
    conjX p v m = v m * Complex.exp (-2 * Real.pi * Complex.I * θ * (m.2 : ℂ) * (p : ℂ)) := by
  unfold conjX
  rw [hmul_unitOp_left, hmul_unitOp_right]
  have hmk : m - (p, 0) + (p, 0) = m := by abel
  rw [hmk]
  have hwm : (w m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (w_pos m).ne'
  have hwm2 : (w (m - (p, 0)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (w_pos _).ne'
  have hphase : σ m (-(p, 0)) * σ (p, 0) (m - (p, 0)) =
      Complex.exp (-2 * Real.pi * Complex.I * θ * (m.2 : ℂ) * (p : ℂ)) := by
    rw [σ, σ, ← Complex.exp_add]
    simp only [Prod.fst_neg, Prod.fst_sub]
    congr 1; push_cast; ring
  calc v m * ((w (m - (p, 0)) / w m : ℝ) : ℂ) * σ m (-(p, 0)) *
          ((w m / w (m - (p, 0)) : ℝ) : ℂ) * σ (p, 0) (m - (p, 0))
      = v m * (((w (m - (p, 0)) / w m : ℝ) : ℂ) * ((w m / w (m - (p, 0)) : ℝ) : ℂ)) *
          (σ m (-(p, 0)) * σ (p, 0) (m - (p, 0))) := by ring
    _ = v m * 1 * Complex.exp (-2 * Real.pi * Complex.I * θ * (m.2 : ℂ) * (p : ℂ)) := by
          rw [hphase]
          congr 1; push_cast; field_simp [hwm, hwm2]
    _ = _ := by ring

lemma conjY_apply (q : ℤ) (v : H) (m : G) :
    conjY q v m = v m * Complex.exp (2 * Real.pi * Complex.I * θ * (m.1 : ℂ) * (q : ℂ)) := by
  unfold conjY
  rw [hmul_unitOp_left, hmul_unitOp_right]
  have hmk : m - (0, q) + (0, q) = m := by abel
  rw [hmk]
  have hwm : (w m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (w_pos m).ne'
  have hwm2 : (w (m - (0, q)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (w_pos _).ne'
  have hphase : σ m (-(0, q)) * σ (0, q) (m - (0, q)) =
      Complex.exp (2 * Real.pi * Complex.I * θ * (m.1 : ℂ) * (q : ℂ)) := by
    rw [σ, σ, ← Complex.exp_add]
    simp only [Prod.fst_neg, Prod.fst_sub]
    congr 1; push_cast; ring
  calc v m * ((w (m - (0, q)) / w m : ℝ) : ℂ) * σ m (-(0, q)) *
          ((w m / w (m - (0, q)) : ℝ) : ℂ) * σ (0, q) (m - (0, q))
      = v m * (((w (m - (0, q)) / w m : ℝ) : ℂ) * ((w m / w (m - (0, q)) : ℝ) : ℂ)) *
          (σ m (-(0, q)) * σ (0, q) (m - (0, q))) := by ring
    _ = v m * 1 * Complex.exp (2 * Real.pi * Complex.I * θ * (m.1 : ℂ) * (q : ℂ)) := by
          rw [hphase]
          congr 1; push_cast; field_simp [hwm, hwm2]
    _ = _ := by ring

lemma norm_conjY (q : ℤ) (v : H) : ‖conjY q v‖ = ‖v‖ := by
  have hsq : ‖conjY q v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [h_norm_sq, h_norm_sq]
    congr 1; funext m
    rw [conjY_apply, norm_mul]
    have hnorm : ‖Complex.exp (2 * Real.pi * Complex.I * θ * (m.1 : ℂ) * (q : ℂ))‖ = 1 := by
      have h : 2 * Real.pi * Complex.I * θ * (m.1 : ℂ) * (q : ℂ) =
          (((2 * Real.pi * θ * (m.1 : ℝ) * (q : ℝ) : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [h, Complex.norm_exp_ofReal_mul_I]
    rw [hnorm, mul_one]
  nlinarith [norm_nonneg (conjY q v), norm_nonneg v]

lemma irrational_exp_pos_ne_one {n : ℤ} (hn : n ≠ 0) :
    Complex.exp (2 * Real.pi * Complex.I * θ * (n : ℂ)) ≠ 1 := by
  intro h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have heq : (θ : ℂ) * (n : ℂ) = (k : ℂ) := by
    apply mul_left_cancel₀ hpi
    calc 2 * Real.pi * Complex.I * (θ * (n : ℂ))
        = 2 * Real.pi * Complex.I * θ * (n : ℂ) := by ring
      _ = k * (2 * Real.pi * Complex.I) := hk
      _ = 2 * Real.pi * Complex.I * (k : ℂ) := by ring
  have hre : θ * (n : ℝ) = (k : ℝ) := by
    simpa using congrArg Complex.re heq
  exact (irrational_iff_ne_rational θ).mp irrational_sqrt_two k n hn (by
    rw [eq_div_iff (Int.cast_ne_zero.2 hn)]; exact hre)

lemma irrational_exp_neg_ne_one {n : ℤ} (hn : n ≠ 0) :
    Complex.exp (-2 * Real.pi * Complex.I * θ * (n : ℂ)) ≠ 1 := by
  intro h
  apply irrational_exp_pos_ne_one (n := -n) (neg_ne_zero.2 hn)
  convert h using 2
  push_cast; ring

lemma geom_avg_norm_le {z : ℂ} (hz1 : ‖z‖ = 1) (hne : z ≠ 1) {N : ℕ} (hN : 0 < N) :
    ‖((N : ℂ)⁻¹) * ∑ p ∈ Finset.range N, z ^ p‖ ≤ 2 / ((N : ℝ) * ‖z - 1‖) := by
  have hsub : 0 < ‖z - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hsum : (∑ p ∈ Finset.range N, z ^ p) * (z - 1) = z ^ N - 1 := geom_sum_mul z N
  have hbd : ‖∑ p ∈ Finset.range N, z ^ p‖ * ‖z - 1‖ ≤ 2 := by
    rw [← norm_mul, hsum]
    calc ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖z‖ ^ N + 1 := by rw [norm_pow, norm_one]
      _ = 2 := by rw [hz1, one_pow]; norm_num
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc (N : ℝ)⁻¹ * ‖∑ p ∈ Finset.range N, z ^ p‖
      ≤ (N : ℝ)⁻¹ * (2 / ‖z - 1‖) := by
        refine mul_le_mul_of_nonneg_left ((le_div_iff₀ hsub).2 hbd) (by positivity)
    _ = 2 / ((N : ℝ) * ‖z - 1‖) := by ring

def avgX (N : ℕ) (v : H) : H :=
  ((N : ℂ)⁻¹) • ∑ p ∈ Finset.range N, conjX (p : ℤ) v

def avgY (M : ℕ) (v : H) : H :=
  ((M : ℂ)⁻¹) • ∑ q ∈ Finset.range M, conjY (q : ℤ) v

def projRow0 (v : H) : H :=
  ⟨fun m => if m.2 = 0 then v m else 0, memℓp_of _ ((h_summable v).of_nonneg_of_le
    (fun _ => sq_nonneg _) (fun m => by split_ifs <;> simp))⟩

lemma avgX_tendsto (v : H) {δ0 : ℝ} (hδ : 0 < δ0) :
    ∃ N : ℕ, 0 < N ∧ ‖avgX N v - projRow0 v‖ < δ0 := by
  have htend : Tendsto (fun F : Finset G => ∑ m ∈ F, ‖v m‖ ^ 2) atTop (𝓝 (‖v‖ ^ 2)) := by
    rw [h_norm_sq]; exact (h_summable v).hasSum
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨F, hF⟩ := htend (δ0 ^ 2 / 2) (by positivity)
  have htail : ∑' m : ↑(F : Set G)ᶜ, ‖v m.1‖ ^ 2 < δ0 ^ 2 / 2 := by
    have hsum := (h_summable v).sum_add_tsum_compl (s := F)
    have hdist : dist (∑ m ∈ F, ‖v m‖ ^ 2) (‖v‖ ^ 2) < δ0 ^ 2 / 2 := hF F (Finset.Subset.refl F)
    rw [h_norm_sq, Real.dist_eq, abs_sub_lt_iff] at hdist
    linarith
  set B : ℝ := ∑ m ∈ F, (if m.2 = 0 then (0 : ℝ) else
    2 * ‖v m‖ / ‖Complex.exp (-2 * Real.pi * Complex.I * θ * (m.2 : ℂ)) - 1‖)
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun m _ => by
    split_ifs
    · exact le_rfl
    · positivity
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (Real.sqrt (2 * (F.card : ℝ) * B ^ 2 / δ0 ^ 2) + 1)
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    subst hN0
    have : 0 ≤ Real.sqrt (2 * (F.card : ℝ) * B ^ 2 / δ0 ^ 2) := Real.sqrt_nonneg _
    linarith
  have hN_sq : (F.card : ℝ) * (B / (N : ℝ)) ^ 2 < δ0 ^ 2 / 2 := by
    have hN1 : Real.sqrt (2 * (F.card : ℝ) * B ^ 2 / δ0 ^ 2) < (N : ℝ) := by linarith
    have hN2 : 2 * (F.card : ℝ) * B ^ 2 / δ0 ^ 2 < (N : ℝ) ^ 2 := by
      have : 0 ≤ 2 * (F.card : ℝ) * B ^ 2 / δ0 ^ 2 := by positivity
      calc 2 * (F.card : ℝ) * B ^ 2 / δ0 ^ 2
          = Real.sqrt (2 * (F.card : ℝ) * B ^ 2 / δ0 ^ 2) ^ 2 := (Real.sq_sqrt this).symm
        _ < (N : ℝ) ^ 2 := pow_lt_pow_left₀ hN1 (Real.sqrt_nonneg _) (by norm_num)
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN_pos
    rw [div_pow, ← mul_div_assoc, div_lt_div_iff₀ (pow_pos hN0 2) (by norm_num : (0 : ℝ) < 2)]
    rw [div_lt_iff₀ (pow_pos hδ 2)] at hN2
    linarith
  refine ⟨N, hN_pos, ?_⟩
  have hdiff_pt : ∀ m : G, (avgX N v - projRow0 v) m =
      if m.2 = 0 then 0 else v m * (((N : ℂ)⁻¹) * ∑ p ∈ Finset.range N,
        (Complex.exp (-2 * Real.pi * Complex.I * θ * (m.2 : ℂ))) ^ p) := by
    intro m
    rw [lp.coeFn_sub, Pi.sub_apply, avgX, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      lp.coeFn_sum, Finset.sum_apply]
    have hsum : (∑ p ∈ Finset.range N, conjX (p : ℤ) v m) =
        v m * ∑ p ∈ Finset.range N, (Complex.exp (-2 * Real.pi * Complex.I * θ * (m.2 : ℂ))) ^ p := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [conjX_apply, ← Complex.exp_nat_mul]
      congr 2; push_cast; ring
    rw [hsum]
    change _ - (if m.2 = 0 then v m else 0) = _
    by_cases hm : m.2 = 0
    · simp only [hm, if_true, Int.cast_zero, mul_zero, Complex.exp_zero,
        one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN_pos.ne'
      field_simp [hNne]
      ring
    · simp only [hm, if_false, sub_zero]
      ring
  have hnorm_le_v : ∀ m : G, ‖(avgX N v - projRow0 v) m‖ ≤ ‖v m‖ := by
    intro m
    rw [hdiff_pt]
    split_ifs
    · simp [norm_nonneg]
    · rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
      have htri : ‖∑ p ∈ Finset.range N,
          (Complex.exp (-2 * Real.pi * Complex.I * θ * (m.2 : ℂ))) ^ p‖ ≤ (N : ℝ) := by
        calc ‖∑ p ∈ Finset.range N,
                (Complex.exp (-2 * Real.pi * Complex.I * θ * (m.2 : ℂ))) ^ p‖
            ≤ ∑ p ∈ Finset.range N,
                ‖(Complex.exp (-2 * Real.pi * Complex.I * θ * (m.2 : ℂ))) ^ p‖ :=
              norm_sum_le _ _
          _ = ∑ _p ∈ Finset.range N, (1 : ℝ) := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [norm_pow]
              have hexp : ‖Complex.exp (-2 * Real.pi * Complex.I * θ * (m.2 : ℂ))‖ = 1 := by
                have h : -2 * Real.pi * Complex.I * θ * (m.2 : ℂ) =
                    (((-2 * Real.pi * θ * (m.2 : ℝ) : ℝ) : ℂ) * Complex.I) := by
                  push_cast; ring
                rw [h, Complex.norm_exp_ofReal_mul_I]
              rw [hexp, one_pow]
          _ = (N : ℝ) := by simp
      have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN_pos
      calc ‖v m‖ * ((N : ℝ)⁻¹ * ‖∑ p ∈ Finset.range N,
              (Complex.exp (-2 * Real.pi * Complex.I * θ * (m.2 : ℂ))) ^ p‖)
          ≤ ‖v m‖ * ((N : ℝ)⁻¹ * (N : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htri (by positivity)) (norm_nonneg _)
        _ = ‖v m‖ := by rw [inv_mul_cancel₀ hN0.ne', mul_one]
  have hF_bd : ∑ m ∈ F, ‖(avgX N v - projRow0 v) m‖ ^ 2 < δ0 ^ 2 / 2 := by
    have hptF : ∀ m ∈ F, ‖(avgX N v - projRow0 v) m‖ ≤ B / (N : ℝ) := by
      intro m hmF
      rw [hdiff_pt]
      by_cases hm : m.2 = 0
      · simp [hm]; exact div_nonneg hB0 (Nat.cast_nonneg N)
      · simp only [hm, if_false]
        set z := Complex.exp (-2 * Real.pi * Complex.I * θ * (m.2 : ℂ))
        have hz1 : ‖z‖ = 1 := by
          have h : -2 * Real.pi * Complex.I * θ * (m.2 : ℂ) =
              (((-2 * Real.pi * θ * (m.2 : ℝ) : ℝ) : ℂ) * Complex.I) := by
            push_cast; ring
          dsimp [z]; rw [h, Complex.norm_exp_ofReal_mul_I]
        have hne : z ≠ 1 := irrational_exp_neg_ne_one hm
        have hgeom := geom_avg_norm_le hz1 hne hN_pos
        have hterm : 2 * ‖v m‖ / ‖z - 1‖ ≤ B := by
          have hle := Finset.single_le_sum (f := fun x => if x.2 = 0 then (0 : ℝ) else
            2 * ‖v x‖ / ‖Complex.exp (-2 * Real.pi * Complex.I * θ * (x.2 : ℂ)) - 1‖)
            (fun x _ => by split_ifs <;> positivity) hmF
          change (if m.2 = 0 then (0 : ℝ) else 2 * ‖v m‖ / ‖z - 1‖) ≤ B at hle
          simpa [hm] using hle
        rw [norm_mul]
        calc ‖v m‖ * ‖(N : ℂ)⁻¹ * ∑ p ∈ Finset.range N, z ^ p‖
            ≤ ‖v m‖ * (2 / ((N : ℝ) * ‖z - 1‖)) :=
              mul_le_mul_of_nonneg_left hgeom (norm_nonneg _)
          _ = (2 * ‖v m‖ / ‖z - 1‖) / (N : ℝ) := by ring
          _ ≤ B / (N : ℝ) := div_le_div_of_nonneg_right hterm (Nat.cast_nonneg N)
    calc ∑ m ∈ F, ‖(avgX N v - projRow0 v) m‖ ^ 2
        ≤ ∑ _m ∈ F, (B / (N : ℝ)) ^ 2 := Finset.sum_le_sum fun m hmF =>
          pow_le_pow_left₀ (norm_nonneg _) (hptF m hmF) 2
      _ = (F.card : ℝ) * (B / (N : ℝ)) ^ 2 := by simp
      _ < δ0 ^ 2 / 2 := hN_sq
  have htail_bd : ∑' m : ↑(F : Set G)ᶜ, ‖(avgX N v - projRow0 v) m.1‖ ^ 2 ≤
      ∑' m : ↑(F : Set G)ᶜ, ‖v m.1‖ ^ 2 := by
    have hs1 : Summable fun m : ↑(F : Set G)ᶜ => ‖(avgX N v - projRow0 v) m.1‖ ^ 2 :=
      (h_summable (avgX N v - projRow0 v)).subtype _
    have hs2 : Summable fun m : ↑(F : Set G)ᶜ => ‖v m.1‖ ^ 2 := (h_summable v).subtype _
    refine hs1.tsum_le_tsum (fun m => pow_le_pow_left₀ (norm_nonneg _) (hnorm_le_v m.1) 2) hs2
  have htot : ‖avgX N v - projRow0 v‖ ^ 2 < δ0 ^ 2 := by
    rw [h_norm_sq, ← (h_summable (avgX N v - projRow0 v)).sum_add_tsum_compl (s := F)]
    linarith
  nlinarith [norm_nonneg (avgX N v - projRow0 v)]

lemma avgY_tendsto (v : H) {δ0 : ℝ} (hδ : 0 < δ0) :
    ∃ M : ℕ, 0 < M ∧ ‖avgY M (projRow0 v) - (v 0) • e0‖ < δ0 := by
  set u := projRow0 v
  have htend : Tendsto (fun F : Finset G => ∑ m ∈ F, ‖u m‖ ^ 2) atTop (𝓝 (‖u‖ ^ 2)) := by
    rw [h_norm_sq]; exact (h_summable u).hasSum
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨F, hF⟩ := htend (δ0 ^ 2 / 2) (by positivity)
  have htail : ∑' m : ↑(F : Set G)ᶜ, ‖u m.1‖ ^ 2 < δ0 ^ 2 / 2 := by
    have hsum := (h_summable u).sum_add_tsum_compl (s := F)
    have hdist : dist (∑ m ∈ F, ‖u m‖ ^ 2) (‖u‖ ^ 2) < δ0 ^ 2 / 2 := hF F (Finset.Subset.refl F)
    rw [h_norm_sq, Real.dist_eq, abs_sub_lt_iff] at hdist
    linarith
  set B : ℝ := ∑ m ∈ F, (if m.1 = 0 then (0 : ℝ) else
    2 * ‖u m‖ / ‖Complex.exp (2 * Real.pi * Complex.I * θ * (m.1 : ℂ)) - 1‖)
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun m _ => by
    split_ifs
    · exact le_rfl
    · positivity
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (Real.sqrt (2 * (F.card : ℝ) * B ^ 2 / δ0 ^ 2) + 1)
  have hM_pos : 0 < M := by
    by_contra h0
    have hM0 : M = 0 := by omega
    subst hM0
    have : 0 ≤ Real.sqrt (2 * (F.card : ℝ) * B ^ 2 / δ0 ^ 2) := Real.sqrt_nonneg _
    linarith
  have hM_sq : (F.card : ℝ) * (B / (M : ℝ)) ^ 2 < δ0 ^ 2 / 2 := by
    have hM1 : Real.sqrt (2 * (F.card : ℝ) * B ^ 2 / δ0 ^ 2) < (M : ℝ) := by linarith
    have hM2 : 2 * (F.card : ℝ) * B ^ 2 / δ0 ^ 2 < (M : ℝ) ^ 2 := by
      have : 0 ≤ 2 * (F.card : ℝ) * B ^ 2 / δ0 ^ 2 := by positivity
      calc 2 * (F.card : ℝ) * B ^ 2 / δ0 ^ 2
          = Real.sqrt (2 * (F.card : ℝ) * B ^ 2 / δ0 ^ 2) ^ 2 := (Real.sq_sqrt this).symm
        _ < (M : ℝ) ^ 2 := pow_lt_pow_left₀ hM1 (Real.sqrt_nonneg _) (by norm_num)
    have hM0 : (0 : ℝ) < M := Nat.cast_pos.2 hM_pos
    rw [div_pow, ← mul_div_assoc, div_lt_div_iff₀ (pow_pos hM0 2) (by norm_num : (0 : ℝ) < 2)]
    rw [div_lt_iff₀ (pow_pos hδ 2)] at hM2
    linarith
  refine ⟨M, hM_pos, ?_⟩
  have hdiff_pt : ∀ m : G, (avgY M u - (v 0) • e0) m =
      if m.1 = 0 then 0 else u m * (((M : ℂ)⁻¹) * ∑ q ∈ Finset.range M,
        (Complex.exp (2 * Real.pi * Complex.I * θ * (m.1 : ℂ))) ^ q) := by
    intro m
    rw [lp.coeFn_sub, Pi.sub_apply, avgY, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    have hsum : (∑ q ∈ Finset.range M, conjY (q : ℤ) u m) =
        u m * ∑ q ∈ Finset.range M, (Complex.exp (2 * Real.pi * Complex.I * θ * (m.1 : ℂ))) ^ q := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [conjY_apply, ← Complex.exp_nat_mul]
      congr 2; push_cast; ring
    rw [hsum]
    by_cases hm1 : m.1 = 0
    · have hu_m : u m = if m = 0 then v 0 else 0 := by
        change (if m.2 = 0 then v m else 0) = if m = 0 then v 0 else 0
        by_cases hm2 : m.2 = 0
        · have hm0 : m = 0 := Prod.ext hm1 hm2
          simp [hm0]
        · have hm0 : m ≠ 0 := fun h => hm2 (congrArg Prod.snd h)
          simp [hm2, hm0]
      have he0_m : e0 m = if m = 0 then 1 else 0 := δ_apply 0 m
      simp only [hm1, if_true, Int.cast_zero, mul_zero, Complex.exp_zero,
        one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM_pos.ne'
      rw [hu_m, he0_m]
      split_ifs <;> · field_simp [hMne]; ring
    · have hm0 : m ≠ 0 := fun h => hm1 (congrArg Prod.fst h)
      have he0_m : e0 m = 0 := by simp [e0, hm0]
      simp only [hm1, if_false, he0_m, mul_zero, sub_zero]
      ring
  have hnorm_le_u : ∀ m : G, ‖(avgY M u - (v 0) • e0) m‖ ≤ ‖u m‖ := by
    intro m
    rw [hdiff_pt]
    split_ifs
    · simp [norm_nonneg]
    · rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
      have htri : ‖∑ q ∈ Finset.range M,
          (Complex.exp (2 * Real.pi * Complex.I * θ * (m.1 : ℂ))) ^ q‖ ≤ (M : ℝ) := by
        calc ‖∑ q ∈ Finset.range M,
                (Complex.exp (2 * Real.pi * Complex.I * θ * (m.1 : ℂ))) ^ q‖
            ≤ ∑ q ∈ Finset.range M,
                ‖(Complex.exp (2 * Real.pi * Complex.I * θ * (m.1 : ℂ))) ^ q‖ :=
              norm_sum_le _ _
          _ = ∑ _q ∈ Finset.range M, (1 : ℝ) := by
              refine Finset.sum_congr rfl fun q _ => ?_
              rw [norm_pow]
              have hexp : ‖Complex.exp (2 * Real.pi * Complex.I * θ * (m.1 : ℂ))‖ = 1 := by
                have h : 2 * Real.pi * Complex.I * θ * (m.1 : ℂ) =
                    (((2 * Real.pi * θ * (m.1 : ℝ) : ℝ) : ℂ) * Complex.I) := by
                  push_cast; ring
                rw [h, Complex.norm_exp_ofReal_mul_I]
              rw [hexp, one_pow]
          _ = (M : ℝ) := by simp
      have hM0 : (0 : ℝ) < M := Nat.cast_pos.2 hM_pos
      calc ‖u m‖ * ((M : ℝ)⁻¹ * ‖∑ q ∈ Finset.range M,
              (Complex.exp (2 * Real.pi * Complex.I * θ * (m.1 : ℂ))) ^ q‖)
          ≤ ‖u m‖ * ((M : ℝ)⁻¹ * (M : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htri (by positivity)) (norm_nonneg _)
        _ = ‖u m‖ := by rw [inv_mul_cancel₀ hM0.ne', mul_one]
  have hF_bd : ∑ m ∈ F, ‖(avgY M u - (v 0) • e0) m‖ ^ 2 < δ0 ^ 2 / 2 := by
    have hptF : ∀ m ∈ F, ‖(avgY M u - (v 0) • e0) m‖ ≤ B / (M : ℝ) := by
      intro m hmF
      rw [hdiff_pt]
      by_cases hm : m.1 = 0
      · simp [hm]; exact div_nonneg hB0 (Nat.cast_nonneg M)
      · simp only [hm, if_false]
        set z := Complex.exp (2 * Real.pi * Complex.I * θ * (m.1 : ℂ))
        have hz1 : ‖z‖ = 1 := by
          have h : 2 * Real.pi * Complex.I * θ * (m.1 : ℂ) =
              (((2 * Real.pi * θ * (m.1 : ℝ) : ℝ) : ℂ) * Complex.I) := by
            push_cast; ring
          dsimp [z]; rw [h, Complex.norm_exp_ofReal_mul_I]
        have hne : z ≠ 1 := irrational_exp_pos_ne_one hm
        have hgeom := geom_avg_norm_le hz1 hne hM_pos
        have hterm : 2 * ‖u m‖ / ‖z - 1‖ ≤ B := by
          have hle := Finset.single_le_sum (f := fun x => if x.1 = 0 then (0 : ℝ) else
            2 * ‖u x‖ / ‖Complex.exp (2 * Real.pi * Complex.I * θ * (x.1 : ℂ)) - 1‖)
            (fun x _ => by split_ifs <;> positivity) hmF
          change (if m.1 = 0 then (0 : ℝ) else 2 * ‖u m‖ / ‖z - 1‖) ≤ B at hle
          simpa [hm] using hle
        rw [norm_mul]
        calc ‖u m‖ * ‖(M : ℂ)⁻¹ * ∑ q ∈ Finset.range M, z ^ q‖
            ≤ ‖u m‖ * (2 / ((M : ℝ) * ‖z - 1‖)) :=
              mul_le_mul_of_nonneg_left hgeom (norm_nonneg _)
          _ = (2 * ‖u m‖ / ‖z - 1‖) / (M : ℝ) := by ring
          _ ≤ B / (M : ℝ) := div_le_div_of_nonneg_right hterm (Nat.cast_nonneg M)
    calc ∑ m ∈ F, ‖(avgY M u - (v 0) • e0) m‖ ^ 2
        ≤ ∑ _m ∈ F, (B / (M : ℝ)) ^ 2 := Finset.sum_le_sum fun m hmF =>
          pow_le_pow_left₀ (norm_nonneg _) (hptF m hmF) 2
      _ = (F.card : ℝ) * (B / (M : ℝ)) ^ 2 := by simp
      _ < δ0 ^ 2 / 2 := hM_sq
  have htail_bd : ∑' m : ↑(F : Set G)ᶜ, ‖(avgY M u - (v 0) • e0) m.1‖ ^ 2 ≤
      ∑' m : ↑(F : Set G)ᶜ, ‖u m.1‖ ^ 2 := by
    have hs1 : Summable fun m : ↑(F : Set G)ᶜ => ‖(avgY M u - (v 0) • e0) m.1‖ ^ 2 :=
      (h_summable (avgY M u - (v 0) • e0)).subtype _
    have hs2 : Summable fun m : ↑(F : Set G)ᶜ => ‖u m.1‖ ^ 2 := (h_summable u).subtype _
    refine hs1.tsum_le_tsum (fun m => pow_le_pow_left₀ (norm_nonneg _) (hnorm_le_u m.1) 2) hs2
  have htot : ‖avgY M u - (v 0) • e0‖ ^ 2 < δ0 ^ 2 := by
    rw [h_norm_sq, ← (h_summable (avgY M u - (v 0) • e0)).sum_add_tsum_compl (s := F)]
    linarith
  nlinarith [norm_nonneg (avgY M u - (v 0) • e0)]

lemma ideal_smul_mem (I : TwoSidedIdeal A) (c : ℂ) {a : A} (ha : a ∈ I) : c • a ∈ I := by
  rw [Algebra.smul_def]
  exact I.mul_mem_left _ _ ha

lemma avgY_sub_norm_le (M : ℕ) (hM : 0 < M) (x y : H) :
    ‖avgY M x - avgY M y‖ ≤ ‖x - y‖ := by
  rw [avgY, avgY, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul, norm_inv, Complex.norm_natCast]
  have hlin : ∀ q : ℤ, conjY q x - conjY q y = conjY q (x - y) := by
    intro q
    ext m
    rw [lp.coeFn_sub, Pi.sub_apply, conjY_apply, conjY_apply, conjY_apply,
      lp.coeFn_sub, Pi.sub_apply]
    ring
  have htri : ‖∑ q ∈ Finset.range M, (conjY (q : ℤ) x - conjY (q : ℤ) y)‖ ≤
      (M : ℝ) * ‖x - y‖ := by
    calc ‖∑ q ∈ Finset.range M, (conjY (q : ℤ) x - conjY (q : ℤ) y)‖
        ≤ ∑ q ∈ Finset.range M, ‖conjY (q : ℤ) x - conjY (q : ℤ) y‖ :=
          norm_sum_le _ _
      _ = ∑ _q ∈ Finset.range M, ‖x - y‖ := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [hlin, norm_conjY]
      _ = (M : ℝ) * ‖x - y‖ := by simp
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.2 hM
  calc (M : ℝ)⁻¹ * ‖∑ q ∈ Finset.range M, (conjY (q : ℤ) x - conjY (q : ℤ) y)‖
      ≤ (M : ℝ)⁻¹ * ((M : ℝ) * ‖x - y‖) := mul_le_mul_of_nonneg_left htri (by positivity)
    _ = ‖x - y‖ := by rw [← mul_assoc, inv_mul_cancel₀ hM0.ne', one_mul]

lemma norm_sub_lt_of_le_add_lt {E : Type*} [SeminormedAddCommGroup E] (x y z : E)
    {δ1 δ2 : ℝ} (h1 : ‖x - y‖ ≤ δ1) (h2 : ‖y - z‖ < δ2) : ‖x - z‖ < δ1 + δ2 := by
  have hsplit : x - z = (x - y) + (y - z) := (sub_add_sub_cancel x y z).symm
  have htri : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by rw [hsplit]; exact norm_add_le _ _
  linarith

lemma A_simple (I : TwoSidedIdeal A) : I = ⊥ ∨ I = ⊤ := by
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  right
  have hne : ∃ a ∈ I, a ≠ 0 := by
    by_contra h
    push Not at h
    apply hbot
    ext x
    rw [TwoSidedIdeal.mem_bot]
    exact ⟨fun hx => h x hx, fun hx => by rw [hx]; exact I.zero_mem⟩
  obtain ⟨a, haI, ha0⟩ := hne
  set u := getH a
  have hu0 : u ≠ 0 := fun hz => ha0 (by rw [← L_A_getH a, show getH a = 0 from hz, map_zero])
  set v := hmul (adj u) u
  have hvI : L_A v ∈ I := by
    rw [show L_A v = L_A (adj u) * a by rw [L_A_mul, L_A_getH]]
    exact I.mul_mem_left _ _ haI
  set c : ℝ := ∑' j : G, ‖u j‖ ^ 2 / w j ^ 2
  have hc_pos : 0 < c := hmul_adj_zero_pos hu0
  have hv0 : v 0 = (c : ℂ) := hmul_adj_zero u
  set δ0 : ℝ := c / (2 * C_w)
  have hδ0 : 0 < δ0 := div_pos hc_pos (mul_pos two_pos C_w_pos)
  obtain ⟨N, hN_pos, hN_bd⟩ := avgX_tendsto v hδ0
  obtain ⟨M, hM_pos, hM_bd⟩ := avgY_tendsto v hδ0
  set z : H := avgY M (avgX N v)
  have hzI : L_A z ∈ I := by
    have hxI : L_A (avgX N v) ∈ I := by
      simp only [avgX, L_A.map_smul, map_sum]
      refine ideal_smul_mem I _ ?_
      refine Finset.sum_induction (fun p : ℕ => L_A (conjX (p : ℤ) v)) (· ∈ I)
        (fun _ _ hx hy => I.add_mem hx hy) I.zero_mem fun p _ => ?_
      rw [conjX, L_A_mul, L_A_mul]
      exact I.mul_mem_left _ _ (I.mul_mem_right _ _ hvI)
    change L_A (avgY M (avgX N v)) ∈ I
    simp only [avgY, L_A.map_smul, map_sum]
    refine ideal_smul_mem I _ ?_
    refine Finset.sum_induction (fun q : ℕ => L_A (conjY (q : ℤ) (avgX N v))) (· ∈ I)
      (fun _ _ hx hy => I.add_mem hx hy) I.zero_mem fun q _ => ?_
    rw [conjY, L_A_mul, L_A_mul]
    exact I.mul_mem_left _ _ (I.mul_mem_right _ _ hxI)
  have havgY_sub : ‖z - avgY M (projRow0 v)‖ ≤ δ0 :=
    (avgY_sub_norm_le M hM_pos (avgX N v) (projRow0 v)).trans hN_bd.le
  have hz_dist : ‖z - (c : ℂ) • e0‖ < c / C_w := by
    have hbd : ‖z - (v 0) • e0‖ < δ0 + δ0 :=
      norm_sub_lt_of_le_add_lt z (avgY M (projRow0 v)) ((v 0) • e0) havgY_sub hM_bd
    have heq : δ0 + δ0 = c / C_w := by dsimp [δ0]; ring
    rw [hv0, heq] at hbd
    exact hbd
  set w_elt : A := ((c⁻¹ : ℝ) : ℂ) • L_A z
  have hwI : w_elt ∈ I := ideal_smul_mem I _ hzI
  have hnorm_w : ‖w_elt - 1‖ < 1 := by
    have hw_eq : w_elt - 1 = L_A (((c⁻¹ : ℝ) : ℂ) • (z - (c : ℂ) • e0)) := by
      dsimp only [w_elt]
      rw [smul_sub, L_A.map_sub, L_A.map_smul, L_A.map_smul, L_A.map_smul, L_A_e0, smul_smul]
      have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc_pos.ne'
      simp [hc0]
    calc ‖w_elt - 1‖
        = ‖L_A (((c⁻¹ : ℝ) : ℂ) • (z - (c : ℂ) • e0))‖ := by rw [hw_eq]
      _ ≤ C_w * ‖((c⁻¹ : ℝ) : ℂ) • (z - (c : ℂ) • e0)‖ := L_A_norm_le _
      _ = C_w * (c⁻¹ * ‖z - (c : ℂ) • e0‖) := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hc_pos.le)]
      _ < C_w * (c⁻¹ * (c / C_w)) := by
          exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hz_dist (inv_pos.2 hc_pos)) C_w_pos
      _ = 1 := by field_simp [hc_pos.ne', C_w_pos.ne']
  obtain ⟨u_unit, hu_eq⟩ := isUnit_of_norm_sub_one_lt_one hnorm_w
  have hone : (1 : A) ∈ I := by
    have : (1 : A) = ((u_unit⁻¹ : Aˣ) : A) * w_elt := by rw [← hu_eq]; simp
    rw [this]
    exact I.mul_mem_left _ _ hwI
  exact (TwoSidedIdeal.one_mem_iff I).1 hone

/-! ### Trace `τ`, bimodule map `D`, injectivity, and dense range -/

def τ : StrongDual ℂ A :=
  LinearMap.mkContinuous
    { toFun := fun a => getH a 0
      map_add' := fun a b => by rw [getH_add]; rfl
      map_smul' := fun c a => by rw [getH_smul]; rfl }
    1
    (fun a => by
      rw [one_mul]
      calc ‖getH a 0‖ ≤ ‖getH a‖ := h_apply_norm_le _ 0
        _ ≤ ‖L_A (getH a)‖ := L_A_norm_ge _
        _ = ‖a‖ := by rw [L_A_getH])

@[simp]
lemma τ_L_A (u : H) : τ (L_A u) = u 0 := by
  change getH (L_A u) 0 = u 0
  rw [getH_L_A]

lemma τ_mul_comm (a b : A) : τ (a * b) = τ (b * a) := by
  set u := getH a
  set v := getH b
  have ha : a = L_A u := (L_A_getH a).symm
  have hb : b = L_A v := (L_A_getH b).symm
  rw [ha, hb, ← L_A_mul, ← L_A_mul, τ_L_A, τ_L_A, hmul_apply, hmul_apply]
  rw [← (Equiv.neg G).tsum_eq]
  congr 1; funext j
  simp only [Equiv.neg_apply, zero_sub, neg_neg, w_neg, σ_symm]
  ring

def D_pt (a : A) : StrongDual ℂ A :=
  LinearMap.mkContinuous
    { toFun := fun x => τ (x * a)
      map_add' := fun x y => by rw [add_mul, map_add]
      map_smul' := fun c x => by simp }
    (‖τ‖ * ‖a‖)
    (fun x => by
      calc ‖τ (x * a)‖ ≤ ‖τ‖ * ‖x * a‖ := τ.le_opNorm _
        _ ≤ ‖τ‖ * (‖x‖ * ‖a‖) := mul_le_mul_of_nonneg_left (norm_mul_le x a) (norm_nonneg τ)
        _ = (‖τ‖ * ‖a‖) * ‖x‖ := by ring)

@[simp]
lemma D_pt_apply (a x : A) : D_pt a x = τ (x * a) := rfl

def D_lin : A →ₗ[ℂ] StrongDual ℂ A where
  toFun := D_pt
  map_add' := fun a b => by ext x; simp [mul_add]
  map_smul' := fun c a => by ext x; simp

def D : A →L[ℂ] StrongDual ℂ A where
  toLinearMap := D_lin
  cont := by
    refine (Metric.continuous_iff (α := A) (β := StrongDual ℂ A)).2 fun a ε hε => ?_
    refine ⟨ε / (‖τ‖ + 1), by positivity, fun b hb => ?_⟩
    have hsub : D_lin b - D_lin a = D_lin (b - a) := by ext x; simp
    change dist (D_lin b) (D_lin a) < ε
    rw [show dist (D_lin b) (D_lin a) = ‖D_lin b - D_lin a‖ from dist_eq_norm (D_lin b) (D_lin a), hsub]
    have hbd : ‖D_lin (b - a)‖ ≤ ‖τ‖ * ‖b - a‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg τ) (norm_nonneg _)) fun x => by
        calc ‖D_lin (b - a) x‖ = ‖τ (x * (b - a))‖ := rfl
          _ ≤ ‖τ‖ * ‖x * (b - a)‖ := τ.le_opNorm _
          _ ≤ ‖τ‖ * (‖x‖ * ‖b - a‖) := mul_le_mul_of_nonneg_left (norm_mul_le x _) (norm_nonneg τ)
          _ = ‖τ‖ * ‖b - a‖ * ‖x‖ := by ring
    have hba : ‖b - a‖ < ε / (‖τ‖ + 1) := by
      rwa [show dist b a = ‖b - a‖ from dist_eq_norm b a] at hb
    calc ‖D_lin (b - a)‖ ≤ ‖τ‖ * ‖b - a‖ := hbd
      _ ≤ ‖τ‖ * (ε / (‖τ‖ + 1)) := mul_le_mul_of_nonneg_left hba.le (norm_nonneg τ)
      _ < (‖τ‖ + 1) * (ε / (‖τ‖ + 1)) :=
          mul_lt_mul_of_pos_right (lt_add_one ‖τ‖) (div_pos hε (add_pos_of_nonneg_of_pos (norm_nonneg τ) one_pos))
      _ = ε := by
          have hpos : ‖τ‖ + 1 ≠ 0 := (add_pos_of_nonneg_of_pos (norm_nonneg τ) one_pos).ne'
          field_simp [hpos]

@[simp]
lemma D_apply (a x : A) : D a x = τ (x * a) := rfl

lemma D_bimodule_left (a b x : A) : D (a * b) x = D b (x * a) := by
  simp [mul_assoc]

lemma D_bimodule_right (a b x : A) : D (a * b) x = D a (b * x) := by
  simp only [D_apply]
  rw [← mul_assoc, τ_mul_comm (x * a) b, mul_assoc]

lemma D_injective : Function.Injective D := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  set u := getH a
  have h0 : D a (L_A (adj u)) = 0 := by simp [ha]
  rw [D_apply, show a = L_A u from (L_A_getH a).symm, ← L_A_mul, τ_L_A, hmul_adj_zero] at h0
  have hreal : ∑' j : G, ‖u j‖ ^ 2 / w j ^ 2 = 0 := Complex.ofReal_eq_zero.1 h0
  have hsu : Summable fun j : G => ‖u j‖ ^ 2 / w j ^ 2 := by
    refine (h_summable u).of_nonneg_of_le (fun _ => by positivity) fun j => ?_
    have hw2 : 1 ≤ w j ^ 2 := by nlinarith [one_le_w j]
    exact div_le_self (sq_nonneg _) hw2
  have hj0 : ∀ j : G, u j = 0 := by
    intro j
    have hle : ‖u j‖ ^ 2 / w j ^ 2 ≤ 0 := by
      rw [← hreal]
      exact hsu.le_tsum j (fun _ _ => by positivity)
    have hnonneg : 0 ≤ ‖u j‖ ^ 2 / w j ^ 2 := by positivity
    have heq0 : ‖u j‖ ^ 2 / w j ^ 2 = 0 := le_antisymm hle hnonneg
    rw [div_eq_zero_iff] at heq0
    rcases heq0 with hsq | hw
    · exact norm_eq_zero.1 (sq_eq_zero_iff.1 hsq)
    · exact False.elim ((pow_pos (w_pos j) 2).ne' hw)
  have hu0 : u = 0 := by ext j; exact hj0 j
  rw [← L_A_getH a, show getH a = 0 from hu0, map_zero]

lemma hasSum_basis (x : H) : HasSum (fun k : G => x k • δ k) x := by
  change Tendsto (fun s : Finset G => ∑ k ∈ s, x k • δ k) atTop (𝓝 x)
  have htend : Tendsto (fun s : Finset G => ∑ k ∈ s, ‖x k‖ ^ 2) atTop (𝓝 (‖x‖ ^ 2)) := by
    rw [h_norm_sq]; exact (h_summable x).hasSum
  rw [Metric.tendsto_atTop] at htend ⊢
  intro ε hε
  obtain ⟨s₀, hs₀⟩ := htend (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨s₀, fun s hs => ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  have hnorm_sub : ‖x - ∑ k ∈ s, x k • δ k‖ ^ 2 < ε ^ 2 := by
    have hsum_pt : ∀ m : G, (x - ∑ k ∈ s, x k • δ k) m = if m ∈ s then 0 else x m := by
      intro m
      rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_sum, Finset.sum_apply]
      have hfin : (∑ k ∈ s, (x k • δ k) m) = if m ∈ s then x m else 0 := by
        have h1 : (∑ k ∈ s, (x k • δ k) m) = ∑ k ∈ s, if k = m then x k else 0 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, δ_apply]
          by_cases hkm : m = k
          · subst hkm; simp
          · have hmk : k ≠ m := Ne.symm hkm
            simp [hkm, hmk]
        rw [h1, Finset.sum_ite_eq']
      rw [hfin]
      split_ifs <;> ring
    have hcomp : ∑' m : G, ‖(x - ∑ k ∈ s, x k • δ k) m‖ ^ 2 =
        ‖x‖ ^ 2 - ∑ m ∈ s, ‖x m‖ ^ 2 := by
      have h0 : ∑ m ∈ s, ‖(x - ∑ k ∈ s, x k • δ k) m‖ ^ 2 +
          ∑' m : ↑(s : Set G)ᶜ, ‖(x - ∑ k ∈ s, x k • δ k) m.1‖ ^ 2 =
          ∑' m : G, ‖(x - ∑ k ∈ s, x k • δ k) m‖ ^ 2 :=
        (h_summable (x - ∑ k ∈ s, x k • δ k)).sum_add_tsum_compl (s := s)
      have hfst : ∑ m ∈ s, ‖(x - ∑ k ∈ s, x k • δ k) m‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun m hm => by simp [hsum_pt m, hm]
      have hsnd : ∑' m : ↑(s : Set G)ᶜ, ‖(x - ∑ k ∈ s, x k • δ k) m.1‖ ^ 2 =
          ∑' m : ↑(s : Set G)ᶜ, ‖x m.1‖ ^ 2 := by
        congr 1; funext m
        have hm : m.1 ∉ s := m.2
        simp [hsum_pt m.1, hm]
      have hx_split := (h_summable x).sum_add_tsum_compl (s := s)
      rw [← h_norm_sq] at hx_split
      linarith
    rw [h_norm_sq, hcomp]
    have hdist := hs₀ s hs
    rw [Real.dist_eq, abs_sub_lt_iff] at hdist
    linarith
  nlinarith [norm_nonneg (x - ∑ k ∈ s, x k • δ k)]

lemma D_denseRange : DenseRange D := by
  refine (Metric.denseRange_iff (α := StrongDual ℂ A)).2 ?_
  intro g ε hε
  let g_H : StrongDual ℂ H := g.comp L_A
  have hsum_g : Summable fun k : G => ‖g_H (δ k)‖ ^ 2 := by
    have hfin : ∀ F : Finset G, ∑ k ∈ F, ‖g_H (δ k)‖ ^ 2 ≤ ‖g_H‖ ^ 2 := by
      intro F
      set u : H := ∑ k ∈ F, star (g_H (δ k)) • δ k
      have hu_pt : ∀ m : G, u m = if m ∈ F then star (g_H (δ m)) else 0 := by
        intro m
        rw [lp.coeFn_sum, Finset.sum_apply]
        have : (∑ k ∈ F, (star (g_H (δ k)) • δ k) m) =
            ∑ k ∈ F, if k = m then star (g_H (δ k)) else 0 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, δ_apply]
          by_cases hkm : m = k
          · subst hkm; simp
          · simp [hkm, Ne.symm hkm]
        rw [this, Finset.sum_ite_eq']
      have hu_sq : ‖u‖ ^ 2 = ∑ k ∈ F, ‖g_H (δ k)‖ ^ 2 := by
        rw [h_norm_sq]
        have hsplit := (h_summable u).sum_add_tsum_compl (s := F)
        have hcomp : ∑' m : ↑(F : Set G)ᶜ, ‖u m.1‖ ^ 2 = 0 := by
          have hzero : ∀ m : ↑(F : Set G)ᶜ, ‖u m.1‖ ^ 2 = 0 := fun m => by
            have hm : m.1 ∉ F := m.2
            simp [hu_pt m.1, hm]
          simp only [hzero, tsum_zero]
        rw [hcomp, add_zero] at hsplit
        rw [← hsplit]
        refine Finset.sum_congr rfl fun k hk => by simp [hu_pt k, hk]
      have hgu : (g_H u).re = ∑ k ∈ F, ‖g_H (δ k)‖ ^ 2 := by
        rw [map_sum]
        have : (∑ k ∈ F, g_H (star (g_H (δ k)) • δ k)) =
            ∑ k ∈ F, ((‖g_H (δ k)‖ ^ 2 : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_smul, smul_eq_mul, star_mul_self_eq]
        rw [this]
        simp only [Complex.re_sum, Complex.ofReal_re]
      have hle : ∑ k ∈ F, ‖g_H (δ k)‖ ^ 2 ≤ ‖g_H‖ * ‖u‖ := by
        rw [← hgu]
        calc (g_H u).re ≤ ‖g_H u‖ := Complex.re_le_norm _
          _ ≤ ‖g_H‖ * ‖u‖ := g_H.le_opNorm u
      have hle_sq : (∑ k ∈ F, ‖g_H (δ k)‖ ^ 2) ^ 2 ≤ ‖g_H‖ ^ 2 * ∑ k ∈ F, ‖g_H (δ k)‖ ^ 2 := by
        calc (∑ k ∈ F, ‖g_H (δ k)‖ ^ 2) ^ 2
            ≤ (‖g_H‖ * ‖u‖) ^ 2 :=
              pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hle 2
          _ = ‖g_H‖ ^ 2 * ‖u‖ ^ 2 := by ring
          _ = ‖g_H‖ ^ 2 * ∑ k ∈ F, ‖g_H (δ k)‖ ^ 2 := by rw [hu_sq]
      have hpos_sum : 0 ≤ ∑ k ∈ F, ‖g_H (δ k)‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith
    exact summable_of_sum_le (fun _ => sq_nonneg _) hfin
  set δ1 : ℝ := ε / 2
  have hδ1 : 0 < δ1 := by positivity
  have htend : Tendsto (fun F : Finset G => ∑ k ∈ F, ‖g_H (δ k)‖ ^ 2)
      atTop (𝓝 (∑' k : G, ‖g_H (δ k)‖ ^ 2)) := hsum_g.hasSum
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨F, hF⟩ := htend (δ1 ^ 2) (sq_pos_of_pos hδ1)
  have htail : ∑' k : ↑(F : Set G)ᶜ, ‖g_H (δ k.1)‖ ^ 2 < δ1 ^ 2 := by
    have hsplit := hsum_g.sum_add_tsum_compl (s := F)
    have hdist := hF F (Finset.Subset.refl F)
    rw [Real.dist_eq, abs_sub_lt_iff] at hdist
    linarith
  let c_k : G → ℂ := fun k => g_H (δ k) * ((w k ^ 2 : ℝ) : ℂ) * (σ k (-k))⁻¹
  set u_F : H := ∑ k ∈ F, c_k k • δ (-k)
  set a : A := L_A u_F
  refine ⟨a, ?_⟩
  rw [show dist g (D a) = ‖g - D a‖ from dist_eq_norm g (D a)]
  have hbound : ‖g - D a‖ ≤ δ1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ hδ1.le fun b => ?_
    set x := getH b
    have hb : b = L_A x := (L_A_getH b).symm
    have hDx : D a b = ∑ k ∈ F, x k * g_H (δ k) := by
      rw [hb, D_apply, show a = L_A u_F from rfl, ← L_A_mul, τ_L_A]
      rw [show u_F = ∑ k ∈ F, c_k k • δ (-k) from rfl, hmul_sum_right]
      rw [lp.coeFn_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hmul_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hmul_apply]
      have hterm : (fun j : G => x j * δ (-k) (0 - j) * ((w 0 / (w j * w (0 - j)) : ℝ) : ℂ) *
          σ j (0 - j)) = fun j => if j = k then x k * ((1 / w k ^ 2 : ℝ) : ℂ) * σ k (-k) else 0 := by
        funext j
        by_cases hj : j = k
        · subst hj
          simp only [zero_sub, δ_apply, if_true, mul_one, w_zero, w_neg]
          congr 2; push_cast; ring
        · simp [δ_apply, hj]
      rw [hterm, tsum_ite_eq]
      dsimp [c_k]
      have hwk : (w k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (w_pos k).ne'
      have hσ : σ k (-k) ≠ 0 := Complex.exp_ne_zero _
      calc c_k k * (x k * ((1 / w k ^ 2 : ℝ) : ℂ) * σ k (-k))
          = (g_H (δ k) * ((w k ^ 2 : ℝ) : ℂ) * (σ k (-k))⁻¹) *
              (x k * ((1 / w k ^ 2 : ℝ) : ℂ) * σ k (-k)) := rfl
        _ = x k * g_H (δ k) := by
              push_cast
              field_simp [hwk, hσ]
    have hgx : HasSum (fun k : G => x k * g_H (δ k)) (g b) := by
      have hmap := (hasSum_basis x).mapL g_H
      have hgb : g_H x = g b := by simp [g_H, hb]
      rw [hgb] at hmap
      refine hmap.congr_fun fun k => ?_
      rw [map_smul, smul_eq_mul]
    have hsumm_prod : Summable fun k : G => x k * g_H (δ k) := hgx.summable
    have hdiff_eq : (g - D a) b = ∑' k : ↑(F : Set G)ᶜ, x k.1 * g_H (δ k.1) := by
      rw [sub_apply, hDx]
      have hsplit := hsumm_prod.sum_add_tsum_compl (s := F)
      rw [hgx.tsum_eq] at hsplit
      exact (eq_sub_of_add_eq' hsplit).symm
    have hcs_tsum : ‖∑' k : ↑(F : Set G)ᶜ, x k.1 * g_H (δ k.1)‖ ≤ δ1 * ‖x‖ := by
      have hsub_summ : Summable fun k : ↑(F : Set G)ᶜ => x k.1 * g_H (δ k.1) :=
        hsumm_prod.subtype _
      have htri : ‖∑' k : ↑(F : Set G)ᶜ, x k.1 * g_H (δ k.1)‖ ≤
          ∑' k : ↑(F : Set G)ᶜ, ‖x k.1‖ * ‖g_H (δ k.1)‖ := by
        simpa [norm_mul] using norm_tsum_le_tsum_norm hsub_summ.norm
      have hfin : ∀ S : Finset ↑(F : Set G)ᶜ,
          ∑ k ∈ S, ‖x k.1‖ * ‖g_H (δ k.1)‖ ≤ δ1 * ‖x‖ := by
        intro S
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
          (fun k => ‖x k.1‖) (fun k => ‖g_H (δ k.1)‖)
        have hxS : ∑ k ∈ S, ‖x k.1‖ ^ 2 ≤ ‖x‖ ^ 2 := by
          rw [h_norm_sq]
          have hsub_x : Summable fun k : ↑(F : Set G)ᶜ => ‖x k.1‖ ^ 2 := (h_summable x).subtype _
          calc ∑ k ∈ S, ‖x k.1‖ ^ 2
              ≤ ∑' k : ↑(F : Set G)ᶜ, ‖x k.1‖ ^ 2 := hsub_x.sum_le_tsum S (fun _ _ => sq_nonneg _)
            _ ≤ ∑' k : G, ‖x k‖ ^ 2 := by
                have := (h_summable x).sum_add_tsum_compl (s := F)
                linarith [Finset.sum_nonneg (s := F) (fun k _ => sq_nonneg ‖x k‖)]
        have hgS : ∑ k ∈ S, ‖g_H (δ k.1)‖ ^ 2 ≤ δ1 ^ 2 := by
          have hsub_g : Summable fun k : ↑(F : Set G)ᶜ => ‖g_H (δ k.1)‖ ^ 2 := hsum_g.subtype _
          exact (hsub_g.sum_le_tsum S (fun _ _ => sq_nonneg _)).trans htail.le
        have hsq : (∑ k ∈ S, ‖x k.1‖ * ‖g_H (δ k.1)‖) ^ 2 ≤ (δ1 * ‖x‖) ^ 2 := by
          calc (∑ k ∈ S, ‖x k.1‖ * ‖g_H (δ k.1)‖) ^ 2
              ≤ (∑ k ∈ S, ‖x k.1‖ ^ 2) * (∑ k ∈ S, ‖g_H (δ k.1)‖ ^ 2) := hcs
            _ ≤ ‖x‖ ^ 2 * δ1 ^ 2 :=
                mul_le_mul hxS hgS (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
            _ = (δ1 * ‖x‖) ^ 2 := by ring
        have hS_nonneg : 0 ≤ ∑ k ∈ S, ‖x k.1‖ * ‖g_H (δ k.1)‖ :=
          Finset.sum_nonneg fun k _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
        nlinarith [hS_nonneg, mul_nonneg hδ1.le (norm_nonneg x)]
      have hprod_sub : Summable fun k : ↑(F : Set G)ᶜ => ‖x k.1‖ * ‖g_H (δ k.1)‖ := by
        simpa [norm_mul] using hsub_summ.norm
      exact htri.trans (hprod_sub.tsum_le_of_sum_le hfin)
    calc ‖(g - D a) b‖
        = ‖∑' k : ↑(F : Set G)ᶜ, x k.1 * g_H (δ k.1)‖ := by rw [hdiff_eq]
      _ ≤ δ1 * ‖x‖ := hcs_tsum
      _ ≤ δ1 * ‖b‖ := by
          refine mul_le_mul_of_nonneg_left ?_ hδ1.le
          calc ‖x‖ ≤ ‖L_A x‖ := L_A_norm_ge x
            _ = ‖b‖ := by rw [← hb]
  exact lt_of_le_of_lt hbound (by dsimp [δ1]; linarith)

lemma A_not_finiteDimensional : ¬ FiniteDimensional ℂ A := by
  intro hfin
  let d := Module.finrank ℂ A
  let f : (Fin (d + 1) → ℂ) →ₗ[ℂ] A :=
    { toFun := fun c => L_A (∑ i : Fin (d + 1), c i • δ ((i : ℤ), 0))
      map_add' := fun c c' => by
        rw [← L_A.map_add, ← Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl fun i _ => add_smul (c i) (c' i) _
      map_smul' := fun r c => by
        rw [RingHom.id_apply, ← L_A.map_smul, Finset.smul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => (smul_smul r (c i) _).symm }
  have hinj : Function.Injective f := by
    intro c c' hcc'
    have hH : (∑ i : Fin (d + 1), c i • δ ((i : ℤ), 0)) =
        (∑ i : Fin (d + 1), c' i • δ ((i : ℤ), 0)) := by
      have hget := congrArg getH hcc'
      dsimp [f] at hget
      rwa [getH_L_A, getH_L_A] at hget
    ext j
    have hpt := congrArg (fun u : H => u ((j : ℤ), 0)) hH
    have heval : ∀ (u : Fin (d + 1) → ℂ),
        (∑ i : Fin (d + 1), u i • δ ((i : ℤ), 0)) ((j : ℤ), 0) = u j := by
      intro u
      rw [lp.coeFn_sum, Finset.sum_apply]
      have : (∑ i : Fin (d + 1), (u i • δ ((i : ℤ), 0)) ((j : ℤ), 0)) =
          ∑ i : Fin (d + 1), if i = j then u i else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, δ_apply]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : ((j : ℤ), (0 : ℤ)) ≠ ((i : ℤ), (0 : ℤ)) := by
            intro heq
            apply hij
            have h1 : (j : ℤ) = (i : ℤ) := congrArg Prod.fst heq
            exact Fin.ext (Int.ofNat.inj h1).symm
          simp [hij, hne]
      rw [this, Finset.sum_ite_eq']
      simp
    rw [heval c, heval c'] at hpt
    exact hpt
  have hle : Module.finrank ℂ (Fin (d + 1) → ℂ) ≤ Module.finrank ℂ A :=
    LinearMap.finrank_le_finrank_of_injective hinj
  simp only [Module.finrank_fin_fun] at hle
  omega

end OMA.P_mo_485384

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_485384.main) := by
  intro h
  have hfin := h OMA.P_mo_485384.A OMA.P_mo_485384.A_simple OMA.P_mo_485384.D
    OMA.P_mo_485384.D_injective OMA.P_mo_485384.D_denseRange
    OMA.P_mo_485384.D_bimodule_left OMA.P_mo_485384.D_bimodule_right
  exact OMA.P_mo_485384.A_not_finiteDimensional hfin
