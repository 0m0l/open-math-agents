import FormalConjectures.ErdosProblems.«856»
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
Short proof of `Erdos856.erdos_856.variants.tang_zhang_three_upper` (Tang–Zhang upper bound):
1. Weighted harmonic sum bound `∑_{m ≤ N²} z^(ω(m))/m ≤ e · 3^z · (log N)^z` via Euler product.
2. Squarefree harmonic lower bound `(1/4) log N ≤ ∑_{b ≤ N, sqfree} 1/b`.
3. Squarefree multiplier fiber reduction from 3-LCM-free sets to 3-sunflower-free families.
4. Naslund–Sawin slice-rank upper bound `|F| ≤ 3 · (3 / 2^(2/3))^|P|` for uniform 3-sunflower-free families.
-/

open Finset Filter
open scoped BigOperators

namespace Erdos856ThreeUpperShort

/- ### 1. Weighted harmonic sum via Euler product -/

private noncomputable def invPow (s : ℝ) : ℕ →* ℝ where
  toFun n := (n : ℝ) ^ (-s)
  map_one' := by simp
  map_mul' a b := by push_cast; exact Real.mul_rpow (by positivity) (by positivity)

private lemma weighted_harmonic_square_le {z : ℝ} (hz : 1 ≤ z) {N : ℕ} (hN : 2 ≤ N)
    (hlogN : 1 ≤ Real.log (N : ℝ)) :
    (∑ m ∈ Icc 1 (N * N), z ^ m.primeFactors.card / (m : ℝ)) ≤
      (Real.exp 1 * 3 ^ z) * Real.log (N : ℝ) ^ z := by
  classical
  have hz0 : 0 ≤ z := by linarith
  set X := N * N
  have hX : 2 ≤ X := by dsimp only [X]; nlinarith
  have hX0 : (0 : ℝ) < X := by positivity
  have hlog : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  set s : ℝ := 1 + (Real.log (X : ℝ))⁻¹
  have hs1 : 1 < s := lt_add_of_pos_right _ (inv_pos.mpr hlog)
  have hs0 : 0 < s := by linarith
  let wt (n : ℕ) : ℝ := z ^ n.primeFactors.card * invPow s n
  have hwt_nn (n : ℕ) : 0 ≤ wt n := mul_nonneg (pow_nonneg hz0 _) (Real.rpow_nonneg (by positivity) _)
  have hwt_mul {a b : ℕ} (hc : Nat.Coprime a b) : wt (a * b) = wt a * wt b := by
    by_cases ha : a = 0
    · subst ha; simp [wt, invPow, Real.zero_rpow (neg_ne_zero.mpr hs0.ne')]
    by_cases hb : b = 0
    · subst hb; simp [wt, invPow, Real.zero_rpow (neg_ne_zero.mpr hs0.ne')]
    rw [show wt (a * b) = z ^ (a * b).primeFactors.card * invPow s (a * b) from rfl,
      Nat.primeFactors_mul ha hb, card_union_of_disjoint hc.disjoint_primeFactors, pow_add, map_mul]
    dsimp only [wt]; ring
  have hwt_pp {p : ℕ} (hp : Nat.Prime p) (j : ℕ) : wt (p ^ (j + 1)) = z * invPow s p ^ (j + 1) := by
    simp only [wt, Nat.primeFactors_pow_succ, hp.primeFactors, card_singleton, pow_one, map_pow]
  have hp_pos {p : ℕ} (hp : Nat.Prime p) : 0 < invPow s p :=
    Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
  have hp_lt {p : ℕ} (hp : Nat.Prime p) : invPow s p < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  have hlocal : ∀ {p : ℕ}, Nat.Prime p → Summable (fun n : ℕ => ‖wt (p ^ n)‖) := fun {p} hp => by
    rw [← summable_nat_add_iff 1]
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (hwt_nn _), hwt_pp hp, pow_succ]
    simpa only [mul_assoc] using ((summable_geometric_of_lt_one (hp_pos hp).le (hp_lt hp)).mul_right
      (invPow s p)).mul_left z
  let P := range (X + 1)
  let S := P.filter Nat.Prime
  obtain ⟨hsum, hfac⟩ := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    (show wt 1 = 1 by simp [wt]) hwt_mul hlocal P
  have hfactored (n : ℕ) (hn : n ∈ Icc 1 X) : n ∈ Nat.factoredNumbers P := by
    obtain ⟨h1, h2⟩ := mem_Icc.mp hn
    refine Nat.mem_factoredNumbers_of_primeFactors_subset (by omega) fun p hp =>
      mem_range.mpr (by have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp); omega)
  let emb : {n // n ∈ Icc 1 X} ↪ Nat.factoredNumbers P :=
    ⟨fun n => ⟨n, hfactored n n.2⟩, fun _ _ h => Subtype.ext (congrArg (fun q : Nat.factoredNumbers P => (q : ℕ)) h)⟩
  have htsum_ip : (∑' n : ℕ, invPow s n) ≤ 1 + (s - 1)⁻¹ := by
    let f : ℝ → ℝ := fun x => x ^ (-s)
    have hanti : AntitoneOn f (Set.Ici 1) := fun x hx _ _ hxy =>
      Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hx) hxy (by linarith)
    have htail := AntitoneOn.tsum_comp_add_le_integral (f := f) 1
      (by simpa only [Nat.cast_one] using hanti)
      (by simpa only [Nat.cast_one] using integrableOn_Ioi_rpow_of_lt (by linarith : -s < -1) zero_lt_one)
      (by simpa only [Nat.cast_one] using fun t (ht : t ∈ Set.Ioi (1 : ℝ)) =>
        Real.rpow_nonneg (zero_le_one.trans ht.le) (-s))
    have hind : (∫ t in Set.Ioi (1 : ℝ), f t) = (s - 1)⁻¹ := by
      dsimp only [f]; rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow,
        show -s + 1 = -(s - 1) by ring, div_neg, neg_div, neg_neg, one_div]
    rw [Nat.cast_one, hind] at htail
    have his : Summable (invPow s) := Real.summable_nat_rpow.mpr (by linarith : -s < -1)
    have hshift : Summable (fun n : ℕ => invPow s (n + 1)) := his.comp_injective Nat.succ_injective
    rw [his.tsum_eq_zero_add, hshift.tsum_eq_zero_add,
      show invPow s 0 = 0 by simp [invPow, Real.zero_rpow (by linarith : -s ≠ 0)],
      zero_add, zero_add, map_one]
    change 1 + ∑' n : ℕ, f ↑(n + 1 + 1) ≤ 1 + (s - 1)⁻¹
    linarith
  have hprod_nn (p : ℕ) (hp : p ∈ S) : 0 ≤ (1 - invPow s p)⁻¹ :=
    inv_nonneg.mpr (sub_nonneg.mpr (hp_lt (mem_filter.mp hp).2).le)
  have hZ : (∏ p ∈ S, (1 - invPow s p)⁻¹) ≤ 1 + (s - 1)⁻¹ := by
    have his : Summable (invPow s) := Real.summable_nat_rpow.mpr (by linarith : -s < -1)
    change (∏ p ∈ P with p.Prime, (1 - invPow s p)⁻¹) ≤ _
    rw [EulerProduct.prod_filter_prime_geometric_eq_tsum_factoredNumbers his P]
    exact (his.tsum_subtype_le (invPow s) (Nat.factoredNumbers P) fun n =>
      Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ n) _).trans htsum_ip
  have hseries : (∑ n ∈ Icc 1 X, wt n) ≤ (1 + (s - 1)⁻¹) ^ z := by
    calc (∑ n ∈ Icc 1 X, wt n)
        = ∑ n ∈ (Icc 1 X).attach.map emb, wt n := by rw [sum_map, ← sum_attach (Icc 1 X) wt]; rfl
      _ ≤ ∑' n : Nat.factoredNumbers P, wt n :=
          hsum.of_norm.sum_le_tsum _ fun n _ => hwt_nn n
      _ = ∏ p ∈ S, ∑' j : ℕ, wt (p ^ j) := hfac.tsum_eq
      _ ≤ ∏ p ∈ S, (1 - invPow s p)⁻¹ ^ z := prod_le_prod (fun _ _ => tsum_nonneg fun _ => hwt_nn _) fun p hp => by
          have hpr := (mem_filter.mp hp).2
          rw [(hlocal hpr).of_norm.tsum_eq_zero_add, pow_zero, show wt 1 = 1 by simp [wt]]
          simp_rw [hwt_pp hpr, pow_succ]
          rw [tsum_mul_left, tsum_mul_right, tsum_geometric_of_lt_one (hp_pos hpr).le (hp_lt hpr)]
          have h1 : 1 - invPow s p ≠ 0 := sub_ne_zero.mpr (hp_lt hpr).ne'
          have he : 1 + invPow s p / (1 - invPow s p) = (1 - invPow s p)⁻¹ := by field_simp [h1]; ring
          rw [mul_comm _ (invPow s p), ← div_eq_mul_inv, ← he]
          exact one_add_mul_self_le_rpow_one_add
            ((by linarith : (-1 : ℝ) ≤ 0).trans (div_nonneg (hp_pos hpr).le (by linarith [hp_lt hpr]))) hz
      _ = (∏ p ∈ S, (1 - invPow s p)⁻¹) ^ z := Real.finsetProd_rpow _ _ hprod_nn _
      _ ≤ (1 + (s - 1)⁻¹) ^ z := Real.rpow_le_rpow (prod_nonneg hprod_nn) hZ hz0
  have hs' : (s - 1)⁻¹ = Real.log (X : ℝ) := by simp only [s]; rw [add_comm, add_sub_cancel_right, inv_inv]
  have htop : (X : ℝ) ^ (Real.log (X : ℝ))⁻¹ = Real.exp 1 := by
    rw [Real.rpow_def_of_pos hX0, mul_inv_cancel₀ hlog.ne']
  have hleX : (∑ m ∈ Icc 1 X, z ^ m.primeFactors.card / (m : ℝ)) ≤ Real.exp 1 * (1 + Real.log (X : ℝ)) ^ z := by
    calc (∑ m ∈ Icc 1 X, z ^ m.primeFactors.card / (m : ℝ))
        ≤ ∑ m ∈ Icc 1 X, Real.exp 1 * wt m := sum_le_sum fun m hm => by
          obtain ⟨hm1, hmX⟩ := mem_Icc.mp hm
          have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
          have ha : (m : ℝ) ^ (Real.log (X : ℝ))⁻¹ ≤ Real.exp 1 :=
            htop ▸ Real.rpow_le_rpow hm0.le (by exact_mod_cast hmX) (inv_nonneg.mpr hlog.le)
          calc z ^ m.primeFactors.card / (m : ℝ)
              = wt m * (m : ℝ) ^ (Real.log (X : ℝ))⁻¹ := by
                simp only [wt, invPow, MonoidHom.coe_mk, OneHom.coe_mk]
                rw [mul_assoc, ← Real.rpow_add hm0, show -s + (Real.log (X : ℝ))⁻¹ = -1 by dsimp only [s]; ring,
                  Real.rpow_neg_one, div_eq_mul_inv]
            _ ≤ Real.exp 1 * wt m := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right ha (hwt_nn m)
      _ = Real.exp 1 * ∑ m ∈ Icc 1 X, wt m := (mul_sum ..).symm
      _ ≤ Real.exp 1 * (1 + Real.log (X : ℝ)) ^ z := mul_le_mul_of_nonneg_left (hs' ▸ hseries) (Real.exp_nonneg _)
  have hN0 : (0 : ℝ) < N := by positivity
  refine hleX.trans ?_
  rw [show (X : ℝ) = (N : ℝ) * N by simp [X], Real.log_mul hN0.ne' hN0.ne', mul_assoc,
    ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (by linarith)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) (by linarith) hz0) (Real.exp_nonneg _)

/- ### 2. Squarefree harmonic lower bound -/

private lemma squarefree_harmonic_lower (N : ℕ) :
    (1 / 4 : ℝ) * Real.log (N : ℝ) ≤ ∑ b ∈ (Icc 1 N).filter Squarefree, (b : ℝ)⁻¹ := by
  classical
  let allH : ℝ := ∑ b ∈ Icc 1 N, (b : ℝ)⁻¹
  have hall_nn : 0 ≤ allH := sum_nonneg fun _ _ => by positivity
  have hlog : Real.log (N : ℝ) ≤ allH := by
    simpa only [Nat.floor_natCast, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
      Rat.cast_natCast, allH] using log_le_harmonic_floor (N : ℝ) (by positivity)
  have htel : ∀ n : ℕ, (∑ d ∈ Icc 2 (n + 2), ((d : ℝ) ^ 2)⁻¹) ≤ 3 / 4 - ((n + 2 : ℕ) : ℝ)⁻¹ := by
    intro n; induction n with
    | zero => norm_num
    | succ n ih =>
      rw [show n + 1 + 2 = (n + 2) + 1 by omega, sum_Icc_succ_top (by omega)]
      set x : ℝ := (n : ℝ) + 2
      have hx : 0 < x := by positivity
      have hS : ((x + 1) ^ 2)⁻¹ ≤ x⁻¹ - (x + 1)⁻¹ :=
        (inv_anti₀ (mul_pos hx (by positivity)) (by nlinarith : x * (x + 1) ≤ (x + 1) ^ 2)).trans_eq
          (by field_simp [hx.ne', (show x + 1 ≠ 0 by positivity)]; ring)
      push_cast at ih ⊢; linarith
  have hsqsum : (∑ d ∈ Icc 2 N, ((d : ℝ) ^ 2)⁻¹) ≤ 3 / 4 :=
    (sum_le_sum_of_subset_of_nonneg (fun d hd => mem_Icc.mpr ⟨(mem_Icc.mp hd).1, (mem_Icc.mp hd).2.trans (by omega)⟩)
      fun _ _ _ => by positivity).trans ((htel N).trans (sub_le_self _ (by positivity)))
  have hbad : (∑ b ∈ (Icc 1 N).filter (fun b => ¬Squarefree b), (b : ℝ)⁻¹) ≤ (3 / 4 : ℝ) * allH := by
    let F (b d : ℕ) : ℝ := if d ^ 2 ∣ b then (b : ℝ)⁻¹ else 0
    have hFnn (b d : ℕ) : 0 ≤ F b d := by dsimp only [F]; split_ifs <;> positivity
    calc (∑ b ∈ (Icc 1 N).filter (fun b => ¬Squarefree b), (b : ℝ)⁻¹)
        ≤ ∑ b ∈ (Icc 1 N).filter (fun b => ¬Squarefree b), ∑ d ∈ Icc 2 N, F b d := sum_le_sum fun b hb => by
          obtain ⟨hB, hns⟩ := mem_filter.mp hb
          have hI := mem_Icc.mp hB
          unfold Squarefree at hns; push Not at hns
          obtain ⟨d, hd, hdu⟩ := hns
          have hd0 : d ≠ 0 := fun h => by subst h; simp at hd; omega
          have hd1 : d ≠ 1 := fun h => by subst h; exact hdu isUnit_one
          have hdI : d ∈ Icc 2 N := mem_Icc.mpr ⟨by omega,
            (Nat.le_mul_of_pos_left d (Nat.pos_of_ne_zero hd0)).trans ((Nat.le_of_dvd (by omega) hd).trans hI.2)⟩
          simpa [F, show d ^ 2 ∣ b by rwa [pow_two]] using single_le_sum (fun x _ => hFnn b x) hdI
      _ ≤ ∑ b ∈ Icc 1 N, ∑ d ∈ Icc 2 N, F b d :=
          sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => sum_nonneg fun _ _ => hFnn ..
      _ = ∑ d ∈ Icc 2 N, ∑ b ∈ (Icc 1 N).filter (fun b => d ^ 2 ∣ b), (b : ℝ)⁻¹ := by
          rw [sum_comm]; exact sum_congr rfl fun d _ => (sum_filter ..).symm
      _ ≤ ∑ d ∈ Icc 2 N, ((d : ℝ) ^ 2)⁻¹ * allH := sum_le_sum fun d hd => by
          have hd0 : 0 < d := by have := (mem_Icc.mp hd).1; omega
          let e : ℕ ↪ ℕ := ⟨fun k => d ^ 2 * k, fun _ _ h => Nat.eq_of_mul_eq_mul_left (pow_pos hd0 2) h⟩
          have hsub : (Icc 1 N).filter (fun b => d ^ 2 ∣ b) ⊆ (Icc 1 N).map e := fun b hb => by
            obtain ⟨hB, k, rfl⟩ := mem_filter.mp hb
            have hk1 : 1 ≤ k := by
              by_contra! h
              have h0 : k = 0 := by omega
              subst h0; simp at hB
            exact Finset.mem_map.mpr ⟨k, mem_Icc.mpr ⟨hk1,
              (Nat.le_mul_of_pos_left _ (pow_pos hd0 2)).trans (mem_Icc.mp hB).2⟩, rfl⟩
          calc (∑ b ∈ (Icc 1 N).filter (fun b => d ^ 2 ∣ b), (b : ℝ)⁻¹)
              ≤ ∑ b ∈ (Icc 1 N).map e, (b : ℝ)⁻¹ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
            _ = ((d : ℝ) ^ 2)⁻¹ * allH := by
                rw [sum_map, mul_sum]; exact sum_congr rfl fun k _ => by
                  change ((d ^ 2 * k : ℕ) : ℝ)⁻¹ = _; rw [Nat.cast_mul, Nat.cast_pow, mul_inv]
      _ = (∑ d ∈ Icc 2 N, ((d : ℝ) ^ 2)⁻¹) * allH := (sum_mul ..).symm
      _ ≤ (3 / 4 : ℝ) * allH := mul_le_mul_of_nonneg_right hsqsum hall_nn
  have hpart : (∑ b ∈ (Icc 1 N).filter Squarefree, (b : ℝ)⁻¹) +
      (∑ b ∈ (Icc 1 N).filter (fun b => ¬Squarefree b), (b : ℝ)⁻¹) = allH :=
    sum_filter_add_sum_filter_not (Icc 1 N) Squarefree _
  linarith

/- ### 3. Squarefree multiplier fibers and nonuniform-to-uniform reduction -/

private def ThreeFree (F : Finset (Finset ℕ)) : Prop :=
  ¬ ∃ U V W : Finset ℕ, U ∈ F ∧ V ∈ F ∧ W ∈ F ∧
    U ≠ V ∧ U ≠ W ∧ V ≠ W ∧ U ∩ V = U ∩ W ∧ U ∩ V = V ∩ W

private lemma harmonic_product_le {N : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Icc 1 N) (hfree : ¬ Erdos856.HasEqualLcmTuple 3 A) {C z : ℝ}
    (hbound : ∀ (P : Finset ℕ) (F : Finset (Finset ℕ)),
      (∀ U ∈ F, U ⊆ P) → ThreeFree F → (F.card : ℝ) ≤ C * z ^ P.card) :
    (∑ a ∈ A, (a : ℝ)⁻¹) * (∑ b ∈ (Icc 1 N).filter Squarefree, (b : ℝ)⁻¹) ≤
      C * ∑ m ∈ Icc 1 (N * N), z ^ m.primeFactors.card / (m : ℝ) := by
  let B := (Icc 1 N).filter Squarefree
  have hB : ∀ b ∈ B, Squarefree b := fun _ hb => (mem_filter.mp hb).2
  let fib (m : ℕ) := (A ×ˢ B).filter fun p => p.1 * p.2 = m
  have hmap : ∀ p ∈ A ×ˢ B, p.1 * p.2 ∈ Icc 1 (N * N) := fun p hp => by
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    obtain ⟨ha1, haN⟩ := mem_Icc.mp (hA ha)
    obtain ⟨hb1, hbN⟩ := mem_Icc.mp ((filter_subset ..) hb)
    exact mem_Icc.mpr ⟨by simpa using Nat.mul_le_mul ha1 hb1, Nat.mul_le_mul haN hbN⟩
  have hmul_gcd {a b c d m : ℕ} (hc : c ≠ 0) (hp : a * b = m) (hq : c * d = m) :
      b.gcd d * a.lcm c = m := by
    have he : a.gcd c * b = c * b.gcd d := by
      calc a.gcd c * b = (a * b).gcd (c * b) := (Nat.gcd_mul_right ..).symm
        _ = (c * d).gcd (c * b) := by rw [hp, hq]
        _ = c * b.gcd d := by rw [Nat.gcd_mul_left, Nat.gcd_comm d b]
    apply mul_left_cancel₀ hc
    calc c * (b.gcd d * a.lcm c) = (a.gcd c * b) * a.lcm c := by rw [← mul_assoc, ← he]
      _ = (a.gcd c * a.lcm c) * b := by ac_rfl
      _ = c * m := by rw [Nat.gcd_mul_lcm, ← hp]; ac_rfl
  have hlcm_eq {p q : ℕ × ℕ} {m : ℕ} (hm : m ≠ 0) (hp : p.1 * p.2 = m) (hq : q.1 * q.2 = m)
      (hb : Squarefree p.2) (hc : Squarefree q.2) :
      p.1.lcm q.1 = m / ∏ e ∈ p.2.primeFactors ∩ q.2.primeFactors, e := by
    have hq1 : q.1 ≠ 0 := fun h => hm (by simpa [h] using hq.symm)
    have hgcd : p.2.gcd q.2 = ∏ e ∈ p.2.primeFactors ∩ q.2.primeFactors, e := by
      rw [← Nat.primeFactors_gcd hb.ne_zero hc.ne_zero]
      exact (Nat.prod_primeFactors_of_squarefree (hb.squarefree_of_dvd (Nat.gcd_dvd_left ..))).symm
    rw [← hgcd, ← hmul_gcd hq1 hp hq]
    exact (Nat.mul_div_cancel_left _ (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hb.ne_zero))).symm
  have hfib_le (m : ℕ) (hm : m ∈ Icc 1 (N * N)) : ((fib m).card : ℝ) ≤ C * z ^ m.primeFactors.card := by
    have hm0 : m ≠ 0 := by have := (mem_Icc.mp hm).1; omega
    let F := (fib m).image fun p => p.2.primeFactors
    have hcard : F.card = (fib m).card := card_image_of_injOn fun p hp q hq he => by
      obtain ⟨hpr1, hpm⟩ := mem_filter.mp hp; obtain ⟨hpr2, hqm⟩ := mem_filter.mp hq
      have hpb := hB _ (mem_product.mp hpr1).2; have hqb := hB _ (mem_product.mp hpr2).2
      have h2 : p.2 = q.2 := by
        rw [← Nat.prod_primeFactors_of_squarefree hpb, ← Nat.prod_primeFactors_of_squarefree hqb, he]
      exact Prod.ext (mul_right_cancel₀ hpb.ne_zero (by rw [hpm, h2, hqm])) h2
    have hsub : ∀ U ∈ F, U ⊆ m.primeFactors := fun U hU => by
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hU
      have hpm := (mem_filter.mp hp).2
      intro e he; obtain ⟨hpr, hdiv, _⟩ := Nat.mem_primeFactors.mp he
      exact hpr.mem_primeFactors (hdiv.trans ⟨p.1, by rw [mul_comm, hpm]⟩) hm0
    have htf : ThreeFree F := by
      rintro ⟨U, V, W, hU, hV, hW, hUV, hUW, hVW, hI, hJ⟩
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hU
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hV
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hW
      obtain ⟨hpAB, hpm⟩ := mem_filter.mp hp; obtain ⟨hpa, hpb⟩ := mem_product.mp hpAB
      obtain ⟨hqAB, hqm⟩ := mem_filter.mp hq; obtain ⟨hqa, hqb⟩ := mem_product.mp hqAB
      obtain ⟨hrAB, hrm⟩ := mem_filter.mp hr; obtain ⟨hra, hrb⟩ := mem_product.mp hrAB
      have eq1 {u v : ℕ × ℕ} (hu : u.1 * u.2 = m) (hv : v.1 * v.2 = m) (h : u.1 = v.1) : u = v := by
        have hu1 : u.1 ≠ 0 := fun h0 => hm0 (by rw [h0, zero_mul] at hu; exact hu.symm)
        exact Prod.ext h (mul_left_cancel₀ hu1 (by rw [hu, h, hv]))
      have hpq : p.1 ≠ q.1 := fun h => hUV (congrArg (fun t : ℕ × ℕ => t.2.primeFactors) (eq1 hpm hqm h))
      have hpr : p.1 ≠ r.1 := fun h => hUW (congrArg (fun t : ℕ × ℕ => t.2.primeFactors) (eq1 hpm hrm h))
      have hqr : q.1 ≠ r.1 := fun h => hVW (congrArg (fun t : ℕ × ℕ => t.2.primeFactors) (eq1 hqm hrm h))
      have hpqc := hlcm_eq hm0 hpm hqm (hB _ hpb) (hB _ hqb)
      have hprc := hlcm_eq hm0 hpm hrm (hB _ hpb) (hB _ hrb)
      have hqrc := hlcm_eq hm0 hqm hrm (hB _ hqb) (hB _ hrb)
      rw [← hI] at hprc; rw [← hJ] at hqrc
      refine hfree ⟨{p.1, q.1, r.1}, insert_subset hpa (insert_subset hqa (singleton_subset_iff.mpr hra)),
        by simp [hpq, hpr, hqr], m / ∏ e ∈ p.2.primeFactors ∩ q.2.primeFactors, e, ?_⟩
      intro a ha b hb hab
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact hpqc
      · exact hprc
      · rw [Nat.lcm_comm]; exact hpqc
      · exact (hab rfl).elim
      · exact hqrc
      · rw [Nat.lcm_comm]; exact hprc
      · rw [Nat.lcm_comm]; exact hqrc
      · exact (hab rfl).elim
    rw [← hcard]; exact hbound m.primeFactors F hsub htf
  calc (∑ a ∈ A, (a : ℝ)⁻¹) * (∑ b ∈ B, (b : ℝ)⁻¹)
      = ∑ p ∈ A ×ˢ B, ((p.1 * p.2 : ℕ) : ℝ)⁻¹ := by
        rw [sum_mul, sum_product]; simp_rw [mul_sum, Nat.cast_mul, mul_inv_rev, mul_comm]
    _ = ∑ m ∈ Icc 1 (N * N), ∑ p ∈ fib m, ((p.1 * p.2 : ℕ) : ℝ)⁻¹ :=
        (sum_fiberwise_of_maps_to hmap _).symm
    _ = ∑ m ∈ Icc 1 (N * N), ((fib m).card : ℝ) / (m : ℝ) := sum_congr rfl fun m _ => by
        rw [sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]]
        simp [div_eq_mul_inv, nsmul_eq_mul]
    _ ≤ C * ∑ m ∈ Icc 1 (N * N), z ^ m.primeFactors.card / (m : ℝ) := by
        rw [mul_sum]; refine sum_le_sum fun m hm => ?_
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (hfib_le m hm) (by positivity)

/- ### 4. Naslund–Sawin slice-rank bound for uniform 3-sunflower-free families -/

private lemma diagonal_slice_bound {I R₁ R₂ R₃ : Type*} [Fintype I]
    [Fintype R₁] [Fintype R₂] [Fintype R₃] (T : I → I → I → ℝ)
    (hd : ∀ i, T i i i ≠ 0) (hoff : ∀ x y z, ¬ (x = y ∧ x = z) → T x y z = 0)
    (f₁ : R₁ → I → ℝ) (f₂ : R₂ → I → ℝ) (f₃ : R₃ → I → ℝ)
    (g₁ : R₁ → I → I → ℝ) (g₂ : R₂ → I → I → ℝ) (g₃ : R₃ → I → I → ℝ)
    (hs : ∀ x y z, T x y z = (∑ a, f₁ a x * g₁ a y z) + (∑ b, f₂ b y * g₂ b x z) +
      (∑ c, f₃ c z * g₃ c x y)) :
    Fintype.card I ≤ Fintype.card R₁ + Fintype.card R₂ + Fintype.card R₃ := by
  classical
  let L : (I → ℝ) →ₗ[ℝ] (R₃ → ℝ) :=
    { toFun := fun w c => ∑ z, w z * f₃ c z
      map_add' := fun x y => funext fun c => by simp [add_mul, sum_add_distrib]
      map_smul' := fun t x => funext fun c => by simp [mul_assoc, mul_sum] }
  let supp (w : L.ker) : Finset I := univ.filter fun i => (w : I → ℝ) i ≠ 0
  let S := (univ : Finset I).powerset.filter fun s => ∃ w : L.ker, supp w = s
  obtain ⟨s, hsS, hmax⟩ := S.exists_max_image card
    ⟨supp 0, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), 0, rfl⟩⟩
  obtain ⟨w, hw⟩ := (mem_filter.mp hsS).2
  have hsub (v : L.ker) : supp v ⊆ s := by
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
      ((univ : Finset I).image fun i => -((w : I → ℝ) i) / (v : I → ℝ) i)
    have hu : s ∪ supp v ⊆ supp (w + t • v) := fun i hi => by
      simp only [supp, mem_filter, mem_univ, true_and]
      intro hz; change (w : I → ℝ) i + t * (v : I → ℝ) i = 0 at hz
      by_cases hv : (v : I → ℝ) i = 0
      · have hi' : i ∈ s := (mem_union.mp hi).resolve_right fun h => by simp [supp, hv] at h
        have hw' : (w : I → ℝ) i ≠ 0 := by simpa [← hw, supp] using hi'
        exact hw' (by simpa [hv] using hz)
      · exact ht (mem_image.mpr ⟨i, mem_univ _, ((eq_div_iff hv).mpr (by linarith)).symm⟩)
    have heq : s = s ∪ supp v := eq_of_subset_of_card_le subset_union_left
      ((card_le_card hu).trans (hmax _ (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), w + t • v, rfl⟩)))
    exact fun i hi => heq ▸ mem_union_right s hi
  let restr : L.ker →ₗ[ℝ] (s → ℝ) :=
    { toFun := fun v i => (v : I → ℝ) i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective restr := fun x y hxy => Subtype.ext <| funext fun i => by
    by_cases hi : i ∈ s
    · exact congrFun hxy ⟨i, hi⟩
    · exact sub_eq_zero.mp (by_contra fun hn => hi (hsub (x - y) (by simpa [supp] using hn)))
  have hker_le : Module.finrank ℝ L.ker ≤ s.card := by
    have := LinearMap.finrank_le_finrank_of_injective hinj
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at this
  have hR := Submodule.finrank_le L.range
  have hN := L.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at hR hN
  have hkill (c : R₃) : ∑ z, (w : I → ℝ) z * f₃ c z = 0 := congrFun (LinearMap.mem_ker.mp w.2) c
  let U : Matrix (↥s) (R₁ ⊕ R₂) ℝ := fun x a => match a with
    | .inl a => f₁ a x | .inr b => ∑ z, (w : I → ℝ) z * g₂ b x z
  let V : Matrix (R₁ ⊕ R₂) (↥s) ℝ := fun a y => match a with
    | .inl a => ∑ z, (w : I → ℝ) z * g₁ a y z | .inr b => f₂ b y
  let d : s → ℝ := fun x => (w : I → ℝ) x * T x x x
  have heq : U * V = Matrix.diagonal d := by
    ext x y
    have hcon : (∑ z, (w : I → ℝ) z * T x y z) =
        (∑ a, f₁ a x * ∑ z, (w : I → ℝ) z * g₁ a y z) +
        (∑ b, (∑ z, (w : I → ℝ) z * g₂ b x z) * f₂ b y) := by
      simp only [hs x y, mul_add, sum_add_distrib, mul_sum]
      rw [sum_comm (s := univ) (t := (univ : Finset R₁)), sum_comm (s := univ) (t := (univ : Finset R₂)),
        sum_comm (s := univ) (t := (univ : Finset R₃))]
      have hz : (∑ c : R₃, ∑ z : I, (w : I → ℝ) z * (f₃ c z * g₃ c x y)) = 0 :=
        sum_eq_zero fun c _ => by simp only [← mul_assoc, ← sum_mul, hkill, zero_mul]
      rw [hz, add_zero]; congr 1
      · exact sum_congr rfl fun a _ => sum_congr rfl fun z _ => by ring
      · exact sum_congr rfl fun b _ => by rw [sum_mul]; exact sum_congr rfl fun z _ => by ring
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    change (∑ a, f₁ a x * ∑ z, (w : I → ℝ) z * g₁ a y z) +
      (∑ b, (∑ z, (w : I → ℝ) z * g₂ b x z) * f₂ b y) = Matrix.diagonal d x y
    rw [← hcon, Matrix.diagonal_apply]
    by_cases hxy : x = y
    · subst hxy; rw [if_pos rfl, sum_eq_single x.1]
      · intro z _ hz; rw [hoff x x z fun h => hz h.2.symm, mul_zero]
      · simp
    · rw [if_neg hxy]; exact sum_eq_zero fun z _ => by rw [hoff x y z fun h => hxy (Subtype.ext h.1), mul_zero]
  have hdn (x : s) : d x ≠ 0 := mul_ne_zero (by simpa [← hw, supp] using x.2) (hd x)
  have hrank : (Matrix.diagonal d).rank = s.card := by
    rw [Matrix.rank_diagonal]
    exact (Fintype.card_congr (Equiv.subtypeUnivEquiv hdn)).trans (Fintype.card_coe s)
  have hh := (Matrix.rank_mul_le_left U V).trans (Matrix.rank_le_card_width U)
  rw [heq, hrank, Fintype.card_sum] at hh
  omega

private lemma uniform_bound (P : Finset ℕ) (F : Finset (Finset ℕ)) (k : ℕ)
    (hsub : ∀ A ∈ F, A ⊆ P) (hfree : ThreeFree F) (hcard : ∀ A ∈ F, A.card = k) :
    (F.card : ℝ) ≤ 3 * (3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) ^ P.card := by
  classical
  let ind (A : Finset ℕ) (a : ℕ) : ℝ := if a ∈ A then 1 else 0
  let u (x : F) (a : P) : ℝ := ind x.1 a.1
  let T (x y z : F) : ℝ := ∏ a : P, (2 - u x a - u y a - u z a)
  let low : Finset (Finset ↥P) := (univ : Finset ↥P).powerset.filter fun s => s.card ≤ P.card / 3
  let Choice := ↥P → Option (Fin 3)
  let S (c : Choice) (i : Fin 3) : Finset ↥P := univ.filter fun a => c a = some i
  have hsmall (c : Choice) : ∃ i, (S c i).card ≤ P.card / 3 := by
    have hcnt : (∑ i : Fin 3, (S c i).card) ≤ P.card := by
      calc (∑ i : Fin 3, (S c i).card) = ∑ i : Fin 3, ∑ a : P, if c a = some i then 1 else 0 := by
            simp [S, sum_boole]
        _ = ∑ a : P, ∑ i : Fin 3, if c a = some i then 1 else 0 := sum_comm
        _ ≤ ∑ _a : P, 1 := sum_le_sum fun a _ => by cases c a <;> simp
        _ = P.card := by simp
    by_contra! hn; rw [Fin.sum_univ_three] at hcnt; have := hn 0; have := hn 1; have := hn 2; omega
  let leg (c : Choice) : Fin 3 := (hsmall c).choose
  let small (c : Choice) : low := ⟨S c (leg c), mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), (hsmall c).choose_spec⟩⟩
  let key (c : Choice) : Fin 3 × low := (leg c, small c)
  let W (X : Fin 3 → F) (a : P) (o : Option (Fin 3)) : ℝ := match o with | none => 2 | some i => -u (X i) a
  let basis (s : low) (x : F) : ℝ := ∏ a ∈ s.1, -u x a
  let grp (i : Fin 3) (s : low) (Y : Fin 3 → F) : ℝ :=
    ∑ c ∈ univ.filter (fun c => key c = (i, s)), ∏ a ∈ univ.filter (fun a => c a ≠ some i), W Y a (c a)
  let tri (x y z : F) : Fin 3 → F := ![x, y, z]
  have hsplit (X Y : Fin 3 → F) (i : Fin 3) (s : low) (hXY : ∀ j, j ≠ i → X j = Y j) :
      (∑ c ∈ univ.filter (fun c => key c = (i, s)), ∏ a, W X a (c a)) = basis s (X i) * grp i s Y := by
    simp only [grp, mul_sum]; refine sum_congr rfl fun c hc => ?_
    have hp := (mem_filter.mp hc).2
    have hi : leg c = i := congrArg Prod.fst hp
    have hs' : (small c).1 = s.1 := congrArg (fun p : Fin 3 × low => p.2.1) hp
    have hS : S c i = s.1 := by simpa [small, hi] using hs'
    rw [← prod_filter_mul_prod_filter_not univ (fun a => c a = some i)]
    congr 1
    · change (∏ a ∈ S c i, W X a (c a)) = ∏ a ∈ s.1, -u (X i) a
      rw [← hS]; exact prod_congr rfl fun a ha => by rw [(mem_filter.mp ha).2]
    · refine prod_congr rfl fun a ha => ?_
      have hne := (mem_filter.mp ha).2
      cases hca : c a with
      | none => rfl
      | some j => simp only [W, hXY j fun h => hne (h ▸ hca)]
  have hs (x y z : F) : T x y z = (∑ s : low, basis s x * grp 0 s (tri y y z)) +
      (∑ s : low, basis s y * grp 1 s (tri x x z)) + (∑ s : low, basis s z * grp 2 s (tri x y y)) := by
    have hexp : T x y z = ∑ c : Choice, ∏ a, W (tri x y z) a (c a) := by
      rw [← Fintype.prod_sum]; refine prod_congr rfl fun a _ => ?_
      rw [Fintype.sum_option, Fin.sum_univ_three]
      change 2 - u x a - u y a - u z a = 2 + (-u x a + -u y a + -u z a); ring
    rw [hexp, ← sum_fiberwise univ key, Fintype.sum_prod_type, Fin.sum_univ_three]
    rw [sum_congr rfl fun s _ => hsplit (tri x y z) (tri y y z) 0 s (fun j hj => by fin_cases j <;> simp_all [tri]),
      sum_congr rfl fun s _ => hsplit (tri x y z) (tri x x z) 1 s (fun j hj => by fin_cases j <;> simp_all [tri]),
      sum_congr rfl fun s _ => hsplit (tri x y z) (tri x y y) 2 s (fun j hj => by fin_cases j <;> simp_all [tri])]
    rfl
  have hd (x : F) : T x x x ≠ 0 := prod_ne_zero_iff.mpr fun a _ => by
    change 2 - ind x.1 a.1 - ind x.1 a.1 - ind x.1 a.1 ≠ 0
    by_cases h : a.1 ∈ x.1 <;> norm_num [ind, h]
  have hoff (x y z : F) (h : ¬(x = y ∧ x = z)) : T x y z = 0 := by
    by_contra hne
    have hpt (a : ℕ) (ha : a ∈ P) : 2 - ind x.1 a - ind y.1 a - ind z.1 a ≠ 0 :=
      prod_ne_zero_iff.mp hne ⟨a, ha⟩ (mem_univ _)
    have hab (a : ℕ) (hx : a ∈ x.1) (hy : a ∈ y.1) : a ∈ z.1 :=
      by_contra fun hz => hpt a (hsub _ x.2 hx) (by norm_num [ind, hx, hy, hz])
    have hac (a : ℕ) (hx : a ∈ x.1) (hz : a ∈ z.1) : a ∈ y.1 :=
      by_contra fun hy => hpt a (hsub _ x.2 hx) (by norm_num [ind, hx, hy, hz])
    have hbc (a : ℕ) (hy : a ∈ y.1) (hz : a ∈ z.1) : a ∈ x.1 :=
      by_contra fun hx => hpt a (hsub _ y.2 hy) (by norm_num [ind, hx, hy, hz])
    have hxy : x.1 ≠ y.1 := fun heq => h ⟨Subtype.ext heq, Subtype.ext <|
      eq_of_subset_of_card_le (fun a ha => hab a ha (heq ▸ ha)) (by rw [hcard _ z.2, hcard _ x.2])⟩
    have hxz : x.1 ≠ z.1 := fun heq => hxy <|
      eq_of_subset_of_card_le (fun a ha => hac a ha (heq ▸ ha)) (by rw [hcard _ y.2, hcard _ x.2])
    have hyz : y.1 ≠ z.1 := fun heq => hxy <|
      (eq_of_subset_of_card_le (fun a ha => hbc a ha (heq ▸ ha)) (by rw [hcard _ x.2, hcard _ y.2])).symm
    exact hfree ⟨x.1, y.1, z.1, x.2, y.2, z.2, hxy, hxz, hyz,
      by ext a; simp only [mem_inter]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hab a h1 h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hac a h1 h2⟩⟩,
      by ext a; simp only [mem_inter]; exact ⟨fun ⟨h1, h2⟩ => ⟨h2, hab a h1 h2⟩, fun ⟨h1, h2⟩ => ⟨hbc a h1 h2, h1⟩⟩⟩
  have hcomb : F.card ≤ 3 * low.card := by
    have := diagonal_slice_bound T hd hoff basis basis basis
      (fun s y z => grp 0 s (tri y y z)) (fun s x z => grp 1 s (tri x x z))
      (fun s x y => grp 2 s (tri x y y)) hs
    simp only [Fintype.card_coe] at this; omega
  have hlow : (low.card : ℝ) ≤ (3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) ^ P.card := by
    set K : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)
    have hroot : K * ((1 / 2 : ℝ) + 1) = 3 / (2 : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [eq_div_iff (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne']
      have hr : K * (2 : ℝ) ^ ((2 : ℝ) / 3) = 2 := by
        dsimp only [K]; rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num
      linarith [show K * ((1 / 2 : ℝ) + 1) * (2 : ℝ) ^ ((2 : ℝ) / 3) = (K * (2 : ℝ) ^ ((2 : ℝ) / 3)) * ((1 / 2 : ℝ) + 1) by ring]
    calc (low.card : ℝ) = ∑ _t ∈ low, (1 : ℝ) := by simp
      _ ≤ ∑ t ∈ low, K ^ P.card * (1 / 2 : ℝ) ^ t.card := sum_le_sum fun t ht => by
          have h3 : (t.card : ℝ) ≤ (P.card : ℝ) / 3 := by
            have : t.card * 3 ≤ P.card := (Nat.le_div_iff_mul_le (by decide)).mp (mem_filter.mp ht).2
            have : (t.card : ℝ) * 3 ≤ P.card := by exact_mod_cast this
            linarith
          have he : (2 : ℝ) ^ ((P.card : ℝ) / 3) = K ^ P.card := by
            rw [show (P.card : ℝ) / 3 = (1 / 3 : ℝ) * P.card by ring, Real.rpow_mul_natCast (by norm_num)]
          have hpow : (2 : ℝ) ^ t.card ≤ K ^ P.card := by
            rw [← Real.rpow_natCast, ← he]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h3
          simpa only [div_eq_mul_inv, one_mul, inv_pow] using
            (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ t.card)).mpr (by simpa only [one_mul] using hpow)
      _ ≤ ∑ t ∈ (univ : Finset ↥P).powerset, K ^ P.card * (1 / 2 : ℝ) ^ t.card :=
          sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => by positivity
      _ = K ^ P.card * ((1 / 2 : ℝ) + 1) ^ P.card := by
          rw [← mul_sum]
          simpa only [one_pow, mul_one, card_univ, Fintype.card_coe] using
            congrArg (K ^ P.card * ·) (sum_pow_mul_eq_add_pow (1 / 2 : ℝ) 1 (univ : Finset ↥P))
      _ = (3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) ^ P.card := by rw [← mul_pow, hroot]
  exact (by exact_mod_cast hcomb : (F.card : ℝ) ≤ 3 * low.card).trans (mul_le_mul_of_nonneg_left hlow (by norm_num))

end Erdos856ThreeUpperShort

theorem OMA.solution : type_of% @Erdos856.erdos_856.variants.tang_zhang_three_upper := by
  open Erdos856ThreeUpperShort in
  intro ε hε
  set base : ℝ := 3 / (2 : ℝ) ^ ((2 : ℝ) / 3)
  have hbase1 : 1 ≤ base := by
    have h2 : (2 : ℝ) ^ ((2 : ℝ) / 3) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) / 3 ≤ 1)
    rw [le_div_iff₀ (by positivity), one_mul]; linarith
  set η := ε / 2
  set z := base + η
  set C := (3 : ℝ) * (1 + base / η)
  have hη : 0 < η := by positivity
  have hz : 1 ≤ z := by linarith
  have hC : 0 < C := by positivity
  have hbound (P : Finset ℕ) (F : Finset (Finset ℕ)) (hsub : ∀ U ∈ F, U ⊆ P) (hfree : ThreeFree F) :
      (F.card : ℝ) ≤ C * z ^ P.card := by
    have hmaps : (F : Set (Finset ℕ)).MapsTo card (range (P.card + 1)) := fun U hU =>
      mem_range.mpr (Nat.lt_succ_of_le (card_le_card (hsub U hU)))
    have hber : (P.card : ℝ) + 1 ≤ (1 + base / η) * (1 + η / base) ^ P.card := by
      have h1 : 1 + (P.card : ℝ) * (η / base) ≤ (1 + η / base) ^ P.card :=
        one_add_mul_le_pow (by linarith [show 0 ≤ η / base by positivity]) P.card
      have hn : (P.card : ℝ) ≤ (base / η) * (1 + η / base) ^ P.card := by
        have := mul_le_mul_of_nonneg_left (show (P.card : ℝ) * (η / base) ≤ (1 + η / base) ^ P.card by linarith)
          (show 0 ≤ base / η by positivity)
        rwa [show base / η * (P.card * (η / base)) = P.card by field_simp] at this
      have hp : 1 ≤ (1 + η / base) ^ P.card :=
        (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (by positivity))).trans h1
      rw [add_mul, one_mul]; linarith
    calc (F.card : ℝ) = ∑ k ∈ range (P.card + 1), ((F.filter fun U => U.card = k).card : ℝ) := by
          exact_mod_cast card_eq_sum_card_fiberwise hmaps
      _ ≤ ∑ _k ∈ range (P.card + 1), 3 * base ^ P.card := sum_le_sum fun k _ =>
          uniform_bound P _ k (fun U hU => hsub U (mem_filter.mp hU).1)
            (fun ⟨U, V, W, hU, hV, hW, rest⟩ => hfree ⟨U, V, W, (mem_filter.mp hU).1,
              (mem_filter.mp hV).1, (mem_filter.mp hW).1, rest⟩) (fun _ hU => (mem_filter.mp hU).2)
      _ = (3 * ((P.card : ℝ) + 1)) * base ^ P.card := by simp [nsmul_eq_mul]; ring
      _ ≤ (3 * ((1 + base / η) * (1 + η / base) ^ P.card)) * base ^ P.card := by gcongr
      _ = C * z ^ P.card := by
          have he : (1 + η / base) * base = z := by dsimp only [z]; field_simp
          rw [← he, mul_pow]; dsimp only [C]; ring
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ η) atTop atTop :=
    (tendsto_rpow_atTop hη).comp hlog
  filter_upwards [eventually_ge_atTop 2, hlog.eventually_ge_atTop 1,
    hpow.eventually_ge_atTop (4 * (C * (Real.exp 1 * 3 ^ z)))] with N hN hlogN hconst
  have hl0 : 0 < Real.log (N : ℝ) := by linarith
  have hmass : (1 / 4 : ℝ) * Real.log (N : ℝ) ≤ ∑ b ∈ (Icc 1 N).filter Squarefree, (b : ℝ)⁻¹ :=
    squarefree_harmonic_lower N
  have hmass_pos : 0 < ∑ b ∈ (Icc 1 N).filter Squarefree, (b : ℝ)⁻¹ := by linarith
  have hprod : Erdos856.f 3 N * (∑ b ∈ (Icc 1 N).filter Squarefree, (b : ℝ)⁻¹) ≤
      (C * (Real.exp 1 * 3 ^ z)) * Real.log (N : ℝ) ^ z := by
    rw [← le_div_iff₀ hmass_pos]
    refine csSup_le ⟨0, ∅, empty_subset _, fun ⟨S, hsub, hS, _⟩ => by simp [subset_empty.mp hsub] at hS, by simp⟩ ?_
    rintro _ ⟨A, hA, hfree, rfl⟩
    rw [le_div_iff₀ hmass_pos]
    calc (∑ a ∈ A, (a : ℝ)⁻¹) * (∑ b ∈ (Icc 1 N).filter Squarefree, (b : ℝ)⁻¹)
        ≤ C * ∑ m ∈ Icc 1 (N * N), z ^ m.primeFactors.card / (m : ℝ) := harmonic_product_le hA hfree hbound
      _ ≤ C * ((Real.exp 1 * 3 ^ z) * Real.log (N : ℝ) ^ z) :=
          mul_le_mul_of_nonneg_left (weighted_harmonic_square_le hz hN hlogN) hC.le
      _ = (C * (Real.exp 1 * 3 ^ z)) * Real.log (N : ℝ) ^ z := by ring
  by_cases hf0 : Erdos856.f 3 N ≤ 0
  · exact hf0.trans (Real.rpow_nonneg hl0.le _)
  have hdiv : Erdos856.f 3 N ≤ (4 * (C * (Real.exp 1 * 3 ^ z))) * Real.log (N : ℝ) ^ (z - 1) := by
    rw [Real.rpow_sub hl0, Real.rpow_one, ← mul_div_assoc, le_div_iff₀ hl0]
    nlinarith [mul_le_mul_of_nonneg_left hmass (le_of_not_ge hf0)]
  calc Erdos856.f 3 N ≤ (4 * (C * (Real.exp 1 * 3 ^ z))) * Real.log (N : ℝ) ^ (z - 1) := hdiv
    _ ≤ Real.log (N : ℝ) ^ η * Real.log (N : ℝ) ^ (z - 1) :=
        mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg hl0.le _)
    _ = Real.log (N : ℝ) ^ (base - 1 + ε) := by
        rw [mul_comm, ← Real.rpow_add hl0]; congr 1; dsimp only [z, η]; ring
