import OMAStatements.S_mo_407205
import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic

open OMA.S_mo_407205
open Finset Filter Real Nat

namespace OMA.P_mo_407205

def block (x : ℕ) := (8*x).primesLE \ x.primesLE

lemma block_mem {x p : ℕ} : p ∈ block x ↔ x < p ∧ p ≤ 8*x ∧ p.Prime := by
  rw [block, Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨h,hp⟩,hn⟩
    exact ⟨lt_of_not_ge fun h' => hn ⟨h',hp⟩,h,hp⟩
  · rintro ⟨h,h',hp⟩
    exact ⟨⟨h',hp⟩,fun hh => (not_le_of_gt h) hh.1⟩

lemma log_small (e : ℝ) (he : 0 < e) :
    ∀ᶠ x : ℝ in atTop, Real.log x ≤ e * Real.sqrt x := by
  have h := (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).bound he
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  rw [← Real.sqrt_eq_rpow] at hx
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx1),
    abs_of_nonneg (Real.sqrt_nonneg x)] using hx

lemma theta_lower : ∀ᶠ n : ℕ in atTop,
    (n : ℝ) * Real.log 2 / 2 ≤ Chebyshev.theta n := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := log_small (Real.log 2 / 16) (by positivity : 0 < Real.log 2 / 16)
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht' : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith) ht
  filter_upwards [ht.eventually h, ht'.eventually h, eventually_ge_atTop (1 : ℕ)] with n hn hn' h1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h1
  have hs := Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ))
  have hs' := Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ)+1)
  have hsle : Real.sqrt ((n : ℝ)+1) ≤ (n : ℝ)+1 := by
    nlinarith [Real.sqrt_nonneg ((n : ℝ)+1)]
  have H := Chebyshev.theta_ge n
  have H1 : 2 * Real.sqrt (n : ℝ) * Real.log n ≤ (n : ℝ) * Real.log 2 / 8 := by
    calc
      _ ≤ 2 * Real.sqrt (n : ℝ) * (Real.log 2 / 16 * Real.sqrt n) :=
        mul_le_mul_of_nonneg_left hn (by positivity)
      _ = Real.log 2 / 8 * (Real.sqrt (n : ℝ))^2 := by ring
      _ = _ := by rw [hs]; ring
  have H2 := hn'.trans (mul_le_mul_of_nonneg_left hsle (show 0 ≤ Real.log 2 / 16 by positivity))
  push_cast at H
  linarith [mul_le_mul_of_nonneg_left hn1 h2.le]

lemma block_sum (x : ℕ) :
    ∑ p ∈ block x, Real.log (p : ℝ) = Chebyshev.theta (↑(8*x) : ℝ) - Chebyshev.theta (x : ℝ) := by
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log, block,
    ← Finset.sum_sdiff (Nat.primesLE_mono (by omega : x ≤ 8*x))] <;> ring

lemma block_bounds : ∃ K : ℕ, 8 ≤ K ∧ ∀ x ≥ K,
    (x : ℝ) * Real.log 2 ≤ ((block x).card : ℝ) * Real.log (x : ℝ) := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp theta_lower
  refine ⟨max K 8, le_max_right .., fun x hx => ?_⟩
  have hx8 : 8 ≤ x := le_trans (le_max_right ..) hx
  have hx1 : (1:ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl := hK (8*x) (by omega)
  have hu := Chebyshev.theta_le_log4_mul_x (x := (x : ℝ)) (by positivity)
  have h4 : Real.log 4 = 2 * Real.log 2 := by rw [show (4:ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; ring
  have hlog : Real.log (↑(8*x) : ℝ) ≤ 2 * Real.log (x : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) (by positivity)]
    have := Real.log_le_log (by norm_num : (0:ℝ)<8) (show (8:ℝ) ≤ x by exact_mod_cast hx8)
    linarith
  have hs : ∑ p ∈ block x, Real.log (p : ℝ) ≤ ((block x).card : ℝ) * (2 * Real.log (x : ℝ)) := by
    calc
      _ ≤ ∑ p ∈ block x, (2 * Real.log (x : ℝ)) := sum_le_sum fun p hp =>
        (Real.log_le_log (by have := (block_mem.mp hp).2.2.two_le; positivity)
          (by exact_mod_cast (block_mem.mp hp).2.1)).trans hlog
      _ = _ := by simp <;> ring
  rw [block_sum] at hs
  norm_num [Nat.cast_mul, h4] at hl hs hu
  linarith

lemma block_recip (x : ℕ) (hx : 1 < x) :
    ∑ p ∈ block x, (p : ℝ)⁻¹ ≤ 8 * Real.log 4 / Real.log (x : ℝ) := by
  have hx1 : (1:ℝ) < x := by exact_mod_cast hx
  have hx0 : (0:ℝ) < x := by positivity
  have hl := Real.log_pos hx1
  have h : ((block x).card : ℝ) * Real.log (x : ℝ) ≤ Real.log 4 * (8*x : ℕ) := by
    calc
      _ = ∑ p ∈ block x, Real.log (x : ℝ) := by simp
      _ ≤ ∑ p ∈ block x, Real.log (p : ℝ) := sum_le_sum fun p hp =>
        Real.log_le_log hx0 (by exact_mod_cast (block_mem.mp hp).1.le)
      _ ≤ _ := by
        rw [block_sum]
        linarith [Chebyshev.theta_nonneg (x : ℝ),
          Chebyshev.theta_le_log4_mul_x (x := (↑(8*x) : ℝ)) (by positivity)]
  calc
    _ ≤ ∑ p ∈ block x, (x : ℝ)⁻¹ := sum_le_sum fun p hp =>
      inv_anti₀ hx0 (by exact_mod_cast (block_mem.mp hp).1.le)
    _ = ((block x).card : ℝ) / (x : ℝ) := by simp [div_eq_mul_inv]
    _ ≤ _ := by
      apply (div_le_div_iff₀ hx0 hl).2
      push_cast at h
      linarith

lemma next_exists (K y : ℕ) (e : ℝ) (he : 0 < e) :
    ∃ x : ℕ, K ≤ x ∧ 8*y < x ∧ 8 ≤ x ∧
      (2 ^ (8*y+1).primesBelow.card : ℝ) * Real.sqrt x * Real.log x / x ≤ e ∧
      ∑ p ∈ block x, (p : ℝ)⁻¹ ≤ e := by
  let C : ℝ := 2 ^ (8*y+1).primesBelow.card
  have hC : 0 < C := by dsimp [C]; positivity
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h := ht.eventually (log_small (e/C) (by positivity))
  have h' := (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop (8 * Real.log 4 / e)
  obtain ⟨M,hM⟩ := eventually_atTop.mp (h.and h')
  let x := max M (max K (max (8*y+1) 8))
  have hx : M ≤ x := le_max_left ..
  have hx8 : 8 ≤ x := by dsimp [x]; omega
  have hx0 : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hx1 : (1:ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  refine ⟨x, by dsimp [x]; omega, by dsimp [x]; omega, hx8, ?_, ?_⟩
  · change C * Real.sqrt x * Real.log x / x ≤ e
    apply (div_le_iff₀ hx0).2
    calc
      _ ≤ C * Real.sqrt x * (e / C * Real.sqrt x) :=
        mul_le_mul_of_nonneg_left (hM x hx).1 (by positivity)
      _ = e * (Real.sqrt (x : ℝ))^2 := by field_simp <;> ring
      _ = _ := by rw [Real.sq_sqrt hx0.le]
  · apply (block_recip x (by omega)).trans
    apply (div_le_iff₀ (Real.log_pos hx1)).2
    simpa [mul_comm] using (div_le_iff₀ he).mp (hM x hx).2


lemma seq_exists (K : ℕ) :
    ∃ a : ℕ → ℕ, ∀ n, K ≤ a (n+1) ∧ 8*a n < a (n+1) ∧ 8 ≤ a (n+1) ∧
      (2 ^ (8*a n+1).primesBelow.card : ℝ) * Real.sqrt (a (n+1)) * Real.log (a (n+1)) / a (n+1) ≤ (1/2 : ℝ)^n ∧
      ∑ p ∈ block (a (n+1)), (p : ℝ)⁻¹ ≤ (1/2 : ℝ)^n := by
  let a : ℕ → ℕ := Nat.rec 0 fun n y => (next_exists K y ((1/2 : ℝ)^n) (by positivity)).choose
  exact ⟨a, fun n => (next_exists K (a n) ((1/2 : ℝ)^n) (by positivity)).choose_spec⟩

def Pset (a : ℕ → ℕ) : Set ℕ := {p | ∃ n : ℕ, p ∈ block (a (n+1))}

lemma pset_summable (a : ℕ → ℕ) (hx : ∀ n, ∑ p ∈ block (a (n+1)), (p : ℝ)⁻¹ ≤ (1/2 : ℝ)^n) :
    Summable (fun p : Pset a => ((p : ℕ) : ℝ)⁻¹) := by
  classical
  let f : (Σ n : ℕ, ↥(block (a (n+1)))) → ℝ := fun z => (z.2.val : ℝ)⁻¹
  have hf : Summable f := (summable_sigma_of_nonneg fun z => by dsimp [f]; positivity).2
    ⟨fun _ => Summable.of_finite, by
      apply Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => by dsimp [f]; positivity) _ summable_geometric_two
      intro n
      change (∑' p : ↥(block (a (n+1))), (p.val : ℝ)⁻¹) ≤ (1/2 : ℝ)^n
      rw [Finset.tsum_subtype (block (a (n+1))) (fun p : ℕ => (p : ℝ)⁻¹)]
      exact hx n⟩
  let g : Pset a → (Σ n : ℕ, ↥(block (a (n+1)))) := fun p =>
    ⟨p.property.choose, ⟨p.val, p.property.choose_spec⟩⟩
  exact hf.comp_injective (i := g) (fun p q h => Subtype.ext (congrArg (fun z => z.2.val) h))

lemma small_count (a : ℕ → ℕ) (hm : StrictMono a) (n : ℕ) :
    OMA.S_mo_407205.count (Pset a) (a (n+1)) ≤ 2 ^ (8*a n+1).primesBelow.card * (a (n+1)).sqrt := by
  apply le_trans _ (Nat.smoothNumbersUpTo_card_le (a (n+1)) (8*a n+1))
  apply Finset.card_le_card
  intro m hm'
  simp only [OMA.S_mo_407205.count, Finset.mem_filter, Finset.mem_Icc] at hm'
  refine Nat.mem_smoothNumbersUpTo.mpr ⟨hm'.1.2, Nat.mem_smoothNumbers_of_primeFactors_subset (by omega) ?_⟩
  intro p hp
  obtain ⟨j,hj⟩ := hm'.2 p hp
  have hpx := (Nat.le_of_mem_primeFactors hp).trans hm'.1.2
  have hjn : j < n := by
    by_contra! hjn
    have := hm.monotone (show n+1 ≤ j+1 by omega)
    have := (block_mem.mp hj).1
    omega
  have := hm.monotone (show j+1 ≤ n by omega)
  have := (block_mem.mp hj).2.1
  exact Finset.mem_range.mpr (by omega)

lemma norm_le (P : Set ℕ) (x k : ℕ) (H : OMA.S_mo_407205.count P x ≤ 2 ^ k.primesBelow.card * x.sqrt) :
    normalized P x ≤ (2 ^ k.primesBelow.card : ℝ) * Real.sqrt x * Real.log x / x := by
  have hs : (x.sqrt : ℝ) ≤ Real.sqrt (x : ℝ) := by
    have Hs : (x.sqrt : ℝ)^2 ≤ x := by exact_mod_cast Nat.sqrt_le' x
    nlinarith [Real.sq_sqrt (show 0 ≤ (x:ℝ) by positivity), Real.sqrt_nonneg (x:ℝ)]
  have H' : (OMA.S_mo_407205.count P x : ℝ) ≤ (2 ^ k.primesBelow.card : ℝ) * x.sqrt := by exact_mod_cast H
  unfold normalized
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg _)
  exact H'.trans (mul_le_mul_of_nonneg_left hs (by positivity))

lemma big_count (a : ℕ → ℕ) (n : ℕ) :
    (block (a (n+1))).card ≤ OMA.S_mo_407205.count (Pset a) (8*a (n+1)) := by
  classical
  apply Finset.card_le_card
  intro p hp
  have h := block_mem.mp hp
  simp only [OMA.S_mo_407205.count, mem_filter, mem_Icc]
  refine ⟨⟨h.2.2.one_le,h.2.1⟩, ?_⟩
  rw [h.2.2.primeFactors]
  simp only [mem_singleton, forall_eq]
  exact ⟨n,hp⟩

lemma norm_ge (P : Set ℕ) (x : ℕ) (hx : 8 ≤ x)
    (H : (x : ℝ) * Real.log 2 ≤ (OMA.S_mo_407205.count P (8*x) : ℝ) * Real.log (x : ℝ)) :
    Real.log 2 / 8 ≤ normalized P (8*x) := by
  have hx0 : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hl : Real.log (x : ℝ) ≤ Real.log (↑(8*x) : ℝ) := Real.log_le_log hx0 (by push_cast; linarith)
  unfold normalized
  apply (le_div_iff₀ (show (0:ℝ) < (↑(8*x) : ℝ) by push_cast; positivity)).2
  have H' := mul_le_mul_of_nonneg_left hl (show (0:ℝ) ≤ OMA.S_mo_407205.count P (8*x) by positivity)
  calc
    _ = (x : ℝ) * Real.log 2 := by push_cast; ring
    _ ≤ _ := H.trans H'

lemma ratio_lt (P : Set ℕ) (x : ℕ) (hx : 8 ≤ x) (ε : ℝ) (hε : 0 < ε)
    (H : (x : ℝ) * Real.log 2 ≤ (OMA.S_mo_407205.count P (8*x) : ℝ) * Real.log (x : ℝ))
    (hs : normalized P x < ε * Real.log 2) :
    (OMA.S_mo_407205.count P x : ℝ) / OMA.S_mo_407205.count P (8*x) < ε := by
  have hx1 : (1:ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hx0 : (0:ℝ) < x := by linarith
  have hl := Real.log_pos hx1
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : (0:ℝ) < OMA.S_mo_407205.count P (8*x) := by
    apply pos_of_mul_pos_left (lt_of_lt_of_le (mul_pos hx0 h2) H) hl.le
  apply (div_lt_iff₀ hc).2
  unfold normalized at hs
  have hs' := (div_lt_iff₀ hx0).mp hs
  apply (mul_lt_mul_iff_left₀ hl).mp
  calc
    _ < ε * Real.log 2 * x := hs'
    _ = ε * ((x : ℝ) * Real.log 2) := by ring
    _ ≤ ε * ((OMA.S_mo_407205.count P (8*x) : ℝ) * Real.log x) :=
      mul_le_mul_of_nonneg_left H hε.le
    _ = _ := by ring

end OMA.P_mo_407205

open OMA.P_mo_407205

theorem OMA.solution : type_of% @OMA.S_mo_407205.main := by
  classical
  obtain ⟨K,hK,hbound⟩ := block_bounds
  obtain ⟨a,hx⟩ := seq_exists K
  have hm : StrictMono a := strictMono_nat_of_lt_succ fun n => by have := (hx n).2.1; omega
  have han (n : ℕ) : n ≤ a n := hm.le_apply
  have hsmall (n : ℕ) : normalized (Pset a) (a (n+1)) ≤ (1/2:ℝ)^n :=
    (norm_le _ _ _ (small_count a hm n)).trans (hx n).2.2.2.1
  have hbig (n : ℕ) : (a (n+1) : ℝ) * Real.log 2 ≤ (OMA.S_mo_407205.count (Pset a) (8*a (n+1)) : ℝ) * Real.log (a (n+1) : ℝ) := by
    apply (hbound _ (hx n).1).trans
    apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg _)
    exact_mod_cast big_count a n
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine ⟨Pset a, (fun p ⟨n,hn⟩ => (block_mem.mp hn).2.2), pset_summable a (fun n => (hx n).2.2.2.2),
    ?_, ⟨Real.log 2 / 8, by positivity, ?_⟩, ?_⟩
  · intro ε hε N
    obtain ⟨n,hn⟩ := eventually_atTop.mp (ht.eventually_lt_const hε)
    exact ⟨a (max n N+1), by have := han (max n N+1); omega,
      (hsmall _).trans_lt (hn _ (le_max_left ..))⟩
  · intro N
    exact ⟨8*a (N+1), by have := han (N+1); omega, norm_ge _ _ (hx N).2.2.1 (hbig N)⟩
  · intro ε hε N
    obtain ⟨n,hn⟩ := eventually_atTop.mp (ht.eventually_lt_const (show 0 < ε * Real.log 2 by positivity))
    let j := max n N
    exact ⟨a (j+1), by have := han (j+1); dsimp [j] at *; omega,
      ratio_lt _ _ (hx j).2.2.1 ε hε (hbig j) ((hsmall j).trans_lt (hn j (le_max_left ..)))⟩
