import OMAStatements.S_oeis_a280417
import Mathlib

-- Credit: @pankajarm

open Finset

namespace OMA.X280417
open OMA.S_oeis_a280417

theorem cx_eq (n : ℕ) : complexity n = (Set.range (block n)).ncard := by
  unfold complexity
  exact Nat.card_coe_set_eq (Set.range (block n))

theorem c0 : complexity 0 = 1 := by
  rw [cx_eq, Set.ncard_eq_one]
  refine ⟨block 0 0, ?_⟩
  ext w
  simp only [Set.mem_range, Set.mem_singleton_iff]
  constructor
  · rintro ⟨s, rfl⟩; funext i; exact i.elim0
  · rintro rfl; exact ⟨0, rfl⟩

def pats : Finset (Fin 4 → Bool) :=
  {![false, true, true, false], ![true, true, false, true], ![true, false, true, false],
   ![false, true, false, true], ![true, false, false, false], ![false, false, false, true],
   ![false, false, true, false], ![false, false, false, false], ![false, true, false, false]}

theorem pats_card : pats.card = 9 := by decide

theorem adj (m : ℕ) (hm : 3 ≤ m) (h1 : Nat.Prime m) (h2 : Nat.Prime (m + 1)) : False := by
  rcases h1.eq_two_or_odd' with h | h
  · omega
  rcases h2.eq_two_or_odd' with h' | h'
  · omega
  rcases h with ⟨a, ha⟩; rcases h' with ⟨b, hb⟩; omega

theorem adj3 (m : ℕ) (hm : 3 ≤ m) (h1 : Nat.Prime m) (h2 : Nat.Prime (m + 3)) : False := by
  rcases h1.eq_two_or_odd' with h | h
  · omega
  rcases h2.eq_two_or_odd' with h' | h'
  · omega
  rcases h with ⟨a, ha⟩; rcases h' with ⟨b, hb⟩; omega

theorem blk4 (s : ℕ) : block 4 s = ![decide (Nat.Prime (s + 1)), decide (Nat.Prime (s + 2)),
    decide (Nat.Prime (s + 3)), decide (Nat.Prime (s + 4))] := by
  funext i; fin_cases i <;> rfl

theorem c4 : complexity 4 = 9 := by
  rw [cx_eq, ← pats_card, ← Set.ncard_coe_finset]
  congr 1
  ext w
  simp only [Set.mem_range, Finset.mem_coe]
  constructor
  · rintro ⟨s, rfl⟩
    rw [blk4]
    rcases Nat.lt_or_ge s 3 with hs | hs
    · interval_cases s <;> decide
    · have e1 := adj (s + 1) (by omega)
      have e2 := adj (s + 2) (by omega)
      have e3 := adj (s + 3) (by omega)
      have e4 := adj3 (s + 1) (by omega)
      simp only [show s + 1 + 1 = s + 2 by omega, show s + 2 + 1 = s + 3 by omega,
        show s + 3 + 1 = s + 4 by omega, show s + 1 + 3 = s + 4 by omega] at e1 e2 e3 e4
      by_cases p1 : Nat.Prime (s + 1) <;> by_cases p2 : Nat.Prime (s + 2) <;>
        by_cases p3 : Nat.Prime (s + 3) <;> by_cases p4 : Nat.Prime (s + 4) <;>
        simp only [p1, p2, p3, p4, decide_true, decide_false] <;>
        first | decide | (exfalso; tauto)
  · intro hw
    simp only [pats, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by rw [blk4]; norm_num⟩
    · exact ⟨1, by rw [blk4]; norm_num⟩
    · exact ⟨2, by rw [blk4]; norm_num⟩
    · exact ⟨3, by rw [blk4]; norm_num⟩
    · exact ⟨6, by rw [blk4]; norm_num⟩
    · exact ⟨7, by rw [blk4]; norm_num⟩
    · exact ⟨8, by rw [blk4]; norm_num⟩
    · exact ⟨23, by rw [blk4]; norm_num⟩
    · exact ⟨21, by rw [blk4]; norm_num⟩

end OMA.X280417

namespace OMA.X280417
open OMA.S_oeis_a280417

theorem res_blk (k s : ℕ) : (fun i : Fin k => block (k + 1) s (Fin.castSucc i)) = block k s := rfl

theorem shift_blk (k s : ℕ) : block k (s + 1) = fun i : Fin k => block (k + 1) s i.succ := by
  funext i
  simp only [block, Fin.val_succ]
  congr 2
  omega

theorem range_image (k : ℕ) :
    (fun w : Fin (k + 1) → Bool => fun i : Fin k => w (Fin.castSucc i)) ''
      Set.range (block (k + 1)) = Set.range (block k) := by
  ext w
  simp only [Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩; exact ⟨s, rfl⟩
  · rintro ⟨s, rfl⟩; exact ⟨_, ⟨s, rfl⟩, rfl⟩

theorem not_per (N d : ℕ) (hd : 0 < d) (h : ∀ m, (Nat.Prime (N + m) ↔ Nat.Prime (N + m + d))) :
    False := by
  obtain ⟨q, hq, hqp⟩ := Nat.exists_infinite_primes (N + 2)
  have key : ∀ j, Nat.Prime (q + j * d) := by
    intro j
    induction j with
    | zero => simpa using hqp
    | succ j ih =>
      have := (h (q + j * d - N)).1 (by rwa [show N + (q + j * d - N) = q + j * d by omega])
      rwa [show N + (q + j * d - N) + d = q + (j + 1) * d by rw [add_mul]; omega] at this
  have := key q
  rw [show q + q * d = q * (1 + d) by ring] at this
  exact Nat.not_prime_mul (by omega) (by omega) this

theorem mh (k : ℕ) : (Set.range (block k)).ncard < (Set.range (block (k + 1))).ncard := by
  have hfin : (Set.range (block (k + 1))).Finite := Set.toFinite _
  have hle := Set.ncard_image_le (f := fun w : Fin (k + 1) → Bool => fun i : Fin k => w (Fin.castSucc i)) hfin
  rw [range_image] at hle
  refine lt_of_le_of_ne hle (fun heq => ?_)
  have hinj := (Set.ncard_image_iff hfin).1 (by rw [range_image]; exact heq)
  have ext1 : ∀ s t, block k s = block k t → block (k + 1) s = block (k + 1) t := by
    intro s t hst
    apply hinj ⟨s, rfl⟩ ⟨t, rfl⟩
    simp only [res_blk]; exact hst
  have extm : ∀ s t, block k s = block k t → ∀ m, block k (s + m) = block k (t + m) := by
    intro s t hst m
    induction m with
    | zero => simpa using hst
    | succ m ih =>
      rw [← add_assoc, ← add_assoc, shift_blk, shift_blk, ext1 _ _ ih]
  obtain ⟨s, t, hne, hst⟩ := Finite.exists_ne_map_eq_of_infinite (block k)
  have per : ∀ a b, a < b → block k a = block k b → False := by
    intro a b hab h
    apply not_per (a + 1 + k) (b - a) (by omega)
    intro m
    have e := congrFun (ext1 _ _ (extm a b h m)) (Fin.last k)
    simp only [block, Fin.val_last, decide_eq_decide] at e
    rw [show a + 1 + k + m + (b - a) = b + m + 1 + k by omega, show a + 1 + k + m = a + m + 1 + k by omega]
    exact e
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact per s t h hst
  · exact per t s h hst.symm

theorem lower (n : ℕ) : n + 1 ≤ complexity n := by
  induction n with
  | zero => rw [c0]
  | succ n ih => rw [cx_eq] at ih ⊢; have := mh n; omega

end OMA.X280417

namespace OMA.X280417
open OMA.S_oeis_a280417

theorem small_tot (δ : ℝ) (hδ : 0 < δ) : ∃ M : ℕ, 0 < M ∧ (Nat.totient M : ℝ) ≤ δ * M := by
  have hns := Nat.Primes.not_summable_one_div
  obtain ⟨u, hu⟩ : ∃ u : Finset Nat.Primes, Real.log (1 / δ) < ∑ p ∈ u, (1 / (p : ℕ) : ℝ) := by
    by_contra hc
    push Not at hc
    exact hns (summable_of_sum_le (fun p => by positivity) hc)
  let s : Finset ℕ := u.map ⟨Subtype.val, Subtype.val_injective⟩
  have hs : ∀ p ∈ s, p.Prime := by
    intro p hp
    change p ∈ u.map ⟨Subtype.val, Subtype.val_injective⟩ at hp
    obtain ⟨q, -, hq⟩ := Finset.mem_map.1 hp
    rw [← hq]; exact q.2
  have hsum : ∑ p ∈ u, (1 / (p : ℕ) : ℝ) = ∑ p ∈ s, (1 / p : ℝ) := by
    show _ = ∑ p ∈ u.map ⟨Subtype.val, Subtype.val_injective⟩, (1 / p : ℝ)
    exact (Finset.sum_map u ⟨Subtype.val, Subtype.val_injective⟩ (fun p : ℕ => (1 / p : ℝ))).symm
  refine ⟨∏ p ∈ s, p, Finset.prod_pos (fun p hp => (hs p hp).pos), ?_⟩
  have htq := Nat.totient_eq_mul_prod_factors (∏ p ∈ s, p)
  rw [Nat.primeFactors_prod hs] at htq
  have htr : (Nat.totient (∏ p ∈ s, p) : ℝ) = ((∏ p ∈ s, p : ℕ) : ℝ) * ∏ p ∈ s, (1 - (p : ℝ)⁻¹) := by
    have := congrArg (fun x : ℚ => (x : ℝ)) htq
    push_cast at this ⊢
    exact this
  rw [htr, mul_comm δ]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h1 : ∏ p ∈ s, (1 - (p : ℝ)⁻¹) ≤ ∏ p ∈ s, Real.exp (-(1 / (p : ℝ))) := by
    apply Finset.prod_le_prod
    · intro p hp
      have : (1 : ℝ) ≤ p := by exact_mod_cast (hs p hp).one_lt.le
      have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
      linarith
    · intro p hp
      have := Real.add_one_le_exp (-(1 / (p : ℝ)))
      rw [one_div] at this ⊢; linarith
  rw [← Real.exp_sum, Finset.sum_neg_distrib, ← hsum] at h1
  have h2 : Real.exp (-∑ p ∈ u, (1 / (p : ℕ) : ℝ)) < δ := by
    have : Real.exp (-Real.log (1 / δ)) = δ := by
      rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp
    rw [← this]; exact Real.exp_lt_exp.2 (by linarith)
  linarith

theorem ub (M : ℕ) (hM : 0 < M) (n : ℕ) :
    complexity n ≤ M + M * 2 ^ (Nat.totient M * (n / M + 1)) := by
  classical
  let A : ℕ → Finset (Fin n) := fun r => Finset.univ.filter (fun i => M.Coprime (r + 1 + i))
  have hA : ∀ r, (A r).card ≤ Nat.totient M * (n / M + 1) := by
    intro r
    refine le_trans ?_ (Nat.Ico_filter_coprime_le (r + 1) n hM.ne')
    apply Finset.card_le_card_of_injOn (fun i => r + 1 + i.val)
    · intro i hi
      simp only [A, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hi
      simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_setOf_eq]
      exact ⟨⟨by omega, by omega⟩, hi⟩
    · intro i _ j _ h; exact Fin.ext (by simpa using h)
  let T : Finset (Fin n → Bool) := (Finset.range M).image (block n) ∪
    (Finset.range M).biUnion (fun r => (A r).powerset.image (fun B i => decide (i ∈ B)))
  have hsub : Set.range (block n) ⊆ ↑T := by
    rintro _ ⟨s, rfl⟩
    simp only [T, Finset.coe_union, Finset.coe_image, Finset.coe_biUnion, Set.mem_union]
    rcases Nat.lt_or_ge s M with hs | hs
    · left; exact ⟨s, by simpa using hs, rfl⟩
    · right
      simp only [Finset.coe_range, Set.mem_iUnion, Set.mem_Iio, Finset.coe_image,
        Finset.coe_powerset, Set.mem_image, Set.mem_preimage, Set.mem_powerset_iff]
      refine ⟨s % M, Nat.mod_lt _ hM, Finset.univ.filter (fun i => block n s i = true), ?_, ?_⟩
      · intro i hi
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, block,
          decide_eq_true_eq] at hi
        simp only [A, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
        have hc : M.Coprime (s + 1 + i) := by
          apply Nat.Coprime.symm
          rw [hi.coprime_iff_not_dvd]
          intro hd
          have := Nat.le_of_dvd hM hd
          omega
        have hsm := Nat.mod_add_div s M
        rw [← hsm, show s % M + M * (s / M) + 1 + i = s % M + 1 + i + (s / M) * M by ring,
          Nat.coprime_add_mul_right_right] at hc
        exact hc
      · funext i
        simp
  have hcard : complexity n ≤ T.card := by
    rw [cx_eq, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  refine le_trans hcard (le_trans (Finset.card_union_le _ _) (add_le_add ?_ ?_))
  · exact le_trans Finset.card_image_le (by simp)
  · refine le_trans Finset.card_biUnion_le ?_
    have : ∀ r ∈ Finset.range M, ((A r).powerset.image (fun B i => decide (i ∈ B))).card ≤
        2 ^ (Nat.totient M * (n / M + 1)) := by
      intro r _
      refine le_trans Finset.card_image_le ?_
      rw [Finset.card_powerset]
      exact Nat.pow_le_pow_right (by norm_num) (hA r)
    refine le_trans (Finset.sum_le_sum this) ?_
    simp

end OMA.X280417

namespace OMA.X280417
open OMA.S_oeis_a280417

theorem ent : Filter.Tendsto (fun n : ℕ => Real.log (complexity n : ℝ) / (n : ℝ))
    Filter.atTop (nhds 0) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards with n
    have h1 : (1 : ℝ) ≤ complexity n := by
      have := lower n
      exact_mod_cast (le_trans (by omega) this)
    have : 0 ≤ Real.log (complexity n : ℝ) / (n : ℝ) :=
      div_nonneg (Real.log_nonneg h1) (Nat.cast_nonneg n)
    linarith
  · intro a ha
    obtain ⟨M, hM, hφ⟩ := small_tot (a / 4) (by positivity)
    obtain ⟨c, hc⟩ : ∃ c, c = Nat.totient M := ⟨_, rfl⟩
    rw [← hc] at hφ
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM
    have hK := tendsto_const_div_atTop_nhds_zero_nat (Real.log (2 * M) + c * Real.log 2)
    filter_upwards [hK.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < a / 2)),
      Filter.eventually_gt_atTop 0] with n hn hn0
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
    have hub := ub M hM n
    rw [← hc] at hub
    have h1 : (1 : ℝ) ≤ complexity n := by
      have := lower n
      exact_mod_cast (le_trans (by omega) this)
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (c * (n / M + 1)) := one_le_pow₀ (by norm_num)
    have hb : (complexity n : ℝ) ≤ (2 * M) * (2 : ℝ) ^ (c * (n / M + 1)) := by
      have : (complexity n : ℝ) ≤ (M : ℝ) + M * (2 : ℝ) ^ (c * (n / M + 1)) := by
        exact_mod_cast hub
      nlinarith
    have hlog : Real.log (complexity n : ℝ) ≤
        Real.log (2 * M) + ((c * (n / M + 1) : ℕ) : ℝ) * Real.log 2 := by
      calc Real.log (complexity n : ℝ) ≤ Real.log ((2 * M) * (2 : ℝ) ^ (c * (n / M + 1))) :=
            Real.log_le_log (by linarith) hb
        _ = _ := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hdiv : ((n / M : ℕ) : ℝ) ≤ (n : ℝ) / M := Nat.cast_div_le
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9; linarith
    have hl2' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hcn : (c : ℝ) * ((n / M : ℕ) : ℝ) ≤ a / 4 * n := by
      calc (c : ℝ) * ((n / M : ℕ) : ℝ) ≤ c * ((n : ℝ) / M) :=
            mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg c)
        _ = (c : ℝ) / M * n := by ring
        _ ≤ a / 4 * n := by
          apply mul_le_mul_of_nonneg_right _ hnr.le
          rw [div_le_iff₀ hMr]; linarith
    have hcast : ((c * (n / M + 1) : ℕ) : ℝ) = (c : ℝ) * ((n / M : ℕ) : ℝ) + c := by
      push_cast; ring
    rw [hcast] at hlog
    have hcn0 : 0 ≤ (c : ℝ) * ((n / M : ℕ) : ℝ) := by positivity
    have key : Real.log (complexity n : ℝ) ≤ (Real.log (2 * M) + c * Real.log 2) + a / 4 * n := by
      nlinarith
    rw [div_lt_iff₀ hnr]
    have : (Real.log (2 * M) + c * Real.log 2) / n * n = Real.log (2 * M) + c * Real.log 2 := by
      field_simp
    nlinarith

end OMA.X280417

theorem OMA.solution : type_of% @OMA.S_oeis_a280417.main :=
  ⟨OMA.X280417.c0, OMA.X280417.c4, OMA.X280417.lower, OMA.X280417.ent⟩
