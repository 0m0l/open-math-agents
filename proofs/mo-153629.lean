import OMAStatements.S_mo_153629
import Mathlib

-- Problem: mo-153629
-- Upstream: https://mathoverflow.net/questions/153629
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_153629
open OMA.S_mo_153629 Real Finset Filter Topology
noncomputable section

lemma integ {x y : ℝ} (hx : 2 ≤ x) (hy : x ≤ y) :
    IntervalIntegrable (fun t : ℝ => 1 / log t) MeasureTheory.volume x y := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hy]
  exact continuousOn_const.div (continuousOn_id.log fun t ht => by
    change t ≠ 0
    linarith [ht.1]) fun t ht => (log_pos (by linarith [ht.1] : 1 < t)).ne'

lemma bounds {x y : ℝ} (hx : 2 ≤ x) (hy : x ≤ y) :
    (y-x) / log y ≤ li y - li x ∧ li y - li x ≤ (y-x) / log x := by
  have e := intervalIntegral.integral_add_adjacent_intervals (integ le_rfl hx) (integ hx hy)
  unfold li
  rw [← e, add_sub_cancel_left]
  have lo := intervalIntegral.integral_mono_on hy
    (intervalIntegrable_const (c := 1 / log y)) (integ hx hy)
    (fun t ht => one_div_le_one_div_of_le (log_pos (by linarith [ht.1]))
      (log_le_log (by linarith [ht.1]) ht.2))
  have hi := intervalIntegral.integral_mono_on hy (integ hx hy)
    (intervalIntegrable_const (c := 1 / log x))
    (fun t ht => one_div_le_one_div_of_le (log_pos (by linarith))
      (log_le_log (by linarith) ht.1))
  simpa [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv] using And.intro lo hi

lemma countStep (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    ((n+1).primesLE.filter P).card = (n.primesLE.filter P).card +
      if (n+1).Prime ∧ P (n+1) then 1 else 0 := by
  split
  next h =>
    have e : (n+1).primesLE.filter P = insert (n+1) (n.primesLE.filter P) := by
      ext k
      simp only [mem_filter, Nat.mem_primesLE, mem_insert]
      by_cases hk : k = n+1
      · simp [hk, h.1, h.2]
      · simp [hk, show k ≤ n+1 ↔ k ≤ n by omega]
    rw [e, card_insert_of_notMem (by simp [Nat.mem_primesLE])]
  next h =>
    rw [add_zero]
    congr 1
    ext k
    by_cases hk : k = n+1
    · simp [hk, Nat.mem_primesLE, h]
    · simp [Nat.mem_primesLE, show k ≤ n+1 ↔ k ≤ n by omega]

lemma step (a b : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    let f := difference a b
    0 < li (n+1 : ℕ) - li n ∧
    f (n+1) = f n + (li (n+1 : ℕ) - li n) - if (n+1).Prime then 1 else 0 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have l := (bounds hn' (show (n : ℝ) ≤ (↑(n+1 : ℕ) : ℝ) by push_cast; linarith)).1
  constructor
  · apply lt_of_lt_of_le _ l
    push_cast
    exact div_pos (by linarith) (log_pos (by linarith))
  · have c := countStep (fun _ => True) n
    simp [Nat.primesLE_card_eq_primeCounting] at c
    simp only [difference, if_neg (by omega : ¬ n < 2), if_neg (by omega : ¬ n+1 < 2), c]
    split <;> push_cast <;> ring

lemma lastNZ (f : ℕ → ℝ) {n : ℕ} (h : f n ≠ 0) (hn : 0 < n) :
    lastValue f n = f n := by
  cases n with
  | zero => omega
  | succ k => simp [lastValue, h]

lemma dropStep (a b : ℝ) (n : ℕ) :
    let f := difference a b
    (drops f (n+1)).card = (drops f n).card +
      if 0 < lastValue f n ∧ f (n+1) < 0 then 1 else 0 := by
  let f := difference a b
  change (drops f (n+1)).card = (drops f n).card + _
  unfold drops
  rw [countStep, Nat.add_sub_cancel]
  congr 1
  apply if_congr _ rfl rfl
  change (n+1).Prime ∧ f (n+1) < 0 ∧ (0 < f n ∨ (n+1 = 3 ∧ f 2 = 0 ∧ 0 < f 1)) ↔
    0 < lastValue f n ∧ f (n+1) < 0
  by_cases hn : n ≤ 2
  · interval_cases n <;> norm_num [lastValue] <;> split_ifs <;> grind
  have st := step a b (n := n) (by omega)
  change 0 < _ ∧ f (n+1) = f n + _ - _ at st
  have hp : 0 < lastValue f n → 0 ≤ f n := by
    intro h
    by_contra! h'
    rw [lastNZ f h'.ne (by omega)] at h
    linarith
  constructor
  · rintro ⟨_, h, h' | h'⟩
    · exact ⟨by rwa [lastNZ f h'.ne' (by omega)], h⟩
    · omega
  rintro ⟨h, h'⟩
  have he := st.2
  have pr : (n+1).Prime := by
    by_contra hh
    rw [if_neg hh] at he
    linarith [hp h, st.1]
  refine ⟨pr, h', Or.inl ?_⟩
  rcases (hp h).eq_or_lt with hz | ht
  · obtain _ | k := n
    · omega
    have np : ¬ (k+1).Prime := by
      intro q
      have := q.eq_two_or_odd
      have := pr.eq_two_or_odd
      omega
    have sk := step a b (n := k) (by omega)
    have ek := sk.2
    rw [if_neg np] at ek
    have neg : f k < 0 := by unfold f at *; linarith [sk.1]
    rw [lastValue, if_pos hz.symm, lastNZ f neg.ne (by omega)] at h
    linarith
  · exact ht

lemma zeros (f : ℕ → ℝ) (n : ℕ) : firstValue f n = 0 ↔ lastValue f n = 0 := by
  induction n with
  | zero => simp [firstValue, lastValue]
  | succ n ih => rw [firstValue, lastValue]; split_ifs <;> grind

lemma formula (a b : ℝ) (n : ℕ) :
    let f := difference a b
    changes f n + posFlag (firstValue f n) =
      2 * (drops f n).card + posFlag (lastValue f n) := by
  let f := difference a b
  induction n with
  | zero => norm_num [changes, firstValue, lastValue, drops, Nat.primesLE, Nat.primesBelow]
  | succ n ih =>
    dsimp only at ih ⊢
    rw [changes, firstValue, lastValue, dropStep]
    have z := zeros (difference a b) n
    unfold posFlag at *
    simp only [mul_neg_iff]
    grind

def clip (x : ℝ) := max (-1) (min 1 x)

lemma clipStep (x y d : ℝ) (hd : 0 < d) (hy : y = x + d - 1 ∨ y = x + d) (hu : y ≤ x + d) :
    clip y ≤ clip x + d ∧ (0 ≤ x → y < 0 → 1 + clip y ≤ clip x + d) := by
  unfold clip
  simp only [max_def, min_def]
  grind

lemma potential (a b : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    let f := difference a b
    ((drops f n).card : ℝ) + clip (f n) ≤ li n + 1 := by
  induction n, hn using Nat.le_induction with
  | base =>
    dsimp only
    rw [show 2 = 1+1 from rfl, dropStep, dropStep]
    have z : (drops (difference a b) 0).card = 0 := by
      norm_num [drops, Nat.primesLE, Nat.primesBelow]
    have l : li (↑(1+1 : ℕ)) = 0 := by norm_num [li]
    rw [z, l]
    simp only [lastValue, lt_self_iff_false, false_and, if_false, zero_add]
    unfold clip
    split_ifs <;> push_cast <;> simp only [max_def, min_def] <;> grind
  | succ n hn ih =>
    dsimp only at ih ⊢
    rw [dropStep, Nat.cast_add]
    obtain ⟨hd, he⟩ := step a b hn
    have hc := clipStep (difference a b n) (difference a b (n+1)) _ hd
      (by split_ifs at he <;> grind) (by split_ifs at he <;> linarith)
    split
    next h =>
      have hx : 0 ≤ difference a b n := by
        by_contra! h'
        have hh := h.1
        rw [lastNZ _ h'.ne (by omega)] at hh
        linarith
      rw [Nat.cast_one]
      linarith [hc.2 hx h.2]
    next => rw [Nat.cast_zero]; linarith [hc.1]

lemma basic (a b : ℝ) (n : ℕ) :
    changes (difference a b) n ≤ 2 * (drops (difference a b) n).card + 1 := by
  have h := formula a b n
  dsimp only at h
  unfold posFlag at h
  split_ifs at h <;> omega

lemma finiteBound (a b : ℝ) (C : ℕ) (T : ℝ) (ht : 2 ≤ T) (hc : T ≤ C) :
    (changes (difference a b) C : ℝ) ≤ 2 * ((T-2) / log 2 + ((C:ℝ)-T) / log T) + 5 := by
  have hC : 2 ≤ C := by exact_mod_cast ht.trans hc
  have p := potential a b C hC
  dsimp only at p
  have l : -1 ≤ clip (difference a b C) := le_max_left _ _
  have h : (changes (difference a b) C : ℝ) ≤ 2 * (drops (difference a b) C).card + 1 := by
    exact_mod_cast basic a b C
  have z : li 2 = 0 := by simp [li]
  linarith [(bounds le_rfl ht).2, (bounds ht hc).2]

lemma asymp (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∃ t : ℝ, 2 ≤ t ∧ t ≤ x ∧
      2 * ((t-2) / log 2 + (x-t) / log t) + 5 ≤ (2+ε) * x / log x := by
  let r := 2 / (2 + ε/2)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < 1 := (div_lt_one (by positivity : 0 < 2 + ε/2)).2 (by linarith)
  have hl : 0 < log 2 := log_pos (by norm_num)
  let K := 2 / log 2 + 5
  have hk : 0 < K := by unfold K; positivity
  filter_upwards [eventually_ge_atTop (2 : ℝ), (tendsto_rpow_atTop hr).eventually
    (eventually_ge_atTop 2), (isLittleO_log_rpow_atTop (sub_pos.mpr hr')).def
      (show 0 < ε/2/K by positivity)] with x hx ht h
  have xp : 0 < x := by linarith
  have lx : 0 < log x := log_pos (by linarith)
  simp only [Real.norm_eq_abs, abs_of_pos lx, abs_of_pos (rpow_pos_of_pos xp _)] at h
  change 2 ≤ x ^ r at ht
  refine ⟨x ^ r, ht, (rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x) hr'.le).trans
    (rpow_one x).le, ?_⟩
  have small : K * x ^ r ≤ ε/2 * x / log x := by
    apply (le_div_iff₀ lx).2
    calc
      _ ≤ K * x ^ r * (ε/2/K * x ^ (1-r)) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = ε/2 * (x ^ r * x ^ (1-r)) := by field_simp
      _ = _ := by rw [← rpow_add xp, add_sub_cancel, rpow_one]
  have first : 2 * ((x ^ r - 2) / log 2) + 5 ≤ K * x ^ r := by
    unfold K
    rw [add_mul, div_mul_eq_mul_div, ← mul_div_assoc]
    have := div_le_div_of_nonneg_right (by linarith : 2 * (x ^ r - 2) ≤ 2 * x ^ r) hl.le
    linarith
  have second : 2 * ((x - x ^ r) / log (x ^ r)) ≤ (2+ε/2) * x / log x := by
    rw [log_rpow xp]
    calc
      _ ≤ 2 * (x / (r * log x)) := by
        gcongr
        linarith
      _ = _ := by unfold r; field_simp
  linarith [first.trans small, show (2+ε) * x / log x =
    ε/2 * x / log x + (2+ε/2) * x / log x by ring]

end
end OMA.Aux_mo_153629

open OMA.S_mo_153629 OMA.Aux_mo_153629 Filter

theorem OMA.solution : type_of% @OMA.S_mo_153629.main := by
  constructor
  · intro a b C
    refine ⟨formula a b C, ?_, finiteBound a b C⟩
    have h : (drops (difference a b) C).card ≤ C.primeCounting := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      exact Finset.card_filter_le _ _
    exact (basic a b C).trans (by omega)
  · intro ε he
    obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually (asymp ε he))
    refine ⟨N, ?_⟩
    intro C hc a b
    obtain ⟨t, ht, ht', h⟩ := hN C hc
    exact (finiteBound a b C t ht ht').trans h
