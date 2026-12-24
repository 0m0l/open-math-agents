import OMAStatements.S_mo_128755_bounds
import Mathlib

-- ID: mo-128755-bounds
-- UTC: 2026-12-23T03:03:43Z
-- SHA: a6c9b7b944eab10e77e3f4a6114d8cbe6a002922
-- Model: GPT-6

open OMA.S_mo_128755_bounds Finset
open Real Filter Asymptotics
open scoped Topology

set_option maxHeartbeats 6000000 in
theorem OMA.solution : type_of% @OMA.S_mo_128755_bounds.main := by
  have part1 (n k r : ℕ) (hk : 1 ≤ k) :
      max 0 (1 - (k : ℝ) * p n r) ≤ tailProb n k r ∧
      tailProb n k r ≤ (1 - p n r) / (1 + ((k : ℝ) - 1) * p n r) := by
    classical
    let Ω := (Fin n → Bool) × (Fin (n + k - 1) → Bool)
    let N := (2 : ℝ) ^ (n + (n + k - 1))
    have Npos : 0 < N := by unfold N; positivity
    let E (i : Fin k) (x : Ω) : Finset (Fin n) :=
      univ.filter fun t => x.1 t ≠ window n k x.2 i t
    let B (s : Finset (Fin n)) : ℝ := if s.card ≤ r then 1 else 0
    let X (i : Fin k) (x : Ω) := B (E i x)
    have ball : ∑ s, B s = p n r * 2 ^ n := by
      unfold p
      rw [div_mul_cancel₀ _ (by positivity)]
      calc
        _ = ∑ s : Finset (Fin n), ∑ j ∈ range (r+1), if s.card = j then (1:ℝ) else 0 := by
          simp [B]
        _ = _ := by
          rw [sum_comm]
          refine sum_congr rfl fun j _ => ?_
          rw [sum_boole]
          have e : {s ∈ (univ : Finset (Finset (Fin n))) | s.card = j} = powersetCard j univ := by
            ext s
            simp
          rw [e, card_powersetCard, card_univ, Fintype.card_fin]
    have cancel (a b c d : Bool) (h : (a ≠ b) ↔ (c ≠ d)) (e : b = d) : a = c := by
      subst d
      cases a <;> cases b <;> cases c <;> simp_all only [ne_eq, not_true_eq_false,
        Bool.false_eq_true, Bool.true_eq_false, not_false_eq_true, iff_false, iff_true,
        not_true_eq_false]
    have one (i : Fin k) : ∑ x, X i x = N * p n r := by
      let f (x : Ω) := (E i x, x.2)
      have bij : Function.Bijective f := by
        rw [Fintype.bijective_iff_injective_and_card]
        refine ⟨?_, by simp [Ω]⟩
        intro x y h
        have h₂ : x.2 = y.2 := (congrArg Prod.snd h : (f x).2 = (f y).2)
        refine Prod.ext (funext fun t => ?_) h₂
        have hh := Finset.ext_iff.mp (show E i x = E i y from congrArg Prod.fst h) t
        simp only [E, mem_filter, mem_univ, true_and] at hh
        exact cancel _ _ _ _ hh (by rw [h₂])
      rw [Fintype.sum_equiv (Equiv.ofBijective f bij) (X i) (fun z => B z.1) (fun _ => rfl),
        Fintype.sum_prod_type]
      simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, ball]
      simp [N, pow_add]
      ring
    have two (i j : Fin k) (hij : i < j) : ∑ x, X i x * X j x = N * p n r ^ 2 := by
      let u (t : Fin (k-1)) : Fin (n+k-1) :=
        ⟨if t.val < j.val then t.val else t.val+n, by split <;> omega⟩
      let f (x : Ω) := (E i x, E j x, fun t => x.2 (u t))
      have bij : Function.Bijective f := by
        rw [Fintype.bijective_iff_injective_and_card]
        constructor
        · intro x y h
          have h₁ : E i x = E i y := congrArg Prod.fst h
          have h₂ : E j x = E j y := congrArg (fun z => z.2.1) h
          have h₃ (t) : x.2 (u t) = y.2 (u t) := congrArg (fun z => z.2.2 t) h
          have first (t : Fin n) (ht : window n k x.2 i t = window n k y.2 i t) :
              x.1 t = y.1 t := by
            have hh := Finset.ext_iff.mp h₁ t
            simp only [E, mem_filter, mem_univ, true_and] at hh
            exact cancel _ _ _ _ hh ht
          have second (l : Fin (n+k-1)) : x.2 l = y.2 l := by
            induction l using WellFounded.induction (measure Fin.val).wf with
            | h l ih =>
              by_cases hl : l.val < j.val
              · have e : l = u ⟨l.val, by omega⟩ := Fin.ext (by simp [u, hl])
                rw [e]; apply h₃
              by_cases hu : l.val < j.val+n
              · let t : Fin n := ⟨l.val-j.val, by omega⟩
                have ha := first t (ih ⟨i.val+t.val, by omega⟩ (by
                  change i.val+t.val < l.val
                  dsimp [t]; omega))
                have hh := Finset.ext_iff.mp h₂ t
                simp only [E, mem_filter, mem_univ, true_and] at hh
                have e : l = (⟨j.val+t.val, by omega⟩ : Fin (n+k-1)) :=
                  Fin.ext (by dsimp [t]; omega)
                rw [e]
                exact cancel _ _ _ _ (ne_comm.trans (hh.trans ne_comm)) ha
              · have e : l = u ⟨l.val-n, by omega⟩ := Fin.ext (by
                  dsimp [u]; split <;> omega)
                rw [e]; apply h₃
          exact Prod.ext (funext fun t => first t (second _)) (funext second)
        · simp only [Ω, Fintype.card_prod, Fintype.card_fun, Fintype.card_finset,
            Fintype.card_bool, Fintype.card_fin, ← pow_add]
          congr 1; omega
      rw [Fintype.sum_equiv (Equiv.ofBijective f bij) (fun x => X i x * X j x) (fun z => B z.1 * B z.2.1)
        (fun _ => rfl), Fintype.sum_prod_type]
      simp only [Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul, ← mul_sum,
        ← sum_mul, ball, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow,
        Nat.cast_ofNat]
      unfold N
      rw [show n+(n+k-1) = n+n+(k-1) by omega, pow_add, pow_add]
      ring
    let S (x : Ω) := ∑ i, X i x
    let D := 1 + ((k : ℝ) - 1) * p n r
    have hp : 0 ≤ p n r := by unfold p; positivity
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hd : 0 < D := by unfold D; have := sub_nonneg.mpr hk'; positivity
    have m1 : ∑ x, S x = k * (N * p n r) := by
      unfold S
      rw [sum_comm]
      simp [one]
    have m2 : ∑ x, S x ^ 2 = k * (N * p n r) * D := by
      have pair (i j : Fin k) : ∑ x, X i x * X j x =
          N * p n r ^ 2 + (if i = j then N * p n r - N * p n r ^ 2 else 0) := by
        split
        · subst j
          rw [add_comm (N * p n r ^ 2), sub_add_cancel, ← one i]
          apply sum_congr rfl
          intro x _
          unfold X B
          split <;> simp
        · rename_i h
          rw [add_zero]
          rcases lt_or_gt_of_ne h with h | h
          · exact two i j h
          · simp_rw [mul_comm (X i _)]
            exact two j i h
      unfold S
      simp only [sq, sum_mul, mul_sum]
      rw [sum_comm]
      conv_lhs =>
        arg 2
        ext i
        rw [sum_comm]
      simp only [pair, sum_add_distrib, sum_ite_eq', mem_univ, if_true, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      unfold D
      ring
    let T (x : Ω) : ℝ := if r < minDist n k x.1 x.2 then 1 else 0
    have ht : tailProb n k r = (∑ x, T x) / N := by
      unfold T
      rw [sum_boole]
      rfl
    have hcard : (Fintype.card Ω : ℝ) = N := by
      simp [Ω, N, pow_add]
    have : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
    have point (x : Ω) : 1 - S x ≤ T x ∧ T x * D ^ 2 ≤ (S x - D) ^ 2 := by
      have eq (i : Fin k) : X i x = if hammingDist x.1 (window n k x.2 i) ≤ r then 1 else 0 := rfl
      unfold T
      split
      · rename_i h
        have z : S x = 0 := by
          apply sum_eq_zero
          intro i _
          rw [eq, if_neg]
          exact not_le.mpr (lt_of_lt_of_le h (ciInf_le (OrderBot.bddBelow _) i))
        simp [z]
      · rename_i h
        refine ⟨?_, by simpa using sq_nonneg (S x - D)⟩
        have ex : ∃ i : Fin k, hammingDist x.1 (window n k x.2 i) ≤ r := by
          by_contra! hh
          exact h (show r+1 ≤ minDist n k x.1 x.2 from le_ciInf hh)
        obtain ⟨i,hi⟩ := ex
        apply sub_nonpos.mpr
        calc
          (1:ℝ) = X i x := by rw [eq, if_pos hi]
          _ ≤ S x := single_le_sum (f := fun j => X j x)
            (fun j _ => by rw [eq]; split <;> norm_num) (mem_univ i)
    rw [ht]
    constructor
    · refine max_le (by unfold T; positivity) ((le_div_iff₀ Npos).mpr ?_)
      have q := sum_le_sum (s := univ) (fun x _ => (point x).1)
      rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hcard, m1] at q
      linarith
    · have q := sum_le_sum (s := univ) (fun x _ => (point x).2)
      simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
        sum_const, card_univ, nsmul_eq_mul, hcard, m1, m2] at q
      apply (div_le_div_iff₀ Npos hd).mpr
      apply le_of_mul_le_mul_right _ hd
      unfold D at *
      linarith
  
  have part2 (n k : ℕ) (hk : 1 ≤ k) :
      expectedMinDist n k = ∑ r ∈ range n, tailProb n k r := by
    classical
    unfold expectedMinDist tailProb
    rw [← sum_div]
    congr 1
    simp_rw [← sum_boole]
    rw [sum_comm (s := range n)]
    refine sum_congr rfl fun x _ => ?_
    have h : minDist n k x.1 x.2 ≤ n := by
      let i : Fin k := ⟨0,hk⟩
      apply le_trans (ciInf_le (OrderBot.bddBelow _) i)
      unfold hammingDist
      exact (card_filter_le _ _).trans (by simp)
    rw [sum_boole, show (range n).filter (fun r => r < minDist n k x.1 x.2) =
        range (minDist n k x.1 x.2) by
          ext r
          simp only [mem_filter, mem_range]
          omega, card_range]
  
  
  have part3 (n k : ℕ) (hk : 1 ≤ k) :
      ∑ r ∈ range n, max 0 (1 - (k : ℝ) * p n r) ≤ expectedMinDist n k ∧
      expectedMinDist n k ≤
        ∑ r ∈ range n, (1 - p n r) / (1 + ((k : ℝ) - 1) * p n r) := by
    classical
    rw [part2 n k hk]
    exact ⟨sum_le_sum fun r _ => (part1 n k r hk).1,
      sum_le_sum fun r _ => (part1 n k r hk).2⟩
  
  -- Localization by one binomial mass at the candidate threshold m.
  have part4 (n k m l : ℕ) (hk : 1 ≤ k) (hm : m < l) (hl : l ≤ n)
      (q : ℝ) (hq : 0 ≤ q) (hq' : q < 1) (hr : (l : ℝ) ≤ q * (n - (l : ℝ)))
      (A C : ℝ) (ha : 0 < A) (hc : 0 ≤ C) (hC : (n : ℝ) ≤ C * (l - m : ℕ))
      (hA : A ≤ (k : ℝ) * n.choose m / 2 ^ n) :
      (m : ℝ) - (k * (n.choose m : ℝ) / 2 ^ n) / (1-q)^2 ≤ expectedMinDist n k ∧
      expectedMinDist n k ≤ m + (1+C) * ((1/A) / (1-q)) := by
    classical
    let P (r : ℕ) := (k : ℝ) * p n r
    let T := tailProb n k
    let U (r : ℕ) := 1 / P r
    have pn (r : ℕ) : 0 ≤ p n r := by unfold p; positivity
    have nn (r : ℕ) : 0 ≤ P r := mul_nonneg (by positivity) (pn r)
    have mono : Monotone P := by
      intro i j h
      unfold P p
      gcongr
    have step (r : ℕ) (h : r < l) : P r ≤ q * P (r+1) := by
      unfold P p
      rw [mul_left_comm q]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [sum_range_succ' (fun j => (n.choose j : ℝ)) (r+1), mul_add, mul_sum]
      refine le_add_of_le_of_nonneg (sum_le_sum ?_) (by positivity)
      intro j hj
      rw [mem_range] at hj
      have e : (n.choose (j+1) : ℝ) * (j+1) = n.choose j * ((n:ℝ)-j) := by
        have he := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n j)
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at he
        exact he
      have hj' : (j:ℝ)+1 ≤ l := by exact_mod_cast (show j+1 ≤ l by omega)
      have hln : (l:ℝ) ≤ n := by exact_mod_cast hl
      have hjq : (j:ℝ)+1 ≤ q * ((n:ℝ)-j) := by nlinarith
      apply le_of_mul_le_mul_right _ (show (0:ℝ) < (n:ℝ)-j by linarith)
      rw [← e, mul_assoc]
      nlinarith [mul_le_mul_of_nonneg_left hjq (Nat.cast_nonneg (α := ℝ) (n.choose (j+1)))]
    have mass : (1-q) * P m ≤ k * (n.choose m : ℝ) / 2 ^ n := by
      cases m with
      | zero =>
        have e : P 0 = k * (n.choose 0 : ℝ) / 2 ^ n := by simp [P,p,div_eq_mul_inv]
        linarith [mul_nonneg hq (nn 0)]
      | succ i =>
        have e : P (i+1) = P i + k * (n.choose (i+1) : ℝ) / 2 ^ n := by
          unfold P p
          rw [sum_range_succ, add_div, mul_add, mul_div_assoc]
        linarith [step i (by omega)]
    have pos : A ≤ P m := by
      apply hA.trans
      unfold P p
      rw [mul_div_assoc]
      gcongr
      exact single_le_sum (f := fun j => (n.choose j : ℝ)) (fun _ _ => by positivity)
        (mem_range.mpr (Nat.lt_succ_self m))
    have pp (r) (h : m ≤ r) : 0 < P r := ha.trans_le (pos.trans (mono h))
    have ut (r) (h : m ≤ r) : T r ≤ U r := by
      refine (part1 n k r hk).2.trans ?_
      have hkr : (1:ℝ) ≤ k := by exact_mod_cast hk
      have d : 0 < 1 + ((k:ℝ)-1) * p n r := by
        have := pn r
        have := sub_nonneg.mpr hkr
        positivity
      apply (div_le_div_iff₀ d (pp r h)).mpr
      unfold P
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg (p n r))]
    have t1 (r) : T r ≤ 1 := by
      refine (part1 n k r hk).2.trans ?_
      have hkr : (1:ℝ) ≤ k := by exact_mod_cast hk
      have := pn r
      have := sub_nonneg.mpr hkr
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [nn r]
    have hs : 0 < 1-q := by linarith
    rw [part2 n k hk]
    change _ ≤ ∑ r ∈ range n, T r ∧ (∑ r ∈ range n, T r) ≤ _
    constructor
    · have aux (b : ℕ) (hb : b ≤ m) :
          (1-q) * (∑ r ∈ range b, P r) ≤ q * P b := by
        induction b with
        | zero => simpa using mul_nonneg hq (nn 0)
        | succ b ih =>
          rw [sum_range_succ]
          have e := step b (by omega)
          linarith [ih (by omega)]
      have low : (∑ r ∈ range m, P r) ≤ (k * (n.choose m : ℝ) / 2 ^ n) / (1-q)^2 := by
        apply (le_div_iff₀ (sq_pos_of_pos hs)).mpr
        have e : (1-q) * (∑ r ∈ range m, P r) ≤ P m := by nlinarith [aux m le_rfl, nn m]
        apply le_trans _ mass
        linarith [mul_le_mul_of_nonneg_left e hs.le]
      calc
        _ ≤ (m : ℝ) - ∑ r ∈ range m, P r := by gcongr
        _ = ∑ r ∈ range m, (1 - P r) := by simp [sum_sub_distrib]
        _ ≤ ∑ r ∈ range m, T r := sum_le_sum fun r _ =>
          le_trans (le_max_right _ _) (part1 n k r hk).1
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
          (fun r _ _ => le_trans (le_max_left _ _) (part1 n k r hk).1)
    · have dec (i j : ℕ) (hi : m ≤ i) (hij : i ≤ j) : U j ≤ U i :=
        one_div_le_one_div_of_le (pp i hi) (mono hij)
      have aux (b : ℕ) (hb : m+b ≤ l) :
          (1-q) * (∑ r ∈ range b, U (m+r)) + U (m+b) ≤ U m := by
        induction b with
        | zero => simp
        | succ b ih =>
          rw [sum_range_succ, ← Nat.add_assoc]
          have e : U (m+b+1) ≤ q * U (m+b) := by
            unfold U
            rw [← mul_div_assoc]
            apply (div_le_div_iff₀ (pp _ (by omega)) (pp _ (by omega))).mpr
            simpa using step (m+b) (by omega)
          linarith [ih (by omega)]
      let V := ∑ r ∈ range (l-m), U (m+r)
      have v : V ≤ (1/A)/(1-q) := by
        apply (le_div_iff₀ hs).mpr
        apply le_trans _ (one_div_le_one_div_of_le ha pos)
        have e : 0 ≤ U (m+(l-m)) := one_div_nonneg.mpr (nn _)
        unfold V
        linarith [aux (l-m) (by omega)]
      have w : ((l-m : ℕ) : ℝ) * U l ≤ V := by
        rw [← nsmul_eq_mul, ← card_range (l-m), ← sum_const]
        exact sum_le_sum fun r hr => dec _ _ (by omega) (by rw [mem_range] at hr; omega)
      have z : (∑ r ∈ range (n-l), T (l+r)) ≤ C * V := by
        calc
          _ ≤ ∑ _r ∈ range (n-l), U l := sum_le_sum fun r _ =>
            (ut _ (by omega)).trans (dec _ _ (by omega) (by omega))
          _ = ((n-l : ℕ) : ℝ) * U l := by simp
          _ ≤ C * ↑(l-m : ℕ) * U l := mul_le_mul_of_nonneg_right
            (le_trans (Nat.cast_le.mpr (Nat.sub_le n l)) hC) (one_div_nonneg.mpr (nn _))
          _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left w hc
      have y : (∑ r ∈ range m, T r) ≤ (m : ℝ) := by
        simpa using sum_le_sum (s := range m) (fun r _ => t1 r)
      have x : (∑ r ∈ range (l-m), T (m+r)) ≤ V := sum_le_sum fun r _ => ut _ (by omega)
      conv_lhs =>
        arg 1
        rw [show n = l + (n-l) by omega]
      rw [sum_range_add]
      have splitL : ∑ r ∈ range l, T r = (∑ r ∈ range m, T r) +
          ∑ r ∈ range (l-m), T (m+r) := by
        rw [← sum_range_add, Nat.add_sub_of_le hm.le]
      rw [splitL]
      linarith [mul_le_mul_of_nonneg_left v hc]
  
  
  
  -- A uniform Stirling estimate centered at a real mean n*d.
  have part5 (d B : ℝ) (hd : 0 < d) :
      ∃ R : ℝ, ∀ n m : ℕ, 0 < (n : ℝ) → d/2 ≤ (m : ℝ)/n → (m : ℝ)/n ≤ 2*d →
        ((m : ℝ) - n*d)^2 ≤ B * n →
        |log m.factorial - (m * (log n + log d) - n*d + log n / 2)| ≤ R := by
    obtain ⟨a, ha, hab⟩ := Stirling.stirlingSeq'_bounded_by_pos_constant
    refine ⟨|log a| + |log (Stirling.stirlingSeq 1)| + |log d| + |log (4*d)| + |B/d|, ?_⟩
    intro n m hn hm hu he
    rw [le_div_iff₀ hn] at hm
    rw [div_le_iff₀ hn] at hu
    have hm' : 0 < (m:ℝ) := lt_of_lt_of_le (by positivity) hm
    have hs : log a ≤ log (Stirling.stirlingSeq m) ∧
        log (Stirling.stirlingSeq m) ≤ log (Stirling.stirlingSeq 1) := by
      cases m with
      | zero => simp at hm'
      | succ i =>
        exact ⟨log_le_log ha (hab i), log_le_log (ha.trans_le (hab i))
          (Stirling.stirlingSeq'_antitone (Nat.zero_le i))⟩
    have s := Stirling.log_stirlingSeq_formula m
    rw [log_div hm'.ne' (exp_pos _).ne', log_exp] at s
    have lo := log_le_log (show 0 < (n:ℝ)*d by positivity)
      (show (n:ℝ)*d ≤ 2*m by linarith)
    have hi := log_le_log (show 0 < 2*(m:ℝ) by positivity)
      (show 2*(m:ℝ) ≤ n*(4*d) by linarith)
    rw [log_mul hn.ne' hd.ne'] at lo
    rw [log_mul hn.ne' (by positivity)] at hi
    have l := log_le_sub_one_of_pos (show 0 < (n:ℝ)*d/m by positivity)
    have u := log_le_sub_one_of_pos (show 0 < (m:ℝ)/(n*d) by positivity)
    rw [log_div (by positivity) hm'.ne', log_mul hn.ne' hd.ne'] at l
    rw [log_div hm'.ne' (by positivity), log_mul hn.ne' hd.ne'] at u
    have l' := mul_le_mul_of_nonneg_left l hm'.le
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ hm'.ne'] at l'
    have u' : (m:ℝ)*(log m - (log n + log d)) - m + n*d ≤ B/d := by
      apply le_trans (b := (m:ℝ)*(m/(n*d)-1) - m + n*d)
      · gcongr
      · field_simp
        nlinarith
    rw [abs_le]
    constructor
    · linarith [hs.1, neg_le_abs (log a), neg_le_abs (log d), abs_nonneg (log d),
        abs_nonneg (log (Stirling.stirlingSeq 1)), abs_nonneg (log (4*d)), abs_nonneg (B/d)]
    · linarith [hs.2, le_abs_self (log (Stirling.stirlingSeq 1)), le_abs_self (log (4*d)),
        le_abs_self (B/d), abs_nonneg (log a), abs_nonneg (log d), abs_nonneg (log (4*d))]
  
  have part6 (α D : ℝ) : 0 < α → α < 1 → 0 < D → D < 1 / 2 → H₂ D = 1 - α →
        ∀ k : ℕ → ℕ, (∀ n, 1 ≤ k n) →
          (fun n : ℕ => Real.logb 2 (k n) - α * n) =O[atTop] (fun _ => (1 : ℝ)) →
          (fun n : ℕ => expectedMinDist n (k n) - (n * D + Real.logb 2 n / (2 * deriv H₂ D)))
            =O[atTop] (fun _ => (1 : ℝ)) := by
    intro ha hb hd hh he k hk hg
    have h2 := log_pos (show (1:ℝ) < 2 by norm_num)
    have ho : 0 < 1-D := by linarith
    let L := log (1-D) - log D
    have hL : 0 < L := sub_pos.mpr (log_lt_log hd (by linarith))
    have der : deriv H₂ D = L / log 2 := by
      unfold H₂
      exact ((hasDerivAt_binEntropy hd.ne' (by linarith : D ≠ 1)).div_const (log 2)).deriv
    unfold H₂ binEntropy at he
    rw [log_inv, log_inv, div_eq_iff h2.ne'] at he
    obtain ⟨G, hg⟩ := isBigO_iff.mp hg
    let b := 1 + 1/L
    obtain ⟨R, hR⟩ := part5 1 0 one_pos
    obtain ⟨S, hS⟩ := part5 D (b^2) hd
    obtain ⟨W, hW⟩ := part5 (1-D) (b^2) ho
    let M := R + S + W + G * log 2 + L
    let δ := (1/2-D)/4
    have hδ : 0 < δ := by unfold δ; linarith
    let t := D+3*δ
    have ht : t < 1/2 := by unfold t δ; linarith
    let q := t/(1-t)
    have hq : 0 ≤ q := by unfold q; exact div_nonneg (by unfold t; positivity) (by linarith)
    have hq' : q < 1 := (div_lt_one (by linarith : 0 < 1-t)).mpr (by linarith)
    let A := exp (-M)
    let C := 1/δ
    let Z := exp M / (1-q)^2
    let Y := (1+C) * ((1/A) / (1-q))
    have hz : 0 ≤ Z := by unfold Z; positivity
    have hy : 0 ≤ Y := by
      have := sub_pos.mpr hq'
      unfold Y C A
      positivity
    apply isBigO_iff.mpr
    refine ⟨1 + Z + Y, ?_⟩
    have ev := tendsto_natCast_atTop_atTop (R := ℝ)
    have small (d : ℝ) (h : 0 < d) := ev.eventually
      ((isLittleO_log_rpow_atTop (show (0:ℝ) < 1 by norm_num)).bound
        (show 0 < d * L by positivity))
    filter_upwards [hg, small D hd, small δ hδ, ev.eventually (eventually_ge_atTop (2/D)),
      ev.eventually (eventually_ge_atTop (1/δ)), ev.eventually (eventually_ge_atTop 1)]
      with n g s u nd ne hn
    change (1:ℝ) ≤ n at hn
    have hn' : 0 < (n:ℝ) := by linarith
    rw [div_le_iff₀ hd] at nd
    rw [div_le_iff₀ hδ] at ne
    have ln := log_natCast_nonneg n
    simp only [Real.norm_eq_abs, rpow_one, abs_of_nonneg ln, abs_of_pos hn'] at s u
    let x := n*D + log n / (2*L)
    let m := ⌊x⌋₊
    let l := ⌊n*t⌋₊
    have mx : (m:ℝ) ≤ x := Nat.floor_le (by unfold x; positivity)
    have xm : x < m+1 := Nat.lt_floor_add_one _
    have lt : (l:ℝ) ≤ n*t := Nat.floor_le (by unfold t; positivity)
    have tl : n*t < l+1 := Nat.lt_floor_add_one _
    have xl : n*D ≤ x := le_add_of_nonneg_right (by positivity)
    have xd : x ≤ n*D + n*D/2 := by
      apply add_le_add_right
      apply (div_le_iff₀ (by positivity)).mpr
      linarith
    have xu : x ≤ n*D + n*δ/2 := by
      apply add_le_add_right
      apply (div_le_iff₀ (by positivity)).mpr
      linarith
    have sep : (n:ℝ)*δ ≤ (l:ℝ)-m := by unfold t at tl; linarith
    have ml : m < l := by exact_mod_cast (show (m:ℝ) < l by linarith)
    have lhalf : (l:ℝ) ≤ n/2 := by nlinarith
    have ll : l ≤ n := by exact_mod_cast (show (l:ℝ) ≤ n by linarith)
    have mn := ml.le.trans ll
    have err : ((m:ℝ)-n*D)^2 ≤ b^2 * n := by
      have r := log_le_rpow_div hn'.le (by norm_num : (0:ℝ) < 1/2)
      rw [← sqrt_eq_rpow] at r
      have h1 : 1 ≤ √(n:ℝ) := by simpa using sqrt_le_sqrt hn
      have ee : |(m:ℝ)-n*D| ≤ b * √(n:ℝ) := by
        unfold b
        rw [abs_le]
        have h0 : log n / (2*L) ≤ 1/L * √(n:ℝ) := by field_simp; linarith
        unfold x at mx
        constructor <;> linarith [show 0 ≤ 1/L * √(n:ℝ) by positivity]
      simpa [mul_pow, sq_sqrt hn'.le] using pow_le_pow_left₀ (abs_nonneg _) ee 2
    have a := hR n n hn' (by rw [div_self hn'.ne']; norm_num)
      (by rw [div_self hn'.ne']; norm_num) (by simp)
    have c := hS n m hn' ((le_div_iff₀ hn').mpr (by linarith))
      ((div_le_iff₀ hn').mpr (by linarith)) err
    have w := hW n (n-m) hn' ((le_div_iff₀ hn').mpr (by rw [Nat.cast_sub mn]; linarith))
      ((div_le_iff₀ hn').mpr (by rw [Nat.cast_sub mn]; linarith))
      (by rw [Nat.cast_sub mn]; linarith)
    rw [Nat.cast_sub mn] at w
    rw [log_one] at a
    have kp : 0 < (k n : ℝ) := by exact_mod_cast (hk n : 0 < k n)
    have cp : 0 < (n.choose m : ℝ) := by exact_mod_cast Nat.choose_pos mn
    let F := (k n : ℝ) * n.choose m / 2 ^ n
    have fp : 0 < F := by unfold F; positivity
    have choose : log (n.choose m) + log m.factorial + log (n-m).factorial =
        log n.factorial := by
      rw [← log_mul cp.ne' (by positivity), ← log_mul (by positivity) (by positivity),
        ← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_mul_factorial_mul_factorial mn]
    simp only [Real.norm_eq_abs, norm_one, mul_one, logb] at g
    have gg := mul_le_mul_of_nonneg_right (abs_le.mp g).1 h2.le
    have gu := mul_le_mul_of_nonneg_right (abs_le.mp g).2 h2.le
    rw [sub_mul, div_mul_cancel₀ _ h2.ne'] at gg gu
    have dx : (x-n*D)*L = log n/2 := by unfold x; field_simp; ring
    have dl := mul_lt_mul_of_pos_right xm hL
    have du := mul_le_mul_of_nonneg_right mx hL.le
    have ff : |log F| ≤ M := by
      unfold F M
      rw [log_div (by positivity) (by positivity), log_mul kp.ne' cp.ne', log_pow, abs_le]
      rw [abs_le] at a c w
      have e := congrArg (fun z : ℝ => n*z) he
      unfold L at dx dl du hL ⊢
      constructor <;> linarith only [a.1,a.2,c.1,c.2,w.1,w.2,choose,gg,gu,dx,dl,du,e,hL]
    have qa : (l:ℝ) ≤ q * (n - (l:ℝ)) := by
      unfold q
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 1-t)]
      linarith
    have cc : (n:ℝ) ≤ C * ↑(l-m : ℕ) := by
      unfold C
      rw [Nat.cast_sub ml.le, div_mul_eq_mul_div, le_div_iff₀ hδ]
      linarith
    have bounds := part4 n (k n) m l (hk n) ml ll q hq hq' qa A C
      (exp_pos _) (by unfold C; positivity) cc ((le_log_iff_exp_le fp).mp (abs_le.mp ff).1)
    have z : F / (1-q)^2 ≤ Z := div_le_div_of_nonneg_right
      ((log_le_iff_le_exp fp).mp (abs_le.mp ff).2) (sq_nonneg _)
    have xx : n*D + logb 2 n / (2 * deriv H₂ D) = x := by
      rw [der]
      unfold x logb
      field_simp
    rw [Real.norm_eq_abs, norm_one, mul_one, xx, abs_le]
    change (m:ℝ) - F / (1-q)^2 ≤ _ ∧ _ ≤ m + Y at bounds
    constructor <;> linarith only [bounds.1,bounds.2,z,hz,hy,mx,xm]
  exact ⟨fun n k r hk _ => part1 n k r hk, part3, part6⟩
