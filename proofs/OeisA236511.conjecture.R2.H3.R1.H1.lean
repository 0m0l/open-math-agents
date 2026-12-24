import OMAReductions.R_OeisA236511_conjecture_R2_H3_R1
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

-- Credit: @Pampasgras
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA236511.conjecture.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean (via LTS Wiki)
/-! The primes congruent to 1 modulo 30 below 10 t + 2 have product at least 2^(t+1), for t at least 17.
Below t = 104858: a chain of 19 kernel-checked products of certified primes (the product is monotone in t).
Above: an elementary Chebyshev-type lower bound theta(y; 30, 1) >= 0.0803 y - O(sqrt y), from a relaxed
Chebyshev scheme in residue classes modulo 30 with period 900 (an integer table of 55 class log-sums,
found by linear programming, checked over one period in the kernel), Stirling-type bounds for the class
log-sums and the Mathlib bound for psi - theta. -/

/-! Relaxed Chebyshev schemes in residue classes (generic in the modulus and in the tables).
Run a236511-2026-12-23, worker a236-c10.  -- Credit: @Pampasgras

A table entry `(qe, a, k, c)` stands for `c * sum of log n over n <= y / k with n % qe = a`.
Tables are given grouped by `k`: `(k, [(qe, a, c), ...])`, and `flat` lists the entries.
`WN tab b t` is the weight a prime power `m` with `m % q = b` and `y / m = t` gets from the table.
comb:  `FN_eq` (the identity), `scheme_le` (termwise comparison), `loop` + `scheme_cond`
       (kernel check over one period, extended to all `t`).
num:   `Lsum_bounds`, `FN_bounds` (main term and error of a table). -/

namespace ChebClass

open Real Finset
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_sum)

/-! ### comb: identities -/

lemma sum_mul_log_eq (g : ℕ → ℝ) (z : ℕ) :
    ∑ n ∈ Icc 1 z, g n * log (n : ℝ) =
      ∑ m ∈ Icc 1 z, vonMangoldt m * ∑ d ∈ Icc 1 (z / m), g (m * d) := by
  have h1 : ∑ n ∈ Icc 1 z, g n * log (n : ℝ) =
      ∑ n ∈ Icc 1 z, ∑ m ∈ Icc 1 z, if m ∣ n then g n * vonMangoldt m else 0 := by
    refine sum_congr rfl fun n hn => ?_
    have hn' := mem_Icc.mp hn
    rw [← vonMangoldt_sum, mul_sum, ← sum_filter]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext m
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨hd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega),
        (Nat.le_of_dvd (by omega) hd).trans hn'.2⟩, hd⟩
    · rintro ⟨_, hd⟩
      exact ⟨hd, by omega⟩
  rw [h1, sum_comm]
  refine sum_congr rfl fun m hm => ?_
  have hm' := mem_Icc.mp hm
  have heq : (Icc 1 z).filter (fun n => m ∣ n) = (Icc 1 (z / m)).image (fun d => m * d) := by
    ext n
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨hn1, hnz⟩, d, rfl⟩
      refine ⟨d, ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos d with rfl | hd
        · simp at hn1
        · exact hd
      · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hnz)
    · rintro ⟨d, ⟨hd1, hd2⟩, rfl⟩
      have hmul : d * m ≤ z := (Nat.le_div_iff_mul_le (by omega)).mp hd2
      exact ⟨⟨Nat.mul_pos (by omega) (by omega), by rw [mul_comm]; exact hmul⟩, d, rfl⟩
  rw [← sum_filter, heq, sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left (by omega) h),
    mul_sum]
  refine sum_congr rfl fun d _ => by ring

/-- The number of `d` in `[1, n]` with `d * b = a` modulo `qe`. -/
def cnt (qe a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => cnt qe a b n + if ((n + 1) * b) % qe = a then 1 else 0

lemma cnt_cast (qe a b n : ℕ) :
    (cnt qe a b n : ℝ) = ∑ d ∈ Icc 1 n, if (d * b) % qe = a then (1 : ℝ) else 0 := by
  induction n with
  | zero => simp [cnt]
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), ← ih]
    simp only [cnt, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- The sum of `log n` over `n <= z` in the class `a` modulo `qe`. -/
noncomputable def Lsum (qe a z : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 z, if n % qe = a then log (n : ℝ) else 0

lemma Lsum_eq (q qe a k y : ℕ) (hq : qe ∣ q) :
    Lsum qe a (y / k) =
      ∑ m ∈ Icc 1 y, vonMangoldt m * (cnt qe a (m % q) (y / m / k) : ℝ) := by
  have h1 : Lsum qe a (y / k) =
      ∑ n ∈ Icc 1 (y / k), (if n % qe = a then (1 : ℝ) else 0) * log (n : ℝ) := by
    refine sum_congr rfl fun n _ => by split_ifs <;> simp
  rw [h1, sum_mul_log_eq]
  have h2 : ∀ m ∈ Icc 1 (y / k),
      vonMangoldt m * ∑ d ∈ Icc 1 (y / k / m), (if (m * d) % qe = a then (1 : ℝ) else 0) =
      vonMangoldt m * (cnt qe a (m % q) (y / m / k) : ℝ) := by
    intro m _
    have hd : y / k / m = y / m / k := Nat.div_right_comm y k m
    rw [cnt_cast, hd]
    congr 1
    refine sum_congr rfl fun d _ => ?_
    have hmod : (d * (m % q)) % qe = (m * d) % qe := by
      calc (d * (m % q)) % qe = ((m % q) * d) % qe := by rw [mul_comm]
        _ = ((m % q % qe) * (d % qe)) % qe := Nat.mul_mod _ _ _
        _ = ((m % qe) * (d % qe)) % qe := by rw [Nat.mod_mod_of_dvd m hq]
        _ = (m * d) % qe := (Nat.mul_mod _ _ _).symm
    rw [hmod]
  rw [sum_congr rfl h2]
  refine sum_subset (Icc_subset_Icc_right (Nat.div_le_self y k)) ?_
  intro m hm1 hm2
  have hlt : y / k < m := by
    simp only [mem_Icc, not_and_or, not_le] at hm1 hm2
    omega
  have hd : y / m / k = y / k / m := Nat.div_right_comm y m k
  rw [hd, Nat.div_eq_of_lt hlt]
  simp [cnt]

/-- Weight of the class `b` at `t = y / m`, for a table of entries `(qe, a, k, c)`. -/
def WN (tab : List (ℕ × ℕ × ℕ × ℕ)) (b t : ℕ) : ℕ :=
  (tab.map fun e => e.2.2.2 * cnt e.1 e.2.1 b (t / e.2.2.1)).sum

/-- The linear combination of class log-sums that a table stands for. -/
noncomputable def FN (tab : List (ℕ × ℕ × ℕ × ℕ)) (y : ℕ) : ℝ :=
  (tab.map fun e => (e.2.2.2 : ℝ) * Lsum e.1 e.2.1 (y / e.2.2.1)).sum

lemma WN_cons (e : ℕ × ℕ × ℕ × ℕ) (tab : List (ℕ × ℕ × ℕ × ℕ)) (b t : ℕ) :
    WN (e :: tab) b t = e.2.2.2 * cnt e.1 e.2.1 b (t / e.2.2.1) + WN tab b t := by
  simp [WN]

lemma FN_cons (e : ℕ × ℕ × ℕ × ℕ) (tab : List (ℕ × ℕ × ℕ × ℕ)) (y : ℕ) :
    FN (e :: tab) y = (e.2.2.2 : ℝ) * Lsum e.1 e.2.1 (y / e.2.2.1) + FN tab y := by
  simp [FN]

lemma FN_eq (q : ℕ) (tab : List (ℕ × ℕ × ℕ × ℕ)) (h : ∀ e ∈ tab, e.1 ∣ q) (y : ℕ) :
    FN tab y = ∑ m ∈ Icc 1 y, vonMangoldt m * (WN tab (m % q) (y / m) : ℝ) := by
  induction tab with
  | nil => simp [FN, WN]
  | cons e tab ih =>
    have he : e.1 ∣ q := h e (List.mem_cons_self ..)
    have ih' := ih (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    rw [FN_cons, ih', Lsum_eq q e.1 e.2.1 e.2.2.1 y he, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun m _ => ?_
    rw [WN_cons]
    push_cast
    ring

/-! ### comb: tails -/

/-- `Tau t`: the sum of the tail weights `tau` with `j <= t`, for tails `(j, tau)`. -/
def tauG (t : ℕ) (tails : List (ℕ × ℕ)) : ℕ :=
  List.rec 0 (fun e _ ih => bif Nat.ble e.1 t then Nat.add e.2 ih else ih) tails

lemma cond_ble (a b x y : ℕ) : (bif Nat.ble a b then x else y) = if a ≤ b then x else y := by
  by_cases h : a ≤ b
  · rw [Nat.ble_eq_true_of_le h, if_pos h]
    rfl
  · have hf : Nat.ble a b = false := by
      cases hb : Nat.ble a b
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true hb) h
    rw [hf, if_neg h]
    rfl

lemma cond_beq (a b x y : ℕ) : (bif Nat.beq a b then x else y) = if a = b then x else y := by
  by_cases h : a = b
  · subst h
    rw [Nat.beq_refl, if_pos rfl]
    rfl
  · have hf : Nat.beq a b = false := by
      cases hb : Nat.beq a b
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hb) h
    rw [hf, if_neg h]
    rfl

lemma tauG_nil (t : ℕ) : tauG t [] = 0 := rfl

lemma tauG_cons (t : ℕ) (e : ℕ × ℕ) (r : List (ℕ × ℕ)) :
    tauG t (e :: r) = (if e.1 ≤ t then e.2 else 0) + tauG t r := by
  show (bif Nat.ble e.1 t then Nat.add e.2 (tauG t r) else tauG t r) = _
  rw [cond_ble]
  show (if e.1 ≤ t then e.2 + tauG t r else tauG t r) = _
  split_ifs <;> simp

lemma tauG_mono (tails : List (ℕ × ℕ)) {s t : ℕ} (h : s ≤ t) : tauG s tails ≤ tauG t tails := by
  induction tails with
  | nil => exact le_refl _
  | cons e r ih =>
    rw [tauG_cons, tauG_cons]
    split_ifs <;> omega

/-- The tail terms: `sum of tau * psi (y / j)`. -/
noncomputable def PsiT (tails : List (ℕ × ℕ)) (y : ℕ) : ℝ :=
  (tails.map fun e => (e.2 : ℝ) * ∑ m ∈ Icc 1 (y / e.1), vonMangoldt m).sum

lemma PsiT_eq (tails : List (ℕ × ℕ)) (h : ∀ e ∈ tails, 1 ≤ e.1) (y : ℕ) :
    PsiT tails y = ∑ m ∈ Icc 1 y, vonMangoldt m * (tauG (y / m) tails : ℝ) := by
  induction tails with
  | nil => simp [PsiT, tauG_nil]
  | cons e r ih =>
    have he := h e (List.mem_cons_self ..)
    have ih' := ih (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    have hP : PsiT (e :: r) y =
        (e.2 : ℝ) * ∑ m ∈ Icc 1 (y / e.1), vonMangoldt m + PsiT r y := by simp [PsiT]
    have hsum : ∑ m ∈ Icc 1 (y / e.1), vonMangoldt m =
        ∑ m ∈ Icc 1 y, if e.1 ≤ y / m then vonMangoldt m else 0 := by
      rw [← sum_filter]
      refine sum_congr ?_ (fun _ _ => rfl)
      ext m
      simp only [mem_filter, mem_Icc]
      constructor
      · rintro ⟨h1, h2⟩
        have hmul : m * e.1 ≤ y := (Nat.le_div_iff_mul_le (by omega)).mp h2
        refine ⟨⟨h1, ?_⟩, (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hmul)⟩
        exact le_trans (Nat.le_mul_of_pos_right m (by omega)) hmul
      · rintro ⟨⟨h1, _⟩, h3⟩
        have hmul : e.1 * m ≤ y := (Nat.le_div_iff_mul_le (by omega)).mp h3
        exact ⟨h1, (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hmul)⟩
    rw [hP, ih', hsum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun m _ => ?_
    rw [tauG_cons]
    push_cast
    split_ifs <;> ring

/-! ### comb: the termwise comparison -/

/-- If `W_p + s_n <= W_n + s_p + Tau` for all `t >= 1` and all classes, then the same holds
after summing against the von Mangoldt function. -/
theorem scheme_le (q : ℕ) (tp tn : List (ℕ × ℕ × ℕ × ℕ)) (tails : List (ℕ × ℕ))
    (sp sn : ℕ → ℕ) (hq : 0 < q) (htp : ∀ e ∈ tp, e.1 ∣ q) (htn : ∀ e ∈ tn, e.1 ∣ q)
    (htl : ∀ e ∈ tails, 1 ≤ e.1)
    (hW : ∀ t, 1 ≤ t → ∀ b, b < q → WN tp b t + sn b ≤ WN tn b t + sp b + tauG t tails)
    (y : ℕ) :
    FN tp y + ∑ m ∈ Icc 1 y, vonMangoldt m * (sn (m % q) : ℝ) ≤
      FN tn y + ∑ m ∈ Icc 1 y, vonMangoldt m * (sp (m % q) : ℝ) + PsiT tails y := by
  rw [FN_eq q tp htp, FN_eq q tn htn, PsiT_eq tails htl, ← sum_add_distrib, ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_le_sum fun m hm => ?_
  have hm' := mem_Icc.mp hm
  have h := hW (y / m) (Nat.div_pos hm'.2 hm'.1) (m % q) (Nat.mod_lt m hq)
  have hc : ((WN tp (m % q) (y / m) + sn (m % q) : ℕ) : ℝ) ≤
      ((WN tn (m % q) (y / m) + sp (m % q) + tauG (y / m) tails : ℕ) : ℝ) := by
    exact_mod_cast h
  push_cast at hc
  have hL := vonMangoldt_nonneg (n := m)
  have := mul_le_mul_of_nonneg_left hc hL
  linarith

/-! ### comb: the kernel check over one period -/

/-- Entries of one group that fire at `d = t / k`: sum of `c` with `d * b = a` modulo `qe`. -/
def incE (b d : ℕ) (es : List (ℕ × ℕ × ℕ)) : ℕ :=
  List.rec 0 (fun e _ ih =>
    bif Nat.beq (Nat.mod (Nat.mul d b) e.1) e.2.1 then Nat.add e.2.2 ih else ih) es

/-- Increment of the weight from `t - 1` to `t`, for a table grouped by `k`. -/
def incG (b t : ℕ) (g : List (ℕ × List (ℕ × ℕ × ℕ))) : ℕ :=
  List.rec 0 (fun x _ ih =>
    bif Nat.beq (Nat.mod t x.1) 0 then Nat.add (incE b (Nat.div t x.1) x.2) ih else ih) g

/-- The entries `(qe, a, k, c)` of a table grouped by `k`. -/
def flat (g : List (ℕ × List (ℕ × ℕ × ℕ))) : List (ℕ × ℕ × ℕ × ℕ) :=
  g.flatMap fun x => x.2.map fun e => (e.1, e.2.1, x.1, e.2.2)

lemma incE_nil (b d : ℕ) : incE b d [] = 0 := rfl

lemma incE_cons (b d : ℕ) (e : ℕ × ℕ × ℕ) (r : List (ℕ × ℕ × ℕ)) :
    incE b d (e :: r) = (if (d * b) % e.1 = e.2.1 then e.2.2 else 0) + incE b d r := by
  show (bif Nat.beq (Nat.mod (Nat.mul d b) e.1) e.2.1 then Nat.add e.2.2 (incE b d r)
    else incE b d r) = _
  rw [cond_beq]
  show (if (d * b) % e.1 = e.2.1 then e.2.2 + incE b d r else incE b d r) = _
  split_ifs <;> simp

lemma incG_nil (b t : ℕ) : incG b t [] = 0 := rfl

lemma incG_cons (b t : ℕ) (x : ℕ × List (ℕ × ℕ × ℕ)) (r : List (ℕ × List (ℕ × ℕ × ℕ))) :
    incG b t (x :: r) = (if t % x.1 = 0 then incE b (t / x.1) x.2 else 0) + incG b t r := by
  show (bif Nat.beq (Nat.mod t x.1) 0 then Nat.add (incE b (Nat.div t x.1) x.2) (incG b t r)
    else incG b t r) = _
  rw [cond_beq]
  show (if t % x.1 = 0 then incE b (t / x.1) x.2 + incG b t r else incG b t r) = _
  split_ifs <;> simp

lemma cnt_succ_div (qe a b k t : ℕ) :
    cnt qe a b ((t + 1) / k) = cnt qe a b (t / k) +
      if (t + 1) % k = 0 ∧ ((t + 1) / k * b) % qe = a then 1 else 0 := by
  by_cases hd : k ∣ t + 1
  · have h0 : (t + 1) % k = 0 := Nat.mod_eq_zero_of_dvd hd
    have h1 : (t + 1) / k = t / k + 1 := by rw [Nat.succ_div, if_pos hd]
    rw [h1]
    simp only [h0, true_and, cnt]
  · have h0 : (t + 1) % k ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
    have h1 : (t + 1) / k = t / k := by rw [Nat.succ_div, if_neg hd, add_zero]
    rw [h1]
    simp only [h0, false_and, if_false, add_zero]

lemma WN_nil (b t : ℕ) : WN [] b t = 0 := rfl

lemma WN_append (l1 l2 : List (ℕ × ℕ × ℕ × ℕ)) (b t : ℕ) :
    WN (l1 ++ l2) b t = WN l1 b t + WN l2 b t := by
  simp [WN]

lemma WN_zero (tab : List (ℕ × ℕ × ℕ × ℕ)) (b : ℕ) : WN tab b 0 = 0 := by
  induction tab with
  | nil => rfl
  | cons e tab ih => rw [WN_cons, ih]; simp [cnt]

lemma WN_group_succ (k : ℕ) (es : List (ℕ × ℕ × ℕ)) (b t : ℕ) :
    WN (es.map fun e => (e.1, e.2.1, k, e.2.2)) b (t + 1) =
      WN (es.map fun e => (e.1, e.2.1, k, e.2.2)) b t +
        (if (t + 1) % k = 0 then incE b ((t + 1) / k) es else 0) := by
  induction es with
  | nil => simp [WN_nil, incE_nil]
  | cons e r ih =>
    rw [List.map_cons, WN_cons, WN_cons, ih, incE_cons]
    simp only
    rw [cnt_succ_div]
    by_cases h0 : (t + 1) % k = 0
    · simp only [h0, true_and, if_true]
      split_ifs <;> ring
    · simp only [h0, false_and, if_false]
      ring

lemma WN_flat_succ (g : List (ℕ × List (ℕ × ℕ × ℕ))) (b t : ℕ) :
    WN (flat g) b (t + 1) = WN (flat g) b t + incG b (t + 1) g := by
  induction g with
  | nil => simp [flat, WN_nil, incG_nil]
  | cons x r ih =>
    have hf : flat (x :: r) = (x.2.map fun e => (e.1, e.2.1, x.1, e.2.2)) ++ flat r := by
      simp [flat]
    rw [hf, WN_append, WN_append, WN_group_succ, ih, incG_cons]
    ring

/-- Forces `x` to a numeral before `f` uses it (the kernel is call by name). -/
def force {α : Type} (x : ℕ) (f : ℕ → α) : α := Nat.rec (f 0) (fun m _ => f (Nat.succ m)) x

lemma force_eq {α : Type} (x : ℕ) (f : ℕ → α) : force x f = f x := by cases x <;> rfl

/-- Checks `W_p (t + i) + sn <= W_n (t + i) + sp + Tau (t + i)` for `i = 1, ..., n`, and
`W_p <= W_n` at the end, with running weights `wp`, `wn` at `t`. -/
def loop (tp tn : List (ℕ × List (ℕ × ℕ × ℕ))) (sp sn : ℕ) (tails : List (ℕ × ℕ)) (b n : ℕ) :
    ℕ → ℕ → ℕ → Bool :=
  Nat.rec (fun _ wp wn => Nat.ble wp wn)
    (fun _ ih t wp wn =>
      force (Nat.succ t) fun t' =>
      force (Nat.add wp (incG b t' tp)) fun wp' =>
      force (Nat.add wn (incG b t' tn)) fun wn' =>
        Nat.ble (Nat.add wp' sn) (Nat.add (Nat.add wn' sp) (tauG t' tails)) && ih t' wp' wn') n

lemma loop_succ (tp tn : List (ℕ × List (ℕ × ℕ × ℕ))) (sp sn : ℕ) (tails : List (ℕ × ℕ))
    (b n t wp wn : ℕ) :
    loop tp tn sp sn tails b (n + 1) t wp wn =
      (Nat.ble (wp + incG b (t + 1) tp + sn) (wn + incG b (t + 1) tn + sp + tauG (t + 1) tails) &&
        loop tp tn sp sn tails b n (t + 1) (wp + incG b (t + 1) tp) (wn + incG b (t + 1) tn)) := by
  show force (Nat.succ t) (fun t' =>
      force (Nat.add wp (incG b t' tp)) fun wp' =>
      force (Nat.add wn (incG b t' tn)) fun wn' =>
        Nat.ble (Nat.add wp' sn) (Nat.add (Nat.add wn' sp) (tauG t' tails)) &&
          loop tp tn sp sn tails b n t' wp' wn') = _
  simp only [force_eq]
  rfl

lemma loop_sound (tp tn : List (ℕ × List (ℕ × ℕ × ℕ))) (sp sn : ℕ) (tails : List (ℕ × ℕ))
    (b : ℕ) : ∀ n t,
    loop tp tn sp sn tails b n t (WN (flat tp) b t) (WN (flat tn) b t) = true →
    (∀ i, 1 ≤ i → i ≤ n →
      WN (flat tp) b (t + i) + sn ≤ WN (flat tn) b (t + i) + sp + tauG (t + i) tails) ∧
      WN (flat tp) b (t + n) ≤ WN (flat tn) b (t + n) := by
  intro n
  induction n with
  | zero =>
    intro t h
    exact ⟨fun i h1 h2 => by omega, Nat.le_of_ble_eq_true h⟩
  | succ n ih =>
    intro t h
    rw [loop_succ, Bool.and_eq_true, ← WN_flat_succ, ← WN_flat_succ] at h
    obtain ⟨h1, h2⟩ := h
    have h1' := Nat.le_of_ble_eq_true h1
    obtain ⟨ih1, ih2⟩ := ih (t + 1) h2
    refine ⟨fun i hi1 hi2 => ?_, ?_⟩
    · rcases Nat.eq_or_lt_of_le hi1 with rfl | hlt
      · exact h1'
      · have := ih1 (i - 1) (by omega) (by omega)
        rwa [show t + 1 + (i - 1) = t + i by omega] at this
    · rwa [show t + 1 + n = t + (n + 1) by omega] at ih2

/-! ### comb: periodicity -/

lemma cnt_add_period (qe a b n : ℕ) : cnt qe a b (n + qe) = cnt qe a b n + cnt qe a b qe := by
  induction n with
  | zero => simp [cnt]
  | succ n ih =>
    have h : n + 1 + qe = (n + qe) + 1 := by omega
    have hm : ((n + qe + 1) * b) % qe = ((n + 1) * b) % qe := by
      have : (n + qe + 1) * b = (n + 1) * b + qe * b := by ring
      rw [this, Nat.add_mul_mod_self_left]
    rw [h]
    simp only [cnt]
    rw [ih, hm]
    ring

lemma cnt_add_of_dvd (qe a b : ℕ) {m : ℕ} (h : qe ∣ m) (n : ℕ) :
    cnt qe a b (n + m) = cnt qe a b n + cnt qe a b m := by
  obtain ⟨j, rfl⟩ := h
  induction j generalizing n with
  | zero => simp [cnt]
  | succ j ih =>
    have h1 : cnt qe a b (n + qe * (j + 1)) = cnt qe a b (n + qe * j) + cnt qe a b qe := by
      rw [show n + qe * (j + 1) = (n + qe * j) + qe by ring, cnt_add_period]
    have h2 : cnt qe a b (qe * (j + 1)) = cnt qe a b (qe * j) + cnt qe a b qe := by
      rw [Nat.mul_succ, cnt_add_period]
    rw [h1, h2, ih n]
    ring

lemma WN_add_period (tab : List (ℕ × ℕ × ℕ × ℕ)) (P : ℕ)
    (h : ∀ e ∈ tab, e.2.2.1 ∣ P ∧ e.1 ∣ P / e.2.2.1) (b t : ℕ) :
    WN tab b (t + P) = WN tab b t + WN tab b P := by
  induction tab with
  | nil => rfl
  | cons e tab ih =>
    obtain ⟨hk, hq⟩ := h e (List.mem_cons_self ..)
    have ih' := ih (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    rw [WN_cons, WN_cons, WN_cons, ih', Nat.add_div_of_dvd_left hk,
      cnt_add_of_dvd e.1 e.2.1 b hq]
    ring

/-- The check over one period gives the scheme condition for all `t >= 1`. -/
theorem scheme_cond (q P : ℕ) (tp tn : List (ℕ × List (ℕ × ℕ × ℕ))) (tails : List (ℕ × ℕ))
    (sp sn : ℕ → ℕ) (hP : 0 < P)
    (hp : ∀ e ∈ flat tp, e.2.2.1 ∣ P ∧ e.1 ∣ P / e.2.2.1)
    (hn : ∀ e ∈ flat tn, e.2.2.1 ∣ P ∧ e.1 ∣ P / e.2.2.1)
    (hchk : ∀ b, b < q → loop tp tn (sp b) (sn b) tails b P 0 0 0 = true) :
    ∀ t, 1 ≤ t → ∀ b, b < q →
      WN (flat tp) b t + sn b ≤ WN (flat tn) b t + sp b + tauG t tails := by
  intro t ht b hb
  obtain ⟨h1, h2⟩ := loop_sound tp tn (sp b) (sn b) tails b P 0
    (by rw [WN_zero, WN_zero]; exact hchk b hb)
  simp only [zero_add] at h1 h2
  revert ht
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht
    by_cases hle : t ≤ P
    · exact h1 t ht hle
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + P := ⟨t - P, by omega⟩
      have := ih s (by omega) (by omega)
      rw [WN_add_period _ P hp, WN_add_period _ P hn]
      have hm := tauG_mono tails (show s ≤ s + P by omega)
      omega

/-! ### num: class log-sums -/

lemma f_step (x d : ℝ) (hx : 0 < x) (hd : 0 ≤ d) :
    d * log x ≤ ((x + d) * log (x + d) - (x + d)) - (x * log x - x) ∧
    ((x + d) * log (x + d) - (x + d)) - (x * log x - x) ≤ d * log (x + d) := by
  have hxd : 0 < x + d := by linarith
  have h1 : log ((x + d) / x) ≤ (x + d) / x - 1 := log_le_sub_one_of_pos (div_pos hxd hx)
  have h2 : log (x / (x + d)) ≤ x / (x + d) - 1 := log_le_sub_one_of_pos (div_pos hx hxd)
  rw [log_div hxd.ne' hx.ne'] at h1
  rw [log_div hx.ne' hxd.ne'] at h2
  have h1' : x * (log (x + d) - log x) ≤ d := by
    have := mul_le_mul_of_nonneg_left h1 hx.le
    have e : x * ((x + d) / x - 1) = d := by field_simp; ring
    linarith
  have h2' : d ≤ (x + d) * (log (x + d) - log x) := by
    have := mul_le_mul_of_nonneg_left h2 hxd.le
    have e : (x + d) * (x / (x + d) - 1) = -d := by field_simp; ring
    linarith
  constructor <;> linarith

lemma prog_bounds (q a : ℕ) (ha : 1 ≤ a) (J : ℕ) :
    (((a + q * J : ℕ) : ℝ) * log ((a + q * J : ℕ) : ℝ) - ((a + q * J : ℕ) : ℝ)) -
        ((a : ℝ) * log a - a) - q * log ((a + q * J : ℕ) : ℝ) ≤
      q * ∑ j ∈ range J, log ((a + q * j : ℕ) : ℝ) ∧
    (q : ℝ) * ∑ j ∈ range J, log ((a + q * j : ℕ) : ℝ) ≤
      (((a + q * J : ℕ) : ℝ) * log ((a + q * J : ℕ) : ℝ) - ((a + q * J : ℕ) : ℝ)) -
        ((a : ℝ) * log a - a) := by
  induction J with
  | zero =>
    simp only [Nat.add_zero, range_zero, sum_empty, mul_zero]
    have : 0 ≤ (q : ℝ) * log (a : ℝ) :=
      mul_nonneg (Nat.cast_nonneg q) (log_nonneg (by exact_mod_cast ha))
    constructor <;> linarith
  | succ J ih =>
    have hx : (0 : ℝ) < ((a + q * J : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le ha (Nat.le_add_right a (q * J))
    have hs := f_step ((a + q * J : ℕ) : ℝ) q hx (Nat.cast_nonneg q)
    have hcast : ((a + q * (J + 1) : ℕ) : ℝ) = ((a + q * J : ℕ) : ℝ) + q := by
      push_cast; ring
    rw [sum_range_succ, hcast, mul_add]
    constructor <;> linarith [ih.1, ih.2, hs.1, hs.2]

lemma Lsum_eq_prog (q a : ℕ) (ha : 1 ≤ a) (haq : a ≤ q) (z : ℕ) :
    Lsum q (a % q) z = ∑ j ∈ range ((z + q - a) / q), log ((a + q * j : ℕ) : ℝ) := by
  induction z with
  | zero =>
    have : (0 + q - a) / q = 0 := Nat.div_eq_of_lt (by omega)
    rw [this]
    simp [Lsum]
  | succ z ih =>
    have hL : Lsum q (a % q) (z + 1) =
        Lsum q (a % q) z + if (z + 1) % q = a % q then log ((z + 1 : ℕ) : ℝ) else 0 := by
      unfold Lsum
      rw [sum_Icc_succ_top (by omega)]
    have hdiv : z + 1 + q - a = (z + q - a) + 1 := by omega
    rw [hL, ih, hdiv, Nat.succ_div]
    by_cases hd : q ∣ z + q - a + 1
    · have hJ : q * ((z + q - a) / q) + q = z + q - a + 1 := by
        have h1 : (z + q - a + 1) / q = (z + q - a) / q + 1 := by rw [Nat.succ_div, if_pos hd]
        have h2 := Nat.mul_div_cancel' hd
        rw [h1, Nat.mul_succ] at h2
        exact h2
      have hval : a + q * ((z + q - a) / q) = z + 1 := by omega
      have hmod : (z + 1) % q = a % q := by
        rw [← hval, Nat.add_mul_mod_self_left]
      rw [if_pos hd, if_pos hmod, sum_range_succ, hval]
    · have hmod : ¬ (z + 1) % q = a % q := by
        intro heq
        apply hd
        have hme : a ≡ z + 1 + q [MOD q] := by
          show a % q = (z + 1 + q) % q
          rw [Nat.add_mod_right, heq]
        have := (Nat.modEq_iff_dvd' (by omega : a ≤ z + 1 + q)).mp hme
        rwa [show z + 1 + q - a = z + q - a + 1 by omega] at this
      rw [if_neg hd, if_neg hmod, add_zero, add_zero]

lemma Lsum_bounds (q r z : ℕ) (hq : 1 ≤ q) (hr : r < q) (hz : 1 ≤ z) :
    (z : ℝ) * log z - z - q * log ((z : ℝ) + q) - q * log q ≤ q * Lsum q r z ∧
    (q : ℝ) * Lsum q r z ≤ (z : ℝ) * log z - z + q * log ((z : ℝ) + q) + q := by
  obtain ⟨a, ha1, haq, har⟩ : ∃ a, 1 ≤ a ∧ a ≤ q ∧ a % q = r := by
    rcases Nat.eq_zero_or_pos r with rfl | hpos
    · exact ⟨q, hq, le_refl _, Nat.mod_self q⟩
    · exact ⟨r, hpos, hr.le, Nat.mod_eq_of_lt hr⟩
  rw [← har, Lsum_eq_prog q a ha1 haq z]
  have hX1 : a + q * ((z + q - a) / q) ≤ z + q := by
    have := Nat.mul_div_le (z + q - a) q
    omega
  have hX2 : z < a + q * ((z + q - a) / q) := by
    have := Nat.lt_mul_div_succ (z + q - a) (by omega : 0 < q)
    rw [Nat.mul_succ] at this
    omega
  obtain ⟨hlo, hhi⟩ := prog_bounds q a ha1 ((z + q - a) / q)
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ((a + q * ((z + q - a) / q) : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hX] at hlo hhi
  have hXz : (z : ℝ) < X := by rw [hX]; exact_mod_cast hX2
  have hXq : X ≤ (z : ℝ) + q := by rw [hX]; exact_mod_cast hX1
  have hzr : (1 : ℝ) ≤ z := by exact_mod_cast hz
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have har1 : (1 : ℝ) ≤ a := by exact_mod_cast ha1
  have haq' : (a : ℝ) ≤ q := by exact_mod_cast haq
  have s1 := f_step (z : ℝ) (X - z) (by linarith) (by linarith)
  have s2 := f_step X ((z : ℝ) + q - X) (by linarith) (by linarith)
  have s3 := f_step (z : ℝ) q (by linarith) (by linarith)
  have e1 : (z : ℝ) + (X - z) = X := by ring
  have e2 : X + ((z : ℝ) + q - X) = z + q := by ring
  rw [e1] at s1
  rw [e2] at s2
  have hlogz : 0 ≤ log (z : ℝ) := log_nonneg hzr
  have hlogX : 0 ≤ log X := log_nonneg (by linarith)
  have hlogXle : log X ≤ log ((z : ℝ) + q) := log_le_log (by linarith) hXq
  have hloga : 0 ≤ log (a : ℝ) := log_nonneg har1
  have hlogaq : log (a : ℝ) ≤ log q := log_le_log (by linarith) haq'
  constructor
  · have t1 : 0 ≤ (X - z) * log (z : ℝ) := mul_nonneg (by linarith) hlogz
    have t2 : (a : ℝ) * log a ≤ q * log q := mul_le_mul haq' hlogaq hloga (by linarith)
    have t3 : (q : ℝ) * log X ≤ q * log ((z : ℝ) + q) :=
      mul_le_mul_of_nonneg_left hlogXle (by linarith)
    linarith [s1.1]
  · have t1 : 0 ≤ ((z : ℝ) + q - X) * log X := mul_nonneg (by linarith) hlogX
    have t2 : 0 ≤ (a : ℝ) * log a := mul_nonneg (by linarith) hloga
    linarith [s2.1, s3.2]

/-- The error allowed per unit of coefficient in `FN_bounds`. -/
noncomputable def Err (q y : ℕ) : ℝ := 2 * log ((y : ℝ) + q) + log q + 1

lemma Lsum_entry (q qe r k y : ℕ) (hqe : 1 ≤ qe) (hqq : qe ≤ q) (hr : r < qe) (hk : 1 ≤ k)
    (hky : k ≤ y) :
    |Lsum qe r (y / k) - ((y : ℝ) * log y - y) / (qe * k) + (y : ℝ) * (log k / (qe * k))| ≤
      Err q y := by
  have hz : 1 ≤ y / k := Nat.div_pos hky hk
  obtain ⟨hlo, hhi⟩ := Lsum_bounds qe r (y / k) hqe hr hz
  obtain ⟨z, hzdef⟩ : ∃ z : ℝ, z = ((y / k : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hzdef] at hlo hhi
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hyr : (k : ℝ) ≤ y := by exact_mod_cast hky
  have hqer : (1 : ℝ) ≤ qe := by exact_mod_cast hqe
  have hqqr : (qe : ℝ) ≤ q := by exact_mod_cast hqq
  have hz1 : (1 : ℝ) ≤ z := by rw [hzdef]; exact_mod_cast hz
  have hzu : z ≤ (y : ℝ) / k := by rw [hzdef]; exact Nat.cast_div_le
  have huz : (y : ℝ) / k < z + 1 := by
    have h := Nat.lt_mul_div_succ y (by omega : 0 < k)
    have h' : (y : ℝ) < k * (z + 1) := by rw [hzdef]; exact_mod_cast h
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hu1 : (1 : ℝ) ≤ (y : ℝ) / k := by linarith
  have huy : (y : ℝ) / k ≤ y := div_le_self (by linarith) hkr
  have s := f_step z ((y : ℝ) / k - z) (by linarith) (by linarith)
  have e : z + ((y : ℝ) / k - z) = (y : ℝ) / k := by ring
  rw [e] at s
  have hlogu : log ((y : ℝ) / k) = log y - log k := log_div (by linarith) (by linarith)
  have hlogz : 0 ≤ log z := log_nonneg hz1
  have hlogu0 : 0 ≤ log ((y : ℝ) / k) := log_nonneg hu1
  have hlogk : 0 ≤ log (k : ℝ) := log_nonneg hkr
  have hlogyq : 0 ≤ log ((y : ℝ) + q) := log_nonneg (by linarith)
  have hlog1 : log ((y : ℝ) / k) ≤ log ((y : ℝ) + q) := log_le_log (by linarith) (by linarith)
  have hlog2 : log (z + qe) ≤ log ((y : ℝ) + q) := log_le_log (by linarith) (by linarith)
  have hlog3 : log (qe : ℝ) ≤ log q := log_le_log (by linarith) hqqr
  have hlogqe : 0 ≤ log (qe : ℝ) := log_nonneg hqer
  have t1 : 0 ≤ ((y : ℝ) / k - z) * log z := mul_nonneg (by linarith) hlogz
  have t2 : ((y : ℝ) / k - z) * log ((y : ℝ) / k) ≤ log ((y : ℝ) / k) := by
    have := mul_le_mul_of_nonneg_right (by linarith : (y : ℝ) / k - z ≤ 1) hlogu0
    linarith
  have hmain : (qe : ℝ) * (((y : ℝ) * log y - y) / (qe * k) - (y : ℝ) * (log k / (qe * k))) =
      (y : ℝ) / k * log ((y : ℝ) / k) - (y : ℝ) / k := by
    rw [hlogu]
    field_simp
    ring
  have hqpos : (0 : ℝ) < qe := by linarith
  have t3 : (qe : ℝ) * log (z + qe) ≤ qe * log ((y : ℝ) + q) :=
    mul_le_mul_of_nonneg_left hlog2 hqpos.le
  have t4 : (qe : ℝ) * log qe ≤ qe * log q := mul_le_mul_of_nonneg_left hlog3 hqpos.le
  have t5 : log ((y : ℝ) / k) ≤ qe * log ((y : ℝ) + q) := by
    have := mul_le_mul_of_nonneg_right hqer hlogyq
    linarith
  have hErr : Err q y = 2 * log ((y : ℝ) + q) + log q + 1 := rfl
  have hlogq0 : 0 ≤ log (q : ℝ) := le_trans hlogqe hlog3
  rw [abs_le, hErr]
  constructor
  · refine le_of_mul_le_mul_left ?_ hqpos
    have : (qe : ℝ) * (Lsum qe r (y / k) - ((y : ℝ) * log y - y) / (qe * k) +
        (y : ℝ) * (log k / (qe * k))) =
        qe * Lsum qe r (y / k) - qe * (((y : ℝ) * log y - y) / (qe * k) -
          (y : ℝ) * (log k / (qe * k))) := by ring
    rw [this, hmain]
    nlinarith [s.2]
  · refine le_of_mul_le_mul_left ?_ hqpos
    have : (qe : ℝ) * (Lsum qe r (y / k) - ((y : ℝ) * log y - y) / (qe * k) +
        (y : ℝ) * (log k / (qe * k))) =
        qe * Lsum qe r (y / k) - qe * (((y : ℝ) * log y - y) / (qe * k) -
          (y : ℝ) * (log k / (qe * k))) := by ring
    rw [this, hmain]
    nlinarith [s.1]

/-- Coefficient of `y log y - y` in the main term of a table. -/
noncomputable def M1 (tab : List (ℕ × ℕ × ℕ × ℕ)) : ℝ :=
  (tab.map fun e => (e.2.2.2 : ℝ) / (e.1 * e.2.2.1)).sum

/-- Minus the coefficient of `y` in the main term of a table. -/
noncomputable def M2 (tab : List (ℕ × ℕ × ℕ × ℕ)) : ℝ :=
  (tab.map fun e => (e.2.2.2 : ℝ) * (log e.2.2.1 / (e.1 * e.2.2.1))).sum

/-- Sum of the coefficients of a table. -/
def CS (tab : List (ℕ × ℕ × ℕ × ℕ)) : ℕ := (tab.map fun e => e.2.2.2).sum

lemma FN_bounds (q K : ℕ) (tab : List (ℕ × ℕ × ℕ × ℕ)) (y : ℕ) (hK : K ≤ y)
    (h : ∀ e ∈ tab, 1 ≤ e.1 ∧ e.1 ≤ q ∧ e.2.1 < e.1 ∧ 1 ≤ e.2.2.1 ∧ e.2.2.1 ≤ K) :
    |FN tab y - (M1 tab * ((y : ℝ) * log y - y) - M2 tab * y)| ≤ CS tab * Err q y := by
  induction tab with
  | nil => simp [FN, M1, M2, CS]
  | cons e tab ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := h e (List.mem_cons_self ..)
    have ih' := ih (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    have hE := Lsum_entry q e.1 e.2.1 e.2.2.1 y h1 h2 h3 h4 (le_trans h5 hK)
    have hM1 : M1 (e :: tab) = (e.2.2.2 : ℝ) / (e.1 * e.2.2.1) + M1 tab := by simp [M1]
    have hM2 : M2 (e :: tab) = (e.2.2.2 : ℝ) * (log e.2.2.1 / (e.1 * e.2.2.1)) + M2 tab := by
      simp [M2]
    have hC : ((CS (e :: tab) : ℕ) : ℝ) = (e.2.2.2 : ℝ) + CS tab := by simp [CS]
    rw [FN_cons, hM1, hM2, hC]
    have hc : (0 : ℝ) ≤ e.2.2.2 := Nat.cast_nonneg _
    have key : |(e.2.2.2 : ℝ) * (Lsum e.1 e.2.1 (y / e.2.2.1) -
        ((y : ℝ) * log y - y) / (e.1 * e.2.2.1) +
        (y : ℝ) * (log e.2.2.1 / (e.1 * e.2.2.1)))| ≤ e.2.2.2 * Err q y := by
      rw [abs_mul, abs_of_nonneg hc]
      exact mul_le_mul_of_nonneg_left hE hc
    have hsplit : (e.2.2.2 : ℝ) * Lsum e.1 e.2.1 (y / e.2.2.1) + FN tab y -
        (((e.2.2.2 : ℝ) / (e.1 * e.2.2.1) + M1 tab) * ((y : ℝ) * log y - y) -
          ((e.2.2.2 : ℝ) * (log e.2.2.1 / (e.1 * e.2.2.1)) + M2 tab) * y) =
        (e.2.2.2 : ℝ) * (Lsum e.1 e.2.1 (y / e.2.2.1) -
          ((y : ℝ) * log y - y) / (e.1 * e.2.2.1) +
          (y : ℝ) * (log e.2.2.1 / (e.1 * e.2.2.1))) +
        (FN tab y - (M1 tab * ((y : ℝ) * log y - y) - M2 tab * y)) := by ring
    rw [hsplit]
    calc _ ≤ _ + _ := abs_add_le _ _
      _ ≤ e.2.2.2 * Err q y + CS tab * Err q y := add_le_add key ih'
      _ = _ := by ring

end ChebClass

namespace A236Num

open Real

/-! ### Elementary `log` bounds via `artanh` -/

lemma hasDerivAt_log_artanh (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt (fun v => log ((1 + v) / (1 - v))) (2 / (1 - u ^ 2)) u := by
  have h1 : 1 - u ≠ 0 := by linarith
  have h2 : 1 + u ≠ 0 := by linarith
  have hd1 : HasDerivAt (fun v => log (1 + v)) (1 / (1 + u)) u := by
    have h := ((hasDerivAt_id u).const_add 1).log h2
    exact h
  have hd2 : HasDerivAt (fun v => log (1 - v)) (-1 / (1 - u)) u := by
    have h := ((hasDerivAt_id u).const_sub 1).log h1
    exact h
  have heq : (fun v => log ((1 + v) / (1 - v))) =ᶠ[nhds u]
      (fun v => log (1 + v) - log (1 - v)) := by
    filter_upwards [Ioo_mem_nhds hu0 hu1] with v hv
    exact log_div (by linarith [hv.1]) (by linarith [hv.2])
  have hsub := (hd1.sub hd2).congr_of_eventuallyEq heq
  have hsq : 1 - u ^ 2 ≠ 0 := by nlinarith
  have hval : 1 / (1 + u) - -1 / (1 - u) = 2 / (1 - u ^ 2) := by
    field_simp [h1, h2, hsq]
    ring
  exact hval ▸ hsub

lemma artanh_ge (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * (t + t ^ 3 / 3) ≤ log ((1 + t) / (1 - t)) := by
  let g : ℝ → ℝ := fun u => log ((1 + u) / (1 - u)) - 2 * (u + u ^ 3 / 3)
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt g (2 * u ^ 4 / (1 - u ^ 2)) u := by
    intro u hu
    have hsq : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
    have hdlog := hasDerivAt_log_artanh u hu.1 hu.2
    have h3 : HasDerivAt (fun v : ℝ => v ^ 3 / 3) (u ^ 2) u := by
      simpa [mul_div_assoc] using (hasDerivAt_pow 3 u).div_const (3 : ℝ)
    have hid : HasDerivAt (fun v : ℝ => v) 1 u := hasDerivAt_id u
    have hdp : HasDerivAt (fun v : ℝ => 2 * (v + v ^ 3 / 3)) (2 * (1 + u ^ 2)) u :=
      (hid.add h3).const_mul (2 : ℝ)
    have hval : 2 / (1 - u ^ 2) - 2 * (1 + u ^ 2) = 2 * u ^ 4 / (1 - u ^ 2) := by
      field_simp [hsq]; ring
    exact hval ▸ hdlog.sub hdp
  have hmono : MonotoneOn g (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · intro u hu
      have hpos : (0 : ℝ) < (1 + u) / (1 - u) := div_pos (by linarith [hu.1]) (by linarith [hu.2])
      have h1 : (1 : ℝ) - u ≠ 0 := by linarith [hu.2]
      have hc1 : ContinuousAt (fun v : ℝ => log ((1 + v) / (1 - v))) u :=
        ((continuousAt_const.add continuousAt_id).div
          (continuousAt_const.sub continuousAt_id) h1).log hpos.ne'
      have hc2 : ContinuousAt (fun v : ℝ => 2 * (v + v ^ 3 / 3)) u := by fun_prop
      exact (hc1.sub hc2).continuousWithinAt
    · intro u hu
      rw [interior_Ico] at hu
      exact (hderiv u hu).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ico] at hu
      rw [(hderiv u hu).deriv]
      exact div_nonneg (by positivity) (by nlinarith [hu.1, hu.2])
  have h := hmono (Set.left_mem_Ico.mpr zero_lt_one) ⟨ht0, ht1⟩ ht0
  simp only [g, add_zero, sub_zero, div_one, log_one, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, mul_zero] at h
  linarith

lemma artanh_le (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    log ((1 + t) / (1 - t)) ≤ 2 * (t + t ^ 3 / 3 + t ^ 5 / (5 * (1 - t ^ 2))) := by
  let g : ℝ → ℝ := fun u =>
    2 * (u + u ^ 3 / 3 + u ^ 5 / (5 * (1 - u ^ 2))) - log ((1 + u) / (1 - u))
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt g (4 * u ^ 6 / (5 * (1 - u ^ 2) ^ 2)) u := by
    intro u hu
    have hsq : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
    have h5sq : 5 * (1 - u ^ 2) ≠ 0 := mul_ne_zero (by norm_num) hsq
    have hdlog := hasDerivAt_log_artanh u hu.1 hu.2
    have h3 : HasDerivAt (fun v : ℝ => v ^ 3 / 3) (u ^ 2) u := by
      simpa [mul_div_assoc] using (hasDerivAt_pow 3 u).div_const (3 : ℝ)
    have hdden : HasDerivAt (fun v : ℝ => 5 * (1 - v ^ 2)) (5 * (-(2 * u))) u := by
      simpa using ((hasDerivAt_pow 2 u).const_sub (1 : ℝ)).const_mul (5 : ℝ)
    have hdtail := (hasDerivAt_pow 5 u).div hdden h5sq
    have hid : HasDerivAt (fun v : ℝ => v) 1 u := hasDerivAt_id u
    have hdp := ((hid.add h3).add hdtail).const_mul (2 : ℝ)
    have hval : 2 * (1 + u ^ 2 +
        (5 * u ^ 4 * (5 * (1 - u ^ 2)) - u ^ 5 * (5 * -(2 * u))) / (5 * (1 - u ^ 2)) ^ 2) -
        2 / (1 - u ^ 2) = 4 * u ^ 6 / (5 * (1 - u ^ 2) ^ 2) := by
      field_simp [hsq]; ring
    exact hval ▸ hdp.sub hdlog
  have hmono : MonotoneOn g (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · intro u hu
      have hpos : (0 : ℝ) < (1 + u) / (1 - u) := div_pos (by linarith [hu.1]) (by linarith [hu.2])
      have h1 : (1 : ℝ) - u ≠ 0 := by linarith [hu.2]
      have h5sq : (5 : ℝ) * (1 - u ^ 2) ≠ 0 := by nlinarith [hu.1, hu.2]
      have hc1 : ContinuousAt (fun v : ℝ => log ((1 + v) / (1 - v))) u :=
        ((continuousAt_const.add continuousAt_id).div
          (continuousAt_const.sub continuousAt_id) h1).log hpos.ne'
      have hc_tail : ContinuousAt (fun v : ℝ => v ^ 5 / (5 * (1 - v ^ 2))) u :=
        (continuous_pow 5).continuousAt.div
          (continuousAt_const.mul (continuousAt_const.sub (continuous_pow 2).continuousAt)) h5sq
      have hc2 : ContinuousAt (fun v : ℝ => 2 * (v + v ^ 3 / 3 + v ^ 5 / (5 * (1 - v ^ 2)))) u :=
        continuousAt_const.mul
          ((continuousAt_id.add ((continuous_pow 3).continuousAt.div_const 3)).add hc_tail)
      exact (hc2.sub hc1).continuousWithinAt
    · intro u hu
      rw [interior_Ico] at hu
      exact (hderiv u hu).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ico] at hu
      rw [(hderiv u hu).deriv]
      exact div_nonneg (by positivity) (by positivity)
  have h := hmono (Set.left_mem_Ico.mpr zero_lt_one) ⟨ht0, ht1⟩ ht0
  simp only [g, add_zero, sub_zero, div_one, log_one, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, mul_zero] at h
  linarith

lemma artanh_ge4 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5) ≤ log ((1 + t) / (1 - t)) := by
  let g : ℝ → ℝ := fun u => log ((1 + u) / (1 - u)) - 2 * (u + u ^ 3 / 3 + u ^ 5 / 5)
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt g (2 * u ^ 6 / (1 - u ^ 2)) u := by
    intro u hu
    have hsq : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
    have hdlog := hasDerivAt_log_artanh u hu.1 hu.2
    have h3 : HasDerivAt (fun v : ℝ => v ^ 3 / 3) (u ^ 2) u := by
      simpa [mul_div_assoc] using (hasDerivAt_pow 3 u).div_const (3 : ℝ)
    have h5 : HasDerivAt (fun v : ℝ => v ^ 5 / 5) (u ^ 4) u := by
      simpa [mul_div_assoc] using (hasDerivAt_pow 5 u).div_const (5 : ℝ)
    have hid : HasDerivAt (fun v : ℝ => v) 1 u := hasDerivAt_id u
    have hdp := ((hid.add h3).add h5).const_mul (2 : ℝ)
    have hval : 2 / (1 - u ^ 2) - 2 * (1 + u ^ 2 + u ^ 4) = 2 * u ^ 6 / (1 - u ^ 2) := by
      field_simp [hsq]; ring
    exact hval ▸ hdlog.sub hdp
  have hmono : MonotoneOn g (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · intro u hu
      have hpos : (0 : ℝ) < (1 + u) / (1 - u) := div_pos (by linarith [hu.1]) (by linarith [hu.2])
      have h1 : (1 : ℝ) - u ≠ 0 := by linarith [hu.2]
      have hc1 : ContinuousAt (fun v : ℝ => log ((1 + v) / (1 - v))) u :=
        ((continuousAt_const.add continuousAt_id).div
          (continuousAt_const.sub continuousAt_id) h1).log hpos.ne'
      have hc2 : ContinuousAt (fun v : ℝ => 2 * (v + v ^ 3 / 3 + v ^ 5 / 5)) u :=
        continuousAt_const.mul ((continuousAt_id.add ((continuous_pow 3).continuousAt.div_const 3)).add
          ((continuous_pow 5).continuousAt.div_const 5))
      exact (hc1.sub hc2).continuousWithinAt
    · intro u hu
      rw [interior_Ico] at hu
      exact (hderiv u hu).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ico] at hu
      rw [(hderiv u hu).deriv]
      exact div_nonneg (by positivity) (by nlinarith [hu.1, hu.2])
  have h := hmono (Set.left_mem_Ico.mpr zero_lt_one) ⟨ht0, ht1⟩ ht0
  simp only [g, add_zero, sub_zero, div_one, log_one, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, mul_zero] at h
  linarith

lemma log_two_bounds : (0.6931 : ℝ) < log 2 ∧ log 2 < (0.6932 : ℝ) := by
  have hsplit : log (2 : ℝ) =
      log ((1 + (1 / 5 : ℝ)) / (1 - (1 / 5 : ℝ))) +
      log ((1 + (1 / 7 : ℝ)) / (1 - (1 / 7 : ℝ))) := by
    rw [← log_mul (by norm_num) (by norm_num)]
    congr 1; norm_num
  rw [hsplit]
  constructor
  · have h1 := artanh_ge4 (1 / 5) (by norm_num) (by norm_num)
    have h2 := artanh_ge4 (1 / 7) (by norm_num) (by norm_num)
    linarith
  · have h1 := artanh_le (1 / 5) (by norm_num) (by norm_num)
    have h2 := artanh_le (1 / 7) (by norm_num) (by norm_num)
    linarith

lemma log_three_bounds : (1.0984 : ℝ) < log 3 ∧ log 3 < (1.0987 : ℝ) := by
  have ⟨h2lo, h2hi⟩ := log_two_bounds
  have hsplit : log (3 : ℝ) = log 2 + log ((1 + (1 / 5 : ℝ)) / (1 - (1 / 5 : ℝ))) := by
    rw [show (1 + (1 / 5 : ℝ)) / (1 - (1 / 5 : ℝ)) = 3 / 2 by norm_num,
      log_div (by norm_num) (by norm_num)]
    ring
  constructor
  · have := artanh_ge (1 / 5) (by norm_num) (by norm_num)
    linarith
  · have := artanh_le (1 / 5) (by norm_num) (by norm_num)
    linarith

lemma log_five_bounds : (1.6093 : ℝ) < log 5 ∧ log 5 < (1.6096 : ℝ) := by
  have ⟨h2lo, h2hi⟩ := log_two_bounds
  have hsplit : log (5 : ℝ) = 2 * log 2 + log ((1 + (1 / 9 : ℝ)) / (1 - (1 / 9 : ℝ))) := by
    rw [show (1 + (1 / 9 : ℝ)) / (1 - (1 / 9 : ℝ)) = 5 / 4 by norm_num,
      log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    push_cast; ring
  constructor
  · have := artanh_ge (1 / 9) (by norm_num) (by norm_num)
    linarith
  · have := artanh_le (1 / 9) (by norm_num) (by norm_num)
    linarith

end A236Num

namespace A236Num

open Finset

/-! ### Class sums and prime powers -/

/-- `psi` restricted to the class `a` mod `q`. -/
noncomputable def psiC (q a N : ℕ) : ℝ :=
  ∑ n ∈ Ioc 0 N, (if n % q = a then ArithmeticFunction.vonMangoldt n else 0)

/-- `theta` restricted to the class `a` mod `q`. -/
noncomputable def thetaC (q a N : ℕ) : ℝ :=
  ∑ n ∈ Ioc 0 N, (if n % q = a ∧ n.Prime then Real.log (n : ℝ) else 0)

lemma psiC_sub_thetaC_le (q a N : ℕ) :
    psiC q a N - thetaC q a N ≤ Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ) := by
  have h1 : Chebyshev.psi (N : ℝ) = ∑ n ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt n := by
    unfold Chebyshev.psi
    rw [Nat.floor_natCast]
  have h2 : Chebyshev.theta (N : ℝ) =
      ∑ n ∈ Ioc 0 N, (if n.Prime then Real.log (n : ℝ) else 0) := by
    unfold Chebyshev.theta
    rw [Nat.floor_natCast, Finset.sum_filter]
  rw [h1, h2]
  unfold psiC thetaC
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro n _
  by_cases hp : n.Prime
  · by_cases hm : n % q = a
    · simp [hp, hm, ArithmeticFunction.vonMangoldt_apply_prime hp]
    · simp [hp, hm, ArithmeticFunction.vonMangoldt_apply_prime hp]
  · by_cases hm : n % q = a
    · simp [hp, hm]
    · simp [hp, hm, ArithmeticFunction.vonMangoldt_nonneg]

lemma sqrt_mul_log_le {z : ℝ} (hz : 1024 ≤ z) :
    Real.sqrt z * Real.log z ≤ 10 * Real.log 2 / 32 * z := by
  obtain ⟨w, hw0, rfl⟩ : ∃ w : ℝ, 0 ≤ w ∧ z = w * w :=
    ⟨Real.sqrt z, Real.sqrt_nonneg z, (Real.mul_self_sqrt (by linarith)).symm⟩
  rw [Real.sqrt_mul_self hw0]
  have hw : 32 ≤ w := by nlinarith
  have hwpos : 0 < w := by linarith
  rw [Real.log_mul hwpos.ne' hwpos.ne']
  have hl : Real.log (w / 32) ≤ w / 32 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hwpos.ne' (by norm_num)] at hl
  have h32 : Real.log 32 = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]
    norm_num
  rw [h32] at hl
  have h2 : (0.6931 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hc : 0 ≤ 10 * Real.log 2 - 2 := by linarith
  have h3 := mul_le_mul_of_nonneg_left hl hw0
  have h4 : 0 ≤ (10 * Real.log 2 - 2) * w * (w - 32) :=
    mul_nonneg (mul_nonneg hc hw0) (by linarith)
  nlinarith

lemma psi_le_of_ge (z : ℝ) (hz : 1024 ≤ z) : Chebyshev.psi z ≤ 21 / 8 * Real.log 2 * z := by
  have h := Chebyshev.psi_le (x := z) (by linarith)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hsl := sqrt_mul_log_le hz
  rw [h4] at h
  linarith

/-- `psi x - theta x ≤ (63/8) log 2 * sqrt x` for `x ≥ 2^20`. -/
lemma psi_sub_theta_le_sqrt {x : ℝ} (hx : (2 : ℝ) ^ 20 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤ 63 / 8 * Real.log 2 * Real.sqrt x := by
  have hx1 : (1 : ℝ) ≤ x := by linarith [show (1 : ℝ) ≤ 2 ^ 20 by norm_num]
  have h := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  have hs : x ^ (2 : ℝ)⁻¹ = Real.sqrt x := by rw [Real.sqrt_eq_rpow, one_div]
  have h3 : Chebyshev.psi (x ^ (3 : ℝ)⁻¹) ≤ Chebyshev.psi (x ^ (2 : ℝ)⁻¹) :=
    Chebyshev.psi_mono (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
  have h5 : Chebyshev.psi (x ^ (5 : ℝ)⁻¹) ≤ Chebyshev.psi (x ^ (2 : ℝ)⁻¹) :=
    Chebyshev.psi_mono (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
  rw [hs] at h h3 h5
  have hw : (1024 : ℝ) ≤ Real.sqrt x := by
    have e : (1024 : ℝ) = Real.sqrt ((2 : ℝ) ^ 20) := by
      rw [show ((2 : ℝ) ^ 20) = 1024 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [e]
    exact Real.sqrt_le_sqrt hx
  have hp := psi_le_of_ge (Real.sqrt x) hw
  linarith

/-! ### The finite chain: products of certified primes = 1 mod 30 -/

/-- The product of the primes `p < n` with `p % 30 = 1`. -/
def Q30 (n : ℕ) : ℕ := ∏ p ∈ (Finset.range n).filter (fun p => p.Prime ∧ p % 30 = 1), p

lemma Q30_pos (n : ℕ) : 0 < Q30 n :=
  Finset.prod_pos (fun _ hp => (Finset.mem_filter.mp hp).2.1.pos)

lemma Q30_mono {m n : ℕ} (h : m ≤ n) : Q30 m ≤ Q30 n :=
  Nat.le_of_dvd (Q30_pos n)
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset_filter _ (Finset.range_mono h)))

lemma Q30_succ_prime {n : ℕ} (hp : n.Prime) (h1 : n % 30 = 1) : Q30 (n + 1) = n * Q30 n := by
  unfold Q30
  rw [Finset.range_add_one, Finset.filter_insert, if_pos ⟨hp, h1⟩, Finset.prod_insert]
  simp

lemma prime_of_coprime_factorial {n B : ℕ} (h1 : 1 < n) (h2 : n < (B + 1) ^ 2)
    (h3 : Nat.gcd n B.factorial = 1) : n.Prime := by
  by_contra hnp
  have hm := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
  have hmB : n.minFac ≤ B := by
    by_contra hc
    have : (B + 1) ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hd1 : n.minFac ∣ B.factorial := Nat.dvd_factorial (Nat.minFac_pos n) hmB
  have hd := Nat.dvd_gcd (Nat.minFac_dvd n) hd1
  rw [h3] at hd
  have hpr := Nat.minFac_prime (by omega : n ≠ 1)
  exact hpr.one_lt.ne' (Nat.dvd_one.mp hd)

/-- Product of the `n = s + 30 i`, `i < len`, with `gcd n G = 1` (raw operations for the kernel). -/
def blk (G s : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => Nat.mul (bif Nat.beq (Nat.gcd (Nat.add s (Nat.mul 30 i)) G) 1
      then Nat.add s (Nat.mul 30 i) else 1) (blk G s i)

/-- Product of `nb` consecutive blocks of `len` candidates, starting at 31. -/
def tot (G len : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => Nat.mul (blk G (Nat.add 31 (Nat.mul (Nat.mul 30 len) j)) len) (tot G len j)

lemma cond_beq' (a b x y : ℕ) : (bif Nat.beq a b then x else y) = if a = b then x else y := by
  cases h : Nat.beq a b with
  | true =>
    rw [if_pos (Nat.eq_of_beq_eq_true h)]
    rfl
  | false =>
    rw [if_neg (Nat.ne_of_beq_eq_false h)]
    rfl

lemma blk_succ (G s i : ℕ) : blk G s (i + 1) =
    (if Nat.gcd (s + 30 * i) G = 1 then s + 30 * i else 1) * blk G s i := by
  show Nat.mul (bif Nat.beq (Nat.gcd (Nat.add s (Nat.mul 30 i)) G) 1
      then Nat.add s (Nat.mul 30 i) else 1) (blk G s i) = _
  rw [cond_beq']
  rfl

lemma tot_succ (G len j : ℕ) : tot G len (j + 1) = blk G (31 + 30 * len * j) len * tot G len j := by
  rfl

lemma blk_le {B r : ℕ} (hr : r % 30 = 2) (len : ℕ) (hB : r + 30 * len ≤ (B + 1) ^ 2) :
    Q30 r * blk B.factorial (r + 29) len ≤ Q30 (r + 30 * len) := by
  induction len with
  | zero => simp [blk]
  | succ i ih =>
    have ih' := ih (by omega)
    rw [blk_succ]
    have hc : Q30 (r + 30 * i) ≤ Q30 (r + 29 + 30 * i) := Q30_mono (by omega)
    have hstep : (if Nat.gcd (r + 29 + 30 * i) B.factorial = 1 then r + 29 + 30 * i else 1) *
        Q30 (r + 29 + 30 * i) ≤ Q30 (r + 30 * (i + 1)) := by
      have e : r + 30 * (i + 1) = (r + 29 + 30 * i) + 1 := by ring
      rw [e]
      split_ifs with hg
      · have hp : (r + 29 + 30 * i).Prime :=
          prime_of_coprime_factorial (by omega) (by omega) hg
        rw [Q30_succ_prime hp (by omega)]
      · rw [one_mul]
        exact Q30_mono (Nat.le_succ _)
    calc Q30 r * ((if Nat.gcd (r + 29 + 30 * i) B.factorial = 1 then r + 29 + 30 * i else 1) *
          blk B.factorial (r + 29) i)
        = (if Nat.gcd (r + 29 + 30 * i) B.factorial = 1 then r + 29 + 30 * i else 1) *
          (Q30 r * blk B.factorial (r + 29) i) := by ring
      _ ≤ (if Nat.gcd (r + 29 + 30 * i) B.factorial = 1 then r + 29 + 30 * i else 1) *
          Q30 (r + 29 + 30 * i) := Nat.mul_le_mul_left _ (le_trans ih' hc)
      _ ≤ Q30 (r + 30 * (i + 1)) := hstep

lemma tot_le {B : ℕ} (len nb : ℕ) (hB : 2 + 30 * len * nb ≤ (B + 1) ^ 2) :
    Q30 2 * tot B.factorial len nb ≤ Q30 (2 + 30 * len * nb) := by
  induction nb with
  | zero => simp [tot]
  | succ j ih =>
    have hle : 2 + 30 * len * j + 30 * len ≤ (B + 1) ^ 2 := by
      have e : 2 + 30 * len * (j + 1) = 2 + 30 * len * j + 30 * len := by ring
      omega
    have ih' := ih (by omega)
    rw [tot_succ]
    have hb := blk_le (B := B) (r := 2 + 30 * len * j)
      (by rw [Nat.add_mod, Nat.mul_assoc, Nat.mul_mod_right]) len hle
    have e1 : 2 + 30 * len * j + 29 = 31 + 30 * len * j := by ring
    have e2 : 2 + 30 * len * j + 30 * len = 2 + 30 * len * (j + 1) := by ring
    rw [e1, e2] at hb
    calc Q30 2 * (blk B.factorial (31 + 30 * len * j) len * tot B.factorial len j)
        = blk B.factorial (31 + 30 * len * j) len * (Q30 2 * tot B.factorial len j) := by ring
      _ ≤ blk B.factorial (31 + 30 * len * j) len * Q30 (2 + 30 * len * j) :=
          Nat.mul_le_mul_left _ ih'
      _ = Q30 (2 + 30 * len * j) * blk B.factorial (31 + 30 * len * j) len := by ring
      _ ≤ Q30 (2 + 30 * len * (j + 1)) := hb

/-- One link of the chain: a kernel-checked product covers all `t` up to `T`. -/
lemma link {B T len nb : ℕ} (hB : 2 + 30 * len * nb ≤ (B + 1) ^ 2)
    (h : 2 ^ (T + 1) ≤ tot B.factorial len nb) (t : ℕ) (h1 : 3 * len * nb ≤ t) (h2 : t ≤ T) :
    2 ^ (t + 1) ≤ Q30 (10 * t + 2) := by
  have h3 := tot_le (B := B) len nb hB
  have h4 : tot B.factorial len nb ≤ Q30 2 * tot B.factorial len nb :=
    Nat.le_mul_of_pos_left _ (Q30_pos 2)
  have h5 : Q30 (2 + 30 * len * nb) ≤ Q30 (10 * t + 2) := Q30_mono (by
    have e : 30 * len * nb = 10 * (3 * len * nb) := by ring
    omega)
  have h6 : 2 ^ (t + 1) ≤ 2 ^ (T + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

end A236Num

namespace A236Num

open ChebClass Finset

/-- Positive part of the scheme table, grouped by `k`: `(k, [(qe, a, c)])`. -/
def tP : List (ℕ × List (ℕ × ℕ × ℕ)) :=
  [(1, [(30, 1, 6)]), (2, [(30, 0, 2), (30, 15, 4)]), (3, [(30, 0, 3), (30, 10, 3), (30, 20, 4)]), (5, [(30, 0, 2), (30, 6, 4), (30, 10, 1), (30, 12, 5), (30, 18, 3), (30, 24, 4)]), (6, [(30, 0, 7), (30, 4, 2), (30, 20, 2), (30, 24, 1)]), (10, [(30, 0, 8), (30, 12, 1), (30, 16, 1), (30, 18, 3), (30, 24, 4), (30, 27, 2)]), (15, [(30, 0, 5), (30, 4, 2), (30, 6, 2), (30, 20, 2), (30, 28, 1)]), (30, [(30, 0, 10), (30, 10, 1), (30, 19, 1)])]

/-- Negative part of the scheme table. -/
def tN : List (ℕ × List (ℕ × ℕ × ℕ)) :=
  [(1, [(30, 0, 7)]), (2, [(30, 12, 2), (30, 20, 1)]), (6, [(30, 13, 6), (30, 18, 2), (30, 25, 1), (30, 27, 3)]), (10, [(30, 4, 3), (30, 5, 2), (30, 7, 4), (30, 11, 6), (30, 25, 4), (30, 28, 2)]), (15, [(30, 5, 3), (30, 17, 2), (30, 18, 2), (30, 19, 3), (30, 21, 2), (30, 23, 6), (30, 25, 3), (30, 27, 1)]), (30, [(30, 1, 3), (30, 7, 1), (30, 24, 1), (1, 0, 7)])]

/-- Target weights: 6 on the class 1 mod 30 (tables are scaled by 6). -/
def sP (b : ℕ) : ℕ := bif Nat.beq b 1 then 6 else 0

/-- No weight on the other side. -/
def sN (_ : ℕ) : ℕ := 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Kernel check of the scheme condition over one period, residues 0 to 9 (a `def`, so its memory is freed). -/
def table_check0 : PLift ((List.range' 0 10).all
    (fun b => loop tP tN (bif Nat.beq b 1 then 6 else 0) 0 [] b 900 0 0 0) = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Kernel check of the scheme condition over one period, residues 10 to 19 (a `def`, so its memory is freed). -/
def table_check1 : PLift ((List.range' 10 10).all
    (fun b => loop tP tN (bif Nat.beq b 1 then 6 else 0) 0 [] b 900 0 0 0) = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Kernel check of the scheme condition over one period, residues 20 to 29 (a `def`, so its memory is freed). -/
def table_check2 : PLift ((List.range' 20 10).all
    (fun b => loop tP tN (bif Nat.beq b 1 then 6 else 0) 0 [] b 900 0 0 0) = true) :=
  ⟨by decide +kernel⟩

theorem table_check (b : ℕ) (hb : b < 30) : loop tP tN (sP b) (sN b) [] b 900 0 0 0 = true := by
  rcases Nat.lt_or_ge b 10 with h | h
  · exact List.all_eq_true.mp table_check0.down b (by simp; omega)
  rcases Nat.lt_or_ge b 20 with h' | h'
  · exact List.all_eq_true.mp table_check1.down b (by simp; omega)
  · exact List.all_eq_true.mp table_check2.down b (by simp; omega)

lemma sum_sP (y : ℕ) :
    ∑ m ∈ Icc 1 y, ArithmeticFunction.vonMangoldt m * ((sP (m % 30) : ℕ) : ℝ) =
      6 * psiC 30 1 y := by
  have hI : Icc 1 y = Ioc 0 y := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  unfold psiC
  rw [hI, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold sP
  rw [cond_beq]
  split_ifs with h
  · push_cast
    ring
  · push_cast
    ring

/-- The scheme: `FN tP - FN tN ≤ 6 psi(y; 30, 1)`. -/
lemma scheme30 (y : ℕ) : FN (flat tP) y ≤ FN (flat tN) y + 6 * psiC 30 1 y := by
  have hchk : ∀ b, b < 30 → loop tP tN (sP b) (sN b) [] b 900 0 0 0 = true := table_check
  have hW := scheme_cond 30 900 tP tN [] sP sN (by norm_num) (by decide +kernel)
    (by decide +kernel) hchk
  have hS := scheme_le 30 (flat tP) (flat tN) [] sP sN (by norm_num) (by decide +kernel)
    (by decide +kernel) (by simp) hW y
  rw [sum_sP] at hS
  have hsn : ∑ m ∈ Icc 1 y, ArithmeticFunction.vonMangoldt m * ((sN (m % 30) : ℕ) : ℝ) = 0 := by
    simp [sN]
  have hT : PsiT [] y = 0 := by simp [PsiT]
  rw [hsn, hT] at hS
  linarith

lemma tab_consts :
    M1 (flat tP) = (637 / 900 : ℝ) ∧ M1 (flat tN) = (637 / 900 : ℝ) ∧
    M2 (flat tP) = (1 / 10 : ℝ) * Real.log 2 + (1 / 9 : ℝ) * Real.log 3 + (19 / 150 : ℝ) * Real.log 5 + (1 / 15 : ℝ) * Real.log 6 + (19 / 300 : ℝ) * Real.log 10 + (2 / 75 : ℝ) * Real.log 15 + (1 / 75 : ℝ) * Real.log 30 ∧
    M2 (flat tN) = (1 / 20 : ℝ) * Real.log 2 + (1 / 15 : ℝ) * Real.log 6 + (7 / 100 : ℝ) * Real.log 10 + (11 / 225 : ℝ) * Real.log 15 + (43 / 180 : ℝ) * Real.log 30 ∧
    CS (flat tP) = 96 ∧ CS (flat tN) = 77 := by
  refine ⟨?_, ?_, ?_, ?_, by decide +kernel, by decide +kernel⟩
  · simp [M1, flat, tP]
    norm_num
  · simp [M1, flat, tN]
    norm_num
  · simp [M2, flat, tP]
    ring
  · simp [M2, flat, tN]
    ring

/-- The lower bound for `theta(y; 30, 1)` from the scheme, for `y ≥ 2^20`. -/
theorem thetaC_lower (y : ℕ) (hy : 2 ^ 20 ≤ y) :
    ((y : ℝ) + 9) / 10 * Real.log 2 ≤ thetaC 30 1 y := by
  have hyR : (2 : ℝ) ^ 20 ≤ (y : ℝ) := by exact_mod_cast hy
  have hy0 : (0 : ℝ) ≤ (y : ℝ) := by positivity
  have hS := scheme30 y
  have hbp := FN_bounds 30 30 (flat tP) y (by omega) (by decide +kernel)
  have hbn := FN_bounds 30 30 (flat tN) y (by omega) (by decide +kernel)
  rw [abs_le] at hbp hbn
  obtain ⟨hM1p, hM1n, hM2p, hM2n, hCp, hCn⟩ := tab_consts
  obtain ⟨h2l, h2u⟩ := log_two_bounds
  obtain ⟨h3l, h3u⟩ := log_three_bounds
  obtain ⟨h5l, h5u⟩ := log_five_bounds
  have e6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have e10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have e15 : Real.log 15 = Real.log 3 + Real.log 5 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have e30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hA : (0.482 : ℝ) ≤ M2 (flat tN) - M2 (flat tP) := by
    rw [hM2p, hM2n]
    linarith
  have hE : Err 30 y ≤ 2 * (20 * Real.log 2 - 1 + ((y : ℝ) + 30) / 2 ^ 20)
      + (Real.log 2 + Real.log 3 + Real.log 5) + 1 := by
    unfold Err
    have hl : Real.log (((y : ℝ) + 30) / 2 ^ 20) ≤ ((y : ℝ) + 30) / 2 ^ 20 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow] at hl
    push_cast at hl ⊢
    linarith
  have hsq : Real.sqrt (y : ℝ) ≤ (y : ℝ) / 2 ^ 11 + 2 ^ 9 := by
    have h1 := Real.sq_sqrt hy0
    nlinarith [sq_nonneg (Real.sqrt (y : ℝ) - 2 ^ 10), Real.sqrt_nonneg (y : ℝ)]
  have hpp := psiC_sub_thetaC_le 30 1 y
  have hpt := psi_sub_theta_le_sqrt hyR
  have hy1 : (0.482 : ℝ) * y ≤ (M2 (flat tN) - M2 (flat tP)) * y :=
    mul_le_mul_of_nonneg_right hA hy0
  have hsq2 : 63 / 8 * Real.log 2 * Real.sqrt y ≤ 63 / 8 * 0.6932 * ((y : ℝ) / 2 ^ 11 + 2 ^ 9) := by
    have hs0 : 0 ≤ Real.sqrt (y : ℝ) := Real.sqrt_nonneg _
    have h1 : Real.log 2 * Real.sqrt y ≤ 0.6932 * Real.sqrt y :=
      mul_le_mul_of_nonneg_right h2u.le hs0
    nlinarith
  have hl2y : (y : ℝ) * Real.log 2 ≤ y * 0.6932 := mul_le_mul_of_nonneg_left h2u.le hy0
  rw [hM1p, hCp] at hbp
  rw [hM1n, hCn] at hbn
  push_cast at hbp hbn
  nlinarith [hbp.1, hbn.2]

theorem chain_big (t : ℕ) (ht : 104858 ≤ t) : 2 ^ (t + 1) ≤ Q30 (10 * t + 2) := by
  have h := thetaC_lower (10 * t + 1) (by omega)
  have hlog : thetaC 30 1 (10 * t + 1) = Real.log ((Q30 (10 * t + 2) : ℕ) : ℝ) := by
    have hsub : Ioc 0 (10 * t + 1) ⊆ Finset.range (10 * t + 2) := by
      intro n hn
      simp only [Finset.mem_Ioc] at hn
      simp only [Finset.mem_range]
      omega
    unfold thetaC Q30
    rw [Nat.cast_prod, Real.log_prod, Finset.sum_filter]
    · rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun n _ => ?_
        by_cases h1 : n % 30 = 1 <;> by_cases h2 : n.Prime <;> simp [h1, h2]
      · intro n hn hn'
        simp only [Finset.mem_range] at hn
        simp only [Finset.mem_Ioc] at hn'
        have h0 : n = 0 := by omega
        subst h0
        simp
    · intro p hp
      exact Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.1.ne_zero
  rw [hlog] at h
  have h2 : Real.log ((2 : ℝ) ^ (t + 1)) ≤ Real.log ((Q30 (10 * t + 2) : ℕ) : ℝ) := by
    rw [Real.log_pow]
    push_cast at h ⊢
    linarith
  have h3 := (Real.log_le_log_iff (by positivity) (by exact_mod_cast Q30_pos _)).mp h2
  exact_mod_cast h3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The kernel check of all links (a `def`, so its memory is freed afterwards). -/
def chain_checks : PLift (
    2 ^ (17 + 1) ≤ tot (Nat.factorial 30) 1 5 ∧
    2 ^ (24 + 1) ≤ tot (Nat.factorial 30) 1 6 ∧
    2 ^ (40 + 1) ≤ tot (Nat.factorial 30) 1 8 ∧
    2 ^ (56 + 1) ≤ tot (Nat.factorial 30) 1 13 ∧
    2 ^ (83 + 1) ≤ tot (Nat.factorial 30) 1 19 ∧
    2 ^ (140 + 1) ≤ tot (Nat.factorial 30) 1 28 ∧
    2 ^ (221 + 1) ≤ tot (Nat.factorial 100) 1 47 ∧
    2 ^ (351 + 1) ≤ tot (Nat.factorial 100) 1 74 ∧
    2 ^ (580 + 1) ≤ tot (Nat.factorial 100) 8 14 ∧
    2 ^ (944 + 1) ≤ tot (Nat.factorial 100) 8 24 ∧
    2 ^ (1612 + 1) ≤ tot (Nat.factorial 100) 8 39 ∧
    2 ^ (2652 + 1) ≤ tot (Nat.factorial 900) 8 67 ∧
    2 ^ (4285 + 1) ≤ tot (Nat.factorial 900) 64 13 ∧
    2 ^ (7242 + 1) ≤ tot (Nat.factorial 900) 64 22 ∧
    2 ^ (12524 + 1) ≤ tot (Nat.factorial 900) 64 37 ∧
    2 ^ (22095 + 1) ≤ tot (Nat.factorial 900) 64 65 ∧
    2 ^ (38197 + 1) ≤ tot (Nat.factorial 900) 512 14 ∧
    2 ^ (66001 + 1) ≤ tot (Nat.factorial 900) 512 24 ∧
    2 ^ (104857 + 1) ≤ tot (Nat.factorial 900) 512 42) :=
  ⟨by decide +kernel⟩

theorem chain_small (t : ℕ) (h17 : 17 ≤ t) (hT : t < 104858) : 2 ^ (t + 1) ≤ Q30 (10 * t + 2) := by
  have hc := chain_checks.down
  rcases Nat.lt_or_ge 17 t with h | h
  swap
  · exact link (B := 30) (T := 17) (len := 1) (nb := 5) (by norm_num) hc.1 t (by omega) (by omega)
  rcases Nat.lt_or_ge 24 t with h | h
  swap
  · exact link (B := 30) (T := 24) (len := 1) (nb := 6) (by norm_num) hc.2.1 t (by omega) (by omega)
  rcases Nat.lt_or_ge 40 t with h | h
  swap
  · exact link (B := 30) (T := 40) (len := 1) (nb := 8) (by norm_num) hc.2.2.1 t (by omega) (by omega)
  rcases Nat.lt_or_ge 56 t with h | h
  swap
  · exact link (B := 30) (T := 56) (len := 1) (nb := 13) (by norm_num) hc.2.2.2.1 t (by omega) (by omega)
  rcases Nat.lt_or_ge 83 t with h | h
  swap
  · exact link (B := 30) (T := 83) (len := 1) (nb := 19) (by norm_num) hc.2.2.2.2.1 t (by omega) (by omega)
  rcases Nat.lt_or_ge 140 t with h | h
  swap
  · exact link (B := 30) (T := 140) (len := 1) (nb := 28) (by norm_num) hc.2.2.2.2.2.1 t (by omega) (by omega)
  rcases Nat.lt_or_ge 221 t with h | h
  swap
  · exact link (B := 100) (T := 221) (len := 1) (nb := 47) (by norm_num) hc.2.2.2.2.2.2.1 t (by omega) (by omega)
  rcases Nat.lt_or_ge 351 t with h | h
  swap
  · exact link (B := 100) (T := 351) (len := 1) (nb := 74) (by norm_num) hc.2.2.2.2.2.2.2.1 t (by omega) (by omega)
  rcases Nat.lt_or_ge 580 t with h | h
  swap
  · exact link (B := 100) (T := 580) (len := 8) (nb := 14) (by norm_num) hc.2.2.2.2.2.2.2.2.1 t (by omega) (by omega)
  rcases Nat.lt_or_ge 944 t with h | h
  swap
  · exact link (B := 100) (T := 944) (len := 8) (nb := 24) (by norm_num) hc.2.2.2.2.2.2.2.2.2.1 t (by omega) (by omega)
  rcases Nat.lt_or_ge 1612 t with h | h
  swap
  · exact link (B := 100) (T := 1612) (len := 8) (nb := 39) (by norm_num) hc.2.2.2.2.2.2.2.2.2.2.1 t (by omega) (by omega)
  rcases Nat.lt_or_ge 2652 t with h | h
  swap
  · exact link (B := 900) (T := 2652) (len := 8) (nb := 67) (by norm_num) hc.2.2.2.2.2.2.2.2.2.2.2.1 t (by omega) (by omega)
  rcases Nat.lt_or_ge 4285 t with h | h
  swap
  · exact link (B := 900) (T := 4285) (len := 64) (nb := 13) (by norm_num) hc.2.2.2.2.2.2.2.2.2.2.2.2.1 t (by omega) (by omega)
  rcases Nat.lt_or_ge 7242 t with h | h
  swap
  · exact link (B := 900) (T := 7242) (len := 64) (nb := 22) (by norm_num) hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t (by omega) (by omega)
  rcases Nat.lt_or_ge 12524 t with h | h
  swap
  · exact link (B := 900) (T := 12524) (len := 64) (nb := 37) (by norm_num) hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t (by omega) (by omega)
  rcases Nat.lt_or_ge 22095 t with h | h
  swap
  · exact link (B := 900) (T := 22095) (len := 64) (nb := 65) (by norm_num) hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t (by omega) (by omega)
  rcases Nat.lt_or_ge 38197 t with h | h
  swap
  · exact link (B := 900) (T := 38197) (len := 512) (nb := 14) (by norm_num) hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t (by omega) (by omega)
  rcases Nat.lt_or_ge 66001 t with h | h
  swap
  · exact link (B := 900) (T := 66001) (len := 512) (nb := 24) (by norm_num) hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t (by omega) (by omega)
  exact link (B := 900) (T := 104857) (len := 512) (nb := 42) (by norm_num) hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t (by omega) (by omega)

end A236Num

theorem OMA.solution : OMA.R_OeisA236511_conjecture_R2_H3_R1.H1 := by
  intro t ht
  rcases Nat.lt_or_ge t 104858 with h | h
  · exact A236Num.chain_small t ht h
  · exact A236Num.chain_big t h
