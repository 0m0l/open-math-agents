import OMAReductions.R_oeis_a081086_R1

open Filter Finset OMA.S_oeis_a081086
open scoped Topology

namespace GreedyTails

-- On nonnegative arguments, every greedy prefix is increasing and 1-Lipschitz.
private structure Prefix where
  f : ℝ → ℝ
  nonneg : 0 ≤ f 0
  small : f 0 < 1
  large : 1 ≤ f 1
  mono : ∀ {s t}, 0 ≤ s → s ≤ t → f s ≤ f t
  lip : ∀ {s t}, 0 ≤ s → s ≤ t → f t - f s ≤ t - s

private def start : Prefix where
  f := id
  nonneg := le_rfl
  small := zero_lt_one
  large := le_rfl
  mono := fun _ h => h
  lip := fun _ _ => le_rfl

private theorem feasible (p : Prefix) : ∃ k : ℕ, 0 < k ∧ p.f (1 / k) < 1 := by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr p.small)
  refine ⟨m+1, by omega, ?_⟩
  have h := p.lip (s := 0) (t := 1 / (m+1 : ℕ)) le_rfl (by positivity)
  push_cast at *
  linarith

private noncomputable def digit (p : Prefix) : ℕ := by
  classical
  exact Nat.find (feasible p)

private theorem digit_spec (p : Prefix) :
    0 < digit p ∧ p.f (1 / digit p) < 1 := by
  classical
  exact Nat.find_spec (feasible p)

private theorem digit_min (p : Prefix) {k : ℕ} (hk : 0 < k) (h : p.f (1 / k) < 1) :
    digit p ≤ k := by
  classical
  exact Nat.find_min' (feasible p) ⟨hk, h⟩

private theorem digit_two (p : Prefix) : 2 ≤ digit p := by
  have ⟨hpos, h⟩ := digit_spec p
  by_contra! hn
  have heq : digit p = 1 := by omega
  rw [heq] at h
  norm_num at h
  exact (not_lt_of_ge p.large) h

private theorem digit_prev (p : Prefix) : 1 ≤ p.f (1 / ((digit p : ℝ) - 1)) := by
  have htwo := digit_two p
  by_contra! h
  have hk : digit p ≤ digit p - 1 := by
    apply digit_min p (by omega)
    rwa [Nat.cast_sub (by omega : 1 ≤ digit p), Nat.cast_one]
  omega

private theorem recip_gap {a s t : ℝ} (ha : 1 ≤ a) (hs : 0 ≤ s) (hst : s ≤ t) :
    1 / (a+s) - 1 / (a+t) ≤ t-s := by
  have hs' : 0 < a+s := by linarith
  have ht' : 0 < a+t := by linarith
  have hp : 1 ≤ (a+s)*(a+t) := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have h := mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hst)
  field_simp [hs'.ne', ht'.ne']
  nlinarith only [h]

private noncomputable def advance (p : Prefix) : Prefix where
  f t := t + p.f (1 / ((digit p : ℝ) + t))
  nonneg := by
    simp only [add_zero, zero_add]
    exact p.nonneg.trans (p.mono le_rfl (by positivity))
  small := by simpa using (digit_spec p).2
  large := by
    have h := p.nonneg.trans (p.mono (t := 1 / ((digit p : ℝ) + 1)) le_rfl (by positivity))
    linarith
  mono := by
    intro s t hs hst
    have ha : 1 ≤ (digit p : ℝ) := by exact_mod_cast (digit_spec p).1
    have ht : 0 ≤ t := hs.trans hst
    have hrec : 1 / ((digit p : ℝ) + t) ≤ 1 / ((digit p : ℝ) + s) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have h := p.lip (by positivity) hrec
    linarith [recip_gap ha hs hst]
  lip := by
    intro s t hs hst
    have ha : 0 < (digit p : ℝ) := by exact_mod_cast (digit_spec p).1
    have ht : 0 ≤ t := hs.trans hst
    have hrec : 1 / ((digit p : ℝ) + t) ≤ 1 / ((digit p : ℝ) + s) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith [p.mono (by positivity) hrec]

private noncomputable def pref : ℕ → Prefix
  | 0 => start
  | n+1 => advance (pref n)

private noncomputable def a (n : ℕ) : ℕ := digit (pref n)

private theorem eval_succ (n : ℕ) (t : ℝ) :
    (pref (n+1)).f t = t + (pref n).f (1 / ((a n : ℝ) + t)) := rfl

private theorem deficit (p : Prefix) :
    (digit p : ℝ) * (1 - p.f 0) ≤ 2 := by
  have hk : (2 : ℝ) ≤ digit p := by exact_mod_cast digit_two p
  have hd : 0 < (digit p : ℝ) - 1 := by linarith
  have h := p.lip (s := 0) (t := 1 / ((digit p : ℝ) - 1)) le_rfl (by positivity)
  have h' : 1 - p.f 0 ≤ 1 / ((digit p : ℝ) - 1) := by linarith [digit_prev p]
  have hmul := (le_div_iff₀ hd).mp h'
  nlinarith [p.nonneg]

-- Compare the failed test at k-1 to the successful test for the next digit.
private theorem growth (p : Prefix) :
    digit p * digit p - digit p ≤ digit (advance p) := by
  let k : ℝ := digit p
  let b : ℝ := digit (advance p)
  let t : ℝ := 1 / b
  have hk : 2 ≤ k := by dsimp [k]; exact_mod_cast digit_two p
  have hb : 2 ≤ b := by dsimp [b]; exact_mod_cast digit_two (advance p)
  have ht : 0 < t := by dsimp [t]; positivity
  have hden : 0 < k - 1 := by linarith
  have hden' : 0 < k + t := by linarith
  have hsmall : t + p.f (1 / (k + t)) < 1 := (digit_spec (advance p)).2
  have hlarge : 1 ≤ p.f (1 / (k - 1)) := digit_prev p
  have hrec : 1 / (k+t) ≤ 1 / (k-1) := one_div_le_one_div_of_le hden (by linarith)
  have h := p.lip (by positivity) hrec
  have hgap : t < 1 / (k-1) - 1 / (k+t) := by linarith
  field_simp [hden.ne', hden'.ne'] at hgap
  have hlt : t * (k*k-k-1) < 1 := by
    nlinarith only [hgap, mul_nonneg (sq_nonneg t) hden.le]
  have hlt' : (k*k-k-1) / b < 1 := by simpa [t, div_eq_mul_inv, mul_comm] using hlt
  have hlt'' := (div_lt_iff₀ (by linarith : 0 < b)).mp hlt'
  have hn : digit p * digit p < digit (advance p) + digit p + 1 := by
    have hreal : k*k < b+k+1 := by linarith
    dsimp [k, b] at hreal
    exact_mod_cast hreal
  omega

private theorem a_two (i : ℕ) : (2 : ℝ) ≤ a i := by
  exact_mod_cast digit_two (pref i)

private abbrev UnitSeg := Set.Icc (0 : ℝ) 1

private noncomputable def prepend (i : ℕ) (z : UnitSeg) : UnitSeg :=
  ⟨1 / ((a i : ℝ) + z), by
    have hz := z.property.1
    have ha := a_two i
    exact ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩⟩

private noncomputable def finiteTail : ℕ → ℕ → UnitSeg
  | 0, _ => ⟨0, by simp⟩
  | k+1, i => prepend i (finiteTail k (i+1))

-- Every finite system of tail equations has a solution by backward recursion.
-- Compactness of the product of unit intervals gives simultaneous infinite tails.
private theorem tails_exist : ∃ x : ℕ → ℝ, ∀ i,
    0 < x i ∧ x i < 1 ∧ x i = 1 / ((a i : ℝ) + x (i+1)) := by
  let C (n : ℕ) : Set (ℕ → UnitSeg) :=
    {y | ∀ i < n, (y i : ℝ) * ((a i : ℝ) + (y (i+1) : ℝ)) = 1}
  have closedC (n : ℕ) : IsClosed (C n) := by
    have he : C n = ⋂ i, ⋂ (_ : i < n), {y : ℕ → UnitSeg |
        (y i : ℝ) * ((a i : ℝ) + (y (i+1) : ℝ)) = 1} := by
      ext y
      simp [C]
    rw [he]
    apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro _
    apply isClosed_eq <;> fun_prop
  have nonemptyC (n : ℕ) : (C n).Nonempty := by
    refine ⟨fun i => finiteTail (n-i) i, ?_⟩
    intro i hi
    have hn : n-i = (n-(i+1))+1 := by omega
    change (finiteTail (n-i) i : ℝ) * ((a i : ℝ) + (finiteTail (n-(i+1)) (i+1) : ℝ)) = 1
    rw [hn]
    have hz := (finiteTail (n-(i+1)) (i+1)).property.1
    have ha := a_two i
    exact div_mul_cancel₀ _ (by linarith)
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
    (fun _ _ h i hi => h i (by omega)) nonemptyC (closedC 0).isCompact closedC
  refine ⟨fun i => y i, fun i => ?_⟩
  have he := (Set.mem_iInter.mp hy (i+1)) i (by omega)
  have hn := (y (i+1)).property.1
  have ha := a_two i
  have hp : 0 < (a i : ℝ) + (y (i+1) : ℝ) := by linarith
  have hrec := (eq_div_iff hp.ne').mpr he
  refine ⟨?_, ?_, hrec⟩
  · change 0 < (y i : ℝ)
    rw [hrec]
    positivity
  · change (y i : ℝ) < 1
    rw [hrec]
    exact (div_lt_one hp).mpr (by linarith)

private theorem eval_tails (b : ℕ → ℕ) (x : ℕ → ℝ)
    (hx : ∀ i, x i = 1 / ((b i : ℝ) + x (i+1))) (n : ℕ)
    (hprefix : ∀ j < n, a j = b j) :
    (pref n).f (x n) = (∑ i ∈ range n, x i) + x n := by
  induction n with
  | zero => simp [pref, start]
  | succ n ih =>
    rw [eval_succ, hprefix n (by omega), ← hx n, ih (fun j hj => hprefix j (by omega)),
      sum_range_succ]
    ring

private theorem valid_and_diverges : Valid a ∧ Tendsto (fun i => (a i : ℝ)) atTop atTop := by
  obtain ⟨x, hx⟩ := tails_exist
  have hxpos (n : ℕ) := (hx n).1
  have hxlt (n : ℕ) := (hx n).2.1
  have hxrec (n : ℕ) := (hx n).2.2
  have heval (n : ℕ) := eval_tails a x hxrec n (fun _ _ => rfl)
  -- The Lipschitz bound places every partial sum below the prefix value at zero.
  have hbounded (n : ℕ) : ∑ i ∈ range n, x i ≤ 1 := by
    have h := (pref n).lip (s := 0) (t := x n) le_rfl (hxpos n).le
    linarith [heval n, (pref n).small]
  have hsum : Summable x := summable_of_sum_range_le (fun n => (hxpos n).le) hbounded
  have hzero := hsum.tendsto_atTop_zero
  -- The failed predecessor test bounds the missing mass by four times the next tail.
  have hone (n : ℕ) : 1 ≤ (∑ i ∈ range n, x i) + 4 * x n := by
    have ha := a_two n
    have hd : 0 < (a n : ℝ) - 1 := by linarith
    have he : 0 < (a n : ℝ) + x (n+1) := by linarith [hxpos (n+1)]
    have hcmp : 1 / ((a n : ℝ) - 1) ≤ 3 * x n := by
      rw [hxrec n]
      field_simp [hd.ne', he.ne']
      linarith [hxlt (n+1)]
    have h := (pref n).lip (s := 0) (t := 1 / ((a n : ℝ)-1)) le_rfl (by positivity)
    have hle := (pref n).mono (s := 0) (t := x n) le_rfl (hxpos n).le
    have htest : 1 ≤ (pref n).f (1 / ((a n : ℝ) - 1)) := digit_prev (pref n)
    linarith [heval n]
  have heq : ∑' n, x n = 1 := by
    refine le_antisymm (hsum.tsum_le_of_sum_range_le hbounded) ?_
    have hl := hsum.hasSum.tendsto_sum_nat.add (tendsto_const_nhds.mul hzero (a := (4 : ℝ)))
    simpa using ge_of_tendsto' hl hone
  refine ⟨⟨fun i => (digit_spec (pref i)).1, x, heq ▸ hsum.hasSum, hx⟩, ?_⟩
  apply tendsto_atTop.2
  intro k
  let K := max k 0 + 2
  have hK : 0 < K := by dsimp [K]; linarith [le_max_right k 0]
  filter_upwards [(tendsto_order.1 hzero).2 (1/K) (by positivity)] with i hi
  have hp : 0 < (a i : ℝ) + x (i+1) := by linarith [a_two i, hxpos (i+1)]
  rw [hxrec i] at hi
  have hlt := (div_lt_div_iff₀ hp hK).mp hi
  dsimp [K] at hlt
  linarith [le_max_left k 0, hxlt (i+1)]

private theorem minimal_digit (b : ℕ → ℕ) (hb : Valid b) (n : ℕ)
    (hprefix : ∀ j < n, a j = b j) : a n ≤ b n := by
  obtain ⟨hbpos, x, hsum, hx⟩ := hb
  have heval := eval_tails b x (fun i => (hx i).2.2) n hprefix
  have hpos : (0 : ℝ) < b n := by exact_mod_cast hbpos n
  have hb1 : (1 : ℝ) ≤ b n := by exact_mod_cast hbpos n
  have hxpos := (hx (n+1)).1
  have hrec := (hx n).2.2
  have hupper : x n ≤ 1 / (b n : ℝ) := by
    rw [hrec]
    exact one_div_le_one_div_of_le hpos (by linarith)
  have hgap := recip_gap (a := (b n : ℝ)) (s := 0) (t := x (n+1)) hb1 le_rfl hxpos.le
  rw [add_zero, ← hrec, sub_zero] at hgap
  have h := (pref n).lip (hx n).1.le hupper
  have hs : ∑ i ∈ range (n+3), x i ≤ 1 := by
    rw [← hsum.tsum_eq]
    exact hsum.summable.sum_le_tsum _ (fun i _ => (hx i).1.le)
  simp only [sum_range_succ] at hs
  apply digit_min _ (hbpos n)
  linarith [(hx (n+2)).1]

private theorem earliest (b : ℕ → ℕ) (hb : Valid b) : a = b ∨ Earlier a b := by
  classical
  by_cases h : ∃ i, a i ≠ b i
  · right
    let n := Nat.find h
    have hn : a n ≠ b n := Nat.find_spec h
    have hpre : ∀ j < n, a j = b j := by
      intro j hj
      by_contra hne
      exact (not_le.mpr hj) (Nat.find_min' h hne)
    exact ⟨n, hpre, lt_of_le_of_ne (minimal_digit b hb n hpre) hn⟩
  · left
    exact funext (fun i => by_contra (fun hne => h ⟨i, hne⟩))

private noncomputable def rationalPrefix (n : ℕ) : ℚ → ℚ := Nat.rec (motive := fun _ => ℚ → ℚ) id
  (fun j H t => t + H (1 / ((a j : ℚ) + t))) n

private theorem cast_prefix (n : ℕ) (q : ℚ) :
    ((rationalPrefix n q : ℚ) : ℝ) = (pref n).f (q : ℝ) := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    change ((q + rationalPrefix n (1 / ((a n : ℚ) + q)) : ℚ) : ℝ) = _
    rw [Rat.cast_add, ih, eval_succ]
    push_cast
    rfl

end GreedyTails

open GreedyTails in
theorem OMA.solution : OMA.R_oeis_a081086_R1.H1 := by
  obtain ⟨hvalid, hdiv⟩ := valid_and_diverges
  refine ⟨a, hvalid, earliest, hdiv, fun n => ?_⟩
  change 2 ≤ a n ∧ rationalPrefix (n+1) 0 < 1 ∧
    1 ≤ rationalPrefix n (1 / ((a n : ℚ)-1)) ∧
    a n * a n - a n ≤ a (n+1) ∧ (a (n+1) : ℚ) * (1 - rationalPrefix (n+1) 0) ≤ 2
  refine ⟨digit_two _, ?_, ?_, growth _, ?_⟩
  · have h := (pref (n+1)).small
    exact_mod_cast (show ((rationalPrefix (n+1) 0 : ℚ) : ℝ) < 1 by
      simpa [cast_prefix] using h)
  · have h : 1 ≤ (pref n).f (1 / ((a n : ℝ) - 1)) := digit_prev _
    exact_mod_cast (show (1 : ℝ) ≤ (rationalPrefix n (1 / ((a n : ℚ) - 1)) : ℝ) by
      simpa [cast_prefix] using h)
  · have h : (a (n+1) : ℝ) * (1 - (pref (n+1)).f 0) ≤ 2 := deficit _
    exact_mod_cast (show (a (n+1) : ℝ) * (1 - (rationalPrefix (n+1) 0 : ℝ)) ≤ 2 by
      simpa [cast_prefix] using h)
