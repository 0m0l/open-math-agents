import OMAStatements.S_oeis_a262922
import Mathlib.Tactic.FieldSimp

-- Reduction oeis-a262922.R2 of A262922: a(1)=1; for n>1, a(n) = a(n-1) + n + 2 if a(n-1) and n are coprime, otherwise a(n) = a(n-1)/gcd(a(n-1),n).
-- Credit: @Takagi-Masao
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace A262922

/-- An unbounded affine divisor of an affine expression forces the two
expressions to be proportional. -/
theorem affine_dvd_implies_proportional {a b c d N : ℕ} (hb : 0 < b)
    (h : ∀ k ≥ N, a + k * b ∣ c + k * d) : b * c = d * a := by
  let determinant := (b : ℤ) * c - (d : ℤ) * a
  let k := N + determinant.natAbs + 1
  have hk : N ≤ k := by dsimp [k]; omega
  have hcast : ((a : ℤ) + k * b) ∣ (c : ℤ) + k * d := by
    exact_mod_cast h k hk
  have hleft : ((a : ℤ) + k * b) ∣ determinant := by
    have h₁ := dvd_mul_of_dvd_right hcast (b : ℤ)
    have h₂ := dvd_mul_right ((a : ℤ) + k * b) (d : ℤ)
    have hdet : (b : ℤ) * ((c : ℤ) + k * d) - ((a : ℤ) + k * b) * d = determinant := by
      unfold determinant
      ring
    rw [← hdet]
    exact h₁.sub h₂
  have hnat : a + k * b ∣ determinant.natAbs := by
    have hdvd := Int.natAbs_dvd_natAbs.mpr hleft
    rw [show (a : ℤ) + k * b = ((a + k * b : ℕ) : ℤ) by push_cast; rfl] at hdvd
    simpa only [Int.natAbs_natCast] using hdvd
  by_contra hne
  have hd : determinant ≠ 0 := by
    intro hz
    exact hne (by exact_mod_cast sub_eq_zero.mp hz)
  have hlarge : determinant.natAbs < a + k * b := by
    have hmul := Nat.le_mul_of_pos_right k hb
    dsimp [k] at *
    omega
  exact (not_le_of_gt hlarge) (Nat.le_of_dvd (Int.natAbs_pos.mpr hd) hnat)


/-- Two adjacent affine lanes either have a fixed gcd everywhere or the
input is proportional to the target time and the output is constant. -/
theorem affine_lane_gcd_or_reset {a b c d n T R : ℕ}
    (hc : 0 < c) (hn : 0 < n)
    (hstep : ∀ k : ℕ, c + k * d =
      if (a + k * b).gcd (n + k * T) = 1
      then (a + k * b) + (n + k * T) + R
      else (a + k * b) / (a + k * b).gcd (n + k * T)) :
    (∃ g, ∀ k, (a + k * b).gcd (n + k * T) = g) ∨
    (0 < b ∧ d = 0 ∧ T * a = b * n) := by
  let g (k : ℕ) := (a + k * b).gcd (n + k * T)
  have gpos (k : ℕ) : 0 < g k := Nat.gcd_pos_of_pos_right _ (by omega)
  have divide (k : ℕ) (hk : g k ≠ 1) : a + k * b = (c + k * d) * g k := by
    have he := hstep k
    change c + k * d = if g k = 1 then _ else _ at he
    rw [if_neg hk] at he
    rw [he, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
  by_cases hadd : d = b + T ∧ c = a + n + R
  · left
    refine ⟨1, fun k => ?_⟩
    by_contra hk
    have hg := gpos k
    have hmul := divide k hk
    have hle := Nat.le_mul_of_pos_right (c + k * d) hg
    obtain ⟨hd, hca⟩ := hadd
    nlinarith
  have add_unique (i j : ℕ) (hi : g i = 1) (hj : g j = 1) : i = j := by
    have add_eq (k : ℕ) (hk : g k = 1) :
        c + k * d = (a + k * b) + (n + k * T) + R := by
      have he := hstep k
      change c + k * d = if g k = 1 then _ else _ at he
      rwa [if_pos hk] at he
    have h₁ := add_eq i hi
    have h₂ := add_eq j hj
    have hmul : ((i : ℤ) - j) * ((d : ℤ) - b - T) = 0 := by
      zify at h₁ h₂
      linear_combination h₁ - h₂
    rcases mul_eq_zero.mp hmul with hz | hz
    · omega
    · have hd : d = b + T := by omega
      exact (hadd ⟨hd, by rw [hd] at h₁; nlinarith⟩).elim
  obtain ⟨N, hN⟩ : ∃ N, ∀ k ≥ N, g k ≠ 1 := by
    by_cases ha : ∃ i, g i = 1
    · obtain ⟨i, hi⟩ := ha
      exact ⟨i + 1, fun k hk h => by have := add_unique i k hi h; omega⟩
    · exact ⟨0, fun k _ h => ha ⟨k, h⟩⟩
  by_cases hd : 0 < d
  · have hdet : d * a = b * c := affine_dvd_implies_proportional hd (N := N)
      (fun k hk => ⟨g k, divide k (hN k hk)⟩)
    have hgN := gpos N
    have hNne := hN N le_rfl
    have hNmul := divide N hNne
    have hcancel : (c + N * d) * (d * g N) = (c + N * d) * b := by
      linear_combination d * hNmul.symm + hdet
    have hfactor : d * g N = b := Nat.eq_of_mul_eq_mul_left (by omega) hcancel
    have hbase : a = c * g N := by
      rw [← hfactor] at hNmul
      nlinarith only [hNmul]
    left
    refine ⟨g N, fun k => ?_⟩
    have hx : a + k * b = (c + k * d) * g N := by rw [hbase, ← hfactor]; ring
    have hk : g k ≠ 1 := by
      intro hg
      have hr := hstep k
      change c + k * d = if g k = 1 then _ else _ at hr
      rw [if_pos hg] at hr
      have hle := Nat.le_mul_of_pos_right (c + k * d) hgN
      omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) ((divide k hk).symm.trans hx)
  · have hd0 : d = 0 := by omega
    by_cases hb : 0 < b
    · right
      refine ⟨hb, hd0, ?_⟩
      have hdiv (k : ℕ) (hk : N ≤ k) : a + k * b ∣ c * n + k * (c * T) := by
        have he := divide k (hN k hk)
        simp only [hd0, mul_zero, add_zero] at he
        rw [he, show c * n + k * (c * T) = c * (n + k * T) by ring]
        exact Nat.mul_dvd_mul_left c (Nat.gcd_dvd_right _ _)
      have hz := affine_dvd_implies_proportional hb hdiv
      have hcancel : c * (T * a) = c * (b * n) := by linear_combination -hz
      exact Nat.eq_of_mul_eq_mul_left hc hcancel
    · have hb0 : b = 0 := by omega
      left
      refine ⟨g N, fun k => ?_⟩
      have hx : a = c * g N := by
        simpa [hb0, hd0] using divide N (hN N le_rfl)
      have hk : g k ≠ 1 := by
        intro hg
        have hr := hstep k
        change c + k * d = if g k = 1 then _ else _ at hr
        rw [if_pos hg, hb0, hd0] at hr
        have hle := Nat.le_mul_of_pos_right c (gpos N)
        omega
      have hh : a = c * g k := by simpa [hb0, hd0] using divide k hk
      exact Nat.eq_of_mul_eq_mul_left hc (hh.symm.trans hx)


private theorem two_trailing_divisions {n p q d e s : ℕ}
    (hn : 2 ≤ n) (hd : 2 ≤ d) (he : 2 ≤ e)
    (hprev : d ∣ n - 2) (hlast : e ∣ n - 1)
    (hp : p = q * d * e) (hs : 0 < s) (hs' : s ≤ 2)
    (hval : p ∣ s * n) : False := by
  have hd' : d ∣ s * n := (show d ∣ p by
    rw [hp]
    exact dvd_mul_of_dvd_left (dvd_mul_left d q) e).trans hval
  have he' : e ∣ s * n := (show e ∣ p by rw [hp]; exact dvd_mul_left e _).trans hval
  have hes : e ∣ s := by
    have h := Nat.dvd_sub he' (dvd_mul_of_dvd_left hlast s : e ∣ (n - 1) * s)
    rwa [Nat.mul_comm (n - 1), ← Nat.mul_sub, show n - (n - 1) = 1 by omega,
      Nat.mul_one] at h
  have hse : s = 2 ∧ e = 2 := by
    have := Nat.le_of_dvd hs hes
    omega
  obtain ⟨rfl, rfl⟩ := hse
  have h4 : d ∣ 4 := by
    have h := Nat.dvd_sub hd' (dvd_mul_of_dvd_left hprev 2 : d ∣ (n - 2) * 2)
    rwa [Nat.mul_comm (n - 2), ← Nat.mul_sub, show n - (n - 2) = 2 by omega] at h
  have hcases : d = 2 ∨ d = 4 := by
    have := Nat.le_of_dvd (by decide : 0 < 4) h4
    have hne : d ≠ 3 := by
      rintro rfl
      exact (by decide : ¬ (3 : ℕ) ∣ 4) h4
    omega
  have h2 : 2 ∣ n - 2 := by
    rcases hcases with rfl | rfl
    · exact hprev
    · exact (by decide : 2 ∣ 4).trans hprev
  omega

/-- A block of ordinary steps ending in a proportional input needs at least
`R + 2` ordinary steps. The two resets are separated by one extra step. -/
theorem ordinary_steps_between_resets {R L n c : ℕ} (hR : 3 ≤ R)
    (hn : L ≤ n) (hc : 0 < c)
    (p s : ℕ → ℕ) (b : ℕ → ℤ)
    (hp : p 0 = 1) (hs : s 0 = 0) (hb : b 0 = c)
    (hstep : ∀ i < L,
      (p (i + 1) = p i ∧ s (i + 1) = s i + p i ∧
        b (i + 1) = b i + (p i : ℤ) * ((R : ℤ) - L + i)) ∨
      ∃ d : ℕ, 2 ≤ d ∧ d ∣ n - L + i ∧ p (i + 1) = p i * d ∧
        s (i + 1) = s i ∧ b (i + 1) = b i)
    (hz : b L = 0) (hsL : 0 < s L) (hval : p L ∣ s L * n) :
    R + 2 ≤ L := by
  have pos : ∀ i ≤ L, 0 < p i := by
    intro i
    induction i with
    | zero => simp [hp]
    | succ i ih =>
      intro hi
      rcases hstep i (by omega) with ⟨h, _, _⟩ | ⟨d, hd, _, h, _, _⟩
      · exact h ▸ ih (by omega)
      · rw [h]
        exact Nat.mul_pos (ih (by omega)) (by omega)
  have mono (i : ℕ) (hi : i < L) (hRi : L ≤ R + i) : b i ≤ b (i + 1) := by
    rcases hstep i hi with ⟨_, _, h⟩ | ⟨d, _, _, _, _, h⟩
    · rw [h]
      have hnonneg : 0 ≤ (R : ℤ) - L + i := by omega
      have hmul := mul_nonneg (show (0 : ℤ) ≤ p i by positivity) hnonneg
      linarith
    · rw [h]
  have mono_to_end (i : ℕ) (hi : i ≤ L) (hRi : L ≤ R + i) : b i ≤ b L := by
    obtain ⟨k, hk⟩ : ∃ k, i + k = L := ⟨L - i, by omega⟩
    have aux (j : ℕ) (hj : j ≤ k) : b i ≤ b (i + j) := by
      induction j with
      | zero => simp
      | succ j ih =>
        exact (ih (by omega)).trans (by
          simpa [Nat.add_assoc] using mono (i + j) (by omega) (by omega))
    simpa [hk] using aux k le_rfl
  by_contra! hbound
  have hLR : L = R + 1 := by
    by_contra h
    have h0 := mono_to_end 0 (by omega) (by omega)
    omega
  have first : p 1 = 1 ∧ s 1 = 1 ∧ b 1 = 0 := by
    have h1 := mono_to_end 1 (by omega) (by omega)
    rcases hstep 0 (by omega) with ⟨hp', hs', hb'⟩ | ⟨d, _, _, _, _, hb'⟩
    · simp only [hp, hs, hb, Nat.cast_one, Nat.cast_zero, add_zero, one_mul,
        zero_add] at hp' hs' hb'
      refine ⟨hp', hs', ?_⟩
      omega
    · simp only [Nat.zero_add, hb] at hb'
      omega
  have htail (i : ℕ) (hi : 2 ≤ i) (hiL : i < L) :
      ∃ d : ℕ, 2 ≤ d ∧ d ∣ n - L + i ∧ p (i + 1) = p i * d ∧
        s (i + 1) = s i ∧ b (i + 1) = b i := by
    have h0 : 0 ≤ b i := by
      have aux (j : ℕ) (hj : 1 + j ≤ L) : 0 ≤ b (1 + j) := by
        induction j with
        | zero => simp [first.2.2]
        | succ j ih =>
          exact (ih (by omega)).trans (by
            simpa [Nat.add_assoc] using mono (1 + j) (by omega) (by omega))
      simpa [show 1 + (i - 1) = i by omega] using aux (i - 1) (by omega)
    have hend := mono_to_end (i + 1) (by omega) (by omega)
    rcases hstep i hiL with ⟨_, _, hb'⟩ | hd
    · have hmul : 0 < (p i : ℤ) * ((R : ℤ) - L + i) := by
        apply mul_pos
        · exact_mod_cast pos i (by omega)
        · omega
      omega
    · exact hd
  have hs2 : s 2 ≤ 2 := by
    rcases hstep 1 (by omega) with ⟨_, h, _⟩ | ⟨_, _, _, _, h, _⟩
    · exact le_of_eq (by simpa [first.1, first.2.1] using h)
    · rw [h, first.2.1]
      decide
  have sbound : ∀ i, 2 ≤ i → i ≤ L → s i ≤ 2 := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      intro hi hiL
      by_cases h : i = 1
      · simpa [h] using hs2
      · obtain ⟨_, _, _, _, he, _⟩ := htail i (by omega) (by omega)
        exact he ▸ ih (by omega) (by omega)
  obtain ⟨d, hd, htd, hpd, _, _⟩ := htail (L - 2) (by omega) (by omega)
  obtain ⟨e, he, hte, hpe, _, _⟩ := htail (L - 1) (by omega) (by omega)
  rw [show L - 2 + 1 = L - 1 by omega] at hpd
  rw [show L - 1 + 1 = L by omega, hpd] at hpe
  rw [show n - L + (L - 2) = n - 2 by omega] at htd
  rw [show n - L + (L - 1) = n - 1 by omega] at hte
  exact two_trailing_divisions (by omega) hd he htd hte hpe hsL
    (sbound L (by omega) le_rfl) hval


/-- The incoming value at offset zero is constant across the progression.
The gcds of the intervening steps are fixed across the same progression.
The terminal input is proportional to its target time. -/
theorem affine_reset_spacing {R n T L c S D : ℕ}
    (hR : 3 ≤ R) (hn : L < n) (hT : 0 < T) (hc : 0 < c)
    (hS : 0 < S) (hD : 0 < D) (a : ℕ → ℕ → ℕ) (d : ℕ → ℕ)
    (hstart : ∀ k, a k 0 = c)
    (hgcd : ∀ i < L, ∀ k, (a k i).gcd (n + k * T - L + i) = d i)
    (hstep : ∀ i < L, ∀ k, a k (i + 1) = if d i = 1 then
      a k i + (n + k * T - L + i) + R else a k i / d i)
    (hreset : ∀ k, D * a k L = S * (n + k * T)) :
    R + 2 ≤ L ∧ ∃ i j, i < j ∧ j < L ∧ d i = 1 ∧ d j = 1 := by
  let p : ℕ → ℕ := fun i => ∏ j ∈ Finset.range i, d j
  let s : ℕ → ℕ := fun i =>
    ∑ j ∈ Finset.range i, if d j = 1 then p j else 0
  let b : ℕ → ℤ := fun i =>
    c + ∑ j ∈ Finset.range i, if d j = 1 then (p j : ℤ) * ((R : ℤ) - L + j) else 0
  have p_step (i : ℕ) : p (i + 1) = p i * d i := Finset.prod_range_succ d i
  have s_step (i : ℕ) : s (i + 1) = s i + (if d i = 1 then p i else 0) :=
    Finset.sum_range_succ _ i
  have b_step (i : ℕ) : b (i + 1) = b i +
      (if d i = 1 then (p i : ℤ) * ((R : ℤ) - L + i) else 0) := by
    dsimp only [b]
    rw [Finset.sum_range_succ, add_assoc]
  have p0 : p 0 = 1 := by simp [p]
  have s0 : s 0 = 0 := by simp [s]
  have b0 : b 0 = c := by simp [b]
  have coeff (k : ℕ) : ∀ i ≤ L,
      (p i : ℤ) * a k i = (s i : ℤ) * (n + k * T) + b i := by
    intro i
    induction i with
    | zero => simp [p0, s0, b0, hstart k]
    | succ i ih =>
      intro hi
      have ih' := ih (by omega)
      have hg := hgcd i (by omega) k
      have hseq := hstep i (by omega) k
      rw [p_step, s_step, b_step]
      by_cases hd : d i = 1
      · rw [if_pos hd] at hseq
        simp only [hd, mul_one, if_true]
        rw [hseq]
        push_cast [Nat.cast_sub (show L ≤ n + k * T by omega)] at ih' ⊢
        linear_combination ih'
      · rw [if_neg hd] at hseq
        have hdvd : d i ∣ a k i := by
          rw [← hg]
          exact Nat.gcd_dvd_left _ _
        have hmul : d i * a k (i + 1) = a k i := by
          rw [hseq, Nat.mul_div_cancel' hdvd]
        simp only [if_neg hd, add_zero]
        push_cast
        rw [mul_assoc, ← Nat.cast_mul, hmul, ih']
  have cross (k : ℕ) : ((D : ℤ) * s L - (p L : ℤ) * S) * (n + k * T) + D * b L = 0 := by
    have h₁ := coeff k L le_rfl
    have h₂ : (D : ℤ) * a k L = (S : ℤ) * (n + k * T) := by
      exact_mod_cast hreset k
    linear_combination (p L : ℤ) * h₂ - (D : ℤ) * h₁
  have heq : (D : ℤ) * s L = (p L : ℤ) * S := by
    have hdiff : ((D : ℤ) * s L - (p L : ℤ) * S) * T = 0 := by
      linear_combination cross 1 - cross 0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (by exact_mod_cast hT.ne'))
  have hbL : b L = 0 := by
    have h := cross 0
    simp only [heq, sub_self, zero_mul, zero_add] at h
    exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hD.ne')
  have dpos (i : ℕ) (hi : i < L) : 0 < d i := by
    rw [← hgcd i hi 0]
    exact Nat.gcd_pos_of_pos_right _ (by omega)
  have hpL : 0 < p L := Finset.prod_pos (fun j hj => dpos j (Finset.mem_range.mp hj))
  have hsL : 0 < s L := by
    have hpos : 0 < p L * S := Nat.mul_pos hpL hS
    have hmul : D * s L = p L * S := by exact_mod_cast heq
    rw [← hmul] at hpos
    exact Nat.pos_of_ne_zero (by intro he; simp [he] at hpos)
  have hdvd : p L ∣ s L * n := by
    have h := coeff 0 L le_rfl
    simp only [hbL, Nat.cast_zero, zero_mul, add_zero] at h
    exact ⟨a 0 L, by exact_mod_cast h.symm⟩
  have dvd_time (i : ℕ) (hi : i < L) : d i ∣ n - L + i := by
    have hg := hgcd i hi 0
    simp only [zero_mul, add_zero] at hg
    rw [← hg]
    exact Nat.gcd_dvd_right _ _
  have hspacing : R + 2 ≤ L := by
    refine ordinary_steps_between_resets hR hn.le hc p s b p0 s0 b0 ?_ hbL hsL hdvd
    intro i hi
    by_cases hd : d i = 1
    · exact Or.inl ⟨by simp [p_step, hd], by simp [s_step, hd], by simp [b_step, hd]⟩
    · have hpos := dpos i hi
      exact Or.inr ⟨d i, by omega, dvd_time i hi, p_step i,
        by simp [s_step, hd], by simp [b_step, hd]⟩
  refine ⟨hspacing, ?_⟩
  obtain ⟨j, hj, hjadd⟩ : ∃ j < L, d j = 1 := by
    by_contra! h
    have hz : s L = 0 := by
      exact Finset.sum_eq_zero (fun i hi => if_neg (h i (Finset.mem_range.mp hi)))
    omega
  by_contra! h
  have unique_add (i : ℕ) (hi : i ∈ Finset.range L) (hne : i ≠ j) : d i ≠ 1 := by
    have hi' := Finset.mem_range.mp hi
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact fun hadd => h i j hlt hj hadd hjadd
    · exact h j i hgt hi' hjadd
  have hs_one : s L = p j := by
    dsimp only [s]
    rw [Finset.sum_eq_single j (fun i hi hne => if_neg (unique_add i hi hne))
      (fun hmem => (hmem (Finset.mem_range.mpr hj)).elim), if_pos hjadd]
  have hb_one : b L = c + (p j : ℤ) * ((R : ℤ) - L + j) := by
    dsimp only [b]
    rw [Finset.sum_eq_single j (fun i hi hne => if_neg (unique_add i hi hne))
      (fun hmem => (hmem (Finset.mem_range.mpr hj)).elim), if_pos hjadd]
  have hjlast : j < L - 1 := by
    by_contra! hlast
    have hnonneg : 0 ≤ (R : ℤ) - L + j := by omega
    have hm := mul_nonneg (show (0 : ℤ) ≤ p j by positivity) hnonneg
    omega
  have hlast_mem : L - 1 ∈ Finset.range L := by
    apply Finset.mem_range.mpr
    omega
  have hlast_ne := unique_add (L - 1) hlast_mem (by omega)
  have hlast_pos := dpos (L - 1) (Finset.mem_range.mp hlast_mem)
  have hprefix : p j ∣ p (L - 1) := by
    dsimp only [p]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_mono (by omega))
  have hprod : p j * d (L - 1) ∣ p L := by
    rw [← show L - 1 + 1 = L by omega, p_step]
    exact Nat.mul_dvd_mul_right hprefix _
  have hlast_dvd : d (L - 1) ∣ n :=
    Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < p j)
      (hprod.trans (hs_one ▸ hdvd))
  have hlast_time := dvd_time (L - 1) (Finset.mem_range.mp hlast_mem)
  rw [show n - L + (L - 1) = n - 1 by omega] at hlast_time
  have contradiction := Nat.dvd_sub hlast_dvd hlast_time
  rw [show n - (n - 1) = 1 by omega] at contradiction
  exact hlast_ne (Nat.dvd_one.mp contradiction)


/-- If no variable-gcd step occurs between two proportional resets, the
reset inputs are separated by at least `R + 3` indices. At least two of
the intervening steps are additions. Here `q` is the output index of the
first reset, and `q + L` is the input index of the second reset. -/
theorem sequence_reset_spacing {R u q T L c S D : ℕ}
    (hR : 3 ≤ R) (hT : 0 < T) (hc : 0 < c) (hS : 0 < S) (hD : 0 < D)
    (d : ℕ → ℕ)
    (hstart : ∀ k, OMA.S_oeis_a262922.sequence R u (q + k * T) = c)
    (hgcd : ∀ i < L, ∀ k,
      (OMA.S_oeis_a262922.sequence R u (q + k * T + i)).gcd (q + k * T + i + 2) = d i)
    (hreset : ∀ k, D * OMA.S_oeis_a262922.sequence R u (q + k * T + L) =
      S * (q + k * T + L + 2)) :
    R + 3 ≤ L + 1 ∧ ∃ i j, i < j ∧ j < L ∧ d i = 1 ∧ d j = 1 := by
  let a (k i : ℕ) := OMA.S_oeis_a262922.sequence R u (q + k * T + i)
  let n := q + L + 2
  have htime (k i : ℕ) : n + k * T - L + i = q + k * T + i + 2 := by
    dsimp [n]
    omega
  have hstart' (k : ℕ) : a k 0 = c := by simpa [a] using hstart k
  have hgcd' (i : ℕ) (hi : i < L) (k : ℕ) : (a k i).gcd (n + k * T - L + i) = d i := by
    rw [htime]
    exact hgcd i hi k
  have hstep (i : ℕ) (hi : i < L) (k : ℕ) : a k (i + 1) =
      if d i = 1 then a k i + (n + k * T - L + i) + R else a k i / d i := by
    rw [htime]
    dsimp only [a]
    rw [show q + k * T + (i + 1) = (q + k * T + i) + 1 by omega,
      OMA.S_oeis_a262922.sequence]
    simp only [hgcd i hi k]
  have hreset' (k : ℕ) : D * a k L = S * (n + k * T) := by
    have hindex : n + k * T = q + k * T + L + 2 := by dsimp [n]; omega
    rw [hindex]
    exact hreset k
  obtain ⟨hbound, hadd⟩ :=
    affine_reset_spacing hR (show L < n by dsimp [n]; omega) hT hc hS hD a d
      hstart' hgcd' hstep hreset'
  exact ⟨by omega, hadd⟩


theorem affine_of_second_differences {a : ℕ → ℕ} {T N x : ℕ}
    (h : ∀ n ≥ N, a (n + 2 * T) + a n = 2 * a (n + T)) (hx : N ≤ x) :
    ∀ k : ℕ, a (x + k * T) = a x + k * (a (x + T) - a x) := by
  have iter (k : ℕ) :
      (a (x + k * T) : ℤ) = a x + (k : ℤ) * ((a (x + T) : ℤ) - a x) := by
    induction k using Nat.twoStepInduction with
    | zero => simp
    | one => simp
    | more k hk hk1 =>
      have he := h (x + k * T) (by omega)
      rw [show x + k * T + T = x + (k + 1) * T by ring,
        show x + k * T + 2 * T = x + (k + 2) * T by ring] at he
      zify at he
      push_cast at hk1 ⊢
      linarith
  have hmono : a x ≤ a (x + T) := by
    by_contra! hlt
    have hneg : (a (x + T) : ℤ) - a x ≤ -1 := by omega
    have hmul := mul_le_mul_of_nonneg_left hneg (show 0 ≤ (a x + 1 : ℤ) by positivity)
    have hk := iter (a x + 1)
    push_cast at hk
    have hpos : (0 : ℤ) ≤ a (x + (a x + 1) * T) := by positivity
    linarith
  intro k
  have hk := iter k
  rw [← Nat.cast_sub hmono] at hk
  exact_mod_cast hk

/-- Between consecutive resets the initial lane is constant, each
intermediate gcd is fixed, and the terminal lane is proportional. -/
theorem quasiperiodic_reset_segment {R u T N x y : ℕ}
    (hu : 0 < u) (hx : N ≤ x) (hxy : x < y)
    (hqp : ∀ n ≥ N, OMA.S_oeis_a262922.sequence R u (n + 2 * T) +
      OMA.S_oeis_a262922.sequence R u n = 2 * OMA.S_oeis_a262922.sequence R u (n + T)) :
    let a := OMA.S_oeis_a262922.sequence R u
    let slope (z : ℕ) := a (z + T) - a z
    (0 < slope x ∧ slope (x + 1) = 0) →
    (0 < slope y ∧ slope (y + 1) = 0) →
    (∀ z, x < z → z < y → ¬ (0 < slope z ∧ slope (z + 1) = 0)) →
    let L := y - (x + 1)
    ∃ c S : ℕ, 0 < c ∧ 0 < S ∧
      (∀ k, a (x + 1 + k * T) = c) ∧
      (∀ i < L, ∀ k,
        (a (x + 1 + k * T + i)).gcd (x + 1 + k * T + i + 2) =
          (a (x + 1 + i)).gcd (x + 1 + i + 2)) ∧
      (∀ k, T * a (x + 1 + k * T + L) = S * (x + 1 + k * T + L + 2)) := by
  let a := OMA.S_oeis_a262922.sequence R u
  let slope (z : ℕ) := a (z + T) - a z
  change (0 < slope x ∧ slope (x + 1) = 0) →
    (0 < slope y ∧ slope (y + 1) = 0) →
    (∀ z, x < z → z < y → ¬ (0 < slope z ∧ slope (z + 1) = 0)) → _
  intro hfirst hlast hbetween
  have positive (z : ℕ) : 0 < a z := by
    induction z with
    | zero => exact hu
    | succ z ih =>
      change 0 < OMA.S_oeis_a262922.sequence R u (z + 1)
      rw [OMA.S_oeis_a262922.sequence]
      split
      · omega
      · exact Nat.div_pos (Nat.le_of_dvd ih (Nat.gcd_dvd_left _ _))
          (Nat.gcd_pos_of_pos_right _ (by omega))
  have lane (z : ℕ) (hz : N ≤ z) (k : ℕ) : a (z + k * T) = a z + k * slope z :=
    affine_of_second_differences hqp hz k
  have step (z : ℕ) (hz : N ≤ z) (k : ℕ) :
      let A := a z + k * slope z
      let g := A.gcd (z + 2 + k * T)
      a (z + 1) + k * slope (z + 1) =
        if g = 1 then A + (z + 2 + k * T) + R else A / g := by
    simp only
    rw [← lane z hz k, ← lane (z + 1) (by omega) k]
    rw [show z + 1 + k * T = z + k * T + 1 by omega,
      show z + 2 + k * T = z + k * T + 2 by omega]
    exact OMA.S_oeis_a262922.sequence.eq_2 R u _
  have classify (z : ℕ) (hz : N ≤ z) :
      (∃ g, ∀ k, (a (z + k * T)).gcd (z + k * T + 2) = g) ∨
      (0 < slope z ∧ slope (z + 1) = 0 ∧ T * a z = slope z * (z + 2)) := by
    have h := affine_lane_gcd_or_reset (T := T) (positive (z + 1))
      (show 0 < z + 2 by omega) (step z hz)
    simpa only [lane z hz, show ∀ k : ℕ, z + k * T + 2 = z + 2 + k * T by
      intro k; omega] using h
  have proportional : T * a y = slope y * (y + 2) := by
    rcases classify y (by omega) with ⟨g, hg⟩ | h
    · have hg' (k : ℕ) : (a y + k * slope y).gcd (y + 2 + k * T) = g := by
        simpa only [lane y (by omega), show y + k * T + 2 = y + 2 + k * T by omega] using hg k
      have eqn (k : ℕ) :
          a (y + 1) = if g = 1 then a y + k * slope y + (y + 2 + k * T) + R
            else (a y + k * slope y) / g := by
        simpa only [hg' k, hlast.2, mul_zero, add_zero] using step y (by omega) k
      by_cases hg1 : g = 1
      · have h0 := eqn 0
        have h1 := eqn 1
        simp [hg1] at h0 h1
        omega
      · have product (k : ℕ) : a (y + 1) * g = a y + k * slope y := by
          have h := eqn k
          rw [if_neg hg1] at h
          have hdvd : g ∣ a y + k * slope y := hg' k ▸ Nat.gcd_dvd_left _ _
          rw [h, Nat.div_mul_cancel hdvd]
        have h0 := product 0
        have h1 := product 1
        simp at h0 h1
        omega
    · exact h.2.2
  let L := y - (x + 1)
  have hindex : x + 1 + L = y := by dsimp [L]; omega
  let d (i : ℕ) := (a (x + 1 + i)).gcd (x + 1 + i + 2)
  have hfixed (i : ℕ) (hi : i < L) (k : ℕ) :
      (a (x + 1 + k * T + i)).gcd (x + 1 + k * T + i + 2) = d i := by
    rcases classify (x + 1 + i) (by omega) with ⟨g, hg⟩ | h
    · have h0 : d i = g := by simpa [d] using hg 0
      rw [h0, show x + 1 + k * T + i = x + 1 + i + k * T by omega]
      exact hg k
    · exact (hbetween (x + 1 + i) (by omega) (by omega) ⟨h.1, h.2.1⟩).elim
  have terminal (k : ℕ) : T * a (x + 1 + k * T + L) =
      slope y * (x + 1 + k * T + L + 2) := by
    rw [show x + 1 + k * T + L = y + k * T by omega, lane y (by omega)]
    linear_combination proportional
  have start (k : ℕ) : a (x + 1 + k * T) = a (x + 1) := by
    rw [lane (x + 1) (by omega), hfirst.2, mul_zero, add_zero]
  exact ⟨a (x + 1), slope y, positive (x + 1), hlast.1, start, hfixed, terminal⟩

/-- In an eventually affine tail, a reset is a transition from a positive
slope to a zero slope. Consecutive resets have spacing at least `R + 3`. -/
theorem quasiperiodic_reset_spacing {R u T N x y : ℕ}
    (hR : 3 ≤ R) (hu : 0 < u) (hT : 0 < T) (hx : N ≤ x) (hxy : x < y)
    (hqp : ∀ n ≥ N, OMA.S_oeis_a262922.sequence R u (n + 2 * T) +
      OMA.S_oeis_a262922.sequence R u n = 2 * OMA.S_oeis_a262922.sequence R u (n + T)) :
    let a := OMA.S_oeis_a262922.sequence R u
    let slope (z : ℕ) := a (z + T) - a z
    (0 < slope x ∧ slope (x + 1) = 0) →
    (0 < slope y ∧ slope (y + 1) = 0) →
    (∀ z, x < z → z < y → ¬ (0 < slope z ∧ slope (z + 1) = 0)) →
    R + 3 ≤ y - x := by
  dsimp only
  intro hfirst hlast hbetween
  obtain ⟨c, S, hc, hS, hstart, hfixed, hreset⟩ :=
    quasiperiodic_reset_segment hu hx hxy hqp hfirst hlast hbetween
  have hbound := (sequence_reset_spacing hR hT hc hS hT _ hstart hfixed hreset).1
  omega


/-- A period with a positive-to-zero slope transition is at least
`R + 3`, since the transition must repeat one period later. -/
theorem quasiperiodic_period_ge_of_reset {R u T N x : ℕ}
    (hR : 3 ≤ R) (hu : 0 < u) (hT : 0 < T) (hx : N ≤ x)
    (hqp : ∀ n ≥ N, OMA.S_oeis_a262922.sequence R u (n + 2 * T) +
      OMA.S_oeis_a262922.sequence R u n = 2 * OMA.S_oeis_a262922.sequence R u (n + T)) :
    let a := OMA.S_oeis_a262922.sequence R u
    let slope (z : ℕ) := a (z + T) - a z
    0 < slope x ∧ slope (x + 1) = 0 → R + 3 ≤ T := by
  let a := OMA.S_oeis_a262922.sequence R u
  let slope (z : ℕ) := a (z + T) - a z
  let Reset (z : ℕ) := 0 < slope z ∧ slope (z + 1) = 0
  change Reset x → _
  intro hr
  have hperiod (z : ℕ) (hz : N ≤ z) : slope (z + T) = slope z := by
    have h := hqp z hz
    change a (z + 2 * T) + a z = 2 * a (z + T) at h
    dsimp only [slope]
    rw [show z + T + T = z + 2 * T by omega]
    omega
  have hrepeat : Reset (x + T) := by
    dsimp only [Reset] at hr ⊢
    rw [hperiod x hx, show x + T + 1 = (x + 1) + T by omega, hperiod (x + 1) (by omega)]
    exact hr
  classical
  have hexists : ∃ y, x < y ∧ Reset y := ⟨x + T, by omega, hrepeat⟩
  let y := Nat.find hexists
  have hy : x < y ∧ Reset y := Nat.find_spec hexists
  have hy_le : y ≤ x + T := Nat.find_min' hexists ⟨by omega, hrepeat⟩
  have hbetween (z : ℕ) (hxz : x < z) (hzy : z < y) : ¬ Reset z :=
    fun h => (not_le_of_gt hzy) (Nat.find_min' hexists ⟨hxz, h⟩)
  have h := quasiperiodic_reset_spacing hR hu hT hx hy.1 hqp hr hy.2 hbetween
  omega


end A262922

namespace A262922

open Finset

/-- In the four lags from `12 + 4*q` through `15 + 4*q`,
division every four steps discounts the contribution by at least
`2^(q+3)`. The total possible negative contribution is at most 5.5. -/
theorem reset_lag_discount {blocks : ℕ} (w : ℕ → ℚ)
    (hw : ∀ i, w i ≤ (1 : ℚ) / 2 ^ (i / 4)) :
    (∑ i ∈ range (4 * blocks), (i : ℚ) * w (i + 12)) ≤ 11 / 2 := by
  let F (q : ℕ) : ℚ := (16 * q + 22) / (2 ^ (q + 2))
  let term (i : ℕ) : ℚ := (i : ℚ) * w (i + 12)
  have hblock (q : ℕ) :
      (∑ j ∈ range 4, term (4 * q + j)) ≤ F q - F (q + 1) := by
    have ht (j : ℕ) (hj : j ∈ range 4) :
        term (4 * q + j) ≤ ((4 * q + j : ℕ) : ℚ) * (1 / 2 ^ (q + 3)) := by
      have hdiv : (4 * q + j + 12) / 4 = q + 3 := by
        have := mem_range.mp hj
        omega
      dsimp only [term]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [hdiv] using hw (4 * q + j + 12)
    refine (sum_le_sum ht).trans ?_
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, pow_succ, F]
    have hn : (2 : ℚ) ^ q ≠ 0 := by positivity
    have he :
        (4 * (q : ℚ) + 0) * (1 / (2 ^ q * 2 * 2 * 2)) +
          (4 * (q : ℚ) + 1) * (1 / (2 ^ q * 2 * 2 * 2)) +
          (4 * (q : ℚ) + 2) * (1 / (2 ^ q * 2 * 2 * 2)) +
          (4 * (q : ℚ) + 3) * (1 / (2 ^ q * 2 * 2 * 2)) =
          (16 * (q : ℚ) + 22) / (2 ^ q * 2 * 2) -
            (16 * ((q : ℚ) + 1) + 22) / (2 ^ q * 2 * 2 * 2) := by
      field_simp
      ring
    exact he.le
  have hb (m : ℕ) : (∑ i ∈ range (4 * m), term i) + F m ≤ 11 / 2 := by
    induction m with
    | zero => norm_num [F]
    | succ m ih =>
      have he : 4 * (m + 1) = 4 * m + 4 := by omega
      rw [he, sum_range_add]
      have hh := hblock m
      linarith
  have hpos : 0 ≤ F blocks := by dsimp [F]; positivity
  have h := hb blocks
  dsimp only [term] at h
  linarith

/-- The finite weights encode the later divisions that discount each
addition before the last addition. Positivity of the preceding reset
value ensures that the signed sum of the addition terms is negative. -/
theorem offset_le_trailing_divisions_add_twelve {R k blocks : ℕ}
    (w : ℕ → ℚ) (h0 : w 0 = 1) (hnonneg : ∀ i, 0 ≤ w i)
    (hw : ∀ i, w i ≤ (1 : ℚ) / 2 ^ (i / 4))
    (hterminal :
      (∑ i ∈ range (12 + 4 * blocks), ((R : ℚ) - k - 1 - i) * w i) < 0) :
    R ≤ k + 12 := by
  by_contra! h
  have hR : (12 : ℚ) ≤ (R : ℚ) - k - 1 := by
    have h₁ : (k : ℚ) + 13 ≤ R := by
      exact_mod_cast (show k + 13 ≤ R by omega)
    linarith
  rw [sum_range_add] at hterminal
  have hhead : (12 : ℚ) ≤
      ∑ i ∈ range 12, ((R : ℚ) - k - 1 - i) * w i := by
    have hsum : ((R : ℚ) - k - 1 - (0 : ℕ)) * w 0 ≤
        ∑ i ∈ range 12, ((R : ℚ) - k - 1 - i) * w i := by
      refine single_le_sum (f := fun i : ℕ => ((R : ℚ) - k - 1 - i) * w i)
        (fun i hi => ?_) (by decide : 0 ∈ range 12)
      have hbound : (i : ℚ) ≤ 12 := by
        exact_mod_cast (mem_range.mp hi).le
      exact mul_nonneg (by linarith) (hnonneg i)
    simp only [Nat.cast_zero, sub_zero, h0, mul_one] at hsum
    exact hR.trans hsum
  have htail : -(11 / 2 : ℚ) ≤
      ∑ i ∈ range (4 * blocks), ((R : ℚ) - k - 1 - ↑(12 + i)) * w (12 + i) := by
    have hterm (i : ℕ) (_ : i ∈ range (4 * blocks)) :
        -(i : ℚ) * w (12 + i) ≤ ((R : ℚ) - k - 1 - ↑(12 + i)) * w (12 + i) := by
      apply mul_le_mul_of_nonneg_right _ (hnonneg (12 + i))
      push_cast
      linarith
    have hsum := sum_le_sum hterm
    simp only [neg_mul, sum_neg_distrib, Nat.add_comm 12] at hsum
    rw [show (fun i : ℕ => ((R : ℚ) - k - 1 - ↑(12 + i)) * w (12 + i)) =
        (fun i : ℕ => ((R : ℚ) - k - 1 - ↑(i + 12)) * w (i + 12)) by
          funext i; rw [Nat.add_comm]]
    have hdiscount := reset_lag_discount (blocks := blocks) w hw
    linarith
  linarith

/-- The product of a list of positive divisors is at least two to the
number of disjoint four-step blocks containing a division. The ordering
of the divisors is backwards from just after the last addition. -/
theorem backward_product_ge {N : ℕ} (d : ℕ → ℕ)
    (hpos : ∀ i < N, 0 < d i)
    (hfour : ∀ i, i + 4 ≤ N → 2 ≤ d i * d (i + 1) * d (i + 2) * d (i + 3)) :
    ∀ n ≤ N, 2 ^ (n / 4) ≤ ∏ i ∈ range n, d i := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h : n < 4
    · rw [Nat.div_eq_of_lt h, pow_zero]
      exact Finset.prod_pos fun i hi => hpos i ((mem_range.mp hi).trans_le hn)
    · let j := n - 4
      have hj : j + 4 = n := by omega
      have hpow : n / 4 = j / 4 + 1 := by omega
      have hlo := ih j (by omega) (by omega)
      have hb := hfour j (by omega)
      rw [hpow, pow_succ, ← hj, prod_range_add]
      simp only [prod_range_succ, range_zero, prod_empty, add_zero, one_mul]
      exact Nat.mul_le_mul hlo (by simpa using hb)

/-- Measure every intercept relative to the terminal reset. Start with
zero after the last addition and read earlier steps backwards. The final
entry is the constant value left by the preceding reset. -/
theorem reset_lag_of_intercepts {R k N : ℕ} (hN : 0 < N)
    (d : ℕ → ℕ) (b : ℕ → ℚ) (hd₀ : d 0 = 1)
    (hpos : ∀ i < N, 0 < d i)
    (hfour : ∀ i, i + 4 ≤ N → 2 ≤ d i * d (i + 1) * d (i + 2) * d (i + 3))
    (hb₀ : b 0 = 0) (hbN : 0 < b N)
    (hstep : ∀ i < N, (d i : ℚ) * b i = b (i + 1) +
      (if d i = 1 then (R : ℚ) - k - 1 - i else 0)) :
    R ≤ k + 12 := by
  let P (i : ℕ) := ∏ j ∈ range i, d j
  let f (i : ℕ) : ℚ := (R : ℚ) - k - 1 - i
  let w (i : ℕ) : ℚ := if i < N ∧ d i = 1 then 1 / (P (i + 1) : ℚ) else 0
  have p_pos (i : ℕ) (hi : i ≤ N) : 0 < P i :=
    Finset.prod_pos fun j hj => hpos j ((mem_range.mp hj).trans_le hi)
  have hw₀ : w 0 = 1 := by simp [w, hN, hd₀, P, prod_range_succ]
  have hwpos (i : ℕ) : 0 ≤ w i := by
    dsimp only [w]
    split <;> positivity
  have hw (i : ℕ) : w i ≤ (1 : ℚ) / 2 ^ (i / 4) := by
    by_cases hi : i < N ∧ d i = 1
    · have hpower : 2 ^ (i / 4) ≤ P (i + 1) :=
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : i / 4 ≤ (i + 1) / 4)).trans
          (backward_product_ge d hpos hfour (i + 1) (by omega))
      rw [show w i = 1 / (P (i + 1) : ℚ) by simp [w, hi]]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hpower)
    · simp only [w, if_neg hi]
      positivity
  have telescopes (i : ℕ) (hi : i ≤ N) :
      (∑ j ∈ range i, f j * w j) + b i / (P i : ℚ) = 0 := by
    induction i with
    | zero => simp [hb₀]
    | succ i ih =>
      have hPi : (0 : ℚ) < P i := by exact_mod_cast p_pos i (by omega)
      have hPi' : (0 : ℚ) < P (i + 1) := by exact_mod_cast p_pos (i + 1) hi
      have hp_step : (P (i + 1) : ℚ) = (P i : ℚ) * d i := by
        dsimp only [P]
        rw [prod_range_succ, Nat.cast_mul]
      have hi' : i < N := by omega
      have hrec := hstep i hi'
      change (d i : ℚ) * b i = b (i + 1) + (if d i = 1 then f i else 0) at hrec
      have hcancel : (d i : ℚ) * b i / P (i + 1) = b i / P i := by
        have hd : (0 : ℚ) < d i := by exact_mod_cast hpos i hi'
        rw [hp_step]
        field_simp
      have hrel : f i * w i + b (i + 1) / P (i + 1) = b i / P i := by
        rw [← hcancel, hrec, add_div]
        by_cases hadd : d i = 1 <;> simp [w, hi', hadd, div_eq_mul_inv, add_comm]
      rw [sum_range_succ, add_assoc, hrel]
      exact ih (by omega)
  have ht := telescopes N le_rfl
  have hpN : (0 : ℚ) < P N := by exact_mod_cast p_pos N le_rfl
  have htneg : (∑ j ∈ range N, f j * w j) < 0 := by
    have hq : 0 < b N / (P N : ℚ) := div_pos hbN hpN
    linarith
  apply offset_le_trailing_divisions_add_twelve (blocks := N) w hw₀ hwpos hw
  change (∑ j ∈ range (12 + 4 * N), f j * w j) < 0
  rw [← sum_subset (range_mono (show N ≤ 12 + 4 * N by omega))
    (fun j (_ : j ∈ range (12 + 4 * N)) hj => by
      have hlt : ¬ j < N := fun h => hj (mem_range.mpr h)
      simp [w, hlt])]
  exact htneg

/-- A reset occurring after `k` consecutive ordinary divisions gives an
exponential lower bound on its slope denominator. -/
theorem reset_denominator_bound {R k A D T : ℕ}
    (hR : R ≤ k + 12) (hA : 0 < A) (hD : D ∣ T) (hT : 0 < T)
    (hscale : 2 ^ k * A ≤ 6 * D) : 2 ^ R ≤ 24576 * T := by
  calc
    2 ^ R ≤ 2 ^ (k + 12) := Nat.pow_le_pow_right (by decide) hR
    _ = 4096 * 2 ^ k := by rw [pow_add]; ring
    _ ≤ 4096 * (2 ^ k * A) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hA)
    _ ≤ 4096 * (6 * D) := Nat.mul_le_mul_left _ hscale
    _ = 24576 * D := by ring
    _ ≤ 24576 * T := Nat.mul_le_mul_left _ (Nat.le_of_dvd hT hD)

/-- An interval of ordinary affine transitions between resets imposes an
exponential lower bound on the common scale of the slopes. -/
theorem reset_exponential_bound_of_word {R T L : ℕ} (hT : 0 < T)
    (g s : ℕ → ℕ) (f : ℕ → ℚ)
    (hg : ∀ i < L, 0 < g i)
    (hfour : ∀ i, i + 4 ≤ L → 2 ≤ g i * g (i + 1) * g (i + 2) * g (i + 3))
    (hfirst : 0 < f 0) (hfinal : f L = 0) (hspos : 0 < s L)
    (hmax : ∀ i ≤ L, s i ≤ 6 * T)
    (hstep : ∀ i < L, (g i : ℚ) * f (i + 1) =
      f i + (if g i = 1 then (R : ℚ) - L + i else 0))
    (hs : ∀ i < L, g i ≠ 1 → s (i + 1) * g i = s i) :
    2 ^ R ≤ 24576 * T := by
  have rewind (m : ℕ) (hm : m ≤ L) (hdiv : ∀ i, m ≤ i → i < L → g i ≠ 1) :
      f m = 0 ∧ 2 ^ (L - m) * s L ≤ s m := by
    obtain ⟨k, hk⟩ : ∃ k, m + k = L := ⟨L - m, by omega⟩
    have aux (j : ℕ) (hj : j ≤ k) :
        f (L - j) = 0 ∧ 2 ^ j * s L ≤ s (L - j) := by
      induction j with
      | zero => simp [hfinal]
      | succ j ih =>
        have hi : L - (j + 1) < L := by omega
        have hdiv' := hdiv (L - (j + 1)) (by omega) hi
        have he : L - (j + 1) + 1 = L - j := by omega
        obtain ⟨hzero, hlo⟩ := ih (by omega)
        have h := hstep (L - (j + 1)) hi
        rw [if_neg hdiv', add_zero, he, hzero, mul_zero] at h
        have heq := hs (L - (j + 1)) hi hdiv'
        rw [he] at heq
        have hd := hg (L - (j + 1)) hi
        refine ⟨h.symm, ?_⟩
        calc
          2 ^ (j + 1) * s L = (2 ^ j * s L) * 2 := by rw [pow_succ]; ring
          _ ≤ s (L - j) * g (L - (j + 1)) := Nat.mul_le_mul hlo (by omega)
          _ = s (L - (j + 1)) := heq
    simpa [show L - k = m by omega, show L - m = k by omega] using aux k le_rfl
  have hadd : ∃ i < L, g i = 1 := by
    by_contra! hn
    exact (ne_of_gt hfirst) (rewind 0 (Nat.zero_le _) (fun i _ hi => hn i hi)).1
  obtain ⟨m, hm, hmadd, hlast⟩ :
      ∃ m < L, g m = 1 ∧ ∀ i, m < i → i < L → g i ≠ 1 := by
    classical
    have he : ∃ k, k < L ∧ g (L - (k + 1)) = 1 := by
      obtain ⟨i, hi, ha⟩ := hadd
      exact ⟨L - (i + 1), by omega, by rwa [show L - (L - (i + 1) + 1) = i by omega]⟩
    let k := Nat.find he
    have hspec : k < L ∧ g (L - (k + 1)) = 1 := Nat.find_spec he
    refine ⟨L - (k + 1), by omega, hspec.2, fun i hmi hi hgi => ?_⟩
    have hsmall : L - (i + 1) < k := by omega
    exact Nat.find_min he hsmall ⟨by omega, by rwa [show L - (L - (i + 1) + 1) = i by omega]⟩
  let k := L - (m + 1)
  obtain ⟨hzero, hscale⟩ := rewind (m + 1) (by omega) (fun i hi hil => hlast i (by omega) hil)
  let d (i : ℕ) := g (m - i)
  let b (i : ℕ) := f (m + 1 - i)
  have hlag : R ≤ k + 12 := by
    apply reset_lag_of_intercepts (N := m + 1) (by omega) d b
    · simpa [d] using hmadd
    · intro i hi
      exact hg (m - i) (by omega)
    · intro i hi
      have hl : (m - (i + 3)) + 4 ≤ L := by omega
      have h := hfour (m - (i + 3)) hl
      rw [show m - (i + 3) + 1 = m - (i + 2) by omega,
        show m - (i + 3) + 2 = m - (i + 1) by omega,
        show m - (i + 3) + 3 = m - i by omega] at h
      convert h using 1
      simp only [d]
      ring
    · simpa [b] using hzero
    · simpa [b] using hfirst
    · intro i hi
      have h := hstep (m - i) (by omega)
      rw [show m - i + 1 = m + 1 - i by omega] at h
      dsimp only [d, b]
      rw [show m + 1 - (i + 1) = m - i by omega]
      have hcast : (R : ℚ) - L + (m - i : ℕ) = (R : ℚ) - k - 1 - i := by
        dsimp only [k]
        push_cast [Nat.cast_sub (show i ≤ m by omega), Nat.cast_sub (show m + 1 ≤ L by omega)]
        ring
      rw [hcast] at h
      exact h
  exact reset_denominator_bound hlag hspos (dvd_refl T) hT
    (hscale.trans (hmax (m + 1) (by omega)))


end A262922

namespace A262922

open OMA.S_oeis_a262922

-- The four-step bound and growth proof are from the published R1 reduction.
private theorem odd_before {a m : ℕ} (h : a.gcd m = 1) (hm : 2 ∣ m) : ¬ 2 ∣ a := by
  intro ha
  have h2 := Nat.dvd_gcd ha hm
  rw [h] at h2
  omega

private theorem one_step (R u n : ℕ) :
    sequence R u (n+1) ≤ sequence R u n + (n+2) + R := by
  rw [OMA.S_oeis_a262922.sequence]
  split
  · exact le_rfl
  · exact (Nat.div_le_self _ _).trans (by omega)

private theorem contraction {R u n : ℕ} (h : (sequence R u n).gcd (n+2) ≠ 1) :
    2 * sequence R u (n+1) ≤ sequence R u n := by
  rw [OMA.S_oeis_a262922.sequence, if_neg h]
  let g := (sequence R u n).gcd (n+2)
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have h2 : 2 ≤ g := by dsimp [g] at *; omega
  have hle := Nat.mul_le_mul_right (sequence R u n / g) h2
  exact hle.trans (by simpa only [Nat.mul_comm g] using Nat.div_mul_le_self (sequence R u n) g)

private theorem hit_even {R u n : ℕ} (he : 2 ∣ n) :
    ¬ ((sequence R u n).gcd (n+2) = 1 ∧
       (sequence R u (n+1)).gcd (n+3) = 1 ∧
       (sequence R u (n+2)).gcd (n+4) = 1) := by
  rintro ⟨h0,h1,h2⟩
  have ha := odd_before h0 (by omega)
  have hc := odd_before h2 (by omega)
  have b : sequence R u (n+1) = sequence R u n + (n+2) + R := by
    rw [OMA.S_oeis_a262922.sequence, if_pos h0]
  have c : sequence R u (n+2) = sequence R u (n+1) + (n+3) + R := by
    rw [OMA.S_oeis_a262922.sequence, if_pos h1]
  omega

private theorem four_step (R u n : ℕ) :
    2 * sequence R u (n+4) ≤ sequence R u n + 6*(n+R+5) := by
  have b0 := one_step R u n
  have b1 := one_step R u (n+1)
  have b2 := one_step R u (n+2)
  have b3 := one_step R u (n+3)
  simp only [Nat.add_assoc, Nat.reduceAdd] at b0 b1 b2 b3
  by_cases h0 : (sequence R u n).gcd (n+2) = 1
  · by_cases h1 : (sequence R u (n+1)).gcd (n+3) = 1
    · by_cases h2 : (sequence R u (n+2)).gcd (n+4) = 1
      · have he : ¬ 2 ∣ n := fun he => hit_even he ⟨h0,h1,h2⟩
        have h3 : (sequence R u (n+3)).gcd (n+5) ≠ 1 :=
          fun h3 => hit_even (n:=n+1) (by omega) ⟨h1,h2,h3⟩
        have hc := contraction (n:=n+3) h3
        simp only [Nat.add_assoc, Nat.reduceAdd] at hc
        omega
      · have hc := contraction (n:=n+2) h2
        simp only [Nat.add_assoc, Nat.reduceAdd] at hc
        omega
    · have hc := contraction (n:=n+1) h1
      simp only [Nat.add_assoc, Nat.reduceAdd] at hc
      omega
  · have hc := contraction (n:=n) h0
    omega

private theorem growth (R u n : ℕ) : sequence R u n ≤ u + 6*(n+R+6) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 4 ≤ n
    · obtain ⟨k,rfl⟩ : ∃ k, n = k+4 := ⟨n-4,by omega⟩
      have h0 := ih k (by omega)
      have h4 := four_step R u k
      omega
    · have h0 : sequence R u 0 = u := rfl
      have h1 := one_step R u 0
      have h2 := one_step R u 1
      have h3 := one_step R u 2
      norm_num only [Nat.reduceAdd] at h1 h2 h3
      have hn' : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases hn' with rfl | rfl | rfl | rfl <;> omega


private theorem four_step_has_division (R u n : ℕ) :
    ¬ ((sequence R u n).gcd (n+2) = 1 ∧
       (sequence R u (n+1)).gcd (n+3) = 1 ∧
       (sequence R u (n+2)).gcd (n+4) = 1 ∧
       (sequence R u (n+3)).gcd (n+5) = 1) := by
  rintro ⟨h0,h1,h2,h3⟩
  by_cases he : 2 ∣ n
  · exact hit_even he ⟨h0,h1,h2⟩
  · exact hit_even (n:=n+1) (by omega) ⟨h1,h2,h3⟩

private theorem progression_slope_bound {R u T N z : ℕ} (hz : N ≤ z)
    (hqp : ∀ n ≥ N, sequence R u (n + 2 * T) + sequence R u n =
      2 * sequence R u (n + T)) :
    sequence R u (z + T) - sequence R u z ≤ 6 * T := by
  let s := sequence R u (z + T) - sequence R u z
  change s ≤ 6 * T
  by_contra! hx
  let k := u + 6 * (z + R + 6) + 1
  have hlo := Nat.mul_le_mul_left k (show 6 * T + 1 ≤ s by omega)
  have hup := growth R u (z + k * T)
  rw [affine_of_second_differences hqp hz k] at hup
  change sequence R u z + k * s ≤ _ at hup
  dsimp [k] at hlo hup
  nlinarith only [hlo, hup, Nat.zero_le (sequence R u z)]

/-- If the quasiperiodic tail has two consecutive resets, the period
must grow at least exponentially in the offset. -/
theorem quasiperiodic_exponential_bound_between_resets {R u T N x y : ℕ}
    (hu : 0 < u) (hT : 0 < T) (hx : N ≤ x) (hxy : x < y)
    (hqp : ∀ n ≥ N, sequence R u (n + 2 * T) + sequence R u n =
      2 * sequence R u (n + T)) :
    let s (z : ℕ) := sequence R u (z + T) - sequence R u z
    (0 < s x ∧ s (x + 1) = 0) →
    (0 < s y ∧ s (y + 1) = 0) →
    (∀ z, x < z → z < y → ¬ (0 < s z ∧ s (z + 1) = 0)) →
    2 ^ R ≤ 24576 * T := by
  dsimp only
  intro hfirst hlast hbetween
  obtain ⟨c, S, hc, _, hstart, hfixed, hreset⟩ :=
    quasiperiodic_reset_segment hu hx hxy hqp hfirst hlast hbetween
  let a := sequence R u
  let q := x + 1
  let L := y - q
  let g (i : ℕ) := (a (q + i)).gcd (q + i + 2)
  let s (i : ℕ) := a (q + i + T) - a (q + i)
  let f (i : ℕ) : ℚ := (a (q + i) : ℚ) - (s i : ℚ) / T * (q + L + 2)
  have htq : (T : ℚ) ≠ 0 := by exact_mod_cast hT.ne'
  have hfirst' : 0 < f 0 := by
    change 0 < (a (q + 0) : ℚ) - (s 0 : ℚ) / T * (q + L + 2)
    have h := hstart 0
    simp only [zero_mul, add_zero] at h
    have hs : s 0 = 0 := hfirst.2
    have hq : a q = c := h
    simp only [hs, Nat.cast_zero, zero_div, zero_mul, sub_zero, add_zero, hq]
    exact_mod_cast hc
  have lane (i k : ℕ) : a (q + i + k * T) = a (q + i) + k * s i :=
    affine_of_second_differences hqp (by dsimp [q]; omega) k
  have hfinal' : f L = 0 := by
    have h0 := hreset 0
    have h1 := hreset 1
    simp only [zero_mul, one_mul, add_zero] at h0 h1
    change T * a (q + L) = S * (q + L + 2) at h0
    change T * a (q + T + L) = S * (q + T + L + 2) at h1
    rw [show q + T + L = q + L + 1 * T by ring, lane L 1, one_mul] at h1
    have hS : s L = S := by
      have hc : T * s L = T * S := by
        linear_combination h1 - h0
      exact Nat.eq_of_mul_eq_mul_left hT hc
    have h0' : (T : ℚ) * a (q + L) = (S : ℚ) * (q + L + 2) := by exact_mod_cast h0
    change (a (q + L) : ℚ) - (s L : ℚ) / T * (q + L + 2) = 0
    rw [hS]
    field_simp
    linear_combination h0'
  have dvd_step (i : ℕ) (hi : i < L) (k : ℕ) :
      a (q + (i+1) + k*T) = if g i = 1
      then a (q + i + k*T) + (q + i + k*T + 2) + R
      else a (q + i + k*T) / g i := by
    have hh := hfixed i hi k
    change (a (q + k*T + i)).gcd (q + k*T + i + 2) = g i at hh
    rw [show q + k*T + i = q + i + k*T by omega] at hh
    rw [show q + (i+1) + k*T = (q + i + k*T) + 1 by omega]
    change sequence R u (q + i + k * T + 1) = _
    have he := OMA.S_oeis_a262922.sequence.eq_2 R u (q + i + k*T)
    change a (q + i + k*T + 1) =
      if (a (q + i + k*T)).gcd (q + i + k*T + 2) = 1
      then a (q + i + k*T) + (q + i + k*T + 2) + R
      else a (q + i + k*T) / (a (q + i + k*T)).gcd (q + i + k*T + 2) at he
    simpa only [hh] using he
  have hword (i : ℕ) (hi : i < L) :
      ((g i : ℚ) * f (i+1) = f i + (if g i = 1 then (R : ℚ) - L + i else 0)) ∧
      (g i ≠ 1 → s (i+1) * g i = s i) := by
    by_cases hadd : g i = 1
    · have h0 := dvd_step i hi 0
      have h1 := dvd_step i hi 1
      simp only [hadd, if_true, zero_mul, one_mul, add_zero] at h0 h1
      have hs_add : s (i+1) = s i + T := by
        change a (q + (i+1) + T) - a (q + (i+1)) =
          a (q + i + T) - a (q + i) + T
        have h := lane i 1
        simp only [one_mul] at h
        rw [h] at h1 ⊢
        omega
      refine ⟨?_, fun h => (h hadd).elim⟩
      have hb : (a (q + (i+1)) : ℚ) = (a (q+i) : ℚ) + (q+i+2) + R := by
        exact_mod_cast h0
      simp only [f, hadd, if_true, Nat.cast_one, one_mul, hs_add, Nat.cast_add]
      field_simp
      linear_combination (T : ℚ) * hb
    · have hmul (k : ℕ) :
          a (q + (i+1) + k*T) * g i = a (q + i + k*T) := by
        have h := dvd_step i hi k
        rw [if_neg hadd] at h
        have hdiv := hfixed i hi k
        change (a (q + k*T + i)).gcd (q + k*T + i + 2) = g i at hdiv
        rw [show q + k*T + i = q + i + k*T by omega] at hdiv
        rw [h, ← hdiv, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
      have h0 := hmul 0
      have h1 := hmul 1
      simp only [zero_mul, add_zero] at h0
      rw [lane (i+1) 1, lane i 1, one_mul, one_mul, Nat.add_mul, h0] at h1
      have hg : s (i+1) * g i = s i := by omega
      refine ⟨?_, fun _ => hg⟩
      have hg' : (s (i+1) : ℚ) * g i = s i := by exact_mod_cast hg
      have h0' : (a (q + (i+1)) : ℚ) * g i = a (q+i) := by exact_mod_cast h0
      simp only [f, if_neg hadd, add_zero]
      field_simp
      linear_combination (T : ℚ) * h0' - ((q : ℚ) + L + 2) * hg'
  refine reset_exponential_bound_of_word hT g s f
      (fun i _ => Nat.gcd_pos_of_pos_right _ (by omega)) ?_ hfirst' hfinal' ?_
      (fun i _ => progression_slope_bound (by dsimp [q]; omega) hqp)
      (fun i hi => (hword i hi).1) (fun i hi => (hword i hi).2)
  · intro i hi
    by_contra! h
    have prodpos : 0 < g i * g (i+1) * g (i+2) * g (i+3) := by
      dsimp only [g]
      repeat' apply Nat.mul_pos
      all_goals exact Nat.gcd_pos_of_pos_right _ (by omega)
    have hprod : g i * g (i+1) * g (i+2) * g (i+3) = 1 := by omega
    have factors {m n : ℕ} (h : m * n = 1) : m = 1 ∧ n = 1 := by
      exact ⟨Nat.dvd_one.mp (h ▸ dvd_mul_right m n),
        Nat.dvd_one.mp (h ▸ dvd_mul_left n m)⟩
    obtain ⟨h₀, h₃⟩ := factors hprod
    obtain ⟨h₁, h₂⟩ := factors h₀
    obtain ⟨h₀, h₁⟩ := factors h₁
    exact four_step_has_division R u (q+i)
      (by simpa only [g, a, Nat.add_assoc, Nat.reduceAdd] using And.intro h₀ ⟨h₁,h₂,h₃⟩)
  · have hindex : q + L = y := by dsimp [q,L]; omega
    simpa only [s, hindex] using hlast.1


/-- The existence of one reset in the affine tail implies that the
period satisfies the exponential bound. -/
theorem quasiperiodic_exponential_bound_of_reset {R u T N x : ℕ}
    (hu : 0 < u) (hT : 0 < T) (hx : N ≤ x)
    (hqp : ∀ n ≥ N, sequence R u (n + 2 * T) + sequence R u n =
      2 * sequence R u (n + T)) :
    let s (z : ℕ) := sequence R u (z + T) - sequence R u z
    0 < s x ∧ s (x + 1) = 0 → 2 ^ R ≤ 24576 * T := by
  let a := sequence R u
  let s (z : ℕ) := a (z + T) - a z
  let reset (z : ℕ) := 0 < s z ∧ s (z + 1) = 0
  change reset x → _
  intro hreset
  have hperiod (z : ℕ) (hz : N ≤ z) : s (z + T) = s z := by
    have he := hqp z hz
    change a (z + 2 * T) + a z = 2 * a (z + T) at he
    dsimp only [s]
    rw [show z + T + T = z + 2 * T by omega]
    omega
  have hrepeat : reset (x + T) := by
    dsimp only [reset] at hreset ⊢
    rw [hperiod x hx, show x + T + 1 = (x + 1) + T by omega, hperiod (x + 1) (by omega)]
    exact hreset
  have hexists : ∃ y, x < y ∧ reset y := ⟨x + T, by omega, hrepeat⟩
  classical
  let y := Nat.find hexists
  have hy : x < y ∧ reset y := Nat.find_spec hexists
  have hbetween (z : ℕ) (hxz : x < z) (hzy : z < y) : ¬ reset z :=
    fun h => (not_le_of_gt hzy) (Nat.find_min' hexists ⟨hxz, h⟩)
  exact quasiperiodic_exponential_bound_between_resets hu hT hx hy.1 hqp hreset hy.2 hbetween


/-- A zero slope in a positive quasiperiodic sequence forces a
positive-to-zero transition somewhere in its affine tail. -/
theorem quasiperiodic_bounds_of_zero_slope {R u T N x : ℕ}
    (hR : 3 ≤ R) (hu : 0 < u) (hT : 0 < T) (hx : N ≤ x)
    (hqp : ∀ n ≥ N, sequence R u (n + 2 * T) + sequence R u n =
      2 * sequence R u (n + T))
    (hzero : sequence R u (x + T) = sequence R u x) :
    R + 3 ≤ T ∧ 2 ^ R ≤ 24576 * T := by
  let a := sequence R u
  let s (n : ℕ) := a (n + T) - a n
  have positive (n : ℕ) : 0 < a n := by
    induction n with
    | zero => exact hu
    | succ n ih =>
      change 0 < sequence R u (n + 1)
      rw [OMA.S_oeis_a262922.sequence]
      split
      · omega
      · exact Nat.div_pos (Nat.le_of_dvd ih (Nat.gcd_dvd_left _ _))
          (Nat.gcd_pos_of_pos_right _ (by omega))
  have hadd : ∃ n ≥ N, (a n).gcd (n + 2) = 1 := by
    by_contra! hnone
    have descend (j : ℕ) : a (N + j) + j ≤ a N := by
      induction j with
      | zero => simp
      | succ j ih =>
        have hc := contraction (R := R) (u := u) (n := N + j) (hnone _ (by omega))
        have hp := positive (N + j + 1)
        change 2 * a (N + j + 1) ≤ a (N + j) at hc
        rw [show N + (j + 1) = N + j + 1 by omega]
        omega
    have := descend (a N + 1)
    omega
  obtain ⟨n, hn, hg⟩ := hadd
  have hpos : ∃ z ≥ N, 0 < s z := by
    by_contra! hall
    have lane (z : ℕ) (hz : N ≤ z) : a (z + T) = a z := by
      have hh := affine_of_second_differences hqp hz 1
      change a (z + 1 * T) = a z + 1 * s z at hh
      simpa [show s z = 0 by have := hall z hz; omega] using hh
    have hstep : a (n + 1) = a n + (n + 2) + R := by
      change sequence R u (n + 1) = _
      rw [OMA.S_oeis_a262922.sequence, if_pos hg]
    rcases eq_or_ne ((a (n + T)).gcd (n + T + 2)) 1 with h | h
    · have hnext : a (n + T + 1) = a (n + T) + (n + T + 2) + R := by
        change sequence R u (n + T + 1) = _
        rw [OMA.S_oeis_a262922.sequence, if_pos h]
      rw [show n + T + 1 = n + 1 + T by omega,
        lane (n + 1) (by omega), lane n hn] at hnext
      omega
    · have hnext := contraction (R := R) (u := u) (n := n + T) h
      change 2 * a (n + T + 1) ≤ a (n + T) at hnext
      rw [show n + T + 1 = n + 1 + T by omega,
        lane (n + 1) (by omega), lane n hn] at hnext
      omega
  obtain ⟨z, hz, hs⟩ := hpos
  have hperiod (j : ℕ) (hj : N ≤ j) : s (j + T) = s j := by
    have hg := hqp j hj
    change a (j + 2 * T) + a j = 2 * a (j + T) at hg
    dsimp only [s]
    rw [show j + T + T = j + 2 * T by omega]
    omega
  have hzrep (k : ℕ) : s (x + k * T) = 0 := by
    induction k with
    | zero => simp [s, a, hzero]
    | succ k ih =>
      rw [show x + (k + 1) * T = x + k * T + T by ring, hperiod _ (by omega), ih]
  classical
  have hex : ∃ j, z < j ∧ s j = 0 := by
    have hl := Nat.le_mul_of_pos_right (z + 1) hT
    exact ⟨x + (z + 1) * T, by omega, hzrep (z + 1)⟩
  let j := Nat.find hex
  have hj : z < j ∧ s j = 0 := Nat.find_spec hex
  have hjpos : 0 < s (j - 1) := by
    by_contra! h
    have h' : s (j - 1) = 0 := by omega
    by_cases hq : j - 1 = z
    · rw [hq] at h'
      omega
    · have hl := Nat.find_min' hex (m := j - 1) ⟨by omega, h'⟩
      omega
  have hnext : s (j - 1 + 1) = 0 := by
    rw [show j - 1 + 1 = j by omega]
    exact hj.2
  exact ⟨quasiperiodic_period_ge_of_reset hR hu hT (by omega) hqp ⟨hjpos, hnext⟩,
    quasiperiodic_exponential_bound_of_reset hu hT (by omega) hqp ⟨hjpos, hnext⟩⟩


end A262922

namespace A262922

/-- A fixed gcd on an integer arithmetic progression also holds at the
extrapolated points. -/
theorem fixed_gcd_int {a b n T g : ℕ}
    (hg : 0 < g) (h : ∀ k : ℕ, (a + k * b).gcd (n + k * T) = g) (k : ℤ) :
    ((a : ℤ) + k * b).gcd ((n : ℤ) + k * T) = g := by
  have fixed (j : ℕ) :
      (g : ℤ) ∣ (a : ℤ) + j * b ∧ (g : ℤ) ∣ (n : ℤ) + j * T := by
    exact ⟨by exact_mod_cast (h j ▸ Nat.gcd_dvd_left (a + j * b) (n + j * T)),
      by exact_mod_cast (h j ▸ Nat.gcd_dvd_right (a + j * b) (n + j * T))⟩
  have h0 := fixed 0
  have h1 := fixed 1
  simp only [Nat.cast_zero, zero_mul, add_zero] at h0
  simp only [Nat.cast_one, one_mul] at h1
  have hb : (g : ℤ) ∣ (b : ℤ) := by
    simpa using h1.1.sub h0.1
  have hT : (g : ℤ) ∣ (T : ℤ) := by
    simpa using h1.2.sub h0.2
  let d := ((a : ℤ) + k * b).gcd ((n : ℤ) + k * T)
  change d = g
  apply Nat.dvd_antisymm _ (Int.dvd_gcd
    (h0.1.add (dvd_mul_of_dvd_right hb k)) (h0.2.add (dvd_mul_of_dvd_right hT k)))
  have lift (c : ℕ) (hc : 0 < c) (hA : (c : ℤ) ∣ (a : ℤ) + k * b)
      (hB : (c : ℤ) ∣ (n : ℤ) + k * T) : c ∣ g := by
    let j := (k + (c : ℤ) * (k.natAbs + 1)).toNat
    have hcast : (j : ℤ) = k + (c : ℤ) * (k.natAbs + 1) := by
      apply Int.toNat_of_nonneg
      have hkg : -(k.natAbs : ℤ) ≤ k := by rcases Int.natAbs_eq k with h' | h' <;> omega
      have hle := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ c by omega)
        (show (0 : ℤ) ≤ k.natAbs + 1 by positivity)
      linarith
    rw [← h j]
    apply Nat.dvd_gcd
    · apply Int.natCast_dvd_natCast.mp
      push_cast
      rw [hcast, show (a : ℤ) + (k + (c : ℤ) * (k.natAbs + 1)) * b =
        ((a : ℤ) + k * b) + (c : ℤ) * ((k.natAbs + 1) * b) by ring]
      exact hA.add (dvd_mul_right _ _)
    · apply Int.natCast_dvd_natCast.mp
      push_cast
      rw [hcast, show (n : ℤ) + (k + (c : ℤ) * (k.natAbs + 1)) * T =
        ((n : ℤ) + k * T) + (c : ℤ) * ((k.natAbs + 1) * T) by ring]
      exact hB.add (dvd_mul_right _ _)
  have hA : (d : ℤ) ∣ (a : ℤ) + k * b := Int.gcd_dvd_left _ _
  have hB : (d : ℤ) ∣ (n : ℤ) + k * T := Int.gcd_dvd_right _ _
  by_cases hd : d = 0
  · simp only [hd, Nat.cast_zero, zero_dvd_iff] at hA hB
    have hh := lift (g + 1) (by omega)
      (by rw [hA]; exact dvd_zero _) (by rw [hB]; exact dvd_zero _)
    have := Nat.le_of_dvd hg hh
    omega
  · exact lift d (Nat.pos_of_ne_zero hd) hA hB

/-- Extrapolate one affine transition to the target index `m`, using two
points on the original progression to separate the coefficients. -/
theorem affine_step_at_origin {a b c d m T K R : ℕ}
    (hc : 0 < c) (hd : 0 < d) (hKT : 0 < K * T)
    (h : ∀ k : ℕ,
      c + k * d = if (a + k * b).gcd (K * T + m + k * T) = 1 then
        a + k * b + (K * T + m + k * T) + R
      else (a + k * b) / (a + k * b).gcd (K * T + m + k * T)) :
    let v := (a : ℤ) - (K : ℤ) * b
    let w := (c : ℤ) - (K : ℤ) * d
    let g := v.gcd (m : ℤ)
    0 < g ∧
      ((g = 1 ∧ w = v + m + R ∧ d = b + T) ∨
       (g ≠ 1 ∧ w * g = v ∧ d * g = b)) := by
  let v := (a : ℤ) - (K : ℤ) * b
  let w := (c : ℤ) - (K : ℤ) * d
  change 0 < v.gcd (m : ℤ) ∧ _
  obtain ⟨g, hg⟩ | hn :=
    affine_lane_gcd_or_reset hc (by omega : 0 < K * T + m) h
  · have hpos : 0 < g := by
      rw [← hg 0]
      exact Nat.gcd_pos_of_pos_right _ (by omega)
    have hgv : v.gcd (m : ℤ) = g := by
      have hg' := fixed_gcd_int hpos hg (-(K : ℤ))
      push_cast at hg'
      rw [show (K : ℤ) * T + m + -↑K * T = (m : ℤ) by ring] at hg'
      simpa [v, sub_eq_add_neg] using hg'
    rw [hgv]
    refine ⟨hpos, ?_⟩
    by_cases hg1 : g = 1
    · have h0 := h 0
      have h1 := h 1
      rw [if_pos ((hg 0).trans hg1)] at h0
      rw [if_pos ((hg 1).trans hg1)] at h1
      simp at h0 h1
      have he : d = b + T := by omega
      refine Or.inl ⟨hg1, ?_, he⟩
      rw [he]
      push_cast
      have h₀ : (c : ℤ) = (a : ℤ) + (K * T + m) + R := by exact_mod_cast h0
      linarith
    · have mul (k : ℕ) : (c + k * d) * g = a + k * b := by
        have he := h k
        rw [if_neg (fun hk => hg1 ((hg k).symm.trans hk))] at he
        have hdvd : g ∣ a + k * b := hg k ▸ Nat.gcd_dvd_left _ _
        rw [he, ← hg k, hg k, Nat.div_mul_cancel hdvd]
      have h0 : c * g = a := by simpa using mul 0
      have h1 : (c + d) * g = a + b := by simpa using mul 1
      have he : d * g = b := by rw [Nat.add_mul, h0] at h1; omega
      refine Or.inr ⟨hg1, ?_, he⟩
      rw [sub_mul, mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul, h0, he]
  · omega

private theorem origin_seeds {R x y z : ℤ} (hR : 4 ≤ R) (hx : 0 < x.natAbs)
    (h0 : (x.natAbs = 1 ∧ y = x + R) ∨
      (x.natAbs ≠ 1 ∧ y * (x.natAbs : ℤ) = x))
    (h1 : z = y + 1 + R) :
    z = R ∨ z = R + 2 ∨ z = 2 * R ∨ z = 2 * R + 2 := by
  rcases Int.natAbs_eq x with h | h
  · rcases h0 with ⟨habs, hy⟩ | ⟨_, hy⟩
    · omega
    · have hy1 : y = 1 := by
        have he : (y - 1) * (x.natAbs : ℤ) = 0 := by linear_combination hy + h
        exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (by omega))
      omega
  · rcases h0 with ⟨habs, hy⟩ | ⟨_, hy⟩
    · omega
    · have hy1 : y = -1 := by
        have he : (y - (-1)) * (x.natAbs : ℤ) = 0 := by linear_combination hy + h
        exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (by omega))
      omega

/-- The four initial values after extrapolating a reset-free affine tail
to target time zero. The scaled slope follows the same branch decisions
as the extrapolated integer recurrence. -/
theorem reset_free_four_seeds {R initial T N : ℕ}
    (hR : 4 ≤ R) (hu : 0 < initial) (hT : 0 < T)
    (hqp : ∀ n ≥ N, OMA.S_oeis_a262922.sequence R initial (n + 2 * T) +
      OMA.S_oeis_a262922.sequence R initial n =
        2 * OMA.S_oeis_a262922.sequence R initial (n + T))
    (hpos : ∀ n ≥ N, OMA.S_oeis_a262922.sequence R initial n <
      OMA.S_oeis_a262922.sequence R initial (n + T)) :
    ∃ v s : ℕ → ℕ, (v 0 = R ∨ v 0 = R + 2 ∨ v 0 = 2 * R ∨ v 0 = 2 * R + 2) ∧
      (∀ j, 0 < s j) ∧ (∀ j, s (j + T) = s j) ∧
      (∀ j, v (j + 1) = if (v j).gcd (j + 2) = 1 then v j + (j + 2) + R
        else v j / (v j).gcd (j + 2)) ∧
      (∀ j, if (v j).gcd (j + 2) = 1 then s (j + 1) = s j + T
        else s (j + 1) * (v j).gcd (j + 2) = s j) := by
  let a := OMA.S_oeis_a262922.sequence R initial
  let K := N + 3
  let q := K * T - 2
  have hn : N + 3 ≤ K * T := Nat.le_mul_of_pos_right K hT
  have hq : q + 2 = K * T := by dsimp [q]; omega
  have hprefix (j : ℕ) : N ≤ q + j := by omega
  let s (j : ℕ) := a (q + j + T) - a (q + j)
  let v (j : ℕ) := (a (q + j) : ℤ) - (K : ℤ) * s j
  have hs (j : ℕ) : 0 < s j := Nat.sub_pos_of_lt (hpos (q + j) (hprefix j))
  have positive (z : ℕ) : 0 < a z := by
    induction z with
    | zero => exact hu
    | succ z ih =>
      change 0 < OMA.S_oeis_a262922.sequence R initial (z + 1)
      rw [OMA.S_oeis_a262922.sequence]
      split
      · omega
      · exact Nat.div_pos (Nat.le_of_dvd ih (Nat.gcd_dvd_left _ _))
          (Nat.gcd_pos_of_pos_right _ (by omega))
  have lane (j k : ℕ) : a (q + j + k * T) = a (q + j) + k * s j :=
    affine_of_second_differences hqp (hprefix j) k
  have transition (j : ℕ) :
      let g := (v j).gcd (j : ℤ)
      0 < g ∧
      ((g = 1 ∧ v (j + 1) = v j + j + R ∧ s (j + 1) = s j + T) ∨
       (g ≠ 1 ∧ v (j + 1) * g = v j ∧ s (j + 1) * g = s j)) := by
    apply affine_step_at_origin (a := a (q + j)) (c := a (q + (j + 1)))
      (b := s j) (d := s (j + 1)) (m := j) (T := T) (K := K) (R := R)
      (positive _) (hs (j + 1)) (by omega)
    intro k
    rw [← lane j k, ← lane (j + 1) k]
    rw [show q + (j + 1) + k * T = q + j + k * T + 1 by omega,
      show K * T + j + k * T = q + j + k * T + 2 by omega]
    exact OMA.S_oeis_a262922.sequence.eq_2 R initial _
  have v2 : v 2 = R ∨ v 2 = (R : ℤ) + 2 ∨ v 2 = 2 * (R : ℤ) ∨
      v 2 = 2 * (R : ℤ) + 2 := by
    have h0 := transition 0
    have h1 := transition 1
    simp only [Nat.cast_zero, Int.gcd_zero_right, add_zero] at h0
    simp only [Nat.cast_one, Int.gcd_one_right, ne_eq, not_true_eq_false, false_and,
      or_false] at h1
    exact origin_seeds (by exact_mod_cast hR) h0.1
      (h0.2.imp (fun h => ⟨h.1, h.2.1⟩) (fun h => ⟨h.1, h.2.1⟩)) h1.2.2.1
  have vpos (j : ℕ) : 0 < v (j + 2) := by
    induction j with
    | zero => simp only [Nat.zero_add]; omega
    | succ j ih =>
      have hz := transition (j + 2)
      have he : j + 1 + 2 = j + 2 + 1 := by omega
      rw [he]
      rcases hz.2 with ⟨_, hadd, _⟩ | ⟨_, hmul, _⟩
      · omega
      · by_contra! hle
        have hn := mul_nonpos_of_nonpos_of_nonneg hle
          (show (0 : ℤ) ≤ ↑((v (j + 2)).gcd (↑(j + 2))) by positivity)
        omega
  let vals (j : ℕ) := (v (j + 2)).toNat
  have vcast (j : ℕ) : (vals j : ℤ) = v (j + 2) := Int.toNat_of_nonneg (vpos j).le
  have hper (j : ℕ) : s (j + T) = s j := by
    have he := hqp (q + j) (hprefix j)
    change a (q + j + 2 * T) + a (q + j) = 2 * a (q + j + T) at he
    dsimp only [s]
    rw [show q + (j + T) + T = q + j + 2 * T by omega, ← Nat.add_assoc q j T]
    omega
  refine ⟨vals, fun j => s (j + 2), ?_, fun j => hs (j + 2),
    fun j => by simpa only [show j + T + 2 = j + 2 + T by omega] using hper (j + 2),
    ?_, ?_⟩
  · have hv := vcast 0
    rcases v2 with he | he | he | he
    · exact Or.inl (by exact_mod_cast hv.trans he)
    · exact Or.inr (Or.inl (by exact_mod_cast hv.trans he))
    · exact Or.inr (Or.inr (Or.inl (by exact_mod_cast hv.trans he)))
    · exact Or.inr (Or.inr (Or.inr (by exact_mod_cast hv.trans he)))
  · intro j
    have hz := transition (j + 2)
    rw [← vcast j, Int.gcd_natCast_natCast, show j + 2 + 1 = j + 1 + 2 by omega,
      ← vcast (j + 1)] at hz
    rcases hz.2 with ⟨hg, hv, _⟩ | ⟨hg, hv, _⟩
    · rw [if_pos hg]
      exact_mod_cast hv
    · rw [if_neg hg]
      have he : (vals j / (vals j).gcd (j + 2) : ℕ) * (vals j).gcd (j + 2) =
          vals j := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
      have hcast : vals (j + 1) * (vals j).gcd (j + 2) = vals j := by exact_mod_cast hv
      exact Nat.eq_of_mul_eq_mul_right hz.1 (hcast.trans he.symm)
  · intro j
    have hz := transition (j + 2)
    rw [← vcast j, Int.gcd_natCast_natCast, show j + 2 + 1 = j + 1 + 2 by omega] at hz
    rcases hz.2 with ⟨hg, _, hd⟩ | ⟨hg, _, hd⟩
    · rwa [if_pos hg]
    · rwa [if_neg hg]


end A262922

namespace A262922

open OMA.S_oeis_a262922

/-- In the absence of a zero slope the purely periodic slope sequence
determines the gcd at every extrapolated step. -/
theorem reset_free_has_periodic_gcd_word {R initial T N : ℕ}
    (hR : 4 ≤ R) (hu : 0 < initial) (hT : 0 < T)
    (hqp : ∀ n ≥ N, sequence R initial (n + 2 * T) + sequence R initial n =
      2 * sequence R initial (n + T))
    (hpos : ∀ n ≥ N, sequence R initial n < sequence R initial (n + T)) :
    ∃ seed, (seed = R ∨ seed = R + 2 ∨ seed = 2 * R ∨ seed = 2 * R + 2) ∧
      ∀ j, (sequence R seed (j + T)).gcd (j + T + 2) =
        (sequence R seed j).gcd (j + 2) := by
  obtain ⟨v, s, hseed, hspos, hper, hv, hs⟩ := reset_free_four_seeds hR hu hT hqp hpos
  refine ⟨v 0, hseed, ?_⟩
  have hvseq (j : ℕ) : sequence R (v 0) j = v j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have he := OMA.S_oeis_a262922.sequence.eq_2 R (v 0) j
      calc
        sequence R (v 0) (j + 1) = _ := he
        _ = v (j + 1) := by rw [ih, hv j]
  intro j
  rw [hvseq, hvseq]
  let g (n : ℕ) := (v n).gcd (n + 2)
  change g (j + T) = g j
  have step (i : ℕ) := hs i
  change ∀ i, if g i = 1 then s (i + 1) = s i + T else s (i + 1) * g i = s i at step
  have pos (i : ℕ) : 0 < g i := Nat.gcd_pos_of_pos_right _ (by omega)
  have he (i : ℕ) (h : g i ≠ 1) : s (i + 1) ≤ s i := by
    have he := step i
    rw [if_neg h] at he
    rw [← he]
    exact Nat.le_mul_of_pos_right _ (pos i)
  have h0 := step j
  have h1 := step (j + T)
  have hshift : s (j + T + 1) = s (j + 1) := by
    rw [show j + T + 1 = j + 1 + T by omega, hper]
  rw [hshift, hper] at h1
  by_cases e0 : g j = 1 <;> by_cases e1 : g (j + T) = 1
  · rw [e0, e1]
  · rw [if_pos e0] at h0
    have hh := he (j + T) e1
    rw [hshift, hper] at hh
    omega
  · rw [if_pos e1] at h1
    have hh := he j e0
    omega
  · rw [if_neg e0] at h0
    rw [if_neg e1] at h1
    exact Nat.eq_of_mul_eq_mul_left (hspos (j + 1)) (h1.trans h0.symm)

end A262922

namespace OMA.R_oeis_a262922_R2

open OMA.S_oeis_a262922

/-- A purely periodic gcd sequence is impossible for the four initial values
obtained by extrapolating a tail with strictly positive slopes. -/
def H1 : Prop :=
  ∀ R seed T : ℕ, 4 ≤ R → 0 < T →
    (seed = R ∨ seed = R + 2 ∨ seed = 2 * R ∨ seed = 2 * R + 2) →
    ∃ j, (sequence R seed (j + T)).gcd (j + T + 2) ≠
      (sequence R seed j).gcd (j + 2)

/-- It remains to exclude affine tails with a constant class and a period
large enough to meet both lower bounds for periods containing a reset. -/
def H2 : Prop :=
  ∀ R u T N : ℕ, 4 ≤ R → 0 < u → 0 < T → R + 3 ≤ T → 2 ^ R ≤ 24576 * T →
    (∀ n ≥ N, sequence R u (n + 2 * T) + sequence R u n =
      2 * sequence R u (n + T)) →
    (∃ n ≥ N, sequence R u (n + T) = sequence R u n) → False

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a262922.main := by
  intro h1 h2 R initial hR hu hqp
  obtain ⟨T, N, hT, htail⟩ := hqp
  let a := sequence R initial
  let s (n : ℕ) := a (n + T) - a n
  have hm (n : ℕ) (hn : N ≤ n) : a (n + T) = a n + s n := by
    simpa only [one_mul] using A262922.affine_of_second_differences htail hn 1
  by_cases hpos : ∀ n ≥ N, a n < a (n + T)
  · obtain ⟨seed, hseed, hg⟩ := A262922.reset_free_has_periodic_gcd_word hR hu hT htail hpos
    obtain ⟨j, hj⟩ := h1 R seed T hR hT hseed
    exact hj (hg j)
  push Not at hpos
  obtain ⟨x, hx, hxle⟩ := hpos
  have hxzero : a (x + T) = a x := by have := hm x hx; omega
  obtain ⟨hspacing, hexponential⟩ :=
    A262922.quasiperiodic_bounds_of_zero_slope (by omega) hu hT hx htail hxzero
  exact h2 R initial T N hR hu hT hspacing hexponential htail ⟨x, hx, hxzero⟩

end OMA.R_oeis_a262922_R2
