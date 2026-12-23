import OMAReductions.R_oeis_a262922_R1_H2_R1

-- Credit: @Takagi-Masao
-- Reduction `oeis-a262922.R1.H2.R1.H2.R2`: splits the last leaf of the R1 route at the
-- *reset lag* and proves two of its three cases.
--
-- A reset lane `x` (positive slope, next slope `0`, `T * a(N+x) = s(x) * (N+x+2)`) is the
-- only place where a slope returns to `0`; the lane after it is flat.  Write `t` for the
-- number of division lanes immediately before a reset.
--
-- * `H1` (proved here, `h1_holds`): at a reset lane the value and the modulus are never
--   coprime, so the reset lane divides at its first representative.  Indeed a coprime pair
--   would force `N+x+2 ∣ T`; the first representative would add while the second one
--   divides by `(N+x+2+T)/(N+x+2)`, and the affine relation makes both equal to
--   `a(N+x+1)`.
-- * `H2` (proved here, `h2_holds`): no reset is preceded by `R` division lanes.  With `c`
--   the least flat value, the excursion identity `c + R*S1 + S2 = n*S1` (the scaled value
--   and slope recursions of the excursion, `all_lag_false`) and `t >= R` give
--   `c >= S1 >= p` for the reset value `p`, while minimality of `c` gives `c <= p`; then
--   `p = S1` forces the reset modulus to be a multiple of the product of all divisors of
--   the excursion, and the last divisor divides two consecutive moduli.
-- * `H3` (open): some reset has a non-division lane among the `R` lanes before it.
--   This is the case `t <= R-1` of the reset lag.

namespace A262922.ResetLag

open OMA.S_oeis_a262922 OMA.R_oeis_a262922_R1_H2_R1

variable {R u T N : ℕ} {d : ℕ → Fin (6*T+1)}

/-- A reset at `x` is again a reset at `x + T`. -/
theorem reset_add_T (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    {x : ℕ} (h1 : 0 < (d x).val) (h2 : (d (x+1)).val = 0)
    (h3 : T * sequence R u (N+x) = (d x).val * (N+x+2)) :
    0 < (d (x+T)).val ∧ (d (x+T+1)).val = 0 ∧
      T * sequence R u (N+x+T) = (d (x+T)).val * (N+x+T+2) := by
  refine ⟨by rw [hper]; exact h1, ?_, ?_⟩
  · rw [Nat.add_right_comm x T 1, hper]; exact h2
  · rw [hper, haff x, Nat.mul_add, h3]; ring

/-- A reset at `x` is a reset at `x + m*T` for every `m`. -/
theorem reset_add_mul_T (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    {x : ℕ} (h1 : 0 < (d x).val) (h2 : (d (x+1)).val = 0)
    (h3 : T * sequence R u (N+x) = (d x).val * (N+x+2)) (m : ℕ) :
    0 < (d (x+m*T)).val ∧ (d (x+m*T+1)).val = 0 ∧
      T * sequence R u (N+(x+m*T)) = (d (x+m*T)).val * (N+(x+m*T)+2) := by
  induction m with
  | zero =>
    have e : x + 0*T = x := by simp
    rw [e]
    exact ⟨h1, h2, h3⟩
  | succ m ih =>
    have h := reset_add_T hper haff ih.1 ih.2.1 ih.2.2
    have e1 : x + (m+1)*T = (x + m*T) + T := by ring
    have e2 : N + (x + (m+1)*T) = N + (x + m*T) + T := by ring
    rw [e2, e1]
    exact h

/-- **The reset lane divides at its first representative.**  At a reset lane the value is
proportional to the modulus; if the two were coprime, the modulus would divide `T`, the
first representative would add, and the second one would divide by exactly
`(N+x+2+T)/(N+x+2)`, while the affine relation makes both outcomes equal to
`a(N+x+1)`. -/
theorem reset_divides (hT : 0 < T)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    {x : ℕ} (h2 : (d (x+1)).val = 0)
    (h3 : T * sequence R u (N+x) = (d x).val * (N+x+2)) :
    2 ≤ (sequence R u (N+x)).gcd (N+x+2) := by
  by_contra hlt
  have hcop : (sequence R u (N+x)).gcd (N+x+2) = 1 := by
    have hpos : 0 < (sequence R u (N+x)).gcd (N+x+2) :=
      Nat.gcd_pos_of_pos_right _ (by omega)
    omega
  set A := sequence R u (N+x)
  set B := (d x).val
  set M := N+x+2
  have hM : 0 < M := by omega
  have s0 : sequence R u (N+x+1) = A + M + R := by
    rw [OMA.S_oeis_a262922.sequence, if_pos hcop]
  have a1 : sequence R u (N+x+1+T) = sequence R u (N+x+1) := by
    have h := haff (x+1)
    rw [show N + (x+1) + T = N + x + 1 + T by omega,
      show N + (x+1) = N + x + 1 by omega, h2, add_zero] at h
    exact h
  have f1 : sequence R u (N+x+T) = A + B := by
    have h := haff x
    simpa using h
  have e1 : sequence R u (N+x+1+T) =
      if (A + B).gcd (M + T) = 1 then (A + B) + (M + T) + R
      else (A + B) / (A + B).gcd (M + T) := by
    have h : sequence R u (N+x+T+1) =
        if (A + B).gcd (M + T) = 1 then (A + B) + (M + T) + R
        else (A + B) / (A + B).gcd (M + T) := by
      rw [OMA.S_oeis_a262922.sequence]
      simp only [f1, show N + x + T + 2 = M + T by omega]
    rwa [show N+x+1+T = N+x+T+1 by omega]
  have key : A + M + R =
      if (A + B).gcd (M + T) = 1 then (A + B) + (M + T) + R
      else (A + B) / (A + B).gcd (M + T) := by
    rw [← s0, ← a1, e1]
  have hMT : M ∣ T := by
    have h : M ∣ A * T := by
      have h' : A * T = B * M := by linear_combination h3
      exact ⟨B, by rw [h']; ring⟩
    exact (Nat.Coprime.symm hcop).dvd_of_dvd_mul_left h
  obtain ⟨t, ht⟩ := hMT
  have hB : B = t * A := by
    have h : T * A = B * M := h3
    rw [ht] at h
    have h2' : t * A * M = B * M := by
      calc t * A * M = M * t * A := by ring
        _ = B * M := h
    exact (Nat.eq_of_mul_eq_mul_right hM h2').symm
  have hgcd : (A + B).gcd (M + T) = t + 1 := by
    rw [hB, ht]
    have h1 : A + t * A = A * (t + 1) := by ring
    have h2' : M + M * t = M * (t + 1) := by ring
    rw [h1, h2', Nat.gcd_mul_right, hcop]; ring
  have hdiv : (A + B) / (A + B).gcd (M + T) = A := by
    rw [hgcd, hB, show A + t * A = A * (t + 1) by ring, Nat.mul_div_cancel _ (by omega)]
  by_cases hg1 : (A + B).gcd (M + T) = 1
  · rw [if_pos hg1] at key
    omega
  · rw [if_neg hg1, hdiv] at key
    omega

/-- Among the flat lanes, one of least value adds. -/
theorem flat_add_min (hu : 0 < u) (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    (hflat : ∃ x, (d x).val = 0) :
    ∃ x, (d x).val = 0 ∧ (∀ k, (sequence R u (N+x+k*T)).gcd (N+x+k*T+2) = 1) ∧
      (∀ y, (d y).val = 0 → sequence R u (N+x) ≤ sequence R u (N+y)) := by
  classical
  have hex : ∃ a, ∃ x, (d x).val = 0 ∧ sequence R u (N+x) = a := by
    obtain ⟨x, hx⟩ := hflat
    exact ⟨_, x, hx, rfl⟩
  obtain ⟨x, hx, he⟩ := Nat.find_spec hex
  refine ⟨x, hx, ?_, ?_⟩
  · rcases lane_trichotomy hper haff hu x with ⟨g, hg⟩ | ⟨hpos, _⟩
    · by_cases hg1 : g = 1
      · exact fun k => (hg k).trans hg1
      have hgpos : 0 < g := (hg 0) ▸ Nat.gcd_pos_of_pos_right _ (by omega)
      have hg2 : 2 ≤ g := by omega
      have hz := lane_div_zero hper haff hg2 hg hx
      have hmin : Nat.find hex ≤ sequence R u (N+x+1) :=
        Nat.find_min' hex ⟨x+1, hz, rfl⟩
      rw [← he, lane_div_value (d := d) hg1 hg] at hmin
      exact False.elim ((Nat.not_le_of_lt (Nat.div_lt_self (positive hu R (N+x)) hg2)) hmin)
    · omega
  · intro y hy
    have hmin : Nat.find hex ≤ sequence R u (N+y) := Nat.find_min' hex ⟨y, hy, rfl⟩
    rw [he]; exact hmin

/-- **The excursion accounting.**  If every reset lane is preceded by `R` division lanes,
then the flat lane of least value `c`, the next reset after it and the flat lane after
that reset contradict each other. -/
theorem all_lag_false (hR : 4 ≤ R) (hu : 0 < u) (hT : 0 < T)
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    (hres : ∃ x, 0 < (d x).val ∧ (d (x+1)).val = 0 ∧
      T * sequence R u (N+x) = (d x).val * (N+x+2))
    (hdiv : ∀ x, 0 < (d x).val → (d (x+1)).val = 0 →
      T * sequence R u (N+x) = (d x).val * (N+x+2) →
      2 ≤ (sequence R u (N+x)).gcd (N+x+2))
    (hlag : ∀ x, 0 < (d x).val → (d (x+1)).val = 0 →
      T * sequence R u (N+x) = (d x).val * (N+x+2) → R ≤ x →
      ∀ i, 1 ≤ i → i ≤ R → ∃ g, 2 ≤ g ∧
        ∀ k, (sequence R u (N+(x-i)+k*T)).gcd (N+(x-i)+k*T+2) = g) : False := by
  classical
  obtain ⟨xr, hr1, hr2, hr3⟩ := hres
  obtain ⟨x0, hx0, hx0add, hx0min⟩ := flat_add_min (R:=R) (u:=u) (T:=T) (N:=N) (d:=d)
    hu hper haff ⟨xr+1, hr2⟩
  -- a reset above `x0` exists
  have hex2 : ∃ m, 1 ≤ m ∧ 0 < (d (x0+m)).val ∧ (d (x0+m+1)).val = 0 ∧
      T * sequence R u (N+(x0+m)) = (d (x0+m)).val * (N+(x0+m)+2) := by
    obtain ⟨k, hk⟩ : ∃ k, x0 + 1 ≤ xr + k*T := by
      refine ⟨x0+1, ?_⟩
      have h1 : x0 + 1 ≤ (x0+1) * T := Nat.le_mul_of_pos_right (x0+1) hT
      omega
    obtain ⟨hs1, hs2, hs3⟩ := reset_add_mul_T (R:=R) (u:=u) (T:=T) (N:=N)
      (d:=d) (x:=xr) hper haff hr1 hr2 hr3 k
    have e1 : x0 + (xr + k*T - x0) = xr + k*T := by omega
    have e2 : N + (x0 + (xr + k*T - x0)) = N + (xr + k*T) := by omega
    refine ⟨xr + k*T - x0, by omega, ?_, ?_, ?_⟩
    · rw [e1]; exact hs1
    · have e3 : x0 + (xr + k*T - x0) + 1 = xr + k*T + 1 := by omega
      rw [e3]; exact hs2
    · rw [e2, e1]; exact hs3
  -- the first reset after `x0`
  obtain ⟨n, hn1, hn2, hn3, hn4, hnmin⟩ :
      ∃ n, 1 ≤ n ∧ 0 < (d (x0+n)).val ∧ (d (x0+n+1)).val = 0 ∧
        T * sequence R u (N+(x0+n)) = (d (x0+n)).val * (N+(x0+n)+2) ∧
        (∀ m, m < n → ¬ (1 ≤ m ∧ 0 < (d (x0+m)).val ∧ (d (x0+m+1)).val = 0 ∧
          T * sequence R u (N+(x0+m)) = (d (x0+m)).val * (N+(x0+m)+2))) := by
    refine ⟨Nat.find hex2, ?_⟩
    rcases Nat.find_spec hex2 with ⟨hn1, hn2, hn3, hn4⟩
    exact ⟨hn1, hn2, hn3, hn4, fun m hm h => Nat.find_min hex2 hm h⟩
  -- the excursion data
  let A : ℕ → ℕ := fun j => sequence R u (N + (x0 + j))
  let B : ℕ → ℕ := fun j => (d (x0 + j)).val
  let M : ℕ → ℕ := fun j => N + (x0 + j) + 2
  let g : ℕ → ℕ := fun j => (A j).gcd (M j)
  let P : ℕ → ℕ := fun j => (Finset.range j).prod (fun i => g i)
  let S1 : ℕ → ℕ := fun j => (Finset.range j).sum (fun i => if g i = 1 then P i else 0)
  let S2 : ℕ → ℕ := fun j => (Finset.range j).sum (fun i => if g i = 1 then i * P i else 0)
  have hM : ∀ j, M (j+1) = M j + 1 := fun j => by ring
  have hMj : ∀ j, M j = M 0 + j := fun j => by dsimp [M]; ring
  have hP : ∀ j, P (j+1) = P j * g j := fun j => by simp [P, Finset.prod_range_succ]
  have hS1 : ∀ j, S1 (j+1) = S1 j + (if g j = 1 then P j else 0) :=
    fun j => by simp [S1, Finset.sum_range_succ]
  have hS2 : ∀ j, S2 (j+1) = S2 j + (if g j = 1 then j * P j else 0) :=
    fun j => by simp [S2, Finset.sum_range_succ]
  have hg0' : g 0 = 1 := by
    have h := hx0add 0
    simpa [g, A, M] using h
  -- every lane of the excursion has the constant gcd `g j`
  have hconst : ∀ j, j < n → ∀ k,
      (sequence R u (N+(x0+j)+k*T)).gcd (N+(x0+j)+k*T+2) = g j := by
    intro j hj k
    by_cases hj0 : j = 0
    · subst hj0
      rw [hg0']; exact hx0add k
    · rcases lane_trichotomy hper haff hu (x0+j) with ⟨gg, hgg⟩ | ⟨hp, hz, hr⟩
      · have hk0 := hgg 0
        simp only [zero_mul, add_zero] at hk0
        have hgg' : gg = g j := hk0.symm
        rw [← hgg']; exact hgg k
      · exfalso
        exact hnmin j hj ⟨by omega, hp, hz, hr⟩
  -- the step rules
  have hstep : ∀ j, j < n →
      (g j = 1 → A (j+1) = A j + M j + R ∧ B (j+1) = B j + T) ∧
      (g j ≠ 1 → A (j+1) = A j / g j ∧ B (j+1) = B j / g j ∧ g j ∣ A j ∧ g j ∣ B j) := by
    intro j hj
    refine ⟨fun h1 => ?_, fun hne => ?_⟩
    · obtain ⟨hB, hA⟩ := lane_add (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff
        (x := x0+j) (fun k => (hconst j hj k).trans h1)
      refine ⟨?_, ?_⟩
      · have e : N + (x0 + (j+1)) = N + (x0+j) + 1 := by ring
        dsimp [A, M]; rw [e]; exact hA
      · exact hB
    · have hgpos : 0 < g j := Nat.gcd_pos_of_pos_right _ (by
        have : 0 < M j := by dsimp [M]; omega
        exact this)
      have hg2 : 2 ≤ g j := by omega
      obtain ⟨hdB, hB⟩ := lane_div_step (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff
        (x := x0+j) hg2 (hconst j hj)
      have hA := lane_div_value (d := d) (R:=R) (u:=u) (T:=T) (N:=N) hne (hconst j hj)
      have hdA : g j ∣ A j := Nat.gcd_dvd_left _ _
      refine ⟨?_, ?_, hdA, hdB⟩
      · have e : N + (x0 + (j+1)) = N + (x0+j) + 1 := by ring
        dsimp [A]; rw [e]; exact hA
      · exact hB
  -- the scaled value and slope identities
  have hU : ∀ j, j ≤ n → A j * P j = A 0 + (M 0 + R) * S1 j + S2 j := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [P, S1, S2]
    | succ j ih =>
      intro hj
      have hjn : j < n := by omega
      have hrec := ih (by omega)
      rcases hstep j hjn with ⟨hadd, hdiv'⟩
      by_cases hg1 : g j = 1
      · obtain ⟨hA, _⟩ := hadd hg1
        have h1 : A (j+1) * P (j+1) = (A j + M j + R) * P j := by
          rw [hP, hA, hg1, mul_one]
        have h2 : A 0 + (M 0 + R) * S1 (j+1) + S2 (j+1)
            = A 0 + (M 0 + R) * S1 j + S2 j + (M 0 + j + R) * P j := by
          rw [hS1, hS2, if_pos hg1, if_pos hg1]; ring
        rw [h1, h2, ← hrec, hMj j]; ring
      · obtain ⟨hA, _, hdA, _⟩ := hdiv' hg1
        have h1 : A (j+1) * P (j+1) = A j * P j := by
          rw [hP, hA]
          calc (A j / g j) * (P j * g j) = (A j / g j * g j) * P j := by ring
            _ = A j * P j := by rw [Nat.div_mul_cancel hdA]
        have h2 : A 0 + (M 0 + R) * S1 (j+1) + S2 (j+1)
            = A 0 + (M 0 + R) * S1 j + S2 j := by
          rw [hS1, hS2, if_neg hg1, if_neg hg1]; ring
        rw [h1, h2]; exact hrec
  have hG : ∀ j, j ≤ n → B j * P j = T * S1 j := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [P, S1, B, hx0]
    | succ j ih =>
      intro hj
      have hjn : j < n := by omega
      have hrec := ih (by omega)
      rcases hstep j hjn with ⟨hadd, hdiv'⟩
      by_cases hg1 : g j = 1
      · obtain ⟨_, hB⟩ := hadd hg1
        have h1 : B (j+1) * P (j+1) = (B j + T) * P j := by
          rw [hP, hB, hg1, mul_one]
        have h2 : T * S1 (j+1) = T * S1 j + T * P j := by
          rw [hS1, if_pos hg1]; ring
        rw [h1, h2, ← hrec]; ring
      · obtain ⟨_, hB, _, hdB⟩ := hdiv' hg1
        have h1 : B (j+1) * P (j+1) = B j * P j := by
          rw [hP, hB]
          calc (B j / g j) * (P j * g j) = (B j / g j * g j) * P j := by ring
            _ = B j * P j := by rw [Nat.div_mul_cancel hdB]
        have h2 : T * S1 (j+1) = T * S1 j := by rw [hS1, if_neg hg1]; ring
        rw [h1, h2]; exact hrec
  have hS2le : ∀ j, S2 j ≤ (j - 1) * S1 j := by
    intro j
    induction j with
    | zero => simp [S1, S2]
    | succ j ih =>
      have h1 : S2 j ≤ j * S1 j := by
        calc S2 j ≤ (j - 1) * S1 j := ih
          _ ≤ j * S1 j := Nat.mul_le_mul_right (S1 j) (by omega)
      by_cases hg1 : g j = 1
      · rw [hS1, hS2, if_pos hg1, if_pos hg1, Nat.add_sub_cancel]
        have h2 : j * S1 j + j * P j = j * (S1 j + P j) := by ring
        omega
      · rw [hS1, hS2, if_neg hg1, if_neg hg1, Nat.add_sub_cancel]
        simp only [Nat.add_zero]
        omega
  -- the reset equation
  have hreset : T * A n = B n * M n := hn4
  have hU_n := hU n le_rfl
  have hG_n := hG n le_rfl
  have hkey : A 0 + (M 0 + R) * S1 n + S2 n = S1 n * (M 0 + n) := by
    have h : T * (A n * P n) = (B n * P n) * M n := by
      have h1 : T * (A n * P n) = (T * A n) * P n := by ring
      have h2 : (B n * P n) * M n = (B n * M n) * P n := by ring
      rw [h1, h2, hreset]
    rw [hU_n, hG_n] at h
    have h' : T * (A 0 + (M 0 + R) * S1 n + S2 n) = T * (S1 n * (M 0 + n)) := by
      have h3 : T * S1 n * M n = T * (S1 n * (M 0 + n)) := by rw [hMj n]; ring
      rw [h3] at h; exact h
    exact Nat.eq_of_mul_eq_mul_left hT h'
  have hkey2 : A 0 + R * S1 n + S2 n = n * S1 n := by
    have e1 : A 0 + (M 0 + R) * S1 n + S2 n = (A 0 + R * S1 n + S2 n) + M 0 * S1 n := by ring
    have e2 : S1 n * (M 0 + n) = n * S1 n + M 0 * S1 n := by ring
    rw [e1, e2] at hkey
    exact Nat.add_right_cancel hkey
  have hcpos : 0 < A 0 := positive hu R (N + (x0 + 0))
  have hnR : R < n := by
    by_contra hle
    have h1 : n * S1 n ≤ R * S1 n := Nat.mul_le_mul_right (S1 n) (by omega)
    have h2 : A 0 + R * S1 n + S2 n ≤ R * S1 n := by
      calc A 0 + R * S1 n + S2 n = n * S1 n := hkey2
        _ ≤ R * S1 n := h1
    have h3 : A 0 + S2 n ≤ 0 := by omega
    omega
  -- the R lanes before the reset are divisions
  have hlagg : ∀ i, 1 ≤ i → i ≤ R → g (n - i) ≠ 1 := by
    intro i hi1 hi2
    have hxn : R ≤ x0 + n := by omega
    obtain ⟨gg, hgg1, hgg2⟩ := hlag (x0+n) hn2 hn3 hn4 hxn i hi1 hi2
    have hk0 := hgg2 0
    simp only [zero_mul, add_zero] at hk0
    have he : x0 + n - i = x0 + (n - i) := by omega
    rw [he] at hk0
    have hgj : gg = g (n - i) := hk0.symm
    omega
  have hS1R : S1 n = S1 (n - R) ∧ S2 n = S2 (n - R) := by
    have hgen : ∀ b a, a ≤ b → (∀ i, a ≤ i → i < b → g i ≠ 1) →
        S1 b = S1 a ∧ S2 b = S2 a := by
      intro b
      induction b with
      | zero =>
        intro a hab h
        have ha : a = 0 := by omega
        subst ha; exact ⟨rfl, rfl⟩
      | succ b ih =>
        intro a hab h
        by_cases hab' : a ≤ b
        · have hb : g b ≠ 1 := h b hab' (by omega)
          obtain ⟨e1, e2⟩ := ih a hab' (fun i hi1 hi2 => h i hi1 (by omega))
          refine ⟨?_, ?_⟩
          · rw [hS1, if_neg hb, e1]; ring
          · rw [hS2, if_neg hb, e2]; ring
        · have ha : a = b + 1 := by omega
          subst ha; exact ⟨rfl, rfl⟩
    have h1 : ∀ i, n - R ≤ i → i < n → g i ≠ 1 := by
      intro i hi1 hi2
      have h2 : g (n - (n - i)) ≠ 1 := hlagg (n - i) (by omega) (by omega)
      have e : n - (n - i) = i := by omega
      rwa [e] at h2
    exact hgen n (n - R) (by omega) h1
  -- the descent: `S1 n ≤ A 0`
  have hcS : S1 n ≤ A 0 := by
    obtain ⟨e1, e2⟩ := hS1R
    have hk : A 0 + (M 0 + R) * S1 (n-R) + S2 (n-R) = S1 (n-R) * (M 0 + n) := by
      rw [e1, e2] at hkey; exact hkey
    have hz : S2 (n-R) ≤ (n-R-1) * S1 (n-R) := hS2le (n-R)
    have hk2 : S1 (n-R) * (M 0 + n) ≤ A 0 + (M 0 + n - 1) * S1 (n-R) := by
      calc S1 (n-R) * (M 0 + n) = A 0 + (M 0 + R) * S1 (n-R) + S2 (n-R) := hk.symm
        _ ≤ A 0 + (M 0 + R) * S1 (n-R) + (n-R-1) * S1 (n-R) :=
              Nat.add_le_add_left hz _
        _ = A 0 + (M 0 + n - 1) * S1 (n-R) := by
              have : (M 0 + R) + (n - R - 1) = M 0 + n - 1 := by omega
              calc A 0 + (M 0 + R) * S1 (n-R) + (n-R-1) * S1 (n-R)
                  = A 0 + ((M 0 + R) + (n - R - 1)) * S1 (n-R) := by ring
                _ = A 0 + (M 0 + n - 1) * S1 (n-R) := by rw [this]
    have he2 : S1 (n-R) * (M 0 + n) = (M 0 + n - 1) * S1 (n-R) + S1 (n-R) := by
      have h1 : S1 (n-R) * (M 0 + n) = S1 (n-R) * ((M 0 + n - 1) + 1) := by
        congr 1; omega
      rw [h1]; ring
    rw [he2] at hk2
    have hk4 : S1 (n-R) ≤ A 0 := by
      rw [add_comm ((M 0 + n - 1) * S1 (n-R)) (S1 (n-R))] at hk2
      exact Nat.le_of_add_le_add_right hk2
    rw [e1]; exact hk4
  -- the value after the reset
  have hgn2 : 2 ≤ g n := hdiv (x0+n) hn2 hn3 hn4
  have hAn : A (n+1) = A n / g n := by
    have h : sequence R u (N + (x0+n) + 1) =
        if (A n).gcd (M n) = 1 then A n + M n + R else A n / (A n).gcd (M n) := by
      rw [OMA.S_oeis_a262922.sequence]
    have e : N + (x0 + (n+1)) = N + (x0+n) + 1 := by ring
    have hne : (A n).gcd (M n) ≠ 1 := by
      have h2 : 2 ≤ (A n).gcd (M n) := hgn2
      intro h1
      omega
    dsimp [A]
    rw [e, h, if_neg hne]
  have hAnP : A n * P n = S1 n * M n := by
    have h : T * (A n * P n) = (B n * P n) * M n := by
      have h1 : T * (A n * P n) = (T * A n) * P n := by ring
      have h2 : (B n * P n) * M n = (B n * M n) * P n := by ring
      rw [h1, h2, hreset]
    rw [hG_n] at h
    have h3 : T * (A n * P n) = T * (S1 n * M n) := by
      have h4 : T * S1 n * M n = T * (S1 n * M n) := by ring
      rw [h4] at h; exact h
    exact Nat.eq_of_mul_eq_mul_left hT h3
  have hflat : (d (x0+n+1)).val = 0 := hn3
  have hpmin : A 0 ≤ A (n+1) := hx0min (x0+n+1) hflat
  -- `A (n+1) ≤ S1 n`
  have hpS : A (n+1) ≤ S1 n := by
    have hdA : g n ∣ A n := Nat.gcd_dvd_left _ _
    have hdM : g n ∣ M n := Nat.gcd_dvd_right _ _
    have hp : A (n+1) * P n = S1 n * (M n / g n) := by
      rw [hAn]
      calc (A n / g n) * P n = (A n * P n) / g n := (Nat.mul_div_right_comm hdA (P n)).symm
        _ = (S1 n * M n) / g n := by rw [hAnP]
        _ = S1 n * (M n / g n) := Nat.mul_div_assoc (S1 n) hdM
    have hmg : M n / g n ∣ P n := by
      have hcop : (M n / g n).Coprime (A n / g n) := by
        have h1 := Nat.coprime_div_gcd_div_gcd (m := A n) (n := M n) (by
          have : 0 < g n := by omega
          exact this)
        simpa [g] using h1.symm
      have h3 : (M n / g n) ∣ (A n / g n) * P n := by
        rw [← hAn, hp]; exact dvd_mul_left _ _
      exact hcop.dvd_of_dvd_mul_left h3
    have hPn : 0 < P n := by
      apply Finset.prod_pos
      intro i _
      exact Nat.gcd_pos_of_pos_right _ (by dsimp [M]; omega)
    have hle : M n / g n ≤ P n := Nat.le_of_dvd hPn hmg
    have hmul : A (n+1) * P n ≤ S1 n * P n := by
      rw [hp]; exact Nat.mul_le_mul_left (S1 n) hle
    exact Nat.le_of_mul_le_mul_right hmul hPn
  have hAeq : A (n+1) = A 0 := le_antisymm (by omega) hpmin
  have hS1eq : S1 n = A 0 := by omega
  -- the last division lane before the reset
  have hglast : 2 ≤ g (n-1) := by
    have hne : g (n-1) ≠ 1 := hlagg 1 (by omega) (by omega)
    have hpos : 0 < g (n-1) := Nat.gcd_pos_of_pos_right _ (by
      have : 0 < M (n-1) := by dsimp [M]; omega
      exact this)
    omega
  have hPdiv : g (n-1) ∣ P n := by
    have h : P n = P (n-1) * g (n-1) := by
      have h0 := hP (n-1)
      have e : n - 1 + 1 = n := by omega
      rwa [e] at h0
    rw [h]; exact dvd_mul_left _ _
  have hMn : g (n-1) ∣ M n := by
    have h1 : A n * P n = A (n+1) * g n * P n := by
      rw [hAn, Nat.div_mul_cancel (Nat.gcd_dvd_left (A n) (M n))]
    have h3 : A (n+1) * g n * P n = S1 n * M n := by rw [← h1]; exact hAnP
    rw [hAeq, hS1eq] at h3
    have h4 : A 0 * (g n * P n) = A 0 * M n := by
      calc A 0 * (g n * P n) = A 0 * g n * P n := by ring
        _ = A 0 * M n := h3
    have h5 : g n * P n = M n := Nat.eq_of_mul_eq_mul_left hcpos h4
    have h6 : g (n-1) ∣ g n * P n := dvd_mul_of_dvd_right hPdiv (g n)
    rw [h5] at h6
    exact h6
  have hMlast : g (n-1) ∣ M (n-1) := Nat.gcd_dvd_right _ _
  have hMeq : M (n-1) = M n - 1 := by
    have h1 : M n = M (n-1) + 1 := by
      have h := hM (n-1)
      have e : n - 1 + 1 = n := by omega
      rwa [e] at h
    omega
  have hdvd1 : g (n-1) ∣ 1 := by
    have h1 : g (n-1) ∣ M n := hMn
    have h2 : g (n-1) ∣ M (n-1) := hMlast
    rw [hMeq] at h2
    have h3 : g (n-1) ∣ M n - (M n - 1) := Nat.dvd_sub h1 h2
    have hMnpos : 0 < M n := by dsimp [M]; omega
    have h4 : M n - (M n - 1) = 1 := by omega
    rwa [h4] at h3
  have hle1 : g (n-1) ≤ 1 := Nat.le_of_dvd (by omega) hdvd1
  omega

/-- **The minimal excursion is impossible.**  If the flat adding lane `x0` is followed by an
addition lane and then by `R` division lanes, and the next reset is at `x0+R+1`, then the
excursion identity forces the flat value to be `1`; the last two divisors must then divide
`2` and `4`, so two consecutive moduli are both even. -/
theorem min_excursion_false (hR : 4 ≤ R) (hu : 0 < u) (hT : 0 < T)
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    {x0 : ℕ} (hx0 : (d x0).val = 0)
    (hadd0 : ∀ k, (sequence R u (N+x0+k*T)).gcd (N+x0+k*T+2) = 1)
    (hadd1 : ∀ k, (sequence R u (N+(x0+1)+k*T)).gcd (N+(x0+1)+k*T+2) = 1)
    (hdiv : ∀ j, 2 ≤ j → j ≤ R → ∃ g, 2 ≤ g ∧
      ∀ k, (sequence R u (N+(x0+j)+k*T)).gcd (N+(x0+j)+k*T+2) = g)
    (hres : 0 < (d (x0+R+1)).val ∧ (d (x0+R+2)).val = 0 ∧
      T * sequence R u (N+(x0+R+1)) = (d (x0+R+1)).val * (N+(x0+R+1)+2)) : False := by
  let A : ℕ → ℕ := fun j => sequence R u (N + (x0 + j))
  let B : ℕ → ℕ := fun j => (d (x0 + j)).val
  let M : ℕ → ℕ := fun j => N + (x0 + j) + 2
  let g : ℕ → ℕ := fun j => (A j).gcd (M j)
  let P : ℕ → ℕ := fun j => (Finset.range j).prod (fun i => g i)
  let S1 : ℕ → ℕ := fun j => (Finset.range j).sum (fun i => if g i = 1 then P i else 0)
  let S2 : ℕ → ℕ := fun j => (Finset.range j).sum (fun i => if g i = 1 then i * P i else 0)
  have hMj : ∀ j, M j = M 0 + j := fun j => by dsimp [M]; ring
  have hP : ∀ j, P (j+1) = P j * g j := fun j => by simp [P, Finset.prod_range_succ]
  have hS1 : ∀ j, S1 (j+1) = S1 j + (if g j = 1 then P j else 0) :=
    fun j => by simp [S1, Finset.sum_range_succ]
  have hS2 : ∀ j, S2 (j+1) = S2 j + (if g j = 1 then j * P j else 0) :=
    fun j => by simp [S2, Finset.sum_range_succ]
  have hg0 : g 0 = 1 := by
    have h := hadd0 0
    simpa [g, A, M] using h
  have hg1 : g 1 = 1 := by
    have h := hadd1 0
    simpa [g, A, M] using h
  have hg2 : ∀ j, 2 ≤ j → j ≤ R → 2 ≤ g j := by
    intro j hj1 hj2
    obtain ⟨gg, hgg1, hgg2⟩ := hdiv j hj1 hj2
    have hk0 := hgg2 0
    simp only [zero_mul, add_zero] at hk0
    have : gg = g j := hk0.symm
    omega
  -- every lane `j ≤ R` has the constant gcd `g j`
  have hconst : ∀ j, j ≤ R → ∀ k,
      (sequence R u (N+(x0+j)+k*T)).gcd (N+(x0+j)+k*T+2) = g j := by
    intro j hj k
    by_cases hj0 : j = 0
    · subst hj0; rw [hg0]; exact hadd0 k
    · by_cases hj1 : j = 1
      · subst hj1; rw [hg1]; exact hadd1 k
      · obtain ⟨gg, _, hgg2⟩ := hdiv j (by omega) hj
        have hk0 := hgg2 0
        simp only [zero_mul, add_zero] at hk0
        have hgg' : gg = g j := hk0.symm
        rw [← hgg']; exact hgg2 k
  -- the step rules
  have hstep : ∀ j, j ≤ R →
      (g j = 1 → A (j+1) = A j + M j + R ∧ B (j+1) = B j + T) ∧
      (g j ≠ 1 → A (j+1) = A j / g j ∧ B (j+1) = B j / g j ∧ g j ∣ A j ∧ g j ∣ B j) := by
    intro j hj
    refine ⟨fun h1 => ?_, fun hne => ?_⟩
    · obtain ⟨hB, hA⟩ := lane_add (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff
        (x := x0+j) (fun k => (hconst j hj k).trans h1)
      refine ⟨?_, ?_⟩
      · have e : N + (x0 + (j+1)) = N + (x0+j) + 1 := by ring
        dsimp [A, M]; rw [e]; exact hA
      · exact hB
    · have hgpos : 0 < g j := Nat.gcd_pos_of_pos_right _ (by
        have : 0 < M j := by dsimp [M]; omega
        exact this)
      have hg2' : 2 ≤ g j := by omega
      obtain ⟨hdB, hB⟩ := lane_div_step (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff
        (x := x0+j) hg2' (hconst j hj)
      have hA := lane_div_value (d := d) (R:=R) (u:=u) (T:=T) (N:=N) hne (hconst j hj)
      have hdA : g j ∣ A j := Nat.gcd_dvd_left _ _
      refine ⟨?_, ?_, hdA, hdB⟩
      · have e : N + (x0 + (j+1)) = N + (x0+j) + 1 := by ring
        dsimp [A]; rw [e]; exact hA
      · exact hB
  -- the scaled value and slope identities
  have hU : ∀ j, j ≤ R + 1 → A j * P j = A 0 + (M 0 + R) * S1 j + S2 j := by
    intro j
    induction j with
    | zero => intro _; simp [P, S1, S2]
    | succ j ih =>
      intro hj
      have hrec := ih (by omega)
      rcases hstep j (by omega) with ⟨hadd, hdiv'⟩
      by_cases hg1' : g j = 1
      · obtain ⟨hA, _⟩ := hadd hg1'
        have h1 : A (j+1) * P (j+1) = (A j + M j + R) * P j := by
          rw [hP, hA, hg1', mul_one]
        have h2 : A 0 + (M 0 + R) * S1 (j+1) + S2 (j+1)
            = A 0 + (M 0 + R) * S1 j + S2 j + (M 0 + j + R) * P j := by
          rw [hS1, hS2, if_pos hg1', if_pos hg1']; ring
        rw [h1, h2, ← hrec, hMj j]; ring
      · obtain ⟨hA, _, hdA, _⟩ := hdiv' hg1'
        have h1 : A (j+1) * P (j+1) = A j * P j := by
          rw [hP, hA]
          calc (A j / g j) * (P j * g j) = (A j / g j * g j) * P j := by ring
            _ = A j * P j := by rw [Nat.div_mul_cancel hdA]
        have h2 : A 0 + (M 0 + R) * S1 (j+1) + S2 (j+1)
            = A 0 + (M 0 + R) * S1 j + S2 j := by
          rw [hS1, hS2, if_neg hg1', if_neg hg1']; ring
        rw [h1, h2]; exact hrec
  have hG : ∀ j, j ≤ R + 1 → B j * P j = T * S1 j := by
    intro j
    induction j with
    | zero => intro _; simp [P, S1, B, hx0]
    | succ j ih =>
      intro hj
      have hrec := ih (by omega)
      rcases hstep j (by omega) with ⟨hadd, hdiv'⟩
      by_cases hg1' : g j = 1
      · obtain ⟨_, hB⟩ := hadd hg1'
        have h1 : B (j+1) * P (j+1) = (B j + T) * P j := by
          rw [hP, hB, hg1', mul_one]
        have h2 : T * S1 (j+1) = T * S1 j + T * P j := by
          rw [hS1, if_pos hg1']; ring
        rw [h1, h2, ← hrec]; ring
      · obtain ⟨_, hB, _, hdB⟩ := hdiv' hg1'
        have h1 : B (j+1) * P (j+1) = B j * P j := by
          rw [hP, hB]
          calc (B j / g j) * (P j * g j) = (B j / g j * g j) * P j := by ring
            _ = B j * P j := by rw [Nat.div_mul_cancel hdB]
        have h2 : T * S1 (j+1) = T * S1 j := by rw [hS1, if_neg hg1']; ring
        rw [h1, h2]; exact hrec
  -- the two addition lanes are the only ones, so `S1 j = 2` and `S2 j = 1` for `j ≥ 2`
  have hS1two : ∀ j, 2 ≤ j → j ≤ R + 1 → S1 j = 2 := by
    intro j hj1 hj2
    have hgen : ∀ b a, a ≤ b → (∀ i, a ≤ i → i < b → g i ≠ 1) → S1 b = S1 a := by
      intro b
      induction b with
      | zero =>
        intro a hab h
        have ha : a = 0 := by omega
        rw [ha]
      | succ b ih =>
        intro a hab h
        by_cases hab' : a ≤ b
        · have hb : g b ≠ 1 := h b hab' (by omega)
          have ih' : S1 b = S1 a := ih a hab' (fun i hi1 hi2 => h i hi1 (by omega))
          rw [hS1, if_neg hb, ih']; omega
        · have ha : a = b + 1 := by omega
          rw [ha]
    have hbase : S1 2 = 2 := by
      have e1 : S1 2 = S1 1 + (if g 1 = 1 then P 1 else 0) := hS1 1
      have e0 : S1 1 = S1 0 + (if g 0 = 1 then P 0 else 0) := hS1 0
      have hP0 : P 0 = 1 := by simp [P]
      have hP1 : P 1 = 1 := by rw [hP 0, hP0, hg0, mul_one]
      have hS10 : S1 0 = 0 := by simp [S1]
      rw [e1, e0, if_pos hg1, if_pos hg0, hP1, hP0, hS10]
    rw [hgen j 2 hj1 (fun i hi1 hi2 => by
      have : g i ≠ 1 := by
        have h2 := hg2 i (by omega) (by omega)
        omega
      exact this)]
    exact hbase
  have hS2one : ∀ j, 2 ≤ j → j ≤ R + 1 → S2 j = 1 := by
    intro j hj1 hj2
    have hgen : ∀ b a, a ≤ b → (∀ i, a ≤ i → i < b → g i ≠ 1) → S2 b = S2 a := by
      intro b
      induction b with
      | zero =>
        intro a hab h
        have ha : a = 0 := by omega
        rw [ha]
      | succ b ih =>
        intro a hab h
        by_cases hab' : a ≤ b
        · have hb : g b ≠ 1 := h b hab' (by omega)
          have ih' : S2 b = S2 a := ih a hab' (fun i hi1 hi2 => h i hi1 (by omega))
          rw [hS2, if_neg hb, ih']; omega
        · have ha : a = b + 1 := by omega
          rw [ha]
    have hbase : S2 2 = 1 := by
      have e1 : S2 2 = S2 1 + (if g 1 = 1 then 1 * P 1 else 0) := hS2 1
      have e0 : S2 1 = S2 0 + (if g 0 = 1 then 0 * P 0 else 0) := hS2 0
      have hP0 : P 0 = 1 := by simp [P]
      have hP1 : P 1 = 1 := by rw [hP 0, hP0, hg0, mul_one]
      have hS20 : S2 0 = 0 := by simp [S2]
      rw [e1, e0, if_pos hg1, if_pos hg0, hP1, hP0, hS20]
    rw [hgen j 2 hj1 (fun i hi1 hi2 => by
      have : g i ≠ 1 := by
        have h2 := hg2 i (by omega) (by omega)
        omega
      exact this)]
    exact hbase
  -- the excursion identity at the reset lane `R+1`
  have hreset : T * A (R+1) = B (R+1) * M (R+1) := hres.2.2
  have hkey : A 0 + R * S1 (R+1) + S2 (R+1) = (R+1) * S1 (R+1) := by
    have h : T * (A (R+1) * P (R+1)) = (B (R+1) * P (R+1)) * M (R+1) := by
      have h1 : T * (A (R+1) * P (R+1)) = (T * A (R+1)) * P (R+1) := by ring
      have h2 : (B (R+1) * P (R+1)) * M (R+1) = (B (R+1) * M (R+1)) * P (R+1) := by ring
      rw [h1, h2, hreset]
    rw [hU (R+1) le_rfl, hG (R+1) le_rfl] at h
    have h' : T * (A 0 + (M 0 + R) * S1 (R+1) + S2 (R+1)) = T * (S1 (R+1) * (M 0 + (R+1))) := by
      have h3 : T * S1 (R+1) * M (R+1) = T * (S1 (R+1) * (M 0 + (R+1))) := by
        rw [hMj (R+1)]; ring
      rw [h3] at h; exact h
    have h'' := Nat.eq_of_mul_eq_mul_left hT h'
    have e1 : A 0 + (M 0 + R) * S1 (R+1) + S2 (R+1)
        = (A 0 + R * S1 (R+1) + S2 (R+1)) + M 0 * S1 (R+1) := by ring
    have e2 : S1 (R+1) * (M 0 + (R+1)) = (R+1) * S1 (R+1) + M 0 * S1 (R+1) := by ring
    rw [e1, e2] at h''
    exact Nat.add_right_cancel h''
  have hc1 : A 0 = 1 := by
    have h := hkey
    rw [hS1two (R+1) (by omega) le_rfl, hS2one (R+1) (by omega) le_rfl] at h
    omega
  -- the value at the second addition lane
  have hA2 : A 2 = 2 * (M 0 + R + 1) := by
    have hA1 : A 1 = A 0 + M 0 + R := by
      obtain ⟨hA, _⟩ := (hstep 0 (by omega)).1 hg0
      exact hA
    have hA2' : A 2 = A 1 + M 1 + R := by
      obtain ⟨hA, _⟩ := (hstep 1 (by omega)).1 hg1
      exact hA
    have hM1 : M 1 = M 0 + 1 := hMj 1
    rw [hA2', hA1, hM1, hc1]; ring
  -- every divisor `g j` (`2 ≤ j ≤ R`) divides `2 * (R + 1 - j)`
  have hgdvd : ∀ j, 2 ≤ j → j ≤ R → g j ∣ 2 * (R + 1 - j) := by
    intro j hj1 hj2
    have hdA : g j ∣ A j := Nat.gcd_dvd_left _ _
    have hdM : g j ∣ M j := Nat.gcd_dvd_right _ _
    have hAP : A j * P j = 2 * (M 0 + R + 1) := by
      rw [hU j (by omega), hS1two j (by omega) (by omega), hS2one j (by omega) (by omega), hc1]
      ring
    have h1 : g j ∣ 2 * (M 0 + R + 1) := by
      rw [← hAP]; exact dvd_mul_of_dvd_left hdA (P j)
    have h2 : g j ∣ 2 * (M 0 + j) := by
      rw [hMj j] at hdM
      exact dvd_mul_of_dvd_right hdM 2
    have h3 : g j ∣ 2 * (M 0 + R + 1) - 2 * (M 0 + j) := Nat.dvd_sub h1 h2
    have h4 : 2 * (M 0 + R + 1) - 2 * (M 0 + j) = 2 * (R + 1 - j) := by omega
    rwa [h4] at h3
  -- the last divisor is `2` and the previous one is even
  have hR2 : g R = 2 := by
    have h1 : g R ∣ 2 := by
      have h := hgdvd R (by omega) le_rfl
      have e : 2 * (R + 1 - R) = 2 := by omega
      rwa [e] at h
    have h2 : 2 ≤ g R := hg2 R (by omega) le_rfl
    have h3 : g R ≤ 2 := Nat.le_of_dvd (by omega) h1
    omega
  have hR1even : 2 ∣ g (R-1) := by
    have h1 : g (R-1) ∣ 4 := by
      have h := hgdvd (R-1) (by omega) (by omega)
      have e : 2 * (R + 1 - (R-1)) = 4 := by omega
      rwa [e] at h
    have h2 : 2 ≤ g (R-1) := hg2 (R-1) (by omega) (by omega)
    have h3 : g (R-1) ≤ 4 := Nat.le_of_dvd (by omega) h1
    have h4 : g (R-1) = 2 ∨ g (R-1) = 3 ∨ g (R-1) = 4 := by omega
    rcases h4 with h | h | h
    · simp [h]
    · exfalso; rw [h] at h1; exact absurd h1 (by decide)
    · simp [h]
  have hMR : 2 ∣ M R := by
    have h : g R ∣ M R := Nat.gcd_dvd_right (A R) (M R)
    rw [hR2] at h
    exact h
  have hMR1 : 2 ∣ M (R-1) := by
    have h : g (R-1) ∣ M (R-1) := Nat.gcd_dvd_right (A (R-1)) (M (R-1))
    exact hR1even.trans h
  have hMeq : M R = M (R-1) + 1 := by
    have h := hMj R
    have h' := hMj (R-1)
    omega
  omega

/-- **A prime dividing the last divisor before a reset cannot divide the divisor at the same
distance.**  Let the trailing run of division lanes before a reset have length `t`, and let
the divisor of the lane immediately before the reset be divisible by the prime `p`.  If
`t ≥ p`, then the divisor of the lane at distance `p` has a prime factor different from
`p`.  Indeed the scaled value of the excursion is constant on the trailing run, so the
divisor at distance `j` divides `S1 * j`, where `S1` is the sum of the products of the
divisors before the addition lanes; at `j = 1` this gives `p ∣ S1`, and at `j = p` the
moduli rule out `p` again. -/
theorem trailing_prime_shift (hT : 0 < T)
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    {x0 n t p : ℕ} (hx0 : (d x0).val = 0)
    (hadd0 : ∀ k, (sequence R u (N+x0+k*T)).gcd (N+x0+k*T+2) = 1)
    (hlanes : ∀ j, 1 ≤ j → j < n → ∃ g, ∀ k,
      (sequence R u (N+(x0+j)+k*T)).gcd (N+(x0+j)+k*T+2) = g)
    (hres : 0 < (d (x0+n)).val ∧ (d (x0+n+1)).val = 0 ∧
      T * sequence R u (N+(x0+n)) = (d (x0+n)).val * (N+(x0+n)+2))
    (ht : 1 ≤ t) (htn : t ≤ n) (hp : p.Prime) (hpt : p ≤ t)
    (htrail : ∀ i, 1 ≤ i → i ≤ t → ∃ g, 2 ≤ g ∧
      ∀ k, (sequence R u (N+(x0+n-i)+k*T)).gcd (N+(x0+n-i)+k*T+2) = g)
    (hlast : p ∣ (sequence R u (N+(x0+n-1))).gcd (N+(x0+n-1)+2)) :
    ∃ q, q.Prime ∧ q ≠ p ∧ q ∣ (sequence R u (N+(x0+n-p))).gcd (N+(x0+n-p)+2) ∧
    T / (d (x0+n)).val.gcd T ∣
      (Finset.range n).prod (fun j => (sequence R u (N+(x0+j))).gcd (N+(x0+j)+2)) := by
  have hp2 : 2 ≤ p := hp.two_le
  let A : ℕ → ℕ := fun j => sequence R u (N + (x0 + j))
  let B : ℕ → ℕ := fun j => (d (x0 + j)).val
  let M : ℕ → ℕ := fun j => N + (x0 + j) + 2
  let g : ℕ → ℕ := fun j => (A j).gcd (M j)
  let P : ℕ → ℕ := fun j => (Finset.range j).prod (fun i => g i)
  let S1 : ℕ → ℕ := fun j => (Finset.range j).sum (fun i => if g i = 1 then P i else 0)
  let S2 : ℕ → ℕ := fun j => (Finset.range j).sum (fun i => if g i = 1 then i * P i else 0)
  have hMj : ∀ j, M j = M 0 + j := fun j => by dsimp [M]; ring
  have hP : ∀ j, P (j+1) = P j * g j := fun j => by simp [P, Finset.prod_range_succ]
  have hS1 : ∀ j, S1 (j+1) = S1 j + (if g j = 1 then P j else 0) :=
    fun j => by simp [S1, Finset.sum_range_succ]
  have hS2 : ∀ j, S2 (j+1) = S2 j + (if g j = 1 then j * P j else 0) :=
    fun j => by simp [S2, Finset.sum_range_succ]
  have hg0 : g 0 = 1 := by
    have h := hadd0 0
    simpa [g, A, M] using h
  have hconst : ∀ j, j < n → ∀ k,
      (sequence R u (N+(x0+j)+k*T)).gcd (N+(x0+j)+k*T+2) = g j := by
    intro j hj k
    by_cases hj0 : j = 0
    · subst hj0; rw [hg0]; exact hadd0 k
    · obtain ⟨gg, hgg⟩ := hlanes j (by omega) hj
      have hk0 := hgg 0
      simp only [zero_mul, add_zero] at hk0
      have hgg' : gg = g j := hk0.symm
      rw [← hgg']; exact hgg k
  have hstep : ∀ j, j < n →
      (g j = 1 → A (j+1) = A j + M j + R ∧ B (j+1) = B j + T) ∧
      (g j ≠ 1 → A (j+1) = A j / g j ∧ B (j+1) = B j / g j ∧ g j ∣ A j ∧ g j ∣ B j) := by
    intro j hj
    refine ⟨fun h1 => ?_, fun hne => ?_⟩
    · obtain ⟨hB, hA⟩ := lane_add (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff
        (x := x0+j) (fun k => (hconst j hj k).trans h1)
      refine ⟨?_, ?_⟩
      · have e : N + (x0 + (j+1)) = N + (x0+j) + 1 := by ring
        dsimp [A, M]; rw [e]; exact hA
      · exact hB
    · have hgpos : 0 < g j := Nat.gcd_pos_of_pos_right _ (by
        have : 0 < M j := by dsimp [M]; omega
        exact this)
      have hg2' : 2 ≤ g j := by omega
      obtain ⟨hdB, hB⟩ := lane_div_step (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff
        (x := x0+j) hg2' (hconst j hj)
      have hA := lane_div_value (d := d) (R:=R) (u:=u) (T:=T) (N:=N) hne (hconst j hj)
      have hdA : g j ∣ A j := Nat.gcd_dvd_left _ _
      refine ⟨?_, ?_, hdA, hdB⟩
      · have e : N + (x0 + (j+1)) = N + (x0+j) + 1 := by ring
        dsimp [A]; rw [e]; exact hA
      · exact hB
  have hU : ∀ j, j ≤ n → A j * P j = A 0 + (M 0 + R) * S1 j + S2 j := by
    intro j
    induction j with
    | zero => intro _; simp [P, S1, S2]
    | succ j ih =>
      intro hj
      have hrec := ih (by omega)
      rcases hstep j (by omega) with ⟨hadd, hdiv'⟩
      by_cases hg1' : g j = 1
      · obtain ⟨hA, _⟩ := hadd hg1'
        have h1 : A (j+1) * P (j+1) = (A j + M j + R) * P j := by
          rw [hP, hA, hg1', mul_one]
        have h2 : A 0 + (M 0 + R) * S1 (j+1) + S2 (j+1)
            = A 0 + (M 0 + R) * S1 j + S2 j + (M 0 + j + R) * P j := by
          rw [hS1, hS2, if_pos hg1', if_pos hg1']; ring
        rw [h1, h2, ← hrec, hMj j]; ring
      · obtain ⟨hA, _, hdA, _⟩ := hdiv' hg1'
        have h1 : A (j+1) * P (j+1) = A j * P j := by
          rw [hP, hA]
          calc (A j / g j) * (P j * g j) = (A j / g j * g j) * P j := by ring
            _ = A j * P j := by rw [Nat.div_mul_cancel hdA]
        have h2 : A 0 + (M 0 + R) * S1 (j+1) + S2 (j+1)
            = A 0 + (M 0 + R) * S1 j + S2 j := by
          rw [hS1, hS2, if_neg hg1', if_neg hg1']; ring
        rw [h1, h2]; exact hrec
  have hG : ∀ j, j ≤ n → B j * P j = T * S1 j := by
    intro j
    induction j with
    | zero => intro _; simp [P, S1, B, hx0]
    | succ j ih =>
      intro hj
      have hrec := ih (by omega)
      rcases hstep j (by omega) with ⟨hadd, hdiv'⟩
      by_cases hg1' : g j = 1
      · obtain ⟨_, hB⟩ := hadd hg1'
        have h1 : B (j+1) * P (j+1) = (B j + T) * P j := by
          rw [hP, hB, hg1', mul_one]
        have h2 : T * S1 (j+1) = T * S1 j + T * P j := by
          rw [hS1, if_pos hg1']; ring
        rw [h1, h2, ← hrec]; ring
      · obtain ⟨_, hB, _, hdB⟩ := hdiv' hg1'
        have h1 : B (j+1) * P (j+1) = B j * P j := by
          rw [hP, hB]
          calc (B j / g j) * (P j * g j) = (B j / g j * g j) * P j := by ring
            _ = B j * P j := by rw [Nat.div_mul_cancel hdB]
        have h2 : T * S1 (j+1) = T * S1 j := by rw [hS1, if_neg hg1']; ring
        rw [h1, h2]; exact hrec
  have hreset : T * A n = B n * M n := hres.2.2
  have hAnP : A n * P n = S1 n * M n := by
    have h : T * (A n * P n) = (B n * P n) * M n := by
      have h1 : T * (A n * P n) = (T * A n) * P n := by ring
      have h2 : (B n * P n) * M n = (B n * M n) * P n := by ring
      rw [h1, h2, hreset]
    rw [hG n le_rfl] at h
    have h3 : T * (A n * P n) = T * (S1 n * M n) := by
      have h4 : T * S1 n * M n = T * (S1 n * M n) := by ring
      rw [h4] at h; exact h
    exact Nat.eq_of_mul_eq_mul_left hT h3
  -- on the trailing run `S1` and `S2` are constant
  have hS1tr : ∀ j, n - t ≤ j → j ≤ n → S1 j = S1 n := by
    intro j hj1 hj2
    have hgen : ∀ b a, a ≤ b → (∀ i, a ≤ i → i < b → g i ≠ 1) → S1 b = S1 a := by
      intro b
      induction b with
      | zero =>
        intro a hab h
        have ha : a = 0 := by omega
        rw [ha]
      | succ b ih =>
        intro a hab h
        by_cases hab' : a ≤ b
        · have hb : g b ≠ 1 := h b hab' (by omega)
          have ih' : S1 b = S1 a := ih a hab' (fun i hi1 hi2 => h i hi1 (by omega))
          rw [hS1, if_neg hb, ih']; omega
        · have ha : a = b + 1 := by omega
          rw [ha]
    have hgen' : ∀ j', n - t ≤ j' → j' ≤ n → S1 j' = S1 (n - t) := by
      intro j' hj1 hj2
      refine hgen j' (n - t) hj1 (fun i hi1 hi2 => ?_)
      obtain ⟨gg, hgg1, hgg2⟩ := htrail (n - i) (by omega) (by omega)
      have hk0 := hgg2 0
      simp only [zero_mul, add_zero] at hk0
      have he : x0 + n - (n - i) = x0 + i := by omega
      rw [he] at hk0
      have hgj : gg = g i := hk0.symm
      omega
    rw [hgen' j hj1 hj2, hgen' n (by omega) le_rfl]
  have hS2tr : ∀ j, n - t ≤ j → j ≤ n → S2 j = S2 n := by
    intro j hj1 hj2
    have hgen : ∀ b a, a ≤ b → (∀ i, a ≤ i → i < b → g i ≠ 1) → S2 b = S2 a := by
      intro b
      induction b with
      | zero =>
        intro a hab h
        have ha : a = 0 := by omega
        rw [ha]
      | succ b ih =>
        intro a hab h
        by_cases hab' : a ≤ b
        · have hb : g b ≠ 1 := h b hab' (by omega)
          have ih' : S2 b = S2 a := ih a hab' (fun i hi1 hi2 => h i hi1 (by omega))
          rw [hS2, if_neg hb, ih']; omega
        · have ha : a = b + 1 := by omega
          rw [ha]
    have hgen' : ∀ j', n - t ≤ j' → j' ≤ n → S2 j' = S2 (n - t) := by
      intro j' hj1 hj2
      refine hgen j' (n - t) hj1 (fun i hi1 hi2 => ?_)
      obtain ⟨gg, hgg1, hgg2⟩ := htrail (n - i) (by omega) (by omega)
      have hk0 := hgg2 0
      simp only [zero_mul, add_zero] at hk0
      have he : x0 + n - (n - i) = x0 + i := by omega
      rw [he] at hk0
      have hgj : gg = g i := hk0.symm
      omega
    rw [hgen' j hj1 hj2, hgen' n (by omega) le_rfl]
  -- the divisor at distance `i` divides `S1 n * i`
  have hgdvd : ∀ i, 1 ≤ i → i ≤ t → g (n - i) ∣ S1 n * i := by
    intro i hi1 hi2
    have hj : n - i < n := by omega
    have hdA : g (n-i) ∣ A (n-i) := Nat.gcd_dvd_left _ _
    have hdM : g (n-i) ∣ M (n-i) := Nat.gcd_dvd_right _ _
    have hAP : A (n-i) * P (n-i) = S1 n * M n := by
      have h6 : A (n-i) * P (n-i) = A 0 + (M 0 + R) * S1 n + S2 n := by
        rw [hU (n-i) (by omega), hS1tr (n-i) (by omega) (by omega),
          hS2tr (n-i) (by omega) (by omega)]
      have h7 : A n * P n = A 0 + (M 0 + R) * S1 n + S2 n := by
        rw [hU n le_rfl, hS1tr n (by omega) le_rfl, hS2tr n (by omega) le_rfl]
      rw [h6, ← h7, hAnP]
    have h1 : g (n-i) ∣ S1 n * M n := by
      rw [← hAP]; exact dvd_mul_of_dvd_left hdA (P (n-i))
    have h2 : g (n-i) ∣ S1 n * M (n-i) := dvd_mul_of_dvd_right hdM (S1 n)
    have h3 : g (n-i) ∣ S1 n * M n - S1 n * M (n-i) := Nat.dvd_sub h1 h2
    have h4 : S1 n * M n - S1 n * M (n-i) = S1 n * i := by
      have h5 : M n = M (n-i) + i := by
        calc M n = M 0 + n := hMj n
          _ = M 0 + ((n - i) + i) := by
            have h6 : n = (n - i) + i := by omega
            exact congrArg (fun z => M 0 + z) h6
          _ = M (n-i) + i := by rw [hMj (n-i)]; ring
      rw [h5, mul_add]; omega
    rwa [h4] at h3
  -- `p ∣ S1 n` from the last divisor, and `p ∤ g (n-p)` from the moduli
  have hlast' : p ∣ g (n-1) := by
    have e : N + (x0 + n - 1) = N + (x0 + (n-1)) := by omega
    rw [e] at hlast
    exact hlast
  have hpS1 : p ∣ S1 n := by
    have h1 : p ∣ g (n-1) := hlast'
    have h2 : g (n-1) ∣ S1 n := by simpa using hgdvd 1 (by omega) ht
    exact h1.trans h2
  have hpM1 : p ∣ M (n-1) := by
    have h : g (n-1) ∣ M (n-1) := Nat.gcd_dvd_right _ _
    exact hlast'.trans h
  have hpgp : ¬ p ∣ g (n-p) := by
    intro hpd
    have hM2 : p ∣ M (n-p) := hpd.trans (Nat.gcd_dvd_right _ _)
    have h3 : p ∣ M (n-1) - M (n-p) := Nat.dvd_sub hpM1 hM2
    have h4 : M (n-1) - M (n-p) = p - 1 := by
      have h6 : M (n-1) = M (n-p) + (p-1) := by
        have h7 : n - 1 = (n - p) + (p - 1) := by omega
        rw [hMj (n-1), hMj (n-p), h7]; ring
      omega
    rw [h4] at h3
    have h5 : p ≤ p - 1 := Nat.le_of_dvd (by omega) h3
    omega
  have hgp : 2 ≤ g (n-p) := by
    obtain ⟨gg, hgg1, hgg2⟩ := htrail p (by omega) hpt
    have hk0 := hgg2 0
    simp only [zero_mul, add_zero] at hk0
    have he : x0 + n - p = x0 + (n - p) := by omega
    rw [he] at hk0
    have hgj : gg = g (n - p) := hk0.symm
    omega
  have hcop : (g (n-p)).Coprime p := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    have h2 : 1 < (g (n-p)).gcd p := by
      have : 0 < (g (n-p)).gcd p := Nat.gcd_pos_of_pos_right _ (by omega)
      omega
    obtain ⟨q, hq, hq'⟩ := Nat.exists_prime_and_dvd h2.ne'
    have hq1 : q ∣ g (n-p) := hq'.trans (Nat.gcd_dvd_left _ _)
    have hq2 : q ∣ p := hq'.trans (Nat.gcd_dvd_right _ _)
    have hq3 : q = p := by
      rcases hp.eq_one_or_self_of_dvd q hq2 with h | h
      · exact absurd h hq.ne_one
      · exact h
    exact hpgp (hq3 ▸ hq1)
  have hgpS1 : g (n-p) ∣ S1 n := by
    have h1 : g (n-p) ∣ S1 n * p := hgdvd p (by omega) hpt
    rw [mul_comm] at h1
    exact hcop.dvd_of_dvd_mul_left h1
  -- the reset denominator times the last divisor divides the product of all divisors
  have hbs : B n * P n = T * S1 n := hG n le_rfl
  have hcop : (B n / (B n).gcd T).Coprime (T / (B n).gcd T) := by
    have hpos : 0 < (B n).gcd T := Nat.gcd_pos_of_pos_right _ hT
    exact Nat.coprime_div_gcd_div_gcd hpos
  have hb'q : (B n / (B n).gcd T) * P n = (T / (B n).gcd T) * S1 n := by
    have hh1 : (B n).gcd T ∣ B n := Nat.gcd_dvd_left _ _
    have hh2 : (B n).gcd T ∣ T := Nat.gcd_dvd_right _ _
    have e1 : B n = (B n).gcd T * (B n / (B n).gcd T) :=
      (Nat.div_mul_cancel hh1).symm.trans (mul_comm _ _)
    have e2 : T = (B n).gcd T * (T / (B n).gcd T) :=
      (Nat.div_mul_cancel hh2).symm.trans (mul_comm _ _)
    have hpos : 0 < (B n).gcd T := Nat.gcd_pos_of_pos_right _ hT
    have h1' : (B n).gcd T * ((B n / (B n).gcd T) * P n)
        = (B n).gcd T * ((T / (B n).gcd T) * S1 n) := by
      calc (B n).gcd T * ((B n / (B n).gcd T) * P n)
          = ((B n).gcd T * (B n / (B n).gcd T)) * P n := by ring
        _ = B n * P n := by rw [← e1]
        _ = T * S1 n := hbs
        _ = ((B n).gcd T * (T / (B n).gcd T)) * S1 n := by conv_lhs => rw [e2]
        _ = (B n).gcd T * ((T / (B n).gcd T) * S1 n) := by ring
    exact Nat.eq_of_mul_eq_mul_left hpos h1'
  have hqP : T / (B n).gcd T ∣ P n :=
    hcop.symm.dvd_of_dvd_mul_left (by rw [hb'q]; exact dvd_mul_right _ _)
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (by omega : g (n-p) ≠ 1)
  refine ⟨q, hq, ?_, ?_, ?_⟩
  · intro hqp
    exact hpgp (hqp ▸ hqd)
  · have e : N + (x0 + n - p) = N + (x0 + (n-p)) := by omega
    rw [e]
    exact hqd
  · have hprod : (Finset.range n).prod (fun j => (sequence R u (N+(x0+j))).gcd (N+(x0+j)+2))
        = P n := rfl
    rw [hprod]
    exact hqP

/-- On a lane with a nonzero determinant, all prime factors of the determinant divide `T`.
Otherwise the two progressions vanish simultaneously modulo such a prime at some translate,
but the fixed gcd divides `T`. -/
theorem lane_prime_support (hu : 0 < u) (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    (x : ℕ) {D : ℕ} (hD : 0 < D)
    (he : T * sequence R u (N+x) = (d x).val * (N+x+2) + D) :
    ∀ p : ℕ, p.Prime → p ∣ D → p ∣ T := by
  intro p hp hpD
  by_contra hpt
  rcases lane_trichotomy hper haff hu x with ⟨g, hg⟩ | ⟨_, _, hr⟩
  · let A := sequence R u (N+x)
    let B := (d x).val
    let M := N+x+2
    have hgcd (k : ℕ) : (A + k*B).gcd (M + k*T) = g := by
      dsimp [A, B, M]
      rw [← affine hper haff x k, Nat.add_right_comm (N+x) 2 (k*T)]
      exact hg k
    have hdet : (p : ℤ) ∣ (B : ℤ) * M - (T : ℤ) * A := by
      have h : (T : ℤ) * A = (B : ℤ) * M + (D : ℤ) := by exact_mod_cast he
      have hd : (p : ℤ) ∣ (D : ℤ) := by exact_mod_cast hpD
      rw [h, show (B : ℤ) * M - ((B : ℤ) * M + D) = -(D : ℤ) by ring]
      exact hd.neg_right
    obtain ⟨k, hm, ha⟩ := exists_common_zero_of_prime_dvd
      (A := M) (B := T) (M := A) (T := B) (d := 1) hp
      (by simpa only [Nat.div_one] using hpt) (by simpa only [Nat.div_one] using hdet)
    simp only [Nat.div_one] at hm ha
    have hpg := Nat.dvd_gcd ha hm
    rw [hgcd, fixed_divisor_eq hgcd] at hpg
    exact hpt (hpg.trans dvd_of_fixed.2.2.2)
  · omega

/-- **The value of a flat adding lane forces `c + R - 1` to be `T`-smooth.**  The lane right
after a flat adding lane has the slope `T`, the value `c + M + R` and the modulus `M + 1`, so
its determinant is `T * (c + R - 1)`, and every prime factor of a positive determinant of a
lane divides `T`.  Along a chain the value after a reset is the value of the next flat lane,
so `c` and `c + R - 1` must both be `T`-smooth at every flat adding lane. -/
theorem flat_value_smooth (hR : 4 ≤ R) (hT : 0 < T) (hu : 0 < u)
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    {x : ℕ} (hflat : (d x).val = 0)
    (hadd : ∀ k, (sequence R u (N+x+k*T)).gcd (N+x+k*T+2) = 1)
    {q : ℕ} (hq : q.Prime) (hdvd : q ∣ sequence R u (N+x) + (R - 1)) : q ∣ T := by
  obtain ⟨hB, hA⟩ := lane_add (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff hadd
  rw [hflat, zero_add] at hB
  have hpos : 0 < sequence R u (N+x) := positive hu R (N+x)
  have hpos : 0 < sequence R u (N+x) := positive hu R (N+x)
  have he : T * sequence R u (N+x+1) =
      (d (x+1)).val * (N+x+1+2) + T * (sequence R u (N+x) + (R - 1)) := by
    have h1 : sequence R u (N+x) + (N + x + 2) + R
        = (N + x + 1 + 2) + (sequence R u (N+x) + (R - 1)) := by omega
    rw [hA, hB, h1]; ring
  have hD : 0 < T * (sequence R u (N+x) + (R - 1)) := Nat.mul_pos hT (by omega)
  have hqD : q ∣ T * (sequence R u (N+x) + (R - 1)) := dvd_mul_of_dvd_right hdvd T
  exact lane_prime_support (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hu hper haff (x+1) hD he q hq hqD

/-- **A run of additions from a flat lane forces the whole family of values
`c + kR - k(k+1)/2` to be `T`-smooth.**  If the lanes `x0, x0+1, ..., x0+k-1` all add and
`x0` is flat with value `c`, then the determinant of the lane `x0+k` is
`T * (c + ∑_{j<k} (R-1-j))`, so every prime factor of `c + ∑_{j<k} (R-1-j)` divides `T`
(`lane_prime_support`).  For `k = 1` this is `flat_value_smooth`; for `k = 2` it says that
`c + 2R - 3` is `T`-smooth, and so on. -/
theorem add_run_smooth (hR : 4 ≤ R) (hT : 0 < T) (hu : 0 < u)
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    {x0 k : ℕ} (hk : k ≤ R - 1) (hflat : (d x0).val = 0)
    (hadd : ∀ j, j < k → ∀ i, (sequence R u (N+(x0+j)+i*T)).gcd (N+(x0+j)+i*T+2) = 1)
    {q : ℕ} (hq : q.Prime)
    (hdvd : q ∣ sequence R u (N+x0) + (Finset.range k).sum (fun j => R - 1 - j)) :
    q ∣ T := by
  let c := sequence R u (N+x0)
  let M0 := N + x0 + 2
  -- the slope after `j` additions is `j * T`
  have hB : ∀ j, j ≤ k → (d (x0+j)).val = j * T := by
    intro j
    induction j with
    | zero =>
      intro _
      have e : x0 + 0 = x0 := by ring
      rw [e, Nat.zero_mul]; exact hflat
    | succ j ih =>
      intro hj
      obtain ⟨hB', _⟩ := lane_add (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff
        (x := x0+j) (hadd j (by omega))
      have e : x0 + (j+1) = (x0 + j) + 1 := by ring
      rw [e, hB', ih (by omega)]; ring
  -- the determinant identity by induction on `j`
  have hdet : ∀ j, j ≤ k → T * sequence R u (N+(x0+j)) =
      (d (x0+j)).val * (N+(x0+j)+2) + T * (c + (Finset.range j).sum (fun i => R - 1 - i)) := by
    intro j
    induction j with
    | zero =>
      intro _
      have e : x0 + 0 = x0 := by ring
      have hs : (Finset.range 0).sum (fun i => R - 1 - i) = 0 := rfl
      rw [e, hflat, hs]
      dsimp [c]; ring
    | succ j ih =>
      intro hj
      have hj' : j ≤ k := by omega
      obtain ⟨hB', hA'⟩ := lane_add (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff
        (x := x0+j) (hadd j (by omega))
      have hrec := ih hj'
      have hsum : (Finset.range (j+1)).sum (fun i => R - 1 - i)
          = (Finset.range j).sum (fun i => R - 1 - i) + (R - 1 - j) := Finset.sum_range_succ _ j
      have e : x0 + (j+1) = (x0 + j) + 1 := by ring
      have eN : N + ((x0 + j) + 1) = N + (x0 + j) + 1 := by ring
      have eM1 : N + (x0 + j) + 1 + 2 = M0 + (j+1) := by dsimp [M0]; ring
      have eM0 : N + (x0 + j) + 2 = M0 + j := by dsimp [M0]; ring
      have hRj : j + 1 + (R - 1 - j) = R := by omega
      have hB1 : (d (x0 + j + 1)).val = (j + 1) * T := by
        rw [← e]; exact hB (j+1) hj
      rw [e, eN, hsum]
      calc T * sequence R u (N + (x0 + j) + 1)
          = T * (sequence R u (N + (x0 + j)) + (N + (x0 + j) + 2) + R) := by rw [hA']
        _ = T * sequence R u (N + (x0 + j)) + T * (M0 + j) + T * R := by rw [eM0]; ring
        _ = ((d (x0 + j)).val * (M0 + j) + T * (c + (Finset.range j).sum (fun i => R - 1 - i)))
              + T * (M0 + j) + T * R := by rw [hrec, eM0]
        _ = (j + 1) * T * (M0 + j) + T * R
              + T * (c + (Finset.range j).sum (fun i => R - 1 - i)) := by rw [hB j hj']; ring
        _ = (j + 1) * T * (M0 + j) + T * (j + 1 + (R - 1 - j))
              + T * (c + (Finset.range j).sum (fun i => R - 1 - i)) := by rw [hRj]
        _ = (j + 1) * T * (M0 + (j + 1))
              + T * (c + ((Finset.range j).sum (fun i => R - 1 - i) + (R - 1 - j))) := by ring
        _ = (d (x0 + j + 1)).val * (N + (x0 + j) + 1 + 2)
              + T * (c + ((Finset.range j).sum (fun i => R - 1 - i) + (R - 1 - j))) := by
            rw [eM1, hB1]
  have hD : 0 < T * (c + (Finset.range k).sum (fun j => R - 1 - j)) := by
    have hc : 0 < c := positive hu R (N+x0)
    exact Nat.mul_pos hT (by omega)
  have hqD : q ∣ T * (c + (Finset.range k).sum (fun j => R - 1 - j)) :=
    dvd_mul_of_dvd_right hdvd T
  exact lane_prime_support (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hu hper haff (x0+k)
    hD (hdet k le_rfl) q hq hqD

/-- **A lane whose modulus is coprime to `T` is an addition lane.**  The lane divisor is the
fixed divisor, hence divides `T`, and it divides the modulus.  This is the
"Jacobsthal-type" constraint: along a run of consecutive moduli, every modulus coprime to
`T` is an addition lane, and every division lane has a modulus sharing a prime with `T`. -/
theorem coprime_modulus_adds (hT : 0 < T) (hu : 0 < u)
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    {x : ℕ} (hcop : (N+x+2).gcd T = 1)
    (hnres : ¬ (0 < (d x).val ∧ (d (x+1)).val = 0 ∧
      T * sequence R u (N+x) = (d x).val * (N+x+2))) :
    ∀ k, (sequence R u (N+x+k*T)).gcd (N+x+k*T+2) = 1 := by
  rcases lane_trichotomy hper haff hu x with ⟨g, hg⟩ | hres
  · have hgcd : ∀ k, (sequence R u (N+x) + k*(d x).val).gcd (N+x+2 + k*T) = g := by
      intro k
      rw [← affine hper haff x k, Nat.add_right_comm (N+x) 2 (k*T)]
      exact hg k
    have hfixed : g = ((sequence R u (N+x)).gcd (N+x+2)).gcd ((d x).val.gcd T) :=
      fixed_divisor_eq hgcd
    have hgT : g ∣ T := by
      rw [hfixed]
      have h1 : ((sequence R u (N+x)).gcd (N+x+2)).gcd ((d x).val.gcd T) ∣ ((d x).val.gcd T) :=
        Nat.gcd_dvd_right _ _
      exact dvd_trans h1 (Nat.gcd_dvd_right ((d x).val) T)
    have hgM : g ∣ N+x+2 := by
      have h0 := hg 0
      simp only [zero_mul, add_zero] at h0
      rw [← h0]
      exact Nat.gcd_dvd_right (sequence R u (N+x)) (N+x+2)
    have hg1 : g ∣ (N+x+2).gcd T := Nat.dvd_gcd hgM hgT
    rw [hcop] at hg1
    have hg0 : g = 1 := Nat.eq_one_of_dvd_one hg1
    intro k
    rw [hg k, hg0]
  · exact absurd hres hnres

/-- **The reset-lane structure.**  At a reset lane `x` write `g = gcd (a(N+x)) (N+x+2)`,
`p = a(N+x) / g` and `m' = (N+x+2) / g`.  Then `p` is the reset value (the value of the next
flat lane), and

* `p` and `m'` are coprime;
* `p` divides the slope `(d x).val`;
* `m'` divides `T`, and the slope is `(T / m') * p`.

So the reset value is the numerator and the reduced modulus the denominator of the reduced
excursion slope, the denominator divides the period, and the value divides the slope. -/
theorem reset_structure (hT : 0 < T) (hu : 0 < u)
    {x : ℕ} (hpos : 0 < (d x).val)
    (hres : T * sequence R u (N+x) = (d x).val * (N+x+2)) :
    let g := (sequence R u (N+x)).gcd (N+x+2)
    let p := sequence R u (N+x) / g
    let m := (N+x+2) / g
    p.gcd m = 1 ∧ p ∣ (d x).val ∧ m ∣ T ∧ (d x).val = (T / m) * p := by
  intro g p m
  have hgp : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have hcop : p.gcd m = 1 := by
    have h := Nat.coprime_div_gcd_div_gcd (m := sequence R u (N+x)) (n := N+x+2) hgp
    simpa [g, p, m] using h
  have hA : sequence R u (N+x) = g * p :=
    (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm.trans (mul_comm _ _)
  have hM : N+x+2 = g * m :=
    (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm.trans (mul_comm _ _)
  have heq : T * p = (d x).val * m := by
    have h1 : T * (g * p) = (d x).val * (g * m) := by rw [← hA, ← hM]; exact hres
    have h2 : g * (T * p) = g * ((d x).val * m) := by
      calc g * (T * p) = T * (g * p) := by ring
        _ = (d x).val * (g * m) := h1
        _ = g * ((d x).val * m) := by ring
    exact Nat.eq_of_mul_eq_mul_left hgp h2
  have hcop' : p.Coprime m := hcop
  have hpB : p ∣ (d x).val := by
    have h1 : p ∣ m * (d x).val := ⟨T, by
      calc m * (d x).val = (d x).val * m := by ring
        _ = T * p := heq.symm
        _ = p * T := by ring⟩
    exact hcop'.dvd_of_dvd_mul_left h1
  have hpB_copy : p ∣ (d x).val := hpB
  obtain ⟨b, hb⟩ := hpB
  have hmT : m ∣ T := by
    have hppos : 0 < p := by
      have : 0 < sequence R u (N+x) := positive hu R (N+x)
      exact Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)) hgp
    have h2 : T * p = (b * m) * p := by
      calc T * p = (d x).val * m := heq
        _ = (p * b) * m := by rw [hb]
        _ = p * (b * m) := by ring
        _ = (b * m) * p := by ring
    have h2' : p * T = p * (b * m) := by
      calc p * T = T * p := by ring
        _ = (b * m) * p := h2
        _ = p * (b * m) := by ring
    have h3 : T = b * m := Nat.eq_of_mul_eq_mul_left hppos h2'
    exact ⟨b, by rw [mul_comm]; exact h3⟩
  refine ⟨hcop, hpB_copy, hmT, ?_⟩
  have hmpos : 0 < m := by
    by_contra h0
    have h0' : m = 0 := Nat.eq_zero_of_not_pos h0
    rw [h0'] at hM
    simp only [mul_zero] at hM
    omega
  obtain ⟨b, hb'⟩ := hmT
  have h2 : m * (b * p) = m * (d x).val := by
    calc m * (b * p) = (m * b) * p := by ring
      _ = T * p := by rw [← hb']
      _ = (d x).val * m := heq
      _ = m * (d x).val := by ring
  have h3 : b * p = (d x).val := Nat.eq_of_mul_eq_mul_left hmpos h2
  have h4 : T / m = b := by
    rw [hb']
    exact Nat.mul_div_right b hmpos
  rw [h4, h3]

/-- **A flat lane whose value is a prime power adds within two steps.**  If the value of a
flat lane is `q ^ e` with `q` prime and `e ≥ 1`, then the lane is an addition lane or the next
lane is.  Indeed a division at the flat lane needs `q` to divide its modulus; the next lane
then has a modulus `≡ 1 (mod q)` and a value that is again a power of `q`, so it cannot
divide.  Along a chain this says that a reset value which is a prime power forces the next
excursion to start at the next class or the one after it. -/
theorem prime_power_flat_run (hu : 0 < u)
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    {y q e : ℕ} (hq : q.Prime) (he : 1 ≤ e)
    (hval : sequence R u (N+y) = q ^ e) (hflat : (d y).val = 0) :
    (∀ k, (sequence R u (N+y+k*T)).gcd (N+y+k*T+2) = 1) ∨
    (∀ k, (sequence R u (N+(y+1)+k*T)).gcd (N+(y+1)+k*T+2) = 1) := by
  have hq_of_dvd_pow : ∀ {a : ℕ}, 2 ≤ a → a ∣ q ^ e → q ∣ a := by
    intro a ha hd
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hq).mp hd
    rw [hk]
    have hkpos : 0 < k := by
      by_contra hk0
      have hk0' : k = 0 := Nat.eq_zero_of_not_pos hk0
      rw [hk0'] at hk
      simp only [pow_zero] at hk
      omega
    exact dvd_pow_self q (by omega : k ≠ 0)
  have hconst : ∀ {x' g' : ℕ}, (∀ k, (sequence R u (N+x'+k*T)).gcd (N+x'+k*T+2) = g') →
      0 < g' ∧ g' ∣ sequence R u (N+x') ∧ g' ∣ N+x'+2 := by
    intro x' g' h
    have h0 := h 0
    simp only [zero_mul, add_zero] at h0
    refine ⟨?_, ?_, ?_⟩
    · rw [← h0]; exact Nat.gcd_pos_of_pos_right _ (by omega)
    · rw [← h0]; exact Nat.gcd_dvd_left _ _
    · rw [← h0]; exact Nat.gcd_dvd_right _ _
  rcases lane_trichotomy hper haff hu y with ⟨g, hg⟩ | ⟨hpos, _⟩
  · by_cases hg1 : g = 1
    · left; intro k; rw [hg k, hg1]
    · right
      obtain ⟨hgp, hgdA, hgdM⟩ := hconst hg
      have hg2 : 2 ≤ g := by omega
      have hgdA' : g ∣ q ^ e := by rw [← hval]; exact hgdA
      have hqg : q ∣ g := hq_of_dvd_pow hg2 hgdA'
      have hqM : q ∣ N+y+2 := hqg.trans hgdM
      have hB0 : (d (y+1)).val = 0 := lane_div_zero hper haff hg2 hg hflat
      have hval1 : sequence R u (N+(y+1)) = q ^ e / g := by
        have h := lane_div_value (d := d) (R:=R) (u:=u) (T:=T) (N:=N) (by omega : g ≠ 1) hg
        rw [hval] at h
        have e1 : N+(y+1) = N+y+1 := by ring
        rw [e1]; exact h
      rcases lane_trichotomy hper haff hu (y+1) with ⟨g', hg'⟩ | ⟨hpos', _⟩
      · by_cases hg'1 : g' = 1
        · intro k; rw [hg' k, hg'1]
        · exfalso
          obtain ⟨hg'p, hg'dA, hg'dM⟩ := hconst hg'
          have hg'2 : 2 ≤ g' := by omega
          have hg'dq : g' ∣ q ^ e := by
            rw [hval1] at hg'dA
            exact hg'dA.trans (Nat.div_dvd_of_dvd hgdA')
          have hqg' : q ∣ g' := hq_of_dvd_pow hg'2 hg'dq
          have hqM' : q ∣ N+y+1+2 := hqg'.trans hg'dM
          have hq1 : q ∣ 1 := by
            have h := Nat.dvd_sub hqM' hqM
            have e0 : (N+y+1+2) - (N+y+2) = 1 := by omega
            rwa [e0] at h
          have : q ≤ 1 := Nat.le_of_dvd (by omega) hq1
          have : 2 ≤ q := hq.two_le
          omega
      · exfalso
        have : 0 < (d (y+1)).val := hpos'
        omega
  · exfalso
    have : 0 < (d y).val := hpos
    omega

/-- An addition run from a flat lane has length at most `6`: the slope grows by `T` per
addition and stays below `6T+1`.  Together with `div_run_pow_two` this bounds the trailing
division run before a reset by `log₂(6T)`, and it says that the smoothness family of
`add_run_smooth` has at most `6` members. -/
theorem add_run_le_six (hT : 0 < T)
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    {x0 k : ℕ} (hflat : (d x0).val = 0)
    (hadd : ∀ j, j < k → ∀ i, (sequence R u (N+(x0+j)+i*T)).gcd (N+(x0+j)+i*T+2) = 1) :
    k ≤ 6 := by
  have hB : ∀ j, j ≤ k → (d (x0+j)).val = j * T := by
    intro j
    induction j with
    | zero =>
      intro _
      have e : x0 + 0 = x0 := by ring
      rw [e, Nat.zero_mul]; exact hflat
    | succ j ih =>
      intro hj
      obtain ⟨hB', _⟩ := lane_add (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff
        (x := x0+j) (hadd j (by omega))
      have e : x0 + (j+1) = (x0 + j) + 1 := by ring
      rw [e, hB', ih (by omega)]; ring
  have hkT : (d (x0+k)).val = k * T := hB k le_rfl
  have hlt : (d (x0+k)).val < 6 * T + 1 := (d (x0+k)).isLt
  have hle : k * T ≤ 6 * T := by
    have h1 : k * T < 6 * T + 1 := by rw [← hkT]; exact hlt
    omega
  exact Nat.le_of_mul_le_mul_right hle hT

/-- A division run from a lane of positive slope has length at most `log₂` of the slope: after
`k` divisions the slope is divided by at least `2^k` and stays positive. -/
theorem div_run_pow_two (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    {x0 k : ℕ} (hpos : 0 < (d x0).val)
    (hdiv : ∀ j, j < k → ∃ g, 2 ≤ g ∧
      ∀ i, (sequence R u (N+(x0+j)+i*T)).gcd (N+(x0+j)+i*T+2) = g) :
    2 ^ k ≤ (d x0).val ∧ 0 < (d (x0+k)).val := by
  have hB : ∀ j, j ≤ k → 0 < (d (x0+j)).val ∧
      2 ^ j * (d (x0+j)).val ≤ (d x0).val := by
    intro j
    induction j with
    | zero =>
      intro _
      have e : x0 + 0 = x0 := by ring
      rw [e]
      exact ⟨hpos, by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨hb0, hb1⟩ := ih (by omega)
      obtain ⟨g, hg2, hg⟩ := hdiv j (by omega)
      obtain ⟨_, hB'⟩ := lane_div_step (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff (x := x0+j) hg2 hg
      have e : x0 + (j+1) = (x0 + j) + 1 := by ring
      rw [e, hB']
      have hdvd : g ∣ (d (x0+j)).val := by
        obtain ⟨hgd, _⟩ := lane_div_step (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff
          (x := x0+j) hg2 hg
        exact hgd
      have hpos' : 0 < (d (x0+j)).val / g := Nat.div_pos (Nat.le_of_dvd hb0 hdvd) (by omega)
      refine ⟨hpos', ?_⟩
      have hmul : 2 ^ (j+1) * ((d (x0+j)).val / g) ≤ 2 ^ j * (d (x0+j)).val := by
        have h1 : 2 ^ (j+1) = 2 * 2 ^ j := by ring
        rw [h1]
        have h2 : (d (x0+j)).val / g * g = (d (x0+j)).val := Nat.div_mul_cancel hdvd
        have h3 : 2 * 2 ^ j * ((d (x0+j)).val / g) = 2 ^ j * (2 * ((d (x0+j)).val / g)) := by ring
        rw [h3]
        have h4 : 2 * ((d (x0+j)).val / g) ≤ (d (x0+j)).val := by
          have : 2 ≤ g := hg2
          calc 2 * ((d (x0+j)).val / g) ≤ g * ((d (x0+j)).val / g) :=
                Nat.mul_le_mul_right _ this
            _ = (d (x0+j)).val := by rw [mul_comm]; exact h2
        exact Nat.mul_le_mul_left _ h4
      exact hmul.trans hb1
  obtain ⟨hp, hb⟩ := hB k le_rfl
  refine ⟨?_, hp⟩
  have h1 : 2 ^ k ≤ 2 ^ k * (d (x0+k)).val := Nat.le_mul_of_pos_right _ hp
  exact h1.trans hb

/-- The denominator `T / gcd (slope, T)` is **invariant** along an addition lane, and
`denominator_dvd_div` shows that it can only gain divisors along a division lane, so its
`2`-adic valuation is non-decreasing along an excursion. -/
theorem denominator_add_inv (hT : 0 < T)
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    {x : ℕ} (hadd : ∀ k, (sequence R u (N+x+k*T)).gcd (N+x+k*T+2) = 1) :
    T / ((d (x+1)).val).gcd T = T / ((d x).val).gcd T := by
  obtain ⟨hB, _⟩ := lane_add (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff hadd
  let b := (d x).val
  let h := b.gcd T
  have hhb : h ∣ b := Nat.gcd_dvd_left b T
  have hhT : h ∣ T := Nat.gcd_dvd_right b T
  have hpos : 0 < h := Nat.gcd_pos_of_pos_right b hT
  have hcop : (b / h).gcd (T / h) = 1 := by
    have hh := Nat.coprime_div_gcd_div_gcd (m := b) (n := T) hpos
    simpa [h] using hh
  have e1 : b = h * (b / h) := (Nat.div_mul_cancel hhb).symm.trans (mul_comm _ _)
  have e2 : T = h * (T / h) := (Nat.div_mul_cancel hhT).symm.trans (mul_comm _ _)
  have hkey : (b + T).gcd T = h := by
    rw [e1, e2, ← mul_add, Nat.gcd_mul_left, Nat.gcd_add_self_left, hcop, mul_one]
  rw [hB]
  change T / (b + T).gcd T = T / b.gcd T
  rw [hkey]

/-- Along a division lane the denominator `T / gcd (slope, T)` can only gain divisors. -/
theorem denominator_dvd_div (hT : 0 < T)
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    {x g : ℕ} (hg : 2 ≤ g)
    (hx : ∀ k, (sequence R u (N+x+k*T)).gcd (N+x+k*T+2) = g) :
    T / ((d x).val).gcd T ∣ T / ((d (x+1)).val).gcd T := by
  obtain ⟨hgd, hB⟩ := lane_div_step (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff hg hx
  have key : ∀ {h' h : ℕ}, h' ∣ h → h ∣ T → T / h ∣ T / h' := by
    intro h' h hd1 hd2
    have hd1' : h' ∣ h := hd1
    have hd2' : h ∣ T := hd2
    obtain ⟨a, ha⟩ := hd1
    obtain ⟨b, hb⟩ := hd2
    have h1 : T = h' * (a * b) := by rw [hb, ha]; ring
    have hp1 : 0 < h' := Nat.pos_of_dvd_of_pos (dvd_trans hd1' hd2') hT
    have hp2 : 0 < h := Nat.pos_of_dvd_of_pos hd2' hT
    have e1 : T / h' = a * b := by rw [h1]; exact Nat.mul_div_right (a * b) hp1
    have e2 : T / h = b := by rw [hb]; exact Nat.mul_div_right b hp2
    rw [e1, e2]
    exact ⟨a, by ring⟩
  have hdvd : ((d (x+1)).val).gcd T ∣ ((d x).val).gcd T := by
    rw [hB]
    have h1 : ((d x).val / g).gcd T ∣ (d x).val :=
      (Nat.gcd_dvd_left _ _).trans (Nat.div_dvd_of_dvd hgd)
    have h2 : ((d x).val / g).gcd T ∣ T := Nat.gcd_dvd_right _ _
    exact Nat.dvd_gcd h1 h2
  exact key hdvd (Nat.gcd_dvd_right ((d x).val) T)

/-- **The reset denominator is the reduced reset modulus**: `q = m'`.  With
`reset_structure` (`slope = (T / m') * p`, `p ⊥ m'`) the gcd of the slope with `T` is
exactly `T / m'`. -/
theorem reset_denominator_eq (hT : 0 < T) (hu : 0 < u)
    {x : ℕ} (hpos : 0 < (d x).val)
    (hres : T * sequence R u (N+x) = (d x).val * (N+x+2)) :
    T / ((d x).val).gcd T = (N+x+2) / ((sequence R u (N+x)).gcd (N+x+2)) := by
  obtain ⟨hcop, _, hmT, hB⟩ := reset_structure hT hu hpos hres
  let g := (sequence R u (N+x)).gcd (N+x+2)
  let p := sequence R u (N+x) / g
  let m := (N+x+2) / g
  obtain ⟨t, ht⟩ := hmT
  have htpos : 0 < t := by
    by_contra h0
    have h0' : t = 0 := Nat.eq_zero_of_not_pos h0
    rw [h0', mul_zero] at ht
    omega
  have hmpos : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _))
    (Nat.gcd_pos_of_pos_right _ (by omega))
  have hTm : T / m = t := by rw [ht]; exact Nat.mul_div_right t hmpos
  have e : (d x).val = t * p := by rw [hB, hTm]
  have hgcd : ((d x).val).gcd T = t := by
    calc ((d x).val).gcd T = (t * p).gcd T := by rw [e]
      _ = (t * p).gcd (m * t) := by rw [ht]
      _ = t * p.gcd m := by
          calc (t * p).gcd (m * t) = (t * p).gcd (t * m) := by rw [mul_comm m t]
            _ = t * p.gcd m := Nat.gcd_mul_left t p m
      _ = t := by
          have hcop' : p.gcd m = 1 := hcop
          rw [hcop', mul_one]
  rw [hgcd]
  have hTdiv : T / t = m := by rw [ht]; exact Nat.mul_div_left m htpos
  exact hTdiv

/-- **In the even phase the reset value is odd.**  If the reset denominator `q` is even, then
the reduced modulus `m'` is even (they are equal), and `p ⊥ m'` forces `p` to be odd. -/
theorem reset_value_odd_of_even_denominator (hT : 0 < T) (hu : 0 < u)
    {x : ℕ} (hpos : 0 < (d x).val)
    (hres : T * sequence R u (N+x) = (d x).val * (N+x+2))
    (heven : 2 ∣ T / ((d x).val).gcd T) :
    Odd (sequence R u (N+x) / ((sequence R u (N+x)).gcd (N+x+2))) := by
  obtain ⟨hcop, _, _, _⟩ := reset_structure hT hu hpos hres
  have heq := reset_denominator_eq (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hT hu hpos hres
  rw [heq] at heven
  by_contra hodd
  have h2p : 2 ∣ sequence R u (N+x) / ((sequence R u (N+x)).gcd (N+x+2)) := by
    rw [Nat.dvd_iff_mod_eq_zero]
    exact Nat.even_iff.mp (Nat.not_odd_iff_even.mp hodd)
  have h2 : 2 ∣ (sequence R u (N+x) / ((sequence R u (N+x)).gcd (N+x+2))).gcd
      ((N+x+2) / ((sequence R u (N+x)).gcd (N+x+2))) := Nat.dvd_gcd h2p heven
  rw [hcop] at h2
  omega

/-- **The scaled identities of a division lane.**  If lane `x` divides by the constant gcd
`g ≥ 2`, then the value and the slope are divided by `g`, while the modulus grows by `1`:

* `T * a(N+x+1) * g = T * a(N+x)`;
* `s(x+1) * (N+x+1+2) * g = s(x) * (N+x+2) + s(x)`.

Both are subtraction free; together they give the determinant step
`E(x+1) * g = E(x) - s(x)`. -/
theorem div_lane_scaled
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    {x g : ℕ} (hg : 2 ≤ g)
    (hx : ∀ k, (sequence R u (N+x+k*T)).gcd (N+x+k*T+2) = g) :
    T * sequence R u (N+x+1) * g = T * sequence R u (N+x) ∧
      (d (x+1)).val * (N+x+1+2) * g = (d x).val * (N+x+2) + (d x).val := by
  obtain ⟨hgdB, hB⟩ := lane_div_step (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff hg hx
  have hA : sequence R u (N+x+1) = sequence R u (N+x) / g :=
    lane_div_value (d := d) (R:=R) (u:=u) (T:=T) (N:=N) (by omega : g ≠ 1) hx
  have hgdA : g ∣ sequence R u (N+x) := by
    have h0 := hx 0
    simp only [zero_mul, add_zero] at h0
    rw [← h0]; exact Nat.gcd_dvd_left _ _
  refine ⟨?_, ?_⟩
  · rw [hA]
    have h1 : sequence R u (N+x) / g * g = sequence R u (N+x) := Nat.div_mul_cancel hgdA
    calc T * (sequence R u (N+x) / g) * g = T * (sequence R u (N+x) / g * g) := by ring
      _ = T * sequence R u (N+x) := by rw [h1]
  · rw [hB]
    have h2 : (d x).val / g * g = (d x).val := Nat.div_mul_cancel hgdB
    calc (d x).val / g * (N+x+1+2) * g = ((d x).val / g * g) * (N+x+1+2) := by ring
      _ = (d x).val * (N+x+1+2) := by rw [h2]
      _ = (d x).val * (N+x+2) + (d x).val := by ring

/-- **The determinant of the last trail lane equals its slope.**  If lane `x` divides and lane
`x+1` is a reset, then `T * a(N+x) = s(x) * (N+x+2) + s(x)`, i.e. the determinant of lane `x`
is exactly the slope there. -/
theorem last_trail_det_eq_slope
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    {x g : ℕ} (hg : 2 ≤ g)
    (hx : ∀ k, (sequence R u (N+x+k*T)).gcd (N+x+k*T+2) = g)
    (hres : T * sequence R u (N+x+1) = (d (x+1)).val * (N+x+1+2)) :
    T * sequence R u (N+x) = (d x).val * (N+x+2) + (d x).val := by
  obtain ⟨h1, h2⟩ := div_lane_scaled (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff hg hx
  calc T * sequence R u (N+x) = T * sequence R u (N+x+1) * g := h1.symm
    _ = (d (x+1)).val * (N+x+1+2) * g := by rw [hres]
    _ = (d x).val * (N+x+2) + (d x).val := h2

/-- **The slope at the last trail lane is `T`-smooth.**  With `last_trail_det_eq_slope` the
determinant of that lane is its slope, so every prime factor of the slope divides `T`. -/
theorem last_trail_slope_smooth (hu : 0 < u)
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    {x g : ℕ} (hg : 2 ≤ g)
    (hx : ∀ k, (sequence R u (N+x+k*T)).gcd (N+x+k*T+2) = g)
    (hres : T * sequence R u (N+x+1) = (d (x+1)).val * (N+x+1+2))
    (hpos : 0 < (d x).val) :
    ∀ q : ℕ, q.Prime → q ∣ (d x).val → q ∣ T := by
  have he := last_trail_det_eq_slope (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff hg hx hres
  exact lane_prime_support (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hu hper haff x hpos he

/-- **The determinant step of a division lane, in the `+ D` form.**  If lane `x` divides by
`g ≥ 2` and the next lane has determinant `D`, then lane `x` has determinant
`s(x) + g * D`.  In particular the determinant of a division lane is at least its slope. -/
theorem div_lane_det_step
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    {x g D : ℕ} (hg : 2 ≤ g)
    (hx : ∀ k, (sequence R u (N+x+k*T)).gcd (N+x+k*T+2) = g)
    (hD : T * sequence R u (N+x+1) = (d (x+1)).val * (N+x+1+2) + D) :
    T * sequence R u (N+x) = (d x).val * (N+x+2) + ((d x).val + g * D) := by
  obtain ⟨h1, h2⟩ := div_lane_scaled (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff hg hx
  calc T * sequence R u (N+x) = T * sequence R u (N+x+1) * g := h1.symm
    _ = ((d (x+1)).val * (N+x+1+2) + D) * g := by rw [hD]
    _ = (d (x+1)).val * (N+x+1+2) * g + g * D := by ring
    _ = (d x).val * (N+x+2) + (d x).val + g * D := by rw [h2]
    _ = (d x).val * (N+x+2) + ((d x).val + g * D) := by ring

/-- **The trail is the backward induction from the reset.**  If the lanes `x, ..., x+k-1` all
divide and lane `x+k` is a reset, then every lane of the trail has a determinant at least as
large as its slope (hence positive when the slope is). -/
theorem trail_det_ge_slope
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    {x k : ℕ}
    (hdiv : ∀ j, j < k → ∃ g, 2 ≤ g ∧
      ∀ i, (sequence R u (N+(x+j)+i*T)).gcd (N+(x+j)+i*T+2) = g)
    (hres : T * sequence R u (N+(x+k)) = (d (x+k)).val * (N+(x+k)+2)) :
    ∀ j, j < k → ∃ D, T * sequence R u (N+(x+j)) = (d (x+j)).val * (N+(x+j)+2) + D ∧
      (d (x+j)).val ≤ D := by
  have key : ∀ k' x', (∀ j, j < k' → ∃ g, 2 ≤ g ∧
        ∀ i, (sequence R u (N+(x'+j)+i*T)).gcd (N+(x'+j)+i*T+2) = g) →
      T * sequence R u (N+(x'+k')) = (d (x'+k')).val * (N+(x'+k')+2) →
      ∀ j, j < k' → ∃ D, T * sequence R u (N+(x'+j)) = (d (x'+j)).val * (N+(x'+j)+2) + D ∧
        (d (x'+j)).val ≤ D := by
    intro k'
    induction k' with
    | zero => intro x' _ _ j hj; omega
    | succ k' ih =>
      intro x' hdiv' hres' j hj
      have hstep : ∀ j', j' < k' → ∃ g, 2 ≤ g ∧
          ∀ i, (sequence R u (N+((x'+1)+j')+i*T)).gcd (N+((x'+1)+j')+i*T+2) = g := by
        intro j' hj'
        obtain ⟨g, hg, hx⟩ := hdiv' (j'+1) (by omega)
        have e : (x'+1) + j' = x' + (j'+1) := by ring
        refine ⟨g, hg, fun i => ?_⟩
        rw [e]; exact hx i
      have hres2 : T * sequence R u (N+((x'+1)+k')) = (d ((x'+1)+k')).val * (N+((x'+1)+k')+2) := by
        have e : (x'+1) + k' = x' + (k'+1) := by ring
        rw [e]; exact hres'
      by_cases hj0 : j = 0
      · subst hj0
        obtain ⟨g, hg, hx⟩ := hdiv' 0 (by omega)
        by_cases hk0 : k' = 0
        · subst hk0
          have hres1 : T * sequence R u (N+x'+1) = (d (x'+1)).val * (N+x'+1+2) := hres'
          refine ⟨(d x').val, ?_, le_rfl⟩
          exact last_trail_det_eq_slope (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff hg hx hres1
        · obtain ⟨D, hD, _⟩ := ih (x'+1) hstep hres2 0 (by omega)
          refine ⟨(d x').val + g * D, ?_, Nat.le_add_right (d x').val (g * D)⟩
          exact div_lane_det_step (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff hg hx hD
      · obtain ⟨D, hD, hle⟩ := ih (x'+1) hstep hres2 (j-1) (by omega)
        have e : (x'+1) + (j-1) = x' + j := by omega
        rw [e] at hD hle
        exact ⟨D, hD, hle⟩
  exact key k x hdiv hres

/-- **Every determinant of the trail is `T`-smooth.**  With a positive slope the determinant
is positive, so `lane_prime_support` applies. -/
theorem trail_det_smooth (hu : 0 < u)
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    {x k : ℕ}
    (hdiv : ∀ j, j < k → ∃ g, 2 ≤ g ∧
      ∀ i, (sequence R u (N+(x+j)+i*T)).gcd (N+(x+j)+i*T+2) = g)
    (hres : T * sequence R u (N+(x+k)) = (d (x+k)).val * (N+(x+k)+2))
    (hpos : ∀ j, j < k → 0 < (d (x+j)).val) :
    ∀ j, j < k → ∃ D, 0 < D ∧
      T * sequence R u (N+(x+j)) = (d (x+j)).val * (N+(x+j)+2) + D ∧
      (∀ q : ℕ, q.Prime → q ∣ D → q ∣ T) := by
  intro j hj
  obtain ⟨D, hD, hle⟩ := trail_det_ge_slope (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff hdiv hres j hj
  have hposj : 0 < (d (x+j)).val := hpos j hj
  refine ⟨D, by omega, hD, ?_⟩
  exact lane_prime_support (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hu hper haff (x+j) (by omega) hD

/-- **The determinant step of an addition lane, subtraction free.**  If lane `x` adds and the
next lane has determinant `D`, then
`T * a(N+x) + T * (R-1) = s(x) * (N+x+2) + (D + s(x))`. -/
theorem add_lane_det_step
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    {x D : ℕ} (hR : 1 ≤ R)
    (hadd : ∀ k, (sequence R u (N+x+k*T)).gcd (N+x+k*T+2) = 1)
    (hD : T * sequence R u (N+x+1) = (d (x+1)).val * (N+x+1+2) + D) :
    T * sequence R u (N+x) + T * (R - 1) = (d x).val * (N+x+2) + (D + (d x).val) := by
  obtain ⟨hB, hA⟩ := lane_add (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff hadd
  have hR1 : R = (R - 1) + 1 := by omega
  have h1 : T * sequence R u (N+x) + T * (N+x+2) + T * R
      = (d x).val * (N+x+2) + (d x).val + T * (N+x+2) + T + D := by
    calc T * sequence R u (N+x) + T * (N+x+2) + T * R
        = T * (sequence R u (N+x) + (N+x+2) + R) := by ring
      _ = T * sequence R u (N+x+1) := by rw [hA]
      _ = (d (x+1)).val * (N+x+1+2) + D := hD
      _ = ((d x).val + T) * (N+x+1+2) + D := by rw [hB]
      _ = (d x).val * (N+x+2) + (d x).val + T * (N+x+2) + T + D := by ring
  have h2 : T * sequence R u (N+x) + T * R = (d x).val * (N+x+2) + (d x).val + T + D := by
    have h3 : (T * sequence R u (N+x) + T * R) + T * (N+x+2)
        = ((d x).val * (N+x+2) + (d x).val + T + D) + T * (N+x+2) := by linarith
    exact Nat.add_right_cancel h3
  have h2' : T * sequence R u (N+x) + T * (R - 1) + T
      = (d x).val * (N+x+2) + (D + (d x).val) + T := by
    calc T * sequence R u (N+x) + T * (R - 1) + T
        = T * sequence R u (N+x) + T * ((R - 1) + 1) := by ring
      _ = T * sequence R u (N+x) + T * R := by rw [← hR1]
      _ = (d x).val * (N+x+2) + (d x).val + T + D := h2
      _ = (d x).val * (N+x+2) + (D + (d x).val) + T := by ring
  exact Nat.add_right_cancel h2'

/-- **An addition lane whose successor has determinant at least `T * (R-1)` keeps
`determinant ≥ slope`.** -/
theorem add_lane_det_ge_slope
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    {x D : ℕ} (hR : 1 ≤ R)
    (hadd : ∀ k, (sequence R u (N+x+k*T)).gcd (N+x+k*T+2) = 1)
    (hD : T * sequence R u (N+x+1) = (d (x+1)).val * (N+x+1+2) + D)
    (hge : T * (R - 1) ≤ D) :
    ∃ D', T * sequence R u (N+x) = (d x).val * (N+x+2) + D' ∧ (d x).val ≤ D' := by
  have he := add_lane_det_step (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff hR hadd hD
  refine ⟨D + (d x).val - T * (R - 1), ?_, ?_⟩
  · omega
  · omega


/-- **The whole excursion, backward from the reset.**  Let the lanes `x, ..., x+k-1` be
additions or divisions and let lane `x+k` be a reset.  If every addition lane has a successor
whose determinant is at least `T * (R-1)` (automatic in all the data; this is the only place
where the backward induction is not free), then every lane of the excursion has determinant at
least its slope. -/
theorem excursion_det_ge_slope
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    {x k : ℕ} (hR : 1 ≤ R)
    (hlanes : ∀ j, j < k → (∃ g, 2 ≤ g ∧
        ∀ i, (sequence R u (N+(x+j)+i*T)).gcd (N+(x+j)+i*T+2) = g) ∨
      (∀ i, (sequence R u (N+(x+j)+i*T)).gcd (N+(x+j)+i*T+2) = 1))
    (hadd : ∀ j, j < k → (∀ i, (sequence R u (N+(x+j)+i*T)).gcd (N+(x+j)+i*T+2) = 1) →
      ∀ D, T * sequence R u (N+(x+j)+1) = (d ((x+j)+1)).val * (N+((x+j)+1)+2) + D →
        T * (R - 1) ≤ D)
    (hres : T * sequence R u (N+(x+k)) = (d (x+k)).val * (N+(x+k)+2)) :
    ∀ j, j < k → ∃ D, T * sequence R u (N+(x+j)) = (d (x+j)).val * (N+(x+j)+2) + D ∧
      (d (x+j)).val ≤ D := by
  have key : ∀ k' x', 1 ≤ R →
      (∀ j, j < k' → (∃ g, 2 ≤ g ∧
          ∀ i, (sequence R u (N+(x'+j)+i*T)).gcd (N+(x'+j)+i*T+2) = g) ∨
        (∀ i, (sequence R u (N+(x'+j)+i*T)).gcd (N+(x'+j)+i*T+2) = 1)) →
      (∀ j, j < k' → (∀ i, (sequence R u (N+(x'+j)+i*T)).gcd (N+(x'+j)+i*T+2) = 1) →
        ∀ D, T * sequence R u (N+(x'+j)+1) = (d ((x'+j)+1)).val * (N+((x'+j)+1)+2) + D →
          T * (R - 1) ≤ D) →
      T * sequence R u (N+(x'+k')) = (d (x'+k')).val * (N+(x'+k')+2) →
      ∀ j, j < k' → ∃ D, T * sequence R u (N+(x'+j)) = (d (x'+j)).val * (N+(x'+j)+2) + D ∧
        (d (x'+j)).val ≤ D := by
    intro k'
    induction k' with
    | zero => intro x' _ _ _ _ j hj; omega
    | succ k' ih =>
      intro x' hR' hlanes' hadd' hres' j hj
      have hstep : ∀ j', j' < k' → (∃ g, 2 ≤ g ∧
          ∀ i, (sequence R u (N+((x'+1)+j')+i*T)).gcd (N+((x'+1)+j')+i*T+2) = g) ∨
          (∀ i, (sequence R u (N+((x'+1)+j')+i*T)).gcd (N+((x'+1)+j')+i*T+2) = 1) := by
        intro j' hj'
        have e : (x'+1) + j' = x' + (j'+1) := by ring
        rcases hlanes' (j'+1) (by omega) with ⟨g, hg, hx⟩ | hx
        · left; refine ⟨g, hg, fun i => ?_⟩; rw [e]; exact hx i
        · right; intro i; rw [e]; exact hx i
      have hadd2 : ∀ j', j' < k' →
          (∀ i, (sequence R u (N+((x'+1)+j')+i*T)).gcd (N+((x'+1)+j')+i*T+2) = 1) →
          ∀ D, T * sequence R u (N+((x'+1)+j')+1) =
              (d (((x'+1)+j')+1)).val * (N+(((x'+1)+j')+1)+2) + D → T * (R - 1) ≤ D := by
        intro j' hj' hx' D hD
        have e : (x'+1) + j' = x' + (j'+1) := by ring
        have hx2 : ∀ i, (sequence R u (N+(x'+(j'+1))+i*T)).gcd (N+(x'+(j'+1))+i*T+2) = 1 := by
          intro i; rw [← e]; exact hx' i
        have hD2 : T * sequence R u (N+(x'+(j'+1))+1) =
            (d ((x'+(j'+1))+1)).val * (N+((x'+(j'+1))+1)+2) + D := by
          rw [← e]; exact hD
        exact hadd' (j'+1) (by omega) hx2 D hD2
      have hres2 : T * sequence R u (N+((x'+1)+k')) = (d ((x'+1)+k')).val * (N+((x'+1)+k')+2) := by
        have e : (x'+1) + k' = x' + (k'+1) := by ring
        rw [e]; exact hres'
      by_cases hj0 : j = 0
      · subst hj0
        rcases hlanes' 0 (by omega) with ⟨g, hg, hx⟩ | hx
        · by_cases hk0 : k' = 0
          · subst hk0
            have hres1 : T * sequence R u (N+x'+1) = (d (x'+1)).val * (N+x'+1+2) := hres'
            refine ⟨(d x').val, ?_, le_rfl⟩
            exact last_trail_det_eq_slope (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff hg hx hres1
          · obtain ⟨D, hD, _⟩ := ih (x'+1) hR' hstep hadd2 hres2 0 (by omega)
            refine ⟨(d x').val + g * D, ?_, Nat.le_add_right (d x').val (g * D)⟩
            exact div_lane_det_step (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff hg hx hD
        · by_cases hk0 : k' = 0
          · subst hk0
            have hres1 : T * sequence R u (N+x'+1) = (d (x'+1)).val * (N+x'+1+2) + 0 := by
              have e : N + x' + 1 = N + (x' + 1) := by ring
              rw [e]; simpa using hres'
            have hge0 : T * (R - 1) ≤ 0 := hadd' 0 (by omega) hx 0 hres1
            have h0 : T * (R - 1) = 0 := by omega
            have he := add_lane_det_step (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff hR' hx hres1
            refine ⟨(d x').val, ?_, le_rfl⟩
            rw [h0, zero_add] at he
            omega
          · obtain ⟨D, hD, _⟩ := ih (x'+1) hR' hstep hadd2 hres2 0 (by omega)
            have hge : T * (R - 1) ≤ D := hadd' 0 (by omega) hx D hD
            exact add_lane_det_ge_slope (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff hR' hx hD hge
      · obtain ⟨D, hD, hle⟩ := ih (x'+1) hR' hstep hadd2 hres2 (j-1) (by omega)
        have e : (x'+1) + (j-1) = x' + j := by omega
        rw [e] at hD hle
        exact ⟨D, hD, hle⟩
  exact key k x hR hlanes hadd hres

/-- **The flat value after a reset is at most `6` times a divisor of `T`.**  Combining
`reset_structure` (`slope = (T / m') * p`) with the slope bound `slope ≤ 6T` gives
`p ≤ 6 * m'` with `m' ∣ T`; in particular every flat value occurring in a closed chain is at
most `6T`. -/
theorem flat_value_le_six_reduced (hT : 0 < T) (hu : 0 < u)
    {x : ℕ} (hpos : 0 < (d x).val)
    (hres : T * sequence R u (N+x) = (d x).val * (N+x+2)) :
    sequence R u (N+x) / ((sequence R u (N+x)).gcd (N+x+2)) ≤
      6 * ((N+x+2) / ((sequence R u (N+x)).gcd (N+x+2))) ∧
    (N+x+2) / ((sequence R u (N+x)).gcd (N+x+2)) ∣ T := by
  obtain ⟨_, _, hmT, hB⟩ := reset_structure (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hT hu hpos hres
  refine ⟨?_, hmT⟩
  have hlt : (d x).val < 6 * T + 1 := (d x).isLt
  have hle : (d x).val ≤ 6 * T := by omega
  rw [hB] at hle
  -- `(T / m) * p ≤ 6 * T` with `m ∣ T` gives `p ≤ 6 * m`
  set m := (N+x+2) / ((sequence R u (N+x)).gcd (N+x+2))
  set p := sequence R u (N+x) / ((sequence R u (N+x)).gcd (N+x+2))
  obtain ⟨t, ht⟩ := hmT
  have htpos : 0 < t := by
    by_contra h0
    have h0' : t = 0 := Nat.eq_zero_of_not_pos h0
    rw [h0', mul_zero] at ht
    omega
  have hTm : T / m = t := by rw [ht]; exact Nat.mul_div_right t (by
    have hmpos : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _))
      (Nat.gcd_pos_of_pos_right _ (by omega))
    exact hmpos)
  rw [hTm] at hle
  have h1 : t * p ≤ 6 * (m * t) := by rw [ht] at hle; exact hle
  have h2 : t * p ≤ t * (6 * m) := by linarith
  exact Nat.le_of_mul_le_mul_left h2 htpos

/-- **The scaled value and slope identities of an excursion.**  Let `x0` be a flat adding lane
and let the lanes `x0, ..., x0+n-1` be additions or divisions.  With `g j` the lane divisor,
`P j` the product of the divisors before lane `j`, `S1 j` the sum of `P i` over the addition
lanes `i < j` and `S2 j` the same sum weighted by `i`:

* `A j * P j = A 0 + (M 0 + R) * S1 j + S2 j`;
* `B j * P j = T * S1 j`.

At a reset lane `x0+n` this gives the excursion identity `A 0 + R * S1 n + S2 n = n * S1 n`. -/
theorem excursion_scaled (hu : 0 < u) (hT : 0 < T)
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    {x0 n : ℕ} (hflat : (d x0).val = 0)
    (hlanes : ∀ j, j < n → (∃ g, 2 ≤ g ∧
        ∀ i, (sequence R u (N+(x0+j)+i*T)).gcd (N+(x0+j)+i*T+2) = g) ∨
      (∀ i, (sequence R u (N+(x0+j)+i*T)).gcd (N+(x0+j)+i*T+2) = 1))
    (hres : T * sequence R u (N+(x0+n)) = (d (x0+n)).val * (N+(x0+n)+2)) :
    let A : ℕ → ℕ := fun j => sequence R u (N + (x0 + j))
    let B : ℕ → ℕ := fun j => (d (x0 + j)).val
    let M : ℕ → ℕ := fun j => N + (x0 + j) + 2
    let g : ℕ → ℕ := fun j => (A j).gcd (M j)
    let P : ℕ → ℕ := fun j => (Finset.range j).prod (fun i => g i)
    let S1 : ℕ → ℕ := fun j => (Finset.range j).sum (fun i => if g i = 1 then P i else 0)
    let S2 : ℕ → ℕ := fun j => (Finset.range j).sum (fun i => if g i = 1 then i * P i else 0)
    (∀ j, j ≤ n → A j * P j = A 0 + (M 0 + R) * S1 j + S2 j) ∧
    (∀ j, j ≤ n → B j * P j = T * S1 j) ∧
    (A 0 + R * S1 n + S2 n = n * S1 n) ∧ R < n := by
  intro A B M g P S1 S2
  have hMj : ∀ j, M j = M 0 + j := fun j => by dsimp [M]; ring
  have hP : ∀ j, P (j+1) = P j * g j := fun j => by simp [P, Finset.prod_range_succ]
  have hS1 : ∀ j, S1 (j+1) = S1 j + (if g j = 1 then P j else 0) :=
    fun j => by simp [S1, Finset.sum_range_succ]
  have hS2 : ∀ j, S2 (j+1) = S2 j + (if g j = 1 then j * P j else 0) :=
    fun j => by simp [S2, Finset.sum_range_succ]
  have hconst : ∀ j, j < n → ∀ k,
      (sequence R u (N+(x0+j)+k*T)).gcd (N+(x0+j)+k*T+2) = g j := by
    intro j hj k
    rcases hlanes j hj with ⟨gg, _, hg⟩ | hg
    · have hk0 := hg 0
      simp only [zero_mul, add_zero] at hk0
      have hgg : gg = g j := hk0.symm
      rw [← hgg]; exact hg k
    · have hk0 := hg 0
      simp only [zero_mul, add_zero] at hk0
      have hgg : g j = 1 := hk0
      rw [hgg]; exact hg k
  have hstep : ∀ j, j < n →
      (g j = 1 → A (j+1) = A j + M j + R ∧ B (j+1) = B j + T) ∧
      (g j ≠ 1 → A (j+1) = A j / g j ∧ B (j+1) = B j / g j ∧ g j ∣ A j ∧ g j ∣ B j) := by
    intro j hj
    refine ⟨fun h1 => ?_, fun hne => ?_⟩
    · obtain ⟨hB, hA⟩ := lane_add (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff
        (x := x0+j) (fun k => (hconst j hj k).trans h1)
      refine ⟨?_, ?_⟩
      · have e : N + (x0 + (j+1)) = N + (x0+j) + 1 := by ring
        dsimp [A, M]; rw [e]; exact hA
      · exact hB
    · have hgpos : 0 < g j := Nat.gcd_pos_of_pos_right _ (by
        have : 0 < M j := by dsimp [M]; omega
        exact this)
      have hg2 : 2 ≤ g j := by omega
      obtain ⟨hdB, hB⟩ := lane_div_step (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff
        (x := x0+j) hg2 (hconst j hj)
      have hA := lane_div_value (d := d) (R:=R) (u:=u) (T:=T) (N:=N) hne (hconst j hj)
      have hdA : g j ∣ A j := Nat.gcd_dvd_left _ _
      refine ⟨?_, ?_, hdA, hdB⟩
      · have e : N + (x0 + (j+1)) = N + (x0+j) + 1 := by ring
        dsimp [A]; rw [e]; exact hA
      · exact hB
  have hU : ∀ j, j ≤ n → A j * P j = A 0 + (M 0 + R) * S1 j + S2 j := by
    intro j
    induction j with
    | zero => intro _; simp [P, S1, S2]
    | succ j ih =>
      intro hj
      have hrec := ih (by omega)
      rcases hstep j (by omega) with ⟨hadd, hdiv⟩
      by_cases hg1 : g j = 1
      · obtain ⟨hA, _⟩ := hadd hg1
        have h1 : A (j+1) * P (j+1) = (A j + M j + R) * P j := by
          rw [hP, hA, hg1, mul_one]
        have h2 : A 0 + (M 0 + R) * S1 (j+1) + S2 (j+1)
            = A 0 + (M 0 + R) * S1 j + S2 j + (M 0 + j + R) * P j := by
          rw [hS1, hS2, if_pos hg1, if_pos hg1]; ring
        rw [h1, h2, ← hrec, hMj j]; ring
      · obtain ⟨hA, _, hdA, _⟩ := hdiv hg1
        have h1 : A (j+1) * P (j+1) = A j * P j := by
          rw [hP, hA]
          calc (A j / g j) * (P j * g j) = (A j / g j * g j) * P j := by ring
            _ = A j * P j := by rw [Nat.div_mul_cancel hdA]
        have h2 : A 0 + (M 0 + R) * S1 (j+1) + S2 (j+1)
            = A 0 + (M 0 + R) * S1 j + S2 j := by
          rw [hS1, hS2, if_neg hg1, if_neg hg1]; ring
        rw [h1, h2]; exact hrec
  have hG : ∀ j, j ≤ n → B j * P j = T * S1 j := by
    intro j
    induction j with
    | zero => intro _; simp [P, S1, B, hflat]
    | succ j ih =>
      intro hj
      have hrec := ih (by omega)
      rcases hstep j (by omega) with ⟨hadd, hdiv⟩
      by_cases hg1 : g j = 1
      · obtain ⟨_, hB⟩ := hadd hg1
        have h1 : B (j+1) * P (j+1) = (B j + T) * P j := by
          rw [hP, hB, hg1, mul_one]
        have h2 : T * S1 (j+1) = T * S1 j + T * P j := by
          rw [hS1, if_pos hg1]; ring
        rw [h1, h2, ← hrec]; ring
      · obtain ⟨_, hB, _, hdB⟩ := hdiv hg1
        have h1 : B (j+1) * P (j+1) = B j * P j := by
          rw [hP, hB]
          calc (B j / g j) * (P j * g j) = (B j / g j * g j) * P j := by ring
            _ = B j * P j := by rw [Nat.div_mul_cancel hdB]
        have h2 : T * S1 (j+1) = T * S1 j := by rw [hS1, if_neg hg1]; ring
        rw [h1, h2]; exact hrec
  have hid : A 0 + R * S1 n + S2 n = n * S1 n := by
    have hkey : A 0 + (M 0 + R) * S1 n + S2 n = S1 n * (M 0 + n) := by
      have h : T * (A n * P n) = (B n * P n) * M n := by
        have h1 : T * (A n * P n) = (T * A n) * P n := by ring
        have h2 : (B n * P n) * M n = (B n * M n) * P n := by ring
        rw [h1, h2, hres]
      rw [hU n le_rfl, hG n le_rfl] at h
      have h' : T * (A 0 + (M 0 + R) * S1 n + S2 n) = T * (S1 n * (M 0 + n)) := by
        have h3 : T * S1 n * M n = T * (S1 n * (M 0 + n)) := by
          calc T * S1 n * M n = T * S1 n * (M 0 + n) := by rw [hMj n]
            _ = T * (S1 n * (M 0 + n)) := by ring
        rw [h3] at h; exact h
      exact Nat.eq_of_mul_eq_mul_left hT h'
    have e1 : A 0 + (M 0 + R) * S1 n + S2 n = (A 0 + R * S1 n + S2 n) + M 0 * S1 n := by ring
    have e2 : S1 n * (M 0 + n) = n * S1 n + M 0 * S1 n := by ring
    rw [e1, e2] at hkey
    exact Nat.add_right_cancel hkey
  refine ⟨hU, hG, hid, ?_⟩
  have hA0 : 0 < A 0 := positive hu R (N + (x0 + 0))
  by_contra hle
  have hnR : n ≤ R := by omega
  have h1 : n * S1 n ≤ R * S1 n := Nat.mul_le_mul_right _ hnR
  omega

/-- **Every excursion has length at least `R + 1`** (the fourth conjunct of
`excursion_scaled`). -/
theorem excursion_length_ge (hu : 0 < u) (hT : 0 < T)
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    {x0 n : ℕ} (hflat : (d x0).val = 0)
    (hlanes : ∀ j, j < n → (∃ g, 2 ≤ g ∧
        ∀ i, (sequence R u (N+(x0+j)+i*T)).gcd (N+(x0+j)+i*T+2) = g) ∨
      (∀ i, (sequence R u (N+(x0+j)+i*T)).gcd (N+(x0+j)+i*T+2) = 1))
    (hres : T * sequence R u (N+(x0+n)) = (d (x0+n)).val * (N+(x0+n)+2)) :
    R < n :=
  (excursion_scaled (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hu hT hper haff hflat hlanes hres).2.2.2


/-- **Two resets in a chain are at least `R + 2` apart.**  After a reset the next lane is flat;
if it adds, the excursion from it to the next reset has length at least `R + 1`, so the two
resets differ by at least `R + 2`.  (If the flat lane divides first, the distance is even
larger.) -/
theorem reset_spacing_ge (hu : 0 < u) (hT : 0 < T)
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    {x n : ℕ} (hflat : (d (x+1)).val = 0)
    (hadd0 : ∀ i, (sequence R u (N+(x+1)+i*T)).gcd (N+(x+1)+i*T+2) = 1)
    (hlanes : ∀ j, 1 ≤ j → j < n → (∃ g, 2 ≤ g ∧
        ∀ i, (sequence R u (N+(x+1+j)+i*T)).gcd (N+(x+1+j)+i*T+2) = g) ∨
      (∀ i, (sequence R u (N+(x+1+j)+i*T)).gcd (N+(x+1+j)+i*T+2) = 1))
    (hres : T * sequence R u (N+(x+1+n)) = (d (x+1+n)).val * (N+(x+1+n)+2)) :
    R + 2 ≤ n + 1 := by
  have hlanes' : ∀ j, j < n → (∃ g, 2 ≤ g ∧
      ∀ i, (sequence R u (N+((x+1)+j)+i*T)).gcd (N+((x+1)+j)+i*T+2) = g) ∨
    (∀ i, (sequence R u (N+((x+1)+j)+i*T)).gcd (N+((x+1)+j)+i*T+2) = 1) := by
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0; right; exact hadd0
    · exact hlanes j (by omega) hj
  have hlt : R < n := excursion_length_ge (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hu hT hper haff
    hflat hlanes' hres
  omega

/-- **The sharpened smoothness at the first lane after a flat adding lane.**  Let the lane
right after a flat adding lane divide by the constant gcd `g ≥ 2`.  Then
`(c + R - 1) / g` must be `(T / g)`-smooth: every prime factor of `(c + R - 1) / g` divides
`T / g`.

This is strictly stronger than `flat_value_smooth` (the case `g = 1`), and it is what kills
the configurations in the regime of a `T` with many prime factors: for instance `g = 2` cancels
the factor `2` of `T`, so `(c + R - 1) / 2` must be `(T / 2)`-smooth, which is a parity
obstruction that `flat_value_smooth` does not see. -/
theorem head_lane_smooth (hT : 0 < T) (hu : 0 < u) (hR : 1 ≤ R)
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    {x g : ℕ} (hflat : (d x).val = 0)
    (hadd : ∀ i, (sequence R u (N+x+i*T)).gcd (N+x+i*T+2) = 1)
    (hg : 2 ≤ g)
    (hx1 : ∀ i, (sequence R u (N+(x+1)+i*T)).gcd (N+(x+1)+i*T+2) = g) :
    ∀ q : ℕ, q.Prime → q ∣ (sequence R u (N+x) + R - 1) / g → q ∣ T / g := by
  let c := sequence R u (N+x)
  let A := sequence R u (N+(x+1))
  let B := (d (x+1)).val
  let M := N+(x+1)+2
  obtain ⟨hB1, hA1⟩ := lane_add (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff hadd
  rw [hflat, zero_add] at hB1
  have hA1' : A = c + (N+x+2) + R := hA1
  have hB1' : B = T := hB1
  -- the lane `x+1` in affine form
  have hgcd : ∀ i, (A + i*B).gcd (M + i*T) = g := by
    intro i
    have h := hx1 i
    have e1 : sequence R u (N+(x+1)+i*T) = A + i*B :=
      affine (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff (x+1) i
    have e2 : N+(x+1)+i*T+2 = M + i*T := by dsimp [M]; ring
    rw [e1, e2] at h
    exact h
  have hfix : g = (A.gcd M).gcd (B.gcd T) := fixed_divisor_eq hgcd
  have hgdA : g ∣ A := by rw [hfix]; exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have hgdM : g ∣ M := by rw [hfix]; exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have hgdT : g ∣ T := by rw [hfix]; exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  -- `A - M = c + R - 1`
  have hc : 0 < c := positive hu R (N+x)
  have hAM : A = M + (c + R - 1) := by
    rw [hA1']; dsimp [M, c]; omega
  have hgdC : g ∣ c + R - 1 := by
    have h1 : g ∣ M + (c + R - 1) := hAM ▸ hgdA
    have h2 : g ∣ (M + (c + R - 1)) - M := Nat.dvd_sub h1 hgdM
    rwa [Nat.add_sub_cancel_left] at h2
  have hdivA : A / g = M / g + (c + R - 1) / g := by
    have : A / g = (M + (c + R - 1)) / g := by rw [← hAM]
    rw [this]
    exact Nat.add_div_of_dvd_right hgdM
  intro q hq hqC
  have hW : (q : ℤ) ∣ ((T / ((A.gcd M).gcd (B.gcd T)) : ℕ) : ℤ)
      * ((A / ((A.gcd M).gcd (B.gcd T)) : ℕ) : ℤ)
      - ((B / ((A.gcd M).gcd (B.gcd T)) : ℕ) : ℤ)
        * ((M / ((A.gcd M).gcd (B.gcd T)) : ℕ) : ℤ) := by
    rw [← hfix]
    have hBdiv : B / g = T / g := by rw [hB1']
    have hnat : (T / g) * (A / g) = (B / g) * (M / g) + (T / g) * ((c + R - 1) / g) := by
      rw [hBdiv, hdivA]; ring
    have hint : ((T / g : ℕ) : ℤ) * ((A / g : ℕ) : ℤ) - ((B / g : ℕ) : ℤ) * ((M / g : ℕ) : ℤ)
        = (((T / g) * ((c + R - 1) / g) : ℕ) : ℤ) := by
      have hcast : (((T / g) * (A / g) : ℕ) : ℤ)
          = (((B / g) * (M / g) + (T / g) * ((c + R - 1) / g) : ℕ) : ℤ) := by rw [hnat]
      push_cast at hcast ⊢
      linarith
    rw [hint]
    have hqN : q ∣ (T / g) * ((c + R - 1) / g) := dvd_mul_of_dvd_right hqC _
    exact_mod_cast hqN
  have hconst : ∀ i, (A + i*B).gcd (M + i*T) = (A.gcd M).gcd (B.gcd T) := by
    intro i; rw [← hfix]; exact hgcd i
  have hqB : q ∣ B / ((A.gcd M).gcd (B.gcd T)) :=
    prime_dvd_reduced_slope_of_const (A := A) (B := B) (M := M) (T := T) hT hconst hq hW
  rw [← hfix, hB1'] at hqB
  exact hqB

/-- **The value after `k` consecutive additions from a flat lane.**  With `c` the value of the
flat lane and `M₀` its modulus, the value at the lane `x0+k` satisfies the subtraction free
identity `2 * a(N+x0+k) + k = 2 * k * (N+x0+k+2) + (2 * c + k * (2R - k))`, so
`2 * (a(N+x0+k) - k * (N+x0+k+2)) = 2 * c + k * (2R - 1 - k)`, i.e.
`a(N+x0+k) - k * (N+x0+k+2) = c + kR - k(k+1)/2`: the modulus cancels. -/
theorem head_value_form
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    {x0 k : ℕ} (hflat : (d x0).val = 0) (hk : k ≤ 2 * R)
    (hadd : ∀ j, j < k → ∀ i, (sequence R u (N+(x0+j)+i*T)).gcd (N+(x0+j)+i*T+2) = 1) :
    2 * sequence R u (N+(x0+k)) + k =
      2 * k * (N+(x0+k)+2) + (2 * sequence R u (N+x0) + k * (2 * R - k)) := by
  have hA : ∀ j, j ≤ k → 2 * sequence R u (N+(x0+j)) + j =
      2 * sequence R u (N+x0) + j * (2 * (N+x0+2) + j + 2 * R) := by
    intro j
    induction j with
    | zero =>
      intro _
      have e : x0 + 0 = x0 := by ring
      rw [e]; ring
    | succ j ih =>
      intro hj
      obtain ⟨_, hA'⟩ := lane_add (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff
        (x := x0+j) (hadd j (by omega))
      have e : x0 + (j+1) = (x0 + j) + 1 := by ring
      have eN : N + ((x0 + j) + 1) = N + (x0+j) + 1 := by ring
      have hstep : sequence R u (N+(x0+j)+1) =
          sequence R u (N+(x0+j)) + (N+(x0+j)+2) + R := by
        rw [← eN]; exact hA'
      have ih' := ih (by omega)
      calc 2 * sequence R u (N+((x0+j)+1)) + (j+1)
          = 2 * (sequence R u (N+(x0+j)) + (N+(x0+j)+2) + R) + (j+1) := by rw [eN, hstep]
        _ = 2 * sequence R u (N+(x0+j)) + 2 * (N+(x0+j)+2) + 2 * R + (j+1) := by ring
        _ = (2 * sequence R u (N+(x0+j)) + j) + 2 * (N+(x0+j)+2) + 2 * R + 1 := by ring
        _ = (2 * sequence R u (N+x0) + j * (2 * (N+x0+2) + j + 2 * R))
              + 2 * (N+(x0+j)+2) + 2 * R + 1 := by rw [ih']
        _ = 2 * sequence R u (N+x0) + (j+1) * (2 * (N+x0+2) + (j+1) + 2 * R) := by ring
  have hkA := hA k le_rfl
  have hM : N+(x0+k)+2 = (N+x0+2) + k := by ring
  rw [hM]
  have hsub : k * (2 * R - k) = 2 * k * R - k * k := by
    rw [Nat.mul_sub_left_distrib]; ring
  have hkR : k * k ≤ 2 * k * R := by
    have : k ≤ 2 * R := hk
    calc k * k ≤ k * (2 * R) := Nat.mul_le_mul_left k this
      _ = 2 * k * R := by ring
  calc 2 * sequence R u (N+(x0+k)) + k
      = 2 * sequence R u (N+x0) + k * (2 * (N+x0+2) + k + 2 * R) := hkA
    _ = 2 * k * ((N+x0+2) + k) + (2 * sequence R u (N+x0) + k * (2 * R - k)) := by
        zify [hkR] at hsub ⊢
        push_cast at hsub ⊢
        rw [hsub]; ring


/-- **The sharpened smoothness along the whole head of an excursion.**  Let the flat lane `x0`
be followed by `k` consecutive addition lanes and let the lane `x0+k` divide by the constant
gcd `g ≥ 2`.  Then every prime factor of
`(a(N+x0+k) - k * (N+x0+k+2)) / g` divides `k * T / g`.  By `head_value_form` the numerator is
`c + kR - k(k+1)/2`, so this says that `(c + kR - k(k+1)/2) / g` is `(kT/g)`-smooth.

For `k = 1` this is `head_lane_smooth`. -/
theorem head_lane_smooth_k (hT : 0 < T) (hu : 0 < u)
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    {x0 k g : ℕ} (hflat : (d x0).val = 0) (hk : k + 1 ≤ 2 * R)
    (hadd : ∀ j, j < k → ∀ i, (sequence R u (N+(x0+j)+i*T)).gcd (N+(x0+j)+i*T+2) = 1)
    (hg : 2 ≤ g)
    (hxk : ∀ i, (sequence R u (N+(x0+k)+i*T)).gcd (N+(x0+k)+i*T+2) = g) :
    ∀ q : ℕ, q.Prime →
      q ∣ (sequence R u (N+(x0+k)) - k * (N+(x0+k)+2)) / g → q ∣ k * T / g := by
  let A := sequence R u (N+(x0+k))
  let B := (d (x0+k)).val
  let M := N+(x0+k)+2
  have hB : B = k * T := by
    have hB' : ∀ j, j ≤ k → (d (x0+j)).val = j * T := by
      intro j
      induction j with
      | zero =>
        intro _
        have e : x0 + 0 = x0 := by ring
        rw [e, Nat.zero_mul]; exact hflat
      | succ j ih =>
        intro hj
        obtain ⟨hB1, _⟩ := lane_add (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff
          (x := x0+j) (hadd j (by omega))
        have e : x0 + (j+1) = (x0 + j) + 1 := by ring
        rw [e, hB1, ih (by omega)]; ring
    exact hB' k le_rfl
  have hgcd : ∀ i, (A + i*B).gcd (M + i*T) = g := by
    intro i
    have h := hxk i
    have e1 : sequence R u (N+(x0+k)+i*T) = A + i*B :=
      affine (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff (x0+k) i
    have e2 : N+(x0+k)+i*T+2 = M + i*T := by dsimp [M]; ring
    rw [e1, e2] at h
    exact h
  have hfix : g = (A.gcd M).gcd (B.gcd T) := fixed_divisor_eq hgcd
  have hgdA : g ∣ A := by rw [hfix]; exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have hgdM : g ∣ M := by rw [hfix]; exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  -- `g ∣ T`: the fixed divisor is `gcd (gcd A M) (gcd B T)`, and `gcd (kT) T = T`
  have hgdT : g ∣ T := by
    rw [hfix]
    have h1 : B.gcd T = T := by
      rw [hB]; exact Nat.gcd_eq_right (by rw [mul_comm]; exact dvd_mul_right T k)
    rw [h1]
    exact Nat.gcd_dvd_right _ _
  set D := A - k * M
  have hgdD : g ∣ D := by
    have h1 : g ∣ A := hgdA
    have h2 : g ∣ k * M := dvd_mul_of_dvd_right hgdM k
    exact Nat.dvd_sub h1 h2
  have hform := head_value_form (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff hflat (by omega) hadd
  have hY : k ≤ 2 * sequence R u (N+x0) + k * (2 * R - k) := by
    have h1 : k * (2 * R - k) = k * (2 * R - 1 - k) + k := by
      have h2 : 2 * R - k = (2 * R - 1 - k) + 1 := by omega
      rw [h2, Nat.mul_add, mul_one]
    rw [h1]; omega
  have hle : k * M ≤ A := by
    have h3 : 2 * A + k = 2 * (k * M) + (2 * sequence R u (N+x0) + k * (2 * R - k)) := by
      dsimp [A, M]; rw [hform]; ring
    omega
  have hAD : A = k * M + D := by dsimp [D]; omega
  have hdivA : A / g = (k * M) / g + D / g := by
    rw [hAD]
    exact Nat.add_div_of_dvd_left hgdD
  have hdivkM : (k * M) / g = k * (M / g) := Nat.mul_div_assoc k hgdM
  have hdivkT : (k * T) / g = k * (T / g) := Nat.mul_div_assoc k hgdT
  intro q hq hqD
  have hW : (q : ℤ) ∣ ((T / ((A.gcd M).gcd (B.gcd T)) : ℕ) : ℤ)
      * ((A / ((A.gcd M).gcd (B.gcd T)) : ℕ) : ℤ)
      - ((B / ((A.gcd M).gcd (B.gcd T)) : ℕ) : ℤ)
        * ((M / ((A.gcd M).gcd (B.gcd T)) : ℕ) : ℤ) := by
    rw [← hfix]
    have hBdiv : B / g = k * (T / g) := by rw [hB, hdivkT]
    have hnat : (T / g) * (A / g) = (B / g) * (M / g) + (T / g) * (D / g) := by
      rw [hBdiv, hdivA, hdivkM]; ring
    have hint : ((T / g : ℕ) : ℤ) * ((A / g : ℕ) : ℤ) - ((B / g : ℕ) : ℤ) * ((M / g : ℕ) : ℤ)
        = (((T / g) * (D / g) : ℕ) : ℤ) := by
      have hcast : (((T / g) * (A / g) : ℕ) : ℤ)
          = (((B / g) * (M / g) + (T / g) * (D / g) : ℕ) : ℤ) := by rw [hnat]
      push_cast at hcast ⊢
      linarith
    rw [hint]
    have hqN : q ∣ (T / g) * (D / g) := dvd_mul_of_dvd_right hqD _
    exact_mod_cast hqN
  have hconst : ∀ i, (A + i*B).gcd (M + i*T) = (A.gcd M).gcd (B.gcd T) := by
    intro i; rw [← hfix]; exact hgcd i
  have hqB : q ∣ B / ((A.gcd M).gcd (B.gcd T)) :=
    prime_dvd_reduced_slope_of_const (A := A) (B := B) (M := M) (T := T) hT hconst hq hW
  rw [← hfix] at hqB
  rw [hB] at hqB
  exact hqB

/-- **A flat run halves the value at every step.**  If the flat lane `x` is followed by `L`
division lanes (each with a constant gcd `≥ 2`), then `2 ^ L ≤ a(N+x)`.  Since the flat value
after a reset is at most `6 * T`, the flat run has length at most `log₂(6T)`. -/
theorem flat_run_pow_two (hu : 0 < u)
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    {x L : ℕ} (hflat : (d x).val = 0)
    (hdiv : ∀ j, j < L → ∃ g, 2 ≤ g ∧
      ∀ i, (sequence R u (N+(x+j)+i*T)).gcd (N+(x+j)+i*T+2) = g) :
    2 ^ L ≤ sequence R u (N+x) := by
  have hA : ∀ j, j ≤ L → 2 ^ j * sequence R u (N+(x+j)) ≤ sequence R u (N+x) := by
    intro j
    induction j with
    | zero =>
      intro _
      have e : x + 0 = x := by ring
      rw [e]; simp
    | succ j ih =>
      intro hj
      obtain ⟨g, hg2, hx⟩ := hdiv j (by omega)
      have hA1 : sequence R u (N+(x+j)+1) = sequence R u (N+(x+j)) / g :=
        lane_div_value (d := d) (R:=R) (u:=u) (T:=T) (N:=N) (by omega : g ≠ 1) hx
      have hgdA : g ∣ sequence R u (N+(x+j)) := by
        have h0 := hx 0
        simp only [zero_mul, add_zero] at h0
        rw [← h0]; exact Nat.gcd_dvd_left _ _
      have e : x + (j+1) = (x + j) + 1 := by ring
      have eN : N + ((x + j) + 1) = N + (x + j) + 1 := by ring
      rw [e, eN, hA1]
      have h1 : 2 ^ (j+1) * (sequence R u (N+(x+j)) / g) = 2 ^ j * (2 * (sequence R u (N+(x+j)) / g)) := by
        ring
      rw [h1]
      have h2 : 2 * (sequence R u (N+(x+j)) / g) ≤ sequence R u (N+(x+j)) := by
        have h3 : sequence R u (N+(x+j)) / g * g = sequence R u (N+(x+j)) := Nat.div_mul_cancel hgdA
        calc 2 * (sequence R u (N+(x+j)) / g) ≤ g * (sequence R u (N+(x+j)) / g) :=
              Nat.mul_le_mul_right _ hg2
          _ = sequence R u (N+(x+j)) := by rw [mul_comm]; exact h3
      exact (Nat.mul_le_mul_left (2 ^ j) h2).trans (ih (by omega))
  have hpos : 0 < sequence R u (N+(x+L)) := positive hu R (N+(x+L))
  have hL := hA L le_rfl
  have h1 : 2 ^ L ≤ 2 ^ L * sequence R u (N+(x+L)) := Nat.le_mul_of_pos_right _ hpos
  exact h1.trans hL


/-- **One step of the chain.**  Let `x` be a reset.  The flat lane `x+1` may divide `L` times
(staying flat), then it adds and the excursion runs for `n` lanes to the next reset at
`x+L+1+n`.  Then the two resets differ by `L + 1 + n ≥ L + R + 2`. -/
theorem chain_step_advance (hu : 0 < u) (hT : 0 < T)
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    {x L n : ℕ}
    (hflatL : (d ((x+1)+L)).val = 0)
    (hadd0 : ∀ i, (sequence R u (N+((x+1)+L)+i*T)).gcd (N+((x+1)+L)+i*T+2) = 1)
    (hlanes : ∀ j, 1 ≤ j → j < n → (∃ g, 2 ≤ g ∧
        ∀ i, (sequence R u (N+((x+1)+L+j)+i*T)).gcd (N+((x+1)+L+j)+i*T+2) = g) ∨
      (∀ i, (sequence R u (N+((x+1)+L+j)+i*T)).gcd (N+((x+1)+L+j)+i*T+2) = 1))
    (hres : T * sequence R u (N+((x+1)+L+n)) = (d ((x+1)+L+n)).val * (N+((x+1)+L+n)+2)) :
    R + 2 + L ≤ n + 1 + L := by
  have hlanes' : ∀ j, j < n → (∃ g, 2 ≤ g ∧
      ∀ i, (sequence R u (N+((x+1)+L+j)+i*T)).gcd (N+((x+1)+L+j)+i*T+2) = g) ∨
    (∀ i, (sequence R u (N+((x+1)+L+j)+i*T)).gcd (N+((x+1)+L+j)+i*T+2) = 1) := by
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0
      have e : (x+1) + L + 0 = (x+1) + L := by ring
      right; intro i; rw [e]; exact hadd0 i
    · exact hlanes j (by omega) hj
  have hlt : R < n := excursion_length_ge (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hu hT hper haff
    hflatL hlanes' hres
  omega

/-- **The reset identity relating the excursion to the reset data.**  At a reset lane the
slope is `(T / m') * p` (`reset_structure`) and also `T * S1 / P` (`excursion_scaled`), so

`p * P = m' * S1`

where `P` is the product of all the lane divisors of the excursion, `S1` the sum of the
`P i` over its addition lanes, `p` the reduced reset value and `m'` the reduced reset modulus.
In particular `m' ∣ p * P`, and since `p` is coprime to `m'`, `m' ∣ P`. -/
theorem reset_scaled_identity (hu : 0 < u) (hT : 0 < T)
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    {x0 n : ℕ} (hflat : (d x0).val = 0)
    (hlanes : ∀ j, j < n → (∃ g, 2 ≤ g ∧
        ∀ i, (sequence R u (N+(x0+j)+i*T)).gcd (N+(x0+j)+i*T+2) = g) ∨
      (∀ i, (sequence R u (N+(x0+j)+i*T)).gcd (N+(x0+j)+i*T+2) = 1))
    (hres : T * sequence R u (N+(x0+n)) = (d (x0+n)).val * (N+(x0+n)+2))
    (hpos : 0 < (d (x0+n)).val) :
    (sequence R u (N+(x0+n)) / ((sequence R u (N+(x0+n))).gcd (N+(x0+n)+2)))
      * ((Finset.range n).prod (fun i =>
          (sequence R u (N+(x0+i))).gcd (N+(x0+i)+2)))
    = ((N+(x0+n)+2) / ((sequence R u (N+(x0+n))).gcd (N+(x0+n)+2)))
      * ((Finset.range n).sum (fun i =>
          if (sequence R u (N+(x0+i))).gcd (N+(x0+i)+2) = 1 then
            (Finset.range i).prod (fun j =>
              (sequence R u (N+(x0+j))).gcd (N+(x0+j)+2))
          else 0)) := by
  set g := (sequence R u (N+(x0+n))).gcd (N+(x0+n)+2)
  set p := sequence R u (N+(x0+n)) / g
  set m := (N+(x0+n)+2) / g
  set P := (Finset.range n).prod (fun i =>
    (sequence R u (N+(x0+i))).gcd (N+(x0+i)+2))
  set S1 := (Finset.range n).sum (fun i =>
    if (sequence R u (N+(x0+i))).gcd (N+(x0+i)+2) = 1 then
      (Finset.range i).prod (fun j =>
        (sequence R u (N+(x0+j))).gcd (N+(x0+j)+2))
    else 0)
  obtain ⟨_, hG, _, _⟩ := excursion_scaled (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hu hT hper haff
    hflat hlanes hres
  have hGn : (d (x0+n)).val * P = T * S1 := hG n le_rfl
  obtain ⟨hcop, _, hmT, hB⟩ := reset_structure (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hT hu hpos hres
  have hB' : (d (x0+n)).val = (T / m) * p := hB
  obtain ⟨t, ht⟩ := hmT
  have htpos : 0 < t := by
    by_contra h0
    have h0' : t = 0 := Nat.eq_zero_of_not_pos h0
    rw [h0', mul_zero] at ht
    omega
  have hmpos : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _))
    (Nat.gcd_pos_of_pos_right _ (by omega))
  have hTm : T / m = t := by rw [ht]; exact Nat.mul_div_right t hmpos
  have key : t * (p * P) = t * (m * S1) := by
    calc t * (p * P) = (t * p) * P := by ring
      _ = ((T / m) * p) * P := by rw [hTm]
      _ = (d (x0+n)).val * P := by rw [← hB']
      _ = T * S1 := hGn
      _ = (m * t) * S1 := by rw [ht]
      _ = t * (m * S1) := by ring
  exact Nat.eq_of_mul_eq_mul_left htpos key

/-- **The reduced reset modulus divides the product of the excursion divisors.**  Immediate
from `reset_scaled_identity` and `p ⊥ m'`. -/
theorem reduced_modulus_dvd_divisor_product (hu : 0 < u) (hT : 0 < T)
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    {x0 n : ℕ} (hflat : (d x0).val = 0)
    (hlanes : ∀ j, j < n → (∃ g, 2 ≤ g ∧
        ∀ i, (sequence R u (N+(x0+j)+i*T)).gcd (N+(x0+j)+i*T+2) = g) ∨
      (∀ i, (sequence R u (N+(x0+j)+i*T)).gcd (N+(x0+j)+i*T+2) = 1))
    (hres : T * sequence R u (N+(x0+n)) = (d (x0+n)).val * (N+(x0+n)+2))
    (hpos : 0 < (d (x0+n)).val) :
    (N+(x0+n)+2) / ((sequence R u (N+(x0+n))).gcd (N+(x0+n)+2)) ∣
      (Finset.range n).prod (fun i =>
        (sequence R u (N+(x0+i))).gcd (N+(x0+i)+2)) := by
  set g := (sequence R u (N+(x0+n))).gcd (N+(x0+n)+2)
  set p := sequence R u (N+(x0+n)) / g
  set m := (N+(x0+n)+2) / g
  have hid := reset_scaled_identity (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hu hT hper haff
    hflat hlanes hres hpos
  obtain ⟨hcop, _, _, _⟩ := reset_structure (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hT hu hpos hres
  have hm : m ∣ p * ((Finset.range n).prod (fun i =>
      (sequence R u (N+(x0+i))).gcd (N+(x0+i)+2))) :=
    ⟨(Finset.range n).sum (fun i =>
      if (sequence R u (N+(x0+i))).gcd (N+(x0+i)+2) = 1 then
        (Finset.range i).prod (fun j =>
          (sequence R u (N+(x0+j))).gcd (N+(x0+j)+2))
      else 0), hid⟩
  have hcop2 : Nat.Coprime m p := by rw [Nat.Coprime, Nat.gcd_comm]; exact hcop
  exact Nat.Coprime.dvd_of_dvd_mul_left hcop2 hm



/-- For a prime `p` not dividing `y`, some `k` makes `p` divide `x + k*y`. -/
theorem exists_k_of_not_dvd {p x y : ℕ} (hp : p.Prime) (hy : ¬ p ∣ y) :
    ∃ k : ℕ, p ∣ x + k * y := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hyne : (y : ZMod p) ≠ 0 := by
    intro hz
    apply hy
    have h1 : ((y : ℤ) : ZMod p) = 0 := by rw [Int.cast_natCast]; exact hz
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (y : ℤ) p).mp h1
  set kk : ZMod p := -((x : ZMod p)) * ((y : ZMod p))⁻¹
  have hx : (x : ZMod p) + kk * (y : ZMod p) = 0 := by
    have hy' : (y : ZMod p) * ((y : ZMod p))⁻¹ = 1 := mul_inv_cancel₀ hyne
    dsimp [kk]
    linear_combination (-((x : ZMod p))) * hy'
  refine ⟨kk.val, ?_⟩
  have hk : ((kk.val : ℕ) : ZMod p) = kk := ZMod.natCast_zmod_val kk
  have h : (((x + kk.val * y : ℕ) : ℤ) : ZMod p) = 0 := by
    rw [Int.cast_natCast]
    push_cast
    rw [hk]
    exact hx
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h

/-- **The reduced lane has gcd one.**  If the gcd of `A + k*B` and `M + k*T` is constant, then
the reduced progressions `A/d + k*(B/d)` and `M/d + k*(T/d)` are coprime for every `k`. -/
theorem reduced_gcd_one {A B M T d : ℕ} (hT : 0 < T) (hd : d = (A.gcd M).gcd (B.gcd T))
    (hconst : ∀ k, (A + k*B).gcd (M + k*T) = d) (k : ℕ) :
    (A/d + k*(B/d)).gcd (M/d + k*(T/d)) = 1 := by
  have hred := gcd_reduce (A:=A) (B:=B) (M:=M) (T:=T) k
  rw [← hd, hconst k] at hred
  have hdpos : 0 < d := by
    rw [hd]
    exact Nat.gcd_pos_of_pos_right _ (Nat.gcd_pos_of_pos_right _ hT)
  have h1 : d * ((A/d + k*(B/d)).gcd (M/d + k*(T/d))) = d * 1 := by
    rw [← hred, Nat.mul_one]
  exact Nat.eq_of_mul_eq_mul_left hdpos h1

/-- **Condition (i) of the exact criterion.**  Let the lane gcd be constant and write
`d = gcd (gcd A M) (gcd B T)`.  Every prime dividing both reduced data `M/d` and `T/d` divides
the reduced slope `B/d` and does not divide the reduced value `A/d`. -/
theorem prime_dvd_reduced_slope_of_gcd_mt {A B M T d : ℕ} (hT : 0 < T)
    (hd : d = (A.gcd M).gcd (B.gcd T))
    (hconst : ∀ k, (A + k*B).gcd (M + k*T) = d)
    {p : ℕ} (hp : p.Prime) (hpm : p ∣ M/d) (hpt : p ∣ T/d) :
    p ∣ B/d ∧ ¬ p ∣ A/d := by
  have hred := fun k => reduced_gcd_one (A:=A) (B:=B) (M:=M) (T:=T) (d:=d) hT hd hconst k
  refine ⟨?_, ?_⟩
  · by_contra hnb
    obtain ⟨k, hk⟩ := exists_k_of_not_dvd (x := A/d) (y := B/d) hp hnb
    have hmkt : p ∣ M/d + k*(T/d) := by
      have h2 : p ∣ k*(T/d) := dvd_mul_of_dvd_right hpt k
      exact dvd_add hpm h2
    have hgk : p ∣ (A/d + k*(B/d)).gcd (M/d + k*(T/d)) := Nat.dvd_gcd hk hmkt
    rw [hred k] at hgk
    exact hp.not_dvd_one hgk
  · intro hpa
    have hm0 : p ∣ M/d + 0*(T/d) := by simpa using hpm
    have ha0 : p ∣ A/d + 0*(B/d) := by simpa using hpa
    have hgk : p ∣ (A/d + 0*(B/d)).gcd (M/d + 0*(T/d)) := Nat.dvd_gcd ha0 hm0
    rw [hred 0] at hgk
    exact hp.not_dvd_one hgk

/-- **Condition (ii) of the exact criterion (smoothness of the reduced determinant).**  With
`d = gcd (gcd A M) (gcd B T)` and `W = (T/d)*(A/d) - (B/d)*(M/d)`, every prime factor of `W`
divides the reduced period `T/d`.  This is strictly stronger than
`prime_dvd_reduced_slope_of_const` (which only gives `p | B/d`). -/
theorem prime_dvd_reduced_period_of_const {A B M T d : ℕ} (hT : 0 < T)
    (hd : d = (A.gcd M).gcd (B.gcd T))
    (hconst : ∀ k, (A + k*B).gcd (M + k*T) = d)
    {p : ℕ} (hp : p.Prime)
    (hpW : (p : ℤ) ∣ ((T/d : ℕ) : ℤ) * ((A/d : ℕ) : ℤ)
          - ((B/d : ℕ) : ℤ) * ((M/d : ℕ) : ℤ)) :
    p ∣ T/d := by
  have hpb : p ∣ B/d := by
    have h1 : (p : ℤ) ∣ ((T/((A.gcd M).gcd (B.gcd T)) : ℕ) : ℤ)
            * ((A/((A.gcd M).gcd (B.gcd T)) : ℕ) : ℤ)
          - ((B/((A.gcd M).gcd (B.gcd T)) : ℕ) : ℤ)
            * ((M/((A.gcd M).gcd (B.gcd T)) : ℕ) : ℤ) := by rw [← hd]; exact hpW
    have h2 : ∀ k, (A + k*B).gcd (M + k*T) = (A.gcd M).gcd (B.gcd T) := by
      intro k; rw [← hd]; exact hconst k
    have h3 := prime_dvd_reduced_slope_of_const (A:=A) (B:=B) (M:=M) (T:=T) hT h2 hp h1
    rwa [← hd] at h3
  have hred := fun k => reduced_gcd_one (A:=A) (B:=B) (M:=M) (T:=T) (d:=d) hT hd hconst k
  have hpta : p ∣ (T/d) * (A/d) := by
    have hbm : p ∣ (B/d) * (M/d) := by
      rw [mul_comm]; exact dvd_mul_of_dvd_right hpb (M/d)
    have h2 : (p : ℤ) ∣ ((B/d : ℕ) : ℤ) * ((M/d : ℕ) : ℤ) := by exact_mod_cast hbm
    have h3 := dvd_add hpW h2
    have h4 : (p : ℤ) ∣ ((T/d : ℕ) : ℤ) * ((A/d : ℕ) : ℤ) := by
      have e : (((T/d : ℕ) : ℤ) * ((A/d : ℕ) : ℤ)
          - ((B/d : ℕ) : ℤ) * ((M/d : ℕ) : ℤ)) + ((B/d : ℕ) : ℤ) * ((M/d : ℕ) : ℤ)
          = ((T/d : ℕ) : ℤ) * ((A/d : ℕ) : ℤ) := by ring
      rw [e] at h3
      exact h3
    exact_mod_cast h4
  by_cases hpa : p ∣ A/d
  · by_contra hnt
    obtain ⟨k, hk⟩ := exists_k_of_not_dvd (x := M/d) (y := T/d) hp hnt
    have hakb : p ∣ A/d + k*(B/d) := by
      have h2 : p ∣ k*(B/d) := dvd_mul_of_dvd_right hpb k
      exact dvd_add hpa h2
    have hgk : p ∣ (A/d + k*(B/d)).gcd (M/d + k*(T/d)) := Nat.dvd_gcd hakb hk
    rw [hred k] at hgk
    exact hp.not_dvd_one hgk
  · exact (hp.dvd_mul.mp hpta).resolve_right hpa

/-- **The head-lane form of condition (i).**  If the slope is `k*T` (the `k`-th lane after a
flat lane), then `gcd (M/d) (T/d)` is coprime to the reduced value `A/d`. -/
theorem head_lane_coprime {A M T k : ℕ} (hT : 0 < T)
    (hconst : ∀ i, (A + i*(k*T)).gcd (M + i*T) = (A.gcd M).gcd T) :
    ((M/((A.gcd M).gcd T)).gcd (T/((A.gcd M).gcd T))).Coprime
      (A/((A.gcd M).gcd T)) := by
  have hkT : (k*T).gcd T = T := Nat.gcd_eq_right (by rw [mul_comm]; exact dvd_mul_right T k)
  set d := (A.gcd M).gcd T
  have hd : d = (A.gcd M).gcd ((k*T).gcd T) := by rw [hkT]
  have hconst' : ∀ i, (A + i*(k*T)).gcd (M + i*T) = d := hconst
  by_contra hne
  have hne' : ((M/d).gcd (T/d)).gcd (A/d) ≠ 1 := hne
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne'
  have hpm : p ∣ M/d := (hpdvd.trans (Nat.gcd_dvd_left _ _)).trans (Nat.gcd_dvd_left _ _)
  have hpt : p ∣ T/d := (hpdvd.trans (Nat.gcd_dvd_left _ _)).trans (Nat.gcd_dvd_right _ _)
  have hpa : p ∣ A/d := hpdvd.trans (Nat.gcd_dvd_right _ _)
  have h := (prime_dvd_reduced_slope_of_gcd_mt (A:=A) (B:=k*T) (M:=M) (T:=T) (d:=d)
    hT hd hconst' hp hpm hpt).2
  exact h hpa

/-- A block of division lanes does not change a sum that only counts addition lanes. -/
private theorem sum_block {f gg : ℕ → ℕ} {a b : ℕ} (hab : a ≤ b)
    (h : ∀ i, a ≤ i → i < b → gg i ≠ 1) :
    (Finset.range b).sum (fun i => if gg i = 1 then f i else 0) =
      (Finset.range a).sum (fun i => if gg i = 1 then f i else 0) := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; rfl
  | succ b ih =>
    by_cases hab' : a ≤ b
    · have hb : gg b ≠ 1 := h b hab' (by omega)
      have ih' := ih hab' (fun i hi1 hi2 => h i hi1 (by omega))
      simp only [Finset.sum_range_succ, if_neg hb, add_zero, ih']
    · have ha : a = b + 1 := by omega
      subst ha; rfl

/-- **A least flat value cannot have a reset preceded by `R` division lanes.**

This is the local core of `all_lag_false`.  The assumptions describe one excursion from a
least-valued flat lane to a reset, and only require the last `R` lanes of that excursion to
divide.  The excursion identities force the initial flat value, the reduced reset value, and
the weighted addition sum to be equal.  The last divisor then divides two consecutive
moduli. -/
theorem min_flat_reset_no_full_division_trail (hR : 4 ≤ R) (hu : 0 < u) (hT : 0 < T)
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    {x0 n : ℕ} (hflat : (d x0).val = 0)
    (hmin : ∀ y, (d y).val = 0 →
      sequence R u (N+x0) ≤ sequence R u (N+y))
    (hlanes : ∀ j, j < n →
      (∃ g, 2 ≤ g ∧ ∀ k,
        (sequence R u (N+(x0+j)+k*T)).gcd (N+(x0+j)+k*T+2) = g) ∨
      (∀ k, (sequence R u (N+(x0+j)+k*T)).gcd (N+(x0+j)+k*T+2) = 1))
    (hreset : 0 < (d (x0+n)).val ∧ (d (x0+n+1)).val = 0 ∧
      T * sequence R u (N+(x0+n)) = (d (x0+n)).val * (N+(x0+n)+2))
    (hresetDiv : 2 ≤
      (sequence R u (N+(x0+n))).gcd (N+(x0+n)+2))
    (htrail : ∀ i, 1 ≤ i → i ≤ R → ∃ g, 2 ≤ g ∧
      ∀ k, (sequence R u (N+(x0+(n-i))+k*T)).gcd
        (N+(x0+(n-i))+k*T+2) = g) : False := by
  let A : ℕ → ℕ := fun j => sequence R u (N + (x0 + j))
  let M : ℕ → ℕ := fun j => N + (x0 + j) + 2
  let g : ℕ → ℕ := fun j => (A j).gcd (M j)
  let P : ℕ → ℕ := fun j => (Finset.range j).prod (fun i => g i)
  let S1 : ℕ → ℕ := fun j => (Finset.range j).sum (fun i => if g i = 1 then P i else 0)
  let S2 : ℕ → ℕ := fun j => (Finset.range j).sum (fun i => if g i = 1 then i * P i else 0)
  have hscaled := excursion_scaled (R:=R) (u:=u) (T:=T) (N:=N) (d:=d)
    hu hT hper haff hflat hlanes hreset.2.2
  have hid : A 0 + R * S1 n + S2 n = n * S1 n := by
    simpa [A, M, g, P, S1, S2] using hscaled.2.2.1
  have hnR : R < n := hscaled.2.2.2
  have hMstep : ∀ j, M (j+1) = M j + 1 := fun j => by dsimp [M]; omega
  have hPstep : ∀ j, P (j+1) = P j * g j :=
    fun j => by simp [P, Finset.prod_range_succ]
  have hS1step : ∀ j, S1 (j+1) = S1 j + (if g j = 1 then P j else 0) :=
    fun j => by simp [S1, Finset.sum_range_succ]
  have hS2step : ∀ j, S2 (j+1) = S2 j + (if g j = 1 then j * P j else 0) :=
    fun j => by simp [S2, Finset.sum_range_succ]
  have htrail_div : ∀ j, n-R ≤ j → j < n → g j ≠ 1 := by
    intro j hjlo hjhi
    obtain ⟨gg, hgg2, hgg⟩ := htrail (n-j) (by omega) (by omega)
    have h0 := hgg 0
    simp only [zero_mul, add_zero] at h0
    have hidx : n - (n-j) = j := by omega
    have hgj : g j = gg := by simpa [g, A, M, hidx] using h0
    omega
  have hS1tail : S1 n = S1 (n-R) :=
    sum_block (f := P) (gg := g) (a := n-R) (b := n) (by omega) htrail_div
  have hS2tail : S2 n = S2 (n-R) :=
    sum_block (f := fun i => i * P i) (gg := g) (a := n-R) (b := n) (by omega) htrail_div
  have hS2le : ∀ j, S2 j ≤ (j-1) * S1 j := by
    intro j
    induction j with
    | zero => simp [S1, S2]
    | succ j ih =>
      have h1 : S2 j ≤ j * S1 j := by
        calc S2 j ≤ (j-1) * S1 j := ih
          _ ≤ j * S1 j := Nat.mul_le_mul_right (S1 j) (by omega)
      by_cases hg1 : g j = 1
      · rw [hS1step, hS2step, if_pos hg1, if_pos hg1, Nat.add_sub_cancel]
        have h2 : j * S1 j + j * P j = j * (S1 j + P j) := by ring
        omega
      · rw [hS1step, hS2step, if_neg hg1, if_neg hg1, Nat.add_sub_cancel]
        simp only [Nat.add_zero]
        omega
  have hidTail : A 0 + S2 (n-R) = (n-R) * S1 (n-R) := by
    have hq : n = (n-R) + R := by omega
    have hid' : A 0 + R * S1 (n-R) + S2 (n-R) = n * S1 (n-R) := by
      simpa [hS1tail, hS2tail] using hid
    have hid'' : A 0 + R * S1 (n-R) + S2 (n-R) = ((n-R)+R) * S1 (n-R) := by
      calc A 0 + R * S1 (n-R) + S2 (n-R) = n * S1 (n-R) := hid'
        _ = ((n-R)+R) * S1 (n-R) := by rw [← hq]
    nlinarith [hid'']
  have hS1le : S1 (n-R) ≤ A 0 := by
    let q := n - R
    have hqpos : 1 ≤ q := by dsimp [q]; omega
    have hq : q = (q-1) + 1 := by dsimp [q]; omega
    have hqmul : q * S1 q = (q-1) * S1 q + S1 q := by
      calc q * S1 q = ((q-1)+1) * S1 q := by congr 1
        _ = (q-1) * S1 q + S1 q := by rw [Nat.add_mul]; simp
    have hidTailQ : A 0 + S2 q = q * S1 q := by simpa [q] using hidTail
    nlinarith [hidTailQ, hS2le q, hqmul]
  have hresetNext : A (n+1) = A n / g n := by
    have hgn : 2 ≤ g n := by simpa [A, M, g] using hresetDiv
    have hne : g n ≠ 1 := by omega
    have hseq : sequence R u (N+(x0+n)+1) =
        if (A n).gcd (M n) = 1 then A n + M n + R else A n / (A n).gcd (M n) := by
      rw [OMA.S_oeis_a262922.sequence]
    have hidx : N + (x0+(n+1)) = N+(x0+n)+1 := by omega
    dsimp [A, g, M]
    rw [hidx, hseq, if_neg hne]
  have hresetIdentity := reset_scaled_identity (R:=R) (u:=u) (T:=T) (N:=N) (d:=d)
    hu hT hper haff hflat hlanes hreset.2.2 hreset.1
  have hresetIdentity' : (A n / g n) * P n = (M n / g n) * S1 n := by
    simpa [A, M, g, P, S1] using hresetIdentity
  have hmodulusDividesProduct := reduced_modulus_dvd_divisor_product
    (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hu hT hper haff hflat hlanes
    hreset.2.2 hreset.1
  have hmodulusDividesProduct' : M n / g n ∣ P n := by
    simpa [A, M, g, P] using hmodulusDividesProduct
  have hPpos : 0 < P n := by
    apply Finset.prod_pos
    intro i hi
    exact Nat.gcd_pos_of_pos_right _ (by dsimp [M]; omega)
  have hmodulusLe : M n / g n ≤ P n := Nat.le_of_dvd hPpos hmodulusDividesProduct'
  have hflatMin : A 0 ≤ A (n+1) := by
    have h := hmin (x0+n+1) hreset.2.1
    have he : N + (x0+n+1) = N + (x0+(n+1)) := by omega
    rw [he] at h
    exact h
  have hresetProduct : A (n+1) * P n = (M n / g n) * S1 n := by
    rw [hresetNext]
    exact hresetIdentity'
  have hresetBound : A (n+1) ≤ S1 n := by
    have hmul : A (n+1) * P n ≤ S1 n * P n := by
      calc A (n+1) * P n = (M n / g n) * S1 n := hresetProduct
        _ ≤ P n * S1 n := Nat.mul_le_mul_right (S1 n) hmodulusLe
        _ = S1 n * P n := by ring
    exact Nat.le_of_mul_le_mul_right hmul hPpos
  have hS1flat : S1 n = A 0 := by rw [hS1tail]; omega
  have hAnext : A (n+1) = A 0 := by omega
  have hPmod : P n = M n / g n := by
    have hmul : A 0 * P n = A 0 * (M n / g n) := by
      calc A 0 * P n = A (n+1) * P n := by rw [hAnext]
        _ = (M n / g n) * S1 n := hresetProduct
        _ = (M n / g n) * A 0 := by rw [hS1flat]
        _ = A 0 * (M n / g n) := by ring
    exact Nat.eq_of_mul_eq_mul_left (positive hu R (N+(x0+0))) hmul
  have hMdiv : M n = g n * P n := by
    have hgdM : g n ∣ M n := Nat.gcd_dvd_right _ _
    calc M n = (M n / g n) * g n := (Nat.div_mul_cancel hgdM).symm
      _ = P n * g n := by rw [← hPmod]
      _ = g n * P n := by ring
  have hlastDiv : 2 ≤ g (n-1) := by
    obtain ⟨gg, hgg2, hgg⟩ := htrail 1 (by norm_num) (by omega)
    have h0 := hgg 0
    simp only [zero_mul, add_zero] at h0
    have hlast : g (n-1) = gg := by simpa [g, A, M] using h0
    omega
  have hlastProduct : g (n-1) ∣ P n := by
    have hmem : n-1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    simpa [P] using Finset.dvd_prod_of_mem (fun i => g i) hmem
  have hlastNextMod : g (n-1) ∣ M n := by
    rw [hMdiv]
    simpa [Nat.mul_comm] using dvd_mul_of_dvd_left hlastProduct (g n)
  have hlastMod : g (n-1) ∣ M (n-1) := Nat.gcd_dvd_right _ _
  have hMconsecutive : M n = M (n-1) + 1 := by
    have h := hMstep (n-1)
    have he : n-1+1=n := by omega
    rwa [he] at h
  have hlastOne : g (n-1) ∣ 1 := by
    have h : g (n-1) ∣ M n - M (n-1) := Nat.dvd_sub hlastNextMod hlastMod
    rw [hMconsecutive] at h
    have he : M (n-1) + 1 - M (n-1) = 1 := by omega
    simpa [he] using h
  have hlastLe : g (n-1) ≤ 1 := Nat.le_of_dvd (by norm_num) hlastOne
  omega

/-- **The first reset after a least flat lane is an H3-bad reset.**

Starting with any reset, choose a least-valued flat adding lane and then the first reset
after it.  The preceding `R` lanes cannot all divide by
`min_flat_reset_no_full_division_trail`; the minimal excursion is excluded independently by
`min_excursion_false`.  This packages the local step that turns the open H3 witness into the
particular reset immediately following a minimal flat lane. -/
theorem least_flat_next_reset_is_bad (hR : 4 ≤ R) (hu : 0 < u) (hT : 0 < T)
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    (hres : ∃ x, 0 < (d x).val ∧ (d (x+1)).val = 0 ∧
      T * sequence R u (N+x) = (d x).val * (N+x+2))
    (hdiv : ∀ x, 0 < (d x).val → (d (x+1)).val = 0 →
      T * sequence R u (N+x) = (d x).val * (N+x+2) →
      2 ≤ (sequence R u (N+x)).gcd (N+x+2)) :
    ∃ y, 0 < (d y).val ∧ (d (y+1)).val = 0 ∧
      T * sequence R u (N+y) = (d y).val * (N+y+2) ∧ R ≤ y ∧
      ¬ (∀ i, 1 ≤ i → i ≤ R → ∃ g, 2 ≤ g ∧
        ∀ k, (sequence R u (N+(y-i)+k*T)).gcd (N+(y-i)+k*T+2) = g) ∧
      ¬ (R + 1 ≤ y ∧ (d (y-R-1)).val = 0 ∧
        (∀ k, (sequence R u (N+(y-R-1)+k*T)).gcd (N+(y-R-1)+k*T+2) = 1) ∧
        (∀ k, (sequence R u (N+(y-R)+k*T)).gcd (N+(y-R)+k*T+2) = 1) ∧
        (∀ j, 2 ≤ j → j ≤ R → ∃ g, 2 ≤ g ∧
          ∀ k, (sequence R u (N+(y-R-1+j)+k*T)).gcd
            (N+(y-R-1+j)+k*T+2) = g)) := by
  classical
  obtain ⟨xr, hr1, hr2, hr3⟩ := hres
  obtain ⟨x0, hx0, hx0add, hx0min⟩ := flat_add_min (R:=R) (u:=u) (T:=T) (N:=N) (d:=d)
    hu hper haff ⟨xr+1, hr2⟩
  have hex2 : ∃ m, 1 ≤ m ∧ 0 < (d (x0+m)).val ∧ (d (x0+m+1)).val = 0 ∧
      T * sequence R u (N+(x0+m)) = (d (x0+m)).val * (N+(x0+m)+2) := by
    obtain ⟨k, hk⟩ : ∃ k, x0 + 1 ≤ xr + k*T := by
      refine ⟨x0+1, ?_⟩
      have hk' : x0 + 1 ≤ (x0+1) * T := Nat.le_mul_of_pos_right (x0+1) hT
      omega
    obtain ⟨hs1, hs2, hs3⟩ := reset_add_mul_T (R:=R) (u:=u) (T:=T) (N:=N)
      (d:=d) (x:=xr) hper haff hr1 hr2 hr3 k
    have e1 : x0 + (xr + k*T - x0) = xr + k*T := by omega
    have e2 : N + (x0 + (xr + k*T - x0)) = N + (xr + k*T) := by omega
    refine ⟨xr + k*T - x0, by omega, ?_, ?_, ?_⟩
    · rw [e1]; exact hs1
    · have e3 : x0 + (xr + k*T - x0) + 1 = xr + k*T + 1 := by omega
      rw [e3]; exact hs2
    · rw [e2, e1]; exact hs3
  obtain ⟨n, hn1, hn2, hn3, hn4, hnmin⟩ :
      ∃ n, 1 ≤ n ∧ 0 < (d (x0+n)).val ∧ (d (x0+n+1)).val = 0 ∧
        T * sequence R u (N+(x0+n)) = (d (x0+n)).val * (N+(x0+n)+2) ∧
        (∀ m, m < n → ¬ (1 ≤ m ∧ 0 < (d (x0+m)).val ∧ (d (x0+m+1)).val = 0 ∧
          T * sequence R u (N+(x0+m)) = (d (x0+m)).val * (N+(x0+m)+2))) := by
    refine ⟨Nat.find hex2, ?_⟩
    rcases Nat.find_spec hex2 with ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, h4, fun m hm h => Nat.find_min hex2 hm h⟩
  let A : ℕ → ℕ := fun j => sequence R u (N + (x0 + j))
  let M : ℕ → ℕ := fun j => N + (x0 + j) + 2
  let g : ℕ → ℕ := fun j => (A j).gcd (M j)
  have hg0 : g 0 = 1 := by
    have h := hx0add 0
    simpa [g, A, M] using h
  have hconst : ∀ j, j < n → ∀ k,
      (sequence R u (N+(x0+j)+k*T)).gcd (N+(x0+j)+k*T+2) = g j := by
    intro j hj k
    by_cases hj0 : j = 0
    · subst hj0
      rw [hg0]
      exact hx0add k
    · rcases lane_trichotomy hper haff hu (x0+j) with ⟨gg, hgg⟩ | ⟨hp, hz, hr⟩
      · have hk0 := hgg 0
        simp only [zero_mul, add_zero] at hk0
        have hgg' : gg = g j := hk0.symm
        rw [← hgg']
        exact hgg k
      · exact False.elim (hnmin j hj ⟨by omega, hp, hz, hr⟩)
  have hlanes : ∀ j, j < n →
      (∃ gg, 2 ≤ gg ∧ ∀ k,
        (sequence R u (N+(x0+j)+k*T)).gcd (N+(x0+j)+k*T+2) = gg) ∨
      (∀ k, (sequence R u (N+(x0+j)+k*T)).gcd (N+(x0+j)+k*T+2) = 1) := by
    intro j hj
    by_cases hg1 : g j = 1
    · right
      intro k
      rw [hconst j hj k, hg1]
    · left
      have hgpos : 0 < g j := Nat.gcd_pos_of_pos_right _ (by dsimp [g, A, M]; omega)
      exact ⟨g j, by omega, hconst j hj⟩
  have hresetDiv := hdiv (x0+n) hn2 hn3 hn4
  have hlen : R < n := excursion_length_ge (R:=R) (u:=u) (T:=T) (N:=N) (d:=d)
    hu hT hper haff hx0 hlanes hn4
  have hnotTrail :
      ¬ (∀ i, 1 ≤ i → i ≤ R → ∃ gg, 2 ≤ gg ∧
        ∀ k, (sequence R u (N+(x0+n-i)+k*T)).gcd (N+(x0+n-i)+k*T+2) = gg) := by
    intro htrail
    have htrail' : ∀ i, 1 ≤ i → i ≤ R → ∃ gg, 2 ≤ gg ∧
        ∀ k, (sequence R u (N+(x0+(n-i))+k*T)).gcd (N+(x0+(n-i))+k*T+2) = gg := by
      intro i hi1 hiR
      obtain ⟨gg, hgg2, hgg⟩ := htrail i hi1 hiR
      have hilen : i ≤ n := by omega
      have he : x0+n-i = x0+(n-i) := by omega
      refine ⟨gg, hgg2, fun k => ?_⟩
      rw [← he]
      exact hgg k
    exact min_flat_reset_no_full_division_trail (R:=R) (u:=u) (T:=T) (N:=N) (d:=d)
      hR hu hT hper haff hx0 hx0min hlanes ⟨hn2, hn3, hn4⟩ hresetDiv htrail'
  have hnotMinimal :
      ¬ (R + 1 ≤ x0+n ∧ (d (x0+n-R-1)).val = 0 ∧
        (∀ k, (sequence R u (N+(x0+n-R-1)+k*T)).gcd (N+(x0+n-R-1)+k*T+2) = 1) ∧
        (∀ k, (sequence R u (N+(x0+n-R)+k*T)).gcd (N+(x0+n-R)+k*T+2) = 1) ∧
        (∀ j, 2 ≤ j → j ≤ R → ∃ gg, 2 ≤ gg ∧
          ∀ k, (sequence R u (N+(x0+n-R-1+j)+k*T)).gcd
            (N+(x0+n-R-1+j)+k*T+2) = gg)) := by
    intro hshape
    obtain ⟨hyR, hflat', hadd0', hadd1', hdivs'⟩ := hshape
    let z := x0+n-R-1
    have hreset' : 0 < (d (z+R+1)).val ∧ (d (z+R+2)).val = 0 ∧
        T * sequence R u (N+(z+R+1)) = (d (z+R+1)).val * (N+(z+R+1)+2) := by
      have e1 : z+R+1 = x0+n := by dsimp [z]; omega
      have e2 : z+R+2 = x0+n+1 := by dsimp [z]; omega
      refine ⟨?_, ?_, ?_⟩
      · rw [e1]; exact hn2
      · rw [e2]; exact hn3
      · rw [e1]; exact hn4
    have hadd1'' : ∀ k,
        (sequence R u (N+(z+1)+k*T)).gcd (N+(z+1)+k*T+2) = 1 := by
      intro k
      have e : z+1 = x0+n-R := by dsimp [z]; omega
      rw [e]
      exact hadd1' k
    exact min_excursion_false (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hR hu hT hper haff
      (x0:=z) hflat' hadd0' hadd1'' hdivs' hreset'
  refine ⟨x0+n, hn2, hn3, hn4, ?_, hnotTrail, hnotMinimal⟩
  omega

private theorem mul_pred_add {a x : ℕ} (ha : 1 ≤ a) : a * x = (a - 1) * x + x := by
  calc a * x = ((a - 1) + 1) * x := by congr 1; omega
    _ = (a - 1) * x + x := by ring

/-- **A flat lane of value one cannot be followed by `R - 1` division lanes before the reset.**

Let the flat adding lane `x0` have value `1`, let the next reset be at `x0+n`, and suppose the
`R-1` lanes before the reset divide while the lane `x0+n-R` adds (that is, the trailing run of
division lanes has length exactly `R-1`).  Then the excursion identity
`1 + R*S1 + S2 = n*S1` collapses to `1 = sum_{j < n-R, j adding} (n-R-j) * P_j`; the term `j = 0`
is `n-R`, so `n = R+1` and the only adding lanes are `0` and `1`.  That is the minimal
excursion, which `min_excursion_false` excludes.  Hence for a flat value `1` the trailing run
has at most `R-2` division lanes. -/
theorem one_value_no_full_trail (hR : 4 ≤ R) (hu : 0 < u) (hT : 0 < T)
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    {x0 n : ℕ} (hflat : (d x0).val = 0)
    (hadd0 : ∀ k, (sequence R u (N+x0+k*T)).gcd (N+x0+k*T+2) = 1)
    (hval : sequence R u (N+x0) = 1)
    (hlanes : ∀ j, j < n → (∃ g, 2 ≤ g ∧
        ∀ i, (sequence R u (N+(x0+j)+i*T)).gcd (N+(x0+j)+i*T+2) = g) ∨
      (∀ i, (sequence R u (N+(x0+j)+i*T)).gcd (N+(x0+j)+i*T+2) = 1))
    (hres : 0 < (d (x0+n)).val ∧ (d (x0+n+1)).val = 0 ∧
      T * sequence R u (N+(x0+n)) = (d (x0+n)).val * (N+(x0+n)+2))
    (hdiv : ∀ i, 1 ≤ i → i ≤ R - 1 → ∃ g, 2 ≤ g ∧
        ∀ k, (sequence R u (N+(x0+(n-i))+k*T)).gcd (N+(x0+(n-i))+k*T+2) = g)
    (haddR : ∀ k, (sequence R u (N+(x0+(n-R))+k*T)).gcd (N+(x0+(n-R))+k*T+2) = 1) :
    False := by
  let A : ℕ → ℕ := fun j => sequence R u (N + (x0 + j))
  let M : ℕ → ℕ := fun j => N + (x0 + j) + 2
  let g : ℕ → ℕ := fun j => (A j).gcd (M j)
  let P : ℕ → ℕ := fun j => (Finset.range j).prod (fun i => g i)
  let S1 : ℕ → ℕ := fun j => (Finset.range j).sum (fun i => if g i = 1 then P i else 0)
  let S2 : ℕ → ℕ := fun j => (Finset.range j).sum (fun i => if g i = 1 then i * P i else 0)
  have hS1 : ∀ j, S1 (j+1) = S1 j + (if g j = 1 then P j else 0) :=
    fun j => by simp [S1, Finset.sum_range_succ]
  have hS2 : ∀ j, S2 (j+1) = S2 j + (if g j = 1 then j * P j else 0) :=
    fun j => by simp [S2, Finset.sum_range_succ]
  -- the excursion identity
  obtain ⟨_, _, hid, hnR⟩ := excursion_scaled (R:=R) (u:=u) (T:=T) (N:=N) (d:=d)
    hu hT hper haff hflat hlanes hres.2.2
  dsimp only at hid hnR
  -- the divisors of the lanes involved
  have hg0 : g 0 = 1 := by
    have h := hadd0 0
    simpa [g, A, M] using h
  have hgR : g (n-R) = 1 := by
    have h := haddR 0
    simpa [g, A, M] using h
  have hgdiv : ∀ i, 1 ≤ i → i ≤ R - 1 → g (n-i) ≠ 1 := by
    intro i hi1 hi2
    obtain ⟨gg, hgg2, hgg⟩ := hdiv i hi1 hi2
    have h := hgg 0
    simp only [zero_mul, add_zero] at h
    have hgj : g (n-i) = gg := by simpa [g, A, M] using h
    omega
  -- the trailing block of division lanes
  have hblock : ∀ i, n - R + 1 ≤ i → i < n → g i ≠ 1 := by
    intro i hi1 hi2
    have h := hgdiv (n - i) (by omega) (by omega)
    have e : n - (n - i) = i := by omega
    rwa [e] at h
  have eS1 : S1 n = S1 (n-R+1) :=
    sum_block (f := P) (gg := g) (a := n-R+1) (b := n) (by omega) hblock
  have eS2 : S2 n = S2 (n-R+1) :=
    sum_block (f := fun i => i * P i) (gg := g) (a := n-R+1) (b := n) (by omega) hblock
  have eS1R : S1 (n-R+1) = S1 (n-R) + P (n-R) := by
    have h := hS1 (n-R)
    rwa [if_pos hgR] at h
  have eS2R : S2 (n-R+1) = S2 (n-R) + (n-R) * P (n-R) := by
    have h := hS2 (n-R)
    rwa [if_pos hgR] at h
  -- `1 + S2 (n-R) = (n-R) * S1 (n-R)`
  have hA0 : A 0 = 1 := by
    have h : A 0 = sequence R u (N + x0) := by simp [A]
    rw [h]; exact hval
  have hid2 : A 0 + R * S1 n + S2 n = n * S1 n := hid
  have hid' : 1 + S2 (n-R) = (n-R) * S1 (n-R) := by
    have h1 := hid2
    rw [hA0, eS1, eS2, eS1R, eS2R] at h1
    have hn : (n - R) + R = n := by omega
    have h2 : 1 + R * S1 (n-R) + S2 (n-R) + ((n - R) + R) * P (n-R) =
        n * S1 (n-R) + n * P (n-R) := by linear_combination h1
    rw [hn] at h2
    have h3 : 1 + R * S1 (n-R) + S2 (n-R) = n * S1 (n-R) := Nat.add_right_cancel h2
    have h4 : n * S1 (n-R) = (n - R) * S1 (n-R) + R * S1 (n-R) := by
      calc n * S1 (n-R) = ((n - R) + R) * S1 (n-R) := by congr 1; omega
        _ = (n - R) * S1 (n-R) + R * S1 (n-R) := by ring
    rw [h4] at h3
    have h5 : 1 + S2 (n-R) + R * S1 (n-R) =
        (n - R) * S1 (n-R) + R * S1 (n-R) := by linear_combination h3
    exact Nat.add_right_cancel h5
  -- the bound `S2 j ≤ (j-1) * S1 j`
  have hS2le : ∀ j, S2 j ≤ (j - 1) * S1 j := by
    intro j
    induction j with
    | zero => simp [S1, S2]
    | succ j ih =>
      have h1 : S2 j ≤ j * S1 j := by
        calc S2 j ≤ (j - 1) * S1 j := ih
          _ ≤ j * S1 j := Nat.mul_le_mul_right (S1 j) (by omega)
      by_cases hg1 : g j = 1
      · rw [hS1, hS2, if_pos hg1, if_pos hg1, Nat.add_sub_cancel]
        calc S2 j + j * P j ≤ j * S1 j + j * P j := Nat.add_le_add_right h1 _
          _ = j * (S1 j + P j) := by ring
      · rw [hS1, hS2, if_neg hg1, if_neg hg1, Nat.add_sub_cancel]
        simp only [Nat.add_zero]
        exact h1
  have hS1le : S1 (n-R) ≤ 1 := by
    have h := hS2le (n-R)
    have h3 : (n-R) * S1 (n-R) = (n-R-1) * S1 (n-R) + S1 (n-R) :=
      mul_pred_add (by omega)
    have h4 : 1 + (n-R-1) * S1 (n-R) ≥ (n-R) * S1 (n-R) := by
      have h5 : 1 + S2 (n-R) = (n-R) * S1 (n-R) := hid'
      omega
    rw [h3] at h4
    omega
  have hS1ge : 1 ≤ S1 (n-R) := by
    have hmem : 0 ∈ Finset.range (n-R) := Finset.mem_range.mpr (by omega)
    have hterm : (if g 0 = 1 then P 0 else 0) = 1 := by rw [if_pos hg0]; simp [P]
    calc 1 = (if g 0 = 1 then P 0 else 0) := hterm.symm
      _ ≤ S1 (n-R) := Finset.single_le_sum
          (f := fun i => if g i = 1 then P i else 0) (fun _ _ => Nat.zero_le _) hmem
  have hS1eq : S1 (n-R) = 1 := le_antisymm hS1le hS1ge
  -- every lane between `0` and `n-R` divides
  have hrest : (Finset.range (n-R-1)).sum (fun i => if g (i+1) = 1 then P (i+1) else 0) = 0 := by
    have e : S1 (n-R) = (Finset.range (n-R-1)).sum (fun i => if g (i+1) = 1 then P (i+1) else 0)
        + (if g 0 = 1 then P 0 else 0) := by
      dsimp [S1]
      have h : n - R = (n - R - 1) + 1 := by omega
      conv_lhs => rw [h]
      exact Finset.sum_range_succ' (fun i => if g i = 1 then P i else 0) (n-R-1)
    have hterm : (if g 0 = 1 then P 0 else 0) = 1 := by rw [if_pos hg0]; simp [P]
    rw [hterm, hS1eq] at e
    omega
  have hPpos : ∀ j, 0 < P j := by
    intro j
    apply Finset.prod_pos
    intro i _
    exact Nat.gcd_pos_of_pos_right _ (by dsimp [M]; omega)
  have hgmid : ∀ j, 1 ≤ j → j < n - R → g j ≠ 1 := by
    intro j hj1 hj2
    have hmem : j - 1 ∈ Finset.range (n-R-1) := Finset.mem_range.mpr (by omega)
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le _)).mp hrest
      (j-1) hmem
    have e : j - 1 + 1 = j := by omega
    rw [e] at hterm
    by_contra h1
    rw [if_pos h1] at hterm
    have := hPpos j
    omega
  -- `S2 (n-R) = 0`, hence `n = R + 1`
  have hS2zero : S2 (n-R) = 0 := by
    dsimp [S2]
    have h : n - R = (n - R - 1) + 1 := by omega
    conv_lhs => rw [h]
    rw [Finset.sum_range_succ']
    have h1 : (Finset.range (n-R-1)).sum
        (fun i => if g (i+1) = 1 then (i+1) * P (i+1) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hi' : i < n - R - 1 := Finset.mem_range.mp hi
      have hgi : g (i+1) ≠ 1 := hgmid (i+1) (by omega) (by omega)
      rw [if_neg hgi]
    rw [h1]
    simp [hg0]
  have hnR1 : n = R + 1 := by
    have h := hid'
    rw [hS2zero, hS1eq] at h
    omega
  -- the excursion is minimal
  have hadd1 : ∀ k, (sequence R u (N+(x0+1)+k*T)).gcd (N+(x0+1)+k*T+2) = 1 := by
    rcases hlanes 1 (by omega) with ⟨gg, hgg2, hgg⟩ | hadd
    · exfalso
      have h := hgg 0
      simp only [zero_mul, add_zero] at h
      have hgj : g 1 = gg := by simpa [g, A, M] using h
      have h1 : g 1 = 1 := by
        have : g (n-R) = 1 := hgR
        rwa [show n - R = 1 by omega] at this
      omega
    · exact hadd
  have hdivs : ∀ j, 2 ≤ j → j ≤ R → ∃ gg, 2 ≤ gg ∧
      ∀ k, (sequence R u (N+(x0+j)+k*T)).gcd (N+(x0+j)+k*T+2) = gg := by
    intro j hj1 hj2
    rcases hlanes j (by omega) with ⟨gg, hgg2, hgg⟩ | hadd
    · exact ⟨gg, hgg2, hgg⟩
    · exfalso
      have h := hadd 0
      simp only [zero_mul, add_zero] at h
      have hgj : g j = 1 := by simpa [g, A, M] using h
      have hne : g j ≠ 1 := by
        have h := hgdiv (n - j) (by omega) (by omega)
        have e : n - (n - j) = j := by omega
        rwa [e] at h
      exact hne hgj
  have hres' : 0 < (d (x0+R+1)).val ∧ (d (x0+R+2)).val = 0 ∧
      T * sequence R u (N+(x0+R+1)) = (d (x0+R+1)).val * (N+(x0+R+1)+2) := by
    have e1 : x0 + R + 1 = x0 + n := by omega
    have e2 : x0 + R + 2 = x0 + n + 1 := by omega
    rcases hres with ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [e1]; exact h1
    · rw [e2]; exact h2
    · rw [e1]; exact h3
  exact min_excursion_false (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hR hu hT hper haff
    hflat hadd0 hadd1 hdivs hres'



/-- **The first lane after a flat lane of value one dies when `T ≡ 2 (mod 4)` and `4 ∣ R`.**

Let the flat adding lane `x0` have value `1` and an odd modulus `M₀ = N + x0 + 2`.  The next
lane has value `M₀ + R + 1`, modulus `M₀ + 1` and slope `T`, so its constant gcd is
`g = gcd (R, M₀ + 1, T)`.  With `M₀ + 1` even, `R` even and `T` even, `g` is even; since
`g ∣ T` and `4 ∤ T`, `g` is not divisible by `4`, so `T/g` is odd while `4 ∣ R` makes `R/g`
even.  `head_lane_smooth` says that every prime of `R/g` divides `T/g`: with `q = 2` this is
a contradiction. -/
theorem head_one_dies_of_two_mod_four (hT : 0 < T) (hu : 0 < u)
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    {x0 : ℕ} (hflat : (d x0).val = 0)
    (hadd0 : ∀ k, (sequence R u (N+x0+k*T)).gcd (N+x0+k*T+2) = 1)
    (hval : sequence R u (N+x0) = 1)
    (hR : 4 ≤ R) (h4R : 4 ∣ R) (hTeven : Even T) (hT2 : ¬ 4 ∣ T)
    (hodd : Odd (N + x0 + 2))
    {g : ℕ} (hconst : ∀ k, (sequence R u (N+(x0+1)+k*T)).gcd (N+(x0+1)+k*T+2) = g) :
    False := by
  -- the lane `x0+1`: value and slope
  obtain ⟨hB, hA⟩ := lane_add (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff (x := x0) hadd0
  rw [hflat, zero_add] at hB
  have hA' : sequence R u (N+(x0+1)) = (N+(x0+1)+2) + R := by
    have e : N + (x0+1) = N + x0 + 1 := by ring
    rw [e, hA, hval]; ring
  -- the constant gcd is the fixed divisor
  have hfix : g = ((sequence R u (N+(x0+1))).gcd (N+(x0+1)+2)).gcd
      (((d (x0+1)).val).gcd T) := by
    apply fixed_divisor_eq
    intro k
    have h1 : sequence R u (N+(x0+1)+k*T) = sequence R u (N+(x0+1)) + k*(d (x0+1)).val :=
      affine (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff (x0+1) k
    have h2 : N+(x0+1)+k*T+2 = N+(x0+1)+2 + k*T := by ring
    rw [← h1, ← h2]
    exact hconst k
  rw [hB, Nat.gcd_self] at hfix
  have hgdT : g ∣ T := by
    rw [hfix]; exact Nat.gcd_dvd_right _ _
  have hgdM : g ∣ N + (x0+1) + 2 := by
    rw [hfix]; exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have hgdA : g ∣ sequence R u (N+(x0+1)) := by
    rw [hfix]; exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have hgdR : g ∣ R := by
    have h3 : g ∣ sequence R u (N+(x0+1)) - (N+(x0+1)+2) := Nat.dvd_sub hgdA hgdM
    have h4 : sequence R u (N+(x0+1)) - (N+(x0+1)+2) = R := by
      rw [hA']; omega
    rwa [h4] at h3
  -- `g` is even
  have h2M : 2 ∣ N + (x0+1) + 2 := by
    have : N + (x0+1) + 2 = (N + x0 + 2) + 1 := by ring
    rw [this]; exact hodd.add_one.two_dvd
  have h2R : 2 ∣ R := dvd_trans (by norm_num) h4R
  have h2T : 2 ∣ T := hTeven.two_dvd
  have h2A : 2 ∣ sequence R u (N+(x0+1)) := by
    rw [hA']
    have : (N+(x0+1)+2) + R = ((N+x0+2) + 1) + R := by ring
    rw [this]; exact dvd_add hodd.add_one.two_dvd h2R
  have h2g : 2 ∣ g := by
    rw [hfix]; exact Nat.dvd_gcd (Nat.dvd_gcd h2A h2M) h2T
  -- `g` is not divisible by 4
  have h4g : ¬ 4 ∣ g := fun h => hT2 (h.trans hgdT)
  -- `R/g` is even
  have h2Rg : 2 ∣ R / g := by
    by_contra hne
    obtain ⟨b, hb⟩ := h2g
    have he : g * (R / g) = R := Nat.mul_div_cancel' hgdR
    have h4ge : 4 ∣ g * (R / g) := by rw [he]; exact h4R
    have h4ge' : 4 ∣ 2 * (b * (R / g)) := by
      have e1 : 2 * (b * (R / g)) = (2 * b) * (R / g) := by ring
      have e2 : (2 * b) * (R / g) = g * (R / g) := by rw [← hb]
      rw [e1, e2]; exact h4ge
    obtain ⟨c, hc⟩ := h4ge'
    have h2be : 2 ∣ b * (R / g) := by
      refine ⟨c, ?_⟩
      omega
    rcases Nat.prime_two.dvd_mul.mp h2be with h2b | h2e
    · apply h4g
      obtain ⟨b', hb'⟩ := h2b
      refine ⟨b', ?_⟩
      calc g = 2 * b := hb
        _ = 2 * (2 * b') := by rw [hb']
        _ = 4 * b' := by ring
    · exact hne h2e
  -- `T/g` is odd
  have hTgo : ¬ 2 ∣ T / g := by
    intro h2
    apply hT2
    obtain ⟨b, hb⟩ := h2g
    obtain ⟨c, hc⟩ := h2
    have he : g * (T / g) = T := Nat.mul_div_cancel' hgdT
    refine ⟨b * c, ?_⟩
    calc T = g * (T / g) := he.symm
      _ = (2 * b) * (2 * c) := by rw [← hb, ← hc]
      _ = 4 * (b * c) := by ring
  -- `head_lane_smooth` with `q = 2`
  have hg2 : 2 ≤ g := by
    obtain ⟨b, hb⟩ := h2g
    omega
  have hq : 2 ∣ (sequence R u (N+x0) + R - 1) / g := by
    have : (sequence R u (N+x0) + R - 1) / g = R / g := by
      rw [hval]; congr 1; omega
    rw [this]; exact h2Rg
  have hR1 : 1 ≤ R := by omega
  exact hTgo (head_lane_smooth (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hT hu hR1 hper haff
    hflat hadd0 hg2 hconst 2 Nat.prime_two hq)



/-- **Steady state of the `c = 1` chain: after a reset with value one the next flat lane has an
odd modulus.**

Let the flat adding lane `x0` have value `1` and an odd modulus `M₀ = N + x0 + 2`, let `R` be
even and let the next reset be at `x0+n` with reset value `1`.  The first lane of the excursion
has value `M₀ + R + 1` and modulus `M₀ + 1`, both even, so its divisor `g₁` is even.  Hence
every `P_i` with `i ≥ 2` is even, so `S₁ = 1 + (even)` is odd.  The reset identity
`p * P_n = m' * S₁` with `p = 1` gives `P_n = m' * S₁`; since `g₁ ∣ P_n` and `S₁` is odd, `m'`
is even, and `m' ∣ N + x0 + n + 2` makes the modulus of the next flat lane odd. -/
theorem next_flat_odd_of_value_one (hT : 0 < T) (hu : 0 < u)
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    {x0 n : ℕ} (hflat : (d x0).val = 0)
    (hadd0 : ∀ k, (sequence R u (N+x0+k*T)).gcd (N+x0+k*T+2) = 1)
    (hval : sequence R u (N+x0) = 1)
    (hlanes : ∀ j, j < n → (∃ g, 2 ≤ g ∧
        ∀ i, (sequence R u (N+(x0+j)+i*T)).gcd (N+(x0+j)+i*T+2) = g) ∨
      (∀ i, (sequence R u (N+(x0+j)+i*T)).gcd (N+(x0+j)+i*T+2) = 1))
    (hres : 0 < (d (x0+n)).val ∧ (d (x0+n+1)).val = 0 ∧
      T * sequence R u (N+(x0+n)) = (d (x0+n)).val * (N+(x0+n)+2))
    (hR : 4 ≤ R) (hReven : Even R) (hodd : Odd (N + x0 + 2))
    (hone : sequence R u (N+(x0+n+1)) = 1) :
    Odd (N + (x0+n+1) + 2) := by
  let g : ℕ → ℕ := fun i => (sequence R u (N+(x0+i))).gcd (N+(x0+i)+2)
  let P : ℕ → ℕ := fun i => (Finset.range i).prod (fun j => g j)
  let S1 : ℕ → ℕ := fun i => (Finset.range i).sum (fun j => if g j = 1 then P j else 0)
  have hnR : R < n := excursion_length_ge (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hu hT hper
    haff hflat hlanes hres.2.2
  have hn1 : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    have hpos : 0 < (d (x0+0)).val := hn0 ▸ hres.1
    simp only [Nat.add_zero] at hpos
    have : (d x0).val = 0 := hflat
    omega
  -- the first lane of the excursion has an even divisor
  obtain ⟨_, hA1⟩ := lane_add (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff (x := x0) hadd0
  have hA1' : sequence R u (N+(x0+1)) = (N + x0 + 2) + R + 1 := by
    have e : N + (x0+1) = N + x0 + 1 := by ring
    rw [e, hA1, hval]; ring
  have h2g1 : 2 ∣ g 1 := by
    have h2A : 2 ∣ sequence R u (N+(x0+1)) := by
      rw [hA1']
      have e : (N + x0 + 2) + R + 1 = ((N + x0 + 2) + 1) + R := by ring
      rw [e]; exact dvd_add hodd.add_one.two_dvd hReven.two_dvd
    have h2M : 2 ∣ N + (x0+1) + 2 := by
      have e : N + (x0+1) + 2 = (N + x0 + 2) + 1 := by ring
      rw [e]; exact hodd.add_one.two_dvd
    exact Nat.dvd_gcd h2A h2M
  -- every `P i` with `i ≥ 2` is even
  have h2P : ∀ i, 2 ≤ i → 2 ∣ P i := by
    intro i hi
    have hmem : 1 ∈ Finset.range i := Finset.mem_range.mpr (by omega)
    exact h2g1.trans (Finset.dvd_prod_of_mem (fun j => g j) hmem)
  -- `g 0 = 1`
  have hg0 : g 0 = 1 := by
    have h := hadd0 0
    simpa [g] using h
  -- `S1 n` is odd
  have hS1odd : Odd (S1 n) := by
    have hsum : S1 n = (Finset.range (n-1)).sum (fun i => if g (i+1) = 1 then P (i+1) else 0) + 1 := by
      have e : S1 n = (Finset.range (n-1)).sum (fun i => if g (i+1) = 1 then P (i+1) else 0)
          + (if g 0 = 1 then P 0 else 0) := by
        dsimp [S1]
        have h : n = (n - 1) + 1 := by omega
        conv_lhs => rw [h]
        exact Finset.sum_range_succ' (fun i => if g i = 1 then P i else 0) (n-1)
      have hP0 : P 0 = 1 := by simp [P]
      rw [e, if_pos hg0, hP0]
    have h2sum : 2 ∣ (Finset.range (n-1)).sum (fun i => if g (i+1) = 1 then P (i+1) else 0) := by
      apply Finset.dvd_sum
      intro i hi
      have hi' : i < n - 1 := Finset.mem_range.mp hi
      by_cases hgi : g (i+1) = 1
      · rw [if_pos hgi]
        have hi1 : 1 ≤ i := by
          by_contra h0
          have hi0 : i = 0 := by omega
          rw [hi0] at hgi
          have hne1 : g 1 ≠ 1 := by
            obtain ⟨b, hb⟩ := h2g1
            omega
          exact hne1 hgi
        exact h2P (i+1) (by omega)
      · rw [if_neg hgi]; exact dvd_zero 2
    rw [hsum]
    obtain ⟨cc, hcc⟩ := h2sum
    exact ⟨cc, by rw [hcc]⟩
  -- the reset identity with `p = 1`
  have hident := reset_scaled_identity (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hu hT hper haff
    hflat hlanes hres.2.2 hres.1
  -- the reset step: the value after the reset is `p`
  have hdiv : 2 ≤ (sequence R u (N+(x0+n))).gcd (N+(x0+n)+2) :=
    reset_divides (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hT haff hres.2.1 hres.2.2
  have hstep : sequence R u (N+(x0+n+1)) =
      sequence R u (N+(x0+n)) / ((sequence R u (N+(x0+n))).gcd (N+(x0+n)+2)) := by
    have e : N + (x0+n+1) = N + (x0+n) + 1 := by ring
    rw [e, OMA.S_oeis_a262922.sequence, if_neg (by omega : (sequence R u (N+(x0+n))).gcd
      (N+(x0+n)+2) ≠ 1)]
  have hp1 : sequence R u (N+(x0+n)) / ((sequence R u (N+(x0+n))).gcd (N+(x0+n)+2)) = 1 := by
    rw [← hstep, hone]
  -- `g 1 ∣ P n`
  have hg1P : g 1 ∣ P n :=
    Finset.dvd_prod_of_mem (fun j => g j) (Finset.mem_range.mpr (by omega))
  have h2Pn : 2 ∣ P n := h2g1.trans hg1P
  -- `P n = m' * S1 n`
  have hPn : P n = ((N+(x0+n)+2) / ((sequence R u (N+(x0+n))).gcd (N+(x0+n)+2))) * S1 n := by
    rw [hp1, one_mul] at hident
    exact hident
  have h2m' : 2 ∣ (N+(x0+n)+2) / ((sequence R u (N+(x0+n))).gcd (N+(x0+n)+2)) := by
    have h2prod : 2 ∣ ((N+(x0+n)+2) / ((sequence R u (N+(x0+n))).gcd (N+(x0+n)+2))) * S1 n := by
      rw [← hPn]; exact h2Pn
    obtain ⟨c, hc⟩ := hS1odd
    rcases h2prod with ⟨b, hb⟩
    by_contra hne
    have hodd' : (N+(x0+n)+2) / ((sequence R u (N+(x0+n))).gcd (N+(x0+n)+2)) % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one _ with h' | h'
      · exact absurd (Nat.dvd_of_mod_eq_zero h') hne
      · exact h'
    have hc' : S1 n % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one (S1 n) with h' | h'
      · exfalso
        have : S1 n = 2 * (S1 n / 2) := by omega
        rw [this] at hc; omega
      · exact h'
    have hmod : ((N+(x0+n)+2) / ((sequence R u (N+(x0+n))).gcd (N+(x0+n)+2)) * S1 n) % 2 = 1 := by
      rw [Nat.mul_mod, hodd', hc', Nat.mul_one]
    have hmod0 : ((N+(x0+n)+2) / ((sequence R u (N+(x0+n))).gcd (N+(x0+n)+2)) * S1 n) % 2 = 0 := by
      rw [hb]; exact Nat.mod_eq_zero_of_dvd ⟨b, rfl⟩
    omega
  -- `m' ∣ N + x0 + n + 2`
  have hm'dvd : (N+(x0+n)+2) / ((sequence R u (N+(x0+n))).gcd (N+(x0+n)+2)) ∣ N+(x0+n)+2 :=
    Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)
  have h2Mn : 2 ∣ N+(x0+n)+2 := h2m'.trans hm'dvd
  have he : N + (x0+n+1) + 2 = (N+(x0+n)+2) + 1 := by ring
  rw [he]
  exact ⟨(N+(x0+n)+2) / 2, by omega⟩



/-- **Two lanes whose divisors share a prime are at a distance divisible by that prime.**

If a prime `p` divides the divisor of the lane `x` and also the divisor of the lane `x + D`
(at their first representatives), then `p` divides both moduli `N + x + 2` and
`N + x + D + 2`, hence `p ∣ D`.  In particular the lanes whose divisor is divisible by `p`
all lie in one residue class modulo `p`. -/
theorem lane_distance_prime {p x D : ℕ}
    (hx : p ∣ (sequence R u (N+x)).gcd (N+x+2))
    (hD : p ∣ (sequence R u (N+x+D)).gcd (N+x+D+2)) :
    p ∣ D := by
  have h1 : p ∣ N+x+2 := hx.trans (Nat.gcd_dvd_right _ _)
  have h2 : p ∣ N+x+D+2 := hD.trans (Nat.gcd_dvd_right _ _)
  have h3 : p ∣ (N+x+D+2) - (N+x+2) := Nat.dvd_sub h2 h1
  have h4 : (N+x+D+2) - (N+x+2) = D := by omega
  rwa [h4] at h3

/-- **The mod-7 obstruction for `R = 4`.**  Two lanes at distance `8` cannot both have the
constant divisor `7`.  In the `c = 1` chain for `R = 4` the excursion from an odd modulus is
the word `+ *2 + *2 + *2 *7`: its sixth lane carries the divisor `7`, and the next excursion
starts eight lanes later, so its sixth lane is at distance `8` from the first one.  Hence two
such excursions cannot follow each other. -/
theorem no_two_seven_lanes {x0 : ℕ}
    (hseven1 : ∀ k, (sequence R u (N+(x0+6)+k*T)).gcd (N+(x0+6)+k*T+2) = 7)
    (hseven2 : ∀ k, (sequence R u (N+(x0+6+8)+k*T)).gcd (N+(x0+6+8)+k*T+2) = 7) :
    False := by
  have h1 : 7 ∣ (sequence R u (N+(x0+6))).gcd (N+(x0+6)+2) := by
    have h := hseven1 0
    simp only [zero_mul, add_zero] at h
    rw [h]
  have h2 : 7 ∣ (sequence R u (N+(x0+6+8))).gcd (N+(x0+6+8)+2) := by
    have h := hseven2 0
    simp only [zero_mul, add_zero] at h
    rw [h]
  have hD : 7 ∣ 8 := lane_distance_prime (R:=R) (u:=u) (N:=N) (p := 7) (x := x0+6) (D := 8)
    h1 h2
  omega

/-- **The first lane after a flat lane of value one and `R = 4` has divisor `2` or `4`.**
With `M₀ = N + x0 + 2` odd, the lane `x0+1` has value `M₀ + 5`, modulus `M₀ + 1` and slope
`T`, so its constant gcd is `gcd (4, M₀ + 1, T)`, which is even and divides `4`. -/
theorem head_one_divisor_two_or_four (hT : 0 < T)
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    {x0 : ℕ} (hflat : (d x0).val = 0)
    (hadd0 : ∀ k, (sequence R u (N+x0+k*T)).gcd (N+x0+k*T+2) = 1)
    (hval : sequence R u (N+x0) = 1)
    (hR4 : R = 4) (hTeven : Even T) (hodd : Odd (N + x0 + 2))
    {g : ℕ} (hconst : ∀ k, (sequence R u (N+(x0+1)+k*T)).gcd (N+(x0+1)+k*T+2) = g) :
    (g = 2 ∨ g = 4) ∧ 2 ∣ g ∧ g ∣ 4 := by
  obtain ⟨hB, hA⟩ := lane_add (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff (x := x0) hadd0
  rw [hflat, zero_add] at hB
  have hA' : sequence R u (N+(x0+1)) = (N+(x0+1)+2) + 4 := by
    have e : N + (x0+1) = N + x0 + 1 := by ring
    rw [e, hA, hval, hR4]; ring
  have hfix : g = ((sequence R u (N+(x0+1))).gcd (N+(x0+1)+2)).gcd
      (((d (x0+1)).val).gcd T) := by
    apply fixed_divisor_eq
    intro k
    have h1 : sequence R u (N+(x0+1)+k*T) = sequence R u (N+(x0+1)) + k*(d (x0+1)).val :=
      affine (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff (x0+1) k
    have h2 : N+(x0+1)+k*T+2 = N+(x0+1)+2 + k*T := by ring
    rw [← h1, ← h2]
    exact hconst k
  rw [hB, Nat.gcd_self] at hfix
  have hgdA : g ∣ sequence R u (N+(x0+1)) := by
    rw [hfix]; exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have hgdM : g ∣ N+(x0+1)+2 := by
    rw [hfix]; exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have hgd4 : g ∣ 4 := by
    have h3 : g ∣ sequence R u (N+(x0+1)) - (N+(x0+1)+2) := Nat.dvd_sub hgdA hgdM
    have h4 : sequence R u (N+(x0+1)) - (N+(x0+1)+2) = 4 := by
      rw [hA']; omega
    rwa [h4] at h3
  have h2g : 2 ∣ g := by
    rw [hfix]
    refine Nat.dvd_gcd ?_ hTeven.two_dvd
    refine Nat.dvd_gcd ?_ ?_
    · rw [hA']
      have e : (N+(x0+1)+2) + 4 = ((N + x0 + 2) + 1) + 4 := by ring
      rw [e]; exact dvd_add hodd.add_one.two_dvd (by norm_num)
    · have e : N + (x0+1) + 2 = (N + x0 + 2) + 1 := by ring
      rw [e]; exact hodd.add_one.two_dvd
  have hgle : g ≤ 4 := Nat.le_of_dvd (by norm_num) hgd4
  have hgpos : 0 < g := by
    rw [hfix]
    exact Nat.gcd_pos_of_pos_right _ hT
  refine ⟨?_, h2g, hgd4⟩
  obtain ⟨b, hb⟩ := h2g
  have hb1 : b = 1 ∨ b = 2 := by omega
  rcases hb1 with rfl | rfl
  · left; omega
  · right; omega


/-- **A prime dividing the modulus and the period divides the slope at a non-reset lane.**
If the lane gcd is the constant `g` and a prime `p` divides both `T` and `M = N + x + 2`,
then `p` divides the slope `B`.  Equivalently `rad (gcd M T) ∣ B` at every constant-gcd lane.
This strengthens condition (i): when `p ∤ g`, `p` divides both reduced data `M/g`, `T/g`,
and `prime_dvd_reduced_slope_of_gcd_mt` makes it divide the reduced slope `B/g`. -/
theorem prime_dvd_slope_of_dvd_modulus
    (hu : 0 < u) (hT : 0 < T)
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    {x g p : ℕ}
    (hx : ∀ k, (sequence R u (N+x+k*T)).gcd (N+x+k*T+2) = g)
    (hp : p.Prime) (hpT : p ∣ T) (hpM : p ∣ N+x+2) :
    p ∣ (d x).val := by
  let A := sequence R u (N+x)
  let B := (d x).val
  let M := N+x+2
  have hAff : ∀ k, A + k*B = sequence R u (N+x+k*T) := by
    intro k
    dsimp [A, B]
    rw [affine (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff x k]
  have hconst : ∀ k, (A + k*B).gcd (M + k*T) = g := by
    intro k
    rw [hAff k]
    have hm : M + k*T = N+x+k*T+2 := by dsimp [M]; ring
    rw [hm]
    exact hx k
  have hfix : g = (A.gcd M).gcd (B.gcd T) :=
    fixed_divisor_eq (A:=A) (B:=B) (M:=M) (T:=T) (g:=g) hconst
  have hgB : g ∣ B := by
    rw [hfix]
    exact (Nat.gcd_dvd_right (A.gcd M) (B.gcd T)).trans (Nat.gcd_dvd_left B T)
  by_cases hpg : p ∣ g
  · exact hpg.trans hgB
  · have hMg : g ∣ M := by
      rw [hfix]
      exact (Nat.gcd_dvd_left (A.gcd M) (B.gcd T)).trans (Nat.gcd_dvd_right A M)
    have hTg : g ∣ T := by
      rw [hfix]
      exact (Nat.gcd_dvd_right (A.gcd M) (B.gcd T)).trans (Nat.gcd_dvd_right B T)
    have hpMg : p ∣ M/g := by
      have hmul : p ∣ g * (M/g) := by
        rw [Nat.mul_div_cancel' hMg]
        exact hpM
      exact (hp.dvd_mul.mp hmul).resolve_left hpg
    have hpTg : p ∣ T/g := by
      have hmul : p ∣ g * (T/g) := by
        rw [Nat.mul_div_cancel' hTg]
        exact hpT
      exact (hp.dvd_mul.mp hmul).resolve_left hpg
    have hred := prime_dvd_reduced_slope_of_gcd_mt (A:=A) (B:=B) (M:=M) (T:=T) (d:=g)
      hT hfix hconst hp hpMg hpTg
    have hB : p ∣ B/g := hred.1
    change p ∣ B
    rw [← Nat.mul_div_cancel' hgB]
    exact dvd_mul_of_dvd_right hB g


/-- **The determinant is exactly `T`-periodic.**  With `D_x = T*a(N+x) - b(x)*(N+x+2)`,
the affine relation and `b(x+T)=b(x)` give `D_{x+T}=D_x` for every lane (no reset or
constant-gcd hypothesis is needed).   This is the integer/periodic form of the determinant. -/
theorem det_period
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    (x : ℕ) :
    (T : ℤ) * (sequence R u (N+(x+T)) : ℤ)
        - ((d (x+T)).val : ℤ) * ((N+(x+T)+2 : ℕ) : ℤ)
      = (T : ℤ) * (sequence R u (N+x) : ℤ)
        - ((d x).val : ℤ) * ((N+x+2 : ℕ) : ℤ) := by
  rw [hper x]
  have h1 : N + (x + T) = N + x + T := by ring
  have h2 : N + x + T + 2 = (N + x + 2) + T := by ring
  rw [h1, h2, haff x]
  push_cast
  ring

/-- **The determinant just after a reset is `T` times the reduced reset value.** -/
theorem det_reset_next
    (hT : 0 < T)
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    {x : ℕ} (hzero : (d (x+1)).val = 0)
    (hres : T * sequence R u (N+x) = (d x).val * (N+x+2)) :
    (T : ℤ) * (sequence R u (N+(x+1)) : ℤ)
        - ((d (x+1)).val : ℤ) * ((N+(x+1)+2 : ℕ) : ℤ)
      = (T : ℤ) * ((sequence R u (N+x) / (sequence R u (N+x)).gcd (N+x+2) : ℕ) : ℤ) := by
  have hg : 2 ≤ (sequence R u (N+x)).gcd (N+x+2) :=
    reset_divides (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hT haff hzero hres
  have hstep : sequence R u (N+(x+1)) =
      sequence R u (N+x) / (sequence R u (N+x)).gcd (N+x+2) := by
    have e : N + (x+1) = N+x+1 := by ring
    rw [e, OMA.S_oeis_a262922.sequence, if_neg (by omega :
      (sequence R u (N+x)).gcd (N+x+2) ≠ 1)]
  rw [hstep, hzero]
  push_cast
  ring


/-- **Exact determinant of every lane in a trailing division block.**  If the lanes
`x, ..., x+k-1` all divide by constant gcds and lane `x+k` is a reset, then the determinant of
the lane `x+(k-i)` is exactly `i` times its slope:
`T*a = s*M + i*s` for `0 <= i <= k`. -/
theorem trail_det_eq_mul_slope
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    {x k : ℕ}
    (hdiv : ∀ j, j < k → ∃ g, 2 ≤ g ∧
      ∀ i, (sequence R u (N+(x+j)+i*T)).gcd (N+(x+j)+i*T+2) = g)
    (hres : T * sequence R u (N+(x+k)) = (d (x+k)).val * (N+(x+k)+2)) :
    ∀ i, i ≤ k →
      T * sequence R u (N+(x+(k-i))) =
        (d (x+(k-i))).val * (N+(x+(k-i))+2) +
          i * (d (x+(k-i))).val := by
  intro i
  induction i with
  | zero =>
    intro hi
    have h0 : x + (k - 0) = x + k := by omega
    rw [h0]
    simpa using hres
  | succ i ih =>
    intro hi
    have hik : i ≤ k := by omega
    have ih' := ih hik
    let j := k - (i+1)
    have hj : j < k := by omega
    obtain ⟨g, hg, hgx⟩ := hdiv j hj
    have hidx : x + (k - (i+1)) = x + j := rfl
    have hnext : x + (k - i) = (x + j) + 1 := by dsimp [j]; omega
    have hD : T * sequence R u (N+((x+j)+1)) =
        (d ((x+j)+1)).val * (N+((x+j)+1)+2) +
          i * (d ((x+j)+1)).val := by
      simpa [hnext] using ih'
    have hdet := div_lane_det_step (R:=R) (u:=u) (T:=T) (N:=N) (d:=d)
      hper haff (x := x+j) (g := g) (D := i * (d ((x+j)+1)).val) hg hgx hD
    have hstep := lane_div_step (R:=R) (u:=u) (T:=T) (N:=N) (d:=d)
      hper haff (x := x+j) hg hgx
    have hBnext : (d ((x+j)+1)).val = (d (x+j)).val / g := hstep.2
    have hBmul : g * (d ((x+j)+1)).val = (d (x+j)).val := by
      rw [hBnext]
      calc g * ((d (x+j)).val / g) = ((d (x+j)).val / g) * g := by ring
        _ = (d (x+j)).val := Nat.div_mul_cancel hstep.1
    have harith : (d (x+j)).val + g * (i * (d ((x+j)+1)).val) =
        (i + 1) * (d (x+j)).val := by
      calc (d (x+j)).val + g * (i * (d ((x+j)+1)).val)
          = (d (x+j)).val + i * (g * (d ((x+j)+1)).val) := by ring
        _ = (d (x+j)).val + i * (d (x+j)).val := by rw [hBmul]
        _ = (i + 1) * (d (x+j)).val := by ring
    rw [hidx]
    calc T * sequence R u (N+(x+j))
        = (d (x+j)).val * (N+(x+j)+2) +
            ((d (x+j)).val + g * (i * (d ((x+j)+1)).val)) := hdet
      _ = (d (x+j)).val * (N+(x+j)+2) + (i + 1) * (d (x+j)).val := by rw [harith]


/-- **Deteminant of the last addition lane before a reset.**  Suppose `y` is an addition
lane, the following `i-1` lanes divide by constant gcds and the lane `y+i` is a reset, with
`1 <= i <= R`.  Then
`T*a(y) + T*(R-i) = s(y)*(N+y+2) + i*s(y)`,
i.e. the (signed) determinant at `y` is `i*s(y) - T*(R-i)`. -/
theorem last_add_det_form
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    {y i : ℕ} (hi1 : 1 ≤ i) (hiR : i ≤ R)
    (hadd : ∀ k, (sequence R u (N+y+k*T)).gcd (N+y+k*T+2) = 1)
    (hdiv : ∀ j, j < i - 1 → ∃ g, 2 ≤ g ∧
      ∀ k, (sequence R u (N+(y+1+j)+k*T)).gcd (N+(y+1+j)+k*T+2) = g)
    (hres : T * sequence R u (N+(y+i)) = (d (y+i)).val * (N+(y+i)+2)) :
    T * sequence R u (N+y) + T * (R - i) =
      (d y).val * (N+y+2) + i * (d y).val := by
  have hR1 : 1 ≤ R := hi1.trans hiR
  have hres' : T * sequence R u (N+(y+1 + (i-1))) =
      (d (y+1 + (i-1))).val * (N+(y+1 + (i-1))+2) := by
    have e : y+1+(i-1) = y+i := by omega
    rw [e]; exact hres
  have htrail := trail_det_eq_mul_slope (R:=R) (u:=u) (T:=T) (N:=N) (d:=d)
    hper haff (x := y+1) (k := i-1) hdiv hres' (i-1) (le_refl (i-1))
  have hDnext : T * sequence R u (N+(y+1)) =
      (d (y+1)).val * (N+(y+1)+2) + (i-1) * (d (y+1)).val := by
    have e : y+1 + ((i-1) - (i-1)) = y+1 := by omega
    simpa [e] using htrail
  have hadstep := add_lane_det_step (R:=R) (u:=u) (T:=T) (N:=N) (d:=d)
    hper haff (x := y) hR1 hadd hDnext
  have hBadd : (d (y+1)).val = (d y).val + T :=
    (lane_add (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff (x:=y) hadd).1
  rw [hBadd] at hadstep
  have hi1' : (i - 1) + 1 = i := Nat.sub_add_cancel hi1
  have harith : (i-1) * ((d y).val + T) + (d y).val =
      i * (d y).val + (i-1) * T := by
    calc (i-1) * ((d y).val + T) + (d y).val
        = ((i-1) * (d y).val + (d y).val) + (i-1) * T := by ring
      _ = (((i-1) + 1) * (d y).val) + (i-1) * T := by
            rw [Nat.add_mul]; simp
      _ = i * (d y).val + (i-1) * T := by rw [hi1']
  rw [harith] at hadstep
  have hTsplit : T * (R - 1) = T * (R - i) + (i-1) * T := by
    have e : R - 1 = (R - i) + (i - 1) := by omega
    rw [e]; ring
  apply Nat.add_right_cancel (m := (i-1) * T)
  have hsep : T * (R - 1) = T * (R - i) + (i-1) * T := hTsplit
  calc
    (T * sequence R u (N+y) + T * (R - i)) + (i-1) * T
        = T * sequence R u (N+y) + (T * (R - i) + (i-1) * T) := by rw [Nat.add_assoc]
    _ = T * sequence R u (N+y) + T * (R - 1) := by rw [← hTsplit]
    _ = (d y).val * (N+y+2) + (i * (d y).val + (i-1) * T) := hadstep
    _ = ((d y).val * (N+y+2) + i * (d y).val) + (i-1) * T := by ring


/-- **Smoothness consequences at the last-addition trail.**  If `i >= 2`, the first lane
after the last addition is a genuine nonreset lane with positive determinant
`(i-1)*s(y+1)`.  Hence every prime dividing `i-1` and every prime dividing `s(y+1)` divides
`T`. -/
theorem last_add_trail_smooth
    (hu : 0 < u) (hT : 0 < T)
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    {y i : ℕ} (hi2 : 2 ≤ i) (hiR : i ≤ R)
    (hadd : ∀ k, (sequence R u (N+y+k*T)).gcd (N+y+k*T+2) = 1)
    (hdiv : ∀ j, j < i - 1 → ∃ g, 2 ≤ g ∧
      ∀ k, (sequence R u (N+(y+1+j)+k*T)).gcd (N+(y+1+j)+k*T+2) = g)
    (hres : T * sequence R u (N+(y+i)) = (d (y+i)).val * (N+(y+i)+2)) :
    (∀ q : ℕ, q.Prime → q ∣ i - 1 → q ∣ T) ∧
      (∀ q : ℕ, q.Prime → q ∣ (d (y+1)).val → q ∣ T) := by
  have hR1 : 1 ≤ R := le_trans (by omega : 1 ≤ i) hiR
  have hres' : T * sequence R u (N+(y+1 + (i-1))) =
      (d (y+1 + (i-1))).val * (N+(y+1 + (i-1))+2) := by
    have e : y+1+(i-1) = y+i := by omega
    rw [e]; exact hres
  have htrail := trail_det_eq_mul_slope (R:=R) (u:=u) (T:=T) (N:=N) (d:=d)
    hper haff (x := y+1) (k := i-1) hdiv hres' (i-1) (le_refl (i-1))
  have hDnext : T * sequence R u (N+(y+1)) =
      (d (y+1)).val * (N+(y+1)+2) + (i-1) * (d (y+1)).val := by
    have e : y+1 + ((i-1) - (i-1)) = y+1 := by rw [Nat.sub_self, Nat.add_zero]
    simpa [e] using htrail
  have hBadd : (d (y+1)).val = (d y).val + T :=
    (lane_add (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff (x:=y) hadd).1
  have hBpos : 0 < (d (y+1)).val := by rw [hBadd]; omega
  have hDpos : 0 < (i-1) * (d (y+1)).val := Nat.mul_pos (by omega) hBpos
  have hsmooth := lane_prime_support (R:=R) (u:=u) (T:=T) (N:=N) (d:=d)
    hu hper haff (y+1) hDpos hDnext
  constructor
  · intro q hq hqd
    exact hsmooth q hq (dvd_mul_of_dvd_left hqd _)
  · intro q hq hqB
    exact hsmooth q hq (dvd_mul_of_dvd_right hqB _)


/-- **Exact factorisation of the excursion product and the addition-weight sum.**  With
`p = A_n/g`, `m' = M_n/g` and `P, S1` as in `reset_scaled_identity`, there is an integer
`K` with
`P = m' * K` and `S1 = p * K`.
In particular `p = S1 / gcd S1 P` and `m' = P / gcd S1 P` (the fraction `S1/P` in lowest
terms). -/
theorem reset_scaled_split
    (hu : 0 < u) (hT : 0 < T)
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    {x0 n : ℕ} (hflat : (d x0).val = 0)
    (hlanes : ∀ j, j < n → (∃ g, 2 ≤ g ∧
        ∀ i, (sequence R u (N+(x0+j)+i*T)).gcd (N+(x0+j)+i*T+2) = g) ∨
      (∀ i, (sequence R u (N+(x0+j)+i*T)).gcd (N+(x0+j)+i*T+2) = 1))
    (hres : T * sequence R u (N+(x0+n)) = (d (x0+n)).val * (N+(x0+n)+2))
    (hpos : 0 < (d (x0+n)).val) :
    ∃ K : ℕ,
      (Finset.range n).prod (fun i =>
          (sequence R u (N+(x0+i))).gcd (N+(x0+i)+2))
        = ((N+(x0+n)+2) / ((sequence R u (N+(x0+n))).gcd (N+(x0+n)+2))) * K ∧
      (Finset.range n).sum (fun i =>
          if (sequence R u (N+(x0+i))).gcd (N+(x0+i)+2) = 1 then
            (Finset.range i).prod (fun j =>
              (sequence R u (N+(x0+j))).gcd (N+(x0+j)+2))
          else 0)
        = (sequence R u (N+(x0+n)) /
            ((sequence R u (N+(x0+n))).gcd (N+(x0+n)+2))) * K := by
  let g := (sequence R u (N+(x0+n))).gcd (N+(x0+n)+2)
  let p := sequence R u (N+(x0+n)) / g
  let m := (N+(x0+n)+2) / g
  let P := (Finset.range n).prod (fun i =>
    (sequence R u (N+(x0+i))).gcd (N+(x0+i)+2))
  let S1 := (Finset.range n).sum (fun i =>
    if (sequence R u (N+(x0+i))).gcd (N+(x0+i)+2) = 1 then
      (Finset.range i).prod (fun j =>
        (sequence R u (N+(x0+j))).gcd (N+(x0+j)+2))
    else 0)
  have hid := reset_scaled_identity (R:=R) (u:=u) (T:=T) (N:=N) (d:=d)
    hu hT hper haff hflat hlanes hres hpos
  have hmdvd : m ∣ P := reduced_modulus_dvd_divisor_product (R:=R) (u:=u) (T:=T) (N:=N) (d:=d)
    hu hT hper haff hflat hlanes hres hpos
  obtain ⟨K, hK⟩ := hmdvd
  have hPpos : 0 < P := by
    apply Finset.prod_pos
    intro i hi
    exact Nat.gcd_pos_of_pos_right _ (by omega)
  have hmpos : 0 < m := Nat.pos_of_dvd_of_pos ⟨K, hK⟩ hPpos
  refine ⟨K, ?_, ?_⟩
  · exact hK
  · have hPS : p * P = m * S1 := hid
    have hmul : m * (p * K) = m * S1 := by
      calc m * (p * K) = p * (m * K) := by ring
        _ = p * P := by rw [← hK]
        _ = m * S1 := hPS
    exact (Nat.eq_of_mul_eq_mul_left hmpos hmul).symm


/-- **Reduced denominator is unchanged by an addition step.**  For `S1/P` and the update
`S1 -> S1 + P`, `P / gcd P (S1+P) = P / gcd P S1`. -/
theorem reduced_denom_add (P S : ℕ) :
    P / Nat.gcd P (S+P) = P / Nat.gcd P S := by
  rw [Nat.gcd_add_self_right]

/-- **The reduced denominator only grows (under divisibility) at a division step.**  If
`P` is multiplied by `g` and `S` is kept, then
`P / gcd P S` divides `(P*g) / gcd (P*g) S`. -/
theorem reduced_denom_div (P S g : ℕ) (hP : 0 < P) :
    P / Nat.gcd P S ∣ (P*g) / Nat.gcd (P*g) S := by
  let d := Nat.gcd P S
  let q := P / d
  let s := S / d
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_left S hP
  have hP_eq : d * q = P := Nat.mul_div_cancel' (Nat.gcd_dvd_left P S)
  have hS_eq : d * s = S := Nat.mul_div_cancel' (Nat.gcd_dvd_right P S)
  have hcop : q.Coprime s := by
    simpa [d, q, s] using Nat.coprime_div_gcd_div_gcd (m := P) (n := S) hdpos
  let h := Nat.gcd g s
  have hd' : Nat.gcd (P*g) S = d * h := by
    have h1 : P * g = d * (q * g) := by
      rw [← hP_eq]; ring
    have h2 : S = d * s := hS_eq.symm
    rw [h1, h2, Nat.gcd_mul_left]
    have h3 : Nat.gcd (q*g) s = Nat.gcd g s := by
      exact hcop.gcd_mul_left_cancel g
    rw [h3]
  have hquot : (P*g) / Nat.gcd (P*g) S = q * (g / h) := by
    rw [hd']
    have hh : h ∣ g := Nat.gcd_dvd_left g s
    calc (P * g) / (d * h)
        = (d * (q * g)) / (d * h) := by
            have e : P * g = d * (q * g) := by rw [← hP_eq]; ring
            rw [e]
      _ = (q * g) / h := Nat.mul_div_mul_left (q * g) h hdpos
      _ = q * (g / h) := Nat.mul_div_assoc q hh
  rw [hquot]
  exact dvd_mul_right q (g / h)

end A262922.ResetLag

namespace OMA.R_oeis_a262922_R1_H2_R1_H2_R2

open OMA.S_oeis_a262922 OMA.R_oeis_a262922_R1_H2_R1

/-- **H1 — a reset lane whose first representative is coprime to its modulus.**
Proved below (`h1_holds`): a reset lane always divides at its first representative. -/
def H1 : Prop :=
  ∀ (R u T N : ℕ) (d : ℕ → Fin (6*T+1)), 4 ≤ R → 0 < u → 0 < T →
    (∀ n, d (n+T) = d n) →
    (∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val) →
    (∃ x, 0 < (d x).val ∧ ∃ g, 2 ≤ g ∧
      ∀ k, (sequence R u (N+x+k*T)).gcd (N+x+k*T+2) = g) →
    (∃ x, 0 < (d x).val ∧ (d (x+1)).val = 0 ∧
        T * sequence R u (N+x) = (d x).val * (N+x+2) ∧
        (sequence R u (N+x)).gcd (N+x+2) = 1) →
    Even T → False

/-- **H2 — every reset divides at its first representative, and every reset is preceded
either by `R` division lanes or by the minimal excursion** (a flat adding lane, then an
addition lane, then `R-1` division lanes).  Proved below (`h2_holds`). -/
def H2 : Prop :=
  ∀ (R u T N : ℕ) (d : ℕ → Fin (6*T+1)), 4 ≤ R → 0 < u → 0 < T →
    (∀ n, d (n+T) = d n) →
    (∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val) →
    (∃ x, 0 < (d x).val ∧ ∃ g, 2 ≤ g ∧
      ∀ k, (sequence R u (N+x+k*T)).gcd (N+x+k*T+2) = g) →
    (∃ x, 0 < (d x).val ∧ (d (x+1)).val = 0 ∧
        T * sequence R u (N+x) = (d x).val * (N+x+2)) →
    (∀ x, 0 < (d x).val → (d (x+1)).val = 0 →
        T * sequence R u (N+x) = (d x).val * (N+x+2) →
      2 ≤ (sequence R u (N+x)).gcd (N+x+2)) →
    (∀ x, 0 < (d x).val → (d (x+1)).val = 0 →
        T * sequence R u (N+x) = (d x).val * (N+x+2) → R ≤ x →
      (∀ i, 1 ≤ i → i ≤ R → ∃ g, 2 ≤ g ∧
        ∀ k, (sequence R u (N+(x-i)+k*T)).gcd (N+(x-i)+k*T+2) = g) ∨
      (R + 1 ≤ x ∧ (d (x-R-1)).val = 0 ∧
        (∀ k, (sequence R u (N+(x-R-1)+k*T)).gcd (N+(x-R-1)+k*T+2) = 1) ∧
        (∀ k, (sequence R u (N+(x-R)+k*T)).gcd (N+(x-R)+k*T+2) = 1) ∧
        (∀ j, 2 ≤ j → j ≤ R → ∃ g, 2 ≤ g ∧
          ∀ k, (sequence R u (N+(x-R-1+j)+k*T)).gcd (N+(x-R-1+j)+k*T+2) = g))) →
    Even T → False

/-- **H3 — every reset divides at its first representative, and some reset is preceded
neither by `R` division lanes nor by the minimal excursion.**  The remaining open leaf. -/
def H3 : Prop :=
  ∀ (R u T N : ℕ) (d : ℕ → Fin (6*T+1)), 4 ≤ R → 0 < u → 0 < T →
    (∀ n, d (n+T) = d n) →
    (∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val) →
    (∃ x, 0 < (d x).val ∧ ∃ g, 2 ≤ g ∧
      ∀ k, (sequence R u (N+x+k*T)).gcd (N+x+k*T+2) = g) →
    (∀ x, 0 < (d x).val → (d (x+1)).val = 0 →
        T * sequence R u (N+x) = (d x).val * (N+x+2) →
      2 ≤ (sequence R u (N+x)).gcd (N+x+2)) ∧
    (∃ x, 0 < (d x).val ∧ (d (x+1)).val = 0 ∧
        T * sequence R u (N+x) = (d x).val * (N+x+2) ∧ R ≤ x ∧
      ¬ (∀ i, 1 ≤ i → i ≤ R → ∃ g, 2 ≤ g ∧
          ∀ k, (sequence R u (N+(x-i)+k*T)).gcd (N+(x-i)+k*T+2) = g) ∧
      ¬ (R + 1 ≤ x ∧ (d (x-R-1)).val = 0 ∧
          (∀ k, (sequence R u (N+(x-R-1)+k*T)).gcd (N+(x-R-1)+k*T+2) = 1) ∧
          (∀ k, (sequence R u (N+(x-R)+k*T)).gcd (N+(x-R)+k*T+2) = 1) ∧
          (∀ j, 2 ≤ j → j ≤ R → ∃ g, 2 ≤ g ∧
            ∀ k, (sequence R u (N+(x-R-1+j)+k*T)).gcd (N+(x-R-1+j)+k*T+2) = g))) →
    Even T → False

/-- The first hypothesis holds: no reset lane is coprime to its modulus. -/
theorem h1_holds : H1 := by
  intro R u T N d hR hu hT hper haff hdp ⟨x, _, hx2, hx3, hcop⟩ hEven
  have h := A262922.ResetLag.reset_divides (R:=R) (u:=u) (T:=T) (N:=N) (d:=d)
    hT haff hx2 hx3
  omega

/-- The second hypothesis holds: no reset is preceded by `R` division lanes, and the
minimal excursion cannot occur. -/
theorem h2_holds : H2 := by
  intro R u T N d hR hu hT hper haff hdp hres hdiv hlag hEven
  by_cases hA : ∀ y, 0 < (d y).val → (d (y+1)).val = 0 →
      T * sequence R u (N+y) = (d y).val * (N+y+2) → R ≤ y →
      ∀ i, 1 ≤ i → i ≤ R → ∃ g, 2 ≤ g ∧
        ∀ k, (sequence R u (N+(y-i)+k*T)).gcd (N+(y-i)+k*T+2) = g
  · exact A262922.ResetLag.all_lag_false (R:=R) (u:=u) (T:=T) (N:=N) (d:=d)
      hR hu hT hper haff hres hdiv hA
  · obtain ⟨y, hy1, hy2, hy3, hyR, hnotA⟩ : ∃ y, 0 < (d y).val ∧ (d (y+1)).val = 0 ∧
        T * sequence R u (N+y) = (d y).val * (N+y+2) ∧ R ≤ y ∧
        ¬ (∀ i, 1 ≤ i → i ≤ R → ∃ g, 2 ≤ g ∧
            ∀ k, (sequence R u (N+(y-i)+k*T)).gcd (N+(y-i)+k*T+2) = g) := by
      by_contra hall
      apply hA
      intro y hy1 hy2 hy3 hyR
      by_contra hnot
      exact hall ⟨y, hy1, hy2, hy3, hyR, hnot⟩
    rcases hlag y hy1 hy2 hy3 hyR with hAy | ⟨hyR1, hflat, hadd0, hadd1, hdivs⟩
    · exact absurd hAy hnotA
    · have hadd0' : ∀ k, (sequence R u (N+(y-R-1)+k*T)).gcd (N+(y-R-1)+k*T+2) = 1 :=
        hadd0
      have hadd1' : ∀ k, (sequence R u (N+(y-R-1+1)+k*T)).gcd (N+(y-R-1+1)+k*T+2) = 1 := by
        have e : y - R - 1 + 1 = y - R := by omega
        intro k; rw [e]; exact hadd1 k
      exact A262922.ResetLag.min_excursion_false (R:=R) (u:=u) (T:=T) (N:=N) (d:=d)
        hR hu hT hper haff (x0 := y-R-1) hflat hadd0' hadd1' hdivs
        ⟨by have e : y - R - 1 + R + 1 = y := by omega
            rw [e]; exact hy1,
         by have e : y - R - 1 + R + 2 = y + 1 := by omega
            rw [e]; exact hy2,
         by have e1 : y - R - 1 + R + 1 = y := by omega
            have e2 : N + (y - R - 1 + R + 1) = N + y := by omega
            have e3 : N + (y - R - 1 + R + 1) + 2 = N + y + 2 := by omega
            rw [e3, e2, e1]; exact hy3⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a262922_R1_H2_R1.H2 := by
  intro h1 h2 h3 R u T N d hR hu hT hper haff hdp hres hEven
  by_cases hcop : ∃ x, 0 < (d x).val ∧ (d (x+1)).val = 0 ∧
      T * sequence R u (N+x) = (d x).val * (N+x+2) ∧
      (sequence R u (N+x)).gcd (N+x+2) = 1
  · exact h1 R u T N d hR hu hT hper haff hdp hcop hEven
  · push Not at hcop
    have hdiv : ∀ x, 0 < (d x).val → (d (x+1)).val = 0 →
        T * sequence R u (N+x) = (d x).val * (N+x+2) →
      2 ≤ (sequence R u (N+x)).gcd (N+x+2) := by
      intro x hx1 hx2 hx3
      have hc := hcop x hx1 hx2 hx3
      have hpos : 0 < (sequence R u (N+x)).gcd (N+x+2) :=
        Nat.gcd_pos_of_pos_right _ (by omega)
      omega
    obtain ⟨xr, yr, _, ⟨hr1, hr2, hr3⟩, _⟩ := hres
    have hres' : ∃ x, 0 < (d x).val ∧ (d (x+1)).val = 0 ∧
        T * sequence R u (N+x) = (d x).val * (N+x+2) := ⟨xr, hr1, hr2, hr3⟩
    by_cases hlag : ∀ y, 0 < (d y).val → (d (y+1)).val = 0 →
        T * sequence R u (N+y) = (d y).val * (N+y+2) → R ≤ y →
        (∀ i, 1 ≤ i → i ≤ R → ∃ g, 2 ≤ g ∧
          ∀ k, (sequence R u (N+(y-i)+k*T)).gcd (N+(y-i)+k*T+2) = g) ∨
        (R + 1 ≤ y ∧ (d (y-R-1)).val = 0 ∧
          (∀ k, (sequence R u (N+(y-R-1)+k*T)).gcd (N+(y-R-1)+k*T+2) = 1) ∧
          (∀ k, (sequence R u (N+(y-R)+k*T)).gcd (N+(y-R)+k*T+2) = 1) ∧
          (∀ j, 2 ≤ j → j ≤ R → ∃ g, 2 ≤ g ∧
            ∀ k, (sequence R u (N+(y-R-1+j)+k*T)).gcd (N+(y-R-1+j)+k*T+2) = g))
    · exact h2 R u T N d hR hu hT hper haff hdp hres' hdiv hlag hEven
    · refine h3 R u T N d hR hu hT hper haff hdp ⟨hdiv, ?_⟩ hEven
      obtain ⟨y, hy1, hy2, hy3, hyR, hnot⟩ : ∃ y, 0 < (d y).val ∧ (d (y+1)).val = 0 ∧
          T * sequence R u (N+y) = (d y).val * (N+y+2) ∧ R ≤ y ∧
          ¬ ((∀ i, 1 ≤ i → i ≤ R → ∃ g, 2 ≤ g ∧
                ∀ k, (sequence R u (N+(y-i)+k*T)).gcd (N+(y-i)+k*T+2) = g) ∨
            (R + 1 ≤ y ∧ (d (y-R-1)).val = 0 ∧
              (∀ k, (sequence R u (N+(y-R-1)+k*T)).gcd (N+(y-R-1)+k*T+2) = 1) ∧
              (∀ k, (sequence R u (N+(y-R)+k*T)).gcd (N+(y-R)+k*T+2) = 1) ∧
              (∀ j, 2 ≤ j → j ≤ R → ∃ g, 2 ≤ g ∧
                ∀ k, (sequence R u (N+(y-R-1+j)+k*T)).gcd
                  (N+(y-R-1+j)+k*T+2) = g))) := by
        by_contra hall
        apply hlag
        intro y hy1 hy2 hy3 hyR
        by_contra hnot
        exact hall ⟨y, hy1, hy2, hy3, hyR, hnot⟩
      exact ⟨y, hy1, hy2, hy3, hyR, (not_or.mp hnot).1, (not_or.mp hnot).2⟩

end OMA.R_oeis_a262922_R1_H2_R1_H2_R2
