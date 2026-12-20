import OMAReductions.R_Erdos1135_erdos_1135_R1_H2_R2_H4_R2

/-!
# Counting long simple paths and modular returns

There are two different sources of multiplicity. Four inverse steps give
two disjoint continuations avoiding multiples of three. Thus a single
infinite simple path from the indicated class already forces at least
2^r arbitrarily long simple paths from [1, 2^(5r)] for every large r.

For a cycle we use the least period k and start at its minimum y.
Charging each additive correction against the current height gives
(2^k - 3^s)y ≤ k 2^k. The power separation in H1 then puts the first
1 + floor(log₂ k) distinct rotations in [3, k^42]. Every one of them
passes a modular return test, even though the test allows false positives.

The separation estimate and both finite counting bounds are hypotheses.
-/

namespace OMA.R_Erdos1135_erdos_1135_R1_H2_R2_H4_R2_H2_R1

open Function Finset

private def step (v : ℕ) := if v % 2 = 0 then v / 2 else (3*v+1)/2

/-- Relative separation of powers, only on the side needed for cycles. -/
def H1 : Prop :=
  ∀ k s : ℕ, 2 ≤ k → s ≤ k → 3^s < 2^k → 2^k ≤ k^40 * (2^k - 3^s)

/-- A logarithmic allowance for modular returns in a polynomial interval. -/
def H2 : Prop :=
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3*v+1)/2
  ∀ k : ℕ, 2 ≤ k →
    ((Icc 3 (k^42)).filter fun x => T^[k] x % (k^45) = x % (k^45)).card ≤ Nat.log 2 k

/-- At arbitrarily large scales some finite observation length leaves
fewer than 2^r distinct seeds with a repetition-free initial segment. -/
def H3 : Prop :=
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3*v+1)/2
  ∀ M : ℕ, ∃ r ≥ M, ∃ L : ℕ, ∀ S : Finset ℕ, S ⊆ Icc 1 (2^(5*r)) →
    (∀ x ∈ S, ∀ i j : ℕ, i < j → j ≤ L → T^[i] x ≠ T^[j] x) →
    S.card < 2^r

lemma twice (n : ℕ) : step (2*n) = n := by
  simp [step]

private lemma back (x : ℕ) (hx : x % 3 ≠ 0) :
    ∃ A : Finset ℕ, A.card = 2 ∧
      ∀ y ∈ A, y % 3 ≠ 0 ∧ y ≤ 16*x ∧ step^[4] y = x := by
  have h : ∃ a : ℕ, a % 3 ≠ 0 ∧ a < 16*x ∧ step^[4] a = x := by
    have oddStep (a b : ℕ) (he : 3*a+1 = 2*b) : step a = b := by
      unfold step
      split <;> omega
    by_cases h1 : x % 9 = 2 ∨ x % 9 = 8
    · let u := (2*x-1)/3
      have hu : step u = x := oddStep _ _ (by dsimp [u]; omega)
      refine ⟨2*(2*(2*u)), by dsimp [u]; omega, by dsimp [u]; omega, ?_⟩
      simp only [iterate_succ_apply, iterate_zero_apply, twice, hu]
    by_cases h2 : x % 9 = 1 ∨ x % 9 = 4
    · let u := (4*x-1)/3
      have hu : step u = 2*x := oddStep _ _ (by dsimp [u]; omega)
      refine ⟨2*(2*u), by dsimp [u]; omega, by dsimp [u]; omega, ?_⟩
      simp only [iterate_succ_apply, iterate_zero_apply, twice, hu]
    by_cases h3 : x % 9 = 5
    · let u := (8*x-1)/3
      have hu : step u = 2*(2*x) := oddStep _ _ (by dsimp [u]; omega)
      refine ⟨2*u, by dsimp [u]; omega, by dsimp [u]; omega, ?_⟩
      simp only [iterate_succ_apply, iterate_zero_apply, twice, hu]
    · have h7 : x % 9 = 7 := by
        have hm : x % 9 % 3 = x % 3 := Nat.mod_mod_of_dvd _ (by decide)
        omega
      let u := (16*x-1)/3
      have hu : step u = 2*(2*(2*x)) := oddStep _ _ (by dsimp [u]; omega)
      refine ⟨u, by dsimp [u]; omega, by dsimp [u]; omega, ?_⟩
      simp only [iterate_succ_apply, iterate_zero_apply, twice, hu]
  obtain ⟨a, ha, lt, he⟩ := h
  refine ⟨{a, 16*x}, by simp [lt.ne], ?_⟩
  intro y hy
  simp only [mem_insert, mem_singleton] at hy
  rcases hy with rfl | rfl
  · exact ⟨ha, lt.le, he⟩
  · refine ⟨by omega, le_rfl, ?_⟩
    rw [show 16*x = 2*(2*(2*(2*x))) by omega]
    simp only [iterate_succ_apply, iterate_zero_apply, twice]

private lemma tree (n : ℕ) (hn : n % 3 ≠ 0) (r : ℕ) :
    ∃ S : Finset ℕ, S.card = 2^r ∧
      ∀ x ∈ S, x % 3 ≠ 0 ∧ x ≤ 16^r*n ∧ step^[4*r] x = n := by
  induction r with
  | zero => exact ⟨{n}, by simp, by simpa using hn⟩
  | succ r ih =>
    obtain ⟨S, hc, hs⟩ := ih
    choose! A hA hB using fun x hx => back x (hs x hx).1
    have hd : (S : Set ℕ).PairwiseDisjoint A := by
      intro x hx y hy hxy
      apply disjoint_left.mpr
      intro z hz hw
      exact hxy ((hB x hx z hz).2.2.symm.trans (hB y hy z hw).2.2)
    refine ⟨S.biUnion A, ?_, ?_⟩
    · rw [card_biUnion hd, sum_congr rfl hA, sum_const, smul_eq_mul, hc, pow_succ]
    · intro z hz
      obtain ⟨x, hx, hzx⟩ := mem_biUnion.mp hz
      obtain ⟨hu, hl, he⟩ := hB x hx z hzx
      refine ⟨hu, hl.trans ?_, ?_⟩
      · rw [pow_succ', mul_assoc]
        exact Nat.mul_le_mul_left 16 (hs x hx).2.1
      · rw [Nat.mul_succ, iterate_add_apply, he]
        exact (hs x hx).2.2

private lemma collision (h : H3) (n : ℕ) (hn : n % 3 ≠ 0) :
    ∃ i j : ℕ, i < j ∧ step^[i] n = step^[j] n := by
  obtain ⟨r, hr, L, bound⟩ := h n
  obtain ⟨S, hc, hs⟩ := tree n hn r
  by_contra no
  have sub : S ⊆ Icc 1 (2^(5*r)) := by
    intro x hx
    obtain ⟨hu, hl, _⟩ := hs x hx
    refine mem_Icc.mpr ⟨by omega, hl.trans ?_⟩
    rw [show 5*r = 4*r+r by omega, pow_add, pow_mul]
    exact Nat.mul_le_mul_left _ (hr.trans Nat.lt_two_pow_self.le)
  apply (bound S sub ?_).ne hc
  intro x hx i j hij _ he
  apply no
  refine ⟨i, j, hij, ?_⟩
  change step^[i] x = step^[j] x at he
  have lift := congrArg (step^[4*r]) he
  rw [← iterate_add_apply, ← iterate_add_apply, add_comm (4*r) i, add_comm (4*r) j,
    iterate_add_apply, iterate_add_apply, (hs x hx).2.2] at lift
  exact lift

private def odds (y k : ℕ) := ((range k).filter fun i => step^[i] y % 2 = 1).card

private lemma odds_succ (y k : ℕ) :
    odds y (k+1) = odds y k + step^[k] y % 2 := by
  unfold odds
  rw [range_add_one, filter_insert]
  split
  · rename_i h
    rw [card_insert_of_notMem, h]
    exact fun hk => (lt_irrefl k) (mem_range.mp (mem_filter.mp hk).1)
  · rw [show step^[k] y % 2 = 0 by omega, add_zero]

private lemma charge (y : ℕ) (hmin : ∀ i : ℕ, y ≤ step^[i] y) (k : ℕ) :
    3^odds y k * y ≤ 2^k * step^[k] y ∧
    (2^k * step^[k] y)*y ≤ 3^odds y k * y*y + k*(2^k * step^[k] y) := by
  induction k with
  | zero => simp [odds]
  | succ k ih =>
    let v := step^[k] y
    let a := 3^(v%2)
    let b := 2^k*v
    let c := 2^(k+1)*step^[k+1] y
    have he : 2 * step v = a*v + v%2 := by
      dsimp [a]
      rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [step, h] <;> omega
    have hc : c = a*b + 2^k*(v%2) := by
      dsimp only [c, b]
      rw [iterate_succ_apply', pow_succ, mul_assoc, he]
      ring
    have hl : a*b ≤ c := by omega
    have hsmall : 2^k*(v%2)*y ≤ c := by
      calc
        _ ≤ 2^k*1*v := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (hmin k)
        _ = b := by rw [mul_one]
        _ ≤ a*b := Nat.le_mul_of_pos_left b (by dsimp [a]; positivity)
        _ ≤ c := hl
    rw [odds_succ, pow_add]
    change 3^odds y k * a * y ≤ c ∧ c*y ≤ 3^odds y k * a * y*y + (k+1)*c
    constructor
    · rw [mul_comm _ a, mul_assoc]
      exact (Nat.mul_le_mul_left a ih.1).trans hl
    · calc
        c*y = a*(b*y) + 2^k*(v%2)*y := by rw [hc]; ring
        _ ≤ a*(3^odds y k*y*y + k*b) + c :=
          Nat.add_le_add (Nat.mul_le_mul_left _ ih.2) hsmall
        _ = 3^odds y k*a*y*y + k*(a*b) + c := by ring
        _ ≤ 3^odds y k*a*y*y + k*c + c := by gcongr
        _ = _ := by ring

private lemma height (gap : H1) (y k : ℕ) (hy : 2 < y) (hk : 2 ≤ k)
    (fix : step^[k] y = y) (least : ∀ i : ℕ, y ≤ step^[i] y) :
    y ≤ k^41 := by
  obtain ⟨hl, hu⟩ := charge y least k
  rw [fix] at hl hu
  have hp : 0 < y := by omega
  have hle := Nat.le_of_mul_le_mul_right hl hp
  have hlt : 3^odds y k < 2^k := by
    have ho : 3^odds y k % 2 = 1 := by rw [Nat.pow_mod]; norm_num
    have he : 2^k % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
    omega
  have hs : odds y k ≤ k := (card_filter_le _ _).trans_eq (card_range _)
  have hg := gap k _ hk hs hlt
  let D := 2^k - 3^odds y k
  have hd : 0 < D := Nat.sub_pos_of_lt hlt
  apply Nat.le_of_mul_le_mul_left _ hd
  calc
    D*y ≤ k*2^k := by
      have hh : 2^k*y ≤ 3^odds y k*y + k*2^k := by
        apply Nat.le_of_mul_le_mul_right _ hp
        rwa [add_mul, mul_assoc k]
      dsimp [D]
      rw [Nat.sub_mul]
      omega
    _ ≤ k*(k^40*D) := Nat.mul_le_mul_left _ hg
    _ = D*k^41 := by rw [← mul_assoc, ← pow_succ', mul_comm]

private lemma grow (y i : ℕ) : step^[i] y ≤ 2^i*y := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iterate_succ_apply', pow_succ', mul_assoc]
    have aux (v : ℕ) : step v ≤ 2*v := by unfold step; split <;> omega
    exact (aux _).trans (Nat.mul_le_mul_left _ ih)

private lemma rotations (gap : H1) (bound : H2) (y : ℕ) (hy : 2 < y)
    (least : ∀ i : ℕ, y ≤ step^[i] y) (p : ℕ) (hp : 0 < p)
    (period : IsPeriodicPt step p y) : False := by
  let k := minimalPeriod step y
  have pos : 0 < k := period.minimalPeriod_pos hp
  have fix : step^[k] y = y := isPeriodicPt_minimalPeriod step y
  have hk : 2 ≤ k := by
    by_contra! hb
    rw [show k = 1 by omega, iterate_one] at fix
    unfold step at fix
    split at fix <;> omega
  have small := height gap y k hy hk fix least
  have sep (i j : ℕ) (hij : i < j) (hj : j < k)
      (he : step^[i] y = step^[j] y) : False := by
    have e := congrArg (step^[k-j]) he
    rw [← iterate_add_apply, ← iterate_add_apply, Nat.sub_add_cancel hj.le, fix] at e
    have short : IsPeriodicPt step (k-j+i) y := e
    have h : k ≤ k-j+i := short.minimalPeriod_le (by omega)
    omega
  let S := (Icc 3 (k^42)).filter fun x => step^[k] x % (k^45) = x % (k^45)
  have hS : S.card ≤ Nat.log 2 k := bound k hk
  have many : (range (Nat.log 2 k + 1)).card ≤ S.card := by
    apply card_le_card_of_injOn (fun i => step^[i] y)
    · intro i hi
      have hil : i ≤ Nat.log 2 k := Nat.le_of_lt_succ (mem_range.mp hi)
      have hu : step^[i] y ≤ k^42 := by
        calc
          _ ≤ 2^i*y := grow y i
          _ ≤ k*k^41 := Nat.mul_le_mul
            ((Nat.pow_le_pow_right (by decide) hil).trans (Nat.pow_log_le_self _ pos.ne')) small
          _ = _ := (pow_succ' k 41).symm
      have he : step^[k] (step^[i] y) = step^[i] y := by
        rw [← iterate_add_apply, add_comm, iterate_add_apply, fix]
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(show 3 ≤ y by omega).trans (least i), hu⟩,
        congrArg (fun x => x % (k^45)) he⟩
    · intro i hi j hj he
      have hi' := mem_range.mp hi
      have hj' := mem_range.mp hj
      have hl := Nat.log_lt_self 2 pos.ne'
      rcases lt_trichotomy i j with lt | eq | gt
      · exact (sep i j lt (by omega) he).elim
      · exact eq
      · exact (sep j i gt (by omega) he.symm).elim
  rw [card_range] at many
  omega

private lemma low (n i : ℕ) (hi : step^[i] n ≤ 2) (t : ℕ) :
    odds n (i+2*t) ≤ i+t := by
  have pair (x : ℕ) (hx : x ≤ 2) : step (step x) ≤ 2 ∧ x%2 + step x%2 ≤ 1 := by
    interval_cases x <;> decide
  suffices odds n (i+2*t) ≤ i+t ∧ step^[i+2*t] n ≤ 2 from this.1
  induction t with
  | zero =>
    simp only [mul_zero, add_zero]
    exact ⟨(card_filter_le _ _).trans_eq (card_range _), hi⟩
  | succ t ih =>
    obtain ⟨h1, h2⟩ := pair _ ih.2
    rw [show i+2*(t+1) = i+2*t+1+1 by omega, odds_succ, odds_succ,
      iterate_succ_apply', iterate_succ_apply', iterate_succ_apply']
    exact ⟨by omega, h1⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos1135_erdos_1135_R1_H2_R2_H4_R2.H2 := by
  classical
  intro gap bound sparse n _ h9 _ _ _ _
  obtain ⟨i, j, hij, he⟩ := collision sparse n (by omega)
  by_contra h
  have high (u : ℕ) : 2 < step^[u] n := by
    by_contra! hu
    have hl := low n u hu (2*u+1)
    apply h
    refine ⟨u+2*(2*u+1), by omega, ?_⟩
    change 27 * odds n (u+2*(2*u+1)) ≤ _
    omega
  let z := step^[i] n
  have per : IsPeriodicPt step (j-i) z := by
    change step^[j-i] (step^[i] n) = step^[i] n
    rw [← iterate_add_apply, Nat.sub_add_cancel hij.le, he]
  have ex : ∃ y : ℕ, ∃ t : ℕ, step^[t] z = y := ⟨z, 0, rfl⟩
  obtain ⟨t, ht⟩ := Nat.find_spec ex
  refine rotations gap bound (step^[t] z) ?_ ?_ (j-i) (by omega) (per.apply_iterate t)
  · dsimp only [z]
    rw [← iterate_add_apply]
    exact high _
  · intro a
    rw [ht]
    exact Nat.find_min' ex ⟨a+t, by rw [iterate_add_apply, ht]⟩

end OMA.R_Erdos1135_erdos_1135_R1_H2_R2_H4_R2_H2_R1
