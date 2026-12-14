import OMAStatements.S_oeis_a282814

/-!
# Conway's subprime Fibonacci periods

Reduction of OEIS A282814. Credit: @i-qedaudit.
The first hypothesis is the eventual-periodicity conjecture of Guy, Khovanova and
Salazar (https://arxiv.org/abs/1207.5099). The OEIS statement was contributed
by Sudharsan Rajendiran. The other hypothesis only concerns existing cycles
at a prime maximum above 251. The finite check follows the actual step until
it exceeds its proposed maximum, reaches a fixed point, or enters the known
18- or 19-cycle. The threshold and scan bound are finite kernel checks.
-/
namespace OMA.R_oeis_a282814_R1

open Function OMA.S_oeis_a282814


theorem positive_step {s : ℕ × ℕ} (ha : 0 < s.1) (hb : 0 < s.2) :
    0 < (step s).1 ∧ 0 < (step s).2 := by
  refine ⟨hb, ?_⟩
  change 0 < reduce (s.1 + s.2)
  unfold reduce
  split
  · omega
  · exact Nat.div_pos (Nat.minFac_le (by omega)) (Nat.minFac_pos _)

theorem positive_iterate {s : ℕ × ℕ} (ha : 0 < s.1) (hb : 0 < s.2) (n : ℕ) :
    0 < (step^[n] s).1 ∧ 0 < (step^[n] s).2 := by
  induction n with
  | zero => exact ⟨ha, hb⟩
  | succ n ih =>
    rw [iterate_succ_apply']
    exact positive_step ih.1 ih.2

theorem diagonal_fixed {q : ℕ} (hq : 1 < q) : IsFixedPt step (q,q) := by
  have hd : 2 ∣ q + q := ⟨q, by omega⟩
  have hc : ¬ (q + q).Prime := by
    intro h
    rcases (Nat.dvd_prime h).mp hd with h | h <;> omega
  change (q, reduce (q + q)) = (q,q)
  simp [reduce, hc, (Nat.minFac_eq_two_iff _).mpr hd]
  omega

/-- At the maximum of a positive orbit, a composite addition can attain the maximum
only from the constant pair. -/
theorem at_maximum {a b p : ℕ} (ha : 0 < a) (hb : 0 < b) (h₁ : a ≤ p) (h₂ : b ≤ p)
    (h : reduce (a + b) = p) :
    (p.Prime ∧ a+b=p) ∨ (a=p ∧ b=p ∧ 1<p) := by
  by_cases prime : (a+b).Prime
  · have eq := h
    simp only [reduce, if_pos prime] at eq
    exact Or.inl ⟨eq ▸ prime, eq⟩
  · have ne : a+b ≠ 1 := by omega
    have fac := (Nat.minFac_prime ne).two_le
    have eq : p * (a+b).minFac = a+b := by
      simpa only [← h, reduce, if_neg prime] using Nat.div_mul_cancel (Nat.minFac_dvd (a+b))
    have twice := Nat.mul_le_mul_left p fac
    have lower : 1 < p := by
      by_contra hh
      have ab : a+b=2 := by omega
      exact prime (ab ▸ Nat.prime_two)
    exact Or.inr ⟨by omega, by omega, lower⟩

/-- Rotate any nonconstant positive cycle to a pair ending at its prime maximum. -/
theorem rotate_to_prime {s : ℕ × ℕ} (ha : 0 < s.1) (hb : 0 < s.2)
    (periodic : s ∈ periodicPts step) :
    minimalPeriod step s = 1 ∨
    ∃ (b p j : ℕ), p.Prime ∧ 0 < b ∧ b < p ∧ step^[j] s = (b,p) ∧
      ∀ t : ℕ, (step^[t] (b,p)).2 ≤ p := by
  obtain ⟨d, hd, ret⟩ := periodic
  let state (t : ℕ) := step^[t] s
  have shift (t : ℕ) : state (t+d) = state t := by
    change step^[t+d] s = step^[t] s
    rw [iterate_add_apply, ret.eq]
  have advance (t : ℕ) : state (t+1) = step (state t) := iterate_succ_apply' step t s
  obtain ⟨i, _, best⟩ := (Finset.range d).exists_max_image (fun t => (state t).2)
    (Finset.nonempty_range_iff.mpr (by omega))
  let p := (state i).2
  have upper (t : ℕ) : (state t).2 ≤ p := by
    have e : state (t % d) = state t := ret.iterate_mod_apply t
    rw [← e]
    exact best _ (Finset.mem_range.mpr (Nat.mod_lt _ hd))
  have first (t : ℕ) : (state t).1 ≤ p := by
    rw [← shift t, show t+d = (t+d-1)+1 by omega, advance]
    exact upper _
  let j := i+d-1
  have next : state (j+1) = state i := by
    rw [show j+1=i+d by dsimp [j]; omega, shift]
  have nextval : reduce ((state j).1 + (state j).2) = p := by
    change (step (state j)).2 = (state i).2
    rw [← advance, next]
  have pos : 0 < (state j).1 ∧ 0 < (state j).2 := positive_iterate ha hb j
  have memb : s ∈ periodicPts step := ⟨d,hd,ret⟩
  rcases at_maximum pos.1 pos.2 (first j) (upper j) nextval with h | h
  · right
    have rot : state (j+1) = ((state j).2,p) := by
      rw [advance]; exact Prod.ext rfl nextval
    refine ⟨(state j).2, p, j+1, h.1, pos.2, ?_, rot, ?_⟩
    · have := h.2; omega
    · intro t
      rw [← rot]
      change (step^[t] (step^[j+1] s)).2 ≤ p
      rw [← iterate_add_apply]
      exact upper _
  · left
    have eq : state j = (p,p) := Prod.ext h.1 h.2.1
    rw [← minimalPeriod_apply_iterate memb j]
    change minimalPeriod step (state j) = 1
    rw [eq]
    exact minimalPeriod_eq_one_iff_isFixedPt.mpr (diagonal_fixed h.2.2)

/-- Audit a claimed period by testing its positive proper divisors. -/
theorem exact_period {s : ℕ × ℕ} {L : ℕ} (hL : 0 < L)
    (full : step^[L] s = s)
    (shorter : ∀ i : Fin L, 0 < i.val → i.val ∣ L → step^[i.val] s ≠ s) :
    minimalPeriod step s = L := by
  have periodic : IsPeriodicPt step L s := full
  have pos := periodic.minimalPeriod_pos hL
  have le := periodic.minimalPeriod_le hL
  by_contra h
  have lt : minimalPeriod step s < L := lt_of_le_of_ne le h
  exact shorter ⟨minimalPeriod step s,lt⟩ pos periodic.minimalPeriod_dvd (isPeriodicPt_minimalPeriod step s)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem cycle_18 : minimalPeriod step (41,97) = 18 :=
  exact_period (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem cycle_19 : minimalPeriod step (88,191) = 19 :=
  exact_period (by decide) (by decide +kernel) (by decide +kernel)

/-- Join checked intervals without exposing the predicate used by the finite search. -/
theorem join_ranges {P : ℕ → Prop} {lo l r : ℕ}
    (u : ∀ i : Fin l, P (lo+i.val)) (v : ∀ i : Fin r, P (lo+l+i.val)) :
    ∀ i : Fin (l+r), P (lo+i.val) := by
  intro i
  by_cases h : i.val < l
  · exact u ⟨i.val,h⟩
  · let j : Fin r := ⟨i.val-l,by have := i.isLt; omega⟩
    have idx : lo+l+j.val=lo+i.val := by dsimp [j]; omega
    exact idx ▸ v j

theorem read_range {P : ℕ → Prop} {size p : ℕ} (h : ∀ i : Fin size, P (0+i.val))
    (hp : p < size) : P p := by simpa using h ⟨p,hp⟩


theorem cover_all (P : ℕ → Prop)
    (v0 : ∀ i : Fin 16, P (0+i.val))
    (v16 : ∀ i : Fin 16, P (16+i.val))
    (v32 : ∀ i : Fin 16, P (32+i.val))
    (v48 : ∀ i : Fin 16, P (48+i.val))
    (v64 : ∀ i : Fin 16, P (64+i.val))
    (v80 : ∀ i : Fin 16, P (80+i.val))
    (v96 : ∀ i : Fin 16, P (96+i.val))
    (v112 : ∀ i : Fin 16, P (112+i.val))
    (v128 : ∀ i : Fin 16, P (128+i.val))
    (v144 : ∀ i : Fin 16, P (144+i.val))
    (v160 : ∀ i : Fin 16, P (160+i.val))
    (v176 : ∀ i : Fin 16, P (176+i.val))
    (v192 : ∀ i : Fin 16, P (192+i.val))
    (v208 : ∀ i : Fin 16, P (208+i.val))
    (v224 : ∀ i : Fin 16, P (224+i.val))
    (v240 : ∀ i : Fin 12, P (240+i.val))
    (p : ℕ) (hp : p < 252) : P p := by
  exact @read_range P 252 p (@join_ranges P 0 128 124 (@join_ranges P 0 64 64 (@join_ranges P 0 32 32 (@join_ranges P 0 16 16 v0 v16) (@join_ranges P 32 16 16 v32 v48)) (@join_ranges P 64 32 32 (@join_ranges P 64 16 16 v64 v80) (@join_ranges P 96 16 16 v96 v112))) (@join_ranges P 128 64 60 (@join_ranges P 128 32 32 (@join_ranges P 128 16 16 v128 v144) (@join_ranges P 160 16 16 v160 v176)) (@join_ranges P 192 32 28 (@join_ranges P 192 16 16 v192 v208) (@join_ranges P 224 16 12 v224 v240)))) hp

/-- Specialize a check on a finite index at its underlying natural number. -/
theorem natural_index {p : ℕ} (Q : ℕ → Prop) (hs : ∀ i : Fin p, 0 < i.val → Q i.val)
    (b : ℕ) (hb : 0<b) (lt : b<p) : Q b := hs ⟨b,lt⟩ hb

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem finite_endpoints :
    ∀ (p b : ℕ), p.Prime → p ≤ 251 → 0 < b → b < p →
      ∃ j : ℕ, let s := step^[j] (b,p)
        p < s.2 ∨ (s.1 = s.2 ∧ 1 < s.1) ∨ s = (41,97) ∨ s = (88,191) := by
  -- The largest sum in the bounded part of the orbit is 502.
  let part (n : ℕ) : ℕ :=
    let d := if n%2=0 then 2 else if n%3=0 then 3 else if n%5=0 then 5 else
      if n%7=0 then 7 else if n%11=0 then 11 else if n%13=0 then 13 else
      if n%17=0 then 17 else if n%19=0 then 19 else n
    if d=n then n else n/d
  have correct : ∀ n : Fin 503, part n.val = reduce n.val := by
    decide +kernel
  let hit (p : ℕ) (s : ℕ × ℕ) : Prop :=
    p < s.2 ∨ (s.1 = s.2 ∧ 1 < s.1) ∨ s = (41,97) ∨ s = (88,191)
  let scan (p fuel : ℕ) : (ℕ × ℕ) → Bool :=
    Nat.rec (fun s => decide (hit p s))
      (fun _ prev s => decide (hit p s) || prev (s.2,part (s.1+s.2))) fuel
  have sound {p fuel : ℕ} (hp : p ≤ 251) {s : ℕ × ℕ} (ha : s.1 ≤ 251)
      (h : scan p fuel s = true) : ∃ j, hit p (step^[j] s) := by
    induction fuel generalizing s with
    | zero => exact ⟨0,of_decide_eq_true h⟩
    | succ fuel ih =>
      by_cases done_ : hit p s
      · exact ⟨0,done_⟩
      have hb : s.2 ≤ p := le_of_not_gt (fun h => done_ (Or.inl h))
      have bounded := correct ⟨s.1+s.2,by omega⟩
      change (decide (hit p s) || scan p fuel (s.2,part (s.1+s.2))) = true at h
      simp only [decide_eq_false done_, Bool.false_or] at h
      have eq : (s.2,part (s.1+s.2)) = step s := Prod.ext rfl bounded
      rw [eq] at h
      obtain ⟨j,hj⟩ := ih (s := step s) (le_trans hb hp) h
      exact ⟨j+1,hj⟩
  let Row (p : ℕ) : Prop := p.Prime → ∀ b : Fin p,
    0 < b.val → scan p 158 (b.val,p) = true
  let Block (lo size : ℕ) : Prop := ∀ i : Fin size, Row (lo+i.val)
  -- Divide the closed computation into intervals to limit peak evaluator memory.
  have c0 : Block 0 16 := by
    decide +kernel
  have c16 : Block 16 16 := by
    decide +kernel
  have c32 : Block 32 16 := by
    decide +kernel
  have c48 : Block 48 16 := by
    decide +kernel
  have c64 : Block 64 16 := by
    decide +kernel
  have c80 : Block 80 16 := by
    decide +kernel
  have c96 : Block 96 16 := by
    decide +kernel
  have c112 : Block 112 16 := by
    decide +kernel
  have c128 : Block 128 16 := by
    decide +kernel
  have c144 : Block 144 16 := by
    decide +kernel
  have c160 : Block 160 16 := by
    decide +kernel
  have c176 : Block 176 16 := by
    decide +kernel
  have c192 : Block 192 16 := by
    decide +kernel
  have c208 : Block 208 16 := by
    decide +kernel
  have c224 : Block 224 16 := by
    decide +kernel
  have c240 : Block 240 12 := by
    decide +kernel
  intro p b prime hcap hb lt
  have row : Row p := cover_all Row c0 c16 c32 c48 c64 c80 c96 c112 c128 c144 c160 c176 c192 c208 c224 c240 p (Nat.lt_succ_of_le hcap)
  have valid : scan p 158 (b,p) = true :=
    natural_index (p := p) (fun z => scan p 158 (z,p) = true) (row prime) b hb lt
  have fin := @sound p 158 hcap (b,p) (le_trans lt.le hcap) valid
  exact fin

/-- The no-infinite-chains conjecture of Guy, Khovanova and Salazar, using this
statement's definition of the step. -/
def H1 : Prop := ∀ n k : ℕ, 0 < n → 0 < k → ∃ t, step^[t] (n,k) ∈ periodicPts step

/-- Only already-periodic pairs ending in a prime maximum above the certified finite range. -/
def H2 : Prop := ∀ (p b : ℕ), p.Prime → 251 < p → 0 < b → b < p →
  (b,p) ∈ periodicPts step → (∀ t : ℕ, (step^[t] (b,p)).2 ≤ p) →
    minimalPeriod step (b,p) ∈ ({1, 10, 11, 18, 19, 56, 136} : Finset ℕ)

theorem from_endpoint {p b : ℕ} (per : (b,p) ∈ periodicPts step)
    (bounds : ∀ t : ℕ, (step^[t] (b,p)).2 ≤ p)
    (e : ∃ j : ℕ, let s := step^[j] (b,p)
      p < s.2 ∨ (s.1 = s.2 ∧ 1 < s.1) ∨ s = (41,97) ∨ s = (88,191)) :
    minimalPeriod step (b,p) ∈ ({1, 10, 11, 18, 19, 56, 136} : Finset ℕ) := by
  obtain ⟨j,hj⟩ := e
  let s := step^[j] (b,p)
  change p < s.2 ∨ (s.1 = s.2 ∧ 1 < s.1) ∨ s = (41,97) ∨ s = (88,191) at hj
  rw [← minimalPeriod_apply_iterate per j]
  change minimalPeriod step s ∈ ({1, 10, 11, 18, 19, 56, 136} : Finset ℕ)
  rcases hj with exceeds | ⟨diag,hq⟩ | eq18 | eq19
  · exact False.elim ((Nat.not_lt_of_ge (bounds j)) exceeds)
  · have eq : s = (s.1,s.1) := Prod.ext rfl diag.symm
    rw [eq, minimalPeriod_eq_one_iff_isFixedPt.mpr (diagonal_fixed hq)]
    decide
  · rw [eq18,cycle_18]; decide
  · rw [eq19,cycle_19]; decide

theorem from_inputs
    (small : ∀ (p b : ℕ), p.Prime → p ≤ 251 → 0 < b → b < p →
      (b,p) ∈ periodicPts step → (∀ t : ℕ, (step^[t] (b,p)).2 ≤ p) →
        minimalPeriod step (b,p) ∈ ({1, 10, 11, 18, 19, 56, 136} : Finset ℕ)) :
    H1 → H2 → type_of% @OMA.S_oeis_a282814.main := by
  intro repeat_ large n k hn hk
  obtain ⟨t,per⟩ := repeat_ n k hn hk
  have good := positive_iterate (s := (n,k)) hn hk t
  refine ⟨t,?_⟩
  rcases rotate_to_prime good.1 good.2 per with fixed | ⟨b,p,j,prime,hb,lt,eq,bounds⟩
  · rw [fixed]; decide
  · have same := minimalPeriod_apply_iterate per j
    rw [eq] at same
    rw [← same]
    obtain ⟨m,hm,ret⟩ := per
    have rot : (b,p) ∈ periodicPts step := by
      rw [← eq]
      exact ⟨m,hm,ret.apply_iterate j⟩
    by_cases hi : 251 < p
    · exact large p b prime hi hb lt rot bounds
    · exact small p b prime (by omega) hb lt rot bounds

/-- Each reduced claim is necessary as well. -/
theorem inputs_necessary (result : type_of% @OMA.S_oeis_a282814.main) : H1 ∧ H2 := by
  constructor
  · intro n k hn hk
    obtain ⟨t,ht⟩ := result n k hn hk
    refine ⟨t,minimalPeriod_pos_iff_mem_periodicPts.mp (Nat.pos_of_ne_zero ?_)⟩
    intro zero
    rw [zero] at ht
    norm_num at ht
  · intro p b prime _ hb _ per _
    obtain ⟨t,ht⟩ := result b p hb prime.pos
    simpa only [minimalPeriod_apply_iterate per t] using ht

theorem small_peaks (p b : ℕ) (prime : p.Prime) (hcap : p ≤ 251) (hb : 0 < b) (lt : b < p)
    (per : (b,p) ∈ periodicPts step) (bounds : ∀ t : ℕ, (step^[t] (b,p)).2 ≤ p) :
    minimalPeriod step (b,p) ∈ ({1, 10, 11, 18, 19, 56, 136} : Finset ℕ) := by
  exact from_endpoint per bounds (finite_endpoints p b prime hcap hb lt)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a282814.main := from_inputs small_peaks

theorem equivalent : (type_of% @OMA.S_oeis_a282814.main) ↔ H1 ∧ H2 :=
  ⟨inputs_necessary, fun h => main h.1 h.2⟩

end OMA.R_oeis_a282814_R1
