import OMAReductions.R_oeis_a157409_R2

-- Reduction oeis-a157409.R2.H1.R1 of step oeis-a157409.R2.H1
-- Credit: @0thomas

/-!
## A leading-digit descent for the strong ternary conjecture

For odd m, 2^m ends in 2 in base three. For even m = 2*u write
2^(2*u) = 4^u and delete the leading ternary digit d of u = a + 3^r*d.
The parent's low r+1 digits are inherited. A linear expression in d,
computed from 4^a and 4^(3^(r-1)), gives the entire next block of r+1
digits (nextBlock). The two hypotheses only concern lifts passing both
tests. They ask for a 2 above position 2*r+1.

* H1 treats the loss of the first 2 at position r+1.
* H2 treats a higher first 2. In this case only one choice of d can pass
  the first digit of the second block.

Both cases occur. With r = 6 and a = 210, position 7 is the first 2.
Taking d = 1 or 2 gives the first 2 at position 15 or 16 respectively.
With r = 6 and a = 93 the first 2 is at position 13. Only d = 1 survives
the rotation and the first 2 of the lift is at position 15.

Strong induction leaves the exceptional parents 0, 1, 4. The four-digit
calculation in seedGap excludes all their large lifts, even with arbitrary
higher digits after a gap. The theorem necessary proves the reverse implication.

For background on the one-digit lifting map see M. A. Idowu, Repunit
Coordinates for the Erdős Ternary-Digit Problem, arXiv:2610.03789.
-/
namespace OMA.R_oeis_a157409_R2_H1_R1

/-- Cubing a power decomposed into its units digit and high part. -/
theorem cubeStep (r z : Nat) (h : 4^(3^r) = 1 + 3^(r+1)*z) :
    4^(3^(r+1)) = 1 + 3^(r+2)*(z + 3^(r+1)*(z^2 + 3^r*z^3)) := by
  rw [Nat.pow_succ 3 r, Nat.pow_mul, h, Nat.pow_succ 3 (r+1), Nat.pow_succ 3 r]
  ring

/-- The nonzero digits other than the units digit lie above position r.
Positions start at zero on the right. -/
theorem powerBlock (r : Nat) :
    4^(3^r) = 1 + 3^(r+1) * (4^(3^r) / 3^(r+1)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have ht := cubeStep r _ ih
    have big : 1 < 3^(r+2) := by
      have h := Nat.pow_pos (n:=r+1) (by decide : 0 < 3)
      rw [Nat.pow_succ]
      omega
    rw [ht, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt big, Nat.zero_add]

/-- Cubing gives the next coefficient without expanding the next power. -/
theorem cubeBlock (r : Nat) :
    let z := 4^(3^r) / 3^(r+1)
    4^(3^(r+1)) / 3^(r+2) = z + 3^(r+1)*(z^2 + 3^r*z^3) := by
  intro z
  apply Nat.mul_left_cancel (Nat.pow_pos (n:=r+2) (by decide : 0 < 3))
  apply Nat.add_left_cancel (n:=1)
  rw [← powerBlock (r+1)]
  exact cubeStep r z (powerBlock r)

theorem blockUnit (r : Nat) : 4^(3^r) / 3^(r+1) % 3 = 1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [cubeBlock]
    have dv : 3 ∣ 3^(r+1) := by rw [Nat.pow_succ']; exact Nat.dvd_mul_right _ _
    have step {z w : Nat} : z + 3^(r+1)*w ≡ z [MOD 3] :=
      Nat.ModEq.of_dvd dv (Nat.add_mul_mod_self_left _ _ _)
    exact Eq.trans step ih

/-- Multiplication by one or more periods fixes the low digits and translates
the next block. The product of two correction terms is zero modulo 3^(2*r+2). -/
theorem translateBlock (a r d : Nat) :
    ∃ t : Nat, 4^(a+3^r*d) = 4^a + 3^(r+1)*t ∧
      t ≡ 4^a * (4^(3^r) / 3^(r+1)) * d [MOD 3^(r+1)] := by
  induction d with
  | zero => exact ⟨0, by simp, by simp [Nat.ModEq]⟩
  | succ d ih =>
    obtain ⟨t,h,ht⟩ := ih
    let z := 4^(3^r) / 3^(r+1)
    have hz : 4^(3^r) = 1 + 3^(r+1)*z := powerBlock r
    refine ⟨t + 4^a*z + 3^(r+1)*(t*z), ?_, ?_⟩
    · rw [Nat.mul_succ, ← Nat.add_assoc, Nat.pow_add _ (a+3^r*d), h, hz]
      ring
    · rw [Nat.mul_succ]
      have e : t + 4^a*z + 3^(r+1)*(t*z) ≡ t + 4^a*z [MOD 3^(r+1)] :=
        Nat.add_mul_mod_self_left _ _ _
      exact e.trans (ht.add_right _)

theorem readDigit {x y r j : Nat} (h : x ≡ y [MOD 3^(r+1)]) (hj : j ≤ r) :
    x / 3^j % 3 = y / 3^j % 3 := by
  have e : x % 3^(j+1) = y % 3^(j+1) :=
    h.of_dvd (Nat.pow_dvd_pow 3 (by omega))
  rw [Nat.pow_succ] at e
  rw [← Nat.mod_mul_right_div_self, e, Nat.mod_mul_right_div_self]

theorem inheritDigit (a r d j : Nat) (hj : j ≤ r) :
    4^(a+3^r*d) / 3^j % 3 = 4^a / 3^j % 3 := by
  obtain ⟨t,h,_⟩ := translateBlock a r d
  rw [h]
  exact readDigit (r:=r) (Nat.add_mul_mod_self_left _ _ _) hj

theorem rotate (a r d : Nat) :
    4^(a+3^r*d) / 3^(r+1) % 3 = (4^a / 3^(r+1) + d) % 3 := by
  obtain ⟨t,h,ht⟩ := translateBlock a r d
  rw [h, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 3))]
  have ha : 4^a ≡ 1 [MOD 3] := by
    simpa only [one_pow] using (show 4 ≡ 1 [MOD 3] by decide).pow a
  have hz : 4^(3^r) / 3^(r+1) ≡ 1 [MOD 3] := blockUnit r
  have step : t ≡ d [MOD 3] := by
    have u := ht.of_dvd (show 3 ∣ 3^(r+1) by rw [Nat.pow_succ']; exact Nat.dvd_mul_right _ _)
    simpa only [Nat.one_mul] using u.trans ((ha.mul hz).mul_right d)
  exact step.add_left _

/-- The coefficient of the entire next block can be computed one level earlier.
In the cubic recurrence the square contributes 3^r and the cube vanishes. -/
theorem previousLevel (r : Nat) (hr : 2 ≤ r) :
    4^(3^r) / 3^(r+1) ≡ 4^(3^(r-1)) / 3^r + 3^r [MOD 3^(r+1)] := by
  cases r with
  | zero => omega
  | succ k =>
    rw [cubeBlock, Nat.add_sub_cancel]
    let z := 4^(3^k) / 3^(k+1)
    have hz : z ≡ 1 [MOD 3] := blockUnit k
    have div : 3 ∣ 3^k := Nat.dvd_trans (show 3 ∣ 3^1 by decide)
      (Nat.pow_dvd_pow 3 (by omega))
    have van : 3^k*z^3 ≡ 0 [MOD 3] :=
      Nat.mod_eq_zero_of_dvd (Nat.dvd_trans div (Nat.dvd_mul_right _ _))
    have one : z^2 + 3^k*z^3 ≡ 1 [MOD 3] := by
      simpa only [one_pow, Nat.add_zero] using (hz.pow 2).add van
    have step := one.mul_left' (3^(k+1))
    rw [Nat.mul_one, ← Nat.pow_succ] at step
    exact step.add_left _

/-- Each of the next r+1 trits is accessible without raising 4 to the lifted
exponent. Only powers with exponents strictly below 3^r are needed if a < 3^r. -/
theorem nextBlock (a r d i : Nat) (hr : 2 ≤ r) (hi : i ≤ r) :
    4^(a+3^r*d) / 3^(r+1+i) % 3 =
      (4^a / 3^(r+1) + 4^a * (4^(3^(r-1)) / 3^r + 3^r) * d) / 3^i % 3 := by
  obtain ⟨t,h,ht⟩ := translateBlock a r d
  rw [h, Nat.pow_add 3 (r+1) i, ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 3))]
  exact readDigit ((ht.trans (((previousLevel r hr).mul_left (4^a)).mul_right d)).add_left _) hi

/-- A fixed four-digit residue suffices to handle the three exceptional parents. -/
theorem stableFour (r : Nat) (hr : 3 ≤ r) :
    4^(3^r) / 3^(r+1) ≡ 16 [MOD 3^4] := by
  induction r, hr using Nat.le_induction with
  | base => decide +kernel
  | succ r hr ih =>
    rw [cubeBlock]
    refine Nat.ModEq.trans ?_ ih
    apply Nat.ModEq.of_dvd (Nat.pow_dvd_pow 3 (show 4 ≤ r+1 by omega))
    exact Nat.add_mul_mod_self_left _ _ _

/-- The positions r+1 through r+4 contain a 2 for the three seeds.
Arbitrary higher exponent digits after three zeros do not affect it. -/
theorem seedGap (a r d b : Nat) (ha : a=0 ∨ a=1 ∨ a=4) (hd : d=1 ∨ d=2)
    (hr : 5 ≤ r) :
    ∃ i : Nat, i ≤ 3 ∧ 4^(a+3^r*d+3^(r+4)*b) / 3^(r+1+i) % 3 = 2 := by
  have check : ∃ i : Nat, i ≤ 3 ∧ 4^a*16*d / 3^i % 3 = 2 := by
    rcases hd with rfl | rfl
    · rcases ha with rfl | rfl | rfl
      · exact ⟨1, by decide⟩
      · exact ⟨3, by decide⟩
      · exact ⟨2, by decide⟩
    · exact ⟨0, by rcases ha with rfl | rfl | rfl <;> decide⟩
  have bound : 4^a < 3^(r+1) :=
    Nat.lt_of_lt_of_le (show 4^a < 3^6 by rcases ha with rfl | rfl | rfl <;> decide)
      (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨i,hi,win⟩ := check
  refine ⟨i,hi,?_⟩
  rw [inheritDigit _ (r+4) b _ (by omega), Nat.pow_add 3 (r+1), ← Nat.div_div_eq_div_mul]
  obtain ⟨t,h,ht⟩ := translateBlock a r d
  rw [h, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 3)),
    Nat.div_eq_of_lt bound, Nat.zero_add]
  have e := ht.of_dvd (Nat.pow_dvd_pow 3 (show 4 ≤ r+1 by omega))
  exact (readDigit (r:=3)
    (e.trans (((stableFour r (by omega)).mul_left (4^a)).mul_right d)) hi).trans win


/-- The first 2 lies at position r+1. Both nonzero choices of d remove it.
Only transfers passing the linear test on the next block need to be considered. -/
def H1 : Prop :=
  ∀ r a d : Nat, 6 ≤ r → a < 3^r → (d = 1 ∨ d = 2) →
    let x := 4^a
    let q := x / 3^(r+1)
    let c := 4^(3^(r-1)) / 3^r + 3^r
    (∀ i : Nat, i ≤ r → x / 3^i % 3 ≠ 2) →
    q % 3 = 2 →
    (∀ i : Nat, i ≤ r → (q + x*c*d) / 3^i % 3 ≠ 2) →
    ∃ j : Nat, 2*r+2 ≤ j ∧ 4^(a+3^r*d) / 3^j % 3 = 2

/-- The first 2 lies strictly above position r+1. Exactly one nonzero d
survives the rotation at r+1, so the lifted exponent is determined by a and r. -/
def H2 : Prop :=
  ∀ r a : Nat, 6 ≤ r → a < 3^r →
    let x := 4^a
    let q := x / 3^(r+1)
    let c := 4^(3^(r-1)) / 3^r + 3^r
    let d := q % 3 + 1
    (∀ i : Nat, i ≤ r → x / 3^i % 3 ≠ 2) →
    q % 3 ≠ 2 →
    (∃ i : Nat, 0 < i ∧ q / 3^i % 3 = 2) →
    (∀ i : Nat, i ≤ r → (q + x*c*d) / 3^i % 3 ≠ 2) →
    ∃ j : Nat, 2*r+2 ≤ j ∧ 4^(a+3^r*d) / 3^j % 3 = 2

/-- Any counterexample descends through deletion of the leading digit. -/
theorem descend (h1 : H1) (h2 : H2) {r a d : Nat}
    (hr : 6 ≤ r) (ha : a < 3^r) (hd : d=1 ∨ d=2)
    (miss : ∀ j : Nat, 4^(a+3^r*d) / 3^j % 3 ≠ 2) :
    ∀ j : Nat, 4^a / 3^j % 3 ≠ 2 := by
  let q := 4^a / 3^(r+1)
  have low (i : Nat) (hi : i ≤ r) : 4^a / 3^i % 3 ≠ 2 := by
    rw [← inheritDigit a r d i hi]
    exact miss _
  have mid (i : Nat) (hi : i ≤ r) :
      (q + 4^a*(4^(3^(r-1)) / 3^r + 3^r)*d) / 3^i % 3 ≠ 2 := by
    unfold q
    rw [← nextBlock a r d i (by omega) hi]
    exact miss _
  intro j hit
  have hj : r < j := Nat.lt_of_not_ge (fun e => low j e hit)
  by_cases first : q % 3 = 2
  · obtain ⟨k,_,v⟩ := h1 r a d hr ha hd low first mid
    exact miss k v
  have late : ∃ i : Nat, 0 < i ∧ q / 3^i % 3 = 2 := by
    obtain ⟨i, ei⟩ := Nat.exists_eq_add_of_le (show r+1 ≤ j by omega)
    rw [ei, Nat.pow_add, ← Nat.div_div_eq_div_mul] at hit
    refine ⟨i,?_,hit⟩
    by_contra h
    rw [show i=0 by omega, Nat.pow_zero, Nat.div_one] at hit
    exact first hit
  have forced : d = q%3 + 1 := by
    have hh := miss (r+1)
    rw [rotate] at hh
    change (q+d)%3 ≠ 2 at hh
    omega
  subst d
  obtain ⟨k,_,v⟩ := h2 r a hr ha low first late mid
  exact miss k v

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- Exponents below 3^6 need only the lowest 22 digits of the power. -/
theorem initial {u : Nat} (hu : u < 729) (miss : ∀ j : Nat, 4^u / 3^j % 3 ≠ 2) :
    u = 0 ∨ u = 1 ∨ u = 4 := by
  have test : ∀ a : Fin 729, (∀ i : Fin 22, 4^a.val / 3^i.val % 3 ≠ 2) →
      a.val = 0 ∨ a.val = 1 ∨ a.val = 4 := by decide +kernel
  exact test ⟨u,hu⟩ (fun i => miss i.val)

theorem splitLeading {u : Nat} (hu : 729 ≤ u) :
    ∃ r a d : Nat, 6 ≤ r ∧ a < 3^r ∧ (d=1 ∨ d=2) ∧ u = a + 3^r*d ∧ a < u := by
  let r := Nat.log 3 u
  have hr : 6 ≤ r := (Nat.le_log_iff_pow_le (by decide : 1 < 3) (by omega : u ≠ 0)).mpr hu
  have pos : 0 < 3^r := Nat.pow_pos (by decide)
  have upper : u < 3^r*3 := by
    rw [← Nat.pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) u
  have lower : 3^r ≤ u := Nat.pow_log_le_self _ (by omega)
  have sm := Nat.mod_lt u pos
  refine ⟨r,u % 3^r,u / 3^r,hr,sm,?_,(Nat.mod_add_div u _).symm,by omega⟩
  have h3 := (Nat.div_lt_iff_lt_mul pos).mpr (show u < 3*3^r by omega)
  have h1 := (Nat.le_div_iff_mul_le pos).mpr (show 1*3^r ≤ u by omega)
  omega

theorem classify (h1 : H1) (h2 : H2) (u : Nat) :
    (∀ j : Nat, 4^u / 3^j % 3 ≠ 2) → u=0 ∨ u=1 ∨ u=4 := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    intro miss
    by_cases small : u < 729
    · exact initial small miss
    obtain ⟨r,a,d,hr,ha,hd,e,lt⟩ := splitLeading (Nat.le_of_not_gt small)
    rw [e] at miss
    have seed := ih a lt (descend h1 h2 hr ha hd miss)
    obtain ⟨i,_,hit⟩ := seedGap a r d 0 seed hd (by omega)
    rw [Nat.mul_zero, Nat.add_zero] at hit
    exact False.elim (miss _ hit)

/-- A witness for the whole power must lie above both blocks if they pass
the two tests. This also proves that the reduction loses no information. -/
theorem aboveBlocks (known : OMA.R_oeis_a157409_R2.H1) (r a d : Nat)
    (hr : 6 ≤ r) (hd : 1 ≤ d)
    (low : ∀ i : Nat, i ≤ r → 4^a / 3^i % 3 ≠ 2)
    (mid : ∀ i : Nat, i ≤ r →
      (4^a / 3^(r+1) + 4^a*(4^(3^(r-1)) / 3^r + 3^r)*d) / 3^i % 3 ≠ 2) :
    ∃ j : Nat, 2*r+2 ≤ j ∧ 4^(a+3^r*d) / 3^j % 3 = 2 := by
  let u := a + 3^r*d
  have large : 729 ≤ u := by
    have hl := Nat.pow_le_pow_right (by decide : 0 < 3) hr
    have hm := Nat.mul_le_mul_left (3^r) hd
    unfold u
    omega
  by_contra no
  have m (j : Nat) : 2^(2*u) / 3^j % 3 ≠ 2 := by
    rw [Nat.pow_mul]
    change 4^(a+3^r*d) / 3^j % 3 ≠ 2
    by_cases hj : j ≤ r
    · rw [inheritDigit a r d j hj]
      exact low j hj
    by_cases big : 2*r+2 ≤ j
    · exact fun hit => no ⟨j,big,hit⟩
    obtain ⟨i,ei⟩ := Nat.exists_eq_add_of_le (show r+1 ≤ j by omega)
    rw [ei, nextBlock a r d i (by omega) (by omega)]
    exact mid i (by omega)
  have := known (2*u) m
  omega

/-- Each proposed transfer is necessary, even though its conclusion asks
for a digit strictly above the two inspected blocks. -/
theorem necessary (known : OMA.R_oeis_a157409_R2.H1) : H1 ∧ H2 := by
  constructor
  · intro r a d hr _ hd
    dsimp only
    intro low _ mid
    exact aboveBlocks known r a d hr (by omega) low mid
  · intro r a hr _
    dsimp only
    intro low _ _ mid
    exact aboveBlocks known r a _ hr (Nat.succ_pos _) low mid

theorem main : H1 → H2 → OMA.R_oeis_a157409_R2.H1 := by
  intro h1 h2 m miss
  have e : m = 2*(m/2) + m%2 := (Nat.div_add_mod _ _).symm
  rcases Nat.mod_two_eq_zero_or_one m with ev | odd
  · have eq : 2^m = 4^(m/2) := by
      conv => lhs; rw [e,ev,Nat.add_zero,Nat.pow_mul]
    rw [eq] at miss
    have h := classify h1 h2 (m/2) miss
    omega
  · have h := miss 0
    rw [Nat.pow_zero, Nat.div_one, e, odd, Nat.pow_succ, Nat.pow_mul] at h
    have p : (2^2)^(m/2) ≡ 1 [MOD 3] := by
      simpa only [one_pow] using (show 2^2 ≡ 1 [MOD 3] by decide).pow (m/2)
    exact False.elim (h (p.mul_right 2))

end OMA.R_oeis_a157409_R2_H1_R1
