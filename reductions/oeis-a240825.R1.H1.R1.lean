import OMAReductions.R_oeis_a240825_R1

-- Credit: @Falcury

/-!
Ratio two. At unit scale the sequence is the classical Q sequence shifted
by one. A failure at a nonprimitive index descends to a smaller scale.
For every scale we compute the first ten blocks, including the slope-two
block. Beyond them it suffices to study a pair of simultaneous increases
at a primitive index. The test only reads the strict prefix.

For i with lag values a,b the two parent contributions are u,v.
The strict prefix bounds force u < i+k-a and v < i+k-b.
Thus an overshoot requires u>b, v>a and a+b<i+k. On these exceptional
prefixes H2 budgets the two positive increases against the slack.
-/

namespace OMA.R_oeis_a240825_R1_H1_R1

open OMA.S_oeis_a240825

private theorem trajectory (k : ℕ) (hk : 0 < k) :
    ∃ f : ℕ → ℕ, (∀ j, j ≤ 2*k → f j = j) ∧
    ∀ j, 2*k < j → 0 < f (j-k) → 0 < f (j-2*k) →
      f j = f (j-f (j-k)) + f (j-f (j-2*k)) := by
  let step : (j : ℕ) → ((t : ℕ) → t < j → ℕ) → ℕ := fun j g =>
    if h : j ≤ 2*k then j else
      let a := g (j-k) (by omega)
      let b := g (j-2*k) (by omega)
      if h' : 0 < a ∧ 0 < b then
        g (j-a) (by omega) + g (j-b) (by omega)
      else 1
  let f := fun j => Nat.strongRecOn (motive := fun _ => ℕ) j step
  have eq (j : ℕ) : f j = step j (fun t _ => f t) := Nat.strongRecOn_eq step j
  refine ⟨f, fun j hj => ?_, fun j hj ha hb => ?_⟩
  · rw [eq j]
    simp only [step, dif_pos hj]
  · rw [eq j]
    simp only [step, dif_neg (not_le.mpr hj), dif_pos (And.intro ha hb)]

/-- Exact profile up to the first block with slope two. -/
theorem first_ten {k i : ℕ} (hk : 0 < k) (f : ℕ → ℕ)
    (base : ∀ j, j ≤ 2*k → f j = j)
    (rec : ∀ j, 2*k < j → j ≤ i →
      f j = f (j-f (j-k)) + f (j-f (j-2*k)))
    (hi : 2*k < i) (last : i ≤ 10*k) :
    f i = if i ≤ 3*k then 3*k else if i ≤ 5*k then i-k else
      if i ≤ 6*k then 5*k else if i ≤ 7*k then i-2*k else
      if i ≤ 9*k then 6*k else 2*i-14*k := by
  have b3 (j) (lo : 2*k < j) (h : j ≤ 3*k) (p : j ≤ i) : f j = 3*k := by
    rw [rec j lo p, base (j-k) (by omega), base (j-2*k) (by omega),
      base (j-(j-k)) (by omega), base (j-(j-2*k)) (by omega)]
    omega
  have b4 (j) (lo : 3*k < j) (h : j ≤ 4*k) (p : j ≤ i) : f j = j-k := by
    rw [rec j (by omega) p, b3 (j-k) (by omega) (by omega) (by omega),
      base (j-2*k) (by omega), base (j-3*k) (by omega), base (j-(j-2*k)) (by omega)]
    omega
  have b5 (j) (lo : 4*k < j) (h : j ≤ 5*k) (p : j ≤ i) : f j = j-k := by
    rw [rec j (by omega) p, b4 (j-k) (by omega) (by omega) (by omega),
      b3 (j-2*k) (by omega) (by omega) (by omega), base (j-(j-k-k)) (by omega), base (j-3*k) (by omega)]
    omega
  have b6 (j) (lo : 5*k < j) (h : j ≤ 6*k) (p : j ≤ i) : f j = 5*k := by
    rw [rec j (by omega) p, b5 (j-k) (by omega) (by omega) (by omega),
      b4 (j-2*k) (by omega) (by omega) (by omega),
      base (j-(j-k-k)) (by omega), b3 (j-(j-2*k-k)) (by omega) (by omega) (by omega)]
    omega
  have b7 (j) (lo : 6*k < j) (h : j ≤ 7*k) (p : j ≤ i) : f j = j-2*k := by
    rw [rec j (by omega) p, b6 (j-k) (by omega) (by omega) (by omega),
      b5 (j-2*k) (by omega) (by omega) (by omega),
      base (j-5*k) (by omega), b3 (j-(j-2*k-k)) (by omega) (by omega) (by omega)]
    omega
  have b8 (j) (lo : 7*k < j) (h : j ≤ 8*k) (p : j ≤ i) : f j = 6*k := by
    rw [rec j (by omega) p, b7 (j-k) (by omega) (by omega) (by omega),
      b6 (j-2*k) (by omega) (by omega) (by omega),
      b3 (j-(j-k-2*k)) (by omega) (by omega) (by omega), b3 (j-5*k) (by omega) (by omega) (by omega)]
    omega
  have b9 (j) (lo : 8*k < j) (h : j ≤ 9*k) (p : j ≤ i) : f j = 6*k := by
    rw [rec j (by omega) p, b8 (j-k) (by omega) (by omega) (by omega),
      b7 (j-2*k) (by omega) (by omega) (by omega),
      b3 (j-6*k) (by omega) (by omega) (by omega), b4 (j-(j-2*k-2*k)) (by omega) (by omega) (by omega)]
    omega
  have b10 (lo : 9*k < i) : f i = 2*i-14*k := by
    rw [rec i hi le_rfl, b9 (i-k) (by omega) (by omega) (by omega),
      b8 (i-2*k) (by omega) (by omega) (by omega),
      b4 (i-6*k) (by omega) (by omega) (by omega)]
    omega
  split_ifs
  · exact b3 i hi (by omega) le_rfl
  · by_cases h : i ≤ 4*k
    · exact b4 i (by omega) h le_rfl
    · exact b5 i (by omega) (by omega) le_rfl
  · exact b6 i (by omega) (by omega) le_rfl
  · exact b7 i (by omega) (by omega) le_rfl
  · by_cases h : i ≤ 8*k
    · exact b8 i (by omega) h le_rfl
    · exact b9 i (by omega) (by omega) le_rfl
  · exact b10 (by omega)

/-- Unconditional existence and safety on the first ten blocks at every scale. -/
theorem safe_start (k : ℕ) (hk : 0 < k) :
    ∃ f : ℕ → ℕ, (∀ j, j ≤ 2*k → f j = j) ∧
    (∀ j, 2*k < j → 0 < f (j-k) → 0 < f (j-2*k) →
      f j = f (j-f (j-k)) + f (j-f (j-2*k))) ∧
    ∀ i, 0 < i → i ≤ 10*k → 0 < f i ∧ f i < i+k := by
  obtain ⟨f,base,rule⟩ := trajectory k hk
  refine ⟨f,base,rule,?_⟩
  intro i
  induction i using Nat.strong_induction_on with
  | h i prev =>
    intro hi last
    by_cases small : i ≤ 2*k
    · rw [base i small]; omega
    have rec' (j) (hj : 2*k < j) (hji : j ≤ i) :
        f j = f (j-f (j-k)) + f (j-f (j-2*k)) :=
      rule j hj (prev (j-k) (by omega) (by omega) (by omega)).1
        (prev (j-2*k) (by omega) (by omega) (by omega)).1
    rw [first_ten hk f base rec' (by omega) last]
    split_ifs <;> omega

-- The dilation idea is from HofstadterMortality.scale_down in the parent.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6ca037177030d42d7386d3ee69854eaf28aa996f/reductions/oeis-a240825.R1.lean#L21-L70 (via LTS Wiki)
/-- For an already constructed smaller trajectory, any compatible finite
prefix has the expected values at all multiples of the dilation. -/
private theorem restrict_prefix {d t k : ℕ} (hd : 0 < d) (hk : 0 < k)
    (f g : ℕ → ℕ)
    (init : ∀ j, j ≤ 2*(d*k) → f j = j)
    (rule : ∀ j, 2*(d*k) < j → j ≤ d*t →
      f j = f (j-f (j-d*k)) + f (j-f (j-2*(d*k))))
    (start : ∀ j, 1 ≤ j → j ≤ 2*k → g j = j)
    (step : ∀ j, 2*k < j → 1 ≤ g (j-k) ∧ g (j-k) < j ∧
      1 ≤ g (j-2*k) ∧ g (j-2*k) < j ∧
      g j = g (j-g (j-k)) + g (j-g (j-2*k)))
    (ht : 2*k < t) : f (d*t) < d*t+d*k := by
  have scale : ∀ u, 0 < u → u ≤ t → f (d*u) = d*g u := by
    intro u
    induction u using Nat.strong_induction_on with
    | h u ih =>
      intro hu hut
      have mul : 2*(d*k) = d*(2*k) := by ring
      by_cases h : u ≤ 2*k
      · rw [init _ (mul.symm ▸ Nat.mul_le_mul_left d h), start u hu h]
      obtain ⟨ha, ha', hb, hb', e⟩ := step u (by omega)
      have late : 2*(d*k) < d*u := by
        rw [mul]
        exact Nat.mul_lt_mul_of_pos_left (by omega) hd
      rw [rule _ late (Nat.mul_le_mul_left d hut), mul, ← Nat.mul_sub_left_distrib,
        ← Nat.mul_sub_left_distrib,
        ih (u-k) (by omega) (by omega) (by omega),
        ih (u-2*k) (by omega) (by omega) (by omega),
        ← Nat.mul_sub_left_distrib, ← Nat.mul_sub_left_distrib,
        ih (u-g (u-k)) (by omega) (by omega) (by omega),
        ih (u-g (u-2*k)) (by omega) (by omega) (by omega),
        e, Nat.mul_add]
  have lt := (step (t+k) (by omega)).2.1
  rw [Nat.add_sub_cancel] at lt
  rw [scale t (by omega) le_rfl, ← Nat.mul_add]
  exact Nat.mul_lt_mul_of_pos_left lt hd

/-- Shifted Hofstadter Q. Its strict diagonal bound is explicit. -/
def H1 : Prop :=
  ∃ q : ℕ → ℕ, q 1 = 1 ∧ q 2 = 1 ∧ (∀ j, 2 ≤ j → 0 < q j ∧ q j < j) ∧
    ∀ j, 3 ≤ j → q j = q (j-q (j-1)) + q (j-q (j-2))

/-- The remaining finite-prefix test at primitive indices. Only simultaneous
increases over the opposite lag can consume the whole slack. -/
def H2 : Prop :=
  ∀ k i : ℕ, 1 < k → 10*k < i → i.Coprime k →
  ∀ f : ℕ → ℕ, (∀ j, 1 ≤ j → j ≤ 2*k → f j = j) →
    (∀ j, 0 < j → j < i → 0 < f j ∧ f j < j+k) →
    (∀ j, 2*k < j → j < i → f j = f (j-f (j-k)) + f (j-f (j-2*k))) →
    let a := f (i-k)
    let b := f (i-2*k)
    let u := f (i-a)
    let v := f (i-b)
    a+b < i+k → b < u → a < v → (u-b) + (v-a) < i+k-(a+b)

theorem main : H1 → H2 → OMA.R_oeis_a240825_R1.H1 := by
  intro one interior k
  induction k using Nat.strong_induction_on with
  | h k smaller =>
    intro hk
    by_cases unit : k = 1
    · subst k
      obtain ⟨q,h1,h2,hb,hq⟩ := one
      have h3 : q 3 = 2 := by rw [hq 3 le_rfl]; norm_num [h1,h2]
      refine ⟨fun j => q (j+1), ?_, ?_⟩
      · intro j hj hj'
        interval_cases j <;> assumption
      · intro j hj
        dsimp only
        have ha := hb (j-1+1) (by omega)
        have hc := hb (j-2*1+1) (by omega)
        refine ⟨by omega,by omega,by omega,by omega,?_⟩
        rw [hq (j+1) (by omega), show j+1-1=j-1+1 by omega, show j+1-2=j-2*1+1 by omega,
          show j+1-q (j-1+1)=j-q (j-1+1)+1 by omega,
          show j+1-q (j-2*1+1)=j-q (j-2*1+1)+1 by omega]
    obtain ⟨f,base,rule,initial⟩ := safe_start k hk
    have safe : ∀ i, 0 < i → 0 < f i ∧ f i < i+k := by
      intro i
      induction i using Nat.strong_induction_on with
      | h i prev =>
        intro hi
        by_cases early : i ≤ 10*k
        · exact initial i hi early
        have rec' (j) (hj : 2*k < j) (hji : j ≤ i) :
            f j = f (j-f (j-k)) + f (j-f (j-2*k)) :=
          rule j hj (prev (j-k) (by omega) (by omega)).1
            (prev (j-2*k) (by omega) (by omega)).1
        have eq := rec' i (by omega) le_rfl
        have ha := prev (i-k) (by omega) (by omega)
        have hb := prev (i-2*k) (by omega) (by omega)
        have hu := prev (i-f (i-k)) (by omega) (by omega)
        have hv := prev (i-f (i-2*k)) (by omega) (by omega)
        refine ⟨by omega, ?_⟩
        by_cases prim : i.Coprime k
        · have crit := interior k i (by omega) (by omega) prim f
            (fun j _ h => base j h) (fun j hj h => prev j h hj)
            (fun j hj h => rec' j hj h.le)
          dsimp only at crit
          by_contra fail
          have := crit (by omega) (by omega) (by omega)
          omega
        let d := i.gcd k
        have hd : 0 < d := Nat.gcd_pos_of_pos_right _ hk
        have hne : 1 < d := by change d ≠ 1 at prim; omega
        have dk : d*(k/d) = k := Nat.mul_div_cancel' (Nat.gcd_dvd_right i k)
        have di : d*(i/d) = i := Nat.mul_div_cancel' (Nat.gcd_dvd_left i k)
        have pos : 0 < k/d := by
          apply Nat.pos_of_ne_zero
          intro he
          rw [he, Nat.mul_zero] at dk
          omega
        obtain ⟨g,init,step⟩ := smaller (k/d) (Nat.div_lt_self hk hne) pos
        have late : 2*(k/d) < i/d := by
          apply (Nat.mul_lt_mul_left hd).mp
          rw [di, Nat.mul_left_comm, dk]
          omega
        have bound := restrict_prefix hd pos f g (by rw [dk]; exact base)
          (by rw [dk, di]; exact rec') init step late
        rwa [di,dk] at bound
    refine ⟨f, fun j _ h => base j h, ?_⟩
    intro j hj
    have a := safe (j-k) (by omega)
    have b := safe (j-2*k) (by omega)
    exact ⟨a.1,by omega,b.1,by omega,rule j hj a.1 b.1⟩

end OMA.R_oeis_a240825_R1_H1_R1
