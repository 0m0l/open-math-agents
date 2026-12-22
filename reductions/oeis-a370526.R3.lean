import OMAStatements.S_oeis_a370526

-- Reduction oeis-a370526.R3 of A370526: b(0)=n, b(1)=k, b(i+2) = remove3 (b(i)+b(i+1)) is eventually periodic.
-- Credit: @sn31122
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- What main proves. By strong induction on x+y over positive coprime 3-free start pairs (x,y), every such
-- orbit is eventually periodic; arbitrary positive starts reduce to these (index 2 onward is 3-free, and a
-- common 3-free factor scales out). A pair is handled if its orbit is bounded by an amortized height drift
-- argument (safe drift), if x = y, or if it merges (shares two consecutive terms) with a 3-free pair of
-- smaller sum. Smaller merges are proved for opposite residues mod 3 and, for equal residues, by reverse
-- two/three-step inverses, forward 3/4/5-step descents, fifteen forward valuation certificates, and mixed
-- forward/inverse shortcuts within twelve steps.
--
-- The hypotheses cover exactly the remaining case: a coprime, unequal, positive pair with equal residues
-- mod 3, no safe drift, and none of the proved descent tests applying, has a smaller merging 3-free pair.
--   H1: that statement when x % 3 = y % 3 = 1.
--   H2: that statement when x % 3 = y % 3 = 2.
-- In both, e i is the 3-adic valuation of b(i)+b(i+1), z = remove3 (x+2y), and the excluded tests are
-- written out in plain arithmetic on b, remove3 and padicValNat.


open OMA.S_oeis_a370526

private theorem pair_shift (n k s t : ℕ)
    (h₀ : b n k s = b n k t)
    (h₁ : b n k (s + 1) = b n k (t + 1)) :
    ∀ j, b n k (s + j) = b n k (t + j) ∧
      b n k (s + j + 1) = b n k (t + j + 1) := by
  intro j
  induction j with
  | zero => simpa using And.intro h₀ h₁
  | succ j ih =>
    constructor
    · simpa [Nat.add_assoc] using ih.2
    · rw [show s + (j + 1) + 1 = (s + j) + 2 by omega,
          show t + (j + 1) + 1 = (t + j) + 2 by omega, b, b, ih.1, ih.2]

private theorem periodic_of_repeat (n k s t : ℕ) (hst : s < t)
    (h₀ : b n k s = b n k t)
    (h₁ : b n k (s + 1) = b n k (t + 1)) :
    ∃ N P : ℕ, 0 < P ∧ ∀ i, N ≤ i → b n k (i + P) = b n k i := by
  refine ⟨s, t - s, by omega, ?_⟩
  intro i hi
  have he := (pair_shift n k s t h₀ h₁ (i - s)).1
  rw [show s + (i - s) = i by omega,
      show t + (i - s) = i + (t - s) by omega] at he
  exact he.symm

private theorem bounded_repeat (n k B : ℕ) (hB : ∀ i, b n k i ≤ B) :
    ∃ s t : ℕ, s < t ∧ b n k s = b n k t ∧
      b n k (s + 1) = b n k (t + 1) := by
  let f : Fin ((B + 1) * (B + 1) + 1) → Fin (B + 1) × Fin (B + 1) :=
    fun i => (⟨b n k i, by have := hB i; omega⟩,
      ⟨b n k (i + 1), by have := hB (i + 1); omega⟩)
  have hn : ¬ Function.Injective f := by
    intro hi
    have hc := Fintype.card_le_of_injective f hi
    simp at hc
  obtain ⟨x, y, hxy, hne⟩ := Function.not_injective_iff.mp hn
  have h₀ : b n k x = b n k y := congrArg (fun z => z.1.val) hxy
  have h₁ : b n k (x + 1) = b n k (y + 1) := congrArg (fun z => z.2.val) hxy
  have hne' : x.val ≠ y.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · exact ⟨x, y, hlt, h₀, h₁⟩
  · exact ⟨y, x, hgt, h₀.symm, h₁.symm⟩

private theorem remove3_mul (m : ℕ) : remove3 m * 3 ^ padicValNat 3 m = m :=
  Nat.div_mul_cancel pow_padicValNat_dvd

private theorem remove3_pos {m : ℕ} (hm : 0 < m) : 0 < remove3 m := by
  have h := remove3_mul m
  by_contra! hn
  have hz : remove3 m = 0 := by omega
  rw [hz, zero_mul] at h
  omega

private theorem remove3_eq_divMaxPow (m : ℕ) : remove3 m = m.divMaxPow 3 := by
  unfold remove3
  calc
    m / 3 ^ padicValNat 3 m =
        (m.divMaxPow 3 * 3 ^ padicValNat 3 m) / 3 ^ padicValNat 3 m :=
      congrArg (fun t => t / 3 ^ padicValNat 3 m)
        (Nat.divMaxPow_mul_pow_padicValNat 3 m).symm
    _ = _ := Nat.mul_div_cancel _ (by positivity)

private theorem b_pair_pos (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    ∀ i, 0 < b n k i ∧ 0 < b n k (i + 1) := by
  intro i
  induction i with
  | zero => exact ⟨hn, hk⟩
  | succ i ih =>
    refine ⟨ih.2, ?_⟩
    change 0 < remove3 (b n k i + b n k (i + 1))
    exact remove3_pos (by have := ih.1; omega)

private theorem b_not_three (n k : ℕ) (hn : 0 < n) (hk : 0 < k)
    (i : ℕ) (hi : 2 ≤ i) : ¬3 ∣ b n k i := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
  change ¬3 ∣ remove3 (b n k j + b n k (j+1))
  rw [remove3_eq_divMaxPow]
  have h := (b_pair_pos n k hn hk j).1
  exact Nat.not_dvd_divMaxPow (by decide) (by omega)

private def exponent (n k i : ℕ) : ℕ :=
  padicValNat 3 (b n k i + b n k (i + 1))

private theorem step_eq (n k i : ℕ) :
    b n k (i + 2) * 3 ^ exponent n k i = b n k i + b n k (i + 1) :=
  remove3_mul _

private theorem exponent_pair_pos (n k : ℕ) (hn : 0 < n) (hk : 0 < k)
    (i : ℕ) (hi : 2 ≤ i) : 0 < exponent n k i ∨ 0 < exponent n k (i+1) := by
  by_contra! h
  have h₀ : exponent n k i = 0 := by omega
  have h₁ : exponent n k (i+1) = 0 := by omega
  have hs₀ := step_eq n k i
  have hs₁ := step_eq n k (i+1)
  simp only [h₀, h₁, pow_zero, mul_one] at hs₀ hs₁
  have ha := Nat.dvd_iff_mod_eq_zero.not.mp (b_not_three n k hn hk i hi)
  have hb := Nat.dvd_iff_mod_eq_zero.not.mp (b_not_three n k hn hk (i+1) (by omega))
  have hc := Nat.dvd_iff_mod_eq_zero.not.mp (b_not_three n k hn hk (i+2) (by omega))
  have hd := Nat.dvd_iff_mod_eq_zero.not.mp (b_not_three n k hn hk (i+3) (by omega))
  have hidx : i+1+2 = i+3 := by omega
  rw [hidx, show i+1+1 = i+2 by omega] at hs₁
  have hm₀ : b n k (i+2) % 3 = (b n k i % 3 + b n k (i+1) % 3) % 3 := by
    rw [hs₀, Nat.add_mod]
  have hm₁ : b n k (i+3) % 3 = (b n k (i+1) % 3 + b n k (i+2) % 3) % 3 := by
    rw [hs₁, Nat.add_mod]
  have ra : b n k i % 3 = 1 ∨ b n k i % 3 = 2 := by omega
  have rb : b n k (i+1) % 3 = 1 ∨ b n k (i+1) % 3 = 2 := by omega
  rcases ra with ra | ra <;> rcases rb with rb | rb <;> rw [ra, rb] at hm₀ <;>
    norm_num at hm₀ <;> rw [rb, hm₀] at hm₁ <;> norm_num at hm₁ <;> omega

private def wedge (n k P i : ℕ) : ℤ :=
  (b n k i : ℤ) * b n k (i+P+1) - (b n k (i+1) : ℤ) * b n k (i+P)

private theorem wedge_step (n k P i : ℕ) (he : exponent n k (i+P) = exponent n k i) :
    wedge n k P i = -(3 : ℤ) ^ exponent n k i * wedge n k P (i+1) := by
  have h₀ : (b n k (i+2) : ℤ) * (3 : ℤ) ^ exponent n k i =
      (b n k i : ℤ) + b n k (i+1) := by exact_mod_cast step_eq n k i
  have h₁ : (b n k (i+P+2) : ℤ) * (3 : ℤ) ^ exponent n k i =
      (b n k (i+P) : ℤ) + b n k (i+P+1) := by
    rw [← he]
    exact_mod_cast step_eq n k (i+P)
  unfold wedge
  rw [show i+1+P+1 = i+P+2 by omega, show i+1+1 = i+2 by omega,
      show i+1+P = i+P+1 by omega]
  linear_combination (b n k (i+1) : ℤ) * h₁ - (b n k (i+P+1) : ℤ) * h₀

private theorem wedge_abs_step (n k P i : ℕ) (he : exponent n k (i+P) = exponent n k i) :
    (wedge n k P i).natAbs = 3 ^ exponent n k i * (wedge n k P (i+1)).natAbs := by
  have h := congrArg Int.natAbs (wedge_step n k P i he)
  simpa [Int.natAbs_mul, Int.natAbs_pow] using h

private theorem wedge_zero (n k P N : ℕ) (hn : 0 < n) (hk : 0 < k)
    (hN : 2 ≤ N) (he : ∀ i, N ≤ i → exponent n k (i+P) = exponent n k i) :
    ∀ i, N ≤ i → wedge n k P i = 0 := by
  have aux : ∀ m i, N ≤ i → (wedge n k P i).natAbs = m → m = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro i hi hm
      by_contra hne
      have h₀ := wedge_abs_step n k P i (he i hi)
      have h₁ := wedge_abs_step n k P (i+1) (he (i+1) (by omega))
      rw [h₁, hm, ← mul_assoc] at h₀
      have hfactor : 3 ≤ 3 ^ exponent n k i * 3 ^ exponent n k (i+1) := by
        rcases exponent_pair_pos n k hn hk i (by omega) with hp | hp
        · have ha : 3 ≤ 3 ^ exponent n k i := by
            simpa using Nat.pow_le_pow_right (n := 3) (by decide) (show 1 ≤ exponent n k i by omega)
          have hb : 1 ≤ 3 ^ exponent n k (i+1) := Nat.succ_le_iff.mpr (Nat.pow_pos (by decide))
          simpa using Nat.mul_le_mul ha hb
        · have ha : 1 ≤ 3 ^ exponent n k i := Nat.succ_le_iff.mpr (Nat.pow_pos (by decide))
          have hb : 3 ≤ 3 ^ exponent n k (i+1) := by
            simpa using Nat.pow_le_pow_right (n := 3) (by decide) (show 1 ≤ exponent n k (i+1) by omega)
          simpa using Nat.mul_le_mul ha hb
      have hsmall : 3 * (wedge n k P (i+1+1)).natAbs ≤ m := by
        rw [h₀]
        exact Nat.mul_le_mul_right _ hfactor
      have hpos : 0 < (wedge n k P (i+1+1)).natAbs := by
        by_contra! h
        have hz : (wedge n k P (i+1+1)).natAbs = 0 := by omega
        rw [hz, mul_zero] at h₀
        contradiction
      have hz := ih _ (by omega) (i+1+1) (by omega) rfl
      omega
  intro i hi
  exact Int.natAbs_eq_zero.mp (aux _ i hi rfl)

private theorem gcd_step (n k i : ℕ) (h : ¬3 ∣ b n k (i+1)) :
    Nat.gcd (b n k i) (b n k (i+1)) = Nat.gcd (b n k (i+1)) (b n k (i+2)) := by
  have hcp : Nat.Coprime (3 ^ exponent n k i) (b n k (i+1)) :=
    (Nat.prime_three.coprime_pow_of_not_dvd h).symm
  calc
    Nat.gcd (b n k i) (b n k (i+1)) =
        Nat.gcd (b n k i + b n k (i+1)) (b n k (i+1)) :=
      (Nat.gcd_add_self_left (b n k (i+1)) (b n k i)).symm
    _ = Nat.gcd (b n k (i+2) * 3 ^ exponent n k i) (b n k (i+1)) := by
      rw [step_eq]
    _ = Nat.gcd (b n k (i+2)) (b n k (i+1)) := Nat.Coprime.gcd_mul_right_cancel _ hcp
    _ = _ := Nat.gcd_comm _ _

private theorem gcd_shift (n k i : ℕ) (hn : 0 < n) (hk : 0 < k) (hi : 1 ≤ i) :
    ∀ P, Nat.gcd (b n k i) (b n k (i+1)) = Nat.gcd (b n k (i+P)) (b n k (i+P+1)) := by
  intro P
  induction P with
  | zero => simp
  | succ P ih =>
    exact ih.trans (gcd_step n k (i+P) (b_not_three n k hn hk _ (by omega)))

private theorem pair_eq_of_wedge_zero (n k i P : ℕ) (hn : 0 < n) (hk : 0 < k)
    (hi : 1 ≤ i) (hw : wedge n k P i = 0) : b n k i = b n k (i+P) := by
  unfold wedge at hw
  have hcross : b n k i * b n k (i+P+1) = b n k (i+1) * b n k (i+P) := by
    exact_mod_cast sub_eq_zero.mp hw
  have hg := gcd_shift n k i hn hk hi P
  have hgp : 0 < Nat.gcd (b n k i) (b n k (i+1)) :=
    Nat.gcd_pos_of_pos_left _ (b_pair_pos n k hn hk i).1
  have hmul :
      b n k i * Nat.gcd (b n k i) (b n k (i+1)) =
      b n k (i+P) * Nat.gcd (b n k i) (b n k (i+1)) := by
    calc
      b n k i * Nat.gcd (b n k i) (b n k (i+1)) =
          b n k i * Nat.gcd (b n k (i+P)) (b n k (i+P+1)) := by rw [hg]
      _ = Nat.gcd (b n k i * b n k (i+P)) (b n k i * b n k (i+P+1)) :=
        (Nat.gcd_mul_left _ _ _).symm
      _ = Nat.gcd (b n k i * b n k (i+P)) (b n k (i+1) * b n k (i+P)) := by rw [hcross]
      _ = Nat.gcd (b n k i) (b n k (i+1)) * b n k (i+P) := Nat.gcd_mul_right _ _ _
      _ = _ := Nat.mul_comm _ _
  exact Nat.mul_right_cancel hgp hmul

private theorem periodic_of_periodic_exponent (n k N P : ℕ) (hn : 0 < n) (hk : 0 < k)
    (hN : 2 ≤ N) (hP : 0 < P) (he : ∀ i, N ≤ i → exponent n k (i+P) = exponent n k i) :
    ∃ N P : ℕ, 0 < P ∧ ∀ i, N ≤ i → b n k (i + P) = b n k i := by
  refine ⟨N, P, hP, fun i hi => ?_⟩
  exact (pair_eq_of_wedge_zero n k i P hn hk (by omega) (wedge_zero n k P N hn hk hN he i hi)).symm


private theorem exponent_not_fixed_mod (L : ℕ) (hL : 0 < L) :
    ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ ¬3 ∣ y ∧ ¬3 ∣ z ∧
      y % 3^L = z % 3^L ∧ exponent 1 y 0 ≠ exponent 1 z 0 := by
  let a := 3^L
  let y := a-1
  let z := y+a*2
  have ha : 1 < a := Nat.one_lt_pow (by omega) (by decide)
  have hy : 1+y = a := by dsimp [y]; omega
  have hz : 1+z = 3^(L+1) := by
    rw [pow_succ]
    change 1 + (y + a * 2) = a * 3
    omega
  have hd : 3 ∣ a := by
    simpa [a] using Nat.pow_dvd_pow 3 (show 1 ≤ L by omega)
  have hd' : 3 ∣ 3^(L+1) := by
    simp [pow_succ]
  have hy3 : ¬3 ∣ y := by
    intro h
    have hh : 3 ∣ 1 := (Nat.dvd_add_iff_left h).mpr (hy ▸ hd)
    norm_num at hh
  have hz3 : ¬3 ∣ z := by
    intro h
    have hh : 3 ∣ 1 := (Nat.dvd_add_iff_left h).mpr (hz ▸ hd')
    norm_num at hh
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have he : exponent 1 y 0 = L := by
    change padicValNat 3 (1+y) = L
    rw [hy]
    exact padicValNat.prime_pow L
  have he' : exponent 1 z 0 = L+1 := by
    change padicValNat 3 (1+z) = L+1
    rw [hz, padicValNat.prime_pow]
  refine ⟨y,z,by dsimp [y]; omega,by dsimp [z,y]; omega,hy3,hz3,?_,by omega⟩
  exact (Nat.add_mul_mod_self_left y a 2).symm

private def good (x y : ℕ) : Prop :=
  ∃ N P : ℕ, 0 < P ∧ ∀ i, N ≤ i → b x y (i+P) = b x y i

private def merge (x y u v : ℕ) : Prop :=
  ∃ s t : ℕ, b x y s = b u v t ∧ b x y (s+1) = b u v (t+1)

private theorem pair_shift_cross (x y u v s t : ℕ)
    (h₀ : b x y s = b u v t)
    (h₁ : b x y (s+1) = b u v (t+1)) :
    ∀ j, b x y (s+j) = b u v (t+j) ∧
      b x y (s+j+1) = b u v (t+j+1) := by
  intro j
  induction j with
  | zero => simpa using And.intro h₀ h₁
  | succ j ih =>
    constructor
    · simpa [Nat.add_assoc] using ih.2
    · rw [show s + (j+1) + 1 = (s+j)+2 by omega,
          show t + (j+1) + 1 = (t+j)+2 by omega, b, b, ih.1, ih.2]

private theorem good_of_merge {x y u v : ℕ} (hm : merge x y u v)
    (hg : good u v) : good x y := by
  obtain ⟨s,t,h₀,h₁⟩ := hm
  obtain ⟨N,P,hP,h⟩ := hg
  refine ⟨s+N,P,hP,?_⟩
  intro i hi
  have ha := (pair_shift_cross x y u v s t h₀ h₁ (i-s)).1
  have hb := (pair_shift_cross x y u v s t h₀ h₁ (i-s+P)).1
  rw [show s+(i-s) = i by omega] at ha
  rw [show s+(i-s+P) = i+P by omega,
      show t+(i-s+P) = t+(i-s)+P by omega] at hb
  exact hb.trans ((h _ (by omega)).trans ha.symm)

private theorem good_diagonal (x : ℕ) (hx : 0 < x) (h3 : ¬3 ∣ x) :
    good x x := by
  have h2 : ¬3 ∣ 2*x := by
    intro hd
    rcases Nat.prime_three.dvd_mul.mp hd with h | h
    · norm_num at h
    · exact h3 h
  have r2 : remove3 (2*x) = 2*x := by
    simp [remove3, padicValNat.eq_zero_of_not_dvd h2]
  have r3 : remove3 (3*x) = x := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hv : padicValNat 3 (3*x) = 1 := by
      rw [padicValNat.mul (by decide) (by omega), padicValNat.eq_zero_of_not_dvd h3]
      norm_num [show padicValNat 3 3 = 1 from by simp]
    unfold remove3
    rw [hv, pow_one, Nat.mul_comm, Nat.mul_div_cancel _ (by decide)]
  have hb2 : b x x 2 = 2*x := by
    change remove3 (x+x) = 2*x
    rw [show x+x=2*x by omega, r2]
  have hb3 : b x x 3 = x := by
    change remove3 (x + b x x 2) = x
    rw [hb2, show x+2*x=3*x by omega, r3]
  have hb4 : b x x 4 = x := by
    change remove3 (b x x 2 + b x x 3) = x
    rw [hb2,hb3,show 2*x+x=3*x by omega,r3]
  exact periodic_of_repeat x x 0 3 (by decide) hb3.symm hb4.symm

private theorem remove3_nondiv {m : ℕ} (hm : 0 < m) : ¬3 ∣ remove3 m := by
  rw [remove3_eq_divMaxPow]
  exact Nat.not_dvd_divMaxPow (by decide) (by omega)

private theorem remove3_eq_self {m : ℕ} (h : ¬3 ∣ m) : remove3 m = m := by
  simp [remove3, padicValNat.eq_zero_of_not_dvd h]

private theorem remove3_three_bound {m : ℕ} (hm : 0 < m) (h : 3 ∣ m) :
    3 * remove3 m ≤ m := by
  have he : 0 < padicValNat 3 m := by
    by_contra! hz
    have hv : padicValNat 3 m = 0 := by omega
    have hr : remove3 m = m := by simp [remove3,hv]
    exact remove3_nondiv hm (hr.symm ▸ h)
  have hp : 3 ≤ 3 ^ padicValNat 3 m := by
    simpa using Nat.pow_le_pow_right (n:=3) (by decide) (show 1 ≤ padicValNat 3 m by omega)
  calc
    3 * remove3 m ≤ 3 ^ padicValNat 3 m * remove3 m := Nat.mul_le_mul_right _ hp
    _ = m := by rw [Nat.mul_comm, remove3_mul]

private theorem merge_step (x y : ℕ) :
    merge x y y (remove3 (x+y)) :=
  ⟨1,0,rfl,rfl⟩

private theorem merge_symm {x y u v : ℕ} (h : merge x y u v) :
    merge u v x y := by
  obtain ⟨s,t,h₀,h₁⟩ := h
  exact ⟨t,s,h₀.symm,h₁.symm⟩

private def smallerMerge (x y : ℕ) : Prop :=
  ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ ¬3 ∣ u ∧ ¬3 ∣ v ∧
    u+v < x+y ∧ merge x y u v

private theorem smaller_of_opposite (x y : ℕ) (hx : 0 < x) (hy : 0 < y)
    (hx3 : ¬3 ∣ x) (hy3 : ¬3 ∣ y) (hs : x%3 ≠ y%3) :
    smallerMerge x y := by
  have hxm := Nat.dvd_iff_mod_eq_zero.not.mp hx3
  have hym := Nat.dvd_iff_mod_eq_zero.not.mp hy3
  by_cases hxy : x < y
  · have hsub : ¬3 ∣ y-x := by
      intro hd
      have hh := Nat.mod_eq_zero_of_dvd hd
      have ha : y = x+(y-x) := by omega
      have hmod : y%3 = (x%3+(y-x)%3)%3 := by
        conv_lhs => rw [ha]
        exact Nat.add_mod _ _ _
      rw [hh, add_zero, Nat.mod_mod] at hmod
      exact hs hmod.symm
    refine ⟨y-x,x,by omega,hx,hsub,hx3,by omega,?_⟩
    apply merge_symm
    have hm := merge_step (y-x) x
    rw [show y-x+x=y by omega, remove3_eq_self hy3] at hm
    exact hm
  · have hd : 3 ∣ x+y := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
      omega
    have hb := remove3_three_bound (show 0<x+y by omega) hd
    exact ⟨y,remove3 (x+y),hy,remove3_pos (by omega),hy3,
      remove3_nondiv (by omega),by omega,merge_step x y⟩

private theorem merge_trans {x y u v a c : ℕ} (h₁ : merge x y u v)
    (h₂ : merge u v a c) : merge x y a c := by
  obtain ⟨s,t,hs,ht⟩ := h₁
  obtain ⟨r,q,hr,hq⟩ := h₂
  let m := max t r
  have ht' : t+(m-t)=m := by dsimp [m]; omega
  have hr' : r+(m-r)=m := by dsimp [m]; omega
  have hfirst := pair_shift_cross x y u v s t hs ht (m-t)
  have hsecond := pair_shift_cross u v a c r q hr hq (m-r)
  rw [ht'] at hfirst
  rw [hr'] at hsecond
  exact ⟨s+(m-t),q+(m-r),hfirst.1.trans hsecond.1,hfirst.2.trans hsecond.2⟩

private theorem remove3_pow_mul (e y : ℕ) (hy : 0 < y) (hy3 : ¬3 ∣ y) :
    remove3 (3^e*y) = y := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hp : 3^e ≠ 0 := by positivity
  have he : padicValNat 3 (3^e*y) = e := by
    rw [padicValNat.mul hp (by omega), padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd hy3, add_zero]
  unfold remove3
  rw [he, Nat.mul_comm, Nat.mul_div_cancel _ (by positivity)]

private theorem reverse_two_exact (x y e : ℕ) (_hx : 0 < x) (hy : 0 < y)
    (hx3 : ¬3 ∣ x) (hy3 : ¬3 ∣ y) (he : 0 < e)
    (hlo : 3^e*y < 2*x) (hhi : x < 3^e*y) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ ¬3 ∣ u ∧ ¬3 ∣ v ∧
      u+v = x ∧ merge x y u v := by
  let u := 3^e*y-x
  have hu : 0 < u := by dsimp [u]; omega
  have hux : u < x := by dsimp [u]; omega
  have hd : 3 ∣ 3^e*y := by
    apply dvd_mul_of_dvd_left
    simpa using Nat.pow_dvd_pow 3 (show 1 ≤ e by omega)
  have hsum : u+x=3^e*y := by dsimp [u]; omega
  have hsum3 : 3 ∣ u+x := hsum.symm ▸ hd
  have hu3 : ¬3 ∣ u := fun h => hx3 ((Nat.dvd_add_iff_right h).mpr hsum3)
  have hres : u%3 ≠ x%3 := by
    intro heq
    have hu0 := Nat.dvd_iff_mod_eq_zero.not.mp hu3
    have hx0 := Nat.dvd_iff_mod_eq_zero.not.mp hx3
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, heq] at hsum3
    omega
  have hu' : ¬3 ∣ x-u := by
    intro h
    have hmod : (x-u)%3=0 := Nat.mod_eq_zero_of_dvd h
    have hsum' : u+(x-u)=x := by omega
    have hmod' : (u+(x-u))%3 = u%3 := by
      rw [Nat.add_mod,hmod,add_zero,Nat.mod_mod]
    rw [hsum'] at hmod'
    exact hres hmod'.symm
  have hm₁ : merge u x x y := by
    have hm := merge_step u x
    rw [hsum, remove3_pow_mul e y hy hy3] at hm
    exact hm
  have hm₂ : merge (x-u) u u x := by
    have hm := merge_step (x-u) u
    rw [show x-u+u=x by omega,remove3_eq_self hx3] at hm
    exact hm
  exact ⟨x-u,u,by omega,hu,hu',hu3,by omega,merge_symm (merge_trans hm₂ hm₁)⟩

private theorem smaller_of_reverse_two (x y e : ℕ) (hx : 0 < x) (hy : 0 < y)
    (hx3 : ¬3 ∣ x) (hy3 : ¬3 ∣ y) (he : 0 < e)
    (hlo : 3^e*y < 2*x) (hhi : x < 3^e*y) : smallerMerge x y := by
  obtain ⟨u,v,hu,hv,hu3,hv3,hs,hm⟩ := reverse_two_exact x y e hx hy hx3 hy3 he hlo hhi
  exact ⟨u,v,hu,hv,hu3,hv3,by omega,hm⟩

private theorem no_adjacent_smaller (x y : ℕ) (_hx : 0 < x) (hy : x < y)
    (hx3 : ¬3 ∣ x) (hy3 : ¬3 ∣ y) (hs : x%3=y%3) :
    (x+y < y+remove3 (x+y)) ∧
    (∀ u v : ℕ, 0 < u → ¬3 ∣ u → v=x → remove3 (u+v)=y →
      x+y ≤ u+v) := by
  have hsum3 : ¬3 ∣ x+y := by
    intro hd
    have hx0 := Nat.dvd_iff_mod_eq_zero.not.mp hx3
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,← hs] at hd
    omega
  constructor
  · rw [remove3_eq_self hsum3]
    omega
  · intro u v hu hu3 hv hr
    subst v
    have hp := remove3_mul (u+x)
    rw [hr] at hp
    by_cases hz : padicValNat 3 (u+x)=0
    · simp [hz] at hp
      have hmod := Nat.add_mod u x 3
      rw [← hp, ← hs] at hmod
      have hu0 := Nat.dvd_iff_mod_eq_zero.not.mp hu3
      omega
    · have hpow : 3 ≤ 3^padicValNat 3 (u+x) := by
        simpa using Nat.pow_le_pow_right (n:=3) (by decide)
          (show 1 ≤ padicValNat 3 (u+x) by omega)
      have hh := Nat.mul_le_mul_left y hpow
      rw [hp] at hh
      omega

private theorem remove3_nine_bound {m : ℕ} (hm : 0 < m) (h : 9 ∣ m) :
    9 * remove3 m ≤ m := by
  have he : 2 ≤ padicValNat 3 m :=
    (Nat.pow_dvd_iff_le_padicValNat (by decide : 3 ≠ 1) (by omega : m ≠ 0)).mp h
  have hp : 9 ≤ 3 ^ padicValNat 3 m := by
    simpa using Nat.pow_le_pow_right (n:=3) (by decide) he
  calc
    9 * remove3 m ≤ 3 ^ padicValNat 3 m * remove3 m := Nat.mul_le_mul_right _ hp
    _ = m := by rw [Nat.mul_comm, remove3_mul]

private theorem remove3_twentyseven_bound {m : ℕ} (hm : 0 < m) (h : 27 ∣ m) :
    27 * remove3 m ≤ m := by
  have he : 3 ≤ padicValNat 3 m :=
    (Nat.pow_dvd_iff_le_padicValNat (by decide : 3 ≠ 1) (by omega : m ≠ 0)).mp h
  have hp : 27 ≤ 3 ^ padicValNat 3 m := by
    simpa using Nat.pow_le_pow_right (n:=3) (by decide) he
  calc
    27 * remove3 m ≤ 3 ^ padicValNat 3 m * remove3 m := Nat.mul_le_mul_right _ hp
    _ = m := by rw [Nat.mul_comm, remove3_mul]

private theorem smaller_of_forward_three (x y : ℕ) (hx : 0 < x) (hy : 0 < y)
    (hx3 : ¬3 ∣ x) (hy3 : ¬3 ∣ y) (hs : x%3=y%3)
    (hdiv : 3 ∣ x+y+remove3 (x+2*y))
    (hsmall : y < x ∨ 9 ∣ x+2*y ∨ 9 ∣ x+y+remove3 (x+2*y)) :
    smallerMerge x y := by
  let z := remove3 (x+2*y)
  let w := remove3 (x+y+z)
  have hn := Nat.dvd_iff_mod_eq_zero.not.mp hx3
  have hsum3 : ¬3 ∣ x+y := by
    intro hd
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,← hs] at hd
    omega
  have hdiv2 : 3 ∣ x+2*y := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mul_mod,← hs]
    omega
  have hz : 0 < z := remove3_pos (by omega)
  have hw : 0 < w := remove3_pos (by omega)
  have hz3 : ¬3 ∣ z := remove3_nondiv (by omega)
  have hw3 : ¬3 ∣ w := remove3_nondiv (by omega)
  have hzle : 3*z ≤ x+2*y := remove3_three_bound (by omega) hdiv2
  have hwle : 3*w ≤ x+y+z := remove3_three_bound (by omega) hdiv
  have hlt : z+w < x+y := by
    rcases hsmall with h | h
    · omega
    · rcases h with h | h
      · have h9 : 9*z ≤ x+2*y := remove3_nine_bound (by omega) h
        omega
      · have h9 : 9*w ≤ x+y+z := remove3_nine_bound (by omega) h
        omega
  have hm₁ : merge x y y (x+y) := by
    simpa only [remove3_eq_self hsum3] using merge_step x y
  have hm₂ : merge y (x+y) (x+y) z := by
    have hm := merge_step y (x+y)
    rw [show y+(x+y)=x+2*y by omega] at hm
    exact hm
  have hm₃ : merge (x+y) z z w := merge_step _ _
  exact ⟨z,w,hz,hw,hz3,hw3,hlt,merge_trans (merge_trans hm₁ hm₂) hm₃⟩

private theorem smaller_of_forward_four (x y : ℕ) (hx : 0 < x) (hy : 0 < y)
    (hx3 : ¬3 ∣ x) (_hy3 : ¬3 ∣ y) (hs : x%3=y%3)
    (hdiv : 3 ∣ x+y+remove3 (x+2*y))
    (hdiv' : 3 ∣ remove3 (x+2*y)+remove3 (x+y+remove3 (x+2*y))) :
    smallerMerge x y := by
  let s := x+y
  let z := remove3 (x+2*y)
  let w := remove3 (s+z)
  let r := remove3 (z+w)
  have hn := Nat.dvd_iff_mod_eq_zero.not.mp hx3
  have hs3 : ¬3∣s := by
    change ¬3∣x+y
    intro hd
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,← hs] at hd
    omega
  have hzdiv : 3∣x+2*y := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mul_mod,← hs]
    omega
  have hz : 0<z := remove3_pos (by omega)
  have hw : 0<w := remove3_pos (by omega)
  have hr : 0<r := remove3_pos (by omega)
  have hw3 : ¬3∣w := remove3_nondiv (by omega)
  have hr3 : ¬3∣r := remove3_nondiv (by omega)
  have hzl : 3*z ≤ x+2*y := remove3_three_bound (by omega) hzdiv
  have hwl : 3*w ≤ s+z := remove3_three_bound (by omega) hdiv
  have hrl : 3*r ≤ z+w := remove3_three_bound (by omega) hdiv'
  have hlt : w+r < x+y := by dsimp [s] at *; omega
  have hm₁ : merge x y y s := by
    have hm := merge_step x y
    change merge x y y (remove3 s) at hm
    rw [remove3_eq_self hs3] at hm
    exact hm
  have hm₂ : merge y s s z := by
    have hm := merge_step y s
    rw [show y+s=x+2*y by dsimp [s]; omega] at hm
    exact hm
  have hm₃ : merge s z z w := merge_step _ _
  have hm₄ : merge z w w r := merge_step _ _
  exact ⟨w,r,hw,hr,hw3,hr3,hlt,
    merge_trans (merge_trans (merge_trans hm₁ hm₂) hm₃) hm₄⟩

private theorem reverse_three_exact (x y e : ℕ) (hx : 0 < x) (hy : 0 < y)
    (hx3 : ¬3 ∣ x) (hy3 : ¬3 ∣ y) (he : 0 < e)
    (hlo : 5*x < 2*(3^e*y)) (hhi : 3^e*y < 4*x)
    : ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ ¬3 ∣ u ∧ ¬3 ∣ v ∧
      u+v = 3^e*y-x ∧ merge x y u v := by
  let q := 3^e*y
  let u := q-x
  let v := 3*x-u
  have hq : 3∣q := by
    apply dvd_mul_of_dvd_left
    simpa using Nat.pow_dvd_pow 3 (show 1≤e by omega)
  change 5*x < 2*q at hlo
  change q < 4*x at hhi
  have hu : 0<u := by dsimp [u]; omega
  have hv : 0<v := by dsimp [v,u]; omega
  have huv : v<u := by dsimp [v,u]; omega
  have hux : u+x=q := by dsimp [u]; omega
  have hvu : v+u=3*x := by dsimp [v,u]; omega
  have hu3 : ¬3∣u := fun h => hx3 ((Nat.dvd_add_iff_right h).mpr (hux.symm ▸ hq))
  have hv3 : ¬3∣v := by
    intro hd
    apply hu3
    apply (Nat.dvd_add_iff_right hd).mpr
    rw [hvu]
    exact dvd_mul_right _ _
  have hdiff : ¬3∣u-v := by
    intro hd
    have hmod := Nat.mod_eq_zero_of_dvd hd
    have huv' : (v+(u-v))%3=v%3 := by
      rw [Nat.add_mod,hmod,add_zero,Nat.mod_mod]
    rw [show v+(u-v)=u by omega] at huv'
    have h3 : (v+u)%3=0 := by rw [hvu]; omega
    rw [Nat.add_mod,huv'] at h3
    have hnon := Nat.dvd_iff_mod_eq_zero.not.mp hv3
    omega
  have hm₁ : merge u x x y := by
    have hm := merge_step u x
    rw [hux,show q=3^e*y from rfl,remove3_pow_mul e y hy hy3] at hm
    exact hm
  have hm₂ : merge v u u x := by
    have hm := merge_step v u
    rw [hvu] at hm
    have hr : remove3 (3*x)=x := by
      simpa only [pow_one] using remove3_pow_mul 1 x hx hx3
    rw [hr] at hm
    exact hm
  have hm₃ : merge (u-v) v v u := by
    have hm := merge_step (u-v) v
    rw [show u-v+v=u by omega, remove3_eq_self hu3] at hm
    exact hm
  have hlt : u-v+v=3^e*y-x := by dsimp [u,q]; omega
  exact ⟨u-v,v,by omega,hv,hdiff,hv3,hlt,
    merge_symm (merge_trans (merge_trans hm₃ hm₂) hm₁)⟩

private theorem smaller_of_reverse_three (x y e : ℕ) (hx : 0 < x) (hy : 0 < y)
    (hx3 : ¬3 ∣ x) (hy3 : ¬3 ∣ y) (he : 0 < e)
    (hlo : 5*x < 2*(3^e*y)) (hhi : 3^e*y < 4*x)
    (hsmall : 3^e*y < 2*x+y) : smallerMerge x y := by
  obtain ⟨u,v,hu,hv,hu3,hv3,hs,hm⟩ := reverse_three_exact x y e hx hy hx3 hy3 he hlo hhi
  exact ⟨u,v,hu,hv,hu3,hv3,by omega,hm⟩

private theorem smaller_of_forward_five (x y : ℕ) (hx : 0 < x) (hy : 0 < y)
    (hx3 : ¬3 ∣ x) (hy3 : ¬3 ∣ y) (hs : x%3=y%3)
    (hnext : ¬3 ∣ x+y+remove3 (x+2*y))
    (hlast : 3 ∣ x+y+remove3 (x+2*y)+remove3 (x+y+2*remove3 (x+2*y)))
    (hsmall : 11*remove3 (x+2*y) < 2*(x+y) ∨ 9 ∣ x+y+2*remove3 (x+2*y) ∨
      (9 ∣ x+y+remove3 (x+2*y)+remove3 (x+y+2*remove3 (x+2*y)) ∧
        23*remove3 (x+2*y) < 14*(x+y)) ∨
      27 ∣ x+y+remove3 (x+2*y)+remove3 (x+y+2*remove3 (x+2*y))) :
    smallerMerge x y := by
  let s := x+y
  let z := remove3 (x+2*y)
  let p := s+z
  let w := remove3 (s+2*z)
  let r := remove3 (p+w)
  have hsum3 : ¬3 ∣ s := by
    intro hd
    have hn := Nat.dvd_iff_mod_eq_zero.not.mp hx3
    change 3∣x+y at hd
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,← hs] at hd
    omega
  have hz : 0<z := remove3_pos (by omega)
  have hz3 : ¬3∣z := remove3_nondiv (by omega)
  have hp : 0<p := by dsimp [p,s]; omega
  have hp3 : ¬3∣p := hnext
  have hw : 0<w := remove3_pos (by omega)
  have hr : 0<r := remove3_pos (by omega)
  have hw3 : ¬3∣w := remove3_nondiv (by omega)
  have hr3 : ¬3∣r := remove3_nondiv (by omega)
  have hdiv : 3∣s+2*z := by
    have ha := Nat.dvd_iff_mod_eq_zero.not.mp hsum3
    have hb := Nat.dvd_iff_mod_eq_zero.not.mp hz3
    have hc := Nat.dvd_iff_mod_eq_zero.not.mp hp3
    change (s+z)%3 ≠ 0 at hc
    rw [Nat.add_mod] at hc
    have ra : s%3=1 ∨ s%3=2 := by omega
    have rb : z%3=1 ∨ z%3=2 := by omega
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mul_mod]
    rcases ra with ra | ra <;> rcases rb with rb | rb <;> rw [ra,rb] at hc <;> norm_num at hc <;> rw [ra,rb]
  have hzdiv : 3∣x+2*y := by
    have hn := Nat.dvd_iff_mod_eq_zero.not.mp hx3
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mul_mod,← hs]
    omega
  have hzl : 3*z ≤ x+2*y := remove3_three_bound (by omega) hzdiv
  have hwl : 3*w ≤ s+2*z := remove3_three_bound (by omega) hdiv
  have hrl : 3*r ≤ p+w := remove3_three_bound (by omega) hlast
  have hlt : w+r < x+y := by
    rcases hsmall with h | h | h | h
    · change 11*z < 2*s at h
      dsimp [s,p] at *
      omega
    · have hwl9 : 9*w ≤ s+2*z := remove3_nine_bound (by omega) h
      dsimp [s,p] at *
      omega
    · have hr9 : 9*r ≤ p+w := remove3_nine_bound (by omega) h.1
      have h' : 23*z < 14*s := h.2
      dsimp [s,p] at *
      omega
    · have hr27 : 27*r ≤ p+w := remove3_twentyseven_bound (by omega) h
      dsimp [s,p] at *
      omega
  have hm₁ : merge x y y s := by
    have hm := merge_step x y
    change merge x y y (remove3 s) at hm
    rw [remove3_eq_self hsum3] at hm
    exact hm
  have hm₂ : merge y s s z := by
    have hm := merge_step y s
    rw [show y+s=x+2*y by dsimp [s]; omega] at hm
    exact hm
  have hm₃ : merge s z z p := by
    have hm := merge_step s z
    change merge s z z (remove3 p) at hm
    rw [remove3_eq_self hp3] at hm
    exact hm
  have hm₄ : merge z p p w := by
    have hm := merge_step z p
    rw [show z+p=s+2*z by dsimp [p]; omega] at hm
    exact hm
  have hm₅ : merge p w w r := merge_step _ _
  exact ⟨w,r,hw,hr,hw3,hr3,hlt,
    merge_trans (merge_trans (merge_trans (merge_trans hm₁ hm₂) hm₃) hm₄) hm₅⟩


private theorem forward_smaller_at (x y i : ℕ) (hx : 0 < x) (hy : 0 < y)
    (hi : 2 ≤ i) (hs : b x y i + b x y (i+1) < x+y) : smallerMerge x y :=
  ⟨b x y i,b x y (i+1),(b_pair_pos x y hx hy i).1,(b_pair_pos x y hx hy i).2,
    b_not_three x y hx hy i hi,b_not_three x y hx hy (i+1) (by omega),hs,
    ⟨i,0,rfl,rfl⟩⟩

private theorem forward_step_bound (x y i e : ℕ) (he : e ≤ exponent x y i) :
    3^e * b x y (i+2) ≤ b x y i + b x y (i+1) := by
  calc
    3^e * b x y (i+2) ≤ 3^exponent x y i * b x y (i+2) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) he)
    _ = _ := by rw [Nat.mul_comm, step_eq]

private theorem forward_cert_010112 (x y : ℕ) (hx : 0 < x) (hy : 0 < y)
    (h : 1 ≤ exponent x y 1 ∧ 1 ≤ exponent x y 3 ∧ 1 ≤ exponent x y 4 ∧ 2 ≤ exponent x y 5) : smallerMerge x y := by
  apply forward_smaller_at x y 6 hx hy (by decide)
  rcases h with ⟨h1,h3,h4,h5⟩
  have hstep0 := forward_step_bound x y 0 0 (Nat.zero_le _)
  have hstep1 := forward_step_bound x y 1 1 h1
  have hstep2 := forward_step_bound x y 2 0 (Nat.zero_le _)
  have hstep3 := forward_step_bound x y 3 1 h3
  have hstep4 := forward_step_bound x y 4 1 h4
  have hstep5 := forward_step_bound x y 5 2 h5
  have hx0 : b x y 0 = x := rfl
  have hy1 : b x y 1 = y := rfl
  norm_num only [Nat.reducePow,Nat.reduceAdd,one_mul] at hstep0 hstep1 hstep2 hstep3 hstep4 hstep5
  norm_num only [Nat.reduceAdd]
  linarith

private theorem forward_cert_010121 (x y : ℕ) (hx : 0 < x) (hy : 0 < y)
    (h : 1 ≤ exponent x y 1 ∧ 1 ≤ exponent x y 3 ∧ 2 ≤ exponent x y 4 ∧ 1 ≤ exponent x y 5) : smallerMerge x y := by
  apply forward_smaller_at x y 6 hx hy (by decide)
  rcases h with ⟨h1,h3,h4,h5⟩
  have hstep0 := forward_step_bound x y 0 0 (Nat.zero_le _)
  have hstep1 := forward_step_bound x y 1 1 h1
  have hstep2 := forward_step_bound x y 2 0 (Nat.zero_le _)
  have hstep3 := forward_step_bound x y 3 1 h3
  have hstep4 := forward_step_bound x y 4 2 h4
  have hstep5 := forward_step_bound x y 5 1 h5
  have hx0 : b x y 0 = x := rfl
  have hy1 : b x y 1 = y := rfl
  norm_num only [Nat.reducePow,Nat.reduceAdd,one_mul] at hstep0 hstep1 hstep2 hstep3 hstep4 hstep5
  norm_num only [Nat.reduceAdd]
  linarith

private theorem forward_cert_011012 (x y : ℕ) (hx : 0 < x) (hy : 0 < y)
    (h : 1 ≤ exponent x y 1 ∧ 1 ≤ exponent x y 2 ∧ 1 ≤ exponent x y 4 ∧ 2 ≤ exponent x y 5) : smallerMerge x y := by
  apply forward_smaller_at x y 6 hx hy (by decide)
  rcases h with ⟨h1,h2,h4,h5⟩
  have hstep0 := forward_step_bound x y 0 0 (Nat.zero_le _)
  have hstep1 := forward_step_bound x y 1 1 h1
  have hstep2 := forward_step_bound x y 2 1 h2
  have hstep3 := forward_step_bound x y 3 0 (Nat.zero_le _)
  have hstep4 := forward_step_bound x y 4 1 h4
  have hstep5 := forward_step_bound x y 5 2 h5
  have hx0 : b x y 0 = x := rfl
  have hy1 : b x y 1 = y := rfl
  norm_num only [Nat.reducePow,Nat.reduceAdd,one_mul] at hstep0 hstep1 hstep2 hstep3 hstep4 hstep5
  norm_num only [Nat.reduceAdd]
  linarith

private theorem forward_cert_011021 (x y : ℕ) (hx : 0 < x) (hy : 0 < y)
    (h : 1 ≤ exponent x y 1 ∧ 1 ≤ exponent x y 2 ∧ 2 ≤ exponent x y 4 ∧ 1 ≤ exponent x y 5) : smallerMerge x y := by
  apply forward_smaller_at x y 6 hx hy (by decide)
  rcases h with ⟨h1,h2,h4,h5⟩
  have hstep0 := forward_step_bound x y 0 0 (Nat.zero_le _)
  have hstep1 := forward_step_bound x y 1 1 h1
  have hstep2 := forward_step_bound x y 2 1 h2
  have hstep3 := forward_step_bound x y 3 0 (Nat.zero_le _)
  have hstep4 := forward_step_bound x y 4 2 h4
  have hstep5 := forward_step_bound x y 5 1 h5
  have hx0 : b x y 0 = x := rfl
  have hy1 : b x y 1 = y := rfl
  norm_num only [Nat.reducePow,Nat.reduceAdd,one_mul] at hstep0 hstep1 hstep2 hstep3 hstep4 hstep5
  norm_num only [Nat.reduceAdd]
  linarith

private theorem forward_cert_020111 (x y : ℕ) (hx : 0 < x) (hy : 0 < y)
    (h : 2 ≤ exponent x y 1 ∧ 1 ≤ exponent x y 3 ∧ 1 ≤ exponent x y 4 ∧ 1 ≤ exponent x y 5) : smallerMerge x y := by
  apply forward_smaller_at x y 6 hx hy (by decide)
  rcases h with ⟨h1,h3,h4,h5⟩
  have hstep0 := forward_step_bound x y 0 0 (Nat.zero_le _)
  have hstep1 := forward_step_bound x y 1 2 h1
  have hstep2 := forward_step_bound x y 2 0 (Nat.zero_le _)
  have hstep3 := forward_step_bound x y 3 1 h3
  have hstep4 := forward_step_bound x y 4 1 h4
  have hstep5 := forward_step_bound x y 5 1 h5
  have hx0 : b x y 0 = x := rfl
  have hy1 : b x y 1 = y := rfl
  norm_num only [Nat.reducePow,Nat.reduceAdd,one_mul] at hstep0 hstep1 hstep2 hstep3 hstep4 hstep5
  norm_num only [Nat.reduceAdd]
  linarith

private theorem forward_cert_0101022 (x y : ℕ) (hx : 0 < x) (hy : 0 < y)
    (h : 1 ≤ exponent x y 1 ∧ 1 ≤ exponent x y 3 ∧ 2 ≤ exponent x y 5 ∧ 2 ≤ exponent x y 6) : smallerMerge x y := by
  apply forward_smaller_at x y 7 hx hy (by decide)
  rcases h with ⟨h1,h3,h5,h6⟩
  have hstep0 := forward_step_bound x y 0 0 (Nat.zero_le _)
  have hstep1 := forward_step_bound x y 1 1 h1
  have hstep2 := forward_step_bound x y 2 0 (Nat.zero_le _)
  have hstep3 := forward_step_bound x y 3 1 h3
  have hstep4 := forward_step_bound x y 4 0 (Nat.zero_le _)
  have hstep5 := forward_step_bound x y 5 2 h5
  have hstep6 := forward_step_bound x y 6 2 h6
  have hx0 : b x y 0 = x := rfl
  have hy1 : b x y 1 = y := rfl
  norm_num only [Nat.reducePow,Nat.reduceAdd,one_mul] at hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6
  norm_num only [Nat.reduceAdd]
  linarith

private theorem forward_cert_0101031 (x y : ℕ) (hx : 0 < x) (hy : 0 < y)
    (h : 1 ≤ exponent x y 1 ∧ 1 ≤ exponent x y 3 ∧ 3 ≤ exponent x y 5 ∧ 1 ≤ exponent x y 6) : smallerMerge x y := by
  apply forward_smaller_at x y 7 hx hy (by decide)
  rcases h with ⟨h1,h3,h5,h6⟩
  have hstep0 := forward_step_bound x y 0 0 (Nat.zero_le _)
  have hstep1 := forward_step_bound x y 1 1 h1
  have hstep2 := forward_step_bound x y 2 0 (Nat.zero_le _)
  have hstep3 := forward_step_bound x y 3 1 h3
  have hstep4 := forward_step_bound x y 4 0 (Nat.zero_le _)
  have hstep5 := forward_step_bound x y 5 3 h5
  have hstep6 := forward_step_bound x y 6 1 h6
  have hx0 : b x y 0 = x := rfl
  have hy1 : b x y 1 = y := rfl
  norm_num only [Nat.reducePow,Nat.reduceAdd,one_mul] at hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6
  norm_num only [Nat.reduceAdd]
  linarith

private theorem forward_cert_0101111 (x y : ℕ) (hx : 0 < x) (hy : 0 < y)
    (h : 1 ≤ exponent x y 1 ∧ 1 ≤ exponent x y 3 ∧ 1 ≤ exponent x y 4 ∧ 1 ≤ exponent x y 5 ∧ 1 ≤ exponent x y 6) : smallerMerge x y := by
  apply forward_smaller_at x y 7 hx hy (by decide)
  rcases h with ⟨h1,h3,h4,h5,h6⟩
  have hstep0 := forward_step_bound x y 0 0 (Nat.zero_le _)
  have hstep1 := forward_step_bound x y 1 1 h1
  have hstep2 := forward_step_bound x y 2 0 (Nat.zero_le _)
  have hstep3 := forward_step_bound x y 3 1 h3
  have hstep4 := forward_step_bound x y 4 1 h4
  have hstep5 := forward_step_bound x y 5 1 h5
  have hstep6 := forward_step_bound x y 6 1 h6
  have hx0 : b x y 0 = x := rfl
  have hy1 : b x y 1 = y := rfl
  norm_num only [Nat.reducePow,Nat.reduceAdd,one_mul] at hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6
  norm_num only [Nat.reduceAdd]
  linarith

private theorem forward_cert_0102013 (x y : ℕ) (hx : 0 < x) (hy : 0 < y)
    (h : 1 ≤ exponent x y 1 ∧ 2 ≤ exponent x y 3 ∧ 1 ≤ exponent x y 5 ∧ 3 ≤ exponent x y 6) : smallerMerge x y := by
  apply forward_smaller_at x y 7 hx hy (by decide)
  rcases h with ⟨h1,h3,h5,h6⟩
  have hstep0 := forward_step_bound x y 0 0 (Nat.zero_le _)
  have hstep1 := forward_step_bound x y 1 1 h1
  have hstep2 := forward_step_bound x y 2 0 (Nat.zero_le _)
  have hstep3 := forward_step_bound x y 3 2 h3
  have hstep4 := forward_step_bound x y 4 0 (Nat.zero_le _)
  have hstep5 := forward_step_bound x y 5 1 h5
  have hstep6 := forward_step_bound x y 6 3 h6
  have hx0 : b x y 0 = x := rfl
  have hy1 : b x y 1 = y := rfl
  norm_num only [Nat.reducePow,Nat.reduceAdd,one_mul] at hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6
  norm_num only [Nat.reduceAdd]
  linarith

private theorem forward_cert_0102021 (x y : ℕ) (hx : 0 < x) (hy : 0 < y)
    (h : 1 ≤ exponent x y 1 ∧ 2 ≤ exponent x y 3 ∧ 2 ≤ exponent x y 5 ∧ 1 ≤ exponent x y 6) : smallerMerge x y := by
  apply forward_smaller_at x y 7 hx hy (by decide)
  rcases h with ⟨h1,h3,h5,h6⟩
  have hstep0 := forward_step_bound x y 0 0 (Nat.zero_le _)
  have hstep1 := forward_step_bound x y 1 1 h1
  have hstep2 := forward_step_bound x y 2 0 (Nat.zero_le _)
  have hstep3 := forward_step_bound x y 3 2 h3
  have hstep4 := forward_step_bound x y 4 0 (Nat.zero_le _)
  have hstep5 := forward_step_bound x y 5 2 h5
  have hstep6 := forward_step_bound x y 6 1 h6
  have hx0 : b x y 0 = x := rfl
  have hy1 : b x y 1 = y := rfl
  norm_num only [Nat.reducePow,Nat.reduceAdd,one_mul] at hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6
  norm_num only [Nat.reduceAdd]
  linarith

private theorem forward_cert_0103012 (x y : ℕ) (hx : 0 < x) (hy : 0 < y)
    (h : 1 ≤ exponent x y 1 ∧ 3 ≤ exponent x y 3 ∧ 1 ≤ exponent x y 5 ∧ 2 ≤ exponent x y 6) : smallerMerge x y := by
  apply forward_smaller_at x y 7 hx hy (by decide)
  rcases h with ⟨h1,h3,h5,h6⟩
  have hstep0 := forward_step_bound x y 0 0 (Nat.zero_le _)
  have hstep1 := forward_step_bound x y 1 1 h1
  have hstep2 := forward_step_bound x y 2 0 (Nat.zero_le _)
  have hstep3 := forward_step_bound x y 3 3 h3
  have hstep4 := forward_step_bound x y 4 0 (Nat.zero_le _)
  have hstep5 := forward_step_bound x y 5 1 h5
  have hstep6 := forward_step_bound x y 6 2 h6
  have hx0 : b x y 0 = x := rfl
  have hy1 : b x y 1 = y := rfl
  norm_num only [Nat.reducePow,Nat.reduceAdd,one_mul] at hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6
  norm_num only [Nat.reduceAdd]
  linarith

private theorem forward_cert_0110112 (x y : ℕ) (hx : 0 < x) (hy : 0 < y)
    (h : 1 ≤ exponent x y 1 ∧ 1 ≤ exponent x y 2 ∧ 1 ≤ exponent x y 4 ∧ 1 ≤ exponent x y 5 ∧ 2 ≤ exponent x y 6) : smallerMerge x y := by
  apply forward_smaller_at x y 7 hx hy (by decide)
  rcases h with ⟨h1,h2,h4,h5,h6⟩
  have hstep0 := forward_step_bound x y 0 0 (Nat.zero_le _)
  have hstep1 := forward_step_bound x y 1 1 h1
  have hstep2 := forward_step_bound x y 2 1 h2
  have hstep3 := forward_step_bound x y 3 0 (Nat.zero_le _)
  have hstep4 := forward_step_bound x y 4 1 h4
  have hstep5 := forward_step_bound x y 5 1 h5
  have hstep6 := forward_step_bound x y 6 2 h6
  have hx0 : b x y 0 = x := rfl
  have hy1 : b x y 1 = y := rfl
  norm_num only [Nat.reducePow,Nat.reduceAdd,one_mul] at hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6
  norm_num only [Nat.reduceAdd]
  linarith

private theorem forward_cert_0201012 (x y : ℕ) (hx : 0 < x) (hy : 0 < y)
    (h : 2 ≤ exponent x y 1 ∧ 1 ≤ exponent x y 3 ∧ 1 ≤ exponent x y 5 ∧ 2 ≤ exponent x y 6) : smallerMerge x y := by
  apply forward_smaller_at x y 7 hx hy (by decide)
  rcases h with ⟨h1,h3,h5,h6⟩
  have hstep0 := forward_step_bound x y 0 0 (Nat.zero_le _)
  have hstep1 := forward_step_bound x y 1 2 h1
  have hstep2 := forward_step_bound x y 2 0 (Nat.zero_le _)
  have hstep3 := forward_step_bound x y 3 1 h3
  have hstep4 := forward_step_bound x y 4 0 (Nat.zero_le _)
  have hstep5 := forward_step_bound x y 5 1 h5
  have hstep6 := forward_step_bound x y 6 2 h6
  have hx0 : b x y 0 = x := rfl
  have hy1 : b x y 1 = y := rfl
  norm_num only [Nat.reducePow,Nat.reduceAdd,one_mul] at hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6
  norm_num only [Nat.reduceAdd]
  linarith

private theorem forward_cert_0201021 (x y : ℕ) (hx : 0 < x) (hy : 0 < y)
    (h : 2 ≤ exponent x y 1 ∧ 1 ≤ exponent x y 3 ∧ 2 ≤ exponent x y 5 ∧ 1 ≤ exponent x y 6) : smallerMerge x y := by
  apply forward_smaller_at x y 7 hx hy (by decide)
  rcases h with ⟨h1,h3,h5,h6⟩
  have hstep0 := forward_step_bound x y 0 0 (Nat.zero_le _)
  have hstep1 := forward_step_bound x y 1 2 h1
  have hstep2 := forward_step_bound x y 2 0 (Nat.zero_le _)
  have hstep3 := forward_step_bound x y 3 1 h3
  have hstep4 := forward_step_bound x y 4 0 (Nat.zero_le _)
  have hstep5 := forward_step_bound x y 5 2 h5
  have hstep6 := forward_step_bound x y 6 1 h6
  have hx0 : b x y 0 = x := rfl
  have hy1 : b x y 1 = y := rfl
  norm_num only [Nat.reducePow,Nat.reduceAdd,one_mul] at hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6
  norm_num only [Nat.reduceAdd]
  linarith

private theorem forward_cert_0302011 (x y : ℕ) (hx : 0 < x) (hy : 0 < y)
    (h : 3 ≤ exponent x y 1 ∧ 2 ≤ exponent x y 3 ∧ 1 ≤ exponent x y 5 ∧ 1 ≤ exponent x y 6) : smallerMerge x y := by
  apply forward_smaller_at x y 7 hx hy (by decide)
  rcases h with ⟨h1,h3,h5,h6⟩
  have hstep0 := forward_step_bound x y 0 0 (Nat.zero_le _)
  have hstep1 := forward_step_bound x y 1 3 h1
  have hstep2 := forward_step_bound x y 2 0 (Nat.zero_le _)
  have hstep3 := forward_step_bound x y 3 2 h3
  have hstep4 := forward_step_bound x y 4 0 (Nat.zero_le _)
  have hstep5 := forward_step_bound x y 5 1 h5
  have hstep6 := forward_step_bound x y 6 1 h6
  have hx0 : b x y 0 = x := rfl
  have hy1 : b x y 1 = y := rfl
  norm_num only [Nat.reducePow,Nat.reduceAdd,one_mul] at hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6
  norm_num only [Nat.reduceAdd]
  linarith

private def forwardCert (x y : ℕ) : Prop :=
    (1 ≤ exponent x y 1 ∧ 1 ≤ exponent x y 3 ∧ 1 ≤ exponent x y 4 ∧ 2 ≤ exponent x y 5) ∨
    (1 ≤ exponent x y 1 ∧ 1 ≤ exponent x y 3 ∧ 2 ≤ exponent x y 4 ∧ 1 ≤ exponent x y 5) ∨
    (1 ≤ exponent x y 1 ∧ 1 ≤ exponent x y 2 ∧ 1 ≤ exponent x y 4 ∧ 2 ≤ exponent x y 5) ∨
    (1 ≤ exponent x y 1 ∧ 1 ≤ exponent x y 2 ∧ 2 ≤ exponent x y 4 ∧ 1 ≤ exponent x y 5) ∨
    (2 ≤ exponent x y 1 ∧ 1 ≤ exponent x y 3 ∧ 1 ≤ exponent x y 4 ∧ 1 ≤ exponent x y 5) ∨
    (1 ≤ exponent x y 1 ∧ 1 ≤ exponent x y 3 ∧ 2 ≤ exponent x y 5 ∧ 2 ≤ exponent x y 6) ∨
    (1 ≤ exponent x y 1 ∧ 1 ≤ exponent x y 3 ∧ 3 ≤ exponent x y 5 ∧ 1 ≤ exponent x y 6) ∨
    (1 ≤ exponent x y 1 ∧ 1 ≤ exponent x y 3 ∧ 1 ≤ exponent x y 4 ∧ 1 ≤ exponent x y 5 ∧ 1 ≤ exponent x y 6) ∨
    (1 ≤ exponent x y 1 ∧ 2 ≤ exponent x y 3 ∧ 1 ≤ exponent x y 5 ∧ 3 ≤ exponent x y 6) ∨
    (1 ≤ exponent x y 1 ∧ 2 ≤ exponent x y 3 ∧ 2 ≤ exponent x y 5 ∧ 1 ≤ exponent x y 6) ∨
    (1 ≤ exponent x y 1 ∧ 3 ≤ exponent x y 3 ∧ 1 ≤ exponent x y 5 ∧ 2 ≤ exponent x y 6) ∨
    (1 ≤ exponent x y 1 ∧ 1 ≤ exponent x y 2 ∧ 1 ≤ exponent x y 4 ∧ 1 ≤ exponent x y 5 ∧ 2 ≤ exponent x y 6) ∨
    (2 ≤ exponent x y 1 ∧ 1 ≤ exponent x y 3 ∧ 1 ≤ exponent x y 5 ∧ 2 ≤ exponent x y 6) ∨
    (2 ≤ exponent x y 1 ∧ 1 ≤ exponent x y 3 ∧ 2 ≤ exponent x y 5 ∧ 1 ≤ exponent x y 6) ∨
    (3 ≤ exponent x y 1 ∧ 2 ≤ exponent x y 3 ∧ 1 ≤ exponent x y 5 ∧ 1 ≤ exponent x y 6)

private theorem smaller_of_forward_cert (x y : ℕ) (hx : 0 < x) (hy : 0 < y)
    (h : forwardCert x y) : smallerMerge x y := by
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14
  · exact forward_cert_010112 x y hx hy h0
  · exact forward_cert_010121 x y hx hy h1
  · exact forward_cert_011012 x y hx hy h2
  · exact forward_cert_011021 x y hx hy h3
  · exact forward_cert_020111 x y hx hy h4
  · exact forward_cert_0101022 x y hx hy h5
  · exact forward_cert_0101031 x y hx hy h6
  · exact forward_cert_0101111 x y hx hy h7
  · exact forward_cert_0102013 x y hx hy h8
  · exact forward_cert_0102021 x y hx hy h9
  · exact forward_cert_0103012 x y hx hy h10
  · exact forward_cert_0110112 x y hx hy h11
  · exact forward_cert_0201012 x y hx hy h12
  · exact forward_cert_0201021 x y hx hy h13
  · exact forward_cert_0302011 x y hx hy h14


-- An increasing opposite-residue pair has a zero-valuation inverse step.
-- Its predecessor's sum is the larger coordinate, not the current pair sum.
private theorem smaller_of_forward_reverse_zero (x y i : ℕ) (hx : 0 < x)
    (hy : 0 < y) (hi : 2 ≤ i)
    (hlt : b x y i < b x y (i+1))
    (hsmall : b x y (i+1) < x+y)
    (hres : b x y i % 3 ≠ b x y (i+1) % 3) : smallerMerge x y := by
  let a := b x y i
  let c := b x y (i+1)
  have ha := (b_pair_pos x y hx hy i).1
  have hc := (b_pair_pos x y hx hy i).2
  have ha3 := b_not_three x y hx hy i hi
  have hc3 := b_not_three x y hx hy (i+1) (by omega)
  have hm : merge x y a c := ⟨i,0,rfl,rfl⟩
  have hd : ¬3 ∣ c-a := by
    intro hd
    have hh := Nat.mod_eq_zero_of_dvd hd
    have he : c = a+(c-a) := by change a<c at hlt; omega
    have hmod : c%3 = (a%3+(c-a)%3)%3 := by
      conv_lhs => rw [he]
      exact Nat.add_mod _ _ _
    rw [hh,add_zero,Nat.mod_mod] at hmod
    exact hres hmod.symm
  have hm' : merge (c-a) a a c := by
    have hh := merge_step (c-a) a
    have he : c-a+a=c := by change a<c at hlt; omega
    rw [he,remove3_eq_self hc3] at hh
    exact hh
  refine ⟨c-a,a,?_,ha,hd,ha3,?_,merge_trans hm (merge_symm hm')⟩
  · change a<c at hlt
    omega
  · change a<c at hlt
    change c<x+y at hsmall
    omega

-- A positive-exponent inverse has precisely the sum q=3^e*c.
private theorem reverse_one_exact (a c e : ℕ) (hc : 0 < c)
    (ha3 : ¬3 ∣ a) (hc3 : ¬3 ∣ c) (he : 0 < e) (h : a < 3^e*c) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ ¬3 ∣ u ∧ ¬3 ∣ v ∧
      u+v = 3^e*c ∧ merge a c u v := by
  let q := 3^e*c
  let u := q-a
  have hu : 0<u := by dsimp [u,q]; omega
  have ha : 0<a := by
    by_contra! hn
    have ha0 : a=0 := by omega
    exact ha3 (ha0.symm ▸ dvd_zero 3)
  have hs : u+a=q := by dsimp [u,q]; omega
  have hq : 3∣q := by
    apply dvd_mul_of_dvd_left
    simpa using Nat.pow_dvd_pow 3 (show 1≤e by omega)
  have hu3 : ¬3∣u := fun h => ha3 ((Nat.dvd_add_iff_right h).mpr (hs.symm ▸ hq))
  have hm := merge_step u a
  rw [hs, show q=3^e*c from rfl,remove3_pow_mul e c hc hc3] at hm
  exact ⟨u,a,hu,ha,hu3,ha3,hs,merge_symm hm⟩

private def mixedReverseCert (a c S : ℕ) : Prop :=
  ∃ e : ℕ, 0<e ∧
    ((a < 3^e*c ∧ 3^e*c < S) ∨
    (a < 3^e*c ∧ 3^e*c < 2*a ∧ a<S) ∨
    (5*a < 2*(3^e*c) ∧ 3^e*c < 4*a ∧ 3^e*c < S+a))

private theorem smaller_of_mixed_reverse (x y i : ℕ) (hx : 0 < x) (hy : 0 < y)
    (hi : 2 ≤ i) (h : mixedReverseCert (b x y i) (b x y (i+1)) (x+y)) :
    smallerMerge x y := by
  let a := b x y i
  let c := b x y (i+1)
  have ha : 0<a := (b_pair_pos x y hx hy i).1
  have hc : 0<c := (b_pair_pos x y hx hy i).2
  have ha3 : ¬3∣a := b_not_three x y hx hy i hi
  have hc3 : ¬3∣c := b_not_three x y hx hy (i+1) (by omega)
  have hm : merge x y a c := ⟨i,0,rfl,rfl⟩
  change mixedReverseCert a c (x+y) at h
  obtain ⟨e,he,h|h|h⟩ := h
  · obtain ⟨u,v,hu,hv,hu3,hv3,hs,hm'⟩ := reverse_one_exact a c e hc ha3 hc3 he h.1
    exact ⟨u,v,hu,hv,hu3,hv3,by omega,merge_trans hm hm'⟩
  · obtain ⟨u,v,hu,hv,hu3,hv3,hs,hm'⟩ := reverse_two_exact a c e ha hc ha3 hc3 he h.2.1 h.1
    exact ⟨u,v,hu,hv,hu3,hv3,by omega,merge_trans hm hm'⟩
  · obtain ⟨u,v,hu,hv,hu3,hv3,hs,hm'⟩ := reverse_three_exact a c e ha hc ha3 hc3 he h.1 h.2.1
    exact ⟨u,v,hu,hv,hu3,hv3,by omega,merge_trans hm hm'⟩

private def mixedForwardCert (x y : ℕ) : Prop :=
  ∃ i : ℕ, 2 ≤ i ∧ i ≤ 12 ∧
    (b x y i + b x y (i+1) < x+y ∨
      (b x y i < b x y (i+1) ∧ b x y (i+1) < x+y ∧
        b x y i % 3 ≠ b x y (i+1) % 3) ∨
      mixedReverseCert (b x y i) (b x y (i+1)) (x+y))

private theorem smaller_of_mixed_forward_cert (x y : ℕ) (hx : 0 < x)
    (hy : 0 < y) (h : mixedForwardCert x y) : smallerMerge x y := by
  obtain ⟨i,hi,_,h | ⟨hlt,hsmall,hres⟩ | h⟩ := h
  · exact forward_smaller_at x y i hx hy hi h
  · exact smaller_of_forward_reverse_zero x y i hx hy hi hlt hsmall hres
  · exact smaller_of_mixed_reverse x y i hx hy hi h

-- Exact gcd conservation includes the initial step for 3-free seeds.
private theorem gcd_free_shift (x y : ℕ) (hx : 0<x) (hy : 0<y)
    (hy3 : ¬3∣y) (i : ℕ) :
    Nat.gcd x y = Nat.gcd (b x y i) (b x y (i+1)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    apply ih.trans
    apply gcd_step
    by_cases h : i=0
    · subst i
      exact hy3
    · exact b_not_three x y hx hy _ (by omega)

private theorem gcd_of_free_merge {x y u v : ℕ} (hx : 0<x) (hy : 0<y)
    (hu : 0<u) (hv : 0<v) (hy3 : ¬3∣y) (hv3 : ¬3∣v)
    (hm : merge x y u v) : Nat.gcd x y = Nat.gcd u v := by
  obtain ⟨i,j,h₀,h₁⟩ := hm
  rw [gcd_free_shift x y hx hy hy3 i, gcd_free_shift u v hu hv hv3 j, h₀,h₁]

private def cyclePair (d a c : ℕ) : Prop :=
  (a=d ∧ c=d) ∨ (a=d ∧ c=2*d) ∨ (a=2*d ∧ c=d)

private theorem cyclePair_step (d a c : ℕ) (hd : 0<d) (hd3 : ¬3∣d)
    (h : cyclePair d a c) : cyclePair d c (remove3 (a+c)) := by
  have hd2 : ¬3∣2*d := by
    intro h
    rcases Nat.prime_three.dvd_mul.mp h with h | h
    · norm_num at h
    · exact hd3 h
  have h2 := remove3_eq_self hd2
  have h3 : remove3 (3*d)=d := by
    simpa only [pow_one] using remove3_pow_mul 1 d hd hd3
  rcases h with ⟨ha,hc⟩ | ⟨ha,hc⟩ | ⟨ha,hc⟩
  · subst a; subst c
    right; left
    exact ⟨rfl,by rw [show d+d=2*d by omega,h2]⟩
  · subst a; subst c
    right; right
    exact ⟨rfl,by rw [show d+2*d=3*d by omega,h3]⟩
  · subst a; subst c
    left
    exact ⟨rfl,by rw [show 2*d+d=3*d by omega,h3]⟩

private theorem cyclePair_orbit (d x y : ℕ) (hd : 0<d) (hd3 : ¬3∣d)
    (h : cyclePair d x y) (i : ℕ) : cyclePair d (b x y i) (b x y (i+1)) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    exact cyclePair_step d _ _ hd hd3 ih

-- Reverse-only descent fails even without any bound on path length or height.
private theorem no_reverse_only_descent (d u v i : ℕ) (hd : 0<d)
    (hd3 : ¬3∣d) (hu : 0<u) (hv : 0<v) (hu3 : ¬3∣u) (hv3 : ¬3∣v)
    (hs : u+v<5*d) :
    ¬ (b u v i=d ∧ b u v (i+1)=4*d) := by
  rintro ⟨h₀,h₁⟩
  have hg := gcd_free_shift u v hu hv hv3 i
  rw [h₀,h₁] at hg
  have hg' : Nat.gcd d (4*d)=d := Nat.gcd_eq_left (dvd_mul_left d 4)
  rw [hg'] at hg
  have hdu : d∣u := hg ▸ Nat.gcd_dvd_left u v
  have hdv : d∣v := hg ▸ Nat.gcd_dvd_right u v
  obtain ⟨p,hp⟩ := hdu
  obtain ⟨q,hq⟩ := hdv
  have hp0 : 0<p := by
    by_contra! h
    have hz : p=0 := by omega
    simp [hp,hz] at hu
  have hq0 : 0<q := by
    by_contra! h
    have hz : q=0 := by omega
    simp [hq,hz] at hv
  have hp3 : p≠3 := by
    intro he
    exact hu3 ⟨d,by rw [hp,he]; omega⟩
  have hq3 : q≠3 := by
    intro he
    exact hv3 ⟨d,by rw [hq,he]; omega⟩
  have hpq : p+q<5 := by
    rw [hp,hq,←Nat.mul_add,show 5*d=d*5 by omega] at hs
    exact Nat.lt_of_mul_lt_mul_left hs
  have hcycle : cyclePair d u v := by
    unfold cyclePair
    have hdg : Nat.gcd p q=1 := by
      rw [hp,hq,Nat.gcd_mul_left] at hg
      exact Nat.eq_of_mul_eq_mul_left hd (hg.trans (Nat.mul_one d).symm)
    have hnot : ¬(p=2 ∧ q=2) := by
      rintro ⟨rfl,rfl⟩
      norm_num at hdg
    rcases (show (p=1 ∧ q=1) ∨ (p=1 ∧ q=2) ∨ (p=2 ∧ q=1) by omega) with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [hp,hq,Nat.mul_comm]
  have hc := cyclePair_orbit d u v hd hd3 hcycle i
  rw [h₀,h₁] at hc
  unfold cyclePair at hc
  omega

-- Multiplication by a positive 3-free integer commutes with the dynamics.
private theorem remove3_scale (d m : ℕ) (hd : 0<d) (hd3 : ¬3∣d) :
    remove3 (d*m) = d*remove3 m := by
  by_cases hm : m=0
  · subst m
    simp [remove3]
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have he : padicValNat 3 (d*m) = padicValNat 3 m := by
    rw [padicValNat.mul (by omega) hm, padicValNat.eq_zero_of_not_dvd hd3, zero_add]
  have h := remove3_mul (d*m)
  rw [he] at h
  apply Nat.eq_of_mul_eq_mul_right (show 0<3^padicValNat 3 m by positivity)
  rw [h, Nat.mul_assoc, remove3_mul]

private theorem b_scale (d x y : ℕ) (hd : 0<d) (hd3 : ¬3∣d) :
    ∀ i, b (d*x) (d*y) i = d*b x y i ∧
      b (d*x) (d*y) (i+1) = d*b x y (i+1) := by
  intro i
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    refine ⟨ih.2,?_⟩
    change remove3 (b (d*x) (d*y) i + b (d*x) (d*y) (i+1)) =
      d*remove3 (b x y i + b x y (i+1))
    rw [ih.1, ih.2, ←Nat.mul_add, remove3_scale d _ hd hd3]

private theorem good_scale (d x y : ℕ) (hd : 0<d) (hd3 : ¬3∣d)
    (h : good x y) : good (d*x) (d*y) := by
  obtain ⟨N,P,hP,h⟩ := h
  refine ⟨N,P,hP,?_⟩
  intro i hi
  rw [(b_scale d x y hd hd3 (i+P)).1, (b_scale d x y hd hd3 i).1, h i hi]

-- Amortized height: a positive valuation contracts it, and zero followed
-- by two positive valuations is nonexpanding even at the minimum exponents.
private def height (x y i : ℕ) : ℕ := 2*b x y i + 3*b x y (i+1)

private theorem height_any_step (x y i : ℕ) :
    height x y (i+1) ≤ 2*height x y i := by
  have h := forward_step_bound x y i 0 (Nat.zero_le _)
  simp only [pow_zero,one_mul] at h
  unfold height
  rw [show i+1+1=i+2 by omega]
  omega

private theorem height_positive_step (x y i : ℕ)
    (h : 0 < exponent x y i) : height x y (i+1) ≤ height x y i := by
  have hb := forward_step_bound x y i 1 h
  simp only [pow_one] at hb
  unfold height
  rw [show i+1+1=i+2 by omega]
  omega

private theorem height_three_step (x y i : ℕ)
    (h₁ : 0 < exponent x y (i+1)) (h₂ : 0 < exponent x y (i+2)) :
    height x y (i+3) ≤ height x y i := by
  have h0 := forward_step_bound x y i 0 (Nat.zero_le _)
  have h1 := forward_step_bound x y (i+1) 1 h₁
  have h2 := forward_step_bound x y (i+2) 1 h₂
  simp only [pow_zero,one_mul,pow_one] at h0 h1 h2
  rw [show i+1+1=i+2 by omega,show i+1+2=i+3 by omega] at h1
  rw [show i+2+1=i+3 by omega,show i+2+2=i+4 by omega] at h2
  unfold height
  rw [show i+3+1=i+4 by omega]
  omega

private theorem height_two_step_high (x y i : ℕ)
    (h : 2 ≤ exponent x y (i+1)) (hle : b x y i ≤ b x y (i+1)) :
    height x y (i+2) ≤ height x y i := by
  have h0 := forward_step_bound x y i 0 (Nat.zero_le _)
  have h1 := forward_step_bound x y (i+1) 2 h
  norm_num only [pow_zero,one_mul,show (3:ℕ)^2=9 by decide] at h0 h1
  rw [show i+1+1=i+2 by omega,show i+1+2=i+3 by omega] at h1
  unfold height
  rw [show i+2+1=i+3 by omega]
  omega

private def safeDriftTail (x y N : ℕ) : Prop :=
  ∀ i, N ≤ i → exponent x y i = 0 →
    0 < exponent x y (i+2) ∨
    (2 ≤ exponent x y (i+1) ∧ b x y i ≤ b x y (i+1))

private def safeDrift (x y : ℕ) : Prop :=
  ∃ N, 2 ≤ N ∧ safeDriftTail x y N

private theorem height_bounded_of_safe_tail (x y : ℕ) (hx : 0<x) (hy : 0<y) :
    ∀ d N : ℕ, 2 ≤ N → safeDriftTail x y N →
      height x y (N+d) ≤ 2*height x y N := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro N hN htail
    by_cases hd0 : d=0
    · subst d
      simp only [Nat.add_zero]
      omega
    by_cases he : exponent x y N=0
    · have hpos : 0 < exponent x y (N+1) := by
        rcases exponent_pair_pos x y hx hy N hN with hp | hp
        · omega
        · exact hp
      by_cases hd1 : d=1
      · subst d
        exact height_any_step x y N
      rcases htail N (by omega) he with h₂ | ⟨h₂,hxy⟩
      · by_cases hd2 : d=2
        · subst d
          have hp := height_positive_step x y (N+1) hpos
          rw [show N+1+1=N+2 by omega] at hp
          exact hp.trans (height_any_step x y N)
        · have hb := ih (d-3) (by omega) (N+3) (by omega)
              (fun i hi => htail i (by omega))
          rw [show N+3+(d-3)=N+d by omega] at hb
          exact hb.trans (Nat.mul_le_mul_left _ (height_three_step x y N hpos h₂))
      · have hb := ih (d-2) (by omega) (N+2) (by omega)
            (fun i hi => htail i (by omega))
        rw [show N+2+(d-2)=N+d by omega] at hb
        exact hb.trans (Nat.mul_le_mul_left _ (height_two_step_high x y N h₂ hxy))
    · have hb := ih (d-1) (by omega) (N+1) (by omega)
          (fun i hi => htail i (by omega))
      rw [show N+1+(d-1)=N+d by omega] at hb
      exact hb.trans (Nat.mul_le_mul_left _ (height_positive_step x y N (by omega)))

private theorem good_of_safe_drift (x y : ℕ) (hx : 0<x) (hy : 0<y)
    (h : safeDrift x y) : good x y := by
  obtain ⟨N,hN,htail⟩ := h
  let u := b x y N
  let v := b x y (N+1)
  have hm : merge x y u v := ⟨N,0,rfl,rfl⟩
  have hB : ∀ i, b u v i ≤ 2*height x y N := by
    intro i
    have hh := height_bounded_of_safe_tail x y hx hy i N hN htail
    have he := (pair_shift_cross x y u v N 0 rfl rfl i).1
    rw [zero_add] at he
    unfold height at hh ⊢
    omega
  obtain ⟨s,t,hst,hs,ht⟩ := bounded_repeat u v _ hB
  exact good_of_merge hm (periodic_of_repeat u v s t hst hs ht)

-- Every hypothetical nonperiodic positive orbit has arbitrarily late
-- isolated divisions of a type not controlled by the weighted drift.
private theorem bad_drift_arbitrarily_late (x y : ℕ) (hx : 0<x) (hy : 0<y)
    (hbad : ¬safeDrift x y) : ∀ N, ∃ i, N ≤ i ∧ 2 ≤ i ∧
      exponent x y i = 0 ∧ 0 < exponent x y (i+1) ∧ exponent x y (i+2)=0 ∧
      (exponent x y (i+1)=1 ∨ b x y (i+1)<b x y i) := by
  intro N
  have htail : ¬safeDriftTail x y (max N 2) := fun hh =>
    hbad ⟨max N 2, by omega, hh⟩
  unfold safeDriftTail at htail
  push Not at htail
  obtain ⟨i,hi,he,h₂,hgap⟩ := htail
  have hpos : 0 < exponent x y (i+1) := by
    rcases exponent_pair_pos x y hx hy i (by omega) with hp | hp
    · omega
    · exact hp
  refine ⟨i,by omega,by omega,he,hpos,by omega,?_⟩
  by_cases hh : exponent x y (i+1)=1
  · exact Or.inl hh
  · exact Or.inr (by have hg := hgap (by omega); omega)

namespace OMA.R_oeis_a370526_R3

def H1 : Prop :=
  ∀ x y : ℕ,
    let e : ℕ → ℕ := fun i => padicValNat 3 (b x y i + b x y (i+1))
    let z : ℕ := remove3 (x+2*y)
    0 < x → 0 < y → Nat.gcd x y = 1 → x % 3 = 1 → y % 3 = 1 → x ≠ y →
    (¬∃ N, 2 ≤ N ∧ ∀ i, N ≤ i → e i = 0 → 0 < e (i+2) ∨ (2 ≤ e (i+1) ∧ b x y i ≤ b x y (i+1))) →
    ¬((1 ≤ e 1 ∧ 1 ≤ e 3 ∧ 1 ≤ e 4 ∧ 2 ≤ e 5) ∨ (1 ≤ e 1 ∧ 1 ≤ e 3 ∧ 2 ≤ e 4 ∧ 1 ≤ e 5) ∨
      (1 ≤ e 1 ∧ 1 ≤ e 2 ∧ 1 ≤ e 4 ∧ 2 ≤ e 5) ∨ (1 ≤ e 1 ∧ 1 ≤ e 2 ∧ 2 ≤ e 4 ∧ 1 ≤ e 5) ∨
      (2 ≤ e 1 ∧ 1 ≤ e 3 ∧ 1 ≤ e 4 ∧ 1 ≤ e 5) ∨ (1 ≤ e 1 ∧ 1 ≤ e 3 ∧ 2 ≤ e 5 ∧ 2 ≤ e 6) ∨
      (1 ≤ e 1 ∧ 1 ≤ e 3 ∧ 3 ≤ e 5 ∧ 1 ≤ e 6) ∨ (1 ≤ e 1 ∧ 1 ≤ e 3 ∧ 1 ≤ e 4 ∧ 1 ≤ e 5 ∧ 1 ≤ e 6) ∨
      (1 ≤ e 1 ∧ 2 ≤ e 3 ∧ 1 ≤ e 5 ∧ 3 ≤ e 6) ∨ (1 ≤ e 1 ∧ 2 ≤ e 3 ∧ 2 ≤ e 5 ∧ 1 ≤ e 6) ∨
      (1 ≤ e 1 ∧ 3 ≤ e 3 ∧ 1 ≤ e 5 ∧ 2 ≤ e 6) ∨ (1 ≤ e 1 ∧ 1 ≤ e 2 ∧ 1 ≤ e 4 ∧ 1 ≤ e 5 ∧ 2 ≤ e 6) ∨
      (2 ≤ e 1 ∧ 1 ≤ e 3 ∧ 1 ≤ e 5 ∧ 2 ≤ e 6) ∨ (2 ≤ e 1 ∧ 1 ≤ e 3 ∧ 2 ≤ e 5 ∧ 1 ≤ e 6) ∨
      (3 ≤ e 1 ∧ 2 ≤ e 3 ∧ 1 ≤ e 5 ∧ 1 ≤ e 6)) →
    (¬∃ i, 2 ≤ i ∧ i ≤ 12 ∧ (b x y i + b x y (i+1) < x+y ∨
      (b x y i < b x y (i+1) ∧ b x y (i+1) < x+y ∧ b x y i % 3 ≠ b x y (i+1) % 3) ∨
      ∃ m, 0 < m ∧ ((b x y i < 3^m*b x y (i+1) ∧ 3^m*b x y (i+1) < x+y) ∨
        (b x y i < 3^m*b x y (i+1) ∧ 3^m*b x y (i+1) < 2*b x y i ∧ b x y i < x+y) ∨
        (5*b x y i < 2*(3^m*b x y (i+1)) ∧ 3^m*b x y (i+1) < 4*b x y i ∧
          3^m*b x y (i+1) < x+y+b x y i)))) →
    (∀ m, 0 < m → ¬(3^m*y < 2*x ∧ x < 3^m*y)) →
    ¬(3 ∣ x+y+z ∧ (y < x ∨ 9 ∣ x+2*y ∨ 9 ∣ x+y+z)) →
    ¬(3 ∣ x+y+z ∧ 3 ∣ z+remove3 (x+y+z)) →
    (∀ m, 0 < m → ¬(5*x < 2*(3^m*y) ∧ 3^m*y < 4*x ∧ 3^m*y < 2*x+y)) →
    ¬(¬3 ∣ x+y+z ∧ 3 ∣ x+y+z+remove3 (x+y+2*z) ∧ (11*z < 2*(x+y) ∨ 9 ∣ x+y+2*z ∨
      (9 ∣ x+y+z+remove3 (x+y+2*z) ∧ 23*z < 14*(x+y)) ∨ 27 ∣ x+y+z+remove3 (x+y+2*z))) →
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ ¬3 ∣ u ∧ ¬3 ∣ v ∧ u+v < x+y ∧
      ∃ s t : ℕ, b x y s = b u v t ∧ b x y (s+1) = b u v (t+1)

def H2 : Prop :=
  ∀ x y : ℕ,
    let e : ℕ → ℕ := fun i => padicValNat 3 (b x y i + b x y (i+1))
    let z : ℕ := remove3 (x+2*y)
    0 < x → 0 < y → Nat.gcd x y = 1 → x % 3 = 2 → y % 3 = 2 → x ≠ y →
    (¬∃ N, 2 ≤ N ∧ ∀ i, N ≤ i → e i = 0 → 0 < e (i+2) ∨ (2 ≤ e (i+1) ∧ b x y i ≤ b x y (i+1))) →
    ¬((1 ≤ e 1 ∧ 1 ≤ e 3 ∧ 1 ≤ e 4 ∧ 2 ≤ e 5) ∨ (1 ≤ e 1 ∧ 1 ≤ e 3 ∧ 2 ≤ e 4 ∧ 1 ≤ e 5) ∨
      (1 ≤ e 1 ∧ 1 ≤ e 2 ∧ 1 ≤ e 4 ∧ 2 ≤ e 5) ∨ (1 ≤ e 1 ∧ 1 ≤ e 2 ∧ 2 ≤ e 4 ∧ 1 ≤ e 5) ∨
      (2 ≤ e 1 ∧ 1 ≤ e 3 ∧ 1 ≤ e 4 ∧ 1 ≤ e 5) ∨ (1 ≤ e 1 ∧ 1 ≤ e 3 ∧ 2 ≤ e 5 ∧ 2 ≤ e 6) ∨
      (1 ≤ e 1 ∧ 1 ≤ e 3 ∧ 3 ≤ e 5 ∧ 1 ≤ e 6) ∨ (1 ≤ e 1 ∧ 1 ≤ e 3 ∧ 1 ≤ e 4 ∧ 1 ≤ e 5 ∧ 1 ≤ e 6) ∨
      (1 ≤ e 1 ∧ 2 ≤ e 3 ∧ 1 ≤ e 5 ∧ 3 ≤ e 6) ∨ (1 ≤ e 1 ∧ 2 ≤ e 3 ∧ 2 ≤ e 5 ∧ 1 ≤ e 6) ∨
      (1 ≤ e 1 ∧ 3 ≤ e 3 ∧ 1 ≤ e 5 ∧ 2 ≤ e 6) ∨ (1 ≤ e 1 ∧ 1 ≤ e 2 ∧ 1 ≤ e 4 ∧ 1 ≤ e 5 ∧ 2 ≤ e 6) ∨
      (2 ≤ e 1 ∧ 1 ≤ e 3 ∧ 1 ≤ e 5 ∧ 2 ≤ e 6) ∨ (2 ≤ e 1 ∧ 1 ≤ e 3 ∧ 2 ≤ e 5 ∧ 1 ≤ e 6) ∨
      (3 ≤ e 1 ∧ 2 ≤ e 3 ∧ 1 ≤ e 5 ∧ 1 ≤ e 6)) →
    (¬∃ i, 2 ≤ i ∧ i ≤ 12 ∧ (b x y i + b x y (i+1) < x+y ∨
      (b x y i < b x y (i+1) ∧ b x y (i+1) < x+y ∧ b x y i % 3 ≠ b x y (i+1) % 3) ∨
      ∃ m, 0 < m ∧ ((b x y i < 3^m*b x y (i+1) ∧ 3^m*b x y (i+1) < x+y) ∨
        (b x y i < 3^m*b x y (i+1) ∧ 3^m*b x y (i+1) < 2*b x y i ∧ b x y i < x+y) ∨
        (5*b x y i < 2*(3^m*b x y (i+1)) ∧ 3^m*b x y (i+1) < 4*b x y i ∧
          3^m*b x y (i+1) < x+y+b x y i)))) →
    (∀ m, 0 < m → ¬(3^m*y < 2*x ∧ x < 3^m*y)) →
    ¬(3 ∣ x+y+z ∧ (y < x ∨ 9 ∣ x+2*y ∨ 9 ∣ x+y+z)) →
    ¬(3 ∣ x+y+z ∧ 3 ∣ z+remove3 (x+y+z)) →
    (∀ m, 0 < m → ¬(5*x < 2*(3^m*y) ∧ 3^m*y < 4*x ∧ 3^m*y < 2*x+y)) →
    ¬(¬3 ∣ x+y+z ∧ 3 ∣ x+y+z+remove3 (x+y+2*z) ∧ (11*z < 2*(x+y) ∨ 9 ∣ x+y+2*z ∨
      (9 ∣ x+y+z+remove3 (x+y+2*z) ∧ 23*z < 14*(x+y)) ∨ 27 ∣ x+y+z+remove3 (x+y+2*z))) →
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ ¬3 ∣ u ∧ ¬3 ∣ v ∧ u+v < x+y ∧
      ∃ s t : ℕ, b x y s = b u v t ∧ b x y (s+1) = b u v (t+1)


theorem hard_of_H (h1 : H1) (h2 : H2) (x y : ℕ) (hx : 0 < x) (hy : 0 < y)
    (hcop : Nat.gcd x y=1) (hunsafe : ¬safeDrift x y)
    (hcert : ¬ forwardCert x y) (hmixed : ¬ mixedForwardCert x y)
    (hx3 : ¬3 ∣ x) (hy3 : ¬3 ∣ y) (hs : x%3 = y%3) (hne : x ≠ y)
    (hgap : ∀ e : ℕ, 0 < e → ¬(3^e*y < 2*x ∧ x < 3^e*y))
    (hforward : ¬(3 ∣ x+y+remove3 (x+2*y) ∧
      (y<x ∨ 9 ∣ x+2*y ∨ 9 ∣ x+y+remove3 (x+2*y))))
    (hfour : ¬(3 ∣ x+y+remove3 (x+2*y) ∧
      3 ∣ remove3 (x+2*y)+remove3 (x+y+remove3 (x+2*y))))
    (hrev3 : ∀ e : ℕ, 0<e → ¬(5*x < 2*(3^e*y) ∧ 3^e*y < 4*x ∧ 3^e*y < 2*x+y))
    (hfive : ¬((¬3 ∣ x+y+remove3 (x+2*y)) ∧
      3 ∣ x+y+remove3 (x+2*y)+remove3 (x+y+2*remove3 (x+2*y)) ∧
      (11*remove3 (x+2*y) < 2*(x+y) ∨ 9 ∣ x+y+2*remove3 (x+2*y) ∨
      (9 ∣ x+y+remove3 (x+2*y)+remove3 (x+y+2*remove3 (x+2*y)) ∧
        23*remove3 (x+2*y) < 14*(x+y)) ∨
      27 ∣ x+y+remove3 (x+2*y)+remove3 (x+y+2*remove3 (x+2*y))))) :
    smallerMerge x y := by
  have hxm : x % 3 ≠ 0 := fun h => hx3 (Nat.dvd_of_mod_eq_zero h)
  rcases (show x % 3 = 1 ∨ x % 3 = 2 by omega) with hr | hr
  · obtain ⟨u,v,hu,hv,hu3,hv3,hsum,s,t,h₀,h₁⟩ :=
      h1 x y hx hy hcop hr (hs ▸ hr) hne hunsafe hcert hmixed hgap hforward hfour hrev3 hfive
    exact ⟨u,v,hu,hv,hu3,hv3,hsum,s,t,h₀,h₁⟩
  · obtain ⟨u,v,hu,hv,hu3,hv3,hsum,s,t,h₀,h₁⟩ :=
      h2 x y hx hy hcop hr (hs ▸ hr) hne hunsafe hcert hmixed hgap hforward hfour hrev3 hfive
    exact ⟨u,v,hu,hv,hu3,hv3,hsum,s,t,h₀,h₁⟩

theorem smaller_same_residue (h1 : H1) (h2 : H2) (x y : ℕ) (hx : 0 < x) (hy : 0 < y)
    (hcop : Nat.gcd x y=1) (hunsafe : ¬safeDrift x y)
    (hx3 : ¬3 ∣ x) (hy3 : ¬3 ∣ y) (hs : x%3 = y%3) (hne : x ≠ y) :
    smallerMerge x y := by
  by_cases h : ∃ e : ℕ, 0 < e ∧ 3^e*y < 2*x ∧ x < 3^e*y
  · obtain ⟨e,he,hlo,hhi⟩ := h
    exact smaller_of_reverse_two x y e hx hy hx3 hy3 he hlo hhi
  · by_cases hf : 3 ∣ x+y+remove3 (x+2*y) ∧
        (y<x ∨ 9 ∣ x+2*y ∨ 9 ∣ x+y+remove3 (x+2*y))
    · exact smaller_of_forward_three x y hx hy hx3 hy3 hs hf.1 hf.2
    · by_cases hfour : 3 ∣ x+y+remove3 (x+2*y) ∧
          3 ∣ remove3 (x+2*y)+remove3 (x+y+remove3 (x+2*y))
      · exact smaller_of_forward_four x y hx hy hx3 hy3 hs hfour.1 hfour.2
      · by_cases hr : ∃ e : ℕ, 0<e ∧ 5*x < 2*(3^e*y) ∧ 3^e*y < 4*x ∧ 3^e*y < 2*x+y
        · obtain ⟨e,he,hlo,hhi,hsmall⟩ := hr
          exact smaller_of_reverse_three x y e hx hy hx3 hy3 he hlo hhi hsmall
        · by_cases hfive : (¬3 ∣ x+y+remove3 (x+2*y)) ∧
              3 ∣ x+y+remove3 (x+2*y)+remove3 (x+y+2*remove3 (x+2*y)) ∧
              (11*remove3 (x+2*y) < 2*(x+y) ∨ 9 ∣ x+y+2*remove3 (x+2*y) ∨
      (9 ∣ x+y+remove3 (x+2*y)+remove3 (x+y+2*remove3 (x+2*y)) ∧
        23*remove3 (x+2*y) < 14*(x+y)) ∨
      27 ∣ x+y+remove3 (x+2*y)+remove3 (x+y+2*remove3 (x+2*y)))
          · exact smaller_of_forward_five x y hx hy hx3 hy3 hs hfive.1 hfive.2.1 hfive.2.2
          · by_cases hc : forwardCert x y
            · exact smaller_of_forward_cert x y hx hy hc
            · by_cases hmixed : mixedForwardCert x y
              · exact smaller_of_mixed_forward_cert x y hx hy hmixed
              · exact hard_of_H h1 h2 x y hx hy hcop hunsafe hc hmixed hx3 hy3 hs hne
                  (fun e he hbad => h ⟨e,he,hbad⟩) hf hfour (fun e he hbad => hr ⟨e,he,hbad⟩) hfive

theorem all_primitive_good (h1 : H1) (h2 : H2) (s : ℕ) :
    ∀ x y, x+y=s → 0<x → 0<y → (¬3 ∣ x) → (¬3 ∣ y) → Nat.gcd x y=1 → good x y := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro x y he hx hy hx3 hy3 hcop
    by_cases hunsafe : safeDrift x y
    · exact good_of_safe_drift x y hx hy hunsafe
    · by_cases hxy : x=y
      · subst y
        exact good_diagonal x hx hx3
      · have hsm : smallerMerge x y := by
          by_cases hres : x%3=y%3
          · exact smaller_same_residue h1 h2 x y hx hy hcop hunsafe hx3 hy3 hres hxy
          · exact smaller_of_opposite x y hx hy hx3 hy3 hres
        obtain ⟨u,v,hu,hv,hu3,hv3,hsum,hm⟩ := hsm
        have hcop' : Nat.gcd u v=1 := (gcd_of_free_merge hx hy hu hv hy3 hv3 hm).symm.trans hcop
        exact good_of_merge hm (ih (u+v) (by omega) u v rfl hu hv hu3 hv3 hcop')

theorem all_free_good (h1 : H1) (h2 : H2) (s : ℕ) :
    ∀ x y, x+y=s → 0<x → 0<y → (¬3 ∣ x) → (¬3 ∣ y) → good x y := by
  intro x y _ hx hy hx3 hy3
  generalize he : Nat.gcd x y = d
  have hd : 0<d := he ▸ Nat.gcd_pos_of_pos_left y hx
  have hdu : d∣x := he ▸ Nat.gcd_dvd_left x y
  have hdv : d∣y := he ▸ Nat.gcd_dvd_right x y
  obtain ⟨p,hp⟩ := hdu
  obtain ⟨q,hq⟩ := hdv
  have hp0 : 0<p := by
    by_contra! h
    have hz : p=0 := by omega
    simp [hp,hz] at hx
  have hq0 : 0<q := by
    by_contra! h
    have hz : q=0 := by omega
    simp [hq,hz] at hy
  have hd3 : ¬3∣d := fun h => hx3 (hp.symm ▸ dvd_mul_of_dvd_left h p)
  have hp3 : ¬3∣p := fun h => hx3 (hp.symm ▸ dvd_mul_of_dvd_right h d)
  have hq3 : ¬3∣q := fun h => hy3 (hq.symm ▸ dvd_mul_of_dvd_right h d)
  have hg : Nat.gcd p q=1 := by
    rw [hp,hq,Nat.gcd_mul_left] at he
    exact Nat.eq_of_mul_eq_mul_left hd (he.trans (Nat.mul_one d).symm)
  rw [hp,hq]
  exact good_scale d p q hd hd3 (all_primitive_good h1 h2 (p+q) p q rfl hp0 hq0 hp3 hq3 hg)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a370526.main := by
  intro h1 h2 x y hx hy
  let u := b x y 2
  let v := b x y 3
  have hm : merge x y u v := ⟨2,0,rfl,rfl⟩
  apply good_of_merge hm
  exact all_free_good h1 h2 (u+v) u v rfl (b_pair_pos x y hx hy 2).1
    (b_pair_pos x y hx hy 2).2 (b_not_three x y hx hy 2 (by decide))
    (b_not_three x y hx hy 3 (by decide))

end OMA.R_oeis_a370526_R3
