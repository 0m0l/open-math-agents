import OMAReductions.R_OeisA64313_conjecture_R2

/-!
For the lower approximation to 1/(4π), the convergent 113/1420 controls the
small denominators. Four Farey gaps cover all intermediate denominators below
90,982,559. At larger denominators the interval contains at most one
integer. Its value and the upper endpoint test can both be computed in ℤ.
The smaller denominator of the right Farey neighbor is found by one Bézout coefficient.
-/

namespace OMA.R_OeisA64313_conjecture_R2_H1_R1

/-- Square obstructions for the screened denominators. The inequalities on w
bound the interval from below, uniformly from above, and at the actual n. -/
def H1 : Prop :=
  ∀ (n q : ℕ) (a w : ℤ), 0 < q →
    let k := 113*(q : ℤ)-1420*a
    ((q ≤ 1420 ∧ 0 ≤ k ∧ k < 28 ∧ (q : ℤ)*k < 1420) ∨ (q = 104703 ∧ a = 8332) ∨
      (q = 312689 ∧ a = 24883) ∨ (q = 21677404 ∧ a = 1725033)) →
    51*((q : ℤ)^2-48*a*w) ≤ 29*(48*a) →
    1000*(48*a*w-(q : ℤ)^2) < 362*(48*a) →
    1000*(n : ℤ)^2*(48*a*w-(q : ℤ)^2) < 181*(q : ℤ)*(48*a) →
    ¬ w ≡ a*(n : ℤ)^2 [ZMOD q]

/-- Large-denominator obstruction. Only one integer and one inverse residue
are tested for each primitive lower approximant. -/
def H2 : Prop :=
  ∀ (n q : ℕ) (a : ℤ), 8301 < n → 90982559 ≤ q → q ≤ 2*n^2 → 0 < a →
    Nat.Coprime a.toNat q →
    let δ : ℝ := (q : ℝ)*(1/(4*Real.pi))-(a : ℝ)
    let ε : ℝ := 1/(2*(n : ℝ)^2+1)
    let t := (-Nat.gcdA a.toNat q) % (q : ℤ)
    0 ≤ δ → δ ≤ ε → (q : ℝ)*ε+(t : ℝ)*δ < 1 →
    let N := (n : ℤ)^2
    let d := 48*a
    let w := -((d*(N+4)-(q : ℤ)^2*(2*N+1)) / (d*(2*N+1)))
    1000*(n : ℤ)^2*(48*a*w-(q : ℤ)^2) < 181*(q : ℤ)*(48*a) →
    ¬ w ≡ a*(n : ℤ)^2 [ZMOD q]

/-- Error of the fixed convergent; its upper bound is good through n = 228. -/
theorem convergent_error : 0 < 1420*(1/(4*Real.pi))-113 ∧
    1420*(1/(4*Real.pi))-113 < 1/(2*(228:ℝ)^2+1) := by
  have h : 0 < 4*Real.pi := by positivity
  rw [← div_eq_mul_one_div, sub_pos, lt_div_iff₀ h, sub_lt_iff_lt_add,
    div_lt_iff₀ h]
  constructor
  · linarith only [Real.pi_lt_d20]
  · linarith only [Real.pi_gt_d20]

/-- A first denominator with error at most ε is primitive. -/
theorem primitive {q : ℕ} {a : ℤ} {α ε : ℝ} (hq : 0 < q) (ha : 0 ≤ a)
    (he : |(q : ℝ)*α-(a : ℝ)| ≤ ε)
    (first : ∀ s : ℕ, 0 < s → s < q → ε < |(s : ℝ)*α-(round ((s : ℝ)*α) : ℝ)|) :
    Nat.Coprime a.toNat q := by
  let g := Nat.gcd a.toNat q
  change g = 1
  by_contra h
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hq
  obtain ⟨b,hb⟩ := Nat.gcd_dvd_left a.toNat q
  obtain ⟨s,hs⟩ := Nat.gcd_dvd_right a.toNat q
  change a.toNat = g*b at hb
  change q = g*s at hs
  have hs0 : 0 < s := by by_contra! hz; simp [show s = 0 by omega] at hs; omega
  have hslt : s < q := by nlinarith [show 2 ≤ g by omega]
  have hq' : (q : ℝ) = (g : ℝ)*s := by exact_mod_cast hs
  have ha' : (a : ℝ) = (g : ℝ)*b := by
    have hz : (a.toNat : ℤ) = (g : ℤ)*b := by exact_mod_cast hb
    rw [Int.toNat_of_nonneg ha] at hz
    exact_mod_cast hz
  have hid : (q : ℝ)*α-(a : ℝ) = (g : ℝ)*((s : ℝ)*α-(b : ℝ)) := by rw [hq',ha']; ring
  rw [hid, abs_mul, abs_of_nonneg (Nat.cast_nonneg g)] at he
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hnear := (first s hs0 hslt).trans_le (round_le ((s : ℝ)*α) b)
  push_cast at hnear
  nlinarith only [hnear, he, mul_nonneg (sub_nonneg.mpr hg1) (abs_nonneg ((s : ℝ)*α-b))]

/-- The Bézout coefficient is an inverse of a modulo q. -/
theorem bezout_mod {a : ℤ} {q : ℕ} (ha : 0 ≤ a) (cop : Nat.Coprime a.toNat q) :
    a*Nat.gcdA a.toNat q ≡ 1 [ZMOD q] := by
  simpa only [Int.toNat_of_nonneg ha, cop.gcd_eq_one, Nat.cast_one] using Int.gcd_a_modEq a.toNat q

/-- The negative inverse corresponds to the adjacent numerator with determinant −1. -/
theorem inverse_gap {q : ℕ} {a : ℤ} {α ε : ℝ} (hq : 0 < q) (ha : 0 ≤ a)
    (cop : Nat.Coprime a.toNat q) (hδ : 0 ≤ (q : ℝ)*α-(a : ℝ))
    (he : (q : ℝ)*α-(a : ℝ) ≤ ε) (hqe : (q : ℝ)*ε < 1)
    (first : ∀ s : ℕ, 0 < s → s < q → ε < |(s : ℝ)*α-(round ((s : ℝ)*α) : ℝ)|) :
    let t := (-Nat.gcdA a.toNat q) % (q : ℤ)
    (q : ℝ)*ε+(t : ℝ)*((q : ℝ)*α-(a : ℝ)) < 1 := by
  let t := (-Nat.gcdA a.toNat q) % (q : ℤ)
  change (q : ℝ)*ε+(t : ℝ)*_ < 1
  have hqz : 0 < (q : ℤ) := by exact_mod_cast hq
  have t0 : 0 ≤ t := Int.emod_nonneg _ hqz.ne'
  have tq : t < (q : ℤ) := Int.emod_lt_of_pos _ hqz
  by_cases ht : t = 0
  · simpa [ht] using hqe
  have hs : 0 < t.toNat := by omega
  have hsq : t.toNat < q := by omega
  have hmod : a*t ≡ -1 [ZMOD q] := by
    calc a*t ≡ a*(-Nat.gcdA a.toNat q) [ZMOD q] := (Int.mod_modEq _ _).mul_left _
         _ ≡ -1 [ZMOD q] := by simpa using (bezout_mod ha cop).neg
  obtain ⟨k,hk⟩ := Int.modEq_iff_add_fac.mp hmod
  have hk' : (-1 : ℝ) = (a : ℝ)*t+(q : ℝ)*k := by exact_mod_cast hk
  have id : (q : ℝ)*((t : ℝ)*α-(-k : ℤ)) = (t : ℝ)*((q : ℝ)*α-a)-1 := by
    push_cast
    linear_combination -hk'
  have near := (first t.toNat hs hsq).trans_le (round_le ((t.toNat : ℝ)*α) (-k))
  have tcast : (t.toNat : ℝ) = (t : ℝ) := by exact_mod_cast Int.toNat_of_nonneg t0
  rw [tcast] at near
  have htr : (t : ℝ) ≤ q := by exact_mod_cast tq.le
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have tδ := (mul_le_mul_of_nonneg_right htr hδ).trans (mul_le_mul_of_nonneg_left he hqr.le)
  have neg : (t : ℝ)*α-(-k : ℤ) ≤ 0 := by
    by_contra! pos
    linarith only [id, tδ, hqe, mul_pos hqr pos]
  rw [abs_of_nonpos neg] at near
  nlinarith only [id, mul_lt_mul_of_pos_left near hqr]

/-- Below the Dirichlet threshold, primitivity and the single inverse-residue
inequality are equivalent to minimality among all smaller denominators. -/
theorem first_iff {q : ℕ} {a : ℤ} {α ε : ℝ} (hq : 0 < q) (ha : 0 ≤ a)
    (hδ : 0 ≤ (q : ℝ)*α-(a : ℝ)) (he : (q : ℝ)*α-(a : ℝ) ≤ ε) (hqe : (q : ℝ)*ε < 1) :
    (∀ s : ℕ, 0 < s → s < q → ε < |(s : ℝ)*α-(round ((s : ℝ)*α) : ℝ)|) ↔
    Nat.Coprime a.toNat q ∧
      (q : ℝ)*ε+(((-Nat.gcdA a.toNat q) % (q : ℤ) : ℤ) : ℝ)*((q : ℝ)*α-a) < 1 := by
  constructor
  · intro first
    have cop := primitive hq ha (by rwa [abs_of_nonneg hδ]) first
    exact ⟨cop, inverse_gap hq ha cop hδ he hqe first⟩
  · rintro ⟨cop,gap⟩
    intro s hs hsq
    by_contra! bad
    let b := round ((s : ℝ)*α)
    let z := a*(s : ℤ)-(q : ℤ)*b
    let c := Nat.gcdA a.toNat q
    let δ := (q : ℝ)*α-(a : ℝ)
    have id : (z : ℝ) = (q : ℝ)*((s : ℝ)*α-b)-(s : ℝ)*δ := by dsimp [z,δ]; push_cast; ring
    change |(s : ℝ)*α-(b : ℝ)| ≤ ε at bad
    have q0 : 0 ≤ (q : ℝ) := by positivity
    have sδ : (s : ℝ)*δ ≤ (q : ℝ)*ε :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hsq.le) hδ).trans (mul_le_mul_of_nonneg_left he q0)
    have zlow : (-2 : ℝ) < z := by
      nlinarith only [id, sδ, hqe, mul_le_mul_of_nonneg_left (abs_le.mp bad).1 q0]
    have zhi : (z : ℝ) < 1 := by
      linarith only [id, hqe, mul_nonneg (Nat.cast_nonneg (α := ℝ) s) hδ,
        mul_le_mul_of_nonneg_left (abs_le.mp bad).2 q0]
    have zlo' : (-2 : ℤ) < z := by exact_mod_cast zlow
    have zhi' : z < 1 := by exact_mod_cast zhi
    have det : a*(s : ℤ) ≡ z [ZMOD q] := Int.modEq_iff_add_fac.mpr ⟨-b, by dsimp [z]; ring⟩
    have residue : (s : ℤ) ≡ c*z [ZMOD q] := by
      calc (s : ℤ) ≡ (a*c)*s [ZMOD q] := by simpa [c] using (bezout_mod ha cop).symm.mul_right (s : ℤ)
           _ = c*(a*s) := by ring
           _ ≡ c*z [ZMOD q] := det.mul_left c
    have hr := residue.eq
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hsq)] at hr
    rcases (show z = 0 ∨ z = -1 by omega) with h | h
    · rw [h] at hr; simp at hr; omega
    · rw [h, mul_neg_one] at hr
      change (q : ℝ)*ε+(((-c) % (q : ℤ) : ℤ) : ℝ)*δ < 1 at gap
      rw [← hr] at gap
      push_cast at gap
      have hz : (z : ℝ) = -1 := by exact_mod_cast h
      nlinarith only [hz, id, gap, mul_le_mul_of_nonneg_left (abs_le.mp bad).1 q0]

/-- The integer ceiling has a formula involving no real arithmetic. -/
theorem candidate_eq {n q : ℕ} {a : ℤ} (ha : 0 < a) :
    (-((48*a*((n : ℤ)^2+4)-(q : ℤ)^2*(2*(n : ℤ)^2+1)) / (48*a*(2*(n : ℤ)^2+1)))) =
      ⌈(q : ℝ)^2/(48*(a : ℝ))-((n : ℝ)^2+4)/(2*(n : ℝ)^2+1)⌉ := by
  let A : ℤ := 48*a*((n : ℤ)^2+4)-(q : ℤ)^2*(2*(n : ℤ)^2+1)
  let B : ℤ := 48*a*(2*(n : ℤ)^2+1)
  have hB : 0 < B := by dsimp [B]; positivity
  have eqn : -((q : ℝ)^2/(48*(a : ℝ))-((n : ℝ)^2+4)/(2*(n : ℝ)^2+1)) = (A : ℝ)/B := by
    dsimp [A,B]; push_cast
    field_simp; ring
  apply neg_injective
  rw [← Int.floor_neg, eqn, Int.floor_div_cast_of_nonneg hB.le, Int.floor_intCast]
  exact neg_neg _

/-- Determinant bounds relative to 113/1420, for the bounded integer sieve. -/
theorem determinant_bounds {q : ℕ} {a : ℤ} {ε : ℝ} (hq : q ≤ 1420)
    (he : ε ≤ 1/51) (hqe : (q : ℝ)*ε < 1)
    (hp : 0 ≤ (q : ℝ)*(1/(4*Real.pi))-(a : ℝ))
    (hu : (q : ℝ)*(1/(4*Real.pi))-(a : ℝ) ≤ ε) :
    let k := 113*(q : ℤ)-1420*a
    0 ≤ k ∧ k < 28 ∧ (q : ℤ)*k < 1420 := by
  let k := 113*(q : ℤ)-1420*a
  let δ := (q : ℝ)*(1/(4*Real.pi))-(a : ℝ)
  let e : ℝ := 1420*(1/(4*Real.pi))-113
  have err : 0 < e ∧ e < 1/(2*(228:ℝ)^2+1) := convergent_error
  have eqn : (k : ℝ) = 1420*δ-(q : ℝ)*e := by dsimp [k,δ,e]; push_cast; ring
  have hqr : (q : ℝ) ≤ 1420 := by exact_mod_cast hq
  have q0 := Nat.cast_nonneg (α := ℝ) q
  have hlow : (-1 : ℝ) < (k : ℝ) := by
    linarith only [eqn, hp, err.2, mul_le_mul_of_nonneg_right hqr err.1.le]
  have hle : (k : ℝ) ≤ 1420*δ := by linarith only [eqn, mul_nonneg q0 err.1.le]
  have hhi : (k : ℝ) < 28 := by linarith only [hle, hu, he]
  have hprod : (q : ℝ)*(k : ℝ) < 1420 := by
    nlinarith only [mul_le_mul_of_nonneg_left hle q0, mul_le_mul_of_nonneg_left hu q0, hqe]
  have hlow' : (-1 : ℤ) < k := by exact_mod_cast hlow
  exact ⟨by omega, by exact_mod_cast hhi, by exact_mod_cast hprod⟩

/-- Two lower fractions sharing a unimodular upper neighbor leave no room
for an intermediate first denominator with nonnegative error. -/
theorem farey_gap {q l s r : ℕ} {a A B C : ℤ} {α ε : ℝ}
    (hl : 0 < l) (hs : 0 < s) (lq : l < q) (qr : q < r)
    (left : B*(l : ℤ)-A*s = 1) (right : B*(r : ℤ)-C*s = 1)
    (el : 0 ≤ (l : ℝ)*α-A) (eu : 0 < (B : ℝ)-(s : ℝ)*α) (er : 0 ≤ (r : ℝ)*α-C)
    (hp : 0 ≤ (q : ℝ)*α-a) (he : (q : ℝ)*α-a ≤ ε)
    (first : ∀ j : ℕ, 0 < j → j < q → ε < |(j : ℝ)*α-(round ((j : ℝ)*α) : ℝ)|) : False := by
  let x := a*(l : ℤ)-A*q
  let y := B*(q : ℤ)-a*s
  let z := a*(r : ℤ)-C*q
  have nearL := (first l hl lq).trans_le (round_le ((l : ℝ)*α) A)
  rw [abs_of_nonneg el] at nearL
  have lqr : (l : ℝ) < q := by exact_mod_cast lq
  have qpos : 0 < (q : ℝ) := by exact_mod_cast hl.trans lq
  have x0 : (0 : ℝ) < x := by
    dsimp [x]; push_cast
    nlinarith only [mul_pos qpos (sub_pos.mpr (he.trans_lt nearL)),
      mul_nonneg (sub_nonneg.mpr lqr.le) hp]
  have y0 : (0 : ℝ) < y := by
    dsimp [y]; push_cast
    nlinarith only [mul_pos qpos eu, mul_nonneg (Nat.cast_nonneg (α := ℝ) s) hp]
  have xpos : (0 : ℤ) < x := by exact_mod_cast x0
  have ypos : (0 : ℤ) < y := by exact_mod_cast y0
  have coordL : (q : ℤ) = y*l+x*s := by dsimp [y,x]; linear_combination -(q : ℤ)*left
  have coordR : (q : ℤ) = y*r+z*s := by dsimp [y,z]; linear_combination -(q : ℤ)*right
  have sq : s < q := by
    have xl := mul_le_mul_of_nonneg_right (show 1 ≤ x by omega) (Nat.cast_nonneg (α := ℤ) s)
    have yl := mul_pos ypos (show 0 < (l : ℤ) by exact_mod_cast hl)
    omega
  have zneg : z ≤ -1 := by
    by_contra! h
    have yr := mul_le_mul_of_nonneg_right (show 1 ≤ y by omega) (Nat.cast_nonneg (α := ℤ) r)
    have zs := mul_nonneg (show 0 ≤ z by omega) (Nat.cast_nonneg (α := ℤ) s)
    omega
  have nearS := (first s hs sq).trans_le (round_le ((s : ℝ)*α) B)
  rw [abs_of_nonpos (by linarith only [eu])] at nearS
  have identity : (q : ℝ)*α-a = (y : ℝ)*((r : ℝ)*α-C)-(z : ℝ)*((B : ℝ)-(s : ℝ)*α) := by
    have dr : (B : ℝ)*r-(C : ℝ)*s = 1 := by exact_mod_cast right
    dsimp [y,z]; push_cast
    linear_combination -((q : ℝ)*α-a)*dr
  have zneg' : (z : ℝ) ≤ -1 := by exact_mod_cast zneg
  nlinarith only [identity, he, nearS, mul_nonneg y0.le er, mul_le_mul_of_nonneg_right zneg' eu.le]

theorem alpha_bracket : (10^20/(4*314159265358979323847) : ℝ) < 1/(4*Real.pi) ∧
    1/(4*Real.pi) < (10^20/(4*314159265358979323846) : ℝ) := by
  have h : 0 < 4*Real.pi := by positivity
  rw [lt_div_iff₀ h, div_lt_iff₀ h]
  constructor
  · linarith only [Real.pi_lt_d20]
  · linarith only [Real.pi_gt_d20]

theorem middle_denominators {q : ℕ} {a : ℤ} {ε : ℝ} (lo : 1420 < q) (hi : q < 90982559)
    (hp : 0 ≤ (q : ℝ)*(1/(4*Real.pi))-a) (he : (q : ℝ)*(1/(4*Real.pi))-a ≤ ε)
    (first : ∀ j : ℕ, 0 < j → j < q → ε < |(j : ℝ)*(1/(4*Real.pi))-(round ((j : ℝ)*(1/(4*Real.pi))) : ℝ)|) :
    q = 104703 ∨ q = 312689 ∨ q = 21677404 := by
  have cases' : q = 104703 ∨ q = 312689 ∨ q = 21677404 ∨
      (1420 < q ∧ q < 104703) ∨ (104703 < q ∧ q < 312689) ∨
      (312689 < q ∧ q < 21677404) ∨ (21677404 < q ∧ q < 90982559) := by omega
  rcases cases' with h | h | h | ⟨h,j⟩ | ⟨h,j⟩ | ⟨h,j⟩ | ⟨h,j⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  all_goals exfalso
  all_goals first
    | apply farey_gap (l := 1420) (s := 103283) (A := 113) (B := 8219) (C := 8332) _ _ h j _ _ _ _ _ hp he first
    | apply farey_gap (l := 104703) (s := 207986) (A := 8332) (B := 16551) (C := 24883) _ _ h j _ _ _ _ _ hp he first
    | apply farey_gap (l := 312689) (s := 4272943) (A := 24883) (B := 340030) (C := 1725033) _ _ h j _ _ _ _ _ hp he first
    | apply farey_gap (l := 21677404) (s := 69305155) (A := 1725033) (B := 5515129) (C := 7240162) _ _ h j _ _ _ _ _ hp he first
  all_goals first | decide | (norm_num only [Nat.cast_ofNat, Int.cast_ofNat]; linarith only [alpha_bracket.1, alpha_bracket.2])

/-- Numerators of the three intermediate candidates. -/
theorem middle_round : round (104703*((1 : ℝ)/(4*Real.pi))) = 8332 ∧
    round (312689*((1 : ℝ)/(4*Real.pi))) = 24883 ∧ round (21677404*((1 : ℝ)/(4*Real.pi))) = 1725033 := by
  refine ⟨?_,?_,?_⟩
  all_goals apply round_eq_iff.mpr; constructor <;>
    (norm_num only [Int.cast_ofNat]; linarith only [alpha_bracket.1, alpha_bracket.2])

/-- At 8301 the short signed approximation with denominator 69305155 is still available. -/
theorem upper_witness : |69305155*((1 : ℝ)/(4*Real.pi))-5515129| < 1/(2*(8301:ℝ)^2+1) := by
  rw [abs_lt]
  constructor <;> linarith only [alpha_bracket.1, alpha_bracket.2]

/-- Any counterexample survives both explicit cutoffs and violates the residual test. -/
theorem range_of_hit (small : H1) (n q : ℕ) (hn : 5 ≤ n) (hq : 0 < q) (hbound : q ≤ 2*n^2) :
    let α : ℝ := 1/(4*Real.pi)
    let N := (n : ℝ)^2
    let a := round ((q : ℝ)*α)
    let ε := 1/(2*N+1)
    |(q : ℝ)*α-(a : ℝ)| ≤ ε →
    (∀ s : ℕ, 0 < s → s < q → ε < |(s : ℝ)*α-(round ((s : ℝ)*α) : ℝ)|) →
    0 < a → 0 ≤ (q : ℝ)*α-(a : ℝ) → ∀ w : ℤ, w ≡ a*(n : ℤ)^2 [ZMOD q] →
    ((q : ℝ)^2/(48*(a : ℝ))-(N+4)/(2*N+1) ≤ (w : ℝ) ∧
      (w : ℝ) < (q : ℝ)^2/(48*(a : ℝ))+181*q/(1000*N)) →
    8301 < n ∧ 90982559 ≤ q ∧ ¬ H2 := by
  let α : ℝ := 1/(4*Real.pi)
  let N : ℝ := (n : ℝ)^2
  let a : ℤ := round ((q : ℝ)*α)
  let ε : ℝ := 1/(2*N+1)
  let R : ℝ := (q : ℝ)^2/(48*(a : ℝ))
  let E : ℝ := (N+4)/(2*N+1)
  let D : ℝ := 181*(q : ℝ)/(1000*N)
  dsimp only
  intro he first ha hp w hmod hw
  change |(q : ℝ)*α-(a : ℝ)| ≤ ε at he
  change 0 < a at ha
  change 0 ≤ (q : ℝ)*α-(a : ℝ) at hp
  change (R-E ≤ (w : ℝ) ∧ (w : ℝ) < R+D) at hw
  have hu := (abs_le.mp he).2
  have n25 : (25 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast (show 25 ≤ n^2 by nlinarith)
  have npos : 0 < N := by linarith
  have nden : 0 < 2*N+1 := by linarith
  have dpos : 0 < 48*(a : ℝ) := by exact_mod_cast (show 0 < 48*a by omega)
  have qb : (q : ℝ) ≤ 2*N := by dsimp [N]; exact_mod_cast hbound
  have qe : (q : ℝ)*ε < 1 := by
    change (q : ℝ)*(1/(2*N+1)) < 1
    rw [← div_eq_mul_one_div, div_lt_one nden]
    linarith
  have e51 : ε ≤ 1/51 := one_div_le_one_div_of_le (by norm_num) (by linarith : (51:ℝ) ≤ 2*N+1)
  have emax : E ≤ 29/51 := (div_le_iff₀ nden).mpr (by linarith)
  have dmax : D ≤ 362/1000 := (div_le_iff₀ (by positivity : 0 < 1000*N)).mpr (by linarith)
  have hR : R*(48*(a : ℝ)) = (q : ℝ)^2 := div_mul_cancel₀ _ dpos.ne'
  have up : (1000*N)*(48*(a : ℝ)*w-(q : ℝ)^2) < 181*(q : ℝ)*(48*a) := by
    have u := (lt_div_iff₀ (by positivity : 0 < 1000*N)).mp (show (w : ℝ)-R < D by linarith only [hw.2])
    rw [← hR]
    nlinarith only [mul_lt_mul_of_pos_right u dpos]
  have upper : 1000*(n : ℤ)^2*(48*a*w-(q : ℤ)^2) < 181*(q : ℤ)*(48*a) := by
    dsimp [N] at up; exact_mod_cast up
  by_cases sq : q < 90982559
  · exfalso
    apply small n q a w hq _ _ _ upper hmod
    · by_cases low : q ≤ 1420
      · exact Or.inl ⟨low, determinant_bounds low e51 qe hp hu⟩
      · have mid := middle_denominators (by omega) sq hp hu first
        rcases mid with h | h | h <;> subst q
        · exact Or.inr (Or.inl ⟨rfl, middle_round.1⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, middle_round.2.1⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, middle_round.2.2⟩))
    · have h : 51*((q : ℝ)^2-48*(a : ℝ)*w) ≤ 29*(48*a) := by
        rw [← hR]
        nlinarith only [mul_le_mul_of_nonneg_right (show R-(w : ℝ) ≤ 29/51 by linarith only [hw.1,emax]) dpos.le]
      exact_mod_cast h
    · have h : 1000*(48*(a : ℝ)*w-(q : ℝ)^2) < 362*(48*a) := by
        rw [← hR]
        nlinarith only [mul_lt_mul_of_pos_right (show (w : ℝ)-R < 362/1000 by linarith only [hw.2,dmax]) dpos]
      exact_mod_cast h
  · have qbig : 90982559 ≤ q := by omega
    have nbig : 8301 < n := by
      by_contra! hn'
      have nsmall : N ≤ (8301:ℝ)^2 := by dsimp [N]; gcongr; exact_mod_cast hn'
      have emin : 1/(2*(8301:ℝ)^2+1) ≤ ε := one_div_le_one_div_of_le nden (by linarith)
      have near := (first 69305155 (by decide) (by omega)).trans_le (round_le ((69305155:ℝ)*α) 5515129)
      change ε < |69305155*(1/(4*Real.pi))-5515129| at near
      linarith only [near, emin, upper_witness]
    have eqw : (-((48*a*((n : ℤ)^2+4)-(q : ℤ)^2*(2*(n : ℤ)^2+1)) / (48*a*(2*(n : ℤ)^2+1)))) = w := by
      rw [candidate_eq ha]
      change ⌈R-E⌉ = w
      have lo : ⌈R-E⌉ ≤ w := Int.ceil_le.mpr hw.1
      have hi : (w : ℝ) < (⌈R-E⌉ : ℝ)+1 := by
        linarith only [hw.2, Int.le_ceil (R-E), emax, dmax]
      have : w < ⌈R-E⌉+1 := by exact_mod_cast hi
      omega
    obtain ⟨cop,inv⟩ := (first_iff hq ha.le hp hu qe).mp first
    exact ⟨nbig, qbig, fun large => large n q a nbig qbig hbound ha cop hp hu inv (eqw ▸ upper) (eqw ▸ hmod)⟩

theorem main : H1 → H2 → OMA.R_OeisA64313_conjecture_R2.H1 := by
  intro small large n q hn hq hbound
  dsimp only
  intro he first ha hp w hmod hw
  exact (range_of_hit small n q hn hq hbound he first ha hp w hmod hw).2.2 large

end OMA.R_OeisA64313_conjecture_R2_H1_R1
