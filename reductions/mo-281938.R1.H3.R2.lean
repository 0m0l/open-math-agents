import OMAReductions.R_mo_281938_R1
import Mathlib

/-!
# Integer power bounds for simultaneous superior highly composite thresholds

An equality of critical exponents at two distinct bases forces two strict
inequalities between integer powers. The bounds follow from the strict
monotonicity of two rescalings of the logarithmic jump.
-/

namespace OMA.R_mo_281938_R1_H3_R2

open Real Set

private theorem log_jump_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => log (t + 1) - log t) ((x + 1)⁻¹ - x⁻¹) x := by
  have hx1 : x + 1 ≠ 0 := by linarith
  have h₁ : HasDerivAt (fun t : ℝ => log (t + 1)) (x + 1)⁻¹ x := by
    simpa [one_div] using ((hasDerivAt_id x).add_const 1).log hx1
  have h₂ : HasDerivAt (fun t : ℝ => log t) x⁻¹ x := Real.hasDerivAt_log hx.ne'
  exact h₁.sub h₂

private theorem jump_lower {x : ℝ} (hx : 0 < x) :
    1 / (x + 1) < log (x + 1) - log x := by
  have hx1 : 0 < x + 1 := by linarith
  have ht : x / (x + 1) < 1 := (div_lt_one hx1).2 (by linarith)
  have h := log_lt_sub_one_of_pos (div_pos hx hx1) ht.ne
  rw [log_div hx.ne' hx1.ne'] at h
  have he : x / (x + 1) - 1 = -(1 / (x + 1)) := by field_simp; ring
  linarith

private theorem jump_upper {x : ℝ} (hx : 0 < x) :
    2 * (log (x + 1) - log x) < (2*x + 1) / (x*(x + 1)) := by
  have hx1 : 0 < x + 1 := by linarith
  have ht : 1 < (x + 1) / x := (one_lt_div hx).2 (by linarith)
  have h := Real.self_lt_sinh_iff.mpr (Real.log_pos ht)
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log (by linarith : 0 < (x+1)/x)] at h
  rw [log_div hx1.ne' hx.ne'] at h
  have he : (x+1)/x - ((x+1)/x)⁻¹ = (2*x+1)/(x*(x+1)) := by
    field_simp
    ring
  linarith

theorem exponent_log_increasing :
    StrictMonoOn (fun x : ℝ => x*(log (x + 1) - log x)) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · intro x hx
    exact ((hasDerivAt_id x).mul (log_jump_deriv hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [isOpen_Ioi.interior_eq] at hx
    have hx0 : 0 < x := hx
    change 0 < deriv (id * (fun t : ℝ => log (t + 1) - log t)) x
    rw [((hasDerivAt_id x).mul (log_jump_deriv hx0)).deriv]
    have he : x * ((x+1)⁻¹ - x⁻¹) = -(1/(x+1)) := by
      field_simp [ne_of_gt hx0, show x+1 ≠ 0 by linarith]
      ring
    simp only [id_eq, one_mul] at *
    linarith [jump_lower hx0]

theorem centered_exponent_log_decreasing :
    StrictAntiOn (fun x : ℝ => (2*x+1)*(log (x + 1) - log x)) (Ioi 0) := by
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => 2*t+1) 2 x := by
    simpa using (((hasDerivAt_id x).const_mul 2).add_const 1)
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
  · intro x hx
    exact ((hd x).mul (log_jump_deriv hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [isOpen_Ioi.interior_eq] at hx
    have hx0 : 0 < x := hx
    change deriv ((fun t : ℝ => 2*t+1) * (fun t : ℝ => log (t + 1) - log t)) x < 0
    rw [((hd x).mul (log_jump_deriv hx0)).deriv]
    have he : (2*x+1) * ((x+1)⁻¹ - x⁻¹) = -((2*x+1)/(x*(x+1))) := by
      field_simp [ne_of_gt hx0, show x+1 ≠ 0 by linarith]
      ring
    linarith [jump_upper hx0]

private theorem log_at_threshold {p a : ℕ} {ε : ℝ} (hp : 0 < p) (ha : 0 < a)
    (h : (p : ℝ) ^ ε = ((a : ℝ) + 1) / a) :
    ε * log p = log ((a : ℝ)+1) - log a := by
  have h' := congrArg Real.log h
  rw [Real.log_rpow (by exact_mod_cast hp),
    Real.log_div (by positivity) (by exact_mod_cast ha.ne')] at h'
  exact h'

private theorem nat_pow_lt_of_log_lt {p q i j : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h : (i : ℝ) * log p < (j : ℝ) * log q) : p^i < q^j := by
  have hlog : log ((p : ℝ)^i) < log ((q : ℝ)^j) := by simpa only [log_pow] using h
  have hpq : (p : ℝ)^i < (q : ℝ)^j := (log_lt_log_iff (by positivity) (by positivity)).1 hlog
  exact_mod_cast hpq

/-- Strict integer-power tests for a collision at two ordered bases. -/
theorem necessary_power_window {p q a b : ℕ} {ε : ℝ}
    (hp : 0 < p) (hpq : p < q) (ha : 0 < a) (hb : 0 < b) (he : 0 < ε)
    (hpa : (p : ℝ)^ε = ((a : ℝ)+1)/a) (hqb : (q : ℝ)^ε = ((b : ℝ)+1)/b) :
    b < a ∧ q^b < p^a ∧ p^(2*a+1) < q^(2*b+1) := by
  have hq := hp.trans hpq
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hba : b < a := by
    by_contra! hab
    have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
    have hlt := Real.rpow_lt_rpow (show (0 : ℝ) ≤ p by positivity)
      (show (p : ℝ) < q by exact_mod_cast hpq) he
    rw [hpa, hqb, div_lt_div_iff₀ haR hbR] at hlt
    nlinarith
  have hbaR : (b : ℝ) < a := by exact_mod_cast hba
  have la := log_at_threshold hp ha hpa
  have lb := log_at_threshold hq hb hqb
  have h₁ := exponent_log_increasing hbR haR hbaR
  have h₂ := centered_exponent_log_decreasing hbR haR hbaR
  change (b:ℝ)*(log ((b:ℝ)+1)-log b) < (a:ℝ)*(log ((a:ℝ)+1)-log a) at h₁
  change (2*(a:ℝ)+1)*(log ((a:ℝ)+1)-log a) < (2*(b:ℝ)+1)*(log ((b:ℝ)+1)-log b) at h₂
  rw [← la, ← lb] at h₁ h₂
  refine ⟨hba, nat_pow_lt_of_log_lt hq hp ?_, nat_pow_lt_of_log_lt hp hq ?_⟩
  · apply (mul_lt_mul_iff_right₀ he).mp
    linarith only [h₁]
  · push_cast
    apply (mul_lt_mul_iff_right₀ he).mp
    linarith only [h₂]

/-- Compare a critical exponent with a rational number using natural powers alone. -/
private theorem threshold_cuts {p a u v : ℕ} {ε : ℝ} (hp : 1 < p)
    (ha : 0 < a) (hv : 0 < v) (h : (p:ℝ)^ε = ((a:ℝ)+1)/a) :
    ((u:ℝ)/v < ε ↔ p^u * a^v < (a+1)^v) ∧
    (ε < (u:ℝ)/v ↔ (a+1)^v < p^u * a^v) := by
  have hpR : (1:ℝ) < p := by exact_mod_cast hp
  have hvR : (0:ℝ) < v := by exact_mod_cast hv
  have haR : (0:ℝ) < a := by exact_mod_cast ha
  have hs : (p:ℝ) ^ (ε*(v:ℝ)) = ((a:ℝ)+1)^v / (a:ℝ)^v := by
    rw [Real.rpow_mul (by positivity), Real.rpow_natCast, h, div_pow]
  constructor
  · rw [div_lt_iff₀ hvR, ← Real.rpow_lt_rpow_left_iff hpR, hs,
      Real.rpow_natCast, lt_div_iff₀ (pow_pos haR v)]
    norm_cast
  · rw [lt_div_iff₀ hvR, ← Real.rpow_lt_rpow_left_iff hpR, hs,
      Real.rpow_natCast, div_lt_iff₀ (pow_pos haR v)]
    norm_cast

/-- A checked rational separator excludes a shared jump without evaluating a logarithm. -/
theorem no_collision_of_separator {p q a b u v : ℕ} {ε : ℝ}
    (hp : 1 < p) (hq : 1 < q) (ha : 0 < a) (hb : 0 < b) (hv : 0 < v)
    (sep : (p^u * a^v < (a+1)^v ∧ (b+1)^v < q^u * b^v) ∨
      ((a+1)^v < p^u * a^v ∧ q^u * b^v < (b+1)^v))
    (hpa : (p:ℝ)^ε = ((a:ℝ)+1)/a) : (q:ℝ)^ε ≠ ((b:ℝ)+1)/b := by
  intro hqb
  obtain ⟨pl, pu⟩ := threshold_cuts (u := u) hp ha hv hpa
  obtain ⟨ql, qu⟩ := threshold_cuts (u := u) hq hb hv hqb
  rcases sep with h | h
  · exact (lt_asymm (pl.2 h.1)) (qu.2 h.2)
  · exact (lt_asymm (ql.2 h.2)) (pu.2 h.1)

/- Each row stores a prime, its denominator, and strict lower and upper
rational bounds for the critical exponent. The endpoints between neighboring
rows coincide. All powers and all comparisons in the certificate are natural. -/
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem finite_windows :
    ∃ rows : List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)),
      (∀ p : Fin 20, ∀ a : Fin 17, p.val.Prime → 0 < a.val →
        (p.val,a.val) ∈ rows.map Prod.fst) ∧
      (∀ row ∈ rows, 0 < row.2.1.2 ∧ 0 < row.2.2.2 ∧
        row.1.1^row.2.1.1 * row.1.2^row.2.1.2 < (row.1.2+1)^row.2.1.2 ∧
        (row.1.2+1)^row.2.2.2 < row.1.1^row.2.2.1 * row.1.2^row.2.2.2) ∧
      rows.Pairwise (fun x y => x.2.2.1*y.2.1.2 ≤ y.2.1.1*x.2.2.2) := by
  let rows : List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) := [
    ((19,16), (0,1), (1,47)),
    ((17,16), (1,47), (1,46)),
    ((19,15), (1,46), (1,44)),
    ((17,15), (1,44), (1,43)),
    ((19,14), (1,43), (2,85)),
    ((13,16), (2,85), (1,42)),
    ((17,14), (1,42), (1,40)),
    ((13,15), (1,40), (15,596)),
    ((19,13), (15,596), (3,119)),
    ((11,16), (3,119), (1,39)),
    ((17,13), (1,39), (1,38)),
    ((13,14), (1,38), (6,223)),
    ((11,15), (6,223), (1,37)),
    ((19,12), (1,37), (1,36)),
    ((17,12), (1,36), (1,35)),
    ((11,14), (1,35), (3,104)),
    ((13,13), (3,104), (1,34)),
    ((19,11), (1,34), (1,33)),
    ((17,11), (1,33), (2,65)),
    ((11,13), (2,65), (3,97)),
    ((7,16), (3,97), (11,353)),
    ((13,12), (11,353), (1,31)),
    ((19,10), (1,31), (2,61)),
    ((7,15), (2,61), (1,30)),
    ((11,12), (1,30), (4,119)),
    ((17,10), (4,119), (2,59)),
    ((13,11), (2,59), (1,29)),
    ((7,14), (1,29), (1,28)),
    ((19,9), (1,28), (3,83)),
    ((11,11), (3,83), (1,27)),
    ((13,10), (1,27), (10,269)),
    ((17,9), (10,269), (3,80)),
    ((5,16), (3,80), (2,53)),
    ((7,13), (2,53), (1,26)),
    ((11,10), (1,26), (1,25)),
    ((19,8), (1,25), (17,424)),
    ((5,15), (17,424), (2,49)),
    ((13,9), (2,49), (3,73)),
    ((7,12), (3,73), (4,97)),
    ((17,8), (4,97), (1,24)),
    ((5,14), (1,24), (1,23)),
    ((11,9), (1,23), (2,45)),
    ((7,11), (2,45), (3,67)),
    ((19,7), (3,67), (1,22)),
    ((13,8), (1,22), (4,87)),
    ((5,13), (4,87), (2,43)),
    ((17,7), (2,43), (1,21)),
    ((7,10), (1,21), (5,102)),
    ((11,8), (5,102), (3,61)),
    ((5,12), (3,61), (1,20)),
    ((13,7), (1,20), (5,96)),
    ((19,6), (5,96), (1,19)),
    ((5,11), (1,19), (17,314)),
    ((7,9), (17,314), (5,92)),
    ((17,6), (5,92), (3,55)),
    ((3,16), (3,55), (1,18)),
    ((11,7), (1,18), (2,35)),
    ((3,15), (2,35), (1,17)),
    ((5,10), (1,17), (3,50)),
    ((13,6), (3,50), (5,83)),
    ((7,8), (5,83), (2,33)),
    ((19,5), (2,33), (1,16)),
    ((3,14), (1,16), (3,47)),
    ((11,6), (3,47), (11,171)),
    ((17,5), (11,171), (2,31)),
    ((5,9), (2,31), (1,15)),
    ((3,13), (1,15), (3,44)),
    ((7,7), (3,44), (2,29)),
    ((13,5), (2,29), (1,14)),
    ((3,12), (1,14), (3,41)),
    ((5,8), (3,41), (2,27)),
    ((19,4), (2,27), (6,79)),
    ((11,5), (6,79), (1,13)),
    ((17,4), (1,13), (3,38)),
    ((3,11), (3,38), (8,101)),
    ((7,6), (8,101), (2,25)),
    ((5,7), (2,25), (1,12)),
    ((3,10), (1,12), (2,23)),
    ((13,4), (2,23), (9,103)),
    ((2,16), (9,103), (1,11)),
    ((11,4), (1,11), (27,290)),
    ((2,15), (27,290), (7,75)),
    ((7,5), (7,75), (2,21)),
    ((5,6), (2,21), (7,73)),
    ((3,9), (7,73), (3,31)),
    ((19,3), (3,31), (5,51)),
    ((2,14), (5,51), (1,10)),
    ((17,3), (1,10), (2,19)),
    ((2,13), (2,19), (3,28)),
    ((3,8), (3,28), (1,9)),
    ((13,3), (1,9), (6,53)),
    ((5,5), (6,53), (4,35)),
    ((7,4), (4,35), (3,26)),
    ((2,12), (3,26), (2,17)),
    ((11,3), (2,17), (3,25)),
    ((3,7), (3,25), (1,8)),
    ((2,11), (1,8), (2,15)),
    ((2,10), (2,15), (15,109)),
    ((19,2), (15,109), (4,29)),
    ((5,4), (4,29), (5,36)),
    ((3,6), (5,36), (1,7)),
    ((17,2), (1,7), (5,34)),
    ((7,3), (5,34), (3,20)),
    ((2,9), (3,20), (2,13)),
    ((13,2), (2,13), (4,25)),
    ((3,5), (4,25), (1,6)),
    ((11,2), (1,6), (9,53)),
    ((2,8), (9,53), (3,17)),
    ((5,3), (3,17), (2,11)),
    ((2,7), (2,11), (1,5)),
    ((3,4), (1,5), (5,24)),
    ((7,2), (5,24), (2,9)),
    ((2,6), (2,9), (3,13)),
    ((19,1), (3,13), (5,21)),
    ((17,1), (5,21), (1,4)),
    ((5,2), (1,4), (6,23)),
    ((3,3), (6,23), (11,42)),
    ((2,5), (11,42), (4,15)),
    ((13,1), (4,15), (2,7)),
    ((11,1), (2,7), (3,10)),
    ((2,4), (3,10), (1,3)),
    ((7,1), (1,3), (4,11)),
    ((3,2), (4,11), (2,5)),
    ((2,3), (2,5), (3,7)),
    ((5,1), (3,7), (1,2)),
    ((2,2), (1,2), (3,5)),
    ((3,1), (3,5), (2,3)),
    ((2,1), (2,3), (2,1))
  ]
  exact ⟨rows, by decide, by decide +kernel, by decide⟩

/-- No two distinct primes up to 19 share a critical exponent with
denominators from 1 through 16. -/
theorem small_prime_grid {p q a b : ℕ} {ε : ℝ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hp' : p ≤ 19) (hq' : q ≤ 19)
    (ha : 0 < a) (hb : 0 < b) (ha' : a ≤ 16) (hb' : b ≤ 16)
    (hpa : (p:ℝ)^ε = ((a:ℝ)+1)/a) : (q:ℝ)^ε ≠ ((b:ℝ)+1)/b := by
  intro hqb
  obtain ⟨rows, covers, bounds, sorted⟩ := finite_windows
  obtain ⟨x,hx,hpx⟩ := List.mem_map.1 (covers ⟨p,by omega⟩ ⟨a,by omega⟩ hp ha)
  obtain ⟨y,hy,hqy⟩ := List.mem_map.1 (covers ⟨q,by omega⟩ ⟨b,by omega⟩ hq hb)
  have inside {P A : ℕ} (hP : P.Prime) (hA : 0 < A)
      (jump : (P:ℝ)^ε = ((A:ℝ)+1)/A)
      (row : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) (mem : row ∈ rows)
      (hpair : row.1 = (P,A)) :
      (row.2.1.1:ℝ)/row.2.1.2 < ε ∧ ε < (row.2.2.1:ℝ)/row.2.2.2 := by
    obtain ⟨hs,ht,lo,hi⟩ := bounds row mem
    rw [hpair] at lo hi
    exact ⟨((threshold_cuts hP.one_lt hA hs jump).1).2 lo,
      ((threshold_cuts hP.one_lt hA ht jump).2).2 hi⟩
  have xi := inside hp ha hpa x hx hpx
  have yi := inside hq hb hqb y hy hqy
  obtain ⟨i,hi⟩ := List.mem_iff_get.1 hx
  obtain ⟨j,hj⟩ := List.mem_iff_get.1 hy
  have nij : i ≠ j := by
    rintro rfl
    have eqxy := hi.symm.trans hj
    have hpair : (p,a) = (q,b) := hpx.symm.trans ((congrArg Prod.fst eqxy).trans hqy)
    exact hpq (congrArg Prod.fst hpair)
  have separate {u v : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)}
      (hu : u ∈ rows) (hv : v ∈ rows)
      (order : u.2.2.1 * v.2.1.2 ≤ v.2.1.1 * u.2.2.2) :
      (u.2.2.1:ℝ)/u.2.2.2 ≤ (v.2.1.1:ℝ)/v.2.1.2 := by
    apply (div_le_div_iff₀ (by exact_mod_cast (bounds u hu).2.1)
      (by exact_mod_cast (bounds v hv).1)).2
    exact_mod_cast order
  rcases lt_or_gt_of_ne nij with h | h
  · have ord := List.pairwise_iff_get.1 sorted i j h
    rw [hi,hj] at ord
    exact (not_lt_of_ge (separate hx hy ord)) (yi.1.trans xi.2)
  · have ord := List.pairwise_iff_get.1 sorted j i h
    rw [hi,hj] at ord
    exact (not_lt_of_ge (separate hy hx ord)) (xi.1.trans yi.2)


/-- Arithmetic separators for base two in the remaining integer power window. -/
def H1 : Prop :=
  ∀ q a b : ℕ, q.Prime → 2 < q → 0 < b → b < a →
    q^b < 2^a → 2^(2*a+1) < q^(2*b+1) → (19 < q ∨ 16 < a) →
    ∃ u v : ℕ, 0 < v ∧
      ((2^u * a^v < (a+1)^v ∧ (b+1)^v < q^u * b^v) ∨
       ((a+1)^v < 2^u * a^v ∧ q^u * b^v < (b+1)^v))

/-- Arithmetic separators for two odd primes in the remaining integer power window. -/
def H2 : Prop :=
  ∀ p q a b : ℕ, p.Prime → q.Prime → 2 < p → p < q → 0 < b → b < a →
    q^b < p^a → p^(2*a+1) < q^(2*b+1) → (19 < q ∨ 16 < a) →
    ∃ u v : ℕ, 0 < v ∧
      ((p^u * a^v < (a+1)^v ∧ (b+1)^v < q^u * b^v) ∨
       ((a+1)^v < p^u * a^v ∧ q^u * b^v < (b+1)^v))

theorem main : H1 → H2 → OMA.R_mo_281938_R1.H3 := by
  intro evenBase oddBases
  have ordered {p q a b : ℕ} {ε : ℝ}
      (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (ha : 0 < a) (hb : 0 < b)
      (he : 0 < ε) (hpa : (p:ℝ)^ε = ((a:ℝ)+1)/a) (hqb : (q:ℝ)^ε = ((b:ℝ)+1)/b) :
      False := by
    obtain ⟨hba,lo,hi⟩ := necessary_power_window hp.pos hpq ha hb he hpa hqb
    by_cases large : 19 < q ∨ 16 < a
    · obtain ⟨u,v,hv,cut⟩ : ∃ u v : ℕ, 0 < v ∧
          ((p^u*a^v < (a+1)^v ∧ (b+1)^v < q^u*b^v) ∨
           ((a+1)^v < p^u*a^v ∧ q^u*b^v < (b+1)^v)) := by
        rcases eq_or_lt_of_le hp.two_le with h | h
        · subst p
          exact evenBase q a b hq hpq hb hba lo hi large
        · exact oddBases p q a b hp hq h hpq hb hba lo hi large
      exact no_collision_of_separator hp.one_lt hq.one_lt ha hb hv cut hpa hqb
    · exact small_prime_grid hp hq hpq.ne (by omega) (by omega) ha hb
        (by omega) (by omega) hpa hqb
  intro p q a b hp hq hpq ha hb ε he _ hpa hqb
  rcases lt_or_gt_of_ne hpq with h | h
  · exact ordered hp hq h ha hb he hpa hqb
  · exact ordered hq hp h hb ha he hqb hpa

end OMA.R_mo_281938_R1_H3_R2
