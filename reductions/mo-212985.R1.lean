import OMAStatements.S_mo_212985

/-!
For a common prefix with triangular endpoint t and nonprime endpoint b,
write h = b-t and j = b+t+1. Then hj is twice the prime sum through b.
When hj divides h²+j²-1, Vieta descent generates both factors from (0,1).
For a nonintegral quotient a, Legendre's approximation theorem recovers
j/h as a convergent of the larger root of X²-aX+1. Its scale is determined
by the reduced denominator of a.
The problem statement and earlier bounded certificates are due to @athemiz.
-/

namespace OMA.R_mo_212985_R1

open OMA.S_mo_212985

/-- The reverse move replaces j by (h²-1)/j, an integer in [0,h)
whenever the coefficient is integral and h is positive. -/
private theorem from_orbit (a h j : ℤ) (hh : 0 ≤ h) (hj : h < j)
    (eqn : h ^ 2 + j ^ 2 - a * h * j = 1) :
    ∃ n : ℕ, ((fun q : ℤ × ℤ => (q.2, a * q.2 - q.1))^[n]) (0, 1) = (h, j) := by
  by_cases hz : h = 0
  · subst h
    have : j = 1 := by nlinarith [sq_nonneg (j - 1)]
    subst j
    exact ⟨0, rfl⟩
  · have hpos : 1 ≤ h := by omega
    let r := a * h - j
    have prod : r * j = h ^ 2 - 1 := by dsimp [r]; linear_combination -eqn
    have hr : 0 ≤ r := by
      by_contra! neg
      have := mul_neg_of_neg_of_pos neg (show 0 < j by omega)
      nlinarith [sq_nonneg (h - 1)]
    have small : r < h := by
      by_contra! le
      have := mul_le_mul_of_nonneg_right le (show 0 ≤ j by omega)
      nlinarith [mul_pos (show 0 < h by omega) (sub_pos.mpr hj)]
    have prev : r ^ 2 + h ^ 2 - a * r * h = 1 := by
      dsimp [r]
      linear_combination eqn
    obtain ⟨n, hn⟩ := from_orbit a r h hr small prev
    refine ⟨n + 1, ?_⟩
    rw [Function.iterate_succ_apply', hn]
    change (h, a * h - r) = (h, j)
    dsimp [r]
    congr 1
    ring
termination_by h.toNat
decreasing_by omega

private theorem twice_interval (n : ℕ) :
    2 * (∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), i) = (n : ℤ) * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have top : Finset.Icc (1 : ℤ) ((n : ℤ) + 1) =
        insert ((n : ℤ) + 1) (Finset.Icc 1 (n : ℤ)) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [Nat.cast_succ, top, Finset.sum_insert (by simp)]
    linarith only [ih]

private theorem twice_interval_int (b : ℤ) (hb : 0 ≤ b) :
    2 * (∑ i ∈ Finset.Icc 1 b, i) = b * (b + 1) := by
  simpa only [Int.toNat_of_nonneg hb] using twice_interval b.toNat

private theorem prime_lower {b l : ℤ} (hl : l ≤ 2) (hb : 2 ≤ b) :
    2 ≤ ∑ i ∈ (Finset.Icc l b).filter (fun i : ℤ => i.toNat.Prime), i := by
  apply Finset.single_le_sum (f := fun i : ℤ => i) (a := 2)
  · intro i hi
    have hp := (Finset.mem_filter.mp hi).2.two_le
    omega
  · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl, hb⟩, by decide⟩

private theorem endpoint_spread {b t s : ℤ} (ht : 2 ≤ t)
    (hts : (∑ i ∈ Finset.Icc 1 t, i) = s)
    (hbs : s = ∑ i ∈ (Finset.Icc 1 b).filter (fun i : ℤ => ¬i.toNat.Prime), i) :
    b ≤ 2 * t + 1 := by
  by_contra! bad
  let f : ℤ → ℤ := fun i => 2 * (i + 1)
  have incl : (Finset.Icc 1 t).image f ⊆
      (Finset.Icc 1 b).filter (fun i : ℤ => ¬i.toNat.Prime) := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨lo, top⟩ := Finset.mem_Icc.mp hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
    · dsimp [f]; omega
    · dsimp [f]; omega
    · apply Nat.not_prime_of_dvd_of_lt (m := 2) _ (by decide)
      · dsimp [f]; omega
      · refine ⟨(i + 1).toNat, ?_⟩
        dsimp [f]; omega
  have larger : s < ∑ i ∈ Finset.Icc 1 t, f i := by
    rw [← hts]
    apply Finset.sum_lt_sum
    · intro i hi
      have := (Finset.mem_Icc.mp hi).1
      dsimp [f]; omega
    · exact ⟨1, Finset.mem_Icc.mpr ⟨by decide, by omega⟩, by decide⟩
  have bound : (∑ i ∈ (Finset.Icc 1 t).image f, i) ≤ s := by
    rw [hbs]
    apply Finset.sum_le_sum_of_subset_of_nonneg incl
    intro y hy _
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).1
    omega
  rw [Finset.sum_image (by intro i _ j _ he; dsimp [f] at he; omega)] at bound
  omega

/-- At a solution of the norm equation, the reduced ratio j/h satisfies
Legendre's strict error bound for the larger root of X²-aX+1. -/
private theorem approximation_index (a q : ℚ) (h j : ℝ)
    (hmin : 1 ≤ h) (large : 5 * h < 2 * j) (den : (q.den : ℝ) ≤ h)
    (ratio : (q : ℝ) * h = j) (norm : h^2 + j^2 - (a : ℝ)*h*j = 1) :
    5 < 2 * a ∧ ∃ n : ℕ, q = (((a : ℝ) + Real.sqrt ((a : ℝ)^2 - 4)) / 2).convergent n := by
  let l := ((a : ℝ) + Real.sqrt ((a : ℝ)^2 - 4)) / 2
  let m := ((a : ℝ) - Real.sqrt ((a : ℝ)^2 - 4)) / 2
  have jp : 0 < j := by linarith
  have ah : j ≤ (a : ℝ) * h := by
    apply (mul_le_mul_iff_left₀ jp).mp
    nlinarith [sq_nonneg (h - 1)]
  have amin : (5 : ℝ) / 2 < a := by
    by_contra! neg
    have := mul_le_mul_of_nonneg_right neg (show 0 ≤ h by linarith)
    linarith
  have root := Real.sq_sqrt (show 0 ≤ (a : ℝ)^2 - 4 by nlinarith [sq_nonneg ((a : ℝ) - 2)])
  have rootbig : (a : ℝ) - 1 < Real.sqrt ((a : ℝ)^2 - 4) := by
    by_contra! le
    have := sq_le_sq' (by linarith [Real.sqrt_nonneg ((a : ℝ)^2 - 4)] :
                -((a : ℝ) - 1) ≤ Real.sqrt ((a : ℝ)^2 - 4)) le
    nlinarith only [this, root, amin]
  have msmall : m < 1 / 2 := by dsimp [m]; linarith
  have second : 2 * h < j - m*h := by
    have := mul_lt_mul_of_pos_right msmall (show 0 < h by linarith)
    linarith
  have sumroots : l + m = a := by dsimp [l, m]; ring
  have prodroots : l * m = 1 := by dsimp [l, m]; nlinarith only [root]
  have product : (j - l*h)*(j - m*h) = 1 := by
    calc
      _ = j^2 - (l+m)*h*j + (l*m)*h^2 := by ring
      _ = 1 := by rw [sumroots, prodroots]; linarith only [norm]
  have first : 0 < j - l*h := by
    exact pos_of_mul_pos_left (by linarith only [product] : 0 < (j - l*h)*(j-m*h))
      (by linarith : 0 ≤ j-m*h)
  have side : l < (q : ℝ) := by
    apply (mul_lt_mul_iff_left₀ (show 0 < h by linarith)).mp
    rw [ratio]
    linarith
  have err : ((q : ℝ) - l) * (2 * h^2) < 1 := by
    calc
      _ = (j - l*h)*(2*h) := by rw [← ratio]; ring
      _ < (j - l*h)*(j - m*h) := mul_lt_mul_of_pos_left second first
      _ = 1 := product
  refine ⟨?_, ?_⟩
  · exact_mod_cast (show (5 : ℝ) < 2 * a by linarith only [amin])
  apply Real.exists_rat_eq_convergent
  change |l - (q : ℝ)| < _
  rw [abs_of_neg (sub_neg.mpr side)]
  apply (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (q.den : ℝ)^2)).mpr
  have dsq : (q.den : ℝ)^2 ≤ h^2 := by gcongr
  have := mul_le_mul_of_nonneg_left (show 2 * (q.den : ℝ)^2 ≤ 2*h^2 by linarith)
    (sub_nonneg.mpr side.le)
  linarith only [this, err]

/-- Recover the positive common scale from the reduced trace and the
numerator and denominator of a single convergent. -/
private theorem scaled_convergent {h j : ℤ} (hp : 0 < h) (spread : 5*h < 2*j)
    (nonintegral : ¬ h*j ∣ h^2+j^2-1) :
    ∃ a : ℚ, 1 < a.den ∧ 5 < 2*a ∧ ∃ (n : ℕ) (g : ℤ),
      let q := (((a : ℝ) + Real.sqrt ((a : ℝ)^2 - 4)) / 2).convergent n
      0 < g ∧ h = g*q.den ∧ j = g*q.num ∧
        g^2 * ((a.den : ℤ)*((q.den : ℤ)^2+q.num^2) - a.num*(q.den : ℤ)*q.num) = a.den := by
  have jp : 0 < j := by omega
  let a := Rat.divInt (h^2+j^2-1) (h*j)
  let q := Rat.divInt j h
  obtain ⟨c, hnum, hden⟩ := Rat.num_den_mk (q := a) (mul_pos hp jp).ne' rfl
  have notone : 1 < a.den := by
    by_contra! small
    have pos := a.pos
    have one : a.den = 1 := by omega
    have hc : h*j = c := by simpa only [one, Nat.cast_one, mul_one] using hden
    exact nonintegral ⟨a.num, hc.symm ▸ hnum⟩
  have cleared : (a.den : ℤ)*(h^2+j^2-1) = a.num*(h*j) := by
    rw [hnum, hden]
    ring
  obtain ⟨g, hgnum, hgden⟩ := Rat.num_den_mk (q := q) hp.ne' rfl
  have gp : 0 < g := by
    by_contra! neg
    have := mul_nonpos_of_nonpos_of_nonneg neg (Int.natCast_nonneg q.den)
    omega
  have dle : (q.den : ℤ) ≤ h := by
    rw [hgden]
    nlinarith [mul_nonneg (by omega : 0 ≤ g - 1) (Int.natCast_nonneg q.den)]
  have ratio : (q : ℝ) * h = j := by
    dsimp [q]
    rw [Rat.divInt_eq_div]
    push_cast
    field_simp
  have norm : (h : ℝ)^2 + (j : ℝ)^2 - (a : ℝ) * h * j = 1 := by
    dsimp [a]
    rw [Rat.divInt_eq_div]
    push_cast
    field_simp
    ring
  obtain ⟨abound, n, hn⟩ := approximation_index a q h j (by exact_mod_cast (show 1 ≤ h by omega))
    (by exact_mod_cast spread) (by exact_mod_cast dle) ratio norm
  refine ⟨a, notone, abound, n, g, ?_⟩
  dsimp only
  rw [← hn]
  refine ⟨gp, hgden, hgnum, ?_⟩
  rw [hgden, hgnum] at cleared
  linear_combination cleared

private theorem member28 : (28 : ℤ) ∈ integerSums ∩ nonprimeSums ∩ primeSums := by
  exact ⟨⟨⟨7, by decide⟩, ⟨9, by decide, by decide⟩⟩, ⟨11, by decide, by decide⟩⟩

/-- Exclude the lower prime-sum identity on the integral recurrence, without
an upper prime endpoint. Only opposite-parity factors represent integer endpoints. -/
def H1 : Prop :=
  ∀ (a : ℤ), 3 ≤ a → ∀ n : ℕ,
    let z := ((fun q : ℤ × ℤ => (q.2, a * q.2 - q.1))^[n]) (0, 1)
    let b := (z.1 + z.2 - 1) / 2
    0 < z.1 → Odd (z.1 + z.2) → ¬ b.toNat.Prime →
      2 * (∑ i ∈ (Finset.Icc 1 b).filter (fun i : ℤ => i.toNat.Prime), i) ≠ z.1 * z.2

/-- For a nonintegral coefficient, enumerate convergents of its larger
quadratic root. The norm equality fixes at most one positive integer
scale g for each convergent. Check both prime prefixes on these pairs. -/
def H2 : Prop :=
  ∀ a : ℚ, 1 < a.den → 5 < 2 * a → ∀ n : ℕ,
    let q := (((a : ℝ) + Real.sqrt ((a : ℝ)^2 - 4)) / 2).convergent n
    ∀ g : ℤ, 0 < g →
    g ^ 2 * ((a.den : ℤ) * ((q.den : ℤ)^2 + q.num^2) - a.num * (q.den : ℤ) * q.num) = a.den →
    let h := g * (q.den : ℤ)
    let j := g * q.num
    let b := (h + j - 1) / 2
    0 < h → h < j → Odd (h + j) → ¬ b.toNat.Prime →
    2 * (∑ i ∈ (Finset.Icc 1 b).filter (fun i : ℤ => i.toNat.Prime), i) = h * j →
    ((j - h) ^ 2 - 1) / 8 ∈ primeSums → ((j - h) ^ 2 - 1) / 8 = 28

theorem main : H1 → H2 → type_of% @OMA.S_mo_212985.main := by
  intro orbit other
  apply Set.ext
  intro s
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨⟨t, ht⟩, b, hbnp, hb⟩, hprime⟩
    change (∑ i ∈ Finset.Icc 1 t, i) = s at ht
    have hs : 2 ≤ s := by
      obtain ⟨p, hp, he⟩ := hprime
      rw [he]
      have hp2 := hp.two_le
      exact prime_lower (by decide) (by omega)
    have tpos : 0 ≤ t := by
      by_contra! hn
      rw [Finset.Icc_eq_empty_of_lt (by omega : t < 1), Finset.sum_empty] at ht
      omega
    have bpos : 2 ≤ b := by
      by_contra! hn
      by_cases he : b = 1
      · subst b
        have : s = 1 := hb.trans (by decide)
        omega
      · rw [Finset.Icc_eq_empty_of_lt (by omega : b < 1)] at hb
        simp at hb
        omega
    let u := ∑ i ∈ (Finset.Icc 1 b).filter (fun i : ℤ => i.toNat.Prime), i
    have umin : 2 ≤ u := prime_lower (by decide) bpos
    have tt : 2 * s = t * (t + 1) := ht ▸ twice_interval_int t tpos
    have tmin : 2 ≤ t := by
      by_contra! small
      have cases : t = 0 ∨ t = 1 := by omega
      rcases cases with htzero | htone
      · rw [htzero] at tt
        omega
      · rw [htone] at tt
        omega
    have tb : 2 * (u + s) = b * (b + 1) := by
      rw [hb]
      dsimp [u]
      rw [Finset.sum_filter_add_sum_filter_not]
      exact twice_interval_int b (by omega)
    have lt : t < b := by
      by_contra! rev
      have := mul_nonneg (sub_nonneg.mpr rev) (show 0 ≤ t + b + 1 by omega)
      nlinarith only [this, tb, tt, umin]
    let h := b - t
    let j := b + t + 1
    have hp : 0 < h := by dsimp [h]; omega
    have hj : h < j := by dsimp [h, j]; omega
    have parity : Odd (h + j) := ⟨b, by dsimp [h, j]; ring⟩
    have endpoint : (h + j - 1) / 2 = b := by dsimp [h, j]; omega
    have value : ((j - h) ^ 2 - 1) / 8 = s := by
      have he : (j - h) ^ 2 - 1 = 8 * s := by dsimp [h, j]; linear_combination -4 * tt
      rw [he]
      omega
    have prod : 2 * u = h * j := by dsimp [h, j]; linear_combination tb - tt
    by_cases integral : h * j ∣ h ^ 2 + j ^ 2 - 1
    · obtain ⟨a, ha⟩ := integral
      have eqn : h ^ 2 + j ^ 2 - a * h * j = 1 := by linear_combination ha
      have apos : 3 ≤ a := by
        by_contra! small
        have hbig : 2 ≤ j - h := by
          dsimp [j, h]
          omega
        have := mul_nonneg (show 0 ≤ 2 - a by omega) (mul_nonneg hp.le (by omega : 0 ≤ j))
        nlinarith [sq_nonneg (j - h - 2)]
      obtain ⟨n, hn⟩ := from_orbit a h j hp.le hj eqn
      have hn' := orbit a apos n
      dsimp only at hn'
      rw [hn] at hn'
      simp only [endpoint] at hn'
      exact False.elim (hn' hp parity hbnp prod)
    · have bound := endpoint_spread tmin ht hb
      have spread : 5 * h < 2 * j := by dsimp [h, j]; omega
      obtain ⟨a, ad, alarge, n, g, hg⟩ := scaled_convergent hp spread integral
      dsimp only at hg
      obtain ⟨gp, hgden, hgnum, scale⟩ := hg
      have he := other a ad alarge n g gp scale
      dsimp only at he
      rw [← hgden, ← hgnum, endpoint, value] at he
      exact he hp hj parity hbnp prod hprime
  · rintro rfl
    exact member28

end OMA.R_mo_212985_R1
