import OMAReductions.R_oeis_a033810_R1
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Brink's rounded birthday threshold can be tested on the last date of a plateau.
The analytic hypothesis handles a fixed real margin for arbitrary headcounts.
The arithmetic hypothesis is the integer product test at the remaining endpoints. -/

namespace OMA.R_oeis_a033810_R1_H1_R1

open OMA.S_oeis_a033810

def H1 : Prop :=
  ∀ d k : ℕ, 1000 ≤ d → k ≤ d →
    let L := Real.log 2
    let s := Real.sqrt (2 * (d : ℝ) * L)
    let b := s + (3 - 2*L)/6 + (9 - 4*L^2)/(72*s) - 2*L^2/(135*(d : ℝ))
    let x := 1/s
    b + x^3/50 ≤ (k : ℝ) → (1 : ℝ)/2 < 1 - pDistinct d k

def H2 : Prop :=
  ∀ d : ℕ, 1000 ≤ d →
    let L := Real.log 2
    let s (n : ℕ) := Real.sqrt (2 * (n : ℝ) * L)
    let b (n : ℕ) := s n + (3 - 2*L)/6 + (9 - 4*L^2)/(72*s n) - 2*L^2/(135*(n : ℝ))
    let k (n : ℕ) := (⌈b n⌉).toNat
    k (d+1) ≠ k d → (k d : ℝ) - b d < (1/s d)^3/50 →
      2 * d.descFactorial (k d) ≤ d ^ k d

/-- Exact expression also when more people than days are present. -/
theorem distinct_eq_ratio (d k : ℕ) :
    pDistinct d k = (d.descFactorial k : ℝ) / (d : ℝ)^k := by
  induction k with
  | zero => simp [pDistinct]
  | succ k ih =>
    have hsucc : pDistinct d (k+1) = pDistinct d k * (((d:ℝ)-k)/d) := by
      simp only [pDistinct, Finset.prod_range_succ]
    rw [hsucc, ih, Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
    by_cases hk : k ≤ d
    · rw [Nat.cast_sub hk]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    · have hz := Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hk)
      simp [hz]

theorem collision_iff_integer {d : ℕ} (hd : 0 < d) (k : ℕ) :
    (1:ℝ)/2 ≤ 1 - pDistinct d k ↔ 2 * d.descFactorial k ≤ d^k := by
  rw [distinct_eq_ratio]
  have hpos : 0 < (d:ℝ)^k := pow_pos (by exact_mod_cast hd) k
  calc
    (1:ℝ)/2 ≤ 1 - (d.descFactorial k : ℝ) / (d:ℝ)^k ↔
        (d.descFactorial k : ℝ) / (d:ℝ)^k ≤ 1/2 := by constructor <;> intro h <;> linarith
    _ ↔ (d.descFactorial k : ℝ) ≤ 1/2 * (d:ℝ)^k := div_le_iff₀ hpos
    _ ↔ (2:ℝ) * d.descFactorial k ≤ (d:ℝ)^k := by constructor <;> intro h <;> linarith
    _ ↔ 2 * d.descFactorial k ≤ d^k := by norm_cast

/-- Increasing the calendar length weakens collisions for any fixed headcount. -/
theorem distinct_mono_days {d e : ℕ} (hd : 0 < d) (hde : d ≤ e) (k : ℕ) :
    pDistinct d k ≤ pDistinct e k := by
  by_cases hk : k ≤ d
  · have hD : (0:ℝ) < d := by exact_mod_cast hd
    have hDE : (d:ℝ) ≤ e := by exact_mod_cast hde
    have hE : (0:ℝ) < e := lt_of_lt_of_le hD hDE
    unfold pDistinct
    apply Finset.prod_le_prod
    · intro i hi
      have hid : i ≤ d := (Finset.mem_range.mp hi).le.trans hk
      exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hid)) hD.le
    · intro i _
      apply (div_le_div_iff₀ hD hE).mpr
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (sub_nonneg.mpr hDE)]
  · rw [distinct_eq_ratio d k, Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hk)]
    simpa using OMA.R_oeis_a033810_R1.pDistinct_nonneg e k

/-- An explicit upper bound for every date with a given predicted headcount. -/
private theorem day_bound {d : ℕ} (hd : 1000 ≤ d) (b : ℝ)
    (hformula : b = Real.sqrt (2*d*Real.log 2) + (3-2*Real.log 2)/6 +
        (9-4*Real.log 2^2)/(72*Real.sqrt (2*d*Real.log 2)) - 2*Real.log 2^2/(135*d)) :
    d ≤ (⌈b⌉).toNat^2 := by
  have hd' : 1000 ≤ (d:ℝ) := by exact_mod_cast hd
  have hL : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hU : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hs : Real.sqrt d ≤ Real.sqrt (2*d*Real.log 2) := by
    apply Real.sqrt_le_sqrt
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (sub_nonneg.mpr hL)]
  have hL2 : Real.log 2 ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hU) (show 0 ≤ 1 + Real.log 2 by linarith)]
  have hy : 0 ≤ (9 - 4 * Real.log 2 ^ 2) / (72 * Real.sqrt (2*d*Real.log 2)) :=
    div_nonneg (by linarith) (by positivity)
  have hz : 2 * Real.log 2 ^ 2 / (135 * d) ≤ 1/6 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 135 * d)).mpr
    linarith
  have hb : Real.sqrt d ≤ b := by rw [hformula]; linarith
  have hn : 0 ≤ ⌈b⌉ := Int.ceil_nonneg ((Real.sqrt_nonneg _).trans hb)
  have hc : (((⌈b⌉).toNat : ℕ) : ℝ) = (⌈b⌉ : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg hn)
  have h := hb.trans (Int.le_ceil b)
  rw [← hc] at h
  have hp := mul_self_le_mul_self (Real.sqrt_nonneg _) h
  rw [← sq, Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) d), ← sq] at hp
  exact_mod_cast hp

/-- A calendar can be extended to the last occurrence of its predicted headcount. -/
private theorem endpoints_suffice (K : ℕ → ℕ)
    (bounded : ∀ d, 1000 ≤ d → d ≤ K d ^ 2)
    (ends : ∀ e, 1000 ≤ e → K (e+1) ≠ K e → 2 * e.descFactorial (K e) ≤ e ^ K e) :
    ∀ d, 1000 ≤ d → (1:ℝ)/2 ≤ 1 - pDistinct d (K d) := by
  classical
  intro d hd
  let k := K d
  let e := Nat.findGreatest (fun n => K n = k) (k^2)
  have hdlim : d ≤ k^2 := bounded d hd
  have hde : d ≤ e := Nat.le_findGreatest hdlim (show K d = k from rfl)
  have he : 1000 ≤ e := hd.trans hde
  have hek : K e = k := Nat.findGreatest_spec (P := fun n => K n = k) hdlim rfl
  have helast : K (e+1) ≠ K e := by
    intro hc
    have hck := hc.trans hek
    have hbound := bounded (e+1) (by omega)
    rw [hck] at hbound
    have : e+1 ≤ e := Nat.le_findGreatest hbound hck
    omega
  have htest := (collision_iff_integer (by omega : 0 < e) _).mpr (ends e he helast)
  rw [hek] at htest
  have hmono := distinct_mono_days (by omega : 0 < d) hde k
  change (1:ℝ)/2 ≤ 1 - pDistinct d k
  linarith

theorem main : H1 → H2 → OMA.R_oeis_a033810_R1.H1 := by
  intro analytic arithmetic
  let L := Real.log 2
  let s (n : ℕ) := Real.sqrt (2 * (n : ℝ) * L)
  let b (n : ℕ) := s n + (3-2*L)/6 + (9-4*L^2)/(72*s n) - 2*L^2/(135*(n : ℝ))
  let K (n : ℕ) := (⌈b n⌉).toNat
  change ∀ d, 1000 ≤ d → (1:ℝ)/2 ≤ 1 - pDistinct d (K d)
  apply endpoints_suffice K (fun d hd => day_bound hd (b d) rfl)
  intro e he hend
  by_cases hk : K e ≤ e
  · by_cases hgap : b e + (1/s e)^3/50 ≤ (K e : ℝ)
    · exact (collision_iff_integer (by omega : 0 < e) _).mp
        (le_of_lt (analytic e (K e) he hk hgap))
    · apply arithmetic e he hend
      change (K e : ℝ) - b e < (1/s e)^3/50
      linarith
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hk)]
    simp

/-- Exact polynomial comparison for Brink's prediction with a nonnegative
    safety margin. For fixed k and L the right side is a polynomial in d. -/
theorem polynomial_scaled_threshold {d k L m : ℝ} (hd : 0 < d) (hk : 1 ≤ k)
    (hl : 0 < L) (hu : L ≤ 1) (hm : 0 ≤ m) :
    let S := 2*d*L
    let s := Real.sqrt S
    let F := s + (3-2*L)/6 + (9-4*L^2)/(72*s) - 2*L^2/(135*d)
    let A := 5400*S^2 + 75*(9-4*L^2)*S
    let B := 900*S*(6*k-3+2*L) + 160*L^3
    F + m/(5400*s^3) ≤ k ↔ 2*A*m + m^2 ≤ S*B^2 - A^2 := by
  intro S s F A B
  have hs : 0 < s := Real.sqrt_pos.mpr (by dsimp [S]; positivity)
  have hs2 : s^2 = 2*d*L := Real.sq_sqrt (by dsimp [S]; positivity)
  have hL2 : L^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 1+L by linarith)]
  have ha : 0 ≤ A := by
    dsimp [A,S]
    exact add_nonneg (by positivity) (mul_nonneg (by linarith) (by positivity))
  have hb : 0 ≤ B := by
    dsimp [B,S]
    exact add_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
  have hsc : (k-F)*(5400*s^3) = s*B-A := by
    have he : L = s^2/(2*d) := (eq_div_iff (by positivity : (2*d) ≠ 0)).mpr (by linarith)
    change (k-(s+(3-2*L)/6+(9-4*L^2)/(72*s)-2*L^2/(135*d)))*(5400*s^3) =
      s*(900*(2*d*L)*(6*k-3+2*L)+160*L^3) -
        (5400*(2*d*L)^2+75*(9-4*L^2)*(2*d*L))
    rw [he]
    field_simp [ne_of_gt hd, ne_of_gt hs]
    ring
  have he : (s*B)^2 = S*B^2 := by rw [mul_pow, hs2]
  calc
    _ ↔ m/(5400*s^3) ≤ k-F := by constructor <;> intro h <;> linarith only [h]
    _ ↔ m ≤ (k-F)*(5400*s^3) := div_le_iff₀ (by positivity)
    _ ↔ A+m ≤ s*B := by rw [hsc]; constructor <;> intro h <;> linarith only [h]
    _ ↔ (A+m)^2 ≤ (s*B)^2 := (sq_le_sq₀ (add_nonneg ha hm) (mul_nonneg hs.le hb)).symm
    _ ↔ _ := by rw [he]; constructor <;> intro h <;> linarith only [h]

private theorem polynomial_log_range : 0 < Real.log 2 ∧ Real.log 2 ≤ 1 :=
  ⟨Real.log_pos (by norm_num), by linarith [Real.log_two_lt_d9]⟩

theorem polynomial_center_le_iff {d k : ℕ} (hd : 0 < d) (hk : 1 ≤ k) :
    let L := Real.log 2
    let S := 2*(d:ℝ)*L
    let s := Real.sqrt S
    let F := s + (3-2*L)/6 + (9-4*L^2)/(72*s) - 2*L^2/(135*(d:ℝ))
    let A := 5400*S^2 + 75*(9-4*L^2)*S
    let B := 900*S*(6*(k:ℝ)-3+2*L) + 160*L^3
    F ≤ (k:ℝ) ↔ 0 ≤ S*B^2 - A^2 := by
  simpa using (polynomial_scaled_threshold (d := (d:ℝ)) (k := (k:ℝ)) (L := Real.log 2)
    (m := 0) (by exact_mod_cast hd) (by exact_mod_cast hk)
    polynomial_log_range.1 polynomial_log_range.2 le_rfl)

/-- The unresolved rounding strip is exactly a narrow range of a polynomial. -/
theorem polynomial_strip_iff {d k : ℕ} (hd : 0 < d) (hk : 1 ≤ k) :
    let L := Real.log 2
    let S := 2*(d:ℝ)*L
    let s := Real.sqrt S
    let F := s + (3-2*L)/6 + (9-4*L^2)/(72*s) - 2*L^2/(135*(d:ℝ))
    let A := 5400*S^2 + 75*(9-4*L^2)*S
    let B := 900*S*(6*(k:ℝ)-3+2*L) + 160*L^3
    let P := S*B^2 - A^2
    F ≤ (k:ℝ) ∧ (k:ℝ) < F + (1/s)^3/50 ↔ 0 ≤ P ∧ P < 216*A+11664 := by
  intro L S s F A B P
  have hD : (0:ℝ) < d := by exact_mod_cast hd
  have hL : 0 < L := polynomial_log_range.1
  have hs : 0 < s := Real.sqrt_pos.mpr (by dsimp [S]; positivity)
  have h : F + 108/(5400*s^3) ≤ (k:ℝ) ↔ 2*A*108+(108:ℝ)^2 ≤ P :=
    polynomial_scaled_threshold hD (by exact_mod_cast hk)
      hL polynomial_log_range.2 (by norm_num)
  have h1 : (1/s)^3/50 = 108/(5400*s^3) := by field_simp [hs.ne']; ring
  have h2 : 2*A*108+(108:ℝ)^2 = 216*A+11664 := by ring
  rw [h1]
  exact and_congr (polynomial_center_le_iff hd hk) (by
    rw [←h2,lt_iff_not_ge,lt_iff_not_ge]
    exact not_congr h)

/-- An equivalent formulation of the original upper birthday bound with
    no square root, rounding, or collision probabilities in the new criterion. -/
theorem original_iff_polynomial_factorial :
    let L := Real.log 2
    let P (d k : ℕ) :=
      let S := 2*(d:ℝ)*L
      let A := 5400*S^2 + 75*(9-4*L^2)*S
      let B := 900*S*(6*(k:ℝ)-3+2*L) + 160*L^3
      S*B^2 - A^2
    OMA.R_oeis_a033810_R1.H1 ↔
      ∀ d k : ℕ, 1000 ≤ d → 1 ≤ k → 0 ≤ P d k → 2*d.descFactorial k ≤ d^k := by
  intro L P
  let s (d : ℕ) := Real.sqrt (2*(d:ℝ)*L)
  let f (d : ℕ) := s d + (3-2*L)/6 + (9-4*L^2)/(72*s d) - 2*L^2/(135*(d:ℝ))
  constructor
  · intro orig d k hd hk hP
    have hD : 0 < d := by omega
    have hc : f d ≤ (k:ℝ) := (polynomial_center_le_iff hD hk).mpr hP
    have hzc : ⌈f d⌉ ≤ (k:ℤ) := Int.ceil_le.mpr (by exact_mod_cast hc)
    have hnc : (⌈f d⌉).toNat ≤ k := by omega
    have hp := OMA.R_oeis_a033810_R1.pDistinct_le_of_le (n:=d) hnc
    have ho := orig d hd
    change (1:ℝ)/2 ≤ 1-pDistinct d (⌈f d⌉).toNat at ho
    exact (collision_iff_integer hD k).mp (by linarith)
  · intro h d hd
    let k := (⌈f d⌉).toNat
    have hD : 0 < d := by omega
    have hbound : d ≤ k^2 := day_bound hd (f d) rfl
    have hk : 1 ≤ k := by
      by_contra! h
      have : k = 0 := by omega
      rw [this] at hbound
      simp at hbound
      omega
    have hcast : (k:ℝ) = (⌈f d⌉:ℝ) := by
      have : 1 ≤ (⌈f d⌉).toNat := hk
      dsimp [k]
      exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ ⌈f d⌉))
    have hl : f d ≤ (k:ℝ) := by rw [hcast]; exact Int.le_ceil _
    exact (collision_iff_integer hD k).mpr
      (h d k hd hk ((polynomial_center_le_iff hD hk).mp hl))

/-- One day's increase exceeds the unresolved analytic margin. -/
theorem center_daily_margin {d : ℕ} (hd : 1000 ≤ d) :
    let L := Real.log 2
    let s (n : ℕ) := Real.sqrt (2*(n:ℝ)*L)
    let f (n : ℕ) := s n + (3-2*L)/6 + (9-4*L^2)/(72*s n) - 2*L^2/(135*(n:ℝ))
    (1/s d)^3/50 ≤ 1 ∧ (1/s d)^3/50 ≤ f (d+1)-f d := by
  intro L s f
  let u := s d
  let v := s (d+1)
  let c := (9-4*L^2)/72
  let e := 2*L^2/135
  have hl : (1:ℝ)/2 ≤ L := by dsimp [L]; linarith [Real.log_two_gt_d9]
  have hL : 0 < L := by linarith
  have hD : (1000:ℝ) ≤ d := by exact_mod_cast hd
  have hd' : (0:ℝ) < d := by linarith
  have hn : (0:ℝ) < (d:ℝ)+1 := by positivity
  have hu2 : u^2=2*(d:ℝ)*L := Real.sq_sqrt (by positivity)
  have hv2 : v^2=2*((d:ℝ)+1)*L := by
    dsimp [v,s]; rw [Real.sq_sqrt (by positivity)]; push_cast; ring
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hu : 1 ≤ u := by
    nlinarith [mul_nonneg hd'.le (sub_nonneg.mpr hl)]
  have hv : u ≤ v := by nlinarith
  have hu' : 0 < u := by linarith
  have hv' : 0 < v := hu'.trans_le hv
  have hns : v ≤ 2*u := by
    have : 2*L ≤ u^2 := by nlinarith [mul_nonneg (show (0:ℝ) ≤ d-1 by linarith) hL.le]
    nlinarith
  have hdif : (v-u)*(u+v) = 2*L := by nlinarith
  have huvin : 1 ≤ (v-u)*(3*u) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hns)]
  have hstep : 1/(3*u) ≤ v-u := (div_le_iff₀ (by positivity)).mpr huvin
  have hprod : 1 ≤ u*v := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) hv0]
  have hc : c ≤ u*v/2 := by dsimp [c]; nlinarith [sq_nonneg L]
  have he : 0 ≤ e := by dsimp [e]; positivity
  have ht : e/((d:ℝ)+1) ≤ e/d := div_le_div_of_nonneg_left he hd' (by linarith)
  have hcstep : (v-u)/2 ≤ (v+c/v)-(u+c/u) := by
    have hfact := mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hc)
    apply (le_of_sub_nonneg ?_)
    have heq : (v+c/v)-(u+c/u)-(v-u)/2 = ((v-u)*(u*v/2-c))/(u*v) := by
      field_simp [hu'.ne',hv'.ne']; ring
    rw [heq]
    exact div_nonneg hfact (by positivity)
  have hcube : 1 ≤ u^2 := by nlinarith [sq_nonneg (u-1)]
  have hsmall : (1/u)^3/50 ≤ (1/(3*u))/2 := by
    have heq : (1/u)^3/50 = 1/(50*u^3) := by field_simp [hu'.ne']
    have heq' : (1/(3*u))/2 = 1/(6*u) := by ring
    rw [heq,heq']
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [mul_nonneg hu0 (sub_nonneg.mpr hcube)]
  have hhalf : 1/(3*u) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hdiff : f (d+1)-f d =
      (v+c/v)-(u+c/u) + e/d - e/((d:ℝ)+1) := by
    dsimp only [f,c,e]
    change (v+(3-2*L)/6+(9-4*L^2)/(72*v)-2*L^2/(135*((d+1:ℕ):ℝ))) -
      (u+(3-2*L)/6+(9-4*L^2)/(72*u)-2*L^2/(135*(d:ℝ))) = _
    push_cast
    field_simp [hu'.ne', hv'.ne', hd'.ne', hn.ne']
    ring
  change (1/u)^3/50 ≤ 1 ∧ (1/u)^3/50 ≤ f (d+1)-f d
  rw [hdiff]
  constructor <;> linarith


/-- The open arithmetic hypothesis is exactly a polynomial strip test.
    Membership already forces the next day's predicted headcount to change. -/
theorem arithmetic_iff_polynomial_strip :
    let L := Real.log 2
    let S (d : ℕ) := 2*(d:ℝ)*L
    let A (d : ℕ) := 5400*(S d)^2 + 75*(9-4*L^2)*S d
    let B (d k : ℕ) := 900*S d*(6*(k:ℝ)-3+2*L) + 160*L^3
    let P (d k : ℕ) := S d*(B d k)^2 - (A d)^2
    H2 ↔ ∀ d k : ℕ, 1000 ≤ d → 1 ≤ k →
      0 ≤ P d k ∧ P d k < 216*A d+11664 → 2*d.descFactorial k ≤ d^k := by
  intro L S A B P
  let s (d : ℕ) := Real.sqrt (S d)
  let f (d : ℕ) := s d + (3-2*L)/6 + (9-4*L^2)/(72*s d) - 2*L^2/(135*(d:ℝ))
  let K (d : ℕ) := (⌈f d⌉).toNat
  constructor
  · intro given d k hd hk hP
    have hD : 0 < d := by omega
    have hs : f d ≤ (k:ℝ) ∧ (k:ℝ) < f d + (1/s d)^3/50 :=
      (polynomial_strip_iff hD hk).mpr hP
    have hstep : (1/s d)^3/50 ≤ 1 ∧ (1/s d)^3/50 ≤ f (d+1)-f d := center_daily_margin hd
    have hceil : ⌈f d⌉ = (k:ℤ) := Int.ceil_eq_iff.mpr (by
      push_cast
      exact ⟨by linarith [hs.2,hstep.1], hs.1⟩)
    have hK : K d = k := by dsimp [K]; rw [hceil]; simp
    have hnext : (k:ℝ) < f (d+1) := by linarith [hs.2,hstep.2]
    have hgt : (k:ℤ) < ⌈f (d+1)⌉ := Int.lt_ceil.mpr (by exact_mod_cast hnext)
    have hend : K (d+1) ≠ K d := by rw [hK]; dsimp [K]; omega
    have hgap : (K d : ℝ)-f d < (1/s d)^3/50 := by rw [hK]; linarith [hs.2]
    have hfact : 2*d.descFactorial (K d) ≤ d^(K d) := given d hd hend hgap
    simpa only [hK] using hfact
  · intro test
    change ∀ d, 1000 ≤ d → K (d+1) ≠ K d →
      (K d:ℝ)-f d < (1/s d)^3/50 → 2*d.descFactorial (K d) ≤ d^(K d)
    intro d hd _ hgap
    change (K d : ℝ)-f d < (1/s d)^3/50 at hgap
    have hD : 0 < d := by omega
    have hb : d ≤ (K d)^2 := day_bound hd (f d) rfl
    have hk : 1 ≤ K d := by
      by_contra! h
      have hz : K d = 0 := by omega
      rw [hz] at hb
      simp at hb
      omega
    have hc : ((K d):ℝ) = (⌈f d⌉:ℝ) := by
      have : 1 ≤ (⌈f d⌉).toNat := hk
      dsimp [K]
      exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ ⌈f d⌉))
    have hf : f d ≤ (K d:ℝ) := by rw [hc]; exact Int.le_ceil _
    have hlt : (K d:ℝ) < f d+(1/s d)^3/50 := by linarith only [hgap]
    exact test d (K d) hd hk ((polynomial_strip_iff hD hk).mp ⟨hf,hlt⟩)

end OMA.R_oeis_a033810_R1_H1_R1
