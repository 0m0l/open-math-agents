import OMAReductions.R_mo_181683_R1_H2_R1

-- Reduction target: https://lefttosolve.com/p/mo-181683.R1.H2.R1.H3

/-!
# MathOverflow 181683, simultaneous least Pell solutions

Write s = uv, r = ab, k = AB, w = mn. The three pairwise products of
s, k, w give positive Pell solutions with coordinates

    sk     (d²,          2r)
    sw     (2r² − d²,    2r)
    kw     (d² − 2sk,    2s).

The first two must minimize the positive second coordinate even among
solutions of either sign. For the third, failure of minimality forces
m = A = 1 or n = B = 1. This gives a one-parameter family of binary
quartics with right hand side ±h² and a narrow interval for the root.
Writing c² − x² = h³k, the lemma expansion_gap also forces h < 17k.
The least-solution case retains just the three radicands' factors and
their Pell data. Neither obstruction is settled here.

Builds on @pmaster's #170214. See also @dtcrb's desk note #550346 on
the period approach to the first radicand and @Takagi-Keen’s #1216248, #1216250 on
the mixed coordinates and fixed-factor Thue equations.
-/

namespace OMA.R_mo_181683_R1_H2_R1_H3_R1

/-- Can the three least positive Pell solutions occur together?
There are no negative Pell solutions in this branch. -/
def H1 : Prop := ∀ s k w y x z t : ℤ,
    4 ≤ s → 1 ≤ k → y = w + s - k → 2*s + 4 ≤ y → y ≤ 3*s →
    0 < x → 0 < z → 0 < t → 2*(x+z) = y^2 →
    x^2 = 1 + s*k*y^2 → z^2 = 1 + s*w*y^2 → t^2 = 1 + k*w*(2*s)^2 →
    (∀ p q : ℤ, 0 < q → (p^2 = s*k*q^2 + 1 → y ≤ q) ∧ p^2 ≠ s*k*q^2 - 1) →
    (∀ p q : ℤ, 0 < q → (p^2 = s*w*q^2 + 1 → y ≤ q) ∧ p^2 ≠ s*w*q^2 - 1) →
    (∀ p q : ℤ, 0 < q → (p^2 = k*w*q^2 + 1 → 2*s ≤ q) ∧ p^2 ≠ k*w*q^2 - 1) →
    False

/-- The nonminimal branch. For fixed h this is a binary quartic in x and c.
Here c is the difference y − hx for the two factors x,y of r. -/
def H2 : Prop := ∀ h x c e : ℤ, 3 ≤ h → 0 < x → x < c → c^2 < 2*x^2 →
    h^3 ∣ c^2 - x^2 → h^4 < 17*(c^2-x^2) → (e = 1 ∨ e = -1) →
    (x^2 + (c+h*x)^2)*(c^2-x^2) ≠ h^2*(x^4+e)

section

set_option maxHeartbeats 2000000 in
theorem short_unit (D X Y : ℤ) (hd : 4 ≤ D) (hx : 0 < X) (hy : 0 < Y)
    (hb : Y ≤ 3 * D) (he : X ^ 2 = 1 + D * Y ^ 2)
    (small : ∃ p q : ℤ, 0 < q ∧ q < Y ∧
      (p ^ 2 = D * q ^ 2 + 1 ∨ p ^ 2 = D * q ^ 2 - 1)) :
    ∃ p q : ℤ, 0 < p ∧ 0 < q ∧ Y = 2 * p * q ∧
      (X = 2 * p ^ 2 - 1 ∨ X = 2 * p ^ 2 + 1) := by
  classical
  have sqWeak (s t : ℤ) (hs : 0 ≤ s) (hst : s ≤ t) : s ^ 2 ≤ t ^ 2 := by
    have hsum : 0 ≤ t + s := by omega
    nlinarith only [mul_nonneg (sub_nonneg.mpr hst) hsum]
  have sqStrict (s t : ℤ) (hs : 0 ≤ s) (hst : s < t) : s ^ 2 < t ^ 2 := by
    have hsum : 0 < t + s := by omega
    nlinarith only [mul_pos (sub_pos.mpr hst) hsum]
  have sqAbs (s : ℤ) : |s| ^ 2 = s ^ 2 := by
    rcases le_total 0 s with hs | hs
    · rw [abs_of_nonneg hs]
    · rw [abs_of_nonpos hs] <;> ring
  have hD : 0 < D := by omega
  have hXnorm : X ^ 2 - D * Y ^ 2 = 1 := by linarith only [he]
  have hXone : 1 < X := by
    by_contra! h
    have hs : X ^ 2 ≤ 1 := by
      simpa only [one_pow] using sqWeak X 1 hx.le h
    have hlt : 1 < X ^ 2 := by
      rw [he]
      exact lt_add_of_pos_right _ (mul_pos hD (pow_pos hy 2))
    exact (not_lt_of_ge hs) hlt

  -- Choose a positive coordinate of least possible size.
  let good (n : ℕ) : Prop :=
    0 < (n : ℤ) ∧ (n : ℤ) < Y ∧
      ∃ p : ℤ, p ^ 2 = D * (n : ℤ) ^ 2 + 1 ∨ p ^ 2 = D * (n : ℤ) ^ 2 - 1
  have hgood : ∃ n, good n := by
    obtain ⟨p, q, hq, hqY, hpeq⟩ := small
    have hcast : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq.le
    refine ⟨q.toNat, ?_⟩
    dsimp only [good]
    rw [hcast]
    exact ⟨hq, hqY, p, hpeq⟩
  let n := Nat.find hgood
  let q : ℤ := n
  have hqData : 0 < q ∧ q < Y ∧
      ∃ p : ℤ, p ^ 2 = D * q ^ 2 + 1 ∨ p ^ 2 = D * q ^ 2 - 1 :=
    Nat.find_spec hgood
  obtain ⟨hq, hqY, p0, hp0⟩ := hqData
  have hqOne : 1 ≤ q := by omega
  have hqSq : 1 ≤ q ^ 2 := by
    simpa only [one_pow] using sqWeak 1 q (by norm_num) hqOne
  have hDq : D ≤ D * q ^ 2 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hqSq hD.le
  have hp0ne : p0 ≠ 0 := by
    intro hpZero
    rcases hp0 with h | h <;> rw [hpZero] at h <;> norm_num at h <;> omega
  let p := |p0|
  have hp : 0 < p := abs_pos.mpr hp0ne
  have hsign : ∃ e : ℤ, (e = -1 ∨ e = 1) ∧ p ^ 2 = D * q ^ 2 + e := by
    change ∃ e : ℤ, (e = -1 ∨ e = 1) ∧ |p0| ^ 2 = D * q ^ 2 + e
    rw [sqAbs]
    rcases hp0 with h | h
    · exact ⟨1, Or.inr rfl, h⟩
    · exact ⟨-1, Or.inl rfl, by linarith only [h]⟩
  obtain ⟨e, heSign, hpell⟩ := hsign
  have heSq : e ^ 2 = 1 := by
    rcases heSign with h | h <;> rw [h] <;> norm_num

  let a := X * q - Y * p
  let b := X * p - D * Y * q
  have hdiff : (X * q) ^ 2 - (Y * p) ^ 2 = q ^ 2 - e * Y ^ 2 := by
    linear_combination q ^ 2 * he - Y ^ 2 * hpell
  have haNeg (hs : e = -1) : Y * p < X * q := by
    by_contra! h
    have hsq := sqWeak (X * q) (Y * p) (mul_nonneg hx.le hq.le) h
    rw [hs] at hdiff
    nlinarith only [hdiff, hsq, hqSq, sq_nonneg Y]
  have haPos (hs : e = 1) : X * q < Y * p := by
    by_contra! h
    have hsq := sqWeak (Y * p) (X * q) (mul_nonneg hy.le hp.le) h
    have hqy := sqStrict q Y hq.le hqY
    rw [hs] at hdiff
    nlinarith only [hdiff, hsq, hqy]
  have haNe : a ≠ 0 := by
    intro h
    have haEq : X * q = Y * p := sub_eq_zero.mp h
    rcases heSign with hs | hs
    · exact (ne_of_gt (haNeg hs)) haEq
    · exact (ne_of_lt (haPos hs)) haEq
  have habNorm : b ^ 2 - D * a ^ 2 = e := by
    calc
      _ = (X ^ 2 - D * Y ^ 2) * (p ^ 2 - D * q ^ 2) := by
        dsimp only [a, b]
        ring
      _ = e := by
        rw [hXnorm, one_mul]
        linarith only [hpell]
  have haLarge : q ≤ |a| := by
    by_contra! h
    have haAbs : 0 < |a| := abs_pos.mpr haNe
    have hcast : ((|a|).toNat : ℤ) = |a| := Int.toNat_of_nonneg haAbs.le
    have hnew : good (|a|).toNat := by
      dsimp only [good]
      rw [hcast]
      refine ⟨haAbs, h.trans hqY, b, ?_⟩
      rw [sqAbs a]
      rcases heSign with hs | hs
      · right
        linarith only [habNorm, hs]
      · left
        linarith only [habNorm, hs]
    have hmin : n ≤ (|a|).toNat := Nat.find_min' hgood hnew
    have hminInt : (n : ℤ) ≤ ((|a|).toNat : ℤ) := by exact_mod_cast hmin
    change q ≤ ((|a|).toNat : ℤ) at hminInt
    rw [hcast] at hminInt
    exact (not_le_of_gt h) hminInt

  -- The determinant bound controls the square of the minimal solution.
  have hsqDiff : ((X + e) * q) ^ 2 - (Y * p) ^ 2 =
      e * (2 * (X + e) * q ^ 2 - Y ^ 2) := by
    linear_combination q ^ 2 * he - q ^ 2 * heSq - Y ^ 2 * hpell
  have hYsq : 2 * (X + e) * q ^ 2 ≤ Y ^ 2 := by
    rcases heSign with hs | hs
    · have hgap := haLarge
      rw [abs_of_nonneg (show 0 ≤ a from sub_nonneg.mpr (haNeg hs).le)] at hgap
      dsimp only [a] at hgap
      have hle : Y * p ≤ (X + e) * q := by
        rw [hs]
        nlinarith only [hgap]
      have hsquare := sqWeak (Y * p) ((X + e) * q) (mul_nonneg hy.le hp.le) hle
      rw [hs] at hsquare hsqDiff ⊢
      nlinarith only [hsquare, hsqDiff]
    · have hgap := haLarge
      rw [abs_of_nonpos (show a ≤ 0 from sub_nonpos.mpr (haPos hs).le)] at hgap
      dsimp only [a] at hgap
      have hle : (X + e) * q ≤ Y * p := by
        rw [hs]
        nlinarith only [hgap]
      have hXq : 0 ≤ (X + e) * q := mul_nonneg (by omega) hq.le
      have hsquare := sqWeak ((X + e) * q) (Y * p) hXq hle
      rw [hs] at hsquare hsqDiff ⊢
      nlinarith only [hsquare, hsqDiff]
  let M := 2 * D * q ^ 2 + e
  let N := 2 * p * q
  have hMnorm : M ^ 2 - D * N ^ 2 = 1 := by
    dsimp only [M, N]
    linear_combination heSq - 4 * D * q ^ 2 * hpell
  have hMeq : M ^ 2 = 1 + D * N ^ 2 := by linarith only [hMnorm]
  have hMlower : 2 * D - 1 ≤ M := by
    dsimp only [M]
    rcases heSign with hs | hs <;> rw [hs] <;> nlinarith only [hDq]
  have hM : 0 < M := by omega
  have hN : 0 < N := by
    exact mul_pos (mul_pos (by norm_num : 0 < (2 : ℤ)) hp) hq
  have hXM : M ≤ X := by
    have heq : (X + e) * (X - M) = D * (Y ^ 2 - 2 * (X + e) * q ^ 2) := by
      dsimp only [M]
      linear_combination he - heSq
    have hprod : 0 ≤ (X + e) * (X - M) := by
      rw [heq]
      exact mul_nonneg hD.le (sub_nonneg.mpr hYsq)
    have hXe : 0 < X + e := by rcases heSign with hs | hs <;> omega
    by_contra! h
    exact (not_lt_of_ge hprod) (mul_neg_of_pos_of_neg hXe (sub_neg.mpr h))
  have hYN : N ≤ Y := by
    by_contra! h
    have hMXsq := sqWeak M X hM.le hXM
    have hYNsq := mul_lt_mul_of_pos_left (sqStrict Y N hy.le h) hD
    rw [hMeq, he] at hMXsq
    omega

  -- A nontrivial quotient by the squared unit would exceed the prescribed bound.
  have hYEq : Y = N := by
    by_contra hne
    have hNY : N < Y := by omega
    let L := M * Y - N * X
    let K := M * X - D * N * Y
    have hLgap : (M * Y) ^ 2 - (N * X) ^ 2 = Y ^ 2 - N ^ 2 := by
      linear_combination Y ^ 2 * hMeq - N ^ 2 * he
    have hL : 0 < L := by
      change 0 < M * Y - N * X
      apply sub_pos.mpr
      by_contra! h
      have hsq := sqWeak (M * Y) (N * X) (mul_nonneg hM.le hy.le) h
      have hNYsq := sqStrict N Y hN.le hNY
      omega
    have hKgap : (M * X) ^ 2 - (D * N * Y) ^ 2 = 1 + D * (Y ^ 2 + N ^ 2) := by
      calc
        _ = M ^ 2 * X ^ 2 - (D * N ^ 2) * (D * Y ^ 2) := by ring
        _ = _ := by rw [hMeq, he]; ring
    have hK : 0 < K := by
      change 0 < M * X - D * N * Y
      apply sub_pos.mpr
      by_contra! h
      have hsq := sqWeak (M * X) (D * N * Y) (mul_nonneg hM.le hx.le) h
      have hsum := mul_nonneg hD.le (add_nonneg (sq_nonneg Y) (sq_nonneg N))
      omega
    have hKLnorm : K ^ 2 - D * L ^ 2 = 1 := by
      calc
        _ = (M ^ 2 - D * N ^ 2) * (X ^ 2 - D * Y ^ 2) := by
          dsimp only [K, L]
          ring
        _ = 1 := by rw [hMnorm, hXnorm, one_mul]
    have hrec : Y = M * L + N * K := by
      calc
        Y = (M ^ 2 - D * N ^ 2) * Y := by rw [hMnorm, one_mul]
        _ = _ := by
          dsimp only [K, L]
          ring
    have hLone : 1 ≤ L := by omega
    have hpLower : D - 1 ≤ p ^ 2 := by
      rcases heSign with hs | hs <;> linarith only [hpell, hDq, hs]
    have hKlower : D - 1 ≤ K ^ 2 := by
      have hsq : 1 ≤ L ^ 2 := by
        simpa only [one_pow] using sqWeak 1 L (by norm_num) hLone
      have hDsq := mul_le_mul_of_nonneg_left hsq hD.le
      linarith only [hKLnorm, hDsq]
    have hpKsq : (D - 1) ^ 2 ≤ (p * K) ^ 2 := by
      calc
        (D - 1) ^ 2 ≤ p ^ 2 * (D - 1) := by
          have h := mul_le_mul_of_nonneg_right hpLower (show 0 ≤ D - 1 by omega)
          simpa only [pow_two] using h
        _ ≤ p ^ 2 * K ^ 2 := mul_le_mul_of_nonneg_left hKlower (sq_nonneg p)
        _ = _ := by ring
    have hpK : D - 1 ≤ p * K := by
      by_contra! h
      exact (not_lt_of_ge hpKsq) (sqStrict _ _ (mul_nonneg hp.le hK.le) h)
    have hNK : 2 * (D - 1) ≤ N * K := by
      have hpos : 0 ≤ 2 * (p * K) :=
        mul_nonneg (by norm_num) (mul_nonneg hp.le hK.le)
      have hmul := mul_le_mul_of_nonneg_left hqOne hpos
      dsimp only [N]
      nlinarith only [hmul, hpK]
    have hML : M ≤ M * L := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hLone hM.le
    omega
  have hXEq : X = M := by
    apply le_antisymm ?_ hXM
    by_contra! h
    have hsq := sqStrict M X hM.le h
    rw [hMeq, he, hYEq] at hsq
    exact (lt_irrefl _) hsq
  refine ⟨p, q, hp, hq, hYEq, ?_⟩
  dsimp only [M] at hXEq
  rcases heSign with hs | hs
  · right
    linarith only [hpell, hXEq, hs]
  · left
    linarith only [hpell, hXEq, hs]

/- Minimality among small signed solutions rules out every negative solution.
Multiplication by the conjugate reduces any larger negative solution. -/
set_option maxHeartbeats 1200000 in
private theorem least_signed (D X Y : ℤ) (hx : 1 < X) (hy : 0 < Y)
    (he : X^2 = 1 + D*Y^2)
    (small : ¬ ∃ p q : ℤ, 0 < q ∧ q < Y ∧ (p^2 = D*q^2+1 ∨ p^2 = D*q^2-1)) :
    ∀ p q : ℤ, 0 < q → (p^2 = D*q^2+1 → Y ≤ q) ∧ p^2 ≠ D*q^2-1 := by
  intro p q hq
  constructor
  · intro hp
    by_contra! h
    exact small ⟨p,q,hq,h,Or.inl hp⟩
  · intro hp
    let P (n : ℕ) := ∃ a : ℤ, 0 < (n : ℤ) ∧ a^2 = D*(n : ℤ)^2-1
    have hex : ∃ n : ℕ, P n := by
      refine ⟨q.toNat, p, ?_, ?_⟩
      · omega
      · rwa [Int.toNat_of_nonneg hq.le]
    classical
    let n := Nat.find hex
    obtain ⟨a,hn,ha⟩ := (show P n from Nat.find_spec hex)
    let b := |a|
    have hb : b^2 = D*(n : ℤ)^2-1 := by simpa only [b, sq_abs] using ha
    have bn : 0 ≤ b := abs_nonneg _
    have hny : Y ≤ (n : ℤ) := by
      by_contra! h
      exact small ⟨b,n,hn,h,Or.inr hb⟩
    let l := X*(n : ℤ)-Y*b
    have hdiff : (X*(n : ℤ))^2 - (Y*b)^2 = (n : ℤ)^2 + Y^2 := by
      linear_combination (n : ℤ)^2*he - Y^2*hb
    have hl : 0 < l := by
      unfold l
      by_contra! h
      have hle : X*(n : ℤ) ≤ Y*b := by linarith
      have xp : 0 < X := by omega
      have hi := pow_le_pow_left₀ (by positivity) hle 2
      linarith only [hi,hdiff,show 0 < (n : ℤ)^2 + Y^2 by positivity]
    have hlt : l < (n : ℤ) := by
      unfold l
      by_contra! h
      have hle : Y*b ≤ (X-1)*(n : ℤ) := by linarith
      have hi := pow_le_pow_left₀ (mul_nonneg hy.le bn) hle 2
      have hsq := pow_le_pow_left₀ hy.le hny 2
      have hd := mul_nonneg (show 0 ≤ X-2 by omega) (sq_nonneg (n : ℤ))
      nlinarith only [hi,hsq,hdiff,hd,show 0 < (n : ℤ)^2 by positivity]
    have ht : (X*b-D*Y*(n : ℤ))^2 = D*l^2-1 := by
      unfold l
      linear_combination X^2*hb - D*Y^2*hb - he
    have pl : P l.toNat := by
      refine ⟨X*b-D*Y*(n : ℤ), ?_, ?_⟩
      · omega
      · rwa [Int.toNat_of_nonneg hl.le]
    have hmin : n ≤ l.toNat := Nat.find_min' hex pl
    omega

private theorem unit_test (D X r : ℤ) (hd : 4 ≤ D) (hx : 1 < X)
    (hr : 0 < r) (hb : 2*r ≤ 3*D) (he : X^2 = 1 + D*(2*r)^2)
    (hexcl : ∀ q : ℤ, 0 < q → (2*r^2 = (X+1)*q^2 ∨ 2*r^2 = (X-1)*q^2) → False) :
    ∀ p q : ℤ, 0 < q → (p^2 = D*q^2+1 → 2*r ≤ q) ∧ p^2 ≠ D*q^2-1 := by
  apply least_signed D X (2*r) hx (by omega) he
  intro small
  obtain ⟨p,q,_,hq,hy,hx'⟩ := short_unit D X (2*r) hd (by omega) (by omega) hb he small
  have hr' : r = p*q := by linarith only [hy]
  apply hexcl q hq
  rcases hx' with h|h
  · left
    rw [hr', h]
    ring
  · right
    rw [hr', h]
    ring

/- This integer measures the error after removing two orders of the
large-h expansion. Its positivity prevents a bounded k along the tail. -/
set_option maxHeartbeats 2200000 in
private theorem expansion_gap (f h k d e : ℤ)
    (hh : 3 ≤ h) (hk : 0 < k) (hd : 2 ≤ d) (he : e = 1 ∨ e = -1)
    (hb : h^3*k < f) (hn : f^2+e = h^2*k*(f*h+2*d+k))
    (hu : d^2 = 2*f*(f+h*k)+e) : h < 17*k := by
  have hp : 0 < h := by omega
  have hv : 0 < h*k := by positivity
  have hs : 1 ≤ k := by omega
  have h9 : 9 ≤ h^2 := by nlinarith
  have hf : 9*(h*k) < f := by
    nlinarith only [hb,mul_le_mul_of_nonneg_right h9 hv.le]
  have h3 : 3 ≤ h*k := by nlinarith only [hh,hs]
  have fp : 0 < f := by omega
  have he1 : -1 ≤ e ∧ e ≤ 1 := by omega
  have hf2 : 144 < f^2 := by nlinarith only [show 27 < f by omega]
  have hfhk : 0 < f*h*k := mul_pos (mul_pos fp hp) hk
  have hdf : f < d := by
    by_contra! hdf_le
    nlinarith only [hu, he1.1, hf2, pow_le_pow_left₀ (by omega : 0 ≤ d) hdf_le 2, hfhk]
  have hd12 : 12*d < 17*f+9*h*k := by
    by_contra! hsum_le
    have hsum : 0 ≤ 17*f+9*h*k :=
      add_nonneg (mul_nonneg (by decide : (0 : ℤ) ≤ 17) fp.le)
        (mul_nonneg (mul_nonneg (by decide : (0 : ℤ) ≤ 9) hp.le) hk.le)
    have hs' := pow_le_pow_left₀ hsum hsum_le 2
    nlinarith only [hu, he1.2, hf2, hs', hfhk, sq_nonneg (h*k)]
  have hgap : h^3*k+h^2*k < f := by
    apply lt_of_mul_lt_mul_left _ fp.le
    nlinarith only [hn,he1.2,hd,hdf,
      mul_le_mul_of_nonneg_left (show 1 ≤ 2*d+k-f by omega) (show 0 ≤ h^2*k by positivity),
      show 1 < h^2*k by nlinarith only [h9,hs]]
  let L := h*f - 2*d - (h^4-8*h^2-7)*k
  let R := 2*d-h*f-4*h^2*k-7*k
  have hid : f^2*L = 12*h^2*k^2*d+7*h^2*k^3+e*R := by
    dsimp only [L,R]
    linear_combination (h*f-2*d+7*k)*hn - 4*h^2*k*hu
  have hrem : -(2*h*f) < e*R ∧ e*R < 2*h*f := by
    have h1 := mul_lt_mul_of_pos_left hf hp
    have h2 := mul_le_mul_of_nonneg_right h9 hk.le
    have h3' := mul_le_mul_of_nonneg_right hh fp.le
    dsimp only [R]
    rcases he with he|he <;> rw [he] <;> constructor <;>
      nlinarith only [h1,h2,h3',hd12,hf,hk,hd,fp]
  have hL : 1 ≤ L := by
    have hpos : 0 < f^2*L := by
      have hk' : 1 ≤ h*k^2 := by nlinarith only [hh,show 1 ≤ k^2 by nlinarith]
      have hgt := mul_lt_mul_of_pos_left hdf hp
      have hi := mul_le_mul_of_nonneg_right hk' (show 0 ≤ h*d by positivity)
      nlinarith only [hid,hrem.1,hgt,hi,show 0 < h^2*k^3 by positivity,
        show 0 < h*f by positivity]
    have := pos_of_mul_pos_right hpos (sq_nonneg f)
    omega
  have hi : h*(f^2*L) < 17*k*f^2 := by
    have hmain := mul_lt_mul_of_pos_left hd12 (show 0 < h^3*k^2 by positivity)
    have hsmall := mul_lt_mul_of_pos_left hb (show 0 < (9*h+7)*k^2 by positivity)
    have htail := mul_lt_mul_of_pos_left hrem.2 hp
    have hbig := mul_lt_mul_of_pos_right hgap (show 0 < 17*k*f by positivity)
    have hcoeff : 9*h+7+2*h^2 ≤ 17*h^2 := by nlinarith
    have hsum := mul_le_mul_of_nonneg_right hcoeff (show 0 ≤ k^2*f by positivity)
    have hlast := mul_le_mul_of_nonneg_left (show 1 ≤ k^2 by nlinarith)
      (show 0 ≤ 2*h^2*f by positivity)
    rw [hid]
    nlinarith only [hmain,hsmall,htail,hbig,hsum,hlast]
  apply lt_of_mul_lt_mul_right _ (sq_nonneg f)
  nlinarith only [hi,mul_le_mul_of_nonneg_left hL (show 0 ≤ h*f^2 by positivity)]

private theorem no_block (d r f h : ℤ) (hf : 3 ≤ f) (hr : r = f*h+d)
    (hu : f ∣ d^2-1 ∨ f ∣ d^2+1) (hv : f ∣ r^2) : False := by
  have hd : f ∣ d^2 := by
    obtain ⟨j,hj⟩ := hv
    refine ⟨j-h*(r+d), ?_⟩
    linear_combination hj - (r+d)*hr
  have h1 : f ∣ 1 := by
    rcases hu with hu|hu
    · have hsub : f ∣ d^2 - (d^2 - 1) := dvd_sub hd hu
      rwa [show d^2 - (d^2 - 1) = 1 by omega] at hsub
    · have hsub : f ∣ d^2 + 1 - d^2 := dvd_sub hu hd
      rwa [show d^2 + 1 - d^2 = 1 by omega] at hsub
  have := Int.le_of_dvd (by decide : (0 : ℤ) < 1) h1
  omega

private theorem outer_left (a b u v A B d r : ℤ) (hu : 3 ≤ u) (hv : 3 ≤ v)
    (hr : r = u*v+d) (hl : d^2 = 2*a^2*(u*A)+1) (hh : d^2+1 = 2*b^2*(v*B))
    (q : ℤ) (_hq : 0 < q)
    (h : 2*r^2 = (d^2+1)*q^2 ∨ 2*r^2 = (d^2-1)*q^2) : False := by
  rcases h with h|h
  · apply no_block d r v u hv (by rw [mul_comm v u]; exact hr)
    · exact Or.inr ⟨2*b^2*B, by linear_combination hh⟩
    · refine ⟨b^2*B*q^2, ?_⟩
      apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
      linear_combination h + q^2*hh
  · apply no_block d r u v hu hr
    · exact Or.inl ⟨2*a^2*A, by linear_combination hl⟩
    · refine ⟨a^2*A*q^2, ?_⟩
      apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
      linear_combination h + q^2*hl

private theorem outer_right (r d : ℤ) (hd : 2 ≤ d) (hr : 3*d ≤ r)
    (q : ℤ) (hq : 0 < q)
    (h : 2*r^2 = (2*r^2-d^2+1)*q^2 ∨ 2*r^2 = (2*r^2-d^2-1)*q^2) : False := by
  have hr2 := pow_le_pow_left₀ (by omega : 0 ≤ 3*d) hr 2
  have hd2 : 4 ≤ d^2 := by nlinarith
  by_cases h1 : q = 1
  · subst q
    rcases h with h|h <;> norm_num at h <;> omega
  have h2 : 4 ≤ q^2 := by nlinarith [show 2 ≤ q by omega]
  have hi := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2*r^2-d^2-1 by nlinarith)
  rcases h with h|h <;> nlinarith only [h,hi,hr2,hd2,h2]

private theorem factor_one (f h m A n B q e : ℤ)
    (hm : 0 < m) (hA : 0 < A) (he : e = 1 ∨ e = -1)
    (hrel : h^2*(n*B) = f^2*(m*A)+e)
    (hf : 0 < f) (hs : 2*(f*h)^2 = (2*f^2*(m*A))*q^2) : m = 1 ∧ A = 1 := by
  have hq : h^2 = m*A*q^2 := by
    apply mul_left_cancel₀ (show 2*f^2 ≠ 0 by positivity)
    linear_combination hs
  have hv : m*A ∣ e := by
    refine ⟨q^2*(n*B)-f^2, ?_⟩
    linear_combination -hrel + (n*B)*hq
  have hone : m*A ∣ 1 := by
    rcases he with h|h
    · rwa [h] at hv
    · rw [h] at hv
      simpa using hv
  have hle := Int.le_of_dvd (by decide : (0 : ℤ) < 1) hone
  constructor <;> nlinarith

set_option maxHeartbeats 1500000 in
private theorem quartic_case (cert : H2) (x y f h k w d e : ℤ)
    (hx : 0 < x) (hf : 0 < f) (hh : 3 ≤ h) (hk : 0 < k) (hd : 2 ≤ d)
    (he : e = 1 ∨ e = -1) (hr : x*y = f*h+d) (hx2 : x^2 = f+h*k)
    (hy2 : y^2 = h*w+f) (hw : w = f*h+2*d+k)
    (hn : h^2*(w*k) = f^2+e) (hu : y^2*(h*k) = x^2*f+e) : False := by
  let c := y-h*x
  have hp : 0 < h := by omega
  have hc : c^2-x^2 = h^3*k := by
    unfold c
    linear_combination hy2 - 2*h*hr + (h^2-1)*hx2 + h*hw
  have hbound : h^3*k < f := by
    have hh2 : 1 ≤ h^2 := by nlinarith
    have hprod := one_le_mul_of_one_le_of_one_le hh2 (show 1 ≤ k by omega)
    have hdiff : f^2 - f*(h^3*k) = (h^2*k)*(2*d+k)-e := by
      linear_combination -hn + h^2*k*hw
    apply lt_of_mul_lt_mul_left _ hf.le
    nlinarith only [hdiff, mul_le_mul_of_nonneg_right hprod
      (show 0 ≤ 2*d+k by omega), show e ≤ 1 by omega, hd, hk]
  have hcx : x*c = d-h^2*k := by
    unfold c
    linear_combination hr - h*hx2
  have hcpos : x < c := by
    have hh' : h^2*k < h^3*k := by
      nlinarith only [mul_pos (show 0 < h-1 by omega) (show 0 < h^2*k by positivity)]
    have hc' : 0 < c+x := by
      apply pos_of_mul_pos_right _ hx.le
      nlinarith only [hcx,hx2,hbound,hh',hd,show 0 < h*k by positivity]
    apply sub_pos.mp
    apply pos_of_mul_pos_left _ hc'.le
    nlinarith only [hc,show 0 < h^3*k by positivity]
  have hcub : c^2 < 2*x^2 := by linarith [show 0 < h*k by positivity]
  have hn' : f^2+e = h^2*k*(f*h+2*d+k) := by
    linear_combination -hn + h^2*k*hw
  have hd' : d^2 = 2*f*(f+h*k)+e := by
    linear_combination -(x*y+f*h+d)*hr + (y^2+f)*hx2 + hu + f*hy2 + f*h*hw
  have hcut : h^4 < 17*(c^2-x^2) := by
    have hlim := expansion_gap f h k d e hh hk hd he hbound hn' hd'
    rw [hc]
    nlinarith only [mul_lt_mul_of_pos_left hlim (show 0 < h^3 by positivity)]
  apply cert h x c e hh hx hcpos hcub ⟨k,hc⟩ hcut he
  have hy : c+h*x = y := by unfold c; ring
  rw [hy,hc]
  linear_combination h^2*hu - h^2*x^2*hx2

set_option maxHeartbeats 1500000 in
private theorem middle (cert : H2) (a b u v A B d m n : ℤ)
    (ha : 0 < a) (hb : 0 < b) (hu : 3 ≤ u) (hv : 3 ≤ v)
    (hA : 0 < A) (hB : 0 < B) (hm : 0 < m) (hn : 0 < n) (hd : 2 ≤ d)
    (hr : a*b = u*v+d) (hl : d^2 = 2*a^2*(u*A)+1) (hh : d^2+1 = 2*b^2*(v*B))
    (hf : a^2 = u*m+v*B) (hg : b^2 = v*n+u*A)
    (hi : v^2*(n*B) = u^2*(m*A)+1) (hj : m*n = u*v+2*d+A*B)
    (q : ℤ) (_hq : 0 < q)
    (h : 2*(u*v)^2 = (d^2-2*(u*v)*(A*B)+1)*q^2 ∨
         2*(u*v)^2 = (d^2-2*(u*v)*(A*B)-1)*q^2) : False := by
  have ha' : b^2*(v*B) = a^2*(u*A)+1 := by
    apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
    linear_combination hl - hh
  have hmid : d^2-2*(u*v)*(A*B)-1 = 2*u^2*(m*A) := by
    linear_combination hl + 2*u*A*hf
  rcases h with h|h
  · have hs : 2*(v*u)^2 = 2*v^2*(n*B)*q^2 := by
      linear_combination h + q^2*hmid - 2*q^2*hi
    obtain ⟨hn1,hB1⟩ := factor_one v u n B m A q (-1) hn hB (Or.inr rfl)
      (by linear_combination -hi) (by omega) hs
    rw [hn1] at hg hi hj
    rw [hB1] at hf hi hj ha'
    apply quartic_case cert b a v u A m d (-1) hb (by omega) hu hA hd (Or.inr rfl)
    · linear_combination hr
    · linear_combination hg
    · linear_combination hf
    · linear_combination hj
    · linear_combination -hi
    · linear_combination -ha'
  · have hs : 2*(u*v)^2 = 2*u^2*(m*A)*q^2 := by
      linear_combination h + q^2*hmid
    obtain ⟨hm1,hA1⟩ := factor_one u v m A n B q 1 hm hA (Or.inl rfl) hi (by omega) hs
    rw [hm1] at hf hi hj
    rw [hA1] at hg hi hj ha'
    apply quartic_case cert a b u v B n d 1 ha (by omega) hv hB hd (Or.inl rfl) hr
    · linear_combination hf
    · linear_combination hg
    · linear_combination hj
    · linear_combination hi
    · linear_combination ha'

set_option maxHeartbeats 2500000 in
private theorem assemble (least : H1) (cert : H2) (a b u v A B d m n : ℤ)
    (ha : 0 < a) (hb : 0 < b) (hu : 3 ≤ u) (hv : 3 ≤ v)
    (hA : 0 < A) (hB : 0 < B) (hm : 0 < m) (hn : 0 < n) (hd : 2 ≤ d)
    (hr : a*b = u*v+d) (hl : d^2 = 2*a^2*(u*A)+1) (hh : d^2+1 = 2*b^2*(v*B))
    (hf : a^2 = u*m+v*B) (hg : b^2 = v*n+u*A)
    (hi : v^2*(n*B) = u^2*(m*A)+1) (hj : m*n = u*v+2*d+A*B)
    (hc : 2*d ≤ u*v) : False := by
  let s := u*v
  let r := a*b
  let k := A*B
  let w := m*n
  change 2*d ≤ s at hc
  have hs : 4 ≤ s := by omega
  have hp : 0 < s := by omega
  have hk : 1 ≤ k := by
    have : 0 < k := mul_pos hA hB
    omega
  have hw : w = s+2*d+k := hj
  have hdw : s ≤ w := by omega
  have hrd : r = s+d := hr
  have hpr : 0 < r := by omega
  have hsz : 3*d ≤ r := by omega
  have hsk : s ≤ s*k := by simpa using mul_le_mul_of_nonneg_left hk hp.le
  have hsw : s ≤ s*w := by
    simpa using mul_le_mul_of_nonneg_left (show 1 ≤ w by omega) hp.le
  have hkw : s ≤ k*w := hdw.trans (by
    simpa using mul_le_mul_of_nonneg_right hk (show 0 ≤ w by omega))
  have hx : (d^2)^2 = 1 + s*k*(2*r)^2 := by
    dsimp only [s,k,r]
    linear_combination (d^2+1)*hl + 2*a^2*(u*A)*hh
  have hz : (2*r^2-d^2)^2 = 1 + s*w*(2*r)^2 := by
    rw [hw]
    linear_combination hx + 4*r^2*(r+s+d)*hrd
  have ht : (d^2-2*s*k)^2 = 1 + k*w*(2*s)^2 := by
    rw [hw]
    linear_combination hx + 4*s*k*(r+s+d)*hrd
  have hxpos : 1 < d^2 := by nlinarith only [pow_le_pow_left₀ (by decide : (0 : ℤ) ≤ 2) hd 2]
  have hzpos : 1 < 2*r^2-d^2 := by
    nlinarith only [hxpos,pow_le_pow_left₀ (show 0 ≤ 3*d by omega) hsz 2]
  have htpos : 1 < d^2-2*s*k := by
    have hu' : 0 < u := by omega
    have hid : d^2-2*s*k = 2*u^2*(m*A)+1 := by
      dsimp only [s,k]
      linear_combination hl + 2*u*A*hf
    linarith only [hid, show 0 < 2*u^2*(m*A) by positivity]
  refine least s k w (2*r) (d^2) (2*r^2-d^2) (d^2-2*s*k)
    hs hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by ring) hx hz ht ?_ ?_ ?_
  · exact unit_test (s*k) (d^2) r (by omega) hxpos hpr (by omega) hx
      (outer_left a b u v A B d r hu hv hr hl hh)
  · exact unit_test (s*w) (2*r^2-d^2) r (by omega) hzpos hpr (by omega) hz
      (outer_right r d hd hsz)
  · exact unit_test (k*w) (d^2-2*s*k) s (by omega) htpos hp (by omega) ht
      (middle cert a b u v A B d m n ha hb hu hv hA hB hm hn hd hr hl hh hf hg hi hj)

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_mo_181683_R1_H2_R1.H3 := by
  intro least cert a b u v A B d m n hd hl hh hr hc hf hg hi hj h1 h2 h3 h4
  have ha : 0 < a := by
    by_contra! h
    rw [show a = 0 by omega, zero_mul] at hr
    omega
  have hb : 0 < b := by
    by_contra! h
    rw [show b = 0 by omega, mul_zero] at hr
    omega
  have hu : 3 ≤ u := by
    by_contra! h
    have h' : u ≤ 2 := by omega
    nlinarith only [h1,h2,hb,Nat.mul_le_mul_right a h',Nat.mul_le_mul_right b h']
  have hv : 3 ≤ v := by
    by_contra! h
    have h' : v ≤ 2 := by omega
    nlinarith only [h3,h4,ha,Nat.mul_le_mul_right a h',Nat.mul_le_mul_right b h']
  have hA : 0 < A := by
    by_contra! h
    rw [show A = 0 by omega, mul_zero, mul_zero, zero_add] at hl
    nlinarith only [hl,Nat.pow_le_pow_left hd 2]
  have hB : 0 < B := by
    by_contra! h
    rw [show B = 0 by omega, mul_zero, mul_zero] at hh
    omega
  have hm : 0 < m := by
    by_contra! h
    rw [show m = 0 by omega, zero_mul] at hj
    omega
  have hn : 0 < n := by
    by_contra! h
    rw [show n = 0 by omega, mul_zero] at hj
    omega
  exact assemble least cert a b u v A B d m n (by exact_mod_cast ha) (by exact_mod_cast hb)
    (by exact_mod_cast hu) (by exact_mod_cast hv) (by exact_mod_cast hA)
    (by exact_mod_cast hB) (by exact_mod_cast hm) (by exact_mod_cast hn)
    (by exact_mod_cast hd) (by exact_mod_cast hr) (by exact_mod_cast hl)
    (by exact_mod_cast hh) (by exact_mod_cast hf) (by exact_mod_cast hg)
    (by exact_mod_cast hi) (by exact_mod_cast hj) (by exact_mod_cast hc)

end
end OMA.R_mo_181683_R1_H2_R1_H3_R1
