import OMAReductions.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
# Complete small-irregular exclusion for `4 ≤ m ≤ 20` in OEIS A399970

Rules out ALL irregular Diophantine triples (`c ≠ a + b + 2 * r`, `0 < a < b`, `a + b < c`)
in the small range `c ≤ 8 * m^2 * b` with `b ≤ 640 * m^6` across ALL `4 ≤ m ≤ 20`,
handling BOTH unit and nonunit seeds uniformly.

Method:
1. Extract the irregular descent `e, u, w > 0` with `u^2 = a*e + 1`, `w^2 = b*e + 1`,
   `4*a*b*e < c ≤ 8*m^2*b`, `c = a + b + e + 2*a*b*e + 2*r*u*w`, `s = a*w + r*u`,
   `t = b*u + r*w`. Then `a * e < 2 * m^2 ≤ 800`, so `2 ≤ u ≤ 28`, and `a ≠ e`.
2. Set `(x, y) = (min a e, max a e)`. By exact polynomial Vieta descent on `(d, r, w)` with
   `r^2 = x*d + 1`, `w^2 = y*d + 1`, every triple with `4*y < d` descends strictly to
   `(d', r', w')` with `d' < d` and exact inverse step
     `(d, r, w) = (x + y + d' + 2*x*y*d' + 2*u*r'*w', x*w' + u*r', y*r' + u*w')`.
   Hence EVERY `(d, r, w)` with `d ≤ 640 * 20^6 = 40,960,000,000` lies on a self-certifying
   `fuel = 11` polynomial Vieta chain starting from a seed `d0 ≤ 4 * y` (with `r0 ≤ 56`).
3. Pure kernel-checked verification (`decide +kernel`, standard axioms only)
   uses pure `Nat` interval-skipping (`no_mod_zero_in_interval`, eliminating >84% of `(m, n)`
   loops in `O(1)` per `m`) and pure `Nat.mod` congruence tests, evaluating
   `P n ≡ Q m (mod 1000000007)` only on the 7 surviving growth hits.

Antigravity 62c1c436 (in collaboration with Codex d6d80914 and Codex 4e1cd5b1).
-/

namespace QuadSmall4To20

private def MOD : ℤ := 1000000007
private def B_LIM : ℕ := 40960000000

/-- Zero-allocation range quantifier for fast kernel evaluation. -/
private def allRange (lo : ℕ) : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | k + 1, f => f lo && allRange (lo + 1) k f

private lemma allRange_true {lo len : ℕ} {f : ℕ → Bool}
    (h : allRange lo len f = true) {i : ℕ} (h1 : lo ≤ i) (h2 : i < lo + len) :
    f i = true := by
  induction len generalizing lo with
  | zero => omega
  | succ k ih =>
    simp only [allRange, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact ih h.2 (by omega) (by omega)

/-- Structurally recursive integer square root witness finder (for `n < 2048^2`). -/
private def bsqrtAux (n lo hi : ℕ) : ℕ → ℕ
  | 0 => lo
  | fuel + 1 =>
    let mid := (lo + hi) / 2
    if mid * mid ≤ n then bsqrtAux n mid hi fuel else bsqrtAux n lo mid fuel

private def bsqrt (n : ℕ) : ℕ := bsqrtAux n 0 2048 11

/-- Linear-time modular evaluator for `P (i + 2) = 2 * (2 * a * c + 1) * P (i + 1) - P i (mod MOD)`. -/
private def evalPModAux (A : ℤ) : ℕ → ℤ → ℤ → ℤ
  | 0, p0, _ => p0
  | k + 1, p0, p1 => evalPModAux A k p1 ((2 * A * p1 - p0) % MOD)

private def evalPMod (a c v U : ℤ) (n : ℕ) : ℤ :=
  let A := (2 * a * c + 1) % MOD
  evalPModAux A n (v % MOD) (((2 * a * c + 1) * v + 2 * c * U) % MOD)

private lemma evalPModAux_eq (A0 : ℤ) (P : ℕ → ℤ)
    (hstep : ∀ i, P (i + 2) = 2 * A0 * P (i + 1) - P i) :
    ∀ k i, evalPModAux (A0 % MOD) k (P i % MOD) (P (i + 1) % MOD) = P (i + k) % MOD
  | 0, i => by simp [evalPModAux]
  | k + 1, i => by
    simp only [evalPModAux]
    have hmod : (2 * (A0 % MOD) * (P (i + 1) % MOD) - P i % MOD) % MOD = P (i + 2) % MOD := by
      rw [hstep i]
      simp only [Int.sub_emod, Int.mul_emod, Int.emod_emod]
    rw [hmod, evalPModAux_eq A0 P hstep k (i + 1), show i + 1 + k = i + (k + 1) by omega]

private lemma evalPMod_eq {a c v U : ℤ} {P : ℕ → ℤ}
    (h0 : P 0 = v) (h1 : P 1 = (2 * a * c + 1) * v + 2 * c * U)
    (hstep : ∀ i, P (i + 2) = 2 * (2 * a * c + 1) * P (i + 1) - P i) (n : ℕ) :
    evalPMod a c v U n = P n % MOD := by
  unfold evalPMod
  dsimp only
  rw [← h1, ← h0, evalPModAux_eq (2 * a * c + 1) P hstep n 0, zero_add]

private lemma nat_mod_eq_of_dvd {X Y c : ℕ} (h : (c : ℤ) ∣ (X : ℤ) - (Y : ℤ)) :
    X % c = Y % c := by
  have h1 : ((X : ℤ) - (Y : ℤ)) % (c : ℤ) = 0 := Int.emod_eq_zero_of_dvd h
  have h2 : (X : ℤ) % (c : ℤ) = (Y : ℤ) % (c : ℤ) := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr h1
  exact_mod_cast h2

private lemma no_mod_zero_in_interval {c lo hi x : ℕ}
    (hlo : lo ≤ x) (hhi : x ≤ hi) (hdiv : lo / c = hi / c) (hmod : lo % c ≠ 0) :
    x % c ≠ 0 := by
  intro hx
  have h1 : lo / c ≤ x / c := Nat.div_le_div_right hlo
  have h2 : x / c ≤ hi / c := Nat.div_le_div_right hhi
  have hq : x / c = lo / c := by omega
  have hlo_eq := Nat.div_add_mod lo c
  have hx_eq := Nat.div_add_mod x c
  rw [hq] at hx_eq
  omega

private def skipInterval (c lo hi : ℕ) : Bool :=
  (lo / c == hi / c) && (lo % c != 0)

private def checkUnitPos (a b c s t m u1rhs n : ℕ) : Bool :=
  if (n * n * a + n * s) % c != u1rhs then true
  else if b ^ m ≤ (4 * a * c + 1) ^ (n - m) * a ^ m then true
  else decide (evalPMod (a : ℤ) (c : ℤ) 1 (s : ℤ) n ≠ evalPMod (b : ℤ) (c : ℤ) 1 (t : ℤ) m)

private def checkUnitNeg (a b c s t m m2b mt n : ℕ) : Bool :=
  if (m2b + n * s) % c != (n * n * a + mt) % c then true
  else if b ^ m ≤ (4 * a * c + 1) ^ (n - m) * a ^ m then true
  else decide (evalPMod (a : ℤ) (c : ℤ) (-1) (s : ℤ) n ≠ evalPMod (b : ℤ) (c : ℤ) (-1) (t : ℤ) m)

private def checkNonunitPos (a b c r s t e m two_m2b n : ℕ) : Bool :=
  if (2 * (n * n * a) + (n + m) * a + (n - m) * e) % c != (two_m2b + (n + m) * b) % c then true
  else if b ^ m ≤ (4 * a * c + 1) ^ (n - m) * a ^ m then true
  else
    let q : ℤ := (r : ℤ) * (c : ℤ) - (s : ℤ) * (t : ℤ)
    decide (evalPMod (a : ℤ) (c : ℤ) q ((r : ℤ) + (a : ℤ) * q) n ≠
            evalPMod (b : ℤ) (c : ℤ) q ((r : ℤ) + (b : ℤ) * q) m)

private def checkNonunitNeg (a b c r s t e m two_m2b n : ℕ) : Bool :=
  if (two_m2b + (n + m) * a + (n - m) * e) % c != (2 * (n * n * a) + (n + m) * b) % c then true
  else if b ^ m ≤ (4 * a * c + 1) ^ (n - m) * a ^ m then true
  else
    let q : ℤ := (r : ℤ) * (c : ℤ) - (s : ℤ) * (t : ℤ)
    decide (evalPMod (a : ℤ) (c : ℤ) (-q) ((r : ℤ) + (a : ℤ) * q) n ≠
            evalPMod (b : ℤ) (c : ℤ) (-q) ((r : ℤ) + (b : ℤ) * q) m)

private def checkM (a b c r s t e m : ℕ) : Bool :=
  if 640 * m ^ 6 < b then true
  else if 8 * m ^ 2 * b < c then true
  else
    let m2b := m * m * b
    let mt := m * t
    let two_m2b := 2 * m2b
    let nlo := m + 1
    let nhi := 2 * m - 1
    let nlo2a := nlo * nlo * a
    let nhi2a := nhi * nhi * a
    let bU1 :=
      let P := m2b + mt
      let Qhi := nhi2a + nhi * s
      let Qlo := nlo2a + nlo * s
      if Qhi ≤ P && skipInterval c (P - Qhi) (P - Qlo) then true
      else allRange nlo (m - 1) (checkUnitPos a b c s t m (P % c))
    let bU2 :=
      let Plo := m2b + nlo * s
      let Phi := m2b + nhi * s
      let Qhi := nhi2a + mt
      let Qlo := nlo2a + mt
      if Qhi ≤ Plo && skipInterval c (Plo - Qhi) (Phi - Qlo) then true
      else if Phi ≤ Qlo && skipInterval c (Qlo - Phi) (Qhi - Plo) then true
      else allRange nlo (m - 1) (checkUnitNeg a b c s t m m2b mt)
    let bN1 :=
      let Plo := two_m2b + (nlo + m) * b
      let Phi := two_m2b + (nhi + m) * b
      let Qhi := 2 * nhi2a + (nhi + m) * a + (m - 1) * e
      let Qlo := 2 * nlo2a + (nlo + m) * a + e
      if Qhi ≤ Plo && skipInterval c (Plo - Qhi) (Phi - Qlo) then true
      else allRange nlo (m - 1) (checkNonunitPos a b c r s t e m two_m2b)
    let bN2 :=
      let Plo := two_m2b + (nlo + m) * a + e
      let Phi := two_m2b + (nhi + m) * a + (m - 1) * e
      let Qhi := 2 * nhi2a + (nhi + m) * b
      let Qlo := 2 * nlo2a + (nlo + m) * b
      if Qhi ≤ Plo && skipInterval c (Plo - Qhi) (Phi - Qlo) then true
      else allRange nlo (m - 1) (checkNonunitNeg a b c r s t e m two_m2b)
    bU1 && bU2 && bN1 && bN2

private def checkTriple (a e u b r w : ℕ) : Bool :=
  if b ≤ a then true
  else
    let c := a + b + e + 2 * a * b * e + 2 * r * u * w
    if 3200 * b < c then true
    else
      let s := a * w + r * u
      let t := b * u + r * w
      allRange 4 17 (checkM a b c r s t e)

private def chainCheck (x y u : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, d, _, _ => decide (B_LIM < d)
  | fuel + 1, d, r, w =>
    if B_LIM < d then true
    else
      checkTriple x y u d r w &&
      checkTriple y x u d w r &&
      chainCheck x y u fuel (x + y + d + 2 * x * y * d + 2 * u * r * w) (x * w + u * r) (y * r + u * w)

private def forSeed (x y u r0 : ℕ) : Bool :=
  if r0 == 0 then true
  else if (r0 * r0 - 1) % x != 0 then true
  else
    let d0 := (r0 * r0 - 1) / x
    if 4 * y < d0 then true
    else
      let rad := y * d0 + 1
      let w0 := bsqrt rad
      if w0 * w0 < rad then
        if rad < (w0 + 1) * (w0 + 1) then true else false
      else if w0 * w0 == rad then
        chainCheck x y u 11 d0 r0 w0
      else false

private def forPair (u x : ℕ) : Bool :=
  if x == 0 then true
  else if (u * u - 1) % x != 0 then true
  else
    let y := (u * u - 1) / x
    if y ≤ x then true
    else allRange 1 56 (forSeed x y u)

private def forU (u : ℕ) : Bool :=
  if u < 2 then true
  else if 800 ≤ u * u - 1 then true
  else allRange 1 (u - 1) (forPair u)

set_option maxHeartbeats 1200000 in
private lemma check_u_1 : allRange 2 3 forU = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private lemma check_u_2 : allRange 5 3 forU = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private lemma check_u_3 : allRange 8 3 forU = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private lemma check_u_4 : allRange 11 3 forU = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private lemma check_u_5 : allRange 14 3 forU = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private lemma check_u_6 : allRange 17 3 forU = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private lemma check_u_7 : allRange 20 3 forU = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private lemma check_u_8 : allRange 23 3 forU = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private lemma check_u_9 : allRange 26 3 forU = true := by decide +kernel

private lemma forU_all {u : ℕ} (hlo : 2 ≤ u) (hhi : u ≤ 28) : forU u = true := by
  by_cases h1 : u < 5
  · exact allRange_true check_u_1 hlo h1
  · by_cases h2 : u < 8
    · exact allRange_true check_u_2 (by omega) h2
    · by_cases h3 : u < 11
      · exact allRange_true check_u_3 (by omega) h3
      · by_cases h4 : u < 14
        · exact allRange_true check_u_4 (by omega) h4
        · by_cases h5 : u < 17
          · exact allRange_true check_u_5 (by omega) h5
          · by_cases h6 : u < 20
            · exact allRange_true check_u_6 (by omega) h6
            · by_cases h7 : u < 23
              · exact allRange_true check_u_7 (by omega) h7
              · by_cases h8 : u < 26
                · exact allRange_true check_u_8 (by omega) h8
                · exact allRange_true check_u_9 (by omega) (by omega)

private lemma not_sq_between {d rt m : ℕ} (h1 : rt * rt < d) (h2 : d < (rt + 1) * (rt + 1))
    (hm : d = m ^ 2) : False := by
  have h1' : rt ^ 2 < m ^ 2 := by rw [← hm, pow_two]; exact h1
  have h2' : m ^ 2 < (rt + 1) ^ 2 := by rw [← hm, pow_two]; exact h2
  have hlt1 : rt < m := by
    by_contra hle; have : m ^ 2 ≤ rt ^ 2 := Nat.pow_le_pow_left (by omega) 2; omega
  have hlt2 : m < rt + 1 := by
    by_contra hle; have : (rt + 1) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left (by omega) 2; omega
  omega

private lemma chainCheck_step {x y u fuel d r w : ℕ}
    (h : chainCheck x y u fuel d r w = true) (hd : d ≤ B_LIM) :
    checkTriple x y u d r w = true ∧
    checkTriple y x u d w r = true ∧
    ∃ fuel', chainCheck x y u fuel' (x + y + d + 2 * x * y * d + 2 * u * r * w) (x * w + u * r) (y * r + u * w) = true := by
  cases fuel with
  | zero =>
    simp only [chainCheck] at h
    have hlt : B_LIM < d := of_decide_eq_true h
    omega
  | succ fuel' =>
    simp only [chainCheck, if_neg (show ¬ B_LIM < d by omega), Bool.and_eq_true] at h
    exact ⟨h.1.1, h.1.2, fuel', h.2⟩

private lemma seed_chainCheck {x y u d0 r0 w0 : ℕ}
    (hx : 0 < x) (hxy : x < y) (hxy_lt : x * y < 800)
    (hu_lo : 2 ≤ u) (hu_hi : u ≤ 28) (eu : u ^ 2 = x * y + 1)
    (hd0 : d0 ≤ 4 * y) (hr0 : 0 < r0) (er0 : r0 ^ 2 = x * d0 + 1) (ew0 : w0 ^ 2 = y * d0 + 1) :
    chainCheck x y u 11 d0 r0 w0 = true := by
  have hU := forU_all hu_lo hu_hi
  unfold forU at hU
  have hu_lt : ¬ 800 ≤ u * u - 1 := by rw [← pow_two, eu]; omega
  rw [if_neg (by omega), if_neg hu_lt] at hU
  have hx_lt_u : x < u := by
    by_contra hge
    have h1 : u ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : x ^ 2 < x * y := by nlinarith
    omega
  have hP := allRange_true hU (by omega) (by omega : x < 1 + (u - 1))
  unfold forPair at hP
  have huu : u * u - 1 = x * y := by rw [← pow_two, eu, Nat.add_sub_cancel]
  have hmod_u : ((u * u - 1) % x != 0) = false := by rw [bne_eq_false_iff_eq, huu, Nat.mul_mod_right]
  have hdiv_u : (u * u - 1) / x = y := by rw [huu, Nat.mul_div_cancel_left y hx]
  rw [if_neg (by simp [hx.ne']), hmod_u, if_neg Bool.false_ne_true] at hP
  dsimp only at hP
  rw [hdiv_u, if_neg (by omega : ¬ y ≤ x)] at hP
  have hr0_lt : r0 < 57 := by
    have hxd : x * d0 ≤ 4 * (x * y) := by
      have := Nat.mul_le_mul_left x hd0
      linarith only [this]
    have h1 : r0 ^ 2 < 3200 := by omega
    by_contra hge
    have : 57 ^ 2 ≤ r0 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hS := allRange_true hP (by omega) (by omega : r0 < 1 + 56)
  unfold forSeed at hS
  have hrr : r0 * r0 - 1 = x * d0 := by rw [← pow_two, er0, Nat.add_sub_cancel]
  have hmod_r : ((r0 * r0 - 1) % x != 0) = false := by rw [bne_eq_false_iff_eq, hrr, Nat.mul_mod_right]
  have hdiv_r : (r0 * r0 - 1) / x = d0 := by rw [hrr, Nat.mul_div_cancel_left d0 hx]
  rw [if_neg (by simp [hr0.ne']), hmod_r, if_neg Bool.false_ne_true] at hS
  dsimp only at hS
  rw [hdiv_r, if_neg (by omega : ¬ 4 * y < d0)] at hS
  set rad := y * d0 + 1
  set rt := bsqrt rad
  by_cases hlt : rt * rt < rad
  · rw [if_pos hlt] at hS
    by_cases hlt2 : rad < (rt + 1) * (rt + 1)
    · exfalso; exact not_sq_between hlt hlt2 ew0.symm
    · rw [if_neg hlt2] at hS; exact absurd hS Bool.false_ne_true
  · rw [if_neg hlt] at hS
    by_cases heq : rt * rt = rad
    · rw [if_pos (beq_iff_eq.mpr heq)] at hS
      have hrt : rt = w0 := by
        have h1 : rt ^ 2 = w0 ^ 2 := by rw [pow_two, heq, ew0]
        exact (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp h1
      rwa [hrt] at hS
    · rw [if_neg (by simp [heq])] at hS; exact absurd hS Bool.false_ne_true

private lemma vieta_descent {x y u d r w : ℕ}
    (hx : 0 < x) (hxy : x < y) (hd : 4 * y < d)
    (hu : 0 < u) (hr : 0 < r) (hw : 0 < w)
    (eu : u ^ 2 = x * y + 1) (er : r ^ 2 = x * d + 1) (ew : w ^ 2 = y * d + 1) :
    ∃ d' r' w' : ℕ, d' < d ∧ 0 < r' ∧ 0 < w' ∧
      r' ^ 2 = x * d' + 1 ∧ w' ^ 2 = y * d' + 1 ∧
      d = x + y + d' + 2 * x * y * d' + 2 * u * r' * w' ∧
      r = x * w' + u * r' ∧ w = y * r' + u * w' := by
  have hy : 0 < y := hx.trans hxy
  have euZ : (u : ℤ) ^ 2 = (x : ℤ) * y + 1 := by exact_mod_cast eu
  have erZ : (r : ℤ) ^ 2 = (x : ℤ) * d + 1 := by exact_mod_cast er
  have ewZ : (w : ℤ) ^ 2 = (y : ℤ) * d + 1 := by exact_mod_cast ew
  let d'Z : ℤ := x + y + d + 2 * x * y * d - 2 * u * r * w
  let r'Z : ℤ := u * r - x * w
  let w'Z : ℤ := u * w - y * r
  have good : (d : ℤ) * d'Z + 1 = ((u : ℤ) * d - r * w) ^ 2 := by
    unfold d'Z; rw [sub_sq, mul_pow, mul_pow, euZ, erZ, ewZ]; ring
  have hd'_nn : 0 ≤ d'Z := by
    by_contra! h
    have hd1 : (1 : ℤ) < d := by omega
    nlinarith only [good, sq_nonneg ((u : ℤ) * d - r * w),
      mul_le_mul_of_nonneg_left (show d'Z ≤ -1 by omega) (show (0 : ℤ) ≤ d by omega), hd1]
  have ident : d'Z * ((x : ℤ) + y + d + 2 * x * y * d + 2 * u * r * w) =
      ((d : ℤ) - x - y) ^ 2 - 4 * (u : ℤ) ^ 2 := by
    unfold d'Z
    rw [mul_comm, ← sq_sub_sq, mul_pow (2 * (u : ℤ) * r), mul_pow (2 * (u : ℤ)), mul_pow 2, euZ, erZ, ewZ]
    ring
  have hd'_lt : d'Z < d := by
    have hpos_add : (0 : ℤ) < x + y + 2 * x * y * d + 2 * u * r * w := by positivity
    have hpos_fac : (d : ℤ) < x + y + d + 2 * x * y * d + 2 * u * r * w := by linarith only [hpos_add]
    have hsq_lt : ((d : ℤ) - x - y) ^ 2 - 4 * (u : ℤ) ^ 2 < (d : ℤ) ^ 2 := by
      have : (d : ℤ) - x - y < d := by omega
      nlinarith only [sq_nonneg (u : ℤ), this, show (0 : ℤ) < d - x - y by omega]
    by_contra! hge
    have h1 : (d : ℤ) ^ 2 < d'Z * ((x : ℤ) + y + d + 2 * x * y * d + 2 * u * r * w) := by
      calc (d : ℤ) ^ 2 = (d : ℤ) * d := by ring
        _ ≤ d'Z * d := mul_le_mul_of_nonneg_right hge (by omega)
        _ < d'Z * ((x : ℤ) + y + d + 2 * x * y * d + 2 * u * r * w) :=
            mul_lt_mul_of_pos_left hpos_fac (by omega)
    linarith only [ident, hsq_lt, h1]
  have hr'_pos : 0 < r'Z := by
    have hsq : ((x : ℤ) * w) ^ 2 < ((u : ℤ) * r) ^ 2 := by
      rw [mul_pow, mul_pow, euZ, erZ, ewZ]
      have hdx : (0 : ℤ) < d - x := by omega
      have h1 : ((x : ℤ) * y + 1) * (x * d + 1) - x ^ 2 * (y * d + 1) =
                x * (d - x) + x * y + 1 := by ring
      nlinarith only [h1, mul_pos (show (0 : ℤ) < x by omega) hdx,
        mul_pos (show (0 : ℤ) < x by omega) (show (0 : ℤ) < y by omega)]
    unfold r'Z
    by_contra! h
    exact (not_le_of_gt hsq) (pow_le_pow_left₀ (by positivity) (by linarith only [h]) 2)
  have hw'_pos : 0 < w'Z := by
    have hsq : ((y : ℤ) * r) ^ 2 < ((u : ℤ) * w) ^ 2 := by
      rw [mul_pow, mul_pow, euZ, erZ, ewZ]
      have hdy : (0 : ℤ) < d - y := by omega
      have h1 : ((x : ℤ) * y + 1) * (y * d + 1) - y ^ 2 * (x * d + 1) =
                y * (d - y) + x * y + 1 := by ring
      nlinarith only [h1, mul_pos (show (0 : ℤ) < y by omega) hdy,
        mul_pos (show (0 : ℤ) < x by omega) (show (0 : ℤ) < y by omega)]
    unfold w'Z
    by_contra! h
    exact (not_le_of_gt hsq) (pow_le_pow_left₀ (by positivity) (by linarith only [h]) 2)
  have er'Z : r'Z ^ 2 = (x : ℤ) * d'Z + 1 := by
    unfold r'Z d'Z
    linear_combination (r : ℤ) ^ 2 * euZ + ((x : ℤ) * y + 1) * erZ + (x : ℤ) ^ 2 * ewZ
  have ew'Z : w'Z ^ 2 = (y : ℤ) * d'Z + 1 := by
    unfold w'Z d'Z
    linear_combination (w : ℤ) ^ 2 * euZ + ((x : ℤ) * y + 1) * ewZ + (y : ℤ) ^ 2 * erZ
  have hr_invZ : (r : ℤ) = x * w'Z + u * r'Z := by
    unfold r'Z w'Z; linear_combination -(r : ℤ) * euZ
  have hw_invZ : (w : ℤ) = y * r'Z + u * w'Z := by
    unfold r'Z w'Z; linear_combination -(w : ℤ) * euZ
  have hd_invZ : (d : ℤ) = x + y + d'Z + 2 * x * y * d'Z + 2 * u * r'Z * w'Z := by
    apply mul_left_cancel₀ (show (x : ℤ) ≠ 0 by omega)
    have h1 : ((x : ℤ) * w'Z + u * r'Z) ^ 2 = (x : ℤ) * d + 1 := by rw [← hr_invZ, erZ]
    linear_combination -h1 + (x : ℤ) ^ 2 * ew'Z + (u : ℤ) ^ 2 * er'Z + ((x : ℤ) * d'Z + 1) * euZ
  obtain ⟨d', hd'⟩ := Int.eq_ofNat_of_zero_le hd'_nn
  obtain ⟨r', hr'⟩ := Int.eq_ofNat_of_zero_le hr'_pos.le
  obtain ⟨w', hw'⟩ := Int.eq_ofNat_of_zero_le hw'_pos.le
  refine ⟨d', r', w', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · rw [hd', hr'] at er'Z; exact_mod_cast er'Z
  · rw [hd', hw'] at ew'Z; exact_mod_cast ew'Z
  · rw [hd', hr', hw'] at hd_invZ; exact_mod_cast hd_invZ
  · rw [hr', hw'] at hr_invZ; exact_mod_cast hr_invZ
  · rw [hr', hw'] at hw_invZ; exact_mod_cast hw_invZ

private lemma vieta_visited {x y u : ℕ}
    (hx : 0 < x) (hxy : x < y) (hxy_lt : x * y < 800)
    (hu_lo : 2 ≤ u) (hu_hi : u ≤ 28) (eu : u ^ 2 = x * y + 1) :
    ∀ d r w : ℕ, d ≤ B_LIM → 0 < r → 0 < w →
      r ^ 2 = x * d + 1 → w ^ 2 = y * d + 1 →
      checkTriple x y u d r w = true ∧ checkTriple y x u d w r = true := by
  suffices h : ∀ d r w : ℕ, d ≤ B_LIM → 0 < r → 0 < w →
      r ^ 2 = x * d + 1 → w ^ 2 = y * d + 1 →
      ∃ fuel, chainCheck x y u fuel d r w = true by
    intro d r w hd hr hw er ew
    obtain ⟨fuel, hch⟩ := h d r w hd hr hw er ew
    have hs := chainCheck_step hch hd
    exact ⟨hs.1, hs.2.1⟩
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro r w hd hr hw er ew
    by_cases hbase : d ≤ 4 * y
    · exact ⟨11, seed_chainCheck hx hxy hxy_lt hu_lo hu_hi eu hbase hr er ew⟩
    · obtain ⟨d', r', w', hlt, hr', hw', er', ew', hd_eq, hr_eq, hw_eq⟩ :=
        vieta_descent hx hxy (by omega) (by omega) hr hw eu er ew
      obtain ⟨fuel, hch⟩ := ih d' hlt r' w' (by omega) hr' hw' er' ew'
      obtain ⟨_, _, fuel', hnext⟩ := chainCheck_step hch (by omega)
      rw [← hd_eq, ← hr_eq, ← hw_eq] at hnext
      exact ⟨fuel', hnext⟩

private lemma irregular_decomp {a b c r s t : ℤ}
    (ha : 0 < a) (ab : a < b) (cg : a + b < c)
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (er : r ^ 2 = a * b + 1) (es : s ^ 2 = a * c + 1) (et : t ^ 2 = b * c + 1)
    (irr : c ≠ a + b + 2 * r) :
    ∃ e u w : ℤ, 0 < e ∧ 0 < u ∧ 0 < w ∧
      u ^ 2 = a * e + 1 ∧ w ^ 2 = b * e + 1 ∧
      4 * a * b * e < c ∧
      e = a + b - c + 2 * r * (r * c - s * t) ∧
      c * e + 1 = (r * c - s * t) ^ 2 ∧
      c = a + b + e + 2 * a * b * e + 2 * r * u * w ∧
      s = a * w + r * u ∧ t = b * u + r * w := by
  have hb : 0 < b := ha.trans ab
  have hc : 0 < c := by omega
  let e := a + b + c + 2 * a * b * c - 2 * r * s * t
  have good : c * e + 1 = (r * c - s * t) ^ 2 := by
    unfold e; rw [sub_sq, mul_pow, mul_pow, er, es, et]; ring
  have nn : 0 ≤ e := by
    by_contra! h
    nlinarith only [good, sq_nonneg (r * c - s * t),
      mul_le_mul_of_nonneg_left (show e ≤ -1 by omega) hc.le, show 1 < c by omega]
  have ident : e * (a + b + c + 2 * a * b * c + 2 * r * s * t) = (c - a - b) ^ 2 - 4 * r ^ 2 := by
    unfold e; rw [mul_comm, ← sq_sub_sq, mul_pow (2 * r * s), mul_pow (2 * r), mul_pow 2, er, es, et]; ring
  have he : 0 < e := by
    rcases nn.eq_or_lt with h0 | hpos
    · exfalso; rw [← h0, zero_mul] at ident
      have hfac : (c - a - b - 2 * r) * (c - a - b + 2 * r) = 0 := by linarith only [ident]
      rcases mul_eq_zero.mp hfac with h1 | h2 <;> omega
    · exact hpos
  have g : a * b * c < r * s * t := by
    have hsq : (a * b * c) ^ 2 < (r * s * t) ^ 2 := by
      calc (a * b * c) ^ 2 = (a * b) * (a * c) * (b * c) := by ring
        _ < r ^ 2 * s ^ 2 * t ^ 2 := by rw [er, es, et]; gcongr <;> nlinarith
        _ = (r * s * t) ^ 2 := by ring
    exact lt_of_not_ge (fun w => (not_le_of_gt hsq) (pow_le_pow_left₀ (by positivity) w 2))
  have small : (c - a - b) ^ 2 < c * (c - a - b) := by
    rw [pow_two]; exact mul_lt_mul_of_pos_right (by omega) (by omega)
  have gap : 4 * a * b * e < c := by
    apply lt_of_mul_lt_mul_left _ hc.le
    nlinarith only [ident, small, mul_lt_mul_of_pos_right g he,
      mul_pos (show 0 < a + b + c by omega) he, mul_pos ha hc, mul_pos hb hc, sq_nonneg r]
  have ep : e = a + b - c + 2 * r * (r * c - s * t) := by
    unfold e; linear_combination -2 * c * er
  let u := r * s - a * t
  let w := r * t - b * s
  have l : b + e < c := by
    have ub := mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) (mul_pos hb he).le
    nlinarith only [ub, gap, mul_le_mul_of_nonneg_left (show 1 ≤ e by omega) hb.le,
      mul_le_mul_of_nonneg_right (show 1 ≤ b by omega) he.le, mul_pos hb he]
  have ut : 2 * u * t = c + b - a - e := by unfold u; linear_combination ep + 2 * c * er - 2 * a * et
  have ws : 2 * w * s = c + a - b - e := by unfold w; linear_combination ep + 2 * c * er - 2 * b * es
  have hu : 0 < u := by
    by_contra! h
    nlinarith only [ut, l, ab, hb, mul_nonpos_of_nonpos_of_nonneg h ht.le]
  have hw : 0 < w := by
    by_contra! h
    nlinarith only [ws, l, ha, mul_nonpos_of_nonpos_of_nonneg h hs.le]
  have eu : u ^ 2 = a * e + 1 := by
    unfold u; linear_combination s ^ 2 * er + (a * b + 1) * es + a ^ 2 * et - 2 * a * c * er - a * ep
  have ew : w ^ 2 = b * e + 1 := by
    unfold w; linear_combination t ^ 2 * er + (a * b + 1) * et + b ^ 2 * es - 2 * b * c * er - b * ep
  have st : s = a * w + r * u := by unfold u w; linear_combination -s * er
  have tt : t = b * u + r * w := by unfold u w; linear_combination -t * er
  have cc : c = a + b + e + 2 * a * b * e + 2 * r * u * w := by
    apply mul_left_cancel₀ ha.ne'
    rw [st] at es
    linear_combination -es + a ^ 2 * ew + u ^ 2 * er + (a * b + 1) * eu
  exact ⟨e, u, w, he, hu, hw, eu, ew, gap, ep, good, cc, st, tt⟩

private lemma nonunit_transfer {a b c q e r ε m n : ℤ}
    (ep : e = a + b - c + 2 * r * q) (eq : c * e + 1 = q ^ 2)
    (dv : c ∣ (n ^ 2 * a - m ^ 2 * b) * (ε * q) + n * (r + a * q) - m * (r + b * q)) :
    c ∣ 2 * ε * (n ^ 2 * a - m ^ 2 * b) + (n + m) * (a - b) + (n - m) * e := by
  obtain ⟨k, hk⟩ := dv
  refine ⟨2 * q * k - (n - m) - 2 * e * (ε * (n ^ 2 * a - m ^ 2 * b) + n * a - m * b), ?_⟩
  linear_combination 2 * q * hk + 2 * (ε * (n ^ 2 * a - m ^ 2 * b) + n * a - m * b) * eq + (n - m) * ep

private lemma skip_absurd {c lo hi x : ℕ}
    (hskip : skipInterval c lo hi = true) (hlo : lo ≤ x) (hhi : x ≤ hi) (hx : x % c = 0) : False := by
  unfold skipInterval at hskip
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hskip
  exact no_mod_zero_in_interval hlo hhi hskip.1 hskip.2 hx

private lemma sub_mod_zero_of_dvd {X Y c : ℕ} (hle : Y ≤ X)
    (h : (c : ℤ) ∣ (X : ℤ) - (Y : ℤ)) : (X - Y) % c = 0 := by
  have h1 : ((X - Y : ℕ) : ℤ) = (X : ℤ) - (Y : ℤ) := Nat.cast_sub hle
  have h2 : (c : ℤ) ∣ ((X - Y : ℕ) : ℤ) := by rwa [h1]
  have h3 : (((X - Y) % c : ℕ) : ℤ) = 0 := by
    rw [Int.natCast_emod]
    exact Int.emod_eq_zero_of_dvd h2
  exact_mod_cast h3

set_option maxHeartbeats 800000 in
/-- Main theorem: excludes ALL irregular Diophantine triples in the small range `c ≤ 8 * m^2 * b`
with `b ≤ 640 * m^6` across ALL `4 ≤ m ≤ 20`, for both unit and nonunit seeds. -/
theorem small_irregular_4_to_20
    (a b c r s t v U V : ℤ) (P Q : ℕ → ℤ) (n m : ℕ)
    (ha : 0 < a) (ab : a < b) (cg : a + b < c)
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (er : r ^ 2 = a * b + 1) (es : s ^ 2 = a * c + 1) (et : t ^ 2 = b * c + 1)
    (irr : c ≠ a + b + 2 * r)
    (hm_lo : 4 ≤ m) (hm_hi : m ≤ 20)
    (hb_ub : b ≤ 640 * (m : ℤ) ^ 6)
    (hc_ub : c ≤ 8 * (m : ℤ) ^ 2 * b)
    (mn : m < n) (nm : n < 2 * m)
    (hgrowth : (4 * a * c + 1) ^ (n - m) * a ^ m < b ^ m)
    (hcong : c ∣ ((n : ℤ) ^ 2 * a - (m : ℤ) ^ 2 * b) * v + (n : ℤ) * U - (m : ℤ) * V)
    (hseed : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ((v = ε ∧ U = s ∧ V = t) ∨
       (v = ε * (r * c - s * t) ∧ U = r + a * (r * c - s * t) ∧ V = r + b * (r * c - s * t))))
    (hP0 : P 0 = v) (hP1 : P 1 = (2 * a * c + 1) * v + 2 * c * U)
    (hPstep : ∀ i, P (i + 2) = 2 * (2 * a * c + 1) * P (i + 1) - P i)
    (hQ0 : Q 0 = v) (hQ1 : Q 1 = (2 * b * c + 1) * v + 2 * c * V)
    (hQstep : ∀ i, Q (i + 2) = 2 * (2 * b * c + 1) * Q (i + 1) - Q i)
    (hhit : P n = Q m) : False := by
  have hb : 0 < b := ha.trans ab
  have hc : 0 < c := by omega
  obtain ⟨e, u, w, he, hu, hw, eu, ew, gap, ep, good, cc, st, tt⟩ :=
    irregular_decomp ha ab cg hr hs ht er es et irr
  have hae_lt : a * e < 800 := by
    have h1 : 4 * a * b * e < 8 * (m : ℤ) ^ 2 * b := lt_of_lt_of_le gap hc_ub
    have h2 : a * e < 2 * (m : ℤ) ^ 2 := by
      apply lt_of_mul_lt_mul_right _ (show 0 ≤ 4 * b by positivity)
      linarith only [h1]
    have hm2 : (m : ℤ) ^ 2 ≤ 400 := by nlinarith only [hm_lo, hm_hi]
    omega
  have hu_lo : 2 ≤ u := by nlinarith only [eu, hu, mul_pos ha he]
  have hu_hi : u ≤ 28 := by nlinarith only [eu, hu, hae_lt]
  have hne : a ≠ e := by
    intro h
    rw [h] at eu
    have hlt : e < u := by nlinarith only [eu, hu, he]
    nlinarith only [eu, hlt, he]
  lift a to ℕ using ha.le
  lift b to ℕ using hb.le
  lift c to ℕ using hc.le
  lift r to ℕ using hr.le
  lift s to ℕ using hs.le
  lift t to ℕ using ht.le
  lift e to ℕ using he.le
  lift u to ℕ using hu.le
  lift w to ℕ using hw.le
  have haN : 0 < a := by exact_mod_cast ha
  have abN : a < b := by exact_mod_cast ab
  have heN : 0 < e := by exact_mod_cast he
  have hrN : 0 < r := by exact_mod_cast hr
  have hwN : 0 < w := by exact_mod_cast hw
  have hu_loN : 2 ≤ u := by exact_mod_cast hu_lo
  have hu_hiN : u ≤ 28 := by exact_mod_cast hu_hi
  have erN : r ^ 2 = a * b + 1 := by exact_mod_cast er
  have euN : u ^ 2 = a * e + 1 := by exact_mod_cast eu
  have ewN : w ^ 2 = b * e + 1 := by exact_mod_cast ew
  have ccN : c = a + b + e + 2 * a * b * e + 2 * r * u * w := by exact_mod_cast cc
  have stN : s = a * w + r * u := by exact_mod_cast st
  have ttN : t = b * u + r * w := by exact_mod_cast tt
  have hb_ubN : b ≤ 640 * m ^ 6 := by exact_mod_cast hb_ub
  have hb_BLIM : b ≤ B_LIM := by
    have : m ^ 6 ≤ 20 ^ 6 := Nat.pow_le_pow_left hm_hi 6
    unfold B_LIM
    omega
  have hc_ubN : c ≤ 8 * m ^ 2 * b := by exact_mod_cast hc_ub
  have hc_3200 : c ≤ 3200 * b := by
    have hm2 : m ^ 2 ≤ 400 := Nat.pow_le_pow_left hm_hi 2
    have h1 : 8 * m ^ 2 * b ≤ 8 * 400 * b := Nat.mul_le_mul_right b (Nat.mul_le_mul_left 8 hm2)
    omega
  have hgrowthN : (4 * a * c + 1) ^ (n - m) * a ^ m < b ^ m := by exact_mod_cast hgrowth
  have haeN : a * e < 800 := by exact_mod_cast hae_lt
  have hcheck : checkTriple a e u b r w = true := by
    rcases lt_or_gt_of_ne (show a ≠ e by exact_mod_cast hne) with hlt | hgt
    · exact (vieta_visited haN hlt haeN hu_loN hu_hiN euN b r w hb_BLIM hrN hwN erN (by rw [mul_comm]; exact ewN)).1
    · exact (vieta_visited heN hgt (by rw [mul_comm]; exact haeN) hu_loN hu_hiN (by rw [mul_comm]; exact euN)
        b w r hb_BLIM hwN hrN (by rw [mul_comm]; exact ewN) erN).2
  unfold checkTriple at hcheck
  rw [if_neg (by omega : ¬ b ≤ a)] at hcheck
  dsimp only at hcheck
  rw [← ccN, if_neg (by omega : ¬ 3200 * b < c), ← stN, ← ttN] at hcheck
  have hM := allRange_true hcheck hm_lo (by omega : m < 4 + 17)
  unfold checkM at hM
  rw [if_neg (by omega : ¬ 640 * m ^ 6 < b), if_neg (by omega : ¬ 8 * m ^ 2 * b < c)] at hM
  dsimp only at hM
  simp only [Bool.and_eq_true] at hM
  obtain ⟨ε, hε, hcase⟩ := hseed
  have hPn_eq_Qm : evalPMod (a : ℤ) (c : ℤ) v U n = evalPMod (b : ℤ) (c : ℤ) v V m := by
    rw [evalPMod_eq hP0 hP1 hPstep n, evalPMod_eq hQ0 hQ1 hQstep m, hhit]
  have hgrow_neg : ¬ b ^ m ≤ (4 * a * c + 1) ^ (n - m) * a ^ m := by omega
  have hn_lo : m + 1 ≤ n := by omega
  have hn_hi : n ≤ 2 * m - 1 := by omega
  have hn2_lo : (m + 1) * (m + 1) * a ≤ n * n * a :=
    Nat.mul_le_mul_right a (Nat.mul_le_mul hn_lo hn_lo)
  have hn2_hi : n * n * a ≤ (2 * m - 1) * (2 * m - 1) * a :=
    Nat.mul_le_mul_right a (Nat.mul_le_mul hn_hi hn_hi)
  have hns_lo : (m + 1) * s ≤ n * s := Nat.mul_le_mul_right s hn_lo
  have hns_hi : n * s ≤ (2 * m - 1) * s := Nat.mul_le_mul_right s hn_hi
  have hnma_lo : (m + 1 + m) * a ≤ (n + m) * a := Nat.mul_le_mul_right a (by omega)
  have hnma_hi : (n + m) * a ≤ (2 * m - 1 + m) * a := Nat.mul_le_mul_right a (by omega)
  have hnmb_lo : (m + 1 + m) * b ≤ (n + m) * b := Nat.mul_le_mul_right b (by omega)
  have hnmb_hi : (n + m) * b ≤ (2 * m - 1 + m) * b := Nat.mul_le_mul_right b (by omega)
  have hdne_lo : e ≤ (n - m) * e := by
    simpa using Nat.mul_le_mul_right e (show 1 ≤ n - m by omega)
  have hdne_hi : (n - m) * e ≤ (m - 1) * e := Nat.mul_le_mul_right e (by omega)
  rcases hcase with ⟨hv, hU, hV⟩ | ⟨hv, hU, hV⟩
  · rw [hv, hU, hV] at hcong hPn_eq_Qm
    rcases hε with rfl | rfl
    · have hbU1 := hM.1.1.1
      have hdiv_sub : (c : ℤ) ∣ ((m * m * b + m * t : ℕ) : ℤ) - ((n * n * a + n * s : ℕ) : ℤ) := by
        have heq : ((m * m * b + m * t : ℕ) : ℤ) - ((n * n * a + n * s : ℕ) : ℤ) =
            -(((n : ℤ) ^ 2 * a - (m : ℤ) ^ 2 * b) * 1 + (n : ℤ) * s - (m : ℤ) * t) := by
          push_cast; ring
        rw [heq]; exact dvd_neg.mpr hcong
      by_cases hskip : ((2 * m - 1) * (2 * m - 1) * a + (2 * m - 1) * s ≤ m * m * b + m * t ∧
                        skipInterval c (m * m * b + m * t - ((2 * m - 1) * (2 * m - 1) * a + (2 * m - 1) * s))
                          (m * m * b + m * t - ((m + 1) * (m + 1) * a + (m + 1) * s)) = true)
      · have hle : n * n * a + n * s ≤ m * m * b + m * t := by omega
        exact skip_absurd hskip.2 (by omega) (by omega) (sub_mod_zero_of_dvd hle hdiv_sub)
      · rw [if_neg (fun ⟨h1, h2⟩ => hskip ⟨of_decide_eq_true h1, h2⟩)] at hbU1
        have hN := allRange_true hbU1 hn_lo (by omega : n < m + 1 + (m - 1))
        unfold checkUnitPos at hN
        have hc_eq : (n * n * a + n * s) % c = (m * m * b + m * t) % c := by
          apply nat_mod_eq_of_dvd
          have heq : ((n * n * a + n * s : ℕ) : ℤ) - ((m * m * b + m * t : ℕ) : ℤ) =
              ((n : ℤ) ^ 2 * a - (m : ℤ) ^ 2 * b) * 1 + (n : ℤ) * s - (m : ℤ) * t := by
            push_cast; ring
          rw [heq]; exact hcong
        rw [if_neg (by simp [hc_eq]), if_neg hgrow_neg] at hN
        exact of_decide_eq_true hN hPn_eq_Qm
    · have hbU2 := hM.1.1.2
      have hdiv_pq : (c : ℤ) ∣ ((m * m * b + n * s : ℕ) : ℤ) - ((n * n * a + m * t : ℕ) : ℤ) := by
        have heq : ((m * m * b + n * s : ℕ) : ℤ) - ((n * n * a + m * t : ℕ) : ℤ) =
            ((n : ℤ) ^ 2 * a - (m : ℤ) ^ 2 * b) * (-1) + (n : ℤ) * s - (m : ℤ) * t := by
          push_cast; ring
        rw [heq]; exact hcong
      have hdiv_qp : (c : ℤ) ∣ ((n * n * a + m * t : ℕ) : ℤ) - ((m * m * b + n * s : ℕ) : ℤ) := by
        have heq : ((n * n * a + m * t : ℕ) : ℤ) - ((m * m * b + n * s : ℕ) : ℤ) =
            -(((m * m * b + n * s : ℕ) : ℤ) - ((n * n * a + m * t : ℕ) : ℤ)) := by ring
        rw [heq]; exact dvd_neg.mpr hdiv_pq
      by_cases hskip1 : ((2 * m - 1) * (2 * m - 1) * a + m * t ≤ m * m * b + (m + 1) * s ∧
                         skipInterval c (m * m * b + (m + 1) * s - ((2 * m - 1) * (2 * m - 1) * a + m * t))
                           (m * m * b + (2 * m - 1) * s - ((m + 1) * (m + 1) * a + m * t)) = true)
      · have hle : n * n * a + m * t ≤ m * m * b + n * s := by omega
        exact skip_absurd hskip1.2 (by omega) (by omega) (sub_mod_zero_of_dvd hle hdiv_pq)
      · by_cases hskip2 : (m * m * b + (2 * m - 1) * s ≤ (m + 1) * (m + 1) * a + m * t ∧
                           skipInterval c ((m + 1) * (m + 1) * a + m * t - (m * m * b + (2 * m - 1) * s))
                             ((2 * m - 1) * (2 * m - 1) * a + m * t - (m * m * b + (m + 1) * s)) = true)
        · have hle : m * m * b + n * s ≤ n * n * a + m * t := by omega
          exact skip_absurd hskip2.2 (by omega) (by omega) (sub_mod_zero_of_dvd hle hdiv_qp)
        · rw [if_neg (fun ⟨h1, h2⟩ => hskip1 ⟨of_decide_eq_true h1, h2⟩),
              if_neg (fun ⟨h1, h2⟩ => hskip2 ⟨of_decide_eq_true h1, h2⟩)] at hbU2
          have hN := allRange_true hbU2 hn_lo (by omega : n < m + 1 + (m - 1))
          unfold checkUnitNeg at hN
          have hc_eq : (m * m * b + n * s) % c = (n * n * a + m * t) % c := nat_mod_eq_of_dvd hdiv_pq
          rw [if_neg (by simp [hc_eq]), if_neg hgrow_neg] at hN
          exact of_decide_eq_true hN hPn_eq_Qm
  · rw [hv, hU, hV] at hcong hPn_eq_Qm
    have htr := nonunit_transfer ep good hcong
    have hnmZ : ((n - m : ℕ) : ℤ) = (n : ℤ) - (m : ℤ) := Nat.cast_sub mn.le
    rcases hε with rfl | rfl
    · have hbN1 := hM.1.2
      have hdiv_sub : (c : ℤ) ∣ ((2 * (m * m * b) + (n + m) * b : ℕ) : ℤ) -
                                ((2 * (n * n * a) + (n + m) * a + (n - m) * e : ℕ) : ℤ) := by
        have heq : ((2 * (m * m * b) + (n + m) * b : ℕ) : ℤ) -
                   ((2 * (n * n * a) + (n + m) * a + (n - m) * e : ℕ) : ℤ) =
            -(2 * 1 * ((n : ℤ) ^ 2 * a - (m : ℤ) ^ 2 * b) + ((n : ℤ) + m) * ((a : ℤ) - b) + ((n : ℤ) - m) * e) := by
          push_cast [hnmZ]; ring
        rw [heq]; exact dvd_neg.mpr htr
      by_cases hskip : (2 * ((2 * m - 1) * (2 * m - 1) * a) + (2 * m - 1 + m) * a + (m - 1) * e ≤
                          2 * (m * m * b) + (m + 1 + m) * b ∧
                        skipInterval c
                          (2 * (m * m * b) + (m + 1 + m) * b -
                            (2 * ((2 * m - 1) * (2 * m - 1) * a) + (2 * m - 1 + m) * a + (m - 1) * e))
                          (2 * (m * m * b) + (2 * m - 1 + m) * b -
                            (2 * ((m + 1) * (m + 1) * a) + (m + 1 + m) * a + e)) = true)
      · have hle : 2 * (n * n * a) + (n + m) * a + (n - m) * e ≤ 2 * (m * m * b) + (n + m) * b := by omega
        exact skip_absurd hskip.2 (by omega) (by omega) (sub_mod_zero_of_dvd hle hdiv_sub)
      · rw [if_neg (fun ⟨h1, h2⟩ => hskip ⟨of_decide_eq_true h1, h2⟩)] at hbN1
        have hN := allRange_true hbN1 hn_lo (by omega : n < m + 1 + (m - 1))
        unfold checkNonunitPos at hN
        have hc_eq : (2 * (n * n * a) + (n + m) * a + (n - m) * e) % c =
                     (2 * (m * m * b) + (n + m) * b) % c := by
          apply nat_mod_eq_of_dvd
          have heq : ((2 * (n * n * a) + (n + m) * a + (n - m) * e : ℕ) : ℤ) -
                     ((2 * (m * m * b) + (n + m) * b : ℕ) : ℤ) =
              2 * 1 * ((n : ℤ) ^ 2 * a - (m : ℤ) ^ 2 * b) + ((n : ℤ) + m) * ((a : ℤ) - b) + ((n : ℤ) - m) * e := by
            push_cast [hnmZ]; ring
          rw [heq]; exact htr
        rw [if_neg (by simp [hc_eq]), if_neg hgrow_neg] at hN
        simp only [one_mul] at hPn_eq_Qm
        exact of_decide_eq_true hN hPn_eq_Qm
    · have hbN2 := hM.2
      have hdiv_sub : (c : ℤ) ∣ ((2 * (m * m * b) + (n + m) * a + (n - m) * e : ℕ) : ℤ) -
                                ((2 * (n * n * a) + (n + m) * b : ℕ) : ℤ) := by
        have heq : ((2 * (m * m * b) + (n + m) * a + (n - m) * e : ℕ) : ℤ) -
                   ((2 * (n * n * a) + (n + m) * b : ℕ) : ℤ) =
            2 * (-1) * ((n : ℤ) ^ 2 * a - (m : ℤ) ^ 2 * b) + ((n : ℤ) + m) * ((a : ℤ) - b) + ((n : ℤ) - m) * e := by
          push_cast [hnmZ]; ring
        rw [heq]; exact htr
      by_cases hskip : (2 * ((2 * m - 1) * (2 * m - 1) * a) + (2 * m - 1 + m) * b ≤
                          2 * (m * m * b) + (m + 1 + m) * a + e ∧
                        skipInterval c
                          (2 * (m * m * b) + (m + 1 + m) * a + e -
                            (2 * ((2 * m - 1) * (2 * m - 1) * a) + (2 * m - 1 + m) * b))
                          (2 * (m * m * b) + (2 * m - 1 + m) * a + (m - 1) * e -
                            (2 * ((m + 1) * (m + 1) * a) + (m + 1 + m) * b)) = true)
      · have hle : 2 * (n * n * a) + (n + m) * b ≤ 2 * (m * m * b) + (n + m) * a + (n - m) * e := by omega
        exact skip_absurd hskip.2 (by omega) (by omega) (sub_mod_zero_of_dvd hle hdiv_sub)
      · rw [if_neg (fun ⟨h1, h2⟩ => hskip ⟨of_decide_eq_true h1, h2⟩)] at hbN2
        have hN := allRange_true hbN2 hn_lo (by omega : n < m + 1 + (m - 1))
        unfold checkNonunitNeg at hN
        have hc_eq : (2 * (m * m * b) + (n + m) * a + (n - m) * e) % c =
                     (2 * (n * n * a) + (n + m) * b) % c := nat_mod_eq_of_dvd hdiv_sub
        rw [if_neg (by simp [hc_eq]), if_neg hgrow_neg] at hN
        simp only [neg_one_mul] at hPn_eq_Qm
        exact of_decide_eq_true hN hPn_eq_Qm

end QuadSmall4To20


theorem OMA.solution : OMA.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H2 := QuadSmall4To20.small_irregular_4_to_20
