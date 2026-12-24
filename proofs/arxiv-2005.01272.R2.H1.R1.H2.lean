import OMAReductions.R_arxiv_2005_01272_R2_H1_R1

namespace LeafModP

open OMA.S_arxiv_2005_01272

private noncomputable def deltaPS {K : Type*} [CommRing K] (f : PowerSeries K) : PowerSeries K :=
  PowerSeries.mk fun n => (n : K) * PowerSeries.coeff n f

private lemma deltaPS_coeff {K : Type*} [CommRing K] (f : PowerSeries K) (n : ℕ) :
    PowerSeries.coeff n (deltaPS f) = (n : K) * PowerSeries.coeff n f :=
  PowerSeries.coeff_mk n _

private lemma ps_coeff_mul {K : Type*} [CommRing K] (f g : PowerSeries K) (n : ℕ) :
    PowerSeries.coeff n (f * g) = ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i f * PowerSeries.coeff (n - i) g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g)]

private lemma deltaPS_add {K : Type*} [CommRing K] (f g : PowerSeries K) :
    deltaPS (f + g) = deltaPS f + deltaPS g := by
  ext n; simp [deltaPS_coeff, mul_add]

private lemma deltaPS_sub {K : Type*} [CommRing K] (f g : PowerSeries K) :
    deltaPS (f - g) = deltaPS f - deltaPS g := by
  ext n; simp [deltaPS_coeff, mul_sub]

private lemma deltaPS_neg {K : Type*} [CommRing K] (f : PowerSeries K) :
    deltaPS (-f) = -deltaPS f := by
  ext n; simp [deltaPS_coeff]

private lemma deltaPS_C {K : Type*} [CommRing K] (c : K) :
    deltaPS (PowerSeries.C c) = 0 := by
  ext n; rw [deltaPS_coeff, PowerSeries.coeff_C]; split_ifs with h <;> simp [h]

private lemma deltaPS_one {K : Type*} [CommRing K] : deltaPS (1 : PowerSeries K) = 0 := by
  rw [← map_one PowerSeries.C, deltaPS_C]

private lemma deltaPS_smul {K : Type*} [CommRing K] (c : K) (f : PowerSeries K) :
    deltaPS (c • f) = c • deltaPS f := by
  ext n; simp [deltaPS_coeff]; ring

private lemma deltaPS_mul {K : Type*} [CommRing K] (f g : PowerSeries K) :
    deltaPS (f * g) = deltaPS f * g + f * deltaPS g := by
  ext n
  rw [deltaPS_coeff, map_add, ps_coeff_mul, ps_coeff_mul, ps_coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
  rw [deltaPS_coeff, deltaPS_coeff]
  have hcast : (n : K) = (i : K) + ((n - i : ℕ) : K) := by rw [← Nat.cast_add, Nat.add_sub_of_le hi']
  rw [hcast]; ring

private lemma deltaPS_pow {K : Type*} [CommRing K] (f : PowerSeries K) (k : ℕ) :
    deltaPS (f ^ k) = PowerSeries.C (k : K) * (f ^ (k - 1) * deltaPS f) := by
  induction k with
  | zero => simp [deltaPS_one]
  | succ k ih =>
    rw [pow_succ, deltaPS_mul, ih]
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.cast_succ, map_add, map_one, pow_succ]
      ring

private lemma deltaPS_X {K : Type*} [CommRing K] :
    deltaPS (PowerSeries.X : PowerSeries K) = PowerSeries.X := by
  ext n; rw [deltaPS_coeff, PowerSeries.coeff_X]; split_ifs with h <;> simp [h]

private lemma C_mul_eq_smul {R : Type*} [CommRing R] (c : R) (f : PowerSeries R) :
    PowerSeries.C c * f = c • f := by
  ext n; simp [PowerSeries.coeff_C_mul]

private def sigmaNat (r n : ℕ) : ℕ := ∑ d ∈ n.divisors, d ^ r

private noncomputable def sigmaPS (r : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (∑ d ∈ n.divisors, (d : ℚ) ^ r)

private lemma sigmaPS_coeff (r n : ℕ) :
    PowerSeries.coeff n (sigmaPS r) = if n = 0 then 0 else (sigmaNat r n : ℚ) := by
  rw [sigmaPS, PowerSeries.coeff_mk]
  split_ifs with h
  · rfl
  · simp [sigmaNat]

private noncomputable def E2 : PowerSeries ℚ := 1 - (24 : ℚ) • sigmaPS 1
private noncomputable def E4 : PowerSeries ℚ := 1 + (240 : ℚ) • sigmaPS 3
private noncomputable def E6 : PowerSeries ℚ := 1 - (504 : ℚ) • sigmaPS 5
private noncomputable def E8 : PowerSeries ℚ := 1 + (480 : ℚ) • sigmaPS 7
private noncomputable def E10 : PowerSeries ℚ := 1 - (264 : ℚ) • sigmaPS 9
private noncomputable def E12 : PowerSeries ℚ := 1 + (65520 / 691 : ℚ) • sigmaPS 11
private noncomputable def E14 : PowerSeries ℚ := 1 - (24 : ℚ) • sigmaPS 13
private noncomputable def partGF : PowerSeries ℚ := PowerSeries.mk fun n => (Fintype.card (Nat.Partition n) : ℚ)
private lemma partGF_coeff (n : ℕ) : PowerSeries.coeff n partGF = (Fintype.card (Nat.Partition n) : ℚ) :=
  PowerSeries.coeff_mk n _

private noncomputable def partGFZ0 : PowerSeries ℤ := PowerSeries.mk fun n => (Fintype.card (Nat.Partition n) : ℤ)
private lemma partGFZ0_isUnit : IsUnit partGFZ0 := by
  refine PowerSeries.isUnit_iff_constantCoeff.2 ?_
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, partGFZ0, PowerSeries.coeff_mk]
  have h0 : Fintype.card (Nat.Partition 0) = 1 := by decide
  rw [h0]; exact isUnit_one

private noncomputable def eulerProd {K : Type*} [CommRing K] : PowerSeries K :=
  PowerSeries.map (Int.castRingHom K) ((partGFZ0_isUnit.unit⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)

private lemma eulerProd_constantCoeff {K : Type*} [CommRing K] :
    PowerSeries.constantCoeff (eulerProd (K := K)) = 1 := by
  have h1 : (((partGFZ0_isUnit.unit⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)) * partGFZ0 = 1 := by
    have h := partGFZ0_isUnit.unit.inv_mul
    rwa [IsUnit.unit_spec] at h
  have hc := congrArg PowerSeries.constantCoeff h1
  rw [map_mul, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff] at hc
  change PowerSeries.coeff 0 _ * PowerSeries.coeff 0 (PowerSeries.mk fun n => (Fintype.card (Nat.Partition n) : ℤ)) = 1 at hc
  rw [PowerSeries.coeff_mk] at hc
  have h0 : Fintype.card (Nat.Partition 0) = 1 := by decide
  rw [h0, Nat.cast_one, mul_one] at hc
  rw [eulerProd, ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map, hc, map_one]

private lemma map_eulerProd {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (eulerProd (K := R)) = eulerProd (K := S) := by
  ext n; simp [eulerProd, PowerSeries.coeff_map]

private lemma eulerProd_mul_partGF : eulerProd (K := ℚ) * partGF = 1 := by
  have h1 : (((partGFZ0_isUnit.unit⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)) * partGFZ0 = 1 := by
    have h := partGFZ0_isUnit.unit.inv_mul
    rwa [IsUnit.unit_spec] at h
  have h2 := congrArg (PowerSeries.map (Int.castRingHom ℚ)) h1
  rw [map_mul, map_one] at h2
  have hp : PowerSeries.map (Int.castRingHom ℚ) partGFZ0 = partGF := by
    ext n; simp [partGFZ0, partGF, PowerSeries.coeff_map]
  rwa [hp] at h2

private noncomputable def DeltaPS : PowerSeries ℚ := PowerSeries.X * (eulerProd (K := ℚ)) ^ 24

private noncomputable def crankMoment (a : ℕ) : PowerSeries ℚ :=
  if a = 0 then partGF
  else PowerSeries.mk fun n => (-2 : ℚ) * ∑ p : Nat.Partition n, (crank p : ℚ) ^ (2 * a - 1) * (numOnes p : ℚ)

private noncomputable def rankMoment (a : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => ∑ p : Nat.Partition n, (rank p : ℚ) ^ (2 * a)

private noncomputable def C3_moment (a : ℕ) : PowerSeries ℚ :=
  eulerProd ^ 2 *
    ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (a + 1 - i),
      (((2 * a).factorial : ℚ) / (((2 * i).factorial : ℚ) * ((2 * j).factorial : ℚ) * ((2 * (a - i - j)).factorial : ℚ))) •
        (crankMoment i * crankMoment j * crankMoment (a - i - j))

private lemma crankMoment_zero : crankMoment 0 = partGF := rfl
private lemma rankMoment_zero : rankMoment 0 = partGF := by ext n; simp [rankMoment, partGF]
private lemma Mω_odd_moment (a n : ℕ) (ha : 1 ≤ a) :
    (-2 : ℚ) * ∑ p : Nat.Partition n, (crank p : ℚ) ^ (2 * a - 1) * (numOnes p : ℚ) =
      PowerSeries.coeff n (crankMoment a) := by
  have hne : a ≠ 0 := by omega
  simp [crankMoment, hne]
private lemma euler2_partGF3 : eulerProd (K := ℚ) ^ 2 * (partGF * partGF * partGF) = partGF := by
  calc eulerProd (K := ℚ) ^ 2 * (partGF * partGF * partGF) = (eulerProd (K := ℚ) * partGF) ^ 2 * partGF := by ring
    _ = partGF := by rw [eulerProd_mul_partGF, one_pow, one_mul]

private lemma C3_moment_eq (a : ℕ) :
    C3_moment a = eulerProd ^ 2 *
      ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (a + 1 - i),
        (((2 * a).factorial : ℚ) / (((2 * i).factorial : ℚ) * ((2 * j).factorial : ℚ) * ((2 * (a - i - j)).factorial : ℚ))) •
          (crankMoment i * crankMoment j * crankMoment (a - i - j)) := rfl


private lemma C_intCast {R : Type*} [CommRing R] (c : ℤ) :
    PowerSeries.C (c : R) = (c : PowerSeries R) := map_intCast _ c
private lemma C_ofNat {R : Type*} [CommRing R] (n : ℕ) [n.AtLeastTwo] :
    PowerSeries.C (OfNat.ofNat n : R) = OfNat.ofNat n := map_ofNat _ n
private lemma deltaPS_zero {R : Type*} [CommRing R] : deltaPS (0 : PowerSeries R) = 0 := by
  ext n; simp [deltaPS_coeff]
private lemma zmod_intCast_eq {p : ℕ} (a b : ℤ) (h : (a : ZMod p) = (b : ZMod p)) :
    ((a : ℤ) : PowerSeries (ZMod p)) = ((b : ℤ) : PowerSeries (ZMod p)) := by
  rw [← C_intCast, ← C_intCast, h]
private lemma zmod_C_neg_eq {p : ℕ} (a b : ZMod p) (h : -a = b) :
    -PowerSeries.C a = PowerSeries.C b := by rw [← map_neg, h]
private lemma zmod_C_intCast_eq {p : ℕ} (c : ℤ) (a : ZMod p) (h : (c : ZMod p) = a) :
    ((c : ℤ) : PowerSeries (ZMod p)) = PowerSeries.C a := by rw [← C_intCast, h]
private lemma zmod_C_mul_intCast_one {p : ℕ} (a : ZMod p) (b : ℤ) (h : a * (b : ZMod p) = 1) :
    PowerSeries.C a * ((b : ℤ) : PowerSeries (ZMod p)) = 1 := by
  rw [← C_intCast, ← map_mul, h, map_one]
abbrev P3Z := List (ℕ × ℕ × ℕ × ℤ)
def p3zIns (a b d : ℕ) (c : ℤ) : P3Z → P3Z
  | [] => if c == 0 then [] else [(a, b, d, c)]
  | (a', b', d', c') :: rest =>
    if a == a' && b == b' && d == d' then
      let s := c + c'
      if s == 0 then rest else (a', b', d', s) :: rest
    else if (a < a') || (a == a' && b < b') || (a == a' && b == b' && d < d') then
      if c == 0 then (a', b', d', c') :: rest else (a, b, d, c) :: (a', b', d', c') :: rest
    else
      (a', b', d', c') :: p3zIns a b d c rest
def p3zAdd (p q : P3Z) : P3Z :=
  p.foldl (fun acc x => p3zIns x.1 x.2.1 x.2.2.1 x.2.2.2 acc) q
def p3zScale (c : ℤ) (p : P3Z) : P3Z :=
  if c == 0 then [] else p.foldl (fun acc x => p3zIns x.1 x.2.1 x.2.2.1 (c * x.2.2.2) acc) []
private lemma p3zScale_nil (c : ℤ) : p3zScale c [] = [] := by
  unfold p3zScale; split_ifs <;> rfl
def p3zMul (p q : P3Z) : P3Z :=
  p.foldl (fun acc x =>
    q.foldl (fun acc2 y =>
      p3zIns (x.1 + y.1) (x.2.1 + y.2.1) (x.2.2.1 + y.2.2.1) (x.2.2.2 * y.2.2.2) acc2) acc) []
def p3zDeltaP24 (p : P3Z) : P3Z :=
  p.foldl (fun acc x =>
    let a := x.1; let b := x.2.1; let d := x.2.2.1; let c := x.2.2.2
    let acc1 := p3zIns (a + 1) b d (c * (2 * (a : ℤ) + 8 * (b : ℤ) + 12 * (d : ℤ) - 1)) acc
    let acc2 := p3zIns a b d c acc1
    let acc3 := if a > 0 then p3zIns (a - 1) (b + 1) d (-2 * (a : ℤ) * c) acc2 else acc2
    let acc4 := if b > 0 then p3zIns a (b - 1) (d + 1) (-8 * (b : ℤ) * c) acc3 else acc3
    if d > 0 then p3zIns a (b + 2) (d - 1) (-12 * (d : ℤ) * c) acc4 else acc4) []
def evalP3 {R : Type*} [CommRing R] (e2 e4 e6 : R) : P3Z → R
  | [] => 0
  | (a, b, d, c) :: rest => (c : R) * (e2 ^ a * e4 ^ b * e6 ^ d) + evalP3 e2 e4 e6 rest
lemma evalP3_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (e2 e4 e6 : R) (p : P3Z) :
    φ (evalP3 e2 e4 e6 p) = evalP3 (φ e2) (φ e4) (φ e6) p := by
  induction p with
  | nil => simp [evalP3]
  | cons x rest ih =>
    rcases x with ⟨a, b, d, c⟩
    simp only [evalP3, map_add, map_mul, map_pow, map_intCast, ih]
lemma evalP3_ins {R : Type*} [CommRing R] (e2 e4 e6 : R) (a b d : ℕ) (c : ℤ) (p : P3Z) :
    evalP3 e2 e4 e6 (p3zIns a b d c p) = (c : R) * (e2 ^ a * e4 ^ b * e6 ^ d) + evalP3 e2 e4 e6 p := by
  induction p with
  | nil =>
    unfold p3zIns
    by_cases hc : c = 0
    · subst hc; simp [evalP3]
    · have hbeq : (c == 0) = false := beq_false_of_ne hc
      simp [hbeq, evalP3]
  | cons x rest ih =>
    rcases x with ⟨a', b', d', c'⟩
    unfold p3zIns
    by_cases heq : (a == a' && b == b' && d == d') = true
    · simp only [heq, ↓reduceIte]
      have ha : a = a' := by
        have := Bool.and_eq_true_iff.1 heq
        exact beq_iff_eq.1 (Bool.and_eq_true_iff.1 this.1).1
      have hb : b = b' := by
        have := Bool.and_eq_true_iff.1 heq
        exact beq_iff_eq.1 (Bool.and_eq_true_iff.1 this.1).2
      have hd : d = d' := beq_iff_eq.1 (Bool.and_eq_true_iff.1 heq).2
      subst ha; subst hb; subst hd
      by_cases hs : c + c' = 0
      · have hbeq : (c + c' == 0) = true := beq_iff_eq.2 hs
        simp only [hbeq, ↓reduceIte, evalP3]
        have hcast : ((c : R) + (c' : R)) = 0 := by rw [← Int.cast_add, hs, Int.cast_zero]
        calc evalP3 e2 e4 e6 rest = evalP3 e2 e4 e6 rest := rfl
          _ = ((c : R) + (c' : R)) * (e2 ^ a * e4 ^ b * e6 ^ d) + evalP3 e2 e4 e6 rest := by rw [hcast, zero_mul, zero_add]
          _ = (c : R) * (e2 ^ a * e4 ^ b * e6 ^ d) + ((c' : R) * (e2 ^ a * e4 ^ b * e6 ^ d) + evalP3 e2 e4 e6 rest) := by ring
      · have hbeq : (c + c' == 0) = false := beq_false_of_ne hs
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, evalP3, Int.cast_add]
        ring
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      split_ifs with hlt hc0
      · have hc : c = 0 := beq_iff_eq.1 hc0
        subst hc; simp [evalP3]
      · simp only [evalP3]
      · simp only [evalP3, ih]; ring
private lemma evalP3_foldl_ins {R : Type*} [CommRing R] (e2 e4 e6 : R) (p q : P3Z) :
    evalP3 e2 e4 e6 (p.foldl (fun acc x => p3zIns x.1 x.2.1 x.2.2.1 x.2.2.2 acc) q) =
      evalP3 e2 e4 e6 p + evalP3 e2 e4 e6 q := by
  induction p generalizing q with
  | nil => simp [evalP3]
  | cons x rest ih =>
    rcases x with ⟨a, b, d, c⟩
    simp only [List.foldl_cons, ih, evalP3_ins, evalP3]
    ring
lemma evalP3_add {R : Type*} [CommRing R] (e2 e4 e6 : R) (p q : P3Z) :
    evalP3 e2 e4 e6 (p3zAdd p q) = evalP3 e2 e4 e6 p + evalP3 e2 e4 e6 q :=
  evalP3_foldl_ins e2 e4 e6 p q
lemma evalP3_scale {R : Type*} [CommRing R] (e2 e4 e6 : R) (c : ℤ) (p : P3Z) :
    evalP3 e2 e4 e6 (p3zScale c p) = (c : R) * evalP3 e2 e4 e6 p := by
  unfold p3zScale
  by_cases hc : c = 0
  · subst hc; simp [evalP3]
  · have hbeq : (c == 0) = false := beq_false_of_ne hc
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    suffices ∀ q, evalP3 e2 e4 e6 (p.foldl (fun acc x => p3zIns x.1 x.2.1 x.2.2.1 (c * x.2.2.2) acc) q) =
        (c : R) * evalP3 e2 e4 e6 p + evalP3 e2 e4 e6 q by
      simpa [evalP3] using this []
    induction p with
    | nil => intro q; simp [evalP3]
    | cons x rest ih =>
      intro q; rcases x with ⟨a, b, d, k⟩
      simp only [List.foldl_cons, ih, evalP3_ins, evalP3, Int.cast_mul]
      ring
lemma evalP3_mul {R : Type*} [CommRing R] (e2 e4 e6 : R) (p q : P3Z) :
    evalP3 e2 e4 e6 (p3zMul p q) = evalP3 e2 e4 e6 p * evalP3 e2 e4 e6 q := by
  unfold p3zMul
  have hinner : ∀ (a1 b1 d1 : ℕ) (c1 : ℤ) (acc : P3Z),
      evalP3 e2 e4 e6 (q.foldl (fun acc2 y =>
        p3zIns (a1 + y.1) (b1 + y.2.1) (d1 + y.2.2.1) (c1 * y.2.2.2) acc2) acc) =
      (c1 : R) * (e2 ^ a1 * e4 ^ b1 * e6 ^ d1) * evalP3 e2 e4 e6 q + evalP3 e2 e4 e6 acc := by
    intro a1 b1 d1 c1
    induction q with
    | nil => intro acc; simp [evalP3]
    | cons y rest ih =>
      intro acc; rcases y with ⟨a2, b2, d2, c2⟩
      simp only [List.foldl_cons, ih, evalP3_ins, evalP3, pow_add, Int.cast_mul]
      ring
  suffices ∀ acc, evalP3 e2 e4 e6 (p.foldl (fun acc x =>
      q.foldl (fun acc2 y =>
        p3zIns (x.1 + y.1) (x.2.1 + y.2.1) (x.2.2.1 + y.2.2.1) (x.2.2.2 * y.2.2.2) acc2) acc) acc) =
      evalP3 e2 e4 e6 p * evalP3 e2 e4 e6 q + evalP3 e2 e4 e6 acc by
    simpa [evalP3] using this []
  induction p with
  | nil => intro acc; simp [evalP3]
  | cons x rest ih =>
    intro acc; rcases x with ⟨a1, b1, d1, c1⟩
    simp only [List.foldl_cons, ih, hinner, evalP3]
    ring

def sigP3Z : ℕ → P3Z
  | 1 => [(0, 0, 0, 1), (1, 0, 0, -1)]
  | 3 => [(0, 0, 0, -1), (0, 1, 0, 1)]
  | 5 => [(0, 0, 0, 1), (0, 0, 1, -1)]
  | 7 => [(0, 0, 0, -1), (0, 2, 0, 1)]
  | 9 => [(0, 0, 0, 1), (0, 1, 1, -1)]
  | 11 => [(0, 0, 0, -691), (0, 0, 2, 250), (0, 3, 0, 441)]
  | 13 => [(0, 0, 0, 1), (0, 2, 1, -1)]
  | _ => []

private lemma sigmaPS_1_eq : (24 : ℚ) • sigmaPS 1 = evalP3 E2 E4 E6 (sigP3Z 1) := by
  simp only [sigP3Z, evalP3, E2, pow_zero, pow_one, mul_one, Int.cast_one, Int.cast_neg,
    add_zero]; ring
private lemma sigmaPS_3_eq : (240 : ℚ) • sigmaPS 3 = evalP3 E2 E4 E6 (sigP3Z 3) := by
  simp only [sigP3Z, evalP3, E4, pow_zero, pow_one, mul_one, one_mul, Int.cast_one, Int.cast_neg,
    add_zero]; abel
private lemma sigmaPS_5_eq : (504 : ℚ) • sigmaPS 5 = evalP3 E2 E4 E6 (sigP3Z 5) := by
  simp only [sigP3Z, evalP3, E6, pow_zero, pow_one, mul_one, Int.cast_one, Int.cast_neg,
    add_zero]; ring
private lemma smul_cancel_q {c : ℚ} (hc : c ≠ 0) {f g : PowerSeries ℚ} (h : c • f = c • g) : f = g := by
  have h2 := congrArg (c⁻¹ • ·) h
  rwa [smul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul, one_smul] at h2
private lemma smul_eq_intCast_mul (q : ℚ) (z : ℤ) (hq : q = (z : ℚ)) (f : PowerSeries ℚ) :
    q • f = (z : PowerSeries ℚ) * f := by
  rw [hq, ← C_mul_eq_smul, map_intCast]

def mP3Z_0 : P3Z := [(0, 0, 0, 1)]
def mP3Z_1 : P3Z := [(0, 0, 0, 1), (1, 0, 0, -1)]
def mP3Z_2 : P3Z := [(0, 0, 0, 3), (0, 1, 0, 2), (1, 0, 0, -10), (2, 0, 0, 5)]

noncomputable def sigmaPSZ (r : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (sigmaNat r n : ℤ)
noncomputable def E2Z : PowerSeries ℤ := 1 - (24 : ℤ) • sigmaPSZ 1
noncomputable def E4Z : PowerSeries ℤ := 1 + (240 : ℤ) • sigmaPSZ 3
noncomputable def E6Z : PowerSeries ℤ := 1 - (504 : ℤ) • sigmaPSZ 5
noncomputable def E8Z : PowerSeries ℤ := 1 + (480 : ℤ) • sigmaPSZ 7
noncomputable def E10Z : PowerSeries ℤ := 1 - (264 : ℤ) • sigmaPSZ 9
noncomputable def E12Z_691 : PowerSeries ℤ := (691 : ℤ) • (1 : PowerSeries ℤ) + (65520 : ℤ) • sigmaPSZ 11
noncomputable def E14Z : PowerSeries ℤ := 1 - (24 : ℤ) • sigmaPSZ 13
noncomputable def partGFZ : PowerSeries ℤ := PowerSeries.mk fun n => (Fintype.card (Nat.Partition n) : ℤ)
noncomputable def DeltaPSZ : PowerSeries ℤ := PowerSeries.X * (eulerProd (K := ℤ)) ^ 24
noncomputable def rankMomentZ (a : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => ∑ p : Nat.Partition n, (rank p) ^ (2 * a)
noncomputable def crankMomentZ (a : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (-2 : ℤ) * ∑ p : Nat.Partition n, (crank p) ^ (2 * a - 1) * (numOnes p : ℤ)
noncomputable abbrev toQ : PowerSeries ℤ →+* PowerSeries ℚ := PowerSeries.map (Int.castRingHom ℚ)
noncomputable abbrev redP (p : ℕ) : PowerSeries ℤ →+* PowerSeries (ZMod p) := PowerSeries.map (Int.castRingHom (ZMod p))
lemma toQ_injective : Function.Injective toQ := by
  intro f g h; ext n
  have := congrArg (PowerSeries.coeff n) h
  simpa [toQ, PowerSeries.coeff_map] using this
lemma map_deltaPS {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f : PowerSeries R) :
    PowerSeries.map φ (deltaPS f) = deltaPS (PowerSeries.map φ f) := by
  ext n; simp [PowerSeries.coeff_map, deltaPS_coeff]
lemma toQ_sigmaPSZ (r : ℕ) : toQ (sigmaPSZ r) = sigmaPS r := by
  ext n; simp [toQ, PowerSeries.coeff_map, sigmaPSZ, sigmaPS_coeff]
lemma toQ_E2Z : toQ E2Z = E2 := by
  simp only [E2Z, E2, map_sub, map_one, zsmul_eq_mul, map_mul, map_intCast, toQ_sigmaPSZ, ← C_mul_eq_smul]
  rw [C_ofNat 24, Int.cast_ofNat]
lemma toQ_E4Z : toQ E4Z = E4 := by
  simp only [E4Z, E4, map_add, map_one, zsmul_eq_mul, map_mul, map_intCast, toQ_sigmaPSZ, ← C_mul_eq_smul]
  rw [C_ofNat 240, Int.cast_ofNat]
lemma toQ_E6Z : toQ E6Z = E6 := by
  simp only [E6Z, E6, map_sub, map_one, zsmul_eq_mul, map_mul, map_intCast, toQ_sigmaPSZ, ← C_mul_eq_smul]
  rw [C_ofNat 504, Int.cast_ofNat]
lemma toQ_E8Z : toQ E8Z = E8 := by
  simp only [E8Z, E8, map_add, map_one, zsmul_eq_mul, map_mul, map_intCast, toQ_sigmaPSZ, ← C_mul_eq_smul]
  rw [C_ofNat 480, Int.cast_ofNat]

lemma toQ_partGFZ : toQ partGFZ = partGF := by
  ext n; simp [toQ, PowerSeries.coeff_map, partGFZ, partGF_coeff]
lemma toQ_DeltaPSZ : toQ DeltaPSZ = DeltaPS := by
  simp [DeltaPSZ, DeltaPS, PowerSeries.map_X, map_eulerProd]
lemma toQ_rankMomentZ (a : ℕ) : toQ (rankMomentZ a) = rankMoment a := by
  ext n; simp [toQ, PowerSeries.coeff_map, rankMomentZ, rankMoment]
lemma toQ_crankMomentZ (a : ℕ) (ha : 1 ≤ a) : toQ (crankMomentZ a) = crankMoment a := by
  ext n
  rw [PowerSeries.coeff_map, crankMomentZ, PowerSeries.coeff_mk, ← Mω_odd_moment a n ha]
  simp only [map_mul, map_neg, map_ofNat, map_sum, map_pow, eq_intCast, map_natCast]
lemma toQ_evalP3Z (p : P3Z) : toQ (evalP3 E2Z E4Z E6Z p) = evalP3 E2 E4 E6 p := by
  rw [evalP3_map, toQ_E2Z, toQ_E4Z, toQ_E6Z]
lemma eulerProdZ_mul_partGFZ : eulerProd (K := ℤ) * partGFZ = 1 :=
  toQ_injective (by rw [map_mul, map_eulerProd, toQ_partGFZ, map_one]; exact eulerProd_mul_partGF)

lemma coeff_pow_prime_eq_zero {p : ℕ} [Fact p.Prime] (g : PowerSeries (ZMod p)) {m : ℕ} (hm : ¬ p ∣ m) :
    PowerSeries.coeff m (g ^ p) = 0 := by
  have htrunc : PowerSeries.coeff m (g ^ p) = ((g.trunc (m + 1) : Polynomial (ZMod p)) ^ p).coeff m := by
    have hcoeff : ∀ k ≤ m, PowerSeries.coeff k g = PowerSeries.coeff k (g.trunc (m + 1) : PowerSeries (ZMod p)) := fun k hk => by
      rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc, if_pos (by omega)]
    have hpow : ∀ r : ℕ, ∀ k ≤ m, PowerSeries.coeff k (g ^ r) =
        PowerSeries.coeff k ((g.trunc (m + 1) : PowerSeries (ZMod p)) ^ r) := fun r => by
      induction r with
      | zero => intro k _; simp
      | succ r ih =>
        intro k hk
        rw [pow_succ, pow_succ, ps_coeff_mul, ps_coeff_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := Finset.mem_range.1 hi
        rw [ih i (by omega), hcoeff (k - i) (by omega)]
    rw [hpow p m le_rfl, ← Polynomial.coe_pow, Polynomial.coeff_coe]
  rw [htrunc]
  generalize g.trunc (m + 1) = P
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    rw [add_pow_char, Polynomial.coeff_add, ih₁, ih₂, add_zero]
  | monomial n c =>
    rw [Polynomial.monomial_pow, Polynomial.coeff_monomial]
    rw [if_neg (fun h => hm ⟨n, h.symm.trans (mul_comm _ _)⟩)]
lemma coeff_prog_eq_zero_of_mul_pow_prime {p : ℕ} [Fact p.Prime]
    {f g : PowerSeries (ZMod p)} (hg0 : PowerSeries.constantCoeff g = 1)
    {r : ℕ} (hr : r < p) (hfg : ∀ n : ℕ, PowerSeries.coeff (p * n + r) (f * g ^ p) = 0) :
    ∀ n : ℕ, PowerSeries.coeff (p * n + r) f = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h0 := hfg n
    rw [ps_coeff_mul] at h0
    have hsingle : ∑ i ∈ Finset.range (p * n + r + 1),
        PowerSeries.coeff i f * PowerSeries.coeff (p * n + r - i) (g ^ p) =
        PowerSeries.coeff (p * n + r) f * PowerSeries.coeff 0 (g ^ p) := by
      rw [Finset.sum_eq_single (p * n + r)]
      · simp
      · intro i hi hne
        have hi' := Finset.mem_range.1 hi
        by_cases hdiv : p ∣ (p * n + r - i)
        · rcases hdiv with ⟨k, hk⟩
          have hk_pos : 0 < k := by
            rcases Nat.eq_zero_or_pos k with rfl | hpos
            · omega
            · exact hpos
          have hk_le : k ≤ n := by
            by_contra hgt; push Not at hgt
            have : p * n + r < p * k := by nlinarith
            omega
          have hi_eq : i = p * (n - k) + r := by
            have h1 : p * k ≤ p * n := Nat.mul_le_mul_left p hk_le
            have h2 : p * n + r - p * k = p * (n - k) + r := by rw [Nat.mul_sub]; omega
            have h3 : i = p * n + r - p * k := by omega
            rw [h3, h2]
          have hlt : n - k < n := by omega
          rw [hi_eq, ih (n - k) hlt, zero_mul]
        · rw [coeff_pow_prime_eq_zero g hdiv, mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) hnot
    rw [hsingle, PowerSeries.coeff_zero_eq_constantCoeff, map_pow, hg0, one_pow, mul_one] at h0
    exact h0
lemma coeff_mul_X_pow {R : Type*} [CommRing R] (k n : ℕ) (f : PowerSeries R) :
    PowerSeries.coeff (n + k) (PowerSeries.X ^ k * f) = PowerSeries.coeff n f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, ← Nat.add_assoc, PowerSeries.coeff_succ_X_mul, ih]
lemma coeff_deltaPS_sub_eq_zero {p : ℕ} (c : ZMod p) (G : PowerSeries (ZMod p)) {k : ℕ} (hk : (k : ZMod p) = c) :
    PowerSeries.coeff k (deltaPS G - PowerSeries.C c * G) = 0 := by
  rw [map_sub, deltaPS_coeff, PowerSeries.coeff_C_mul, hk, sub_self]
lemma deltaPS_mul_pow_prime {p : ℕ} [Fact p.Prime] (f g : PowerSeries (ZMod p)) :
    deltaPS (f * g ^ p) = deltaPS f * g ^ p := by
  rw [deltaPS_mul, deltaPS_pow, CharP.cast_eq_zero, map_zero, zero_mul, mul_zero, add_zero]
lemma deltaPS_iter_coeff {R : Type*} [CommRing R] (r n : ℕ) (f : PowerSeries R) :
    PowerSeries.coeff n (deltaPS^[r] f) = (n : R) ^ r * PowerSeries.coeff n f := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', deltaPS_coeff, ih, pow_succ']; ring
private lemma intModEq_of_zmod {p : ℕ} {a : ℤ} (h : (a : ZMod p) = 0) : a ≡ 0 [ZMOD (p : ℤ)] :=
  (ZMod.intCast_eq_intCast_iff a 0 p).1 (by simpa using h)
private lemma zmod_prog_cast (p m r : ℕ) : ((p * m + r : ℕ) : ZMod p) = (r : ZMod p) := by
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
private lemma constantCoeff_redP_eulerProd_pow (p : ℕ) :
    PowerSeries.constantCoeff (redP p (eulerProd (K := ℤ)) ^ p) = 1 := by
  rw [map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff, redP, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff, eulerProd_constantCoeff, map_one, one_pow]
lemma sigmaPSZ_fermat_mod {p : ℕ} [Fact p.Prime] :
    redP p (sigmaPSZ p) = redP p (sigmaPSZ 1) := by
  ext n; simp only [redP, PowerSeries.coeff_map, sigmaPSZ, PowerSeries.coeff_mk]
  split_ifs with h0
  · simp
  · simp only [sigmaNat, eq_intCast]; push_cast
    refine Finset.sum_congr rfl fun d _ => (ZMod.pow_card (d : ZMod p)).trans (pow_one _).symm
lemma Mω_odd_moment_mod {p : ℕ} [Fact p.Prime] (a n : ℕ) (ha : 1 ≤ a) (hp : Odd p) :
    ((PowerSeries.coeff n (redP p (crankMomentZ a))) : ZMod p) =
      (-2 : ZMod p) * ∑ m ∈ Finset.Icc 1 ((p - 1) / 2),
        ((m : ZMod p) ^ (2 * a - 1)) * ((Mω m p n - Mω (p - m) p n : ℤ) : ZMod p) := by
  rcases hp with ⟨h, rfl⟩
  have hpos : 0 < 2 * h + 1 := by omega
  have hhalf : (2 * h + 1 - 1) / 2 = h := by omega
  classical
  rw [hhalf, redP, PowerSeries.coeff_map, crankMomentZ, PowerSeries.coeff_mk]
  simp only [map_mul, map_neg, map_ofNat, map_sum, map_pow, eq_intCast, Int.cast_natCast]
  congr 1
  have hsplit : ∑ q : Nat.Partition n, ((crank q : ZMod (2 * h + 1)) ^ (2 * a - 1) * (numOnes q : ZMod (2 * h + 1))) =
      ∑ r ∈ Finset.range (2 * h + 1),
        ∑ q ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun q => (crank q % (2 * h + 1 : ℤ)).toNat = r),
          ((crank q : ZMod (2 * h + 1)) ^ (2 * a - 1) * (numOnes q : ZMod (2 * h + 1))) := by
    symm
    refine Finset.sum_fiberwise_of_maps_to (fun q _ => Finset.mem_range.2 ?_) _
    have hnn : 0 ≤ crank q % (2 * h + 1 : ℤ) := Int.emod_nonneg _ (by omega)
    have hlt : crank q % (2 * h + 1 : ℤ) < (2 * h + 1 : ℤ) := Int.emod_lt_of_pos _ (by omega)
    omega
  have hfib : ∀ r < 2 * h + 1,
      (Finset.univ : Finset (Nat.Partition n)).filter (fun q => (crank q % (2 * h + 1 : ℤ)).toNat = r) =
      (Finset.univ : Finset (Nat.Partition n)).filter (fun q => crank q ≡ (r : ℤ) [ZMOD (2 * h + 1 : ℕ)]) := by
    intro r hr; ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Int.ModEq]
    have hnn : 0 ≤ crank q % (2 * h + 1 : ℤ) := Int.emod_nonneg _ (by omega)
    have hr' : (r : ℤ) % ((2 * h + 1 : ℕ) : ℤ) = (r : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hr']; push_cast; constructor <;> intro h1
    · omega
    · rw [h1]; exact Int.toNat_natCast r
  rw [hsplit, Finset.sum_range_succ']
  have h0 : ∑ q ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun q => (crank q % (2 * h + 1 : ℤ)).toNat = 0),
      ((crank q : ZMod (2 * h + 1)) ^ (2 * a - 1) * (numOnes q : ZMod (2 * h + 1))) = 0 := by
    rw [hfib 0 hpos]
    refine Finset.sum_eq_zero fun q hq => ?_
    have hc0 : (crank q : ZMod (2 * h + 1)) = 0 := by
      have := (ZMod.intCast_eq_intCast_iff _ _ _).2 (Finset.mem_filter.1 hq).2
      simpa using this
    rw [hc0, zero_pow (by omega), zero_mul]
  rw [h0, add_zero]
  have hsplit2 : Finset.range (2 * h) = Finset.range h ∪ (Finset.range h).image (fun j => 2 * h - 1 - j) := by
    ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_image]
    constructor
    · intro hx; by_cases hlt : x < h
      · exact Or.inl hlt
      · exact Or.inr ⟨2 * h - 1 - x, by omega, by omega⟩
    · rintro (hx | ⟨j, hj, rfl⟩) <;> omega
  rw [hsplit2, Finset.sum_union]
  · rw [Finset.sum_image (by intro x hx y hy heq; simp only [Finset.mem_coe, Finset.mem_range] at hx hy; dsimp only at heq; omega),
      ← Finset.sum_add_distrib]
    refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_range] at hj; exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
    · intro _ _ _ _ heq; omega
    · intro m hm; simp only [Finset.mem_Icc] at hm; exact ⟨m - 1, Finset.mem_range.2 (by omega), by omega⟩
    · intro j hj; simp only [Finset.mem_range] at hj
      rw [hfib (j + 1) (by omega), hfib (2 * h - 1 - j + 1) (by omega),
        show 2 * h - 1 - j + 1 = 2 * h + 1 - (j + 1) by omega]
      have hsum1 : ∑ q ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun q => crank q ≡ ((j + 1 : ℕ) : ℤ) [ZMOD (2 * h + 1 : ℕ)]),
          ((crank q : ZMod (2 * h + 1)) ^ (2 * a - 1) * (numOnes q : ZMod (2 * h + 1))) =
          ((j + 1 : ℕ) : ZMod (2 * h + 1)) ^ (2 * a - 1) * ((Mω (j + 1) (2 * h + 1) n : ℤ) : ZMod (2 * h + 1)) := by
        unfold Mω; rw [Int.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q hq => ?_
        have := (ZMod.intCast_eq_intCast_iff _ _ _).2 (Finset.mem_filter.1 hq).2
        simp only [Int.cast_natCast] at this ⊢; rw [this]
      have hsum2 : ∑ q ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun q => crank q ≡ ((2 * h + 1 - (j + 1) : ℕ) : ℤ) [ZMOD (2 * h + 1 : ℕ)]),
          ((crank q : ZMod (2 * h + 1)) ^ (2 * a - 1) * (numOnes q : ZMod (2 * h + 1))) =
          -(((j + 1 : ℕ) : ZMod (2 * h + 1)) ^ (2 * a - 1) * ((Mω (2 * h + 1 - (j + 1)) (2 * h + 1) n : ℤ) : ZMod (2 * h + 1))) := by
        unfold Mω; rw [Int.cast_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hcq : (crank q : ZMod (2 * h + 1)) = -(((j + 1 : ℕ) : ZMod (2 * h + 1))) := by
          have := (ZMod.intCast_eq_intCast_iff _ _ _).2 (Finset.mem_filter.1 hq).2
          rw [this, Int.cast_natCast, Nat.cast_sub (by omega : j + 1 ≤ 2 * h + 1), CharP.cast_eq_zero, zero_sub]
        rw [hcq, Odd.neg_pow ⟨a - 1, by omega⟩]; simp only [Int.cast_natCast]; ring
      rw [hsum1, hsum2, Int.cast_sub]; ring
  · rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_image.1 hx2 with ⟨j, hj, rfl⟩
    simp only [Finset.mem_range] at hx1 hj; omega
noncomputable def evalL {p : ℕ} (x : PowerSeries (ZMod p)) : List (ZMod p) → PowerSeries (ZMod p)
  | [] => 0
  | c :: rest => PowerSeries.C c + x * evalL x rest
def lNorm {p : ℕ} : List (ZMod p) → List (ZMod p)
  | [] => []
  | c :: rest =>
    let r := lNorm rest
    if r.isEmpty && c == 0 then [] else c :: r
def lAddRaw {p : ℕ} : List (ZMod p) → List (ZMod p) → List (ZMod p)
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => (a + b) :: lAddRaw as bs
def lAdd {p : ℕ} (a b : List (ZMod p)) : List (ZMod p) := lNorm (lAddRaw a b)
def lScale {p : ℕ} (c : ZMod p) (a : List (ZMod p)) : List (ZMod p) :=
  if c == 0 then [] else lNorm (a.map (c * ·))
def lMul {p : ℕ} : List (ZMod p) → List (ZMod p) → List (ZMod p)
  | [], _ => []
  | a :: as, b => lAdd (lScale a b) (0 :: lMul as b)
def lPow {p : ℕ} (a : List (ZMod p)) : ℕ → List (ZMod p)
  | 0 => [1]
  | k + 1 => lMul a (lPow a k)
def lDerivPoly {p : ℕ} (k : ℕ) : List (ZMod p) → List (ZMod p)
  | [] => []
  | c :: rest => lNorm (((k : ZMod p) * c) :: lDerivPoly (k + 1) rest)
def lDeriv {p : ℕ} (a : List (ZMod p)) : List (ZMod p) :=
  match a with
  | [] => []
  | _ :: rest => lDerivPoly 1 rest
def lDelta {p : ℕ} (dX a : List (ZMod p)) : List (ZMod p) := lMul (lDeriv a) dX
lemma evalL_norm {p : ℕ} (x : PowerSeries (ZMod p)) (a : List (ZMod p)) :
    evalL x (lNorm a) = evalL x a := by
  induction a with
  | nil => rfl
  | cons c rest ih =>
    unfold lNorm
    by_cases h : (lNorm rest).isEmpty && (c == 0)
    · simp only [h, ↓reduceIte, evalL]
      have hr : lNorm rest = [] := List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 h).1
      have hc : c = 0 := beq_iff_eq.1 (Bool.and_eq_true_iff.1 h).2
      rw [← ih, hr, hc]; simp [evalL]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, evalL, ih]
lemma evalL_add {p : ℕ} (x : PowerSeries (ZMod p)) (a b : List (ZMod p)) :
    evalL x (lAdd a b) = evalL x a + evalL x b := by
  unfold lAdd; rw [evalL_norm]
  induction a generalizing b with
  | nil => simp [lAddRaw, evalL]
  | cons c as ih =>
    cases b with
    | nil => simp [lAddRaw, evalL]
    | cons d bs =>
      simp only [lAddRaw, evalL, ih, map_add]; ring
lemma evalL_scale {p : ℕ} (x : PowerSeries (ZMod p)) (c : ZMod p) (a : List (ZMod p)) :
    evalL x (lScale c a) = PowerSeries.C c * evalL x a := by
  unfold lScale
  by_cases hc : c = 0
  · subst hc; simp [evalL]
  · have hbeq : (c == 0) = false := beq_false_of_ne hc
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, evalL_norm]
    induction a with
    | nil => simp [evalL]
    | cons d rest ih => simp only [List.map_cons, evalL, ih, map_mul]; ring
lemma evalL_mul {p : ℕ} (x : PowerSeries (ZMod p)) (a b : List (ZMod p)) :
    evalL x (lMul a b) = evalL x a * evalL x b := by
  induction a with
  | nil => simp [lMul, evalL]
  | cons c as ih =>
    simp only [lMul, evalL_add, evalL_scale, evalL, ih, map_zero, zero_add]; ring
lemma evalL_pow {p : ℕ} (x : PowerSeries (ZMod p)) (a : List (ZMod p)) (k : ℕ) :
    evalL x (lPow a k) = evalL x a ^ k := by
  induction k with
  | zero => simp [lPow, evalL]
  | succ k ih => simp [lPow, evalL_mul, ih, pow_succ']
private lemma evalL_derivPoly {p : ℕ} (x : PowerSeries (ZMod p)) (a : List (ZMod p)) :
    ∀ k : ℕ, 1 ≤ k → deltaPS (x ^ k * evalL x a) =
      x ^ (k - 1) * evalL x (lDerivPoly k a) * deltaPS x := by
  induction a with
  | nil => intro k _; simp [lDerivPoly, evalL, deltaPS_zero]
  | cons c rest ih =>
    intro k hk
    have hstep := ih (k + 1) (by omega)
    have h1 : deltaPS (x ^ k * PowerSeries.C c) = PowerSeries.C ((k : ZMod p) * c) * x ^ (k - 1) * deltaPS x := by
      rw [deltaPS_mul, deltaPS_C, mul_zero, add_zero, deltaPS_pow, map_mul]; ring
    have h2 : x ^ k * (x * evalL x rest) = x ^ (k + 1) * evalL x rest := by rw [pow_succ]; ring
    simp only [lDerivPoly, evalL_norm, evalL, mul_add, deltaPS_add]
    rw [h1, h2, hstep]
    cases k with
    | zero => omega
    | succ m => simp only [Nat.add_sub_cancel, pow_succ]; ring
lemma evalL_delta {p : ℕ} {x : PowerSeries (ZMod p)} {dX : List (ZMod p)} (hdX : deltaPS x = evalL x dX)
    (a : List (ZMod p)) : deltaPS (evalL x a) = evalL x (lDelta dX a) := by
  unfold lDelta; rw [evalL_mul, ← hdX]
  cases a with
  | nil => simp [lDeriv, evalL, deltaPS_zero]
  | cons c rest =>
    simp only [lDeriv, evalL, deltaPS_add, deltaPS_C, zero_add]
    have h := evalL_derivPoly x rest 1 le_rfl
    simpa using h

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private def p3zMod7 (p : P3Z) : List (ZMod 7) :=
  p.foldl (fun acc x =>
    let deg := 2 * x.1 + x.2.1
    lAdd acc (lMul (lPow [0, 1] deg) [(x.2.2.2 : ZMod 7)])) []
private lemma evalP3_mod7 (e4 : PowerSeries (ZMod 7)) (p : P3Z) :
    evalP3 (e4 ^ 2) e4 1 p = evalL e4 (p3zMod7 p) := by
  unfold p3zMod7
  suffices ∀ acc, evalL e4 (p.foldl (fun acc x =>
      lAdd acc (lMul (lPow [0, 1] (2 * x.1 + x.2.1)) [(x.2.2.2 : ZMod 7)])) acc) =
      evalL e4 acc + evalP3 (e4 ^ 2) e4 1 p by
    simpa [evalL] using (this []).symm
  induction p with
  | nil => intro acc; simp [evalP3]
  | cons x rest ih =>
    intro acc; rcases x with ⟨a, b, d, c⟩
    simp only [List.foldl_cons, ih, evalL_add, evalL_mul, evalL_pow, evalL, evalP3,
      one_pow, mul_one, map_zero, zero_add, map_one, pow_add, pow_mul, map_intCast]
    ring
private def dE4_7 : List (ZMod 7) := [2, 0, 0, 5]
private def W7 : List (ZMod 7) := lPow [1, 0, 0, 6] 2
private def M2_7 : List (ZMod 7) := lScale (3 : ZMod 7) (p3zMod7 mP3Z_1)
private def M4_7 : List (ZMod 7) := lScale (4 : ZMod 7) (p3zMod7 mP3Z_2)
private def T713 : List (ZMod 7) := lMul W7 (lAdd (lScale 6 M2_7) (lScale 2 M4_7))
private def T723 : List (ZMod 7) := lMul W7 (lAdd M2_7 (lScale 6 M4_7))
private lemma mod7_T713_ann : lAdd (lDelta dE4_7 (lDelta dE4_7 (lDelta dE4_7 T713))) T713 = [] := by decide
private def lOp7 (c : ZMod 7) (L : List (ZMod 7)) : List (ZMod 7) := lAdd (lDelta dE4_7 L) (lScale (-c) L)
private lemma mod7_T723_ann : lOp7 1 (lOp7 4 (lOp7 5 T723)) = [] := by decide


private def Prem : Prop :=
  deltaPS partGF = sigmaPS 1 * partGF ∧
  (12 : ℚ) • deltaPS E2 = E2 ^ 2 - E4 ∧ (3 : ℚ) • deltaPS E4 = E2 * E4 - E6 ∧ (2 : ℚ) • deltaPS E6 = E2 * E6 - E4 ^ 2 ∧
  1 + (480 : ℚ) • sigmaPS 7 = E4 ^ 2 ∧
  partGF ^ 24 * (E4 ^ 3 - E6 ^ 2) = (1728 : ℚ) • PowerSeries.X ∧
  (∀ a, 1 ≤ a → crankMoment a = (2 : ℚ) • ∑ j ∈ Finset.Icc 1 a, ((2 * a - 1).choose (2 * j - 1) : ℚ) • (sigmaPS (2 * j - 1) * crankMoment (a - j)))



private lemma deltaPS_partGF [h : Fact Prem] : deltaPS partGF = sigmaPS 1 * partGF := h.out.1
private lemma ramanujan_E2 [h : Fact Prem] : (12 : ℚ) • deltaPS E2 = E2 ^ 2 - E4 := h.out.2.1
private lemma ramanujan_E4 [h : Fact Prem] : (3 : ℚ) • deltaPS E4 = E2 * E4 - E6 := h.out.2.2.1
private lemma ramanujan_E6 [h : Fact Prem] : (2 : ℚ) • deltaPS E6 = E2 * E6 - E4 ^ 2 := h.out.2.2.2.1

private lemma E8_eq [h : Fact Prem] : E8 = E4 ^ 2 := h.out.2.2.2.2.1

private lemma DeltaPS_eq [h : Fact Prem] : (1728 : ℚ) • DeltaPS = E4 ^ 3 - E6 ^ 2 := by
  have hdel : partGF ^ 24 * (E4 ^ 3 - E6 ^ 2) = (1728 : ℚ) • PowerSeries.X := h.out.2.2.2.2.2.1
  have hm := congrArg (eulerProd (K := ℚ) ^ 24 * ·) hdel
  rw [← mul_assoc, ← mul_pow, eulerProd_mul_partGF, one_pow, one_mul, mul_smul_comm] at hm
  rw [DeltaPS, mul_comm, hm]

private lemma deltaPS_DeltaPS [h : Fact Prem] : deltaPS DeltaPS = E2 * DeltaPS := by
  have hdeu : deltaPS (eulerProd (K := ℚ)) = -sigmaPS 1 * eulerProd (K := ℚ) := by
    have hd := congrArg deltaPS eulerProd_mul_partGF
    rw [deltaPS_mul, deltaPS_one, deltaPS_partGF] at hd
    have hm := congrArg (· * eulerProd (K := ℚ)) hd
    rw [zero_mul, add_mul] at hm
    have h1 : deltaPS (eulerProd (K := ℚ)) * partGF * eulerProd (K := ℚ) = deltaPS (eulerProd (K := ℚ)) := by
      calc deltaPS (eulerProd (K := ℚ)) * partGF * eulerProd (K := ℚ)
          = deltaPS (eulerProd (K := ℚ)) * (eulerProd (K := ℚ) * partGF) := by ring
        _ = deltaPS (eulerProd (K := ℚ)) := by rw [eulerProd_mul_partGF, mul_one]
    have h2 : eulerProd (K := ℚ) * (sigmaPS 1 * partGF) * eulerProd (K := ℚ) = sigmaPS 1 * eulerProd (K := ℚ) := by
      calc eulerProd (K := ℚ) * (sigmaPS 1 * partGF) * eulerProd (K := ℚ)
          = sigmaPS 1 * eulerProd (K := ℚ) * (eulerProd (K := ℚ) * partGF) := by ring
        _ = sigmaPS 1 * eulerProd (K := ℚ) := by rw [eulerProd_mul_partGF, mul_one]
    rw [h1, h2] at hm
    have hsub : deltaPS (eulerProd (K := ℚ)) = -(sigmaPS 1 * eulerProd (K := ℚ)) := eq_neg_of_add_eq_zero_left hm
    simpa [neg_mul] using hsub
  rw [DeltaPS, deltaPS_mul, deltaPS_X, deltaPS_pow, hdeu]
  rw [show E2 = 1 - PowerSeries.C (24 : ℚ) * sigmaPS 1 by rw [E2, C_mul_eq_smul]]
  norm_num; ring

private lemma crankMoment_rec [h : Fact Prem] (a : ℕ) (ha : 1 ≤ a) :
    crankMoment a = (2 : ℚ) • ∑ j ∈ Finset.Icc 1 a,
      (((2 * a - 1).choose (2 * j - 1) : ℚ)) • (sigmaPS (2 * j - 1) * crankMoment (a - j)) :=
  h.out.2.2.2.2.2.2 a ha


section WithPrem
variable [Fact Prem]

lemma deltaPS_E2_24 : (24 : ℚ) • deltaPS E2 = (2 : ℚ) • (E2 ^ 2 - E4) := by
  have h := congrArg ((2 : ℚ) • ·) ramanujan_E2
  rw [smul_smul] at h; norm_num at h; exact h
lemma deltaPS_E4_24 : (24 : ℚ) • deltaPS E4 = (8 : ℚ) • (E2 * E4 - E6) := by
  have h := congrArg ((8 : ℚ) • ·) ramanujan_E4
  rw [smul_smul] at h; norm_num at h; exact h
lemma deltaPS_E6_24 : (24 : ℚ) • deltaPS E6 = (12 : ℚ) • (E2 * E6 - E4 ^ 2) := by
  have h := congrArg ((12 : ℚ) • ·) ramanujan_E6
  rw [smul_smul] at h; norm_num at h; exact h
lemma deltaPS_partGF_24 : (24 : ℚ) • deltaPS partGF = (1 - E2) * partGF := by
  rw [deltaPS_partGF, ← smul_mul_assoc]
  congr 1; unfold E2; rw [sub_sub_cancel]
lemma evalP3_deltaP24 (p : P3Z) :
    (24 : ℚ) • deltaPS (evalP3 E2 E4 E6 p * partGF) = evalP3 E2 E4 E6 (p3zDeltaP24 p) * partGF := by
  unfold p3zDeltaP24
  have hmon : ∀ (a b d : ℕ) (c : ℤ),
      (24 : ℚ) • deltaPS (((c : PowerSeries ℚ) * (E2 ^ a * E4 ^ b * E6 ^ d)) * partGF) =
      ((((c * (2 * (a : ℤ) + 8 * (b : ℤ) + 12 * (d : ℤ) - 1) : ℤ) : PowerSeries ℚ) * (E2 ^ (a + 1) * E4 ^ b * E6 ^ d) +
        (c : PowerSeries ℚ) * (E2 ^ a * E4 ^ b * E6 ^ d)) +
       (if a > 0 then ((-2 * (a : ℤ) * c : ℤ) : PowerSeries ℚ) * (E2 ^ (a - 1) * E4 ^ (b + 1) * E6 ^ d) else 0) +
       (if b > 0 then ((-8 * (b : ℤ) * c : ℤ) : PowerSeries ℚ) * (E2 ^ a * E4 ^ (b - 1) * E6 ^ (d + 1)) else 0) +
       (if d > 0 then ((-12 * (d : ℤ) * c : ℤ) : PowerSeries ℚ) * (E2 ^ a * E4 ^ (b + 2) * E6 ^ (d - 1)) else 0)) * partGF := by
    intro a b d c
    have hc_d : deltaPS (c : PowerSeries ℚ) = 0 := by
      rw [show (c : PowerSeries ℚ) = PowerSeries.C (c : ℚ) by rw [map_intCast], deltaPS_C]
    have hE2p : (24 : ℚ) • deltaPS (E2 ^ a) =
        ((2 * (a : ℤ) : ℤ) : PowerSeries ℚ) * E2 ^ (a + 1) +
        if a > 0 then ((-2 * (a : ℤ) : ℤ) : PowerSeries ℚ) * (E2 ^ (a - 1) * E4) else 0 := by
      cases a with
      | zero => simp [deltaPS_one]
      | succ k =>
        simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, deltaPS_pow, ← C_mul_eq_smul,
          Nat.cast_succ, Int.cast_mul, Int.cast_ofNat, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one]
        have h24 := deltaPS_E2_24
        rw [← C_mul_eq_smul, ← C_mul_eq_smul] at h24
        calc PowerSeries.C (24 : ℚ) * (PowerSeries.C ((k : ℚ) + 1) * (E2 ^ k * deltaPS E2))
            = PowerSeries.C ((k : ℚ) + 1) * E2 ^ k * (PowerSeries.C (24 : ℚ) * deltaPS E2) := by ring
          _ = PowerSeries.C ((k : ℚ) + 1) * E2 ^ k * (PowerSeries.C (2 : ℚ) * (E2 ^ 2 - E4)) := by rw [h24]
          _ = _ := by
              rw [show PowerSeries.C ((k : ℚ) + 1) = (k : PowerSeries ℚ) + 1 by simp [map_add, map_natCast, map_one],
                C_ofNat 2]; ring
    have hE4p : (24 : ℚ) • deltaPS (E4 ^ b) =
        ((8 * (b : ℤ) : ℤ) : PowerSeries ℚ) * (E2 * E4 ^ b) +
        if b > 0 then ((-8 * (b : ℤ) : ℤ) : PowerSeries ℚ) * (E4 ^ (b - 1) * E6) else 0 := by
      cases b with
      | zero => simp [deltaPS_one]
      | succ k =>
        simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, deltaPS_pow, ← C_mul_eq_smul,
          Nat.cast_succ, Int.cast_mul, Int.cast_ofNat, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one]
        have h24 := deltaPS_E4_24
        rw [← C_mul_eq_smul, ← C_mul_eq_smul] at h24
        calc PowerSeries.C (24 : ℚ) * (PowerSeries.C ((k : ℚ) + 1) * (E4 ^ k * deltaPS E4))
            = PowerSeries.C ((k : ℚ) + 1) * E4 ^ k * (PowerSeries.C (24 : ℚ) * deltaPS E4) := by ring
          _ = PowerSeries.C ((k : ℚ) + 1) * E4 ^ k * (PowerSeries.C (8 : ℚ) * (E2 * E4 - E6)) := by rw [h24]
          _ = _ := by
              rw [show PowerSeries.C ((k : ℚ) + 1) = (k : PowerSeries ℚ) + 1 by simp [map_add, map_natCast, map_one],
                C_ofNat 8]; ring
    have hE6p : (24 : ℚ) • deltaPS (E6 ^ d) =
        ((12 * (d : ℤ) : ℤ) : PowerSeries ℚ) * (E2 * E6 ^ d) +
        if d > 0 then ((-12 * (d : ℤ) : ℤ) : PowerSeries ℚ) * (E4 ^ 2 * E6 ^ (d - 1)) else 0 := by
      cases d with
      | zero => simp [deltaPS_one]
      | succ k =>
        simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, deltaPS_pow, ← C_mul_eq_smul,
          Nat.cast_succ, Int.cast_mul, Int.cast_ofNat, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one]
        have h24 := deltaPS_E6_24
        rw [← C_mul_eq_smul, ← C_mul_eq_smul] at h24
        calc PowerSeries.C (24 : ℚ) * (PowerSeries.C ((k : ℚ) + 1) * (E6 ^ k * deltaPS E6))
            = PowerSeries.C ((k : ℚ) + 1) * E6 ^ k * (PowerSeries.C (24 : ℚ) * deltaPS E6) := by ring
          _ = PowerSeries.C ((k : ℚ) + 1) * E6 ^ k * (PowerSeries.C (12 : ℚ) * (E2 * E6 - E4 ^ 2)) := by rw [h24]
          _ = _ := by
              rw [show PowerSeries.C ((k : ℚ) + 1) = (k : PowerSeries ℚ) + 1 by simp [map_add, map_natCast, map_one],
                C_ofNat 12]; ring
    have hfull : (24 : ℚ) • deltaPS (((c : PowerSeries ℚ) * (E2 ^ a * E4 ^ b * E6 ^ d)) * partGF) =
        (c : PowerSeries ℚ) * (((24 : ℚ) • deltaPS (E2 ^ a)) * E4 ^ b * E6 ^ d * partGF +
          E2 ^ a * ((24 : ℚ) • deltaPS (E4 ^ b)) * E6 ^ d * partGF +
          E2 ^ a * E4 ^ b * ((24 : ℚ) • deltaPS (E6 ^ d)) * partGF +
          E2 ^ a * E4 ^ b * E6 ^ d * ((24 : ℚ) • deltaPS partGF)) := by
      simp only [deltaPS_mul, hc_d, zero_mul, zero_add, ← C_mul_eq_smul]; ring
    rw [hfull, hE2p, hE4p, hE6p, deltaPS_partGF_24]
    split_ifs <;> simp only [Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_ofNat,
      Int.cast_natCast, pow_succ] <;> ring
  suffices ∀ acc, evalP3 E2 E4 E6 (p.foldl (fun acc x =>
      let a := x.1; let b := x.2.1; let d := x.2.2.1; let c := x.2.2.2
      let acc1 := p3zIns (a + 1) b d (c * (2 * (a : ℤ) + 8 * (b : ℤ) + 12 * (d : ℤ) - 1)) acc
      let acc2 := p3zIns a b d c acc1
      let acc3 := if a > 0 then p3zIns (a - 1) (b + 1) d (-2 * (a : ℤ) * c) acc2 else acc2
      let acc4 := if b > 0 then p3zIns a (b - 1) (d + 1) (-8 * (b : ℤ) * c) acc3 else acc3
      if d > 0 then p3zIns a (b + 2) (d - 1) (-12 * (d : ℤ) * c) acc4 else acc4) acc) * partGF =
      (24 : ℚ) • deltaPS (evalP3 E2 E4 E6 p * partGF) + evalP3 E2 E4 E6 acc * partGF by
    simpa [evalP3] using (this []).symm
  induction p with
  | nil => intro acc; simp [evalP3, deltaPS_zero]
  | cons x rest ih =>
    intro acc; rcases x with ⟨a, b, d, c⟩
    simp only [List.foldl_cons, ih, evalP3, add_mul, deltaPS_add, smul_add]
    have hstep : evalP3 E2 E4 E6
        (let acc1 := p3zIns (a + 1) b d (c * (2 * (a : ℤ) + 8 * (b : ℤ) + 12 * (d : ℤ) - 1)) acc
         let acc2 := p3zIns a b d c acc1
         let acc3 := if a > 0 then p3zIns (a - 1) (b + 1) d (-2 * (a : ℤ) * c) acc2 else acc2
         let acc4 := if b > 0 then p3zIns a (b - 1) (d + 1) (-8 * (b : ℤ) * c) acc3 else acc3
         if d > 0 then p3zIns a (b + 2) (d - 1) (-12 * (d : ℤ) * c) acc4 else acc4) * partGF =
        (24 : ℚ) • deltaPS (((c : PowerSeries ℚ) * (E2 ^ a * E4 ^ b * E6 ^ d)) * partGF) + evalP3 E2 E4 E6 acc * partGF := by
      dsimp only; rw [hmon]
      split_ifs <;> simp only [evalP3_ins] <;> ring
    rw [hstep]; ring

omit [Fact Prem] in
lemma crankMoment_0_p3 : (1 : ℚ) • crankMoment 0 = evalP3 E2 E4 E6 mP3Z_0 * partGF := by
  simp [crankMoment_zero, mP3Z_0, evalP3]
private def mChk_1_L : P3Z := p3zScale (1) mP3Z_1
private def mChk_1_R : P3Z := p3zScale (1) (p3zMul (sigP3Z 1) mP3Z_0)
omit [Fact Prem] in
private lemma mChk_1_eq : mChk_1_L = mChk_1_R := by decide
lemma crankMoment_1_p3 : (12 : ℚ) • crankMoment 1 = evalP3 E2 E4 E6 mP3Z_1 * partGF := by
  apply smul_cancel_q (c := (1 : ℚ)) (by norm_num)
  rw [smul_smul, show (1 : ℚ) * (12 : ℚ) = (12 : ℚ) by norm_num]
  have hrec := congrArg ((12 : ℚ) • ·) (crankMoment_rec 1 (by omega))
  rw [hrec, smul_smul, Finset.smul_sum]
  rw [Finset.Icc_self, Finset.sum_singleton]
  have hterms : ∀ (c s1 s2 : ℚ) (f g : PowerSeries ℚ),
      (c * (s1 * s2)) • (f * g) = c • ((s1 • f) * (s2 • g)) := fun c s1 s2 f g => by
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]; congr 1; ring
  have ht1 : ((12 : ℚ) * 2) • ((((2 * 1 - 1).choose (2 * 1 - 1) : ℕ) : ℚ) • (sigmaPS (2 * 1 - 1) * crankMoment (1 - 1))) =
      evalP3 E2 E4 E6 (p3zScale (1) (p3zMul (sigP3Z 1) mP3Z_0)) * partGF := by
    have hsc : ((12 : ℚ) * 2) * ((((2 * 1 - 1 : ℕ).choose (2 * 1 - 1 : ℕ) : ℕ) : ℚ)) = (1 : ℚ) * ((24 : ℚ) * (1 : ℚ)) := by norm_num [Nat.choose]
    rw [smul_smul, hsc]; simp only [Nat.reduceMul, Nat.reduceSub]; rw [
      hterms, sigmaPS_1_eq, crankMoment_0_p3, evalP3_scale, evalP3_mul, ← mul_assoc, smul_eq_intCast_mul _ (1) (by norm_num)]; ring
  rw [ht1]
  have hev := congrArg (fun p => evalP3 E2 E4 E6 p * partGF) mChk_1_eq
  dsimp only [mChk_1_L, mChk_1_R] at hev
  simp only [evalP3_scale, evalP3_mul] at hev ⊢
  conv_rhs => rw [smul_eq_intCast_mul _ (1) (by norm_num), ← mul_assoc, hev]
private def mChk_2_L : P3Z := p3zScale (1) mP3Z_2
private def mChk_2_R : P3Z := p3zAdd (p3zScale (5) (p3zMul (sigP3Z 1) mP3Z_1)) (p3zScale (2) (p3zMul (sigP3Z 3) mP3Z_0))
omit [Fact Prem] in
private lemma mChk_2_eq : mChk_2_L = mChk_2_R := by decide
lemma crankMoment_2_p3 : (240 : ℚ) • crankMoment 2 = evalP3 E2 E4 E6 mP3Z_2 * partGF := by
  apply smul_cancel_q (c := (1 : ℚ)) (by norm_num)
  rw [smul_smul, show (1 : ℚ) * (240 : ℚ) = (240 : ℚ) by norm_num]
  have hrec := congrArg ((240 : ℚ) • ·) (crankMoment_rec 2 (by omega))
  rw [hrec, smul_smul, Finset.smul_sum]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 2)]
  rw [Finset.Icc_self, Finset.sum_singleton]
  have hterms : ∀ (c s1 s2 : ℚ) (f g : PowerSeries ℚ),
      (c * (s1 * s2)) • (f * g) = c • ((s1 • f) * (s2 • g)) := fun c s1 s2 f g => by
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]; congr 1; ring
  have ht1 : ((240 : ℚ) * 2) • ((((2 * 2 - 1).choose (2 * 1 - 1) : ℕ) : ℚ) • (sigmaPS (2 * 1 - 1) * crankMoment (2 - 1))) =
      evalP3 E2 E4 E6 (p3zScale (5) (p3zMul (sigP3Z 1) mP3Z_1)) * partGF := by
    have hsc : ((240 : ℚ) * 2) * ((((2 * 2 - 1 : ℕ).choose (2 * 1 - 1 : ℕ) : ℕ) : ℚ)) = (5 : ℚ) * ((24 : ℚ) * (12 : ℚ)) := by norm_num [Nat.choose]
    rw [smul_smul, hsc]; simp only [Nat.reduceMul, Nat.reduceSub]; rw [
      hterms, sigmaPS_1_eq, crankMoment_1_p3, evalP3_scale, evalP3_mul, ← mul_assoc, smul_eq_intCast_mul _ (5) (by norm_num)]; ring
  have ht2 : ((240 : ℚ) * 2) • ((((2 * 2 - 1).choose (2 * 2 - 1) : ℕ) : ℚ) • (sigmaPS (2 * 2 - 1) * crankMoment (2 - 2))) =
      evalP3 E2 E4 E6 (p3zScale (2) (p3zMul (sigP3Z 3) mP3Z_0)) * partGF := by
    have hsc : ((240 : ℚ) * 2) * ((((2 * 2 - 1 : ℕ).choose (2 * 2 - 1 : ℕ) : ℕ) : ℚ)) = (2 : ℚ) * ((240 : ℚ) * (1 : ℚ)) := by norm_num [Nat.choose]
    rw [smul_smul, hsc]; simp only [Nat.reduceMul, Nat.reduceSub]; rw [
      hterms, sigmaPS_3_eq, crankMoment_0_p3, evalP3_scale, evalP3_mul, ← mul_assoc, smul_eq_intCast_mul _ (2) (by norm_num)]; ring
  rw [ht1, ht2]
  have hev := congrArg (fun p => evalP3 E2 E4 E6 p * partGF) mChk_2_eq
  dsimp only [mChk_2_L, mChk_2_R] at hev
  simp only [evalP3_add, evalP3_scale, evalP3_mul] at hev ⊢
  conv_rhs => rw [smul_eq_intCast_mul _ (1) (by norm_num), ← mul_assoc, hev]
  simp only [add_mul, mul_assoc]

lemma ramanujan_E2Z : (12 : ℤ) • deltaPS E2Z = E2Z ^ 2 - E4Z :=
  toQ_injective (by
    rw [zsmul_eq_mul, map_mul, map_intCast, map_deltaPS, toQ_E2Z, map_sub, map_pow, toQ_E2Z, toQ_E4Z,
      ← ramanujan_E2, ← C_mul_eq_smul, C_ofNat 12, Int.cast_ofNat])
lemma ramanujan_E4Z : (3 : ℤ) • deltaPS E4Z = E2Z * E4Z - E6Z :=
  toQ_injective (by
    rw [zsmul_eq_mul, map_mul, map_intCast, map_deltaPS, toQ_E4Z, map_sub, map_mul, toQ_E2Z, toQ_E4Z, toQ_E6Z,
      ← ramanujan_E4, ← C_mul_eq_smul, C_ofNat 3, Int.cast_ofNat])
lemma ramanujan_E6Z : (2 : ℤ) • deltaPS E6Z = E2Z * E6Z - E4Z ^ 2 :=
  toQ_injective (by
    rw [zsmul_eq_mul, map_mul, map_intCast, map_deltaPS, toQ_E6Z, map_sub, map_mul, map_pow, toQ_E2Z, toQ_E6Z, toQ_E4Z,
      ← ramanujan_E6, ← C_mul_eq_smul, C_ofNat 2, Int.cast_ofNat])
lemma E8Z_eq : E8Z = E4Z ^ 2 :=
  toQ_injective (by rw [toQ_E8Z, map_pow, toQ_E4Z]; exact E8_eq)

lemma DeltaPSZ_eq : (1728 : ℤ) • DeltaPSZ = E4Z ^ 3 - E6Z ^ 2 :=
  toQ_injective (by
    rw [zsmul_eq_mul, map_mul, map_intCast, toQ_DeltaPSZ, map_sub, map_pow, map_pow, toQ_E4Z, toQ_E6Z,
      ← DeltaPS_eq, ← C_mul_eq_smul, C_ofNat 1728, Int.cast_ofNat])
lemma deltaPS_DeltaPSZ : deltaPS DeltaPSZ = E2Z * DeltaPSZ :=
  toQ_injective (by rw [map_deltaPS, toQ_DeltaPSZ, map_mul, toQ_E2Z, toQ_DeltaPSZ]; exact deltaPS_DeltaPS)
lemma crankMomentZ_1_eq : (12 : ℤ) • crankMomentZ 1 = evalP3 E2Z E4Z E6Z mP3Z_1 * partGFZ :=
  toQ_injective (by
    rw [zsmul_eq_mul, map_mul, map_intCast, toQ_crankMomentZ 1 (by omega), map_mul, toQ_evalP3Z, toQ_partGFZ,
      ← crankMoment_1_p3, ← C_mul_eq_smul, C_ofNat 12, Int.cast_ofNat])
lemma crankMomentZ_2_eq : (240 : ℤ) • crankMomentZ 2 = evalP3 E2Z E4Z E6Z mP3Z_2 * partGFZ :=
  toQ_injective (by
    rw [zsmul_eq_mul, map_mul, map_intCast, toQ_crankMomentZ 2 (by omega), map_mul, toQ_evalP3Z, toQ_partGFZ,
      ← crankMoment_2_p3, ← C_mul_eq_smul, C_ofNat 240, Int.cast_ofNat])

private lemma mod7_setup :
    let e2 := redP 7 E2Z; let e4 := redP 7 E4Z; let e6 := redP 7 E6Z
    e6 = 1 ∧ e2 = e4 ^ 2 ∧ deltaPS e4 = evalL e4 dE4_7 ∧
    PowerSeries.X ^ 2 * redP 7 partGFZ * (redP 7 (eulerProd (K := ℤ)) ^ 7) ^ 7 = evalL e4 W7 ∧
    redP 7 (crankMomentZ 1) = evalL e4 M2_7 * redP 7 partGFZ ∧
    redP 7 (crankMomentZ 2) = evalL e4 M4_7 * redP 7 partGFZ := by
  set e2 := redP 7 E2Z; set e4 := redP 7 E4Z; set e6 := redP 7 E6Z
  have he6 : e6 = 1 := by
    have : redP 7 E6Z = 1 - ((504 : ℤ) : PowerSeries (ZMod 7)) * redP 7 (sigmaPSZ 5) := by
      simp [E6Z, zsmul_eq_mul, map_ofNat, Int.cast_ofNat]
    rw [show ((504 : ℤ) : PowerSeries (ZMod 7)) = 0 by simpa using zmod_intCast_eq (p := 7) 504 0 (by decide)] at this
    simpa [e6] using this
  have he2 : e2 = e4 ^ 2 := by
    have h8 := congrArg (redP 7) E8Z_eq
    rw [map_pow] at h8
    have h8' : redP 7 E8Z = 1 + ((480 : ℤ) : PowerSeries (ZMod 7)) * redP 7 (sigmaPSZ 7) := by
      simp [E8Z, zsmul_eq_mul, map_ofNat, Int.cast_ofNat]
    have h2' : redP 7 E2Z = 1 - ((24 : ℤ) : PowerSeries (ZMod 7)) * redP 7 (sigmaPSZ 1) := by
      simp [E2Z, zsmul_eq_mul, map_ofNat, Int.cast_ofNat]
    have hc : ((480 : ℤ) : PowerSeries (ZMod 7)) = -((24 : ℤ) : PowerSeries (ZMod 7)) := by
      rw [← C_intCast, ← C_intCast, ← map_neg]; congr 1
    rw [sigmaPSZ_fermat_mod (p := 7), hc] at h8'
    calc e2 = 1 - ((24 : ℤ) : PowerSeries (ZMod 7)) * redP 7 (sigmaPSZ 1) := h2'
      _ = redP 7 E8Z := by rw [h8']; ring
      _ = e4 ^ 2 := h8
  have hde4 : deltaPS e4 = evalL e4 dE4_7 := by
    have h := congrArg (redP 7) ramanujan_E4Z
    rw [zsmul_eq_mul, map_mul, map_intCast, map_deltaPS, map_sub, map_mul] at h
    change ((3 : ℤ) : PowerSeries (ZMod 7)) * deltaPS e4 = e2 * e4 - e6 at h
    rw [he2, he6] at h
    have hm := congrArg (PowerSeries.C (5 : ZMod 7) * ·) h
    simp only [dE4_7, evalL, ← mul_assoc] at hm ⊢
    rw [show PowerSeries.C (5 : ZMod 7) * ((3 : ℤ) : PowerSeries (ZMod 7)) = 1 by
      exact zmod_C_mul_intCast_one _ _ (by decide)] at hm
    rw [one_mul] at hm; rw [hm]
    simp only [map_zero, mul_zero, zero_add, add_zero, mul_sub, mul_one]
    rw [sub_eq_add_neg, show -(PowerSeries.C (5 : ZMod 7)) = PowerSeries.C (2 : ZMod 7) by rw [← map_neg]; rfl]; ring
  have hD : redP 7 DeltaPSZ = evalL e4 [1, 0, 0, 6] := by
    have h := congrArg (redP 7) DeltaPSZ_eq
    rw [zsmul_eq_mul, map_mul, map_intCast, map_sub, map_pow, map_pow] at h
    change ((1728 : ℤ) : PowerSeries (ZMod 7)) * redP 7 DeltaPSZ = e4 ^ 3 - e6 ^ 2 at h
    rw [he6, one_pow, show ((1728 : ℤ) : PowerSeries (ZMod 7)) = -1 by
      simpa using zmod_intCast_eq (p := 7) 1728 (-1) (by decide)] at h
    have h' : redP 7 DeltaPSZ = 1 - e4 ^ 3 := by linear_combination -h
    rw [h']; simp only [evalL, map_zero, map_one, mul_zero, zero_add, add_zero]
    rw [show PowerSeries.C (6 : ZMod 7) = -1 by rw [← map_one (PowerSeries.C (R := ZMod 7))]; exact (zmod_C_neg_eq (p := 7) 1 6 (by decide)).symm]; ring
  have hW : PowerSeries.X ^ 2 * redP 7 partGFZ * (redP 7 (eulerProd (K := ℤ)) ^ 7) ^ 7 = evalL e4 W7 := by
    have heu : redP 7 (eulerProd (K := ℤ)) * redP 7 partGFZ = 1 := by
      have := congrArg (redP 7) eulerProdZ_mul_partGFZ; simpa using this
    have hD2 : redP 7 DeltaPSZ ^ 2 = PowerSeries.X ^ 2 * redP 7 (eulerProd (K := ℤ)) ^ 48 := by
      simp [DeltaPSZ, PowerSeries.map_X]; ring
    rw [W7, evalL_pow, ← hD, hD2]
    calc PowerSeries.X ^ 2 * redP 7 partGFZ * (redP 7 (eulerProd (K := ℤ)) ^ 7) ^ 7
        = PowerSeries.X ^ 2 * redP 7 (eulerProd (K := ℤ)) ^ 48 * (redP 7 (eulerProd (K := ℤ)) * redP 7 partGFZ) := by ring
      _ = PowerSeries.X ^ 2 * redP 7 (eulerProd (K := ℤ)) ^ 48 := by rw [heu, mul_one]
  have hM2 : redP 7 (crankMomentZ 1) = evalL e4 M2_7 * redP 7 partGFZ := by
    have h := congrArg (redP 7) crankMomentZ_1_eq
    rw [zsmul_eq_mul, map_mul, map_intCast, map_mul, evalP3_map] at h
    change ((12 : ℤ) : PowerSeries (ZMod 7)) * redP 7 (crankMomentZ 1) = evalP3 e2 e4 e6 mP3Z_1 * redP 7 partGFZ at h
    rw [he2, he6, evalP3_mod7] at h
    have hm := congrArg (PowerSeries.C (3 : ZMod 7) * ·) h
    rw [← mul_assoc, show PowerSeries.C (3 : ZMod 7) * ((12 : ℤ) : PowerSeries (ZMod 7)) = 1 by
      exact zmod_C_mul_intCast_one _ _ (by decide), one_mul, ← mul_assoc, ← evalL_scale] at hm
    exact hm
  have hM4 : redP 7 (crankMomentZ 2) = evalL e4 M4_7 * redP 7 partGFZ := by
    have h := congrArg (redP 7) crankMomentZ_2_eq
    rw [zsmul_eq_mul, map_mul, map_intCast, map_mul, evalP3_map] at h
    change ((240 : ℤ) : PowerSeries (ZMod 7)) * redP 7 (crankMomentZ 2) = evalP3 e2 e4 e6 mP3Z_2 * redP 7 partGFZ at h
    rw [he2, he6, evalP3_mod7] at h
    have hm := congrArg (PowerSeries.C (4 : ZMod 7) * ·) h
    rw [← mul_assoc, show PowerSeries.C (4 : ZMod 7) * ((240 : ℤ) : PowerSeries (ZMod 7)) = 1 by
      exact zmod_C_mul_intCast_one _ _ (by decide), one_mul, ← mul_assoc, ← evalL_scale] at hm
    exact hm
  exact ⟨he6, he2, hde4, hW, hM2, hM4⟩
theorem concr713 (n : ℕ) : ∀ i ∈ ({0, 2, 5, 6} : Finset ℕ),
    Mω 1 7 (7 * n + i) - Mω 6 7 (7 * n + i) + 2 * Mω 3 7 (7 * n + i) - 2 * Mω 4 7 (7 * n + i) ≡ 0 [ZMOD 7] := by
  rcases mod7_setup with ⟨_, _, hde4, hW, hM2, hM4⟩
  set e4 := redP 7 E4Z
  set F := PowerSeries.C (6 : ZMod 7) * redP 7 (crankMomentZ 1) + PowerSeries.C (2 : ZMod 7) * redP 7 (crankMomentZ 2)
  have hFT : PowerSeries.X ^ 2 * F * (redP 7 (eulerProd (K := ℤ)) ^ 7) ^ 7 = evalL e4 T713 := by
    rw [T713, evalL_mul, evalL_add, evalL_scale, evalL_scale, ← hW]
    dsimp only [F]; rw [hM2, hM4]; ring
  have hann : deltaPS (deltaPS (deltaPS (evalL e4 T713))) + evalL e4 T713 = 0 := by
    rw [evalL_delta hde4, evalL_delta hde4, evalL_delta hde4, ← evalL_add, mod7_T713_ann]; rfl
  have hvan : ∀ k : ℕ, ((k : ZMod 7) ^ 3 + 1 ≠ 0) → PowerSeries.coeff k (PowerSeries.X ^ 2 * F * (redP 7 (eulerProd (K := ℤ)) ^ 7) ^ 7) = 0 := by
    intro k hk
    have hc := congrArg (PowerSeries.coeff k) hann
    rw [map_add, deltaPS_coeff, deltaPS_coeff, deltaPS_coeff, map_zero] at hc
    have hc' : ((k : ZMod 7) ^ 3 + 1) * PowerSeries.coeff k (evalL e4 T713) = 0 := by linear_combination hc
    rw [hFT]; exact (mul_eq_zero.1 hc').resolve_left hk
  have hg0 : PowerSeries.constantCoeff (redP 7 (eulerProd (K := ℤ)) ^ 7) = 1 := constantCoeff_redP_eulerProd_pow 7
  have hF0 : ∀ r ∈ ({0, 1, 2, 4} : Finset ℕ), ∀ m, PowerSeries.coeff (7 * m + r) (PowerSeries.X ^ 2 * F) = 0 := by
    intro r hr
    have hr7 : r < 7 := by fin_cases hr <;> omega
    have hne : ((r : ZMod 7) ^ 3 + 1 ≠ 0) := by fin_cases hr <;> decide
    refine coeff_prog_eq_zero_of_mul_pow_prime hg0 hr7 fun m => hvan (7 * m + r) ?_
    rwa [zmod_prog_cast]
  have hF_i : ∀ i ∈ ({0, 2, 5, 6} : Finset ℕ), PowerSeries.coeff (7 * n + i) F = 0 := by
    intro i hi
    have hc := coeff_mul_X_pow 2 (7 * n + i) F
    rw [← hc]
    fin_cases hi
    · simpa [show 7 * n + 0 + 2 = 7 * n + 2 by omega] using hF0 2 (by decide) n
    · simpa [show 7 * n + 2 + 2 = 7 * n + 4 by omega] using hF0 4 (by decide) n
    · simpa [show 7 * n + 5 + 2 = 7 * (n + 1) + 0 by omega] using hF0 0 (by decide) (n + 1)
    · simpa [show 7 * n + 6 + 2 = 7 * (n + 1) + 1 by omega] using hF0 1 (by decide) (n + 1)
  intro i hi
  apply intModEq_of_zmod
  have h0 := hF_i i hi
  dsimp only [F] at h0
  rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    Mω_odd_moment_mod (p := 7) 1 (7 * n + i) (by omega) ⟨3, rfl⟩,
    Mω_odd_moment_mod (p := 7) 2 (7 * n + i) (by omega) ⟨3, rfl⟩] at h0
  rw [show (7 - 1) / 2 = 3 by decide, show Finset.Icc 1 3 = {1, 2, 3} by decide] at h0
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Nat.reduceSub, Nat.reduceMul, Nat.cast_one, Nat.cast_ofNat] at h0
  have hrel : (6 : ZMod 7) * ((-2 : ZMod 7) *
      ((1 : ZMod 7) ^ 1 * ↑(Mω 1 7 (7 * n + i) - Mω 6 7 (7 * n + i)) +
       ((2 : ZMod 7) ^ 1 * ↑(Mω 2 7 (7 * n + i) - Mω 5 7 (7 * n + i)) +
        (3 : ZMod 7) ^ 1 * ↑(Mω 3 7 (7 * n + i) - Mω 4 7 (7 * n + i))))) +
      (2 : ZMod 7) * ((-2 : ZMod 7) *
      ((1 : ZMod 7) ^ 3 * ↑(Mω 1 7 (7 * n + i) - Mω 6 7 (7 * n + i)) +
       ((2 : ZMod 7) ^ 3 * ↑(Mω 2 7 (7 * n + i) - Mω 5 7 (7 * n + i)) +
        (3 : ZMod 7) ^ 3 * ↑(Mω 3 7 (7 * n + i) - Mω 4 7 (7 * n + i))))) =
      (5 : ZMod 7) * ((Mω 1 7 (7 * n + i) - Mω 6 7 (7 * n + i) + 2 * Mω 3 7 (7 * n + i) - 2 * Mω 4 7 (7 * n + i) : ℤ) : ZMod 7) := by
    have hc1 : (6 : ZMod 7) * (-2) * 1 ^ 1 + 2 * (-2) * 1 ^ 3 = 5 := by decide
    have hc2 : (6 : ZMod 7) * (-2) * 2 ^ 1 + 2 * (-2) * 2 ^ 3 = 0 := by decide
    have hc3 : (6 : ZMod 7) * (-2) * 3 ^ 1 + 2 * (-2) * 3 ^ 3 = 5 * 2 := by decide
    simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    linear_combination ((Mω 1 7 (7 * n + i) : ZMod 7) - Mω 6 7 (7 * n + i)) * hc1 +
      ((Mω 2 7 (7 * n + i) : ZMod 7) - Mω 5 7 (7 * n + i)) * hc2 +
      ((Mω 3 7 (7 * n + i) : ZMod 7) - Mω 4 7 (7 * n + i)) * hc3
  rw [hrel] at h0
  exact (mul_eq_zero.1 h0).resolve_left (by decide)
theorem concr723 (n : ℕ) : ∀ i ∈ ({0, 1, 4, 5} : Finset ℕ),
    Mω 2 7 (7 * n + i) - Mω 5 7 (7 * n + i) - 3 * Mω 3 7 (7 * n + i) + 3 * Mω 4 7 (7 * n + i) ≡ 0 [ZMOD 7] := by
  rcases mod7_setup with ⟨_, _, hde4, hW, hM2, hM4⟩
  set e4 := redP 7 E4Z
  set F := redP 7 (crankMomentZ 1) + PowerSeries.C (6 : ZMod 7) * redP 7 (crankMomentZ 2)
  have hFT : PowerSeries.X ^ 2 * F * (redP 7 (eulerProd (K := ℤ)) ^ 7) ^ 7 = evalL e4 T723 := by
    rw [T723, evalL_mul, evalL_add, evalL_scale, ← hW]
    dsimp only [F]; rw [hM2, hM4]; ring
  have hann :
      let op := fun (c : ZMod 7) (g : PowerSeries (ZMod 7)) => deltaPS g + PowerSeries.C (-c) * g
      op 1 (op 4 (op 5 (evalL e4 T723))) = 0 := by
    dsimp only
    have hop : ∀ c L, deltaPS (evalL e4 L) + PowerSeries.C (-c) * evalL e4 L = evalL e4 (lOp7 c L) := fun c L => by
      rw [lOp7, evalL_add, evalL_delta hde4, evalL_scale]
    rw [hop, hop, hop, mod7_T723_ann]; rfl
  have hvan : ∀ k : ℕ, (((k : ZMod 7) - 1) * ((k : ZMod 7) - 4) * ((k : ZMod 7) - 5) ≠ 0) →
      PowerSeries.coeff k (PowerSeries.X ^ 2 * F * (redP 7 (eulerProd (K := ℤ)) ^ 7) ^ 7) = 0 := by
    intro k hk
    have hc := congrArg (PowerSeries.coeff k) hann
    dsimp only at hc
    simp only [map_add, deltaPS_coeff, PowerSeries.coeff_C_mul, map_zero] at hc
    have hc' : (((k : ZMod 7) - 1) * ((k : ZMod 7) - 4) * ((k : ZMod 7) - 5)) * PowerSeries.coeff k (evalL e4 T723) = 0 := by
      linear_combination hc
    rw [hFT]; exact (mul_eq_zero.1 hc').resolve_left hk
  have hg0 : PowerSeries.constantCoeff (redP 7 (eulerProd (K := ℤ)) ^ 7) = 1 := constantCoeff_redP_eulerProd_pow 7
  have hF0 : ∀ r ∈ ({0, 2, 3, 6} : Finset ℕ), ∀ m, PowerSeries.coeff (7 * m + r) (PowerSeries.X ^ 2 * F) = 0 := by
    intro r hr
    have hr7 : r < 7 := by fin_cases hr <;> omega
    have hne : (((r : ZMod 7) - 1) * ((r : ZMod 7) - 4) * ((r : ZMod 7) - 5) ≠ 0) := by fin_cases hr <;> decide
    refine coeff_prog_eq_zero_of_mul_pow_prime hg0 hr7 fun m => hvan (7 * m + r) ?_
    rwa [zmod_prog_cast]
  have hF_i : ∀ i ∈ ({0, 1, 4, 5} : Finset ℕ), PowerSeries.coeff (7 * n + i) F = 0 := by
    intro i hi
    have hc := coeff_mul_X_pow 2 (7 * n + i) F
    rw [← hc]
    fin_cases hi
    · simpa [show 7 * n + 0 + 2 = 7 * n + 2 by omega] using hF0 2 (by decide) n
    · simpa [show 7 * n + 1 + 2 = 7 * n + 3 by omega] using hF0 3 (by decide) n
    · simpa [show 7 * n + 4 + 2 = 7 * n + 6 by omega] using hF0 6 (by decide) n
    · simpa [show 7 * n + 5 + 2 = 7 * (n + 1) + 0 by omega] using hF0 0 (by decide) (n + 1)
  intro i hi
  apply intModEq_of_zmod
  have h0 := hF_i i hi
  dsimp only [F] at h0
  rw [map_add, PowerSeries.coeff_C_mul,
    Mω_odd_moment_mod (p := 7) 1 (7 * n + i) (by omega) ⟨3, rfl⟩,
    Mω_odd_moment_mod (p := 7) 2 (7 * n + i) (by omega) ⟨3, rfl⟩] at h0
  rw [show (7 - 1) / 2 = 3 by decide, show Finset.Icc 1 3 = {1, 2, 3} by decide] at h0
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Nat.reduceSub, Nat.reduceMul, Nat.cast_one, Nat.cast_ofNat] at h0
  have hrel : ((-2 : ZMod 7) *
      ((1 : ZMod 7) ^ 1 * ↑(Mω 1 7 (7 * n + i) - Mω 6 7 (7 * n + i)) +
       ((2 : ZMod 7) ^ 1 * ↑(Mω 2 7 (7 * n + i) - Mω 5 7 (7 * n + i)) +
        (3 : ZMod 7) ^ 1 * ↑(Mω 3 7 (7 * n + i) - Mω 4 7 (7 * n + i))))) +
      (6 : ZMod 7) * ((-2 : ZMod 7) *
      ((1 : ZMod 7) ^ 3 * ↑(Mω 1 7 (7 * n + i) - Mω 6 7 (7 * n + i)) +
       ((2 : ZMod 7) ^ 3 * ↑(Mω 2 7 (7 * n + i) - Mω 5 7 (7 * n + i)) +
        (3 : ZMod 7) ^ 3 * ↑(Mω 3 7 (7 * n + i) - Mω 4 7 (7 * n + i))))) =
      (5 : ZMod 7) * ((Mω 2 7 (7 * n + i) - Mω 5 7 (7 * n + i) - 3 * Mω 3 7 (7 * n + i) + 3 * Mω 4 7 (7 * n + i) : ℤ) : ZMod 7) := by
    have hc1 : (-2 : ZMod 7) * 1 ^ 1 + 6 * (-2) * 1 ^ 3 = 0 := by decide
    have hc2 : (-2 : ZMod 7) * 2 ^ 1 + 6 * (-2) * 2 ^ 3 = 5 := by decide
    have hc3 : (-2 : ZMod 7) * 3 ^ 1 + 6 * (-2) * 3 ^ 3 = 5 * (-3) := by decide
    simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    linear_combination ((Mω 1 7 (7 * n + i) : ZMod 7) - Mω 6 7 (7 * n + i)) * hc1 +
      ((Mω 2 7 (7 * n + i) : ZMod 7) - Mω 5 7 (7 * n + i)) * hc2 +
      ((Mω 3 7 (7 * n + i) : ZMod 7) - Mω 4 7 (7 * n + i)) * hc3
  rw [hrel] at h0
  exact (mul_eq_zero.1 h0).resolve_left (by decide)

end WithPrem
end LeafModP


theorem OMA.solution : OMA.R_arxiv_2005_01272_R2_H1_R1.H2 := by
  intro h
  have : Fact LeafModP.Prem := ⟨h⟩
  exact fun n => ⟨LeafModP.concr713 n, LeafModP.concr723 n⟩
