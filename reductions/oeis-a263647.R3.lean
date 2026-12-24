import OMAStatements.S_oeis_a263647
-- Credit: @MBimrose
-- New elementary six-rectangle/discrete-hexagon proof (strict bound divisor < 3^Nat.sqrt power
-- for power >= 50000) and an independent H1/H2 reduction. H1 asks for arbitrarily large primes
-- with no common prime divisor q <= p^2; H2 is the open window p^2 < q < 3^p.sqrt. This strictly
-- narrows the large-divisor window of reductions/oeis-a263647.R1.lean (whose bound was 6^p.sqrt)
-- and of the other reduction with 4^p.sqrt. No proof code from R1 is used here.

namespace OMA.R_oeis_a263647_R3

open OMA.S_oeis_a263647

private noncomputable def rect (x0 x1 y0 y1 : ℤ) : Finset (ℤ × ℤ) :=
  Finset.Icc x0 x1 ×ˢ Finset.Icc y0 y1

private noncomputable def hexR1 (a b : ℕ) : Finset (ℤ × ℤ) :=
  rect 1 (3 * (a : ℤ)) (-(3 * (b : ℤ))) (-1)

private noncomputable def hexR2 (a b : ℕ) : Finset (ℤ × ℤ) :=
  rect (-(3 * (a : ℤ))) (-1) 1 (3 * (b : ℤ))

private noncomputable def hexR3 (a b : ℕ) : Finset (ℤ × ℤ) :=
  rect 1 (a : ℤ) 1 (2 * (b : ℤ))

private noncomputable def hexR4 (a b : ℕ) : Finset (ℤ × ℤ) :=
  rect ((a : ℤ) + 1) (2 * (a : ℤ)) 1 (b : ℤ)

private noncomputable def hexR5 (a b : ℕ) : Finset (ℤ × ℤ) :=
  rect (-(a : ℤ)) (-1) (-(2 * (b : ℤ))) (-1)

private noncomputable def hexR6 (a b : ℕ) : Finset (ℤ × ℤ) :=
  rect (-(2 * (a : ℤ))) (-((a : ℤ) + 1)) (-(b : ℤ)) (-1)

private noncomputable def hexagonSet (a b : ℕ) : Finset (ℤ × ℤ) :=
  (((((hexR1 a b ∪ hexR2 a b) ∪ hexR3 a b) ∪ hexR4 a b) ∪ hexR5 a b) ∪ hexR6 a b)

private lemma card_rect (x0 x1 y0 y1 : ℤ) :
    (rect x0 x1 y0 y1).card = (x1 + 1 - x0).toNat * (y1 + 1 - y0).toNat := by
  simp [rect, Finset.card_product, Int.card_Icc]

private lemma card_R1 (a b : ℕ) : (hexR1 a b).card = 9 * a * b := by
  rw [hexR1, card_rect]
  have hx : 3 * (a : ℤ) + 1 - 1 = ((3 * a : ℕ) : ℤ) := by push_cast; ring
  have hy : -1 + 1 - (-(3 * (b : ℤ))) = ((3 * b : ℕ) : ℤ) := by push_cast; ring
  rw [hx, hy]
  simp only [Int.toNat_natCast]
  ring

private lemma card_R2 (a b : ℕ) : (hexR2 a b).card = 9 * a * b := by
  rw [hexR2, card_rect]
  have hx : -1 + 1 - (-(3 * (a : ℤ))) = ((3 * a : ℕ) : ℤ) := by push_cast; ring
  have hy : 3 * (b : ℤ) + 1 - 1 = ((3 * b : ℕ) : ℤ) := by push_cast; ring
  rw [hx, hy]
  simp only [Int.toNat_natCast]
  ring

private lemma card_R3 (a b : ℕ) : (hexR3 a b).card = 2 * a * b := by
  rw [hexR3, card_rect]
  have hx : (a : ℤ) + 1 - 1 = (a : ℤ) := by ring
  have hy : 2 * (b : ℤ) + 1 - 1 = ((2 * b : ℕ) : ℤ) := by push_cast; ring
  rw [hx, hy]
  simp only [Int.toNat_natCast]
  ring

private lemma card_R4 (a b : ℕ) : (hexR4 a b).card = a * b := by
  rw [hexR4, card_rect]
  have hx : 2 * (a : ℤ) + 1 - ((a : ℤ) + 1) = (a : ℤ) := by ring
  have hy : (b : ℤ) + 1 - 1 = (b : ℤ) := by ring
  rw [hx, hy]
  simp only [Int.toNat_natCast]

private lemma card_R5 (a b : ℕ) : (hexR5 a b).card = 2 * a * b := by
  rw [hexR5, card_rect]
  have hx : -1 + 1 - (-(a : ℤ)) = (a : ℤ) := by ring
  have hy : -1 + 1 - (-(2 * (b : ℤ))) = ((2 * b : ℕ) : ℤ) := by push_cast; ring
  rw [hx, hy]
  simp only [Int.toNat_natCast]
  ring

private lemma card_R6 (a b : ℕ) : (hexR6 a b).card = a * b := by
  rw [hexR6, card_rect]
  have hx : -((a : ℤ) + 1) + 1 - (-(2 * (a : ℤ))) = (a : ℤ) := by ring
  have hy : -1 + 1 - (-(b : ℤ)) = (b : ℤ) := by ring
  rw [hx, hy]
  simp only [Int.toNat_natCast]

private lemma hex_pairwise_disjoint (a b : ℕ) :
    (Disjoint (hexR1 a b) (hexR2 a b) ∧
     Disjoint (hexR1 a b) (hexR3 a b) ∧
     Disjoint (hexR1 a b) (hexR4 a b) ∧
     Disjoint (hexR1 a b) (hexR5 a b) ∧
     Disjoint (hexR1 a b) (hexR6 a b) ∧
     Disjoint (hexR2 a b) (hexR3 a b) ∧
     Disjoint (hexR2 a b) (hexR4 a b) ∧
     Disjoint (hexR2 a b) (hexR5 a b) ∧
     Disjoint (hexR2 a b) (hexR6 a b) ∧
     Disjoint (hexR3 a b) (hexR4 a b) ∧
     Disjoint (hexR3 a b) (hexR5 a b) ∧
     Disjoint (hexR3 a b) (hexR6 a b) ∧
     Disjoint (hexR4 a b) (hexR5 a b) ∧
     Disjoint (hexR4 a b) (hexR6 a b) ∧
     Disjoint (hexR5 a b) (hexR6 a b)) := by
  simp only [Finset.disjoint_left]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro z h1 h2 <;>
    simp [hexR1, hexR2, hexR3, hexR4, hexR5, hexR6, rect,
      Finset.mem_product, Finset.mem_Icc] at h1 h2 <;>
    omega

lemma card_hexagonSet (a b : ℕ) : (hexagonSet a b).card = 24 * a * b := by
  obtain ⟨h12, h13, h14, h15, h16, h23, h24, h25, h26, h34, h35, h36, h45, h46, h56⟩ :=
    hex_pairwise_disjoint a b
  have hX6 : Disjoint ((((hexR1 a b ∪ hexR2 a b) ∪ hexR3 a b) ∪ hexR4 a b) ∪ hexR5 a b) (hexR6 a b) := by
    simp [Finset.disjoint_union_left, h16, h26, h36, h46, h56]
  have hX5 : Disjoint (((hexR1 a b ∪ hexR2 a b) ∪ hexR3 a b) ∪ hexR4 a b) (hexR5 a b) := by
    simp [Finset.disjoint_union_left, h15, h25, h35, h45]
  have hX4 : Disjoint ((hexR1 a b ∪ hexR2 a b) ∪ hexR3 a b) (hexR4 a b) := by
    simp [Finset.disjoint_union_left, h14, h24, h34]
  have hX3 : Disjoint (hexR1 a b ∪ hexR2 a b) (hexR3 a b) := by
    simp [Finset.disjoint_union_left, h13, h23]
  simp only [hexagonSet]
  rw [Finset.card_union_of_disjoint hX6,
      Finset.card_union_of_disjoint hX5,
      Finset.card_union_of_disjoint hX4,
      Finset.card_union_of_disjoint hX3,
      Finset.card_union_of_disjoint h12]
  rw [card_R1, card_R2, card_R3, card_R4, card_R5, card_R6]
  ring

lemma mem_hexagonSet_bounds {a b : ℕ} {z : ℤ × ℤ} (hz : z ∈ hexagonSet a b) :
    -(3 * (a : ℤ)) ≤ z.1 ∧ z.1 ≤ 3 * (a : ℤ) ∧
    -(3 * (b : ℤ)) ≤ z.2 ∧ z.2 ≤ 3 * (b : ℤ) := by
  simp [hexagonSet, hexR1, hexR2, hexR3, hexR4, hexR5, hexR6, rect,
    Finset.mem_product, Finset.mem_Icc] at hz ⊢
  omega

lemma mem_hexagonSet_weight_bounds {a b : ℕ} {z : ℤ × ℤ} (hz : z ∈ hexagonSet a b) :
    -(3 * (a : ℤ) * (b : ℤ)) ≤ z.1 * (b : ℤ) + z.2 * (a : ℤ) ∧
      z.1 * (b : ℤ) + z.2 * (a : ℤ) ≤ 3 * (a : ℤ) * (b : ℤ) := by
  simp [hexagonSet, hexR1, hexR2, hexR3, hexR4, hexR5, hexR6, rect,
    Finset.mem_product, Finset.mem_Icc] at hz
  have ha : (0 : ℤ) ≤ a := by positivity
  have hb : (0 : ℤ) ≤ b := by positivity
  rcases hz with h | h | h | h | h | h
  all_goals
    rcases h with ⟨⟨hx0, hx1⟩, hy0, hy1⟩
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right hx0 hb,
      mul_le_mul_of_nonneg_right hx1 hb,
      mul_le_mul_of_nonneg_left hy0 ha,
      mul_le_mul_of_nonneg_left hy1 ha]

private lemma natAbs_le_of_bounds {x : ℤ} {N : ℕ} (h1 : -(N : ℤ) ≤ x) (h2 : x ≤ (N : ℤ)) :
    x.natAbs ≤ N := by
  rcases Int.natAbs_eq x with hx | hx <;> omega

private lemma natAbs_of_nonpos {z : ℤ} (hz : z ≤ 0) : (z.natAbs : ℤ) = -z := by
  rcases Int.natAbs_eq z with h | h <;> omega

lemma hex_diff_natAbs_le {a b : ℕ} {x y : ℤ × ℤ}
    (hx : x ∈ hexagonSet a b) (hy : y ∈ hexagonSet a b) :
    (x.1 - y.1).natAbs ≤ 6 * a ∧ (x.2 - y.2).natAbs ≤ 6 * b := by
  have hxb := mem_hexagonSet_bounds hx
  have hyb := mem_hexagonSet_bounds hy
  constructor
  · exact natAbs_le_of_bounds (by omega) (by omega)
  · exact natAbs_le_of_bounds (by omega) (by omega)

private lemma hex_weight_diff_le {a b : ℕ} {x y : ℤ × ℤ}
    (hx : x ∈ hexagonSet a b) (hy : y ∈ hexagonSet a b)
    (hdx : 0 ≤ x.1 - y.1) (hdy : 0 ≤ x.2 - y.2) :
    (x.1 - y.1).natAbs * b + (x.2 - y.2).natAbs * a ≤ 6 * a * b := by
  have hwx := mem_hexagonSet_weight_bounds hx
  have hwy := mem_hexagonSet_weight_bounds hy
  have hux : ((x.1 - y.1).natAbs : ℤ) = x.1 - y.1 := Int.natAbs_of_nonneg hdx
  have hvy : ((x.2 - y.2).natAbs : ℤ) = x.2 - y.2 := Int.natAbs_of_nonneg hdy
  have hwZ : ((x.1 - y.1).natAbs : ℤ) * (b : ℤ) + ((x.2 - y.2).natAbs : ℤ) * (a : ℤ) ≤
      6 * (a : ℤ) * (b : ℤ) := by
    rw [hux, hvy]
    nlinarith [hwx.2, hwy.1]
  have hwZ' : (((x.1 - y.1).natAbs * b + (x.2 - y.2).natAbs * a : ℕ) : ℤ) ≤
      ((6 * a * b : ℕ) : ℤ) := by
    exact_mod_cast hwZ
  exact_mod_cast hwZ'

private lemma smooth_le_of_weight {P Q M u v : ℕ} (hP : 0 < P) (hQ : 0 < Q) (hMpos : 0 < M)
    (h2 : 2 ^ (2 * P) ≤ M) (h3 : 3 ^ (2 * Q) ≤ M)
    (huv : u * Q + v * P ≤ 2 * P * Q) :
    2 ^ u * 3 ^ v ≤ M := by
  have hPQ_ne : 2 * P * Q ≠ 0 := by positivity
  have hpow : (2 ^ u * 3 ^ v) ^ (2 * P * Q) ≤ M ^ (2 * P * Q) := by
    calc
      (2 ^ u * 3 ^ v) ^ (2 * P * Q)
          = 2 ^ (u * (2 * P * Q)) * 3 ^ (v * (2 * P * Q)) := by
              rw [mul_pow, ← pow_mul, ← pow_mul]
      _ = (2 ^ (2 * P)) ^ (u * Q) * (3 ^ (2 * Q)) ^ (v * P) := by
              congr 1
              · rw [← pow_mul]; congr 1; ring
              · rw [← pow_mul]; congr 1; ring
      _ ≤ M ^ (u * Q) * M ^ (v * P) :=
              Nat.mul_le_mul (Nat.pow_le_pow_left h2 _) (Nat.pow_le_pow_left h3 _)
      _ = M ^ (u * Q + v * P) := (pow_add M (u * Q) (v * P)).symm
      _ ≤ M ^ (2 * P * Q) := Nat.pow_le_pow_right hMpos huv
  exact (Nat.pow_le_pow_iff_left hPQ_ne).mp hpow

private lemma same_nonneg_zero {q M a b u v : ℕ} [Fact q.Prime]
    (ha : 0 < a) (hb : 0 < b) (hMpos : 0 < M) (hMq : M ≤ q)
    (h2M : 2 ^ (6 * a) ≤ M) (h3M : 3 ^ (6 * b) ≤ M)
    (hw : u * b + v * a ≤ 6 * a * b)
    (hdiff : (2 : ZMod q) ^ (u : ℤ) * (3 : ZMod q) ^ (v : ℤ) = 1) :
    u = 0 ∧ v = 0 := by
  have hP : 0 < 3 * a := by positivity
  have hQ : 0 < 3 * b := by positivity
  have h2P : 2 ^ (2 * (3 * a)) ≤ M := by
    have h : 2 * (3 * a) = 6 * a := by ring
    rw [h]; exact h2M
  have h3Q : 3 ^ (2 * (3 * b)) ≤ M := by
    have h : 2 * (3 * b) = 6 * b := by ring
    rw [h]; exact h3M
  have huv : u * (3 * b) + v * (3 * a) ≤ 2 * (3 * a) * (3 * b) := by nlinarith
  have hNle : 2 ^ u * 3 ^ v ≤ M := smooth_le_of_weight hP hQ hMpos h2P h3Q huv
  have hNq : 2 ^ u * 3 ^ v ≤ q := hNle.trans hMq
  have hdiff' := hdiff
  rw [zpow_natCast, zpow_natCast] at hdiff'
  have hcast : ((2 ^ u * 3 ^ v : ℕ) : ZMod q) = 1 := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
    simpa using hdiff'
  have hNpos : 0 < 2 ^ u * 3 ^ v := by positivity
  have hzero : ((2 ^ u * 3 ^ v - 1 : ℕ) : ZMod q) = 0 := by
    rw [Nat.cast_sub (show 1 ≤ 2 ^ u * 3 ^ v by omega), hcast]
    norm_num
  have hdvd : q ∣ 2 ^ u * 3 ^ v - 1 := (ZMod.natCast_eq_zero_iff _ _).mp hzero
  have hN_one : 2 ^ u * 3 ^ v = 1 := by
    by_contra hne
    have hsubpos : 0 < 2 ^ u * 3 ^ v - 1 := by omega
    have hsubq : 2 ^ u * 3 ^ v - 1 < q := by omega
    exact (Nat.not_lt.mpr (Nat.le_of_dvd hsubpos hdvd)) hsubq
  constructor
  · by_contra hu
    have h2 : 2 ≤ 2 ^ u := Nat.succ_le_of_lt (Nat.one_lt_pow hu (by decide : 1 < 2))
    have h3 : 1 ≤ 3 ^ v := Nat.one_le_pow v 3 (by decide : 0 < 3)
    have := Nat.mul_le_mul h2 h3
    omega
  · by_contra hv
    have h3 : 2 ≤ 3 ^ v := by
      have := Nat.one_lt_pow hv (by decide : 1 < 3)
      omega
    have h2 : 1 ≤ 2 ^ u := Nat.one_le_pow u 2 (by decide : 0 < 2)
    have := Nat.mul_le_mul h2 h3
    omega

private lemma natAbs_sub_lt_of_pos_le {a b q : ℕ}
    (ha : 0 < a) (hb : 0 < b) (haq : a ≤ q) (hbq : b ≤ q) :
    ((a : ℤ) - (b : ℤ)).natAbs < q := by
  have hlow : -(q : ℤ) < (a : ℤ) - (b : ℤ) := by omega
  have hhigh : (a : ℤ) - (b : ℤ) < (q : ℤ) := by omega
  rcases Int.natAbs_eq ((a : ℤ) - (b : ℤ)) with hx | hx <;> omega

private lemma eq_of_zmod_eq {q M a b : ℕ} [Fact q.Prime]
    (ha0 : 0 < a) (hb0 : 0 < b) (haM : a ≤ M) (hbM : b ≤ M) (hMq : M ≤ q)
    (hEq : (a : ZMod q) = (b : ZMod q)) : a = b := by
  by_contra hne
  have haq : a ≤ q := haM.trans hMq
  have hbq : b ≤ q := hbM.trans hMq
  have habs_lt : ((a : ℤ) - (b : ℤ)).natAbs < q :=
    natAbs_sub_lt_of_pos_le ha0 hb0 haq hbq
  have hEqZ : ((a : ℤ) : ZMod q) = ((b : ℤ) : ZMod q) := by simpa using hEq
  have hmod : (a : ℤ) ≡ (b : ℤ) [ZMOD (q : ℤ)] :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mp hEqZ
  have hdvd' : (q : ℤ) ∣ (b : ℤ) - (a : ℤ) := Int.modEq_iff_dvd.mp hmod
  have hdvd : (q : ℤ) ∣ (a : ℤ) - (b : ℤ) := by
    have := dvd_neg.mpr hdvd'
    simpa using this
  have hdvdNat : q ∣ ((a : ℤ) - (b : ℤ)).natAbs := (Int.natCast_dvd).mp hdvd
  have hz : ((a : ℤ) - (b : ℤ)) ≠ 0 := by
    intro h0
    apply hne
    have : (a : ℤ) = (b : ℤ) := by omega
    exact_mod_cast this
  have hpos : 0 < ((a : ℤ) - (b : ℤ)).natAbs := Int.natAbs_pos.mpr hz
  exact (Nat.not_lt.mpr (Nat.le_of_dvd hpos hdvdNat)) habs_lt

private lemma pow_two_eq_pow_three {u v : ℕ} (h : 2 ^ u = 3 ^ v) : u = 0 ∧ v = 0 := by
  have hfac := congrArg (fun n : ℕ => n.factorization 2) h
  simp [Nat.factorization_pow, Nat.prime_two.factorization, Nat.prime_three.factorization] at hfac
  have hfac2 := congrArg (fun n : ℕ => n.factorization 3) h
  simp [Nat.factorization_pow, Nat.prime_two.factorization, Nat.prime_three.factorization] at hfac2
  exact ⟨hfac, hfac2.symm⟩

private lemma opposite_eq {q M a b u v : ℕ} [Fact q.Prime]
    (h2M : 2 ^ (6 * a) ≤ M) (h3M : 3 ^ (6 * b) ≤ M)
    (hMq : M ≤ q) (hu : u ≤ 6 * a) (hv : v ≤ 6 * b)
    (hEq : (2 : ZMod q) ^ u = (3 : ZMod q) ^ v) :
    u = 0 ∧ v = 0 := by
  have h2uM : 2 ^ u ≤ M := (Nat.pow_le_pow_right (by decide : 0 < 2) hu).trans h2M
  have h3vM : 3 ^ v ≤ M := (Nat.pow_le_pow_right (by decide : 0 < 3) hv).trans h3M
  have hEqCast : ((2 ^ u : ℕ) : ZMod q) = ((3 ^ v : ℕ) : ZMod q) := by simpa using hEq
  have hNatEq : 2 ^ u = 3 ^ v :=
    eq_of_zmod_eq (by positivity) (by positivity) h2uM h3vM hMq hEqCast
  exact pow_two_eq_pow_three hNatEq

private lemma zmod_pow_eq_one_of_dvd {base power divisor : ℕ} (pos : 0 < base)
    (div : divisor ∣ base ^ power - 1) : (base : ZMod divisor) ^ power = 1 := by
  have hzero : ((base ^ power - 1 : ℕ) : ZMod divisor) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr div
  have hge : 1 ≤ base ^ power := Nat.one_le_pow power base pos
  have hsplit : (base ^ power - 1) + 1 = base ^ power := Nat.sub_add_cancel hge
  have hcast : ((base ^ power : ℕ) : ZMod divisor) = 1 := by
    rw [← hsplit, Nat.cast_add, hzero, zero_add, Nat.cast_one]
  simpa [Nat.cast_pow] using hcast

private lemma zpow_root {R : Type*} [Field R] (x : R) (p : ℕ) (k : ℤ) (hx : x ^ p = 1) :
    (x ^ k) ^ p = 1 := by
  rw [← zpow_natCast (x ^ k) p, ← zpow_mul x k (p : ℤ), mul_comm k (p : ℤ),
    zpow_mul x (p : ℤ) k, zpow_natCast x p, hx, one_zpow]


private lemma sqrt_ge_223 {p : ℕ} (hp : 50000 ≤ p) : 223 ≤ Nat.sqrt p := by
  exact Nat.le_sqrt.mpr (by omega)

private def hexB (p : ℕ) : ℕ := Nat.sqrt p / 6

private def hexA (p : ℕ) : ℕ := p / (24 * hexB p) + 1

private lemma hexB_pos {p : ℕ} (hp : 50000 ≤ p) : 0 < hexB p := by
  have hs : 223 ≤ Nat.sqrt p := sqrt_ge_223 hp
  unfold hexB
  omega

private lemma hexB_le_sqrt (p : ℕ) : 6 * hexB p ≤ Nat.sqrt p := by
  unfold hexB
  simpa [Nat.mul_comm] using Nat.div_mul_le_self (Nat.sqrt p) 6

private lemma hex_sub_le (p : ℕ) : Nat.sqrt p - 5 ≤ 6 * hexB p := by
  unfold hexB
  have h := Nat.div_add_mod (Nat.sqrt p) 6
  have hm := Nat.mod_lt (Nat.sqrt p) (by norm_num : 0 < 6)
  omega

private lemma hexA_pos (p : ℕ) : 0 < hexA p := by
  unfold hexA
  exact Nat.succ_pos _

private lemma arith_72 {s c : ℕ} (hs : 223 ≤ s) (hc : c * (4 * (s - 5)) < (s + 1) ^ 2) :
    72 * c + 72 ≤ 19 * s := by
  set t : ℕ := s - 5 with htdef
  have ht5 : s = t + 5 := by omega
  have hcc : c * (4 * t) < (t + 6) ^ 2 := by
    rw [ht5] at hc
    ring_nf at hc ⊢
    exact hc
  have ht : 218 ≤ t := by omega
  have hgoal : 72 * c + 72 ≤ 19 * (t + 5) := by nlinarith
  omega

private lemma hex_count_bound {p : ℕ} (hp : 50000 ≤ p) : p < 24 * hexA p * hexB p := by
  have hbpos := hexB_pos hp
  unfold hexA
  have h := Nat.lt_mul_div_succ p (by positivity : 0 < 24 * hexB p)
  calc
    p < 24 * hexB p * (p / (24 * hexB p) + 1) := h
    _ = 24 * (p / (24 * hexB p) + 1) * hexB p := by ring

private lemma hex_three_bound {p : ℕ} (_hp : 50000 ≤ p) :
    3 ^ (6 * hexB p) ≤ 3 ^ Nat.sqrt p := by
  exact Nat.pow_le_pow_right (by norm_num : 0 < 3) (hexB_le_sqrt p)

private lemma hex_two_bound {p : ℕ} (hp : 50000 ≤ p) :
    2 ^ (6 * hexA p) ≤ 3 ^ Nat.sqrt p := by
  have hs : 223 ≤ Nat.sqrt p := sqrt_ge_223 hp
  set s := Nat.sqrt p with hsdef
  set c := p / (24 * hexB p) with hcdef
  have hbpos := hexB_pos hp
  have hdivmul : c * (24 * hexB p) ≤ p := by
    have := Nat.div_mul_le_self p (24 * hexB p)
    simpa [c] using this
  have h4 : 4 * (s - 5) ≤ 24 * hexB p := by
    have h := hex_sub_le p
    calc
      4 * (s - 5) ≤ 4 * (6 * hexB p) := Nat.mul_le_mul_left 4 h
      _ = 24 * hexB p := by ring
  have hcle : c * (4 * (s - 5)) ≤ p := (Nat.mul_le_mul_left c h4).trans hdivmul
  have hpsq : p < (s + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt p
    simpa [s, Nat.succ_eq_add_one, pow_two] using this
  have hc : c * (4 * (s - 5)) < (s + 1) ^ 2 := hcle.trans_lt hpsq
  have h72c : 72 * c + 72 ≤ 19 * s := arith_72 hs hc
  have h72a : 72 * hexA p ≤ 19 * s := by
    have h : 72 * (p / (24 * hexB p) + 1) = 72 * c + 72 := by
      dsimp [c]; ring
    unfold hexA
    rw [h]
    exact h72c
  have hbase : 2 ^ 19 ≤ 3 ^ 12 := by norm_num
  have hpow_le : (2 ^ (6 * hexA p)) ^ 19 ≤ (3 ^ s) ^ 19 := by
    calc
      (2 ^ (6 * hexA p)) ^ 19 = (2 ^ 19) ^ (6 * hexA p) := by
        rw [← pow_mul, ← pow_mul]; congr 1; ring
      _ ≤ (3 ^ 12) ^ (6 * hexA p) := Nat.pow_le_pow_left hbase _
      _ = 3 ^ (12 * (6 * hexA p)) := by rw [← pow_mul]
      _ = 3 ^ (72 * hexA p) := by congr 1; ring
      _ ≤ 3 ^ (19 * s) := Nat.pow_le_pow_right (by norm_num : 0 < 3) h72a
      _ = 3 ^ (s * 19) := by rw [Nat.mul_comm]
      _ = (3 ^ s) ^ 19 := by rw [pow_mul]
  have hfinal : 2 ^ (6 * hexA p) ≤ 3 ^ s :=
    (Nat.pow_le_pow_iff_left (by norm_num : 19 ≠ 0)).mp hpow_le
  simpa [s] using hfinal


theorem common_prime_lt_three {power divisor : ℕ}
    (powerPrime : power.Prime) (hbig : 50000 ≤ power)
    (prime : divisor.Prime)
    (two : divisor ∣ 2 ^ power - 1)
    (three : divisor ∣ 3 ^ power - 1) :
    divisor < 3 ^ Nat.sqrt power := by
  classical
  let _ : Fact divisor.Prime := ⟨prime⟩
  let s := Nat.sqrt power
  let b := hexB power
  let a := hexA power
  let M := 3 ^ s
  have hapos : 0 < a := by simpa [a] using hexA_pos power
  have hbpos : 0 < b := by simpa [b] using hexB_pos hbig
  have hcount : power < 24 * a * b := by simpa [a, b] using hex_count_bound hbig
  have h2M : 2 ^ (6 * a) ≤ M := by simpa [a, M, s] using hex_two_bound hbig
  have h3M : 3 ^ (6 * b) ≤ M := by simpa [b, M, s] using hex_three_bound hbig
  have hMpos : 0 < M := by positivity
  have hroot2 : (2 : ZMod divisor) ^ power = 1 :=
    zmod_pow_eq_one_of_dvd (by norm_num : 0 < 2) two
  have hroot3 : (3 : ZMod divisor) ^ power = 1 :=
    zmod_pow_eq_one_of_dvd (by norm_num : 0 < 3) three
  have h2ne : (2 : ZMod divisor) ≠ 0 := by
    intro h0
    have h := hroot2
    rw [h0, zero_pow powerPrime.ne_zero] at h
    exact zero_ne_one h
  have h3ne : (3 : ZMod divisor) ≠ 0 := by
    intro h0
    have h := hroot3
    rw [h0, zero_pow powerPrime.ne_zero] at h
    exact zero_ne_one h
  by_contra hnot
  have hMq : M ≤ divisor := Nat.le_of_not_lt hnot
  let S := hexagonSet a b
  let f : ℤ × ℤ → ZMod divisor := fun z =>
    (2 : ZMod divisor) ^ z.1 * (3 : ZMod divisor) ^ z.2
  have hrootmem : ∀ z ∈ S, f z ^ power = 1 := by
    intro z hz
    have h2z : ((2 : ZMod divisor) ^ z.1) ^ power = 1 := zpow_root 2 power z.1 hroot2
    have h3z : ((3 : ZMod divisor) ^ z.2) ^ power = 1 := zpow_root 3 power z.2 hroot3
    calc
      f z ^ power = ((2 : ZMod divisor) ^ z.1) ^ power * ((3 : ZMod divisor) ^ z.2) ^ power := by
        simp [f, mul_pow]
      _ = 1 := by rw [h2z, h3z, one_mul]
  have hdiff_of_eq : ∀ {x y : ℤ × ℤ}, f x = f y →
      (2 : ZMod divisor) ^ (x.1 - y.1) * (3 : ZMod divisor) ^ (x.2 - y.2) = 1 := by
    intro x y hxy
    rw [zpow_sub₀ h2ne, zpow_sub₀ h3ne]
    have hx2 : (2 : ZMod divisor) ^ y.1 ≠ 0 := zpow_ne_zero _ h2ne
    have hx3 : (3 : ZMod divisor) ^ y.2 ≠ 0 := zpow_ne_zero _ h3ne
    rw [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero hx2 hx3)]
    simpa [f] using hxy
  have same_pos_case : ∀ (x y : ℤ × ℤ), x ∈ S → y ∈ S →
      0 ≤ x.1 - y.1 → 0 ≤ x.2 - y.2 → f x = f y → x = y := by
    intro x y hx hy hdx0 hdy0 hxy
    let u := (x.1 - y.1).natAbs
    let v := (x.2 - y.2).natAbs
    have hux : (u : ℤ) = x.1 - y.1 := by
      dsimp [u]; exact Int.natAbs_of_nonneg hdx0
    have hvy : (v : ℤ) = x.2 - y.2 := by
      dsimp [v]; exact Int.natAbs_of_nonneg hdy0
    have hw : u * b + v * a ≤ 6 * a * b := by
      have h := hex_weight_diff_le hx hy hdx0 hdy0
      simpa [u, v] using h
    have hdiff : (2 : ZMod divisor) ^ (u : ℤ) * (3 : ZMod divisor) ^ (v : ℤ) = 1 := by
      have h := hdiff_of_eq hxy
      rwa [← hux, ← hvy] at h
    have huv := same_nonneg_zero hapos hbpos hMpos hMq h2M h3M hw hdiff
    apply Prod.ext
    · have huzz : (u : ℤ) = 0 := by rw [huv.1]; norm_num
      omega
    · have hvzz : (v : ℤ) = 0 := by rw [huv.2]; norm_num
      omega
  have opposite_case : ∀ (x y : ℤ × ℤ), x ∈ S → y ∈ S →
      0 ≤ x.1 - y.1 → x.2 - y.2 ≤ 0 → f x = f y → x = y := by
    intro x y hx hy hdx0 hdy0 hxy
    let u := (x.1 - y.1).natAbs
    let v := (x.2 - y.2).natAbs
    have hux : (u : ℤ) = x.1 - y.1 := by
      dsimp [u]; exact Int.natAbs_of_nonneg hdx0
    have hvy : (v : ℤ) = -(x.2 - y.2) := by
      dsimp [v]; exact natAbs_of_nonpos hdy0
    have hbounds := hex_diff_natAbs_le hx hy
    have hu : u ≤ 6 * a := by simpa [u] using hbounds.1
    have hv : v ≤ 6 * b := by simpa [v] using hbounds.2
    have hdy_eq : x.2 - y.2 = -(v : ℤ) := by omega
    have hEq : (2 : ZMod divisor) ^ u = (3 : ZMod divisor) ^ v := by
      have h := hdiff_of_eq hxy
      rw [← hux, hdy_eq, zpow_natCast, zpow_neg, zpow_natCast] at h
      have h3vne : (3 : ZMod divisor) ^ v ≠ 0 := by
        intro h0
        rw [h0, inv_zero, mul_zero] at h
        exact zero_ne_one h
      have h' := congrArg (fun t : ZMod divisor => t * (3 : ZMod divisor) ^ v) h
      simpa [mul_assoc, inv_mul_cancel₀ h3vne] using h'
    have huv := opposite_eq h2M h3M hMq hu hv hEq
    apply Prod.ext
    · have huzz : (u : ℤ) = 0 := by rw [huv.1]; norm_num
      omega
    · have hvzz : (v : ℤ) = 0 := by rw [huv.2]; norm_num
      omega
  have hinj : Set.InjOn f (S : Set (ℤ × ℤ)) := by
    intro x hx y hy hxy
    have hxS : x ∈ S := by simpa using hx
    have hyS : y ∈ S := by simpa using hy
    by_cases hdx0 : 0 ≤ x.1 - y.1
    · by_cases hdy0 : 0 ≤ x.2 - y.2
      · exact same_pos_case x y hxS hyS hdx0 hdy0 hxy
      · have hdyneg : x.2 - y.2 ≤ 0 := le_of_not_ge hdy0
        exact opposite_case x y hxS hyS hdx0 hdyneg hxy
    · have hdxneg : x.1 - y.1 ≤ 0 := le_of_not_ge hdx0
      by_cases hdy0 : 0 ≤ x.2 - y.2
      · have h1 : 0 ≤ y.1 - x.1 := by omega
        have h2 : y.2 - x.2 ≤ 0 := by omega
        have h := opposite_case y x hyS hxS h1 h2 hxy.symm
        exact h.symm
      · have hdyneg : x.2 - y.2 ≤ 0 := le_of_not_ge hdy0
        have h1 : 0 ≤ y.1 - x.1 := by omega
        have h2 : 0 ≤ y.2 - x.2 := by omega
        have h := same_pos_case y x hyS hxS h1 h2 hxy.symm
        exact h.symm
  have hsub : S.image f ⊆ Polynomial.nthRootsFinset power (1 : ZMod divisor) := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    exact (Polynomial.mem_nthRootsFinset powerPrime.pos (1 : ZMod divisor)).mpr (hrootmem w hw)
  have hcard_le : (S.image f).card ≤ (Polynomial.nthRootsFinset power (1 : ZMod divisor)).card :=
    Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at hcard_le
  have hrootcard : (Polynomial.nthRootsFinset power (1 : ZMod divisor)).card ≤ power := by
    rw [Polynomial.nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots power 1)
  have hScard : S.card = 24 * a * b := by simpa [S] using card_hexagonSet a b
  have hSle : 24 * a * b ≤ power := by
    have h := hcard_le.trans hrootcard
    simpa [hScard] using h
  exact (Nat.not_lt.mpr hSle) hcount


private lemma coprime_of_window (power : ℕ) (primePower : power.Prime) (hbig : 50000 ≤ power)
    (hsmall : ∀ divisor : ℕ, divisor.Prime → divisor ≤ power ^ 2 →
      ¬ (divisor ∣ 2 ^ power - 1 ∧ divisor ∣ 3 ^ power - 1))
    (hlarge : ∀ divisor : ℕ, divisor.Prime → power ^ 2 < divisor →
      divisor < 3 ^ power.sqrt → ¬ (divisor ∣ 2 ^ power - 1 ∧ divisor ∣ 3 ^ power - 1)) :
    Nat.Coprime (2 ^ power - 1) (3 ^ power - 1) := by
  by_contra hnot
  obtain ⟨q, qPrime, hqGcd⟩ := Nat.exists_prime_and_dvd hnot
  have hqTwo : q ∣ 2 ^ power - 1 := hqGcd.trans (Nat.gcd_dvd_left _ _)
  have hqThree : q ∣ 3 ^ power - 1 := hqGcd.trans (Nat.gcd_dvd_right _ _)
  rcases lt_or_ge (power ^ 2) q with hgt | hle
  · exact hlarge q qPrime hgt
      (common_prime_lt_three primePower hbig qPrime hqTwo hqThree) ⟨hqTwo, hqThree⟩
  · exact hsmall q qPrime hle ⟨hqTwo, hqThree⟩

def H1 : Prop := ∀ threshold : ℕ, ∃ power : ℕ, power.Prime ∧ threshold < power ∧
  ∀ divisor : ℕ, divisor.Prime → divisor ≤ power ^ 2 →
    ¬ (divisor ∣ 2 ^ power - 1 ∧ divisor ∣ 3 ^ power - 1)

def H2 : Prop := ∃ threshold : ℕ, ∀ power : ℕ, power.Prime → threshold < power →
  ∀ divisor : ℕ, divisor.Prime → power ^ 2 < divisor →
    divisor < 3 ^ power.sqrt → ¬ (divisor ∣ 2 ^ power - 1 ∧ divisor ∣ 3 ^ power - 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a263647.main := by
  intro hsmall hlarge
  rcases hlarge with ⟨cutoff, hcut⟩
  apply Set.infinite_of_forall_exists_gt
  intro bound
  let base : ℕ := max (max cutoff bound) 50000
  obtain ⟨p, pPrime, pAbove, noSmall⟩ := hsmall base
  have hCutoff : cutoff < p :=
    lt_of_le_of_lt (le_trans (le_max_left cutoff bound) (le_max_left _ _)) pAbove
  have hBound : bound < p :=
    lt_of_le_of_lt (le_trans (le_max_right cutoff bound) (le_max_left _ _)) pAbove
  have hBig : 50000 ≤ p := le_of_lt (lt_of_le_of_lt (le_max_right _ _) pAbove)
  refine ⟨p, ⟨pPrime.pos, ?_⟩, hBound⟩
  exact coprime_of_window p pPrime hBig noSmall
    (fun q qPrime hqLt hqBound => hcut p pPrime hCutoff q qPrime hqLt hqBound)

end OMA.R_oeis_a263647_R3
