import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1
import Mathlib

-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
# Clean-Room Proof of `BealConjecture.beal_conjecture.R2.H3.R1.H3.R1.H4`

Proves `a.Coprime b → a ^ 3 + b ^ 7 = 2 ^ (3 * q + 2) → q % 7 = 4` via:
1. Norm-Euclidean division in `ℤ[∛2]` (nearest-integer rounding + `{0, 1, -1}` shift).
2. Elementary 8-triple unit group classification `ℤ[∛2]ˣ = ±⟨∛2 - 1⟩` via three SOS identities.
3. Explicit Bézout coprimality on `γ = -a + 2^q (∛2)²` yielding `γ = (∛2 - 1)^r * x^7`.
4. Compact mod-49 6th-power filter (`(Fin 7)^3`, `343` lifts) + 4-pair (`172`-check) mod-43 filter.
-/

private structure C2 where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq

private lemma c2_ext {x y : C2} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by
  cases x; cases y; cases ha; cases hb; cases hc; rfl

private instance : Zero C2 := ⟨⟨0, 0, 0⟩⟩
private instance : One C2 := ⟨⟨1, 0, 0⟩⟩
private instance : Add C2 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩⟩
private instance : Neg C2 := ⟨fun x => ⟨-x.a, -x.b, -x.c⟩⟩
private instance : Mul C2 :=
  ⟨fun x y => ⟨x.a * y.a + 2 * (x.b * y.c + x.c * y.b),
    x.a * y.b + x.b * y.a + 2 * x.c * y.c,
    x.a * y.c + x.b * y.b + x.c * y.a⟩⟩

private lemma c2_0 : (0 : C2) = ⟨0, 0, 0⟩ := rfl
private lemma c2_1 : (1 : C2) = ⟨1, 0, 0⟩ := rfl
private lemma c2_add (x y : C2) : x + y = ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩ := rfl
private lemma c2_neg (x : C2) : -x = ⟨-x.a, -x.b, -x.c⟩ := rfl
private lemma c2_mul (x y : C2) : x * y =
    ⟨x.a * y.a + 2 * (x.b * y.c + x.c * y.b),
     x.a * y.b + x.b * y.a + 2 * x.c * y.c,
     x.a * y.c + x.b * y.b + x.c * y.a⟩ := rfl

private instance : CommRing C2 where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := c2_ext (by simp only [c2_add]; ring) (by simp only [c2_add]; ring) (by simp only [c2_add]; ring)
  zero_add _ := c2_ext (by simp only [c2_add, c2_0]; ring) (by simp only [c2_add, c2_0]; ring) (by simp only [c2_add, c2_0]; ring)
  add_zero _ := c2_ext (by simp only [c2_add, c2_0]; ring) (by simp only [c2_add, c2_0]; ring) (by simp only [c2_add, c2_0]; ring)
  neg_add_cancel _ := c2_ext (by simp only [c2_add, c2_neg, c2_0]; ring) (by simp only [c2_add, c2_neg, c2_0]; ring) (by simp only [c2_add, c2_neg, c2_0]; ring)
  add_comm _ _ := c2_ext (by simp only [c2_add]; ring) (by simp only [c2_add]; ring) (by simp only [c2_add]; ring)
  left_distrib _ _ _ := c2_ext (by simp only [c2_mul, c2_add]; ring) (by simp only [c2_mul, c2_add]; ring) (by simp only [c2_mul, c2_add]; ring)
  right_distrib _ _ _ := c2_ext (by simp only [c2_mul, c2_add]; ring) (by simp only [c2_mul, c2_add]; ring) (by simp only [c2_mul, c2_add]; ring)
  zero_mul _ := c2_ext (by simp only [c2_mul, c2_0]; ring) (by simp only [c2_mul, c2_0]; ring) (by simp only [c2_mul, c2_0]; ring)
  mul_zero _ := c2_ext (by simp only [c2_mul, c2_0]; ring) (by simp only [c2_mul, c2_0]; ring) (by simp only [c2_mul, c2_0]; ring)
  mul_assoc _ _ _ := c2_ext (by simp only [c2_mul]; ring) (by simp only [c2_mul]; ring) (by simp only [c2_mul]; ring)
  one_mul _ := c2_ext (by simp only [c2_mul, c2_1]; ring) (by simp only [c2_mul, c2_1]; ring) (by simp only [c2_mul, c2_1]; ring)
  mul_one _ := c2_ext (by simp only [c2_mul, c2_1]; ring) (by simp only [c2_mul, c2_1]; ring) (by simp only [c2_mul, c2_1]; ring)
  mul_comm _ _ := c2_ext (by simp only [c2_mul]; ring) (by simp only [c2_mul]; ring) (by simp only [c2_mul]; ring)

private instance : Nontrivial C2 := ⟨⟨0, 1, by decide⟩⟩

private lemma c2_sub (x y : C2) : x - y = ⟨x.a - y.a, x.b - y.b, x.c - y.c⟩ := by
  rw [sub_eq_add_neg]; exact c2_ext (by simp only [c2_add, c2_neg]; ring)
    (by simp only [c2_add, c2_neg]; ring) (by simp only [c2_add, c2_neg]; ring)

private lemma c2_int (n : ℤ) : (n : C2) = ⟨n, 0, 0⟩ := by
  refine Int.induction_on n rfl (fun i ih => ?_) (fun i ih => ?_)
  · rw [Int.cast_add, Int.cast_one, ih, c2_add, c2_1]; exact c2_ext rfl (by ring) (by ring)
  · rw [Int.cast_sub, Int.cast_one, ih, c2_sub, c2_1]; exact c2_ext rfl (by ring) (by ring)

private def Nf (a b c : ℤ) : ℤ := a ^ 3 + 2 * b ^ 3 + 4 * c ^ 3 - 6 * a * b * c
private def C2.N (x : C2) : ℤ := Nf x.a x.b x.c
private def C2.adj (x : C2) : C2 :=
  ⟨x.a ^ 2 - 2 * x.b * x.c, 2 * x.c ^ 2 - x.a * x.b, x.b ^ 2 - x.a * x.c⟩

private lemma c2_N_mul (x y : C2) : (x * y).N = x.N * y.N := by
  simp only [C2.N, Nf, c2_mul]; ring
private lemma c2_N_adj (x : C2) : x.adj.N = x.N ^ 2 := by
  simp only [C2.N, Nf, C2.adj]; ring
private lemma c2_mul_adj (x : C2) : x * x.adj = (x.N : C2) := by
  rw [c2_int, c2_mul]; exact c2_ext (by simp only [C2.N, Nf, C2.adj]; ring)
    (by simp only [C2.adj]; ring) (by simp only [C2.adj]; ring)

private lemma c2_N_zero : ∀ s : ℕ, ∀ x : C2,
    x.a.natAbs + x.b.natAbs + x.c.natAbs = s → x.N = 0 → x = 0 := fun s =>
  Nat.strong_induction_on s fun s ih x hs hN => by
    by_cases h0 : x = 0
    · exact h0
    · exfalso
      have hp2 : Prime (2 : ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_two
      dsimp only [C2.N, Nf] at hN
      obtain ⟨a', ha'⟩ : (2 : ℤ) ∣ x.a :=
        hp2.dvd_of_dvd_pow (n := 3) ⟨3 * x.a * x.b * x.c - x.b ^ 3 - 2 * x.c ^ 3, by linear_combination hN⟩
      have h1 : x.b ^ 3 + 2 * x.c ^ 3 + 4 * a' ^ 3 - 6 * a' * x.b * x.c = 0 := by
        have : 2 * (x.b ^ 3 + 2 * x.c ^ 3 + 4 * a' ^ 3 - 6 * a' * x.b * x.c) = 0 := by
          rw [ha'] at hN; linear_combination hN
        linarith
      obtain ⟨b', hb'⟩ : (2 : ℤ) ∣ x.b :=
        hp2.dvd_of_dvd_pow (n := 3) ⟨3 * a' * x.b * x.c - x.c ^ 3 - 2 * a' ^ 3, by linear_combination h1⟩
      have h2 : x.c ^ 3 + 2 * a' ^ 3 + 4 * b' ^ 3 - 6 * a' * b' * x.c = 0 := by
        have : 2 * (x.c ^ 3 + 2 * a' ^ 3 + 4 * b' ^ 3 - 6 * a' * b' * x.c) = 0 := by
          rw [hb'] at h1; linear_combination h1
        linarith
      obtain ⟨c', hc'⟩ : (2 : ℤ) ∣ x.c :=
        hp2.dvd_of_dvd_pow (n := 3) ⟨3 * a' * b' * x.c - a' ^ 3 - 2 * b' ^ 3, by linear_combination h2⟩
      have h3 : (⟨a', b', c'⟩ : C2).N = 0 := by
        have : 2 * (⟨a', b', c'⟩ : C2).N = 0 := by
          dsimp only [C2.N, Nf]; rw [hc'] at h2; linear_combination h2
        linarith
      have hlt : a'.natAbs + b'.natAbs + c'.natAbs < s := by
        have hma : x.a.natAbs = 2 * a'.natAbs := by rw [ha', Int.natAbs_mul]; rfl
        have hmb : x.b.natAbs = 2 * b'.natAbs := by rw [hb', Int.natAbs_mul]; rfl
        have hmc : x.c.natAbs = 2 * c'.natAbs := by rw [hc', Int.natAbs_mul]; rfl
        have hpos : 0 < s := by
          by_contra hz
          have : x.a = 0 ∧ x.b = 0 ∧ x.c = 0 := by omega
          exact h0 (c2_ext this.1 this.2.1 this.2.2)
        omega
      have hx' := ih _ hlt ⟨a', b', c'⟩ rfl h3
      have ha0 : a' = 0 := congrArg C2.a hx'
      have hb0 : b' = 0 := congrArg C2.b hx'
      have hc0 : c' = 0 := congrArg C2.c hx'
      exact h0 (c2_ext (by rw [ha', ha0]; rfl) (by rw [hb', hb0]; rfl) (by rw [hc', hc0]; rfl))

private lemma euclid_pos_nonneg {m r0 r1 r2 : ℤ} (hm : 0 < m)
    (h0 : -m ≤ 2 * r0 ∧ 2 * r0 ≤ m) (h1 : -m ≤ 2 * r1 ∧ 2 * r1 ≤ m)
    (h2 : -m ≤ 2 * r2 ∧ 2 * r2 ≤ m) (hN : m ^ 3 ≤ Nf r0 r1 r2) (hr0 : 0 ≤ r0)
    (hc0 : -(m ^ 3) ≤ 8 * r0 ^ 3 ∧ 8 * r0 ^ 3 ≤ m ^ 3)
    (hc1 : -(m ^ 3) ≤ 8 * r1 ^ 3 ∧ 8 * r1 ^ 3 ≤ m ^ 3)
    (hc2 : -(m ^ 3) ≤ 8 * r2 ^ 3 ∧ 8 * r2 ^ 3 ≤ m ^ 3)
    (h12 : -(m ^ 2) ≤ 4 * r1 * r2 ∧ 4 * r1 * r2 ≤ m ^ 2) :
    ∃ d : ℤ, -(m ^ 3) < Nf (r0 + d * m) r1 r2 ∧ Nf (r0 + d * m) r1 r2 < m ^ 3 := by
  have hm3 : 0 < m ^ 3 := by positivity
  have hm2 : 0 < m ^ 2 := by positivity
  have hpr : m ^ 3 ≤ -48 * r0 * r1 * r2 := by dsimp [Nf] at hN; linarith
  have hr12 : r1 * r2 < 0 := by
    by_contra hnn; push Not at hnn
    have : 0 ≤ 48 * r0 * (r1 * r2) := mul_nonneg (by omega) hnn
    linarith
  refine ⟨-1, ?_, ?_⟩
  · have hr2p : 0 < r2 := by
      by_contra hle; push Not at hle
      have h01 : 4 * r0 * r1 ≤ m ^ 2 := by
        have hs0 : 4 * r0 ^ 2 ≤ m ^ 2 := by nlinarith
        have hs1 : 4 * r1 ^ 2 ≤ m ^ 2 := by nlinarith
        nlinarith [sq_nonneg (2 * r0 - 2 * r1)]
      by_cases h3 : -m ≤ 3 * r2
      · have hr2c : r2 ^ 3 ≤ 0 := by rw [pow_succ]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r2) hle
        have ha : 4 * r0 * r1 * (-r2) ≤ m ^ 2 * (-r2) := mul_le_mul_of_nonneg_right h01 (by omega)
        have hb : m ^ 2 * (-3 * r2) ≤ m ^ 2 * m := mul_le_mul_of_nonneg_left (by omega) hm2.le
        have hm3e : m ^ 2 * m = m ^ 3 := by ring
        dsimp [Nf] at hN; linarith
      · push Not at h3
        have h27 : 27 * r2 ^ 3 < -(m ^ 3) := by
          have hf : 27 * r2 ^ 3 + m ^ 3 = (3 * r2 + m) * (9 * r2 ^ 2 - 3 * r2 * m + m ^ 2) := by ring
          have hp : 0 < 9 * r2 ^ 2 - 3 * r2 * m + m ^ 2 := by
            have : 4 * (9 * r2 ^ 2 - 3 * r2 * m + m ^ 2) = (6 * r2 - m) ^ 2 + 3 * m ^ 2 := by ring
            linarith [sq_nonneg (6 * r2 - m), hm2]
          have : (3 * r2 + m) * (9 * r2 ^ 2 - 3 * r2 * m + m ^ 2) < 0 := mul_neg_of_neg_of_pos (by omega) hp
          linarith
        have ha : 4 * r0 * r1 * (-2 * r2) ≤ m ^ 2 * (-2 * r2) := mul_le_mul_of_nonneg_right h01 (by omega)
        have hb : m ^ 2 * (-2 * r2) ≤ m ^ 2 * m := mul_le_mul_of_nonneg_left (by omega) hm2.le
        have hm3e : m ^ 2 * m = m ^ 3 := by ring
        dsimp [Nf] at hN; linarith
    have hr1neg : r1 < 0 := by
      by_contra hnn; push Not at hnn
      have := mul_nonneg hnn hr2p.le; linarith
    have hr1c : r1 ^ 3 < 0 := by
      have : 0 < r1 ^ 2 := by nlinarith
      rw [pow_succ]; exact mul_neg_of_pos_of_neg this hr1neg
    have h0l : m < 4 * r0 := by
      have ha : 6 * r0 * (-4 * r1 * r2) ≤ 6 * r0 * m ^ 2 := mul_le_mul_of_nonneg_left (by linarith [h12.1]) (by omega)
      have h3m : 3 * m ^ 3 < 12 * r0 * m ^ 2 := by dsimp [Nf] at hN; linarith
      by_contra hc
      have hb : (4 * r0) * (3 * m ^ 2) ≤ m * (3 * m ^ 2) := mul_le_mul_of_nonneg_right (by omega) (by positivity)
      have he1 : (4 * r0) * (3 * m ^ 2) = 12 * r0 * m ^ 2 := by ring
      have he2 : m * (3 * m ^ 2) = 3 * m ^ 3 := by ring
      linarith
    have hsq : 4 * (2 * r0 - m) ^ 2 < m ^ 2 := by
      have : m ^ 2 - 4 * (2 * r0 - m) ^ 2 = (4 * r0 - m) * (3 * m - 4 * r0) := by ring
      have : 0 < (4 * r0 - m) * (3 * m - 4 * r0) := mul_pos (by omega) (by omega)
      linarith
    have hd : 16 * (Nf (r0 + -1 * m) r1 r2 - Nf r0 r1 r2) =
        -12 * (2 * r0 - m) ^ 2 * m - 4 * m ^ 3 + 96 * m * r1 * r2 := by dsimp [Nf]; ring
    have ha : 3 * m * (4 * (2 * r0 - m) ^ 2) < 3 * m * m ^ 2 := mul_lt_mul_of_pos_left hsq (by omega)
    have hb : 24 * m * (-(m ^ 2)) ≤ 24 * m * (4 * r1 * r2) := mul_le_mul_of_nonneg_left h12.1 (by omega)
    have hm3e : m * m ^ 2 = m ^ 3 := by ring
    linarith
  · have hs : Nf (r0 + -1 * m) r1 r2 + Nf r0 r1 r2 =
        (2 * r0 - m) * (r0 ^ 2 - r0 * m + m ^ 2 - 6 * r1 * r2) + 4 * r1 ^ 3 + 8 * r2 ^ 3 := by dsimp [Nf]; ring
    have hp : 0 < r0 ^ 2 - r0 * m + m ^ 2 - 6 * r1 * r2 := by
      have : 4 * (r0 ^ 2 - r0 * m + m ^ 2) = (2 * r0 - m) ^ 2 + 3 * m ^ 2 := by ring
      linarith [sq_nonneg (2 * r0 - m), hm2, hr12]
    have ht : (2 * r0 - m) * (r0 ^ 2 - r0 * m + m ^ 2 - 6 * r1 * r2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by omega) hp.le
    linarith

private lemma euclid_pos {m r0 r1 r2 : ℤ} (hm : 0 < m)
    (h0 : -m ≤ 2 * r0 ∧ 2 * r0 ≤ m) (h1 : -m ≤ 2 * r1 ∧ 2 * r1 ≤ m)
    (h2 : -m ≤ 2 * r2 ∧ 2 * r2 ≤ m) (hN : m ^ 3 ≤ Nf r0 r1 r2) :
    ∃ d : ℤ, -(m ^ 3) < Nf (r0 + d * m) r1 r2 ∧ Nf (r0 + d * m) r1 r2 < m ^ 3 := by
  have cb : ∀ {x : ℤ}, -m ≤ 2 * x ∧ 2 * x ≤ m → -(m ^ 3) ≤ 8 * x ^ 3 ∧ 8 * x ^ 3 ≤ m ^ 3 := fun {x} hx => by
    have h1 : m ^ 3 + 8 * x ^ 3 = (m + 2 * x) * ((m - x) ^ 2 + 3 * x ^ 2) := by ring
    have h2 : m ^ 3 - 8 * x ^ 3 = (m - 2 * x) * ((m + x) ^ 2 + 3 * x ^ 2) := by ring
    have hp1 : 0 ≤ (m + 2 * x) * ((m - x) ^ 2 + 3 * x ^ 2) :=
      mul_nonneg (by omega) (by nlinarith [sq_nonneg (m - x), sq_nonneg x])
    have hp2 : 0 ≤ (m - 2 * x) * ((m + x) ^ 2 + 3 * x ^ 2) :=
      mul_nonneg (by omega) (by nlinarith [sq_nonneg (m + x), sq_nonneg x])
    exact ⟨by linarith, by linarith⟩
  have hc0 := cb h0; have hc1 := cb h1; have hc2 := cb h2
  have hs0 : 4 * r0 ^ 2 ≤ m ^ 2 := by nlinarith
  have hs1 : 4 * r1 ^ 2 ≤ m ^ 2 := by nlinarith
  have hs2 : 4 * r2 ^ 2 ≤ m ^ 2 := by nlinarith
  have h12 : -(m ^ 2) ≤ 4 * r1 * r2 ∧ 4 * r1 * r2 ≤ m ^ 2 :=
    ⟨by nlinarith [sq_nonneg (2 * r1 + 2 * r2)], by nlinarith [sq_nonneg (2 * r1 - 2 * r2)]⟩
  have hm3 : 0 < m ^ 3 := by positivity
  by_cases hr0 : r0 < 0
  · refine ⟨1, ?_, ?_⟩
    · have hd : 4 * (Nf (r0 + 1 * m) r1 r2 - Nf r0 r1 r2) =
          3 * (2 * r0 + m) ^ 2 * m + m ^ 3 - 24 * m * r1 * r2 := by dsimp [Nf]; ring
      nlinarith [sq_nonneg (2 * r0 + m)]
    · have hr0c : r0 ^ 3 ≤ 0 := by nlinarith [sq_nonneg r0]
      have hpr : m ^ 3 ≤ -24 * r0 * r1 * r2 := by dsimp [Nf] at hN; linarith
      have hr12 : 0 < r1 * r2 := by nlinarith
      have h12l : m ^ 2 ≤ 12 * r1 * r2 := by nlinarith
      have hs : Nf (r0 + 1 * m) r1 r2 + Nf r0 r1 r2 =
          (2 * r0 + m) * (r0 ^ 2 + r0 * m + m ^ 2 - 6 * r1 * r2) + 4 * r1 ^ 3 + 8 * r2 ^ 3 := by dsimp [Nf]; ring
      have hq : 2 * (r0 ^ 2 + r0 * m + m ^ 2 - 6 * r1 * r2) ≤ m ^ 2 := by nlinarith
      have ht : 2 * ((2 * r0 + m) * (r0 ^ 2 + r0 * m + m ^ 2 - 6 * r1 * r2)) < m ^ 3 := by
        set Q := r0 ^ 2 + r0 * m + m ^ 2 - 6 * r1 * r2
        have h2rm_nn : 0 ≤ 2 * r0 + m := by omega
        have h2rm_lt : 2 * r0 + m < m := by omega
        by_cases hQ : Q ≤ 0
        · have : (2 * r0 + m) * Q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h2rm_nn hQ
          linarith
        · have h1 : (2 * r0 + m) * (2 * Q) ≤ (2 * r0 + m) * m ^ 2 := mul_le_mul_of_nonneg_left hq h2rm_nn
          have h2 : (2 * r0 + m) * m ^ 2 < m * m ^ 2 := mul_lt_mul_of_pos_right h2rm_lt (by positivity)
          have h3 : 2 * ((2 * r0 + m) * Q) = (2 * r0 + m) * (2 * Q) := by ring
          have h4 : m * m ^ 2 = m ^ 3 := by ring
          linarith
      linarith
  · exact euclid_pos_nonneg hm h0 h1 h2 hN (not_lt.mp hr0) hc0 hc1 hc2 h12

private lemma c2_div (x y : C2) (hy : y ≠ 0) :
    ∃ q : C2, (x - y * q).N.natAbs < y.N.natAbs := by
  set m : ℕ := y.N.natAbs
  have hm_pos : 0 < m := Int.natAbs_pos.mpr fun h => hy (c2_N_zero _ y rfl h)
  let s : ℤ := if 0 < y.N then 1 else -1
  have hsy : y.N * s = (m : ℤ) := by dsimp [s, m]; rcases Int.natAbs_eq y.N with h | h <;> split_ifs <;> omega
  let e : C2 := x * y.adj
  let q0 : C2 := ⟨s * e.a.bdiv m, s * e.b.bdiv m, s * e.c.bdiv m⟩
  set r0 : ℤ := e.a - m * e.a.bdiv m; set r1 : ℤ := e.b - m * e.b.bdiv m; set r2 : ℤ := e.c - m * e.c.bdiv m
  have hb : ∀ z : ℤ, -(m : ℤ) ≤ 2 * (z - m * z.bdiv m) ∧ 2 * (z - m * z.bdiv m) ≤ m := fun z => by
    rw [← Int.bmod_eq_self_sub_mul_bdiv]; have := Int.le_bmod (x := z) hm_pos; have := Int.bmod_le (x := z) hm_pos; omega
  have h0 := hb e.a; have h1 := hb e.b; have h2 := hb e.c
  have hmZ : (0 : ℤ) < m := Int.natCast_pos.mpr hm_pos
  have hex : ∃ d : ℤ, |Nf (r0 + d * m) r1 r2| < (m : ℤ) ^ 3 := by
    by_cases hlt : |Nf r0 r1 r2| < (m : ℤ) ^ 3
    · exact ⟨0, by simpa using hlt⟩
    · rcases le_or_gt ((m : ℤ) ^ 3) (Nf r0 r1 r2) with hge | hlt_pos
      · obtain ⟨d, hlo, hhi⟩ := euclid_pos hmZ h0 h1 h2 hge; exact ⟨d, abs_lt.mpr ⟨hlo, hhi⟩⟩
      · have hneg : (m : ℤ) ^ 3 ≤ Nf (-r0) (-r1) (-r2) := by
          have hle_neg : Nf r0 r1 r2 ≤ -(m : ℤ) ^ 3 := by
            by_contra hc; exact hlt (abs_lt.mpr ⟨by linarith, hlt_pos⟩)
          dsimp [Nf] at *; linarith
        obtain ⟨d, hlo, hhi⟩ := euclid_pos hmZ (by omega) (by omega) (by omega) hneg
        refine ⟨-d, abs_lt.mpr ⟨?_, ?_⟩⟩ <;> (dsimp [Nf] at *; linarith)
  obtain ⟨d, hd⟩ := hex
  refine ⟨q0 - ⟨s * d, 0, 0⟩, ?_⟩
  set q := q0 - ⟨s * d, 0, 0⟩
  have hf : (x - y * q) * y.adj = e - (y.N : C2) * q := by dsimp [e]; rw [← c2_mul_adj y]; ring
  have hr : e - (y.N : C2) * q = ⟨r0 + d * m, r1, r2⟩ := c2_ext
    (by simp only [c2_sub, c2_mul, c2_int, q, q0]; dsimp [r0]; linear_combination -(e.a.bdiv m - d) * hsy)
    (by simp only [c2_sub, c2_mul, c2_int, q, q0]; dsimp [r1]; linear_combination -e.b.bdiv m * hsy)
    (by simp only [c2_sub, c2_mul, c2_int, q, q0]; dsimp [r2]; linear_combination -e.c.bdiv m * hsy)
  have hmul : (x - y * q).N.natAbs * (m * m) = (⟨r0 + d * m, r1, r2⟩ : C2).N.natAbs := by
    have h := congrArg (fun z : C2 => z.N.natAbs) (hf.trans hr)
    rwa [c2_N_mul, c2_N_adj, Int.natAbs_mul, sq, Int.natAbs_mul] at h
  have hlt : (⟨r0 + d * m, r1, r2⟩ : C2).N.natAbs < m * (m * m) := Int.ofNat_lt.mp (by
    rw [← Int.abs_eq_natAbs]; push_cast; dsimp [C2.N]
    rw [show (m : ℤ) * ((m : ℤ) * (m : ℤ)) = (m : ℤ) ^ 3 by ring]; exact hd)
  exact Nat.lt_of_mul_lt_mul_right (hmul.symm ▸ hlt)

private noncomputable instance : EuclideanDomain C2 := by
  let q (x y : C2) : C2 := if h : y = 0 then 0 else (c2_div x y h).choose
  exact {
    quotient := q, quotient_zero := fun _ => dif_pos rfl
    remainder := fun x y => x - y * q x y, quotient_mul_add_remainder_eq := fun _ _ => by ring
    r := fun x y => x.N.natAbs < y.N.natAbs, r_wellFounded := (measure fun x : C2 => x.N.natAbs).wf
    remainder_lt := fun x y hy => by simp only [q, dif_neg hy]; exact (c2_div x y hy).choose_spec
    mul_left_not_lt := fun x y hy => by
      rw [c2_N_mul, Int.natAbs_mul]
      exact not_lt_of_ge (by simpa using Nat.mul_le_mul_left x.N.natAbs (Int.natAbs_pos.mpr fun h => hy (c2_N_zero _ y rfl h)))
  }

private def eps : C2 := ⟨-1, 1, 0⟩
private def epsI : C2 := ⟨1, 1, 1⟩
private lemma eps_inv : eps * epsI = 1 := c2_ext (by decide) (by decide) (by decide)

private lemma c2_unit_box {t : ℝ} (ht_lo : (5 : ℝ) / 4 < t) (ht_hi : t < (13 : ℝ) / 10)
    (σ : C2 →+* ℝ) (Q : C2 → ℝ)
    (hσ : ∀ x : C2, σ x = (x.a : ℝ) + x.b * t + x.c * t ^ 2)
    (hQ : ∀ x : C2, Q x = (x.a : ℝ) ^ 2 + x.b ^ 2 * t ^ 2 + x.c ^ 2 * t ^ 4 - x.a * x.b * t - x.a * x.c * t ^ 2 - x.b * x.c * t ^ 3)
    (hσQ : ∀ x : C2, σ x * Q x = (x.N : ℝ)) (hQ_nn : ∀ x : C2, 0 ≤ Q x)
    (w : C2) (hw : w.N = 1 ∨ w.N = -1) (hlo : 1 ≤ σ w) (hhi : σ w < σ epsI) : w = 1 := by
  have h01 : ∀ z : ℤ, (-1 : ℝ) < z → (z : ℝ) < 2 → z = 0 ∨ z = 1 := fun z h1 h2 => by
    have : (-1 : ℤ) < z := by exact_mod_cast h1
    have : z < 2 := by exact_mod_cast h2
    omega
  have hN1 : w.N = 1 := hw.resolve_right fun h1 => by
    have hsq := hσQ w; have hqnn := hQ_nn w; rw [h1] at hsq; push_cast at hsq; nlinarith
  have hQ1 : Q w ≤ 1 := by have hsq := hσQ w; rw [hN1] at hsq; push_cast at hsq; nlinarith [hQ_nn w]
  have hA : (3 * (w.a : ℝ) - σ w) ^ 2 ≤ 4 := by
    have : 4 * Q w = (3 * (w.a : ℝ) - σ w) ^ 2 + 3 * (w.b * t - w.c * t ^ 2) ^ 2 := by rw [hσ, hQ]; ring
    nlinarith [sq_nonneg (w.b * t - w.c * t ^ 2)]
  have hB : (3 * (w.b : ℝ) * t - σ w) ^ 2 ≤ 4 := by
    have : 4 * Q w = (3 * (w.b : ℝ) * t - σ w) ^ 2 + 3 * (w.a - w.c * t ^ 2) ^ 2 := by rw [hσ, hQ]; ring
    nlinarith [sq_nonneg ((w.a : ℝ) - w.c * t ^ 2)]
  have hC : (3 * (w.c : ℝ) * t ^ 2 - σ w) ^ 2 ≤ 4 := by
    have : 4 * Q w = (3 * (w.c : ℝ) * t ^ 2 - σ w) ^ 2 + 3 * (w.a - w.b * t) ^ 2 := by rw [hσ, hQ]; ring
    nlinarith [sq_nonneg ((w.a : ℝ) - w.b * t)]
  have hσu : σ w < 4 := hhi.trans (by rw [hσ]; dsimp [epsI]; push_cast; nlinarith)
  have hB' : -2 ≤ 3 * (w.b : ℝ) * t - σ w ∧ 3 * (w.b : ℝ) * t - σ w ≤ 2 := ⟨by nlinarith, by nlinarith⟩
  have hC' : -2 ≤ 3 * (w.c : ℝ) * t ^ 2 - σ w ∧ 3 * (w.c : ℝ) * t ^ 2 - σ w ≤ 2 := ⟨by nlinarith, by nlinarith⟩
  have ha01 := h01 w.a (by nlinarith) (by nlinarith)
  have hb01 := h01 w.b (by nlinarith [ht_lo, hB'.1, hlo]) (by nlinarith [ht_lo, hB'.2, hσu])
  have hc01 := h01 w.c (by nlinarith [ht_lo, hC'.1, hlo]) (by nlinarith [ht_lo, hC'.2, hσu])
  rcases ha01 with ha | ha <;> rcases hb01 with hb | hb <;> rcases hc01 with hc | hc
  · exfalso; dsimp [C2.N, Nf] at hN1; rw [ha, hb, hc] at hN1; omega
  · exfalso; dsimp [C2.N, Nf] at hN1; rw [ha, hb, hc] at hN1; omega
  · exfalso; dsimp [C2.N, Nf] at hN1; rw [ha, hb, hc] at hN1; omega
  · exfalso; dsimp [C2.N, Nf] at hN1; rw [ha, hb, hc] at hN1; omega
  · exact c2_ext ha hb hc
  · exfalso; dsimp [C2.N, Nf] at hN1; rw [ha, hb, hc] at hN1; omega
  · exfalso; dsimp [C2.N, Nf] at hN1; rw [ha, hb, hc] at hN1; omega
  · exfalso; have : w = epsI := c2_ext ha hb hc; rw [this] at hhi; linarith

private lemma c2_unit_mod (n : ℕ) (hn : Odd n) (hn0 : 0 < n) (u : C2) (hu : u.N = 1 ∨ u.N = -1) :
    ∃ (r : Fin n) (v : C2), u = eps ^ r.val * v ^ n := by
  let t : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)
  have ht0 : 0 < t := Real.rpow_pos_of_pos (by norm_num) _
  have ht3 : t ^ 3 = 2 := by dsimp [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have ht_lo : (5 : ℝ) / 4 < t := by by_contra h; push Not at h; nlinarith [sq_nonneg t]
  have ht_hi : t < (13 : ℝ) / 10 := by by_contra h; push Not at h; nlinarith [sq_nonneg t]
  let σ : C2 →+* ℝ := {
    toFun := fun x => (x.a : ℝ) + x.b * t + x.c * t ^ 2
    map_one' := by simp [c2_1]
    map_zero' := by simp [c2_0]
    map_add' := fun x y => by simp only [c2_add]; push_cast; ring
    map_mul' := fun x y => by
      simp only [c2_mul]; push_cast
      linear_combination -((x.b : ℝ) * y.c + x.c * y.b + x.c * y.c * t) * ht3
  }
  let Q (x : C2) : ℝ :=
    (x.a : ℝ) ^ 2 + x.b ^ 2 * t ^ 2 + x.c ^ 2 * t ^ 4 - x.a * x.b * t - x.a * x.c * t ^ 2 - x.b * x.c * t ^ 3
  have hσQ : ∀ x : C2, σ x * Q x = (x.N : ℝ) := fun x => by
    dsimp [σ, Q, C2.N, Nf]; push_cast
    linear_combination ((x.b : ℝ) ^ 3 + x.c ^ 3 * (t ^ 3 + 2) - 3 * x.a * x.b * x.c) * ht3
  have hQ_nn : ∀ x : C2, 0 ≤ Q x := fun x => by
    have h4 : 4 * Q x = (3 * (x.a : ℝ) - σ x) ^ 2 + 3 * (x.b * t - x.c * t ^ 2) ^ 2 := by dsimp [σ, Q]; ring
    nlinarith [sq_nonneg (3 * (x.a : ℝ) - σ x), sq_nonneg (x.b * t - x.c * t ^ 2)]
  have hσ_epsI : 3 < σ epsI := by dsimp [σ, epsI]; push_cast; nlinarith
  have hσ_ee : σ eps * σ epsI = 1 := by rw [← map_mul, eps_inv, map_one]
  have hbox : ∀ w : C2, (w.N = 1 ∨ w.N = -1) → 1 ≤ σ w → σ w < σ epsI → w = 1 :=
    c2_unit_box ht_lo ht_hi σ Q (fun _ => rfl) (fun _ => rfl) hσQ hQ_nn
  have hge1 : ∀ w : C2, (w.N = 1 ∨ w.N = -1) → 1 ≤ σ w → ∃ m : ℕ, w = epsI ^ m := fun w hw hlo => by
    have hk3 : ∀ j : ℕ, (j : ℝ) ≤ 3 ^ (j + 1) := fun j => by
      induction j with
      | zero => norm_num
      | succ m ih => push_cast; rw [pow_succ]; linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3) (n := m + 1)]
    have hex : ∃ m : ℕ, σ w < σ epsI ^ (m + 1) := by
      obtain ⟨k, hk⟩ := exists_nat_gt (σ w)
      exact ⟨k, hk.trans_le ((hk3 k).trans (pow_le_pow_left₀ (by norm_num) hσ_epsI.le _))⟩
    let m := Nat.find hex
    have hm_lt : σ w < σ epsI ^ (m + 1) := Nat.find_spec hex
    have hm_ge : σ epsI ^ m ≤ σ w := by
      cases hm : m with
      | zero => simpa using hlo
      | succ k => have := Nat.find_min hex (show k < m by omega); push Not at this; exact this
    have hpr : σ eps ^ m * σ epsI ^ m = 1 := by rw [← mul_pow, hσ_ee, one_pow]
    have hεp : 0 < σ eps ^ m := pow_pos (by nlinarith) m
    have hNe : ∀ k : ℕ, (eps ^ k).N = 1 := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ, c2_N_mul, ih]; rfl
    have h1 : w * eps ^ m = 1 := hbox _ (by rw [c2_N_mul, hNe, mul_one]; exact hw)
      (by rw [map_mul, map_pow]; nlinarith)
      (by rw [map_mul, map_pow]; rw [pow_succ] at hm_lt; have := mul_lt_mul_of_pos_right hm_lt hεp; nlinarith)
    exact ⟨m, by calc w = (w * eps ^ m) * epsI ^ m := by rw [mul_assoc, ← mul_pow, eps_inv, one_pow, mul_one]
      _ = epsI ^ m := by rw [h1, one_mul]⟩
  have hpos : ∀ w : C2, (w.N = 1 ∨ w.N = -1) → 0 < σ w → ∃ (r : Fin n) (v : C2), w = eps ^ r.val * v ^ n := fun w hw h0 => by
    rcases le_or_gt 1 (σ w) with hge | hlt
    · obtain ⟨m, rfl⟩ := hge1 w hw hge
      let r : Fin n := ⟨(n - m % n) % n, Nat.mod_lt _ hn0⟩
      let k := if m % n = 0 then m / n else m / n + 1
      have hmk : m + r.val = n * k := by
        dsimp [r, k]
        have hlt' : m % n < n := Nat.mod_lt _ hn0
        have hdm : n * (m / n) + m % n = m := Nat.div_add_mod m n
        by_cases hm0 : m % n = 0
        · simp only [hm0, ↓reduceIte, Nat.sub_zero, Nat.mod_self, add_zero] at hdm ⊢; omega
        · simp only [hm0, ↓reduceIte, Nat.mod_eq_of_lt (by omega : n - m % n < n), mul_add, mul_one]; omega
      refine ⟨r, epsI ^ k, ?_⟩
      calc epsI ^ m = epsI ^ m * (eps ^ r.val * epsI ^ r.val) := by rw [← mul_pow, eps_inv, one_pow, mul_one]
        _ = eps ^ r.val * epsI ^ (m + r.val) := by rw [pow_add]; ring
        _ = eps ^ r.val * (epsI ^ k) ^ n := by rw [hmk, mul_comm n k, pow_mul]
    · have hN1 : w.N = 1 := hw.resolve_right fun h1 => by
        have hsq := hσQ w; have hqnn := hQ_nn w; rw [h1] at hsq; push_cast at hsq; nlinarith
      have hwa : w * w.adj = 1 := by rw [c2_mul_adj, hN1]; rfl
      have hσa : 1 ≤ σ w.adj := by
        have : σ w * σ w.adj = 1 := by rw [← map_mul, hwa, map_one]
        nlinarith
      obtain ⟨m, hm⟩ := hge1 w.adj (Or.inl (by rw [c2_N_adj, hN1]; norm_num)) hσa
      have hw_eq : w = eps ^ m := by
        calc w = (w * w.adj) * eps ^ m := by rw [mul_assoc, hm, ← mul_pow, mul_comm epsI, eps_inv, one_pow, mul_one]
          _ = eps ^ m := by rw [hwa, one_mul]
      refine ⟨⟨m % n, Nat.mod_lt _ hn0⟩, eps ^ (m / n), ?_⟩
      rw [hw_eq, ← pow_mul, ← pow_add, show m % n + m / n * n = m by rw [mul_comm, Nat.mod_add_div]]
  have hσ_ne : σ u ≠ 0 := fun h0 => by
    have := hσQ u; rw [h0, zero_mul] at this; rcases hu with h1 | h1 <;> rw [h1] at this <;> norm_num at this
  rcases lt_or_gt_of_ne hσ_ne with hneg | hgt
  · have hNu : (-u).N = 1 ∨ (-u).N = -1 := by
      have : (-u).N = -u.N := by simp only [C2.N, Nf, c2_neg]; ring
      rw [this]; rcases hu with h1 | h1 <;> [right; left] <;> omega
    obtain ⟨r, v, hv⟩ := hpos (-u) hNu (by rw [map_neg]; linarith)
    exact ⟨r, -v, by rw [hn.neg_pow, show u = -(-u) by ring, hv]; ring⟩
  · exact hpos u hu hgt

private lemma c2_descent_7 {a b q : ℕ} (hcop : a.Coprime b) (heq : a ^ 3 + b ^ 7 = 2 ^ (3 * q + 2)) :
    ∃ (r : Fin 7) (x : C2), (⟨-(a : ℤ), 0, (2 : ℤ) ^ q⟩ : C2) = eps ^ r.val * x ^ 7 := by
  have hb2 : ¬ 2 ∣ b := fun h2b => by
    have h2a : 2 ∣ a := Nat.prime_two.dvd_of_dvd_pow
      ((Nat.dvd_add_iff_left (dvd_pow h2b (by decide))).mpr (heq ▸ dvd_pow_self 2 (by omega)))
    have hg : 2 ∣ a.gcd b := Nat.dvd_gcd h2a h2b
    rw [hcop.gcd_eq_one] at hg; exact absurd hg (by decide)
  have hb3 : ¬ 3 ∣ b := fun h3b => by
    have h9 : b ^ 7 % 9 = 0 := Nat.mod_eq_zero_of_dvd ((pow_dvd_pow_of_dvd h3b 2).trans (pow_dvd_pow b (by decide)))
    have h2q_all : ∀ m : ℕ, 2 ^ (3 * m + 2) % 9 = 4 ∨ 2 ^ (3 * m + 2) % 9 = 5 := fun m => by
      induction m with
      | zero => left; rfl
      | succ k ih =>
        rw [show 3 * (k + 1) + 2 = (3 * k + 2) + 3 by omega, pow_add, Nat.mul_mod]
        rcases ih with h | h <;> rw [h] <;> [right; left] <;> rfl
    have h2q := h2q_all q
    have ha3 : a ^ 3 % 9 = 0 ∨ a ^ 3 % 9 = 1 ∨ a ^ 3 % 9 = 8 := by
      rw [Nat.pow_mod]
      rcases (by omega : a % 9 = 0 ∨ a % 9 = 1 ∨ a % 9 = 2 ∨ a % 9 = 3 ∨ a % 9 = 4 ∨
          a % 9 = 5 ∨ a % 9 = 6 ∨ a % 9 = 7 ∨ a % 9 = 8) with h | h | h | h | h | h | h | h | h <;>
        rw [h] <;> decide
    omega
  set z : ℤ := (2 : ℤ) ^ q
  set γ : C2 := ⟨-(a : ℤ), 0, z⟩
  set ad : C2 := ⟨(a : ℤ) ^ 2, 2 * z ^ 2, (a : ℤ) * z⟩
  have h2eq : (2 : ℤ) ^ (3 * q + 2) = 4 * z ^ 3 := by dsimp [z]; rw [pow_add, mul_comm 3 q, pow_mul]; ring
  have hprod : γ * ad = (b : C2) ^ 7 := by
    have hZ : 4 * z ^ 3 - (a : ℤ) ^ 3 = (b : ℤ) ^ 7 := by
      have h := congrArg (fun n : ℕ => (n : ℤ)) heq; push_cast at h; linarith
    have h1 : γ * ad = (((b : ℤ) ^ 7 : ℤ) : C2) := by
      rw [c2_int, c2_mul]; exact c2_ext (by dsimp [γ, ad]; linarith) (by dsimp [γ, ad]; ring) (by dsimp [γ, ad]; ring)
    rw [h1, Int.cast_pow, Int.cast_natCast]
  have hbez : (⟨2 * (a : ℤ) ^ 2, 8 * z ^ 2, 3 * (a : ℤ) * z⟩ : C2) * γ +
      (⟨2 * (a : ℤ), 0, -z⟩ : C2) * ad = ((12 * z ^ 3 : ℤ) : C2) := by
    rw [c2_int, c2_add, c2_mul, c2_mul]
    exact c2_ext (by dsimp [γ, ad]; ring) (by dsimp [γ, ad]; ring) (by dsimp [γ, ad]; ring)
  have hcz : IsCoprime ((b : ℤ) ^ 7) (12 * z ^ 3) := by
    have h1 := Nat.isCoprime_iff_coprime.mpr
      (((Nat.prime_three.coprime_iff_not_dvd.mpr hb3).symm.mul_right
        ((Nat.prime_two.coprime_iff_not_dvd.mpr hb2).symm.pow_right (3 * q + 2))).pow_left 7)
    push_cast at h1; rwa [show (3 : ℤ) * 2 ^ (3 * q + 2) = 12 * z ^ 3 by linarith] at h1
  obtain ⟨s, t, hst⟩ := hcz
  have hcopC : IsCoprime γ ad :=
    ⟨(s : C2) * ad + (t : C2) * ⟨2 * (a : ℤ) ^ 2, 8 * z ^ 2, 3 * (a : ℤ) * z⟩,
     (t : C2) * ⟨2 * (a : ℤ), 0, -z⟩, by
       have h1 : (s : C2) * (b : C2) ^ 7 + (t : C2) * ((12 * z ^ 3 : ℤ) : C2) = 1 := by
         simpa only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_one] using
           congrArg (Int.cast (R := C2)) hst
       rw [← hprod, ← hbez] at h1; linear_combination h1⟩
  let _ := IsBezout.toGCDDomain C2
  obtain ⟨w, u, hu⟩ := exists_associated_pow_of_mul_eq_pow (gcd_isUnit_iff_isRelPrime.mpr hcopC.isRelPrime) hprod
  have hun : (u : C2).N = 1 ∨ (u : C2).N = -1 := by
    have hm : (u.val * u.inv).N = 1 := by rw [u.val_inv]; rfl
    rw [c2_N_mul] at hm
    have hmul : u.val.N.natAbs * u.inv.N.natAbs = 1 := by simpa [Int.natAbs_mul] using congrArg Int.natAbs hm
    have h1 : u.val.N.natAbs = 1 := Nat.eq_one_of_dvd_one ⟨_, hmul.symm⟩
    rcases Int.natAbs_eq u.val.N with h | h <;> [left; right] <;> omega
  obtain ⟨r, v, hv⟩ := c2_unit_mod 7 ⟨3, rfl⟩ (by decide) (u : C2) hun
  exact ⟨r, w * v, by rw [← hu, hv, mul_pow]; ring⟩

private def m49 (x y : ZMod 49 × ZMod 49 × ZMod 49) : ZMod 49 × ZMod 49 × ZMod 49 :=
  (x.1 * y.1 + 2 * (x.2.1 * y.2.2 + x.2.2 * y.2.1),
   x.1 * y.2.1 + x.2.1 * y.1 + 2 * x.2.2 * y.2.2,
   x.1 * y.2.2 + x.2.1 * y.2.1 + x.2.2 * y.1)

private def p49 (x : ZMod 49 × ZMod 49 × ZMod 49) : ZMod 49 × ZMod 49 × ZMod 49 :=
  let s := m49 x x; m49 x (m49 s (m49 s s))

private def u49 (r : Fin 7) : ZMod 49 × ZMod 49 × ZMod 49 :=
  match r.val with
  | 0 => (1, 0, 0) | 1 => (-1, 1, 0) | 2 => (1, -2, 1) | 3 => (1, 3, -3)
  | 4 => (-7, -2, 6) | 5 => (19, -5, -8) | _ => (-35, 24, 3)

private def ok49b (r : Fin 7) (v : ZMod 49) : Bool :=
  match r.val with
  | 0 => v == 8 | 1 => v == 15 || v == 8 | 2 => v == 43 | 3 => v == 36 | 5 => v == 36 | _ => false

private abbrev ok49 (r : Fin 7) (v : ZMod 49) : Prop := ok49b r v = true

private lemma check49 : ∀ (x0 x1 x2 : Fin 7),
    let p := p49 ((x0.val : ZMod 49), (x1.val : ZMod 49), (x2.val : ZMod 49))
    ∀ r : Fin 7, let g := m49 (u49 r) p
    g.2.1 = 0 → g.2.2 ^ 6 ≠ 0 → ok49 r (g.2.2 ^ 6) := by decide +kernel

private lemma mod49_ok (r : Fin 7) (x : C2) (a q : ℕ)
    (heq : (⟨-(a : ℤ), 0, (2 : ℤ) ^ q⟩ : C2) = eps ^ r.val * x ^ 7) :
    ok49 r ((15 : ZMod 49) ^ (q % 7)) := by
  let red (z : C2) : ZMod 49 × ZMod 49 × ZMod 49 := (z.a, z.b, z.c)
  have hmul : ∀ u v : C2, red (u * v) = m49 (red u) (red v) := fun u v => by
    dsimp [red, m49]; rw [c2_mul]; exact Prod.ext (by push_cast; ring) (Prod.ext (by push_cast; ring) (by push_cast; ring))
  have hpow7 : ∀ u : C2, red (u ^ 7) = p49 (red u) := fun u => by
    rw [show u ^ 7 = u * ((u * u) * ((u * u) * (u * u))) by ring]; dsimp [p49]; simp only [hmul]
  have hu49 : red (eps ^ r.val) = u49 r := by fin_cases r <;> (dsimp [red, u49, eps]; decide)
  let x0 : Fin 7 := ⟨(x.a % 7).toNat, by omega⟩
  let x1 : Fin 7 := ⟨(x.b % 7).toNat, by omega⟩
  let x2 : Fin 7 := ⟨(x.c % 7).toNat, by omega⟩
  let u : C2 := ⟨x0.val, x1.val, x2.val⟩
  let v : C2 := ⟨x.a / 7, x.b / 7, x.c / 7⟩
  have hxv : x = u + (7 : C2) * v := by
    rw [show (7 : C2) = ⟨7, 0, 0⟩ by simpa using c2_int 7, c2_mul, c2_add]
    have hm : ∀ z : ℤ, ((z % 7).toNat : ℤ) = z % 7 := fun z => Int.toNat_of_nonneg (Int.emod_nonneg z (by decide))
    exact c2_ext (by dsimp [u, v, x0]; rw [hm]; omega) (by dsimp [u, v, x1]; rw [hm]; omega) (by dsimp [u, v, x2]; rw [hm]; omega)
  have hx7 : red (x ^ 7) = p49 (red u) := by
    rw [hxv, ← hpow7]
    have hd : (u + (7 : C2) * v) ^ 7 = u ^ 7 + (49 : C2) *
        (u ^ 6 * v + 21 * u ^ 5 * v ^ 2 + 245 * u ^ 4 * v ^ 3 + 1715 * u ^ 3 * v ^ 4 +
          7203 * u ^ 2 * v ^ 5 + 16807 * u * v ^ 6 + 16807 * v ^ 7) := by ring
    rw [hd, show (49 : C2) = ⟨49, 0, 0⟩ by simpa using c2_int 49, c2_mul, c2_add]
    dsimp [red]; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (push_cast; rw [show (49 : ZMod 49) = 0 by decide]; ring)
  have hred : ((-(a : ℤ) : ZMod 49), (0 : ZMod 49), (2 : ZMod 49) ^ q) = m49 (u49 r) (p49 (red u)) := by
    have h := congrArg red heq; rw [hmul, hu49, hx7] at h; simpa [red] using h
  have h2q6 : ((2 : ZMod 49) ^ q) ^ 6 = (15 : ZMod 49) ^ (q % 7) := by
    rw [← pow_mul, mul_comm q 6, pow_mul, show (2 : ZMod 49) ^ 6 = 15 by decide]
    conv_lhs => rw [show q = 7 * (q / 7) + q % 7 by omega, pow_add, pow_mul, show (15 : ZMod 49) ^ 7 = 1 by decide, one_pow, one_mul]
  have h15 : (15 : ZMod 49) ^ (q % 7) ≠ 0 :=
    (by decide : ∀ k : Fin 7, (15 : ZMod 49) ^ k.val ≠ 0) ⟨q % 7, Nat.mod_lt _ (by decide)⟩
  have hred' : red u = ((x0.val : ZMod 49), (x1.val : ZMod 49), (x2.val : ZMod 49)) := by
    dsimp [red, u]; simp
  rw [hred'] at hred
  have h1 := congrArg (fun p => p.2.1) hred.symm
  have h2 : (m49 (u49 r) (p49 ((x0.val : ZMod 49), (x1.val : ZMod 49), (x2.val : ZMod 49)))).2.2 ^ 6 =
      (15 : ZMod 49) ^ (q % 7) := by rw [← congrArg (fun p => p.2.2) hred, h2q6]
  exact h2 ▸ check49 x0 x1 x2 r h1 (h2.symm ▸ h15)

private lemma mod43_refute : ∀ A : ZMod 43,
    ¬ (let ok (r q7 : ℕ) :=
        ∀ rt ∈ ([20, 32, 34] : List (ZMod 43)),
          let u := (rt - 1) ^ (42 - r) * (A + (2 : ZMod 43) ^ q7 * rt ^ 2)
          u ^ 7 = u
      ok 1 1 ∨ ok 2 3 ∨ ok 3 6 ∨ ok 5 6) := by decide +kernel

private lemma mod43_ok (r : Fin 7) (x : C2) (a q : ℕ)
    (heq : (⟨-(a : ℤ), 0, (2 : ℤ) ^ q⟩ : C2) = eps ^ r.val * x ^ 7) :
    ∃ A : ZMod 43, ∀ rt ∈ ([20, 32, 34] : List (ZMod 43)),
      let u := (rt - 1) ^ (42 - r.val) * (A + (2 : ZMod 43) ^ (q % 7) * rt ^ 2)
      u ^ 7 = u := by
  let s : ZMod 43 := (-1 : ZMod 43) ^ (q / 7)
  have hs2 : s * s = 1 := by dsimp [s]; rw [← mul_pow]; norm_num
  have hs7 : s ^ 7 = s := by dsimp [s]; rw [← pow_mul, mul_comm (q / 7) 7, pow_mul]; norm_num
  refine ⟨-s * (a : ZMod 43), fun rt hrt => ?_⟩
  have hrt3 : rt ^ 3 = 2 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt; rcases hrt with rfl | rfl | rfl <;> decide
  have hrt42 : (rt - 1) ^ 42 = 1 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt; rcases hrt with rfl | rfl | rfl <;> decide
  let ev : C2 →+* ZMod 43 := {
    toFun := fun z => (z.a : ZMod 43) + z.b * rt + z.c * rt ^ 2
    map_one' := by simp [c2_1]
    map_zero' := by simp [c2_0]
    map_add' := fun u v => by simp only [c2_add]; push_cast; ring
    map_mul' := fun u v => by
      simp only [c2_mul]; push_cast
      linear_combination -((u.b : ZMod 43) * v.c + u.c * v.b + u.c * v.c * rt) * hrt3
  }
  have h1 := congrArg ev heq
  rw [map_mul, map_pow, map_pow, show ev eps = rt - 1 by dsimp [ev, eps]; push_cast; ring] at h1
  have h2q : (2 : ZMod 43) ^ q = s * (2 : ZMod 43) ^ (q % 7) := by
    conv_lhs => rw [show q = 7 * (q / 7) + q % 7 by omega, pow_add, pow_mul, show (2 : ZMod 43) ^ 7 = -1 by decide]
  have h2 : -s * (a : ZMod 43) + (2 : ZMod 43) ^ (q % 7) * rt ^ 2 = (rt - 1) ^ r.val * (s * ev x) ^ 7 := by
    have h1' : -(a : ZMod 43) + 0 * rt + s * (2 : ZMod 43) ^ (q % 7) * rt ^ 2 = (rt - 1) ^ r.val * (ev x) ^ 7 := by
      rw [← h2q]; simpa only [ev, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Int.cast_neg, Int.cast_natCast,
        Int.cast_zero, Int.cast_pow, Int.cast_ofNat] using h1
    rw [mul_pow, hs7]
    calc -s * (a : ZMod 43) + (2 : ZMod 43) ^ (q % 7) * rt ^ 2
        = s * (-(a : ZMod 43) + 0 * rt + s * (2 : ZMod 43) ^ (q % 7) * rt ^ 2) := by
            linear_combination -(2 : ZMod 43) ^ (q % 7) * rt ^ 2 * hs2
      _ = (rt - 1) ^ r.val * (s * ev x ^ 7) := by rw [h1']; ring
  have h3 : (rt - 1) ^ (42 - r.val) * (-s * (a : ZMod 43) + (2 : ZMod 43) ^ (q % 7) * rt ^ 2) = (s * ev x) ^ 7 := by
    rw [h2, ← mul_assoc, ← pow_add, show 42 - r.val + r.val = 42 by omega, hrt42, one_mul]
  dsimp only; rw [h3]
  exact (by decide : ∀ w : ZMod 43, (w ^ 7) ^ 7 = w ^ 7) (s * ev x)

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1.H4 := by
  intro a b q hcop heq
  obtain ⟨r, x, hx⟩ := c2_descent_7 hcop heq
  have h49 := mod49_ok r x a q hx
  obtain ⟨A, h43⟩ := mod43_ok r x a q hx
  have hq : q % 7 = 0 ∨ q % 7 = 1 ∨ q % 7 = 2 ∨ q % 7 = 3 ∨ q % 7 = 4 ∨ q % 7 = 5 ∨ q % 7 = 6 := by omega
  fin_cases r <;> dsimp [ok49] at h49 <;>
    (rcases hq with h | h | h | h | h | h | h <;> rw [h] at h49 h43) <;>
    first | exact h | (exfalso; exact absurd h49 (by decide)) |
      (exfalso; dsimp only at h43; exact mod43_refute A
        (by first | exact Or.inl h43 | exact Or.inr (Or.inl h43) |
              exact Or.inr (Or.inr (Or.inl h43)) | exact Or.inr (Or.inr (Or.inr h43))))
