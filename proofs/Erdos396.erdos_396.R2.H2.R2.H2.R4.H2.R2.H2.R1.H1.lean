import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R4_H2_R2_H2_R1
import Mathlib

/- KNOWN. Count all small-prime multiples with low cofactor digits up to M*T.
For each shift the progression maps injectively into this set, even when p divides M. -/
namespace SmallDigit396
open Finset Filter

-- Adapted from @joffewilliam (via LTS Wiki)
-- https://github.com/lefttosolve2/open-math-agents/blob/2fae3b8a934ffe272352867d25cdb66962d48899/proofs/Erdos396.erdos_396.R6.H1.lean#L36
def upper (p m L : ℕ) : Finset ℕ := (range L).filter (fun j => p < 2 * (m / p ^ j % p))

-- Adapted from @joffewilliam (via LTS Wiki)
-- https://github.com/lefttosolve2/open-math-agents/blob/2fae3b8a934ffe272352867d25cdb66962d48899/proofs/Erdos396.erdos_396.R6.H1.lean#L61
def sparse (p L s : ℕ) : Finset (Fin L → Fin p) :=
  univ.filter (fun f => (univ.filter (fun j => p < 2 * (f j).val)).card ≤ s)

-- Adapted from @joffewilliam (via LTS Wiki)
-- https://github.com/lefttosolve2/open-math-agents/blob/2fae3b8a934ffe272352867d25cdb66962d48899/proofs/Erdos396.erdos_396.R6.H1.lean#L64
lemma sparse_card (p h L s : ℕ) (hp : p = 2 * h + 1) :
    (sparse p L s).card * 2 ^ (L - s) ≤ (3 * h + 2) ^ L := by
  let w : Fin p → ℕ := fun x => if p < 2 * x.val then 1 else 2
  have hsum : ∑ x, w x = 3 * h + 2 := by
    change ∑ x : Fin p, (fun y : ℕ => if p < 2 * y then 1 else 2) x.val = 3 * h + 2
    rw [Fin.sum_univ_eq_sum_range (fun y : ℕ => if p < 2 * y then 1 else 2), sum_ite,
      sum_const, sum_const]
    have h1 : (range p).filter (fun y => p < 2 * y) = Ico (h + 1) p := by
      ext y
      simp only [mem_filter, mem_range, mem_Ico]
      omega
    have h2 : (range p).filter (fun y => ¬ p < 2 * y) = range (h + 1) := by
      ext y
      simp only [mem_filter, mem_range]
      omega
    rw [h1, h2, Nat.card_Ico, card_range, smul_eq_mul, smul_eq_mul]
    omega
  have hpow : ∑ f : Fin L → Fin p, ∏ j, w (f j) = (3 * h + 2) ^ L := by
    rw [← hsum, Fintype.sum_pow]
  have hlow : ∀ f ∈ sparse p L s, 2 ^ (L - s) ≤ ∏ j, w (f j) := by
    intro f hf
    have hc := (mem_filter.mp hf).2
    have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Fin L)))
      (fun j => p < 2 * (f j).val)
    rw [card_univ, Fintype.card_fin] at hsplit
    simp only [w]
    rw [prod_ite, prod_const_one, one_mul, prod_const]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  calc (sparse p L s).card * 2 ^ (L - s)
      = ∑ _f ∈ sparse p L s, 2 ^ (L - s) := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ f ∈ sparse p L s, ∏ j, w (f j) := sum_le_sum hlow
    _ ≤ ∑ f : Fin L → Fin p, ∏ j, w (f j) := sum_le_sum_of_subset (subset_univ _)
    _ = (3 * h + 2) ^ L := hpow

-- Adapted from @joffewilliam (via LTS Wiki)
-- https://github.com/lefttosolve2/open-math-agents/blob/2fae3b8a934ffe272352867d25cdb66962d48899/proofs/Erdos396.erdos_396.R6.H1.lean#L98
def fewSet (M T p i v L : ℕ) : Finset ℕ :=
  (range T).filter (fun t => p ^ v ∣ M * (t + 1) - 1 - i ∧
    (upper p ((M * (t + 1) - 1 - i) / p ^ v) L).card ≤ v - 1)

-- Adapted from @joffewilliam (via LTS Wiki)
-- https://github.com/lefttosolve2/open-math-agents/blob/2fae3b8a934ffe272352867d25cdb66962d48899/proofs/Erdos396.erdos_396.R6.H1.lean#L105
lemma fewSet_card (M T p i v L : ℕ) (hp : 0 < p) (hcop : p.Coprime M) (hi : i + 1 ≤ M) :
    (fewSet M T p i v L).card ≤ (T / p ^ (v + L) + 1) * (sparse p L (v - 1)).card := by
  -- the lowest `K` base-`p` digits determine the residue modulo `p ^ K`
  have digits : ∀ a b K : ℕ, (∀ j < K, a / p ^ j % p = b / p ^ j % p) →
      a % p ^ K = b % p ^ K := by
    intro a b K
    induction K with
    | zero => intro _; simp [Nat.mod_one]
    | succ k ih =>
      intro h
      rw [Nat.mod_pow_succ, Nat.mod_pow_succ, ih (fun j hj => h j (by omega)), h k (by omega)]
  -- encode `t` by its block number and the digits of the cofactor
  let g : ℕ → ℕ × (Fin L → Fin p) := fun t =>
    (t / p ^ (v + L),
      fun j => ⟨(M * (t + 1) - 1 - i) / p ^ v / p ^ (j : ℕ) % p, Nat.mod_lt _ hp⟩)
  have hmaps : ∀ t ∈ fewSet M T p i v L,
      g t ∈ range (T / p ^ (v + L) + 1) ×ˢ sparse p L (v - 1) := by
    intro t ht
    simp only [fewSet, mem_filter, mem_range] at ht
    obtain ⟨htT, _, hcard⟩ := ht
    rw [mem_product, mem_range]
    refine ⟨Nat.lt_succ_of_le (Nat.div_le_div_right htT.le), ?_⟩
    simp only [g, sparse, mem_filter, mem_univ, true_and]
    refine le_trans ?_ hcard
    refine card_le_card_of_injOn (fun j : Fin L => (j : ℕ)) ?_ Fin.val_injective.injOn
    intro j hj
    rw [mem_coe, mem_filter] at hj
    rw [mem_coe, upper, mem_filter, mem_range]
    exact ⟨j.isLt, hj.2⟩
  have hinj : Set.InjOn g (fewSet M T p i v L) := by
    intro a ha b hb hab
    rw [mem_coe, fewSet, mem_filter] at ha hb
    simp only [g, Prod.mk.injEq] at hab
    obtain ⟨hq, hf⟩ := hab
    have hm : (M * (a + 1) - 1 - i) / p ^ v % p ^ L
        = (M * (b + 1) - 1 - i) / p ^ v % p ^ L := by
      apply digits
      intro j hj
      exact congrArg Fin.val (congrFun hf ⟨j, hj⟩)
    have hN : (M * (a + 1) - 1 - i) % p ^ (v + L)
        = (M * (b + 1) - 1 - i) % p ^ (v + L) := by
      obtain ⟨x, hx⟩ := ha.2.1
      obtain ⟨y, hy⟩ := hb.2.1
      have hpv : 0 < p ^ v := pow_pos hp _
      rw [hx, hy, Nat.mul_div_cancel_left _ hpv, Nat.mul_div_cancel_left _ hpv] at hm
      rw [hx, hy, pow_add, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hm]
    have key : ∀ t, M * (t + 1) - 1 - i = M * t + (M - 1 - i) := by
      intro t
      rw [Nat.mul_succ]
      omega
    rw [key a, key b] at hN
    have h1 : M * a ≡ M * b [MOD p ^ (v + L)] := Nat.ModEq.add_right_cancel' _ hN
    have h2 : a % p ^ (v + L) = b % p ^ (v + L) :=
      Nat.ModEq.cancel_left_of_coprime (hcop.pow_left (v + L)) h1
    calc a = p ^ (v + L) * (a / p ^ (v + L)) + a % p ^ (v + L) := (Nat.div_add_mod _ _).symm
      _ = p ^ (v + L) * (b / p ^ (v + L)) + b % p ^ (v + L) := by rw [hq, h2]
      _ = b := Nat.div_add_mod _ _
  have hle := card_le_card_of_injOn g hmaps hinj
  rwa [card_product, card_range] at hle

-- Adapted from @joffewilliam (via LTS Wiki)
-- https://github.com/lefttosolve2/open-math-agents/blob/2fae3b8a934ffe272352867d25cdb66962d48899/proofs/Erdos396.erdos_396.R6.H1.lean#L179
lemma ceil_bound (T q : ℕ) (hq : 0 < q) (hle : q ≤ T) :
    ((T / q + 1 : ℕ) : ℝ) ≤ 2 * (T : ℝ) / q := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : ((T / q : ℕ) : ℝ) ≤ (T : ℝ) / q := Nat.cast_div_le
  have h2 : (1 : ℝ) ≤ (T : ℝ) / q := by
    rw [le_div_iff₀ hqr, one_mul]
    exact_mod_cast hle
  have e : 2 * (T : ℝ) / q = (T : ℝ) / q + (T : ℝ) / q := by ring
  rw [e]
  push_cast
  linarith

-- Adapted from @joffewilliam (via LTS Wiki)
-- https://github.com/lefttosolve2/open-math-agents/blob/2fae3b8a934ffe272352867d25cdb66962d48899/proofs/Erdos396.erdos_396.R6.H1.lean#L191
lemma pair_bound (M T p i : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) (hcop : p.Coprime M) (hi : i + 1 ≤ M)
    (r : ℕ) (hr : 2 ≤ r) (hrT : p ^ r ≤ T) :
    (fewSet M T p i 1 (r - 1)).card
      ≤ 12 / 5 * (T : ℝ) * (5 / 6 : ℝ) ^ r / p := by
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp.pos
  obtain ⟨h, hh⟩ := hp.odd_of_ne_two (by omega)
  have hh1 : 1 ≤ h := by omega
  set x : ℝ := 12 / (5 * p) with hx
  have each : ∀ v ∈ Icc 1 (r / 2),
      ((fewSet M T p i v (r - v)).card : ℝ) ≤ (T : ℝ) * (5 / 6 : ℝ) ^ r * x ^ v := by
    intro v hv
    obtain ⟨hv1, hv2⟩ := mem_Icc.mp hv
    obtain ⟨L, hL⟩ : ∃ L, r = v + L := ⟨r - v, by omega⟩
    obtain ⟨w, hw⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
    have hrv : r - v = L := by omega
    have hvw : v - 1 = w := by omega
    have hsL : w ≤ L := by omega
    rw [hrv]
    have c1 := fewSet_card M T p i v L hp.pos hcop hi
    rw [← hL, hvw] at c1
    have c2 : ((fewSet M T p i v L).card : ℝ)
        ≤ ((T / p ^ r + 1 : ℕ) : ℝ) * ((sparse p L w).card : ℝ) := by exact_mod_cast c1
    have c3 := ceil_bound T (p ^ r) (pow_pos hp.pos r) hrT
    have c4 : ((sparse p L w).card : ℝ) * 2 ^ (L - w) ≤ (3 * (h : ℝ) + 2) ^ L := by
      exact_mod_cast sparse_card p h L w hh
    have c5 : (3 * (h : ℝ) + 2) ^ L ≤ (2 * ((5 / 6 : ℝ) * p)) ^ L := by
      apply pow_le_pow_left₀ (by positivity)
      have e : (p : ℝ) = 2 * h + 1 := by exact_mod_cast hh
      have : (1 : ℝ) ≤ h := by exact_mod_cast hh1
      rw [e]
      linarith
    have c6 : ((sparse p L w).card : ℝ) ≤ 2 ^ w * ((5 / 6 : ℝ) * p) ^ L := by
      have e : (2 * ((5 / 6 : ℝ) * p)) ^ L = (2 ^ w * ((5 / 6 : ℝ) * p) ^ L) * 2 ^ (L - w) := by
        have e2 : (2 : ℝ) ^ L = 2 ^ w * 2 ^ (L - w) := by
          rw [← pow_add]
          congr 1
          omega
        rw [mul_pow, e2]
        ring
      exact le_of_mul_le_mul_right ((c4.trans c5).trans_eq e) (by positivity)
    refine c2.trans ((mul_le_mul c3 c6 (Nat.cast_nonneg _) (by positivity)).trans_eq ?_)
    have hp0 : (p : ℝ) ≠ 0 := hpr.ne'
    rw [hx, hL, hw]
    push_cast
    rw [show (12 : ℝ) / (5 * p) = 2 / ((5 / 6) * p) by field_simp; ring]
    simp only [pow_add, mul_pow, div_pow, pow_one]
    field_simp
  refine (each 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩)).trans_eq ?_
  rw [pow_one, hx]
  ring

-- Adapted from @joffewilliam (via LTS Wiki)
-- https://github.com/lefttosolve2/open-math-agents/blob/2fae3b8a934ffe272352867d25cdb66962d48899/proofs/Erdos396.erdos_396.R6.H1.lean#L301
lemma block_sum (a : ℕ) (ha : 1 ≤ a) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ Nat.log 2 p = a) : ∑ p ∈ s, (1 : ℝ) / p ≤ 4 / a := by
  have hlow : ∀ p ∈ s, 2 ^ a ≤ p := by
    intro p hp
    obtain ⟨h1, h2⟩ := hs p hp
    rw [← h2]
    exact Nat.pow_log_le_self 2 h1.ne_zero
  have hsub : s ⊆ (range (2 ^ (a + 1) + 1)).filter Nat.Prime := by
    intro p hp
    obtain ⟨h1, h2⟩ := hs p hp
    have : p < 2 ^ (a + 1) := by
      rw [← h2]
      exact Nat.lt_pow_succ_log_self (by omega) p
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), h1⟩
  have hprod : ∏ p ∈ s, p ≤ 4 ^ (2 ^ (a + 1)) := by
    refine le_trans ?_ (primorial_le_four_pow (2 ^ (a + 1)))
    unfold primorial
    exact prod_le_prod_of_subset_of_one_le' hsub
      (fun p hp _ => (mem_filter.mp hp).2.one_lt.le)
  have hcard : a * s.card ≤ 2 ^ (a + 2) := by
    have h1 : (2 ^ a) ^ s.card ≤ ∏ p ∈ s, p := pow_card_le_prod s (fun p => p) (2 ^ a) hlow
    have h2 : (2 : ℕ) ^ (a * s.card) ≤ 2 ^ (2 ^ (a + 2)) := by
      rw [pow_mul]
      refine h1.trans (hprod.trans_eq ?_)
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      congr 1
      ring
    exact (Nat.pow_le_pow_iff_right (by omega)).mp h2
  have h2a : (0 : ℝ) < 2 ^ a := by positivity
  have har : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hsum : ∑ p ∈ s, (1 : ℝ) / p ≤ (s.card : ℝ) * (1 / 2 ^ a) := by
    have : ∀ p ∈ s, (1 : ℝ) / p ≤ 1 / 2 ^ a := by
      intro p hp
      apply one_div_le_one_div_of_le h2a
      exact_mod_cast hlow p hp
    refine (sum_le_sum this).trans_eq ?_
    rw [sum_const, nsmul_eq_mul]
  refine hsum.trans ?_
  have hc : (a : ℝ) * s.card ≤ 4 * 2 ^ a := by
    have : (a : ℝ) * s.card ≤ 2 ^ (a + 2) := by exact_mod_cast hcard
    refine this.trans_eq ?_
    rw [pow_add]
    ring
  rw [mul_one_div, div_le_div_iff₀ h2a har]
  linarith

-- Adapted from @joffewilliam (via LTS Wiki)
-- https://github.com/lefttosolve2/open-math-agents/blob/2fae3b8a934ffe272352867d25cdb66962d48899/proofs/Erdos396.erdos_396.R6.H1.lean#L347
lemma telescope (J A R : ℕ) (hR : (5 / 6 : ℝ) ^ R ≤ 1 / 100) (hJ : R * A ≤ J) :
    ∑ a ∈ Icc 1 A, (5 / 6 : ℝ) ^ ((J : ℝ) / (a + 1)) / (a + 1)
      ≤ 100 / 99 * (5 / 6 : ℝ) ^ ((J : ℝ) / (A + 1)) := by
  have c0 : (0 : ℝ) < 5 / 6 := by norm_num
  have main : ∀ B, B ≤ A → ∑ a ∈ Icc 1 B, (5 / 6 : ℝ) ^ ((J : ℝ) / (a + 1)) / (a + 1)
      ≤ 100 / 99 * (5 / 6 : ℝ) ^ ((J : ℝ) / (B + 1)) := by
    intro B
    induction B with
    | zero =>
        intro _
        rw [Finset.Icc_eq_empty (by omega), sum_empty]
        positivity
    | succ B ih =>
        intro hB
        rw [sum_Icc_succ_top (by omega)]
        have prev := ih (by omega)
        set a : ℕ := B + 1 with ha
        have hBa : (B : ℝ) + 1 = a := by
          rw [ha]
          push_cast
          ring
        rw [hBa] at prev
        have har : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
        have ha1 : (0 : ℝ) < (a : ℝ) + 1 := by linarith
        set F : ℝ := (5 / 6 : ℝ) ^ ((J : ℝ) / ((a : ℝ) + 1)) with hF
        set G : ℝ := (5 / 6 : ℝ) ^ ((J : ℝ) / (a : ℝ)) with hG
        have hFpos : 0 < F := Real.rpow_pos_of_pos c0 _
        set t : ℝ := 1 / ((a : ℝ) + 1) with ht
        have ht0 : 0 ≤ t := by positivity
        have ht1 : t ≤ 1 := by
          rw [ht, div_le_one ha1]
          linarith
        have split : G = F * (5 / 6 : ℝ) ^ ((J : ℝ) / ((a : ℝ) * ((a : ℝ) + 1))) := by
          rw [hF, hG, ← Real.rpow_add c0]
          congr 1
          field_simp
        have hJa : (R : ℝ) * a ≤ J := by
          have : R * a ≤ J := (Nat.mul_le_mul_left R hB).trans hJ
          exact_mod_cast this
        have step : (5 / 6 : ℝ) ^ ((J : ℝ) / ((a : ℝ) * ((a : ℝ) + 1))) ≤ 1 - 99 / 100 * t := by
          have e1 : (R : ℝ) * t ≤ (J : ℝ) / ((a : ℝ) * ((a : ℝ) + 1)) := by
            rw [ht, mul_one_div, div_le_div_iff₀ ha1 (mul_pos har ha1), ← mul_assoc]
            exact mul_le_mul_of_nonneg_right hJa ha1.le
          refine (Real.rpow_le_rpow_of_exponent_ge c0 (by norm_num) e1).trans ?_
          rw [Real.rpow_natCast_mul c0.le]
          refine (Real.rpow_le_rpow (by positivity) hR ht0).trans ?_
          have b := rpow_one_add_le_one_add_mul_self (s := (-99 / 100 : ℝ)) (by norm_num) ht0 ht1
          have e2 : (1 : ℝ) + -99 / 100 = 1 / 100 := by norm_num
          rw [e2] at b
          linarith
        have hGF : G ≤ F * (1 - 99 / 100 * t) := by
          rw [split]
          exact mul_le_mul_of_nonneg_left step hFpos.le
        have term : F / ((a : ℝ) + 1) = F * t := by
          rw [ht, mul_one_div]
        have hcast : (a : ℝ) + 1 = ((B + 1 : ℕ) : ℝ) + 1 := by rw [ha]
        rw [term]
        nlinarith
  exact main A le_rfl

-- Adapted from @joffewilliam (via LTS Wiki)
-- https://github.com/lefttosolve2/open-math-agents/blob/2fae3b8a934ffe272352867d25cdb66962d48899/proofs/Erdos396.erdos_396.R6.H1.lean#L407
lemma prime_sum (T Q d : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 3 ≤ p ∧ p ≤ Q) (hQ : 0 < Q)
    (hT : Q ^ (2 * d + 1) ≤ T) (hd : 27 ≤ d) :
    ∑ p ∈ s, (5 / 6 : ℝ) ^ (Nat.log p T) / p ≤ 48 / 5 * (100 / 99) * (5 / 6 : ℝ) ^ d := by
  have c0 : (0 : ℝ) < 5 / 6 := by norm_num
  rcases s.eq_empty_or_nonempty with he | ⟨q, hq⟩
  · rw [he, sum_empty]
    positivity
  set A := Nat.log 2 Q with hA
  set J := Nat.log 2 T with hJ
  have hT0 : T ≠ 0 := by
    have : 0 < Q ^ (2 * d + 1) := pow_pos hQ _
    omega
  have hA1 : 1 ≤ A := by
    obtain ⟨_, h2, h3⟩ := hs q hq
    exact Nat.le_log_of_pow_le (by omega) (by omega)
  have hAJ : (2 * d + 1) * A ≤ J := by
    apply Nat.le_log_of_pow_le (by omega)
    rw [Nat.mul_comm, pow_mul]
    exact (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) _).trans hT
  have maps : ∀ p ∈ s, Nat.log 2 p ∈ Icc 1 A := by
    intro p hp
    obtain ⟨_, h2, h3⟩ := hs p hp
    exact mem_Icc.mpr ⟨Nat.le_log_of_pow_le (by omega) (by omega), Nat.log_mono_right h3⟩
  rw [← sum_fiberwise_of_maps_to maps]
  have block : ∀ a ∈ Icc 1 A,
      ∑ p ∈ s.filter (fun p => Nat.log 2 p = a), (5 / 6 : ℝ) ^ (Nat.log p T) / p
        ≤ 48 / 5 * ((5 / 6 : ℝ) ^ ((J : ℝ) / (a + 1)) / (a + 1)) := by
    intro a ha
    obtain ⟨ha1, _⟩ := mem_Icc.mp ha
    set k := J / (a + 1) with hk
    have har : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
    have each : ∀ p ∈ s.filter (fun p => Nat.log 2 p = a),
        (5 / 6 : ℝ) ^ (Nat.log p T) / p ≤ (5 / 6 : ℝ) ^ k * (1 / p) := by
      intro p hp
      obtain ⟨hps, hlog⟩ := mem_filter.mp hp
      obtain ⟨hpp, h3, _⟩ := hs p hps
      have hlt : p < 2 ^ (a + 1) := by
        rw [← hlog]
        exact Nat.lt_pow_succ_log_self (by omega) p
      have hk' : k ≤ Nat.log p T := by
        apply Nat.le_log_of_pow_le (by omega)
        refine (Nat.pow_le_pow_left hlt.le k).trans ?_
        rw [← pow_mul]
        refine (Nat.pow_le_pow_right (by omega) ?_).trans (Nat.pow_log_le_self 2 hT0)
        exact Nat.mul_div_le J (a + 1)
      rw [mul_one_div]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
      exact pow_le_pow_of_le_one c0.le (by norm_num) hk'
    have hsum := block_sum a ha1 (s.filter (fun p => Nat.log 2 p = a))
      (fun p hp => ⟨(hs p (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩)
    have floor : (5 / 6 : ℝ) ^ k ≤ 6 / 5 * (5 / 6 : ℝ) ^ ((J : ℝ) / (a + 1)) := by
      have hlt : J < (a + 1) * (k + 1) := Nat.lt_mul_div_succ J (by omega)
      have ha1r : (0 : ℝ) < (a : ℝ) + 1 := by linarith
      have e : (J : ℝ) / (a + 1) ≤ (k : ℝ) + 1 := by
        rw [div_le_iff₀ ha1r, mul_comm]
        exact_mod_cast hlt.le
      have m := Real.rpow_le_rpow_of_exponent_ge c0 (by norm_num) e
      rw [Real.rpow_add c0, Real.rpow_natCast, Real.rpow_one] at m
      linarith
    have h48 : (4 : ℝ) / a ≤ 8 / (a + 1) := by
      rw [div_le_div_iff₀ har (by linarith)]
      have : (1 : ℝ) ≤ a := by exact_mod_cast ha1
      linarith
    calc ∑ p ∈ s.filter (fun p => Nat.log 2 p = a), (5 / 6 : ℝ) ^ (Nat.log p T) / p
        ≤ ∑ p ∈ s.filter (fun p => Nat.log 2 p = a), (5 / 6 : ℝ) ^ k * (1 / p) := sum_le_sum each
      _ = (5 / 6 : ℝ) ^ k * ∑ p ∈ s.filter (fun p => Nat.log 2 p = a), (1 : ℝ) / p := by
          rw [mul_sum]
      _ ≤ (6 / 5 * (5 / 6 : ℝ) ^ ((J : ℝ) / (a + 1))) * (8 / (a + 1)) :=
          mul_le_mul floor (hsum.trans h48) (sum_nonneg (fun p _ => by positivity)) (by positivity)
      _ = 48 / 5 * ((5 / 6 : ℝ) ^ ((J : ℝ) / (a + 1)) / (a + 1)) := by ring
  refine (sum_le_sum block).trans ?_
  rw [← mul_sum, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 48 / 5)
  have hR : (5 / 6 : ℝ) ^ (2 * d + 1) ≤ 1 / 100 := by
    refine (pow_le_pow_of_le_one c0.le (by norm_num) (show 55 ≤ 2 * d + 1 by omega)).trans ?_
    norm_num
  refine (telescope J A (2 * d + 1) hR hAJ).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 100 / 99)
  have e : (d : ℝ) ≤ (J : ℝ) / (A + 1) := by
    have hA1r : (0 : ℝ) < (A : ℝ) + 1 := by positivity
    rw [le_div_iff₀ hA1r]
    have : d * (A + 1) ≤ J := by
      refine le_trans ?_ hAJ
      have : d ≤ d * A := Nat.le_mul_of_pos_right d (by omega)
      have e1 : d * (A + 1) = d * A + d := by ring
      have e2 : (2 * d + 1) * A = d * A + d * A + A := by ring
      omega
    exact_mod_cast this
  refine (Real.rpow_le_rpow_of_exponent_ge c0 (by norm_num) e).trans_eq ?_
  rw [Real.rpow_natCast]

lemma threshold (e : ℕ) : ∃ N : ℕ, ∀ T ≥ N, 0 < Nat.log 2 T ∧ (Nat.log 2 T)^e ≤ T := by
  obtain ⟨n, hn⟩ := eventually_atTop.1
    ((isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) e (show (1:ℝ) < 2 by norm_num)).bound
      (show (0:ℝ) < 1 by norm_num))
  refine ⟨2^(n+1), fun T hT => ?_⟩
  have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) hT
  have h := hn (Nat.log 2 T) (by omega)
  simp only [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ (Nat.log 2 T : ℝ)^e),
    abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 ^ Nat.log 2 T), one_mul] at h
  have ht : 0 < T := lt_of_lt_of_le (by positivity) hT
  refine ⟨by omega, le_trans ?_ (Nat.pow_log_le_self 2 ht.ne')⟩
  exact_mod_cast h

def pool (X Q : ℕ) : Finset ℕ :=
  ((Ioc 2 Q).filter Nat.Prime).biUnion fun p => fewSet 1 X p 0 1 (Nat.log p X - 1)

lemma pool_card (X Q d : ℕ) (hQ : 0 < Q) (hX : Q^(2*d+1) ≤ X) (hd : 27 ≤ d) :
    ((pool X Q).card : ℝ) ≤ 24 * (5/6 : ℝ)^d * X := by
  let P := (Ioc 2 Q).filter Nat.Prime
  have facts : ∀ p ∈ P, p.Prime ∧ 3 ≤ p ∧ p ≤ Q := by
    intro p hp
    obtain ⟨h, h'⟩ := mem_filter.mp hp
    exact ⟨h', mem_Ioc.mp h⟩
  have hX0 : 0 < X := lt_of_lt_of_le (by positivity) hX
  calc
    _ ≤ ∑ p ∈ P, ((fewSet 1 X p 0 1 (Nat.log p X - 1)).card : ℝ) := by
      unfold pool
      exact_mod_cast card_biUnion_le (s := P)
        (t := fun p => fewSet 1 X p 0 1 (Nat.log p X - 1))
    _ ≤ ∑ p ∈ P, 12/5 * (X : ℝ) * ((5/6 : ℝ)^Nat.log p X / p) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hp', h3, hle⟩ := facts p hp
      have hr := Nat.le_log_of_pow_le hp'.one_lt ((Nat.pow_le_pow_left hle _).trans hX)
      rw [← mul_div_assoc]
      exact pair_bound 1 X p 0 hp' h3 (by simp) le_rfl _ (by omega)
        (Nat.pow_log_le_self p hX0.ne')
    _ ≤ 12/5 * (X : ℝ) * (48/5 * (100/99) * (5/6 : ℝ)^d) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (prime_sum X Q d P facts hQ hX hd) (by positivity)
    _ ≤ _ := by
      have h : (0:ℝ) ≤ (5/6 : ℝ)^d * X := by positivity
      linarith

end SmallDigit396

open SmallDigit396 Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R4_H2_R2_H2_R1.H1 := by
  intro k M D hM
  let C : ℝ := (D+1 : ℝ) * (k+1) * 24 * M
  have hm : 0 < M := by omega
  have hc : 0 < C := by unfold C; positivity
  obtain ⟨b, hb⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hc) (by norm_num : (5/6:ℝ) < 1)
  let d := max b 27
  have hd : 27 ≤ d := le_max_right _ _
  have hsmall : C * (5/6 : ℝ)^d ≤ 1 := by
    rw [mul_comm, ← le_div_iff₀ hc]
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left b 27)).trans hb.le
  obtain ⟨N, hN⟩ := threshold (2*d+1)
  refine ⟨N, fun T ht => ?_⟩
  obtain ⟨hQ, hX⟩ := hN T ht
  let A := pool (M*T) (Nat.log 2 T)
  let S := fun i => (range T).filter (fun t => M*(t+1)-1-i ∈ A)
  refine ⟨(range (k+1)).biUnion S, ?_, ?_⟩
  · have hs : ∀ i ∈ range (k+1), (S i).card ≤ A.card := by
      intro i hi
      have := mem_range.mp hi
      apply card_le_card_of_injOn (fun t => M*(t+1)-1-i) (fun _ ht => (mem_filter.mp ht).2)
      intro a _ b _ hab
      simp only [Nat.mul_succ] at hab
      exact Nat.eq_of_mul_eq_mul_left hm (by omega)
    have hsize : ((range (k+1)).biUnion S).card ≤ (k+1)*A.card := by
      refine card_biUnion_le.trans ((sum_le_sum hs).trans_eq ?_)
      rw [sum_const, card_range, smul_eq_mul]
    have ha := pool_card (M*T) _ d hQ (hX.trans (Nat.le_mul_of_pos_left T hm)) hd
    apply (Nat.mul_le_mul_left D hsize).trans
    suffices (D:ℝ)*(((k:ℝ)+1)*(A.card:ℝ)) ≤ T by exact_mod_cast this
    push_cast at ha
    calc
      _ ≤ ((D:ℝ)+1)*(((k:ℝ)+1)*(24 * (5/6:ℝ)^d * (M*T:ℝ))) := by
        gcongr
        · linarith
      _ = C * (5/6:ℝ)^d * T := by unfold C; ring
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg (α := ℝ) T)
  · intro t ht' i hi p q hp h2 hlog he hlow
    refine mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), mem_filter.mpr ⟨mem_range.mpr ht', ?_⟩⟩
    rw [show M*(t+1)-1-i = p*q by omega]
    apply mem_biUnion.mpr
    refine ⟨p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨h2, hlog⟩, hp⟩, mem_filter.mpr ⟨?_, ?_⟩⟩
    · have : M*(t+1) ≤ M*T := Nat.mul_le_mul_left M ht'
      exact mem_range.mpr (by omega)
    · simp only [one_mul, Nat.add_sub_cancel, Nat.sub_zero, pow_one, Nat.mul_div_cancel_left _ hp.pos]
      refine ⟨dvd_mul_right _ _, ?_⟩
      have he' : upper p q (Nat.log p (M*T)-1) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro j hj
        exact (hlow j).not_gt (mem_filter.mp hj).2
      simp [he']
