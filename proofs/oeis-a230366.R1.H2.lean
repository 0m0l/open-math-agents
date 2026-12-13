import OMAReductions.R_oeis_a230366_R1
import Mathlib

/-!
# H2 for oeis-a230366: a(3^(2j+1)) is an explicit square

Paper proof: see `.oma/proof_h2_366.md`. Structure:

1. `sum_range_mul`: div-mod reindexing `range (M*C) ≃ range M × range C`.
2. `sq_mod_self_sub`: `(n - k)^2 % n = k^2 % n` for `k ≤ n`.
3. `sym`: for odd `n`, `2 * a n = ∑ x ∈ range n, x^2 % n`.
4. `T_eval`: unit-square sum `∑_{u ∈ [1,3^k), 3∤u} u^2 % 3^k = 3^(k-1) * (3^k - 1)`
   by induction (Hensel-style 3-fold lift; the inner cross-term sum over
   `t ∈ {0,1,2}` is 3 for every unit `y`, by a 6-case mod-3 check).
5. `S_strata`: stratify `range (3^K)` by `v₃(x) = s`, sum via `T_eval`.
6. Geometric evaluation at `K = 2j+1` (division-free), then assemble.
-/

namespace OMA.A230366H2

/-- Div-mod reindexing of a range sum. -/
theorem sum_range_mul (M C : ℕ) (hM : 0 < M) (f : ℕ → ℕ) :
    ∑ x ∈ Finset.range (M * C), f x
      = ∑ y ∈ Finset.range M, ∑ t ∈ Finset.range C, f (y + M * t) := by
  symm
  rw [← Finset.sum_product (s := Finset.range M) (t := Finset.range C)
    (f := fun p : ℕ × ℕ => f (p.1 + M * p.2))]
  refine Finset.sum_bij (fun (p : ℕ × ℕ) _ => p.1 + M * p.2) ?_ ?_ ?_ ?_
  · rintro ⟨y, t⟩ hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    rw [Finset.mem_range]
    show y + M * t < M * C
    have : y + M * t < M * (t + 1) := by
      rw [Nat.mul_succ]; omega
    calc y + M * t < M * (t + 1) := this
      _ ≤ M * C := Nat.mul_le_mul_left M (by omega)
  · rintro ⟨y₁, t₁⟩ hp₁ ⟨y₂, t₂⟩ hp₂ h
    simp only [Finset.mem_product, Finset.mem_range] at hp₁ hp₂
    simp only [Prod.mk.injEq] at h ⊢
    have e1 : (y₁ + M * t₁) % M = y₁ := by
      rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hp₁.1
    have e2 : (y₂ + M * t₂) % M = y₂ := by
      rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hp₂.1
    have d1 : (y₁ + M * t₁) / M = t₁ := by
      rw [add_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt hp₁.1, add_zero]
    have d2 : (y₂ + M * t₂) / M = t₂ := by
      rw [add_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt hp₂.1, add_zero]
    refine ⟨?_, ?_⟩
    · rw [← e1, ← e2, h]
    · rw [← d1, ← d2, h]
  · rintro x hx
    simp only [Finset.mem_range] at hx
    exact ⟨(x % M, x / M), by
      simp only [Finset.mem_product, Finset.mem_range]
      refine ⟨Nat.mod_lt _ hM, ?_⟩
      have h2 : M * (x / M) < M * C := by
        have h0 := Nat.mod_lt x hM
        have hdecomp := Nat.mod_add_div x M
        omega
      exact Nat.lt_of_mul_lt_mul_left h2, by
        show x % M + M * (x / M) = x
        exact Nat.mod_add_div x M⟩
  · rintro ⟨y, t⟩ hp
    rfl

/-- `Icc 1 q` sums reindex to `range q`. -/
theorem sum_Icc_one_eq_range (q : ℕ) (f : ℕ → ℕ) :
    ∑ k ∈ Finset.Icc 1 q, f k = ∑ i ∈ Finset.range q, f (i + 1) := by
  induction q with
  | zero =>
    rw [Finset.Icc_eq_empty_of_lt Nat.one_pos, Finset.range_zero, Finset.sum_empty,
      Finset.sum_empty]
  | succ q ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le q)) f, ih, Finset.sum_range_succ]

/-- Squares are symmetric around `n/2`. -/
theorem sq_mod_self_sub (n k : ℕ) (hk : k ≤ n) : (n - k) ^ 2 % n = k ^ 2 % n := by
  have h2 : ((n : ℤ) - (k : ℤ)) ^ 2 ≡ ((k : ℤ)) ^ 2 [ZMOD ((n : ℤ))] := by
    have hm : ((n : ℤ) - (k : ℤ)) ≡ -((k : ℤ)) [ZMOD ((n : ℤ))] :=
      Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩
    simpa [neg_sq] using hm.pow 2
  have h4 : (((n - k) ^ 2 : ℕ) : ℤ) ≡ ((k ^ 2 : ℕ) : ℤ) [ZMOD ((n : ℤ))] := by
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hk]
    exact h2
  rwa [Int.natCast_modEq_iff] at h4

/-- SYM: for odd `n` the full residue sum is twice the half sum. -/
theorem sym {n : ℕ} (hn : Odd n) :
    2 * OMA.S_oeis_a230366.a n = ∑ x ∈ Finset.range n, x ^ 2 % n := by
  obtain ⟨q, rfl⟩ := hn
  set f : ℕ → ℕ := fun x => x ^ 2 % (2 * q + 1) with hf
  have hq2 : (2 * q + 1) / 2 = q := by omega
  have haIcc : OMA.S_oeis_a230366.a (2 * q + 1) = ∑ k ∈ Finset.Icc 1 q, f k := by
    show ∑ k ∈ Finset.Icc 1 ((2 * q + 1) / 2), k ^ 2 % (2 * q + 1) = _
    rw [hq2]
  have hf0 : f 0 = 0 := by simp [hf]
  -- peel 0 and split the range
  have hsplit : ∑ x ∈ Finset.range (2 * q + 1), f x
      = (∑ i ∈ Finset.range q, f (i + 1) + ∑ i ∈ Finset.range q, f (q + i + 1)) + f 0 := by
    have h3 : 2 * q = q + q := by ring
    rw [Finset.sum_range_succ', h3, Finset.sum_range_add]
  -- second chunk equals the first via `i ↦ q - 1 - i` and the mod symmetry
  have hsecond : ∑ i ∈ Finset.range q, f (q + i + 1) = ∑ i ∈ Finset.range q, f (i + 1) := by
    have hstep : ∑ i ∈ Finset.range q, f (q + i + 1) = ∑ i ∈ Finset.range q, f (q - i) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Finset.mem_range] at hi
      have hsymm : ((2 * q + 1) - (q + i + 1)) = q - i := by omega
      have hle : q + i + 1 ≤ 2 * q + 1 := by omega
      have := sq_mod_self_sub (2 * q + 1) (q + i + 1) hle
      rw [hsymm] at this
      exact this.symm
    rw [hstep]
    have hform : ∀ i ∈ Finset.range q, q - i = (q - 1 - i) + 1 := by
      intro i hi
      simp only [Finset.mem_range] at hi
      omega
    rw [Finset.sum_congr rfl (fun i hi => by rw [hform i hi])]
    exact Finset.sum_range_reflect (fun j => f (j + 1)) q
  -- first chunk is `a`
  have hfirst : ∑ i ∈ Finset.range q, f (i + 1) = OMA.S_oeis_a230366.a (2 * q + 1) := by
    rw [haIcc, sum_Icc_one_eq_range]
  rw [hsplit, hf0, hsecond, hfirst]
  ring

/-- Units modulo `3^k` in the interval `[1, 3^k)`. -/
def R3 (k : ℕ) : Finset ℕ :=
  (Finset.Ico 1 (3 ^ k)).filter (fun x => ¬ 3 ∣ x)

/-- Summand for the lifted square, as a function on pairs. -/
def hfn (k : ℕ) (p : ℕ × ℕ) : ℕ := (p.1 + 3 ^ k * p.2) ^ 2 % 3 ^ (k + 1)

lemma hfn_apply (k y t : ℕ) : hfn k (y, t) = (y + 3 ^ k * t) ^ 2 % 3 ^ (k + 1) := rfl

/-- The cross-term sum over the three Hensel lifts is constantly 3 for units. -/
lemma cross3 (q y : ℕ) (hy : ¬ 3 ∣ y) :
    ∑ t ∈ Finset.range 3, (q + 2 * y * t) % 3 = 3 := by
  have hy' : y % 3 = 1 ∨ y % 3 = 2 := by
    have hne : y % 3 ≠ 0 := fun h0 => hy (Nat.dvd_iff_mod_eq_zero.mpr h0)
    have hlt : y % 3 < 3 := Nat.mod_lt _ (by norm_num)
    omega
  have hq3 : q % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have hm : ∀ t : ℕ, (q + 2 * y * t) % 3 = (q % 3 + 2 * (y % 3) * t) % 3 := by
    intro t
    have h1 : q ≡ q % 3 [MOD 3] := (Nat.mod_modEq q 3).symm
    have h2 : 2 * y * t ≡ 2 * (y % 3) * t [MOD 3] :=
      (((Nat.ModEq.refl (2 : ℕ)).mul (Nat.mod_modEq y 3)).mul (Nat.ModEq.refl t)).symm
    exact h1.add h2
  rw [Finset.sum_congr rfl (fun t _ => hm t)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rcases hy' with hy1 | hy2
  · rw [hy1]
    omega
  · rw [hy2]
    omega

/-- There are `2 * 3^(k-1)` units in `[1, 3^k)`. -/
lemma card_R3 (k : ℕ) (hk : 1 ≤ k) :
    (R3 k).card = 2 * (3 : ℕ) ^ (k - 1) := by
  have hpow : (3 : ℕ) ^ k = 3 * 3 ^ (k - 1) := by
    conv_lhs => rw [show k = k - 1 + 1 from by omega, pow_succ']
  have hApos : 0 < (3 : ℕ) ^ (k - 1) := pow_pos (by norm_num) _
  have hIco : (Finset.Ico 1 (3 ^ k)).card = 3 ^ k - 1 := by
    rw [Nat.card_Ico]
  have hmult : ((Finset.Ico 1 (3 ^ k)).filter fun x => 3 ∣ x).card = 3 ^ (k - 1) - 1 := by
    have hbij : ((Finset.Ico 1 (3 ^ k)).filter fun x => 3 ∣ x).card
        = (Finset.Ico 1 (3 ^ (k - 1))).card := by
      apply Finset.card_bij (fun y _ => y / 3)
      · intro y hy
        rw [Finset.mem_filter, Finset.mem_Ico] at hy
        obtain ⟨⟨hy1, hy2⟩, ⟨m, rfl⟩⟩ := hy
        show 3 * m / 3 ∈ Finset.Ico 1 (3 ^ (k - 1))
        rw [Finset.mem_Ico, Nat.mul_div_cancel_left m (by norm_num : 0 < 3)]
        refine ⟨by omega, ?_⟩
        rw [hpow] at hy2
        exact Nat.lt_of_mul_lt_mul_left hy2
      · intro y₁ hy₁ y₂ hy₂ heq
        have heq2 : y₁ / 3 = y₂ / 3 := heq
        rw [Finset.mem_filter] at hy₁ hy₂
        have e1 : y₁ = 3 * (y₁ / 3) := (Nat.mul_div_cancel' hy₁.2).symm
        have e2 : y₂ = 3 * (y₂ / 3) := (Nat.mul_div_cancel' hy₂.2).symm
        rw [e1, e2, heq2]
      · intro z hz
        rw [Finset.mem_Ico] at hz
        refine ⟨3 * z, ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_Ico]
          refine ⟨⟨by omega, ?_⟩, dvd_mul_right 3 z⟩
          rw [hpow]
          exact mul_lt_mul_of_pos_left hz.2 (by norm_num : (0:ℕ) < 3)
        · show 3 * z / 3 = z
          exact Nat.mul_div_cancel_left z (by norm_num : 0 < 3)
    rw [hbij, Nat.card_Ico]
  have hsplit : ((Finset.Ico 1 (3 ^ k)).filter fun x => 3 ∣ x).card + (R3 k).card
      = (Finset.Ico 1 (3 ^ k)).card := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.Ico 1 (3 ^ k))
      (p := fun x => 3 ∣ x)
    rwa [show ((Finset.Ico 1 (3 ^ k)).filter fun x => ¬ 3 ∣ x) = R3 k from rfl] at h
  omega

/-- The Hensel lift step: squares of `y + 3^k * t` modulo `3^(k+1)`. -/
lemma hterm (k y t : ℕ) (hk : 1 ≤ k) (_hy : y < 3 ^ k) :
    (y + 3 ^ k * t) ^ 2 % 3 ^ (k + 1) =
      (y ^ 2 % 3 ^ k) + 3 ^ k * ((y ^ 2 / 3 ^ k + 2 * y * t) % 3) := by
  have h3k : 0 < (3 : ℕ) ^ k := pow_pos (by norm_num) _
  have hnorm : (3 : ℕ) ^ (k + 1) = 3 ^ k * 3 := by rw [pow_succ, Nat.mul_comm]
  set E := y ^ 2 / 3 ^ k + 2 * y * t with hEdef
  have hsq : (y + 3 ^ k * t) ^ 2 % 3 ^ (k + 1)
      = (y ^ 2 + 2 * y * 3 ^ k * t) % 3 ^ (k + 1) := by
    have hbig : (3:ℕ) ^ (k + 1) ∣ (3 ^ k * t) ^ 2 := by
      have h1 : (3:ℕ) ^ (k + 1) ∣ 3 ^ (2 * k) := pow_dvd_pow 3 (by omega)
      have h2 : (3 ^ k * t) ^ 2 = 3 ^ (2 * k) * t ^ 2 := by
        rw [mul_pow, ← pow_mul, Nat.mul_comm k 2]
      rw [h2]
      exact dvd_mul_of_dvd_left h1 _
    have hz : (3 ^ k * t) ^ 2 % 3 ^ (k + 1) = 0 := Nat.dvd_iff_mod_eq_zero.mp hbig
    have hmeq : (y + 3 ^ k * t) ^ 2 ≡ y ^ 2 + 2 * y * 3 ^ k * t [MOD 3 ^ (k + 1)] := by
      have hexp : (y + 3 ^ k * t) ^ 2 = (y ^ 2 + 2 * y * 3 ^ k * t) + (3 ^ k * t) ^ 2 := by ring
      rw [hexp]
      have hzm : (3 ^ k * t) ^ 2 ≡ 0 [MOD 3 ^ (k + 1)] := by
        show (3 ^ k * t) ^ 2 % 3 ^ (k + 1) = 0 % 3 ^ (k + 1)
        rw [hz, Nat.zero_mod]
      conv_rhs => rw [← add_zero (y ^ 2 + 2 * y * 3 ^ k * t)]
      exact Nat.ModEq.add_left _ hzm
    exact hmeq
  rw [hsq, hnorm]
  have hqr : y ^ 2 = 3 ^ k * (y ^ 2 / 3 ^ k) + y ^ 2 % 3 ^ k := by
    have h := Nat.div_add_mod (y ^ 2) (3 ^ k)
    simpa [Nat.mul_comm] using h.symm
  have hsplit : y ^ 2 + 2 * y * 3 ^ k * t = 3 ^ k * E + y ^ 2 % 3 ^ k := by
    rw [hEdef]
    linear_combination hqr
  rw [hsplit]
  have hE : 3 ^ k * E = (3 ^ k * 3) * (E / 3) + 3 ^ k * (E % 3) := by
    have h := Nat.div_add_mod E 3
    conv_lhs => rw [← h]
    ring
  rw [hE, add_assoc]
  have hB : 3 ^ k * (E % 3) + y ^ 2 % 3 ^ k < 3 ^ k * 3 := by
    have hE3 : E % 3 ≤ 2 := by
      have hml := Nat.mod_lt E (by norm_num : (0:ℕ) < 3)
      omega
    have hle : 3 ^ k * (E % 3) ≤ 3 ^ k * 2 := Nat.mul_le_mul_left _ hE3
    have hrlt : y ^ 2 % 3 ^ k < 3 ^ k := Nat.mod_lt _ h3k
    have hA2 : 3 ^ k * 2 + 3 ^ k = 3 ^ k * 3 := by ring
    omega
  conv_lhs => rw [Nat.add_comm ((3 ^ k * 3) * (E / 3)) (3 ^ k * (E % 3) + y ^ 2 % 3 ^ k)]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hB]
  exact Nat.add_comm _ _

/-- The unit-square sum. -/
theorem T_eval (k : ℕ) (hk : 1 ≤ k) :
    ∑ u ∈ R3 k, u ^ 2 % 3 ^ k = 3 ^ (k - 1) * (3 ^ k - 1) := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h1 : R3 1 = {1, 2} := by decide
    rw [h1, Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2)]
    norm_num
  | succ k hk ih =>
    have h3k : 0 < (3 : ℕ) ^ k := pow_pos (by norm_num) _
    have hpow : (3 : ℕ) ^ k = 3 * 3 ^ (k - 1) := by
      conv_lhs => rw [show k = k - 1 + 1 from by omega, pow_succ']
    have hpow1 : (3 : ℕ) ^ (k + 1) = 3 ^ k * 3 := by rw [pow_succ, Nat.mul_comm]
    have hbij :
        ∑ x ∈ R3 (k + 1), x ^ 2 % 3 ^ (k + 1)
          = ∑ p ∈ R3 k ×ˢ Finset.range 3, hfn k p := by
      apply Finset.sum_bij (fun x _ => (x % 3 ^ k, x / 3 ^ k))
      · intro x hx
        simp only [R3, Finset.mem_filter, Finset.mem_Ico] at hx
        obtain ⟨⟨hx1, hxlt1⟩, hx3⟩ := hx
        rw [Finset.mem_product]
        constructor
        · simp only [R3, Finset.mem_filter, Finset.mem_Ico]
          have hne0 : x % 3 ^ k ≠ 0 := by
            intro h0
            apply hx3
            exact dvd_trans ⟨3 ^ (k - 1), hpow⟩ (Nat.dvd_iff_mod_eq_zero.mpr h0)
          refine ⟨⟨by omega, Nat.mod_lt _ h3k⟩, ?_⟩
          intro hdiv
          apply hx3
          have h2 : 3 ∣ 3 ^ k * (x / 3 ^ k) := dvd_mul_of_dvd_left ⟨3 ^ (k - 1), hpow⟩ _
          have h3 := Nat.dvd_add hdiv h2
          rwa [Nat.mod_add_div] at h3
        · rw [Finset.mem_range]
          have hxb : x < 3 ^ k * 3 := by rw [hpow1] at hxlt1; exact hxlt1
          have h1 := Nat.mod_add_div x (3 ^ k)
          have h2 : 3 ^ k * (x / 3 ^ k) < 3 ^ k * 3 := by omega
          exact Nat.lt_of_mul_lt_mul_left h2
      · intro x₁ hx₁ x₂ hx₂ heq
        have heq2 : (x₁ % 3 ^ k, x₁ / 3 ^ k) = (x₂ % 3 ^ k, x₂ / 3 ^ k) := heq
        rw [Prod.mk.injEq] at heq2
        obtain ⟨hmod, hdiv⟩ := heq2
        have h1 := Nat.mod_add_div x₁ (3 ^ k)
        have h2 := Nat.mod_add_div x₂ (3 ^ k)
        rw [← h1, ← h2, hmod, hdiv]
      · rintro ⟨y, t⟩ hp
        simp only [Finset.mem_product, Finset.mem_range] at hp
        simp only [R3, Finset.mem_filter, Finset.mem_Ico] at hp
        obtain ⟨⟨⟨hy1, hylt⟩, hynd⟩, ht⟩ := hp
        refine ⟨y + 3 ^ k * t, ?_, ?_⟩
        · simp only [R3, Finset.mem_filter, Finset.mem_Ico]
          refine ⟨⟨by omega, ?_⟩, ?_⟩
          · rw [hpow1]
            have hW : 3 ^ k * t ≤ 3 ^ k * 2 := Nat.mul_le_mul_left _ (by omega)
            have hA2 : 3 ^ k * 2 + 3 ^ k = 3 ^ k * 3 := by ring
            omega
          · intro hdiv
            apply hynd
            have h3kt : 3 ∣ 3 ^ k * t := dvd_mul_of_dvd_left ⟨3 ^ (k - 1), hpow⟩ t
            have hsum : 3 ∣ y + 3 ^ k * t := hdiv
            have h : 3 ∣ (y + 3 ^ k * t) - 3 ^ k * t := Nat.dvd_sub hsum h3kt
            simpa [Nat.add_sub_cancel] using h
        · have e1 : (y + 3 ^ k * t) % 3 ^ k = y := by
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hylt]
          have e2 : (y + 3 ^ k * t) / 3 ^ k = t := by
            rw [add_comm, Nat.mul_add_div h3k, Nat.div_eq_of_lt hylt, add_zero]
          show ((y + 3 ^ k * t) % 3 ^ k, (y + 3 ^ k * t) / 3 ^ k) = (y, t)
          rw [e1, e2]
      · intro x hx
        rw [hfn_apply, Nat.mod_add_div x (3 ^ k)]
    calc ∑ x ∈ R3 (k + 1), x ^ 2 % 3 ^ (k + 1)
        = ∑ y ∈ R3 k, ∑ t ∈ Finset.range 3, hfn k (y, t) := by
          rw [hbij, Finset.sum_product]
      _ = ∑ y ∈ R3 k, (3 * (y ^ 2 % 3 ^ k) + 3 ^ k * 3) := by
          apply Finset.sum_congr rfl
          intro y hy
          simp only [R3, Finset.mem_filter, Finset.mem_Ico] at hy
          have hylt : y < 3 ^ k := hy.1.2
          have hynd : ¬ 3 ∣ y := hy.2
          rw [Finset.sum_congr rfl (fun t _ => (hfn_apply k y t).trans (hterm k y t hk hylt))]
          rw [Finset.sum_add_distrib]
          congr 1
          · rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
          · rw [← Finset.mul_sum, cross3 (y ^ 2 / 3 ^ k) y hynd]
      _ = 3 * (∑ y ∈ R3 k, y ^ 2 % 3 ^ k) + (R3 k).card * (3 ^ k * 3) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul]
      _ = 3 ^ ((k + 1) - 1) * (3 ^ (k + 1) - 1) := by
          rw [ih, card_R3 k hk]
          have key : (3:ℕ) ^ (k - 1) * 3 = 3 ^ k := by
            rw [Nat.mul_comm, ← pow_succ']
            congr 1
            omega
          calc 3 * (3 ^ (k - 1) * (3 ^ k - 1)) + (2 * 3 ^ (k - 1)) * (3 ^ k * 3)
              = (3 ^ (k - 1) * 3) * (3 ^ k - 1) + (2 * (3 ^ (k - 1) * 3)) * 3 ^ k := by ring
            _ = 3 ^ k * (3 ^ k - 1) + (2 * 3 ^ k) * 3 ^ k := by rw [key]
            _ = 3 ^ k * ((3 ^ k - 1) + 2 * 3 ^ k) := by ring
            _ = 3 ^ k * (3 ^ (k + 1) - 1) := by
              congr 1
              rw [hpow1]
              omega

/-- Fibers of the reduction `u ↦ u % 3^k` on units: each unit mod `3^k` has
exactly `3^s` lifts to a unit mod `3^(k+s)`, so sums over `R3 (k+s)` of a
`% 3^k`-periodic function are `3^s` times the sum over `R3 k`. -/
lemma R3_sum_mod (s k : ℕ) (hk : 1 ≤ k) (g : ℕ → ℕ) (hg : ∀ u, g u = g (u % 3 ^ k)) :
    ∑ u ∈ R3 (k + s), g u = 3 ^ s * ∑ u ∈ R3 k, g u := by
  have h3k : 0 < 3 ^ k := pow_pos (by norm_num) _
  have h3s : 0 < 3 ^ s := pow_pos (by norm_num) _
  have hpow : (3 : ℕ) ^ (k + s) = 3 ^ k * 3 ^ s := by rw [pow_add]
  have h3dvd : 3 ∣ 3 ^ k := by
    have hkk : k = (k - 1) + 1 := by omega
    rw [hkk, pow_succ']
    exact dvd_mul_right _ _
  have hbij : ∑ u ∈ R3 (k + s), g u
      = ∑ p ∈ R3 k ×ˢ Finset.range (3 ^ s), g p.1 := by
    refine Finset.sum_bij (fun u _ => (u % 3 ^ k, u / 3 ^ k)) ?_ ?_ ?_ ?_
    · intro u hu
      simp only [R3, Finset.mem_filter, Finset.mem_Ico] at hu
      obtain ⟨⟨hu1, hult⟩, hu3⟩ := hu
      rw [Finset.mem_product, Finset.mem_range]
      constructor
      · simp only [R3, Finset.mem_filter, Finset.mem_Ico]
        refine ⟨⟨?_, Nat.mod_lt _ h3k⟩, ?_⟩
        · by_contra hc
          push_neg at hc
          have h0 : u % 3 ^ k = 0 := by omega
          exact hu3 (dvd_trans h3dvd (Nat.dvd_of_mod_eq_zero h0))
        · intro hd
          apply hu3
          have hd2 : 3 ∣ 3 ^ k * (u / 3 ^ k) := dvd_mul_of_dvd_left h3dvd _
          have h3 := Nat.dvd_add hd hd2
          rwa [Nat.mod_add_div] at h3
      · have hlt : u < 3 ^ k * 3 ^ s := by rw [← hpow]; exact hult
        by_contra hc
        push_neg at hc
        have hle : 3 ^ k * 3 ^ s ≤ 3 ^ k * (u / 3 ^ k) := Nat.mul_le_mul_left _ hc
        have hBA : 3 ^ k ≤ 3 ^ k * 3 ^ s := Nat.le_mul_of_pos_right _ h3s
        have hdecomp := Nat.mod_add_div u (3 ^ k)
        have hmod := Nat.mod_lt u h3k
        omega
    · intro u₁ _ u₂ _ h
      have h2 : (u₁ % 3 ^ k, u₁ / 3 ^ k) = (u₂ % 3 ^ k, u₂ / 3 ^ k) := h
      rw [Prod.mk.injEq] at h2
      have d1 := Nat.mod_add_div u₁ (3 ^ k)
      have d2 := Nat.mod_add_div u₂ (3 ^ k)
      rw [h2.1, h2.2] at d1
      omega
    · rintro ⟨u0, t⟩ hp
      simp only [Finset.mem_product, Finset.mem_range] at hp
      obtain ⟨hp0, ht⟩ := hp
      simp only [R3, Finset.mem_filter, Finset.mem_Ico] at hp0
      obtain ⟨⟨hu01, hu0lt⟩, hu03⟩ := hp0
      refine ⟨u0 + 3 ^ k * t, ?_, ?_⟩
      · simp only [R3, Finset.mem_filter, Finset.mem_Ico]
        refine ⟨⟨by omega, ?_⟩, ?_⟩
        · rw [hpow]
          have h1 : u0 + 3 ^ k * t < 3 ^ k * (t + 1) := by
            rw [Nat.mul_succ]
            omega
          calc u0 + 3 ^ k * t < 3 ^ k * (t + 1) := h1
            _ ≤ 3 ^ k * 3 ^ s := Nat.mul_le_mul_left _ (by omega)
        · have h30 : 3 ^ k * t % 3 = 0 :=
            Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left h3dvd t)
          have hmod : (u0 + 3 ^ k * t) % 3 = u0 % 3 := by
            calc (u0 + 3 ^ k * t) % 3
                = (u0 % 3 + (3 ^ k * t) % 3) % 3 := Nat.add_mod _ _ _
              _ = u0 % 3 := by rw [h30, add_zero, Nat.mod_mod]
          rw [Nat.dvd_iff_mod_eq_zero, hmod, ← Nat.dvd_iff_mod_eq_zero]
          exact hu03
      · show ((u0 + 3 ^ k * t) % 3 ^ k, (u0 + 3 ^ k * t) / 3 ^ k) = (u0, t)
        have e1 : (u0 + 3 ^ k * t) % 3 ^ k = u0 := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu0lt]
        have e2 : (u0 + 3 ^ k * t) / 3 ^ k = t := by
          rw [add_comm, Nat.mul_add_div h3k, Nat.div_eq_of_lt hu0lt, add_zero]
        rw [e1, e2]
    · intro u _
      exact hg u
  rw [hbij, Finset.sum_product]
  simp_rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [← Finset.mul_sum]

/-- Residue sum over a fixed 3-adic valuation stratum. -/
lemma strata_term (K s : ℕ) (hs : 2 * s < K) :
    ∑ u ∈ R3 (K - s), (3 ^ s * u) ^ 2 % 3 ^ K
      = 3 ^ (K + s - 1) * (3 ^ (K - 2 * s) - 1) := by
  have hk1 : 1 ≤ K - 2 * s := by omega
  have hpow_split : (3 : ℕ) ^ K = 3 ^ (2 * s) * 3 ^ (K - 2 * s) := by
    rw [← pow_add]
    congr 1
    omega
  have hmod_pull : ∀ u ∈ R3 (K - s),
      (3 ^ s * u) ^ 2 % 3 ^ K = 3 ^ (2 * s) * (u ^ 2 % 3 ^ (K - 2 * s)) := by
    intro u _
    have hpow2 : (3 ^ s * u) ^ 2 = 3 ^ (2 * s) * u ^ 2 := by
      have h1 : (3 ^ s) ^ 2 = 3 ^ (2 * s) := by
        rw [← pow_mul]
        congr 1
        omega
      rw [mul_pow, h1]
    rw [hpow2, hpow_split, Nat.mul_mod_mul_left]
  have hstrat : ∑ u ∈ R3 (K - s), u ^ 2 % 3 ^ (K - 2 * s)
      = 3 ^ s * (3 ^ (K - 2 * s - 1) * (3 ^ (K - 2 * s) - 1)) := by
    have hKseq : K - s = (K - 2 * s) + s := by omega
    rw [hKseq, R3_sum_mod s (K - 2 * s) hk1 _ (fun u => Nat.pow_mod u 2 (3 ^ (K - 2 * s)))]
    congr 1
    exact T_eval (K - 2 * s) hk1
  rw [Finset.sum_congr rfl (fun u hu => hmod_pull u hu), ← Finset.mul_sum, hstrat]
  have hmerge : (3 : ℕ) ^ (2 * s) * 3 ^ s * 3 ^ (K - 2 * s - 1) = 3 ^ (K + s - 1) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  calc 3 ^ (2 * s) * (3 ^ s * (3 ^ (K - 2 * s - 1) * (3 ^ (K - 2 * s) - 1)))
      = (3 ^ (2 * s) * 3 ^ s * 3 ^ (K - 2 * s - 1)) * (3 ^ (K - 2 * s) - 1) := by ring
    _ = 3 ^ (K + s - 1) * (3 ^ (K - 2 * s) - 1) := by rw [hmerge]

/-- Full residue sum over `range (3^K)` for odd/even valuation strata. -/
lemma S_strata (K : ℕ) (hK : 1 ≤ K) :
    ∑ x ∈ Finset.range (3 ^ K), x ^ 2 % 3 ^ K
      = ∑ s ∈ Finset.range (K / 2 + 1), 3 ^ (K + s - 1) * (3 ^ (K - 2 * s) - 1) := by
  classical
  let A : Finset ℕ := Finset.range (3 ^ K)
  let C : ℕ → Finset ℕ := fun s => (R3 (K - s)).image (fun u => 3 ^ s * u)
  have h3K : 0 < 3 ^ K := pow_pos (by norm_num) _
  -- nonzero residues decompose uniquely as `x = 3^s * u` with `u` a 3-adic unit
  have hdisj : ((Finset.range K : Finset ℕ) : Set ℕ).PairwiseDisjoint C := by
    intro s₁ _ s₂ _ hsne
    refine Finset.disjoint_left.mpr ?_
    intro x hx1 hx2
    simp only [C, Finset.mem_image] at hx1 hx2
    rcases hx1 with ⟨u1, hu1, h1x⟩
    rcases hx2 with ⟨u2, hu2, h2x⟩
    simp only [R3, Finset.mem_filter, Finset.mem_Ico] at hu1 hu2
    rcases lt_or_gt_of_ne hsne with hlt | hgt
    · have hpow : 3 ^ s₁ * u1 = 3 ^ s₂ * u2 := by
        have e1 : 3 ^ s₁ * u1 = x := h1x
        have e2 : 3 ^ s₂ * u2 = x := h2x
        rw [e1, e2]
      have hdvd : 3 ^ (s₁ + 1) ∣ 3 ^ s₁ * u1 := by
        have hd : 3 ^ (s₁ + 1) ∣ 3 ^ s₂ := pow_dvd_pow 3 (by omega)
        rw [hpow]
        exact dvd_mul_of_dvd_left hd u2
      have h3u1 : 3 ∣ u1 := by
        rcases hdvd with ⟨m, hm⟩
        refine ⟨m, ?_⟩
        have hm' : 3 ^ s₁ * u1 = 3 ^ s₁ * (3 * m) := by
          calc 3 ^ s₁ * u1 = 3 ^ (s₁ + 1) * m := hm
            _ = 3 ^ s₁ * (3 * m) := by
              rw [pow_succ']
              ring
        exact Nat.mul_left_cancel (pow_pos (by norm_num) _) hm'
      exact hu1.2 h3u1
    · have hpow : 3 ^ s₂ * u2 = 3 ^ s₁ * u1 := by
        have e1 : 3 ^ s₂ * u2 = x := h2x
        have e2 : 3 ^ s₁ * u1 = x := h1x
        rw [e1, e2]
      have hdvd : 3 ^ (s₂ + 1) ∣ 3 ^ s₂ * u2 := by
        have hd : 3 ^ (s₂ + 1) ∣ 3 ^ s₁ := pow_dvd_pow 3 (by omega)
        rw [hpow]
        exact dvd_mul_of_dvd_left hd u1
      have h3u2 : 3 ∣ u2 := by
        rcases hdvd with ⟨m, hm⟩
        refine ⟨m, ?_⟩
        have hm' : 3 ^ s₂ * u2 = 3 ^ s₂ * (3 * m) := by
          calc 3 ^ s₂ * u2 = 3 ^ (s₂ + 1) * m := hm
            _ = 3 ^ s₂ * (3 * m) := by
              rw [pow_succ']
              ring
        exact Nat.mul_left_cancel (pow_pos (by norm_num) _) hm'
      exact hu2.2 h3u2
  have hmem : ∀ x ∈ A, x ≠ 0 → ∃ s ∈ Finset.range K, x ∈ C s := by
    intro x hx hx0
    have hxlt : x < 3 ^ K := by simpa [A] using hx
    obtain ⟨s, u, hu3, hxx⟩ := Nat.exists_eq_pow_mul_and_not_dvd hx0 3 (by norm_num)
    have h3s_le : 3 ^ s ≤ x := Nat.le_of_dvd (Nat.pos_of_ne_zero hx0) ⟨u, hxx⟩
    have hsK : s < K := by
      have h : 3 ^ s < 3 ^ K := lt_of_le_of_lt h3s_le hxlt
      exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp h
    have hu1 : 1 ≤ u := by
      rcases Nat.eq_zero_or_pos u with h | h
      · exfalso
        apply hx0
        rw [hxx, h, mul_zero]
      · exact h
    have hu_lt : u < 3 ^ (K - s) := by
      have hpow : 3 ^ K = 3 ^ s * 3 ^ (K - s) := by
        rw [← pow_add]
        congr 1
        omega
      have hxlt2 : x < 3 ^ s * 3 ^ (K - s) := by
        rwa [hpow] at hxlt
      rw [hxx] at hxlt2
      exact Nat.lt_of_mul_lt_mul_left hxlt2
    refine ⟨s, by rwa [Finset.mem_range], ?_⟩
    simp only [C, Finset.mem_image]
    refine ⟨u, ?_, ?_⟩
    · simp only [R3, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨hu1, hu_lt⟩, hu3⟩
    · exact hxx.symm
  have h0not : 0 ∉ (Finset.range K).biUnion C := by
    simp only [Finset.mem_biUnion]
    rintro ⟨s, hs, hxs⟩
    simp only [C, Finset.mem_image] at hxs
    rcases hxs with ⟨u, hu, hux⟩
    simp only [R3, Finset.mem_filter, Finset.mem_Ico] at hu
    have hux' : 3 ^ s * u = 0 := hux
    have hpos : 0 < 3 ^ s * u := Nat.mul_pos (pow_pos (by norm_num) _) hu.1.1
    rw [hux'] at hpos
    exact (Nat.lt_irrefl 0) hpos
  have hAeq : A = insert 0 ((Finset.range K).biUnion C) := by
    apply Finset.ext
    intro x
    constructor
    · intro hx
      by_cases hx0 : x = 0
      · simp [hx0]
      · rcases hmem x hx hx0 with ⟨s, hs, hxs⟩
        simp only [Finset.mem_insert, Finset.mem_biUnion]
        exact Or.inr ⟨s, hs, hxs⟩
    · intro hx
      simp only [Finset.mem_insert, Finset.mem_biUnion] at hx
      rcases hx with rfl | ⟨s, hs, hxs⟩
      · simp only [A, Finset.mem_range]
        exact h3K
      · simp only [C, Finset.mem_image] at hxs
        rcases hxs with ⟨u, hu, rfl⟩
        simp only [R3, Finset.mem_filter, Finset.mem_Ico] at hu
        have hsle : s ≤ K := by
          rw [Finset.mem_range] at hs
          omega
        have hpow : 3 ^ K = 3 ^ s * 3 ^ (K - s) := by
          rw [← pow_add]
          congr 1
          omega
        simp only [A, Finset.mem_range]
        show 3 ^ s * u < 3 ^ K
        rw [hpow]
        exact Nat.mul_lt_mul_of_pos_left hu.1.2 (pow_pos (by norm_num) _)
  have hcover :
      ∑ x ∈ A, x ^ 2 % 3 ^ K = ∑ s ∈ Finset.range K, ∑ y ∈ C s, y ^ 2 % 3 ^ K := by
    rw [hAeq, Finset.sum_insert h0not, Finset.sum_biUnion hdisj]
    have hz : (0 : ℕ) ^ 2 % 3 ^ K = 0 := by simp
    rw [hz, zero_add]
  show ∑ x ∈ A, x ^ 2 % 3 ^ K
      = ∑ s ∈ Finset.range (K / 2 + 1), 3 ^ (K + s - 1) * (3 ^ (K - 2 * s) - 1)
  rw [hcover]
  -- strata with `K/2 < s < K` contribute `0` on both sides
  have hzeroLHS : ∀ s ∈ Finset.Ico (K / 2 + 1) K, ∑ y ∈ C s, y ^ 2 % 3 ^ K = 0 := by
    intro s hs
    rw [Finset.mem_Ico] at hs
    have h2s : K ≤ 2 * s := by omega
    apply Finset.sum_eq_zero
    intro y hy
    simp only [C, Finset.mem_image] at hy
    rcases hy with ⟨u, _, hux⟩
    have hux' : 3 ^ s * u = y := hux
    rw [← hux']
    have hdiv : 3 ^ K ∣ (3 ^ s * u) ^ 2 := by
      have h1 : 3 ^ K ∣ 3 ^ (2 * s) := pow_dvd_pow 3 h2s
      have h2e : (3 ^ s * u) ^ 2 = 3 ^ (2 * s) * u ^ 2 := by
        have hs2e : (3 ^ s) ^ 2 = 3 ^ (2 * s) := by
          rw [← pow_mul]
          congr 1
          omega
        rw [mul_pow, hs2e]
      rw [h2e]
      exact dvd_mul_of_dvd_left h1 _
    exact Nat.dvd_iff_mod_eq_zero.mp hdiv
  have hboth : ∀ F : ℕ → ℕ, (∀ s ∈ Finset.Ico (K / 2 + 1) K, F s = 0) →
      ∑ s ∈ Finset.range K, F s = ∑ s ∈ Finset.range (K / 2 + 1), F s := by
    intro F hF
    have hunion : Finset.range K = Finset.range (K / 2 + 1) ∪ Finset.Ico (K / 2 + 1) K := by
      ext x
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      constructor
      · intro hx
        by_cases h : x < K / 2 + 1
        · exact Or.inl h
        · exact Or.inr ⟨by omega, hx⟩
      · intro h
        rcases h with h | h
        · omega
        · omega
    have hdj : Disjoint (Finset.range (K / 2 + 1)) (Finset.Ico (K / 2 + 1) K) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_range] at hx1
      rw [Finset.mem_Ico] at hx2
      omega
    rw [hunion, Finset.sum_union hdj, Finset.sum_eq_zero hF, add_zero]
  rw [hboth _ hzeroLHS]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.mem_range] at hs
  have hs2K : 2 * s ≤ K := by omega
  show ∑ y ∈ C s, y ^ 2 % 3 ^ K = 3 ^ (K + s - 1) * (3 ^ (K - 2 * s) - 1)
  rcases eq_or_lt_of_le hs2K with hseq | hss
  · -- `2 * s = K`: every term is divisible by `3 ^ K`, and the formula vanishes
    have hKs : K = 2 * s := by omega
    have hall0 : ∀ y ∈ C s, y ^ 2 % 3 ^ K = 0 := by
      intro y hy
      simp only [C, Finset.mem_image] at hy
      rcases hy with ⟨u, _, hux⟩
      have hux' : 3 ^ s * u = y := hux
      rw [← hux', hKs]
      have hdiv : 3 ^ (2 * s) ∣ (3 ^ s * u) ^ 2 := by
        have hs2e : (3 ^ s) ^ 2 = 3 ^ (2 * s) := by
          rw [← pow_mul]
          congr 1
          omega
        refine ⟨u ^ 2, ?_⟩
        rw [mul_pow, hs2e]
      exact Nat.dvd_iff_mod_eq_zero.mp hdiv
    have hform0 : 3 ^ (K + s - 1) * (3 ^ (K - 2 * s) - 1) = 0 := by
      have h1 : K - 2 * s = 0 := by omega
      rw [h1, pow_zero]
      simp
    rw [hform0]
    exact Finset.sum_eq_zero hall0
  · -- `2 * s < K`: the image sum rewrites to the stratum term
    have hinj : Set.InjOn (fun u => 3 ^ s * u) (R3 (K - s)) :=
      fun u₁ _ u₂ _ h => Nat.mul_left_cancel (pow_pos (by norm_num) _) h
    show ∑ y ∈ (R3 (K - s)).image (fun u => 3 ^ s * u), y ^ 2 % 3 ^ K
      = 3 ^ (K + s - 1) * (3 ^ (K - 2 * s) - 1)
    rw [Finset.sum_image hinj]
    exact strata_term K s hss

/-- Division-free geometric identity for powers of three. -/
lemma two_mul_sum_powers_three (n : ℕ) :
    2 * (∑ i ∈ Finset.range n, (3 : ℕ) ^ i) = 3 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring_nf
      omega

/-- Closed form of the odd-indexed stratum sum. -/
lemma odd_strata_closed (j : ℕ) :
    ∑ s ∈ Finset.range (j + 1), 3 ^ (2 * j + s) * (3 ^ (2 * (j - s) + 1) - 1)
      = 2 * (3 ^ j * (3 ^ (j + 1) - 1) / 2) ^ 2 := by
  have hrew :
      ∑ s ∈ Finset.range (j + 1), 3 ^ (2 * j + s) * (3 ^ (2 * (j - s) + 1) - 1)
        = ∑ s ∈ Finset.range (j + 1), (3 ^ (4 * j + 1 - s) - 3 ^ (2 * j + s)) := by
    apply Finset.sum_congr rfl
    intro s hs
    have hsle : s ≤ j := by simpa using Finset.mem_range.mp hs
    have h1 : (3 : ℕ) ^ (2 * j + s) * (3 ^ (2 * (j - s) + 1) - 1)
        = 3 ^ (2 * j + s) * 3 ^ (2 * (j - s) + 1) - 3 ^ (2 * j + s) := by
      rw [Nat.mul_sub, mul_one]
    rw [h1, ← pow_add]
    congr 2
    omega
  rw [hrew]
  have hle : ∀ s ∈ Finset.range (j + 1), 3 ^ (2 * j + s) ≤ 3 ^ (4 * j + 1 - s) := by
    intro s hs
    have hsle : s ≤ j := by simpa using Finset.mem_range.mp hs
    apply Nat.pow_le_pow_right (by norm_num)
    omega
  have hsplit :
      ∑ s ∈ Finset.range (j + 1), (3 ^ (4 * j + 1 - s) - 3 ^ (2 * j + s))
        = ∑ s ∈ Finset.range (j + 1), 3 ^ (4 * j + 1 - s)
            - ∑ s ∈ Finset.range (j + 1), 3 ^ (2 * j + s) := by
    apply Nat.eq_sub_of_add_eq
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s hs
    exact Nat.sub_add_cancel (hle s hs)
  rw [hsplit]
  have hrefl :
      ∑ s ∈ Finset.range (j + 1), 3 ^ (4 * j + 1 - s)
        = ∑ t ∈ Finset.range (j + 1), 3 ^ (3 * j + 1 + t) := by
    rw [← Finset.sum_range_reflect (fun s => 3 ^ (4 * j + 1 - s)) (j + 1)]
    apply Finset.sum_congr rfl
    intro s hs
    have hsle : s ≤ j := by simpa using Finset.mem_range.mp hs
    show 3 ^ (4 * j + 1 - (j + 1 - 1 - s)) = 3 ^ (3 * j + 1 + s)
    congr 1
    omega
  have hfac1 :
      ∑ t ∈ Finset.range (j + 1), 3 ^ (3 * j + 1 + t)
        = 3 ^ (3 * j + 1) * ∑ t ∈ Finset.range (j + 1), 3 ^ t := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [← pow_add]
  have hfac2 :
      ∑ s ∈ Finset.range (j + 1), 3 ^ (2 * j + s)
        = 3 ^ (2 * j) * ∑ s ∈ Finset.range (j + 1), 3 ^ s := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [← pow_add]
  rw [hrefl, hfac1, hfac2, ← Nat.sub_mul]
  have hodd3 : Odd (3 : ℕ) := by decide
  have hodd : Odd (3 ^ (j + 1)) := hodd3.pow
  have heven : Even (3 ^ (j + 1) - 1) := by
    obtain ⟨w, hw⟩ := hodd
    exact ⟨w, by omega⟩
  obtain ⟨m, hm⟩ := heven
  have hG : ∑ t ∈ Finset.range (j + 1), 3 ^ t = m := by
    have h2 := two_mul_sum_powers_three (j + 1)
    omega
  rw [hG]
  have h3j1 : 3 ^ (j + 1) = 2 * m + 1 := by
    have hpos : 0 < 3 ^ (j + 1) := pow_pos (by norm_num) _
    omega
  have hdiv : 3 ^ j * (3 ^ (j + 1) - 1) / 2 = 3 ^ j * m := by
    have h1 : 3 ^ j * (3 ^ (j + 1) - 1) = 2 * (3 ^ j * m) := by
      rw [hm]
      ring
    rw [h1]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  rw [hdiv]
  have hpow3 : (3 : ℕ) ^ (3 * j + 1) = 3 ^ (2 * j) * 3 ^ (j + 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow3, h3j1, pow_two]
  have h2j : (3 : ℕ) ^ (2 * j) = 3 ^ j * 3 ^ j := by
    rw [← pow_add]
    congr 1
    omega
  rw [h2j]
  have hexp : ∀ A m : ℕ, (A * (2 * m + 1) - A) * m = 2 * A * m * m := by
    intro A m
    have h1 : A * (2 * m + 1) - A = 2 * A * m := by
      have h2 : A * (2 * m + 1) = 2 * A * m + A := by ring
      rw [h2]
      exact Nat.add_sub_cancel _ _
    rw [h1]
  rw [hexp]
  ring

theorem h2_final (j : ℕ) :
    OMA.S_oeis_a230366.a (3 ^ (2 * j + 1)) = (3 ^ j * (3 ^ (j + 1) - 1) / 2) ^ 2 := by
  have hodd3 : Odd (3 : ℕ) := by decide
  have hodd : Odd (3 ^ (2 * j + 1)) := hodd3.pow
  have hs : 2 * OMA.S_oeis_a230366.a (3 ^ (2 * j + 1))
      = ∑ x ∈ Finset.range (3 ^ (2 * j + 1)), x ^ 2 % 3 ^ (2 * j + 1) := by
    exact sym (n := 3 ^ (2 * j + 1)) hodd
  have hstrata := S_strata (2 * j + 1) (by omega)
  have hform :
      ∑ x ∈ Finset.range (3 ^ (2 * j + 1)), x ^ 2 % 3 ^ (2 * j + 1)
        = 2 * (3 ^ j * (3 ^ (j + 1) - 1) / 2) ^ 2 := by
    rw [hstrata]
    have hhalf : (2 * j + 1) / 2 = j := by omega
    rw [hhalf]
    have hsum_rewrite :
        ∑ s ∈ Finset.range (j + 1), 3 ^ (2 * j + 1 + s - 1) * (3 ^ (2 * j + 1 - 2 * s) - 1)
          = ∑ s ∈ Finset.range (j + 1), 3 ^ (2 * j + s) * (3 ^ (2 * (j - s) + 1) - 1) := by
      apply Finset.sum_congr rfl
      intro s hs
      have hsle : s ≤ j := by simpa using Finset.mem_range.mp hs
      have h1 : 2 * j + 1 + s - 1 = 2 * j + s := by omega
      have h3 : 2 * j + 1 - 2 * s = 2 * (j - s) + 1 := by omega
      rw [h1, h3]
    rw [hsum_rewrite]
    exact odd_strata_closed j
  have hdiv2 :
      2 * OMA.S_oeis_a230366.a (3 ^ (2 * j + 1))
        = 2 * (3 ^ j * (3 ^ (j + 1) - 1) / 2) ^ 2 := by
    calc
      2 * OMA.S_oeis_a230366.a (3 ^ (2 * j + 1))
          = ∑ x ∈ Finset.range (3 ^ (2 * j + 1)), x ^ 2 % 3 ^ (2 * j + 1) := hs
      _ = 2 * (3 ^ j * (3 ^ (j + 1) - 1) / 2) ^ 2 := hform
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) hdiv2

end OMA.A230366H2

/-- H2 (3-power evaluation), proved in the `OMA.A230366H2` namespace above. -/
theorem OMA.solution : OMA.R_oeis_a230366_R1.H2 :=
  OMA.A230366H2.h2_final
