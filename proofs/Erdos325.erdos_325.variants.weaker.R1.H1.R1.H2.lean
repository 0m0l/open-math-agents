import OMAReductions.R_Erdos325_erdos_325_variants_weaker_R1_H1_R1
import Mathlib

-- Shared-coordinate collisions: nine position pairs, B common values, and the divisor bound for a^k + b^k = c^k + d^k

namespace OMA.P_E325Shared

open Finset

/-! ### The divisor bound `d(m) ≤ K m^ε` -/

theorem one_add_le_exp (c : ℝ) (hc : 0 < c) (e : ℕ) :
    (e : ℝ) + 1 ≤ (1 + 1 / c) * Real.exp (e * c) := by
  have h1 : (1 : ℝ) + e * c ≤ Real.exp (e * c) := by
    have := Real.add_one_le_exp (e * c); linarith
  have hc' : 0 < 1 / c := by positivity
  have hec : 0 ≤ (e : ℝ) * c := by positivity
  have h2 : (1 + 1 / c) * (1 + e * c) = 1 + e * c + 1 / c + e := by
    field_simp
    ring
  calc (e : ℝ) + 1 ≤ (1 + 1 / c) * (1 + e * c) := by rw [h2]; linarith
    _ ≤ (1 + 1 / c) * Real.exp (e * c) := by gcongr

theorem per_prime (ε : ℝ) (hε : 0 < ε) (p : ℕ) (hp : 2 ≤ p) (e : ℕ) :
    (e : ℝ) + 1 ≤ (if p < ⌈(2 : ℝ) ^ (1 / ε)⌉₊ then 1 + 1 / (ε * Real.log 2) else 1) *
      ((p : ℝ) ^ e) ^ ε := by
  have hp0 : (0 : ℝ) ≤ p := by positivity
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  rw [← Real.rpow_pow_comm hp0]
  split_ifs with h
  · have hl : 0 < ε * Real.log 2 := mul_pos hε (Real.log_pos (by norm_num))
    have h2 : Real.exp (e * (ε * Real.log 2)) ≤ ((p : ℝ) ^ ε) ^ e := by
      rw [Real.exp_nat_mul]
      apply pow_le_pow_left₀ (Real.exp_pos _).le
      rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact Real.rpow_le_rpow (by norm_num) hp2 hε.le
    calc (e : ℝ) + 1 ≤ (1 + 1 / (ε * Real.log 2)) * Real.exp (e * (ε * Real.log 2)) :=
          one_add_le_exp _ hl e
      _ ≤ _ := by gcongr
  · push_neg at h
    have hP : (2 : ℝ) ^ (1 / ε) ≤ p := (Nat.le_ceil _).trans (by exact_mod_cast h)
    have h2 : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
      calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one]
        _ ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) hP hε.le
    have h3 : (e : ℝ) + 1 ≤ 2 ^ e := by
      have := e.lt_two_pow_self
      exact_mod_cast this
    rw [one_mul]
    exact h3.trans (pow_le_pow_left₀ (by norm_num) h2 e)

theorem div_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ m : ℕ, m ≠ 0 → (m.divisors.card : ℝ) ≤ K * (m : ℝ) ^ ε := by
  have hl : 0 < ε * Real.log 2 := mul_pos hε (Real.log_pos (by norm_num))
  have hK0 : (1 : ℝ) ≤ 1 + 1 / (ε * Real.log 2) := by
    have : 0 < 1 / (ε * Real.log 2) := by positivity
    linarith
  refine ⟨(1 + 1 / (ε * Real.log 2)) ^ ⌈(2 : ℝ) ^ (1 / ε)⌉₊, one_le_pow₀ hK0, fun m hm => ?_⟩
  have hm' : (m : ℝ) = ∏ p ∈ m.primeFactors, ((p : ℝ) ^ (m.factorization p)) := by
    have := Nat.factorization_prod_pow_eq_self hm
    rw [Nat.prod_factorization_eq_prod_primeFactors] at this
    conv_lhs => rw [← this]
    push_cast
    rfl
  rw [Nat.card_divisors hm, hm', ← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
  push_cast
  calc ∏ p ∈ m.primeFactors, ((m.factorization p : ℝ) + 1)
      ≤ ∏ p ∈ m.primeFactors, ((if p < ⌈(2 : ℝ) ^ (1 / ε)⌉₊ then 1 + 1 / (ε * Real.log 2)
          else 1) * ((p : ℝ) ^ (m.factorization p)) ^ ε) := by
        refine prod_le_prod (fun p _ => by positivity) (fun p hp => ?_)
        exact per_prime ε hε p (Nat.prime_of_mem_primeFactors hp).two_le _
    _ = (∏ p ∈ m.primeFactors, (if p < ⌈(2 : ℝ) ^ (1 / ε)⌉₊ then 1 + 1 / (ε * Real.log 2)
          else 1)) * ∏ p ∈ m.primeFactors, ((p : ℝ) ^ (m.factorization p)) ^ ε :=
        prod_mul_distrib
    _ ≤ (1 + 1 / (ε * Real.log 2)) ^ ⌈(2 : ℝ) ^ (1 / ε)⌉₊ *
          ∏ p ∈ m.primeFactors, ((p : ℝ) ^ (m.factorization p)) ^ ε := by
        gcongr
        rw [prod_ite, prod_const, prod_const_one, mul_one]
        apply pow_le_pow_right₀ hK0
        calc (m.primeFactors.filter (· < ⌈(2 : ℝ) ^ (1 / ε)⌉₊)).card
            ≤ (range ⌈(2 : ℝ) ^ (1 / ε)⌉₊).card :=
              card_le_card (fun p hp => mem_range.mpr (mem_filter.mp hp).2)
          _ = ⌈(2 : ℝ) ^ (1 / ε)⌉₊ := card_range _

/-! ### Solutions of `a^k + b^k = c^k + d^k` -/

theorem gap_strict (k t : ℕ) (hk : 2 ≤ k) (ht : 1 ≤ t) {x y : ℕ} (hxy : x < y) :
    (x + t) ^ k - x ^ k < (y + t) ^ k - y ^ k := by
  have hR : ∀ z : ℕ, (z + t) ^ k =
      (∑ j ∈ range k, z ^ j * t ^ (k - j) * k.choose j) + z ^ k := by
    intro z
    rw [add_pow, sum_range_succ]
    simp
  rw [hR x, hR y, Nat.add_sub_cancel, Nat.add_sub_cancel]
  have hxy' := hxy.le
  apply sum_lt_sum
  · intro j _
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hxy' j))
  · refine ⟨1, mem_range.mpr (by omega), ?_⟩
    rw [pow_one, pow_one, Nat.choose_one_right]
    have h1 : 0 < t ^ (k - 1) := pow_pos (by omega) _
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hxy h1) (by omega)

/-- pairs `(b, d)` in the box with `a^k + b^k = c^k + d^k` -/
def T (k B a c : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 B ×ˢ Icc 1 B).filter (fun q => a ^ k + q.1 ^ k = c ^ k + q.2 ^ k)

/-- quadruples `((a, c), (b, d))` in the box with `a^k + b^k = c^k + d^k` -/
def Sol (k B : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((Icc 1 B ×ˢ Icc 1 B) ×ˢ (Icc 1 B ×ˢ Icc 1 B)).filter
    (fun z => z.1.1 ^ k + z.2.1 ^ k = z.1.2 ^ k + z.2.2 ^ k)

theorem T_lt (k B a c : ℕ) (hk : 2 ≤ k) (hca : c < a) :
    (T k B a c).card ≤ (a ^ k - c ^ k).divisors.card := by
  have hk0 : k ≠ 0 := by omega
  have hpow : c ^ k < a ^ k := Nat.pow_lt_pow_left hca hk0
  have hord : ∀ q ∈ T k B a c, q.1 < q.2 ∧ a ^ k + q.1 ^ k = c ^ k + q.2 ^ k := by
    intro q hq
    rw [T, mem_filter] at hq
    refine ⟨?_, hq.2⟩
    by_contra hcon
    push_neg at hcon
    have := Nat.pow_le_pow_left hcon k
    have := hq.2
    omega
  apply card_le_card_of_injOn (fun q => q.2 - q.1)
  · intro q hq
    obtain ⟨hlt, he⟩ := hord q (mem_coe.mp hq)
    rw [mem_coe, Nat.mem_divisors]
    refine ⟨?_, by omega⟩
    have h1 : q.2 ^ k - q.1 ^ k = a ^ k - c ^ k := by omega
    rw [← h1]
    exact Nat.sub_dvd_pow_sub_pow q.2 q.1 k
  · intro q hq q' hq' heq
    obtain ⟨hlt, he⟩ := hord q (mem_coe.mp hq)
    obtain ⟨hlt', he'⟩ := hord q' (mem_coe.mp hq')
    simp only at heq
    have hs1 : 1 ≤ q.2 - q.1 := by omega
    have e1 : q.2 = q.1 + (q.2 - q.1) := by omega
    have e2 : q'.2 = q'.1 + (q.2 - q.1) := by omega
    have r1 : (q.1 + (q.2 - q.1)) ^ k - q.1 ^ k = a ^ k - c ^ k := by rw [← e1]; omega
    have r2 : (q'.1 + (q.2 - q.1)) ^ k - q'.1 ^ k = a ^ k - c ^ k := by rw [← e2]; omega
    have hx : q.1 = q'.1 := by
      rcases lt_trichotomy q.1 q'.1 with h | h | h
      · have := gap_strict k (q.2 - q.1) hk hs1 h; omega
      · exact h
      · have := gap_strict k (q.2 - q.1) hk hs1 h; omega
    exact Prod.ext hx (by omega)

theorem T_swap (k B a c : ℕ) : (T k B a c).card ≤ (T k B c a).card := by
  apply card_le_card_of_injOn Prod.swap
  · intro q hq
    rw [mem_coe, T, mem_filter] at hq ⊢
    refine ⟨mem_product.mpr ⟨(mem_product.mp hq.1).2, (mem_product.mp hq.1).1⟩, ?_⟩
    simp only [Prod.fst_swap, Prod.snd_swap]
    omega
  · exact Prod.swap_injective.injOn

theorem T_diag (k B a : ℕ) (hk : k ≠ 0) : (T k B a a).card ≤ B := by
  calc (T k B a a).card ≤ (Icc 1 B).card := by
        apply card_le_card_of_injOn (fun q => q.1)
        · intro q hq
          rw [mem_coe, T, mem_filter, mem_product] at hq
          exact hq.1.1
        · intro q hq q' hq' h
          rw [mem_coe, T, mem_filter] at hq hq'
          have e1 : q.2 = q.1 := Nat.pow_left_injective hk (show q.2 ^ k = q.1 ^ k by omega)
          have e2 : q'.2 = q'.1 := Nat.pow_left_injective hk (show q'.2 ^ k = q'.1 ^ k by omega)
          simp only at h
          exact Prod.ext h (by rw [e1, e2, h])
    _ = B := by simp

theorem T_bound (k B : ℕ) (hk : 2 ≤ k) (K ε : ℝ) (hK0 : 0 ≤ K) (hε : 0 ≤ ε)
    (hK : ∀ m : ℕ, m ≠ 0 → (m.divisors.card : ℝ) ≤ K * (m : ℝ) ^ ε)
    (a c : ℕ) (ha : a ≤ B) (hc : c ≤ B) :
    ((T k B a c).card : ℝ) ≤ (if a = c then (B : ℝ) else 0) + K * ((B : ℝ) ^ k) ^ ε := by
  have hk0 : k ≠ 0 := by omega
  have hX : 0 ≤ K * ((B : ℝ) ^ k) ^ ε := by positivity
  have key : ∀ x y : ℕ, y < x → x ≤ B →
      ((x ^ k - y ^ k).divisors.card : ℝ) ≤ K * ((B : ℝ) ^ k) ^ ε := by
    intro x y hyx hx
    have hpos : x ^ k - y ^ k ≠ 0 := by
      have := Nat.pow_lt_pow_left hyx hk0
      omega
    refine (hK _ hpos).trans ?_
    have hle : x ^ k - y ^ k ≤ B ^ k := (Nat.sub_le _ _).trans (Nat.pow_le_pow_left hx k)
    have hle' : ((x ^ k - y ^ k : ℕ) : ℝ) ≤ (B : ℝ) ^ k := by exact_mod_cast hle
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hle' hε) hK0
  rcases lt_trichotomy a c with h | h | h
  · rw [if_neg h.ne, zero_add]
    have h1 := (T_swap k B a c).trans (T_lt k B c a hk h)
    have h1' : ((T k B a c).card : ℝ) ≤ ((c ^ k - a ^ k).divisors.card : ℝ) := by
      exact_mod_cast h1
    exact h1'.trans (key c a h hc)
  · subst h
    rw [if_pos rfl]
    have h1 : ((T k B a a).card : ℝ) ≤ B := by exact_mod_cast T_diag k B a hk0
    linarith
  · rw [if_neg h.ne', zero_add]
    have h1' : ((T k B a c).card : ℝ) ≤ ((a ^ k - c ^ k).divisors.card : ℝ) := by
      exact_mod_cast T_lt k B a c hk h
    exact h1'.trans (key a c h ha)

theorem card_filter_prod {α β : Type*} (s : Finset α) (t : Finset β) (P : α × β → Prop)
    [DecidablePred P] :
    ((s ×ˢ t).filter P).card = ∑ x ∈ s, (t.filter (fun y => P (x, y))).card := by
  rw [card_eq_sum_ones, sum_filter, sum_product]
  refine sum_congr rfl fun x _ => ?_
  rw [card_eq_sum_ones, sum_filter]

theorem Sol_card (k B : ℕ) :
    (Sol k B).card = ∑ x ∈ Icc 1 B ×ˢ Icc 1 B, (T k B x.1 x.2).card := by
  unfold Sol T
  rw [card_filter_prod]

theorem Sol_bound (k B : ℕ) (hk : 2 ≤ k) (K ε : ℝ) (hK0 : 0 ≤ K) (hε : 0 ≤ ε)
    (hK : ∀ m : ℕ, m ≠ 0 → (m.divisors.card : ℝ) ≤ K * (m : ℝ) ^ ε) :
    ((Sol k B).card : ℝ) ≤ (B : ℝ) ^ 2 * (1 + K * ((B : ℝ) ^ k) ^ ε) := by
  rw [Sol_card]
  push_cast
  have hdiag : ∑ x ∈ Icc 1 B ×ˢ Icc 1 B, (if x.1 = x.2 then (B : ℝ) else 0) = B * B := by
    rw [sum_product]
    have : ∀ a ∈ Icc 1 B, (∑ c ∈ Icc 1 B, (if a = c then (B : ℝ) else 0)) = B :=
      fun a ha => by rw [sum_ite_eq, if_pos ha]
    rw [sum_congr rfl this, sum_const]
    simp
  have hrest : ∑ _x ∈ Icc 1 B ×ˢ Icc 1 B, K * ((B : ℝ) ^ k) ^ ε =
      B * B * (K * ((B : ℝ) ^ k) ^ ε) := by
    rw [sum_const, card_product]
    simp
  calc ∑ x ∈ Icc 1 B ×ˢ Icc 1 B, ((T k B x.1 x.2).card : ℝ)
      ≤ ∑ x ∈ Icc 1 B ×ˢ Icc 1 B,
          ((if x.1 = x.2 then (B : ℝ) else 0) + K * ((B : ℝ) ^ k) ^ ε) := by
        refine sum_le_sum fun x hx => ?_
        rw [mem_product, mem_Icc, mem_Icc] at hx
        exact T_bound k B hk K ε hK0 hε hK x.1 x.2 hx.1.2 hx.2.2
    _ = B * B + B * B * (K * ((B : ℝ) ^ k) ^ ε) := by rw [sum_add_distrib, hdiag, hrest]
    _ = (B : ℝ) ^ 2 * (1 + K * ((B : ℝ) ^ k) ^ ε) := by ring

/-! ### Positions in a triple -/

/-- coordinate `i` of a triple -/
def pos (i : Fin 3) (t : ℕ × ℕ × ℕ) : ℕ :=
  if i.val = 0 then t.1 else if i.val = 1 then t.2.1 else t.2.2

/-- the two other coordinates -/
def rest (i : Fin 3) (t : ℕ × ℕ × ℕ) : ℕ × ℕ :=
  if i.val = 0 then (t.2.1, t.2.2) else if i.val = 1 then (t.1, t.2.2) else (t.1, t.2.1)

theorem pos_rest_sum (k : ℕ) (i : Fin 3) (t : ℕ × ℕ × ℕ) :
    t.1 ^ k + t.2.1 ^ k + t.2.2 ^ k = pos i t ^ k + (rest i t).1 ^ k + (rest i t).2 ^ k := by
  fin_cases i <;> simp [pos, rest] <;> ring

theorem pos_rest_inj (i : Fin 3) (t u : ℕ × ℕ × ℕ) (h1 : pos i t = pos i u)
    (h2 : rest i t = rest i u) : t = u := by
  fin_cases i <;> simp [pos, rest, Prod.ext_iff] at h1 h2 ⊢ <;> omega

theorem pos_rest_mem (B : ℕ) (i : Fin 3) (t : ℕ × ℕ × ℕ)
    (ht : t ∈ Icc 1 B ×ˢ Icc 1 B ×ˢ Icc 1 B) :
    pos i t ∈ Icc 1 B ∧ (rest i t).1 ∈ Icc 1 B ∧ (rest i t).2 ∈ Icc 1 B := by
  simp only [mem_product, mem_Icc] at ht
  fin_cases i <;> simp [pos, rest, mem_Icc] <;> omega

theorem Eij_card (k B : ℕ) (i j : Fin 3) :
    (((Icc 1 B ×ˢ Icc 1 B ×ˢ Icc 1 B) ×ˢ (Icc 1 B ×ˢ Icc 1 B ×ˢ Icc 1 B)).filter
      (fun p : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
        p.1.1 ^ k + p.1.2.1 ^ k + p.1.2.2 ^ k = p.2.1 ^ k + p.2.2.1 ^ k + p.2.2.2 ^ k ∧
          pos i p.1 = pos j p.2)).card ≤ B * (Sol k B).card := by
  calc _ ≤ (Icc 1 B ×ˢ Sol k B).card := by
        apply card_le_card_of_injOn (fun p => (pos i p.1,
          (((rest i p.1).1, (rest j p.2).1), ((rest i p.1).2, (rest j p.2).2))))
        · intro p hp
          rw [mem_coe, mem_filter, mem_product] at hp
          obtain ⟨⟨h1, h2⟩, he, hij⟩ := hp
          obtain ⟨m1, m2, m3⟩ := pos_rest_mem B i p.1 h1
          obtain ⟨n1, n2, n3⟩ := pos_rest_mem B j p.2 h2
          rw [mem_coe, mem_product]
          refine ⟨m1, ?_⟩
          rw [Sol, mem_filter]
          refine ⟨mem_product.mpr ⟨mem_product.mpr ⟨m2, n2⟩, mem_product.mpr ⟨m3, n3⟩⟩, ?_⟩
          have s1 := pos_rest_sum k i p.1
          have s2 := pos_rest_sum k j p.2
          rw [hij] at s1
          show (rest i p.1).1 ^ k + (rest i p.1).2 ^ k = (rest j p.2).1 ^ k + (rest j p.2).2 ^ k
          omega
        · intro p hp q hq h
          rw [mem_coe, mem_filter] at hp hq
          simp only [Prod.mk.injEq] at h
          obtain ⟨hpos, ⟨ha, hc⟩, hb, hd⟩ := h
          have e1 : p.1 = q.1 := pos_rest_inj i _ _ hpos (Prod.ext ha hb)
          have e2 : p.2 = q.2 :=
            pos_rest_inj j _ _ (by rw [← hp.2.2, ← hq.2.2, hpos]) (Prod.ext hc hd)
          exact Prod.ext e1 e2
    _ = B * (Sol k B).card := by rw [card_product]; simp

/-! ### The estimate -/

theorem h2_core : OMA.R_Erdos325_erdos_325_variants_weaker_R1_H1_R1.H2 := by
  intro δ hδ k hk3 _hk26
  have hk : 2 ≤ k := by omega
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨K, hK1, hK⟩ := div_bound (δ / k) (div_pos hδ hkR)
  have hK0 : 0 ≤ K := by linarith
  refine ⟨9 * (1 + K), by positivity, fun B hB => ?_⟩
  dsimp only
  have hBR : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hBδ : (1 : ℝ) ≤ (B : ℝ) ^ δ := Real.one_le_rpow hBR hδ.le
  have hpow : ((B : ℝ) ^ k) ^ (δ / k) = (B : ℝ) ^ δ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    field_simp
  have hSol := Sol_bound k B hk K (δ / k) hK0 (div_pos hδ hkR).le hK
  rw [hpow] at hSol
  have hcov : (((Icc 1 B ×ˢ Icc 1 B ×ˢ Icc 1 B) ×ˢ (Icc 1 B ×ˢ Icc 1 B ×ˢ Icc 1 B)).filter
        (fun p : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
          p.1.1 ^ k + p.1.2.1 ^ k + p.1.2.2 ^ k = p.2.1 ^ k + p.2.2.1 ^ k + p.2.2.2 ^ k)).filter
        (fun p => ¬ Disjoint ({p.1.1, p.1.2.1, p.1.2.2} : Finset ℕ) {p.2.1, p.2.2.1, p.2.2.2}) ⊆
      (univ : Finset (Fin 3 × Fin 3)).biUnion (fun ij =>
        ((Icc 1 B ×ˢ Icc 1 B ×ˢ Icc 1 B) ×ˢ (Icc 1 B ×ˢ Icc 1 B ×ˢ Icc 1 B)).filter
          (fun p : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
            p.1.1 ^ k + p.1.2.1 ^ k + p.1.2.2 ^ k = p.2.1 ^ k + p.2.2.1 ^ k + p.2.2.2 ^ k ∧
              pos ij.1 p.1 = pos ij.2 p.2)) := by
    intro p hp
    rw [mem_filter, mem_filter] at hp
    obtain ⟨⟨hpS, he⟩, hnd⟩ := hp
    obtain ⟨x, hx1, hx2⟩ := not_disjoint_iff.mp hnd
    have hi : ∃ i : Fin 3, pos i p.1 = x := by
      simp only [mem_insert, mem_singleton] at hx1
      rcases hx1 with h | h | h
      exacts [⟨0, by simp [pos, h]⟩, ⟨1, by simp [pos, h]⟩, ⟨2, by simp [pos, h]⟩]
    have hj : ∃ j : Fin 3, pos j p.2 = x := by
      simp only [mem_insert, mem_singleton] at hx2
      rcases hx2 with h | h | h
      exacts [⟨0, by simp [pos, h]⟩, ⟨1, by simp [pos, h]⟩, ⟨2, by simp [pos, h]⟩]
    obtain ⟨i, hi⟩ := hi
    obtain ⟨j, hj⟩ := hj
    rw [mem_biUnion]
    exact ⟨(i, j), mem_univ _, mem_filter.mpr ⟨hpS, he, hi.trans hj.symm⟩⟩
  have hsum : ∑ ij ∈ (univ : Finset (Fin 3 × Fin 3)),
      (((Icc 1 B ×ˢ Icc 1 B ×ˢ Icc 1 B) ×ˢ (Icc 1 B ×ˢ Icc 1 B ×ˢ Icc 1 B)).filter
          (fun p : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
            p.1.1 ^ k + p.1.2.1 ^ k + p.1.2.2 ^ k = p.2.1 ^ k + p.2.2.1 ^ k + p.2.2.2 ^ k ∧
              pos ij.1 p.1 = pos ij.2 p.2)).card ≤ 9 * (B * (Sol k B).card) := by
    calc _ ≤ ∑ _ij ∈ (univ : Finset (Fin 3 × Fin 3)), B * (Sol k B).card :=
          sum_le_sum fun ij _ => Eij_card k B ij.1 ij.2
      _ = 9 * (B * (Sol k B).card) := by simp
  have key := (card_le_card hcov).trans (card_biUnion_le.trans hsum)
  have hX : 0 ≤ (B : ℝ) ^ 3 := by positivity
  calc _ ≤ ((9 * (B * (Sol k B).card) : ℕ) : ℝ) := by exact_mod_cast key
    _ = 9 * ((B : ℝ) * ((Sol k B).card : ℝ)) := by push_cast; ring
    _ ≤ 9 * ((B : ℝ) * ((B : ℝ) ^ 2 * (1 + K * (B : ℝ) ^ δ))) := by gcongr
    _ = 9 * ((B : ℝ) ^ 3 + K * (B : ℝ) ^ 3 * (B : ℝ) ^ δ) := by ring
    _ ≤ 9 * (1 + K) * (B : ℝ) ^ 3 * (B : ℝ) ^ δ := by
        nlinarith [mul_le_mul_of_nonneg_left hBδ hX]

end OMA.P_E325Shared

theorem OMA.solution : OMA.R_Erdos325_erdos_325_variants_weaker_R1_H1_R1.H2 := OMA.P_E325Shared.h2_core
