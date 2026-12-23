import OMAReductions.R_ErdosMoser_erdos_moser_conjecture_R1
import Mathlib

/-!
# A finite covering approach to the even-exponent Erdős–Moser equation

We follow the helpful-pair idea discussed by Pieter Moree in
*Moser's mathemagical work on the equation 1^k + 2^k + ... + (m-1)^k = m^k*,
section 5. We use a direct half-sum test in place of a regularity test.

For any odd prime p dividing m, write k = p^a t with p not dividing t.
Modulo m p^(a+1) the binomial expansion at a shift by m stops after
the linear term, even when p divides k. Compare the pairings (i,m-i)
and (2i,m-2i) for i from 1 to (m-1)/2, scaling the first sum by 2^k.
The difference forces the sum of i^(k-1) over this half interval to
vanish modulo p. Periodicity reduces this test to the half interval
ending at (p-1)/2. For p not dividing m check nonzero residues directly.

We prove 120 divides k using nine explicit pairs, without either hypothesis.
The least positive integer n not dividing k is therefore a prime power
at least 7. H1 asks for a finite cover for each new prime, H2 for each
higher prime power. A cover uses one period M for n. The tests involve
only finite arithmetic and do not refer to the original unknown m.
Both uniform existence statements remain open. They are sufficient
conditions, with no claim that they are necessary for the conjecture.
-/

namespace OMA.R_ErdosMoser_erdos_moser_conjecture_R1_H2_R3
open Finset

-- Power sums, periodicity and the parity of m, by @rickmanelius.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/33021199f1db067f24da406207907733fb8b0a26/reductions/ErdosMoser.erdos_moser_conjecture.R1.H2.R1.lean#L121 (via LTS Wiki)
lemma powerSum_eq_range (k m : ℕ) (hk : 0 < k) :
    ErdosMoser.powerSum k m = ∑ i ∈ Finset.range m, i ^ k := by
  unfold ErdosMoser.powerSum
  rcases Nat.eq_zero_or_pos m with h0 | hm
  · subst h0
    simp
  · rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hm, zero_pow (by omega), zero_add]

/-- `Σ_{i < p} (i : ZMod p) ^ k = Σ_{x : ZMod p} x ^ k`. -/
lemma sum_range_cast_eq_univ (p k : ℕ) [NeZero p] :
    ∑ i ∈ Finset.range p, ((i : ZMod p) ^ k) = ∑ x : ZMod p, x ^ k := by
  refine Finset.sum_nbij' (fun i : ℕ => (i : ZMod p)) (fun x : ZMod p => x.val) ?_ ?_ ?_ ?_ ?_
  · intro a _
    exact Finset.mem_univ _
  · intro a _
    exact Finset.mem_range.mpr (ZMod.val_lt a)
  · intro a ha
    have ha' : a < p := Finset.mem_range.mp ha
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt ha']
  · intro a _
    exact ZMod.natCast_zmod_val a
  · intro a _
    rfl

/-- Periodicity: `Σ_{i < p t} (i : ZMod p) ^ k = t * Σ_{i < p} (i : ZMod p) ^ k`. -/
lemma sum_range_mul_cast (p k t : ℕ) :
    ∑ i ∈ Finset.range (p * t), ((i : ZMod p) ^ k) =
      t * ∑ i ∈ Finset.range p, ((i : ZMod p) ^ k) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    have hx : ∀ x ∈ Finset.range p, (((p * t + x : ℕ) : ZMod p) ^ k) = ((x : ZMod p) ^ k) := by
      intro x _
      push_cast
      rw [ZMod.natCast_self, zero_mul, zero_add]
    rw [Finset.sum_congr rfl hx]
    push_cast
    ring

/-- Power sums over `ZMod p` (`p` prime, `k > 0`): `-1` if `(p - 1) ∣ k`, else `0`. -/
lemma sum_zmod_pow (p k : ℕ) [Fact p.Prime] (hk : 0 < k) :
    ∑ x : ZMod p, x ^ k = if p - 1 ∣ k then -1 else 0 := by
  classical
  have key := FiniteField.sum_pow_units (ZMod p) k
  rw [ZMod.card] at key
  rw [← key]
  let φ : (ZMod p)ˣ ↪ ZMod p := ⟨fun x ↦ x, Units.val_injective⟩
  have hmap : Finset.univ.map φ = Finset.univ \ {0} := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
      Finset.mem_sdiff, Finset.mem_singleton, φ]
    exact isUnit_iff_ne_zero
  calc ∑ x : ZMod p, x ^ k = ∑ x ∈ Finset.univ \ {(0 : ZMod p)}, x ^ k := by
        rw [← Finset.sum_sdiff ({0} : Finset (ZMod p)).subset_univ, Finset.sum_singleton,
          zero_pow (by omega), add_zero]
    _ = ∑ x : (ZMod p)ˣ, ((x : ZMod p) ^ k) := by
        simp [φ, ← hmap, Finset.univ.sum_map φ]

lemma two_adic_shift (a i k : ℕ) (ha : 1 ≤ a) (hk : Even k) :
    (2 ^ a + i) ^ k ≡ i ^ k [MOD 2 ^ (a + 1)] := by
  obtain ⟨j, rfl⟩ := hk
  have h2 : (2 ^ a + i) ^ 2 ≡ i ^ 2 [MOD 2 ^ (a + 1)] := by
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    have e : (2 ^ (b + 1) + i) ^ 2 = i ^ 2 + 2 ^ (b + 1 + 1) * (2 ^ b + i) := by ring
    rw [e]
    exact Nat.add_mul_mod_self_left _ _ _
  rw [← two_mul, pow_mul, pow_mul]
  exact h2.pow j

/-- `Σ_{i < 2^a} i ^ k ≡ 2 ^ (a - 1) (mod 2 ^ a)` for even `k > 0` and `a ≥ 1`. -/
lemma two_adic_sum (k : ℕ) (hk : Even k) (hk0 : 0 < k) (a : ℕ) (ha : 1 ≤ a) :
    ∑ i ∈ Finset.range (2 ^ a), i ^ k ≡ 2 ^ (a - 1) [MOD 2 ^ a] := by
  induction a, ha using Nat.le_induction with
  | base =>
    have e : ∑ i ∈ Finset.range (2 ^ 1), i ^ k = 1 := by
      simp [Finset.sum_range_succ, zero_pow (by omega : k ≠ 0)]
    rw [e]
    rfl
  | succ a ha ih =>
    have hsplit : ∑ i ∈ Finset.range (2 ^ (a + 1)), i ^ k =
        ∑ i ∈ Finset.range (2 ^ a), i ^ k + ∑ i ∈ Finset.range (2 ^ a), (2 ^ a + i) ^ k := by
      rw [show 2 ^ (a + 1) = 2 ^ a + 2 ^ a by ring, Finset.sum_range_add]
    rw [hsplit, show a + 1 - 1 = a by omega]
    have hshift : ∑ i ∈ Finset.range (2 ^ a), (2 ^ a + i) ^ k ≡
        ∑ i ∈ Finset.range (2 ^ a), i ^ k [MOD 2 ^ (a + 1)] := by
      unfold Nat.ModEq
      rw [Finset.sum_nat_mod, Finset.sum_nat_mod (Finset.range (2 ^ a)) _ (fun i => i ^ k)]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      exact two_adic_shift a i k ha hk
    have h2 := Nat.ModEq.mul_left' 2 ih
    have e1 : 2 * 2 ^ (a - 1) = 2 ^ a := by
      rw [← pow_succ']
      congr 1
      omega
    rw [e1, show 2 * 2 ^ a = 2 ^ (a + 1) by ring] at h2
    calc ∑ i ∈ Finset.range (2 ^ a), i ^ k + ∑ i ∈ Finset.range (2 ^ a), (2 ^ a + i) ^ k
        ≡ ∑ i ∈ Finset.range (2 ^ a), i ^ k + ∑ i ∈ Finset.range (2 ^ a), i ^ k
          [MOD 2 ^ (a + 1)] := Nat.ModEq.add_left _ hshift
      _ = 2 * ∑ i ∈ Finset.range (2 ^ a), i ^ k := by ring
      _ ≡ 2 ^ a [MOD 2 ^ (a + 1)] := h2

/-- `Σ_{i < 2^a t} (i : ZMod 2^a) ^ k = t * 2 ^ (a - 1)` for even `k > 0`, `a ≥ 1`. -/
lemma two_adic_block (k : ℕ) (hk : Even k) (hk0 : 0 < k) (a t : ℕ) (ha : 1 ≤ a) :
    ((∑ i ∈ Finset.range (2 ^ a * t), i ^ k : ℕ) : ZMod (2 ^ a)) =
      (t : ZMod (2 ^ a)) * ((2 ^ (a - 1) : ℕ) : ZMod (2 ^ a)) := by
  rw [Nat.cast_sum]
  simp only [Nat.cast_pow]
  rw [sum_range_mul_cast]
  congr 1
  have h2a := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (two_adic_sum k hk hk0 a ha)
  rw [Nat.cast_sum] at h2a
  simp only [Nat.cast_pow] at h2a ⊢
  exact h2a

/-- A solution with even `k > 0` has `m` odd (2-adic valuation argument). -/
lemma m_odd_of_solution (k m : ℕ) (hk : Even k) (hk0 : 0 < k) (hm : 0 < m)
    (h : ErdosMoser.powerSum k m = m ^ k) : ¬ 2 ∣ m := by
  intro h2m
  obtain ⟨a, t, ht, hmt⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : m ≠ 0) 2 (by norm_num)
  have ha : 1 ≤ a := by
    by_contra ha0
    have a0 : a = 0 := by omega
    rw [a0, pow_zero, one_mul] at hmt
    exact ht (hmt ▸ h2m)
  have hR : ((m ^ k : ℕ) : ZMod (2 ^ a)) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    exact Dvd.dvd.trans ⟨t, hmt⟩ (dvd_pow_self m (by omega))
  have hL : ((ErdosMoser.powerSum k m : ℕ) : ZMod (2 ^ a)) =
      (t : ZMod (2 ^ a)) * ((2 ^ (a - 1) : ℕ) : ZMod (2 ^ a)) := by
    rw [powerSum_eq_range k m hk0, hmt]
    exact two_adic_block k hk hk0 a t ha
  have key : ((t * 2 ^ (a - 1) : ℕ) : ZMod (2 ^ a)) = 0 := by
    rw [Nat.cast_mul, ← hL, h]
    exact hR
  rw [ZMod.natCast_eq_zero_iff] at key
  have e : 2 ^ a = 2 * 2 ^ (a - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [e] at key
  exact ht (Nat.dvd_of_mul_dvd_mul_right (by positivity) key)

lemma count_shift {p b j : ℕ} (hp : 3 ≤ p) (j2 : 2 ≤ j) (hb : p^b ∣ j) :
    b + 2 ≤ j := by
  have h := Nat.le_of_dvd (by omega : 0 < j) hb
  suffices b = 0 ∨ b+2 ≤ p^b by omega
  clear hb h
  induction b with
  | zero => exact Or.inl rfl
  | succ b ih =>
    right
    rw [pow_succ]
    rcases ih with h0 | h1
    · subst b
      simpa using hp
    · nlinarith

lemma higher_term {p m k a j : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hm : p ∣ m) (ha : p^a ∣ k) (hj : 2 ≤ j) :
    m * p^(a+1) ∣ m^j * k.choose j := by
  obtain ⟨b,t,ht,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : j ≠ 0) p hp.ne_one
  have hb := count_shift hp3 hj (show p^b ∣ j from ⟨t, he⟩)
  have hkc : k ∣ j * k.choose j := by
    obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j-1, by omega⟩
    cases k with
    | zero => simp [hi]
    | succ l =>
      rw [hi, mul_comm, ← Nat.add_one_mul_choose_eq]
      exact dvd_mul_right _ _
  have hdiv : p^a ∣ (p^b * k.choose j) * t := by
    rw [mul_right_comm, ← he]
    exact ha.trans hkc
  have ht' : p^a ∣ p^b * k.choose j :=
    ((hp.coprime_iff_not_dvd.mpr ht).pow_left a).dvd_of_dvd_mul_right hdiv
  have hm' : m * p * p^b ∣ m^j := by
    rw [mul_assoc, ← pow_succ']
    exact (mul_dvd_mul_left m (pow_dvd_pow_of_dvd hm (b+1))).trans
      (by rw [← pow_succ']; exact pow_dvd_pow _ (by omega))
  apply Dvd.dvd.trans _ (Nat.mul_dvd_mul_right hm' (k.choose j))
  rw [pow_succ', ← mul_assoc, mul_assoc (m*p)]
  exact mul_dvd_mul_left _ ht'

lemma linear_shift {p m k a : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hm : p ∣ m) (ha : p^a ∣ k) (hk : 2 ≤ k)
    (x : ZMod (m*p^(a+1))) :
    (m + x)^k = x^k + m * k * x^(k-1) := by
  rw [add_pow]
  let f := fun i : ℕ => (m : ZMod (m*p^(a+1)))^i * x^(k-i) * k.choose i
  change ∑ i ∈ range (k+1), f i = _
  rw [← sum_range_add_sum_Ico f (by omega : 2 ≤ k+1)]
  have ht : ∑ i ∈ Ico 2 (k+1), f i = 0 := by
    apply sum_eq_zero
    intro i hi
    have h : ((m^i * k.choose i : ℕ) : ZMod (m*p^(a+1))) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (higher_term hp hp3 hm ha (mem_Ico.mp hi).1)
    push_cast at h
    unfold f
    rw [mul_right_comm, h, zero_mul]
  rw [ht, add_zero, sum_range_succ, sum_range_one]
  simp [f]
  ring

lemma halves (n : ℕ) {A : Type*} [AddCommMonoid A] (f : ℕ → A) :
    ∑ i ∈ range (2*n), f (i+1) =
      ∑ i ∈ range n, (f (i+1) + f (2*n+1-(i+1))) := by
  rw [two_mul, sum_range_add, sum_add_distrib]
  congr 1
  rw [← sum_range_reflect (fun i => f (n+i+1)) n]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  congr 1
  omega

lemma pairs (n : ℕ) {A : Type*} [AddCommMonoid A] (f : ℕ → A) :
    ∑ i ∈ range (2*n), f (i+1) =
      ∑ i ∈ range n, (f (2*(i+1)) + f (2*i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ,
      Nat.mul_succ]
    rw [add_assoc, add_comm (f (2*n+1))]

lemma odds (n : ℕ) {A : Type*} [AddCommMonoid A] (f : ℕ → A) :
    ∑ i ∈ range (2*n), f (i+1) =
      ∑ i ∈ range n, (f (2*(i+1)) + f (2*n+1-2*(i+1))) := by
  rw [pairs, sum_add_distrib, sum_add_distrib]
  congr 1
  rw [← sum_range_reflect (fun i => f (2*i+1)) n]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  congr 1
  omega

lemma scaled_pairs {n k : ℕ} (hk : 0 < k)
    (h : ErdosMoser.powerSum k (2*n+1) = (2*n+1)^k) (N : ℕ) :
    ∑ i ∈ range n,
      ((2 * ((i : ZMod N)+1))^k + ((2*(n : ZMod N)+1) - 2*(i+1))^k) =
    2^k * ∑ i ∈ range n,
      (((i : ZMod N)+1)^k + ((2*(n : ZMod N)+1) - (i+1))^k) -
      (2^k - 1) * (2*(n : ZMod N)+1)^k := by
  rw [powerSum_eq_range k _ hk, sum_range_succ', zero_pow hk.ne', add_zero] at h
  have h₁ := (halves n (fun i => i^k)).symm.trans h
  have h₂ := (odds n (fun i => i^k)).symm.trans h
  have transfer (c : ℕ) (hc : c ≤ 2) :
      ∑ i ∈ range n, (((c : ZMod N) * (i+1))^k + ((2*(n : ZMod N)+1) - c*(i+1))^k) =
        ((∑ i ∈ range n, ((c*(i+1))^k + (2*n+1-c*(i+1))^k) : ℕ) : ZMod N) := by
    rw [Nat.cast_sum]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    have hle : c*(i+1) ≤ 2*n+1 := by nlinarith
    push_cast [Nat.cast_sub hle]
    rfl
  have ht := transfer 2 le_rfl
  have hs := transfer 1 (by decide)
  simp only [one_mul] at hs
  rw [h₁] at hs
  rw [h₂] at ht
  push_cast at hs ht
  simp only [one_mul] at hs
  rw [ht, hs]
  ring

lemma cut_period {p k n b : ℕ} [Fact p.Prime] (hk : 0 < k)
    (hn : ¬ p-1 ∣ k) (hb : n % p = b) :
    ∑ i ∈ range n, (i : ZMod p)^k = ∑ i ∈ range b, (i : ZMod p)^k := by
  have he : p * (n / p) + b = n := by rw [← hb, Nat.div_add_mod]
  conv_lhs => rw [← he]
  rw [sum_range_add, sum_range_mul_cast, sum_range_cast_eq_univ, sum_zmod_pow p k hk,
      if_neg hn, mul_zero, zero_add]
  apply sum_congr rfl
  intro i _
  push_cast
  rw [ZMod.natCast_self, zero_mul, zero_add]

lemma cut_exp {p k r : ℕ} [Fact p.Prime] (hr : 0 < r)
    (he : k % (p-1) = r) (x : ZMod p) : x^k = x^r := by
  have h : (p-1) * (k/(p-1)) + r = k := by rw [← he, Nat.div_add_mod]
  conv_lhs => rw [← h, pow_add, pow_mul]
  by_cases hx : x = 0
  · rw [hx, zero_pow hr.ne', mul_zero]
  rw [ZMod.pow_card_sub_one_eq_one hx, one_pow, one_mul]

lemma nonzero_case {p k r m : ℕ} [Fact p.Prime] (hk : 0 < k)
    (h : ErdosMoser.powerSum k m = m^k) (hr : 0 < r) (he : k % (p-1) = r) :
    (∑ i ∈ range (m%p), i^r) % p = (m%p)^r % p := by
  have hn : ¬ p-1 ∣ k := fun d => hr.ne' (he.symm.trans (Nat.mod_eq_zero_of_dvd d))
  rw [powerSum_eq_range k m hk] at h
  have hz := congrArg (fun t : ℕ => (t : ZMod p)) h
  simp only [Nat.cast_sum, Nat.cast_pow] at hz
  rw [cut_period hk hn (rfl : m%p = _)] at hz
  simp only [cut_exp hr he] at hz
  change _ ≡ _ [MOD p]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_sum, Nat.cast_pow, ZMod.natCast_mod]
  simpa only [Nat.cast_pow] using hz

lemma half_period {p k m r : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (hk : 2 ≤ k) (hr : 2 ≤ r) (he : k % (p-1) = r) (hm : p ∣ m)
    (ho : ¬ 2 ∣ m) (hs : p ∣ ∑ i ∈ range (m/2), (i+1)^(k-1)) :
    (∑ i ∈ range (p/2), (i+1)^(r-1)) % p = 0 := by
  have hpp : p.Prime := Fact.out
  have hop := hpp.odd_of_ne_two (by omega)
  obtain ⟨t,ht⟩ := hm
  have hot : ¬ 2 ∣ t := fun h => ho (ht.symm ▸ dvd_mul_of_dvd_right h p)
  have htp : t = 2*(t/2)+1 := by omega
  obtain ⟨u,hu⟩ := hop
  have hpe : p = 2*(p/2)+1 := by omega
  have hm' : m = 2*(p*(t/2)) + 2*(p/2)+1 := by
    calc m = p*(2*(t/2)+1) := by rw [← htp, ht]
         _ = 2*(p*(t/2)) + p := by ring
         _ = _ := by omega
  have hb : (m/2+1) % p = p/2+1 := by
    rw [show m/2+1 = p/2+1+p*(t/2) by omega, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega)]
  have he' : (k-1) % (p-1) = r-1 := by
    have hq := Nat.div_add_mod k (p-1)
    have hb' := Nat.mod_lt k (by omega : 0 < p-1)
    rw [show k-1 = (r-1)+(p-1)*(k/(p-1)) by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
  have hn : ¬ p-1 ∣ k-1 := fun d => by have := Nat.mod_eq_zero_of_dvd d; omega
  have hz := cut_period (by omega : 0 < k-1) hn hb
  rw [sum_range_succ', sum_range_succ'] at hz
  simp only [Nat.cast_zero, zero_pow (by omega : k-1 ≠ 0), add_zero] at hz
  conv_rhs at hz => simp only [cut_exp (by omega : 0 < r-1) he']
  apply Nat.mod_eq_zero_of_dvd
  rw [← ZMod.natCast_eq_zero_iff]
  rw [← ZMod.natCast_eq_zero_iff] at hs
  simp only [Nat.cast_sum, Nat.cast_pow] at hs ⊢
  exact hz.symm.trans hs

lemma pair_difference {p m k a : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hm : p ∣ m) (ha : p^a ∣ k) (hk : 2 ≤ k) (he : Even k)
    (x : ZMod (m*p^(a+1))) :
    (2*x)^k + (m-2*x)^k - 2^k * (x^k + (m-x)^k) =
      m * k * 2^(k-1) * x^(k-1) := by
  have ho : Odd (k-1) := by
    obtain ⟨t,ht⟩ := he
    exact ⟨t-1, by omega⟩
  rw [sub_eq_add_neg (m : ZMod (m*p^(a+1))) (2*x), sub_eq_add_neg (m : ZMod (m*p^(a+1))) x,
    linear_shift hp hp3 hm ha hk, linear_shift hp hp3 hm ha hk,
    he.neg_pow, he.neg_pow, ho.neg_pow, ho.neg_pow, mul_pow, mul_pow]
  have h2 : (2 : ZMod (m*p^(a+1)))^k = 2^(k-1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  rw [h2]
  ring

lemma half_divides {p k m : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hm : p ∣ m) (hm0 : 0 < m) (ho : ¬ 2 ∣ m)
    (hk : 2 ≤ k) (he : Even k) (h : ErdosMoser.powerSum k m = m^k) :
    p ∣ ∑ i ∈ range (m/2), (i+1)^(k-1) := by
  obtain ⟨a,t,ht,heq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : k ≠ 0) p hp.ne_one
  have ha : p^a ∣ k := ⟨t,heq⟩
  let N := m*p^(a+1)
  have hmz : (m : ZMod N)^k = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    simpa [N] using higher_term hp hp3 hm ha hk
  have hpair :
      ∑ i ∈ range (m/2), ((2 * ((i : ZMod N)+1))^k + (m - 2*(i+1))^k) =
      2^k * ∑ i ∈ range (m/2), (((i : ZMod N)+1)^k + (m - (i+1))^k) := by
    have hm' : 2*(m/2)+1 = m := by omega
    have h' : ErdosMoser.powerSum k (2*(m/2)+1) = (2*(m/2)+1)^k := by rw [hm']; exact h
    have e := scaled_pairs (by omega : 0 < k) h' N
    have ec : 2*((m/2 : ℕ) : ZMod N)+1 = m := by exact_mod_cast congrArg (Nat.cast (R := ZMod N)) hm'
    rw [ec, hmz, mul_zero, sub_zero] at e
    exact e
  have hz : ((m*k*2^(k-1)*(∑ i ∈ range (m/2), (i+1)^(k-1)) : ℕ) : ZMod N) = 0 := by
    push_cast
    rw [mul_sum]
    conv_lhs =>
      arg 2
      ext i
      rw [← pair_difference hp hp3 hm ha hk he]
    rw [sum_sub_distrib, ← mul_sum, hpair, sub_self]
  rw [ZMod.natCast_eq_zero_iff] at hz
  change m*p^(a+1) ∣ _ at hz
  rw [pow_succ, heq] at hz
  simp only [mul_assoc] at hz
  rw [heq]
  have h1 := Nat.dvd_of_mul_dvd_mul_left hm0 hz
  have h2 := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos a) h1
  have hn : ¬p ∣ 2 := fun d => by have := Nat.le_of_dvd (by decide : 0 < 2) d; omega
  exact (hp.dvd_mul.mp ((hp.dvd_mul.mp h2).resolve_left ht)).resolve_left
    (fun d => hn (hp.dvd_of_dvd_pow d))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
theorem cert_5_2 :
    (∀ b : Fin 5, b.val ≠ 0 →
        (∑ i ∈ range b.val, i^2) % 5 ≠ b.val^2 % 5) ∧
      (∑ i ∈ range (5/2), (i+1)^(2-1)) % 5 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
theorem cert_7_2 :
    (∀ b : Fin 7, b.val ≠ 0 →
        (∑ i ∈ range b.val, i^2) % 7 ≠ b.val^2 % 7) ∧
      (∑ i ∈ range (7/2), (i+1)^(2-1)) % 7 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
theorem cert_7_4 :
    (∀ b : Fin 7, b.val ≠ 0 →
        (∑ i ∈ range b.val, i^4) % 7 ≠ b.val^4 % 7) ∧
      (∑ i ∈ range (7/2), (i+1)^(4-1)) % 7 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
theorem cert_17_4 :
    (∀ b : Fin 17, b.val ≠ 0 →
        (∑ i ∈ range b.val, i^4) % 17 ≠ b.val^4 % 17) ∧
      (∑ i ∈ range (17/2), (i+1)^(4-1)) % 17 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
theorem cert_17_12 :
    (∀ b : Fin 17, b.val ≠ 0 →
        (∑ i ∈ range b.val, i^12) % 17 ≠ b.val^12 % 17) ∧
      (∑ i ∈ range (17/2), (i+1)^(12-1)) % 17 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
theorem cert_11_2 :
    (∀ b : Fin 11, b.val ≠ 0 →
        (∑ i ∈ range b.val, i^2) % 11 ≠ b.val^2 % 11) ∧
      (∑ i ∈ range (11/2), (i+1)^(2-1)) % 11 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
theorem cert_11_6 :
    (∀ b : Fin 11, b.val ≠ 0 →
        (∑ i ∈ range b.val, i^6) % 11 ≠ b.val^6 % 11) ∧
      (∑ i ∈ range (11/2), (i+1)^(6-1)) % 11 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
theorem cert_31_18 :
    (∀ b : Fin 31, b.val ≠ 0 →
        (∑ i ∈ range b.val, i^18) % 31 ≠ b.val^18 % 31) ∧
      (∑ i ∈ range (31/2), (i+1)^(18-1)) % 31 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
theorem cert_31_24 :
    (∀ b : Fin 31, b.val ≠ 0 →
        (∑ i ∈ range b.val, i^24) % 31 ≠ b.val^24 % 31) ∧
      (∑ i ∈ range (31/2), (i+1)^(24-1)) % 31 ≠ 0 := by
  decide +kernel

/-- A power-sum obstruction covering both zero and nonzero residues of m. -/
theorem obstruct {k m : ℕ} (hk : 2 ≤ k) (he : Even k) (hm : 0 < m)
    (h : ErdosMoser.powerSum k m = m^k)
    {p r : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hr : 2 ≤ r)
    (hc : (∀ b : Fin p, b.val ≠ 0 →
        (∑ i ∈ range b.val, i^r) % p ≠ b.val^r % p) ∧
      (∑ i ∈ range (p/2), (i+1)^(r-1)) % p ≠ 0) :
    k % (p-1) ≠ r := by
  intro hres
  have : Fact p.Prime := ⟨hp⟩
  by_cases hd : p ∣ m
  · have ho := m_odd_of_solution k m he (by omega) hm h
    have hs := half_divides hp hp3 hd hm ho hk he h
    exact hc.2 (half_period hp3 hk hr hres hd ho hs)
  · exact hc.1 ⟨m%p, Nat.mod_lt _ hp.pos⟩ (mt Nat.dvd_of_mod_eq_zero hd)
      (nonzero_case (by omega) h (by omega) hres)

/-- Nine explicit local obstructions force divisibility by 120. -/
theorem force_120 {k m : ℕ} (hk : 2 ≤ k) (he : Even k) (hm : 0 < m)
    (h : ErdosMoser.powerSum k m = m^k) : 120 ∣ k := by
  have h2 : 2 ∣ k := even_iff_two_dvd.mp he
  have e5_2 : k % 4 ≠ 2 :=
    obstruct hk he hm h (p := 5) (by decide) (by decide) (by decide) cert_5_2
  have h4 : 4 ∣ k := by omega
  have e7_2 : k % 6 ≠ 2 :=
    obstruct hk he hm h (p := 7) (by decide) (by decide) (by decide) cert_7_2
  have e7_4 : k % 6 ≠ 4 :=
    obstruct hk he hm h (p := 7) (by decide) (by decide) (by decide) cert_7_4
  have h12 : 12 ∣ k := by omega
  have e17_4 : k % 16 ≠ 4 :=
    obstruct hk he hm h (p := 17) (by decide) (by decide) (by decide) cert_17_4
  have e17_12 : k % 16 ≠ 12 :=
    obstruct hk he hm h (p := 17) (by decide) (by decide) (by decide) cert_17_12
  have h24 : 24 ∣ k := by omega
  have e11_2 : k % 10 ≠ 2 :=
    obstruct hk he hm h (p := 11) (by decide) (by decide) (by decide) cert_11_2
  have e11_6 : k % 10 ≠ 6 :=
    obstruct hk he hm h (p := 11) (by decide) (by decide) (by decide) cert_11_6
  have e31_18 : k % 30 ≠ 18 :=
    obstruct hk he hm h (p := 31) (by decide) (by decide) (by decide) cert_31_18
  have e31_24 : k % 30 ≠ 24 :=
    obstruct hk he hm h (p := 31) (by decide) (by decide) (by decide) cert_31_24
  omega

/-- The least positive integer failing to divide k is a prime power. -/
lemma first_gap {k : ℕ} (hk : 0 < k) (hd : 120 ∣ k) :
    ∃ q a : ℕ, q.Prime ∧ 0 < a ∧ 7 ≤ q^a ∧ ¬ q^a ∣ k ∧
      ∀ d : ℕ, 0 < d → d < q^a → d ∣ k := by
  have ex : ∃ n : ℕ, 0 < n ∧ ¬ n ∣ k := by
    refine ⟨k+1, by omega, fun d => ?_⟩
    have := Nat.le_of_dvd hk d
    omega
  let n := Nat.find ex
  obtain ⟨hn, hn'⟩ := Nat.find_spec ex
  have hmin : ∀ d : ℕ, 0 < d → d < n → d ∣ k := by
    intro d hd' hlt
    by_contra hbad
    exact Nat.find_min ex hlt ⟨hd', hbad⟩
  have h7 : 7 ≤ n := by
    by_contra! hl
    have hnn : 0 < n := hn
    have haux : n ∣ 120 := by interval_cases n <;> decide
    exact hn' (haux.trans hd)
  change ¬n ∣ k at hn'
  rw [Nat.dvd_iff_prime_pow_dvd_dvd] at hn'
  push Not at hn'
  obtain ⟨q,a,hq,hqa,hbad⟩ := hn'
  have hnq : q^a = n := le_antisymm (Nat.le_of_dvd hn hqa)
    (le_of_not_gt fun hlt => hbad (hmin _ (pow_pos hq.pos _) hlt))
  have ha : 0 < a := by
    by_contra! h0
    rw [show a = 0 by omega, pow_zero] at hnq
    omega
  refine ⟨q,a,hq,ha,by omega,hbad,?_⟩
  rw [hnq]
  exact hmin

/-- Finite covers to introduce a new prime divisor of the exponent. -/
def H1 : Prop :=
  ∀ n : ℕ, n.Prime → 7 ≤ n →
    (∃ M : ℕ, 0 < M ∧ 120 ∣ M ∧ (∀ d : ℕ, 0 < d → d ≤ n → d ∣ M) ∧
      ∀ t : Fin M, 120 ∣ t.val → (∀ d : ℕ, 0 < d → d < n → d ∣ t.val) →
        ¬ n ∣ t.val →
        ∃ p r : ℕ, p.Prime ∧ 3 ≤ p ∧ p-1 ∣ M ∧ 2 ≤ r ∧ t.val % (p-1) = r ∧
          (∀ b : Fin p, b.val ≠ 0 →
            (∑ i ∈ range b.val, i^r) % p ≠ b.val^r % p) ∧
          (∑ i ∈ range (p/2), (i+1)^(r-1)) % p ≠ 0)

/-- Finite covers to raise the multiplicity of a prime already dividing the exponent. -/
def H2 : Prop :=
  ∀ q a : ℕ, q.Prime → 2 ≤ a → 7 ≤ q^a →
    let n := q^a
    (∃ M : ℕ, 0 < M ∧ 120 ∣ M ∧ (∀ d : ℕ, 0 < d → d ≤ n → d ∣ M) ∧
      ∀ t : Fin M, 120 ∣ t.val → (∀ d : ℕ, 0 < d → d < n → d ∣ t.val) →
        ¬ n ∣ t.val →
        ∃ p r : ℕ, p.Prime ∧ 3 ≤ p ∧ p-1 ∣ M ∧ 2 ≤ r ∧ t.val % (p-1) = r ∧
          (∀ b : Fin p, b.val ≠ 0 →
            (∑ i ∈ range b.val, i^r) % p ≠ b.val^r % p) ∧
          (∑ i ∈ range (p/2), (i+1)^(r-1)) % p ≠ 0)

lemma transfer_dvd {d M k : ℕ} (hd : d ∣ M) :
    d ∣ k % M ↔ d ∣ k := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd _ hd, Nat.dvd_iff_mod_eq_zero]

theorem main : H1 → H2 → OMA.R_ErdosMoser_erdos_moser_conjecture_R1.H2 := by
  intro h₁ h₂ k m hk hm he h
  have hk2 : 2 ≤ k := by have := even_iff_two_dvd.mp he; omega
  have hd := force_120 hk2 he hm h
  obtain ⟨q,a,hq,ha,h7,hnd,hmin⟩ := first_gap hk hd
  let n := q^a
  have cov : (∃ M : ℕ, 0 < M ∧ 120 ∣ M ∧ (∀ d : ℕ, 0 < d → d ≤ n → d ∣ M) ∧
      ∀ t : Fin M, 120 ∣ t.val → (∀ d : ℕ, 0 < d → d < n → d ∣ t.val) →
        ¬ n ∣ t.val →
        ∃ p r : ℕ, p.Prime ∧ 3 ≤ p ∧ p-1 ∣ M ∧ 2 ≤ r ∧ t.val % (p-1) = r ∧
          (∀ b : Fin p, b.val ≠ 0 →
            (∑ i ∈ range b.val, i^r) % p ≠ b.val^r % p) ∧
          (∑ i ∈ range (p/2), (i+1)^(r-1)) % p ≠ 0) := by
    by_cases h1 : a = 1
    · have hp : n.Prime := by simpa [n,h1] using hq
      exact h₁ n hp h7
    exact h₂ q a hq (by omega) h7
  obtain ⟨M,hM,h120,hmul,hcover⟩ := cov
  have hmn := hmul n (by unfold n; omega) le_rfl
  have hsmall : ∀ d : ℕ, 0 < d → d < n → d ∣ k % M :=
    fun d hpos hlt => (transfer_dvd (hmul d hpos hlt.le)).mpr (hmin d hpos hlt)
  obtain ⟨p,r,hp,hp3,hdiv,hr,heq,hc⟩ :=
    hcover ⟨k%M,Nat.mod_lt _ hM⟩ ((transfer_dvd h120).mpr hd) hsmall
      (fun hbad => hnd ((transfer_dvd hmn).mp hbad))
  exact obstruct hk2 he hm h hp hp3 hr hc ((Nat.mod_mod_of_dvd k hdiv).symm.trans heq)

end OMA.R_ErdosMoser_erdos_moser_conjecture_R1_H2_R3
