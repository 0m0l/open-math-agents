import OMAReductions.R_Erdos699_erdos_699_R1_H2_R1_H2_R1
import Mathlib

-- Reduction Erdos699.erdos_699.R1.H2.R1.H2.R1.H1.R1 of step Erdos699.erdos_699.R1.H2.R1.H2.R1.H1
-- Credit: @sezryo

/-!
# Carries for columns with j^3 < n^2

The large-row hypotheses concern only two prime powers at a time.  We use
three blocks of binomial coefficients with different lengths.  At i = 4
we count every level of the first shift one extra time, exploiting that
at such a level both j and n-j have to vanish modulo the prime power.
-/

namespace OMA.R_Erdos699_erdos_699_R1_H2_R1_H2_R1_H1_R1

/-- A bounded test of simultaneous digit inequalities. -/
def H1 : Prop :=
  ∀ n i j : ℕ, 4 ≤ i → i ≤ 26 → Nat.log 2 n < 15000000 → i < j → j ≤ n/2 →
    j^3 < n^2 → ∃ p d : ℕ, p.Prime ∧ i ≤ p ∧ 0 < d ∧
      n%p^d < i%p^d ∧ n%p^d < j%p^d

/-- Weighted estimate for powers of two and three among four consecutive integers. -/
def H2 : Prop :=
  ∀ n p q a b : ℕ, 15000000 ≤ Nat.log 2 n → (p = 2 ∧ q = 3 ∨ p = 3 ∧ q = 2) →
    (∃ r : ℕ, r < 4 ∧ p^a ∣ n-r) → (∃ s : ℕ, s < 4 ∧ q^b ∣ n-s) →
    ((p^a)^5 * (q^b)^4)^100 ≤ n^699

/-- An ordinary product estimate for four specified pairs. -/
def H3 : Prop :=
  ∀ n p q a b : ℕ, 15000000 ≤ Nat.log 2 n →
    (p = 2 ∧ q = 3 ∨ p = 2 ∧ q = 5 ∨ p = 3 ∧ q = 5 ∨ p = 5 ∧ q = 7) →
    (∃ r : ℕ, r < 26 ∧ p^a ∣ n-r) → (∃ s : ℕ, s < 26 ∧ q^b ∣ n-s) →
    (p^a * q^b)^50 ≤ n^77

namespace Edge
open Finset

/-- The number of residues strictly above a given threshold, including
the incomplete last period. -/
lemma hits (K q t : ℕ) (hq : 1 < q) :
    (∑ k ∈ range (K+1), if t < k % q then 1 else 0) =
      K/q * (q-1-t) + (K%q-t) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ih, Nat.add_div (by omega : 0 < q), Nat.add_mod K 1 q,
      Nat.div_eq_of_lt hq, Nat.mod_eq_of_lt hq]
    have hk := Nat.mod_lt K (by omega : 0 < q)
    by_cases h : q ≤ K%q+1
    · rw [if_pos h, Nat.mod_eq_sub_mod h, show K%q+1-q = 0 by omega,
        Nat.zero_mod, Nat.add_zero, Nat.add_mul, Nat.one_mul, if_neg (Nat.not_lt_zero t)]
      omega
    · rw [if_neg h, Nat.mod_eq_of_lt (by omega : K%q+1 < q)]
      simp only [Nat.add_zero]
      split <;> omega

lemma threshold_block {n K p : ℕ} {x : ℕ → ℕ} (hp : p.Prime)
    (hx : ∀ k ≤ K, k ≤ x k ∧ x k ≤ n) (t : ℕ → ℕ)
    (ht : ∀ k ≤ K, ∀ q, 1 < q → t q < k%q → q ≤ k%q + (x k - k)%q) :
    (∑ d ∈ Ico 1 (Nat.log p n+1),
      (K / p^d * (p^d-1-t (p^d)) + (K % p^d-t (p^d)))) ≤
      (∏ k ∈ range (K+1), (x k).choose k).factorization p := by
  rw [Nat.factorization_prod_apply (fun k hk =>
    (Nat.choose_pos (hx k (Nat.le_of_lt_succ (mem_range.mp hk))).1).ne')]
  calc
    _ = ∑ d ∈ Ico 1 (Nat.log p n+1),
        ∑ k ∈ range (K+1), if t (p^d) < k % p^d then 1 else 0 := by
      refine sum_congr rfl fun d hd => (hits K (p^d) (t (p^d)) ?_).symm
      exact one_lt_pow₀ hp.one_lt (by have := mem_Ico.mp hd; omega)
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro k hk
      have hK : k ≤ K := Nat.le_of_lt_succ (mem_range.mp hk)
      rw [Nat.factorization_choose hp (hx k hK).1
        (Nat.lt_succ_of_le (Nat.log_mono_right (hx k hK).2)), card_filter]
      apply sum_le_sum
      intro d hd
      have hq : 1 < p^d := one_lt_pow₀ hp.one_lt (by have := mem_Ico.mp hd; omega)
      split
      · next h => rw [if_pos (ht k hK _ hq h)]
      · exact Nat.zero_le _

lemma fixed_block {n K p x : ℕ} (hp : p.Prime) (hK : K ≤ x) (hx : x ≤ n) :
    (∑ d ∈ Ico 1 (Nat.log p n+1),
      (K / p^d * (p^d-1-x%p^d) + (K % p^d-x%p^d))) ≤
      (∏ k ∈ range (K+1), x.choose k).factorization p := by
  apply threshold_block (x := fun _ => x) hp (fun k hk => ⟨hk.trans hK, hx⟩)
    (fun q => x%q)
  intro k hk q _ h
  by_contra! hlt
  have hh := Nat.add_mod k (x-k) q
  rw [Nat.add_sub_of_le (hk.trans hK), Nat.mod_eq_of_lt hlt] at hh
  omega

lemma rising_block {n K i p : ℕ} (hp : p.Prime) (hK : K ≤ i) (hi : i ≤ n) :
    (∑ d ∈ Ico 1 (Nat.log p n+1),
      (K / p^d * (p^d-1-(p^d-1-(n-i)%p^d)) + (K % p^d-(p^d-1-(n-i)%p^d)))) ≤
      (∏ k ∈ range (K+1), (n-i+k).choose k).factorization p := by
  apply threshold_block (x := fun k => n-i+k) hp (by intro k hk; omega)
    (fun q => q-1-(n-i)%q)
  intro k hk q _ h
  rw [Nat.add_sub_cancel]
  omega

lemma carry_residue {n i q : ℕ} (hi : i ≤ n) (hq : 1 < q)
    (hc : q ≤ i%q + (n-i)%q) : n%q + q = i%q + (n-i)%q := by
  have h₁ := Nat.mod_lt i (by omega : 0 < q)
  have h₂ := Nat.mod_lt (n-i) (by omega : 0 < q)
  have hh := Nat.add_mod i (n-i) q
  rw [Nat.add_sub_of_le hi, Nat.mod_eq_sub_mod hc,
    Nat.mod_eq_of_lt (by omega : i%q + (n-i)%q - q < q)] at hh
  omega

lemma last_carry {n i p : ℕ} (hp : p.Prime) (hi : i ≤ n)
    (he : 0 < (n.choose i).factorization p) :
    ∃ d ∈ Ico 1 (Nat.log p n+1), (n.choose i).factorization p ≤ d ∧
      p^d ≤ i % p^d + (n-i) % p^d := by
  let e := (n.choose i).factorization p
  by_contra! h
  have hs : (Ico 1 (Nat.log p n+1)).filter
      (fun d => p^d ≤ i % p^d + (n-i) % p^d) ⊆ Ico 1 e := by
    intro d hd
    obtain ⟨hmem,hw⟩ := mem_filter.mp hd
    exact mem_Ico.mpr ⟨(mem_Ico.mp hmem).1,
      lt_of_not_ge (fun hl => (h d hmem hl).not_ge hw)⟩
  have hcard := card_le_card hs
  rw [← Nat.factorization_choose hp hi (Nat.lt_succ_self _),Nat.card_Ico] at hcard
  unfold e at hcard
  omega

lemma small_factor {n i p : ℕ} (hi : i ≤ n) (hp : p.Prime)
    (hlt : p < i) :
    p^((n.choose i).factorization p) ∣ (∏ p ∈ (range i).filter Nat.Prime, p ^ ((range i).sup fun r => (n-r).factorization p)) := by
  by_cases hz : (n.choose i).factorization p = 0
  · rw [hz,pow_zero]; exact one_dvd _
  obtain ⟨d,hm,hle,hc⟩ := last_carry hp hi (Nat.pos_of_ne_zero hz)
  let q := p^d
  have hq : 1 < q := one_lt_pow₀ hp.one_lt (by have := mem_Ico.mp hm; omega)
  have hr : n%q < i := by
    have ht := carry_residue hi hq hc
    have hlt' := Nat.mod_lt (n-i) (by omega : 0 < q)
    have he := Nat.mod_le i q
    change n%q + q = i%q + (n-i)%q at ht
    omega
  have hd : q ∣ n-n%q := ⟨n/q,by have := Nat.mod_add_div n q; omega⟩
  have he : d ≤ (n-n%q).factorization p :=
    (hp.pow_dvd_iff_le_factorization (by omega : n-n%q ≠ 0)).mp hd
  have hs : d ≤ (range i).sup (fun r => (n-r).factorization p) :=
    he.trans (le_sup (f := fun r => (n-r).factorization p) (mem_range.mpr hr))
  exact (pow_dvd_pow p (hle.trans hs)).trans
    (dvd_prod_of_mem (fun p => p^((range i).sup fun r => (n-r).factorization p))
      (mem_filter.mpr ⟨mem_range.mpr hlt,hp⟩))

lemma carry_lt {n x q : ℕ} (hx : x ≤ n) (hq : 1 < q)
    (hc : q ≤ x%q + (n-x)%q) : n%q < x%q := by
  have := carry_residue hx hq hc
  have := Nat.mod_lt (n-x) (show 0 < q by omega)
  omega

/-- At a level q where the column i has a carry, j mod q must be
at most n mod q. At i = 4, if the column 1 has a carry then q > 4
and n mod q is zero, gaining an extra unit in the first two blocks. -/
lemma level {n i j q K L M e : ℕ} (hi : 4 ≤ i) (hin : i ≤ n) (hj : j ≤ n)
    (he : e = 0 ∨ (e = 1 ∧ i = 4 ∧ K+L = 5))
    (hl : K < i ∧ L < i ∧ M < i ∧ K+L+M+1 = 2*i)
    (hq : i ≤ q) (h4 : q ≠ 4)
    (hb : n%q < i%q → j%q ≤ n%q) :
    i * (if q ≤ i%q + (n-i)%q then 1 else 0) +
      (if q ≤ e%q + (n-e)%q then 1 else 0) ≤
      (K / q * (q-1-j%q) + (K % q-j%q)) +
      (L / q * (q-1-(n-j)%q) + (L % q-(n-j)%q)) +
      (M / q * (q-1-(q-1-(n-i)%q)) + (M % q-(q-1-(n-i)%q))) := by
  have ho : 1 < q := by omega
  have he' : e ≤ i := by omega
  have ee : q ≤ e%q + (n-e)%q → e = 1 ∧ n%q = 0 ∧ n%q < i%q ∧ K+L = 5 := by
    intro hu
    have hlt := carry_lt (he'.trans hin) ho hu
    have := Nat.mod_le e q
    have hgt : i < q := by omega
    rw [Nat.mod_eq_of_lt hgt]
    omega
  have hl' : n%q < i%q → j%q + (n-j)%q = n%q := by
    intro hr
    have hnc : j%q + (n-j)%q < q :=
      lt_of_not_ge (fun ht => (hb hr).not_gt (carry_lt hj ho ht))
    have hh := Nat.add_mod j (n-j) q
    rw [Nat.add_sub_of_le hj,Nat.mod_eq_of_lt hnc] at hh
    exact hh.symm
  rw [Nat.mod_eq_of_lt (show K < q by omega), Nat.mod_eq_of_lt (show L < q by omega),
      Nat.mod_eq_of_lt (show M < q by omega)]
  by_cases hx : q ≤ e%q + (n-e)%q
  · rw [if_pos hx]
    obtain ⟨_,hz,hr,hs⟩ := ee hx
    have := hl' hr
    split <;> omega
  · rw [if_neg hx]
    split
    · next hc =>
      have := hl' (carry_lt hin ho hc)
      have := carry_residue hin ho hc
      have := Nat.mod_le i q
      have := Nat.mod_lt (n-i) (show 0 < q by omega)
      omega
    · simp

lemma high_order {n i j p K L M e : ℕ} (hi : 4 ≤ i) (hij : i ≤ j) (hj : j+i ≤ n)
    (he : e = 0 ∨ (e = 1 ∧ i = 4 ∧ K+L = 5))
    (hl : K < i ∧ L < i ∧ M < i ∧ K+L+M+1 = 2*i)
    (hp : p.Prime) (hp' : i ≤ p)
    (hb : ∀ d : ℕ, 0 < d → n%p^d < i%p^d → j%p^d ≤ n%p^d) :
    i * (n.choose i).factorization p + (n.choose e).factorization p ≤
      (∏ k ∈ range (K+1), j.choose k).factorization p +
      (∏ k ∈ range (L+1), (n-j).choose k).factorization p +
      (∏ k ∈ range (M+1), (n-i+k).choose k).factorization p := by
  have hin : i ≤ n := by omega
  have hpp : 4 < p := lt_of_le_of_ne (hi.trans hp') (by rintro rfl; revert hp; decide)
  have hq (d : ℕ) (hd : 1 ≤ d) : p ≤ p^d := by
    simpa only [pow_one] using Nat.pow_le_pow_right hp.pos hd
  have h := sum_le_sum (s := Ico 1 (Nat.log p n+1)) (fun d hd =>
    level hi hin (show j ≤ n by omega) he hl (hp'.trans (hq d (mem_Ico.mp hd).1))
      (ne_of_gt (hpp.trans_le (hq d (mem_Ico.mp hd).1))) (hb d (mem_Ico.mp hd).1))
  rw [sum_add_distrib, ← mul_sum, ← card_filter, ← card_filter,
    ← Nat.factorization_choose hp hin (Nat.lt_succ_self _),
    ← Nat.factorization_choose hp (show e ≤ n by omega) (Nat.lt_succ_self _),
    sum_add_distrib, sum_add_distrib] at h
  have ha := fixed_block (K := K) hp (show K ≤ j by omega) (show j ≤ n by omega)
  have hc := fixed_block (K := L) hp (by omega) (Nat.sub_le n j)
  have hs := rising_block (K := M) hp (by omega) hin
  exact h.trans (Nat.add_le_add (Nat.add_le_add ha hc) hs)


lemma block_bounds {N K A : ℕ} {x : ℕ → ℕ} (hA : 2*A = K*(K+1))
    (hx : ∀ k ≤ K, k ≤ x k ∧ x k ≤ N) :
    0 < (∏ k ∈ range (K+1), (x k).choose k) ∧
      (∏ k ∈ range (K+1), (x k).choose k) ≤ N^A := by
  have hd : ∑ k ∈ range (K+1), k = A := by
    apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
    rw [Finset.sum_range_id_mul_two, Nat.add_sub_cancel, Nat.mul_comm A, hA, Nat.mul_comm K]
  refine ⟨prod_pos fun k hk => Nat.choose_pos (hx k (Nat.le_of_lt_succ (mem_range.mp hk))).1,?_⟩
  rw [← hd, ← prod_pow_eq_pow_sum]
  exact prod_le_prod (fun _ _ => Nat.zero_le _) fun k hk =>
    (Nat.choose_le_pow _ _).trans
      (Nat.pow_le_pow_left (hx k (Nat.le_of_lt_succ (mem_range.mp hk))).2 _)

/-- The only contribution still needed at small primes is bounded
by the product of their maximal powers over the shifts, and the
small-prime part of n when e = 1. -/
theorem blocks {n i j K L M e A B C P W : ℕ} (hi : 4 ≤ i) (hij : i ≤ j) (hj : j+i ≤ n)
    (he : e = 0 ∨ (e = 1 ∧ i = 4 ∧ K+L = 5))
    (hl : K < i ∧ L < i ∧ M < i ∧ K+L+M+1 = 2*i)
    (hA : 2*A = K*(K+1)) (hB : 2*B = L*(L+1)) (hC : 2*C = M*(M+1))
    (hP : P = ∏ p ∈ (range i).filter Nat.Prime,
      p ^ ((range i).sup fun r => (n-r).factorization p))
    (hw : 0 < W) (hW : ∀ p : ℕ, p.Prime → p < i → p^((n.choose e).factorization p) ∣ W)
    (hb : ∀ p : ℕ, p.Prime → i ≤ p → ∀ d : ℕ, 0 < d → n%p^d < i%p^d → j%p^d ≤ n%p^d) :
    n.choose i ^ i * n^e ≤ j^A * n^(B+C) * (P^i * W) := by
  let X := ∏ k ∈ range (K+1), j.choose k
  let Y := ∏ k ∈ range (L+1), (n-j).choose k
  let Z := ∏ k ∈ range (M+1), (n-i+k).choose k
  have hin : i ≤ n := by omega
  have hen : e ≤ n := by omega
  obtain ⟨hX,x⟩ : 0 < X ∧ X ≤ j^A := block_bounds (x := fun _ => j) hA (by intro k hk; omega)
  obtain ⟨hY,y⟩ : 0 < Y ∧ Y ≤ n^B := block_bounds (x := fun _ => n-j) hB (by intro k hk; omega)
  obtain ⟨hZ,z⟩ : 0 < Z ∧ Z ≤ n^C := block_bounds (x := fun k => n-i+k) hC (by intro k hk; omega)
  have hpos : 0 < P := by rw [hP]; exact prod_pos fun _ h => pow_pos (mem_filter.mp h).2.pos _
  have hci := Nat.choose_pos hin
  have hce := Nat.choose_pos hen
  have hdv : n.choose i ^ i * n.choose e ∣ X*Y*Z * (P^i * W) := by
    apply (Nat.factorization_prime_le_iff_dvd (by positivity : n.choose i ^ i * n.choose e ≠ 0)
      (by positivity : X*Y*Z * (P^i * W) ≠ 0)).mp
    intro p hp
    rw [Nat.factorization_mul (by positivity : n.choose i ^ i ≠ 0) hce.ne',
      Nat.factorization_pow, Nat.factorization_mul (by positivity : X*Y*Z ≠ 0) (by positivity),
      Nat.factorization_mul (by positivity : X*Y ≠ 0) hZ.ne', Nat.factorization_mul hX.ne' hY.ne',
      Nat.factorization_mul (by positivity : P^i ≠ 0) hw.ne', Nat.factorization_pow]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    by_cases h : p < i
    · have hh : p^((n.choose i).factorization p) ∣ P := by
        rw [hP]; exact small_factor hin hp h
      apply le_trans _ (Nat.le_add_left _ _)
      exact Nat.add_le_add
        (Nat.mul_le_mul_left _ ((hp.pow_dvd_iff_le_factorization hpos.ne').mp hh))
        ((hp.pow_dvd_iff_le_factorization hw.ne').mp (hW p hp h))
    · exact (high_order hi hij hj he hl hp (by omega) (hb p hp (by omega))).trans
        (Nat.le_add_right _ _)
  have hne : n^e = n.choose e := by rcases he with rfl | ⟨rfl,_,_⟩ <;> simp
  rw [hne,pow_add]
  apply le_trans (Nat.le_of_dvd (by positivity) hdv)
  rw [mul_assoc X Y Z]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul x (Nat.mul_le_mul y z))

lemma attained {n i p : ℕ} (hi : 0 < i) (hin : i ≤ n) (hp : p.Prime) :
    ∃ r : ℕ, r < i ∧ p^((range i).sup fun t => (n-t).factorization p) ∣ n-r := by
  obtain ⟨r,hr,he⟩ := exists_mem_eq_sup (range i)
    (nonempty_range_iff.mpr hi.ne') (fun t => (n-t).factorization p)
  have hm := mem_range.mp hr
  refine ⟨r,hm,?_⟩
  rw [he]
  exact (hp.pow_dvd_iff_le_factorization (by omega : n-r ≠ 0)).mpr le_rfl

lemma short_product {n i : ℕ} (hi : 5 ≤ i) (hi' : i ≤ 26) (hin : i ≤ n)
    (hn : 15000000 ≤ Nat.log 2 n) (h : H3) :
    (∏ p ∈ (range i).filter Nat.Prime,
      p ^ ((range i).sup fun t => (n-t).factorization p))^100 ≤
    n^(if i = 5 then 154 else if i ≤ 7 then 231 else
      308 + 100*(#((range i).filter Nat.Prime)-4)) := by
  let T := (range i).filter Nat.Prime
  let X := fun p : ℕ => p ^ ((range i).sup fun t => (n-t).factorization p)
  have aux : ∀ p : ℕ, p.Prime → ∃ r : ℕ, r < 26 ∧ X p ∣ n-r := by
    intro p hp
    obtain ⟨r,hr,hd⟩ := attained (by omega : 0 < i) hin hp
    exact ⟨r,by omega,hd⟩
  have h₂ := aux 2 (by decide)
  have h₃ := aux 3 (by decide)
  have h₅ := aux 5 (by decide)
  have h₇ := aux 7 (by decide)
  have hab : (X 2 * X 3)^50 ≤ n^77 := h n 2 3 _ _ hn (by decide) h₂ h₃
  have hab2 : (X 2 * X 3)^100 ≤ n^154 := by
    simpa only [← pow_mul] using Nat.pow_le_pow_left hab 2
  change (∏ p ∈ T, X p)^100 ≤ n^(if i = 5 then 154 else if i ≤ 7 then 231 else
    308 + 100*(#T-4))
  by_cases h5 : i = 5
  · rw [if_pos h5, show T = {2,3} by unfold T; rw [h5]; decide]
    simpa using hab2
  rw [if_neg h5]
  by_cases h7 : i ≤ 7
  · have ht : T = {2,3,5} := by
      unfold T
      rcases (show i = 6 ∨ i = 7 by omega) with rfl | rfl <;> decide
    have hac : (X 2 * X 5)^50 ≤ n^77 := h n 2 5 _ _ hn (by decide) h₂ h₅
    have hbc : (X 3 * X 5)^50 ≤ n^77 := h n 3 5 _ _ hn (by decide) h₃ h₅
    rw [if_pos h7,ht]
    simp
    calc
      (X 2 * (X 3 * X 5))^100 =
          (X 2 * X 3)^50 * (X 2 * X 5)^50 * (X 3 * X 5)^50 := by ring
      _ ≤ n^77 * n^77 * n^77 := Nat.mul_le_mul (Nat.mul_le_mul hab hac) hbc
      _ = n^231 := by ring
  rw [if_neg h7]
  let S : Finset ℕ := {2,3,5,7}
  have hs : S ⊆ T := by
    intro p hp
    simp [S] at hp
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (by omega),?_⟩
    rcases hp with rfl | rfl | rfl | rfl <;> decide
  have hcd : (X 5 * X 7)^50 ≤ n^77 := h n 5 7 _ _ hn (by decide) h₅ h₇
  have hcd2 : (X 5 * X 7)^100 ≤ n^154 := by
    simpa only [← pow_mul] using Nat.pow_le_pow_left hcd 2
  have hS : (∏ p ∈ S, X p)^100 ≤ n^308 := by
    have hprod : (∏ p ∈ S, X p) = (X 2 * X 3) * (X 5 * X 7) := by
      simp [S, mul_assoc]
    rw [hprod,mul_pow,show (308 : ℕ) = 154 + 154 by rfl,pow_add]
    exact Nat.mul_le_mul hab2 hcd2
  have hrest : (∏ p ∈ T \ S, X p) ≤ n^(#T-4) := by
    calc
      _ ≤ ∏ _p ∈ T \ S, n := by
        refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
        intro p hp
        have hpr : p.Prime := (mem_filter.mp (mem_sdiff.mp hp).1).2
        obtain ⟨r,hr,hd⟩ := attained (by omega : 0 < i) hin hpr
        exact (Nat.le_of_dvd (show 0 < n-r by omega) hd).trans (Nat.sub_le n _)
      _ = _ := by rw [prod_const,card_sdiff_of_subset hs,show #S = 4 by decide]
  rw [← prod_sdiff hs, mul_comm, mul_pow, pow_add, Nat.mul_comm 100, pow_mul]
  exact Nat.mul_le_mul hS (Nat.pow_le_pow_left hrest _)

/-- The p-part of n either has size at most 3 or already supplies
the largest such power in the four shifts. -/
lemma first_shift {n p : ℕ} (hn : 4 ≤ n) (hp : p.Prime) :
    p^(n.factorization p) ≤ 3 ∨
    p^(n.factorization p) = p^((range 4).sup fun t => (n-t).factorization p) := by
  obtain ⟨r,hr,he⟩ := exists_mem_eq_sup (range 4) (by decide)
    (fun t => (n-t).factorization p)
  have hm := mem_range.mp hr
  by_cases h : r = 0
  · right; rw [he,h,Nat.sub_zero]
  left
  have hle : n.factorization p ≤ (range 4).sup (fun t => (n-t).factorization p) := by
    simpa using (le_sup (f := fun t => (n-t).factorization p)
      (mem_range.mpr (show 0 < 4 by decide)))
  rw [he] at hle
  have h₀ := (hp.pow_dvd_iff_le_factorization (by omega : n ≠ 0)).mpr
    (le_refl (n.factorization p))
  have h₁ := (hp.pow_dvd_iff_le_factorization (by omega : n-r ≠ 0)).mpr hle
  have h₂ : p^(n.factorization p) ∣ r := by
    have hd := Nat.dvd_sub h₀ h₁
    rwa [Nat.sub_sub_self (by omega : r ≤ n)] at hd
  exact (Nat.le_of_dvd (by omega : 0 < r) h₂).trans (by omega)


lemma combine_weight {n a b u v : ℕ} (hn : 0 < n) (hu : u ≤ a) (hv : v ≤ b)
    (h₁ : u ≤ 3 ∨ u = a) (h₂ : v ≤ 3 ∨ v = b)
    (h₃ : u*v ≤ n) (ha : (a^5*b^4)^100 ≤ n^699) (hb : (b^5*a^4)^100 ≤ n^699) :
    ((a*b)^4 * (u*v))^100 ≤ 3^100 * n^699 := by
  rcases h₁ with h | rfl
  · calc
      _ ≤ ((a*b)^4 * (3*b))^100 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul h hv)) _
      _ = (3*(b^5*a^4))^100 := by rw [show (a*b)^4 * (3*b) = 3*(b^5*a^4) by ring]
      _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ hb
  rcases h₂ with h | rfl
  · calc
      _ ≤ ((u*b)^4 * (u*3))^100 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)) _
      _ = (3*(u^5*b^4))^100 := by rw [show (u*b)^4 * (u*3) = 3*(u^5*b^4) by ring]
      _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ ha
  calc
    _ = ((u*v)^5)^100 := by rw [pow_succ (u*v) 4]
    _ ≤ (n^5)^100 := Nat.pow_le_pow_left (Nat.pow_le_pow_left h₃ _) _
    _ ≤ n^699 := by rw [← pow_mul]; exact Nat.pow_le_pow_right hn (by omega)
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)

lemma at_four {n : ℕ} (hn : 4 ≤ n) (hh : 15000000 ≤ Nat.log 2 n) (h : H2) :
    ((∏ p ∈ (range 4).filter Nat.Prime,
        p ^ ((range 4).sup fun t => (n-t).factorization p))^4 *
        (2^(n.factorization 2) * 3^(n.factorization 3)))^100 ≤ 3^100 * n^699 := by
  have aux (p : ℕ) (hp : p.Prime) :
      p^(n.factorization p) ≤ p^((range 4).sup fun t => (n-t).factorization p) := by
    apply Nat.pow_le_pow_right hp.pos
    simpa using (le_sup (f := fun t => (n-t).factorization p)
      (mem_range.mpr (show 0 < 4 by decide)))
  have ha := attained (by decide : 0 < 4) hn (by decide : Nat.Prime 2)
  have hb := attained (by decide : 0 < 4) hn (by decide : Nat.Prime 3)
  have hdiv : 2^(n.factorization 2) * 3^(n.factorization 3) ∣ n :=
    (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 3)).mul_dvd_of_dvd_of_dvd
      (Nat.ordProj_dvd _ _) (Nat.ordProj_dvd _ _)
  rw [show (range 4).filter Nat.Prime = {2,3} by decide,prod_insert (by decide),prod_singleton]
  exact combine_weight (by omega) (aux 2 (by decide)) (aux 3 (by decide))
    (first_shift hn (by decide)) (first_shift hn (by decide))
    (Nat.le_of_dvd (by omega) hdiv) (h n 2 3 _ _ hh (by decide) ha hb)
    (h n 3 2 _ _ hh (by decide) hb ha)


lemma compare {n j R D U A B V : ℕ} (hn : 0 < n)
    (hh : 15000000 ≤ Nat.log 2 n) (hsmall : j^3 < n^2)
    (hlo : n^D ≤ 2^U * (j^A * n^B * R)) (hhi : R^100 ≤ 3^100 * n^V)
    (hgap : 200*A + 300*B + 3*V < 300*D) (hsize : U*300+600 < 15000000) : False := by
  have hfit : 2^(U*300) * (3^100)^3 < n := by
    have hlt : 2^(U*300+600) < n :=
      lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide : 1 < 2) (lt_of_lt_of_le hsize hh))
        (Nat.pow_log_le_self _ hn.ne')
    rw [pow_add] at hlt
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ ((show ((3:ℕ)^100)^3 ≤ 2^600 by
      simpa only [← pow_mul] using Nat.pow_le_pow_left (Nat.pow_le_pow_left
        (by decide : 3 ≤ (2:ℕ)^2) 100) 3))) hlt
  have h := calc
    n^(300*D) = (n^D)^300 := by rw [mul_comm 300,pow_mul]
    _ ≤ (2^U * (j^A * n^B * R))^300 := Nat.pow_le_pow_left hlo _
    _ = 2^(U*300) * ((j^3)^(A*100) * n^(B*300) * (R^100)^3) := by
      simp only [mul_pow, ← pow_mul]
      rw [show 3*(A*100) = A*300 by ring]
    _ ≤ 2^(U*300) * ((n^2)^(A*100) * n^(B*300) * (3^100*n^V)^3) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hsmall.le _)) (Nat.pow_le_pow_left hhi _))
    _ = (2^(U*300) * (3^100)^3) * n^(200*A + 300*B + 3*V) := by
      rw [mul_pow (3^100), ← pow_mul n, ← pow_mul n,
        show 2*(A*100) = 200*A by ring, mul_comm B 300, mul_comm V 3, pow_add, pow_add]
      ac_rfl
    _ < n * n^(200*A + 300*B + 3*V) := Nat.mul_lt_mul_of_pos_right hfit (by positivity)
    _ = n^(200*A + 300*B + 3*V+1) := by rw [pow_succ,mul_comm]
    _ ≤ n^(300*D) := Nat.pow_le_pow_right hn hgap
  exact h.false

theorem common_level (h₁ : H1) (h₂ : H2) (h₃ : H3)
    {n i j : ℕ} (hi : 4 ≤ i) (hi' : i ≤ 26) (hij : i < j) (hj : j ≤ n/2)
    (hc : j^3 < n^2) :
    ∃ p d : ℕ, p.Prime ∧ i ≤ p ∧ 0 < d ∧ n%p^d < i%p^d ∧ n%p^d < j%p^d := by
  by_cases hs : Nat.log 2 n < 15000000
  · exact h₁ n i j hi hi' hs hij hj hc
  have hh := le_of_not_gt hs
  have hin : i ≤ n := by omega
  have hn : 0 < n := by omega
  by_contra! hb
  let K := i-1
  let L := i/2
  let M := i-L
  let A := K*(K+1)/2
  let B := L*(L+1)/2
  let C := M*(M+1)/2
  let e := if i = 4 then 1 else 0
  let W := if i = 4 then 2^(n.factorization 2) * 3^(n.factorization 3) else 1
  let P := ∏ p ∈ (range i).filter Nat.Prime, p^((range i).sup fun t => (n-t).factorization p)
  let V := if i = 4 then 699 else
    (if i = 5 then 154 else if i ≤ 7 then 231 else 308 + 100*(#((range i).filter Nat.Prime)-4))*i
  have tab : ∀ t : Fin 27, 4 ≤ t.val →
      let v := t.val
      let k := v-1
      let l := v/2
      let m := v-l
      let a := k*(k+1)/2
      let b := l*(l+1)/2
      let c := m*(m+1)/2
      let d := if v = 4 then 1 else 0
      let s := if v = 4 then 699 else
        (if v = 5 then 154 else if v ≤ 7 then 231 else 308 + 100*(#((range v).filter Nat.Prime)-4))*v
      2*a = k*(k+1) ∧ 2*b = l*(l+1) ∧ 2*c = m*(m+1) ∧
        2^v*v.factorial ≤ 2^200 ∧
        200*a+300*(b+c)+3*s < 300*(v*v+d) := by decide
  obtain ⟨ha,hb',hc',hf,hgap⟩ := tab ⟨i,by omega⟩ hi
  have he : e = 0 ∨ (e = 1 ∧ i = 4 ∧ K+L = 5) := by
    unfold e K L
    split <;> omega
  have hl : K < i ∧ L < i ∧ M < i ∧ K+L+M+1 = 2*i := by unfold K M L; omega
  have hw : 0 < W := by unfold W; split <;> positivity
  have hW : ∀ p : ℕ, p.Prime → p < i → p^((n.choose e).factorization p) ∣ W := by
    intro p hp hp'
    by_cases h4 : i = 4
    · have hpr : p = 2 ∨ p = 3 := by have := hp.two_le; omega
      rcases hpr with rfl | rfl
      · simp only [e,W,h4,if_true,Nat.choose_one_right]; exact dvd_mul_right _ _
      · simp only [e,W,h4,if_true,Nat.choose_one_right]; exact dvd_mul_left _ _
    · simp [e,W,h4]
  have hU : (P^i * W)^100 ≤ 3^100 * n^V := by
    by_cases h4 : i = 4
    · simpa only [P,W,V,h4,if_true] using at_four (by omega : 4 ≤ n) hh h₂
    have cap := short_product (by omega : 5 ≤ i) hi' hin hh h₃
    unfold W V
    rw [if_neg h4, if_neg h4, mul_one, ← pow_mul, mul_comm i, pow_mul, pow_mul n]
    exact le_trans (Nat.pow_le_pow_left cap _) (Nat.le_mul_of_pos_left _ (by positivity))
  have hd := blocks (A := A) (B := B) (C := C) (P := P) hi hij.le (by omega)
    he hl ha hb' hc' rfl hw hW (fun p hp hpi d => hb p d hp hpi)
  have lower : n^i ≤ 2^200 * n.choose i := by
    calc
      n^i ≤ (2*(n+1-i))^i := Nat.pow_le_pow_left (by omega) _
      _ ≤ 2^i * n.descFactorial i := by
        rw [mul_pow]
        exact Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial _ _)
      _ ≤ _ := by
        rw [Nat.descFactorial_eq_factorial_mul_choose,← mul_assoc]
        exact Nat.mul_le_mul_right _ hf
  apply compare (U:=200*i) (D:=i*i+e) (A:=A) (B:=B+C) hn hh hc _ hU hgap (by omega)
  calc
    n^(i*i+e) = (n^i)^i * n^e := by rw [pow_add,pow_mul]
    _ ≤ (2^200 * n.choose i)^i * n^e := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left lower _)
    _ ≤ _ := by
      rw [mul_pow, ← pow_mul, mul_assoc]
      exact Nat.mul_le_mul_left _ hd

end Edge

theorem main : H1 → H2 → H3 → OMA.R_Erdos699_erdos_699_R1_H2_R1_H2_R1.H1 := by
  intro h₁ h₂ h₃ n i j hi hi' hj
  obtain ⟨p,d,hp,hpi,hd,hu,hv⟩ :=
    Edge.common_level h₁ h₂ h₃ hi hi' hj.1 hj.2.1 hj.2.2.2.1
  exact ⟨p,d,d,hp,hpi,hd,hd,hu,hv⟩

end OMA.R_Erdos699_erdos_699_R1_H2_R1_H2_R1_H1_R1
