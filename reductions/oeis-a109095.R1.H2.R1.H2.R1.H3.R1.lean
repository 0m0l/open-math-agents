import OMAReductions.R_oeis_a109095_R1_H2_R1_H2_R1

-- Credit: @para1lel
namespace OMA.R_oeis_a109095_R1_H2_R1_H2_R1_H3_R1

/-!
For a block of length k write d = a-k. Kummer's carry bound applied to
(b+k choose k) = a!/k! gives both a lower bound on b and a logarithmic
upper bound on k. In particular all entries in a hypothetical long block
are smooth relative to their binary length. Partition the block into pairs
and, for odd k, one initial triple. Repeated primes cost at most one
primorial per insertion. The two local estimates below remain open.

The related coprime allocation approach in @PythonProgrammer77's #191732
also studies the long-block equation. Here no allocation or lcm is needed.
-/

/-- A quadratic radical bound for smooth neighbors with nonsquare successor. -/
def H1 : Prop := ∀ m : ℕ, 2900 ≤ Nat.log 2 m → ¬ IsSquare (m+1) →
  (∀ p : ℕ, p.Prime → p ∣ m*(m+1) → p ≤ Nat.log 2 m + 3 * Nat.log 2 (Nat.log 2 m) + 7) →
  m+1 ≤ ((∏ p ∈ m.primeFactors, p) * (∏ p ∈ (m+1).primeFactors, p))^2

/-- The square-successor estimate concerns the smooth values of n³−n. -/
def H2 : Prop := ∀ n : ℕ, 2900 ≤ Nat.log 2 (n^2-1) →
  (∀ p : ℕ, p.Prime → p ∣ (n^2-1)*n →
    p ≤ Nat.log 2 (n^2-1) + 3 * Nat.log 2 (Nat.log 2 (n^2-1)) + 7) →
  n ≤ (∏ p ∈ (n^2-1).primeFactors, p) * (∏ p ∈ n.primeFactors, p)

private lemma lowerBlock (b k : ℕ) (h : k ≤ b) :
    2 ^ k * k.factorial ≤ (b+1).ascFactorial k ∧ (b+1)^k ≤ (b+1).ascFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨h₁, h₂⟩ := ih (by omega)
    rw [Nat.ascFactorial_succ, pow_succ, pow_succ, Nat.factorial_succ]
    constructor
    · rw [show 2 ^ k * 2 * ((k+1)*k.factorial) = (2*(k+1))*(2^k*k.factorial) by ring]
      exact Nat.mul_le_mul (by omega) h₁
    · rw [mul_comm]
      exact Nat.mul_le_mul (by omega) h₂

/-- A long block requires a nontrivial quotient after cancellation of the small
factorial. Its binary valuation is bounded by the number of possible carries. -/
lemma carries (a b k : ℕ) (hk : 4 ≤ k) (hk' : k < b)
    (he : (b+1).ascFactorial k = a.factorial) :
    k < a ∧ k ≤ (Nat.log 2 a + 1) * (a-k) ∧ a-k-(Nat.log 2 a+1) ≤ Nat.log 2 (b+k) ∧
      (a-k-(Nat.log 2 a+1)) * k ≤ (Nat.log 2 a + 1) * a + k := by
  obtain ⟨h₁,h₂⟩ := lowerBlock b k hk'.le
  rw [he] at h₁ h₂
  have hka : k < a := by
    apply (Nat.factorial_lt (by omega : 0 < k)).mp
    exact lt_of_lt_of_le (lt_mul_of_one_lt_left (Nat.factorial_pos k)
      (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega : k ≠ 0))) h₁
  have hupper := (Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) a).le
  have hwidth : k ≤ (Nat.log 2 a + 1) * (a-k) := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos k)
    apply h₁.trans
    rw [pow_mul, mul_comm _ k.factorial]
    have hf := Nat.factorial_mul_descFactorial (show a-k ≤ a by omega)
    rw [show a - (a-k) = k by omega] at hf
    exact hf.ge.trans (Nat.mul_le_mul_left _ ((Nat.descFactorial_le_pow _ _).trans
      (Nat.pow_le_pow_left hupper _)))
  have hc : (a-k).factorial ∣ (b+k).choose k := by
    have hd := Nat.factorial_mul_factorial_dvd_factorial hka.le
    rw [← he, Nat.ascFactorial_eq_factorial_mul_choose] at hd
    exact Nat.dvd_of_mul_dvd_mul_left (Nat.factorial_pos k) hd
  have hv : a-k-(Nat.log 2 a+1) ≤ Nat.log 2 (b+k) := by
    have hf := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _)
      (Nat.choose_pos (by omega)).ne').mpr hc 2
    have hs := List.sum_le_card_nsmul (Nat.digits 2 (a-k)) 1 (fun x hx =>
      Nat.le_of_lt_succ (Nat.digits_lt_base (by decide : 1 < 2) hx))
    rw [smul_eq_mul, mul_one, Nat.length_digits _ _ (by decide) (by omega)] at hs
    have hl := Nat.log_mono_right (b := 2) (show a-k ≤ a by omega)
    have ht := Nat.sub_one_mul_factorization_factorial (n := a-k) Nat.prime_two
    apply le_trans _ (hf.trans Nat.factorization_choose_le_log)
    omega
  refine ⟨hka,hwidth,hv,?_⟩
  have hpow : 2 ^ (a-k-(Nat.log 2 a+1)) ≤ 2 * (b+1) :=
    ((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hv).trans
      (Nat.pow_log_le_self 2 (by omega : b+k ≠ 0))).trans (by omega)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
  rw [pow_mul, pow_add, mul_comm _ (2^k), pow_mul 2 (Nat.log 2 a + 1) a]
  refine (Nat.pow_le_pow_left hpow k).trans ?_
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ (h₂.trans ((Nat.factorial_le_pow a).trans
    (Nat.pow_le_pow_left hupper a)))

lemma log_sq (n : ℕ) (hn : 10 ≤ n) : (4*(n+1)+16)*(n+2) ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; nlinarith

lemma length_bound (a k : ℕ) (ha : 1024 ≤ a) (hka : k < a)
    (h₁ : k ≤ (Nat.log 2 a + 1) * (a-k))
    (h₂ : (a-k-(Nat.log 2 a+1)) * k ≤ (Nat.log 2 a + 1) * a + k) :
    k ≤ 2 * (Nat.log 2 a + 1) := by
  have hl : 10 ≤ Nat.log 2 a := Nat.le_log_of_pow_le (by decide) ha
  have hs := (log_sq _ hl).trans (Nat.pow_log_le_self _ (by omega : a ≠ 0))
  have hd : 4*(Nat.log 2 a + 1)+16 ≤ a-k := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < Nat.log 2 a + 2)
    apply hs.trans
    nlinarith only [h₁, Nat.sub_add_cancel hka.le]
  have ht : a-k ≤ a-k-(Nat.log 2 a+1)+(Nat.log 2 a+1) := by omega
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < a-k)
  nlinarith only [h₂, Nat.mul_le_mul_right k ht, Nat.mul_le_mul_right k hd,
    congrArg (fun x : ℕ => (Nat.log 2 a + 1) * x) (Nat.sub_add_cancel hka.le)]

lemma square_bound (a k : ℕ) (ha : 3072 ≤ a) (hk : k ≤ 2 * (Nat.log 2 a + 1)) :
    4 * k^2 ≤ a := by
  by_cases hl : Nat.log 2 a < 12
  · have hu : k ≤ 24 := by omega
    exact (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hu 2)).trans (by omega)
  have hs (n : ℕ) (hn : 12 ≤ n) : 4 * (2*(n+1))^2 ≤ 2^n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ 2 n]; nlinarith
  exact (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hk 2)).trans
    ((hs _ (by omega)).trans (Nat.pow_log_le_self _ (by omega)))

open Finset

theorem path_prod (a b k : ℕ) (hk : 4 ≤ k) (he : (b+1).ascFactorial k = a.factorial)
    (habc : ∀ m : ℕ, b < m → m+1 ≤ b+k → m+1 ≤ (((∏ p ∈ m.primeFactors, p) *
      (∏ p ∈ (m+1).primeFactors, p)) ^ 2))
    (hmid : b+2 ≤ (∏ p ∈ (b+1).primeFactors, p) * (∏ p ∈ (b+2).primeFactors, p) *
      (∏ p ∈ (b+3).primeFactors, p)) : a.factorial ≤ (4^(a+k^2))^4 := by
  let R (n : ℕ) := ∏ p ∈ n.primeFactors, p
  have hmul (x y : ℕ) : R (x.gcd y) * R (x*y) = R x * R y :=
    Nat.prod_primeFactors_gcd_mul_prod_primeFactors_mul x y (fun p => p)
  have hpair (x : ℕ) (hx : b < x) (hhi : x+1 ≤ b+k) : (x+1) * x ≤ (R x * R (x+1))^4 := by
    calc
      _ ≤ (x+1)^2 := by rw [sq]; exact Nat.mul_le_mul_left _ x.le_succ
      _ ≤ ((R x * R (x+1))^2)^2 := Nat.pow_le_pow_left (habc x hx hhi) 2
      _ = _ := by rw [← pow_mul]
  -- For odd length start with a triple, motivated by x(x+2)+1 = (x+1)².
  have htriple (x : ℕ) (hc : x+1 ≤ R x * R (x+1) * R (x+2)) :
      (x+2) * ((x+1)*x) ≤ (R x * R (x+1) * R (x+2))^4 := by
    have hid : x*(x+2)+1 = (x+1)^2 := by ring
    calc
      _ = x*(x+2)*(x+1) := by ac_rfl
      _ ≤ (x+1)^2 * (x+1) := Nat.mul_le_mul_right _ (by rw [← hid]; omega)
      _ = (x+1)^3 := by ring
      _ ≤ (x+1)^4 := Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ _ := Nat.pow_le_pow_left hc 4
  have hblocks (i : ℕ) : i ≤ k → i ≠ 1 →
      (b+1).ascFactorial i ≤ (∏ j ∈ range i, R (b+1+j))^4 := by
    induction i using Nat.twoStepInduction with
    | zero => simp
    | one => simp
    | more i ih _ =>
      intro hik _
      by_cases hi : i = 1
      · subst i
        simp only [Nat.ascFactorial_succ, Nat.ascFactorial_zero, Nat.add_zero, mul_one,
          prod_range_succ, range_zero, prod_empty, one_mul]
        exact htriple (b+1) hmid
      rw [Nat.ascFactorial_succ, Nat.ascFactorial_succ, prod_range_succ, prod_range_succ,
        ← mul_assoc, mul_assoc (∏ j ∈ range i, R (b+1+j)), mul_pow, mul_comm _ ((b+1).ascFactorial i)]
      exact Nat.mul_le_mul (ih (by omega) hi) (hpair (b+1+i) (by omega) (by omega))
  have hbound (m n : ℕ) (hp : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ n) : R m ≤ 4^n := by
    have hs : m.primeFactors ⊆ (range (n+1)).filter Nat.Prime := by
      intro p h
      obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp h
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hp p hpr hd)), hpr⟩
    exact (Nat.le_of_dvd (primorial_pos n) (prod_dvd_prod_of_subset _ _ (fun p => p) hs)).trans
      (primorial_le_four_pow n)
  -- A prime shared with an earlier term divides their positive difference.
  have hover (i : ℕ) : R (Nat.gcd (b+1+i) ((b+1).ascFactorial i)) ≤ 4^i := by
    apply hbound
    intro p hp hd
    have hprev := hd.trans (Nat.gcd_dvd_right _ _)
    rw [Nat.ascFactorial_eq_prod_range, hp.prime.dvd_finsetProd_iff] at hprev
    obtain ⟨j, hj, hjd⟩ := hprev
    have hji := mem_range.mp hj
    have hdif : p ∣ (b+1+i) - (b+1+j) := Nat.dvd_sub (hd.trans (Nat.gcd_dvd_left _ _)) hjd
    have hle := Nat.le_of_dvd (by omega) hdif
    omega
  have hcost (i : ℕ) : (∏ j ∈ range i, R (b+1+j)) ≤ R ((b+1).ascFactorial i) * 4^(i^2) := by
    induction i with
    | zero => simp [R]
    | succ i ih =>
      rw [prod_range_succ, Nat.ascFactorial_succ]
      calc
        _ ≤ R ((b+1).ascFactorial i) * 4^(i^2) * R (b+1+i) := Nat.mul_le_mul_right _ ih
        _ = R (Nat.gcd (b+1+i) ((b+1).ascFactorial i)) *
            R ((b+1+i) * (b+1).ascFactorial i) * 4^(i^2) := by rw [hmul]; ac_rfl
        _ ≤ 4^i * R ((b+1+i) * (b+1).ascFactorial i) * 4^(i^2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hover i))
        _ = R ((b+1+i) * (b+1).ascFactorial i) * 4^(i+i^2) := by rw [pow_add]; ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by nlinarith))
  have ha := hbound a.factorial a (fun _ hp hd => hp.dvd_factorial.mp hd)
  rw [← he]
  refine (hblocks k le_rfl (by omega)).trans (Nat.pow_le_pow_left ((hcost k).trans ?_) 4)
  rw [he, pow_add]
  exact Nat.mul_le_mul_right _ ha
lemma blocks (m n : ℕ) : (m ^ n * n.factorial) ^ m ≤ ((n + 1) * m).factorial := by
  induction n with
  | zero => simpa using (show 1 ≤ m.factorial from Nat.factorial_pos m)
  | succ n ih =>
    rw [Nat.factorial_succ, pow_succ, Nat.succ_mul (n + 1) m]
    calc
      _ = (m ^ n * n.factorial) ^ m * ((n + 1) * m) ^ m := by
        rw [← mul_pow]; congr 1; ring
      _ ≤ ((n+1)*m).factorial * ((n+1)*m + 1) ^ m :=
        Nat.mul_le_mul ih (Nat.pow_le_pow_left (Nat.le_succ _) _)
      _ ≤ _ := Nat.factorial_mul_pow_le_factorial

lemma growth (a : ℕ) (ha : 3072 ≤ a) : 1024 ^ a < a.factorial := by
  induction a, ha using Nat.le_induction with
  | base =>
    have h : 1024^3072 < (24 ^ 127 * (127 : ℕ).factorial)^24 := by decide +kernel
    have hb := blocks 24 127
    rw [show (127+1)*24 = 3072 by rfl] at hb
    exact Nat.lt_of_lt_of_le h hb
  | succ n hn ih =>
    rw [Nat.factorial_succ, pow_succ, mul_comm (n+1)]
    exact Nat.mul_lt_mul_of_lt_of_le ih (by omega) (by omega)

lemma long_block (h1 : H1) (h2 : H2) (a b k : ℕ) (ha : 3072 ≤ a) (hk : 4 ≤ k)
    (hkb : k < b) (he : (b+1).ascFactorial k = a.factorial) : False := by
  obtain ⟨hka,hw,hv,ht⟩ := carries a b k hk hkb he
  have hlen := length_bound a k (by omega) hka hw ht
  have hsq := square_bound a k ha hlen
  have hsmall : 64*(Nat.log 2 a+1) ≤ a := by
    have hl : 11 ≤ Nat.log 2 a := Nat.le_log_of_pow_le (by decide) (by omega)
    apply le_trans _ ((log_sq _ (show 10 ≤ Nat.log 2 a by omega)).trans
      (Nat.pow_log_le_self _ (by omega : a ≠ 0)))
    nlinarith
  have hsize (m : ℕ) (hm : b < m) : 2900 ≤ Nat.log 2 m ∧
      a ≤ Nat.log 2 m + 3 * Nat.log 2 (Nat.log 2 m) + 7 := by
    have hl : Nat.log 2 (b+k) < Nat.log 2 m + 2 := by
      apply (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp
      apply lt_of_le_of_lt (Nat.pow_log_le_self 2 (by omega : b+k ≠ 0))
      rw [show Nat.log 2 m + 2 = (Nat.log 2 m).succ + 1 by rfl, pow_succ _ (Nat.log 2 m).succ]
      have := Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) m
      omega
    have hlog := Nat.log_mono_right (b := 2) (show a ≤ Nat.log 2 m * 2 by omega)
    rw [Nat.log_mul_base (by decide) (by omega)] at hlog
    omega
  have hd (m p : ℕ) (hm : b < m) (hu : m ≤ b+k) (hp : p.Prime) (h : p ∣ m) : p ≤ a := by
    apply hp.dvd_factorial.mp
    rw [← he, Nat.ascFactorial_eq_prod_range]
    apply dvd_trans h
    have heq : b+1+(m-(b+1)) = m := by omega
    exact heq ▸ (Finset.dvd_prod_of_mem (fun i => b+1+i)
      (show m-(b+1) ∈ Finset.range k from Finset.mem_range.mpr (by omega)))
  have pair (m : ℕ) (hm : b < m)
      (h : ∀ p : ℕ, p.Prime → p ∣ m*(m+1) → p ≤ a) :
      m+1 ≤ ((∏ p ∈ m.primeFactors, p) * (∏ p ∈ (m+1).primeFactors, p))^2 := by
    obtain ⟨hl, hs⟩ := hsize m hm
    by_cases heq : IsSquare (m+1)
    · obtain ⟨n,hn⟩ := heq
      rw [← sq] at hn
      have ht' := h2 n
      rw [← hn, Nat.add_sub_cancel] at ht'
      rw [hn, Nat.primeFactors_pow n (by decide : 2 ≠ 0)]
      apply Nat.pow_le_pow_left _ 2
      apply ht' hl
      intro p hp hp'
      apply le_trans _ hs
      apply h p hp
      rw [hn, sq, ← mul_assoc]
      exact dvd_mul_of_dvd_left hp' n
    exact h1 m hl heq (fun p hp hd' => (h p hp hd').trans hs)
  have hr : a.factorial ≤ (4^(a+k^2))^4 := by
    apply path_prod a b k hk he
    · intro m hm hu
      apply pair m hm
      intro p hp h
      rcases hp.dvd_mul.mp h with h | h
      · exact hd m p hm (by omega) hp h
      · exact hd (m+1) p (by omega) hu hp h
    · have ht' := h2 (b+2)
      have hid : (b+2)^2-1 = (b+1)*(b+3) := by
        rw [show (b+2)^2 = (b+1)*(b+3)+1 by ring, Nat.add_sub_cancel]
      rw [hid] at ht'
      obtain ⟨hl,hs⟩ := hsize ((b+1)*(b+3)) (by nlinarith)
      have hmid := ht' hl (by
        intro p hp h
        apply le_trans _ hs
        rw [hp.dvd_mul, hp.dvd_mul] at h
        rcases h with (h | h) | h
        · exact hd (b+1) p (by omega) (by omega) hp h
        · exact hd (b+3) p (by omega) (by omega) hp h
        · exact hd (b+2) p (by omega) (by omega) hp h)
      apply hmid.trans
      rw [mul_right_comm _ (∏ p ∈ (b+2).primeFactors, p),
        ← Nat.prod_primeFactors_gcd_mul_prod_primeFactors_mul (b+1) (b+3) (fun p => p)]
      exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _
        (Finset.prod_pos fun _ hp => Nat.pos_of_mem_primeFactors hp))
  apply (not_le_of_gt (growth a ha))
  apply hr.trans
  rw [show 1024 = 4^5 by rfl, ← pow_mul, ← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)


open Finset

theorem screen_pow (b k : ℕ) : (b+1)^k ≤ (b+1).ascFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Nat.ascFactorial_succ]
    exact Nat.mul_le_mul (by omega) ih

theorem screen_split (b i r : ℕ) :
    (b+1).ascFactorial (i+1+r) =
      ((b+1).ascFactorial i * (b+1+i+1).ascFactorial r) * (b+1+i) := by
  rw [Nat.ascFactorial_eq_prod_range, prod_range_add, prod_range_succ,
    Nat.ascFactorial_eq_prod_range, Nat.ascFactorial_eq_prod_range]
  simp only [← Nat.add_assoc]
  ac_rfl

-- Select a term of largest 2-adic valuation. On either side, each valuation
-- is at most that of the distance to the selected term.
theorem screen_factor (b k n : ℕ) (hk : 0 < k) (hd : 2^n ∣ (b+1).ascFactorial k) :
    ∃ i r : ℕ, k = i+1+r ∧ 2^(n-k) ∣ b+1+i := by
  obtain ⟨i, hi, hmax⟩ := exists_max_image (range k)
    (fun j => (b+1+j).factorization 2) ⟨0, mem_range.mpr hk⟩
  rw [mem_range] at hi
  let r := k-(i+1)
  have hki : k = i+1+r := by unfold r; omega
  have diff (j d : ℕ) (hj : j < k) (hd0 : d ≠ 0)
      (h : b+1+i = b+1+j+d ∨ b+1+j = b+1+i+d) :
      (b+1+j).factorization 2 ≤ d.factorization 2 := by
    have h1 := (Nat.prime_two.pow_dvd_iff_le_factorization
      (show b+1+i ≠ 0 by omega)).mpr (hmax j (mem_range.mpr hj))
    have h2 := (Nat.prime_two.pow_dvd_iff_le_factorization
      (show b+1+j ≠ 0 by omega)).mpr le_rfl
    apply (Nat.prime_two.pow_dvd_iff_le_factorization hd0).mp
    rcases h with h | h
    · simpa only [h, Nat.add_sub_cancel_left] using Nat.dvd_sub h1 h2
    · have he : b+1+j-(b+1+i) = d := by omega
      exact he ▸ Nat.dvd_sub h2 h1
  have L : ((b+1).ascFactorial i).factorization 2 ≤ i.factorial.factorization 2 := by
    rw [← Nat.descFactorial_self i, Nat.ascFactorial_eq_prod_range,
      Nat.descFactorial_eq_prod_range, Nat.factorization_prod_apply (by intros; omega),
      Nat.factorization_prod_apply (by simp only [mem_range]; intros; omega)]
    apply sum_le_sum
    intro j hj
    rw [mem_range] at hj
    exact diff j (i-j) (by omega) (by omega) (Or.inl (by omega))
  have R : ((b+1+i+1).ascFactorial r).factorization 2 ≤ r.factorial.factorization 2 := by
    rw [← Nat.one_ascFactorial r, Nat.ascFactorial_eq_prod_range,
      Nat.ascFactorial_eq_prod_range, Nat.factorization_prod_apply (by intros; omega),
      Nat.factorization_prod_apply (by intros; omega)]
    apply sum_le_sum
    intro j hj
    rw [mem_range] at hj
    rw [show b+1+i+1+j = b+1+(i+1+j) by omega]
    exact diff (i+1+j) (1+j) (by omega) (by omega) (Or.inr (by omega))
  have fv (t : ℕ) : t.factorial.factorization 2 ≤ t := by
    simpa using Nat.factorization_factorial_le_div_pred Nat.prime_two t
  have hn := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.ascFactorial_pos b k).ne').mp hd
  have hp := Nat.ascFactorial_pos b i
  have hq := Nat.ascFactorial_pos (b+1+i) r
  rw [hki, screen_split, Nat.factorization_mul (Nat.mul_pos hp hq).ne' (by omega),
    Nat.factorization_mul hp.ne' hq.ne', Finsupp.add_apply, Finsupp.add_apply] at hn
  refine ⟨i, r, hki, (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr ?_⟩
  have := fv i
  have := fv r
  omega

theorem screen_lower (b k n : ℕ) (hk : 0 < k) (hkb : k ≤ b)
    (hd : 2^n ∣ (b+1).ascFactorial k) :
    2^((n-1-k)*k) ≤ (b+1).ascFactorial k := by
  rw [pow_mul]
  refine (Nat.pow_le_pow_left ?_ k).trans (screen_pow b k)
  obtain ⟨i, r, hki, hi⟩ := screen_factor b k n hk hd
  by_cases hn : k < n
  · have h := Nat.le_of_dvd (by omega) hi
    rw [show n-k = (n-1-k)+1 by omega, pow_succ] at h
    omega
  · rw [show n-1-k = 0 by omega, pow_zero]
    omega

theorem screen_strict (x y k : ℕ) (h : x < y) (hk : 0 < k) :
    (x+1).ascFactorial k < (y+1).ascFactorial k := by
  have hle (j : ℕ) : (x+1).ascFactorial j ≤ (y+1).ascFactorial j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.ascFactorial_succ, Nat.ascFactorial_succ]
      exact Nat.mul_le_mul (by omega) ih
  obtain _ | j := k
  · omega
  rw [Nat.ascFactorial_succ, Nat.ascFactorial_succ]
  exact (Nat.mul_lt_mul_of_pos_right (show x+1+j < y+1+j by omega)
    (Nat.ascFactorial_pos x j)).trans_le (Nat.mul_le_mul_left _ (hle j))

-- A binary search recovers the unique left endpoint if it exists.
theorem screen_search (b k A n t : ℕ) (hk : 0 < k) (he : (b+1).ascFactorial k = A)
    (ht : t ≤ b) (hb : b < t + 2^n) :
    (List.range n).reverse.foldl (fun z i =>
      let x := z+2^i
      if (x+1).ascFactorial k ≤ A then x else z) t = b := by
  induction n generalizing t with
  | zero =>
    rw [pow_zero] at hb
    simpa using (show t = b by omega)
  | succ n ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.foldl_cons]
    rw [pow_succ] at hb
    by_cases hc : (t+2^n+1).ascFactorial k ≤ A
    · have h : t+2^n ≤ b := by
        by_contra! h
        exact (not_lt_of_ge hc) (he ▸ screen_strict _ _ _ h hk)
      simpa only [if_pos hc] using ih (t+2^n) h (by omega)
    · have h : b < t+2^n := by
        rcases lt_trichotomy b (t+2^n) with h | h | h
        · exact h
        · exact False.elim (hc (h ▸ he.le))
        · exact False.elim (hc ((screen_strict _ _ _ h hk).le.trans he.le))
      simpa only [if_neg hc] using ih t ht h

set_option maxRecDepth 8192 in
theorem screen_low (a b k : ℕ) (ha : a < 128) (hk : 4 ≤ k) (hka : k < a)
    (hab : a ≤ b) (he : (b+1).ascFactorial k = a.factorial) : False := by
  have cert (s : ℕ) (hs : s < 8) : ((List.range' (s*16) 16).all fun j =>
      let A := j.factorial
      decide (A % 2^(j-7) = 0) && (List.range' 4 (j-4)).all fun l =>
        decide (A < (j+1)^l) || decide (A < 2^((j-8-l)*l)) ||
          let t := (List.range (7*j/l+1)).reverse.foldl (fun z i =>
            let x := z+2^i
            if (x+1).ascFactorial l ≤ A then x else z) j
          decide ((t+1).ascFactorial l ≠ A)) = true := by
    interval_cases s <;> decide +kernel
  have c := List.all_eq_true.mp (cert (a/16) (by omega)) a
    (List.mem_range'.mpr ⟨a%16, by omega, by omega⟩)
  obtain ⟨hv, hc⟩ := (Bool.and_eq_true _ _).mp c
  have hd : 2^(a-7) ∣ (b+1).ascFactorial k := by
    rw [he]
    exact Nat.dvd_of_mod_eq_zero (of_decide_eq_true hv)
  have hm : k ∈ List.range' 4 (a-4) := by
    exact List.mem_range'.mpr ⟨k-4, by omega, by omega⟩
  have h := List.all_eq_true.mp hc k hm
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  have hpow := (screen_pow b k).trans_eq he
  rcases h with (h | h) | h
  · exact (not_lt_of_ge ((Nat.pow_le_pow_left (show a+1 ≤ b+1 by omega) k).trans hpow)) h
  · have hlow := (screen_lower b k (a-7) (by omega) (by omega) hd).trans_eq he
    rw [show a-7-1 = a-8 by omega] at hlow
    exact (not_lt_of_ge hlow) h
  · have hb : b < 2^(7*a/k+1) := by
      apply (Nat.pow_lt_pow_iff_left (show k ≠ 0 by omega)).mp
      have hu := (Nat.factorial_le_pow a).trans
        (Nat.pow_le_pow_left (show a ≤ 2^7 by omega) a)
      rw [← pow_mul] at hu ⊢
      exact lt_of_le_of_lt ((Nat.pow_le_pow_left (Nat.le_succ b) k).trans (hpow.trans hu))
        (Nat.pow_lt_pow_right (by decide) (by
          simpa [Nat.mul_comm] using Nat.lt_mul_div_succ (7*a) (show 0 < k by omega)))
    rw [screen_search b k a.factorial (7*a/k+1) a (by omega) he hab (by omega)] at h
    exact h he

-- A residue too far from either endpoint cannot represent a small signed value.
theorem screen_far (m y z t : ℤ) (h : y ≤ z % m ∧ z % m + y ≤ m)
    (ht : |t| < y) (he : z ≡ t [ZMOD m]) : False := by
  have h' : z % m = t % m := he
  rw [h'] at h
  obtain ⟨hl, hu⟩ := abs_lt.mp ht
  by_cases hs : 0 ≤ t
  · rw [Int.emod_eq_of_lt hs (by omega)] at h
    omega
  · have hn : t % m = (m+t) % m := by
      simp
    rw [hn, Int.emod_eq_of_lt (by omega) (by omega)] at h
    omega

-- Modulo the square of a term x, only the product of the signed distances
-- to x can contribute to the coefficient of x.
theorem screen_linear (b i r : ℕ) (hir : i+r ≤ 10) :
    ∃ d : ℤ, |d| ≤ 3628800 ∧
      ((b+1).ascFactorial (i+1+r) : ℤ) ≡ d * ↑(b+1+i) [ZMOD (↑(b+1+i) : ℤ)^2] := by
  have L : ((b+1).ascFactorial i : ℤ) ≡ (-1:ℤ)^i * ↑i.factorial [ZMOD ↑(b+1+i)] := by
    rw [← Nat.descFactorial_self i, Nat.ascFactorial_eq_prod_range,
      Nat.descFactorial_eq_prod_range, Nat.cast_prod, Nat.cast_prod,
      show (-1:ℤ)^i = ∏ _j ∈ range i, (-1:ℤ) by simp, ← prod_mul_distrib]
    apply Int.ModEq.prod
    intro j hj
    rw [mem_range] at hj
    apply Int.modEq_of_dvd
    rw [Nat.cast_sub (show j ≤ i by omega)]
    push_cast
    exact ⟨-1, by ring⟩
  have R : ((b+1+i+1).ascFactorial r : ℤ) ≡ ↑r.factorial [ZMOD ↑(b+1+i)] := by
    rw [← Nat.one_ascFactorial r, Nat.ascFactorial_eq_prod_range,
      Nat.ascFactorial_eq_prod_range, Nat.cast_prod, Nat.cast_prod]
    apply Int.ModEq.prod
    intro j _
    apply Int.modEq_of_dvd
    push_cast
    exact ⟨-1, by ring⟩
  refine ⟨(-1:ℤ)^i * ↑i.factorial * ↑r.factorial, ?_, ?_⟩
  · rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      Int.abs_natCast, Int.abs_natCast]
    have hprod := Nat.le_of_dvd (Nat.factorial_pos (i+r))
      (Nat.factorial_mul_factorial_dvd_factorial_add i r)
    have hbound : i.factorial * r.factorial ≤ 3628800 :=
      (hprod.trans (Nat.factorial_le hir)).trans (by decide)
    exact_mod_cast hbound
  · rw [screen_split, Nat.cast_mul, Nat.cast_mul, pow_two]
    exact (L.mul R).mul_right'

-- For four or five terms the next coefficient is also needed. Write the
-- product as x(d+x(e+xq)) in coordinates centered at the selected term x.
set_option maxHeartbeats 600000 in
theorem screen_coeffs (b k i : ℕ) (hk : 4 ≤ k) (hk' : k ≤ 5) (hi : i < k) :
    ∃ p ∈ ([(6,11),(-2,-1),(2,-1),(-6,11),(24,50),(-6,-5),(4,0),(-6,5),(24,-50)]
        : List (ℤ × ℤ)), |p.1| ≤ 24 ∧ ∃ q : ℤ,
      let x : ℤ := ↑(b+1+i)
      ((b+1).ascFactorial k : ℤ) = x * (p.1+x*(p.2+x*q)) := by
  let z : ℤ := b
  interval_cases k <;> interval_cases i
  case' «4».«0» => refine ⟨(6,11), by decide, by decide, z+7, ?_⟩
  case' «4».«1» => refine ⟨(-2,-1), by decide, by decide, z+4, ?_⟩
  case' «4».«2» => refine ⟨(2,-1), by decide, by decide, z+1, ?_⟩
  case' «4».«3» => refine ⟨(-6,11), by decide, by decide, z-2, ?_⟩
  case' «5».«0» => refine ⟨(24,50), by decide, by decide, z^2+12*z+46, ?_⟩
  case' «5».«1» => refine ⟨(-6,-5), by decide, by decide, z^2+9*z+19, ?_⟩
  case' «5».«2» => refine ⟨(4,0), by decide, by decide, z^2+6*z+4, ?_⟩
  case' «5».«3» => refine ⟨(-6,5), by decide, by decide, z^2+3*z+1, ?_⟩
  case' «5».«4» => refine ⟨(24,-50), by decide, by decide, z^2+10, ?_⟩
  all_goals
    norm_num [z, Nat.ascFactorial_succ]
    try left
    ring

theorem screen_lift (x A d e q : ℤ) (h : A = x * (d+x*(e+x*q))) :
    d^2 * A - e * A^2 ≡ d^3 * x [ZMOD x^3] := by
  rw [h]
  apply Int.modEq_of_dvd
  exact ⟨-d^2*q + e*(e+x*q)*(2*d+x*(e+x*q)), by ring⟩

-- Check the two bounds and the residues once per a, independently of k.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem screen (a b k : ℕ) (ha : a ≤ 3072) (hk : 4 ≤ k) (hka : k < a)
    (hab : a ≤ b) (he : (b+1).ascFactorial k = a.factorial) : False := by
  by_cases ha' : a < 128
  · exact screen_low a b k ha' hk hka hab he
  have cert (j : ℕ) (hj : j < 19) : ((List.range' (128+j*155) 155).all fun u =>
      let A := u.factorial
      let M := (2:ℤ)^(u-23)
      let B := (2:ℤ)^(u-48)
      let far := fun (m y z : ℤ) => decide (y ≤ z % m ∧ z % m + y ≤ m)
      decide (A % 2^(u-12) = 0 ∧ A < (u+1)^(u-24) ∧ A < 2^(12*(u-48))) &&
        far (M^2) (2^24 * B^2) A &&
        ([(6,11),(-2,-1),(2,-1),(-6,11),(24,50),(-6,-5),(4,0),(-6,5),(24,-50)]
          : List (ℤ × ℤ)).all
          (fun p => far (M^3) (2^15 * B^3) (p.1^2 * A - p.2 * (A:ℤ)^2))) = true := by
    interval_cases j <;> decide +kernel
  have hm : a ∈ List.range' (128+((a-128)/155)*155) 155 := by
    exact List.mem_range'.mpr ⟨(a-128)%155, by omega, by omega⟩
  have row := List.all_eq_true.mp (cert ((a-128)/155) (by omega)) a hm
  obtain ⟨h, hc⟩ := (Bool.and_eq_true _ _).mp row
  obtain ⟨hj, hl⟩ := (Bool.and_eq_true _ _).mp h
  obtain ⟨hv, hu, hu'⟩ := of_decide_eq_true hj
  have hd : 2^(a-12) ∣ (b+1).ascFactorial k := by
    rw [he]
    exact Nat.dvd_of_mod_eq_zero hv
  have hp := (screen_pow b k).trans_eq he
  have hk' : k < a-24 := by
    apply (Nat.pow_lt_pow_iff_right (show 1 < a+1 by omega)).mp
    exact ((Nat.pow_le_pow_left (by omega) k).trans hp).trans_lt hu
  by_cases hb : 12 ≤ k
  · have hprod : 12*(a-48) ≤ (a-12-1-k)*k := by
      have hmul : 12*(k-12) ≤ (a-12-1-k)*(k-12) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.mul_sub, Nat.mul_sub (a-12-1-k) k 12] at hmul
      have := Nat.mul_le_mul_left (a-12-1-k) hb
      omega
    have lo := (screen_lower b k (a-12) (by omega) (by omega) hd).trans_eq he
    exact (not_lt_of_ge ((Nat.pow_le_pow_right (by decide) hprod).trans lo)) hu'
  obtain ⟨i,r,hki,hi⟩ := screen_factor b k (a-12) (by omega) hd
  let M := (2:ℤ)^(a-23)
  let B := (2:ℤ)^(a-48)
  have hM : M ∣ (↑(b+1+i):ℤ) := by
    have h : 2^(a-23) ∣ b+1+i := (Nat.pow_dvd_pow 2 (by omega)).trans hi
    unfold M
    exact_mod_cast h
  have hx (m n : ℕ) (hn : 0 < n) (hnk : n ≤ k) (hmn : m*n=12) :
      (↑(b+1+i):ℤ) < 2*B^m := by
    have hx' : b+1 < (2^(a-48))^m := by
      apply (Nat.pow_lt_pow_iff_left hn.ne').mp
      rw [← pow_mul, ← pow_mul, hmn, Nat.mul_comm (a-48)]
      exact ((Nat.pow_le_pow_right (by omega) hnk).trans hp).trans_lt hu'
    have h : b+1+i < 2*(2^(a-48))^m := by omega
    unfold B
    exact_mod_cast h
  by_cases hk6 : 6 ≤ k
  · obtain ⟨d, hd', he'⟩ := screen_linear b i r (by omega)
    rw [← hki, he] at he'
    refine screen_far _ _ _ _ (of_decide_eq_true hl) ?_
      (he'.of_dvd (pow_dvd_pow_of_dvd hM 2))
    rw [abs_mul, Int.abs_natCast]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hd' (Int.natCast_nonneg _))
    linarith only [hx 2 6 (by decide) hk6 (by decide), show (0:ℤ) < B^2 by positivity]
  · obtain ⟨p,hp',hd',q,he'⟩ := screen_coeffs b k i hk (by omega) (by omega)
    rw [he] at he'
    have hr := screen_lift _ _ _ _ q he'
    have ht := List.all_eq_true.mp hc p hp'
    refine screen_far _ _ _ _ (of_decide_eq_true ht) ?_
      (hr.of_dvd (pow_dvd_pow_of_dvd hM 3))
    rw [abs_mul, abs_pow, Int.abs_natCast]
    have hd3 : |p.1|^3 ≤ (24:ℤ)^3 := by gcongr
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hd3 (Int.natCast_nonneg _))
    linarith only [hx 3 4 (by decide) hk (by decide), show (0:ℤ) < B^3 by positivity]

theorem main : H1 → H2 → OMA.R_oeis_a109095_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 N a b _ _ _ _ hfact hab hk hk'
  let k := N-b
  have hn : b+k = N := by dsimp [k]; omega
  have hk4 : 4 ≤ k := by omega
  have hkb : k < b := by omega
  have he : (b+1).ascFactorial k = a.factorial := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos b)
    rw [Nat.factorial_mul_ascFactorial, hn, hfact, mul_comm]
  exfalso
  by_cases ha : 3072 ≤ a
  · exact long_block h1 h2 a b k ha hk4 hkb he
  exact screen a b k (by omega) hk4 (carries a b k hk4 hkb he).1 hab he

end OMA.R_oeis_a109095_R1_H2_R1_H2_R1_H3_R1
