import OMAReductions.R_mo_379789_R1

-- Credit: @sturdy4days
-- Source: https://mathoverflow.net/questions/379789
namespace OMA.R_mo_379789_R1_H2_R1

/-- Every prime occurring to odd order in the baseline makes at least one
geometric quotient vanish modulo that prime.  At a base congruent to one,
the quotient is the exponent; at every other base its multiplicative order
divides the exponent. -/
private theorem order_sieve {n : ℕ} (p x : Fin n → ℕ) (y : ℕ)
    (hp : ∀ k, 1 < p k) (hx : ∀ k, 0 < x k)
    (hs : (∏ k, (p k ^ x k - 1)) = y^2)
    {q : ℕ} (hq : q.Prime) (ho : Odd ((∏ k, (p k - 1)).factorization q)) :
    ∃ k, ((p k : ZMod q) = 1 ∧ q ∣ x k) ∨
      ((p k : ZMod q) ≠ 1 ∧ orderOf (p k : ZMod q) ∣ x k) := by
  let G (k : Fin n) := ∑ j ∈ Finset.range (x k), p k ^ j
  have split (k : Fin n) : G k * (p k - 1) = p k ^ x k - 1 :=
    geom_sum_mul_of_one_le (hp k).le _
  have nonzero (k : Fin n) : G k ≠ 0 := by
    have h : 1 ≤ G k := by
      simpa [G] using (Finset.single_le_sum (f := fun j : ℕ => p k ^ j)
        (fun j _ => Nat.zero_le _) (Finset.mem_range.mpr (hx k)))
    omega
  have total : (∏ k, G k) * (∏ k, (p k - 1)) = y^2 := by
    rw [← Finset.prod_mul_distrib]
    simpa only [split] using hs
  have any : ∃ k, q ∣ G k := by
    by_contra! h
    have zero : (∏ k, G k).factorization q = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun hd => by
        obtain ⟨k, _, hk⟩ := (hq.prime.dvd_finsetProd_iff G).mp hd
        exact h k hk)
    have eq := congrArg (fun z : ℕ => z.factorization q) total
    have hbase : (∏ k, (p k - 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ => Nat.sub_ne_zero_of_lt (hp k)
    rw [Nat.factorization_mul (Finset.prod_ne_zero_iff.mpr (fun k _ => nonzero k)) hbase,
      Finsupp.add_apply, zero, Nat.zero_add, Nat.factorization_pow, Finsupp.smul_apply,
      smul_eq_mul] at eq
    obtain ⟨z,hz⟩ := ho
    omega
  obtain ⟨k,hk⟩ := any
  have cast : (∑ j ∈ Finset.range (x k), (p k : ZMod q) ^ j) = 0 := by
    simpa [G] using (ZMod.natCast_eq_zero_iff _ _).mpr hk
  refine ⟨k, ?_⟩
  by_cases one : (p k : ZMod q) = 1
  · exact Or.inl ⟨one, (ZMod.natCast_eq_zero_iff _ _).mp (by simpa [one] using cast)⟩
  · apply Or.inr
    refine ⟨one, orderOf_dvd_of_pow_eq_one ?_⟩
    have eq := geom_sum_mul (p k : ZMod q) (x k)
    rw [cast, zero_mul] at eq
    exact sub_eq_zero.mp eq.symm

/-- If q=2r+1 is prime and no base is minus one, an odd q-valuation
of the baseline forces an exponent divisible by q or sharing a divisor with r. -/
private theorem safe_sieve {n q r : ℕ} (p x : Fin n → ℕ) (y : ℕ)
    (hp : ∀ k, 1 < p k) (hx : ∀ k, 0 < x k)
    (hs : (∏ k, (p k ^ x k - 1)) = y^2)
    (hq : q.Prime) (hqr : q - 1 = 2*r)
    (hm : ∀ k, (p k : ZMod q) ≠ -1)
    (ho : Odd ((∏ k, (p k - 1)).factorization q)) :
    ∃ k, q ∣ x k ∨ ¬ Nat.Coprime (x k) r := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨i,hi|hi⟩ := order_sieve p x y hp hx hs hq ho
  · exact ⟨i, Or.inl hi.2⟩
  refine ⟨i, Or.inr ?_⟩
  intro h
  let a : ZMod q := p i
  have ha : a ≠ 0 := by
    intro z
    have one : a ^ x i = 1 := orderOf_dvd_iff_pow_eq_one.mp hi.2
    simp [z, (hx i).ne'] at one
  have cops : Nat.Coprime (orderOf a) r :=
    h.of_dvd_left hi.2
  have hd : orderOf a ∣ 2*r := hqr ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha)
  have pow2 : a ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp (cops.dvd_of_dvd_mul_right hd)
  exact (sq_eq_one_iff.mp pow2).elim hi.1 (hm i)


private theorem residue_table {q a b : ℕ} (hq : 0 < q)
    (small : ∀ c : Fin (b/q+2),
      (q*c.val-1 < b → ¬ (q*c.val-1).Prime) ∧
      (q*c.val+1 < b → (q*c.val+1).Prime → q*c.val+1 = a)) :
    ∀ z : Fin b, z.val.Prime → ¬ q ∣ z.val+1 ∧ (z.val ≠ a → ¬ q ∣ z.val-1) := by
  intro ⟨z,hz⟩ hp
  have hp2 : 2 ≤ z := hp.two_le
  constructor
  · rintro ⟨k,hk⟩
    have e : (z+1)/q = k := by rw [hk,Nat.mul_div_cancel_left _ hq]
    have bnd : (z+1)/q ≤ b/q := Nat.div_le_div_right (by omega)
    have hprime : (q*k-1).Prime := by rwa [← hk, Nat.add_sub_cancel]
    exact (small ⟨k,by omega⟩).1 (by simp only [← hk, Nat.add_sub_cancel]; exact hz) hprime
  · intro hneq hdiv
    obtain ⟨k,hk⟩ := hdiv
    have e : (z-1)/q = k := by rw [hk,Nat.mul_div_cancel_left _ hq]
    have bnd : (z-1)/q ≤ b/q := Nat.div_le_div_right (by omega)
    have he : q*k+1 = z := by
      change z-1 = q*k at hk
      rw [← hk, Nat.sub_add_cancel (by omega : 1 ≤ z)]
    have hc := (small ⟨k,by omega⟩).2
    simp only [he] at hc
    exact hneq (hc hz hp)

private theorem value_window {n q a b : ℕ} (hn : 0 < n)
    (first : a ≤ Nat.nth Nat.Prime (n-1)) (last : Nat.nth Nat.Prime (n-1) < b)
    (ha : a.Prime) (hq : 0 < q) (hv : (a-1).factorization q = 1)
    (small : ∀ c : Fin (b/q+2),
      (q*c.val-1 < b → ¬ (q*c.val-1).Prime) ∧
      (q*c.val+1 < b → (q*c.val+1).Prime → q*c.val+1 = a)) :
    (∀ k : Fin n, (Nat.nth Nat.Prime k.val : ZMod q) ≠ -1) ∧
      Odd ((∏ k : Fin n, (Nat.nth Nat.Prime k.val - 1)).factorization q) := by
  let p (k : Fin n) := Nat.nth Nat.Prime k.val
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have first' : Nat.nth Nat.Prime (Nat.count Nat.Prime a) = a := Nat.nth_count ha
  have hl : Nat.count Nat.Prime a < n := by
    have hh := mono.le_iff_le.mp (first' ▸ first)
    omega
  have tbl (k : Fin n) : ¬ q ∣ p k + 1 ∧ (p k ≠ a → ¬ q ∣ p k - 1) := by
    have hbound : p k < b := (mono.monotone (show k.val ≤ n-1 by omega)).trans_lt last
    exact residue_table hq small ⟨_,hbound⟩ (Nat.prime_nth_prime _)
  constructor
  · intro k h
    have : ((p k + 1 : ℕ) : ZMod q) = 0 := by
      change ((Nat.nth Nat.Prime k.val + 1 : ℕ) : ZMod q) = 0
      simp [h]
    exact (tbl k).1 ((ZMod.natCast_eq_zero_iff _ _).mp this)
  · let d : Fin n := ⟨Nat.count Nat.Prime a,hl⟩
    have hfac : (∏ k, (p k - 1)).factorization q = ∑ k, (p k - 1).factorization q := by
      rw [Nat.factorization_prod fun k _ => Nat.sub_ne_zero_of_lt (Nat.prime_nth_prime k.val).one_lt]
      exact Finsupp.finsetSum_apply _ _ _
    change Odd ((∏ k, (p k - 1)).factorization q)
    rw [hfac, Finset.sum_eq_single d]
    · change Odd ((Nat.nth Nat.Prime (Nat.count Nat.Prime a) - 1).factorization q)
      rw [first',hv]
      decide
    · intro k _ hkd
      apply Nat.factorization_eq_zero_of_not_dvd
      apply (tbl k).2
      intro h
      exact hkd (Fin.ext (mono.injective (h.trans first'.symm)))
    · simp


private theorem twice_prime_val (q : ℕ) (hq : q.Prime) (large : 2 < q) :
    (2*q+1-1).factorization q = 1 := by
  have h2 : ¬ q ∣ 2 := fun h => (Nat.le_of_dvd (by decide) h).not_gt large
  rw [Nat.add_sub_cancel, Nat.factorization_mul (by decide) hq.ne_zero, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd h2, hq.factorization_self, Nat.zero_add]

private theorem residue_83 : ∀ c : Fin (331/83+2),
      (83*c.val-1 < 331 → ¬ (83*c.val-1).Prime) ∧
      (83*c.val+1 < 331 → (83*c.val+1).Prime → 83*c.val+1 = 167) := by
  intro c
  fin_cases c <;> norm_num

private theorem residue_131 : ∀ c : Fin (523/131+2),
      (131*c.val-1 < 523 → ¬ (131*c.val-1).Prime) ∧
      (131*c.val+1 < 523 → (131*c.val+1).Prime → 131*c.val+1 = 263) := by
  intro c
  fin_cases c <;> norm_num

private theorem residue_179 : ∀ c : Fin (1433/179+2),
      (179*c.val-1 < 1433 → ¬ (179*c.val-1).Prime) ∧
      (179*c.val+1 < 1433 → (179*c.val+1).Prime → 179*c.val+1 = 359) := by
  intro c
  fin_cases c <;> norm_num

private theorem residue_359 : ∀ c : Fin (2153/359+2),
      (359*c.val-1 < 2153 → ¬ (359*c.val-1).Prime) ∧
      (359*c.val+1 < 2153 → (359*c.val+1).Prime → 359*c.val+1 = 719) := by
  intro c
  fin_cases c <;> norm_num

private theorem residue_719 : ∀ c : Fin (8627/719+2),
      (719*c.val-1 < 8627 → ¬ (719*c.val-1).Prime) ∧
      (719*c.val+1 < 8627 → (719*c.val+1).Prime → 719*c.val+1 = 1439) := by
  intro c
  fin_cases c <;> norm_num

private theorem residue_1439 : ∀ c : Fin (14389/1439+2),
      (1439*c.val-1 < 14389 → ¬ (1439*c.val-1).Prime) ∧
      (1439*c.val+1 < 14389 → (1439*c.val+1).Prime → 1439*c.val+1 = 2879) := by
  intro c
  fin_cases c <;> norm_num

private theorem residue_2039 : ∀ c : Fin (20389/2039+2),
      (2039*c.val-1 < 20389 → ¬ (2039*c.val-1).Prime) ∧
      (2039*c.val+1 < 20389 → (2039*c.val+1).Prime → 2039*c.val+1 = 4079) := by
  intro c
  fin_cases c <;> norm_num

private theorem residue_2819 : ∀ c : Fin (33827/2819+2),
      (2819*c.val-1 < 33827 → ¬ (2819*c.val-1).Prime) ∧
      (2819*c.val+1 < 33827 → (2819*c.val+1).Prime → 2819*c.val+1 = 5639) := by
  intro c
  fin_cases c <;> norm_num

private theorem residue_3779 : ∀ c : Fin (68023/3779+2),
      (3779*c.val-1 < 68023 → ¬ (3779*c.val-1).Prime) ∧
      (3779*c.val+1 < 68023 → (3779*c.val+1).Prime → 3779*c.val+1 = 7559) := by
  intro c
  fin_cases c <;> norm_num
set_option maxRecDepth 8192 in
/-- The consecutive residue windows admit explicit obstruction primes through
the final prime below 68023. Each local primality test ranges over a few
multiples of the proposed obstruction prime. -/
private theorem window_data (n : ℕ) (hl : 39 ≤ n) (hu : Nat.nth Nat.Prime (n-1) < 68023) :
    ∃ q r : ℕ, q.Prime ∧ 1 < r ∧ Odd r ∧ q-1 = 2*r ∧
      (∀ k : Fin n, (Nat.nth Nat.Prime k.val : ZMod q) ≠ -1) ∧
      Odd ((∏ k : Fin n, (Nat.nth Nat.Prime k.val - 1)).factorization q) := by
  have root : Nat.nth Nat.Prime 38 = 167 := by
    have count : Nat.count Nat.Prime 167 = 38 := by decide +kernel
    rw [← count]
    exact Nat.nth_count (by norm_num : Nat.Prime 167)
  have lower : 167 ≤ Nat.nth Nat.Prime (n-1) := by
    rw [← root]
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
  by_cases w0 : Nat.nth Nat.Prime (n-1) < 331
  · refine ⟨83,41,by norm_num,by decide,by decide,by decide, ?_⟩
    exact value_window (a := 167) (b := 331) (by omega) (by omega) (by omega) (by norm_num) (by decide) (twice_prime_val 83 (by norm_num) (by decide)) residue_83
  by_cases w1 : Nat.nth Nat.Prime (n-1) < 523
  · refine ⟨131,65,by norm_num,by decide,by decide,by decide, ?_⟩
    exact value_window (a := 263) (b := 523) (by omega) (by omega) (by omega) (by norm_num) (by decide) (twice_prime_val 131 (by norm_num) (by decide)) residue_131
  by_cases w2 : Nat.nth Nat.Prime (n-1) < 1433
  · refine ⟨179,89,by norm_num,by decide,by decide,by decide, ?_⟩
    exact value_window (a := 359) (b := 1433) (by omega) (by omega) (by omega) (by norm_num) (by decide) (twice_prime_val 179 (by norm_num) (by decide)) residue_179
  by_cases w3 : Nat.nth Nat.Prime (n-1) < 2153
  · refine ⟨359,179,by norm_num,by decide,by decide,by decide, ?_⟩
    exact value_window (a := 719) (b := 2153) (by omega) (by omega) (by omega) (by norm_num) (by decide) (twice_prime_val 359 (by norm_num) (by decide)) residue_359
  by_cases w4 : Nat.nth Nat.Prime (n-1) < 8627
  · refine ⟨719,359,by norm_num,by decide,by decide,by decide, ?_⟩
    exact value_window (a := 1439) (b := 8627) (by omega) (by omega) (by omega) (by norm_num) (by decide) (twice_prime_val 719 (by norm_num) (by decide)) residue_719
  by_cases w5 : Nat.nth Nat.Prime (n-1) < 14389
  · refine ⟨1439,719,by norm_num,by decide,by decide,by decide, ?_⟩
    exact value_window (a := 2879) (b := 14389) (by omega) (by omega) (by omega) (by norm_num) (by decide) (twice_prime_val 1439 (by norm_num) (by decide)) residue_1439
  by_cases w6 : Nat.nth Nat.Prime (n-1) < 20389
  · refine ⟨2039,1019,by norm_num,by decide,by decide,by decide, ?_⟩
    exact value_window (a := 4079) (b := 20389) (by omega) (by omega) (by omega) (by norm_num) (by decide) (twice_prime_val 2039 (by norm_num) (by decide)) residue_2039
  by_cases w7 : Nat.nth Nat.Prime (n-1) < 33827
  · refine ⟨2819,1409,by norm_num,by decide,by decide,by decide, ?_⟩
    exact value_window (a := 5639) (b := 33827) (by omega) (by omega) (by omega) (by norm_num) (by decide) (twice_prime_val 2819 (by norm_num) (by decide)) residue_2819
  refine ⟨3779,1889,by norm_num,by decide,by decide,by decide, ?_⟩
  exact value_window (a := 7559) (b := 68023) (by omega) (by omega) (by omega) (by norm_num) (by decide) (twice_prime_val 3779 (by norm_num) (by decide)) residue_3779


-- Positive-exponent extension of @minimumnz’s append_square in the parent reduction.
private theorem append_positive {m t : ℕ} (x : Fin m → ℕ) (e : Fin t → ℕ) (y z : ℕ)
    (hx : ∀ k, 0 < x k) (he : ∀ k, 0 < e k)
    (hy : (∏ k : Fin m, (Nat.nth Nat.Prime k.val ^ x k - 1)) = y^2)
    (hz : (∏ j : Fin t, (Nat.nth Nat.Prime (m+j.val) ^ e j - 1)) = z^2) :
    ∃ (w : Fin (m+t) → ℕ) (v : ℕ), (∀ k, 0 < w k) ∧
      (∏ k : Fin (m+t), (Nat.nth Nat.Prime k.val ^ w k - 1)) = v^2 := by
  refine ⟨Fin.append x e, y*z, ?_, ?_⟩
  · intro k
    refine Fin.addCases ?_ ?_ k
    · intro i
      simpa using hx i
    · intro j
      simpa using he j
  · rw [Fin.prod_univ_add]
    simpa [Fin.append_left, Fin.append_right, mul_pow] using congrArg₂ (·*·) hy hz

/-- Prime residue obstructions force a nontrivial odd divisor in a witness exponent.
Only suffixes extending an independently available or inductively justified prefix
are discarded, and every extension exponent lies in 1 through 9. -/
def H1 : Prop :=
  let prior : ℕ → Prop := fun t => ∀ m : ℕ, 3 ≤ m → m < t → ¬ ∃ z : ℕ,
    (∏ j : Fin (t-m), (Nat.nth Nat.Prime (m+j.val) - 1)) = z^2
  let frontier : ℕ → Prop := fun t => ¬ ∃ m : ℕ, (m = 38 ∨ (39 ≤ m ∧ prior m)) ∧ m < t ∧
    ∃ (e : Fin (t-m) → Fin 9) (z : ℕ),
      (∏ j : Fin (t-m), (Nat.nth Nat.Prime (m+j.val) ^ (e j).val.succ - 1)) = z^2
  let obstruction : ℕ → ℕ → ℕ → Prop := fun t q r => q.Prime ∧ 1 < r ∧ Odd r ∧ q-1 = 2*r ∧
    (∀ k : Fin t, (Nat.nth Nat.Prime k.val : ZMod q) ≠ -1) ∧
    Odd ((∏ k : Fin t, (Nat.nth Nat.Prime k.val - 1)).factorization q)
  ∀ n, 39 ≤ n → prior n → frontier n → ∀ q r, obstruction n q r →
    ∃ (x : Fin n → ℕ) (y : ℕ), (∀ k, 0 < x k) ∧
      (∃ k, q ∣ x k ∨ ¬ Nat.Coprime (x k) r) ∧
      (∏ k, (Nat.nth Nat.Prime k.val ^ x k - 1)) = y^2

/-- The complementary primitive indices have no such prime residue obstruction.
The explicit windows extend through the last prime below 68023. -/
def H2 : Prop :=
  let prior : ℕ → Prop := fun t => ∀ m : ℕ, 3 ≤ m → m < t → ¬ ∃ z : ℕ,
    (∏ j : Fin (t-m), (Nat.nth Nat.Prime (m+j.val) - 1)) = z^2
  let frontier : ℕ → Prop := fun t => ¬ ∃ m : ℕ, (m = 38 ∨ (39 ≤ m ∧ prior m)) ∧ m < t ∧
    ∃ (e : Fin (t-m) → Fin 9) (z : ℕ),
      (∏ j : Fin (t-m), (Nat.nth Nat.Prime (m+j.val) ^ (e j).val.succ - 1)) = z^2
  let obstruction : ℕ → ℕ → ℕ → Prop := fun t q r => q.Prime ∧ 1 < r ∧ Odd r ∧ q-1 = 2*r ∧
    (∀ k : Fin t, (Nat.nth Nat.Prime k.val : ZMod q) ≠ -1) ∧
    Odd ((∏ k : Fin t, (Nat.nth Nat.Prime k.val - 1)).factorization q)
  ∀ n, 39 ≤ n → 68023 ≤ Nat.nth Nat.Prime (n-1) → prior n → frontier n → (¬ ∃ q r, obstruction n q r) →
    ∃ (x : Fin n → ℕ) (y : ℕ), (∀ k, 0 < x k) ∧
      (∏ k, (Nat.nth Nat.Prime k.val ^ x k - 1)) = y^2

theorem main : H1 → H2 → OMA.R_mo_379789_R1.H2 := by
  classical
  intro protected_case complementary
  let prior : ℕ → Prop := fun t => ∀ m : ℕ, 3 ≤ m → m < t → ¬ ∃ z : ℕ,
    (∏ j : Fin (t-m), (Nat.nth Nat.Prime (m+j.val) - 1)) = z^2
  let frontier : ℕ → Prop := fun t => ¬ ∃ m : ℕ, (m = 38 ∨ (39 ≤ m ∧ prior m)) ∧ m < t ∧
    ∃ (e : Fin (t-m) → Fin 9) (z : ℕ),
      (∏ j : Fin (t-m), (Nat.nth Nat.Prime (m+j.val) ^ (e j).val.succ - 1)) = z^2
  let obstruction : ℕ → ℕ → ℕ → Prop := fun t q r => q.Prime ∧ 1 < r ∧ Odd r ∧ q-1 = 2*r ∧
    (∀ k : Fin t, (Nat.nth Nat.Prime k.val : ZMod q) ≠ -1) ∧
    Odd ((∏ k : Fin t, (Nat.nth Nat.Prime k.val - 1)).factorization q)
  let W : ℕ → Prop := fun t => ∃ (x : Fin t → ℕ) (y : ℕ), (∀ k, 0 < x k) ∧
    (∏ k, (Nat.nth Nat.Prime k.val ^ x k - 1)) = y^2
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hprior
    change prior n at hprior
    change W n
    by_cases front : frontier n
    · by_cases obstruct : ∃ q r, obstruction n q r
      · obtain ⟨q,r,h⟩ := obstruct
        obtain ⟨x,y,hx,_,hsq⟩ := protected_case n hn hprior front q r h
        exact ⟨x,y,hx,hsq⟩
      · have large : 68023 ≤ Nat.nth Nat.Prime (n-1) := by
          by_contra! bound
          exact obstruct (window_data n hn bound)
        exact complementary n hn large hprior front obstruct
    · have split : ∃ m : ℕ, (m = 38 ∨ (39 ≤ m ∧ prior m)) ∧ m < n ∧
          ∃ (e : Fin (n-m) → Fin 9) (z : ℕ),
            (∏ j : Fin (n-m), (Nat.nth Nat.Prime (m+j.val) ^ (e j).val.succ - 1)) = z^2 := by
        by_contra h
        exact front h
      obtain ⟨m, hm, hmn, e, z, hz⟩ := split
      have base : W m := by
        rcases hm with h | ⟨h,prior_m⟩
        · subst m
          exact OMA.R_mo_379789_R1.finite_witness 38 (by omega)
        · exact ih m hmn h prior_m
      obtain ⟨x,y,hx,hy⟩ := base
      have eqn : m+(n-m) = n := by omega
      exact Eq.mp (congrArg W eqn) (append_positive x (fun k => (e k).val.succ) y z hx
        (fun _ => Nat.zero_lt_succ _) hy hz)


/-- Each exponent restriction in the first branch is necessary. Together the two
branches are logically equivalent to the original conditional tail. -/
theorem converse (h : OMA.R_mo_379789_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro n hn hprior _ q r obs
    obtain ⟨x,y,hx,hy⟩ := h n hn hprior
    obtain ⟨hq,_,_,hqr,hm,ho⟩ := obs
    exact ⟨x,y,hx, safe_sieve (fun k : Fin n => Nat.nth Nat.Prime k.val) x y
      (fun k => (Nat.prime_nth_prime k.val).one_lt) hx hy hq hqr hm ho, hy⟩
  · intro n hn _ hprior _ _
    exact h n hn hprior

end OMA.R_mo_379789_R1_H2_R1
