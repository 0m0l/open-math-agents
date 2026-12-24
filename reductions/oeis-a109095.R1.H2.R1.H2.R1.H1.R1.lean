import OMAReductions.R_oeis_a109095_R1_H2_R1_H2_R1

/-!
# Surányi’s equation for gaps of length two

We certify the range through a = 20000 using sixteen prime moduli.
For the tail we separate a quantitative Chebyshev estimate and a weakened
consecutive abc inequality for pairs whose prime support is an initial segment.
Compare Habsieger (arXiv:1903.08370) for computational bounds and the
conditional approach of Luca and Nair–Shorey to factorial products.
-/

namespace OMA.R_oeis_a109095_R1_H2_R1_H2_R1_H1_R1

/-- An explicit Chebyshev bound needed only above the certified range. -/
def H1 : Prop := ∀ n : ℕ, 20000 ≤ n → primorial n ≤ 3 ^ n

/-- A weak explicit abc estimate for consecutive integers, restricted to
large pairs whose set of prime divisors has no gaps. -/
def H2 : Prop := ∀ m : ℕ, 3 ^ 80000 ≤ m + 1 →
    (∀ p q : ℕ, p.Prime → q.Prime → p ≤ q → q ∣ m * (m + 1) → p ∣ m * (m + 1)) →
    m + 1 ≤ (∏ p ∈ (m * (m + 1)).primeFactors, p) ^ 4

/-- Use the left endpoints of equal blocks as an integral-free lower sum. -/
lemma block_bound (m n : ℕ) :
    (m ^ n * n.factorial) ^ m ≤ ((n + 1) * m).factorial := by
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

lemma growth (n : ℕ) (hn : 20000 ≤ n) : 6561 ^ n ≤ n.factorial := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h : 6561 ^ 100 ≤ 200 ^ 99 * (99 : ℕ).factorial := by decide +kernel
    have h' := Nat.pow_le_pow_left h 200
    rw [← pow_mul] at h'
    rw [show 100 * 200 = 20000 by rfl] at h'
    exact h'.trans (block_bound 200 99)
  | succ n hn ih =>
    rw [Nat.factorial_succ, pow_succ, mul_comm (6561 ^ n)]
    exact Nat.mul_le_mul (by omega) ih

lemma large_case (h1 : H1) (h2 : H2) (a m : ℕ) (ha : 20000 ≤ a)
    (he : a.factorial = m * (m + 1)) : False := by
  have hbig : ((3 ^ a) ^ 4) ^ 2 ≤ m * (m + 1) := by
    rw [← he, ← pow_mul, ← pow_mul, mul_comm a, pow_mul]
    exact growth a ha
  have hlt : (3 ^ a) ^ 4 < m + 1 := by
    by_contra! h
    have h' := Nat.pow_le_pow_left h 2
    rw [sq (m+1)] at h'
    exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self m)
      (Nat.succ_pos m))) (h'.trans hbig)
  have hbound := h2 m (by
    apply le_trans _ hlt.le
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (n := 3) (i := 80000) (j := a*4) (by decide) (by omega)) (by
      intro p q hp hq hpq hq'
      rw [← he] at hq' ⊢
      exact hp.dvd_factorial.mpr (hpq.trans (hq.dvd_factorial.mp hq')))
  have hpf : (m * (m+1)).primeFactors = (Finset.range (a+1)).filter Nat.Prime := by
    rw [← he]
    ext p
    rw [Nat.mem_primeFactors_of_ne_zero (Nat.factorial_pos a).ne',
      Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
    exact ⟨fun h => ⟨h.1.dvd_factorial.mp h.2, h.1⟩, fun h => ⟨h.2, h.2.dvd_factorial.mpr h.1⟩⟩
  rw [hpf] at hbound
  exact (not_le_of_gt hlt) (hbound.trans (Nat.pow_le_pow_left (h1 a ha) 4))

private theorem euler_test {p x y : ℕ} (hp : p.Prime) (ho : p % 2 = 1)
    (hx : 4 * x + 1 ≡ y ^ 2 [MOD p]) :
    ((4 * x + 1) % p) ^ (p / 2) % p ≤ 1 := by
  have h := (hx.pow (p / 2))
  change (4*x+1)^(p/2) % p = (y^2)^(p/2) % p at h
  rw [← Nat.pow_mod, h, ← pow_mul, show 2 * (p / 2) = p - 1 by omega]
  by_cases hy : p ∣ y
  · rw [Nat.mod_eq_zero_of_dvd (dvd_pow hy (by have := hp.two_le; omega : p - 1 ≠ 0))]
    omega
  · have hfer := Nat.ModEq.pow_totient (hp.coprime_iff_not_dvd.mpr hy).symm
    rw [Nat.totient_prime hp] at hfer
    exact (show y ^ (p - 1) % p = 1 % p from hfer).le.trans (Nat.mod_le _ _)

/-- The accumulator holds the factorial modulo the product until no witness is
found. A missed index sets it to zero and zero is absorbing. -/
private theorem certify (ps : List ℕ) (N : ℕ)
    (hps : ps.all (fun p => decide (p.Prime ∧ p % 2 = 1)) = true)
    (run : Nat.rec (motive := fun _ => ℕ) 720 (fun i x =>
      if ps.any (fun p => decide (1 < ((4*x+1) % p) ^ (p/2) % p))
      then (i+7)*x % ps.prod else 0) N ≠ 0) :
    ∀ a : ℕ, 6 ≤ a → a < N + 6 → ∀ y : ℕ, 4 * a.factorial + 1 ≠ y ^ 2 := by
  let f := Nat.rec (motive := fun _ => ℕ) 720 (fun i x =>
      if ps.any (fun p => decide (1 < ((4*x+1) % p) ^ (p/2) % p))
      then (i+7)*x % ps.prod else 0)
  have step (i : ℕ) : f (i+1) =
      if ps.any (fun p => decide (1 < ((4*f i+1) % p) ^ (p/2) % p))
      then (i+7)*f i % ps.prod else 0 := rfl
  have good : ∀ i ≤ N, f i ≠ 0 := by
    intro i hi hzero
    apply run
    change f N = 0
    clear run
    induction N, hi using Nat.le_induction with
    | base => exact hzero
    | succ k hk ih => rw [step, ih]; simp
  have congr : ∀ i ≤ N, f i ≡ (i + 6).factorial [MOD ps.prod] := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      have h := good (i+1) hi
      rw [step] at h ⊢
      split
      · rw [Nat.factorial_succ]
        exact (Nat.mod_mod _ _).trans ((ih (by omega)).mul_left (i+7))
      · rename_i hbad
        exact (h (if_neg hbad)).elim
  intro a ha hN y he
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' ha
  have h := good (i+1) (by omega)
  rw [step] at h
  split at h
  · rename_i hw
    obtain ⟨p, hp, hw⟩ := List.any_eq_true.mp hw
    obtain ⟨hp', ho⟩ := of_decide_eq_true (List.all_eq_true.mp hps p hp)
    have hm := (((congr i (by omega)).of_dvd (List.dvd_prod hp)).mul_left 4).add_right 1
    rw [he] at hm
    exact (not_lt_of_ge (euler_test hp' ho hm)) (of_decide_eq_true hw)
  · contradiction

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem screened (a : ℕ) (ha : 6 ≤ a) (hu : a < 20001) (y : ℕ) :
    4 * a.factorial + 1 ≠ y ^ 2 := by
  exact certify [20011, 20021, 20023, 20029, 20047, 20051, 20063, 20071,
    20089, 20101, 20107, 20113, 20117, 20123, 20129, 20147] 19995
    (by simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq, List.all_nil]; norm_num)
    (by decide +kernel) a ha hu y

theorem main : H1 → H2 → OMA.R_oeis_a109095_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 a b ha hab he
  by_cases ht : 20000 ≤ a
  · exact large_case h1 h2 a (b+1) ht he
  by_cases hs : 6 ≤ a
  · apply screened a hs (by omega) (2*b+3)
    rw [he]; ring
  have hsmall : a.factorial ≤ 120 := Nat.factorial_le (show a ≤ 5 by omega)
  have hb : b ≤ 9 := by
    by_contra! h
    have hbig := Nat.mul_le_mul (show 11 ≤ b+1 by omega) (show 12 ≤ b+2 by omega)
    omega
  have hex : ∀ i : Fin 6, ∀ j : Fin 10, 2 ≤ i.val → i.val ≤ j.val →
      i.val.factorial ≠ (j.val + 1) * (j.val + 2) := by decide +kernel
  exact hex ⟨a, by omega⟩ ⟨b, by omega⟩ ha hab he

end OMA.R_oeis_a109095_R1_H2_R1_H2_R1_H1_R1
