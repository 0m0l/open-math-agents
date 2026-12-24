import OMAReductions.R_oeis_a373421_R2
import Mathlib

-- Step oeis-a373421.R2.H1: hypothesis H1 of reduction oeis-a373421.R2 (the range checked in OEIS A373421)
-- Credit: @TataSatyaPratheek

/-!
# Up to 10^8, the largest integer that is not practical plus pentagonal is 2671

Target (`reductions/oeis-a373421.R2.lean`):
`def H1 : Prop := IsGreatest {n : ℕ | 0 < n ∧ n ≤ 10^8 ∧ ¬ IsRepresentable n} 2671`.

* `2671` is not representable: for `k < 43` the number `2671 - polygonal k` has a divisor larger than one plus
  the sum of its smaller divisors, so it is not practical.
* Every `2671 < n ≤ 10^8` is representable. The interval is cut into 48 ranges `(N0, N1]`. In a range, a class
  `n ≡ r (mod L)` is settled by one modulus `M = 2^a 3^b` dividing `L` and one index `k` with
  `polygonal k ≤ N0`, `polygonal k ≡ r (mod M)` and `N1 ≤ polygonal k + M (σ(M) + 1)`: then
  `n - polygonal k` is a positive multiple `M q` with `q ≤ σ(M) + 1`, which is practical by Margenstern's lemma.
  Classes that no modulus settles are split modulo `2 L` or `3 L`; below the last modulus `L > N1` a class is a
  single number, and the few that remain get an explicit `k` and a factor chain for `n - polygonal k`
  (each factor at most twice the product before it).
  The index `k` is not searched: even and odd pentagonal indices are permutation polynomials modulo `2^a 3^b`,
  and their roots lift from `L` to `2 L`, `3 L` by one step of `u ↦ 6 u² - r`; the candidate is then checked.

Everything is `decide +kernel` on `ℕ`/`Bool` with structural recursion (kernel reduction only).

Credits. Margenstern's product lemma (`practical_mul`), `practical_smooth` and `complete_divisors` are taken from
the imported reduction file (by @minimumnz, reusing @jh005479-sudo and @timzbinden08-afk); its header also
describes sieving residues modulo `2^a 3^b` with even pentagonal indices, which is the starting point here.
Statement and conjecture: Somu and Tran (2024), OEIS A373421. The statement for all `n > 2671` is proved on
main in `proofs/oeis-a373421.R1.H2.lean` (@chenran818); that proof was not used: the certificate below (both
index parities, exact `σ(2^a 3^b)`, the residue tree and its tables) was computed and written independently.
-/

namespace OMA.A373421Step

open Finset OMA.S_oeis_a373421 OMA.R_oeis_a373421_R2.PracticalPentagonal

/-! ## Practical numbers used by the certificates -/

private lemma two_le_sigma {m : ℕ} (hm : IsPractical m) : 2 * m ≤ ∑ d ∈ m.divisors, d + 1 := by
  obtain ⟨T, hT, hsum⟩ := hm.2 (m - 1) (Nat.sub_le _ _)
  have hpos := hm.1
  have hsub : T ⊆ m.properDivisors := by
    intro d hd
    have hdle : d ≤ ∑ i ∈ T, i :=
      Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) hd
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mem_divisors (hT hd), by omega⟩
  have h2 : ∑ i ∈ T, i ≤ ∑ i ∈ m.properDivisors, i :=
    Finset.sum_le_sum_of_subset (f := fun i : ℕ => i) hsub
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private lemma two_geom (n : ℕ) : ∑ k ∈ range n, 2 ^ k = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have := Nat.one_le_two_pow (n := n)
    omega

private lemma three_geom (n : ℕ) : ∑ k ∈ range n, 3 ^ k = (3 ^ n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have h1 : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by norm_num)
    have h2 : (3 ^ n - 1) % 2 = 0 := by
      have : 3 ^ n % 2 = 1 := by rw [Nat.pow_mod]; simp
      omega
    omega

/-- The sum of the divisors of `2 ^ a * 3 ^ b`. -/
private def sig (a b : ℕ) : ℕ := (2 ^ (a + 1) - 1) * ((3 ^ (b + 1) - 1) / 2)

private lemma sigma_eq (a b : ℕ) : ∑ d ∈ (2 ^ a * 3 ^ b).divisors, d = sig a b := by
  have hc : Nat.Coprime (2 ^ a) (3 ^ b) := Nat.Coprime.pow a b (by norm_num)
  rw [Nat.Coprime.sum_divisors_mul hc, ← ArithmeticFunction.sigma_one_apply,
    ← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two,
    ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_three, two_geom, three_geom, sig]

/-- A chain `1, f₁, f₁ f₂, …` in which every new factor is at most twice the product so far; the value is the
final product, or `0` if the chain is not of this form. -/
private def chain : List ℕ → ℕ → ℕ
  | [], m => m
  | f :: fs, m => bif Nat.ble 1 f && Nat.ble f (2 * m) then chain fs (m * f) else 0

private lemma chain_sound : ∀ (fs : List ℕ) (m : ℕ), IsPractical m → 0 < chain fs m →
    IsPractical (chain fs m) := by
  intro fs
  induction fs with
  | nil => intro m hm _; exact hm
  | cons f fs ih =>
    intro m hm h
    simp only [chain] at h ⊢
    cases hc : (Nat.ble 1 f && Nat.ble f (2 * m)) with
    | false => simp only [hc, cond_false] at h; exact absurd h (lt_irrefl 0)
    | true =>
      simp only [hc, cond_true] at h ⊢
      rw [Bool.and_eq_true] at hc
      exact ih _ (practical_mul hm (Nat.le_of_ble_eq_true hc.1)
        (le_trans (Nat.le_of_ble_eq_true hc.2) (two_le_sigma hm))) h

/-- A multiple `M q` of a practical `M` with `q ≤ σ(M) + 1`, added to a pentagonal number. -/
private lemma cover {M Q k n : ℕ} (hM : IsPractical M) (hQ : Q ≤ ∑ d ∈ M.divisors, d + 1)
    (h1 : polygonal k < n) (h2 : n ≤ polygonal k + M * Q) (h3 : n % M = polygonal k % M) :
    IsRepresentable n := by
  have hdvd : M ∣ n - polygonal k := (Nat.modEq_iff_dvd' h1.le).mp h3.symm
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with rfl | h
    · omega
    · exact h
  have hqQ : q ≤ Q := by
    have : M * q ≤ M * Q := by omega
    exact Nat.le_of_mul_le_mul_left this hM.1
  exact ⟨M * q, k, practical_mul hM hq0 (hqQ.trans hQ), by omega⟩

/-! ## The residue-tree sieve

The checker is written with the kernel-accelerated `Nat` primitives directly (`Nat.add`, `Nat.mod`, …); the lemmas
`pent_eq`, `test_iff`, `emptyCls_eq` translate back. -/

private def pent (k : ℕ) : ℕ := Nat.div (Nat.mul k (Nat.sub (Nat.mul 3 k) 1)) 2

private lemma pent_eq (k : ℕ) : pent k = polygonal k := rfl

private lemma pent_mono {j k : ℕ} (h : j ≤ k) : pent j ≤ pent k := by
  rw [pent_eq, pent_eq]
  unfold polygonal
  exact Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

/-- The largest `k ≤ K0` in the class `c` modulo `M2` (or `0`). -/
private def cand (K0 M2 c : ℕ) : ℕ := Nat.sub K0 (Nat.mod (Nat.sub (Nat.add K0 M2) c) M2)

private lemma cand_le (K0 M2 c : ℕ) : cand K0 M2 c ≤ K0 := Nat.sub_le _ _

private def test (N1 M MQ r pk : ℕ) : Bool :=
  Nat.ble N1 (Nat.add pk MQ) && Nat.beq (Nat.mod pk M) (Nat.mod r M)

private lemma test_iff {N1 M MQ r pk : ℕ} (h : test N1 M MQ r pk = true) :
    N1 ≤ pk + MQ ∧ pk % M = r % M := by
  simp only [test, Bool.and_eq_true] at h
  exact ⟨Nat.le_of_ble_eq_true h.1, Nat.eq_of_beq_eq_true h.2⟩

private def goodB : ℕ × ℕ × ℕ × ℕ → Bool
  | (a, b, M, MQ) => Nat.ble 1 a && Nat.beq M (2 ^ a * 3 ^ b) && Nat.beq MQ (M * (sig a b + 1))

private def covered (N1 K0 r u v : ℕ) : List (ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => false
  | (_, _, M, MQ) :: ms =>
      test N1 M MQ r (pent (cand K0 (Nat.mul 2 M) (Nat.mul 2 (Nat.mod u M)))) ||
      (test N1 M MQ r (pent (cand K0 (Nat.mul 2 M) (Nat.succ (Nat.mul 2 (Nat.mod v M))))) ||
      covered N1 K0 r u v ms)

private def emptyCls (N0 N1 L r : ℕ) : Bool :=
  Nat.ble (Nat.succ N1)
    (cond (Nat.ble (Nat.succ N0) r) r (Nat.add r (Nat.mul (Nat.succ (Nat.div (Nat.sub N0 r) L)) L)))

private lemma emptyCls_eq (N0 N1 L r : ℕ) : emptyCls N0 N1 L r =
    Nat.ble (N1 + 1) (bif Nat.ble (N0 + 1) r then r else r + ((N0 - r) / L + 1) * L) := rfl

private def kidU (u L r : ℕ) : ℕ := Nat.mod (Nat.sub (Nat.add (Nat.mul (Nat.mul 6 u) u) L) r) L

private def kidV (v L r : ℕ) : ℕ :=
  Nat.mod (Nat.sub (Nat.add (Nat.succ (Nat.mul (Nat.mul 6 v) (Nat.succ v))) L) r) L

private def sieve (N0 N1 K0 : ℕ) : List (List (ℕ × ℕ × ℕ × ℕ) × Bool) → ℕ → ℕ → ℕ → ℕ → List ℕ
  | [], L, r, _, _ => bif emptyCls N0 N1 L r then [] else [r]
  | (ms, t) :: rest, L, r, u, v =>
    bif emptyCls N0 N1 L r || covered N1 K0 r u v ms then []
    else bif t then
      List.append (sieve N0 N1 K0 rest (Nat.mul L 3) r (kidU u (Nat.mul L 3) r) (kidV v (Nat.mul L 3) r))
      (List.append
        (sieve N0 N1 K0 rest (Nat.mul L 3) (Nat.add r L) (kidU u (Nat.mul L 3) (Nat.add r L))
          (kidV v (Nat.mul L 3) (Nat.add r L)))
        (sieve N0 N1 K0 rest (Nat.mul L 3) (Nat.add r (Nat.mul 2 L))
          (kidU u (Nat.mul L 3) (Nat.add r (Nat.mul 2 L))) (kidV v (Nat.mul L 3) (Nat.add r (Nat.mul 2 L)))))
    else
      List.append (sieve N0 N1 K0 rest (Nat.mul L 2) r (kidU u (Nat.mul L 2) r) (kidV v (Nat.mul L 2) r))
        (sieve N0 N1 K0 rest (Nat.mul L 2) (Nat.add r L) (kidU u (Nat.mul L 2) (Nat.add r L))
          (kidV v (Nat.mul L 2) (Nat.add r L)))

private def schedOK : List (List (ℕ × ℕ × ℕ × ℕ) × Bool) → ℕ → Bool
  | [], _ => true
  | (ms, t) :: rest, L =>
    ms.all (fun x => goodB x && Nat.beq (L % x.2.2.1) 0) && schedOK rest (L * (bif t then 3 else 2))

private def prodL : List (List (ℕ × ℕ × ℕ × ℕ) × Bool) → ℕ → ℕ
  | [], L => L
  | (_, t) :: rest, L => prodL rest (L * (bif t then 3 else 2))

private lemma test_sound {N0 N1 K0 a b M MQ L r k n : ℕ} (hK : pent K0 ≤ N0)
    (hg : goodB (a, b, M, MQ) = true) (hML : M ∣ L) (hk : k ≤ K0)
    (ht : test N1 M MQ r (pent k) = true) (hr : n % L = r) (h0 : N0 < n) (h1 : n ≤ N1) :
    IsRepresentable n := by
  simp only [goodB, Bool.and_eq_true] at hg
  obtain ⟨⟨ha, hM⟩, hMQ⟩ := hg
  have ha := Nat.le_of_ble_eq_true ha
  have hM := Nat.eq_of_beq_eq_true hM
  have hMQ := Nat.eq_of_beq_eq_true hMQ
  obtain ⟨hk1, hk2⟩ := test_iff ht
  have hk0 := (pent_mono hk).trans hK
  rw [pent_eq] at hk0 hk1 hk2
  subst hM hMQ
  refine cover (k := k) (practical_smooth a b ha) (Q := sig a b + 1) ?_ (by omega) (by omega) ?_
  · rw [sigma_eq]
  · rw [hk2, ← hr, Nat.mod_mod_of_dvd _ hML]

private lemma covered_sound {N0 N1 K0 L r u v n : ℕ} (hK : pent K0 ≤ N0) (hr : n % L = r)
    (h0 : N0 < n) (h1 : n ≤ N1) :
    ∀ ms : List (ℕ × ℕ × ℕ × ℕ), (∀ x ∈ ms, goodB x = true ∧ x.2.2.1 ∣ L) →
      covered N1 K0 r u v ms = true → IsRepresentable n := by
  intro ms
  induction ms with
  | nil => intro _ h; simp [covered] at h
  | cons x ms ih =>
    obtain ⟨a, b, M, MQ⟩ := x
    intro hg h
    have hx := hg (a, b, M, MQ) List.mem_cons_self
    simp only [covered, Bool.or_eq_true] at h
    rcases h with h | h | h
    · exact test_sound hK hx.1 hx.2 (cand_le _ _ _) h hr h0 h1
    · exact test_sound hK hx.1 hx.2 (cand_le _ _ _) h hr h0 h1
    · exact ih (fun y hy => hg y (List.mem_cons_of_mem _ hy)) h

private lemma emptyCls_false {N0 N1 L r n : ℕ} (hL : 0 < L) (hr : n % L = r) (h0 : N0 < n)
    (h1 : n ≤ N1) : emptyCls N0 N1 L r = false := by
  rw [emptyCls_eq, ← Bool.not_eq_true]
  intro h
  have h := Nat.le_of_ble_eq_true h
  have hn := Nat.mod_add_div n L
  rw [hr] at hn
  cases hc : Nat.ble (N0 + 1) r with
  | true =>
    rw [hc] at h
    simp only [cond_true] at h
    have : 0 ≤ L * (n / L) := Nat.zero_le _
    omega
  | false =>
    rw [hc] at h
    simp only [cond_false] at h
    have hc' : ¬ N0 + 1 ≤ r := fun hle => by rw [Nat.ble_eq_true_of_le hle] at hc; cases hc
    have hlt : (N0 - r) / L < n / L := by
      rw [Nat.div_lt_iff_lt_mul hL]
      have : L * (n / L) = n / L * L := Nat.mul_comm _ _
      omega
    have h2 : ((N0 - r) / L + 1) * L ≤ (n / L) * L := Nat.mul_le_mul_right L hlt
    have h3 : L * (n / L) = n / L * L := Nat.mul_comm _ _
    omega

private lemma sieve_sound (N0 N1 K0 : ℕ) (hK : pent K0 ≤ N0) :
    ∀ (sched : List (List (ℕ × ℕ × ℕ × ℕ) × Bool)) (L r u v : ℕ),
      0 < L → schedOK sched L = true → N1 < prodL sched L → ∀ n, N0 < n → n ≤ N1 → n % L = r →
      IsRepresentable n ∨ n ∈ sieve N0 N1 K0 sched L r u v := by
  intro sched
  induction sched with
  | nil =>
    intro L r u v hL _ hN n h0 h1 hr
    right
    simp only [prodL] at hN
    have he := emptyCls_false hL hr h0 h1
    simp only [sieve, he, cond_false, List.mem_singleton]
    rw [← hr, Nat.mod_eq_of_lt (by omega)]
  | cons lv rest ih =>
    obtain ⟨ms, t⟩ := lv
    intro L r u v hL hok hN n h0 h1 hr
    simp only [schedOK, Bool.and_eq_true, List.all_eq_true] at hok
    obtain ⟨hms, hrest⟩ := hok
    have he := emptyCls_false hL hr h0 h1
    cases hc : covered N1 K0 r u v ms with
    | true =>
      left
      refine covered_sound hK hr h0 h1 ms (fun x hx => ?_) hc
      have hx' := hms x hx
      exact ⟨hx'.1, Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hx'.2)⟩
    | false =>
      simp only [prodL] at hN
      have hmod : ∀ p, n % (L * p) = r + L * (n / L % p) := fun p => by rw [Nat.mod_mul, hr]
      cases t with
      | true =>
        simp only [cond_true] at hrest hN
        have key : ∀ r', n % (L * 3) = r' → IsRepresentable n ∨
            n ∈ sieve N0 N1 K0 rest (L * 3) r' (kidU u (L * 3) r') (kidV v (L * 3) r') :=
          fun r' hr' => ih (L * 3) r' _ _ (by omega) hrest hN n h0 h1 hr'
        simp only [sieve, he, hc, Bool.or_self, cond_false, cond_true, List.append_eq, List.mem_append]
        have hj : n / L % 3 < 3 := Nat.mod_lt _ (by norm_num)
        obtain h3 | h3 | h3 : n / L % 3 = 0 ∨ n / L % 3 = 1 ∨ n / L % 3 = 2 := by omega
        · rcases key r (by rw [hmod, h3, Nat.mul_zero, Nat.add_zero]) with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · rcases key (r + L) (by rw [hmod, h3, Nat.mul_one]) with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inl h))
        · rcases key (r + 2 * L) (by rw [hmod, h3, Nat.mul_comm]) with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inr h))
      | false =>
        simp only [cond_false] at hrest hN
        have key : ∀ r', n % (L * 2) = r' → IsRepresentable n ∨
            n ∈ sieve N0 N1 K0 rest (L * 2) r' (kidU u (L * 2) r') (kidV v (L * 2) r') :=
          fun r' hr' => ih (L * 2) r' _ _ (by omega) hrest hN n h0 h1 hr'
        simp only [sieve, he, hc, Bool.or_self, cond_false, List.append_eq, List.mem_append]
        have hj : n / L % 2 < 2 := Nat.mod_lt _ (by norm_num)
        obtain h3 | h3 : n / L % 2 = 0 ∨ n / L % 2 = 1 := by omega
        · rcases key r (by rw [hmod, h3, Nat.mul_zero, Nat.add_zero]) with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · rcases key (r + L) (by rw [hmod, h3, Nat.mul_one]) with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)

/-! ## Explicit witnesses for the classes the sieve leaves -/

private def fbOK (n k : ℕ) (fs : List ℕ) : Bool :=
  Nat.ble 1 (chain fs 1) && Nat.beq (polygonal k + chain fs 1) n

private def allFB : List ℕ → List (ℕ × ℕ × List ℕ) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | n :: ns, (m, k, fs) :: es => Nat.beq n m && fbOK m k fs && allFB ns es

private lemma fbOK_sound {n k : ℕ} {fs : List ℕ} (h : fbOK n k fs = true) : IsRepresentable n := by
  simp only [fbOK, Bool.and_eq_true] at h
  have h1 := Nat.le_of_ble_eq_true h.1
  have h2 := Nat.eq_of_beq_eq_true h.2
  exact ⟨chain fs 1, k, chain_sound fs 1 practical_one h1, by omega⟩

private lemma allFB_sound : ∀ (l : List ℕ) (fb : List (ℕ × ℕ × List ℕ)), allFB l fb = true →
    ∀ n ∈ l, IsRepresentable n := by
  intro l
  induction l with
  | nil => intro _ _ n hn; simp at hn
  | cons a l ih =>
    intro fb h n hn
    cases fb with
    | nil => simp [allFB] at h
    | cons e es =>
      obtain ⟨m, k, fs⟩ := e
      simp only [allFB, Bool.and_eq_true] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      rcases List.mem_cons.mp hn with rfl | hn
      · rw [Nat.eq_of_beq_eq_true h1]; exact fbOK_sound h2
      · exact ih es h3 n hn

/-- One kernel computation: the subtree of the class `r` modulo `L`, for `N0 < n ≤ N1`. -/
private def checkSub (N0 N1 K0 : ℕ) (sched : List (List (ℕ × ℕ × ℕ × ℕ) × Bool)) (L r u v : ℕ)
    (fb : List (ℕ × ℕ × List ℕ)) : Bool :=
  Nat.ble 1 L && Nat.ble (pent K0) N0 && schedOK sched L && Nat.ble (N1 + 1) (prodL sched L) &&
    allFB (sieve N0 N1 K0 sched L r u v) fb

private lemma sub_sound {N0 N1 K0 : ℕ} {sched : List (List (ℕ × ℕ × ℕ × ℕ) × Bool)} {L r u v : ℕ}
    {fb : List (ℕ × ℕ × List ℕ)} (h : checkSub N0 N1 K0 sched L r u v fb = true) :
    ∀ n, N0 < n → n ≤ N1 → n % L = r → IsRepresentable n := by
  simp only [checkSub, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hL, hK⟩, h1⟩, h2⟩, h3⟩ := h
  intro n h0 hn hr
  rcases sieve_sound N0 N1 K0 (Nat.le_of_ble_eq_true hK) sched L r u v (Nat.le_of_ble_eq_true hL) h1
    (Nat.le_of_ble_eq_true h2) n h0 hn hr with h | h
  · exact h
  · exact allFB_sound _ _ h3 n h

/-! ## The ranges -/

private def S0 : List (List (ℕ × ℕ × ℕ × ℕ) × Bool) :=
  [([], false),
   ([], false),
   ([], false),
   ([], false),
   ([(4, 0, 16, 512)], true),
   ([(4, 1, 48, 6000), (3, 1, 24, 1464), (2, 1, 12, 348)], true),
   ([(2, 2, 36, 3312), (3, 2, 72, 14112), (1, 2, 18, 720), (4, 2, 144, 58176)], false),
   ([(5, 0, 32, 2048), (5, 1, 96, 24288), (5, 2, 288, 236160)], true),
   ([(1, 3, 54, 6534), (2, 3, 108, 30348), (3, 3, 216, 129816), (4, 3, 432, 536112), (5, 3, 864, 2178144)], true),
   ([(1, 4, 162, 58968), (2, 4, 324, 274752), (3, 4, 648, 1176768), (4, 4, 1296, 4862592)], true)]
private def c0_0 : PLift (checkSub 2671 2786 42 S0 1 0 0 0
    [] = true) :=
  ⟨by decide +kernel⟩
private lemma r0 (n : ℕ) (h0 : 2671 < n) (h1 : n ≤ 2786) : IsRepresentable n := by
  exact sub_sound c0_0.down n h0 h1 (Nat.mod_one n)
private def S1 : List (List (ℕ × ℕ × ℕ × ℕ) × Bool) :=
  [([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([(5, 0, 32, 2048)], true),
   ([(4, 1, 48, 6000), (5, 1, 96, 24288), (3, 1, 24, 1464)], true),
   ([(2, 2, 36, 3312), (3, 2, 72, 14112), (4, 2, 144, 58176), (5, 2, 288, 236160)], false),
   ([(6, 0, 64, 8192), (6, 1, 192, 97728), (6, 2, 576, 951552)], true),
   ([(1, 3, 54, 6534), (2, 3, 108, 30348), (3, 3, 216, 129816), (4, 3, 432, 536112), (5, 3, 864, 2178144), (6, 3, 1728, 8779968)], true)]
private def c1_0 : PLift (checkSub 2786 3483 43 S1 1 0 0 0
    [(3458, 47, [2, 2, 2, 3, 7]), (2882, 39, [2, 2, 5, 31]), (3314, 47, [2, 2, 2, 3]), (3242, 44, [2, 2, 2, 3, 3, 5]), (3098, 44, [2, 2, 2, 3, 3, 3]), (2810, 35, [2, 3, 3, 5, 11]), (3289, 37, [2, 3, 11, 19]), (3143, 26, [2, 3, 3, 7, 17]), (3471, 45, [2, 2, 2, 3, 19]), (3375, 46, [2, 2, 2, 2, 2, 7]), (2943, 29, [2, 2, 2, 2, 2, 53])] = true) :=
  ⟨by decide +kernel⟩
private lemma r1 (n : ℕ) (h0 : 2786 < n) (h1 : n ≤ 3483) : IsRepresentable n := by
  exact sub_sound c1_0.down n h0 h1 (Nat.mod_one n)
private def S2 : List (List (ℕ × ℕ × ℕ × ℕ) × Bool) :=
  [([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([(5, 0, 32, 2048)], true),
   ([(4, 1, 48, 6000), (5, 1, 96, 24288), (3, 1, 24, 1464)], true),
   ([(3, 2, 72, 14112), (2, 2, 36, 3312), (4, 2, 144, 58176), (5, 2, 288, 236160)], false),
   ([(6, 0, 64, 8192), (6, 1, 192, 97728), (6, 2, 576, 951552)], true),
   ([(1, 3, 54, 6534), (2, 3, 108, 30348), (3, 3, 216, 129816), (4, 3, 432, 536112), (5, 3, 864, 2178144), (6, 3, 1728, 8779968)], true)]
private def c2_0 : PLift (checkSub 3483 4354 48 S2 1 0 0 0
    [(3812, 48, [2, 2, 5, 19]), (3966, 51, [2, 3, 3, 5]), (4233, 45, [2, 3, 7, 29]), (3721, 49, [2, 2, 2, 2, 3, 3]), (4153, 34, [2, 2, 3, 7, 29]), (3801, 49, [2, 2, 2, 2, 2, 7]), (4185, 50, [2, 2, 5, 23]), (3629, 41, [2, 2, 2, 3, 47]), (4331, 53, [2, 2, 2, 2, 3, 3]), (3899, 29, [2, 2, 3, 13, 17])] = true) :=
  ⟨by decide +kernel⟩
private lemma r2 (n : ℕ) (h0 : 3483 < n) (h1 : n ≤ 4354) : IsRepresentable n := by
  exact sub_sound c2_0.down n h0 h1 (Nat.mod_one n)
private def S3 : List (List (ℕ × ℕ × ℕ × ℕ) × Bool) :=
  [([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([(5, 0, 32, 2048)], true),
   ([(4, 1, 48, 6000), (5, 1, 96, 24288), (3, 1, 24, 1464)], true),
   ([(3, 2, 72, 14112), (2, 2, 36, 3312), (4, 2, 144, 58176), (5, 2, 288, 236160)], false),
   ([(6, 0, 64, 8192), (6, 1, 192, 97728), (6, 2, 576, 951552)], true),
   ([(1, 3, 54, 6534), (2, 3, 108, 30348), (3, 3, 216, 129816), (4, 3, 432, 536112), (5, 3, 864, 2178144), (6, 3, 1728, 8779968)], true),
   ([(1, 4, 162, 58968), (2, 4, 324, 274752), (3, 4, 648, 1176768), (4, 4, 1296, 4862592), (5, 4, 2592, 19761408)], true)]
private def c3_0 : PLift (checkSub 4354 5443 54 S3 1 0 0 0
    [(4376, 51, [2, 2, 5, 5, 5]), (5108, 51, [2, 2, 2, 2, 7, 11]), (4398, 52, [2, 2, 2, 2, 23]), (5153, 57, [2, 2, 7, 11]), (4721, 49, [2, 2, 2, 11, 13])] = true) :=
  ⟨by decide +kernel⟩
private lemma r3 (n : ℕ) (h0 : 4354 < n) (h1 : n ≤ 5443) : IsRepresentable n := by
  exact sub_sound c3_0.down n h0 h1 (Nat.mod_one n)
private def S4 : List (List (ℕ × ℕ × ℕ × ℕ) × Bool) :=
  [([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([(5, 0, 32, 2048)], true),
   ([(4, 1, 48, 6000), (5, 1, 96, 24288), (3, 1, 24, 1464)], true),
   ([(3, 2, 72, 14112), (4, 2, 144, 58176), (2, 2, 36, 3312), (5, 2, 288, 236160)], false),
   ([(6, 0, 64, 8192), (6, 1, 192, 97728), (6, 2, 576, 951552)], true),
   ([(1, 3, 54, 6534), (2, 3, 108, 30348), (3, 3, 216, 129816), (4, 3, 432, 536112), (5, 3, 864, 2178144), (6, 3, 1728, 8779968)], true),
   ([(1, 4, 162, 58968), (2, 4, 324, 274752), (3, 4, 648, 1176768), (4, 4, 1296, 4862592), (5, 4, 2592, 19761408)], true)]
private def c4_0 : PLift (checkSub 5443 6804 60 S4 1 0 0 0
    [(6012, 63, [2, 3, 3, 5]), (6374, 35, [2, 3, 3, 11, 23]), (5942, 63, [2, 2, 5]), (6449, 65, [2, 2, 2, 2, 3, 3]), (6117, 58, [2, 2, 5, 5, 11]), (5479, 58, [2, 3, 7, 11]), (6063, 57, [2, 3, 7, 29]), (5631, 61, [2, 2, 2, 2, 5])] = true) :=
  ⟨by decide +kernel⟩
private lemma r4 (n : ℕ) (h0 : 5443 < n) (h1 : n ≤ 6804) : IsRepresentable n := by
  exact sub_sound c4_0.down n h0 h1 (Nat.mod_one n)
private def S5 : List (List (ℕ × ℕ × ℕ × ℕ) × Bool) :=
  [([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([(5, 0, 32, 2048)], true),
   ([(5, 1, 96, 24288), (4, 1, 48, 6000)], true),
   ([(3, 2, 72, 14112), (4, 2, 144, 58176), (5, 2, 288, 236160), (2, 2, 36, 3312)], false),
   ([(6, 0, 64, 8192), (6, 1, 192, 97728), (6, 2, 576, 951552)], true),
   ([(1, 3, 54, 6534), (2, 3, 108, 30348), (3, 3, 216, 129816), (4, 3, 432, 536112), (5, 3, 864, 2178144), (6, 3, 1728, 8779968)], true),
   ([(1, 4, 162, 58968), (2, 4, 324, 274752), (3, 4, 648, 1176768), (4, 4, 1296, 4862592), (5, 4, 2592, 19761408)], true)]
private def c5_0 : PLift (checkSub 6804 8505 67 S5 1 0 0 0
    [(6864, 59, [2, 2, 2, 11, 19]), (7740, 67, [2, 2, 2, 2, 5, 13]), (6950, 68, [2, 2, 2, 2, 3]), (8102, 44, [2, 2, 3, 3, 5, 29]), (7670, 71, [2, 2, 2, 2, 3, 3]), (8246, 56, [2, 3, 5, 7, 17]), (7359, 69, [2, 2, 3, 3, 7])] = true) :=
  ⟨by decide +kernel⟩
private lemma r5 (n : ℕ) (h0 : 6804 < n) (h1 : n ≤ 8505) : IsRepresentable n := by
  exact sub_sound c5_0.down n h0 h1 (Nat.mod_one n)
private def S6 : List (List (ℕ × ℕ × ℕ × ℕ) × Bool) :=
  [([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], true),
   ([(5, 1, 96, 24288), (4, 1, 48, 6000)], true),
   ([(3, 2, 72, 14112), (4, 2, 144, 58176), (5, 2, 288, 236160), (2, 2, 36, 3312)], false),
   ([(6, 0, 64, 8192), (6, 1, 192, 97728), (6, 2, 576, 951552)], true),
   ([(2, 3, 108, 30348), (1, 3, 54, 6534), (3, 3, 216, 129816), (4, 3, 432, 536112), (5, 3, 864, 2178144), (6, 3, 1728, 8779968)], true),
   ([(1, 4, 162, 58968), (2, 4, 324, 274752), (3, 4, 648, 1176768), (4, 4, 1296, 4862592), (5, 4, 2592, 19761408)], true)]
private def c6_0 : PLift (checkSub 8505 10632 75 S6 1 0 0 0
    [(10124, 51, [2, 2, 2, 11, 71]), (9006, 76, [2, 2, 5, 19]), (9993, 57, [2, 2, 3, 3, 11, 13]), (9129, 78, [2, 3, 7]), (9951, 81, [2, 3, 5, 5]), (9087, 69, [2, 2, 3, 3, 5, 11])] = true) :=
  ⟨by decide +kernel⟩
private lemma r6 (n : ℕ) (h0 : 8505 < n) (h1 : n ≤ 10632) : IsRepresentable n := by
  exact sub_sound c6_0.down n h0 h1 (Nat.mod_one n)
private def S7 : List (List (ℕ × ℕ × ℕ × ℕ) × Bool) :=
  [([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([(6, 0, 64, 8192)], true),
   ([(5, 1, 96, 24288), (6, 1, 192, 97728), (4, 1, 48, 6000)], true),
   ([(3, 2, 72, 14112), (4, 2, 144, 58176), (5, 2, 288, 236160), (6, 2, 576, 951552), (2, 2, 36, 3312)], false),
   ([(7, 0, 128, 32768), (7, 1, 384, 392064), (7, 2, 1152, 3820032)], true),
   ([(2, 3, 108, 30348), (3, 3, 216, 129816), (1, 3, 54, 6534), (4, 3, 432, 536112), (5, 3, 864, 2178144), (6, 3, 1728, 8779968), (7, 3, 3456, 35254656)], true),
   ([(1, 4, 162, 58968), (2, 4, 324, 274752), (3, 4, 648, 1176768), (4, 4, 1296, 4862592), (5, 4, 2592, 19761408)], true)]
private def c7_0 : PLift (checkSub 10632 13291 84 S7 1 0 0 0
    [(12712, 91, [2, 2, 2, 2, 3, 7]), (11140, 72, [2, 2, 2, 5, 5, 17]), (12004, 72, [2, 2, 2, 13, 41]), (11321, 86, [2, 3, 3, 3, 5])] = true) :=
  ⟨by decide +kernel⟩
private lemma r7 (n : ℕ) (h0 : 10632 < n) (h1 : n ≤ 13291) : IsRepresentable n := by
  exact sub_sound c7_0.down n h0 h1 (Nat.mod_one n)
private def S8 : List (List (ℕ × ℕ × ℕ × ℕ) × Bool) :=
  [([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([(6, 0, 64, 8192)], true),
   ([(5, 1, 96, 24288), (6, 1, 192, 97728), (4, 1, 48, 6000)], true),
   ([(3, 2, 72, 14112), (4, 2, 144, 58176), (5, 2, 288, 236160), (6, 2, 576, 951552)], false),
   ([(7, 0, 128, 32768), (7, 1, 384, 392064), (7, 2, 1152, 3820032)], true),
   ([(2, 3, 108, 30348), (3, 3, 216, 129816), (1, 3, 54, 6534), (4, 3, 432, 536112), (5, 3, 864, 2178144), (6, 3, 1728, 8779968), (7, 3, 3456, 35254656)], true),
   ([(1, 4, 162, 58968), (2, 4, 324, 274752), (3, 4, 648, 1176768), (4, 4, 1296, 4862592), (5, 4, 2592, 19761408)], true)]
private def c8_0 : PLift (checkSub 13291 16614 94 S8 1 0 0 0
    [(15376, 56, [2, 2, 5, 5, 107]), (14444, 80, [2, 2, 3, 11, 37]), (15596, 96, [2, 2, 5, 7, 13]), (15490, 100, [2, 2, 3, 3, 3, 5]), (16354, 100, [2, 2, 3, 3, 3, 13])] = true) :=
  ⟨by decide +kernel⟩
private lemma r8 (n : ℕ) (h0 : 13291 < n) (h1 : n ≤ 16614) : IsRepresentable n := by
  exact sub_sound c8_0.down n h0 h1 (Nat.mod_one n)
private def S9 : List (List (ℕ × ℕ × ℕ × ℕ) × Bool) :=
  [([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([(6, 0, 64, 8192)], true),
   ([(5, 1, 96, 24288), (6, 1, 192, 97728), (4, 1, 48, 6000)], true),
   ([(4, 2, 144, 58176), (3, 2, 72, 14112), (5, 2, 288, 236160), (6, 2, 576, 951552)], false),
   ([(7, 0, 128, 32768), (7, 1, 384, 392064), (7, 2, 1152, 3820032)], true),
   ([(2, 3, 108, 30348), (3, 3, 216, 129816), (4, 3, 432, 536112), (1, 3, 54, 6534), (5, 3, 864, 2178144), (6, 3, 1728, 8779968), (7, 3, 3456, 35254656)], true),
   ([(1, 4, 162, 58968), (2, 4, 324, 274752), (3, 4, 648, 1176768), (4, 4, 1296, 4862592), (5, 4, 2592, 19761408), (6, 4, 5184, 79667712)], true)]
private def c9_0 : PLift (checkSub 16614 20768 105 S9 1 0 0 0
    [(20488, 0, [2, 2, 2, 13, 197]), (20098, 111, [2, 2, 2, 11, 19]), (17506, 108, [2, 2, 2, 2, 2, 2]), (18233, 101, [2, 3, 7, 71]), (16717, 98, [2, 2, 2, 5, 59]), (16795, 102, [2, 2, 2, 5, 31]), (19387, 101, [2, 2, 2, 11, 47]), (20743, 106, [2, 3, 3, 3, 73]), (16903, 97, [2, 3, 11, 43]), (20359, 73, [2, 3, 3, 13, 53]), (19495, 110, [2, 2, 2, 5, 5, 7]), (16911, 93, [2, 2, 2, 2, 3, 83])] = true) :=
  ⟨by decide +kernel⟩
private lemma r9 (n : ℕ) (h0 : 16614 < n) (h1 : n ≤ 20768) : IsRepresentable n := by
  exact sub_sound c9_0.down n h0 h1 (Nat.mod_one n)
private def S10 : List (List (ℕ × ℕ × ℕ × ℕ) × Bool) :=
  [([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([(6, 0, 64, 8192)], true),
   ([(5, 1, 96, 24288), (6, 1, 192, 97728), (4, 1, 48, 6000)], true),
   ([(4, 2, 144, 58176), (5, 2, 288, 236160), (3, 2, 72, 14112), (6, 2, 576, 951552)], false),
   ([(7, 0, 128, 32768), (7, 1, 384, 392064), (7, 2, 1152, 3820032)], true),
   ([(2, 3, 108, 30348), (3, 3, 216, 129816), (4, 3, 432, 536112), (5, 3, 864, 2178144), (1, 3, 54, 6534), (6, 3, 1728, 8779968), (7, 3, 3456, 35254656)], true),
   ([(1, 4, 162, 58968), (2, 4, 324, 274752), (3, 4, 648, 1176768), (4, 4, 1296, 4862592), (5, 4, 2592, 19761408), (6, 4, 5184, 79667712)], true)]
private def c10_0 : PLift (checkSub 20768 25960 117 S10 1 0 0 0
    [(24564, 123, [2, 2, 3, 7, 23]), (25836, 131, [2, 2, 2, 2, 2, 5]), (21628, 120, [2, 2, 2, 11]), (22786, 116, [2, 2, 5, 7, 19]), (25114, 127, [2, 2, 2, 3, 41]), (24318, 124, [2, 2, 7, 47]), (23601, 121, [2, 2, 5, 5, 17]), (20793, 113, [2, 2, 2, 2, 2, 53]), (24249, 106, [2, 2, 2, 7, 7, 19]), (23845, 85, [2, 3, 3, 5, 5, 29]), (23629, 89, [2, 2, 2, 2, 11, 67]), (22079, 113, [2, 3, 7, 71])] = true) :=
  ⟨by decide +kernel⟩
private lemma r10 (n : ℕ) (h0 : 20768 < n) (h1 : n ≤ 25960) : IsRepresentable n := by
  exact sub_sound c10_0.down n h0 h1 (Nat.mod_one n)
private def S11 : List (List (ℕ × ℕ × ℕ × ℕ) × Bool) :=
  [([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([(6, 0, 64, 8192)], true),
   ([(6, 1, 192, 97728), (5, 1, 96, 24288)], true),
   ([(4, 2, 144, 58176), (5, 2, 288, 236160), (3, 2, 72, 14112), (6, 2, 576, 951552)], false),
   ([(7, 0, 128, 32768), (7, 1, 384, 392064), (7, 2, 1152, 3820032)], true),
   ([(2, 3, 108, 30348), (3, 3, 216, 129816), (4, 3, 432, 536112), (5, 3, 864, 2178144), (6, 3, 1728, 8779968), (7, 3, 3456, 35254656)], true),
   ([(1, 4, 162, 58968), (2, 4, 324, 274752), (3, 4, 648, 1176768), (4, 4, 1296, 4862592), (5, 4, 2592, 19761408), (6, 4, 5184, 79667712)], true),
   ([(1, 5, 486, 531198), (2, 5, 972, 2477628), (3, 5, 1944, 10616184), (4, 5, 3888, 43876080)], false)]
private def c11_0 : PLift (checkSub 25960 32450 131 S11 1 0 0 0
    [(27236, 131, [2, 2, 2, 3, 5, 13]), (28404, 136, [2, 2, 2, 7, 13]), (27252, 123, [2, 2, 3, 5, 7, 11]), (31996, 131, [2, 2, 2, 2, 5, 79]), (30066, 140, [2, 2, 2, 2, 2, 23]), (29114, 127, [2, 2, 2, 7, 89]), (28730, 132, [2, 2, 5, 7, 19]), (29094, 111, [2, 2, 3, 7, 127]), (26790, 127, [2, 2, 5, 7, 19]), (28086, 137, []), (30390, 120, [2, 3, 5, 5, 59]), (26734, 127, [2, 2, 3, 7, 31]), (32094, 135, [2, 2, 2, 3, 3, 67]), (26289, 129, [2, 2, 2, 2, 3, 29]), (27529, 130, [2, 2, 3, 11, 17]), (29705, 134, [2, 3, 11, 43]), (32343, 117, [2, 2, 3, 23, 43]), (29119, 133, [2, 2, 3, 13, 17])] = true) :=
  ⟨by decide +kernel⟩
private lemma r11 (n : ℕ) (h0 : 25960 < n) (h1 : n ≤ 32450) : IsRepresentable n := by
  exact sub_sound c11_0.down n h0 h1 (Nat.mod_one n)
private def S12 : List (List (ℕ × ℕ × ℕ × ℕ) × Bool) :=
  [([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], true),
   ([(6, 1, 192, 97728), (5, 1, 96, 24288)], true),
   ([(4, 2, 144, 58176), (5, 2, 288, 236160), (6, 2, 576, 951552), (3, 2, 72, 14112)], false),
   ([(7, 0, 128, 32768), (7, 1, 384, 392064), (7, 2, 1152, 3820032)], true),
   ([(3, 3, 216, 129816), (2, 3, 108, 30348), (4, 3, 432, 536112), (5, 3, 864, 2178144), (6, 3, 1728, 8779968), (7, 3, 3456, 35254656)], true),
   ([(1, 4, 162, 58968), (2, 4, 324, 274752), (3, 4, 648, 1176768), (4, 4, 1296, 4862592), (5, 4, 2592, 19761408), (6, 4, 5184, 79667712)], true),
   ([(1, 5, 486, 531198), (2, 5, 972, 2477628), (3, 5, 1944, 10616184), (4, 5, 3888, 43876080)], false)]
private def c12_0 : PLift (checkSub 32450 40563 147 S12 1 0 0 0
    [(37604, 147, [2, 2, 2, 2, 7, 47]), (40292, 164, [2, 3, 5]), (36116, 155, [2, 2, 3, 13]), (33812, 140, [2, 3, 3, 3, 83]), (36204, 152, [2, 2, 2, 7, 29]), (34908, 144, [2, 2, 3, 17, 19]), (35708, 152, [2, 2, 2, 3, 47]), (33890, 132, [2, 2, 5, 17, 23]), (33066, 147, [2, 3, 11, 11]), (36806, 156, [2, 2, 5, 19]), (32918, 140, [2, 2, 3, 13, 23]), (39694, 132, [2, 2, 2, 13, 131]), (34510, 140, [2, 2, 5, 7, 37]), (37102, 143, [2, 2, 5, 5, 5, 13]), (33425, 149, [2, 3, 3, 11]), (36843, 153, [2, 3, 7, 43]), (34439, 146, [2, 3, 3, 3, 47]), (33143, 146, [2, 3, 3, 3, 23]), (35343, 153, [2, 3, 3, 17]), (32751, 142, [2, 2, 2, 2, 7, 23]), (36639, 150, [2, 2, 3, 13, 19])] = true) :=
  ⟨by decide +kernel⟩
private lemma r12 (n : ℕ) (h0 : 32450 < n) (h1 : n ≤ 40563) : IsRepresentable n := by
  exact sub_sound c12_0.down n h0 h1 (Nat.mod_one n)
private def S13 : List (List (ℕ × ℕ × ℕ × ℕ) × Bool) :=
  [([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([(7, 0, 128, 32768)], true),
   ([(6, 1, 192, 97728), (7, 1, 384, 392064), (5, 1, 96, 24288)], true),
   ([(4, 2, 144, 58176), (5, 2, 288, 236160), (6, 2, 576, 951552), (7, 2, 1152, 3820032), (3, 2, 72, 14112)], false),
   ([(8, 0, 256, 131072), (8, 1, 768, 1570560), (8, 2, 2304, 15307776)], true),
   ([(3, 3, 216, 129816), (2, 3, 108, 30348), (4, 3, 432, 536112), (5, 3, 864, 2178144), (6, 3, 1728, 8779968), (7, 3, 3456, 35254656), (8, 3, 6912, 141288192)], true),
   ([(1, 4, 162, 58968), (2, 4, 324, 274752), (3, 4, 648, 1176768), (4, 4, 1296, 4862592), (5, 4, 2592, 19761408), (6, 4, 5184, 79667712)], true)]
private def c13_0 : PLift (checkSub 40563 50704 164 S13 1 0 0 0
    [(44644, 171, [2, 2, 7, 31]), (42596, 155, [2, 2, 3, 7, 79]), (50660, 176, [2, 2, 3, 3, 7, 17]), (41388, 147, [2, 2, 2, 3, 13, 29]), (46572, 176, [2, 2, 7, 7]), (40892, 164, [2, 3, 3, 5, 7]), (46076, 171, [2, 2, 5, 5, 23]), (47266, 160, [2, 3, 3, 7, 71]), (42082, 164, [2, 2, 5, 7, 13]), (42138, 143, [2, 2, 2, 2, 7, 103]), (44090, 167, [2, 2, 3, 3, 5, 13]), (42462, 168, [2, 3, 5, 7]), (45054, 167, [2, 2, 2, 7, 59]), (45273, 154, [2, 2, 2, 2, 13, 47]), (48345, 165, [2, 3, 5, 11, 23]), (42681, 153, [2, 2, 3, 7, 7, 13]), (45753, 165, [2, 3, 7, 7, 17]), (46087, 174, [2, 2, 2, 5, 19]), (44807, 161, [2, 3, 7, 11, 13]), (47111, 149, [2, 2, 3, 13, 89]), (45711, 165, [2, 2, 3, 7, 59]), (43119, 162, [2, 3, 3, 3, 71])] = true) :=
  ⟨by decide +kernel⟩
private lemma r13 (n : ℕ) (h0 : 40563 < n) (h1 : n ≤ 50704) : IsRepresentable n := by
  exact sub_sound c13_0.down n h0 h1 (Nat.mod_one n)
private def S14 : List (List (ℕ × ℕ × ℕ × ℕ) × Bool) :=
  [([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([(7, 0, 128, 32768)], true),
   ([(6, 1, 192, 97728), (7, 1, 384, 392064), (5, 1, 96, 24288)], true),
   ([(4, 2, 144, 58176), (5, 2, 288, 236160), (6, 2, 576, 951552), (7, 2, 1152, 3820032), (3, 2, 72, 14112)], false),
   ([(8, 0, 256, 131072), (8, 1, 768, 1570560), (8, 2, 2304, 15307776)], true),
   ([(3, 3, 216, 129816), (4, 3, 432, 536112), (2, 3, 108, 30348), (5, 3, 864, 2178144), (6, 3, 1728, 8779968), (7, 3, 3456, 35254656), (8, 3, 6912, 141288192)], true),
   ([(1, 4, 162, 58968), (2, 4, 324, 274752), (3, 4, 648, 1176768), (4, 4, 1296, 4862592), (5, 4, 2592, 19761408), (6, 4, 5184, 79667712)], true),
   ([(1, 5, 486, 531198), (2, 5, 972, 2477628), (3, 5, 1944, 10616184), (4, 5, 3888, 43876080), (5, 5, 7776, 178327008)], false)]
private def c14_0 : PLift (checkSub 50704 63380 184 S14 1 0 0 0
    [(55528, 184, [2, 2, 3, 13, 31]), (51096, 176, [2, 2, 2, 2, 5, 59]), (60312, 192, [2, 2, 2, 3, 3, 71]), (61464, 195, [2, 2, 3, 13, 29]), (56280, 183, [2, 3, 3, 11, 31]), (61628, 168, [2, 2, 2, 2, 7, 173]), (56444, 164, [2, 3, 3, 29, 31]), (54458, 164, [2, 2, 3, 7, 13, 13]), (54409, 178, [2, 2, 3, 7, 83]), (59593, 193, [2, 2, 2, 3, 3, 53]), (62589, 202, [2, 2, 7, 53]), (52221, 186, [2, 2, 3, 5, 7]), (51271, 181, [2, 2, 3, 5, 37]), (53031, 186, [2, 3, 5, 41]), (62559, 201, [2, 3, 7, 7, 7]), (51039, 153, [2, 3, 3, 7, 127]), (58303, 190, [2, 2, 2, 3, 3, 59])] = true) :=
  ⟨by decide +kernel⟩
private lemma r14 (n : ℕ) (h0 : 50704 < n) (h1 : n ≤ 63380) : IsRepresentable n := by
  exact sub_sound c14_0.down n h0 h1 (Nat.mod_one n)
private def S15 : List (List (ℕ × ℕ × ℕ × ℕ) × Bool) :=
  [([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([(7, 0, 128, 32768)], true),
   ([(6, 1, 192, 97728), (7, 1, 384, 392064), (5, 1, 96, 24288)], true),
   ([(5, 2, 288, 236160), (4, 2, 144, 58176), (6, 2, 576, 951552), (7, 2, 1152, 3820032)], false),
   ([(8, 0, 256, 131072), (8, 1, 768, 1570560), (8, 2, 2304, 15307776)], true),
   ([(3, 3, 216, 129816), (4, 3, 432, 536112), (2, 3, 108, 30348), (5, 3, 864, 2178144), (6, 3, 1728, 8779968), (7, 3, 3456, 35254656), (8, 3, 6912, 141288192)], true),
   ([(2, 4, 324, 274752), (1, 4, 162, 58968), (3, 4, 648, 1176768), (4, 4, 1296, 4862592), (5, 4, 2592, 19761408), (6, 4, 5184, 79667712)], true),
   ([(1, 5, 486, 531198), (2, 5, 972, 2477628), (3, 5, 1944, 10616184), (4, 5, 3888, 43876080), (5, 5, 7776, 178327008)], false)]
private def c15_0 : PLift (checkSub 63380 79226 205 S15 1 0 0 0
    [(65872, 199, [2, 3, 3, 5, 73]), (78760, 224, [2, 2, 2, 11, 41]), (67816, 211, [2, 2, 3, 5, 19]), (65496, 203, [2, 2, 2, 11, 43]), (65268, 208, [2, 2, 7, 17]), (75636, 207, [2, 3, 3, 7, 7, 13]), (74538, 223, [2, 2, 2, 7]), (64170, 204, [2, 2, 2, 3, 7, 11]), (71082, 204, [2, 2, 2, 3, 5, 73]), (69354, 188, [2, 2, 2, 2, 13, 79]), (69786, 192, [2, 3, 11, 13, 17]), (78426, 220, [2, 2, 2, 2, 7, 53]), (67773, 201, [2, 2, 2, 3, 3, 101]), (74685, 222, [2, 3, 5, 29]), (72957, 209, [2, 2, 5, 13, 29]), (71595, 210, [2, 3, 5, 5, 37]), (66411, 206, [2, 2, 5, 11, 13]), (78727, 229, [2, 2, 3, 3, 5]), (68583, 210, [2, 3, 3, 3, 47]), (79039, 226, [2, 3, 3, 3, 47]), (63487, 205, [2, 2, 2, 3, 23])] = true) :=
  ⟨by decide +kernel⟩
private lemma r15 (n : ℕ) (h0 : 63380 < n) (h1 : n ≤ 79226) : IsRepresentable n := by
  exact sub_sound c15_0.down n h0 h1 (Nat.mod_one n)
private def S16 : List (List (ℕ × ℕ × ℕ × ℕ) × Bool) :=
  [([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([(7, 0, 128, 32768)], true),
   ([(6, 1, 192, 97728), (7, 1, 384, 392064), (5, 1, 96, 24288)], true),
   ([(5, 2, 288, 236160), (4, 2, 144, 58176), (6, 2, 576, 951552), (7, 2, 1152, 3820032)], false),
   ([(8, 0, 256, 131072), (8, 1, 768, 1570560), (8, 2, 2304, 15307776)], true),
   ([(3, 3, 216, 129816), (4, 3, 432, 536112), (5, 3, 864, 2178144), (2, 3, 108, 30348), (6, 3, 1728, 8779968), (7, 3, 3456, 35254656), (8, 3, 6912, 141288192)], true),
   ([(2, 4, 324, 274752), (1, 4, 162, 58968), (3, 4, 648, 1176768), (4, 4, 1296, 4862592), (5, 4, 2592, 19761408), (6, 4, 5184, 79667712), (7, 4, 10368, 319915008)], true),
   ([(1, 5, 486, 531198), (2, 5, 972, 2477628), (3, 5, 1944, 10616184), (4, 5, 3888, 43876080), (5, 5, 7776, 178327008)], false)]
private def c16_0 : PLift (checkSub 79226 99033 229 S16 1 0 0 0
    [(82000, 232, [2, 2, 3, 5, 23]), (97468, 243, [2, 2, 2, 7, 7, 23]), (99004, 256, [2, 2, 3, 3, 23]), (86043, 237, [2, 2, 3, 3, 53]), (94279, 238, [2, 2, 2, 3, 3, 131]), (84135, 230, [2, 2, 5, 5, 7, 7]), (89319, 238, [2, 2, 2, 13, 43])] = true) :=
  ⟨by decide +kernel⟩
private lemma r16 (n : ℕ) (h0 : 79226 < n) (h1 : n ≤ 99033) : IsRepresentable n := by
  exact sub_sound c16_0.down n h0 h1 (Nat.mod_one n)
private def S17 : List (List (ℕ × ℕ × ℕ × ℕ) × Bool) :=
  [([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([(7, 0, 128, 32768)], true),
   ([(7, 1, 384, 392064), (6, 1, 192, 97728)], true),
   ([(5, 2, 288, 236160), (6, 2, 576, 951552), (4, 2, 144, 58176), (7, 2, 1152, 3820032)], false),
   ([(8, 0, 256, 131072), (8, 1, 768, 1570560), (8, 2, 2304, 15307776)], true),
   ([(3, 3, 216, 129816), (4, 3, 432, 536112), (5, 3, 864, 2178144), (6, 3, 1728, 8779968), (2, 3, 108, 30348), (7, 3, 3456, 35254656), (8, 3, 6912, 141288192)], true),
   ([(2, 4, 324, 274752), (3, 4, 648, 1176768), (1, 4, 162, 58968), (4, 4, 1296, 4862592), (5, 4, 2592, 19761408), (6, 4, 5184, 79667712), (7, 4, 10368, 319915008)], true),
   ([(1, 5, 486, 531198), (2, 5, 972, 2477628), (3, 5, 1944, 10616184), (4, 5, 3888, 43876080), (5, 5, 7776, 178327008)], false)]
private def c17_0 : PLift (checkSub 99033 123792 257 S17 1 0 0 0
    [(115384, 259, [2, 2, 3, 17, 73]), (113572, 275, [2, 2, 2, 2, 17]), (101260, 247, [2, 3, 5, 7, 47]), (119964, 275, [2, 2, 2, 7, 7, 17]), (104412, 252, [2, 3, 7, 13, 17]), (112233, 258, [2, 2, 3, 7, 149]), (116803, 277, [2, 2, 2, 3, 7, 11]), (122787, 285, [2, 2, 3, 7, 13]), (107235, 229, [2, 2, 2, 2, 11, 163]), (122635, 286, [2, 2, 3, 7]), (115783, 277, [2, 2, 3, 3, 23]), (108103, 265, [2, 3, 3, 7, 23]), (115015, 277, [2, 2, 3, 5]), (99423, 253, [2, 2, 2, 2, 13, 17])] = true) :=
  ⟨by decide +kernel⟩
private lemma r17 (n : ℕ) (h0 : 99033 < n) (h1 : n ≤ 123792) : IsRepresentable n := by
  exact sub_sound c17_0.down n h0 h1 (Nat.mod_one n)
private def S18 : List (List (ℕ × ℕ × ℕ × ℕ) × Bool) :=
  [([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], true),
   ([(7, 1, 384, 392064), (6, 1, 192, 97728)], true),
   ([(5, 2, 288, 236160), (6, 2, 576, 951552), (7, 2, 1152, 3820032), (4, 2, 144, 58176)], false),
   ([(8, 0, 256, 131072), (8, 1, 768, 1570560), (8, 2, 2304, 15307776)], true),
   ([(3, 3, 216, 129816), (4, 3, 432, 536112), (5, 3, 864, 2178144), (6, 3, 1728, 8779968), (7, 3, 3456, 35254656), (8, 3, 6912, 141288192)], true),
   ([(2, 4, 324, 274752), (3, 4, 648, 1176768), (1, 4, 162, 58968), (4, 4, 1296, 4862592), (5, 4, 2592, 19761408), (6, 4, 5184, 79667712), (7, 4, 10368, 319915008)], true),
   ([(1, 5, 486, 531198), (2, 5, 972, 2477628), (3, 5, 1944, 10616184), (4, 5, 3888, 43876080), (5, 5, 7776, 178327008)], false),
   ([(9, 0, 512, 524288), (9, 1, 1536, 6286848), (9, 2, 4608, 61286400), (9, 3, 13824, 565691904)], true)]
private def c18_0 : PLift (checkSub 123792 154741 287 S18 1 0 0 0
    [(148654, 308, [2, 2, 2, 2, 11, 37]), (138697, 298, [2, 2, 2, 3, 5, 47]), (142957, 290, [2, 2, 2, 13, 163])] = true) :=
  ⟨by decide +kernel⟩
private lemma r18 (n : ℕ) (h0 : 123792 < n) (h1 : n ≤ 154741) : IsRepresentable n := by
  exact sub_sound c18_0.down n h0 h1 (Nat.mod_one n)
private def S19 : List (List (ℕ × ℕ × ℕ × ℕ) × Bool) :=
  [([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], true),
   ([(7, 1, 384, 392064), (6, 1, 192, 97728)], true),
   ([(5, 2, 288, 236160), (6, 2, 576, 951552), (7, 2, 1152, 3820032), (4, 2, 144, 58176)], false),
   ([(8, 0, 256, 131072), (8, 1, 768, 1570560), (8, 2, 2304, 15307776)], true),
   ([(4, 3, 432, 536112), (3, 3, 216, 129816), (5, 3, 864, 2178144), (6, 3, 1728, 8779968), (7, 3, 3456, 35254656), (8, 3, 6912, 141288192)], true),
   ([(2, 4, 324, 274752), (3, 4, 648, 1176768), (4, 4, 1296, 4862592), (1, 4, 162, 58968), (5, 4, 2592, 19761408), (6, 4, 5184, 79667712), (7, 4, 10368, 319915008)], true),
   ([(1, 5, 486, 531198), (2, 5, 972, 2477628), (3, 5, 1944, 10616184), (4, 5, 3888, 43876080), (5, 5, 7776, 178327008), (6, 5, 15552, 718953408)], false),
   ([(9, 0, 512, 524288), (9, 1, 1536, 6286848), (9, 2, 4608, 61286400), (9, 3, 13824, 565691904)], true)]
private def c19_0 : PLift (checkSub 154741 193427 321 S19 1 0 0 0
    [(159760, 320, [2, 2, 2, 2, 5, 79]), (185680, 340, [2, 3, 5, 5, 83]), (161132, 304, [2, 2, 5, 11, 103]), (182716, 340, [2, 3, 3, 17, 31]), (161212, 323, [2, 2, 2, 2, 5, 61]), (181948, 256, [2, 2, 3, 3, 13, 179]), (167164, 307, [2, 2, 2, 3, 23, 47]), (190921, 321, [2, 2, 2, 5, 11, 83]), (161621, 322, [2, 2, 2, 2, 17, 23]), (189005, 346, [2, 2, 7, 7, 7, 7]), (165309, 330, [2, 2, 3, 3, 59]), (166915, 322, [2, 3, 5, 5, 7, 11]), (179011, 341, [2, 2, 2, 5, 7, 17]), (186903, 342, [2, 2, 3, 3, 17, 19]), (171775, 337, [2, 3, 5, 53])] = true) :=
  ⟨by decide +kernel⟩
private lemma r19 (n : ℕ) (h0 : 154741 < n) (h1 : n ≤ 193427) : IsRepresentable n := by
  exact sub_sound c19_0.down n h0 h1 (Nat.mod_one n)
private def S20 : List (List (ℕ × ℕ × ℕ × ℕ) × Bool) :=
  [([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([(8, 0, 256, 131072)], true),
   ([(7, 1, 384, 392064), (8, 1, 768, 1570560), (6, 1, 192, 97728)], true),
   ([(5, 2, 288, 236160), (6, 2, 576, 951552), (7, 2, 1152, 3820032), (8, 2, 2304, 15307776), (4, 2, 144, 58176)], false),
   ([(9, 0, 512, 524288), (9, 1, 1536, 6286848), (9, 2, 4608, 61286400)], true),
   ([(4, 3, 432, 536112), (5, 3, 864, 2178144), (3, 3, 216, 129816), (6, 3, 1728, 8779968), (7, 3, 3456, 35254656), (8, 3, 6912, 141288192), (9, 3, 13824, 565691904)], true),
   ([(2, 4, 324, 274752), (3, 4, 648, 1176768), (4, 4, 1296, 4862592), (5, 4, 2592, 19761408), (6, 4, 5184, 79667712), (1, 4, 162, 58968), (7, 4, 10368, 319915008)], true),
   ([(1, 5, 486, 531198), (2, 5, 972, 2477628), (3, 5, 1944, 10616184), (4, 5, 3888, 43876080), (5, 5, 7776, 178327008), (6, 5, 15552, 718953408)], false)]
private def c20_0 : PLift (checkSub 193427 241784 359 S20 1 0 0 0
    [(212153, 346, [2, 2, 2, 2, 23, 89]), (203271, 357, [2, 2, 3, 3, 11, 31]), (204839, 366, [2, 2, 2, 7, 73]), (235943, 389, [2, 2, 3, 7, 109])] = true) :=
  ⟨by decide +kernel⟩
private lemma r20 (n : ℕ) (h0 : 193427 < n) (h1 : n ≤ 241784) : IsRepresentable n := by
  exact sub_sound c20_0.down n h0 h1 (Nat.mod_one n)
private def S21 : List (List (ℕ × ℕ × ℕ × ℕ) × Bool) :=
  [([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([(8, 0, 256, 131072)], true),
   ([(7, 1, 384, 392064), (8, 1, 768, 1570560), (6, 1, 192, 97728)], true),
   ([(6, 2, 576, 951552), (5, 2, 288, 236160), (7, 2, 1152, 3820032), (8, 2, 2304, 15307776)], false),
   ([(9, 0, 512, 524288), (9, 1, 1536, 6286848), (9, 2, 4608, 61286400)], true),
   ([(4, 3, 432, 536112), (5, 3, 864, 2178144), (3, 3, 216, 129816), (6, 3, 1728, 8779968), (7, 3, 3456, 35254656), (8, 3, 6912, 141288192), (9, 3, 13824, 565691904)], true),
   ([(2, 4, 324, 274752), (3, 4, 648, 1176768), (4, 4, 1296, 4862592), (5, 4, 2592, 19761408), (6, 4, 5184, 79667712), (7, 4, 10368, 319915008)], true),
   ([(1, 5, 486, 531198), (2, 5, 972, 2477628), (3, 5, 1944, 10616184), (4, 5, 3888, 43876080), (5, 5, 7776, 178327008), (6, 5, 15552, 718953408)], false),
   ([(10, 0, 1024, 2097152), (10, 1, 3072, 25156608), (10, 2, 9216, 245256192)], true)]
private def c21_0 : PLift (checkSub 241784 302230 401 S21 2 0 0 1
    [(283124, 431, [2, 3, 3, 3, 3, 29]), (290044, 435, [2, 2, 2, 11, 73]), (300642, 444, [2, 2, 2, 3, 5, 43]), (243298, 400, [2, 3, 11, 53]), (269538, 420, [2, 2, 3, 3, 11, 13]), (248306, 407, [2, 2, 3, 3]), (246314, 404, [2, 2, 3, 3, 47]), (277418, 428, [2, 2, 2, 3, 7, 17])] = true) :=
  ⟨by decide +kernel⟩
private def c21_1 : PLift (checkSub 241784 302230 401 S21 2 1 1 0
    [(256817, 413, [2, 3, 3, 5, 13]), (251529, 409, [2, 2, 7, 29]), (249637, 382, [2, 3, 3, 3, 3, 191]), (277285, 430, [2, 3, 5, 5]), (300325, 445, [2, 3, 3, 3, 5, 13]), (280741, 426, [2, 2, 5, 19, 23]), (296583, 441, [2, 3, 7, 11, 11]), (245975, 405, [2, 2, 5, 7]), (272495, 425, [2, 3, 5, 59])] = true) :=
  ⟨by decide +kernel⟩
private lemma r21 (n : ℕ) (h0 : 241784 < n) (h1 : n ≤ 302230) : IsRepresentable n := by
  have hlt : n % 2 < 2 := Nat.mod_lt _ (by norm_num)
  interval_cases hm : n % 2
  · exact sub_sound c21_0.down n h0 h1 hm
  · exact sub_sound c21_1.down n h0 h1 hm
private def S22 : List (List (ℕ × ℕ × ℕ × ℕ) × Bool) :=
  [([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([(8, 0, 256, 131072)], true),
   ([(7, 1, 384, 392064), (8, 1, 768, 1570560), (6, 1, 192, 97728)], true),
   ([(6, 2, 576, 951552), (5, 2, 288, 236160), (7, 2, 1152, 3820032), (8, 2, 2304, 15307776)], false),
   ([(9, 0, 512, 524288), (9, 1, 1536, 6286848), (9, 2, 4608, 61286400)], true),
   ([(4, 3, 432, 536112), (5, 3, 864, 2178144), (6, 3, 1728, 8779968), (3, 3, 216, 129816), (7, 3, 3456, 35254656), (8, 3, 6912, 141288192), (9, 3, 13824, 565691904)], true),
   ([(3, 4, 648, 1176768), (2, 4, 324, 274752), (4, 4, 1296, 4862592), (5, 4, 2592, 19761408), (6, 4, 5184, 79667712), (7, 4, 10368, 319915008), (8, 4, 20736, 1282148352)], true),
   ([(1, 5, 486, 531198), (2, 5, 972, 2477628), (3, 5, 1944, 10616184), (4, 5, 3888, 43876080), (5, 5, 7776, 178327008), (6, 5, 15552, 718953408)], false),
   ([(10, 0, 1024, 2097152), (10, 1, 3072, 25156608), (10, 2, 9216, 245256192)], true)]
private def c22_0 : PLift (checkSub 302230 377788 449 S22 2 0 0 1
    [(339556, 467, [2, 2, 2, 2, 7, 113]), (302692, 448, [2, 2, 3, 5, 31]), (314228, 456, [2, 2, 2, 11, 29]), (340844, 476, [2, 3, 7, 29]), (309740, 452, [2, 3, 3, 3, 5, 13]), (321148, 460, [2, 3, 3, 13, 17]), (350844, 459, [2, 2, 3, 23, 127]), (319740, 459, [2, 2, 3, 7, 47]), (370428, 488, [2, 2, 2, 2, 29, 29]), (353890, 479, [2, 2, 2, 2, 7, 89]), (367714, 487, [2, 2, 3, 3, 3, 113]), (341618, 443, [2, 3, 3, 3, 3, 293]), (372722, 495, [2, 2, 2, 7, 97]), (307754, 444, [2, 2, 2, 2, 13, 59]), (315434, 455, [2, 2, 3, 7, 61]), (370730, 495, [2, 2, 2, 2, 5, 43]), (338858, 468, [2, 2, 7, 13, 29]), (346538, 464, [2, 3, 11, 19, 19]), (316858, 447, [2, 2, 2, 13, 167])] = true) :=
  ⟨by decide +kernel⟩
private def c22_1 : PLift (checkSub 302230 377788 449 S22 2 1 1 0
    [(344841, 441, [2, 2, 3, 5, 7, 127]), (375945, 497, [2, 2, 2, 2, 5, 71]), (367673, 458, [2, 2, 2, 3, 7, 317]), (333653, 470, [2, 3, 3, 3, 47]), (302549, 409, [2, 2, 2, 11, 19, 31]), (341293, 473, [2, 2, 2, 2, 7, 53]), (338027, 449, [2, 3, 5, 5, 239]), (306923, 446, [2, 2, 3, 17, 43]), (316423, 454, [2, 2, 3, 7, 89]), (339287, 454, [2, 2, 5, 37, 41]), (316247, 454, [2, 2, 5, 5, 73]), (347351, 470, [2, 2, 3, 3, 11, 41]), (370391, 497, [2, 3, 3, 7]), (347063, 434, [2, 3, 3, 3, 11, 109]), (324023, 462, [2, 2, 2, 7, 73]), (323567, 461, [2, 2, 2, 3, 11, 19]), (308207, 453, [2, 2, 5, 31]), (363503, 485, [2, 2, 3, 3, 3, 101]), (361791, 486, [2, 2, 3, 3, 5, 43]), (307903, 397, [2, 2, 2, 3, 29, 103])] = true) :=
  ⟨by decide +kernel⟩
private lemma r22 (n : ℕ) (h0 : 302230 < n) (h1 : n ≤ 377788) : IsRepresentable n := by
  have hlt : n % 2 < 2 := Nat.mod_lt _ (by norm_num)
  interval_cases hm : n % 2
  · exact sub_sound c22_0.down n h0 h1 hm
  · exact sub_sound c22_1.down n h0 h1 hm
private def S23 : List (List (ℕ × ℕ × ℕ × ℕ) × Bool) :=
  [([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([(8, 0, 256, 131072)], true),
   ([(7, 1, 384, 392064), (8, 1, 768, 1570560)], true),
   ([(6, 2, 576, 951552), (7, 2, 1152, 3820032), (5, 2, 288, 236160), (8, 2, 2304, 15307776)], false),
   ([(9, 0, 512, 524288), (9, 1, 1536, 6286848), (9, 2, 4608, 61286400)], true),
   ([(4, 3, 432, 536112), (5, 3, 864, 2178144), (6, 3, 1728, 8779968), (7, 3, 3456, 35254656), (3, 3, 216, 129816), (8, 3, 6912, 141288192), (9, 3, 13824, 565691904)], true),
   ([(3, 4, 648, 1176768), (2, 4, 324, 274752), (4, 4, 1296, 4862592), (5, 4, 2592, 19761408), (6, 4, 5184, 79667712), (7, 4, 10368, 319915008), (8, 4, 20736, 1282148352)], true),
   ([(1, 5, 486, 531198), (2, 5, 972, 2477628), (3, 5, 1944, 10616184), (4, 5, 3888, 43876080), (5, 5, 7776, 178327008), (6, 5, 15552, 718953408)], false),
   ([(10, 0, 1024, 2097152), (10, 1, 3072, 25156608), (10, 2, 9216, 245256192)], true)]
private def c23_0 : PLift (checkSub 377788 472235 502 S23 2 0 0 1
    [(392868, 507, [2, 2, 3, 17, 37]), (383652, 495, [2, 3, 3, 3, 3, 101]), (387540, 507, [2, 2, 3, 5, 37]), (396756, 499, [2, 2, 2, 2, 13, 113]), (458164, 523, [2, 2, 3, 3, 7, 191]), (380572, 499, [2, 2, 2, 3, 5, 61]), (422620, 484, [2, 3, 3, 11, 19, 19]), (427228, 515, [2, 2, 2, 2, 17, 109]), (414844, 515, [2, 2, 2, 2, 13, 83]), (419452, 528, [2, 2, 5, 7, 11]), (434050, 535, [2, 2, 3, 5, 83]), (447874, 523, [2, 3, 7, 17, 53]), (413346, 516, [2, 2, 3, 3, 5, 79]), (379618, 487, [2, 2, 3, 7, 7, 41]), (393442, 476, [2, 2, 2, 7, 31, 31]), (378354, 480, [2, 3, 3, 3, 13, 47]), (421578, 508, [2, 2, 2, 2, 13, 167]), (449226, 543, [2, 2, 2, 3, 7, 43]), (453610, 547, [2, 3, 5, 13, 13]), (441946, 540, [2, 2, 2, 2, 7, 43]), (458554, 548, [2, 2, 7, 13, 23]), (443758, 544, [2, 3, 3, 7]), (412654, 500, [2, 2, 2, 2, 23, 103]), (469118, 551, [2, 2, 2, 3, 11, 53])] = true) :=
  ⟨by decide +kernel⟩
private def c23_1 : PLift (checkSub 377788 472235 502 S23 2 1 1 0
    [(430785, 534, [2, 3, 7, 79]), (385801, 490, [2, 2, 2, 3, 13, 83]), (416905, 493, [2, 3, 3, 23, 127]), (426441, 525, [2, 3, 3, 11, 67]), (471337, 553, [2, 2, 3, 5, 5, 43]), (455785, 550, [2, 3, 5, 7, 11]), (469209, 558, [2, 3, 11, 37]), (383673, 414, [2, 3, 11, 17, 113]), (405157, 517, [2, 3, 3, 3, 83]), (463349, 545, [2, 2, 3, 11, 137]), (435189, 537, [2, 2, 2, 3, 11, 11]), (450829, 541, [2, 3, 3, 11, 61]), (466381, 530, [2, 2, 2, 2, 19, 149]), (431389, 497, [2, 2, 7, 37, 59]), (451197, 538, [2, 2, 5, 5, 173]), (392519, 501, [2, 2, 7, 7, 83]), (461127, 549, [2, 2, 3, 5, 5, 31]), (443623, 542, [2, 2, 2, 2, 7, 29]), (456719, 518, [2, 2, 3, 19, 239]), (427407, 533, [2, 2, 5, 7, 11]), (379791, 501, [2, 2, 3, 5, 59]), (407439, 510, [2, 2, 2, 3, 17, 43]), (387391, 502, [2, 2, 3, 11, 73]), (418495, 525, [2, 2, 2, 5, 7, 19])] = true) :=
  ⟨by decide +kernel⟩
private lemma r23 (n : ℕ) (h0 : 377788 < n) (h1 : n ≤ 472235) : IsRepresentable n := by
  have hlt : n % 2 < 2 := Nat.mod_lt _ (by norm_num)
  interval_cases hm : n % 2
  · exact sub_sound c23_0.down n h0 h1 hm
  · exact sub_sound c23_1.down n h0 h1 hm
private def S24 : List (List (ℕ × ℕ × ℕ × ℕ) × Bool) :=
  [([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([(8, 0, 256, 131072)], true),
   ([(8, 1, 768, 1570560), (7, 1, 384, 392064)], true),
   ([(6, 2, 576, 951552), (7, 2, 1152, 3820032), (5, 2, 288, 236160), (8, 2, 2304, 15307776)], false),
   ([(9, 0, 512, 524288), (9, 1, 1536, 6286848), (9, 2, 4608, 61286400)], true),
   ([(4, 3, 432, 536112), (5, 3, 864, 2178144), (6, 3, 1728, 8779968), (7, 3, 3456, 35254656), (8, 3, 6912, 141288192), (9, 3, 13824, 565691904), (3, 3, 216, 129816)], true),
   ([(3, 4, 648, 1176768), (4, 4, 1296, 4862592), (2, 4, 324, 274752), (5, 4, 2592, 19761408), (6, 4, 5184, 79667712), (7, 4, 10368, 319915008), (8, 4, 20736, 1282148352)], true),
   ([(1, 5, 486, 531198), (2, 5, 972, 2477628), (3, 5, 1944, 10616184), (4, 5, 3888, 43876080), (5, 5, 7776, 178327008), (6, 5, 15552, 718953408)], false),
   ([(10, 0, 1024, 2097152), (10, 1, 3072, 25156608), (10, 2, 9216, 245256192), (10, 3, 27648, 2263845888)], true)]
private def c24_0 : PLift (checkSub 472235 590294 561 S24 2 0 0 1
    [(521176, 563, [2, 2, 7, 31, 53]), (500932, 559, [2, 3, 3, 5, 19, 19]), (547012, 604, [2, 3, 3, 5]), (582580, 619, [2, 2, 3, 7, 97]), (518204, 575, [2, 3, 3, 7, 179]), (580412, 619, [2, 2, 5, 13, 23]), (497852, 576, [2, 2, 7, 17]), (487100, 563, [2, 2, 2, 3, 7, 71]), (505020, 576, [2, 2, 3, 7, 7, 13]), (583202, 623, [2, 2, 2, 3, 5, 11]), (565410, 612, [2, 2, 3, 5, 5, 13]), (537762, 596, [2, 2, 7, 11, 17]), (585890, 615, [2, 2, 5, 23, 41]), (552098, 599, [2, 2, 3, 7, 13, 13]), (482978, 551, [2, 2, 3, 11, 211]), (576778, 568, [2, 3, 11, 17, 83]), (554538, 567, [2, 2, 3, 23, 263]), (476778, 552, [2, 3, 3, 11, 101]), (564202, 607, [2, 2, 2, 3, 17, 29]), (578026, 620, [2, 2, 2, 7, 31]), (504094, 571, [2, 3, 3, 23, 37]), (517918, 559, [2, 2, 3, 7, 19, 31]), (563550, 612, [2, 2, 2, 3, 5, 17]), (483678, 543, [2, 2, 3, 23, 151]), (510526, 583, [2, 2, 2, 3, 41])] = true) :=
  ⟨by decide +kernel⟩
private def c24_1 : PLift (checkSub 472235 590294 561 S24 2 1 1 0
    [(549013, 517, [2, 3, 3, 3, 41, 67]), (583277, 618, [2, 2, 5, 5, 107]), (489965, 570, [2, 2, 5, 5, 29]), (552173, 601, [2, 2, 2, 2, 23, 29]), (555805, 598, [2, 3, 7, 7, 67]), (540995, 598, [2, 2, 2, 13, 47]), (572099, 605, [2, 2, 3, 3, 11, 59]), (564771, 606, [2, 2, 3, 3, 5, 79]), (487011, 566, [2, 2, 2, 5, 13, 13]), (495067, 574, [2, 2, 3, 5, 19]), (558971, 597, [2, 2, 2, 2, 23, 67]), (489851, 554, [2, 3, 3, 3, 19, 29]), (520955, 589, [2, 2, 7, 31]), (583163, 614, [2, 2, 2, 3, 7, 107]), (527867, 593, [2, 3, 5, 23]), (493383, 573, [2, 2, 2, 3, 7, 7]), (490023, 542, [2, 2, 2, 2, 29, 107]), (536679, 594, [2, 3, 3, 3, 11, 13]), (554215, 597, [2, 2, 5, 5, 199]), (568039, 613, [2, 2, 3, 17, 23]), (531175, 582, [2, 2, 5, 7, 167]), (501135, 570, [2, 3, 5, 7, 67]), (551823, 546, [2, 3, 3, 3, 29, 67]), (579471, 621, [2, 2, 2, 3, 5, 11]), (507263, 578, [2, 3, 3, 3, 7, 17]), (569471, 614, [2, 2, 3, 3, 7, 17]), (476159, 549, [2, 2, 7, 11, 79])] = true) :=
  ⟨by decide +kernel⟩
private lemma r24 (n : ℕ) (h0 : 472235 < n) (h1 : n ≤ 590294) : IsRepresentable n := by
  have hlt : n % 2 < 2 := Nat.mod_lt _ (by norm_num)
  interval_cases hm : n % 2
  · exact sub_sound c24_0.down n h0 h1 hm
  · exact sub_sound c24_1.down n h0 h1 hm
private def S25 : List (List (ℕ × ℕ × ℕ × ℕ) × Bool) :=
  [([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], true),
   ([(8, 1, 768, 1570560), (7, 1, 384, 392064)], true),
   ([(6, 2, 576, 951552), (7, 2, 1152, 3820032), (8, 2, 2304, 15307776), (5, 2, 288, 236160)], false),
   ([(9, 0, 512, 524288), (9, 1, 1536, 6286848), (9, 2, 4608, 61286400)], true),
   ([(5, 3, 864, 2178144), (4, 3, 432, 536112), (6, 3, 1728, 8779968), (7, 3, 3456, 35254656), (8, 3, 6912, 141288192), (9, 3, 13824, 565691904)], true),
   ([(3, 4, 648, 1176768), (4, 4, 1296, 4862592), (5, 4, 2592, 19761408), (2, 4, 324, 274752), (6, 4, 5184, 79667712), (7, 4, 10368, 319915008), (8, 4, 20736, 1282148352)], true),
   ([(2, 5, 972, 2477628), (1, 5, 486, 531198), (3, 5, 1944, 10616184), (4, 5, 3888, 43876080), (5, 5, 7776, 178327008), (6, 5, 15552, 718953408), (7, 5, 31104, 2887104384)], false),
   ([(10, 0, 1024, 2097152), (10, 1, 3072, 25156608), (10, 2, 9216, 245256192), (10, 3, 27648, 2263845888)], true)]
private def c25_0 : PLift (checkSub 590294 737868 627 S25 2 0 0 1
    [(676848, 636, [2, 3, 11, 11, 97]), (615708, 636, [2, 3, 7, 13, 17]), (724572, 688, [2, 2, 5, 5, 149]), (603772, 628, [2, 3, 3, 5, 139]), (728188, 595, [2, 2, 2, 3, 19, 433]), (697084, 667, [2, 2, 3, 23, 109]), (698370, 676, [2, 2, 7, 11, 43]), (636514, 580, [2, 2, 3, 23, 479]), (605410, 631, [2, 2, 3, 7, 101]), (729826, 691, [2, 3, 3, 5, 5, 31]), (701194, 676, [2, 2, 3, 13, 103]), (623434, 567, [2, 2, 7, 31, 163]), (678954, 672, [2, 3, 11, 29]), (657962, 639, [2, 2, 2, 5, 5, 229]), (609630, 572, [2, 2, 5, 7, 23, 37]), (734046, 696, [2, 3, 5, 7, 37]), (687966, 676, [2, 2, 2, 5, 71]), (634942, 644, [2, 2, 2, 5, 7, 47]), (681598, 663, [2, 2, 2, 2, 17, 83]), (601086, 624, [2, 3, 3, 3, 3, 107]), (725502, 695, [2, 2, 2, 2, 2, 41])] = true) :=
  ⟨by decide +kernel⟩
private def c25_1 : PLift (checkSub 590294 737868 627 S25 2 1 1 0
    [(624001, 642, [2, 2, 7, 7, 31]), (706945, 685, [2, 3, 5, 5, 23]), (598081, 626, [2, 2, 5, 23, 23]), (688253, 674, [2, 2, 2, 3, 13, 23]), (593923, 622, [2, 2, 3, 19, 61]), (718339, 502, [2, 2, 2, 3, 23, 617]), (687235, 677, [2, 2, 2, 2, 5]), (592419, 613, [2, 2, 2, 2, 23, 79]), (666267, 654, [2, 2, 3, 3, 5, 139]), (638619, 622, [2, 2, 7, 7, 13, 23]), (716379, 690, [2, 3, 3, 11, 13]), (640519, 653, [2, 2, 2, 2, 7, 11]), (654343, 622, [2, 2, 2, 3, 19, 163]), (648199, 654, [2, 2, 2, 11, 79]), (623239, 613, [2, 2, 3, 7, 23, 31]), (609415, 634, [2, 3, 11, 103]), (733831, 693, [2, 2, 7, 17, 29]), (617095, 637, [2, 2, 2, 3, 5, 73]), (601543, 605, [2, 2, 2, 7, 23, 41]), (718279, 646, [2, 2, 3, 3, 31, 83]), (607687, 634, [2, 3, 5, 13, 13]), (643623, 645, [2, 2, 3, 3, 7, 79]), (622191, 642, [2, 3, 3, 3, 79]), (657183, 621, [2, 2, 2, 3, 37, 89]), (734943, 693, [2, 2, 3, 11, 113])] = true) :=
  ⟨by decide +kernel⟩
private lemma r25 (n : ℕ) (h0 : 590294 < n) (h1 : n ≤ 737868) : IsRepresentable n := by
  have hlt : n % 2 < 2 := Nat.mod_lt _ (by norm_num)
  interval_cases hm : n % 2
  · exact sub_sound c25_0.down n h0 h1 hm
  · exact sub_sound c25_1.down n h0 h1 hm
private def S26 : List (List (ℕ × ℕ × ℕ × ℕ) × Bool) :=
  [([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([(9, 0, 512, 524288)], true),
   ([(8, 1, 768, 1570560), (9, 1, 1536, 6286848), (7, 1, 384, 392064)], true),
   ([(6, 2, 576, 951552), (7, 2, 1152, 3820032), (8, 2, 2304, 15307776), (9, 2, 4608, 61286400), (5, 2, 288, 236160)], false),
   ([(10, 0, 1024, 2097152), (10, 1, 3072, 25156608), (10, 2, 9216, 245256192)], true),
   ([(5, 3, 864, 2178144), (4, 3, 432, 536112), (6, 3, 1728, 8779968), (7, 3, 3456, 35254656), (8, 3, 6912, 141288192), (9, 3, 13824, 565691904), (10, 3, 27648, 2263845888)], true),
   ([(3, 4, 648, 1176768), (4, 4, 1296, 4862592), (5, 4, 2592, 19761408), (2, 4, 324, 274752), (6, 4, 5184, 79667712), (7, 4, 10368, 319915008), (8, 4, 20736, 1282148352)], true),
   ([(2, 5, 972, 2477628), (1, 5, 486, 531198), (3, 5, 1944, 10616184), (4, 5, 3888, 43876080), (5, 5, 7776, 178327008), (6, 5, 15552, 718953408), (7, 5, 31104, 2887104384)], false),
   ([(11, 0, 2048, 8388608), (11, 1, 6144, 100644864), (11, 2, 18432, 981245952)], true)]
private def c26_0 : PLift (checkSub 737868 922336 701 S26 4 0 0 1
    [(807952, 731, [2, 2, 2, 7, 11, 11]), (870160, 760, [2, 2, 3, 3, 5, 23]), (776848, 699, [2, 2, 2, 7, 7, 113]), (901264, 775, [2, 3, 7, 17]), (860284, 748, [2, 3, 3, 29, 41]), (829180, 736, [2, 2, 3, 13, 109]), (766972, 703, [2, 3, 3, 5, 17, 17])] = true) :=
  ⟨by decide +kernel⟩
private def c26_1 : PLift (checkSub 737868 922336 701 S26 4 1 1 0
    [(768225, 702, [2, 3, 5, 11, 89]), (892641, 750, [2, 3, 3, 7, 17, 23]), (830433, 741, [2, 3, 3, 3, 7, 19]), (809509, 733, [2, 3, 3, 3, 73]), (747301, 685, [2, 3, 7, 7, 149]), (871717, 761, [2, 2, 2, 7, 61]), (778405, 718, [2, 3, 11, 83]), (902821, 754, [2, 2, 2, 3, 11, 191]), (840613, 742, [2, 3, 3, 29, 29]), (751189, 661, [2, 3, 3, 7, 7, 109]), (813397, 733, [2, 3, 3, 3, 5, 29]), (812669, 698, [2, 2, 3, 13, 17, 31]), (874877, 758, [2, 3, 3, 5, 149])] = true) :=
  ⟨by decide +kernel⟩
private def c26_2 : PLift (checkSub 737868 922336 701 S26 4 2 2 3
    [(885346, 756, [2, 2, 5, 7, 7, 29]), (760930, 712, [2, 3, 5, 29]), (810082, 735, [2, 2, 2, 2, 7]), (872290, 760, [2, 3, 5, 11, 19]), (823138, 736, [2, 3, 3, 3, 7, 29]), (903394, 772, [2, 2, 3, 19, 43]), (778978, 631, [2, 2, 3, 3, 13, 389]), (854242, 736, [2, 3, 3, 3, 19, 41]), (916450, 780, [2, 2, 2, 2, 5, 53]), (803370, 720, [2, 3, 5, 13, 67]), (906794, 756, [2, 2, 7, 13, 137]), (782378, 700, [2, 2, 2, 2, 19, 157]), (865578, 759, [2, 2, 3, 3, 3, 17]), (741030, 700, [2, 2, 5, 11, 29]), (865446, 756, [2, 2, 2, 3, 5, 71]), (803238, 671, [2, 2, 7, 19, 241]), (902254, 772, [2, 2, 2, 3, 19, 19]), (840046, 708, [2, 2, 2, 13, 23, 37]), (746734, 703, [2, 2, 3, 13, 37]), (808942, 703, [2, 2, 3, 5, 11, 103]), (796254, 639, [2, 2, 3, 23, 23, 29]), (858462, 748, [2, 2, 5, 11, 89]), (851422, 751, [2, 2, 3, 3, 7, 23]), (912126, 771, [2, 3, 5, 5, 139]), (849918, 687, [2, 2, 3, 3, 59, 67])] = true) :=
  ⟨by decide +kernel⟩
private def c26_3 : PLift (checkSub 737868 922336 701 S26 4 3 3 2
    [(842755, 741, [2, 2, 2, 2, 23, 53]), (780547, 697, [2, 3, 3, 13, 223]), (811651, 733, [2, 2, 3, 3, 13, 13]), (749443, 706, [2, 3, 3, 7, 17]), (860199, 753, [2, 3, 3, 13, 43]), (768039, 690, [2, 3, 3, 23, 131]), (892455, 742, [2, 2, 5, 17, 197]), (846375, 742, [2, 2, 5, 5, 11, 19]), (837671, 741, [2, 2, 5, 7, 103]), (810023, 734, [2, 2, 2, 2, 3, 47]), (797991, 726, [2, 2, 3, 3, 5, 43]), (908583, 753, [2, 3, 3, 17, 191]), (747815, 677, [2, 2, 3, 3, 5, 337]), (775463, 713, [2, 3, 3, 11, 67]), (901903, 769, [2, 3, 3, 7, 11, 11]), (905791, 742, [2, 2, 3, 3, 23, 97]), (774463, 697, [2, 3, 3, 13, 197]), (843583, 750, [2, 2, 2, 2, 13]), (898879, 769, [2, 3, 3, 7, 97]), (750271, 706, [2, 3, 3, 3, 5, 11]), (805567, 721, [2, 3, 7, 7, 89]), (874687, 750, [2, 2, 2, 2, 19, 103]), (743359, 701, [2, 2, 2, 2, 7, 59])] = true) :=
  ⟨by decide +kernel⟩
private lemma r26 (n : ℕ) (h0 : 737868 < n) (h1 : n ≤ 922336) : IsRepresentable n := by
  have hlt : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases hm : n % 4
  · exact sub_sound c26_0.down n h0 h1 hm
  · exact sub_sound c26_1.down n h0 h1 hm
  · exact sub_sound c26_2.down n h0 h1 hm
  · exact sub_sound c26_3.down n h0 h1 hm
private def S27 : List (List (ℕ × ℕ × ℕ × ℕ) × Bool) :=
  [([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([(9, 0, 512, 524288)], true),
   ([(8, 1, 768, 1570560), (9, 1, 1536, 6286848), (7, 1, 384, 392064)], true),
   ([(6, 2, 576, 951552), (7, 2, 1152, 3820032), (8, 2, 2304, 15307776), (9, 2, 4608, 61286400)], false),
   ([(10, 0, 1024, 2097152), (10, 1, 3072, 25156608), (10, 2, 9216, 245256192)], true),
   ([(5, 3, 864, 2178144), (6, 3, 1728, 8779968), (4, 3, 432, 536112), (7, 3, 3456, 35254656), (8, 3, 6912, 141288192), (9, 3, 13824, 565691904), (10, 3, 27648, 2263845888)], true),
   ([(3, 4, 648, 1176768), (4, 4, 1296, 4862592), (5, 4, 2592, 19761408), (6, 4, 5184, 79667712), (7, 4, 10368, 319915008), (2, 4, 324, 274752), (8, 4, 20736, 1282148352)], true),
   ([(2, 5, 972, 2477628), (3, 5, 1944, 10616184), (1, 5, 486, 531198), (4, 5, 3888, 43876080), (5, 5, 7776, 178327008), (6, 5, 15552, 718953408), (7, 5, 31104, 2887104384)], false),
   ([(11, 0, 2048, 8388608), (11, 1, 6144, 100644864), (11, 2, 18432, 981245952)], true)]
private def c27_0 : PLift (checkSub 922336 1152920 784 S27 4 0 0 1
    [(963968, 795, [2, 2, 2, 13, 157]), (1022240, 812, [2, 3, 5, 19, 59]), (958136, 791, [2, 3, 5, 23, 29]), (1144760, 872, [2, 2, 3, 5, 7, 11]), (1020344, 776, [2, 2, 3, 3, 13, 251]), (985804, 799, [2, 3, 3, 7, 227]), (923596, 751, [2, 3, 5, 23, 113]), (1048012, 824, [2, 2, 2, 5, 7, 107]), (1149100, 875, [2, 2, 5, 5, 11]), (962476, 796, [2, 3, 5, 5, 83]), (1086892, 844, [2, 3, 3, 5, 11, 19]), (1036348, 772, [2, 3, 3, 7, 11, 103]), (1098556, 700, [2, 3, 3, 3, 23, 293]), (1044156, 831, [2, 3, 3, 5, 97]), (981948, 807, [2, 3, 11, 83])] = true) :=
  ⟨by decide +kernel⟩
private def c27_1 : PLift (checkSub 922336 1152920 784 S27 4 1 1 0
    [] = true) :=
  ⟨by decide +kernel⟩
private def c27_2 : PLift (checkSub 922336 1152920 784 S27 4 2 2 3
    [(963106, 796, [2, 2, 2, 3, 5, 109]), (1025314, 667, [2, 3, 11, 61, 89]), (1146018, 552, [2, 3, 3, 11, 59, 59]), (1021602, 823, [2, 2, 5, 7, 43]), (1083810, 847, [2, 2, 2, 5, 7, 29]), (1088530, 852, [2, 2, 5, 5]), (1026322, 808, [2, 3, 3, 5, 17, 31]), (1150738, 876, [2, 2, 2, 2, 7]), (1105490, 855, [2, 2, 5, 7, 67]), (925234, 783, [2, 2, 2, 7, 107]), (1049650, 835, [2, 3, 3, 5, 47]), (1111858, 847, [2, 2, 2, 3, 11, 137]), (1012234, 748, [2, 2, 2, 3, 31, 233]), (950026, 791, [2, 2, 5, 5, 7, 17]), (1074442, 844, [2, 2, 2, 3, 5, 53]), (1058890, 812, [2, 2, 2, 5, 7, 251]), (1021898, 812, [2, 2, 2, 3, 19, 73]), (1028266, 828, [2, 2, 2, 2, 19]), (969222, 795, [2, 3, 3, 11, 109]), (1093638, 852, [2, 2, 2, 3, 7, 31]), (1031430, 828, [2, 2, 3, 17, 17]), (1051310, 836, [2, 2, 2, 3, 3, 47]), (989102, 804, [2, 2, 2, 5, 7, 71]), (1113518, 847, [2, 2, 7, 7, 193]), (1146910, 871, [2, 2, 2, 3, 17, 23]), (960286, 788, [2, 2, 2, 2, 31, 59]), (1084702, 839, [2, 2, 2, 5, 17, 43]), (1139294, 871, [2, 2, 2, 13, 17]), (1100254, 855, [2, 2, 2, 2, 7, 37]), (997118, 815, [2, 2, 3, 3, 3, 11]), (929534, 764, [2, 2, 3, 23, 197])] = true) :=
  ⟨by decide +kernel⟩
private def c27_3 : PLift (checkSub 922336 1152920 784 S27 4 3 3 2
    [(1038499, 829, [2, 2, 3, 11, 61]), (1082579, 830, [2, 2, 3, 3, 7, 197]), (1145419, 874, [2, 3, 7]), (958795, 797, [2, 2, 5, 11, 29]), (1083211, 838, [2, 2, 2, 3, 13, 97]), (1028779, 826, [2, 3, 3, 3, 107]), (1090987, 846, [2, 2, 7, 7, 7, 13]), (966571, 773, [2, 2, 2, 11, 11, 73]), (1112187, 858, [2, 3, 3, 3, 5, 31]), (1065083, 842, [2, 3, 7, 7, 7]), (925563, 777, [2, 3, 3, 3, 13, 29]), (1049979, 834, [2, 3, 11, 107]), (1127291, 866, [2, 3, 3, 5, 31]), (1002875, 805, [2, 2, 2, 5, 11, 71]), (1143547, 870, [2, 2, 2, 13, 83]), (956923, 797, [2, 2, 7, 7, 23]), (928839, 786, [2, 3, 3, 3, 47]), (1115463, 846, [2, 2, 2, 3, 41, 43]), (991047, 789, [2, 2, 3, 5, 31, 31]), (967111, 802, [2, 3, 11, 41]), (1106599, 845, [2, 2, 2, 2, 13, 173]), (1028839, 817, [2, 3, 7, 23, 29]), (1091047, 853, [2, 2, 3, 5]), (1000631, 809, [2, 3, 3, 29, 37]), (1062839, 806, [2, 2, 3, 7, 7, 151]), (938423, 766, [2, 2, 2, 2, 19, 193]), (1119599, 857, [2, 3, 7, 19, 23])] = true) :=
  ⟨by decide +kernel⟩
private lemma r27 (n : ℕ) (h0 : 922336 < n) (h1 : n ≤ 1152920) : IsRepresentable n := by
  have hlt : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases hm : n % 4
  · exact sub_sound c27_0.down n h0 h1 hm
  · exact sub_sound c27_1.down n h0 h1 hm
  · exact sub_sound c27_2.down n h0 h1 hm
  · exact sub_sound c27_3.down n h0 h1 hm
private def S28 : List (List (ℕ × ℕ × ℕ × ℕ) × Bool) :=
  [([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([(9, 0, 512, 524288)], true),
   ([(8, 1, 768, 1570560), (9, 1, 1536, 6286848), (7, 1, 384, 392064)], true),
   ([(7, 2, 1152, 3820032), (6, 2, 576, 951552), (8, 2, 2304, 15307776), (9, 2, 4608, 61286400)], false),
   ([(10, 0, 1024, 2097152), (10, 1, 3072, 25156608), (10, 2, 9216, 245256192)], true),
   ([(5, 3, 864, 2178144), (6, 3, 1728, 8779968), (7, 3, 3456, 35254656), (4, 3, 432, 536112), (8, 3, 6912, 141288192), (9, 3, 13824, 565691904), (10, 3, 27648, 2263845888)], true),
   ([(3, 4, 648, 1176768), (4, 4, 1296, 4862592), (5, 4, 2592, 19761408), (6, 4, 5184, 79667712), (7, 4, 10368, 319915008), (8, 4, 20736, 1282148352), (9, 4, 41472, 5133570048)], true),
   ([(2, 5, 972, 2477628), (3, 5, 1944, 10616184), (4, 5, 3888, 43876080), (1, 5, 486, 531198), (5, 5, 7776, 178327008), (6, 5, 15552, 718953408), (7, 5, 31104, 2887104384)], false),
   ([(11, 0, 2048, 8388608), (11, 1, 6144, 100644864), (11, 2, 18432, 981245952)], true)]
private def c28_0 : PLift (checkSub 1152920 1441150 876 S28 4 0 0 1
    [(1332736, 931, [2, 2, 3, 5, 19, 29]), (1394944, 955, [2, 2, 2, 3, 7, 163]), (1204352, 888, [2, 2, 5, 7, 157]), (1390976, 959, [2, 3, 3, 3, 13, 17]), (1346384, 908, [2, 3, 3, 29, 211]), (1337200, 944, [2, 2, 2, 11, 11]), (1284976, 916, [2, 3, 5, 5, 179]), (1153676, 875, [2, 2, 3, 11, 43]), (1402508, 947, [2, 2, 2, 3, 29, 83]), (1340300, 935, [2, 3, 3, 3, 5, 109]), (1379740, 955, [2, 2, 3, 5, 7, 29]), (1364188, 952, [2, 2, 2, 3, 7, 31]), (1301980, 928, [2, 2, 3, 7, 127]), (1177532, 875, [2, 2, 3, 23, 107]), (1426364, 959, [2, 3, 3, 11, 239]), (1248188, 911, [2, 3, 3, 11, 19])] = true) :=
  ⟨by decide +kernel⟩
private def c28_1 : PLift (checkSub 1152920 1441150 876 S28 4 1 1 0
    [(1313489, 926, [2, 3, 3, 23, 67]), (1297097, 893, [2, 3, 5, 31, 109]), (1305845, 929, [2, 2, 3, 11, 89]), (1243637, 889, [2, 2, 2, 5, 5, 293]), (1310573, 926, [2, 3, 3, 7, 197]), (1267037, 902, [2, 3, 7, 19, 59])] = true) :=
  ⟨by decide +kernel⟩
private def c28_2 : PLift (checkSub 1152920 1441150 876 S28 4 2 2 3
    [(1270730, 920, [2, 3, 5, 53]), (1187786, 879, [2, 2, 2, 2, 31, 59]), (1436618, 935, [2, 2, 3, 3, 7, 499]), (1387562, 959, [2, 2, 2, 3, 5, 71]), (1325354, 935, [2, 2, 3, 17, 71]), (1277098, 919, [2, 2, 3, 19, 47]), (1194154, 892, [2, 2, 2, 2, 3, 23]), (1380778, 959, [2, 2, 2, 7, 31]), (1214890, 900, [2, 2, 5, 17]), (1347098, 908, [2, 2, 2, 3, 31, 149]), (1160474, 879, [2, 2, 2, 2, 2, 61]), (1409306, 959, [2, 2, 2, 3, 13, 97]), (1364122, 940, [2, 2, 2, 3, 23, 71]), (1259674, 916, [2, 2, 3, 3, 43]), (1301914, 928, [2, 3, 3, 19, 31]), (1197466, 856, [2, 3, 5, 37, 89]), (1396570, 964, [2, 2, 3, 7, 37]), (1172090, 875, [2, 3, 5, 11, 73]), (1420922, 968, [2, 3, 5, 23, 23]), (1199738, 872, [2, 3, 3, 7, 11, 43]), (1162502, 871, [2, 2, 2, 2, 7, 223]), (1411334, 872, [2, 3, 7, 11, 587]), (1301902, 931, [2, 3, 7, 53]), (1309358, 932, [2, 2, 2, 3, 7, 41]), (1344254, 935, [2, 2, 2, 3, 13, 107]), (1178366, 876, [2, 2, 5, 19, 73]), (1427198, 956, [2, 2, 3, 3, 19, 83]), (1282046, 919, [2, 2, 2, 2, 11, 89]), (1364990, 911, [2, 2, 3, 3, 17, 197])] = true) :=
  ⟨by decide +kernel⟩
private def c28_3 : PLift (checkSub 1152920 1441150 876 S28 4 3 3 2
    [(1208387, 877, [2, 2, 7, 11, 179]), (1223251, 889, [2, 3, 3, 11, 193]), (1161043, 877, [2, 2, 3, 11, 59]), (1409875, 961, [2, 3, 3, 7, 199]), (1215155, 890, [2, 3, 3, 5, 5, 61]), (1152947, 833, [2, 3, 5, 11, 11, 31]), (1401779, 950, [2, 2, 2, 3, 43, 47]), (1214219, 893, [2, 2, 3, 23, 67]), (1288219, 925, [2, 2, 3, 19, 23]), (1350427, 946, [2, 3, 7, 7, 29]), (1303771, 926, [2, 2, 5, 17, 53]), (1243259, 893, [2, 2, 3, 17, 233]), (1281095, 914, [2, 3, 3, 3, 17, 31]), (1360967, 949, [2, 2, 5, 17, 31]), (1194023, 881, [2, 3, 3, 23, 73]), (1380647, 953, [2, 3, 3, 5, 11, 19]), (1355431, 950, [2, 2, 7, 7, 11]), (1254055, 913, [2, 3, 3, 3, 7, 11]), (1191847, 886, [2, 2, 3, 3, 3, 137]), (1440679, 949, [2, 2, 3, 3, 23, 109]), (1293223, 925, [2, 2, 2, 3, 7, 61]), (1339879, 934, [2, 2, 3, 11, 241]), (1238503, 901, [2, 2, 3, 7, 11, 23]), (1258679, 893, [2, 2, 2, 3, 43, 61])] = true) :=
  ⟨by decide +kernel⟩
private lemma r28 (n : ℕ) (h0 : 1152920 < n) (h1 : n ≤ 1441150) : IsRepresentable n := by
  have hlt : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases hm : n % 4
  · exact sub_sound c28_0.down n h0 h1 hm
  · exact sub_sound c28_1.down n h0 h1 hm
  · exact sub_sound c28_2.down n h0 h1 hm
  · exact sub_sound c28_3.down n h0 h1 hm
private def S29 : List (List (ℕ × ℕ × ℕ × ℕ) × Bool) :=
  [([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([(9, 0, 512, 524288)], true),
   ([(8, 1, 768, 1570560), (9, 1, 1536, 6286848), (7, 1, 384, 392064)], true),
   ([(7, 2, 1152, 3820032), (8, 2, 2304, 15307776), (6, 2, 576, 951552), (9, 2, 4608, 61286400)], false),
   ([(10, 0, 1024, 2097152), (10, 1, 3072, 25156608), (10, 2, 9216, 245256192)], true),
   ([(5, 3, 864, 2178144), (6, 3, 1728, 8779968), (7, 3, 3456, 35254656), (8, 3, 6912, 141288192), (4, 3, 432, 536112), (9, 3, 13824, 565691904), (10, 3, 27648, 2263845888)], true),
   ([(4, 4, 1296, 4862592), (3, 4, 648, 1176768), (5, 4, 2592, 19761408), (6, 4, 5184, 79667712), (7, 4, 10368, 319915008), (8, 4, 20736, 1282148352), (9, 4, 41472, 5133570048)], true),
   ([(2, 5, 972, 2477628), (3, 5, 1944, 10616184), (4, 5, 3888, 43876080), (1, 5, 486, 531198), (5, 5, 7776, 178327008), (6, 5, 15552, 718953408), (7, 5, 31104, 2887104384)], false),
   ([(11, 0, 2048, 8388608), (11, 1, 6144, 100644864), (11, 2, 18432, 981245952)], true),
   ([(1, 6, 1458, 4782240), (2, 6, 2916, 22313232), (3, 6, 5832, 95621472), (4, 6, 11664, 395222976), (5, 6, 23328, 1606366080), (6, 6, 46656, 6476412672)], true)]
private def c29_0 : PLift (checkSub 1441150 1801438 980 S29 4 0 0 1
    [(1498624, 963, [2, 2, 7, 17, 227]), (1747136, 1052, [2, 3, 3, 31, 157]), (1630496, 1031, [2, 3, 5, 23, 53]), (1696496, 1051, [2, 2, 2, 5, 17, 59]), (1651532, 1048, [2, 2, 2, 5, 5, 23]), (1628204, 1040, [2, 2, 3, 17, 31]), (1561660, 1015, [2, 3, 3, 5, 11, 17])] = true) :=
  ⟨by decide +kernel⟩
private def c29_1 : PLift (checkSub 1441150 1801438 980 S29 4 1 1 0
    [(1591369, 997, [2, 3, 3, 13, 431]), (1777993, 1082, [2, 2, 2, 2, 23, 61]), (1672601, 1050, [2, 2, 2, 2, 7, 173]), (1645401, 1038, [2, 3, 3, 3, 19, 29]), (1497657, 994, [2, 2, 5, 5, 7, 23]), (1680377, 1058, [2, 2, 3, 5, 31]), (1468301, 985, [2, 2, 2, 2, 29, 29]), (1671053, 929, [2, 2, 3, 3, 37, 283]), (1584941, 1026, [2, 2, 2, 5, 7, 23]), (1787693, 1082, [2, 2, 3, 3, 19, 47])] = true) :=
  ⟨by decide +kernel⟩
private def c29_2 : PLift (checkSub 1441150 1801438 980 S29 4 2 2 3
    [(1768394, 1067, [2, 3, 7, 31, 47]), (1525930, 1007, [2, 2, 2, 2, 5, 67]), (1442986, 979, [2, 3, 3, 17, 19]), (1629610, 1036, [2, 2, 2, 3, 29, 29]), (1712554, 940, [2, 2, 2, 3, 31, 521]), (1698410, 1064, [2, 3, 7, 19]), (1448570, 980, [2, 2, 3, 3, 5, 47]), (1676030, 1044, [2, 2, 2, 2, 19, 137])] = true) :=
  ⟨by decide +kernel⟩
private def c29_3 : PLift (checkSub 1441150 1801438 980 S29 4 3 3 2
    [(1791779, 1093, [2, 2, 2, 2, 2, 11]), (1472083, 970, [2, 3, 3, 19, 179]), (1658707, 1037, [2, 2, 7, 17, 97]), (1649867, 1038, [2, 2, 5, 29, 59]), (1598571, 1029, [2, 2, 2, 3, 11, 41]), (1641211, 1046, [2, 2, 2, 2, 5, 7]), (1454587, 981, [2, 2, 2, 2, 7, 103]), (1660615, 1046, [2, 2, 7, 23, 31]), (1473991, 989, [2, 2, 2, 11, 83]), (1713607, 1062, [2, 2, 7, 17, 47]), (1691687, 1049, [2, 3, 5, 19, 73]), (1542551, 1005, [2, 2, 2, 2, 17, 103]), (1791383, 1082, [2, 3, 3, 11, 181]), (1612535, 1030, [2, 2, 5, 5, 7, 31])] = true) :=
  ⟨by decide +kernel⟩
private lemma r29 (n : ℕ) (h0 : 1441150 < n) (h1 : n ≤ 1801438) : IsRepresentable n := by
  have hlt : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases hm : n % 4
  · exact sub_sound c29_0.down n h0 h1 hm
  · exact sub_sound c29_1.down n h0 h1 hm
  · exact sub_sound c29_2.down n h0 h1 hm
  · exact sub_sound c29_3.down n h0 h1 hm
private def S30 : List (List (ℕ × ℕ × ℕ × ℕ) × Bool) :=
  [([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([(9, 0, 512, 524288)], true),
   ([(9, 1, 1536, 6286848), (8, 1, 768, 1570560)], true),
   ([(7, 2, 1152, 3820032), (8, 2, 2304, 15307776), (6, 2, 576, 951552), (9, 2, 4608, 61286400)], false),
   ([(10, 0, 1024, 2097152), (10, 1, 3072, 25156608), (10, 2, 9216, 245256192)], true),
   ([(5, 3, 864, 2178144), (6, 3, 1728, 8779968), (7, 3, 3456, 35254656), (8, 3, 6912, 141288192), (9, 3, 13824, 565691904), (4, 3, 432, 536112), (10, 3, 27648, 2263845888)], true),
   ([(4, 4, 1296, 4862592), (5, 4, 2592, 19761408), (3, 4, 648, 1176768), (6, 4, 5184, 79667712), (7, 4, 10368, 319915008), (8, 4, 20736, 1282148352), (9, 4, 41472, 5133570048)], true),
   ([(2, 5, 972, 2477628), (3, 5, 1944, 10616184), (4, 5, 3888, 43876080), (5, 5, 7776, 178327008), (6, 5, 15552, 718953408), (1, 5, 486, 531198), (7, 5, 31104, 2887104384)], false),
   ([(11, 0, 2048, 8388608), (11, 1, 6144, 100644864), (11, 2, 18432, 981245952)], true),
   ([(1, 6, 1458, 4782240), (2, 6, 2916, 22313232), (3, 6, 5832, 95621472), (4, 6, 11664, 395222976), (5, 6, 23328, 1606366080), (6, 6, 46656, 6476412672)], true)]
private def c30_0 : PLift (checkSub 1801438 2251798 1096 S30 4 0 0 1
    [(1973200, 1147, [2, 2, 2, 3, 3, 5]), (2166512, 1199, [2, 3, 3, 5, 7, 17]), (2165528, 1196, [2, 3, 3, 17, 67])] = true) :=
  ⟨by decide +kernel⟩
private def c30_1 : PLift (checkSub 1801438 2251798 1096 S30 4 1 1 0
    [(1825697, 1082, [2, 2, 2, 3, 37, 79])] = true) :=
  ⟨by decide +kernel⟩
private def c30_2 : PLift (checkSub 1801438 2251798 1096 S30 4 2 2 3
    [(1918250, 1115, [2, 3, 5, 7, 257]), (1823018, 1091, [2, 3, 3, 13, 163]), (1929834, 1119, [2, 2, 2, 3, 41, 53]), (1984106, 1143, [2, 2, 7, 19, 47]), (2085146, 1175, [2, 2, 3, 3, 3, 137]), (2095294, 1144, [2, 3, 7, 29, 109])] = true) :=
  ⟨by decide +kernel⟩
private def c30_3 : PLift (checkSub 1801438 2251798 1096 S30 4 3 3 2
    [(2040611, 1166, [2, 2, 3, 5, 31]), (2093099, 1181, [2, 2, 3, 3, 43]), (1844267, 1082, [2, 3, 3, 3, 31, 53]), (2177435, 1202, [2, 3, 5, 19, 19]), (2127143, 1190, [2, 2, 3, 13, 23]), (1878311, 1118, [2, 2, 2, 2, 3, 83]), (2132375, 1166, [2, 2, 2, 3, 47, 83])] = true) :=
  ⟨by decide +kernel⟩
private lemma r30 (n : ℕ) (h0 : 1801438 < n) (h1 : n ≤ 2251798) : IsRepresentable n := by
  have hlt : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases hm : n % 4
  · exact sub_sound c30_0.down n h0 h1 hm
  · exact sub_sound c30_1.down n h0 h1 hm
  · exact sub_sound c30_2.down n h0 h1 hm
  · exact sub_sound c30_3.down n h0 h1 hm
private def S31 : List (List (ℕ × ℕ × ℕ × ℕ) × Bool) :=
  [([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], true),
   ([(9, 1, 1536, 6286848), (8, 1, 768, 1570560)], true),
   ([(7, 2, 1152, 3820032), (8, 2, 2304, 15307776), (9, 2, 4608, 61286400), (6, 2, 576, 951552)], false),
   ([(10, 0, 1024, 2097152), (10, 1, 3072, 25156608), (10, 2, 9216, 245256192)], true),
   ([(6, 3, 1728, 8779968), (5, 3, 864, 2178144), (7, 3, 3456, 35254656), (8, 3, 6912, 141288192), (9, 3, 13824, 565691904), (10, 3, 27648, 2263845888)], true),
   ([(4, 4, 1296, 4862592), (5, 4, 2592, 19761408), (3, 4, 648, 1176768), (6, 4, 5184, 79667712), (7, 4, 10368, 319915008), (8, 4, 20736, 1282148352), (9, 4, 41472, 5133570048)], true),
   ([(2, 5, 972, 2477628), (3, 5, 1944, 10616184), (4, 5, 3888, 43876080), (5, 5, 7776, 178327008), (6, 5, 15552, 718953408), (7, 5, 31104, 2887104384)], false),
   ([(11, 0, 2048, 8388608), (11, 1, 6144, 100644864), (11, 2, 18432, 981245952), (11, 3, 55296, 9057540096)], true),
   ([(1, 6, 1458, 4782240), (2, 6, 2916, 22313232), (3, 6, 5832, 95621472), (4, 6, 11664, 395222976), (5, 6, 23328, 1606366080), (6, 6, 46656, 6476412672)], true)]
private def c31_0 : PLift (checkSub 2251798 2814748 1225 S31 4 0 0 1
    [(2672000, 1268, [2, 3, 11, 59, 67]), (2764064, 1343, [2, 3, 7, 17, 83]), (2432288, 1268, [2, 3, 3, 11, 107]), (2791712, 1364, [2, 3, 5, 5, 11]), (2621296, 1315, [2, 2, 3, 3, 11, 71]), (2297252, 1199, [2, 3, 5, 5, 23, 41]), (2798804, 1336, [2, 2, 2, 2, 17, 449]), (2686580, 1320, [2, 2, 2, 5, 7, 263]), (2646668, 1292, [2, 3, 11, 41, 53]), (2486204, 1244, [2, 3, 7, 7, 563])] = true) :=
  ⟨by decide +kernel⟩
private def c31_1 : PLift (checkSub 2251798 2814748 1225 S31 4 1 1 0
    [(2398421, 1226, [2, 2, 3, 5, 29, 83]), (2752757, 1349, [2, 3, 5, 7, 113]), (2441245, 1265, [2, 2, 5, 31, 67]), (2333021, 1242, [2, 2, 7, 7, 101]), (2575709, 1310, [2, 3, 3, 3, 41])] = true) :=
  ⟨by decide +kernel⟩
private def c31_2 : PLift (checkSub 2251798 2814748 1225 S31 4 2 2 3
    [(2717090, 1332, [2, 2, 5, 7, 13, 31]), (2745938, 1304, [2, 3, 3, 3, 19, 191]), (2664746, 1328, [2, 3, 3, 3, 7, 53]), (2554154, 1303, [2, 2, 7, 17, 17]), (2618666, 1271, [2, 2, 3, 5, 7, 467]), (2452778, 1276, [2, 2, 2, 2, 17, 41]), (2569514, 1292, [2, 2, 2, 3, 11, 251]), (2325226, 1215, [2, 2, 2, 7, 11, 181]), (2511982, 1287, [2, 2, 2, 11, 11, 29]), (2605294, 1135, [2, 2, 3, 3, 53, 353])] = true) :=
  ⟨by decide +kernel⟩
private def c31_3 : PLift (checkSub 2251798 2814748 1225 S31 4 3 3 2
    [(2516039, 1289, [2, 3, 7, 7, 83]), (2771015, 1350, [2, 2, 5, 7, 271]), (2704751, 1342, [2, 2, 2, 7, 71])] = true) :=
  ⟨by decide +kernel⟩
private lemma r31 (n : ℕ) (h0 : 2251798 < n) (h1 : n ≤ 2814748) : IsRepresentable n := by
  have hlt : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases hm : n % 4
  · exact sub_sound c31_0.down n h0 h1 hm
  · exact sub_sound c31_1.down n h0 h1 hm
  · exact sub_sound c31_2.down n h0 h1 hm
  · exact sub_sound c31_3.down n h0 h1 hm
private def S32 : List (List (ℕ × ℕ × ℕ × ℕ) × Bool) :=
  [([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([(10, 0, 1024, 2097152)], true),
   ([(9, 1, 1536, 6286848), (10, 1, 3072, 25156608), (8, 1, 768, 1570560)], true),
   ([(7, 2, 1152, 3820032), (8, 2, 2304, 15307776), (9, 2, 4608, 61286400), (10, 2, 9216, 245256192), (6, 2, 576, 951552)], false),
   ([(11, 0, 2048, 8388608), (11, 1, 6144, 100644864), (11, 2, 18432, 981245952)], true),
   ([(6, 3, 1728, 8779968), (5, 3, 864, 2178144), (7, 3, 3456, 35254656), (8, 3, 6912, 141288192), (9, 3, 13824, 565691904), (10, 3, 27648, 2263845888), (11, 3, 55296, 9057540096)], true),
   ([(4, 4, 1296, 4862592), (5, 4, 2592, 19761408), (6, 4, 5184, 79667712), (3, 4, 648, 1176768), (7, 4, 10368, 319915008), (8, 4, 20736, 1282148352), (9, 4, 41472, 5133570048)], true),
   ([(3, 5, 1944, 10616184), (2, 5, 972, 2477628), (4, 5, 3888, 43876080), (5, 5, 7776, 178327008), (6, 5, 15552, 718953408), (7, 5, 31104, 2887104384), (8, 5, 62208, 11570999040)], false),
   ([(12, 0, 4096, 33554432), (12, 1, 12288, 402616320), (12, 2, 36864, 3925426176)], true),
   ([(1, 6, 1458, 4782240), (2, 6, 2916, 22313232), (3, 6, 5832, 95621472), (4, 6, 11664, 395222976), (5, 6, 23328, 1606366080), (6, 6, 46656, 6476412672)], true)]
private def c32_0 : PLift (checkSub 2814748 3518435 1370 S32 4 0 0 1
    [(2898888, 1356, [2, 3, 3, 29, 271])] = true) :=
  ⟨by decide +kernel⟩
private def c32_1 : PLift (checkSub 2814748 3518435 1370 S32 4 1 1 0
    [] = true) :=
  ⟨by decide +kernel⟩
private def c32_2 : PLift (checkSub 2814748 3518435 1370 S32 4 2 2 3
    [(3436458, 1428, [2, 2, 3, 3, 23, 457]), (3270682, 1463, [2, 2, 5, 17, 179]), (2832474, 1348, [2, 2, 7, 11, 349])] = true) :=
  ⟨by decide +kernel⟩
private def c32_3 : PLift (checkSub 2814748 3518435 1370 S32 4 3 3 2
    [] = true) :=
  ⟨by decide +kernel⟩
private lemma r32 (n : ℕ) (h0 : 2814748 < n) (h1 : n ≤ 3518435) : IsRepresentable n := by
  have hlt : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases hm : n % 4
  · exact sub_sound c32_0.down n h0 h1 hm
  · exact sub_sound c32_1.down n h0 h1 hm
  · exact sub_sound c32_2.down n h0 h1 hm
  · exact sub_sound c32_3.down n h0 h1 hm
private def S33 : List (List (ℕ × ℕ × ℕ × ℕ) × Bool) :=
  [([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([(10, 0, 1024, 2097152)], true),
   ([(9, 1, 1536, 6286848), (10, 1, 3072, 25156608), (8, 1, 768, 1570560)], true),
   ([(7, 2, 1152, 3820032), (8, 2, 2304, 15307776), (9, 2, 4608, 61286400), (10, 2, 9216, 245256192), (6, 2, 576, 951552)], false),
   ([(11, 0, 2048, 8388608), (11, 1, 6144, 100644864), (11, 2, 18432, 981245952)], true),
   ([(6, 3, 1728, 8779968), (7, 3, 3456, 35254656), (5, 3, 864, 2178144), (8, 3, 6912, 141288192), (9, 3, 13824, 565691904), (10, 3, 27648, 2263845888), (11, 3, 55296, 9057540096)], true),
   ([(4, 4, 1296, 4862592), (5, 4, 2592, 19761408), (6, 4, 5184, 79667712), (7, 4, 10368, 319915008), (3, 4, 648, 1176768), (8, 4, 20736, 1282148352), (9, 4, 41472, 5133570048)], true),
   ([(3, 5, 1944, 10616184), (2, 5, 972, 2477628), (4, 5, 3888, 43876080), (5, 5, 7776, 178327008), (6, 5, 15552, 718953408), (7, 5, 31104, 2887104384), (8, 5, 62208, 11570999040)], false),
   ([(12, 0, 4096, 33554432), (12, 1, 12288, 402616320), (12, 2, 36864, 3925426176)], true),
   ([(1, 6, 1458, 4782240), (2, 6, 2916, 22313232), (3, 6, 5832, 95621472), (4, 6, 11664, 395222976), (5, 6, 23328, 1606366080), (6, 6, 46656, 6476412672)], true)]
private def c33_0 : PLift (checkSub 3518435 4398044 1531 S33 8 0 0 5
    [(4045384, 1636, [2, 3, 7, 7, 107]), (4020264, 1632, [2, 2, 2, 3, 23, 47]), (3647016, 1552, [2, 2, 2, 2, 13, 167])] = true) :=
  ⟨by decide +kernel⟩
private def c33_1 : PLift (checkSub 3518435 4398044 1531 S33 8 1 5 0
    [(4391065, 1706, [2, 2, 2, 7, 7, 67])] = true) :=
  ⟨by decide +kernel⟩
private def c33_2 : PLift (checkSub 3518435 4398044 1531 S33 8 2 6 7
    [(4319234, 1667, [2, 3, 11, 11, 11, 19]), (3945986, 1616, [2, 3, 3, 5, 7, 47]), (4152466, 1639, [2, 2, 3, 3, 19, 181]), (3562642, 1535, [2, 2, 2, 2, 23, 79]), (3869586, 1584, [2, 3, 3, 17, 349]), (4274866, 1671, [2, 2, 5, 11, 397]), (3753514, 1516, [2, 2, 2, 3, 19, 673]), (4172394, 1660, [2, 2, 2, 2, 19, 131]), (4079082, 1636, [2, 2, 7, 13, 179]), (4232154, 1644, [2, 2, 2, 3, 29, 257])] = true) :=
  ⟨by decide +kernel⟩
private def c33_3 : PLift (checkSub 3518435 4398044 1531 S33 8 3 3 2
    [] = true) :=
  ⟨by decide +kernel⟩
private def c33_4 : PLift (checkSub 3518435 4398044 1531 S33 8 4 4 1
    [(3973708, 1627, [2, 2, 3, 11, 29]), (4323628, 1688, [2, 2, 2, 7, 17, 53])] = true) :=
  ⟨by decide +kernel⟩
private def c33_5 : PLift (checkSub 3518435 4398044 1531 S33 8 5 1 4
    [(3663045, 1562, [2, 2, 5, 7, 29]), (4326597, 1686, [2, 3, 7, 17, 89])] = true) :=
  ⟨by decide +kernel⟩
private def c33_6 : PLift (checkSub 3518435 4398044 1531 S33 8 6 2 3
    [] = true) :=
  ⟨by decide +kernel⟩
private def c33_7 : PLift (checkSub 3518435 4398044 1531 S33 8 7 7 6
    [(4121863, 1546, [2, 3, 3, 3, 37, 269]), (3587335, 1542, [2, 2, 5, 29, 37]), (4233367, 1678, [2, 2, 2, 3, 5, 89]), (3625111, 1546, [2, 3, 5, 23, 59]), (4068343, 1646, [2, 2, 2, 11, 59]), (4365855, 1702, [2, 2, 5, 5, 5, 43]), (3591711, 1534, [2, 2, 2, 11, 23, 31])] = true) :=
  ⟨by decide +kernel⟩
private lemma r33 (n : ℕ) (h0 : 3518435 < n) (h1 : n ≤ 4398044) : IsRepresentable n := by
  have hlt : n % 8 < 8 := Nat.mod_lt _ (by norm_num)
  interval_cases hm : n % 8
  · exact sub_sound c33_0.down n h0 h1 hm
  · exact sub_sound c33_1.down n h0 h1 hm
  · exact sub_sound c33_2.down n h0 h1 hm
  · exact sub_sound c33_3.down n h0 h1 hm
  · exact sub_sound c33_4.down n h0 h1 hm
  · exact sub_sound c33_5.down n h0 h1 hm
  · exact sub_sound c33_6.down n h0 h1 hm
  · exact sub_sound c33_7.down n h0 h1 hm
private def S34 : List (List (ℕ × ℕ × ℕ × ℕ) × Bool) :=
  [([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([(10, 0, 1024, 2097152)], true),
   ([(9, 1, 1536, 6286848), (10, 1, 3072, 25156608), (8, 1, 768, 1570560)], true),
   ([(8, 2, 2304, 15307776), (7, 2, 1152, 3820032), (9, 2, 4608, 61286400), (10, 2, 9216, 245256192)], false),
   ([(11, 0, 2048, 8388608), (11, 1, 6144, 100644864), (11, 2, 18432, 981245952)], true),
   ([(6, 3, 1728, 8779968), (7, 3, 3456, 35254656), (5, 3, 864, 2178144), (8, 3, 6912, 141288192), (9, 3, 13824, 565691904), (10, 3, 27648, 2263845888), (11, 3, 55296, 9057540096)], true),
   ([(4, 4, 1296, 4862592), (5, 4, 2592, 19761408), (6, 4, 5184, 79667712), (7, 4, 10368, 319915008), (8, 4, 20736, 1282148352), (9, 4, 41472, 5133570048), (3, 4, 648, 1176768), (10, 4, 82944, 20544233472)], true),
   ([(3, 5, 1944, 10616184), (4, 5, 3888, 43876080), (2, 5, 972, 2477628), (5, 5, 7776, 178327008), (6, 5, 15552, 718953408), (7, 5, 31104, 2887104384), (8, 5, 62208, 11570999040)], false),
   ([(12, 0, 4096, 33554432), (12, 1, 12288, 402616320), (12, 2, 36864, 3925426176)], true),
   ([(1, 6, 1458, 4782240), (2, 6, 2916, 22313232), (3, 6, 5832, 95621472), (4, 6, 11664, 395222976), (5, 6, 23328, 1606366080), (6, 6, 46656, 6476412672)], true)]
private def c34_0 : PLift (checkSub 4398044 5497556 1712 S34 8 0 0 5
    [] = true) :=
  ⟨by decide +kernel⟩
private def c34_1 : PLift (checkSub 4398044 5497556 1712 S34 8 1 5 0
    [(5483953, 1909, [2, 3, 3, 13, 79]), (5110705, 1846, [2, 3, 3, 3]), (5142873, 1845, [2, 3, 7, 29, 31]), (4405593, 1605, [2, 3, 3, 29, 1039]), (4769625, 1725, [2, 3, 5, 5, 23, 89]), (4489689, 1730, [2, 2, 7, 43]), (5245401, 1854, [2, 3, 11, 37, 37])] = true) :=
  ⟨by decide +kernel⟩
private def c34_2 : PLift (checkSub 4398044 5497556 1712 S34 8 2 6 7
    [(5257602, 1828, [2, 2, 5, 31, 397]), (5304258, 1852, [2, 2, 2, 7, 7, 409]), (4745378, 1763, [2, 3, 3, 13, 359]), (4911266, 1808, [2, 3, 3, 17, 29]), (5118626, 1847, [2, 2, 3, 7, 29]), (5284514, 1856, [2, 3, 11, 11, 163]), (4543138, 1732, [2, 2, 3, 7, 17, 31]), (4666122, 1708, [2, 2, 2, 5, 19, 383]), (5377226, 1868, [2, 2, 2, 3, 17, 353]), (5003978, 1804, [2, 2, 2, 7, 31, 71]), (5169866, 1856, [2, 3, 3, 5, 41]), (5409482, 1895, [2, 2, 3, 11, 181]), (5205034, 1847, [2, 2, 7, 19, 167]), (4873258, 1795, [2, 3, 7, 11, 89]), (4891690, 1792, [2, 3, 3, 5, 29, 29]), (4693034, 1676, [2, 2, 2, 3, 37, 541]), (5245994, 1868, [2, 2, 2, 3, 13, 41]), (5066282, 1835, [2, 3, 3, 3, 3, 101]), (5264938, 1867, [2, 3, 7, 7, 127]), (5246506, 1840, [2, 3, 11, 13, 197]), (4405674, 1704, [2, 3, 3, 17, 167]), (4452330, 1719, [2, 2, 3, 7, 13, 19]), (4589594, 1695, [2, 2, 2, 13, 37, 73]), (4423706, 1715, [2, 3, 3, 7, 101])] = true) :=
  ⟨by decide +kernel⟩
private def c34_3 : PLift (checkSub 4398044 5497556 1712 S34 8 3 3 2
    [(4983939, 1742, [2, 2, 7, 7, 47, 47]), (4610691, 1749, [2, 2, 2, 3, 31, 31]), (5376979, 1750, [2, 2, 2, 3, 37, 883]), (5457587, 1889, [2, 3, 5, 5, 7, 101]), (5486747, 1902, [2, 2, 7, 11, 199]), (4815227, 1789, [2, 2, 5, 13, 59]), (5359483, 1882, [2, 3, 3, 19, 139]), (4441979, 1709, [2, 2, 3, 3, 17, 101])] = true) :=
  ⟨by decide +kernel⟩
private def c34_4 : PLift (checkSub 4398044 5497556 1712 S34 8 4 4 1
    [] = true) :=
  ⟨by decide +kernel⟩
private def c34_5 : PLift (checkSub 4398044 5497556 1712 S34 8 5 1 4
    [(5411973, 1893, [2, 3, 3, 3, 3, 233]), (5038725, 1825, [2, 2, 5, 5, 19, 23]), (5030181, 1785, [2, 2, 2, 3, 17, 617]), (5403429, 1874, [2, 2, 2, 13, 13, 101]), (4992485, 1814, [2, 3, 7, 37, 37]), (4619237, 1754, [2, 2, 3, 5, 89]), (5180509, 1858, [2, 2, 2, 3, 7, 19]), (4580957, 1733, [2, 3, 5, 11, 233]), (4757949, 1778, [2, 2, 2, 2, 7, 151]), (5131197, 1821, [2, 3, 7, 53, 71]), (4402301, 1709, [2, 3, 7, 17, 31]), (4775549, 1757, [2, 3, 3, 3, 37, 73]), (4991229, 1809, [2, 2, 3, 3, 7, 331]), (4617981, 1710, [2, 3, 3, 3, 31, 139])] = true) :=
  ⟨by decide +kernel⟩
private def c34_6 : PLift (checkSub 4398044 5497556 1712 S34 8 6 2 3
    [(4781062, 1768, [2, 3, 5, 13, 239]), (4734470, 1763, [2, 3, 3, 31, 131]), (5154310, 1843, [2, 3, 11, 11, 83]), (5120454, 1847, [2, 2, 2, 13, 41]), (4456902, 1719, [2, 2, 2, 3, 5, 211]), (5493702, 1895, [2, 2, 2, 2, 29, 233]), (4830150, 1780, [2, 2, 2, 5, 37, 53]), (4588326, 1728, [2, 3, 3, 3, 13, 157]), (4727974, 1767, [2, 2, 2, 2, 17, 167]), (4566182, 1727, [2, 2, 3, 19, 409]), (4732070, 1743, [2, 2, 7, 11, 571]), (5101222, 1844, [2, 2, 2, 5, 41]), (5105318, 1772, [2, 2, 3, 7, 53, 89]), (4939430, 1807, [2, 2, 5, 11, 193]), (5288166, 1872, [2, 3, 3, 13, 139]), (4914918, 1803, [2, 3, 7, 23, 41]), (5049630, 1827, [2, 3, 3, 5, 5, 97]), (4676382, 1759, [2, 2, 5, 13, 139]), (5471582, 1904, [2, 3, 5, 13, 89]), (4712670, 1748, [2, 2, 2, 2, 17, 479]), (5376222, 1848, [2, 3, 5, 17, 499]), (5085918, 1732, [2, 2, 2, 7, 11, 953]), (4647934, 1751, [2, 2, 2, 2, 11, 283])] = true) :=
  ⟨by decide +kernel⟩
private def c34_7 : PLift (checkSub 4398044 5497556 1712 S34 8 7 7 6
    [(4665351, 1761, [2, 3, 5, 5, 97]), (5131911, 1845, [2, 2, 3, 7, 11, 29]), (4646215, 1758, [2, 2, 2, 2, 19, 37]), (5452615, 1902, [2, 2, 2, 5, 7, 97]), (4399655, 1702, [2, 2, 5, 5, 7, 79]), (4424103, 1694, [2, 2, 2, 2, 17, 443]), (4797351, 1781, [2, 2, 5, 5, 13, 31]), (5403879, 1885, [2, 2, 2, 7, 13, 103]), (4843631, 1766, [2, 2, 3, 5, 47, 59]), (5216879, 1822, [2, 2, 2, 13, 29, 79])] = true) :=
  ⟨by decide +kernel⟩
private lemma r34 (n : ℕ) (h0 : 4398044 < n) (h1 : n ≤ 5497556) : IsRepresentable n := by
  have hlt : n % 8 < 8 := Nat.mod_lt _ (by norm_num)
  interval_cases hm : n % 8
  · exact sub_sound c34_0.down n h0 h1 hm
  · exact sub_sound c34_1.down n h0 h1 hm
  · exact sub_sound c34_2.down n h0 h1 hm
  · exact sub_sound c34_3.down n h0 h1 hm
  · exact sub_sound c34_4.down n h0 h1 hm
  · exact sub_sound c34_5.down n h0 h1 hm
  · exact sub_sound c34_6.down n h0 h1 hm
  · exact sub_sound c34_7.down n h0 h1 hm
private def S35 : List (List (ℕ × ℕ × ℕ × ℕ) × Bool) :=
  [([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([(10, 0, 1024, 2097152)], true),
   ([(9, 1, 1536, 6286848), (10, 1, 3072, 25156608), (8, 1, 768, 1570560)], true),
   ([(8, 2, 2304, 15307776), (7, 2, 1152, 3820032), (9, 2, 4608, 61286400), (10, 2, 9216, 245256192)], false),
   ([(11, 0, 2048, 8388608), (11, 1, 6144, 100644864), (11, 2, 18432, 981245952)], true),
   ([(6, 3, 1728, 8779968), (7, 3, 3456, 35254656), (8, 3, 6912, 141288192), (5, 3, 864, 2178144), (9, 3, 13824, 565691904), (10, 3, 27648, 2263845888), (11, 3, 55296, 9057540096)], true),
   ([(5, 4, 2592, 19761408), (4, 4, 1296, 4862592), (6, 4, 5184, 79667712), (7, 4, 10368, 319915008), (8, 4, 20736, 1282148352), (9, 4, 41472, 5133570048), (10, 4, 82944, 20544233472)], true),
   ([(3, 5, 1944, 10616184), (4, 5, 3888, 43876080), (5, 5, 7776, 178327008), (2, 5, 972, 2477628), (6, 5, 15552, 718953408), (7, 5, 31104, 2887104384), (8, 5, 62208, 11570999040)], false),
   ([(12, 0, 4096, 33554432), (12, 1, 12288, 402616320), (12, 2, 36864, 3925426176)], true),
   ([(2, 6, 2916, 22313232), (1, 6, 1458, 4782240), (3, 6, 5832, 95621472), (4, 6, 11664, 395222976), (5, 6, 23328, 1606366080), (6, 6, 46656, 6476412672), (7, 6, 93312, 26007547392)], true)]
private def c35_0 : PLift (checkSub 5497556 6871946 1914 S35 8 0 0 5
    [(6717504, 2088, [2, 2, 3, 13, 31, 37]), (6064320, 2007, [2, 3, 5, 5, 5, 31]), (6152048, 1988, [2, 3, 7, 53, 101]), (5654384, 1940, [2, 3, 3, 7, 79]), (6653352, 2100, [2, 3, 3, 11, 199]), (5591928, 1884, [2, 3, 3, 11, 23, 59]), (6431736, 2055, [2, 3, 3, 3, 17, 107])] = true) :=
  ⟨by decide +kernel⟩
private def c35_1 : PLift (checkSub 5497556 6871946 1914 S35 8 1 5 0
    [(5929857, 1954, [2, 2, 5, 17, 599]), (6128225, 2021, [2, 3, 3, 11, 13]), (6625889, 2066, [2, 2, 3, 3, 23, 271]), (6345953, 2057, [2, 2, 3, 3, 3]), (5848289, 1970, [2, 2, 3, 13, 179]), (5768417, 1961, [2, 2, 3, 3, 31]), (5972705, 1905, [2, 2, 2, 5, 29, 457]), (5607121, 1885, [2, 3, 3, 13, 29, 41]), (6139313, 2021, [2, 3, 3, 3, 11, 23]), (5766065, 1949, [2, 3, 3, 23, 167]), (6364425, 2058, [2, 2, 2, 3, 11, 47]), (5991177, 1994, [2, 2, 2, 5, 19, 37]), (6271113, 2033, [2, 2, 2, 2, 23, 197]), (6644361, 2073, [2, 2, 3, 3, 29, 191]), (6610329, 2094, [2, 3, 11, 11, 47]), (5795033, 1913, [2, 2, 3, 11, 23, 101]), (6168281, 2021, [2, 3, 5, 7, 7, 29]), (6147257, 2001, [2, 2, 2, 2, 17, 523]), (5870777, 1958, [2, 3, 5, 11, 367]), (6103289, 2010, [2, 2, 2, 2, 31, 89]), (5936121, 1965, [2, 3, 11, 31, 71])] = true) :=
  ⟨by decide +kernel⟩
private def c35_2 : PLift (checkSub 5497556 6871946 1914 S35 8 2 6 7
    [(6334466, 2004, [2, 2, 7, 7, 7, 227]), (5961218, 1991, [2, 2, 3, 3, 3, 149]), (5977858, 1996, [2, 2, 2, 2, 3, 59]), (6189698, 2024, [2, 3, 3, 3, 3, 283]), (5692034, 1948, [2, 2, 2, 7, 17]), (5837890, 1972, [2, 2, 3, 5, 5, 19]), (6194498, 2012, [2, 2, 2, 3, 11, 467]), (6236354, 2039, [2, 2, 3, 7, 13]), (5738690, 1955, [2, 3, 5, 13, 17]), (6126690, 2020, [2, 2, 5, 5, 71]), (5753442, 1943, [2, 2, 5, 23, 199]), (6220002, 2007, [2, 2, 3, 13, 31, 37]), (5846754, 1948, [2, 2, 2, 11, 29, 61]), (6294674, 2047, [2, 2, 2, 2, 11, 59]), (5797010, 1952, [2, 3, 3, 5, 7, 131]), (6299474, 2047, [2, 2, 2, 2, 13, 73]), (6159114, 2015, [2, 2, 2, 11, 13, 61]), (6269706, 2043, [2, 3, 3, 7, 79]), (6515466, 2071, [2, 2, 5, 11, 13, 29]), (5685962, 1931, [2, 3, 7, 7, 11, 29]), (6808522, 2059, [2, 3, 5, 17, 883]), (6458314, 2059, [2, 3, 11, 37, 41]), (6020138, 1991, [2, 2, 3, 7, 19, 47]), (6186026, 2028, [2, 2, 2, 7, 11, 29]), (6738986, 2099, [2, 3, 7, 53, 59]), (5823530, 1927, [2, 2, 5, 5, 5, 509]), (6247466, 2039, [2, 2, 3, 3, 3, 113]), (6196778, 2028, [2, 2, 2, 7, 7, 73]), (6620714, 2084, [2, 2, 3, 3, 13, 229]), (6559274, 2087, [2, 2, 3, 3, 7, 107]), (6393386, 2051, [2, 3, 3, 3, 5, 313]), (5619242, 1924, [2, 2, 5, 11, 307]), (5916842, 1983, [2, 2, 2, 5, 5, 97]), (6340778, 2044, [2, 2, 2, 2, 31, 151])] = true) :=
  ⟨by decide +kernel⟩
private def c35_3 : PLift (checkSub 5497556 6871946 1914 S35 8 3 3 2
    [(5979267, 1990, [2, 2, 2, 2, 23, 109]), (6476931, 2034, [2, 3, 3, 3, 71, 71]), (6103683, 2005, [2, 2, 2, 7, 31, 43]), (5606019, 1917, [2, 2, 3, 3, 11, 239]), (6768467, 2114, [2, 3, 5, 31, 71]), (5742035, 1950, [2, 2, 5, 13, 151]), (6861779, 2126, [2, 2, 3, 11, 17, 37]), (6375947, 2053, [2, 2, 2, 5, 37, 37]), (6120283, 2013, [2, 2, 7, 29, 53]), (5595195, 1925, [2, 2, 2, 5, 23, 41]), (5968443, 1989, [2, 2, 2, 3, 13, 113]), (6435003, 2010, [2, 3, 3, 7, 19, 157]), (6061755, 2010, [2, 3, 3, 5, 29]), (5817851, 1946, [2, 3, 5, 5, 13, 71])] = true) :=
  ⟨by decide +kernel⟩
private def c35_4 : PLift (checkSub 5497556 6871946 1914 S35 8 4 4 1
    [(6733716, 2104, [2, 2, 2, 2, 19, 311]), (5738388, 1956, [2, 3, 7, 11]), (5924380, 1984, [2, 2, 3, 3, 11, 53]), (6406492, 2064, [2, 2, 5, 11, 79])] = true) :=
  ⟨by decide +kernel⟩
private def c35_5 : PLift (checkSub 5497556 6871946 1914 S35 8 5 1 4
    [(5634629, 1937, [2, 2, 3, 7, 7, 13]), (6040773, 1998, [2, 3, 3, 29, 103]), (6419653, 1994, [2, 2, 7, 23, 709]), (6000581, 1977, [2, 2, 2, 11, 19, 83]), (5547557, 1910, [2, 3, 11, 13, 89]), (6510885, 2073, [2, 2, 2, 3, 41, 67]), (6523173, 1953, [2, 2, 3, 3, 29, 769]), (5967461, 1993, [2, 2, 2, 2, 11, 59]), (6342429, 2041, [2, 2, 2, 2, 17, 349]), (6062493, 2010, [2, 2, 3, 3, 3, 31]), (6073949, 1985, [2, 2, 3, 11, 29, 43]), (6153821, 2006, [2, 3, 5, 37, 107]), (5500637, 1914, [2, 2, 5, 5, 5, 13]), (5962045, 1990, [2, 3, 5, 7, 109]), (5895293, 1962, [2, 2, 7, 7, 7, 89]), (6268541, 2042, [2, 2, 3, 11, 113]), (6381949, 2062, [2, 3, 11, 79])] = true) :=
  ⟨by decide +kernel⟩
private def c35_6 : PLift (checkSub 5497556 6871946 1914 S35 8 6 2 3
    [(6141446, 2003, [2, 3, 3, 31, 223]), (6307334, 1871, [2, 2, 3, 7, 41, 307]), (6522118, 2080, [2, 3, 7, 17, 47]), (6027398, 1911, [2, 2, 2, 13, 67, 79]), (5861510, 1975, [2, 2, 2, 5, 17, 17]), (6043206, 2004, [2, 2, 2, 3, 29, 29]), (5949894, 1988, [2, 2, 2, 2, 13, 109]), (6059174, 1980, [2, 2, 7, 11, 11, 53]), (6432422, 2027, [2, 3, 3, 23, 653]), (6739366, 2044, [2, 2, 3, 11, 17, 211]), (6132838, 2012, [2, 2, 7, 31, 71]), (6041182, 2007, [2, 2, 2, 2, 7]), (6798686, 2111, [2, 2, 3, 5, 17, 113]), (5678942, 1928, [2, 3, 3, 5, 13, 89]), (5984126, 1996, [2, 2, 5, 5, 7, 13]), (5624318, 1883, [2, 3, 7, 67, 109]), (5704190, 1931, [2, 3, 3, 7, 7, 127]), (6077438, 2004, [2, 2, 2, 2, 19, 179]), (5997566, 1996, [2, 2, 5, 7, 7, 23])] = true) :=
  ⟨by decide +kernel⟩
private def c35_7 : PLift (checkSub 5497556 6871946 1914 S35 8 7 7 6
    [(6029319, 2001, [2, 3, 3, 7, 193]), (6402567, 2053, [2, 2, 5, 13, 313]), (6869127, 2134, [2, 2, 5, 13, 151]), (5585735, 1926, [2, 2, 7, 11, 73]), (6788807, 2125, [2, 2, 2, 2, 13, 79]), (5821735, 1945, [2, 3, 5, 11, 449]), (6171943, 2017, [2, 3, 7, 23, 73]), (5868391, 1926, [2, 2, 5, 11, 19, 73]), (6218599, 2022, [2, 2, 7, 29, 107]), (5515151, 1913, [2, 3, 7, 7, 7, 13]), (6589647, 2093, [2, 2, 2, 5, 17, 29]), (6111423, 1962, [2, 3, 3, 19, 23, 43]), (5738175, 1938, [2, 3, 7, 13, 193])] = true) :=
  ⟨by decide +kernel⟩
private lemma r35 (n : ℕ) (h0 : 5497556 < n) (h1 : n ≤ 6871946) : IsRepresentable n := by
  have hlt : n % 8 < 8 := Nat.mod_lt _ (by norm_num)
  interval_cases hm : n % 8
  · exact sub_sound c35_0.down n h0 h1 hm
  · exact sub_sound c35_1.down n h0 h1 hm
  · exact sub_sound c35_2.down n h0 h1 hm
  · exact sub_sound c35_3.down n h0 h1 hm
  · exact sub_sound c35_4.down n h0 h1 hm
  · exact sub_sound c35_5.down n h0 h1 hm
  · exact sub_sound c35_6.down n h0 h1 hm
  · exact sub_sound c35_7.down n h0 h1 hm
private def S36 : List (List (ℕ × ℕ × ℕ × ℕ) × Bool) :=
  [([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([(10, 0, 1024, 2097152)], true),
   ([(10, 1, 3072, 25156608), (9, 1, 1536, 6286848)], true),
   ([(8, 2, 2304, 15307776), (9, 2, 4608, 61286400), (7, 2, 1152, 3820032), (10, 2, 9216, 245256192)], false),
   ([(11, 0, 2048, 8388608), (11, 1, 6144, 100644864), (11, 2, 18432, 981245952)], true),
   ([(6, 3, 1728, 8779968), (7, 3, 3456, 35254656), (8, 3, 6912, 141288192), (9, 3, 13824, 565691904), (5, 3, 864, 2178144), (10, 3, 27648, 2263845888), (11, 3, 55296, 9057540096)], true),
   ([(5, 4, 2592, 19761408), (4, 4, 1296, 4862592), (6, 4, 5184, 79667712), (7, 4, 10368, 319915008), (8, 4, 20736, 1282148352), (9, 4, 41472, 5133570048), (10, 4, 82944, 20544233472)], true),
   ([(3, 5, 1944, 10616184), (4, 5, 3888, 43876080), (5, 5, 7776, 178327008), (6, 5, 15552, 718953408), (2, 5, 972, 2477628), (7, 5, 31104, 2887104384), (8, 5, 62208, 11570999040)], false),
   ([(12, 0, 4096, 33554432), (12, 1, 12288, 402616320), (12, 2, 36864, 3925426176)], true),
   ([(2, 6, 2916, 22313232), (1, 6, 1458, 4782240), (3, 6, 5832, 95621472), (4, 6, 11664, 395222976), (5, 6, 23328, 1606366080), (6, 6, 46656, 6476412672), (7, 6, 93312, 26007547392)], true)]
private def c36_0 : PLift (checkSub 6871946 8589933 2140 S36 8 0 0 5
    [(8306320, 2339, [2, 2, 7, 23, 157])] = true) :=
  ⟨by decide +kernel⟩
private def c36_1 : PLift (checkSub 6871946 8589933 2140 S36 8 1 5 0
    [(8191489, 2337, [2, 2, 2, 2, 19]), (7261409, 2178, [2, 2, 7, 29, 181]), (8381153, 2354, [2, 2, 3, 11, 13, 41]), (6888161, 2141, [2, 3, 3, 5, 149]), (8237833, 2281, [2, 2, 3, 7, 7, 739]), (7398025, 2217, [2, 2, 5, 5, 5, 53]), (7071433, 2145, [2, 2, 2, 7, 43, 71]), (8564425, 2377, [2, 2, 3, 5, 11, 137]), (8388121, 2361, [2, 2, 5, 13, 107]), (6895129, 2122, [2, 2, 2, 3, 23, 257]), (7334681, 2210, [2, 2, 3, 11, 73]), (7288025, 2150, [2, 3, 5, 5, 23, 103]), (7661273, 2257, [2, 2, 2, 2, 31, 43]), (7862745, 2282, [2, 2, 2, 5, 5, 263]), (8235993, 2334, [2, 3, 3, 3, 23, 53]), (7505337, 2233, [2, 2, 5, 7, 193]), (7878585, 2290, [2, 2, 5, 7, 97]), (7736185, 2250, [2, 2, 2, 5, 37, 97]), (7144441, 2173, [2, 3, 11, 13, 73]), (7642105, 2245, [2, 3, 5, 47, 59])] = true) :=
  ⟨by decide +kernel⟩
private def c36_2 : PLift (checkSub 6871946 8589933 2140 S36 8 2 6 7
    [(7185026, 2188, [2, 2, 2, 2, 11, 29]), (7231682, 2195, [2, 3, 3, 11, 29]), (7238050, 2172, [2, 2, 2, 5, 13, 313]), (7403938, 2215, [2, 2, 3, 13, 293]), (7543906, 2231, [2, 2, 5, 11, 359]), (7378018, 2215, [2, 2, 3, 17, 97]), (7098082, 2172, [2, 2, 2, 7, 11, 37]), (7263970, 2200, [2, 3, 5, 13, 13]), (7290002, 2199, [2, 2, 5, 5, 13, 29]), (7508914, 2236, [2, 2, 2, 3, 19, 23]), (7343026, 2180, [2, 2, 7, 43, 179]), (7694858, 2168, [2, 3, 3, 13, 31, 89]), (8358410, 2335, [2, 2, 2, 5, 23, 197]), (7556746, 2239, [2, 2, 2, 3, 37, 43]), (7390858, 2156, [2, 2, 2, 13, 37, 109]), (8441482, 2359, [2, 2, 3, 5, 7, 227]), (6948490, 2143, [2, 2, 2, 3, 43, 59]), (7741514, 2079, [2, 2, 2, 11, 41, 349]), (8405066, 2364, [2, 2, 2, 2, 13, 113]), (6912074, 2143, [2, 2, 2, 7, 19, 23]), (7673130, 2247, [2, 2, 3, 5, 23, 73]), (7341354, 2160, [2, 3, 3, 3, 23, 277]), (6968106, 2136, [2, 3, 5, 37, 113]), (7299882, 2199, [2, 2, 3, 5, 13, 61])] = true) :=
  ⟨by decide +kernel⟩
private def c36_3 : PLift (checkSub 6871946 8589933 2140 S36 8 3 3 2
    [(7556611, 2221, [2, 2, 3, 5, 19, 139]), (8049211, 2309, [2, 2, 2, 7, 13, 73]), (8142523, 2329, [2, 3, 3, 11, 37]), (7349371, 2213, [2, 2, 2, 7, 79])] = true) :=
  ⟨by decide +kernel⟩
private def c36_4 : PLift (checkSub 6871946 8589933 2140 S36 8 4 4 1
    [] = true) :=
  ⟨by decide +kernel⟩
private def c36_5 : PLift (checkSub 6871946 8589933 2140 S36 8 5 1 4
    [(7533765, 2241, [2, 2, 3, 3, 7, 7]), (8410309, 2362, [2, 2, 3, 7, 7, 73]), (6917317, 2138, [2, 2, 5, 11, 281]), (7912645, 2293, [2, 3, 3, 19, 79]), (7040549, 2162, [2, 2, 2, 3, 13, 97]), (7538213, 2234, [2, 2, 3, 11, 13, 31]), (8533541, 2361, [2, 2, 2, 5, 61, 71]), (7899301, 2221, [2, 3, 5, 5, 13, 257]), (8059045, 2317, [2, 3, 3, 5, 83]), (7616677, 2234, [2, 2, 5, 29, 227]), (7185317, 2174, [2, 3, 5, 53, 61]), (7978469, 2282, [2, 2, 3, 13, 13, 83]), (7605221, 2226, [2, 2, 2, 5, 43, 101]), (7370005, 2202, [2, 2, 5, 5, 11, 89]), (7867669, 2290, [2, 2, 2, 3, 3, 37]), (7893277, 2293, [2, 3, 3, 5, 5, 17]), (8313181, 2341, [2, 3, 5, 31, 101]), (8242877, 2321, [2, 2, 3, 3, 19, 239]), (8102909, 2313, [2, 2, 2, 11, 29, 31])] = true) :=
  ⟨by decide +kernel⟩
private def c36_6 : PLift (checkSub 6871946 8589933 2140 S36 8 6 2 3
    [(8015110, 2300, [2, 2, 5, 17, 239]), (7408582, 2188, [2, 2, 3, 5, 37, 103]), (7967270, 2252, [2, 2, 3, 5, 13, 463]), (7174118, 2175, [2, 2, 7, 19, 149]), (8140702, 2279, [2, 2, 2, 5, 67, 131])] = true) :=
  ⟨by decide +kernel⟩
private def c36_7 : PLift (checkSub 6871946 8589933 2140 S36 8 7 7 6
    [(7045639, 2149, [2, 2, 3, 3, 31, 107]), (8538631, 2386, [2, 3, 5, 11]), (8059399, 2305, [2, 3, 7, 11, 197]), (7138951, 2181, [2, 2, 5, 5, 7, 7]), (8152711, 2329, [2, 3, 3, 7, 139]), (7487559, 2197, [2, 2, 7, 19, 467]), (7092295, 2173, [2, 2, 2, 3, 19, 23]), (8585287, 2373, [2, 2, 5, 29, 241]), (8106055, 2305, [2, 3, 5, 13, 353]), (8398535, 2365, [2, 2, 2, 5, 13, 19]), (6905543, 2129, [2, 3, 7, 11, 233]), (7540391, 2237, [2, 2, 2, 3, 13, 113]), (7027175, 2129, [2, 3, 7, 53, 103]), (8520167, 2382, [2, 2, 2, 7, 11, 17]), (8045327, 2273, [2, 3, 5, 11, 29, 31]), (8222287, 2341, [2, 2, 3, 11, 23]), (7065551, 2165, [2, 2, 3, 19, 157]), (8558543, 2378, [2, 3, 7, 19, 97]), (8036143, 2293, [2, 2, 3, 3, 37, 113]), (8082799, 2257, [2, 3, 3, 3, 59, 139]), (8117791, 2326, [2, 2, 3, 5, 59]), (8303935, 2353, [2, 3, 3, 11]), (8080319, 2321, [2, 3, 3, 3, 17]), (7100543, 2165, [2, 2, 3, 17, 347])] = true) :=
  ⟨by decide +kernel⟩
private lemma r36 (n : ℕ) (h0 : 6871946 < n) (h1 : n ≤ 8589933) : IsRepresentable n := by
  have hlt : n % 8 < 8 := Nat.mod_lt _ (by norm_num)
  interval_cases hm : n % 8
  · exact sub_sound c36_0.down n h0 h1 hm
  · exact sub_sound c36_1.down n h0 h1 hm
  · exact sub_sound c36_2.down n h0 h1 hm
  · exact sub_sound c36_3.down n h0 h1 hm
  · exact sub_sound c36_4.down n h0 h1 hm
  · exact sub_sound c36_5.down n h0 h1 hm
  · exact sub_sound c36_6.down n h0 h1 hm
  · exact sub_sound c36_7.down n h0 h1 hm
private def S37 : List (List (ℕ × ℕ × ℕ × ℕ) × Bool) :=
  [([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], true),
   ([(10, 1, 3072, 25156608), (9, 1, 1536, 6286848)], true),
   ([(8, 2, 2304, 15307776), (9, 2, 4608, 61286400), (10, 2, 9216, 245256192), (7, 2, 1152, 3820032)], false),
   ([(11, 0, 2048, 8388608), (11, 1, 6144, 100644864), (11, 2, 18432, 981245952)], true),
   ([(6, 3, 1728, 8779968), (7, 3, 3456, 35254656), (8, 3, 6912, 141288192), (9, 3, 13824, 565691904), (10, 3, 27648, 2263845888), (11, 3, 55296, 9057540096)], true),
   ([(5, 4, 2592, 19761408), (6, 4, 5184, 79667712), (4, 4, 1296, 4862592), (7, 4, 10368, 319915008), (8, 4, 20736, 1282148352), (9, 4, 41472, 5133570048), (10, 4, 82944, 20544233472)], true),
   ([(3, 5, 1944, 10616184), (4, 5, 3888, 43876080), (5, 5, 7776, 178327008), (6, 5, 15552, 718953408), (7, 5, 31104, 2887104384), (2, 5, 972, 2477628), (8, 5, 62208, 11570999040)], false),
   ([(12, 0, 4096, 33554432), (12, 1, 12288, 402616320), (12, 2, 36864, 3925426176), (12, 3, 110592, 36234473472)], true),
   ([(2, 6, 2916, 22313232), (3, 6, 5832, 95621472), (1, 6, 1458, 4782240), (4, 6, 11664, 395222976), (5, 6, 23328, 1606366080), (6, 6, 46656, 6476412672), (7, 6, 93312, 26007547392)], true),
   ([(1, 7, 4374, 43044534), (2, 7, 8748, 200862828), (3, 7, 17496, 860820696), (4, 7, 34992, 3558021552), (5, 7, 69984, 14461563744)], false)]
private def c37_0 : PLift (checkSub 8589933 10737417 2393 S37 8 0 0 5
    [] = true) :=
  ⟨by decide +kernel⟩
private def c37_1 : PLift (checkSub 8589933 10737417 2393 S37 8 1 5 0
    [(9164641, 2461, [2, 3, 3, 5, 17, 53]), (10657633, 2665, [2, 2, 3, 7, 67]), (9952369, 2561, [2, 2, 2, 2, 31, 233]), (10138993, 2426, [2, 2, 2, 11, 17, 877]), (8732233, 2350, [2, 3, 3, 3, 11, 757]), (8609993, 2393, [2, 2, 3, 11, 163]), (10289609, 2606, [2, 3, 3, 3, 41, 47]), (9169865, 2466, [2, 2, 7, 41, 43]), (10662857, 2666, [2, 2, 2, 3, 7, 17]), (8809513, 2314, [2, 2, 2, 3, 37, 877]), (10489129, 2634, [2, 2, 2, 11, 13, 73]), (8735513, 2402, [2, 2, 3, 19, 19, 19]), (10214809, 2586, [2, 2, 2, 2, 31, 373]), (8721817, 2409, [2, 2, 5, 5, 181]), (9617209, 2450, [2, 2, 7, 29, 757]), (10579577, 2654, [2, 3, 5, 7, 73]), (8637433, 2369, [2, 2, 2, 13, 13, 163])] = true) :=
  ⟨by decide +kernel⟩
private def c37_2 : PLift (checkSub 8589933 10737417 2393 S37 8 2 6 7
    [(9361202, 2483, [2, 3, 5, 11, 347]), (9150730, 2468, [2, 2, 7, 19, 29]), (10643722, 2663, [2, 2, 5, 5, 7, 11]), (10503754, 2644, [2, 2, 3, 3, 17, 31]), (9570634, 2407, [2, 2, 3, 11, 11, 607]), (10282282, 2608, [2, 3, 3, 5, 17, 53]), (8994730, 2443, [2, 3, 3, 3, 3, 269]), (10225306, 2611, [2, 3, 3, 5, 7]), (8732314, 2407, [2, 2, 3, 17, 211]), (9665434, 2491, [2, 3, 7, 83, 103]), (10174586, 2604, [2, 2, 2, 11, 53]), (10361210, 2627, [2, 3, 5, 19, 19]), (9241466, 2456, [2, 3, 5, 43, 151]), (10734458, 2672, [2, 3, 7, 17, 37])] = true) :=
  ⟨by decide +kernel⟩
private def c37_3 : PLift (checkSub 8589933 10737417 2393 S37 8 3 3 2
    [(9320731, 2478, [2, 2, 7, 29, 137])] = true) :=
  ⟨by decide +kernel⟩
private def c37_4 : PLift (checkSub 8589933 10737417 2393 S37 8 4 4 1
    [] = true) :=
  ⟨by decide +kernel⟩
private def c37_5 : PLift (checkSub 8589933 10737417 2393 S37 8 5 1 4
    [(8985733, 2441, [2, 2, 2, 2, 17, 181]), (10478725, 2634, [2, 2, 7, 7, 373]), (10665349, 2650, [2, 2, 3, 11, 19, 53]), (10202437, 2602, [2, 2, 3, 3, 7, 191]), (9405637, 2497, [2, 2, 3, 23, 197]), (10026533, 2585, [2, 2, 2, 3, 11, 17]), (10410917, 2634, [2, 2, 5, 5, 53]), (9099797, 2458, [2, 2, 5, 19, 101]), (10592789, 2657, [2, 2, 3, 3, 3, 43]), (10032917, 2582, [2, 3, 11, 11, 47]), (9073357, 2457, [2, 2, 2, 2, 17, 71])] = true) :=
  ⟨by decide +kernel⟩
private def c37_6 : PLift (checkSub 8589933 10737417 2393 S37 8 6 2 3
    [(10012390, 2560, [2, 3, 5, 41, 149]), (9079270, 2460, [2, 2, 5, 5, 31]), (10126742, 2588, [2, 2, 3, 5, 23, 59]), (9052534, 2455, [2, 2, 2, 3, 19, 29]), (10041550, 2587, [2, 3, 5, 7, 19]), (8991790, 2447, [2, 2, 5, 5, 113]), (9924910, 2572, [2, 2, 3, 3, 5, 19]), (9293950, 2479, [2, 2, 3, 7, 7, 131]), (8734078, 2395, [2, 3, 3, 23, 317]), (9499390, 2516, [2, 2, 2, 2, 7, 47])] = true) :=
  ⟨by decide +kernel⟩
private def c37_7 : PLift (checkSub 8589933 10737417 2393 S37 8 7 7 6
    [(10581847, 2614, [2, 2, 3, 5, 67, 83]), (9252151, 2477, [2, 2, 2, 2, 31, 101]), (9573311, 2486, [2, 2, 3, 5, 11, 461])] = true) :=
  ⟨by decide +kernel⟩
private lemma r37 (n : ℕ) (h0 : 8589933 < n) (h1 : n ≤ 10737417) : IsRepresentable n := by
  have hlt : n % 8 < 8 := Nat.mod_lt _ (by norm_num)
  interval_cases hm : n % 8
  · exact sub_sound c37_0.down n h0 h1 hm
  · exact sub_sound c37_1.down n h0 h1 hm
  · exact sub_sound c37_2.down n h0 h1 hm
  · exact sub_sound c37_3.down n h0 h1 hm
  · exact sub_sound c37_4.down n h0 h1 hm
  · exact sub_sound c37_5.down n h0 h1 hm
  · exact sub_sound c37_6.down n h0 h1 hm
  · exact sub_sound c37_7.down n h0 h1 hm
private def S38 : List (List (ℕ × ℕ × ℕ × ℕ) × Bool) :=
  [([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([(11, 0, 2048, 8388608)], true),
   ([(10, 1, 3072, 25156608), (11, 1, 6144, 100644864), (9, 1, 1536, 6286848)], true),
   ([(8, 2, 2304, 15307776), (9, 2, 4608, 61286400), (10, 2, 9216, 245256192), (11, 2, 18432, 981245952), (7, 2, 1152, 3820032)], false),
   ([(12, 0, 4096, 33554432), (12, 1, 12288, 402616320), (12, 2, 36864, 3925426176)], true),
   ([(7, 3, 3456, 35254656), (6, 3, 1728, 8779968), (8, 3, 6912, 141288192), (9, 3, 13824, 565691904), (10, 3, 27648, 2263845888), (11, 3, 55296, 9057540096), (12, 3, 110592, 36234473472)], true),
   ([(5, 4, 2592, 19761408), (6, 4, 5184, 79667712), (7, 4, 10368, 319915008), (4, 4, 1296, 4862592), (8, 4, 20736, 1282148352), (9, 4, 41472, 5133570048), (10, 4, 82944, 20544233472)], true),
   ([(4, 5, 3888, 43876080), (3, 5, 1944, 10616184), (5, 5, 7776, 178327008), (6, 5, 15552, 718953408), (7, 5, 31104, 2887104384), (8, 5, 62208, 11570999040), (9, 5, 124416, 46329159168)], false),
   ([(13, 0, 8192, 134217728), (13, 1, 24576, 1610539008), (13, 2, 73728, 15702589440)], true),
   ([(2, 6, 2916, 22313232), (3, 6, 5832, 95621472), (4, 6, 11664, 395222976), (1, 6, 1458, 4782240), (5, 6, 23328, 1606366080), (6, 6, 46656, 6476412672), (7, 6, 93312, 26007547392)], true)]
private def c38_0 : PLift (checkSub 10737417 13421772 2675 S38 16 0 0 5
    [(12482560, 2863, [2, 3, 3, 3, 13, 269]), (11876480, 2807, [2, 3, 5, 7, 281]), (13369472, 2968, [2, 2, 5, 17, 463]), (11129984, 2684, [2, 3, 7, 23, 337]), (12249728, 2811, [2, 2, 2, 7, 11, 647]), (10756736, 2663, [2, 3, 11, 31, 59]), (12312608, 2840, [2, 2, 3, 7, 17, 151]), (10819616, 2616, [2, 2, 5, 37, 751]), (12685856, 2907, [2, 2, 2, 13, 109]), (11192864, 2696, [2, 2, 3, 11, 47, 47]), (11939360, 2819, [2, 2, 3, 3, 3, 191]), (12724336, 2911, [2, 3, 5, 7, 71]), (11231344, 2728, [2, 2, 3, 3, 13, 149]), (11824112, 2807, [2, 3, 3, 3, 3, 41]), (11077616, 2708, [2, 3, 3, 23, 191]), (12570608, 2880, [2, 2, 2, 2, 31, 263])] = true) :=
  ⟨by decide +kernel⟩
private def c38_1 : PLift (checkSub 10737417 13421772 2675 S38 16 1 5 0
    [(12494849, 2873, [2, 2, 3, 3, 23, 139]), (11499521, 2765, [2, 3, 3, 11, 167]), (11078017, 2714, [2, 2, 2, 5, 13, 59]), (13317505, 2978, [2, 2, 7, 7, 83]), (11824513, 2801, [2, 2, 2, 7, 13, 79]), (12337729, 2866, [2, 2, 3, 7, 7, 31]), (11515073, 2705, [2, 2, 2, 3, 31, 727]), (12012737, 2826, [2, 2, 2, 2, 13, 167]), (13008065, 2933, [2, 3, 7, 11, 229]), (10892993, 2690, [2, 2, 3, 17, 197]), (11888321, 2786, [2, 2, 3, 5, 23, 179]), (12385985, 2850, [2, 2, 5, 17, 599]), (13381313, 2981, [2, 3, 3, 11, 269]), (11935585, 2818, [2, 2, 3, 3, 19, 37]), (10993889, 2698, [2, 2, 2, 2, 17, 281]), (11740385, 2786, [2, 2, 3, 23, 359]), (13233377, 2933, [2, 3, 3, 5, 13, 283]), (11367137, 2738, [2, 2, 3, 5, 29, 71]), (12860129, 2861, [2, 3, 3, 3, 101, 107]), (11963825, 2822, [2, 3, 3, 3, 5, 73]), (11590577, 2774, [2, 3, 5, 5, 7, 47]), (13083569, 2953, [2, 2, 7, 13, 13]), (10844081, 2678, [2, 3, 3, 19, 257])] = true) :=
  ⟨by decide +kernel⟩
private def c38_2 : PLift (checkSub 10737417 13421772 2675 S38 16 2 6 15
    [] = true) :=
  ⟨by decide +kernel⟩
private def c38_3 : PLift (checkSub 10737417 13421772 2675 S38 16 3 3 2
    [] = true) :=
  ⟨by decide +kernel⟩
private def c38_4 : PLift (checkSub 10737417 13421772 2675 S38 16 4 12 9
    [(12508804, 2863, [2, 3, 3, 3, 7, 569]), (11015812, 2688, [2, 2, 5, 13, 13, 53]), (12292196, 2851, [2, 2, 2, 5, 17, 149]), (10799204, 2639, [2, 3, 3, 13, 17, 89])] = true) :=
  ⟨by decide +kernel⟩
private def c38_5 : PLift (checkSub 10737417 13421772 2675 S38 16 5 1 4
    [(11695429, 2786, [2, 2, 2, 2, 17, 199]), (13188421, 2965, [2, 3, 7, 73]), (11403077, 2737, [2, 2, 7, 53, 113]), (12896069, 2930, [2, 2, 2, 3, 29, 29]), (12947749, 2938, [2, 2, 3, 11, 11]), (10957093, 2697, [2, 2, 2, 2, 19, 157]), (12450085, 2830, [2, 3, 5, 5, 23, 127]), (11454757, 2753, [2, 2, 5, 13, 337]), (12114213, 2802, [2, 2, 2, 3, 19, 743]), (11367717, 2753, [2, 2, 5, 29]), (11703589, 2786, [2, 2, 2, 2, 17, 229]), (12073125, 2829, [2, 3, 3, 7, 7, 79]), (11401381, 2738, [2, 2, 2, 11, 11, 163]), (12894373, 2917, [2, 3, 3, 17, 433]), (11326629, 2673, [2, 2, 3, 17, 41, 73]), (12463781, 2881, [2, 2, 5, 7, 107]), (10970789, 2697, [2, 2, 2, 2, 11, 349]), (11333093, 2702, [2, 3, 3, 3, 47, 151]), (12826085, 2918, [2, 3, 3, 3, 13, 79]), (10959845, 2702, [2, 3, 3, 3, 5, 37]), (12452837, 2874, [2, 2, 5, 11, 293]), (11072661, 2698, [2, 2, 7, 23, 241]), (12565653, 2890, [2, 2, 7, 13, 107]), (12514453, 2854, [2, 3, 7, 41, 173]), (11021461, 2710, [2, 3, 11, 101]), (11359573, 2745, [2, 2, 2, 7, 7, 149]), (12852565, 2922, [2, 2, 5, 5, 7, 67]), (12003445, 2777, [2, 2, 2, 5, 17, 643]), (13330549, 2969, [2, 2, 2, 7, 19, 103])] = true) :=
  ⟨by decide +kernel⟩
private def c38_6 : PLift (checkSub 10737417 13421772 2675 S38 16 6 2 3
    [(11067398, 2711, [2, 2, 2, 3, 17, 109]), (11813894, 2783, [2, 2, 3, 7, 13, 181]), (13306886, 2975, [2, 2, 3, 3, 17, 53]), (12187142, 2831, [2, 2, 3, 3, 11, 421]), (12337030, 2848, [2, 3, 11, 19, 137]), (11149846, 2711, [2, 2, 2, 5, 19, 167]), (12642838, 2851, [2, 3, 3, 7, 17, 211]), (11896342, 2804, [2, 2, 2, 5, 19, 137]), (11389078, 2755, [2, 3, 3, 7, 43]), (12135574, 2839, [2, 2, 2, 3, 13, 151])] = true) :=
  ⟨by decide +kernel⟩
private def c38_7 : PLift (checkSub 10737417 13421772 2675 S38 16 7 15 6
    [(13135175, 2945, [2, 3, 5, 19, 223]), (11642183, 2786, [2, 3, 3, 7, 7]), (12761927, 2870, [2, 2, 3, 11, 11, 281]), (11268935, 2741, [2, 2, 3, 3, 19]), (10789831, 2677, [2, 2, 3, 23, 151]), (12043207, 2818, [2, 3, 3, 5, 7, 211]), (13094951, 2954, [2, 3, 3, 13, 31]), (11601959, 2781, [2, 2, 2, 7, 43]), (10855463, 2645, [2, 2, 3, 19, 37, 43]), (11975207, 2810, [2, 3, 3, 3, 11, 223]), (11512231, 2770, [2, 3, 3, 3, 79]), (13005223, 2938, [2, 3, 7, 23, 61]), (11372263, 2749, [2, 2, 2, 3, 7, 227]), (12865255, 2914, [2, 3, 3, 19, 379]), (11692567, 2789, [2, 2, 5, 7, 11, 17]), (13185559, 2965, [2, 2, 3, 17]), (12945623, 2858, [2, 3, 7, 71, 233]), (11452631, 2741, [2, 2, 3, 5, 7, 439]), (12199127, 2849, [2, 3, 5, 5, 13, 13]), (12572375, 2877, [2, 2, 2, 5, 59, 67]), (11079383, 2714, [2, 3, 7, 7, 109]), (11429303, 2738, [2, 3, 3, 3, 19, 181]), (12922295, 2930, [2, 3, 5, 7, 13, 17]), (12549047, 2877, [2, 2, 2, 7, 29, 83]), (11056055, 2690, [2, 3, 5, 5, 5, 271]), (13295543, 2966, [2, 2, 3, 23, 367]), (11575927, 2773, [2, 2, 3, 3, 5, 239]), (13068919, 2950, [2, 2, 3, 19, 73]), (12322423, 2857, [2, 3, 7, 23, 83])] = true) :=
  ⟨by decide +kernel⟩
private def c38_8 : PLift (checkSub 10737417 13421772 2675 S38 16 8 8 13
    [(11981240, 2824, [2, 2, 7, 7, 103]), (12354488, 2840, [2, 2, 3, 3, 23, 311]), (10861496, 2691, [2, 2, 5, 31]), (11607992, 2763, [2, 2, 2, 5, 59, 67])] = true) :=
  ⟨by decide +kernel⟩
private def c38_9 : PLift (checkSub 10737417 13421772 2675 S38 16 9 13 8
    [(11982121, 2810, [2, 2, 2, 2, 31, 281]), (10855337, 2689, [2, 2, 2, 5, 5, 53]), (13094825, 2946, [2, 2, 7, 11, 11, 23]), (11601833, 2774, [2, 3, 3, 7, 13, 37]), (12040297, 2818, [2, 2, 3, 5, 11, 197]), (10845721, 2689, [2, 2, 2, 3, 41]), (12338713, 2821, [2, 3, 11, 31, 197])] = true) :=
  ⟨by decide +kernel⟩
private def c38_10 : PLift (checkSub 10737417 13421772 2675 S38 16 10 14 7
    [(12136714, 2836, [2, 2, 3, 11, 13, 43]), (12883210, 2911, [2, 2, 2, 3, 13, 557]), (12827786, 2912, [2, 3, 11, 11, 151]), (11943050, 2820, [2, 2, 5, 13, 61]), (12556618, 2851, [2, 3, 3, 3, 13, 521]), (11616458, 2783, [2, 2, 2, 3, 3, 3]), (12501194, 2864, [2, 3, 3, 3, 29, 127]), (12362954, 2819, [2, 3, 3, 23, 29, 37]), (13247690, 2967, [2, 2, 5, 17, 131]), (11754698, 2732, [2, 2, 2, 3, 37, 631]), (10869962, 2679, [2, 2, 5, 17, 311]), (11989706, 2816, [2, 3, 5, 13, 13, 19]), (12874442, 2919, [2, 2, 5, 7, 7, 97]), (11381450, 2748, [2, 2, 2, 2, 23, 151]), (13113386, 2951, [2, 2, 3, 5, 13, 67]), (11217962, 2719, [2, 2, 2, 5, 17, 191]), (12710954, 2672, [2, 3, 3, 3, 29, 1279]), (12366890, 2863, [2, 2, 2, 2, 17, 269]), (10873898, 2672, [2, 3, 7, 11, 359]), (11247146, 2724, [2, 2, 7, 41, 103]), (12740138, 2912, [2, 3, 3, 3, 11, 37]), (11591210, 2771, [2, 3, 3, 23, 181]), (13084202, 2939, [2, 3, 5, 13, 331]), (13095338, 2903, [2, 2, 3, 13, 23, 127]), (11602346, 2771, [2, 3, 5, 19, 151]), (12348842, 2864, [2, 3, 3, 5, 11, 47]), (11958186, 2811, [2, 3, 3, 5, 29, 41]), (12945322, 2935, [2, 2, 3, 3, 7, 101]), (10770346, 2659, [2, 3, 11, 11, 229]), (12539818, 2884, [2, 2, 3, 11, 17, 29]), (11452330, 2759, [2, 2, 7, 31, 41]), (11046826, 2707, [2, 3, 7, 17, 79]), (12263338, 2839, [2, 2, 3, 13, 19, 59]), (11962394, 2804, [2, 2, 3, 3, 29, 163]), (12251162, 2855, [2, 2, 3, 13, 167]), (10758170, 2675, [2, 3, 5, 11, 79]), (10842650, 2675, [2, 3, 5, 5, 11, 67]), (12335642, 2864, [2, 3, 5, 11, 101]), (12624410, 2891, [2, 3, 11, 19, 71]), (11131418, 2720, [2, 3, 11, 13, 41]), (13370906, 2916, [2, 2, 5, 17, 23, 79]), (11589146, 2771, [2, 3, 5, 7, 347]), (12658330, 2887, [2, 2, 3, 5, 37, 71]), (11165338, 2728, [2, 3, 3, 3, 3, 23]), (13347194, 2980, [2, 2, 7, 17, 59]), (12130682, 2823, [2, 2, 5, 5, 13, 137]), (11854202, 2792, [2, 3, 3, 3, 23, 131]), (12503930, 2887, [2, 2, 5, 7, 23]), (11010938, 2699, [2, 3, 7, 19, 107]), (12227450, 2855, [2, 2, 3, 3, 5, 13])] = true) :=
  ⟨by decide +kernel⟩
private def c38_11 : PLift (checkSub 10737417 13421772 2675 S38 16 11 11 10
    [(12804107, 2906, [2, 3, 7, 37, 89]), (12057611, 2810, [2, 3, 3, 3, 23, 173]), (13177355, 2954, [2, 3, 3, 17, 293]), (11684363, 2789, [2, 2, 2, 3, 7, 107]), (12290891, 2810, [2, 3, 3, 3, 43, 193]), (10797899, 2661, [2, 2, 2, 11, 43, 47]), (11478219, 2766, [2, 2, 3, 17, 17]), (12971211, 2937, [2, 3, 7, 11, 73]), (13234219, 2886, [2, 2, 2, 7, 29, 457]), (11243563, 2694, [2, 2, 2, 7, 37, 173]), (12736555, 2914, [2, 3, 3, 3, 17]), (11741227, 2797, [2, 2, 3, 3, 7, 31]), (12487723, 2833, [2, 3, 3, 3, 31, 269]), (10949547, 2686, [2, 2, 7, 17, 271]), (12442539, 2874, [2, 3, 3, 3, 17, 59]), (12655531, 2890, [2, 3, 3, 17, 421]), (12913579, 2933, [2, 2, 2, 2, 7, 101]), (11420587, 2758, [2, 2, 2, 3, 5, 101]), (11162539, 2557, [2, 2, 3, 3, 41, 919]), (12034283, 2801, [2, 3, 3, 31, 479]), (11287787, 2742, [2, 2, 2, 2, 7, 101]), (10914539, 2502, [2, 2, 2, 13, 17, 863]), (12407531, 2861, [2, 2, 3, 5, 37, 59]), (10813723, 2494, [2, 2, 3, 17, 29, 251]), (12306715, 2862, [2, 2, 5, 13, 83]), (11970843, 2778, [2, 3, 3, 3, 41, 179]), (12693659, 2909, [2, 2, 3, 3, 47]), (11200667, 2717, [2, 2, 3, 23, 467]), (13066907, 2926, [2, 2, 7, 41, 197]), (11573915, 2773, [2, 2, 2, 2, 11, 233]), (12320411, 2861, [2, 2, 3, 5, 17, 43]), (11395451, 2753, [2, 3, 3, 11, 11, 13]), (12888443, 2930, [2, 3, 7, 13, 23]), (11106683, 2714, [2, 3, 3, 3, 7, 157]), (12599675, 2897, [2, 3, 5, 11, 37]), (12226427, 2854, [2, 2, 2, 5, 13, 19]), (12515195, 2877, [2, 2, 5, 7, 7, 103]), (11022203, 2693, [2, 2, 2, 3, 23, 263]), (13371643, 2957, [2, 2, 7, 7, 13, 101])] = true) :=
  ⟨by decide +kernel⟩
private def c38_12 : PLift (checkSub 10737417 13421772 2675 S38 16 12 4 1
    [(11243804, 2732, [2, 3, 7, 11, 107]), (11990300, 2800, [2, 2, 5, 5, 7, 331]), (11850332, 2808, [2, 2, 2, 5, 13, 47]), (13343324, 2939, [2, 2, 3, 11, 17, 173]), (12596828, 2804, [2, 3, 11, 73, 167])] = true) :=
  ⟨by decide +kernel⟩
private def c38_13 : PLift (checkSub 10737417 13421772 2675 S38 16 13 9 12
    [] = true) :=
  ⟨by decide +kernel⟩
private def c38_14 : PLift (checkSub 10737417 13421772 2675 S38 16 14 10 11
    [(12389518, 2788, [2, 2, 2, 3, 29, 1051]), (10896526, 2668, [2, 2, 3, 17, 23, 47]), (12240302, 2852, [2, 2, 2, 3, 13, 131]), (10747310, 2675, [2, 3, 3, 5, 13, 13]), (12613550, 2892, [2, 2, 5, 5, 5, 139]), (11120558, 2720, [2, 3, 3, 7, 193]), (11400478, 2732, [2, 2, 7, 17, 433]), (12893470, 2927, [2, 2, 5, 13, 13, 13]), (11727070, 2732, [2, 2, 5, 5, 7, 761]), (13220062, 2968, [2, 3, 3, 5, 89]), (12537982, 2876, [2, 2, 7, 29, 163]), (11044990, 2711, [2, 2, 2, 2, 7, 197]), (13089278, 2948, [2, 2, 2, 3, 43, 53]), (11596286, 2780, [2, 2, 3, 3, 3, 47]), (12468734, 2844, [2, 2, 7, 31, 389]), (10975742, 2703, [2, 2, 5, 7, 127]), (11969534, 2823, [2, 2, 2, 13, 163]), (12841982, 2919, [2, 2, 2, 5, 5, 313]), (11348990, 2747, [2, 3, 5, 5, 11, 19]), (12716030, 2888, [2, 3, 3, 3, 43, 89])] = true) :=
  ⟨by decide +kernel⟩
private def c38_15 : PLift (checkSub 10737417 13421772 2675 S38 16 15 7 14
    [] = true) :=
  ⟨by decide +kernel⟩
private lemma r38 (n : ℕ) (h0 : 10737417 < n) (h1 : n ≤ 13421772) : IsRepresentable n := by
  have hlt : n % 16 < 16 := Nat.mod_lt _ (by norm_num)
  interval_cases hm : n % 16
  · exact sub_sound c38_0.down n h0 h1 hm
  · exact sub_sound c38_1.down n h0 h1 hm
  · exact sub_sound c38_2.down n h0 h1 hm
  · exact sub_sound c38_3.down n h0 h1 hm
  · exact sub_sound c38_4.down n h0 h1 hm
  · exact sub_sound c38_5.down n h0 h1 hm
  · exact sub_sound c38_6.down n h0 h1 hm
  · exact sub_sound c38_7.down n h0 h1 hm
  · exact sub_sound c38_8.down n h0 h1 hm
  · exact sub_sound c38_9.down n h0 h1 hm
  · exact sub_sound c38_10.down n h0 h1 hm
  · exact sub_sound c38_11.down n h0 h1 hm
  · exact sub_sound c38_12.down n h0 h1 hm
  · exact sub_sound c38_13.down n h0 h1 hm
  · exact sub_sound c38_14.down n h0 h1 hm
  · exact sub_sound c38_15.down n h0 h1 hm
private def S39 : List (List (ℕ × ℕ × ℕ × ℕ) × Bool) :=
  [([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([(11, 0, 2048, 8388608)], true),
   ([(10, 1, 3072, 25156608), (11, 1, 6144, 100644864), (9, 1, 1536, 6286848)], true),
   ([(8, 2, 2304, 15307776), (9, 2, 4608, 61286400), (10, 2, 9216, 245256192), (11, 2, 18432, 981245952), (7, 2, 1152, 3820032)], false),
   ([(12, 0, 4096, 33554432), (12, 1, 12288, 402616320), (12, 2, 36864, 3925426176)], true),
   ([(7, 3, 3456, 35254656), (8, 3, 6912, 141288192), (6, 3, 1728, 8779968), (9, 3, 13824, 565691904), (10, 3, 27648, 2263845888), (11, 3, 55296, 9057540096), (12, 3, 110592, 36234473472)], true),
   ([(5, 4, 2592, 19761408), (6, 4, 5184, 79667712), (7, 4, 10368, 319915008), (8, 4, 20736, 1282148352), (4, 4, 1296, 4862592), (9, 4, 41472, 5133570048), (10, 4, 82944, 20544233472)], true),
   ([(4, 5, 3888, 43876080), (3, 5, 1944, 10616184), (5, 5, 7776, 178327008), (6, 5, 15552, 718953408), (7, 5, 31104, 2887104384), (8, 5, 62208, 11570999040), (9, 5, 124416, 46329159168)], false),
   ([(13, 0, 8192, 134217728), (13, 1, 24576, 1610539008), (13, 2, 73728, 15702589440)], true),
   ([(2, 6, 2916, 22313232), (3, 6, 5832, 95621472), (4, 6, 11664, 395222976), (5, 6, 23328, 1606366080), (1, 6, 1458, 4782240), (6, 6, 46656, 6476412672), (7, 6, 93312, 26007547392)], true)]
private def c39_0 : PLift (checkSub 13421772 16777216 2991 S39 16 0 0 5
    [(14368416, 3056, [2, 2, 2, 5, 11, 821]), (14514992, 3099, [2, 2, 2, 5, 17, 163]), (16754480, 3332, [2, 3, 5, 23, 149]), (13768496, 3024, [2, 2, 2, 7, 13, 73]), (15261488, 3155, [2, 2, 3, 3, 23, 401])] = true) :=
  ⟨by decide +kernel⟩
private def c39_1 : PLift (checkSub 13421772 16777216 2991 S39 16 1 5 0
    [(15972641, 3254, [2, 3, 3, 13, 17, 23]), (14479649, 3101, [2, 3, 3, 29, 109]), (16719137, 3326, [2, 3, 3, 3, 7, 337]), (13733153, 3018, [2, 2, 2, 2, 13, 347]), (16192353, 3282, [2, 2, 3, 7, 19, 23]), (15197025, 3165, [2, 3, 5, 13, 443]), (14992865, 3125, [2, 3, 5, 19, 607]), (16676145, 3322, [2, 2, 2, 5, 13, 239]), (13690161, 3006, [2, 3, 3, 5, 11, 139])] = true) :=
  ⟨by decide +kernel⟩
private def c39_2 : PLift (checkSub 13421772 16777216 2991 S39 16 2 6 15
    [] = true) :=
  ⟨by decide +kernel⟩
private def c39_3 : PLift (checkSub 13421772 16777216 2991 S39 16 3 3 2
    [(16121555, 3277, [2, 2, 5, 5, 151])] = true) :=
  ⟨by decide +kernel⟩
private def c39_4 : PLift (checkSub 13421772 16777216 2991 S39 16 4 12 9
    [] = true) :=
  ⟨by decide +kernel⟩
private def c39_5 : PLift (checkSub 13421772 16777216 2991 S39 16 5 1 4
    [(13943077, 3033, [2, 2, 2, 5, 41, 89]), (15933733, 3250, [2, 2, 2, 3, 11, 347]), (14440741, 3057, [2, 2, 7, 23, 659]), (15436069, 3201, [2, 2, 7, 11, 13, 17]), (14689573, 3121, [2, 2, 3, 3, 17, 131]), (16680229, 3313, [2, 2, 3, 11, 13, 127]), (13694245, 3013, [2, 3, 3, 7, 7, 89]), (16670501, 3329, [2, 2, 3, 7, 7, 83]), (13684517, 3018, [2, 2, 5, 11, 107]), (14387365, 3065, [2, 2, 2, 5, 43, 173]), (15880357, 3253, [2, 3, 5, 13, 23]), (16626853, 3321, [2, 2, 2, 7, 37, 41]), (13640869, 2974, [2, 3, 11, 11, 11, 47]), (14703269, 3125, [2, 3, 3, 13, 241]), (16382885, 3297, [2, 2, 5, 17, 233]), (14889893, 3146, [2, 2, 3, 17, 223]), (14143397, 3058, [2, 2, 2, 5, 7, 421]), (14858469, 3145, [2, 2, 2, 2, 13, 113]), (16351461, 3298, [2, 2, 2, 2, 23, 103]), (15604965, 3225, [2, 2, 2, 3, 5, 47]), (15938069, 3242, [2, 2, 3, 3, 11, 439]), (14942741, 3146, [2, 2, 3, 5, 11, 149]), (14684693, 3125, [2, 3, 3, 11, 191]), (16177685, 3282, [2, 2, 2, 5, 19, 29]), (14445077, 3058, [2, 2, 2, 5, 17, 617]), (16435733, 3257, [2, 2, 2, 3, 43, 509]), (13449749, 2994, [2, 2, 2, 11, 59]), (15431189, 3206, [2, 3, 3, 29, 29]), (16684565, 3329, [2, 2, 3, 13, 13, 31]), (13698581, 3018, [2, 2, 7, 17, 79]), (15689237, 3169, [2, 2, 5, 23, 29, 47]), (14871317, 3134, [2, 3, 3, 5, 5, 311]), (16124693, 3269, [2, 3, 3, 19, 283]), (15129365, 3130, [2, 2, 5, 29, 751]), (16541333, 3137, [2, 2, 3, 3, 43, 1151]), (13555349, 3002, [2, 2, 3, 3, 13, 83]), (15198549, 3174, [2, 3, 3, 3, 31, 53]), (13854933, 3021, [2, 3, 7, 11, 19, 19]), (14601429, 3097, [2, 2, 2, 11, 11, 223]), (16094421, 3274, [2, 2, 7, 7, 89]), (15326933, 3134, [2, 3, 3, 3, 41, 269]), (15911477, 3257, [2, 2, 2, 3, 43]), (15164981, 3177, [2, 2, 2, 2, 11, 151]), (16657973, 3330, [2, 2, 2, 2, 31, 53]), (13671989, 2981, [2, 3, 7, 19, 431]), (15450357, 3193, [2, 2, 2, 5, 41, 97]), (13957365, 3049, [2, 2, 2, 2, 19, 47]), (14703861, 3126, [2, 3, 3, 5, 23, 23]), (14010101, 3050, [2, 2, 3, 7, 13, 53]), (15005429, 3110, [2, 3, 3, 7, 37, 107]), (14341877, 3062, [2, 3, 11, 19, 223])] = true) :=
  ⟨by decide +kernel⟩
private def c39_6 : PLift (checkSub 13421772 16777216 2991 S39 16 6 2 3
    [(16247046, 3288, [2, 3, 3, 11, 163]), (15500550, 3212, [2, 2, 5, 7, 191]), (14007558, 3055, [2, 2, 7, 11, 31]), (13866758, 3020, [2, 2, 3, 3, 13, 401]), (16739942, 3263, [2, 2, 3, 5, 29, 443]), (13753958, 3028, [2, 2, 2, 7, 41]), (14135830, 3023, [2, 2, 7, 23, 23, 29]), (15628822, 3228, [2, 2, 5, 23]), (14882326, 3148, [2, 2, 3, 3, 23, 23]), (16221174, 3288, [2, 3, 11, 97]), (14728182, 3123, [2, 3, 5, 5, 23, 29]), (13981686, 3031, [2, 2, 2, 5, 37, 137])] = true) :=
  ⟨by decide +kernel⟩
private def c39_7 : PLift (checkSub 13421772 16777216 2991 S39 16 7 15 6
    [(16370567, 3189, [2, 2, 5, 17, 19, 173]), (15375239, 3194, [2, 3, 7, 7, 11, 23]), (14877575, 3146, [2, 3, 3, 19, 97]), (13882247, 3014, [2, 2, 3, 5, 7, 613]), (14628743, 3086, [2, 2, 2, 3, 19, 757]), (15624071, 3221, [2, 2, 3, 5, 7, 151]), (16345159, 3301, [2, 2, 3, 3, 53]), (14852167, 3142, [2, 2, 3, 17, 223]), (14983239, 3126, [2, 2, 3, 3, 31, 293]), (16531527, 3306, [2, 3, 3, 3, 7, 367]), (13545543, 2941, [2, 2, 2, 11, 23, 283]), (15038535, 3166, [2, 2, 2, 2, 13, 23]), (16476231, 3310, [2, 2, 2, 7, 11, 71]), (13490247, 2990, [2, 2, 2, 7, 31, 47]), (14292039, 3009, [2, 3, 3, 3, 79, 167]), (15729735, 3237, [2, 2, 3, 5, 5, 47]), (15598663, 3213, [2, 2, 2, 2, 19, 379]), (16510535, 3317, [2, 2, 3, 3, 5, 47]), (13524551, 2998, [2, 2, 7, 11, 11, 13]), (15515207, 3214, [2, 2, 2, 5, 7, 79]), (14814791, 3118, [2, 2, 2, 7, 11, 379]), (13793063, 3005, [2, 2, 2, 3, 37, 281]), (15783719, 3242, [2, 3, 3, 3, 19, 19]), (14898983, 3133, [2, 2, 2, 7, 29, 109]), (16678311, 3333, [2, 2, 3, 19, 73]), (13692327, 3018, [2, 3, 5, 5, 11, 19]), (15692135, 3233, [2, 3, 3, 23, 37]), (14586215, 3118, [2, 2, 2, 13, 47]), (16576871, 3317, [2, 2, 3, 23, 271]), (13590887, 3002, [2, 3, 7, 7, 11, 23]), (15005591, 3133, [2, 2, 2, 11, 11, 293]), (16300887, 3270, [2, 2, 3, 7, 13, 241]), (15305559, 3086, [2, 2, 2, 13, 31, 317]), (15747927, 3234, [2, 3, 5, 23, 89])] = true) :=
  ⟨by decide +kernel⟩
private def c39_8 : PLift (checkSub 13421772 16777216 2991 S39 16 8 8 13
    [] = true) :=
  ⟨by decide +kernel⟩
private def c39_9 : PLift (checkSub 13421772 16777216 2991 S39 16 9 13 8
    [(14401193, 3077, [2, 3, 11, 17, 179]), (16177049, 3269, [2, 3, 7, 53, 67])] = true) :=
  ⟨by decide +kernel⟩
private def c39_10 : PLift (checkSub 13421772 16777216 2991 S39 16 10 14 7
    [(15507754, 3211, [2, 3, 3, 3, 3, 269]), (15970602, 3263, [2, 2, 2, 5, 37]), (14090538, 3051, [2, 3, 11, 19, 103]), (14761258, 3135, [2, 2, 2, 13, 197]), (16254250, 3271, [2, 2, 3, 7, 23, 107]), (16717098, 3315, [2, 3, 3, 31, 421]), (13731114, 3015, [2, 2, 3, 11, 11, 67]), (14837034, 3144, [2, 3, 3, 3, 3, 71]), (16330026, 3288, [2, 3, 3, 19, 337]), (15224106, 3167, [2, 2, 2, 13, 37, 47]), (13848362, 3008, [2, 3, 5, 47, 197]), (15912746, 3244, [2, 2, 2, 13, 17, 73]), (15894698, 3251, [2, 3, 3, 3, 13, 61]), (14401706, 3095, [2, 2, 3, 11, 263]), (15148202, 3148, [2, 2, 2, 5, 17, 419]), (16081322, 3271, [2, 2, 7, 17, 71]), (14588330, 3107, [2, 3, 3, 5, 23, 53]), (15334826, 3156, [2, 2, 5, 5, 37, 107]), (15690666, 3216, [2, 3, 3, 5, 7, 283]), (13810602, 3024, [2, 3, 5, 5, 5, 127]), (15530922, 3212, [2, 2, 2, 11, 11, 59]), (14174954, 3071, [2, 2, 2, 3, 29, 43]), (16414442, 3299, [2, 3, 3, 3, 5, 337]), (13428458, 2892, [2, 2, 2, 7, 17, 929]), (14921450, 3152, [2, 3, 5, 7, 97]), (14540570, 3107, [2, 3, 5, 5, 7, 59]), (14140250, 3032, [2, 3, 5, 59, 199]), (16379738, 3248, [2, 3, 11, 23, 367]), (14886746, 3143, [2, 2, 3, 7, 29, 29]), (14256890, 3080, [2, 3, 5, 31, 31]), (16496378, 3191, [2, 2, 3, 3, 31, 1097]), (13510394, 2960, [2, 3, 7, 19, 463]), (15003386, 3156, [2, 2, 5, 11, 293])] = true) :=
  ⟨by decide +kernel⟩
private def c39_11 : PLift (checkSub 13421772 16777216 2991 S39 16 11 11 10
    [(16220203, 3269, [2, 2, 2, 13, 43, 43]), (14727211, 3133, [2, 2, 3, 19, 23]), (15473707, 3202, [2, 3, 3, 19, 281]), (14346923, 3077, [2, 2, 2, 3, 31, 197]), (15093419, 3069, [2, 2, 7, 11, 43, 73]), (16586411, 3310, [2, 2, 7, 23, 239]), (13600427, 2993, [2, 3, 5, 5, 7, 157]), (16399787, 3302, [2, 2, 2, 3, 29, 67]), (13958763, 3045, [2, 2, 2, 3, 7, 311]), (14089067, 3005, [2, 2, 3, 13, 13, 269]), (14835563, 3078, [2, 2, 2, 13, 13, 463]), (16328555, 3293, [2, 2, 3, 7, 13, 59]), (14854635, 3142, [2, 2, 2, 5, 11, 109]), (15849963, 3237, [2, 2, 2, 3, 29, 193]), (16596459, 3317, [2, 2, 2, 2, 17, 347]), (13610475, 2961, [2, 3, 3, 3, 19, 449]), (15601131, 3225, [2, 3, 7, 43]), (14108139, 3062, [2, 2, 2, 2, 19, 151]), (15103467, 3173, [2, 2, 2, 5, 79]), (16514331, 3238, [2, 2, 2, 7, 73, 193]), (13528347, 2985, [2, 3, 3, 13, 19, 37]), (15371547, 3186, [2, 3, 11, 23, 97]), (15703323, 3210, [2, 3, 3, 3, 17, 271]), (15282971, 3181, [2, 2, 5, 17, 313]), (14536475, 3109, [2, 2, 2, 13, 13, 29]), (16029467, 3269, [2, 2, 2, 3, 5, 13]), (15612827, 3209, [2, 3, 5, 29, 193]), (16239515, 3205, [2, 2, 2, 5, 59, 353]), (15080283, 3165, [2, 2, 3, 7, 23, 29]), (16573275, 3321, [2, 3, 3, 3, 7, 83]), (13587291, 3006, [2, 2, 3, 3, 5, 193]), (15826779, 3246, [2, 2, 3, 11, 179]), (14373179, 3086, [2, 2, 3, 7, 11, 97]), (15119675, 3165, [2, 2, 5, 13, 367]), (16612667, 3326, [2, 2, 3, 3, 7, 83]), (13626683, 3005, [2, 2, 3, 13, 13, 41]), (14917755, 3110, [2, 2, 2, 5, 19, 541]), (16334971, 3289, [2, 3, 7, 37, 71]), (14095483, 3058, [2, 3, 3, 13, 13, 23]), (15588475, 3213, [2, 2, 7, 11, 11, 31]), (14171259, 2865, [2, 3, 3, 3, 47, 733]), (15664251, 3213, [2, 2, 3, 13, 19, 61]), (15025787, 3150, [2, 2, 7, 23, 223]), (15689339, 3218, [2, 3, 3, 19, 461])] = true) :=
  ⟨by decide +kernel⟩
private def c39_12 : PLift (checkSub 13421772 16777216 2991 S39 16 12 4 1
    [(16049708, 3263, [2, 3, 3, 11, 11, 37]), (14915436, 3147, [2, 2, 3, 3, 29, 59]), (15204380, 3167, [2, 3, 5, 41, 131]), (13944668, 3048, [2, 2, 2, 2, 11, 61]), (14379964, 3076, [2, 3, 3, 3, 13, 269]), (15126460, 3175, [2, 3, 3, 5, 79]), (16619452, 3328, [2, 2, 3, 3, 5, 43]), (13633468, 3004, [2, 3, 3, 23, 239]), (13835132, 3035, [2, 2, 3, 13, 127]), (15328124, 3191, [2, 3, 3, 3, 17, 61]), (16074620, 3260, [2, 3, 5, 5, 29, 31])] = true) :=
  ⟨by decide +kernel⟩
private def c39_13 : PLift (checkSub 13421772 16777216 2991 S39 16 13 9 12
    [(14481357, 3106, [2, 2, 2, 11, 137]), (14733341, 3134, [2, 3, 7, 47]), (13986845, 3041, [2, 2, 3, 7, 13, 107]), (15479837, 3194, [2, 2, 3, 5, 19, 157]), (16259421, 3281, [2, 2, 5, 13, 19, 23]), (15264093, 3162, [2, 2, 3, 3, 29, 257]), (14766429, 3117, [2, 3, 3, 3, 13, 277]), (16757085, 3342, [2, 3, 3, 5, 59]), (13771101, 3021, [2, 3, 5, 5, 7, 79]), (14517597, 3098, [2, 2, 5, 17, 19, 19]), (15512925, 3210, [2, 2, 3, 5, 7, 139]), (14220125, 3062, [2, 3, 5, 19, 277]), (13852733, 2966, [2, 3, 11, 11, 907]), (14599229, 3089, [2, 2, 3, 3, 11, 727]), (16092221, 3234, [2, 2, 2, 13, 47, 83]), (14412605, 3098, [2, 2, 3, 3, 17, 29]), (14086013, 3058, [2, 2, 2, 2, 19, 199]), (16508157, 3309, [2, 3, 3, 3, 5, 317]), (13522173, 3001, [2, 2, 2, 2, 7, 131])] = true) :=
  ⟨by decide +kernel⟩
private def c39_14 : PLift (checkSub 13421772 16777216 2991 S39 16 14 10 11
    [(13919246, 3036, [2, 2, 5, 11, 431]), (16736414, 3323, [2, 3, 3, 3, 53, 61]), (13750430, 3023, [2, 2, 3, 13, 283]), (15243422, 3179, [2, 3, 3, 5, 5, 191]), (14496926, 3107, [2, 3, 3, 3, 3, 113]), (14683550, 3108, [2, 2, 2, 7, 7, 499]), (14823518, 3143, [2, 2, 2, 3, 3, 103]), (14570718, 3116, [2, 2, 7, 17, 17]), (16388414, 3276, [2, 2, 7, 17, 613]), (15641918, 3152, [2, 3, 7, 31, 569]), (14148926, 3071, [2, 2, 3, 5, 5, 13]), (15301758, 3180, [2, 2, 3, 3, 19, 197]), (16026750, 3267, [2, 3, 3, 5, 5, 41]), (14475518, 3083, [2, 3, 3, 3, 13, 313]), (13978366, 3016, [2, 3, 5, 53, 211]), (15471358, 3211, [2, 3, 3, 3, 7, 19]), (14275326, 3072, [2, 3, 3, 7, 31, 31]), (15768318, 3204, [2, 2, 2, 3, 23, 673]), (14724862, 3088, [2, 3, 5, 17, 829]), (16514814, 3315, [2, 3, 3, 7, 7, 37]), (13528830, 3003, [2, 3, 7, 79])] = true) :=
  ⟨by decide +kernel⟩
private def c39_15 : PLift (checkSub 13421772 16777216 2991 S39 16 15 7 14
    [] = true) :=
  ⟨by decide +kernel⟩
private lemma r39 (n : ℕ) (h0 : 13421772 < n) (h1 : n ≤ 16777216) : IsRepresentable n := by
  have hlt : n % 16 < 16 := Nat.mod_lt _ (by norm_num)
  interval_cases hm : n % 16
  · exact sub_sound c39_0.down n h0 h1 hm
  · exact sub_sound c39_1.down n h0 h1 hm
  · exact sub_sound c39_2.down n h0 h1 hm
  · exact sub_sound c39_3.down n h0 h1 hm
  · exact sub_sound c39_4.down n h0 h1 hm
  · exact sub_sound c39_5.down n h0 h1 hm
  · exact sub_sound c39_6.down n h0 h1 hm
  · exact sub_sound c39_7.down n h0 h1 hm
  · exact sub_sound c39_8.down n h0 h1 hm
  · exact sub_sound c39_9.down n h0 h1 hm
  · exact sub_sound c39_10.down n h0 h1 hm
  · exact sub_sound c39_11.down n h0 h1 hm
  · exact sub_sound c39_12.down n h0 h1 hm
  · exact sub_sound c39_13.down n h0 h1 hm
  · exact sub_sound c39_14.down n h0 h1 hm
  · exact sub_sound c39_15.down n h0 h1 hm
private def S40 : List (List (ℕ × ℕ × ℕ × ℕ) × Bool) :=
  [([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([(11, 0, 2048, 8388608)], true),
   ([(10, 1, 3072, 25156608), (11, 1, 6144, 100644864), (9, 1, 1536, 6286848)], true),
   ([(9, 2, 4608, 61286400), (8, 2, 2304, 15307776), (10, 2, 9216, 245256192), (11, 2, 18432, 981245952)], false),
   ([(12, 0, 4096, 33554432), (12, 1, 12288, 402616320), (12, 2, 36864, 3925426176)], true),
   ([(7, 3, 3456, 35254656), (8, 3, 6912, 141288192), (6, 3, 1728, 8779968), (9, 3, 13824, 565691904), (10, 3, 27648, 2263845888), (11, 3, 55296, 9057540096), (12, 3, 110592, 36234473472)], true),
   ([(5, 4, 2592, 19761408), (6, 4, 5184, 79667712), (7, 4, 10368, 319915008), (8, 4, 20736, 1282148352), (9, 4, 41472, 5133570048), (4, 4, 1296, 4862592), (10, 4, 82944, 20544233472), (11, 4, 165888, 82196840448)], true),
   ([(4, 5, 3888, 43876080), (5, 5, 7776, 178327008), (3, 5, 1944, 10616184), (6, 5, 15552, 718953408), (7, 5, 31104, 2887104384), (8, 5, 62208, 11570999040), (9, 5, 124416, 46329159168)], false),
   ([(13, 0, 8192, 134217728), (13, 1, 24576, 1610539008), (13, 2, 73728, 15702589440)], true),
   ([(2, 6, 2916, 22313232), (3, 6, 5832, 95621472), (4, 6, 11664, 395222976), (5, 6, 23328, 1606366080), (6, 6, 46656, 6476412672), (1, 6, 1458, 4782240), (7, 6, 93312, 26007547392)], true),
   ([(1, 7, 4374, 43044534), (2, 7, 8748, 200862828), (3, 7, 17496, 860820696), (4, 7, 34992, 3558021552), (5, 7, 69984, 14461563744), (6, 7, 139968, 58305210048)], false)]
private def c40_0 : PLift (checkSub 16777216 20971520 3344 S40 16 0 0 5
    [(20306240, 3675, [2, 2, 2, 5, 17, 73]), (17320256, 3395, [2, 2, 3, 13, 211]), (19559744, 3608, [2, 2, 3, 23, 127]), (20888496, 3728, [2, 2, 2, 11, 17, 29])] = true) :=
  ⟨by decide +kernel⟩
private def c40_1 : PLift (checkSub 16777216 20971520 3344 S40 16 1 5 0
    [] = true) :=
  ⟨by decide +kernel⟩
private def c40_2 : PLift (checkSub 16777216 20971520 3344 S40 16 2 6 15
    [(19700258, 3615, [2, 2, 2, 2, 23, 271]), (19513634, 3584, [2, 3, 3, 7, 7, 281])] = true) :=
  ⟨by decide +kernel⟩
private def c40_3 : PLift (checkSub 16777216 20971520 3344 S40 16 3 3 2
    [(16875747, 3354, [2, 3, 5, 5, 23]), (17926163, 3422, [2, 2, 3, 19, 37, 43]), (18967635, 3550, [2, 2, 5, 7, 7, 67]), (19551603, 3585, [2, 3, 3, 7, 37, 59])] = true) :=
  ⟨by decide +kernel⟩
private def c40_4 : PLift (checkSub 16777216 20971520 3344 S40 16 4 12 9
    [] = true) :=
  ⟨by decide +kernel⟩
private def c40_5 : PLift (checkSub 16777216 20971520 3344 S40 16 5 1 4
    [(20325669, 3654, [2, 3, 7, 37, 193]), (18909989, 3533, [2, 3, 3, 3, 7, 499]), (20456613, 3654, [2, 3, 3, 3, 79, 101]), (20662501, 3681, [2, 2, 5, 5, 43, 79]), (19982565, 3642, [2, 2, 3, 5, 13, 113]), (18423013, 3498, [2, 2, 7, 7, 19, 19]), (17743077, 3438, [2, 3, 3, 5, 167]), (19104021, 3558, [2, 3, 11, 29, 61]), (19013781, 3546, [2, 2, 3, 5, 31, 83]), (20943701, 3722, [2, 2, 3, 3, 43, 107]), (19313973, 3582, [2, 3, 3, 7, 7, 79]), (18474165, 3482, [2, 2, 5, 29, 499]), (20669045, 3690, [2, 2, 5, 13, 13, 73]), (20109173, 3638, [2, 3, 3, 7, 7, 293]), (20313845, 3677, [2, 3, 3, 5, 17, 23])] = true) :=
  ⟨by decide +kernel⟩
private def c40_6 : PLift (checkSub 16777216 20971520 3344 S40 16 6 2 3
    [(19069734, 3552, [2, 3, 7, 11, 317]), (16830246, 3336, [2, 3, 5, 31, 149]), (20271846, 3675, [2, 3, 3, 7, 11, 11]), (18032358, 3324, [2, 2, 3, 3, 29, 1399])] = true) :=
  ⟨by decide +kernel⟩
private def c40_7 : PLift (checkSub 16777216 20971520 3344 S40 16 7 15 6
    [(20049991, 3625, [2, 3, 3, 29, 653]), (19828807, 3566, [2, 2, 2, 7, 23, 587]), (18752583, 3517, [2, 2, 2, 13, 41, 47]), (17589319, 3421, [2, 2, 2, 3, 11, 137]), (17810503, 3397, [2, 2, 3, 11, 13, 293]), (20499143, 3694, [2, 2, 2, 7, 7, 83]), (20095383, 3657, [2, 3, 3, 13, 157]), (19467863, 3578, [2, 3, 3, 13, 17, 67]), (18360279, 3493, [2, 2, 7, 17, 127]), (17590455, 3417, [2, 3, 5, 7, 373]), (20165367, 3666, [2, 3, 3, 19, 23])] = true) :=
  ⟨by decide +kernel⟩
private def c40_8 : PLift (checkSub 16777216 20971520 3344 S40 16 8 8 13
    [(17102600, 3368, [2, 2, 3, 17, 19, 23]), (18080440, 3439, [2, 3, 11, 71, 73]), (20319928, 3679, [2, 3, 3, 11, 97]), (17385336, 3351, [2, 3, 5, 19, 953]), (20837880, 3720, [2, 2, 3, 5, 37, 37])] = true) :=
  ⟨by decide +kernel⟩
private def c40_9 : PLift (checkSub 16777216 20971520 3344 S40 16 9 13 8
    [(17486121, 3405, [2, 3, 3, 19, 283]), (20935977, 3713, [2, 2, 2, 5, 11, 587]), (20309289, 3673, [2, 2, 7, 17, 157]), (16923545, 3353, [2, 2, 3, 3, 13, 131]), (19163033, 3557, [2, 3, 7, 23, 193]), (19620473, 3605, [2, 3, 11, 29, 67]), (17380985, 3370, [2, 2, 2, 5, 19, 457]), (17940857, 3413, [2, 3, 3, 5, 17, 307]), (20180345, 3662, [2, 3, 5, 17, 131])] = true) :=
  ⟨by decide +kernel⟩
private def c40_10 : PLift (checkSub 16777216 20971520 3344 S40 16 10 14 7
    [(17445162, 3404, [2, 2, 2, 5, 13, 127]), (19878186, 3615, [2, 2, 2, 3, 23, 503]), (18320810, 3495, [2, 2, 5]), (19689066, 3600, [2, 3, 3, 7, 11, 181]), (18967274, 3372, [2, 2, 2, 11, 17, 1279]), (19713770, 3615, [2, 2, 2, 5, 19, 149]), (19969002, 3648, [2, 3, 5, 13, 23]), (16983018, 3312, [2, 3, 3, 3, 31, 317]), (20165274, 3660, [2, 2, 2, 3, 37, 83]), (17179290, 3367, [2, 2, 5, 19, 463]), (19418778, 3532, [2, 2, 2, 7, 47, 269]), (20112218, 3659, [2, 3, 3, 7, 251]), (20858714, 3716, [2, 2, 3, 7, 7, 251]), (17872730, 3447, [2, 2, 5, 13, 199]), (20228858, 3560, [2, 3, 3, 3, 59, 383]), (17242874, 3383, [2, 2, 3, 7, 13, 71])] = true) :=
  ⟨by decide +kernel⟩
private def c40_11 : PLift (checkSub 16777216 20971520 3344 S40 16 11 11 10
    [(18076235, 3389, [2, 2, 3, 11, 47, 137]), (20315723, 3665, [2, 3, 3, 7, 17, 79]), (19692203, 3026, [2, 3, 3, 23, 37, 389]), (17452715, 3398, [2, 2, 2, 3, 41, 137]), (19766123, 3518, [2, 2, 3, 17, 17, 347]), (17988075, 3462, [2, 2, 2, 3, 5, 97]), (19663131, 3614, [2, 2, 7, 43, 61]), (17423643, 3369, [2, 3, 3, 3, 31, 239]), (19076315, 3565, [2, 2, 5, 23, 31]), (18211803, 3461, [2, 2, 2, 13, 17, 139]), (18015195, 3465, [2, 3, 5, 11, 23]), (19093467, 3541, [2, 2, 2, 2, 29, 619])] = true) :=
  ⟨by decide +kernel⟩
private def c40_12 : PLift (checkSub 16777216 20971520 3344 S40 16 12 4 1
    [(17236620, 3387, [2, 2, 3, 5, 7, 73]), (17893308, 3387, [2, 2, 3, 3, 61, 313]), (19386300, 3567, [2, 3, 3, 5, 5, 673])] = true) :=
  ⟨by decide +kernel⟩
private def c40_13 : PLift (checkSub 16777216 20971520 3344 S40 16 13 9 12
    [(18072077, 3457, [2, 2, 7, 11, 479]), (20311565, 3662, [2, 3, 5, 7, 23, 41]), (18631949, 3521, [2, 2, 3, 3, 7, 149]), (18503565, 3457, [2, 2, 5, 13, 17, 131]), (18593613, 3490, [2, 2, 2, 13, 53, 59]), (20344013, 3614, [2, 3, 3, 3, 61, 229]), (18668573, 3514, [2, 2, 7, 17, 311]), (17879389, 3445, [2, 3, 3, 23, 191]), (19226973, 3561, [2, 2, 2, 3, 17, 509]), (16987485, 3362, [2, 2, 2, 5, 5, 173]), (20512733, 3698, [2, 2, 2, 2, 3, 37])] = true) :=
  ⟨by decide +kernel⟩
private def c40_14 : PLift (checkSub 16777216 20971520 3344 S40 16 14 10 11
    [(19285518, 3564, [2, 2, 3, 13, 19, 79]), (20311182, 3644, [2, 2, 5, 5, 11, 359]), (17496126, 3412, [2, 2, 2, 2, 31, 71]), (19269054, 3552, [2, 3, 11, 13, 13, 31])] = true) :=
  ⟨by decide +kernel⟩
private def c40_15 : PLift (checkSub 16777216 20971520 3344 S40 16 15 7 14
    [(19573551, 3597, [2, 2, 2, 3, 29, 241]), (18927599, 3518, [2, 2, 2, 3, 23, 661]), (20448351, 3686, [2, 2, 5, 5, 19, 37]), (19608543, 3465, [2, 3, 3, 3, 23, 1289]), (20177279, 3590, [2, 2, 3, 13, 61, 89])] = true) :=
  ⟨by decide +kernel⟩
private lemma r40 (n : ℕ) (h0 : 16777216 < n) (h1 : n ≤ 20971520) : IsRepresentable n := by
  have hlt : n % 16 < 16 := Nat.mod_lt _ (by norm_num)
  interval_cases hm : n % 16
  · exact sub_sound c40_0.down n h0 h1 hm
  · exact sub_sound c40_1.down n h0 h1 hm
  · exact sub_sound c40_2.down n h0 h1 hm
  · exact sub_sound c40_3.down n h0 h1 hm
  · exact sub_sound c40_4.down n h0 h1 hm
  · exact sub_sound c40_5.down n h0 h1 hm
  · exact sub_sound c40_6.down n h0 h1 hm
  · exact sub_sound c40_7.down n h0 h1 hm
  · exact sub_sound c40_8.down n h0 h1 hm
  · exact sub_sound c40_9.down n h0 h1 hm
  · exact sub_sound c40_10.down n h0 h1 hm
  · exact sub_sound c40_11.down n h0 h1 hm
  · exact sub_sound c40_12.down n h0 h1 hm
  · exact sub_sound c40_13.down n h0 h1 hm
  · exact sub_sound c40_14.down n h0 h1 hm
  · exact sub_sound c40_15.down n h0 h1 hm
private def S41 : List (List (ℕ × ℕ × ℕ × ℕ) × Bool) :=
  [([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([(11, 0, 2048, 8388608)], true),
   ([(10, 1, 3072, 25156608), (11, 1, 6144, 100644864), (9, 1, 1536, 6286848)], true),
   ([(9, 2, 4608, 61286400), (8, 2, 2304, 15307776), (10, 2, 9216, 245256192), (11, 2, 18432, 981245952)], false),
   ([(12, 0, 4096, 33554432), (12, 1, 12288, 402616320), (12, 2, 36864, 3925426176)], true),
   ([(7, 3, 3456, 35254656), (8, 3, 6912, 141288192), (9, 3, 13824, 565691904), (6, 3, 1728, 8779968), (10, 3, 27648, 2263845888), (11, 3, 55296, 9057540096), (12, 3, 110592, 36234473472)], true),
   ([(6, 4, 5184, 79667712), (5, 4, 2592, 19761408), (7, 4, 10368, 319915008), (8, 4, 20736, 1282148352), (9, 4, 41472, 5133570048), (10, 4, 82944, 20544233472), (11, 4, 165888, 82196840448)], true),
   ([(4, 5, 3888, 43876080), (5, 5, 7776, 178327008), (3, 5, 1944, 10616184), (6, 5, 15552, 718953408), (7, 5, 31104, 2887104384), (8, 5, 62208, 11570999040), (9, 5, 124416, 46329159168)], false),
   ([(13, 0, 8192, 134217728), (13, 1, 24576, 1610539008), (13, 2, 73728, 15702589440)], true),
   ([(2, 6, 2916, 22313232), (3, 6, 5832, 95621472), (4, 6, 11664, 395222976), (5, 6, 23328, 1606366080), (6, 6, 46656, 6476412672), (7, 6, 93312, 26007547392)], true),
   ([(1, 7, 4374, 43044534), (2, 7, 8748, 200862828), (3, 7, 17496, 860820696), (4, 7, 34992, 3558021552), (5, 7, 69984, 14461563744), (6, 7, 139968, 58305210048)], false)]
private def c41_0 : PLift (checkSub 20971520 26214400 3739 S41 16 0 0 5
    [(23860608, 3987, [2, 2, 3, 11, 139]), (25249728, 4072, [2, 2, 7, 41, 331]), (25599648, 4044, [2, 3, 3, 3, 79, 251]), (25180768, 4048, [2, 2, 2, 3, 23, 1093]), (21577008, 3792, [2, 2, 2, 3, 3, 139]), (25816368, 3711, [2, 3, 3, 3, 31, 3083]), (22976688, 3912, [2, 2, 3, 19, 101]), (25573616, 4124, [2, 3, 11, 11, 89]), (23334128, 3923, [2, 2, 3, 11, 11, 173])] = true) :=
  ⟨by decide +kernel⟩
private def c41_1 : PLift (checkSub 20971520 26214400 3739 S41 16 1 5 0
    [(21191649, 3750, [2, 3, 3, 23, 241]), (25375089, 4090, [2, 2, 2, 7, 7, 727])] = true) :=
  ⟨by decide +kernel⟩
private def c41_2 : PLift (checkSub 20971520 26214400 3739 S41 16 2 6 15
    [(25669538, 4111, [2, 2, 2, 11, 41, 89]), (25148002, 4084, [2, 2, 3, 5, 7, 313]), (25242978, 4080, [2, 3, 3, 11, 13, 107]), (26082786, 4152, [2, 3, 3, 3, 59, 71]), (25270866, 4104, [2, 3, 3, 3, 7, 23])] = true) :=
  ⟨by decide +kernel⟩
private def c41_3 : PLift (checkSub 20971520 26214400 3739 S41 16 3 3 2
    [(23994147, 3998, [2, 2, 5, 19, 53]), (21360099, 3738, [2, 3, 3, 3, 17, 439]), (24677859, 3954, [2, 3, 3, 3, 61, 373]), (23734835, 3962, [2, 3, 5, 5, 31, 41]), (21495347, 3774, [2, 2, 5, 19, 349]), (25530291, 4113, [2, 3, 3, 3, 41, 71]), (24627699, 4050, [2, 3, 3, 3, 13, 37])] = true) :=
  ⟨by decide +kernel⟩
private def c41_4 : PLift (checkSub 20971520 26214400 3739 S41 16 4 12 9
    [] = true) :=
  ⟨by decide +kernel⟩
private def c41_5 : PLift (checkSub 20971520 26214400 3739 S41 16 5 1 4
    [(21797157, 3809, [2, 2, 5, 23, 79]), (24036645, 3985, [2, 2, 5, 5, 37, 59]), (24558373, 4041, [2, 2, 2, 2, 23, 179]), (22604581, 3865, [2, 2, 2, 3, 43, 193]), (23599909, 3938, [2, 2, 2, 2, 29, 733]), (22493989, 3862, [2, 3, 3, 7, 11, 89]), (25628453, 4133, [2, 3, 11, 11, 11]), (22696101, 3889, [2, 2, 7, 7, 59]), (25101477, 4089, [2, 2, 2, 3, 5, 197]), (21479077, 3781, [2, 3, 3, 11, 11, 17]), (24723109, 4049, [2, 2, 7, 19, 251]), (23809125, 3957, [2, 3, 5, 19, 569]), (24378597, 4029, [2, 3, 5, 5, 11, 19]), (22387941, 3861, [2, 3, 3, 3, 5, 107]), (21171429, 3737, [2, 2, 2, 11, 11, 233]), (21253269, 3738, [2, 2, 3, 3, 19, 433]), (23183189, 3922, [2, 2, 2, 11, 19, 67]), (22851413, 3890, [2, 2, 2, 3, 29, 223]), (24950997, 4057, [2, 2, 2, 7, 53, 89]), (23526645, 3942, [2, 3, 5, 13, 563]), (22221557, 3821, [2, 3, 3, 3, 53, 113]), (22553333, 3873, [2, 2, 7, 7, 281]), (21847029, 3813, [2, 3, 3, 13, 173])] = true) :=
  ⟨by decide +kernel⟩
private def c41_6 : PLift (checkSub 20971520 26214400 3739 S41 16 6 2 3
    [] = true) :=
  ⟨by decide +kernel⟩
private def c41_7 : PLift (checkSub 20971520 26214400 3739 S41 16 7 15 6
    [(22788103, 3886, [2, 2, 2, 3, 23, 251]), (23377927, 3933, [2, 2, 2, 5, 43, 103]), (21362439, 3694, [2, 2, 2, 7, 17, 941]), (25601799, 4089, [2, 3, 3, 3, 31, 313]), (26116231, 4153, [2, 3, 3, 31, 443]), (21082503, 3729, [2, 3, 3, 3, 59, 71]), (25321863, 4093, [2, 2, 2, 7, 59, 59]), (24441927, 3854, [2, 2, 2, 5, 47, 1151]), (23026247, 3918, [2, 2, 2, 5, 53]), (24915527, 4069, [2, 2, 5, 13, 317]), (24473159, 4022, [2, 2, 3, 13, 19, 71]), (22264647, 3849, [2, 3, 3, 5, 17, 29]), (23336919, 3930, [2, 3, 11, 23, 113]), (24308919, 4006, [2, 2, 7, 19, 449])] = true) :=
  ⟨by decide +kernel⟩
private def c41_8 : PLift (checkSub 20971520 26214400 3739 S41 16 8 8 13
    [(25962120, 4160, [2, 2, 2, 5, 5, 29]), (25446792, 4116, [2, 3, 3, 3, 7, 97]), (21360824, 3743, [2, 3, 11, 23, 229]), (23600312, 3959, [2, 3, 5, 7, 19, 23]), (23806392, 3968, [2, 2, 2, 5, 13, 367]), (21058680, 3747, [2, 2, 3, 3, 3, 5]), (21181432, 3688, [2, 2, 3, 5, 29, 449]), (24511480, 4032, [2, 2, 2, 5, 7, 457])] = true) :=
  ⟨by decide +kernel⟩
private def c41_9 : PLift (checkSub 20971520 26214400 3739 S41 16 9 13 8
    [(21807241, 3805, [2, 3, 3, 7, 17, 43]), (25569113, 3341, [2, 3, 3, 19, 53, 487]), (21075417, 3722, [2, 2, 2, 11, 31, 109])] = true) :=
  ⟨by decide +kernel⟩
private def c41_10 : PLift (checkSub 20971520 26214400 3739 S41 16 10 14 7
    [(23828010, 3980, [2, 2, 2, 5, 5, 347]), (24387882, 4031, [2, 2, 2, 11, 11, 17]), (22778666, 3896, [2, 3, 5, 7, 59]), (25018154, 4063, [2, 2, 2, 13, 13, 191]), (22407402, 3864, [2, 3, 3, 5, 151]), (23787546, 3975, [2, 2, 3, 3, 23, 107]), (23227674, 3935, [2, 2, 2, 7, 59])] = true) :=
  ⟨by decide +kernel⟩
private def c41_11 : PLift (checkSub 20971520 26214400 3739 S41 16 11 11 10
    [(22412107, 3838, [2, 2, 3, 5, 47, 113]), (23909147, 3990, [2, 2, 2, 2, 13, 149]), (22913819, 3902, [2, 2, 3, 3, 7, 307]), (23245595, 3929, [2, 3, 3, 19, 269]), (21006107, 3725, [2, 2, 3, 13, 29, 43]), (21669659, 3798, [2, 2, 2, 2, 19, 113]), (23236443, 3878, [2, 2, 2, 13, 13, 503]), (21551579, 3722, [2, 3, 3, 7, 7, 877])] = true) :=
  ⟨by decide +kernel⟩
private def c41_12 : PLift (checkSub 20971520 26214400 3739 S41 16 12 4 1
    [] = true) :=
  ⟨by decide +kernel⟩
private def c41_13 : PLift (checkSub 20971520 26214400 3739 S41 16 13 9 12
    [(23585165, 3965, [2, 3, 3, 5, 59]), (25824653, 4106, [2, 2, 3, 7, 19, 337]), (24340557, 4014, [2, 3, 5, 37, 157]), (23570253, 3962, [2, 2, 7, 7, 7, 19]), (26113869, 4170, [2, 2, 3, 11, 13, 19]), (21821133, 3813, [2, 3, 11, 13, 17]), (21030429, 3717, [2, 3, 7, 11, 23, 29]), (21405469, 3753, [2, 2, 2, 7, 19, 263]), (24172125, 3990, [2, 3, 5, 41, 239]), (26162781, 4169, [2, 2, 2, 7, 23, 73]), (24483165, 4038, [2, 3, 3, 19, 79]), (22492509, 3822, [2, 3, 3, 13, 47, 53]), (22625117, 3878, [2, 3, 5, 29, 79])] = true) :=
  ⟨by decide +kernel⟩
private def c41_14 : PLift (checkSub 20971520 26214400 3739 S41 16 14 10 11
    [] = true) :=
  ⟨by decide +kernel⟩
private def c41_15 : PLift (checkSub 20971520 26214400 3739 S41 16 15 7 14
    [(23941743, 3993, [2, 3, 3, 29, 53]), (22759791, 3894, [2, 2, 3, 3, 7, 67]), (21122927, 3717, [2, 2, 7, 41, 349]), (22794783, 3894, [2, 2, 3, 3, 11, 131]), (25594143, 4113, [2, 3, 7, 19, 277])] = true) :=
  ⟨by decide +kernel⟩
private lemma r41 (n : ℕ) (h0 : 20971520 < n) (h1 : n ≤ 26214400) : IsRepresentable n := by
  have hlt : n % 16 < 16 := Nat.mod_lt _ (by norm_num)
  interval_cases hm : n % 16
  · exact sub_sound c41_0.down n h0 h1 hm
  · exact sub_sound c41_1.down n h0 h1 hm
  · exact sub_sound c41_2.down n h0 h1 hm
  · exact sub_sound c41_3.down n h0 h1 hm
  · exact sub_sound c41_4.down n h0 h1 hm
  · exact sub_sound c41_5.down n h0 h1 hm
  · exact sub_sound c41_6.down n h0 h1 hm
  · exact sub_sound c41_7.down n h0 h1 hm
  · exact sub_sound c41_8.down n h0 h1 hm
  · exact sub_sound c41_9.down n h0 h1 hm
  · exact sub_sound c41_10.down n h0 h1 hm
  · exact sub_sound c41_11.down n h0 h1 hm
  · exact sub_sound c41_12.down n h0 h1 hm
  · exact sub_sound c41_13.down n h0 h1 hm
  · exact sub_sound c41_14.down n h0 h1 hm
  · exact sub_sound c41_15.down n h0 h1 hm
private def S42 : List (List (ℕ × ℕ × ℕ × ℕ) × Bool) :=
  [([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([(11, 0, 2048, 8388608)], true),
   ([(11, 1, 6144, 100644864), (10, 1, 3072, 25156608)], true),
   ([(9, 2, 4608, 61286400), (10, 2, 9216, 245256192), (8, 2, 2304, 15307776), (11, 2, 18432, 981245952)], false),
   ([(12, 0, 4096, 33554432), (12, 1, 12288, 402616320), (12, 2, 36864, 3925426176)], true),
   ([(7, 3, 3456, 35254656), (8, 3, 6912, 141288192), (9, 3, 13824, 565691904), (10, 3, 27648, 2263845888), (6, 3, 1728, 8779968), (11, 3, 55296, 9057540096), (12, 3, 110592, 36234473472)], true),
   ([(6, 4, 5184, 79667712), (5, 4, 2592, 19761408), (7, 4, 10368, 319915008), (8, 4, 20736, 1282148352), (9, 4, 41472, 5133570048), (10, 4, 82944, 20544233472), (11, 4, 165888, 82196840448)], true),
   ([(4, 5, 3888, 43876080), (5, 5, 7776, 178327008), (6, 5, 15552, 718953408), (3, 5, 1944, 10616184), (7, 5, 31104, 2887104384), (8, 5, 62208, 11570999040), (9, 5, 124416, 46329159168)], false),
   ([(13, 0, 8192, 134217728), (13, 1, 24576, 1610539008), (13, 2, 73728, 15702589440)], true),
   ([(3, 6, 5832, 95621472), (2, 6, 2916, 22313232), (4, 6, 11664, 395222976), (5, 6, 23328, 1606366080), (6, 6, 46656, 6476412672), (7, 6, 93312, 26007547392), (8, 6, 186624, 104233982976)], true),
   ([(1, 7, 4374, 43044534), (2, 7, 8748, 200862828), (3, 7, 17496, 860820696), (4, 7, 34992, 3558021552), (5, 7, 69984, 14461563744), (6, 7, 139968, 58305210048)], false)]
private def c42_0 : PLift (checkSub 26214400 32768000 4180 S42 16 0 0 5
    [(29356928, 4424, [2, 2, 3, 3, 41]), (27117440, 4247, [2, 3, 5, 5, 7, 61]), (26649408, 4215, [2, 3, 3, 11, 11]), (29166368, 4408, [2, 2, 7, 19, 43]), (26926880, 4223, [2, 3, 3, 11, 17, 53]), (27766688, 4299, [2, 2, 2, 2, 23, 127]), (31350240, 4552, [2, 2, 5, 7, 7, 277]), (31419824, 4571, [2, 2, 2, 3, 11, 307]), (26995824, 4155, [2, 2, 2, 3, 31, 1481]), (30710000, 4520, [2, 2, 3, 5, 11, 101]), (28117232, 4323, [2, 2, 5, 5, 11, 79]), (28470512, 4340, [2, 3, 7, 23, 227]), (32292080, 4635, [2, 2, 2, 5, 37, 47])] = true) :=
  ⟨by decide +kernel⟩
private def c42_1 : PLift (checkSub 26214400 32768000 4180 S42 16 1 5 0
    [(26964449, 4234, [2, 2, 2, 2, 17, 281]), (26740017, 4197, [2, 3, 11, 37, 131])] = true) :=
  ⟨by decide +kernel⟩
private def c42_2 : PLift (checkSub 26214400 32768000 4180 S42 16 2 6 15
    [(27909026, 4311, [2, 2, 5, 5, 11, 31])] = true) :=
  ⟨by decide +kernel⟩
private def c42_3 : PLift (checkSub 26214400 32768000 4180 S42 16 3 3 2
    [(31704291, 4533, [2, 2, 2, 3, 43, 857]), (26336739, 4182, [2, 2, 2, 3, 13, 337]), (30327699, 4449, [2, 3, 3, 3, 13, 911]), (29862611, 4461, [2, 2, 5, 19, 37]), (27623123, 4213, [2, 2, 2, 11, 31, 367]), (29856819, 4461, [2, 2, 3, 13, 53])] = true) :=
  ⟨by decide +kernel⟩
private def c42_4 : PLift (checkSub 26214400 32768000 4180 S42 16 4 12 9
    [] = true) :=
  ⟨by decide +kernel⟩
private def c42_5 : PLift (checkSub 26214400 32768000 4180 S42 16 5 1 4
    [(32277541, 4621, [2, 3, 3, 5, 17, 163]), (26252325, 4173, [2, 3, 7, 11, 17, 17]), (28574757, 4361, [2, 2, 2, 2, 11, 281]), (27092133, 4245, [2, 3, 7, 11, 139]), (29414565, 4413, [2, 3, 7, 7, 17, 41]), (30969189, 4437, [2, 3, 3, 17, 17, 277]), (30541541, 4465, [2, 2, 7, 41, 557]), (27971733, 4305, [2, 2, 3, 3, 29, 167]), (31621269, 4569, [2, 2, 2, 3, 37, 349]), (29630613, 4426, [2, 2, 7, 13, 683]), (30991413, 4545, [2, 2, 3, 7, 97]), (29000757, 4389, [2, 3, 5, 59, 61]), (27341877, 4269, [2, 3, 3, 5, 83]), (29861301, 4461, [2, 3, 5, 5, 5, 17]), (31520181, 4470, [2, 3, 11, 71, 331]), (31179509, 4481, [2, 2, 3, 19, 59, 79]), (27198197, 4249, [2, 2, 2, 5, 19, 157]), (31511285, 4554, [2, 2, 7, 29, 499]), (28940021, 4385, [2, 2, 3, 7, 29, 41]), (29271797, 4402, [2, 2, 2, 7, 11, 337])] = true) :=
  ⟨by decide +kernel⟩
private def c42_6 : PLift (checkSub 26214400 32768000 4180 S42 16 6 2 3
    [] = true) :=
  ⟨by decide +kernel⟩
private def c42_7 : PLift (checkSub 26214400 32768000 4180 S42 16 7 15 6
    [(30320391, 4493, [2, 2, 2, 2, 11, 239]), (30040455, 4470, [2, 2, 3, 5, 29, 41]), (31984199, 4598, [2, 2, 3, 7, 13, 251]), (26712647, 4169, [2, 3, 5, 13, 13, 127]), (29744711, 4445, [2, 2, 2, 3, 19, 241]), (30645783, 4501, [2, 2, 7, 13, 23, 31]), (26949527, 4238, [2, 2, 2, 3, 5, 89]), (30435831, 4501, [2, 2, 5, 37, 67])] = true) :=
  ⟨by decide +kernel⟩
private def c42_8 : PLift (checkSub 26214400 32768000 4180 S42 16 8 8 13
    [(26846472, 4184, [2, 2, 5, 37, 797]), (28447880, 4355, [2, 2, 3, 5, 17]), (29102408, 4316, [2, 3, 3, 3, 61, 353]), (31341896, 4559, [2, 3, 3, 3, 7, 443]), (28057032, 4323, [2, 2, 3, 5, 5, 89]), (31492184, 4568, [2, 2, 3, 13, 29, 43]), (29252696, 4367, [2, 3, 3, 11, 29, 113]), (26890424, 4224, [2, 2, 2, 11, 13, 113]), (30318776, 4491, [2, 2, 2, 5, 5, 337]), (32558264, 4559, [2, 3, 3, 11, 29, 241]), (27581624, 4275, [2, 2, 7, 7, 11, 79]), (29129912, 4344, [2, 2, 5, 37, 1117]), (26256504, 4092, [2, 3, 7, 31, 877]), (30016632, 4359, [2, 3, 3, 5, 13, 1297]), (28025976, 4311, [2, 3, 5, 5, 19, 53]), (26626296, 4191, [2, 3, 5, 41, 229]), (28616952, 4352, [2, 2, 2, 7, 37, 101])] = true) :=
  ⟨by decide +kernel⟩
private def c42_9 : PLift (checkSub 26214400 32768000 4180 S42 16 9 13 8
    [(26857673, 4217, [2, 2, 3, 3, 37, 139]), (28858905, 4385, [2, 2, 2, 5, 7, 67]), (28150745, 4325, [2, 3, 5, 47, 67])] = true) :=
  ⟨by decide +kernel⟩
private def c42_10 : PLift (checkSub 26214400 32768000 4180 S42 16 10 14 7
    [(31920938, 4599, [2, 2, 7, 31, 227]), (27607850, 4199, [2, 2, 3, 3, 43, 751]), (31294250, 4567, [2, 2, 5, 5, 103]), (31736618, 4568, [2, 3, 3, 3, 11, 739]), (29847338, 4451, [2, 3, 3, 3, 11, 223]), (26479530, 4200, [2, 3, 5, 7, 103]), (28801962, 4347, [2, 3, 3, 7, 7, 521]), (32205162, 4628, [2, 2, 5, 5, 17, 47]), (31431018, 4452, [2, 2, 3, 17, 17, 491]), (27965802, 4299, [2, 3, 5, 5, 11, 149]), (27125994, 4236, [2, 2, 2, 3, 17, 521]), (32434410, 4631, [2, 2, 7, 41, 233]), (30591210, 4511, [2, 2, 2, 11, 13, 61]), (31365354, 4503, [2, 2, 3, 3, 53, 499]), (31461146, 4575, [2, 2, 2, 11, 13, 59]), (31113882, 4551, [2, 2, 3, 17, 239]), (28058970, 4311, [2, 2, 3, 7, 7, 313]), (31708506, 4536, [2, 3, 5, 59, 479]), (30484026, 4500, [2, 2, 3, 3, 11, 281]), (30763962, 4511, [2, 2, 2, 7, 61, 71]), (31078650, 4551, [2, 2, 3, 7, 7, 23]), (27429114, 4215, [2, 2, 3, 3, 37, 587])] = true) :=
  ⟨by decide +kernel⟩
private def c42_11 : PLift (checkSub 26214400 32768000 4180 S42 16 11 11 10
    [(31749483, 4598, [2, 2, 2, 2, 23, 107]), (30891291, 4521, [2, 3, 5, 13, 601]), (26672027, 4198, [2, 2, 2, 5, 31, 193]), (28911515, 4385, [2, 3, 3, 5, 13, 61])] = true) :=
  ⟨by decide +kernel⟩
private def c42_12 : PLift (checkSub 26214400 32768000 4180 S42 16 12 4 1
    [] = true) :=
  ⟨by decide +kernel⟩
private def c42_13 : PLift (checkSub 26214400 32768000 4180 S42 16 13 9 12
    [(31905549, 4602, [2, 2, 3, 13, 29, 31]), (27260685, 4158, [2, 3, 3, 3, 103, 239]), (32211341, 4622, [2, 3, 3, 23, 409]), (28230029, 4325, [2, 3, 3, 7, 7, 197]), (29114765, 4385, [2, 2, 3, 5, 23, 199]), (31354253, 4541, [2, 3, 3, 7, 11, 307]), (30469517, 4502, [2, 3, 7, 11, 151]), (30986573, 4482, [2, 2, 2, 11, 37, 263]), (27005261, 4241, [2, 2, 3, 3, 5, 157]), (28332365, 4346, [2, 2, 3, 13, 19]), (29244749, 4361, [2, 2, 2, 3, 31, 967]), (30571853, 4493, [2, 3, 3, 23, 709]), (27018957, 4226, [2, 2, 2, 7, 7, 593]), (32437965, 4650, [2, 2, 3, 5, 109]), (31866861, 4578, [2, 2, 2, 3, 47, 383]), (31647261, 4593, [2, 2, 3, 3, 13, 13]), (26412573, 4182, [2, 3, 7, 31, 139]), (31720989, 4566, [2, 3, 3, 3, 17, 491]), (30860445, 4522, [2, 2, 5, 7, 23, 59]), (29201565, 4410, [2, 2, 3, 5, 17, 31]), (31118493, 4506, [2, 2, 3, 7, 41, 193]), (29127837, 4401, [2, 2, 3, 19, 337]), (31251293, 4457, [2, 2, 2, 3, 47, 1291]), (27269981, 4262, [2, 3, 3, 11, 127]), (31583069, 4577, [2, 2, 3, 3, 11, 409]), (29011805, 4397, [2, 3, 3, 5, 151]), (29343581, 4421, [2, 3, 5, 7, 7, 19]), (31186781, 4546, [2, 2, 2, 5, 47, 101])] = true) :=
  ⟨by decide +kernel⟩
private def c42_14 : PLift (checkSub 26214400 32768000 4180 S42 16 14 10 11
    [] = true) :=
  ⟨by decide +kernel⟩
private def c42_15 : PLift (checkSub 26214400 32768000 4180 S42 16 15 7 14
    [(27841391, 4298, [2, 3, 3, 17, 439]), (30080879, 4478, [2, 2, 2, 3, 3, 61])] = true) :=
  ⟨by decide +kernel⟩
private lemma r42 (n : ℕ) (h0 : 26214400 < n) (h1 : n ≤ 32768000) : IsRepresentable n := by
  have hlt : n % 16 < 16 := Nat.mod_lt _ (by norm_num)
  interval_cases hm : n % 16
  · exact sub_sound c42_0.down n h0 h1 hm
  · exact sub_sound c42_1.down n h0 h1 hm
  · exact sub_sound c42_2.down n h0 h1 hm
  · exact sub_sound c42_3.down n h0 h1 hm
  · exact sub_sound c42_4.down n h0 h1 hm
  · exact sub_sound c42_5.down n h0 h1 hm
  · exact sub_sound c42_6.down n h0 h1 hm
  · exact sub_sound c42_7.down n h0 h1 hm
  · exact sub_sound c42_8.down n h0 h1 hm
  · exact sub_sound c42_9.down n h0 h1 hm
  · exact sub_sound c42_10.down n h0 h1 hm
  · exact sub_sound c42_11.down n h0 h1 hm
  · exact sub_sound c42_12.down n h0 h1 hm
  · exact sub_sound c42_13.down n h0 h1 hm
  · exact sub_sound c42_14.down n h0 h1 hm
  · exact sub_sound c42_15.down n h0 h1 hm
private def S43 : List (List (ℕ × ℕ × ℕ × ℕ) × Bool) :=
  [([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], true),
   ([(11, 1, 6144, 100644864), (10, 1, 3072, 25156608)], true),
   ([(9, 2, 4608, 61286400), (10, 2, 9216, 245256192), (11, 2, 18432, 981245952), (8, 2, 2304, 15307776)], false),
   ([(12, 0, 4096, 33554432), (12, 1, 12288, 402616320), (12, 2, 36864, 3925426176)], true),
   ([(7, 3, 3456, 35254656), (8, 3, 6912, 141288192), (9, 3, 13824, 565691904), (10, 3, 27648, 2263845888), (11, 3, 55296, 9057540096), (12, 3, 110592, 36234473472), (6, 3, 1728, 8779968)], true),
   ([(6, 4, 5184, 79667712), (7, 4, 10368, 319915008), (5, 4, 2592, 19761408), (8, 4, 20736, 1282148352), (9, 4, 41472, 5133570048), (10, 4, 82944, 20544233472), (11, 4, 165888, 82196840448)], true),
   ([(4, 5, 3888, 43876080), (5, 5, 7776, 178327008), (6, 5, 15552, 718953408), (7, 5, 31104, 2887104384), (3, 5, 1944, 10616184), (8, 5, 62208, 11570999040), (9, 5, 124416, 46329159168)], false),
   ([(13, 0, 8192, 134217728), (13, 1, 24576, 1610539008), (13, 2, 73728, 15702589440), (13, 3, 221184, 144946520064)], true),
   ([(3, 6, 5832, 95621472), (4, 6, 11664, 395222976), (2, 6, 2916, 22313232), (5, 6, 23328, 1606366080), (6, 6, 46656, 6476412672), (7, 6, 93312, 26007547392), (8, 6, 186624, 104233982976)], true),
   ([(1, 7, 4374, 43044534), (2, 7, 8748, 200862828), (3, 7, 17496, 860820696), (4, 7, 34992, 3558021552), (5, 7, 69984, 14461563744), (6, 7, 139968, 58305210048)], false),
   ([(14, 0, 16384, 536870912), (14, 1, 49152, 6442303488), (14, 2, 147456, 62812127232)], true)]
private def c43_0 : PLift (checkSub 32768000 40960000 4674 S43 16 0 0 5
    [(35953488, 4891, [2, 2, 2, 13, 19, 37]), (36076272, 4904, [2, 2, 5, 5, 7, 7]), (34085616, 4767, [2, 3, 3, 3, 29])] = true) :=
  ⟨by decide +kernel⟩
private def c43_1 : PLift (checkSub 32768000 40960000 4674 S43 16 1 5 0
    [] = true) :=
  ⟨by decide +kernel⟩
private def c43_2 : PLift (checkSub 32768000 40960000 4674 S43 16 2 6 15
    [] = true) :=
  ⟨by decide +kernel⟩
private def c43_3 : PLift (checkSub 32768000 40960000 4674 S43 16 3 3 2
    [(38457123, 5049, [2, 3, 7, 19, 277]), (34854099, 4814, [2, 2, 7, 31, 109]), (38814771, 5025, [2, 3, 3, 7, 31, 241])] = true) :=
  ⟨by decide +kernel⟩
private def c43_4 : PLift (checkSub 32768000 40960000 4674 S43 16 4 12 9
    [] = true) :=
  ⟨by decide +kernel⟩
private def c43_5 : PLift (checkSub 32768000 40960000 4674 S43 16 5 1 4
    [(38652165, 5070, [2, 3, 5, 5, 11, 59]), (32994597, 4513, [2, 2, 5, 5, 61, 401]), (39927141, 5157, [2, 3, 3, 3, 3, 233]), (39087333, 5085, [2, 3, 3, 7, 19, 127])] = true) :=
  ⟨by decide +kernel⟩
private def c43_6 : PLift (checkSub 32768000 40960000 4674 S43 16 6 2 3
    [] = true) :=
  ⟨by decide +kernel⟩
private def c43_7 : PLift (checkSub 32768000 40960000 4674 S43 16 7 15 6
    [(35021895, 4829, [2, 2, 2, 13, 19, 23])] = true) :=
  ⟨by decide +kernel⟩
private def c43_8 : PLift (checkSub 32768000 40960000 4674 S43 16 8 8 13
    [] = true) :=
  ⟨by decide +kernel⟩
private def c43_9 : PLift (checkSub 32768000 40960000 4674 S43 16 9 13 8
    [] = true) :=
  ⟨by decide +kernel⟩
private def c43_10 : PLift (checkSub 32768000 40960000 4674 S43 16 10 14 7
    [(37619658, 4851, [2, 3, 3, 3, 23, 1871]), (34709802, 4803, [2, 3, 3, 5, 7, 173]), (40780074, 5183, [2, 2, 2, 11, 29, 191])] = true) :=
  ⟨by decide +kernel⟩
private def c43_11 : PLift (checkSub 32768000 40960000 4674 S43 16 11 11 10
    [] = true) :=
  ⟨by decide +kernel⟩
private def c43_12 : PLift (checkSub 32768000 40960000 4674 S43 16 12 4 1
    [] = true) :=
  ⟨by decide +kernel⟩
private def c43_13 : PLift (checkSub 32768000 40960000 4674 S43 16 13 9 12
    [(37275597, 4977, [2, 2, 3, 3, 43, 79]), (37791069, 4965, [2, 3, 3, 17, 17, 157]), (39880029, 5122, [2, 2, 2, 7, 17, 557]), (36750717, 4929, [2, 2, 3, 5, 31, 167])] = true) :=
  ⟨by decide +kernel⟩
private def c43_14 : PLift (checkSub 32768000 40960000 4674 S43 16 14 10 11
    [] = true) :=
  ⟨by decide +kernel⟩
private def c43_15 : PLift (checkSub 32768000 40960000 4674 S43 16 15 7 14
    [] = true) :=
  ⟨by decide +kernel⟩
private lemma r43 (n : ℕ) (h0 : 32768000 < n) (h1 : n ≤ 40960000) : IsRepresentable n := by
  have hlt : n % 16 < 16 := Nat.mod_lt _ (by norm_num)
  interval_cases hm : n % 16
  · exact sub_sound c43_0.down n h0 h1 hm
  · exact sub_sound c43_1.down n h0 h1 hm
  · exact sub_sound c43_2.down n h0 h1 hm
  · exact sub_sound c43_3.down n h0 h1 hm
  · exact sub_sound c43_4.down n h0 h1 hm
  · exact sub_sound c43_5.down n h0 h1 hm
  · exact sub_sound c43_6.down n h0 h1 hm
  · exact sub_sound c43_7.down n h0 h1 hm
  · exact sub_sound c43_8.down n h0 h1 hm
  · exact sub_sound c43_9.down n h0 h1 hm
  · exact sub_sound c43_10.down n h0 h1 hm
  · exact sub_sound c43_11.down n h0 h1 hm
  · exact sub_sound c43_12.down n h0 h1 hm
  · exact sub_sound c43_13.down n h0 h1 hm
  · exact sub_sound c43_14.down n h0 h1 hm
  · exact sub_sound c43_15.down n h0 h1 hm
private def S44 : List (List (ℕ × ℕ × ℕ × ℕ) × Bool) :=
  [([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([(12, 0, 4096, 33554432)], true),
   ([(11, 1, 6144, 100644864), (12, 1, 12288, 402616320), (10, 1, 3072, 25156608)], true),
   ([(9, 2, 4608, 61286400), (10, 2, 9216, 245256192), (11, 2, 18432, 981245952), (8, 2, 2304, 15307776), (12, 2, 36864, 3925426176)], false),
   ([(13, 0, 8192, 134217728), (13, 1, 24576, 1610539008), (13, 2, 73728, 15702589440)], true),
   ([(8, 3, 6912, 141288192), (7, 3, 3456, 35254656), (9, 3, 13824, 565691904), (10, 3, 27648, 2263845888), (11, 3, 55296, 9057540096), (12, 3, 110592, 36234473472), (13, 3, 221184, 144946520064)], true),
   ([(6, 4, 5184, 79667712), (7, 4, 10368, 319915008), (8, 4, 20736, 1282148352), (5, 4, 2592, 19761408), (9, 4, 41472, 5133570048), (10, 4, 82944, 20544233472), (11, 4, 165888, 82196840448)], true),
   ([(4, 5, 3888, 43876080), (5, 5, 7776, 178327008), (6, 5, 15552, 718953408), (7, 5, 31104, 2887104384), (8, 5, 62208, 11570999040), (9, 5, 124416, 46329159168), (10, 5, 248832, 185406962688)], false),
   ([(14, 0, 16384, 536870912), (14, 1, 49152, 6442303488), (14, 2, 147456, 62812127232)], true),
   ([(3, 6, 5832, 95621472), (4, 6, 11664, 395222976), (2, 6, 2916, 22313232), (5, 6, 23328, 1606366080), (6, 6, 46656, 6476412672), (7, 6, 93312, 26007547392), (8, 6, 186624, 104233982976)], true),
   ([(1, 7, 4374, 43044534), (2, 7, 8748, 200862828), (3, 7, 17496, 860820696), (4, 7, 34992, 3558021552), (5, 7, 69984, 14461563744), (6, 7, 139968, 58305210048)], false)]
private def c44_0 : PLift (checkSub 40960000 51200000 5225 S44 32 0 0 21
    [] = true) :=
  ⟨by decide +kernel⟩
private def c44_1 : PLift (checkSub 40960000 51200000 5225 S44 32 1 21 0
    [(49967233, 5769, [2, 2, 7, 17, 101]), (48757185, 5690, [2, 2, 2, 5, 59, 83]), (42038721, 5241, [2, 2, 3, 5, 71, 197]), (50996673, 5829, [2, 3, 7, 11, 73]), (44453153, 5417, [2, 2, 3, 3, 17, 719]), (44340129, 5433, [2, 2, 3, 7, 13, 61]), (46330785, 5454, [2, 3, 3, 3, 53, 599]), (48570273, 5673, [2, 2, 3, 11, 31, 73]), (46579617, 5538, [2, 2, 3, 5, 23, 419]), (45214689, 5382, [2, 3, 7, 13, 41, 79]), (46111713, 5298, [2, 2, 3, 3, 67, 1663]), (46738401, 5578, [2, 2, 2, 2, 29, 151]), (48351201, 5661, [2, 3, 5, 5, 31, 61])] = true) :=
  ⟨by decide +kernel⟩
private def c44_2 : PLift (checkSub 40960000 51200000 5225 S44 32 2 22 31
    [] = true) :=
  ⟨by decide +kernel⟩
private def c44_3 : PLift (checkSub 40960000 51200000 5225 S44 32 3 19 2
    [] = true) :=
  ⟨by decide +kernel⟩
private def c44_4 : PLift (checkSub 40960000 51200000 5225 S44 32 4 28 25
    [(45599748, 5487, [2, 3, 3, 11, 23, 97]), (45171108, 5376, [2, 2, 3, 11, 37, 373])] = true) :=
  ⟨by decide +kernel⟩
private def c44_5 : PLift (checkSub 40960000 51200000 5225 S44 32 5 1 20
    [(45508869, 5493, [2, 3, 7, 17, 353]), (47831301, 5646, [2, 3, 5, 5, 11, 11]), (41112837, 5234, [2, 2, 2, 5, 11, 53]), (47748357, 5641, [2, 2, 2, 2, 17, 73]), (42299589, 5286, [2, 3, 3, 17, 19, 67]), (46403781, 5550, [2, 3, 3, 19, 593]), (44523717, 5421, [2, 3, 11, 43, 157]), (42533061, 5286, [2, 3, 5, 19, 1093]), (42284229, 5286, [2, 3, 7, 59, 151]), (49018053, 5709, [2, 3, 3, 17, 431]), (41216549, 5174, [2, 3, 11, 71, 227]), (50174501, 5761, [2, 2, 5, 5, 31, 127]), (43150885, 5350, [2, 3, 5, 17, 431]), (43445797, 5337, [2, 2, 2, 13, 17, 409]), (43815141, 5401, [2, 2, 2, 5, 23, 67]), (45805797, 5522, [2, 2, 2, 7, 29, 43]), (48045285, 5657, [2, 2, 2, 5, 7, 163]), (46054629, 5505, [2, 2, 3, 7, 37, 193]), (42958053, 5329, [2, 2, 7, 19, 683])] = true) :=
  ⟨by decide +kernel⟩
private def c44_6 : PLift (checkSub 40960000 51200000 5225 S44 32 6 18 3
    [] = true) :=
  ⟨by decide +kernel⟩
private def c44_7 : PLift (checkSub 40960000 51200000 5225 S44 32 7 31 22
    [] = true) :=
  ⟨by decide +kernel⟩
private def c44_8 : PLift (checkSub 40960000 51200000 5225 S44 32 8 24 29
    [] = true) :=
  ⟨by decide +kernel⟩
private def c44_9 : PLift (checkSub 40960000 51200000 5225 S44 32 9 13 8
    [] = true) :=
  ⟨by decide +kernel⟩
private def c44_10 : PLift (checkSub 40960000 51200000 5225 S44 32 10 14 7
    [(49738026, 5751, [2, 2, 3, 5, 5, 433]), (42554666, 5324, [2, 2, 2, 3, 11, 151])] = true) :=
  ⟨by decide +kernel⟩
private def c44_11 : PLift (checkSub 40960000 51200000 5225 S44 32 11 11 10
    [] = true) :=
  ⟨by decide +kernel⟩
private def c44_12 : PLift (checkSub 40960000 51200000 5225 S44 32 12 20 1
    [(46773772, 5584, [2, 2, 3, 5, 83]), (49368844, 5696, [2, 2, 7, 13, 13, 149]), (44603980, 5400, [2, 2, 2, 5, 47, 461]), (46576460, 5563, [2, 2, 7, 53, 107]), (42184748, 5303, [2, 3, 11, 71]), (50959468, 5803, [2, 2, 3, 7, 23, 233]), (45198700, 5479, [2, 3, 3, 17, 563])] = true) :=
  ⟨by decide +kernel⟩
private def c44_13 : PLift (checkSub 40960000 51200000 5225 S44 32 13 25 28
    [(45884301, 5521, [2, 2, 5, 5, 17, 97]), (43644813, 5186, [2, 2, 2, 7, 67, 881])] = true) :=
  ⟨by decide +kernel⟩
private def c44_14 : PLift (checkSub 40960000 51200000 5225 S44 32 14 10 11
    [] = true) :=
  ⟨by decide +kernel⟩
private def c44_15 : PLift (checkSub 40960000 51200000 5225 S44 32 15 23 30
    [] = true) :=
  ⟨by decide +kernel⟩
private def c44_16 : PLift (checkSub 40960000 51200000 5225 S44 32 16 16 5
    [(44123920, 5407, [2, 3, 3, 5, 5, 607]), (45132624, 5456, [2, 2, 2, 7, 89, 97]), (47372112, 5619, [2, 2, 3, 5, 11, 23]), (42893136, 5304, [2, 2, 3, 13, 41, 109]), (45661104, 5076, [2, 3, 3, 3, 37, 3511]), (44358384, 5412, [2, 3, 3, 19, 29, 43]), (49236720, 5727, [2, 3, 5, 7, 199]), (46597872, 5544, [2, 2, 3, 5, 17, 487]), (42518256, 5316, [2, 3, 3, 5, 31, 47])] = true) :=
  ⟨by decide +kernel⟩
private def c44_17 : PLift (checkSub 40960000 51200000 5225 S44 32 17 5 16
    [] = true) :=
  ⟨by decide +kernel⟩
private def c44_18 : PLift (checkSub 40960000 51200000 5225 S44 32 18 6 15
    [(46950642, 5543, [2, 2, 5, 11, 31, 127]), (44711154, 5427, [2, 3, 3, 7, 7, 607])] = true) :=
  ⟨by decide +kernel⟩
private def c44_19 : PLift (checkSub 40960000 51200000 5225 S44 32 19 3 18
    [(50098195, 5761, [2, 3, 3, 7, 11, 229]), (45740243, 5426, [2, 3, 3, 3, 73, 401]), (50298163, 5782, [2, 2, 2, 3, 43, 149])] = true) :=
  ⟨by decide +kernel⟩
private def c44_20 : PLift (checkSub 40960000 51200000 5225 S44 32 20 12 9
    [(41300116, 5236, [2, 3, 3, 5, 11, 181]), (43493780, 5372, [2, 3, 3, 5, 11, 211])] = true) :=
  ⟨by decide +kernel⟩
private def c44_21 : PLift (checkSub 40960000 51200000 5225 S44 32 21 17 4
    [] = true) :=
  ⟨by decide +kernel⟩
private def c44_22 : PLift (checkSub 40960000 51200000 5225 S44 32 22 2 19
    [(48048406, 5656, [2, 3, 5, 7, 313]), (45753174, 5428, [2, 2, 2, 7, 61, 457]), (43513686, 5355, [2, 3, 3, 11, 43, 59])] = true) :=
  ⟨by decide +kernel⟩
private def c44_23 : PLift (checkSub 40960000 51200000 5225 S44 32 23 15 6
    [] = true) :=
  ⟨by decide +kernel⟩
private def c44_24 : PLift (checkSub 40960000 51200000 5225 S44 32 24 8 13
    [(48845592, 5703, [2, 3, 5, 19, 109]), (46606104, 5515, [2, 2, 2, 13, 19, 499]), (41980568, 5276, [2, 3, 3, 7, 23, 79]), (50938520, 5827, [2, 2, 5, 17, 31]), (44685208, 5451, [2, 2, 2, 11, 13, 103]), (41975768, 5228, [2, 3, 3, 7, 31, 251]), (42961592, 5347, [2, 2, 7, 53, 53]), (46942904, 5576, [2, 2, 3, 7, 19, 193]), (46148280, 5496, [2, 2, 3, 3, 19, 1231]), (43908792, 5388, [2, 3, 3, 5, 17, 239]), (43675320, 5395, [2, 2, 5, 13, 73]), (41368312, 5224, [2, 2, 3, 5, 53, 137]), (47856376, 5643, [2, 2, 2, 7, 23, 73]), (47187704, 5603, [2, 2, 3, 19, 439])] = true) :=
  ⟨by decide +kernel⟩
private def c44_25 : PLift (checkSub 40960000 51200000 5225 S44 32 25 29 24
    [(48191641, 5666, [2, 2, 5, 19, 103]), (46128281, 5534, [2, 3, 11, 29, 101]), (45875673, 5490, [2, 2, 3, 3, 19, 977]), (43636185, 5393, [2, 2, 2, 2, 7, 109]), (47135673, 5601, [2, 2, 2, 3, 41, 83])] = true) :=
  ⟨by decide +kernel⟩
private def c44_26 : PLift (checkSub 40960000 51200000 5225 S44 32 26 30 23
    [] = true) :=
  ⟨by decide +kernel⟩
private def c44_27 : PLift (checkSub 40960000 51200000 5225 S44 32 27 27 26
    [] = true) :=
  ⟨by decide +kernel⟩
private def c44_28 : PLift (checkSub 40960000 51200000 5225 S44 32 28 4 17
    [] = true) :=
  ⟨by decide +kernel⟩
private def c44_29 : PLift (checkSub 40960000 51200000 5225 S44 32 29 9 12
    [(48978973, 5713, [2, 2, 3, 7, 17, 17]), (41016349, 5149, [2, 3, 3, 17, 61, 67]), (45215389, 5389, [2, 3, 7, 7, 43, 131]), (44607837, 5449, [2, 2, 2, 5, 31, 59]), (46598493, 5550, [2, 3, 11, 19, 317]), (48837981, 5706, [2, 2, 3, 5, 53]), (46847325, 5562, [2, 2, 3, 5, 43, 173]), (47948157, 5649, [2, 2, 3, 5, 23, 61]), (45957501, 5517, [2, 3, 3, 11, 29, 53]), (45708669, 5445, [2, 3, 3, 3, 59, 389]), (43718013, 5385, [2, 2, 2, 3, 41, 227])] = true) :=
  ⟨by decide +kernel⟩
private def c44_30 : PLift (checkSub 40960000 51200000 5225 S44 32 30 26 27
    [(49472830, 5740, [2, 2, 3, 5, 5, 181]), (43500862, 5368, [2, 3, 5, 13, 719]), (49379518, 5732, [2, 2, 2, 11, 19, 59]), (46190334, 5520, [2, 3, 3, 7, 53, 73])] = true) :=
  ⟨by decide +kernel⟩
private def c44_31 : PLift (checkSub 40960000 51200000 5225 S44 32 31 7 14
    [] = true) :=
  ⟨by decide +kernel⟩
private lemma r44 (n : ℕ) (h0 : 40960000 < n) (h1 : n ≤ 51200000) : IsRepresentable n := by
  have hlt : n % 32 < 32 := Nat.mod_lt _ (by norm_num)
  interval_cases hm : n % 32
  · exact sub_sound c44_0.down n h0 h1 hm
  · exact sub_sound c44_1.down n h0 h1 hm
  · exact sub_sound c44_2.down n h0 h1 hm
  · exact sub_sound c44_3.down n h0 h1 hm
  · exact sub_sound c44_4.down n h0 h1 hm
  · exact sub_sound c44_5.down n h0 h1 hm
  · exact sub_sound c44_6.down n h0 h1 hm
  · exact sub_sound c44_7.down n h0 h1 hm
  · exact sub_sound c44_8.down n h0 h1 hm
  · exact sub_sound c44_9.down n h0 h1 hm
  · exact sub_sound c44_10.down n h0 h1 hm
  · exact sub_sound c44_11.down n h0 h1 hm
  · exact sub_sound c44_12.down n h0 h1 hm
  · exact sub_sound c44_13.down n h0 h1 hm
  · exact sub_sound c44_14.down n h0 h1 hm
  · exact sub_sound c44_15.down n h0 h1 hm
  · exact sub_sound c44_16.down n h0 h1 hm
  · exact sub_sound c44_17.down n h0 h1 hm
  · exact sub_sound c44_18.down n h0 h1 hm
  · exact sub_sound c44_19.down n h0 h1 hm
  · exact sub_sound c44_20.down n h0 h1 hm
  · exact sub_sound c44_21.down n h0 h1 hm
  · exact sub_sound c44_22.down n h0 h1 hm
  · exact sub_sound c44_23.down n h0 h1 hm
  · exact sub_sound c44_24.down n h0 h1 hm
  · exact sub_sound c44_25.down n h0 h1 hm
  · exact sub_sound c44_26.down n h0 h1 hm
  · exact sub_sound c44_27.down n h0 h1 hm
  · exact sub_sound c44_28.down n h0 h1 hm
  · exact sub_sound c44_29.down n h0 h1 hm
  · exact sub_sound c44_30.down n h0 h1 hm
  · exact sub_sound c44_31.down n h0 h1 hm
private def S45 : List (List (ℕ × ℕ × ℕ × ℕ) × Bool) :=
  [([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([(12, 0, 4096, 33554432)], true),
   ([(11, 1, 6144, 100644864), (12, 1, 12288, 402616320), (10, 1, 3072, 25156608)], true),
   ([(9, 2, 4608, 61286400), (10, 2, 9216, 245256192), (11, 2, 18432, 981245952), (12, 2, 36864, 3925426176), (8, 2, 2304, 15307776)], false),
   ([(13, 0, 8192, 134217728), (13, 1, 24576, 1610539008), (13, 2, 73728, 15702589440)], true),
   ([(8, 3, 6912, 141288192), (7, 3, 3456, 35254656), (9, 3, 13824, 565691904), (10, 3, 27648, 2263845888), (11, 3, 55296, 9057540096), (12, 3, 110592, 36234473472), (13, 3, 221184, 144946520064)], true),
   ([(6, 4, 5184, 79667712), (7, 4, 10368, 319915008), (8, 4, 20736, 1282148352), (5, 4, 2592, 19761408), (9, 4, 41472, 5133570048), (10, 4, 82944, 20544233472), (11, 4, 165888, 82196840448)], true),
   ([(5, 5, 7776, 178327008), (4, 5, 3888, 43876080), (6, 5, 15552, 718953408), (7, 5, 31104, 2887104384), (8, 5, 62208, 11570999040), (9, 5, 124416, 46329159168), (10, 5, 248832, 185406962688)], false),
   ([(14, 0, 16384, 536870912), (14, 1, 49152, 6442303488), (14, 2, 147456, 62812127232)], true),
   ([(3, 6, 5832, 95621472), (4, 6, 11664, 395222976), (5, 6, 23328, 1606366080), (2, 6, 2916, 22313232), (6, 6, 46656, 6476412672), (7, 6, 93312, 26007547392), (8, 6, 186624, 104233982976)], true),
   ([(2, 7, 8748, 200862828), (1, 7, 4374, 43044534), (3, 7, 17496, 860820696), (4, 7, 34992, 3558021552), (5, 7, 69984, 14461563744), (6, 7, 139968, 58305210048), (7, 7, 279936, 234138750336)], false)]
private def c45_0 : PLift (checkSub 51200000 64000000 5842 S45 16 0 0 5
    [(63109424, 6476, [2, 3, 11, 29, 107])] = true) :=
  ⟨by decide +kernel⟩
private def c45_1 : PLift (checkSub 51200000 64000000 5842 S45 16 1 5 0
    [(52475425, 5902, [2, 3, 3, 5, 17, 149]), (56954401, 6161, [2, 2, 2, 5, 5, 103]), (58512161, 6245, [2, 3, 3, 7, 11, 11]), (62105377, 6434, [2, 2, 5, 19, 37])] = true) :=
  ⟨by decide +kernel⟩
private def c45_2 : PLift (checkSub 51200000 64000000 5842 S45 16 2 6 15
    [] = true) :=
  ⟨by decide +kernel⟩
private def c45_3 : PLift (checkSub 51200000 64000000 5842 S45 16 3 3 2
    [] = true) :=
  ⟨by decide +kernel⟩
private def c45_4 : PLift (checkSub 51200000 64000000 5842 S45 16 4 12 9
    [(56951524, 6151, [2, 3, 7, 61, 79]), (61430500, 6379, [2, 2, 3, 7, 53, 89]), (62575252, 6459, [2, 2, 5, 23]), (56689044, 6096, [2, 2, 3, 11, 23, 313]), (52210068, 5895, [2, 3, 7, 29, 71]), (62216372, 6428, [2, 3, 5, 23, 349])] = true) :=
  ⟨by decide +kernel⟩
private def c45_5 : PLift (checkSub 51200000 64000000 5842 S45 16 5 1 4
    [(58491685, 6229, [2, 3, 3, 3, 13, 419]), (53459749, 5969, [2, 2, 7, 13, 53]), (62970661, 6473, [2, 2, 2, 2, 17, 457]), (62797925, 6470, [2, 3, 3, 5, 109]), (59037797, 6269, [2, 3, 5, 23, 131]), (60294485, 6330, [2, 2, 5, 5, 29, 67]), (55815509, 6098, [2, 2, 2, 3, 7, 239])] = true) :=
  ⟨by decide +kernel⟩
private def c45_6 : PLift (checkSub 51200000 64000000 5842 S45 16 6 2 3
    [(60485078, 6287, [2, 2, 3, 23, 43, 101])] = true) :=
  ⟨by decide +kernel⟩
private def c45_7 : PLift (checkSub 51200000 64000000 5842 S45 16 7 15 6
    [] = true) :=
  ⟨by decide +kernel⟩
private def c45_8 : PLift (checkSub 51200000 64000000 5842 S45 16 8 8 13
    [(54693272, 6019, [2, 2, 5, 23, 769]), (62601112, 6443, [2, 2, 2, 5, 37, 227]), (60946648, 6368, [2, 2, 2, 7, 7, 313]), (54949848, 5995, [2, 2, 2, 13, 37, 271]), (54522360, 5967, [2, 3, 3, 5, 11, 1129]), (63034360, 6464, [2, 2, 2, 11, 13, 317]), (58555384, 6127, [2, 3, 3, 29, 59, 73])] = true) :=
  ⟨by decide +kernel⟩
private def c45_9 : PLift (checkSub 51200000 64000000 5842 S45 16 9 13 8
    [(51442265, 5834, [2, 2, 2, 3, 29, 563])] = true) :=
  ⟨by decide +kernel⟩
private def c45_10 : PLift (checkSub 51200000 64000000 5842 S45 16 10 14 7
    [(59976938, 6260, [2, 2, 3, 23, 43, 101]), (56216810, 6107, [2, 3, 5, 23, 401])] = true) :=
  ⟨by decide +kernel⟩
private def c45_11 : PLift (checkSub 51200000 64000000 5842 S45 16 11 11 10
    [(58541851, 6246, [2, 2, 2, 5, 5, 131]), (63020827, 6481, [2, 3, 3, 7, 151])] = true) :=
  ⟨by decide +kernel⟩
private def c45_12 : PLift (checkSub 51200000 64000000 5842 S45 16 12 4 1
    [(55561484, 5779, [2, 2, 2, 11, 19, 3271]), (61068908, 6380, [2, 3, 3, 3, 7, 41])] = true) :=
  ⟨by decide +kernel⟩
private def c45_13 : PLift (checkSub 51200000 64000000 5842 S45 16 13 9 12
    [(59925197, 6317, [2, 3, 3, 23, 173]), (61915853, 6402, [2, 2, 2, 13, 19, 223]), (53999053, 5890, [2, 2, 2, 3, 47, 1741]), (58478029, 6241, [2, 2, 3, 7, 23, 29])] = true) :=
  ⟨by decide +kernel⟩
private def c45_14 : PLift (checkSub 51200000 64000000 5842 S45 16 14 10 11
    [(51652046, 5867, [2, 3, 3, 29, 43])] = true) :=
  ⟨by decide +kernel⟩
private def c45_15 : PLift (checkSub 51200000 64000000 5842 S45 16 15 7 14
    [(58754911, 6226, [2, 3, 5, 7, 23, 127])] = true) :=
  ⟨by decide +kernel⟩
private lemma r45 (n : ℕ) (h0 : 51200000 < n) (h1 : n ≤ 64000000) : IsRepresentable n := by
  have hlt : n % 16 < 16 := Nat.mod_lt _ (by norm_num)
  interval_cases hm : n % 16
  · exact sub_sound c45_0.down n h0 h1 hm
  · exact sub_sound c45_1.down n h0 h1 hm
  · exact sub_sound c45_2.down n h0 h1 hm
  · exact sub_sound c45_3.down n h0 h1 hm
  · exact sub_sound c45_4.down n h0 h1 hm
  · exact sub_sound c45_5.down n h0 h1 hm
  · exact sub_sound c45_6.down n h0 h1 hm
  · exact sub_sound c45_7.down n h0 h1 hm
  · exact sub_sound c45_8.down n h0 h1 hm
  · exact sub_sound c45_9.down n h0 h1 hm
  · exact sub_sound c45_10.down n h0 h1 hm
  · exact sub_sound c45_11.down n h0 h1 hm
  · exact sub_sound c45_12.down n h0 h1 hm
  · exact sub_sound c45_13.down n h0 h1 hm
  · exact sub_sound c45_14.down n h0 h1 hm
  · exact sub_sound c45_15.down n h0 h1 hm
private def S46 : List (List (ℕ × ℕ × ℕ × ℕ) × Bool) :=
  [([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([(12, 0, 4096, 33554432)], true),
   ([(11, 1, 6144, 100644864), (12, 1, 12288, 402616320), (10, 1, 3072, 25156608)], true),
   ([(10, 2, 9216, 245256192), (9, 2, 4608, 61286400), (11, 2, 18432, 981245952), (12, 2, 36864, 3925426176)], false),
   ([(13, 0, 8192, 134217728), (13, 1, 24576, 1610539008), (13, 2, 73728, 15702589440)], true),
   ([(8, 3, 6912, 141288192), (9, 3, 13824, 565691904), (7, 3, 3456, 35254656), (10, 3, 27648, 2263845888), (11, 3, 55296, 9057540096), (12, 3, 110592, 36234473472), (13, 3, 221184, 144946520064)], true),
   ([(6, 4, 5184, 79667712), (7, 4, 10368, 319915008), (8, 4, 20736, 1282148352), (9, 4, 41472, 5133570048), (10, 4, 82944, 20544233472), (5, 4, 2592, 19761408), (11, 4, 165888, 82196840448)], true),
   ([(5, 5, 7776, 178327008), (6, 5, 15552, 718953408), (4, 5, 3888, 43876080), (7, 5, 31104, 2887104384), (8, 5, 62208, 11570999040), (9, 5, 124416, 46329159168), (10, 5, 248832, 185406962688)], false),
   ([(14, 0, 16384, 536870912), (14, 1, 49152, 6442303488), (14, 2, 147456, 62812127232)], true),
   ([(3, 6, 5832, 95621472), (4, 6, 11664, 395222976), (5, 6, 23328, 1606366080), (6, 6, 46656, 6476412672), (2, 6, 2916, 22313232), (7, 6, 93312, 26007547392), (8, 6, 186624, 104233982976)], true),
   ([(2, 7, 8748, 200862828), (1, 7, 4374, 43044534), (3, 7, 17496, 860820696), (4, 7, 34992, 3558021552), (5, 7, 69984, 14461563744), (6, 7, 139968, 58305210048), (7, 7, 279936, 234138750336)], false),
   ([(15, 0, 32768, 2147483648), (15, 1, 98304, 25769508864), (15, 2, 294912, 251252047872)], true)]
private def c46_0 : PLift (checkSub 64000000 80000000 6532 S46 32 0 0 21
    [] = true) :=
  ⟨by decide +kernel⟩
private def c46_1 : PLift (checkSub 64000000 80000000 6532 S46 32 1 21 0
    [(70391329, 6850, [2, 2, 3, 7, 131]), (74870305, 7065, [2, 2, 5, 5, 5, 5]), (75163617, 7053, [2, 3, 5, 23, 797]), (70684641, 6861, [2, 3, 5, 19, 137])] = true) :=
  ⟨by decide +kernel⟩
private def c46_2 : PLift (checkSub 64000000 80000000 6532 S46 32 2 22 31
    [(70518082, 6856, [2, 3, 7, 7, 7, 7]), (74997058, 7060, [2, 2, 3, 3, 47, 139]), (79242978, 7131, [2, 3, 3, 11, 53, 283]), (65806050, 6620, [2, 2, 2, 5, 17, 107])] = true) :=
  ⟨by decide +kernel⟩
private def c46_3 : PLift (checkSub 64000000 80000000 6532 S46 32 3 19 2
    [] = true) :=
  ⟨by decide +kernel⟩
private def c46_4 : PLift (checkSub 64000000 80000000 6532 S46 32 4 28 25
    [] = true) :=
  ⟨by decide +kernel⟩
private def c46_5 : PLift (checkSub 64000000 80000000 6532 S46 32 5 1 20
    [(72093989, 6845, [2, 3, 7, 59, 733]), (78868773, 7194, [2, 2, 3, 13, 19, 419]), (70906149, 6873, [2, 2, 2, 3, 37, 59]), (67615013, 6706, [2, 2, 2, 11, 43, 43]), (74389797, 7041, [2, 2, 3, 13, 191]), (66427173, 6654, [2, 3, 7, 13, 31]), (65647525, 6586, [2, 2, 3, 17, 43, 67]), (79582117, 7282, [2, 2, 2, 3, 17, 109]), (66145189, 6637, [2, 3, 3, 11, 373]), (70126501, 6817, [2, 2, 3, 3, 59, 199])] = true) :=
  ⟨by decide +kernel⟩
private def c46_6 : PLift (checkSub 64000000 80000000 6532 S46 32 6 18 3
    [] = true) :=
  ⟨by decide +kernel⟩
private def c46_7 : PLift (checkSub 64000000 80000000 6532 S46 32 7 31 22
    [] = true) :=
  ⟨by decide +kernel⟩
private def c46_8 : PLift (checkSub 64000000 80000000 6532 S46 32 8 24 29
    [] = true) :=
  ⟨by decide +kernel⟩
private def c46_9 : PLift (checkSub 64000000 80000000 6532 S46 32 9 13 8
    [] = true) :=
  ⟨by decide +kernel⟩
private def c46_10 : PLift (checkSub 64000000 80000000 6532 S46 32 10 14 7
    [(78131466, 7203, [2, 3, 7, 83, 89]), (73652490, 6987, [2, 3, 5, 31, 461]), (66442538, 6647, [2, 2, 3, 7, 23, 89]), (79189290, 7255, [2, 2, 5, 7, 17, 101]), (70921514, 6872, [2, 3, 11, 13, 103]), (65752362, 6615, [2, 2, 3, 3, 19, 173]), (65159338, 6583, [2, 2, 3, 3, 11, 401]), (78596266, 7219, [2, 3, 11, 67, 97]), (66838954, 6664, [2, 3, 3, 7, 23, 79]), (71317930, 6884, [2, 2, 7, 43, 197]), (70321642, 6847, [2, 2, 2, 3, 3, 41]), (74800618, 7015, [2, 2, 3, 17, 37, 131])] = true) :=
  ⟨by decide +kernel⟩
private def c46_11 : PLift (checkSub 64000000 80000000 6532 S46 32 11 11 10
    [] = true) :=
  ⟨by decide +kernel⟩
private def c46_12 : PLift (checkSub 64000000 80000000 6532 S46 32 12 20 1
    [(76633612, 7132, [2, 3, 11, 11, 467]), (72154636, 6916, [2, 3, 5, 11, 29, 43]), (73477388, 6932, [2, 3, 7, 29, 1151]), (65439372, 6603, [2, 2, 3, 5, 7, 103]), (69918348, 6816, [2, 2, 3, 3, 61, 107]), (65990700, 6588, [2, 3, 3, 3, 17, 971]), (79427628, 7264, [2, 2, 7, 23, 439]), (78717100, 7227, [2, 2, 5, 11, 29, 59]), (65280172, 6592, [2, 2, 3, 3, 11, 257]), (72558508, 6955, [2, 2, 3, 7, 47]), (68079532, 6727, [2, 3, 3, 17, 23, 29]), (73418092, 6991, [2, 3, 3, 17, 19, 19]), (68939116, 6776, [2, 2, 2, 5, 13, 137])] = true) :=
  ⟨by decide +kernel⟩
private def c46_13 : PLift (checkSub 64000000 80000000 6532 S46 32 13 25 28
    [] = true) :=
  ⟨by decide +kernel⟩
private def c46_14 : PLift (checkSub 64000000 80000000 6532 S46 32 14 10 11
    [] = true) :=
  ⟨by decide +kernel⟩
private def c46_15 : PLift (checkSub 64000000 80000000 6532 S46 32 15 23 30
    [] = true) :=
  ⟨by decide +kernel⟩
private def c46_16 : PLift (checkSub 64000000 80000000 6532 S46 32 16 16 5
    [(74850352, 7064, [2, 2, 5, 11, 17]), (79329328, 7267, [2, 2, 3, 7, 13, 109]), (74073712, 6988, [2, 3, 3, 5, 61, 151]), (69594736, 6811, [2, 2, 2, 3, 5, 113]), (75753328, 7099, [2, 2, 2, 3, 13, 523]), (71274352, 6888, [2, 2, 5, 31, 179]), (76408560, 7128, [2, 2, 3, 3, 23, 241]), (71929584, 6900, [2, 3, 11, 47, 167])] = true) :=
  ⟨by decide +kernel⟩
private def c46_17 : PLift (checkSub 64000000 80000000 6532 S46 32 17 5 16
    [] = true) :=
  ⟨by decide +kernel⟩
private def c46_18 : PLift (checkSub 64000000 80000000 6532 S46 32 18 6 15
    [(70464402, 6844, [2, 2, 2, 5, 71, 73]), (74943378, 7059, [2, 3, 11, 37, 83]), (72348370, 6935, [2, 2, 5, 5, 5, 421]), (67869394, 6724, [2, 2, 3, 19, 239])] = true) :=
  ⟨by decide +kernel⟩
private def c46_19 : PLift (checkSub 64000000 80000000 6532 S46 32 19 3 18
    [] = true) :=
  ⟨by decide +kernel⟩
private def c46_20 : PLift (checkSub 64000000 80000000 6532 S46 32 20 12 9
    [(76147092, 7112, [2, 2, 2, 7, 19, 263])] = true) :=
  ⟨by decide +kernel⟩
private def c46_21 : PLift (checkSub 64000000 80000000 6532 S46 32 21 17 4
    [] = true) :=
  ⟨by decide +kernel⟩
private def c46_22 : PLift (checkSub 64000000 80000000 6532 S46 32 22 2 19
    [] = true) :=
  ⟨by decide +kernel⟩
private def c46_23 : PLift (checkSub 64000000 80000000 6532 S46 32 23 15 6
    [] = true) :=
  ⟨by decide +kernel⟩
private def c46_24 : PLift (checkSub 64000000 80000000 6532 S46 32 24 8 13
    [(79889944, 7264, [2, 2, 2, 3, 37, 839]), (66453016, 6656, [2, 2, 2, 5, 71]), (68130200, 6720, [2, 2, 2, 5, 19, 521]), (72609176, 6935, [2, 3, 11, 37, 193]), (72865752, 6948, [2, 3, 5, 7, 7, 311]), (68386776, 6752, [2, 2, 2, 11, 67]), (73016184, 6879, [2, 3, 3, 3, 19, 1987]), (67044216, 6663, [2, 3, 3, 3, 13, 647]), (74048376, 7023, [2, 3, 3, 3, 13, 97]), (69569400, 6760, [2, 2, 5, 19, 37, 73]), (68537208, 6675, [2, 2, 3, 13, 31, 353]), (76101880, 7096, [2, 2, 3, 3, 59, 271]), (74830840, 7063, [2, 3, 3, 7, 43]), (70351864, 6847, [2, 3, 3, 19, 97]), (76471288, 7135, [2, 3, 3, 7, 19, 47])] = true) :=
  ⟨by decide +kernel⟩
private def c46_25 : PLift (checkSub 64000000 80000000 6532 S46 32 25 29 24
    [(68545465, 6757, [2, 3, 3, 5, 19, 37])] = true) :=
  ⟨by decide +kernel⟩
private def c46_26 : PLift (checkSub 64000000 80000000 6532 S46 32 26 30 23
    [] = true) :=
  ⟨by decide +kernel⟩
private def c46_27 : PLift (checkSub 64000000 80000000 6532 S46 32 27 27 26
    [] = true) :=
  ⟨by decide +kernel⟩
private def c46_28 : PLift (checkSub 64000000 80000000 6532 S46 32 28 4 17
    [(66974844, 6675, [2, 2, 2, 3, 37, 163]), (64455420, 6555, [2, 2, 3, 3, 5, 37]), (68934396, 6699, [2, 2, 3, 3, 61, 739])] = true) :=
  ⟨by decide +kernel⟩
private def c46_29 : PLift (checkSub 64000000 80000000 6532 S46 32 29 9 12
    [(79982877, 7302, [2, 3, 3, 3, 11, 13]), (70029597, 6826, [2, 2, 7, 13, 389]), (65550621, 6609, [2, 2, 3, 3, 23, 43]), (75503901, 7077, [2, 3, 3, 11, 41, 47]), (71681821, 6913, [2, 2, 3, 7, 11]), (67700509, 6713, [2, 2, 2, 2, 19, 353]), (67202845, 6685, [2, 3, 3, 5, 5, 383]), (71864733, 6801, [2, 2, 3, 13, 37, 431]), (79827357, 7274, [2, 2, 5, 7, 31, 107]), (75348381, 7077, [2, 3, 3, 29, 433]), (67385757, 6698, [2, 2, 5, 5, 23, 41])] = true) :=
  ⟨by decide +kernel⟩
private def c46_30 : PLift (checkSub 64000000 80000000 6532 S46 32 30 26 27
    [] = true) :=
  ⟨by decide +kernel⟩
private def c46_31 : PLift (checkSub 64000000 80000000 6532 S46 32 31 7 14
    [] = true) :=
  ⟨by decide +kernel⟩
private lemma r46 (n : ℕ) (h0 : 64000000 < n) (h1 : n ≤ 80000000) : IsRepresentable n := by
  have hlt : n % 32 < 32 := Nat.mod_lt _ (by norm_num)
  interval_cases hm : n % 32
  · exact sub_sound c46_0.down n h0 h1 hm
  · exact sub_sound c46_1.down n h0 h1 hm
  · exact sub_sound c46_2.down n h0 h1 hm
  · exact sub_sound c46_3.down n h0 h1 hm
  · exact sub_sound c46_4.down n h0 h1 hm
  · exact sub_sound c46_5.down n h0 h1 hm
  · exact sub_sound c46_6.down n h0 h1 hm
  · exact sub_sound c46_7.down n h0 h1 hm
  · exact sub_sound c46_8.down n h0 h1 hm
  · exact sub_sound c46_9.down n h0 h1 hm
  · exact sub_sound c46_10.down n h0 h1 hm
  · exact sub_sound c46_11.down n h0 h1 hm
  · exact sub_sound c46_12.down n h0 h1 hm
  · exact sub_sound c46_13.down n h0 h1 hm
  · exact sub_sound c46_14.down n h0 h1 hm
  · exact sub_sound c46_15.down n h0 h1 hm
  · exact sub_sound c46_16.down n h0 h1 hm
  · exact sub_sound c46_17.down n h0 h1 hm
  · exact sub_sound c46_18.down n h0 h1 hm
  · exact sub_sound c46_19.down n h0 h1 hm
  · exact sub_sound c46_20.down n h0 h1 hm
  · exact sub_sound c46_21.down n h0 h1 hm
  · exact sub_sound c46_22.down n h0 h1 hm
  · exact sub_sound c46_23.down n h0 h1 hm
  · exact sub_sound c46_24.down n h0 h1 hm
  · exact sub_sound c46_25.down n h0 h1 hm
  · exact sub_sound c46_26.down n h0 h1 hm
  · exact sub_sound c46_27.down n h0 h1 hm
  · exact sub_sound c46_28.down n h0 h1 hm
  · exact sub_sound c46_29.down n h0 h1 hm
  · exact sub_sound c46_30.down n h0 h1 hm
  · exact sub_sound c46_31.down n h0 h1 hm
private def S47 : List (List (ℕ × ℕ × ℕ × ℕ) × Bool) :=
  [([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([], false),
   ([(12, 0, 4096, 33554432)], true),
   ([(11, 1, 6144, 100644864), (12, 1, 12288, 402616320), (10, 1, 3072, 25156608)], true),
   ([(10, 2, 9216, 245256192), (9, 2, 4608, 61286400), (11, 2, 18432, 981245952), (12, 2, 36864, 3925426176)], false),
   ([(13, 0, 8192, 134217728), (13, 1, 24576, 1610539008), (13, 2, 73728, 15702589440)], true),
   ([(8, 3, 6912, 141288192), (9, 3, 13824, 565691904), (10, 3, 27648, 2263845888), (7, 3, 3456, 35254656), (11, 3, 55296, 9057540096), (12, 3, 110592, 36234473472), (13, 3, 221184, 144946520064)], true),
   ([(7, 4, 10368, 319915008), (6, 4, 5184, 79667712), (8, 4, 20736, 1282148352), (9, 4, 41472, 5133570048), (10, 4, 82944, 20544233472), (11, 4, 165888, 82196840448), (12, 4, 331776, 328827174912)], true),
   ([(5, 5, 7776, 178327008), (6, 5, 15552, 718953408), (4, 5, 3888, 43876080), (7, 5, 31104, 2887104384), (8, 5, 62208, 11570999040), (9, 5, 124416, 46329159168), (10, 5, 248832, 185406962688)], false),
   ([(14, 0, 16384, 536870912), (14, 1, 49152, 6442303488), (14, 2, 147456, 62812127232)], true),
   ([(3, 6, 5832, 95621472), (4, 6, 11664, 395222976), (5, 6, 23328, 1606366080), (6, 6, 46656, 6476412672), (7, 6, 93312, 26007547392), (8, 6, 186624, 104233982976), (2, 6, 2916, 22313232)], true),
   ([(2, 7, 8748, 200862828), (3, 7, 17496, 860820696), (1, 7, 4374, 43044534), (4, 7, 34992, 3558021552), (5, 7, 69984, 14461563744), (6, 7, 139968, 58305210048), (7, 7, 279936, 234138750336)], false),
   ([(15, 0, 32768, 2147483648), (15, 1, 98304, 25769508864), (15, 2, 294912, 251252047872)], true)]
private def c47_0 : PLift (checkSub 80000000 100000000 7303 S47 32 0 0 21
    [(80863360, 7300, [2, 3, 5, 47, 661]), (98779264, 8104, [2, 2, 3, 19, 29, 41]), (97659520, 8059, [2, 2, 2, 3, 23, 439]), (84419104, 7495, [2, 3, 7, 11, 347]), (90391072, 7760, [2, 2, 2, 11, 19, 41]), (80093536, 7307, [2, 2, 2, 2, 19, 29]), (98009440, 8027, [2, 2, 2, 5, 23, 1483]), (84572512, 7495, [2, 3, 3, 29, 601]), (94650208, 7891, [2, 2, 3, 3, 43, 809])] = true) :=
  ⟨by decide +kernel⟩
private def c47_1 : PLift (checkSub 80000000 100000000 7303 S47 32 1 21 0
    [(97361473, 7954, [2, 2, 3, 19, 29, 373]), (90010049, 7733, [2, 3, 3, 3, 19, 307]), (86094273, 7554, [2, 2, 3, 3, 17, 823]), (85531073, 7493, [2, 3, 7, 79, 397]), (81615297, 7353, [2, 2, 3, 5, 41, 211]), (99531201, 8145, [2, 2, 2, 3, 23, 43]), (89829985, 7730, [2, 2, 5, 5, 5, 409]), (94308961, 7897, [2, 2, 3, 3, 41, 521]), (84326241, 7481, [2, 2, 5, 13, 13, 113]), (83060705, 7441, [2, 2, 2, 7, 11, 19]), (97355745, 8050, [2, 2, 5, 29, 269]), (92876769, 7830, [2, 3, 3, 11, 41, 113]), (96497633, 8018, [2, 2, 3, 3, 17, 113])] = true) :=
  ⟨by decide +kernel⟩
private def c47_2 : PLift (checkSub 80000000 100000000 7303 S47 32 2 22 31
    [] = true) :=
  ⟨by decide +kernel⟩
private def c47_3 : PLift (checkSub 80000000 100000000 7303 S47 32 3 19 2
    [] = true) :=
  ⟨by decide +kernel⟩
private def c47_4 : PLift (checkSub 80000000 100000000 7303 S47 32 4 28 25
    [(80408580, 7308, [2, 3, 7, 7, 13, 79]), (98324484, 8076, [2, 3, 11, 11, 683]), (84887556, 7500, [2, 3, 7, 19, 647]), (84929124, 7523, [2, 2, 2, 7, 7, 101])] = true) :=
  ⟨by decide +kernel⟩
private def c47_5 : PLift (checkSub 80000000 100000000 7303 S47 32 5 1 20
    [(91665669, 7665, [2, 2, 3, 11, 139, 193]), (87186693, 7605, [2, 3, 11, 17, 389]), (86178181, 7569, [2, 2, 7, 11, 11, 73]), (93411205, 7885, [2, 3, 5, 31, 167]), (97890181, 8053, [2, 3, 3, 13, 19, 139]), (97022533, 8034, [2, 2, 2, 2, 31, 421]), (92543557, 7841, [2, 2, 7, 7, 11, 151]), (92085573, 7386, [2, 2, 3, 17, 19, 2647]), (80394181, 7321, [2, 2, 2, 3, 5, 19]), (98310085, 8090, [2, 2, 5, 31, 229]), (80102437, 7294, [2, 3, 5, 17, 593]), (98018341, 8082, [2, 2, 2, 7, 7, 113]), (83461669, 7458, [2, 2, 2, 2, 23, 89]), (96898597, 8029, [2, 3, 5, 5, 37, 37]), (96735525, 7969, [2, 2, 7, 41, 1291]), (87126309, 7326, [2, 3, 3, 3, 67, 1831]), (90001701, 7681, [2, 2, 5, 5, 79, 191]), (90556581, 7770, [2, 2, 3, 3, 31]), (94390437, 7893, [2, 3, 5, 7, 7, 643]), (82310053, 7318, [2, 3, 11, 23, 1307]), (88724389, 7654, [2, 3, 3, 7, 67, 101]), (93203365, 7881, [2, 2, 2, 2, 11, 239]), (86789029, 7597, [2, 3, 7, 23, 229])] = true) :=
  ⟨by decide +kernel⟩
private def c47_6 : PLift (checkSub 80000000 100000000 7303 S47 32 6 18 3
    [(94565478, 7940, [2, 2, 2, 2, 11, 23])] = true) :=
  ⟨by decide +kernel⟩
private def c47_7 : PLift (checkSub 80000000 100000000 7303 S47 32 7 31 22
    [(93564999, 7722, [2, 3, 3, 11, 83, 251]), (89086023, 7674, [2, 3, 7, 11, 23, 71]), (97862983, 8061, [2, 2, 2, 7, 47, 151]), (94503751, 7933, [2, 2, 2, 3, 19, 239])] = true) :=
  ⟨by decide +kernel⟩
private def c47_8 : PLift (checkSub 80000000 100000000 7303 S47 32 8 24 29
    [(83915592, 7479, [2, 3, 5, 7, 7, 11]), (89887560, 7740, [2, 3, 5, 7, 11, 13]), (86569800, 7595, [2, 2, 2, 5, 29, 41]), (94581576, 7912, [2, 2, 7, 11, 17, 131]), (91472584, 7735, [2, 3, 3, 7, 11, 1249]), (95951560, 7975, [2, 3, 5, 7, 19, 139]), (86266984, 7531, [2, 2, 2, 3, 47, 1061]), (84939880, 7520, [2, 2, 2, 5, 13, 227]), (90911848, 7768, [2, 2, 3, 11, 43, 71]), (83273448, 7428, [2, 3, 3, 17, 41, 41]), (87752424, 7648, [2, 2, 2, 11, 11, 19]), (88262632, 7663, [2, 3, 5, 17, 19, 19]), (93767656, 7872, [2, 2, 2, 11, 41, 227])] = true) :=
  ⟨by decide +kernel⟩
private def c47_9 : PLift (checkSub 80000000 100000000 7303 S47 32 9 13 8
    [(80004809, 7274, [2, 2, 2, 3, 47, 569]), (97920713, 8009, [2, 2, 3, 3, 31, 1531]), (93441737, 7838, [2, 3, 3, 5, 73, 197]), (93045193, 7850, [2, 2, 2, 13, 61, 97]), (87446473, 7558, [2, 3, 3, 3, 97, 337]), (97828137, 8074, [2, 2, 2, 5, 11, 109]), (80319657, 7317, [2, 3, 7, 7, 53]), (98235561, 8082, [2, 2, 3, 19, 31, 37]), (93756585, 7882, [2, 2, 2, 5, 31, 461]), (85823401, 7477, [2, 3, 11, 23, 1297]), (92415337, 7846, [2, 3, 3, 19, 233]), (89056105, 7682, [2, 2, 5, 7, 17, 227]), (93535081, 7809, [2, 2, 2, 11, 19, 1237]), (86913257, 7609, [2, 2, 5, 17, 211]), (91392233, 7790, [2, 3, 7, 23, 383])] = true) :=
  ⟨by decide +kernel⟩
private def c47_10 : PLift (checkSub 80000000 100000000 7303 S47 32 10 14 7
    [(96047370, 7920, [2, 3, 3, 5, 71, 307]), (87421194, 7607, [2, 2, 7, 23, 971]), (97576330, 8059, [2, 3, 3, 3, 7, 421]), (84139402, 7479, [2, 2, 5, 13, 13, 71]), (84917578, 7495, [2, 2, 3, 13, 41, 103]), (91837642, 7816, [2, 3, 3, 3, 7, 547]), (84063274, 7480, [2, 3, 7, 7, 13, 37]), (88708138, 7687, [2, 2, 3, 7, 7, 131]), (91901482, 7816, [2, 3, 7, 17, 379]), (96546346, 8012, [2, 2, 2, 7, 31, 151]), (95638826, 7931, [2, 3, 5, 5, 79, 109]), (84358442, 7499, [2, 3, 5, 17, 19]), (96597290, 8020, [2, 2, 5, 5, 17, 71]), (90322218, 7684, [2, 2, 7, 7, 7, 1283]), (90764586, 7767, [2, 2, 3, 3, 23, 337]), (82201898, 7352, [2, 3, 3, 31, 43, 47]), (88837418, 7668, [2, 2, 7, 13, 29, 61]), (83160362, 7412, [2, 2, 3, 17, 47, 79]), (95243562, 7959, [2, 2, 3, 5, 11, 347]), (94801194, 7947, [2, 3, 3, 3, 7, 193]), (85803178, 7111, [2, 2, 3, 23, 43, 839]), (81324202, 7351, [2, 2, 3, 7, 41, 79]), (99240106, 8127, [2, 2, 2, 7, 37, 83]), (86312874, 7419, [2, 3, 3, 3, 37, 1879]), (82479018, 7131, [2, 3, 3, 3, 41, 2803])] = true) :=
  ⟨by decide +kernel⟩
private def c47_11 : PLift (checkSub 80000000 100000000 7303 S47 32 11 11 10
    [(93028683, 7821, [2, 2, 3, 11, 89, 109]), (96282283, 7918, [2, 2, 3, 23, 47, 173]), (91803307, 7822, [2, 2, 3, 19, 139])] = true) :=
  ⟨by decide +kernel⟩
private def c47_12 : PLift (checkSub 80000000 100000000 7303 S47 32 12 20 1
    [(90441484, 7691, [2, 2, 7, 43, 1427]), (82700044, 7392, [2, 2, 7, 23, 1151]), (85962508, 7560, [2, 2, 2, 2, 23, 641]), (96136972, 7979, [2, 2, 5, 5, 17, 379]), (89704076, 7731, [2, 2, 2, 5, 5, 277]), (87189132, 7624, [2, 2, 2, 2, 5, 61]), (94183052, 7920, [2, 2, 7, 7, 7, 71]), (91668108, 7816, [2, 2, 2, 2, 13, 179]), (80334220, 7307, [2, 2, 5, 5, 5, 499]), (92278156, 7840, [2, 2, 3, 19, 367]), (98250124, 8080, [2, 2, 3, 17, 37, 43]), (80776588, 7303, [2, 3, 3, 11, 31, 127]), (98692492, 8095, [2, 3, 3, 3, 17, 439]), (91820076, 7815, [2, 3, 7, 61, 83]), (85043500, 7515, [2, 2, 5, 23, 727]), (95801772, 7984, [2, 2, 5, 17, 557]), (85304172, 7503, [2, 3, 5, 7, 13, 317]), (80782572, 7275, [2, 2, 3, 3, 41, 947]), (98698476, 8011, [2, 2, 5, 5, 37, 659]), (85261548, 7536, [2, 2, 3, 3, 7, 311]), (85183468, 7475, [2, 2, 2, 11, 67, 233])] = true) :=
  ⟨by decide +kernel⟩
private def c47_13 : PLift (checkSub 80000000 100000000 7303 S47 32 13 25 28
    [] = true) :=
  ⟨by decide +kernel⟩
private def c47_14 : PLift (checkSub 80000000 100000000 7303 S47 32 14 10 11
    [(80613902, 7331, [2, 3, 7, 53]), (98529806, 8099, [2, 3, 3, 3, 11, 241]), (94050830, 7911, [2, 2, 2, 11, 19, 107]), (81041070, 7348, [2, 2, 2, 2, 11, 313]), (98956974, 8112, [2, 3, 3, 29, 487]), (85464750, 7467, [2, 3, 5, 5, 7, 1747]), (96827054, 8012, [2, 2, 3, 3, 17, 887]), (92348078, 7844, [2, 2, 2, 3, 37, 67]), (80985774, 7300, [2, 2, 2, 7, 19, 991]), (98901678, 8119, [2, 2, 2, 2, 13, 137]), (94477998, 7927, [2, 2, 2, 2, 29, 487]), (94963630, 7948, [2, 2, 3, 17, 17, 61]), (82749358, 7408, [2, 3, 3, 19, 19, 67])] = true) :=
  ⟨by decide +kernel⟩
private def c47_15 : PLift (checkSub 80000000 100000000 7303 S47 32 15 23 30
    [] = true) :=
  ⟨by decide +kernel⟩
private def c47_16 : PLift (checkSub 80000000 100000000 7303 S47 32 16 16 5
    [(84168720, 7475, [2, 2, 5, 29, 619]), (90140688, 7743, [2, 3, 7, 13, 17, 23]), (86755216, 7591, [2, 3, 3, 5, 13, 277]), (82276240, 7395, [2, 2, 5, 5, 13, 193]), (89134672, 7704, [2, 2, 5, 5, 11, 101]), (90405328, 7639, [2, 3, 11, 59, 739]), (88469616, 7664, [2, 2, 2, 11, 47, 89]), (87492336, 7635, [2, 2, 3, 13, 19, 19]), (97502960, 8015, [2, 3, 5, 37, 1033]), (91530992, 7811, [2, 2, 3, 3, 13, 37]), (93023984, 7872, [2, 2, 2, 2, 17, 277]), (87052016, 7611, [2, 2, 2, 5, 13, 317]), (83013360, 7432, [2, 2, 5, 23, 359])] = true) :=
  ⟨by decide +kernel⟩
private def c47_17 : PLift (checkSub 80000000 100000000 7303 S47 32 17 5 16
    [(88453489, 7674, [2, 2, 2, 7, 7, 311]), (94070001, 7833, [2, 2, 3, 3, 61, 929])] = true) :=
  ⟨by decide +kernel⟩
private def c47_18 : PLift (checkSub 80000000 100000000 7303 S47 32 18 6 15
    [(83815314, 7440, [2, 3, 3, 7, 11, 569])] = true) :=
  ⟨by decide +kernel⟩
private def c47_19 : PLift (checkSub 80000000 100000000 7303 S47 32 19 3 18
    [] = true) :=
  ⟨by decide +kernel⟩
private def c47_20 : PLift (checkSub 80000000 100000000 7303 S47 32 20 12 9
    [(96606228, 8016, [2, 2, 3, 11, 29, 59]), (95047828, 7951, [2, 3, 11, 43, 79]), (90568852, 7759, [2, 3, 5, 11, 19, 43]), (80491156, 7324, [2, 3, 3, 17, 109]), (98407060, 8092, [2, 3, 5, 11, 577]), (84404628, 7483, [2, 2, 7, 37, 401]), (93185428, 7840, [2, 2, 3, 7, 47, 251]), (92029556, 7775, [2, 3, 3, 3, 23, 1093]), (96508532, 8016, [2, 2, 7, 23, 199]), (90739444, 7759, [2, 3, 7, 47, 223]), (86260468, 7579, [2, 2, 3, 7, 23, 53])] = true) :=
  ⟨by decide +kernel⟩
private def c47_21 : PLift (checkSub 80000000 100000000 7303 S47 32 21 17 4
    [(93646101, 7878, [2, 3, 3, 3, 41, 251]), (97862805, 8074, [2, 2, 7, 13, 227]), (80613781, 7314, [2, 2, 2, 13, 23, 157]), (98529685, 8097, [2, 2, 5, 11, 13, 67]), (99649429, 8125, [2, 3, 3, 17, 29, 71]), (81733525, 7345, [2, 2, 3, 5, 71, 191]), (95170453, 7957, [2, 3, 7, 13, 373]), (91527253, 7777, [2, 2, 3, 13, 71, 73]), (90407509, 7702, [2, 3, 3, 11, 31, 233]), (94886485, 7922, [2, 2, 2, 5, 37, 509]), (96846709, 7918, [2, 3, 7, 7, 41, 233]), (95322997, 7969, [2, 2, 3, 5, 19, 61]), (90844021, 7777, [2, 2, 3, 3, 59, 59]), (92367733, 7825, [2, 2, 3, 3, 17, 859]), (90132725, 7745, [2, 2, 3, 5, 11, 241]), (84693237, 7514, [2, 2, 5, 5, 67]), (94611701, 7938, [2, 2, 2, 2, 29, 211]), (89172213, 7710, [2, 3, 3, 19, 29]), (89777653, 7698, [2, 2, 2, 7, 19, 839]), (95376373, 7961, [2, 2, 2, 11, 43, 83])] = true) :=
  ⟨by decide +kernel⟩
private def c47_22 : PLift (checkSub 80000000 100000000 7303 S47 32 22 2 19
    [(92651638, 7852, [2, 2, 3, 3, 23, 211]), (97130614, 7999, [2, 2, 3, 7, 13, 1061])] = true) :=
  ⟨by decide +kernel⟩
private def c47_23 : PLift (checkSub 80000000 100000000 7303 S47 32 23 15 6
    [(94229463, 6825, [2, 3, 3, 3, 97, 4651]), (89750487, 7734, [2, 2, 3, 3, 5, 179]), (95699127, 7973, [2, 2, 5, 11, 37, 43]), (82262199, 7353, [2, 3, 7, 17, 23, 71])] = true) :=
  ⟨by decide +kernel⟩
private def c47_24 : PLift (checkSub 80000000 100000000 7303 S47 32 24 8 13
    [(81567256, 7371, [2, 2, 2, 5, 11, 167]), (87539224, 7564, [2, 3, 3, 17, 17, 331]), (99483160, 8139, [2, 2, 2, 7, 37, 59]), (94725912, 7939, [2, 2, 5, 5, 7, 269]), (81288984, 7315, [2, 2, 7, 7, 29, 181]), (99204888, 8004, [2, 3, 3, 23, 73, 103]), (80884888, 7336, [2, 2, 3, 7, 29, 67]), (98800792, 8095, [2, 3, 11, 61, 127]), (84244120, 7480, [2, 2, 3, 5, 41, 131]), (88723096, 7660, [2, 3, 11, 19, 569]), (96931224, 8032, [2, 2, 2, 7, 11, 269]), (90959256, 7680, [2, 2, 2, 3, 47, 2207]), (96778456, 7996, [2, 3, 5, 7, 47, 89]), (93419224, 7851, [2, 2, 2, 13, 37, 251]), (88940248, 7688, [2, 2, 7, 17, 601]), (88089208, 7555, [2, 2, 3, 17, 53, 229]), (83610232, 7444, [2, 3, 5, 5, 5, 659]), (83798904, 7448, [2, 2, 7, 17, 29, 43]), (80481144, 7299, [2, 2, 3, 11, 61, 71]), (98397048, 8079, [2, 3, 7, 11, 29, 37]), (91319160, 7767, [2, 3, 5, 37, 751]), (99989752, 8164, [2, 3, 5, 11, 53]), (82073848, 7375, [2, 3, 3, 31, 881]), (94017784, 7903, [2, 3, 7, 61, 131]), (85389816, 7531, [2, 2, 2, 5, 61, 131]), (97333752, 8052, [2, 3, 7, 13, 157])] = true) :=
  ⟨by decide +kernel⟩
private def c47_25 : PLift (checkSub 80000000 100000000 7303 S47 32 25 29 24
    [(93816345, 7902, [2, 3, 5, 19, 277]), (94332441, 7929, [2, 2, 3, 7, 17, 23]), (82180249, 6910, [2, 3, 3, 23, 97, 263]), (82253977, 7405, [2, 3, 3, 3, 3, 41]), (90039705, 7746, [2, 2, 3, 3, 29, 41]), (89769145, 7726, [2, 3, 3, 23, 571]), (97187449, 8014, [2, 3, 3, 7, 11, 617]), (83750521, 7466, [2, 2, 2, 5, 7, 509])] = true) :=
  ⟨by decide +kernel⟩
private def c47_26 : PLift (checkSub 80000000 100000000 7303 S47 32 26 30 23
    [(99639322, 8140, [2, 2, 2, 3, 19, 557]), (81723418, 7364, [2, 2, 7, 7, 37, 53]), (89561626, 7716, [2, 2, 5, 5, 5, 521]), (81076506, 7351, [2, 2, 5, 23, 53]), (98992410, 8115, [2, 3, 3, 5, 29, 83]), (89170202, 7671, [2, 2, 7, 7, 11, 421]), (93649178, 7884, [2, 2, 2, 13, 19, 211]), (85555482, 7551, [2, 2, 2, 3, 37, 37]), (89786010, 7735, [2, 2, 5, 17, 131]), (93103770, 7875, [2, 3, 5, 53, 53]), (99849274, 8156, [2, 2, 2, 2, 29, 157]), (81933370, 7387, [2, 3, 3, 5, 13, 73]), (95370298, 7972, [2, 2, 3, 3, 7, 179]), (94250554, 7831, [2, 2, 3, 11, 41, 419]), (93915066, 7871, [2, 2, 2, 5, 53, 467]), (97232826, 8044, [2, 2, 2, 13, 29, 59]), (87679354, 7627, [2, 3, 3, 19, 29, 43]), (86352250, 7583, [2, 2, 2, 7, 19, 97])] = true) :=
  ⟨by decide +kernel⟩
private def c47_27 : PLift (checkSub 80000000 100000000 7303 S47 32 27 27 26
    [(88327195, 7662, [2, 2, 5, 17, 17, 47]), (92806171, 7849, [2, 3, 11, 73, 83]), (82728475, 7402, [2, 3, 5, 19, 31, 31])] = true) :=
  ⟨by decide +kernel⟩
private def c47_28 : PLift (checkSub 80000000 100000000 7303 S47 32 28 4 17
    [(97269276, 8051, [2, 2, 2, 5, 5, 227]), (83832348, 7472, [2, 2, 7, 13, 13, 19]), (82476316, 7351, [2, 3, 5, 29, 1637]), (84000028, 7483, [2, 2, 3, 3, 7, 43]), (82670748, 7416, [2, 2, 2, 3, 29, 257]), (81392796, 7307, [2, 2, 7, 11, 31, 137]), (93336732, 7888, [2, 2, 5, 17, 29]), (99308700, 8124, [2, 3, 7, 7, 11, 97]), (82363804, 7339, [2, 2, 3, 7, 29, 647]), (95800732, 7987, [2, 2, 2, 3, 23, 211]), (92441500, 7840, [2, 2, 3, 5, 23, 179]), (85962940, 7516, [2, 3, 7, 19, 1543]), (87082684, 7588, [2, 3, 11, 13, 839]), (95000508, 7872, [2, 2, 3, 7, 13, 1879]), (84686780, 7512, [2, 2, 2, 5, 11, 103]), (80207804, 7307, [2, 2, 3, 3, 13, 263]), (98123708, 8088, [2, 2, 2, 11, 47]), (90521532, 7728, [2, 2, 3, 5, 113, 139])] = true) :=
  ⟨by decide +kernel⟩
private def c47_29 : PLift (checkSub 80000000 100000000 7303 S47 32 29 9 12
    [(84858589, 7030, [2, 3, 3, 29, 61, 337]), (80379613, 7318, [2, 3, 3, 13, 229]), (98295517, 8086, [2, 3, 11, 19, 179])] = true) :=
  ⟨by decide +kernel⟩
private def c47_30 : PLift (checkSub 80000000 100000000 7303 S47 32 30 26 27
    [(93144094, 7879, [2, 2, 2, 3, 7, 179]), (97623070, 8060, [2, 2, 5, 5, 23, 79]), (92024350, 7819, [2, 3, 3, 29, 619]), (88681758, 7656, [2, 3, 3, 11, 17, 227]), (96029982, 7999, [2, 2, 5, 13, 223]), (86755486, 7600, [2, 3, 3, 3, 47, 47]), (91191198, 7756, [2, 2, 7, 7, 7, 701]), (81444990, 7359, [2, 2, 3, 11, 11, 149]), (99360894, 8076, [2, 2, 3, 3, 31, 1373]), (86202238, 7555, [2, 3, 3, 3, 13, 839]), (90681214, 7771, [2, 3, 3, 3, 7, 271]), (95482622, 7916, [2, 2, 3, 11, 89, 127]), (87167742, 7623, [2, 2, 2, 3, 5, 53]), (97833726, 8076, [2, 2, 3, 5, 5, 17]), (91646718, 7791, [2, 2, 3, 3, 59, 283]), (84396798, 7463, [2, 2, 2, 11, 71, 137]), (99961598, 8103, [2, 2, 2, 13, 13, 1093]), (82045694, 7379, [2, 3, 3, 3, 53, 131])] = true) :=
  ⟨by decide +kernel⟩
private def c47_31 : PLift (checkSub 80000000 100000000 7303 S47 32 31 7 14
    [] = true) :=
  ⟨by decide +kernel⟩
private lemma r47 (n : ℕ) (h0 : 80000000 < n) (h1 : n ≤ 100000000) : IsRepresentable n := by
  have hlt : n % 32 < 32 := Nat.mod_lt _ (by norm_num)
  interval_cases hm : n % 32
  · exact sub_sound c47_0.down n h0 h1 hm
  · exact sub_sound c47_1.down n h0 h1 hm
  · exact sub_sound c47_2.down n h0 h1 hm
  · exact sub_sound c47_3.down n h0 h1 hm
  · exact sub_sound c47_4.down n h0 h1 hm
  · exact sub_sound c47_5.down n h0 h1 hm
  · exact sub_sound c47_6.down n h0 h1 hm
  · exact sub_sound c47_7.down n h0 h1 hm
  · exact sub_sound c47_8.down n h0 h1 hm
  · exact sub_sound c47_9.down n h0 h1 hm
  · exact sub_sound c47_10.down n h0 h1 hm
  · exact sub_sound c47_11.down n h0 h1 hm
  · exact sub_sound c47_12.down n h0 h1 hm
  · exact sub_sound c47_13.down n h0 h1 hm
  · exact sub_sound c47_14.down n h0 h1 hm
  · exact sub_sound c47_15.down n h0 h1 hm
  · exact sub_sound c47_16.down n h0 h1 hm
  · exact sub_sound c47_17.down n h0 h1 hm
  · exact sub_sound c47_18.down n h0 h1 hm
  · exact sub_sound c47_19.down n h0 h1 hm
  · exact sub_sound c47_20.down n h0 h1 hm
  · exact sub_sound c47_21.down n h0 h1 hm
  · exact sub_sound c47_22.down n h0 h1 hm
  · exact sub_sound c47_23.down n h0 h1 hm
  · exact sub_sound c47_24.down n h0 h1 hm
  · exact sub_sound c47_25.down n h0 h1 hm
  · exact sub_sound c47_26.down n h0 h1 hm
  · exact sub_sound c47_27.down n h0 h1 hm
  · exact sub_sound c47_28.down n h0 h1 hm
  · exact sub_sound c47_29.down n h0 h1 hm
  · exact sub_sound c47_30.down n h0 h1 hm
  · exact sub_sound c47_31.down n h0 h1 hm

private lemma all_rep (n : ℕ) (h0 : 2671 < n) (h1 : n ≤ 100000000) : IsRepresentable n := by
  by_cases hb0 : n ≤ 2786
  · exact r0 n (by omega) hb0
  by_cases hb1 : n ≤ 3483
  · exact r1 n (by omega) hb1
  by_cases hb2 : n ≤ 4354
  · exact r2 n (by omega) hb2
  by_cases hb3 : n ≤ 5443
  · exact r3 n (by omega) hb3
  by_cases hb4 : n ≤ 6804
  · exact r4 n (by omega) hb4
  by_cases hb5 : n ≤ 8505
  · exact r5 n (by omega) hb5
  by_cases hb6 : n ≤ 10632
  · exact r6 n (by omega) hb6
  by_cases hb7 : n ≤ 13291
  · exact r7 n (by omega) hb7
  by_cases hb8 : n ≤ 16614
  · exact r8 n (by omega) hb8
  by_cases hb9 : n ≤ 20768
  · exact r9 n (by omega) hb9
  by_cases hb10 : n ≤ 25960
  · exact r10 n (by omega) hb10
  by_cases hb11 : n ≤ 32450
  · exact r11 n (by omega) hb11
  by_cases hb12 : n ≤ 40563
  · exact r12 n (by omega) hb12
  by_cases hb13 : n ≤ 50704
  · exact r13 n (by omega) hb13
  by_cases hb14 : n ≤ 63380
  · exact r14 n (by omega) hb14
  by_cases hb15 : n ≤ 79226
  · exact r15 n (by omega) hb15
  by_cases hb16 : n ≤ 99033
  · exact r16 n (by omega) hb16
  by_cases hb17 : n ≤ 123792
  · exact r17 n (by omega) hb17
  by_cases hb18 : n ≤ 154741
  · exact r18 n (by omega) hb18
  by_cases hb19 : n ≤ 193427
  · exact r19 n (by omega) hb19
  by_cases hb20 : n ≤ 241784
  · exact r20 n (by omega) hb20
  by_cases hb21 : n ≤ 302230
  · exact r21 n (by omega) hb21
  by_cases hb22 : n ≤ 377788
  · exact r22 n (by omega) hb22
  by_cases hb23 : n ≤ 472235
  · exact r23 n (by omega) hb23
  by_cases hb24 : n ≤ 590294
  · exact r24 n (by omega) hb24
  by_cases hb25 : n ≤ 737868
  · exact r25 n (by omega) hb25
  by_cases hb26 : n ≤ 922336
  · exact r26 n (by omega) hb26
  by_cases hb27 : n ≤ 1152920
  · exact r27 n (by omega) hb27
  by_cases hb28 : n ≤ 1441150
  · exact r28 n (by omega) hb28
  by_cases hb29 : n ≤ 1801438
  · exact r29 n (by omega) hb29
  by_cases hb30 : n ≤ 2251798
  · exact r30 n (by omega) hb30
  by_cases hb31 : n ≤ 2814748
  · exact r31 n (by omega) hb31
  by_cases hb32 : n ≤ 3518435
  · exact r32 n (by omega) hb32
  by_cases hb33 : n ≤ 4398044
  · exact r33 n (by omega) hb33
  by_cases hb34 : n ≤ 5497556
  · exact r34 n (by omega) hb34
  by_cases hb35 : n ≤ 6871946
  · exact r35 n (by omega) hb35
  by_cases hb36 : n ≤ 8589933
  · exact r36 n (by omega) hb36
  by_cases hb37 : n ≤ 10737417
  · exact r37 n (by omega) hb37
  by_cases hb38 : n ≤ 13421772
  · exact r38 n (by omega) hb38
  by_cases hb39 : n ≤ 16777216
  · exact r39 n (by omega) hb39
  by_cases hb40 : n ≤ 20971520
  · exact r40 n (by omega) hb40
  by_cases hb41 : n ≤ 26214400
  · exact r41 n (by omega) hb41
  by_cases hb42 : n ≤ 32768000
  · exact r42 n (by omega) hb42
  by_cases hb43 : n ≤ 40960000
  · exact r43 n (by omega) hb43
  by_cases hb44 : n ≤ 51200000
  · exact r44 n (by omega) hb44
  by_cases hb45 : n ≤ 64000000
  · exact r45 n (by omega) hb45
  by_cases hb46 : n ≤ 80000000
  · exact r46 n (by omega) hb46
  exact r47 n (by omega) h1

/-! ## 2671 is not representable

For each `k < 43` the number `2671 - polygonal k` has a divisor exceeding one plus the sum of the smaller divisors,
so it is not practical; for `k ≥ 43` the pentagonal number is already too large. -/

private lemma not_practical {p x : ℕ} (hp : 0 < p) (hx : x ∣ p)
    (hs : ¬ x ≤ 1 + ∑ y ∈ (range x).filter (· ∣ p), y) : ¬ IsPractical p := by
  intro h
  apply hs
  have h1 := complete_divisors h x (Nat.mem_divisors.mpr ⟨hx, hp.ne'⟩)
  refine h1.trans (Nat.add_le_add_left (Finset.sum_le_sum_of_subset ?_) 1)
  intro d hd
  rw [Finset.mem_filter] at hd ⊢
  exact ⟨Finset.mem_range.mpr hd.2, Nat.dvd_of_mem_divisors hd.1⟩

private def wit : List ℕ := [2671, 89, 31, 2659, 3, 659, 131, 3, 2579, 1277, 421, 5, 23, 101, 149, 2341, 3, 1123,
  1097, 3, 2081, 101, 163, 1889, 17, 97, 5, 37, 3, 89, 167, 3, 1151, 17, 53, 23, 5, 53, 131, 409, 3, 5, 23]

private lemma wit_ok : ∀ k < 43, wit.getD k 0 ∣ 2671 - polygonal k ∧
    ¬ wit.getD k 0 ≤ 1 + ∑ y ∈ (range (wit.getD k 0)).filter (· ∣ 2671 - polygonal k), y := by
  decide +kernel

private lemma not_rep : ¬ IsRepresentable 2671 := by
  rintro ⟨p, k, hp, h⟩
  have hk : k < 43 := by
    by_contra hk
    have h43 : 43 ≤ k := by omega
    have h1 : 43 * (3 * 43 - 1) ≤ k * (3 * k - 1) := Nat.mul_le_mul h43 (by omega)
    have h2 : 43 * (3 * 43 - 1) / 2 ≤ polygonal k := Nat.div_le_div_right h1
    omega
  obtain ⟨hx, hs⟩ := wit_ok k hk
  have hpe : p = 2671 - polygonal k := by omega
  subst hpe
  exact not_practical hp.1 hx hs hp

theorem main : OMA.R_oeis_a373421_R2.H1 := by
  unfold OMA.R_oeis_a373421_R2.H1
  refine ⟨⟨by norm_num, by norm_num, not_rep⟩, ?_⟩
  rintro n ⟨_, hn, hrep⟩
  by_contra hlt
  exact hrep (all_rep n (by omega) (le_trans hn (by norm_num)))

end OMA.A373421Step

theorem OMA.solution : OMA.R_oeis_a373421_R2.H1 := OMA.A373421Step.main
