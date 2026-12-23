import OMAReductions.R_oeis_a077085_R1

/-!
For each term on the finite orbit prefixes, factor the input and use the
prime-power products for σ and φ. A factorization is used only after its
product and the primality of each factor have been verified.
-/

open ArithmeticFunction OMA.S_oeis_a077085

private def trial : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | fuel + 1, d, n =>
    if n < d*d then [n]
    else if n % d = 0 then d :: trial fuel d (n / d)
    else trial fuel (d+1) n

private def arithmetic (n : ℕ) : Option (ℕ × ℕ) :=
  let L := trial 256 2 n
  if n ≠ 0 ∧ L.prod = n ∧ ∀ p ∈ L, 2 ≤ p ∧ ∀ m, 2 ≤ m → m ≤ p.sqrt → ¬m ∣ p then
    some ((∏ p ∈ L.toFinset, ∑ i ∈ Finset.range (L.count p + 1), p ^ i),
          (∏ p ∈ L.toFinset, p ^ (L.count p - 1) * (p - 1)))
  else none

private theorem arithmetic_sound {n : ℕ} {a : ℕ × ℕ} (h : arithmetic n = some a) :
    a = (sigma 1 n, n.totient) := by
  let L := trial 256 2 n
  dsimp only [arithmetic] at h
  split at h
  next hc =>
    change n ≠ 0 ∧ L.prod = n ∧ ∀ p ∈ L, 2 ≤ p ∧ ∀ m, 2 ≤ m → m ≤ p.sqrt → ¬m ∣ p at hc
    have perm := Nat.primeFactorsList_unique hc.2.1
      (fun p hp => Nat.prime_def_le_sqrt.2 (hc.2.2 p hp))
    have fin : L.toFinset = n.primeFactors := by
      ext p
      simp only [Nat.primeFactors, List.mem_toFinset]
      exact perm.mem_iff
    have cnt (p : ℕ) : L.count p = n.factorization p := by
      rw [← Nat.primeFactorsList_count_eq]
      exact List.perm_iff_count.mp perm p
    have ha := Option.some.inj h
    rw [← ha]
    change ((∏ p ∈ L.toFinset, ∑ i ∈ Finset.range (L.count p + 1), p ^ i),
            (∏ p ∈ L.toFinset, p ^ (L.count p - 1) * (p - 1))) = _
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hc.1,
      Nat.totient_eq_prod_factorization hc.1]
    simp only [fin, cnt, mul_one, Finsupp.prod, Nat.support_factorization]
  next => contradiction

private def advance (n : ℕ) : Option ℕ := do
  let a ← arithmetic n
  let b ← arithmetic (a.1 + a.2)
  return b.2

private theorem advance_sound {n q : ℕ} (h : advance n = some q) : f n = q := by
  cases h₁ : arithmetic n with
  | none => simp [advance, h₁] at h
  | some a =>
    cases h₂ : arithmetic (a.1 + a.2) with
    | none => simp [advance, h₁, h₂] at h
    | some b =>
      have ha := arithmetic_sound h₁
      have hb := arithmetic_sound h₂
      simp [advance, h₁, h₂] at h
      simpa only [ha, hb, f] using h

private def reaches : ℕ → ℕ → Bool
  | 0, n => n == 12960
  | k+1, n => n == 12960 || (advance n).any (reaches k)

private theorem reaches_sound (k n : ℕ) (h : reaches k n = true) :
    ∃ i ≤ k, f^[i] n = 12960 := by
  induction k generalizing n with
  | zero =>
    exact ⟨0, le_rfl, eq_of_beq h⟩
  | succ k ih =>
    rw [reaches, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨0, Nat.zero_le _, eq_of_beq h⟩
    · cases e : advance n with
      | none => simp [e] at h
      | some q =>
        have hq : reaches k q = true := by simpa [e] using h
        obtain ⟨i, hi, he⟩ := ih q hq
        exact ⟨i+1, Nat.succ_le_succ hi, by
          rw [Function.iterate_succ_apply, advance_sound e, he]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a077085_R1.H1 := by
  intro x hx
  exact reaches_sound 15 x (by revert x; decide +kernel)
