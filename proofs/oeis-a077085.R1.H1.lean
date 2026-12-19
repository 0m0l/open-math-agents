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
    if n ≤ 1 then []
    else if n < d*d then [n]
    else if n % d = 0 then d :: trial fuel d (n / d)
    else trial fuel (d+1) n

private def primeTest (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range (p.sqrt + 1)).all fun d =>
    decide (d < 2 ∨ p % d ≠ 0)

private theorem primeTest_sound {p : ℕ} (h : primeTest p = true) : p.Prime := by
  simp only [primeTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1, ?_⟩
  intro d hd hdp hdiv
  exact ((h.2 d (by omega)).resolve_left (by omega)) (Nat.mod_eq_zero_of_dvd hdiv)

private def arithmetic (n : ℕ) : Option (ℕ × ℕ) :=
  let L := trial 256 2 n
  if n ≠ 0 ∧ L.prod = n ∧ L.all primeTest = true then
    some ((∏ p ∈ L.toFinset, ∑ i ∈ Finset.range (L.count p + 1), p ^ i),
          (∏ p ∈ L.toFinset, p ^ (L.count p - 1) * (p - 1)))
  else none

private theorem arithmetic_sound {n : ℕ} {a : ℕ × ℕ} (h : arithmetic n = some a) :
    a = (sigma 1 n, n.totient) := by
  let L := trial 256 2 n
  dsimp only [arithmetic] at h
  split at h
  next hc =>
    change n ≠ 0 ∧ L.prod = n ∧ L.all primeTest = true at hc
    have perm := Nat.primeFactorsList_unique hc.2.1
      (fun p hp => primeTest_sound (List.all_eq_true.mp hc.2.2 p hp))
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

private def seeds : List ℕ :=
  [534, 556, 557, 580, 624, 702, 710, 738, 739, 740, 748, 784,
   789, 822, 823, 841, 852, 853, 900, 912, 913, 916, 924, 931, 938,
   960, 961, 962, 1020, 1021, 1029, 1032, 1033, 1034, 1065, 1089,
   1092, 1093, 1098, 1126, 1136]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem verified : seeds.all (reaches 15) = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a077085_R1.H1 := by
  intro x hx
  have hs : x ∈ seeds := by
    simpa [seeds] using hx
  exact reaches_sound 15 x (List.all_eq_true.mp verified x hs)
