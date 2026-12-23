import OMAReductions.R_oeis_a069803_R1

-- Five-digit case of OEIS A069803.
-- Credit: @sanhe

open OMA.S_oeis_a069803

private def mirror (a b c : ℕ) : ℕ := a + 10 * (b + 10 * (c + 10 * (b + 10 * a)))

private theorem fiveDigits (l : List ℕ) (h : l.length = 5) :
    ∃ a b c d e : ℕ, l = [a, b, c, d, e] := by
  obtain ⟨a, t, rfl, ht⟩ := List.length_eq_succ_iff.mp h
  obtain ⟨b, u, rfl, hu⟩ := List.length_eq_succ_iff.mp ht
  obtain ⟨c, v, rfl, hv⟩ := List.length_eq_succ_iff.mp hu
  obtain ⟨d, w, rfl, hw⟩ := List.length_eq_succ_iff.mp hv
  obtain ⟨e, z, rfl, hz⟩ := List.length_eq_succ_iff.mp hw
  exact ⟨a, b, c, d, e, by simp [List.length_eq_zero_iff.mp hz]⟩

private theorem mirrorForm {p : ℕ} (hlo : 10 ^ 4 ≤ p) (hhi : p < 10 ^ 5)
    (hpal : IsPalindrome p) : ∃ a b c : Fin 10, mirror a b c = p := by
  have hlen : (Nat.digits 10 p).length = 5 := by
    have hl := (Nat.lt_digits_length_iff (by decide : 1 < 10) p).2 hlo
    have hu := (Nat.digits_length_le_iff (by decide : 1 < 10) p).2 hhi
    omega
  obtain ⟨a, b, c, d, e, hd⟩ := fiveDigits _ hlen
  change (Nat.digits 10 p).reverse = Nat.digits 10 p at hpal
  rw [hd] at hpal
  simp at hpal
  obtain ⟨hea, hdb, _⟩ := hpal
  subst e
  subst d
  have digitBound (x : ℕ) (hx : x ∈ [a, b, c, b, a]) : x < 10 :=
    Nat.digits_lt_base (by decide : 1 < 10) (hd ▸ hx)
  have hm : mirror a b c = p := by
    simpa [hd, mirror, Nat.ofDigits_cons] using Nat.ofDigits_digits 10 p
  exact ⟨⟨a, digitBound a (by simp)⟩, ⟨b, digitBound b (by simp)⟩,
    ⟨c, digitBound c (by simp)⟩, hm⟩

private abbrev matchesOuterDigits (x : ℕ) :=
  x % 10 = x / 10000 ∧ x / 10 % 10 = x / 1000 % 10

private theorem mirrorMatches : ∀ a b c : Fin 10, matchesOuterDigits (mirror a b c) := by
  decide +kernel

-- Below 100000, a composite has a prime factor at most 316.
private theorem primeOfSieve {n : ℕ} (hn : 10000 ≤ n) (hmax : n < 100000)
    (h : n.Coprime (Nat.factorial 316)) : n.Prime := by
  by_contra hc
  have hfac := (Nat.coprime_factorial_iff (by omega : n ≠ 1)).mp h
  have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hc
  have : 100489 ≤ n := (Nat.pow_le_pow_left (by omega : 317 ≤ n.minFac) 2).trans hs
  omega

-- A prime occurs within the next thirty numbers, before the outer digits
-- can match in both positions again. All three free digits are checked.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem gaps : ∀ a b c : Fin 10, let p := mirror a b c
    10000 ≤ p → p.Coprime (Nat.factorial 316) → ∃ k : Fin 30,
      (p + 1 + k.val).Coprime (Nat.factorial 316) ∧ p + 1 + k.val < 10 ^ 5 ∧
      ∀ i : Fin 30, i ≤ k → ¬ matchesOuterDigits (p + 1 + i.val) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a069803_R1.H1 := by
  intro p q hlo hhi hp hpal hnext hq
  obtain ⟨a, b, c, hm⟩ := mirrorForm hlo hhi hpal
  have hs := gaps a b c
  dsimp only at hs
  rw [hm] at hs
  obtain ⟨k, hcop, hcap, hgap⟩ := hs hlo (hp.coprime_factorial_of_lt (by omega))
  have hk := primeOfSieve (by omega : 10000 ≤ p + 1 + k.val) hcap hcop
  obtain ⟨_, hpq, hbetween⟩ := hnext
  have hle : q ≤ p + 1 + k.val := by
    by_contra! h
    exact hbetween _ (by omega) h hk
  obtain ⟨u, v, w, hqform⟩ := mirrorForm (by omega) (lt_of_le_of_lt hle hcap) hq
  let i : Fin 30 := ⟨q - (p + 1), by have := k.isLt; omega⟩
  have hi : i ≤ k := by change q - (p + 1) ≤ k.val; omega
  have he : p + 1 + i.val = q := by dsimp [i]; omega
  exact hgap i hi (by rw [he, ← hqform]; exact mirrorMatches u v w)
