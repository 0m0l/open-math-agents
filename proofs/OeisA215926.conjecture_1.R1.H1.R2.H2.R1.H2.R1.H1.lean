import OMAReductions.R_OeisA215926_conjecture_1_R1_H1_R2_H2_R1_H2_R1

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

-- Put the repeated factor first (in particular, 245 = 7² · 5).
private def first (b : ℕ) := if b = 245 then 7 else b.minFac
private def mult (b p : ℕ) := if b = p^3 then 3 else if b % (p^2) = 0 then 2 else 1

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem checkFactors : ∀ i : Fin 301, let b := i.val
    b % 2 = 1 → 1 < b → b % 3 ≠ 0 →
    let p := first b
    let e := mult b p
    let q := b / p^e
    (2 ≤ p ∧ p.minFac = p) ∧ (b = p^e ∨
      (2 ≤ q ∧ q.minFac = q) ∧ (p^(e*2)).Coprime (q^2) ∧
      b^2 = p^(e*2) * q^2 ∧
      1 + (∑ j ∈ range (e*2+1), p^j) * (∑ j ∈ range (2+1), q^j) ≠ 2*b^2) := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA215926_conjecture_1_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro b ho hb hu hpp h3 hs _
  obtain ⟨k,hk⟩ := ho
  obtain ⟨hp,h⟩ := checkFactors ⟨b,by omega⟩ (by change b % 2 = 1; omega) hb
    (by change b % 3 ≠ 0; omega)
  have pp := Nat.prime_def_minFac.mpr hp
  rcases h with he | ⟨hq,hco,he,hne⟩
  · exact hpp _ _ pp he
  · apply hne
    rw [← sigma_one_apply_prime_pow pp, ← sigma_one_apply_prime_pow (Nat.prime_def_minFac.mpr hq),
      ← isMultiplicative_sigma.map_mul_of_coprime hco, ← he]
    exact hs
