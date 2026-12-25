import OMAReductions.R_mo_212985_R1

-- Reduction mo-212985.R1.H1.R1 of step mo-212985.R1.H1
-- Credit: @MacChan1203

namespace OMA.R_mo_212985_R1_H1_R1

private lemma orbit_norm (a : ℤ) (ha : 3 ≤ a) (n : ℕ) :
    let z := ((fun q : ℤ × ℤ => (q.2, a * q.2 - q.1))^[n]) (0, 1)
    0 ≤ z.1 ∧ z.1 < z.2 ∧ z.1^2 + z.2^2 - a * z.1 * z.2 = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    let p := ((fun q : ℤ × ℤ => (q.2, a * q.2 - q.1))^[n]) (0, 1)
    change 0 ≤ p.2 ∧ p.2 < a * p.2 - p.1 ∧
      p.2^2 + (a * p.2 - p.1)^2 - a * p.2 * (a * p.2 - p.1) = 1
    have hp : 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.1^2 + p.2^2 - a * p.1 * p.2 = 1 := ih
    obtain ⟨hx, hxy, he⟩ := hp
    have hy : 0 ≤ p.2 := hx.trans hxy.le
    exact ⟨hy, by linarith [mul_le_mul_of_nonneg_right ha hy], by linear_combination he⟩

private lemma gap (x k : ℤ) (hx : 0 < x) (lo : k^2 < x^2)
    (hi : x^2 < (k+1)^2) : False := by
  by_cases h : x ≤ k
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ k + x by omega)]
  · by_cases hk : 0 ≤ x + (k+1)
    · nlinarith [mul_nonneg (show 0 ≤ x - (k+1) by omega) hk]
    · nlinarith [mul_nonneg (show 0 ≤ -k - x by omega) (show 0 ≤ -k + x by omega)]

/-- Finite sieve. Record the discriminants of the surviving endpoints
    4, 21, 24 and 25, so no orbit enumeration is needed. -/
def H1 : Prop := ∀ b : ℤ, 2 ≤ b → b ≤ 1000 → ¬ b.toNat.Prime →
    let s := ∑ i ∈ (Finset.Icc 1 b).filter (fun i : ℤ => i.toNat.Prime), i
    s ∣ 2 * b * (b + 1) →
      let d := (2 * b + 1)^2 - 8 * s
      d = 41 ∨ d = 1233 ∨ d = 1601 ∨ d = 1801

/-- Tail conjecture about a single prime prefix. This is a sufficient
    strengthening, since divisibility alone need not give an orbit. -/
def H2 : Prop := ∀ b : ℤ, 1000 < b → ¬ b.toNat.Prime →
    ¬ (∑ i ∈ (Finset.Icc 1 b).filter (fun i : ℤ => i.toNat.Prime), i) ∣
      2 * b * (b + 1)

theorem main : H1 → H2 → OMA.R_mo_212985_R1.H1 := by
  intro small large a ha n
  let z := ((fun q : ℤ × ℤ => (q.2, a * q.2 - q.1))^[n]) (0, 1)
  let b := (z.1 + z.2 - 1) / 2
  let s := ∑ i ∈ (Finset.Icc 1 b).filter (fun i : ℤ => i.toNat.Prime), i
  change 0 < z.1 → Odd (z.1 + z.2) → ¬ b.toNat.Prime → 2 * s ≠ z.1 * z.2
  intro hx odd np eq
  have hn : 0 ≤ z.1 ∧ z.1 < z.2 ∧ z.1^2 + z.2^2 - a * z.1 * z.2 = 1 :=
    orbit_norm a ha n
  obtain ⟨_, hxy, norm⟩ := hn
  obtain ⟨t, ht⟩ := odd
  have sum : z.1 + z.2 = 2 * b + 1 := by unfold b; omega
  have hb : 2 ≤ b := by
    by_contra! h
    have h1 : z.1 = 1 := by omega
    have h2 : z.2 = 2 := by omega
    rw [h1, h2] at norm
    linarith
  have div : s ∣ 2 * b * (b + 1) := by
    refine ⟨a + 2, ?_⟩
    have e : (2 * b + 1)^2 = 1 + (a + 2) * (2 * s) := by
      rw [← sum, eq]
      linear_combination norm
    linarith
  by_cases h : b ≤ 1000
  · have disc : (2 * b + 1)^2 - 8 * s = (z.2 - z.1)^2 := by
      rw [← sum]
      linear_combination -4 * eq
    have casesD : (2 * b + 1)^2 - 8 * s = 41 ∨ (2 * b + 1)^2 - 8 * s = 1233 ∨
        (2 * b + 1)^2 - 8 * s = 1601 ∨ (2 * b + 1)^2 - 8 * s = 1801 :=
      small b hb h np div
    rw [disc] at casesD
    rcases casesD with e | e | e | e
    · exact gap (z.2 - z.1) 6 (sub_pos.mpr hxy) (by linarith) (by linarith)
    · exact gap (z.2 - z.1) 35 (sub_pos.mpr hxy) (by linarith) (by linarith)
    · exact gap (z.2 - z.1) 40 (sub_pos.mpr hxy) (by linarith) (by linarith)
    · exact gap (z.2 - z.1) 42 (sub_pos.mpr hxy) (by linarith) (by linarith)
  · exact large b (lt_of_not_ge h) np div

end OMA.R_mo_212985_R1_H1_R1
