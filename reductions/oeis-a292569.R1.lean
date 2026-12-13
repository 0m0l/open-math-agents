import OMAStatements.S_oeis_a292569

namespace OMA.R_oeis_a292569_R1

open OMA.S_oeis_a292569

/-- Every prefix and its successor have a joint representative of at most twelve digits. -/
def H1 : Prop :=
  ∀ p : ℕ, ∃ q : ℕ, q < 10^12 ∧ (q = 0 ↔ p = 0) ∧
    (∀ d : ℕ, d ∈ Nat.digits 10 q ↔ d ∈ Nat.digits 10 p) ∧
    (∀ d : ℕ, d ∈ Nat.digits 10 (q+1) ↔ d ∈ Nat.digits 10 (p+1))

/-- Only the first twenty-two decimal places must be searched. -/
def H2 : Prop := ∀ N : ℕ, N < 10^22 → Pandigital N →
  ∃ M : ℕ, M < 10^10 ∧ Pandigital M ∧ Pandigital (N+M)

/-- Appending a fixed-width block preserves equality of the two digit sets,
including padding by zeroes when the prefixes are nonzero. -/
theorem append_block (k : ℕ) {q p : ℕ} (hz : q = 0 ↔ p = 0)
    (hm : ∀ d, d ∈ Nat.digits 10 q ↔ d ∈ Nat.digits 10 p) :
    ∀ r : ℕ, r < 10^k → ∀ d : ℕ,
      d ∈ Nat.digits 10 (r+10^k*q) ↔ d ∈ Nat.digits 10 (r+10^k*p) := by
  induction k with
  | zero =>
    intro r hr d
    have h : r = 0 := by simpa using hr
    simpa [h] using hm d
  | succ k ih =>
    intro r hr x
    let t := r / 10
    let d := r % 10
    have hd : d < 10 := Nat.mod_lt _ (by decide)
    have ht : t < 10^k := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr
      simpa [pow_succ] using hr
    have hr' : r = d+10*t := by dsimp [d,t]; omega
    have expand (v : ℕ) : r + 10^(k+1)*v = d + 10*(t+10^k*v) := by
      rw [pow_succ]
      calc
        r + 10 ^ k * 10 * v = (d + 10*t) + 10 ^ k * 10 * v := congrArg (· + 10 ^ k * 10 * v) hr'
        _ = _ := by ring
    rw [expand q, expand p]
    have hpos : 0 < 10 ^ k := by positivity
    by_cases hd0 : d = 0
    · by_cases hp0 : t + 10^k*p = 0
      · have hp : p = 0 := by simpa [hpos.ne'] using (Nat.mul_eq_zero.mp (by omega : 10^k*p = 0))
        have hq := hz.mpr hp
        simp [hp, hq]
      · have hq0 : t + 10^k*q ≠ 0 := by
          intro e
          have hq : q = 0 := by simpa [hpos.ne'] using (Nat.mul_eq_zero.mp (by omega : 10^k*q = 0))
          have hp := hz.mp hq
          simp [hq] at e
          simp [hp, e] at hp0
        rw [Nat.digits_add 10 (by decide) d _ hd (Or.inr hq0),
          Nat.digits_add 10 (by decide) d _ hd (Or.inr hp0)]
        simp only [List.mem_cons, ih t ht x]
    · rw [Nat.digits_add 10 (by decide) d _ hd (Or.inl hd0),
        Nat.digits_add 10 (by decide) d _ hd (Or.inl hd0)]
      simp only [List.mem_cons, ih t ht x]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a292569.main := by
  intro hpair hfinite N hN
  let p := N / 10^10
  let r := N % 10^10
  have hr : r < 10^10 := Nat.mod_lt _ (by decide)
  have hn : N = r+10^10*p := by dsimp [r,p]; omega
  obtain ⟨q,hq,hz,hm,hs⟩ := hpair p
  let n := r+10^10*q
  have hsmall : n < 10^22 := by dsimp [n]; omega
  have hpand : Pandigital n := by
    intro d hd
    exact (append_block 10 hz hm r hr d).mpr (hn ▸ hN d hd)
  obtain ⟨M, hM, hPM, hsum⟩ := hfinite n hsmall hpand
  refine ⟨M, hM, hPM, ?_⟩
  intro d hd
  have hmem := hsum d hd
  by_cases hcarry : r+M < 10^10
  · have hsmallSum : n+M = (r+M)+10^10*q := by dsimp [n]; omega
    have hbigSum : N+M = (r+M)+10^10*p := by omega
    rw [hsmallSum] at hmem
    rw [hbigSum]
    exact (append_block 10 hz hm (r+M) hcarry d).mp hmem
  · let s := r+M-10^10
    have hrem : s < 10^10 := by dsimp [s]; omega
    have hsmallSum : n+M = s+10^10*(q+1) := by dsimp [s,n]; omega
    have hbigSum : N+M = s+10^10*(p+1) := by dsimp [s]; omega
    rw [hsmallSum] at hmem
    rw [hbigSum]
    exact (append_block 10 (by simp) hs s hrem d).mp hmem

end OMA.R_oeis_a292569_R1
