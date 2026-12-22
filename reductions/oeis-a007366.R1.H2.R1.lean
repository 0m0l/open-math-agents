import OMAReductions.R_oeis_a007366_R1

/-!
# Two even preimages of Euler's totient

If the only preimages are x and 3x/2, no other preimage can lie below 3x/2.
Replacing a factor d by the prime d+1 preserves the totient when the cofactor
contains all primes of d and is coprime to d+1. The reverse substitution
rules out a single factor of d+1. This forces the squares of 5, 11, 23 and 47
into x. A further factor of 2 also forces the square of 41.

The earlier desk note by @minimumnz identifies the initial prime replacements.
Credit: @strickvl
-/
-- uses note #464991

namespace OMA.R_oeis_a007366_R1_H2_R1

/-- The remaining case with exactly three factors of two. -/
def H1 : Prop :=
  ∀ k x : ℕ, 0 < x → 8 ∣ x → ¬ 16 ∣ x → ¬ 3 ∣ x →
    25 ∣ x → 121 ∣ x → 529 ∣ x → 2209 ∣ x →
    {m : ℕ | m.totient = k} ≠ {x, 3 * (x / 2)}

/-- Four or more factors of two allow the additional replacement of 40 by 41. -/
def H2 : Prop :=
  ∀ k x : ℕ, 0 < x → 16 ∣ x → ¬ 3 ∣ x →
    25 ∣ x → 121 ∣ x → 529 ∣ x → 2209 ∣ x → 1681 ∣ x →
    {m : ℕ | m.totient = k} ≠ {x, 3 * (x / 2)}

lemma scale (a b : ℕ) (h : ∀ q : ℕ, q.Prime → q ∣ a → q ∣ b) :
    (a * b).totient = a * b.totient := by
  induction a using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p a hp ih =>
    have hb := h p hp (dvd_mul_right p a)
    have ha := ih (fun q hq hqa => h q hq (hqa.trans (dvd_mul_left a p)))
    rw [Nat.mul_assoc, Nat.totient_mul_of_prime_of_dvd hp (hb.trans (dvd_mul_left b a)),
      ha, Nat.mul_assoc]

lemma exchange {d u : ℕ} (hp : (d + 1).Prime) (hn : ¬ d + 1 ∣ u)
    (hs : ∀ q : ℕ, q.Prime → q ∣ d → q ∣ u) :
    ((d + 1) * u).totient = (d * u).totient := by
  rw [Nat.totient_mul_of_prime_of_not_dvd hp hn, Nat.add_sub_cancel, scale d u hs]

lemma force_square {d x u : ℕ} (hd : 3 ≤ d) (hp : (d + 1).Prime)
    (hu : 0 < u) (hx : x = d * u)
    (hs : ∀ q : ℕ, q.Prime → q ∣ d → q ∣ u)
    (gap : ∀ y, y.totient = x.totient → 2 * y < 3 * x → y = x) :
    (d + 1) ^ 2 ∣ x := by
  subst x
  have hpu : d + 1 ∣ u := by
    by_contra hn
    have he := exchange hp hn hs
    have hbound : 2 * ((d + 1) * u) < 3 * (d * u) := by
      nlinarith [Nat.mul_le_mul_right u hd]
    have := gap _ he hbound
    nlinarith
  obtain ⟨v, rfl⟩ := hpu
  by_cases hdiv : d + 1 ∣ v
  · obtain ⟨w, rfl⟩ := hdiv
    exact ⟨d * w, by ring⟩
  · have hdv : ¬ d + 1 ∣ d * v := by
      intro h
      rcases hp.dvd_mul.mp h with h | h
      · have := Nat.le_of_dvd (by omega : 0 < d) h
        omega
      · exact hdiv h
    have he := (exchange hp hdv (fun q _ hq => hq.trans (dvd_mul_right d v))).symm
    have heq : (d + 1) * (d * v) = d * ((d + 1) * v) := by ring
    rw [heq] at he
    have hv : 0 < v := by by_contra! h; simp [show v = 0 by omega] at hu
    have hlt : d * (d * v) < d * ((d + 1) * v) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right (by omega) hv) (by omega)
    exact (hlt.ne (gap _ he (by omega))).elim

lemma force_from {x d r e : ℕ} (hx : 0 < x) (hd : 3 ≤ d) (hp : (d + 1).Prime)
    (h : d * r ∣ x) (hr : d ∣ r ^ e)
    (gap : ∀ y : ℕ, y.totient = x.totient → 2 * y < 3 * x → y = x) :
    (d + 1) ^ 2 ∣ x := by
  obtain ⟨w, rfl⟩ := h
  simp only [Nat.mul_assoc d r w] at hx gap ⊢
  apply force_square hd hp (Nat.pos_of_mul_pos_left hx) rfl _ gap
  intro q hq hqd
  exact (hq.dvd_of_dvd_pow (hqd.trans hr)).trans (dvd_mul_right r w)

theorem main : H1 → H2 → OMA.R_oeis_a007366_R1.H2 := by
  intro low high k x hx h8 h3 hset
  have mem (y : ℕ) : y.totient = k ↔ y = x ∨ y = 3 * (x / 2) := by
    simpa using Set.ext_iff.mp hset y
  have hk := (mem x).mpr (Or.inl rfl)
  have gap (y : ℕ) (hy : y.totient = x.totient) (hlt : 2 * y < 3 * x) : y = x := by
    rcases (mem y).mp (hy.trans hk) with h | h
    · exact h
    · omega
  have h4 : 4 ∣ x := dvd_trans (by decide : 4 ∣ 8) h8
  have h25 : 25 ∣ x := force_from (d := 4) (r := 2) (e := 2) hx (by decide)
    (by decide) h8 (by decide) gap
  have h100 := (by decide : Nat.Coprime 4 25).mul_dvd_of_dvd_of_dvd h4 h25
  have h121 : 121 ∣ x := force_from (d := 10) (r := 10) (e := 1) hx (by decide)
    (by decide) h100 (by decide) gap
  have h484 := (by decide : Nat.Coprime 4 121).mul_dvd_of_dvd_of_dvd h4 h121
  have h529 : 529 ∣ x := force_from (d := 22) (r := 22) (e := 1) hx (by decide)
    (by decide) h484 (by decide) gap
  have h2116 := (by decide : Nat.Coprime 4 529).mul_dvd_of_dvd_of_dvd h4 h529
  have h2209 : 2209 ∣ x := force_from (d := 46) (r := 46) (e := 1) hx (by decide)
    (by decide) h2116 (by decide) gap
  by_cases h16 : 16 ∣ x
  · have h400 := (by decide : Nat.Coprime 16 25).mul_dvd_of_dvd_of_dvd h16 h25
    have h1681 : 1681 ∣ x := force_from (d := 40) (r := 10) (e := 3) hx (by decide)
      (by decide) h400 (by decide) gap
    exact high k x hx h16 h3 h25 h121 h529 h2209 h1681 hset
  · exact low k x hx h8 h16 h3 h25 h121 h529 h2209 hset

end OMA.R_oeis_a007366_R1_H2_R1
