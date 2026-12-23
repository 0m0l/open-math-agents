import OMAReductions.R_oeis_a350034_R1_H2_R1_H1_R1

-- The affine-certificate method is adapted from the parent reduction by @TheBeems.

/-!
Use the same affine descent test at two moduli. For an input class
`m * u + r` with `u ≥ 0`, simulate its orbit as `c * u + b` while
`6 ∣ c`. At each step the divisor is `gcd b 6`. When both `c < m`
and `b < r`, every member of the input class has descended.

The first test uses modulus 11943936 and fuel 26. Among the 4870
classes left by that test, all 6912 refinements of 795 classes pass the
second test. Overall, the second test certifies 27796345 of the
33661440 lifted classes, using modulus 82556485632 and fuel 50.
The two hypotheses cover only inputs for which both tests fail.
-/

namespace OMA.R_oeis_a350034_R1_H2_R1_H1_R1_H2_R2

open OMA.S_oeis_a350034 Function

private def residues : List ℕ :=
  [281, 713, 857, 1289, 2009, 2585, 3017, 3449, 3593, 3737, 4169, 4313,
    5465, 5897, 6041, 6473, 6905]

private def coarseModulus : ℕ := 11943936

private def fineModulus : ℕ := 82556485632

private def evaluate (p : ℕ × ℕ) (u : ℕ) : ℕ := p.1 * u + p.2

private def advance (p : ℕ × ℕ) : Option (ℕ × ℕ) :=
  if p.1 % 6 = 0 then
    let d := p.2.gcd 6
    if 1 < d then some (p.1 / d, p.2 / d) else some (5 * p.1, 5 * p.2 + 1)
  else none

private theorem advance_sound {p q : ℕ × ℕ} (h : advance p = some q) (u : ℕ) :
    a (evaluate p u) = evaluate q u := by
  rcases p with ⟨c, b⟩
  have hc : c % 6 = 0 := by
    by_contra hn
    simp [advance, hn] at h
  have hd6 : 6 ∣ c := Nat.dvd_of_mod_eq_zero hc
  have hg : (c * u + b).gcd 6 = b.gcd 6 := by
    obtain ⟨j, hj⟩ := hd6
    rw [hj, Nat.mul_assoc, Nat.gcd_mul_left_add_left]
  simp only [advance, if_pos hc] at h
  by_cases hd : 1 < b.gcd 6
  · rw [if_pos hd] at h
    injection h with hq
    subst q
    change (if 1 < (c * u + b).gcd 6 then (c * u + b) / (c * u + b).gcd 6
      else 5 * (c * u + b) + 1) = c / b.gcd 6 * u + b / b.gcd 6
    rw [hg, if_pos hd]
    let d := b.gcd 6
    have hdc : d ∣ c := Nat.dvd_trans (Nat.gcd_dvd_right b 6) hd6
    have hdb : d ∣ b := Nat.gcd_dvd_left b 6
    have hdcb : d ∣ c * u + b := Nat.dvd_add (Nat.dvd_mul_right_of_dvd hdc u) hdb
    change (c * u + b) / d = c / d * u + b / d
    apply Nat.eq_of_mul_eq_mul_left (show 0 < d from lt_trans Nat.zero_lt_one hd)
    calc
      d * ((c * u + b) / d) = c * u + b := Nat.mul_div_cancel' hdcb
      _ = d * (c / d * u + b / d) := by
        rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_div_cancel' hdc, Nat.mul_div_cancel' hdb]
  · rw [if_neg hd] at h
    injection h with hq
    subst q
    change (if 1 < (c * u + b).gcd 6 then (c * u + b) / (c * u + b).gcd 6
      else 5 * (c * u + b) + 1) = 5 * c * u + (5 * b + 1)
    rw [hg, if_neg hd]
    ring

private def search (m r : ℕ) : ℕ → (ℕ × ℕ) → Option (ℕ × (ℕ × ℕ))
  | 0, _ => none
  | fuel + 1, p =>
    match advance p with
    | none => none
    | some q =>
      if q.1 < m ∧ q.2 < r then some (1, q)
      else (search m r fuel q).map (fun w => (w.1 + 1, w.2))

private theorem search_sound {m r fuel : ℕ} {p q : ℕ × ℕ} {i : ℕ}
    (h : search m r fuel p = some (i, q)) (u : ℕ) :
    (a^[i]) (evaluate p u) = evaluate q u ∧ q.1 < m ∧ q.2 < r := by
  induction fuel generalizing p q i with
  | zero => simp [search] at h
  | succ fuel ih =>
    cases hs : advance p with
    | none => simp [search, hs] at h
    | some v =>
      have hav := advance_sound hs u
      by_cases hv : v.1 < m ∧ v.2 < r
      · simp only [search, hs, if_pos hv] at h
        cases h
        exact ⟨by simpa only [Function.iterate_one] using hav, hv⟩
      · cases ht : search m r fuel v with
        | none => simp [search, hs, hv, ht] at h
        | some w =>
          rcases w with ⟨j, w⟩
          simp only [search, hs, if_neg hv, ht, Option.map_some] at h
          cases h
          obtain ⟨hw, hcoeff, hconst⟩ := ih ht
          exact ⟨by rw [Function.iterate_succ_apply, hav, hw], hcoeff, hconst⟩

private def coarseCertificate (n : ℕ) : Option (ℕ × (ℕ × ℕ)) :=
  search coarseModulus (n % coarseModulus) 26 (coarseModulus, n % coarseModulus)

private def fineCertificate (n : ℕ) : Option (ℕ × (ℕ × ℕ)) :=
  search fineModulus (n % fineModulus) 50 (fineModulus, n % fineModulus)

private theorem descend_of_certificate {n m fuel i : ℕ} {q : ℕ × ℕ}
    (h : search m (n % m) fuel (m, n % m) = some (i, q)) :
    (a^[i]) n < n := by
  let u := n / m
  let r := n % m
  have he : evaluate (m, r) u = n := by
    simpa only [evaluate, u, r, Nat.add_comm] using Nat.mod_add_div n m
  have hs : search m r fuel (m, r) = some (i, q) := h
  obtain ⟨hi, hcoeff, hconst⟩ := search_sound hs u
  have hmul := Nat.mul_le_mul_right u (Nat.le_of_lt hcoeff)
  rw [he] at hi
  rw [hi, ← he]
  change q.1 * u + q.2 < m * u + r
  exact Nat.add_lt_add_of_le_of_lt hmul hconst

/-- Lifts with smaller original residues that pass neither descent test. -/
def H1 : Prop := ∀ n : ℕ, 100 < n → n % 6912 ∈ residues → n % 6912 ≤ 3449 →
  coarseCertificate n = none → fineCertificate n = none → ∃ k : ℕ, (a^[k]) n < n

/-- Lifts with larger original residues that pass neither descent test. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → n % 6912 ∈ residues → 3449 < n % 6912 →
  coarseCertificate n = none → fineCertificate n = none → ∃ k : ℕ, (a^[k]) n < n

theorem main : H1 → H2 → OMA.R_oeis_a350034_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n hn hr
  change n % 6912 ∈ residues at hr
  cases hc : coarseCertificate n with
  | some w =>
    obtain ⟨i, q⟩ := w
    exact ⟨i, descend_of_certificate (m := coarseModulus) (fuel := 26) hc⟩
  | none =>
    cases hf : fineCertificate n with
    | some w =>
      obtain ⟨i, q⟩ := w
      exact ⟨i, descend_of_certificate (m := fineModulus) (fuel := 50) hf⟩
    | none =>
      by_cases hsmall : n % 6912 ≤ 3449
      · exact h1 n hn hr hsmall hc hf
      · exact h2 n hn hr (Nat.lt_of_not_ge hsmall) hc hf

end OMA.R_oeis_a350034_R1_H2_R1_H1_R1_H2_R2
