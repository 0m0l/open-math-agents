import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1

-- Reduction Erdos677.erdos_677.R2.H2.R1.H2.R2 of step Erdos677.erdos_677.R2.H2.R1.H2
-- Credit: @T-Julsgaard

/-!
# Erdős 677, length six: four cubic equations

This file is about blocks of length six. Blocks of length five are in a separate reduction,
`Erdos677.erdos_677.R2.H2.R1.H1.R1`. The parent step `H2` of reduction `R2.H2.R1` covers every length `k ≥ 6`.
Here `H1` is the case `k = 6`, written as explicit equations, and `H2` is the case `k ≥ 7`.

For a window `n+1, …, n+6` let `P(n)` be its product and `L(n)` its lcm. The defect `D(n) = P(n) / L(n)` is
`D(n) = 2^e · 3 · 5^c` with `e = 3` if `n % 4` is 2 or 3 (two multiples of 4 in the window) and `e = 2` otherwise,
and `c = 1` if `n % 5 = 4` (two multiples of 5) and `c = 0` otherwise (lemma `window6`). Proof: `L(n) = lcm(L₅, n+6)`
with the parent's 5-window formula `R · L₅ = P₅`, so `D(n) = R · gcd(L₅, n+6) = gcd(P₅, R · (n+6))`. This gcd
divides `120 R`, hence 2880, because `P₅ + 120 = (n+6)(n⁴ + 9n³ + 31n² + 39n + 40)`. So it depends only on
`n mod 2880`, and a table checked by `decide` gives its value.

Pairing the outer, middle and inner factors gives `P(n) = U(U+4)(U+6)` with `U = (n+1)(n+6)`. An equality of the
lcms is therefore the cubic equation `D(n) · V(V+4)(V+6) = D(m) · U(U+4)(U+6)` with `V = (m+1)(m+6)`. The defect
takes the values 12, 24, 60 and 120, so the reduced ratio `D(m)/D(n)` is 2, 5/2, 5 or 10. These are the four
elliptic curves `a F(V) = b F(U)`, `F(s) = s(s+4)(s+6)`, `b/a ∈ {2, 5/2, 5, 10}`, of Danesh and Bianchetti, §8.2
(doi:10.14445/22315373/IJMTT-V72I9P101).

* `H1` (length six): `D(n) · V(V+4)(V+6) ≠ D(m) · U(U+4)(U+6)` for `m ≥ n + 6`.
* `H2`: lengths at least seven.
-/

namespace OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R2

/-- Length six, as cubic equations in `U = (n+1)(n+6)` and `V = (m+1)(m+6)` (see the module docstring). -/
def H1 : Prop :=
  ∀ m n : ℕ, n + 6 ≤ m →
    (if 2 ≤ n % 4 then 8 else 4) * 3 * (if n % 5 = 4 then 5 else 1) *
        ((m + 1) * (m + 6) * ((m + 1) * (m + 6) + 4) * ((m + 1) * (m + 6) + 6)) ≠
      (if 2 ≤ m % 4 then 8 else 4) * 3 * (if m % 5 = 4 then 5 else 1) *
        ((n + 1) * (n + 6) * ((n + 1) * (n + 6) + 4) * ((n + 1) * (n + 6) + 6))

/-- Lengths at least 7. -/
def H2 : Prop :=
  ∀ m n k : ℕ, 7 ≤ k → m ≥ n + k → Finset.lcmInterval m k ≠ Finset.lcmInterval n k

lemma P5_mod (n : ℕ) :
    (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) % 2880 =
      (n % 2880 + 1) * (n % 2880 + 2) * (n % 2880 + 3) * (n % 2880 + 4) * (n % 2880 + 5) % 2880 := by
  have h : n ≡ n % 2880 [MOD 2880] := (Nat.mod_modEq n 2880).symm
  exact (((((h.add_right 1).mul (h.add_right 2)).mul (h.add_right 3)).mul (h.add_right 4)).mul (h.add_right 5))

lemma R_mod (n : ℕ) :
    (if (n + 3) % 2 = 1 then 2 else if (n + 3) % 4 = 2 then 8 else 4) * (if (n + 3) % 3 = 0 then 1 else 3) =
    (if (n % 2880 + 3) % 2 = 1 then 2 else if (n % 2880 + 3) % 4 = 2 then 8 else 4) *
      (if (n % 2880 + 3) % 3 = 0 then 1 else 3) := by
  have h2 : (n + 3) % 2 = (n % 2880 + 3) % 2 := by omega
  have h4 : (n + 3) % 4 = (n % 2880 + 3) % 4 := by omega
  have h3 : (n + 3) % 3 = (n % 2880 + 3) % 3 := by omega
  rw [h2, h4, h3]

lemma Q_mod (n : ℕ) :
    (if (n + 3) % 2 = 1 then 2 else if (n + 3) % 4 = 2 then 8 else 4) * (if (n + 3) % 3 = 0 then 1 else 3) *
        (n + 6) % 2880 =
      (if (n % 2880 + 3) % 2 = 1 then 2 else if (n % 2880 + 3) % 4 = 2 then 8 else 4) *
        (if (n % 2880 + 3) % 3 = 0 then 1 else 3) * (n % 2880 + 6) % 2880 := by
  have h : n ≡ n % 2880 [MOD 2880] := (Nat.mod_modEq n 2880).symm
  rw [R_mod]
  exact (h.add_right 6).mul_left _

lemma D_mod (n : ℕ) :
    (if 2 ≤ n % 4 then 8 else 4) * 3 * (if n % 5 = 4 then 5 else 1) =
      (if 2 ≤ n % 2880 % 4 then 8 else 4) * 3 * (if n % 2880 % 5 = 4 then 5 else 1) := by
  have h4 : n % 4 = n % 2880 % 4 := by omega
  have h5 : n % 5 = n % 2880 % 5 := by omega
  rw [h4, h5]

set_option maxRecDepth 20000 in
/-- The residue table, checked for every `r < 2880`. -/
lemma table_bool :
    (List.range 2880).all (fun r =>
      Nat.gcd ((r + 1) * (r + 2) * (r + 3) * (r + 4) * (r + 5) % 2880)
          (Nat.gcd ((if (r + 3) % 2 = 1 then 2 else if (r + 3) % 4 = 2 then 8 else 4) *
            (if (r + 3) % 3 = 0 then 1 else 3) * (r + 6) % 2880) 2880) ==
        (if 2 ≤ r % 4 then 8 else 4) * 3 * (if r % 5 = 4 then 5 else 1)) = true := by
  decide

lemma table (r : ℕ) (hr : r < 2880) :
    Nat.gcd ((r + 1) * (r + 2) * (r + 3) * (r + 4) * (r + 5) % 2880)
        (Nat.gcd ((if (r + 3) % 2 = 1 then 2 else if (r + 3) % 4 = 2 then 8 else 4) *
          (if (r + 3) % 3 = 0 then 1 else 3) * (r + 6) % 2880) 2880) =
      (if 2 ≤ r % 4 then 8 else 4) * 3 * (if r % 5 = 4 then 5 else 1) := by
  have h := List.all_eq_true.mp table_bool r (List.mem_range.mpr hr)
  simpa using h

/-- The 6-window formula: `D(n) · lcm(n+1, …, n+6) = (n+1)⋯(n+6)`. -/
lemma window6 (n : ℕ) :
    (if 2 ≤ n % 4 then 8 else 4) * 3 * (if n % 5 = 4 then 5 else 1) *
      Nat.lcm (Nat.lcm (Nat.lcm (n + 1) (Nat.lcm (n + 2) (Nat.lcm (n + 3) (n + 4)))) (n + 5)) (n + 6) =
    (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6) := by
  set L5 := Nat.lcm (Nat.lcm (n + 1) (Nat.lcm (n + 2) (Nat.lcm (n + 3) (n + 4)))) (n + 5) with hL5
  set R := (if (n + 3) % 2 = 1 then 2 else if (n + 3) % 4 = 2 then 8 else 4) *
    (if (n + 3) % 3 = 0 then 1 else 3) with hR
  have W5 := OMA.R_Erdos677_erdos_677_R2_H2_R1.window5 n
  rw [← hL5, ← hR] at W5
  set P5 := (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) with hP5
  -- G = gcd(P5, R (n+6)) = R gcd(L5, n+6)
  have hG : R * Nat.gcd L5 (n + 6) = Nat.gcd P5 (R * (n + 6)) := by
    rw [← Nat.gcd_mul_left, W5]
  -- G divides 2880
  have hR24 : R ∣ 24 := by
    rw [hR]; split_ifs <;> norm_num
  have hdiv : Nat.gcd P5 (R * (n + 6)) ∣ 2880 := by
    have hP : P5 + 120 = (n + 6) * (n ^ 4 + 9 * n ^ 3 + 31 * n ^ 2 + 39 * n + 40) := by rw [hP5]; ring
    have a1 : Nat.gcd P5 (R * (n + 6)) ∣ R * P5 :=
      Dvd.dvd.mul_left (Nat.gcd_dvd_left _ _) _
    have a2 : Nat.gcd P5 (R * (n + 6)) ∣ R * (n + 6) * (n ^ 4 + 9 * n ^ 3 + 31 * n ^ 2 + 39 * n + 40) :=
      Dvd.dvd.mul_right (Nat.gcd_dvd_right _ _) _
    have e : R * (n + 6) * (n ^ 4 + 9 * n ^ 3 + 31 * n ^ 2 + 39 * n + 40) = R * P5 + R * 120 := by
      rw [mul_assoc, ← hP]; ring
    rw [e] at a2
    have a3 : Nat.gcd P5 (R * (n + 6)) ∣ R * 120 := (Nat.dvd_add_right a1).mp a2
    obtain ⟨t, ht⟩ := hR24
    exact a3.trans ⟨t, by rw [show (2880 : ℕ) = 24 * 120 by norm_num, ht]; ring⟩
  have hG' : Nat.gcd P5 (R * (n + 6)) = (if 2 ≤ n % 4 then 8 else 4) * 3 * (if n % 5 = 4 then 5 else 1) := by
    rw [OMA.R_Erdos677_erdos_677_R2_H2_R1.gcd_eq_of_dvd_mod _ _ _ hdiv, hP5, hR, P5_mod, Q_mod, D_mod]
    exact table (n % 2880) (Nat.mod_lt _ (by norm_num))
  rw [← hG', ← hG]
  have hgl := Nat.gcd_mul_lcm L5 (n + 6)
  calc R * Nat.gcd L5 (n + 6) * Nat.lcm L5 (n + 6)
      = R * (Nat.gcd L5 (n + 6) * Nat.lcm L5 (n + 6)) := by ring
    _ = R * L5 * (n + 6) := by rw [hgl]; ring
    _ = P5 * (n + 6) := by rw [W5]
    _ = (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6) := by rw [hP5]

lemma lcmInterval_six (n : ℕ) :
    Finset.lcmInterval n 6 =
      Nat.lcm (Nat.lcm (Nat.lcm (n + 1) (Nat.lcm (n + 2) (Nat.lcm (n + 3) (n + 4)))) (n + 5)) (n + 6) := by
  have hs : Finset.Ioc n (n + 6) = insert (n + 6) (Finset.Ioc n (n + 5)) := by
    ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  rw [← OMA.R_Erdos677_erdos_677_R2_H2_R1.lcmInterval_five, Nat.lcm_comm]
  simp only [Finset.lcmInterval, hs, Finset.lcm_insert, id]
  rfl

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R2_H2_R1.H2 := by
  intro h1 h2 m n k hk hm heq
  rcases (show k = 6 ∨ 7 ≤ k by omega) with rfl | h7
  · rw [lcmInterval_six, lcmInterval_six] at heq
    have wm := window6 m
    have wn := window6 n
    rw [heq] at wm
    apply h1 m n hm
    have em : (m + 1) * (m + 6) * ((m + 1) * (m + 6) + 4) * ((m + 1) * (m + 6) + 6) =
        (m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6) := by ring
    have en : (n + 1) * (n + 6) * ((n + 1) * (n + 6) + 4) * ((n + 1) * (n + 6) + 6) =
        (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6) := by ring
    rw [em, en, ← wm, ← wn]
    ring
  · exact h2 m n k h7 hm heq

end OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R2
