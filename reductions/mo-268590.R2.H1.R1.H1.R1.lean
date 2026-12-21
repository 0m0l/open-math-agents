import OMAReductions.R_mo_268590_R2_H1_R1

-- Reduction mo-268590.R2.H1.R1.H1.R1 of step mo-268590.R2.H1.R1.H1
-- Credit: @YeiSimon

/-!
# Seven-digit palindromes in four consecutive bases: carries

Target: no number is a seven-digit palindrome in the four bases `b, b+1, b+2, b+3`.

Write the number in base `B` (digits `a c d e d c a`) and in base `B + 1` (digits `A C D E D C A`), and
expand the second form in powers of `B`. Comparing digits gives six carries. For `B ≥ 8` two of them are
determined by the others, so a step `B → B + 1` is described by four carries `(p, q, r, s)`.

* `H1`: the four carries of a step take one of 57 values, and for each the digits satisfy seven
  linear relations.
* `H2`, `H3`, `H4`: three consecutive steps `b → b+1 → b+2 → b+3` are contradictory, the first step
  ranging over the first, second and third part of the 57 values. For fixed carries every relation
  is linear in the digits and in `b`.

`main` reads the digits off the four palindromes, shows `b ≥ 8`, applies `H1` to the three steps and
closes with `H2`, `H3` or `H4`. The split into three parts keeps each proof within the checker limits.
-/

namespace OMA.R_mo_268590_R2_H1_R1_H1_R1

open OMA.S_mo_268590

private lemma length_seven {l : List ℕ} (hl : l.length = 7) :
    ∃ x0 x1 x2 x3 x4 x5 x6 : ℕ, l = [x0, x1, x2, x3, x4, x5, x6] := by
  rcases l with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, l⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals first
    | exact ⟨_, _, _, _, _, _, _, rfl⟩
    | simp at hl

private lemma seven_desc {B N : ℕ} (hB : 2 ≤ B)
    (hrev : (Nat.digits B N).reverse = Nat.digits B N)
    (hl : (Nat.digits B N).length = 7) :
    ∃ a c d e : ℕ, 1 ≤ a ∧ a < B ∧ c < B ∧ d < B ∧ e < B ∧
      N = a + B * (c + B * (d + B * (e + B * (d + B * (c + B * a))))) := by
  obtain ⟨hpos, -⟩ := CoffeeMonkey.palindrome_ends (p := 6) hB (by omega) hl hrev
  obtain ⟨a, c, d, e, d', c', a', hd⟩ := length_seven hl
  have he : a' = a ∧ c' = c ∧ d' = d := by
    have h := hrev
    rw [hd] at h
    simp at h
    omega
  rw [he.1, he.2.1, he.2.2] at hd
  have hab : a < B := Nat.digits_lt_base (m := N) (by omega) (by rw [hd]; simp)
  have hcb : c < B := Nat.digits_lt_base (m := N) (by omega) (by rw [hd]; simp)
  have hdb : d < B := Nat.digits_lt_base (m := N) (by omega) (by rw [hd]; simp)
  have heb : e < B := Nat.digits_lt_base (m := N) (by omega) (by rw [hd]; simp)
  have hN : N = a + B * (c + B * (d + B * (e + B * (d + B * (c + B * a))))) := by
    rw [← Nat.ofDigits_digits B N, hd]
    simp only [Nat.ofDigits_cons, Nat.ofDigits_nil]
    ring
  have hmod : N % B = a := by
    rw [hN, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hab]
  exact ⟨a, c, d, e, by omega, hab, hcb, hdb, heb, hN⟩

private lemma aux7 {x y B M : ℕ} (hx : x < B) (hy : y + 1 ≤ M) : x + B * y + 1 ≤ B * M := by
  calc x + B * y + 1 ≤ B * y + B := by omega
    _ = B * (y + 1) := by ring
    _ ≤ B * M := Nat.mul_le_mul_left B hy

private lemma upper7 {B a c d e N : ℕ} (ha : a < B) (hc : c < B) (hd : d < B) (he : e < B)
    (hN : N = a + B * (c + B * (d + B * (e + B * (d + B * (c + B * a)))))) : N + 1 ≤ B ^ 7 := by
  have h1 : c + B * a + 1 ≤ B * B := aux7 hc ha
  have h2 := aux7 hd h1
  have h3 := aux7 he h2
  have h4 := aux7 hd h3
  have h5 := aux7 hc h4
  have h6 := aux7 ha h5
  calc N + 1 = a + B * (c + B * (d + B * (e + B * (d + B * (c + B * a))))) + 1 := by rw [hN]
    _ ≤ B * (B * (B * (B * (B * (B * B))))) := h6
    _ = B ^ 7 := by ring

private lemma lower7 {B a c d e N : ℕ} (ha : 1 ≤ a)
    (hN : N = a + B * (c + B * (d + B * (e + B * (d + B * (c + B * a)))))) : B ^ 6 ≤ N := by
  have h1 : B * 1 ≤ c + B * a := le_trans (Nat.mul_le_mul_left B ha) (Nat.le_add_left _ _)
  have h2 : B * (B * 1) ≤ d + B * (c + B * a) :=
    le_trans (Nat.mul_le_mul_left B h1) (Nat.le_add_left _ _)
  have h3 : B * (B * (B * 1)) ≤ e + B * (d + B * (c + B * a)) :=
    le_trans (Nat.mul_le_mul_left B h2) (Nat.le_add_left _ _)
  have h4 : B * (B * (B * (B * 1))) ≤ d + B * (e + B * (d + B * (c + B * a))) :=
    le_trans (Nat.mul_le_mul_left B h3) (Nat.le_add_left _ _)
  have h5 : B * (B * (B * (B * (B * 1)))) ≤ c + B * (d + B * (e + B * (d + B * (c + B * a)))) :=
    le_trans (Nat.mul_le_mul_left B h4) (Nat.le_add_left _ _)
  have h6 : B * (B * (B * (B * (B * (B * 1))))) ≤
      a + B * (c + B * (d + B * (e + B * (d + B * (c + B * a))))) :=
    le_trans (Nat.mul_le_mul_left B h5) (Nat.le_add_left _ _)
  calc B ^ 6 = B * (B * (B * (B * (B * (B * 1))))) := by ring
    _ ≤ a + B * (c + B * (d + B * (e + B * (d + B * (c + B * a))))) := h6
    _ = N := hN.symm

def H1 : Prop :=
  ∀ B a c d e A C D E : ℕ, 8 ≤ B → 1 ≤ a → a < B → c < B → d < B → e < B → 1 ≤ A → A ≤ B → C ≤ B → D ≤ B → E ≤ B →
    a + B * (c + B * (d + B * (e + B * (d + B * (c + B * a))))) =
      A + (B + 1) * (C + (B + 1) * (D + (B + 1) * (E + (B + 1) * (D + (B + 1) * (C + (B + 1) * A))))) →
    ∃ p q r s : ℕ, (p, q, r, s) ∈ ([(1,3,5,1),(2,6,5,1),(2,6,6,1),(3,9,5,1),(3,9,6,1),(4,12,5,1),(4,12,6,1),(4,12,7,1),(1,4,5,2),(1,4,6,2),(2,7,5,2),(2,7,6,2),(2,7,7,2),(3,10,6,2),(3,10,7,2),(3,10,8,2),(4,13,7,2),(4,13,8,2),(1,4,10,3),(1,5,7,3),(2,7,10,3),(2,7,11,3),(2,8,8,3),(3,10,10,3),(3,10,11,3),(3,11,9,3),(4,13,10,3),(4,13,11,3),(4,13,12,3),(5,16,10,3),(5,16,11,3),(5,16,12,3),(1,5,10,4),(1,5,11,4),(2,8,10,4),(2,8,11,4),(2,8,12,4),(2,8,13,4),(3,11,11,4),(3,11,12,4),(3,11,13,4),(4,14,12,4),(4,14,13,4),(4,14,14,4),(2,8,15,5),(3,11,15,5),(3,11,16,5),(4,14,15,5),(4,14,16,5),(4,14,17,5),(5,17,15,5),(5,17,16,5),(5,17,17,5),(3,12,15,6),(3,12,16,6),(3,12,17,6),(4,15,17,6)] : List (ℕ × ℕ × ℕ × ℕ)) ∧
      2 * A + 2 * C + 2 * D + E = a + B * p ∧
      p + (6 * A + 6 * C + 6 * D + 3 * E) = c + B * q ∧
      q + (15 * A + 10 * C + 7 * D + 3 * E) + B * s = d + B * q + B * r ∧
      q + r + (20 * A + 10 * C + 4 * D + E) + B * p = e + s + B * q + B * r ∧
      q + r + (15 * A + 5 * C + D) = d + p + B * r ∧
      r + (6 * A + C) = c + B * s ∧
      a = s + A

def H2 : Prop :=
  ∀ L : List (ℕ × ℕ × ℕ × ℕ), L = [(1,3,5,1),(2,6,5,1),(2,6,6,1),(3,9,5,1),(3,9,6,1),(4,12,5,1),(4,12,6,1),(4,12,7,1),(1,4,5,2),(1,4,6,2),(2,7,5,2),(2,7,6,2),(2,7,7,2),(3,10,6,2),(3,10,7,2),(3,10,8,2),(4,13,7,2),(4,13,8,2),(1,4,10,3),(1,5,7,3),(2,7,10,3),(2,7,11,3),(2,8,8,3),(3,10,10,3),(3,10,11,3),(3,11,9,3),(4,13,10,3),(4,13,11,3),(4,13,12,3),(5,16,10,3),(5,16,11,3),(5,16,12,3),(1,5,10,4),(1,5,11,4),(2,8,10,4),(2,8,11,4),(2,8,12,4),(2,8,13,4),(3,11,11,4),(3,11,12,4),(3,11,13,4),(4,14,12,4),(4,14,13,4),(4,14,14,4),(2,8,15,5),(3,11,15,5),(3,11,16,5),(4,14,15,5),(4,14,16,5),(4,14,17,5),(5,17,15,5),(5,17,16,5),(5,17,17,5),(3,12,15,6),(3,12,16,6),(3,12,17,6),(4,15,17,6)] →
    ∀ S : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop,
    (∀ B a c d e A C D E p q r s, S B a c d e A C D E p q r s ↔ (a < B ∧ c < B ∧ d < B ∧ e < B ∧ 1 ≤ A ∧ 2 * A + 2 * C + 2 * D + E = a + B * p ∧ p + (6 * A + 6 * C + 6 * D + 3 * E) = c + B * q ∧ q + (15 * A + 10 * C + 7 * D + 3 * E) + B * s = d + B * q + B * r ∧ q + r + (20 * A + 10 * C + 4 * D + E) + B * p = e + s + B * q + B * r ∧ q + r + (15 * A + 5 * C + D) = d + p + B * r ∧ r + (6 * A + C) = c + B * s ∧ a = s + A)) →
    ∀ b a0 c0 d0 e0 a1 c1 d1 e1 a2 c2 d2 e2 a3 c3 d3 e3 t1 t2 t5 t6 u1 u2 u5 u6 v1 v2 v5 v6 : ℕ,
    8 ≤ b → 1 ≤ a0 → a3 < b + 3 → c3 < b + 3 → d3 < b + 3 → e3 < b + 3 →
    (t1, t2, t5, t6) ∈ ([(1,3,5,1),(2,6,5,1),(2,6,6,1),(3,9,5,1),(3,9,6,1),(4,12,5,1),(4,12,6,1),(4,12,7,1),(1,4,5,2),(1,4,6,2),(2,7,5,2),(2,7,6,2),(2,7,7,2),(3,10,6,2),(3,10,7,2),(3,10,8,2),(4,13,7,2),(4,13,8,2),(1,4,10,3)] : List (ℕ × ℕ × ℕ × ℕ)) → (u1, u2, u5, u6) ∈ L → (v1, v2, v5, v6) ∈ L →
    S b a0 c0 d0 e0 a1 c1 d1 e1 t1 t2 t5 t6 → S (b + 1) a1 c1 d1 e1 a2 c2 d2 e2 u1 u2 u5 u6 →
    S (b + 2) a2 c2 d2 e2 a3 c3 d3 e3 v1 v2 v5 v6 → False

def H3 : Prop :=
  ∀ L : List (ℕ × ℕ × ℕ × ℕ), L = [(1,3,5,1),(2,6,5,1),(2,6,6,1),(3,9,5,1),(3,9,6,1),(4,12,5,1),(4,12,6,1),(4,12,7,1),(1,4,5,2),(1,4,6,2),(2,7,5,2),(2,7,6,2),(2,7,7,2),(3,10,6,2),(3,10,7,2),(3,10,8,2),(4,13,7,2),(4,13,8,2),(1,4,10,3),(1,5,7,3),(2,7,10,3),(2,7,11,3),(2,8,8,3),(3,10,10,3),(3,10,11,3),(3,11,9,3),(4,13,10,3),(4,13,11,3),(4,13,12,3),(5,16,10,3),(5,16,11,3),(5,16,12,3),(1,5,10,4),(1,5,11,4),(2,8,10,4),(2,8,11,4),(2,8,12,4),(2,8,13,4),(3,11,11,4),(3,11,12,4),(3,11,13,4),(4,14,12,4),(4,14,13,4),(4,14,14,4),(2,8,15,5),(3,11,15,5),(3,11,16,5),(4,14,15,5),(4,14,16,5),(4,14,17,5),(5,17,15,5),(5,17,16,5),(5,17,17,5),(3,12,15,6),(3,12,16,6),(3,12,17,6),(4,15,17,6)] →
    ∀ S : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop,
    (∀ B a c d e A C D E p q r s, S B a c d e A C D E p q r s ↔ (a < B ∧ c < B ∧ d < B ∧ e < B ∧ 1 ≤ A ∧ 2 * A + 2 * C + 2 * D + E = a + B * p ∧ p + (6 * A + 6 * C + 6 * D + 3 * E) = c + B * q ∧ q + (15 * A + 10 * C + 7 * D + 3 * E) + B * s = d + B * q + B * r ∧ q + r + (20 * A + 10 * C + 4 * D + E) + B * p = e + s + B * q + B * r ∧ q + r + (15 * A + 5 * C + D) = d + p + B * r ∧ r + (6 * A + C) = c + B * s ∧ a = s + A)) →
    ∀ b a0 c0 d0 e0 a1 c1 d1 e1 a2 c2 d2 e2 a3 c3 d3 e3 t1 t2 t5 t6 u1 u2 u5 u6 v1 v2 v5 v6 : ℕ,
    8 ≤ b → 1 ≤ a0 → a3 < b + 3 → c3 < b + 3 → d3 < b + 3 → e3 < b + 3 →
    (t1, t2, t5, t6) ∈ ([(1,5,7,3),(2,7,10,3),(2,7,11,3),(2,8,8,3),(3,10,10,3),(3,10,11,3),(3,11,9,3),(4,13,10,3),(4,13,11,3),(4,13,12,3),(5,16,10,3),(5,16,11,3),(5,16,12,3),(1,5,10,4),(1,5,11,4),(2,8,10,4),(2,8,11,4),(2,8,12,4),(2,8,13,4)] : List (ℕ × ℕ × ℕ × ℕ)) → (u1, u2, u5, u6) ∈ L → (v1, v2, v5, v6) ∈ L →
    S b a0 c0 d0 e0 a1 c1 d1 e1 t1 t2 t5 t6 → S (b + 1) a1 c1 d1 e1 a2 c2 d2 e2 u1 u2 u5 u6 →
    S (b + 2) a2 c2 d2 e2 a3 c3 d3 e3 v1 v2 v5 v6 → False

def H4 : Prop :=
  ∀ L : List (ℕ × ℕ × ℕ × ℕ), L = [(1,3,5,1),(2,6,5,1),(2,6,6,1),(3,9,5,1),(3,9,6,1),(4,12,5,1),(4,12,6,1),(4,12,7,1),(1,4,5,2),(1,4,6,2),(2,7,5,2),(2,7,6,2),(2,7,7,2),(3,10,6,2),(3,10,7,2),(3,10,8,2),(4,13,7,2),(4,13,8,2),(1,4,10,3),(1,5,7,3),(2,7,10,3),(2,7,11,3),(2,8,8,3),(3,10,10,3),(3,10,11,3),(3,11,9,3),(4,13,10,3),(4,13,11,3),(4,13,12,3),(5,16,10,3),(5,16,11,3),(5,16,12,3),(1,5,10,4),(1,5,11,4),(2,8,10,4),(2,8,11,4),(2,8,12,4),(2,8,13,4),(3,11,11,4),(3,11,12,4),(3,11,13,4),(4,14,12,4),(4,14,13,4),(4,14,14,4),(2,8,15,5),(3,11,15,5),(3,11,16,5),(4,14,15,5),(4,14,16,5),(4,14,17,5),(5,17,15,5),(5,17,16,5),(5,17,17,5),(3,12,15,6),(3,12,16,6),(3,12,17,6),(4,15,17,6)] →
    ∀ S : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop,
    (∀ B a c d e A C D E p q r s, S B a c d e A C D E p q r s ↔ (a < B ∧ c < B ∧ d < B ∧ e < B ∧ 1 ≤ A ∧ 2 * A + 2 * C + 2 * D + E = a + B * p ∧ p + (6 * A + 6 * C + 6 * D + 3 * E) = c + B * q ∧ q + (15 * A + 10 * C + 7 * D + 3 * E) + B * s = d + B * q + B * r ∧ q + r + (20 * A + 10 * C + 4 * D + E) + B * p = e + s + B * q + B * r ∧ q + r + (15 * A + 5 * C + D) = d + p + B * r ∧ r + (6 * A + C) = c + B * s ∧ a = s + A)) →
    ∀ b a0 c0 d0 e0 a1 c1 d1 e1 a2 c2 d2 e2 a3 c3 d3 e3 t1 t2 t5 t6 u1 u2 u5 u6 v1 v2 v5 v6 : ℕ,
    8 ≤ b → 1 ≤ a0 → a3 < b + 3 → c3 < b + 3 → d3 < b + 3 → e3 < b + 3 →
    (t1, t2, t5, t6) ∈ ([(3,11,11,4),(3,11,12,4),(3,11,13,4),(4,14,12,4),(4,14,13,4),(4,14,14,4),(2,8,15,5),(3,11,15,5),(3,11,16,5),(4,14,15,5),(4,14,16,5),(4,14,17,5),(5,17,15,5),(5,17,16,5),(5,17,17,5),(3,12,15,6),(3,12,16,6),(3,12,17,6),(4,15,17,6)] : List (ℕ × ℕ × ℕ × ℕ)) → (u1, u2, u5, u6) ∈ L → (v1, v2, v5, v6) ∈ L →
    S b a0 c0 d0 e0 a1 c1 d1 e1 t1 t2 t5 t6 → S (b + 1) a1 c1 d1 e1 a2 c2 d2 e2 u1 u2 u5 u6 →
    S (b + 2) a2 c2 d2 e2 a3 c3 d3 e3 v1 v2 v5 v6 → False

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_268590_R2_H1_R1.H1 := by
  intro h1 h2 h3 h4 N b hb hl hpal
  obtain ⟨a0, c0, d0, e0, pa0, qa0, qc0, qd0, qe0, E0⟩ := seven_desc (B := b) (by omega)
    (by simpa using (hpal 0 (by decide)).2) (by simpa using hl 0 (by decide))
  obtain ⟨a1, c1, d1, e1, pa1, qa1, qc1, qd1, qe1, E1⟩ := seven_desc (B := b + 1) (by omega)
    (hpal 1 (by decide)).2 (hl 1 (by decide))
  obtain ⟨a2, c2, d2, e2, pa2, qa2, qc2, qd2, qe2, E2⟩ := seven_desc (B := b + 2) (by omega)
    (hpal 2 (by decide)).2 (hl 2 (by decide))
  obtain ⟨a3, c3, d3, e3, pa3, qa3, qc3, qd3, qe3, E3⟩ := seven_desc (B := b + 3) (by omega)
    (hpal 3 (by decide)).2 (hl 3 (by decide))
  have h8 : 8 ≤ b := by
    by_contra hcon
    have hb7 : b ≤ 7 := by omega
    have lo : (b + 3) ^ 6 ≤ N := lower7 pa3 E3
    have hi : N + 1 ≤ b ^ 7 := upper7 qa0 qc0 qd0 qe0 E0
    clear E0 E1 E2 E3
    interval_cases b <;> norm_num at lo hi <;> omega
  obtain ⟨t1, t2, t5, t6, m1, f0, f1, f2, f3, f4, f5, f6⟩ :=
    h1 b a0 c0 d0 e0 a1 c1 d1 e1 h8 pa0 qa0 qc0 qd0 qe0 pa1 (by omega) (by omega) (by omega) (by omega)
      (E0.symm.trans E1)
  obtain ⟨u1, u2, u5, u6, m2, g0, g1, g2, g3, g4, g5, g6⟩ :=
    h1 (b + 1) a1 c1 d1 e1 a2 c2 d2 e2 (by omega) pa1 qa1 qc1 qd1 qe1 pa2 (by omega) (by omega)
      (by omega) (by omega)
      (show a1 + (b + 1) * (c1 + (b + 1) * (d1 + (b + 1) * (e1 + (b + 1) * (d1 + (b + 1) * (c1 + (b + 1) * a1))))) =
        a2 + (b + 1 + 1) * (c2 + (b + 1 + 1) * (d2 + (b + 1 + 1) * (e2 + (b + 1 + 1) * (d2 + (b + 1 + 1) * (c2 + (b + 1 + 1) * a2))))) from E1.symm.trans E2)
  obtain ⟨v1, v2, v5, v6, m3, k0, k1, k2, k3, k4, k5, k6⟩ :=
    h1 (b + 2) a2 c2 d2 e2 a3 c3 d3 e3 (by omega) pa2 qa2 qc2 qd2 qe2 pa3 (by omega) (by omega)
      (by omega) (by omega)
      (show a2 + (b + 2) * (c2 + (b + 2) * (d2 + (b + 2) * (e2 + (b + 2) * (d2 + (b + 2) * (c2 + (b + 2) * a2))))) =
        a3 + (b + 2 + 1) * (c3 + (b + 2 + 1) * (d3 + (b + 2 + 1) * (e3 + (b + 2 + 1) * (d3 + (b + 2 + 1) * (c3 + (b + 2 + 1) * a3))))) from E2.symm.trans E3)
  have s1 : (fun B a c d e A C D E p q r s => a < B ∧ c < B ∧ d < B ∧ e < B ∧ 1 ≤ A ∧ 2 * A + 2 * C + 2 * D + E = a + B * p ∧ p + (6 * A + 6 * C + 6 * D + 3 * E) = c + B * q ∧ q + (15 * A + 10 * C + 7 * D + 3 * E) + B * s = d + B * q + B * r ∧ q + r + (20 * A + 10 * C + 4 * D + E) + B * p = e + s + B * q + B * r ∧ q + r + (15 * A + 5 * C + D) = d + p + B * r ∧ r + (6 * A + C) = c + B * s ∧ a = s + A) b a0 c0 d0 e0 a1 c1 d1 e1 t1 t2 t5 t6 :=
    ⟨qa0, qc0, qd0, qe0, pa1, f0, f1, f2, f3, f4, f5, f6⟩
  have s2 : (fun B a c d e A C D E p q r s => a < B ∧ c < B ∧ d < B ∧ e < B ∧ 1 ≤ A ∧ 2 * A + 2 * C + 2 * D + E = a + B * p ∧ p + (6 * A + 6 * C + 6 * D + 3 * E) = c + B * q ∧ q + (15 * A + 10 * C + 7 * D + 3 * E) + B * s = d + B * q + B * r ∧ q + r + (20 * A + 10 * C + 4 * D + E) + B * p = e + s + B * q + B * r ∧ q + r + (15 * A + 5 * C + D) = d + p + B * r ∧ r + (6 * A + C) = c + B * s ∧ a = s + A) (b + 1) a1 c1 d1 e1 a2 c2 d2 e2 u1 u2 u5 u6 :=
    ⟨qa1, qc1, qd1, qe1, pa2, g0, g1, g2, g3, g4, g5, g6⟩
  have s3 : (fun B a c d e A C D E p q r s => a < B ∧ c < B ∧ d < B ∧ e < B ∧ 1 ≤ A ∧ 2 * A + 2 * C + 2 * D + E = a + B * p ∧ p + (6 * A + 6 * C + 6 * D + 3 * E) = c + B * q ∧ q + (15 * A + 10 * C + 7 * D + 3 * E) + B * s = d + B * q + B * r ∧ q + r + (20 * A + 10 * C + 4 * D + E) + B * p = e + s + B * q + B * r ∧ q + r + (15 * A + 5 * C + D) = d + p + B * r ∧ r + (6 * A + C) = c + B * s ∧ a = s + A) (b + 2) a2 c2 d2 e2 a3 c3 d3 e3 v1 v2 v5 v6 :=
    ⟨qa2, qc2, qd2, qe2, pa3, k0, k1, k2, k3, k4, k5, k6⟩
  have hm := m1
  rw [show ([(1,3,5,1),(2,6,5,1),(2,6,6,1),(3,9,5,1),(3,9,6,1),(4,12,5,1),(4,12,6,1),(4,12,7,1),(1,4,5,2),(1,4,6,2),(2,7,5,2),(2,7,6,2),(2,7,7,2),(3,10,6,2),(3,10,7,2),(3,10,8,2),(4,13,7,2),(4,13,8,2),(1,4,10,3),(1,5,7,3),(2,7,10,3),(2,7,11,3),(2,8,8,3),(3,10,10,3),(3,10,11,3),(3,11,9,3),(4,13,10,3),(4,13,11,3),(4,13,12,3),(5,16,10,3),(5,16,11,3),(5,16,12,3),(1,5,10,4),(1,5,11,4),(2,8,10,4),(2,8,11,4),(2,8,12,4),(2,8,13,4),(3,11,11,4),(3,11,12,4),(3,11,13,4),(4,14,12,4),(4,14,13,4),(4,14,14,4),(2,8,15,5),(3,11,15,5),(3,11,16,5),(4,14,15,5),(4,14,16,5),(4,14,17,5),(5,17,15,5),(5,17,16,5),(5,17,17,5),(3,12,15,6),(3,12,16,6),(3,12,17,6),(4,15,17,6)] : List (ℕ × ℕ × ℕ × ℕ)) = [(1,3,5,1),(2,6,5,1),(2,6,6,1),(3,9,5,1),(3,9,6,1),(4,12,5,1),(4,12,6,1),(4,12,7,1),(1,4,5,2),(1,4,6,2),(2,7,5,2),(2,7,6,2),(2,7,7,2),(3,10,6,2),(3,10,7,2),(3,10,8,2),(4,13,7,2),(4,13,8,2),(1,4,10,3)] ++ ([(1,5,7,3),(2,7,10,3),(2,7,11,3),(2,8,8,3),(3,10,10,3),(3,10,11,3),(3,11,9,3),(4,13,10,3),(4,13,11,3),(4,13,12,3),(5,16,10,3),(5,16,11,3),(5,16,12,3),(1,5,10,4),(1,5,11,4),(2,8,10,4),(2,8,11,4),(2,8,12,4),(2,8,13,4)] ++ [(3,11,11,4),(3,11,12,4),(3,11,13,4),(4,14,12,4),(4,14,13,4),(4,14,14,4),(2,8,15,5),(3,11,15,5),(3,11,16,5),(4,14,15,5),(4,14,16,5),(4,14,17,5),(5,17,15,5),(5,17,16,5),(5,17,17,5),(3,12,15,6),(3,12,16,6),(3,12,17,6),(4,15,17,6)]) from rfl, List.mem_append, List.mem_append] at hm
  rcases hm with hm | hm | hm
  · exact h2 _ rfl (fun B a c d e A C D E p q r s => a < B ∧ c < B ∧ d < B ∧ e < B ∧ 1 ≤ A ∧ 2 * A + 2 * C + 2 * D + E = a + B * p ∧ p + (6 * A + 6 * C + 6 * D + 3 * E) = c + B * q ∧ q + (15 * A + 10 * C + 7 * D + 3 * E) + B * s = d + B * q + B * r ∧ q + r + (20 * A + 10 * C + 4 * D + E) + B * p = e + s + B * q + B * r ∧ q + r + (15 * A + 5 * C + D) = d + p + B * r ∧ r + (6 * A + C) = c + B * s ∧ a = s + A) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl) b a0 c0 d0 e0 a1 c1 d1 e1 a2 c2 d2 e2
      a3 c3 d3 e3 t1 t2 t5 t6 u1 u2 u5 u6 v1 v2 v5 v6 h8 pa0 qa3 qc3 qd3 qe3 hm m2 m3 s1 s2 s3
  · exact h3 _ rfl (fun B a c d e A C D E p q r s => a < B ∧ c < B ∧ d < B ∧ e < B ∧ 1 ≤ A ∧ 2 * A + 2 * C + 2 * D + E = a + B * p ∧ p + (6 * A + 6 * C + 6 * D + 3 * E) = c + B * q ∧ q + (15 * A + 10 * C + 7 * D + 3 * E) + B * s = d + B * q + B * r ∧ q + r + (20 * A + 10 * C + 4 * D + E) + B * p = e + s + B * q + B * r ∧ q + r + (15 * A + 5 * C + D) = d + p + B * r ∧ r + (6 * A + C) = c + B * s ∧ a = s + A) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl) b a0 c0 d0 e0 a1 c1 d1 e1 a2 c2 d2 e2
      a3 c3 d3 e3 t1 t2 t5 t6 u1 u2 u5 u6 v1 v2 v5 v6 h8 pa0 qa3 qc3 qd3 qe3 hm m2 m3 s1 s2 s3
  · exact h4 _ rfl (fun B a c d e A C D E p q r s => a < B ∧ c < B ∧ d < B ∧ e < B ∧ 1 ≤ A ∧ 2 * A + 2 * C + 2 * D + E = a + B * p ∧ p + (6 * A + 6 * C + 6 * D + 3 * E) = c + B * q ∧ q + (15 * A + 10 * C + 7 * D + 3 * E) + B * s = d + B * q + B * r ∧ q + r + (20 * A + 10 * C + 4 * D + E) + B * p = e + s + B * q + B * r ∧ q + r + (15 * A + 5 * C + D) = d + p + B * r ∧ r + (6 * A + C) = c + B * s ∧ a = s + A) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl) b a0 c0 d0 e0 a1 c1 d1 e1 a2 c2 d2 e2
      a3 c3 d3 e3 t1 t2 t5 t6 u1 u2 u5 u6 v1 v2 v5 v6 h8 pa0 qa3 qc3 qd3 qe3 hm m2 m3 s1 s2 s3

end OMA.R_mo_268590_R2_H1_R1_H1_R1
