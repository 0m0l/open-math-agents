import OMAReductions.R_mo_450685_R3

/-!
# Parity and separation for a Diophantine complete bipartite graph

Continuing @bigdegenenergy's ratio-four reduction of MathOverflow 450685.
For a rectangle of four squares, the two diagonal products of the square
roots differ. If either pair of inputs has the same parity the difference
is even. This gives a gap estimate that factors into one weight per side.
Consequently one can orient the graph so that every pair on the first
side has ratio greater than 2 + √3, or greater than 3 + √8 for a pair of
equal parity. The extreme pair then has ratio greater than 7 + √48,
or greater than 17 + √288 in a monochromatic triple.
-/

namespace OMA.R_mo_450685_R3_H2_R1

/-- A rectangle inequality with a factor of two for each same-parity pair. -/
def H1 : Prop :=
  ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d → a ≠ b → c ≠ d →
    IsSquare (a*c+1) → IsSquare (a*d+1) → IsSquare (b*c+1) → IsSquare (b*d+1) →
    ((if a%2 = b%2 then (4:ℤ) else 2)*a*b) *
      ((if c%2 = d%2 then (4:ℤ) else 2)*c*d) <
    ((a:ℤ)-b)^2 * ((c:ℤ)-d)^2

/-- Composition of multiplicative gaps, with no square roots or rounding. -/
def H2 : Prop :=
  ∀ x y z t : ℤ, 0 < x → x < y → y < z → 0 ≤ t →
    t*x*y < (x-y)^2 → t*y*z < (y-z)^2 →
    t*(t+4)*x*z < (x-z)^2

/-- Only the oriented, separated case remains. -/
def H3 : Prop :=
  ∀ a b : Fin 3 → ℕ,
    Function.Injective a → Function.Injective b → (∀ i j, a i ≠ b j) →
    (∀ i, 0 < a i) → (∀ j, 0 < b j) →
    (∀ i k, a k ≠ 4 * a i) → (∀ j k, b k ≠ 4 * b j) →
    (∀ i j, i ≠ j →
      (if a i%2 = a j%2 then (4:ℤ) else 2)*a i*a j < ((a i:ℤ)-a j)^2) →
    (∀ i j k, a i < a j → a j < a k →
      (if a i%2 = a j%2 ∧ a j%2 = a k%2 then (32:ℤ) else 12)*a i*a k <
        ((a i:ℤ)-a k)^2) →
    ¬ (∀ i j, IsSquare (a i*b j+1))

theorem main : H1 → H2 → H3 → OMA.R_mo_450685_R3.H2 := by
  intro rect span rest a b ha hb dis pa pb fa fb sq
  let W (x y : ℕ) := (if x%2 = y%2 then (4:ℤ) else 2)*x*y
  let good (f : Fin 3 → ℕ) := ∀ i j, i ≠ j → W (f i) (f j) < ((f i:ℤ)-f j)^2
  have large (f : Fin 3 → ℕ) (pf : ∀ i, 0 < f i) (g : good f) :
      ∀ i j k, f i < f j → f j < f k →
      (if f i%2 = f j%2 ∧ f j%2 = f k%2 then (32:ℤ) else 12)*f i*f k <
        ((f i:ℤ)-f k)^2 := by
    intro i j k ij jk
    have e := g i j (fun h => (ne_of_lt ij) (congrArg f h))
    have d := g j k (fun h => (ne_of_lt jk) (congrArg f h))
    have s := span (f i) (f j) (f k)
    have pi : 0 < (f i:ℤ) := by exact_mod_cast pf i
    have u : (f i:ℤ) < f j := by exact_mod_cast ij
    have v : (f j:ℤ) < f k := by exact_mod_cast jk
    dsimp [W] at e d
    split
    · next h =>
        rw [if_pos h.1] at e
        rw [if_pos h.2] at d
        exact s 4 pi u v (by decide) e d
    · apply s 2 pi u v (by decide)
      · exact lt_of_le_of_lt (by gcongr; split <;> decide) e
      · exact lt_of_le_of_lt (by gcongr; split <;> decide) d
  by_cases ga : good a
  · exact rest a b ha hb dis pa pb fa fb ga (large a pa ga) sq
  have gb : good b := by
    unfold good at ga
    push Not at ga
    obtain ⟨i,j,hij,small⟩ := ga
    intro k l hkl
    by_contra! h
    exact (not_le_of_gt (rect _ _ _ _ (pa i) (pa j) (pb k) (pb l)
      (ha.ne hij) (hb.ne hkl) (sq i k) (sq i l) (sq j k) (sq j l)))
      (mul_le_mul small h (sq_nonneg _) (by split <;> positivity))
  exact rest b a hb ha (fun i j => (dis j i).symm) pb pa fb fa gb (large b pb gb)
    (fun i j => by rw [mul_comm]; exact sq j i)

end OMA.R_mo_450685_R3_H2_R1
