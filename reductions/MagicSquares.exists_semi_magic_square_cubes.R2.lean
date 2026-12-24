import FormalConjectures.Wikipedia.MagicSquares
import Mathlib

namespace OMA.R_MagicSquares_exists_semi_magic_square_cubes_R2

-- The classical three cubes in arithmetic progression theorem.
def H1 : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    a ^ 3 + c ^ 3 = b ^ 3 + b ^ 3 → a = b

-- Two distinct gaps with three common starts in their divisor tables.
-- No cross-row or cross-column exclusions are required.
def H2 : Prop :=
  ∃ (D E : ℕ) (x : Fin 3 → ℕ), 0 < D ∧ D < E ∧
    Function.Injective (fun i => x i ^ 3) ∧ (∀ i, 0 < x i) ∧
    ∀ (i : Fin 3) (d : ℕ), d = D ∨ d = E →
      ∃ h q : ℕ, 0 < h ∧ d = h * q ∧ 4 * q = h ^ 2 + 3 * (2 * x i + h) ^ 2

-- Reading a semimagic matrix a b c / d e f / g h i as
-- a e i / f g b / h c d gives the four additive rectangle relations.
lemma recover_grid (m : Fin 3 → Fin 3 → ℕ) (t : ℕ)
    (hr : ∀ i, ∑ j, m i j = t) (hs : ∀ j, ∑ i, m i j = t) :
    m 0 0 + m 2 0 = m 1 1 + m 1 2 ∧
    m 0 0 + m 0 1 = m 2 2 + m 1 2 ∧
    m 0 0 + m 0 2 = m 2 1 + m 1 1 ∧
    m 0 0 + m 1 0 = m 2 1 + m 2 2 := by
  simp only [Fin.sum_univ_three] at hr hs
  have hr0 := hr 0
  have hr1 := hr 1
  have hr2 := hr 2
  have hs0 := hs 0
  have hs1 := hs 1
  have hs2 := hs 2
  omega

lemma gap_iff (x d : ℕ) :
    (∃ h q : ℕ, 0 < h ∧ d = h * q ∧ 4 * q = h ^ 2 + 3 * (2 * x + h) ^ 2) ↔
    ∃ y : ℕ, x < y ∧ x ^ 3 + d = y ^ 3 := by
  constructor
  · rintro ⟨h, q, hh, rfl, hq⟩
    refine ⟨x + h, by omega, ?_⟩
    have hm : h * (4 * q) = h * (h ^ 2 + 3 * (2 * x + h) ^ 2) :=
      congrArg (fun z : ℕ => h * z) hq
    nlinarith only [hm]
  · rintro ⟨y, hy, he⟩
    obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le hy.le
    refine ⟨h, 3 * x ^ 2 + 3 * x * h + h ^ 2, by omega, ?_, by ring⟩
    nlinarith only [he]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/oeis-a047363.R2.lean#L78-L82 (via LTS Wiki)
private lemma cube_mod_seven {p : ℕ} (h : p % 7 ≠ 0) :
    p ^ 3 % 7 = 1 ∨ p ^ 3 % 7 = 6 := by
  rw [Nat.pow_mod]
  have : p % 7 < 7 := Nat.mod_lt _ (by norm_num)
  interval_cases hr : p % 7 <;> simp_all

-- A filter on either axis. In these two residue classes one endpoint
-- of every admissible gap must be divisible by 7 cubed.
lemma gap_filter (x y d : ℕ) (he : x ^ 3 + d = y ^ 3)
    (hd : d % 7 = 1 ∨ d % 7 = 6) : 343 ∣ x ^ 3 ∨ 343 ∣ y ^ 3 := by
  have lift7 : ∀ a : ℕ, a % 7 = 0 → 343 ∣ a ^ 3 := by
    intro a ha
    obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero ha
    exact ⟨k ^ 3, by ring⟩
  by_cases hx : x % 7 = 0
  · exact Or.inl (lift7 x hx)
  by_cases hy : y % 7 = 0
  · exact Or.inr (lift7 y hy)
  have hx' := cube_mod_seven hx
  have hy' := cube_mod_seven hy
  omega

-- A repeated value on one diagonal of a rectangle makes the two
-- opposite corners and the repeated value an arithmetic progression.
lemma rectangle (r s : Fin 3 → ℕ) (hr : Function.Injective r)
    (hs : Function.Injective s)
    (hc : ∀ i j, ∃ n : ℕ, 0 < n ∧ r i + s j = n ^ 3)
    (hap : ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      a ^ 3 + c ^ 3 = b ^ 3 + b ^ 3 → a = b)
    (i j k l : Fin 3) (he : r i + s j = r k + s l) : i = k ∧ j = l := by
  obtain ⟨a, ha, ea⟩ := hc i l
  obtain ⟨b, hb, eb⟩ := hc i j
  obtain ⟨c, hc', ec⟩ := hc k j
  have hab : a = b := hap a b c ha hb hc' (by omega)
  subst a
  exact ⟨hr (by omega), hs (by omega)⟩

-- The two index maps are orthogonal Latin squares of order three.
set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → type_of% @MagicSquares.exists_semi_magic_square_cubes := by
  intro hap hw
  unfold H2 at hw
  obtain ⟨D, E, x, hD, hE, hx, hp, ht⟩ := hw
  let r : Fin 3 → ℕ := fun i => x i ^ 3
  let s : Fin 3 → ℕ := fun j => if j = 0 then 0 else if j = 1 then D else E
  have hs : Function.Injective s := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [s] at h ⊢ <;> omega
  have hc : ∀ i j, ∃ n : ℕ, 0 < n ∧ r i + s j = n ^ 3 := by
    intro i j
    by_cases hj : j = 0
    · exact ⟨x i, hp i, by simp [hj, s, r]⟩
    · have hde : s j = D ∨ s j = E := by
        by_cases h : j = 1 <;> simp [s, hj, h]
      obtain ⟨y, hy, eq⟩ := (gap_iff (x i) (s j)).mp (ht i (s j) hde)
      exact ⟨y, lt_trans (hp i) hy, eq⟩
  have latin : ∀ i j k l : Fin 3, i + j = k + l → i + 2 * j = k + 2 * l →
      i = k ∧ j = l := by decide
  refine ⟨fun i j => r (i + j) + s (i + 2 * j),
    (r 0 + r 1 + r 2) + (s 0 + s 1 + s 2), ?_, ?_, ?_, ?_⟩
  · intro i k j l he
    obtain ⟨h, h'⟩ := rectangle r s hx hs hc hap (i + j) (i + 2 * j)
      (k + l) (k + 2 * l) he
    exact latin i j k l h h'
  · intro i j
    exact hc (i + j) (i + 2 * j)
  · intro i
    rw [Fin.sum_univ_three]
    fin_cases i
    · change r 0 + s 0 + (r 1 + s 2) + (r 2 + s 1) = _
      ac_rfl
    · change r 1 + s 1 + (r 2 + s 0) + (r 0 + s 2) = _
      ac_rfl
    · change r 2 + s 2 + (r 0 + s 1) + (r 1 + s 0) = _
      ac_rfl
  · intro j
    rw [Fin.sum_univ_three]
    fin_cases j
    · change r 0 + s 0 + (r 1 + s 1) + (r 2 + s 2) = _
      ac_rfl
    · change r 1 + s 2 + (r 2 + s 0) + (r 0 + s 1) = _
      ac_rfl
    · change r 2 + s 1 + (r 0 + s 2) + (r 1 + s 0) = _
      ac_rfl

end OMA.R_MagicSquares_exists_semi_magic_square_cubes_R2
