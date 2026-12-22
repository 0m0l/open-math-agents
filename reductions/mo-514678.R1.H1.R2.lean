import OMAReductions.R_mo_514678_R1
import Mathlib

/-!
Scale-32 recursion for the unsigned ordering H1 of reduction mo-514678.R1.

Put the positive non-multiples of 32 up to `n` first, opening `8, 4` and closing `25, 78`, then 32 times an
ordering of `1..n/32` that itself opens `8, 4`. The two seam triples are `(25, 78, 256)` with
`78^2 + 4*25*256 = 178^2` and `(78, 256, 128)` with `256^2 - 4*78*128 = 160^2`; every later triple is 32 times
a triple of the smaller ordering. H1 is the finite base (sizes up to 960), H2 is the outer layer for larger sizes.
-/
namespace OMA.R_mo_514678_R1_H1_R2

/-- Finite base: an admissible ordering of `1..n` for every `n ≤ 960`, opening `8, 4` from size 30 on. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 960 → ∃ b : ℕ → ℤ, (30 ≤ n → b 0 = 8 ∧ b 1 = 4) ∧
    (∀ x : ℤ, 1 ≤ x → x ≤ n → ∃ i, i < n ∧ b i = x) ∧
    ∀ i, i+2 < n → (IsSquare (b (i+1)^2 - 4*b i*b (i+2)) ∨ IsSquare (b (i+1)^2 + 4*b i*b (i+2)))

/-- Outer layer: for `n > 960`, an admissible ordering of the non-multiples of 32 in `1..n`,
opening `8, 4` and closing `25, 78`. -/
def H2 : Prop := ∀ n : ℕ, 960 < n → ∃ c : ℕ → ℤ, c 0 = 8 ∧ c 1 = 4 ∧
    c (n - n/32 - 2) = 25 ∧ c (n - n/32 - 1) = 78 ∧
    (∀ x : ℤ, 1 ≤ x → x ≤ n → ¬ (32:ℤ) ∣ x → ∃ i, i < n - n/32 ∧ c i = x) ∧
    ∀ i, i+2 < n - n/32 → (IsSquare (c (i+1)^2 - 4*c i*c (i+2)) ∨ IsSquare (c (i+1)^2 + 4*c i*c (i+2)))

theorem scale32 (x y z : ℤ) (h : IsSquare (y^2 - 4*x*z) ∨ IsSquare (y^2 + 4*x*z)) :
    IsSquare ((32*y)^2 - 4*(32*x)*(32*z)) ∨ IsSquare ((32*y)^2 + 4*(32*x)*(32*z)) := by
  rcases h with ⟨r,hr⟩|⟨r,hr⟩
  · left; exact ⟨32*r, by linear_combination 1024*hr⟩
  · right; exact ⟨32*r, by linear_combination 1024*hr⟩

theorem bij_of_cover {n : ℕ} {c : ℕ → ℤ} (h : Set.SurjOn c (Set.Iio n) (Set.Icc 1 (n:ℤ))) :
    Set.BijOn c (Set.Iio n) (Set.Icc 1 (n:ℤ)) := by
  have count : (Set.Icc 1 (n:ℤ)).ncard = (Set.Iio n).ncard := by
    rw [Set.ncard_Iio_nat, ← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc]
    omega
  have eq : Set.Icc 1 (n:ℤ) = c '' Set.Iio n :=
    Set.eq_of_subset_of_ncard_le h (count ▸ Set.ncard_image_le (Set.finite_Iio n))
      ((Set.finite_Iio n).image c)
  have maps : Set.MapsTo c (Set.Iio n) (Set.Icc 1 (n:ℤ)) := by
    intro i hi
    rw [eq]
    exact ⟨i,hi,rfl⟩
  exact ⟨maps, Set.injOn_of_ncard_image_eq (eq.symm ▸ count) (Set.finite_Iio n), h⟩

/-- Every size from 30 on has an admissible ordering opening `8, 4`. -/
theorem opened (h1 : H1) (h2 : H2) : ∀ n : ℕ, 30 ≤ n → ∃ b : ℕ → ℤ, b 0 = 8 ∧ b 1 = 4 ∧
    (∀ x : ℤ, 1 ≤ x → x ≤ n → ∃ i, i < n ∧ b i = x) ∧
    ∀ i, i+2 < n → (IsSquare (b (i+1)^2 - 4*b i*b (i+2)) ∨ IsSquare (b (i+1)^2 + 4*b i*b (i+2))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases Nat.lt_or_ge 960 n with big | small
    · obtain ⟨c, c0, c1, cy, cz, ccov, cturn⟩ := h2 n big
      obtain ⟨b, b0, b1, bcov, bturn⟩ := ih (n/32) (by omega) (by omega)
      obtain ⟨e, he⟩ : ∃ e, e = n - n/32 := ⟨_, rfl⟩
      rw [← he] at cy cz ccov cturn
      let d : ℕ → ℤ := fun i => if i < e then c i else 32 * b (i - e)
      have d_lt (i : ℕ) (h : i < e) : d i = c i := if_pos h
      have d_ge (i : ℕ) (h : e ≤ i) : d i = 32 * b (i - e) := if_neg (by omega)
      refine ⟨d, ?_, ?_, ?_, ?_⟩
      · rw [d_lt 0 (by omega), c0]
      · rw [d_lt 1 (by omega), c1]
      · intro x hx1 hxn
        by_cases hd : (32:ℤ) ∣ x
        · obtain ⟨y, rfl⟩ := hd
          obtain ⟨j, hj, hbj⟩ := bcov y (by omega) (by omega)
          refine ⟨e + j, by omega, ?_⟩
          rw [d_ge (e+j) (by omega), show e + j - e = j by omega, hbj]
        · obtain ⟨i, hi, hci⟩ := ccov x hx1 hxn hd
          exact ⟨i, by omega, by rw [d_lt i hi, hci]⟩
      · intro i hi
        rcases Nat.lt_or_ge (i+2) e with inner | outer
        · rw [d_lt i (by omega), d_lt (i+1) (by omega), d_lt (i+2) inner]
          exact cturn i inner
        rcases Nat.lt_or_ge i e with left | right
        · rcases Nat.lt_or_ge (i+1) e with two | one
          · have hi2 : i = e - 2 := by omega
            rw [d_lt i left, d_lt (i+1) two, d_ge (i+2) outer, show i + 2 - e = 0 by omega,
              show i + 1 = e - 1 by omega, hi2, cy, cz, b0]
            right
            exact ⟨178, by norm_num⟩
          · have hi1 : i = e - 1 := by omega
            rw [d_lt i left, d_ge (i+1) one, d_ge (i+2) outer, show i + 1 - e = 0 by omega,
              show i + 2 - e = 1 by omega, hi1, cz, b0, b1]
            left
            exact ⟨160, by norm_num⟩
        · rw [d_ge i right, d_ge (i+1) (by omega), d_ge (i+2) (by omega),
            show i + 1 - e = (i - e) + 1 by omega, show i + 2 - e = (i - e) + 2 by omega]
          exact scale32 _ _ _ (bturn (i - e) (by omega))
    · obtain ⟨b, hb, cov, turn⟩ := h1 n small
      exact ⟨b, (hb hn).1, (hb hn).2, cov, turn⟩

theorem main : H1 → H2 → OMA.R_mo_514678_R1.H1 := by
  intro h1 h2 n
  have key : ∃ b : ℕ → ℤ, (∀ x : ℤ, 1 ≤ x → x ≤ n → ∃ i, i < n ∧ b i = x) ∧
      ∀ i, i+2 < n → (IsSquare (b (i+1)^2 - 4*b i*b (i+2)) ∨ IsSquare (b (i+1)^2 + 4*b i*b (i+2))) := by
    rcases Nat.lt_or_ge n 30 with lo | hi
    · obtain ⟨b, _, cov, t⟩ := h1 n (by omega)
      exact ⟨b, cov, t⟩
    · obtain ⟨b, _, _, cov, t⟩ := opened h1 h2 n hi
      exact ⟨b, cov, t⟩
  obtain ⟨b, cov, t⟩ := key
  refine ⟨b, bij_of_cover ?_, t⟩
  intro x hx
  obtain ⟨i, hi, e⟩ := cov x hx.1 hx.2
  exact ⟨i, hi, e⟩

end OMA.R_mo_514678_R1_H1_R2
