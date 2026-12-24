import OMAStatements.S_mo_154152
import Mathlib

/-!
Choose a solution with the smallest positive denominator. Bin multiples of its two
numerators modulo that denominator. A repeated pair of bins gives a nearby
integral vector. Reflecting the solution in that vector decreases the denominator,
unless the vector itself already gives a smaller solution.
-/

theorem OMA.solution : type_of% @OMA.S_mo_154152.main := by
  classical
  intro a b c ha hb hc _ _ _ _ _ _ h
  by_cases trivialCoeffs : a = 1 ∧ b = 1 ∧ c ≤ 2
  · obtain ⟨rfl, rfl, hsmall⟩ := trivialCoeffs
    interval_cases c
    · exact ⟨1, 0, 1, by norm_num⟩
    · exact ⟨1, 1, 1, by norm_num⟩
  obtain ⟨x₀, y₀, z₀, hn, he⟩ := h
  have ha' : (1 : ℤ) ≤ a := by exact_mod_cast ha
  have hb' : (1 : ℤ) ≤ b := by exact_mod_cast hb
  have hc' : (1 : ℤ) ≤ c := by exact_mod_cast hc
  have hz₀ : z₀ ≠ 0 := by
    rintro rfl
    simp at he
    have hx : x₀ = 0 := by
      by_contra hx
      linarith only [he, mul_pos (by omega : (0 : ℤ) < a) (sq_pos_of_ne_zero hx),
        mul_nonneg (by omega : (0 : ℤ) ≤ b) (sq_nonneg y₀)]
    have hy : y₀ = 0 := by
      simpa [hx, Nat.ne_of_gt hb] using he
    simp [hx, hy] at hn
  let P (n : ℕ) := 0 < n ∧ ∃ x y : ℤ, a * x ^ 2 + b * y ^ 2 = c * (n : ℤ) ^ 2
  have mem (x y t : ℤ) (ht : t ≠ 0)
      (e : a * x ^ 2 + b * y ^ 2 = c * t ^ 2) : P t.natAbs := by
    refine ⟨by omega, x, y, ?_⟩
    simpa [Int.natCast_natAbs, sq_abs] using e
  have hp : ∃ n, P n := ⟨_, mem _ _ _ hz₀ he⟩
  let n := Nat.find hp
  obtain ⟨hn, x, y, eq⟩ := Nat.find_spec hp
  change a * x ^ 2 + b * y ^ 2 = c * (n : ℤ) ^ 2 at eq
  have hz : (0 : ℤ) < n := by exact_mod_cast hn
  have minimal (u v t : ℤ) (ht : t ≠ 0)
      (e : a * u ^ 2 + b * v ^ 2 = c * t ^ 2) : (n : ℤ) ≤ |t| := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast Nat.find_min' hp (mem _ _ _ ht e)
  let A := max 2 a
  let B := max 2 b
  have bound : n ≤ A * B := by
    by_contra! hbig
    let bin (d : ℕ) (u : ℤ) (i : Fin n) : ℤ := ((i : ℕ) * u * d / n) % d
    let mk (d : ℕ) (hd : 0 < d) (u : ℤ) (i : Fin n) : Fin d :=
      ⟨(bin d u i).toNat, by
        have hlt := Int.emod_lt_of_pos ((i : ℕ) * u * d / n) (show (0 : ℤ) < d by exact_mod_cast hd)
        dsimp [bin]
        omega⟩
    let f (i : Fin n) := (mk A (by dsimp [A]; omega) x i, mk B (by dsimp [B]; omega) y i)
    obtain ⟨i, j, hij, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simpa using hbig)
    let t : ℤ := (i : ℕ) - (j : ℕ)
    have ht : t ≠ 0 := by
      intro hzero
      apply hij
      apply Fin.ext
      dsimp [t] at hzero
      omega
    have htlt : |t| < (n : ℤ) := by
      rw [abs_lt]
      dsimp [t]
      have := i.isLt
      have := j.isLt
      omega
    have approx (d : ℕ) (hd : 0 < d) (u : ℤ) (hbin : mk d hd u i = mk d hd u j) :
        ∃ r : ℤ, |(d : ℤ) * ((n : ℤ) * r - u * t)| < n := by
      let v (k : Fin n) : ℤ := (k : ℕ) * u * d
      have hd' : (0 : ℤ) < d := by exact_mod_cast hd
      have heq : v i / n % d = v j / n % d := by
        have hval := congrArg Fin.val hbin
        change (v i / n % d).toNat = (v j / n % d).toNat at hval
        have := Int.emod_nonneg (v i / n) hd'.ne'
        have := Int.emod_nonneg (v j / n) hd'.ne'
        omega
      refine ⟨v i / n / d - v j / n / d, ?_⟩
      have hq : (d : ℤ) * (v i / n / d - v j / n / d) = v i / n - v j / n := by
        linear_combination Int.emod_add_mul_ediv (v i / n) d -
          Int.emod_add_mul_ediv (v j / n) d - heq
      have hr : (d : ℤ) * ((n : ℤ) * (v i / n / d - v j / n / d) - u * t) =
          v j % n - v i % n := by
        dsimp [t, v] at hq ⊢
        linear_combination (n : ℤ) * hq + Int.emod_add_mul_ediv ((i : ℕ) * u * d) n -
          Int.emod_add_mul_ediv ((j : ℕ) * u * d) n
      rw [hr, abs_lt]
      have := Int.emod_nonneg (v i) hz.ne'
      have := Int.emod_nonneg (v j) hz.ne'
      have := Int.emod_lt_of_pos (v i) hz
      have := Int.emod_lt_of_pos (v j) hz
      omega
    obtain ⟨r, hr⟩ := approx A (by dsimp [A]; omega) x (congrArg Prod.fst hf)
    obtain ⟨s, hs⟩ := approx B (by dsimp [B]; omega) y (congrArg Prod.snd hf)
    have small (d : ℕ) (w : ℤ) (hw : |(max 2 d : ℕ) * w| < (n : ℤ)) :
        2 * (d : ℤ) * w ^ 2 < (n : ℤ) ^ 2 := by
      have h₁ : (2 : ℤ) ≤ (max 2 d : ℕ) := by exact_mod_cast le_max_left 2 d
      have h₂ : (d : ℤ) ≤ (max 2 d : ℕ) := by exact_mod_cast le_max_right 2 d
      have h₃ : 2 * (d : ℤ) ≤ ((max 2 d : ℕ) : ℤ) ^ 2 := by
        nlinarith only [h₂, mul_nonneg (sub_nonneg.mpr h₁) (by omega : (0 : ℤ) ≤ (max 2 d : ℕ))]
      have h₄ := mul_self_lt_mul_self (abs_nonneg _) hw
      rw [abs_mul_abs_self] at h₄
      nlinarith only [h₄, mul_nonneg (sub_nonneg.mpr h₃) (sq_nonneg w)]
    let E := (n : ℤ) * r - x * t
    let F := (n : ℤ) * s - y * t
    let Q := (a : ℤ) * r ^ 2 + b * s ^ 2 - c * t ^ 2
    let D := (a : ℤ) * x * r + b * y * s - c * n * t
    let z := Q * n - 2 * D * t
    have key : (n : ℤ) * z = a * E ^ 2 + b * F ^ 2 := by
      dsimp [z, Q, D, E, F]
      linear_combination -(t ^ 2) * eq
    have ea := small a E hr
    have eb := small b F hs
    have e₀ := mul_nonneg (by omega : (0 : ℤ) ≤ a) (sq_nonneg E)
    have f₀ := mul_nonneg (by omega : (0 : ℤ) ≤ b) (sq_nonneg F)
    by_cases hzero : z = 0
    · rw [hzero, mul_zero] at key
      have hE : E = 0 := by
        by_contra hE
        linarith only [key, f₀, mul_pos (by omega : (0 : ℤ) < a) (sq_pos_of_ne_zero hE)]
      have hF : F = 0 := by
        by_contra hF
        linarith only [key, e₀, mul_pos (by omega : (0 : ℤ) < b) (sq_pos_of_ne_zero hF)]
      apply (not_le_of_gt htlt) (minimal r s t ht ?_)
      have ex : (n : ℤ) * r = x * t := sub_eq_zero.mp hE
      have ey : (n : ℤ) * s = y * t := sub_eq_zero.mp hF
      have hh : (n : ℤ) ^ 2 * ((a : ℤ) * r ^ 2 + b * s ^ 2 - c * t ^ 2) = 0 := by
        linear_combination (t ^ 2) * eq + (a : ℤ) * (n * r + x * t) * ex +
          (b : ℤ) * (n * s + y * t) * ey
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hz.ne'))
    · have hnon : 0 ≤ z := by
        by_contra! hneg
        linarith only [key, e₀, f₀, mul_neg_of_pos_of_neg hz hneg]
      have hlt : z < n := by
        by_contra! hge
        nlinarith only [key, ea, eb, mul_nonneg hz.le (sub_nonneg.mpr hge)]
      have hm := minimal (Q * x - 2 * D * r) (Q * y - 2 * D * s) z hzero (by
        dsimp [z, D, Q]
        linear_combination ((a : ℤ) * r ^ 2 + b * s ^ 2 - c * t ^ 2) ^ 2 * eq)
      rw [abs_of_nonneg hnon] at hm
      omega
  have coord (u : ℤ) (hu : 0 ≤ u) (heu : u ^ 2 ≤ (c : ℤ) * n ^ 2) :
      u ≤ 2 * a * b * c := by
    by_cases hlarge : n ≤ 2 * a * b
    · have hcast : (n : ℤ) ≤ 2 * a * b := by exact_mod_cast hlarge
      have hsc : (c : ℤ) ≤ (c : ℤ) ^ 2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hc') (by omega : (0 : ℤ) ≤ c)]
      have hsquare := mul_le_mul_of_nonneg_right hsc (sq_nonneg (n : ℤ))
      have hcpos := mul_nonneg hz.le (by omega : (0 : ℤ) ≤ c)
      have hul : u ≤ (n : ℤ) * c := by
        by_contra! hl
        nlinarith only [heu, hsquare, mul_self_lt_mul_self hcpos hl]
      exact hul.trans (mul_le_mul_of_nonneg_right hcast (by omega))
    · have hab : a = 1 ∧ b = 1 := by
        by_cases h₁ : 2 ≤ a
        · have hbmax : max 2 b ≤ 2 * b := by omega
          change n ≤ max 2 a * max 2 b at bound
          rw [max_eq_right h₁] at bound
          have := Nat.mul_le_mul_left a hbmax
          exact False.elim (hlarge (by simpa [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using bound.trans this))
        · have ha₁ : a = 1 := by omega
          refine ⟨ha₁, ?_⟩
          by_contra! hb₁
          have h₂ : 2 ≤ b := by omega
          simp [A, B, ha₁, max_eq_right h₂] at bound
          simp [ha₁] at hlarge
          omega
      obtain ⟨rfl, rfl⟩ := hab
      have hn₄ : n ≤ 4 := by simpa [A, B] using bound
      have hc₃ : (3 : ℤ) ≤ c := by omega
      have h16 : (n : ℤ) ^ 2 ≤ 16 := by nlinarith only [mul_nonneg (show (0 : ℤ) ≤ 4 - n by omega) (show (0 : ℤ) ≤ 4 + n by omega)]
      have hct := mul_le_mul_of_nonneg_left h16 (by omega : (0 : ℤ) ≤ c)
      simp only [Nat.cast_one, mul_one]
      by_contra! hlt
      have hstep : 2 * (c : ℤ) + 1 ≤ u := by omega
      nlinarith only [heu, hct, mul_self_le_mul_self (show (0 : ℤ) ≤ 2 * c + 1 by omega) hstep,
        mul_nonneg (by omega : (0 : ℤ) ≤ c) (sub_nonneg.mpr hc₃)]
  have en₁ := mul_nonneg (by omega : (0 : ℤ) ≤ a - 1) (sq_nonneg x)
  have en₂ := mul_nonneg (by omega : (0 : ℤ) ≤ b - 1) (sq_nonneg y)
  have ex := coord |x| (abs_nonneg _) (by rw [sq_abs]; nlinarith only [eq, en₁, en₂, sq_nonneg y])
  have ey := coord |y| (abs_nonneg _) (by rw [sq_abs]; nlinarith only [eq, en₁, en₂, sq_nonneg x])
  have ez := coord n hz.le (by nlinarith only [mul_nonneg (by omega : (0 : ℤ) ≤ c - 1) (sq_nonneg (n : ℤ))])
  exact ⟨x, y, n, Or.inr (Or.inr hz.ne'), eq, ex, ey, by rwa [abs_of_pos hz]⟩
