import OMAReductions.R_oeis_a329475_R2

/-!
# Reduction of step oeis-a329475.R2.H1

Step H1 of oeis-a329475.R2 says that, for every prime `p`, the sum
`S p = ∑_{n<p} a(n) / (-4)^n` equals the weighted Franel sum
`∑_{n<p} C(2n,n) f_n / (-16)^n` in `ZMod (p^2)`.

This file proves that step from two hypotheses. Write
`σ(n,k) = ∑_{i ≤ k} C(n,2i) C(n,2(k-i)) C(2i,i) C(2(k-i),k-i)` and
`g(l,k) = C(2l,l+k) σ(l+k,k)`.

Proved here (no hypotheses needed):
* `T k = ∑_i C(k,2i) C(2i,i)` (expanding `(X^2 + 1 + X)^k`).
* `a n = ∑_{k ≤ n} C(2n-2k,n) σ(n,k)`, by Chu-Vandermonde. This is Lemma 2.4 of
  Z.-W. Sun, arXiv:1911.05456 (v10), specialised to `T_k(4,16) = 4^k T_k`.
* Reindexing `n = l + k` turns `S p` into `∑_{l<p} ∑_{k<p-l} g(l,k) (-4)^{-(l+k)}`, and
  for odd `p` (where 4 is a unit mod `p^2`) the inner sum is the full sum over `k ≤ l` minus
  the upper tail `p-l ≤ k ≤ l`, each multiplied by `(-16)^{-l}`.
* `p = 2` is checked directly.

Hypotheses left:
* H1: the exact identity `∑_{k ≤ l} (-1)^k 4^(l-k) g(l,k) = C(2l,l) f_l` (Franel numbers
  `f_l`). This is the first identity of Lemma 2.3 in Sun's paper (proved there by the
  telescoping method for double sums), multiplied by `C(2l,l)`, using
  `C(2l,l) C(l,k) s(l+k,k) = C(2l,l+k) σ(l+k,k)` for Sun's quotient `s`.
* H2: for every prime `p` and `l < p`, `p^2` divides the tail
  `∑_{p-l ≤ k ≤ l} (-1)^k 4^(l-k) g(l,k)`. The tail terms are in general not divisible by
  `p^2` (already at `p = 3`), so this needs cancellation inside the sum over `k`. Checked exactly for every
  prime below 110. We did not find this congruence in Sun's paper, which proves only the
  infinite-series version.

Proof written by Claude Code (AI), checked by Lean.
-/

namespace OMA.R_oeis_a329475_R2_H1_R1

open OMA.S_oeis_a329475 Finset Polynomial

/-- Sun's Franel identity (first identity of Lemma 2.3, arXiv:1911.05456, times C(2l,l)):
`∑_{k ≤ l} (-1)^k 4^(l-k) C(2l,l+k) σ(l+k,k) = C(2l,l) ∑_j C(l,j)^3`. -/
def H1 : Prop :=
  ∀ l : ℕ, ∑ k ∈ Finset.range (l + 1), (-1 : ℤ) ^ k * 4 ^ (l - k) *
        ((Nat.choose (2 * l) (l + k) * ∑ i ∈ Finset.range (k + 1),
          (l + k).choose (2 * i) * (l + k).choose (2 * (k - i)) * (2 * i).choose i *
            (2 * (k - i)).choose (k - i) : ℕ) : ℤ) =
    (Nat.choose (2 * l) l : ℤ) * ∑ j ∈ Finset.range (l + 1), (l.choose j : ℤ) ^ 3

/-- The upper tail `p-l ≤ k ≤ l` of the same sum is divisible by `p^2`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ l < p,
    ((p ^ 2 : ℕ) : ℤ) ∣ ∑ k ∈ Finset.Ico (p - l) (l + 1), (-1 : ℤ) ^ k * 4 ^ (l - k) *
        ((Nat.choose (2 * l) (l + k) * ∑ i ∈ Finset.range (k + 1),
          (l + k).choose (2 * i) * (l + k).choose (2 * (k - i)) * (2 * i).choose i *
            (2 * (k - i)).choose (k - i) : ℕ) : ℤ)

theorem T_eq (k : ℕ) : ((X ^ 2 + X + 1 : ℤ[X]) ^ k).coeff k = ∑ i ∈ range (k + 1), ((k.choose (2 * i) * (2 * i).choose i : ℕ) : ℤ) := by
  have h1 : (X ^ 2 + X + 1 : ℤ[X]) = (X ^ 2 + 1) + X := by ring
  rw [h1, add_pow, finsetSum_coeff]
  have h2 : ∀ m ∈ range (k + 1), ((X ^ 2 + 1 : ℤ[X]) ^ m * X ^ (k - m) * (k.choose m : ℤ[X])).coeff k
      = ∑ s ∈ range (k + 1), if m = 2 * s then ((k.choose m * m.choose s : ℕ) : ℤ) else 0 := by
    intro m hm
    rw [mem_range] at hm
    rw [coeff_mul_natCast, coeff_mul_X_pow', if_pos (by omega), add_pow, finsetSum_coeff, sum_mul]
    have e : k - (k - m) = m := by omega
    rw [e]
    rw [← sum_range_add_sum_Ico _ (show m + 1 ≤ k + 1 by omega)]
    have z : ∑ s ∈ Ico (m + 1) (k + 1), (if m = 2 * s then ((k.choose m * m.choose s : ℕ) : ℤ) else 0) = 0 := by
      apply sum_eq_zero
      intro s hs
      rw [mem_Ico] at hs
      rw [if_neg (by omega)]
    rw [z, add_zero]
    apply sum_congr rfl
    intro s hs
    rw [one_pow, mul_one, ← pow_mul, coeff_mul_natCast, coeff_X_pow]
    by_cases hms : m = 2 * s
    · rw [if_pos hms, if_pos (by omega)]; push_cast; ring
    · rw [if_neg hms, if_neg (by omega)]; simp
  rw [sum_congr rfl h2, sum_comm]
  apply sum_congr rfl
  intro s hs
  rw [sum_ite_eq']
  by_cases hk : 2 * s ∈ range (k + 1)
  · rw [if_pos hk]
  · rw [if_neg hk]
    rw [mem_range] at hk
    rw [Nat.choose_eq_zero_of_lt (by omega : k < 2 * s)]
    simp

theorem tri {M : Type*} [AddCommMonoid M] (G : ℕ → ℕ → M) (N : ℕ) :
    ∑ n ∈ range N, ∑ k ∈ range (n + 1), G k (n - k) = ∑ l ∈ range N, ∑ k ∈ range (N - l), G k l := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun l => ∑ k ∈ range (N + 1 - l), G k l)]
    have h1 : ∀ l ∈ range N, ∑ k ∈ range (N + 1 - l), G k l = ∑ k ∈ range (N - l), G k l + G (N - l) l := by
      intro l hl
      rw [mem_range] at hl
      rw [show N + 1 - l = (N - l) + 1 by omega, sum_range_succ]
    rw [sum_congr rfl h1, sum_add_distrib, Nat.add_sub_cancel_left, sum_range_one, add_assoc]
    congr 1
    rw [← sum_range_reflect (fun k => G k (N - k)) (N + 1), sum_range_succ]
    simp only [Nat.add_sub_cancel]
    apply congrArg₂
    · apply sum_congr rfl
      intro l hl
      rw [mem_range] at hl
      rw [show N - l = N - l from rfl, Nat.sub_sub_self (by omega)]
    · simp


theorem vdm (n i j : ℕ) : ∑ k ∈ range (n + 1), n.choose k ^ 2 * (k.choose (2 * i) * (n - k).choose (2 * j))
    = n.choose (2 * i) * n.choose (2 * j) * (2 * n - 2 * i - 2 * j).choose n := by
  by_cases h : 2 * i + 2 * j ≤ n
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * i + 2 * j + m := ⟨n - (2 * i + 2 * j), by omega⟩
    set n := 2 * i + 2 * j + m with hn
    rw [← sum_range_add_sum_Ico _ (show 2 * i ≤ n + 1 by omega),
      ← sum_Ico_consecutive _ (show 2 * i ≤ 2 * i + (m + 1) by omega) (show 2 * i + (m + 1) ≤ n + 1 by omega)]
    have z1 : ∑ k ∈ range (2 * i), n.choose k ^ 2 * (k.choose (2 * i) * (n - k).choose (2 * j)) = 0 := by
      apply sum_eq_zero; intro k hk; rw [mem_range] at hk
      rw [Nat.choose_eq_zero_of_lt hk]; simp
    have z2 : ∑ k ∈ Ico (2 * i + (m + 1)) (n + 1), n.choose k ^ 2 * (k.choose (2 * i) * (n - k).choose (2 * j)) = 0 := by
      apply sum_eq_zero; intro k hk; rw [mem_Ico] at hk
      rw [Nat.choose_eq_zero_of_lt (show n - k < 2 * j by omega)]; simp
    rw [z1, z2, zero_add, add_zero, sum_Ico_eq_sum_range, show 2 * i + (m + 1) - 2 * i = m + 1 by omega]
    have key : ∀ t ∈ range (m + 1), n.choose (2 * i + t) ^ 2 * ((2 * i + t).choose (2 * i) * (n - (2 * i + t)).choose (2 * j))
        = n.choose (2 * i) * n.choose (2 * j) * ((2 * j + m).choose t * (2 * i + m).choose (m - t)) := by
      intro t ht; rw [mem_range] at ht
      have a1 : n.choose (2 * i + t) * (2 * i + t).choose (2 * i) = n.choose (2 * i) * (2 * j + m).choose t := by
        rw [Nat.choose_mul (by omega)]
        congr 2 <;> omega
      have a2 : n.choose (2 * i + t) * (n - (2 * i + t)).choose (2 * j) = n.choose (2 * j) * (2 * i + m).choose (m - t) := by
        rw [← Nat.choose_symm (show 2 * i + t ≤ n by omega), Nat.choose_mul (by omega)]
        congr 2 <;> omega
      calc n.choose (2 * i + t) ^ 2 * ((2 * i + t).choose (2 * i) * (n - (2 * i + t)).choose (2 * j))
          = (n.choose (2 * i + t) * (2 * i + t).choose (2 * i)) * (n.choose (2 * i + t) * (n - (2 * i + t)).choose (2 * j)) := by ring
        _ = _ := by rw [a1, a2]; ring
    rw [sum_congr rfl key, ← mul_sum]
    congr 1
    have v := Nat.add_choose_eq (2 * j + m) (2 * i + m) m
    rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (2 * j + m).choose a * (2 * i + m).choose b)] at v
    rw [← v, show 2 * n - 2 * i - 2 * j = 2 * j + m + (2 * i + m) by omega]
    rw [← Nat.choose_symm (show m ≤ 2 * j + m + (2 * i + m) by omega)]
    congr 1; omega
  · have z : ∀ k ∈ range (n + 1), n.choose k ^ 2 * (k.choose (2 * i) * (n - k).choose (2 * j)) = 0 := by
      intro k hk; rw [mem_range] at hk
      by_cases hk2 : k < 2 * i
      · rw [Nat.choose_eq_zero_of_lt hk2]; simp
      · rw [Nat.choose_eq_zero_of_lt (show n - k < 2 * j by omega)]; simp
    rw [sum_eq_zero z]
    by_cases h1 : n < 2 * i
    · rw [Nat.choose_eq_zero_of_lt h1]; simp
    by_cases h2 : n < 2 * j
    · rw [Nat.choose_eq_zero_of_lt h2]; simp
    rw [Nat.choose_eq_zero_of_lt (show 2 * n - 2 * i - 2 * j < n by omega)]; simp

theorem phi_zero (n i j : ℕ) (h : n < i + j) :
    (2 * i).choose i * (2 * j).choose j * (n.choose (2 * i) * n.choose (2 * j) * (2 * n - 2 * i - 2 * j).choose n) = 0 := by
  by_cases h1 : n < 2 * i
  · rw [Nat.choose_eq_zero_of_lt h1]; simp
  by_cases h2 : n < 2 * j
  · rw [Nat.choose_eq_zero_of_lt h2]; simp
  rw [Nat.choose_eq_zero_of_lt (show 2 * n - 2 * i - 2 * j < n by omega)]; simp

theorem a_nat (n : ℕ) :
    ∑ k ∈ range (n + 1), n.choose k ^ 2 * (∑ i ∈ range (k + 1), k.choose (2 * i) * (2 * i).choose i) *
        (∑ i ∈ range (n - k + 1), (n - k).choose (2 * i) * (2 * i).choose i)
      = ∑ r ∈ range (n + 1), (2 * n - 2 * r).choose n * ∑ i ∈ range (r + 1),
          n.choose (2 * i) * n.choose (2 * (r - i)) * (2 * i).choose i * (2 * (r - i)).choose (r - i) := by
  have ext : ∀ m, m ≤ n → ∑ i ∈ range (m + 1), m.choose (2 * i) * (2 * i).choose i
      = ∑ i ∈ range (n + 1), m.choose (2 * i) * (2 * i).choose i := by
    intro m hm
    apply sum_subset (range_subset_range.2 (by omega))
    intro i hi hi'
    rw [mem_range] at hi hi'
    rw [Nat.choose_eq_zero_of_lt (by omega : m < 2 * i)]; simp
  have lhs : ∑ k ∈ range (n + 1), n.choose k ^ 2 * (∑ i ∈ range (k + 1), k.choose (2 * i) * (2 * i).choose i) *
        (∑ i ∈ range (n - k + 1), (n - k).choose (2 * i) * (2 * i).choose i)
      = ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), (2 * i).choose i * (2 * j).choose j *
          (n.choose (2 * i) * n.choose (2 * j) * (2 * n - 2 * i - 2 * j).choose n) := by
    rw [sum_congr rfl (fun k hk => by
      rw [ext k (by rw [mem_range] at hk; omega), ext (n - k) (by omega), mul_assoc, sum_mul_sum, mul_sum])]
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro i _
    rw [sum_comm]
    apply sum_congr rfl; intro j _
    rw [← vdm n i j, mul_sum]
    apply sum_congr rfl; intro k _
    ring
  rw [lhs]
  have rhs : ∀ r ∈ range (n + 1), (2 * n - 2 * r).choose n * ∑ i ∈ range (r + 1),
          n.choose (2 * i) * n.choose (2 * (r - i)) * (2 * i).choose i * (2 * (r - i)).choose (r - i)
      = ∑ i ∈ range (r + 1), (2 * i).choose i * (2 * (r - i)).choose (r - i) *
          (n.choose (2 * i) * n.choose (2 * (r - i)) * (2 * n - 2 * i - 2 * (r - i)).choose n) := by
    intro r _
    rw [mul_sum]
    apply sum_congr rfl; intro i hi; rw [mem_range] at hi
    rw [show 2 * n - 2 * i - 2 * (r - i) = 2 * n - 2 * r by omega]; ring
  rw [sum_congr rfl rhs, tri (fun i j => (2 * i).choose i * (2 * j).choose j *
          (n.choose (2 * i) * n.choose (2 * j) * (2 * n - 2 * i - 2 * j).choose n)) (n + 1), sum_comm]
  apply sum_congr rfl; intro j hj; rw [mem_range] at hj
  symm
  apply sum_subset (range_subset_range.2 (by omega))
  intro i hi hi'
  rw [mem_range] at hi hi'
  exact phi_zero n i j (by omega)


theorem inv_of_mul {q : ℕ} (x y : ZMod q) (h : x * y = 1) : x⁻¹ = y := by
  have hu : IsUnit x := ⟨⟨x, y, h, by rw [mul_comm]; exact h⟩, rfl⟩
  calc x⁻¹ = x⁻¹ * (x * y) := by rw [h, mul_one]
    _ = (x⁻¹ * x) * y := by ring
    _ = y := by rw [ZMod.inv_mul_of_unit x hu, one_mul]

theorem pow_conv {R : Type*} [CommRing R] (w : R) (hw : 4 * w = 1) (l k : ℕ) (hk : k ≤ l) :
    (-w) ^ (l + k) = (-(w ^ 2)) ^ l * ((-1) ^ k * 4 ^ (l - k)) := by
  obtain ⟨d, rfl⟩ : ∃ d, l = k + d := ⟨l - k, by omega⟩
  rw [show k + d - k = d by omega]
  have e : (-(w ^ 2)) ^ (k + d) * ((-1) ^ k * 4 ^ d) = (-w) ^ (k + d + k) * (4 * w) ^ d := by ring
  rw [e, hw, one_pow, mul_one]

theorem a_eq (n : ℕ) : a n = ((∑ r ∈ Finset.range (n + 1), (2 * n - 2 * r).choose n * ∑ i ∈ Finset.range (r + 1),
          n.choose (2 * i) * n.choose (2 * (r - i)) * (2 * i).choose i * (2 * (r - i)).choose (r - i) : ℕ) : ℤ) := by
  rw [← a_nat]
  simp only [a, T, T_eq]
  push_cast
  rfl

theorem main : H1 → H2 → OMA.R_oeis_a329475_R2.H1 := by
  intro h1 h2 p hp
  by_cases hp2 : p = 2
  · subst hp2
    have e4 : (-4 : ZMod (2 ^ 2)) = 0 := rfl
    have e16 : (-16 : ZMod (2 ^ 2)) = 0 := rfl
    have ha0 : a 0 = 1 := by simp [a, T]
    simp [S, sum_range_succ, e4, e16, ha0, ZMod.inv_zero]
  -- p odd
  have hcop : Nat.Coprime 4 (p ^ 2) := by
    apply Nat.Coprime.pow_right
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
    apply Nat.Coprime.pow_left
    exact (Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2)
  obtain ⟨w, hw⟩ : ∃ w : ZMod (p ^ 2), 4 * w = 1 := by
    have hu : IsUnit ((4 : ℕ) : ZMod (p ^ 2)) := (ZMod.unitOfCoprime 4 hcop).isUnit
    obtain ⟨w, hw⟩ := hu.exists_right_inv
    exact ⟨w, by exact_mod_cast hw⟩
  have i4 : ∀ k : ℕ, ((-4 : ZMod (p ^ 2)) ^ k)⁻¹ = (-w) ^ k := by
    intro k; apply inv_of_mul
    rw [← mul_pow, show (-4 : ZMod (p ^ 2)) * -w = 4 * w by ring, hw, one_pow]
  have i16 : ∀ k : ℕ, ((-16 : ZMod (p ^ 2)) ^ k)⁻¹ = (-(w ^ 2)) ^ k := by
    intro k; apply inv_of_mul
    rw [← mul_pow, show (-16 : ZMod (p ^ 2)) * -(w ^ 2) = (4 * w) ^ 2 by ring, hw, one_pow, one_pow]
  -- G k l
  set G : ℕ → ℕ → ZMod (p ^ 2) := fun k l => ((Nat.choose (2 * l) (l + k) * ∑ i ∈ Finset.range (k + 1),
          (l + k).choose (2 * i) * (l + k).choose (2 * (k - i)) * (2 * i).choose i *
            (2 * (k - i)).choose (k - i) : ℕ) : ZMod (p ^ 2)) * (-w) ^ (l + k) with hG
  have hS : S p = ∑ l ∈ range p, ∑ k ∈ range (p - l), G k l := by
    rw [← tri G p, S]
    apply sum_congr rfl; intro n _
    rw [i4, a_eq, Int.cast_natCast, Nat.cast_sum, sum_mul]
    apply sum_congr rfl; intro r hr; rw [mem_range] at hr
    simp only [hG]
    rw [show n - r + r = n by omega, show 2 * (n - r) = 2 * n - 2 * r by omega]
  rw [hS]
  apply sum_congr rfl; intro l hl; rw [mem_range] at hl
  rw [i16]
  have conv : ∀ k, k ≤ l → G k l = (-(w ^ 2)) ^ l * ((((-1 : ℤ) ^ k * 4 ^ (l - k) *
        ((Nat.choose (2 * l) (l + k) * ∑ i ∈ Finset.range (k + 1),
          (l + k).choose (2 * i) * (l + k).choose (2 * (k - i)) * (2 * i).choose i *
            (2 * (k - i)).choose (k - i) : ℕ) : ℤ)) : ℤ) : ZMod (p ^ 2)) := by
    intro k hk
    simp only [hG]
    rw [pow_conv w hw l k hk]
    push_cast
    ring
  have split : ∑ k ∈ range (p - l), G k l + ∑ k ∈ Ico (p - l) (l + 1), G k l = ∑ k ∈ range (l + 1), G k l := by
    by_cases hpl : p - l ≤ l + 1
    · exact sum_range_add_sum_Ico _ hpl
    · rw [Ico_eq_empty (by omega), sum_empty, add_zero]
      symm
      apply sum_subset (range_subset_range.2 (by omega))
      intro k hk hk'
      rw [mem_range] at hk hk'
      simp only [hG]
      rw [Nat.choose_eq_zero_of_lt (by omega : 2 * l < l + k)]
      simp
  have full : ∑ k ∈ range (l + 1), G k l = (Nat.choose (2 * l) l : ZMod (p ^ 2)) *
      (∑ j ∈ range (l + 1), (l.choose j : ZMod (p ^ 2)) ^ 3) * (-(w ^ 2)) ^ l := by
    rw [sum_congr rfl (fun k hk => conv k (by rw [mem_range] at hk; omega)), ← mul_sum, ← Int.cast_sum, h1 l]
    push_cast
    ring
  have tail : ∑ k ∈ Ico (p - l) (l + 1), G k l = 0 := by
    rw [sum_congr rfl (fun k hk => conv k (by rw [mem_Ico] at hk; omega)), ← mul_sum, ← Int.cast_sum]
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (by exact_mod_cast h2 p hp l hl), mul_zero]
  rw [← full, ← split, tail, add_zero]

end OMA.R_oeis_a329475_R2_H1_R1
