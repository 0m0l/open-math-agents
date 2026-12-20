import OMAReductions.R_oeis_a351888_R1

-- Reduction oeis-a351888.R1.H1.R1 of step oeis-a351888.R1.H1
-- Credit: @para1lel

namespace OMA.R_oeis_a351888_R1_H1_R1

open Finset
open scoped BigOperators

private theorem triangle_reflected_root_product {ζ : ℂ} {N m : ℕ}
    (hζ : IsPrimitiveRoot ζ (N + 1)) (hm : m ≤ N) :
    (∏ k ∈ range m, (1 - ζ ^ (-(↑(k + 1) : ℤ)))) =
      ∏ k ∈ Ico (N - m) N, (1 - ζ ^ (k + 1)) := by
  refine prod_bij' (fun k _ ↦ N - 1 - k) (fun k _ ↦ N - 1 - k) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [mem_range, mem_Ico] at hk ⊢
    omega
  · intro k hk
    simp only [mem_range, mem_Ico] at hk ⊢
    omega
  · intro k hk
    simp only [mem_range] at hk
    omega
  · intro k hk
    simp only [mem_Ico] at hk
    omega
  · intro k hk
    simp only [mem_range] at hk
    have he : N - 1 - k + 1 + (k + 1) = N + 1 := by omega
    have hpow : ζ ^ (N - 1 - k + 1) * ζ ^ (k + 1) = 1 := by
      rw [← pow_add, he, hζ.pow_eq_one]
    have hne : ζ ^ (k + 1) ≠ 0 := pow_ne_zero _ (hζ.ne_zero (by omega))
    have hinv : 1 / ζ ^ (k + 1) = ζ ^ (N - 1 - k + 1) := (div_eq_iff hne).2 hpow.symm
    rw [zpow_neg, zpow_natCast, ← one_div, hinv]

private theorem triangle_fixed_mode_product_range {n : ℕ} (hn : 0 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) :
    (∏ k ∈ range ((n - 1) / 2),
      2 * (1 - ζ ^ (k + 1)) * (1 - ζ ^ (-(↑(k + 1) : ℤ)))) =
      (2 : ℂ) ^ ((n - 1) / 2) * ↑(if n % 2 = 0 then n / 2 else n) := by
  let N := n - 1
  let m := N / 2
  have hn' : N + 1 = n := by dsimp [N]; omega
  have hm : m ≤ N := by dsimp [m]; omega
  have hζ' : IsPrimitiveRoot ζ (N + 1) := hn' ▸ hζ
  have hfull : (∏ k ∈ range N, (1 - ζ ^ (k + 1))) = (n : ℂ) := by
    calc
      _ = (N : ℂ) + 1 := hζ'.prod_one_sub_pow_eq_order
      _ = (n : ℂ) := by exact_mod_cast hn'
  change (∏ k ∈ range m, 2 * (1 - ζ ^ (k + 1)) * (1 - ζ ^ (-(↑(k + 1) : ℤ)))) =
    (2 : ℂ) ^ m * ↑(if n % 2 = 0 then n / 2 else n)
  simp only [prod_mul_distrib, prod_const, card_range, mul_assoc]
  congr 1
  rw [triangle_reflected_root_product hζ' hm]
  have hsplit := prod_range_mul_prod_Ico (fun k ↦ 1 - ζ ^ (k + 1))
    (m := N - m) (n := N) (by omega)
  rw [hfull] at hsplit
  split_ifs with heven
  · have hmid : N - m = m + 1 := by dsimp [m, N]; omega
    have hnHalf : n / 2 = m + 1 := by dsimp [m, N]; omega
    have htwice : (m + 1) * 2 = n := by omega
    have hsign : ζ ^ (m + 1) = -1 := by
      have hsq : (ζ ^ (m + 1)) ^ 2 = 1 := by rw [← pow_mul, htwice, hζ.pow_eq_one]
      rcases sq_eq_one_iff.mp hsq with h | h
      · have hdvd := (hζ.pow_eq_one_iff_dvd (m + 1)).mp h
        have hle := Nat.le_of_dvd (by omega : 0 < m + 1) hdvd
        omega
      · exact h
    rw [hmid, prod_range_succ, hsign, sub_neg_eq_add] at hsplit
    rw [hmid, hnHalf]
    push_cast
    have hnCast : (n : ℂ) = ((m : ℂ) + 1) * (1 + 1) := by exact_mod_cast htwice.symm
    linear_combination (hsplit.trans hnCast) * (1 / 2 : ℂ)
  · have hmid : N - m = m := by dsimp [m, N]; omega
    simpa only [hmid] using hsplit

/-- The product over positive `j` with `2 * j < n` of the fixed mode eigenvalues. -/
theorem triangle_fixed_mode_product {n : ℕ} (hn : 0 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) :
    (∏ j ∈ Icc 1 ((n - 1) / 2), 2 * (1 - ζ ^ j) * (1 - ζ ^ (-(↑j : ℤ)))) =
      (2 : ℂ) ^ ((n - 1) / 2) * ↑(if n % 2 = 0 then n / 2 else n) := by
  rw [← triangle_fixed_mode_product_range hn hζ]
  refine prod_bij' (fun j _ ↦ j - 1) (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_Icc, mem_range] at hj ⊢
    omega
  · intro k hk
    simp only [mem_Icc, mem_range] at hk ⊢
    omega
  · intro j hj
    simp only [mem_Icc] at hj
    omega
  · intro k _
    omega
  · intro j hj
    simp only [mem_Icc] at hj
    rw [show j - 1 + 1 = j by omega]

private theorem even_count {n p z : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hnp : n < p) :
    Even ((z ^ 2 * (2 ^ ((n - 1) / 2) * (if n % 2 = 0 then n / 2 else n))).factorization p) := by
  let c := if n % 2 = 0 then n / 2 else n
  change Even ((z ^ 2 * (2 ^ ((n - 1) / 2) * c)).factorization p)
  by_cases hz : z = 0
  · simp [hz]
  by_cases hc : c = 0
  · simp [hc]
  have hcp : c < p := by dsimp [c]; split <;> omega
  have hnd : ¬p ∣ c := fun h => Nat.not_le_of_lt hcp (Nat.le_of_dvd (Nat.pos_of_ne_zero hc) h)
  have h2 : ¬p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  have hpow : ¬p ∣ 2 ^ ((n - 1) / 2) := fun h => h2 (hp.dvd_of_dvd_pow h)
  have hrest : ¬p ∣ 2 ^ ((n - 1) / 2) * c := fun h => (hp.dvd_mul.mp h).elim hpow hnd
  rw [Nat.factorization_mul (pow_ne_zero _ hz) (mul_ne_zero (by positivity) hc),
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hrest, add_zero,
      Nat.factorization_pow, Finsupp.smul_apply]
  exact ⟨z.factorization p, by simp [two_mul]⟩

private theorem even_det {n p : ℕ} {D B : ℤ} (hp : p.Prime) (hp3 : 3 < p) (hnp : n < p)
    (hL : (D : ℂ) = (B : ℂ)^2 * (2^((n-1)/2) * ↑(if n % 2 = 0 then n / 2 else n))) :
    Even (D.natAbs.factorization p) := by
  have hZ : D = B^2 * (2^((n-1)/2) * ((if n % 2 = 0 then n / 2 else n : ℕ) : ℤ)) := by
    apply Int.cast_injective (α := ℂ)
    simpa only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast] using hL
  rw [hZ, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]
  exact even_count hp hp3 hnp

/-- Planar duality and the matrix-tree theorem, deleting the exterior face. -/
def H1 : Prop := ∀ n : ℕ, 0 < n →
  let Site := {z : Fin n × Fin n // 0 < z.1.val ∧ 0 < z.2.val ∧ z.1.val + z.2.val < n}
  let L : Matrix Site Site ℤ := fun x y =>
    let a := (x.val.1.val : ℤ) - y.val.1.val
    let b := (x.val.2.val : ℤ) - y.val.2.val
    if x = y then 6 else if a^2 + a*b + b^2 = 1 then -1 else 0
  OMA.S_oeis_a351888.a n = L.det.natAbs

/-- Reflection pairs the two modes of each non-diagonal label. The diagonal modes are
    the single modes of Práger, Applications of Mathematics 46 (2001), pp. 237–238. -/
def H2 : Prop := ∀ n : ℕ, 0 < n →
  let Site := {z : Fin n × Fin n // 0 < z.1.val ∧ 0 < z.2.val ∧ z.1.val + z.2.val < n}
  let L : Matrix Site Site ℤ := fun x y =>
    let a := (x.val.1.val : ℤ) - y.val.1.val
    let b := (x.val.2.val : ℤ) - y.val.2.val
    if x = y then 6 else if a^2 + a*b + b^2 = 1 then -1 else 0
  let Half := {x : Site // x.val.1 < x.val.2}
  let reflect (z : Site) : Site :=
    ⟨z.val.swap, z.property.2.1, z.property.1, by simpa [Nat.add_comm] using z.property.2.2⟩
  let skew : Matrix Half Half ℤ := fun x y => L x.val y.val - L x.val (reflect y.val)
  ∃ ζ : ℂ, IsPrimitiveRoot ζ n ∧ (L.det : ℂ) = (skew.det : ℂ) ^ 2 *
    ∏ j ∈ Icc 1 ((n - 1) / 2), 2 * (1 - ζ ^ j) * (1 - ζ ^ (-(↑j : ℤ)))

theorem main : H1 → H2 → OMA.R_oeis_a351888_R1.H1 := by
  intro htree hspec n p hp hp3 hnp
  by_cases hn : n = 0
  · subst n
    have hcard : OMA.S_oeis_a351888.a 0 ≤ 1 := by
      unfold OMA.S_oeis_a351888.a
      apply Finite.card_le_one_iff_subsingleton.mpr
      refine ⟨fun x y => Subtype.ext ?_⟩
      ext v
      exact Fin.elim0 v.1
    interval_cases h : OMA.S_oeis_a351888.a 0 <;> simp
  have hn' := Nat.pos_of_ne_zero hn
  obtain ⟨ζ, hζ, hL⟩ := hspec n hn'
  rw [triangle_fixed_mode_product hn' hζ] at hL
  rw [htree n hn']
  exact even_det hp hp3 hnp hL

end OMA.R_oeis_a351888_R1_H1_R1
