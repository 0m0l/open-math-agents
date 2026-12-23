import OMAReductions.R_oeis_a006093_R3_H3_R2

open scoped BigOperators
open Finset OMA.S_oeis_a006093

private lemma clear_sum_local (S : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ k ∈ S, 0 < f k) :
    (∏ k ∈ S, f k : ℕ) * (∑ k ∈ S, (1 : ℚ) / f k) =
      ((∑ k ∈ S, ∏ l ∈ S.erase k, f l : ℕ) : ℚ) := by
  rw [Finset.mul_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← S.prod_erase_mul f hk, Nat.cast_mul]
  have hn : (f k : ℚ) ≠ 0 := by exact_mod_cast (hf k hk).ne'
  field_simp

private lemma nth_prime_zero_eq : Nat.nth Nat.Prime 0 = 2 := by
  rw [Nat.nth_prime_zero_eq_two]

private lemma nth_prime_odd_of_pos {n : ℕ} (hn : 0 < n) :
    Odd (Nat.nth Nat.Prime n) := by
  have hp : (Nat.nth Nat.Prime n).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
  have hgt : 2 < Nat.nth Nat.Prime n := by
    rw [← nth_prime_zero_eq]
    exact Nat.nth_strictMono Nat.infinite_setOfPred_prime hn
  exact hp.odd_of_ne_two (by omega)

private lemma odd_prod_of_odd {S : Finset ℕ} {f : ℕ → ℕ}
    (hf : ∀ k ∈ S, Odd (f k)) : Odd (∏ k ∈ S, f k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (mem_insert_self a s)).mul (ih (fun k hk => hf k (mem_insert_of_mem hk)))

private lemma even_sum_of_even {S : Finset ℕ} {f : ℕ → ℕ}
    (hf : ∀ k ∈ S, Even (f k)) : Even (∑ k ∈ S, f k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih (fun k hk => hf k (mem_insert_of_mem hk)))

theorem OMA.solution : OMA.R_oeis_a006093_R3_H3_R2.H1 := by
  intro d m j s t hd hd0 hev hm hj hjs hst heq
  obtain ⟨r, hr⟩ := hev
  have hrpos : 1 ≤ r := by omega
  let b (k : ℕ) : ℕ := ((Nat.nth Nat.Prime (k - 1) : ℤ) + d).toNat
  let f (k : ℕ) : ℕ := b k ^ m
  have hb_cast : ∀ k, ((Nat.nth Nat.Prime (k - 1) : ℚ) + (d : ℚ)) = (b k : ℚ) := by
    intro k
    have hnn : (0 : ℤ) ≤ (Nat.nth Nat.Prime (k - 1) : ℤ) + d := by
      have hp2 : 2 ≤ Nat.nth Nat.Prime (k - 1) := (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (k - 1)).two_le
      omega
    have hto : ((b k : ℤ)) = (Nat.nth Nat.Prime (k - 1) : ℤ) + d := Int.toNat_of_nonneg hnn
    exact_mod_cast hto.symm
  have hb_pos : ∀ k, 0 < b k := by
    intro k
    have hp2 : 2 ≤ Nat.nth Nat.Prime (k - 1) := (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (k - 1)).two_le
    dsimp [b]
    omega
  have hf_pos : ∀ k, 0 < f k := fun k => pow_pos (hb_pos k) m
  have hsum_eq : ∀ u v, intervalSum d m u v = ∑ k ∈ Icc u v, (1 : ℚ) / (f k : ℚ) := by
    intro u v
    unfold intervalSum
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hb_cast k]
    simp [f]
  let A := Icc 1 j
  let B := Icc s t
  have hrat : ∑ k ∈ A, (1 : ℚ) / (f k : ℚ) = ∑ k ∈ B, (1 : ℚ) / (f k : ℚ) := by
    rw [← hsum_eq 1 j, ← hsum_eq s t, heq]
  have hclearA := clear_sum_local A f (fun k _ => hf_pos k)
  have hclearB := clear_sum_local B f (fun k _ => hf_pos k)
  have hcross_q :
      (((∏ k ∈ B, f k) * (∑ k ∈ A, ∏ l ∈ A.erase k, f l) : ℕ) : ℚ) =
      (((∏ k ∈ A, f k) * (∑ k ∈ B, ∏ l ∈ B.erase k, f l) : ℕ) : ℚ) := by
    rw [Nat.cast_mul, Nat.cast_mul]
    calc
      ((∏ k ∈ B, f k : ℕ) : ℚ) * ((∑ k ∈ A, ∏ l ∈ A.erase k, f l : ℕ) : ℚ)
        = ((∏ k ∈ B, f k : ℕ) : ℚ) * (((∏ k ∈ A, f k : ℕ) : ℚ) * ∑ k ∈ A, (1 : ℚ) / f k) := by
            rw [hclearA]
      _ = ((∏ k ∈ A, f k : ℕ) : ℚ) * (((∏ k ∈ B, f k : ℕ) : ℚ) * ∑ k ∈ B, (1 : ℚ) / f k) := by
            rw [hrat]; ring
      _ = ((∏ k ∈ A, f k : ℕ) : ℚ) * ((∑ k ∈ B, ∏ l ∈ B.erase k, f l : ℕ) : ℚ) := by
            rw [hclearB]
  have hcross :
      (∏ k ∈ B, f k) * (∑ k ∈ A, ∏ l ∈ A.erase k, f l) =
      (∏ k ∈ A, f k) * (∑ k ∈ B, ∏ l ∈ B.erase k, f l) := by
    exact_mod_cast hcross_q
  have hf1_even : Even (f 1) := by
    have hb1 : Even (b 1) := by
      have hp0 : Nat.nth Nat.Prime 0 = 2 := nth_prime_zero_eq
      dsimp [b]
      rw [hp0]
      refine ⟨1 + r.toNat, ?_⟩
      omega
    exact hb1.pow_of_ne_zero (by omega)
  have hfk_odd : ∀ k, 2 ≤ k → Odd (f k) := by
    intro k hk
    have hpk : Odd (Nat.nth Nat.Prime (k - 1)) := nth_prime_odd_of_pos (by omega)
    obtain ⟨u, hu⟩ := hpk
    have hbk : Odd (b k) := by
      dsimp [b]
      refine ⟨u + r.toNat, ?_⟩
      omega
    exact hbk.pow
  have h1A : 1 ∈ A := mem_Icc.mpr ⟨le_rfl, hj⟩
  have hprodA_even : Even (∏ k ∈ A, f k) := by
    rw [← A.mul_prod_erase f h1A]
    exact hf1_even.mul_right _
  have hRHS_even : Even ((∏ k ∈ A, f k) * (∑ k ∈ B, ∏ l ∈ B.erase k, f l)) :=
    hprodA_even.mul_right _
  have hprodB_odd : Odd (∏ k ∈ B, f k) :=
    odd_prod_of_odd (fun k hk => hfk_odd k (by have := (mem_Icc.mp hk).1; omega))
  have hterm1_odd : Odd (∏ l ∈ A.erase 1, f l) :=
    odd_prod_of_odd (fun l hl => hfk_odd l (by
      have hmem := mem_erase.mp hl
      have h1l := (mem_Icc.mp hmem.2).1
      omega))
  have hrest_even : Even (∑ k ∈ A.erase 1, ∏ l ∈ A.erase k, f l) := by
    apply even_sum_of_even
    intro k hk
    have h1_in : 1 ∈ A.erase k := mem_erase.mpr ⟨(mem_erase.mp hk).1.symm, h1A⟩
    rw [← (A.erase k).mul_prod_erase f h1_in]
    exact hf1_even.mul_right _
  have hsumA_odd : Odd (∑ k ∈ A, ∏ l ∈ A.erase k, f l) := by
    rw [← Finset.add_sum_erase A (fun k => ∏ l ∈ A.erase k, f l) h1A]
    exact hterm1_odd.add_even hrest_even
  have hLHS_odd : Odd ((∏ k ∈ B, f k) * (∑ k ∈ A, ∏ l ∈ A.erase k, f l)) :=
    hprodB_odd.mul hsumA_odd
  rw [hcross] at hLHS_odd
  exact (Nat.not_even_iff_odd.mpr hLHS_odd) hRHS_even
