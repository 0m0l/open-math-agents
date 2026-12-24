import OMAReductions.R_oeis_a055211_R1
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

open OMA.S_oeis_a055211

-- Modular Lucas certificates, following the public A069003 reduction.
private def modPower (a n m : ℕ) : ℕ :=
  Nat.binaryRec (motive := fun _ => ℕ) (1 % m)
    (fun b _ t => (if b then a * (t * t) else t * t) % m) n

private theorem cast_modPower (a n m : ℕ) :
    (modPower a n m : ZMod m) = (a : ZMod m) ^ n := by
  induction n using Nat.binaryRec with
  | zero => simp [modPower, ZMod.natCast_mod]
  | bit b n ih =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    change (((if b then a * (modPower a n m * modPower a n m)
      else modPower a n m * modPower a n m) % m : ℕ) : ZMod m) =
      (a : ZMod m) ^ (n.bit b)
    rw [ZMod.natCast_mod]
    cases b
    · simp [Nat.bit, two_mul, pow_add, ih]
    · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]

private theorem modPower_lt (a n m : ℕ) (hm : 0 < m) : modPower a n m < m := by
  induction n using Nat.binaryRec with
  | zero => exact Nat.mod_lt _ hm
  | bit b n _ =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    exact Nat.mod_lt _ hm

private theorem mem_prime_factors {q : ℕ} (hq : q.Prime) (factors : List ℕ)
    (hf : ∀ d ∈ factors, Nat.Prime d) (h : q ∣ factors.prod) : q ∈ factors := by
  induction factors with
  | nil => exact (hq.not_dvd_one h).elim
  | cons d ds ih =>
    rcases hq.dvd_mul.mp (show q ∣ d * ds.prod from h) with hd | hd
    · exact List.mem_cons.mpr (Or.inl
        ((Nat.prime_dvd_prime_iff_eq hq (hf d (by simp))).mp hd))
    · exact List.mem_cons.mpr (Or.inr (ih (fun x hx => hf x (by simp [hx])) hd))

private theorem prime_from_factors (N a : ℕ) (factors : List ℕ) (hN : 1 < N)
    (hprod : factors.prod = N - 1) (hf : ∀ d ∈ factors, Nat.Prime d)
    (hfirst : modPower a (N - 1) N = 1)
    (hrest : ∀ d ∈ factors, modPower a ((N - 1) / d) N ≠ 1) : N.Prime := by
  apply lucas_primality N (a : ZMod N)
  · simpa only [hfirst, Nat.cast_one] using (cast_modPower a (N - 1) N).symm
  · intro q hq hd hpow
    have hmem := mem_prime_factors hq factors hf (hprod.symm ▸ hd)
    have hcast : (modPower a ((N - 1) / q) N : ZMod N) = (1 : ℕ) := by
      rw [cast_modPower, Nat.cast_one, hpow]
    have hcong := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    have hlt : modPower a ((N - 1) / q) N < N := modPower_lt a _ N (by omega)
    exact hrest q hmem (by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt hlt,
        Nat.mod_eq_of_lt hN] using hcong)






private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p59 : Nat.Prime 59 := by norm_num
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p103 : Nat.Prime 103 := by norm_num
private theorem p433 : Nat.Prime 433 := by norm_num
private theorem p1997 : Nat.Prime 1997 := by norm_num
private theorem q23 : Nat.Prime 23 := by
  apply prime_from_factors 23 5 [2, 11] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact p2
    · exact p11
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> decide +kernel
private theorem q97 : Nat.Prime 97 := by
  apply prime_from_factors 97 5 [2, 2, 2, 2, 2, 3] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p3
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem q2161 : Nat.Prime 2161 := by
  apply prime_from_factors 2161 23 [2, 2, 2, 2, 3, 3, 3, 5] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p5
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem q29921 : Nat.Prime 29921 := by
  apply prime_from_factors 29921 3 [2, 2, 2, 2, 2, 5, 11, 17] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p5
    · exact p11
    · exact p17
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem q510401 : Nat.Prime 510401 := by
  apply prime_from_factors 510401 3 [2, 2, 2, 2, 2, 2, 5, 5, 11, 29] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p5
    · exact p5
    · exact p11
    · exact p29
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem q9699511 : Nat.Prime 9699511 := by
  apply prime_from_factors 9699511 6 [2, 3, 5, 43, 73, 103] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p5
    · exact p43
    · exact p73
    · exact p103
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem q223092689 : Nat.Prime 223092689 := by
  apply prime_from_factors 223092689 3 [2, 2, 2, 2, 7, 7, 7, 13, 53, 59] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p7
    · exact p7
    · exact p7
    · exact p13
    · exact p53
    · exact p59
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem q6469692883 : Nat.Prime 6469692883 := by
  apply prime_from_factors 6469692883 3 [2, 3, 29, 43, 433, 1997] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p29
    · exact p43
    · exact p433
    · exact p1997
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem nth0 : Nat.nth Nat.Prime 0 = 2 := by
  change Nat.nth Nat.Prime (Nat.count Nat.Prime 2) = 2
  exact Nat.nth_count (by norm_num)
private theorem nth1 : Nat.nth Nat.Prime 1 = 3 := by
  change Nat.nth Nat.Prime (Nat.count Nat.Prime 3) = 3
  exact Nat.nth_count (by norm_num)
private theorem nth2 : Nat.nth Nat.Prime 2 = 5 := by
  change Nat.nth Nat.Prime (Nat.count Nat.Prime 5) = 5
  exact Nat.nth_count (by norm_num)
private theorem nth3 : Nat.nth Nat.Prime 3 = 7 := by
  change Nat.nth Nat.Prime (Nat.count Nat.Prime 7) = 7
  exact Nat.nth_count (by norm_num)
private theorem nth4 : Nat.nth Nat.Prime 4 = 11 := by
  change Nat.nth Nat.Prime (Nat.count Nat.Prime 11) = 11
  exact Nat.nth_count (by norm_num)
private theorem nth5 : Nat.nth Nat.Prime 5 = 13 := by
  change Nat.nth Nat.Prime (Nat.count Nat.Prime 13) = 13
  exact Nat.nth_count (by norm_num)
private theorem nth6 : Nat.nth Nat.Prime 6 = 17 := by
  change Nat.nth Nat.Prime (Nat.count Nat.Prime 17) = 17
  exact Nat.nth_count (by norm_num)
private theorem nth7 : Nat.nth Nat.Prime 7 = 19 := by
  change Nat.nth Nat.Prime (Nat.count Nat.Prime 19) = 19
  exact Nat.nth_count (by norm_num)
private theorem nth8 : Nat.nth Nat.Prime 8 = 23 := by
  change Nat.nth Nat.Prime (Nat.count Nat.Prime 23) = 23
  exact Nat.nth_count (by norm_num)
private theorem nth9 : Nat.nth Nat.Prime 9 = 29 := by
  change Nat.nth Nat.Prime (Nat.count Nat.Prime 29) = 29
  exact Nat.nth_count (by norm_num)
private theorem nth10 : Nat.nth Nat.Prime 10 = 31 := by
  change Nat.nth Nat.Prime (Nat.count Nat.Prime 31) = 31
  exact Nat.nth_count (by norm_num)
private theorem prim3 : P 3 = 30 := by
  change primorial (Nat.nth Nat.Prime 2) = 30
  rw [nth2]
  decide +kernel
private theorem prim4 : P 4 = 210 := by
  change primorial (Nat.nth Nat.Prime 3) = 210
  rw [nth3]
  decide +kernel
private theorem prim5 : P 5 = 2310 := by
  change primorial (Nat.nth Nat.Prime 4) = 2310
  rw [nth4]
  decide +kernel
private theorem prim6 : P 6 = 30030 := by
  change primorial (Nat.nth Nat.Prime 5) = 30030
  rw [nth5]
  decide +kernel
private theorem prim7 : P 7 = 510510 := by
  change primorial (Nat.nth Nat.Prime 6) = 510510
  rw [nth6]
  decide +kernel
private theorem prim8 : P 8 = 9699690 := by
  change primorial (Nat.nth Nat.Prime 7) = 9699690
  rw [nth7]
  decide +kernel
private theorem prim9 : P 9 = 223092870 := by
  change primorial (Nat.nth Nat.Prime 8) = 223092870
  rw [nth8]
  decide +kernel
private theorem prim10 : P 10 = 6469693230 := by
  change primorial (Nat.nth Nat.Prime 9) = 6469693230
  rw [nth9]
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a055211_R1.H1 := by
  intro n hlo hhi
  interval_cases n
  · refine ⟨23, q23, ?_, ?_⟩
    · rw [prim3, nth3]
      decide
    · rw [prim3]
      decide
  · refine ⟨97, q97, ?_, ?_⟩
    · rw [prim4, nth4]
      decide
    · rw [prim4]
      decide
  · refine ⟨2161, q2161, ?_, ?_⟩
    · rw [prim5, nth5]
      decide
    · rw [prim5]
      decide
  · refine ⟨29921, q29921, ?_, ?_⟩
    · rw [prim6, nth6]
      decide
    · rw [prim6]
      decide
  · refine ⟨510401, q510401, ?_, ?_⟩
    · rw [prim7, nth7]
      decide
    · rw [prim7]
      decide
  · refine ⟨9699511, q9699511, ?_, ?_⟩
    · rw [prim8, nth8]
      decide
    · rw [prim8]
      decide
  · refine ⟨223092689, q223092689, ?_, ?_⟩
    · rw [prim9, nth9]
      decide
    · rw [prim9]
      decide
  · refine ⟨6469692883, q6469692883, ?_, ?_⟩
    · rw [prim10, nth10]
      decide
    · rw [prim10]
      decide

