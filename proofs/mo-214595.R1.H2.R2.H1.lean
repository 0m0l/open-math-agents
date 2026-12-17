import OMAReductions.R_mo_214595_R1_H2_R2

/-!
# Proof of reduction step mo-214595.R1.H2.R2.H1

Certifies the eight periodic modular obstructions over `r ≡ 3 (mod 6)` with
`r ≥ 600` hitting one of the congruences modulo `17, 23, 37, 41, 53, 73`,
showing at least one of `{10^(2^r) + k | k ∈ {1, 3, 7, 9}}` is composite via a
fixed prime divisor `p` obtained from the orbit of `x ↦ x^2 mod p` at `10`.
-/

namespace OMA.P_mo_214595_R1_H2_R2_H1

private theorem squaring (p x j : ℕ) :
    ((fun y : ℕ => y ^ 2 % p)^[j]) (x % p) = x ^ (2 ^ j) % p := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ 2 j, pow_mul]
    exact (Nat.mod_modEq _ _).pow 2

private theorem periodic_obstruction (p k s m r : ℕ) (hp : 1 < p) (size : p < 10 ^ (2 ^ r) + k)
    (hs : s ≤ r) (res : r % m = s % m)
    (cycle : ((fun y : ℕ => y ^ 2 % p)^[s + m]) (10 % p) = ((fun y : ℕ => y ^ 2 % p)^[s]) (10 % p))
    (hit : (((fun y : ℕ => y ^ 2 % p)^[s]) (10 % p) + k) % p = 0) :
    ¬ (10 ^ (2 ^ r) + k).Prime := by
  let f := fun y : ℕ => y ^ 2 % p
  obtain ⟨j, h⟩ := (Nat.modEq_iff_dvd' hs).mp (show s ≡ r [MOD m] from res.symm)
  have rr : r = s + m * j := by omega
  have fixed : f^[m] (f^[s] (10 % p)) = f^[s] (10 % p) := by
    rw [← Function.iterate_add_apply, Nat.add_comm]
    exact cycle
  have e : f^[r] (10 % p) = f^[s] (10 % p) := by
    rw [rr, Nat.add_comm, Function.iterate_add_apply, Function.iterate_mul]
    exact Function.iterate_fixed fixed j
  have bad : p ∣ 10 ^ (2 ^ r) + k := by
    apply Nat.dvd_of_mod_eq_zero
    rw [← Nat.mod_add_mod, ← squaring, e, hit]
  exact Nat.not_prime_of_dvd_of_lt bad hp size

private def obstructions : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [ (17, 12, 1229, 7, 63),
    (23, 19, 283, 3, 111),
    (37, 17, 56197, 3, 165),
    (41, 22, 29881, 9, 63),
    (53, 3, 643, 3, 3),
    (53, 29, 1499, 7, 135),
    (73, 66, 7013, 9, 285),
    (73, 24, 86923, 7, 243) ]

private def checkRow (row : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let d := row.1
  let a := row.2.1
  let p := row.2.2.1
  let k := row.2.2.2.1
  let s := row.2.2.2.2
  let m := 6 * d
  decide (1 < p) &&
  decide (p ≤ 10 ^ 5) &&
  decide (s ≤ 600) &&
  decide (Nat.Coprime 6 d) &&
  (k == 1 || k == 3 || k == 7 || k == 9) &&
  (s % 6 == 3) &&
  (s % d == a) &&
  (((fun y : ℕ => y ^ 2 % p)^[s + m]) (10 % p) == ((fun y : ℕ => y ^ 2 % p)^[s]) (10 % p)) &&
  ((((fun y : ℕ => y ^ 2 % p)^[s]) (10 % p) + k) % p == 0)

private theorem obstructions_cert : obstructions.all checkRow = true := by
  decide +kernel

end OMA.P_mo_214595_R1_H2_R2_H1

open OMA.P_mo_214595_R1_H2_R2_H1 in
theorem OMA.solution : OMA.R_mo_214595_R1_H2_R2.H1 := by
  intro r hr h6 hcongr
  have hhit : (obstructions.any fun row => r % row.1 == row.2.1) = true := by
    simp only [obstructions, List.any_cons, List.any_nil, Bool.or_false,
      Bool.or_eq_true, beq_iff_eq]
    exact hcongr
  rw [List.any_eq_true] at hhit
  obtain ⟨row, hrow_mem, hrow_hit⟩ := hhit
  have hcheck := List.all_eq_true.mp obstructions_cert row hrow_mem
  rcases row with ⟨d, a, p, k, s⟩
  simp only [checkRow, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hcheck
  rcases hcheck with ⟨⟨⟨⟨⟨⟨⟨⟨hp, hple⟩, hsle⟩, hcop⟩, hk⟩, hs6⟩, hsd⟩, hcyc⟩, hzero⟩
  have hrd : r % d = a := beq_iff_eq.mp hrow_hit
  have hc6 : r ≡ s [MOD 6] := by show r % 6 = s % 6; omega
  have hcd : r ≡ s [MOD d] := by show r % d = s % d; omega
  have hmod : r % (6 * d) = s % (6 * d) :=
    (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hc6, hcd⟩
  have h2r : 2 ^ 3 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
  have hsize : p < 10 ^ (2 ^ r) + k := by
    have hpow : 10 ^ 5 < 10 ^ (2 ^ r) :=
      lt_of_lt_of_le (by decide : 10 ^ 5 < 10 ^ 8) (Nat.pow_le_pow_right (by decide) h2r)
    omega
  refine ⟨k, ?_, periodic_obstruction p k s (6 * d) r hp hsize (by omega) hmod hcyc hzero⟩
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto
