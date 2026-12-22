import OMAReductions.R_mo_214595_R1_H2_R1

/-!
# Proof of reduction step mo-214595.R1.H2.R1.H1

Certifies the twenty periodic modular obstructions showing that for every
`r ≥ 512` hitting any of the twenty `(m, a)` congruences `r ≡ a (mod m)`, at
least one of `{10^(2^r) + k | k ∈ {1, 3, 7, 9}}` is composite via a fixed
prime divisor `p` obtained from the orbit of `x ↦ x^2 mod p` starting at `10`.
-/

namespace OMA.P_mo_214595_R1_H2_R1_H1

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

private def obstructions : List ((ℕ × ℕ) × (ℕ × ℕ × ℕ)) :=
  [ ((10, 5), (23, 7, 35)),
    ((8, 1), (103, 3, 33)),
    ((36, 3), (149, 9, 39)),
    ((54, 21), (163, 3, 75)),
    ((21, 18), (197, 7, 39)),
    ((180, 159), (1087, 3, 159)),
    ((54, 3), (1297, 3, 57)),
    ((140, 41), (4261, 3, 41)),
    ((135, 54), (4337, 7, 54)),
    ((84, 33), (5717, 9, 33)),
    ((36, 33), (6571, 3, 33)),
    ((420, 129), (10973, 7, 129)),
    ((45, 39), (17669, 7, 39)),
    ((420, 297), (22153, 9, 297)),
    ((105, 66), (36457, 9, 66)),
    ((540, 369), (38953, 3, 369)),
    ((84, 63), (76441, 9, 63)),
    ((378, 141), (245593, 3, 141)),
    ((504, 405), (781999, 7, 405)),
    ((140, 47), (799801, 7, 47)) ]

private def checkRow (row : (ℕ × ℕ) × (ℕ × ℕ × ℕ)) : Bool :=
  let m := row.1.1
  let a := row.1.2
  let p := row.2.1
  let k := row.2.2.1
  let s := row.2.2.2
  decide (1 < p) &&
  decide (p ≤ 10 ^ 6) &&
  decide (s ≤ 512) &&
  (k == 1 || k == 3 || k == 7 || k == 9) &&
  (s % m == a) &&
  (((fun y : ℕ => y ^ 2 % p)^[s + m]) (10 % p) == ((fun y : ℕ => y ^ 2 % p)^[s]) (10 % p)) &&
  ((((fun y : ℕ => y ^ 2 % p)^[s]) (10 % p) + k) % p == 0)

private theorem obstructions_cert : obstructions.all checkRow = true := by
  decide +kernel

end OMA.P_mo_214595_R1_H2_R1_H1

open OMA.P_mo_214595_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_mo_214595_R1_H2_R1.H1 := by
  intro r hr hany
  have hclasses :
      ([(10, 5), (8, 1), (36, 3), (54, 21), (21, 18),
        (180, 159), (54, 3), (140, 41), (135, 54), (84, 33),
        (36, 33), (420, 129), (45, 39), (420, 297), (105, 66),
        (540, 369), (84, 63), (378, 141), (504, 405), (140, 47)] : List (ℕ × ℕ)) =
      obstructions.map Prod.fst := rfl
  rw [hclasses, List.any_eq_true] at hany
  obtain ⟨c, hc_mem, hc_hit⟩ := hany
  rw [List.mem_map] at hc_mem
  obtain ⟨row, hrow_mem, rfl⟩ := hc_mem
  have hcheck := List.all_eq_true.mp obstructions_cert row hrow_mem
  rcases row with ⟨⟨m, a⟩, ⟨p, k, s⟩⟩
  simp only [checkRow, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hcheck
  rcases hcheck with ⟨⟨⟨⟨⟨⟨hp, hple⟩, hsle⟩, hk⟩, hsm⟩, hcyc⟩, hhit⟩
  have hmod : r % m = s % m := by
    have hrm : r % m = a := beq_iff_eq.mp hc_hit
    omega
  have h2r : 2 ^ 3 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
  have hsize : p < 10 ^ (2 ^ r) + k := by
    have hpow : 10 ^ 6 < 10 ^ (2 ^ r) :=
      lt_of_lt_of_le (by decide : 10 ^ 6 < 10 ^ 8) (Nat.pow_le_pow_right (by decide) h2r)
    omega
  refine ⟨k, ?_, periodic_obstruction p k s m r hp hsize (by omega) hmod hcyc hhit⟩
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto
