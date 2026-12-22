import OMAReductions.R_oeis_a241492_R1

-- Step oeis-a241492.R1.H1: hypothesis H1 of reduction oeis-a241492.R1
-- Credit: @DTitovAI

open OMA.S_oeis_a241492

private def certifies (p k : ℕ) : Bool :=
  let g := k * (k + 1)
  decide (g < p ∧ g ^ (p - 1) % p = 1) &&
    (p - 1).primeFactorsList.all (fun q => decide (g ^ ((p - 1) / q) % p ≠ 1))

private def witness (p : ℕ) : ℕ :=
  ((List.range 32).find? (certifies p)).getD 0

private def checkPrime (p : ℕ) : Bool :=
  if p.Prime ∧ 7 < p then certifies p (witness p) else true

-- Check the finite range in blocks to bound the kernel computation per proof.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem checkBlock (block : Fin 16) :
    (List.range 64).all (fun i => checkPrime (64 * block.val + i)) = true := by
  fin_cases block <;> decide +kernel

private theorem certifies_order {p k : ℕ} (hp : 1 < p) (h : certifies p k = true) :
    k * (k + 1) < p ∧ IsPrimitiveRootMod (k * (k + 1)) p := by
  let g := k * (k + 1)
  change (decide (g < p ∧ g ^ (p - 1) % p = 1) &&
    (p - 1).primeFactorsList.all (fun q => decide (g ^ ((p - 1) / q) % p ≠ 1))) = true at h
  obtain ⟨hfull, hprimes⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hlt, hpow⟩ := of_decide_eq_true hfull
  refine ⟨hlt, ?_⟩
  change orderOf (g : ZMod p) = p - 1
  have residue (e : ℕ) : (g : ZMod p) ^ e = 1 ↔ g ^ e % p = 1 := by
    rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp]
  obtain ⟨j, hj⟩ := orderOf_dvd_of_pow_eq_one ((residue _).mpr hpow)
  by_contra hne
  have hjne : j ≠ 1 := by
    intro he
    exact hne (by simpa only [he, mul_one] using hj.symm)
  obtain ⟨q, hq, r, hr⟩ := Nat.exists_prime_and_dvd hjne
  have heq : p - 1 = (orderOf (g : ZMod p) * r) * q := by rw [hj, hr]; ac_rfl
  have hqd : q ∣ p - 1 := ⟨_, heq.trans (Nat.mul_comm _ _)⟩
  have hmem := (Nat.mem_primeFactorsList_iff_dvd (by omega : p - 1 ≠ 0) hq).mpr hqd
  have hnon := of_decide_eq_true (List.all_eq_true.mp hprimes q hmem)
  have hd : orderOf (g : ZMod p) ∣ (p - 1) / q := by
    refine ⟨r, ?_⟩
    rw [heq, Nat.mul_div_cancel _ hq.pos]
  exact hnon ((residue _).mp (orderOf_dvd_iff_pow_eq_one.mp hd))

theorem OMA.solution : OMA.R_oeis_a241492_R1.H1 := by
  intro p hp hprime hgt
  let block : Fin 16 := ⟨p / 64, by omega⟩
  have hc := List.all_eq_true.mp (checkBlock block) (p % 64)
    (List.mem_range.mpr (Nat.mod_lt p (by decide)))
  have hp_eq : 64 * block.val + p % 64 = p := by
    simpa only [block, Nat.add_comm] using Nat.mod_add_div p 64
  rw [hp_eq] at hc
  have hv : certifies p (witness p) = true := by
    simpa only [checkPrime, if_pos (show p.Prime ∧ 7 < p from ⟨hprime, hgt⟩)] using hc
  exact ⟨witness p, certifies_order (by omega) hv⟩
