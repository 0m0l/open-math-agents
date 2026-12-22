import OMAReductions.R_oeis_a242345_R1

/-! The finite range of Sun's simultaneous primitive-root conjecture. -/

-- Step oeis-a242345.R1.H1: hypothesis H1 of reduction oeis-a242345.R1
-- Credit: @DTitovAI

open OMA.S_oeis_a242345

private def orderTest (p g : ℕ) : Bool :=
  let b := g % p
  decide (b ^ (p - 1) % p = 1) &&
    (p - 1).primeFactorsList.all (fun r => decide (b ^ ((p - 1) / r) % p ≠ 1))

private theorem orderTest_sound {p g : ℕ} (hp : 1 < p) (h : orderTest p g = true) :
    IsPrimitiveRootMod g p := by
  let b := g % p
  change (decide (b ^ (p - 1) % p = 1) &&
    (p - 1).primeFactorsList.all (fun r => decide (b ^ ((p - 1) / r) % p ≠ 1))) = true at h
  obtain ⟨hfull, hprimes⟩ := Bool.and_eq_true_iff.mp h
  have hpow := of_decide_eq_true hfull
  change orderOf (g : ZMod p) = p - 1
  have residue (e : ℕ) : (g : ZMod p) ^ e = 1 ↔ b ^ e % p = 1 := by
    rw [← ZMod.natCast_mod g p, ← Nat.cast_pow, ← Nat.cast_one,
      ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp]
  obtain ⟨j, hj⟩ := orderOf_dvd_of_pow_eq_one ((residue _).mpr hpow)
  by_contra hne
  have hjne : j ≠ 1 := by
    intro he
    exact hne (by simpa only [he, mul_one] using hj.symm)
  obtain ⟨r, hr, s, hs⟩ := Nat.exists_prime_and_dvd hjne
  have heq : p - 1 = (orderOf (g : ZMod p) * s) * r := by
    rw [hj, hs]
    ac_rfl
  have hrd : r ∣ p - 1 := ⟨_, heq.trans (Nat.mul_comm _ _)⟩
  have hmem := (Nat.mem_primeFactorsList_iff_dvd (by omega : p - 1 ≠ 0) hr).mpr hrd
  have hnon := of_decide_eq_true (List.all_eq_true.mp hprimes r hmem)
  have hd : orderOf (g : ZMod p) ∣ (p - 1) / r := by
    refine ⟨s, ?_⟩
    rw [heq, Nat.mul_div_cancel _ hr.pos]
  exact hnon ((residue _).mp (orderOf_dvd_iff_pow_eq_one.mp hd))

private def certifies (p q : ℕ) : Bool :=
  decide (q.Prime ∧ q < p) && (orderTest p q && orderTest p (2 ^ q - q))

private def witness (p : ℕ) : ℕ := ((List.range 224).find? (certifies p)).getD 0

private def checkPrime (p : ℕ) : Bool :=
  if p.Prime ∧ 2 < p then certifies p (witness p) else true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem checkBlock (block : Fin 32) :
    (List.range 64).all (fun i => checkPrime (64 * block.val + i)) = true := by
  fin_cases block <;> decide +kernel

theorem OMA.solution : OMA.R_oeis_a242345_R1.H1 := by
  intro p hp hodd hbound
  let block : Fin 32 := ⟨p / 64, by omega⟩
  have hc := List.all_eq_true.mp (checkBlock block) (p % 64)
    (List.mem_range.mpr (Nat.mod_lt p (by decide)))
  have heq : 64 * block.val + p % 64 = p := by
    simpa only [block, Nat.add_comm] using Nat.mod_add_div p 64
  rw [heq] at hc
  have hv : certifies p (witness p) = true := by
    simpa only [checkPrime, if_pos (show p.Prime ∧ 2 < p from ⟨hp, hodd⟩)] using hc
  obtain ⟨hq, hg⟩ := Bool.and_eq_true_iff.mp hv
  obtain ⟨hqprime, hqlt⟩ := of_decide_eq_true hq
  obtain ⟨hfirst, hsecond⟩ := Bool.and_eq_true_iff.mp hg
  exact ⟨witness p, hqprime, hqlt, orderTest_sound (by omega) hfirst,
    orderTest_sound (by omega) hsecond⟩
