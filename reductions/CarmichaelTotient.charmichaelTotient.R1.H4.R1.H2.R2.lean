import OMAReductions.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1

/-!
# Inverse totients on the high-three branch

Doubling transports every partner of a multiple of four. At the odd core, an odd
preimage of twice its totient or a third preimage of its own totient suffices. The
base modulus is `27 * 49 * 1849 * 361 * 16129`. Exchanging the seven-square for
the prime 757 handles every eligible core in which 343 and 757 are both absent.
Tripling leaves a separate question only when the lower totient has exactly two
preimages and all odd preimages of twice that totient avoid three.
-/

namespace OMA.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1_H2_R2

open CarmichaelTotient Nat

theorem odd_double {core : ℕ} (oddCore : ¬ 2 ∣ core) :
    (2 * core).totient = core.totient := by
  simpa using totient_mul_of_prime_of_not_dvd prime_two oddCore

theorem odd_quadruple {core : ℕ} (oddCore : ¬ 2 ∣ core) :
    (4 * core).totient = 2 * core.totient := by
  rw [show 4 * core = 2 * (2 * core) by ring,
    totient_mul_of_prime_of_dvd prime_two (dvd_mul_right 2 core), odd_double oddCore]

theorem lift_double {source : ℕ} (four : 4 ∣ source)
    (hasPartner : CarmichaelTotientFor source) : CarmichaelTotientFor (2 * source) := by
  obtain ⟨partner, different, equalPhi⟩ := hasPartner
  have evenSource : 2 ∣ source := dvd_trans (by decide : 2 ∣ 4) four
  by_cases evenPartner : 2 ∣ partner
  · refine ⟨2 * partner, by omega, ?_⟩
    rw [totient_mul_of_prime_of_dvd prime_two evenPartner,
      totient_mul_of_prime_of_dvd prime_two evenSource, equalPhi]
  · refine ⟨4 * partner, by omega, ?_⟩
    rw [odd_quadruple evenPartner, totient_mul_of_prime_of_dvd prime_two evenSource, equalPhi]

theorem third_to_four {core partner : ℕ} (oddCore : ¬ 2 ∣ core)
    (notCore : partner ≠ core) (notDouble : partner ≠ 2 * core)
    (equalPhi : partner.totient = core.totient) :
    ∃ witness : ℕ, 4 ∣ witness ∧ witness ≠ 4 * core ∧ witness.totient = (4 * core).totient := by
  by_cases evenPartner : 2 ∣ partner
  · refine ⟨2 * partner, by omega, by omega, ?_⟩
    rw [totient_mul_of_prime_of_dvd prime_two evenPartner, equalPhi, odd_quadruple oddCore]
  · refine ⟨4 * partner, dvd_mul_right 4 partner, by omega, ?_⟩
    rw [odd_quadruple evenPartner, equalPhi, odd_quadruple oddCore]

theorem odd_core_iff {core : ℕ} (oddCore : ¬ 2 ∣ core) :
    CarmichaelTotientFor (4 * core) ↔
      (∃ oddPartner : ℕ, ¬ 2 ∣ oddPartner ∧ oddPartner.totient = 2 * core.totient) ∨
      (∃ third : ℕ, third ≠ core ∧ third ≠ 2 * core ∧ third.totient = core.totient) := by
  constructor
  · rintro ⟨partner, different, equalPhi⟩
    rw [odd_quadruple oddCore] at equalPhi
    by_cases four : 4 ∣ partner
    · obtain ⟨tail, shape⟩ := four
      right
      refine ⟨2 * tail, by omega, by omega, ?_⟩
      rw [shape, show 4 * tail = 2 * (2 * tail) by ring,
        totient_mul_of_prime_of_dvd prime_two (dvd_mul_right 2 tail)] at equalPhi
      omega
    · left
      by_cases evenPartner : 2 ∣ partner
      · obtain ⟨tail, shape⟩ := evenPartner
        have oddTail : ¬ 2 ∣ tail := by omega
        exact ⟨tail, oddTail, by simpa only [shape, odd_double oddTail] using equalPhi⟩
      · exact ⟨partner, evenPartner, equalPhi⟩
  · rintro (⟨partner, oddPartner, equalPhi⟩ | ⟨partner, notCore, notDouble, equalPhi⟩)
    · exact ⟨partner, by omega, equalPhi.trans (odd_quadruple oddCore).symm⟩
    · obtain ⟨witness, _, different, samePhi⟩ := third_to_four oddCore notCore notDouble equalPhi
      exact ⟨witness, different, samePhi⟩

theorem triple_partner {source partner : ℕ} (threeSource : 3 ∣ source)
    (threePartner : 3 ∣ partner) (different : partner ≠ source)
    (equalPhi : partner.totient = source.totient) : CarmichaelTotientFor (3 * source) := by
  refine ⟨3 * partner, by omega, ?_⟩
  rw [totient_mul_of_prime_of_dvd prime_three threePartner,
    totient_mul_of_prime_of_dvd prime_three threeSource, equalPhi]

theorem triple_from_four {source partner : ℕ} (nine : 9 ∣ source) (four : 4 ∣ partner)
    (different : partner ≠ source) (equalPhi : partner.totient = source.totient) :
    CarmichaelTotientFor (3 * source) := by
  have threeSource := dvd_trans (by decide : 3 ∣ 9) nine
  by_cases threePartner : 3 ∣ partner
  · exact triple_partner threeSource threePartner different equalPhi
  · obtain ⟨tail, shape⟩ := four
    have notThree : ¬ 3 ∣ 2 * tail := by omega
    apply triple_partner threeSource (dvd_mul_right 3 (2 * tail)) (by omega)
    calc
      (3 * (2 * tail)).totient = 2 * (2 * tail).totient :=
        totient_mul_of_prime_of_not_dvd prime_three notThree
      _ = (2 * (2 * tail)).totient :=
        (totient_mul_of_prime_of_dvd prime_two (dvd_mul_right 2 tail)).symm
      _ = partner.totient := congrArg Nat.totient (by omega)
      _ = source.totient := equalPhi

theorem swap_seven {core : ℕ} (oddCore : ¬ 2 ∣ core) (modulus : 14243325497163 ∣ core)
    (notCube : ¬ 343 ∣ core) (missing : ¬ 757 ∣ core) :
    ∃ partner : ℕ, ¬ 2 ∣ partner ∧ partner.totient = 2 * core.totient ∧ 3 ∣ partner := by
  obtain ⟨scale, shape⟩ := modulus
  let tail := 3 * 1849 * 361 * 16129 * scale
  have split : core = 49 * (9 * tail) := by rw [shape]; dsimp [tail]; ring
  have threeTail : 3 ∣ tail := ⟨1849 * 361 * 16129 * scale, by dsimp [tail]; ring⟩
  have oddTail : ¬ 2 ∣ tail := fun divides ↦ oddCore
    (split ▸ dvd_mul_of_dvd_right (dvd_mul_of_dvd_right divides 9) 49)
  have noPartnerPrime : ¬ 757 ∣ tail := fun divides ↦ missing
    (split ▸ dvd_mul_of_dvd_right (dvd_mul_of_dvd_right divides 9) 49)
  have noSeven : ¬ 7 ∣ 9 * tail := by
    rintro ⟨extra, multiple⟩
    exact notCube ⟨extra, by rw [split, multiple]; ring⟩
  have coprime : Coprime 49 (9 * tail) :=
    (((by decide : Nat.Prime 7).coprime_iff_not_dvd).mpr noSeven).pow_left 2
  have phiTail : (9 * tail).totient = 9 * tail.totient := by
    rw [show 9 * tail = 3 * (3 * tail) by ring,
      totient_mul_of_prime_of_dvd prime_three (dvd_mul_right 3 tail),
      totient_mul_of_prime_of_dvd prime_three threeTail]
    ring
  have phiSeven : (49 : ℕ).totient = 42 := totient_prime_pow_succ (by decide : Nat.Prime 7) 1
  refine ⟨757 * tail, fun divides ↦ oddTail ((prime_two.dvd_mul.mp divides).resolve_left (by decide)),
    ?_, dvd_mul_of_dvd_right threeTail 757⟩
  rw [totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 757) noPartnerPrime,
    split, totient_mul coprime, phiSeven, phiTail]
  ring

def H1 : Prop :=
  ∀ core : ℕ, ¬ 2 ∣ core → 14243325497163 ∣ core → ¬ 81 ∣ core →
    (343 ∣ core ∨ 757 ∣ core) →
    (∃ oddPartner : ℕ, ¬ 2 ∣ oddPartner ∧ oddPartner.totient = 2 * core.totient) ∨
    (∃ third : ℕ, third ≠ core ∧ third ≠ 2 * core ∧ third.totient = core.totient)

def H2 : Prop :=
  ∀ core : ℕ, ¬ 2 ∣ core → 14243325497163 ∣ core →
    (343 ∣ core ∨ 757 ∣ core) →
    (∀ preimage : ℕ, preimage.totient = core.totient → preimage = core ∨ preimage = 2 * core) →
    (∃ preimage : ℕ, ¬ 2 ∣ preimage ∧ preimage.totient = 2 * core.totient) →
    (∀ preimage : ℕ, ¬ 2 ∣ preimage → preimage.totient = 2 * core.totient → ¬ 3 ∣ preimage) →
    (∃ oddPartner : ℕ, ¬ 2 ∣ oddPartner ∧ oddPartner.totient = 6 * core.totient) ∨
    (∃ third : ℕ, third ≠ 3 * core ∧ third ≠ 6 * core ∧ third.totient = 3 * core.totient)

theorem lift_odd_core (exceptional : H2) {core : ℕ} (oddCore : ¬ 2 ∣ core)
    (modulus : 14243325497163 ∣ core) (previous : CarmichaelTotientFor (4 * core)) :
    CarmichaelTotientFor (3 * (4 * core)) := by
  have nine : 9 ∣ 4 * core := dvd_mul_of_dvd_right (dvd_trans (by decide) modulus) 4
  have threeCore : 3 ∣ core := dvd_trans (by decide) modulus
  by_cases hasThird : ∃ third : ℕ, third ≠ core ∧ third ≠ 2 * core ∧ third.totient = core.totient
  · obtain ⟨third, notCore, notDouble, equalPhi⟩ := hasThird
    obtain ⟨partner, four, different, samePhi⟩ := third_to_four oddCore notCore notDouble equalPhi
    exact triple_from_four nine four different samePhi
  · obtain oddExists := ((odd_core_iff oddCore).mp previous).resolve_right hasThird
    by_cases divisible : ∃ partner : ℕ, ¬ 2 ∣ partner ∧ partner.totient = 2 * core.totient ∧ 3 ∣ partner
    · obtain ⟨partner, oddPartner, equalPhi, threePartner⟩ := divisible
      have different : partner ≠ 4 * core := fun equal ↦ oddPartner
        (equal ▸ dvd_mul_of_dvd_left (by decide : 2 ∣ 4) core)
      exact triple_partner (dvd_trans (by decide : 3 ∣ 9) nine) threePartner
        different (equalPhi.trans (odd_quadruple oddCore).symm)
    · have onlyPair (preimage : ℕ) (equalPhi : preimage.totient = core.totient) :
          preimage = core ∨ preimage = 2 * core := by
        by_contra! distinct
        exact hasThird ⟨preimage, distinct.1, distinct.2, equalPhi⟩
      have avoidThree (preimage : ℕ) (oddPreimage : ¬ 2 ∣ preimage)
          (equalPhi : preimage.totient = 2 * core.totient) : ¬ 3 ∣ preimage :=
        fun divides ↦ divisible ⟨preimage, oddPreimage, equalPhi, divides⟩
      have oddTriple : ¬ 2 ∣ 3 * core := fun divides ↦
        oddCore ((prime_two.dvd_mul.mp divides).resolve_left (by decide))
      have obstruction : 343 ∣ core ∨ 757 ∣ core := by
        by_contra! absent
        obtain ⟨partner, oddPartner, equalPhi, threePartner⟩ :=
          swap_seven oddCore modulus absent.1 absent.2
        exact avoidThree partner oddPartner equalPhi threePartner
      rw [show 3 * (4 * core) = 4 * (3 * core) by ring, odd_core_iff oddTriple,
        totient_mul_of_prime_of_dvd prime_three threeCore]
      simpa only [← Nat.mul_assoc] using exceptional core oddCore modulus obstruction onlyPair oddExists avoidThree

theorem all_multipliers (base : H1) (exceptional : H2) (multiplier : ℕ) :
    0 < multiplier → CarmichaelTotientFor (4 * (14243325497163 * multiplier)) := by
  induction multiplier using Nat.strong_induction_on with
  | h multiplier smaller =>
    intro positive
    by_cases evenMultiplier : 2 ∣ multiplier
    · obtain ⟨tail, rfl⟩ := evenMultiplier
      have prior := smaller tail (by omega) (by omega)
      convert lift_double (dvd_mul_right 4 (14243325497163 * tail)) prior using 1
      ring
    · by_cases threeMultiplier : 3 ∣ multiplier
      · obtain ⟨tail, rfl⟩ := threeMultiplier
        have oddTail : ¬ 2 ∣ tail := by omega
        have oddCore : ¬ 2 ∣ 14243325497163 * tail := fun divides ↦
          oddTail ((prime_two.dvd_mul.mp divides).resolve_left (by decide))
        have prior := smaller tail (by omega) (by omega)
        convert lift_odd_core exceptional oddCore (dvd_mul_right 14243325497163 tail) prior using 1
        ring
      · have oddCore : ¬ 2 ∣ 14243325497163 * multiplier := fun divides ↦
          evenMultiplier ((prime_two.dvd_mul.mp divides).resolve_left (by decide))
        have notHigh : ¬ 81 ∣ 14243325497163 * multiplier := by
          intro high
          have stripped : 3 ∣ 527530573969 * multiplier := by
            apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 27)
            simpa only [← Nat.mul_assoc] using high
          exact threeMultiplier ((prime_three.dvd_mul.mp stripped).resolve_left (by decide))
        apply (odd_core_iff oddCore).mpr
        by_cases obstruction : 343 ∣ 14243325497163 * multiplier ∨ 757 ∣ 14243325497163 * multiplier
        · exact base _ oddCore (dvd_mul_right _ _) notHigh obstruction
        · push Not at obstruction
          obtain ⟨partner, oddPartner, equalPhi, _⟩ :=
            swap_seven oddCore (dvd_mul_right _ _) obstruction.1 obstruction.2
          exact Or.inl ⟨partner, oddPartner, equalPhi⟩

theorem main : H1 → H2 → OMA.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1.H2 := by
  intro base exceptional source positive first second third fourth fifth
  have pair : 108 * 49 ∣ source := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) first second
  have three : 108 * 49 * 1849 ∣ source := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) pair third
  have four : 108 * 49 * 1849 * 361 ∣ source := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) three fourth
  have full : 108 * 49 * 1849 * 361 * 16129 ∣ source :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) four fifth
  obtain ⟨multiplier, shape⟩ := full
  have posMultiplier : 0 < multiplier := Nat.pos_of_ne_zero (fun zero ↦
    positive.ne' (by simpa only [zero, Nat.mul_zero] using shape))
  rw [shape]
  convert all_multipliers base exceptional multiplier posMultiplier using 1
  ring

end OMA.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1_H2_R2
