import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R2_H2_R1
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
Split the prime-index layer for the unique repeated odd prime 11.
For u prime at least 191, the cofactor (121^u+1)/122 is an odd squarefree
divisor of n and is coprime to 61. Every prime in the cofactor has order
4u for base 11 and is 1 modulo 12u. The two hypotheses retain the
uniform binary-exponent bounds for the prime and composite cofactors.
The product and simple-support valuation arguments follow the parent
reduction by @perturbedmuffin.
-/

namespace OMACyclotomicEleven

private theorem layer_data_aux (k : ℕ) :
    ∃ L : ℕ, 122 * L = 121 ^ (2 * k + 1) + 1 ∧
      L ≡ 2 * k + 1 [MOD 61] ∧ Odd L := by
  induction k with
  | zero => exact ⟨1, by decide, by decide, by decide⟩
  | succ k ih =>
    obtain ⟨L, hL, hmod, hodd⟩ := ih
    have hpos : 1 ≤ L := hodd.pos
    let M := 121 ^ 2 * (L - 1) + 14521
    have hM : 122 * M = 121 ^ (2 * (k + 1) + 1) + 1 := by
      dsimp [M]
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]
      have hsub : L - 1 + 1 = L := Nat.sub_add_cancel hpos
      norm_num1
      omega
    have hmod₁ : M ≡ (L - 1) + 3 [MOD 61] := by
      dsimp [M]
      simpa only [one_mul] using
        ((show 14641 ≡ 1 [MOD 61] by decide).mul
          (Nat.ModEq.refl (L - 1))).add (show 14521 ≡ 3 [MOD 61] by decide)
    have hmod₂ : (L - 1) + 3 = L + 2 := by omega
    have hoddM : Odd M := by
      rcases hodd with ⟨j, hj⟩
      refine ⟨121 ^ 2 * j + 7260, ?_⟩
      dsimp [M]
      rw [show L - 1 = 2 * j by omega]
      omega
    refine ⟨M, hM, hmod₁.trans ?_, hoddM⟩
    rw [hmod₂, show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega]
    exact hmod.add_right 2

theorem layer_data {u : ℕ} (hu : Odd u) :
    let L := (121 ^ u + 1) / 122
    122 * L = 121 ^ u + 1 ∧ L ≡ u [MOD 61] ∧ Odd L := by
  obtain ⟨k, hk⟩ := hu
  rw [hk]
  obtain ⟨L, hL, hmod, hodd⟩ := layer_data_aux k
  have eq : (121 ^ (2 * k + 1) + 1) / 122 = L := by
    rw [← hL, Nat.mul_div_cancel_left _ (by decide : 0 < 122)]
  rw [eq]
  exact ⟨hL, hmod, hodd⟩

theorem layer_order {u q : ℕ} (hu : u.Prime) (hu191 : 191 ≤ u) (hq : q.Prime)
    (hdiv : q ∣ (121 ^ u + 1) / 122) :
    q ≠ 2 ∧ q ≠ 61 ∧ orderOf (11 : ZMod q) = 4 * u ∧ 4 * u ∣ q - 1 := by
  let L := (121 ^ u + 1) / 122
  have hou : Odd u := hu.odd_of_ne_two (by omega)
  obtain ⟨hL, hmod, hodd⟩ := layer_data hou
  have hn2 : q ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hdiv)
  have hn61 : q ≠ 61 := by
    rintro rfl
    have hud : 61 ∣ u := by
      apply Nat.dvd_of_mod_eq_zero
      change (121 ^ u + 1) / 122 % 61 = u % 61 at hmod
      exact hmod.symm.trans (Nat.mod_eq_zero_of_dvd hdiv)
    rcases (Nat.dvd_prime hu).mp hud with h | h <;> omega
  refine ⟨hn2, hn61, ?_⟩
  let : Fact q.Prime := ⟨hq⟩
  have hneg : (11 : ZMod q) ^ (2 * u) = -1 := by
    have hseed : q ∣ 11 ^ (2 * u) + 1 := by
      rw [pow_mul, show (11 : ℕ) ^ 2 = 121 by decide, ← hL]
      exact dvd_mul_of_dvd_right hdiv _
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr hseed
    push_cast at z
    linear_combination z
  have hminus : (-1 : ZMod q) ≠ 1 := by
    intro h
    have z : (2 : ZMod q) = 0 := by linear_combination -h
    have q2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast z)
    exact hn2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp q2)
  have hfour : (11 : ZMod q) ^ 4 ≠ 1 := by
    intro hf
    obtain ⟨k, hk⟩ := hou
    have hh := hneg
    rw [hk, show 2 * (2 * k + 1) = 4 * k + 2 by omega, pow_add, pow_mul, hf, one_pow, one_mul] at hh
    have z : (122 : ZMod q) = 0 := by
      convert congrArg (fun x : ZMod q => x + 1) hh using 1 <;> norm_num
    have q122 := (ZMod.natCast_eq_zero_iff 122 q).mp (by exact_mod_cast z)
    rcases hq.dvd_mul.mp (show q ∣ 2 * 61 from q122) with h | h
    · exact hn2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
    · exact hn61 ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h)
  have hpow : (11 : ZMod q) ^ (4 * u) = 1 := by
    rw [show 4 * u = (2 * u) * 2 by omega, pow_mul, hneg, neg_one_sq]
  have hord : orderOf (11 : ZMod q) = 4 * u := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by positivity) hpow
    intro r hr rd
    rcases hr.dvd_mul.mp rd with h | h
    · have he : r = 2 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp
        (hr.dvd_of_dvd_pow (show r ∣ 2 ^ 2 from h))
      subst r
      rw [show 4 * u / 2 = 2 * u by omega, hneg]
      exact hminus
    · have he : r = u := (Nat.prime_dvd_prime_iff_eq hr hu).mp h
      subst r
      rw [Nat.mul_div_cancel _ hu.pos]
      exact hfour
  have h11 : (11 : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega : 2 * u ≠ 0)] at hneg
    exact (neg_ne_zero.mpr one_ne_zero) hneg.symm
  exact ⟨hord, hord ▸ ZMod.orderOf_dvd_card_sub_one h11⟩

private theorem component_dvd {n p d : ℕ}
    (hproduct : (∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q)) = 2 * n)
    (hp : p ∈ n.primeFactors) (hc : d.Coprime 2) (hdiv : d ∣ 1 + p ^ n.factorization p) :
    d ∣ n := by
  apply hc.dvd_of_dvd_mul_left
  rw [← hproduct]
  exact hdiv.trans (Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp)

private theorem simple_factor {n p : ℕ} (hn : n ≠ 0)
    (honly : ∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = 11)
    (hp : p.Prime) (hpn : p ∣ n) (h2 : p ≠ 2) (h11 : p ≠ 11) :
    n.factorization p = 1 := by
  have hpos := hp.factorization_pos_of_dvd hn hpn
  by_contra! hne
  exact h11 ((honly p).mp ⟨hp, h2, (hp.pow_dvd_iff_le_factorization hn).mpr (by omega)⟩)

private theorem five_in_support {n : ℕ} (hn : n ≠ 0)
    (hproduct : (∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q)) = 2 * n)
    (ha : n.factorization 2 % 4 = 2) : 5 ∣ n := by
  have h2 : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization hn).mpr (by omega)
  have h2mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn⟩
  let k := n.factorization 2 / 2
  have hk : n.factorization 2 = 2 * k := by dsimp [k]; omega
  have ho : Odd k := Nat.odd_iff.mpr (by dsimp [k]; omega)
  have hdiv := ho.nat_add_dvd_pow_add_pow ((2 : ℕ) ^ 2) 1
  apply component_dvd hproduct h2mem (by decide)
  simpa only [one_pow, ← pow_mul, ← hk, show (2 : ℕ) ^ 2 + 1 = 5 by decide,
    Nat.add_comm 1] using hdiv

private theorem no_second_three_source {n q : ℕ} (hn : n ≠ 0)
    (hproduct : (∏ t ∈ n.primeFactors, (1 + t ^ n.factorization t)) = 2 * n)
    (honly : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (h5 : 5 ∣ n) (hq : q.Prime) (hqn : q ∣ n)
    (h2 : q ≠ 2) (hq5 : q ≠ 5) (h11 : q ≠ 11) : q % 3 ≠ 2 := by
  intro hres
  have hqmem := Nat.mem_primeFactors.mpr ⟨hq, hqn, hn⟩
  have h5mem := Nat.mem_primeFactors.mpr ⟨show (5 : ℕ).Prime by decide, h5, hn⟩
  have sub : ({q, 5} : Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> assumption
  have hpair := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1 + p ^ n.factorization p) sub
  rw [Finset.prod_pair hq5, hproduct, simple_factor hn honly hq hqn h2 h11,
    simple_factor hn honly (by decide) h5 (by decide) (by decide), pow_one, pow_one] at hpair
  have hnine : (9 : ℕ) ∣ (1 + q) * (1 + 5) :=
    mul_dvd_mul (by omega : 3 ∣ 1 + q) (by decide : 3 ∣ 1 + 5)
  have hdiv := (show Nat.Coprime 9 2 by decide).dvd_of_dvd_mul_left (hnine.trans hpair)
  exact (by decide : (3 : ℕ) ≠ 11) ((honly 3).mp ⟨by decide, by decide, hdiv⟩)

theorem layer_profile {n u : ℕ} (hn : n ≠ 0)
    (hproduct : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n)
    (honly : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (ha : n.factorization 2 % 4 = 2) (he : n.factorization 11 = 2 * u)
    (hu : u.Prime) (hu191 : 191 ≤ u) :
    let L := (121 ^ u + 1) / 122
    1 < L ∧ Odd L ∧ Nat.Coprime L 61 ∧ Squarefree L ∧ L ∣ n ∧
      ∀ q ∈ L.primeFactors, orderOf (11 : ZMod q) = 4 * u ∧ 12 * u ∣ q - 1 := by
  let L := (121 ^ u + 1) / 122
  change 1 < L ∧ Odd L ∧ L.Coprime 61 ∧ Squarefree L ∧ L ∣ n ∧ _
  have hou := hu.odd_of_ne_two (by omega)
  obtain ⟨hL, hmod, hodd⟩ := layer_data hou
  have hnontrivial : 1 < L := by
    have hbig := Nat.pow_lt_pow_right (by decide : 1 < 121) (by omega : 1 < u)
    change 122 * L = 121 ^ u + 1 at hL
    rw [pow_one] at hbig
    omega
  have hnot61 : ¬61 ∣ L := by
    intro hdiv
    have hud : 61 ∣ u := by
      apply Nat.dvd_of_mod_eq_zero
      change L % 61 = u % 61 at hmod
      exact hmod.symm.trans (Nat.mod_eq_zero_of_dvd hdiv)
    rcases (Nat.dvd_prime hu).mp hud with h | h <;> omega
  have hLsource : L ∣ 1 + 11 ^ n.factorization 11 := by
    rw [he, pow_mul, show (11 : ℕ) ^ 2 = 121 by decide, Nat.add_comm 1, ← hL]
    exact dvd_mul_left _ _
  have hnot11 : ¬11 ∣ L := by
    intro hdiv
    have hpow : 11 ∣ 11 ^ n.factorization 11 := dvd_pow_self _ (by omega)
    exact (by decide : ¬11 ∣ 1) ((Nat.dvd_add_iff_left hpow).mpr (hdiv.trans hLsource))
  have hs11 : 11 ^ 2 ∣ n := ((honly 11).mpr rfl).2.2
  have h11mem := Nat.mem_primeFactors.mpr
    ⟨show (11 : ℕ).Prime by decide, (dvd_pow_self 11 (by decide : 2 ≠ 0)).trans hs11, hn⟩
  have hLn : L ∣ n := component_dvd hproduct h11mem (Nat.coprime_two_left.mpr hodd).symm hLsource
  have hsq : Squarefree L := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp hd
    have hpdiv : p ∣ L := (dvd_mul_right p p).trans hd
    have hp2 : p ≠ 2 := fun hz => (Nat.not_even_iff_odd.mpr hodd)
      (even_iff_two_dvd.mpr (hz ▸ hpdiv))
    have hp11 := (honly p).mp ⟨hp, hp2, (pow_two p ▸ hd).trans hLn⟩
    exact hnot11 (hp11 ▸ hpdiv)
  refine ⟨hnontrivial, hodd, ((show (61 : ℕ).Prime by decide).coprime_iff_not_dvd.mpr hnot61).symm,
    hsq, hLn, ?_⟩
  intro q hq
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hqd := Nat.dvd_of_mem_primeFactors hq
  obtain ⟨hq2, _, ho, h4u⟩ := layer_order hu hu191 hqp hqd
  have hqgt := Nat.le_of_dvd (by have := hqp.two_le; omega : 0 < q - 1) h4u
  have hno2 : q % 3 ≠ 2 := no_second_three_source hn hproduct honly (five_in_support hn hproduct ha)
    hqp (hqd.trans hLn) hq2 (by omega) (by omega)
  have hno0 : q % 3 ≠ 0 := by
    intro hz
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hqp).mp (Nat.dvd_of_mod_eq_zero hz)
    omega
  have h3 : 3 ∣ q - 1 := by omega
  have cop : Nat.Coprime 3 (4 * u) :=
    (show Nat.Coprime 3 4 by decide).mul_right
      ((Nat.coprime_primes Nat.prime_three hu).mpr (by omega))
  refine ⟨ho, ?_⟩
  simpa only [← Nat.mul_assoc, show 3 * 4 = 12 by decide] using cop.mul_dvd_of_dvd_of_dvd h3 h4u

theorem two_factors_of_composite {L : ℕ} (hL : 1 < L) (hsq : Squarefree L)
    (hn : ¬ L.Prime) : ∃ q r, q ∈ L.primeFactors ∧ r ∈ L.primeFactors ∧ q ≠ r := by
  apply Finset.one_lt_card_iff.mp
  by_contra! hcard
  obtain ⟨q, hq⟩ := Nat.nonempty_primeFactors.mpr hL
  have heq : ({q} : Finset ℕ) = L.primeFactors :=
    Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hq) (by simpa using hcard)
  have hprod := Nat.prod_primeFactors_of_squarefree hsq
  rw [← heq, Finset.prod_singleton] at hprod
  exact hn (hprod ▸ Nat.prime_of_mem_primeFactors hq)

end OMACyclotomicEleven

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R2_H2_R1_H1_R1

/-- The primitive cofactor is one prime with the full primitive order. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    n.factorization 11 % 4 = 2 → n.factorization 11 % 12 ≠ 6 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    7 ∣ n → ¬ 13 ∣ n →
    let u := n.factorization 11 / 2
    u.Prime → 191 ≤ u →
    (∃ q, q.Prime ∧ q ∣ n ∧ q ∣ 11 ^ n.factorization 11 + 1 ∧
      orderOf (11 : ZMod q) = 4*u ∧ 12*u ∣ q-1) →
    let L := (121 ^ u + 1) / 122
    L.Prime → L ∣ n → orderOf (11 : ZMod L) = 4 * u → 12 * u ∣ L - 1 →
    padicValNat 2 n ≤ A

/-- The primitive cofactor contains distinct primes of the same primitive order. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    n.factorization 11 % 4 = 2 → n.factorization 11 % 12 ≠ 6 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    7 ∣ n → ¬ 13 ∣ n →
    let u := n.factorization 11 / 2
    u.Prime → 191 ≤ u →
    (∃ q, q.Prime ∧ q ∣ n ∧ q ∣ 11 ^ n.factorization 11 + 1 ∧
      orderOf (11 : ZMod q) = 4*u ∧ 12*u ∣ q-1) →
    let L := (121 ^ u + 1) / 122
    ¬ L.Prime → Squarefree L → L ∣ n →
    (∃ p q, p ∈ L.primeFactors ∧ q ∈ L.primeFactors ∧ p ≠ q ∧
      orderOf (11 : ZMod p) = 4 * u ∧ orderOf (11 : ZMod q) = 4 * u ∧
      12 * u ∣ p - 1 ∧ 12 * u ∣ q - 1) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R2_H2_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn honly he4 he12 ha4 ha20 ha28 h7 h13 u hup hu191 hq
  have ha : n.factorization 2 % 4 = 2 := by
    rw [Nat.factorization_def n Nat.prime_two]
    exact ha4
  have he : n.factorization 11 = 2 * u := by dsimp [u]; omega
  obtain ⟨hL, _, _, hsq, hdiv, hprofile⟩ :=
    OMACyclotomicEleven.layer_profile hn.2.ne' (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
      honly ha he hup hu191
  let L := (121 ^ u + 1) / 122
  by_cases hprime : L.Prime
  · have hmem : L ∈ L.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hprime, dvd_rfl, by omega⟩
    obtain ⟨hord, hcong⟩ := hprofile L hmem
    exact (hA n hn honly he4 he12 ha4 ha20 ha28 h7 h13 hup hu191 hq
      hprime hdiv hord hcong).trans (le_max_left A B)
  · obtain ⟨p, q, hp, hq', hne⟩ := OMACyclotomicEleven.two_factors_of_composite hL hsq hprime
    obtain ⟨hpo, hpc⟩ := hprofile p hp
    obtain ⟨hqo, hqc⟩ := hprofile q hq'
    exact (hB n hn honly he4 he12 ha4 ha20 ha28 h7 h13 hup hu191 hq
      hprime hsq hdiv ⟨p, q, hp, hq', hne, hpo, hqo, hpc, hqc⟩).trans (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R2_H2_R1_H1_R1
