import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R1_H3_R1_H2_R1
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp

/-!
Reduction AgohGiuga.agoh_giuga.variants.giuga.R1.H3.R1.H2.R1.H2.R1
of step AgohGiuga.agoh_giuga.variants.giuga.R1.H3.R1.H2.R1.H2.
-/

namespace OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R1_H3_R1_H2_R1_H2_R1

open scoped BigOperators

private theorem L_pos_and_even {n : ℕ} (hn : 1 < n) (ho : Odd n) :
    let L := n.primeFactors.lcm (fun r => r - 1)
    0 < L ∧ 2 ∣ L := by
  dsimp only
  set L := n.primeFactors.lcm (fun r => r - 1)
  obtain ⟨r, hr⟩ := Nat.nonempty_primeFactors.mpr hn
  have hrp := Nat.prime_of_mem_primeFactors hr
  have hrd := Nat.dvd_of_mem_primeFactors hr
  have hr2 : r ≠ 2 := by
    intro h; subst h
    obtain ⟨k, hk⟩ := ho
    obtain ⟨j, hj⟩ := hrd
    omega
  have hro : Odd r := hrp.odd_of_ne_two hr2
  have h2r : 2 ∣ r - 1 := by
    obtain ⟨k, hk⟩ := hro
    exact ⟨k, by omega⟩
  have h2L : 2 ∣ L := h2r.trans (Finset.dvd_lcm hr)
  have hL0 : L ≠ 0 := by
    intro h
    obtain ⟨s, hs, hs0⟩ := (Finset.lcm_eq_zero_iff (s := n.primeFactors) (f := fun s => s - 1)).mp h
    have hsp := (Nat.prime_of_mem_primeFactors hs).two_le
    omega
  exact ⟨Nat.pos_of_ne_zero hL0, h2L⟩

private theorem prime_pow_dvd_lcm {s : Finset ℕ} {f : ℕ → ℕ} {p k : ℕ} (hp : p.Prime)
    (h : p ^ k ∣ s.lcm f) (hk : 0 < k) : ∃ r ∈ s, p ^ k ∣ f r := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.lcm_empty] at h
    have h1 : p ^ k ≤ 1 := Nat.le_of_dvd Nat.one_pos h
    have h2 : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow hk.ne' p)
    omega
  | @insert a t ha ih =>
    rw [Finset.lcm_insert] at h
    have hdiv : p ^ k ∣ f a ∨ p ^ k ∣ t.lcm f := by
      by_cases hfa : f a = 0
      · left; simp [hfa]
      · by_cases htl : t.lcm f = 0
        · right; simp [htl]
        · have hv := Nat.Prime.pow_dvd_iff_le_factorization (k := k) hp (Nat.lcm_ne_zero hfa htl)
          have hle := hv.mp h
          rw [Nat.factorization_lcm hfa htl, Finsupp.sup_apply] at hle
          rcases le_sup_iff.mp hle with h1 | h2
          · left; exact (Nat.Prime.pow_dvd_iff_le_factorization (k := k) hp hfa).mpr h1
          · right; exact (Nat.Prime.pow_dvd_iff_le_factorization (k := k) hp htl).mpr h2
    rcases hdiv with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a t, h1⟩
    · obtain ⟨r, hr, hdr⟩ := ih h2
      exact ⟨r, Finset.mem_insert_of_mem hr, hdr⟩

private theorem four_dvd_L_iff {n : ℕ} :
    (4 ∣ n.primeFactors.lcm (fun r => r - 1)) ↔ ∃ r ∈ n.primeFactors, r % 4 = 1 := by
  constructor
  · intro h
    have h' : 2 ^ 2 ∣ n.primeFactors.lcm (fun r => r - 1) := by norm_num; exact h
    obtain ⟨r, hr, hdr⟩ := prime_pow_dvd_lcm Nat.prime_two h' (by decide)
    refine ⟨r, hr, ?_⟩
    have hr2 := (Nat.prime_of_mem_primeFactors hr).two_le
    norm_num at hdr
    omega
  · rintro ⟨r, hr, hmod⟩
    have hdr : 4 ∣ r - 1 := by omega
    exact hdr.trans (Finset.dvd_lcm hr)

private theorem coprime_L_of_korselt {n : ℕ} (hn : 1 < n)
    (hK : ∀ r ∈ n.primeFactors, (r - 1) ∣ n - 1) :
    let L := n.primeFactors.lcm (fun r => r - 1)
    L ∣ n - 1 ∧ n.Coprime L := by
  dsimp only
  set L := n.primeFactors.lcm (fun r => r - 1)
  have hLdvd : L ∣ n - 1 := Finset.lcm_dvd hK
  have hcop : n.Coprime L := by
    refine Nat.coprime_of_dvd' fun p hp hpn hpL => ?_
    have hpn1 : p ∣ n - 1 := hpL.trans hLdvd
    have h1 : p ∣ 1 := by
      have := Nat.dvd_sub hpn hpn1
      rwa [Nat.sub_sub_self (by omega)] at this
    exact (hp.not_dvd_one h1).elim
  exact ⟨hLdvd, hcop⟩

private theorem normality_of_coprime_L {n : ℕ}
    (hnL : n.Coprime (n.primeFactors.lcm (fun r => r - 1))) :
    ∀ r ∈ n.primeFactors, ∀ s ∈ n.primeFactors, ¬ (r ∣ s - 1) := by
  intro r hr s hs hdvd
  have hrn : r ∣ n := Nat.dvd_of_mem_primeFactors hr
  have hrL : r ∣ n.primeFactors.lcm (fun t => t - 1) := hdvd.trans (Finset.dvd_lcm hs)
  have hr1 : r ∣ 1 := hnL.gcd_eq_one ▸ Nat.dvd_gcd hrn hrL
  exact (Nat.prime_of_mem_primeFactors hr).not_dvd_one hr1

private theorem card_le_half_L_divisors {n : ℕ} (hn : 1 < n) (ho : Odd n) :
    let L := n.primeFactors.lcm (fun r => r - 1)
    n.primeFactors.card ≤ (L / 2).divisors.card := by
  dsimp only
  set L := n.primeFactors.lcm (fun r => r - 1)
  obtain ⟨hL0, h2L⟩ := L_pos_and_even hn ho
  have hL2pos : 0 < L / 2 := by
    obtain ⟨t, ht⟩ := h2L
    omega
  refine Finset.card_le_card_of_injOn (fun r => (r - 1) / 2) ?_ ?_
  · intro r hr
    rw [Finset.mem_coe, Nat.mem_divisors]
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hrd := Nat.dvd_of_mem_primeFactors hr
    have hr2 : r ≠ 2 := by
      intro h; subst h
      obtain ⟨k, hk⟩ := ho
      obtain ⟨j, hj⟩ := hrd
      omega
    have hro := hrp.odd_of_ne_two hr2
    have hrL : r - 1 ∣ L := Finset.dvd_lcm hr
    have hdvd : (r - 1) / 2 ∣ L / 2 := by
      obtain ⟨u, hu⟩ := hrL
      refine ⟨u, ?_⟩
      obtain ⟨k, hk⟩ := hro
      obtain ⟨t, ht⟩ := h2L
      have h1 : (r - 1) / 2 = k := by omega
      have h2 : L / 2 = t := by omega
      rw [h1, h2]
      have h3 : r - 1 = 2 * k := by omega
      nlinarith only [hu, h3, ht]
    exact ⟨hdvd, hL2pos.ne'⟩
  · intro r1 hr1 r2 hr2 heq
    rw [Finset.mem_coe] at hr1 hr2
    dsimp only at heq
    have h1o : Odd r1 := (Nat.prime_of_mem_primeFactors hr1).odd_of_ne_two (by
      intro h; subst h; obtain ⟨k, hk⟩ := ho; obtain ⟨j, hj⟩ := Nat.dvd_of_mem_primeFactors hr1; omega)
    have h2o : Odd r2 := (Nat.prime_of_mem_primeFactors hr2).odd_of_ne_two (by
      intro h; subst h; obtain ⟨k, hk⟩ := ho; obtain ⟨j, hj⟩ := Nat.dvd_of_mem_primeFactors hr2; omega)
    obtain ⟨k1, hk1⟩ := h1o
    obtain ⟨k2, hk2⟩ := h2o
    omega

private theorem card_mod_two_of_giuga {n k : ℕ} (ho : Odd n)
    (hs : ∑ r ∈ n.primeFactors, n / r = n * k + 1) :
    n.primeFactors.card % 2 = (k + 1) % 2 := by
  have hn : n % 2 = 1 := Nat.odd_iff.mp ho
  have hterm (r : ℕ) (hr : r ∈ n.primeFactors) : ((n / r : ℕ) : ZMod 2) = 1 := by
    have hd := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hr)
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff']
    have hnd : ¬ 2 ∣ n := by omega
    have hrd : ¬ 2 ∣ n / r := fun h => hnd (h.trans hd)
    omega
  have hc := congrArg (fun x : ℕ => (x : ZMod 2)) hs
  push_cast at hc
  have hsum : ∑ r ∈ n.primeFactors, ((n / r : ℕ) : ZMod 2) =
      ∑ _r ∈ n.primeFactors, (1 : ZMod 2) := Finset.sum_congr rfl hterm
  rw [hsum, Finset.sum_const, nsmul_one] at hc
  have hn' : (n : ZMod 2) = 1 := by
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff']
    exact hn
  rw [hn', one_mul] at hc
  have hcast : ((n.primeFactors.card : ℕ) : ZMod 2) = ((k + 1 : ℕ) : ZMod 2) := by
    push_cast; exact hc
  exact (ZMod.natCast_eq_natCast_iff' _ _ 2).mp hcast

private theorem odd_card_of_three_dvd {n k : ℕ} (hn : 1 < n) (hf : Squarefree n)
    (h3 : 3 ∣ n) (hall : ∀ r ∈ n.primeFactors, r = 3 ∨ r % 3 = 2)
    (hs : ∑ r ∈ n.primeFactors, n / r = n * k + 1) :
    Odd n.primeFactors.card := by
  have h3mem : 3 ∈ n.primeFactors := (Nat.mem_primeFactors_of_ne_zero (by omega)).mpr ⟨by decide, h3⟩
  have hsplit := Finset.add_sum_erase n.primeFactors (fun r => n / r) h3mem
  have hzero : ∀ r ∈ n.primeFactors.erase 3, 3 ∣ n / r := by
    intro r hr
    have hne : r ≠ 3 := (Finset.mem_erase.mp hr).1
    have hrm : r ∈ n.primeFactors := Finset.mem_of_mem_erase hr
    have hrp := Nat.prime_of_mem_primeFactors hrm
    have hcop : Nat.Coprime 3 r := (Nat.prime_three.coprime_iff_not_dvd).mpr fun hd =>
      hne (by rcases hrp.eq_one_or_self_of_dvd 3 hd with h1 | h2 <;> omega)
    have hmul : r * (n / r) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hrm)
    exact hcop.dvd_of_dvd_mul_left (hmul.symm ▸ h3)
  have hsum0 : (∑ r ∈ n.primeFactors.erase 3, ((n / r : ℕ) : ZMod 3)) = 0 := by
    refine Finset.sum_eq_zero fun r hr => ?_
    exact (ZMod.natCast_eq_zero_iff (n / r) 3).mpr (hzero r hr)
  have hc := congrArg (fun x : ℕ => (x : ZMod 3)) (hsplit.trans hs)
  push_cast at hc
  rw [hsum0, add_zero] at hc
  have hn0 : (n : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff n 3).mpr h3
  rw [hn0, zero_mul, zero_add] at hc
  have hprod : ∏ r ∈ n.primeFactors.erase 3, r = n / 3 := by
    have h1 := Nat.prod_primeFactors_of_squarefree hf
    have h2 := Finset.mul_prod_erase n.primeFactors id h3mem
    dsimp only [id] at h2
    rw [h1] at h2
    omega
  have hprodZ : ((n / 3 : ℕ) : ZMod 3) = (-1 : ZMod 3) ^ (n.primeFactors.erase 3).card := by
    rw [← hprod, Nat.cast_prod]
    have hcongr : ∏ r ∈ n.primeFactors.erase 3, (r : ZMod 3) =
        ∏ _r ∈ n.primeFactors.erase 3, (-1 : ZMod 3) := by
      refine Finset.prod_congr rfl fun r hr => ?_
      have hne : r ≠ 3 := (Finset.mem_erase.mp hr).1
      have hr2 : r % 3 = 2 := (hall r (Finset.mem_of_mem_erase hr)).resolve_left hne
      have : (r : ZMod 3) = (2 : ℕ) := (ZMod.natCast_eq_natCast_iff' r 2 3).mpr hr2
      rw [this]; decide
    rw [hcongr, Finset.prod_const]
  rw [hprodZ] at hc
  have heven : Even (n.primeFactors.erase 3).card := by
    rcases Nat.even_or_odd (n.primeFactors.erase 3).card with he | ho
    · exact he
    · exfalso
      rw [ho.neg_one_pow] at hc
      exact absurd hc (by decide)
  have hcard : (n.primeFactors.erase 3).card + 1 = n.primeFactors.card :=
    Finset.card_erase_add_one h3mem
  obtain ⟨t, ht⟩ := heven
  exact ⟨t, by omega⟩

private theorem mod_four_of_all_three {n k : ℕ} (hf : Squarefree n)
    (hall : ∀ r ∈ n.primeFactors, r % 4 = 3)
    (hpar : n.primeFactors.card % 2 = (k + 1) % 2)
    (hs : ∑ r ∈ n.primeFactors, n / r = n * k + 1) :
    (Even k → n % 4 = 3) ∧ n.primeFactors.card % 4 = (k + 1) % 4 := by
  have hprod : ∏ r ∈ n.primeFactors, (r : ZMod 4) = (n : ZMod 4) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hf]
  have hneg : ∏ r ∈ n.primeFactors, (r : ZMod 4) = (-1 : ZMod 4) ^ n.primeFactors.card := by
    have hcongr : ∏ r ∈ n.primeFactors, (r : ZMod 4) = ∏ _r ∈ n.primeFactors, (-1 : ZMod 4) := by
      refine Finset.prod_congr rfl fun r hr => ?_
      have h3 : (r : ZMod 4) = (3 : ℕ) := (ZMod.natCast_eq_natCast_iff' r 3 4).mpr (hall r hr)
      rw [h3]; decide
    rw [hcongr, Finset.prod_const]
  have hnZ : (n : ZMod 4) = (-1 : ZMod 4) ^ n.primeFactors.card := by rw [← hprod, hneg]
  have hterm : ∀ r ∈ n.primeFactors, ((n / r : ℕ) : ZMod 4) = -(n : ZMod 4) := by
    intro r hr
    have hd := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hr)
    have hcast := congrArg (fun x : ℕ => (x : ZMod 4)) hd
    push_cast at hcast
    have hrZ : (r : ZMod 4) = -1 := by
      have h3 : (r : ZMod 4) = (3 : ℕ) := (ZMod.natCast_eq_natCast_iff' r 3 4).mpr (hall r hr)
      rw [h3]; decide
    rw [hrZ, neg_one_mul] at hcast
    have := congrArg (fun x : ZMod 4 => -x) hcast
    simpa using this
  have hc := congrArg (fun x : ℕ => (x : ZMod 4)) hs
  push_cast at hc
  have hsum : ∑ r ∈ n.primeFactors, ((n / r : ℕ) : ZMod 4) =
      (n.primeFactors.card : ZMod 4) * (-(n : ZMod 4)) := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  rw [hsum] at hc
  rcases Nat.even_or_odd k with hkE | hkO
  · have hwO : Odd n.primeFactors.card := by
      obtain ⟨t, ht⟩ := hkE
      exact ⟨n.primeFactors.card / 2, by omega⟩
    rw [hwO.neg_one_pow] at hnZ
    have hn4 : n % 4 = 3 := by
      have : (n : ZMod 4) = (3 : ℕ) := by rw [hnZ]; decide
      exact (ZMod.natCast_eq_natCast_iff' n 3 4).mp this
    rw [hnZ] at hc
    have hc' : (n.primeFactors.card : ZMod 4) = -(k : ZMod 4) + 1 := by
      simpa using hc
    have hmod : (n.primeFactors.card : ZMod 4) = ((k + 1 : ℕ) : ZMod 4) := by
      obtain ⟨t, ht⟩ := hkE
      rw [hc', ht]
      push_cast
      have h4 : (4 : ZMod 4) = 0 := by decide
      have : -(t + t : ZMod 4) + 1 = (t + t : ZMod 4) + 1 := by
        have hdiff : ((t + t : ZMod 4) + 1) - (-(t + t : ZMod 4) + 1) = (4 : ZMod 4) * (t : ZMod 4) := by ring
        rw [h4, zero_mul] at hdiff
        exact (sub_eq_zero.mp hdiff).symm
      exact this
    exact ⟨fun _ => hn4, (ZMod.natCast_eq_natCast_iff' _ _ 4).mp hmod⟩
  · have hwE : Even n.primeFactors.card := by
      obtain ⟨t, ht⟩ := hkO
      exact ⟨n.primeFactors.card / 2, by omega⟩
    rw [hwE.neg_one_pow] at hnZ
    rw [hnZ] at hc
    have hc' : -(n.primeFactors.card : ZMod 4) = (k : ZMod 4) + 1 := by
      simpa using hc
    have hmod : (n.primeFactors.card : ZMod 4) = ((k + 1 : ℕ) : ZMod 4) := by
      obtain ⟨t, ht⟩ := hwE
      have hneg_eq : -(n.primeFactors.card : ZMod 4) = (n.primeFactors.card : ZMod 4) := by
        rw [ht]; push_cast
        have h4 : (4 : ZMod 4) = 0 := by decide
        have hdiff : (t + t : ZMod 4) - -(t + t : ZMod 4) = (4 : ZMod 4) * (t : ZMod 4) := by ring
        rw [h4, zero_mul] at hdiff
        exact (sub_eq_zero.mp hdiff).symm
      rw [← hneg_eq, hc']; push_cast; rfl
    refine ⟨fun hkE => absurd hkE (Nat.not_even_iff_odd.mpr hkO), ?_⟩
    exact (ZMod.natCast_eq_natCast_iff' _ _ 4).mp hmod

private theorem sum_toFinset_le_map_sum (f : ℕ → ℕ) :
    ∀ L : List ℕ, ∑ r ∈ L.toFinset, f r ≤ (L.map f).sum
  | [] => by simp
  | a :: t => by
    simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases ha : a ∈ t.toFinset
    · rw [Finset.insert_eq_of_mem ha]
      exact (sum_toFinset_le_map_sum f t).trans (Nat.le_add_left _ _)
    · rw [Finset.sum_insert ha]
      exact Nat.add_le_add_left (sum_toFinset_le_map_sum f t) _

private theorem ceil_div_mul_ge {n r : ℕ} (hr : 0 < r) : n ≤ ((n + r - 1) / r) * r := by
  have h := Nat.lt_div_mul_add (a := n + r - 1) hr
  omega

private theorem prime_div_check {r : ℕ} (hr : r.Prime) (ds : List ℕ)
    (hds : ∀ d ∈ ds, 2 ≤ d) :
    ds.all (fun d => r == d || r % d != 0) = true := by
  rw [List.all_eq_true]
  intro d hd
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
  by_cases hrd : r = d
  · left; exact hrd
  · right
    intro hmod
    have hdiv : d ∣ r := Nat.dvd_of_mod_eq_zero hmod
    rcases hr.eq_one_or_self_of_dvd d hdiv with h1 | h2
    · have := hds d hd; omega
    · exact hrd h2.symm

private theorem harmonic_sum_gt_k {n k : ℕ} (hn : 0 < n)
    (hs : ∑ r ∈ n.primeFactors, n / r = n * k + 1) :
    (k : ℚ) < ∑ r ∈ n.primeFactors, (1 : ℚ) / r := by
  have hnQ : (0 : ℚ) < (n : ℕ) := by exact_mod_cast hn
  have hsumQ : (∑ r ∈ n.primeFactors, (1 : ℚ) / r) =
      ((n * k + 1 : ℕ) : ℚ) / (n : ℕ) := by
    have hcast : ((∑ r ∈ n.primeFactors, n / r : ℕ) : ℚ) =
        ((n * k + 1 : ℕ) : ℚ) := by exact_mod_cast hs
    rw [← hcast, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hr).ne_zero
    have hd := Nat.dvd_of_mem_primeFactors hr
    have hmul : ((n / r : ℕ) : ℚ) * r = (n : ℕ) := by exact_mod_cast Nat.div_mul_cancel hd
    field_simp [hnQ.ne', hr0]
    linarith
  rw [hsumQ, lt_div_iff₀ hnQ]
  push_cast
  linarith

private theorem card_ge_of_cutoff {n k B T2 : ℕ} {L : List ℕ}
    (hsum : (k : ℚ) < ∑ r ∈ n.primeFactors, (1 : ℚ) / r)
    (hcov : ∀ r ∈ n.primeFactors, r ≤ B → r ∈ L)
    (hT2 : (L.map (fun r => (100000 * (B + 1 - r) + r - 1) / r)).sum ≤ T2) :
    100000 * (B + 1) * k < 100000 * n.primeFactors.card + T2 := by
  set S1 := n.primeFactors.filter (· ≤ B)
  set S2 := n.primeFactors.filter (fun r => ¬ r ≤ B)
  have hB1 : (0 : ℚ) < (B + 1 : ℕ) := by positivity
  have hmul : ((B + 1 : ℕ) : ℚ) * k <
      ∑ r ∈ n.primeFactors, ((B + 1 : ℕ) : ℚ) / r := by
    have h1 := mul_lt_mul_of_pos_left hsum hB1
    simp only [Finset.mul_sum, mul_one_div] at h1
    exact h1
  have hsplit : ∑ r ∈ n.primeFactors, ((B + 1 : ℕ) : ℚ) / r =
      (∑ r ∈ S1, ((B + 1 : ℕ) : ℚ) / r) + ∑ r ∈ S2, ((B + 1 : ℕ) : ℚ) / r :=
    (Finset.sum_filter_add_sum_filter_not n.primeFactors (· ≤ B) _).symm
  have hS2 : ∑ r ∈ S2, ((B + 1 : ℕ) : ℚ) / r ≤ S2.card := by
    calc ∑ r ∈ S2, ((B + 1 : ℕ) : ℚ) / r
        ≤ ∑ _r ∈ S2, (1 : ℚ) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hr' := Finset.mem_filter.mp hr
          have hrpos : 0 < r := (Nat.prime_of_mem_primeFactors hr'.1).pos
          rw [div_le_one (by exact_mod_cast hrpos)]
          exact_mod_cast (show B + 1 ≤ r by omega)
      _ = S2.card := by simp
  have hS1_sub : S1 ⊆ L.toFinset := by
    intro r hr
    have hr' := Finset.mem_filter.mp hr
    exact List.mem_toFinset.mpr (hcov r hr'.1 hr'.2)
  have hS1 : ∑ r ∈ S1, ((B + 1 : ℕ) : ℚ) / r ≤ S1.card + (T2 : ℚ) / 100000 := by
    have hrew : ∑ r ∈ S1, ((B + 1 : ℕ) : ℚ) / r =
        (S1.card : ℚ) + ∑ r ∈ S1, ((B + 1 - r : ℕ) : ℚ) / r := by
      have : ∀ r ∈ S1, ((B + 1 : ℕ) : ℚ) / r = 1 + ((B + 1 - r : ℕ) : ℚ) / r := by
        intro r hr
        have hr' := Finset.mem_filter.mp hr
        have hrpos : (0 : ℚ) < r := by exact_mod_cast (Nat.prime_of_mem_primeFactors hr'.1).pos
        have hsub : ((B + 1 - r : ℕ) : ℚ) = ((B + 1 : ℕ) : ℚ) - r := by
          rw [Nat.cast_sub (by omega)]
        rw [hsub]
        field_simp [hrpos.ne']
        ring
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]
      simp
    rw [hrew]
    have htail : ∑ r ∈ S1, ((B + 1 - r : ℕ) : ℚ) / r ≤ (T2 : ℚ) / 100000 := by
      calc ∑ r ∈ S1, ((B + 1 - r : ℕ) : ℚ) / r
          ≤ ∑ r ∈ S1, (((100000 * (B + 1 - r) + r - 1) / r : ℕ) : ℚ) / 100000 := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hr' := Finset.mem_filter.mp hr
            have hrpos : 0 < r := (Nat.prime_of_mem_primeFactors hr'.1).pos
            rw [div_le_div_iff₀ (by exact_mod_cast hrpos) (by norm_num : (0 : ℚ) < 100000)]
            have hc := ceil_div_mul_ge (n := 100000 * (B + 1 - r)) hrpos
            have hcQ : (100000 : ℚ) * ((B + 1 - r : ℕ) : ℚ) ≤
                (((100000 * (B + 1 - r) + r - 1) / r : ℕ) : ℚ) * r := by exact_mod_cast hc
            linarith
        _ ≤ ∑ r ∈ L.toFinset, (((100000 * (B + 1 - r) + r - 1) / r : ℕ) : ℚ) / 100000 := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hS1_sub fun r _ _ => by positivity
        _ = ((∑ r ∈ L.toFinset, (100000 * (B + 1 - r) + r - 1) / r : ℕ) : ℚ) / 100000 := by
            rw [← Finset.sum_div, Nat.cast_sum]
        _ ≤ (T2 : ℚ) / 100000 := by
            refine div_le_div_of_nonneg_right ?_ (by norm_num)
            exact_mod_cast (sum_toFinset_le_map_sum
              (fun r => (100000 * (B + 1 - r) + r - 1) / r) L).trans hT2
    linarith
  have hcard : S1.card + S2.card = n.primeFactors.card :=
    Finset.card_filter_add_card_filter_not (s := n.primeFactors) (p := (· ≤ B))
  have hcardQ : (S1.card : ℚ) + S2.card = n.primeFactors.card := by exact_mod_cast hcard
  have hfinalQ : ((B + 1 : ℕ) : ℚ) * k < (n.primeFactors.card : ℚ) + (T2 : ℚ) / 100000 := by
    linarith
  have hfinalQ2 : (100000 * (B + 1) * k : ℚ) < (100000 * n.primeFactors.card + T2 : ℚ) := by
    push_cast at hfinalQ ⊢
    linarith
  exact_mod_cast hfinalQ2

private theorem omega_bound_3_or_mod3eq2 {n k : ℕ} (ho : Odd n)
    (hall : ∀ r ∈ n.primeFactors, r = 3 ∨ r % 3 = 2)
    (hsum : (k : ℚ) < ∑ r ∈ n.primeFactors, (1 : ℚ) / r) :
    100000 * 1001 * k < 100000 * n.primeFactors.card + 99965122 := by
  let L : List ℕ := [3, 5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293, 311, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 449, 461, 467, 479, 491, 503, 509, 521, 557, 563, 569, 587, 593, 599, 617, 641, 647, 653, 659, 677, 683, 701, 719, 743, 761, 773, 797, 809, 821, 827, 839, 857, 863, 881, 887, 911, 929, 941, 947, 953, 971, 977, 983]
  let ds : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]
  have hcovB : (List.range 21).all (fun a => (List.range 50).all (fun b =>
      let r := 50 * a + b
      if r ≤ 1000 && (r == 3 || (5 ≤ r && r % 3 == 2)) && ds.all (fun d => r == d || r % d != 0)
      then L.any (· == r) else true)) = true := by decide
  have hT2 : (L.map (fun r => (100000 * (1000 + 1 - r) + r - 1) / r)).sum ≤ 99965122 := by decide
  have hcov : ∀ r ∈ n.primeFactors, r ≤ 1000 → r ∈ L := by
    intro r hr hr1000
    have hrp := Nat.prime_of_mem_primeFactors hr
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hcovB (r / 50) (List.mem_range.mpr (by omega)))
      (r % 50) (List.mem_range.mpr (by omega))
    have hr_eq : 50 * (r / 50) + r % 50 = r := Nat.div_add_mod r 50
    dsimp only at h1
    rw [hr_eq] at h1
    have h2 : ds.all (fun d => r == d || r % d != 0) = true :=
      prime_div_check hrp ds (by intro d hd; simp [ds] at hd; omega)
    have hcond : (r == 3 || (5 ≤ r && r % 3 == 2)) = true := by
      rcases hall r hr with rfl | hr3
      · decide
      · have hr2 := hrp.two_le
        have hne2 : r ≠ 2 := by
          intro h; subst h
          have h2d : 2 ∣ n := Nat.dvd_of_mem_primeFactors hr
          obtain ⟨a, ha⟩ := ho; obtain ⟨b, hb⟩ := h2d; omega
        have hr5 : 5 ≤ r := by omega
        simp [hr5, hr3]
    have h3 : (r ≤ 1000 && (r == 3 || (5 ≤ r && r % 3 == 2)) &&
        ds.all (fun d => r == d || r % d != 0)) = true := by
      simp [hr1000, hcond, h2]
    rw [h3] at h1
    simp only [↓reduceIte, List.any_eq_true, beq_iff_eq] at h1
    obtain ⟨x, hx, rfl⟩ := h1
    exact hx
  exact card_ge_of_cutoff (B := 1000) (T2 := 99965122) hsum hcov hT2

private theorem omega_bound_3_or_mod12eq11 {n k : ℕ}
    (hall : ∀ r ∈ n.primeFactors, r = 3 ∨ r % 12 = 11)
    (hsum : (k : ℚ) < ∑ r ∈ n.primeFactors, (1 : ℚ) / r) :
    100000 * 1001 * k < 100000 * n.primeFactors.card + 58788778 := by
  let L : List ℕ := [3, 11, 23, 47, 59, 71, 83, 107, 131, 167, 179, 191, 227, 239, 251, 263, 311, 347, 359, 383, 419, 431, 443, 467, 479, 491, 503, 563, 587, 599, 647, 659, 683, 719, 743, 827, 839, 863, 887, 911, 947, 971, 983]
  let ds : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]
  have hcovB : (List.range 21).all (fun a => (List.range 50).all (fun b =>
      let r := 50 * a + b
      if r ≤ 1000 && (r == 3 || (11 ≤ r && r % 12 == 11)) && ds.all (fun d => r == d || r % d != 0)
      then L.any (· == r) else true)) = true := by decide
  have hT2 : (L.map (fun r => (100000 * (1000 + 1 - r) + r - 1) / r)).sum ≤ 58788778 := by decide
  have hcov : ∀ r ∈ n.primeFactors, r ≤ 1000 → r ∈ L := by
    intro r hr hr1000
    have hrp := Nat.prime_of_mem_primeFactors hr
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hcovB (r / 50) (List.mem_range.mpr (by omega)))
      (r % 50) (List.mem_range.mpr (by omega))
    have hr_eq : 50 * (r / 50) + r % 50 = r := Nat.div_add_mod r 50
    dsimp only at h1
    rw [hr_eq] at h1
    have h2 : ds.all (fun d => r == d || r % d != 0) = true :=
      prime_div_check hrp ds (by intro d hd; simp [ds] at hd; omega)
    have hcond : (r == 3 || (11 ≤ r && r % 12 == 11)) = true := by
      rcases hall r hr with rfl | hr12
      · decide
      · have hr11 : 11 ≤ r := by omega
        simp [hr11, hr12]
    have h3 : (r ≤ 1000 && (r == 3 || (11 ≤ r && r % 12 == 11)) &&
        ds.all (fun d => r == d || r % d != 0)) = true := by
      simp [hr1000, hcond, h2]
    rw [h3] at h1
    simp only [↓reduceIte, List.any_eq_true, beq_iff_eq] at h1
    obtain ⟨x, hx, rfl⟩ := h1
    exact hx
  exact card_ge_of_cutoff (B := 1000) (T2 := 58788778) hsum hcov hT2

private theorem omega_bound_not3 {n k : ℕ}
    (hge5 : ∀ r ∈ n.primeFactors, 5 ≤ r)
    (hnorm : ∀ r ∈ n.primeFactors, ∀ s ∈ n.primeFactors, ¬ (r ∣ s - 1))
    (hsum : (k : ℚ) < ∑ r ∈ n.primeFactors, (1 : ℚ) / r) :
    100000 * 501 * k < 100000 * n.primeFactors.card + 44075195 ∨
    100000 * 601 * k < 100000 * n.primeFactors.card + 53852359 := by
  by_cases h5 : 5 ∈ n.primeFactors
  · right
    let L : List ℕ := [5, 7, 13, 17, 19, 23, 29, 37, 43, 47, 53, 59, 67, 73, 79, 83, 89, 97, 103, 107, 109, 113, 127, 137, 139, 149, 157, 163, 167, 173, 179, 193, 197, 199, 223, 227, 229, 233, 239, 257, 263, 269, 277, 283, 293, 307, 313, 317, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 409, 419, 433, 439, 443, 449, 457, 463, 467, 479, 487, 499, 503, 509, 523, 547, 557, 563, 569, 577, 587, 593, 599]
    let ds : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]
    have hcovB : (List.range 13).all (fun a => (List.range 50).all (fun b =>
        let r := 50 * a + b
        if r ≤ 600 && 5 ≤ r && r % 5 != 1 && ds.all (fun d => r == d || r % d != 0)
        then L.any (· == r) else true)) = true := by decide
    have hT2 : (L.map (fun r => (100000 * (600 + 1 - r) + r - 1) / r)).sum ≤ 53852359 := by decide
    have hcov : ∀ r ∈ n.primeFactors, r ≤ 600 → r ∈ L := by
      intro r hr hr600
      have hrp := Nat.prime_of_mem_primeFactors hr
      have hr5 := hge5 r hr
      have hr5mod : r % 5 ≠ 1 := fun h1 => hnorm 5 h5 r hr (by omega)
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp hcovB (r / 50) (List.mem_range.mpr (by omega)))
        (r % 50) (List.mem_range.mpr (by omega))
      have hr_eq : 50 * (r / 50) + r % 50 = r := Nat.div_add_mod r 50
      dsimp only at h1
      rw [hr_eq] at h1
      have h2 : ds.all (fun d => r == d || r % d != 0) = true :=
        prime_div_check hrp ds (by intro d hd; simp [ds] at hd; omega)
      have h3 : (r ≤ 600 && 5 ≤ r && r % 5 != 1 && ds.all (fun d => r == d || r % d != 0)) = true := by
        simp [hr600, hr5, hr5mod, h2]
      rw [h3] at h1
      simp only [↓reduceIte, List.any_eq_true, beq_iff_eq] at h1
      obtain ⟨x, hx, rfl⟩ := h1
      exact hx
    exact card_ge_of_cutoff (B := 600) (T2 := 53852359) hsum hcov hT2
  · left
    let L : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499]
    let ds : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19]
    have hcovB : (List.range 11).all (fun a => (List.range 50).all (fun b =>
        let r := 50 * a + b
        if r ≤ 500 && 7 ≤ r && ds.all (fun d => r == d || r % d != 0)
        then L.any (· == r) else true)) = true := by decide
    have hT2 : (L.map (fun r => (100000 * (500 + 1 - r) + r - 1) / r)).sum ≤ 44075195 := by decide
    have hcov : ∀ r ∈ n.primeFactors, r ≤ 500 → r ∈ L := by
      intro r hr hr500
      have hrp := Nat.prime_of_mem_primeFactors hr
      have hr5 := hge5 r hr
      have hrne5 : r ≠ 5 := fun h => h5 (h ▸ hr)
      have hr7 : 7 ≤ r := by
        by_contra! hlt
        interval_cases r
        · exact absurd rfl hrne5
        · exact absurd hrp (by decide)
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp hcovB (r / 50) (List.mem_range.mpr (by omega)))
        (r % 50) (List.mem_range.mpr (by omega))
      have hr_eq : 50 * (r / 50) + r % 50 = r := Nat.div_add_mod r 50
      dsimp only at h1
      rw [hr_eq] at h1
      have h2 : ds.all (fun d => r == d || r % d != 0) = true :=
        prime_div_check hrp ds (by intro d hd; simp [ds] at hd; omega)
      have h3 : (r ≤ 500 && 7 ≤ r && ds.all (fun d => r == d || r % d != 0)) = true := by
        simp [hr500, hr7, h2]
      rw [h3] at h1
      simp only [↓reduceIte, List.any_eq_true, beq_iff_eq] at h1
      obtain ⟨x, hx, rfl⟩ := h1
      exact hx
    exact card_ge_of_cutoff (B := 500) (T2 := 44075195) hsum hcov hT2

private theorem omega_bound_mod4eq3 {n k : ℕ}
    (hall : ∀ r ∈ n.primeFactors, 7 ≤ r ∧ r % 4 = 3)
    (hsum : (k : ℚ) < ∑ r ∈ n.primeFactors, (1 : ℚ) / r) :
    100000 * 1001 * k < 100000 * n.primeFactors.card + 59698787 := by
  let L : List ℕ := [7, 11, 19, 23, 31, 43, 47, 59, 67, 71, 79, 83, 103, 107, 127, 131, 139, 151, 163, 167, 179, 191, 199, 211, 223, 227, 239, 251, 263, 271, 283, 307, 311, 331, 347, 359, 367, 379, 383, 419, 431, 439, 443, 463, 467, 479, 487, 491, 499, 503, 523, 547, 563, 571, 587, 599, 607, 619, 631, 643, 647, 659, 683, 691, 719, 727, 739, 743, 751, 787, 811, 823, 827, 839, 859, 863, 883, 887, 907, 911, 919, 947, 967, 971, 983, 991]
  let ds : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]
  have hcovB : (List.range 21).all (fun a => (List.range 50).all (fun b =>
      let r := 50 * a + b
      if r ≤ 1000 && 7 ≤ r && r % 4 == 3 && ds.all (fun d => r == d || r % d != 0)
      then L.any (· == r) else true)) = true := by decide
  have hT2 : (L.map (fun r => (100000 * (1000 + 1 - r) + r - 1) / r)).sum ≤ 59698787 := by decide
  have hcov : ∀ r ∈ n.primeFactors, r ≤ 1000 → r ∈ L := by
    intro r hr hr1000
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hr7 := (hall r hr).1
    have hr4 := (hall r hr).2
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hcovB (r / 50) (List.mem_range.mpr (by omega)))
      (r % 50) (List.mem_range.mpr (by omega))
    have hr_eq : 50 * (r / 50) + r % 50 = r := Nat.div_add_mod r 50
    dsimp only at h1
    rw [hr_eq] at h1
    have h2 : ds.all (fun d => r == d || r % d != 0) = true :=
      prime_div_check hrp ds (by intro d hd; simp [ds] at hd; omega)
    have h3 : (r ≤ 1000 && 7 ≤ r && r % 4 == 3 && ds.all (fun d => r == d || r % d != 0)) = true := by
      simp [hr1000, hr7, hr4, h2]
    rw [h3] at h1
    simp only [↓reduceIte, List.any_eq_true, beq_iff_eq] at h1
    obtain ⟨x, hx, rfl⟩ := h1
    exact hx
  exact card_ge_of_cutoff (B := 1000) (T2 := 59698787) hsum hcov hT2

/-- Branch 3 ∣ n and 4 ∣ L for Giuga index k >= 3 (forcing Even k, 4 <= k, and omega(n) >= 3005). -/
def H1 : Prop :=
  ∀ n : ℕ, n.Composite → Odd n → Squarefree n →
    (∀ r ∈ n.primeFactors, (r - 1) ∣ n - 1) →
    ∀ k : ℕ, 3 ≤ k → (∑ r ∈ n.primeFactors, n / r) = n * k + 1 →
    let L := n.primeFactors.lcm (fun r => r - 1)
    L ∣ n - 1 → n.Coprime L → 0 < L → 2 ∣ L →
    n.primeFactors.card % 2 = (k + 1) % 2 → n.primeFactors.card ≤ (L / 2).divisors.card →
    (∀ r ∈ n.primeFactors, ∀ s ∈ n.primeFactors, ¬ (r ∣ s - 1)) →
    3 ∣ n → 4 ∣ L → ¬ 3 ∣ L → Even k → 4 ≤ k → Odd n.primeFactors.card →
    (∀ r ∈ n.primeFactors, r = 3 ∨ r % 3 = 2) →
    (∃ r ∈ n.primeFactors, r % 4 = 1) →
    3005 ≤ n.primeFactors.card →
    False

/-- Branch 3 ∣ n and ¬ 4 ∣ L for Giuga index k >= 3 (forcing Even k, 4 <= k, and omega(n) >= 3417). -/
def H2 : Prop :=
  ∀ n : ℕ, n.Composite → Odd n → Squarefree n →
    (∀ r ∈ n.primeFactors, (r - 1) ∣ n - 1) →
    ∀ k : ℕ, 3 ≤ k → (∑ r ∈ n.primeFactors, n / r) = n * k + 1 →
    let L := n.primeFactors.lcm (fun r => r - 1)
    L ∣ n - 1 → n.Coprime L → 0 < L → 2 ∣ L →
    n.primeFactors.card % 2 = (k + 1) % 2 → n.primeFactors.card ≤ (L / 2).divisors.card →
    (∀ r ∈ n.primeFactors, ∀ s ∈ n.primeFactors, ¬ (r ∣ s - 1)) →
    3 ∣ n → ¬ 4 ∣ L → ¬ 3 ∣ L → Even k → 4 ≤ k → Odd n.primeFactors.card → Odd (L / 2) →
    (∀ r ∈ n.primeFactors, r = 3 ∨ r % 12 = 11) →
    n % 4 = 3 → n.primeFactors.card % 4 = (k + 1) % 4 → ¬ 5 ∣ n → ¬ 7 ∣ n →
    3417 ≤ n.primeFactors.card →
    False

/-- Branch ¬ 3 ∣ n and 4 ∣ L for Giuga index k >= 3, with omega(n) >= 1063. -/
def H3 : Prop :=
  ∀ n : ℕ, n.Composite → Odd n → Squarefree n →
    (∀ r ∈ n.primeFactors, (r - 1) ∣ n - 1) →
    ∀ k : ℕ, 3 ≤ k → (∑ r ∈ n.primeFactors, n / r) = n * k + 1 →
    let L := n.primeFactors.lcm (fun r => r - 1)
    L ∣ n - 1 → n.Coprime L → 0 < L → 2 ∣ L →
    n.primeFactors.card % 2 = (k + 1) % 2 → n.primeFactors.card ≤ (L / 2).divisors.card →
    (∀ r ∈ n.primeFactors, ∀ s ∈ n.primeFactors, ¬ (r ∣ s - 1)) →
    ¬ 3 ∣ n → 4 ∣ L →
    (∀ r ∈ n.primeFactors, 5 ≤ r ∧ (r % 6 = 1 ∨ r % 6 = 5)) →
    (∃ r ∈ n.primeFactors, r % 4 = 1) →
    1063 ≤ n.primeFactors.card →
    False

/-- Branch ¬ 3 ∣ n and ¬ 4 ∣ L for Giuga index k >= 3, with all r ≡ 3 (mod 4) and omega(n) >= 2407. -/
def H4 : Prop :=
  ∀ n : ℕ, n.Composite → Odd n → Squarefree n →
    (∀ r ∈ n.primeFactors, (r - 1) ∣ n - 1) →
    ∀ k : ℕ, 3 ≤ k → (∑ r ∈ n.primeFactors, n / r) = n * k + 1 →
    let L := n.primeFactors.lcm (fun r => r - 1)
    L ∣ n - 1 → n.Coprime L → 0 < L → 2 ∣ L →
    n.primeFactors.card % 2 = (k + 1) % 2 → n.primeFactors.card ≤ (L / 2).divisors.card →
    (∀ r ∈ n.primeFactors, ∀ s ∈ n.primeFactors, ¬ (r ∣ s - 1)) →
    ¬ 3 ∣ n → ¬ 4 ∣ L → Odd (L / 2) →
    (∀ r ∈ n.primeFactors, 7 ≤ r ∧ r % 4 = 3) →
    n.primeFactors.card % 4 = (k + 1) % 4 → ¬ 5 ∣ n →
    2407 ≤ n.primeFactors.card →
    False

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4
  unfold OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R1_H3_R1_H2_R1.H2
  intro n hc ho hf hK k hk3 hsum
  have hn1 : 1 < n := hc.1
  have hn0 : 0 < n := by omega
  set L := n.primeFactors.lcm (fun r => r - 1)
  obtain ⟨hL0, h2L⟩ := L_pos_and_even hn1 ho
  obtain ⟨hLdvd, hnL⟩ := coprime_L_of_korselt hn1 hK
  have hnorm : ∀ r ∈ n.primeFactors, ∀ s ∈ n.primeFactors, ¬ (r ∣ s - 1) :=
    normality_of_coprime_L hnL
  have hLdiv : n.primeFactors.card ≤ (L / 2).divisors.card := card_le_half_L_divisors hn1 ho
  have hpar : n.primeFactors.card % 2 = (k + 1) % 2 := card_mod_two_of_giuga ho hsum
  have hharm : (k : ℚ) < ∑ r ∈ n.primeFactors, (1 : ℚ) / r := harmonic_sum_gt_k hn0 hsum
  have hodd_r : ∀ r ∈ n.primeFactors, Odd r := by
    intro r hr
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hrd := Nat.dvd_of_mem_primeFactors hr
    refine hrp.odd_of_ne_two ?_
    intro h; subst h; obtain ⟨a, ha⟩ := ho; obtain ⟨b, hb⟩ := hrd; omega
  by_cases h3n : 3 ∣ n
  · have h3mem : 3 ∈ n.primeFactors := (Nat.mem_primeFactors_of_ne_zero hn0.ne').mpr ⟨by decide, h3n⟩
    have hnot3L : ¬ 3 ∣ L := fun h =>
      Nat.prime_three.not_dvd_one (hnL.gcd_eq_one ▸ Nat.dvd_gcd h3n h)
    have hall3 : ∀ r ∈ n.primeFactors, r = 3 ∨ r % 3 = 2 := by
      intro r hr
      by_cases hr3 : r = 3
      · left; exact hr3
      · right
        have hrp := Nat.prime_of_mem_primeFactors hr
        have hnot0 : r % 3 ≠ 0 := by
          intro h0
          rcases hrp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
        have hnot1 : r % 3 ≠ 1 := fun h1 => hnorm 3 h3mem r hr (by omega)
        omega
    have hodd : Odd n.primeFactors.card := odd_card_of_three_dvd hn1 hf h3n hall3 hsum
    have hkEven : Even k := by
      obtain ⟨t, ht⟩ := hodd
      exact ⟨k / 2, by omega⟩
    have hk4 : 4 ≤ k := by
      obtain ⟨t, ht⟩ := hkEven
      omega
    by_cases h4L : 4 ∣ L
    · have hbd := omega_bound_3_or_mod3eq2 ho hall3 hharm
      have hcard : 3005 ≤ n.primeFactors.card := by omega
      exact h1 n hc ho hf hK k hk3 hsum hLdvd hnL hL0 h2L hpar hLdiv hnorm h3n h4L hnot3L
        hkEven hk4 hodd hall3 (four_dvd_L_iff.mp h4L) hcard
    · have hL2odd : Odd (L / 2) := by
        obtain ⟨t, ht⟩ := h2L
        have : ¬ 2 ∣ t := fun h => h4L (by obtain ⟨u, hu⟩ := h; exact ⟨u, by omega⟩)
        exact ⟨t / 2, by omega⟩
      have hall4 : ∀ r ∈ n.primeFactors, r % 4 = 3 := by
        intro r hr
        have hnot1 : r % 4 ≠ 1 := fun h1 => h4L (four_dvd_L_iff.mpr ⟨r, hr, h1⟩)
        have hro := Nat.odd_iff.mp (hodd_r r hr)
        omega
      have hall12 : ∀ r ∈ n.primeFactors, r = 3 ∨ r % 12 = 11 := by
        intro r hr
        have h4 := hall4 r hr
        rcases hall3 r hr with rfl | h3
        · left; rfl
        · right; omega
      obtain ⟨hn4_of_even, hcard4⟩ := mod_four_of_all_three hf hall4 hpar hsum
      have hn4 : n % 4 = 3 := hn4_of_even hkEven
      have hnot5 : ¬ 5 ∣ n := fun h5 => by
        have := hall4 5 ((Nat.mem_primeFactors_of_ne_zero hn0.ne').mpr ⟨by decide, h5⟩)
        omega
      have hnot7 : ¬ 7 ∣ n := fun h7 => by
        have := hall12 7 ((Nat.mem_primeFactors_of_ne_zero hn0.ne').mpr ⟨by decide, h7⟩)
        omega
      have hbd := omega_bound_3_or_mod12eq11 hall12 hharm
      have hcard : 3417 ≤ n.primeFactors.card := by omega
      exact h2 n hc ho hf hK k hk3 hsum hLdvd hnL hL0 h2L hpar hLdiv hnorm h3n h4L hnot3L
        hkEven hk4 hodd hL2odd hall12 hn4 hcard4 hnot5 hnot7 hcard
  · have hge5_mod6 : ∀ r ∈ n.primeFactors, 5 ≤ r ∧ (r % 6 = 1 ∨ r % 6 = 5) := by
      intro r hr
      have hrp := Nat.prime_of_mem_primeFactors hr
      have hrd := Nat.dvd_of_mem_primeFactors hr
      have hro := Nat.odd_iff.mp (hodd_r r hr)
      have hr3 : r ≠ 3 := fun h => h3n (h ▸ hrd)
      have hr2 := hrp.two_le
      have hrm3 : r % 3 ≠ 0 := fun h => h3n ((Nat.dvd_of_mod_eq_zero h).trans hrd)
      omega
    have hge5 : ∀ r ∈ n.primeFactors, 5 ≤ r := fun r hr => (hge5_mod6 r hr).1
    by_cases h4L : 4 ∣ L
    · have hbd := omega_bound_not3 hge5 hnorm hharm
      have hcard : 1063 ≤ n.primeFactors.card := by
        rcases hbd with h | h <;> omega
      exact h3 n hc ho hf hK k hk3 hsum hLdvd hnL hL0 h2L hpar hLdiv hnorm h3n h4L hge5_mod6
        (four_dvd_L_iff.mp h4L) hcard
    · have hL2odd : Odd (L / 2) := by
        obtain ⟨t, ht⟩ := h2L
        have : ¬ 2 ∣ t := fun h => h4L (by obtain ⟨u, hu⟩ := h; exact ⟨u, by omega⟩)
        exact ⟨t / 2, by omega⟩
      have hall4 : ∀ r ∈ n.primeFactors, r % 4 = 3 := by
        intro r hr
        have hnot1 : r % 4 ≠ 1 := fun h1 => h4L (four_dvd_L_iff.mpr ⟨r, hr, h1⟩)
        have hro := Nat.odd_iff.mp (hodd_r r hr)
        omega
      have hall7_4 : ∀ r ∈ n.primeFactors, 7 ≤ r ∧ r % 4 = 3 := by
        intro r hr
        have h5 := hge5 r hr
        have h4 := hall4 r hr
        exact ⟨by omega, h4⟩
      obtain ⟨_, hcard4⟩ := mod_four_of_all_three hf hall4 hpar hsum
      have hnot5 : ¬ 5 ∣ n := fun h5 => by
        have := hall4 5 ((Nat.mem_primeFactors_of_ne_zero hn0.ne').mpr ⟨by decide, h5⟩)
        omega
      have hbd := omega_bound_mod4eq3 hall7_4 hharm
      have hcard : 2407 ≤ n.primeFactors.card := by omega
      exact h4 n hc ho hf hK k hk3 hsum hLdvd hnL hL0 h2L hpar hLdiv hnorm h3n h4L hL2odd
        hall7_4 hcard4 hnot5 hcard

end OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R1_H3_R1_H2_R1_H2_R1
