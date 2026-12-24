import OMAReductions.R_Erdos1052_erdos_1052_R22_H2_R1
import Mathlib

/-!
# Binary budget and transfer certificate for unitary perfect numbers

Proves `OMA.R_Erdos1052_erdos_1052_R22_H2_R1.H1`: for every unitary perfect number `n`,
letting `S` be the least fixed point of simple odd prime factors of `n` reachable from
`1 + 2 ^ v_2(n)` under `q ↦ p ∣ 1 + q`, the supply product
`supply = (1 + 2 ^ a) * ∏ p ∈ S, (1 + p)` factors exactly as
`2 ^ C * (∏ p ∈ S, p) * D`, where `C = ∑ p ∈ S, v_2(1 + p)` and `D` is the contribution
of repeated odd prime factors of `n`.

From this exact factorization and `∏ p ∈ n.primeFactors, (1 + p ^ v_p(n)) = 2 * n`:
- `2 ^ a < 2 ^ C * D ≤ 2 ^ (a + 1)` with `D` odd forces `C + Nat.clog 2 D = a + 1` and
  `0 < D ≤ 1 + 2 ^ a`;
- for any common-odd-multiple exponent set `A` and odd prime set `V`, omitting `V \ S`
  (where `part (1 + q) ≤ (1 + q) / 2 < q`) reduces the projection quotient to a divisor
  of `D`;
- any two-prime collision `p ∣ 1 + 2 ^ a`, `q ∣ 1 + 2 ^ a`, `q ∣ 1 + p` forces `p ∣ D`
  if `p ∉ S`, or `q ^ 2 ∣ (1 + 2 ^ a) * (1 + p) ∣ supply` and hence `q ^ 2 ∣ D` if `p ∈ S`.
-/

namespace OMA.P_Erdos1052_erdos_1052_R22_H2_R1_H1

open Finset OMA.R_Erdos1052_erdos_1052_R22 OMA.R_Erdos1052_erdos_1052_R22_H2_R1
open scoped BigOperators

private lemma two_mem_primeFactors_of_isUnitaryPerfect {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) : 2 ∈ n.primeFactors := by
  have hpos : 0 < n := hn.2
  have hbal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := prod_eq_two_mul hn
  by_contra h2not
  have h2ndvd : ¬ 2 ∣ n := fun hd => h2not (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hpos.ne'⟩)
  have hne1 : n ≠ 1 := by
    intro h1
    rw [h1] at hbal
    simp at hbal
  have hpf_ne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  have hev : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := fun h => h2not (h ▸ hp)
    have hpo : Odd p := hpp.odd_of_ne_two hp2
    rw [add_comm, ← even_iff_two_dvd]
    exact hpo.pow.add_one
  have hdvd : 2 ^ n.primeFactors.card ∣ 2 * n := by
    rw [← hbal, ← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ hev
  have hcard_le1 : n.primeFactors.card ≤ 1 := by
    by_contra hge2
    have h4 : 2 ^ 2 ∣ 2 * n := (Nat.pow_dvd_pow 2 (by omega : 2 ≤ n.primeFactors.card)).trans hdvd
    have h2 : 2 ∣ n := by
      rcases h4 with ⟨k, hk⟩
      exact ⟨k, by omega⟩
    exact h2ndvd h2
  have hcard1 : n.primeFactors.card = 1 := by
    have := Finset.card_pos.mpr hpf_ne
    omega
  obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard1
  have hn_eq : n = p ^ n.factorization p := by
    have hself := prod_primeFactors_pow_self hpos.ne'
    rw [hp_eq, Finset.prod_singleton] at hself
    exact hself.symm
  rw [hp_eq, Finset.prod_singleton] at hbal
  have hpe : p ^ n.factorization p = 1 := by
    rw [← hn_eq] at hbal ⊢
    omega
  exact hne1 (hn_eq.trans hpe)

private lemma exists_reachable_simple (n : ℕ) :
    ∃ S : Finset ℕ,
      ∀ p, p ∈ S ↔ p ∈ n.primeFactors.erase 2 ∧ n.factorization p = 1 ∧
        (p ∣ 1 + 2 ^ padicValNat 2 n ∨ ∃ q ∈ S, p ∣ 1 + q) := by
  classical
  let a := padicValNat 2 n
  let Simp : Finset ℕ := (n.primeFactors.erase 2).filter (fun p => n.factorization p = 1)
  let step : Finset ℕ → Finset ℕ := fun T =>
    Simp.filter (fun p => p ∣ 1 + 2 ^ a ∨ ∃ q ∈ T, p ∣ 1 + q)
  have hstep_sub : ∀ T : Finset ℕ, step T ⊆ Simp := fun T => Finset.filter_subset _ _
  have hstep_mono : ∀ {T₁ T₂ : Finset ℕ}, T₁ ⊆ T₂ → step T₁ ⊆ step T₂ := by
    intro T₁ T₂ hsub p hp
    rcases Finset.mem_filter.mp hp with ⟨hpS, h0 | ⟨q, hq, hqp⟩⟩
    · exact Finset.mem_filter.mpr ⟨hpS, Or.inl h0⟩
    · exact Finset.mem_filter.mpr ⟨hpS, Or.inr ⟨q, hsub hq, hqp⟩⟩
  have hchain : ∀ k : ℕ, (step^[k]) ∅ ⊆ (step^[k + 1]) ∅ := by
    intro k
    induction k with
    | zero => exact Finset.empty_subset _
    | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact hstep_mono ih
  have hex_fix : ∃ k ≤ Simp.card, step ((step^[k]) ∅) = (step^[k]) ∅ := by
    by_contra hnone
    push Not at hnone
    have hstrict : ∀ k ≤ Simp.card, ((step^[k]) ∅).card < ((step^[k + 1]) ∅).card := by
      intro k hk
      have hss : (step^[k]) ∅ ⊂ (step^[k + 1]) ∅ :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hchain k, fun heq => hnone k hk (by
          rw [Function.iterate_succ_apply'] at heq; exact heq.symm)⟩
      exact Finset.card_lt_card hss
    have hgrow : ∀ k ≤ Simp.card + 1, k ≤ ((step^[k]) ∅).card := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
          intro hk
          have h1 := ih (by omega)
          have h2 := hstrict k (by omega)
          omega
    have hcard_big : Simp.card + 1 ≤ ((step^[Simp.card + 1]) ∅).card := hgrow _ le_rfl
    have hsub_Simp : (step^[Simp.card + 1]) ∅ ⊆ Simp := by
      rw [Function.iterate_succ_apply']
      exact hstep_sub _
    have hcard_le := Finset.card_le_card hsub_Simp
    omega
  obtain ⟨k, _, hfix⟩ := hex_fix
  refine ⟨(step^[k]) ∅, fun p => ?_⟩
  conv_lhs => rw [← hfix]
  simp only [step, Simp, a, Finset.mem_filter, and_assoc]

private lemma odd_part_le_half_succ {V : Finset ℕ} (hV : ∀ p ∈ V, p.Prime ∧ p ≠ 2)
    {q : ℕ} (hq_prime : q.Prime) (hq2 : q ≠ 2) :
    2 * (∏ p ∈ V, p ^ (1 + q).factorization p) ≤ 1 + q := by
  have h1q_pos : 0 < 1 + q := by omega
  have h2dvd : 2 ∣ 1 + q := by
    rw [add_comm, ← even_iff_two_dvd]
    exact (hq_prime.odd_of_ne_two hq2).add_one
  have hprod_ne : (∏ p ∈ V, p ^ (1 + q).factorization p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hV p hp).1.ne_zero
  have h2prod_ne : 2 * (∏ p ∈ V, p ^ (1 + q).factorization p) ≠ 0 :=
    mul_ne_zero (by decide) hprod_ne
  have hdvd : 2 * (∏ p ∈ V, p ^ (1 + q).factorization p) ∣ 1 + q := by
    rw [← Nat.factorization_le_iff_dvd h2prod_ne h1q_pos.ne']
    intro r
    rw [Nat.factorization_mul (by decide) hprod_ne, Finsupp.add_apply,
      Nat.factorization_prod (fun p hp => pow_ne_zero _ (hV p hp).1.ne_zero),
      Finsupp.finsetSum_apply]
    have hsum : (∑ p ∈ V, (p ^ (1 + q).factorization p).factorization r) =
        if r ∈ V then (1 + q).factorization r else 0 := by
      rw [Finset.sum_congr rfl (fun p hp => by
        rw [(hV p hp).1.factorization_pow, Finsupp.single_apply])]
      exact Finset.sum_ite_eq' V r _
    rw [hsum]
    by_cases hr2 : r = 2
    · subst hr2
      have h2notV : 2 ∉ V := fun h => (hV 2 h).2 rfl
      rw [if_neg h2notV, add_zero, Nat.Prime.factorization_self Nat.prime_two]
      exact (Nat.prime_two.dvd_iff_one_le_factorization h1q_pos.ne').mp h2dvd
    · have h2r : (2 : ℕ).factorization r = 0 := by
        rw [Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply, if_neg (Ne.symm hr2)]
      rw [h2r, zero_add]
      split_ifs <;> simp
  exact Nat.le_of_dvd h1q_pos hdvd

private lemma prod_part_mul {V : Finset ℕ} {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (∏ p ∈ V, p ^ (x * y).factorization p) =
      (∏ p ∈ V, p ^ x.factorization p) * (∏ p ∈ V, p ^ y.factorization p) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [Nat.factorization_mul hx hy, Finsupp.add_apply, pow_add]

private lemma prod_part_finset_prod {V T : Finset ℕ} {f : ℕ → ℕ} (hf : ∀ q ∈ T, f q ≠ 0) :
    (∏ p ∈ V, p ^ (∏ q ∈ T, f q).factorization p) =
      ∏ q ∈ T, ∏ p ∈ V, p ^ (f q).factorization p := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self _ _)
      have hs0 : (∏ q ∈ s, f q) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun q hq => hf q (Finset.mem_insert_of_mem hq)
      rw [Finset.prod_insert ha, Finset.prod_insert ha, prod_part_mul ha0 hs0,
        ih (fun q hq => hf q (Finset.mem_insert_of_mem hq))]

private lemma prod_part_dvd_of_dvd {V : Finset ℕ} {x y : ℕ} (hxy : x ∣ y) (hy : y ≠ 0) :
    (∏ p ∈ V, p ^ x.factorization p) ∣ (∏ p ∈ V, p ^ y.factorization p) := by
  refine Finset.prod_dvd_prod_of_dvd _ _ fun p _ => ?_
  exact Nat.pow_dvd_pow p ((Nat.factorization_le_iff_dvd
    (ne_zero_of_dvd_ne_zero hy hxy) hy).mpr hxy p)

end OMA.P_Erdos1052_erdos_1052_R22_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R22_H2_R1.H1 := by
  classical
  intro n hn
  open OMA.R_Erdos1052_erdos_1052_R22 OMA.R_Erdos1052_erdos_1052_R22_H2_R1
    OMA.P_Erdos1052_erdos_1052_R22_H2_R1_H1 in
  have hpos : 0 < n := hn.2
  have hn0 : n ≠ 0 := hpos.ne'
  have hbal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := prod_eq_two_mul hn
  have h2mem : 2 ∈ n.primeFactors := two_mem_primeFactors_of_isUnitaryPerfect hn
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have ha_pos : 1 ≤ padicValNat 2 n := by
    rw [← hfac2]
    exact (Nat.prime_two.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors h2mem)
  obtain ⟨S, hS⟩ := exists_reachable_simple n
  refine ⟨S, hS, ?_⟩
  let a := padicValNat 2 n
  let C := ∑ p ∈ S, (1 + p).factorization 2
  let supply := (1 + 2 ^ a) * ∏ p ∈ S, (1 + p)
  let Rep := (n.primeFactors.erase 2).filter (fun p => 2 ≤ n.factorization p)
  let D := ∏ p ∈ Rep, p ^ supply.factorization p
  have hS_sub_er : S ⊆ n.primeFactors.erase 2 := fun p hp => (hS p).mp hp |>.1
  have hS_fac1 : ∀ p ∈ S, n.factorization p = 1 := fun p hp => (hS p).mp hp |>.2.1
  have hS_reach : ∀ p ∈ S, p ∣ 1 + 2 ^ a ∨ ∃ q ∈ S, p ∣ 1 + q := fun p hp => (hS p).mp hp |>.2.2
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (hS_sub_er hp))
  have hS_ne2 : ∀ p ∈ S, p ≠ 2 := fun p hp => (Finset.mem_erase.mp (hS_sub_er hp)).1
  have hRep_prime : ∀ p ∈ Rep, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
  have hRep_ne2 : ∀ p ∈ Rep, p ≠ 2 := fun p hp =>
    (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).1
  have hS_Rep_disj : Disjoint S Rep := by
    rw [Finset.disjoint_left]
    intro p hpS hpR
    have h1 := hS_fac1 p hpS
    have h2 := (Finset.mem_filter.mp hpR).2
    omega
  have hsupply_pos : 0 < supply := by
    dsimp only [supply]
    exact Nat.mul_pos (by positivity) (Finset.prod_pos fun _ _ => by positivity)
  have hsupply_ne : supply ≠ 0 := hsupply_pos.ne'
  have hD_pos : 0 < D :=
    Finset.prod_pos fun p hp => pow_pos (hRep_prime p hp).pos _
  have hsupply_dvd : supply ∣ 2 * n := by
    rw [← hbal]
    have hsplit : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
        (1 + 2 ^ a) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
      conv_lhs => rw [← Finset.insert_erase h2mem]
      rw [Finset.prod_insert (Finset.notMem_erase 2 _), hfac2]
    rw [hsplit]
    refine mul_dvd_mul_left (1 + 2 ^ a) ?_
    have hprod_eq : (∏ p ∈ S, (1 + p)) = ∏ p ∈ S, (1 + p ^ n.factorization p) := by
      refine Finset.prod_congr rfl fun p hp => by rw [hS_fac1 p hp, pow_one]
    rw [hprod_eq]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hS_sub_er
  have h1a_odd : ¬ 2 ∣ 1 + 2 ^ a := by
    have h2p : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    intro hd
    have h1 : 2 ∣ 1 := (Nat.dvd_add_iff_left h2p).mpr hd
    omega
  have hsupply_fac2 : supply.factorization 2 = C := by
    have hprod_ne : (∏ p ∈ S, (1 + p)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
    dsimp only [supply, C]
    rw [Nat.factorization_mul (by positivity) hprod_ne, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd h1a_odd, zero_add,
      Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply]
  have hsupply_facS : ∀ p ∈ S, supply.factorization p = 1 := by
    intro p hpS
    have hpp := hS_prime p hpS
    have hp2 := hS_ne2 p hpS
    have hle : supply.factorization p ≤ 1 := by
      have h1 := (Nat.factorization_le_iff_dvd hsupply_ne (by omega : 2 * n ≠ 0)).mpr hsupply_dvd p
      rw [Nat.factorization_mul (by decide) hn0, Finsupp.add_apply,
        Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply, if_neg hp2.symm,
        zero_add, hS_fac1 p hpS] at h1
      exact h1
    have hdvd_sup : p ∣ supply := by
      rcases hS_reach p hpS with hd | ⟨q, hqS, hqp⟩
      · exact dvd_mul_of_dvd_left hd _
      · exact dvd_mul_of_dvd_right (hqp.trans (Finset.dvd_prod_of_mem _ hqS)) _
    have hge : 1 ≤ supply.factorization p := (hpp.dvd_iff_one_le_factorization hsupply_ne).mp hdvd_sup
    omega
  have hsupply_supp : ∀ r : ℕ, supply.factorization r ≠ 0 → r = 2 ∨ r ∈ S ∨ r ∈ Rep := by
    intro r hr
    have hr_mem : r ∈ supply.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact hr
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
    have hr_dvd_sup : r ∣ supply := Nat.dvd_of_mem_primeFactors hr_mem
    by_cases hr2 : r = 2
    · exact Or.inl hr2
    · right
      have hr_dvd_2n : r ∣ 2 * n := hr_dvd_sup.trans hsupply_dvd
      have hr_dvd_n : r ∣ n := (hr_prime.dvd_mul.mp hr_dvd_2n).resolve_left
        (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr_prime Nat.prime_two).mp h))
      have hr_er : r ∈ n.primeFactors.erase 2 :=
        Finset.mem_erase.mpr ⟨hr2, Nat.mem_primeFactors.mpr ⟨hr_prime, hr_dvd_n, hn0⟩⟩
      have hr_pos : 1 ≤ n.factorization r := (hr_prime.dvd_iff_one_le_factorization hn0).mp hr_dvd_n
      by_cases hge2 : 2 ≤ n.factorization r
      · exact Or.inr (Finset.mem_filter.mpr ⟨hr_er, hge2⟩)
      · left
        have hfac1 : n.factorization r = 1 := by omega
        rw [hS]
        refine ⟨hr_er, hfac1, ?_⟩
        rcases hr_prime.dvd_mul.mp hr_dvd_sup with hd | hd
        · exact Or.inl hd
        · right
          obtain ⟨q, hqS, hqr⟩ := (Prime.dvd_finsetProd_iff hr_prime.prime _).mp hd
          exact ⟨q, hqS, hqr⟩
  have hprodS_ne : (∏ p ∈ S, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hS_prime p hp).ne_zero
  have hsupply_eq : supply = 2 ^ C * (∏ p ∈ S, p) * D := by
    have hrhs_ne : 2 ^ C * (∏ p ∈ S, p) * D ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by positivity) hprodS_ne) hD_pos.ne'
    refine Nat.eq_of_factorization_eq hsupply_ne hrhs_ne fun r => ?_
    rw [Nat.factorization_mul (mul_ne_zero (by positivity) hprodS_ne) hD_pos.ne',
      Nat.factorization_mul (by positivity) hprodS_ne,
      Finsupp.add_apply, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_apply,
      Nat.factorization_prod (fun p hp => (hS_prime p hp).ne_zero), Finsupp.finsetSum_apply,
      Nat.factorization_prod (fun p hp => pow_ne_zero _ (hRep_prime p hp).ne_zero),
      Finsupp.finsetSum_apply]
    have hsumS : (∑ p ∈ S, p.factorization r) = if r ∈ S then 1 else 0 := by
      rw [Finset.sum_congr rfl (fun p hp => by
        rw [(hS_prime p hp).factorization, Finsupp.single_apply])]
      exact Finset.sum_ite_eq' S r _
    have hsumR : (∑ p ∈ Rep, (p ^ supply.factorization p).factorization r) =
        if r ∈ Rep then supply.factorization r else 0 := by
      rw [Finset.sum_congr rfl (fun p hp => by
        rw [(hRep_prime p hp).factorization_pow, Finsupp.single_apply])]
      exact Finset.sum_ite_eq' Rep r _
    rw [hsumS, hsumR]
    by_cases hr2 : r = 2
    · subst hr2
      have h2S : 2 ∉ S := fun h => hS_ne2 2 h rfl
      have h2R : 2 ∉ Rep := fun h => hRep_ne2 2 h rfl
      simp [h2S, h2R, hsupply_fac2]
    · by_cases hrS : r ∈ S
      · have hrR : r ∉ Rep := Finset.disjoint_left.mp hS_Rep_disj hrS
        simp [Ne.symm hr2, hrS, hrR, hsupply_facS r hrS]
      · by_cases hrR : r ∈ Rep
        · simp [Ne.symm hr2, hrS, hrR]
        · have h0 : supply.factorization r = 0 := by
            by_contra hne0
            rcases hsupply_supp r hne0 with h | h | h
            · exact hr2 h
            · exact hrS h
            · exact hrR h
          simp [Ne.symm hr2, hrS, hrR, h0]
  have hD_odd : Odd D := by
    have hndvd2 : ¬ 2 ∣ D := by
      intro hd
      obtain ⟨p, hpR, h2p⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp hd
      have h2eq : 2 = p :=
        (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hRep_prime p hpR)).mp
          (Nat.prime_two.dvd_of_dvd_pow h2p)
      exact hRep_ne2 p hpR h2eq.symm
    exact Nat.odd_iff.mpr (by omega)
  have hlower : 1 + 2 ^ a ≤ 2 ^ C * D := by
    have hle_prod : (∏ p ∈ S, p) ≤ ∏ p ∈ S, (1 + p) :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p _ => by omega)
    have hmul : (1 + 2 ^ a) * (∏ p ∈ S, p) ≤ (1 + 2 ^ a) * (∏ p ∈ S, (1 + p)) :=
      Nat.mul_le_mul_left _ hle_prod
    have hmul' : (1 + 2 ^ a) * (∏ p ∈ S, p) ≤ (2 ^ C * D) * (∏ p ∈ S, p) := by
      calc (1 + 2 ^ a) * (∏ p ∈ S, p)
          ≤ supply := hmul
        _ = (2 ^ C * D) * (∏ p ∈ S, p) := by rw [hsupply_eq]; ring
    exact Nat.le_of_mul_le_mul_right hmul' (Nat.pos_of_ne_zero hprodS_ne)
  have hupper : 2 ^ C * D ≤ 2 ^ (a + 1) := by
    have hprod_S : (∏ p ∈ S, (1 + p)) * (∏ p ∈ (n.primeFactors.erase 2) \ S, p ^ n.factorization p) ≤
        ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
      have hsub := Finset.sdiff_union_of_subset hS_sub_er
      conv_rhs => rw [← hsub, Finset.prod_union Finset.sdiff_disjoint, mul_comm]
      refine Nat.mul_le_mul ?_ ?_
      · refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => by
          rw [hS_fac1 p hp, pow_one]
      · refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun p _ => by omega
    have hsplit_bal : 2 * n =
        (1 + 2 ^ a) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
      rw [← hbal]
      conv_lhs => rw [← Finset.insert_erase h2mem]
      rw [Finset.prod_insert (Finset.notMem_erase 2 _), hfac2]
    have hsplit_n : n =
        2 ^ a * (∏ p ∈ S, p) * (∏ p ∈ (n.primeFactors.erase 2) \ S, p ^ n.factorization p) := by
      have hself := prod_primeFactors_pow_self hn0
      rw [← Finset.insert_erase h2mem, Finset.prod_insert (Finset.notMem_erase 2 _), hfac2] at hself
      have hsub := Finset.sdiff_union_of_subset hS_sub_er
      rw [← hsub, Finset.prod_union Finset.sdiff_disjoint, mul_comm (∏ p ∈ _ \ S, _)] at hself
      have hS_pow : (∏ p ∈ S, p ^ n.factorization p) = ∏ p ∈ S, p :=
        Finset.prod_congr rfl fun p hp => by rw [hS_fac1 p hp, pow_one]
      rw [hS_pow, ← mul_assoc] at hself
      exact hself.symm
    let M := (∏ p ∈ S, p) * (∏ p ∈ (n.primeFactors.erase 2) \ S, p ^ n.factorization p)
    have hM_pos : 0 < M := Nat.mul_pos (Nat.pos_of_ne_zero hprodS_ne)
      (Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors
        (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hp).1)).pos _)
    have hmul_le : (2 ^ C * D) * M ≤ 2 ^ (a + 1) * M := by
      calc (2 ^ C * D) * M
          = (2 ^ C * (∏ p ∈ S, p) * D) *
              (∏ p ∈ (n.primeFactors.erase 2) \ S, p ^ n.factorization p) := by dsimp only [M]; ring
        _ = (1 + 2 ^ a) * ((∏ p ∈ S, (1 + p)) *
              (∏ p ∈ (n.primeFactors.erase 2) \ S, p ^ n.factorization p)) := by
            rw [← hsupply_eq]; dsimp only [supply]; ring
        _ ≤ (1 + 2 ^ a) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) :=
            Nat.mul_le_mul_left _ hprod_S
        _ = 2 * n := hsplit_bal.symm
        _ = 2 * (2 ^ a * M) := by rw [hsplit_n]; dsimp only [M]; ring
        _ = 2 ^ (a + 1) * M := by rw [pow_succ]; ring
    exact Nat.le_of_mul_le_mul_right hmul_le hM_pos
  have hbudget : C + Nat.clog 2 D = a + 1 := by
    by_cases hD1 : D = 1
    · rw [hD1, Nat.clog_one_right, add_zero]
      rw [hD1, mul_one] at hlower hupper
      have hgt : 2 ^ a < 2 ^ C := by omega
      have hlt_a : a < C := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hgt
      have hle_a1 : C ≤ a + 1 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hupper
      omega
    · have hD_ge3 : 3 ≤ D := by
        obtain ⟨k, hk⟩ := hD_odd
        omega
      have hC_le_a : C ≤ a := by
        by_contra hgt
        have hge : a + 1 ≤ C := by omega
        have hpow : 2 ^ (a + 1) ≤ 2 ^ C := Nat.pow_le_pow_right (by decide) hge
        have : 2 ^ (a + 1) * 3 ≤ 2 ^ C * D := Nat.mul_le_mul hpow hD_ge3
        have hpow_pos : 0 < 2 ^ (a + 1) := by positivity
        omega
      have hlt_low : 2 ^ (a - C) < D := by
        by_contra hle
        push Not at hle
        have h1 : 2 ^ C * D ≤ 2 ^ C * 2 ^ (a - C) := Nat.mul_le_mul_left _ hle
        rw [← pow_add, Nat.add_sub_of_le hC_le_a] at h1
        omega
      have hle_hi : D ≤ 2 ^ (a + 1 - C) := by
        have h1 : 2 ^ C * D ≤ 2 ^ C * 2 ^ (a + 1 - C) := by
          rw [← pow_add, show C + (a + 1 - C) = a + 1 by omega]
          exact hupper
        exact Nat.le_of_mul_le_mul_left h1 (by positivity)
      have hclog_le : Nat.clog 2 D ≤ a + 1 - C :=
        (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hle_hi
      have hclog_ge : a + 1 - C ≤ Nat.clog 2 D := by
        by_contra hlt
        have hle' : Nat.clog 2 D ≤ a - C := by omega
        have hD_le := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp hle'
        omega
      omega
  have hD_le : D ≤ 1 + 2 ^ a := by
    by_cases hC0 : C = 0
    · have hS_emp : S = ∅ := by
        by_contra hne
        obtain ⟨p, hpS⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have h2p : 2 ∣ 1 + p := by
          rw [add_comm, ← even_iff_two_dvd]
          exact ((hS_prime p hpS).odd_of_ne_two (hS_ne2 p hpS)).add_one
        have hpos2 : 1 ≤ (1 + p).factorization 2 :=
          (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp h2p
        have hleC : (1 + p).factorization 2 ≤ C := by
          dsimp only [C]
          exact Finset.single_le_sum (f := fun q => (1 + q).factorization 2) (fun _ _ => Nat.zero_le _) hpS
        omega
      have hsup_eq : supply = 1 + 2 ^ a := by simp [supply, hS_emp]
      rw [hS_emp, hC0, pow_zero, Finset.prod_empty, one_mul, one_mul] at hsupply_eq
      rw [← hsupply_eq, hsup_eq]
    · have hC1 : 1 ≤ C := by omega
      have h2D : 2 * D ≤ 2 ^ C * D :=
        Nat.mul_le_mul_right D (by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hC1)
      have hpow : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ, mul_comm]
      omega
  refine ⟨hbudget, hD_pos, hD_le, ?_, ?_⟩
  · intro A V hA hV
    let seed := A.lcm (fun a' => (2 : ℕ) ^ a' + 1)
    let part : ℕ → ℕ := fun k => ∏ p ∈ V, p ^ k.factorization p
    have hseed_dvd : seed ∣ 1 + 2 ^ a := by
      rw [add_comm 1 (2 ^ a)]
      exact seed_lcm_dvd A a hA
    let VS := V ∩ S
    let Vout := V \ S
    have hdisj : Disjoint VS Vout := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact (Finset.mem_sdiff.mp hp2).2 (Finset.mem_inter.mp hp1).2
    have hunion : VS ∪ Vout = V := by
      ext p
      simp only [VS, Vout, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases hpS : p ∈ S <;> tauto
    have hV_pos : ∀ p ∈ V, (0 : ℚ) < (p : ℚ) := fun p hp => by
      exact_mod_cast (hV p hp).1.pos
    have hstep1 :
        ((part seed : ℚ) * (∏ p ∈ V, (part (1 + p) : ℚ)) / (∏ p ∈ V, (p : ℚ))) ≤
        ((part seed : ℚ) * (∏ p ∈ VS, (part (1 + p) : ℚ)) / (∏ p ∈ VS, (p : ℚ))) := by
      rw [← hunion, Finset.prod_union hdisj, Finset.prod_union hdisj]
      have h1 : (part seed : ℚ) * ((∏ p ∈ VS, (part (1 + p) : ℚ)) *
            (∏ p ∈ Vout, (part (1 + p) : ℚ))) /
            ((∏ p ∈ VS, (p : ℚ)) * (∏ p ∈ Vout, (p : ℚ))) =
          ((part seed : ℚ) * (∏ p ∈ VS, (part (1 + p) : ℚ)) / (∏ p ∈ VS, (p : ℚ))) *
            (∏ p ∈ Vout, ((part (1 + p) : ℚ) / (p : ℚ))) := by
        rw [Finset.prod_div_distrib]
        ring
      rw [h1]
      have hle1 : (∏ p ∈ Vout, ((part (1 + p) : ℚ) / (p : ℚ))) ≤ 1 := by
        refine Finset.prod_le_one (fun p _ => by positivity) fun p hp => ?_
        have hpV : p ∈ V := (Finset.mem_sdiff.mp hp).1
        have hp_pos : (0 : ℚ) < (p : ℚ) := hV_pos p hpV
        rw [div_le_one hp_pos]
        have hodd_le := odd_part_le_half_succ hV (hV p hpV).1 (hV p hpV).2
        have hp_ge3 : 3 ≤ p := by
          have h2le := (hV p hpV).1.two_le
          have hne := (hV p hpV).2
          omega
        have hnat_le : part (1 + p) ≤ p := by
          dsimp only [part]; omega
        exact_mod_cast hnat_le
      have hbase_nn : 0 ≤ (part seed : ℚ) * (∏ p ∈ VS, (part (1 + p) : ℚ)) /
          (∏ p ∈ VS, (p : ℚ)) := by positivity
      calc ((part seed : ℚ) * (∏ p ∈ VS, (part (1 + p) : ℚ)) / (∏ p ∈ VS, (p : ℚ))) *
            (∏ p ∈ Vout, ((part (1 + p) : ℚ) / (p : ℚ)))
          ≤ ((part seed : ℚ) * (∏ p ∈ VS, (part (1 + p) : ℚ)) / (∏ p ∈ VS, (p : ℚ))) * 1 :=
            mul_le_mul_of_nonneg_left hle1 hbase_nn
        _ = (part seed : ℚ) * (∏ p ∈ VS, (part (1 + p) : ℚ)) / (∏ p ∈ VS, (p : ℚ)) := mul_one _
    have hstep2 :
        ((part seed : ℚ) * (∏ p ∈ VS, (part (1 + p) : ℚ)) / (∏ p ∈ VS, (p : ℚ))) ≤ (D : ℚ) := by
      have hVS_pos : (0 : ℚ) < ∏ p ∈ VS, (p : ℚ) :=
        Finset.prod_pos fun p hp => hV_pos p (Finset.mem_inter.mp hp).1
      rw [div_le_iff₀ hVS_pos]
      have hnat : part seed * (∏ p ∈ VS, part (1 + p)) ≤ D * (∏ p ∈ VS, p) := by
        have hseed_ne : seed ≠ 0 := ne_zero_of_dvd_ne_zero (by positivity) hseed_dvd
        have hprodVS_ne : (∏ p ∈ VS, (1 + p)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
        have hprod_eq : part seed * (∏ p ∈ VS, part (1 + p)) =
            part (seed * ∏ p ∈ VS, (1 + p)) := by
          dsimp only [part]
          rw [prod_part_mul hseed_ne hprodVS_ne, prod_part_finset_prod (fun _ _ => by positivity)]
        rw [hprod_eq]
        have hsub_dvd : seed * (∏ p ∈ VS, (1 + p)) ∣ supply := by
          dsimp only [supply]
          exact mul_dvd_mul hseed_dvd (Finset.prod_dvd_prod_of_subset _ _ _ Finset.inter_subset_right)
        have hdvd1 : part (seed * ∏ p ∈ VS, (1 + p)) ∣ part supply :=
          prod_part_dvd_of_dvd hsub_dvd hsupply_ne
        have hdvd2 : part supply ∣ D * (∏ p ∈ VS, p) := by
          dsimp only [part]
          rw [← hunion, Finset.prod_union hdisj, mul_comm D]
          refine mul_dvd_mul ?_ ?_
          · have heq_VS : (∏ p ∈ VS, p ^ supply.factorization p) = ∏ p ∈ VS, p := by
              refine Finset.prod_congr rfl fun p hp => by
                rw [hsupply_facS p (Finset.mem_inter.mp hp).2, pow_one]
            rw [heq_VS]
          · have hsub_out : (∏ p ∈ Vout, p ^ supply.factorization p) =
                ∏ p ∈ Vout ∩ Rep, p ^ supply.factorization p := by
              rw [← Finset.prod_subset (Finset.inter_subset_left : Vout ∩ Rep ⊆ Vout)]
              intro p hpOut hpNot
              have hpNotR : p ∉ Rep := fun hR => hpNot (Finset.mem_inter.mpr ⟨hpOut, hR⟩)
              have hpNotS : p ∉ S := (Finset.mem_sdiff.mp hpOut).2
              have hpNe2 : p ≠ 2 := (hV p (Finset.mem_sdiff.mp hpOut).1).2
              have hfac0 : supply.factorization p = 0 := by
                by_contra hne0
                rcases hsupply_supp p hne0 with h | h | h
                · exact hpNe2 h
                · exact hpNotS h
                · exact hpNotR h
              rw [hfac0, pow_zero]
            rw [hsub_out]
            exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.inter_subset_right
        have hpos_rhs : 0 < D * (∏ p ∈ VS, p) :=
          Nat.mul_pos hD_pos (Finset.prod_pos fun p hp => (hV p (Finset.mem_inter.mp hp).1).1.pos)
        exact Nat.le_of_dvd hpos_rhs (hdvd1.trans hdvd2)
      have hq : ((part seed * (∏ p ∈ VS, part (1 + p)) : ℕ) : ℚ) ≤ ((D * (∏ p ∈ VS, p) : ℕ) : ℚ) := by
        exact_mod_cast hnat
      simpa only [Nat.cast_mul, Nat.cast_prod] using hq
    exact hstep1.trans hstep2
  · intro p q hp hq hp2 hq2 hp_dvd hq_dvd hqp
    have hp_sup : p ∣ supply := dvd_mul_of_dvd_left hp_dvd _
    have hp_fac_pos : supply.factorization p ≠ 0 := by
      have := (hp.dvd_iff_one_le_factorization hsupply_ne).mp hp_sup
      omega
    rcases hsupply_supp p hp_fac_pos with hp_eq2 | hpS | hpR
    · exact absurd hp_eq2 hp2
    · right
      have hmul_dvd : (1 + 2 ^ a) * (1 + p) ∣ supply := by
        dsimp only [supply]
        exact mul_dvd_mul_left (1 + 2 ^ a) (Finset.dvd_prod_of_mem _ hpS)
      have hq2_dvd : q ^ 2 ∣ supply := by
        rw [sq]
        exact (mul_dvd_mul hq_dvd hqp).trans hmul_dvd
      have hq_fac_sup : 2 ≤ supply.factorization q := by
        have h := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hq.ne_zero) hsupply_ne).mpr hq2_dvd q
        rw [hq.factorization_pow, Finsupp.single_eq_same] at h
        exact h
      have hq_fac_n : 2 ≤ n.factorization q := by
        have h := (Nat.factorization_le_iff_dvd hsupply_ne (by omega : 2 * n ≠ 0)).mpr hsupply_dvd q
        rw [Nat.factorization_mul (by decide) hn0, Finsupp.add_apply,
          Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply, if_neg hq2.symm,
          zero_add] at h
        omega
      have hq_dvd_n : q ∣ n := (hq.dvd_iff_one_le_factorization hn0).mpr (by omega)
      have hqR : q ∈ Rep :=
        Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hq, hq_dvd_n, hn0⟩⟩,
          hq_fac_n⟩
      exact (Nat.pow_dvd_pow q hq_fac_sup).trans (Finset.dvd_prod_of_mem _ hqR)
    · left
      have hp_ge1 : 1 ≤ supply.factorization p :=
        (hp.dvd_iff_one_le_factorization hsupply_ne).mp hp_sup
      exact (dvd_pow_self p (by omega)).trans (Finset.dvd_prod_of_mem _ hpR)
