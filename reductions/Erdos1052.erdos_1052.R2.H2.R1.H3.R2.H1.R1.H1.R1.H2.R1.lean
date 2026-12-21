import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R2.H2.R1.H3.R2.H1.R1.H1.R1.H2.R1 of step Erdos1052.erdos_1052.R2.H2.R1.H3.R2.H1.R1.H1.R1.H2
-- Credit: @Falcury

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1_H1_R1_H2_R1


-- Parents p enter the residue class through primes r dividing p+1.
-- The two remaining phenomena are p=2r−1 and genuine branching at
-- arbitrarily large primes congruent to 1 modulo 3. The latter is a
-- two-prime test even if the second prime is outside the class 7 mod 8.
-- For any threshold T ≥ 3 remove small primes and those with 3 ∣ r+1.
-- This costs at most T+1+c vertices by the valuation supply for 3.
-- At any remaining parent with just one large child r ≡ 1 mod 3,
-- write p+1=r*m. The multiplier 4 is impossible modulo 3. If m ≠ 2,
-- some odd prime q divides m. Cancel r before seeking q in the support.
-- Either q divides c or q is a different child, necessarily small or
-- charged to 3. These q can collectively supply only boundedly many
-- such parents. Forks are counted separately, without a degree bound.
-- No quantitative assumption on the size of the support is needed.

open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b22fa4a65072a4d8ceb04efbe4fb62bcf349b2fd/reductions/Erdos1052.erdos_1052.R2.H2.R1.H3.R2.lean#L205-L229 (via LTS Wiki)
private theorem product_valuation (S : Finset ℕ) (hp : ∀ q ∈ S, q.Prime) (p : ℕ) :
    (∏ q ∈ S, q).factorization p = if p∈S then 1 else 0 := by
  rw [Nat.factorization_prod (fun q hq => (hp q hq).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun q hq => by rw [(hp q hq).factorization, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S p _

/-- The number of shifts divisible by a given prime is limited by its supply in c and S. -/
theorem demand_budget {c : ℕ} {S : Finset ℕ} {d : ℕ → ℕ} (hc : c ≠ 0)
    (hp : ∀ q ∈ S, q.Prime) (hd : ∀ q ∈ S, d q ≠ 0)
    (balance : (∏ q ∈ S, d q) ∣ c * ∏ q ∈ S, q) {p : ℕ} (prime : p.Prime) :
    (S.filter (fun q => p ∣ d q)).card ≤ c.factorization p + (if p∈S then 1 else 0) := by
  classical
  have hS := Finset.prod_ne_zero_iff.mpr (fun q hq => (hp q hq).ne_zero)
  have hD := Finset.prod_ne_zero_iff.mpr hd
  have val := (Nat.factorization_le_iff_dvd hD (mul_ne_zero hc hS)).mpr balance p
  rw [Nat.factorization_mul hc hS, Finsupp.add_apply,
    product_valuation S hp,
    Nat.factorization_prod hd, Finsupp.finsetSum_apply] at val
  apply le_trans _ val
  rw [Finset.card_filter]
  apply Finset.sum_le_sum
  intro q hq
  split_ifs with h
  · exact (prime.dvd_iff_one_le_factorization (hd q hq)).mp h
  · omega

/-- The factor 2^(a+1) contributes nothing to the demand for an odd prime. -/
theorem supply {c a : ℕ} {S : Finset ℕ} (hc : c ≠ 0) (hp : ∀ p ∈ S, p.Prime)
    (hd : (∏ p ∈ S, (1+p)) ∣ 2*(2^a*c)*∏ p ∈ S, p)
    {q : ℕ} (hq : q.Prime) (hne : q ≠ 2) :
    (S.filter fun p => q ∣ 1+p).card ≤ c.factorization q + 1 := by
  have hn : ¬q ∣ 2 := fun h => hne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  have hn' : ¬q ∣ 2^a := fun h => hn (hq.dvd_of_dvd_pow h)
  have h := demand_budget (c:=2*(2^a*c)) (d:=fun p => 1+p)
    (by positivity) hp (by intros; omega) hd hq
  rw [Nat.factorization_mul (by decide : (2:ℕ) ≠ 0) (by positivity),
    Nat.factorization_mul (by positivity : 2^a ≠ (0:ℕ)) hc, Finsupp.add_apply,
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hn,
    Nat.factorization_eq_zero_of_not_dvd hn'] at h
  split_ifs at h <;> omega

/-- Apart from 2 and 4, every positive even multiplier not divisible by eight
has an odd prime divisor. -/
private theorem oddDiv {m : ℕ} (he : 2 ∣ m) (h8 : ¬8 ∣ m) (h2 : m ≠ 2) (h4 : m ≠ 4) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ m := by
  have aux (t : ℕ) (ht : t ≠ 1) (ho : ¬2 ∣ t) (hd : t ∣ m) :
      ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ m := by
    exact ⟨t.minFac,Nat.minFac_prime ht,fun eq => ho (eq ▸ Nat.minFac_dvd t),
      (Nat.minFac_dvd t).trans hd⟩
  by_cases h : 4 ∣ m
  · exact aux (m/4) (by omega) (by omega) (Nat.div_dvd_of_dvd h)
  · exact aux (m/2) (by omega) (by omega) (Nat.div_dvd_of_dvd he)

/-- A second odd divisor of the multiplier must come from c or a different
support prime. Cancellation of r before testing divisibility is important. -/
private theorem sibling {c a m p r q : ℕ} {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime)
    (hd : (∏ p ∈ S, (1+p)) ∣ 2*(2^a*c)*∏ p ∈ S, p)
    (hr : r ∈ S) (hx : p ∈ S) (he : 1+p = r*m)
    (hq : q.Prime) (hne : q ≠ 2) (hqm : q ∣ m) :
    q ∣ c ∨ (q ∈ S ∧ q ≠ r) := by
  have h := (dvd_prod_of_mem (fun p : ℕ => 1+p) hx).trans hd
  rw [he, ← mul_prod_erase _ _ hr, mul_left_comm (2*(2^a*c)) r] at h
  have hm := Nat.dvd_of_mul_dvd_mul_left (hp r hr).pos h
  have hn : ¬q ∣ 2 := fun h => hne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  rcases hq.dvd_mul.mp (hqm.trans hm) with hq'|hq'
  · rcases hq.dvd_mul.mp hq' with h|h
    · exact (hn h).elim
    rcases hq.dvd_mul.mp h with h|h
    · exact (hn (hq.dvd_of_dvd_pow h)).elim
    exact Or.inl h
  · obtain ⟨s,hs,hsq⟩ := (hq.prime.dvd_finsetProd_iff _).mp hq'
    obtain ⟨hne',hs'⟩ := mem_erase.mp hs
    have eq := (Nat.prime_dvd_prime_iff_eq hq (hp s hs')).mp hsq
    exact Or.inr (eq.symm ▸ (show s ∈ S ∧ s ≠ r from ⟨hs',hne'⟩))

private theorem classify {p r m : ℕ} (hp : p.Prime) (p3 : 3 ≤ p)
    (h8 : p%8 ≠ 7) (h7 : r%8 = 7) (h3 : r%3 = 1) (he : 1+p=r*m) :
    m = 2 ∨ ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ m := by
  by_cases two : m = 2
  · exact Or.inl two
  right
  apply oddDiv _ _ two
  · intro hm
    rw [hm] at he
    have hd : 3 ∣ p := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
    omega
  · have ho := hp.eq_two_or_odd
    have hd : 2 ∣ r*m := by rw [←he]; omega
    exact (Nat.prime_two.dvd_mul.mp hd).resolve_left (by omega)
  · intro hd
    have h : 8 ∣ 1+p := he.symm ▸ dvd_mul_of_dvd_right hd r
    omega

/-- A support prime outside the large class 1 mod 3 is small or charges the supply of 3. -/
private theorem outside {q T : ℕ} (hT : 3 ≤ T) (hq : q.Prime)
    (h : ¬ (T < q ∧ q%3 = 1)) : q ≤ T ∨ 3 ∣ 1+q := by
  by_cases hd : 3 ∣ q
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd
    omega
  omega

set_option maxHeartbeats 1200000 in
theorem count_entries {c a T : ℕ} {S : Finset ℕ} (hc : c ≠ 0) (hT : 3 ≤ T)
    (hp : ∀ p ∈ S, p.Prime) (h3 : ∀ p ∈ S, 3 ≤ p)
    (hd : (∏ p ∈ S, (1+p)) ∣ 2*(2^a*c)*∏ p ∈ S, p) :
    let V := S.filter fun r => r%8 = 7
    let G := S.filter fun q => T < q ∧ q%3 = 1
    let W := G.filter fun r => r%8 = 7
    let F := (S \ V).filter fun p => 2 ≤ (G.filter fun q => q ∣ 1+p).card
    ((S \ V).biUnion fun p => V.filter fun r => r ∣ 1+p).card ≤
      (S.filter fun r => r%24 = 7 ∧ 2*r-1 ∈ S).card +
      (F.biUnion fun p => W.filter fun r => r ∣ 1+p).card +
      (T+c+1+c) + (T+c+1+c)*c := by
  classical
  intro V G W F
  let D := range (T+c+1) ∪ (S.filter fun q => 3 ∣ 1+q)
  let A := D.filter fun q => q.Prime ∧ q ≠ 2
  let P := A.biUnion fun q => S.filter fun p => q ∣ 1+p
  let U := P.filter fun p => (G.filter fun q => q ∣ 1+p).card ≤ 1
  let X := S.filter fun r => r%24 = 7 ∧ 2*r-1 ∈ S
  let Y := F.biUnion fun p => W.filter fun r => r ∣ 1+p
  let Z := U.biUnion fun p => G.filter fun r => r ∣ 1+p
  have bound (q : ℕ) (hq : q.Prime) (hne : q ≠ 2) :
      (S.filter fun p => q ∣ 1+p).card ≤ c :=
    (supply hc hp hd hq hne).trans (Nat.factorization_lt q hc)
  have bdD : D.card ≤ T+c+1+c := by
    refine (card_union_le _ _).trans (Nat.add_le_add (le_of_eq (card_range _)) ?_)
    exact bound 3 Nat.prime_three (by decide)
  have bdP : P.card ≤ (T+c+1+c)*c := by
    calc
      P.card ≤ ∑ q ∈ A, (S.filter fun p => q ∣ 1+p).card := card_biUnion_le
      _ ≤ ∑ _q ∈ A, c := sum_le_sum fun q hq =>
        bound q (mem_filter.mp hq).2.1 (mem_filter.mp hq).2.2
      _ = A.card*c := by simp
      _ ≤ _ := Nat.mul_le_mul_right c ((card_le_card (filter_subset _ D)).trans bdD)
  have bdZ : Z.card ≤ (T+c+1+c)*c := by
    calc
      Z.card ≤ ∑ p ∈ U, (G.filter fun r => r ∣ 1+p).card := card_biUnion_le
      _ ≤ ∑ _p ∈ U, 1 := sum_le_sum fun p h => (mem_filter.mp h).2
      _ = U.card := by simp
      _ ≤ _ := (card_le_card (filter_subset _ P)).trans bdP
  have small {q : ℕ} (hs : q ∈ S) (hg : q ∉ G) : q ∈ D := by
    have nh : ¬(T < q ∧ q%3=1) := fun h => hg (mem_filter.mpr ⟨hs,h⟩)
    rcases outside hT (hp q hs) nh with lo|div
    · exact mem_union_left _ (mem_range.mpr (by omega))
    · exact mem_union_right _ (mem_filter.mpr ⟨hs,div⟩)
  have cover : ((S \ V).biUnion fun p => V.filter fun r => r ∣ 1+p) ⊆ X ∪ Y ∪ D ∪ Z := by
    intro r hr
    obtain ⟨p,hpV,hchild⟩ := mem_biUnion.mp hr
    obtain ⟨hrV,hrp⟩ := mem_filter.mp hchild
    obtain ⟨hrS,h7⟩ := mem_filter.mp hrV
    have hpS := (mem_sdiff.mp hpV).1
    have hp8 : p%8 ≠ 7 := fun e => (mem_sdiff.mp hpV).2 (mem_filter.mpr ⟨hpS,e⟩)
    by_cases hrG : r ∈ G
    · have hmod := (mem_filter.mp hrG).2.2
      by_cases fork : 2 ≤ (G.filter fun q => q ∣ 1+p).card
      · have hy : r ∈ Y := mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hpV,fork⟩,
          mem_filter.mpr ⟨mem_filter.mpr ⟨hrG,h7⟩,hrp⟩⟩
        exact mem_union_left _ (mem_union_left _ (mem_union_right _ hy))
      obtain ⟨m,he⟩ := hrp
      rcases classify (hp p hpS) (h3 p hpS) hp8 h7 hmod he with two|⟨q,hq,hn,hqm⟩
      · rw [two] at he
        have hx : r ∈ X := mem_filter.mpr ⟨hrS,by omega, by rwa [show 2*r-1=p by omega]⟩
        exact mem_union_left _ (mem_union_left _ (mem_union_left _ hx))
      have hqp : q ∣ 1+p := by rw [he]; exact dvd_mul_of_dvd_right hqm _
      have hqd : q ∈ D := by
        rcases sibling hp hd hrS hpS he hq hn hqm with hqc | ⟨hqS,ne⟩
        · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hc) hqc
          exact mem_union_left _ (mem_range.mpr (by omega))
        · apply small hqS
          intro hqG
          apply fork
          apply (show 2 ≤ ({q,r} : Finset ℕ).card by simp [ne]).trans
          apply card_le_card
          intro t ht
          simp only [mem_insert,mem_singleton] at ht
          rcases ht with rfl|rfl
          · exact mem_filter.mpr ⟨hqG,hqp⟩
          · exact mem_filter.mpr ⟨hrG,by rw [he]; exact dvd_mul_right _ _⟩
      have hpP : p ∈ P := mem_biUnion.mpr
        ⟨q,mem_filter.mpr ⟨hqd,hq,hn⟩,mem_filter.mpr ⟨hpS,hqp⟩⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hpP,by omega⟩,
        mem_filter.mpr ⟨hrG,by rw [he]; exact dvd_mul_right _ _⟩⟩)
    · exact mem_union_left _ (mem_union_right _ (small hrS hrG))
  exact (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) bdD)) bdZ))


/-- Exceptional doubling pairs. Since r is 7 mod 24, 2r−1 is 13 mod 48. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card →
    (¬ (¬7 ∣ c ∧ ¬13 ∣ c ∧
      91 ∣ ∏ p ∈ c.primeFactors, (1+p^c.factorization p))) →
    ∃ M : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
      u.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 →
      (S.filter fun r => r%24 = 7 ∧ 2*r-1 ∈ S).card ≤ M

/-- Only forks with two large children congruent to 1 modulo 3 matter.
The scale k is chosen once per core. Both children must exceed 2^k. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card →
    (¬ (¬7 ∣ c ∧ ¬13 ∣ c ∧
      91 ∣ ∏ p ∈ c.primeFactors, (1+p^c.factorization p))) →
    ∃ k : ℕ, 2 ≤ k ∧ ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
      u.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 →
      let V := S.filter fun r => r%8 = 7
      let G := S.filter fun q => 2^k < q ∧ q%3 = 1
      let W := G.filter fun r => r%8 = 7
      let F := (S \ V).filter fun p => 2 ≤ (G.filter fun q => q ∣ 1+p).card
      (F.biUnion fun p => W.filter fun r => r ∣ 1+p).card ≤ k

/-- Both new requirements are necessary. In the fork test take k=M+2,
where M bounds all entries independently of the threshold. -/
theorem necessary (h : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1_H1_R1.H2) :
    H1 ∧ H2 := by
  constructor
  · intro c hc hsq htwo h91
    obtain ⟨M,hM⟩ := h c hc hsq htwo h91
    refine ⟨M,?_⟩
    intro a S b u ha hcard hsub hpr eq budget
    apply le_trans _ (hM a S ha hcard hsub hpr eq budget)
    apply card_le_card
    intro r hr
    obtain ⟨hrS,h24,hp⟩ := mem_filter.mp hr
    apply mem_biUnion.mpr
    refine ⟨2*r-1,mem_sdiff.mpr ⟨hp,?_⟩,mem_filter.mpr
      ⟨mem_filter.mpr ⟨hrS,by omega⟩,⟨2,by omega⟩⟩⟩
    intro hv
    have := (mem_filter.mp hv).2
    omega
  · intro c hc hsq htwo h91
    obtain ⟨M,hM⟩ := h c hc hsq htwo h91
    refine ⟨M+2,by omega,?_⟩
    intro a S b u ha hcard hsub hpr eq budget V G W F
    apply le_trans _ ((hM a S ha hcard hsub hpr eq budget).trans (Nat.le_add_right M 2))
    apply card_le_card
    intro r hr
    obtain ⟨p,hp,hchild⟩ := mem_biUnion.mp hr
    obtain ⟨hrW,hd⟩ := mem_filter.mp hchild
    obtain ⟨hrG,h7⟩ := mem_filter.mp hrW
    exact mem_biUnion.mpr ⟨p,(mem_filter.mp hp).1,mem_filter.mpr
      ⟨mem_filter.mpr ⟨(mem_filter.mp hrG).1,h7⟩,hd⟩⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1_H1_R1.H2 := by
  intro pairs forks c hc hsq htwo h91
  obtain ⟨B,hB⟩ := pairs c hc hsq htwo h91
  obtain ⟨k,hk,hK⟩ := forks c hc hsq htwo h91
  refine ⟨B + k + (2^k+c+1+c) + (2^k+c+1+c)*c, ?_⟩
  intro a S b u ha hcard hsub hpr eq budget
  have hc0 : c ≠ 0 := by obtain ⟨t,ht⟩ := hc; omega
  have hT : 3 ≤ 2^k := le_trans (by decide : 3 ≤ 2^2)
    (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  have hd : (∏ p ∈ S, (1+p)) ∣ 2*(2^a*c)*∏ p ∈ S, p := ⟨u,eq.symm.trans (mul_comm _ _)⟩
  have key := count_entries hc0 hT (fun p h => (hpr p h).1)
    (fun p h => (mem_Icc.mp (hsub h)).1) hd
  exact key.trans (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (hB a S ha hcard hsub hpr eq budget)
      (hK a S ha hcard hsub hpr eq budget)) le_rfl) le_rfl)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1_H1_R1_H2_R1
