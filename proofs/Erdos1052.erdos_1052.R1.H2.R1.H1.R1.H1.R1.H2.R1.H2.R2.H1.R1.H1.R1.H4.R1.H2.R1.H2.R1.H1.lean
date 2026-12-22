import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1

/-! Odd binary exponents use one unit of the three-adic budget. Each shifted
prime that has an odd prime divisor congruent to two modulo three uses one
of the remaining seven units, by squarefreeness of the prime denominators. -/

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1

private theorem coefficient_coprime {r : ℕ} (hr : r.Prime) (ne : r ≠ 2) (h : r%3 = 2)
    (a : ℕ) : r.Coprime (2^(a+1)*(3^8*43)) :=
  ((Nat.coprime_primes hr Nat.prime_two).mpr ne).pow_right _ |>.mul_right
    ((((Nat.coprime_primes hr Nat.prime_three).mpr (by omega)).pow_right _).mul_right
       ((Nat.coprime_primes hr (by decide : Nat.Prime 43)).mpr (by omega)))

private theorem denominator_charge {a d : ℕ} {S : Finset ℕ}
    (bal : (2^a+1)*2^19*(∏ p ∈ S,(p+1))=2^(a+1)*(3^8*43)*(∏ p ∈ S,p))
    (hit : d ∣ ∏ p ∈ S,(p+1)) :
    d ∣ 2^(a+1)*(3^8*43)*(∏ p ∈ S,p) := by
  rw [←bal]
  exact hit.trans (Nat.dvd_mul_left _ _)

private theorem ternary_budget {a : ℕ} {S : Finset ℕ} (odd : Odd a)
    (prime : ∀p∈S,p.Prime ∧ p ≠ 3)
    (bal : (2^a+1)*2^19*(∏ p ∈ S,(p+1))=2^(a+1)*(3^8*43)*(∏ p ∈ S,p)) :
    (S.filter (fun p => p % 3 = 2)).card ≤ 7 := by
  let F := S.filter (fun p => p % 3 = 2)
  have each : (∏ _p ∈ F,(3:ℕ)) ∣ ∏ p ∈ F,(p+1) := by
    apply prod_dvd_prod_of_dvd
    intro p hp
    have := (mem_filter.mp hp).2
    omega
  rw [prod_const] at each
  have divs := each.trans (prod_dvd_prod_of_subset F S (fun p => p+1) (filter_subset ..))
  have seed : 3 ∣ 2^a+1 := by simpa using odd.nat_add_dvd_pow_add_pow 2 1
  have both := Nat.mul_dvd_mul seed divs
  have extra := both.trans (Nat.dvd_mul_right ((2^a+1)*(∏p∈S,(p+1))) (2^19))
  have left : 3^(F.card+1) ∣ (2^a+1)*2^19*(∏p∈S,(p+1)) := by
    simpa only [pow_succ,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using extra
  rw [bal] at left
  have grouped : 3^(F.card+1) ∣ 3^8*((2^(a+1)*43)*(∏ p ∈ S,p)) := by
    simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using left
  have cp : Nat.Coprime 3 ((2^(a+1)*43)*(∏p∈S,p)) :=
    ((((by decide : Nat.Coprime 3 2).pow_right _).mul_right (by decide : Nat.Coprime 3 43)).mul_right
      (Nat.Coprime.prod_right fun p hp =>
          (Nat.coprime_primes Nat.prime_three (prime p hp).1).mpr (prime p hp).2.symm))
  have le := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (3:ℕ))).mp
    ((cp.pow_left _).dvd_of_dvd_mul_right grouped)
  change F.card ≤ 7
  omega

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
  classical
  let mixed (p : ℕ) : Prop := ∃ r ∈ (p + 1).primeFactors, r ≠ 2 ∧ r % 3 = 2
  intro a S odd prime bal
  have squarefree : Squarefree (∏p∈S,p) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp q hq diff
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (prime _ hp).1 (prime _ hq).1).mpr diff)
    · intro p hp
      exact (Nat.prime_iff.mp (prime _ hp).1).squarefree
  let f (p : ℕ) := if h : mixed p then h.choose else 0
  have info {p : ℕ} (hp : mixed p) :
      (f p).Prime ∧ f p ∣ p+1 ∧ f p ≠ 2 ∧ f p % 3 = 2 := by
    simp only [f,dif_pos hp]
    obtain ⟨m,ne,mod⟩ := hp.choose_spec
    exact ⟨(Nat.mem_primeFactors.mp m).1,(Nat.mem_primeFactors.mp m).2.1,ne,mod⟩
  let F := S.filter (fun p => p%3=2)
  have into : Set.MapsTo f (S.filter mixed) F := by
    intro p hp
    obtain ⟨mp,w⟩ := mem_filter.mp hp
    obtain ⟨rp,rd,ne,mod⟩ := info w
    have rhs := denominator_charge bal (rd.trans (dvd_prod_of_mem (fun v : ℕ => v+1) mp))
    have inside := (coefficient_coprime rp ne mod a).dvd_of_dvd_mul_left rhs
    obtain ⟨t,mt,rt⟩ := ((Nat.prime_iff.mp rp).dvd_finsetProd_iff (S:=S) id).mp inside
    have same := (Nat.prime_dvd_prime_iff_eq rp (prime _ mt).1).mp rt
    exact mem_filter.mpr ⟨same.symm ▸ mt,mod⟩
  have inj : Set.InjOn f (S.filter mixed) := by
    intro p hp t ht equal
    obtain ⟨mp,wp⟩ := mem_filter.mp hp
    obtain ⟨mt,wt⟩ := mem_filter.mp ht
    obtain ⟨rp,dp,ne,mod⟩ := info wp
    have dt : f p ∣ t+1 := equal ▸ (info wt).2.1
    by_contra diff
    have sub : ({p,t} : Finset ℕ) ⊆ S := by
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | h
      · exact mp
      · simpa only [Finset.mem_singleton.mp h] using mt
    have twice : f p*f p ∣ ∏v∈({p,t}:Finset ℕ),(v+1) := by
      simpa [diff] using Nat.mul_dvd_mul dp dt
    have rhs := denominator_charge bal
      (twice.trans (prod_dvd_prod_of_subset _ _ (fun v => v+1) sub))
    exact (rp.coprime_iff_not_dvd.mp (coefficient_coprime rp ne mod a))
      (squarefree.dvd_of_squarefree_of_mul_dvd_mul_left rhs)
  exact (card_le_card_of_injOn f into inj).trans (ternary_budget odd prime bal)
