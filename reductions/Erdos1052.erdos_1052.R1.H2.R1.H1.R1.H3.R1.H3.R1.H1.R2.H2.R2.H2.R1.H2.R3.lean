import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1
import Mathlib

/-! Ordinary primes form disjoint chains under a choice of simple successor divisor.
Their reciprocal mass forces a numerical obstruction to the absence of 7. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1_H2_R3
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul prod_primeFactors_pow_self)

/-- In the unitary balance a prime occurring to the first power in n cannot
divide p+1 and r+1 for two distinct simple prime factors p,r. -/
theorem unique_parent {n p r q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hr : r ∈ n.primeFactors) (hq : q.Prime) (odd : q ≠ 2)
    (eqp : n.factorization p = 1) (eqr : n.factorization r = 1)
    (eqq : n.factorization q = 1) (qp : q ∣ p+1) (qr : q ∣ r+1) : p = r := by
  by_contra ne
  have h₁ : q ∣ 1 + p ^ n.factorization p := by simpa [eqp,add_comm] using qp
  have h₂ : q ∣ 1 + r ^ n.factorization r := by simpa [eqr,add_comm] using qr
  have high := le_fact_of_sq h.2.ne' hq odd (two_src h hp hr ne h₁ h₂)
  omega

/-- The reciprocal mass of a set of odd simple prime divisors is controlled
by the members whose successor has no divisor in that set. -/
theorem reciprocal_mass (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n) (S : Finset ℕ)
    (simple : ∀ p ∈ S, p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1) :
    ∑ p ∈ S, (1:ℚ)/(p-1:ℚ) ≤
      2 * ∑ p ∈ S.filter (fun p ↦ ∀ q ∈ S, ¬ q ∣ p+1), (1:ℚ)/(p-1:ℚ) := by
  classical
  let T := S.filter (fun p ↦ ∃ q ∈ S, q ∣ p+1)
  let w (p : ℕ) := (1:ℚ)/(p-1:ℚ)
  have pos (p) (hp : p ∈ S) : 1 < p := (Nat.prime_of_mem_primeFactors (simple p hp).1).one_lt
  have choose (p : ℕ) : p ∈ T → ∃ q ∈ S, q ∣ p+1 := fun hp ↦ (Finset.mem_filter.mp hp).2
  let child (p : ℕ) := if hp : p ∈ T then (choose p hp).choose else 0
  have spec (p) (hp : p ∈ T) : child p ∈ S ∧ child p ∣ p+1 := by
    simpa only [child,dif_pos hp] using (choose p hp).choose_spec
  have inc : T ⊆ S := fun _ hp ↦ (Finset.mem_filter.mp hp).1
  have inj : Set.InjOn child T := by
    intro p hp r hr eq
    obtain ⟨qp,dvp⟩ := spec p hp
    obtain ⟨_,dvr⟩ := spec r hr
    rw [← eq] at dvr
    exact unique_parent h (simple p (inc hp)).1 (simple r (inc hr)).1
      (Nat.prime_of_mem_primeFactors (simple _ qp).1) (simple _ qp).2.1
      (simple p (inc hp)).2.2 (simple r (inc hr)).2.2 (simple _ qp).2.2 dvp dvr
  have bound p (hp : p ∈ T) : 2 * w p ≤ w (child p) := by
    obtain ⟨hq,dv⟩ := spec p hp
    have primep := Nat.prime_of_mem_primeFactors (simple p (inc hp)).1
    have primeq := Nat.prime_of_mem_primeFactors (simple _ hq).1
    have even : 2 ∣ p+1 := by
      obtain ⟨k,hk⟩ := primep.odd_of_ne_two (simple p (inc hp)).2.1
      omega
    have m : 2 * child p ∣ p+1 :=
      (Nat.coprime_primes Nat.prime_two primeq).mpr (Ne.symm (simple _ hq).2.1) |>.mul_dvd_of_dvd_of_dvd even dv
    have ub := Nat.le_of_dvd (Nat.succ_pos _) m
    have a : (1:ℚ) < (p:ℚ) := by exact_mod_cast pos p (inc hp)
    have b : (1:ℚ) < (child p:ℚ) := by exact_mod_cast pos _ hq
    have cu : (2:ℚ)*child p ≤ (p:ℚ)+1 := by exact_mod_cast ub
    dsimp [w]
    have pp : (0:ℚ)<p-1 := by linarith
    have pq : (0:ℚ)<child p-1 := by linarith
    field_simp [pp,pq]
    linarith
  have sub : T.image child ⊆ S := by
    rintro _ hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    exact (spec p hp).1
  have cmp : 2*(∑ p ∈ T, w p) ≤ ∑ p ∈ S, w p := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ p ∈ T, w (child p) := Finset.sum_le_sum bound
      _ = ∑ q ∈ T.image child, w q := (Finset.sum_image inj).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub fun p hp _ ↦ by
        have : (1:ℚ) < p := by exact_mod_cast pos p hp
        exact div_nonneg zero_le_one (by linarith)
  have part := Finset.sum_filter_add_sum_filter_not S (fun p ↦ ∃ q ∈ S, q ∣ p+1) w
  simp only [not_exists, not_and] at part
  change ∑ p ∈ S, w p ≤ 2*_
  change (∑ p ∈ T, w p) + _ = _ at part
  simpa only [not_forall] using (show ∑ p ∈ S, w p ≤
    2 * ∑ p ∈ S.filter (fun p ↦ ∀ q, ∀ _ : q ∈ S, ¬ q ∣ p+1), w p by linarith only [part, cmp])


private theorem prod_bound (S : Finset ℕ) (x : ℕ → ℚ) (hx : ∀ p, 0 ≤ x p) :
    (∏ p ∈ S, (1+x p)) * (1-∑ p ∈ S, x p) ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [Finset.prod_insert hp, Finset.sum_insert hp]
    have hS : 0 ≤ ∑ j ∈ S, x j := Finset.sum_nonneg fun j _ ↦ hx j
    have hP : 0 ≤ ∏ j ∈ S, (1+x j) := Finset.prod_nonneg fun j _ ↦ by linarith [hx j]
    have le : (1+x p)*(1-(x p + ∑ j ∈ S, x j)) ≤ 1-∑ j ∈ S, x j := by
      nlinarith [mul_nonneg (hx p) hS, sq_nonneg (x p)]
    exact (show _ ≤ _ from by simpa only [mul_left_comm,mul_assoc,mul_comm] using
      mul_le_mul_of_nonneg_left le hP).trans ih

theorem ordinary_lower (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n)
    (support : ∀ p, p ∈ ({17,29}:Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (h3 : n.factorization 3 = 1) (h5 : n.factorization 5 = 1) (h2 : 4 ≤ n.factorization 2) :
    let S := n.primeFactors \ ({2,3,5,17,29}:Finset ℕ)
    (1:ℚ)/7 < ∑ p ∈ S, (1:ℚ)/(p-1:ℚ) := by
  classical
  let C : Finset ℕ := {2,3,5,17,29}
  let S := n.primeFactors \ C
  let F (p : ℕ) : ℚ := 1+1/(p:ℚ)^n.factorization p
  have hp (p) (hpc : p ∈ ({17,29}:Finset ℕ)) : 2 ≤ n.factorization p :=
    ((support p).mp hpc).1.pow_dvd_iff_le_factorization h.2.ne' |>.mp ((support p).mp hpc).2.2
  have h17 := hp 17 (by decide)
  have h29 := hp 29 (by decide)
  have cm : C ⊆ n.primeFactors := by
    intro p inp
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at inp
    rcases inp with rfl | rfl | rfl | rfl | rfl <;> omega
  have ordinary p (ps : p ∈ S) : n.factorization p = 1 := by
    obtain ⟨pf,pc⟩ := Finset.mem_sdiff.mp ps
    have prime := Nat.prime_of_mem_primeFactors pf
    have hh := fact_pos pf
    by_contra ne
    have sq := (prime.pow_dvd_iff_le_factorization h.2.ne').mpr (show 2 ≤ n.factorization p by omega)
    have nc : p ≠ 2 := fun eq ↦ pc (by simp [C,eq])
    have keys := (support p).mpr ⟨prime,nc,sq⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at keys
    rcases keys with rfl | rfl <;> simp [C] at pc
  have full : ∏ p ∈ n.primeFactors, F p = 2 := by
    have hnum : ∏ p ∈ n.primeFactors, (1+(p:ℚ)^n.factorization p) = 2*n := by
      exact_mod_cast prod_eq_two_mul h
    have hden : ∏ p ∈ n.primeFactors, ((p:ℚ)^n.factorization p) = n := by
      exact_mod_cast prod_primeFactors_pow_self h.2.ne'
    have quot (p) (pf : p ∈ n.primeFactors) :
        F p = (1+(p:ℚ)^n.factorization p) / (p:ℚ)^n.factorization p := by
      have z : (0:ℚ)<p := by exact_mod_cast (Nat.prime_of_mem_primeFactors pf).pos
      dsimp [F]; field_simp; ring
    rw [Finset.prod_congr rfl quot, Finset.prod_div_distrib,hnum,hden]
    exact mul_div_cancel_right₀ _ (by exact_mod_cast h.2.ne')
  have split : (∏ p ∈ S, F p) * (∏ p ∈ C,F p) = 2 :=
    (Finset.prod_sdiff cm).trans full
  have upper (p k : ℕ) (po : 1 ≤ p) (hk : k ≤ n.factorization p) : F p ≤ 1+1/(p:ℚ)^k := by
    dsimp [F]
    have hpq : (1:ℚ) ≤ p := by exact_mod_cast po
    exact add_le_add_right (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hpq hk)) _
  have core : ∏ p ∈ C,F p ≤ (17/16:ℚ)*(4/3)*(6/5)*(290/289)*(842/841) := by
    have eval : ∏ p ∈ C, F p = F 2 * (F 3 * (F 5 * (F 17 * F 29))) := by norm_num [C]
    rw [eval]
    have b2 := upper 2 4 (by decide) h2
    have b3 := upper 3 1 (by decide) h3.ge
    have b5 := upper 5 1 (by decide) h5.ge
    have b17 := upper 17 2 (by decide) h17
    have b29 := upper 29 2 (by decide) h29
    norm_num at b2 b3 b5 b17 b29
    have pos p : 0 ≤ F p := by dsimp [F]; positivity
    calc
      _ ≤ (17/16:ℚ)*((4/3)*((6/5)*((290/289)*(842/841)))) := by gcongr
      _ = _ := by norm_num
  have posF : 0 ≤ ∏ p ∈ S,F p := Finset.prod_nonneg fun p _ ↦ by dsimp [F]; positivity
  have lower : (7:ℚ)/6 < ∏ p ∈ S,F p := by
    have hb := mul_le_mul_of_nonneg_left core posF
    rw [split] at hb
    linarith only [hb]
  have pform : ∏ p ∈ S,F p = ∏ p ∈ S, (1+1/(p:ℚ)) := by
    apply Finset.prod_congr rfl
    intro p hp
    simp [F,ordinary p hp]
  have sumle : ∑ p ∈ S, (1:ℚ)/p ≤ ∑ p ∈ S, (1:ℚ)/(p-1:ℚ) := by
    apply Finset.sum_le_sum
    intro p ps
    have pp : (1:ℚ)<p := by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp ps).1).one_lt
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  change (1:ℚ)/7 < ∑ p ∈ S, (1:ℚ)/(p-1:ℚ)
  by_contra! small
  have lo : (6:ℚ)/7 ≤ 1-∑ p ∈ S, (1:ℚ)/p := by linarith
  rw [pform] at lower posF
  have lim := prod_bound S (fun p ↦ (1:ℚ)/p) (fun p ↦ by positivity)
  have cmp := mul_le_mul_of_nonneg_left lo posF
  linarith only [lim, cmp,lower]


private theorem terminal_data (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
    (support : ∀ p, p ∈ ({17,29}:Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (h3 : n.factorization 3 = 1) (h5 : n.factorization 5 = 1)
    (phase : padicValNat 2 (n.factorization 17) = 1)
    (residue : ∀ p ∈ n.primeFactors, p%3=2 → n.factorization p%2=1 → p=5) :
    let S := n.primeFactors \ ({2,3,5,17,29}:Finset ℕ)
    (∀ p ∈ S, p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1) ∧
    (∀ p ∈ S.filter (fun p ↦ ∀ q ∈ S, ¬q ∣ p+1),
      p.Prime ∧ 5 < p ∧ p%3=1 ∧ (p+1).primeFactors ⊆ {2,17,29}) := by
  classical
  let C : Finset ℕ := {2,3,5,17,29}
  let S := n.primeFactors \ C
  have simple p (hp : p ∈ S) : p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1 := by
    obtain ⟨pf,pc⟩ := Finset.mem_sdiff.mp hp
    have h2 : p ≠ 2 := fun e ↦ pc (by simp [C,e])
    refine ⟨pf,h2,?_⟩
    have h := fact_pos pf
    by_contra ne
    have pr := Nat.prime_of_mem_primeFactors pf
    have sq := (pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (show 2 ≤ n.factorization p by omega)
    have hs := (support p).mpr ⟨pr,h2,sq⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl <;> simp [C] at pc
  have m17 := (support 17).mp (by decide)
  have e17 := (m17.1.pow_dvd_iff_le_factorization hn.2.ne').mp m17.2.2
  let b := n.factorization 17
  have nz : b ≠ 0 := by dsimp [b]; omega
  have val : b.factorization 2 = 1 := (fact2_eq b).trans phase
  have d2 : 2 ∣ b := by
    have := (Nat.prime_two.pow_dvd_iff_le_factorization nz).mpr val.ge
    simpa using this
  have d4 : ¬4 ∣ b := by
    intro dv
    have hi := (Nat.prime_two.pow_dvd_iff_le_factorization nz).mp (show 2^2 ∣ b from dv)
    omega
  have eb : b = 4*(b/4)+2 := by omega
  have five : 5 ∣ 1+17^b := by
    conv_rhs => rw [eb,pow_add,pow_mul]
    have pow1 : (17^4)^(b/4) ≡ 1 [MOD 5] := by
      simpa using (show 17^4 ≡ 1 [MOD 5] by decide).pow (b/4)
    have eq := (Nat.ModEq.refl 1).add (pow1.mul (show 17^2 ≡ 4 [MOD 5] by decide))
    exact Nat.dvd_of_mod_eq_zero eq
  have pf17 : 17 ∈ n.primeFactors := by
    rw [← Nat.support_factorization,Finsupp.mem_support_iff]; omega
  have pf5 : 5 ∈ n.primeFactors := by
    rw [← Nat.support_factorization,Finsupp.mem_support_iff,h5]; decide
  refine ⟨simple,?_⟩
  intro p hp
  obtain ⟨ps,root⟩ := Finset.mem_filter.mp hp
  obtain ⟨pf,nt,ep⟩ := simple p ps
  have pc : p ∉ C := (Finset.mem_sdiff.mp ps).2
  have pr := Nat.prime_of_mem_primeFactors pf
  have n3 : p ≠ 3 := fun e ↦ pc (by simp [C,e])
  have n5 : p ≠ 5 := fun e ↦ pc (by simp [C,e])
  have n17 : p ≠ 17 := fun e ↦ pc (by simp [C,e])
  have pl : 5 < p := by
    by_contra! le
    interval_cases p <;> norm_num at *
  have mod3 : p%3=1 := by
    have nzero : p%3≠0 := fun h ↦ n3 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) pr).mp (Nat.dvd_of_mod_eq_zero h)).symm
    have ntwo : p%3≠2 := fun h ↦ n5 (residue p pf h (by rw [ep]))
    omega
  refine ⟨pr,pl,mod3,?_⟩
  intro q hq
  have qp := Nat.prime_of_mem_primeFactors hq
  have qdiv := Nat.dvd_of_mem_primeFactors hq
  by_cases two : q=2
  · simp [two]
  have srcp : q ∣ 1+p^n.factorization p := by simpa [ep,add_comm] using qdiv
  have qn := dvd_of_dvd_two_mul (cop2 qp two) (dvd_two_mul_of_src hn pf srcp)
  have qf := Nat.mem_primeFactors.mpr ⟨qp,qn,hn.2.ne'⟩
  have key : q ∈ C := by
    by_contra no
    exact root q (Finset.mem_sdiff.mpr ⟨qf,no⟩) qdiv
  simp only [C,Finset.mem_insert,Finset.mem_singleton] at key
  rcases key with e | e | e | e | e
  · simp [e]
  · subst q
    have alt : 3 ∣ 1 + 5^n.factorization 5 := by rw [h5]; decide
    have bad := le_fact_of_sq hn.2.ne' (by decide : Nat.Prime 3) (by decide)
      (two_src hn pf pf5 n5 srcp alt)
    omega
  · subst q
    have bad := le_fact_of_sq hn.2.ne' (by decide : Nat.Prime 5) (by decide)
      (two_src hn pf pf17 n17 srcp five)
    omega
  · simp [e]
  · simp [e]

/-- A numerical sieve for terminal primes. The geometric tails converge because
the successor is supported on the fixed primes 2, 17, 29. -/
def H1 : Prop := ∀ T : Finset ℕ,
  (∀ p ∈ T, p.Prime ∧ 7 < p ∧ p%3=1 ∧ (p+1).primeFactors ⊆ {2,17,29}) →
  ∑ p ∈ T, (1:ℚ)/(p-1:ℚ) ≤ 1/14

/-- The remaining dyadic bound has a forced factor 7 and a quantitative
lower bound on the mass of ordinary primes without an ordinary child. -/
def H2 : Prop :=
  ∃A : ℕ, ∀n : ℕ,
    let a:=padicValNat 2 n
    let s:=padicValNat 2 (n.factorization 17)
    Erdos1052.IsUnitaryPerfect n → (∀p,p∈({17,29}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
    n.factorization 3=1 → a%8=4 → s=1 → 1024∣n.factorization 29 → n.factorization 5=1 →
    (∀p∈n.primeFactors,p%3=2 → n.factorization p%2=1 → p=5) → ¬5∣a → (¬5∣n.factorization 17 ∧ ¬29∣n.factorization 17) →
    (∀c∈({17,29}:Finset ℕ),∃r∈n.primeFactors,r∉({2,3,5,17,29}:Finset ℕ) ∧ r%3=1 ∧ n.factorization r=1 ∧ Odd ((r+1).factorization c)) → (∀d∈([9,11,13,15,17,19,21,25,29,35,49,59,71,79,103,111,129,163,181,215,219,259,265,271]:List ℕ),¬d∣a) → let S := (n.primeFactors \ ({2,3,5,17,29}:Finset ℕ))
    7∣n → (1:ℚ)/14 < ∑ p ∈ S.filter (fun p ↦ ∀ q ∈ S, ¬ q∣p+1), (1:ℚ)/(p-1:ℚ) → a≤A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1.H2 := by
  intro sieve hbound
  obtain ⟨A,applyA⟩ := hbound
  refine ⟨A,?_⟩
  intro n
  dsimp only
  intro hn support h3 ha hs h29 h5 res u5 s1729 supply avoid
  let S := n.primeFactors \ ({2,3,5,17,29}:Finset ℕ)
  let T := S.filter (fun p ↦ ∀ q ∈ S, ¬q ∣ p+1)
  obtain ⟨simple,roots⟩ := terminal_data n hn support h3 h5 hs res
  have mass := reciprocal_mass n hn S simple
  have h2 : 4 ≤ n.factorization 2 := by rw [fact2_eq]; omega
  have low := ordinary_lower n hn support h3 h5 h2
  change (1:ℚ)/7 < ∑ p ∈ S, (1:ℚ)/(p-1:ℚ) at low
  change _ ≤ 2 * ∑ p ∈ T, (1:ℚ)/(p-1:ℚ) at mass
  have lowT : (1:ℚ)/14 < ∑ p ∈ T, (1:ℚ)/(p-1:ℚ) := by linarith only [low,mass]
  have seven : 7 ∣ n := by
    by_contra no
    apply (not_le.mpr lowT)
    apply sieve T
    intro p pt
    obtain ⟨pr,gt,mod3,smooth⟩ := roots p pt
    have ne : p ≠ 7 := by
      intro e
      have ps := (Finset.mem_filter.mp pt).1
      exact no (e ▸ Nat.dvd_of_mem_primeFactors (simple p ps).1)
    exact ⟨pr,by omega,mod3,smooth⟩
  exact applyA n hn support h3 ha hs h29 h5 res u5 s1729 supply avoid seven lowT

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1_H2_R3
