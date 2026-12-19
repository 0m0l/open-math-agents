import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R2

/-! An Aurifeuillean factorization restricts all odd divisors of the binary exponent.
This extends the observation for nine kernels and the full index in desk note 228900. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R2.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R2.H2
-- Credit: @Pasx71

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R2_H2_R2


private theorem seed_dvd {a d : ℕ} (ha : a%4=2) (hd : d ∣ a/2) : 4^d+1 ∣ 2^a+1 := by
  obtain ⟨k,hk⟩ := hd
  have ho : Odd (a/2) := ⟨a/4,by omega⟩
  rw [hk] at ho
  have ko := (Nat.odd_mul.mp ho).2
  have he : a=(2*d)*k := by
    calc a = 2*(a/2) := by omega
         _ = (2*d)*k := by rw [hk]; ring
  rw [he,pow_mul,pow_mul,show (2:ℕ)^2=4 by decide]
  have powdiv := Odd.nat_add_dvd_pow_add_pow (x:=(4:ℕ)^d) (y:=1) ko
  simpa only [one_pow] using powdiv

private theorem periodic (z t j d : ℕ) (h : 2^t ≡ 1 [MOD z]) :
    2^(t*j+d) ≡ 2^d [MOD z] := by
  rw [pow_add,pow_mul]
  simpa only [one_pow,one_mul] using (h.pow j).mul (Nat.ModEq.refl (2^d))

private theorem residue {a z t : ℕ} (ht : 0<t) (h4 : 4 ∣ t) (hp : 2^t ≡ 1 [MOD z])
    (ha : a%4=2) (hd : z ∣ 2^a+1) :
    ∃ i : Fin t, i.val=a%t ∧ i.val%4=2 ∧ (2^i.val+1)%z=0 := by
  refine ⟨⟨a%t,Nat.mod_lt _ ht⟩,rfl,?_,?_⟩
  · simpa only [Nat.mod_mod_of_dvd _ h4] using ha
  · have h := periodic z t (a/t) (a%t) hp
    rw [show t*(a/t)+(a%t)=a by simpa only [Nat.add_comm] using Nat.mod_add_div a t] at h
    have ha' : (2^a+1)%z=0 := Nat.mod_eq_zero_of_dvd hd
    change (2^(a%t)+1)%z=0
    have he : (2^(a%t)+1)%z = (2^a+1)%z := (h.add (Nat.ModEq.refl 1)).symm
    exact Eq.trans he ha'

set_option maxRecDepth 16384 in
private theorem only_five {a z : ℕ} (ha : a%4=2) (h20 : a%20≠10)
    (Z : z ∈ ({23,37,41,53,61,71,79,83,97,137,139,157,173,199,229,331} : Finset ℕ))
    (source : ∀ q : ℕ, q.Prime → q ∣ 2^a+1 → q%3=2 → q=5 ∨ q=z) :
    ∀ q : ℕ, q.Prime → q ∣ 2^a+1 → q%3=2 → q=5 := by
  have upper : z ≤ 331 := by
    simp only [mem_insert,mem_singleton] at Z; omega
  have no (d q : ℕ) (hp : q.Prime) (hq : 331 < q) (hm : q%3=2)
      (hc : q ∣ 4^d+1) : ¬ d ∣ a/2 := by
    intro h
    have := source q hp (hc.trans (seed_dvd ha h)) hm
    omega
  have h13 := no 13 1613 (by norm_num) (by decide) (by decide) (by decide)
  have h17 := no 17 953 (by norm_num) (by decide) (by decide) (by decide)
  have h43 := no 43 500177 (by norm_num) (by decide) (by decide) (by decide)
  intro q hp hd hm
  rcases source q hp hd hm with h|hz
  · exact h
  subst q
  exfalso
  have hcases : z=23 ∨ z=41 ∨ z=53 ∨ z=71 ∨ z=83 ∨ z=137 ∨ z=173 := by
    simp only [mem_insert,mem_singleton] at Z; omega
  rcases hcases with h|h|h|h|h|h|h <;> subst z
  · obtain ⟨i,hi,h4,hzero⟩ := residue (t:=44) (by decide) (by decide) (by decide) ha hd
    exact (by decide : ∀ j : Fin 44, j.val%4=2 → (2^j.val+1)%23≠0) i h4 hzero
  · obtain ⟨i,hi,h4,hzero⟩ := residue (t:=20) (by decide) (by decide) (by decide) ha hd
    have hj := (by decide : ∀ j : Fin 20, (2^j.val+1)%41=0 → 5∣j.val) i hzero
    omega
  · obtain ⟨i,hi,h4,hzero⟩ := residue (t:=52) (by decide) (by decide) (by decide) ha hd
    have hj := (by decide : ∀ j : Fin 52, (2^j.val+1)%53=0 → 13∣j.val) i hzero
    omega
  · obtain ⟨i,hi,h4,hzero⟩ := residue (t:=140) (by decide) (by decide) (by decide) ha hd
    exact (by decide : ∀ j : Fin 140, j.val%4=2 → (2^j.val+1)%71≠0) i h4 hzero
  · obtain ⟨i,hi,h4,hzero⟩ := residue (t:=164) (by decide) (by decide) (by decide) ha hd
    exact (by decide : ∀ j : Fin 164, j.val%4=2 → (2^j.val+1)%83≠0) i h4 hzero
  · obtain ⟨i,hi,h4,hzero⟩ := residue (t:=68) (by decide) (by decide) (by decide) ha hd
    have hj := (by decide : ∀ j : Fin 68, (2^j.val+1)%137=0 → 17∣j.val) i hzero
    omega
  · obtain ⟨i,hi,h4,hzero⟩ := residue (t:=172) (by decide) (by decide) (by decide) ha hd
    have hj := (by decide : ∀ j : Fin 172, (2^j.val+1)%173=0 → 43∣j.val) i hzero
    omega

-- Aurifeuillean factorization of 4^d+1 for odd d=2k+1.
private theorem factorization (k : ℕ) :
    (2^(2*k+1)+1-2^(k+1))*(2^(2*k+1)+1+2^(k+1)) = (4:ℕ)^(2*k+1)+1 := by
  let x : ℕ := 2^(2*k+1)
  let y : ℕ := 2^(k+1)
  have hy : y ≤ x := Nat.pow_le_pow_right (by decide) (by omega)
  have hadd : x+1-y+y=x+1 := Nat.sub_add_cancel (by omega)
  have hy2 : y^2=2*x := by
    change ((2:ℕ)^(k+1))^2=2*2^(2*k+1)
    rw [←pow_mul,show (k+1)*2=(2*k+1)+1 by omega,pow_succ]
    ac_rfl
  have hx2 : (4:ℕ)^(2*k+1)=x^2 := by
    change ((2:ℕ)^2)^(2*k+1)=(2^(2*k+1))^2
    rw [←pow_mul,←pow_mul,Nat.mul_comm 2]
  change (x+1-y)*(x+1+y)=4^(2*k+1)+1
  rw [hx2]
  nlinarith only [hy2,congrArg (fun v : ℕ => v*(x+1+y)) hadd]

-- Apply the factorization to every divisor of the odd part of the index.
theorem divisors_one_or_three {a : ℕ} (ha : a%4=2)
    (hex : ∀ m : ℕ, m%3=2 → ∃ p, p.Prime ∧ p∣m ∧ p%3=2)
    (hs : ∀ p : ℕ, p.Prime → p∣2^a+1 → p%3=2 → p=5) :
    ∀ d : ℕ, d ∣ a/2 → d%8=1 ∨ d%8=3 := by
  intro d hd
  have isodd : Odd (a/2) := ⟨a/4,by omega⟩
  obtain ⟨k,hk⟩ := isodd.of_dvd_nat hd
  let x : ℕ := 2^(2*k+1)
  let y : ℕ := 2^(k+1)
  have eqd : d=2*k+1 := by omega
  have prod := factorization k
  change (x+1-y)*(x+1+y)=4^(2*k+1)+1 at prod
  have seed := seed_dvd ha hd
  rw [eqd,←prod] at seed
  have bar (v : ℕ) (hdiv : v ∣ 2^a+1) (h3 : v%3=2) (h5 : ¬5 ∣ v) : False := by
    obtain ⟨p,hp,hpv,hp3⟩ := hex v h3
    have h := hs p hp (hpv.trans hdiv) hp3
    exact h5 (h ▸ hpv)
  have Yle : y ≤ x := Nat.pow_le_pow_right (by decide) (by omega)
  by_contra hbad
  have hcases : k%4=2 ∨ k%4=3 := by omega
  rcases hcases with h|h
  · have hx := periodic 15 8 (k/4) 5 (by decide)
    have hy := periodic 15 4 (k/4) 3 (by decide)
    rw [show 8*(k/4)+5=2*k+1 by omega] at hx
    rw [show 4*(k/4)+3=k+1 by omega] at hy
    change x%15=2 at hx
    change y%15=8 at hy
    exact bar (x+1+y) ((dvd_mul_left _ _).trans seed) (by omega) (by omega)
  · have hx := periodic 15 8 (k/4) 7 (by decide)
    have hy := periodic 15 4 (k/4) 4 (by decide)
    rw [show 8*(k/4)+7=2*k+1 by omega] at hx
    rw [show 4*(k/4)+4=k+1 by omega] at hy
    change x%15=8 at hx
    change y%15=1 at hy
    exact bar (x+1-y) ((dvd_mul_right _ _).trans seed) (by omega) (by omega)

private theorem repeated_if_three {n q : ℕ} (hn : n ≠ 0) (h5 : 5 ∣ n)
    (h9 : ¬9 ∣ n) (h25 : ¬25 ∣ n)
    (balance : ∏ p ∈ n.primeFactors, (1+p^n.factorization p) = 2*n)
    (hq : q.Prime) (hd : q ∣ n) (hne : q ≠ 5) (hm : q % 3 = 2) : q^2 ∣ n := by
  have simple {p : ℕ} (hp : p.Prime) (h : p ∣ n) (hs : ¬p^2 ∣ n) : n.factorization p = 1 := by
    have lo := (hp.dvd_iff_one_le_factorization hn).mp h
    have hi := mt (hp.pow_dvd_iff_le_factorization hn).mpr hs
    omega
  by_contra hh
  have eq5 := simple (by norm_num : Nat.Prime 5) h5 h25
  have eqq := simple hq hd hh
  let f (p : ℕ) := 1+p^n.factorization p
  have sub : ({q,5} : Finset ℕ) ⊆ n.primeFactors := by
    simp only [insert_subset_iff,singleton_subset_iff,Nat.mem_primeFactors]
    exact ⟨⟨hq,hd,hn⟩,by norm_num,h5,hn⟩
  have dvdP := Finset.prod_dvd_prod_of_subset _ _ f sub
  rw [prod_pair hne] at dvdP
  change _ ∣ ∏ p ∈ n.primeFactors, (1+p^n.factorization p) at dvdP
  rw [balance] at dvdP
  have d1 : 3 ∣ f q := by dsimp [f]; rw [eqq,pow_one]; omega
  have d2 : 3 ∣ f 5 := by dsimp [f]; rw [eq5]; decide
  have d9 : 3*3 ∣ 2*n := (mul_dvd_mul d1 d2).trans dvdP
  omega


theorem divisor_restriction {n z : ℕ} (hn : n≠0)
    (balance : ∏ p ∈ n.primeFactors, (1+p^n.factorization p)=2*n)
    (Z : z ∈ ({23,37,41,53,61,71,79,83,97,137,139,157,173,199,229,331} : Finset ℕ))
    (hu : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=z)
    (ha : padicValNat 2 n %4=2) (h20 : padicValNat 2 n %20≠10)
    (hex : ∀ m : ℕ, m%3=2 → ∃ p, p.Prime ∧ p∣m ∧ p%3=2) :
    ∀ d : ℕ, d ∣ (padicValNat 2 n)/2 → d%8=1 ∨ d%8=3 := by
  let a := padicValNat 2 n
  have h2 : 2 ∣ n := by
    apply (Nat.prime_two.dvd_iff_one_le_factorization hn).mpr
    rw [Nat.factorization_def n Nat.prime_two]
    omega
  have factor : 2^a+1 ∣ 2*n := by
    rw [← balance]
    have part := dvd_prod_of_mem (fun p => 1+p^n.factorization p)
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,hn⟩)
    simpa only [Nat.factorization_def n Nat.prime_two, Nat.add_comm] using part
  have oddseed : ¬2 ∣ 2^a+1 := by
    have nz : a≠0 := by change padicValNat 2 n≠0; omega
    have de := dvd_pow_self 2 nz
    omega
  have enters (q : ℕ) (hq : q.Prime) (hd : q∣2^a+1) : q∣n := by
    rcases hq.dvd_mul.mp (hd.trans factor) with h|h
    · have he := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h
      exact (oddseed (he ▸ hd)).elim
    · exact h
  have far : 5<z := by simp only [mem_insert,mem_singleton] at Z; omega
  have small (p : ℕ) (hp : p.Prime) (h2p : p≠2) (hle : p≤5) : ¬p^2∣n := by
    intro h
    have he := (hu p).mp ⟨hp,h2p,h⟩
    omega
  have h9 := small 3 (by norm_num) (by decide) (by decide)
  have h25 := small 5 (by norm_num) (by decide) (by decide)
  have hs5 : 5 ∣ 2^a+1 := seed_dvd (d:=1) ha (one_dvd _)
  have hn5 := enters 5 (by norm_num) hs5
  apply divisors_one_or_three ha hex
  apply only_five ha h20 Z
  intro q hp hd hm
  by_cases h : q=5
  · exact Or.inl h
  have hq2 : q≠2 := by rintro rfl; exact oddseed hd
  exact Or.inr ((hu q).mp ⟨hp,hq2,repeated_if_three hn hn5 h9 h25 balance hp (enters q hp hd) h hm⟩)

private theorem combine {a X Y : ℕ} (ha : a%4=2)
    (hclass : ∀ d : ℕ, d ∣ a/2 → d%8=1 ∨ d%8=3)
    (hX : ∀ d : ℕ, d ∣ a/2 → (∀ p : ℕ, p.Prime → p∣d → p%8=1) → d≤X)
    (hY : ∀ d : ℕ, d ∣ a/2 → (∀ p : ℕ, p.Prime → p∣d → p%8=3) → d≤Y) :
    a ≤ 2*(X*Y) := by
  let m := a/2
  let f (p : ℕ) := p^m.factorization p
  let T := m.primeFactors.filter (fun p => p%8=1)
  let U := m.primeFactors.filter (fun p => ¬p%8=1)
  let x := ∏ p ∈ T, f p
  let y := ∏ p ∈ U, f p
  have hn : m≠0 := by dsimp [m]; omega
  have xy : x*y=m := by
    dsimp only [x,y,T,U]
    rw [Finset.prod_filter_mul_prod_filter_not]
    simpa [f,Finsupp.prod,Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
  have xd : x ∣ m := ⟨y,xy.symm⟩
  have yd : y ∣ m := ⟨x,by rw [Nat.mul_comm]; exact xy.symm⟩
  have support {V : Finset ℕ} (hV : V⊆m.primeFactors) {q : ℕ} (hq : q.Prime)
      (hd : q ∣ ∏ p ∈ V, f p) : q ∈ V := by
    induction V using Finset.induction_on with
    | empty =>
      rw [prod_empty] at hd
      exact (hq.not_dvd_one hd).elim
    | @insert t V ht ih =>
      rw [prod_insert ht] at hd
      rcases hq.dvd_mul.mp hd with hqt|hVd
      · have htPrime := Nat.prime_of_mem_primeFactors (hV (mem_insert_self t V))
        have he := (Nat.prime_dvd_prime_iff_eq hq htPrime).mp
          (hq.dvd_of_dvd_pow (show q ∣ t^m.factorization t from hqt))
        exact mem_insert.mpr (Or.inl he)
      · exact mem_insert_of_mem (ih (fun _ hi => hV (mem_insert_of_mem hi)) hVd)
  have xb := hX x xd fun q hq hd => (mem_filter.mp (support (filter_subset _ _) hq hd : q∈T)).2
  have yb := hY y yd fun q hq hd => by
    have hu := mem_filter.mp (support (filter_subset _ _) hq hd : q∈U)
    exact (hclass q (Nat.dvd_of_mem_primeFactors hu.1)).resolve_left hu.2
  have le := Nat.mul_le_mul xb yb
  rw [xy] at le
  dsimp [m] at le
  omega

-- Bound the divisors of the odd part supported on primes congruent to 1 modulo 8.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →
    z ∈ ({23, 37, 41, 53, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 229, 331} : Finset ℕ) →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (n.factorization z % 64 = 0 ∧ (z ∈ ({11, 17, 19, 23, 41, 53, 257} : Finset ℕ) → n.factorization z % 256 = 0)) →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    ∀ d : ℕ, d ∣ (padicValNat 2 n)/2 → (∀ p : ℕ, p.Prime → p∣d → p%8=1) → d≤A

-- Bound the divisors of the odd part supported on primes congruent to 3 modulo 8.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →
    z ∈ ({23, 37, 41, 53, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 229, 331} : Finset ℕ) →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (n.factorization z % 64 = 0 ∧ (z ∈ ({11, 17, 19, 23, 41, 53, 257} : Finset ℕ) → n.factorization z % 256 = 0)) →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    ∀ d : ℕ, d ∣ (padicValNat 2 n)/2 → (∀ p : ℕ, p.Prime → p∣d → p%8=3) → d≤A

section

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R2.H2 := by
  rintro ⟨X,hX⟩ ⟨Y,hY⟩
  refine ⟨2*(X*Y),?_⟩
  intro n hn z hz hZ huniq he h20 h28 ha
  have classes := divisor_restriction hn.2.ne' (prod_eq_two_mul hn) hZ huniq ha h20 exists_prime_mod3
  exact combine ha classes (hX n hn z hz hZ huniq he h20 h28 ha) (hY n hn z hz hZ huniq he h20 h28 ha)

end

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R2_H2_R2
