import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H1_R1
import Mathlib.NumberTheory.Multiplicity

/-! Arithmetic restrictions and residual balance equations in the repeated-257 branch of Erdős 1052. -/

/-
# Arithmetic restrictions for a repeated prime 257 with 5 present

We connect PR #45660's unique dyadic source to the full balance. A prime
divisor of the 257-source and the unique supplier of 3 exclude the first nine
possible positive two-adic valuations of the 257-exponent. A fixed cofactor
of 2^2056+1 then forces the dyadic seed to contribute exactly one 257.

The support estimates use the formal prime-path bounds from the accepted
ancestor, based on S. W. Graham's method for unitary perfect numbers.
The resulting inequalities apply to every hypothetical solution in this step.
-/

/- Two bounds and an exact valuation formula for the weight of 257 allocated
to the dyadic source. Both sources and their uniqueness are from PR #45660. -/
namespace OMA.Weight257
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1 (source_unique unique_allocation dyadic_index)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

theorem dyadic_limits {a e i j : ℕ} {P X : Finset ℕ}
    (pr : ∀ p∈P, p.Prime ∧ p≠2 ∧ p≠257)
    (E : (2^a+1)*(257^e+1)*(∏ p∈P,(p+1))=2^(a+1)*257^e*(∏ p∈P,p))
    (sub : X⊆P)
    (eq : (2^a+1)*(∏ p∈X,(p+1))=2^i*257^j*(∏ p∈X,p)) :
    j≤e ∧ 8*j≤a := by
  obtain ⟨Z,zP,k,l,k',l',ez,ec,kt,lt,_⟩ := unique_allocation pr E
  obtain ⟨_,_,jl⟩ := source_unique (fun p hp => pr p (sub hp)) (fun p hp => pr p (zP hp)) eq ez
  obtain ⟨da,_,_⟩ := dyadic_index (fun p hp => (pr p (zP hp)).1.pos)
    (fun p hp => (pr p (mem_sdiff.mp hp).1).1.pos) ez ec kt lt
  have expo : 2^(8*l) ≤ 257^l := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) l
  have logs : 8*l≤(257^l).log2 := (Nat.le_log2 (by positivity)).mpr expo
  omega

theorem seed_valuation {a : ℕ} (ha : a%16=8) :
    (2^a+1).factorization 257 = 1 + (a/8).factorization 257 := by
  have hp : Nat.Prime 257 := by norm_num
  let : Fact (Nat.Prime 257) := ⟨hp⟩
  have odd : Odd (a/8) := by rw [Nat.odd_iff]; omega
  have decomp : a = 8*(a/8) := by omega
  have poweq : (2:ℕ)^a = 256^(a/8) := by
    calc 2^a = 2^(8*(a/8)) := congrArg (fun k : ℕ => 2^k) decomp
         _ = 256^(a/8) := by rw [pow_mul]; rfl
  have lte := padicValNat.pow_add_pow (p:=257) (x:=256) (y:=1)
    (by decide) (by decide) (by decide) odd
  rw [Nat.factorization_def _ hp,Nat.factorization_def _ hp,poweq]
  simpa only [one_pow,show padicValNat 257 (256+1) = 1 by decide +kernel] using lte

theorem weight_formula {a i j : ℕ} {X : Finset ℕ} (ha : a%16=8)
    (pr : ∀p∈X,p.Prime ∧ p≠257)
    (eq : (2^a+1)*(∏p∈X,(p+1))=2^i*257^j*(∏p∈X,p)) :
    j = 1 + (a/8).factorization 257 + ∑p∈X,(p+1).factorization 257 := by
  have hp : Nat.Prime 257 := by norm_num
  have plus (p : ℕ) (_ : p∈X) : p+1≠0 := by omega
  have nz (p : ℕ) (h : p∈X) := (pr p h).1.ne_zero
  have off (p : ℕ) (h : p∈X) : p.factorization 257=0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun hd => (pr p h).2 ((Nat.prime_dvd_prime_iff_eq hp (pr p h).1).mp hd).symm)
  have off2 : (2^i:ℕ).factorization 257=0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun hd => (by decide : ¬257∣2) (hp.dvd_of_dvd_pow hd))
  have ev := congrArg (fun n : ℕ => n.factorization 257) eq
  change ((2^a+1)*(∏p∈X,(p+1))).factorization 257 =
    (2^i*257^j*(∏p∈X,p)).factorization 257 at ev
  rw [Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr plus),Finsupp.add_apply,
      Nat.factorization_prod_apply plus,seed_valuation ha,
      Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr nz),Finsupp.add_apply,
      Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,off2,
      Nat.factorization_pow_self hp,Nat.factorization_prod_apply nz,sum_eq_zero off] at ev
  omega

theorem original_balance {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (hf : 5∣n) :
    let a := padicValNat 2 n
    let e := n.factorization 257
    let P := (n.primeFactors.erase 2).filter (fun p => ¬p∈({257}:Finset ℕ))
    (∀p∈P,p.Prime ∧ p≠2 ∧ p≠257) ∧ 5∈P ∧ 0<e ∧
      (2^a+1)*(257^e+1)*(∏p∈P,(p+1)) = 2^(a+1)*257^e*(∏p∈P,p) := by
  classical
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨hd,simple⟩ := simple_of_unique_repeated h.2.ne' unique
  obtain ⟨prime,bal⟩ := kernel_balance_one h (Nat.mem_primeFactors.mpr ⟨hz,hd,h.2.ne'⟩) (by decide) simple
  refine ⟨?_,?_,hz.factorization_pos_of_dvd h.2.ne' hd,?_⟩
  · intro p hp
    exact ⟨(prime p hp).1,(prime p hp).2,by simpa using (mem_filter.mp hp).2⟩
  · exact mem_filter.mpr ⟨mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨Nat.prime_five,hf,h.2.ne'⟩⟩,by decide⟩
  · simpa only [Nat.factorization_def n Nat.prime_two,Nat.add_comm 1] using bal

end OMA.Weight257

/- A multiple of 1024 is necessary for the even 257-adic index.
Each eliminated two-adic class has an explicit divisor of 257^e+1. The
normalized factor balance allows only 5 to supply a factor of 3. -/
namespace OMA.Weight257Sieve
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts S_sq prime_dvd_prime_pow exists_prime_mod3)

theorem double_index {e d q : ℕ} (h : d ∣ e) (wit : q ∣ 257^d+1)
    (ban : ¬q∣257^e+1) : 2*d ∣ e := by
  obtain ⟨k,ek⟩ := h
  rcases Nat.even_or_odd k with ev|od
  · obtain ⟨n,hn⟩ := ev
    exact ⟨n,by rw [ek,hn]; ring⟩
  · exfalso
    apply ban
    rw [ek,pow_mul]
    exact wit.trans (by simpa using od.nat_add_dvd_pow_add_pow (257^d) 1)

theorem thousand_twenty_four {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P, p.Prime ∧ p≠2) (m5 : 5∈P) (even : Even e)
    (bal : (2^a+1)*(257^e+1)*(∏p∈P,(p+1)) = 2^(a+1)*257^e*(∏p∈P,p)) :
    1024 ∣ e := by
  have hK : ∀c : ℕ, c.Prime → c∣257^e → c∈({257}:Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  obtain ⟨child,_,uniq,_,_,_,seed,_⟩ := facts pr hK bal
  have off (p : ℕ) (h5 : p≠5) (edge : 3∣p+1) : p∉P := by
    intro mem
    exact h5 (uniq 3 (by decide) (by decide) (by decide) p mem 5 m5 edge (by decide))
  have direct (p : ℕ) (prime : p.Prime) (h2 : p≠2) (hz : p∉({257}:Finset ℕ))
      (h5 : p≠5) (edge : 3∣p+1) : ¬p∣257^e+1 :=
    fun div => off p h5 edge (seed p prime h2 hz div)
  have indirect (p c : ℕ) (pp : p.Prime) (p2 : p≠2) (pz : p∉({257}:Finset ℕ))
      (pc : c.Prime) (c2 : c≠2) (cz : c∉({257}:Finset ℕ)) (c5 : c≠5)
      (bad : 3∣c+1) (edge : c∣p+1) : ¬p∣257^e+1 :=
    fun div => off c c5 bad (child c pc c2 cz p (seed p pp p2 pz div) edge)
  have no25 : ¬25∣257^e+1 := by
    intro h
    exact S_sq pr hK bal Nat.prime_five (by decide) (by decide)
      ((h.mul_left (2^a+1)).mul_right (∏p∈P,(p+1)))
  have d2 : 2∣e := even.two_dvd
  have d4 : 4∣e := double_index d2 (by decide +kernel : 25∣257^2+1) no25
  have d8 : 8∣e := double_index d4 (by decide +kernel : 17∣257^4+1)
    (direct 17 (by norm_num) (by decide) (by decide) (by decide) (by decide))
  have d16 : 16∣e := double_index d8 (by decide +kernel : 1601∣257^8+1)
    (direct 1601 (by norm_num) (by decide) (by decide) (by decide) (by decide))
  have d32 : 32∣e := double_index d16 (by decide +kernel : 25409∣257^16+1)
    (direct 25409 (by norm_num) (by decide) (by decide) (by decide) (by decide))
  have d64 : 64∣e := double_index d32 (by decide +kernel : 65537∣257^32+1)
    (direct 65537 (by norm_num) (by decide) (by decide) (by decide) (by decide))
  have d128 : 128∣e := double_index d64 (by decide +kernel : 769∣257^64+1)
    (indirect 769 11 (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide))
  have d256 : 256∣e := double_index d128 (by decide +kernel : 7681∣257^128+1)
    (indirect 7681 23 (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide))
  have d512 : 512∣e := double_index d256 (by decide +kernel : 25601∣257^256+1)
    (direct 25601 (by norm_num) (by decide) (by decide) (by decide) (by decide))
  have d1024 : 1024∣e := double_index d512 (by decide +kernel : 40961∣257^512+1)
    (direct 40961 (by norm_num) (by decide) (by decide) (by decide) (by decide))
  exact d1024

/-- If 257 divided a, the fixed cofactor of 2^2056+1 would supply a
second simple prime congruent to two modulo three, besides 5. -/
theorem seed_has_one_copy {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2) (m5 : 5∈P) (ha : a%16=8)
    (bal : (2^a+1)*(257^e+1)*(∏p∈P,(p+1)) = 2^(a+1)*257^e*(∏p∈P,p)) :
    ¬257∣a := by
  rintro ⟨k,ak⟩
  have phi : a=2056*(2*(k/16)+1) := by omega
  let C : ℕ := (2^2056+1)/(257^2)
  have residue : C%3=2 := by decide +kernel
  have two : ¬2∣C := by decide +kernel
  have five : ¬5∣C := by decide +kernel
  have special : ¬257∣C := by decide +kernel
  have divides : C∣2^2056+1 := ⟨257^2,by decide +kernel⟩
  obtain ⟨p,pp,pd,pm⟩ := exists_prime_mod3 C residue
  have p2 : p≠2 := by rintro rfl; exact two pd
  have p5 : p≠5 := by rintro rfl; exact five pd
  have pz : p∉({257}:Finset ℕ) := by
    intro mem
    exact special ((mem_singleton.mp mem) ▸ pd)
  have hK : ∀c : ℕ, c.Prime → c∣257^e → c∈({257}:Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  obtain ⟨_,seed,unique,_⟩ := facts pr hK bal
  have odd : Odd (2*(k/16)+1) := ⟨k/16,rfl⟩
  have extend : 2^2056+1 ∣ 2^a+1 := by
    rw [phi,pow_mul]
    simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (2^2056) 1
  have mem := seed p pp p2 pz (pd.trans (divides.trans extend))
  exact p5 (unique 3 (by decide) (by decide) (by decide) p mem 5 m5 (by omega) (by decide))

end OMA.Weight257Sieve

/- The factor 7 when 5 is simple and 257 is the sole repeated odd prime.

The finite path bound, the Mersenne product estimate, and the geometric
product for roots supported on two primes are the Graham-type lemmas in
the accepted ancestor by @studer. For the path starting at 3 we retain its
unique successor 5 and the lower bound 19 on the next successor. -/

namespace OMA.Weight257Forest
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

def weight (p : ℕ) : ℚ :=
  if p=3 then 16/9 else if p=5 then 4/3 else if p=7 then 1
  else ((p:ℚ)+1)/((p:ℚ)-1)

private theorem weight_bounds {p : ℕ} (hp : p.Prime) (h7 : p≠7) :
    1+1/(p:ℚ) ≤ weight p ∧ weight p ≤ ((p:ℚ)+1)/((p:ℚ)-1) := by
  rcases eq_or_ne p 3 with rfl | h3
  · norm_num [weight]
  rcases eq_or_ne p 5 with rfl | h5
  · norm_num [weight]
  simpa only [weight,if_neg h3,if_neg h5,if_neg h7] using
    And.intro (one_add_le_B hp.two_le) (le_refl (((p:ℚ)+1)/((p:ℚ)-1)))

private theorem weight_pos {p : ℕ} (hp : p.Prime) (h7 : p≠7) : 0 < weight p := by
  have := (weight_bounds hp h7).1
  have h : (0:ℚ) ≤ 1/(p:ℚ) := by positivity
  linarith

/-- Without 7 the Mersenne roots and the roots using 257 give a uniform
bound, valid for all exponents and all finite leaf sets. -/
theorem leaf_product {z : ℕ} (hz : z.Prime) (hz4 : 4≤z) (L : Finset ℕ)
    (hL : ∀ p∈L, p.Prime ∧ p≠2 ∧ p≠7)
    (leaf : ∀ p∈L, ∀ c, c.Prime → c≠2 → c∣p+1 → c∈({z}:Finset ℕ)) :
    (∏ p∈L, weight p) ≤ (16/9*(16/15)*(64/63)*(2048/2047)) * ((z:ℚ)/(z-3)) := by
  classical
  let M := L.filter (fun p => ∃ k, p+1=2^k)
  let Z := L.filter (fun p => ¬ ∃ k, p+1=2^k)
  have hm (p : ℕ) (h : p∈M) := (Finset.mem_filter.mp h).1
  have hzmem (p : ℕ) (h : p∈Z) := (Finset.mem_filter.mp h).1
  have m : (∏ p∈M, weight p) ≤ 16/9*(16/15)*(64/63)*(2048/2047) := by
    have bound := mersenne_bound weight M (fun p hp => (hL p (hm p hp)).1)
      (fun p hp => (Finset.mem_filter.mp hp).2)
      (fun p hp => ⟨weight_pos (hL p (hm p hp)).1 (hL p (hm p hp)).2.2,
        (weight_bounds (hL p (hm p hp)).1 (hL p (hm p hp)).2.2).2⟩)
      (by norm_num [weight])
    norm_num [weight] at bound ⊢
    exact bound
  have zbound : (∏ p∈Z, weight p) ≤ ((z:ℚ)/(z-3)) := by
    calc
      _ ≤ ∏ p∈Z, (((p:ℚ)+1)/((p:ℚ)-1)) :=
        Finset.prod_le_prod (fun p hp => (weight_pos (hL p (hzmem p hp)).1
          (hL p (hzmem p hp)).2.2).le) (fun p hp => (weight_bounds (hL p (hzmem p hp)).1
          (hL p (hzmem p hp)).2.2).2)
      _ ≤ _ := by
        have bound := zleaf_bound (z:=z) hz4 1 (by decide) Z (fun p hp =>
          zleaf_form hz (by omega) (hL p (hzmem p hp)).1 (hL p (hzmem p hp)).2.1
            (leaf p (hzmem p hp)) (Finset.mem_filter.mp hp).2)
        simpa using bound
  have e : (∏ p∈M,weight p) * (∏ p∈Z,weight p) = ∏ p∈L,weight p :=
    Finset.prod_filter_mul_prod_filter_not L _ _
  rw [← e]
  exact mul_le_mul m zbound
    (Finset.prod_nonneg fun p hp => (weight_pos (hL p (hzmem p hp)).1 (hL p (hzmem p hp)).2.2).le)
    (by norm_num)

/-- Every such simple-prime support contains 7, independently of the allocation
of the simple primes between its dyadic and odd source equations. -/
theorem seven_mem {a e : ℕ} {P : Finset ℕ} (pr : ∀ p∈P,p.Prime ∧ p≠2)
    (h5 : 5∈P) (ha : 8≤a) (he : 1≤e)
    (balance : (2^a+1)*(1+257^e)*(∏p∈P,(p+1)) = 2^(a+1)*257^e*(∏p∈P,p)) : 7∈P := by
  classical
  by_contra h7
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257^e → c∈({257}:Finset ℕ) :=
    prime_dvd_prime_pow (by decide +kernel)
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts pr hK balance
  have ne7 {p : ℕ} (hp : p∈P) : p≠7 := fun eq => h7 (eq ▸ hp)
  have hweight : ∀ p∈P, 1+1/(p:ℚ)≤weight p ∧ weight p≤((p:ℚ)+1)/((p:ℚ)-1) :=
    fun p hp => weight_bounds (pr p hp).1 (ne7 hp)
  obtain ⟨L,sub,leaf,ineq⟩ := master_gen pr hK (by positivity) balance weight hweight
    (fun p hp c hc edge _ hmod => by
      rcases eq_or_ne c 3 with rfl|h3
      · have eq : p=5 := unique 3 (by decide) (by decide) (by decide) p hp 5 h5 edge (by decide)
        rw [eq]
        norm_num [weight]
      rcases eq_or_ne c 5 with rfl|h5c
      · have floor : 19≤p := by
          by_contra! small
          have possibilities : p=4 ∨ p=9 ∨ p=14 := by omega
          have prime := (pr p hp).1
          rcases possibilities with rfl|rfl|rfl <;> norm_num at prime
        have lb := ((hweight p hp).2).trans (B_anti (a:=19) (by decide) floor)
        rw [show weight 5=(4/3:ℚ) by norm_num [weight]]
        norm_num at lb ⊢
        linarith
      · exfalso
        exact hmod (by simp only [weight,if_neg h3,if_neg h5c,if_neg (ne7 hc)]))
  have cap := leaf_product (z:=257) (by decide +kernel) (by decide) L
    (fun p hp => ⟨(pr p (sub hp)).1,(pr p (sub hp)).2,ne7 (sub hp)⟩) leaf
  have h2 : (1:ℚ)/2^a ≤ 1/256 := by
    have hpow : (2:ℚ)^8 ≤ 2^a := pow_le_pow_right₀ (by norm_num) ha
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have he' : (((1+257^e:ℕ):ℚ)/((257^e:ℕ):ℚ)) ≤ 258/257 := by
    have hpow : (257:ℚ)^1 ≤ 257^e := pow_le_pow_right₀ (by norm_num) he
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have left : (1+1/(2:ℚ)^a)*(((1+257^e:ℕ):ℚ)/((257^e:ℕ):ℚ)) ≤
      (257/256:ℚ)*(258/257) := mul_le_mul (by linarith) he' (by positivity) (by norm_num)
  have pos : 0 ≤ ∏p∈L,weight p :=
    Finset.prod_nonneg fun p hp => (weight_pos (pr p (sub hp)).1 (ne7 (sub hp))).le
  have all := mul_le_mul left cap pos (by norm_num)
  have rat : (257/256 * (258/257) : ℚ)*
      ((16/9*(16/15)*(64/63)*(2048/2047)) * (257/(257-3))) < 2 := by norm_num
  exact (not_lt_of_ge ineq) (all.trans_lt rat)

end OMA.Weight257Forest

/- Uniform weight certificates for the branch with one repeated odd prime 257.
The finite path and root estimates are from the accepted ancestor by @studer.
The concrete certificate forces at least one of 13, 19, 31 when 5 is present. -/

namespace OMA.Weight257Profiles
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

abbrev A (p : ℕ) : ℚ := 1+1/(p:ℚ)
abbrev B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

/-- The two classes of roots, for any weights dominated by the path weight at
each leaf. Only the four small Mersenne weights enter the resulting bound. -/
theorem roots {z : ℕ} (hz : z.Prime) (hz4 : 4≤z) (L : Finset ℕ) (w : ℕ → ℚ)
    (pr : ∀ p∈L, p.Prime ∧ p≠2)
    (leaf : ∀ p∈L, ∀ c, c.Prime → c≠2 → c∣p+1 → c∈({z}:Finset ℕ))
    (pw : ∀ p∈L, 0<w p ∧ w p≤B p)
    (small : 1≤w 3 ∧ 1≤w 7 ∧ 1≤w 31 ∧ 1≤w 127) :
    ∏ p∈L,w p ≤ ((w 3*w 7*w 31*w 127)*(2048/2047))*((z:ℚ)/(z-3)) := by
  classical
  let M := L.filter (fun p => ∃ k, p+1=2^k)
  let Z := L.filter (fun p => ¬ ∃ k, p+1=2^k)
  have hm (p : ℕ) (hp : p∈M) : p∈L := (Finset.mem_filter.mp hp).1
  have hzp (p : ℕ) (hp : p∈Z) : p∈L := (Finset.mem_filter.mp hp).1
  have hM := mersenne_bound w M (fun p hp => (pr p (hm p hp)).1)
    (fun p hp => (Finset.mem_filter.mp hp).2) (fun p hp => pw p (hm p hp)) small
  have hZ : (∏ p∈Z,w p) ≤ ((z:ℚ)/(z-3)) := by
    calc _ ≤ ∏p∈Z,B p := Finset.prod_le_prod (fun p hp => (pw p (hzp p hp)).1.le)
                          (fun p hp => (pw p (hzp p hp)).2)
         _ ≤ _ := by
           have h := zleaf_bound (z:=z) hz4 1 (by decide) Z (fun p hp =>
             zleaf_form hz (by omega) (pr p (hzp p hp)).1 (pr p (hzp p hp)).2
               (leaf p (hzp p hp)) (Finset.mem_filter.mp hp).2)
           simpa using h
  have split : (∏p∈M,w p)*(∏p∈Z,w p) = ∏p∈L,w p :=
    Finset.prod_filter_mul_prod_filter_not L _ _
  rw [←split]
  obtain ⟨p3,p7,p31,p127⟩ := small
  exact mul_le_mul hM hZ (Finset.prod_nonneg fun p hp => (pw p (hzp p hp)).1.le) (by positivity)

/-- Any admissible path-weight certificate bounds the exact balance. -/
theorem certificate {a e : ℕ} {P : Finset ℕ} (pr : ∀ p∈P,p.Prime ∧ p≠2)
    (ha : 8≤a) (he : 1≤e)
    (balance : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (w : ℕ→ℚ) (bounds : ∀p∈P,A p≤w p ∧ w p≤B p)
    (steps : ∀ p∈P, ∀ c∈P, c∣p+1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257}:Finset ℕ) → c' ∣ p+1 → c≤c') →
      w c≠B c → A c*w p≤w c)
    (small : 1≤w 3 ∧ 1≤w 7 ∧ 1≤w 31 ∧ 1≤w 127) :
    (2:ℚ) ≤ (257/256*(258/257))*(((w 3*w 7*w 31*w 127)*(2048/2047))*(257/254)) := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257^e → c∈({257}:Finset ℕ) := prime_dvd_prime_pow (by decide +kernel)
  obtain ⟨L,sub,leaf,ineq⟩ := master_gen pr hK (by positivity) balance w bounds steps
  have pw (p : ℕ) (hp : p∈L) : 0<w p ∧ w p≤B p := by
    refine ⟨lt_of_lt_of_le ?_ (bounds p (sub hp)).1,(bounds p (sub hp)).2⟩
    unfold A
    positivity
  have rh := roots (z:=257) (by decide +kernel) (by decide) L w (fun p hp => pr p (sub hp)) leaf pw small
  rw [show (((257:ℕ):ℚ) / (((257:ℕ):ℚ)-3)) = (257/254:ℚ) by norm_num] at rh
  have h2 : (1:ℚ)/2^a ≤ 1/256 := by
    have hpow : (2:ℚ)^8 ≤ 2^a := pow_le_pow_right₀ (by norm_num) ha
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have he' : (((1+257^e:ℕ):ℚ)/((257^e:ℕ):ℚ)) ≤ 258/257 := by
    have hpow : (257:ℚ)^1 ≤ 257^e := pow_le_pow_right₀ (by norm_num) he
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have left : (1+1/(2:ℚ)^a)*(((1+257^e:ℕ):ℚ)/((257^e:ℕ):ℚ)) ≤
      (257/256:ℚ)*(258/257) := mul_le_mul (by linarith) he' (by positivity) (by norm_num)
  exact ineq.trans (mul_le_mul left rh (Finset.prod_nonneg fun p hp => (pw p hp).1.le) (by norm_num))

private def w (p : ℕ) : ℚ :=
  if p=3 then (8/5)*(80/78) else if p=5 then (6/5)*(80/78)
  else if p=7 then (8/7)*(84/82) else if p=31 then 1 else B p

/-- One of the three small primes belongs to every support in the 5-branch. -/
theorem thirteen_nineteen_or_thirtyone {a e : ℕ} {P : Finset ℕ}
    (pr : ∀ p∈P,p.Prime ∧ p≠2) (h5 : 5∈P) (ha : 8≤a) (he : 1≤e)
    (balance : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) :
    13∈P ∨ 19∈P ∨ 31∈P := by
  classical
  by_contra! missing
  obtain ⟨no13,no19,no31⟩ := missing
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257^e → c∈({257}:Finset ℕ) := prime_dvd_prime_pow (by decide +kernel)
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts pr hK balance
  have h3 (p : ℕ) (hp : p∈P) (h : 3∣p+1) : p=5 :=
    unique 3 (by decide) (by decide) (by decide) p hp 5 h5 h (by decide)
  have no31' {p : ℕ} (hp : p∈P) : p≠31 := fun h => no31 (h ▸ hp)
  have hb (p : ℕ) (hp : p∈P) : A p≤w p ∧ w p≤B p := by
    rcases eq_or_ne p 3 with rfl|n3
    · norm_num [w,A,B]
    rcases eq_or_ne p 5 with rfl|n5
    · norm_num [w,A,B]
    rcases eq_or_ne p 7 with rfl|n7
    · norm_num [w,A,B]
    simpa only [w,if_neg n3,if_neg n5,if_neg n7,if_neg (no31' hp)] using
      And.intro (one_add_le_B (pr p hp).1.two_le) (le_refl (B p))
  have floor5 (p : ℕ) (hp : p∈P) (edge : 5∣p+1) : 79≤p := by
    by_contra! sm
    have table : ∀ x : Fin 79, x.val.Prime → 5∣x.val+1 → x.val=19 ∨ 3∣x.val+1 := by decide +kernel
    obtain h|h := table ⟨p,sm⟩ (pr p hp).1 edge
    · exact no19 (h ▸ hp)
    · have pp := h3 p hp h
      subst p
      norm_num at edge
  have floor7 (p : ℕ) (hp : p∈P) (edge : 7∣p+1) : 83≤p := by
    by_contra! sm
    have table : ∀ x : Fin 83, x.val.Prime → 7∣x.val+1 → x.val=13 ∨ 3∣x.val+1 := by decide +kernel
    obtain h|h := table ⟨p,sm⟩ (pr p hp).1 edge
    · exact no13 (h ▸ hp)
    · have pp := h3 p hp h
      subst p
      norm_num at edge
  have proof := certificate pr ha he balance w hb (fun p hp c hc edge _ special => by
    rcases eq_or_ne c 3 with rfl|n3
    · rw [h3 p hp edge]
      norm_num [A,B,w]
    rcases eq_or_ne c 5 with rfl|n5
    · have bound := ((hb p hp).2).trans (B_anti (a:=79) (by decide) (floor5 p hp edge))
      rw [show w 5=(6/5:ℚ)*(80/78) by norm_num [w]]
      norm_num [A,B] at bound ⊢
      linarith
    rcases eq_or_ne c 7 with rfl|n7
    · have bound := ((hb p hp).2).trans (B_anti (a:=83) (by decide) (floor7 p hp edge))
      rw [show w 7=(8/7:ℚ)*(84/82) by norm_num [w]]
      norm_num [A,B] at bound ⊢
      linarith
    · exact (special (by simp only [w,if_neg n3,if_neg n5,if_neg n7,if_neg (no31' hc)])).elim)
    (by norm_num [w,B])
  norm_num [w,B] at proof

end OMA.Weight257Profiles

namespace OMA.Weight257
open Finset

theorem total_weight {a e : ℕ} {P : Finset ℕ} (ep : 0<e)
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(257^e+1)*(∏p∈P,(p+1)) = 2^(a+1)*257^e*(∏p∈P,p))
    (seed : (2^a+1).factorization 257=1) :
    e=1+∑p∈P,(p+1).factorization 257 := by
  have hp : Nat.Prime 257 := by norm_num
  have plus (p : ℕ) (_ : p∈P) : p+1≠0 := by omega
  have nz (p : ℕ) (h : p∈P) := (pr p h).1.ne_zero
  have off (p : ℕ) (h : p∈P) : p.factorization 257=0 :=
    Nat.factorization_eq_zero_of_not_dvd
      (fun d => (pr p h).2.2 ((Nat.prime_dvd_prime_iff_eq hp (pr p h).1).mp d).symm)
  have two : ((2:ℕ)^(a+1)).factorization 257=0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun d => (by decide : ¬257∣2) (hp.dvd_of_dvd_pow d))
  have other : (257^e+1).factorization 257=0 :=
    Nat.factorization_eq_zero_of_not_dvd
      (fun d => (by decide : ¬257∣1) ((Nat.dvd_add_right (dvd_pow_self 257 ep.ne')).mp d))
  have val := congrArg (fun n : ℕ => n.factorization 257) bal
  change ((2^a+1)*(257^e+1)*(∏p∈P,(p+1))).factorization 257 =
    (2^(a+1)*257^e*(∏p∈P,p)).factorization 257 at val
  rw [Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr plus),Finsupp.add_apply,
      Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
      Nat.factorization_prod_apply plus,seed,other,
      Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr nz),Finsupp.add_apply,
      Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,two,
      Nat.factorization_pow_self hp,Nat.factorization_prod_apply nz,sum_eq_zero off] at val
  omega

/-- Restrictions on both source exponents and on every dyadic allocation in the given step. -/
theorem actual_profile {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (h8 : padicValNat 2 n %16=8) (even : Even (n.factorization 257)) (five : 5∣n) :
    let a := padicValNat 2 n
    let e := n.factorization 257
    let P := (n.primeFactors.erase 2).filter (fun p => ¬p∈({257}:Finset ℕ))
    1024∣e ∧ ¬257∣a ∧ 7∈P ∧ (13∈P ∨ 19∈P ∨ 31∈P) ∧
      e=1+∑p∈P,(p+1).factorization 257 ∧
      ∀X⊆P, ∀i j : ℕ, (2^a+1)*(∏p∈X,(p+1))=2^i*257^j*(∏p∈X,p) →
        j≤e ∧ 8*j≤a ∧ j=1+∑p∈X,(p+1).factorization 257 := by
  dsimp only
  obtain ⟨pr,m5,ep,bal⟩ := original_balance h unique five
  have prime := fun p hp => And.intro (pr p hp).1 (pr p hp).2.1
  have div := Weight257Sieve.thousand_twenty_four prime m5 even bal
  have notDiv := Weight257Sieve.seed_has_one_copy prime m5 h8 bal
  have h8div : padicValNat 2 n / 8 ∣ padicValNat 2 n := ⟨8,by omega⟩
  have zero := Nat.factorization_eq_zero_of_not_dvd (fun d => notDiv (dvd_trans d h8div))
  have seed := seed_valuation h8
  rw [zero,Nat.add_zero] at seed
  have swap := bal
  rw [Nat.add_comm (257^_) 1] at swap
  refine ⟨div,notDiv,Weight257Forest.seven_mem prime m5 (by omega) ep swap,
    Weight257Profiles.thirteen_nineteen_or_thirtyone prime m5 (by omega) ep swap,
    total_weight ep pr bal seed,?_⟩
  intro X sub i j eq
  obtain ⟨le,lower⟩ := dyadic_limits pr bal sub eq
  refine ⟨le,lower,?_⟩
  have weight := weight_formula h8 (fun p hp => ⟨(pr p (sub hp)).1,(pr p (sub hp)).2.2⟩) eq
  simpa only [zero,Nat.add_zero] using weight

end OMA.Weight257

/-
# The dyadic exponent when 257 is the repeated odd prime

From the unitary-perfect balance, 5 is the only ordinary prime permitted
to supply a factor of 3. If a prime at most 59 divides the odd part of the
dyadic exponent, an explicit divisor of the seed compels an ordinary prime
square or a second supplier of 3. Consequently a = 8 or a ≥ 488.

The Lucas certificates and modular-power verifier are extracted from the
checked earlier exponent-eleven index proof (ElevenPratt and ElevenLowPrimes).
The original index work credits @nerotulip90, @huurou and @VanyaGlazunov.
All primality and divisibility claims used here are verified by the kernel.
-/

namespace OMA.Weight257LowStrong
namespace Pratt

private theorem fold_sound (p g : ℕ) (bits : List Bool) (e v : ℕ)
    (hv : (v : ZMod p)=(g : ZMod p)^e) :
    ((bits.foldl (fun z b => z*z*(if b then g else 1)%p) v : ℕ) : ZMod p) =
      (g : ZMod p)^(bits.foldl (fun n b => 2*n+(if b then 1 else 0)) e) := by
  induction bits generalizing e v with
  | nil => exact hv
  | cons b bs ih =>
    simp only [List.foldl_cons]
    apply ih
    rw [ZMod.natCast_mod]
    cases b <;> simp [hv,Nat.mul_comm 2 e,pow_add,pow_mul,pow_two]

theorem checked_pow {p g e r : ℕ} (bits : List Bool)
    (he : bits.foldl (fun n b => 2*n+(if b then 1 else 0)) 0 = e)
    (hr : bits.foldl (fun z b => z*z*(if b then g else 1)%p) 1 = r) :
    (g : ZMod p)^e = r := by
  have h := fold_sound p g bits 0 1 (by simp)
  rw [he,hr] at h
  exact h.symm

theorem binary_pow {p g e r : ℕ} (width : ℕ)
    (he : ((List.range width).reverse.map (fun i => e.testBit i)).foldl
      (fun n b => 2*n+(if b then 1 else 0)) 0 = e)
    (hr : ((List.range width).reverse.map (fun i => e.testBit i)).foldl
      (fun z b => z*z*(if b then g else 1)%p) 1 = r) : (g : ZMod p)^e = r :=
  checked_pow _ he hr

theorem certify {p g : ℕ} (fs : List ℕ) (hf : fs.prod=p-1)
    (one : (g : ZMod p)^(p-1)=1)
    (steps : ∀ r∈fs, r.Prime ∧ (g : ZMod p)^((p-1)/r)≠1) : p.Prime := by
  apply lucas_primality p (g : ZMod p) one
  intro q hq hdiv
  obtain ⟨r,hr,hd⟩ := (Nat.prime_iff.mp hq).dvd_prod_iff.mp (hf ▸ hdiv)
  have eq := (Nat.prime_dvd_prime_iff_eq hq (steps r hr).1).mp hd
  exact eq ▸ (steps r hr).2

end Pratt

namespace PrimeCert


theorem p2 : Nat.Prime 2 := by norm_num

theorem p3 : Nat.Prime 3 := by norm_num

theorem p5 : Nat.Prime 5 := by norm_num

theorem p7 : Nat.Prime 7 := by norm_num

theorem p11 : Nat.Prime 11 := by norm_num

theorem p13 : Nat.Prime 13 := by norm_num

theorem p17 : Nat.Prime 17 := by norm_num

theorem p23 : Nat.Prime 23 := by norm_num

theorem p41 : Nat.Prime 41 := by norm_num

theorem p47 : Nat.Prime 47 := by norm_num

theorem p97 : Nat.Prime 97 := by norm_num

theorem p137 : Nat.Prime 137 := by norm_num

theorem p193 : Nat.Prime 193 := by norm_num

theorem p241 : Nat.Prime 241 := by norm_num

theorem p673 : Nat.Prime 673 := by norm_num

theorem p65537 : Nat.Prime 65537 := by norm_num

theorem p70313 : Nat.Prime 70313 := by norm_num

theorem p115903 : Nat.Prime 115903 := by norm_num

theorem p140627 : Nat.Prime 140627 := by norm_num

theorem p3299941 : Nat.Prime 3299941 := by norm_num

theorem p22253377 : Nat.Prime 22253377 := by norm_num

theorem p2139127681 : Nat.Prime 2139127681 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,3,5,17,65537]
  refine Pratt.certify (p:=2139127681) (g:=14) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=2139127681) (g:=14) (r:=1) 31 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=3 ∨ q=5 ∨ q=17 ∨ q=65537 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [Pratt.binary_pow (p:=2139127681) (g:=14) (r:=2139127680) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [Pratt.binary_pow (p:=2139127681) (g:=14) (r:=1280083319) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p5,?_⟩
      rw [Pratt.binary_pow (p:=2139127681) (g:=14) (r:=1177214020) 29 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p17,?_⟩
      rw [Pratt.binary_pow (p:=2139127681) (g:=14) (r:=1566319278) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p65537,?_⟩
      rw [Pratt.binary_pow (p:=2139127681) (g:=14) (r:=574960972) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem p4278255361 : Nat.Prime 4278255361 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,3,5,17,65537]
  refine Pratt.certify (p:=4278255361) (g:=23) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=4278255361) (g:=23) (r:=1) 32 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=3 ∨ q=5 ∨ q=17 ∨ q=65537 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [Pratt.binary_pow (p:=4278255361) (g:=23) (r:=4278255360) 31 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [Pratt.binary_pow (p:=4278255361) (g:=23) (r:=265752886) 31 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p5,?_⟩
      rw [Pratt.binary_pow (p:=4278255361) (g:=23) (r:=65536) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p17,?_⟩
      rw [Pratt.binary_pow (p:=4278255361) (g:=23) (r:=2887654611) 28 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p65537,?_⟩
      rw [Pratt.binary_pow (p:=4278255361) (g:=23) (r:=1936053211) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem p43717618369 : Nat.Prime 43717618369 := by
  let fs : List ℕ := [2,2,2,2,2,2,3,3,23,3299941]
  refine Pratt.certify (p:=43717618369) (g:=7) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=43717618369) (g:=7) (r:=1) 36 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=3 ∨ q=23 ∨ q=3299941 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [Pratt.binary_pow (p:=43717618369) (g:=7) (r:=43717618368) 35 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [Pratt.binary_pow (p:=43717618369) (g:=7) (r:=4841435582) 34 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p23,?_⟩
      rw [Pratt.binary_pow (p:=43717618369) (g:=7) (r:=21902536539) 31 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3299941,?_⟩
      rw [Pratt.binary_pow (p:=43717618369) (g:=7) (r:=21440435857) 14 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem p12239719573537 : Nat.Prime 12239719573537 := by
  let fs : List ℕ := [2,2,2,2,2,3,3,3,3,3,3,7,13,41,140627]
  refine Pratt.certify (p:=12239719573537) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=12239719573537) (g:=5) (r:=1) 44 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=3 ∨ q=7 ∨ q=13 ∨ q=41 ∨ q=140627 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [Pratt.binary_pow (p:=12239719573537) (g:=5) (r:=12239719573536) 43 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [Pratt.binary_pow (p:=12239719573537) (g:=5) (r:=9858806733279) 42 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p7,?_⟩
      rw [Pratt.binary_pow (p:=12239719573537) (g:=5) (r:=5872900686124) 41 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p13,?_⟩
      rw [Pratt.binary_pow (p:=12239719573537) (g:=5) (r:=8823581046230) 40 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p41,?_⟩
      rw [Pratt.binary_pow (p:=12239719573537) (g:=5) (r:=6812326238690) 39 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p140627,?_⟩
      rw [Pratt.binary_pow (p:=12239719573537) (g:=5) (r:=4440558378602) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem p9864985215783886392970452961 : Nat.Prime 9864985215783886392970452961 := by
  let fs : List ℕ := [2,2,2,2,2,3,3,5,7,13,17,97,193,241,673,65537,22253377]
  refine Pratt.certify (p:=9864985215783886392970452961) (g:=22) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=9864985215783886392970452961) (g:=22) (r:=1) 93 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=13 ∨ q=17 ∨ q=97 ∨ q=193 ∨ q=241 ∨ q=673 ∨ q=65537 ∨ q=22253377 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [Pratt.binary_pow (p:=9864985215783886392970452961) (g:=22) (r:=9864985215783886392970452960) 92 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [Pratt.binary_pow (p:=9864985215783886392970452961) (g:=22) (r:=1370950800923509901867947876) 92 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p5,?_⟩
      rw [Pratt.binary_pow (p:=9864985215783886392970452961) (g:=22) (r:=2306205942038158337588354256) 91 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p7,?_⟩
      rw [Pratt.binary_pow (p:=9864985215783886392970452961) (g:=22) (r:=6694988963205026561048928318) 91 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p13,?_⟩
      rw [Pratt.binary_pow (p:=9864985215783886392970452961) (g:=22) (r:=189032893469805174127725152) 90 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p17,?_⟩
      rw [Pratt.binary_pow (p:=9864985215783886392970452961) (g:=22) (r:=534236587989126161303339127) 89 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p97,?_⟩
      rw [Pratt.binary_pow (p:=9864985215783886392970452961) (g:=22) (r:=9465594342738468873431350388) 87 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p193,?_⟩
      rw [Pratt.binary_pow (p:=9864985215783886392970452961) (g:=22) (r:=9596057805721895791066337269) 86 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p241,?_⟩
      rw [Pratt.binary_pow (p:=9864985215783886392970452961) (g:=22) (r:=8621503188500762433696094400) 86 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p673,?_⟩
      rw [Pratt.binary_pow (p:=9864985215783886392970452961) (g:=22) (r:=2426402769772901353903747413) 84 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p65537,?_⟩
      rw [Pratt.binary_pow (p:=9864985215783886392970452961) (g:=22) (r:=9630190872468189644976636103) 77 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p22253377,?_⟩
      rw [Pratt.binary_pow (p:=9864985215783886392970452961) (g:=22) (r:=6963457736354780959136908660) 69 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem p19729970431567772785940905921 : Nat.Prime 19729970431567772785940905921 := by
  let fs : List ℕ := [2,2,2,2,2,2,3,3,5,7,13,17,97,193,241,673,65537,22253377]
  refine Pratt.certify (p:=19729970431567772785940905921) (g:=22) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=19729970431567772785940905921) (g:=22) (r:=1) 94 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=13 ∨ q=17 ∨ q=97 ∨ q=193 ∨ q=241 ∨ q=673 ∨ q=65537 ∨ q=22253377 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [Pratt.binary_pow (p:=19729970431567772785940905921) (g:=22) (r:=19729970431567772785940905920) 93 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [Pratt.binary_pow (p:=19729970431567772785940905921) (g:=22) (r:=9622386831297383732792173527) 93 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p5,?_⟩
      rw [Pratt.binary_pow (p:=19729970431567772785940905921) (g:=22) (r:=6913475373460510520722007056) 92 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p7,?_⟩
      rw [Pratt.binary_pow (p:=19729970431567772785940905921) (g:=22) (r:=14292593964574779767895659196) 92 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p13,?_⟩
      rw [Pratt.binary_pow (p:=19729970431567772785940905921) (g:=22) (r:=9431147359863237225918603695) 91 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p17,?_⟩
      rw [Pratt.binary_pow (p:=19729970431567772785940905921) (g:=22) (r:=15914327967838321037169770649) 90 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p97,?_⟩
      rw [Pratt.binary_pow (p:=19729970431567772785940905921) (g:=22) (r:=15619466099747315215999803101) 88 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p193,?_⟩
      rw [Pratt.binary_pow (p:=19729970431567772785940905921) (g:=22) (r:=17324429200036549644466141513) 87 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p241,?_⟩
      rw [Pratt.binary_pow (p:=19729970431567772785940905921) (g:=22) (r:=2285300649970218387238211418) 87 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p673,?_⟩
      rw [Pratt.binary_pow (p:=19729970431567772785940905921) (g:=22) (r:=15657842976115509111525984398) 85 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p65537,?_⟩
      rw [Pratt.binary_pow (p:=19729970431567772785940905921) (g:=22) (r:=18678769332342394453315266862) 78 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p22253377,?_⟩
      rw [Pratt.binary_pow (p:=19729970431567772785940905921) (g:=22) (r:=5159055463131104032371628220) 70 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem p39459940863135545571881811841 : Nat.Prime 39459940863135545571881811841 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,3,3,5,7,13,17,97,193,241,673,65537,22253377]
  refine Pratt.certify (p:=39459940863135545571881811841) (g:=23) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=39459940863135545571881811841) (g:=23) (r:=1) 95 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=13 ∨ q=17 ∨ q=97 ∨ q=193 ∨ q=241 ∨ q=673 ∨ q=65537 ∨ q=22253377 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [Pratt.binary_pow (p:=39459940863135545571881811841) (g:=23) (r:=39459940863135545571881811840) 94 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [Pratt.binary_pow (p:=39459940863135545571881811841) (g:=23) (r:=39217345858976652508074178636) 94 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p5,?_⟩
      rw [Pratt.binary_pow (p:=39459940863135545571881811841) (g:=23) (r:=20380168119287385906301143989) 93 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p7,?_⟩
      rw [Pratt.binary_pow (p:=39459940863135545571881811841) (g:=23) (r:=13380944174232866041095229720) 93 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p13,?_⟩
      rw [Pratt.binary_pow (p:=39459940863135545571881811841) (g:=23) (r:=24745956665057359303134273624) 92 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p17,?_⟩
      rw [Pratt.binary_pow (p:=39459940863135545571881811841) (g:=23) (r:=9184356594572997438725056611) 91 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p97,?_⟩
      rw [Pratt.binary_pow (p:=39459940863135545571881811841) (g:=23) (r:=4114705258024739740005425002) 89 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p193,?_⟩
      rw [Pratt.binary_pow (p:=39459940863135545571881811841) (g:=23) (r:=15666056825064694354548227679) 88 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p241,?_⟩
      rw [Pratt.binary_pow (p:=39459940863135545571881811841) (g:=23) (r:=14089849546075145621943352980) 88 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p673,?_⟩
      rw [Pratt.binary_pow (p:=39459940863135545571881811841) (g:=23) (r:=8813390274325502539643483010) 86 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p65537,?_⟩
      rw [Pratt.binary_pow (p:=39459940863135545571881811841) (g:=23) (r:=7728550258037527879866018562) 79 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p22253377,?_⟩
      rw [Pratt.binary_pow (p:=39459940863135545571881811841) (g:=23) (r:=2059565084969888498130179539) 71 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem p78919881726271091143763623681 : Nat.Prime 78919881726271091143763623681 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,3,3,5,7,13,17,97,193,241,673,65537,22253377]
  refine Pratt.certify (p:=78919881726271091143763623681) (g:=47) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=78919881726271091143763623681) (g:=47) (r:=1) 96 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=13 ∨ q=17 ∨ q=97 ∨ q=193 ∨ q=241 ∨ q=673 ∨ q=65537 ∨ q=22253377 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [Pratt.binary_pow (p:=78919881726271091143763623681) (g:=47) (r:=78919881726271091143763623680) 95 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [Pratt.binary_pow (p:=78919881726271091143763623681) (g:=47) (r:=8214642464917845850339246354) 95 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p5,?_⟩
      rw [Pratt.binary_pow (p:=78919881726271091143763623681) (g:=47) (r:=31854139748206241317368478197) 94 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p7,?_⟩
      rw [Pratt.binary_pow (p:=78919881726271091143763623681) (g:=47) (r:=21302793566101981363153694503) 94 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p13,?_⟩
      rw [Pratt.binary_pow (p:=78919881726271091143763623681) (g:=47) (r:=78919881726271090044251995905) 93 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p17,?_⟩
      rw [Pratt.binary_pow (p:=78919881726271091143763623681) (g:=47) (r:=39535619060177055188489950195) 92 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p97,?_⟩
      rw [Pratt.binary_pow (p:=78919881726271091143763623681) (g:=47) (r:=51697113434694986693332778386) 90 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p193,?_⟩
      rw [Pratt.binary_pow (p:=78919881726271091143763623681) (g:=47) (r:=48743744806705915190953386915) 89 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p241,?_⟩
      rw [Pratt.binary_pow (p:=78919881726271091143763623681) (g:=47) (r:=76946074205182011108173878933) 89 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p673,?_⟩
      rw [Pratt.binary_pow (p:=78919881726271091143763623681) (g:=47) (r:=39595816621489989450750861552) 87 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p65537,?_⟩
      rw [Pratt.binary_pow (p:=78919881726271091143763623681) (g:=47) (r:=62084221376730397287934025095) 80 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p22253377,?_⟩
      rw [Pratt.binary_pow (p:=78919881726271091143763623681) (g:=47) (r:=28547152273361814519905640550) 72 (by decide +kernel) (by decide +kernel)]
      decide +kernel
end PrimeCert
end OMA.Weight257LowStrong

namespace OMA.Weight257LowStrong
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow exists_prime_mod3)

private theorem lift_index {a r : ℕ} (ha : a%16=8) (hd : r ∣ a/8) :
    2^(8*r)+1 ∣ 2^a+1 := by
  obtain ⟨t,ht⟩ := hd
  have odd : Odd (a/8) := ⟨a/16,by omega⟩
  have oddT : Odd t := (Nat.odd_mul.mp (ht ▸ odd)).2
  have form : a=(8*r)*t := calc
    a = 8*(a/8) := by omega
    _ = _ := by rw [ht]; ring
  rw [form,pow_mul (2:ℕ) (8*r) t]
  simpa only [one_pow] using oddT.nat_add_dvd_pow_add_pow (2^(8*r)) 1

private def bad (d : ℕ) : Prop := d%3=2 ∧ ¬2∣d ∧ ¬5∣d ∧ ¬257∣d

private instance (d : ℕ) : Decidable (bad d) := by unfold bad; infer_instance

private theorem bad_divisor {P : Finset ℕ} {d : ℕ} (h : bad d)
    (unique : ∀ p ∈ P, 3 ∣ p+1 → p=5)
    (inside : ∀ p : ℕ, p.Prime → p≠2 → p∉({257}:Finset ℕ) → p∣d → p∈P) : False := by
  obtain ⟨p,pp,pd,pm⟩ := exists_prime_mod3 d h.1
  have n2 : p≠2 := by rintro rfl; exact h.2.1 pd
  have nz : p∉({257}:Finset ℕ) := by
    intro hp
    exact h.2.2.2 ((mem_singleton.mp hp) ▸ pd)
  have n5 : p≠5 := by rintro rfl; exact h.2.2.1 pd
  exact n5 (unique p (inside p pp n2 nz pd) (by omega))

/-- No odd prime at most 59 divides a/8. The fourth successor of the index-13
seed already forces the forbidden factor 11. -/
theorem exclusions {a e : ℕ} {P : Finset ℕ} (ha : a%16=8)
    (pr : ∀ p∈P, p.Prime ∧ p≠2) (m5 : 5∈P)
    (bal : (2^a+1)*(257^e+1)*(∏ p∈P,(p+1)) = 2^(a+1)*257^e*(∏ p∈P,p)) :
    ∀ r ∈ ([3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59] : List ℕ), ¬r∣a/8 := by
  have hK : ∀ c : ℕ, c.Prime → c∣257^e → c∈({257}:Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  obtain ⟨child,seed,unique,_,_,square,_⟩ := facts pr hK bal
  have only5 (p : ℕ) (mem : p∈P) (edge : 3∣p+1) : p=5 :=
    unique 3 (by decide) (by decide) (by decide) p mem 5 m5 edge (by decide)
  have root {r p : ℕ} (hd : r∣a/8) (pp : p.Prime)
      (off : p≠2 ∧ p∉({257}:Finset ℕ)) (div : p∣2^(8*r)+1) : p∈P :=
    seed p pp off.1 off.2 (div.trans (lift_index ha hd))
  have step {p c : ℕ} (hp : p∈P) (pc : c.Prime)
      (off : c≠2 ∧ c∉({257}:Finset ℕ)) (div : c∣p+1) : c∈P :=
    child c pc off.1 off.2 p hp div
  have badSeed {r d : ℕ} (hd : r∣a/8) (hb : bad d) (div : d∣2^(8*r)+1) : False :=
    bad_divisor hb only5 fun p pp n2 nz pd => root hd pp ⟨n2,nz⟩ (pd.trans div)
  have badChild {p d : ℕ} (hp : p∈P) (hb : bad d) (div : d∣p+1) : False :=
    bad_divisor hb only5 fun q pq n2 nz qd => step hp pq ⟨n2,nz⟩ (qd.trans div)
  intro r mem hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have src := root (p:=97) hd (by norm_num) (by decide) (by decide +kernel)
    exact square 7 (by decide) (by decide) (by decide) 97 src (by decide)
  · have src := root hd PrimeCert.p4278255361 (by decide) (by decide +kernel)
    have s1 := step src PrimeCert.p2139127681 (by decide) (by decide +kernel)
    exact badChild (d:=10589741) s1 (by decide +kernel) (by decide +kernel)
  · exact badSeed (d:=5153) hd (by decide) (by decide +kernel)
  · exact badSeed (d:=119782433) hd (by decide) (by decide +kernel)
  · have src := root hd PrimeCert.p78919881726271091143763623681 (by decide) (by decide +kernel)
    have s1 := step src PrimeCert.p39459940863135545571881811841 (by decide) (by decide +kernel)
    have s2 := step s1 PrimeCert.p19729970431567772785940905921 (by decide) (by decide +kernel)
    have s3 := step s2 PrimeCert.p9864985215783886392970452961 (by decide) (by decide +kernel)
    exact badChild (d:=11) s3 (by decide) (by decide +kernel)
  · have src := root (p:=383521) hd (by norm_num) (by decide) (by decide +kernel)
    exact badChild (d:=113) src (by decide) (by decide +kernel)
  · have src := root (p:=27361) hd (by norm_num) (by decide) (by decide +kernel)
    have s1 := step (c:=13681) src (by norm_num) (by decide) (by decide +kernel)
    have s2 := step (c:=6841) s1 (by norm_num) (by decide) (by decide +kernel)
    exact badChild (d:=11) s2 (by decide) (by decide +kernel)
  · have src := root hd PrimeCert.p43717618369 (by decide) (by decide +kernel)
    exact badChild (d:=17) src (by decide) (by decide +kernel)
  · exact badSeed (d:=929) hd (by decide) (by decide +kernel)
  · have src := root (p:=8929) hd (by norm_num) (by decide) (by decide +kernel)
    exact badChild (d:=47) src (by decide) (by decide +kernel)
  · exact badSeed (d:=80513) hd (by decide) (by decide +kernel)
  · have src := root hd PrimeCert.p12239719573537 (by decide) (by decide +kernel)
    exact badChild (d:=83) src (by decide) (by decide +kernel)
  · have src := root (p:=4129) hd (by norm_num) (by decide) (by decide +kernel)
    exact badChild (d:=59) src (by decide) (by decide +kernel)
  · exact badSeed (d:=3308801) hd (by decide) (by decide +kernel)
  · exact badSeed (d:=1697) hd (by decide) (by decide +kernel)
  · exact badSeed (d:=25342605037666235678081) hd (by decide +kernel) (by decide +kernel)

theorem low_prime_cutoff {a e : ℕ} {P : Finset ℕ} (ha : a%16=8)
    (pr : ∀ p∈P, p.Prime ∧ p≠2) (m5 : 5∈P)
    (bal : (2^a+1)*(257^e+1)*(∏ p∈P,(p+1)) = 2^(a+1)*257^e*(∏ p∈P,p)) :
    (∀ r : ℕ, r.Prime → r∣a/8 → 61≤r) ∧ (a=8 ∨ 488≤a) := by
  have ban := exclusions ha pr m5 bal
  have small : ∀ r : Fin 61, r.val.Prime → r.val=2 ∨
      r.val∈([3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59] : List ℕ) := by decide +kernel
  have lower (r : ℕ) (rp : r.Prime) (hd : r∣a/8) : 61≤r := by
    by_contra! h
    obtain h2 | hs := small ⟨r,h⟩ rp
    · change r=2 at h2
      subst r
      omega
    · exact ban r hs hd
  refine ⟨lower,?_⟩
  by_cases ht : a/8=1
  · left
    omega
  · have hp := Nat.minFac_prime ht
    have hmin := lower _ hp (Nat.minFac_dvd (a/8))
    have hin : (a/8).minFac ≤ a/8 :=
      Nat.le_of_dvd (by omega) (Nat.minFac_dvd _)
    right
    omega

/-- The global algebraic hypotheses suffice for both restrictions on the exponent. -/
theorem actual_low_indices {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (h8 : padicValNat 2 n %16=8) (five : 5∣n) :
    let a := padicValNat 2 n
    (∀ r : ℕ, r.Prime → r∣a/8 → 61≤r) ∧ (a=8 ∨ 488≤a) := by
  obtain ⟨pr,m5,_,bal⟩ := Weight257.original_balance h unique five
  exact low_prime_cutoff h8 (fun p hp => ⟨(pr p hp).1,(pr p hp).2.1⟩) m5 bal

end OMA.Weight257LowStrong

/-
# The first successive support choices in the repeated-257 branch

For a finite set P of odd primes satisfying the unitary-perfect balance,
assume 5 ∈ P, 257 ∉ P and a,e ≥ 32. The six primes 3, 5, 7, 19, 31
and 223 are compulsory. Either 607 occurs and exactly one of 3967
and 4111 occurs, or 991 and 1783 occur and at least one of 4111 and
8191 occurs. The cases exclude each other. The analytic estimate for
the tail uses the ancestor's finite-path theorem and explicit rational
weights. The Lean kernel checks every rational and finite comparison.
-/
/- Tail estimates for the finite prime forests in the repeated-257 branch.
They hold for arbitrarily large finite sets and for all exponents in the
specified ranges. No bound on the power of 257 is required. -/

namespace OMA.Weight257Roots
open Finset

def beta (p : ℕ) : ℚ := ((p : ℚ)+1)/((p : ℚ)-1)

def deficit (p : ℕ) : ℚ := 2/((p : ℚ)+1)

private theorem product_of_complements {ι : Type*} (s : Finset ι) (w : ι → ℚ)
    (hw : ∀ i∈s, 0≤w i ∧ w i≤1) :
    1-(∑ i∈s,w i) ≤ ∏ i∈s,(1-w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have wa := hw a (by simp)
    have ws (i) (hi : i∈s) := hw i (mem_insert_of_mem hi)
    have nonneg : 0 ≤ ∑ i∈s, w i := sum_nonneg fun i hi => (ws i hi).1
    rw [sum_insert ha,prod_insert ha]
    calc
      _ ≤ (1-w a)*(1-∑ i∈s,w i) := by nlinarith [mul_nonneg wa.1 nonneg]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih ws) (sub_nonneg.mpr wa.2)

private theorem product_bound (s : Finset ℕ) {b : ℚ} (h : ∀p∈s,2≤p)
    (hb : b<1) (sum_bound : ∑ p∈s,deficit p ≤ b) :
    ∏ p∈s,beta p ≤ 1/(1-b) := by
  have hp (p : ℕ) (m : p∈s) : (2:ℚ) ≤ p := by exact_mod_cast h p m
  have wd (p : ℕ) (m : p∈s) : 0≤deficit p ∧ deficit p≤1 := by
    have := hp p m
    constructor
    · unfold deficit; positivity
    · unfold deficit
      apply (div_le_iff₀ (by positivity)).mpr
      linarith
  have comp := product_of_complements s deficit wd
  have bridge : ∏ p∈s,beta p = (∏ p∈s,(1-deficit p))⁻¹ := by
    rw [← prod_inv_distrib]
    apply prod_congr rfl
    intro p m
    have := hp p m
    unfold beta deficit
    have eqn : 1-2/((p:ℚ)+1) = ((p:ℚ)-1)/((p:ℚ)+1) := by
      field_simp
      ring
    rw [eqn,inv_div]
  rw [bridge, ← one_div]
  exact one_div_le_one_div_of_le (sub_pos.mpr hb) ((sub_le_sub_left sum_bound 1).trans comp)

private theorem sum_powers (s : Finset ℕ) (m : ℕ) {x : ℚ}
    (hx : 0≤x) (h1 : x<1) (hm : ∀k∈s,m≤k) :
    ∑ k∈s,x^k ≤ x^m / (1-x) := by
  let n := s.sup id + 1
  have sub : s ⊆ Ico m n := by
    intro k hk
    have bound : k ≤ s.sup id := le_sup (f:=id) hk
    exact mem_Ico.mpr ⟨hm k hk,by dsimp [n]; omega⟩
  exact (sum_le_sum_of_subset_of_nonneg sub fun i _ _ => pow_nonneg hx i).trans
    (geom_sum_Ico_le_of_lt_one hx h1)

private theorem rectangle_mass (s : Finset (ℕ×ℕ)) (K L : ℕ)
    (h : ∀ z∈s, K≤z.1 ∧ L≤z.2) :
    ∑ z∈s, 2*((1/2:ℚ)^z.1*(1/257:ℚ)^z.2) ≤
      2*(((1/2:ℚ)^K/(1-1/2))*((1/257:ℚ)^L/(1-1/257))) := by
  classical
  let A := s.image Prod.fst
  let B := s.image Prod.snd
  have hA := sum_powers A K (x:=(1/2:ℚ)) (by norm_num) (by norm_num) (by
    intro k hk
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hk
    exact (h u hu).1)
  have hB := sum_powers B L (x:=(1/257:ℚ)) (by norm_num) (by norm_num) (by
    intro k hk
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hk
    exact (h u hu).2)
  have sub : s ⊆ A ×ˢ B := by
    intro z hz
    exact mem_product.mpr ⟨mem_image_of_mem _ hz, mem_image_of_mem _ hz⟩
  calc
    _ ≤ ∑ z∈A ×ˢ B, 2*((1/2:ℚ)^z.1*(1/257:ℚ)^z.2) :=
      sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    _ = 2*((∑ k∈A,(1/2:ℚ)^k)*(∑ l∈B,(1/257:ℚ)^l)) := by
      rw [← mul_sum, sum_product, sum_mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul hA hB (sum_nonneg (fun i _ => by positivity)) (by positivity)

private theorem mixed_repr {p k l : ℕ} (h : p+1=2^k*257^l) :
    deficit p = 2*((1/2:ℚ)^k*(1/257:ℚ)^l) := by
  have e : (p:ℚ)+1=(2:ℚ)^k*(257:ℚ)^l := by exact_mod_cast h
  rw [deficit,e]
  simp [div_eq_mul_inv,mul_comm]

/-- Sum of the reciprocals indexed by any rectangle of mixed exponents. -/
theorem mixed_sum_from (s : Finset ℕ) (K L : ℕ)
    (repr : ∀p∈s,∃ k l : ℕ, K≤k ∧ L≤l ∧ p+1=2^k*257^l) :
    ∑ p∈s,deficit p ≤ 2*(((1/2:ℚ)^K/(1-1/2))*((1/257:ℚ)^L/(1-1/257))) := by
  classical
  have ex (p : ℕ) : ∃ z : ℕ×ℕ, p∈s → K≤z.1 ∧ L≤z.2 ∧ p+1=2^z.1*257^z.2 := by
    by_cases hp : p∈s
    · obtain ⟨k,l,hk,hl,e⟩ := repr p hp
      exact ⟨(k,l),fun _ => ⟨hk,hl,e⟩⟩
    · exact ⟨(0,0),fun h => (hp h).elim⟩
  choose f hf using ex
  have inj : Set.InjOn f (↑s : Set ℕ) := by
    intro p hp q hq eqf
    have a := (hf p hp).2.2
    have b := (hf q hq).2.2
    rw [eqf,b.symm] at a
    omega
  have terms : ∑ p∈s, deficit p = ∑ z∈s.image f, 2*((1/2:ℚ)^z.1*(1/257:ℚ)^z.2) := by
    rw [sum_image inj]
    exact sum_congr rfl fun p hp => mixed_repr (hf p hp).2.2
  rw [terms]
  exact rectangle_mass (s.image f) K L (by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    exact ⟨(hf p hp).1,(hf p hp).2.1⟩)

private theorem mersenne_sum (s : Finset ℕ) (pr : ∀p∈s,p.Prime)
    (repr : ∀p∈s,∃ k : ℕ, p+1=2^k) (low : ∀p∈s,31≤p) :
    ∑ p∈s,deficit p ≤ 41/512 := by
  classical
  have ex (p : ℕ) : ∃ k : ℕ, p∈s → p+1=2^k := by
    by_cases hp : p∈s
    · obtain ⟨k,hk⟩ := repr p hp
      exact ⟨k,fun _ => hk⟩
    · exact ⟨0,fun h => (hp h).elim⟩
  choose f hf using ex
  have inj : Set.InjOn f (↑s : Set ℕ) := by
    intro p hp q hq heq
    have ep := hf p hp
    have eq := hf q hq
    rw [heq,← eq] at ep
    omega
  let A := s.image f
  let H := A.filter fun k => 11≤k
  let small : Finset ℕ := {5,7}
  have small_table : ∀ t : Fin 11, 31≤2^t.val-1 → Nat.Prime (2^t.val-1) →
      t.val=5 ∨ t.val=7 := by decide +kernel
  have subset : A ⊆ small ∪ H := by
    intro k hk
    by_cases high : 11≤k
    · exact mem_union_right _ (mem_filter.mpr ⟨hk,high⟩)
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
    have ep := hf p hp
    have sub : 2^f p-1=p := by omega
    have small7 := small_table ⟨f p,by omega⟩ (sub ▸ low p hp) (sub ▸ pr p hp)
    exact mem_union_left _ (by simpa [small] using small7)
  have dis : Disjoint small H := by
    apply disjoint_left.mpr
    intro k lo hi
    have := (mem_filter.mp hi).2
    simp only [small,mem_insert,mem_singleton] at lo
    omega
  have tailBound := sum_powers H 11 (x:=(1/2:ℚ)) (by norm_num) (by norm_num)
      (fun k hk => (mem_filter.mp hk).2)
  have small_sum : (∑ k∈small,(1/2:ℚ)^k)=5/128 := by decide +kernel
  have total := sum_le_sum_of_subset_of_nonneg (f:=fun k => (1/2:ℚ)^k) subset (by intros; positivity)
  rw [sum_union dis,small_sum] at total
  norm_num at tailBound
  have conv : (∑ p∈s,deficit p) = 2*∑ k∈A,(1/2:ℚ)^k := by
    rw [mul_sum, sum_image inj]
    apply sum_congr rfl
    intro p hp
    have ep : (p:ℚ)+1=(2:ℚ)^f p := by exact_mod_cast hf p hp
    rw [deficit,ep]
    simp [div_eq_mul_inv]
  rw [conv]
  linarith

/-- All prime Mersenne roots after the two small primes 3 and 7. -/
theorem mersenne_bound (s : Finset ℕ) (pr : ∀p∈s,p.Prime)
    (repr : ∀p∈s,∃ k : ℕ, p+1=2^k) (low : ∀p∈s,31≤p) :
    ∏ p∈s,beta p ≤ 512/471 := by
  have result := product_bound s (fun p hp => (pr p hp).two_le) (b:=(41/512:ℚ)) (by norm_num)
    (mersenne_sum s pr repr low)
  norm_num at result
  exact result

/-- A dyadic layer above a threshold contributes at most four over the
threshold, uniformly in its fixed odd part. -/
theorem layer_threshold (s : Finset ℕ) {D M : ℕ} (hd : 0<D) (hm : 0<M)
    (repr : ∀p∈s,∃ k : ℕ, p+1=2^k*D) (large : ∀p∈s,M≤p+1) :
    ∑ p∈s,deficit p ≤ 4/(M:ℚ) := by
  classical
  by_cases empty : s=∅
  · subst s
    simp only [sum_empty]
    positivity
  have ex (p : ℕ) : ∃ k : ℕ, p∈s → p+1=2^k*D := by
    by_cases hs : p∈s
    · obtain ⟨k,hk⟩ := repr p hs
      exact ⟨k,fun _ => hk⟩
    · exact ⟨0,fun h => (hs h).elim⟩
  choose f hf using ex
  have inj : Set.InjOn f (↑s : Set ℕ) := by
    intro p hp q hq hh
    have ep := hf p hp
    rw [hh,← hf q hq] at ep
    omega
  let A := s.image f
  have nonempty : A.Nonempty := (Finset.nonempty_iff_ne_empty.mpr empty).image f
  let k0 := A.min' nonempty
  have k0mem : k0∈A := A.min'_mem nonempty
  obtain ⟨p0,p0m,p0e⟩ := mem_image.mp k0mem
  have max_val : M ≤ 2^k0*D := by
    rw [← p0e, ← hf p0 p0m]
    exact large p0 p0m
  have maxQ : (M:ℚ) ≤ (2:ℚ)^k0*D := by exact_mod_cast max_val
  have sumA := sum_powers A k0 (x:=(1/2:ℚ)) (by norm_num) (by norm_num) (fun k hk => A.min'_le k hk)
  have conv : (∑ p∈s,deficit p) = 2/(D:ℚ)*(∑ k∈A,(1/2:ℚ)^k) := by
    rw [mul_sum,sum_image inj]
    apply sum_congr rfl
    intro p hp
    have ep : (p:ℚ)+1=(2:ℚ)^f p*(D:ℚ) := by exact_mod_cast hf p hp
    rw [deficit,ep]
    simp [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
  calc
    _ = _ := conv
    _ ≤ 2/(D:ℚ)*((1/2:ℚ)^k0/(1-1/2)) := mul_le_mul_of_nonneg_left sumA (by positivity)
    _ = 4/((2:ℚ)^k0*D) := by
      rw [div_pow,one_pow]
      norm_num
      ring
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hm) maxQ

/-- Uniform mixed-root tail bound above a chosen threshold.  The first L
odd-exponent layers contribute at most 4/M apiece and all later layers
together at most 3/M. -/
theorem mixed_threshold (s : Finset ℕ) {M L : ℕ} (hm : 0<M) (cut : M≤257^(L+1))
    (repr : ∀p∈s,∃ k l : ℕ, 1≤k ∧ 1≤l ∧ p+1=2^k*257^l)
    (large : ∀p∈s,M≤p+1) :
    ∑ p∈s,deficit p ≤ (4*(L:ℚ)+3)/(M:ℚ) := by
  classical
  have ex (p : ℕ) : ∃ z : ℕ×ℕ, p∈s → 1≤z.1 ∧ 1≤z.2 ∧ p+1=2^z.1*257^z.2 := by
    by_cases hp : p∈s
    · obtain ⟨k,l,hk,hl,eq⟩ := repr p hp
      exact ⟨(k,l),fun _ => ⟨hk,hl,eq⟩⟩
    · exact ⟨(0,0),fun h => (hp h).elim⟩
  choose f hf using ex
  let u := s.filter fun p => (f p).2≤L
  have sub : u⊆s := filter_subset _ _
  have small_l (p : ℕ) (hp : p∈u) : (f p).2 ∈ Icc 1 L :=
    mem_Icc.mpr ⟨(hf p (sub hp)).2.1, (mem_filter.mp hp).2⟩
  have small : ∑ p∈u,deficit p ≤ (L:ℚ)*(4/(M:ℚ)) := by
    rw [← sum_fiberwise_of_maps_to small_l deficit]
    calc
      _ ≤ ∑ _l∈Icc 1 L, (4/(M:ℚ)) := by
        apply sum_le_sum
        intro l _
        apply layer_threshold _ (D:=257^l) (by positivity) hm
        · intro p hp
          obtain ⟨pu,eq⟩ := mem_filter.mp hp
          exact ⟨(f p).1,by simpa only [← eq] using (hf p (sub pu)).2.2⟩
        · exact fun p hp => large p (sub (mem_filter.mp hp).1)
      _ = _ := by simp
  have extra := mixed_sum_from (s\u) 1 (L+1) (by
    intro p hp
    obtain ⟨hs,hu⟩ := mem_sdiff.mp hp
    have e := hf p hs
    exact ⟨(f p).1,(f p).2,e.1,by
      by_contra! short
      exact hu (mem_filter.mpr ⟨hs,by omega⟩),e.2.2⟩)
  have cutQ : (M:ℚ)≤(257:ℚ)^(L+1) := by exact_mod_cast cut
  have high : ∑ p∈s\u, deficit p ≤ 3/(M:ℚ) := calc
    _ ≤ _ := extra
    _ = (257/128:ℚ)/(257:ℚ)^(L+1) := by
      rw [show (1/257:ℚ)^(L+1)=1/(257:ℚ)^(L+1) by rw [div_pow,one_pow]]
      norm_num
      ring
    _ ≤ 3/(257:ℚ)^(L+1) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hm) cutQ
  have total := sum_sdiff sub (f:=deficit)
  calc
    ∑ p∈s,deficit p = (∑ p∈u,deficit p)+(∑ p∈s\u,deficit p) := by linarith
    _ ≤ (L:ℚ)*(4/M)+3/M := add_le_add small high
    _ = _ := by ring

/-- A common bound for both Mersenne and mixed leaves beyond M. -/
theorem combined_threshold (s : Finset ℕ) {M L : ℕ} (hm : 0<M)
    (cut : M≤257^(L+1)) (room : 4*L+7 < M) (low : ∀p∈s,2≤p)
    (large : ∀p∈s,M≤p+1)
    (repr : ∀p∈s,(∃ k : ℕ, p+1=2^k) ∨ (∃k l : ℕ,1≤k ∧ 1≤l ∧ p+1=2^k*257^l)) :
    ∏ p∈s,beta p ≤ (M:ℚ)/((M:ℚ)-4*(L:ℚ)-7) := by
  classical
  let u := s.filter fun p => ∃k : ℕ, p+1=2^k
  have sub : u⊆s := filter_subset _ _
  have pure := layer_threshold u (D:=1) (by decide) hm (by
    intro p hp
    obtain ⟨k,e⟩ := (mem_filter.mp hp).2
    exact ⟨k,by simpa using e⟩) (fun p hp => large p (sub hp))
  have mixed := mixed_threshold (s\u) hm cut (by
    intro p hp
    obtain ⟨hs,hu⟩ := mem_sdiff.mp hp
    rcases repr p hs with yes|yes
    · exact (hu (mem_filter.mpr ⟨hs,yes⟩)).elim
    · exact yes) (fun p hp => large p (mem_sdiff.mp hp).1)
  have eqn := sum_sdiff sub (f:=deficit)
  have w : (4:ℚ)*L+7<M := by exact_mod_cast room
  have pos : (0:ℚ)<M := by exact_mod_cast hm
  have mass : ∑ p∈s,deficit p ≤ (4*(L:ℚ)+7)/(M:ℚ) := by
    rw [show (4*(L:ℚ)+7)/(M:ℚ) = (4*(L:ℚ)+3)/M+4/M by ring]
    rw [← eqn]
    exact add_le_add mixed pure
  have r := product_bound s low (b:=(4*(L:ℚ)+7)/(M:ℚ)) (by
    apply (div_lt_iff₀ pos).mpr
    simpa using w) mass
  refine r.trans_eq ?_
  have den : (M:ℚ)-4*(L:ℚ)-7 ≠ 0 := by linarith
  have den' : 1-((4:ℚ)*L+7)/M ≠ 0 := sub_ne_zero.mpr (ne_of_gt (a:=1) (by
    apply (div_lt_iff₀ pos).mpr
    simpa using w))
  apply (div_eq_div_iff den' den).mpr
  field_simp [pos.ne']
  ring

end OMA.Weight257Roots

/- The factor 7 when 5 is simple and 257 is the sole repeated odd prime.

The finite path bound, the Mersenne product estimate, and the geometric
product for roots supported on two primes are the Graham-type lemmas in
the accepted ancestor by @studer. For the path starting at 3 we retain its
unique successor 5 and the lower bound 19 on the next successor. -/



/- Finite path certificates with the dyadic and 257-root tails bounded above a common threshold. -/

namespace OMA.Weight257Strong
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
abbrev A (p : ℕ) : ℚ := 1+1/(p:ℚ)
abbrev B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
def W : List (ℕ × ℚ) → ℕ → ℚ
  | [],p => B p
  | x::xs,p => if x.1=p then x.2 else W xs p

theorem W_bounds {t : List (ℕ × ℚ)} (ok : t.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true)
    {p : ℕ} (hp : 2≤p) : A p≤W t p ∧ W t p≤B p := by
  induction t with
  | nil => exact ⟨one_add_le_B hp,le_rfl⟩
  | cons x xs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨v,vs⟩ := ok
    by_cases h : x.1=p
    · rw [W,if_pos h,←h]
      exact of_decide_eq_true v
    · simpa [W,h] using ih vs

theorem W_key {t : List (ℕ × ℚ)} {p : ℕ} (h : W t p≠B p) : p∈t.map Prod.fst := by
  induction t with
  | nil => exact (h rfl).elim
  | cons x xs ih =>
    by_cases e : x.1=p
    · exact List.mem_cons.mpr (Or.inl e.symm)
    · exact List.mem_cons.mpr (Or.inr (ih (by simpa [W,e] using h)))

structure Rules (P : Finset ℕ) : Prop where
  prime : ∀p∈P,p.Prime
  outside : 257∉P
  child : ∀{p c}, p∈P → c.Prime → c≠2 → c≠257 → c∣p+1 → c∈P
  same : ∀{p q c}, p∈P → q∈P → c.Prime → c≠2 → c≠257 → c∣p+1 → c∣q+1 → p=q
  square : ∀{p c}, p∈P → c.Prime → c≠2 → c≠257 → ¬c*c∣p+1
  three : ∀{p}, p∈P → 3∣p+1 → p=5
  light : ∀ S ⊆ P, (∏p∈S,A p)<2

structure Known (P : Finset ℕ) (yes no : List ℕ) : Prop where
  r : Rules P
  has : ∀ p∈yes,p∈P
  lacks : ∀ p∈no,p∉P

theorem buildRules {a e : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2)
    (no257 : 257∉P) (h5 : 5∈P)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : Rules P := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257^e → c∈({257}:Finset ℕ) := prime_dvd_prime_pow (by decide +kernel)
  obtain ⟨ch,_,u,_,_,sq,_,_⟩ := facts pr hK bal
  refine ⟨fun p hp => (pr p hp).1,no257,
    fun {p c} hp hc h2 h257 hd => ch c hc h2 (by simpa using h257) p hp hd,
    fun {p q c} hp hq hc h2 h257 hd hd' => u c hc h2 (by simpa using h257) p hp q hq hd hd',
    fun {p c} hp hc h2 h257 => sq c hc h2 (by simpa using h257) p hp,
    fun {p} hp hd => u 3 (by decide) (by decide) (by decide) p hp 5 h5 hd (by decide),?_⟩
  intro S hS
  have hpos : 0<(∏p∈P,(p:ℚ)) := Finset.prod_pos fun p hp => by exact_mod_cast (pr p hp).1.pos
  have eq : (∏p∈P,A p) = (∏p∈P,((p:ℚ)+1))/(∏p∈P,(p:ℚ)) := by
    rw [←Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hn : (0:ℚ)<p := by exact_mod_cast (pr p hp).1.pos
    unfold A
    field_simp
  have cast := congrArg (Nat.cast : ℕ → ℚ) bal
  push_cast at cast
  rw [pow_succ] at cast
  have hprod : 0<(∏p∈P,((p:ℚ)+1)) := Finset.prod_pos fun p hp => by positivity
  have low : (∏p∈P,A p)<2 := by
    rw [eq,div_lt_iff₀ hpos]
    by_contra! h
    have hmul := mul_le_mul_of_nonneg_left h (show (0:ℚ)≤2^a*257^e by positivity)
    nlinarith only [cast,hmul,hprod,mul_pos (by positivity : (0:ℚ)<2^a) hprod,
      mul_pos (by positivity : (0:ℚ)<257^e) hprod]
  exact lt_of_le_of_lt (Finset.prod_le_prod_of_subset_of_one_le hS
    (fun i _ => by unfold A; positivity) (fun i _ _ => le_add_of_nonneg_right (by positivity))) low

def optionOK (c k d : ℕ) (xs : List ℕ) : Prop :=
  let p := c*k-1
  p∈xs ∨ p≤1 ∨ (p≠5 ∧ 3∣p+1) ∨ (1<d ∧ d<p ∧ d∣p) ∨
    (d.Prime ∧ d≠2 ∧ d≠257 ∧ d∣p+1 ∧ d<c)
instance (c k d : ℕ) (xs : List ℕ) : Decidable (optionOK c k d xs) := by
  unfold optionOK
  infer_instance

theorem window {P : Finset ℕ} (r : Rules P) {p c K : ℕ} (xs hints : List ℕ)
    (hp : p∈P) (edge : c∣p+1)
    (least : ∀ d : ℕ, d.Prime → d≠2 → d∉({257}:Finset ℕ) → d∣p+1 → c≤d)
    (far : p+1<c*K) (pos : 0<c)
    (checked : (List.range K).all (fun k => decide (optionOK c k (hints[k]?.getD 1) xs))=true) : p∈xs := by
  obtain ⟨k,eq⟩ := edge
  have h : k<K := by rwa [eq,Nat.mul_lt_mul_left pos] at far
  have v := of_decide_eq_true (List.all_eq_true.mp checked k (List.mem_range.mpr h))
  have shift : c*k-1=p := by omega
  unfold optionOK at v
  simp only [shift] at v
  rcases v with hv|low|⟨not5,h3⟩|⟨d1,dp,dv⟩|⟨pr,n2,n257,dv,lt⟩
  · exact hv
  · have := (r.prime p hp).two_le; omega
  · exact (not5 (r.three hp h3)).elim
  · rcases (Nat.dvd_prime (r.prime p hp)).mp dv with u|u <;> omega
  · exact (Nat.not_lt_of_ge (least _ pr n2 (by simpa using n257) dv) lt).elim

def smallRoots : Finset ℕ := {3,7,31,127,4111,8191,16447,131071}

private def rootDiv : ℕ → ℕ → ℕ
  | 0,1 => 2
  | 0,2 => 2
  | 1,1 => 3
  | 1,2 => 7
  | 2,1 => 13
  | 3,1 => 3
  | 4,0 => 3
  | 5,1 => 3
  | 6,0 => 3
  | 7,1 => 3
  | 8,0 => 3
  | 8,1 => 11
  | 9,0 => 7
  | 9,1 => 3
  | 10,0 => 3
  | 11,0 => 23
  | 12,0 => 3
  | 14,0 => 3
  | 15,0 => 7
  | 16,0 => 3
  | 18,0 => 3
  | _, _ => 1

private theorem finite_roots {q : ℕ} (pr : q.Prime) (odd : q≠2) (sm : q<262144)
    (leaf : ∀ c, c.Prime → c≠2 → c∣q+1 → c∈({257}:Finset ℕ)) : q∈smallRoots := by
  obtain ⟨k,j,h⟩ := two_pow_mul_pow_of_odd_primes_eq (M:=q+1) (z:=257) (by omega)
    (fun c hc h2 hd => Finset.mem_singleton.mp (leaf c hc h2 hd))
  have kp : 1≤2^k := Nat.one_le_two_pow
  have jp : 1≤257^j := Nat.one_le_pow j 257 (by decide)
  have ksmall : k<20 := by
    by_contra! large
    have w := Nat.pow_le_pow_right (by decide : 0<2) large
    norm_num at w
    nlinarith [Nat.mul_le_mul_left (2^k) jp]
  have jsmall : j<3 := by
    by_contra! large
    have w := Nat.pow_le_pow_right (by decide : 0<257) large
    norm_num at w
    nlinarith [Nat.mul_le_mul_right (257^j) kp]
  have valid : ∀ k : Fin 20, ∀ j : Fin 3, let n := 2^k.val*257^j.val-1
      n<262144 → n∈smallRoots ∨ n≤1 ∨ n=2 ∨ (1<rootDiv k j ∧ rootDiv k j<n ∧ rootDiv k j∣n) ∨ 3∣n+1 := by decide +kernel
  have val := valid ⟨k,ksmall⟩ ⟨j,jsmall⟩
  have m : 2^k*257^j-1=q := by omega
  dsimp only at val
  rw [m] at val
  obtain yes|low|two|cop|th := val sm
  · exact yes
  · have := pr.two_le; omega
  · exact (odd two).elim
  · obtain ⟨une,lt,div⟩ := cop
    rcases (Nat.dvd_prime pr).mp div with h|h <;> omega
  · have := leaf 3 (by decide) (by decide) th
    norm_num at this

theorem cap {a e : ℕ} {P R : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2) (ha : 32≤a) (he : 32≤e)
    (balance : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (w : ℕ→ℚ) (bounds : ∀p∈P,A p≤w p ∧ w p≤B p)
    (steps : ∀ p∈P, ∀ c∈P, c∣p+1 →
      (∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→c≤d) → w c≠B c → A c*w p≤w c)
    (keep : ∀p∈P,p∈smallRoots→p∈R) (ones : ∀p∈R,1≤w p) :
    (2:ℚ)≤ (4294967297/4294967296)^2*(∏p∈R,w p)*(262144/262129) := by
  classical
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257^e → c∈({257}:Finset ℕ) := prime_dvd_prime_pow (by decide +kernel)
  obtain ⟨L,sub,leaf,ineq⟩ := master_gen pr hK (by positivity) balance w bounds steps
  let U := L.filter (fun p => p<262144)
  let V := L.filter (fun p => ¬p<262144)
  have vp (p : ℕ) (hp : p∈V) : p∈P := sub (Finset.mem_filter.mp hp).1
  have wpos (p : ℕ) (hp : p∈P) : 0≤w p := by
    apply le_trans _ (bounds p hp).1
    unfold A
    positivity
  have low : ∏p∈U,w p ≤ ∏p∈R,w p := Finset.prod_le_prod_of_subset_of_one_le
    (fun p hp => let v := Finset.mem_filter.mp hp; keep p (sub v.1)
      (finite_roots (pr p (sub v.1)).1 (pr p (sub v.1)).2 v.2 (leaf p v.1)))
    (fun p hp => wpos p (sub (Finset.mem_filter.mp hp).1)) (fun p hp _ => ones p hp)
  have upper : ∏p∈V,w p ≤ (262144/262129:ℚ) := by
    calc _ ≤ ∏p∈V,OMA.Weight257Roots.beta p := Finset.prod_le_prod
            (fun p hp => wpos p (vp p hp)) (fun p hp => (bounds p (vp p hp)).2)
         _ ≤ _ := by
           have h := OMA.Weight257Roots.combined_threshold V (M:=262144) (L:=2) (by decide)
             (by decide) (by decide) (fun p hp => (pr p (vp p hp)).1.two_le)
             (fun p hp => by have := (Finset.mem_filter.mp hp).2; omega) (fun p hp => by
               by_cases h : ∃k,p+1=2^k
               · exact Or.inl h
               · exact Or.inr (zleaf_form (by decide +kernel : Nat.Prime 257) (by decide)
                   (pr p (vp p hp)).1 (pr p (vp p hp)).2 (leaf p (Finset.mem_filter.mp hp).1) h))
           norm_num at h ⊢
           exact h
  have fac : (1+1/(2:ℚ)^a)*(((1+257^e:ℕ):ℚ)/((257^e:ℕ):ℚ)) ≤ (4294967297/4294967296:ℚ)^2 := by
    have x : (4294967296:ℚ)≤2^a := by
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) ha)
    have y : (4294967296:ℚ)≤257^e := by
      calc (4294967296:ℚ) ≤ 257^32 := by norm_num
           _ ≤ _ := pow_le_pow_right₀ (by norm_num) he
    have w₁ : (1:ℚ)/2^a≤1/4294967296 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have w₂ : (((1+257^e:ℕ):ℚ)/((257^e:ℕ):ℚ)) ≤ (4294967297/4294967296:ℚ) := by
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    rw [pow_two]
    exact mul_le_mul (by linarith) w₂ (by positivity) (by norm_num)
  have prodR : 0≤∏p∈R,w p := Finset.prod_nonneg fun p hp => (zero_le_one.trans (ones p hp))
  have sEq : (∏p∈U,w p)*(∏p∈V,w p)=∏p∈L,w p := Finset.prod_filter_mul_prod_filter_not L _ _
  rw [←sEq] at ineq
  refine ineq.trans ?_
  rw [mul_assoc ((4294967297/4294967296:ℚ)^2)]
  exact mul_le_mul fac (mul_le_mul low upper (Finset.prod_nonneg fun p hp => wpos p (vp p hp)) prodR)
    (mul_nonneg (Finset.prod_nonneg fun p hp => wpos p (sub (Finset.mem_filter.mp hp).1))
      (Finset.prod_nonneg fun p hp => wpos p (vp p hp))) (by positivity)

end OMA.Weight257Strong

namespace OMA.Weight257ProofTable
open Finset OMA.Weight257Strong

abbrev PrimeEdge (c p : ℕ) := c.Prime ∧ c≠2 ∧ c≠257 ∧ c∣p+1

theorem threeOut {P : Finset ℕ} (r : Rules P) {p : ℕ}
    (h : 3∣p+1 ∧ p≠5) : p∉P :=
  fun hp => h.2 (r.three hp h.1)

theorem childOut {P : Finset ℕ} (r : Rules P) {p c : ℕ}
    (e : PrimeEdge c p) (absent : c∉P) : p∉P :=
  fun hp => absent (r.child hp e.1 e.2.1 e.2.2.1 e.2.2.2)

theorem squareOut {P : Finset ℕ} (r : Rules P) {p c : ℕ}
    (h : c.Prime ∧ c≠2 ∧ c≠257 ∧ c*c∣p+1) : p∉P :=
  fun hp => r.square hp h.1 h.2.1 h.2.2.1 h.2.2.2

theorem sameOut {P : Finset ℕ} (r : Rules P) {p q c : ℕ} (known : q∈P)
    (h : PrimeEdge c p ∧ c∣q+1 ∧ p≠q) : p∉P :=
  fun hp => h.2.2 (r.same hp known h.1.1 h.1.2.1 h.1.2.2.1 h.1.2.2.2 h.2.1)

theorem heavyOut {P : Finset ℕ} {yes no : List ℕ} (h : Known P yes no)
    (p : ℕ) (small : List ℕ)
    (contains : small.all (fun q => decide (q=p ∨ q∈yes))=true)
    (heavy : 2 ≤ ∏q∈small.toFinset,A q) : p∉P := by
  intro hp
  apply (not_le_of_gt (h.r.light _ ?_)) heavy
  intro q hq
  have mem : q∈small := by simpa using hq
  have entry := of_decide_eq_true (List.all_eq_true.mp contains q mem)
  obtain eq|eq := entry
  · exact eq ▸ hp
  · exact h.has q eq

theorem farWeight {P : Finset ℕ} (r : Rules P) {t : List (ℕ × ℚ)}
    (rows : t.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true)
    {p q c : ℕ} (hp : p∈P) (two : 2≤q) (far : q≤p) (cap : A c*B q≤W t c) :
    A c*W t p≤W t c := by
  have m := (W_bounds rows (r.prime p hp).two_le).2.trans
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti two far)
  exact (mul_le_mul_of_nonneg_left m (by unfold A; positivity : 0≤A c)).trans cap

theorem windowHint {P : Finset ℕ} (r : Rules P) {p c K : ℕ} (xs : List ℕ) (pick : ℕ → ℕ)
    (hp : p∈P) (edge : c∣p+1)
    (least : ∀ d : ℕ, d.Prime → d≠2 → d∉({257}:Finset ℕ) → d∣p+1 → c≤d)
    (far : p+1<c*K) (pos : 0<c)
    (checked : (List.range K).all (fun j => decide (optionOK c j (pick j) xs))=true) : p∈xs := by
  apply window r xs ((List.range K).map pick) hp edge least far pos
  apply List.all_eq_true.mpr
  intro j hj
  simpa only [List.getElem?_map,List.getElem?_range (List.mem_range.mp hj),Option.map_some,
    Option.getD_some] using List.all_eq_true.mp checked j hj

/-- Most factors are immediate from the residue class of the multiplier modulo six. -/
def hintAt (special : List ℕ) (j : ℕ) : ℕ :=
  match j%6 with
  | 0 | 3 => 1
  | 1 | 5 => 2
  | 4 => 3
  | _ => special[j/6]?.getD 1

theorem hintStep {P : Finset ℕ} (r : Rules P) {t : List (ℕ × ℚ)}
    (rows : t.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true) {p c : ℕ} (K : ℕ) (xs sp : List ℕ)
    (hp : p∈P) (edge : c∣p+1) (least : ∀ d : ℕ, d.Prime → d≠2 → d∉({257}:Finset ℕ) → d∣p+1 → c≤d)
    (cap : 2≤c*K-1 ∧ A c*B (c*K-1)≤W t c)
    (checked : (List.range K).all (fun j => decide (optionOK c j (hintAt sp j) xs))=true)
    (rest : p∈xs → A c*W t p≤W t c) : A c*W t p≤W t c := by
  by_cases far : c*K ≤ p+1
  · exact farWeight r rows hp cap.1 (by omega) cap.2
  · exact rest (windowHint r xs (hintAt sp) hp edge least (by omega) (Nat.pos_of_dvd_of_pos edge p.succ_pos) checked)

theorem sameStep {P : Finset ℕ} {yes no : List ℕ} (h : Known P yes no) {t : List (ℕ × ℚ)} {p c : ℕ} (q : ℕ)
    (hp : p∈P) (edge : c∣p+1) (hq : q∈yes) (cp : c.Prime) (e : c≠2 ∧ c≠257 ∧ c∣q+1)
    (v : A c*W t q≤W t c) : A c*W t p≤W t c := by
  rwa [h.r.same hp (h.has q hq) cp e.1 e.2.1 edge e.2.2]

end OMA.Weight257ProofTable
open OMA.Weight257ProofTable


/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong
namespace OMA.Weight257Branch0

private abbrev H (P : Finset ℕ) := Known P [3,5,7,13,79] [19]

private def tbl : List (ℕ×ℚ) := [(3,(16228338771/10000000000)),
  (5,(6085627039/5000000000)),
  (7,(12315191539/10000000000)),
  (13,(2693948149/2500000000)),
  (79,(10142711731/10000000000)),
  (631,(5007963917/5000000000)),
  (1663,(2501523281/2500000000)),
  (2053,(1250618851/1250000000)),
  (4111,(2500932267/2500000000)),
  (8191,(10001911253/10000000000)),
  (8221,(5000648127/5000000000)),
  (16381,(2500172579/2500000000)),
  (16447,(10000687867/10000000000))]
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel

theorem reject {a e : ℕ} {P : Finset ℕ} (h : H P) (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a) (he : 32≤e)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : False := by
  have bad103 : 103∉P := heavyOut h 103 [3,5,7,13,79,103] (by decide) (by decide +kernel)
  have bad337 : 337∉P := squareOut h.r (c:=13) (by decide)
  have bad17 : 17∉P := threeOut h.r (by decide)
  have bad883 : 883∉P := childOut h.r (c:=17) (by decide) bad17
  have bad11 : 11∉P := threeOut h.r (by decide)
  have bad43 : 43∉P := childOut h.r (c:=11) (by decide) bad11
  have bad1117 : 1117∉P := childOut h.r (c:=43) (by decide) bad43
  have bad67 : 67∉P := childOut h.r (c:=17) (by decide) bad17
  have bad1741 : 1741∉P := childOut h.r (c:=67) (by decide) bad67
  have bad41 : 41∉P := threeOut h.r (by decide)
  have bad2131 : 2131∉P := childOut h.r (c:=41) (by decide) bad41
  have bad97 : 97∉P := squareOut h.r (c:=7) (by decide)
  have bad2521 : 2521∉P := childOut h.r (c:=97) (by decide) bad97
  have bad2677 : 2677∉P := childOut h.r (c:=103) (by decide) bad103
  have bad109 : 109∉P := sameOut h.r (c:=5) (h.has 79 (by decide)) (by decide)
  have bad2833 : 2833∉P := childOut h.r (c:=109) (by decide) bad109
  have bad59 : 59∉P := threeOut h.r (by decide)
  have bad3067 : 3067∉P := childOut h.r (c:=59) (by decide) bad59
  have bad157 : 157∉P := heavyOut h 157 [3,5,7,13,79,157] (by decide) (by decide +kernel)
  have bad31 : 31∉P := heavyOut h 31 [3,5,7,13,31] (by decide) (by decide +kernel)
  have bad127 : 127∉P := heavyOut h 127 [3,5,7,13,79,127] (by decide) (by decide +kernel)
  have final := cap (R:=({3,7,4111,8191,16447,131071}:Finset ℕ)) pr ha he bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[3,5,7,13,79,631,1663,2053,4111,8191,8221,16381,16447] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact sameStep h 5 hp edge (by decide) (by norm_num) (by decide) (by decide +kernel)
      · exact sameStep h 79 hp edge (by decide) (by norm_num) (by decide) (by decide +kernel)
      · exact sameStep h 13 hp edge (by decide) (by norm_num) (by decide) (by decide +kernel)
      · exact hintStep h.r rows 253 [103,337,883,1117,1663,1741,2053,2131,2521,2677,2833,3067] [5,1,7,7,1,5,17,11,11,7,5,1,31,5,1,5,19,7,5,11,5,1,1,17,7,5,1,1,47,11,5,7,1,23,1,5,1,41,7,1,5,11] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
          · exact (bad103 hp).elim
          · exact (bad337 hp).elim
          · exact (bad883 hp).elim
          · exact (bad1117 hp).elim
          · decide +kernel
          · exact (bad1741 hp).elim
          · decide +kernel
          · exact (bad2131 hp).elim
          · exact (bad2521 hp).elim
          · exact (bad2677 hp).elim
          · exact (bad2833 hp).elim
          · exact (bad3067 hp).elim
      · exact hintStep h.r rows 16 [157,631] [1,1,5] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl|rfl
          · exact (bad157 hp).elim
          · decide +kernel
      · exact hintStep h.r rows 397 [] [13,7,11,5,5,61,19,11,7,5,19,107,53,11,5,7,7,137,31,5,23,17,7,5,5,19,13,41,5,5,41,313,163,5,5,11,7,281,17,5,311,31,83,7,5,59,11,71,19,5,7,109,13,5,5,17,271,7,269,5,181,23,409,5,5,13] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact hintStep h.r rows 151 [] [5,53,31,79,13,5,13,7,11,23,5,17,109,5,7,5,7,97,5,11,5,7,67,5,73] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact hintStep h.r rows 123 [] [5,11,41,19,13,5,13,103,23,7,5,137,7,5,43,5,7,89,5,7,5] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact hintStep h.r rows 4 [8221] [1] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl
          · decide +kernel
      · exact hintStep h.r rows 4 [16381] [1] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl
          · decide +kernel
      · exact hintStep h.r rows 31 [] [41,13,11,5,5] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact hintStep h.r rows 16 [] [181,7,13] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact hintStep h.r rows 16 [] [7,5,7] hp edge least (by decide +kernel) (by decide +kernel) (by simp))
    (fun p hp hx => by
      simp only [smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · decide +kernel
      · decide +kernel
      · exact (bad31 hp).elim
      · exact (bad127 hp).elim
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257Branch0

/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong
namespace OMA.Weight257Branch1

private abbrev H (P : Finset ℕ) := Known P [3,5,7,13,103] [19,79]

private def tbl : List (ℕ×ℚ) := [(3,(3204618321/2000000000)),
  (5,(12017318703/10000000000)),
  (7,(6221450827/5000000000)),
  (13,(10887538947/10000000000)),
  (103,(10109857593/10000000000)),
  (823,(10012647423/10000000000)),
  (1279,(2503608063/2500000000)),
  (2557,(2501652119/2500000000)),
  (4111,(5002072763/5000000000)),
  (5113,(2500674147/2500000000)),
  (8191,(5001163817/5000000000)),
  (8221,(10001712611/10000000000)),
  (16381,(5000553323/5000000000)),
  (16447,(10001104197/10000000000))]
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel

theorem reject {a e : ℕ} {P : Finset ℕ} (h : H P) (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a) (he : 32≤e)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : False := by
  have bad19 : 19∉P := by
    exact h.lacks 19 (by decide)
  have bad79 : 79∉P := by
    exact h.lacks 79 (by decide)
  have bad11 : 11∉P := threeOut h.r (by decide)
  have bad109 : 109∉P := childOut h.r (c:=11) (by decide) bad11
  have bad139 : 139∉P := sameOut h.r (c:=7) (h.has 13 (by decide)) (by decide)
  have bad199 : 199∉P := squareOut h.r (c:=5) (by decide)
  have bad23 : 23∉P := threeOut h.r (by decide)
  have bad229 : 229∉P := childOut h.r (c:=23) (by decide) bad23
  have bad349 : 349∉P := squareOut h.r (c:=5) (by decide)
  have bad379 : 379∉P := childOut h.r (c:=19) (by decide) bad19
  have bad41 : 41∉P := threeOut h.r (by decide)
  have bad409 : 409∉P := childOut h.r (c:=41) (by decide) bad41
  have bad439 : 439∉P := childOut h.r (c:=11) (by decide) bad11
  have bad499 : 499∉P := squareOut h.r (c:=5) (by decide)
  have bad31 : 31∉P := heavyOut h 31 [3,5,7,13,31] (by decide) (by decide +kernel)
  have bad619 : 619∉P := childOut h.r (c:=31) (by decide) bad31
  have bad71 : 71∉P := threeOut h.r (by decide)
  have bad709 : 709∉P := childOut h.r (c:=71) (by decide) bad71
  have bad37 : 37∉P := childOut h.r (c:=19) (by decide) bad19
  have bad739 : 739∉P := childOut h.r (c:=37) (by decide) bad37
  have bad769 : 769∉P := sameOut h.r (c:=7) (h.has 13 (by decide)) (by decide)
  have bad83 : 83∉P := threeOut h.r (by decide)
  have bad829 : 829∉P := childOut h.r (c:=83) (by decide) bad83
  have bad43 : 43∉P := childOut h.r (c:=11) (by decide) bad11
  have bad859 : 859∉P := childOut h.r (c:=43) (by decide) bad43
  have bad919 : 919∉P := childOut h.r (c:=23) (by decide) bad23
  have bad101 : 101∉P := threeOut h.r (by decide)
  have bad1009 : 1009∉P := childOut h.r (c:=101) (by decide) bad101
  have bad1039 : 1039∉P := sameOut h.r (c:=13) (h.has 103 (by decide)) (by decide)
  have bad107 : 107∉P := threeOut h.r (by decide)
  have bad1069 : 1069∉P := childOut h.r (c:=107) (by decide) bad107
  have bad113 : 113∉P := threeOut h.r (by decide)
  have bad1129 : 1129∉P := childOut h.r (c:=113) (by decide) bad113
  have bad1249 : 1249∉P := squareOut h.r (c:=5) (by decide)
  have bad127 : 127∉P := heavyOut h 127 [3,5,7,13,103,127] (by decide) (by decide +kernel)
  have final := cap (R:=({3,7,4111,8191,16447,131071}:Finset ℕ)) pr ha he bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[3,5,7,13,103,823,1279,2557,4111,5113,8191,8221,16381,16447] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact sameStep h 5 hp edge (by decide) (by norm_num) (by decide) (by decide +kernel)
      · by_cases far : 5*278 ≤ p+1
        · exact farWeight h.r rows hp (q:=1389) (by decide) (by omega) (by decide +kernel)
        · let hints : List ℕ := [1,2,3,1,1,2,1,2,3,1,7,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,13,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,7,2,1,2,3,1,17,2,1,2,3,1,11,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,7,2,1,2,3,1,1,2,1,2,3,1,23,2,1,2,3,1,13,2,1,2,3,1,19,2,1,2,3,1,1,2,1,2,3,1,11,2,1,2,3,1,7,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,17,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,7,2,1,2,3,1,1,2,1,2,3,1,13,2,1,2,3,1,11,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,7,2,1,2,3,1,1,2,1,2,3,1,19,2,1,2,3,1,29,2,1,2,3,1,23,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,7,2,1,2,3,1,13,2,1,2,3,1,37,2,1,2]
          let pick := fun j : ℕ => hints[j]?.getD 1
          let candidates : List ℕ := [19,79,109,139,199,229,349,379,409,439,499,619,709,739,769,829,859,919,1009,1039,1069,1129,1249,1279]
          have tabulated : (List.range 278).all (fun j => decide (optionOK 5 j (pick j) candidates))=true := by decide +kernel
          have small := windowHint h.r candidates pick hp edge least (by omega : p+1<5*278) (by decide) tabulated
          simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
          rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
          · exact (bad19 hp).elim
          · exact (bad79 hp).elim
          · exact (bad109 hp).elim
          · exact (bad139 hp).elim
          · exact (bad199 hp).elim
          · exact (bad229 hp).elim
          · exact (bad349 hp).elim
          · exact (bad379 hp).elim
          · exact (bad409 hp).elim
          · exact (bad439 hp).elim
          · exact (bad499 hp).elim
          · exact (bad619 hp).elim
          · exact (bad709 hp).elim
          · exact (bad739 hp).elim
          · exact (bad769 hp).elim
          · exact (bad829 hp).elim
          · exact (bad859 hp).elim
          · exact (bad919 hp).elim
          · exact (bad1009 hp).elim
          · exact (bad1039 hp).elim
          · exact (bad1069 hp).elim
          · exact (bad1129 hp).elim
          · exact (bad1249 hp).elim
          · decide +kernel
      · exact sameStep h 13 hp edge (by decide) (by norm_num) (by decide) (by decide +kernel)
      · exact sameStep h 103 hp edge (by decide) (by norm_num) (by decide) (by decide +kernel)
      · exact hintStep h.r rows 16 [823] [5,1,11] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl
          · decide +kernel
      · exact hintStep h.r rows 49 [] [5,29,41,109,13,5,11,7] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact hintStep h.r rows 3 [2557] [1] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl
          · decide +kernel
      · exact hintStep h.r rows 3 [5113] [1] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl
          · decide +kernel
      · exact hintStep h.r rows 3 [8221] [1] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl
          · decide +kernel
      · exact hintStep h.r rows 6 [] [5] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact hintStep h.r rows 3 [16381] [1] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl
          · decide +kernel
      · exact hintStep h.r rows 5 [] [41] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact hintStep h.r rows 3 [] [181] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact hintStep h.r rows 3 [] [7] hp edge least (by decide +kernel) (by decide +kernel) (by simp))
    (fun p hp hx => by
      simp only [smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · decide +kernel
      · decide +kernel
      · exact (bad31 hp).elim
      · exact (bad127 hp).elim
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257Branch1

/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong
namespace OMA.Weight257Branch2

private abbrev H (P : Finset ℕ) := Known P [3,5,7,13] [19,79,103]

private def tbl : List (ℕ×ℚ) := [(3,(16023741407/10000000000)),
  (5,(2403561211/2000000000)),
  (7,(492648147/400000000)),
  (13,(2155335643/2000000000)),
  (127,(2519912243/2500000000)),
  (1039,(10011731713/10000000000)),
  (1279,(10014838379/10000000000)),
  (1663,(2001383097/2000000000)),
  (2557,(5003507143/5000000000)),
  (4111,(5002275617/5000000000)),
  (5113,(10003102239/10000000000)),
  (8221,(500105911/500000000)),
  (8311,(10002105047/10000000000))]
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel

theorem reject {a e : ℕ} {P : Finset ℕ} (h : H P) (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a) (he : 32≤e)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : False := by
  have bad19 : 19∉P := by
    exact h.lacks 19 (by decide)
  have bad79 : 79∉P := by
    exact h.lacks 79 (by decide)
  have bad11 : 11∉P := threeOut h.r (by decide)
  have bad109 : 109∉P := childOut h.r (c:=11) (by decide) bad11
  have bad139 : 139∉P := sameOut h.r (c:=7) (h.has 13 (by decide)) (by decide)
  have bad199 : 199∉P := squareOut h.r (c:=5) (by decide)
  have bad23 : 23∉P := threeOut h.r (by decide)
  have bad229 : 229∉P := childOut h.r (c:=23) (by decide) bad23
  have bad349 : 349∉P := squareOut h.r (c:=5) (by decide)
  have bad379 : 379∉P := childOut h.r (c:=19) (by decide) bad19
  have bad41 : 41∉P := threeOut h.r (by decide)
  have bad409 : 409∉P := childOut h.r (c:=41) (by decide) bad41
  have bad439 : 439∉P := childOut h.r (c:=11) (by decide) bad11
  have bad499 : 499∉P := squareOut h.r (c:=5) (by decide)
  have bad31 : 31∉P := heavyOut h 31 [3,5,7,13,31] (by decide) (by decide +kernel)
  have bad619 : 619∉P := childOut h.r (c:=31) (by decide) bad31
  have bad71 : 71∉P := threeOut h.r (by decide)
  have bad709 : 709∉P := childOut h.r (c:=71) (by decide) bad71
  have bad37 : 37∉P := childOut h.r (c:=19) (by decide) bad19
  have bad739 : 739∉P := childOut h.r (c:=37) (by decide) bad37
  have bad769 : 769∉P := sameOut h.r (c:=7) (h.has 13 (by decide)) (by decide)
  have bad83 : 83∉P := threeOut h.r (by decide)
  have bad829 : 829∉P := childOut h.r (c:=83) (by decide) bad83
  have bad43 : 43∉P := childOut h.r (c:=11) (by decide) bad11
  have bad859 : 859∉P := childOut h.r (c:=43) (by decide) bad43
  have bad919 : 919∉P := childOut h.r (c:=23) (by decide) bad23
  have bad101 : 101∉P := threeOut h.r (by decide)
  have bad1009 : 1009∉P := childOut h.r (c:=101) (by decide) bad101
  have bad107 : 107∉P := threeOut h.r (by decide)
  have bad1069 : 1069∉P := childOut h.r (c:=107) (by decide) bad107
  have bad113 : 113∉P := threeOut h.r (by decide)
  have bad1129 : 1129∉P := childOut h.r (c:=113) (by decide) bad113
  have bad1249 : 1249∉P := squareOut h.r (c:=5) (by decide)
  have bad103 : 103∉P := by
    exact h.lacks 103 (by decide)
  have bad337 : 337∉P := squareOut h.r (c:=13) (by decide)
  have bad17 : 17∉P := threeOut h.r (by decide)
  have bad883 : 883∉P := childOut h.r (c:=17) (by decide) bad17
  have bad1117 : 1117∉P := childOut h.r (c:=43) (by decide) bad43
  have bad67 : 67∉P := childOut h.r (c:=17) (by decide) bad17
  have bad1741 : 1741∉P := childOut h.r (c:=67) (by decide) bad67
  have bad2053 : 2053∉P := childOut h.r (c:=79) (by decide) bad79
  have bad2131 : 2131∉P := childOut h.r (c:=41) (by decide) bad41
  have bad97 : 97∉P := squareOut h.r (c:=7) (by decide)
  have bad2521 : 2521∉P := childOut h.r (c:=97) (by decide) bad97
  have bad2677 : 2677∉P := childOut h.r (c:=103) (by decide) bad103
  have bad2833 : 2833∉P := childOut h.r (c:=109) (by decide) bad109
  have final := cap (R:=({3,7,127,4111,8191,16447,131071}:Finset ℕ)) pr ha he bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[3,5,7,13,127,1039,1279,1663,2557,4111,5113,8221,8311] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact sameStep h 5 hp edge (by decide) (by norm_num) (by decide) (by decide +kernel)
      · by_cases far : 5*270 ≤ p+1
        · exact farWeight h.r rows hp (q:=1349) (by decide) (by omega) (by decide +kernel)
        · let hints : List ℕ := [1,2,3,1,1,2,1,2,3,1,7,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,13,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,7,2,1,2,3,1,17,2,1,2,3,1,11,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,7,2,1,2,3,1,1,2,1,2,3,1,23,2,1,2,3,1,13,2,1,2,3,1,19,2,1,2,3,1,1,2,1,2,3,1,11,2,1,2,3,1,7,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,17,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,7,2,1,2,3,1,1,2,1,2,3,1,13,2,1,2,3,1,11,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,7,2,1,2,3,1,1,2,1,2,3,1,19,2,1,2,3,1,29,2,1,2,3,1,23,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,7,2,1,2,3,1,13,2]
          let pick := fun j : ℕ => hints[j]?.getD 1
          let candidates : List ℕ := [19,79,109,139,199,229,349,379,409,439,499,619,709,739,769,829,859,919,1009,1039,1069,1129,1249,1279]
          have tabulated : (List.range 270).all (fun j => decide (optionOK 5 j (pick j) candidates))=true := by decide +kernel
          have small := windowHint h.r candidates pick hp edge least (by omega : p+1<5*270) (by decide) tabulated
          simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
          rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
          · exact (bad19 hp).elim
          · exact (bad79 hp).elim
          · exact (bad109 hp).elim
          · exact (bad139 hp).elim
          · exact (bad199 hp).elim
          · exact (bad229 hp).elim
          · exact (bad349 hp).elim
          · exact (bad379 hp).elim
          · exact (bad409 hp).elim
          · exact (bad439 hp).elim
          · exact (bad499 hp).elim
          · exact (bad619 hp).elim
          · exact (bad709 hp).elim
          · exact (bad739 hp).elim
          · exact (bad769 hp).elim
          · exact (bad829 hp).elim
          · exact (bad859 hp).elim
          · exact (bad919 hp).elim
          · exact (bad1009 hp).elim
          · decide +kernel
          · exact (bad1069 hp).elim
          · exact (bad1129 hp).elim
          · exact (bad1249 hp).elim
          · decide +kernel
      · exact sameStep h 13 hp edge (by decide) (by norm_num) (by decide) (by decide +kernel)
      · exact hintStep h.r rows 223 [103,337,883,1117,1663,1741,2053,2131,2521,2677,2833] [5,1,7,7,1,5,17,11,11,7,5,1,31,5,1,5,19,7,5,11,5,1,1,17,7,5,1,1,47,11,5,7,1,23,1,5,1] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
          · exact (bad103 hp).elim
          · exact (bad337 hp).elim
          · exact (bad883 hp).elim
          · exact (bad1117 hp).elim
          · decide +kernel
          · exact (bad1741 hp).elim
          · exact (bad2053 hp).elim
          · exact (bad2131 hp).elim
          · exact (bad2521 hp).elim
          · exact (bad2677 hp).elim
          · exact (bad2833 hp).elim
      · exact hintStep h.r rows 175 [] [11,5,7,5,13,17,5,37,7,13,31,5,37,5,67,7,5,47,61,29,61,5,7,23,73,97,5,59,5] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact hintStep h.r rows 10 [8311] [31,1] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl
          · decide +kernel
      · exact hintStep h.r rows 3 [2557] [1] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl
          · decide +kernel
      · exact hintStep h.r rows 14 [] [5,53] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact hintStep h.r rows 3 [5113] [1] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl
          · decide +kernel
      · exact hintStep h.r rows 3 [8221] [1] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl
          · decide +kernel
      · exact hintStep h.r rows 4 [] [5] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact hintStep h.r rows 3 [] [41] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact hintStep h.r rows 3 [] [11] hp edge least (by decide +kernel) (by decide +kernel) (by simp))
    (fun p hp hx => by
      simp only [smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · decide +kernel
      · decide +kernel
      · exact (bad31 hp).elim
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257Branch2

/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong
namespace OMA.Weight257Branch3

private abbrev H (P : Finset ℕ) := Known P [3,5,7] [13,19]

private def tbl : List (ℕ×ℚ) := [(3,(1022892469/625000000)),
  (5,(3068677407/2500000000)),
  (7,(2871747009/2500000000)),
  (31,(1051467699/1000000000)),
  (61,(5093046667/5000000000)),
  (79,(1022892469/1000000000)),
  (127,(10079621089/10000000000)),
  (157,(10101063131/10000000000)),
  (223,(10051114531/10000000000)),
  (313,(10037132351/10000000000)),
  (487,(5010900753/5000000000)),
  (1783,(10006243483/10000000000)),
  (2503,(10005166961/10000000000)),
  (4111,(10004272681/10000000000)),
  (8221,(2000367947/2000000000)),
  (15583,(10001265027/10000000000))]
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel

theorem reject {a e : ℕ} {P : Finset ℕ} (h : H P) (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a) (he : 32≤e)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : False := by
  have bad19 : 19∉P := by
    exact h.lacks 19 (by decide)
  have bad13 : 13∉P := by
    exact h.lacks 13 (by decide)
  have bad97 : 97∉P := squareOut h.r (c:=7) (by decide)
  have bad181 : 181∉P := childOut h.r (c:=13) (by decide) bad13
  have bad11 : 11∉P := threeOut h.r (by decide)
  have bad307 : 307∉P := childOut h.r (c:=11) (by decide) bad11
  have final := cap (R:=({3,7,31,127,4111,8191,16447,131071}:Finset ℕ)) pr ha he bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[3,5,7,31,61,79,127,157,223,313,487,1783,2503,4111,8221,15583] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact sameStep h 5 hp edge (by decide) (by norm_num) (by decide) (by decide +kernel)
      · by_cases far : 5*18 ≤ p+1
        · exact farWeight h.r rows hp (q:=89) (by decide) (by omega) (by decide +kernel)
        · let hints : List ℕ := [1,2,3,1,1,2,1,2,3,1,7,2,1,2,3,1,1,2]
          let pick := fun j : ℕ => hints[j]?.getD 1
          let candidates : List ℕ := [19,79]
          have tabulated : (List.range 18).all (fun j => decide (optionOK 5 j (pick j) candidates))=true := by decide +kernel
          have small := windowHint h.r candidates pick hp edge least (by omega : p+1<5*18) (by decide) tabulated
          simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
          rcases small with rfl|rfl
          · exact (bad19 hp).elim
          · decide +kernel
      · exact hintStep h.r rows 57 [13,97,181,223,307] [1,5,1,5,1,1,5,1,5,17] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl|rfl|rfl|rfl|rfl
          · exact (bad13 hp).elim
          · exact (bad97 hp).elim
          · exact (bad181 hp).elim
          · decide +kernel
          · exact (bad307 hp).elim
      · exact hintStep h.r rows 4 [61] [1] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl
          · decide +kernel
      · exact hintStep h.r rows 16 [487] [11,1,7] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl
          · decide +kernel
      · exact hintStep h.r rows 3 [157] [1] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl
          · decide +kernel
      · exact hintStep h.r rows 181 [] [11,5,7,5,13,17,5,37,7,13,31,5,37,5,67,7,5,47,61,29,61,5,7,23,73,97,5,59,5,7] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact hintStep h.r rows 4 [313] [1] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl
          · decide +kernel
      · exact hintStep h.r rows 15 [1783] [5,1,7] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl
          · decide +kernel
      · exact hintStep h.r rows 13 [2503] [5,1] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl
          · decide +kernel
      · exact hintStep h.r rows 33 [15583] [7,5,17,5,11,1] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl
          · decide +kernel
      · exact hintStep h.r rows 18 [] [5,17,109] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact hintStep h.r rows 7 [] [5] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact hintStep h.r rows 3 [8221] [1] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl
          · decide +kernel
      · exact hintStep h.r rows 4 [] [41] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact hintStep h.r rows 3 [] [5] hp edge least (by decide +kernel) (by decide +kernel) (by simp))
    (fun p hp hx => by
      simp only [smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257Branch3

/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong
namespace OMA.Weight257Branch4

private abbrev H (P : Finset ℕ) := Known P [3,5,7,19,37,127] [31]

private def tbl : List (ℕ×ℚ) := [(3,(4325241949/2500000000)),
  (5,(12975725847/10000000000)),
  (7,(11435538939/10000000000)),
  (19,(1351638109/1250000000)),
  (37,(2568112407/2500000000)),
  (127,(2015842539/2000000000)),
  (1777,(10006096571/10000000000)),
  (4111,(156314347/156250000)),
  (8191,(10002300321/10000000000)),
  (8221,(10001685299/10000000000)),
  (9397,(5001061003/5000000000)),
  (16381,(10001079337/10000000000)),
  (16447,(1250134611/1250000000)),
  (18793,(2500264431/2500000000))]
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel

theorem reject {a e : ℕ} {P : Finset ℕ} (h : H P) (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a) (he : 32≤e)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : False := by
  have bad13 : 13∉P := heavyOut h 13 [3,5,7,13,19] (by decide) (by decide +kernel)
  have bad97 : 97∉P := squareOut h.r (c:=7) (by decide)
  have bad181 : 181∉P := childOut h.r (c:=13) (by decide) bad13
  have bad223 : 223∉P := heavyOut h 223 [3,5,7,19,37,127,223] (by decide) (by decide +kernel)
  have bad11 : 11∉P := threeOut h.r (by decide)
  have bad307 : 307∉P := childOut h.r (c:=11) (by decide) bad11
  have bad31 : 31∉P := by
    exact h.lacks 31 (by decide)
  have bad433 : 433∉P := childOut h.r (c:=31) (by decide) bad31
  have bad43 : 43∉P := childOut h.r (c:=11) (by decide) bad11
  have bad601 : 601∉P := childOut h.r (c:=43) (by decide) bad43
  have bad23 : 23∉P := threeOut h.r (by decide)
  have bad643 : 643∉P := childOut h.r (c:=23) (by decide) bad23
  have bad727 : 727∉P := childOut h.r (c:=13) (by decide) bad13
  have bad29 : 29∉P := threeOut h.r (by decide)
  have bad811 : 811∉P := childOut h.r (c:=29) (by decide) bad29
  have bad61 : 61∉P := childOut h.r (c:=31) (by decide) bad31
  have bad853 : 853∉P := childOut h.r (c:=61) (by decide) bad61
  have bad17 : 17∉P := threeOut h.r (by decide)
  have bad67 : 67∉P := childOut h.r (c:=17) (by decide) bad17
  have bad937 : 937∉P := childOut h.r (c:=67) (by decide) bad67
  have bad73 : 73∉P := heavyOut h 73 [3,5,7,19,37,73] (by decide) (by decide +kernel)
  have bad1021 : 1021∉P := childOut h.r (c:=73) (by decide) bad73
  have bad1063 : 1063∉P := sameOut h.r (c:=19) (h.has 37 (by decide)) (by decide)
  have bad1231 : 1231∉P := childOut h.r (c:=11) (by decide) bad11
  have bad53 : 53∉P := threeOut h.r (by decide)
  have bad1483 : 1483∉P := childOut h.r (c:=53) (by decide) bad53
  have bad1567 : 1567∉P := squareOut h.r (c:=7) (by decide)
  have bad1693 : 1693∉P := squareOut h.r (c:=11) (by decide)
  have bad1861 : 1861∉P := squareOut h.r (c:=7) (by decide)
  have bad71 : 71∉P := threeOut h.r (by decide)
  have bad1987 : 1987∉P := childOut h.r (c:=71) (by decide) bad71
  have bad151 : 151∉P := sameOut h.r (c:=19) (h.has 37 (by decide)) (by decide)
  have bad2113 : 2113∉P := childOut h.r (c:=151) (by decide) bad151
  have bad41 : 41∉P := threeOut h.r (by decide)
  have bad163 : 163∉P := childOut h.r (c:=41) (by decide) bad41
  have bad2281 : 2281∉P := childOut h.r (c:=163) (by decide +kernel) bad163
  have bad2617 : 2617∉P := childOut h.r (c:=11) (by decide) bad11
  have bad211 : 211∉P := childOut h.r (c:=53) (by decide) bad53
  have bad2953 : 2953∉P := childOut h.r (c:=211) (by decide +kernel) bad211
  have bad3037 : 3037∉P := squareOut h.r (c:=7) (by decide)
  have bad3121 : 3121∉P := childOut h.r (c:=223) (by decide +kernel) bad223
  have bad113 : 113∉P := threeOut h.r (by decide)
  have bad3163 : 3163∉P := childOut h.r (c:=113) (by decide) bad113
  have bad3181 : 3181∉P := childOut h.r (c:=43) (by decide) bad43
  have bad4513 : 4513∉P := childOut h.r (c:=61) (by decide) bad61
  have bad4957 : 4957∉P := childOut h.r (c:=67) (by decide) bad67
  have bad6067 : 6067∉P := childOut h.r (c:=41) (by decide) bad41
  have bad7177 : 7177∉P := childOut h.r (c:=97) (by decide) bad97
  have bad103 : 103∉P := childOut h.r (c:=13) (by decide) bad13
  have bad7621 : 7621∉P := childOut h.r (c:=103) (by decide) bad103
  have bad59 : 59∉P := threeOut h.r (by decide)
  have bad8731 : 8731∉P := childOut h.r (c:=59) (by decide) bad59
  have bad32257 : 32257∉P := squareOut h.r (c:=127) (by decide)
  have bad79 : 79∉P := sameOut h.r (c:=5) (h.has 19 (by decide)) (by decide)
  have bad157 : 157∉P := childOut h.r (c:=79) (by decide) bad79
  have bad39877 : 39877∉P := childOut h.r (c:=157) (by decide +kernel) bad157
  have final := cap (R:=({3,7,127,4111,8191,16447,131071}:Finset ℕ)) pr ha he bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[3,5,7,19,37,127,1777,4111,8191,8221,9397,16381,16447,18793] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact sameStep h 5 hp edge (by decide) (by norm_num) (by decide) (by decide +kernel)
      · exact sameStep h 19 hp edge (by decide) (by norm_num) (by decide) (by decide +kernel)
      · exact hintStep h.r rows 469 [13,97,181,223,307,433,601,643,727,811,853,937,1021,1063,1231,1483,1567,1693,1777,1861,1987,2113,2281,2617,2953,3037,3121,3163] [1,5,1,5,1,1,5,1,5,17,1,5,11,13,1,1,5,1,5,1,1,5,1,11,1,1,5,31,29,1,19,5,23,5,11,1,5,1,5,13,1,5,1,17,1,11,5,1,5,19,1,5,13,5,1,23,5,29,31,47,17,5,1,5,37,13,5,11,19,41,1,5,1,5,1,1,5,17] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
          · exact (bad13 hp).elim
          · exact (bad97 hp).elim
          · exact (bad181 hp).elim
          · exact (bad223 hp).elim
          · exact (bad307 hp).elim
          · exact (bad433 hp).elim
          · exact (bad601 hp).elim
          · exact (bad643 hp).elim
          · exact (bad727 hp).elim
          · exact (bad811 hp).elim
          · exact (bad853 hp).elim
          · exact (bad937 hp).elim
          · exact (bad1021 hp).elim
          · exact (bad1063 hp).elim
          · exact (bad1231 hp).elim
          · exact (bad1483 hp).elim
          · exact (bad1567 hp).elim
          · exact (bad1693 hp).elim
          · decide +kernel
          · exact (bad1861 hp).elim
          · exact (bad1987 hp).elim
          · exact (bad2113 hp).elim
          · exact (bad2281 hp).elim
          · exact (bad2617 hp).elim
          · exact (bad2953 hp).elim
          · exact (bad3037 hp).elim
          · exact (bad3121 hp).elim
          · exact (bad3163 hp).elim
      · exact sameStep h 37 hp edge (by decide) (by norm_num) (by decide) (by decide +kernel)
      · exact hintStep h.r rows 255 [73,3181,4513,4957,6067,7177,7621,8731,9397] [1,5,11,5,31,7,5,11,43,19,31,5,7,11,1,41,5,13,13,7,1,5,1,5,11,19,5,1,19,17,7,5,1,7,1,11,5,7,67,1,7,5,1] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
          · exact (bad73 hp).elim
          · exact (bad3181 hp).elim
          · exact (bad4513 hp).elim
          · exact (bad4957 hp).elim
          · exact (bad6067 hp).elim
          · exact (bad7177 hp).elim
          · exact (bad7621 hp).elim
          · exact (bad8731 hp).elim
          · decide +kernel
      · exact hintStep h.r rows 336 [32257,39877] [11,5,7,5,13,17,5,37,7,13,31,5,37,5,67,7,5,47,61,29,61,5,7,23,73,97,5,59,5,7,29,5,71,11,103,13,5,7,5,17,73,5,1,7,11,17,5,71,13,37,7,5,1,5,19,11] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl|rfl
          · exact (bad32257 hp).elim
          · exact (bad39877 hp).elim
      · exact hintStep h.r rows 25 [] [11,5,7,7] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact hintStep h.r rows 3 [8221] [1] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl
          · decide +kernel
      · exact hintStep h.r rows 3 [16381] [1] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl
          · decide +kernel
      · exact hintStep h.r rows 6 [] [41] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact hintStep h.r rows 3 [18793] [1] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl
          · decide +kernel
      · exact hintStep h.r rows 3 [] [181] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact hintStep h.r rows 3 [] [7] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact hintStep h.r rows 3 [] [5] hp edge least (by decide +kernel) (by decide +kernel) (by simp))
    (fun p hp hx => by
      simp only [smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · decide +kernel
      · decide +kernel
      · exact (bad31 hp).elim
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257Branch4

/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong
namespace OMA.Weight257Branch5

private abbrev H (P : Finset ℕ) := Known P [3,5,7,19,37] [31,127]

private def tbl : List (ℕ×ℚ) := [(3,(2162407731/1250000000)),
  (5,(6487223193/5000000000)),
  (7,(1148749021/1000000000)),
  (19,(2162407731/2000000000)),
  (37,(5135718361/5000000000)),
  (223,(10051553933/10000000000)),
  (1783,(2501670231/2500000000)),
  (4111,(2501177509/2500000000)),
  (8221,(10002276983/10000000000))]
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel

theorem reject {a e : ℕ} {P : Finset ℕ} (h : H P) (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a) (he : 32≤e)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : False := by
  have bad13 : 13∉P := heavyOut h 13 [3,5,7,13,19] (by decide) (by decide +kernel)
  have bad97 : 97∉P := squareOut h.r (c:=7) (by decide)
  have bad181 : 181∉P := childOut h.r (c:=13) (by decide) bad13
  have bad11 : 11∉P := threeOut h.r (by decide)
  have bad307 : 307∉P := childOut h.r (c:=11) (by decide) bad11
  have bad73 : 73∉P := heavyOut h 73 [3,5,7,19,37,73] (by decide) (by decide +kernel)
  have bad43 : 43∉P := childOut h.r (c:=11) (by decide) bad11
  have bad3181 : 3181∉P := childOut h.r (c:=43) (by decide) bad43
  have bad31 : 31∉P := by
    exact h.lacks 31 (by decide)
  have bad61 : 61∉P := childOut h.r (c:=31) (by decide) bad31
  have bad4513 : 4513∉P := childOut h.r (c:=61) (by decide) bad61
  have bad17 : 17∉P := threeOut h.r (by decide)
  have bad67 : 67∉P := childOut h.r (c:=17) (by decide) bad17
  have bad4957 : 4957∉P := childOut h.r (c:=67) (by decide) bad67
  have bad41 : 41∉P := threeOut h.r (by decide)
  have bad6067 : 6067∉P := childOut h.r (c:=41) (by decide) bad41
  have bad7177 : 7177∉P := childOut h.r (c:=97) (by decide) bad97
  have bad103 : 103∉P := childOut h.r (c:=13) (by decide) bad13
  have bad7621 : 7621∉P := childOut h.r (c:=103) (by decide) bad103
  have bad59 : 59∉P := threeOut h.r (by decide)
  have bad8731 : 8731∉P := childOut h.r (c:=59) (by decide) bad59
  have bad127 : 127∉P := by
    exact h.lacks 127 (by decide)
  have bad9397 : 9397∉P := childOut h.r (c:=127) (by decide) bad127
  have bad151 : 151∉P := sameOut h.r (c:=19) (h.has 37 (by decide)) (by decide)
  have bad11173 : 11173∉P := childOut h.r (c:=151) (by decide) bad151
  have bad79 : 79∉P := sameOut h.r (c:=5) (h.has 19 (by decide)) (by decide)
  have bad157 : 157∉P := childOut h.r (c:=79) (by decide) bad79
  have bad11617 : 11617∉P := childOut h.r (c:=157) (by decide +kernel) bad157
  have bad89 : 89∉P := threeOut h.r (by decide)
  have bad13171 : 13171∉P := childOut h.r (c:=89) (by decide) bad89
  have bad193 : 193∉P := childOut h.r (c:=97) (by decide) bad97
  have bad14281 : 14281∉P := childOut h.r (c:=193) (by decide +kernel) bad193
  have bad101 : 101∉P := threeOut h.r (by decide)
  have bad14947 : 14947∉P := childOut h.r (c:=101) (by decide) bad101
  have final := cap (R:=({3,7,4111,8191,16447,131071}:Finset ℕ)) pr ha he bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[3,5,7,19,37,223,1783,4111,8221] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact sameStep h 5 hp edge (by decide) (by norm_num) (by decide) (by decide +kernel)
      · exact sameStep h 19 hp edge (by decide) (by norm_num) (by decide) (by decide +kernel)
      · exact hintStep h.r rows 56 [13,97,181,223,307] [1,5,1,5,1,1,5,1,5] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl|rfl|rfl|rfl|rfl
          · exact (bad13 hp).elim
          · exact (bad97 hp).elim
          · exact (bad181 hp).elim
          · decide +kernel
          · exact (bad307 hp).elim
      · exact sameStep h 37 hp edge (by decide) (by norm_num) (by decide) (by decide +kernel)
      · exact hintStep h.r rows 476 [73,3181,4513,4957,6067,7177,7621,8731,9397,11173,11617,13171,14281,14947] [1,5,11,5,31,7,5,11,43,19,31,5,7,11,1,41,5,13,13,7,1,5,1,5,11,19,5,1,19,17,7,5,1,7,1,11,5,7,67,1,7,5,1,5,13,29,5,7,5,47,1,5,1,5,7,71,5,11,23,1,59,5,101,17,1,7,5,1,7,13,13,5,7,73,29,7,5,29,5] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
          · exact (bad73 hp).elim
          · exact (bad3181 hp).elim
          · exact (bad4513 hp).elim
          · exact (bad4957 hp).elim
          · exact (bad6067 hp).elim
          · exact (bad7177 hp).elim
          · exact (bad7621 hp).elim
          · exact (bad8731 hp).elim
          · exact (bad9397 hp).elim
          · exact (bad11173 hp).elim
          · exact (bad11617 hp).elim
          · exact (bad13171 hp).elim
          · exact (bad14281 hp).elim
          · exact (bad14947 hp).elim
      · exact hintStep h.r rows 14 [1783] [5,1] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl
          · decide +kernel
      · exact hintStep h.r rows 11 [] [5,17] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact hintStep h.r rows 3 [8221] [1] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl
          · decide +kernel
      · exact hintStep h.r rows 3 [] [41] hp edge least (by decide +kernel) (by decide +kernel) (by simp))
    (fun p hp hx => by
      simp only [smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · decide +kernel
      · decide +kernel
      · exact (bad31 hp).elim
      · exact (bad127 hp).elim
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257Branch5

/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong
namespace OMA.Weight257Branch6

private abbrev H (P : Finset ℕ) := Known P [3,5,7,19] [31,37]

private def tbl : List (ℕ×ℚ) := [(3,(8482056477/5000000000)),
  (5,(2544616943/2000000000)),
  (7,(1148979817/1000000000)),
  (19,(2120514119/2000000000)),
  (127,(10081834107/10000000000)),
  (151,(2014488413/2000000000)),
  (223,(5026786699/5000000000)),
  (1783,(10008691373/10000000000))]
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel

theorem reject {a e : ℕ} {P : Finset ℕ} (h : H P) (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a) (he : 32≤e)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : False := by
  have bad13 : 13∉P := heavyOut h 13 [3,5,7,13,19] (by decide) (by decide +kernel)
  have bad97 : 97∉P := squareOut h.r (c:=7) (by decide)
  have bad181 : 181∉P := childOut h.r (c:=13) (by decide) bad13
  have bad11 : 11∉P := threeOut h.r (by decide)
  have bad307 : 307∉P := childOut h.r (c:=11) (by decide) bad11
  have bad37 : 37∉P := by
    exact h.lacks 37 (by decide)
  have bad31 : 31∉P := by
    exact h.lacks 31 (by decide)
  have final := cap (R:=({3,7,127,4111,8191,16447,131071}:Finset ℕ)) pr ha he bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[3,5,7,19,127,151,223,1783] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact sameStep h 5 hp edge (by decide) (by norm_num) (by decide) (by decide +kernel)
      · exact sameStep h 19 hp edge (by decide) (by norm_num) (by decide) (by decide +kernel)
      · exact hintStep h.r rows 54 [13,97,181,223,307] [1,5,1,5,1,1,5,1,5] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl|rfl|rfl|rfl|rfl
          · exact (bad13 hp).elim
          · exact (bad97 hp).elim
          · exact (bad181 hp).elim
          · decide +kernel
          · exact (bad307 hp).elim
      · exact hintStep h.r rows 15 [37,151] [1,1,5] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl|rfl
          · exact (bad37 hp).elim
          · decide +kernel
      · exact hintStep h.r rows 52 [] [11,5,7,5,13,17,5,37,7] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact hintStep h.r rows 22 [] [7,17,7,5] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact hintStep h.r rows 11 [1783] [5,1] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl
          · decide +kernel
      · exact hintStep h.r rows 4 [] [5] hp edge least (by decide +kernel) (by decide +kernel) (by simp))
    (fun p hp hx => by
      simp only [smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · decide +kernel
      · decide +kernel
      · exact (bad31 hp).elim
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257Branch6

/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong
namespace OMA.Weight257Branch7

private abbrev H (P : Finset ℕ) := Known P [3,5,7,19,31,433] [223]

private def tbl : List (ℕ×ℚ) := [(3,(16884109093/10000000000)),
  (5,(12663081819/10000000000)),
  (7,(572925529/500000000)),
  (19,(5276284091/5000000000)),
  (31,(2064543153/2000000000)),
  (433,(10026196757/10000000000)),
  (607,(2506234943/2500000000)),
  (1213,(1251056423/1250000000)),
  (3463,(10003094921/10000000000)),
  (4111,(10003856459/10000000000)),
  (8191,(500101931/500000000)),
  (8221,(5000711807/5000000000)),
  (16381,(2500204417/2500000000)),
  (16447,(5000407609/5000000000))]
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel

theorem reject {a e : ℕ} {P : Finset ℕ} (h : H P) (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a) (he : 32≤e)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : False := by
  have bad37 : 37∉P := heavyOut h 37 [3,5,7,19,31,37] (by decide) (by decide +kernel)
  have bad151 : 151∉P := heavyOut h 151 [3,5,7,19,31,151] (by decide) (by decide +kernel)
  have bad127 : 127∉P := heavyOut h 127 [3,5,7,19,31,127] (by decide) (by decide +kernel)
  have final := cap (R:=({3,7,31,4111,8191,16447,131071}:Finset ℕ)) pr ha he bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[3,5,7,19,31,433,607,1213,3463,4111,8191,8221,16381,16447] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact sameStep h 5 hp edge (by decide) (by norm_num) (by decide) (by decide +kernel)
      · exact sameStep h 19 hp edge (by decide) (by norm_num) (by decide) (by decide +kernel)
      · exact sameStep h 433 hp edge (by decide) (by norm_num) (by decide) (by decide +kernel)
      · exact hintStep h.r rows 43 [37,151,607] [1,1,5,5,17,1,7] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl|rfl|rfl
          · exact (bad37 hp).elim
          · exact (bad151 hp).elim
          · decide +kernel
      · have eq := h.r.same (c:=31) hp (h.has 433 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
        subst p
        have := least 7 (by norm_num) (by decide) (by decide) (by decide)
        omega
      · exact hintStep h.r rows 15 [3463] [5,1,11] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl
          · decide +kernel
      · exact hintStep h.r rows 4 [1213] [1] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl
          · decide +kernel
      · exact hintStep h.r rows 80 [] [5,31,7,17,11,5,19,19,5,7,5,17,7] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact hintStep h.r rows 28 [] [5,13,7,5,179] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact hintStep h.r rows 4 [8221] [1] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl
          · decide +kernel
      · exact hintStep h.r rows 3 [16381] [1] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl
          · decide +kernel
      · exact hintStep h.r rows 12 [] [41,13] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact hintStep h.r rows 6 [] [181] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact hintStep h.r rows 6 [] [7] hp edge least (by decide +kernel) (by decide +kernel) (by simp))
    (fun p hp hx => by
      simp only [smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · exact (bad127 hp).elim
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257Branch7

/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong
namespace OMA.Weight257Branch8

private abbrev H (P : Finset ℕ) := Known P [3,5,7,19,31] [223,433]

private def tbl : List (ℕ×ℚ) := [(3,(16884253571/10000000000)),
  (5,(6331595089/5000000000)),
  (7,(5719828787/5000000000)),
  (19,(10552658481/10000000000)),
  (31,(10334603043/10000000000)),
  (607,(2506256389/2500000000)),
  (991,(10011646697/10000000000)),
  (1063,(10009700377/10000000000)),
  (1213,(10008537027/10000000000)),
  (4111,(5001971031/5000000000)),
  (7927,(10001554311/10000000000)),
  (8191,(625132763/625000000)),
  (8221,(2500377299/2500000000)),
  (16381,(2000180649/2000000000)),
  (16447,(2500225199/2500000000))]
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel

theorem reject {a e : ℕ} {P : Finset ℕ} (h : H P) (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a) (he : 32≤e)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : False := by
  have bad13 : 13∉P := heavyOut h 13 [3,5,7,13,19] (by decide) (by decide +kernel)
  have bad97 : 97∉P := squareOut h.r (c:=7) (by decide)
  have bad181 : 181∉P := childOut h.r (c:=13) (by decide) bad13
  have bad223 : 223∉P := by
    exact h.lacks 223 (by decide)
  have bad11 : 11∉P := threeOut h.r (by decide)
  have bad307 : 307∉P := childOut h.r (c:=11) (by decide) bad11
  have bad433 : 433∉P := by
    exact h.lacks 433 (by decide)
  have bad43 : 43∉P := childOut h.r (c:=11) (by decide) bad11
  have bad601 : 601∉P := childOut h.r (c:=43) (by decide) bad43
  have bad23 : 23∉P := threeOut h.r (by decide)
  have bad643 : 643∉P := childOut h.r (c:=23) (by decide) bad23
  have bad727 : 727∉P := childOut h.r (c:=13) (by decide) bad13
  have bad29 : 29∉P := threeOut h.r (by decide)
  have bad811 : 811∉P := childOut h.r (c:=29) (by decide) bad29
  have bad61 : 61∉P := heavyOut h 61 [3,5,7,19,31,61] (by decide) (by decide +kernel)
  have bad853 : 853∉P := childOut h.r (c:=61) (by decide) bad61
  have bad17 : 17∉P := threeOut h.r (by decide)
  have bad67 : 67∉P := childOut h.r (c:=17) (by decide) bad17
  have bad937 : 937∉P := childOut h.r (c:=67) (by decide) bad67
  have bad37 : 37∉P := heavyOut h 37 [3,5,7,19,31,37] (by decide) (by decide +kernel)
  have bad73 : 73∉P := childOut h.r (c:=37) (by decide) bad37
  have bad1021 : 1021∉P := childOut h.r (c:=73) (by decide) bad73
  have bad1231 : 1231∉P := childOut h.r (c:=11) (by decide) bad11
  have bad53 : 53∉P := threeOut h.r (by decide)
  have bad1483 : 1483∉P := childOut h.r (c:=53) (by decide) bad53
  have bad1567 : 1567∉P := squareOut h.r (c:=7) (by decide)
  have bad1693 : 1693∉P := squareOut h.r (c:=11) (by decide)
  have bad127 : 127∉P := heavyOut h 127 [3,5,7,19,31,127] (by decide) (by decide +kernel)
  have bad1777 : 1777∉P := childOut h.r (c:=127) (by decide) bad127
  have bad1861 : 1861∉P := squareOut h.r (c:=7) (by decide)
  have bad71 : 71∉P := threeOut h.r (by decide)
  have bad1987 : 1987∉P := childOut h.r (c:=71) (by decide) bad71
  have bad151 : 151∉P := heavyOut h 151 [3,5,7,19,31,151] (by decide) (by decide +kernel)
  have final := cap (R:=({3,7,31,4111,8191,16447,131071}:Finset ℕ)) pr ha he bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[3,5,7,19,31,607,991,1063,1213,4111,7927,8191,8221,16381,16447] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact sameStep h 5 hp edge (by decide) (by norm_num) (by decide) (by decide +kernel)
      · exact sameStep h 19 hp edge (by decide) (by norm_num) (by decide) (by decide +kernel)
      · exact hintStep h.r rows 295 [13,97,181,223,307,433,601,643,727,811,853,937,1021,1063,1231,1483,1567,1693,1777,1861,1987] [1,5,1,5,1,1,5,1,5,17,1,5,11,13,1,1,5,1,5,1,1,5,1,11,1,1,5,31,29,1,19,5,23,5,11,1,5,1,5,13,1,5,1,17,1,11,5,1,5] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
          · exact (bad13 hp).elim
          · exact (bad97 hp).elim
          · exact (bad181 hp).elim
          · exact (bad223 hp).elim
          · exact (bad307 hp).elim
          · exact (bad433 hp).elim
          · exact (bad601 hp).elim
          · exact (bad643 hp).elim
          · exact (bad727 hp).elim
          · exact (bad811 hp).elim
          · exact (bad853 hp).elim
          · exact (bad937 hp).elim
          · exact (bad1021 hp).elim
          · decide +kernel
          · exact (bad1231 hp).elim
          · exact (bad1483 hp).elim
          · exact (bad1567 hp).elim
          · exact (bad1693 hp).elim
          · exact (bad1777 hp).elim
          · exact (bad1861 hp).elim
          · exact (bad1987 hp).elim
      · exact hintStep h.r rows 43 [37,151,607] [1,1,5,5,17,1,7] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl|rfl|rfl
          · exact (bad37 hp).elim
          · exact (bad151 hp).elim
          · decide +kernel
      · exact hintStep h.r rows 56 [61,991] [1,13,7,5,5,1,11,29,5] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl|rfl
          · exact (bad61 hp).elim
          · decide +kernel
      · exact hintStep h.r rows 4 [1213] [1] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl
          · decide +kernel
      · exact hintStep h.r rows 13 [7927] [7,1] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl
          · decide +kernel
      · exact hintStep h.r rows 65 [] [5,11,23,7,29,5,31,11,5,13,5] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact hintStep h.r rows 57 [] [5,31,7,17,11,5,19,19,5,7] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact hintStep h.r rows 4 [8221] [1] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl
          · decide +kernel
      · exact hintStep h.r rows 9 [] [83,5] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact hintStep h.r rows 3 [16381] [1] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl
          · decide +kernel
      · exact hintStep h.r rows 9 [] [41,13] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact hintStep h.r rows 5 [] [181] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact hintStep h.r rows 5 [] [7] hp edge least (by decide +kernel) (by decide +kernel) (by simp))
    (fun p hp hx => by
      simp only [smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · exact (bad127 hp).elim
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257Branch8

/- The mandatory small simple prime factors at large dyadic and 257 exponents. -/
namespace OMA.Weight257Strong
open Finset

theorem forced_support {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2) (no257 : 257∉P) (five : 5∈P) (ha : 32≤a) (he : 32≤e)
    (balance : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) :
    ({3,5,7,19,31,223}:Finset ℕ) ⊆ P := by
  classical
  have rules := buildRules pr no257 five balance
  have m3 := rules.child (c:=3) five (by decide) (by decide) (by decide) (by decide)
  have m7 := OMA.Weight257Forest.seven_mem pr five (by omega) (by omega) balance
  have m5 := five
  have m19 : 19∈P := by
    by_contra n19
    by_cases m13 : 13∈P
    ·
      by_cases m79 : 79∈P
      ·
        apply OMA.Weight257Branch0.reject (a:=a) (e:=e) (P:=P) _ pr ha he balance
        refine ⟨rules,?_,?_⟩
        · intro q hq
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
          rcases hq with rfl|rfl|rfl|rfl|rfl <;> assumption
        · intro q hq
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
          rcases hq with rfl
          assumption
      ·
        by_cases m103 : 103∈P
        ·
          apply OMA.Weight257Branch1.reject (a:=a) (e:=e) (P:=P) _ pr ha he balance
          refine ⟨rules,?_,?_⟩
          · intro q hq
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
            rcases hq with rfl|rfl|rfl|rfl|rfl <;> assumption
          · intro q hq
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
            rcases hq with rfl|rfl <;> assumption
        ·
          apply OMA.Weight257Branch2.reject (a:=a) (e:=e) (P:=P) _ pr ha he balance
          refine ⟨rules,?_,?_⟩
          · intro q hq
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
            rcases hq with rfl|rfl|rfl|rfl <;> assumption
          · intro q hq
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
            rcases hq with rfl|rfl|rfl <;> assumption
    ·
      apply OMA.Weight257Branch3.reject (a:=a) (e:=e) (P:=P) _ pr ha he balance
      refine ⟨rules,?_,?_⟩
      · intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl|rfl|rfl <;> assumption
      · intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl|rfl <;> assumption
  have m31 : 31∈P := by
    by_contra n31
    by_cases m37 : 37∈P
    ·
      by_cases m127 : 127∈P
      ·
        apply OMA.Weight257Branch4.reject (a:=a) (e:=e) (P:=P) _ pr ha he balance
        refine ⟨rules,?_,?_⟩
        · intro q hq
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
          rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
        · intro q hq
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
          rcases hq with rfl
          assumption
      ·
        apply OMA.Weight257Branch5.reject (a:=a) (e:=e) (P:=P) _ pr ha he balance
        refine ⟨rules,?_,?_⟩
        · intro q hq
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
          rcases hq with rfl|rfl|rfl|rfl|rfl <;> assumption
        · intro q hq
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
          rcases hq with rfl|rfl <;> assumption
    ·
      apply OMA.Weight257Branch6.reject (a:=a) (e:=e) (P:=P) _ pr ha he balance
      refine ⟨rules,?_,?_⟩
      · intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl|rfl|rfl|rfl <;> assumption
      · intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl|rfl <;> assumption
  have m223 : 223∈P := by
    by_contra n223
    by_cases m433 : 433∈P
    ·
      apply OMA.Weight257Branch7.reject (a:=a) (e:=e) (P:=P) _ pr ha he balance
      refine ⟨rules,?_,?_⟩
      · intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
      · intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl
        assumption
    ·
      apply OMA.Weight257Branch8.reject (a:=a) (e:=e) (P:=P) _ pr ha he balance
      refine ⟨rules,?_,?_⟩
      · intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl|rfl|rfl|rfl|rfl <;> assumption
      · intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl|rfl <;> assumption
  intro q hq
  simp only [Finset.mem_insert,Finset.mem_singleton] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
end OMA.Weight257Strong

/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong
namespace OMA.Weight257Branch9

private abbrev H (P : Finset ℕ) := Known P [3,5,7,19,31,223] [607,991]

private def tbl : List (ℕ×ℚ) := [(3,(8421598861/5000000000)),
  (5,(12632398291/10000000000)),
  (7,(287160727/250000000)),
  (19,(421079943/400000000)),
  (31,(10326788119/10000000000)),
  (223,(2010125089/2000000000)),
  (1783,(10005756581/10000000000)),
  (3967,(1000407599/1000000000)),
  (4111,(80030287/80000000)),
  (7933,(10001554801/10000000000)),
  (8191,(10001968049/10000000000)),
  (8221,(10001353047/10000000000)),
  (16381,(2000149421/2000000000)),
  (16447,(2000148931/2000000000)),
  (19531,(5000324323/5000000000)),
  (63463,(5000147103/5000000000))]
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel

theorem reject {a e : ℕ} {P : Finset ℕ} (h : H P) (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a) (he : 32≤e)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : False := by
  have bad37 : 37∉P := heavyOut h 37 [3,5,7,19,31,37] (by decide) (by decide +kernel)
  have bad151 : 151∉P := heavyOut h 151 [3,5,7,19,31,151] (by decide) (by decide +kernel)
  have bad607 : 607∉P := by
    exact h.lacks 607 (by decide)
  have bad23 : 23∉P := threeOut h.r (by decide)
  have bad1747 : 1747∉P := childOut h.r (c:=23) (by decide) bad23
  have bad29 : 29∉P := threeOut h.r (by decide)
  have bad2203 : 2203∉P := childOut h.r (c:=29) (by decide) bad29
  have bad2887 : 2887∉P := squareOut h.r (c:=19) (by decide)
  have bad79 : 79∉P := sameOut h.r (c:=5) (h.has 19 (by decide)) (by decide)
  have bad3001 : 3001∉P := childOut h.r (c:=79) (by decide) bad79
  have bad47 : 47∉P := threeOut h.r (by decide)
  have bad3571 : 3571∉P := childOut h.r (c:=47) (by decide) bad47
  have bad53 : 53∉P := threeOut h.r (by decide)
  have bad4027 : 4027∉P := childOut h.r (c:=53) (by decide) bad53
  have bad59 : 59∉P := threeOut h.r (by decide)
  have bad4483 : 4483∉P := childOut h.r (c:=59) (by decide) bad59
  have bad139 : 139∉P := sameOut h.r (c:=5) (h.has 19 (by decide)) (by decide)
  have bad5281 : 5281∉P := childOut h.r (c:=139) (by decide) bad139
  have bad5623 : 5623∉P := childOut h.r (c:=37) (by decide) bad37
  have bad5737 : 5737∉P := childOut h.r (c:=151) (by decide) bad151
  have bad89 : 89∉P := threeOut h.r (by decide)
  have bad6763 : 6763∉P := childOut h.r (c:=89) (by decide) bad89
  have bad6991 : 6991∉P := childOut h.r (c:=23) (by decide) bad23
  have bad97 : 97∉P := squareOut h.r (c:=7) (by decide)
  have bad193 : 193∉P := childOut h.r (c:=97) (by decide) bad97
  have bad7333 : 7333∉P := childOut h.r (c:=193) (by decide +kernel) bad193
  have bad199 : 199∉P := squareOut h.r (c:=5) (by decide)
  have bad7561 : 7561∉P := childOut h.r (c:=199) (by decide +kernel) bad199
  have bad211 : 211∉P := childOut h.r (c:=53) (by decide) bad53
  have bad8017 : 8017∉P := childOut h.r (c:=211) (by decide +kernel) bad211
  have bad241 : 241∉P := squareOut h.r (c:=11) (by decide)
  have bad9157 : 9157∉P := childOut h.r (c:=241) (by decide +kernel) bad241
  have bad71 : 71∉P := threeOut h.r (by decide)
  have bad283 : 283∉P := childOut h.r (c:=71) (by decide) bad71
  have bad10753 : 10753∉P := childOut h.r (c:=283) (by decide +kernel) bad283
  have bad11551 : 11551∉P := squareOut h.r (c:=19) (by decide)
  have bad12007 : 12007∉P := childOut h.r (c:=79) (by decide) bad79
  have bad83 : 83∉P := threeOut h.r (by decide)
  have bad331 : 331∉P := childOut h.r (c:=83) (by decide) bad83
  have bad12577 : 12577∉P := childOut h.r (c:=331) (by decide +kernel) bad331
  have bad173 : 173∉P := threeOut h.r (by decide)
  have bad13147 : 13147∉P := childOut h.r (c:=173) (by decide +kernel) bad173
  have bad11 : 11∉P := threeOut h.r (by decide)
  have bad373 : 373∉P := childOut h.r (c:=11) (by decide) bad11
  have bad14173 : 14173∉P := childOut h.r (c:=373) (by decide +kernel) bad373
  have bad379 : 379∉P := sameOut h.r (c:=5) (h.has 19 (by decide)) (by decide)
  have bad14401 : 14401∉P := childOut h.r (c:=379) (by decide +kernel) bad379
  have bad409 : 409∉P := sameOut h.r (c:=5) (h.has 19 (by decide)) (by decide)
  have bad15541 : 15541∉P := childOut h.r (c:=409) (by decide +kernel) bad409
  have bad16111 : 16111∉P := childOut h.r (c:=53) (by decide) bad53
  have bad433 : 433∉P := sameOut h.r (c:=7) (h.has 223 (by decide)) (by decide)
  have bad16453 : 16453∉P := childOut h.r (c:=433) (by decide +kernel) bad433
  have bad109 : 109∉P := sameOut h.r (c:=5) (h.has 19 (by decide)) (by decide)
  have bad16567 : 16567∉P := childOut h.r (c:=109) (by decide) bad109
  have bad233 : 233∉P := threeOut h.r (by decide)
  have bad17707 : 17707∉P := childOut h.r (c:=233) (by decide +kernel) bad233
  have bad20101 : 20101∉P := squareOut h.r (c:=23) (by decide)
  have bad269 : 269∉P := threeOut h.r (by decide)
  have bad20443 : 20443∉P := childOut h.r (c:=269) (by decide +kernel) bad269
  have bad22381 : 22381∉P := squareOut h.r (c:=19) (by decide)
  have bad307 : 307∉P := sameOut h.r (c:=7) (h.has 223 (by decide)) (by decide)
  have bad613 : 613∉P := childOut h.r (c:=307) (by decide +kernel) bad307
  have bad23293 : 23293∉P := childOut h.r (c:=613) (by decide +kernel) bad613
  have bad631 : 631∉P := childOut h.r (c:=79) (by decide) bad79
  have bad23977 : 23977∉P := childOut h.r (c:=631) (by decide +kernel) bad631
  have bad317 : 317∉P := threeOut h.r (by decide)
  have bad24091 : 24091∉P := childOut h.r (c:=317) (by decide +kernel) bad317
  have bad661 : 661∉P := childOut h.r (c:=331) (by decide +kernel) bad331
  have bad25117 : 25117∉P := childOut h.r (c:=661) (by decide +kernel) bad661
  have bad347 : 347∉P := threeOut h.r (by decide)
  have bad26371 : 26371∉P := childOut h.r (c:=347) (by decide +kernel) bad347
  have bad26713 : 26713∉P := squareOut h.r (c:=19) (by decide)
  have bad359 : 359∉P := threeOut h.r (by decide)
  have bad27283 : 27283∉P := childOut h.r (c:=359) (by decide +kernel) bad359
  have bad27967 : 27967∉P := childOut h.r (c:=23) (by decide) bad23
  have bad739 : 739∉P := sameOut h.r (c:=5) (h.has 19 (by decide)) (by decide)
  have bad28081 : 28081∉P := childOut h.r (c:=739) (by decide +kernel) bad739
  have bad751 : 751∉P := childOut h.r (c:=47) (by decide) bad47
  have bad28537 : 28537∉P := childOut h.r (c:=751) (by decide +kernel) bad751
  have bad769 : 769∉P := sameOut h.r (c:=5) (h.has 19 (by decide)) (by decide)
  have bad29221 : 29221∉P := childOut h.r (c:=769) (by decide +kernel) bad769
  have bad101 : 101∉P := threeOut h.r (by decide)
  have bad30703 : 30703∉P := childOut h.r (c:=101) (by decide) bad101
  have bad811 : 811∉P := sameOut h.r (c:=7) (h.has 223 (by decide)) (by decide)
  have bad30817 : 30817∉P := childOut h.r (c:=811) (by decide +kernel) bad811
  have bad61 : 61∉P := heavyOut h 61 [3,5,7,19,31,61] (by decide) (by decide +kernel)
  have bad991 : 991∉P := by
    exact h.lacks 991 (by decide)
  have bad2293 : 2293∉P := childOut h.r (c:=37) (by decide) bad37
  have bad17 : 17∉P := threeOut h.r (by decide)
  have bad67 : 67∉P := childOut h.r (c:=17) (by decide) bad17
  have bad4153 : 4153∉P := childOut h.r (c:=67) (by decide) bad67
  have bad127 : 127∉P := heavyOut h 127 [3,5,7,19,31,127] (by decide) (by decide +kernel)
  have final := cap (R:=({3,7,31,4111,8191,16447,131071}:Finset ℕ)) pr ha he bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[3,5,7,19,31,223,1783,3967,4111,7933,8191,8221,16381,16447,19531,63463] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact sameStep h 5 hp edge (by decide) (by norm_num) (by decide) (by decide +kernel)
      · exact sameStep h 19 hp edge (by decide) (by norm_num) (by decide) (by decide +kernel)
      · exact sameStep h 223 hp edge (by decide) (by norm_num) (by decide) (by decide +kernel)
      · exact hintStep h.r rows 1623 [37,151,607,1747,2203,2887,3001,3571,4027,4483,5281,5623,5737,6763,6991,7333,7561,8017,9157,10753,11551,12007,12577,13147,14173,14401,15541,16111,16453,16567,17707,19531,20101,20443,22381,23293,23977,24091,25117,26371,26713,27283,27967,28081,28537,29221,30703,30817] [1,1,5,5,17,1,7,5,13,7,11,17,5,7,23,1,7,5,5,1,7,11,5,5,47,1,1,5,5,11,7,1,5,29,7,1,41,5,17,1,11,7,5,11,31,17,1,5,7,1,1,7,5,5,11,7,13,5,61,1,13,1,5,5,1,11,1,5,5,7,1,47,5,13,37,31,7,5,5,7,1,73,5,7,11,71,13,5,5,17,7,29,5,5,1,11,79,5,11,13,7,1,5,5,7,1,17,5,53,11,1,7,5,5,7,1,89,5,7,61,11,7,5,17,1,7,1,5,5,23,83,11,5,5,13,7,1,5,13,7,17,1,5,5,1,1,7,5,37,29,11,13,5,7,73,1,71,5,5,41,7,53,5,43,11,47,67,5,31,97,7,1,5,5,7,11,1,5,29,1,61,7,5,5,7,37,11,5,7,113,13,17,5,5,11,7,1,5,23,31,41,59,5,13,1,89,43,5,11,7,1,1,5,83,53,17,7,5,5,11,1,23,5,7,107,17,7,5,5,13,7,1,5,67,1,139,29,5,101,1,7,11,5,5,7,1,1,5,5,43,1,7,5,5,79,13,1,5,7,17,59,31,5,11,13,7,97,5,13,1,1] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
          · exact (bad37 hp).elim
          · exact (bad151 hp).elim
          · exact (bad607 hp).elim
          · exact (bad1747 hp).elim
          · exact (bad2203 hp).elim
          · exact (bad2887 hp).elim
          · exact (bad3001 hp).elim
          · exact (bad3571 hp).elim
          · exact (bad4027 hp).elim
          · exact (bad4483 hp).elim
          · exact (bad5281 hp).elim
          · exact (bad5623 hp).elim
          · exact (bad5737 hp).elim
          · exact (bad6763 hp).elim
          · exact (bad6991 hp).elim
          · exact (bad7333 hp).elim
          · exact (bad7561 hp).elim
          · exact (bad8017 hp).elim
          · exact (bad9157 hp).elim
          · exact (bad10753 hp).elim
          · exact (bad11551 hp).elim
          · exact (bad12007 hp).elim
          · exact (bad12577 hp).elim
          · exact (bad13147 hp).elim
          · exact (bad14173 hp).elim
          · exact (bad14401 hp).elim
          · exact (bad15541 hp).elim
          · exact (bad16111 hp).elim
          · exact (bad16453 hp).elim
          · exact (bad16567 hp).elim
          · exact (bad17707 hp).elim
          · decide +kernel
          · exact (bad20101 hp).elim
          · exact (bad20443 hp).elim
          · exact (bad22381 hp).elim
          · exact (bad23293 hp).elim
          · exact (bad23977 hp).elim
          · exact (bad24091 hp).elim
          · exact (bad25117 hp).elim
          · exact (bad26371 hp).elim
          · exact (bad26713 hp).elim
          · exact (bad27283 hp).elim
          · exact (bad27967 hp).elim
          · exact (bad28081 hp).elim
          · exact (bad28537 hp).elim
          · exact (bad29221 hp).elim
          · exact (bad30703 hp).elim
          · exact (bad30817 hp).elim
      · exact hintStep h.r rows 159 [61,991,2293,3967,4153] [1,13,7,5,5,1,11,29,5,5,17,7,1,37,5,23,7,11,7,5,19,1,1,5,5,7,59] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl|rfl|rfl|rfl|rfl
          · exact (bad61 hp).elim
          · exact (bad991 hp).elim
          · exact (bad2293 hp).elim
          · decide +kernel
          · exact (bad4153 hp).elim
      · exact hintStep h.r rows 16 [1783] [5,1,7] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl
          · decide +kernel
      · exact hintStep h.r rows 76 [] [5,17,109,13,151,5,7,19,59,11,5,263,37] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact hintStep h.r rows 4 [7933] [1] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl
          · decide +kernel
      · exact hintStep h.r rows 4 [8221] [1] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl
          · decide +kernel
      · exact hintStep h.r rows 9 [63463] [5,1] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl
          · decide +kernel
      · exact hintStep h.r rows 4 [16381] [1] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl
          · decide +kernel
      · exact hintStep h.r rows 18 [] [41,13,11] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact hintStep h.r rows 9 [] [181,7] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact hintStep h.r rows 9 [] [7,5] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact hintStep h.r rows 8 [] [11] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact hintStep h.r rows 3 [] [5] hp edge least (by decide +kernel) (by decide +kernel) (by simp))
    (fun p hp hx => by
      simp only [smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · exact (bad127 hp).elim
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257Branch9

namespace OMA.Weight257Branch11

private abbrev H (P : Finset ℕ) := Known P [3,5,7,19,31,223,991] [1783]

private def tbl : List (ℕ×ℚ) := [(3,(336862949/200000000)),
  (5,(12632360587/10000000000)),
  (7,(717496451/625000000)),
  (19,(2105393431/2000000000)),
  (31,(322950339/312500000)),
  (223,(5022475157/5000000000)),
  (991,(10011460509/10000000000)),
  (4111,(625234751/625000000)),
  (7927,(1000136831/1000000000)),
  (8191,(2500484549/2500000000)),
  (8221,(2000264639/2000000000)),
  (16381,(1250089657/1250000000)),
  (16447,(5000357403/5000000000)),
  (19531,(10000618797/10000000000))]
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel

theorem reject {a e : ℕ} {P : Finset ℕ} (h : H P) (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a) (he : 32≤e)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : False := by
  have bad37 : 37∉P := heavyOut h 37 [3,5,7,19,31,37] (by decide) (by decide +kernel)
  have bad151 : 151∉P := heavyOut h 151 [3,5,7,19,31,151] (by decide) (by decide +kernel)
  have bad607 : 607∉P := heavyOut h 607 [3,5,7,19,31,223,607,991] (by decide) (by decide +kernel)
  have bad23 : 23∉P := threeOut h.r (by decide)
  have bad1747 : 1747∉P := childOut h.r (c:=23) (by decide) bad23
  have bad29 : 29∉P := threeOut h.r (by decide)
  have bad2203 : 2203∉P := childOut h.r (c:=29) (by decide) bad29
  have bad2887 : 2887∉P := squareOut h.r (c:=19) (by decide)
  have bad79 : 79∉P := sameOut h.r (c:=5) (h.has 19 (by decide)) (by decide)
  have bad3001 : 3001∉P := childOut h.r (c:=79) (by decide) bad79
  have bad47 : 47∉P := threeOut h.r (by decide)
  have bad3571 : 3571∉P := childOut h.r (c:=47) (by decide) bad47
  have bad53 : 53∉P := threeOut h.r (by decide)
  have bad4027 : 4027∉P := childOut h.r (c:=53) (by decide) bad53
  have bad59 : 59∉P := threeOut h.r (by decide)
  have bad4483 : 4483∉P := childOut h.r (c:=59) (by decide) bad59
  have bad139 : 139∉P := sameOut h.r (c:=5) (h.has 19 (by decide)) (by decide)
  have bad5281 : 5281∉P := childOut h.r (c:=139) (by decide) bad139
  have bad5623 : 5623∉P := childOut h.r (c:=37) (by decide) bad37
  have bad5737 : 5737∉P := childOut h.r (c:=151) (by decide) bad151
  have bad89 : 89∉P := threeOut h.r (by decide)
  have bad6763 : 6763∉P := childOut h.r (c:=89) (by decide) bad89
  have bad6991 : 6991∉P := childOut h.r (c:=23) (by decide) bad23
  have bad97 : 97∉P := squareOut h.r (c:=7) (by decide)
  have bad193 : 193∉P := childOut h.r (c:=97) (by decide) bad97
  have bad7333 : 7333∉P := childOut h.r (c:=193) (by decide +kernel) bad193
  have bad199 : 199∉P := squareOut h.r (c:=5) (by decide)
  have bad7561 : 7561∉P := childOut h.r (c:=199) (by decide +kernel) bad199
  have bad211 : 211∉P := childOut h.r (c:=53) (by decide) bad53
  have bad8017 : 8017∉P := childOut h.r (c:=211) (by decide +kernel) bad211
  have bad241 : 241∉P := squareOut h.r (c:=11) (by decide)
  have bad9157 : 9157∉P := childOut h.r (c:=241) (by decide +kernel) bad241
  have bad71 : 71∉P := threeOut h.r (by decide)
  have bad283 : 283∉P := childOut h.r (c:=71) (by decide) bad71
  have bad10753 : 10753∉P := childOut h.r (c:=283) (by decide +kernel) bad283
  have bad11551 : 11551∉P := squareOut h.r (c:=19) (by decide)
  have bad12007 : 12007∉P := childOut h.r (c:=79) (by decide) bad79
  have bad83 : 83∉P := threeOut h.r (by decide)
  have bad331 : 331∉P := childOut h.r (c:=83) (by decide) bad83
  have bad12577 : 12577∉P := childOut h.r (c:=331) (by decide +kernel) bad331
  have bad173 : 173∉P := threeOut h.r (by decide)
  have bad13147 : 13147∉P := childOut h.r (c:=173) (by decide +kernel) bad173
  have bad11 : 11∉P := threeOut h.r (by decide)
  have bad373 : 373∉P := childOut h.r (c:=11) (by decide) bad11
  have bad14173 : 14173∉P := childOut h.r (c:=373) (by decide +kernel) bad373
  have bad379 : 379∉P := sameOut h.r (c:=5) (h.has 19 (by decide)) (by decide)
  have bad14401 : 14401∉P := childOut h.r (c:=379) (by decide +kernel) bad379
  have bad409 : 409∉P := sameOut h.r (c:=5) (h.has 19 (by decide)) (by decide)
  have bad15541 : 15541∉P := childOut h.r (c:=409) (by decide +kernel) bad409
  have bad16111 : 16111∉P := childOut h.r (c:=53) (by decide) bad53
  have bad433 : 433∉P := sameOut h.r (c:=7) (h.has 223 (by decide)) (by decide)
  have bad16453 : 16453∉P := childOut h.r (c:=433) (by decide +kernel) bad433
  have bad109 : 109∉P := sameOut h.r (c:=5) (h.has 19 (by decide)) (by decide)
  have bad16567 : 16567∉P := childOut h.r (c:=109) (by decide) bad109
  have bad233 : 233∉P := threeOut h.r (by decide)
  have bad17707 : 17707∉P := childOut h.r (c:=233) (by decide +kernel) bad233
  have bad20101 : 20101∉P := squareOut h.r (c:=23) (by decide)
  have bad269 : 269∉P := threeOut h.r (by decide)
  have bad20443 : 20443∉P := childOut h.r (c:=269) (by decide +kernel) bad269
  have bad22381 : 22381∉P := squareOut h.r (c:=19) (by decide)
  have bad307 : 307∉P := sameOut h.r (c:=7) (h.has 223 (by decide)) (by decide)
  have bad613 : 613∉P := childOut h.r (c:=307) (by decide +kernel) bad307
  have bad23293 : 23293∉P := childOut h.r (c:=613) (by decide +kernel) bad613
  have bad631 : 631∉P := childOut h.r (c:=79) (by decide) bad79
  have bad23977 : 23977∉P := childOut h.r (c:=631) (by decide +kernel) bad631
  have bad317 : 317∉P := threeOut h.r (by decide)
  have bad24091 : 24091∉P := childOut h.r (c:=317) (by decide +kernel) bad317
  have bad661 : 661∉P := childOut h.r (c:=331) (by decide +kernel) bad331
  have bad25117 : 25117∉P := childOut h.r (c:=661) (by decide +kernel) bad661
  have bad347 : 347∉P := threeOut h.r (by decide)
  have bad26371 : 26371∉P := childOut h.r (c:=347) (by decide +kernel) bad347
  have bad26713 : 26713∉P := squareOut h.r (c:=19) (by decide)
  have bad359 : 359∉P := threeOut h.r (by decide)
  have bad27283 : 27283∉P := childOut h.r (c:=359) (by decide +kernel) bad359
  have bad27967 : 27967∉P := childOut h.r (c:=23) (by decide) bad23
  have bad739 : 739∉P := sameOut h.r (c:=5) (h.has 19 (by decide)) (by decide)
  have bad28081 : 28081∉P := childOut h.r (c:=739) (by decide +kernel) bad739
  have bad751 : 751∉P := childOut h.r (c:=47) (by decide) bad47
  have bad28537 : 28537∉P := childOut h.r (c:=751) (by decide +kernel) bad751
  have bad769 : 769∉P := sameOut h.r (c:=5) (h.has 19 (by decide)) (by decide)
  have bad29221 : 29221∉P := childOut h.r (c:=769) (by decide +kernel) bad769
  have bad101 : 101∉P := threeOut h.r (by decide)
  have bad30703 : 30703∉P := childOut h.r (c:=101) (by decide) bad101
  have bad811 : 811∉P := sameOut h.r (c:=7) (h.has 223 (by decide)) (by decide)
  have bad30817 : 30817∉P := childOut h.r (c:=811) (by decide +kernel) bad811
  have bad31957 : 31957∉P := squareOut h.r (c:=29) (by decide)
  have bad1783 : 1783∉P := by
    exact h.lacks 1783 (by decide)
  have bad157 : 157∉P := childOut h.r (c:=79) (by decide) bad79
  have bad313 : 313∉P := childOut h.r (c:=157) (by decide +kernel) bad157
  have bad139597 : 139597∉P := childOut h.r (c:=313) (by decide +kernel) bad313
  have bad337 : 337∉P := squareOut h.r (c:=13) (by decide)
  have bad150301 : 150301∉P := childOut h.r (c:=337) (by decide +kernel) bad337
  have bad349 : 349∉P := squareOut h.r (c:=5) (by decide)
  have bad155653 : 155653∉P := childOut h.r (c:=349) (by decide +kernel) bad349
  have bad166357 : 166357∉P := childOut h.r (c:=373) (by decide +kernel) bad373
  have bad127 : 127∉P := heavyOut h 127 [3,5,7,19,31,127] (by decide) (by decide +kernel)
  have final := cap (R:=({3,7,31,4111,8191,16447,131071}:Finset ℕ)) pr ha he bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[3,5,7,19,31,223,991,4111,7927,8191,8221,16381,16447,19531] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact sameStep h 5 hp edge (by decide) (by norm_num) (by decide) (by decide +kernel)
      · exact sameStep h 19 hp edge (by decide) (by norm_num) (by decide) (by decide +kernel)
      · exact sameStep h 223 hp edge (by decide) (by norm_num) (by decide) (by decide +kernel)
      · exact hintStep h.r rows 1702 [37,151,607,1747,2203,2887,3001,3571,4027,4483,5281,5623,5737,6763,6991,7333,7561,8017,9157,10753,11551,12007,12577,13147,14173,14401,15541,16111,16453,16567,17707,19531,20101,20443,22381,23293,23977,24091,25117,26371,26713,27283,27967,28081,28537,29221,30703,30817,31957] [1,1,5,5,17,1,7,5,13,7,11,17,5,7,23,1,7,5,5,1,7,11,5,5,47,1,1,5,5,11,7,1,5,29,7,1,41,5,17,1,11,7,5,11,31,17,1,5,7,1,1,7,5,5,11,7,13,5,61,1,13,1,5,5,1,11,1,5,5,7,1,47,5,13,37,31,7,5,5,7,1,73,5,7,11,71,13,5,5,17,7,29,5,5,1,11,79,5,11,13,7,1,5,5,7,1,17,5,53,11,1,7,5,5,7,1,89,5,7,61,11,7,5,17,1,7,1,5,5,23,83,11,5,5,13,7,1,5,13,7,17,1,5,5,1,1,7,5,37,29,11,13,5,7,73,1,71,5,5,41,7,53,5,43,11,47,67,5,31,97,7,1,5,5,7,11,1,5,29,1,61,7,5,5,7,37,11,5,7,113,13,17,5,5,11,7,1,5,23,31,41,59,5,13,1,89,43,5,11,7,1,1,5,83,53,17,7,5,5,11,1,23,5,7,107,17,7,5,5,13,7,1,5,67,1,139,29,5,101,1,7,11,5,5,7,1,1,5,5,43,1,7,5,5,79,13,1,5,7,17,59,31,5,11,13,7,97,5,13,1,1,11,5,5,11,7,17,5,5,7,1,13,5,5] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
          · exact (bad37 hp).elim
          · exact (bad151 hp).elim
          · exact (bad607 hp).elim
          · exact (bad1747 hp).elim
          · exact (bad2203 hp).elim
          · exact (bad2887 hp).elim
          · exact (bad3001 hp).elim
          · exact (bad3571 hp).elim
          · exact (bad4027 hp).elim
          · exact (bad4483 hp).elim
          · exact (bad5281 hp).elim
          · exact (bad5623 hp).elim
          · exact (bad5737 hp).elim
          · exact (bad6763 hp).elim
          · exact (bad6991 hp).elim
          · exact (bad7333 hp).elim
          · exact (bad7561 hp).elim
          · exact (bad8017 hp).elim
          · exact (bad9157 hp).elim
          · exact (bad10753 hp).elim
          · exact (bad11551 hp).elim
          · exact (bad12007 hp).elim
          · exact (bad12577 hp).elim
          · exact (bad13147 hp).elim
          · exact (bad14173 hp).elim
          · exact (bad14401 hp).elim
          · exact (bad15541 hp).elim
          · exact (bad16111 hp).elim
          · exact (bad16453 hp).elim
          · exact (bad16567 hp).elim
          · exact (bad17707 hp).elim
          · decide +kernel
          · exact (bad20101 hp).elim
          · exact (bad20443 hp).elim
          · exact (bad22381 hp).elim
          · exact (bad23293 hp).elim
          · exact (bad23977 hp).elim
          · exact (bad24091 hp).elim
          · exact (bad25117 hp).elim
          · exact (bad26371 hp).elim
          · exact (bad26713 hp).elim
          · exact (bad27283 hp).elim
          · exact (bad27967 hp).elim
          · exact (bad28081 hp).elim
          · exact (bad28537 hp).elim
          · exact (bad29221 hp).elim
          · exact (bad30703 hp).elim
          · exact (bad30817 hp).elim
          · exact (bad31957 hp).elim
      · exact sameStep h 991 hp edge (by decide) (by norm_num) (by decide) (by decide +kernel)
      · exact hintStep h.r rows 840 [1783,139597,150301,155653,166357] [5,1,7,7,11,5,37,11,5,7,5,59,29,5,127,5,13,7,19,29,5,17,67,5,7,5,11,41,167,13,5,7,97,103,71,5,173,11,7,59,5,29,13,37,23,5,47,71,11,149,5,7,7,5,139,5,19,41,5,7,5,137,11,101,193,5,7,23,13,13,5,107,17,7,271,5,109,29,163,179,5,11,13,43,53,5,7,7,5,17,5,137,11,47,7,5,61,31,41,29,5,7,269,11,1,5,17,13,7,241,5,181,1,19,11,5,1,37,5,179,5,7,7,17,1,5,43,191,29,7,5,197,19,13,13,5,7,53,5,41] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl|rfl|rfl|rfl|rfl
          · exact (bad1783 hp).elim
          · exact (bad139597 hp).elim
          · exact (bad150301 hp).elim
          · exact (bad155653 hp).elim
          · exact (bad166357 hp).elim
      · exact hintStep h.r rows 15 [7927] [7,1,7] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl
          · decide +kernel
      · exact hintStep h.r rows 4 [8221] [1] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl
          · decide +kernel
      · exact hintStep h.r rows 24 [] [83,5,7,23] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact hintStep h.r rows 4 [16381] [1] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl
          · decide +kernel
      · exact hintStep h.r rows 23 [] [41,13,11,5] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact hintStep h.r rows 12 [] [181,7] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact hintStep h.r rows 12 [] [7,5] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact hintStep h.r rows 10 [] [11,7] hp edge least (by decide +kernel) (by decide +kernel) (by simp))
    (fun p hp hx => by
      simp only [smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · exact (bad127 hp).elim
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257Branch11

namespace OMA.Weight257Strong
open Finset

/- Exactly one of 607 and 991 belongs to the support. -/
theorem one_of_607_991 {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2) (no257 : 257∉P) (five : 5∈P) (ha : 32≤a) (he : 32≤e)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) :
    (607∈P ∧ 991∉P) ∨ (607∉P ∧ 991∈P) := by
  classical
  have base := forced_support pr no257 five ha he bal
  have facts := buildRules pr no257 five bal
  by_cases h607 : 607∈P
  · left
    refine ⟨h607,?_⟩
    intro h991
    have h := facts.light ({3,5,7,19,31,223,607,991}:Finset ℕ) (by
      intro p hp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with h|h|h|h|h|h|h|h <;> subst p <;> first | exact h607 | exact h991 | exact base (by decide))
    exact (not_le_of_gt h) (by decide +kernel)
  · right
    refine ⟨h607,?_⟩
    by_contra h991
    apply OMA.Weight257Branch9.reject (a:=a) (e:=e) (P:=P) _ pr ha he bal
    refine ⟨facts,?_,?_⟩
    · intro p hp
      apply base
      simpa only [Finset.mem_insert,Finset.mem_singleton,List.mem_cons,List.not_mem_nil,or_false] using hp
    · intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      obtain h|h := hp
      · exact h ▸ h607
      · exact h ▸ h991

end OMA.Weight257Strong

/- Restoring the global product from two compatible source equations.
This makes the 257-index sieve available on the fixed-weight companion step. -/
namespace OMA.Weight257Transfer
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1 (source_unique)

theorem at_eight {j : ℕ} {X : Finset ℕ} (i : ℕ)
    (pr : ∀p∈X,p.Prime ∧ p≠2 ∧ p≠257)
    (eq : (2^8+1)*(∏p∈X,(p+1))=2^i*257^j*(∏p∈X,p)) :
    X=∅ ∧ i=0 ∧ j=1 := by
  apply source_unique (Z:=∅) pr (by simp)
  · exact eq
  · norm_num

end OMA.Weight257Transfer

/- Eight short intervals for the repeated-257 branch, assuming six prescribed
simple primes.  Each of the two prime sets has its own natural-number source
equation.  A simple prime divisor of a successor must be in the same set.
This groups the prescribed primes into three blocks, each wholly on one side.
The dyadic exponent normalization is the accepted reduction in PR #45660. -/

namespace OMA.Weight257Bands
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1 (dyadic_index unique_allocation source_unique)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

def fixed : Finset ℕ := {3,5,7,19,31,223}

def weight (j : ℕ) : ℚ := (257:ℚ)^j/(2:ℚ)^(257^j : ℕ).log2

def quota (p : ℕ) : ℚ := ((p:ℚ)+1)/(p:ℚ)

def mass (A : Finset ℕ) : ℚ := ∏ p∈A,quota p

def width : ℚ := 131347/131072

def bands : List ℚ :=
  let x : ℚ := 32/19
  let y : ℚ := 256/223
  let z : ℚ := 32/31
  [1,x,y,z,x*y,x*z,y*z,x*y*z]

def Blocks (A : Finset ℕ) : Prop := (5∈A ↔ 3∈A) ∧ (19∈A ↔ 5∈A) ∧ (223∈A ↔ 7∈A)
instance (s : Finset ℕ) : Decidable (Blocks s) := by unfold Blocks; infer_instance

private theorem finite_bands : ∀ A : {A : Finset ℕ // A∈fixed.powerset},
    Blocks A.val → mass A.val ∈ bands := by decide +kernel

private theorem prime_in_source {X : Finset ℕ} {s i j q r : ℕ}
    (hx : ∀p∈X,p.Prime) (bx : s*(∏p∈X,(p+1))=2^i*257^j*(∏p∈X,p))
    (hq : q∈X) (pr : r.Prime) (r2 : r≠2) (r257 : r≠257) (edge : r∣q+1) : r∈X := by
  have all : r∣s*(∏p∈X,(p+1)) :=
    (edge.trans (dvd_prod_of_mem (fun p : ℕ => p+1) hq)).trans (dvd_mul_left _ _)
  rw [bx] at all
  rcases pr.dvd_mul.mp all with const|member
  · rcases pr.dvd_mul.mp const with t|u
    · exact (r2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow t))).elim
    · exact (r257 ((Nat.prime_dvd_prime_iff_eq pr (by decide +kernel : Nat.Prime 257)).mp
        (pr.dvd_of_dvd_pow u))).elim
  · obtain ⟨p,hp,hdiv⟩ := pr.prime.exists_mem_finset_dvd member
    exact ((Nat.prime_dvd_prime_iff_eq pr (hx p hp)).mp hdiv) ▸ hp

private theorem source_quota {X : Finset ℕ} {U V : ℕ} (hu : 0<U)
    (pos : ∀p∈X, 0<p) (eq : (U+1)*(∏p∈X,(p+1))=V*(∏p∈X,p)) :
    mass X < (V:ℚ)/(U:ℚ) := by
  have e : ((U:ℚ)+1)*(∏p∈X,((p:ℚ)+1))=(V:ℚ)*(∏p∈X,(p:ℚ)) := by
    have conv := congrArg (fun t : ℕ => (t:ℚ)) eq
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_prod] using conv
  have dpos : 0 < ∏p∈X,(p:ℚ) := prod_pos (fun p hp => by exact_mod_cast pos p hp)
  have npos : 0 < ∏p∈X,((p:ℚ)+1) := prod_pos (by intros; positivity)
  unfold mass quota
  rw [prod_div_distrib]
  apply (div_lt_div_iff₀ dpos (by exact_mod_cast hu)).mpr
  nlinarith

private theorem quota_mono {A X : Finset ℕ} (sub : A⊆X) (prime : ∀p∈X,p.Prime) :
    mass A ≤ mass X := by
  apply prod_le_prod_of_subset_of_one_le sub
  · intro p _
    unfold quota
    positivity
  · intro p hp _
    have pos : (0:ℚ)<p := by exact_mod_cast (prime p hp).pos
    unfold quota
    rw [le_div_iff₀ pos]
    linarith

/-- The six prescribed primes enter in three inseparable groups. The mass
of the fixed portion in X gives the actual lower endpoint of its interval. -/
theorem split_bands {a e i j i' j' : ℕ} {X Y : Finset ℕ}
    (xp : ∀p∈X,p.Prime) (yp : ∀p∈Y,p.Prime) (dis : Disjoint X Y)
    (support : fixed ⊆ X∪Y)
    (bx : (2^a+1)*(∏p∈X,(p+1))=2^i*257^j*(∏p∈X,p))
    (by' : (257^e+1)*(∏p∈Y,(p+1))=2^i'*257^j'*(∏p∈Y,p))
    (hi : i+i'=a+1) (hj : j+j'=e) :
    let A := fixed ∩ X
    Blocks A ∧ mass A∈bands ∧ mass A<weight j ∧ weight j < mass A*width := by
  classical
  let A := fixed ∩ X
  let B := fixed\A
  have af : A⊆fixed := inter_subset_left
  have ax : A⊆X := inter_subset_right
  have bys : B⊆Y := by
    intro p hp
    obtain ⟨pf,na⟩ := mem_sdiff.mp hp
    rcases mem_union.mp (support pf) with h|h
    · exact (na (mem_inter.mpr ⟨pf,h⟩)).elim
    · exact h
  have same (q r : ℕ) (qf : q∈fixed) (rf : r∈fixed) (rp : r.Prime)
      (r2 : r≠2) (r257 : r≠257) (edge : r∣q+1) : q∈A ↔ r∈A := by
    constructor
    · exact fun h => mem_inter.mpr ⟨rf,prime_in_source xp bx (ax h) rp r2 r257 edge⟩
    · intro hr
      rcases mem_union.mp (support qf) with qx|qy
      · exact mem_inter.mpr ⟨qf,qx⟩
      · exact (disjoint_left.mp dis (ax hr) (prime_in_source yp by' qy rp r2 r257 edge)).elim
  have blocks : Blocks A := ⟨same 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    same 19 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    same 223 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  have list := finite_bands ⟨A,mem_powerset.mpr af⟩ blocks
  have xquota := source_quota (U:=2^a) (by positivity) (fun p hp => (xp p hp).pos) bx
  have yquota := source_quota (U:=257^e) (by positivity) (fun p hp => (yp p hp).pos) by'
  obtain ⟨dle,ei,ei'⟩ := dyadic_index (fun p hp => (xp p hp).pos)
    (fun p hp => (yp p hp).pos) bx by' hi hj
  have aeq : a=i+(257^j).log2 := by omega
  have xscale : (↑(2^i*257^j : ℕ):ℚ)/↑(2^a : ℕ) = weight j := by
    rw [aeq]
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,weight,pow_add]
    field_simp
  have yscale : (↑(2^i'*257^j' : ℕ):ℚ)/↑(257^e : ℕ) = 2/weight j := by
    rw [← hj,ei']
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,weight,pow_add,pow_one]
    field_simp
  rw [xscale] at xquota
  rw [yscale] at yquota
  have wpos : 0<weight j := by unfold weight; positivity
  have mpos : 0 < mass A := by
    apply prod_pos
    intro p hp
    have pos : (0:ℚ)<p := by exact_mod_cast (xp p (ax hp)).pos
    unfold quota
    positivity
  have whole : mass B * mass A = (262144/131347 : ℚ) := calc
    _ = mass fixed := prod_sdiff af
    _ = _ := by decide +kernel
  have upper : mass B * weight j < 2 :=
    (lt_div_iff₀ wpos).mp ((quota_mono bys yp).trans_lt yquota)
  have all : (262144/131347:ℚ)*weight j < 2*mass A := by
    rw [← whole]
    nlinarith [mul_lt_mul_of_pos_right upper mpos]
  exact ⟨blocks,list,(quota_mono ax xp).trans_lt xquota,by unfold width; linarith⟩

private def Cases (j : ℕ) (L : ℚ) : Prop :=
  (j=44 ∧ L=8192/6913) ∨ (j=134 ∧ L=32/19) ∨ (j=142 ∧ L=1024/589)

private instance (j L) : Decidable (Cases j L) := by unfold Cases; infer_instance

private theorem checked_indices : ∀ v : Fin 178, ∀ L : {x : ℚ // x∈bands.toFinset},
    L.val<weight v.val → weight v.val<L.val*width → Cases v.val L.val := by
  decide +kernel

/-- The admissible intervals below the first new dyadic block leave only
three indices. Each has a unique weight from the eight listed endpoints. -/
theorem small_indices {j : ℕ} (hj : j<178) {L : ℚ} (lst : L∈bands)
    (lo : L<weight j) (hi : weight j<L*width) :
    (j=44 ∧ L=8192/6913) ∨ (j=134 ∧ L=32/19) ∨ (j=142 ∧ L=1024/589) :=
  checked_indices ⟨j,hj⟩ ⟨L,List.mem_toFinset.mpr lst⟩ lo hi

private def Allocation (j : ℕ) (A : Finset ℕ) : Prop :=
  (j=44 ∧ A={7,31,223}) ∨ (j=134 ∧ A={3,5,19}) ∨ (j=142 ∧ A={3,5,19,31})

private instance (j A) : Decidable (Allocation j A) := by unfold Allocation; infer_instance

private theorem unique_endpoints : ∀ A : {A : Finset ℕ // A∈fixed.powerset},
    Blocks A.val →
      (mass A.val=8192/6913 → Allocation 44 A.val) ∧
      (mass A.val=32/19 → Allocation 134 A.val) ∧
      (mass A.val=1024/589 → Allocation 142 A.val) := by decide +kernel

/-- Exact distribution of the six fixed primes below weight 178. -/
theorem split_small {a e i j i' j' : ℕ} {X Y : Finset ℕ}
    (xp : ∀p∈X,p.Prime) (yp : ∀p∈Y,p.Prime) (dis : Disjoint X Y)
    (support : fixed ⊆ X∪Y)
    (bx : (2^a+1)*(∏p∈X,(p+1))=2^i*257^j*(∏p∈X,p))
    (by' : (257^e+1)*(∏p∈Y,(p+1))=2^i'*257^j'*(∏p∈Y,p))
    (hi : i+i'=a+1) (hj : j+j'=e) (lt : j<178) :
    let A := fixed∩X
    (j=44 ∧ A={7,31,223}) ∨ (j=134 ∧ A={3,5,19}) ∨
      (j=142 ∧ A={3,5,19,31}) := by
  obtain ⟨blocks,list,lo,up⟩ := split_bands xp yp dis support bx by' hi hj
  have eqs := unique_endpoints ⟨fixed∩X,mem_powerset.mpr inter_subset_left⟩ blocks
  rcases small_indices lt list lo up with ⟨rfl,eq⟩|⟨rfl,eq⟩|⟨rfl,eq⟩
  · exact eqs.1 eq
  · exact eqs.2.1 eq
  · exact eqs.2.2 eq

/-- Transfer to an arbitrary proposed first source. The existence and uniqueness
in #45660 reconstruct its compatible odd source. -/
theorem global_bands {a e i j : ℕ} {P X : Finset ℕ}
    (prime : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (global : (2^a+1)*(257^e+1)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (support : fixed⊆P) (hx : X⊆P)
    (bx : (2^a+1)*(∏p∈X,(p+1))=2^i*257^j*(∏p∈X,p)) :
    let A := fixed∩X
    Blocks A ∧ mass A∈bands ∧ mass A<weight j ∧ weight j < mass A*width ∧
      (j<178 → (j=44 ∧ A={7,31,223}) ∨ (j=134 ∧ A={3,5,19}) ∨
        (j=142 ∧ A={3,5,19,31})) := by
  classical
  obtain ⟨Z,hz,i0,j0,i1,j1,bz,by',hi,hj,_⟩ := unique_allocation prime global
  obtain ⟨ex,ei,ej⟩ := source_unique (fun p hp => prime p (hx hp)) (fun p hp => prime p (hz hp)) bx bz
  subst Z
  subst i0
  subst j0
  have cover : fixed⊆X∪(P\X) := by
    intro p hp
    by_cases h : p∈X
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨support hp,h⟩)
  have dis : Disjoint X (P\X) := disjoint_left.mpr (fun _ hx' hy => (mem_sdiff.mp hy).2 hx')
  have px (p : ℕ) (hp : p∈X) := (prime p (hx hp)).1
  have py (p : ℕ) (hp : p∈P\X) := (prime p (mem_sdiff.mp hp).1).1
  obtain ⟨groups,list,lower,upper⟩ := split_bands px py dis cover bx by' hi hj
  exact ⟨groups,list,lower,upper,split_small px py dis cover bx by' hi hj⟩

end OMA.Weight257Bands

/- Source-by-source abundancy bounds for the three small indices.
A prime and an ordinary prime divisor of its successor belong to the same
source. Using 19 | 608 and 31 | 992 determines the side of each of 607
and 991 and rules out two of the three small weights. -/

namespace OMA.Weight257SmallCases
open Finset Weight257Bands
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1 (dyadic_index)

theorem child {X : Finset ℕ} {s i j q r : ℕ}
    (hx : ∀p∈X,p.Prime) (bx : s*(∏p∈X,(p+1))=2^i*257^j*(∏p∈X,p))
    (hq : q∈X) (pr : r.Prime) (r2 : r≠2) (r257 : r≠257) (edge : r∣q+1) : r∈X := by
  have all : r∣s*(∏p∈X,(p+1)) :=
    (edge.trans (dvd_prod_of_mem (fun p : ℕ => p+1) hq)).trans (dvd_mul_left _ _)
  rw [bx] at all
  rcases pr.dvd_mul.mp all with const|member
  · rcases pr.dvd_mul.mp const with t|u
    · exact (r2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow t))).elim
    · exact (r257 ((Nat.prime_dvd_prime_iff_eq pr (by decide +kernel : Nat.Prime 257)).mp
        (pr.dvd_of_dvd_pow u))).elim
  · obtain ⟨p,hp,hdiv⟩ := pr.prime.exists_mem_finset_dvd member
    exact ((Nat.prime_dvd_prime_iff_eq pr (hx p hp)).mp hdiv) ▸ hp

private theorem source_quota {X : Finset ℕ} {U V : ℕ} (hu : 0<U)
    (pos : ∀p∈X, 0<p) (eq : (U+1)*(∏p∈X,(p+1))=V*(∏p∈X,p)) :
    mass X < (V:ℚ)/(U:ℚ) := by
  have e : ((U:ℚ)+1)*(∏p∈X,((p:ℚ)+1))=(V:ℚ)*(∏p∈X,(p:ℚ)) := by
    have conv := congrArg (fun t : ℕ => (t:ℚ)) eq
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_prod] using conv
  have dpos : 0 < ∏p∈X,(p:ℚ) := prod_pos (fun p hp => by exact_mod_cast pos p hp)
  have npos : 0 < ∏p∈X,((p:ℚ)+1) := prod_pos (by intros; positivity)
  unfold mass quota
  rw [prod_div_distrib]
  apply (div_lt_div_iff₀ dpos (by exact_mod_cast hu)).mpr
  nlinarith

theorem monotone {A X : Finset ℕ} (sub : A⊆X) (prime : ∀p∈X,p.Prime) :
    mass A ≤ mass X := by
  apply prod_le_prod_of_subset_of_one_le sub
  · intro p _
    unfold quota
    positivity
  · intro p hp _
    have pos : (0:ℚ)<p := by exact_mod_cast (prime p hp).pos
    unfold quota
    rw [le_div_iff₀ pos]
    linarith

def Fits (A : Finset ℕ) (p c j : ℕ) : Prop :=
  (c∈A → mass (insert p A) < weight j) ∧
  (c∉A → mass (insert p (fixed\A)) * weight j < 2)
instance (A p c j) : Decidable (Fits A p c j) := by unfold Fits; infer_instance

structure Sources (a e i j i' j' : ℕ) (X Y : Finset ℕ) : Prop where
  xp : ∀p∈X,p.Prime
  yp : ∀p∈Y,p.Prime
  dis : Disjoint X Y
  supp : fixed⊆X∪Y
  left : (2^a+1)*(∏p∈X,(p+1))=2^i*257^j*(∏p∈X,p)
  right : (257^e+1)*(∏p∈Y,(p+1))=2^i'*257^j'*(∏p∈Y,p)
  two : i+i'=a+1
  odd : j+j'=e

theorem source_caps {a e i j i' j' X Y} (s : Sources a e i j i' j' X Y) :
    (∀A⊆X,mass A < weight j) ∧ (∀B⊆Y,mass B*weight j < 2) := by
  have xl := source_quota (U:=2^a) (by positivity) (fun p hp => (s.xp p hp).pos) s.left
  have yl := source_quota (U:=257^e) (by positivity) (fun p hp => (s.yp p hp).pos) s.right
  obtain ⟨dl,ei,ei'⟩ := dyadic_index (fun p hp => (s.xp p hp).pos)
    (fun p hp => (s.yp p hp).pos) s.left s.right s.two s.odd
  have ae : a=i+(257^j).log2 := by omega
  have xs : (↑(2^i*257^j : ℕ):ℚ)/↑(2^a : ℕ)=weight j := by
    rw [ae]
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,weight,pow_add]
    field_simp
  have ys : (↑(2^i'*257^j' : ℕ):ℚ)/↑(257^e : ℕ)=2/weight j := by
    rw [← s.odd,ei']
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,weight,pow_add,pow_one]
    field_simp
  rw [xs] at xl
  rw [ys] at yl
  have wp : 0 < weight j := by unfold weight; positivity
  exact ⟨fun _ h => (monotone h s.xp).trans_lt xl,
    fun _ h => (lt_div_iff₀ wp).mp ((monotone h s.yp).trans_lt yl)⟩

theorem same_side {a e i j i' j' X Y p c} (s : Sources a e i j i' j' X Y)
    (hp : p∈X∪Y) (pc : c.Prime) (c2 : c≠2) (cz : c≠257) (ed : c∣p+1) : p∈X ↔ c∈X := by
  constructor
  · exact fun m => child s.xp s.left m pc c2 cz ed
  · intro cx
    rcases mem_union.mp hp with m|m
    · exact m
    · exact (disjoint_left.mp s.dis cx (child s.yp s.right m pc c2 cz ed)).elim

private theorem needed {a e i j i' j' X Y p c} (s : Sources a e i j i' j' X Y)
    (hp : p∈X∪Y) (cf : c∈fixed) (pc : c.Prime) (c2 : c≠2) (cz : c≠257)
    (ed : c∣p+1) : Fits (fixed∩X) p c j := by
  have both := same_side s hp pc c2 cz ed
  have sc := source_caps s
  constructor
  · intro h
    exact sc.1 _ (insert_subset_iff.mpr ⟨both.mpr (mem_inter.mp h).2,inter_subset_right⟩)
  · intro h
    have ny : p∉X := fun m => h (mem_inter.mpr ⟨cf,both.mp m⟩)
    have py := (mem_union.mp hp).resolve_left ny
    apply sc.2
    apply insert_subset_iff.mpr
    refine ⟨py,?_⟩
    intro z hz
    obtain ⟨f,nx⟩ := mem_sdiff.mp hz
    exact (mem_union.mp (s.supp f)).resolve_left (fun x => nx (mem_inter.mpr ⟨f,x⟩))

private theorem impossible :
    (¬Fits {7,31,223} 607 19 44) ∧
    ((¬Fits {3,5,19} 607 19 134) ∧ (¬Fits {3,5,19} 991 31 134)) ∧
    ((¬Fits {3,5,19,31} 607 19 142) ∧ (¬Fits {3,5,19,31} 991 31 142)) := by decide +kernel

/-- Of the three weights below 178 only 44 can accommodate either next
prime. It forces 991 into the dyadic side. -/
theorem only_44 {a e i j i' j' X Y} (s : Sources a e i j i' j' X Y) (lt : j<178)
    (extra : 607∈X∪Y ∨ 991∈X∪Y) :
    j=44 ∧ fixed∩X={7,31,223} ∧ 607∉X∪Y ∧ 991∈X := by
  have a607 := fun (m : 607∈X∪Y) => needed s m (c:=19) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have a991 := fun (m : 991∈X∪Y) => needed s m (c:=31) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  obtain ⟨rfl,set⟩|⟨rfl,set⟩|⟨rfl,set⟩ := split_small s.xp s.yp s.dis s.supp
    s.left s.right s.two s.odd lt
  · have absent : 607∉X∪Y := fun h => impossible.1 (set ▸ a607 h)
    have present := extra.resolve_left absent
    have m31 : 31∈X := (mem_inter.mp (show 31∈fixed∩X from set ▸ (by decide))).2
    exact ⟨rfl,set,absent,(same_side s present (c:=31) (by decide) (by decide) (by decide) (by decide)).mpr m31⟩
  · exact (extra.elim (fun h => impossible.2.1.1 (set ▸ a607 h))
      (fun h => impossible.2.1.2 (set ▸ a991 h))).elim
  · exact (extra.elim (fun h => impossible.2.2.1 (set ▸ a607 h))
      (fun h => impossible.2.2.2 (set ▸ a991 h))).elim

end OMA.Weight257SmallCases

/- Proper divisors and explicit small child primes certify finite coefficient tables. -/
namespace OMA.Weight257FastRows
open OMA.Weight257Strong

def row (c k : ℕ) (xs : List ℕ) (w : ℕ) : Prop :=
  let p:=c*k-1
  if w=0 then p∈xs
  else if w=1 then p≤1
  else if w=2 then 3∣c*k ∧ p≠5
  else if w%2=0 then 1<w/2 ∧ w/2<p ∧ w/2∣p
  else (w/2).Prime ∧ w/2≠2 ∧ w/2≠257 ∧ w/2<c ∧ w/2∣c*k

instance (c k : ℕ) (xs : List ℕ) (w : ℕ) : Decidable (row c k xs w) := by
  unfold row
  dsimp only
  repeat first | split | infer_instance

theorem window {P : Finset ℕ} (r : Rules P) {p c K : ℕ} (xs : List ℕ)
    (hp : p∈P) (edge : c∣p+1)
    (least : ∀ d : ℕ, d.Prime → d≠2 → d∉({257}:Finset ℕ) → d∣p+1 → c≤d)
    (far : p+1<c*K) (pos : 0<c)
    (table : ∀k<K,∃w,row c k xs w) : p∈xs := by
  obtain ⟨k,eq⟩ := edge
  have h : k<K := by rwa [eq,Nat.mul_lt_mul_left pos] at far
  obtain ⟨w,hw⟩ := table k h
  have shift : c*k-1=p := by omega
  unfold row at hw
  dsimp only at hw
  rw [shift,←eq] at hw
  split at hw
  · exact hw
  split at hw
  · have bound := (r.prime p hp).two_le
    omega
  split at hw
  · exact (hw.2 (r.three hp hw.1)).elim
  split at hw
  · rcases (Nat.dvd_prime (r.prime p hp)).mp hw.2.2 with h1|hp'
    · omega
    · omega
  · exact (Nat.not_le_of_lt hw.2.2.2.1) (least _ hw.1 hw.2.1 (by simpa using hw.2.2.1) hw.2.2.2.2)|>.elim

def fastAt (sp : List ℕ) (k : ℕ) : ℕ :=
  match k%6 with
  | 1 | 5 => 4
  | 2 => sp[k/6]?.getD 0
  | 4 => 6
  | _ => 2

theorem fastStep {P : Finset ℕ} (r : Rules P) {t : List (ℕ × ℚ)}
    (rows : t.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true) {p c : ℕ} (K : ℕ) (xs sp : List ℕ)
    (hp : p∈P) (edge : c∣p+1) (least : ∀ d : ℕ, d.Prime → d≠2 → d∉({257}:Finset ℕ) → d∣p+1 → c≤d)
    (cap : 2≤c*K-1 ∧ A c*B (c*K-1)≤W t c) (tab : (List.range K).all (fun k => decide (row c k xs (fastAt sp k)))=true)
    (rest : p∈xs → A c*W t p≤W t c) : A c*W t p≤W t c := by
  by_cases far : c*K ≤ p+1
  · exact OMA.Weight257ProofTable.farWeight r rows hp cap.1 (by omega) cap.2
  · exact rest (window r xs hp edge least (K:=K) (by omega) (Nat.pos_of_dvd_of_pos edge p.succ_pos)
      fun k h => ⟨_,of_decide_eq_true (List.all_eq_true.mp tab k (List.mem_range.mpr h))⟩)

end OMA.Weight257FastRows

/- Larger verified root window for the 991–1783 branch. The forest bound is
adapted from OMA.Weight257Strong.cap and uses OMA.Weight257Roots.combined_threshold. -/
namespace OMA.Weight257SourceCap
open Finset
open OMA.Weight257Strong (A B)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
/- Weights allowed by the dyadic component at j=44, together with the
ordinary prime forest rules inherited from the global balance. -/
structure Known44 (P : Finset ℕ) (yes no : List ℕ) : Prop extends Weight257Strong.Known P yes no where
  strict : ∀ S ⊆ P, (∏p∈S,A p)<(257^44/2^352:ℚ)

def smallRoots : Finset ℕ := {3,7,31,127,4111,8191,16447,131071,263167,524287,528391,2113567,16842751}
private def rootDiv : ℕ → ℕ → ℕ
  | 0,1 => 2
  | 0,2 => 2
  | 0,3 => 2
  | 1,1 => 3
  | 1,2 => 7
  | 2,1 => 13
  | 2,2 => 3
  | 3,1 => 3
  | 4,0 => 3
  | 4,2 => 3
  | 5,1 => 3
  | 6,0 => 3
  | 6,2 => 3
  | 7,1 => 3
  | 7,2 => 7
  | 8,0 => 3
  | 8,1 => 11
  | 8,2 => 3
  | 9,0 => 7
  | 9,1 => 3
  | 10,0 => 3
  | 11,0 => 23
  | 11,1 => 3
  | 12,0 => 3
  | 12,1 => 29
  | 13,1 => 3
  | 14,0 => 3
  | 14,1 => 13
  | 15,0 => 7
  | 15,1 => 3
  | 16,0 => 3
  | 18,0 => 3
  | 20,0 => 3
  | 21,0 => 7
  | 22,0 => 3
  | 23,0 => 47
  | 24,0 => 3
  | 25,0 => 31
  | _, _ => 1
private theorem finite_roots {q : ℕ} (pr : q.Prime) (odd : q≠2) (sm : q<33554432)
    (leaf : ∀ c, c.Prime → c≠2 → c∣q+1 → c∈({257}:Finset ℕ)) : q∈smallRoots := by
  obtain ⟨k,j,h⟩ := two_pow_mul_pow_of_odd_primes_eq (M:=q+1) (z:=257) (by omega)
    (fun c hc h2 hd => Finset.mem_singleton.mp (leaf c hc h2 hd))
  have kp : 1≤2^k := Nat.one_le_two_pow
  have jp : 1≤257^j := Nat.one_le_pow j 257 (by decide)
  have ksmall : k<27 := by
    by_contra! large
    have w := Nat.pow_le_pow_right (by decide : 0<2) large
    norm_num at w
    nlinarith [Nat.mul_le_mul_left (2^k) jp]
  have jsmall : j<4 := by
    by_contra! large
    have w := Nat.pow_le_pow_right (by decide : 0<257) large
    norm_num at w
    nlinarith [Nat.mul_le_mul_right (257^j) kp]
  have valid : ∀ k : Fin 27, ∀ j : Fin 4, let n := 2^k.val*257^j.val-1
      n<33554432 → n∈smallRoots ∨ n≤1 ∨ n=2 ∨ (1<rootDiv k j ∧ rootDiv k j<n ∧ rootDiv k j∣n) ∨ 3∣n+1 := by decide +kernel
  have val := valid ⟨k,ksmall⟩ ⟨j,jsmall⟩
  have m : 2^k*257^j-1=q := by omega
  dsimp only at val
  rw [m] at val
  obtain yes|low|two|cop|th := val sm
  · exact yes
  · have := pr.two_le; omega
  · exact (odd two).elim
  · obtain ⟨une,lt,div⟩ := cop
    rcases (Nat.dvd_prime pr).mp div with h|h <;> omega
  · have := leaf 3 (by decide) (by decide) th
    norm_num at this

theorem cap {a : ℕ} {P R : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2) (ha : 32≤a)
    (balance : (2^a+1)*2^353*(∏p∈P,(p+1))=2^(a+1)*257^44*(∏p∈P,p))
    (w : ℕ→ℚ) (bounds : ∀p∈P,A p≤w p ∧ w p≤B p)
    (steps : ∀ p∈P, ∀ c∈P, c∣p+1 →
      (∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→c≤d) → w c≠B c → A c*w p≤w c)
    (keep : ∀p∈P,p∈smallRoots→p∈R) (ones : ∀p∈R,1≤w p) :
    (2:ℚ)≤ (4294967297/4294967296)*(2^353/257^44)*(∏p∈R,w p)*(33554432/33554413) := by
  classical
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257^44 → c∈({257}:Finset ℕ) := prime_dvd_prime_pow (by decide +kernel)
  obtain ⟨L,sub,leaf,ineq⟩ := master_gen pr hK (by positivity) balance w bounds steps
  let U := L.filter (fun p => p<33554432)
  let V := L.filter (fun p => ¬p<33554432)
  have vp (p : ℕ) (hp : p∈V) : p∈P := sub (Finset.mem_filter.mp hp).1
  have wpos (p : ℕ) (hp : p∈P) : 0≤w p := by
    apply le_trans _ (bounds p hp).1
    unfold A
    positivity
  have low : ∏p∈U,w p ≤ ∏p∈R,w p := Finset.prod_le_prod_of_subset_of_one_le
    (fun p hp => let v := Finset.mem_filter.mp hp; keep p (sub v.1)
      (finite_roots (pr p (sub v.1)).1 (pr p (sub v.1)).2 v.2 (leaf p v.1)))
    (fun p hp => wpos p (sub (Finset.mem_filter.mp hp).1)) (fun p hp _ => ones p hp)
  have upper : ∏p∈V,w p ≤ (33554432/33554413:ℚ) := by
    calc _ ≤ ∏p∈V,OMA.Weight257Roots.beta p := Finset.prod_le_prod
            (fun p hp => wpos p (vp p hp)) (fun p hp => (bounds p (vp p hp)).2)
         _ ≤ _ := by
           have h := OMA.Weight257Roots.combined_threshold V (M:=33554432) (L:=3) (by decide)
             (by decide) (by decide) (fun p hp => (pr p (vp p hp)).1.two_le)
             (fun p hp => by have := (Finset.mem_filter.mp hp).2; omega) (fun p hp => by
               by_cases h : ∃k,p+1=2^k
               · exact Or.inl h
               · exact Or.inr (zleaf_form (by decide +kernel : Nat.Prime 257) (by decide)
                   (pr p (vp p hp)).1 (pr p (vp p hp)).2 (leaf p (Finset.mem_filter.mp hp).1) h))
           norm_num at h ⊢
           exact h
  have x : (4294967296:ℚ)≤2^a := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) ha)
  have z : (1:ℚ)/2^a≤1/4294967296 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have fac : (1+1/(2:ℚ)^a)*(((2^353:ℕ):ℚ)/((257^44:ℕ):ℚ)) ≤
      (4294967297/4294967296:ℚ)*(2^353/257^44) := by
    push_cast
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith
  have prodR : 0≤∏p∈R,w p := Finset.prod_nonneg fun p hp => (zero_le_one.trans (ones p hp))
  have sEq : (∏p∈U,w p)*(∏p∈V,w p)=∏p∈L,w p := Finset.prod_filter_mul_prod_filter_not L _ _
  rw [←sEq] at ineq
  refine ineq.trans ?_
  rw [mul_assoc ((4294967297/4294967296:ℚ)*(2^353/257^44))]
  exact mul_le_mul fac (mul_le_mul low upper (Finset.prod_nonneg fun p hp => wpos p (vp p hp)) prodR)
    (mul_nonneg (Finset.prod_nonneg fun p hp => wpos p (sub (Finset.mem_filter.mp hp).1))
      (Finset.prod_nonneg fun p hp => wpos p (vp p hp))) (by positivity)

end OMA.Weight257SourceCap

/- A dyadic-source forest certificate for a subcase at 257-weight 44.
The interval checking uses explicit small-prime and proper-factor witnesses.
Path-weight generation adapts OMA.Weight257Strong and its generator. -/
open Finset OMA.Weight257Strong
namespace OMA.Weight257ColorRow0

private abbrev H (P : Finset ℕ) := OMA.Weight257SourceCap.Known44 P [7,31,223,991,1783,7927] [3,5,19,607,4111]

private def tbl : List (ℕ×ℚ) := [(7,(11486315697/10000000000)),
  (31,(10334306119/10000000000)),
  (223,(5025263117/5000000000)),
  (991,(2502839763/2500000000)),
  (1783,(10005657813/10000000000)),
  (7927,(2500316739/2500000000)),
  (16447,(10000613459/10000000000)),
  (131071,(500004087/500000000)),
  (228223,(500002463/500000000)),
  (263167,(2500010861/2500000000)),
  (524287,(2000006811/2000000000)),
  (528391,(1000002437/1000000000)),
  (1048573,(10000014981/10000000000))]
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel

theorem reject {a : ℕ} {P : Finset ℕ} (h : H P) (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a)
    (bal : (2^a+1)*2^353*(∏p∈P,(p+1))=2^(a+1)*257^44*(∏p∈P,p)) : False := by
  have bad3 : 3∉P := by
    exact h.lacks 3 (by decide)
  have bad127 : 127∉P := by
    intro hp
    have cap := h.strict ({7,31,127}:Finset ℕ) (by
      intro y hy
      simp only [Finset.mem_insert,Finset.mem_singleton] at hy
      rcases hy with rfl|rfl|rfl
      · exact (h.has 7 (by decide))
      · exact (h.has 31 (by decide))
      · exact hp)
    exact (not_le_of_gt cap) (by decide +kernel)
  have bad4111 : 4111∉P := by
    exact h.lacks 4111 (by decide)
  have bad8191 : 8191∉P := by
    intro hp
    have cap := h.strict ({7,31,223,991,1783,7927,8191}:Finset ℕ) (by
      intro y hy
      simp only [Finset.mem_insert,Finset.mem_singleton] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact (h.has 7 (by decide))
      · exact (h.has 31 (by decide))
      · exact (h.has 223 (by decide))
      · exact (h.has 991 (by decide))
      · exact (h.has 1783 (by decide))
      · exact (h.has 7927 (by decide))
      · exact hp)
    exact (not_le_of_gt cap) (by decide +kernel)
  have final := OMA.Weight257SourceCap.cap (R:=({7,31,16447,131071,263167,524287,528391,2113567,16842751}:Finset ℕ)) pr ha bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[7,31,223,991,1783,7927,16447,131071,228223,263167,524287,528391,1048573] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact sameStep h.1 223 hp edge (by decide) (by norm_num) (by decide) (by decide +kernel)
      · exact sameStep h.1 991 hp edge (by decide) (by norm_num) (by decide) (by decide +kernel)
      · exact sameStep h.1 1783 hp edge (by decide) (by norm_num) (by decide) (by decide +kernel)
      · exact sameStep h.1 7927 hp edge (by decide) (by norm_num) (by decide) (by decide +kernel)
      · exact OMA.Weight257FastRows.fastStep h.r rows 228 [228223] [10,34,218,26,302,10,14,38,118,22,10,526,75,14,87,10,26,214,34,59,10,0,135,46,147,10,38,14,122,26,10,22,382,86,14,10,219,15] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl
          · decide +kernel
      · exact OMA.Weight257FastRows.fastStep h.r rows 464 [] [166,10,15,46,14,58,10,82,11,26,38,10,22,11,62,34,10,118,14,59,1306,10,26,22,147,14,10,83,446,38,106,10,14,11,22,26,10,15,142,14,458,10,255,718,254,22,10,134,26,34,694,10,315,14,94,802,10,87,262,179,14,10,23,58,122,15,10,14,86,3602,423,10,46,74,14,278,10] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact OMA.Weight257FastRows.fastStep h.r rows 224 [] [14,10,15,26,27,34,10,14,22,15,63,10,75,58,14,47,10,46,11,22,38,10,34,11,147,39,10,83,14,26,22,10,1678,334,207,14,10] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact OMA.Weight257FastRows.fastStep h.r rows 29 [] [22,26,15,622,10] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact OMA.Weight257FastRows.fastStep h.r rows 17 [] [10,34,15] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact OMA.Weight257FastRows.fastStep h.r rows 14 [] [214,10] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact OMA.Weight257FastRows.fastStep h.r rows 3 [1048573] [] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl
          · decide +kernel
      · exact OMA.Weight257FastRows.fastStep h.r rows 7 [] [22] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact OMA.Weight257FastRows.fastStep h.r rows 4 [] [10] hp edge least (by decide +kernel) (by decide +kernel) (by simp))
    (fun p hp hx => by
      simp only [OMA.Weight257SourceCap.smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact (bad3 hp).elim
      · decide +kernel
      · decide +kernel
      · exact (bad127 hp).elim
      · exact (bad4111 hp).elim
      · exact (bad8191 hp).elim
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257ColorRow0

/- A dyadic-source forest certificate for a subcase at 257-weight 44.
The interval checking uses explicit small-prime and proper-factor witnesses.
Path-weight generation adapts OMA.Weight257Strong and its generator. -/
open Finset OMA.Weight257Strong
namespace OMA.Weight257ColorRow1

private abbrev H (P : Finset ℕ) := OMA.Weight257SourceCap.Known44 P [7,31,223,991,1783,8191,16447] [3,5,19,607,4111,7927]

private def tbl : List (ℕ×ℚ) := [(7,(5743157597/5000000000)),
  (31,(5166503619/5000000000)),
  (223,(5025262897/5000000000)),
  (991,(10010100761/10000000000)),
  (1783,(80045259/80000000)),
  (8191,(2000256619/2000000000)),
  (16447,(10000613021/10000000000)),
  (131071,(5000040651/5000000000)),
  (228223,(5000024411/5000000000)),
  (262111,(2000012447/2000000000)),
  (263167,(5000021503/5000000000)),
  (524221,(10000024083/10000000000)),
  (524287,(10000033617/10000000000)),
  (528391,(2500005983/2500000000)),
  (1048573,(10000014543/10000000000))]
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel

theorem reject {a : ℕ} {P : Finset ℕ} (h : H P) (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a)
    (bal : (2^a+1)*2^353*(∏p∈P,(p+1))=2^(a+1)*257^44*(∏p∈P,p)) : False := by
  have bad7927 : 7927∉P := by
    exact h.lacks 7927 (by decide)
  have bad499 : 499∉P := by
    intro hp
    exact h.r.square (c:=5) hp (by norm_num) (by decide) (by decide) (by decide)
  have bad997 : 997∉P := by
    intro hp
    exact bad499 (h.r.child (c:=499) hp (by norm_num) (by decide) (by decide) (by decide))
  have bad1976053 : 1976053∉P := by
    intro hp
    exact bad997 (h.r.child (c:=997) hp (by norm_num) (by decide) (by decide) (by decide))
  have bad16381 : 16381∉P := by
    intro hp
    have cap := h.strict ({7,31,223,991,1783,8191,16381,16447}:Finset ℕ) (by
      intro y hy
      simp only [Finset.mem_insert,Finset.mem_singleton] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact (h.has 7 (by decide))
      · exact (h.has 31 (by decide))
      · exact (h.has 223 (by decide))
      · exact (h.has 991 (by decide))
      · exact (h.has 1783 (by decide))
      · exact (h.has 8191 (by decide))
      · exact hp
      · exact (h.has 16447 (by decide)))
    exact (not_le_of_gt cap) (by decide +kernel)
  have bad3 : 3∉P := by
    exact h.lacks 3 (by decide)
  have bad127 : 127∉P := by
    intro hp
    have cap := h.strict ({7,31,127}:Finset ℕ) (by
      intro y hy
      simp only [Finset.mem_insert,Finset.mem_singleton] at hy
      rcases hy with rfl|rfl|rfl
      · exact (h.has 7 (by decide))
      · exact (h.has 31 (by decide))
      · exact hp)
    exact (not_le_of_gt cap) (by decide +kernel)
  have bad4111 : 4111∉P := by
    exact h.lacks 4111 (by decide)
  have final := OMA.Weight257SourceCap.cap (R:=({7,31,8191,16447,131071,263167,524287,528391,2113567,16842751}:Finset ℕ)) pr ha bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[7,31,223,991,1783,8191,16447,131071,228223,262111,263167,524221,524287,528391,1048573] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact sameStep h.1 223 hp edge (by decide) (by norm_num) (by decide) (by decide +kernel)
      · exact sameStep h.1 991 hp edge (by decide) (by norm_num) (by decide) (by decide +kernel)
      · exact sameStep h.1 1783 hp edge (by decide) (by norm_num) (by decide) (by decide +kernel)
      · exact OMA.Weight257FastRows.fastStep h.r rows 2032 [7927,1976053] [14,0,15,11,10,38,39,14,11,10,63,158,26,11,10,34,15,46,134,10,22,14,74,11,10,26,159,83,14,10,15,22,34,94,10,14,219,278,26,10,46,358,14,38,10,206,62,862,118,10,303,26,315,22,10,146,14,87,11,10,122,47,38,14,10,15,34,298,11,10,14,215,15,542,10,22,459,14,58,10,94,38,27,34,10,134,22,263,866,10,26,14,555,11,10,23,74,22,14,10,34,922,166,26,10,14,23,58,22,10,82,335,14,11,10,1142,26,34,86,10,422,122,1546,11,10,95,14,94,146,10,22,538,46,14,10,1514,58,386,38,10,14,22,26,11,10,219,879,14,206,10,23,34,22,11,10,26,15,38,11,10,27,14,975,22,10,58,118,503,14,10,62,214,23,11,10,14,38,15,46,10,254,26,14,11,10,22,27,563,346,10,1143,15,82,11,10,38,14,75,11,10,1538,46,34,14,10,1874,1239,22,11,10,14,635,562,11,10,35,178,14,22,10,26,94,1198,58,10,118,15,982,11,10,1383,14,62,26,10,394,34,179,14,10,22,502,1455,122,10,14,26,46,158,10,1503,22,14,34,10,718,142,387,11,10,23,15,22,62,10,399,14,803,94,10,34,38,26,14,10,1934,1659,27,214,10,14,58,15,566,10,26,134,14,1082,10,38,39,1762,46,10,22,554,447,26,10,202,14,1815,662,10,178,22,254,14,10,58,26,706,194,10,14,46,22,74,10,63,34,14,398,10,62,23,142,22,10,386,422,0,86,10,914,14,26,34] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl|rfl
          · exact (bad7927 hp).elim
          · exact (bad1976053 hp).elim
      · exact OMA.Weight257FastRows.fastStep h.r rows 230 [228223] [10,34,218,26,302,10,14,38,118,22,10,526,75,14,87,10,26,214,34,59,10,0,135,46,147,10,38,14,122,26,10,22,382,86,14,10,219,15] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl
          · decide +kernel
      · exact OMA.Weight257FastRows.fastStep h.r rows 40 [16381,262111] [0,14,26,11,10,0,58] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl|rfl
          · exact (bad16381 hp).elim
          · decide +kernel
      · exact OMA.Weight257FastRows.fastStep h.r rows 243 [] [14,10,15,26,27,34,10,14,22,15,63,10,75,58,14,47,10,46,11,22,38,10,34,11,147,39,10,83,14,26,22,10,1678,334,207,14,10,74,142,34,46] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact OMA.Weight257FastRows.fastStep h.r rows 31 [] [22,26,15,622,10] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact OMA.Weight257FastRows.fastStep h.r rows 18 [] [10,34,15] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact OMA.Weight257FastRows.fastStep h.r rows 4 [524221] [] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl
          · decide +kernel
      · exact OMA.Weight257FastRows.fastStep h.r rows 16 [] [214,10,15] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact OMA.Weight257FastRows.fastStep h.r rows 8 [] [34] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact OMA.Weight257FastRows.fastStep h.r rows 3 [1048573] [] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl
          · decide +kernel
      · exact OMA.Weight257FastRows.fastStep h.r rows 8 [] [22] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact OMA.Weight257FastRows.fastStep h.r rows 4 [] [10] hp edge least (by decide +kernel) (by decide +kernel) (by simp))
    (fun p hp hx => by
      simp only [OMA.Weight257SourceCap.smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact (bad3 hp).elim
      · decide +kernel
      · decide +kernel
      · exact (bad127 hp).elim
      · exact (bad4111 hp).elim
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257ColorRow1

/- A dyadic-source forest certificate for a subcase at 257-weight 44.
The interval checking uses explicit small-prime and proper-factor witnesses.
Path-weight generation adapts OMA.Weight257Strong and its generator. -/
open Finset OMA.Weight257Strong
namespace OMA.Weight257ColorRow2

private abbrev H (P : Finset ℕ) := OMA.Weight257SourceCap.Known44 P [7,31,223,991,1783,8191] [3,5,19,607,4111,7927,16447]

private def tbl : List (ℕ×ℚ) := [(7,(5743158167/5000000000)),
  (31,(10333008263/10000000000)),
  (223,(1256315849/1250000000)),
  (991,(5005050877/5000000000)),
  (1783,(39084603/39062500)),
  (8191,(10001837391/10000000000)),
  (16381,(10000616463/10000000000)),
  (131071,(5000041147/5000000000)),
  (228223,(2000009963/2000000000)),
  (263167,(5000021999/5000000000)),
  (524287,(1000003461/1000000000)),
  (528391,(400000997/400000000)),
  (1048573,(625000971/625000000))]
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel

theorem reject {a : ℕ} {P : Finset ℕ} (h : H P) (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a)
    (bal : (2^a+1)*2^353*(∏p∈P,(p+1))=2^(a+1)*257^44*(∏p∈P,p)) : False := by
  have bad7927 : 7927∉P := by
    exact h.lacks 7927 (by decide)
  have bad3 : 3∉P := by
    exact h.lacks 3 (by decide)
  have bad127 : 127∉P := by
    intro hp
    have cap := h.strict ({7,31,127}:Finset ℕ) (by
      intro y hy
      simp only [Finset.mem_insert,Finset.mem_singleton] at hy
      rcases hy with rfl|rfl|rfl
      · exact (h.has 7 (by decide))
      · exact (h.has 31 (by decide))
      · exact hp)
    exact (not_le_of_gt cap) (by decide +kernel)
  have bad4111 : 4111∉P := by
    exact h.lacks 4111 (by decide)
  have bad16447 : 16447∉P := by
    exact h.lacks 16447 (by decide)
  have final := OMA.Weight257SourceCap.cap (R:=({7,31,8191,131071,263167,524287,528391,2113567,16842751}:Finset ℕ)) pr ha bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[7,31,223,991,1783,8191,16381,131071,228223,263167,524287,528391,1048573] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact sameStep h.1 223 hp edge (by decide) (by norm_num) (by decide) (by decide +kernel)
      · exact sameStep h.1 991 hp edge (by decide) (by norm_num) (by decide) (by decide +kernel)
      · exact sameStep h.1 1783 hp edge (by decide) (by norm_num) (by decide) (by decide +kernel)
      · exact OMA.Weight257FastRows.fastStep h.r rows 1848 [7927] [14,0,15,11,10,38,39,14,11,10,63,158,26,11,10,34,15,46,134,10,22,14,74,11,10,26,159,83,14,10,15,22,34,94,10,14,219,278,26,10,46,358,14,38,10,206,62,862,118,10,303,26,315,22,10,146,14,87,11,10,122,47,38,14,10,15,34,298,11,10,14,215,15,542,10,22,459,14,58,10,94,38,27,34,10,134,22,263,866,10,26,14,555,11,10,23,74,22,14,10,34,922,166,26,10,14,23,58,22,10,82,335,14,11,10,1142,26,34,86,10,422,122,1546,11,10,95,14,94,146,10,22,538,46,14,10,1514,58,386,38,10,14,22,26,11,10,219,879,14,206,10,23,34,22,11,10,26,15,38,11,10,27,14,975,22,10,58,118,503,14,10,62,214,23,11,10,14,38,15,46,10,254,26,14,11,10,22,27,563,346,10,1143,15,82,11,10,38,14,75,11,10,1538,46,34,14,10,1874,1239,22,11,10,14,635,562,11,10,35,178,14,22,10,26,94,1198,58,10,118,15,982,11,10,1383,14,62,26,10,394,34,179,14,10,22,502,1455,122,10,14,26,46,158,10,1503,22,14,34,10,718,142,387,11,10,23,15,22,62,10,399,14,803,94,10,34,38,26,14,10,1934,1659,27,214,10,14,58,15,566,10,26,134,14,1082,10,38,39,1762,46,10,22,554,447,26,10,202,14,1815,662,10,178,22,254] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl
          · exact (bad7927 hp).elim
      · exact OMA.Weight257FastRows.fastStep h.r rows 226 [228223] [10,34,218,26,302,10,14,38,118,22,10,526,75,14,87,10,26,214,34,59,10,0,135,46,147,10,38,14,122,26,10,22,382,86,14,10,219,15] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl
          · decide +kernel
      · exact OMA.Weight257FastRows.fastStep h.r rows 4 [16381] [] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl
          · decide +kernel
      · exact OMA.Weight257FastRows.fastStep h.r rows 204 [] [362,14,26,11,10,38,39,23,14,10,1366,146,62,34,10,14,122,1018,82,10,74,466,14,1966,10,46,626,83,26,10,22,95,195,11] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact OMA.Weight257FastRows.fastStep h.r rows 26 [] [22,26,15,622] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact OMA.Weight257FastRows.fastStep h.r rows 15 [] [10,34,15] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact OMA.Weight257FastRows.fastStep h.r rows 13 [] [214,10] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact OMA.Weight257FastRows.fastStep h.r rows 3 [1048573] [] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl
          · decide +kernel
      · exact OMA.Weight257FastRows.fastStep h.r rows 7 [] [22] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact OMA.Weight257FastRows.fastStep h.r rows 4 [] [10] hp edge least (by decide +kernel) (by decide +kernel) (by simp))
    (fun p hp hx => by
      simp only [OMA.Weight257SourceCap.smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact (bad3 hp).elim
      · decide +kernel
      · decide +kernel
      · exact (bad127 hp).elim
      · exact (bad4111 hp).elim
      · decide +kernel
      · exact (bad16447 hp).elim
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257ColorRow2

/- A dyadic-source forest certificate for a subcase at 257-weight 44.
The interval checking uses explicit small-prime and proper-factor witnesses.
Path-weight generation adapts OMA.Weight257Strong and its generator. -/
open Finset OMA.Weight257Strong
namespace OMA.Weight257ColorRow3

private abbrev H (P : Finset ℕ) := OMA.Weight257SourceCap.Known44 P [7,31,223,991,1783] [3,5,19,607,4111,7927,8191]

private def tbl : List (ℕ×ℚ) := [(7,(11486339753/10000000000)),
  (31,(10333029331/10000000000)),
  (223,(10050547283/10000000000)),
  (991,(2502530541/2500000000)),
  (1783,(625354923/625000000)),
  (16447,(10000634403/10000000000)),
  (131071,(10000102683/10000000000)),
  (228223,(10000070203/10000000000)),
  (263167,(10000064387/10000000000))]
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel

theorem reject {a : ℕ} {P : Finset ℕ} (h : H P) (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a)
    (bal : (2^a+1)*2^353*(∏p∈P,(p+1))=2^(a+1)*257^44*(∏p∈P,p)) : False := by
  have bad7927 : 7927∉P := by
    exact h.lacks 7927 (by decide)
  have bad3 : 3∉P := by
    exact h.lacks 3 (by decide)
  have bad127 : 127∉P := by
    intro hp
    have cap := h.strict ({7,31,127}:Finset ℕ) (by
      intro y hy
      simp only [Finset.mem_insert,Finset.mem_singleton] at hy
      rcases hy with rfl|rfl|rfl
      · exact (h.has 7 (by decide))
      · exact (h.has 31 (by decide))
      · exact hp)
    exact (not_le_of_gt cap) (by decide +kernel)
  have bad4111 : 4111∉P := by
    exact h.lacks 4111 (by decide)
  have bad8191 : 8191∉P := by
    exact h.lacks 8191 (by decide)
  have final := OMA.Weight257SourceCap.cap (R:=({7,31,16447,131071,263167,524287,528391,2113567,16842751}:Finset ℕ)) pr ha bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[7,31,223,991,1783,16447,131071,228223,263167] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact sameStep h.1 223 hp edge (by decide) (by norm_num) (by decide) (by decide +kernel)
      · exact sameStep h.1 991 hp edge (by decide) (by norm_num) (by decide) (by decide +kernel)
      · exact sameStep h.1 1783 hp edge (by decide) (by norm_num) (by decide) (by decide +kernel)
      · exact OMA.Weight257FastRows.fastStep h.r rows 645 [7927] [14,0,15,11,10,38,39,14,11,10,63,158,26,11,10,34,15,46,134,10,22,14,74,11,10,26,159,83,14,10,15,22,34,94,10,14,219,278,26,10,46,358,14,38,10,206,62,862,118,10,303,26,315,22,10,146,14,87,11,10,122,47,38,14,10,15,34,298,11,10,14,215,15,542,10,22,459,14,58,10,94,38,27,34,10,134,22,263,866,10,26,14,555,11,10,23,74,22,14,10,34,922,166,26,10,14,23,58] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl
          · exact (bad7927 hp).elim
      · exact OMA.Weight257FastRows.fastStep h.r rows 160 [228223] [10,34,218,26,302,10,14,38,118,22,10,526,75,14,87,10,26,214,34,59,10,0,135,46,147,10,38] hp edge least (by decide +kernel) (by decide +kernel) fun small => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl
          · decide +kernel
      · exact OMA.Weight257FastRows.fastStep h.r rows 47 [] [14,10,15,26,27,34,10,14] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact OMA.Weight257FastRows.fastStep h.r rows 6 [] [22] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact OMA.Weight257FastRows.fastStep h.r rows 4 [] [10] hp edge least (by decide +kernel) (by decide +kernel) (by simp)
      · exact OMA.Weight257FastRows.fastStep h.r rows 3 [] [214] hp edge least (by decide +kernel) (by decide +kernel) (by simp))
    (fun p hp hx => by
      simp only [OMA.Weight257SourceCap.smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact (bad3 hp).elim
      · decide +kernel
      · decide +kernel
      · exact (bad127 hp).elim
      · exact (bad4111 hp).elim
      · exact (bad8191 hp).elim
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257ColorRow3

/- The dyadic source at weight 44 cannot reach its required abundancy.
The four independently checked forest bounds split on 7927, 8191 and
16447 and count large dyadic and mixed roots through the uniform tail. -/
namespace OMA.Weight257No44
open Finset Weight257Strong Weight257Bands Weight257SmallCases Weight257SourceCap
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1 (dyadic_index)

/- The numeric target comes directly from the two integer balance equations. -/
theorem reject_source {a e i i' j' : ℕ} {X Y : Finset ℕ}
    (s : Sources a e i 44 i' j' X Y) (r : Rules (X∪Y))
    (pr : ∀p∈X,p.Prime ∧ p≠2) (ha : 32≤a)
    (set : fixed∩X={7,31,223}) (no607 : 607∉X∪Y) (m991 : 991∈X) (p1783 : 1783∈X∪Y) : False := by
  have inP {p : ℕ} (hp : p∈X) : p∈X∪Y := mem_union_left _ hp
  have rx : Rules X := {
    prime := s.xp
    outside := fun h => r.outside (inP h)
    child := fun {p c} hp => child s.xp s.left hp
    same := fun {p q c} hp hq => r.same (inP hp) (inP hq)
    square := fun {p c} hp => r.square (inP hp)
    three := fun {p} hp => r.three (inP hp)
    light := fun S hS => r.light S (fun _ h => inP (hS h)) }
  have log : (257^44:ℕ).log2=352 := by decide +kernel
  obtain ⟨order,exp,_⟩ := dyadic_index (fun p h => (s.xp p h).pos) (fun p h => (s.yp p h).pos)
    s.left s.right s.two s.odd
  rw [log] at order exp
  have powers : i+353=a+1 := by omega
  have bal : (2^a+1)*2^353*(∏p∈X,(p+1))=2^(a+1)*257^44*(∏p∈X,p) := calc
    _ = ((2^a+1)*(∏p∈X,(p+1)))*2^353 := by ring
    _ = (2^i*2^353)*257^44*(∏p∈X,p) := by rw [s.left]; ring
    _ = _ := by rw [←pow_add,powers]
  have target : weight 44=(257^44/2^352:ℚ) := by decide +kernel
  have strict (S : Finset ℕ) (sub : S⊆X) : (∏p∈S,A p)<(257^44/2^352:ℚ) := by
    have eq : (∏p∈S,A p)=mass S := by
      apply prod_congr rfl
      intro p hp
      have pos : (0:ℚ)<p := by exact_mod_cast (s.xp _ (sub hp)).pos
      unfold A quota
      field_simp
    rw [eq,←target]
    exact (source_caps s).1 S sub
  have good {p : ℕ} (hp : p∈({7,31,223}:Finset ℕ)) : p∈X := by
    rw [←set] at hp
    exact (mem_inter.mp hp).2
  have bad {p : ℕ} (pf : p∈fixed) (hp : p∉({7,31,223}:Finset ℕ)) : p∉X := by
    rw [←set] at hp
    exact fun h => hp (mem_inter.mpr ⟨pf,h⟩)
  have m7 := good (p:=7) (by decide)
  have m31 := good (p:=31) (by decide)
  have m223 := good (p:=223) (by decide)
  have n3 := bad (p:=3) (by decide) (by decide)
  have n5 := bad (p:=5) (by decide) (by decide)
  have n19 := bad (p:=19) (by decide) (by decide)
  have n607 (h : 607∈X) := no607 (inP h)
  have m1783 : 1783∈X := (same_side s p1783 (c:=223) (by decide +kernel) (by decide)
    (by decide) (by decide)).mpr m223
  have n4111 (h : 4111∈X) : False := by
    have b := strict {7,31,223,991,1783,4111} (by
      intro p hp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
    exact (not_le_of_gt b) (by decide +kernel)
  by_cases m7927 : 7927∈X
  · apply Weight257ColorRow0.reject (P:=X) ?_ pr ha bal
    refine ⟨⟨rx,?_,?_⟩,strict⟩
    · intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    · intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl <;> assumption
  · by_cases m8191 : 8191∈X
    · by_cases m16447 : 16447∈X
      · apply Weight257ColorRow1.reject (P:=X) ?_ pr ha bal
        refine ⟨⟨rx,?_,?_⟩,strict⟩
        · intro p hp
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
          rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
        · intro p hp
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
          rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
      · apply Weight257ColorRow2.reject (P:=X) ?_ pr ha bal
        refine ⟨⟨rx,?_,?_⟩,strict⟩
        · intro p hp
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
          rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
        · intro p hp
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
          rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    · apply Weight257ColorRow3.reject (P:=X) ?_ pr ha bal
      refine ⟨⟨rx,?_,?_⟩,strict⟩
      · intro p hp
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl <;> assumption
      · intro p hp
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

/- The union balance supplies 1783 from its already checked forest
certificate. Only source data and the 607/991 disjunction are needed. -/
theorem no_44 {a e i i' j' : ℕ} {X Y : Finset ℕ}
    (s : Sources a e i 44 i' j' X Y) (prime : ∀p∈X∪Y,p.Prime ∧ p≠2)
    (no257 : 257∉X∪Y) (ha : 32≤a) (he : 32≤e)
    (extra : 607∈X∪Y ∨ 991∈X∪Y)
    (full : (2^a+1)*(1+257^e)*(∏p∈X∪Y,(p+1))=2^(a+1)*257^e*(∏p∈X∪Y,p)) : False := by
  obtain ⟨_,set,no607,m991⟩ := only_44 s (by decide) extra
  have r := buildRules prime no257 (s.supp (by decide : 5∈fixed)) full
  have m1783 : 1783∈X∪Y := by
    by_contra no
    apply OMA.Weight257Branch11.reject (P:=X∪Y) ?_ prime ha he full
    refine ⟨r,?_,?_⟩
    · intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals first | exact mem_union_left _ m991 | exact s.supp (by decide)
    · simpa using no
  exact reject_source s r (fun p hp => prime p (mem_union_left _ hp)) ha set no607 m991 m1783

end OMA.Weight257No44

/- Removing the known simple primes in the repeated-257 branch.
All equalities are identities of natural numbers. The only known-prime
input is the inclusion of {3,5,7,19,31,223} in the simple support. -/

namespace OMA.Weight257Residual
open Finset Weight257Bands

def coefficients : Finset (ℕ × ℕ) :=
  {(0,1),(5,19),(8,223),(5,31),(13,19*223),(10,19*31),(13,223*31),(18,131347)}

private theorem fixed_ratio :
    131347*(∏p∈fixed,(p+1))=2^18*(∏p∈fixed,p) := by decide +kernel

private theorem finite_ratios : ∀ A : {S : Finset ℕ // S∈fixed.powerset},
    Blocks A.val → ∃ w∈coefficients,
      w.2*(∏p∈A.val,(p+1))=2^w.1*(∏p∈A.val,p) := by decide +kernel

private theorem clear {A P : Finset ℕ} (sub : A⊆P) {u v : ℕ}
    (coeff : v*(∏p∈A,(p+1))=2^u*(∏p∈A,p)) :
    (2^u*(∏p∈P\A,(p+1)))*(∏p∈A,p)=v*(∏p∈P,(p+1)) := by
  rw [← prod_sdiff (f:=fun p : ℕ => p+1) sub]
  calc
    _ = (2^u*(∏p∈A,p))*(∏p∈P\A,(p+1)) := by ring
    _ = (v*(∏p∈A,(p+1)))*(∏p∈P\A,(p+1)) := by rw [coeff]
    _ = _ := by ring

/-- Cancel any subcollection with known numerator/denominator ratio. -/
theorem strip {A P : Finset ℕ} {N D u v : ℕ} (sub : A⊆P)
    (positive : ∀p∈A,0<p)
    (bal : N*(∏p∈P,(p+1))=D*(∏p∈P,p))
    (coeff : v*(∏p∈A,(p+1))=2^u*(∏p∈A,p)) :
    N*2^u*(∏p∈P\A,(p+1))=D*v*(∏p∈P\A,p) := by
  apply Nat.eq_of_mul_eq_mul_right (prod_pos positive)
  calc
    _ = N*((2^u*(∏p∈P\A,(p+1)))*(∏p∈A,p)) := by ring
    _ = v*(N*(∏p∈P,(p+1))) := by rw [clear sub coeff]; ring
    _ = v*(D*(∏p∈P,p)) := by rw [bal]
    _ = _ := by rw [← prod_sdiff (f:=fun p : ℕ => p) sub]; ring

/-- The known six-prime factor leaves numerator 2^18 and denominator 131347. -/
theorem global_residual {a e : ℕ} {P : Finset ℕ} (support : fixed⊆P)
    (global : (2^a+1)*(257^e+1)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) :
    (2^a+1)*(257^e+1)*2^18*(∏p∈P\fixed,(p+1)) =
      2^(a+1)*257^e*131347*(∏p∈P\fixed,p) := by
  have hp : ∀p∈fixed,0<p := by decide +kernel
  exact strip support hp global fixed_ratio

private theorem erase_fixed (X : Finset ℕ) : X\(fixed∩X)=X\fixed := by
  ext p
  simp only [mem_sdiff,mem_inter]
  tauto

/-- Removing the fixed primes preserves the 257-adic budget exactly. -/
theorem same_valuation (X : Finset ℕ) :
    (∑p∈X,(p+1).factorization 257)=∑p∈X\fixed,(p+1).factorization 257 := by
  let A := fixed∩X
  have sub : A⊆X := inter_subset_right
  have each : ∀ p∈fixed, (p+1).factorization 257=0 := by decide +kernel
  have zero : (∑p∈A,(p+1).factorization 257)=0 :=
    sum_eq_zero fun p hp => each p (mem_inter.mp hp).1
  have split := sum_sdiff sub (f:=fun p : ℕ => (p+1).factorization 257)
  rw [zero,add_zero] at split
  simpa only [A,erase_fixed] using split.symm

/-- The first source has eight possible reduced coefficients, according to
which three blocks it contains. -/
theorem source_residual {a i j : ℕ} {X : Finset ℕ}
    (source : (2^a+1)*(∏p∈X,(p+1))=2^i*257^j*(∏p∈X,p))
    (groups : Blocks (fixed∩X)) :
    ∃ w∈coefficients,
      (2^a+1)*2^w.1*(∏p∈X\fixed,(p+1))=2^i*257^j*w.2*(∏p∈X\fixed,p) := by
  let A := fixed∩X
  have af : A⊆fixed := inter_subset_left
  have ax : A⊆X := inter_subset_right
  obtain ⟨w,mem,equ⟩ := finite_ratios ⟨A,mem_powerset.mpr af⟩ groups
  have hp : ∀p∈fixed,0<p := by decide +kernel
  have res := strip ax (fun p h => hp p (af h)) source equ
  exact ⟨w,mem,by simpa only [A,erase_fixed] using res⟩

/-- Positivity of both source corrections puts the product of shifted
primes strictly below twice the product of the primes. -/
theorem below_two {U V : ℕ} {P : Finset ℕ}
    (bal : (U+1)*(V+1)*(∏p∈P,(p+1))=2*U*V*(∏p∈P,p)) :
    (∏p∈P,(p+1)) < 2*(∏p∈P,p) := by
  have inc : U*V < (U+1)*(V+1) := by nlinarith
  have npos : 0 < ∏p∈P,(p+1) := prod_pos (fun p _ => Nat.succ_pos p)
  apply Nat.lt_of_mul_lt_mul_left (a:=U*V)
  calc
    (U*V)*(∏p∈P,(p+1)) < (U+1)*(V+1)*(∏p∈P,(p+1)) := Nat.mul_lt_mul_of_pos_right inc npos
    _ = _ := bal.trans (by ring)

/-- The strict mass inequality alone excludes every residual value below 477. -/
theorem lower_of_mass {P : Finset ℕ} (support : fixed⊆P)
    (below : (∏p∈P,(p+1)) < 2*(∏p∈P,p)) {r : ℕ} (hr : r∈P\fixed) : 477≤r := by
  let R := P\fixed
  have haveR : r∈R := hr
  have residual : 2^18*(∏p∈R,(p+1)) < 2*131347*(∏p∈R,p) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=∏p∈fixed,p)
    calc
      (2^18*(∏p∈R,(p+1)))*(∏p∈fixed,p) = 131347*(∏p∈P,(p+1)) := clear support fixed_ratio
      _ < 131347*(2*(∏p∈P,p)) := Nat.mul_lt_mul_of_pos_left below (by decide)
      _ = (2*131347*(∏p∈R,p))*(∏p∈fixed,p) := by
        rw [←prod_sdiff (f:=fun p : ℕ => p) support]
        ring
  have tail : (∏p∈R.erase r,p) ≤ ∏p∈R.erase r,(p+1) := prod_le_prod' fun p _ => Nat.le_succ p
  have isolate :
      (2^18*(r+1))*(∏p∈R.erase r,p)<(2*131347*r)*(∏p∈R.erase r,p) := calc
    _ ≤ (2^18*(r+1))*(∏p∈R.erase r,(p+1)) := Nat.mul_le_mul_left _ tail
    _ = 2^18*(∏p∈R,(p+1)) := by rw [←mul_prod_erase R (fun p : ℕ => p+1) haveR]; ring
    _ < 2*131347*(∏p∈R,p) := residual
    _ = _ := by rw [←mul_prod_erase R (fun p : ℕ => p) haveR]; ring
  have final := Nat.lt_of_mul_lt_mul_right isolate
  norm_num at final
  omega

/-- All consequences directly for the global 257 balance and any proposed
first source over X. The companion is reconstructed by uniqueness. -/
theorem residual_system {a e i j : ℕ} {P X : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257) (support : fixed⊆P) (sub : X⊆P)
    (global : (2^a+1)*(257^e+1)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (source : (2^a+1)*(∏p∈X,(p+1))=2^i*257^j*(∏p∈X,p)) :
    let R := P\fixed
    let U := X\fixed
    (2^a+1)*(257^e+1)*2^18*(∏p∈R,(p+1)) = 2^(a+1)*257^e*131347*(∏p∈R,p) ∧
      (∃ w∈coefficients,
        (2^a+1)*2^w.1*(∏p∈U,(p+1))=2^i*257^j*w.2*(∏p∈U,p)) ∧
      (∑p∈X,(p+1).factorization 257)=(∑p∈U,(p+1).factorization 257) ∧
      (∀ r∈R,477≤r) := by
  have blocks := (global_bands pr global support sub source).1
  have initial : (∏p∈P,(p+1)) < 2*(∏p∈P,p) := by
    apply below_two (U:=2^a) (V:=257^e)
    rw [pow_succ] at global
    convert global using 1
    ring
  exact ⟨global_residual support global,source_residual source blocks,same_valuation X,
    fun _ hr => lower_of_mass support initial hr⟩

end OMA.Weight257Residual

namespace OMA.Weight257AfterSix
open Finset OMA.Weight257Bands
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)

private def witnesses : List ℕ := [11,17,61,131,137,271]
private theorem small_table : ∀n : Fin 607, 477≤n.val → n.val.Prime →
    ¬3∣n.val+1 → ¬5∣n.val+1 → ¬7∣n.val+1 →
    ∃ c∈witnesses, c∣n.val+1 := by decide +kernel

private theorem admissible : ∀ c∈witnesses,
    c.Prime ∧ c≠2 ∧ c∉({257}:Finset ℕ) ∧ c∉fixed ∧ c<477 := by decide +kernel

/-- Once 3,5,7,19,31,223 have been removed, the next prime is at least
607. The three consumed ordinary factors cannot be used a second time. -/
theorem residual_primes {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257) (core : fixed⊆P)
    (bal : (2^a+1)*(257^e+1)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (floor : ∀r∈P\fixed,477≤r) :
    ∀r∈P\fixed,607≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1 := by
  have hK : ∀c : ℕ, c.Prime → c∣257^e → c∈({257}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨child,_,unique,_⟩ := facts (fun p hp => ⟨(pr p hp).1,(pr p hp).2.1⟩) hK bal
  intro r hr
  obtain ⟨rp,rf⟩ := mem_sdiff.mp hr
  have used (c s : ℕ) (cp : c.Prime) (c2 : c≠2) (cz : c∉({257}:Finset ℕ))
      (sf : s∈fixed) (cs : c∣s+1) : ¬c∣r+1 := by
    intro dv
    have eq := unique c cp c2 cz r rp s (core sf) dv cs
    exact rf (eq ▸ sf)
  have no3 := used 3 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have no5 := used 5 19 (by decide) (by decide) (by decide) (by decide) (by decide)
  have no7 := used 7 223 (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨?_,(pr r rp).1,no3,no5,no7⟩
  by_contra! small
  obtain ⟨c,yes,dv⟩ := small_table ⟨r,small⟩ (floor r hr) (pr r rp).1 no3 no5 no7
  obtain ⟨cp,c2,cz,out,below⟩ := admissible c yes
  exact (Nat.not_le_of_lt below) (floor c (mem_sdiff.mpr ⟨child c cp c2 cz r rp dv,out⟩))

end OMA.Weight257AfterSix

namespace OMA.Weight257Normal
open Finset Weight257Bands

/-- Only the large-index support assertion is needed from the prime-path bounds. -/
def SixLarge : Prop := ∀ (a e : ℕ) (P : Finset ℕ), 128≤a → 128≤e →
  (∀p∈P,p.Prime ∧ p≠2 ∧ p≠257) → 5∈P →
  (2^a+1)*(257^e+1)*(∏p∈P,(p+1)) = 2^(a+1)*257^e*(∏p∈P,p) → fixed⊆P

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1 (unique_allocation source_unique)

def SevenLarge : Prop := ∀ (a e : ℕ) (P : Finset ℕ), 128≤a → 128≤e →
  (∀p∈P,p.Prime ∧ p≠2 ∧ p≠257) → 5∈P →
  (2^a+1)*(257^e+1)*(∏p∈P,(p+1)) = 2^(a+1)*257^e*(∏p∈P,p) →
  (607∈P ∧ 991∉P) ∨ (607∉P ∧ 991∈P)

private theorem mem607 (S : Finset ℕ) : 607∈S\fixed ↔ 607∈S :=
  ⟨fun h => (mem_sdiff.mp h).1, fun h => mem_sdiff.mpr ⟨h,by decide⟩⟩

private theorem mem991 (S : Finset ℕ) : 991∈S\fixed ↔ 991∈S :=
  ⟨fun h => (mem_sdiff.mp h).1, fun h => mem_sdiff.mpr ⟨h,by decide⟩⟩

def NoSmall : Prop := ∀ (a e i j i' j' : ℕ) (X Y : Finset ℕ),
  Weight257SmallCases.Sources a e i j i' j' X Y → (∀p∈X∪Y,p.Prime ∧ p≠2) → 257∉X∪Y →
  32≤a → 32≤e → (607∈X∪Y ∨ 991∈X∪Y) →
  (2^a+1)*(1+257^e)*(∏p∈X∪Y,(p+1))=2^(a+1)*257^e*(∏p∈X∪Y,p) → j<178 → False

private theorem global_lower (none : NoSmall) {a e i j : ℕ} {P X : Finset ℕ}
    (prime : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (global : (2^a+1)*(257^e+1)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (support : fixed⊆P) (hx : X⊆P)
    (bx : (2^a+1)*(∏p∈X,(p+1))=2^i*257^j*(∏p∈X,p))
    (extra : 607∈P ∨ 991∈P) (ha : 32≤a) (he : 32≤e) : 178≤j := by
  classical
  by_contra! lt
  obtain ⟨Z,hz,i0,j0,i1,j1,bz,by',hi,hj,_⟩ := unique_allocation prime global
  obtain ⟨ex,ei,ej⟩ := source_unique (fun p hp => prime p (hx hp)) (fun p hp => prime p (hz hp)) bx bz
  subst Z
  subst i0
  subst j0
  have union := Finset.union_sdiff_of_subset hx
  have s : Weight257SmallCases.Sources a e i j i1 j1 X (P\X) :=
    ⟨fun p hp => (prime p (hx hp)).1,fun p hp => (prime p (mem_sdiff.mp hp).1).1,
      disjoint_left.mpr (fun _ h k => (mem_sdiff.mp k).2 h),
      by rwa [union],bx,by',hi,hj⟩
  apply none a e i j i1 j1 X (P\X) s _ _ ha he _ _ lt
  · rw [union]
    exact fun p hp => ⟨(prime p hp).1,(prime p hp).2.1⟩
  · rw [union]
    exact fun h => (prime 257 h).2.2 rfl
  · rwa [union]
  · rw [union]
    simpa only [Nat.add_comm (257^e) 1] using global

theorem certifiedSix : SixLarge := by
  intro a e P ha he pr five balance
  exact Weight257Strong.forced_support (a:=a) (e:=e) (P:=P) (fun p hp => ⟨(pr p hp).1,(pr p hp).2.1⟩)
    (fun h => (pr 257 h).2.2 rfl) five (by omega) (by omega)
    (by simpa only [Nat.add_comm (257^e) 1] using balance)

theorem certifiedSeven : SevenLarge := by
  intro a e P ha he pr five balance
  exact Weight257Strong.one_of_607_991 (a:=a) (e:=e) (P:=P) (fun p hp => ⟨(pr p hp).1,(pr p hp).2.1⟩)
    (fun h => (pr 257 h).2.2 rfl) five (by omega) (by omega)
    (by simpa only [Nat.add_comm (257^e) 1] using balance)

theorem certifiedNoSmall : NoSmall := by
  intro a e i j i' j' X Y s pr no ha he extra full short
  have value := (Weight257SmallCases.only_44 s short extra).1
  subst j
  exact Weight257No44.no_44 s pr no ha he extra full

theorem actual_normalization :
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) →
    padicValNat 2 n % 16=8 → Even (n.factorization 257) → 5∣n →
    let a := padicValNat 2 n
    let e := n.factorization 257
    let P := (n.primeFactors.erase 2).filter (fun p => ¬p∈({257}:Finset ℕ))
    ∀ X ⊆ P, ∀ i j : ℕ,
    (2^a+1)*(∏ p∈X,(p+1)) = 2^i*257^j*(∏ p∈X,p) →
    let F : Finset ℕ := {3,5,7,19,31,223}
    let R := P \ F
    let U := X \ F
    j=1 ∨ 488≤a ∧ ¬257∣a ∧ (∀ s : ℕ, s.Prime → s ∣ a/8 → 61 ≤ s) ∧ 0<e ∧ 1024∣e ∧ 8*j≤a ∧ e=1+∑ r∈R,(r+1).factorization 257 ∧ 178≤j ∧
      ((607∈R ∧ 991∉R) ∨ (607∉R ∧ 991∈R)) ∧
      (∀ r∈R, 607≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1) ∧
      j=1+∑ r∈U,(r+1).factorization 257 ∧
      (2^a+1)*(257^e+1)*2^18*(∏ r∈R,(r+1)) = 2^(a+1)*257^e*131347*(∏ r∈R,r) ∧
      ∃ u v : ℕ, (u,v)∈([(0,1),(5,19),(8,223),(5,31),(13,19*223),
        (10,19*31),(13,223*31),(18,131347)] : List (ℕ×ℕ)) ∧
        (2^a+1)*2^u*(∏ r∈U,(r+1)) = 2^i*257^j*v*(∏ r∈U,r) := by
  intro n h hu ha even five
  dsimp only
  intro X sub i j eq
  obtain ⟨pr,m5,ep,bal⟩ := Weight257.original_balance h hu five
  obtain ⟨div,notdiv,_,_,allWeights,assigned⟩ := Weight257.actual_profile h hu ha even five
  obtain ⟨_,lim,weight⟩ := assigned X sub i j eq
  obtain ⟨rough,small|large⟩ := Weight257LowStrong.actual_low_indices h hu ha five
  · left
    rw [small] at eq
    exact (Weight257Transfer.at_eight i (fun p hp => pr p (sub hp)) eq).2.2
  right
  have el : 128≤n.factorization 257 := by omega
  have support := certifiedSix _ _ _ (by omega) el pr m5 bal
  have more := certifiedSeven _ _ _ (by omega) el pr m5 bal
  have extra := more.elim (fun left => Or.inl left.1) (fun right => Or.inr right.2)
  have weights := global_lower certifiedNoSmall pr bal support sub eq extra (by omega) (by omega)
  obtain ⟨glob,⟨w,mw,ws⟩,cost,floor⟩ := Weight257Residual.residual_system pr support sub bal eq
  refine ⟨large,notdiv,rough,ep,div,lim,?_,weights,?_,Weight257AfterSix.residual_primes pr support bal floor,?_,glob,w.1,w.2,?_,ws⟩
  · exact allWeights.trans (congrArg (fun k : ℕ => 1+k)
      (Weight257Residual.same_valuation ((n.primeFactors.erase 2).filter (fun p => ¬p∈({257}:Finset ℕ)))))
  · rcases more with left|right
    · exact Or.inl ⟨(mem607 _).mpr left.1,fun h => left.2 ((mem991 _).mp h)⟩
    · exact Or.inr ⟨fun h => right.1 ((mem607 _).mp h),(mem991 _).mpr right.2⟩
  · rwa [cost] at weight
  · simpa only [Weight257Residual.coefficients,Finset.mem_insert,Finset.mem_singleton,List.mem_cons,List.not_mem_nil,or_false] using mw

end OMA.Weight257Normal

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H1_R1.H1 := OMA.Weight257Normal.actual_normalization
