import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R2_H3_R1

/-!
For the level-ten case of the repeated prime 257, the odd part F of
257^1024+1 forces simple primes outside both initial components of the
unitary divisor sum. Let U collect their contributions from the q+1 terms
for q dividing F, after removing 2 and all powers of 257.

A Fermat witness proves F composite. For each q, division of 1024 by j
in q+1=2*u*257^j bounds the exponent j whenever u is small. The resulting
congruence test proves u >= 65537 and q < u^25. Multiplying over the
squarefree F gives U > 10^98. The product of the simple primes outside
both components is divisible by U. They therefore include at least eight
distinct primes, or, when there are at most seven, one larger than 10^14.

The unitary balance and unique-source lemmas come from the imported chain.
The binary modular-power argument follows the earlier 1783-branch reduction.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R2_H3_R1_H1_R1

/-- The off-component primes include at least eight distinct primes. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) →
    n.factorization 257 % 2048=1024 → padicValNat 2 n % 16=8 →
    ∀ F : ℕ, F = (257^1024+1)/2 →
    let w := fun q : ℕ => ordCompl[257] ((q+1)/2)
    let U := ∏ q∈F.primeFactors, w q
    let T := n.primeFactors.filter (fun p => p ≠ 2 ∧ p ≠ 257 ∧
      ¬p ∣ 2^n.factorization 2+1 ∧ ¬p ∣ 1+257^n.factorization 257)
    Squarefree F →
    (∃ q∈F.primeFactors, ∃ r∈F.primeFactors, q≠r) →
    F*U ∣ n → (∀ q∈F.primeFactors, 65537≤w q ∧ q < (w q)^25) →
    10^98 < U → U ∣ ∏p∈T,p →
    8 ≤ T.card → padicValNat 2 n ≤ A

/-- With at most seven off-component primes, at least one exceeds 10^14. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) →
    n.factorization 257 % 2048=1024 → padicValNat 2 n % 16=8 →
    ∀ F : ℕ, F = (257^1024+1)/2 →
    let w := fun q : ℕ => ordCompl[257] ((q+1)/2)
    let U := ∏ q∈F.primeFactors, w q
    let T := n.primeFactors.filter (fun p => p ≠ 2 ∧ p ≠ 257 ∧
      ¬p ∣ 2^n.factorization 2+1 ∧ ¬p ∣ 1+257^n.factorization 257)
    Squarefree F →
    (∃ q∈F.primeFactors, ∃ r∈F.primeFactors, q≠r) →
    F*U ∣ n → (∀ q∈F.primeFactors, 65537≤w q ∧ q < (w q)^25) →
    10^98 < U → U ∣ ∏p∈T,p →
    T.card ≤ 7 → (∃ p∈T, 10^14<p) → padicValNat 2 n ≤ A

/-- A divisor immediately below a multiple of a base power also divides a
much smaller expression obtained by Euclidean division of the exponent. -/
theorem descent {b c e j q : ℕ} (shape : q + 1 = c * b ^ j)
    (seed : q ∣ b ^ e + 1) : q ∣ b ^ (e % j) + c ^ (e / j) := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  have a : (b : ZMod q) ^ e + 1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr seed
  have k : (c : ZMod q) * (b : ZMod q) ^ j = 1 := by
    have eq := congrArg (fun z : ℕ => (z : ZMod q)) shape.symm
    simpa using eq
  have power : (c : ZMod q) ^ (e / j) * (b : ZMod q)^e = (b : ZMod q) ^ (e % j) := by
    conv_lhs => enter [2,2]; rw [← Nat.mod_add_div e j]
    rw [pow_add, pow_mul, mul_left_comm, ← mul_pow, k, one_pow, mul_one]
  have both := congrArg (fun z : ZMod q => (c : ZMod q) ^ (e / j) * z) a
  rw [mul_add, power, mul_one, mul_zero] at both
  simpa using both

theorem size {b c e j q : ℕ} (hb : 1 < b) (hc : 2 ≤ c) (hj : 0 < j)
    (shape : q + 1 = c * b ^ j) (seed : q ∣ b ^ e + 1) :
    b ^ j ≤ c ^ (e / j) := by
  have d := descent shape seed
  have pos : 0 < b^(e%j) + c^(e/j) := by positivity
  have lower := Nat.le_of_dvd pos d
  have rem := Nat.pow_lt_pow_right hb (Nat.mod_lt e hj)
  have twice := Nat.mul_le_mul_right (b^j) hc
  omega

private theorem powerResidue (j : ℕ) : 257^j ≡ 1 [MOD 256] := by
  simpa using (show 257 ≡ 1 [MOD 256] from by decide).pow j

set_option maxHeartbeats 2400000 in
private theorem finiteWeight : ∀ j : Fin 47, ∀ l : Fin 256,
    ¬ (2*(256*l.val+1)*257^j.val-1) ∣ 257^1024+1 ∨ (l.val=0 ∧ j.val=0) := by decide +kernel

theorem successorWeight {q j u : ℕ} (hp : q.Prime) (ho : q ≠ 2) (seed : q ∣ 257^1024+1)
    (shape : q+1=2*u*257^j) : 65537 ≤ u := by
  by_contra! small
  obtain ⟨k,hk⟩ := Nat.pow_pow_add_primeFactors_one_lt (a:=257) (n:=10) hp ho seed
  have qm : q % 512 = 1 := by norm_num at hk; omega
  have res : 2*u ≡ 2 [MOD 512] := by
    have half : 257^(j) ≡ 1 [MOD 256] := powerResidue j
    have h : u*257^j ≡ u [MOD 256] := by simpa using half.mul_left u
    have h' := h.mul_left' 2
    change 2*(u*257^j) % (2*256) = (2*u)%(2*256) at h'
    change 2*u % 512=2
    rw [← Nat.mul_assoc, ← shape, Nat.add_mod] at h'
    simpa [qm] using h'.symm
  change 2*u%512=2 at res
  have form : u=256*(u/256)+1 := by omega
  have lower : 0 < u := by omega
  have smallJ : j < 47 := by
    by_contra! large
    have val := size (by decide : 1<257) (by omega : 2 ≤ 2*u) (by omega : 0<j) shape seed
    have p := Nat.pow_le_pow_right (by decide : 0<257) large
    have div : 1024/j ≤ 21 := Nat.div_le_div_left large (by decide : 0<47)
    have t := Nat.pow_le_pow_right (by omega : 0<2*u) div
    have upper := Nat.pow_le_pow_left (by omega : 2*u≤131072) 21
    have bad : (131072:ℕ)^21 < 257^47 := by decide
    omega
  have smallL : u/256<256 := by omega
  have eq : q=2*(256*(u/256)+1)*257^j-1 := by rw [← form]; omega
  rcases finiteWeight ⟨j,smallJ⟩ ⟨u/256,smallL⟩ with no|both
  · exact no (eq ▸ seed)
  · change u/256=0 ∧ j=0 at both
    rw [both.2] at shape
    simp at shape
    have := hp.one_lt
    omega

/-- Binary powering argument adapted from the merged 1783-branch reduction. -/
private theorem zmod_pow_foldl {m b : ℕ} (bits : List Bool) (acc e : ℕ)
    (h : (b : ZMod m) ^ e = (acc : ZMod m)) :
    (b : ZMod m) ^ (bits.foldl (fun x bit => if bit then 2 * x + 1 else 2 * x) e) =
      (bits.foldl (fun x bit => if bit then (x * x % m) * (b % m) % m else x * x % m) acc : ℕ) := by
  induction bits generalizing acc e with
  | nil => exact h
  | cons bit bits ih =>
    cases bit
    · simp only [List.foldl_cons, Bool.false_eq_true, ↓reduceIte]
      apply ih
      rw [two_mul, pow_add, h]
      simp only [ZMod.natCast_mod, Nat.cast_mul]
    · simp only [List.foldl_cons, ↓reduceIte]
      apply ih
      rw [show 2 * e + 1 = e + e + 1 by omega, pow_succ, pow_add, h]
      simp only [ZMod.natCast_mod, Nat.cast_mul]


set_option maxRecDepth 60000 in
set_option maxHeartbeats 1600000 in
theorem compositeFixed : ¬ Nat.Prime ((257^1024+1)/2) := by
  let M : ℕ := (257^1024+1)/2
  change ¬ M.Prime
  let bits := List.ofFn (fun i : Fin 8200 => (M-1).testBit (8199-i.val))
  have fold := zmod_pow_foldl (m:=M) (b:=2) bits 1 0 (by simp)
  have ee : bits.foldl (fun x bit => if bit then 2*x+1 else 2*x) 0 = M-1 := by decide +kernel
  rw [ee] at fold
  have cert : bits.foldl (fun x bit => if bit then (x*x%M)*(2%M)%M else x*x%M) 1 % M ≠ 1%M := by decide +kernel
  intro prime
  haveI : Fact M.Prime := ⟨prime⟩
  have cop : (2 : ZMod M) ≠ 0 := by
    change ((2 : ℕ) : ZMod M) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    decide +kernel
  have theoremF := ZMod.pow_card_sub_one_eq_one cop
  apply cert
  apply (ZMod.natCast_eq_natCast_iff' _ 1 M).mp
  simpa using fold.symm.trans theoremF

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts S_sq prime_dvd_prime_pow kernel_balance_one one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

theorem weightPower {q j u : ℕ} (hp : q.Prime) (ho : q ≠ 2) (seed : q ∣ 257^1024+1)
    (shape : q+1=2*u*257^j) : q < u^25 := by
  have minU := successorWeight hp ho seed shape
  by_cases low : j≤45
  · have small := Nat.pow_le_pow_right (by decide : 0<257) low
    have large := Nat.pow_le_pow_left minU 24
    have cmp : 2*257^45 ≤ 65537^24 := by decide
    have fac : 2*257^j ≤ u^24 := by omega
    have prod := Nat.mul_le_mul_right u fac
    rw [pow_succ u 24]
    rw [show 2*u*257^j=(2*257^j)*u by ring] at shape
    omega
  · have div : 1024 / j ≤ 22 := Nat.div_le_div_left (by omega : 46 ≤ j) (by decide : 0<46)
    have val := size (by decide : 1<257) (by omega : 2≤2*u) (by omega : 0<j) shape seed
    have exp := Nat.pow_le_pow_right (by omega : 0<2*u) div
    have bound := Nat.mul_le_mul_left (2*u) (val.trans exp)
    have rearr : 2*u*(2*u)^22 = (2*u)^23 := by ring
    rw [rearr, mul_pow] at bound
    have big : 2^23 ≤ u^2 := (by decide : 2^23≤65537^2).trans (Nat.pow_le_pow_left minU 2)
    have more := Nat.mul_le_mul_right (u^23) big
    rw [← pow_add] at more
    change 2^23*u^23 ≤ u^25 at more
    exact (Nat.lt_succ_self q).trans_le (shape.le.trans (bound.trans more))

theorem twoFactors {m : ℕ} (hm : 1 < m) (hc : ¬ m.Prime) (hs : Squarefree m) :
    ∃ q ∈ m.primeFactors, ∃ r ∈ m.primeFactors, q ≠ r := by
  classical
  obtain ⟨q,pq,dq⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  have qin := Nat.mem_primeFactors.mpr ⟨pq,dq,by omega⟩
  by_contra! one
  have seteq : m.primeFactors={q} := by
    ext p
    constructor
    · intro h
      exact Finset.mem_singleton.mpr (one p h q qin)
    · intro h
      simpa [Finset.mem_singleton.mp h] using qin
  have eq := Nat.prod_primeFactors_of_squarefree hs
  rw [seteq,Finset.prod_singleton] at eq
  exact hc (eq ▸ pq)

theorem fixedData {n F : ℕ} (hF : F=(257^1024+1)/2) (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (residue : n.factorization 257 % 2048=1024) :
    let w := fun q : ℕ => ordCompl[257] ((q+1)/2)
    Squarefree F ∧ (∃ q∈F.primeFactors, ∃ r∈F.primeFactors, q≠r) ∧
    F ≤ (∏ q∈F.primeFactors, w q)^25 ∧
    F * (∏ q∈F.primeFactors,w q) ∣ n ∧
    (∀ q∈F.primeFactors, 65537 ≤ w q ∧ q < (w q)^25) ∧
    (let T := n.primeFactors.filter (fun p => p≠2 ∧ p≠257 ∧ ¬p∣2^n.factorization 2+1 ∧ ¬p∣1+257^n.factorization 257)
     (∏ q∈F.primeFactors,w q) ∣ ∏p∈T,p) := by
  classical
  dsimp only
  let w := fun q : ℕ => ordCompl[257] ((q+1)/2)
  let P := (n.primeFactors.erase 2).filter (fun r => r∉({257}:Finset ℕ))
  have fgt : 1<F := by rw [hF]; decide +kernel
  have f2 : ¬ 2 ∣ F := by rw [hF]; decide +kernel
  have fz : ¬ 257 ∣ F := by rw [hF]; decide +kernel
  have twice : F*2=257^1024+1 := by rw [hF]; decide +kernel
  have seed : F ∣ 1+257^n.factorization 257 := by
    have d : F∣1+257^1024 := ⟨2, by simpa [Nat.add_comm] using twice.symm⟩
    exact d.trans (one_add_pow_dvd_of_odd_mul residue)
  obtain ⟨hz,hs⟩ := simple_of_unique_repeated perfect.2.ne' repeated
  have inp := Nat.mem_primeFactors.mpr ⟨(by norm_num : Nat.Prime 257),hz,perfect.2.ne'⟩
  obtain ⟨pr,bal⟩ := kernel_balance_one perfect inp (by decide) hs
  change ∀ p∈P, p.Prime ∧ p≠2 at pr
  change (2^n.factorization 2+1)*(1+257^n.factorization 257)*(∏ p∈P,(p+1)) =
    2^(n.factorization 2+1)*257^n.factorization 257*∏ p∈P,p at bal
  have hk := prime_dvd_prime_pow (e:=n.factorization 257) (by norm_num : Nat.Prime 257)
  obtain ⟨follow,_,_,notB,_,_,root,notE⟩ := facts pr hk bal
  have sf : Squarefree F := by
    refine Nat.squarefree_iff_prime_squarefree.mpr fun p pp d => ?_
    have pf : p ∣ F := (dvd_mul_right p p).trans d
    have po : p ≠ 2 := fun en => f2 (en ▸ pf)
    have pn : p ∉ ({257}:Finset ℕ) := (fun en => fz (Finset.mem_singleton.mp en ▸ pf))
    exact S_sq pr hk bal pp po pn (((d.trans seed).mul_left _).mul_right _)
  have sub : F.primeFactors ⊆ P := by
    intro q hq
    obtain ⟨qp,qf,_⟩ := Nat.mem_primeFactors.mp hq
    exact root q qp (fun en => f2 (en ▸ qf)) (fun en => fz (Finset.mem_singleton.mp en ▸ qf)) (qf.trans seed)
  have canonical (q : ℕ) (hq : q∈F.primeFactors) :
      q+1=2*w q*257^(((q+1)/2).factorization 257) := by
    have prq := (pr q (sub hq)).1
    have odd := (pr q (sub hq)).2
    have fd : F ∣ 257^1024+1 := ⟨2,twice.symm⟩
    obtain ⟨k,hkq⟩ := Nat.pow_pow_add_primeFactors_one_lt (a:=257) (n:=10) prq odd ((Nat.dvd_of_mem_primeFactors hq).trans fd)
    have fac := Nat.ordProj_mul_ordCompl_eq_self ((q+1)/2) 257
    change 257^(((q+1)/2).factorization 257)*w q=(q+1)/2 at fac
    have h : q+1=2*((q+1)/2) := by norm_num at hkq; omega
    calc
      q+1 = 2*((q+1)/2) := h
      _ = 2*w q*257^(((q+1)/2).factorization 257) := (congrArg (2*·) fac.symm).trans (by ring)
  have each : ∀ q∈F.primeFactors, 65537 ≤ w q ∧ q < (w q)^25 := by
    intro q h
    have odd := (pr q (sub h)).2
    have qp := (pr q (sub h)).1
    have fd : F ∣ 257^1024+1 := ⟨2,twice.symm⟩
    have qd := (Nat.dvd_of_mem_primeFactors h).trans fd
    exact ⟨successorWeight qp odd qd (canonical q h),weightPower qp odd qd (canonical q h)⟩
  have low : F ≤ (∏ q∈F.primeFactors,w q)^25 := by
    calc
      F = ∏ q∈F.primeFactors,q := (Nat.prod_primeFactors_of_squarefree sf).symm
      _ ≤ ∏ q∈F.primeFactors, (w q)^25 := Finset.prod_le_prod' (fun q h => (each q h).2.le)
      _ = _ := Finset.prod_pow _ _ _
  let U := ∏ q∈F.primeFactors, w q
  let sig := fun p : ℕ => 1+p^n.factorization p
  have memN : ∀ p∈P, p∈n.primeFactors := fun p h => Finset.mem_of_mem_erase (Finset.mem_filter.mp h).1
  have simple (q : ℕ) (h : q∈F.primeFactors) : n.factorization q = 1 :=
    hs q (memN q (sub h)) (pr q (sub h)).2 (fun hq => fz (hq ▸ Nat.dvd_of_mem_primeFactors h))
  have doubleSeed : 2*F ∣ sig 257 := by
    have eq : 2*F=1+257^1024 := by simpa [Nat.mul_comm,Nat.add_comm] using twice
    rw [eq]; exact one_add_pow_dvd_of_odd_mul residue
  have dd : U ∣ ∏q∈F.primeFactors, sig q := by
    apply Finset.prod_dvd_prod_of_dvd
    intro q h
    change w q ∣ 1 + q^n.factorization q
    rw [simple q h,pow_one,Nat.add_comm]
    exact ⟨2*257^(((q+1)/2).factorization 257), (canonical q h).trans (by ring)⟩
  have subset : insert 257 F.primeFactors ⊆ n.primeFactors :=
    Finset.insert_subset inp (fun _ h => memN _ (sub h))
  have znot : 257∉F.primeFactors := fun hn => fz (Nat.dvd_of_mem_primeFactors hn)
  have divN : F*U ∣ n := by
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2)
    rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul perfect, ← mul_assoc]
    change 2*F*U ∣ ∏ p∈n.primeFactors,sig p
    have all := Finset.prod_dvd_prod_of_subset _ _ sig subset
    rw [Finset.prod_insert znot] at all
    exact (Nat.mul_dvd_mul doubleSeed dd).trans all
  let T := n.primeFactors.filter (fun p => p≠2 ∧ p≠257 ∧ ¬p∣2^n.factorization 2+1 ∧ ¬p∣1+257^n.factorization 257)
  have newPrime (r : ℕ) (rp : r.Prime) (div : r∣U) : r∈T := by
    obtain ⟨q,qf,rwq⟩ := (rp.prime.dvd_finsetProd_iff w).mp div
    have qp := (pr q (sub qf)).1
    have qo := (pr q (sub qf)).2
    have fd : F∣257^1024+1 := ⟨2,twice.symm⟩
    obtain ⟨k,ke⟩ := Nat.pow_pow_add_primeFactors_one_lt (a:=257) (n:=10) qp qo ((Nat.dvd_of_mem_primeFactors qf).trans fd)
    norm_num at ke
    have half : w q ∣ (q+1)/2 := Nat.ordCompl_dvd _ _
    have hro : r≠2 := by
      intro eq
      have ev := eq ▸ rwq.trans half
      omega
    have hrz : r≠257 := by
      intro e; subst r
      exact Nat.not_dvd_ordCompl (n:=(q+1)/2) (p:=257) (by norm_num) (by omega) rwq
    have hnz : r∉({257}:Finset ℕ) := by simpa using hrz
    have d : r∣q+1 := rwq.trans ⟨2*257^(((q+1)/2).factorization 257), (canonical q qf).trans (by ring)⟩
    have mem := follow r rp hro hnz q (sub qf) d
    exact Finset.mem_filter.mpr ⟨memN r mem,hro,hrz,
      fun db => notB r rp hro hnz db q (sub qf) d,
      fun de => notE r rp hro hnz de q (sub qf) d⟩
  have udiv : U∣n := (dvd_mul_left U F).trans divN
  have usf : Squarefree U := by
    refine Nat.squarefree_iff_prime_squarefree.mpr fun r rp ds => ?_
    have rt := Finset.mem_filter.mp (newPrime r rp ((dvd_mul_right r r).trans ds))
    have rs : r^2∣n := by simpa [pow_two] using ds.trans udiv
    exact rt.2.2.1 ((repeated r).mp ⟨rp,rt.2.1,rs⟩)
  have subT : U.primeFactors ⊆ T := fun r hr => newPrime r (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr)
  have all : U∣∏p∈T,p := by
    calc U = ∏p∈U.primeFactors,p := (Nat.prod_primeFactors_of_squarefree usf).symm
         _ ∣ ∏p∈T,p := Finset.prod_dvd_prod_of_subset _ _ (fun p => p) subT
  exact ⟨sf,twoFactors fgt (hF ▸ compositeFixed) sf,low,divN,each,all⟩

private theorem population {F U : ℕ} {T : Finset ℕ}
    (f : (10^98)^25 < F) (size : F ≤ U^25) (d : U ∣ ∏p∈T,p)
    (pos : 0 < ∏p∈T,p) :
    10^98<U ∧ (8≤T.card ∨ (T.card≤7 ∧ ∃ p∈T, 10^14<p)) := by
  have big : 10^98 < U := by
    by_contra! small
    exact (not_lt_of_ge (Nat.pow_le_pow_left small 25)) (f.trans_le size)
  refine ⟨big,?_⟩
  by_cases many : 8≤T.card
  · exact Or.inl many
  · refine Or.inr ⟨by omega,?_⟩
    by_contra! tooSmall
    have box := Finset.prod_le_pow_card T (fun p : ℕ => p) (10^14) tooSmall
    have cap := Nat.pow_le_pow_right (by decide : 0<10^14) (by omega : T.card≤7)
    have ex : (10^14:ℕ)^7=10^98 := by decide
    exact (not_lt_of_ge ((Nat.le_of_dvd pos d).trans (box.trans (cap.trans_eq ex)))) big

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R2_H3_R1.H1 := by
  rintro ⟨A,ha⟩ ⟨B,hb⟩
  refine ⟨max A B,?_⟩
  intro n hn hr he hm
  obtain ⟨F,hF⟩ : ∃ F : ℕ, F=(257^1024+1)/2 := ⟨_,rfl⟩
  let w := fun q : ℕ => ordCompl[257] ((q+1)/2)
  let U := ∏ q∈F.primeFactors,w q
  let T := n.primeFactors.filter (fun p => p ≠ 2 ∧ p ≠ 257 ∧
    ¬p ∣ 2^n.factorization 2+1 ∧ ¬p ∣ 1+257^n.factorization 257)
  obtain ⟨sf,two,lower,div,each,rest⟩ := fixedData hF hn hr he
  have pos : 0<∏p∈T,p := Finset.prod_pos (fun p h =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1).pos)
  have sz : (10^98)^25<F := by rw [hF]; decide +kernel
  obtain ⟨big,cases⟩ := population (U:=U) (T:=T) sz lower rest pos
  have left := ha n hn hr he hm F hF
  have right := hb n hn hr he hm F hF
  rcases cases with many | ⟨few,large⟩
  · exact (left sf two div each big rest many).trans (le_max_left _ _)
  · exact (right sf two div each big rest few large).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R2_H3_R1_H1_R1
