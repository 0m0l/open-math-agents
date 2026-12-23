import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R1_H1_R3

/-!
# Two kinds of Mersenne leaves in a unary seed tree

A node equal to one modulo five has valuation one modulo four and transmits its
residue modulo five to its child. A node equal to two modulo five has valuation
three modulo four and its odd part is one modulo five. A root has valuation one.
Consequently every vertex after the first child lies in the persistent class.
A Mersenne leaf with exponent three modulo four must be the first child. Its
root is the explicit prime 2^(e+1)-3 and the seed exponent is two modulo four.

The first hypothesis counts distinct reachable Mersenne leaves with exponent
one modulo four. The second counts explicit prime pairs and has no reachability
condition. The proof uses the upstream uniqueness of the root over each leaf.

Credit: @j-k01. Uses @npnelson's seed-tree counting and seed-residue lemmas
from #46665, @Rexarrior's unitary-sum factorization from #41943,
@parker-spec's parent reduction, and @goncalomsdias's observation
that distinct seed roots have distinct terminal Mersenne primes.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R1_H1_R3_H2_R1

open Finset
open scoped Classical

namespace Chain
/-- A factor 5 in a shift would put the prime 5 on the path, contrary to its
    required residue modulo 3. -/
theorem no_five_shift {S : Finset ℕ} {r p : ℕ}
    (data : ∀ t ∈ S, (Relation.ReflTransGen (fun x y : ℕ => y ∈ S ∧ y < x ∧ y ∣ 1+x)) r t → (t%3=1 ∧ Odd ((1+t).factorization 2) ∧
      (1+t=2^((1+t).factorization 2) * ∏ d ∈ (1+t).primeFactors.erase 2, d) ∧
      (∀ d ∈ (1+t).primeFactors.erase 2, d ∈ S ∧ d<t ∧ (1+t).factorization d=1)))
    (pm : p ∈ S) (path : (Relation.ReflTransGen (fun x y : ℕ => y ∈ S ∧ y < x ∧ y ∣ 1+x)) r p) : ¬ 5 ∣ 1+p := by
  intro divides
  have inFactors : 5 ∈ (1+p).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, divides, by omega⟩
  have inOdd : 5 ∈ (1+p).primeFactors.erase 2 := Finset.mem_erase.mpr ⟨by decide, inFactors⟩
  obtain ⟨mem, smaller, _⟩ := (data p pm path).2.2.2 5 inOdd
  have impossible := (data 5 mem (path.tail ⟨mem, smaller, divides⟩)).1
  norm_num at impossible

theorem odd_power_mod_five (e : ℕ) (odd : Odd e) :
    (e % 4 = 1 ∧ (2:ℕ)^e % 5 = 2) ∨ (e % 4 = 3 ∧ (2:ℕ)^e % 5 = 3) := by
  have cycle : (2:ℕ)^4 ≡ 1 [MOD 5] := by decide
  have chunk : ((2:ℕ)^4)^(e/4) ≡ 1 [MOD 5] := by simpa using cycle.pow (e/4)
  have value := (Nat.ModEq.refl (2^(e%4))).mul chunk
  rw [mul_one, ←pow_mul, ←pow_add, Nat.mod_add_div] at value
  change 2^e % 5 = 2^(e%4) % 5 at value
  obtain ⟨k, hk⟩ := odd
  rcases (show e%4=1 ∨ e%4=3 by omega) with h|h
  · exact Or.inl ⟨h, by simpa only [h, Nat.reducePow, Nat.reduceMod] using value⟩
  · exact Or.inr ⟨h, by simpa only [h, Nat.reducePow, Nat.reduceMod] using value⟩

theorem edge_phase {S : Finset ℕ} {r p q : ℕ}
    (prime : ∀ t ∈ S, t.Prime)
    (data : ∀ t ∈ S, (Relation.ReflTransGen (fun x y : ℕ => y ∈ S ∧ y < x ∧ y ∣ 1+x)) r t → (t%3=1 ∧ Odd ((1+t).factorization 2) ∧
      (1+t=2^((1+t).factorization 2) * ∏ d ∈ (1+t).primeFactors.erase 2, d) ∧
      (∀ d ∈ (1+t).primeFactors.erase 2, d ∈ S ∧ d<t ∧ (1+t).factorization d=1)))
    (unary : ∀ t ∈ S, (Relation.ReflTransGen (fun x y : ℕ => y ∈ S ∧ y < x ∧ y ∣ 1+x)) r t → ((1+t).primeFactors.erase 2).card ≤ 1)
    (pm : p ∈ S) (path : (Relation.ReflTransGen (fun x y : ℕ => y ∈ S ∧ y < x ∧ y ∣ 1+x)) r p) (mod5 : p%5=1)
    (qm : q ∈ S) (smaller : q<p) (divides : q ∣ 1+p) :
    (1+p).factorization 2 % 4 = 1 ∧ q%5=1 := by
  classical
  have nextPath := path.tail ⟨qm, smaller, divides⟩
  have q3 := (data q qm nextPath).1
  have q2 : q ≠ 2 := by omega
  let D := (1+p).primeFactors.erase 2
  have dmem : q ∈ D := Finset.mem_erase.mpr
    ⟨q2, Nat.mem_primeFactors.mpr ⟨prime q qm, divides, by omega⟩⟩
  have pos := Finset.card_pos.mpr ⟨q,dmem⟩
  have bound := unary p pm path
  change D.card ≤ 1 at bound
  obtain ⟨v, hd⟩ := Finset.card_eq_one.mp (show D.card=1 by omega)
  have same : q=v := Finset.mem_singleton.mp (hd ▸ dmem)
  subst v
  let e := (1+p).factorization 2
  have form : 1+p = 2^e * q := by
    have f : 1+p = 2^e * ∏ d ∈ D, d := (data p pm path).2.2.1
    simpa only [hd, Finset.prod_singleton] using f
  have mult : (1+p)%5 = ((2^e%5)*(q%5))%5 := by rw [form, Nat.mul_mod]
  have no5 := no_five_shift data qm nextPath
  rcases odd_power_mod_five e (data p pm path).2.1 with phase|phase
  · rw [phase.2] at mult
    refine ⟨phase.1, ?_⟩
    have h : q%5=0 ∨ q%5=1 ∨ q%5=2 ∨ q%5=3 ∨ q%5=4 := by omega
    rcases h with h|h|h|h|h <;> rw [h] at mult <;> omega
  · rw [phase.2] at mult
    have h : q%5=0 ∨ q%5=1 ∨ q%5=2 ∨ q%5=3 ∨ q%5=4 := by omega
    rcases h with h|h|h|h|h <;> rw [h] at mult <;> omega

theorem vertex_phase {S : Finset ℕ} {r p : ℕ}
    (prime : ∀ t ∈ S, t.Prime)
    (data : ∀ t ∈ S, (Relation.ReflTransGen (fun x y : ℕ => y ∈ S ∧ y < x ∧ y ∣ 1+x)) r t → (t%3=1 ∧ Odd ((1+t).factorization 2) ∧
      (1+t=2^((1+t).factorization 2) * ∏ d ∈ (1+t).primeFactors.erase 2, d) ∧
      (∀ d ∈ (1+t).primeFactors.erase 2, d ∈ S ∧ d<t ∧ (1+t).factorization d=1)))
    (unary : ∀ t ∈ S, (Relation.ReflTransGen (fun x y : ℕ => y ∈ S ∧ y < x ∧ y ∣ 1+x)) r t → ((1+t).primeFactors.erase 2).card ≤ 1)
    (pm : p ∈ S) (path : (Relation.ReflTransGen (fun x y : ℕ => y ∈ S ∧ y < x ∧ y ∣ 1+x)) r p) (mod5 : p%5=1) :
    (1+p).factorization 2 % 4 = 1 := by
  classical
  let D := (1+p).primeFactors.erase 2
  by_cases empty : D=∅
  · have form : 1+p = 2^((1+p).factorization 2) * ∏ d ∈ D, d := (data p pm path).2.2.1
    rw [empty, Finset.prod_empty, mul_one] at form
    rcases odd_power_mod_five _ (data p pm path).2.1 with phase|phase
    · exact phase.1
    · have power := phase.2
      rw [←form] at power
      omega
  · obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    obtain ⟨qm, smaller, _⟩ := (data p pm path).2.2.2 q hq
    have div := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hq)
    exact (edge_phase prime data unary pm path mod5 qm smaller div).1


theorem residues {S : Finset ℕ} {r p : ℕ}
    (prime : ∀ t ∈ S, t.Prime) (data : ∀ t ∈ S, (Relation.ReflTransGen (fun x y : ℕ => y ∈ S ∧ y < x ∧ y ∣ 1+x)) r t → (t%3=1 ∧ Odd ((1+t).factorization 2) ∧
      (1+t=2^((1+t).factorization 2) * ∏ d ∈ (1+t).primeFactors.erase 2, d) ∧
      (∀ d ∈ (1+t).primeFactors.erase 2, d ∈ S ∧ d<t ∧ (1+t).factorization d=1)))
    (pm : p ∈ S) (path : (Relation.ReflTransGen (fun x y : ℕ => y ∈ S ∧ y < x ∧ y ∣ 1+x)) r p) : p%5=1 ∨ p%5=2 ∨ p%5=3 := by
  have h3 := (data p pm path).1
  have noPrime : ¬5∣p := fun d => by
    have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) (prime p pm)).mp d
    omega
  have noShift := no_five_shift data pm path
  omega

theorem odd_product_eq {p q : ℕ} (qmem : q ∈ (1+p).primeFactors.erase 2)
    (unary : ((1+p).primeFactors.erase 2).card≤1) : (∏ d ∈ (1+p).primeFactors.erase 2, d) = q := by
  classical
  let D := (1+p).primeFactors.erase 2
  have positive : 0 < D.card := Finset.card_pos.mpr ⟨q,qmem⟩
  change D.card ≤ 1 at unary
  obtain ⟨v,h⟩ := Finset.card_eq_one.mp (show D.card=1 by omega)
  have same : q=v := Finset.mem_singleton.mp (h ▸ qmem)
  subst v
  change (∏ d ∈ D, d) = q
  rw [h, Finset.prod_singleton]

theorem two_phase {S : Finset ℕ} {r p : ℕ}
    (prime : ∀ t ∈ S, t.Prime) (data : ∀ t ∈ S, (Relation.ReflTransGen (fun x y : ℕ => y ∈ S ∧ y < x ∧ y ∣ 1+x)) r t → (t%3=1 ∧ Odd ((1+t).factorization 2) ∧
      (1+t=2^((1+t).factorization 2) * ∏ d ∈ (1+t).primeFactors.erase 2, d) ∧
      (∀ d ∈ (1+t).primeFactors.erase 2, d ∈ S ∧ d<t ∧ (1+t).factorization d=1)))
    (unary : ∀ t ∈ S, (Relation.ReflTransGen (fun x y : ℕ => y ∈ S ∧ y < x ∧ y ∣ 1+x)) r t → ((1+t).primeFactors.erase 2).card ≤ 1)
    (pm : p∈S) (path : (Relation.ReflTransGen (fun x y : ℕ => y ∈ S ∧ y < x ∧ y ∣ 1+x)) r p) (p2 : p%5=2) :
    (1+p).factorization 2 % 4 = 3 ∧ (∏ d ∈ (1+p).primeFactors.erase 2, d) % 5 = 1 := by
  classical
  let D := (1+p).primeFactors.erase 2
  have allowed : (∏ d ∈ (1+p).primeFactors.erase 2, d) % 5 = 1 ∨ (∏ d ∈ (1+p).primeFactors.erase 2, d) % 5 = 2 ∨ (∏ d ∈ (1+p).primeFactors.erase 2, d) % 5 = 3 := by
    by_cases empty : D=∅
    · change (∏ d ∈ D,d) % 5=1 ∨ _ ∨ _
      exact Or.inl (by rw [empty, Finset.prod_empty]; decide)
    · obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr empty
      obtain ⟨qm,smaller,_⟩ := (data p pm path).2.2.2 q hq
      have div := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hq)
      rw [odd_product_eq hq (unary p pm path)]
      exact residues prime data qm (path.tail ⟨qm,smaller,div⟩)
  let e := (1+p).factorization 2
  have form : 1+p = 2^e * (∏ d ∈ (1+p).primeFactors.erase 2, d) := (data p pm path).2.2.1
  have mult : (1+p)%5 = ((2^e%5)*((∏ d ∈ (1+p).primeFactors.erase 2, d)%5))%5 :=
    (congrArg (fun z : ℕ => z%5) form).trans (Nat.mul_mod _ _ _)
  rcases odd_power_mod_five e (data p pm path).2.1 with phase|phase
  · rw [phase.2] at mult
    rcases allowed with h|h|h <;> rw [h] at mult <;> omega
  · refine ⟨phase.1,?_⟩
    rw [phase.2] at mult
    rcases allowed with h|h|h <;> rw [h] at mult <;> omega

private theorem child_product {S : Finset ℕ} {r p q : ℕ}
    (prime : ∀ t ∈ S, t.Prime) (data : ∀ t ∈ S, (Relation.ReflTransGen (fun x y : ℕ => y ∈ S ∧ y < x ∧ y ∣ 1+x)) r t → (t%3=1 ∧ Odd ((1+t).factorization 2) ∧
      (1+t=2^((1+t).factorization 2) * ∏ d ∈ (1+t).primeFactors.erase 2, d) ∧
      (∀ d ∈ (1+t).primeFactors.erase 2, d ∈ S ∧ d<t ∧ (1+t).factorization d=1)))
    (unary : ∀ t ∈ S, (Relation.ReflTransGen (fun x y : ℕ => y ∈ S ∧ y < x ∧ y ∣ 1+x)) r t → ((1+t).primeFactors.erase 2).card ≤ 1)
    (pm : p ∈ S) (path : (Relation.ReflTransGen (fun x y : ℕ => y ∈ S ∧ y < x ∧ y ∣ 1+x)) r p) (qm : q ∈ S) (smaller : q < p)
    (divides : q ∣ 1+p) : (∏ d ∈ (1+p).primeFactors.erase 2, d) = q := by
  have q3 := (data q qm (path.tail ⟨qm,smaller,divides⟩)).1
  have q2 : q≠2 := by omega
  exact odd_product_eq (Finset.mem_erase.mpr
    ⟨q2,Nat.mem_primeFactors.mpr ⟨prime q qm,divides,by omega⟩⟩) (unary p pm path)

/-- Any path may start with an exceptional root and a single exceptional child.
    Every later vertex lies in the persistent class 1 modulo 5. -/
theorem orbit {S : Finset ℕ} {r : ℕ} (rm : r ∈ S) (first : (1+r).factorization 2=1)
    (prime : ∀ t ∈ S, t.Prime) (data : ∀ t ∈ S, (Relation.ReflTransGen (fun x y : ℕ => y ∈ S ∧ y < x ∧ y ∣ 1+x)) r t → (t%3=1 ∧ Odd ((1+t).factorization 2) ∧
      (1+t=2^((1+t).factorization 2) * ∏ d ∈ (1+t).primeFactors.erase 2, d) ∧
      (∀ d ∈ (1+t).primeFactors.erase 2, d ∈ S ∧ d<t ∧ (1+t).factorization d=1)))
    (unary : ∀ t ∈ S, (Relation.ReflTransGen (fun x y : ℕ => y ∈ S ∧ y < x ∧ y ∣ 1+x)) r t → ((1+t).primeFactors.erase 2).card ≤ 1)
    {t : ℕ} (path : (Relation.ReflTransGen (fun x y : ℕ => y ∈ S ∧ y < x ∧ y ∣ 1+x)) r t) :
    t∈S ∧ (t%5=1 ∨ t=r ∨ (t=(1+r)/2 ∧ t%5=2)) := by
  induction path with
  | refl => exact ⟨rm, Or.inr (Or.inl rfl)⟩
  | @tail p q before edge ih =>
    obtain ⟨qm, small, div⟩ := edge
    obtain ⟨pm, parentCase⟩ := ih
    refine ⟨qm,?_⟩
    rcases parentCase with p1|pRoot|⟨_,p2⟩
    · exact Or.inl (edge_phase prime data unary pm before p1 qm small div).2
    · subst p
      have child := child_product prime data unary rm before qm small div
      have form : 1+r = 2^((1+r).factorization 2) * (∏ d ∈ (1+r).primeFactors.erase 2, d) := (data r rm before).2.2.1
      rw [first,pow_one,child] at form
      have qr := residues prime data qm (before.tail ⟨qm,small,div⟩)
      have rr := residues prime data rm before
      rcases qr with q1|q2|q3
      · exact Or.inl q1
      · exact Or.inr (Or.inr ⟨by omega,q2⟩)
      · omega
    · have child := child_product prime data unary pm before qm small div
      have phase := (two_phase prime data unary pm before p2).2
      rw [child] at phase
      exact Or.inl phase

private theorem root_residue {r q : ℕ} (edge : 1+r=2*q)
    (q8 : 8∣1+q) (q5 : q%5=2) (r3 : r%3=1) : r%240=13 := by
  have r16 : r%16=13 := by omega
  have r5 : r%5=3 := by omega
  have table : ∀ t : Fin 240, t.val%16=13 → t.val%5=3 → t.val%3=1 → t.val=13 := by decide +kernel
  exact table ⟨r%240,Nat.mod_lt _ (by decide)⟩
    ((Nat.mod_mod_of_dvd r (by decide : 16∣240)).trans r16)
    ((Nat.mod_mod_of_dvd r (by decide : 5∣240)).trans r5)
    ((Nat.mod_mod_of_dvd r (by decide : 3∣240)).trans r3)

/-- A terminal Mersenne exponent outside 1 modulo 4 is possible only directly
    under the root. In that case the two primes have explicit forms. -/
theorem exceptional_leaf {S : Finset ℕ} {r q : ℕ} (rm : r ∈ S)
    (first : (1+r).factorization 2=1) (prime : ∀ t ∈ S,t.Prime)
    (data : ∀ t ∈ S, (Relation.ReflTransGen (fun x y : ℕ => y ∈ S ∧ y < x ∧ y ∣ 1+x)) r t → (t%3=1 ∧ Odd ((1+t).factorization 2) ∧
      (1+t=2^((1+t).factorization 2) * ∏ d ∈ (1+t).primeFactors.erase 2, d) ∧
      (∀ d ∈ (1+t).primeFactors.erase 2, d ∈ S ∧ d<t ∧ (1+t).factorization d=1)))
    (unary : ∀ t ∈ S, (Relation.ReflTransGen (fun x y : ℕ => y ∈ S ∧ y < x ∧ y ∣ 1+x)) r t → ((1+t).primeFactors.erase 2).card ≤ 1)
    (path : (Relation.ReflTransGen (fun x y : ℕ => y ∈ S ∧ y < x ∧ y ∣ 1+x)) r q) (leaf : ordCompl[2] (1+q)=1)
    (bad : (1+q).factorization 2 % 4 ≠ 1) :
    let e := (1+q).factorization 2
    e%4=3 ∧ r%240=13 ∧ q=2^e-1 ∧ r=2^(e+1)-3 := by
  let e := (1+q).factorization 2
  have power : 2^e=1+q := by
    simpa only [leaf,mul_one] using Nat.ordProj_mul_ordCompl_eq_self (1+q) 2
  obtain ⟨qm, cases⟩ := orbit rm first prime data unary path
  rcases cases with good|same|⟨direct,res⟩
  · exact (bad (vertex_phase prime data unary qm path good)).elim
  · subst q
    rw [first] at bad
    exact (bad (by decide)).elim
  · have phase := (two_phase prime data unary qm path res).1
    change e%4=3 at phase
    have three : 3≤e := by omega
    have div8 : 8 ∣ 1+q := power ▸ (pow_dvd_pow 2 three)
    have p3 := (data r rm Relation.ReflTransGen.refl).1
    have even : 2∣1+r :=
      Nat.dvd_of_factorization_pos (show (1+r).factorization 2≠0 by omega)
    have eq : 1+r=2*q := by omega
    change e%4=3 ∧ r%240=13 ∧ q=2^e-1 ∧ r=2^(e+1)-3
    refine ⟨phase,root_residue eq div8 res p3,?_,?_⟩
    · clear * - power
      omega
    · rw [pow_succ]
      clear * - power eq
      omega

private theorem combine_residues {n : ℕ} (h3 : n%3=1) (h5 : n%5=1) : n%15=1 := by
  have table : ∀ i : Fin 15, i.val%3=1 → i.val%5=1 → i.val=1 := by decide
  exact table ⟨n%15,Nat.mod_lt _ (by decide)⟩
    ((Nat.mod_mod_of_dvd n (by decide : 3∣15)).trans h3)
    ((Nat.mod_mod_of_dvd n (by decide : 5∣15)).trans h5)

theorem ordinary_residue {q : ℕ} (q3 : q%3=1)
    (odd : Odd ((1+q).factorization 2)) (leaf : ordCompl[2] (1+q)=1)
    (normal : (1+q).factorization 2%4=1) : q%15=1 := by
  have power : 2^((1+q).factorization 2)=1+q := by
    simpa only [leaf,mul_one] using Nat.ordProj_mul_ordCompl_eq_self (1+q) 2
  apply combine_residues q3
  rcases odd_power_mod_five _ odd with one|three
  · have value := one.2
    rw [power] at value
    clear * - value
    omega
  · have value := three.1
    clear * - normal value
    omega

theorem ordinary_suffix {S : Finset ℕ} {r : ℕ} (rm : r ∈ S) (first : (1+r).factorization 2=1)
    (prime : ∀ t ∈ S, t.Prime) (data : ∀ t ∈ S, (Relation.ReflTransGen (fun x y : ℕ => y ∈ S ∧ y < x ∧ y ∣ 1+x)) r t → (t%3=1 ∧ Odd ((1+t).factorization 2) ∧
      (1+t=2^((1+t).factorization 2) * ∏ d ∈ (1+t).primeFactors.erase 2, d) ∧
      (∀ d ∈ (1+t).primeFactors.erase 2, d ∈ S ∧ d<t ∧ (1+t).factorization d=1)))
    (unary : ∀ t ∈ S, (Relation.ReflTransGen (fun x y : ℕ => y ∈ S ∧ y < x ∧ y ∣ 1+x)) r t → ((1+t).primeFactors.erase 2).card ≤ 1)
    {t : ℕ} (path : (Relation.ReflTransGen (fun x y : ℕ => y ∈ S ∧ y < x ∧ y ∣ 1+x)) r t) :
    t=r ∨ t=(1+r)/2 ∨ (t%15=1 ∧ (1+t).factorization 2%4=1) := by
  obtain ⟨tm,alt⟩ := orbit rm first prime data unary path
  rcases alt with good|same|⟨child,_⟩
  · exact Or.inr (Or.inr ⟨combine_residues (data t tm path).1 good,
      vertex_phase prime data unary tm path good⟩)
  · exact Or.inl same
  · exact Or.inr (Or.inl child)

end Chain

open Chain

/-- Uniform bound for the number of reachable Mersenne leaves of exponent one modulo four. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = 2*b*(∏ p ∈ S, p) →
      (S.filter (fun p => p%4=3)).card + S.card ≤ a+1 →
      (S.filter (fun q => ordCompl[2] (1+q)=1 ∧ (1+q).factorization 2%4=1 ∧ q%15=1 ∧
    ∃ r ∈ S, r∣2^a+1 ∧ (Relation.ReflTransGen (fun x y : ℕ => y ∈ S ∧ y < x ∧ y ∣ 1+x)) r q ∧ (1+r).factorization 2=1 ∧
      ∀ t ∈ S, (Relation.ReflTransGen (fun x y : ℕ => y ∈ S ∧ y < x ∧ y ∣ 1+x)) r t →
        (t%3=1 ∧ Odd ((1+t).factorization 2) ∧
      (1+t=2^((1+t).factorization 2) * ∏ d ∈ (1+t).primeFactors.erase 2, d) ∧
      (∀ d ∈ (1+t).primeFactors.erase 2, d ∈ S ∧ d<t ∧ (1+t).factorization d=1)) ∧ ((1+t).primeFactors.erase 2).card≤1 ∧
        (t=r ∨ t=(1+r)/2 ∨ (t%15=1 ∧ (1+t).factorization 2%4=1)))).card ≤ L

/-- Uniform bound for exceptional seed primes of the form 2^(e+1)-3 with 2^e-1 also present. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = 2*b*(∏ p ∈ S, p) →
      (S.filter (fun p => p%4=3)).card + S.card ≤ a+1 →
      (S.filter (fun r => a%4=2 ∧ r%240=13 ∧ r∣2^a+1 ∧
    ∃ e : ℕ, e%4=3 ∧ 2^e-1 ∈ S ∧ r=2^(e+1)-3)).card ≤ L

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R1_H1_R3.H2 := by
  intro good direct c odd powerful
  obtain ⟨G,hG⟩ := good c odd powerful
  obtain ⟨B,hB⟩ := direct c odd powerful
  refine ⟨G+B,?_⟩
  intro a S b u ha hcard hsub hpr balance budget reaches
  let leaves : Finset ℕ := S.filter (fun q => ordCompl[2] (1+q)=1 ∧ (1+q).factorization 2%4=1 ∧ q%15=1 ∧
    ∃ r ∈ S, r∣2^a+1 ∧ (Relation.ReflTransGen (fun x y : ℕ => y ∈ S ∧ y < x ∧ y ∣ 1+x)) r q ∧ (1+r).factorization 2=1 ∧
      ∀ t ∈ S, (Relation.ReflTransGen (fun x y : ℕ => y ∈ S ∧ y < x ∧ y ∣ 1+x)) r t →
        (t%3=1 ∧ Odd ((1+t).factorization 2) ∧
      (1+t=2^((1+t).factorization 2) * ∏ d ∈ (1+t).primeFactors.erase 2, d) ∧
      (∀ d ∈ (1+t).primeFactors.erase 2, d ∈ S ∧ d<t ∧ (1+t).factorization d=1)) ∧ ((1+t).primeFactors.erase 2).card≤1 ∧
        (t=r ∨ t=(1+r)/2 ∨ (t%15=1 ∧ (1+t).factorization 2%4=1)))
  let pairs : Finset ℕ := S.filter (fun r => a%4=2 ∧ r%240=13 ∧ r∣2^a+1 ∧
    ∃ e : ℕ, e%4=3 ∧ 2^e-1 ∈ S ∧ r=2^(e+1)-3)
  have g : leaves.card ≤ G := hG a S ha hcard hsub hpr balance budget
  have d : pairs.card ≤ B := hB a S ha hcard hsub hpr balance budget
  let K := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  have hK : K≠0 := by
    dsimp only [K]
    exact Finset.prod_ne_zero_iff.mpr (fun _ _ => by positivity)
  have positive : 0<a := lt_of_lt_of_le (by decide : 0<5) ha
  change (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
    (∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S, p) at balance
  rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3.sigma_power_two_times positive odd] at balance
  let hits := S.filter (fun r => r∣2^a+1 ∧ ∃ q ∈ leaves, (Relation.ReflTransGen (fun x y : ℕ => y ∈ S ∧ y < x ∧ y ∣ 1+x)) r q)
  have hitBound : hits.card ≤ (leaves).card :=
    OMA.E1052.SeedTree.root_count_le_hits (a:=a) (c:=c) (K:=K) (S:=S) (T:=leaves) positive odd.pos.ne' hK hpr balance
  have prime (p : ℕ) (pm : p∈S) : p.Prime := (hpr p pm).1
  refine le_trans (Finset.card_le_card (t:=hits ∪ pairs) ?_)
    ((card_union_le hits pairs).trans (Nat.add_le_add (hitBound.trans g) d))
  intro r hr
  simp only [Finset.mem_filter] at hr
  obtain ⟨rm,seed,⟨q,qm,leaf,path⟩,⟨first,nodes⟩,unary⟩ := hr
  apply mem_union.mpr
  by_cases normal : (1+q).factorization 2%4=1
  · apply Or.inl
    simp only [hits, leaves, Finset.mem_filter]
    refine ⟨rm,seed,q,?_,path⟩
    have q15 := ordinary_residue (nodes q qm path).1 (nodes q qm path).2.1 leaf normal
    refine ⟨qm,leaf,normal,q15,r,rm,seed,path,first,?_⟩
    intro t tm tp
    exact ⟨nodes t tm tp,unary t tm tp,ordinary_suffix rm first prime nodes unary tp⟩
  · apply Or.inr
    simp only [pairs, Finset.mem_filter]
    obtain ⟨phase,rmod,qeq,req⟩ := exceptional_leaf rm first prime nodes unary path leaf normal
    have r8 : r%8=5 := by
      exact (Nat.mod_mod_of_dvd r (by decide : 8∣240)).symm.trans
        ((congrArg (fun z : ℕ => z%8) rmod).trans (by decide : 13%8=5))
    have a4 := OMA.E1052.SeedTree.seed_five_forces_two (prime r rm) seed r8
    have qmem := (congrArg (fun z : ℕ => z∈S) qeq).mp qm
    exact ⟨rm,a4,rmod,seed,(1+q).factorization 2,phase,qmem,req⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R1_H1_R3_H2_R1

