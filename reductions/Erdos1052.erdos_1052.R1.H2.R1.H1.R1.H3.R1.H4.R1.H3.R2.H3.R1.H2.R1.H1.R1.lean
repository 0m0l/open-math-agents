import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H3_R1_H2_R1

/-! The component of 25 supplies one unit of 13. In the simple-13 case it
occupies the whole valuation, imposing simultaneous congruences on the
unique supplier of 25 and on the other repeated bases. If 13 repeats,
the unique supplier of 25 prevents its exponent from being two modulo four.
The remaining odd components must then supply at least two units of 13.

The imported parent supplies the unique component and its residue classes
modulo 25. The earlier reduction ending H3.R3.H2.R1.H3.R1 also records
the factor five in the component of 13 at exponent two modulo four. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H3_R1_H2_R1_H1_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul two_dvd_of_isUnitaryPerfect)

private theorem pf_of_pos {n p : ℕ} (h : 0<n.factorization p) : p∈n.primeFactors := by
  rwa [←Nat.support_factorization,Finsupp.mem_support_iff,Nat.pos_iff_ne_zero] at *

private theorem odd_balance {n t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (pr : t.Prime) (t2 : t≠2) :
    n.factorization t=∑p∈n.primeFactors,(1+p^n.factorization p).factorization t := by
  have z := congrArg (fun x : ℕ => x.factorization t) (prod_eq_two_mul hn)
  have no : ¬t∣2 := fun h => t2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h)
  rw [Nat.factorization_prod_apply (fun _ _ => by omega),Nat.factorization_mul (by decide) hn.2.ne',
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd no,zero_add] at z
  exact z.symm

private theorem periodic {p m : ℕ} (x : ZMod p) (e : ℕ) (hx : x^m=1) : x^e=x^(e%m) := by
  conv_lhs => rw [←Nat.mod_add_div e m,pow_add,pow_mul,hx,one_pow,mul_one]

private theorem hit_four {r e : ℕ} (modulus : r%13=5 ∨ r%13=8) (ex : e%4=2) :
    13∣1+r^e := by
  have rz : (r:ZMod 13)=5 ∨ (r:ZMod 13)=8 := by
    rcases modulus with h|h
    · exact Or.inl ((ZMod.natCast_eq_natCast_iff _ 5 13).mpr h)
    · exact Or.inr ((ZMod.natCast_eq_natCast_iff _ 8 13).mpr h)
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  have fourth : (r:ZMod 13)^4=1 := by rcases rz with h|h <;> rw [h] <;> decide
  rw [periodic _ e fourth,ex]
  rcases rz with h|h <;> rw [h] <;> decide

private theorem hit_minus {r e : ℕ} (h : r%13=12) (odd : Odd e) : 13∣1+r^e := by
  have rz : (r:ZMod 13)=-1 := (ZMod.natCast_eq_natCast_iff _ 12 13).mpr h
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [rz,odd.neg_one_pow];ring

private theorem binary_avoids {a : ℕ} (h : a%8=0) : ¬13∣1+2^a := by
  intro d
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr d
  push_cast at z
  rw [periodic (2:ZMod 13) a (by decide : (2:ZMod 13)^12=1)] at z
  have classes : a%12=0 ∨ a%12=4 ∨ a%12=8 := by omega
  rcases classes with s|s|s <;> rw [s] at z
  · exact (by decide : ¬(1+(2:ZMod 13)^0=0)) z
  · exact (by decide : ¬(1+(2:ZMod 13)^4=0)) z
  · exact (by decide : ¬(1+(2:ZMod 13)^8=0)) z

theorem only_five {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (f : n.factorization 5=2)
    (simple : n.factorization 13=1) :
    ∀p∈n.primeFactors,p≠5 → ¬13∣1+p^n.factorization p := by
  have m5 := pf_of_pos (show 0<n.factorization 5 by omega)
  let v (p : ℕ) := (1+p^n.factorization p).factorization 13
  have v5 : v 5=1 := by dsimp [v];rw [f];decide +kernel
  have eqn := odd_balance hn (by decide : Nat.Prime 13) (by decide)
  have tail := sum_erase_add (f:=v) _ m5
  rw [v5,←eqn,simple] at tail
  have zero : (∑p∈n.primeFactors.erase 5,v p)=0 := by omega
  intro p hp ne hit
  have val := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp zero p (mem_erase.mpr ⟨ne,hp⟩)
  have positive := (show Nat.Prime 13 by decide).factorization_pos_of_dvd (by omega : 1+p^n.factorization p≠0) hit
  exact positive.ne' val

private theorem even_source_absent {r p e : ℕ} (pr : r.Prime) (cl : r%4=3) (ne : ¬Odd e) :
    ¬r∣1+p^e := by
  let : Fact r.Prime := ⟨pr⟩
  obtain ⟨j,eq⟩ := Nat.not_odd_iff_even.mp ne
  intro hit
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr hit
  rw [eq,pow_add] at z
  push_cast at z
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one (p:=r)
    (show ((p:ZMod r)^j)^2=-1 by rw [pow_two];linear_combination z) cl

theorem simple_residual {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (pr : r.Prime) (cl : r%4=3) :
    n.factorization r =
      (∑p∈n.primeFactors.filter (fun p => n.factorization p=1),(p+1).factorization r) +
      ∑p∈n.primeFactors.filter (fun p => Odd (n.factorization p) ∧ 3≤n.factorization p),
        (1+p^n.factorization p).factorization r := by
  let v (p : ℕ) := (1+p^n.factorization p).factorization r
  have v1 : (∑p∈n.primeFactors.filter (fun p => n.factorization p=1),(p+1).factorization r)=
      ∑p∈n.primeFactors.filter (fun p => n.factorization p=1),v p := by
    apply sum_congr rfl
    intro p h
    simp only [v,(mem_filter.mp h).2,pow_one,Nat.add_comm]
  have v2 : (∑p∈n.primeFactors.filter (fun p => Odd (n.factorization p) ∧ 3≤n.factorization p),v p)=
      ∑p∈n.primeFactors.filter (fun p => n.factorization p≠1),v p := by
    apply sum_subset_zero_on_sdiff _ _ (fun _ _ => rfl)
    · intro p hp
      obtain ⟨pm,_,h⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨pm,by omega⟩
    · intro p hp
      obtain ⟨m,nd⟩ := mem_sdiff.mp hp
      obtain ⟨pm,n1⟩ := mem_filter.mp m
      have ne : ¬Odd (n.factorization p) := by
        intro od
        have := Nat.odd_iff.mp od
        exact nd (mem_filter.mpr ⟨pm,od,by omega⟩)
      exact Nat.factorization_eq_zero_of_not_dvd (even_source_absent pr cl ne)
  rw [odd_balance hn pr (by omega),v1]
  change _=_+∑p∈n.primeFactors.filter (fun p => Odd (n.factorization p) ∧ 3≤n.factorization p),v p
  rw [v2]
  exact (sum_filter_add_sum_filter_not n.primeFactors (fun p => n.factorization p=1) v).symm

theorem forbidden_two {n q : ℕ} (q13 : q≠13)
    (unique : ∀p∈n.primeFactors.erase q,¬5∣1+p^n.factorization p) :
    n.factorization 13%4≠2 := by
  intro bad
  have m := pf_of_pos (show 0<n.factorization 13 by omega)
  apply unique 13 (mem_erase.mpr ⟨q13.symm,m⟩)
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [periodic (13:ZMod 5) _ (by decide : (13:ZMod 5)^4=1),bad]
  decide

theorem residual_thirteen {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (f : n.factorization 5=2)
    (a : padicValNat 2 n%8=0) (d13 : 13∣n) :
    n.factorization 13=1+∑p∈((n.primeFactors.erase 2).erase 5).erase 13,
      (1+p^n.factorization p).factorization 13 := by
  let v (p : ℕ) := (1+p^n.factorization p).factorization 13
  have m2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  have m5 := pf_of_pos (show 0<n.factorization 5 by omega)
  have m13 := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 13),d13,hn.2.ne'⟩
  have v2 : v 2=0 := Nat.factorization_eq_zero_of_not_dvd (binary_avoids (by rwa [Nat.factorization_def _ Nat.prime_two]))
  have v5 : v 5=1 := by dsimp [v];rw [f];decide +kernel
  have ve : n.factorization 13≠0 := ((show Nat.Prime 13 by decide).factorization_pos_of_dvd hn.2.ne' d13).ne'
  have v13 : v 13=0 := Nat.factorization_eq_zero_of_not_dvd (fun h => (show Nat.Prime 13 by decide).not_dvd_one
    ((Nat.dvd_add_iff_left (dvd_pow_self 13 ve)).mpr h))
  have h2 := sum_erase_add (f:=v) _ m2
  have h5 := sum_erase_add (f:=v) _ (mem_erase.mpr ⟨(by decide : 5≠2),m5⟩)
  have h13 := sum_erase_add (f:=v) _ (mem_erase.mpr ⟨(by decide : 13≠5),mem_erase.mpr ⟨(by decide : 13≠2),m13⟩⟩)
  have h := odd_balance hn (by decide : Nat.Prime 13) (by decide)
  change n.factorization 13=∑p∈n.primeFactors,v p at h
  change n.factorization 13=1+∑p∈((n.primeFactors.erase 2).erase 5).erase 13,v p
  omega

theorem two_sources (T : Finset ℕ) (v : ℕ → ℕ) (two : 2≤∑p∈T,v p) :
    (∃p∈T,2≤v p) ∨ ∃p∈T,∃q∈T,p≠q ∧ 1≤v p ∧ 1≤v q := by
  by_cases big : ∃p∈T,2≤v p
  · exact Or.inl big
  right
  have positive : ∃p∈T,1≤v p := by
    by_contra! none
    have z : ∑p∈T,v p=0 := sum_eq_zero (fun p h => by have := none p h;omega)
    omega
  obtain ⟨p,hp,lo⟩ := positive
  by_contra! no
  have alone : (∑r∈T,v r)=v p :=
    sum_eq_single p (fun q hq ne => by have := no p hp q hq ne.symm lo;omega)
      (fun absent => (absent hp).elim)
  exact big ⟨p,hp,alone ▸ two⟩


/-- A simple 13 leaves its entire valuation occupied by the fixed 25. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let e := n.factorization
    let P := n.primeFactors
    let a := padicValNat 2 n
    let F (p : ℕ) := 1 + p^(e p)
    let D := 2^a + 1
    Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) → 2 ≤ S.card →
    ¬ 3 ∣ n → a%8 = 0 → 488 ≤ a →
    (∀ p ∈ P, p ≠ 2 → e p = 1 → p%3 = 1) →
    (∀ q ∈ P, q%3 = 2 → e q%2 = 0) →
    P.card%2 = 1 →
    (∀ z ∈ S, z^2 ∣ D ∨
      ∃ q ∈ P, q ≠ 2 ∧ q ≠ z ∧ z ∣ F q) →
    (∀ t : ℕ, 2 ≤ t → 2^t ∣ a → ∀ q : ℕ, q.Prime → q ∣ D →
      2^(t + 2) ∣ q - 1) →
    (∃ z ∈ S, z%3 = 2 ∧ 257 ≤ z ∧ z%96 = 65 ∧ Odd (D.factorization z) ∧
      ∃ q ∈ P, q ≠ 2 ∧ q ≠ z ∧ Odd ((F q).factorization z)) →
    (a%16 = 8 → 257 ∈ S) →
    (a%32 = 16 → 65537 ∈ S) →
    (a%64 = 32 → 641 ∈ S ∧ 6700417 ∣ n) →
    (a%128 = 64 → 274177 ∣ n ∧ 67280421310721 ∈ S) →
    (257 ∈ S →
      (e 257%4 = 2 → 5 ∈ S) ∧
      (e 257%8 = 4 → 17 ∈ S) ∧
      (e 257%16 = 8 → 1601 ∈ S ∧ 15377 ∈ S) ∧
      (e 257%32 = 16 → 25409 ∈ S)) →
    (65537 ∈ S →
      (e 65537%4 = 2 → 5 ∈ S ∧ 8681 ∈ S) ∧
      (e 65537%8 = 4 → 17 ∈ S) ∧
      (e 65537%16 = 8 → 257 ∈ S ∧ 311537 ∈ S)) →
    (641 ∈ S →
      (e 641%8 = 4 → 81569 ∈ S ∧ 1034849 ∈ S) ∧
      (e 641%16 = 8 → 17 ∈ S)) →
    5 ∈ S → e 7 ≠ 1 →
    e 5 = 2 → 13 ∣ n → (13 ∈ S ∨ 7 ∈ S) →
    (∃ q ∈ S,
      ((q%25 = 24 ∧ e q%2 = 1) ∨
        ((q%25 = 7 ∨ q%25 = 18) ∧ e q%4 = 2)) ∧
      (F q).factorization 5 = 2 ∧
      (∀ r ∈ P.erase q, ¬ 5 ∣ F r) ∧
      (q%25 = 24 → q%13 ≠ 12) ∧
      ((q%25 = 7 ∨ q%25 = 18) → q%13 ≠ 5 ∧ q%13 ≠ 8)) →
    e 13 = 1 → 7 ∈ S →
    (∀ p ∈ P, p ≠ 5 → ¬ 13 ∣ F p) →
    (∀ p ∈ P, p ≠ 5 → p%3 = 2 →
      (p%13 = 5 ∨ p%13 = 8) → e p%4 = 0) →
    (∀ r ∈ P, r%12 = 11 → (r%13 = 5 ∨ r%13 = 8) →
      (∑ p ∈ P.filter (fun p => e p = 1),
        (p + 1).factorization r)%4 = 2 →
      (∑ p ∈ P.filter (fun p => Odd (e p) ∧ 3 ≤ e p),
        (F p).factorization r)%4 = 2) →
    a ≤ A

/-- A repeated 13 requires further suppliers outside 2, 5 and 13. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let e := n.factorization
    let P := n.primeFactors
    let a := padicValNat 2 n
    let F (p : ℕ) := 1 + p^(e p)
    let D := 2^a + 1
    Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) → 2 ≤ S.card →
    ¬ 3 ∣ n → a%8 = 0 → 488 ≤ a →
    (∀ p ∈ P, p ≠ 2 → e p = 1 → p%3 = 1) →
    (∀ q ∈ P, q%3 = 2 → e q%2 = 0) →
    P.card%2 = 1 →
    (∀ z ∈ S, z^2 ∣ D ∨
      ∃ q ∈ P, q ≠ 2 ∧ q ≠ z ∧ z ∣ F q) →
    (∀ t : ℕ, 2 ≤ t → 2^t ∣ a → ∀ q : ℕ, q.Prime → q ∣ D →
      2^(t + 2) ∣ q - 1) →
    (∃ z ∈ S, z%3 = 2 ∧ 257 ≤ z ∧ z%96 = 65 ∧ Odd (D.factorization z) ∧
      ∃ q ∈ P, q ≠ 2 ∧ q ≠ z ∧ Odd ((F q).factorization z)) →
    (a%16 = 8 → 257 ∈ S) →
    (a%32 = 16 → 65537 ∈ S) →
    (a%64 = 32 → 641 ∈ S ∧ 6700417 ∣ n) →
    (a%128 = 64 → 274177 ∣ n ∧ 67280421310721 ∈ S) →
    (257 ∈ S →
      (e 257%4 = 2 → 5 ∈ S) ∧
      (e 257%8 = 4 → 17 ∈ S) ∧
      (e 257%16 = 8 → 1601 ∈ S ∧ 15377 ∈ S) ∧
      (e 257%32 = 16 → 25409 ∈ S)) →
    (65537 ∈ S →
      (e 65537%4 = 2 → 5 ∈ S ∧ 8681 ∈ S) ∧
      (e 65537%8 = 4 → 17 ∈ S) ∧
      (e 65537%16 = 8 → 257 ∈ S ∧ 311537 ∈ S)) →
    (641 ∈ S →
      (e 641%8 = 4 → 81569 ∈ S ∧ 1034849 ∈ S) ∧
      (e 641%16 = 8 → 17 ∈ S)) →
    5 ∈ S → e 7 ≠ 1 →
    e 5 = 2 → 13 ∣ n → (13 ∈ S ∨ 7 ∈ S) →
    (∃ q ∈ S,
      ((q%25 = 24 ∧ e q%2 = 1) ∨
        ((q%25 = 7 ∨ q%25 = 18) ∧ e q%4 = 2)) ∧
      (F q).factorization 5 = 2 ∧
      ∀ r ∈ P.erase q, ¬ 5 ∣ F r) →
    13 ∈ S → 3 ≤ e 13 → e 13%4 ≠ 2 →
    (let T := ((P.erase 2).erase 5).erase 13
     e 13 = 1 + ∑ p ∈ T, (F p).factorization 13) →
    (let T := ((P.erase 2).erase 5).erase 13
     (∃ p ∈ T, 13^2 ∣ F p) ∨
       ∃ p ∈ T, ∃ r ∈ T, p ≠ r ∧ 13 ∣ F p ∧
         13 ∣ F r) →
    a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H3_R1_H2_R1.H1 := by
  intro simple repeated
  obtain ⟨A,sa⟩ := simple
  obtain ⟨B,sb⟩ := repeated
  refine ⟨max A B,?_⟩
  intro n hn S hs size h3 ae lower pmod qmod par supply dyadic seed f257 f65537 f641 f274
    z257 z65537 z641 five no7 e5 d13 pair actual
  obtain ⟨q,qs,classes,valuation,unique⟩ := actual
  have qm : q∈n.primeFactors := by
    obtain ⟨pr,_,sq⟩ := (hs q).mp qs
    exact Nat.mem_primeFactors.mpr ⟨pr,(dvd_pow_self q (by decide : 2≠0)).trans sq,hn.2.ne'⟩
  have q5 : q≠5 := by rcases classes with h|h <;> rcases h with ⟨m,_⟩ <;> omega
  have q13 : q≠13 := by rcases classes with h|h <;> rcases h with ⟨m,_⟩ <;> omega
  have outside := forbidden_two q13 unique
  by_cases single : n.factorization 13=1
  · have occupied := only_five hn e5 single
    have seven : 7∈S := pair.resolve_left (fun h => by
      have d := ((hs 13).mp h).2.2
      have lo := (show Nat.Prime 13 by decide).pow_dvd_iff_le_factorization hn.2.ne' |>.mp d
      omega)
    have four (p) (pm : p∈n.primeFactors) (p5 : p≠5) (p3 : p%3=2) (r : p%13=5 ∨ p%13=8) :
        n.factorization p%4=0 := by
      have ev := qmod p pm p3
      have bad : n.factorization p%4≠2 := fun z => occupied p pm p5 (hit_four r z)
      omega
    have restrict1 (x : q%25=24) : q%13≠12 := by
      intro bad
      have odd : Odd (n.factorization q) := Nat.odd_iff.mpr (by
        rcases classes with c|c <;> obtain ⟨a,b⟩ := c <;> omega)
      exact occupied q qm q5 (hit_minus bad odd)
    have restrict2 (x : q%25=7 ∨ q%25=18) : q%13≠5 ∧ q%13≠8 := by
      have e : n.factorization q%4=2 := by
        rcases classes with c|c <;> obtain ⟨a,b⟩ := c <;> omega
      exact ⟨fun z => occupied q qm q5 (hit_four (Or.inl z) e),
        fun z => occupied q qm q5 (hit_four (Or.inr z) e)⟩
    apply (sa n hn S hs size h3 ae lower pmod qmod par supply dyadic seed f257 f65537 f641 f274
      z257 z65537 z641 five no7 e5 d13 pair ⟨q,qs,classes,valuation,unique,restrict1,restrict2⟩
      single seven occupied four ?_).trans (le_max_left _ _)
    intro r rm cl res base
    have balance := simple_residual hn (Nat.prime_of_mem_primeFactors rm) (by omega : r%4=3)
    have e := four r rm (by omega) (by omega) res
    dsimp only
    omega
  · have pos := (show Nat.Prime 13 by decide).factorization_pos_of_dvd hn.2.ne' d13
    have high : 3≤n.factorization 13 := by omega
    have member := (hs 13).mpr ⟨by decide,by decide,
      ((show Nat.Prime 13 by decide).pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
    let T := ((n.primeFactors.erase 2).erase 5).erase 13
    let v (p : ℕ) := (1+p^n.factorization p).factorization 13
    have eqn := residual_thirteen hn e5 ae d13
    have sum : 2≤∑p∈T,v p := by change _=1+∑p∈T,v p at eqn;omega
    have lift (p i : ℕ) (h : i≤v p) : 13^i∣1+p^n.factorization p :=
      ((show Nat.Prime 13 by decide).pow_dvd_iff_le_factorization (by omega)).mpr h
    apply (sb n hn S hs size h3 ae lower pmod qmod par supply dyadic seed f257 f65537 f641 f274
      z257 z65537 z641 five no7 e5 d13 pair ⟨q,qs,classes,valuation,unique⟩
      member high outside eqn ?_).trans (le_max_right _ _)
    rcases two_sources T v sum with ⟨p,pm,hit⟩|⟨p,pm,r,rm,ne,hp,hr⟩
    · exact Or.inl ⟨p,pm,lift p 2 hit⟩
    · exact Or.inr ⟨p,pm,r,rm,ne,by simpa only [pow_one] using lift p 1 hp,
        by simpa only [pow_one] using lift r 1 hr⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H3_R1_H2_R1_H1_R1
