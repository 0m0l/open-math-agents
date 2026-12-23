import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H2_R2
import Mathlib

/-!
# Mersenne prime divisors at the ends of clean shifts

Every clean child has at most one clean parent. Summing outdegrees leaves
one terminal vertex per nonisolated root and one further terminal vertex
per binary row. A row of degree at least three contributes its degree
minus one to the remaining count. A terminal whose successor is not a
power of two must use a distinct exceptional child, and these have a
uniform bound from the parent reduction.

The thresholds below allocate the roots and binary rows to terminal
Mersenne primes. The two arithmetic tasks distinguish primes supplied
alone by a clean parent from primes that share its shift with another
clean child. The unique-parent and exceptional-count estimates are
those of @DPS0340 and @Denyven in the ancestor reductions.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H2_R2_H1_R2
open ArithmeticFunction Finset
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H2_R2 (exceptional_count)
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1 (unique_shift_parent)

theorem edge_budget {V : Type*} [DecidableEq V] (C : Finset V) (edge : V → V → Prop)
    [DecidableRel edge] (uniqueParent : ∀ r∈C, ∀ p∈C, ∀ q∈C, edge p r → edge q r → p=q) :
    let d := fun p => (C.filter (edge p)).card
    let inc := fun r => (C.filter (fun p => edge p r)).card
    let roots := (C.filter (fun p => 0 < d p ∧ inc p=0)).card
    let binary := (C.filter (fun p => d p=2)).card
    let leaves := (C.filter (fun p => d p=0 ∧ 0 < inc p)).card
    (∑ p ∈ C.filter (fun p => 3 ≤ d p), (d p-1)) + binary + roots = leaves ∧
    2*(∑ p ∈ C.filter (fun p => 3 ≤ d p), d p) + 3*(binary+roots) ≤ 3*leaves := by
  let d := fun p => (C.filter (edge p)).card
  let inc := fun r => (C.filter (fun p => edge p r)).card
  let heavy := C.filter (fun p => 3 ≤ d p)
  let binary := (C.filter (fun p => d p=2)).card
  let roots := (C.filter (fun p => 0 < d p ∧ inc p=0)).card
  let leaves := (C.filter (fun p => d p=0 ∧ 0 < inc p)).card
  have small (r : V) (hr : r∈C) : inc r ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hp q hq
    obtain ⟨pc,pr⟩ := mem_filter.mp hp
    obtain ⟨qc,qr⟩ := mem_filter.mp hq
    exact uniqueParent r hr p pc q qc pr qr
  have edges : ∑p∈C,d p = ∑r∈C,inc r := by
    simp only [d,inc,Finset.card_filter]
    exact Finset.sum_comm
  have total : (∑ p∈C,d p)+(∑ p∈C,if inc p=0 then 1 else 0) = C.card := by
    rw [edges,← Finset.sum_add_distrib]
    calc
      _ = ∑ _ ∈ C, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro p hp
        have h := small p hp
        split_ifs <;> omega
      _ = _ := by simp
  have row (p : V) : d p + (if inc p=0 then 1 else 0) + (if d p=0 ∧ 0 < inc p then 1 else 0) =
      1 + (if d p=2 then 1 else 0) + (if 3 ≤ d p then d p-1 else 0) +
        (if 0 < d p ∧ inc p=0 then 1 else 0) := by
    split_ifs <;> omega
  have sumRow := Finset.sum_congr (s₁:=C) rfl (fun p _ => row p)
  simp only [Finset.sum_add_distrib,Finset.sum_const, smul_eq_mul,mul_one] at sumRow
  rw [total] at sumRow
  have eq : (∑ p∈heavy,(d p-1))+binary+roots=leaves := by
    dsimp only [heavy,binary,roots,leaves]
    simp only [Finset.sum_filter,Finset.card_filter]
    omega
  have cap : 2*(∑ p∈heavy,d p) ≤ 3*(∑ p∈heavy,(d p-1)) := by
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have big := (mem_filter.mp hp).2
    change 3 ≤ d p at big
    omega
  change (∑ p∈heavy,(d p-1))+binary+roots=leaves ∧ 2*(∑ p∈heavy,d p)+3*(binary+roots)≤3*leaves
  exact ⟨eq,by omega⟩

theorem terminal_classes {V : Type*} [DecidableEq V] (C : Finset V) (edge : V → V → Prop)
    [DecidableRel edge] (mark : V → Prop) [DecidablePred mark]
    (uniqueParent : ∀ r∈C, ∀ p∈C, ∀ q∈C, edge p r → edge q r → p=q)
    (terminal : ∀ r∈C, mark r → (C.filter (edge r)).card=0) :
    let d := fun p => (C.filter (edge p)).card
    let inc := fun r => (C.filter (fun p => edge p r)).card
    let U := C.filter (fun r => mark r ∧ ∃ p∈C, edge p r ∧ d p=1)
    let M := C.filter (fun r => mark r ∧ ∃ p∈C, edge p r ∧ 2 ≤ d p)
    let L := C.filter (fun p => d p=0 ∧ 0 < inc p)
    let E := C.filter (fun p => d p=0 ∧ ¬mark p)
    U.card+M.card ≤ L.card ∧ L.card ≤ U.card+M.card+E.card := by
  let d := fun p => (C.filter (edge p)).card
  let inc := fun r => (C.filter (fun p => edge p r)).card
  let U := C.filter (fun r => mark r ∧ ∃ p∈C, edge p r ∧ d p=1)
  let M := C.filter (fun r => mark r ∧ ∃ p∈C, edge p r ∧ 2 ≤ d p)
  let L := C.filter (fun r => d r=0 ∧ 0 < inc r)
  let E := C.filter (fun r => d r=0 ∧ ¬mark r)
  have separate : Disjoint U M := by
    apply Finset.disjoint_left.mpr
    intro r hu hm
    obtain ⟨rc,_,p,pc,pr,pd⟩ := mem_filter.mp hu
    obtain ⟨_,_,q,qc,qr,qd⟩ := mem_filter.mp hm
    have same := uniqueParent r rc p pc q qc pr qr
    subst q
    omega
  have covered : U ∪ M ⊆ L := by
    intro r hr
    have toL (rc : r∈C) (m : mark r) (p : V) (pc : p∈C) (pr : edge p r) : r∈L :=
      mem_filter.mpr ⟨rc,terminal r rc m,Finset.card_pos.mpr ⟨p,mem_filter.mpr ⟨pc,pr⟩⟩⟩
    rcases mem_union.mp hr with h|h
    · obtain ⟨rc,m,p,pc,pr,_⟩ := mem_filter.mp h
      exact toL rc m p pc pr
    · obtain ⟨rc,m,p,pc,pr,_⟩ := mem_filter.mp h
      exact toL rc m p pc pr
  have cover : L ⊆ (U ∪ M) ∪ E := by
    intro r hr
    obtain ⟨rc,zero,positive⟩ := mem_filter.mp hr
    by_cases m : mark r
    · obtain ⟨p,parent⟩ := Finset.card_pos.mp positive
      obtain ⟨pc,pr⟩ := mem_filter.mp parent
      have small : 0 < d p := Finset.card_pos.mpr ⟨r,mem_filter.mpr ⟨rc,pr⟩⟩
      apply mem_union_left
      by_cases one : d p=1
      · exact mem_union_left _ (mem_filter.mpr ⟨rc,m,p,pc,pr,one⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨rc,m,p,pc,pr,by omega⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨rc,zero,m⟩)
  have card := Finset.card_union_of_disjoint separate
  change U.card+M.card ≤ L.card ∧ L.card ≤ U.card+M.card+E.card
  rw [←card]
  exact ⟨card_le_card covered,(card_le_card cover).trans (card_union_le _ _)⟩

theorem other_sinks {S C : Finset ℕ} (sub : C ⊆ S)
    (parents : ∀ r∈S, ∀ p∈S, ∀ q∈S, r∣1+p → r∣1+q → p=q)
    (product : ∀ p∈C, ordCompl[2] (1+p) = ∏ r∈S.filter (fun r => r∣1+p),r) :
    (C.filter fun p => (C.filter (fun r => r∣1+p)).card=0 ∧ ordCompl[2] (1+p)≠1).card ≤
      (S \ C).card := by
  classical
  let D := C.filter fun p => (C.filter (fun r => r∣1+p)).card=0 ∧ ordCompl[2] (1+p)≠1
  have existsChild (p : ℕ) (hp : p∈D) : ∃ r∈S \ C, r∣1+p := by
    obtain ⟨pc,zero,impure⟩ := mem_filter.mp hp
    have ne : (S.filter fun r => r∣1+p).Nonempty := by
      by_contra no
      have empty := Finset.not_nonempty_iff_eq_empty.mp no
      have h := product p pc
      rw [empty,prod_empty] at h
      exact impure h
    obtain ⟨r,hr⟩ := ne
    obtain ⟨rs,dv⟩ := mem_filter.mp hr
    have outside : r∉C := by
      intro rc
      have pos : 0 < (C.filter (fun s => s∣1+p)).card := card_pos.mpr ⟨r,mem_filter.mpr ⟨rc,dv⟩⟩
      omega
    exact ⟨r,mem_sdiff.mpr ⟨rs,outside⟩,dv⟩
  let child (p : ↥D) := (existsChild p p.property).choose
  have info (p : ↥D) : child p ∈ S \ C ∧ child p ∣ 1+p.val := (existsChild p p.property).choose_spec
  let f : ↥D → ↥(S \ C) := fun p => ⟨child p,(info p).1⟩
  have inject : Function.Injective f := by
    intro p q eq
    have same : child p = child q := congrArg Subtype.val eq
    have pm := sub (mem_filter.mp p.property).1
    have qm := sub (mem_filter.mp q.property).1
    exact Subtype.ext (parents (child p) (mem_sdiff.mp (info p).1).1 p pm q qm (info p).2 (same ▸ (info q).2))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inject

/-- Mersenne divisors supplied by a parent with a single clean child get the
first use of the count of nonisolated roots and binary rows. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ t ∈ c.primeFactors, 2 ≤ c.factorization t) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ t ∈ b.primeFactors, (1+t^b.factorization t)
      let B := max 3 c
      let L := (Icc 3 B).filter Nat.Prime
      let clean := fun p : ℕ => p ∉ L ∧ ∀ t∈L, ¬t∣1+p
      let C := S.filter clean
      let d := fun p : ℕ => (C.filter (fun r => r∣1+p)).card
      let roots := (C.filter (fun r => 0 < d r ∧ (C.filter (fun p => r∣1+p)).card=0)).card
      let binary := (C.filter (fun p => d p=2)).card
      let unary := (C.filter (fun r => ordCompl[2] (1+r)=1 ∧ ∃ p∈C, r∣1+p ∧ d p=1)).card
      5 ≤ a → 4 ≤ S.card → S ⊆ Icc 3 u →
      (∀ p∈S, p.Prime ∧ ¬p∣b) →
      u*(∏ p∈S, (1+p)) = (2*b)*(∏ p∈S,p) →
      (∀ p∈S, clean p → B < p ∧ ordCompl[2] (1+p) =
        (∏ r∈S.filter (fun r => r∣1+p),r) ∧ ∀ r∈S, r∣1+p → B < r) →
      unary ≤ roots+binary+K

/-- For Mersenne divisors that share a shift with another clean divisor,
use whatever root and binary counts the first class leaves available. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ t ∈ c.primeFactors, 2 ≤ c.factorization t) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ t ∈ b.primeFactors, (1+t^b.factorization t)
      let B := max 3 c
      let L := (Icc 3 B).filter Nat.Prime
      let clean := fun p : ℕ => p ∉ L ∧ ∀ t∈L, ¬t∣1+p
      let C := S.filter clean
      let d := fun p : ℕ => (C.filter (fun r => r∣1+p)).card
      let roots := (C.filter (fun r => 0 < d r ∧ (C.filter (fun p => r∣1+p)).card=0)).card
      let binary := (C.filter (fun p => d p=2)).card
      let unary := (C.filter (fun r => ordCompl[2] (1+r)=1 ∧ ∃ p∈C, r∣1+p ∧ d p=1)).card
      let mixed := (C.filter (fun r => ordCompl[2] (1+r)=1 ∧ ∃ p∈C, r∣1+p ∧ 2≤d p)).card
      5 ≤ a → 4 ≤ S.card → S ⊆ Icc 3 u →
      (∀ p∈S, p.Prime ∧ ¬p∣b) →
      u*(∏ p∈S, (1+p)) = (2*b)*(∏ p∈S,p) →
      (∀ p∈S, clean p → B < p ∧ ordCompl[2] (1+p) =
        (∏ r∈S.filter (fun r => r∣1+p),r) ∧ ∀ r∈S, r∣1+p → B < r) →
      mixed ≤ (roots+binary-unary)+K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H2_R2.H1 := by
  classical
  intro unaryBound mixedBound c odd powerful
  obtain ⟨K,hK⟩ := unaryBound c odd powerful
  obtain ⟨J,hJ⟩ := mixedBound c odd powerful
  let B := max 3 c
  let L := (Icc 3 B).filter Nat.Prime
  let allowance := cardFactors c+2*L.card
  refine ⟨3*(K+J+allowance)/2,?_⟩
  intro a S
  dsimp only
  intro ha hs inside hp balance good
  let clean (p : ℕ) : Prop := p∉L ∧ ∀ t∈L, ¬t∣1+p
  let C := S.filter clean
  let edge (p r : ℕ) : Prop := r∣1+p
  let mark (r : ℕ) : Prop := ordCompl[2] (1+r)=1
  let d := fun p => (C.filter (edge p)).card
  let inc := fun r => (C.filter fun p => edge p r).card
  let roots := (C.filter fun r => 0 < d r ∧ inc r=0).card
  let binary := (C.filter fun p => d p=2).card
  let U := (C.filter fun r => mark r ∧ ∃ p∈C, edge p r ∧ d p=1).card
  let M := (C.filter fun r => mark r ∧ ∃ p∈C, edge p r ∧ 2 ≤ d p).card
  let leaves := (C.filter fun r => d r=0 ∧ 0 < inc r).card
  let other := (C.filter fun r => d r=0 ∧ ¬mark r).card
  let high := C.filter fun p => 3 ≤ d p
  have sub : C ⊆ S := filter_subset _ _
  have parents : ∀ r∈S, ∀ p∈S, ∀ q∈S, edge p r → edge q r → p=q := by
    intro r rs p ps q qs pr qr
    exact unique_shift_parent (by omega) odd hp balance rs ps qs pr qr
  have single : ∀ r∈C, ∀ p∈C, ∀ q∈C, edge p r → edge q r → p=q :=
    fun r rc p pc q qc => parents r (sub rc) p (sub pc) q (sub qc)
  have formula (p : ℕ) (pc : p∈C) :
      ordCompl[2] (1+p) = ∏ r∈S.filter (fun r => r∣1+p),r :=
    (good p (sub pc) (mem_filter.mp pc).2).2.1
  have pure_terminal (r : ℕ) (_ : r∈C) (mr : mark r) : (C.filter (edge r)).card=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro s h
    obtain ⟨sc,dv⟩ := mem_filter.mp h
    have prime := (hp s (sub sc)).1
    have bound := (good s (sub sc) (mem_filter.mp sc).2).1
    have s2 : ¬ 2 ∣ s := by
      intro two
      have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_two prime).mp two
      change max 3 c < s at bound
      omega
    have hd := Nat.dvd_ordCompl_of_dvd_not_dvd (p:=2) dv s2
    change ordCompl[2] (1+r)=1 at mr
    rw [mr] at hd
    exact prime.not_dvd_one hd
  have bad := other_sinks sub parents formula
  have excl := exceptional_count (by omega : 0<a) odd hp balance L (by
    intro r hr
    obtain ⟨m,p⟩ := mem_filter.mp hr
    exact ⟨p,by have := (mem_Icc.mp m).1; omega⟩)
  have diff : S \ C = S.filter (fun p => ¬clean p) := by
    ext p
    simp only [mem_sdiff,C,mem_filter]
    tauto
  rw [diff] at bad
  have o : other ≤ allowance := bad.trans excl
  have counts := terminal_classes C edge mark single pure_terminal
  have aggregate := edge_budget C edge single
  have leaves_le : leaves ≤ U+M+other := counts.2
  have weighted : 2*(∑ p∈high, d p)+3*(binary+roots) ≤ 3*leaves := aggregate.2
  have uw : U ≤ roots+binary+K := hK a S ha hs inside hp balance good
  have mw : M ≤ roots+binary-U+J := hJ a S ha hs inside hp balance good
  have same : high = S.filter (fun p => clean p ∧ 3 ≤ d p) := by
    ext p
    simp only [high,C,mem_filter]
    tauto
  change (∑ p∈S.filter (fun p => clean p ∧ 3 ≤ d p),d p) ≤ 3*(K+J+allowance)/2
  rw [← same]
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H2_R2_H1_R2
