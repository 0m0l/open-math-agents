import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1
import Mathlib

/-!
# Counting two disjoint arms

A primitive set has a point outside every specified prime residue class.
If an arm has constant positive population A per noncentral class and
the set size s divides pA, this arm uses at least (1−1/p)s points.
For two different primes the bounds add to more than s, contradicting
the disjointness of the two arms. Joint work with Codex d6d80914.
-/

namespace TwoArms
open OMA.S_arxiv_1804_06328 Finset
variable {N : ℕ} [NeZero N] {S : Finset (ZMod N)}

omit [NeZero N] in
private lemma split {p : ℕ} (hp : p.Prime) (d : p ∣ N)
    (hs : IsPrimitive S) {x : ZMod N} :
    ∃ t ∈ S, ZMod.castHom d (ZMod p) t ≠ ZMod.castHom d (ZMod p) x := by
  let f := ZMod.castHom d (ZMod p)
  let H := f.toAddMonoidHom.ker
  have proper : H ≠ ⊤ := by
    intro eq
    have mem : (1:ZMod N) ∈ H := by rw [eq]; trivial
    change f 1 = 0 at mem
    rw [map_one] at mem
    exact hp.ne_one (ZMod.one_eq_zero_iff.mp mem)
  have bad := hs.1 H proper x
  push Not at bad
  obtain ⟨t,ht,ne⟩ := bad
  refine ⟨t,ht,fun h => ne ?_⟩
  change f (t-x) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr h

private lemma positive {p : ℕ} (hp : p.Prime) (d : p ∣ N) (hs : IsPrimitive S)
    (i : ZMod p) : (S.filter fun x => (x.val:ZMod p)-i=0).card < S.card := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have e : ZMod.castHom d (ZMod p) (i.val:ZMod N)=i := by rw [map_natCast,ZMod.natCast_zmod_val]
  obtain ⟨x,hx,n⟩ := split hp d hs (x:=(i.val:ZMod N))
  rw [e,ZMod.castHom_apply,ZMod.cast_eq_val] at n
  exact card_lt_card ⟨filter_subset _ _,fun h => sub_ne_zero.mpr n (mem_filter.mp (h hx)).2⟩

theorem solve : ∀ (N p q : ℕ) [NeZero N], p.Prime → q.Prime → p<q → p ∣ N → q ∣ N →
    ∀ S : Finset (ZMod N), IsPrimitive S →
    ∀ (i : ZMod p) (j : ZMod q), (∀ x ∈ S, (x.val : ZMod p)=i ∨ (x.val : ZMod q)=j) →
      let A := fun u => (S.filter fun x => (x.val:ZMod p)-i=u).card
      let B := fun v => (S.filter fun x => (x.val:ZMod q)-j=v).card
      S.card=A 0+(p-1)*A 1 → S.card=B 0+(q-1)*B 1 →
      S.card ∣ p*A 1 → S.card ∣ q*B 1 → False := by
  intro N p q _ hp hq lt dp dq S hs i j cover A B sa sb da db
  have h : S.card ≤ A 0+B 0 := by
    let X := S.filter fun x => (x.val:ZMod p)-i=0
    let Y := S.filter fun x => (x.val:ZMod q)-j=0
    have le : S⊆X ∪ Y := by
      intro x hx
      simp only [X,Y,mem_union,mem_filter,sub_eq_zero,hx,true_and]
      exact cover x hx
    exact (card_le_card le).trans (card_union_le _ _)
  have a : A 0<S.card := positive hp dp hs i
  have b : B 0<S.card := positive hq dq hs j
  have p2 := hp.two_le
  have hp0 : 0<A 1 := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero,add_zero] at sa
    omega
  have hq0 : 0<B 1 := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero,add_zero] at sb
    omega
  have ap := Nat.le_of_dvd (Nat.mul_pos hp.pos hp0) da
  have bq := Nat.le_of_dvd (Nat.mul_pos hq.pos hq0) db
  have pa : 2*A 1 ≤ p*A 1 := Nat.mul_le_mul_right _ p2
  have qb : 3*B 1 ≤ q*B 1 := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.sub_mul,one_mul] at sa sb
  omega

end TwoArms

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1.H2 := TwoArms.solve
