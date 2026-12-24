import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1
import Mathlib

/-!
# Counts of projected differences

All unit differences in every quotient have equal multiplicity since
units lift from a quotient. Under the two-line condition, the pairs
representing units modulo the product of the two prime powers are
exactly the pairs between the two noncentral parts, in both orders.

Joint research with Codex d6d80914 and Antigravity 62c1c436.
-/

namespace Projected
open OMA.S_arxiv_1804_06328 Finset
variable {N M : ℕ} [NeZero N] [NeZero M] {S : Finset (ZMod N)}

private def freq (g : ZMod N →+* ZMod M) (S : Finset (ZMod N)) (t : ZMod M) : ℕ :=
  ((S ×ˢ S).filter fun z => g (z.1-z.2)=t).card

omit [NeZero M] in
private lemma fibers (g : ZMod N →+* ZMod M) (t : ZMod M) :
    freq g S t=∑ y : ZMod N, if g y=t then nu S y else 0 := by
  let X := (S ×ˢ S).filter fun z => g (z.1-z.2)=t
  change X.card=_
  rw [card_eq_sum_card_fiberwise (s:=X) (t:=univ) (f:=fun z => z.1-z.2)
    (fun z _ => mem_univ _)]
  refine sum_congr rfl fun y _ => ?_
  split
  · unfold nu
    congr 1
    ext z
    simp only [X,mem_filter]
    grind
  · rw [card_eq_zero]
    ext z
    simp only [X,mem_filter,notMem_empty,iff_false]
    grind

omit [NeZero M] in
private lemma equal (d : M ∣ N)
    (orbit : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y)
    (t : ZMod M) (ht : IsUnit t) :
    freq (ZMod.castHom d (ZMod M)) S t=freq (ZMod.castHom d (ZMod M)) S 1 := by
  obtain ⟨u,hu⟩ := ZMod.unitsMap_surjective d ht.unit
  let g := ZMod.castHom d (ZMod M)
  have gu : g u=t := by
    rw [show g u=↑(ZMod.unitsMap d u) from rfl,hu,ht.unit_spec]
  rw [fibers,fibers]
  let perm : Equiv.Perm (ZMod N) :=
    ⟨fun y => ↑u*y,fun y => ↑u⁻¹*y,by intro y; simp,by intro y; simp⟩
  have e := Equiv.sum_comp perm
    (fun y => if g y=t then nu S y else 0)
  change (∑ y, if g y=t then nu S y else 0)=∑ y, if g y=1 then nu S y else 0
  rw [← e]
  refine sum_congr rfl fun y _ => ?_
  change (if g (↑u*y)=t then nu S (↑u*y) else 0) = _
  have m : g (↑u*y)=t ↔ g y=1 := by
    rw [map_mul,gu]
    exact ⟨fun h => ht.mul_right_inj.mp (h.trans (mul_one _).symm),fun h => by rw [h,mul_one]⟩
  simp only [m,orbit]

private lemma divides (d : M ∣ N)
    (orbit : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) :
    let g := ZMod.castHom d (ZMod M)
    M.totient ∣ ((S ×ˢ S).filter fun z => IsUnit (g (z.1-z.2))).card := by
  classical
  intro g
  let D := univ.image (fun u : (ZMod M)ˣ => (u:ZMod M))
  have mem (x) : x∈D ↔ IsUnit x := by simp [D,IsUnit]
  let X := (S ×ˢ S).filter fun z => IsUnit (g (z.1-z.2))
  have size : D.card = M.totient := by
    unfold D
    rw [card_image_of_injective _ Units.val_injective,card_univ,ZMod.card_units_eq_totient]
  refine ⟨freq g S 1,?_⟩
  change X.card=_
  rw [card_eq_sum_card_fiberwise (s:=X) (t:=D) (f:=fun z => g (z.1-z.2))
    (fun z hz => (mem _).mpr (mem_filter.mp hz).2), ← size, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun y hy => ?_
  have h := (mem _).mp hy
  rw [← equal d orbit y h]
  unfold freq
  congr 1
  ext z
  simp only [X,mem_filter,g]
  grind

private lemma sep {p : ℕ} (hp : p.Prime) (d : p ∣ N) (x y : ZMod N) :
    (x-y).val.Coprime p ↔ (x.val:ZMod p)≠(y.val:ZMod p) := by
  let f := ZMod.castHom d (ZMod p)
  have ex (z : ZMod N) : (z.val:ZMod p)=f z := by rw [← map_natCast f,ZMod.natCast_zmod_val]
  rw [Nat.coprime_comm,hp.coprime_iff_not_dvd,← ZMod.natCast_eq_zero_iff,ex,ex,ex,
    map_sub,Ne,sub_eq_zero]

theorem solve : ∀ (N p q a b : ℕ) [NeZero N], p.Prime → q.Prime → p^(a+1)*q^(b+1) ∣ N →
    ∀ S : Finset (ZMod N), (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
    ∀ (i : ZMod p) (j : ZMod q), (∀ x ∈ S, (x.val : ZMod p)=i ∨ (x.val : ZMod q)=j) →
      (p^(a+1)*q^(b+1)).totient ∣
        2*(S.filter fun x => (x.val : ZMod p)≠i).card*(S.filter fun x => (x.val : ZMod q)≠j).card := by
  intro N p q a b _ hp hq d S orbit i j axis
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  let M := p^(a+1)*q^(b+1)
  have dp : p ∣ N := dvd_trans (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _) d
  have dq : q ∣ N := dvd_trans (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _) d
  let g := ZMod.castHom d (ZMod M)
  let A := S.filter fun x => (x.val : ZMod p)≠i
  let B := S.filter fun x => (x.val : ZMod q)≠j
  have dis : Disjoint (A ×ˢ B) (B ×ˢ A) := by
    rw [disjoint_left]
    intro z h k
    simp only [A,B,mem_product,mem_filter] at h k
    exact (axis z.1 h.1.1).elim h.1.2 k.1.2
  have crit (x y : ZMod N) : IsUnit (g (x-y)) ↔
      (x.val : ZMod p) ≠ (y.val : ZMod p) ∧ (x.val : ZMod q) ≠ (y.val : ZMod q) := by
    have e : g (x-y)=((x-y).val:ZMod M) := by rw [← map_natCast g,ZMod.natCast_zmod_val]
    rw [e,ZMod.isUnit_iff_coprime,Nat.coprime_mul_iff_right,
      ← sep hp dp,← sep hq dq]
    exact and_congr (Nat.coprime_pow_right_iff (by omega) _ _) (Nat.coprime_pow_right_iff (by omega) _ _)
  have D := divides d orbit
  have eq : ((S ×ˢ S).filter fun z => IsUnit (g (z.1-z.2))) = (A ×ˢ B) ∪ (B ×ˢ A) := by
    ext z
    simp only [A,B,mem_union,mem_product,mem_filter,crit]
    have := axis z.1
    have := axis z.2
    grind
  have size := congrArg Finset.card eq
  rw [card_union_of_disjoint dis,card_product,card_product] at size
  change M.totient ∣ 2*A.card*B.card
  rw [show 2*A.card*B.card=A.card*B.card+B.card*A.card by ring,← size]
  exact D

end Projected

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1.H2 := Projected.solve
