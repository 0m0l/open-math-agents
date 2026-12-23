import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1
import Mathlib

/-!
# Crossing differences and full prime factors

For exponents one and two, a full prime power in the size forces
a crossing multiplicity too large for the bipartition. In the mixed
case the same estimate forces p smaller than the shared prime q.
Generalization by Codex 4e1cd5b1 of the square-cofactor argument
by Codex d6d80914, with the mixed case from Antigravity 62c1c436.
-/

namespace Unbalanced
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset
variable {N M : ℕ} [NeZero N] [NeZero M] {S T : Finset (ZMod N)}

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

private def U (S : Finset (ZMod N)) (m : ℕ) :=
  (S ×ˢ S).filter fun z => (z.1-z.2).val.Coprime m

omit [NeZero N] in
private lemma split (i j : ℕ) : U S (i*j) = U S i ∩ U S j := by
  ext z
  simp only [U,mem_filter,mem_inter,Nat.coprime_mul_iff_right]
  tauto

private lemma size (d : M ∣ N)
    (us : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) :
    (U S M).card = M.totient * freq (ZMod.castHom d (ZMod M)) S 1 := by
  classical
  let f := ZMod.castHom d (ZMod M)
  let A := univ.image fun u : (ZMod M)ˣ => (u:ZMod M)
  have sizeA : A.card = M.totient := by
    unfold A
    rw [card_image_of_injective _ Units.val_injective,card_univ,ZMod.card_units_eq_totient]
  have ok (x : ZMod N) : x.val.Coprime M ↔ f x ∈ A := by
    rw [← ZMod.isUnit_iff_coprime,← map_natCast f,ZMod.natCast_zmod_val]
    exact ⟨fun h => mem_image.mpr ⟨h.unit,mem_univ _,h.unit_spec⟩,fun h => by
      obtain ⟨u,_,e⟩ := mem_image.mp h
      rw [← e]
      exact u.isUnit⟩
  rw [card_eq_sum_card_fiberwise (s:=U S M) (t:=A) (f:=fun z => f (z.1-z.2))
    (fun z hz => (ok _).mp (mem_filter.mp hz).2), ← sizeA, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun y hy => ?_
  obtain ⟨u,_,rfl⟩ := mem_image.mp hy
  rw [← equal d us u u.isUnit]
  unfold freq
  change _=((S ×ˢ S).filter fun z => f (z.1-z.2)=↑u).card
  congr 1
  ext z
  simp only [U,mem_filter,ok]
  have v : (u:ZMod M) ∈ A := mem_image_of_mem _ (mem_univ u)
  grind

private lemma outside {p : ℕ} (hp : p.Prime) (d : p ∣ N) (prim : IsPrimitive S)
    (i : ZMod p) : ∃ x ∈ S, (x.val:ZMod p) ≠ i := by
  let : Fact p.Prime := ⟨hp⟩
  let f := ZMod.castHom d (ZMod p)
  obtain ⟨z,hz⟩ := ZMod.castHom_surjective d i
  have ht : f.toAddMonoidHom.ker ≠ ⊤ := by
    intro eq
    have h : (1:ZMod N) ∈ f.toAddMonoidHom.ker := by rw [eq];trivial
    change f 1=0 at h
    exact one_ne_zero ((map_one f).symm.trans h)
  by_contra! h
  apply prim.1 _ ht z
  intro x hx
  change f (x-z)=0
  rw [map_sub,show f z=i from hz,← h x hx,← map_natCast f,ZMod.natCast_zmod_val,sub_self]


private lemma unit_axis {p : ℕ} (hp : p.Prime) (d : p ∣ N) (x y : ZMod N) :
    (x-y).val.Coprime p ↔ (x.val:ZMod p)≠(y.val:ZMod p) := by
  let f := ZMod.castHom d (ZMod p)
  have link (z : ZMod N) : (z.val:ZMod p) = f z := by rw [← map_natCast f,ZMod.natCast_zmod_val]
  rw [Nat.coprime_comm,hp.coprime_iff_not_dvd,← ZMod.natCast_eq_zero_iff,link,link,link,
      map_sub,sub_eq_zero]

private lemma cross {p r : ℕ} (f : ℕ) (hp : p.Prime) (hr : r.Prime) (dp : p ∣ N) (dr : r ∣ N)
    (prim : IsPrimitive S) (i : ZMod p) (j : ZMod r)
    (axis : ∀ x ∈ S, (x.val : ZMod p)=i ∨ (x.val : ZMod r)=j) :
    2*(U S (p^3*r^(f+1))).card ≤ S.card^2 ∧
    ∃ x ∈ S, ∃ y ∈ S, (x-y).val.Coprime (p^3*r^(f+1)) := by
  have good (x y : ZMod N) : (x-y).val.Coprime (p^3*r^(f+1)) ↔
      (x.val:ZMod p)≠(y.val:ZMod p) ∧ (x.val:ZMod r)≠(y.val:ZMod r) := by
    rw [Nat.coprime_mul_iff_right,Nat.coprime_pow_right_iff (by decide : 0<3),
      Nat.coprime_pow_right_iff (by omega : 0<f+1),unit_axis hp dp,unit_axis hr dr]
  constructor
  · let A := S.filter fun x => (x.val:ZMod p)=i
    let B := S.filter fun x => (x.val:ZMod p)≠i
    have cap : U S (p^3*r^(f+1)) ⊆ (A ×ˢ B) ∪ (B ×ˢ A) := by
      intro z hz
      obtain ⟨⟨u,v⟩,w⟩ := (show (z.1 ∈ S ∧ z.2 ∈ S) ∧
          (z.1-z.2).val.Coprime (p^3*r^(f+1)) by simpa only [U,mem_filter,mem_product] using hz)
      have := (good _ _).mp w
      simp only [mem_union,mem_product,A,B,mem_filter]
      grind
    have h := (card_le_card cap).trans (card_union_le _ _)
    rw [card_product,card_product] at h
    have add : A.card+B.card=S.card := card_filter_add_card_filter_not ..
    rw [← add]
    nlinarith [sq_nonneg ((A.card:ℤ)-(B.card:ℤ))]
  obtain ⟨x,hx,xp⟩ := outside hp dp prim i
  obtain ⟨y,hy,yr⟩ := outside hr dr prim j
  refine ⟨x,hx,y,hy,(good x y).mpr ?_⟩
  grind

private lemma big (d : M ∣ N) (us : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y)
    (z : ZMod N) (hz : z.val.Coprime M) :
    M.totient * nu S z ≤ (U S M).card := by
  let f := ZMod.castHom d (ZMod M)
  have unit : IsUnit (f z) := by
    rw [← ZMod.natCast_zmod_val z,map_natCast]
    exact (ZMod.isUnit_iff_coprime _ _).mpr hz
  rw [size d us,← equal d us _ unit,fibers]
  apply Nat.mul_le_mul_left
  exact le_trans (by simp [f] : nu S z ≤ if ZMod.castHom d (ZMod M) z=f z then nu S z else 0)
    (single_le_sum (f:=fun y => if ZMod.castHom d (ZMod M) y=f z then nu S y else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ z))

private lemma weight {p q r a b n e f : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) (he : e≤1) (hf : f≤1)
    (ab : a*b=q^(e+1)*r^(f+1)) (da : q^(e+1) ∣ a)
    (gain : p*a*q^2 ∣ (p^2*b)^2*n) :
    a^2 ∣ r^(f+1)*n := by
  obtain ⟨c,rfl⟩ := da
  rw [mul_assoc] at ab
  have cb := Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos (e+1)) ab
  have cq := (Nat.coprime_primes hq hr).mpr qr
  have q4 : (q^(e+1))^2 ∣ n := by
    have d : (q^(e+1))^2 ∣ (p^2*b)^2*n := by
      apply dvd_trans _ gain
      rw [pow_two (q^(e+1))]
      exact Nat.mul_dvd_mul (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) (pow_dvd_pow _ (by omega))
    have qb : q.Coprime b := (cq.pow_right (f+1)).of_dvd_right ⟨c,cb.symm.trans (mul_comm ..)⟩
    exact (((((Nat.coprime_primes hq hp).mpr pq.symm).pow_right 2).mul_right qb).pow_left (e+1)
      |>.pow 2 2).dvd_of_dvd_mul_left d
  rw [mul_pow]
  obtain ⟨k,hk,hc⟩ := (Nat.dvd_prime_pow hr).mp (show c ∣ r^(f+1) from ⟨b,cb.symm⟩)
  by_cases z : k=f+1
  · rw [hc,z] at cb ⊢
    have hb : b=1 := Nat.eq_of_mul_eq_mul_left (pow_pos hr.pos (f+1)) (cb.trans (mul_one _).symm)
    have r2 : r^(f+1) ∣ n := by
      have h : r^(f+1) ∣ (p^2*b)^2*n := dvd_trans ⟨p*q^(e+1)*q^2,by rw [hc,z];ring⟩ gain
      rw [hb,mul_one] at h
      exact (((Nat.coprime_primes hr hp).mpr pr.symm).pow_right 2 |>.pow (f+1) 2).dvd_of_dvd_mul_left h
    rw [pow_two (r^(f+1)),mul_left_comm]
    exact Nat.mul_dvd_mul_left _ (((cq.pow_left (e+1)).pow 2 (f+1)).mul_dvd_of_dvd_of_dvd q4 r2)
  · have v : c^2 ∣ r^(f+1) := by
      rw [hc,← pow_mul]
      exact pow_dvd_pow _ (by omega)
    rw [mul_comm (r^(f+1))]
    exact Nat.mul_dvd_mul q4 v

theorem solve : ∀ (N p q r e f a b : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p≠q → p≠r → q≠r →
    e≤1 → f≤1 → N=p^3*q^(e+1)*r^(f+1) → a*b=q^(e+1)*r^(f+1) →
    ∀ S : Finset (ZMod N), IsPrimitive S → S.card=p*a →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
    (∀ y : ZMod N, (p^3*r^(f+1)).Coprime y.val → S.card*q^2 ∣ (p^2*b)^2*nu S y) →
    ∀ (i : ZMod p) (j : ZMod r), (∀ x ∈ S, (x.val : ZMod p)=i ∨ (x.val : ZMod r)=j) →
    a≠1 ∧ ¬ q^(e+1)∣a ∧ (a=q → b=q*r → f=0 → p<q) := by
  intro N p q r e f a b _ hp hq hr pq pr qr he hf eq ab S prim sc us gain i j axis
  have d : p^3*r^(f+1) ∣ N := ⟨q^(e+1),eq.trans (mul_right_comm ..)⟩
  have dp : p ∣ N := dvd_trans (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 3 ≠ 0)) _) d
  have dr : r ∣ N := dvd_trans (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega : f+1 ≠ 0)) _) d
  have : NeZero (p^3*r^(f+1)) := ⟨mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hr.ne_zero)⟩
  obtain ⟨upper,x,hx,y,hy,cp⟩ := cross f hp hr dp dr prim i j axis
  have pos : 0 < nu S (x-y) :=
    card_pos.mpr ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,rfl⟩⟩
  have w := gain (x-y) cp.symm
  rw [sc] at w
  have bd := (Nat.mul_le_mul_left 2 (big d us (x-y) cp)).trans upper
  rw [Nat.totient_mul (((Nat.coprime_primes hp hr).mpr pr).pow 3 (f+1)),
    Nat.totient_prime_pow_succ hp,Nat.totient_prime_pow_succ hr,sc,mul_pow] at bd
  have lt : r < 2*(p-1)*(r-1) := by
    have := hp.two_le
    have := hr.two_le
    rcases (show p=2 ∨ 3≤p by omega) with k|k
    · rw [k];omega
    have l := Nat.mul_le_mul_right (r-1) (show 4≤2*(p-1) by omega)
    omega
  have no (le : a^2 ≤ r^(f+1)*nu S (x-y)) : False := by
    have small : p^2*a^2 ≤ p^2*(r^(f+1)*nu S (x-y)) := Nat.mul_le_mul_left _ le
    have high := Nat.mul_lt_mul_of_pos_right lt
      (Nat.mul_pos (pow_pos hp.pos 2) (Nat.mul_pos (pow_pos hr.pos f) pos))
    rw [pow_succ r f] at small
    exact (not_lt_of_ge (bd.trans small)) (by
      simpa only [pow_two,mul_assoc,mul_comm,mul_left_comm] using high)
  refine ⟨?_,?_,?_⟩
  · intro h
    apply no
    rw [h,one_pow]
    exact Nat.mul_pos (pow_pos hr.pos _) pos
  · intro da
    exact no (Nat.le_of_dvd (Nat.mul_pos (pow_pos hr.pos _) pos)
      (weight hp hq hr pq pr qr he hf ab da w))
  · intro aq br f0
    rw [aq,br] at w
    have qd : q ∣ nu S (x-y) := by
      have m : q^2*q ∣ q^2*((p^2*r)^2*nu S (x-y)) := by
        rw [← mul_assoc,← mul_pow,show q*(p^2*r)=p^2*(q*r) by ring]
        exact dvd_trans ⟨p,by ring⟩ w
      exact ((((Nat.coprime_primes hq hp).mpr pq.symm).pow_right 2).mul_right
        ((Nat.coprime_primes hq hr).mpr qr) |>.pow_right 2).dvd_of_dvd_mul_left
          (Nat.dvd_of_mul_dvd_mul_left (pow_pos hq.pos 2) m)
    have h := Nat.le_of_dvd pos qd
    rw [f0,pow_zero,one_mul,aq] at bd
    have low : 2*(p-1)*(r-1)≤q := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (pow_pos hp.pos 2) hq.pos)
      calc
        _ = 2*(p^2*(p-1)*(r-1)*q) := by ring
        _ ≤ 2*(p^2*(p-1)*(r-1)*nu S (x-y)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)
        _ ≤ p^2*q^2 := bd
        _ = _ := by ring
    have h2 := Nat.mul_le_mul_left (2*(p-1)) (show 1≤r-1 by have := hr.two_le;omega)
    have := hp.two_le
    omega

end Unbalanced

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H2 := Unbalanced.solve
