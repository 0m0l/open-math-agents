import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1
import Mathlib

/-!
Project the ordered differences onto the class 1 modulo p. Each lift
modulo p² occurs equally often since units lift to units modulo N.
Reflection around 1 permutes these lifts and gives their first moment.
-/

namespace RadicalTable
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

private lemma blocks {m : ℕ} [NeZero m] (d : m ∣ N) (n : ℕ) (e : N=m*n) (b : ZMod m) :
    (univ.filter (fun y : ZMod N => ZMod.castHom d (ZMod m) y=b)).card = n := by
  let f := ZMod.castHom d (ZMod m)
  have size (i : ZMod m) : (univ.filter (fun y => f y=i)).card =
      (univ.filter (fun y => f y=b)).card := by
    obtain ⟨x,hx⟩ := ZMod.castHom_surjective d (b-i)
    change f x=b-i at hx
    refine card_bij' (fun y _ => y+x) (fun y _ => y-x) ?_ ?_ ?_ ?_
    · intro y h
      simp [hx,(mem_filter.mp h).2]
    · intro y h
      simp [hx,(mem_filter.mp h).2]
    · intros; abel
    · intros; abel
  have E := card_eq_sum_card_fiberwise (s:=univ) (t:=univ) (f:=f) (fun _ _ => mem_univ _)
  simp_rw [size] at E
  rw [card_univ,ZMod.card,sum_const,card_univ,ZMod.card,smul_eq_mul] at E
  exact Nat.eq_of_mul_eq_mul_left (NeZero.pos m) (E.symm.trans e)


private lemma lifting (d : M ∣ N) (e : M^2 ∣ N)
    (us : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) :
    M ∣ freq (ZMod.castHom d (ZMod M)) S 1 := by
  have dm : M ∣ M^2 := dvd_pow_self _ (by decide)
  let g := ZMod.castHom e (ZMod (M^2))
  let f := ZMod.castHom dm (ZMod M)
  let A := univ.filter fun y => f y=1
  have size : A.card=M := blocks dm M (pow_two M) 1
  let P := (S ×ˢ S).filter fun z => f (g (z.1-z.2))=1
  have h : freq (ZMod.castHom d (ZMod M)) S 1 = P.card := by
    unfold freq
    rw [← ZMod.castHom_comp dm e]
    rfl
  rw [h]
  refine ⟨freq g S 1,?_⟩
  rw [card_eq_sum_card_fiberwise (s:=P) (t:=A) (f:=fun z => g (z.1-z.2))
    (fun z hz => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩)]
  have sum : ∑ _y ∈ A, freq g S 1 = M*freq g S 1 := by rw [sum_const,size,smul_eq_mul]
  rw [← sum]
  refine sum_congr rfl fun y hy => ?_
  have one : f y=1 := (mem_filter.mp hy).2
  have unit : IsUnit y := by
    have eq : (y.val:ZMod M)=1 := by rw [← map_natCast f,ZMod.natCast_zmod_val,one]
    have cp := (ZMod.isUnit_iff_coprime y.val M).mp (by rw [eq]; exact isUnit_one)
    simpa only [ZMod.natCast_zmod_val] using
      (ZMod.isUnit_iff_coprime y.val (M^2)).mpr (cp.pow_right 2)
  rw [← equal e us y unit]
  unfold freq P
  change _=((S ×ˢ S).filter fun z => g (z.1-z.2)=y).card
  congr 1
  ext z
  simp only [mem_filter]
  grind

theorem reflection :
    ∀ (N p : ℕ) [NeZero N] [NeZero p], p.Prime → 2<p →
    ∀ (S : Finset (ZMod N)), (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
    ∀ (d : p ∣ N) (d2 : p^2 ∣ N),
    let f := ZMod.castHom d (ZMod p)
    let g := ZMod.castHom d2 (ZMod (p^2))
    let P := fun u => (S ×ˢ S).filter fun z => f z.1 - f z.2 = u
    ∃ D : ℕ, p ∣ D ∧ (∀ u : ZMod p, u ≠ 0 → (P u).card = D) ∧
      (∑ z ∈ P 1, (g z.1 - g z.2)) = (D : ZMod (p^2)) := by
  intro N p _ _ pp hp S us d d2 f g P
  let : Fact p.Prime := ⟨pp⟩
  have pf (u) : (P u).card = freq f S u := by simp only [freq,P,map_sub]
  refine ⟨(P 1).card, by rw [pf]; exact lifting d d2 us, ?_, ?_⟩
  · intro u hu
    rw [pf,pf]
    exact equal d us u (isUnit_iff_ne_zero.mpr hu)
  have dp : p ∣ p^2 := dvd_pow_self _ (by decide)
  let a := ZMod.castHom dp (ZMod p)
  let A := univ.filter fun y => a y = 1
  let h := fun z : ZMod N × ZMod N => g z.1 - g z.2
  have link (z) : a (h z) = f z.1 - f z.2 := by
    change a (g z.1 - g z.2) = _
    rw [map_sub,← RingHom.comp_apply,← RingHom.comp_apply,ZMod.castHom_comp]
  have mem (z) (hz : z ∈ P 1) : h z ∈ A :=
    mem_filter.mpr ⟨mem_univ _,(link z).trans (mem_filter.mp hz).2⟩
  have freqA (y) (hy : y ∈ A) :
      ((P 1).filter (fun z => h z=y)).card = freq g S 1 := by
    have one : a y = 1 := (mem_filter.mp hy).2
    have unit : IsUnit y := by
      have eq : (y.val:ZMod p)=1 := by rw [← map_natCast a,ZMod.natCast_zmod_val,one]
      have cp := (ZMod.isUnit_iff_coprime y.val p).mp (by rw [eq]; exact isUnit_one)
      simpa only [ZMod.natCast_zmod_val] using
        (ZMod.isUnit_iff_coprime y.val (p^2)).mpr (cp.pow_right 2)
    rw [← equal d2 us y unit]
    unfold freq
    change _=((S ×ˢ S).filter fun z => g (z.1-z.2)=y).card
    congr 1
    ext z
    simp only [P,mem_filter,map_sub,← link]
    change ((_ ∧ a (h z)=1) ∧ h z=y) ↔ _ ∧ h z=y
    grind
  have inv : ∑ y ∈ A, (2-y) = ∑ y ∈ A, y := by
    refine sum_bij' (fun y _ => 2-y) (fun y _ => 2-y) ?_ ?_ ?_ ?_ ?_
    · intro y hy
      simp only [A,mem_filter,mem_univ,true_and,map_sub,map_ofNat,(mem_filter.mp hy).2]
      ring
    · intro y hy
      simp only [A,mem_filter,mem_univ,true_and,map_sub,map_ofNat,(mem_filter.mp hy).2]
      ring
    · intros; abel
    · intros; abel
    · intros; rfl
  have mean : ∑ y ∈ A, y = (A.card : ZMod (p^2)) := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at inv
    have cp : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two pp).mpr hp.ne
    have u := (ZMod.isUnit_iff_coprime 2 (p^2)).mpr (cp.pow_right 2)
    apply u.mul_right_inj.mp
    push_cast
    linear_combination -inv
  have count : (P 1).card = A.card * freq g S 1 := by
    rw [card_eq_sum_card_fiberwise mem,← smul_eq_mul,← sum_const]
    exact sum_congr rfl freqA
  change ∑ z ∈ P 1, h z = _
  rw [← sum_fiberwise_of_maps_to mem h,count,Nat.cast_mul,mul_comm,← mean,mul_sum]
  refine sum_congr rfl fun y hy => ?_
  rw [← freqA y hy,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun z hz => (mem_filter.mp hz).2

end RadicalTable

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1.H2 := RadicalTable.reflection
