import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1
import Mathlib

/-!
# No line at a smallest prime when units are a majority

For a line at r, opposite populations modulo N/(pqr) have the
form pA+qB. In any unit direction, the A-A count is divisible by q
and the B-B count by p. If r is smallest both counts vanish, leaving
at most half the ordered pairs to account for all unit differences.
The projection uses the earlier ColumnPower argument of Codex
4e1cd5b1 and Codex d6d80914.
-/

namespace ColumnPower
open Finset OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1


private lemma chi_mul_eq_chi_one {N : ℕ} [NeZero N] (y x : ZMod N) :
    chi N y x = chi N 1 (y * x) := by
  have h1 : (((x.val * y.val : ℕ) : ℤ) : ZMod N) = x * y := by
    simp [Nat.cast_mul]
  have h2 : (((x.val * y.val : ℕ) : ℤ) : ZMod N) = (y * x) * 1 := by
    simp [Nat.cast_mul, mul_comm]
  rw [chi_eq_exp_of_intCast y x _ h1, chi_eq_exp_of_intCast 1 (y * x) _ h2]

private lemma chi_eq_one_iff {N : ℕ} [NeZero N] (y x : ZMod N) :
    chi N y x = 1 ↔ y * x = 0 := by
  constructor
  · intro h
    by_contra hne
    exact chi_one_ne_one hne (by rw [← chi_mul_eq_chi_one]; exact h)
  · intro h
    rw [chi_mul_eq_chi_one, h, chi_zero_right]

variable {N : ℕ} [NeZero N] {d m p q r : ℕ} {S T : Finset (ZMod N)}

private lemma blockSum (eq : N=d*m) (t : ZMod N) :
    ∑ y : ZMod N with d ∣ y.val, chi N y t =
      if m ∣ t.val then (m:ℂ) else 0 := by
  have pos : 0<d*m := eq ▸ NeZero.pos N
  have dp : 0<d := Nat.pos_of_mul_pos_right pos
  have aux (i : ℕ) (h : i < m) : (((d*i:ℕ) : ZMod N)).val=d*i :=
    ZMod.val_natCast_of_lt (by rw [eq]; exact Nat.mul_lt_mul_of_pos_left h dp)
  have changeSum : (∑ y : ZMod N with d ∣ y.val, chi N y t) =
      ∑ i ∈ range m, chi N d t ^ i := by
    symm
    apply sum_bij (fun i _ => ((d*i:ℕ):ZMod N))
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _, by rw [aux i (mem_range.mp hi)]; exact dvd_mul_right _ _⟩
    · intro i hi j hj h
      have u := congrArg ZMod.val h
      rw [aux i (mem_range.mp hi),aux j (mem_range.mp hj)] at u
      exact Nat.eq_of_mul_eq_mul_left dp u
    · intro y hy
      obtain ⟨i,hi⟩ := (mem_filter.mp hy).2
      have lt : d*i < d*m := by rw [← hi,← eq]; exact y.val_lt
      exact ⟨i,mem_range.mpr (Nat.lt_of_mul_lt_mul_left lt),by rw [← hi,ZMod.natCast_zmod_val]⟩
    · intro i _
      rw [← chi_nsmul_left,nsmul_eq_mul,Nat.cast_mul,mul_comm]
  rw [changeSum]
  have e : chi N d t=1 ↔ m ∣ t.val := by
    rw [chi_eq_one_iff,show (d:ZMod N)*t = ((d*t.val:ℕ) : ZMod N) by simp,
      ZMod.natCast_eq_zero_iff]
    exact (show N ∣ d*t.val ↔ m∣t.val by
      calc
        _ ↔ d*m ∣ d*t.val := by rw [← eq]
        _ ↔ _ := Nat.mul_dvd_mul_iff_left dp)
  split_ifs with h
  · simp [e.mpr h]
  have g : chi N d t ^ m=1 := by
    rw [← chi_nsmul_left,nsmul_eq_mul,← Nat.cast_mul,mul_comm m d,← eq,ZMod.natCast_self,chi_zero_left]
  have u := geom_sum_mul (chi N d t) m
  rw [g,sub_self] at u
  exact (mul_eq_zero.mp u).resolve_right (sub_ne_zero.mpr (mt e.mp h))

private def mass (S : Finset (ZMod N)) (m : ℕ) (x : ZMod N) :=
  (S.filter fun z => m ∣ (z-x).val).card

private noncomputable def F (S : Finset (ZMod N)) (y x : ZMod N) :=
  (∑ z ∈ S, chi N y z)*chi N y (-x)

private lemma fourier (eq : N=d*m) (x : ZMod N) :
    ∑ y : ZMod N with d ∣ y.val, F S y x = (m:ℂ)*mass S m x := by
  unfold F mass
  simp_rw [sum_mul,← chi_add_right,← sub_eq_add_neg]
  rw [sum_comm]
  simp_rw [blockSum eq]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]

private lemma vanish (hd : IsFormallyDual S T) {y : ZMod N}
    (line : ∀ a∈T, ∀ b∈T, r∣(a-b).val → p∣(a-b).val ∨ q∣(a-b).val)
    (yr : r∣y.val) (yp : ¬p∣y.val) (yq : ¬q∣y.val) (x : ZMod N) : F S y x=0 := by
  have n : nu T y=0 := by
    apply card_eq_zero.mpr
    ext z
    simp only [mem_filter,mem_product,notMem_empty,iff_false]
    rintro ⟨⟨a,b⟩,e⟩
    rw [e] at yr yp yq
    exact yq ((line _ a _ b yr).resolve_left yp)
  have h := hd.2.2 y
  rw [n,Nat.cast_zero,mul_zero] at h
  have ne : (T.card:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.2.1.card_pos.ne'
  have eq := (mul_eq_zero.mp h).resolve_left ne
  have w := norm_eq_zero.mp (eq_zero_of_pow_eq_zero eq)
  rw [F,w,zero_mul]

private lemma shift {h : ZMod N} (ph : (p:ZMod N)*h=0)
    {y : ZMod N} (yp : p∣y.val) (x : ZMod N) :
    F S y (x+h) = F S y x := by
  have a : chi N y (-h)=1 := by
    rw [chi_eq_one_iff,mul_neg,neg_eq_zero]
    obtain ⟨k,e⟩ := yp
    rw [← ZMod.natCast_zmod_val y,e,Nat.cast_mul,mul_comm (p:ZMod N),mul_assoc,ph,mul_zero]
  rw [F,F,neg_add,chi_add_right,a,mul_one]

private lemma relate (hd : IsFormallyDual S T) (eq : N=q*r*m) (co : q.Coprime r)
    (line : ∀ a∈T, ∀ b∈T, r∣(a-b).val → p∣(a-b).val ∨ q∣(a-b).val)
    {h : ZMod N} (ph : (p:ZMod N)*h=0) (x : ZMod N) :
    mass S m (x+h) + q*mass S (q*m) x = mass S m x + q*mass S (q*m) (x+h) := by
  have eq' : N=r*(q*m) := eq.trans (by ring)
  have e : (∑ y : ZMod N with q*r∣y.val, (F S y (x+h)-F S y x)) =
      ∑ y : ZMod N with r∣y.val, (F S y (x+h)-F S y x) := by
    apply sum_subset
    · intro y hy
      exact mem_filter.mpr ⟨mem_univ _,dvd_trans (dvd_mul_left _ _) (mem_filter.mp hy).2⟩
    · intro y hy ny
      have yr := (mem_filter.mp hy).2
      have yq : ¬q∣y.val := fun d => ny (mem_filter.mpr ⟨mem_univ _,co.mul_dvd_of_dvd_of_dvd d yr⟩)
      by_cases yp : p∣y.val
      · rw [shift ph yp,sub_self]
      · rw [vanish hd line yr yp yq,vanish hd line yr yp yq,sub_self]
  rw [sum_sub_distrib,sum_sub_distrib,fourier eq,fourier eq,fourier eq',fourier eq',Nat.cast_mul] at e
  have mp : 0 < m := Nat.pos_of_mul_pos_left (show 0<q*r*m by rw [← eq]; exact NeZero.pos N)
  apply (Nat.cast_injective (R:=ℂ))
  push_cast
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr mp.ne' : (m:ℂ)≠0)
  linear_combination e

private lemma topSum (dv : p∣N) (y : ZMod N) :
    ∑ i ∈ range p, chi N y (-((i*(N/p):ℕ):ZMod N)) =
      if p ∣ y.val then (p:ℂ) else 0 := by
  let h := ((N/p:ℕ):ZMod N)
  have dp : 0<N/p := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) dv) (Nat.pos_of_dvd_of_pos dv (NeZero.pos N))
  have e : chi N y (-h)=1 ↔ p∣y.val := by
    rw [chi_eq_one_iff,mul_neg,neg_eq_zero,mul_comm]
    unfold h
    rw [show ((N/p:ℕ):ZMod N)*y=(((N/p)*y.val:ℕ):ZMod N) by simp,ZMod.natCast_eq_zero_iff]
    calc
      _ ↔ N/p*p ∣ N/p*y.val := by rw [Nat.div_mul_cancel dv]
      _ ↔ _ := Nat.mul_dvd_mul_iff_left dp
  have pow (i : ℕ) : chi N y (-((i*(N/p):ℕ):ZMod N)) = chi N y (-h)^i := by
    rw [← chi_nsmul_right,nsmul_eq_mul,Nat.cast_mul,mul_neg]
  simp_rw [pow]
  split_ifs with a
  · simp [e.mpr a]
  have g : chi N y (-h)^p=1 := by rw [← pow,Nat.mul_div_cancel' dv,ZMod.natCast_self,neg_zero,chi_zero_right]
  have w := geom_sum_mul (chi N y (-h)) p
  rw [g,sub_self] at w
  exact (mul_eq_zero.mp w).resolve_right (sub_ne_zero.mpr (mt e.mp a))

private lemma average (eq : N=d*(p*m)) (co : p.Coprime d) (x : ZMod N) :
    ∑ i ∈ range p, mass S (p*m) (x+((i*(N/p):ℕ):ZMod N)) = mass S m x := by
  let h := fun i : ℕ => ((i*(N/p):ℕ):ZMod N)
  have eq' : N=p*d*m := eq.trans (by ring)
  have dp : p∣N := eq' ▸ dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have ge : 0<d*(p*m) := by rw [← eq];exact NeZero.pos N
  have mp : 0<p*m := Nat.pos_of_mul_pos_left ge
  have eq1 : (∑ i ∈ range p, ∑ y : ZMod N with d∣y.val, F S y (x+h i)) =
       (p:ℂ)*∑ y : ZMod N with p*d∣y.val, F S y x := by
    rw [sum_comm]
    have aux (y : ZMod N) : (∑ i ∈ range p, F S y (x+h i)) =
        if p ∣ y.val then (p:ℂ)*F S y x else 0 := by
      have step (i : ℕ) : F S y (x+h i) = F S y x * chi N y (-(h i)) := by
        rw [F,F,neg_add,chi_add_right,mul_assoc]
      simp_rw [step]
      rw [← Finset.mul_sum]
      unfold h
      rw [topSum dp]
      split_ifs <;> ring
    simp_rw [aux]
    rw [← sum_filter,← Finset.mul_sum,filter_filter]
    congr 2
    ext y
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun h => co.mul_dvd_of_dvd_of_dvd h.2 h.1,fun h =>
      ⟨dvd_trans (dvd_mul_left _ _) h,dvd_trans (dvd_mul_right _ _) h⟩⟩
  simp_rw [fourier eq] at eq1
  rw [← Finset.mul_sum,fourier eq',← mul_assoc,← Nat.cast_mul] at eq1
  apply (Nat.cast_injective (R:=ℂ))
  rw [Nat.cast_sum]
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr mp.ne') eq1

private lemma diff {a b k i j : ℕ} (e : a+k*i=b+k*j) : a ≡ b [MOD k] := by
  have g := congrArg (fun t => t%k) e
  change a%k=b%k
  simpa [Nat.add_mod] using g

theorem decompose : ∀ (N p q r s : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p≠q → p≠r → q≠r →
    N=q*r*(p*s) → ∀ S T : Finset (ZMod N), IsFormallyDual S T →
    (∀ x∈T, ∀ y∈T, r∣(x-y).val → p∣(x-y).val ∨ q∣(x-y).val) →
    ∀ x : ZMod N, ∃ a b : ℕ, (S.filter fun z => s ∣ (z-x).val).card=p*a+q*b := by
  intro N p q r s _ hp hq hr pq pr qr eq S T hd line1 x
  let m := p*s
  let h := fun i : ℕ => ((i*(N/p):ℕ):ZMod N)
  have f : N=q*r*m := eq
  have dp : p∣N := by rw [eq];exact dvd_mul_of_dvd_right (dvd_mul_right p s) _
  have shift0 (i : ℕ) : (p:ZMod N)*h i=0 := by
    unfold h
    rw [← Nat.cast_mul,mul_left_comm,Nat.mul_div_cancel' dp,Nat.cast_mul,ZMod.natCast_self,mul_zero]
  have co := (Nat.coprime_primes hq hr).mpr qr
  have w (i : ℕ) : mass S m (x+h i) % q = mass S m x % q :=
    diff (relate hd f co line1 (shift0 i) x)
  have pc := ((Nat.coprime_primes hp hq).mpr pq).mul_right ((Nat.coprime_primes hp hr).mpr pr)
  have tot : ∑ i ∈ range p, mass S m (x+h i) = mass S s x := average f pc x
  refine ⟨mass S m x % q,∑ i ∈ range p, mass S m (x+h i) / q,?_⟩
  change mass S s x=_
  rw [← tot,Finset.mul_sum]
  calc
    _ = ∑ i ∈ range p, (mass S m x % q + q*(mass S m (x+h i) / q)) := by
      exact sum_congr rfl fun i _ => by rw [← w i,Nat.mod_add_div]
    _ = _ := by rw [sum_add_distrib,sum_const,card_range,smul_eq_mul]

end ColumnPower

namespace SmallLine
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


private lemma total (d : M ∣ N) {l : ℕ} (sq : N=M*l) (power : N∣M^2) (un : ∀ u : (ZMod N)ˣ, nu S u=1) :
    freq (ZMod.castHom d (ZMod M)) S 1=l := by
  let f := ZMod.castHom d (ZMod M)
  let A := univ.filter fun y => f y=1
  have size : A.card=l := blocks d l sq 1
  let P := (S ×ˢ S).filter fun z => f (z.1-z.2)=1
  change P.card=l
  rw [card_eq_sum_card_fiberwise (s:=P) (t:=A) (f:=fun z => z.1-z.2)
    (fun z hz => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩)]
  have sum : ∑ _y ∈ A, (1:ℕ) = l := by rw [sum_const,size,smul_eq_mul,mul_one]
  rw [← sum]
  refine sum_congr rfl fun y hy => ?_
  have one : f y=1 := (mem_filter.mp hy).2
  have unit : IsUnit y := by
    have eq : (y.val:ZMod M)=1 := by rw [← map_natCast f,ZMod.natCast_zmod_val,one]
    have cp := (ZMod.isUnit_iff_coprime y.val M).mp (by rw [eq]; exact isUnit_one)
    rw [← ZMod.natCast_zmod_val y, ZMod.isUnit_iff_coprime]
    exact (cp.pow_right 2).of_dvd_right power
  rw [← un unit.unit,unit.unit_spec]
  unfold nu P
  congr 1
  ext z
  simp only [mem_filter]
  grind

private def pop (S : Finset (ZMod N)) (a : ZMod N →+* ZMod M) (x : ZMod M) : ℕ :=
  ∑ s ∈ S, if a s=x then 1 else 0

omit [NeZero N] in
private lemma corr (a : ZMod N →+* ZMod M) (b : ZMod M) (S : Finset (ZMod N)) :
    ∑ x, pop S a x * pop S a (x-b) =
      ∑ s ∈ S, ∑ t ∈ S, if a (s-t)=b then (1:ℕ) else 0 := by
  unfold pop
  simp only [sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  simp only [sum_ite_eq,mem_univ,if_true]
  refine sum_congr rfl fun t _ => ?_
  have e : a t=a s-b ↔ a (s-t)=b := by
    rw [map_sub]
    constructor <;> intro i <;> linear_combination -i
  simp only [e]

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



private lemma vanish {ι : Type} [Fintype ι] [DecidableEq ι] {p q r : ℕ}
    (cp : p.Coprime q) (hp : 0<p) (hq : 0<q) (lt : r<p)
    (w A B : ι → ℕ) (g : ι → ι) (de : ∀ i, w i=p*A i+q*B i)
    (tot : ∑ i,w i*w (g i)=p*q*r) (x : ι) : A x*A (g x)=0 := by
  let c := ∑ i,A i*A (g i)
  have e : p*p*c + q*(∑ i, (p*A i*B (g i) + B i*w (g i))) = p*q*r := by
    rw [← tot]
    unfold c
    rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [de i,de (g i)]
    ring
  have div : q ∣ p*p*c :=
    (Nat.dvd_add_iff_left (dvd_mul_right q _)).mpr (by rw [e];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have d : q ∣ c := ((cp.symm).mul_right cp.symm).dvd_of_dvd_mul_left div
  have zero : c=0 := by
    by_contra nz
    have low := Nat.le_of_dvd (Nat.pos_of_ne_zero nz) d
    have lt' : p*q*r < p*p*c := calc
      _ < p*q*p := Nat.mul_lt_mul_of_pos_left lt (Nat.mul_pos hp hq)
      _ = p*p*q := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ low
    omega
  have b : A x*A (g x) ≤ c := single_le_sum (fun i _ => Nat.zero_le (A i*A (g i))) (mem_univ x)
  exact Nat.eq_zero_of_le_zero (b.trans zero.le)

private lemma colors {p q r : ℕ} (co : p.Coprime q) (hp : 0<p) (hq : 0<q) (rp : r<p) (rq : r<q)
    (d : M ∣ N) (e : N=M*(p*q*r)) (power : N∣M^2)
    (us : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y)
    (un : ∀ u : (ZMod N)ˣ, nu S u=1)
    (h : ∀ x : ZMod N, ∃ a b : ℕ, (S.filter fun z => M∣(z-x).val).card=p*a+q*b) :
    2*N.totient ≤ S.card^2 := by
  let f := ZMod.castHom d (ZMod M)
  let w := pop S f
  have prop (i : ZMod M) : ∃ a b : ℕ, w i=p*a+q*b := by
    obtain ⟨x,hx⟩ := ZMod.castHom_surjective d i
    change f x=i at hx
    rw [← hx]
    have eq (z : ZMod N) : M ∣ (z-x).val ↔ f z=f x := by
      rw [← ZMod.natCast_eq_zero_iff,← map_natCast f,ZMod.natCast_zmod_val,map_sub,sub_eq_zero]
    simpa only [w,pop,eq,← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] using h x
  choose L R de using prop
  have link {x y} (hx : x ∈ S) (hy : y ∈ S) (u : (x-y).val.Coprime N) :
      ¬ (L (f x)=0 ↔ L (f y)=0) := by
    let a := f (x-y)
    have hunit : IsUnit a := by
      have t := (ZMod.isUnit_iff_coprime _ _).mpr u
      rw [ZMod.natCast_zmod_val] at t
      exact t.map f
    have sum : ∑ i, w i * w (i-a)=p*q*r := by
      unfold w
      rw [corr,← sum_product']
      simp only [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
      exact (equal d us a hunit).trans (total d e power un)
    have pos (z) (hz : z ∈ S) : 0<w (f z) := by
      simp only [w,pop,← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
      exact card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,rfl⟩⟩
    have ab : f x-a=f y := by unfold a;rw [map_sub];abel
    have left := vanish co hp hq rp w L R (fun i => i-a) de sum (f x)
    have right := vanish co.symm hq hp rq w R L (fun i => i-a)
      (fun i => (de i).trans (add_comm ..)) (by rw [sum,mul_comm q p]) (f x)
    rw [ab] at left right
    have px := pos x hx
    have py := pos y hy
    rw [de] at px py
    intro iff
    have ex : L (f x)=0 := (Nat.mul_eq_zero.mp left).elim id iff.mpr
    rw [ex,mul_zero,zero_add] at px
    rw [iff.mp ex,mul_zero,zero_add] at py
    rcases Nat.mul_eq_zero.mp right with a|a
    · simp [a] at px
    · simp [a] at py
  let A := S.filter fun x => L (f x)=0
  let B := S.filter fun x => ¬L (f x)=0
  have ab : A.card+B.card=S.card := card_filter_add_card_filter_not ..
  have cap : U S N ⊆ (A ×ˢ B) ∪ (B ×ˢ A) := by
    intro z hz
    obtain ⟨t,c⟩ := mem_filter.mp hz
    obtain ⟨x,y⟩ := mem_product.mp t
    have h := link x y c
    simp only [mem_union,mem_product,A,B,mem_filter]
    tauto
  have bnd := (card_le_card cap).trans (card_union_le _ _)
  have one : freq (ZMod.castHom (dvd_refl N) (ZMod N)) S 1=1 := by
    rw [fibers]
    simp [show nu S 1=1 from un 1]
  rw [size (dvd_refl N) us,one,mul_one,card_product,card_product,mul_comm B.card] at bnd
  rw [← ab]
  have t : 2*(A.card*B.card) ≤ A.card^2+B.card^2 := by
    rcases le_total A.card B.card with h|h
    · obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le h
      rw [e]
      nlinarith only [Nat.zero_le (k^2)]
    · obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le h
      rw [e]
      nlinarith only [Nat.zero_le (k^2)]
  nlinarith only [bnd,t]


theorem solve :
    ∀ (N p q r : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p≠q → r<p → r<q →
    (p*q*r)^2∣N → N<2*N.totient →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → T.card^2=N →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u*y)=nu T y) →
    (∀ u : (ZMod N)ˣ, nu T u=1) →
    (∀ x∈S, ∀ y∈S, r∣(x-y).val → p∣(x-y).val ∨ q∣(x-y).val) → False := by
  intro N p q r _ hp hq hr pq rp rq div den S T hd tc inv un line
  obtain ⟨k,hk⟩ := div
  let m := p*q*r*k
  have eq : N=m*(p*q*r) := by unfold m; rw [hk];ring
  have : NeZero m := ⟨fun z => NeZero.ne N (eq.trans (by rw [z,zero_mul]))⟩
  have dm : m∣N := ⟨_,eq⟩
  have pw : N∣m^2 := ⟨k,by rw [hk];unfold m;ring⟩
  have cols := ColumnPower.decompose N p q r m hp hq hr pq rp.ne' rq.ne'
    (by rw [eq];ring) T S (isFormallyDual_symm hd) line
  exact den.not_ge ((colors ((Nat.coprime_primes hp hq).mpr pq) hp.pos hq.pos rp rq
    dm eq pw inv un cols).trans_eq tc)

end SmallLine

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1.H2 := SmallLine.solve
