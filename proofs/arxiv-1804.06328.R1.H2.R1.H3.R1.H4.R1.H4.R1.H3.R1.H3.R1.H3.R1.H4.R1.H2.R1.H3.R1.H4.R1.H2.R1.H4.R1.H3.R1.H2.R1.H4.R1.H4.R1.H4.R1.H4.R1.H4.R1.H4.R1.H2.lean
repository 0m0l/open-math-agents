import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
# Excluding two line directions for a higher prime power

The mixed Fourier projections of Codex 4e1cd5b1 imply that each cell
population is divisible by p or qr. Cells outside the first class
are closed under the top q shift. Unit differences must cross between
the two classes. Comparing the resulting bipartite bound with the
prime projection count leaves only a self-conjugate exceptional case.

Joint research of Codex d6d80914 and 4e1cd5b1.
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

private lemma cap (eq : N=d*m) (x : ZMod N) : mass S m x ≤ d := by
  unfold mass
  rw [← card_range d]
  apply card_le_card_of_injOn (fun z => (z-x).val/m)
  · intro z _
    rw [mem_coe,mem_range]
    exact Nat.div_lt_of_lt_mul (by rw [mul_comm,← eq]; exact (z-x).val_lt)
  · intro z hz y hy e
    have g : (z-x).val/m=(y-x).val/m := e
    have dz := (mem_filter.mp hz).2
    have dy := (mem_filter.mp hy).2
    exact sub_left_inj.mp (ZMod.val_injective N ((Nat.div_mul_cancel dz).symm.trans
      ((congrArg (fun t => t*m) g).trans (Nat.div_mul_cancel dy))))

private lemma diff {a b k i j : ℕ} (e : a+k*i=b+k*j) : a ≡ b [MOD k] := by
  have g := congrArg (fun t => t%k) e
  change a%k=b%k
  simpa [Nat.add_mod] using g

theorem solve : ∀ (N p q r s : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p≠q → p≠r → q≠r →
    N=q*r*(p*s) → ∀ S T : Finset (ZMod N), IsFormallyDual S T →
    (∀ x∈T, ∀ y∈T, r∣(x-y).val → p∣(x-y).val ∨ q∣(x-y).val) →
    (∀ x∈T, ∀ y∈T, q∣(x-y).val → p∣(x-y).val ∨ r∣(x-y).val) →
    ∀ x : ZMod N, let w := (S.filter fun z => s ∣ (z-x).val).card
      p∣w ∨ (q*r∣w ∧ (x ∈ S → x+((N/q:ℕ):ZMod N) ∈ S)) := by
  intro N p q r s _ hp hq hr pq pr qr eq S T hd line1 line2 x
  let m := p*s
  let h := fun i : ℕ => ((i*(N/p):ℕ):ZMod N)
  have f : N=q*r*m := eq
  have dp : p∣N := by rw [eq];exact dvd_mul_of_dvd_right (dvd_mul_right p s) _
  have shift0 (i : ℕ) : (p:ZMod N)*h i=0 := by
    unfold h
    rw [← Nat.cast_mul,mul_left_comm,Nat.mul_div_cancel' dp,Nat.cast_mul,ZMod.natCast_self,mul_zero]
  have co := (Nat.coprime_primes hq hr).mpr qr
  have w (i : ℕ) : mass S m (x+h i) ≡ mass S m x [MOD q*r] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul co).mp
    exact ⟨diff (relate hd f co line1 (shift0 i) x),
      diff (relate hd (show N=r*q*m by rw [mul_comm r q];exact f) co.symm line2 (shift0 i) x)⟩
  have pc := ((Nat.coprime_primes hp hq).mpr pq).mul_right ((Nat.coprime_primes hp hr).mpr pr)
  have tot : ∑ i ∈ range p, mass S m (x+h i) = mass S s x := average f pc x
  change p∣mass S s x ∨ (q*r∣mass S s x ∧ _)
  rw [← tot]
  by_cases zero : q*r ∣ mass S m x
  · right
    refine ⟨?_,?_⟩
    swap
    · intro hx
      have pos : 0 < mass S m x := card_pos.mpr
        ⟨x,mem_filter.mpr ⟨hx,by rw [sub_self,ZMod.val_zero];exact dvd_zero _⟩⟩
      have full := Nat.le_of_dvd pos zero
      let z := x + ((N/q:ℕ):ZMod N)
      have dz : m ∣ (z-x).val := by
        have h : N/q=r*m := by rw [f,mul_assoc,Nat.mul_div_cancel_left _ hq.pos]
        rw [show z-x=((N/q:ℕ):ZMod N) by unfold z;abel,ZMod.val_natCast]
        exact (Nat.dvd_mod_iff (show m∣N from ⟨_,f.trans (mul_comm ..)⟩)).mpr
          (by rw [h];exact dvd_mul_left _ _)
      by_contra miss
      have top : mass (insert z S) m x ≤ q*r := cap f x
      have eq : mass (insert z S) m x = mass S m x + 1 := by
        unfold mass
        rw [filter_insert,if_pos dz,card_insert_of_notMem]
        exact fun h => miss (mem_filter.mp h).1
      omega
    apply dvd_sum
    intro i _
    exact Nat.dvd_of_mod_eq_zero (Eq.trans (show mass S m (x+h i) % (q*r) = mass S m x % (q*r) from w i) (Nat.mod_eq_zero_of_dvd zero))
  left
  have small : mass S m x < q*r :=
    lt_of_le_of_ne (cap f x) (fun e => zero (e.symm ▸ dvd_rfl))
  have same (i : ℕ) (_ : i ∈ range p) : mass S m (x+h i)=mass S m x := by
    have e : mass S m (x+h i) ≤ q*r := cap f _
    have a : mass S m (x+h i) % (q*r)=mass S m x := Eq.trans (show mass S m (x+h i) % (q*r) = mass S m x % (q*r) from w i) (Nat.mod_eq_of_lt small)
    have ne : mass S m (x+h i) ≠ q*r := by
      intro E
      rw [E,Nat.mod_self] at a
      exact zero (by rw [← a];exact dvd_zero _)
    exact (Nat.mod_eq_of_lt (lt_of_le_of_ne e ne)).symm.trans a
  rw [sum_const_nat same,card_range]
  exact dvd_mul_right _ _


end ColumnPower
namespace PowerSingle
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset
variable {N M : ℕ} [NeZero N] [NeZero M] {S T : Finset (ZMod N)}

private def freq (g : ZMod N →+* ZMod M) (S : Finset (ZMod N)) (t : ZMod M) : ℕ :=
  ((S ×ˢ S).filter fun z => g (z.1-z.2)=t).card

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

private lemma wave (d : M ∣ N) (t : ZMod M) (y : ZMod N) :
    chi N ((N/M*t.val:ℕ):ZMod N) y = chi M t (ZMod.castHom d (ZMod M) y) := by
  let f := ZMod.castHom d (ZMod M)
  have link : (y.val:ZMod M)=f y := by rw [← map_natCast f,ZMod.natCast_zmod_val]
  have z : ((↑(y.val*t.val:ℕ):ℤ):ZMod M) = f y*t := by
    rw [Int.cast_natCast,Nat.cast_mul,link,ZMod.natCast_zmod_val]
  let L : ℕ := N/M
  rw [chi_eq_exp_of_intCast _ _ ((↑(y.val*(L*t.val)):ℤ)) (by simp only [Int.cast_mul,Int.cast_natCast,Nat.cast_mul,ZMod.natCast_zmod_val,L]),chi_eq_exp_of_intCast t _ _ z]
  have pn := NeZero.pos N
  have pm := NeZero.pos M
  have e : (N:ℂ)=↑(N/M:ℕ)*(M:ℂ) := by exact_mod_cast (Nat.div_mul_cancel d).symm
  have div : 0 < N/M := Nat.div_pos (Nat.le_of_dvd pn d) pm
  push_cast
  congr 1
  rw [e]
  unfold L
  have nz : ((N/M:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr div.ne'
  field_simp


omit [NeZero N] in
private lemma inv (f : ZMod N →+* ZMod M) (x : ZMod M) :
    (M:ℂ)*pop S f x =
      ∑ j : ZMod M, (∑ u ∈ S, chi M j (f u)) * chi M j (-x) := by
  simp_rw [sum_mul,← chi_add_right]
  rw [sum_comm]
  simp_rw [sum_chi_eq,← sub_eq_add_neg,sub_eq_zero]
  rw [pop,Nat.cast_sum,Finset.mul_sum]
  exact sum_congr rfl fun u _ => by split <;> simp

private lemma vanish (hd : IsFormallyDual S T) {k p : ℕ} (co : p.Coprime k)
    (no : ∀ x ∈ T, ∀ y ∈ T, k ∣ (x-y).val → p ∣ (x-y).val)
    (d : M ∣ N) (e : N=k*M) (j : ZMod M) (hj : ¬ p ∣ j.val) :
    ∑ u ∈ S, chi M j (ZMod.castHom d (ZMod M) u)=0 := by
  let z := ((N/M*j.val:ℕ):ZMod N)
  have kp : 0 < k := Nat.pos_of_ne_zero (fun h => by
    rw [h,zero_mul] at e; exact NeZero.ne N e)
  have zv : z.val=k*j.val := by
    rw [show z=((k*j.val:ℕ):ZMod N) by
      unfold z
      rw [show N/M=k by rw [e,Nat.mul_div_cancel _ (NeZero.pos M)]]]
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by rw [e];exact Nat.mul_lt_mul_of_pos_left j.val_lt kp)]
  have v : nu T z = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro w hw
    obtain ⟨h,hz⟩ := mem_filter.mp hw
    obtain ⟨a,b⟩ := mem_product.mp h
    have q := no _ a _ b
    rw [← hz,zv] at q
    exact hj (co.dvd_of_dvd_mul_left (q (dvd_mul_right _ _)))
  have h := hd.2.2 z
  rw [v,Nat.cast_zero,mul_zero] at h
  have t := (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hd.2.1.card_pos.ne')
  have zf := norm_eq_zero.mp (eq_zero_of_pow_eq_zero t)
  exact (sum_congr rfl (fun u _ => (wave d j u).symm)).trans zf

private lemma flat {p m : ℕ} [NeZero m] (d : m ∣ M) (e : M=m*p)
    {x y : ZMod M} (h : ZMod.castHom d (ZMod m) x=ZMod.castHom d (ZMod m) y)
    (j : ZMod M) (hj : p ∣ j.val) : chi M j (-x)=chi M j (-y) := by
  let a := ZMod.castHom d (ZMod m)
  have dv : m ∣ (y-x).val := by
    rw [← ZMod.natCast_eq_zero_iff,← map_natCast a,ZMod.natCast_zmod_val,map_sub]
    exact sub_eq_zero.mpr h.symm
  have z : (y-x)*j=0 := by
    conv => lhs; lhs; rw [← ZMod.natCast_zmod_val (y-x)]
    conv => lhs; rhs; rw [← ZMod.natCast_zmod_val j]
    rw [← Nat.cast_mul,ZMod.natCast_eq_zero_iff]
    exact (dvd_of_eq e).trans (Nat.mul_dvd_mul dv hj)
  have u : chi M j (y-x)=1 := by
    rw [chi_eq_exp_of_intCast j _ 0 (by rw [Int.cast_zero,z])]
    simp
  conv => lhs; arg 3; rw [show -x = -y+(y-x) by abel]
  rw [chi_add_right,u,mul_one]

private lemma uniform {p k m : ℕ} [NeZero m] (hd : IsFormallyDual S T) (co : p.Coprime k)
    (no : ∀ x ∈ T, ∀ y ∈ T, k ∣ (x-y).val → p ∣ (x-y).val)
    (d : M ∣ N) (e : N=k*M) (b : m ∣ M) (l : M=m*p) (r : m ∣ N) (i : ZMod m) :
    p ∣ pop S (ZMod.castHom r (ZMod m)) i := by
  let g := ZMod.castHom d (ZMod M)
  let a := ZMod.castHom b (ZMod m)
  let A := univ.filter (fun y => a y=i)
  have size : A.card=p := blocks b p l i
  obtain ⟨x,hx⟩ := ZMod.castHom_surjective b i
  have eq (y : ZMod M) (hy : y ∈ A) : pop S g y = pop S g x := by
    have H : a y=a x := (mem_filter.mp hy).2.trans hx.symm
    apply Nat.cast_injective (R:=ℂ)
    apply mul_left_cancel₀ (by exact_mod_cast (NeZero.ne M) : (M:ℂ) ≠ 0)
    rw [inv,inv]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : p ∣ j.val
    · rw [flat b l H j hj]
    · have h : ∑ u ∈ S, chi M j (g u)=0 := vanish hd co no d e j hj
      rw [h,zero_mul,zero_mul]
  refine ⟨pop S g x,?_⟩
  have id : p*pop S g x = ∑ y ∈ A, pop S g y := by
    rw [← size,← smul_eq_mul,← sum_const]
    exact sum_congr rfl fun y hy => (eq y hy).symm
  rw [id,← ZMod.castHom_comp b d]
  unfold pop
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  simp only [RingHom.comp_apply,sum_ite_eq,mem_filter,mem_univ,true_and,A,a,g]

theorem power_single :
    ∀ (N p k t : ℕ) [NeZero N], p.Prime → p.Coprime k → N=(p*k)^2*t →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → (∀ u : (ZMod N)ˣ, nu S u=1) →
    ∃ x ∈ T, ∃ y ∈ T, k ∣ (x-y).val ∧ ¬ p ∣ (x-y).val := by
  intro N p k t _ hp co e S T hd un
  by_contra! no
  let m := p*k*t
  have em : N=m*(p*k) := by unfold m;rw [e];ring
  have power : N∣m^2 := ⟨t,by unfold m;rw [e];ring⟩
  have : NeZero m := ⟨by
    intro z;rw [z,zero_mul] at em; exact NeZero.ne N em⟩
  have : NeZero (m*p) := ⟨mul_ne_zero (NeZero.ne _) hp.ne_zero⟩
  have d : m ∣ N := ⟨_,em⟩
  have en : N=k*(m*p) := by rw [em];ring
  have dm : m*p ∣ N := ⟨k,by rw [en,mul_comm k]⟩
  let f := ZMod.castHom d (ZMod m)
  have popdiv (i) : p ∣ pop S f i :=
    uniform hd co no dm en (dvd_mul_right _ p) rfl d i
  have h : p*p ∣ p*k := by
    have link : (∑ x, pop S f x * pop S f (x-1))=p*k := by
      rw [corr,← sum_product']
      simp only [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
      exact total d em power un
    rw [← link]
    exact dvd_sum fun i _ => Nat.mul_dvd_mul (popdiv i) (popdiv _)
  exact (hp.coprime_iff_not_dvd.mp co) (Nat.dvd_of_mul_dvd_mul_left hp.pos h)

end PowerSingle
namespace TwoColors
open Finset
private lemma graph {ι : Type} [Fintype ι] {p b : ℕ} (co : p.Coprime b) (hp : 1<p) (hb : 1<b)
    (w v : ι → ℕ) (u : ∀ i, p∣w i ∨ b∣w i) (t : ∀ i, p∣v i ∨ b∣v i)
    (sum : ∑ i, w i*v i=p*b) (i : ι) (pw : 0<w i) (pv : 0<v i) :
    ¬ ((p∣w i) ↔ (p∣v i)) := by
  classical
  have pos := Nat.mul_pos pw pv
  intro same
  have pure (j : ι) : p*p∣w j*v j ∨ b*b∣w j*v j := by
    by_cases h : i=j
    · subst j
      by_cases a : p∣w i
      · exact Or.inl (Nat.mul_dvd_mul a (same.mp a))
      exact Or.inr (Nat.mul_dvd_mul ((u i).resolve_left a) ((t i).resolve_left (mt same.mpr a)))
    by_cases z : w j*v j=0
    · exact Or.inl (by rw [z];exact dvd_zero _)
    have cap : w j*v j < p*b := by
      have h1 : w i*v i ≤ ∑ k ∈ univ.erase j, w k*v k :=
        single_le_sum (f:=fun k => w k*v k) (fun _ _ => Nat.zero_le _)
          (mem_erase.mpr ⟨h,mem_univ _⟩)
      rw [← sum,← add_sum_erase _ _ (mem_univ j)]
      omega
    have no : ¬ p*b∣w j*v j := fun dv => cap.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero z) dv)
    rcases u j with a|a <;> rcases t j with c|c
    · exact Or.inl (Nat.mul_dvd_mul a c)
    · exact False.elim (no (Nat.mul_dvd_mul a c))
    · exact False.elim (no (by rw [mul_comm p b];exact Nat.mul_dvd_mul a c))
    · exact Or.inr (Nat.mul_dvd_mul a c)
  have lim (j) : w j*v j ≤ p*b := (single_le_sum (f:=fun k => w k*v k)
      (fun _ _ => Nat.zero_le _) (mem_univ j)).trans_eq sum
  have np : ¬p∣b := fun d => hp.ne' (Nat.eq_one_of_dvd_one
    (by simpa only [co.gcd_eq_one] using Nat.dvd_gcd (dvd_refl p) d))
  have nb : ¬b∣p := fun d => hb.ne' (Nat.eq_one_of_dvd_one
    (by simpa only [co.gcd_eq_one] using Nat.dvd_gcd d (dvd_refl b)))
  rcases lt_or_ge p b with a|a
  · apply np
    apply Nat.dvd_of_mul_dvd_mul_left (show 0<p by omega)
    rw [← sum]
    apply dvd_sum
    intro j _
    rcases pure j with c|c
    · exact c
    by_cases z : w j*v j=0
    · rw [z];exact dvd_zero _
    have := (Nat.le_of_dvd (Nat.pos_of_ne_zero z) c).trans (lim j)
    exact False.elim (this.not_gt (Nat.mul_lt_mul_of_pos_right a (by omega)))
  apply nb
  apply Nat.dvd_of_mul_dvd_mul_right (show 0<b by omega)
  rw [← sum]
  apply dvd_sum
  intro j _
  rcases pure j with c|c
  · by_cases z : w j*v j=0
    · rw [z];exact dvd_zero _
    have := (Nat.le_of_dvd (Nat.pos_of_ne_zero z) c).trans (lim j)
    have e : b<p := lt_of_le_of_ne a (fun h => nb (dvd_of_eq h))
    exact False.elim (this.not_gt (Nat.mul_lt_mul_of_pos_left e (by omega)))
  exact c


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


private lemma colors {p b q : ℕ} (co : p.Coprime b) (hp : 1<p) (hb : 1<b)
    (d : M ∣ N) (e : N=M*(p*b)) (power : N∣M^2)
    (us : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y)
    (un : ∀ u : (ZMod N)ˣ, nu S u=1)
    (h : ∀ x : ZMod N, let w := (S.filter fun z => M∣(z-x).val).card
      p∣w ∨ (b∣w ∧ (x ∈ S → x+((N/q:ℕ):ZMod N) ∈ S))) :
    ∃ A B : ℕ, A+B=S.card ∧ B ≤ nu S ((N/q:ℕ):ZMod N) ∧ N.totient ≤ 2*A*B := by
  let f := ZMod.castHom d (ZMod M)
  let w := pop S f
  have prop (x : ZMod N) : p∣w (f x) ∨ (b∣w (f x) ∧ (x ∈ S → x+((N/q:ℕ):ZMod N) ∈ S)) := by
    have eq (z : ZMod N) : M ∣ (z-x).val ↔ f z=f x := by
      rw [← ZMod.natCast_eq_zero_iff,← map_natCast f,ZMod.natCast_zmod_val,map_sub,sub_eq_zero]
    simpa only [w,pop,eq,← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] using h x
  have dich (i) : p∣w i ∨ b∣w i := by
    obtain ⟨x,hx⟩ := ZMod.castHom_surjective d i
    exact (show f x=i from hx) ▸ ((prop x).imp_right And.left)
  have link {x y} (hx : x ∈ S) (hy : y ∈ S) (u : (x-y).val.Coprime N) :
      ¬ (p∣w (f x) ↔ p∣w (f y)) := by
    let a := f (x-y)
    have hunit : IsUnit a := by
      have t := (ZMod.isUnit_iff_coprime _ _).mpr u
      rw [ZMod.natCast_zmod_val] at t
      exact t.map f
    have sum : ∑ i, w i * w (i-a)=p*b := by
      unfold w
      rw [corr,← sum_product']
      simp only [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
      exact (equal d us a hunit).trans (total d e power un)
    have pos (z) (hz : z ∈ S) : 0<w (f z) := by
      simp only [w,pop,← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
      exact card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,rfl⟩⟩
    have ab : f x-a=f y := by unfold a;rw [map_sub];abel
    have g := graph co hp hb w (fun i => w (i-a)) dich (fun i => dich _) sum (f x)
      (pos x hx) (by rw [ab];exact pos y hy)
    rwa [ab] at g
  let A := S.filter fun x => p ∣ w (f x)
  let B := S.filter fun x => ¬p ∣ w (f x)
  refine ⟨A.card,B.card,card_filter_add_card_filter_not ..,?_,?_⟩
  · let z := ((N/q:ℕ):ZMod N)
    apply card_le_card_of_injOn (fun x => (x+z,x))
    · intro x hx
      obtain ⟨a,t⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_product.mpr ⟨((prop x).resolve_left t).2 a,a⟩,by simp [z]⟩
    exact fun _ _ _ _ h => congrArg Prod.snd h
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
  exact bnd.trans_eq (by ring)

private lemma density {A B s X Y q t : ℕ} (psum : 0<s) (x : 0<X) (_y : 0<Y)
    (pq : 1<q) (sum : A+B=s) (tot : t*q*Y=s^2*(q-1)*X)
    (bnd : t≤2*A*B) (up : t*q ≤ (q-1)*s*A)
    (high : (q+1)*Y < 2*q*X) : False := by
  have a : X*s ≤ Y*A := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.sub_pos_of_lt pq) psum)
    calc
      _ = t*q*Y := by rw [tot];ring
      _ ≤ _ := (Nat.mul_le_mul_right Y up).trans_eq (by ring)
  have half : Y < 2*X := by
    apply Nat.lt_of_mul_lt_mul_left (a:=q)
    exact (Nat.mul_le_mul_right Y (Nat.le_succ q)).trans_lt (high.trans_eq (by ring))
  have small : Y*B ≤ X*s := by
    have e : Y*A+Y*B < X*s+X*s := by
      rw [← mul_add,sum,← two_mul,← mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right half psum
    omega
  have poly : Y*A*(Y*B) + X*s*(X*s) ≤ X*s*(Y*s) := by
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le a
    have ie := Nat.mul_le_mul_left i small
    have sum2 : Y*s=Y*A+Y*B := by rw [← mul_add,sum]
    rw [sum2,hi]
    nlinarith only [ie]
  have bd : t*q*Y*Y + 2*q*(X*s*(X*s)) ≤ 2*q*(X*s*(Y*s)) := by
    calc
      _ ≤ 2*A*B*q*Y*Y + 2*q*(X*s*(X*s)) := by gcongr
      _ = 2*q*(Y*A*(Y*B)+X*s*(X*s)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ poly
  have lim : (q-1)*Y + 2*q*X ≤ 2*q*Y := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos x (pow_pos psum 2))
    rw [tot] at bd
    convert bd using 1 <;> ring
  have a1 : (q-1)*Y+(q+1)*Y=2*q*Y := by rw [← add_mul,show q-1+(q+1)=2*q by omega]
  omega

private lemma numbers {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q<r)
    (a : 2<p) (b : 2<q) (skip : ¬(p=3 ∧ q=5 ∧ r=7)) :
    (q+1)*(p*r)<2*q*((p-1)*(r-1)) := by
  have h4 : ¬Nat.Prime 4 := by decide
  have h6 : ¬Nat.Prime 6 := by decide
  have h8 : ¬Nat.Prime 8 := by decide
  have h9 : ¬Nat.Prime 9 := by decide
  have h10 : ¬Nat.Prime 10 := by decide
  have h (x z : ℕ) (u : 2<x) (v : 2<z)
      (base : (q+1)*(x*z)<2*q*((x-1)*(z-1))) (L : x≤p) (R : z≤r) :
      (q+1)*(p*r)<2*q*((p-1)*(r-1)) := by
    have e1 : p*(x-1)≤x*(p-1) := by rw [Nat.mul_sub,Nat.mul_sub,mul_one,mul_one,mul_comm p];omega
    have e2 : r*(z-1)≤z*(r-1) := by rw [Nat.mul_sub,Nat.mul_sub,mul_one,mul_one,mul_comm r];omega
    apply Nat.lt_of_mul_lt_mul_left (a:=x*z)
    calc
      _ = (p*r)*((q+1)*(x*z)) := by ring
      _ < (p*r)*(2*q*((x-1)*(z-1))) := Nat.mul_lt_mul_of_pos_left base (Nat.mul_pos hp.pos hr.pos)
      _ = 2*q*(p*(x-1)*(r*(z-1))) := by ring
      _ ≤ 2*q*(x*(p-1)*(z*(r-1))) := by gcongr
      _ = _ := by ring
  have h_p : p≠4 ∧ p≠6 := by constructor <;> rintro rfl <;> contradiction
  have h_q : q≠4 ∧ q≠6 := by constructor <;> rintro rfl <;> contradiction
  have h_r : r≠4 ∧ r≠6 ∧ r≠8 ∧ r≠9 ∧ r≠10 := by
    repeat' first | constructor | (rintro rfl;contradiction)
  by_cases z : q=3
  · rcases (show (5≤p ∧ 7≤r) ∨ (7≤p ∧ 5≤r) by omega) with ⟨l,t⟩|⟨l,t⟩
    · exact h 5 7 (by decide) (by decide) (by rw [z];decide) l t
    · exact h 7 5 (by decide) (by decide) (by rw [z];decide) l t
  by_cases w : p=3
  · exact h 3 11 (by decide) (by decide) (by norm_num;omega) (by omega) (by omega)
  exact h 5 7 (by decide) (by decide) (by norm_num;omega) (by omega) (by omega)

variable {q : ℕ} [Fact q.Prime]

private def mass (S : Finset (ZMod N)) (g : ZMod N →+* ZMod q) (i : ZMod q) :=
  ∑ y : ZMod N with g y = i, nu S y

private lemma vanish (g : ZMod N →+* ZMod q) (x : ZMod N) :
    g x = 0 ↔ q ∣ x.val := by
  rw [← ZMod.natCast_eq_zero_iff x.val q, ← map_natCast g, ZMod.natCast_zmod_val]

private lemma h_ann (g : ZMod N →+* ZMod q) (d : ℕ) (e : N=d*q)
    (x : ZMod N) : x * (d:ZMod N) = 0 ↔ g x = 0 := by
  rw [vanish]
  conv => lhs; lhs; lhs; rw [← ZMod.natCast_zmod_val x]
  rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  conv => lhs; lhs; rw [e,Nat.mul_comm d q]
  have pos : 0 < d := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at e; exact NeZero.ne N e)
  exact ⟨Nat.dvd_of_mul_dvd_mul_right pos,fun h => Nat.mul_dvd_mul_right h _⟩

private lemma count_formula (g : ZMod N →+* ZMod q) (d : ℕ) (e : N=d*q)
    (ht : IsFormallyDual S T) (sz : S.card = T.card)
    (same : ∀ i : ZMod q, i ≠ 0 → mass S g 1 = mass S g i) :
    S.card ^ 2 = q * mass S g 1 + S.card * nu T (d:ZMod N) := by
  let h := (d:ZMod N)
  let c (i : ZMod q) := chi N h (i.val:ZMod N)
  have reduce (y : ZMod N) (i : ZMod q) (a : g y = i) : chi N h y = c i := by
    have z : ((i.val:ZMod N)-y)*h = 0 := (h_ann g d e _).mpr (by simp [a])
    have u : chi N h ((i.val:ZMod N)-y) = 1 := by
      rw [chi_eq_exp_of_intCast h _ 0 (by rw [Int.cast_zero,z])]
      simp
    unfold c
    conv => rhs; arg 3; rw [← sub_add_cancel (i.val:ZMod N) y]
    rw [chi_add_right,u,one_mul]
  have nc : chi N h 1 ≠ 1 := by
    rw [chi_symm]
    apply chi_one_ne_one
    intro hz
    exact one_ne_zero (show (1:ZMod q) = 0 by
      simpa only [map_one] using (h_ann g d e 1).mp (by rw [one_mul]; exact hz))
  have ortho : ∑ i, c i = 0 := by
    have eq : chi N h 1 * ∑ i, c i = ∑ i, c i := by
      rw [mul_sum]
      refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addLeft (1:ZMod q)) c)
      refine sum_congr rfl fun i _ => ?_
      unfold c
      rw [← chi_add_right]
      exact reduce _ _ (by simp)
    exact (mul_eq_zero.mp (show (chi N h 1 - 1) * (∑ i, c i) = 0 by
      rw [sub_mul,one_mul,eq,sub_self])).resolve_left (sub_ne_zero.mpr nc)
  have all : ∑ i, mass S g i = S.card ^ 2 := (sum_fiberwise univ g (nu S)).trans (sum_nu_eq S)
  have ident : (∑ i, (mass S g i : ℂ) * c i) + q * (mass S g 1 : ℂ) = (S.card:ℂ)^2 := by
    have z : ∑ i, (mass S g i : ℂ) * (c i - 1) =
        ∑ i : ZMod q, (mass S g 1 : ℂ) * (c i - 1) := by
      apply sum_congr rfl
      intro i _
      by_cases hi : i=0
      · simp [hi,c,chi_zero_right]
      · rw [same i hi]
    rw [← mul_sum,sum_sub_distrib,ortho,sum_const,card_univ,ZMod.card,nsmul_eq_mul] at z
    simp_rw [mul_sub,mul_one] at z
    rw [sum_sub_distrib,← Nat.cast_sum,all,Nat.cast_pow] at z
    linear_combination z
  have E : ((‖∑ s ∈ S, chi N h s‖ : ℝ) : ℂ)^2 = ∑ i, (mass S g i : ℂ) * c i := by
    rw [norm_sq_sum_chi_eq,← sum_fiberwise univ g]
    refine sum_congr rfl fun i _ => ?_
    rw [mass,Nat.cast_sum,sum_mul]
    exact sum_congr rfl fun y hy => by rw [reduce y i (mem_filter.mp hy).2]
  have A := ht.2.2 h
  rw [← sz,sq (S.card:ℝ),mul_assoc] at A
  have B := mul_left_cancel₀ (by exact_mod_cast ht.1.card_pos.ne' : (S.card:ℝ) ≠ 0) A
  have C : ((‖∑ s ∈ S, chi N h s‖ : ℝ) : ℂ)^2 = (S.card:ℂ)*nu T h := by exact_mod_cast B
  rw [← E,C,add_comm] at ident
  exact_mod_cast ident.symm


private lemma upper (hd : IsFormallyDual S T) (sz : S.card=T.card)
    (us : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y)
    (un : ∀ u : (ZMod N)ˣ, nu S u=1)
    (d : q ∣ N) (A B : ℕ) (ab : A+B=S.card) (h : B ≤ nu T ((N/q:ℕ):ZMod N)) :
    N.totient*q ≤ (q-1)*S.card*A := by
  let f := ZMod.castHom d (ZMod q)
  have fm (u) : freq f S u = mass S f u := by rw [fibers,mass,sum_filter]
  have same (u : ZMod q) (hu : u ≠ 0) : mass S f 1 = mass S f u := by
    rw [← fm,← fm]
    exact (equal d us u (isUnit_iff_ne_zero.mpr hu)).symm
  have eq := count_formula f (N/q) (Nat.div_mul_cancel d).symm hd sz same
  have sub : U S N ⊆ U S q := by
    intro z hz
    exact mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.of_dvd_right d⟩
  have le := card_le_card sub
  have one : freq (ZMod.castHom (dvd_refl N) (ZMod N)) S 1=1 := by
    rw [fibers]
    simp [show nu S 1=1 from un 1]
  rw [size (dvd_refl N) us,one,mul_one,size d us,Nat.totient_prime (Fact.out : q.Prime),fm] at le
  have bd : q*mass S f 1 ≤ S.card*A := by
    have e : S.card^2=S.card*A+S.card*B := by rw [← mul_add,ab,pow_two]
    have := Nat.mul_le_mul_left S.card h
    omega
  calc
    _ ≤ (q-1)*mass S f 1*q := Nat.mul_le_mul_right q le
    _ = (q-1)*(q*mass S f 1) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ bd).trans_eq (mul_assoc ..).symm

private lemma small (l : ℕ) : ∃ d : ℕ, 3^(l+1)*7^2 ∣ 5^d+1 := by
  induction l with
  | zero => exact ⟨21,by decide⟩
  | succ l ih =>
    obtain ⟨d,h⟩ := ih
    refine ⟨d*3,?_⟩
    rw [pow_mul]
    have e : 3 ∣ 5^d+1 := dvd_trans
      (dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.succ_ne_zero l)) _) h
    apply Int.natCast_dvd_natCast.mp
    have h' := Int.natCast_dvd_natCast.mpr h
    have e' := Int.natCast_dvd_natCast.mpr e
    push_cast at h' e' ⊢
    let x := (5:ℤ)^d
    obtain ⟨w,hw⟩ := (show (3:ℤ) ∣ x+1 from e')
    have t : (3:ℤ) ∣ x^2-x+1 := by
      refine ⟨3*w^2-3*w+1,?_⟩
      rw [show x=3*w-1 by omega]
      ring
    have d1 := mul_dvd_mul h' t
    rw [pow_succ 3 (l+1)]
    change _ ∣ x^3+1
    unfold x at d1 ⊢
    convert d1 using 1 <;> first | rfl | ring

private lemma two {p r : ℕ} (dp : p∣N) (dq : 2∣N) (dr : r∣N)
    (one : ∃ x ∈ S, ∃ y ∈ S, 2*r ∣ (x-y).val ∧ ¬ p ∣ (x-y).val)
    (other : ∃ x ∈ S, ∃ y ∈ S, p*r ∣ (x-y).val ∧ ¬ 2 ∣ (x-y).val)
    (l1 : ∀ x∈S, ∀ y∈S, r∣(x-y).val → p∣(x-y).val ∨ 2∣(x-y).val)
    (l2 : ∀ x∈S, ∀ y∈S, 2∣(x-y).val → p∣(x-y).val ∨ r∣(x-y).val) : False := by
  let f := ZMod.castHom dp (ZMod p)
  let g := ZMod.castHom dq (ZMod 2)
  let h := ZMod.castHom dr (ZMod r)
  have link {m} (d : m∣N) (x y : ZMod N) : m∣(x-y).val ↔
      ZMod.castHom d (ZMod m) x=ZMod.castHom d (ZMod m) y := by
    rw [← ZMod.natCast_eq_zero_iff,← map_natCast (ZMod.castHom d (ZMod m)),
      ZMod.natCast_zmod_val,map_sub,sub_eq_zero]
  obtain ⟨x,hx,y,hy,dd,ne⟩ := one
  obtain ⟨a,ha,b,hb,uu,v⟩ := other
  have xg : g x=g y := (link dq x y).mp ((dvd_mul_right _ _).trans dd)
  have xh : h x=h y := (link dr x y).mp ((dvd_mul_left _ _).trans dd)
  have xp : f x≠f y := mt (link dp x y).mpr ne
  have ah : h a=h b := (link dr a b).mp ((dvd_mul_left _ _).trans uu)
  have ag : g a≠g b := mt (link dq a b).mpr v
  have eq (z) (hz : z∈S) : g x=g z ↔ h x=h z := by
    have e1 := l1 x hx z hz
    have e2 := l1 y hy z hz
    have e3 := l2 x hx z hz
    have e4 := l2 y hy z hz
    simp only [link dp,link dq,link dr] at e1 e2 e3 e4
    simp only [f,g,h] at xg xh xp ⊢
    grind
  have e1 := eq a ha
  have e2 := eq b hb
  have choice : ∀ i j k : ZMod 2, j≠k → i=j ∨ i=k := by decide
  have := choice (g x) _ _ ag
  grind

theorem impossible :
    ∀ (N p q r l : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p≠q → p≠r → q<r → 2<p →
    N=p^(l+2)*q^2*r^2 →
    (∀ x m a : ℕ, x.Prime → ¬ x ∣ m → 2 < x → N=m*x^(a+1) → ∀ d : ℕ, ¬ m ∣ x^d+1) →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → S.card=T.card → S.card*T.card=N →
    (∀ X ∈ [S,T], ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu X (↑u*y)=nu X y) →
    (∀ X ∈ [S,T], nu X 1=1) →
    (∀ x∈S, ∀ y∈S, r∣(x-y).val → p∣(x-y).val ∨ q∣(x-y).val) →
    (∀ x∈S, ∀ y∈S, q∣(x-y).val → p∣(x-y).val ∨ r∣(x-y).val) → False := by
  intro N p q r l _ hp hq hr pq pr qr odd e sc S T hd sz card u x l1 l2
  have a := (Nat.coprime_primes hp hq).mpr pq
  have b := (Nat.coprime_primes hp hr).mpr pr
  have c := (Nat.coprime_primes hq hr).mpr qr.ne
  let m := p^(l+1)*q*r
  have em : N=m*(p*(q*r)) := by unfold m;rw [e,pow_succ p (l+1)];ring
  have power : N∣m^2 := ⟨p^l,by unfold m;rw [e,pow_succ,pow_add];ring⟩
  have d : m∣N := ⟨_,em⟩
  have dp : p∣N := (dvd_mul_right p (q*r)).trans (by rw [em];exact dvd_mul_left _ _)
  have dq : q∣N := (dvd_mul_right q r).trans ((dvd_mul_left _ p).trans
    (by rw [em];exact dvd_mul_left _ _))
  have dr : r∣N := (dvd_mul_left r q).trans ((dvd_mul_left _ p).trans
    (by rw [em];exact dvd_mul_left _ _))
  have unt (v : (ZMod N)ˣ) : nu T v=1 :=
    by simpa [x T (by simp)] using u T (by simp) v 1
  have one := PowerSingle.power_single N p (q*r) (p^l) hp (a.mul_right b)
    (by rw [e,pow_add];ring) T S (isFormallyDual_symm hd) unt
  have other := PowerSingle.power_single N q (p*r) (p^l) hq (a.symm.mul_right c)
    (by rw [e,pow_add];ring) T S (isFormallyDual_symm hd) unt
  by_cases q2 : q=2
  · subst q
    exact two dp dq dr one other l1 l2
  have gt : 2<q := by have := hq.two_le;omega
  have skip : ¬(p=3 ∧ q=5 ∧ r=7) := by
    rintro ⟨rfl,rfl,rfl⟩
    obtain ⟨i,hi⟩ := small (l+1)
    have cop : Nat.Coprime 5 (3^(l+2)*7^2) :=
      (a.symm.pow_right _).mul_right (c.pow_right _)
    exact sc 5 _ 1 hq (hq.coprime_iff_not_dvd.mp cop) gt (by rw [e];ring) i hi
  have : NeZero m := ⟨by intro z;rw [z,zero_mul] at em;exact NeZero.ne N em⟩
  have : Fact q.Prime := ⟨hq⟩
  have un (X) (hX : X∈[S,T]) (v : (ZMod N)ˣ) : nu X v=1 :=
    by simpa [x X hX] using u X hX v 1
  have us := u S (by simp)
  have ut := u T (by simp)
  have us1 := un S (by simp)
  have ut1 := un T (by simp)
  have w := ColumnPower.solve N p q r m hp hq hr pq pr qr.ne
    (by rw [em];ring) T S (isFormallyDual_symm hd) l1 l2
  have hqr : 1<q*r := by nlinarith
  obtain ⟨A,B,sum,nb,bd⟩ := colors (a.mul_right b) hp.one_lt hqr d em power ut ut1 w
  rw [← sz] at sum
  have k := upper hd sz us us1 dq A B sum nb
  have tot : N.totient*q*(p*r)=S.card^2*(q-1)*((p-1)*(r-1)) := by
    rw [sq S.card,show S.card*S.card=N by rwa [sz] at card ⊢,e,
      Nat.totient_mul ((b.pow _ _).mul_left (c.pow _ _)),Nat.totient_mul (a.pow _ _),
      Nat.totient_prime_pow_succ hp,Nat.totient_prime_pow_succ hq,Nat.totient_prime_pow_succ hr,
      pow_succ p (l+1)]
    ring
  exact density hd.1.card_pos (Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt)
    (Nat.sub_pos_of_lt hr.one_lt)) (Nat.mul_pos hp.pos hr.pos) hq.one_lt sum tot bd k
    (numbers hp hq hr pq pr qr odd gt skip)

end TwoColors

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H2 := TwoColors.impossible
