import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1
import Mathlib

/-!
# Two line restrictions force complementary divisibilities

Restrict Fourier inversion to progressively finer quotients. The counts
within each residue are congruent modulo qr and lie between zero and qr.
Their sum is divisible by p or by qr. The final counting argument uses
both alternatives. Joint work by Codex 4e1cd5b1 and Codex d6d80914.
-/

namespace DoubleProjection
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

theorem solve : ∀ (N p q r : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p≠q → p≠r → q≠r →
    N=(p*q*r)^2 → ∀ S T : Finset (ZMod N), IsFormallyDual S T →
    (∀ x∈T, ∀ y∈T, r∣(x-y).val → p∣(x-y).val ∨ q∣(x-y).val) →
    (∀ x∈T, ∀ y∈T, q∣(x-y).val → p∣(x-y).val ∨ r∣(x-y).val) →
    ∀ x : ZMod N, let w := (S.filter fun z => p*q*r ∣ (z-x).val).card; p∣w ∨ q*r∣w := by
  intro N p q r _ hp hq hr pq pr qr eq S T hd line1 line2 x
  let s := p*q*r
  let m := p*s
  let h := fun i : ℕ => ((i*(N/p):ℕ):ZMod N)
  have f : N=q*r*m := by rw [eq];unfold m s;ring
  have dp : p∣N := by rw [eq];exact dvd_pow (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (by decide)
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
  change p∣mass S s x ∨ q*r∣mass S s x
  rw [← tot]
  by_cases zero : q*r ∣ mass S m x
  · right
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

end DoubleProjection

namespace DoubleProduct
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


private lemma total (d : M ∣ N) (sq : N=M^2) (un : ∀ u : (ZMod N)ˣ, nu S u=1) :
    freq (ZMod.castHom d (ZMod M)) S 1=M := by
  let f := ZMod.castHom d (ZMod M)
  let A := univ.filter fun y => f y=1
  have size : A.card=M := blocks d M (sq.trans (pow_two M)) 1
  let P := (S ×ˢ S).filter fun z => f (z.1-z.2)=1
  change P.card=M
  rw [card_eq_sum_card_fiberwise (s:=P) (t:=A) (f:=fun z => z.1-z.2)
    (fun z hz => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩)]
  have sum : ∑ _y ∈ A, (1:ℕ) = M := by rw [sum_const,size,smul_eq_mul,mul_one]
  rw [← sum]
  refine sum_congr rfl fun y hy => ?_
  have one : f y=1 := (mem_filter.mp hy).2
  have unit : IsUnit y := by
    have eq : (y.val:ZMod M)=1 := by rw [← map_natCast f,ZMod.natCast_zmod_val,one]
    have cp := (ZMod.isUnit_iff_coprime y.val M).mp (by rw [eq]; exact isUnit_one)
    rw [← ZMod.natCast_zmod_val y, ZMod.isUnit_iff_coprime]
    exact (cp.pow_right 2).of_dvd_right (dvd_of_eq sq)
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


theorem product :
    ∀ (N p q r : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p≠q → p≠r → q≠r →
    N=(p*q*r)^2 →
    ∀ S : Finset (ZMod N), S.card=p*q*r → (∀ u : (ZMod N)ˣ, nu S u=1) →
    (∀ x : ZMod N, let w := (S.filter fun z => p*q*r ∣ (z-x).val).card
      p∣w ∨ q*r∣w) → False := by
  intro N p q r _ hp hq hr pq pr _ e S sc un h
  let m := p*q*r
  have mp : 0 < m := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  have : NeZero m := ⟨mp.ne'⟩
  have d : m ∣ N := e.symm ▸ dvd_pow_self _ (by decide : 2≠0)
  let f := ZMod.castHom d (ZMod m)
  let w := pop S f
  have dich (i : ZMod m) : p ∣ w i ∨ q*r ∣ w i := by
    obtain ⟨x,hx⟩ := ZMod.castHom_surjective d i
    change f x=i at hx
    have eq (z : ZMod N) : m ∣ (z-x).val ↔ f z=i := by
      rw [← ZMod.natCast_eq_zero_iff,← map_natCast f,ZMod.natCast_zmod_val,map_sub,hx,sub_eq_zero]
    have t : w i=(S.filter fun z => m ∣ (z-x).val).card := by
      simp only [w,pop,eq,← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
    rw [t]
    exact h x
  have sum : ∑ i, w i * w (i-1) = m := by
    unfold w
    rw [corr,← sum_product']
    simp only [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
    exact total d e un
  have count : ∑ i, w i = m := by
    unfold w pop
    rw [sum_comm]
    simp [sc,m]
  have no (l : ℕ) (nd : ¬ l*l ∣ m) (dv : ∀ i, l ∣ w i) : False := by
    apply nd
    rw [← sum]
    exact dvd_sum fun i _ => Nat.mul_dvd_mul (dv i) (dv _)
  have cp := ((Nat.coprime_primes hp hq).mpr pq).mul_right ((Nat.coprime_primes hp hr).mpr pr)
  have ndp : ¬ p*p ∣ m := by
    intro t
    rw [show m=p*(q*r) from mul_assoc ..] at t
    exact hp.coprime_iff_not_dvd.mp cp (Nat.dvd_of_mul_dvd_mul_left hp.pos t)
  have ndq : ¬ (q*r)*(q*r) ∣ m := by
    intro t
    rw [show m=p*(q*r) from mul_assoc ..] at t
    have d := Nat.dvd_of_mul_dvd_mul_right (Nat.mul_pos hq.pos hr.pos) t
    exact hq.coprime_iff_not_dvd.mp ((Nat.coprime_primes hp hq).mpr pq).symm
      ((dvd_mul_right q r).trans d)
  let A := univ.filter fun i => p ∣ w i
  let B := univ.filter fun i => ¬ p ∣ w i
  have split : (∑ i ∈ A, w i)+(∑ i ∈ B, w i)=m :=
    (sum_filter_add_sum_filter_not univ (fun i => p ∣ w i) w).trans count
  have a : p ∣ ∑ i ∈ A, w i := dvd_sum fun _ hi => (mem_filter.mp hi).2
  have b : q*r ∣ ∑ i ∈ B, w i := dvd_sum fun i hi => (dich i).resolve_left (mem_filter.mp hi).2
  have v : p ∣ ∑ i ∈ B, w i := (Nat.dvd_add_iff_right a).mpr
    (by rw [split];exact dvd_mul_of_dvd_left (dvd_mul_right p q) r)
  have pos : 0 < ∑ i ∈ B, w i := by
    apply sum_pos'
    · exact fun _ _ => Nat.zero_le _
    by_contra! h0
    apply no p ndp
    intro i
    by_contra hi
    have z := h0 i (mem_filter.mpr ⟨mem_univ _,hi⟩)
    exact hi (by rw [Nat.eq_zero_of_le_zero z];exact dvd_zero _)
  have le : m ≤ ∑ i ∈ B, w i := by
    refine le_trans (le_of_eq (show m=p*(q*r) from mul_assoc ..)) ?_
    exact Nat.le_of_dvd pos (cp.mul_dvd_of_dvd_of_dvd v b)
  apply no (q*r) ndq
  intro i
  by_cases t : p ∣ w i
  · have hi : i ∈ A := mem_filter.mpr ⟨mem_univ _,t⟩
    have hle : w i ≤ ∑ j ∈ A, w j := single_le_sum (fun j _ => Nat.zero_le (w j)) hi
    rw [show w i=0 by omega]
    exact dvd_zero _
  exact (dich i).resolve_left t

end DoubleProduct

open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 in
theorem DoubleProjection.impossible : ∀ (N p q r : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p≠q → p≠r → q≠r →
    N=(p*q*r)^2 → ∀ S T : Finset (ZMod N), IsFormallyDual S T →
    T.card=p*q*r → (∀ u : (ZMod N)ˣ, nu T u=1) →
    (∀ x∈S, ∀ y∈S, r∣(x-y).val → p∣(x-y).val ∨ q∣(x-y).val) →
    (∀ x∈S, ∀ y∈S, q∣(x-y).val → p∣(x-y).val ∨ r∣(x-y).val) → False := by
  intro N p q r _ hp hq hr pq pr qr eq S T hd sc un l1 l2
  exact DoubleProduct.product N p q r hp hq hr pq pr qr eq T sc un
    (DoubleProjection.solve N p q r hp hq hr pq pr qr eq T S (isFormallyDual_symm hd) l1 l2)

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1.H3 := DoubleProjection.impossible
