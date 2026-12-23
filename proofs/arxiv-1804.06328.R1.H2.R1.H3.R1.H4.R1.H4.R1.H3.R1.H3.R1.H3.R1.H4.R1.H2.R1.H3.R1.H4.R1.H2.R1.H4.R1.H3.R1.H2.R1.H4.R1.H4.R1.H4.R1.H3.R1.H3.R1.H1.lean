import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1
import Mathlib

/-!
Suppose there is no difference divisible by k and prime to p. On
the other side, Fourier inversion modulo p²k makes each population
modulo pk divisible by p. The count of differences equal to 1 modulo
pk is exactly pk. This contradicts coprimality since p² divides it.
-/

namespace OnlyOne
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

private lemma lift (d : M ∣ N) (sq : N=M^2)
    (us : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) (un : nu S 1=1) :
    freq (ZMod.castHom d (ZMod M)) S 1=M := by
  have e : M^2 ∣ N := dvd_of_eq sq.symm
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
  have gt : freq g S 1=1 := by
    subst N
    rw [fibers]
    simp [g,un]
  conv => rhs; rw [← mul_one M,← gt]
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

theorem single :
    ∀ (N p k : ℕ) [NeZero N], p.Prime → p.Coprime k → N=(p*k)^2 →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → nu S 1=1 →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
    ∃ x ∈ T, ∃ y ∈ T, k ∣ (x-y).val ∧ ¬ p ∣ (x-y).val := by
  intro N p k _ hp co e S T hd un us
  by_contra! no
  have : NeZero (p*k) := ⟨by
    intro z;rw [z,show (0:ℕ)^2=0 by decide] at e; exact NeZero.ne N e⟩
  have : NeZero (p*k*p) := ⟨mul_ne_zero (NeZero.ne _) hp.ne_zero⟩
  have d : p*k ∣ N := e.symm ▸ dvd_pow_self _ (by decide : 2≠0)
  have en : N=k*(p*k*p) := by rw [e];ring
  have dm : p*k*p ∣ N := ⟨k,by rw [en,mul_comm k]⟩
  let f := ZMod.castHom d (ZMod (p*k))
  have popdiv (i) : p ∣ pop S f i :=
    uniform hd co no dm en (dvd_mul_right _ p) rfl d i
  have h : p*p ∣ p*k := by
    have link : (∑ x, pop S f x * pop S f (x-1))=p*k := by
      rw [corr,← sum_product']
      simp only [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
      exact lift d e us un
    rw [← link]
    exact dvd_sum fun i _ => Nat.mul_dvd_mul (popdiv i) (popdiv _)
  exact (hp.coprime_iff_not_dvd.mp co) (Nat.dvd_of_mul_dvd_mul_left hp.pos h)

end OnlyOne

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1.H1 := OnlyOne.single
