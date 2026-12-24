import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1
import Mathlib

/-!
# The arithmetic of two transverse parity classes

The projected difference counts control second moments of the
populations away from the two fixed residues. Uniformity in one
coordinate is forced by the product identity. Divisibility then
excludes both possible choices of a uniform coordinate.
-/

namespace ParityArithmetic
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


private lemma integer_test {a b : ℕ} (hb : 0 < b) (x : ℂ)
    (hx : IsIntegral ℤ x) (h : (b : ℂ)*x=(a : ℂ)) : b ∣ a := by
  let q : ℚ := (a:ℚ)/b
  have ne : (b:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have eq : algebraMap ℚ ℂ q=x := by
    simp only [q,map_div₀,map_natCast]
    exact (div_eq_iff ne).mpr (by rw [mul_comm,h])
  have hi : IsIntegral ℤ q :=
    (isIntegral_algebraMap_iff (R:=ℤ) (algebraMap ℚ ℂ).injective).mp (eq.symm ▸ hx)
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  have e : (b:ℚ) * (z:ℚ) = (a:ℚ) := by
    rw [← map_intCast (algebraMap ℤ ℚ) z, Int.cast_id, hz]
    unfold q
    field_simp
  exact Int.natCast_dvd_natCast.mp ⟨z,by exact_mod_cast e.symm⟩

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

private lemma dual_div (d : M ∣ N) (hd : IsFormallyDual S T) (sz : S.card=T.card)
    (a : ZMod M) :
    S.card ∣ M*freq (ZMod.castHom d (ZMod M)) S a := by
  let f := ZMod.castHom d (ZMod M)
  let k := fun t : ZMod M => ((N/M*t.val:ℕ):ZMod N)
  have id (t : ZMod M) :
      (S.card:ℂ)*nu T (k t) = ∑ y : ZMod N, (nu S y:ℂ)*chi M t (f y) := by
    have eq := hd.2.2 (k t)
    rw [← sz,sq (S.card:ℝ),mul_assoc] at eq
    have h := mul_left_cancel₀ (by exact_mod_cast hd.1.card_pos.ne' : (S.card:ℝ) ≠ 0) eq
    have h1 : (S.card:ℂ)*nu T (k t) = ((‖∑ s ∈ S, chi N (k t) s‖:ℝ):ℂ)^2 := by
      exact_mod_cast h.symm
    rw [h1,norm_sq_sum_chi_eq]
    exact sum_congr rfl fun y _ => by rw [show chi N (k t) y=chi M t (f y) from wave d t y]
  apply integer_test hd.1.card_pos (∑ t, (nu T (k t):ℂ)*chi M t (-a))
  · apply IsIntegral.sum
    intro t _
    apply (isIntegral_natCast _).mul
    apply IsIntegral.of_pow (NeZero.pos M)
    rw [← chi_nsmul_right,nsmul_eq_mul,ZMod.natCast_self,zero_mul,chi_zero_right]
    exact isIntegral_one
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc,id,Finset.sum_mul,mul_assoc,← chi_add_right]
  rw [sum_comm]
  simp_rw [← Finset.mul_sum,sum_chi_eq,← sub_eq_add_neg,sub_eq_zero]
  rw [fibers,Nat.cast_mul,Nat.cast_sum,Finset.mul_sum]
  refine sum_congr rfl fun y _ => ?_
  change (nu S y:ℂ)*(if f y=a then (M:ℂ) else 0)=
    (M:ℂ)*((if f y=a then nu S y else 0:ℕ):ℂ)
  split <;> simp [mul_comm]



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


private lemma filter_cast_eq_filter_mod {N l : ℕ} [NeZero N] [NeZero l] (hlN : l ∣ N)
    (S : Finset (ZMod N)) (i : ZMod l) :
    (S.filter fun x => ZMod.castHom hlN (ZMod l) x = i) =
      (S.filter fun x => x.val % l = i.val) := by
  ext x
  simp only [mem_filter]
  refine and_congr_right fun _ => ?_
  have hcast : ZMod.castHom hlN (ZMod l) x = (x.val : ZMod l) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [map_natCast]
  rw [hcast]
  constructor
  · intro h
    have hv := congrArg ZMod.val h
    rwa [ZMod.val_natCast] at hv
  · intro h
    apply ZMod.val_injective
    rwa [ZMod.val_natCast]

private def Good (M s k : ℕ) [NeZero M] (A : ZMod M → ℕ) :=
  ∑ i, A i = s ∧ ∃ D : ℕ, k∣D ∧ (∑ i, (A i)^2) + (M-1)*D = s^2

private lemma good {k : ℕ} (hm : M.Prime) (d : M∣N)
    (hd : IsFormallyDual S T) (sz : S.card=T.card)
    (us : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y)
    (co : k.Coprime M) (dk : k∣S.card) (a : ZMod M) :
    Good M S.card k (fun i => (S.filter fun x => ZMod.castHom d (ZMod M) x=a+i).card) := by
  let f := ZMod.castHom d (ZMod M)
  let A := fun i : ZMod M => (S.filter fun x => f x=i).card
  have sumA : ∑ i, A i = S.card :=
    (card_eq_sum_card_fiberwise (s:=S) (t:=univ) (f:=f) (fun _ _ => mem_univ _)).symm
  have sq : (∑ i, (A i)^2)=freq f S 0 := by
    have e : A=pop S f := by
      ext i
      simp only [A,pop,← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
    rw [e]
    have h := corr f 0 S
    rw [← sum_product'] at h
    simp only [sub_zero,← pow_two,← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] at h
    exact h
  have tt : ∑ i, freq f S i=S.card^2 := by
    rw [pow_two,← card_product]
    exact (card_eq_sum_card_fiberwise (s:=S ×ˢ S) (t:=univ) (f:=fun z => f (z.1-z.2))
      (fun _ _ => mem_univ _)).symm
  have : Fact M.Prime := ⟨hm⟩
  have one : ∑ i ∈ univ.erase (0:ZMod M), freq f S i = (M-1)*freq f S 1 := by
    rw [sum_congr rfl (g:=fun _ => freq f S 1)
      (fun i hi => equal d us i (isUnit_iff_ne_zero.mpr (mem_erase.mp hi).1))]
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,ZMod.card,Nat.cast_id]
  change Good M S.card k (fun i => A (a+i))
  refine ⟨(Equiv.sum_comp (Equiv.addLeft a) A).trans sumA, freq f S 1,
    co.dvd_of_dvd_mul_left (dk.trans (dual_div d hd sz 1)),?_⟩
  rw [show (∑ i, (A (a+i))^2) = (∑ i, (A i)^2) from
    Equiv.sum_comp (Equiv.addLeft a) (fun i => (A i)^2),sq,← one,add_sum_erase _ _ (mem_univ _),tt]


private lemma calc_axis {M s D Z C W : ℕ} (mp : 1 < M)
    (sz : 2*Z+(M-1)*C=2*s)
    (eq : 2*Z^2 + W*((M-1)*C) + 2*((M-1)*D)=2*s^2) :
    4*D+(M-1)*C^2+2*C*W=4*s*C := by
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < M-1)
  have size := congrArg (fun t : ℕ => t^2) sz
  nlinarith only [size,eq,congrArg (fun t : ℕ => t*((M-1)*C)) sz]

omit [NeZero N] in
private lemma axis {s k C W : ℕ} {A : ZMod M → ℕ} (mp : M.Prime)
    (ok : Good M s k A) (eq : ∀ i, i≠0 → A i+A (-i)=C)
    (sq : ∀ i, i≠0 → (A i)^2=W*A i) :
    ∃ D, k∣D ∧ 4*D+(M-1)*C^2+2*C*W=4*s*C ∧ 2*A 0+(M-1)*C=2*s := by
  obtain ⟨mass,D,dk,tot⟩ := ok
  let E := univ.erase (0:ZMod M)
  have negg : ∑ i ∈ E, A (-i) = ∑ i ∈ E, A i := by
    apply sum_bij' (fun i _ => -i) (fun i _ => -i) <;> simp [E]
  have mult : (M-1)*C=2*∑ i ∈ E, A i := by
    have h : ∑ i ∈ E, (A i+A (-i)) = ∑ _i ∈ E, C :=
      sum_congr rfl fun i hi => eq i (mem_erase.mp hi).1
    rw [sum_add_distrib,negg,← two_mul,sum_const,nsmul_eq_mul] at h
    rw [show E.card=M-1 by simp [E,ZMod.card]] at h
    exact h.symm
  have sz : 2*A 0+(M-1)*C=2*s := by
    rw [mult,← mul_add,add_sum_erase _ _ (mem_univ _),mass]
  refine ⟨D,dk,calc_axis mp.one_lt sz ?_,sz⟩
  have q : ∑ i ∈ E, (A i)^2 = W*(∑ i ∈ E, A i) := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun i hi => sq i (mem_erase.mp hi).1
  rw [← add_sum_erase _ _ (mem_univ (0:ZMod M)),q] at tot
  rw [mult,← tot]
  ring


omit [NeZero N] in
private lemma unif {s k : ℕ} {A : ZMod M → ℕ} (hm : M.Prime)
    (ok : Good M s k A) (co : k.Coprime M) (dk : k∣s) (a : ℕ)
    (h : ∀ i, i≠0 → A i=a) : k∣a^2 ∧ (M-1)*a ≤ s := by
  obtain ⟨D,dD,eq,size⟩ := axis (C:=2*a) (W:=a) hm ok
    (fun i hi => by rw [h i hi,h _ (neg_ne_zero.mpr hi),two_mul])
    (fun i hi => by rw [h i hi,pow_two])
  have e : D+M*a^2=2*s*a := by
    have hh := Nat.sub_add_cancel hm.one_le
    nlinarith only [eq,congrArg (fun t : ℕ => t*a^2) hh]
  have z : k∣D+M*a^2 := by rw [e];exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dk _) _
  exact ⟨co.dvd_of_dvd_mul_left ((Nat.dvd_add_right dD).mp z),by nlinarith only [size,Nat.zero_le (A 0)]⟩

private lemma one_side {p q l s : ℕ} [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (pq : p≠q) (op : 2 < p) (oq : 2 < q) (small : p < 2*q)
    (A : ZMod p → ℕ) (B : ZMod q → ℕ)
    (pa : Good p s (2*q) A) (pb : Good q s 2 B)
    (ds : 2*q∣s) (qb : ∀ j, q∣B j)
    (ab : ∀ i j, i≠0 → j≠0 → A (-i)*B j + A i*B (-j)=2*p^(l+1)*q)
    (dab : ∀ i j, i≠0 → j≠0 → p^(l+1)∣A i*B j)
    (uni : ∀ j, j≠0 → B j=B 1) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have twoq := (Nat.coprime_primes Nat.prime_two hq).mpr oq.ne
  have twop := (Nat.coprime_primes Nat.prime_two hp).mpr op.ne
  have cop := (twop.mul_left ((Nat.coprime_primes hq hp).mpr pq.symm))
  have even := (unif hq pb twoq ((dvd_mul_right _ _).trans ds) _ uni).1
  obtain ⟨h,eh⟩ := twoq.mul_dvd_of_dvd_of_dvd (Nat.prime_two.dvd_of_dvd_pow even) (qb 1)
  have link (i : ZMod p) (hi : i≠0) : (A i+A (-i))*h=p^(l+1) := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2*q)
    have w := ab i 1 hi one_ne_zero
    rw [uni _ (neg_ne_zero.mpr one_ne_zero),eh] at w
    nlinarith only [w]
  let C := A 1+A (-1)
  have prod : C*h=p^(l+1) := link _ one_ne_zero
  have ht : 0 < h := by by_contra! h0; have := pow_pos hp.pos (l+1); rw [← prod,show h=0 by omega,mul_zero] at this;omega
  have dc : C∣p^(l+1) := ⟨h,prod.symm⟩
  have sym (i : ZMod p) (hi : i≠0) : A i+A (-i)=C :=
    Nat.eq_of_mul_eq_mul_right ht ((link i hi).trans prod.symm)
  have sq (i : ZMod p) (hi : i≠0) : (A i)^2=C*A i := by
    have v := dab i 1 hi one_ne_zero
    rw [eh,← prod,← mul_assoc,mul_comm (A i)] at v
    have di : C∣A i := ((cop.pow_right _).of_dvd_right dc).symm.dvd_of_dvd_mul_left
      (Nat.dvd_of_mul_dvd_mul_right ht v)
    by_cases hz : A i=0
    · simp [hz]
    have eq : A i=C := le_antisymm (by have := sym i hi;omega) (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) di)
    rw [eq,pow_two]
  obtain ⟨D,dd,value,_⟩ := axis hp pa sym sq
  have side : 4*D+(p+1)*C^2=4*s*C := by
    nlinarith only [value,congrArg (fun t : ℕ => t*C^2) (Nat.sub_add_cancel hp.one_le)]
  have vv : 4*(2*q)∣4*D+(p+1)*C^2 := by
    rw [side];exact dvd_mul_of_dvd_left (mul_dvd_mul_left _ ds) _
  have vc := (Nat.dvd_add_right (mul_dvd_mul_left 4 dd)).mp vv
  have cp : (4*(2*q)).Coprime p := (show (4:ℕ).Coprime p from twop.pow_left 2).mul_left cop
  have key := (((cp.pow_right _).of_dvd_right dc).pow_right 2).dvd_of_dvd_mul_right vc
  have := Nat.le_of_dvd (by omega : 0 < p+1) key
  omega


private lemma dichotomy {p q l s d : ℕ} [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (pq : p≠q) (op : 2 < p) (oq : 2 < q) (small : p < 2*q)
    (A : ZMod p → ℕ) (B : ZMod q → ℕ)
    (pa : Good p s (2*q) A) (pb : Good q s 2 B)
    (size : s=2*q*p^d) (da : ∀ i, p^d∣A i) (qb : ∀ j, q∣B j)
    (ab : ∀ i j, i≠0 → j≠0 → A (-i)*B j + A i*B (-j)=2*p^(l+1)*q)
    (dab : ∀ i j, i≠0 → j≠0 → p^(l+1)∣A i*B j) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have ds : 2*q∣s := by rw [size]; exact dvd_mul_right _ _
  have pos : 0 < 2*p^(l+1)*q := Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hp.pos _)) hq.pos
  have left (i : ZMod p) (hi : i≠0) : (A i+A (-i))*(B 1+B (-1))=2*(2*p^(l+1)*q) := by
    have e := ab (-i) 1 (neg_ne_zero.mpr hi) one_ne_zero
    rw [neg_neg] at e
    nlinarith only [ab i 1 hi one_ne_zero,e]
  by_cases sym : ∀ i, i≠0 → A i=A (-i)
  · have bp : 0 < B 1+B (-1) := by
      by_contra! bad
      have e := left 1 one_ne_zero
      rw [show B 1+B (-1)=0 by omega,mul_zero] at e
      omega
    have uni (i) (hi : i≠0) : A i=A 1 := by
      have eq := Nat.eq_of_mul_eq_mul_right bp ((left i hi).trans (left 1 one_ne_zero).symm)
      rw [← sym i hi,← sym 1 one_ne_zero] at eq
      omega
    have co : (2*q).Coprime p := ((Nat.coprime_primes Nat.prime_two hp).mpr op.ne).mul_left
      ((Nat.coprime_primes hq hp).mpr pq.symm)
    obtain ⟨dvd,le⟩ := unif hp pa co ds _ uni
    have mul : 2*q∣A 1 := ((Nat.coprime_primes Nat.prime_two hq).mpr oq.ne).mul_dvd_of_dvd_of_dvd
      (Nat.prime_two.dvd_of_dvd_pow ((dvd_mul_right _ _).trans dvd))
      (hq.dvd_of_dvd_pow ((dvd_mul_left _ _).trans dvd))
    have full : s∣A 1 := by rw [size];exact (co.pow_right _).mul_dvd_of_dvd_of_dvd mul (da 1)
    have ap : 0 < A 1 := by
      have e := ab 1 1 one_ne_zero one_ne_zero
      rw [← sym 1 one_ne_zero] at e
      by_contra! z
      rw [show A 1=0 by omega,zero_mul,zero_mul] at e
      omega
    have := Nat.le_of_dvd ap full
    have := Nat.mul_le_mul_right (A 1) (show 2 ≤ p-1 by omega)
    omega
  push Not at sym
  obtain ⟨i,hi,ne⟩ := sym
  have symB (j : ZMod q) (hj : j≠0) : B j=B (-j) := by
    have e := ab i (-j) hi (neg_ne_zero.mpr hj)
    rw [neg_neg] at e
    rcases lt_or_gt_of_ne ne with lt|gt <;> by_contra ne' <;>
      rcases lt_or_gt_of_ne ne' with l'|g' <;> nlinarith [ab i j hi hj]
  have ap : 0 < A i+A (-i) := by omega
  apply one_side hp hq pq op oq small A B pa pb ds qb ab dab
  intro j hj
  apply Nat.eq_of_mul_eq_mul_left ap
  have e := ab i j hi hj
  have w := ab i 1 hi one_ne_zero
  rw [← symB _ hj] at e
  rw [← symB _ one_ne_zero] at w
  nlinarith only [e,w]

theorem solve : ∀ (N p q l : ℕ) [NeZero N] [NeZero p] [NeZero q], p.Prime → q.Prime → p≠q →
    2 < p → 2 < q → p < 2*q → N=p^(l+2)*2^2*q^2 →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → S.card=T.card → S.card*T.card=N →
    2*q∣S.card → (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
    (∀ x d : ℕ, x.Prime → 2<x → x^d∣S.card → ∀ i : ℕ, x^d∣(S.filter fun y => y.val%x=i).card) →
    ∀ (d:p∣N) (e:q∣N) (a:ZMod p) (b:ZMod q),
    let A:=fun u => (S.filter fun x => ZMod.castHom d (ZMod p) x=a+u).card
    let B:=fun v => (S.filter fun x => ZMod.castHom e (ZMod q) x=b+v).card
    (∀ i j, i≠0 → j≠0 → A (-i)*B j + A i*B (-j)=2*p^(l+1)*q) →
    (∀ i j, i≠0 → j≠0 → p^(l+1)∣A i*B j) → False := by
  intro N p q l _ _ _ hp hq pq op oq small en S T hd sz card ds us pp d e a b A B ab dab
  have cop : (2*q).Coprime p := ((Nat.coprime_primes Nat.prime_two hp).mpr op.ne).mul_left
    ((Nat.coprime_primes hq hp).mpr pq.symm)
  have cq := (Nat.coprime_primes Nat.prime_two hq).mpr oq.ne
  obtain ⟨u,hu⟩ := id ds
  have u2 : u^2=p^(l+2) := by
    have v := card.trans en
    rw [← sz,hu] at v
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2*q)^2)
    rw [← mul_pow,pow_two ((2*q)*u),v]
    ring
  obtain ⟨m,_,em⟩ := (Nat.dvd_prime_pow hp).mp
    (show u∣p^(l+2) by rw [← u2,pow_two];exact dvd_mul_right _ _)
  rw [em] at hu
  refine dichotomy hp hq pq op oq small A B (good hp d hd sz us cop ds a)
    (good hq e hd sz us cq ((dvd_mul_right _ _).trans ds) b) hu ?_ ?_ ab dab
  · intro i
    unfold A
    rw [filter_cast_eq_filter_mod]
    exact pp p m hp op (by rw [hu];exact dvd_mul_left _ _) _
  · intro j
    unfold B
    rw [filter_cast_eq_filter_mod]
    simpa only [pow_one] using pp q 1 hq oq (by rw [pow_one];exact (dvd_mul_left _ _).trans ds)
      (b+j).val

end ParityArithmetic

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1.H3 := ParityArithmetic.solve
