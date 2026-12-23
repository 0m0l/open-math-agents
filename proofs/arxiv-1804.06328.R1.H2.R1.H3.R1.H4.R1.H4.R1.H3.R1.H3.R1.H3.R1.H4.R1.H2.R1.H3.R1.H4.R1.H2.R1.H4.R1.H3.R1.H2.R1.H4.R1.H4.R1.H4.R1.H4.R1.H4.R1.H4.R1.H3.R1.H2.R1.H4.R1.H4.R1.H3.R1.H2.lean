import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1
import Mathlib

/-!
# The fourth power bound from the projected difference count

A formula for the multiplicity at a character of prime order p.
For sets of size pk with p coprime to k, write the common count D
of nonzero residue differences as k times a multiple of p². This
uses the Fourier identity together with divisibility of the individual
populations by p. The unit difference excludes D = 0.
-/

namespace SizeParameter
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

private def pop (S : Finset (ZMod N)) (a : ZMod N →+* ZMod q) (x : ZMod q) : ℕ :=
  ∑ s ∈ S, if a s=x then 1 else 0

omit [NeZero N] in
private lemma corr (a : ZMod N →+* ZMod q) (b : ZMod q) (S : Finset (ZMod N)) :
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

theorem parameter :
    ∀ (N p k : ℕ) [NeZero N] [NeZero p], p.Prime → 2<p → p.Coprime k →
    ∀ (S T : Finset (ZMod N)), IsFormallyDual S T → S.card=p*k → T.card=p*k →
    S.card*T.card=N →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) → nu S 1=1 →
    ∀ (d : p ∣ N),
    let f := ZMod.castHom d (ZMod p)
    let P := fun u => (S ×ˢ S).filter fun z => f z.1 - f z.2 = u
    (∀ i : ZMod p, p ∣ (S.filter fun x => f x=i).card) →
    ∃ a : ℕ, 0<a ∧ a<k ∧ p ∣ k-a ∧ nu T (↑(N/p : ℕ)) = p*a ∧
        ∀ u : ZMod p, u≠0 → (P u).card=S.card*(k-a) := by
  intro N p k _ _ pp _ co S T hd e1 e2 _ us un d f P mul
  let : Fact p.Prime := ⟨pp⟩
  have pf (u) : (P u).card = freq f S u := by simp only [freq,P,map_sub]
  have fm (u) : freq f S u = mass S f u := by rw [fibers,mass,sum_filter]
  have same (u : ZMod p) (hu : u ≠ 0) : mass S f 1 = mass S f u := by
    rw [← fm,← fm]
    exact (equal d us u (isUnit_iff_ne_zero.mpr hu)).symm
  let D := mass S f 1
  let v := nu T (↑(N/p : ℕ))
  have pos : 0 < D := by
    apply sum_pos'
    · exact fun _ _ => Nat.zero_le _
    exact ⟨1,by simp,by rw [un]; decide⟩
  have mult : p^2 ∣ D := by
    have link : D = ∑ x, pop S f x * pop S f (x-1) := by
      change mass S f 1 = _
      rw [← fm, corr, ← sum_product']
      simp only [freq,← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
    rw [link]
    have div (i) : p ∣ pop S f i := by
      simpa only [pop,← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] using mul i
    rw [pow_two]
    exact dvd_sum fun i _ => Nat.mul_dvd_mul (div i) (div _)
  have eq : k*(p*k) = D + k*v := by
    have he := count_formula f (N/p) (Nat.div_mul_cancel d).symm hd (e1.trans e2.symm) same
    rw [e1] at he
    apply Nat.eq_of_mul_eq_mul_left pp.pos
    rw [← mul_assoc,← pow_two,mul_add,← mul_assoc p k v]
    exact he
  have dvk : k ∣ D := (Nat.dvd_add_iff_left (dvd_mul_right k v)).mpr
    (by rw [← eq];exact dvd_mul_right k (p*k))
  obtain ⟨b,hb⟩ := (co.symm.pow_right 2).mul_dvd_of_dvd_of_dvd dvk mult
  have pk : 0 < k := Nat.pos_of_ne_zero (fun hz => by
    have h := hd.1.card_pos
    rw [e1,hz,mul_zero] at h; omega)
  have e : p*k = p*(p*b)+v := by
    apply Nat.eq_of_mul_eq_mul_left pk
    rw [eq,hb,mul_add]
    ring
  have pb : p*b < k := by
    have lt : p*b ≤ k := Nat.le_of_mul_le_mul_left (by omega) pp.pos
    exact lt.lt_of_ne (by
      intro h
      have u := co.dvd_of_dvd_mul_left (show p ∣ k*1 by rw [mul_one,← h]; exact dvd_mul_right p b)
      exact pp.not_dvd_one u)
  have bpos : 0 < p*b := by
    rw [hb] at pos
    by_contra! h
    have hz := Nat.eq_zero_of_le_zero h
    rw [pow_two,mul_assoc,mul_assoc,hz,mul_zero,mul_zero] at pos
    omega
  refine ⟨k-p*b, by omega, by omega, ?_, ?_, ?_⟩
  · rw [Nat.sub_sub_self pb.le]
    exact dvd_mul_right _ _
  · change v = _
    rw [Nat.mul_sub,e,Nat.add_sub_cancel_left]
  · intro u hu
    rw [pf,fm,← same u hu,e1,Nat.sub_sub_self pb.le]
    change D = _
    rw [hb]
    ring

end SizeParameter


open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1
theorem fourthPower : ∀ (N p q r l : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p≠q → p≠r → q<r → 2<q →
    0<l → N=p^(l+2)*q^2*r^2 →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T →
    S.card=T.card → S.card*T.card=N → q*r∣S.card →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) → nu S 1=1 →
    (∀ i : ℕ, r∣(S.filter fun y => y.val%r=i).card) →
    2≤l ∧ Even l ∧ (max p r)^4≤N ∧ r^2<S.card := by
  intro N p q r l _ hp hq hr pq pr qr oq lo en S T hd sz card dvd inv unit pop
  have sp := hd.1.card_pos
  have pp := hp.pos
  have qp := hq.pos
  have rp := hr.pos
  have ss : S.card^2=N := by rw [pow_two]; exact (congrArg (S.card*·) sz).trans card
  have fac : 2*S.card.factorization p = l+2 := by
    have eq := congrArg (fun n : ℕ => n.factorization p) (ss.trans en)
    rw [Nat.factorization_pow,Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity),hp.factorization_pow,
      hq.factorization_pow,hr.factorization_pow] at eq
    simpa [Finsupp.single_apply,Ne.symm pq,Ne.symm pr,pq,pr] using eq
  have low : 2≤l := by omega
  have er : Even l := ⟨S.card.factorization p-1,by omega⟩
  have dr := (dvd_mul_left r q).trans dvd
  obtain ⟨k,ek⟩ := dr
  have keq : k^2=p^(l+2)*q^2 := by
    rw [ek,mul_pow,en,mul_comm (p^(l+2)*q^2)] at ss
    exact Nat.eq_of_mul_eq_mul_left (pow_pos rp 2) ss
  have co : r.Coprime k := by
    have c := (((Nat.coprime_primes hr hp).mpr (Ne.symm pr)).pow_right (l+2)).mul_right
      (((Nat.coprime_primes hr hq).mpr qr.ne').pow_right 2)
    rw [← keq] at c
    exact c.of_dvd_right (dvd_pow_self k (by decide))
  have dn : r∣N := by rw [← card,ek]; exact dvd_mul_of_dvd_left (dvd_mul_right r k) _
  have : NeZero r := ⟨hr.ne_zero⟩
  let f := ZMod.castHom dn (ZMod r)
  have div (i : ZMod r) : r∣(S.filter fun x => f x=i).card := by
    have e : (S.filter fun x => f x=i)=S.filter fun x => x.val%r=i.val := by
      apply Finset.filter_congr
      intro x _
      have h : (f x).val=x.val%r := by
        rw [← ZMod.val_natCast,← map_natCast f,ZMod.natCast_zmod_val]
      rw [← h]
      exact ⟨congrArg ZMod.val, fun h => ZMod.val_injective r h⟩
    rw [e];exact pop _
  obtain ⟨a,pa,ak,d,_⟩ := SizeParameter.parameter N r k hr (oq.trans qr) co S T hd
    ek (sz.symm.trans ek) card inv unit dn div
  have rk := Nat.le_of_dvd (Nat.sub_pos_of_lt ak) d
  have rs : r^2<S.card := by
    rw [ek,pow_two]
    exact Nat.mul_lt_mul_of_pos_left (by omega) rp
  refine ⟨low,er,?_,rs⟩
  rcases max_choice p r with ep|ep
  · rw [ep]
    exact Nat.le_of_dvd (NeZero.pos N) (by
      rw [en]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) _) _)
  · rw [ep,← ss,show 4=2*2 by decide,pow_mul]
    exact Nat.pow_le_pow_left rs.le 2

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1.H2 := fourthPower
