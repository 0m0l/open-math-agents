import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1
import Mathlib

/-!
# Separating the two orientations in a parity cover

Suppose one parity class E is supported at a single q residue, the other
at a single p residue. Take a noncentral q class B and its reflection C.
The transforms of E-B and C-E have invariant sum under unit twists that
fix the q and parity coordinates. Their product factors using E-E and
C-B. The latter is supported at multiples of p. Using the even differences
gives invariance of this product under a frequency shift of order p.

Thus the two orientations are roots of the same quadratic along that
shift. A cyclotomic automorphism applied twice fixes each one. Fourier
inversion gives uniform multiplicities on all lifts of a nonzero p
residue, even when counting only the first orientation.
-/
namespace ParityCover
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset Polynomial
variable {N M p q : ℕ} [NeZero N] [NeZero M] [NeZero p] [NeZero q]

noncomputable def corr {α : Type} (A : Finset α) (F : α → ZMod M) (y : ZMod M) :=
  ∑ x ∈ A, chi M y (F x)

-- Transfer an equality on one frequency by the cyclotomic minimal polynomial.
-- The argument follows DualUnits.transfer by Codex 4e1cd5b1.
private lemma transport {α : Type} (A : Finset α) (F : α → ZMod M)
    (u : (ZMod M)ˣ) (y w : ZMod M)
    (eq : corr A F y = corr A F w) :
    corr A F (↑u*y) = corr A F (↑u*w) := by
  let z := Complex.exp (2*Real.pi*Complex.I/(M:ℂ))
  let P (v : ZMod M) := ∑ x ∈ A, (X : ℤ[X])^((F x).val*v.val)
  have hz : IsPrimitiveRoot z M := Complex.isPrimitiveRoot_exp M (NeZero.ne M)
  have he (v x : ZMod M) : z^(x.val*v.val) = chi M v x := by
    unfold z chi
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have hw (v x : ZMod M) :
      (z^(u : ZMod M).val)^(x.val*v.val) = chi M (↑u*v) x := by
    rw [← pow_mul,mul_comm (u : ZMod M).val,pow_mul,he,← chi_nsmul_left,
        nsmul_eq_mul,ZMod.natCast_zmod_val]
  have zero : aeval z (P y-P w) = 0 := by
    simp only [P,map_sub,map_sum,map_pow,aeval_X,he,sub_eq_zero]
    exact eq
  have pos := NeZero.pos M
  have same := hz.pow_of_coprime _ (ZMod.val_coe_unit_coprime u)
  have next : aeval (z ^ (u : ZMod M).val) (P y-P w) = 0 := by
    apply aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.isIntegrallyClosed_dvd (hz.isIntegral pos) zero)
    rw [← cyclotomic_eq_minpoly hz pos,cyclotomic_eq_minpoly same pos]
    exact minpoly.aeval _ _
  simpa only [map_sub,P,map_sum,map_pow,aeval_X,hw,sub_eq_zero,corr] using next

private lemma swap {a b c d : ℂ} (s : a+b=c+d) (h : a*b=c*d) (ne : a≠c) :
    a = d := by
  have f : (a-c)*(a-d) = 0 := by linear_combination a*s-h
  exact sub_eq_zero.mp ((mul_eq_zero.mp f).resolve_left (sub_ne_zero.mpr ne))

private lemma two_steps {α : Type} (A : Finset α) (F : α → ZMod M)
    (G : ZMod M → ℂ) (u : (ZMod M)ˣ) (y : ZMod M)
    (s : ∀ z ∈ [y,↑u*y], corr A F (↑u*z)+G (↑u*z)=corr A F z+G z)
    (h : ∀ z ∈ [y,↑u*y], corr A F (↑u*z)*G (↑u*z)=corr A F z*G z) :
    corr A F (↑u*(↑u*y))=corr A F y := by
  by_cases e : corr A F (↑u*y)=corr A F y
  · exact (transport A F u _ _ e).trans e
  have e' : corr A F (↑u*(↑u*y))≠corr A F (↑u*y) := by
    intro w
    have := transport A F u⁻¹ _ _ w
    exact e (by simpa using this)
  have t := swap (s y (by simp)).symm (h y (by simp)).symm (Ne.symm e)
  exact (swap (s _ (by simp)) (h _ (by simp)) e').trans t.symm

omit [NeZero p] in
private lemma divides_top (l : ℕ) (hp : p.Prime) (em : M=p^(l+2))
    (x : ZMod M) (hx : x≠0) : ∃ k : ℕ, (k:ZMod M)*x=↑(p^(l+1) : ℕ) := by
  have hd : x.val.gcd M ∣ p^(l+2) := by rw [← em];exact Nat.gcd_dvd_right x.val M
  obtain ⟨j,hj,e⟩ := (Nat.dvd_prime_pow hp).mp hd
  have lt : j ≤ l+1 := by
    by_contra! h
    have e' : x.val.gcd M=M := e.trans (by rw [show j=l+2 by omega,em])
    have dv : M ∣ x.val := by simpa only [e'] using Nat.gcd_dvd_left x.val M
    exact hx (by rw [← ZMod.natCast_zmod_val x]; exact (ZMod.natCast_eq_zero_iff _ _).mpr dv)
  obtain ⟨b,hb⟩ := (show x.val.gcd M ∣ p^(l+1) by rw [e];exact pow_dvd_pow _ lt)
  have he := congrArg (fun z : ℤ => (z:ZMod M)) (Nat.gcd_eq_gcd_ab x.val M)
  simp only [Int.cast_natCast,Int.cast_add,Int.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_self,
    zero_mul,add_zero] at he
  refine ⟨((x.val.gcdA M:ZMod M)*b).val,?_⟩
  rw [ZMod.natCast_zmod_val,hb,Nat.cast_mul,he]
  ring

private lemma prime_co {a n : ℕ} (h : a.Prime) (d : a∣n) : (1+n).Coprime a := by
  apply Nat.Coprime.symm
  apply h.coprime_iff_not_dvd.mpr
  intro t
  exact h.not_dvd_one ((Nat.dvd_add_iff_left d).mpr t)

omit [NeZero p] [NeZero N] [NeZero q] in
private lemma twist (l : ℕ) (hp : p.Prime) (hq : q.Prime) (pq : p≠q) (op : 2<p)
    (em : M=p^(l+2)) (en : N=M*2^2*q^2) (F : ZMod N →+* ZMod M)
    (g : ZMod N →+* ZMod q) (h : ZMod N →+* ZMod 2)
    (y : ZMod M) (hy : (p:ZMod M)*y ≠ 0) :
    ∃ (u : (ZMod N)ˣ), g u=1 ∧ h u=1 ∧
      F u*y=y+↑(p^(l+1):ℕ) ∧ F u*↑(p^(l+1):ℕ)=↑(p^(l+1):ℕ) := by
  have cop : (2*q).Coprime M := by
    rw [em]
    exact (((Nat.coprime_primes Nat.prime_two hp).mpr (ne_of_lt op)).mul_left
      ((Nat.coprime_primes hq hp).mpr pq.symm)).pow_right _
  have nz : ((2*q:ℕ):ZMod M)*((p:ZMod M)*y)≠0 :=
    fun e => hy (((ZMod.isUnit_iff_coprime _ _).mpr cop).mul_right_inj.mp
      (e.trans (mul_zero _).symm))
  obtain ⟨k,hk⟩ := divides_top l hp em _ nz
  let n := k*(2*q)*p
  have cp := prime_co hp (show p∣n from dvd_mul_left _ _)
  have cq := prime_co hq (show q∣n from dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _)
  have ct := prime_co Nat.prime_two (show 2∣n from dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _)
  have hc : (1+n).Coprime N := by
    rw [en,em]
    exact ((cp.pow_right _).mul_right (ct.pow_right _)).mul_right (cq.pow_right _)
  refine ⟨ZMod.unitOfCoprime (1+n) hc,?_,?_,?_,?_⟩
  · simp [ZMod.coe_unitOfCoprime,n]
  · simp [ZMod.coe_unitOfCoprime,n,show h 2=0 by rw [map_ofNat];decide]
  · rw [ZMod.coe_unitOfCoprime,map_natCast,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      ← hk]
    simp only [n,Nat.cast_mul]
    ring
  · have ph : (p:ZMod M)*↑(p^(l+1):ℕ)=0 := by
      rw [← Nat.cast_mul,mul_comm p,← pow_succ,← em,ZMod.natCast_self]
    rw [ZMod.coe_unitOfCoprime,map_natCast,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    simp only [n,Nat.cast_mul,mul_assoc,ph,mul_zero,add_zero]

private def dd (F : ZMod N →+* ZMod M) (z : ZMod N × ZMod N) := F (z.1-z.2)

private lemma group_pairs (S : Finset (ZMod N)) (f : ZMod N → ℂ) :
    ∑ z ∈ S ×ˢ S, f (z.1-z.2) = ∑ x, (nu S x:ℂ)*f x := by
  rw [← sum_fiberwise_of_maps_to (g := fun z : ZMod N × ZMod N => z.1-z.2)
      (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun x _ => ?_
  have step : ∑ z ∈ (S ×ˢ S).filter (fun z => z.1-z.2=x), f (z.1-z.2) =
      ∑ _z ∈ (S ×ˢ S).filter (fun z => z.1-z.2=x), f x :=
    sum_congr rfl fun _ hz => congrArg f (mem_filter.mp hz).2
  rw [step,sum_const,nsmul_eq_mul]
  simp [nu,eq_comm]

private lemma joint (S A B : Finset (ZMod N × ZMod N)) (F : ZMod N →+* ZMod M)
    (L : Finset (ZMod N)) (P : ZMod N → Prop) [DecidablePred P]
    (u : (ZMod N)ˣ) (hu : ∀ x, P (↑u*x) ↔ P x)
    (us : ∀ x, nu L (↑u*x)=nu L x)
    (he : S=(L ×ˢ L).filter (fun z => P (z.1-z.2))) (split : S=A∪B)
    (dis : Disjoint A B) (y : ZMod M) :
    corr A (dd F) (F u*y)+corr B (dd F) (F u*y)=
    corr A (dd F) y+corr B (dd F) y := by
  let W (v : ZMod M) (x : ZMod N) := if P x then chi M v (F x) else 0
  have E (v : ZMod M) : corr A (dd F) v+corr B (dd F) v =
      ∑ x, (nu L x:ℂ)*W v x := by
    rw [← group_pairs]
    unfold corr
    rw [← sum_union dis,← split,he,sum_filter]
    rfl
  rw [E,E]
  let perm : Equiv.Perm (ZMod N) :=
    ⟨fun x => ↑u*x,fun x => ↑u⁻¹*x,by intro x;simp,by intro x;simp⟩
  rw [← Equiv.sum_comp perm (fun x => (nu L x:ℂ)*W y x)]
  refine sum_congr rfl fun x _ => ?_
  change _ = (nu L (↑u*x):ℂ)*W y (↑u*x)
  have ch : chi M (F u*y) (F x)=chi M y (F u*F x) := by
    apply (chi_eq_exp_of_intCast _ _ ((F x*(F u*y)).val:ℤ) (by simp)).trans
    exact (chi_eq_exp_of_intCast _ _ _ (by simp;ring)).symm
  simp only [W,us,hu,map_mul,ch]

omit [NeZero N] in
private lemma cross (A B C D : Finset (ZMod N)) (F : ZMod N →+* ZMod M)
    (y : ZMod M) :
    corr (A ×ˢ B) (dd F) y * corr (C ×ˢ D) (dd F) y =
    corr (A ×ˢ D) (dd F) y * corr (C ×ˢ B) (dd F) y := by
  have h (U V : Finset (ZMod N)) : corr (U ×ˢ V) (dd F) y =
      corr U F y * star (corr V F y) := by
    unfold corr
    rw [star_sum,sum_mul_sum,← sum_product']
    simp only [dd,map_sub,chi_sub_right]
  rw [h,h,h,h]
  ring

omit [NeZero p] in
private lemma same (f : ZMod N →+* ZMod p) (F : ZMod N →+* ZMod M)
    (A B : Finset (ZMod N)) (a : ZMod p) (ha : ∀ x∈A, f x=a) (hb : ∀ x∈B, f x=a)
    (y w : ZMod M) (hw : (p:ZMod M)*w=0) :
    corr (A ×ˢ B) (dd F) (y+w)=corr (A ×ˢ B) (dd F) y := by
  refine sum_congr rfl fun z hz => ?_
  obtain ⟨x,hx⟩ := mem_product.mp hz
  have d : p∣(z.1-z.2).val := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [← map_natCast f,ZMod.natCast_zmod_val,map_sub,ha _ x,hb _ hx,sub_self]
  obtain ⟨m,hm⟩ := d
  have e : dd F z = (p:ZMod M)*m := by
    unfold dd
    rw [← ZMod.natCast_zmod_val (z.1-z.2),map_natCast,hm,Nat.cast_mul]
  have z0 : chi M w (dd F z)=1 := by
    rw [chi_eq_exp_of_intCast _ _ 0 (by rw [Int.cast_zero,e,mul_right_comm,hw,zero_mul])]
    simp
  rw [chi_add_left,z0,mul_one]
omit [NeZero p] [NeZero q] in
private lemma rotate (S : Finset (ZMod N)) (f : ZMod N →+* ZMod p)
    (F : ZMod N →+* ZMod M) (g : ZMod N →+* ZMod q) (h : ZMod N →+* ZMod 2)
    (a : ZMod p) (b : ZMod q) (t : ZMod 2)
    (he : ∀ x∈S, h x=t → g x=b) (ho : ∀ x∈S, h x≠t → f x=a)
    (j : ZMod q) (hj : j≠b)
    (u : (ZMod N)ˣ) (gu : g u=1) (hu : h u=1)
    (us : ∀ x, nu S (↑u*x)=nu S x)
    (y w : ZMod M) (hw : (p:ZMod M)*w=0) (hy : F u*y=y+w) (fw : F u*w=w) :
    corr ((S.filter fun x => h x=t) ×ˢ (S.filter fun x => g x=j)) (dd F) (y+(w+w)) =
    corr ((S.filter fun x => h x=t) ×ˢ (S.filter fun x => g x=j)) (dd F) y := by
  let E := S.filter fun x => h x=t
  let O := S.filter fun x => h x≠t
  let B := S.filter fun x => g x=j
  let C := S.filter fun x => g x=b-j+b
  have two (x y : ZMod 2) : x=y ↔ (x=t ↔ y=t) := by
    exact (by decide : ∀ x y t : ZMod 2, x=y ↔ (x=t ↔ y=t)) x y t
  have left : ∀ x∈B, h x≠t := by
    intro x hx hh
    obtain ⟨sx,hg⟩ := mem_filter.mp hx
    exact hj (hg.symm.trans (he x sx hh))
  have right : ∀ x∈C, h x≠t := by
    intro x hx hh
    obtain ⟨sx,hg⟩ := mem_filter.mp hx
    have e := (he x sx hh).symm.trans hg
    exact hj (by linear_combination e)
  have so : ∀ x∈O, f x=a := fun x hx => ho x (mem_filter.mp hx).1 (mem_filter.mp hx).2
  have sc : ∀ x∈C, f x=a := fun x hx => ho x (mem_filter.mp hx).1 (right x hx)
  have sb : ∀ x∈B, f x=a := fun x hx => ho x (mem_filter.mp hx).1 (left x hx)
  let P (x : ZMod N) := h x≠0 ∧ g x=b-j
  have split : (S ×ˢ S).filter (fun z => P (z.1-z.2)) = (E ×ˢ B) ∪ (C ×ˢ E) := by
    ext ⟨x,y⟩
    simp only [P,E,B,C,mem_filter,mem_product,mem_union,map_sub,ne_eq,sub_eq_zero,two (h x) (h y)]
    have l : g x=b → (g x-g y=b-j ↔ g y=j) := by intro e;rw [e];simp
    have r : g y=b → (g x-g y=b-j ↔ g x=b-j+b) := by intro e;rw [e,sub_eq_iff_eq_add]
    have w : g y=j → y∈S → h y≠t := fun g' s' => left y (mem_filter.mpr ⟨s',g'⟩)
    have z : g x=b-j+b → x∈S → h x≠t := fun g' s' => right x (mem_filter.mpr ⟨s',g'⟩)
    grind
  have dis : Disjoint (E ×ˢ B) (C ×ˢ E) := by
    rw [disjoint_left]
    exact fun z hz hz' => right _ (mem_product.mp hz').1 (mem_filter.mp (mem_product.mp hz).1).2
  let R (x : ZMod N) := h x=0
  have split' : (S ×ˢ S).filter (fun z => R (z.1-z.2)) = (E ×ˢ E) ∪ (O ×ˢ O) := by
    ext ⟨x,y⟩
    simp only [R,E,O,mem_filter,mem_product,mem_union,map_sub,sub_eq_zero,two (h x) (h y)]
    tauto
  have dis' : Disjoint (E ×ˢ E) (O ×ˢ O) := by
    rw [disjoint_left]
    exact fun z hz hz' => (mem_filter.mp (mem_product.mp hz').1).2
      (mem_filter.mp (mem_product.mp hz).1).2
  have unit := u.isUnit.map F
  have main := two_steps (E ×ˢ B) (dd F) (corr (C ×ˢ E) (dd F)) unit.unit y
  rw [unit.unit_spec] at main
  have yy : F u*(F u*y)=y+(w+w) := by rw [hy,mul_add,fw,hy,add_assoc]
  rw [← yy]
  apply main
  · intro z _
    exact joint _ _ _ F S P u (by intro x;simp [P,map_mul,hu,gu]) us rfl split dis z
  · intro z hz
    have eq : F u*z=z+w := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl
      · exact hy
      · rw [hy,mul_add,fw,hy]
    have k := joint _ _ _ F S R u (by intro x;simp [R,map_mul,hu]) us rfl split' dis' z
    rw [eq,same f F O O a so so z w hw] at k
    rw [cross,cross E B C E F z,eq,same f F C B a sc sb z w hw,add_right_cancel k]
private lemma inversion {α : Type} (A : Finset α) (F : α → ZMod M) (x : ZMod M) :
    ∑ y, corr A F y * chi M y (-x) =
      (M:ℂ)*((A.filter fun a => F a=x).card:ℂ) := by
  simp only [corr,sum_mul,← chi_add_right,← sub_eq_add_neg]
  rw [sum_comm]
  simp only [sum_chi_eq,sub_eq_zero,← sum_filter,sum_const,nsmul_eq_mul,mul_comm]

omit [NeZero p] in
private lemma shift {α : Type} (A : Finset α) (F : α → ZMod M)
    (t : ZMod M) (f : ZMod M →+* ZMod p) (pt : (p:ZMod M)*t=0)
    (ht : ∀ x, f x≠0 → x*t≠0)
    (hy : ∀ y : ZMod M, (p:ZMod M)*y ≠ 0 → corr A F (y+t)=corr A F y)
    (x z : ZMod M) (e : f x=f z) (ne : f x≠0) :
    (A.filter fun a => F a=x).card=(A.filter fun a => F a=z).card := by
  let D (y : ZMod M) := corr A F y * (chi M y (-x) - chi M y (-z))
  have ch (y a : ZMod M) : chi M y a=chi M 1 (a*y) := by
    apply (chi_eq_exp_of_intCast _ _ ((a*y).val:ℤ) (by simp)).trans
    exact (chi_eq_exp_of_intCast _ _ _ (by simp)).symm
  have eq (y : ZMod M) (h : (p:ZMod M)*y=0) : chi M y (-x) = chi M y (-z) := by
    have d : p∣(x-z).val := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [← map_natCast f,ZMod.natCast_zmod_val,map_sub,e,sub_self]
    obtain ⟨m,hm⟩ := d
    have v : (x-z)*y=0 := by
      rw [← ZMod.natCast_zmod_val (x-z),hm,Nat.cast_mul,mul_right_comm,h,zero_mul]
    rw [ch,ch y (-z)]
    congr 1
    linear_combination -v
  have n1 : chi M t (-x) ≠ 1 := by
    rw [ch,neg_mul]
    exact chi_one_ne_one (neg_ne_zero.mpr (ht x ne))
  have perm := Equiv.sum_comp (Equiv.addRight t) D
  have rel (y : ZMod M) : D (y+t)=D y*chi M t (-x) := by
    dsimp only [D]
    rw [chi_add_left,chi_add_left,← eq t pt,← sub_mul,mul_assoc]
    by_cases h : (p:ZMod M)*y=0
    · rw [eq y h,sub_self,zero_mul,mul_zero,mul_zero]
    · rw [hy y h]
  change ∑ y, D (y+t) = ∑ y, D y at perm
  simp_rw [rel] at perm
  rw [← sum_mul] at perm
  have v : ∑ y, D y=0 := by
    by_contra r
    exact n1 (mul_left_cancel₀ r (perm.trans (mul_one _).symm))
  simp only [D,mul_sub,sum_sub_distrib,inversion,sub_eq_zero] at v
  exact_mod_cast mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne M) : (M:ℂ)≠0) v

omit [NeZero p] in
private lemma top (l : ℕ) (hp : p.Prime) (op : 2<p) (em : M=p^(l+2))
    (f : ZMod M →+* ZMod p) (x : ZMod M) (hx : f x≠0) :
    x*(↑(p^(l+1):ℕ)+↑(p^(l+1):ℕ))≠0 := by
  have n : ¬p∣x.val := by
    intro e
    have v := (ZMod.natCast_eq_zero_iff x.val p).mpr e
    rw [← map_natCast f,ZMod.natCast_zmod_val] at v
    exact hx v
  intro h
  have e : M ∣ (p^(l+1))*(x.val*2) := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_mul,Nat.cast_mul,ZMod.natCast_zmod_val,Nat.cast_ofNat]
    exact (show _ = x*(↑(p^(l+1):ℕ)+↑(p^(l+1):ℕ)) by ring).trans h
  conv_lhs at e => rw [em,pow_succ p (l+1)]
  exact (not_le.mpr op) (Nat.le_of_dvd (by decide)
    ((hp.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) e)).resolve_left n))
private lemma blocks {m : ℕ} [NeZero m] (d : m ∣ M) (n : ℕ) (e : M=m*n) (b : ZMod m) :
    (univ.filter (fun y : ZMod M => ZMod.castHom d (ZMod m) y=b)).card = n := by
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


private lemma total {α : Type} (A : Finset α) (F : α → ZMod M) (l : ℕ)
    (hp : p.Prime) (op : 2<p) (em : M=p^(l+2)) (dp : p∣M)
    (hy : ∀ y : ZMod M, (p:ZMod M)*y ≠ 0 →
      corr A F (y+(↑(p^(l+1):ℕ)+↑(p^(l+1):ℕ)))=corr A F y)
    (a : ZMod p) (ha : a≠0) :
    p^(l+1) ∣ (A.filter fun z => ZMod.castHom dp (ZMod p) (F z)=a).card := by
  let f := ZMod.castHom dp (ZMod p)
  let R := univ.filter fun y => f y=a
  let B := A.filter fun z => f (F z)=a
  obtain ⟨x,hx⟩ := ZMod.castHom_surjective dp a
  change f x=a at hx
  have pw : (p:ZMod M)*↑(p^(l+1):ℕ)=0 := by
    rw [← Nat.cast_mul,mul_comm p,← pow_succ,← em,ZMod.natCast_self]
  have uni (y) (hy' : y∈R) :
      (B.filter fun z => F z=y).card=(A.filter fun z => F z=x).card := by
    have e : f y=a := (mem_filter.mp hy').2
    have eq : (B.filter fun z => F z=y)=(A.filter fun z => F z=y) := by
      ext z
      simp only [B,mem_filter]
      grind
    rw [eq]
    exact shift A F _ f (by rw [mul_add,pw,zero_add]) (top l hp op em f) hy y x
      (e.trans hx.symm) (by rwa [e])
  have s := card_eq_sum_card_fiberwise (s:=B) (t:=R) (f:=F)
    (fun z hz => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩)
  have size : R.card=p^(l+1) := blocks dp _ (by rw [em,pow_succ p (l+1),mul_comm]) a
  change _ ∣ B.card
  rw [s,sum_congr rfl uni,sum_const,size,smul_eq_mul]
  exact dvd_mul_right _ _

theorem solve :
    ∀ (N p q l : ℕ) [NeZero N] [NeZero p] [NeZero q], p.Prime → q.Prime → p≠q →
    2<p → 2<q → N=p^(l+2)*2^2*q^2 → ∀ S : Finset (ZMod N),
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
    ∀ (d:p∣N) (e:q∣N) (c:2∣N),
    let f:=ZMod.castHom d (ZMod p)
    let g:=ZMod.castHom e (ZMod q)
    let h:=ZMod.castHom c (ZMod 2)
    ∀ (a:ZMod p) (b:ZMod q) (t:ZMod 2),
    (∀ x∈S, h x=t → g x=b) → (∀ x∈S, h x≠t → f x=a) →
    ∀ (i:ZMod p) (j:ZMod q), i≠a → j≠b →
    p^(l+1) ∣ (S.filter fun x => f x=i).card * (S.filter fun x => g x=j).card := by
  intro N p q l _ _ _ hp hq pq op _ en S us d e c f g h a b t he ho i j hi hj
  let M := p^(l+2)
  have dp : p∣M := dvd_pow_self p (by omega)
  have dm : M∣N := by rw [en]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  let F := ZMod.castHom dm (ZMod M)
  let A := (S.filter fun x => h x=t) ×ˢ (S.filter fun x => g x=j)
  have main := total A (dd F) l hp op rfl dp
  have pw : (p:ZMod M)*↑(p^(l+1):ℕ)=0 := by
    rw [← Nat.cast_mul,mul_comm p,← pow_succ,ZMod.natCast_self]
  have hz : ∀ y : ZMod M, (p:ZMod M)*y ≠ 0 →
      corr A (dd F) (y+(↑(p^(l+1):ℕ)+↑(p^(l+1):ℕ)))=corr A (dd F) y := by
    intro y hy
    obtain ⟨u,gu,hu,uy,uw⟩ := twist l hp hq pq op rfl en F g h y hy
    exact rotate S f F g h a b t he ho j hj u gu hu (us u) y _ pw uy uw
  have res := main hz (i-a) (sub_ne_zero.mpr hi)
  have eq (z : ZMod N) : ZMod.castHom dp (ZMod p) (F z)=f z := by
    rw [← ZMod.natCast_zmod_val z,map_natCast,map_natCast,map_natCast]
  have sets : (A.filter fun z => ZMod.castHom dp (ZMod p) (dd F z)=i-a)=
      (S.filter fun x => f x=i) ×ˢ (S.filter fun x => g x=j) := by
    ext ⟨x,y⟩
    simp only [A,mem_filter,mem_product,dd,eq,map_sub]
    have w : y∈S → g y=j → f y=a := fun sy gy => ho y sy
      (fun hh => hj (gy.symm.trans (he y sy hh)))
    have v : x∈S → f x=i → h x=t := fun sx fx => by
      by_contra ht
      exact hi (fx.symm.trans (ho x sx ht))
    have z : f y=a → (f x-f y=i-a ↔ f x=i) := fun e => by rw [e];simp
    grind
  rwa [sets,card_product] at res
end ParityCover

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1.H1 := ParityCover.solve
