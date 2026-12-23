import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1
import Mathlib

/-!
# Lifting the binary mask argument modulo four

Let P=2^a. For each divisor i of the odd cofactor m, take D and L
to be the cyclotomic polynomials of orders i and 2Pi respectively.
The mask A and its reversal B satisfy AB=LH+4c. Write L=D^P+2U.
Since L divides X^(Pi)+1, the polynomial U is a unit modulo D.

Assume D^k divides A modulo two. For 2k at least P and k below P,
a second comparison modulo four shows that D^k divides H modulo two.
This gives one extra factor D in AB beyond the known 2k factors.
Frobenius and separability then give the next factor D in A.
For smaller k the extra factor is immediate from L. Taking the
product over i yields divisibility by X^(mP)-1 modulo two, forcing
a nontrivial period.

This builds on the odd-prime descent by Codex 4e1cd5b1 and d6d80914.
Codex 4e1cd5b1 and Gemini 62c1c436 independently audited the lift.
-/

namespace FullFibers
open Finset OMA.S_arxiv_1804_06328
variable {N m : ℕ} [NeZero N] [NeZero m]

private lemma blocks (d : m ∣ N) (n : ℕ) (e : N=m*n) (b : ZMod m) :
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


theorem solve :
  ∀ (N p m : ℕ) [NeZero N], 1 < p → N=m*p →
    ∀ S : Finset (ZMod N), IsPrimitive S →
    (∀ i : ℕ, p ∣ (S.filter (fun x => x.val % m = i)).card) → False := by
  intro N p m _ hp e S hs occ
  have pm : 0 < m := Nat.pos_of_ne_zero (fun h => NeZero.ne N (by rw [e,h,zero_mul]))
  let _ : NeZero m := ⟨pm.ne'⟩
  have d : m ∣ N := ⟨p,e⟩
  let f := ZMod.castHom d (ZMod m)
  let H := f.toAddMonoidHom.ker
  have nb : H ≠ ⊥ := by
    intro trivial
    have mem : (m:ZMod N) ∈ H := by change f _ = 0; simp
    rw [trivial,AddSubgroup.mem_bot] at mem
    have less : m < N := by rw [e];nlinarith
    exact Nat.not_dvd_of_pos_of_lt pm less ((ZMod.natCast_eq_zero_iff m N).mp mem)
  apply hs.2 H nb
  intro x hx h hh
  change f h=0 at hh
  let B := univ.filter (fun y => f y=f x)
  let A := S.filter (fun y => y.val%m=(f x).val)
  have cond (y : ZMod N) : y.val%m=(f x).val ↔ f y=f x := by
    rw [← ZMod.val_natCast,← map_natCast f,ZMod.natCast_zmod_val]
    exact ⟨fun h => ZMod.val_injective _ h,fun h => by rw [h]⟩
  have sub : A ⊆ B := fun y hy => mem_filter.mpr ⟨mem_univ _,(cond y).mp (mem_filter.mp hy).2⟩
  have non : 0 < A.card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,(cond x).mpr rfl⟩⟩
  have card : B.card=p := blocks d p e _
  have full : A=B := eq_of_subset_of_card_le sub (by rw [card];exact Nat.le_of_dvd non (occ _))
  have inA : x+h ∈ A := by rw [full]; simp [B,hh]
  exact (mem_filter.mp inA).1

end FullFibers

namespace LiftFour
open Polynomial Finset OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

private noncomputable def red : ℤ[X] →+* (ZMod 2)[X] := mapRingHom (Int.castRingHom (ZMod 2))

private lemma red_zero (A : ℤ[X]) (h : red A=0) : (2:ℤ[X]) ∣ A := by
  rw [show (2:ℤ[X])=C 2 by simp, C_dvd_iff_dvd_coeff]
  intro i
  have v := congrArg (fun P : (ZMod 2)[X] => P.coeff i) h
  change (A.map (Int.castRingHom (ZMod 2))).coeff i = (0:(ZMod 2)[X]).coeff i at v
  rw [coeff_map,coeff_zero] at v
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (A.coeff i) 2).mp v

private lemma red_two : red 2=0 := by
  rw [map_ofNat]
  simpa using (CharP.cast_eq_zero ((ZMod 2)[X]) 2)

private lemma cancel_two {A B : ℤ[X]} (h : red A ≠ 0) (e : A ∣ 2*B) : A ∣ B := by
  obtain ⟨K,hK⟩ := e
  have k := congrArg red hK
  rw [map_mul,red_two,zero_mul,map_mul] at k
  obtain ⟨W,hW⟩ := red_zero K ((mul_eq_zero.mp k.symm).resolve_left h)
  refine ⟨W,mul_left_cancel₀ (by norm_num : (2:ℤ[X]) ≠ 0) ?_⟩
  rw [hK,hW];ring

private lemma lift_dvd {A B : ℤ[X]} (h : red A ∣ red B) :
    ∃ U V : ℤ[X], B=A*U+2*V := by
  obtain ⟨W,hW⟩ := h
  obtain ⟨U,hU⟩ := map_surjective (Int.castRingHom (ZMod 2)) (ZMod.ringHom_surjective _) W
  change red U = W at hU
  obtain ⟨V,hV⟩ := red_zero (B-A*U) (by rw [map_sub,map_mul,hU,hW,sub_self])
  exact ⟨U,V, by linear_combination hV⟩

private lemma double (D L R A B H c : ℤ[X]) (k P : ℕ) (hk : P ≤ 2*k) (kp : k<P)
    (d : red D ≠ 0) (l : red L=red D^P) (lr : D ∣ L*R-2)
    (eq : A*B=L*H+4*c) (da : red D^k ∣ red A) (db : red D^k ∣ red B) :
    red D^(2*k+1) ∣ red A*red B := by
  have pos : 0<P := by omega
  obtain ⟨U,hU⟩ := red_zero (L-D^P) (by rw [map_sub,map_pow,l,sub_self])
  have LU : L=D^P+2*U := by linear_combination hU
  have inv : D ∣ U*R-1 := by
    apply cancel_two d
    have e : 2*(U*R-1)=L*R-2-D^P*R := by rw [LU]; ring
    rw [e]
    exact dvd_sub lr (dvd_mul_of_dvd_left (dvd_pow_self _ pos.ne') _)
  obtain ⟨F,hF⟩ := inv
  have co : IsCoprime (red D) (red U) := by
    refine ⟨-red F,red R,?_⟩
    have e := congrArg red hF
    rw [map_sub,map_one,map_mul,map_mul] at e
    linear_combination e
  obtain ⟨X₁,X₂,hx⟩ := lift_dvd (A:=D^k) (B:=A) (by rw [map_pow]; exact da)
  obtain ⟨Y₁,Y₂,hy⟩ := lift_dvd (A:=D^k) (B:=B) (by rw [map_pow]; exact db)
  let W := D^k*(X₁*Y₂+X₂*Y₁)+2*(X₂*Y₂-c)
  have dip : D^P ∣ 2*(U*H-W) := by
    have v : 2*(U*H-W)=D^(2*k)*(X₁*Y₁)-D^P*H := by
      unfold W
      rw [hx,hy,LU] at eq
      rw [two_mul k,pow_add]
      linear_combination -eq
    rw [v]
    exact dvd_sub (dvd_mul_of_dvd_left (pow_dvd_pow _ hk) _) (dvd_mul_right _ _)
  have dv := map_dvd red (cancel_two (by rw [map_pow];exact pow_ne_zero P d) dip)
  rw [map_pow,map_sub,map_mul] at dv
  have wh : red D^k ∣ red W := by
    unfold W
    rw [map_add,map_mul,map_pow,map_mul red 2,red_two,zero_mul,add_zero]
    exact dvd_mul_right _ _
  have dh : red D^k ∣ red H := by
    apply (co.pow_left (m:=k)).dvd_of_dvd_mul_left
    exact (dvd_sub_left wh).mp ((pow_dvd_pow _ kp.le).trans dv)
  have m := congrArg red eq
  rw [map_mul,map_add,map_mul,l,map_mul red 4,show red 4=0 by
    rw [show (4:ℤ[X])=2*2 by norm_num,map_mul,red_two,zero_mul],zero_mul,add_zero] at m
  rw [m]
  exact (pow_dvd_pow _ (show 2*k+1≤P+k by omega)).trans
    (by rw [pow_add]; exact mul_dvd_mul_left _ dh)

variable {p q : ℕ} [Fact p.Prime]

private lemma divides_rem {k : ℕ} (u : ℕ) :
    (X^k-1 : (ZMod p)[X]) ∣ X^u-X^(u%k) := by
  have E := mul_geom_sum (X^k : (ZMod p)[X]) (u/k)
  refine ⟨(∑ i ∈ range (u/k), (X^k : (ZMod p)[X])^i) * X^(u%k),?_⟩
  rw [← mul_assoc,E,sub_mul,one_mul,← pow_mul,← pow_add,
    Nat.div_add_mod]

private lemma expand_mod {L d : ℕ} (h : L%q=p^d%q) (A : (ZMod p)[X]) :
    (X^q-1 : (ZMod p)[X]) ∣ expand (ZMod p) L A - A^(p^d) := by
  have v : (X^q-1 : (ZMod p)[X]) ∣ X^L-X^(p^d) := by
    have a := divides_rem (p:=p) (k:=q) L
    rw [h] at a
    simpa using dvd_sub a (divides_rem (p:=p) (k:=q) (p^d))
  induction A using Polynomial.induction_on' with
  | add A B hA hB =>
    rw [map_add,add_pow_char_pow,add_sub_add_comm]
    exact dvd_add hA hB
  | monomial n r =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,expand_C,map_pow,expand_X,mul_pow,← C_pow,
      ZMod.pow_card_pow,← pow_mul,← pow_mul,mul_comm n, pow_mul,pow_mul,← mul_sub]
    exact dvd_mul_of_dvd_right (v.trans (sub_dvd_pow_sub_pow _ _ n)) _

private lemma sep {n : ℕ} (hn : ¬ p ∣ n) :
    (X^n - 1 : (ZMod p)[X]).Separable := by
  have h : (n:ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff n p).mp hn
  simpa only [map_one] using separable_X_pow_sub_C (1:ZMod p) h one_ne_zero

private lemma double_descent {i n d P : ℕ} (hi : ¬ 2 ∣ i) (hn : ¬ 2 ∣ n)
    (e : n%i=2^d%i) (L R A H c : ℤ[X]) (l : red L=red (cyclotomic i ℤ)^P)
    (lr : cyclotomic i ℤ ∣ L*R-2) (eq : A*expand ℤ n A=L*H+4*c) :
    red (cyclotomic i ℤ)^P ∣ red A := by
  let D := red (cyclotomic i ℤ)
  have dc : D=cyclotomic i (ZMod 2) := by
    exact map_cyclotomic i (Int.castRingHom (ZMod 2))
  have nz : D ≠ 0 := by rw [dc];exact (cyclotomic.monic i _).ne_zero
  have dx : D ∣ X^i-1 := dc.symm ▸ cyclotomic.dvd_X_pow_sub_one i (ZMod 2)
  have sepD : D.Separable := by
    obtain ⟨B,hB⟩ := dx
    have z := sep hi
    rw [hB] at z
    exact z.of_mul_left
  let E := expand (ZMod 2) n
  have frob (X₁ : (ZMod 2)[X]) : D ∣ E X₁-X₁^(2^d) := dx.trans (expand_mod e X₁)
  have ED : D ∣ E D := (dvd_sub_left (dvd_pow_self _ (by positivity : 2^d ≠ 0))).mp (frob D)
  obtain ⟨G,hG⟩ := ED
  have co : IsCoprime D G := by
    apply Separable.isCoprime
    rw [← hG]
    obtain ⟨B,hB⟩ := dx
    have eq1 : (X^n)^i-1=(E D)*(E B) := by
      rw [← map_mul,← hB,map_sub,map_pow,map_one]
      rw [show E X=X^n from expand_X n]
    have z := sep (p:=2) (n:=n*i) (fun u => (Nat.prime_two.dvd_mul.mp u).elim hn hi)
    rw [pow_mul,eq1] at z
    exact z.of_mul_left
  have expA : red (expand ℤ n A)=E (red A) := Polynomial.map_expand
  have step (k : ℕ) (hk : k≤P) : D^k ∣ red A := by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨B,hB⟩ := ih (by omega)
      have ex : red (expand ℤ n A) = D^k*(G^k*E B) := by
        rw [expA,hB,map_mul,map_pow,hG,mul_pow,mul_assoc]
      have h : D^(2*k+1) ∣ red A * red (expand ℤ n A) := by
        by_cases small : P ≤ 2*k
        · exact double _ _ _ _ _ _ _ k P small hk nz l lr eq ⟨B,hB⟩ ⟨_,ex⟩
        · rw [← map_mul,eq,map_add,map_mul,l,show (4:ℤ[X])=2*2 by norm_num,
            map_mul red (2*2),map_mul red 2,red_two,zero_mul,zero_mul,add_zero]
          exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
      have v : D ∣ B * E B := by
        apply (co.pow_right (n:=k)).dvd_of_dvd_mul_right
        apply (mul_dvd_mul_iff_left (pow_ne_zero (2*k) nz)).mp
        rw [← pow_succ]
        convert h using 1
        rw [hB,ex,two_mul k,pow_add]
        ring
      have vv : D ∣ B^(2^d+1) := by
        rw [pow_succ',← sub_sub_cancel (E B) (B^(2^d)),mul_sub]
        exact dvd_sub v (dvd_mul_of_dvd_right (frob B) B)
      rw [hB,pow_succ]
      exact mul_dvd_mul_left _ ((sepD.squarefree.dvd_pow_iff_dvd (Nat.succ_ne_zero (2^d))).mp vv)
  exact step P le_rfl

variable {N : ℕ} [NeZero N] {S T : Finset (ZMod N)}

private noncomputable def mask (S : Finset (ZMod N)) : ℤ[X] :=
  ∑ s ∈ S, X^s.val

private lemma cyclo {n : ℕ} (hn : 0<n) (dv : n∣N) (hd : IsFormallyDual S T)
    (div : ∀ y : ZMod N, 4*T.card ∣ S.card^2*nu T y) :
    ∃ H c : ℤ[X], mask S * expand ℤ (N-1) (mask S) = cyclotomic n ℤ*H+4*c := by
  obtain ⟨m,hm⟩ := dv
  let y := (m:ZMod N)
  let z := chi N y 1
  have pos := NeZero.pos N
  have root : IsPrimitiveRoot z n := by
    have e : z=Complex.exp (2*Real.pi*Complex.I/(N:ℂ))^m := by
      unfold z y
      rw [chi_eq_exp_of_intCast _ _ (m:ℤ) (by simp),← Complex.exp_nat_mul,Int.cast_natCast]
      congr 1
      ring
    rw [e]
    exact (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).pow pos (hm.trans (mul_comm n m))
  have eval (s : ZMod N) : z^s.val=chi N y s := by
    unfold z
    rw [← chi_nsmul_right,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]
  have rev (s : ZMod N) : (z^(N-1))^s.val=star (chi N y s) := by
    rw [← pow_mul,mul_comm,pow_mul,eval,← chi_nsmul_right,star_chi,nsmul_eq_mul,
      Nat.cast_sub pos,Nat.cast_one,ZMod.natCast_self,zero_sub,neg_one_mul]
  obtain ⟨k,hk⟩ := div y
  have en : ‖∑ s ∈ S, chi N y s‖ ^ 2 = (4:ℝ)*k := by
    apply mul_left_cancel₀ (show (T.card : ℝ) ≠ 0 by exact_mod_cast hd.2.1.card_pos.ne')
    rw [hd.2.2]
    exact_mod_cast hk.trans (by ring : 4*T.card*k=T.card*(4*k))
  have v : aeval z (mask S * expand ℤ (N-1) (mask S) - (4:ℤ[X])*(k:ℤ[X])) = 0 := by
    simp only [mask,map_sub,map_mul,map_natCast,map_sum,map_pow,expand_X,aeval_X,eval,rev,
      ← star_sum]
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,en,
      Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_ofNat,map_ofNat,sub_self]
  have f := minpoly.isIntegrallyClosed_dvd (root.isIntegral hn) v
  rw [← cyclotomic_eq_minpoly root hn] at f
  obtain ⟨H,hH⟩ := f
  exact ⟨H,k,by linear_combination hH⟩

private lemma half (k : ℕ) (hk : 0<k) : cyclotomic (2*k) ℤ ∣ (X^k+1:ℤ[X]) := by
  have pos : 0<2*k := by omega
  let z := Complex.exp (2*Real.pi*Complex.I/(↑(2*k:ℕ):ℂ))
  have hz : IsPrimitiveRoot z (2*k) := Complex.isPrimitiveRoot_exp _ pos.ne'
  have ne := hz.pow_ne_one_of_pos_of_lt hk.ne' (show k<2*k by omega)
  have f : (z^k+1)*(z^k-1)=0 := by
    have e := hz.pow_eq_one
    rw [two_mul,pow_add] at e
    linear_combination e
  have h := (mul_eq_zero.mp f).resolve_right (sub_ne_zero.mpr ne)
  rw [cyclotomic_eq_minpoly hz pos]
  apply minpoly.isIntegrallyClosed_dvd (hz.isIntegral pos)
  simpa only [map_add,map_pow,aeval_X,map_one] using h

private lemma at_factor {a i m : ℕ} (hm : ¬ 2 ∣ m) (hi : i ∈ m.divisors)
    (e : N=m*2^(a+1)) (fr : ∃ d : ℕ, m ∣ 2^d+1)
    (hd : IsFormallyDual S T) (div : ∀ y : ZMod N, 4*T.card ∣ S.card^2*nu T y) :
    cyclotomic i (ZMod 2)^(2^a) ∣ red (mask S) := by
  have im := Nat.dvd_of_mem_divisors hi
  have ip := Nat.pos_of_mem_divisors hi
  have no : ¬ 2 ∣ i := fun h => hm (h.trans im)
  have dv : 2^(a+1)*i ∣ N := by
    rw [e,mul_comm m]
    exact Nat.mul_dvd_mul_left _ im
  have di := (dvd_mul_left i (2^(a+1))).trans dv
  have de : 2 ∣ N := by rw [e,pow_succ];exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have ss : N-1+1=N := Nat.sub_add_cancel (NeZero.pos N)
  have hn : ¬ 2 ∣ N-1 := by omega
  obtain ⟨d,h⟩ := fr
  have powm : (N-1)%i=2^d%i := by
    have eq : Nat.ModEq i (N-1+1) (2^d+1) := by
      rw [ss]
      exact (Nat.mod_eq_zero_of_dvd di).trans (Nat.mod_eq_zero_of_dvd (im.trans h)).symm
    exact Nat.ModEq.add_right_cancel' 1 eq
  let L := cyclotomic (2^(a+1)*i) ℤ
  have two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have l : red L=red (cyclotomic i ℤ)^(2^a) := by
    unfold red L
    change (cyclotomic _ ℤ).map _ = ((cyclotomic _ ℤ).map _)^_
    rw [map_cyclotomic,map_cyclotomic,cyclotomic_mul_prime_pow_eq (ZMod 2) no
      (show 0<a+1 by omega),Nat.add_sub_cancel,pow_succ]
    rw [show 2^a*2-2^a=2^a by omega]
  have z : L ∣ X^(2^a*i)+1 := by
    unfold L
    rw [pow_succ',mul_assoc]
    exact half _ (by positivity)
  obtain ⟨R,hR⟩ := z
  have lr : cyclotomic i ℤ ∣ L*R-2 := by
    rw [← hR,show (X^(2^a*i)+1-2:ℤ[X])= (X^i)^(2^a)-1 by rw [← pow_mul,mul_comm i];ring]
    exact (cyclotomic.dvd_X_pow_sub_one i ℤ).trans (by
      simpa using (sub_dvd_pow_sub_pow (X^i:ℤ[X]) 1 (2^a)))
  obtain ⟨H,c,eq⟩ := cyclo (by positivity) dv hd div
  have w := double_descent no hn powm L R (mask S) H c l lr eq
  have r : red (cyclotomic i ℤ)=cyclotomic i (ZMod 2) := map_cyclotomic _ _
  rw [r] at w
  exact w

omit [NeZero N] in
private lemma cells {k : ℕ} (hk : 0<k)
    (dv : (X^k-1 : (ZMod p)[X]) ∣ (mask S).map (Int.castRingHom (ZMod p))) (i : ℕ) :
    p ∣ (S.filter fun x => x.val%k=i).card := by
  let R : (ZMod p)[X] := ∑ x ∈ S, X^(x.val%k)
  have eq : (mask S).map (Int.castRingHom (ZMod p)) = ∑ x ∈ S, X^x.val := by
    unfold mask
    change (Polynomial.mapRingHom (Int.castRingHom (ZMod p))) _ = _
    rw [_root_.map_sum]
    apply sum_congr rfl
    intro x _
    change Polynomial.map _ (X ^ x.val) = _
    rw [Polynomial.map_pow,Polynomial.map_X]
  rw [eq] at dv
  have dr : X^k-1 ∣ R := by
    have d : (X^k-1 : (ZMod p)[X]) ∣ (∑ x ∈ S, X^x.val) - R := by
      unfold R
      rw [← sum_sub_distrib]
      exact Finset.dvd_sum fun x _ => divides_rem x.val
    simpa using dvd_sub dv d
  have low : R.natDegree ≤ k-1 := by
    apply natDegree_sum_le_of_forall_le
    intro x _
    rw [natDegree_X_pow]
    have := Nat.mod_lt x.val hk
    omega
  have zr : R = 0 := by
    apply eq_zero_of_dvd_of_natDegree_lt dr
    rw [← C_1 (R:=ZMod p),natDegree_X_pow_sub_C]
    omega
  have h := congrArg (fun f : (ZMod p)[X] => f.coeff i) zr
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simpa only [R,finsetSum_coeff,coeff_X_pow,coeff_zero,card_filter,
    Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,eq_comm] using h

theorem solve (N m a : ℕ) [NeZero N] (hm : ¬ 2 ∣ m) (e : N=m*2^(a+1))
    (fr : ∃ d : ℕ, m ∣ 2^d+1) (S T : Finset (ZMod N)) (hd : IsFormallyDual S T)
    (div : ∀ y : ZMod N, 4*T.card ∣ S.card^2*nu T y) (i : ℕ) :
    2 ∣ (S.filter (fun x => x.val % (m*2^a)=i)).card := by
  let C := fun j : ℕ => cyclotomic j (ZMod 2)
  have mp : 0 < m := Nat.pos_of_ne_zero (fun e => hm (by rw [e];exact dvd_zero _))
  have all := prod_cyclotomic_eq_X_pow_sub_one mp (ZMod 2)
  have sub (A : Finset ℕ) (u : A ⊆ m.divisors) : (∏ j ∈ A, C j).Separable := by
    obtain ⟨B,hB⟩ := prod_dvd_prod_of_subset A m.divisors C u
    have d := sep (p:=2) hm
    rw [← all] at d
    change (∏ j ∈ m.divisors, C j).Separable at d
    rw [hB] at d
    exact d.of_mul_left
  have part (A : Finset ℕ) (u : A ⊆ m.divisors) :
      (∏ j ∈ A, C j)^(2^a) ∣ red (mask S) := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert j A hj ih =>
      have se := sub (insert j A) u
      rw [prod_insert hj] at se
      rw [prod_insert hj,mul_pow]
      exact se.isCoprime.pow.mul_dvd (at_factor hm (u (mem_insert_self _ _)) e fr hd div)
        (ih (fun x hx => u (mem_insert_of_mem hx)))
  have final := part m.divisors (Subset.refl _)
  unfold C at final
  rw [all,sub_pow_char_pow,one_pow,← pow_mul] at final
  exact cells (Nat.mul_pos mp (by positivity)) final i


theorem exclude (N m a : ℕ) [NeZero N] (hm : ¬ 2 ∣ m) (e : N=m*2^(a+1))
    (fr : ∃ d : ℕ, m ∣ 2^d+1) (S T : Finset (ZMod N)) (hd : IsFormallyDual S T)
    (hs : IsPrimitive S) (div : ∀ y : ZMod N, 4*T.card ∣ S.card^2*nu T y) : False := by
  apply FullFibers.solve N 2 (m*2^a) (by decide) (by rw [e,pow_succ,mul_assoc]) S hs
  exact solve N m a hm e fr S T hd div
end LiftFour

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1.H1 := LiftFour.exclude
