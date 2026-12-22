import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.Multiplicity

/-! The cyclotomic divisor budgets below are from sobrien032, upstream PR 59740.
They force the index to be a prime or its square. In the square case both explicit
Mersenne factors are prime. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
namespace CyclotomicLayers
open Finset Polynomial ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (master_gen one_add_le_B two_pow_of_no_odd_prime)
private theorem quadruple_tail (L : Finset ℕ) (a : ℕ) (ha : 4 ≤ a)
    (minimum : ∀ q ∈ L, a ≤ q) (gap : ∀ q ∈ L, ∀ s ∈ L, q < s → 4*q+3 ≤ s) :
    (∏ q ∈ L, ((q:ℚ)+1)/((q:ℚ)-1)) ≤ ((a:ℚ)+1)/((a:ℚ)-2) := by
  induction L using Finset.strongInductionOn generalizing a with
  | _ L ih =>
    have ha' : (4:ℚ) ≤ a := by exact_mod_cast ha
    rcases L.eq_empty_or_nonempty with rfl | hn
    · simp only [prod_empty,le_div_iff₀ (by linarith : (0:ℚ) < a-2)]
      linarith
    let m := L.min' hn
    have hm := L.min'_mem hn
    have ham := minimum m hm
    have hm' : (a:ℚ) ≤ m := by exact_mod_cast ham
    have big : 4 ≤ 4*m+3 := by omega
    have tail := ih (L.erase m) (Finset.erase_ssubset hm) (4*m+3) big
      (fun q h => gap m hm q (mem_of_mem_erase h)
        (lt_of_le_of_ne (L.min'_le _ (mem_of_mem_erase h)) (ne_of_mem_erase h).symm))
      (fun q hq s hs => gap q (mem_of_mem_erase hq) s (mem_of_mem_erase hs))
    rw [←Finset.mul_prod_erase L _ hm]
    have positive : (0:ℚ) ≤ ((m:ℚ)+1)/(m-1) := div_nonneg (by linarith) (by linarith)
    calc
      _ ≤ ((m:ℚ)+1)/(m-1) * ((((4*m+3:ℕ):ℚ)+1)/(((4*m+3:ℕ):ℚ)-2)) :=
        mul_le_mul_of_nonneg_left tail positive
      _ ≤ ((m:ℚ)+1)/(m-2) := by
        push_cast
        rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
        nlinarith [sq_nonneg (m:ℚ)]
      _ ≤ ((a:ℚ)+1)/(a-2) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith

private theorem component_one_factor {r u : ℕ} {S : Finset ℕ}
    (pr : ∀ p ∈ S,p.Prime) (bal : r*(∏ p ∈ S,(p+1))=2^u*(∏ p ∈ S,p)) {m : ℕ} (hm : m ∈ S) :
    r*(m+1) ≤ 2^u*m := by
  have comp : (∏ p ∈ S.erase m,p) ≤ ∏ p ∈ S.erase m,(p+1) :=
    Finset.prod_le_prod' fun p _ => Nat.le_succ p
  have pos : 0 < ∏ p ∈ S.erase m,p := Finset.prod_pos fun p h => (pr p (mem_of_mem_erase h)).pos
  rw [←Finset.mul_prod_erase S (fun p : ℕ => p+1) hm,←Finset.mul_prod_erase S (fun p : ℕ => p) hm] at bal
  apply Nat.le_of_mul_le_mul_right _ pos
  calc _ ≤ (r*(m+1))*(∏ p ∈ S.erase m,(p+1)) := Nat.mul_le_mul_left _ comp
       _ = _ := by simpa only [mul_assoc] using bal

/-- A charge-free isolated component forces a specific odd Mersenne index. -/
theorem zero_terminal {r u : ℕ} {S : Finset ℕ}
    (pr : ∀ p ∈ S, p.Prime ∧ 3 < p) (strict : r < 2^u)
    (bal : r*(∏ p ∈ S,(p+1))=2^u*(∏ p ∈ S,p)) :
    ∃ k : ℕ, k.Prime ∧ Odd k ∧ 2^k-1 ∈ S ∧
      2^u ≤ (2^u-r)*2^k ∧ (2^u-r)*2^k ≤ 3*2^u := by
  classical
  have p2 (p) (hp : p ∈ S) : p.Prime ∧ p ≠ 2 := ⟨(pr p hp).1,by have := (pr p hp).2; omega⟩
  have clean : ∀ p : ℕ, p.Prime → p ∣ 2^u → p ∈ ({2} : Finset ℕ) := by
    intro p pp dv
    exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow dv))
  have identity : (2^0+1)*r*(∏ p ∈ S,(p+1))=2^(0+1)*(2^u)*(∏ p ∈ S,p) := by
    calc _ = 2*(r*(∏ p ∈ S,(p+1))) := by ring
         _ = _ := by rw [bal]; ring
  obtain ⟨L,sub,leaves,bound⟩ := master_gen p2 clean (by positivity) identity
    (fun q => ((q:ℚ)+1)/(q-1:ℚ)) (fun p hp => ⟨one_add_le_B (pr p hp).1.two_le,le_rfl⟩)
    (fun _ _ _ _ _ _ h => (h rfl).elim)
  have sq : (r:ℚ) < (2:ℚ)^u := by exact_mod_cast strict
  have scaled : (2:ℚ)^u ≤ r*(∏ q ∈ L,((q:ℚ)+1)/(q-1:ℚ)) := by
    norm_num only [pow_zero,div_one,one_add_one_eq_two,Nat.cast_pow,Nat.cast_ofNat] at bound
    field_simp at bound
    linarith
  have hn : L.Nonempty := by
    by_contra empty
    have eq := Finset.not_nonempty_iff_eq_empty.mp empty
    simp [eq] at scaled
    linarith
  have shape (q) (hq : q ∈ L) : ∃ k : ℕ, k.Prime ∧ Odd k ∧ q+1=2^k := by
    obtain ⟨k,hk⟩ := two_pow_of_no_odd_prime (M:=q+1) (by
      intro c pc c2 dv
      exact c2 (mem_singleton.mp (leaves q hq c pc c2 dv)))
    have eq : 2^k-1=q := by omega
    have kp : k.Prime := Nat.Prime.of_mersenne (by simpa only [mersenne,eq] using (pr q (sub hq)).1)
    refine ⟨k,kp,kp.odd_of_ne_two ?_,hk⟩
    rintro rfl
    have := (pr q (sub hq)).2
    norm_num at hk
    omega
  let m := L.min' hn
  have hm : m ∈ L := L.min'_mem hn
  have m4 : 4 ≤ m := (pr _ (sub hm)).2
  obtain ⟨k,kp,ko,mk⟩ := shape m hm
  have spread (q) (hq : q ∈ L) (s) (hs : s ∈ L) (lt : q < s) : 4*q+3 ≤ s := by
    obtain ⟨j,_,oj,ej⟩ := shape q hq
    obtain ⟨k,_,ok,ek⟩ := shape s hs
    have jk : j < k := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
    have skip : j+2 ≤ k := by obtain ⟨b,hb⟩ := oj; obtain ⟨c,hc⟩ := ok; omega
    have power := Nat.pow_le_pow_right (by decide : 0 < 2) skip
    rw [pow_add] at power
    norm_num at power
    omega
  have tail := quadruple_tail L m m4 (fun q hq => L.min'_le _ hq) spread
  have one := component_one_factor (fun p h => (pr p h).1) bal (sub hm)
  have total := scaled.trans (mul_le_mul_of_nonneg_left tail (Nat.cast_nonneg r))
  have m4q : 4 ≤ (m:ℚ) := by exact_mod_cast m4
  rw [←mul_div_assoc,le_div_iff₀ (by linarith)] at total
  have weak : 2^u*(m-2) ≤ r*(m+1) := by
    exact_mod_cast (by simpa only [Nat.cast_sub (by omega : 2 ≤ m),Nat.cast_ofNat] using total :
      (2:ℚ)^u*((m-2:ℕ):ℚ) ≤ r*(m+1))
  have rep := Nat.sub_add_cancel strict.le
  have cutoff := Nat.sub_add_cancel (show 2 ≤ m by omega)
  have placed : 2^k-1 = m := by omega
  refine ⟨k,kp,ko,(by rw [placed]; exact sub hm),?_,?_⟩
  · rw [←mk]
    nlinarith only [one,rep,congrArg (fun z : ℕ => z*(m+1)) rep]
  · rw [←mk]
    nlinarith only [weak,rep,congrArg (fun z : ℕ => z*(m+1)) rep,congrArg (fun z : ℕ => 2^u*z) cutoff]

private theorem root_expansion {d : ℕ} (od : Odd d) :
    ∃ s k : ℕ, Squarefree s ∧ Odd s ∧ Odd k ∧ (¬Squarefree d → 3≤k) ∧
      ∀ x : ℤ, (cyclotomic d ℤ).eval x=(cyclotomic s ℤ).eval (x^k) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases sq : Squarefree d
    · exact ⟨d,1,sq,od,by decide,fun h => (h sq).elim,by simp⟩
    obtain ⟨p,hp,pd⟩ : ∃ p : ℕ,p.Prime ∧ p*p∣d := by
      by_contra! all
      exact sq (Nat.squarefree_iff_prime_squarefree.mpr all)
    obtain ⟨v,eq⟩ := pd
    have repr : d=p*v*p := by rw [eq]; ring
    have vp : 0<v := by by_contra! z; have := od.pos; simp [show v=0 by omega] at eq; omega
    have pp := hp.pos
    have p2 := hp.two_le
    have vpos := Nat.mul_pos pp vp
    have lt : p*v<d := by rw [repr]; simpa only [Nat.mul_one] using (Nat.mul_lt_mul_of_pos_left hp.one_lt vpos)
    have od' := (Nat.odd_mul.mp (repr ▸ od : Odd (p*v*p)))
    obtain ⟨s,k,hs,os,ok,_,ev⟩ := ih (p*v) lt od'.1
    have p3 : 3≤p := by have := Nat.odd_iff.mp od'.2; omega
    refine ⟨s,p*k,hs,os,od'.2.mul ok,fun _ => (Nat.le_mul_of_pos_right p ok.pos).trans' p3,?_⟩
    intro x
    rw [repr,←cyclotomic_expand_eq_cyclotomic hp (dvd_mul_right p v) ℤ,expand_eval,ev,←pow_mul]

private theorem nat_abs_prod (S : Finset ℕ) (f : ℕ → ℤ) :
    (∏d∈S,f d).natAbs=∏d∈S,(f d).natAbs := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S old ih => rw [Finset.prod_insert old,Finset.prod_insert old,Int.natAbs_mul,ih]

/-- Möbius inversion after division by the leading monomial. -/
theorem normalized_cyclotomic {B s : ℕ} (b8 : 8≤B) (os : Odd s) :
    (((cyclotomic s ℤ).eval (-(B:ℤ))).natAbs : ℚ)/(B:ℚ)^s.totient =
      ∏ i ∈ s.divisors,(1+1/(B:ℚ)^i)^(μ (s/i)) := by
  let f := fun d : ℕ => (((cyclotomic d ℤ).eval (-(B:ℤ))).natAbs : ℚ)/(B:ℚ)^d.totient
  let g := fun d : ℕ => 1+1/(B:ℚ)^d
  have bp : 0<(B:ℚ) := by exact_mod_cast (by omega : 0<B)
  have pos {d : ℕ} (hd : 0<d) : (cyclotomic d ℤ).eval (-(B:ℤ))≠0 := by
    by_cases big : 2<d
    · exact (cyclotomic_pos big (-(B:ℤ))).ne'
    interval_cases d <;> norm_num [cyclotomic_one,cyclotomic_two] <;> omega
  have nf (d : ℕ) (hd : 0<d) : f d ≠ 0 := by
    exact div_ne_zero (Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr (pos hd))) (pow_ne_zero _ bp.ne')
  have ng (d : ℕ) (_ : 0<d) : g d≠0 := by dsimp [g]; positivity
  have fac (d : ℕ) (hd : 0<d) (od : Odd d) : (∏i∈d.divisors,f i)=g d := by
    have val := congrArg (Polynomial.eval (-(B:ℤ))) (prod_cyclotomic_eq_X_pow_sub_one hd ℤ)
    simp only [eval_prod,eval_sub,eval_pow,eval_X,eval_one,od.neg_pow] at val
    have abs : (∏i∈d.divisors,((cyclotomic i ℤ).eval (-(B:ℤ))).natAbs)=B^d+1 := by
      rw [←nat_abs_prod,val,show -(B:ℤ)^d-1 = -((B:ℤ)^d+1) by ring,Int.natAbs_neg]
      exact_mod_cast (Int.natAbs_natCast (B^d+1))
    dsimp only [f,g]
    rw [Finset.prod_div_distrib,←Nat.cast_prod,abs,Finset.prod_pow_eq_pow_sum,Nat.sum_totient]
    push_cast
    field_simp
  have inv := (prod_eq_iff_prod_pow_moebius_eq_on_of_nonzero (R:=ℚ) (s:={d : ℕ | Odd d})
    (fun _ _ hd ho => ho.of_dvd_nat hd) nf ng).mp fac s os.pos os
  rw [Nat.prod_divisorsAntidiagonal' (fun a b => g b^(μ a))] at inv
  exact inv.symm

/-- The aggregate omitted factors are controlled by the first remaining power B³. -/
private theorem product_tail (B : ℕ) (b8 : 8≤B) (E : Finset ℕ) (large : ∀ d∈E,3≤d) :
    (∏d∈E,(1+1/(B:ℚ)^d)) ≤ (((B:ℚ)^3+1)/((B:ℚ)^3-2)) := by
  classical
  let V := E.image (fun d => B^d)
  have inj := Nat.pow_right_injective (by omega : 2≤B)
  have low {d : ℕ} (dh : d∈E) := Nat.pow_le_pow_right (by omega : 0<B) (large d dh)
  have min (q : ℕ) (h : q∈V) : B^3≤q := by
    obtain ⟨d,dh,rfl⟩ := Finset.mem_image.mp h
    exact low dh
  have bp3 : 4≤B^3 := by nlinarith only [b8,Nat.mul_le_mul b8 b8,Nat.mul_le_mul (Nat.mul_le_mul b8 b8) b8]
  have gap (q : ℕ) (hq : q∈V) (r : ℕ) (hr : r∈V) (qr : q<r) : 4*q+3≤r := by
    obtain ⟨d,dh,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨e,eh,rfl⟩ := Finset.mem_image.mp hr
    have de : d<e := (Nat.pow_lt_pow_iff_right (by omega : 1<B)).mp qr
    have h := Nat.pow_le_pow_right (by omega : 0<B) (show d+1≤e by omega)
    rw [pow_succ] at h
    have hq : 4≤B^d := bp3.trans (low dh)
    nlinarith only [Nat.mul_le_mul_right (B^d) b8,h,hq]
  have cut := quadruple_tail V (B^3) bp3 min gap
  rw [Finset.prod_image (fun _ _ _ _ eq => inj eq)] at cut
  push_cast at cut
  apply le_trans _ cut
  apply Finset.prod_le_prod (fun d _ => by positivity)
  intro d dh
  have en : 4≤(B:ℚ)^d := by exact_mod_cast bp3.trans (low dh)
  rw [le_div_iff₀ (by linarith)]
  field_simp
  nlinarith

private theorem tail_numerics {b : ℚ} (hb : 8≤b) :
    1-1/b < (b/(b+1))*((b^3-2)/(b^3+1)) ∧
    (b/(b+1))*((b^3+1)/(b^3-2)) < 1-3/(4*b) ∧
    1 < ((b+1)/b)*((b^3-2)/(b^3+1)) ∧
    ((b+1)/b)*((b^3+1)/(b^3-2)) < 5/4 := by
  obtain ⟨v,hv,rfl⟩ : ∃ v : ℚ, 0≤v ∧ b=v+8 := ⟨b-8,by linarith,by ring⟩
  have bp : 0<v+8 := by positivity
  have hi : 0<(v+8)^3-2 := by
    ring_nf
    positivity
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> rw [←sub_pos] <;> ring_nf <;> positivity

/-- Every squarefree odd cyclotomic block at B≥8 lies just to one side of
its leading monomial, in two disjoint explicit intervals. -/
theorem squarefree_range {B s : ℕ} (b8 : 8≤B) (odd : Odd s) (sq : Squarefree s) :
    let X:=((cyclotomic s ℤ).eval (-(B:ℤ))).natAbs
    let M:=B^s.totient
    (M<X ∧ 4*X<5*M) ∨ (B*M<B*X+M ∧ 4*B*X+3*M<4*B*M) := by
  classical
  intro X M
  let b := (B:ℚ)
  let G := fun d : ℕ => 1+1/b^d
  let E := s.divisors.erase 1
  let H := (b^3+1)/(b^3-2)
  have bp : (8:ℚ)≤b := by dsimp [b]; exact_mod_cast b8
  have pos : 0<b := by linarith
  have hpos : 0<H := by
    apply div_pos (by positivity)
    nlinarith only [bp,show 0≤(b-8)^3 by positivity,show 0≤(b-8)^2 by positivity]
  have gge (d : ℕ) : 1≤G d := le_add_of_nonneg_right (by positivity : (0:ℚ)≤1/b^d)
  have gpo (d : ℕ) : 0<G d := zero_lt_one.trans_le (gge d)
  have all (d : ℕ) (hd : d∈E) : 3≤d := by
    obtain ⟨ne,mem⟩ := mem_erase.mp hd
    have od := odd.of_dvd_nat (Nat.dvd_of_mem_divisors mem)
    obtain ⟨t,e⟩ := od
    omega
  have above : (∏d∈E,G d)≤H := product_tail B b8 E all
  have lower : H⁻¹≤(∏d∈E,G d)⁻¹ := (inv_le_inv₀ hpos (Finset.prod_pos (fun d _ => gpo d))).mpr above
  have squeeze (d : ℕ) : (G d)⁻¹ ≤ (G d)^(μ (s/d)) ∧ (G d)^(μ (s/d))≤G d := by
    have gg := gge d
    have below : (G d)⁻¹ ≤ 1 := (inv_le_one₀ (gpo d)).mpr gg
    by_cases nz : μ (s/d)=0
    · rw [nz,zpow_zero]; exact ⟨below,gg⟩
    rcases (moebius_ne_zero_iff_eq_or.mp nz) with e|e
    · rw [e,zpow_one]; exact ⟨below.trans gg,le_rfl⟩
    · rw [e,zpow_neg_one]; exact ⟨le_rfl,below.trans gg⟩
  let V := ∏d∈E,(G d)^(μ (s/d))
  have bounds : H⁻¹≤V ∧ V≤H := by
    constructor
    · apply lower.trans
      rw [←Finset.prod_inv_distrib]
      exact Finset.prod_le_prod (fun d _ => (inv_pos.mpr (gpo d)).le) (fun d _ => (squeeze d).1)
    · exact (Finset.prod_le_prod (fun d _ => (zpow_pos (gpo d) _).le) (fun d _ => (squeeze d).2)).trans above
  have expression : (X:ℚ)/(M:ℚ)=(1+1/b)^(μ s)*V := by
    have t := normalized_cyclotomic b8 odd
    rw [←Finset.mul_prod_erase s.divisors _ (Nat.one_mem_divisors.mpr odd.pos.ne')] at t
    change (X:ℚ)/b^s.totient = (1+1/b^1)^(μ (s/1))*V at t
    simpa only [M,Nat.cast_pow,pow_one,Nat.div_one] using t
  have bn := tail_numerics bp
  have invH : H⁻¹=(b^3-2)/(b^3+1) := inv_div _ _
  have pos1 : 0 < 1+1/b := by positivity
  have lo := mul_le_mul_of_nonneg_left bounds.1 (zpow_pos pos1 (μ s)).le
  have hi := mul_le_mul_of_nonneg_left bounds.2 (zpow_pos pos1 (μ s)).le
  rw [←expression,invH] at lo
  rw [←expression] at hi
  have mpos : (0:ℚ)<M := by dsimp [M]; positivity
  have z := moebius_ne_zero_iff_eq_or.mp (moebius_ne_zero_iff_squarefree.mpr sq)
  rcases z with z|z
  · rw [z,zpow_one,show 1+1/b=(b+1)/b by field_simp] at lo hi
    have l := (lt_div_iff₀ mpos).mp (bn.2.2.1.trans_le lo)
    have h := (div_lt_iff₀ mpos).mp (hi.trans_lt bn.2.2.2)
    exact Or.inl ⟨by exact_mod_cast (show (M:ℚ)<X by linarith),by exact_mod_cast (show (4:ℚ)*X<5*M by linarith)⟩
  · rw [z,zpow_neg_one,show (1+1/b)⁻¹=b/(b+1) by field_simp] at lo hi
    have l := (lt_div_iff₀ mpos).mp (bn.1.trans_le lo)
    have h := (div_lt_iff₀ mpos).mp (hi.trans_lt bn.2.1)
    field_simp at l h
    have nl : b*M<b*X+M := by linarith
    have nh : 4*b*X+3*M<4*b*M := by linarith
    dsimp only [b] at nl nh
    exact Or.inr ⟨by exact_mod_cast nl,by exact_mod_cast nh⟩

private theorem pure_contradiction {X k m u : ℕ} {S : Finset ℕ} (odd : Odd k) (k3 : 3≤k)
    (ranges : (2^m<X ∧ 4*X<5*2^m) ∨
      (2^k*2^m<2^k*X+2^m ∧ 4*2^k*X+3*2^m<4*2^k*2^m))
    (pr : ∀q∈S,q.Prime ∧ 3<q)
    (bal : X*(∏q∈S,(q+1))=2^u*(∏q∈S,q)) : False := by
  let B:=2^k
  let M:=2^m
  change (M<X ∧ 4*X<5*M) ∨ (B*M<B*X+M ∧ 4*B*X+3*M<4*B*M) at ranges
  have b8 : 8≤B := Nat.pow_le_pow_right (by decide : 0<2) k3
  have mp : 0<M := Nat.two_pow_pos m
  have den := Finset.prod_pos (s:=S) (f:=fun q : ℕ => q) (fun q h => (pr q h).1.pos)
  have more : (∏ q ∈ S,q) ≤ ∏ q ∈ S,(q+1) := Finset.prod_le_prod' (fun q _ => Nat.le_succ q)
  have leu := Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left X more).trans bal.le) den
  have constraint (h : X<2^u) :
      ∃ j : ℕ, Odd j ∧ 2^u≤(2^u-X)*2^j ∧ (2^u-X)*2^j≤3*2^u ∧ 5*2^u≤8*X := by
    obtain ⟨j,pj,oj,_,lo,hi⟩ := zero_terminal pr h bal
    have j3 : 3≤j := by have two := pj.two_le; obtain ⟨i,ei⟩ := oj; omega
    have pow : 8≤2^j := Nat.pow_le_pow_right (by decide : 0<2) j3
    have mul := Nat.mul_le_mul_left (2^u-X) pow
    exact ⟨j,oj,lo,hi,by omega⟩
  rcases ranges with ⟨l,h⟩|⟨l,h⟩
  · have mu : m<u := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (l.trans_le leu)
    have big := Nat.pow_le_pow_right (by decide : 0<2) (show m+1≤u by omega)
    rw [pow_succ] at big
    change M*2≤2^u at big
    obtain ⟨_,_,_,_,viol⟩ := constraint (by omega)
    omega
  · have xm : X<M := by
      by_contra! rev
      have v := Nat.mul_le_mul_left (4*B) rev
      omega
    let D:=M-X
    have de : D+X=M := Nat.sub_add_cancel xm.le
    have v1 : B*D<M := by nlinarith only [l,congrArg (fun z : ℕ => B*z) de]
    have v2 : 3*M<4*B*D := by nlinarith only [h,congrArg (fun z : ℕ => 4*B*z) de]
    have small := Nat.mul_le_mul_right D b8
    have mu : m≤u := by
      by_contra! rev
      have big := Nat.pow_le_pow_right (by decide : 0<2) (show u+1 ≤ m by omega)
      rw [pow_succ] at big
      change 2^u*2≤M at big
      nlinarith only [small,v1,de,leu,big]
    have mm : M≤2^u := Nat.pow_le_pow_right (by decide : 0<2) mu
    obtain ⟨j,oj,lo,hi,gain⟩ := constraint (xm.trans_le mm)
    have um : u=m := by
      by_contra! ne
      have big := Nat.pow_le_pow_right (by decide : 0<2) (show m+1≤u by omega)
      rw [pow_succ] at big
      change M*2≤2^u at big
      omega
    subst u
    change M≤D*2^j at lo
    change D*2^j≤3*M at hi
    have kj : k<j := by
      by_contra! rev
      have x := Nat.mul_le_mul_left D (Nat.pow_le_pow_right (by decide : 0<2) rev)
      change D*2^j≤D*B at x
      nlinarith only [v1,x,lo]
    have ju : k+2≤j := by obtain ⟨v,e⟩ := odd; obtain ⟨w,f⟩ := oj; omega
    have upper := Nat.mul_le_mul_left D (Nat.pow_le_pow_right (by decide : 0<2) ju)
    rw [pow_add] at upper
    change D*(B*4)≤D*2^j at upper
    nlinarith only [upper,hi,v2]

/-- A nonsquarefree odd index forces a strictly positive ternary charge.
The proof allows arbitrary prime support above three, including seven. -/
theorem nonsquarefree_no_dyadic {d u : ℕ} {S : Finset ℕ} (odd : Odd d) (nsq : ¬Squarefree d)
    (pr : ∀q∈S,q.Prime ∧ 3<q)
    (balance : ((Polynomial.cyclotomic d ℤ).eval (-2)).natAbs*(∏q∈S,(q+1))=2^u*(∏q∈S,q)) : False := by
  obtain ⟨s,k,sq,os,ok,high,eq⟩ := root_expansion odd
  have k3 := high nsq
  have b8 : 8≤2^k := Nat.pow_le_pow_right (by decide : 0<2) k3
  have range := squarefree_range b8 os sq
  have ev := eq (-2)
  rw [ok.neg_pow] at ev
  rw [ev] at balance
  apply pure_contradiction (k:=k) (m:=k*s.totient) ok k3 _ pr balance
  simpa only [pow_mul,Nat.cast_pow,Nat.cast_ofNat] using range

end CyclotomicLayers
namespace SourcePartition
open Finset

theorem split_sources {X Y M : ℕ} (T : Finset ℕ) (pr : ∀ p ∈ T, p.Prime ∧ 3 < p)
    (bal : X*Y*(∏ p ∈ T,(p+1)) = M*(∏ p ∈ T,p)) :
    ∃ A ⊆ T, ∃ C ⊆ T, ∃ j k : ℕ, j*k=M ∧
      X*(∏ p ∈ A,(p+1))=j*(∏ p ∈ A,p) ∧ Y*(∏ p ∈ C,(p+1))=k*(∏ p ∈ C,p) := by
  classical
  induction T using Finset.strongInductionOn generalizing X Y with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl | hn
    · exact ⟨∅,Subset.rfl,∅,Subset.rfl,X,Y,by simpa using bal,by simp,by simp⟩
    let q := T.max' hn
    let D := T.erase q
    have hq : q ∈ T := T.max'_mem hn
    have pq := (pr q hq).1
    have small : D ⊂ T := Finset.erase_ssubset hq
    have unspent : ¬q ∣ ∏ p ∈ T,(p+1) := by
      intro hit
      obtain ⟨p,hp,dv⟩ := pq.prime.exists_mem_finset_dvd hit
      have upper : p ≤ q := T.le_max' p hp
      have low := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le pq (by have := (pr q hq).2; omega)
        (pr p hp).1 (by have := (pr p hp).2; omega) dv
      have := pq.two_le
      omega
    have qright : q ∣ M*(∏ p ∈ T,p) := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun p : ℕ => p) hq) _
    have parent : q ∣ X*Y := (pq.dvd_mul.mp (bal.symm ▸ qright)).resolve_right unspent
    have peel (c b : ℕ) (equation : (q*c)*b*(∏ p ∈ T,(p+1))=M*(∏ p ∈ T,p)) :
        ∃ A ⊆ T, ∃ C ⊆ T, ∃ j k : ℕ, j*k=M ∧
          (q*c)*(∏ p ∈ A,(p+1))=j*(∏ p ∈ A,p) ∧ b*(∏ p ∈ C,(p+1))=k*(∏ p ∈ C,p) := by
      have next : (c*(q+1))*b*(∏ p ∈ D,(p+1))=M*(∏ p ∈ D,p) := by
        apply Nat.eq_of_mul_eq_mul_left pq.pos
        calc _ = (q*c)*b*(∏ p ∈ T,(p+1)) := by rw [←Finset.mul_prod_erase T (fun p : ℕ => p+1) hq]; dsimp [D]; ring
             _ = _ := equation
             _ = _ := by rw [←Finset.mul_prod_erase T (fun p : ℕ => p) hq]; dsimp [D]; ring
      obtain ⟨A,aD,C,cD,j,k,cost,left,right⟩ := ih D small (fun p hp => pr p (small.le hp)) next
      have fresh : q ∉ A := by intro hit; exact (Finset.notMem_erase q T) (aD hit)
      refine ⟨insert q A,Finset.insert_subset_iff.mpr ⟨hq,aD.trans small.le⟩,C,cD.trans small.le,j,k,cost,?_,right⟩
      rw [Finset.prod_insert fresh,Finset.prod_insert fresh]
      linear_combination q*left
    rcases pq.dvd_mul.mp parent with ⟨c,eq⟩ | ⟨c,eq⟩
    · subst X
      exact peel c Y bal
    · subst Y
      obtain ⟨C,cT,A,aT,k,j,cost,right,left⟩ := peel c X (by simpa only [Nat.mul_comm X (q*c)] using bal)
      exact ⟨A,aT,C,cT,j,k,by simpa only [Nat.mul_comm] using cost,left,right⟩


end SourcePartition

/- Ternary cost of successive cyclotomic factors of the odd child of a Fermat prime. -/

namespace TernaryCost
open Finset

private theorem split_powers {x y a b : ℕ} (xy : x*y=2^a*3^b) :
    ∃ i j k l : ℕ, x=2^i*3^j ∧ y=2^k*3^l ∧ j+l=b := by
  have dx : x∣2^a*3^b := xy ▸ dvd_mul_right _ _
  obtain ⟨m,n,hm,hn,hx⟩ := exists_dvd_and_dvd_of_dvd_mul dx
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hm
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hn
  have product : (2^i*3^j)*(2^(a-i)*3^(b-j))=2^a*3^b := by
    calc _ = (2^i*2^(a-i))*(3^j*3^(b-j)) := by ac_rfl
         _ = _ := by rw [←pow_add,←pow_add,show i+(a-i)=a by omega,show j+(b-j)=b by omega]
  refine ⟨i,j,a-i,b-j,hx,?_,by omega⟩
  apply Nat.eq_of_mul_eq_mul_left (show 0<2^i*3^j by positivity)
  rw [←hx] at product ⊢
  exact xy.trans product.symm

/-- Every block whose isolated balance cannot be purely dyadic costs one
unit of the total valuation at three. Indices of equal-valued blocks count
separately. -/
theorem list_budget {a b : ℕ} {S : Finset ℕ} (xs : List ℕ)
    (pr : ∀ q∈S, q.Prime ∧ 3<q)
    (paid : ∀ X∈xs, ∀ T : Finset ℕ, T⊆S → ∀ i : ℕ,
      X*(∏ q∈T,(q+1)) ≠ 2^i*(∏ q∈T,q))
    (bal : xs.prod*(∏ q∈S,(q+1))=(2^a*3^b)*(∏ q∈S,q)) :
    xs.length≤b := by
  induction xs generalizing a b S with
  | nil => simp
  | cons X ys ih =>
    rw [List.prod_cons] at bal
    obtain ⟨A,AS,C,CS,x,y,xy,HA,HC⟩ := SourcePartition.split_sources S pr bal
    obtain ⟨i,j,k,l,hx,hy,hl⟩ := split_powers xy
    have first : j≠0 := by
      intro zero
      rw [hx,zero,pow_zero,mul_one] at HA
      exact paid X (by simp) A AS i HA
    rw [hy] at HC
    have rest := ih (fun q hq => pr q (CS hq))
      (fun z hz T hT => paid z (List.mem_cons_of_mem _ hz) T (hT.trans CS)) HC
    simpa only [List.length_cons] using (show ys.length+1≤b by omega)


end TernaryCost

/- Each divisor of an odd binary exponent consumes a power of three. -/
namespace CyclotomicLayers
open Finset Polynomial

private theorem block_product {m : ℕ} (om : Odd m) :
    (∏d∈m.divisors,((cyclotomic d ℤ).eval (-2)).natAbs)=2^m+1 := by
  have E := congrArg (Polynomial.eval (-2 : ℤ)) (prod_cyclotomic_eq_X_pow_sub_one om.pos ℤ)
  simp only [eval_prod,eval_sub,eval_pow,eval_X,eval_one,om.neg_pow] at E
  have abs := congrArg Int.natAbs E
  change Int.natAbsHom (∏i∈m.divisors,(cyclotomic i ℤ).eval (-2)) = _ at abs
  rw [map_prod] at abs
  change (∏i∈m.divisors,((cyclotomic i ℤ).eval (-2)).natAbs)=_ at abs
  rw [abs,show -(2:ℤ)^m-1 = -((2:ℤ)^m+1) by ring,Int.natAbs_neg]
  exact_mod_cast Int.natAbs_natCast (2^m+1)

private theorem three_product (A : Finset ℕ) (f : ℕ → ℕ) (coeff : ∀ d∈A,f d%4=3) :
    (∏d∈A,f d)%4=if A.card%2=0 then 1 else 3 := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert q A fresh ih =>
    rw [Finset.prod_insert fresh,Nat.mul_mod,coeff q (mem_insert_self _ _),
      ih (fun d hd => coeff d (mem_insert_of_mem hd)),card_insert_of_notMem fresh]
    split_ifs <;> omega

/-- The squarefree layers are three modulo four, including the initial layer 3. -/
private theorem squarefree_residue {d : ℕ} (odd : Odd d) (sq : Squarefree d) :
    ((cyclotomic d ℤ).eval (-2)).natAbs%4=3 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h1 : d=1
    · subst d; norm_num [cyclotomic_one]
    have d0 := odd.pos.ne'
    obtain ⟨r,hr,dr⟩ := Nat.exists_prime_and_dvd h1
    have even : 2∣d.divisors.card := by
      rw [Nat.card_divisors d0]
      have h := Finset.dvd_prod_of_mem (fun z => d.factorization z+1)
        (Nat.mem_primeFactors.mpr ⟨hr,dr,d0⟩)
      rwa [Nat.factorization_eq_one_of_squarefree sq hr dr] at h
    let A:=d.divisors.erase d
    let f:=fun i : ℕ => ((cyclotomic i ℤ).eval (-2)).natAbs
    have mem := Nat.mem_divisors_self d d0
    have ac : A.card+1=d.divisors.card := by
      dsimp [A]
      have del := Finset.card_erase_of_mem mem
      have size := Finset.card_pos.mpr (show d.divisors.Nonempty from ⟨d,mem⟩)
      omega
    have three := three_product A f (by
      intro v hv
      obtain ⟨ne,h⟩ := Finset.mem_erase.mp hv
      have dv := Nat.dvd_of_mem_divisors h
      exact ih v (lt_of_le_of_ne (Nat.le_of_dvd odd.pos dv) ne) (odd.of_dvd_nat dv) (sq.squarefree_of_dvd dv))
    rw [if_neg (by omega : A.card%2≠0)] at three
    have total := block_product odd
    change (∏d∈d.divisors,f d)=2^d+1 at total
    rw [←Finset.mul_prod_erase _ _ mem] at total
    change f d*(∏i∈A,f i)=2^d+1 at total
    have m := congrArg (fun n : ℕ => n%4) total
    change (f d*(∏i∈A,f i))%4=(2^d+1)%4 at m
    rw [Nat.mul_mod,three] at m
    have four : 4∣2^d := pow_dvd_pow 2 (by have := odd.pos; omega : 2≤d)
    change f d%4=3
    omega

private theorem list_one (a : ℕ) (ha : 1<a) (xs : List ℕ) (all : ∀p∈xs,p%a=1) : xs.prod%a=1 := by
  induction xs with
  | nil => exact Nat.mod_eq_of_lt ha
  | cons p xs ih =>
    rw [List.prod_cons,Nat.mul_mod,all p (by simp),ih (fun t ht => all t (List.mem_cons_of_mem _ ht))]
    simpa using Nat.mod_eq_of_lt ha

private theorem odd_binary_residue {m p : ℕ} (pm : p.Prime) (np : p≠2) (om : Odd m) (dv : p∣2^m+1) :
    p%8=1 ∨ p%8=3 := by
  let : Fact p.Prime := ⟨pm⟩
  apply (ZMod.exists_sq_eq_neg_two_iff np).mp
  obtain ⟨j,hj⟩ := om
  have z := (ZMod.natCast_eq_zero_iff (2^m+1) p).mpr dv
  push_cast at z
  refine ⟨(2 : ZMod p)^(j+1),?_⟩
  rw [←pow_add,show j+1+(j+1)=m+1 by omega,pow_succ]
  linear_combination -2*z

/-- A forced ordinary binary prime congruent to three modulo four cannot be
paid by a dyadic component. Its successor needs a prime in residue two modulo three. -/
private theorem squarefree_no_dyadic {d u : ℕ} {S : Finset ℕ} (odd : Odd d) (sq : Squarefree d)
    (pr : ∀q∈S,q.Prime ∧ 3<q)
    (balance : ((cyclotomic d ℤ).eval (-2)).natAbs*(∏q∈S,(q+1))=2^u*(∏q∈S,q)) : False := by
  let X:=((cyclotomic d ℤ).eval (-2)).natAbs
  change X*(∏q∈S,(q+1))=2^u*(∏q∈S,q) at balance
  have red : X%4=3 := squarefree_residue odd sq
  have dvd : X ∣ 2^d+1 := by
    rw [←block_product odd]
    exact Finset.dvd_prod_of_mem (fun j => ((cyclotomic j ℤ).eval (-2)).natAbs) (Nat.mem_divisors_self d odd.pos.ne')
  have mem {t : ℕ} (pt : t.Prime) (nt : t≠2) (dv : t ∣ X*(∏ p ∈ S,(p+1))) : t∈S := by
    rw [balance] at dv
    have d2 : ¬t ∣ 2^u := fun h => nt ((Nat.prime_dvd_prime_iff_eq pt Nat.prime_two).mp (pt.dvd_of_dvd_pow h))
    obtain ⟨p,hp,div⟩ := pt.prime.exists_mem_finset_dvd ((pt.dvd_mul.mp dv).resolve_left d2)
    exact (Nat.prime_dvd_prime_iff_eq pt (pr p hp).1).mp div ▸ hp
  have mod3 {p : ℕ} (hp : p∈S) : p%3=1 := by
    have neq : ¬3∣p := by
      intro dv
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (pr p hp).1).mp dv
      have := (pr p hp).2
      omega
    have nplus : ¬3∣p+1 := by
      intro dv
      have three := mem Nat.prime_three (by decide) (dvd_mul_of_dvd_right
        (dv.trans (Finset.dvd_prod_of_mem (fun z : ℕ => z+1) hp)) _)
      have := (pr 3 three).2
      omega
    omega
  have source_one (r : ℕ) (rr : r∈X.primeFactorsList) : r%4=1 := by
    have rp := Nat.prime_of_mem_primeFactorsList rr
    have rd := Nat.dvd_of_mem_primeFactorsList rr
    have nt : r≠2 := by intro e; subst r; omega
    have sr := mem rp nt (dvd_mul_of_dvd_left rd _)
    rcases odd_binary_residue rp nt odd (rd.trans dvd) with good|bad
    · omega
    exfalso
    let z := (r+1)/4
    have ze : r+1=4*z := by dsimp [z]; omega
    have zo : z%2=1 := by dsimp [z]; omega
    have zc : z%3=2 := by have := mod3 sr; omega
    have pos : z ≠ 0 := by omega
    have one : ∀ p ∈ z.primeFactorsList,p%3=1 := by
      intro p hp
      have pp := Nat.prime_of_mem_primeFactorsList hp
      have dv := Nat.dvd_of_mem_primeFactorsList hp
      have ne : p ≠ 2 := by intro e; subst p; omega
      have divides : p ∣ r+1 := by rw [ze]; exact dvd_mul_of_dvd_right dv _
      exact mod3 (mem pp ne (dvd_mul_of_dvd_right
        (divides.trans (Finset.dvd_prod_of_mem (fun q : ℕ => q+1) sr)) _))
    have contra := list_one 3 (by decide) z.primeFactorsList one
    rw [Nat.prod_primeFactorsList pos] at contra
    omega
  have impossible := list_one 4 (by decide) X.primeFactorsList source_one
  rw [Nat.prod_primeFactorsList (by omega : X≠0)] at impossible
  omega

/-- All divisors, including nonsquarefree indices, cost at least one power of three apiece. -/
theorem divisor_budget {m k b : ℕ} {S : Finset ℕ} (odd : Odd m)
    (pr : ∀q∈S,q.Prime ∧ 3<q)
    (bal : (2^m+1)*(∏q∈S,(q+1))=2^k*3^b*(∏q∈S,q)) : m.divisors.card≤b := by
  classical
  let f := fun d : ℕ => ((cyclotomic d ℤ).eval (-2)).natAbs
  let xs := m.divisors.toList.map f
  have len : xs.length=m.divisors.card := by simp [xs]
  have amount : xs.prod=2^m+1 := (m.divisors.prod_map_toList f).trans (block_product odd)
  rw [←len]
  apply TernaryCost.list_budget xs pr _ (by simpa only [amount] using bal)
  intro X hX T sub u pure
  obtain ⟨d,dm,rfl⟩ := List.mem_map.mp hX
  have od := odd.of_dvd_nat (Nat.dvd_of_mem_divisors (Finset.mem_toList.mp dm))
  by_cases sq : Squarefree d
  · exact squarefree_no_dyadic od sq (fun q h => pr q (sub h)) pure
  · exact nonsquarefree_no_dyadic od sq (fun q h => pr q (sub h)) pure

end CyclotomicLayers
namespace PrimitiveDivisors
open Finset Polynomial

private theorem characteristic_order {d p : ℕ} (hd : 0<d) (hp : p.Prime)
    (dv : p ∣ ((cyclotomic d ℤ).eval 2).natAbs) : ordCompl[p] d=orderOf (2:ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  let e := ordCompl[p] d
  have : NeZero ((e : ℕ) : ZMod p) := NeZero.of_not_dvd _ (Nat.not_dvd_ordCompl hp hd.ne')
  have root : (cyclotomic d (ZMod p)).IsRoot 2 := by
    have ev := cyclotomic.eval_apply (2:ℤ) d (Int.castRingHom (ZMod p))
    simp only [eq_intCast,Int.cast_ofNat] at ev
    rw [IsRoot.def,ev,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.natCast_dvd.mpr dv
  have ej : p^(d.factorization p)*e=d := Nat.ordProj_mul_ordCompl_eq_self d p
  exact ((isRoot_cyclotomic_prime_pow_mul_iff_of_charP (p:=p) (k:=d.factorization p)
    (m:=e) (R:=ZMod p)).mp (by rw [ej]; exact root)).eq_orderOf

private theorem raw_dvd {d : ℕ} (_hd : 0<d) :
    ((cyclotomic d ℤ).eval 2).natAbs ∣ 2^d-1 := by
  have D := (cyclotomic.dvd_X_pow_sub_one (n:=d) ℤ)
  have ev := map_dvd (evalRingHom (2:ℤ)) D
  have eq : ((2^d-1:ℕ):ℤ)=2^d-1 := by rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; rfl
  have z : (cyclotomic d ℤ).eval 2 ∣ ((2^d-1:ℕ):ℤ) := by simpa [eq] using ev
  simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr z

private theorem odd_exception {p d : ℕ} (hp : p.Prime) (hd : 0<d) (pd : p∣d)
    (pv : p∣((cyclotomic d ℤ).eval 2).natAbs) :
    (((cyclotomic d ℤ).eval 2).natAbs).factorization p ≤ 1 ∧
    (∀ w : ℕ, w.Prime → w∣d → w≠p → w<p) := by
  have : Fact p.Prime := ⟨hp⟩
  have non : p≠2 := by
    intro eq
    subst p
    have vv := pv.trans (raw_dvd hd)
    have even := dvd_pow_self 2 hd.ne'
    have one : 1≤2^d := Nat.one_le_two_pow
    omega
  have e := characteristic_order hd hp pv
  have ord : ordCompl[p] d∣p-1 := by
    rw [e]
    apply ZMod.orderOf_dvd_card_sub_one
    exact (CharP.cast_eq_zero_iff _ _ _).not.mpr (fun h => non ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  refine ⟨?_,fun w hw wd hwp => ?_⟩
  · let k := d/p
    have mult : k*p=d := Nat.div_mul_cancel pd
    have kp : 0<k := Nat.div_pos (Nat.le_of_dvd hd pd) hp.pos
    have sm : k<d := mult ▸ lt_mul_of_one_lt_right kp hp.one_lt
    have kdiv : k∣d := ⟨p,mult.symm⟩
    have ordk : orderOf (2:ZMod p) ∣ k := by
      rw [←e,←Nat.ordCompl_div_of_dvd hp pd]
      exact Nat.ordCompl_dvd _ _
    let a := 2^k
    have ap : 1<a := one_lt_pow₀ (by decide) kp.ne'
    have av : p∣a-1 := (ZMod.natCast_eq_zero_iff _ _).mp (by
      rw [Nat.cast_sub ap.le,Nat.cast_one,sub_eq_zero]; simpa [a] using orderOf_dvd_iff_pow_eq_one.mp ordk)
    have an : ¬p∣a := fun h => non ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
    have v := padicValNat.pow_sub_pow (p:=p) (n:=p) (hp.odd_of_ne_two non) ap av an hp.ne_zero
    rw [one_pow,padicValNat_self] at v
    have pr := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ (Nat.mem_properDivisors.mpr ⟨kdiv,sm⟩)
    have v1 := map_dvd (evalRingHom (2:ℤ)) pr
    simp only [map_mul,map_sub,map_pow,map_one,coe_evalRingHom,eval_X] at v1
    have eqa : ((a-1:ℕ):ℤ)=2^k-1 := by rw [Nat.cast_sub ap.le]; simp [a]
    have eqb : ((a^p-1:ℕ):ℤ)=2^d-1 := by rw [Nat.cast_sub (one_le_pow₀ ap.le)]; simp [a,←pow_mul,mult]
    rw [←eqa,←eqb] at v1
    have v2 := Int.natAbs_dvd_natAbs.mpr v1
    simp only [Int.natAbs_mul,Int.natAbs_natCast] at v2
    have vpos := sub_one_lt_natAbs_cyclotomic_eval (q:=2) (n:=d)
      (by have := Nat.le_of_dvd hd pd; have := hp.two_le; omega) (by decide)
    change 2-1 < ((cyclotomic d ℤ).eval 2).natAbs at vpos
    have vn : ((cyclotomic d ℤ).eval 2).natAbs≠0 := by omega
    have na : a-1≠0 := by omega
    have nb : a^p-1≠0 := Nat.sub_ne_zero_of_lt (one_lt_pow₀ ap hp.ne_zero)
    have bound := (Nat.factorization_le_iff_dvd (mul_ne_zero na vn) nb).mpr v2 p
    rw [Nat.factorization_mul na vn,Finsupp.add_apply,Nat.factorization_def (a-1) hp,
      Nat.factorization_def (a^p-1) hp,v] at bound
    omega
  · have cop : ¬p∣w := fun h => hwp ((Nat.prime_dvd_prime_iff_eq hp hw).mp h).symm
    have wd' := Nat.dvd_ordCompl_of_dvd_not_dvd (p:=p) wd cop
    have := Nat.le_of_dvd (by have := hp.two_le; omega : 0<p-1) (wd'.trans ord)
    omega

private theorem growth {p k : ℕ} (hp : 3≤p) (hk : 0<k) (h : p=3 → 2≤k) :
    (p:ℝ)*3^k < (2^p-1:ℝ)^k := by
  by_cases e : p=3
  · subst p
    obtain ⟨z,ez⟩ := Nat.exists_eq_add_of_le (h rfl)
    rw [ez,pow_add,pow_add]
    norm_num
    nlinarith [show (3:ℝ)^z ≤ 7^z from pow_le_pow_left₀ (by norm_num) (by norm_num) z, pow_pos (by norm_num : (0:ℝ)<3) z]
  · have grow (n : ℕ) (hn : 4≤n) : 3*n+1 < 2^n := by
      induction n,hn using Nat.le_induction with
      | base => decide
      | succ n hn ih => rw [pow_succ]; omega
    have tup : 3*p+1<2^p := grow p (by omega)
    have rt : 3*(p:ℝ)+1<2^p := by exact_mod_cast tup
    have key : 3*(p:ℝ)<2^p-1 := by linarith
    have ps : (3:ℝ)≤2^p-1 := by
      have pr : (3:ℝ)≤p := by exact_mod_cast hp
      linarith
    obtain ⟨z,ez⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [ez,pow_succ,pow_succ]
    have z0 : 0<(3:ℝ)^z := by positivity
    have zz := mul_lt_mul_of_pos_left key z0
    have mm := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3) ps z) (by linarith : 0≤(2:ℝ)^p-1)
    linarith

private theorem index_factor_large {d p : ℕ} (hd : 1<d) (exc : d≠6) (hp : p.Prime)
    (pd : p∣d) (pv : p∣((cyclotomic d ℤ).eval 2).natAbs) : p < ((cyclotomic d ℤ).eval 2).natAbs := by
  let m := d/p
  have mp : 0 < m := Nat.div_pos (Nat.le_of_dvd hd.le pd) hp.pos
  have em : m*p=d := Nat.div_mul_cancel pd
  have np : p≠2 := by
    intro eq
    subst p
    have vv := pv.trans (raw_dvd hd.le)
    have even := dvd_pow_self 2 hd.ne_zero
    have one : 1≤2^d := Nat.one_le_two_pow
    omega
  have p3 : 3≤p := by have := hp.two_le; omega
  have pt : 0 < m.totient := Nat.totient_pos.mpr mp
  have low := sub_one_pow_totient_le_cyclotomic_eval (q:=(2:ℝ)^p) (one_lt_pow₀ (by norm_num) hp.ne_zero) m
  by_contra! le
  have uz : (cyclotomic d ℤ).eval 2 ≤ (p:ℤ) := by
    have absZ : (cyclotomic d ℤ).eval 2≤(((cyclotomic d ℤ).eval 2).natAbs:ℤ) := by
      rw [Int.natCast_natAbs]; exact le_abs_self _
    exact absZ.trans (by exact_mod_cast le)
  have upper : (cyclotomic d ℝ).eval 2 ≤ (p:ℝ) := by
    have hc := cyclotomic.eval_apply (2:ℤ) d (Int.castRingHom ℝ)
    norm_num at hc
    rw [hc]
    exact_mod_cast uz
  by_cases mulp : p∣m
  · have jump := congrArg (Polynomial.eval (2:ℝ)) (cyclotomic_expand_eq_cyclotomic hp mulp ℝ)
    rw [expand_eval,em] at jump
    have x : p < 2^p-1 := by
      have grow (n : ℕ) (hn : 2≤n) : n+1 < 2^n := by
        induction n,hn using Nat.le_induction with
        | base => decide
        | succ n hn ih => rw [pow_succ]; omega
      have := grow p hp.two_le
      omega
    have xx : (p:ℝ)+1<2^p := by exact_mod_cast (show p+1<2^p by omega)
    have ww : 1≤(2:ℝ)^p-1 := by have := (show (3:ℝ)≤p by exact_mod_cast p3); linarith
    have w := le_self_pow₀ ww pt.ne'
    linarith
  · have jump := congrArg (Polynomial.eval (2:ℝ)) (cyclotomic_expand_eq_cyclotomic_mul hp mulp ℝ)
    rw [expand_eval,eval_mul,em] at jump
    have g := growth p3 pt (fun eq => by
      subst p
      have large : 3 ≤ m := by
        by_contra! h
        have cases : m=1 ∨ m=2 := by omega
        rcases cases with h1|h2
        · have ed : d=3 := by omega
          have w := pv.trans (raw_dvd hd.le)
          rw [ed] at w
          norm_num at w
        · omega
      by_contra! h
      have := Nat.le_of_dvd (by decide : 0<2) (Nat.dvd_two_of_totient_le_one mp (by omega))
      omega)
    have hat := cyclotomic_eval_le_add_one_pow_totient (q:=(2:ℝ)) (by norm_num) m
    norm_num only [Nat.reduceAdd,show (2:ℝ)+1=3 by norm_num] at hat
    have hz := (cyclotomic_pos' m (by norm_num : (1:ℝ)<2)).le
    have hb := mul_le_mul upper hat hz (Nat.cast_nonneg p : (0:ℝ)≤p)
    linarith

private theorem primitive_at {d : ℕ} (hd : 1<d) (exc : d≠6) :
    ∃ p : ℕ, p.Prime ∧ orderOf (2:ZMod p)=d := by
  let V := ((cyclotomic d ℤ).eval 2).natAbs
  have vb : 1<V := by simpa [V] using sub_one_lt_natAbs_cyclotomic_eval (q:=2) hd (by decide)
  by_contra! none
  have bad (p) (hp : p.Prime) (dv : p∣V) : p∣d := by
    by_contra missing
    apply none p hp
    have ord := characteristic_order hd.le hp dv
    rw [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd d hp).mpr (Or.inr missing)] at ord
    exact ord.symm
  obtain ⟨p,hp,pv⟩ := Nat.exists_prime_and_dvd vb.ne'
  have pd := bad p hp pv
  obtain ⟨simple,largest⟩ := odd_exception hp hd.le pd pv
  have only (q : ℕ) (hq : q.Prime) (qv : q∣V) : q=p := by
    by_contra ne
    have qd := bad q hq qv
    have lhs := largest q hq qd ne
    have rhs := (odd_exception hq hd.le qd qv).2 p hp pd (Ne.symm ne)
    omega
  have small : V∣p := by
    apply (Nat.factorization_le_iff_dvd vb.ne_zero hp.ne_zero).mp
    intro q
    by_cases h : q.Prime ∧ q∣V
    · rw [only q h.1 h.2,hp.factorization_self]; exact simple
    · by_cases hq : q.Prime
      · rw [Nat.factorization_eq_zero_of_not_dvd (fun dd => h ⟨hq,dd⟩)]; exact Nat.zero_le _
      · simp [Nat.factorization_eq_zero_of_not_prime _ hq]
  exact (not_lt_of_ge (Nat.le_of_dvd hp.pos small)) (index_factor_large hd exc hp pd pv)

/-- At most one missing nontrivial index can occur, for the exceptional index six. -/
theorem counted_orders {u : ℕ} (hu : 0<u) :
    u.divisors.card ≤ (2^u-1).primeFactors.card+1+(if 6∣u then 1 else 0) := by
  classical
  let O := fun q : ℕ => orderOf (2:ZMod q)
  have sub : (u.divisors.erase 1).erase 6 ⊆ (2^u-1).primeFactors.image O := by
    intro d hd
    obtain ⟨e6,hm⟩ := mem_erase.mp hd
    obtain ⟨e1,dm⟩ := mem_erase.mp hm
    have pd := Nat.pos_of_mem_divisors dm
    have du := Nat.dvd_of_mem_divisors dm
    obtain ⟨p,hp,ord⟩ := primitive_at (by omega) e6
    have dd : orderOf (2:ZMod p)∣u := ord ▸ du
    have dv : p∣2^u-1 := (ZMod.natCast_eq_zero_iff _ _).mp (by
      rw [Nat.cast_sub Nat.one_le_two_pow,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,
        orderOf_dvd_iff_pow_eq_one.mp dd,sub_self])
    exact mem_image.mpr ⟨p,Nat.mem_primeFactors.mpr ⟨hp,dv,Nat.sub_ne_zero_of_lt (one_lt_pow₀ (by decide) hu.ne')⟩,ord⟩
  have sizes := (card_le_card sub).trans card_image_le
  have first := card_erase_add_one (a:=1) (s:=u.divisors) (Nat.mem_divisors.mpr ⟨one_dvd _,hu.ne'⟩)
  by_cases six : 6∣u
  · have h6 : 6∈u.divisors.erase 1 := mem_erase.mpr ⟨by decide,Nat.mem_divisors.mpr ⟨six,hu.ne'⟩⟩
    have sec := card_erase_add_one h6
    simp only [if_pos six]
    omega
  · have h6 : 6∉u.divisors.erase 1 := fun h => six (Nat.dvd_of_mem_divisors (mem_of_mem_erase h))
    rw [erase_eq_of_notMem h6] at sizes
    simp only [if_neg six,Nat.add_zero]
    omega
end PrimitiveDivisors

open Finset
theorem dyadic_divisors {n : ℕ} (hn : n≠0) :
    2^n.primeFactors.card ≤ n.divisors.card := by
  rw [Nat.card_divisors hn]
  calc 2^n.primeFactors.card = ∏ _q∈n.primeFactors,(2:ℕ) := by simp
       _ ≤ _ := Finset.prod_le_prod' (fun q hq => by
         have hh := (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hq)
         omega)

open Finset

theorem two_le_tau {u : ℕ} (hu : 1 < u) : 2 ≤ u.divisors.card := by
  have hp := Finset.card_pos.mpr (show u.divisors.Nonempty from ⟨1,Nat.one_mem_divisors.mpr (by omega)⟩)
  have ne := (Nat.divisors_card_eq_one_iff u).not.mpr (by omega : u ≠ 1)
  omega

theorem prime_of_small_tau {u : ℕ} (hu : 1 < u) (small : u.divisors.card ≤ 2) : u.Prime := by
  have one : u ≠ 1 := by omega
  have ump := Nat.minFac_prime one
  by_contra nf
  have ne : u.minFac ≠ u := fun eq => nf (eq ▸ ump)
  have sub : ({1,u.minFac,u} : Finset ℕ) ⊆ u.divisors := by
    intro j hj
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with e|e|e
    · exact e ▸ Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩
    · exact e ▸ Nat.mem_divisors.mpr ⟨Nat.minFac_dvd u,by omega⟩
    · subst j
      exact Nat.mem_divisors.mpr ⟨dvd_refl _,by omega⟩
  have three : ({1,u.minFac,u} : Finset ℕ).card=3 := by simp [Ne.symm one,ne,Ne.symm ump.ne_one]
  have enough := Finset.card_le_card sub
  omega

theorem prime_or_square {t : ℕ} (large : 1 < t) (budget : t.divisors.card ≤ 3) :
    t.Prime ∨ ∃ p : ℕ, p.Prime ∧ t = p^2 := by
  let p := t.minFac
  have pp : p.Prime := Nat.minFac_prime (by omega)
  let k := t.factorization p
  let u := ordCompl[p] t
  have kp : 0 < k := pp.factorization_pos_of_dvd (by omega) (Nat.minFac_dvd t)
  have decomp : p^k * u = t := Nat.ordProj_mul_ordCompl_eq_self t p
  have up : 0 < u := Nat.ordCompl_pos p (by omega)
  have nd : ¬p ∣ u := Nat.not_dvd_ordCompl pp (by omega)
  have cop : (p^k).Coprime u := (Nat.coprime_pow_left_iff kp p u).mpr (pp.coprime_iff_not_dvd.mpr nd)
  have cards := cop.card_divisors_mul
  rw [decomp, Nat.divisors_prime_pow pp] at cards
  simp only [Finset.card_map, Finset.card_range] at cards
  have one : u=1 := by
    by_contra n
    have low := two_le_tau (show 1<u by omega)
    have bound := Nat.mul_le_mul_left (k+1) low
    omega
  rw [one] at decomp cards
  simp at decomp cards
  have cases : k=1 ∨ k=2 := by omega
  rcases cases with e|e
  · exact Or.inl (by simpa [←decomp,e] using pp)
  · exact Or.inr ⟨p,pp,by simpa [e] using decomp.symm⟩

theorem prime_square_factors {p : ℕ} (hp : p.Prime)
    (budget : (2^(p^2)-1).divisors.card ≤ 5) :
    (2^p-1).Prime ∧ (∑ i ∈ range p, (2^p)^i).Prime := by
  let x : ℕ := 2^p
  let G := ∑ i ∈ range p, x^i
  have xpos : 1<x := one_lt_pow₀ (by decide) hp.ne_zero
  have xbig : 2 ≤ x-1 := by
    have lo : (2:ℕ)^2 ≤ 2^p := Nat.pow_le_pow_right (by decide) hp.two_le
    dsimp [x]
    omega
  have gp : p<G := by
    calc p = ∑ _i ∈ range p, (1:ℕ) := by simp
         _ < G := Finset.sum_lt_sum (fun i _ => one_le_pow₀ xpos.le)
           ⟨1,mem_range.mpr hp.one_lt,by simpa using xpos⟩
  have eq : G*(x-1)=2^(p^2)-1 := by
    rw [show p^2=p*p by ring,pow_mul]
    exact geom_sum_mul_of_one_le xpos.le p
  have cop : G.Coprime (x-1) := by
    by_contra h
    obtain ⟨q,hq,hG,hx⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    letI : Fact q.Prime := ⟨hq⟩
    have one : (x:ZMod q)=1 := by
      have z := (ZMod.natCast_eq_zero_iff (x-1) q).mpr hx
      rwa [Nat.cast_sub xpos.le,Nat.cast_one,sub_eq_zero] at z
    have hz := (ZMod.natCast_eq_zero_iff G q).mpr hG
    have zp : (p:ZMod q)=0 := by simpa [G,one] using hz
    have qp := (Nat.prime_dvd_prime_iff_eq hq hp).mp ((ZMod.natCast_eq_zero_iff p q).mp zp)
    subst q
    have twoeq : (2:ZMod p)=1 := by simpa [x,ZMod.pow_card] using one
    have zero : (1:ZMod p)=0 := by linear_combination twoeq
    exact one_ne_zero zero
  have cards := cop.card_divisors_mul
  rw [eq] at cards
  have sl := two_le_tau xbig
  have gl := two_le_tau (hp.one_lt.trans gp)
  have a := Nat.mul_le_mul_right (x-1).divisors.card gl
  have b := Nat.mul_le_mul_left G.divisors.card sl
  have hxcard : (x-1).divisors.card ≤ 2 := by omega
  have hgcard : G.divisors.card ≤ 2 := by omega
  exact ⟨prime_of_small_tau xbig hxcard,prime_of_small_tau (hp.one_lt.trans gp) hgcard⟩

def H1 : Prop :=
  ∃ B : ℕ, ∀ t : ℕ, t.Prime → (2^t-1).divisors.card ≤ 5 →
    ∀ P : Finset ℕ, 512≤t →
    (∀q∈P,q.Prime ∧ q≠2 ∧ q≠3) → 23∉P → 137∉P → 547∉P →
    (2^(2^t)+1).Prime → 2^(2^t)+1∉P →
    ¬((4∣t ∧ 13∈P) ∨ 6∣t ∨ 9∣t ∨ 14∣t ∨ 22∣t ∨ 5∣t ∨ (58∣t ∧ 13∈P) ∨ 69∣t) →
    let M:=2^t-1
    (2^M+1)*256*(∏q∈P,(q+1))=2^(M+1)*243*(∏q∈P,q) → t≤B

def H2 : Prop :=
  ∃ B : ℕ, ∀ p : ℕ, p.Prime → (2^p-1).Prime → (∑ i ∈ range p, (2^p)^i).Prime →
    let t := p^2
    ∀ P : Finset ℕ, 512≤t →
    (∀q∈P,q.Prime ∧ q≠2 ∧ q≠3) → 23∉P → 137∉P → 547∉P →
    (2^(2^t)+1).Prime → 2^(2^t)+1∉P →
    ¬((4∣t ∧ 13∈P) ∨ 6∣t ∨ 9∣t ∨ 14∣t ∨ 22∣t ∨ 5∣t ∨ (58∣t ∧ 13∈P) ∨ 69∣t) →
    let M:=2^t-1
    (2^M+1)*256*(∏q∈P,(q+1))=2^(M+1)*243*(∏q∈P,q) → t≤B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B,?_⟩
  intro t P ht hp h23 h137 h547 hf hn he
  dsimp only
  intro hl hm hbal
  let M := 2^t-1
  have six : ¬6∣t := fun h => he (Or.inr (Or.inl h))
  have even : 2∣2^t := dvd_pow_self 2 (by omega)
  have pos : 0<2^t := by positivity
  have odd : Odd M := Nat.odd_iff.mpr (by dsimp [M]; omega)
  have big : 8 ≤ M+1 := by
    have b : (2:ℕ)^3 ≤ 2^t := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp [M]
    omega
  have exp : 256*2^(M+1-8)=2^(M+1) := by
    rw [show (256:ℕ)=2^8 by decide,←pow_add]
    congr 1
    omega
  have clean : (2^M+1)*(∏ q∈P,(q+1)) = 2^(M+1-8)*3^5*(∏ q∈P,q) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<256)
    calc 256*((2^M+1)*∏ q∈P,(q+1)) = (2^M+1)*256*(∏ q∈P,(q+1)) := by ring
      _ = 2^(M+1)*243*(∏ q∈P,q) := hbal
      _ = 256*(2^(M+1-8)*3^5*(∏ q∈P,q)) := by rw [←exp]; ring
  have tau := CyclotomicLayers.divisor_budget odd (fun q h => by
    obtain ⟨pr,n2,n3⟩ := hp q h
    exact ⟨pr,by have := pr.two_le; omega⟩) clean
  have dyadic := dyadic_divisors (n:=M) odd.pos.ne'
  have small : M.primeFactors.card ≤ 2 := by
    by_contra! bad
    have b : (2:ℕ)^3 ≤ 2^M.primeFactors.card := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have cnt := PrimitiveDivisors.counted_orders (u:=t) (by omega)
  rw [if_neg six] at cnt
  change (2^t-1).primeFactors.card ≤ 2 at small
  have cut : t.divisors.card ≤ 3 := by omega
  rcases prime_or_square (t:=t) (by omega) cut with pr | ⟨p,pr,eq⟩
  · exact (hA t pr tau P ht hp h23 h137 h547 hf hn he hbal).trans (le_max_left _ _)
  · subst t
    have factors := prime_square_factors pr tau
    exact (hB p pr factors.1 factors.2 P ht hp h23 h137 h547 hf hn he hbal).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
