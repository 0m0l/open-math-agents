import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1
import Mathlib

/-!
# Cyclic discrepancy correlations

We reuse the irreducible-factor argument of ValH1. Folding at all shifts
forces every correlation of a restricted difference to vanish modulo q.
A support of size q would have every nonzero correlation equal to plus or
minus q. Such shifts preserve the support, hence must be zero. Summing
the remaining diagonal term would make q a square. Joint work by Codex
d6d80914 and 4e1cd5b1.
-/

namespace ValuationMask
open Polynomial Finset OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

variable {q : ℕ} [Fact q.Prime]

private noncomputable def red (q : ℕ) : ℤ[X] →+* (ZMod q)[X] := mapRingHom (Int.castRingHom (ZMod q))

private lemma red_zero (A : ℤ[X]) (h : red q A=0) : (q:ℤ[X]) ∣ A := by
  rw [show (q:ℤ[X])=C (q:ℤ) by simp, C_dvd_iff_dvd_coeff]
  intro i
  have v := congrArg (fun P : (ZMod q)[X] => P.coeff i) h
  change (A.map (Int.castRingHom (ZMod q))).coeff i = (0:(ZMod q)[X]).coeff i at v
  rw [coeff_map,coeff_zero] at v
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (A.coeff i) q).mp v

private lemma red_q : red q (q:ℤ[X])=0 := by
  rw [map_natCast]
  exact CharP.cast_eq_zero _ q

private lemma cancel_q {A B : ℤ[X]} (h : red q A ≠ 0) (e : A ∣ q*B) : A ∣ B := by
  obtain ⟨K,hK⟩ := e
  have k := congrArg (red q) hK
  rw [map_mul,red_q,zero_mul,map_mul] at k
  obtain ⟨W,hW⟩ := red_zero (q:=q) K ((mul_eq_zero.mp k.symm).resolve_left h)
  refine ⟨W,mul_left_cancel₀ (by exact_mod_cast (Fact.out : q.Prime).ne_zero : (q:ℤ[X]) ≠ 0) ?_⟩
  rw [hK,hW];ring

private lemma lift_dvd {A B : ℤ[X]} (h : red q A ∣ red q B) :
    ∃ U V : ℤ[X], B=A*U+q*V := by
  obtain ⟨W,hW⟩ := h
  obtain ⟨U,hU⟩ := map_surjective (Int.castRingHom (ZMod q)) (ZMod.ringHom_surjective _) W
  change red q U = W at hU
  obtain ⟨V,hV⟩ := red_zero (q:=q) (B-A*U) (by rw [map_sub,map_mul,hU,hW,sub_self])
  exact ⟨U,V, by linear_combination hV⟩


private lemma double (D L R A B H c : ℤ[X]) (k P : ℕ) (kp : k≤P) (pos : 0<P)
    (d : red q D ≠ 0) (l : red q L=red q D^P) (lr : D ∣ L*R-q)
    (eq : A*B=L*H+(q:ℤ[X])^2*c) (da : red q D^k ∣ red q A) (db : red q D^k ∣ red q B) :
    red q D^(P+k) ∣ red q A*red q B := by
  obtain ⟨U,hU⟩ := red_zero (q:=q) (L-D^P) (by rw [map_sub,map_pow,l,sub_self])
  have LU : L=D^P+q*U := by linear_combination hU
  have inv : D ∣ U*R-1 := by
    apply cancel_q d
    have e : q*(U*R-1)=L*R-q-D^P*R := by rw [LU]; ring
    rw [e]
    exact dvd_sub lr (dvd_mul_of_dvd_left (dvd_pow_self _ pos.ne') _)
  obtain ⟨F,hF⟩ := inv
  have co : IsCoprime (red q D) (red q U) := by
    refine ⟨-red q F,red q R,?_⟩
    have e := congrArg (red q) hF
    rw [map_sub,map_one,map_mul,map_mul] at e
    linear_combination e
  obtain ⟨X₁,X₂,hx⟩ := lift_dvd (q:=q) (A:=D^k) (B:=A) (by rw [map_pow]; exact da)
  obtain ⟨Y₁,Y₂,hy⟩ := lift_dvd (q:=q) (A:=D^k) (B:=B) (by rw [map_pow]; exact db)
  have dip : D^k ∣ q*(U*H-q*(X₂*Y₂-c)) := by
    have v : q*(U*H-q*(X₂*Y₂-c))=D^k*(D^k*(X₁*Y₁)+q*(X₁*Y₂+X₂*Y₁))-D^P*H := by
      rw [hx,hy,LU] at eq
      linear_combination -eq
    rw [v]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left (pow_dvd_pow _ kp) _)
  have dv := map_dvd (red q) (cancel_q (q:=q) (by rw [map_pow];exact pow_ne_zero k d) dip)
  rw [map_pow,map_sub,map_mul,map_mul,red_q,zero_mul,sub_zero] at dv
  have dh := (co.pow_left (m:=k)).dvd_of_dvd_mul_left dv
  have m := congrArg (red q) eq
  rw [map_mul,map_add,map_mul,l,map_mul,map_pow,red_q,zero_pow (by decide : 2 ≠ 0),
    zero_mul,add_zero] at m
  rw [m,pow_add]
  exact mul_dvd_mul_left _ dh

private lemma advance {f A B : (ZMod q)[X]} {P k : ℕ} (hf : Prime f)
    (a : f^k ∣ A) (b : ¬ f^P ∣ B) (d : f^(P+k) ∣ A*B) : f^(k+1) ∣ A := by
  obtain ⟨W,rfl⟩ := a
  rw [add_comm P,pow_add,mul_assoc,mul_dvd_mul_iff_left (pow_ne_zero _ hf.ne_zero)] at d
  rw [pow_succ]
  exact mul_dvd_mul_left _ (of_not_not fun h => b (hf.pow_dvd_of_dvd_mul_left P h d))

private lemma factor (D L R A B H c : ℤ[X]) (P : ℕ) (pos : 0<P)
    (d : red q D ≠ 0) (se : (red q D).Separable) (l : red q L=red q D^P)
    (lr : D ∣ L*R-q) (eq : A*B=L*H+(q:ℤ[X])^2*c)
    {f : (ZMod q)[X]} (hf : Irreducible f) (fd : f ∣ red q D) :
    f^P ∣ red q A ∨ f^P ∣ red q B := by
  by_contra! contra
  obtain ⟨Z,hZ⟩ := fd
  rw [hZ] at se
  have co := se.isCoprime
  obtain ⟨Y,hY⟩ := map_surjective (Int.castRingHom (ZMod q)) (ZMod.ringHom_surjective _) Z
  change red q Y = Z at hY
  have ind (k : ℕ) (kp : k ≤ P) : f^k ∣ red q A ∧ f^k ∣ red q B := by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨a,b⟩ := ih (by omega)
      have dd := double D L R (A*Y^k) (B*Y^k) (H*(Y^k*Y^k)) (c*(Y^k*Y^k)) k P
        (by omega) pos d l lr (by linear_combination (Y^k*Y^k)*eq)
        (by rw [hZ,mul_pow,map_mul,map_pow,hY]; exact mul_dvd_mul_right a _)
        (by rw [hZ,mul_pow,map_mul,map_pow,hY]; exact mul_dvd_mul_right b _)
      rw [map_mul,map_pow,hY,map_mul,map_pow,hY,mul_mul_mul_comm] at dd
      have m : f^(P+k) ∣ red q A*red q B := by
        apply ((co.pow_left (m:=P+k)).pow_right (n:=k+k)).dvd_of_dvd_mul_right
        rw [pow_add Z]
        exact (pow_dvd_pow_of_dvd (show f ∣ red q D from ⟨Z,hZ⟩) _).trans dd
      exact ⟨advance hf.prime a contra.2 m,advance hf.prime b contra.1 (by rwa [mul_comm])⟩
  exact contra.1 (ind P le_rfl).1
variable {N : ℕ} [NeZero N] {S T : Finset (ZMod N)}

private noncomputable def mask (S : Finset (ZMod N)) : ℤ[X] :=
  ∑ s ∈ S, X^s.val

omit [Fact q.Prime] in
private lemma cyclo {n : ℕ} (hn : 0<n) (dv : n∣N) (hd : IsFormallyDual S T)
    (div : ∀ y : ZMod N, q^2*T.card ∣ S.card^2*nu T y) :
    ∃ H c : ℤ[X], mask S * expand ℤ (N-1) (mask S) = cyclotomic n ℤ*H+(q:ℤ[X])^2*c := by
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
  have en : ‖∑ s ∈ S, chi N y s‖ ^ 2 = (q:ℝ)^2*k := by
    apply mul_left_cancel₀ (show (T.card : ℝ) ≠ 0 by exact_mod_cast hd.2.1.card_pos.ne')
    rw [hd.2.2]
    exact_mod_cast hk.trans (by ring : q^2*T.card*k=T.card*(q^2*k))
  have v : aeval z (mask S * expand ℤ (N-1) (mask S) - (q:ℤ[X])^2*(k:ℤ[X])) = 0 := by
    simp only [mask,map_sub,map_mul,map_natCast,map_sum,map_pow,expand_X,aeval_X,eval,rev,
      ← star_sum]
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,en,
      Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,Complex.ofReal_natCast,sub_self]
  have f := minpoly.isIntegrallyClosed_dvd (root.isIntegral hn) v
  rw [← cyclotomic_eq_minpoly root hn] at f
  obtain ⟨H,hH⟩ := f
  exact ⟨H,k,by linear_combination hH⟩


private lemma geo (k : ℕ) (hk : 0<k) :
    cyclotomic (q*k) ℤ ∣ (∑ j ∈ range q, (X^k:ℤ[X])^j) := by
  have kq : k<q*k := by simpa using Nat.mul_lt_mul_of_pos_right (Fact.out : q.Prime).one_lt hk
  have pos := hk.trans kq
  let z := Complex.exp (2*Real.pi*Complex.I/(↑(q*k:ℕ):ℂ))
  have hz : IsPrimitiveRoot z (q*k) := Complex.isPrimitiveRoot_exp _ pos.ne'
  have ne := hz.pow_ne_one_of_pos_of_lt hk.ne' kq
  rw [cyclotomic_eq_minpoly hz pos]
  apply minpoly.isIntegrallyClosed_dvd (hz.isIntegral pos)
  simp only [map_sum,map_pow,aeval_X]
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  rw [mul_zero,mul_geom_sum,← pow_mul,mul_comm k,hz.pow_eq_one,sub_self]

private lemma sep {n : ℕ} (hn : ¬ q ∣ n) :
    (X^n - 1 : (ZMod q)[X]).Separable := by
  have h : (n:ZMod q) ≠ 0 := mt (ZMod.natCast_eq_zero_iff n q).mp hn
  simpa only [map_one] using separable_X_pow_sub_C (1:ZMod q) h one_ne_zero


theorem solve :
  ∀ (N q m b : ℕ) [NeZero N] [Fact q.Prime], (¬ q ∣ m) → N=m*q^(b+1) →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T →
    (∀ y : ZMod N, q^2*T.card ∣ S.card^2*nu T y) →
    (let A : Polynomial (ZMod q) := ∑ x ∈ S, Polynomial.X^x.val
     let B : Polynomial (ZMod q) := ∑ x ∈ S, Polynomial.X^((N-1)*x.val)
     ∀ f : Polynomial (ZMod q), Irreducible f → f ∣ Polynomial.X^m-1 →
       f^(q^(b+1)) ∣ (Polynomial.X^(m*q^b)-1)*A ∨
       f^(q^(b+1)) ∣ (Polynomial.X^(m*q^b)-1)*B) := by
  intro N q m b _ _ hm e S T hd div
  dsimp only
  intro f hf fm
  have mp : 0 < m := Nat.pos_of_ne_zero (fun h => hm (by rw [h];exact dvd_zero _))
  have hq : q.Prime := Fact.out
  have pos := hq.pos
  have all := prod_cyclotomic_eq_X_pow_sub_one mp (ZMod q)
  have init : f^(q^b) ∣ (X^(m*q^b)-1:(ZMod q)[X]) := by
    have d := pow_dvd_pow_of_dvd fm (q^b)
    rwa [sub_pow_char_pow,one_pow,← pow_mul] at d
  rw [← all] at fm
  obtain ⟨i,hi,fi⟩ := (hf.prime.dvd_finsetProd_iff _).mp fm
  have im := Nat.dvd_of_mem_divisors hi
  have ip := Nat.pos_of_mem_divisors hi
  have no : ¬ q ∣ i := fun h => hm (h.trans im)
  have dv : q^(b+1)*i ∣ N := by
    rw [e,mul_comm m]
    exact Nat.mul_dvd_mul_left _ im
  let D := cyclotomic i ℤ
  let L := cyclotomic (q^(b+1)*i) ℤ
  have d : red q D=cyclotomic i (ZMod q) := map_cyclotomic _ _
  have nz : red q D ≠ 0 := by rw [d];exact (cyclotomic.monic i _).ne_zero
  have se : (red q D).Separable := by
    rw [d]
    obtain ⟨B,hB⟩ := cyclotomic.dvd_X_pow_sub_one i (ZMod q)
    have z := sep no
    rw [hB] at z
    exact z.of_mul_left
  have l : red q L=red q D^(q^(b+1)-q^b) := by
    rw [d]
    change (cyclotomic (q^(b+1)*i) ℤ).map (Int.castRingHom (ZMod q)) = _
    rw [map_cyclotomic,cyclotomic_mul_prime_pow_eq (ZMod q) no
      (show 0<b+1 by omega),Nat.add_sub_cancel]
  have z : L ∣ ∑ j ∈ range q, (X^(q^b*i):ℤ[X])^j := by
    unfold L
    rw [pow_succ',mul_assoc]
    exact geo _ (by positivity)
  obtain ⟨R,hR⟩ := z
  have lr : D ∣ L*R-q := by
    rw [← hR,show (q:ℤ[X])=∑ _j ∈ range q, (1:ℤ[X]) by simp,← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro j _
    rw [mul_comm (q^b),pow_mul,← pow_mul]
    exact (cyclotomic.dvd_X_pow_sub_one i ℤ).trans (by
      simpa using sub_dvd_pow_sub_pow (X^i:ℤ[X]) 1 (q^b*j))
  obtain ⟨H,c,eq⟩ := cyclo (by positivity) dv hd div
  have less : q^b < q^(b+1) := pow_lt_pow_right₀ hq.one_lt (by omega)
  have w := factor D L R _ _ H c _ (Nat.sub_pos_of_lt less) nz se l lr eq hf (by rwa [d])
  have eA : red q (mask S)= ∑ x ∈ S, X^x.val := by
    simp only [mask,map_sum,map_pow,show red q X = X by exact map_X (Int.castRingHom (ZMod q))]
  have eB : red q (expand ℤ (N-1) (mask S))= ∑ x ∈ S, X^((N-1)*x.val) := by
    simp only [mask,map_sum,map_pow,expand_X,show red q X = X by exact map_X (Int.castRingHom (ZMod q)),← pow_mul]
  rw [eA,eB] at w
  have cm : f^(q^b)*f^(q^(b+1)-q^b) = f^(q^(b+1)) := by
    rw [← pow_add,Nat.add_sub_of_le less.le]
  rcases w with w|w
  · exact Or.inl (cm ▸ mul_dvd_mul init w)
  · exact Or.inr (cm ▸ mul_dvd_mul init w)

end ValuationMask


namespace MaskStrips
open Polynomial Finset OMA.S_arxiv_1804_06328

variable {q Q N : ℕ}

private noncomputable def cut (r : ZMod Q) : (ZMod q)[X] →+ (ZMod q)[X] where
  toFun P := P.sum fun n a => if (n:ZMod Q)=r then monomial n a else 0
  map_zero' := by simp
  map_add' P S := Polynomial.sum_add_index P S _ (by simp) (by intros; split <;> simp)

private noncomputable def foldAt (r : ZMod N) : (ZMod q)[X] →+ ZMod q where
  toFun P := P.sum fun n a => if (n:ZMod N)=r then a else 0
  map_zero' := by simp
  map_add' P S := Polynomial.sum_add_index P S _ (by simp) (by intros; split <;> simp)

private lemma cut_mono (r : ZMod Q) (n : ℕ) (a : ZMod q) :
    cut r (C a * X^n) = if (n:ZMod Q)=r then C a * X^n else 0 := by
  rw [C_mul_X_pow_eq_monomial]
  exact sum_monomial_index a (fun k v => if (k:ZMod Q)=r then monomial k v else 0) (by simp)

private lemma fold_mono (r : ZMod N) (n : ℕ) (a : ZMod q) :
    foldAt r (C a * X^n) = if (n:ZMod N)=r then a else 0 := by
  rw [C_mul_X_pow_eq_monomial]
  exact sum_monomial_index a (fun k v => if (k:ZMod N)=r then v else 0) (by simp)

private lemma cut_X (r : ZMod Q) (n : ℕ) :
    cut r (X^n:(ZMod q)[X]) = if (n:ZMod Q)=r then X^n else 0 := by
  simpa using cut_mono r n (1:ZMod q)

private lemma fold_X (r : ZMod N) (n : ℕ) :
    foldAt r (X^n:(ZMod q)[X]) = if (n:ZMod N)=r then 1 else 0 := by
  simpa using fold_mono r n (1:ZMod q)

private lemma fold_zero (r : ZMod N) (P : (ZMod q)[X]) (d : X^N-1 ∣ P) :
    foldAt r P = 0 := by
  obtain ⟨S,rfl⟩ := d
  induction S using Polynomial.induction_on' with
  | add A B ha hb => rw [mul_add,map_add,ha,hb,add_zero]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,sub_mul,one_mul,mul_left_comm,← pow_add,map_sub,
      fold_mono,fold_mono,Nat.cast_add,ZMod.natCast_self,zero_add,sub_self]

variable [Fact q.Prime]

private lemma cut_mul {b : ℕ} (r : ZMod (q^b)) (P S : (ZMod q)[X]) :
    cut r (P^(q^b)*S) = P^(q^b)*cut r S := by
  induction P using Polynomial.induction_on' with
  | add A B ha hb => rw [add_pow_char_pow,add_mul,map_add,ha,hb,add_mul]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,mul_pow,← C_pow,ZMod.pow_card_pow,← pow_mul]
    induction S using Polynomial.induction_on' with
    | add A B ha hb => rw [mul_add,map_add,ha,hb,map_add,mul_add]
    | monomial k c =>
      rw [← C_mul_X_pow_eq_monomial,cut_mono,mul_mul_mul_comm,← C_mul,← pow_add,cut_mono,
        Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,zero_add]
      split
      · rw [C_mul,pow_add,mul_mul_mul_comm (C a) (C c)]
      · rw [mul_zero]

private lemma all_factors {m : ℕ} (hm : ¬ q ∣ m) (Q : ℕ) (P : (ZMod q)[X])
    (d : ∀ f : (ZMod q)[X], Irreducible f → f ∣ X^m-1 → f^Q ∣ P) :
    (X^m-1)^Q ∣ P := by
  have h : (m:ZMod q) ≠ 0 := mt (ZMod.natCast_eq_zero_iff m q).mp hm
  have se : (X^m-1:(ZMod q)[X]).Separable := by
    simpa only [map_one] using separable_X_pow_sub_C (1:ZMod q) h one_ne_zero
  suffices ∀ A : (ZMod q)[X], A ∣ X^m-1 → A^Q ∣ P from this _ (dvd_refl _)
  intro A
  induction A using WfDvdMonoid.induction_on_irreducible with
  | zero =>
    intro hA
    obtain ⟨B,hB⟩ := hA
    rw [hB,zero_mul] at se
    exact (se.ne_zero rfl).elim
  | unit A hA => exact fun _ => (hA.pow Q).dvd
  | mul A f _ hf ih =>
    intro hA
    have s := se
    obtain ⟨B,hB⟩ := hA
    rw [hB] at s
    rw [mul_pow]
    apply s.of_mul_left.isCoprime.pow.mul_dvd
    · exact d f hf ((dvd_mul_right f A).trans ⟨B,hB⟩)
    · exact ih ((dvd_mul_left A f).trans ⟨B,hB⟩)

private lemma vanish {m b : ℕ} (hm : ¬ q ∣ m) (e : N=m*q^b)
    (A B : (ZMod q)[X]) (r : ZMod (q^b)) (t : ZMod N)
    (d : ∀ f : (ZMod q)[X], Irreducible f → f ∣ X^m-1 →
      f^(q^b) ∣ A ∨ f^(q^b) ∣ B) : foldAt t (cut r A * B) = 0 := by
  apply fold_zero
  rw [e,pow_mul,← one_pow (q^b) (M:=(ZMod q)[X]),← sub_pow_char_pow]
  apply all_factors hm
  intro f hf fm
  rcases d f hf fm with a|a
  · obtain ⟨C,hC⟩ := a
    rw [hC,cut_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  · exact dvd_mul_of_dvd_right a _

variable [NeZero N]
private lemma backwards (S : Finset (ZMod N)) (h : ZMod N) (n : ℕ) :
    foldAt h (X^n * ∑ x ∈ S, (X:(ZMod q)[X])^((N-1)*x.val)) =
    if (n:ZMod N)-h ∈ S then 1 else 0 := by
  have eq (x : ZMod N) : (↑(n+(N-1)*x.val):ZMod N)=h ↔ (n:ZMod N)-h=x := by
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (NeZero.pos N),Nat.cast_one,ZMod.natCast_self,
      ZMod.natCast_zmod_val,zero_sub,neg_one_mul,← sub_eq_add_neg,sub_eq_iff_eq_add,
      sub_eq_iff_eq_add,add_comm]
  rw [Finset.mul_sum,map_sum]
  simp only [← pow_add,fold_X,eq]
  simp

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



private lemma no_prime {m : ℕ} (hm : ¬ q ∣ m) (π : ZMod N →+* ZMod Q)
    (ann : ∀ t, π t=0 → (m:ZMod N)*t=0) (r : ZMod Q)
    (c : ZMod N → ℤ) (small : ∀ x, |c x| ≤ 1) (supp : ∀ x, c x ≠ 0 → π x=r)
    (div : ∀ t, (q:ℤ) ∣ ∑ x, c x*c (x+t)) :
    (univ.filter fun x => c x ≠ 0).card ≠ q := by
  intro card
  let A := univ.filter fun x => c x ≠ 0
  let F (t : ZMod N) := ∑ x, c x*c (x+t)
  have hq : q.Prime := Fact.out
  have ca : A.card=q := card
  have mem (x : ZMod N) : x ∈ A ↔ c x ≠ 0 := by simp [A]
  have sum (t : ZMod N) : F t=∑ x ∈ A, c x*c (x+t) := by
    refine (sum_subset (subset_univ A) ?_).symm
    intro x _ h
    rw [not_not.mp (mt (mem x).mpr h),zero_mul]
  have diag : F 0=q := by
    rw [sum]
    calc
      _ = ∑ _x ∈ A, (1:ℤ) := by
        refine sum_congr rfl fun x hx => ?_
        have h := (mem x).mp hx
        have b := small x
        rw [abs_le] at b
        rw [add_zero]
        rcases (show c x = 1 ∨ c x = -1 by omega) with u|u <;> rw [u] <;> norm_num
      _ = _ := by simp [ca]
  have off (t : ZMod N) (ne : t ≠ 0) : F t=0 := by
    by_contra v
    have low : (q:ℤ) ≤ |F t| := Int.le_of_dvd (abs_pos.mpr v) (by
      rcases le_total 0 (F t) with e|e
      · rw [abs_of_nonneg e];exact div t
      · rw [abs_of_nonpos e];exact dvd_neg.mpr (div t))
    have full (x : ZMod N) (hx : x ∈ A) : x+t ∈ A := by
      by_contra empty
      have z := not_not.mp (mt (mem (x+t)).mpr empty)
      have bound : |F t| ≤ ((A.erase x).card:ℤ) := by
        rw [sum,← add_sum_erase _ _ hx,z,mul_zero,zero_add]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc
          _ ≤ ∑ _y ∈ A.erase x, (1:ℤ) := by
            refine sum_le_sum fun y _ => ?_
            rw [abs_mul]
            exact mul_le_one₀ (small _) (abs_nonneg _) (small _)
          _ = _ := by simp
      rw [card_erase_of_mem hx,ca] at bound
      have := hq.pos
      omega
    have perm : (∑ x ∈ A, (x+t)) = ∑ x ∈ A, x := by
      exact sum_nbij (fun x => x+t) (fun x hx => full x hx)
        (fun _ _ _ _ h => add_right_cancel h) (by
          intro y hy
          have sub : A.image (fun x => x+t) ⊆ A := image_subset_iff.mpr full
          have eq := eq_of_subset_of_card_le sub (by
            rw [card_image_of_injective _ (fun _ _ h => add_right_cancel h)])
          obtain ⟨x,hx,h⟩ := mem_image.mp (eq.symm ▸ hy : y ∈ A.image (fun x => x+t))
          exact ⟨x,hx,h⟩) (by intros;rfl)
    rw [sum_add_distrib,sum_const,ca,nsmul_eq_mul] at perm
    have z : (q:ZMod N)*t=0 := add_left_cancel (perm.trans (add_zero _).symm)
    obtain ⟨x,hx⟩ := card_pos.mp (ca.symm ▸ hq.pos : 0 < A.card)
    have h := supp (x+t) ((mem _).mp (full x hx))
    rw [map_add,supp x ((mem _).mp hx)] at h
    have w := ann t (add_left_cancel (h.trans (add_zero _).symm))
    obtain ⟨a,b,ab⟩ := (show IsCoprime (q:ZMod N) (m:ZMod N) from by
      simpa using (hq.coprime_iff_not_dvd.mpr hm).isCoprime.map (Int.castRingHom (ZMod N)))
    apply ne
    calc
      t = (a*q+b*m)*t := by rw [ab,one_mul]
      _ = 0 := by rw [add_mul,mul_assoc,mul_assoc b,z,w];ring
  have sq : (∑ x, c x)^2=(q:ℤ) := by
    have tot : ∑ t, F t=(q:ℤ) := by
      rw [sum_eq_single_of_mem 0 (mem_univ _) (fun t _ => off t),diag]
    unfold F at tot
    rw [sum_comm] at tot
    have tr (x : ZMod N) : ∑ t, c (x+t) = ∑ t, c t := Equiv.sum_comp (Equiv.addLeft x) c
    simp_rw [← mul_sum,tr] at tot
    rwa [← sum_mul,← pow_two] at tot
  have pp := hq.prime
  have k := congrArg Int.natAbs sq
  simp only [Int.natAbs_pow,Int.natAbs_natCast] at k
  have z := pp.dvd_of_dvd_pow (show q ∣ (∑ x, c x).natAbs ^ 2 by rw [k])
  have le := Nat.le_of_dvd (show 0 < (∑ x, c x).natAbs by
    by_contra! h
    have := hq.pos
    simp [Nat.eq_zero_of_le_zero h] at k
    omega) z
  have := hq.one_lt
  nlinarith

private def bit (S : Finset (ZMod N)) (x : ZMod N) : ℤ := if x ∈ S then 1 else 0
private def diff (S : Finset (ZMod N)) (h : ℕ) (x : ZMod N) := bit S (x-h)-bit S x
private def row (S : Finset (ZMod N)) (h : ℕ) (π : ZMod N →+* ZMod Q)
    (r : ZMod Q) (x : ZMod N) := if π x=r then diff S h x else 0

private lemma inner (S : Finset (ZMod N)) (h n : ℕ) (t : ZMod N) :
    foldAt ((h:ZMod N)-t) (X^n*((X^h-1)* ∑ x ∈ S, (X:(ZMod q)[X])^((N-1)*x.val))) =
    -((diff S h ((n:ZMod N)+t)):ZMod q) := by
  rw [← mul_assoc,mul_sub,mul_one,← pow_add,sub_mul,map_sub,backwards,backwards,
    Nat.cast_add,show (n:ZMod N)+h-(h-t)=n+t by abel,
    show (n:ZMod N)-(h-t)=n+t-h by abel]
  simp [diff,bit]

private lemma evaluate (S : Finset (ZMod N)) (h : ℕ) (d : Q ∣ N) (r : ZMod Q)
    (t : ZMod N) :
    let π := ZMod.castHom d (ZMod Q)
    let U : (ZMod q)[X] := ∑ x ∈ S, X^x.val
    let V : (ZMod q)[X] := ∑ x ∈ S, X^((N-1)*x.val)
    foldAt ((h:ZMod N)-t) (cut r ((X^h-1)*U)*((X^h-1)*V)) =
      -((∑ x, row S h π r x * diff S h (x+t):ℤ):ZMod q) := by
  intro π U V
  let W := (X^h-1)*V
  let B (x : ZMod N) : ZMod q := if π x=r then -((diff S h (x+t)):ZMod q) else 0
  have act (n : ℕ) : foldAt ((h:ZMod N)-t) (cut r (X^n)*W)=B n := by
    rw [cut_X,← map_natCast π]
    unfold B
    split
    · exact inner _ _ _ _
    · rw [zero_mul,map_zero]
  have first : foldAt ((h:ZMod N)-t) (cut r (X^h*U)*W) = ∑ x ∈ S, B (x+h) := by
    unfold U
    rw [Finset.mul_sum,map_sum,Finset.sum_mul,map_sum]
    simp only [← pow_add,act,Nat.cast_add,ZMod.natCast_zmod_val,add_comm (h:ZMod N)]
  have second : foldAt ((h:ZMod N)-t) (cut r U*W) = ∑ x ∈ S, B x := by
    unfold U
    rw [map_sum,Finset.sum_mul,map_sum]
    simp only [act,ZMod.natCast_zmod_val]
  have lift (F : ZMod N → ZMod q) : ∑ x ∈ S, F x = ∑ x, (bit S x:ZMod q) * F x := by
    simp [bit,ite_mul]
  have shift : (∑ x, (bit S x:ZMod q)*B (x+h)) = ∑ x, (bit S (x-h):ZMod q)*B x := by
    simpa using Equiv.sum_comp (Equiv.addRight (h:ZMod N)) (fun x => (bit S (x-h):ZMod q)*B x)
  change foldAt ((h:ZMod N)-t) (cut r ((X^h-1)*U)*W) = _
  rw [sub_mul,one_mul,map_sub,sub_mul,map_sub,first,second,lift,lift B,shift,
    ← Finset.sum_sub_distrib,Int.cast_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro x _
  unfold B row
  split <;> simp only [diff,Int.cast_mul,Int.cast_sub,Int.cast_zero] <;> ring

private lemma closed [NeZero Q] {m : ℕ} (hm : ¬ q ∣ m) (e : N=Q*m) (sm : m < 2*q)
    (S : Finset (ZMod N)) (h : ℕ)
    (w : ∀ (r : ZMod Q) (t : ZMod N),
      foldAt t (cut r ((X^h-1)*(∑ x ∈ S, (X:(ZMod q)[X])^x.val))*
        ((X^h-1)*∑ x ∈ S, X^((N-1)*x.val))) = 0) :
    ∀ x : ZMod N, x ∈ S ↔ x+h ∈ S := by
  have d : Q ∣ N := ⟨m,e⟩
  let π := ZMod.castHom d (ZMod Q)
  have ann (t : ZMod N) (z : π t=0) : (m:ZMod N)*t=0 := by
    have dt : Q ∣ t.val := by
      rw [← ZMod.natCast_eq_zero_iff,← map_natCast π,ZMod.natCast_zmod_val,z]
    have div : N ∣ m*t.val := by
      apply (congrArg (fun x => x ∣ m*t.val) (e.trans (mul_comm _ _))).mpr
      exact Nat.mul_dvd_mul_left m dt
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr div
  have vanishRow (r : ZMod Q) (x : ZMod N) : row S h π r x=0 := by
    let c := row S h π r
    let A := univ.filter fun y => c y≠0
    have supp (y : ZMod N) (hy : c y≠0) : π y=r := by
      by_contra v
      exact hy (if_neg v)
    have small (y : ZMod N) : |c y| ≤ 1 := by
      unfold c row diff bit
      split_ifs <;> norm_num
    have div (t : ZMod N) : (q:ℤ) ∣ ∑ y, c y*c (y+t) := by
      by_cases test : π t=0
      · have val : (q:ℤ) ∣ ∑ y, c y*diff S h (y+t) := by
          apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
          exact neg_eq_zero.mp ((evaluate (q:=q) S h d r t).symm.trans (w r _))
        convert val using 2
        rename_i y _
        by_cases zz : c y=0
        · rw [zz,zero_mul,zero_mul]
        · rw [show c (y+t)=diff S h (y+t) from if_pos (by rw [map_add,test,add_zero,supp y zz])]
      · suffices ∑ y, c y*c (y+t) = 0 by rw [this];exact dvd_zero _
        apply Finset.sum_eq_zero
        intro y _
        by_cases zz : c y=0
        · rw [zz,zero_mul]
        · have empty : c (y+t)=0 := by
            by_contra ne
            have hz := supp _ ne
            rw [map_add,supp _ zz] at hz
            exact test (add_left_cancel (hz.trans (add_zero _).symm))
          rw [empty,mul_zero]
    have wt : (∑ y, c y*c (y+0))=(A.card:ℤ) := by
      rw [show (A.card:ℤ)=∑ _y ∈ A, (1:ℤ) by simp]
      unfold A
      rw [sum_filter]
      refine sum_congr rfl fun y _ => ?_
      have b := abs_le.mp (small y)
      rw [add_zero]
      rcases (show c y=1 ∨ c y=0 ∨ c y= -1 by omega) with a|a|a <;> simp [a]
    have dw : q ∣ A.card := by
      have u := div 0
      rw [wt] at u
      exact_mod_cast u
    have ne : A.card ≠ q := no_prime hm π ann r c small supp div
    have le : A.card ≤ m := by
      rw [← blocks d m e r]
      exact card_le_card (fun y hy => mem_filter.mpr ⟨mem_univ _,supp _ (mem_filter.mp hy).2⟩)
    have empty : A.card=0 := by
      obtain ⟨k,hk⟩ := dw
      have : k<2 := by
        by_contra! h2
        have v := Nat.mul_le_mul_left q h2
        omega
      interval_cases k
      · simpa using hk
      · exact (ne (by simpa using hk)).elim
    by_contra bad
    exact (Nat.ne_of_gt ((card_pos (s:=A)).mpr ⟨x,mem_filter.mpr ⟨mem_univ _,bad⟩⟩)) empty
  intro x
  have h0 := vanishRow (π (x+h)) (x+h)
  simp only [row,if_true,diff,add_sub_cancel_right,bit] at h0
  by_cases a : x ∈ S <;> by_cases b : x+h ∈ S <;> simp [a,b] at h0 ⊢

theorem solve :
  ∀ (N q m b : ℕ) [NeZero N] [Fact q.Prime], (¬ q ∣ m) → N=m*q^(b+1) →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S →
    (∀ y : ZMod N, q^2*T.card ∣ S.card^2*nu T y) →
2*q ≤ m := by
  intro N q m b _ _ hm e S T hd hs div
  have d := ValuationMask.solve N q m b hm e S T hd div
  by_contra! sm
  let h := m*q^b
  have mp : 0 < m := Nat.pos_of_ne_zero (fun k => hm (by rw [k]; exact dvd_zero _))
  have hq : q.Prime := Fact.out
  have pos := hq.pos
  have hp : 0 < h := Nat.mul_pos mp (pow_pos pos _)
  have hl : h < N := by
    rw [e,pow_succ,← mul_assoc]
    exact lt_mul_of_one_lt_right hp hq.one_lt
  let _ : NeZero (q^(b+1)) := ⟨(pow_pos pos _).ne'⟩
  have step : ∀ x : ZMod N, x ∈ S ↔ x+h ∈ S := by
    apply closed hm (e.trans (mul_comm _ _)) sm
    intro r t
    exact vanish hm e _ _ r t d
  let H : AddSubgroup (ZMod N) := {
    carrier := {t | ∀ x, x ∈ S ↔ x+t ∈ S}
    zero_mem' := by intro x; simp
    add_mem' := by
      intro a b ha hb x
      rw [← add_assoc]
      exact (ha x).trans (hb _)
    neg_mem' := by
      intro a ha x
      simpa using (ha (x + -a)).symm }
  have ne : H ≠ ⊥ := by
    intro tr
    have mem : (h:ZMod N) ∈ H := step
    rw [tr,AddSubgroup.mem_bot] at mem
    exact Nat.not_dvd_of_pos_of_lt hp hl ((ZMod.natCast_eq_zero_iff h N).mp mem)
  exact hs.2 H ne (fun x hx t ht => (ht x).mp hx)

end MaskStrips

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1.H1 := MaskStrips.solve
