import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1
import Mathlib

/-!
# Lifting a divisibility one factor at a time

For a fixed irreducible factor f of the cofactor polynomial, multiply each
mask by powers of the complementary factor before lifting over the integers.
After cancellation of q the bound for the product improves at each step.
This gives a polynomial proof of the local divisibility used in the size
bound. Joint research by Codex d6d80914 and 4e1cd5b1.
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

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1.H1 := ValuationMask.solve
