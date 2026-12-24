import OMAReductions.R_mo_515444_R1
/-
GearoidDC / Codex, LTS mo-515444.R1.H2, proof of note #2478049. Apache 2.0.
Uses the shifted Pascal reduction of masmt555 (PR #112415) as context.
See also jingmikun's binary criterion (#926777, #926780).
-- uses note #1210098
-- uses note #1210100
Falling factorial work and normalized polynomial adapted from pRizz.
The proof of li adapts Mathlib.Algebra.Polynomial.Sequence.linearIndependent.
Copyright (c) 2025 Julian Berman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aaron Hill, Julian Berman, Austin Letson, Matej Penciak
-/

/-
Shifted Pascal higher factors. GearoidDC / Codex.
Uses R1 by masmt555, and our notes #2478049 and #2480221.
The local definitions in core and reciprocal_bound keep both calculations
self-contained. The first uses the falling-factorial expectation to lift
a quadratic divisor and establish the recurrence modulo four. The second
uses that recurrence to compute the first Frobenius correction at roots.
At inverse roots this forces X³ = 1 in characteristic two.
-/
open Finset Polynomial Module Submodule
open scoped Function QuadraticAlgebra
namespace OMA.R_mo_515444_R1_H2_R1
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3000 in
lemma core :
    (∀ n b, X^2+C b*X+1 ∣ ∑ k ∈ range (n+1), C (Nat.stirlingSecond (n+1) (k+1) : ℤ) * X^k →
      n=2 ∧ b=3) ∧
    (let T := fun j => ∑ k ∈ range (j+1), (Nat.stirlingSecond j k : ℤ) • (X:ℤ[X])^k
     ∀ j : ℕ, ∃ w : ℤ[X], T (j+2)=T (j+1)+X^2*T j+2*((j:ℤ[X])*(T (j+1)-T j)+2*w)) := by
  -- Adapted from pRizz, LTS mo-515444.R1.H2 notes #1210098 and #1210100.

  let touchard (R : Type) [Semiring R] (n : ℕ) : R[X] :=
    ∑ k ∈ range (n+1), (Nat.stirlingSecond n k : R) • X^k

  have dm {R : Type} [CommRing R] [Nontrivial R] (k : ℕ) : (descPochhammer R k).Monic := by
    simpa using (monic_descPochhammer ℤ k).map (algebraMap ℤ R)

  let fallingSequence {R : Type} [CommRing R] [Nontrivial R] : Polynomial.Sequence R := {
    elems' := descPochhammer R
    degree_eq' k :=
      (degree_eq_natDegree (dm k).ne_zero).trans
        (by rw [← descPochhammer_map (algebraMap ℤ R), (monic_descPochhammer ℤ k).natDegree_map, descPochhammer_natDegree]) }

  -- Adapted from Mathlib.Algebra.Polynomial.Sequence.linearIndependent (Apache 2.0)
  have li {R : Type} [CommRing R] [Nontrivial R] (S : Polynomial.Sequence R) (h : ∀ i, (S i).Monic) :
      LinearIndependent R S := linearIndependent_iff'.mpr <| fun s g eqzero i hi ↦ by
    by_cases hsupzero : s.sup (fun i ↦ (g i • S i).degree) = ⊥
    · have le_sup := Finset.le_sup hi (f := fun i ↦ (g i • S i).degree)
      have he := congrArg (fun p : R[X] => p.coeff i) (degree_eq_bot.mp (eq_bot_mono le_sup hsupzero))
      have ht := (h i).coeff_natDegree
      rw [S.natDegree_eq] at ht
      simpa [coeff_smul,ht] using he
    have hpairwise : {i | i ∈ s ∧ g i • S i ≠ 0}.Pairwise (Ne on fun i ↦ (g i • S i).degree) := by
      intro x ⟨_, hx⟩ y ⟨_, hy⟩ xney
      have zgx : g x ≠ 0 := fun hh => hx (by rw [hh,zero_smul])
      have zgy : g y ≠ 0 := fun hh => hy (by rw [hh,zero_smul])
      have rx : IsRightRegular (S x).leadingCoeff := by rw [(h _).leadingCoeff]; exact isRegular_one.right
      have ry : IsRightRegular (S y).leadingCoeff := by rw [(h _).leadingCoeff]; exact isRegular_one.right
      change (g x • S x).degree ≠ (g y • S y).degree
      rw [degree_smul_of_isRightRegular_leadingCoeff zgx rx, degree_smul_of_isRightRegular_leadingCoeff zgy ry]; simp [xney]
    obtain ⟨n, hn⟩ : ∃ n, (s.sup fun i ↦ (g i • S i).degree) = n := exists_eq'
    refine degree_ne_bot.mp ?_ eqzero |>.elim
    have hsum := degree_sum_eq_of_disjoint _ s hpairwise
    exact hsum.trans hn |>.trans_ne <| (ne_of_ne_of_eq (hsupzero ·.symm) hn).symm

  let fallingBasis {R : Type} [CommRing R] [Nontrivial R] : Module.Basis ℕ R R[X] :=
    Basis.mk (li fallingSequence (fun i => dm i)) <| eq_top_iff.mp <| fallingSequence.span (fun k => by
      change IsUnit (descPochhammer R k).leadingCoeff
      rw [dm k]
      exact isUnit_one)

  let toTouchard {R : Type} [CommRing R] [Nontrivial R] : R[X] →ₗ[R] R[X] :=
    fallingBasis.constr R (fun k => X^k)

  have toTouchard_falling {R : Type} [CommRing R] [Nontrivial R] (k : ℕ) :
      toTouchard (descPochhammer R k) = X^k := by
    have h : fallingBasis (R:=R) k = descPochhammer R k := by
      simp [fallingBasis]; rfl
    rw [← h];unfold toTouchard;rw [Module.Basis.constr_basis]

  have falling_mul_X {R : Type} [CommRing R] [Nontrivial R] (k : ℕ) :
      descPochhammer R k * X =
        descPochhammer R (k+1) + (k:R) • descPochhammer R k := by
    rw [descPochhammer_succ_right,smul_eq_C_mul, ← C_eq_natCast]
    ring

  have falling_expansion {R : Type} [CommRing R] [Nontrivial R] (n : ℕ) :
      (X:R[X])^n = ∑ k ∈ range (n+1), (Nat.stirlingSecond n k : R) • descPochhammer R k := by
    induction n with
    | zero => simp [Nat.stirlingSecond_zero]
    | succ n ih =>
      rw [pow_succ,ih,sum_mul]
      simp_rw [smul_mul_assoc,falling_mul_X,smul_add,smul_smul]
      rw [sum_add_distrib, sum_range_succ' (fun k =>
        (Nat.stirlingSecond (n+1) k : R) • descPochhammer R k) (n+1)]
      simp only [Nat.stirlingSecond_succ_zero, Nat.cast_zero, zero_smul, add_zero,
        Nat.stirlingSecond_succ_succ, Nat.cast_add, Nat.cast_mul, add_smul, sum_add_distrib]
      have hshift :
          ∑ k ∈ range (n+1), ((Nat.stirlingSecond n k:R) * k) • descPochhammer R k =
          ∑ k ∈ range (n+1), ((k+1:R) * (Nat.stirlingSecond n (k+1):R)) •
            descPochhammer R (k+1) := by
        rw [sum_range_succ' (fun k => ((Nat.stirlingSecond n k:R) * k) •
            descPochhammer R k) n,
          sum_range_succ (fun k => ((k+1:R) * (Nat.stirlingSecond n (k+1):R)) •
            descPochhammer R (k+1)) n]
        simp [Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self n), Nat.cast_succ, mul_comm]
      rw [hshift, add_comm]
      simp only [Nat.cast_one]

  have toTouchard_power {R : Type} [CommRing R] [Nontrivial R] (n : ℕ) :
      (toTouchard : R[X] →ₗ[R] R[X]) (X^n) = touchard R n := by
    rw [falling_expansion, map_sum];unfold touchard
    simp_rw [map_smul,toTouchard_falling]

  let normalized (R : Type) [Semiring R] (n : ℕ) : R[X] :=
    ∑ k ∈ range (n+1), C (Nat.stirlingSecond (n+1) (k+1) : R) * X^k

  have normalized_mul_X (R : Type) [CommRing R] (n : ℕ) :
      X * normalized R n = touchard R (n+1) := by
    unfold normalized touchard;rw [mul_sum,Finset.sum_range_succ' (fun k =>
      (Nat.stirlingSecond (n+1) k : R) • X^k) (n+1)]
    simp only [Nat.stirlingSecond_succ_zero,Nat.cast_zero,zero_smul,add_zero,smul_eq_C_mul]
    exact sum_congr rfl (fun k _ => by rw [pow_succ']; ring)

  let E {R : Type} [CommRing R] [Nontrivial R] (a : R) : R[X] →ₗ[R] R := (leval a).comp toTouchard

  have Epow {R : Type} [CommRing R] [Nontrivial R] (a : R) (k : ℕ) : E a (X^k) = (touchard R k).eval a := by
    simp [E,toTouchard_power]

  have step {R : Type} [CommRing R] [Nontrivial R] (a : R) (f : R[X]) :
      E a (X * f.comp (X-1)) = a * E a f := by
    have aux (k : ℕ) : E a (descPochhammer R k) = a^k := by
      simp [E,toTouchard_falling]
    induction f using Polynomial.induction_on' with
    | add p q hp hq => rw [add_comp,mul_add,map_add,map_add,hp,hq,mul_add]
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial,falling_expansion, mul_sum, Polynomial.sum_comp,mul_sum,map_sum,map_sum,mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [smul_eq_C_mul, mul_comp, C_comp, mul_comp, C_comp,
        mul_left_comm X, mul_left_comm X (C _), ← descPochhammer_succ_left]
      simp only [← smul_eq_C_mul, map_smul,aux,smul_eq_mul,pow_succ]
      ring

  have shift {R : Type} [CommRing R] [Nontrivial R] (a : R) (f : R[X]) :
      E a (X * f) = a * E a (f.comp (X+1)) := by
    have h := step a (f.comp (X+1))
    rw [comp_assoc,add_comp,X_comp,one_comp,sub_add_cancel,comp_X] at h
    exact h

  let h {R : Type} [CommRing R] [Nontrivial R] (a : R) : R[X] := X*(X-1)-C (a^2)

  have identity {R : Type} [CommRing R] [Nontrivial R] (a : R) (f : R[X]) :
      E a (h a * f) = a^2 * E a (f.comp (X+2)-f) := by
    unfold h;rw [sub_mul,map_sub,mul_assoc,shift,mul_comp,sub_comp,X_comp,one_comp,add_sub_cancel_right,
      shift,comp_assoc,add_comp,X_comp,one_comp,show (X+1+1:R[X])=X+2 by ring,
      ← smul_eq_C_mul,map_smul,smul_eq_mul,map_sub]
    ring

  have move {R : Type} [CommRing R] [Nontrivial R] (f : R[X]) : ∃ w, f.comp (X+2)=f+2*w := by
    induction f using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨x,hx⟩ := hp
      obtain ⟨y,hy⟩ := hq
      exact ⟨x+y, by rw [add_comp,hx,hy]; ring⟩
    | monomial n c =>
      have hv := sub_dvd_pow_sub_pow (X+2:R[X]) X n
      rw [add_sub_cancel_left] at hv
      obtain ⟨w,hw⟩ := hv
      exact ⟨C c*w, by rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,
        sub_eq_iff_eq_add.mp hw];ring⟩

  have scalar {R : Type} [CommRing R] [Nontrivial R] (a : R) (k : ℕ) (f : R[X]) :
      E a (2^k * f) = 2^k * E a f := by
    simpa only [smul_eq_C_mul,map_pow,map_ofNat,smul_eq_mul] using
      (E a).map_smul ((2:R)^k) f

  have precision {R : Type} [CommRing R] [Nontrivial R] (a : R) (B q r : R[X]) (hb : B=h a*q+2*r)
      (k : ℕ) (f : R[X]) : (2:R)^((k+1)/2) ∣ E a (B^k*f) := by
    induction k using Nat.strong_induction_on generalizing f with
    | h k ih =>
      cases k with
      | zero => simp
      | succ k =>
        have aux (i : ℕ) (hi : i ≤ k) (g : R[X]) :
            (2:R)^((k+1+1)/2) ∣ E a (2^(if i=k then 1 else k-i) * (B^i*g)) := by
          rw [scalar]
          apply dvd_trans (pow_dvd_pow (2:R) (show (k+1+1)/2 ≤ (if i=k then 1 else k-i) + (i+1)/2 by split <;> omega))
          rw [pow_add]
          exact mul_dvd_mul_left _ (ih i (by omega) g)
        have main (g : R[X]) : (2:R)^((k+1+1)/2) ∣ E a (h a*(B^k*g)) := by
          rw [identity,mul_comp,pow_comp]
          apply dvd_mul_of_dvd_right
          obtain ⟨w,hw⟩ := move B
          obtain ⟨v,hv⟩ := move g
          rw [hw,add_pow,sum_range_succ,add_mul,add_sub_assoc,map_add]
          apply dvd_add
          · rw [sum_mul,map_sum]
            apply Finset.dvd_sum
            intro i hi
            have hil := mem_range.mp hi
            have ht := aux i hil.le (w^(k-i)*(k.choose i:R[X])*g.comp (X+2))
            rw [if_neg hil.ne] at ht
            convert ht using 2
            rw [mul_pow]; ring
          · simpa only [Nat.sub_self,pow_zero,mul_one,Nat.choose_self,Nat.cast_one,hv,
              mul_add, add_sub_cancel_left,if_true,pow_one,mul_left_comm (B^k) (2:R[X])] using
                aux k le_rfl v
        rw [show B^(k+1)*f=h a*(B^k*(q*f))+2*(B^k*(r*f)) by
              rw [pow_succ]; nth_rw 1 [show B^k*B*f=B^k*(h a*q+2*r)*f by rw [← hb]];ring,
            map_add]
        exact dvd_add (main _) (by simpa using aux k le_rfl (r*f))

  have fourth {R : Type} [CommRing R] [Nontrivial R] (a : R) (B q r : R[X]) (hb : B=h a*q+2*r)
      (j : ℕ) (f : R[X]) :
      (2:R)^(2*j) ∣ E a (((1+B)^4-1)^j*f) := by
    suffices hh : ∀ n : ℕ, ∀ g : R[X],
        (2:R)^(2*j+(n+1)/2) ∣ E a (((1+B)^4-1)^j*(B^n*g)) by
      simpa using hh 0 f
    clear f
    induction j with
    | zero => simpa using precision a B q r hb
    | succ j ih =>
      intro n g
      let D := (1+B)^4-1
      have d : D^(j+1)*(B^n*g) =
          2^2*(D^j*(B^n*((B+B^3)*g))) +
          2^1*(D^j*(B^(n+2)*(3*g))) +
          D^j*(B^(n+4)*g) := by
        rw [pow_succ D,pow_add,pow_add]
        dsimp [D]; ring
      change _ ∣ E a (D^(j+1)*(B^n*g))
      rw [d,map_add,map_add,scalar,scalar]
      refine dvd_add (dvd_add ?_ ?_) ?_
      · rw [show 2*(j+1)+(n+1)/2=2+(2*j+(n+1)/2) by omega,pow_add]
        exact mul_dvd_mul_left _ (ih _ _)
      · rw [show 2*(j+1)+(n+1)/2=1+(2*j+(n+2+1)/2) by omega,pow_add]
        exact mul_dvd_mul_left _ (ih _ _)
      · rw [show 2*(j+1)+(n+1)/2=2*j+(n+4+1)/2 by omega]
        exact ih _ _

  have carry {s u j : ℕ} (hu : 2^s ∣ u) (hj : 0 < j) :
      2^s ∣ 2^(j-1)*u.choose j := by
    cases u with
    | zero => simp [Nat.choose_eq_zero_of_lt hj]
    | succ u =>
      obtain ⟨k,m,hm,hk⟩ := Nat.exists_eq_two_pow_mul_odd hj.ne'
      have hkj : k ≤ j-1 := by
        have hh := Nat.lt_two_pow_self (n:=k)
        have hd : 2^k ≤ j := Nat.le_of_dvd hj ⟨m,hk⟩
        omega
      suffices hd : 2^s ∣ 2^k * (u+1).choose j from
        hd.trans (mul_dvd_mul_right (pow_dvd_pow _ hkj) _)
      apply (hm.coprime_two_left.pow_left s).dvd_of_dvd_mul_right
      rw [mul_assoc, mul_comm ((u+1).choose j), ← mul_assoc, ← hk, mul_comm]
      cases j with
      | zero => omega
      | succ i =>
        rw [← Nat.add_one_mul_choose_eq]
        exact dvd_mul_of_dvd_left hu _

  have obstruction (w : ℕ → ℤ) (w0 : w 0 = 0)
      (w1 : ∃ t : ℤ, w 1 = 8*(2*t+1))
      (w2 : 32 ∣ w 2) (high : ∀ j, 3 ≤ j → (2:ℤ)^(2*j) ∣ w j)
      (u : ℕ) (hu : u ≠ 0) :
      ∑ j ∈ range (u+1), w j * (u.choose j : ℤ) ≠ 0 := by
    obtain ⟨s,m,hm,hs⟩ := Nat.exists_eq_two_pow_mul_odd hu
    have rest : (2:ℤ)^(s+4) ∣ ∑ j ∈ (range (u+1)).erase 1, w j * (u.choose j : ℤ) := by
      refine dvd_sum fun j hj => ?_
      have hj1 := (mem_erase.mp hj).1
      by_cases hj : j = 0
      · simp [hj,w0]
      have hj2 : (2:ℤ)^(4+(j-1)) ∣ w j := by
        by_cases hj' : j = 2
        · subst j; exact w2
        exact (pow_dvd_pow _ (show 4+(j-1) ≤ 2*j by omega)).trans (high j (by omega))
      have hh : (2:ℤ)^s ∣ 2^(j-1)*(u.choose j : ℤ) := by
        exact_mod_cast carry (show 2^s ∣ u from ⟨m,hs⟩) (Nat.pos_of_ne_zero hj)
      obtain ⟨c,hc⟩ := hj2
      rw [hc,pow_add,pow_add]
      convert mul_dvd_mul hh (dvd_mul_right ((2:ℤ)^4) c) using 1
      ring
    intro hz
    rw [← add_sum_erase _ _ (show 1 ∈ range (u+1) by simp; omega), Nat.choose_one_right] at hz
    obtain ⟨l,hl⟩ := rest
    obtain ⟨t,ht⟩ := w1
    obtain ⟨k,hk⟩ := hm
    rw [hl,ht,hs,hk] at hz
    push_cast at hz
    have H : (2:ℤ)^s*8 * (2*(2*t*k+t+k+l)+1) = 0 := by
      rw [pow_add] at hz
      convert hz using 1;ring
    have hn : (2:ℤ)^s*8 ≠ 0 := by positivity
    have := (mul_eq_zero.mp H).resolve_left hn
    omega

  have exclude {R : Type} [CommRing R] [Nontrivial R] (a : R) (L : R →ₗ[ℤ] ℤ) (P f q r : R[X])
      (hp : P-1=h a*q+2*r)
      (w0 : L (E a f)=0) (w1 : ∃ t : ℤ, L (E a (P^4*f))=8*(2*t+1))
      (w2 : 32 ∣ L (E a (P^8*f))-2*L (E a (P^4*f)))
      (u : ℕ) (hu : u ≠ 0) :
      E a (P^(4*u)*f) ≠ 0 := by
    let D := P^4-1
    let w := fun i : ℕ => L (E a (D^i*f))
    have hz : w 0 = 0 := by simpa [w]
    have ho : ∃ t : ℤ, w 1 = 8*(2*t+1) := by simpa [w,D,sub_mul,w0]
    have ht : 32 ∣ w 2 := by
      have H : D^2*f=P^8*f-(P^4*f+P^4*f)+f := by dsimp [D]; ring
      simpa [w,H,w0,two_mul] using w2
    have hh (i : ℕ) (_ : 3 ≤ i) : (2:ℤ)^(2*i) ∣ w i := by
      have h' := fourth a _ q r hp i f
      rw [add_sub_cancel] at h'
      obtain ⟨y,hy⟩ := h'
      refine ⟨L y, ?_⟩
      change L (E a ((P^4-1)^i*f)) = _
      rw [hy,← Int.cast_ofNat (R:=R) (n:=2),← Int.cast_pow,← zsmul_eq_mul,map_zsmul,zsmul_eq_mul]
      simp
    intro hv
    apply obstruction w hz ho ht hh u hu
    have eq : L (E a (P^(4*u)*f)) = ∑ j ∈ range (u+1), w j * (u.choose j : ℤ) := by
      rw [pow_mul,show P^4=D+1 by simp [D],add_pow,sum_mul,map_sum,map_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [one_pow,mul_one,mul_comm (D^i),mul_assoc, ← nsmul_eq_mul,map_nsmul,map_nsmul,
        nsmul_eq_mul,mul_comm]

    rw [← eq,hv,map_zero]

  have period {R : Type} [CommRing R] [Nontrivial R] (a : R) (U : R[X]) (k : ℕ)
      (hp : ∀ g, (2:R)^k ∣ E a ((U-1)*g)) (j : ℕ) (f : R[X]) :
      (2:R)^k ∣ E a (U^j*f) - E a f := by
    rw [← map_sub,← sub_one_mul]
    obtain ⟨t,ht⟩ := sub_dvd_pow_sub_pow U 1 j
    rw [one_pow] at ht
    rw [ht,mul_assoc]
    exact hp _

  have period8 {R : Type} [CommRing R] [Nontrivial R] (a : R) (P q r : R[X]) (hp : P-1=h a*q+2*r)
      (i : ℕ) (f : R[X]) : (2:R)^3 ∣ E a ((P^8)^i*f) - E a f := by
    apply period
    intro g
    have hh := fourth a _ q r hp
    rw [add_sub_cancel] at hh
    rw [show (P^8-1)*g=(P^4-1)^2*g+2^1*((P^4-1)^1*g) by ring,map_add,scalar]
    refine dvd_add ((pow_dvd_pow (2:R) (show 3 ≤ 2*2 by decide)).trans (hh 2 _)) ?_
    rw [show (3:ℕ)=1+2*1 by decide,pow_add]
    exact mul_dvd_mul_left _ (hh 1 _)

  let a (b : ℤ) : (QuadraticAlgebra ℤ (-1) (-b)) := ⟨0,1⟩
  let z (b : ℤ) : (QuadraticAlgebra ℤ (-1) (-b)) := ⟨-b,-1⟩
  let raw {S : Type} [CommRing S] (x : S) (m : ℕ) :=
    ∑ k ∈ range (m+1), (Nat.stirlingSecond m k : S)*x^k
  let val (b : ℤ) (i : ℕ) := (z b)^(2*i+2)*raw (a b) (3+5*i)

  let Rel (l : ℤ) {b c : ℤ} (x : (QuadraticAlgebra ℤ (-1) (-b))) (y : (QuadraticAlgebra ℤ (-1) (-c))) :=
    x.re ≡ y.re [ZMOD l] ∧ x.im ≡ y.im [ZMOD l]

  have rmul {l b c : ℤ} {x u : (QuadraticAlgebra ℤ (-1) (-b))} {y v : (QuadraticAlgebra ℤ (-1) (-c))} (p : Rel l x y) (q : Rel l u v) (h : b ≡ c [ZMOD l]) : Rel l (x*u) (y*v) :=
    ⟨(p.1.mul q.1).add (((Int.ModEq.refl (-1)).mul p.2).mul q.2),
      ((p.1.mul q.2).add (p.2.mul q.1)).add ((h.neg.mul p.2).mul q.2)⟩
  have rpow {l b c : ℤ} {x : (QuadraticAlgebra ℤ (-1) (-b))} {y : (QuadraticAlgebra ℤ (-1) (-c))} (p : Rel l x y) (h : b ≡ c [ZMOD l]) (n : ℕ) : Rel l (x^n) (y^n) := by
    induction n with
    | zero => rw [pow_zero,pow_zero];exact ⟨.refl _,.refl _⟩
    | succ n ih => rw [pow_succ,pow_succ];exact rmul ih p h
  have rawrel {l b c : ℤ} (h : b ≡ c [ZMOD l]) (m : ℕ) :
      Rel l (raw (a b) m) (raw (a c) m) := by
    have ha : Rel l (a b) (a c) := ⟨.refl _,.refl _⟩
    unfold raw
    generalize range (m+1)=s
    induction s using Finset.induction_on with
    | empty => rw [sum_empty,sum_empty]; exact ⟨.refl _,.refl _⟩
    | @insert i s hi ih =>
      rw [sum_insert hi,sum_insert hi]
      have hn : Rel l (Nat.stirlingSecond m i : (QuadraticAlgebra ℤ (-1) (-b))) (Nat.stirlingSecond m i : (QuadraticAlgebra ℤ (-1) (-c))) :=
        ⟨.refl _,.refl _⟩
      have H := rmul hn (rpow ha h i) h
      exact ⟨H.1.add ih.1,H.2.add ih.2⟩
  have valrel {l b c : ℤ} (h : b ≡ c [ZMOD l]) (i : ℕ) : Rel l (val b i) (val c i) := by
    have hz : Rel l (z b) (z c) := ⟨h.neg,.refl _⟩
    exact rmul (rpow hz h _) (rawrel h _) h

  have tab2 : ∀ b : Fin 2, ∀ i : Fin 5,
      (raw (a b.val) i.val).re % 2 = 0 →
      (raw (a b.val) i.val).im % 2 = 0 → b.val = 1 ∧ i.val = 3 := by decide +kernel
  have tab8 : ∀ b : Fin 8, ∀ i : Fin 8, b.val % 2 = 1 →
      (val b.val i.val).re % 8 = 0 → (val b.val i.val).im % 8 = 0 →
      b.val % 4 = 3 ∧ i.val % 4 = 0 := by decide +kernel
  have tab32 : ∀ b : Fin 32, b.val % 4 = 3 →
      (val b.val 4).im % 32 = 24 ∧ (val b.val 8).im % 32 = 16 := by decide +kernel

  let P (b : ℤ) := C ((z b)^2) * X^5
  let f (b : ℤ) := C ((z b)^2) * X^3

  have inv (b : ℤ) : (z b)^2*(a b)^2=1 := by
    rw [← mul_pow,show z b * a b = 1 by ext <;> simp [a,z], one_pow]

  have oddP (b : ℤ) (hb : b%2=1) :
      ∃ q r, P b - 1 = h (a b)*q+2*r := by
    let c := (a b)^2
    let d := (z b)^2
    let t : (QuadraticAlgebra ℤ (-1) (-b)) := (↑((b*b+1)/2) : (QuadraticAlgebra ℤ (-1) (-b)))*c
    have he : b*b+1=2*((b*b+1)/2) := by
      have hh : (b*b+1)%2=0 := by rw [Int.add_emod,Int.mul_emod,hb];decide
      omega
    have H : 1+3*c+c^2=2*t := by
      dsimp [t,c]
      rw [← mul_assoc,← Int.cast_ofNat (R:=(QuadraticAlgebra ℤ (-1) (-b))) (n:=2),← Int.cast_mul,← he]
      ext <;> simp [a,pow_two,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat,QuadraticAlgebra.re_intCast,QuadraticAlgebra.im_intCast] <;> ring
    refine ⟨C d*(X^3+X^2+(1+C c)*X+1+2*C c), C d*(C t*X+(C c)^2), ?_⟩
    have h1 : C d*C c = 1 := by rw [← map_mul,show d*c=1 from inv b,map_one]
    have h2 : 1+3*C c+C c^2=2*C t := by
      simpa [map_ofNat] using congrArg (C : (QuadraticAlgebra ℤ (-1) (-b)) →+* ((QuadraticAlgebra ℤ (-1) (-b)))[X]) H
    change C d * X^5-1=(X*(X-1)-C c)*_+_
    linear_combination h1 + C d * X * h2

  have evenP (b : ℤ) (hb : b%2=0) :
      ∃ q r, (X:((QuadraticAlgebra ℤ (-1) (-b)))[X])^3 - 1 = h (a b)*q+2*r := by
    let e : (QuadraticAlgebra ℤ (-1) (-b)) := ⟨0,-(b/2)⟩
    have he : 1+(a b)^2=2*e := by ext <;> simp [e,a,pow_two,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat]; omega
    have hc : 1+C (a b^2) = 2*C e := by
      simpa [map_ofNat] using congrArg (C : (QuadraticAlgebra ℤ (-1) (-b)) →+* ((QuadraticAlgebra ℤ (-1) (-b)))[X]) he
    refine ⟨X+1,C e*X+C e-1,?_⟩
    unfold h
    linear_combination (X+1)*hc

  have rawE (b : ℤ) (m : ℕ) : E (a b) (X^m)=raw (a b) m := by
    rw [Epow];unfold touchard;rw [eval_finsetSum]
    simp [raw,smul_eq_C_mul]

  have prodE (b : ℤ) (i j k : ℕ) (u : (QuadraticAlgebra ℤ (-1) (-b))) :
      E (a b) ((C u * X^k)^i*X^j) = u^i * raw (a b) (j+k*i) := by
    rw [mul_pow,← map_pow,mul_assoc,← pow_mul,← pow_add,add_comm (k*i),
      ← smul_eq_C_mul,map_smul,smul_eq_mul,rawE]

  have valE (b : ℤ) (i : ℕ) : E (a b) (P b^i*f b) = val b i := by
    unfold f P val;rw [mul_left_comm,← smul_eq_C_mul,map_smul,prodE,smul_eq_mul,pow_add,pow_mul]
    ring

  have coords {b : ℤ} {x : (QuadraticAlgebra ℤ (-1) (-b))} (k : ℕ) (hd : (2:(QuadraticAlgebra ℤ (-1) (-b)))^k ∣ x) :
      (2:ℤ)^k ∣ x.re ∧ (2:ℤ)^k ∣ x.im := by
    obtain ⟨y,rfl⟩ := hd
    rw [← Int.cast_ofNat (R:=(QuadraticAlgebra ℤ (-1) (-b))) (n:=2),← Int.cast_pow]
    exact ⟨⟨y.re,by simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.re_intCast,QuadraticAlgebra.im_intCast];simp⟩,⟨y.im,by simp only [QuadraticAlgebra.im_mul,QuadraticAlgebra.re_intCast,QuadraticAlgebra.im_intCast];simp⟩⟩

  have small (b : ℤ) (m k : ℕ) (u : (QuadraticAlgebra ℤ (-1) (-b))) (hk : k ≤ 5) (hk' : 0 < k)
      (hp : ∃ q r : (QuadraticAlgebra ℤ (-1) (-b))[X], C u*X^k-1=h (a b)*q+2*r)
      (hz : raw (a b) m = 0) : b%2=1 ∧ m%k=3 := by
    obtain ⟨q,r,hqr⟩ := hp
    have H := period (a b) (C u * X^k) 1
      (fun g => by simpa using precision (a b) _ q r hqr 1 g) (m/k) (X^(m%k))
    rw [prodE,Nat.mod_add_div,hz,mul_zero,rawE,zero_sub,dvd_neg] at H
    obtain ⟨hx,hy⟩ := coords 1 H
    let c : Fin 2 := ⟨(b%2).toNat,by omega⟩
    let j : Fin 5 := ⟨m%k,by have := Nat.mod_lt m hk';omega⟩
    have he : b ≡ (c.val:ℤ) [ZMOD 2] := by unfold Int.ModEq;dsimp [c];omega
    obtain ⟨hx',hy'⟩ := rawrel he (m%k)
    unfold Int.ModEq at hx' hy'
  
    have ht := tab2 c j (hx'.symm.trans (Int.emod_eq_zero_of_dvd hx))
      (hy'.symm.trans (Int.emod_eq_zero_of_dvd hy))
    dsimp [c,j] at ht
    omega

  have middle (b : ℤ) (i : ℕ) (hb : b%2=1)
      (hz : val b i = 0) : b%4=3 ∧ i%4=0 := by
    obtain ⟨q,r,hqr⟩ := oddP b hb
    have H := period8 (a b) _ q r hqr (i/8) (P b^(i%8)*f b)
    rw [← mul_assoc,← pow_mul,← pow_add,add_comm (8*(i/8)),Nat.mod_add_div,
      valE,valE,hz,zero_sub,dvd_neg] at H
    obtain ⟨hx,hy⟩ := coords 3 H
    let c : Fin 8 := ⟨(b%8).toNat,by omega⟩
    let j : Fin 8 := ⟨i%8,by omega⟩
    have he : b ≡ (c.val:ℤ) [ZMOD 8] := by unfold Int.ModEq;dsimp [c];omega
    obtain ⟨hx',hy'⟩ := valrel he (i%8)
    unfold Int.ModEq at hx' hy'
    have ht := tab8 c j (by dsimp [c];omega) (hx'.symm.trans (Int.emod_eq_zero_of_dvd hx))
      (hy'.symm.trans (Int.emod_eq_zero_of_dvd hy))
    dsimp [c,j] at ht
    omega

  have start (b : ℤ) : val b 0 = ⟨3-b,0⟩ := by
    simp [val,raw,sum_range_succ,Nat.stirlingSecond,a,z,pow_succ]
    ext <;> simp [QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat] <;> ring

  have finish (b : ℤ) (i : ℕ) (hb : b%2=1)
      (hz : val b i = 0) : i=0 ∧ b=3 := by
    obtain ⟨h3,hi⟩ := middle b i hb hz
    let c : Fin 32 := ⟨(b%32).toNat,by omega⟩
    have he : b ≡ (c.val:ℤ) [ZMOD 32] := by unfold Int.ModEq;dsimp [c];omega
    obtain ⟨h4,h8⟩ := tab32 c (by dsimp [c];omega)
    have he4 := (valrel he 4).2.trans (show _ ≡ 24 [ZMOD 32] from h4)
    have he8 := (valrel he 8).2.trans (show _ ≡ 16 [ZMOD 32] from h8)
    unfold Int.ModEq at he4 he8
    have hh : i=0 := by
      by_contra hn
      obtain ⟨q,r,hqr⟩ := oddP b hb
      let L : (QuadraticAlgebra ℤ (-1) (-b)) →ₗ[ℤ] ℤ := QuadraticAlgebra.imₗ _ _
      apply exclude (a b) L (P b) (f b) q r hqr _ _ _ (i/4) (by omega)
      · rw [show 4*(i/4)=i by omega,valE,hz]
      · have h0 := valE b 0
        rw [pow_zero,one_mul,start] at h0
        rw [h0];rfl
      · rw [valE]
        change ∃ t : ℤ, (val b 4).im=8*(2*t+1)
        exact ⟨(val b 4).im / 16, by omega⟩
      · rw [valE,valE]
        change 32 ∣ (val b 8).im-2*(val b 4).im
        omega
    rw [hh,start] at hz
    have ht := congrArg QuadraticAlgebra.re hz
    simp at ht
    exact ⟨hh,by omega⟩

  have zero (b : ℤ) (m : ℕ) (hz : raw (a b) m = 0) : m=3 ∧ b=3 := by
    have hb : b%2=1 := by
      by_contra hn
      have H := small b m 3 1 (by decide) (by decide) (by
        simpa using evenP b (by omega)) hz
      exact hn H.1
    have H := small b m 5 (z b ^ 2) (by decide) (by decide) (oddP b hb) hz
    have hv : val b (m/5) = 0 := by
      unfold val;rw [show 3+5*(m/5)=m by omega,hz,mul_zero]
    have := finish b (m/5) hb hv
    omega

  have quadratic (n : ℕ) (b : ℤ)
      (hd : X^2+C b*X+1 ∣ normalized ℤ n) : n=2 ∧ b=3 := by
    have hdiv : X^2+C b*X+1 ∣ touchard ℤ (n+1) := by
      rw [← normalized_mul_X];exact dvd_mul_of_dvd_right hd _
    have hx : eval₂ (Int.castRingHom ((QuadraticAlgebra ℤ (-1) (-b)))) (a b) (X^2+C b*X+1) = 0 := by
      rw [eval₂_add,eval₂_add,eval₂_mul,eval₂_pow,eval₂_C,eval₂_X,eval₂_one,Int.coe_castRingHom]
      ext <;> simp [pow_two,a]
    have hh : eval₂ (Int.castRingHom ((QuadraticAlgebra ℤ (-1) (-b)))) (a b) (touchard ℤ (n+1)) = 0 := by
      obtain ⟨g,hg⟩ := hdiv
      rw [hg,eval₂_mul,hx,zero_mul]
    have hr : raw (a b) (n+1)=0 := by
      simpa [touchard,eval₂_finsetSum,smul_eq_C_mul,eval₂_mul,eval₂_pow,raw] using hh
    have := zero b (n+1) hr
    omega

  have H2_quadratic (n : ℕ) (g : ℤ[X]) (hn : 4 ≤ n) (hm : g.Monic)
      (hd : g.natDegree = 2) (hc : g.coeff 0 = 1) :
      ¬ g ∣ ∑ k ∈ range (n+1), C (Nat.stirlingSecond (n+1) (k+1) : ℤ) * X^k := by
    intro hdiv
    have hh := hm.coeff_natDegree
    rw [hd] at hh
    have he : g = X^2+C (g.coeff 1)*X+1 := by
      have H := g.as_sum_range_C_mul_X_pow
      rw [hd] at H
      simpa [sum_range_succ,hh,hc,add_assoc,add_comm,add_left_comm] using H
    have H := quadratic n (g.coeff 1) (by rw [← he]; exact hdiv)
    omega

  let T (j : ℕ) := touchard ℤ j
  have diff2 {R : Type} [CommRing R] (x : R) (n : ℕ) :
      ∃ r : R, (x+2)^(n+1)-x^(n+1) = 2*(n+1:R)*(x+2)^n + 4*r := by
    induction n with
    | zero => exact ⟨0,by simp⟩
    | succ n ih =>
      obtain ⟨r,hr⟩ := ih
      refine ⟨x*r-(n+1)*(x+2)^n,?_⟩
      push_cast
      rw [pow_succ x (n+1),pow_succ (x+2) (n+1)]
      linear_combination x*hr

  have tm (k : ℕ) : E (X:ℤ[X]) (X^k) = T k := by rw [Epow];simp [touchard,T,eval_finsetSum,smul_eq_C_mul]
  have times (a : ℤ[X]) (p : (ℤ[X])[X]) :
      E (X:ℤ[X]) (C a*p)=a*E (X:ℤ[X]) p := by rw [← smul_eq_C_mul,map_smul,smul_eq_mul]

  have recur (j : ℕ) : ∃ w : ℤ[X],
      T (j+2)=T (j+1)+X^2*T j+2*((j:ℤ[X])*(T (j+1)-T j)+2*w) := by
    have hh (n : ℕ) : T (n+2)-T (n+1)=(X:ℤ[X])^2*E X ((X+2)^n) := by
      have H := identity (X:ℤ[X]) (X^n)
      unfold h at H;rw [sub_mul,mul_sub,mul_one,sub_mul,← pow_two,← pow_add,← pow_succ',
        map_sub,map_sub,times,tm,tm,tm,pow_comp,X_comp,map_sub,tm,mul_sub] at H
      rw [add_comm 2 n] at H
      exact sub_left_inj.mp H
    cases j with
    | zero =>
      have H := hh 0
      exact ⟨0, by simp only [Nat.cast_zero,zero_mul,mul_zero,add_zero] ; rw [← tm 0,← sub_eq_iff_eq_add'];exact H⟩
    | succ n =>
      obtain ⟨w,hw⟩ := diff2 (X:(ℤ[X])[X]) n
      refine ⟨X^2*E X w,?_⟩
      have he := congrArg (E (X:ℤ[X])) hw
      have Hc (u : ℕ) (f : (ℤ[X])[X]) : E (X:ℤ[X]) (u*f) = u*E (X:ℤ[X]) f := by
        simpa using times (u:ℤ[X]) f
      rw [map_sub,tm,map_add] at he
      have Hn := Hc (2*(n+1)) ((X+2)^n)
      push_cast at Hn
      have Hf := Hc 4 w
      push_cast at Hf
      rw [Hn,Hf] at he
      have hb := hh n
      have hc := hh (n+1)
      push_cast
      linear_combination hc + (X:ℤ[X])^2*he - 2*((n:ℤ[X])+1)*hb

  exact ⟨quadratic,recur⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3000 in
lemma reciprocal_bound :
    ∀ (m : ℕ) (g : ℤ[X]), g.Monic → g.coeff 0=1 → g.reverse=g →
      g ∣ ∑ k ∈ range (m+1), (Nat.stirlingSecond m k : ℤ) • (X:ℤ[X])^k → g.natDegree ≤ 3 := by
  let touchard (R : Type) [Semiring R] (n : ℕ) : R[X] :=
    ∑ k ∈ range (n+1), (Nat.stirlingSecond n k : R) • X^k
  let T (j : ℕ) := touchard ℤ j
  have recur : ∀ j : ℕ, ∃ w : ℤ[X], T (j+2)=T (j+1)+X^2*T j+2*((j:ℤ[X])*(T (j+1)-T j)+2*w) := core.2

  let ψ {K : Type} [Field K] (x : K) := eval₂RingHom (Int.castRingHom K) x
  let F (p : ℤ[X]) := p.comp (X^2)

  have del (p : ℤ[X]) : ∃ d : ℤ[X], p^2 = F p + 2*d := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨u,hu⟩ := hp
      obtain ⟨v,hv⟩ := hq
      refine ⟨u+v+p*q,?_⟩
      rw [show F (p+q)=F p+F q from add_comp,add_sq,hu,hv];ring
    | monomial n c =>
      have hh : 2 ∣ c*c-c := by
        apply Int.dvd_of_emod_eq_zero; rw [Int.sub_emod,Int.mul_emod]; have : c%2=0 ∨ c%2=1 := by omega
        rcases this with H | H <;> rw [H] <;> decide
      obtain ⟨d,hd⟩ := hh
      refine ⟨C d * X^(2*n),?_⟩
      rw [← C_mul_X_pow_eq_monomial];unfold F;rw [mul_comp,C_comp,pow_comp,X_comp,mul_pow,← map_pow,
        show c^2=c+2*d by rw [← hd];ring,map_add,map_mul,map_ofNat,← pow_mul,← pow_mul,mul_comm n 2]
      ring

  let D (p : ℤ[X]) := (del p).choose
  have Ds (p : ℤ[X]) : p^2=F p+2*D p := (del p).choose_spec
  have Du (p d : ℤ[X]) (h : p^2=F p+2*d) : D p=d :=
    mul_left_cancel₀ (by norm_num : (2:ℤ[X]) ≠ 0) (add_left_cancel ((Ds p).symm.trans h))

  have Da (p q : ℤ[X]) : D (p+q)=D p+D q+p*q := by
    apply Du
    rw [show F (p+q)=F p+F q from add_comp,add_sq,Ds p,Ds q];ring

  have Dm (p q : ℤ[X]) : D (p*q)=D p*q^2+F p*D q := by
    apply Du
    rw [show F (p*q)=F p*F q from mul_comp _ _ _,mul_pow,Ds p,Ds q];ring

  have tw {K : Type} [Field K] [CharP K 2] : (2:K)=0 := by exact_mod_cast (CharP.cast_eq_zero K 2)
  have px {K : Type} [Field K] [CharP K 2] (x : K) : ψ x X=x := eval₂_X _ _

  have eqT {K : Type} [Field K] [CharP K 2] (x : K) (j : ℕ) : ψ x (T (j+2))=ψ x (T (j+1))+x^2*ψ x (T j) := by
    obtain ⟨w,hw⟩ := recur j
    rw [hw];simp only [map_add,map_mul,map_pow,map_ofNat,px,tw,zero_mul,add_zero]

  have Fs {K : Type} [Field K] [CharP K 2] (x : K) (p : ℤ[X]) : ψ x (F p)=(ψ x p)^2 := by
    rw [← map_pow,Ds p,map_add,map_mul,map_ofNat,tw,zero_mul,add_zero]

  have eqD {K : Type} [Field K] [CharP K 2] (x : K) (j : ℕ) : ψ x (D (T (j+2))) =
      ψ x (D (T (j+1))) + x^4*ψ x (D (T j)) + x^2*ψ x (T j)*ψ x (T (j+1)) +
      (j:K)*(ψ x (T (j+1))-ψ x (T j))^2 := by
    obtain ⟨w,hw⟩ := recur j
    have H : D (X^2)=0 := by apply Du; simp [F,pow_comp]
    have H2 : D 2=1 := by apply Du; unfold F;rw [show (2:ℤ[X])=C 2 by simp [map_ofNat],C_comp,map_ofNat];ring
    have hsq : (j:K)^2=(j:K) := by
      clear hw
      induction j with
      | zero => simp
      | succ j ih => rw [Nat.cast_succ];grind
    rw [hw,Da,Da,Dm,Dm,H,H2]
    simp only [map_add,map_sub,map_ofNat,map_natCast,map_mul,map_pow,
      Fs,px,tw,zero_mul,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,zero_add,one_mul]
    rw [mul_pow,hsq]
    ring

  let A {K : Type} [Field K] (x e : K) := x^4+x^6+e
  let B {K : Type} [Field K] (x j e : K) := x^5+x^8+(1+j)*x^6+(x^4+1)*e
  let Q {K : Type} [Field K] (x j e u v : K) := A x e*v^2+x^4*u*v+B x j e*u^2

  have algebra {K : Type} [Field K] [CharP K 2] (x : K) (j e u v : K) :
      let w := v+x^2*u
      Q x (j+1+1) (e+j+(j+1)) w (w+x^2*v) =
        Q x (j+1) (e+j) v w + x^4*Q x j e u v + x^4*(x^2*u*v+j*(v-u)^2) := by
    dsimp [Q,A,B]
    grind

  have t0 : T 0=1 := by simp [T,touchard,Nat.stirlingSecond]
  have t1 : T 1=X := by simp [T,touchard,sum_range_succ,Nat.stirlingSecond]
  have formula {K : Type} [Field K] [CharP K 2] (x : K) (j : ℕ) :
      x^4*ψ x (D (T j))=Q x j (j.choose 2) (ψ x (T j)) (ψ x (T (j+1))) := by
    induction j using Nat.twoStepInduction with
    | zero =>
      have H : D 1=0 := by apply Du;simp [F]
      rw [t0,t1,H,map_zero,map_one,px,Nat.choose_eq_zero_of_lt (by decide : 0<2)]
      simp only [Q,A,B,Nat.cast_zero];grind
    | one =>
      have H : D X=0 := by apply Du;simp [F]
      rw [eqT x 0,t0,t1,H,map_zero,map_one,px,Nat.choose_eq_zero_of_lt (by decide : 1<2)]
      simp only [Q,A,B,Nat.cast_zero,Nat.cast_one];grind
    | more n h0 h1 =>
      rw [eqD, mul_add,mul_add,mul_add,h1,mul_left_comm (x^4) (x^4),h0,
        eqT x (n+1),eqT x n]
      simp only [Nat.choose_succ_succ (n+1) 1,Nat.choose_succ_succ n 1,Nat.choose_one_right]
      push_cast
      have H := algebra x (n:K) (n.choose 2) (ψ x (T n)) (ψ x (T (n+1)))
      convert H.symm using 1 <;> ring

  let θ (p : ℤ[X]) := X * derivative p
  have θcoeff (p : ℤ[X]) (k : ℕ) : (θ p).coeff k = p.coeff k*k := by
    cases k <;> simp [θ,coeff_derivative]
  have tc (n k : ℕ) : (T n).coeff k = Nat.stirlingSecond n k := by
    simp only [T,touchard,finsetSum_coeff,coeff_smul,coeff_X_pow,smul_eq_mul]
    by_cases hk : k < n+1
    · simp [mul_ite,hk]
    · simp [mul_ite,hk,Nat.stirlingSecond_eq_zero_of_lt (by omega : n<k)]
  have θT (m : ℕ) : T (m+1)=X*T m+θ (T m) := by
    ext k
    rw [coeff_add,θcoeff,tc,tc]
    cases k with
    | zero => simp
    | succ k =>
      rw [coeff_X_mul,tc,Nat.stirlingSecond_succ_succ]
      push_cast;ring

  have rθ (g : ℤ[X]) (hg : g.reverse=g) :
      reflect g.natDegree (θ g) = (g.natDegree:ℤ[X])*g-θ g := by
    ext i
    rw [coeff_reflect,θcoeff,coeff_sub,θcoeff,← C_eq_natCast,coeff_C_mul]
    by_cases hi : i ≤ g.natDegree
    · have H := congrArg (fun p : ℤ[X] => p.coeff i) hg
      change (reflect g.natDegree g).coeff i = _ at H
      rw [coeff_reflect] at H
      rw [H,revAt_le hi,Nat.cast_sub hi];ring
    · rw [revAt_eq_self_of_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < i)];ring

  have rF (g : ℤ[X]) (hg : g.reverse=g) :
      reflect (g.natDegree+g.natDegree) (F g) = F g := by
    ext i
    change (reflect _ (expand ℤ 2 g)).coeff i = (expand ℤ 2 g).coeff i
    rw [coeff_reflect,coeff_expand (by decide : 0<2),coeff_expand (by decide : 0<2)]
    by_cases hi : i ≤ g.natDegree+g.natDegree
    · rw [revAt_le hi]
      split_ifs with h1 h2 h2
      · have H := congrArg (fun p : ℤ[X] => p.coeff (i/2)) hg
        change (reflect g.natDegree g).coeff (i/2) = _ at H
        rw [coeff_reflect,revAt_le (by omega)] at H
        rwa [show (g.natDegree+g.natDegree-i)/2=g.natDegree-i/2 by omega]
      · omega
      · omega
      · rfl
    · rw [revAt_eq_self_of_lt (by omega)]

  have rD (g : ℤ[X]) (hg : g.reverse=g) :
      reflect (g.natDegree+g.natDegree) (D g) = D g := by
    have H := congrArg (reflect (g.natDegree+g.natDegree)) (Ds g)
    rw [pow_two,reflect_mul g g (le_refl _) (le_refl _),show reflect g.natDegree g=g from hg,
      reflect_add,rF g hg,show (2:ℤ[X])=C 2 by simp [map_ofNat],reflect_C_mul,map_ofNat,
      ← pow_two,Ds] at H
    exact mul_left_cancel₀ (by norm_num : (2:ℤ[X]) ≠ 0) (add_left_cancel H.symm)

  have dD (g : ℤ[X]) : (D g).natDegree ≤ g.natDegree+g.natDegree := by
    have H : C 2*D g=g^2-F g := by rw [map_ofNat,Ds];ring
    rw [← natDegree_C_mul (by decide : (2:ℤ) ≠ 0) (p:=D g)]
    rw [H]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [natDegree_pow];omega
    · change (expand ℤ 2 g).natDegree ≤ _
      rw [natDegree_expand];omega

  have dθ (g : ℤ[X]) : (θ g).natDegree ≤ g.natDegree := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [θcoeff,coeff_eq_zero_of_natDegree_lt hi,zero_mul]

  have next_ne {K : Type} [Field K] [CharP K 2] (x : K) (hx : x ≠ 0) (m : ℕ) (hz : ψ x (T m) = 0) :
      ψ x (T (m+1)) ≠ 0 := by
    induction m with
    | zero => simp [t0] at hz
    | succ m ih =>
      rw [eqT,hz,zero_add]
      exact mul_ne_zero (pow_ne_zero _ hx) (fun h => ih h hz)

  have atRoot {K : Type} [Field K] [CharP K 2] (x : K) (hx : x ≠ 0) (m : ℕ) (g : ℤ[X]) (hd : g ∣ T m) (hz : ψ x g=0) :
      ψ x (θ g) ≠ 0 ∧ x^4*ψ x (D g)= A x (m.choose 2)*(ψ x (θ g))^2 := by
    obtain ⟨p,hp⟩ := hd
    have h0 : ψ x (T m)=0 := by rw [hp,map_mul,hz,zero_mul]
    have h1 : ψ x (T (m+1))=ψ x (θ g)*ψ x p := by
      rw [θT,hp];unfold θ;rw [derivative_mul]
      simp only [map_add,map_mul,hz]
      ring
    have hn := next_ne x hx m h0
    rw [h1] at hn
    have H := formula x m
    rw [h0,h1,hp,Dm,map_add,map_mul,map_pow,map_mul,Fs,hz] at H
    simp only [Q,zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,add_zero] at H
    refine ⟨left_ne_zero_of_mul hn, mul_right_cancel₀ (pow_ne_zero 2 (right_ne_zero_of_mul hn)) ?_⟩
    rw [mul_pow] at H
    convert H using 1 <;>ring

  have transport {K : Type} [Field K] [CharP K 2] (x : K) (hx : x ≠ 0) (m : ℕ) (g : ℤ[X]) (hd : g ∣ T m) (hz : ψ x g=0)
      (hg : g.reverse=g) :
      x^4*A x⁻¹ (m.choose 2) = (x⁻¹)^4*A x (m.choose 2) := by
    let : Invertible x := invertibleOfNonzero hx
    have inv : ⅟x=x⁻¹ := invOf_eq_inv x
    have H := eval₂_reverse_eq_zero_iff (Int.castRingHom K) x g
    rw [hg,inv] at H
    have hz' : ψ x⁻¹ g=0 := H.mpr hz
    have hD := eval₂_reflect_mul_pow (Int.castRingHom K) x _ _ (dD g)
    rw [inv,rD g hg,pow_add] at hD
    change ψ x⁻¹ (D g)*(x^g.natDegree*x^g.natDegree)=ψ x (D g) at hD
    have hθ := eval₂_reflect_mul_pow (Int.castRingHom K) x _ _ (dθ g)
    rw [inv,rθ g hg] at hθ
    change ψ x⁻¹ ((g.natDegree:ℤ[X])*g-θ g)*x^g.natDegree=ψ x (θ g) at hθ
    rw [map_sub,map_mul,hz',mul_zero,zero_sub] at hθ
    obtain ⟨hn,h1⟩ := atRoot x hx m g hd hz
    have h2 := (atRoot x⁻¹ (inv_ne_zero hx) m g hd hz').2
    apply mul_right_cancel₀ (pow_ne_zero 2 hn)
    rw [mul_assoc,mul_assoc _ (A x _),← h1,← hθ,mul_pow,neg_sq,← mul_assoc (A _ _),← h2,← hD]
    ring

  have order {K : Type} [Field K] [CharP K 2] (x : K) (hx : x ≠ 0) (e : K) (he : e^2=e)
      (h : x^4*A x⁻¹ e = (x⁻¹)^4*A x e) : x^3=1 := by
    unfold A at h
    have hu : x*x⁻¹=1 := mul_inv_cancel₀ hx
    have h0 : (x^2+1)^2*(1+e*(x^4+1)/x^2)=0 := by
      field_simp
      grind
    have hc : e=0 ∨ e=1 := by
      apply mul_eq_zero.mp (show e*(e-1)=0 by grind) |>.imp_right
      exact sub_eq_zero.mp
    rcases hc with rfl|rfl <;> field_simp at h0 <;> grind
  have sqCast {K : Type} [Field K] [CharP K 2] (j : ℕ) : (j:K)^2 = (j:K) := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.cast_succ];grind
  have degree_bound (m : ℕ) (g : ℤ[X]) (hm : g.Monic) (hc : g.coeff 0=1)
      (hg : g.reverse=g) (hd : g ∣ T m) : g.natDegree ≤ 3 := by
    classical
    let K := AlgebraicClosure (ZMod 2)
    let f := g.map (Int.castRingHom K)
    let s := (X:K[X])^3-1
    have hn : f ≠ 0 := (hm.map _).ne_zero
    have hs : s ≠ 0 := by
      intro he
      have H := congrArg (eval (0:K)) he
      simp [s] at H
    have sub : f.roots ≤ s.roots := by
      apply Multiset.le_iff_count.mpr
      intro x
      by_cases h : x ∈ f.roots
      · have hfx : f.eval x=0 := (mem_roots hn).mp h
        have hx : x ≠ 0 := by
          intro he
          rw [he,← coeff_zero_eq_eval_zero] at hfx
          simp [f,coeff_map,hc] at hfx
        have hz : ψ x g=0 := by rw [← hfx];exact (eval_map _ x).symm
        have ht := transport x hx m g hd hz hg
        have h3 := order x hx _ (sqCast _) ht
        have hsx : x ∈ s.roots := (mem_roots hs).mpr (by simp [IsRoot,s,h3])
        have hu := (atRoot x hx m g hd hz).1
        have hp : f.roots.count x ≤ 1 := by
          rw [count_roots]
          by_contra! hbig
          have hder := isRoot_iterate_derivative_of_lt_rootMultiplicity hbig
          have hdf : f.derivative.eval x = 0 := by simpa [IsRoot] using hder
          apply hu
          unfold θ;rw [map_mul]
          have hv : ψ x (derivative g)=0 := by
            rw [← hdf]
            dsimp [f]
            rw [derivative_map,eval_map];rfl
          rw [hv,mul_zero]
        exact hp.trans (Multiset.count_pos.mpr hsx)
      · simp [Multiset.count_eq_zero.mpr h]
    calc
      g.natDegree = f.natDegree := (hm.natDegree_map _).symm
      _ = f.roots.card := (IsAlgClosed.splits f).natDegree_eq_card_roots
      _ ≤ s.roots.card := Multiset.card_le_card sub
      _ ≤ s.natDegree := card_roots' _
      _ ≤ 3 := by exact (natDegree_sub_le _ _).trans (by simp)

  exact degree_bound
/-- A cubic branch amenable to a residue-ring lifting argument. -/
def H1 : Prop :=
  ∀ (n : ℕ) (b c : ℤ), 6 ≤ n → ¬ (n+1).Prime → b ≠ c →
    ¬ X^3+C b*X^2+C c*X+1 ∣ ∑ k ∈ range (n+1), C (Nat.stirlingSecond (n+1) (k+1) : ℤ) * X^k

/-- Only asymmetric irreducible factors remain in higher degrees. -/
def H2 : Prop :=
  ∀ (n : ℕ) (g : ℤ[X]), 8 ≤ n → g.Monic → Irreducible g →
    4 ≤ g.natDegree → 2*g.natDegree ≤ n → g.coeff 0=1 → g.reverse ≠ g →
    ((n+1).Prime → Even g.natDegree) →
    ¬ g ∣ ∑ k ∈ range (n+1), C (Nat.stirlingSecond (n+1) (k+1) : ℤ) * X^k

lemma core_step (n : ℕ) :
    X * (∑ k ∈ range (n+1), C (Nat.stirlingSecond (n+1) (k+1) : ℤ) * X^k) =
     ∑ k ∈ range (n+1+1), (Nat.stirlingSecond (n+1) k : ℤ) • (X:ℤ[X])^k := by
  rw [mul_sum,Finset.sum_range_succ' (fun k =>
    (Nat.stirlingSecond (n+1) k : ℤ) • X^k) (n+1)]
  simp only [Nat.stirlingSecond_succ_zero,Nat.cast_zero,zero_smul,add_zero,smul_eq_C_mul]
  exact sum_congr rfl (fun k _ => by rw [pow_succ'];ring)

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_mo_515444_R1.H2 := by
  intro cub higher n g hn hm hdeg half _ _ hdiv
  let P := ∑ k ∈ range (n+1), C (Nat.stirlingSecond (n+1) (k+1) : ℤ) * X^k
  have pos (q : ℤ[X]) (hq : q.Monic) (hpos : 0 < q.natDegree) (hd : q ∣ P) :
      q.coeff 0 = 1 := OMA.ShiftedPascal.positive_divisor_constant n q hq hpos hd
  have even (q : ℤ[X]) (hq : q.Monic) (hd : q ∣ P) (hp : (n+1).Prime) :
      Even q.natDegree := by
    have H := OMA.PascalTouchard.normalized_prime_rat_even hp (by omega)
      (fun _ hj hjp => OMA.PascalPrior.prime_dvd_stirlingSecond hp hj hjp)
      (q.map (algebraMap ℤ ℚ)) (by simpa [P,Polynomial.map_sum] using Polynomial.map_dvd (algebraMap ℤ ℚ) hd)
    rwa [hq.natDegree_map] at H
  have H (q : ℤ[X]) (hq : q.Monic) (hd : q ∣ P) (hl : 2 ≤ q.natDegree)
      (hu : 2*q.natDegree ≤ n) : False := by
    induction hdq : q.natDegree using Nat.strong_induction_on generalizing q with
    | h d ih =>
      have hc := pos q hq (by omega) hd
      have hh := hq.coeff_natDegree
      rw [hdq] at hh
      by_cases h2 : d=2
      · subst d
        have h := q.as_sum_range_C_mul_X_pow
        rw [h2] at h hh
        simp only [sum_range_succ,sum_range_zero,hc,hh,map_one] at h
        have he : q=X^2+C (q.coeff 1)*X+1 := by linear_combination h
        rw [he] at hd
        have := core.1 n _ hd
        omega
      by_cases h3 : d=3
      · subst d
        have h := q.as_sum_range_C_mul_X_pow
        rw [h3] at h hh
        simp only [sum_range_succ,sum_range_zero,hc,hh,map_one] at h
        have he : q=X^3+C (q.coeff 2)*X^2+C (q.coeff 1)*X+1 := by linear_combination h
        have np : ¬ (n+1).Prime := by
          intro hp
          have hpar := even q hq hd hp
          obtain ⟨k,hk⟩ := hpar
          omega
        rw [he] at hd
        by_cases heq : q.coeff 2=q.coeff 1
        · rw [heq,show X^3+C (q.coeff 1)*X^2+C (q.coeff 1)*X+1 =
              (X+1)*(X^2+C (q.coeff 1-1)*X+1) by rw [map_sub,map_one];ring] at hd
          have := core.1 n (q.coeff 1-1) (dvd_trans (dvd_mul_left _ _) hd)
          omega
        exact cub n _ _ (by omega) np heq hd
      have ha : q.reverse ≠ q := by
        intro he
        have := reciprocal_bound (n+1) q hq hc he (by
          rw [← core_step];exact dvd_mul_of_dvd_right hd _)
        omega
      have hi : Irreducible q := by
        refine hq.irreducible_iff_natDegree.mpr ⟨fun h => ?_,?_⟩
        · rw [h,natDegree_one] at hl;omega
        intro u v um vm he
        have hN := natDegree_mul um.ne_zero vm.ne_zero
        rw [he] at hN
        have hud := dvd_trans (show u ∣ q by rw [← he]; exact dvd_mul_right _ _) hd
        have hvd := dvd_trans (show v ∣ q by rw [← he]; exact dvd_mul_left _ _) hd
        by_contra! h
        by_cases hu' : 2 ≤ u.natDegree
        · exact ih u.natDegree (by omega) u um hud hu' (by omega) rfl
        exact ih v.natDegree (by omega) v vm hvd (by omega) (by omega) rfl
      exact higher n q (by omega) hq hi (by omega) hu hc ha (even q hq hd) hd
  exact H g hm hdiv hdeg half

end OMA.R_mo_515444_R1_H2_R1

