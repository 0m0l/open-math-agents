import OMAReductions.R_oeis_a010048_R2_H3_R1
import Mathlib

/-!
# The quadratic discriminant of every positive even Fibonomial row is nonsquare

Credit: @follperson with OpenAI Codex. For the canonical half-degree Q, the norm
of the root discriminant equals Q(2)Q(-2). This is an integer whose residue
modulo 5 is 2 or 3. A rational square integer would reduce to a square.
Consequently the even row is irreducible over the rationals precisely when Q is.

The positive row and modular recurrence are as in the parent reduction. See
John M. Holte, A Lucas-Type Theorem for Fibonomial-Coefficient Residues (1994),
formula (7), for the classical recurrence.
-/

/- The congruence context is the classical mod-five Fibonomial congruence
studied by Holte and Southwick; the division-free proof used here is in ModRows.
The non-dyadic obstruction below is the elementary difference-of-odd-powers
factorization, not a claim of reducibility over the rationals. -/
namespace FibExtraFamily
open Polynomial Finset

theorem fourth_power (a : ZMod 5) (h : a^4=1) (e : ℕ) :
    a^e=a^(e%4) := by
  conv_lhs => rw [← Nat.mod_add_div e 4]
  rw [pow_add,pow_mul,h,one_pow,mul_one]

lemma weight_at_two_mod_four {n k : ℕ} (hn : n%4=2) (hk : k≤n) :
    (3:ZMod 5)^(k*(n-k))=4*(-1)^(n-k)+2 := by
  rw [fourth_power 3 (by decide) _,fourth_power (-1) (by decide) _,Nat.mul_mod]
  have total : (k%4+(n-k)%4)%4=2 := by
    rw [← Nat.add_mod,Nat.add_sub_of_le hk,hn]
  have hk4 := Nat.mod_lt k (by decide : 0<4)
  have ht4 := Nat.mod_lt (n-k) (by decide : 0<4)
  interval_cases a : k%4 <;> interval_cases b : (n-k)%4 <;>
    first | decide | norm_num at total

lemma binomial_shape_two {n : ℕ} (hn : n%4=2) (F : (ZMod 5)[X])
    (coeff : ∀ k, F.coeff k=(n.choose k : ZMod 5)*3^(k*(n-k))) :
    F=4*(1-X)^n+2*(1+X)^n := by
  have even : Even n := Nat.even_iff.mpr (by omega)
  have neg : (1-X : (ZMod 5)[X])^n=(X+C (-1 : ZMod 5))^n := by
    rw [show (1-X : (ZMod 5)[X])=-(X+C (-1)) by simp; ring,even.neg_pow]
  ext k
  rw [neg,coeff_add,show (4:(ZMod 5)[X])=C (4:ZMod 5) by exact (map_ofNat C 4).symm,
    show (2:(ZMod 5)[X])=C (2:ZMod 5) by exact (map_ofNat C 2).symm,
    coeff_C_mul,coeff_C_mul,coeff_X_add_C_pow,coeff_one_add_X_pow,coeff]
  by_cases hk : k≤n
  · rw [weight_at_two_mod_four hn hk]; ring
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp


/-- The unsigned endpoint product is always -2 in F5. -/
theorem product_mod_five (m : ℕ) (hm : 0 < m) (F : (ZMod 5)[X])
    (coeff : ∀ k, F.coeff k=((2*m).choose k : ZMod 5)*3^(k*(2*m-k))) :
    F.eval 1*F.eval (-1) = -2 := by
  have hn : 0<2*m := by omega
  have hpow : (2:ZMod 5)^(2*m)*(2:ZMod 5)^(2*m)=1 := by
    rw [← pow_add,show 2*m+2*m=4*m by omega,pow_mul]
    rw [show (2:ZMod 5)^4=1 by decide,one_pow]
  by_cases h4 : 4∣2*m
  · rw [FibPowerTwo.binomial_shape h4 F coeff]
    simp only [eval_sub,eval_add,eval_mul,eval_ofNat,eval_pow,eval_one,eval_X]
    simp only [sub_self,zero_pow hn.ne',mul_zero,zero_sub,one_add_one_eq_two,
      sub_neg_eq_add,add_neg_cancel,sub_zero]
    calc
      _ = -2*((2:ZMod 5)^(2*m)*2^(2*m)) := by ring
      _ = -2 := by rw [hpow]; ring
  · have hn4 : (2*m)%4=2 := by
      have hh : (2*m)%4≠0 := fun h => h4 (Nat.dvd_of_mod_eq_zero h)
      omega
    rw [binomial_shape_two hn4 F coeff]
    simp only [eval_sub,eval_add,eval_mul,eval_ofNat,eval_pow,eval_one,eval_X]
    simp only [sub_self,zero_pow hn.ne',mul_zero,one_add_one_eq_two,
      sub_neg_eq_add,add_neg_cancel,zero_add,add_zero]
    calc
      _ = 8*((2:ZMod 5)^(2*m)*2^(2*m)) := by ring
      _ = -2 := by rw [hpow]; decide

theorem signed_product_mod_five (m : ℕ) (hm : 0 < m) (F : (ZMod 5)[X])
    (coeff : ∀ k, F.coeff k=((2*m).choose k : ZMod 5)*3^(k*(2*m-k))) :
    (-1)^m*F.eval 1*F.eval (-1) = -2*(-1)^m := by
  rw [mul_assoc,product_mod_five m hm F coeff]
  ring

theorem signed_product_nonsquare (m : ℕ) (hm : 0 < m) (F : (ZMod 5)[X])
    (coeff : ∀ k, F.coeff k=((2*m).choose k : ZMod 5)*3^(k*(2*m-k))) :
    ¬IsSquare ((-1)^m*F.eval 1*F.eval (-1)) := by
  rw [signed_product_mod_five m hm F coeff]
  have hn : ∀ z : ZMod 5, z*z≠2 ∧ z*z≠3 := by decide +kernel
  rintro ⟨z,hz⟩
  rcases neg_one_pow_eq_or (ZMod 5) m with hs|hs
  · rw [hs] at hz
    norm_num at hz
    exact (hn z).2 hz.symm
  · rw [hs] at hz
    norm_num at hz
    exact (hn z).1 hz.symm

end FibExtraFamily

/-
The norm obstruction does not require an irreducible defining polynomial:
the quotient by a monic polynomial has a power basis as a finite free algebra.
Adapted from the reciprocal norm argument by OpenAI Codex and @follperson.
-/

namespace FibNorm
open Polynomial Algebra

theorem powerBasis_norm_shift {K L : Type*} [Field K] [CommRing L] [Algebra K L]
    (b : PowerBasis K L) (a : K) :
    Algebra.norm K (algebraMap K L a - b.gen) = (minpoly K b.gen).eval a := by
  classical
  rw [Algebra.norm_eq_matrix_det b.basis, map_sub, AlgHom.commutes,
    ← charpoly_leftMulMatrix b, Matrix.eval_charpoly]
  rfl

theorem powerBasis_norm_discriminant {K L : Type*} [Field K] [CommRing L] [Algebra K L]
    (b : PowerBasis K L) : Algebra.norm K (b.gen^2-4) =
    (minpoly K b.gen).eval 2 * (minpoly K b.gen).eval (-2) := by
  rw [← powerBasis_norm_shift b, ← powerBasis_norm_shift b, ← map_mul]
  congr 1
  simp only [map_neg, map_ofNat]
  ring

theorem root_discriminant_nonsquare {Q : ℚ[X]} (hm : Q.Monic)
    (hn : ¬ IsSquare (Q.eval 2 * Q.eval (-2))) :
    ¬ IsSquare ((AdjoinRoot.root Q)^2 - 4) := by
  let b := AdjoinRoot.powerBasis hm.ne_zero
  have eq := powerBasis_norm_discriminant b
  rw [AdjoinRoot.minpoly_powerBasis_gen_of_monic hm] at eq
  rintro ⟨z,hz⟩
  apply hn
  refine ⟨Algebra.norm ℚ z,?_⟩
  rw [← eq,← map_mul]
  exact congrArg (Algebra.norm ℚ) hz

end FibNorm

open Polynomial Finset OMA.S_oeis_a010048

namespace FibNorm

theorem eval_cast {K : Type*} [CommRing K] (Z : ℤ[X]) (x : ℤ) :
    (Z.map (Int.castRingHom K)).eval (x:K) = ((Z.eval x : ℤ):K) :=
  Polynomial.eval_map_apply (p:=Z) (Int.castRingHom K) x

theorem rational_norm_nonsquare (m : ℕ)
    (Q : ℚ[X])
    (heval : ∀ x : ℚ, x≠0 → aeval x (fibPoly (2*m)) = x^m*aeval (x+x⁻¹) Q)
    (h5 : ∀ F : (ZMod 5)[X], (∀ k, F.coeff k = ((2*m).choose k : ZMod 5)*3^(k*(2*m-k))) →
      ¬IsSquare ((-1 : ZMod 5)^m*F.eval 1*F.eval (-1))) :
    ¬IsSquare (Q.eval 2*Q.eval (-2)) := by
  let Z : ℤ[X] := ∑ i ∈ range (2*m+1), C (fibonomial (2*m) i : ℤ)*X^i
  let F := Z.map (Int.castRingHom (ZMod 5))
  have hcast : Z.map (Int.castRingHom ℚ) = fibPoly (2*m) := by
    simp [Z, fibPoly, Polynomial.map_sum]
  have hc (k : ℕ) : F.coeff k = ((2*m).choose k : ZMod 5)*3^(k*(2*m-k)) := by
    change (Z.map _).coeff k=_
    rw [coeff_map]
    have hz : Z.coeff k = if k≤2*m then (fibonomial (2*m) k : ℤ) else 0 := by
      have e := congrArg (fun P : ℚ[X] => P.coeff k) hcast
      simp only [Polynomial.coeff_map,Int.coe_castRingHom] at e
      rw [FibReciprocal.fibPoly_coeff] at e
      split_ifs at e ⊢ <;> exact_mod_cast e
    rw [hz]
    by_cases hk : k ≤ 2*m
    · rw [if_pos hk]
      exact FibPowersTwo.row_mod_five fibonomial FibRows.zero FibRows.diag FibRows.pascal _ _ hk
    · rw [if_neg hk,Nat.choose_eq_zero_of_lt (by omega)]; simp
  have e1 := heval 1 (by norm_num)
  have e2 := heval (-1) (by norm_num)
  have a : (fibPoly (2*m)).eval 1=Q.eval 2 := by norm_num at e1 ⊢; exact e1
  have b : (fibPoly (2*m)).eval (-1)=(-1)^m*Q.eval (-2) := by norm_num at e2 ⊢; exact e2
  have sq : (-1 : ℚ)^m*(-1)^m=1 := by rw [← mul_pow]; norm_num
  let z : ℤ := (-1)^m*Z.eval 1*Z.eval (-1)
  have eq : Q.eval 2*Q.eval (-2)=(z:ℚ) := by
    dsimp [z]
    push_cast
    rw [← eval_cast (K:=ℚ) Z 1,← eval_cast (K:=ℚ) Z (-1),hcast]
    push_cast
    rw [a,b]
    linear_combination -(Q.eval 2*Q.eval (-2))*sq
  rw [eq,Rat.isSquare_intCast_iff]
  intro hz
  have e := hz.map (Int.castRingHom (ZMod 5))
  have e1F : F.eval 1 = ((Z.eval 1 : ℤ) : ZMod 5) := by
    simpa only [Int.cast_one] using (eval_cast (K:=ZMod 5) Z 1)
  have e2F : F.eval (-1) = ((Z.eval (-1) : ℤ) : ZMod 5) := by
    simpa only [Int.cast_neg,Int.cast_one] using (eval_cast (K:=ZMod 5) Z (-1))
  have ez : (Int.castRingHom (ZMod 5)) z = (-1)^m*F.eval 1*F.eval (-1) := by
    rw [e1F,e2F]
    simp [z]
  exact h5 F hc (ez ▸ e)

end FibNorm

namespace FibNorm
open Finset Polynomial OMA.S_oeis_a010048

/-- The discriminant obstruction disappears for every positive half-degree. -/
theorem all_discriminants (m : ℕ) (hm : 0 < m) :
    let Q : ℚ[X] := C (fibonomial (2*m) m : ℚ) +
      ∑ i ∈ range m, C (fibonomial (2*m) (m+i+1) : ℚ)*dickson 1 (1 : ℚ) (i+1)
    ¬IsSquare ((AdjoinRoot.root Q)^2-4) := by
  obtain ⟨Q, hQ, mon, _, _, _, hev⟩ := FibReciprocal.canonical_half_exists m
  dsimp only
  rw [← hQ]
  apply root_discriminant_nonsquare mon
  apply rational_norm_nonsquare m Q (fun x hx => hev ℚ x hx)
  exact FibExtraFamily.signed_product_nonsquare m hm

/-- A single half-degree irreducibility test suffices for each even row. -/
theorem irreducible_iff_half (m : ℕ) (hm : 0 < m) :
    let Q : ℚ[X] := C (fibonomial (2*m) m : ℚ) +
      ∑ i ∈ range m, C (fibonomial (2*m) (m+i+1) : ℚ)*dickson 1 (1 : ℚ) (i+1)
    Irreducible (fibPoly (2*m)) ↔ Irreducible Q := by
  exact (OMA.R_oeis_a010048_R2_H3_R1.canonical_criterion m hm).trans
    ⟨And.left,fun h => ⟨h,all_discriminants m hm⟩⟩

end FibNorm

theorem OMA.solution : OMA.R_oeis_a010048_R2_H3_R1.H2 := by
  intro m hm _
  exact FibNorm.all_discriminants m (by omega)



namespace FibExtraFamily
open Polynomial Finset

/-- A transformed binomial with an odd factor in its degree has a proper factor. -/
theorem transformed_reducible (n : ℕ) (hn : 0<n) (he : Even n)
    (hnot : ¬∃ r, n=2^r) (a : ZMod 5) (ha : a=2 ∨ a=3)
    (F : (ZMod 5)[X]) (hd : F.natDegree=n) (u : ZMod 5)
    (shape : F=C u*((1+X)^n-C a*(1-X)^n)) : ¬Irreducible F := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain hpowers | ⟨p,hp,hpn,hpo⟩ := Nat.eq_two_pow_or_exists_odd_prime_and_dvd n
  · exact (hnot hpowers).elim
  obtain ⟨m,hm⟩ := hpn
  have hmpos : 0 < m := by nlinarith [hp.pos]
  have hmlt : m < n := by nlinarith [hp.two_le]
  have heM : Even m := by
    rw [hm,Nat.even_mul] at he
    exact he.resolve_left (Nat.not_even_iff.mpr (Nat.odd_iff.mp hpo))
  have hp4 : p%4=1 ∨ p%4=3 := by
    have hh := Nat.odd_iff.mp hpo
    omega
  have hpp : p*p%4=1 := by
    rcases hp4 with h|h <;> norm_num [Nat.mul_mod,h]
  have ha4 : a^4=1 := by rcases ha with rfl|rfl <;> decide
  have ha1 : a≠1 := by rcases ha with rfl|rfl <;> decide
  let c := a^p
  have hc : c^p=a := by
    dsimp [c]; rw [← pow_mul,fourth_power a ha4,hpp,pow_one]
  have hc1 : c≠1 := by intro h; rw [h,one_pow] at hc; exact ha1 hc.symm
  let g : (ZMod 5)[X] := (1+X)^m-C c*(1-X)^m
  have neg : (1-X : (ZMod 5)[X])^m=(X+C (-1 : ZMod 5))^m := by
    rw [show (1-X : (ZMod 5)[X])=-(X+C (-1)) by simp; ring,heM.neg_pow]
  have hgcoeff : g.coeff m=1-c := by
    dsimp [g]
    rw [neg,coeff_sub,coeff_C_mul,coeff_one_add_X_pow,coeff_X_add_C_pow]
    simp
  have hgle : g.natDegree≤ m := by
    dsimp [g]
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · simpa using natDegree_pow_le_of_le m (show (1+X : (ZMod 5)[X]).natDegree≤1 by compute_degree!)
    · apply (natDegree_C_mul_le _ _).trans
      simpa using natDegree_pow_le_of_le m (show (1-X : (ZMod 5)[X]).natDegree≤1 by compute_degree!)
  have hgm : g.natDegree=m := le_antisymm hgle (le_natDegree_of_ne_zero (hgcoeff ▸ sub_ne_zero.mpr (Ne.symm hc1)))
  have hgu : ¬IsUnit g := by intro h; have hh := natDegree_eq_zero_of_isUnit h; omega
  have hdiv : g∣F := by
    have hh := sub_dvd_pow_sub_pow ((1+X : (ZMod 5)[X])^m) (C c*(1-X)^m) p
    have hh' : g∣(1+X)^n-C a*(1-X)^n := by
      simpa only [g,mul_pow,← pow_mul,← hm,Nat.mul_comm m p,← hm,← map_pow,hc] using hh
    rw [shape]
    exact dvd_mul_of_dvd_right hh' _
  intro hi
  obtain ⟨q,hq⟩ := hdiv
  have hqu : IsUnit q := (hi.isUnit_or_isUnit hq).resolve_left hgu
  have hqn : q.natDegree=0 := natDegree_eq_zero_of_isUnit hqu
  have gnz : g≠0 := by intro h; rw [h,natDegree_zero] at hgm; omega
  have qnz : q≠0 := hqu.ne_zero
  have hh := natDegree_mul gnz qnz
  rw [← hq,hd,hgm,hqn] at hh
  omega

/-- Exact obstruction for any polynomial with the positive-row mod-five coefficients. -/
theorem not_irreducible_of_coeff (n : ℕ) (hn : 0<n) (he : Even n)
    (hnot : ¬∃ r, n=2^r) (F : (ZMod 5)[X])
    (coeff : ∀ k, F.coeff k=(n.choose k : ZMod 5)*3^(k*(n-k))) :
    ¬Irreducible F := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hd : F.natDegree=n := by
    apply le_antisymm
    · exact natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
        rw [coeff,Nat.choose_eq_zero_of_lt hk]; simp
    · apply le_natDegree_of_ne_zero
      rw [coeff,Nat.choose_self,Nat.sub_self,Nat.mul_zero,pow_zero]
      simp
  by_cases h4 : 4∣n
  · apply transformed_reducible n hn he hnot 2 (Or.inl rfl) F hd 4
    rw [FibPowerTwo.binomial_shape h4 F coeff]
    rw [show (4:ZMod 5)=-1 by decide,map_neg,map_one]
    simp only [map_ofNat]
    ring
  · have hn4 : n%4=2 := by
      have hh := Nat.even_iff.mp he
      have hh4 : n%4≠0 := fun h => h4 (Nat.dvd_of_mod_eq_zero h)
      omega
    apply transformed_reducible n hn he hnot 3 (Or.inr rfl) F hd 2
    rw [binomial_shape_two hn4 F coeff]
    rw [show (3:ZMod 5)=-2 by decide,map_neg]
    simp only [map_ofNat]
    ring

/-- This is reducibility over F5, not over Q. -/
theorem positive_row_not_irreducible (n : ℕ) (hn : 0<n) (he : Even n)
    (hnot : ¬∃ r, n=2^r) :
    ¬Irreducible (∑ i ∈ range (n+1),
      C (OMA.S_oeis_a010048.fibonomial n i : ZMod 5)*X^i) := by
  apply not_irreducible_of_coeff n hn he hnot
  intro k
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hk : k≤n
  · rw [Finset.sum_eq_single k]
    · simpa using FibPowersTwo.row_mod_five OMA.S_oeis_a010048.fibonomial
        FibRows.zero FibRows.diag FibRows.pascal n k hk
    · intro b _ hb; rw [if_neg hb.symm]
    · intro h; exact absurd (mem_range.mpr (by omega)) h
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp only [Nat.cast_zero,zero_mul]
    apply sum_eq_zero
    intro b hb
    rw [if_neg (by have hh := mem_range.mp hb; omega)]

end FibExtraFamily


namespace FibExtraFamily
open Polynomial Finset

/-- For even degrees at least four the mod-five row is irreducible exactly
in the dyadic degrees. The exceptional quadratic row is handled separately. -/
theorem irreducible_iff_power_two (n : ℕ) (hn : 4≤n) (he : Even n)
    (F : (ZMod 5)[X])
    (coeff : ∀ k, F.coeff k=(n.choose k : ZMod 5)*3^(k*(n-k))) :
    Irreducible F ↔ ∃ r, n=2^r := by
  constructor
  · intro hi
    by_contra hnot
    exact not_irreducible_of_coeff n (by omega) he hnot F coeff hi
  · rintro ⟨r,rfl⟩
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hr : 2≤r := by
      by_contra hh
      have hh' : r=0 ∨ r=1 := by omega
      rcases hh' with rfl|rfl <;> norm_num at hn
    have hfour : 4∣2^r := by
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hr
      rw [pow_add]
      exact dvd_mul_right 4 (2^t)
    have hd : F.natDegree=2^r := by
      apply le_antisymm
      · exact natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
          rw [coeff,Nat.choose_eq_zero_of_lt hk]; simp
      · apply le_natDegree_of_ne_zero
        rw [coeff,Nat.choose_self,Nat.sub_self,Nat.mul_zero,pow_zero]
        simp
    have hm : F.Monic := by
      rw [Monic,leadingCoeff,hd,coeff]
      simp
    exact FibPowerTwo.mobius_irreducible (2^r) (by positivity) F hm hd
      (FibPowerTwo.binomial_shape hfour F coeff)
      (FibPowersTwo.irreducible_binomial r)

/-- The degree-two row is X²+X+1, irreducible over F5. -/
theorem quadratic_row_irreducible :
    Irreducible ((X : (ZMod 5)[X])^2+X+1) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hm : ((X : (ZMod 5)[X])^2+X+1).Monic := by monicity; norm_num
  have hd : ((X : (ZMod 5)[X])^2+X+1).natDegree=2 := by compute_degree!
  apply (hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).mpr
  apply Multiset.eq_zero_iff_forall_notMem.mpr
  intro z hz
  have hroot := (mem_roots hm.ne_zero).mp hz
  have hh : ∀ z : ZMod 5, z^2+z+1≠0 := by decide +kernel
  exact hh z (by simpa only [IsRoot,eval_add,eval_pow,eval_X,eval_one] using hroot)

/-- Complete mod-five classification among positive even row degrees. -/
theorem even_irreducible_iff_power_two (n : ℕ) (hn : 0<n) (he : Even n)
    (F : (ZMod 5)[X])
    (coeff : ∀ k, F.coeff k=(n.choose k : ZMod 5)*3^(k*(n-k))) :
    Irreducible F ↔ ∃ r, n=2^r := by
  by_cases hn4 : 4≤n
  · exact irreducible_iff_power_two n hn4 he F coeff
  have hn2 : n=2 := by have hh := Nat.even_iff.mp he; omega
  subst n
  have eqF : F=(X : (ZMod 5)[X])^2+X+1 := by
    ext k
    rw [coeff]
    by_cases hk : k≤2
    · interval_cases k
      · norm_num [coeff_one,coeff_X]
      · norm_num [coeff_one,coeff_X]; decide +kernel
      · norm_num [coeff_one,coeff_X]
    · have hk0 : k≠0 := by omega
      have hk1 : k≠1 := by omega
      have hk2 : k≠2 := by omega
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp [coeff_one,coeff_X_pow,coeff_X,hk0,hk2,Ne.symm hk1]
  rw [eqF]
  constructor
  · intro _; exact ⟨1,rfl⟩
  · intro _; exact quadratic_row_irreducible

end FibExtraFamily

namespace FibExtraFamily
open Polynomial Finset OMA.S_oeis_a010048

/-- Exact classification of the positive even Fibonomial rows over the five-element field. -/
theorem positive_row_irreducible_iff (n : ℕ) (hn : 0<n) (he : Even n) :
    Irreducible (∑ i ∈ range (n+1), C (fibonomial n i : ZMod 5)*X^i) ↔
      ∃ r : ℕ, n=2^r := by
  apply even_irreducible_iff_power_two n hn he
  intro k
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hk : k≤n
  · rw [Finset.sum_eq_single k]
    · simpa using FibPowersTwo.row_mod_five fibonomial
        FibRows.zero FibRows.diag FibRows.pascal n k hk
    · intro b _ hb; rw [if_neg hb.symm]
    · intro h; exact absurd (mem_range.mpr (by omega)) h
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp only [Nat.cast_zero,zero_mul]
    apply sum_eq_zero
    intro b hb
    rw [if_neg (by have hh := mem_range.mp hb; omega)]

end FibExtraFamily
