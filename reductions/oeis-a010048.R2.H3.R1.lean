import OMAReductions.R_oeis_a010048_R2
import Mathlib

/-!
# Powers of two and reciprocal reduction for the positive Fibonomial row polynomials

Credit: @follperson with OpenAI Codex. The source conjecture is due to R. Stephan.
The finite/residual split is due to the author of the parent reduction.
Every row of degree a power of two is proved irreducible over the rationals.
For all other even degrees greater than 20, the two remaining conditions
are necessary and sufficient. They use the half-degree polynomial and a
quadratic discriminant in its root field.
-/

/-! Canonical reciprocal representation. Symmetry adapted from @LK46DPA,
PR #161963, with earlier board derivation by @BulletproofXXII. Statement:
@sntntHb. Reciprocal/Dickson construction: OpenAI Codex and @follperson.
This variant has no helper def, abbreviation, notation, or macro. -/
namespace FibReciprocal
open Polynomial Finset OMA.S_oeis_a010048

lemma fibonomial_symm (n k : ℕ) (h : k≤n) : fibonomial n k=fibonomial n (n-k) := by
  let ff (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, Nat.fib (i + 1)

  have ff_pos (n : ℕ) : 0 < ff n :=
    Finset.prod_pos fun _ _ => Nat.fib_pos.mpr (by omega)

  have ff_split (n k : ℕ) (h : k ≤ n) :
      ff n = ff (n - k) * ∏ i ∈ Finset.range k, Nat.fib (n - i) := by
    conv_lhs => rw [← Nat.sub_add_cancel h]
    unfold ff
    rw [Finset.prod_range_add]
    congr 1
    rw [← Finset.prod_range_reflect (fun j => Nat.fib (n - j)) k]
    refine Finset.prod_congr rfl fun i hi => ?_
    have := Finset.mem_range.mp hi
    congr 1
    omega

  have fibonomial_quot (n k : ℕ) (h : k ≤ n) :
      fibonomial n k = ff n / (ff (n - k) * ff k) := by
    unfold fibonomial
    rw [← Nat.div_div_eq_div_mul, ff_split n k h, Nat.mul_div_cancel_left _ (ff_pos _)]

  rw [fibonomial_quot n k h, fibonomial_quot n (n-k) (by omega), Nat.sub_sub_self h, Nat.mul_comm]

lemma fibonomial_self (n : ℕ) : fibonomial n n = 1 := by
  rw [fibonomial_symm n n le_rfl, Nat.sub_self]
  simp [fibonomial]

lemma fibPoly_coeff (n k : ℕ) :
    (fibPoly n).coeff k = if k ≤ n then (fibonomial n k : ℚ) else 0 := by
  unfold fibPoly
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; rw [if_neg hbk.symm]
    · intro hk; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le h)) hk
  · refine Finset.sum_eq_zero fun b hb => ?_
    have hb' := Finset.mem_range.mp hb
    split_ifs with hbk
    · omega
    · rfl

lemma fibPoly_natDegree (n : ℕ) : (fibPoly n).natDegree = n := by
  apply le_antisymm
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    rw [fibPoly_coeff, if_neg (by omega)]
  · refine le_natDegree_of_ne_zero ?_
    rw [fibPoly_coeff, if_pos le_rfl, fibonomial_self]
    norm_num


theorem fibPoly_monic (n : ℕ) : (fibPoly n).Monic := by
  rw [Monic, leadingCoeff, fibPoly_natDegree, fibPoly_coeff, if_pos le_rfl, fibonomial_self]
  norm_num
lemma dickson_degree_monic (n : ℕ) :
    (dickson 1 (1 : ℚ) n).natDegree = n ∧
      (0<n → (dickson 1 (1 : ℚ) n).Monic) := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [dickson]
  | one => simp [dickson]
  | more n h0 h1 =>
    have hm := h1.2 (by omega : 0<n+1)
    have hd : (X*dickson 1 (1 : ℚ) (n+1)).natDegree = n+2 := by
      rw [natDegree_X_mul hm.ne_zero, h1.1]
    have hlt : (dickson 1 (1 : ℚ) n).natDegree < (X*dickson 1 (1 : ℚ) (n+1)).natDegree := by
      rw [h0.1, hd]; omega
    rw [dickson_add_two, C_1, one_mul]
    exact ⟨(natDegree_sub_eq_left_of_natDegree_lt hlt).trans hd,
      fun _ => (monic_X.mul hm).sub_of_left (degree_lt_degree hlt)⟩

theorem halfFrom_degree_monic (H : (ℕ → ℚ) → ℕ → ℚ[X])
    (hH : ∀ a m, H a m = C (a m) + ∑ i ∈ range m, C (a (m+i+1))*dickson 1 (1 : ℚ) (i+1)) (a : ℕ → ℚ) (m : ℕ) (h : a (2*m)=1) :
    (H a m).natDegree = m ∧ (H a m).Monic := by
  cases m with
  | zero => simp [hH, show a 0=1 by simpa using h]
  | succ m =>
    let low := C (a (m+1)) + ∑ i ∈ range m, C (a (m+1+i+1))*dickson 1 (1 : ℚ) (i+1)
    have he : H a (m+1) = low+dickson 1 (1 : ℚ) (m+1) := by
      rw [hH]
      rw [sum_range_succ, show m+1+m+1=2*(m+1) by omega, h]
      simp [low, add_assoc]
    have hl : low.natDegree ≤ m := by
      apply (natDegree_add_le _ _).trans
      apply max_le
      · simp
      · apply natDegree_sum_le_of_forall_le
        intro i hi
        apply (natDegree_C_mul_le _ _).trans
        rw [(dickson_degree_monic (i+1)).1]
        have := mem_range.mp hi
        omega
    have hd := dickson_degree_monic (m+1)
    have hlt : low.natDegree < (dickson 1 (1 : ℚ) (m+1)).natDegree := by rw [hd.1]; omega
    rw [he]
    exact ⟨(natDegree_add_eq_right_of_natDegree_lt hlt).trans hd.1,
      (hd.2 (by omega)).add_of_right (degree_lt_degree hlt)⟩

lemma sum_pairs {R : Type*} [AddCommMonoid R] (f : ℕ → R) (m : ℕ) :
    ∑ k ∈ range (2*m+1), f k = f m +
      ∑ i ∈ range m, (f (m+i+1)+f (m-(i+1))) := by
  have hl : ∑ k ∈ range m, f k = ∑ i ∈ range m, f (m-(i+1)) := by
    rw [← sum_range_reflect f m]
    apply sum_congr rfl
    intro i hi
    congr 1
    omega
  rw [show 2*m+1=(m+1)+m by omega, sum_range_add, sum_range_succ, hl, sum_add_distrib]
  have hu : (∑ i ∈ range m, f (m+1+i)) = ∑ i ∈ range m, f (m+i+1) := by
    apply sum_congr rfl
    intro i hi
    congr 1
    omega
  rw [hu]
  ac_rfl


lemma eval_dickson_unit {K : Type*} [CommRing K] [Algebra ℚ K]
    (x y : K) (hxy : x*y=1) (i : ℕ) :
    aeval (x+y) (dickson 1 (1 : ℚ) i) = x^i+y^i := by
  rw [← eval_map_algebraMap, map_dickson]
  simpa using dickson_one_one_eval_add_inv x y hxy i

lemma pair_unit {K : Type*} [CommRing K] (x y : K) (hxy : x*y=1)
    (m j : ℕ) (hj : j ≤ m) : x^m*(x^j+y^j) = x^(m+j)+x^(m-j) := by
  have hc : x^m*y^j = x^(m-j) := by
    calc
      x^m*y^j = (x^(m-j)*x^j)*y^j := by rw [← pow_add, Nat.sub_add_cancel hj]
      _ = x^(m-j)*(x*y)^j := by rw [mul_pow]; ring
      _ = x^(m-j) := by rw [hxy, one_pow, mul_one]
  rw [mul_add, ← pow_add, hc]

theorem halfFrom_reconstruct_eval (H : (ℕ → ℚ) → ℕ → ℚ[X])
    (hH : ∀ a m, H a m = C (a m) + ∑ i ∈ range m, C (a (m+i+1))*dickson 1 (1 : ℚ) (i+1)) {K : Type*} [CommRing K] [Algebra ℚ K]
    (a : ℕ → ℚ) (m : ℕ) (sym : ∀ k≤2*m, a k=a (2*m-k))
    (x y : K) (hxy : x*y=1) :
    (∑ k ∈ range (2*m+1), algebraMap ℚ K (a k)*x^k) =
      x^m*aeval (x+y) (H a m) := by
  rw [sum_pairs]
  rw [hH]
  simp only [map_add, map_sum, map_mul, aeval_C, eval_dickson_unit x y hxy]
  rw [mul_add, mul_sum]
  congr 1
  · ring
  · apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    have hs : a (m-(i+1))=a (m+i+1) := by
      rw [sym (m-(i+1)) (by omega)]
      congr 1
      omega
    rw [hs]
    have hp := pair_unit x y hxy m (i+1) (by omega)
    have hidx : m+(i+1)=m+i+1 := by omega
    rw [hidx] at hp
    rw [show x^m*(algebraMap ℚ K (a (m+i+1))*(x^(i+1)+y^(i+1))) =
        algebraMap ℚ K (a (m+i+1))*(x^m*(x^(i+1)+y^(i+1))) by ring, hp]
    ring

theorem half_reconstruct_eval (H : (ℕ → ℚ) → ℕ → ℚ[X])
    (hH : ∀ a m, H a m = C (a m) + ∑ i ∈ range m, C (a (m+i+1))*dickson 1 (1 : ℚ) (i+1))
    {K : Type*} [CommRing K] [Algebra ℚ K]
    (m : ℕ) (Q : ℚ[X]) (hQ : Q=H (fun k => (fibonomial (2*m) k : ℚ)) m)
    (x y : K) (hxy : x*y=1) :
    aeval x (fibPoly (2*m)) = x^m*aeval (x+y) Q := by
  rw [hQ]
  simp only [fibPoly, map_sum, map_mul, aeval_C, map_pow, aeval_X]
  exact halfFrom_reconstruct_eval H hH (fun k => (fibonomial (2*m) k : ℚ)) m
    (by intro k hk; exact_mod_cast fibonomial_symm (2*m) k hk) x y hxy

theorem cleared_eval (T : ℕ → ℚ[X] → ℚ[X])
    (hT : ∀ m Q, T m Q = ∑ i ∈ range (m+1), C (Q.coeff i)*X^(m-i)*(X^2+1)^i) {K : Type*} [Field K] [Algebra ℚ K]
    (m : ℕ) (Q : ℚ[X]) (hd : Q.natDegree≤ m) (x : K) (hx : x≠0) :
    aeval x (T m Q) = x^m*aeval (x+x⁻¹) Q := by
  rw [hT]
  simp only [map_sum, map_mul, aeval_C, map_pow, aeval_X, map_add, map_one]
  rw [aeval_eq_sum_range' (by omega : Q.natDegree< m+1) (x+x⁻¹), mul_sum]
  apply sum_congr rfl
  intro i hi
  have hi' : i≤ m := by have := mem_range.mp hi; omega
  simp only [Algebra.smul_def]
  have hb : x^2+1=x*(x+x⁻¹) := by rw [mul_add, mul_inv_cancel₀ hx]; ring
  have hp : x^(m-i)*x^i=x^m := by rw [← pow_add, Nat.sub_add_cancel hi']
  rw [hb, mul_pow]
  calc
    _ = (algebraMap ℚ K (Q.coeff i)*(x^(m-i)*x^i))*(x+x⁻¹)^i := by ring
    _ = _ := by rw [hp]; ring

theorem cleared_eq_source (H : (ℕ → ℚ) → ℕ → ℚ[X])
    (hH : ∀ a m, H a m = C (a m) + ∑ i ∈ range m, C (a (m+i+1))*dickson 1 (1 : ℚ) (i+1))
    (T : ℕ → ℚ[X] → ℚ[X])
    (hT : ∀ m Q, T m Q = ∑ i ∈ range (m+1), C (Q.coeff i)*X^(m-i)*(X^2+1)^i)
    (m : ℕ) (Q : ℚ[X]) (hQ : Q=H (fun k => (fibonomial (2*m) k : ℚ)) m) :
    T m Q=fibPoly (2*m) := by
  have hdeg : Q.natDegree=m := by
    rw [hQ]
    exact (halfFrom_degree_monic H hH _ m (by simp [fibonomial_self])).1
  apply Polynomial.eq_of_infinite_eval_eq
  have hs : ({0} : Set ℚ)ᶜ.Infinite := (Set.finite_singleton 0).infinite_compl
  apply hs.mono
  intro x hx
  have hx' : x≠0 := by simpa using hx
  change aeval x (T m Q)=aeval x (fibPoly (2*m))
  exact (cleared_eval T hT m Q hdeg.le x hx').trans
    (half_reconstruct_eval H hH m Q hQ x x⁻¹ (mul_inv_cancel₀ hx')).symm

lemma fibPoly_coeff_zero (n : ℕ) : (fibPoly n).coeff 0=1 := by
  rw [fibPoly_coeff, if_pos (Nat.zero_le _)]
  norm_num [fibonomial]

set_option maxHeartbeats 1000000 in
theorem canonical_half_exists (m : ℕ) :
    ∃ Q : ℚ[X],
      Q = C (fibonomial (2*m) m : ℚ) +
        ∑ i ∈ range m, C (fibonomial (2*m) (m+i+1) : ℚ)*dickson 1 (1 : ℚ) (i+1) ∧
      Q.Monic ∧ Q.natDegree=m ∧
      fibPoly (2*m) = ∑ i ∈ range (m+1), C (Q.coeff i)*X^(m-i)*(X^2+1)^i ∧
      (fibPoly (2*m)).coeff 0=1 ∧
      ∀ (K : Type*) [Field K] [Algebra ℚ K] (x : K), x≠0 →
        aeval x (fibPoly (2*m)) = x^m*aeval (x+x⁻¹) Q := by
  let H := fun (a : ℕ → ℚ) (m : ℕ) => C (a m) + ∑ i ∈ range m, C (a (m+i+1))*dickson 1 (1 : ℚ) (i+1)
  have hH : ∀ a m, H a m = C (a m) + ∑ i ∈ range m, C (a (m+i+1))*dickson 1 (1 : ℚ) (i+1) := by intros; rfl
  let T := fun (m : ℕ) (Q : ℚ[X]) => ∑ i ∈ range (m+1), C (Q.coeff i)*X^(m-i)*(X^2+1)^i
  have hT : ∀ m Q, T m Q = ∑ i ∈ range (m+1), C (Q.coeff i)*X^(m-i)*(X^2+1)^i := by intros; rfl
  let Q := H (fun k => (fibonomial (2*m) k : ℚ)) m
  have hd := halfFrom_degree_monic H hH (fun k => (fibonomial (2*m) k : ℚ)) m (by simp [fibonomial_self])
  refine ⟨Q, rfl, hd.2, hd.1, ?_, fibPoly_coeff_zero (2*m), ?_⟩
  · exact (cleared_eq_source H hH T hT m Q rfl).symm
  · intro K _ _ x hx
    exact half_reconstruct_eval H hH m Q rfl x x⁻¹ (mul_inv_cancel₀ hx)
end FibReciprocal

/-!
The field-tower argument adapts the pattern of Mathlib's
Polynomial.irreducible_comp (Apache 2.0), with the rational generator z+z⁻¹
and its quadratic relation in place of polynomial composition:
https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/FieldTheory/IntermediateField/Adjoin/Basic.lean.
-/

open Polynomial IntermediateField Module
namespace ReciprocalField
universe u

lemma quadratic_irreducible {K : Type*} [Field K] [NeZero (2 : K)] (t : K)
    (hns : ¬ IsSquare (t^2-4)) :
    Irreducible ((X : K[X])^2-C t*X+1) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · have hd : ((X : K[X])^2-C t*X+1).natDegree=2 := by compute_degree!
    simp [hd]
  · intro x hx
    have h : x^2-t*x+1=0 := by simpa [Polynomial.IsRoot] using hx
    apply hns
    refine ⟨2*x-t, ?_⟩
    linear_combination -4*h

/-- A rational-function version of the field-tower composition criterion. -/
theorem irreducible_of_root_quadratic {K : Type u} [Field K] {P Q : K[X]}
    (hQ : Irreducible Q) (hQm : Q.Monic) (hPm : P.Monic)
    (hdeg : P.natDegree=2*Q.natDegree) (hP0 : P.eval 0 ≠ 0)
    (hidentity : ∀ (E : Type u) [Field E] [Algebra K E] (z : E), z ≠ 0 →
      aeval z P = z^Q.natDegree * aeval (z+z⁻¹) Q)
    (hquad : ∀ (E : Type u) [Field E] [Algebra K E] (t : E), minpoly K t = Q →
      Irreducible ((X : K⟮t⟯[X])^2-C (AdjoinSimple.gen K t)*X+1)) :
    Irreducible P := by
  classical
  have hQd : Q.natDegree ≠ 0 := fun e =>
    not_irreducible_C (Q.coeff 0) (eq_C_of_natDegree_eq_zero e ▸ hQ)
  have hpu : ¬ IsUnit P := by
    intro hu
    have := natDegree_eq_zero_of_isUnit hu
    omega
  obtain ⟨f,hf,hfP⟩ := WfDvdMonoid.exists_irreducible_factor hpu hPm.ne_zero
  suffices hfdeg : f.natDegree=P.natDegree from
    (associated_of_dvd_of_natDegree_le hfP hPm.ne_zero hfdeg.ge).irreducible hf
  let : Fact (Irreducible f) := ⟨hf⟩
  let L := AdjoinRoot f
  let := (AdjoinRoot.powerBasis hf.ne_zero).finite
  let z : L := AdjoinRoot.root f
  have hzP : aeval z P = 0 :=
    aeval_eq_zero_of_dvd_aeval_eq_zero hfP (AdjoinRoot.eval₂_root f)
  have hz : z ≠ 0 := by
    intro heq
    apply hP0
    have hzero : aeval (0 : L) P = 0 := by simpa [heq] using hzP
    rw [← coeff_zero_eq_aeval_zero'] at hzero
    have hc : P.coeff 0=0 := (algebraMap K L).injective (by simpa using hzero)
    simpa only [← coeff_zero_eq_eval_zero] using hc
  let t := z+z⁻¹
  have htQ : aeval t Q=0 := by
    rw [hidentity L z hz] at hzP
    exact (mul_eq_zero.mp hzP).resolve_left (pow_ne_zero _ hz)
  have hmin : minpoly K t=Q :=
    (minpoly.eq_of_irreducible_of_monic hQ htQ hQm).symm
  have hdF : finrank K K⟮t⟯=Q.natDegree := by
    rw [adjoin.finrank, hmin]
    exact IsIntegral.of_finite _ _
  let g : K⟮t⟯[X] := X^2-C (AdjoinSimple.gen K t)*X+1
  have hgm : g.Monic := by
    dsimp [g]
    monicity <;> norm_num
  have hgdeg : g.natDegree=2 := by dsimp [g]; compute_degree!
  have hgroot : aeval z g=0 := by
    simp only [g,map_add,map_sub,map_pow,aeval_X,map_mul,aeval_C,map_one]
    change z^2-(z+z⁻¹)*z+1=0
    rw [add_mul,inv_mul_cancel₀ hz]
    ring
  have hgmin : minpoly K⟮t⟯ z=g :=
    (minpoly.eq_of_irreducible_of_monic (hquad L t hmin) hgroot hgm).symm
  have hdL : finrank K⟮t⟯ L=2 := by
    have htop : K⟮t⟯⟮z⟯=⊤ := by
      apply restrictScalars_injective K
      rw [restrictScalars_top,adjoin_adjoin_left,Set.union_comm,← adjoin_adjoin_left,
        adjoin_root_eq_top f,restrictScalars_adjoin]
      simp
    rw [← finrank_top',← htop,adjoin.finrank,hgmin,hgdeg]
    exact IsIntegral.of_finite _ _
  have hmul := finrank_mul_finrank K K⟮t⟯ L
  rw [hdF,hdL,(AdjoinRoot.powerBasis hf.ne_zero).finrank,AdjoinRoot.powerBasis_dim] at hmul
  omega

end ReciprocalField

open Polynomial IntermediateField
namespace ReciprocalField
universe u

theorem nonsquare_transport {K : Type u} [Field K] {Q : K[X]}
    (hQ : Irreducible Q) (hns : ¬ IsSquare ((AdjoinRoot.root Q)^2-4))
    (E : Type u) [Field E] [Algebra K E] (t : E) (ht : minpoly K t=Q) :
    ¬ IsSquare ((AdjoinSimple.gen K t)^2-4) := by
  classical
  let : Fact (Irreducible Q) := ⟨hQ⟩
  have hint : IsIntegral K t := minpoly.ne_zero_iff.mp (by rw [ht]; exact hQ.ne_zero)
  let e : AdjoinRoot Q ≃ₐ[K] K⟮t⟯ :=
    (AdjoinRoot.algEquivOfEq K Q (minpoly K t) ht.symm).trans
      (adjoinRootEquivAdjoin K hint)
  have he : e (AdjoinRoot.root Q)=AdjoinSimple.gen K t := by
    dsimp [e]
    rw [AdjoinRoot.algEquivOfEq_root,adjoinRootEquivAdjoin_apply_root]
  have he' : e.symm (AdjoinSimple.gen K t)=AdjoinRoot.root Q := by
    rw [← he,e.symm_apply_apply]
  intro hs
  apply hns
  have hfour : e.symm (4 : K⟮t⟯)=(4 : AdjoinRoot Q) := map_ofNat e.symm 4
  simpa only [map_sub,map_pow,he',hfour] using hs.map e.symm

theorem irreducible_reciprocal {P Q : ℚ[X]}
    (hQ : Irreducible Q) (hQm : Q.Monic) (hPm : P.Monic)
    (hdeg : P.natDegree=2*Q.natDegree) (hP0 : P.eval 0 ≠ 0)
    (hidentity : ∀ (E : Type) [Field E] [Algebra ℚ E] (z : E), z ≠ 0 →
      aeval z P = z^Q.natDegree * aeval (z+z⁻¹) Q)
    (hns : ¬ IsSquare ((AdjoinRoot.root Q)^2-4)) : Irreducible P := by
  apply irreducible_of_root_quadratic hQ hQm hPm hdeg hP0 hidentity
  intro E _ _ t ht
  apply quadratic_irreducible
  exact nonsquare_transport hQ hns E t ht

end ReciprocalField

namespace FibReciprocal
open Polynomial Algebra

theorem powerBasis_norm_shift {K L : Type*} [Field K] [Field L] [Algebra K L]
    (b : PowerBasis K L) (a : K) :
    Algebra.norm K (algebraMap K L a - b.gen) = (minpoly K b.gen).eval a := by
  classical
  rw [Algebra.norm_eq_matrix_det b.basis, map_sub, AlgHom.commutes,
    ← charpoly_leftMulMatrix b, Matrix.eval_charpoly]
  rfl

theorem powerBasis_norm_discriminant {K L : Type*} [Field K] [Field L] [Algebra K L]
    (b : PowerBasis K L) : Algebra.norm K (b.gen^2-4) =
    (minpoly K b.gen).eval 2 * (minpoly K b.gen).eval (-2) := by
  rw [← powerBasis_norm_shift b, ← powerBasis_norm_shift b, ← map_mul]
  congr 1
  simp only [map_neg, map_ofNat]
  ring

theorem root_discriminant_nonsquare {Q : ℚ[X]} (hm : Q.Monic) (hi : Irreducible Q)
    (hn : ¬ IsSquare (Q.eval 2 * Q.eval (-2))) :
    ¬ IsSquare ((AdjoinRoot.root Q)^2 - 4) := by
  let _ : Fact (Irreducible Q) := ⟨hi⟩
  let b := AdjoinRoot.powerBasis hi.ne_zero
  have eq := powerBasis_norm_discriminant b
  rw [AdjoinRoot.minpoly_powerBasis_gen_of_monic hm] at eq
  rintro ⟨z,hz⟩
  apply hn
  refine ⟨Algebra.norm ℚ z,?_⟩
  rw [← eq,← map_mul]
  exact congrArg (Algebra.norm ℚ) hz

end FibReciprocal

open Polynomial IntermediateField Module
namespace FibReciprocal

/-- An irreducible reciprocal polynomial has an irreducible half-degree image. -/
theorem irreducible_image {K : Type} [Field K] {P Q : K[X]}
    (hp : Irreducible P) (hqm : Q.Monic)
    (hdeg : P.natDegree=2*Q.natDegree) (h0 : P.eval 0 ≠ 0)
    (identity : ∀ (E : Type) [Field E] [Algebra K E] (z : E), z ≠ 0 →
      aeval z P = z^Q.natDegree * aeval (z+z⁻¹) Q) : Irreducible Q := by
  classical
  let _ : Fact (Irreducible P) := ⟨hp⟩
  let L := AdjoinRoot P
  let _ := (AdjoinRoot.powerBasis hp.ne_zero).finite
  let z : L := AdjoinRoot.root P
  have hzP : aeval z P = 0 := AdjoinRoot.eval₂_root P
  have hz : z ≠ 0 := by
    intro he
    apply h0
    have hzero : aeval (0:L) P = 0 := by simpa [he] using hzP
    rw [← coeff_zero_eq_aeval_zero'] at hzero
    have hc : P.coeff 0=0 := (algebraMap K L).injective (by simpa using hzero)
    simpa only [← coeff_zero_eq_eval_zero] using hc
  let t := z+z⁻¹
  have htQ : aeval t Q = 0 := by
    rw [identity L z hz] at hzP
    exact (mul_eq_zero.mp hzP).resolve_left (pow_ne_zero _ hz)
  have it : IsIntegral K t := IsIntegral.of_finite _ _
  let g : K⟮t⟯[X] := X^2 - C (AdjoinSimple.gen K t)*X+1
  have gdeg : g.natDegree = 2 := by dsimp [g]; compute_degree!
  have gn : g ≠ 0 := by intro e; simp [e] at gdeg
  have gz : aeval z g=0 := by
    simp only [g,map_add,map_sub,map_pow,aeval_X,map_mul,aeval_C,map_one]
    change z^2-(z+z⁻¹)*z+1=0
    rw [add_mul,inv_mul_cancel₀ hz]
    ring
  have htop : K⟮t⟯⟮z⟯ = ⊤ := by
    apply restrictScalars_injective K
    rw [restrictScalars_top,adjoin_adjoin_left,Set.union_comm,← adjoin_adjoin_left,
      adjoin_root_eq_top P,restrictScalars_adjoin]
    simp
  have hL : finrank K⟮t⟯ L ≤ 2 := by
    rw [← finrank_top',← htop,adjoin.finrank (IsIntegral.of_finite _ _)]
    exact (natDegree_le_of_dvd (minpoly.dvd _ _ gz) gn).trans gdeg.le
  have dim := finrank_mul_finrank K K⟮t⟯ L
  rw [adjoin.finrank it,(AdjoinRoot.powerBasis hp.ne_zero).finrank,AdjoinRoot.powerBasis_dim] at dim
  have le : Q.natDegree ≤ (minpoly K t).natDegree := by
    have := Nat.mul_le_mul_left (minpoly K t).natDegree hL
    omega
  have eq := eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic it) hqm (minpoly.dvd _ _ htQ) le
  exact eq ▸ minpoly.irreducible it

/-- A square discriminant would produce a root in an extension of insufficient degree. -/
theorem nonsquare_of_irreducible_lift {P Q : ℚ[X]} (hp : Irreducible P) (hm : P.Monic)
    (hq : Irreducible Q) (hdeg : Q.natDegree < P.natDegree)
    (identity : ∀ (E : Type) [Field E] [Algebra ℚ E] (z : E), z ≠ 0 →
      aeval z P = z^Q.natDegree * aeval (z+z⁻¹) Q) :
    ¬ IsSquare ((AdjoinRoot.root Q)^2-4) := by
  let _ : Fact (Irreducible Q) := ⟨hq⟩
  let L := AdjoinRoot Q
  let _ := (AdjoinRoot.powerBasis hq.ne_zero).finite
  let t : L := AdjoinRoot.root Q
  rintro ⟨v,hv⟩
  change t^2-4 = v*v at hv
  let z := (t+v)/2
  have quad : z^2-t*z+1=0 := by dsimp [z]; linear_combination -hv/4
  have hz : z≠0 := by
    intro h
    simp [h] at quad
  have ht : z+z⁻¹=t := by
    apply mul_right_cancel₀ hz
    rw [add_mul, inv_mul_cancel₀ hz]
    linear_combination quad
  have hpz : aeval z P=0 := by
    rw [identity L z hz,ht,show aeval t Q=0 from AdjoinRoot.eval₂_root Q,mul_zero]
  have bound := minpoly.natDegree_le (A:=ℚ) z
  rw [← minpoly.eq_of_irreducible_of_monic hp hpz hm,
    (AdjoinRoot.powerBasis hq.ne_zero).finrank,AdjoinRoot.powerBasis_dim] at bound
  omega

end FibReciprocal

namespace FibReciprocal
open Polynomial

theorem reciprocal_criterion {P Q : ℚ[X]} (hp : P.Monic) (hq : Q.Monic)
    (hd : P.natDegree=2*Q.natDegree) (pos : 0<Q.natDegree) (hn : P.eval 0≠0)
    (hid : ∀ (E : Type) [Field E] [Algebra ℚ E] (z : E), z≠0 →
      aeval z P = z^Q.natDegree * aeval (z+z⁻¹) Q) :
    Irreducible P ↔ Irreducible Q ∧ ¬IsSquare ((AdjoinRoot.root Q)^2-4) := by
  constructor
  · intro h
    have iq := irreducible_image h hq hd hn hid
    exact ⟨iq,nonsquare_of_irreducible_lift h hp iq (by omega) hid⟩
  · rintro ⟨iq, ns⟩
    exact ReciprocalField.irreducible_reciprocal iq hq hp hd hn hid ns

end FibReciprocal

/-! Exact natural Fibonomial recurrence and integrality. Fibonacci-factorial
quotient adapted from @LK46DPA, PR #161963 (earlier @BulletproofXXII board work).
Recurrence/integrality: OpenAI Codex and @follperson. No global helper definitions. -/
namespace FibRows
open Finset OMA.S_oeis_a010048

set_option maxHeartbeats 1000000 in
theorem identities :
    (∀ n : ℕ, fibonomial n 0=1) ∧ (∀ n : ℕ, fibonomial n n=1) ∧
    ∀ n k : ℕ, k<n → fibonomial (n+1) (k+1) =
      Nat.fib k*fibonomial n (k+1)+Nat.fib (n-k+1)*fibonomial n k := by
  let ff (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, Nat.fib (i + 1)

  have ff_pos (n : ℕ) : 0 < ff n :=
    Finset.prod_pos fun _ _ => Nat.fib_pos.mpr (by omega)

  have ff_split (n k : ℕ) (h : k ≤ n) :
      ff n = ff (n - k) * ∏ i ∈ Finset.range k, Nat.fib (n - i) := by
    conv_lhs => rw [← Nat.sub_add_cancel h]
    unfold ff
    rw [Finset.prod_range_add]
    congr 1
    rw [← Finset.prod_range_reflect (fun j => Nat.fib (n - j)) k]
    refine Finset.prod_congr rfl fun i hi => ?_
    have := Finset.mem_range.mp hi
    congr 1
    omega

  have fibonomial_quot (n k : ℕ) (h : k ≤ n) :
      fibonomial n k = ff n / (ff (n - k) * ff k) := by
    unfold fibonomial
    rw [← Nat.div_div_eq_div_mul, ff_split n k h, Nat.mul_div_cancel_left _ (ff_pos _)]


  have ff_succ (n : ℕ) : ff (n+1)=ff n*Nat.fib (n+1) := by
    simp [ff, prod_range_succ]

  have zero (n : ℕ) : fibonomial n 0=1 := by simp [fibonomial]

  have diag (n : ℕ) : fibonomial n n=1 := by
    rw [fibonomial_quot n n le_rfl, Nat.sub_self]
    simp [ff]

  have scaled_step (n k : ℕ) (hk : k<n)
      (h1 : ff (n-(k+1))*ff (k+1)*fibonomial n (k+1)=ff n)
      (h0 : ff (n-k)*ff k*fibonomial n k=ff n) :
      (ff (n-k)*ff (k+1)) *
        (Nat.fib k*fibonomial n (k+1)+Nat.fib (n-k+1)*fibonomial n k)=ff (n+1) := by
    have he : ff (n-k)=ff (n-(k+1))*Nat.fib (n-k) := by
      rw [show n-k=n-(k+1)+1 by omega, ff_succ]
    have hs1 : ff (n-k)*ff (k+1)*fibonomial n (k+1)=ff n*Nat.fib (n-k) := by
      calc
        _ = Nat.fib (n-k)*(ff (n-(k+1))*ff (k+1)*fibonomial n (k+1)) := by rw [he]; ring
        _ = _ := by rw [h1]; ring
    have hs0 : ff (n-k)*ff (k+1)*fibonomial n k=Nat.fib (k+1)*ff n := by
      calc
        _ = Nat.fib (k+1)*(ff (n-k)*ff k*fibonomial n k) := by rw [ff_succ]; ring
        _ = _ := by rw [h0]
    have hf := Nat.fib_add k (n-k)
    rw [show k+(n-k)+1=n+1 by omega] at hf
    calc
      _ = Nat.fib k*(ff (n-k)*ff (k+1)*fibonomial n (k+1)) +
          Nat.fib (n-k+1)*(ff (n-k)*ff (k+1)*fibonomial n k) := by ring
      _ = ff n*(Nat.fib k*Nat.fib (n-k)+Nat.fib (k+1)*Nat.fib (n-k+1)) := by rw [hs1, hs0]; ring
      _ = ff (n+1) := by rw [← hf, ff_succ]

  have scaled (n : ℕ) : ∀ k≤n, ff (n-k)*ff k*fibonomial n k=ff n := by
    induction n with
    | zero =>
      intro k hk
      have hk0 : k=0 := by omega
      subst k
      norm_num [ff, fibonomial]
    | succ n ih =>
      intro j hj
      by_cases hzero : j=0
      · subst j; simp [zero, ff]
      by_cases hdiag : j=n+1
      · subst j; simp [diag, ff]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hzero
      have hk : k<n := by omega
      have hs := scaled_step n k hk (ih (k+1) (by omega)) (ih k (by omega))
      have he : fibonomial (n+1) (k+1) =
          Nat.fib k*fibonomial n (k+1)+Nat.fib (n-k+1)*fibonomial n k := by
        rw [fibonomial_quot (n+1) (k+1) (by omega), show n+1-(k+1)=n-k by omega, ← hs]
        exact Nat.mul_div_cancel_left _ (mul_pos (ff_pos _) (ff_pos _))
      rw [he, show n+1-(k+1)=n-k by omega]
      exact hs

  have pascal (n k : ℕ) (hk : k<n) :
      fibonomial (n+1) (k+1) = Nat.fib k*fibonomial n (k+1)+Nat.fib (n-k+1)*fibonomial n k := by
    have hnew := scaled (n+1) (k+1) (by omega)
    rw [show n+1-(k+1)=n-k by omega] at hnew
    have hold := scaled_step n k hk (scaled n (k+1) (by omega)) (scaled n k (by omega))
    exact Nat.eq_of_mul_eq_mul_left (mul_pos (ff_pos _) (ff_pos _)) (hnew.trans hold.symm)

  exact ⟨zero, diag, pascal⟩

theorem zero (n : ℕ) : fibonomial n 0=1 := identities.1 n

theorem diag (n : ℕ) : fibonomial n n=1 := identities.2.1 n

theorem pascal (n k : ℕ) (hk : k<n) :
    fibonomial (n+1) (k+1)=Nat.fib k*fibonomial n (k+1)+Nat.fib (n-k+1)*fibonomial n k :=
  identities.2.2 n k hk
end FibRows

namespace FibPowersTwo
open Finset

lemma fib_succ_mod_five (n : ℕ) : (Nat.fib (n+1) : ZMod 5) = (n+1)*3^n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n ih0 ih1 =>
    rw [show n+2+1=n+1+2 by omega,Nat.fib_add_two,Nat.cast_add,ih0,ih1]
    rw [pow_succ,pow_succ]
    push_cast
    ring_nf
    rw [show (9 : ZMod 5)=4 by decide,show (27 : ZMod 5)=7 by decide]

lemma fib_mod_five (n : ℕ) : (Nat.fib n : ZMod 5) = n*3^(n-1) := by
  cases n with
  | zero => simp
  | succ n => simpa using fib_succ_mod_five n

/-- The mod-five row formula needs no division or cancellation of binomial entries. -/
theorem row_mod_five (T : ℕ → ℕ → ℕ)
    (hzero : ∀ n, T n 0=1) (hdiag : ∀ n, T n n=1)
    (hrec : ∀ n k, k<n → T (n+1) (k+1)=
      Nat.fib k*T n (k+1)+Nat.fib (n-k+1)*T n k) :
    ∀ n k, k≤n → (T n k : ZMod 5)=(n.choose k : ZMod 5)*3^(k*(n-k)) := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have hk0 : k=0 := by omega
    subst k
    simp [hzero]
  | succ n ih =>
    intro k hk
    rcases k with _ | k
    · simp [hzero]
    by_cases he : k+1=n+1
    · rw [he,hdiag]
      simp
    have hkn : k<n := by omega
    rw [hrec n k hkn,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,
      ih (k+1) (by omega),ih k (by omega),fib_mod_five,fib_succ_mod_five]
    by_cases hk0 : k=0
    · subst k
      simp [Nat.choose_one_right]
    have hfirst : (3 : ZMod 5)^(k-1)*3^((k+1)*(n-(k+1))) =
        -3^((k+1)*(n-k)) := by
      have hexp : k-1+(k+1)*(n-(k+1))+2=(k+1)*(n-k) := by
        have hn : n-k=n-(k+1)+1 := by omega
        rw [hn]
        nlinarith only [show k-1+1=k by omega]
      have hh := congrArg (fun e => (3 : ZMod 5)^e) hexp
      rw [pow_add,pow_add,show (3 : ZMod 5)^2 = -1 by decide] at hh
      linear_combination -hh
    have hsecond : (3 : ZMod 5)^(n-k)*3^(k*(n-k))=3^((k+1)*(n-k)) := by
      rw [← pow_add]
      congr 1
      ring
    have hc : ((k+1 : ℕ) : ZMod 5)*(n.choose (k+1) : ZMod 5) =
        ((n-k : ℕ) : ZMod 5)*(n.choose k : ZMod 5) := by
      have hh : (k+1)*n.choose (k+1)=(n-k)*n.choose k := by
        simpa only [Nat.mul_comm] using Nat.choose_succ_right_eq n k
      simpa only [Nat.cast_mul] using congrArg (fun a : ℕ => (a : ZMod 5)) hh
    rw [show n+1-(k+1)=n-k by omega,Nat.choose_succ_succ]
    push_cast at hc ⊢
    calc
      _ = (k : ZMod 5)*(n.choose (k+1) : ZMod 5)*
          (3^(k-1)*3^((k+1)*(n-(k+1)))) +
          ((n-k : ℕ)+1 : ZMod 5)*(n.choose k : ZMod 5)*
          (3^(n-k)*3^(k*(n-k))) := by ring
      _ = _ := by
        rw [hfirst,hsecond]
        linear_combination -hc * 3^((k+1)*(n-k))

end FibPowersTwo

open Polynomial Finset
namespace FibPowerTwo

private theorem fourth_root_power (x : ZMod 5) (h : x^4=1) (e : ℕ) :
    x^e = x^(e%4) := by
  conv_lhs => rw [← Nat.mod_add_div e 4]
  rw [pow_add, pow_mul, h, one_pow, mul_one]

theorem weight_at_multiple_four {n k : ℕ} (hn : 4 ∣ n) (hk : k ≤ n) :
    (3:ZMod 5)^(k*(n-k)) = 2*(-1)^(n-k)-1 := by
  rw [fourth_root_power 3 (by decide) _, fourth_root_power (-1) (by decide) _,Nat.mul_mod]
  have total : (k%4 + (n-k)%4)%4=0 := by
    rw [← Nat.add_mod,Nat.add_sub_of_le hk]
    exact Nat.mod_eq_zero_of_dvd hn
  have hk4 : k%4<4 := Nat.mod_lt _ (by decide)
  have ht4 : (n-k)%4<4 := Nat.mod_lt _ (by decide)
  interval_cases a : k%4 <;> interval_cases b : (n-k)%4 <;>
    first | decide | norm_num at total

theorem binomial_shape {n : ℕ} (hn : 4 ∣ n) (F : (ZMod 5)[X])
    (coeff : ∀ k : ℕ, F.coeff k = (n.choose k : ZMod 5) * 3^(k*(n-k))) :
    F = 2*(1-X)^n-(1+X)^n := by
  have even : Even n := by obtain ⟨m,rfl⟩ := hn; exact ⟨2*m,by omega⟩
  have neg : (1-X : (ZMod 5)[X])^n = (X + C (-1 : ZMod 5))^n := by
    rw [show (1-X : (ZMod 5)[X]) = -(X+C (-1)) by simp; ring, even.neg_pow]
  ext k
  rw [neg,coeff_sub,show (2:(ZMod 5)[X])=C (2:ZMod 5) by exact (map_ofNat C 2).symm,coeff_C_mul,
    coeff_X_add_C_pow,coeff_one_add_X_pow,coeff]
  by_cases hk : k ≤ n
  · rw [weight_at_multiple_four hn hk]
    ring
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

end FibPowerTwo

namespace FibPowersTwo
open Polynomial IntermediateField

private lemma nonsquare_two_three (z : ZMod 5) : z^2 ≠ 2 ∧ z^2 ≠ 3 := by
  revert z
  decide +kernel

/-- Every power-of-two binomial X^(2^r)-2 is irreducible over F5. -/
theorem irreducible_binomial (r : ℕ) :
    Irreducible ((X : (ZMod 5)[X])^(2^r)-C 2) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  induction r with
  | zero => simpa using irreducible_X_sub_C (2 : ZMod 5)
  | succ r ih =>
    rw [pow_succ']
    apply X_pow_mul_sub_C_irreducible ih
    intro E _ _ x hx
    apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
    intro y hy
    have hint : IsIntegral (ZMod 5) x := minpoly.ne_zero_iff.mp (by
      rw [hx]
      exact ih.ne_zero)
    let b := adjoin.powerBasis hint
    have hn := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly b
    have hmin : minpoly (ZMod 5) b.gen = X^(2^r)-C 2 := by
      simpa only [b,adjoin.powerBasis_gen,minpoly_gen] using hx
    rw [hmin,adjoin.powerBasis_dim,hx,natDegree_X_pow_sub_C] at hn
    have hcoeff : (X^(2^r)-C (2 : ZMod 5)).coeff 0 = -2 := by
      simp [coeff_X_pow,show ¬ (0=(2:ℕ)^r) by positivity]
    rw [hcoeff,show b.gen=AdjoinSimple.gen (ZMod 5) x from adjoin.powerBasis_gen hint] at hn
    have hy' := congrArg (Algebra.norm (ZMod 5)) hy
    rw [map_pow,hn] at hy'
    rcases neg_one_pow_eq_or (ZMod 5) (2^r) with hs | hs
    · rw [hs] at hy'
      norm_num at hy'
      exact (nonsquare_two_three _).2 hy'
    · rw [hs] at hy'
      norm_num at hy'
      exact (nonsquare_two_three _).1 hy'

end FibPowersTwo

namespace FibPowerTwo
open Polynomial

/-- The fractional substitution (1+X)/(1-X) preserves the degree of an irreducible binomial. -/
theorem mobius_irreducible (n : ℕ) (hn : 0<n) (F : (ZMod 5)[X])
    (hf : F.Monic) (hd : F.natDegree = n)
    (shape : F = 2*(1-X)^n-(1+X)^n)
    (binomial : Irreducible ((X:(ZMod 5)[X])^n-C 2)) : Irreducible F := by
  classical
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have nu : ¬ IsUnit F := by
    intro hu
    have e := natDegree_eq_zero_of_isUnit hu
    omega
  obtain ⟨g,hg,hgf⟩ := WfDvdMonoid.exists_irreducible_factor nu hf.ne_zero
  let _ : Fact (Irreducible g) := ⟨hg⟩
  let L := AdjoinRoot g
  let _ := (AdjoinRoot.powerBasis hg.ne_zero).finite
  let z : L := AdjoinRoot.root g
  have e : aeval z F=0 := aeval_eq_zero_of_dvd_aeval_eq_zero hgf (AdjoinRoot.eval₂_root g)
  rw [shape] at e
  have eqz : 2*(1-z)^n = (1+z)^n := by
    apply sub_eq_zero.mp
    simpa only [map_sub,map_add,map_mul,map_pow,map_ofNat,map_one,aeval_X] using e
  have two : (2:L)≠0 := fun h =>
    (by decide : (2:ZMod 5) ≠ 0) ((algebraMap (ZMod 5) L).injective (by simpa only [map_ofNat,map_zero] using h))
  have hnon : 1-z≠0 := by
    intro zero
    have he : z = 1 := (sub_eq_zero.mp zero).symm
    rw [he,sub_self,zero_pow hn.ne',mul_zero,one_add_one_eq_two] at eqz
    exact pow_ne_zero n two eqz.symm
  let y := (1+z)/(1-z)
  have ypow : y^n = 2 := by
    change ((1+z)/(1-z))^n=2
    rw [div_pow, div_eq_iff (pow_ne_zero n hnon)]
    exact eqz.symm
  have hy : aeval y ((X:(ZMod 5)[X])^n-C 2)=0 := by simp only [map_sub,map_pow,aeval_X,ypow,map_ofNat,sub_self]
  have bm : ((X:(ZMod 5)[X])^n-C 2).Monic := monic_X_pow_sub_C _ hn.ne'
  have bd : ((X:(ZMod 5)[X])^n-C 2).natDegree=n := natDegree_X_pow_sub_C
  have d := minpoly.natDegree_le (A:=ZMod 5) y
  rw [← minpoly.eq_of_irreducible_of_monic binomial hy bm,bd,
    (AdjoinRoot.powerBasis hg.ne_zero).finrank,AdjoinRoot.powerBasis_dim] at d
  exact (associated_of_dvd_of_natDegree_le hgf hf.ne_zero (hd ▸ d)).irreducible hg

end FibPowerTwo

namespace FibPowerTwo
open Finset Polynomial OMA.S_oeis_a010048

private theorem integer_row_coeff (n k : ℕ) : 
    (∑ i ∈ range (n+1), C (fibonomial n i : ℤ)*X^i).coeff k =
      if k≤n then (fibonomial n k : ℤ) else 0 := by
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hk : k≤n
  · rw [if_pos hk,Finset.sum_eq_single k]
    · simp
    · intro b _ hb; rw [if_neg hb.symm]
    · intro hn; exact absurd (mem_range.mpr (by omega)) hn
  · rw [if_neg hk]
    refine sum_eq_zero fun b hb => ?_
    have hh := mem_range.mp hb
    rw [if_neg (by omega)]

theorem irreducible_row_of_congruence (r : ℕ) (hn : 4 ∣ 2^r)
    (congruent : ∀ k ≤ 2^r, (fibonomial (2^r) k : ZMod 5) =
      ((2^r).choose k : ZMod 5)*3^(k*(2^r-k))) :
    Irreducible (fibPoly (2^r)) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let n : ℕ := 2^r
  let Z : ℤ[X] := ∑ i ∈ range (n+1), C (fibonomial n i : ℤ)*X^i
  let F := Z.map (Int.castRingHom (ZMod 5))
  have hc (k : ℕ) : Z.coeff k = if k≤n then (fibonomial n k : ℤ) else 0 :=
    integer_row_coeff n k
  have top : Z.coeff n=1 := by rw [hc,if_pos le_rfl,FibReciprocal.fibonomial_self]; rfl
  have hd : Z.natDegree=n := by
    apply le_antisymm
    · exact natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by rw [hc,if_neg (by omega)]
    · exact le_natDegree_of_ne_zero (top ▸ one_ne_zero)
  have hm : Z.Monic := by rw [Monic,leadingCoeff,hd,top]
  have heq (k : ℕ) : F.coeff k = (n.choose k : ZMod 5)*3^(k*(n-k)) := by
    change (Z.map _).coeff k = _
    rw [coeff_map,hc]
    by_cases hk : k≤n
    · rw [if_pos hk]; simpa using congruent k hk
    · rw [if_neg hk,Nat.choose_eq_zero_of_lt (by omega)]; simp
  have hi := mobius_irreducible n (by dsimp [n]; positivity) F (hm.map _) ((hm.natDegree_map _).trans hd)
    (binomial_shape hn F heq) (FibPowersTwo.irreducible_binomial r)
  have ih := Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 5)) Z hm hi
  have hq := (hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp ih
  have hmap : Z.map (Int.castRingHom ℚ) = fibPoly n := by
    simp [Z, fibPoly, Polynomial.map_sum]
  exact hmap ▸ hq

end FibPowerTwo

namespace FibPowerTwo
open OMA.S_oeis_a010048 Polynomial Finset

/-- Every positive power-of-two degree (and the linear row) of the positive
Fibonomial triangle gives an irreducible polynomial over the rationals. -/
theorem fibPoly_pow_two_irreducible (r : ℕ) : Irreducible (fibPoly (2^r)) := by
  cases r with
  | zero =>
    have h : fibPoly 1 = (X : ℚ[X])-C (-1) := by
      norm_num [fibPoly, fibonomial, sum_range_succ, prod_range_succ]
      ring
    simpa only [pow_zero,h] using irreducible_X_sub_C (-1 : ℚ)
  | succ r =>
    cases r with
    | zero =>
      have h : fibPoly 2 = cyclotomic 3 ℚ := by
        rw [cyclotomic_three]
        norm_num [fibPoly, fibonomial, sum_range_succ, prod_range_succ]
        ring
      change Irreducible (fibPoly 2)
      rw [h]
      exact cyclotomic.irreducible_rat (by decide)
    | succ r =>
      apply irreducible_row_of_congruence
      · exact ⟨2^r, by rw [pow_succ,pow_succ]; ring⟩
      · exact FibPowersTwo.row_mod_five fibonomial FibRows.zero FibRows.diag FibRows.pascal _

end FibPowerTwo

namespace OMA.R_oeis_a010048_R2_H3_R1
open Finset Polynomial OMA.S_oeis_a010048

/-- Irreducibility of the explicitly computable half-degree Dickson polynomial. -/
def H1 : Prop := ∀ m : ℕ, 10 < m → (∀ r : ℕ, 2*m≠2^r) →
  let Q : ℚ[X] := C (fibonomial (2*m) m : ℚ) +
    ∑ i ∈ range m, C (fibonomial (2*m) (m+i+1) : ℚ)*dickson 1 (1 : ℚ) (i+1)
  Irreducible Q

/-- The quadratic lift over the half-degree polynomial's root field does not split. -/
def H2 : Prop := ∀ m : ℕ, 10 < m → (∀ r : ℕ, 2*m≠2^r) →
  let Q : ℚ[X] := C (fibonomial (2*m) m : ℚ) +
    ∑ i ∈ range m, C (fibonomial (2*m) (m+i+1) : ℚ)*dickson 1 (1 : ℚ) (i+1)
  ¬IsSquare ((AdjoinRoot.root Q)^2-4)

theorem canonical_criterion (m : ℕ) (hm : 0 < m) :
    let Q : ℚ[X] := C (fibonomial (2*m) m : ℚ) +
      ∑ i ∈ range m, C (fibonomial (2*m) (m+i+1) : ℚ)*dickson 1 (1 : ℚ) (i+1)
    Irreducible (fibPoly (2*m)) ↔ Irreducible Q ∧ ¬IsSquare ((AdjoinRoot.root Q)^2-4) := by
  obtain ⟨Q, hQ, mon, deg, _, hzero, hev⟩ := FibReciprocal.canonical_half_exists m
  dsimp only
  rw [← hQ]
  apply FibReciprocal.reciprocal_criterion (FibReciprocal.fibPoly_monic _) mon
  · rw [FibReciprocal.fibPoly_natDegree,deg]
  · omega
  · simpa only [Polynomial.coeff_zero_eq_eval_zero] using hzero.trans_ne one_ne_zero
  · intro E _ _ z hz
    rw [deg]
    exact hev E z hz

theorem residual_exact :
    OMA.R_oeis_a010048_R2.H3 ↔ H1 ∧ H2 := by
  constructor
  · intro all
    have pair (m : ℕ) (hm : 10 < m) := (canonical_criterion m (by omega)).mp
      (all (2*m) ⟨m,by omega⟩ (by omega))
    exact ⟨fun m hm _ => (pair m hm).1,fun m hm _ => (pair m hm).2⟩
  · rintro ⟨h1,h2⟩ n ⟨m,hm⟩ hn
    have en : n=2*m := by omega
    rw [en]
    by_cases ispow : ∃ r : ℕ, 2*m=2^r
    · obtain ⟨r,e⟩ := ispow
      rw [e]
      exact FibPowerTwo.fibPoly_pow_two_irreducible r
    · have other : ∀ r : ℕ, 2*m≠2^r := fun r e => ispow ⟨r,e⟩
      exact (canonical_criterion m (by omega)).mpr ⟨h1 m (by omega) other,h2 m (by omega) other⟩

theorem main : H1 → H2 → OMA.R_oeis_a010048_R2.H3 :=
  fun h₁ h₂ => residual_exact.mpr ⟨h₁,h₂⟩

end OMA.R_oeis_a010048_R2_H3_R1
