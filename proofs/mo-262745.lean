import OMAStatements.S_mo_262745

namespace Mathoverflow262745

/-- Polynomial multiplication law in `n` affine coordinates over `ZMod p`. -/
abbrev MulPolynomial (p n : ℕ) :=
  Fin n → MvPolynomial (Fin n ⊕ Fin n) (ZMod p)

/-- Polynomial inversion law in `n` affine coordinates over `ZMod p`. -/
abbrev InvPolynomial (p n : ℕ) :=
  Fin n → MvPolynomial (Fin n) (ZMod p)

/-- Evaluation of a polynomial multiplication law over a commutative ring `K`. -/
def evalMul {p n : ℕ} {K : Type} [CommRing K] (coeff : ZMod p →+* K)
    (m : MulPolynomial p n) (x y : Fin n → K) : Fin n → K :=
  fun i => MvPolynomial.eval₂ coeff (Sum.elim x y) (m i)

/-- Evaluation of a polynomial inversion law over a commutative ring `K`. -/
def evalInv {p n : ℕ} {K : Type} [CommRing K] (coeff : ZMod p →+* K)
    (inv : InvPolynomial p n) (x : Fin n → K) : Fin n → K :=
  fun i => MvPolynomial.eval₂ coeff x (inv i)

/-- Iterated right multiplication `x ^ k` with respect to `identity` and `mul`. -/
def productPower {A : Type} (identity : A) (mul : A → A → A) (x : A) : ℕ → A
  | 0 => identity
  | k + 1 => mul (productPower identity mul x k) x

/-- An `n`-dimensional unipotent polynomial group law over `ZMod p`, tested on
`AlgebraicClosure (ZMod p)` with common `p`-power exponent. -/
def IsUnipotentGroupLaw {p n : ℕ} [Fact p.Prime]
    (m : MulPolynomial p n) (inv : InvPolynomial p n) : Prop :=
  let coeff := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  let mul := evalMul coeff m
  let inverse := evalInv coeff inv
  (∀ x y z, mul (mul x y) z = mul x (mul y z)) ∧
  (∀ x, mul 0 x = x ∧ mul x 0 = x ∧
    mul (inverse x) x = 0 ∧ mul x (inverse x) = 0) ∧
  ∃ k : ℕ, ∀ x, productPower 0 mul x (p ^ k) = 0

/-! ### Section 0: Preliminaries over the algebraic closure of `ZMod 2` -/

open scoped Polynomial
open MvPolynomial (C C_injective IsHomogeneous X X_pow_eq_monomial aeval aeval_C aeval_X
  aeval_monomial algebraMap_eq coeff coeff_C_mul coeff_add coeff_map coeff_monomial coeff_smul
  coeff_sum coeff_zero eval eval_C eval_X eval_map eval_sub eval₂ eval₂Hom eval₂_C eval₂_X
  eval₂_add eval₂_comp_left eval₂_monomial eval₂_mul eval₂_one eval₂_pow eval₂_rename eval₂_sub
  eval₂_sum eval₂_zero hom_eval₂ homogeneousComponent isHomogeneous_C isHomogeneous_X
  mem_support_iff mem_vanishingIdeal_iff mem_vanishingIdeal_singleton_iff monomial monomial_mul
  monomial_zero notMem_support_iff pderiv pderiv_X rename rename_X rename_rename totalDegree
  totalDegree_C totalDegree_eq_zero_iff_eq_C totalDegree_mul vanishingIdeal zeroLocus)
open Polynomial (C_mul C_mul_X_pow_eq_monomial C_pow IsRoot X_ne_zero X_sub_C_ne_zero add_comp
  coeff_X_pow coeff_zero_eq_eval_zero degree_C_le degree_eq_natDegree
  degree_sub_eq_left_of_degree_lt dvd_iff_isRoot eq_C_of_natDegree_eq_zero eval_add eval_comp
  eval_finsetSum eval_mul eval_one eval_zero eval₂RingHom eval₂_at_zero eval₂_comp eval₂_eq_sum
  finsetSum_coeff leadingCoeff leadingCoeff_ne_zero map_monomial mem_roots monomial_comp
  natDegree natDegree_X_sub_C natDegree_add_le natDegree_mul sum_def)
open Finset (add_sum_erase card_insert_of_notMem eq_empty_of_forall_notMem filter_subset le_sup
  mem_attach mem_erase mem_filter mem_image mem_insert mem_insert_of_mem mem_insert_self
  mem_range mem_singleton mem_univ mul_sum nonempty_iff_ne_empty prod_eq_zero prod_eq_zero_iff
  range sum_add_distrib sum_comm sum_congr sum_eq_single sum_eq_zero sum_image sum_insert sum_mul
  sum_subset univ)
open Finsupp (mapDomain prod_fintype single single_apply single_eq_of_ne single_eq_same
  sum_fintype weight_apply)
open Matrix (cons_val_one cons_val_two cons_val_zero mulVec mul_apply one_apply)
open Sum (elim inl inr)
open Ideal (mem_span_singleton span_singleton_prime subset_span)
open Nat (pow_right_injective prime_two)
open Fin (castSucc elim0 init last lastCases prod_univ_two snoc snoc_castSucc snoc_last
  sum_univ_two)
open Function (Injective Surjective)

private abbrev F2 : Type := ZMod 2
private abbrev MvPoly (σ R : Type) [CommSemiring R] : Type := MvPolynomial σ R

section FieldPrelim

/-- The algebraically closed ground field of characteristic `2`. -/
private abbrev K2 : Type := AlgebraicClosure F2

/-- The canonical embedding `ZMod 2 →+* K2`. -/
private noncomputable abbrev ι : F2 →+* K2 := have : Fact (Nat.Prime 2) := ⟨prime_two⟩
  algebraMap F2 K2

private lemma charP_K2 : CharP K2 2 := by
  have : Fact (Nat.Prime 2) := ⟨prime_two⟩
  exact charP_of_injective_algebraMap (algebraMap F2 K2).injective 2

private lemma infinite_K2 : Infinite K2 := by
  have : Fact (Nat.Prime 2) := ⟨prime_two⟩; exact IsAlgClosed.instInfinite

private lemma zmod2_eq_zero_or_one (c : F2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_add_self (c : F2) : c + c = 0 := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl <;> rfl

private lemma zmod2_pow_two_pow (c : F2) (i : ℕ) : c ^ (2 ^ i) = c := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl
  · exact zero_pow (Nat.pos_of_ne_zero (by positivity)).ne'
  · exact one_pow _

private lemma k2_add_self (a : K2) : a + a = 0 := by
  have : CharP K2 2 := charP_K2; exact CharTwo.add_self_eq_zero a

private lemma k2_neg_eq (a : K2) : -a = a := by
  have : CharP K2 2 := charP_K2; exact CharTwo.neg_eq a

private lemma k2_sub_eq_add (a b : K2) : a - b = a + b := by
  have : CharP K2 2 := charP_K2; exact CharTwo.sub_eq_add a b

private lemma k2_eq_of_add_eq_zero {a b : K2} (h : a + b = 0) : a = b := by
  calc a = a + (b + b) := by rw [k2_add_self, add_zero]
    _ = (a + b) + b := (add_assoc a b b).symm
    _ = b := by rw [h, zero_add]

private lemma k2_add_pow_two_pow (a b : K2) (i : ℕ) :
    (a + b) ^ (2 ^ i) = a ^ (2 ^ i) + b ^ (2 ^ i) := by
  have : Fact (Nat.Prime 2) := ⟨prime_two⟩; have : CharP K2 2 := charP_K2
  exact add_pow_char_pow a b 2 i

private lemma charP_mvPoly_zmod2 (σ : Type) : CharP (MvPoly σ F2) 2 :=
  charP_of_injective_algebraMap (C_injective σ F2) 2

private lemma mvPoly_zmod2_add_self {σ : Type} (p : MvPoly σ F2) : p + p = 0 := by
  have : CharP (MvPoly σ F2) 2 := charP_mvPoly_zmod2 σ; exact CharTwo.add_self_eq_zero p

private lemma mvPoly_zmod2_add_pow_two_pow {σ : Type} (p q : MvPoly σ F2) (i : ℕ) :
    (p + q) ^ (2 ^ i) = p ^ (2 ^ i) + q ^ (2 ^ i) := by
  have : Fact (Nat.Prime 2) := ⟨prime_two⟩; have : CharP (MvPoly σ F2) 2 := charP_mvPoly_zmod2 σ
  exact add_pow_char_pow p q 2 i

private lemma poly_zmod2_add_self (p : F2[X]) : p + p = 0 := by
  have : CharP (F2[X]) 2 := Polynomial.charP; exact CharTwo.add_self_eq_zero p

private lemma poly_zmod2_add_pow_two_pow (p q : F2[X]) (i : ℕ) :
    (p + q) ^ (2 ^ i) = p ^ (2 ^ i) + q ^ (2 ^ i) := by
  have : Fact (Nat.Prime 2) := ⟨prime_two⟩; have : CharP (F2[X]) 2 := Polynomial.charP
  exact add_pow_char_pow p q 2 i

/-- Predicate characterizing the prime subfield `{0, 1} ⊆ K2`. -/
private def IsF2 (a : K2) : Prop := a ^ 2 = a

private lemma isF2_iff (a : K2) : IsF2 a ↔ a = 0 ∨ a = 1 := by
  unfold IsF2
  constructor
  · intro h; have hmul : a * (a - 1) = 0 := by rw [mul_sub, mul_one, ← sq, h, sub_self]
    rcases mul_eq_zero.mp hmul with rfl | h1
    · exact Or.inl rfl
    · exact Or.inr (sub_eq_zero.mp h1)
  · rintro (rfl | rfl) <;> simp

private lemma isF2_iota (c : F2) : IsF2 (ι c) := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp [IsF2]

/-- Retraction from `{a : K2 | IsF2 a}` to `ZMod 2`. -/
private noncomputable def toF2 (a : K2) : F2 := by
  classical
  exact if a = 0 then 0 else 1

private lemma iota_toF2 {a : K2} (ha : IsF2 a) : ι (toF2 a) = a := by
  classical
  unfold toF2
  rcases (isF2_iff a).mp ha with rfl | rfl <;> simp

private lemma toF2_iota (c : F2) : toF2 (ι c) = c := by
  have : Fact (Nat.Prime 2) := ⟨prime_two⟩; exact ι.injective (iota_toF2 (isF2_iota c))

private lemma eval₂_iota_comp {σ : Type} (q : MvPoly σ F2) (x : σ → F2) :
    eval₂ ι (fun s => ι (x s)) q = ι (eval x q) := by
  exact (eval₂_comp_left ι (RingHom.id F2) x q).symm

private lemma eval₂_iota_aeval {σ τ : Type} (f : σ → MvPoly τ F2) (q : MvPoly σ F2) (x : τ → K2) :
    eval₂ ι x (aeval f q) = eval₂ ι (fun s => eval₂ ι x (f s)) q := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [algebraMap_eq]
  | add a b ha hb => simp [-MvPolynomial.aeval_eq_bind₁, eval₂_add, ha, hb]
  | mul_X a s ha => simp [-MvPolynomial.aeval_eq_bind₁, eval₂_mul, ha]

private lemma poly_eval₂_iota_aeval {σ : Type} (f : σ → F2[X]) (q : MvPoly σ F2) (t : K2) :
    Polynomial.eval₂ ι t (aeval f q) = eval₂ ι (fun s => Polynomial.eval₂ ι t (f s)) q := by
  induction q using MvPolynomial.induction_on with
  | C c => simp
  | add a b ha hb => simp [Polynomial.eval₂_add, eval₂_add, ha, hb]
  | mul_X a s ha => simp [Polynomial.eval₂_mul, eval₂_mul, ha]

private lemma eval₂_iota_poly_aeval {σ : Type} (q : MvPoly σ F2) (p : F2[X]) (x : σ → K2) :
    eval₂ ι x (Polynomial.aeval q p) = Polynomial.eval₂ ι (eval₂ ι x q) p := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => simp [eval₂_add, Polynomial.eval₂_add, ha, hb]
  | monomial i c => simp [Polynomial.aeval_monomial, algebraMap_eq,
      eval₂_mul, eval₂_pow]

private lemma isF2_eval₂ {σ : Type} (q : MvPoly σ F2) {x : σ → K2}
    (hx : ∀ s, IsF2 (x s)) : IsF2 (eval₂ ι x q) := by
  have h1 : x = fun s => ι (toF2 (x s)) := funext fun s => (iota_toF2 (hx s)).symm
  rw [h1, eval₂_iota_comp]; exact isF2_iota _

private lemma eval₂_frob {σ : Type} (q : MvPoly σ F2) (x : σ → K2) :
    eval₂ ι (fun s => (x s) ^ 2) q = (eval₂ ι x q) ^ 2 := by
  have : Fact (Nat.Prime 2) := ⟨prime_two⟩; have : CharP K2 2 := charP_K2
  have hcomp : (frobenius K2 2).comp ι = ι := by
    ext c; rw [RingHom.comp_apply, frobenius_def]; exact isF2_iota c
  have h := hom_eval₂ q ι (frobenius K2 2) x
  simpa [hcomp, frobenius_def, Function.comp_def] using h.symm

private lemma k2_sq_surjective (b : K2) : ∃ a : K2, a ^ 2 = b := by
  have : Fact (Nat.Prime 2) := ⟨prime_two⟩; let p : K2[X] := Polynomial.X ^ 2 - Polynomial.C b
  have hdeg : p.degree = 2 := Polynomial.degree_X_pow_sub_C (by norm_num) b
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root p (by rw [hdeg]; norm_num)
  refine ⟨a, sub_eq_zero.mp ?_⟩
  simpa [p, IsRoot] using ha

private lemma mvPoly_k2_eq_zero {σ : Type} (p : MvPoly σ K2)
    (h : ∀ x : σ → K2, eval x p = 0) : p = 0 := by
  have : Infinite K2 := infinite_K2; exact MvPolynomial.funext fun x => by simpa using h x

private lemma mvPoly_zmod2_eq_of_eval₂ {σ : Type} {p q : MvPoly σ F2}
    (h : ∀ x : σ → K2, eval₂ ι x p = eval₂ ι x q) :
    p = q := by
  have : Fact (Nat.Prime 2) := ⟨prime_two⟩; have : Infinite K2 := infinite_K2
  apply MvPolynomial.map_injective ι ι.injective
  exact MvPolynomial.funext fun x => by simpa [eval_map] using h x

private lemma mvPoly_zmod2_eq_zero_of_eval₂ {σ : Type} {p : MvPoly σ F2}
    (h : ∀ x : σ → K2, eval₂ ι x p = 0) : p = 0 :=
  mvPoly_zmod2_eq_of_eval₂ fun x => by simp [h x]

private lemma mvPoly_k2_mem_zmod2 {σ : Type} (p : MvPoly σ K2)
    (h : ∀ x : σ → K2, eval (fun s => (x s) ^ 2) p = (eval x p) ^ 2) :
    ∃ p₀ : MvPoly σ F2, MvPolynomial.map ι p₀ = p := by
  have : Fact (Nat.Prime 2) := ⟨prime_two⟩; have : CharP K2 2 := charP_K2
  have hmap : MvPolynomial.map (frobenius K2 2) p = p := by
    apply sub_eq_zero.mp; apply mvPoly_k2_eq_zero
    intro y; have hx : ∀ s, ∃ a : K2, a ^ 2 = y s := fun s => k2_sq_surjective (y s)
    choose x hx using hx
    have hy : y = fun s => (x s) ^ 2 := funext fun s => (hx s).symm
    rw [eval_sub, sub_eq_zero, hy]; rw [eval_map]
    have hf : eval₂ (frobenius K2 2) (fun s => x s ^ 2) p = (eval x p) ^ 2 :=
      (eval₂_comp_left (frobenius K2 2) (RingHom.id K2) x p).symm
    exact hf.trans (h x).symm
  classical
  refine ⟨∑ μ ∈ p.support, monomial μ (toF2 (coeff μ p)), ?_⟩
  ext μ
  rw [coeff_map, coeff_sum]; simp only [coeff_monomial]
  by_cases hμ : μ ∈ p.support
  · rw [sum_eq_single μ (fun ν _ hν => if_neg hν) (fun hn => (hn hμ).elim), if_pos rfl]
    apply iota_toF2; have hc := congr_arg (coeff μ) hmap
    simpa [coeff_map, frobenius_def, IsF2] using hc
  · rw [sum_eq_zero fun ν hν => if_neg (fun heq : ν = μ => hμ (heq ▸ hν))]
    have hc : coeff μ p = 0 := notMem_support_iff.mp hμ; simp [hc]

private lemma poly_k2_eq_zero (p : K2[X]) (h : ∀ a : K2, p.eval a = 0) : p = 0 := by
  have : Infinite K2 := infinite_K2
  have hcard : ∀ n : ℕ, p = 0 ∨ p.roots.card ≤ p.natDegree := fun _ => Or.inr p.card_roots'
  by_contra hp; obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq K2 (p.natDegree + 1)
  have hsub : s.val ⊆ p.roots := by
    rw [Multiset.subset_iff]
    intro a ha; exact (mem_roots hp).mpr (h a)
  have hle : s.card ≤ p.natDegree :=
    (Multiset.card_le_card (Multiset.le_iff_subset s.nodup |>.mpr hsub)).trans p.card_roots'
  omega

private lemma eval_zero_of_eval₂_zero {σ : Type} {p : MvPoly σ F2}
    (h : eval₂ ι 0 p = 0) : eval 0 p = 0 := by
  have : Fact (Nat.Prime 2) := ⟨prime_two⟩
  apply ι.injective
  have h0 : (0 : σ → K2) = fun s => ι ((0 : σ → F2) s) := by ext; simp
  rw [map_zero, ← h, h0, eval₂_iota_comp]

private lemma eval₂_zero_of_eval_zero {σ : Type} {p : MvPoly σ F2}
    (h : eval 0 p = 0) : eval₂ ι 0 p = 0 := by
  have h0 : (0 : σ → K2) = fun s => ι ((0 : σ → F2) s) := by ext; simp
  rw [h0, eval₂_iota_comp, h, map_zero]

private lemma totalDegree_pos_of_eval_zero {σ : Type} {p : MvPoly σ F2}
    (hp : p ≠ 0) (h0 : eval 0 p = 0) : 0 < p.totalDegree := by
  by_contra hle; have htd : p.totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C.mp htd] at h0 hp
  simp only [eval_C] at h0; exact hp (by simp [h0])

private lemma totalDegree_mul_zmod2 {σ F : Type} [Field F] {p q : MvPoly σ F}
    (hp : p ≠ 0) (hq : q ≠ 0) : (p * q).totalDegree = p.totalDegree + q.totalDegree := by
  apply le_antisymm (totalDegree_mul p q)
  set dp := p.totalDegree; set dq := q.totalDegree; have hph : homogeneousComponent dp p ≠ 0 := by
    intro h0
    obtain ⟨μ, hμ, hdeg⟩ := p.support.exists_mem_eq_sup (MvPolynomial.support_nonempty.mpr hp)
      fun s => s.sum fun _ e => e
    have hc := congr_arg (coeff μ) h0; rw [MvPolynomial.coeff_homogeneousComponent] at hc
    have hμd : Finsupp.degree μ = dp := hdeg.symm
    rw [if_pos hμd] at hc; exact mem_support_iff.mp hμ (by simpa using hc)
  have hqh : homogeneousComponent dq q ≠ 0 := by
    intro h0
    obtain ⟨μ, hμ, hdeg⟩ := q.support.exists_mem_eq_sup (MvPolynomial.support_nonempty.mpr hq)
      fun s => s.sum fun _ e => e
    have hc := congr_arg (coeff μ) h0; rw [MvPolynomial.coeff_homogeneousComponent] at hc
    have hμd : Finsupp.degree μ = dq := hdeg.symm
    rw [if_pos hμd] at hc; exact mem_support_iff.mp hμ (by simpa using hc)
  have hprod : homogeneousComponent dp p * homogeneousComponent dq q ≠ 0 := mul_ne_zero hph hqh
  have hph_hom : (homogeneousComponent dp p).IsHomogeneous dp :=
    MvPolynomial.homogeneousComponent_isHomogeneous dp p
  have hqh_hom : (homogeneousComponent dq q).IsHomogeneous dq :=
    MvPolynomial.homogeneousComponent_isHomogeneous dq q
  have hcomp : homogeneousComponent (dp + dq) (p * q) =
      homogeneousComponent dp p * homogeneousComponent dq q := by
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent p,
      ← MvPolynomial.sum_homogeneousComponent q, sum_mul]
    simp_rw [mul_sum, map_sum]
    rw [sum_eq_single dp]
    · rw [sum_eq_single dq]
      · rw [MvPolynomial.homogeneousComponent_of_mem (hph_hom.mul hqh_hom), if_pos rfl]
      · intro j hj _
        have hjlt : j < dq := by rw [mem_range] at hj; omega
        rw [MvPolynomial.homogeneousComponent_of_mem
          (hph_hom.mul (MvPolynomial.homogeneousComponent_isHomogeneous j q)), if_neg (by omega)]
      · intro hn; exact (hn (mem_range.mpr (Nat.lt_succ_self dq))).elim
    · intro i hi _
      have hilt : i < dp := by rw [mem_range] at hi; omega
      refine sum_eq_zero fun j hj => ?_
      have hjle : j ≤ dq := by rw [mem_range] at hj; omega
      rw [MvPolynomial.homogeneousComponent_of_mem
        ((MvPolynomial.homogeneousComponent_isHomogeneous i p).mul
          (MvPolynomial.homogeneousComponent_isHomogeneous j q)), if_neg (by omega)]
    · intro hn; exact (hn (mem_range.mpr (Nat.lt_succ_self dp))).elim
  rw [← hcomp] at hprod; obtain ⟨μ, hμ⟩ := MvPolynomial.support_nonempty.mpr hprod
  rw [mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at hμ
  split_ifs at hμ with hd
  · have hμ' : μ ∈ (p * q).support := mem_support_iff.mpr hμ
    have hle : Finsupp.degree μ ≤ (p * q).totalDegree := MvPolynomial.le_totalDegree hμ'; omega
  · exact (hμ rfl).elim

private lemma totalDegree_pow_zmod2 {σ : Type} {p : MvPoly σ F2} (hp : p ≠ 0) :
    ∀ m : ℕ, (p ^ m).totalDegree = m * p.totalDegree
  | 0 => by simp
  | m + 1 => by
    have : Fact (Nat.Prime 2) := ⟨prime_two⟩
    rw [pow_succ, totalDegree_mul_zmod2 (pow_ne_zero m hp) hp, totalDegree_pow_zmod2 hp m]; ring

/-! ### Section 1: `ZMod 2`-additive polynomials and cohomology of the additive group -/

/-- Underlying univariate `2`-power polynomial `∑ c_i T^(2^i)` associated to `P ∈ (ZMod 2)[X]`. -/
private noncomputable def toAddPoly (P : F2[X]) : F2[X] :=
  P.sum fun i c => Polynomial.monomial (2 ^ i) c

/-- Action of `P ∈ (ZMod 2)[X]` on `K2` via the Frobenius polynomial `∑ c_i a^(2^i)`. -/
private noncomputable def evalAdd (P : F2[X]) (a : K2) : K2 := Polynomial.eval₂ ι a (toAddPoly P)

/-- Composition of the additive polynomial `toAddPoly P` with `q : MvPolynomial σ (ZMod 2)`. -/
private noncomputable def compAdd {σ : Type} (P : F2[X]) (q : MvPoly σ F2) : MvPoly σ F2 :=
  Polynomial.aeval q (toAddPoly P)

private lemma toAddPoly_zero : toAddPoly 0 = 0 := by simp [toAddPoly]

private lemma toAddPoly_one : toAddPoly 1 = Polynomial.X := by
  simp [toAddPoly, ← Polynomial.C_1, ← Polynomial.monomial_zero_left, Polynomial.X]

private lemma toAddPoly_monomial (i : ℕ) (c : F2) :
    toAddPoly (Polynomial.monomial i c) = Polynomial.monomial (2 ^ i) c := by
  simp [toAddPoly]

private lemma toAddPoly_X_pow (i : ℕ) : toAddPoly (Polynomial.X ^ i) = Polynomial.X ^ (2 ^ i) := by
  rw [← Polynomial.monomial_one_right_eq_X_pow, toAddPoly_monomial,
    Polynomial.monomial_one_right_eq_X_pow]

private lemma toAddPoly_add (P Q : F2[X]) : toAddPoly (P + Q) = toAddPoly P + toAddPoly Q := by
  unfold toAddPoly
  exact Polynomial.sum_add_index P Q _ (fun _ => by simp) (fun _ _ _ => map_add _ _ _)

private lemma toAddPoly_eval_zero (P : F2[X]) : (toAddPoly P).eval 0 = 0 := by
  rw [toAddPoly, sum_def, eval_finsetSum]
  simp only [Polynomial.eval_monomial]; refine sum_eq_zero fun i _ => ?_
  rw [zero_pow (by positivity), mul_zero]

private lemma toAddPoly_comp_add (P u v : F2[X]) :
    (toAddPoly P).comp (u + v) = (toAddPoly P).comp u + (toAddPoly P).comp v := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [toAddPoly_add, add_comp, hp, hq]; abel
  | monomial i c =>
    simp only [toAddPoly_monomial, monomial_comp, poly_zmod2_add_pow_two_pow, mul_add]

private lemma toAddPoly_mul (P Q : F2[X]) :
    toAddPoly (P * Q) = (toAddPoly P).comp (toAddPoly Q) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [add_mul, toAddPoly_add, hp, hq, add_comp]
  | monomial i c =>
    induction Q using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [mul_add, toAddPoly_add, hp, hq, toAddPoly_comp_add]
    | monomial j d =>
      rw [Polynomial.monomial_mul_monomial, toAddPoly_monomial, toAddPoly_monomial,
        toAddPoly_monomial, monomial_comp]
      simp only [← C_mul_X_pow_eq_monomial, mul_pow, ← map_pow, zmod2_pow_two_pow,
        ← pow_mul, ← pow_add, add_comm i j, ← mul_assoc, ← map_mul]

private lemma toAddPoly_coeff_two_pow (P : F2[X]) (i : ℕ) :
    (toAddPoly P).coeff (2 ^ i) = P.coeff i := by
  unfold toAddPoly
  rw [sum_def, finsetSum_coeff]; simp only [Polynomial.coeff_monomial]
  by_cases hi : i ∈ P.support
  · rw [sum_eq_single i _ (fun hn => (hn hi).elim), if_pos rfl]
    intro j _ hji; exact if_neg fun h => hji (pow_right_injective (a := 2) (by norm_num) h)
  · rw [sum_eq_zero, Polynomial.notMem_support_iff.mp hi]
    intro j hj; refine if_neg fun h => ?_
    have hji : j = i := pow_right_injective (a := 2) (by norm_num) h; exact hi (hji ▸ hj)

private lemma toAddPoly_ne_zero {P : F2[X]} (hP : P ≠ 0) : toAddPoly P ≠ 0 := by
  intro h0; have hc := toAddPoly_coeff_two_pow P P.natDegree
  rw [h0, Polynomial.coeff_zero] at hc; exact leadingCoeff_ne_zero.mpr hP hc.symm

private lemma toAddPoly_natDegree {P : F2[X]} (hP : P ≠ 0) :
    (toAddPoly P).natDegree = 2 ^ P.natDegree := by
  apply le_antisymm
  · unfold toAddPoly
    rw [sum_def]; refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    refine (Polynomial.natDegree_monomial_le (P.coeff i)).trans ?_
    exact Nat.pow_le_pow_right (by norm_num) (Polynomial.le_natDegree_of_mem_supp i hi)
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [toAddPoly_coeff_two_pow]; exact leadingCoeff_ne_zero.mpr hP

private lemma evalAdd_zero_left (a : K2) : evalAdd 0 a = 0 := by simp [evalAdd, toAddPoly_zero]

private lemma evalAdd_one_left (a : K2) : evalAdd 1 a = a := by simp [evalAdd, toAddPoly_one]

private lemma evalAdd_X_pow (s : ℕ) (a : K2) : evalAdd (Polynomial.X ^ s) a = a ^ (2 ^ s) := by
  simp [evalAdd, toAddPoly_X_pow]

private lemma evalAdd_zero_right (P : F2[X]) : evalAdd P 0 = 0 := by
  rw [evalAdd, eval₂_at_zero, coeff_zero_eq_eval_zero, toAddPoly_eval_zero, map_zero]

private lemma evalAdd_add_left (P Q : F2[X]) (a : K2) :
    evalAdd (P + Q) a = evalAdd P a + evalAdd Q a := by
  simp [evalAdd, toAddPoly_add, Polynomial.eval₂_add]

private lemma evalAdd_add_right (P : F2[X]) (a b : K2) :
    evalAdd P (a + b) = evalAdd P a + evalAdd P b := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [evalAdd_add_left, hp, hq]; abel
  | monomial i c =>
    simp only [evalAdd, toAddPoly_monomial, Polynomial.eval₂_monomial, k2_add_pow_two_pow, mul_add]

private lemma evalAdd_mul (P Q : F2[X]) (a : K2) :
    evalAdd (P * Q) a = evalAdd P (evalAdd Q a) := by
  simp [evalAdd, toAddPoly_mul, eval₂_comp]

private lemma eval₂_compAdd {σ : Type} (P : F2[X]) (q : MvPoly σ F2)
    (x : σ → K2) : eval₂ ι x (compAdd P q) = evalAdd P (eval₂ ι x q) := by
  unfold compAdd evalAdd
  rw [Polynomial.aeval_def, eval₂_eq_sum, eval₂_eq_sum]
  simp [sum_def, eval₂_sum, eval₂_mul, eval₂_pow, eval₂_C]

private lemma compAdd_zero_right {σ : Type} (P : F2[X]) : compAdd P (0 : MvPoly σ F2) = 0 :=
  mvPoly_zmod2_eq_zero_of_eval₂ fun _ => by simp [eval₂_compAdd, evalAdd_zero_right]

private lemma compAdd_one_left {σ : Type} (q : MvPoly σ F2) : compAdd 1 q = q := by
  simp [compAdd, toAddPoly_one]

private lemma compAdd_add_right {σ : Type} (P : F2[X])
    (q₁ q₂ : MvPoly σ F2) : compAdd P (q₁ + q₂) = compAdd P q₁ + compAdd P q₂ :=
  mvPoly_zmod2_eq_of_eval₂ fun x => by simp [eval₂_compAdd, evalAdd_add_right]

private lemma compAdd_add_left {σ : Type} (P Q : F2[X])
    (q : MvPoly σ F2) : compAdd (P + Q) q = compAdd P q + compAdd Q q :=
  mvPoly_zmod2_eq_of_eval₂ fun x => by simp [eval₂_compAdd, evalAdd_add_left]

private lemma compAdd_mul {σ : Type} (P Q : F2[X])
    (q : MvPoly σ F2) : compAdd (P * Q) q = compAdd P (compAdd Q q) :=
  mvPoly_zmod2_eq_of_eval₂ fun x => by simp [eval₂_compAdd, evalAdd_mul]

private lemma compAdd_eval_zero {σ : Type} (P : F2[X]) {q : MvPoly σ F2} (hq : eval 0 q = 0) :
    eval 0 (compAdd P q) = 0 :=
  eval_zero_of_eval₂_zero (by rw [eval₂_compAdd, eval₂_zero_of_eval_zero hq, evalAdd_zero_right])

private lemma compAdd_totalDegree {σ : Type} {P : F2[X]} (hP : P ≠ 0)
    {q : MvPoly σ F2} (hq : 0 < q.totalDegree) :
    (compAdd P q).totalDegree = 2 ^ P.natDegree * q.totalDegree := by
  have hqne : q ≠ 0 := by rintro rfl; simp at hq
  have hsum : compAdd P q = ∑ i ∈ P.support, C (P.coeff i) * q ^ (2 ^ i) := by
    unfold compAdd toAddPoly
    rw [sum_def, map_sum]; refine sum_congr rfl fun i _ => ?_
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]; rfl
  rw [hsum]; set d := P.natDegree
  have hd : d ∈ P.support := Polynomial.mem_support_iff.mpr (leadingCoeff_ne_zero.mpr hP)
  have hterm : ∀ i ∈ P.support,
      (C (P.coeff i) * q ^ (2 ^ i)).totalDegree = 2 ^ i * q.totalDegree := by
    intro i hi; have hc : P.coeff i = 1 := by
      rcases zmod2_eq_zero_or_one (P.coeff i) with h0 | h1
      · exact (Polynomial.mem_support_iff.mp hi h0).elim
      · exact h1
    rw [hc, map_one, one_mul, totalDegree_pow_zmod2 hqne]
  rw [← add_sum_erase _ _ hd]
  have hlt : (∑ i ∈ P.support.erase d, C (P.coeff i) * q ^ (2 ^ i)).totalDegree <
      (C (P.coeff d) * q ^ (2 ^ d)).totalDegree := by
    rw [hterm d hd]; refine (MvPolynomial.totalDegree_finsetSum _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (Nat.mul_pos (by positivity) hq)]
    intro i hi; obtain ⟨hne, his⟩ := mem_erase.mp hi; rw [hterm i his]
    have hilt : i < d := lt_of_le_of_ne (Polynomial.le_natDegree_of_mem_supp i his) hne
    exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by norm_num) hilt) hq
  have hmax := MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt hlt; rw [hmax, hterm d hd]

private lemma compAdd_eq_zero {σ : Type} {P : F2[X]} (hP : P ≠ 0)
    {q : MvPoly σ F2} (hq0 : eval 0 q = 0) (h : compAdd P q = 0) :
    q = 0 := by
  by_contra hq; have htd := compAdd_totalDegree hP (totalDegree_pos_of_eval_zero hq hq0)
  rw [h, MvPolynomial.totalDegree_zero] at htd
  have hpos : 0 < 2 ^ P.natDegree * q.totalDegree :=
    Nat.mul_pos (by positivity) (totalDegree_pos_of_eval_zero hq hq0)
  omega

private lemma evalAdd_ker_finite {P : F2[X]} (hP : P ≠ 0) : {a : K2 | evalAdd P a = 0}.Finite := by
  classical
  have : Fact (Nat.Prime 2) := ⟨prime_two⟩; let F : K2[X] := Polynomial.map ι (toAddPoly P)
  have hF : F ≠ 0 := Polynomial.map_ne_zero_iff ι.injective |>.mpr (toAddPoly_ne_zero hP)
  refine F.roots.toFinset.finite_toSet.subset fun a ha => ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hF, IsRoot, Polynomial.eval_map]; exact ha

private lemma evalAdd_surjective {P : F2[X]} (hP : P ≠ 0) : Surjective (evalAdd P) := by
  have : Fact (Nat.Prime 2) := ⟨prime_two⟩
  intro b; let F : K2[X] := Polynomial.map ι (toAddPoly P)
  have hdeg : F.natDegree = 2 ^ P.natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective ι.injective, toAddPoly_natDegree hP]
  have hFne : F ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg
    exact (by positivity : 0 < 2 ^ P.natDegree).ne hdeg
  have hFpos : (0 : WithBot ℕ) < F.degree := by
    rw [degree_eq_natDegree hFne, hdeg]
    exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ P.natDegree)
  have hpos : 0 < (F - Polynomial.C b).degree := by
    rwa [degree_sub_eq_left_of_degree_lt (degree_C_le.trans_lt hFpos)]
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (F - Polynomial.C b) hpos.ne'
  refine ⟨a, sub_eq_zero.mp ?_⟩
  simpa [F, evalAdd, IsRoot, Polynomial.eval_map] using ha

/-- If `m > 0` is not a power of `2`, some `choose m s` (`0 < s < m`) is odd. -/
private lemma exists_odd_choose_of_not_two_pow : ∀ m : ℕ, 0 < m → (∀ i : ℕ, m ≠ 2 ^ i) →
      ∃ s : ℕ, 0 < s ∧ s < m ∧ (Nat.choose m s : F2) = 1
  | m, hm, hnot => by
    by_cases hodd : m % 2 = 1
    · have hm1 : m ≠ 1 := by simpa using hnot 0
      refine ⟨1, by omega, by omega, ?_⟩
      rw [Nat.choose_one_right]; have h2 : m = 2 * (m / 2) + 1 := by omega
      rw [h2]
      push_cast
      have : (2 : F2) = 0 := rfl; simp [this]
    · have hm' : 0 < m / 2 := by omega
      have heq : m = 2 * (m / 2) := by omega
      have hnot' : ∀ i : ℕ, m / 2 ≠ 2 ^ i := by
        intro i hi; exact hnot (i + 1) (by rw [heq, hi, pow_succ'])
      obtain ⟨s', hs'0, hs'lt, hch⟩ := exists_odd_choose_of_not_two_pow (m / 2) hm' hnot'
      refine ⟨2 * s', by omega, by omega, ?_⟩
      have hpoly : ((Polynomial.X + 1 : F2[X]) ^ (2 * (m / 2))).coeff (2 * s') =
          ((Polynomial.X ^ 2 + 1 : F2[X]) ^ (m / 2)).coeff (2 * s') := by
        congr 1; rw [pow_mul]; have h2 := poly_zmod2_add_pow_two_pow Polynomial.X 1 1
        rw [pow_one, one_pow] at h2; rw [h2]
      rw [← heq, Polynomial.coeff_X_add_one_pow] at hpoly
      rw [hpoly, add_pow, finsetSum_coeff]; rw [sum_eq_single s']
      · simp [← pow_mul, hch]
      · intro j _ hjs
        simp only [one_pow, mul_one, ← pow_mul, Polynomial.coeff_mul_natCast, coeff_X_pow]
        rw [if_neg (by omega), zero_mul]
      · intro hn; exact (hn (mem_range.mpr (by omega))).elim

/-- Any additive polynomial `F ∈ K2[X]` has only `2`-power monomials. -/
private lemma additive_poly_coeff_eq_zero (F : K2[X])
    (hadd : ∀ a b : K2, F.eval (a + b) = F.eval a + F.eval b) :
    ∀ m : ℕ, F.coeff m ≠ 0 → ∃ i : ℕ, m = 2 ^ i := by
  have : CharP K2 2 := charP_K2
  intro m hfm
  by_cases hm0 : m = 0
  · subst hm0
    exfalso
    apply hfm; have h0 := hadd 0 0
    rw [add_zero] at h0; have h0' : F.eval 0 = 0 := add_eq_left.mp h0.symm
    rwa [coeff_zero_eq_eval_zero]
  · by_contra hnot; have hnot' : ∀ i : ℕ, m ≠ 2 ^ i := fun i hi => hnot ⟨i, hi⟩
    obtain ⟨s, hs0, hslt, hch⟩ := exists_odd_choose_of_not_two_pow m (by omega) hnot'
    have hcoeff_s : ∀ a : K2,
        (F.comp (Polynomial.X + Polynomial.C a) - Polynomial.C (F.eval a) - F).coeff s = 0 := by
      intro a
      have hQ : F.comp (Polynomial.X + Polynomial.C a) - Polynomial.C (F.eval a) - F = 0 := by
        apply poly_k2_eq_zero
        intro b; simp [eval_comp, add_comm b a, hadd a b]
      simp [hQ]
    let G : K2[X] := ∑ j ∈ range (F.natDegree + 1),
      if s < j then Polynomial.monomial (j - s) (F.coeff j * (Nat.choose j s : K2)) else 0
    have hGeval : ∀ a : K2, G.eval a = 0 := by
      intro a; have hs := hcoeff_s a
      rw [Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_C, if_neg hs0.ne',
        sub_zero] at hs
      have hcomp : (F.comp (Polynomial.X + Polynomial.C a)).coeff s = F.coeff s + G.eval a := by
        conv_lhs => rw [F.as_sum_range_C_mul_X_pow]
        simp only [Polynomial.sum_comp, Polynomial.C_mul_comp, Polynomial.X_pow_comp,
          finsetSum_coeff, Polynomial.coeff_C_mul]
        have hexp : ∀ j : ℕ, ((Polynomial.X + Polynomial.C a) ^ j).coeff s =
            (Nat.choose j s : K2) * a ^ (j - s) := by
          intro j; rw [add_pow, finsetSum_coeff]
          have hterm : ∀ i : ℕ,
              (Polynomial.X ^ i * Polynomial.C a ^ (j - i) * (Nat.choose j i : K2[X])
                ).coeff s = if s = i then (Nat.choose j i : K2) * a ^ (j - i) else 0 := by
            intro i
            rw [← C_pow, ← Polynomial.C_eq_natCast, mul_assoc, ← C_mul,
              mul_comm (Polynomial.X ^ i), Polynomial.coeff_C_mul, coeff_X_pow]
            split_ifs with hsi
            · subst hsi; rw [mul_one, mul_comm]
            · rw [mul_zero]
          simp_rw [hterm]
          by_cases hsj : s ≤ j
          · rw [sum_eq_single s (fun i _ his => if_neg his.symm)
              (fun hn => (hn (mem_range.mpr (by omega))).elim), if_pos rfl]
          · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
            exact sum_eq_zero fun i hi => if_neg (by rw [mem_range] at hi; omega)
        simp_rw [hexp]
        refine eq_of_sub_eq_zero ?_
        suffices hgoal : (∑ x ∈ range (F.natDegree + 1),
            F.coeff x * (↑(x.choose s) * a ^ (x - s))) - F.coeff s = G.eval a by
          rw [← hgoal]; abel
        simp only [G, eval_finsetSum]
        by_cases hsn : s < F.natDegree + 1
        · rw [← add_sum_erase _ _ (mem_range.mpr hsn)]
          simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one,
            add_sub_cancel_left]
          rw [← add_sum_erase (range (F.natDegree + 1)) _
            (mem_range.mpr hsn), if_neg (lt_irrefl s), eval_zero, zero_add]
          refine sum_congr rfl fun j hj => ?_
          obtain ⟨hjs, _⟩ := mem_erase.mp hj
          by_cases hlt : s < j
          · rw [if_pos hlt, Polynomial.eval_monomial, mul_assoc]
          · rw [if_neg hlt, eval_zero, Nat.choose_eq_zero_of_lt (by omega),
              Nat.cast_zero, zero_mul, mul_zero]
        · have hfs : F.coeff s = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [hfs, sub_zero]; refine sum_congr rfl fun j hj => ?_
          rw [mem_range] at hj
          rw [if_neg (by omega), eval_zero, Nat.choose_eq_zero_of_lt (by omega),
            Nat.cast_zero, zero_mul, mul_zero]
      rw [hcomp, add_sub_cancel_left] at hs; exact hs
    have hG0 : G = 0 := poly_k2_eq_zero G hGeval
    have hmc := congr_arg (fun p => p.coeff (m - s)) hG0
    simp only [G, finsetSum_coeff, Polynomial.coeff_zero] at hmc
    have hmr : m ∈ range (F.natDegree + 1) :=
      mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero hfm))
    rw [sum_eq_single m] at hmc
    · rw [if_pos hslt, Polynomial.coeff_monomial, if_pos rfl] at hmc
      have hch_k2 : (Nat.choose m s : K2) = 1 := by
        have := congr_arg ι hch; simpa using this
      rw [hch_k2, mul_one] at hmc; exact hfm hmc
    · intro j _ hjm
      split_ifs with hlt
      · rw [Polynomial.coeff_monomial, if_neg (by omega)]
      · exact Polynomial.coeff_zero _
    · intro hn; exact (hn hmr).elim

/-- An additive polynomial in `K2[X]` with `ZMod 2`-coefficients equals `map iota (toAddPoly P)`. -/
private lemma exists_addPoly_of_additive_k2 (F : K2[X])
    (hadd : ∀ a b : K2, F.eval (a + b) = F.eval a + F.eval b)
    (hfrob : ∀ m : ℕ, IsF2 (F.coeff m)) :
    ∃ P : F2[X], Polynomial.map ι (toAddPoly P) = F := by
  let P : F2[X] := ∑ i ∈ range (F.natDegree + 1), Polynomial.monomial i (toF2 (F.coeff (2 ^ i)))
  refine ⟨P, ?_⟩
  ext m; rw [Polynomial.coeff_map]
  by_cases hpow : ∃ i : ℕ, m = 2 ^ i
  · obtain ⟨i, rfl⟩ := hpow; rw [toAddPoly_coeff_two_pow]
    simp only [P, finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hi : i < F.natDegree + 1
    · rw [sum_eq_single i (fun j _ hji => if_neg hji)
        (fun hn => (hn (mem_range.mpr hi)).elim), if_pos rfl, iota_toF2 (hfrob (2 ^ i))]
    · rw [sum_eq_zero fun j hj => if_neg (by rw [mem_range] at hj; omega),
        map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt]
      have hilt : i < 2 ^ i := Nat.lt_two_pow_self; omega
  · have hfm : F.coeff m = 0 := by
      by_contra hne; exact hpow (additive_poly_coeff_eq_zero F hadd m hne)
    rw [hfm]; have htm : (toAddPoly P).coeff m = 0 := by
      unfold toAddPoly
      rw [sum_def, finsetSum_coeff]; refine sum_eq_zero fun i _ => ?_
      rw [Polynomial.coeff_monomial, if_neg (fun h => hpow ⟨i, h.symm⟩)]
    rw [htm, map_zero]

private lemma exists_addPoly_of_additive_zmod2 (F : F2[X])
    (hadd : ∀ a b : K2, Polynomial.eval₂ ι (a + b) F =
      Polynomial.eval₂ ι a F + Polynomial.eval₂ ι b F) :
    ∃ P : F2[X], toAddPoly P = F := by
  have : Fact (Nat.Prime 2) := ⟨prime_two⟩
  obtain ⟨P, hP⟩ := exists_addPoly_of_additive_k2 (Polynomial.map ι F)
    (fun a b => by simpa [Polynomial.eval_map] using hadd a b)
    (fun m => by rw [Polynomial.coeff_map]; exact isF2_iota _)
  exact ⟨P, Polynomial.map_injective ι ι.injective hP⟩

/-- Ore's lemma: every finite Frobenius-stable additive subgroup `E ⊆ K2` is the exact kernel of
`evalAdd P` for some nonzero `P : Polynomial (ZMod 2)`. -/
private lemma exists_addPoly_of_finite_subgroup (E : Finset K2) (h0 : (0 : K2) ∈ E)
    (hadd : ∀ a ∈ E, ∀ b ∈ E, a + b ∈ E) (hfrob : ∀ a ∈ E, a ^ 2 ∈ E) :
    ∃ P : F2[X], P ≠ 0 ∧ ∀ a : K2, evalAdd P a = 0 ↔ a ∈ E := by
  classical
  have : Fact (Nat.Prime 2) := ⟨prime_two⟩; have : CharP K2 2 := charP_K2
  let F : K2[X] := ∏ e ∈ E, (Polynomial.X - Polynomial.C e)
  have hFmon : F.Monic := Polynomial.monic_prod_of_monic E _ fun e _ => Polynomial.monic_X_sub_C e
  have hFdeg : F.natDegree = E.card := by
    rw [Polynomial.natDegree_prod_of_monic E (fun e => Polynomial.X - Polynomial.C e)
      (fun e _ => Polynomial.monic_X_sub_C e)]
    simp
  have hFeval : ∀ a : K2, F.eval a = 0 ↔ a ∈ E := by
    intro a
    simp only [F, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      prod_eq_zero_iff, sub_eq_zero]
    exact ⟨fun ⟨e, he, hae⟩ => hae ▸ he, fun ha => ⟨a, ha, rfl⟩⟩
  have hshift : ∀ a : K2, ∀ b ∈ E, F.eval (a + b) = F.eval a := by
    intro a b hb
    simp only [F, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    refine Finset.prod_bij (fun e _ => e + b) (fun e he => hadd e he b hb)
      (fun e₁ _ e₂ _ h => add_right_cancel h)
      (fun e he => ⟨e + b, hadd e he b hb, by rw [add_assoc, k2_add_self, add_zero]⟩)
      (fun e _ => ?_)
    rw [k2_sub_eq_add, k2_sub_eq_add, add_assoc, add_comm b e]
  have hFadd : ∀ a b : K2, F.eval (a + b) = F.eval a + F.eval b := by
    intro a b
    let H : K2[X] := F.comp (Polynomial.X + Polynomial.C a) - F - Polynomial.C (F.eval a)
    have hH0 : H = 0 := by
      by_contra hHne
      have hdeg1 : (F.comp (Polynomial.X + Polynomial.C a) - F).degree < F.degree := by
        have hm1 : (F.comp (Polynomial.X + Polynomial.C a)).Monic :=
          hFmon.comp (Polynomial.monic_X_add_C a) (by simp)
        have hd1 : (F.comp (Polynomial.X + Polynomial.C a)).natDegree = F.natDegree := by
          rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
        have hd1' : (F.comp (Polynomial.X + Polynomial.C a)).degree = F.degree := by
          rw [degree_eq_natDegree hm1.ne_zero, degree_eq_natDegree hFmon.ne_zero, hd1]
        exact hd1' ▸ Polynomial.degree_sub_lt_left hd1' hm1.ne_zero
          (by rw [hm1.leadingCoeff, hFmon.leadingCoeff])
      have hpos : 0 < E.card := Finset.card_pos.mpr ⟨0, h0⟩
      have hFpos : (0 : WithBot ℕ) < F.degree := by
        rw [degree_eq_natDegree hFmon.ne_zero, hFdeg]
        exact_mod_cast hpos
      have hHdeg : H.degree < F.degree := (Polynomial.degree_sub_le _ _).trans_lt
          (max_lt hdeg1 (degree_C_le.trans_lt hFpos))
      have hHnat : H.natDegree < E.card := by
        rw [degree_eq_natDegree hFmon.ne_zero, hFdeg, degree_eq_natDegree hHne] at hHdeg
        exact_mod_cast hHdeg
      have hsub : E.val ⊆ H.roots := by
        rw [Multiset.subset_iff]
        intro e he; rw [mem_roots hHne, IsRoot]
        simp only [H, Polynomial.eval_sub, eval_comp, eval_add,
          Polynomial.eval_X, Polynomial.eval_C, add_comm e a, hshift a e he,
          (hFeval e).mpr he, sub_self, sub_zero]
      have hle : E.card ≤ H.natDegree :=
        (Multiset.card_le_card (Multiset.le_iff_subset E.nodup |>.mpr hsub)).trans H.card_roots'
      omega
    have hev := congr_arg (Polynomial.eval b) hH0
    simp only [H, Polynomial.eval_sub, eval_comp, eval_add,
      Polynomial.eval_X, Polynomial.eval_C, eval_zero, add_comm b a] at hev
    exact sub_eq_zero.mp (by rw [sub_sub, add_comm (F.eval b)] at hev; exact hev)
  have hFfrob : ∀ m : ℕ, IsF2 (F.coeff m) := by
    have hmap : F.map (frobenius K2 2) = F := by
      simp only [F, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        frobenius_def]
      have hinj : Set.InjOn (fun e : K2 => e ^ 2) E := by
        intro e₁ _ e₂ _ h; dsimp only at h; have : (e₁ + e₂) ^ 2 = 0 := by
          have hs := k2_add_pow_two_pow e₁ e₂ 1
          simp only [pow_one] at hs; rw [hs, h, k2_add_self]
        exact k2_eq_of_add_eq_zero (eq_zero_of_pow_eq_zero this)
      have hsurj : Set.SurjOn (fun e : K2 => e ^ 2) E E :=
        Finset.surjOn_of_injOn_of_card_le (fun e : K2 => e ^ 2) hfrob hinj le_rfl
      exact Finset.prod_bij (fun e _ => e ^ 2) hfrob hinj
        (fun b hb => by obtain ⟨e, he, rfl⟩ := hsurj hb; exact ⟨e, he, rfl⟩) (fun _ _ => rfl)
    intro m; have hc := congr_arg (fun p => p.coeff m) hmap
    simpa [Polynomial.coeff_map, frobenius_def, IsF2] using hc
  obtain ⟨P, hP⟩ := exists_addPoly_of_additive_k2 F hFadd hFfrob; have hPne : P ≠ 0 := by
    rintro rfl
    simp [toAddPoly_zero] at hP
    exact hFmon.ne_zero hP.symm
  refine ⟨P, hPne, fun a => ?_⟩
  rw [← hFeval a, ← hP, Polynomial.eval_map]; rfl

/-- Additive 1-coboundary `p(X 0 + X 1) + p(X 0) + p(X 1)` in `MvPolynomial (Fin 2) (ZMod 2)`. -/
private noncomputable def gaCob (p : F2[X]) : MvPoly (Fin 2) F2 := Polynomial.aeval (X 0 + X 1) p +
    Polynomial.aeval (X 0) p + Polynomial.aeval (X 1) p

private lemma gaCob_zero : gaCob 0 = 0 := by simp [gaCob]

private lemma gaCob_add (p q : F2[X]) : gaCob (p + q) = gaCob p + gaCob q := by
  simp only [gaCob, map_add]; abel

private lemma gaCob_two_pow (i : ℕ) : gaCob (Polynomial.X ^ (2 ^ i)) = 0 := by
  unfold gaCob
  rw [map_pow, map_pow, map_pow, Polynomial.aeval_X, Polynomial.aeval_X, Polynomial.aeval_X,
    mvPoly_zmod2_add_pow_two_pow]
  set u := (X 0 : MvPoly (Fin 2) F2) ^ (2 ^ i); set v := (X 1 : MvPoly (Fin 2) F2) ^ (2 ^ i)
  calc u + v + u + v = (u + u) + (v + v) := by abel
    _ = 0 := by rw [mvPoly_zmod2_add_self, mvPoly_zmod2_add_self, add_zero]

private lemma gaCob_toAddPoly (P : F2[X]) : gaCob (toAddPoly P) = 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [toAddPoly_add, gaCob_add, hp, hq, add_zero]
  | monomial i c =>
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · rw [Polynomial.monomial_zero_right, toAddPoly_zero, gaCob_zero]
    · rw [toAddPoly_monomial, Polynomial.monomial_one_right_eq_X_pow, gaCob_two_pow]

private lemma gaCob_comp_toAddPoly (f u : F2[X]) :
    gaCob ((toAddPoly f).comp u) = compAdd f (gaCob u) := by
  unfold gaCob compAdd
  rw [Polynomial.aeval_comp, Polynomial.aeval_comp, Polynomial.aeval_comp]
  change compAdd f _ + compAdd f _ + compAdd f _ = compAdd f _
  rw [compAdd_add_right, compAdd_add_right]

private lemma eval₂_gaCob (p : F2[X]) (a b : K2) : eval₂ ι ![a, b] (gaCob p) =
      Polynomial.eval₂ ι (a + b) p + Polynomial.eval₂ ι a p + Polynomial.eval₂ ι b p := by
  have hev : ∀ q : MvPoly (Fin 2) F2, eval₂ ι ![a, b] (Polynomial.aeval q p) =
        Polynomial.eval₂ ι (eval₂ ι ![a, b] q) p := by
    intro q; rw [Polynomial.aeval_def, eval₂_eq_sum, eval₂_eq_sum]
    simp [sum_def, eval₂_sum, eval₂_mul, eval₂_pow, eval₂_C]
  simp [gaCob, eval₂_add, hev]

private lemma gaCob_X_pow_homog (D : ℕ) : (gaCob (Polynomial.X ^ D)).IsHomogeneous D := by
  unfold gaCob
  rw [map_pow, map_pow, map_pow, Polynomial.aeval_X, Polynomial.aeval_X, Polynomial.aeval_X]
  simpa only [one_mul] using
    (((isHomogeneous_X F2 (0 : Fin 2)).add (isHomogeneous_X F2 (1 : Fin 2))).pow D |>.add
      ((isHomogeneous_X F2 (0 : Fin 2)).pow D)).add
      ((isHomogeneous_X F2 (1 : Fin 2)).pow D)

private lemma gaCob_totalDegree_le (p : F2[X]) : (gaCob p).totalDegree ≤ p.natDegree := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  have hsum : gaCob (∑ i ∈ range (p.natDegree + 1), Polynomial.C (p.coeff i) * Polynomial.X ^ i) =
      ∑ i ∈ range (p.natDegree + 1), C (p.coeff i) * gaCob (Polynomial.X ^ i) := by
    induction (range (p.natDegree + 1)) using Finset.induction_on with
    | empty => simp [gaCob_zero]
    | @insert j s hj ih =>
      rw [sum_insert hj, sum_insert hj, gaCob_add, ih]; congr 1
      rcases zmod2_eq_zero_or_one (p.coeff j) with h0 | h1
      · simp [h0, gaCob_zero]
      · simp [h1]
  rw [hsum]; refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le fun i hi => ?_
  rw [mem_range] at hi; refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  by_cases hne : gaCob (Polynomial.X ^ i) = 0
  · simp [hne]
  · rw [(gaCob_X_pow_homog i).totalDegree hne]; exact Nat.le_of_lt_succ hi

private lemma gaCob_X_pow_coeff {D s : ℕ} (hs0 : 0 < s) (hslt : s < D) :
    coeff (single (0 : Fin 2) s + single (1 : Fin 2) (D - s))
      (gaCob (Polynomial.X ^ D)) = (Nat.choose D s : F2) := by
  set μ := single (0 : Fin 2) s + single (1 : Fin 2) (D - s)
  unfold gaCob
  simp only [map_pow, Polynomial.aeval_X, coeff_add]
  have h0 : coeff μ ((X 0 : MvPoly (Fin 2) F2) ^ D) = 0 := by
    rw [X_pow_eq_monomial, coeff_monomial, if_neg]
    intro heq; have := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) heq
    simp [μ] at this; omega
  have h1 : coeff μ ((X 1 : MvPoly (Fin 2) F2) ^ D) = 0 := by
    rw [X_pow_eq_monomial, coeff_monomial, if_neg]
    intro heq; have := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) heq
    simp [μ] at this; omega
  rw [h0, h1, add_zero, add_zero, add_pow, coeff_sum]; rw [sum_eq_single s]
  · rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul, ← MvPolynomial.C_eq_coe_nat,
      mul_comm _ (C _),
      coeff_C_mul, coeff_monomial, if_pos rfl, mul_one]
  · intro j _ hjs
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul, ← MvPolynomial.C_eq_coe_nat,
      mul_comm _ (C _),
      coeff_C_mul, coeff_monomial, if_neg, mul_zero]
    intro heq; have := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) heq
    simp [μ] at this; omega
  · intro hn; exact (hn (mem_range.mpr (by omega))).elim

/-- Degree descent: if `gaCob g = compAdd f ψ` with `f ≠ 0`, `g(0) = 0`, and `ψ(0) = 0`, then
`g + (toAddPoly f).comp u = toAddPoly g₀` for some `u, g₀ ∈ (ZMod 2)[X]` with `u(0) = 0`. -/
private lemma addPoly_of_coboundary_comp {f : F2[X]} (hf : f ≠ 0) :
    ∀ n : ℕ, ∀ (g : F2[X]) (ψ : MvPoly (Fin 2) F2), g.natDegree ≤ n → g.eval 0 = 0 → eval 0 ψ = 0 →
      gaCob g = compAdd f ψ →
      ∃ u g₀ : F2[X], u.eval 0 = 0 ∧ g + (toAddPoly f).comp u = toAddPoly g₀
  | n, g, ψ, hdeg, hg0, hψ0, hcob => by
    by_cases hg : g = 0
    · exact ⟨0, 0, by simp, by simp [hg, toAddPoly_zero, toAddPoly_eval_zero]⟩
    · set D := g.natDegree; have hDpos : 0 < D := by
        by_contra h0; have hD0 : D = 0 := by omega
        rw [eq_C_of_natDegree_eq_zero hD0] at hg0 hg; rw [Polynomial.eval_C] at hg0
        exact hg (by rw [hg0, map_zero])
      have hlc : g.coeff D = 1 := by
        rcases zmod2_eq_zero_or_one (g.coeff D) with h0 | h1
        · exact (leadingCoeff_ne_zero.mpr hg h0).elim
        · exact h1
      let g' : F2[X] := g + Polynomial.X ^ D
      have hg'0 : g'.eval 0 = 0 := by simp [g', hg0, zero_pow hDpos.ne']
      have hg'lt : g'.natDegree < D := by
        by_cases hg'z : g' = 0
        · simp [hg'z, hDpos]
        · refine lt_of_le_of_ne ?_ ?_
          · refine (natDegree_add_le g (Polynomial.X ^ D)).trans ?_
            simp [D]
          · intro heq; have hne := leadingCoeff_ne_zero.mpr hg'z
            rw [leadingCoeff, heq] at hne; simp [g', hlc, zmod2_add_self] at hne
      have hn_pos : 0 < n := lt_of_lt_of_le hDpos hdeg
      have hg_split : g = g' + Polynomial.X ^ D := by simp [g', add_assoc, poly_zmod2_add_self]
      by_cases hpow : ∃ i : ℕ, D = 2 ^ i
      · obtain ⟨i, hi⟩ := hpow; have hcob' : gaCob g' = compAdd f ψ := by
          have h1 := congr_arg gaCob hg_split
          rw [hcob, gaCob_add, hi, gaCob_two_pow i, add_zero] at h1; exact h1.symm
        obtain ⟨u, g₀', hu0, heq⟩ :=
          addPoly_of_coboundary_comp hf (n - 1) g' ψ (by omega) hg'0 hψ0 hcob'
        refine ⟨u, g₀' + Polynomial.monomial i 1, hu0, ?_⟩
        rw [toAddPoly_add, toAddPoly_monomial, Polynomial.monomial_one_right_eq_X_pow, ← hi,
          hg_split]
        calc g' + Polynomial.X ^ D + (toAddPoly f).comp u
            = (g' + (toAddPoly f).comp u) + Polynomial.X ^ D := by abel
          _ = toAddPoly g₀' + Polynomial.X ^ D := by rw [heq]
      · have hnot : ∀ i : ℕ, D ≠ 2 ^ i := fun i hi => hpow ⟨i, hi⟩
        obtain ⟨s, hs0, hslt, hch⟩ := exists_odd_choose_of_not_two_pow D hDpos hnot
        have hXne : gaCob (Polynomial.X ^ D) ≠ 0 := by
          intro h0; have hc := gaCob_X_pow_coeff hs0 hslt
          rw [h0, coeff_zero, hch] at hc; exact zero_ne_one hc
        have hXtd : (gaCob (Polynomial.X ^ D)).totalDegree = D :=
          (gaCob_X_pow_homog D).totalDegree hXne
        have hg'td : (gaCob g').totalDegree < D := (gaCob_totalDegree_le g').trans_lt hg'lt
        have hcobtd : (gaCob g).totalDegree = D := by
          rw [hg_split, add_comm g', gaCob_add,
            MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt (by rwa [hXtd]), hXtd]
        have hψne : ψ ≠ 0 := by
          rintro rfl
          rw [compAdd_zero_right] at hcob; rw [hcob, MvPolynomial.totalDegree_zero] at hcobtd
          omega
        set d := ψ.totalDegree; have hdpos : 0 < d := totalDegree_pos_of_eval_zero hψne hψ0
        have hDeq : D = 2 ^ f.natDegree * d := by rw [← hcobtd, hcob, compAdd_totalDegree hf hdpos]
        let u₁ : F2[X] := Polynomial.X ^ d; let g₁ : F2[X] := g + (toAddPoly f).comp u₁
        let ψ₁ : MvPoly (Fin 2) F2 := ψ + gaCob u₁
        have hu₁0 : u₁.eval 0 = 0 := by simp [u₁, zero_pow hdpos.ne']
        have hg₁0 : g₁.eval 0 = 0 := by simp [g₁, hg0, eval_comp, hu₁0, toAddPoly_eval_zero]
        have hψ₁0 : eval 0 ψ₁ = 0 := by
          have hu0' : ∀ x : MvPoly (Fin 2) F2,
              eval 0 x = 0 → eval 0 (Polynomial.aeval x u₁) = 0 := by
            intro x hx
            rw [show u₁ = Polynomial.X ^ d from rfl, map_pow, Polynomial.aeval_X, map_pow,
              hx, zero_pow hdpos.ne']
          rw [show ψ₁ = ψ + gaCob u₁ from rfl, map_add, hψ0, zero_add, gaCob, map_add, map_add,
            hu0' _ (by simp), hu0' _ (by simp), hu0' _ (by simp), add_zero, add_zero]
        have hcob₁ : gaCob g₁ = compAdd f ψ₁ := by
          simp only [g₁, ψ₁, gaCob_add, hcob, gaCob_comp_toAddPoly, compAdd_add_right]
        have hcomp_deg : ((toAddPoly f).comp u₁).natDegree = D := by
          rw [Polynomial.natDegree_comp, toAddPoly_natDegree hf]; simp [u₁, hDeq]
        have hcomp_lc : ((toAddPoly f).comp u₁).coeff D = 1 := by
          have hne : (toAddPoly f).comp u₁ ≠ 0 := by
            intro h0; rw [h0, Polynomial.natDegree_zero] at hcomp_deg; omega
          rcases zmod2_eq_zero_or_one (((toAddPoly f).comp u₁).coeff D) with h0 | h1
          · exfalso
            apply leadingCoeff_ne_zero.mpr hne
            rw [leadingCoeff, hcomp_deg]; exact h0
          · exact h1
        have hg₁lt : g₁.natDegree < D := by
          by_cases hg₁z : g₁ = 0
          · simp [hg₁z, hDpos]
          · refine lt_of_le_of_ne ?_ ?_
            · exact (natDegree_add_le _ _).trans (by simp [D, hcomp_deg])
            · intro heq; have hne := leadingCoeff_ne_zero.mpr hg₁z
              rw [leadingCoeff, heq] at hne; simp [g₁, hlc, hcomp_lc, zmod2_add_self] at hne
        obtain ⟨u₂, g₀, hu₂0, heq⟩ :=
          addPoly_of_coboundary_comp hf (n - 1) g₁ ψ₁ (by omega) hg₁0 hψ₁0 hcob₁
        refine ⟨u₁ + u₂, g₀, by simp [hu₁0, hu₂0], ?_⟩
        rw [toAddPoly_comp_add, ← add_assoc]; exact heq

/-- Normalized polynomial 2-cocycle condition for the additive group over `ZMod 2`. -/
private def IsGaTwoCocycle (φ : MvPoly (Fin 2) F2) : Prop := let x0 : MvPoly (Fin 3) F2 := X 0
  let x1 : MvPoly (Fin 3) F2 := X 1; let x2 : MvPoly (Fin 3) F2 := X 2
  aeval ![x0, x1] φ + aeval ![x0 + x1, x2] φ = aeval ![x1, x2] φ + aeval ![x0, x1 + x2] φ ∧
  aeval ![Polynomial.X, (0 : F2[X])] φ = 0 ∧
  aeval ![(0 : F2[X]), Polynomial.X] φ = 0

private lemma isGaTwoCocycle_zero : IsGaTwoCocycle 0 := by simp [IsGaTwoCocycle]

private lemma isGaTwoCocycle_add {φ₁ φ₂ : MvPoly (Fin 2) F2}
    (h₁ : IsGaTwoCocycle φ₁) (h₂ : IsGaTwoCocycle φ₂) : IsGaTwoCocycle (φ₁ + φ₂) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [map_add]
    linear_combination h₁.1 + h₂.1
  · simp [map_add, h₁.2.1, h₂.2.1]
  · simp [map_add, h₁.2.2, h₂.2.2]

private lemma isGaTwoCocycle_gaCob (h : F2[X]) (hh : h.eval 0 = 0) : IsGaTwoCocycle (gaCob h) := by
  have hev : ∀ {R : Type} [CommSemiring R] [Algebra F2 R] (a b : R), aeval ![a, b] (gaCob h) =
        Polynomial.aeval (a + b) h + Polynomial.aeval a h + Polynomial.aeval b h := by
    intro R _ _ a b
    unfold gaCob
    simp only [map_add]
    have hcomp : ∀ x : MvPoly (Fin 2) F2, aeval ![a, b] (Polynomial.aeval x h) =
          Polynomial.aeval (aeval ![a, b] x) h :=
      fun x => (Polynomial.aeval_algHom_apply (aeval ![a, b]) x h).symm
    simp [hcomp]
  have hz : ∀ {R : Type} [CommSemiring R] [Algebra F2 R], Polynomial.aeval (0 : R) h = 0 := by
    intro R _ _; rw [Polynomial.aeval_def, eval₂_at_zero, coeff_zero_eq_eval_zero, hh, map_zero]
  refine ⟨?_, ?_, ?_⟩
  · simp only [hev, add_assoc]; have c1 := mvPoly_zmod2_add_self
      (Polynomial.aeval (X 0 + X 1 : MvPoly (Fin 3) F2) h)
    have c2 := mvPoly_zmod2_add_self
      (Polynomial.aeval (X 1 + X 2 : MvPoly (Fin 3) F2) h)
    linear_combination c1 - c2
  · simp [hev, hz, poly_zmod2_add_self]
  · simp [hev, hz, poly_zmod2_add_self]

private lemma isGaTwoCocycle_two_pow_mul (a b : ℕ) :
    IsGaTwoCocycle ((X 0) ^ (2 ^ a) * (X 1) ^ (2 ^ b)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [map_mul, map_pow, aeval_X, cons_val_zero, cons_val_one,
      mvPoly_zmod2_add_pow_two_pow, add_mul, mul_add]
    abel
  · simp [zero_pow (by positivity : 2 ^ b ≠ 0)]
  · simp [zero_pow (by positivity : 2 ^ a ≠ 0)]

private lemma gaCob_two_pow_add (d : ℕ) (hd : 0 < d) : gaCob (Polynomial.X ^ (2 ^ d + 1)) =
      (X 0) ^ (2 ^ d) * X 1 + X 0 * (X 1) ^ (2 ^ d) := by
  have _ := hd
  unfold gaCob
  rw [map_pow, map_pow, map_pow, Polynomial.aeval_X, Polynomial.aeval_X, Polynomial.aeval_X,
    pow_add, pow_add, pow_add, pow_one, mvPoly_zmod2_add_pow_two_pow, add_mul, mul_add, mul_add]
  have h0 := mvPoly_zmod2_add_self
    ((X 0 : MvPoly (Fin 2) F2) ^ (2 ^ d) * X 0)
  have h1 := mvPoly_zmod2_add_self
    ((X 1 : MvPoly (Fin 2) F2) ^ (2 ^ d) * X 1)
  linear_combination h0 + h1

private lemma pderiv_aeval_zmod2 {σ τ : Type} [Fintype σ] (i : τ)
    (f : σ → MvPoly τ F2) (φ : MvPoly σ F2) :
    pderiv i (aeval f φ) = ∑ s : σ, aeval f (pderiv s φ) * pderiv i (f s) := by
  induction φ using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [-MvPolynomial.aeval_eq_bind₁, map_add, hp, hq, sum_add_distrib, add_mul]
  | mul_X p j hp =>
    classical
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul]
    conv_rhs => arg 2; ext s; rw [map_add, add_mul]
    rw [sum_add_distrib]; congr 1
    · rw [sum_eq_single j]
      · simp [pderiv_X]
      · intro s _ hs; simp [pderiv_X, Pi.single_eq_of_ne hs.symm]
      · intro hn; exact (hn (mem_univ j)).elim
    · rw [mul_sum]
      exact sum_congr rfl fun s _ => by rw [map_mul, aeval_X]; ring

private lemma even_of_pderiv_eq_zero {φ : MvPoly (Fin 2) F2} {i : Fin 2}
    (h : pderiv i φ = 0) {μ : Fin 2 →₀ ℕ} (hμ : μ ∈ φ.support) :
    μ i % 2 = 0 := by
  by_contra hodd; have hpos : 0 < μ i := by omega
  have hsub : μ - single i 1 + single i 1 = μ := by
    ext j
    by_cases hji : j = i
    · subst hji; simp; omega
    · simp [single_eq_of_ne hji]
  have hc := congr_arg (coeff (μ - single i 1)) h
  rw [MvPolynomial.coeff_pderiv, hsub, coeff_zero] at hc
  set ν : Fin 2 →₀ ℕ := μ - single i 1
  have h1 : ((ν i : F2) + 1) = 1 := by
    have heq : ν i = 2 * (μ i / 2) := by simp [ν]; omega
    rw [heq]; push_cast
    have : (2 : F2) = 0 := rfl; simp [this]
  rw [h1, mul_one] at hc; exact mem_support_iff.mp hμ hc

private lemma exists_sq_of_pderiv_zero {φ : MvPoly (Fin 2) F2}
    (h0 : pderiv 0 φ = 0) (h1 : pderiv 1 φ = 0) :
    ∃ ψ : MvPoly (Fin 2) F2, ψ ^ 2 = φ := by
  classical
  let ψ : MvPoly (Fin 2) F2 := ∑ μ ∈ φ.support, monomial (μ.mapRange (· / 2) (by simp)) (coeff μ φ)
  refine ⟨ψ, ?_⟩
  have hsq : ∀ (s : Finset (Fin 2 →₀ ℕ)) (g : (Fin 2 →₀ ℕ) → MvPoly (Fin 2) F2),
      (∑ μ ∈ s, g μ) ^ 2 = ∑ μ ∈ s, (g μ) ^ 2 := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [sum_insert ha, sum_insert ha, ← ih]
      simpa using mvPoly_zmod2_add_pow_two_pow (g a) (∑ μ ∈ s, g μ) 1
  dsimp only [ψ]; rw [hsq]
  conv_rhs => rw [φ.as_sum]
  refine sum_congr rfl fun μ hμ => ?_
  rw [sq, monomial_mul]; have hc : coeff μ φ * coeff μ φ = coeff μ φ := by
    simpa [sq] using zmod2_pow_two_pow (coeff μ φ) 1
  rw [hc]; refine congr_arg (fun ν : Fin 2 →₀ ℕ => monomial ν (coeff μ φ)) ?_
  refine Finsupp.ext fun i => ?_
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · have := even_of_pderiv_eq_zero h0 hμ; simp; omega
  · have hj : j = 0 := Subsingleton.elim j 0; subst hj
    have := even_of_pderiv_eq_zero h1 hμ; simp; omega

private lemma pderiv0_of_homog_cocycle {D : ℕ} (hD : 0 < D) {ψ : MvPoly (Fin 2) F2}
    (hψ : ψ.IsHomogeneous D) (hcoc : IsGaTwoCocycle ψ) (hp : pderiv 0 ψ ≠ 0) :
    pderiv 0 ψ = (X 0 + X 1) ^ (D - 1) + (X 0) ^ (D - 1) := by
  have hd := congr_arg (pderiv (0 : Fin 3)) hcoc.1
  simp only [map_add, pderiv_aeval_zmod2, sum_univ_two, cons_val_zero,
    cons_val_one, pderiv_X] at hd
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (fun h : (1 : Fin 3) = 0 => nomatch h),
    Pi.single_eq_of_ne (fun h : (2 : Fin 3) = 0 => nomatch h), mul_one] at hd
  have hsub : ∀ (f : Fin 2 → MvPoly (Fin 3) F2), (aeval ![(0 : MvPoly (Fin 2) F2),
        X 0, X 1]).comp (aeval f) =
      aeval (fun i => aeval ![0, X 0, X 1] (f i)) := by intro f; ext i; simp
  have hd' := congr_arg (aeval ![(0 : MvPoly (Fin 2) F2), X 0, X 1]) hd; simp only [map_add] at hd'
  have rew : ∀ (f : Fin 2 → MvPoly (Fin 3) F2) (q : MvPoly (Fin 2) F2),
      aeval ![(0 : MvPoly (Fin 2) F2), X 0, X 1] (aeval f q) =
      aeval (fun i => aeval ![0, X 0, X 1] (f i)) q := by
    intro f q; change ((aeval _).comp (aeval f)) q = _; rw [hsub]
  simp only [rew] at hd'
  have hf1 : (fun i : Fin 2 => aeval ![(0 : MvPoly (Fin 2) F2), X 0, X 1]
      (![(X 0 : MvPoly (Fin 3) F2), X 1] i)) =
      ![0, X 0] := by
    ext i; fin_cases i <;> simp
  have hf2 : (fun i : Fin 2 => aeval ![(0 : MvPoly (Fin 2) F2), X 0, X 1]
      (![(X 0 : MvPoly (Fin 3) F2) + X 1, X 2] i)) = ![X 0, X 1] := by
    ext i; fin_cases i <;> simp
  have hf3 : (fun i : Fin 2 => aeval ![(0 : MvPoly (Fin 2) F2), X 0, X 1]
      (![(X 0 : MvPoly (Fin 3) F2), X 1 + X 2] i)) =
      ![0, X 0 + X 1] := by
    ext i; fin_cases i <;> simp
  have hid : aeval (![(X 0 : MvPoly (Fin 2) F2), X 1]) (pderiv 0 ψ) = pderiv 0 ψ := by
    have hX : (![X 0, X 1] : Fin 2 → MvPoly (Fin 2) F2) = X := by ext i; fin_cases i <;> rfl
    rw [hX]; exact MvPolynomial.aeval_X_left_apply _
  simp only [map_zero, rew, hf1, hf2, hf3, hid, mul_zero, mul_one, zero_add, add_zero] at hd'
  have hhom : (pderiv 0 ψ).IsHomogeneous (D - 1) := by
    intro μ hμ; rw [MvPolynomial.coeff_pderiv] at hμ
    have hμ' : coeff (μ + single 0 1) ψ ≠ 0 := fun hz => hμ (by rw [hz, zero_mul])
    have hd0 := hψ hμ'
    rw [weight_apply, sum_fintype _ _ (fun _ => zero_mul _), sum_univ_two] at hd0 ⊢
    simp only [Pi.one_apply, Finsupp.coe_add, Pi.add_apply, single_eq_same,
      single_eq_of_ne (fun h : (1 : Fin 2) = 0 => nomatch h), smul_eq_mul,
      mul_one] at hd0 ⊢
    omega
  set μ₀ : Fin 2 →₀ ℕ := single 1 (D - 1)
  set c : F2 := coeff μ₀ (pderiv 0 ψ)
  have hspec : ∀ q : MvPoly (Fin 2) F2, aeval ![0, q] (pderiv 0 ψ) = C c * q ^ (D - 1) := by
    intro q
    have hmq : ∀ μ : Fin 2 →₀ ℕ, aeval ![0, q] (monomial μ (coeff μ (pderiv 0 ψ))) =
        C (coeff μ (pderiv 0 ψ)) * ((0 : MvPoly (Fin 2) F2) ^ μ 0 * q ^ μ 1) := fun μ => by
      rw [aeval_monomial, prod_fintype _ _ (fun _ => pow_zero _),
        prod_univ_two, algebraMap_eq]; rfl
    conv_lhs => rw [(pderiv 0 ψ).as_sum]
    simp only [map_sum, hmq]
    by_cases hμ₀ : μ₀ ∈ (pderiv 0 ψ).support
    · rw [sum_eq_single μ₀]
      · simp [μ₀, c]
      · intro μ hμ hne; have hdeg : μ 0 + μ 1 = D - 1 := by
          have := hhom (mem_support_iff.mp hμ)
          simpa [weight_apply, sum_fintype, sum_univ_two] using this
        have hμ0 : μ 0 ≠ 0 := by
          intro hz; apply hne
          ext i; fin_cases i <;> (simp [μ₀, hz]; try omega)
        simp [zero_pow hμ0]
      · intro hn; exact (hn hμ₀).elim
    · have hc0 : c = 0 := notMem_support_iff.mp hμ₀
      rw [hc0, map_zero, zero_mul]; refine sum_eq_zero fun μ hμ => ?_
      have hdeg : μ 0 + μ 1 = D - 1 := by
        have := hhom (mem_support_iff.mp hμ)
        simpa [weight_apply, sum_fintype, sum_univ_two] using this
      have hμ0 : μ 0 ≠ 0 := by
        intro hz; apply hμ₀
        convert hμ using 1
        ext i; fin_cases i <;> (simp [μ₀, hz]; try omega)
      simp [zero_pow hμ0]
  rw [hspec, hspec] at hd'
  have hform : pderiv 0 ψ = C c * ((X 0 + X 1) ^ (D - 1) + (X 0) ^ (D - 1)) := by
    have hkill := mvPoly_zmod2_add_self (C c * (X 0 : MvPoly (Fin 2) F2) ^ (D - 1))
    calc pderiv 0 ψ
        = (C c * (X 0) ^ (D - 1) + pderiv 0 ψ) + C c * (X 0) ^ (D - 1) := by
          rw [add_comm (C c * _), add_assoc, hkill, add_zero]
      _ = _ := by rw [hd', mul_add]
  rcases zmod2_eq_zero_or_one c with hc0 | hc1
  · rw [hc0, map_zero, zero_mul] at hform; exact (hp hform).elim
  · simpa [hc1] using hform

private lemma isGaTwoCocycle_swap {ψ : MvPoly (Fin 2) F2} (h : IsGaTwoCocycle ψ) :
    IsGaTwoCocycle (rename (Equiv.swap (0 : Fin 2) 1) ψ) := by
  have hren : ∀ {R : Type} [CommSemiring R] [Algebra F2 R] (a b : R),
      aeval ![a, b] (rename (Equiv.swap (0 : Fin 2) 1) ψ) = aeval ![b, a] ψ := by
    intro R _ _ a b; rw [MvPolynomial.aeval_rename]
    congr 1; ext i; fin_cases i <;> simp
  refine ⟨?_, ?_, ?_⟩
  · simp only [hren]; have hsub := congr_arg (aeval ![(X 2 : MvPoly (Fin 3) F2), X 1, X 0]) h.1
    have rew : ∀ (a b : MvPoly (Fin 3) F2), aeval ![(X 2 : MvPoly (Fin 3) F2),
          X 1, X 0] (aeval ![a, b] ψ) =
        aeval ![aeval ![X 2, X 1, X 0] a, aeval ![X 2, X 1, X 0] b] ψ := by
      intro a b; change ((aeval _).comp (aeval ![a, b])) ψ = _
      congr 1; ext i; fin_cases i <;> simp
    simp only [map_add, rew, aeval_X, cons_val_zero, cons_val_one, cons_val_two] at hsub
    simpa [add_comm] using hsub.symm
  · simp [hren, h.2.2]
  · simp [hren, h.2.1]

private lemma homog_ga_two_cocycle_pderiv1 (D : ℕ) (hD : 0 < D) {η : MvPoly (Fin 2) F2}
    (hη : η.IsHomogeneous D) (hηc : IsGaTwoCocycle η)
    (h0 : pderiv 0 η = 0) (h1 : pderiv 1 η ≠ 0) :
    ∃ s : ℕ, D = 2 ^ (s + 1) + 1 ∧ η = (X 0) ^ (2 ^ (s + 1)) * X 1 := by
  let ηs := rename (Equiv.swap (0 : Fin 2) 1) η
  have hηs : ηs.IsHomogeneous D := IsHomogeneous.rename_isHomogeneous hη
  have hp0s : pderiv 0 ηs = rename (Equiv.swap (0 : Fin 2) 1) (pderiv 1 η) := by
    simpa [ηs] using MvPolynomial.pderiv_rename (Equiv.swap (0 : Fin 2) 1).injective 1 η
  have hsw_inv : ∀ q : MvPoly (Fin 2) F2, rename (Equiv.swap (0 : Fin 2) 1)
        (rename (Equiv.swap (0 : Fin 2) 1) q) = q := by
    intro q; rw [rename_rename]
    have : (Equiv.swap (0 : Fin 2) 1 : Fin 2 → Fin 2) ∘ Equiv.swap 0 1 = id := by ext i; simp
    simp [this]
  have hp0sne : pderiv 0 ηs ≠ 0 := by
    rw [hp0s]
    intro hz; apply h1; have := congr_arg (rename (Equiv.swap (0 : Fin 2) 1)) hz
    simpa [hsw_inv] using this
  have hform_s := pderiv0_of_homog_cocycle hD hηs (isGaTwoCocycle_swap hηc) hp0sne
  have hform : pderiv 1 η = (X 0 + X 1) ^ (D - 1) + (X 1) ^ (D - 1) := by
    have := congr_arg (rename (Equiv.swap (0 : Fin 2) 1)) (hp0s.symm.trans hform_s)
    rw [hsw_inv] at this; simpa [add_comm] using this
  have hDgt1 : 1 < D := by
    by_contra hle; have hD1 : D = 1 := by omega
    rw [hD1] at hform; exact h1 (by simpa [mvPoly_zmod2_add_self] using hform)
  have hpow : ∃ k : ℕ, D - 1 = 2 ^ k := by
    by_contra hnot; have hnot' : ∀ k : ℕ, D - 1 ≠ 2 ^ k := fun k hk => hnot ⟨k, hk⟩
    obtain ⟨r, hr0, hrlt, hch⟩ := exists_odd_choose_of_not_two_pow (D - 1) (by omega) hnot'
    have hd2 := congr_arg (pderiv (1 : Fin 3)) hηc.1
    have h10 : (1 : Fin 3) ≠ 0 := fun h => nomatch h
    have h12 : (1 : Fin 3) ≠ 2 := fun h => nomatch h
    simp only [map_add, pderiv_aeval_zmod2, sum_univ_two, cons_val_zero,
      cons_val_one, pderiv_X, Pi.single_eq_same,
      Pi.single_eq_of_ne h10.symm, Pi.single_eq_of_ne h12.symm,
      mul_one, mul_zero, add_zero, zero_add, h0, map_zero, hform] at hd2
    have hsub := congr_arg (aeval ![(X 0 : MvPoly (Fin 2) F2), 0, X 1]) hd2
    have hdne : D - 1 ≠ 0 := by omega
    have hsub' : (X 0 : MvPoly (Fin 2) F2) ^ (D - 1) = (X 0 + X 1) ^ (D - 1) +
          (X 1) ^ (D - 1) := by
      simpa [zero_pow hdne] using hsub
    have hadd : ((X 0 : MvPoly (Fin 2) F2) + X 1) ^
        (D - 1) = (X 0) ^ (D - 1) + (X 1) ^ (D - 1) := by
      have h1 := congr_arg (fun q => (X 1) ^ (D - 1) + q) hsub'
      calc ((X 0 : MvPoly (Fin 2) F2) + X 1) ^ (D - 1)
          = (X 1) ^ (D - 1) + ((X 0 + X 1) ^ (D - 1) + (X 1) ^ (D - 1)) := by
            rw [add_comm ((X 0 + X 1) ^ (D - 1)), ← add_assoc, mvPoly_zmod2_add_self, zero_add]
        _ = (X 1) ^ (D - 1) + (X 0) ^ (D - 1) := h1.symm
        _ = (X 0) ^ (D - 1) + (X 1) ^ (D - 1) := add_comm _ _
    have hc := gaCob_X_pow_coeff hr0 hrlt; have hcz : gaCob (Polynomial.X ^ (D - 1)) = 0 := by
      unfold gaCob
      simp only [map_pow, Polynomial.aeval_X, hadd]; have c0 := mvPoly_zmod2_add_self
        ((X 0 : MvPoly (Fin 2) F2) ^ (D - 1))
      have c1 := mvPoly_zmod2_add_self
        ((X 1 : MvPoly (Fin 2) F2) ^ (D - 1))
      linear_combination c0 + c1
    rw [hcz, coeff_zero, hch] at hc; exact zero_ne_one hc
  obtain ⟨k, hk⟩ := hpow; have hform' : pderiv 1 η = (X 0) ^ (2 ^ k) := by
    rw [hform, hk, mvPoly_zmod2_add_pow_two_pow, add_assoc, mvPoly_zmod2_add_self, add_zero]
  have hkpos : 0 < k := by
    by_contra hk0; have hk' : k = 0 := by omega
    subst hk'; simp only [pow_zero, pow_one] at hform'
    have hc := congr_arg (coeff (single (0 : Fin 2) 1)) hform'
    rw [MvPolynomial.coeff_pderiv, X, coeff_monomial, if_pos rfl]
      at hc
    have hμ : single (0 : Fin 2) 1 + single (1 : Fin 2) 1 ∈ η.support := by
      rw [mem_support_iff]
      intro hz; simp [hz] at hc
    have he := even_of_pderiv_eq_zero h0 hμ; simp at he
  have hks : k - 1 + 1 = k := by
    rcases k with _ | k'
    · omega
    · omega
  refine ⟨k - 1, by rw [hks]; omega, ?_⟩
  rw [hks]
  set ζ := η + (X 0) ^ (2 ^ k) * X 1
  have hζ0 : pderiv 0 ζ = 0 := by
    simp only [ζ, map_add, h0, zero_add, Derivation.leibniz, smul_eq_mul,
      pderiv_X, Pi.single_eq_of_ne (fun h : (1 : Fin 2) = 0 => nomatch h),
      mul_zero, zero_add]
    have hd0 : pderiv (0 : Fin 2) ((X 0 : MvPoly (Fin 2) F2) ^ (2 ^ k)) = 0 := by
      have : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
      rw [this, Derivation.leibniz_pow, nsmul_eq_mul]
      have h2 : ((2 * 2 ^ (k - 1) : ℕ) : MvPoly (Fin 2) F2) = 0 := by
        rw [← MvPolynomial.C_eq_coe_nat]; have : ((2 * 2 ^ (k - 1) : ℕ) : F2) = 0 := by
          push_cast; have : (2 : F2) = 0 := rfl; simp [this]
        rw [this, map_zero]
      rw [h2, zero_mul]
    rw [hd0, mul_zero]
  have hζ1 : pderiv 1 ζ = 0 := by
    simp only [ζ, map_add, hform', Derivation.leibniz, smul_eq_mul, pderiv_X,
      Pi.single_eq_same, mul_one]
    have hd1 : pderiv (1 : Fin 2) ((X 0 : MvPoly (Fin 2) F2) ^ (2 ^ k)) = 0 := by
      rw [Derivation.leibniz_pow, pderiv_X,
        Pi.single_eq_of_ne (fun h : (0 : Fin 2) = 1 => nomatch h)]
      simp
    simp [hd1, mvPoly_zmod2_add_self]
  have hζh : ζ.IsHomogeneous D := by
    refine hη.add ?_
    have hD' : D = 2 ^ k + 1 := by omega
    rw [hD']
    simpa only [one_mul] using
      ((isHomogeneous_X F2 (0 : Fin 2)).pow (2 ^ k)).mul
        (isHomogeneous_X F2 (1 : Fin 2))
  have hζz : ζ = 0 := by
    by_contra hne; obtain ⟨μ, hμ⟩ := MvPolynomial.support_nonempty.mpr hne
    have he0 := even_of_pderiv_eq_zero hζ0 hμ; have he1 := even_of_pderiv_eq_zero hζ1 hμ
    have hdeg : μ 0 + μ 1 = D := by
      have := hζh (mem_support_iff.mp hμ)
      simpa [weight_apply, sum_fintype, sum_univ_two] using this
    have h2k : 2 ^ k % 2 = 0 := by
      have : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
      omega
    omega
  calc η = ζ + (X 0) ^ (2 ^ k) * X 1 := by simp [ζ, add_assoc, mvPoly_zmod2_add_self]
    _ = (X 0) ^ (2 ^ k) * X 1 := by rw [hζz, zero_add]

/-- Classification of homogeneous additive 2-cocycles over `ZMod 2` (Lazard, 1955). -/
private lemma homog_ga_two_cocycle : ∀ D : ℕ, 0 < D → ∀ ψ : MvPoly (Fin 2) F2,
      ψ.IsHomogeneous D → IsGaTwoCocycle ψ →
      ∃ (h : F2[X]) (opt : Option (ℕ × ℕ)), h.eval 0 = 0 ∧ (∀ p ∈ opt, p.1 ≤ p.2) ∧
        ψ = gaCob h + match opt with
          | none => 0
          | some (a, b) => (X 0) ^ (2 ^ a) * (X 1) ^ (2 ^ b)
  | D, hD, ψ, hψ, hcoc => by
    have pderiv1_case := @homog_ga_two_cocycle_pderiv1 D hD
    by_cases hp0 : pderiv 0 ψ = 0
    · by_cases hp1 : pderiv 1 ψ = 0
      · by_cases hψ0 : ψ = 0
        · exact ⟨0, none, by simp, by simp, by simp [hψ0, gaCob_zero]⟩
        · obtain ⟨ψ', rfl⟩ := exists_sq_of_pderiv_zero hp0 hp1; have hDeven : D % 2 = 0 := by
            obtain ⟨μ, hμ⟩ := MvPolynomial.support_nonempty.mpr hψ0
            have he0 := even_of_pderiv_eq_zero hp0 hμ; have he1 := even_of_pderiv_eq_zero hp1 hμ
            have hdeg : μ 0 + μ 1 = D := by
              have := hψ (mem_support_iff.mp hμ)
              simpa [weight_apply, sum_fintype, sum_univ_two] using this
            omega
          have hD' : 0 < D / 2 := by omega
          have hD'lt : D / 2 < D := by omega
          have hψ'h : ψ'.IsHomogeneous (D / 2) := by
            intro μ hμ; have h2 : coeff (μ + μ) (ψ' ^ 2) = coeff μ ψ' := by
              conv_lhs => rw [ψ'.as_sum]
              have hsq : ∀ (s : Finset (Fin 2 →₀ ℕ)), (∑ ν ∈ s, monomial ν (coeff ν ψ')) ^ 2 =
                  ∑ ν ∈ s, monomial (ν + ν) (coeff ν ψ') := by
                intro s
                induction s using Finset.induction_on with
                | empty => simp
                | @insert a s ha ih =>
                  rw [sum_insert ha, sum_insert ha, ← ih]; have := mvPoly_zmod2_add_pow_two_pow
                    (monomial a (coeff a ψ'))
                    (∑ ν ∈ s, monomial ν (coeff ν ψ')) 1
                  simp only [pow_one] at this; rw [this, sq, monomial_mul]
                  have hc := zmod2_pow_two_pow (coeff a ψ') 1
                  simp only [pow_one, sq] at hc; rw [hc]
              rw [hsq, coeff_sum, sum_eq_single μ]
              · simp
              · intro ν _ hν; rw [coeff_monomial, if_neg]
                intro heq; apply hν; ext i
                have := congr_arg (fun f : Fin 2 →₀ ℕ => f i) heq
                simp at this; omega
              · intro hn; exact (hn (mem_support_iff.mpr hμ)).elim
            have hdeg := hψ (by rw [h2]; exact hμ)
            have hw : ∀ ν : Fin 2 →₀ ℕ, (Finsupp.weight 1) ν = ν 0 + ν 1 := fun ν => by
              simp [weight_apply, sum_fintype, sum_univ_two]
            rw [hw] at hdeg ⊢; simp only [Finsupp.coe_add, Pi.add_apply] at hdeg; omega
          have hψ'c : IsGaTwoCocycle ψ' := by
            have sq_inj : ∀ {R : Type} [CommRing R] [IsReduced R] [CharP R 2] {x y : R},
                x ^ 2 = y ^ 2 → x = y := by
              intro R _ _ _ x y h; have : (x + y) ^ 2 = 0 := by
                have : Fact (Nat.Prime 2) := ⟨prime_two⟩
                rw [add_pow_char x y, h, CharTwo.add_self_eq_zero]
              exact CharTwo.add_eq_zero.mp (eq_zero_of_pow_eq_zero this)
            have : CharP (MvPoly (Fin 3) F2) 2 := charP_mvPoly_zmod2 (Fin 3)
            have : CharP (F2[X]) 2 := Polynomial.charP; have : Fact (Nat.Prime 2) := ⟨prime_two⟩
            refine ⟨sq_inj ?_, sq_inj ?_, sq_inj ?_⟩
            · simpa only [map_pow, add_pow_char] using hcoc.1
            · rw [← map_pow, hcoc.2.1, zero_pow (by norm_num)]
            · rw [← map_pow, hcoc.2.2, zero_pow (by norm_num)]
          obtain ⟨h', opt', hh'0, hopt', heq'⟩ := homog_ga_two_cocycle (D / 2) hD' ψ' hψ'h hψ'c
          let hsq : F2[X] := h'.comp (Polynomial.X ^ 2)
          have hcob_sq : (gaCob h') ^ 2 = gaCob hsq := by
            have hf : ∀ p : F2[X], (gaCob p) ^ 2 = gaCob (p.comp (Polynomial.X ^ 2)) := by
              intro p
              induction p using Polynomial.induction_on' with
              | add a b ha hb =>
                have := mvPoly_zmod2_add_pow_two_pow (gaCob a) (gaCob b) 1
                simp only [pow_one] at this; rw [gaCob_add, this, ha, hb, add_comp, gaCob_add]
              | monomial i c =>
                rcases zmod2_eq_zero_or_one c with rfl | rfl
                · simp [gaCob_zero]
                · simp only [Polynomial.monomial_one_right_eq_X_pow, Polynomial.X_pow_comp,
                    ← pow_mul, mul_comm 2 i, gaCob, map_pow, Polynomial.aeval_X]
                  have h1 := mvPoly_zmod2_add_pow_two_pow
                    (((X 0 : MvPoly (Fin 2) F2) + X 1) ^ i + (X 0) ^ i) ((X 1) ^ i) 1
                  have h2 := mvPoly_zmod2_add_pow_two_pow
                    (((X 0 : MvPoly (Fin 2) F2) + X 1) ^ i)
                    ((X 0) ^ i) 1
                  simp only [pow_one] at h1 h2; rw [h1, h2, ← pow_mul, ← pow_mul, ← pow_mul]
            exact hf h'
          cases opt' with
          | none =>
            refine ⟨hsq, none, by simp [hsq, eval_comp, hh'0], by simp, ?_⟩
            rw [heq', add_zero, hcob_sq, add_zero]
          | some ab =>
            refine ⟨hsq, some (ab.1 + 1, ab.2 + 1), by simp [hsq, eval_comp, hh'0],
              by rintro p ⟨rfl⟩; have := hopt' ab rfl; omega, ?_⟩
            have hadd := mvPoly_zmod2_add_pow_two_pow (gaCob h')
              ((X 0) ^ (2 ^ ab.1) * (X 1) ^ (2 ^ ab.2)) 1
            simp only [pow_one] at hadd
            rw [heq', hadd, hcob_sq, mul_pow, ← pow_mul, ← pow_mul, ← pow_succ, ← pow_succ]
      · obtain ⟨s, rfl, hη⟩ := pderiv1_case hψ hcoc hp0 hp1
        refine ⟨Polynomial.X ^ (2 ^ (s + 1) + 1), some (0, s + 1), by simp, by simp, ?_⟩
        dsimp only; rw [hη, gaCob_two_pow_add (s + 1) (by omega), pow_zero, pow_one]
        simp [add_assoc, mvPoly_zmod2_add_self]
    · have hform := pderiv0_of_homog_cocycle hD hψ hcoc hp0
      by_cases hodd : D % 2 = 1
      · have hDgt1 : 1 < D := by
          by_contra hle; have hD1 : D = 1 := by omega
          rw [hD1] at hform; exact hp0 (by simpa [mvPoly_zmod2_add_self] using hform)
        let η := ψ + gaCob (Polynomial.X ^ D)
        have hηh : η.IsHomogeneous D := hψ.add (gaCob_X_pow_homog D)
        have hηc : IsGaTwoCocycle η :=
          isGaTwoCocycle_add hcoc (isGaTwoCocycle_gaCob _ (by simp [zero_pow hD.ne']))
        have hη0 : pderiv 0 η = 0 := by
          have hd : (D : F2) = 1 := by
            have : D = 2 * (D / 2) + 1 := by omega
            rw [this]; push_cast; have : (2 : F2) = 0 := rfl; simp [this]
          have hcob0 : pderiv 0 (gaCob (Polynomial.X ^ D)) =
              (X 0 + X 1) ^ (D - 1) + (X 0) ^ (D - 1) := by
            have hgx : gaCob (Polynomial.X ^ D) = (X 0 + X 1) ^ D + (X 0) ^ D + (X 1) ^ D := by
              simp [gaCob]
            have h10 : (1 : Fin 2) ≠ 0 := fun h => nomatch h
            have hd' : ((D : ℕ) : MvPoly (Fin 2) F2) = 1 := by
              rw [← MvPolynomial.C_eq_coe_nat, hd, map_one]
            rw [hgx, map_add, map_add, Derivation.leibniz_pow, Derivation.leibniz_pow,
              Derivation.leibniz_pow, map_add]
            simp [pderiv_X, nsmul_eq_mul, hd']
          simp [η, map_add, hform, hcob0, mvPoly_zmod2_add_self]
        by_cases hη1 : pderiv 1 η = 0
        · have hηz : η = 0 := by
            by_contra hne; obtain ⟨μ, hμ⟩ := MvPolynomial.support_nonempty.mpr hne
            have he0 := even_of_pderiv_eq_zero hη0 hμ; have he1 := even_of_pderiv_eq_zero hη1 hμ
            have hdeg : μ 0 + μ 1 = D := by
              have := hηh (mem_support_iff.mp hμ)
              simpa [weight_apply, sum_fintype, sum_univ_two] using this
            omega
          refine ⟨Polynomial.X ^ D, none, by simp [zero_pow hD.ne'], by simp, ?_⟩
          have : ψ = gaCob (Polynomial.X ^ D) := by
            calc ψ = η + gaCob (Polynomial.X ^ D) := by simp [η, add_assoc, mvPoly_zmod2_add_self]
              _ = gaCob (Polynomial.X ^ D) := by rw [hηz, zero_add]
          simp [this]
        · obtain ⟨s, hDs, hηeq⟩ := pderiv1_case hηh hηc hη0 hη1
          refine ⟨0, some (0, s + 1), by simp, by simp, ?_⟩
          dsimp only; rw [gaCob_zero, zero_add, pow_zero, pow_one]
          calc ψ = η + gaCob (Polynomial.X ^ D) := by simp [η, add_assoc, mvPoly_zmod2_add_self]
            _ = (X 0) ^ (2 ^ (s + 1)) * X 1 +
                gaCob (Polynomial.X ^ (2 ^ (s + 1) + 1)) := by rw [hηeq, hDs]
            _ = X 0 * (X 1) ^ (2 ^ (s + 1)) := by
              rw [gaCob_two_pow_add (s + 1) (by omega), ← add_assoc, mvPoly_zmod2_add_self,
                zero_add]
      · by_cases hD2 : D = 2
        · subst hD2; simp only [Nat.add_one_sub_one, pow_one] at hform
          have hform' : pderiv 0 ψ = X 1 := by
            rw [hform, add_comm (X 0), add_assoc, mvPoly_zmod2_add_self, add_zero]
          let η := ψ + X 0 * X 1
          have hη0 : pderiv 0 η = 0 := by
            simp [η, map_add, hform', Derivation.leibniz, pderiv_X, mvPoly_zmod2_add_self]
          have hηh : η.IsHomogeneous 2 := hψ.add ((isHomogeneous_X F2 0).mul
              (isHomogeneous_X F2 1))
          have hηc : IsGaTwoCocycle η := by
            refine isGaTwoCocycle_add hcoc ?_
            simpa using isGaTwoCocycle_two_pow_mul 0 0
          have hη1 : pderiv 1 η = 0 := by
            by_contra hne; obtain ⟨s, hDs, _⟩ := pderiv1_case hηh hηc hη0 hne
            have : 2 ≤ 2 ^ (s + 1) := by
              calc 2 = 2 ^ 1 := rfl
                _ ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
          have hηz : η = 0 := by
            ext μ
            rw [coeff_zero]; by_contra hne
            have hμ : μ ∈ η.support := mem_support_iff.mpr hne
            have he0 := even_of_pderiv_eq_zero hη0 hμ; have he1 := even_of_pderiv_eq_zero hη1 hμ
            have hdeg : μ 0 + μ 1 = 2 := by
              have := hηh hne; simpa [weight_apply, sum_fintype, sum_univ_two] using this
            rcases (by omega : (μ 0 = 2 ∧ μ 1 = 0) ∨ (μ 0 = 0 ∧ μ 1 = 2)) with ⟨a0, a1⟩ | ⟨a0, a1⟩
            · have hmu : μ = single 0 2 := by ext i; fin_cases i <;> simp [a0, a1]
              have hc := congr_arg (fun p => p.coeff 2) hηc.2.1
              conv_lhs at hc => rw [η.as_sum]
              simp only [map_sum, aeval_monomial, finsetSum_coeff, Polynomial.coeff_zero] at hc
              have hev : ∀ ν : Fin 2 →₀ ℕ, (algebraMap F2 (F2[X]) (coeff ν η) *
                    ν.prod fun i k => (![Polynomial.X, (0 : F2[X])] i) ^ k) =
                  Polynomial.C (coeff ν η) *
                    (Polynomial.X ^ (ν 0) * (0 : F2[X]) ^ (ν 1)) := fun ν => by
                rw [prod_fintype _ _ (fun _ => pow_zero _), prod_univ_two]; rfl
              simp_rw [hev] at hc
              rw [sum_eq_single μ] at hc
              · exact hne (by simpa [a0, a1, hmu] using hc)
              · intro ν hν hνμ; have hd : ν 0 + ν 1 = 2 := by
                  have := hηh (mem_support_iff.mp hν)
                  simpa [weight_apply, sum_fintype, sum_univ_two] using this
                have hν1 : ν 1 ≠ 0 := by
                  intro hz; apply hνμ; ext i; fin_cases i <;> (simp [a0, a1, hz]; try omega)
                simp [zero_pow hν1]
              · intro hn; exact (hn hμ).elim
            · have hmu : μ = single 1 2 := by ext i; fin_cases i <;> simp [a0, a1]
              have hc := congr_arg (fun p => p.coeff 2) hηc.2.2
              conv_lhs at hc => rw [η.as_sum]
              simp only [map_sum, aeval_monomial, finsetSum_coeff, Polynomial.coeff_zero] at hc
              have hev : ∀ ν : Fin 2 →₀ ℕ, (algebraMap F2 (F2[X]) (coeff ν η) *
                    ν.prod fun i k => (![(0 : F2[X]), Polynomial.X] i) ^ k) =
                  Polynomial.C (coeff ν η) *
                    ((0 : F2[X]) ^ (ν 0) * Polynomial.X ^ (ν 1)) := fun ν => by
                rw [prod_fintype _ _ (fun _ => pow_zero _), prod_univ_two]; rfl
              simp_rw [hev] at hc
              rw [sum_eq_single μ] at hc
              · exact hne (by simpa [a0, a1, hmu] using hc)
              · intro ν hν hνμ; have hd : ν 0 + ν 1 = 2 := by
                  have := hηh (mem_support_iff.mp hν)
                  simpa [weight_apply, sum_fintype, sum_univ_two] using this
                have hν0 : ν 0 ≠ 0 := by
                  intro hz; apply hνμ; ext i; fin_cases i <;> (simp [a0, a1, hz]; try omega)
                simp [zero_pow hν0]
              · intro hn; exact (hn hμ).elim
          refine ⟨0, some (0, 0), by simp, by simp, ?_⟩
          simp only [gaCob_zero, zero_add, pow_zero, pow_one]
          calc ψ = η + X 0 * X 1 := by simp [η, add_assoc, mvPoly_zmod2_add_self]
            _ = X 0 * X 1 := by rw [hηz, zero_add]
        · exfalso
          have hDge4 : 4 ≤ D := by omega
          set μ : Fin 2 →₀ ℕ := single 0 1 + single 1 (D - 2)
          have hcl := congr_arg (coeff μ) hform; rw [MvPolynomial.coeff_pderiv] at hcl
          have h2 : (μ 0 + 1 : F2) = 0 := by simp [μ]; rfl
          rw [h2, mul_zero] at hcl
          have hcr : coeff μ (((X 0 : MvPoly (Fin 2) F2) + X 1) ^ (D - 1) +
                (X 0) ^ (D - 1)) = 1 := by
            have hc := gaCob_X_pow_coeff (D := D - 1) (s := 1) (by omega) (by omega)
            have hsub : D - 1 - 1 = D - 2 := by omega
            rw [hsub] at hc
            unfold gaCob at hc
            simp only [map_pow, Polynomial.aeval_X, coeff_add] at hc
            have h1 : coeff μ ((X 1 : MvPoly (Fin 2) F2) ^ (D - 1)) = 0 := by
              rw [X_pow_eq_monomial, coeff_monomial, if_neg]
              intro heq; have := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) heq; simp [μ] at this
            rw [h1, add_zero, Nat.choose_one_right] at hc
            have hodd' : ((D - 1 : ℕ) : F2) = 1 := by
              have : D - 1 = 2 * (D / 2 - 1) + 1 := by omega
              rw [this]; push_cast; have : (2 : F2) = 0 := rfl; simp [this]
            rw [hodd'] at hc
            have hμeq : single (0 : Fin 2) 1 + single 1 (D - 1 - 1) = μ := by
              rw [show D - 1 - 1 = D - 2 by omega]
            exact hμeq ▸ hc
          rw [hcr] at hcl; exact zero_ne_one hcl

/-- Full Lazard decomposition of normalized additive 2-cocycles over `ZMod 2`: every cocycle is
a coboundary plus a finite sum of `X 0 ^ (2 ^ a) * X 1 ^ (2 ^ b)` with `a ≤ b`. -/
private lemma ga_two_cocycle_decomp : ∀ n : ℕ, ∀ φ : MvPoly (Fin 2) F2,
      φ.totalDegree ≤ n → IsGaTwoCocycle φ →
      ∃ (h : F2[X]) (S : Finset (ℕ × ℕ)), h.eval 0 = 0 ∧ (∀ p ∈ S, p.1 ≤ p.2) ∧
        φ = gaCob h + ∑ p ∈ S, (X 0) ^ (2 ^ p.1) * (X 1) ^ (2 ^ p.2)
  | n, φ, hdeg, hcoc => by
    classical
    by_cases hφ0 : φ = 0
    · exact ⟨0, ∅, by simp, by simp, by simp [hφ0, gaCob_zero]⟩
    · set D := φ.totalDegree
      have hφev0 : eval 0 φ = 0 := by
        have := congr_arg (Polynomial.eval 0) hcoc.2.1
        have hcomp : Polynomial.eval 0 (aeval ![Polynomial.X, (0 : F2[X])] φ) = eval 0 φ := by
          have hg : ∀ r : MvPoly (Fin 2) F2,
              Polynomial.eval 0 (aeval ![Polynomial.X, (0 : F2[X])] r) = eval 0 r := fun r => by
            induction r using MvPolynomial.induction_on with
            | C c => simp
            | add p q hp hq => simp [hp, hq]
            | mul_X p i ih => fin_cases i <;> simp [ih]
          exact hg φ
        simpa [hcomp] using this
      have hDpos : 0 < D := totalDegree_pos_of_eval_zero hφ0 hφev0
      let ψ := homogeneousComponent D φ
      have hψh : ψ.IsHomogeneous D := MvPolynomial.homogeneousComponent_isHomogeneous D φ
      have hlin_hom : ∀ {σ : Type} (f : Fin 2 → MvPoly σ F2), (∀ i, (f i).IsHomogeneous 1) →
          homogeneousComponent D (aeval f φ) = aeval f ψ := by
        intro σ f hf
        conv_lhs => rw [φ.as_sum]
        conv_rhs => rw [ψ.as_sum]
        simp only [map_sum]
        have hmon : ∀ μ : Fin 2 →₀ ℕ, (aeval f (monomial μ (coeff μ φ))).IsHomogeneous
              (μ 0 + μ 1) := by
          intro μ; rw [aeval_monomial, prod_fintype _ _ (fun _ => pow_zero _), prod_univ_two]
          change (C (coeff μ φ) * (f 0 ^ μ 0 * f 1 ^ μ 1)).IsHomogeneous (μ 0 + μ 1)
          have h0 := (hf 0).pow (μ 0); have h1 := (hf 1).pow (μ 1)
          rw [one_mul] at h0 h1; exact (h0.mul h1).C_mul (coeff μ φ)
        have hsupp : ψ.support ⊆ φ.support := by
          intro μ hμ; rw [mem_support_iff] at hμ ⊢
          intro hz; apply hμ
          simp [ψ, MvPolynomial.coeff_homogeneousComponent, hz]
        rw [sum_subset hsupp]
        · refine sum_congr rfl fun μ hμ => ?_
          have hdegμ : Finsupp.degree μ = μ 0 + μ 1 := by
            rw [Finsupp.degree_eq_weight_one, weight_apply,
              sum_fintype _ _ (fun _ => zero_mul _), sum_univ_two]
            simp
          by_cases hd : μ 0 + μ 1 = D
          · rw [MvPolynomial.homogeneousComponent_of_mem (hmon μ), if_pos hd.symm]
            simp [ψ, MvPolynomial.coeff_homogeneousComponent, hdegμ, hd]
          · rw [MvPolynomial.homogeneousComponent_of_mem (hmon μ), if_neg (Ne.symm hd),
              MvPolynomial.coeff_homogeneousComponent, if_neg (by omega),
              monomial_zero, map_zero]
        · intro μ _ hμ; rw [notMem_support_iff.mp hμ, monomial_zero, map_zero]
      have hψc : IsGaTwoCocycle ψ := by
        refine ⟨?_, ?_, ?_⟩
        · have hc := congr_arg (homogeneousComponent D) hcoc.1; simp only [map_add] at hc
          rw [hlin_hom _ (fun i => by fin_cases i <;> exact isHomogeneous_X _ _),
            hlin_hom _ (fun i => by
              fin_cases i
              · exact (isHomogeneous_X _ 0).add (isHomogeneous_X _ 1)
              · exact isHomogeneous_X _ 2),
            hlin_hom _ (fun i => by fin_cases i <;> exact isHomogeneous_X _ _),
            hlin_hom _ (fun i => by
              fin_cases i
              · exact isHomogeneous_X _ 0
              · exact (isHomogeneous_X _ 1).add (isHomogeneous_X _ 2))]
            at hc
          exact hc
        · have hc := congr_arg (fun p : F2[X] => p.coeff D) hcoc.2.1
          have hrew : ∀ q : MvPoly (Fin 2) F2, (aeval ![Polynomial.X, (0 : F2[X])] q).coeff D =
              coeff (single 0 D) q := by
            intro q
            have hm0 : ∀ (r : MvPoly (Fin 2) F2) (μ : Fin 2 →₀ ℕ),
                aeval ![Polynomial.X, (0 : F2[X])]
                  (monomial μ (coeff μ r)) =
                Polynomial.C (coeff μ r) *
                  (Polynomial.X ^ μ 0 * (0 : F2[X]) ^ μ 1) := fun r μ => by
              rw [aeval_monomial, prod_fintype _ _ (fun _ => pow_zero _), prod_univ_two]; rfl
            conv_lhs => rw [q.as_sum]
            simp only [map_sum, hm0, finsetSum_coeff]
            by_cases hm : single 0 D ∈ q.support
            · rw [sum_eq_single (single 0 D)]
              · simp
              · intro μ _ hμ
                by_cases h1 : μ 1 = 0
                · have h0 : μ 0 ≠ D := by intro h0; apply hμ; ext i; fin_cases i <;> simp [h0, h1]
                  simp [h1, Ne.symm h0]
                · simp [zero_pow h1]
              · intro hn; exact (hn hm).elim
            · rw [notMem_support_iff.mp hm]; refine sum_eq_zero fun μ hμ => ?_
              by_cases h1 : μ 1 = 0
              · have h0 : μ 0 ≠ D := by
                  intro h0; apply hm; convert hμ using 1; ext i; fin_cases i <;> simp [h0, h1]
                simp [h1, Ne.symm h0]
              · simp [zero_pow h1]
          rw [hrew, Polynomial.coeff_zero] at hc; ext m; rw [Polynomial.coeff_zero]
          have hm0 : ∀ μ : Fin 2 →₀ ℕ, aeval ![Polynomial.X, (0 : F2[X])]
                (monomial μ (coeff μ ψ)) =
              Polynomial.C (coeff μ ψ) * (Polynomial.X ^ μ 0 * (0 : F2[X]) ^ μ 1) := fun μ => by
            rw [aeval_monomial, prod_fintype _ _ (fun _ => pow_zero _), prod_univ_two]; rfl
          conv_lhs => rw [ψ.as_sum]
          simp only [map_sum, hm0, finsetSum_coeff]; refine sum_eq_zero fun μ hμ => ?_
          by_cases h1 : μ 1 = 0
          · have hdegμ : μ 0 = D := by
              have := hψh (mem_support_iff.mp hμ)
              simpa [weight_apply, sum_fintype, sum_univ_two, h1] using this
            have hmu : μ = single 0 D := by ext i; fin_cases i <;> simp [hdegμ, h1]
            exfalso; apply mem_support_iff.mp hμ
            rw [hmu]; simp [ψ, MvPolynomial.coeff_homogeneousComponent, hc]
          · simp [zero_pow h1]
        · have hc := congr_arg (fun p : F2[X] => p.coeff D) hcoc.2.2
          have hrew : ∀ q : MvPoly (Fin 2) F2, (aeval ![(0 : F2[X]), Polynomial.X] q).coeff D =
              coeff (single 1 D) q := by
            intro q
            have hm1 : ∀ (r : MvPoly (Fin 2) F2) (μ : Fin 2 →₀ ℕ),
                aeval ![(0 : F2[X]), Polynomial.X]
                  (monomial μ (coeff μ r)) =
                Polynomial.C (coeff μ r) *
                  ((0 : F2[X]) ^ μ 0 * Polynomial.X ^ μ 1) := fun r μ => by
              rw [aeval_monomial, prod_fintype _ _ (fun _ => pow_zero _), prod_univ_two]; rfl
            conv_lhs => rw [q.as_sum]
            simp only [map_sum, hm1, finsetSum_coeff]
            by_cases hm : single 1 D ∈ q.support
            · rw [sum_eq_single (single 1 D)]
              · simp
              · intro μ _ hμ
                by_cases h0 : μ 0 = 0
                · have h1 : μ 1 ≠ D := by intro h1; apply hμ; ext i; fin_cases i <;> simp [h0, h1]
                  simp [h0, Ne.symm h1]
                · simp [zero_pow h0]
              · intro hn; exact (hn hm).elim
            · rw [notMem_support_iff.mp hm]; refine sum_eq_zero fun μ hμ => ?_
              by_cases h0 : μ 0 = 0
              · have h1 : μ 1 ≠ D := by
                  intro h1; apply hm; convert hμ using 1; ext i; fin_cases i <;> simp [h0, h1]
                simp [h0, Ne.symm h1]
              · simp [zero_pow h0]
          rw [hrew, Polynomial.coeff_zero] at hc; ext m; rw [Polynomial.coeff_zero]
          have hm1 : ∀ μ : Fin 2 →₀ ℕ, aeval ![(0 : F2[X]), Polynomial.X]
                (monomial μ (coeff μ ψ)) =
              Polynomial.C (coeff μ ψ) * ((0 : F2[X]) ^ μ 0 * Polynomial.X ^ μ 1) := fun μ => by
            rw [aeval_monomial, prod_fintype _ _ (fun _ => pow_zero _), prod_univ_two]; rfl
          conv_lhs => rw [ψ.as_sum]
          simp only [map_sum, hm1, finsetSum_coeff]; refine sum_eq_zero fun μ hμ => ?_
          by_cases h0 : μ 0 = 0
          · have hdegμ : μ 1 = D := by
              have := hψh (mem_support_iff.mp hμ)
              simpa [weight_apply, sum_fintype, sum_univ_two, h0] using this
            have hmu : μ = single 1 D := by ext i; fin_cases i <;> simp [hdegμ, h0]
            exfalso; apply mem_support_iff.mp hμ
            rw [hmu]; simp [ψ, MvPolynomial.coeff_homogeneousComponent, hc]
          · simp [zero_pow h0]
      obtain ⟨h₁, opt, hh₁0, hopt, hψeq⟩ := homog_ga_two_cocycle D hDpos ψ hψh hψc
      let φ' := φ + ψ
      have hφ'lt : φ'.totalDegree < D := by
        rw [totalDegree]; rw [Finset.sup_lt_iff hDpos]
        intro μ hμ; rw [mem_support_iff] at hμ
        simp only [φ', ψ, coeff_add, MvPolynomial.coeff_homogeneousComponent] at hμ
        have hsum : (μ.sum fun _ e => e) = ∑ i ∈ μ.support, μ i := rfl
        split_ifs at hμ with hd
        · exact (hμ (zmod2_add_self _)).elim
        · have hμ' : μ ∈ φ.support := mem_support_iff.mpr (by simpa using hμ)
          have hle : Finsupp.degree μ ≤ D := MvPolynomial.le_totalDegree hμ'
          exact lt_of_le_of_ne hle hd
      have hn : 0 < n := lt_of_lt_of_le hDpos hdeg
      obtain ⟨h₂, S₂, hh₂0, hS₂, hφ'eq⟩ :=
        ga_two_cocycle_decomp (n - 1) φ' (by omega) (isGaTwoCocycle_add hcoc hψc)
      have hφ_split : φ = φ' + ψ := by simp [φ', add_assoc, mvPoly_zmod2_add_self]
      cases opt with
      | none =>
        refine ⟨h₂ + h₁, S₂, by simp [hh₂0, hh₁0], hS₂, ?_⟩
        rw [hφ_split, hφ'eq, hψeq, add_zero, gaCob_add]; abel
      | some ab =>
        by_cases hab : ab ∈ S₂
        · refine ⟨h₂ + h₁, S₂.erase ab, by simp [hh₂0, hh₁0],
            fun p hp => hS₂ p (Finset.mem_of_mem_erase hp), ?_⟩
          rw [hφ_split, hφ'eq, hψeq, gaCob_add, ← add_sum_erase _ _ hab]
          set t := (X 0 : MvPoly (Fin 2) F2) ^ (2 ^ ab.1) * (X 1) ^ (2 ^ ab.2)
          have ht := mvPoly_zmod2_add_self t
          calc gaCob h₂ + (t + ∑ x ∈ S₂.erase ab,
                (X 0) ^ (2 ^ x.1) * (X 1) ^ (2 ^ x.2)) + (gaCob h₁ + t)
              = gaCob h₂ + gaCob h₁ + ∑ x ∈ S₂.erase ab,
                (X 0) ^ (2 ^ x.1) * (X 1) ^ (2 ^ x.2) + (t + t) := by
                abel
            _ = _ := by rw [ht, add_zero]
        · refine ⟨h₂ + h₁, insert ab S₂, by simp [hh₂0, hh₁0], fun p hp => by
              rcases mem_insert.mp hp with rfl | hp'
              · exact hopt p rfl
              · exact hS₂ p hp', ?_⟩
          rw [hφ_split, hφ'eq, hψeq, gaCob_add, sum_insert hab]; abel

/-- Shuffle-functional obstruction in `H^3(G_a, G_a)` over `ZMod 2`: the sum of the coefficients
of all permutations of `(2^r, 2^s, 2^t)` vanishes on every additive 3-coboundary. -/
private lemma ga_three_coboundary_shuffle (α : MvPoly (Fin 2) F2)
    (r s t : ℕ) (M : ℕ) (hr : r < M) (hs : s < M) (ht : t < M) :
    let δ : MvPoly (Fin 3) F2 := aeval ![X 0, X 1] α + aeval ![X 0 + X 1, X 2] α +
      aeval ![X 1, X 2] α +
      aeval ![X 0, X 1 + X 2] α
    let m0 : Fin M →₀ ℕ := single ⟨r, hr⟩ 1 + single ⟨s, hs⟩ 1 + single ⟨t, ht⟩ 1
    let triples : Finset (Fin M × Fin M × Fin M) := univ.filter fun p =>
        single p.1 1 + single p.2.1 1 + single p.2.2 1 = m0
    ∑ p ∈ triples, coeff
      (single 0 (2 ^ p.1.1) + single 1 (2 ^ p.2.1.1) + single 2 (2 ^ p.2.2.1)) δ = 0 := by
  intro δ m0 triples; have h2even : ∀ a : ℕ, (Nat.choose (2 ^ a + 2 ^ a) (2 ^ a) : F2) = 0 := by
    intro a
    have hpoly : ((Polynomial.X + 1 : F2[X]) ^ (2 ^ (a + 1))).coeff (2 ^ a) =
        (Polynomial.X ^ (2 ^ (a + 1)) + 1 : F2[X]).coeff (2 ^ a) := by
      congr 1; simpa using poly_zmod2_add_pow_two_pow Polynomial.X 1 (a + 1)
    have htwo : 2 ^ (a + 1) = 2 ^ a + 2 ^ a := by rw [pow_succ]; ring
    rw [Polynomial.coeff_X_add_one_pow, htwo] at hpoly
    rw [hpoly, Polynomial.coeff_add, coeff_X_pow, Polynomial.coeff_one]
    have hpos : 0 < 2 ^ a := by positivity
    rw [if_neg (by omega), if_neg (by omega), add_zero]
  have inv_sum : ∀ {α' : Type} [DecidableEq α'] (S : Finset α') (σ : α' → α') (g : α' → F2),
      (∀ x ∈ S, σ x ∈ S) → (∀ x ∈ S, σ (σ x) = x) →
      (∀ x ∈ S, g (σ x) = g x) → (∀ x ∈ S, σ x = x → g x = 0) →
      ∑ x ∈ S, g x = 0 := by
    intro α' _ S σ g hmem hinv hgsym hgfix
    classical
    let S₁ := S.filter fun x => σ x ≠ x
    have hrest : ∑ x ∈ S, g x = ∑ x ∈ S₁, g x := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun x => σ x ≠ x)]
      have hz : ∑ x ∈ S.filter (fun x => ¬ σ x ≠ x), g x = 0 := sum_eq_zero fun x hx => by
          rw [mem_filter, not_not] at hx; exact hgfix x hx.1 hx.2
      rw [hz, add_zero]
    rw [hrest]
    induction hcard : S₁.card using Nat.strong_induction_on generalizing S₁ with
    | h k ih =>
      by_cases hem : S₁ = ∅
      · simp [hem]
      · obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hem
        have gen : ∀ (T : Finset α'), (∀ y ∈ T, σ y ∈ T) → (∀ y ∈ T, σ (σ y) = y) →
            (∀ y ∈ T, σ y ≠ y) → (∀ y ∈ T, g (σ y) = g y) → ∑ y ∈ T, g y = 0 := by
          intro T; refine T.strongInductionOn fun T ihT hTm hTi hTf hTg => ?_
          by_cases hTe : T = ∅
          · simp [hTe]
          · obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.mpr hTe
            let T' := (T.erase y).erase (σ y)
            have hsub : T' ⊂ T := Finset.ssubset_iff_subset_ne.mpr
              ⟨fun z hz => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz), fun he => by
                 have : y ∈ T' := he ▸ hy
                 simp [T'] at this⟩
            have hsy : σ y ∈ T.erase y := mem_erase.mpr ⟨hTf y hy, hTm y hy⟩
            rw [← add_sum_erase _ _ hy, ← add_sum_erase _ _ hsy,
              hTg y hy, ← add_assoc, zmod2_add_self, zero_add]
            refine ihT T' hsub (fun z hz => ?_) (fun z hz => hTi z (hsub.1 hz))
              (fun z hz => hTf z (hsub.1 hz)) (fun z hz => hTg z (hsub.1 hz))
            have hz1 : z ≠ σ y := (mem_erase.mp hz).1
            have hz2 : z ≠ y := (mem_erase.mp (Finset.mem_of_mem_erase hz)).1
            have hzT : z ∈ T := hsub.1 hz
            refine mem_erase.mpr ⟨fun he => hz2 ?_, mem_erase.mpr ⟨fun he => hz1 ?_, hTm z hzT⟩⟩
            · rw [← hTi z hzT, he, hTi y hy]
            · rw [← hTi z hzT, he]
        exact gen S₁ (fun y hy => by
            obtain ⟨hyS, hyne⟩ := mem_filter.mp hy
            refine mem_filter.mpr ⟨hmem y hyS, fun he => hyne ?_⟩
            have := congr_arg σ he; rwa [hinv y hyS] at this)
          (fun y hy => hinv y (mem_filter.mp hy).1)
          (fun y hy => (mem_filter.mp hy).2)
          (fun y hy => hgsym y (mem_filter.mp hy).1)
  have mon_case : ∀ (a b : ℕ), let δm : MvPoly (Fin 3) F2 := (X 0) ^ a * (X 1) ^ b +
        (X 0 + X 1) ^ a * (X 2) ^ b +
        (X 1) ^ a * (X 2) ^ b +
        (X 0) ^ a * (X 1 + X 2) ^ b
      ∑ p ∈ triples, coeff
        (single 0 (2 ^ p.1.1) + single 1 (2 ^ p.2.1.1) + single 2 (2 ^ p.2.2.1)) δm = 0 := by
    intro a b δm
    let ν : Fin M × Fin M × Fin M → (Fin 3 →₀ ℕ) := fun p =>
      single 0 (2 ^ p.1.1) + single 1 (2 ^ p.2.1.1) + single 2 (2 ^ p.2.2.1)
    have hpos : ∀ p : Fin M × Fin M × Fin M, ∀ i : Fin 3, 0 < ν p i := by
      intro p i; fin_cases i <;> simp [ν]
    have h01 : ∀ p, coeff (ν p) ((X 0 : MvPoly (Fin 3) F2) ^ a * (X 1) ^ b) = 0 := by
      intro p; rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, coeff_monomial, if_neg]
      intro heq; have := congr_arg (fun f : Fin 3 →₀ ℕ => f 2) heq; have hp := hpos p 2
      simp at this; omega
    have h12 : ∀ p, coeff (ν p) ((X 1 : MvPoly (Fin 3) F2) ^ a * (X 2) ^ b) = 0 := by
      intro p; rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, coeff_monomial, if_neg]
      intro heq; have := congr_arg (fun f : Fin 3 →₀ ℕ => f 0) heq; have hp := hpos p 0
      simp at this; omega
    have hterm1 : ∀ p, coeff (ν p) (((X 0 : MvPoly (Fin 3) F2) + X 1) ^ a * (X 2) ^ b) =
        if a = 2 ^ p.1.1 + 2 ^ p.2.1.1 ∧ b = 2 ^ p.2.2.1 then
          (Nat.choose a (2 ^ p.1.1) : F2) else 0 := by
      intro p; rw [add_pow, sum_mul, coeff_sum]
      by_cases hab : a = 2 ^ p.1.1 + 2 ^ p.2.1.1 ∧ b = 2 ^ p.2.2.1
      · rw [if_pos hab, sum_eq_single (2 ^ p.1.1)]
        · have hsub : a - 2 ^ p.1.1 = 2 ^ p.2.1.1 := by rw [hab.1, Nat.add_sub_cancel_left]
          rw [hsub, hab.2, mul_right_comm _ _ ((X 2) ^ (2 ^ p.2.2.1)),
            X_pow_eq_monomial, X_pow_eq_monomial,
            X_pow_eq_monomial, monomial_mul, monomial_mul,
            one_mul, one_mul, ← MvPolynomial.C_eq_coe_nat, mul_comm, coeff_C_mul,
            coeff_monomial, if_pos rfl, mul_one]
        · intro j _ hj
          rw [mul_right_comm _ _ ((X 2) ^ b), X_pow_eq_monomial, X_pow_eq_monomial,
            X_pow_eq_monomial, monomial_mul, monomial_mul,
            one_mul, one_mul, ← MvPolynomial.C_eq_coe_nat, mul_comm, coeff_C_mul,
            coeff_monomial, if_neg, mul_zero]
          intro heq; have := congr_arg (fun f : Fin 3 →₀ ℕ => f 0) heq
          simp [ν] at this; omega
        · intro hn; have : 0 < 2 ^ p.2.1.1 := by positivity
          exact (hn (mem_range.mpr (by omega))).elim
      · rw [if_neg hab]; refine sum_eq_zero fun j hj => ?_
        rw [mem_range] at hj
        rw [mul_right_comm _ _ ((X 2) ^ b), X_pow_eq_monomial, X_pow_eq_monomial,
          X_pow_eq_monomial, monomial_mul, monomial_mul,
          one_mul, one_mul, ← MvPolynomial.C_eq_coe_nat, mul_comm, coeff_C_mul,
          coeff_monomial, if_neg, mul_zero]
        intro heq; have c0 := congr_arg (fun f : Fin 3 →₀ ℕ => f 0) heq
        have c1 := congr_arg (fun f : Fin 3 →₀ ℕ => f 1) heq
        have c2 := congr_arg (fun f : Fin 3 →₀ ℕ => f 2) heq
        exact hab ⟨by simp [ν] at c0 c1; omega, by simpa [ν] using c2⟩
    have hterm2 : ∀ p, coeff (ν p) ((X 0 : MvPoly (Fin 3) F2) ^ a * (X 1 + X 2) ^ b) =
        if a = 2 ^ p.1.1 ∧ b = 2 ^ p.2.1.1 + 2 ^ p.2.2.1 then
          (Nat.choose b (2 ^ p.2.1.1) : F2) else 0 := by
      intro p; rw [add_pow, mul_sum, coeff_sum]
      by_cases hab : a = 2 ^ p.1.1 ∧ b = 2 ^ p.2.1.1 + 2 ^ p.2.2.1
      · rw [if_pos hab, sum_eq_single (2 ^ p.2.1.1)]
        · have hsub : b - 2 ^ p.2.1.1 = 2 ^ p.2.2.1 := by rw [hab.2, Nat.add_sub_cancel_left]
          rw [hsub, hab.1, ← mul_assoc, ← mul_assoc, X_pow_eq_monomial, X_pow_eq_monomial,
            X_pow_eq_monomial, monomial_mul, monomial_mul,
            one_mul, one_mul, ← MvPolynomial.C_eq_coe_nat, mul_comm, coeff_C_mul,
            coeff_monomial, if_pos rfl, mul_one]
        · intro j _ hj
          rw [← mul_assoc, ← mul_assoc, X_pow_eq_monomial, X_pow_eq_monomial,
            X_pow_eq_monomial, monomial_mul, monomial_mul,
            one_mul, one_mul, ← MvPolynomial.C_eq_coe_nat, mul_comm, coeff_C_mul,
            coeff_monomial, if_neg, mul_zero]
          intro heq; have := congr_arg (fun f : Fin 3 →₀ ℕ => f 1) heq
          simp [ν] at this; omega
        · intro hn; have : 0 < 2 ^ p.2.2.1 := by positivity
          exact (hn (mem_range.mpr (by omega))).elim
      · rw [if_neg hab]; refine sum_eq_zero fun j hj => ?_
        rw [mem_range] at hj
        rw [← mul_assoc, ← mul_assoc, X_pow_eq_monomial, X_pow_eq_monomial,
          X_pow_eq_monomial, monomial_mul, monomial_mul,
          one_mul, one_mul, ← MvPolynomial.C_eq_coe_nat, mul_comm, coeff_C_mul,
          coeff_monomial, if_neg, mul_zero]
        intro heq; have c0 := congr_arg (fun f : Fin 3 →₀ ℕ => f 0) heq
        have c1 := congr_arg (fun f : Fin 3 →₀ ℕ => f 1) heq
        have c2 := congr_arg (fun f : Fin 3 →₀ ℕ => f 2) heq
        exact hab ⟨by simpa [ν] using c0, by simp [ν] at c1 c2; omega⟩
    simp only [δm, coeff_add, sum_add_distrib]
    rw [sum_eq_zero fun p _ => h01 p, sum_eq_zero fun p _ => h12 p, zero_add, add_zero]
    have hs1 : ∑ p ∈ triples, coeff (ν p) (((X 0 : MvPoly (Fin 3) F2) + X 1) ^ a *
          (X 2) ^ b) = 0 := by
      simp_rw [hterm1]
      refine inv_sum triples (fun p => (p.2.1, p.1, p.2.2)) _
        (fun p hp => by
          simp only [triples, mem_filter, mem_univ, true_and] at hp ⊢
          rw [← hp]; abel)
        (fun _ _ => rfl)
        (fun p _ => by
          by_cases h : a = 2 ^ p.2.1.1 + 2 ^ p.1.1 ∧ b = 2 ^ p.2.2.1
          · rw [if_pos h, if_pos ⟨by omega, h.2⟩, h.1, Nat.choose_symm_add]
          · rw [if_neg h, if_neg (fun h' => h ⟨by omega, h'.2⟩)])
        (fun p _ hfix => by
          have heq : p.1 = p.2.1 := (Prod.mk.inj hfix).1.symm
          split_ifs with h
          · rw [h.1, ← heq, h2even]
          · rfl)
    have hs2 : ∑ p ∈ triples, coeff (ν p) ((X 0 : MvPoly (Fin 3) F2) ^ a *
          (X 1 + X 2) ^ b) = 0 := by
      simp_rw [hterm2]
      refine inv_sum triples (fun p => (p.1, p.2.2, p.2.1)) _
        (fun p hp => by
          simp only [triples, mem_filter, mem_univ, true_and] at hp ⊢
          rw [← hp]; abel)
        (fun _ _ => rfl)
        (fun p _ => by
          by_cases h : a = 2 ^ p.1.1 ∧ b = 2 ^ p.2.2.1 + 2 ^ p.2.1.1
          · rw [if_pos h, if_pos ⟨h.1, by omega⟩, h.2, Nat.choose_symm_add]
          · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, by omega⟩)])
        (fun p _ hfix => by
          have heq : p.2.1 = p.2.2 := (Prod.mk.inj (Prod.mk.inj hfix).2).1.symm
          split_ifs with h
          · rw [h.2, ← heq, h2even]
          · rfl)
    rw [hs1, hs2, add_zero]
  dsimp only [δ]
  induction α using MvPolynomial.induction_on' with
  | add p q hp hq =>
    have hsplit : (aeval ![X 0, X 1] (p + q) : MvPoly (Fin 3) F2) +
        aeval ![X 0 + X 1, X 2] (p + q) +
        aeval ![X 1, X 2] (p + q) +
        aeval ![X 0, X 1 + X 2] (p + q) =
        (aeval ![X 0, X 1] p +
        aeval ![X 0 + X 1, X 2] p +
        aeval ![X 1, X 2] p +
        aeval ![X 0, X 1 + X 2] p) +
        (aeval ![X 0, X 1] q +
        aeval ![X 0 + X 1, X 2] q +
        aeval ![X 1, X 2] q +
        aeval ![X 0, X 1 + X 2] q) := by
      simp only [map_add]; abel
    rw [hsplit]; simp_rw [coeff_add]
    rw [sum_add_distrib]; exact (congr_arg₂ (· + ·) hp hq).trans (add_zero 0)
  | monomial μ c =>
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · simp
    · have hev : ∀ (u v : MvPoly (Fin 3) F2), aeval ![u, v] (monomial μ (1 : F2)) =
            u ^ μ 0 * v ^ μ 1 := by
        intro u v; simp [-MvPolynomial.aeval_eq_bind₁, aeval_monomial, prod_fintype, prod_univ_two]
      simp only [hev]; exact mon_case (μ 0) (μ 1)

/-- Decomposition of any bi-additive `ZMod 2`-polynomial in two variables as
`∑_{s < M} evalAdd (A s) a * b ^ (2 ^ s)`. -/
private lemma biadd_poly_decomp (β : MvPoly (Fin 2) F2)
    (haddL : ∀ a₁ a₂ b : K2, eval₂ ι ![a₁ + a₂, b] β = eval₂ ι ![a₁, b] β + eval₂ ι ![a₂, b] β)
    (haddR : ∀ a b₁ b₂ : K2, eval₂ ι ![a, b₁ + b₂] β = eval₂ ι ![a, b₁] β + eval₂ ι ![a, b₂] β) :
    ∃ (M : ℕ) (A : ℕ → F2[X]), (∀ s, M ≤ s → A s = 0) ∧ ∀ a b : K2, eval₂ ι ![a, b] β =
        ∑ s ∈ range M, evalAdd (A s) a * b ^ (2 ^ s) := by
  let G : Polynomial (F2[X]) := aeval ![Polynomial.C Polynomial.X, Polynomial.X] β
  have hGeval : ∀ a b : K2, eval₂ ι ![a, b] β = (G.map (eval₂RingHom ι a)).eval b := by
    intro a b
    have hgen : ∀ q : MvPoly (Fin 2) F2, eval₂ ι ![a, b] q = ((aeval
          ![(Polynomial.C Polynomial.X : Polynomial (F2[X])), Polynomial.X] q
          ).map (eval₂RingHom ι a)).eval b := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C c => simp [Polynomial.algebraMap_apply]
      | add p r hp hr => simp [eval₂_add, hp, hr]
      | mul_X p i ih =>
        simp only [map_mul, eval₂_mul, Polynomial.map_mul, eval_mul, ih]
        fin_cases i <;> simp
    exact hgen β
  have hcoeff_nonpow : ∀ m : ℕ, (∀ s : ℕ, m ≠ 2 ^ s) → G.coeff m = 0 := by
    intro m hnot; have : Fact (Nat.Prime 2) := ⟨prime_two⟩
    apply Polynomial.map_injective ι ι.injective
    rw [Polynomial.map_zero]; apply poly_k2_eq_zero
    intro a; rw [Polynomial.eval_map]; by_contra hne
    obtain ⟨s, heq⟩ := additive_poly_coeff_eq_zero (G.map (eval₂RingHom ι a))
      (fun b₁ b₂ => by rw [← hGeval, ← hGeval, ← hGeval]; exact haddR a b₁ b₂)
      m (by simpa [Polynomial.coeff_map] using hne)
    exact hnot s heq
  set M := G.natDegree + 1
  have hcoeff_add : ∀ s : ℕ, ∃ P : F2[X], toAddPoly P = G.coeff (2 ^ s) := by
    intro s; apply exists_addPoly_of_additive_zmod2
    intro a₁ a₂; let H : K2[X] := G.map (eval₂RingHom ι (a₁ + a₂)) -
        G.map (eval₂RingHom ι a₁) - G.map (eval₂RingHom ι a₂)
    have hH0 : H = 0 := poly_k2_eq_zero H fun b => by
      simp only [H, Polynomial.eval_sub, ← hGeval, haddL a₁ a₂ b]; abel
    have hc := congr_arg (fun p => p.coeff (2 ^ s)) hH0
    simp only [H, Polynomial.coeff_sub, Polynomial.coeff_map, Polynomial.coe_eval₂RingHom,
      Polynomial.coeff_zero] at hc
    exact sub_eq_zero.mp (by rw [sub_sub] at hc; exact hc)
  choose A hA using hcoeff_add
  refine ⟨M, fun s => if s < M then A s else 0, fun s hs => if_neg (by omega), fun a b => ?_⟩
  rw [hGeval, Polynomial.eval_map, eval₂_eq_sum, sum_def]
  have hsub : G.support ⊆ (range M).image (2 ^ ·) := by
    intro m hm; have hne : G.coeff m ≠ 0 := Polynomial.mem_support_iff.mp hm
    have hpow : ∃ s : ℕ, m = 2 ^ s := by
      by_contra hnot; exact hne (hcoeff_nonpow m fun s hs => hnot ⟨s, hs⟩)
    obtain ⟨s, rfl⟩ := hpow; refine mem_image.mpr ⟨s, mem_range.mpr ?_, rfl⟩
    have hle := Polynomial.le_natDegree_of_mem_supp (2 ^ s) hm
    have hslt : s < 2 ^ s := Nat.lt_two_pow_self; omega
  rw [sum_subset hsub (fun m _ hm => by
    rw [Polynomial.notMem_support_iff.mp hm, map_zero, zero_mul])]
  rw [sum_image (fun s₁ _ s₂ _ h => pow_right_injective (by norm_num) h)]
  refine sum_congr rfl fun s hs => ?_
  dsimp only; rw [if_pos (mem_range.mp hs)]; simp [evalAdd, hA s]

private lemma two_pow_add_eq_two_pow {a b c : ℕ} (h : 2 ^ a + 2 ^ b = 2 ^ c) :
    a = b ∧ c = a + 1 := by
  have hab : a = b := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have ha : 0 < 2 ^ a := Nat.two_pow_pos a; have h1 : 2 ^ b < 2 ^ c := by omega
      have h2 : 2 ^ c < 2 ^ (b + 1) := by
        have : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by norm_num) hlt
        rw [pow_succ]; omega
      have c1 : b < c := (Nat.pow_lt_pow_iff_right (by norm_num)).mp h1
      have c2 : c < b + 1 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp h2; omega
    · have hb : 0 < 2 ^ b := Nat.two_pow_pos b; have h1 : 2 ^ a < 2 ^ c := by omega
      have h2 : 2 ^ c < 2 ^ (a + 1) := by
        have : 2 ^ b < 2 ^ a := Nat.pow_lt_pow_right (by norm_num) hgt
        rw [pow_succ]; omega
      have c1 : a < c := (Nat.pow_lt_pow_iff_right (by norm_num)).mp h1
      have c2 : c < a + 1 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp h2; omega
  subst hab; refine ⟨rfl, pow_right_injective (a := 2) (by norm_num) ?_⟩
  change 2 ^ c = 2 ^ (a + 1)
  rw [← h, pow_succ]; ring

private lemma shuffle_min_eq_false (P : MvPoly ℕ F2) (hPne : P ≠ 0)
    (hP0hom : P.IsHomogeneous 2) (K : ℕ) (c : ℕ → F2) (hcsum : ∑ i ∈ range K, c i = 1)
    (hmin_eq : ∑ i ∈ range K, C (c i) *
      (rename (· + i) : MvPoly ℕ F2 →ₐ[F2] MvPoly ℕ F2) P = 0) : False := by
  classical
  let shift (i : ℕ) : MvPoly ℕ F2 →ₐ[F2] MvPoly ℕ F2 := rename (· + i)
  let I : Finset ℕ := (range K).filter fun i => c i ≠ 0
  have hInon : I.Nonempty := by
    by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem
    have : ∑ i ∈ range K, c i = 0 := sum_eq_zero fun i hi => by
      by_contra hne; have : i ∈ I := mem_filter.mpr ⟨hi, hne⟩; simp [hem] at this
    exact one_ne_zero (hcsum.symm.trans this)
  set imax := I.max' hInon; let vars : Finset ℕ := P.support.biUnion fun μ => μ.support
  have hvars : vars.Nonempty := by
    obtain ⟨μ, hμ⟩ := MvPolynomial.support_nonempty.mpr hPne
    have hμne : μ ≠ 0 := by
      rintro rfl; have hdeg := hP0hom (mem_support_iff.mp hμ); simp at hdeg
    obtain ⟨r, hr⟩ := Finsupp.support_nonempty_iff.mpr hμne
    exact ⟨r, Finset.mem_biUnion.mpr ⟨μ, hμ, hr⟩⟩
  set rmax := vars.max' hvars
  obtain ⟨μ₀, hμ₀, hrmax⟩ := Finset.mem_biUnion.mp (Finset.max'_mem vars hvars)
  have hc0 := congr_arg (coeff (μ₀.mapDomain (· + imax))) hmin_eq
  simp only [coeff_sum, coeff_C_mul, coeff_zero] at hc0; rw [sum_eq_single imax] at hc0
  · have himax := mem_filter.mp (Finset.max'_mem I hInon)
    have hci : c imax = 1 := (zmod2_eq_zero_or_one (c imax)).resolve_left himax.2
    rw [hci, one_mul,
      MvPolynomial.coeff_rename_mapDomain (· + imax) (add_left_injective imax) P μ₀] at hc0
    exact mem_support_iff.mp hμ₀ hc0
  · intro i hi hine
    by_cases hci : c i = 0
    · rw [hci, zero_mul]
    · have hilt : i < imax := lt_of_le_of_ne (Finset.le_max' I i (mem_filter.mpr ⟨hi, hci⟩)) hine
      have hcz : coeff (μ₀.mapDomain (· + imax)) (shift i P) = 0 := by
        conv_lhs => rw [P.as_sum]
        simp only [shift, map_sum, MvPolynomial.rename_monomial, coeff_sum, coeff_monomial]
        refine sum_eq_zero fun ν hν => ?_
        rw [if_neg]; intro he
        have hpos : 0 < (μ₀.mapDomain (· + imax)) (rmax + imax) := by
          rw [Finsupp.mapDomain_apply (add_left_injective imax)]
          exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hrmax)
        rw [← he] at hpos
        by_cases hge : i ≤ rmax + imax
        · have heq : rmax + imax = (rmax + imax - i) + i := by omega
          rw [heq, Finsupp.mapDomain_apply (add_left_injective i)] at hpos
          have hmem : rmax + imax - i ∈ vars :=
            Finset.mem_biUnion.mpr ⟨ν, hν, Finsupp.mem_support_iff.mpr hpos.ne'⟩
          have hle := Finset.le_max' vars _ hmem; omega
        · have hnot : rmax + imax ∉ (ν.mapDomain (· + i)).support := by
            intro hm; obtain ⟨t, _, ht⟩ := mem_image.mp (Finsupp.mapDomain_support hm); omega
          exact hnot (Finsupp.mem_support_iff.mpr hpos.ne')
      rw [hcz, mul_zero]
  · intro hn; exact (hn (mem_filter.mp (Finset.max'_mem I hInon)).1).elim

private lemma shuffle_poly_false (S : Finset (ℕ × ℕ)) (hSle : ∀ p ∈ S, p.1 ≤ p.2)
    (hSnon : S.Nonempty) (hSeven : (S.card : F2) = 0)
    (hD1 : (∑ p ∈ S, (X p.1 + X p.2 : MvPoly ℕ F2)) = 0)
    (M K : ℕ) (A : ℕ → F2[X]) (hγ1 : (∑ j ∈ range M, (A j).eval 1) = 1)
    (hiK : ∀ j ∈ range M, ∀ i ∈ (A j).support, i < K) (Kσ : Finset ℕ)
    (hrel : (∑ i ∈ range K, (rename (· + i) : MvPoly ℕ F2 →ₐ[F2] MvPoly ℕ F2)
        (∑ p ∈ S, X p.1 * X p.2) * (∑ j ∈ range M, C ((A j).coeff i) * X j)) +
      (∑ k ∈ Kσ, (rename (· + k) : MvPoly ℕ F2 →ₐ[F2] MvPoly ℕ F2)
        (∑ p ∈ S, (X (p.1 + 1) * (X p.2) ^ 2 + (X p.1) ^ 2 * X (p.2 + 1)))) = 0) :
    False := by
  classical
  let P : MvPoly ℕ F2 := ∑ p ∈ S, X p.1 * X p.2
  let R : MvPoly ℕ F2 := ∑ p ∈ S, (X (p.1 + 1) * (X p.2) ^ 2 + (X p.1) ^ 2 * X (p.2 + 1))
  let shift (i : ℕ) : MvPoly ℕ F2 →ₐ[F2] MvPoly ℕ F2 := rename (· + i)
  let L (i : ℕ) : MvPoly ℕ F2 := ∑ j ∈ range M, C ((A j).coeff i) * X j
  have hPne : P ≠ 0 := by
    obtain ⟨p₀, hp₀⟩ := hSnon
    intro h0; have hc := congr_arg (coeff (single p₀.1 1 + single p₀.2 1)) h0
    simp only [P, X, monomial_mul, one_mul, coeff_sum, coeff_monomial, coeff_zero] at hc
    rw [sum_eq_single p₀] at hc
    · simp at hc
    · intro p hp hne
      rw [if_neg]; intro he
      have hle0 := hSle p₀ hp₀; have hlep := hSle p hp; have hp1 : p.1 = p₀.1 ∨ p.1 = p₀.2 := by
        have := congr_arg (fun f : ℕ →₀ ℕ => f p.1) he
        by_cases h1 : p.1 = p₀.1
        · exact Or.inl h1
        · right; by_contra h2; simp [single_apply, h1, h2] at this
      have hp2 : p.2 = p₀.1 ∨ p.2 = p₀.2 := by
        have := congr_arg (fun f : ℕ →₀ ℕ => f p.2) he
        by_cases h1 : p.2 = p₀.1
        · exact Or.inl h1
        · right; by_contra h2; simp [single_apply, h1, h2] at this
      apply hne; rcases p with ⟨pa, pb⟩; rcases p₀ with ⟨qa, qb⟩
      simp only at hle0 hlep hp1 hp2
      by_cases hab : pa = pb
      · have := congr_arg (fun f : ℕ →₀ ℕ => f pa) he; subst hab; have hqa : qa = pa := by
          rcases hp1 with h' | h'
          · exact h'.symm
          · subst h'; by_contra hne'
            have hc' := congr_arg (fun f : ℕ →₀ ℕ => f pa) he; simp [Ne.symm hne'] at hc'
        have hqb : qb = pa := by by_contra hne'; simp [hqa, hne'] at this
        exact Prod.ext hqa.symm hqb.symm
      · exact Prod.ext (by omega) (by omega)
    · intro hn; exact (hn hp₀).elim
  let τ : MvPoly ℕ F2 →ₐ[F2] MvPoly ℕ F2 := aeval (fun r => X r + 1)
  have hτ_shift : ∀ i q, τ (shift i q) = shift i (τ q) := fun i q => by
    change (τ.comp (shift i)) q = ((shift i).comp τ) q; congr 1; ext r; simp [τ, shift]
  have hτP : τ P = P := by
    have hexp : τ P = P + (∑ p ∈ S, (X p.1 + X p.2)) + ∑ _p ∈ S, (1 : MvPoly ℕ F2) := by
      simp only [P, τ, map_sum, map_mul, aeval_X]; rw [← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    have hcard0 : (∑ _p ∈ S, (1 : MvPoly ℕ F2)) = 0 := by
      simpa using congr_arg (C : F2 →+* MvPoly ℕ F2) hSeven
    rw [hexp, hD1, hcard0, add_zero, add_zero]
  have hτR : τ R = R := by
    have hsq1 : ∀ r : ℕ, ((X r : MvPoly ℕ F2) + 1) ^ 2 = (X r) ^ 2 + 1 := fun r => by
      simpa using mvPoly_zmod2_add_pow_two_pow (X r) 1 1
    have hD1sq : (∑ p ∈ S, ((X p.1 : MvPoly ℕ F2) ^ 2 + (X p.2) ^ 2)) = 0 := by
      have hsq_sum : ∀ (T : Finset (ℕ × ℕ)), (∑ p ∈ T, (X p.1 + X p.2 : MvPoly ℕ F2)) ^ 2 =
          ∑ p ∈ T, ((X p.1) ^ 2 + (X p.2) ^ 2) := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | @insert p T hp ih =>
          have h1 := mvPoly_zmod2_add_pow_two_pow
            (X p.1 + X p.2 : MvPoly ℕ F2)
            (∑ q ∈ T, (X q.1 + X q.2)) 1
          have h2 := mvPoly_zmod2_add_pow_two_pow
            (X p.1 : MvPoly ℕ F2) (X p.2) 1
          simp only [pow_one] at h1 h2; rw [sum_insert hp, sum_insert hp, h1, h2, ih]
      rw [← hsq_sum, hD1, zero_pow (by norm_num)]
    have hD1sh : (∑ p ∈ S, (X (p.1 + 1) + X (p.2 + 1) : MvPoly ℕ F2)) = 0 := by
      simpa [shift, map_sum, map_add] using congr_arg (shift 1) hD1
    have h11 : ∀ a b : MvPoly ℕ F2, (a + 1) * (b + 1) = a * b + a + b + 1 := fun _ _ => by ring
    have hexp : τ R = R + (∑ p ∈ S, (X (p.1 + 1) + X (p.2 + 1))) +
        (∑ p ∈ S, ((X p.1) ^ 2 + (X p.2) ^ 2)) := by
      simp only [R, τ, map_sum, map_add, map_mul, map_pow, aeval_X, hsq1, h11]
      rw [← sum_add_distrib, ← sum_add_distrib]; refine sum_congr rfl fun p _ => ?_
      have hkill := mvPoly_zmod2_add_self (1 : MvPoly ℕ F2)
      calc _ = (X (p.1 + 1) * X p.2 ^ 2 + X p.1 ^ 2 * X (p.2 + 1)) + (X (p.1 + 1) + X (p.2 + 1)) +
            (X p.1 ^ 2 + X p.2 ^ 2) + (1 + 1) := by abel
        _ = _ := by rw [hkill, add_zero]
    rw [hexp, hD1sh, hD1sq, add_zero, add_zero]
  have sum_hom : ∀ {α' : Type} (U : Finset α') (f : α' → MvPoly ℕ F2) (d : ℕ),
      (∀ u ∈ U, (f u).IsHomogeneous d) → (∑ u ∈ U, f u).IsHomogeneous d := by
    classical
    intro α' U f d hf
    induction U using Finset.induction_on with
    | empty => simpa using MvPolynomial.isHomogeneous_zero ℕ F2 d
    | @insert u V hu ih =>
      rw [sum_insert hu]; exact (hf u (mem_insert_self u V)).add
        (ih fun v hv => hf v (mem_insert_of_mem hv))
  have hPhom : ∀ i, (shift i P).IsHomogeneous 2 := fun i => by
    rw [map_sum]; refine sum_hom S _ 2 fun p _ => ?_
    simpa [shift] using (isHomogeneous_X F2 (p.1 + i)).mul
      (isHomogeneous_X F2 (p.2 + i))
  have hRhom : ∀ k, (shift k R).IsHomogeneous 3 := fun k => by
    have hRk : shift k R = ∑ p ∈ S, (X (p.1 + 1 + k) * (X (p.2 + k) * X (p.2 + k)) +
         X (p.1 + k) * X (p.1 + k) * X (p.2 + 1 + k)) := by
      dsimp only [R]; simp only [shift, map_sum, map_add, map_mul, sq, rename_X]
    rw [hRk]; refine sum_hom S _ 3 fun p _ => ?_
    have hX := isHomogeneous_X (σ := ℕ) F2; exact IsHomogeneous.add
      ((hX (p.1 + 1 + k)).mul ((hX (p.2 + k)).mul (hX (p.2 + k))))
      (((hX (p.1 + k)).mul (hX (p.1 + k))).mul (hX (p.2 + 1 + k)))
  have hLhom : ∀ i, (L i).IsHomogeneous 1 := fun i => sum_hom (range M) _ 1 fun j _ => by
      simpa only [zero_add] using (isHomogeneous_C ℕ ((A j).coeff i)).mul
        (isHomogeneous_X F2 j)
  let c (i : ℕ) : F2 := ∑ j ∈ range M, (A j).coeff i
  have hτL : ∀ i, τ (L i) = C (c i) + L i := fun i => by
    simp only [L, c, map_sum, map_mul, aeval_C, τ, aeval_X, mul_add, mul_one, sum_add_distrib]
    rw [add_comm]; simp [algebraMap_eq]
  have hmin_eq : ∑ i ∈ range K, C (c i) * shift i P = 0 := by
    change (∑ i ∈ range K, shift i P * L i) + (∑ k ∈ Kσ, shift k R) = 0 at hrel
    have hτrel := congr_arg (fun q => homogeneousComponent 2 (τ q)) hrel
    simp only [map_zero, map_add, map_sum, map_mul, hτ_shift, hτP, hτR, hτL, mul_add] at hτrel
    have hR0 : ∀ k, homogeneousComponent 2 (shift k R) = 0 := fun k => by
      rw [MvPolynomial.homogeneousComponent_of_mem (hRhom k), if_neg (by omega)]
    have hPL0 : ∀ i, homogeneousComponent 2 (shift i P * L i) = 0 := fun i => by
      rw [MvPolynomial.homogeneousComponent_of_mem ((hPhom i).mul (hLhom i)), if_neg (by omega)]
    simp only [hR0, hPL0, add_zero, Finset.sum_const_zero] at hτrel; rw [← hτrel]
    refine sum_congr rfl fun i _ => ?_
    have hch : (shift i P * C (c i)).IsHomogeneous 2 := by
      rw [mul_comm]; exact (hPhom i).C_mul (c i)
    rw [MvPolynomial.homogeneousComponent_of_mem hch, if_pos rfl, mul_comm]
  have hcsum : ∑ i ∈ range K, c i = 1 := by
    simp only [c]; rw [sum_comm, ← hγ1]; refine sum_congr rfl fun j hj => ?_
    rw [Polynomial.eval_eq_sum, sum_def]
    have hsub : (A j).support ⊆ range K := fun i hi => mem_range.mpr (hiK j hj i hi)
    rw [← sum_subset hsub (fun i _ hi => Polynomial.notMem_support_iff.mp hi)]; simp
  have hP0hom : P.IsHomogeneous 2 := by
    have h0id : shift 0 P = P := by
      change rename (fun r : ℕ => r + 0) P = P
      rw [show (fun r : ℕ => r + 0) = id from funext fun _ => rfl, MvPolynomial.rename_id_apply]
    exact h0id ▸ hPhom 0
  exact shuffle_min_eq_false P hPne hP0hom K c hcsum hmin_eq

private lemma shuffle_single_coeff (B a b c r s t : ℕ) (ha : a < B) (hb : b < B) (hc : c < B)
    (hr : r < B) (hs : s < B) (ht : t < B) :
    (∑ u ∈ (univ : Finset (Fin B × Fin B × Fin B)).filter (fun u =>
        single u.1 1 + single u.2.1 1 + single u.2.2 1 =
          single ⟨r, hr⟩ 1 + single ⟨s, hs⟩ 1 + single ⟨t, ht⟩ 1),
      coeff (single 0 (2 ^ u.1.1) + single 1 (2 ^ u.2.1.1) + single 2 (2 ^ u.2.2.1))
        ((X 0) ^ (2 ^ a) * (X 1) ^ (2 ^ b) * (X 2) ^ (2 ^ c) : MvPoly (Fin 3) F2)) =
    if single a 1 + single b 1 + single c 1 =
        single r 1 + single s 1 + single t 1 then 1 else 0 := by
  have hmon3 : ∀ x y z : ℕ, (X (0 : Fin 3) ^ x * X 1 ^ y * X 2 ^ z : MvPoly (Fin 3) F2) =
      monomial (single 0 x + single 1 y + single 2 z) 1 :=
    fun _ _ _ => by simp [X_pow_eq_monomial, monomial_mul]
  have hiff : (single a 1 + single b 1 + single c 1 = single r 1 + single s 1 + single t 1) ↔
      (single (⟨a, ha⟩ : Fin B) 1 + single ⟨b, hb⟩ 1 + single ⟨c, hc⟩ 1 =
        single (⟨r, hr⟩ : Fin B) 1 + single ⟨s, hs⟩ 1 + single ⟨t, ht⟩ 1) := by
    refine ⟨fun he => ?_, fun he => ?_⟩
    · ext ⟨x, _⟩
      simpa [single_apply, Fin.ext_iff] using congr_arg (fun f : ℕ →₀ ℕ => f x) he
    · ext x
      by_cases hx : x < B
      · simpa [single_apply, Fin.ext_iff] using congr_arg (fun f : Fin B →₀ ℕ => f ⟨x, hx⟩) he
      · simp [show a ≠ x by omega, show b ≠ x by omega,
          show c ≠ x by omega, show r ≠ x by omega, show s ≠ x by omega, show t ≠ x by omega]
  let q0 : Fin B × Fin B × Fin B := (⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩)
  simp_rw [hmon3, coeff_monomial]
  have hq_eq : ∀ u : Fin B × Fin B × Fin B, (single (0 : Fin 3) (2 ^ a) + single 1 (2 ^ b) +
        single 2 (2 ^ c) =
      single 0 (2 ^ u.1.1) + single 1 (2 ^ u.2.1.1) + single 2 (2 ^ u.2.2.1)) → u = q0 := by
    intro ⟨ua, ub, uc⟩ he
    have e0 : 2 ^ q0.1.1 = 2 ^ ua.1 := by simpa using congr_arg (fun f : Fin 3 →₀ ℕ => f 0) he
    have e1 : 2 ^ q0.2.1.1 = 2 ^ ub.1 := by simpa using congr_arg (fun f : Fin 3 →₀ ℕ => f 1) he
    have e2 : 2 ^ q0.2.2.1 = 2 ^ uc.1 := by simpa using congr_arg (fun f : Fin 3 →₀ ℕ => f 2) he
    have c0 := pow_right_injective (a := 2) (by norm_num) e0
    have c1 := pow_right_injective (a := 2) (by norm_num) e1
    have c2 := pow_right_injective (a := 2) (by norm_num) e2
    simp only [q0, Prod.mk.injEq, Fin.ext_iff] at c0 c1 c2 ⊢; exact ⟨c0.symm, c1.symm, c2.symm⟩
  by_cases hm : single a 1 + single b 1 + single c 1 = single r 1 + single s 1 + single t 1
  · rw [if_pos hm, sum_eq_single q0 (fun u _ hu => if_neg fun he => hu (hq_eq u he))
      (fun hn => (hn (mem_filter.mpr ⟨mem_univ _, hiff.mp hm⟩)).elim), if_pos rfl]
  · rw [if_neg hm]; exact sum_eq_zero fun u hu => if_neg fun he =>
      hm (hiff.mpr (by rw [hq_eq u he] at hu; exact (mem_filter.mp hu).2))

private lemma shuffle_sym_pair_zero (S : Finset (ℕ × ℕ)) (g : (ℕ × ℕ) → (ℕ × ℕ) → F2)
    (hgs : ∀ p q, g p q = g q p) (hgd : ∀ p, g p p = 0) :
    ∑ p ∈ S, ∑ q ∈ S, g p q = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    rw [sum_insert ha, sum_insert ha, hgd a, zero_add]
    simp_rw [sum_insert ha]
    rw [sum_add_distrib, ih, add_zero,
      show ∑ x ∈ T, g x a = ∑ x ∈ T, g a x from sum_congr rfl fun x _ => hgs x a, zmod2_add_self]

private lemma shuffle_partA (S : Finset (ℕ × ℕ)) (hSle : ∀ p ∈ S, p.1 ≤ p.2)
    (B k r s t : ℕ) (hbnd : S.sup (fun x => x.2) + 1 + k < B) (hr : r < B) (hs : s < B)
    (ht : t < B) :
    (∑ u ∈ (univ : Finset (Fin B × Fin B × Fin B)).filter (fun u =>
        single u.1 1 + single u.2.1 1 + single u.2.2 1 =
          single ⟨r, hr⟩ 1 + single ⟨s, hs⟩ 1 + single ⟨t, ht⟩ 1),
      ∑ p ∈ S, ∑ q ∈ S, coeff
        (single 0 (2 ^ u.1.1) + single 1 (2 ^ u.2.1.1) + single 2 (2 ^ u.2.2.1))
        ((X 0) ^ (2 ^ (p.1 + k) + 2 ^ (q.1 + k)) *
          (X 1) ^ (2 ^ (q.2 + k)) * (X 2) ^ (2 ^ (p.2 + k)) : MvPoly (Fin 3) F2)) =
    ∑ p ∈ S, if single (p.1 + 1 + k) 1 + single (p.2 + k) 1 + single (p.2 + k) 1 =
      single r 1 + single s 1 + single t 1 then 1 else 0 := by
  classical
  rw [sum_comm]
  have hsw : ∀ p ∈ S, (∑ u ∈ ((univ : Finset (Fin B × Fin B × Fin B)).filter
        fun u => single u.1 1 + single u.2.1 1 + single u.2.2 1 = single ⟨r, hr⟩ 1 +
          single ⟨s, hs⟩ 1 + single ⟨t, ht⟩ 1), ∑ q ∈ S, coeff
        (single 0 (2 ^ u.1.1) + single 1 (2 ^ u.2.1.1) + single 2 (2 ^ u.2.2.1))
        ((X 0) ^ (2 ^ (p.1 + k) + 2 ^ (q.1 + k)) *
          (X 1) ^ (2 ^ (q.2 + k)) * (X 2) ^ (2 ^ (p.2 + k)) : MvPoly (Fin 3) F2)) =
      ∑ q ∈ S, if p.1 = q.1 then
        (if single (p.1 + 1 + k) 1 + single (q.2 + k) 1 + single (p.2 + k) 1 =
          single r 1 + single s 1 + single t 1 then 1 else 0) else 0 := by
    intro p hp; rw [sum_comm]; refine sum_congr rfl fun q hq => ?_
    by_cases h1 : p.1 = q.1
    · rw [if_pos h1, ← h1, show 2 ^ (p.1 + k) + 2 ^ (p.1 + k) = 2 ^ (p.1 + 1 + k) by
        rw [show p.1 + 1 + k = (p.1 + k) + 1 by omega, pow_succ]; ring]
      have hp2 : p.2 ≤ S.sup fun x => x.2 := le_sup (f := fun x => x.2) hp
      have hp1 : p.1 ≤ p.2 := hSle p hp
      have hq2 : q.2 ≤ S.sup fun x => x.2 := le_sup (f := fun x => x.2) hq
      exact shuffle_single_coeff B _ _ _ r s t (by omega) (by omega) (by omega) hr hs ht
    · rw [if_neg h1]; refine sum_eq_zero fun u _ => ?_
      simp only [X_pow_eq_monomial, monomial_mul, one_mul, coeff_monomial]
      rw [if_neg]; intro he
      have c0 := two_pow_add_eq_two_pow (by simpa using congr_arg (fun f : Fin 3 →₀ ℕ => f 0) he)
      exact h1 (by omega)
  rw [sum_congr rfl hsw]; symm
  have hsym0 : (∑ p ∈ S, ∑ q ∈ S, if p.1 = q.1 ∧ p.2 ≠ q.2 then
      (if single (p.1 + 1 + k) 1 + single (q.2 + k) 1 + single (p.2 + k) 1 =
        single r 1 + single s 1 + single t 1 then (1 : F2) else 0) else 0) = 0 :=
    shuffle_sym_pair_zero S _ (fun p q => by
      by_cases h : p.1 = q.1 ∧ p.2 ≠ q.2
      · have h' : q.1 = p.1 ∧ q.2 ≠ p.2 := ⟨h.1.symm, h.2.symm⟩
        rw [if_pos h, if_pos h', h.1]
        congr 1; exact propext ⟨fun e => by rw [← e]; abel, fun e => by rw [← e]; abel⟩
      · rw [if_neg h, if_neg (fun h' => h ⟨h'.1.symm, h'.2.symm⟩)]) (fun _ => by simp)
  refine ((add_zero _).symm.trans (congr_arg (_ + ·) hsym0.symm)).trans ?_
  rw [← sum_add_distrib]; refine sum_congr rfl fun p hp => ?_
  rw [← add_sum_erase S _ hp, ← add_sum_erase S _ hp,
    if_neg (fun h : p.1 = p.1 ∧ p.2 ≠ p.2 => h.2 rfl), zero_add, if_pos rfl]
  refine congr_arg (_ + ·) (sum_congr rfl fun q hq => ?_)
  have hne : q ≠ p := (mem_erase.mp hq).1
  by_cases h1 : p.1 = q.1
  · rw [if_pos ⟨h1, fun h2 => hne (Prod.ext h1.symm h2.symm)⟩, if_pos h1]
  · rw [if_neg (fun h => h1 h.1), if_neg h1]

private lemma shuffle_partB (S : Finset (ℕ × ℕ)) (hSle : ∀ p ∈ S, p.1 ≤ p.2)
    (B k r s t : ℕ) (hbnd : S.sup (fun x => x.2) + 1 + k < B) (hr : r < B) (hs : s < B)
    (ht : t < B) :
    (∑ u ∈ (univ : Finset (Fin B × Fin B × Fin B)).filter (fun u =>
        single u.1 1 + single u.2.1 1 + single u.2.2 1 =
          single ⟨r, hr⟩ 1 + single ⟨s, hs⟩ 1 + single ⟨t, ht⟩ 1),
      ∑ p ∈ S, ∑ q ∈ S, coeff
        (single 0 (2 ^ u.1.1) + single 1 (2 ^ u.2.1.1) + single 2 (2 ^ u.2.2.1))
        ((X 0) ^ (2 ^ (p.1 + k)) * (X 1) ^ (2 ^ (q.1 + k)) *
          (X 2) ^ (2 ^ (p.2 + k) + 2 ^ (q.2 + k)) : MvPoly (Fin 3) F2)) =
    ∑ p ∈ S, if single (p.1 + k) 1 + single (p.1 + k) 1 + single (p.2 + 1 + k) 1 =
      single r 1 + single s 1 + single t 1 then 1 else 0 := by
  classical
  rw [sum_comm]
  have hsw : ∀ p ∈ S, (∑ u ∈ ((univ : Finset (Fin B × Fin B × Fin B)).filter
        fun u => single u.1 1 + single u.2.1 1 + single u.2.2 1 = single ⟨r, hr⟩ 1 +
          single ⟨s, hs⟩ 1 + single ⟨t, ht⟩ 1), ∑ q ∈ S, coeff
        (single 0 (2 ^ u.1.1) + single 1 (2 ^ u.2.1.1) + single 2 (2 ^ u.2.2.1))
        ((X 0) ^ (2 ^ (p.1 + k)) * (X 1) ^ (2 ^ (q.1 + k)) *
          (X 2) ^ (2 ^ (p.2 + k) + 2 ^ (q.2 + k)) : MvPoly (Fin 3) F2)) =
      ∑ q ∈ S, if p.2 = q.2 then
        (if single (p.1 + k) 1 + single (q.1 + k) 1 + single (p.2 + 1 + k) 1 =
          single r 1 + single s 1 + single t 1 then 1 else 0) else 0 := by
    intro p hp; rw [sum_comm]; refine sum_congr rfl fun q hq => ?_
    by_cases h2 : p.2 = q.2
    · rw [if_pos h2, ← h2, show 2 ^ (p.2 + k) + 2 ^ (p.2 + k) = 2 ^ (p.2 + 1 + k) by
        rw [show p.2 + 1 + k = (p.2 + k) + 1 by omega, pow_succ]; ring]
      have hp2 : p.2 ≤ S.sup fun x => x.2 := le_sup (f := fun x => x.2) hp
      have hp1 : p.1 ≤ p.2 := hSle p hp
      have hq2 : q.2 ≤ S.sup fun x => x.2 := le_sup (f := fun x => x.2) hq
      have hq1 : q.1 ≤ q.2 := hSle q hq
      exact shuffle_single_coeff B _ _ _ r s t (by omega) (by omega) (by omega) hr hs ht
    · rw [if_neg h2]; refine sum_eq_zero fun u _ => ?_
      simp only [X_pow_eq_monomial, monomial_mul, one_mul, coeff_monomial]
      rw [if_neg]; intro he
      have c2 := two_pow_add_eq_two_pow (by simpa using congr_arg (fun f : Fin 3 →₀ ℕ => f 2) he)
      exact h2 (by omega)
  rw [sum_congr rfl hsw]; symm
  have hsym0 : (∑ p ∈ S, ∑ q ∈ S, if p.2 = q.2 ∧ p.1 ≠ q.1 then
      (if single (p.1 + k) 1 + single (q.1 + k) 1 + single (p.2 + 1 + k) 1 =
        single r 1 + single s 1 + single t 1 then (1 : F2) else 0) else 0) = 0 :=
    shuffle_sym_pair_zero S _ (fun p q => by
      by_cases h : p.2 = q.2 ∧ p.1 ≠ q.1
      · have h' : q.2 = p.2 ∧ q.1 ≠ p.1 := ⟨h.1.symm, h.2.symm⟩
        rw [if_pos h, if_pos h', h.1]
        congr 1; exact propext ⟨fun e => by rw [← e]; abel, fun e => by rw [← e]; abel⟩
      · rw [if_neg h, if_neg (fun h' => h ⟨h'.1.symm, h'.2.symm⟩)]) (fun _ => by simp)
  refine ((add_zero _).symm.trans (congr_arg (_ + ·) hsym0.symm)).trans ?_
  rw [← sum_add_distrib]; refine sum_congr rfl fun p hp => ?_
  rw [← add_sum_erase S _ hp, ← add_sum_erase S _ hp,
    if_neg (fun h : p.2 = p.2 ∧ p.1 ≠ p.1 => h.2 rfl), zero_add, if_pos rfl]
  refine congr_arg (_ + ·) (sum_congr rfl fun q hq => ?_)
  have hne : q ≠ p := (mem_erase.mp hq).1
  by_cases h2 : p.2 = q.2
  · rw [if_pos ⟨h2, fun h1 => hne (Prod.ext h1.symm h2.symm)⟩, if_pos h2]
  · rw [if_neg (fun h => h2 h.1), if_neg h2]
private lemma cocycle_zero_of_biadd_three_coboundary (S : Finset (ℕ × ℕ))
    (hSle : ∀ p ∈ S, p.1 ≤ p.2) (hSeven : (S.card : F2) = 0)
    (hD1 : (∑ p ∈ S, (X p.1 + X p.2 : MvPoly ℕ F2)) = 0)
    (M : ℕ) (A : ℕ → F2[X])
    (hγ1 : (∑ j ∈ range M, (A j).eval 1) = 1)
    (Kσ : Finset ℕ)
    (α : MvPoly (Fin 2) F2)
    (hcob : ∀ u v w : K2, eval₂ ι ![u, v] α + eval₂ ι ![u + v, w] α +
      eval₂ ι ![v, w] α + eval₂ ι ![u, v + w] α =
      (∑ j ∈ range M, evalAdd (A j) (∑ p ∈ S, u ^ (2 ^ p.1) * v ^ (2 ^ p.2)) * w ^ (2 ^ j)) +
      ∑ k ∈ Kσ, ((∑ p ∈ S, u ^ (2 ^ p.1) * w ^ (2 ^ p.2)) *
          ((∑ p ∈ S, u ^ (2 ^ p.1) * v ^ (2 ^ p.2)) +
            (∑ p ∈ S, v ^ (2 ^ p.1) * w ^ (2 ^ p.2)))) ^ (2 ^ k)) :
    S = ∅ := by
  classical
  by_contra hSne; have hSnon : S.Nonempty := nonempty_iff_ne_empty.mpr hSne
  let K : ℕ := (range M).sup fun j => (A j).natDegree + 1
  let B : ℕ := S.sup (fun p => p.2) + K + Kσ.sup id + M + 3
  have hpB : ∀ p ∈ S, p.1 < B ∧ p.2 < B := by
    intro p hp; have h2 : p.2 ≤ S.sup fun q => q.2 := le_sup (f := fun q : ℕ × ℕ => q.2) hp
    have h1 := hSle p hp; exact ⟨by omega, by omega⟩
  have hiK : ∀ j ∈ range M, ∀ i ∈ (A j).support, i < K := by
    intro j hj i hi; have h1 := Polynomial.le_natDegree_of_mem_supp i hi
    have h2 : (A j).natDegree + 1 ≤ K := le_sup (f := fun t => (A t).natDegree + 1) hj
    omega
  let δ : MvPoly (Fin 3) F2 := aeval ![X 0, X 1] α + aeval ![X 0 + X 1, X 2] α +
    aeval ![X 1, X 2] α +
    aeval ![X 0, X 1 + X 2] α
  let RHS₁ : MvPoly (Fin 3) F2 := ∑ j ∈ range M, ∑ i ∈ (A j).support, ∑ p ∈ S, C ((A j).coeff i) *
        ((X 0) ^ (2 ^ (p.1 + i)) * (X 1) ^ (2 ^ (p.2 + i)) * (X 2) ^ (2 ^ j))
  let RHS₂ : MvPoly (Fin 3) F2 := ∑ k ∈ Kσ, ∑ p ∈ S, ∑ q ∈ S,
      ((X 0) ^ (2 ^ (p.1 + k) + 2 ^ (q.1 + k)) *
        (X 1) ^ (2 ^ (q.2 + k)) * (X 2) ^ (2 ^ (p.2 + k)) +
       (X 0) ^ (2 ^ (p.1 + k)) * (X 1) ^ (2 ^ (q.1 + k)) * (X 2) ^ (2 ^ (p.2 + k) + 2 ^ (q.2 + k)))
  have hpow_sum2 : ∀ (x y : K2) (i : ℕ) (T : Finset (ℕ × ℕ)),
      (∑ p ∈ T, x ^ (2 ^ p.1) * y ^ (2 ^ p.2)) ^ (2 ^ i) =
      ∑ p ∈ T, x ^ (2 ^ (p.1 + i)) * y ^ (2 ^ (p.2 + i)) := by
    intro x y i T
    induction T using Finset.induction_on with
    | empty => simp [zero_pow (by positivity : 2 ^ i ≠ 0)]
    | @insert q T hq ih =>
      rw [sum_insert hq, sum_insert hq, k2_add_pow_two_pow, ih, mul_pow,
        ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  have hδeq : δ = RHS₁ + RHS₂ := by
    apply mvPoly_zmod2_eq_of_eval₂
    intro x
    have hrew : ∀ (a b : MvPoly (Fin 3) F2), eval₂ ι x (aeval ![a, b] α) = eval₂ ι
          ![eval₂ ι x a, eval₂ ι x b] α := by
      intro a b
      have hg : ∀ r : MvPoly (Fin 2) F2, eval₂ ι x (aeval ![a, b] r) = eval₂ ι
            ![eval₂ ι x a, eval₂ ι x b] r := fun r => by
        induction r using MvPolynomial.induction_on with
        | C c => simp [algebraMap_eq]
        | add p q hp hq => simp [-MvPolynomial.aeval_eq_bind₁, eval₂_add, hp, hq]
        | mul_X p i ih => fin_cases i <;> simp [-MvPolynomial.aeval_eq_bind₁, eval₂_mul, ih]
      exact hg α
    have hlhs : eval₂ ι x δ = eval₂ ι ![x 0, x 1] α + eval₂ ι ![x 0 + x 1, x 2] α +
        eval₂ ι ![x 1, x 2] α + eval₂ ι ![x 0, x 1 + x 2] α := by
      simp [-MvPolynomial.aeval_eq_bind₁, δ, eval₂_add, hrew]
    rw [hlhs, hcob (x 0) (x 1) (x 2), eval₂_add]; congr 1
    · simp only [RHS₁, eval₂_sum, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X]
      refine sum_congr rfl fun j _ => ?_
      rw [evalAdd, toAddPoly, sum_def, Polynomial.eval₂_finsetSum, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [Polynomial.eval₂_monomial, hpow_sum2, mul_sum, sum_mul]
      exact sum_congr rfl fun p _ => by ring
    · simp only [RHS₂, eval₂_sum, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X]
      refine sum_congr rfl fun k _ => ?_
      rw [mul_pow, k2_add_pow_two_pow, hpow_sum2, hpow_sum2, hpow_sum2, mul_add,
        sum_mul, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun p _ => ?_
      rw [mul_sum, mul_sum, ← sum_add_distrib]; refine sum_congr rfl fun q _ => ?_
      simp only [pow_add]; ring
  let P : MvPoly ℕ F2 := ∑ p ∈ S, X p.1 * X p.2
  let R : MvPoly ℕ F2 := ∑ p ∈ S, (X (p.1 + 1) * (X p.2) ^ 2 + (X p.1) ^ 2 * X (p.2 + 1))
  let shift (i : ℕ) : MvPoly ℕ F2 →ₐ[F2] MvPoly ℕ F2 := rename (· + i)
  let L (i : ℕ) : MvPoly ℕ F2 := ∑ j ∈ range M, C ((A j).coeff i) * X j
  have hrel : (∑ i ∈ range K, shift i P * L i) + (∑ k ∈ Kσ, shift k R) = 0 := by
    have hmon : ∀ r s t : ℕ, (X r * X s * X t : MvPoly ℕ F2) =
        monomial (single r 1 + single s 1 + single t 1) 1 :=
      fun _ _ _ => by simp [X, monomial_mul]
    have hform : ∑ i ∈ range K, shift i P * L i = ∑ j ∈ range M, ∑ i ∈ (A j).support, ∑ p ∈ S,
          C ((A j).coeff i) * (X (p.1 + i) * X (p.2 + i) * X j) := by
      simp only [P, L, shift, map_sum, map_mul, rename_X, sum_mul, mul_sum]
      rw [sum_comm]; refine sum_congr rfl fun j hj => ?_
      have hsub : (A j).support ⊆ range K := fun i hi => mem_range.mpr (hiK j hj i hi)
      rw [← sum_subset hsub (fun i _ hi => by
        rw [Polynomial.notMem_support_iff.mp hi, map_zero]; simp)]
      exact sum_congr rfl fun i _ => sum_congr rfl fun p _ => by ring
    have hformR : ∑ k ∈ Kσ, shift k R = ∑ k ∈ Kσ, ∑ p ∈ S,
        (X (p.1 + 1 + k) * X (p.2 + k) * X (p.2 + k) +
          X (p.1 + k) * X (p.1 + k) * X (p.2 + 1 + k)) := by
      simp only [R, shift, map_sum, map_add, map_mul, rename_X, sq]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    ext μ
    rw [coeff_zero, coeff_add, hform, hformR]
    simp_rw [hmon, coeff_sum, coeff_add, coeff_C_mul, coeff_monomial, mul_ite, mul_one, mul_zero]
    by_cases hex : ∃ (r s t : ℕ), r < B ∧ s < B ∧ t < B ∧ μ = single r 1 + single s 1 + single t 1
    · obtain ⟨r, s, t, hr, hs, ht, rfl⟩ := hex
      have hshuf := ga_three_coboundary_shuffle α r s t B hr hs ht
      have hδeq' : aeval ![X 0, X 1] α + aeval ![X 0 + X 1, X 2] α + aeval ![X 1, X 2] α +
          aeval ![X 0, X 1 + X 2] α = RHS₁ + RHS₂ := hδeq
      rw [hδeq'] at hshuf; simp only [coeff_add, sum_add_distrib] at hshuf
      refine (congr_arg₂ (· + ·) ?_ ?_).symm.trans hshuf
      · dsimp only [RHS₁]; rw [sum_congr rfl fun u _ => coeff_sum (range M) _ _, sum_comm]
        refine sum_congr rfl fun j hj => ?_
        rw [sum_congr rfl fun u _ => coeff_sum (A j).support _ _, sum_comm]
        refine sum_congr rfl fun i hi => ?_
        rw [sum_congr rfl fun u _ => coeff_sum S _ _, sum_comm]
        refine sum_congr rfl fun p hp => ?_
        simp_rw [coeff_C_mul]
        have hp2 : p.2 ≤ S.sup (fun q => q.2) := le_sup (f := fun q => q.2) hp
        have hp1 : p.1 ≤ p.2 := hSle p hp; have hi' : i < K := hiK j hj i hi
        have hBd : B = S.sup (fun q => q.2) + K + Kσ.sup id + M + 3 := rfl
        have h3 : j < B := by rw [mem_range] at hj; omega
        rw [← mul_sum, shuffle_single_coeff B _ _ _ r s t (by omega) (by omega) h3 hr hs ht,
          mul_ite, mul_one, mul_zero]
      · dsimp only [RHS₂]; rw [sum_congr rfl fun u _ => coeff_sum Kσ _ _, sum_comm]
        refine sum_congr rfl fun k hk => ?_
        simp_rw [coeff_sum, coeff_add]
        have hkB : k ≤ Kσ.sup id := le_sup (f := id) hk
        have hBd : B = S.sup (fun q => q.2) + K + Kσ.sup id + M + 3 := rfl
        have hbnd : S.sup (fun x => x.2) + 1 + k < B := by omega
        rw [sum_add_distrib, ← shuffle_partA S hSle B k r s t hbnd hr hs ht,
          ← shuffle_partB S hSle B k r s t hbnd hr hs ht, ← sum_add_distrib]
        exact sum_congr rfl fun _ _ => by simp only [sum_add_distrib]
    · rw [sum_eq_zero, sum_eq_zero, add_zero]
      · intro k hk; refine sum_eq_zero fun p hp => ?_
        have hkB : k ≤ Kσ.sup id := le_sup (f := id) hk
        have hp2 : p.2 ≤ S.sup (fun q => q.2) := le_sup (f := fun q => q.2) hp
        have hp1 : p.1 ≤ p.2 := hSle p hp
        have hBd : B = S.sup (fun q => q.2) + K + Kσ.sup id + M + 3 := rfl
        have h1 : p.1 + 1 + k < B := by omega
        have h2 : p.2 + 1 + k < B := by omega
        rw [if_neg (fun e => hex ⟨_, _, _, h1, by omega, by omega, e.symm⟩),
          if_neg (fun e => hex ⟨_, _, _, by omega, by omega, h2, e.symm⟩), add_zero]
      · intro j hj; refine sum_eq_zero fun i hi => sum_eq_zero fun p hp => ?_
        rw [if_neg]; intro he; apply hex
        have hp2 : p.2 ≤ S.sup (fun q => q.2) := le_sup (f := fun q => q.2) hp
        have hp1 : p.1 ≤ p.2 := hSle p hp; have hi' : i < K := hiK j hj i hi
        have hBd : B = S.sup (fun q => q.2) + K + Kσ.sup id + M + 3 := rfl
        have h1 : p.1 + i < B := by omega
        have h2 : p.2 + i < B := by omega
        have h3 : j < B := by rw [mem_range] at hj; omega
        exact ⟨p.1 + i, p.2 + i, j, h1, h2, h3, he.symm⟩
  exact shuffle_poly_false S hSle hSnon hSeven hD1 M K A hγ1 hiK Kσ hrel

/-- The left kernel of an alternating bi-additive `ZMod 2`-polynomial form on `K2 × K2` that does
not vanish identically on `{0, 1}^2` is finite. -/
private lemma biadd_alt_ker_finite_of_f2_nonzero (β : MvPoly (Fin 2 ⊕ Fin 2) F2)
    (haddL : ∀ p₁ p₂ q : Fin 2 → K2, eval₂ ι (elim (p₁ + p₂) q) β =
        eval₂ ι (elim p₁ q) β + eval₂ ι (elim p₂ q) β)
    (haddR : ∀ p q₁ q₂ : Fin 2 → K2, eval₂ ι (elim p (q₁ + q₂)) β =
        eval₂ ι (elim p q₁) β + eval₂ ι (elim p q₂) β)
    (halt : ∀ p : Fin 2 → K2, eval₂ ι (elim p p) β = 0)
    (hf2 : ∃ p₀ q₀ : Fin 2 → K2, (∀ i, IsF2 (p₀ i)) ∧ (∀ i, IsF2 (q₀ i)) ∧
      eval₂ ι (elim p₀ q₀) β ≠ 0) :
    {p : Fin 2 → K2 | ∀ q : Fin 2 → K2, eval₂ ι (elim p q) β = 0}.Finite := by
  let B (p q : Fin 2 → K2) : K2 := eval₂ ι (elim p q) β
  have hBaddL : ∀ p₁ p₂ q, B (p₁ + p₂) q = B p₁ q + B p₂ q := haddL
  have hBaddR : ∀ p q₁ q₂, B p (q₁ + q₂) = B p q₁ + B p q₂ := haddR
  have hB0L : ∀ q, B 0 q = 0 := fun q => by
    have h := hBaddL 0 0 q; rw [add_zero] at h; exact add_eq_left.mp h.symm
  have hB0R : ∀ p, B p 0 = 0 := fun p => by
    have h := hBaddR p 0 0; rw [add_zero] at h; exact add_eq_left.mp h.symm
  have hB00 : B ![1, 0] ![1, 0] = 0 := halt ![1, 0]
  have hB11 : B ![0, 1] ![0, 1] = 0 := halt ![0, 1]
  have hsplit : ∀ p : Fin 2 → K2, p = ![p 0, 0] + ![0, p 1] := by
    intro p; ext i; fin_cases i <;> simp
  have hB01_eq : B ![1, 0] ![0, 1] = B ![0, 1] ![1, 0] := by
    have h := halt ![1, 1]
    have h11 : (![1, 1] : Fin 2 → K2) = ![1, 0] + ![0, 1] := by ext i; fin_cases i <;> simp
    change B ![1, 1] ![1, 1] = 0 at h
    rw [h11, hBaddL, hBaddR, hBaddR, hB00, hB11, zero_add, add_zero] at h
    exact k2_eq_of_add_eq_zero h
  have hB01_ne : B ![1, 0] ![0, 1] ≠ 0 := by
    obtain ⟨p₀, q₀, hp₀, hq₀, hne⟩ := hf2; change B p₀ q₀ ≠ 0 at hne
    intro hz; apply hne
    have hf2_entry : ∀ (u v : K2) (i j : Fin 2), IsF2 u → IsF2 v →
        B (Pi.single i u) (Pi.single j v) = 0 := by
      intro u v i j hu hv
      rcases (isF2_iff u).mp hu with rfl | rfl
      · simpa [Pi.single_zero] using hB0L _
      · rcases (isF2_iff v).mp hv with rfl | rfl
        · simpa [Pi.single_zero] using hB0R _
        · have e0 : Pi.single (0 : Fin 2) (1 : K2) = ![1, 0] := by ext t; fin_cases t <;> rfl
          have e1 : Pi.single (1 : Fin 2) (1 : K2) = ![0, 1] := by ext t; fin_cases t <;> rfl
          fin_cases i <;> fin_cases j <;> simp [e0, e1, hB00, hB11, hz, ← hB01_eq]
    have e0 : ∀ a : K2, (![a, 0] : Fin 2 → K2) = Pi.single 0 a := by
      intro a; ext t; fin_cases t <;> simp
    have e1 : ∀ a : K2, (![0, a] : Fin 2 → K2) = Pi.single 1 a := by
      intro a; ext t; fin_cases t <;> simp
    rw [hsplit p₀, hsplit q₀, hBaddL, hBaddR, hBaddR, e0, e1, e0, e1,
      hf2_entry _ _ _ _ (hp₀ 0) (hq₀ 0), hf2_entry _ _ _ _ (hp₀ 0) (hq₀ 1),
      hf2_entry _ _ _ _ (hp₀ 1) (hq₀ 0), hf2_entry _ _ _ _ (hp₀ 1) (hq₀ 1)]
    simp
  let sub (i j : Fin 2) : MvPoly (Fin 2) F2 := aeval (elim (Pi.single i (X 0))
      (Pi.single j (X 1))) β
  have hsub_ev : ∀ (i j : Fin 2) (a b : K2),
      eval₂ ι ![a, b] (sub i j) = B (Pi.single i a) (Pi.single j b) := by
    intro i j a b
    have hg : ∀ r : MvPoly (Fin 2 ⊕ Fin 2) F2, eval₂ ι ![a, b] (aeval (elim (Pi.single i (X 0))
            (Pi.single j (X 1))) r) =
        eval₂ ι (elim (Pi.single i a) (Pi.single j b)) r := fun r => by
      induction r using MvPolynomial.induction_on with
      | C c => simp [algebraMap_eq]
      | add u v hu hv => simp [-MvPolynomial.aeval_eq_bind₁, eval₂_add, hu, hv]
      | mul_X u s ih =>
        simp only [map_mul, eval₂_mul, ih, aeval_X, eval₂_X]
        cases s with
        | inl t => by_cases h : t = i <;> simp [h, Pi.single_eq_of_ne]
        | inr t => by_cases h : t = j <;> simp [h, Pi.single_eq_of_ne]
    exact hg β
  have hdecomp : ∀ i j : Fin 2, ∃ (M : ℕ) (A : ℕ → F2[X]), (∀ s, M ≤ s → A s = 0) ∧
      ∀ a b : K2, B (Pi.single i a) (Pi.single j b) =
        ∑ s ∈ range M, evalAdd (A s) a * b ^ (2 ^ s) := by
    intro i j; obtain ⟨M, A, hA, hev⟩ := biadd_poly_decomp (sub i j)
      (fun a₁ a₂ b => by simp only [hsub_ev, Pi.single_add, hBaddL])
      (fun a b₁ b₂ => by simp only [hsub_ev, Pi.single_add, hBaddR])
    exact ⟨M, A, hA, fun a b => by rw [← hsub_ev, hev]⟩
  obtain ⟨M00, R, hR0, hR⟩ := hdecomp 0 0; obtain ⟨M10, T, hT0, hT⟩ := hdecomp 1 0
  obtain ⟨M01, P, hP0, hP⟩ := hdecomp 0 1; obtain ⟨M11, Q, hQ0, hQ⟩ := hdecomp 1 1
  let M := max (max M00 M10) (max M01 M11)
  have hext : ∀ {M' : ℕ} {A : ℕ → F2[X]}, M' ≤ M → (∀ s, M' ≤ s → A s = 0) →
      ∀ a b : K2, ∑ s ∈ range M', evalAdd (A s) a * b ^ (2 ^ s) =
        ∑ s ∈ range M, evalAdd (A s) a * b ^ (2 ^ s) := by
    intro M' A hle hA a b; refine sum_subset (Finset.range_mono hle) fun s _ hs => ?_
    rw [mem_range] at hs; rw [hA s (by omega), evalAdd_zero_left, zero_mul]
  have hrow1 : ∀ p : Fin 2 → K2, (∀ q, B p q = 0) →
      ∀ s : ℕ, evalAdd (P s) (p 0) + evalAdd (Q s) (p 1) = 0 := by
    intro p hp s
    by_cases hs : s < M
    · let F : K2[X] := ∑ t ∈ range M,
        Polynomial.monomial (2 ^ t) (evalAdd (P t) (p 0) + evalAdd (Q t) (p 1))
      have hF0 : F = 0 := poly_k2_eq_zero F fun b => by
        simp only [F, eval_finsetSum, Polynomial.eval_monomial, add_mul, sum_add_distrib]
        rw [← hext (le_trans (le_max_left _ _) (le_max_right _ _)) hP0,
          ← hext (le_trans (le_max_right _ _) (le_max_right _ _)) hQ0,
          ← hP, ← hQ, ← haddL]
        have heq : Pi.single (0 : Fin 2) (p 0) + Pi.single 1 (p 1) = p := by
          ext t; fin_cases t <;> simp
        rw [heq]; exact hp _
      have hc := congr_arg (fun f => f.coeff (2 ^ s)) hF0
      simp only [F, finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at hc
      rw [sum_eq_single s (fun t _ hts =>
          if_neg fun h => hts (pow_right_injective (by norm_num) h))
        (fun hn => (hn (mem_range.mpr hs)).elim), if_pos rfl] at hc
      exact hc
    · have hsM : M ≤ s := Nat.le_of_not_lt hs
      rw [hP0 s (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hsM),
        hQ0 s (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hsM),
        evalAdd_zero_left, evalAdd_zero_left, add_zero]
  have hrow0 : ∀ p : Fin 2 → K2, (∀ q, B p q = 0) →
      ∀ s : ℕ, evalAdd (R s) (p 0) + evalAdd (T s) (p 1) = 0 := by
    intro p hp s
    by_cases hs : s < M
    · let F : K2[X] := ∑ t ∈ range M,
        Polynomial.monomial (2 ^ t) (evalAdd (R t) (p 0) + evalAdd (T t) (p 1))
      have hF0 : F = 0 := poly_k2_eq_zero F fun a => by
        simp only [F, eval_finsetSum, Polynomial.eval_monomial, add_mul, sum_add_distrib]
        rw [← hext (le_trans (le_max_left _ _) (le_max_left _ _)) hR0,
          ← hext (le_trans (le_max_right _ _) (le_max_left _ _)) hT0,
          ← hR, ← hT, ← haddL]
        have heq : Pi.single (0 : Fin 2) (p 0) + Pi.single 1 (p 1) = p := by
          ext t; fin_cases t <;> simp
        rw [heq]; exact hp _
      have hc := congr_arg (fun f => f.coeff (2 ^ s)) hF0
      simp only [F, finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at hc
      rw [sum_eq_single s (fun t _ hts =>
          if_neg fun h => hts (pow_right_injective (by norm_num) h))
        (fun hn => (hn (mem_range.mpr hs)).elim), if_pos rfl] at hc
      exact hc
    · have hsM : M ≤ s := Nat.le_of_not_lt hs
      rw [hR0 s (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hsM),
        hT0 s (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hsM),
        evalAdd_zero_left, evalAdd_zero_left, add_zero]
  have hev1 : ∀ (U : F2[X]), evalAdd U 1 = ι (U.eval 1) := by
    intro U
    induction U using Polynomial.induction_on' with
    | add a b ha hb => simp [evalAdd_add_left, ha, hb]
    | monomial i c => simp [evalAdd, toAddPoly_monomial]
  have : Fact (Nat.Prime 2) := ⟨prime_two⟩; have hsumP : ∑ s ∈ range M, (P s).eval 1 = 1 := by
    have h := hP 1 1; rw [hext (le_trans (le_max_left _ _) (le_max_right _ _)) hP0] at h
    simp only [one_pow, mul_one, hev1, ← map_sum] at h
    have e0 : Pi.single (0 : Fin 2) (1 : K2) = ![1, 0] := by ext t; fin_cases t <;> rfl
    have e1 : Pi.single (1 : Fin 2) (1 : K2) = ![0, 1] := by ext t; fin_cases t <;> rfl
    rw [e0, e1] at h
    rcases zmod2_eq_zero_or_one (∑ s ∈ range M, (P s).eval 1) with hz | h1
    · rw [hz, map_zero] at h; exact (hB01_ne h).elim
    · exact h1
  have hsumT : ∑ s ∈ range M, (T s).eval 1 = 1 := by
    have h := hT 1 1; rw [hext (le_trans (le_max_right _ _) (le_max_left _ _)) hT0] at h
    simp only [one_pow, mul_one, hev1, ← map_sum] at h
    have e0 : Pi.single (0 : Fin 2) (1 : K2) = ![1, 0] := by ext t; fin_cases t <;> rfl
    have e1 : Pi.single (1 : Fin 2) (1 : K2) = ![0, 1] := by ext t; fin_cases t <;> rfl
    rw [e0, e1, ← hB01_eq] at h
    rcases zmod2_eq_zero_or_one (∑ s ∈ range M, (T s).eval 1) with hz | h1
    · rw [hz, map_zero] at h; exact (hB01_ne h).elim
    · exact h1
  have hsumQ : ∑ s ∈ range M, (Q s).eval 1 = 0 := by
    have h := hQ 1 1; rw [hext (le_trans (le_max_right _ _) (le_max_right _ _)) hQ0] at h
    simp only [one_pow, mul_one, hev1, ← map_sum] at h
    have e1 : Pi.single (1 : Fin 2) (1 : K2) = ![0, 1] := by ext t; fin_cases t <;> rfl
    rw [e1, hB11] at h; exact ι.injective (by simpa using h.symm)
  have hdet_exists : ∃ (A₁ B₁ A₂ B₂ : F2[X]), A₁ * B₂ + A₂ * B₁ ≠ 0 ∧
      ∀ p : Fin 2 → K2, (∀ q, B p q = 0) → evalAdd A₁ (p 0) + evalAdd B₁ (p 1) = 0 ∧
        evalAdd A₂ (p 0) + evalAdd B₂ (p 1) = 0 := by
    by_contra hno
    have hall : ∀ (A₁ B₁ A₂ B₂ : F2[X]), (∀ p : Fin 2 → K2, (∀ q, B p q = 0) →
          evalAdd A₁ (p 0) + evalAdd B₁ (p 1) = 0 ∧
          evalAdd A₂ (p 0) + evalAdd B₂ (p 1) = 0) →
        A₁ * B₂ = A₂ * B₁ := by
      intro A₁ B₁ A₂ B₂ h; have hz : A₁ * B₂ + A₂ * B₁ = 0 := by
        by_contra hne; exact hno ⟨A₁, B₁, A₂, B₂, hne, h⟩
      calc A₁ * B₂ = A₁ * B₂ + (A₂ * B₁ + A₂ * B₁) := by rw [poly_zmod2_add_self, add_zero]
        _ = (A₁ * B₂ + A₂ * B₁) + A₂ * B₁ := (add_assoc _ _ _).symm
        _ = A₂ * B₁ := by rw [hz, zero_add]
    have hPs0 : ∃ s₀ ∈ range M, P s₀ ≠ 0 := by
      by_contra h0; have : ∑ s ∈ range M, (P s).eval 1 = 0 := sum_eq_zero fun s hs => by
        have : P s = 0 := by by_contra hne; exact h0 ⟨s, hs, hne⟩
        simp [this]
      rw [hsumP] at this; exact one_ne_zero this
    obtain ⟨s₀, _, hPne⟩ := hPs0
    classical
    let d := EuclideanDomain.gcd (P s₀) (Q s₀)
    have hdne : d ≠ 0 := fun hz => hPne ((EuclideanDomain.gcd_eq_zero_iff.mp hz).1)
    obtain ⟨α, hα⟩ := EuclideanDomain.gcd_dvd_left (P s₀) (Q s₀)
    obtain ⟨β₀, hβ⟩ := EuclideanDomain.gcd_dvd_right (P s₀) (Q s₀)
    have hαne : α ≠ 0 := fun hz => hPne (by rw [hα, hz, mul_zero])
    have hcop : IsCoprime α β₀ := by
      refine ⟨EuclideanDomain.gcdA (P s₀) (Q s₀), EuclideanDomain.gcdB (P s₀) (Q s₀), ?_⟩
      apply mul_left_cancel₀ hdne
      have hbez : d = P s₀ * EuclideanDomain.gcdA (P s₀) (Q s₀) +
          Q s₀ * EuclideanDomain.gcdB (P s₀) (Q s₀) :=
        EuclideanDomain.gcd_eq_gcd_ab (P s₀) (Q s₀)
      calc d * (EuclideanDomain.gcdA (P s₀) (Q s₀) * α + EuclideanDomain.gcdB (P s₀) (Q s₀) * β₀)
          = d * α * EuclideanDomain.gcdA (P s₀) (Q s₀) +
              d * β₀ * EuclideanDomain.gcdB (P s₀) (Q s₀) := by ring
        _ = P s₀ * EuclideanDomain.gcdA (P s₀) (Q s₀) +
              Q s₀ * EuclideanDomain.gcdB (P s₀) (Q s₀) := by rw [← hα, ← hβ]
        _ = d * 1 := by rw [← hbez, mul_one]
    have hPQ : ∀ s, ∃ lam : F2[X], P s = α * lam ∧ Q s = β₀ * lam := by
      intro s
      have hdet := hall (P s) (Q s) (P s₀) (Q s₀) fun p hp => ⟨hrow1 p hp s, hrow1 p hp s₀⟩
      have hcanc : P s * β₀ = Q s * α := mul_left_cancel₀ hdne (by
        calc d * (P s * β₀) = P s * (d * β₀) := by ring
          _ = P s * Q s₀ := by rw [← hβ]
          _ = Q s * P s₀ := by rw [hdet, mul_comm]
          _ = Q s * (d * α) := by rw [hα]
          _ = d * (Q s * α) := by ring)
      obtain ⟨u, v, huv⟩ := hcop; refine ⟨u * P s + v * Q s, ?_, ?_⟩
      · calc P s = (u * α + v * β₀) * P s := by rw [huv, one_mul]
          _ = u * α * P s + v * (P s * β₀) := by ring
          _ = u * α * P s + v * (Q s * α) := by rw [hcanc]
          _ = α * (u * P s + v * Q s) := by ring
      · calc Q s = (u * α + v * β₀) * Q s := by rw [huv, one_mul]
          _ = u * (Q s * α) + v * β₀ * Q s := by ring
          _ = u * (P s * β₀) + v * β₀ * Q s := by rw [← hcanc]
          _ = β₀ * (u * P s + v * Q s) := by ring
    choose lam hlam using hPQ
    have hTdiv : ∀ s, ∃ mu : F2[X], T s = β₀ * mu := by
      intro s
      have hdet := hall (R s) (T s) (P s₀) (Q s₀) fun p hp => ⟨hrow0 p hp s, hrow1 p hp s₀⟩
      have hcanc : R s * β₀ = T s * α := mul_left_cancel₀ hdne (by
        calc d * (R s * β₀) = R s * (d * β₀) := by ring
          _ = R s * Q s₀ := by rw [← hβ]
          _ = T s * P s₀ := by rw [hdet, mul_comm]
          _ = T s * (d * α) := by rw [hα]
          _ = d * (T s * α) := by ring)
      obtain ⟨u, v, huv⟩ := hcop; refine ⟨u * R s + v * T s, ?_⟩
      calc T s = (u * α + v * β₀) * T s := by rw [huv, one_mul]
        _ = u * (T s * α) + v * β₀ * T s := by ring
        _ = u * (R s * β₀) + v * β₀ * T s := by rw [← hcanc]
        _ = β₀ * (u * R s + v * T s) := by ring
    choose mu hmu using hTdiv
    have hlam1 : ∑ s ∈ range M, (lam s).eval 1 = 1 := by
      have : α.eval 1 * ∑ s ∈ range M, (lam s).eval 1 = 1 := by
        conv_rhs => rw [← hsumP]
        rw [mul_sum]; exact sum_congr rfl fun s _ => by rw [(hlam s).1, eval_mul]
      rcases zmod2_eq_zero_or_one (∑ s ∈ range M, (lam s).eval 1) with hz | h1
      · rw [hz, mul_zero] at this; exact (zero_ne_one this).elim
      · exact h1
    have hβ1 : β₀.eval 1 = 1 := by
      have : β₀.eval 1 * ∑ s ∈ range M, (mu s).eval 1 = 1 := by
        conv_rhs => rw [← hsumT]
        rw [mul_sum]; exact sum_congr rfl fun s _ => by rw [hmu s, eval_mul]
      rcases zmod2_eq_zero_or_one (β₀.eval 1) with hz | h1
      · rw [hz, zero_mul] at this; exact (zero_ne_one this).elim
      · exact h1
    have hQ1 : ∑ s ∈ range M, (Q s).eval 1 = 1 := by
      have : ∑ s ∈ range M, (Q s).eval 1 = β₀.eval 1 * ∑ s ∈ range M, (lam s).eval 1 := by
        rw [mul_sum]; refine sum_congr rfl fun s _ => by simp [(hlam s).2]
      rw [this, hβ1, hlam1, mul_one]
    exact zero_ne_one (hsumQ.symm.trans hQ1)
  obtain ⟨A₁, B₁, A₂, B₂, hΔ, hsys⟩ := hdet_exists
  set Δ := A₁ * B₂ + A₂ * B₁
  have hmem : ∀ p : Fin 2 → K2, (∀ q, B p q = 0) →
      p ∈ Set.pi Set.univ (fun _ : Fin 2 => {a : K2 | evalAdd Δ a = 0}) := by
    intro p hp i _; obtain ⟨h1, h2⟩ := hsys p hp
    have he1 : evalAdd A₁ (p 0) = evalAdd B₁ (p 1) := k2_eq_of_add_eq_zero h1
    have he2 : evalAdd A₂ (p 0) = evalAdd B₂ (p 1) := k2_eq_of_add_eq_zero h2
    fin_cases i
    · change evalAdd Δ (p 0) = 0
      rw [evalAdd_add_left, mul_comm A₁ B₂, mul_comm A₂ B₁, evalAdd_mul, evalAdd_mul,
        he1, he2, ← evalAdd_mul, ← evalAdd_mul, mul_comm B₁ B₂, k2_add_self]
    · change evalAdd Δ (p 1) = 0
      rw [evalAdd_add_left, evalAdd_mul, evalAdd_mul, ← he1, ← he2,
        ← evalAdd_mul, ← evalAdd_mul, mul_comm A₁ A₂, k2_add_self]
  exact (Set.Finite.pi fun _ => evalAdd_ker_finite hΔ).subset hmem

end FieldPrelim

/-! ### Section 2: Right-translation comodule and upper-unitriangular embedding over `ZMod 2` -/

section Unitriangular

/-- Burnside-Kolchin theorem over the algebraically closed field `K2`: a multiplicative submonoid
of endomorphisms of a finite-dimensional nonzero `K2`-vector space consisting of unipotent maps
fixes a common nonzero vector. -/
private lemma kolchin_fixed_vec :
    ∀ N : ℕ, ∀ (W : Type) [AddCommGroup W] [Module K2 W] [FiniteDimensional K2 W],
      0 < Module.finrank K2 W → Module.finrank K2 W ≤ N →
      ∀ (S : Set (Module.End K2 W)), (1 : Module.End K2 W) ∈ S → (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) →
        (∀ a ∈ S, IsNilpotent (a - 1)) →
        ∃ w : W, w ≠ 0 ∧ ∀ a ∈ S, a w = w
  | N, W, _, _, _, hpos, hle, S, h1, hmul, hnil => by
    have : Fact (Nat.Prime 2) := ⟨prime_two⟩
    let Inv (U : Submodule K2 W) : Prop := 0 < Module.finrank K2 U ∧ ∀ a ∈ S, ∀ u ∈ U, a u ∈ U
    have htop : Inv ⊤ := ⟨by simpa using hpos, fun _ _ _ _ => Submodule.mem_top⟩
    let dims : Set ℕ := {d | ∃ U : Submodule K2 W, Inv U ∧ Module.finrank K2 U = d}
    have hdims : dims.Nonempty := ⟨_, ⊤, htop, rfl⟩
    classical
    let dmin : ℕ := Nat.find hdims; obtain ⟨U, hUinv, hUdim⟩ := Nat.find_spec hdims
    have hUmin : ∀ V : Submodule K2 W, Inv V → dmin ≤ Module.finrank K2 V := fun V hV =>
      Nat.find_min' hdims ⟨V, hV, rfl⟩
    by_cases hUlt : Module.finrank K2 U < Module.finrank K2 W
    · let res (a : {f : Module.End K2 W // f ∈ S}) : Module.End K2 U :=
        a.1.restrict (hUinv.2 a.1 a.2)
      let SU : Set (Module.End K2 U) := Set.range res
      have h1U : (1 : Module.End K2 U) ∈ SU := ⟨⟨1, h1⟩, by ext; rfl⟩
      have hmulU : ∀ x ∈ SU, ∀ y ∈ SU, x * y ∈ SU := by
        rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
        exact ⟨⟨a.1 * b.1, hmul a.1 a.2 b.1 b.2⟩, by ext; rfl⟩
      have hnilU : ∀ x ∈ SU, IsNilpotent (x - 1) := by
        rintro _ ⟨a, rfl⟩
        obtain ⟨r, hr⟩ := hnil a.1 a.2; refine ⟨r, ?_⟩
        ext u; have hpow : ∀ m : ℕ, (((res a - 1) ^ m) u : W) = ((a.1 - 1) ^ m) u.1 := by
          intro m
          induction m with
          | zero => rfl
          | succ m ih =>
            simp only [pow_succ', Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply,
              Submodule.coe_sub, ← ih]
            rfl
        simpa [hr] using hpow r
      have hNpos : 0 < N := lt_of_lt_of_le hpos hle
      obtain ⟨u, hune, hufix⟩ := kolchin_fixed_vec (N - 1) U hUinv.1 (by omega) SU h1U hmulU hnilU
      refine ⟨u.1, fun hz => hune (Subtype.ext hz), fun a ha => ?_⟩
      exact congr_arg Subtype.val (hufix (res ⟨a, ha⟩) ⟨⟨a, ha⟩, rfl⟩)
    · have hUtop : U = ⊤ := Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le U)
        (by omega))
      have hsimple : ∀ V : Submodule K2 W, (∀ a ∈ S, ∀ v ∈ V, a v ∈ V) → V = ⊥ ∨ V = ⊤ := by
        intro V hV
        by_cases hVb : V = ⊥
        · exact Or.inl hVb
        · right
          have hVpos : 0 < Module.finrank K2 V := Module.finrank_pos_iff_exists_ne_zero.mpr (by
            obtain ⟨v, hv, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVb
            exact ⟨⟨v, hv⟩, fun hz => hne (congr_arg Subtype.val hz)⟩)
          have hge := hUmin V ⟨hVpos, hV⟩
          have hdt : dmin = Module.finrank K2 W :=
            hUdim.symm.trans (by rw [hUtop]; exact finrank_top K2 W)
          rw [hdt] at hge
          exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le V) hge)
      let A : Subalgebra K2 (Module.End K2 W) := Algebra.adjoin K2 S
      have hAspan : Subalgebra.toSubmodule A = Submodule.span K2 S := by
        apply le_antisymm
        · change (Algebra.adjoin K2 S).toSubmodule ≤ Submodule.span K2 S
          rw [Algebra.adjoin_eq_span]; refine Submodule.span_mono ?_
          intro x hx
          induction hx using Submonoid.closure_induction with
          | mem s hs => exact hs
          | one => exact h1
          | mul _ _ _ _ ha hb => exact hmul _ ha _ hb
        · intro x hx; exact Submodule.span_le.mpr Algebra.subset_adjoin hx
      have : Nontrivial W := Module.finrank_pos_iff.mp hpos
      have : IsSimpleModule A W := (isSimpleModule_iff A W).mpr ⟨fun V => by
        let VK : Submodule K2 W :=
          { carrier := V, add_mem' := V.add_mem, zero_mem' := V.zero_mem
            smul_mem' := fun c v hv => by
              simpa using V.smul_mem (algebraMap K2 A c) hv }
        have hVK : ∀ a ∈ S, ∀ v ∈ VK, a v ∈ VK := fun a ha v hv =>
          V.smul_mem ⟨a, Algebra.subset_adjoin ha⟩ hv
        rcases hsimple VK hVK with hb | ht
        · left; ext x; exact SetLike.ext_iff.mp hb x
        · right; ext x; exact SetLike.ext_iff.mp ht x⟩
      have hschur : ∀ φ : Module.End A W, ∃ c : K2, ∀ w : W, φ w = c • w := by
        intro φ
        let φK : Module.End K2 W :=
          { toFun := φ, map_add' := φ.map_add
            map_smul' := fun c w => φ.map_smul (algebraMap K2 A c) w }
        obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue φK
        let ψ : Module.End A W :=
          { toFun := fun w => φ w - c • w
            map_add' := fun x y => by simp [map_add, smul_add]; abel
            map_smul' := fun r x => by
              change φ (r.1 x) - c • (r.1 x) = r.1 (φ x - c • x)
              have hφr : φ (r.1 x) = r.1 (φ x) := φ.map_smul r x
              rw [hφr, map_sub, map_smul] }
        have hker_ne : LinearMap.ker ψ ≠ ⊥ := by
          obtain ⟨v, hv, hvne⟩ := hc.exists_hasEigenvector
          intro hb; apply hvne; have : v ∈ LinearMap.ker ψ := by
            change φK v - c • v = 0; rw [Module.End.mem_eigenspace_iff.mp hv, sub_self]
          rwa [hb, Submodule.mem_bot] at this
        have hker_top : LinearMap.ker ψ = ⊤ :=
          (eq_bot_or_eq_top (LinearMap.ker ψ)).resolve_left hker_ne
        refine ⟨c, fun w => sub_eq_zero.mp ?_⟩
        have : w ∈ LinearMap.ker ψ := hker_top ▸ Submodule.mem_top; exact this
      have hAtop : ∀ f : Module.End K2 W, f ∈ A := by
        intro f
        let fE : Module.End (Module.End A W) W :=
          { toFun := f, map_add' := f.map_add
            map_smul' := fun φ w => by
              obtain ⟨c, hc⟩ := hschur φ; change f (φ w) = φ (f w)
              rw [hc w, hc (f w), f.map_smul] }
        let b := Module.finBasis K2 W
        obtain ⟨r, hr⟩ := jacobson_density fE (univ.image b)
        have heq : r.1 = f := b.ext fun i => (hr (b i) (mem_image.mpr ⟨i, mem_univ i, rfl⟩)).symm
        exact heq ▸ r.2
      have htr_zero : ∀ a ∈ S, ∀ f : Module.End K2 W, LinearMap.trace K2 W ((a - 1) * f) = 0 := by
        intro a ha f; have hmem : f ∈ Submodule.span K2 S := hAspan ▸ hAtop f
        refine Submodule.span_induction (fun s hs => ?_) (by simp)
          (fun x y _ _ hx hy => by simp [mul_add, hx, hy])
          (fun c x _ hx => by simp [hx]) hmem
        have hsub : (a - 1) * s = (a * s - 1) - (s - 1) := by simp [sub_mul]
        rw [hsub, map_sub,
          (LinearMap.isNilpotent_trace_of_isNilpotent (hnil (a * s) (hmul a ha s hs))).eq_zero,
          (LinearMap.isNilpotent_trace_of_isNilpotent (hnil s hs)).eq_zero, sub_self]
      obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W); refine ⟨w₀, hw₀, fun a ha => sub_eq_zero.mp ?_⟩
      change (a - 1) w₀ = 0; by_contra hne
      let b := Module.finBasis K2 W
      have hex : ∃ i, b.repr ((a - 1) w₀) i ≠ 0 := by
        by_contra hall
        apply hne (b.repr.injective ?_)
        ext i; simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
        by_contra hi; exact hall ⟨i, hi⟩
      obtain ⟨i, hi⟩ := hex
      let f : Module.End K2 W := b.constr K2 fun j => if j = i then w₀ else 0
      have htr := htr_zero a ha f; rw [LinearMap.trace_eq_matrix_trace K2 b, Matrix.trace] at htr
      simp only [Matrix.diag, LinearMap.toMatrix_apply, Module.End.mul_apply, f,
        Module.Basis.constr_basis] at htr
      rw [sum_eq_single i (fun j _ hji => by simp [if_neg hji])
        (fun hn => (hn (mem_univ i)).elim), if_pos rfl] at htr
      exact hi htr

/-- `ZMod 2`-basis descent: a collection of `K2`-linear independence and fixed-vector facts for
matrices of `ZMod 2`-polynomials. -/
private lemma mvPoly_map_iota_linearIndependent {σ : Type} {N : ℕ}
    {b : Fin N → MvPoly σ F2} (hb : LinearIndependent F2 b)
    (c : Fin N → K2) (h : ∑ i : Fin N, c i • MvPolynomial.map ι (b i) = 0) :
    c = 0 := by
  have : Fact (Nat.Prime 2) := ⟨prime_two⟩
  let e := Module.Basis.ofVectorSpace F2 K2
  ext i₀; apply e.repr.injective
  ext α; simp only [Finsupp.coe_zero, Pi.zero_apply, map_zero]
  have hlin : ∑ i : Fin N, (e.repr (c i) α) • b i = 0 := by
    ext μ
    simp only [coeff_sum, coeff_smul, smul_eq_mul, coeff_zero]
    have hc := congr_arg (fun p => e.repr (coeff μ p) α) h
    simp only [coeff_sum, coeff_smul, coeff_map,
      smul_eq_mul, coeff_zero, map_zero, map_sum, Finsupp.coe_finsetSum,
      Finset.sum_apply, Finsupp.coe_zero, Pi.zero_apply] at hc
    have hmul : ∀ (x : K2) (r : F2), e.repr (x * ι r) α = e.repr x α * r := by
      intro x r
      rcases zmod2_eq_zero_or_one r with rfl | rfl <;> simp
    simpa only [hmul] using hc
  exact Fintype.linearIndependent_iff.mp hb (fun i => e.repr (c i) α) hlin i₀

private lemma f2_common_fixed_vec {n N : ℕ} (hN : 0 < N) (ρ : Fin N → Fin N → MvPoly (Fin n) F2)
    (h1 : ∀ i j, eval₂ ι 0 (ρ i j) = (1 : Matrix (Fin N) (Fin N) K2) i j)
    (hclosed : ∀ x y : Fin n → K2, ∃ z : Fin n → K2, (Matrix.of fun i j => eval₂ ι x (ρ i j)) *
      (Matrix.of fun i j => eval₂ ι y (ρ i j)) =
      Matrix.of fun i j => eval₂ ι z (ρ i j))
    (hnil : ∀ x : Fin n → K2, ∃ r : ℕ, ((Matrix.of fun i j => eval₂ ι x (ρ i j)) - 1) ^ r = 0) :
    ∃ w : Fin N → F2, w ≠ 0 ∧ ∀ (x : Fin n → K2) (i : Fin N),
        ∑ j : Fin N, eval₂ ι x (ρ i j) * ι (w j) = ι (w i) := by
  let toEnd (x : Fin n → K2) : Module.End K2 (Fin N → K2) :=
    Matrix.toLin' (Matrix.of fun i j => eval₂ ι x (ρ i j))
  let S : Set (Module.End K2 (Fin N → K2)) := Set.range toEnd
  have hS1 : (1 : Module.End K2 (Fin N → K2)) ∈ S := by
    refine ⟨0, ?_⟩
    have : (Matrix.of fun i j => eval₂ ι 0 (ρ i j)) = 1 := by ext i j; exact h1 i j
    dsimp only [toEnd]; rw [this, Matrix.toLin'_one]; rfl
  have hSmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    obtain ⟨z, hz⟩ := hclosed x y; refine ⟨z, ?_⟩
    dsimp only [toEnd]; rw [← hz, Matrix.toLin'_mul]; rfl
  have hSnil : ∀ a ∈ S, IsNilpotent (a - 1) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨r, hr⟩ := hnil x; refine ⟨r, ?_⟩
    have hsub : toEnd x - 1 = Matrix.toLin' ((Matrix.of fun i j => eval₂ ι x (ρ i j)) - 1) := by
      rw [map_sub, Matrix.toLin'_one]; rfl
    rw [hsub, ← Matrix.toLin'_pow, hr, map_zero]
  have hfr : Module.finrank K2 (Fin N → K2) = N := Module.finrank_fin_fun K2
  obtain ⟨v, hvne, hvfix⟩ :=
    kolchin_fixed_vec N (Fin N → K2) (by omega) (by omega) S hS1 hSmul hSnil
  have : Fact (Nat.Prime 2) := ⟨prime_two⟩
  let e := Module.Basis.ofVectorSpace F2 K2
  have hex : ∃ α, ∃ j : Fin N, e.repr (v j) α ≠ 0 := by
    by_contra hall; apply hvne
    ext j; apply e.repr.injective
    ext α; simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
    by_contra hne; exact hall ⟨α, j, hne⟩
  obtain ⟨α, j₀, hj₀⟩ := hex; let w : Fin N → F2 := fun j => e.repr (v j) α
  have hwne : w ≠ 0 := fun hz => hj₀ (congr_fun hz j₀)
  let δ (i j : Fin N) : MvPoly (Fin n) F2 := ρ i j - if i = j then 1 else 0
  have hpoly : ∀ i : Fin N, ∑ j : Fin N, C (w j) * δ i j = 0 := by
    intro i; have hvpoly : ∑ j : Fin N, C (v j) * MvPolynomial.map ι (δ i j) = 0 := by
      apply mvPoly_k2_eq_zero
      intro x; have hx := congr_fun (hvfix (toEnd x) ⟨x, rfl⟩) i
      simp only [toEnd, Matrix.toLin'_apply, mulVec, dotProduct, Matrix.of_apply] at hx
      simp only [δ, map_sum, map_mul, eval_C, eval_map, eval₂_sub]
      simp_rw [mul_comm (v _), sub_mul]
      rw [Finset.sum_sub_distrib, hx]
      have hdiag : ∑ j : Fin N, eval₂ ι x (if i = j then (1 : MvPoly (Fin n) F2) else 0) *
            v j = v i := by
        rw [sum_eq_single i (fun j _ hji => by simp [if_neg hji.symm])
          (fun hn => (hn (mem_univ i)).elim), if_pos rfl, eval₂_one, one_mul]
      rw [hdiag, sub_self]
    ext μ
    simp only [coeff_sum, coeff_C_mul, coeff_zero]
    have hc := congr_arg (fun p => e.repr (coeff μ p) α) hvpoly
    simp only [coeff_sum, coeff_C_mul, coeff_map,
      coeff_zero, map_zero, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.coe_zero, Pi.zero_apply] at hc
    have hmul : ∀ (y : K2) (r : F2), e.repr (y * ι r) α = e.repr y α * r := by
      intro y r
      rcases zmod2_eq_zero_or_one r with rfl | rfl <;> simp
    simpa only [w, hmul] using hc
  refine ⟨w, hwne, fun x i => ?_⟩
  have hev := congr_arg (eval₂ ι x) (hpoly i)
  simp only [δ, eval₂_sum, eval₂_mul, eval₂_C, eval₂_sub] at hev
  simp_rw [mul_comm (ι (w _)), sub_mul] at hev
  rw [Finset.sum_sub_distrib] at hev
  have hdiag : ∑ j : Fin N, eval₂ ι x (if i = j then (1 : MvPoly (Fin n) F2) else 0) *
        ι (w j) = ι (w i) := by
    rw [sum_eq_single i (fun j _ hji => by simp [if_neg hji.symm])
      (fun hn => (hn (mem_univ i)).elim), if_pos rfl, eval₂_one, one_mul]
  rw [hdiag] at hev; exact sub_eq_zero.mp hev

/-- Conjugation over `ZMod 2` of any polynomial unipotent representation into upper-unitriangular
form. -/
private lemma unitriangular_conjugation {n : ℕ} :
    ∀ N : ℕ, ∀ (ρ : Fin N → Fin N → MvPoly (Fin n) F2),
      (∀ i j, eval₂ ι 0 (ρ i j) = (1 : Matrix (Fin N) (Fin N) K2) i j) →
      (∀ x y : Fin n → K2, ∃ z : Fin n → K2, (Matrix.of fun i j => eval₂ ι x (ρ i j)) *
        (Matrix.of fun i j => eval₂ ι y (ρ i j)) =
        Matrix.of fun i j => eval₂ ι z (ρ i j)) →
      (∀ x : Fin n → K2, ∃ r : ℕ, ((Matrix.of fun i j => eval₂ ι x (ρ i j)) - 1) ^ r = 0) →
      ∃ (P Pinv : Matrix (Fin N) (Fin N) F2)
        (σ : Fin N → Fin N → MvPoly (Fin n) F2),
        P * Pinv = 1 ∧ Pinv * P = 1 ∧
        (∀ i : Fin N, σ i i = 1) ∧
        (∀ i j : Fin N, j < i → σ i j = 0) ∧
        (∀ i j : Fin N, i < j → eval 0 (σ i j) = 0) ∧
        (∀ x : Fin n → K2, Matrix.of (fun i j => eval₂ ι x (σ i j)) =
            Pinv.map ι * Matrix.of (fun i j => eval₂ ι x (ρ i j)) * P.map ι)
  | 0, ρ, _, _, _ =>
    ⟨1, 1, ρ, by simp, by simp, fun i => elim0 i, fun i => elim0 i,
      fun i => elim0 i, fun _ => Matrix.ext fun i => elim0 i⟩
  | N + 1, ρ, h1, hclosed, hnil => by
    have : Fact (Nat.Prime 2) := ⟨prime_two⟩
    obtain ⟨w, hwne, hwfix⟩ := f2_common_fixed_vec (Nat.succ_pos N) ρ h1 hclosed hnil
    have hex : ∃ i₀ : Fin (N + 1), w i₀ ≠ 0 := Function.ne_iff.mp hwne; obtain ⟨i₀, hi₀⟩ := hex
    have hwi₀ : w i₀ = 1 := by
      rcases zmod2_eq_zero_or_one (w i₀) with hz | h1'
      · exact (hi₀ hz).elim
      · exact h1'
    let perm : Equiv.Perm (Fin (N + 1)) := Equiv.swap 0 i₀
    let B : Fin (N + 1) → Fin (N + 1) → F2 := fun j i =>
      if j = 0 then w i else if i = perm j then 1 else 0
    have hBli : LinearIndependent F2 B := by
      rw [Fintype.linearIndependent_iff]
      intro c hc; have hcj : ∀ j : Fin (N + 1), j ≠ 0 → c 0 * w (perm j) + c j = 0 := by
        intro j hj; have hrow := congr_fun hc (perm j)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, B] at hrow
        rw [← add_sum_erase _ _ (mem_univ (0 : Fin (N + 1))), if_pos rfl] at hrow
        have hrest : ∑ k ∈ univ.erase (0 : Fin (N + 1)),
            c k * (if k = 0 then w (perm j) else if perm j = perm k then 1 else 0) = c j := by
          rw [sum_eq_single j]
          · simp [if_neg hj]
          · intro k hk hkj
            rw [if_neg (mem_erase.mp hk).1,
              if_neg (fun he => hkj (perm.injective he).symm), mul_zero]
          · intro hn; exact (hn (mem_erase.mpr ⟨hj, mem_univ j⟩)).elim
        rwa [hrest] at hrow
      have hc0 : c 0 = 0 := by
        have hrow := congr_fun hc i₀
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, B] at hrow
        rw [sum_eq_single 0] at hrow
        · simpa [hwi₀] using hrow
        · intro k _ hk0; rw [if_neg hk0, if_neg, mul_zero]
          intro he; apply hk0; exact perm.injective (by simpa [perm] using he.symm)
        · intro hn; exact (hn (mem_univ 0)).elim
      intro j
      by_cases hj : j = 0
      · exact hj ▸ hc0
      · have := hcj j hj; simpa [hc0] using this
    let bas : Module.Basis (Fin (N + 1)) F2 (Fin (N + 1) → F2) := Module.Basis.mk hBli (by
        have htop : Submodule.span F2 (Set.range B) = ⊤ := Submodule.eq_top_of_finrank_eq (by
            rw [finrank_span_eq_card hBli, Module.finrank_fin_fun, Fintype.card_fin])
        exact htop.ge)
    let Q : Matrix (Fin (N + 1)) (Fin (N + 1)) F2 := Matrix.of fun i j => B j i
    let Qinv : Matrix (Fin (N + 1)) (Fin (N + 1)) F2 :=
      Matrix.of fun i j => bas.repr (Pi.single j 1) i
    have hQQinv : Q * Qinv = 1 := by
      ext i j; simp only [Q, Qinv, mul_apply, Matrix.of_apply, one_apply]
      have hsum := congr_fun (bas.sum_repr (Pi.single j (1 : F2))) i
      simp only [bas, Module.Basis.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply] at hsum
      rw [← hsum]; refine sum_congr rfl fun k _ => mul_comm _ _
    have hQinvQ : Qinv * Q = 1 := by
      ext i j; simp only [Q, Qinv, mul_apply, Matrix.of_apply, one_apply]
      have hBj : B j = ∑ k : Fin (N + 1), B j k • Pi.single k (1 : F2) := by
        ext k; rw [Finset.sum_apply, sum_eq_single k]
        · simp
        · intro m _ hm; simp [Pi.single_eq_of_ne' hm]
        · intro hk; exact (hk (mem_univ k)).elim
      have hrep : bas.repr (B j) i = if i = j then 1 else 0 := by
        have : B j = bas j := by simp [bas]
        rw [this, bas.repr_self, single_apply]
        by_cases hij : j = i
        · subst hij; simp
        · rw [if_neg hij, if_neg (Ne.symm hij)]
      rw [← hrep]
      conv_rhs => rw [hBj]
      rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      exact sum_congr rfl fun k _ => by simp [mul_comm]
    let ρ₁ (i j : Fin (N + 1)) : MvPoly (Fin n) F2 := ∑ a, ∑ b, C (Qinv i a) * ρ a b * C (Q b j)
    let Mρ (x : Fin n → K2) : Matrix (Fin (N + 1)) (Fin (N + 1)) K2 :=
      Matrix.of fun i j => eval₂ ι x (ρ i j)
    let Mρ₁ (x : Fin n → K2) : Matrix (Fin (N + 1)) (Fin (N + 1)) K2 :=
      Matrix.of fun i j => eval₂ ι x (ρ₁ i j)
    have hMρ₁ : ∀ x, Mρ₁ x = Qinv.map ι * Mρ x * Q.map ι := by
      intro x; ext i j
      simp only [Mρ₁, Mρ, ρ₁, mul_apply, Matrix.of_apply, Matrix.map_apply,
        eval₂_sum, eval₂_mul, eval₂_C, sum_mul]
      rw [sum_comm]
    have hQinvQQ : Qinv.map ι * Q.map ι = 1 := by
      rw [← Matrix.map_mul, hQinvQ, Matrix.map_one ι (map_zero ι) (map_one ι)]
    have hQQinvK : Q.map ι * Qinv.map ι = 1 := by
      rw [← Matrix.map_mul, hQQinv, Matrix.map_one ι (map_zero ι) (map_one ι)]
    have hcol0 : ∀ (x : Fin n → K2) (i : Fin (N + 1)), Mρ₁ x i 0 = if i = 0 then 1 else 0 := by
      intro x i; rw [hMρ₁ x]
      simp only [mul_apply, Matrix.map_apply, Mρ, Matrix.of_apply, Q, B, ↓reduceIte]
      have hsw : ∑ b, (∑ a, ι (Qinv i a) * eval₂ ι x (ρ a b)) * ι (w b) =
          ∑ a, ι (Qinv i a) * (∑ b, eval₂ ι x (ρ a b) * ι (w b)) := by
        simp_rw [sum_mul, mul_sum, mul_assoc]
        exact sum_comm
      rw [hsw]
      simp_rw [hwfix x]
      have he := congr_arg (fun M => M i 0) hQinvQQ; simpa [mul_apply, Q, B, one_apply] using he
    let ρ' (i j : Fin N) : MvPoly (Fin n) F2 := ρ₁ i.succ j.succ
    let Mρ' (x : Fin n → K2) : Matrix (Fin N) (Fin N) K2 := Matrix.of fun i j => eval₂ ι x (ρ' i j)
    have hMρ'_mul : ∀ x y, Mρ₁ x * Mρ₁ y =
        Matrix.of fun i j => ∑ k, Mρ₁ x i k * Mρ₁ y k j := fun _ _ => rfl
    have hsub_mul : ∀ x y, (Mρ' x) * (Mρ' y) =
        Matrix.of fun i j => (Mρ₁ x * Mρ₁ y) i.succ j.succ := by
      intro x y; ext i j; simp only [Mρ', ρ', mul_apply, Matrix.of_apply]
      symm; change ∑ k, Mρ₁ x i.succ k * Mρ₁ y k j.succ = _
      rw [Fin.sum_univ_succ, hcol0 x i.succ, if_neg (Fin.succ_ne_zero i), zero_mul, zero_add]; rfl
    have h1' : ∀ i j, eval₂ ι 0 (ρ' i j) = (1 : Matrix (Fin N) (Fin N) K2) i j := by
      intro i j; change Mρ₁ 0 i.succ j.succ = _; have hM0 : Mρ 0 = 1 := Matrix.ext h1
      rw [hMρ₁ 0, hM0, mul_one, hQinvQQ]; simp [one_apply, Fin.succ_inj]
    have hclosed' : ∀ x y : Fin n → K2, ∃ z : Fin n → K2, Mρ' x * Mρ' y = Mρ' z := by
      intro x y; obtain ⟨z, hz⟩ := hclosed x y; refine ⟨z, ?_⟩
      rw [hsub_mul]; have hconj : Mρ₁ x * Mρ₁ y = Mρ₁ z := by
        rw [hMρ₁ x, hMρ₁ y, hMρ₁ z]
        calc Qinv.map ι * Mρ x * Q.map ι * (Qinv.map ι * Mρ y * Q.map ι)
            = Qinv.map ι * Mρ x * (Q.map ι * Qinv.map ι) * Mρ y * Q.map ι := by
              simp only [Matrix.mul_assoc]
          _ = Qinv.map ι * (Mρ x * Mρ y) * Q.map ι := by
              rw [hQQinvK, mul_one]; simp only [Matrix.mul_assoc]
          _ = Qinv.map ι * Mρ z * Q.map ι := by rw [hz]
      rw [hconj]; rfl
    have hnil' : ∀ x : Fin n → K2, ∃ r : ℕ, (Mρ' x - 1) ^ r = 0 := by
      intro x; obtain ⟨r, hr⟩ := hnil x; refine ⟨r, ?_⟩
      have hpow1 : (Mρ₁ x - 1) ^ r = 0 := by
        have hsub : Mρ₁ x - 1 = Qinv.map ι * (Mρ x - 1) * Q.map ι := by
          rw [hMρ₁ x, mul_sub, sub_mul, mul_one, hQinvQQ]
        have hcpow : ∀ m : ℕ, (Qinv.map ι * (Mρ x - 1) * Q.map ι) ^ m =
            Qinv.map ι * (Mρ x - 1) ^ m * Q.map ι := by
          intro m
          induction m with
          | zero => simp [hQinvQQ]
          | succ m ih =>
            rw [pow_succ, ih, pow_succ]
            calc Qinv.map ι * (Mρ x - 1) ^ m * Q.map ι * (Qinv.map ι * (Mρ x - 1) * Q.map ι)
                = Qinv.map ι * (Mρ x - 1) ^ m * (Q.map ι * Qinv.map ι) *
                  (Mρ x - 1) * Q.map ι := by simp only [Matrix.mul_assoc]
              _ = Qinv.map ι * ((Mρ x - 1) ^ m * (Mρ x - 1)) * Q.map ι := by
                  rw [hQQinvK, mul_one]; simp only [Matrix.mul_assoc]
        rw [hsub, hcpow, hr, mul_zero, zero_mul]
      have hblock : ∀ m : ℕ, ∀ i j : Fin N,
          ((Mρ' x - 1) ^ m) i j = ((Mρ₁ x - 1) ^ m) i.succ j.succ := by
        intro m
        induction m with
        | zero => intro i j; simp [one_apply, Fin.succ_inj]
        | succ m ih =>
          intro i j; rw [pow_succ', pow_succ', mul_apply, mul_apply, Fin.sum_univ_succ]
          have hz : (Mρ₁ x - 1) i.succ 0 = 0 := by simp [Matrix.sub_apply, hcol0 x i.succ]
          rw [hz, zero_mul, zero_add]; refine sum_congr rfl fun k _ => ?_
          rw [ih k j]; simp [Mρ', ρ', Mρ₁, one_apply, Fin.succ_inj]
      ext i j
      rw [hblock r i j, hpow1]; rfl
    obtain ⟨R, Rinv, σ', hRRinv, hRinvR, hdiag', hlow', hup0', hconj'⟩ :=
      unitriangular_conjugation N ρ' h1' hclosed' hnil'
    let Rhat : Matrix (Fin (N + 1)) (Fin (N + 1)) F2 := Matrix.of fun i j =>
      Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => R i' j') j) i
    let RhatInv : Matrix (Fin (N + 1)) (Fin (N + 1)) F2 := Matrix.of fun i j =>
      Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => Rinv i' j') j) i
    let blk (A : Matrix (Fin N) (Fin N) F2) : Matrix (Fin (N + 1)) (Fin (N + 1)) F2 :=
      Matrix.of fun i j => Fin.cases (motive := fun _ => F2) (Fin.cases 1 (fun _ => 0) j)
          (fun i' => Fin.cases 0 (fun j' => A i' j') j) i
    have hblk_mul : ∀ (A B : Matrix (Fin N) (Fin N) F2), A * B = 1 → blk A * blk B = 1 := by
      intro A B hAB; ext i j; rw [mul_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [blk]
      · simp [blk, (Fin.succ_ne_zero _).symm]
      · simp [blk]
      · simpa [blk, mul_apply, one_apply, Fin.succ_inj] using congr_arg (fun M => M i' j') hAB
    have hRh1 : Rhat * RhatInv = 1 := hblk_mul R Rinv hRRinv
    have hRh2 : RhatInv * Rhat = 1 := hblk_mul Rinv R hRinvR
    let P := Q * Rhat
    let Pinv := RhatInv * Qinv
    have hPPinv : P * Pinv = 1 := by
      calc Q * Rhat * (RhatInv * Qinv) = Q * (Rhat * RhatInv) * Qinv := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hRh1, mul_one, hQQinv]
    have hPinvP : Pinv * P = 1 := by
      calc RhatInv * Qinv * (Q * Rhat) = RhatInv * (Qinv * Q) * Rhat := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hQinvQ, mul_one, hRh2]
    let σ (i j : Fin (N + 1)) : MvPoly (Fin n) F2 := ∑ a, ∑ b, C (Pinv i a) * ρ a b * C (P b j)
    have hσ_ev : ∀ x : Fin n → K2, Matrix.of (fun i j => eval₂ ι x (σ i j)) =
          Pinv.map ι * Mρ x * P.map ι := by
      intro x; ext i j
      simp only [σ, Mρ, mul_apply, Matrix.of_apply, Matrix.map_apply,
        eval₂_sum, eval₂_mul, eval₂_C, sum_mul]
      rw [sum_comm]
    have hσ_rel : ∀ x : Fin n → K2, Matrix.of (fun i j => eval₂ ι x (σ i j)) =
          RhatInv.map ι * Mρ₁ x * Rhat.map ι := by
      intro x; rw [hσ_ev x, hMρ₁ x]; simp only [P, Pinv, Matrix.map_mul, Matrix.mul_assoc]
    have hσ_sub : ∀ (i' j' : Fin N), σ i'.succ j'.succ = σ' i' j' := by
      intro i' j'; apply mvPoly_zmod2_eq_of_eval₂
      intro x; have hL := congr_arg (fun M => M i'.succ j'.succ) (hσ_rel x)
      have hR := congr_arg (fun M => M i' j') (hconj' x)
      simp only [Matrix.of_apply] at hL hR; rw [hL, hR]
      simp only [mul_apply, Fin.sum_univ_succ, RhatInv, Rhat, Matrix.map_apply,
        Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, map_zero, zero_mul, mul_zero, zero_add]
      rfl
    have hσ_col0 : ∀ i : Fin (N + 1), σ i 0 = if i = 0 then 1 else 0 := by
      intro i; apply mvPoly_zmod2_eq_of_eval₂
      intro x; have hL := congr_arg (fun M => M i 0) (hσ_rel x)
      simp only [Matrix.of_apply] at hL; rw [hL]
      simp only [mul_apply, Fin.sum_univ_succ, Rhat, RhatInv, Matrix.map_apply,
        Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, map_one, map_zero, mul_one, mul_zero,
        hcol0 x, mul_ite, Finset.sum_const_zero]
      refine Fin.cases ?_ (fun i' => ?_) i <;> simp
    refine ⟨P, Pinv, σ, hPPinv, hPinvP, ?_, ?_, ?_, hσ_ev⟩
    · intro i; refine Fin.cases ?_ (fun i' => ?_) i
      · simpa using hσ_col0 0
      · rw [hσ_sub, hdiag']
    · intro i; refine Fin.cases ?_ (fun i' => ?_) i
      · intro j hji; exact (Nat.not_lt_zero j.1 hji).elim
      · intro j; refine Fin.cases ?_ (fun j' => ?_) j
        · intro _; simpa [Fin.succ_ne_zero] using hσ_col0 i'.succ
        · intro hji; rw [hσ_sub, hlow' i' j' (Fin.succ_lt_succ_iff.mp hji)]
    · intro i j hij; apply eval_zero_of_eval₂_zero; have hL := congr_arg (fun M => M i j) (hσ_ev 0)
      simp only [Matrix.of_apply] at hL; have hM0 : Mρ 0 = 1 := Matrix.ext h1
      rw [hL, hM0, mul_one, ← Matrix.map_mul, hPinvP,
        Matrix.map_one ι (map_zero ι) (map_one ι), one_apply,
        if_neg hij.ne]

/-- Every `n`-dimensional unipotent polynomial group law over `ZMod 2` admits a faithful
upper-unitriangular `ZMod 2`-polynomial matrix representation with exact `ZMod 2`-linear recovery
of the coordinates. -/
private lemma exists_unitriangular_embedding {n : ℕ}
    (m : MulPolynomial 2 n) (inv : InvPolynomial 2 n)
    (hU : @IsUnipotentGroupLaw 2 n ⟨prime_two⟩ m inv) :
    ∃ (N : ℕ) (ρ : Fin N → Fin N → MvPoly (Fin n) F2)
      (γ : Fin n → Fin N → Fin N → F2),
      (∀ i : Fin N, ρ i i = 1) ∧
      (∀ i j : Fin N, j < i → ρ i j = 0) ∧
      (∀ i j : Fin N, i < j → eval 0 (ρ i j) = 0) ∧
      (∀ x y : Fin n → K2, Matrix.of (fun i j => eval₂ ι (evalMul ι m x y) (ρ i j)) =
          Matrix.of (fun i j => eval₂ ι x (ρ i j)) *
          Matrix.of (fun i j => eval₂ ι y (ρ i j))) ∧
      (∀ (x : Fin n → K2) (s : Fin n),
        x s = ∑ i : Fin N, ∑ j : Fin N, ι (γ s i j) * eval₂ ι x (ρ i j)) := by
  have : Fact (Nat.Prime 2) := ⟨prime_two⟩; obtain ⟨hassoc, hid, Kexp, hexp⟩ := hU
  let mulK : (Fin n → K2) → (Fin n → K2) → (Fin n → K2) := evalMul ι m
  let comul (f : MvPoly (Fin n) F2) : MvPoly (Fin n ⊕ Fin n) F2 := aeval m f
  have hcomul_ev : ∀ f (x y : Fin n → K2), eval₂ ι (elim x y) (comul f) =
        eval₂ ι (mulK x y) f := by
    intro f x y
    induction f using MvPolynomial.induction_on with
    | C c => simp [comul]
    | add a b ha hb => simp [-MvPolynomial.aeval_eq_bind₁, comul, map_add, eval₂_add, ha, hb]
    | mul_X a s ha => simp [-MvPolynomial.aeval_eq_bind₁, comul, map_mul, eval₂_mul, ha, mulK, evalMul]
  let split : MvPoly (Fin n ⊕ Fin n) F2 →ₐ[F2] MvPoly (Fin n) (MvPoly (Fin n) F2) :=
    aeval (elim (C ∘ X) X)
  let rCoeff (μ : Fin n →₀ ℕ) (f : MvPoly (Fin n) F2) : MvPoly (Fin n) F2 :=
    coeff μ (split (comul f))
  have hsplit_ev : ∀ (f : MvPoly (Fin n) F2) (x y : Fin n → K2), eval₂ ι (mulK x y) f =
        ∑ μ ∈ (split (comul f)).support, eval₂ ι x (rCoeff μ f) * (∏ s : Fin n, y s ^ μ s) := by
    intro f x y; rw [← hcomul_ev]
    have hgen : ∀ F : MvPoly (Fin n ⊕ Fin n) F2, eval₂ ι (elim x y) F =
          eval₂ (eval₂Hom ι x) y (split F) := by
      intro F
      induction F using MvPolynomial.induction_on with
      | C c => simp [split]
      | add a b ha hb => simp [map_add, eval₂_add, ha, hb]
      | mul_X a s ha =>
        simp only [map_mul, eval₂_mul, ha, split, aeval_X]
        cases s with
        | inl i => simp
        | inr i => simp
    rw [hgen (comul f), MvPolynomial.eval₂_eq]; refine sum_congr rfl fun μ _ => ?_
    simp only [rCoeff, MvPolynomial.coe_eval₂Hom]; congr 1
    exact Finset.prod_subset (Finset.subset_univ _) fun s _ hs => by
      rw [Finsupp.notMem_support_iff.mp hs, pow_zero]
  have hrCoeff_zero : ∀ f : MvPoly (Fin n) F2, rCoeff 0 f = f := by
    intro f; apply mvPoly_zmod2_eq_of_eval₂
    intro x; have h := hsplit_ev f x 0; have hx0 : mulK x 0 = x := (hid x).2.1
    rw [hx0] at h; rw [h]
    by_cases h0 : (0 : Fin n →₀ ℕ) ∈ (split (comul f)).support
    · rw [sum_eq_single 0]
      · simp
      · intro μ _ hμ; have hex : ∃ s : Fin n, μ s ≠ 0 := by
          by_contra hall
          exact hμ (Finsupp.ext fun s => by by_contra hs; exact hall ⟨s, hs⟩)
        obtain ⟨s, hs⟩ := hex; rw [prod_eq_zero (mem_univ s) (zero_pow hs), mul_zero]
      · intro hn; exact (hn h0).elim
    · rw [sum_eq_zero]
      · have hz : rCoeff 0 f = 0 := notMem_support_iff.mp h0; simp [hz]
      · intro μ hμ
        have hμ0 : μ ≠ 0 := fun he => h0 (he ▸ hμ)
        have hex : ∃ s : Fin n, μ s ≠ 0 := by
          by_contra hall
          exact hμ0 (Finsupp.ext fun s => by by_contra hs; exact hall ⟨s, hs⟩)
        obtain ⟨s, hs⟩ := hex; rw [prod_eq_zero (mem_univ s) (zero_pow hs), mul_zero]
  have hcoassoc : ∀ (f : MvPoly (Fin n) F2) (μ ν : Fin n →₀ ℕ), rCoeff μ (rCoeff ν f) ∈
        Submodule.span F2 (Set.range fun τ => rCoeff τ f) := by
    intro f μ ν
    let liftC : MvPoly (Fin n) (MvPoly (Fin n) F2) →+*
        MvPoly (Fin n) (MvPoly (Fin n) (MvPoly (Fin n) F2)) :=
      MvPolynomial.map (MvPolynomial.map C)
    let LHS : MvPoly (Fin n) (MvPoly (Fin n) (MvPoly (Fin n) F2)) :=
      ∑ ν' ∈ (split (comul f)).support, monomial ν' (split (comul (rCoeff ν' f)))
    let RHS : MvPoly (Fin n) (MvPoly (Fin n) (MvPoly (Fin n) F2)) :=
      ∑ τ ∈ (split (comul f)).support, C (C (rCoeff τ f)) * liftC (∏ s : Fin n, split (m s) ^ τ s)
    have hLR : LHS = RHS := by
      refine MvPolynomial.ext _ _ fun ν' => MvPolynomial.ext _ _ fun μ' => ?_
      apply mvPoly_zmod2_eq_of_eval₂
      intro x
      let evx : MvPoly (Fin n) (MvPoly (Fin n) (MvPoly (Fin n) F2)) →+*
          MvPoly (Fin n ⊕ Fin n) K2 :=
        eval₂Hom
          (eval₂Hom ((C.comp (eval₂Hom ι x))) (fun i => X (inl i)))
          (fun i => X (inr i))
      have hev_eq : evx LHS = evx RHS := by
        rw [← sub_eq_zero]; apply mvPoly_k2_eq_zero; intro yz
        rw [eval_sub, sub_eq_zero]; let y : Fin n → K2 := yz ∘ inl; let z : Fin n → K2 := yz ∘ inr
        have hyz : yz = elim y z := by ext t; cases t <;> rfl
        rw [hyz]; have hL : eval (elim y z) (evx LHS) = eval₂ ι (mulK (mulK x y) z) f := by
          rw [hsplit_ev f (mulK x y) z]; simp only [LHS, map_sum]
          refine sum_congr rfl fun τ _ => ?_
          simp only [evx, MvPolynomial.coe_eval₂Hom, eval₂_monomial, map_mul]; congr 1
          · rw [hsplit_ev (rCoeff τ f) x y, MvPolynomial.eval₂_eq]
            simp only [map_sum, map_mul, eval_C, RingHom.coe_comp,
              Function.comp_apply, MvPolynomial.coe_eval₂Hom, map_prod,
              map_pow, eval_X, Sum.elim_inl, rCoeff]
            refine sum_congr rfl fun μ _ => congr_arg _ ?_
            exact Finset.prod_subset (Finset.subset_univ _) fun i _ hi => by
              simp [Finsupp.notMem_support_iff.mp hi]
          · rw [Finsupp.prod, map_prod]; simp only [map_pow, eval_X, Sum.elim_inr]
            exact Finset.prod_subset (Finset.subset_univ _) fun i _ hi => by
              simp [Finsupp.notMem_support_iff.mp hi]
        have hevx_CC : ∀ q : MvPoly (Fin n) F2, evx (C (C q)) = C (eval₂ ι x q) := fun q => by
          simp only [evx, MvPolynomial.eval₂Hom_C, RingHom.coe_comp, Function.comp_apply]; rfl
        have hms : ∀ F : MvPoly (Fin n ⊕ Fin n) F2, eval (elim y z) (evx (liftC (split F))) =
              eval₂ ι (elim y z) F := fun F => by
          induction F using MvPolynomial.induction_on with
          | C c =>
            simp only [split, aeval_C, Algebra.algebraMap_eq_smul_one, liftC]
            rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp
          | add a b ha hb => simp only [map_add, eval₂_add, ha, hb]
          | mul_X a t ha =>
            simp only [map_mul, eval₂_mul, ha, split, aeval_X]
            cases t with
            | inl i =>
              simp only [Sum.elim_inl, Function.comp_apply, liftC, MvPolynomial.map_C,
                MvPolynomial.map_X, evx, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
                eval_X, eval₂_X]
            | inr i =>
              simp only [Sum.elim_inr, liftC, MvPolynomial.map_X, evx,
                MvPolynomial.eval₂Hom_X', eval_X, eval₂_X]
        have hR : eval (elim y z) (evx RHS) = eval₂ ι (mulK x (mulK y z)) f := by
          rw [hsplit_ev f x (mulK y z)]
          simp only [RHS, map_sum, map_mul, map_prod, map_pow, hevx_CC, eval_C, hms]; rfl
        have ha : mulK (mulK x y) z = mulK x (mulK y z) := hassoc x y z; rw [hL, hR, ha]
      have hcoeff_evx : ∀ (Q : MvPoly (Fin n) (MvPoly (Fin n) (MvPoly (Fin n) F2))),
          coeff (μ'.mapDomain inl + ν'.mapDomain inr) (evx Q) =
            eval₂ ι x (coeff μ' (coeff ν' Q)) := by
        intro Q
        induction Q using MvPolynomial.induction_on' with
        | add a b ha hb => simp [map_add, eval₂_add, ha, hb]
        | monomial ν'' P =>
          simp only [evx, MvPolynomial.coe_eval₂Hom, coeff_monomial]; rw [eval₂_monomial]
          induction P using MvPolynomial.induction_on' with
          | add a b ha hb =>
            rw [map_add, add_mul, coeff_add, ha, hb]
            split_ifs <;> simp [coeff_add, eval₂_add]
          | monomial μ'' r =>
            simp only [RingHom.coe_comp, Function.comp_apply, MvPolynomial.coe_eval₂Hom,
              eval₂_monomial]
            have hmon : (C (eval₂ ι x r) * (μ''.prod fun i e => (X (inl i) :
                  MvPoly (Fin n ⊕ Fin n) K2) ^ e)) *
                (ν''.prod fun i e => X (inr i) ^ e) =
                monomial (μ''.mapDomain inl + ν''.mapDomain inr)
                  (eval₂ ι x r) := by
              have h1 : (μ''.prod fun i e => (X (inl i) : MvPoly (Fin n ⊕ Fin n) K2) ^ e) =
                  monomial (μ''.mapDomain inl) 1 := by
                induction μ'' using Finsupp.induction with
                | zero => simp
                | @single_add a b f ha hb ih =>
                  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _),
                    Finsupp.prod_single_index (by simp), ih, Finsupp.mapDomain_add,
                    Finsupp.mapDomain_single, X_pow_eq_monomial,
                    monomial_mul, one_mul]
              have h2 : (ν''.prod fun i e => (X (inr i) : MvPoly (Fin n ⊕ Fin n) K2) ^ e) =
                  monomial (ν''.mapDomain inr) 1 := by
                induction ν'' using Finsupp.induction with
                | zero => simp
                | @single_add a b f ha hb ih =>
                  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _),
                    Finsupp.prod_single_index (by simp), ih, Finsupp.mapDomain_add,
                    Finsupp.mapDomain_single, X_pow_eq_monomial,
                    monomial_mul, one_mul]
              rw [h1, h2, MvPolynomial.C_mul_monomial, mul_one, monomial_mul, mul_one]
            rw [hmon, coeff_monomial]
            have heq_iff : (μ''.mapDomain inl + ν''.mapDomain inr =
                μ'.mapDomain inl + ν'.mapDomain inr) ↔ (ν'' = ν' ∧ μ'' = μ') := by
              constructor
              · intro he; refine ⟨Finsupp.ext fun i => ?_, Finsupp.ext fun i => ?_⟩
                · have hc := congr_arg (fun g : Fin n ⊕ Fin n →₀ ℕ => g (inr i)) he
                  have hz1 : μ''.mapDomain inl (inr i) = 0 := by
                      rw [mapDomain, Finsupp.sum_apply]
                      exact sum_eq_zero fun _ _ => single_eq_of_ne (by simp)
                  have hz2 : μ'.mapDomain inl (inr i) = 0 := by
                      rw [mapDomain, Finsupp.sum_apply]
                      exact sum_eq_zero fun _ _ => single_eq_of_ne (by simp)
                  simpa only [Finsupp.coe_add, Pi.add_apply, hz1, hz2, zero_add,
                    Finsupp.mapDomain_apply Sum.inr_injective] using hc
                · have hc := congr_arg (fun g : Fin n ⊕ Fin n →₀ ℕ => g (inl i)) he
                  have hz1 : ν''.mapDomain inr (inl i) = 0 := by
                      rw [mapDomain, Finsupp.sum_apply]
                      exact sum_eq_zero fun _ _ => single_eq_of_ne (by simp)
                  have hz2 : ν'.mapDomain inr (inl i) = 0 := by
                      rw [mapDomain, Finsupp.sum_apply]
                      exact sum_eq_zero fun _ _ => single_eq_of_ne (by simp)
                  simpa only [Finsupp.coe_add, Pi.add_apply, hz1, hz2, add_zero,
                    Finsupp.mapDomain_apply Sum.inl_injective] using hc
              · rintro ⟨rfl, rfl⟩; rfl
            by_cases h : ν'' = ν' ∧ μ'' = μ'
            · rw [if_pos (heq_iff.mpr h), if_pos h.1, coeff_monomial, if_pos h.2]
            · rw [if_neg (mt heq_iff.mp h)]
              by_cases h1 : ν'' = ν'
              · rw [if_pos h1, coeff_monomial, if_neg (fun h2 => h ⟨h1, h2⟩), eval₂_zero]
              · rw [if_neg h1, coeff_zero, eval₂_zero]
      have h1 := hcoeff_evx LHS; have h2 := hcoeff_evx RHS; rw [← h1, hev_eq, h2]
    have hLcoeff : coeff μ (coeff ν LHS) = rCoeff μ (rCoeff ν f) := by
      simp only [LHS, coeff_sum, coeff_monomial]
      by_cases hν : ν ∈ (split (comul f)).support
      · rw [sum_eq_single ν (fun _ _ h => by rw [if_neg h, coeff_zero])
          (fun hn => (hn hν).elim), if_pos rfl]
      · rw [sum_eq_zero fun τ hτ => by
          rw [if_neg (fun he : τ = ν => hν (he ▸ hτ)), coeff_zero]]
        have hz : rCoeff ν f = 0 := notMem_support_iff.mp hν; simp [-MvPolynomial.aeval_eq_bind₁, rCoeff, comul, hz]
    rw [← hLcoeff, hLR]; simp only [RHS, liftC, coeff_sum, coeff_C_mul, coeff_map]
    refine Submodule.sum_mem _ fun τ _ => ?_
    set c : F2 := coeff μ (coeff ν (∏ s : Fin n, split (m s) ^ τ s))
    have heq : rCoeff τ f * C c = c • rCoeff τ f := by rw [mul_comm, MvPolynomial.smul_eq_C_mul]
    rw [heq]; exact Submodule.smul_mem _ c (Submodule.subset_span ⟨τ, rfl⟩)
  classical
  let gens : Finset (MvPoly (Fin n) F2) := univ.biUnion fun s : Fin n => insert (X s)
        ((split (comul (X s))).support.image fun ν => rCoeff ν (X s))
  let V : Submodule F2 (MvPoly (Fin n) F2) := Submodule.span F2 (gens : Set (MvPoly (Fin n) F2))
  have hVfin : Module.Finite F2 V := Module.Finite.span_of_finite F2 gens.finite_toSet
  have hXV : ∀ s : Fin n, X s ∈ V := fun s => Submodule.subset_span
      (Finset.mem_biUnion.mpr ⟨s, mem_univ s, mem_insert_self _ _⟩)
  have hrange_le : ∀ s : Fin n, Set.range (fun τ => rCoeff τ (X s)) ⊆ (V : Set _) := by
    rintro s _ ⟨τ, rfl⟩
    by_cases hτ : τ ∈ (split (comul (X s))).support
    · exact Submodule.subset_span (Finset.mem_biUnion.mpr ⟨s, mem_univ s,
        mem_insert_of_mem (mem_image.mpr ⟨τ, hτ, rfl⟩)⟩)
    · have hz : rCoeff τ (X s) = 0 := notMem_support_iff.mp hτ
      change rCoeff τ (X s) ∈ V; rw [hz]; exact V.zero_mem
  have hVinv : ∀ f ∈ V, ∀ μ : Fin n →₀ ℕ, rCoeff μ f ∈ V := by
    intro f hf μ
    have hrCoeff_add : ∀ a b, rCoeff μ (a + b) = rCoeff μ a + rCoeff μ b := fun a b => by
      simp [rCoeff, comul, map_add]
    have hrCoeff_smul : ∀ (c : F2) a, rCoeff μ (c • a) = c • rCoeff μ a := fun c a => by
      rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp [rCoeff, comul]
    refine Submodule.span_induction (fun g hg => ?_) (by simp [rCoeff, comul])
      (fun a b _ _ ha hb => by rw [hrCoeff_add]; exact V.add_mem ha hb)
      (fun c a _ ha => by rw [hrCoeff_smul]; exact V.smul_mem c ha) hf
    obtain ⟨s, _, hgs⟩ := Finset.mem_biUnion.mp hg
    rcases mem_insert.mp hgs with rfl | hgs'
    · exact hrange_le s ⟨μ, rfl⟩
    · obtain ⟨ν, _, rfl⟩ := mem_image.mp hgs'
      exact Submodule.span_le.mpr (hrange_le s) (hcoassoc (X s) μ ν)
  let N : ℕ := Module.finrank F2 V; let bV : Module.Basis (Fin N) F2 V := Module.finBasis F2 V
  let b (i : Fin N) : MvPoly (Fin n) F2 := (bV i).1
  have hbli : LinearIndependent F2 b := bV.linearIndependent.map' V.subtype V.ker_subtype
  let ρ₀ (i j : Fin N) : MvPoly (Fin n) F2 := ∑ μ ∈ (split (comul (b j))).support,
      monomial μ (bV.repr ⟨rCoeff μ (b j), hVinv (b j) (bV j).2 μ⟩ i)
  have hact : ∀ (x y : Fin n → K2) (j : Fin N), eval₂ ι (mulK x y) (b j) =
        ∑ i : Fin N, eval₂ ι x (b i) * eval₂ ι y (ρ₀ i j) := by
    intro x y j; rw [hsplit_ev (b j) x y]
    have hdec : ∀ μ, rCoeff μ (b j) =
        ∑ i : Fin N, (bV.repr ⟨rCoeff μ (b j), hVinv (b j) (bV j).2 μ⟩ i) • b i := by
      intro μ; have := congr_arg Subtype.val (bV.sum_repr ⟨rCoeff μ (b j), hVinv (b j) (bV j).2 μ⟩)
      rw [AddSubmonoidClass.coe_finsetSum] at this; simpa only [SetLike.val_smul] using this.symm
    have hev_dec : ∀ μ, eval₂ ι x (rCoeff μ (b j)) =
        ∑ i : Fin N, ι (bV.repr ⟨rCoeff μ (b j), hVinv (b j) (bV j).2 μ⟩ i) * eval₂ ι x (b i) := by
      intro μ
      conv_lhs => rw [hdec μ]
      simp [eval₂_sum, MvPolynomial.smul_eq_C_mul, eval₂_mul, eval₂_C]
    simp_rw [hev_dec, sum_mul]
    rw [sum_comm]; refine sum_congr rfl fun i _ => ?_
    simp only [ρ₀, eval₂_sum, eval₂_monomial, mul_sum]; refine sum_congr rfl fun μ _ => ?_
    rw [prod_fintype _ _ (fun _ => pow_zero _)]; ring
  let M₀ (y : Fin n → K2) : Matrix (Fin N) (Fin N) K2 := Matrix.of fun i j => eval₂ ι y (ρ₀ i j)
  have hcoef_eq : ∀ (c d : Fin N → K2), (∀ x : Fin n → K2, ∑ i, eval₂ ι x (b i) * c i =
        ∑ i, eval₂ ι x (b i) * d i) → c = d := by
    intro c d h; have hzero : ∑ i : Fin N, (c i - d i) • MvPolynomial.map ι (b i) = 0 := by
      apply mvPoly_k2_eq_zero
      intro x
      simp only [map_sum, MvPolynomial.smul_eq_C_mul, map_mul, eval_C,
        eval_map, sub_mul, Finset.sum_sub_distrib]
      simp_rw [mul_comm _ (eval₂ ι x (b _))]
      rw [h x, sub_self]
    have hcd := mvPoly_map_iota_linearIndependent hbli _ hzero
    ext i; exact sub_eq_zero.mp (congr_fun hcd i)
  have hM₀_one : ∀ i j, eval₂ ι 0 (ρ₀ i j) = (1 : Matrix (Fin N) (Fin N) K2) i j := by
    intro i j
    have heq := hcoef_eq (fun k => M₀ 0 k j) (fun k => if k = j then 1 else 0) fun x => by
      have hx0 : mulK x 0 = x := (hid x).2.1; change ∑ i, eval₂ ι x (b i) * eval₂ ι 0 (ρ₀ i j) = _
      rw [← hact x 0 j, hx0]; simp
    simpa [M₀, one_apply] using congr_fun heq i
  have hM₀_mul : ∀ y z : Fin n → K2, M₀ (mulK y z) = M₀ y * M₀ z := by
    intro y z; ext i j; have heq := hcoef_eq (fun k => M₀ (mulK y z) k j)
        (fun k => ∑ l, M₀ y k l * M₀ z l j) fun x => by
      change ∑ i, eval₂ ι x (b i) * eval₂ ι (mulK y z) (ρ₀ i j) = _
      have ha : mulK (mulK x y) z = mulK x (mulK y z) := hassoc x y z
      rw [← hact x (mulK y z) j, ← ha, hact (mulK x y) z j]
      simp_rw [hact x y, sum_mul, mul_sum, mul_assoc]
      rw [sum_comm]; rfl
    simpa [mul_apply] using congr_fun heq i
  have hM₀_pow : ∀ (y : Fin n → K2) (r : ℕ), M₀ (productPower 0 mulK y r) = (M₀ y) ^ r := by
    intro y r
    induction r with
    | zero => simp only [productPower]; exact Matrix.ext hM₀_one
    | succ r ih => simp [productPower, hM₀_mul, ih, pow_succ]
  have hM₀_nil : ∀ y : Fin n → K2, ∃ r : ℕ, (M₀ y - 1) ^ r = 0 := by
    intro y; refine ⟨2 ^ Kexp, ?_⟩
    by_cases hN0 : N = 0
    · exact Matrix.ext fun i => (Nat.not_lt_zero i.1 (hN0 ▸ i.2)).elim
    · have : CharP K2 2 := charP_K2; have : CharP (Matrix (Fin N) (Fin N) K2) 2 := by
        let i0 : Fin N := ⟨0, Nat.pos_of_ne_zero hN0⟩
        refine ⟨fun r => ⟨fun hr => ?_, fun hr => ?_⟩⟩
        · have := congr_arg (fun A : Matrix (Fin N) (Fin N) K2 => A i0 i0) hr
          simp only [Matrix.natCast_apply, ↓reduceIte, Matrix.zero_apply] at this
          exact (CharP.cast_eq_zero_iff K2 2 r).mp this
        · have hz : (r : K2) = 0 := (CharP.cast_eq_zero_iff K2 2 r).mpr hr
          ext i j; simp [Matrix.natCast_apply, hz]
      have : Fact (Nat.Prime 2) := ⟨prime_two⟩
      have hsp : ∀ k : ℕ, (M₀ y - 1) ^ (2 ^ k) = (M₀ y) ^ (2 ^ k) - 1 := fun k => by
        induction k with
        | zero => simp
        | succ k ih =>
          have h2M : (2 : Matrix (Fin N) (Fin N) K2) = 0 := CharP.cast_eq_zero _ 2
          have hsq : ∀ X : Matrix (Fin N) (Fin N) K2, (X - 1) ^ 2 = X ^ 2 - 1 := fun X => by
            rw [sq, sq, sub_mul, mul_sub, mul_sub, mul_one, one_mul, one_mul, sub_sub,
              show X + (X - 1) = (X + X) - 1 by abel,
              ← two_mul, h2M, zero_mul, zero_sub, sub_neg_eq_add,
              show X * X + 1 = X * X - 1 by
                rw [sub_eq_add_neg]; congr 1
                rw [← add_eq_zero_iff_eq_neg, ← two_mul, h2M, zero_mul]]
          rw [pow_succ, pow_mul, ih, hsq, ← pow_mul, ← pow_succ]
      rw [hsp Kexp, ← hM₀_pow, show productPower 0 mulK y (2 ^ Kexp) = 0 from hexp y]
      have h0 : M₀ 0 = 1 := Matrix.ext hM₀_one; rw [h0, sub_self]
  obtain ⟨P, Pinv, ρ, hPPinv, hPinvP, hdiag, hlow, hup0, hconj⟩ :=
    unitriangular_conjugation N ρ₀ hM₀_one (fun x y => ⟨mulK x y, (hM₀_mul x y).symm⟩) hM₀_nil
  have hρ_mul : ∀ x y : Fin n → K2, Matrix.of (fun i j => eval₂ ι (mulK x y) (ρ i j)) =
        Matrix.of (fun i j => eval₂ ι x (ρ i j)) *
        Matrix.of (fun i j => eval₂ ι y (ρ i j)) := by
    intro x y; rw [hconj (mulK x y), hconj x, hconj y]
    change Pinv.map ι * M₀ (mulK x y) * P.map ι = _; rw [hM₀_mul]
    have hPPK : P.map ι * Pinv.map ι = 1 := by
      rw [← Matrix.map_mul, hPPinv, Matrix.map_one ι (map_zero ι) (map_one ι)]
    calc Pinv.map ι * (M₀ x * M₀ y) * P.map ι
        = Pinv.map ι * M₀ x * (P.map ι * Pinv.map ι) * M₀ y * P.map ι := by
          rw [hPPK, mul_one]; simp only [Matrix.mul_assoc]
      _ = Pinv.map ι * M₀ x * P.map ι * (Pinv.map ι * M₀ y * P.map ι) := by
          simp only [Matrix.mul_assoc]
  let γ (s : Fin n) (i j : Fin N) : F2 := ∑ a : Fin N, ∑ c : Fin N,
      eval 0 (b a) * P a i * bV.repr ⟨MvPolynomial.X s, hXV s⟩ c * Pinv j c
  refine ⟨N, ρ, γ, hdiag, hlow, hup0, hρ_mul, fun y s => ?_⟩
  have hXs : MvPolynomial.X s = ∑ c : Fin N, (bV.repr ⟨MvPolynomial.X s, hXV s⟩ c) • b c := by
    have := congr_arg Subtype.val (bV.sum_repr ⟨MvPolynomial.X s, hXV s⟩)
    rw [AddSubmonoidClass.coe_finsetSum] at this; simpa only [SetLike.val_smul] using this.symm
  have hys : y s = ∑ c : Fin N, ι (bV.repr ⟨X s, hXV s⟩ c) *
      ∑ a : Fin N, ι (eval 0 (b a)) * M₀ y a c := by
    calc y s = eval₂ ι (mulK 0 y) (X s) := by
          have h0y : mulK 0 y = y := (hid y).1; rw [h0y, eval₂_X]
      _ = ∑ c : Fin N, ι (bV.repr ⟨X s, hXV s⟩ c) * eval₂ ι (mulK 0 y) (b c) := by
          conv_lhs => rw [hXs]
          simp [eval₂_sum, MvPolynomial.smul_eq_C_mul, eval₂_mul, eval₂_C]
      _ = _ := by
          refine sum_congr rfl fun c _ => ?_
          rw [hact 0 y c]; congr 1; refine sum_congr rfl fun a _ => ?_
          congr 1
          have h0 : (0 : Fin n → K2) = fun t => ι ((0 : Fin n → F2) t) := by ext; simp
          rw [h0, eval₂_iota_comp]
  have hM₀_rec : M₀ y = P.map ι * Matrix.of (fun i j => eval₂ ι y (ρ i j)) * Pinv.map ι := by
    rw [hconj y]; have h1K : P.map ι * Pinv.map ι = 1 := by
      rw [← Matrix.map_mul, hPPinv, Matrix.map_one ι (map_zero ι) (map_one ι)]
    calc M₀ y = (P.map ι * Pinv.map ι) * M₀ y * (P.map ι * Pinv.map ι) := by
          rw [h1K, one_mul, mul_one]
      _ = P.map ι * (Pinv.map ι * M₀ y * P.map ι) * Pinv.map ι := by simp only [Matrix.mul_assoc]
  rw [hys]
  have hentry : ∀ a c : Fin N, M₀ y a c = ∑ i : Fin N, ∑ j : Fin N,
        ι (P a i) * eval₂ ι y (ρ i j) * ι (Pinv j c) := by
    intro a c; have := congr_arg (fun A => A a c) hM₀_rec
    simp only [mul_apply, Matrix.map_apply, Matrix.of_apply, sum_mul] at this; rw [this, sum_comm]
  simp_rw [hentry, γ, map_sum, map_mul, sum_mul, mul_sum]
  calc ∑ x : Fin N, ∑ x_1 : Fin N, ∑ x_2 : Fin N, ∑ x_3 : Fin N, ι (bV.repr ⟨X s, hXV s⟩ x) *
          (ι (eval 0 (b x_1)) * (ι (P x_1 x_2) * eval₂ ι y (ρ x_2 x_3) * ι (Pinv x_3 x)))
      = ∑ x : Fin N, ∑ x_2 : Fin N, ∑ x_1 : Fin N, ∑ x_3 : Fin N,
        ι (eval 0 (b x_1)) * ι (P x_1 x_2) * ι (bV.repr ⟨X s, hXV s⟩ x) * ι (Pinv x_3 x) *
          eval₂ ι y (ρ x_2 x_3) := by
        refine sum_congr rfl fun c _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun i _ => sum_congr rfl fun a _ => sum_congr rfl fun j _ => by ring
    _ = ∑ x_2 : Fin N, ∑ x : Fin N, ∑ x_3 : Fin N, ∑ x_1 : Fin N,
        ι (eval 0 (b x_1)) * ι (P x_1 x_2) * ι (bV.repr ⟨X s, hXV s⟩ x) * ι (Pinv x_3 x) *
          eval₂ ι y (ρ x_2 x_3) := by
        rw [sum_comm]; refine sum_congr rfl fun i _ => sum_congr rfl fun c _ => sum_comm
    _ = _ := by
        refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]; refine sum_congr rfl fun j _ => sum_comm

end Unitriangular

/-! ### Section 3: Strict central `G_a`-tower normal form -/

section StrictTowerSection

/-- Evaluation of a polynomial tuple `θ : Fin d → MvPolynomial (Fin n) (ZMod 2)` at `w`. -/
private noncomputable def evalTuple {n d : ℕ}
    (θ : Fin d → MvPoly (Fin n) F2) (w : Fin n → K2) : Fin d → K2 :=
  fun r => eval₂ ι w (θ r)

/-- Prefix restriction `(x 0, ..., x (r - 1))` of `x : Fin d → α`. -/
private def takeFin {d : ℕ} {α : Type} (r : Fin d) (x : Fin d → α) : Fin r.1 → α :=
  fun i => x ⟨i.1, i.2.trans r.2⟩

/-- Coordinatewise multiplication of a strict central `G_a`-tower over `K2`. -/
private noncomputable def towerMul {d : ℕ} (psi : (r : Fin d) → MvPoly (Fin r.1 ⊕ Fin r.1) F2)
    (x y : Fin d → K2) : Fin d → K2 :=
  fun r => x r + y r + eval₂ ι (elim (takeFin r x) (takeFin r y)) (psi r)

/-- Coordinatewise multiplication of a strict central `G_a`-tower over `ZMod 2`. -/
private noncomputable def towerMulF2 {d : ℕ} (psi : (r : Fin d) → MvPoly (Fin r.1 ⊕ Fin r.1) F2)
    (x y : Fin d → F2) : Fin d → F2 :=
  fun r => x r + y r + eval (elim (takeFin r x) (takeFin r y)) (psi r)

/-- A strict central `G_a`-tower of length `d` defined over `ZMod 2`. -/
private structure StrictTower (d : ℕ) where
  psi : (r : Fin d) → MvPoly (Fin r.1 ⊕ Fin r.1) F2
  assoc : ∀ x y z : Fin d → K2,
    towerMul psi (towerMul psi x y) z = towerMul psi x (towerMul psi y z)
  zero_left : ∀ x : Fin d → K2, towerMul psi 0 x = x
  zero_right : ∀ x : Fin d → K2, towerMul psi x 0 = x

private lemma StrictTower.psi_zero_left {d : ℕ} (T : StrictTower d) (r : Fin d)
    (y : Fin r.1 → K2) : eval₂ ι (elim 0 y) (T.psi r) = 0 := by
  let y' : Fin d → K2 := fun j => if h : j.1 < r.1 then y ⟨j.1, h⟩ else 0
  have heq : takeFin r y' = y := by ext i; exact dif_pos i.2
  have h := congr_fun (T.zero_left y') r
  simp only [towerMul, Pi.zero_apply, zero_add, heq] at h; exact add_eq_left.mp h

private lemma StrictTower.psi_zero_right {d : ℕ} (T : StrictTower d) (r : Fin d)
    (x : Fin r.1 → K2) : eval₂ ι (elim x 0) (T.psi r) = 0 := by
  let x' : Fin d → K2 := fun j => if h : j.1 < r.1 then x ⟨j.1, h⟩ else 0
  have heq : takeFin r x' = x := by ext i; exact dif_pos i.2
  have h := congr_fun (T.zero_right x') r
  simp only [towerMul, Pi.zero_apply, add_zero, heq] at h; exact add_eq_left.mp h

private noncomputable def StrictTower.invAux {d : ℕ} (T : StrictTower d) (x : Fin d → K2) :
    (m : ℕ) → m ≤ d → K2
  | m, _ =>
    if h : m < d then
      x ⟨m, h⟩ + eval₂ ι
        (elim (takeFin ⟨m, h⟩ x) (fun i : Fin m => T.invAux x i.1 (i.2.le.trans h.le)))
        (T.psi ⟨m, h⟩)
    else 0
termination_by m => m

private noncomputable def StrictTower.inv {d : ℕ} (T : StrictTower d) (x : Fin d → K2) :
    Fin d → K2 :=
  fun r => T.invAux x r.1 r.2.le

private lemma StrictTower.mul_inv_right {d : ℕ} (T : StrictTower d) (x : Fin d → K2) :
    towerMul T.psi x (T.inv x) = 0 := by
  ext r; simp only [towerMul, Pi.zero_apply]
  have hdef : T.inv x r = x r + eval₂ ι (elim (takeFin r x) (takeFin r (T.inv x))) (T.psi r) := by
    change T.invAux x r.1 r.2.le = _
    rw [StrictTower.invAux, dif_pos r.2]; rfl
  rw [hdef, ← add_assoc, k2_add_self, zero_add, k2_add_self]

private lemma StrictTower.mul_inv_left {d : ℕ} (T : StrictTower d) (x : Fin d → K2) :
    towerMul T.psi (T.inv x) x = 0 := by
  let y := T.inv x
  let z := T.inv y
  have hxz : x = z := by
    calc x = towerMul T.psi x 0 := (T.zero_right x).symm
      _ = towerMul T.psi x (towerMul T.psi y z) := by rw [T.mul_inv_right y]
      _ = towerMul T.psi (towerMul T.psi x y) z := (T.assoc x y z).symm
      _ = towerMul T.psi 0 z := by rw [T.mul_inv_right x]
      _ = z := T.zero_left z
  conv_rhs => rw [← T.mul_inv_right y]
  exact congr_arg (towerMul T.psi y) hxz

private lemma towerMul_iota {d : ℕ} (T : StrictTower d) (x y : Fin d → F2) :
    towerMul T.psi (ι ∘ x) (ι ∘ y) = ι ∘ towerMulF2 T.psi x y := by
  ext r; simp only [towerMul, towerMulF2, Function.comp_apply, map_add]; congr 1
  have hsum : elim (takeFin r (ι ∘ x)) (takeFin r (ι ∘ y)) =
      fun s => ι (elim (takeFin r x) (takeFin r y) s) := by
    ext s; cases s <;> rfl
  rw [hsum, eval₂_iota_comp]

private lemma StrictTower.inv_isF2 {d : ℕ} (T : StrictTower d) {x : Fin d → K2}
    (hx : ∀ r, IsF2 (x r)) (r : Fin d) : IsF2 (T.inv x r) := by
  suffices hall : ∀ m : ℕ, ∀ h : m < d, IsF2 (T.inv x ⟨m, h⟩) from hall r.1 r.2
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    have hdef : T.inv x ⟨m, hm⟩ = x ⟨m, hm⟩ + eval₂ ι
        (elim (takeFin ⟨m, hm⟩ x) (takeFin ⟨m, hm⟩ (T.inv x))) (T.psi ⟨m, hm⟩) := by
      change T.invAux x m hm.le = _
      rw [StrictTower.invAux, dif_pos hm]; rfl
    rw [hdef]; have h1 := hx ⟨m, hm⟩
    have h2 : IsF2 (eval₂ ι
        (elim (takeFin ⟨m, hm⟩ x) (takeFin ⟨m, hm⟩ (T.inv x))) (T.psi ⟨m, hm⟩)) := by
      refine isF2_eval₂ _ fun s => ?_
      cases s with
      | inl i => exact hx ⟨i.1, i.2.trans hm⟩
      | inr i => exact ih i.1 i.2 (i.2.trans hm)
    rcases (isF2_iff _).mp h1 with ha | ha <;> rcases (isF2_iff _).mp h2 with hb | hb <;>
      simp [ha, hb, IsF2, k2_add_self]

/-- Type wrapper equipping `Fin d → ZMod 2` with the group structure of `T : StrictTower d`. -/
private structure TowerF2 {d : ℕ} (T : StrictTower d) where
  val : Fin d → F2

private lemma TowerF2.ext {d : ℕ} {T : StrictTower d} {a b : TowerF2 T} (h : a.val = b.val) :
    a = b := by cases a; cases b; cases h; rfl

private noncomputable instance instGroupTowerF2 {d : ℕ} (T : StrictTower d) :
    Group (TowerF2 T) where
  mul a b := ⟨towerMulF2 T.psi a.val b.val⟩
  one := ⟨0⟩
  inv a := ⟨fun r => toF2 (T.inv (ι ∘ a.val) r)⟩
  mul_assoc a b c := by
    have : Fact (Nat.Prime 2) := ⟨prime_two⟩
    apply TowerF2.ext; ext r; apply ι.injective
    have h := congr_fun (T.assoc (ι ∘ a.val) (ι ∘ b.val) (ι ∘ c.val)) r
    have h1 := towerMul_iota T a.val b.val
    have h2 := towerMul_iota T (towerMulF2 T.psi a.val b.val) c.val
    have h3 := towerMul_iota T b.val c.val
    have h4 := towerMul_iota T a.val (towerMulF2 T.psi b.val c.val)
    change (ι ∘ towerMulF2 T.psi (towerMulF2 T.psi a.val b.val) c.val) r =
      (ι ∘ towerMulF2 T.psi a.val (towerMulF2 T.psi b.val c.val)) r
    rw [← h2, ← h1, ← h4, ← h3]; exact h
  one_mul a := by
    have : Fact (Nat.Prime 2) := ⟨prime_two⟩
    apply TowerF2.ext; ext r; apply ι.injective
    have h0 : ι ∘ (0 : Fin d → F2) = 0 := by ext; simp
    have h := congr_fun (T.zero_left (ι ∘ a.val)) r
    rw [← h0, towerMul_iota] at h; exact h
  mul_one a := by
    have : Fact (Nat.Prime 2) := ⟨prime_two⟩
    apply TowerF2.ext; ext r; apply ι.injective
    have h0 : ι ∘ (0 : Fin d → F2) = 0 := by ext; simp
    have h := congr_fun (T.zero_right (ι ∘ a.val)) r
    rw [← h0, towerMul_iota] at h; exact h
  inv_mul_cancel a := by
    have : Fact (Nat.Prime 2) := ⟨prime_two⟩
    apply TowerF2.ext; ext r; apply ι.injective
    have hinv : (ι ∘ fun s => toF2 (T.inv (ι ∘ a.val) s)) = T.inv (ι ∘ a.val) := by
      ext s; exact iota_toF2 (T.inv_isF2 (fun t => isF2_iota (a.val t)) s)
    have h := congr_fun (T.mul_inv_left (ι ∘ a.val)) r; rw [← hinv, towerMul_iota] at h
    change ι (towerMulF2 T.psi _ a.val r) = ι 0
    rw [map_zero]; exact h

/-- Bottom `d` coordinates of `T : StrictTower (d + 1)`. -/
private noncomputable def StrictTower.init {d : ℕ} (T : StrictTower (d + 1)) : StrictTower d where
  psi r := T.psi r.castSucc
  assoc x y z := by
    have hinit : ∀ a b : Fin d → K2, ∀ s : Fin d, towerMul T.psi (snoc a 0) (snoc b 0) s.castSucc =
          towerMul (fun t : Fin d => T.psi t.castSucc) a b s := by
      intro a b s; simp only [towerMul, snoc_castSucc]
      congr 2; ext u
      cases u with
      | inl i =>
        change (snoc a 0 : Fin (d + 1) → K2) (⟨i.1, i.2.trans s.2⟩ : Fin d).castSucc = _
        rw [snoc_castSucc]; rfl
      | inr i =>
        change (snoc b 0 : Fin (d + 1) → K2) (⟨i.1, i.2.trans s.2⟩ : Fin d).castSucc = _
        rw [snoc_castSucc]; rfl
    have htake : ∀ (r : Fin d) (w : Fin (d + 1) → K2) (v : Fin d → K2),
        (∀ s : Fin d, w s.castSucc = v s) → takeFin r.castSucc w = takeFin r v := by
      intro r w v hw; ext i; exact hw ⟨i.1, i.2.trans r.2⟩
    ext r; have h := congr_fun (T.assoc (snoc x 0) (snoc y 0) (snoc z 0)) r.castSucc
    simp only [towerMul, snoc_castSucc] at h ⊢
    rw [htake r _ _ (hinit x y), htake r _ _ (hinit y z), htake r _ x (fun s => by simp),
      htake r _ y (fun s => by simp),
      htake r _ z (fun s => by simp)] at h
    exact h
  zero_left x := by
    ext r; have h := congr_fun (T.zero_left (snoc x 0)) r.castSucc
    simp only [towerMul, snoc_castSucc, Pi.zero_apply] at h ⊢
    rw [← h]; congr 2; ext u
    cases u with
    | inl _ => rfl
    | inr i =>
      change _ = (snoc x 0 : Fin (d + 1) → K2) (⟨i.1, i.2.trans r.2⟩ : Fin d).castSucc
      rw [snoc_castSucc]; rfl
  zero_right x := by
    ext r; have h := congr_fun (T.zero_right (snoc x 0)) r.castSucc
    simp only [towerMul, snoc_castSucc, Pi.zero_apply] at h ⊢
    rw [← h]; congr 2; ext u
    cases u with
    | inl i =>
      change _ = (snoc x 0 : Fin (d + 1) → K2) (⟨i.1, i.2.trans r.2⟩ : Fin d).castSucc
      rw [snoc_castSucc]; rfl
    | inr _ => rfl

private lemma towerMul_snoc {d : ℕ} (T : StrictTower (d + 1)) (x y : Fin d → K2) (a b : K2) :
    towerMul T.psi (snoc x a) (snoc y b) = snoc (towerMul T.init.psi x y)
        (a + b + eval₂ ι (elim x y) (T.psi (last d))) := by
  ext i; refine lastCases ?_ (fun r => ?_) i
  · simp only [towerMul, snoc_last]
    congr 2; ext u
    cases u with
    | inl j =>
      change (snoc x a : Fin (d + 1) → K2) (⟨j.1, j.2⟩ : Fin d).castSucc = x ⟨j.1, j.2⟩
      rw [snoc_castSucc]
    | inr j =>
      change (snoc y b : Fin (d + 1) → K2) (⟨j.1, j.2⟩ : Fin d).castSucc = y ⟨j.1, j.2⟩
      rw [snoc_castSucc]
  · simp only [towerMul, StrictTower.init, snoc_castSucc]
    congr 2; ext u
    cases u with
    | inl j =>
      change (snoc x a : Fin (d + 1) → K2) (⟨j.1, j.2.trans r.2⟩ : Fin d).castSucc = _
      rw [snoc_castSucc]; rfl
    | inr j =>
      change (snoc y b : Fin (d + 1) → K2) (⟨j.1, j.2.trans r.2⟩ : Fin d).castSucc = _
      rw [snoc_castSucc]; rfl

private noncomputable def snocPsi {d : ℕ} (psi : (r : Fin d) → MvPoly (Fin r.1 ⊕ Fin r.1) F2)
    (ψ : MvPoly (Fin d ⊕ Fin d) F2) (r : Fin (d + 1)) :
    MvPoly (Fin r.1 ⊕ Fin r.1) F2 :=
  if h : r.1 < d then psi ⟨r.1, h⟩
  else rename
    (Equiv.sumCongr (finCongr (by omega : d = r.1)) (finCongr (by omega : d = r.1))) ψ

private lemma towerMul_snocPsi {d : ℕ} (psi : (r : Fin d) → MvPoly (Fin r.1 ⊕ Fin r.1) F2)
    (ψ : MvPoly (Fin d ⊕ Fin d) F2) (x y : Fin (d + 1) → K2) :
    towerMul (snocPsi psi ψ) x y = snoc (towerMul psi (init x) (init y)) (x (last d) + y (last d) +
          eval₂ ι (elim (init x) (init y)) ψ) := by
  ext i; refine lastCases ?_ (fun r => ?_) i
  · simp only [towerMul, snocPsi, Fin.val_last, lt_irrefl, ↓reduceDIte, snoc_last, eval₂_rename]
    congr 2; ext u; cases u <;> rfl
  · simp only [towerMul, snocPsi, Fin.val_castSucc, dif_pos r.2, snoc_castSucc]; rfl

/-- Extend `T : StrictTower d` by a normalized 2-cocycle `ψ` (verified via a surjective group hom
from a group law `mulK` on `Fin n → K2`). -/
private noncomputable def StrictTower.snocOfSurj {n d : ℕ} (T : StrictTower d)
    (ψ : MvPoly (Fin d ⊕ Fin d) F2)
    (mulK : (Fin n → K2) → (Fin n → K2) → (Fin n → K2))
    (hassoc : ∀ a b c, mulK (mulK a b) c = mulK a (mulK b c))
    (hzL : ∀ a, mulK 0 a = a) (hzR : ∀ a, mulK a 0 = a)
    (θ : Fin (d + 1) → MvPoly (Fin n) F2)
    (hθ0 : evalTuple θ 0 = 0)
    (hθmul : ∀ a b, evalTuple θ (mulK a b) = towerMul (snocPsi T.psi ψ) (evalTuple θ a)
      (evalTuple θ b))
    (hθsurj : Surjective (evalTuple θ)) : StrictTower (d + 1) where
  psi := snocPsi T.psi ψ
  assoc x y z := by
    obtain ⟨a, rfl⟩ := hθsurj x; obtain ⟨b, rfl⟩ := hθsurj y; obtain ⟨c, rfl⟩ := hθsurj z
    rw [← hθmul a b, ← hθmul (mulK a b) c, hassoc, hθmul a (mulK b c), hθmul b c]
  zero_left x := by
    obtain ⟨a, rfl⟩ := hθsurj x; rw [← hθ0, ← hθmul 0 a, hzL]
  zero_right x := by
    obtain ⟨a, rfl⟩ := hθsurj x; rw [← hθ0, ← hθmul a 0, hzR]

/-- Chevalley + Nullstellensatz: for any prime kernel of a `K2`-algebra homomorphism
`Φ : MvPolynomial (Fin m) K2 →ₐ[K2] MvPolynomial (Fin n) K2`, there is `H ∉ ker Φ` such that
every point of `V(ker Φ) \ V(H)` lies in the image of the induced map `K2^n → K2^m`. -/
private lemma chevalley_dense_open {m n : ℕ} (Φ : MvPoly (Fin m) K2 →ₐ[K2] MvPoly (Fin n) K2) :
    ∃ H : MvPoly (Fin m) K2, Φ H ≠ 0 ∧ ∀ x : Fin m → K2,
        (∀ Q : MvPoly (Fin m) K2, Φ Q = 0 → eval x Q = 0) →
        eval x H ≠ 0 →
        ∃ w : Fin n → K2, ∀ i : Fin m, eval w (Φ (X i)) = x i := by
  have : Fact (Nat.Prime 2) := ⟨prime_two⟩
  let I : Ideal (MvPoly (Fin m) K2) := RingHom.ker Φ.toRingHom
  let R := MvPoly (Fin m) K2 ⧸ I
  have hIprime : I.IsPrime := RingHom.ker_isPrime Φ.toRingHom
  let φ : R →+* MvPoly (Fin n) K2 := Ideal.Quotient.lift I Φ.toRingHom fun _ h => h
  have hφinj : Injective φ := fun a b hab => by
    obtain ⟨qa, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨qb, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact Ideal.Quotient.eq.mpr (show Φ (qa - qb) = 0 by rw [map_sub, sub_eq_zero]; exact hab)
  have hfp : φ.FinitePresentation := by
    classical
    let : Algebra R (MvPoly (Fin n) K2) := φ.toAlgebra
    have hft : Algebra.FiniteType R (MvPoly (Fin n) K2) := by
      refine ⟨⟨univ.image X, ?_⟩⟩
      rw [eq_top_iff]
      intro p _; refine MvPolynomial.induction_on p (fun c => ?_)
        (fun a b ha hb => Subalgebra.add_mem _ ha hb)
        (fun a i ha => Subalgebra.mul_mem _ ha
          (Algebra.subset_adjoin (mem_image.mpr ⟨i, mem_univ i, rfl⟩)))
      have hc : C c = algebraMap R (MvPoly (Fin n) K2) (Ideal.Quotient.mk I (C c)) := by
        change C c = Φ (C c); exact (Φ.commutes c).symm
      rw [hc]; exact Subalgebra.algebraMap_mem _ _
    have hnoeth : IsNoetherianRing R := Ideal.Quotient.isNoetherianRing I
    have hfpA : Algebra.FinitePresentation R (MvPoly (Fin n) K2) :=
      Algebra.FinitePresentation.of_finiteType.mp hft
    exact RingHom.finitePresentation_algebraMap.mpr hfpA
  have hcons := PrimeSpectrum.isConstructible_range_comap hfp
  obtain ⟨S, hS⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr hcons
  have : IsDomain R := (Ideal.Quotient.isDomain_iff_prime I).mpr hIprime
  let botR : PrimeSpectrum R := ⟨⊥, Ideal.isPrime_bot⟩
  let botN : PrimeSpectrum (MvPoly (Fin n) K2) := ⟨⊥, Ideal.isPrime_bot⟩
  have hbot_mem : botR ∈ S.toSet := by
    rw [hS]; refine ⟨botN, PrimeSpectrum.ext (Ideal.ext fun r => ?_)⟩
    simp only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, Ideal.mem_bot, botR, botN]
    exact ⟨fun hr => hφinj (by rwa [map_zero]), fun hr => by rw [hr, map_zero]⟩
  simp only [PrimeSpectrum.ConstructibleSetData.toSet, Set.mem_iUnion,
    PrimeSpectrum.BasicConstructibleSetData.toSet, Set.mem_sdiff,
    PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff] at hbot_mem
  obtain ⟨C, hCS, hCg, hCf⟩ := hbot_mem; obtain ⟨H, hH⟩ := Ideal.Quotient.mk_surjective C.f
  have hΦH : Φ H ≠ 0 := by
    intro hz; apply hCf
    change C.f = 0; rw [← hH]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hz
  refine ⟨H, hΦH, fun x hx hHx => ?_⟩
  let mx : Ideal (MvPoly (Fin m) K2) := vanishingIdeal K2 {x}; have hmx_max : mx.IsMaximal := by
    have hker : mx = RingHom.ker (eval x) := by ext q; simp [mx]
    have hsurj : Surjective (eval x : MvPoly (Fin m) K2 →+* K2) :=
      fun c => ⟨MvPolynomial.C c, eval_C c⟩
    rw [hker]; exact Ideal.Quotient.maximal_of_isField _
      ((RingHom.quotientKerEquivOfSurjective hsurj).toMulEquiv.isField (Field.toIsField K2))
  have hIle : I ≤ mx := fun Q hQ => by
    rw [mem_vanishingIdeal_singleton_iff]; exact hx Q hQ
  let px : Ideal R := Ideal.map (Ideal.Quotient.mk I) mx
  have hpx_comap : Ideal.comap (Ideal.Quotient.mk I) px = mx := by
    rw [Ideal.comap_map_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hIle]
  have hpx_max : px.IsMaximal := by
    refine ⟨⟨fun htop => hmx_max.ne_top ?_, fun J hlt => ?_⟩⟩
    · rw [← hpx_comap, htop]; rfl
    · have hlt' : mx < Ideal.comap (Ideal.Quotient.mk I) J := by
        rw [← hpx_comap]; refine lt_of_le_of_ne (Ideal.comap_mono hlt.le) fun he => hlt.not_ge ?_
        intro r hr; obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective r
        have : q ∈ Ideal.comap (Ideal.Quotient.mk I) px := he ▸ hr; exact this
      have htop' : Ideal.comap (Ideal.Quotient.mk I) J = ⊤ := hmx_max.out.2 _ hlt'; rw [eq_top_iff]
      intro r _; obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective r
      have : q ∈ Ideal.comap (Ideal.Quotient.mk I) J := htop' ▸ Submodule.mem_top; exact this
  let pSpec : PrimeSpectrum R := ⟨px, hpx_max.isPrime⟩; have hpSpec_mem : pSpec ∈ S.toSet := by
    simp only [PrimeSpectrum.ConstructibleSetData.toSet, Set.mem_iUnion]; refine ⟨C, hCS, ?_, ?_⟩
    · rw [PrimeSpectrum.mem_zeroLocus]
      rintro _ ⟨j, rfl⟩
      have hz : C.g j = 0 := Ideal.mem_bot.mp (hCg ⟨j, rfl⟩)
      rw [hz]; exact px.zero_mem
    · rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
      intro hmem; apply hHx; rw [← hH] at hmem
      have : H ∈ mx := by rw [← hpx_comap]; exact hmem
      rwa [mem_vanishingIdeal_singleton_iff] at this
  rw [hS] at hpSpec_mem; obtain ⟨qSpec, hqSpec⟩ := hpSpec_mem
  have hqne : qSpec.asIdeal ≠ ⊤ := qSpec.isPrime.ne_top
  obtain ⟨M, hMmax, hqle⟩ := Ideal.exists_le_maximal qSpec.asIdeal hqne
  have hcomap_eq : Ideal.comap φ M = px := by
    have hle : px ≤ Ideal.comap φ M := by
      have : Ideal.comap φ qSpec.asIdeal = px := congr_arg PrimeSpectrum.asIdeal hqSpec
      rw [← this]; exact Ideal.comap_mono hqle
    by_cases he : px = Ideal.comap φ M
    · exact he.symm
    · have ht : Ideal.comap φ M = ⊤ := hpx_max.out.2 _ (lt_of_le_of_ne hle he)
      exfalso; apply hMmax.ne_top
      rw [Ideal.eq_top_iff_one]; have : (1 : R) ∈ Ideal.comap φ M := ht ▸ Submodule.mem_top
      simpa using this
  obtain ⟨w, rfl⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal K2 hMmax
  refine ⟨w, fun i => sub_eq_zero.mp ?_⟩
  let q : MvPoly (Fin m) K2 := X i - MvPolynomial.C (x i); have hqmx : q ∈ mx := by simp [q, mx]
  have hqpx : Ideal.Quotient.mk I q ∈ px := Ideal.mem_map_of_mem _ hqmx; rw [← hcomap_eq] at hqpx
  change Φ q ∈ vanishingIdeal K2 {w} at hqpx
  rw [mem_vanishingIdeal_singleton_iff] at hqpx; simpa [q] using hqpx

/-- Any nonzero `P ∈ (MvPolynomial (Fin d) K2)[Y]` of positive degree and any `Q` satisfy
`P.leadingCoeff ^ k * Q = U * P + R` with `R = 0 ∨ R.natDegree < P.natDegree`. -/
private lemma poly_pseudo_div {A : Type} [CommRing A] [IsDomain A] (P : A[X]) (hP : P ≠ 0) :
    ∀ n : ℕ, ∀ Q : A[X], Q.natDegree ≤ n → ∃ (k : ℕ) (U R : A[X]),
        Polynomial.C (P.leadingCoeff ^ k) * Q = U * P + R ∧
        (R = 0 ∨ R.natDegree < P.natDegree)
  | n, Q, hQn => by
    by_cases hQ0 : Q = 0
    · exact ⟨0, 0, 0, by simp [hQ0], Or.inl rfl⟩
    · by_cases hlt : Q.natDegree < P.natDegree
      · exact ⟨0, 0, Q, by simp, Or.inr hlt⟩
      · have hge : P.natDegree ≤ Q.natDegree := by omega
        let Q₁ : A[X] := Polynomial.C P.leadingCoeff * Q -
          Polynomial.monomial (Q.natDegree - P.natDegree) Q.leadingCoeff * P
        by_cases hQ₁0 : Q₁ = 0
        · refine ⟨1, Polynomial.monomial (Q.natDegree - P.natDegree) Q.leadingCoeff, 0, ?_,
            Or.inl rfl⟩
          rw [pow_one, add_zero]; exact sub_eq_zero.mp hQ₁0
        · have hQ₁lt : Q₁.natDegree < Q.natDegree := by
            have hle : Q₁.natDegree ≤ Q.natDegree := by
              refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
              · exact Polynomial.natDegree_C_mul_le _ _
              · refine (Polynomial.natDegree_mul_le).trans ?_
                have := Polynomial.natDegree_monomial_le (a := Q.leadingCoeff)
                  (m := Q.natDegree - P.natDegree)
                omega
            refine lt_of_le_of_ne hle fun heq => ?_
            apply leadingCoeff_ne_zero.mpr hQ₁0
            rw [leadingCoeff, heq]
            have hsub : Q.natDegree - P.natDegree + P.natDegree = Q.natDegree := by omega
            have hc : P.coeff (Q.natDegree - (Q.natDegree - P.natDegree)) = P.leadingCoeff := by
              rw [leadingCoeff]; congr 1; omega
            have hcm : (Polynomial.monomial (Q.natDegree - P.natDegree) Q.leadingCoeff * P).coeff
                Q.natDegree = Q.leadingCoeff * P.leadingCoeff := by
              rw [← C_mul_X_pow_eq_monomial, mul_assoc, Polynomial.coeff_C_mul,
                mul_comm (Polynomial.X ^ _), Polynomial.coeff_mul_X_pow', if_pos (by omega), hc]
            rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, hcm]
            change P.leadingCoeff * Q.leadingCoeff - Q.leadingCoeff * P.leadingCoeff = 0; ring
          have hn : 0 < n := by omega
          obtain ⟨k, U, R, heq, hR⟩ := poly_pseudo_div P hP (n - 1) Q₁ (by omega)
          refine ⟨k + 1, U + Polynomial.C (P.leadingCoeff ^ k) *
              Polynomial.monomial (Q.natDegree - P.natDegree) Q.leadingCoeff,
            R, ?_, hR⟩
          have hQ₁eq : Polynomial.C P.leadingCoeff * Q = Q₁ +
              Polynomial.monomial (Q.natDegree - P.natDegree) Q.leadingCoeff * P := by
            simp [Q₁]
          calc Polynomial.C (P.leadingCoeff ^ (k + 1)) * Q
              = Polynomial.C (P.leadingCoeff ^ k) * (Polynomial.C P.leadingCoeff * Q) := by
                rw [pow_succ, map_mul, mul_assoc]
            _ = Polynomial.C (P.leadingCoeff ^ k) * Q₁ + Polynomial.C (P.leadingCoeff ^ k) *
                  Polynomial.monomial (Q.natDegree - P.natDegree) Q.leadingCoeff * P := by
                rw [hQ₁eq, mul_add, mul_assoc]
            _ = _ := by rw [heq]; ring

/-- Clearing denominators of a Bezout relation in `(FractionRing A)[Y]`. -/
private lemma poly_cleared_bezout {A : Type} [CommRing A] [IsDomain A]
    (P Q : A[X]) (hcop : IsCoprime (P.map (algebraMap A (FractionRing A)))
      (Q.map (algebraMap A (FractionRing A)))) :
    ∃ (Δ : A) (U V : A[X]), Δ ≠ 0 ∧ U * P + V * Q = Polynomial.C Δ := by
  let K := FractionRing A
  have hinj : Injective (algebraMap A K) := IsFractionRing.injective A K
  obtain ⟨uK, vK, huv⟩ := hcop
  have hclear : ∀ f : K[X], ∃ (d : A) (F : A[X]),
      d ≠ 0 ∧ Polynomial.C (algebraMap A K d) * f = F.map (algebraMap A K) := by
    intro f
    induction f using Polynomial.induction_on' with
    | add a b ha hb =>
      obtain ⟨da, Fa, hda, hea⟩ := ha; obtain ⟨db, Fb, hdb, heb⟩ := hb
      refine ⟨da * db, Polynomial.C db * Fa + Polynomial.C da * Fb, mul_ne_zero hda hdb, ?_⟩
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, map_mul, mul_add]
      rw [← hea, ← heb]; ring
    | monomial i c =>
      obtain ⟨⟨num, den⟩, hden⟩ := IsLocalization.surj (nonZeroDivisors A) c
      have hden_ne : (den : A) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp den.2
      refine ⟨den, Polynomial.monomial i num, hden_ne, ?_⟩
      rw [map_monomial, ← C_mul_X_pow_eq_monomial,
        ← C_mul_X_pow_eq_monomial, ← mul_assoc, ← map_mul, mul_comm _ c, hden]
  obtain ⟨du, U, hdu, heu⟩ := hclear uK; obtain ⟨dv, V, hdv, hev⟩ := hclear vK
  refine ⟨du * dv, Polynomial.C dv * U, Polynomial.C du * V, mul_ne_zero hdu hdv, ?_⟩
  apply Polynomial.map_injective (algebraMap A K) hinj
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, map_mul]; rw [← heu, ← hev]
  calc Polynomial.C (algebraMap A K dv) * (Polynomial.C (algebraMap A K du) * uK) *
        Polynomial.map (algebraMap A K) P +
        Polynomial.C (algebraMap A K du) * (Polynomial.C (algebraMap A K dv) * vK) *
        Polynomial.map (algebraMap A K) Q
      = Polynomial.C (algebraMap A K du) * Polynomial.C (algebraMap A K dv) *
        (uK * Polynomial.map (algebraMap A K) P + vK * Polynomial.map (algebraMap A K) Q) := by
        ring
    _ = Polynomial.C (algebraMap A K du * algebraMap A K dv) *
        (uK * Polynomial.map (algebraMap A K) P + vK * Polynomial.map (algebraMap A K) Q) := by
        congr 1; exact C_mul.symm
    _ = Polynomial.C (algebraMap A K du * algebraMap A K dv) := by rw [huv, mul_one]
    _ = Polynomial.C (algebraMap A K du) * Polynomial.C (algebraMap A K dv) := C_mul

/-- Purely inseparable single-valued graph lemma: if `θ : K2^n → K2^d` is surjective and for every
`x ∈ K2^d` there is a unique `y ∈ K2` with `(x, y) ∈ range(θ, ζ)`, then `ζ ^ (2 ^ s) = g(θ)` for
some `s : ℕ` and `g : MvPolynomial (Fin d) (ZMod 2)`. -/
private lemma exists_two_pow_eq_poly {n d : ℕ} (θ : Fin d → MvPoly (Fin n) F2)
    (hθsurj : Surjective (evalTuple θ))
    (ζ : MvPoly (Fin n) F2)
    (huniq : ∀ w₁ w₂ : Fin n → K2, evalTuple θ w₁ = evalTuple θ w₂ → eval₂ ι w₁ ζ = eval₂ ι w₂ ζ) :
    ∃ (s : ℕ) (g : MvPoly (Fin d) F2), ∀ w : Fin n → K2, (eval₂ ι w ζ) ^ (2 ^ s) =
        eval₂ ι (evalTuple θ w) g := by
  classical
  have : Fact (Nat.Prime 2) := ⟨prime_two⟩; have : CharP K2 2 := charP_K2
  have : Infinite K2 := infinite_K2
  let A := MvPoly (Fin d) K2
  let θK : Fin d → MvPoly (Fin n) K2 := fun r => MvPolynomial.map ι (θ r)
  let embA : A →ₐ[K2] MvPoly (Fin n) K2 := aeval θK
  have hembA_ev : ∀ (q : A) (w : Fin n → K2), eval w (embA q) = eval (evalTuple θ w) q := by
    intro q w
    induction q using MvPolynomial.induction_on with
    | C c =>
      rw [eval_C, show embA (C c) = C c from embA.commutes c, eval_C]
    | add a b ha hb => simp [map_add, ha, hb]
    | mul_X a r ha =>
      rw [map_mul, map_mul, map_mul, ha, eval_X]; congr 1
      rw [show embA (X r) = θK r from aeval_X θK r]; exact eval_map ι w (θ r)
  have hembA_inj : Injective embA := by
    intro p q hpq; apply sub_eq_zero.mp; apply mvPoly_k2_eq_zero
    intro x; obtain ⟨w, rfl⟩ := hθsurj x; rw [← hembA_ev, map_sub, hpq, sub_self, map_zero]
  let polyHom (η : MvPoly (Fin n) K2) : A[X] →+* MvPoly (Fin n) K2 := eval₂RingHom embA.toRingHom η
  have hker_nonempty : ∀ η : MvPoly (Fin n) K2,
      (∀ w₁ w₂ : Fin n → K2, evalTuple θ w₁ = evalTuple θ w₂ → eval w₁ η = eval w₂ η) →
      ∃ P : A[X], P ≠ 0 ∧ polyHom η P = 0 := by
    intro η hηu
    let Φ : MvPoly (Fin (d + 1)) K2 →ₐ[K2] MvPoly (Fin n) K2 := aeval (snoc θK η)
    obtain ⟨H, hΦH, hdense⟩ := chevalley_dense_open Φ; by_contra hno
    let toPA : MvPoly (Fin (d + 1)) K2 →+* A[X] := eval₂Hom (Polynomial.C.comp C)
        (snoc (fun r => Polynomial.C (X r)) Polynomial.X)
    have hcomp : ∀ Q, polyHom η (toPA Q) = Φ Q := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C c =>
        have hL : polyHom η (toPA (C c)) = C c := by
          simp only [toPA, MvPolynomial.eval₂Hom_C, RingHom.coe_comp, Function.comp_apply,
            polyHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe,
            RingHom.coe_coe]
          exact embA.commutes c
        exact hL.trans (Φ.commutes c).symm
      | add a b ha hb => simp [map_add, ha, hb]
      | mul_X a i ha =>
        simp only [map_mul, ha, toPA, Φ, MvPolynomial.eval₂Hom_X', aeval_X]
        refine lastCases ?_ (fun r => ?_) i
        · simp [polyHom]
        · congr 1
          simp only [snoc_castSucc, polyHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
          exact aeval_X θK r
    have hker0 : ∀ Q, Φ Q = 0 → Q = 0 := by
      intro Q hQ; have htoPA : toPA Q = 0 := by
        by_contra hne; exact hno ⟨toPA Q, hne, by rw [hcomp, hQ]⟩
      have htoPA_ev : ∀ (R : MvPoly (Fin (d + 1)) K2) (x : Fin d → K2) (y : K2),
          ((toPA R).map (eval x)).eval y = eval (snoc x y) R := by
        intro R x y
        induction R using MvPolynomial.induction_on with
        | C c =>
          simp only [toPA, MvPolynomial.eval₂Hom_C, RingHom.coe_comp, Function.comp_apply,
            Polynomial.map_C, Polynomial.eval_C]; rw [eval_C, eval_C]
        | add a b ha hb => simp [map_add, Polynomial.map_add, ha, hb]
        | mul_X a i ha =>
          simp only [map_mul, Polynomial.map_mul, eval_mul, ha, toPA, MvPolynomial.eval₂Hom_X']
          refine lastCases ?_ (fun r => ?_) i <;>
            simp [snoc_castSucc (α := fun _ => K2)]
      apply mvPoly_k2_eq_zero
      intro z; rw [← Fin.snoc_init_self z, ← htoPA_ev, htoPA, Polynomial.map_zero, eval_zero]
    have hHne : H ≠ 0 := fun hz => hΦH (by simp [hz])
    obtain ⟨z₀, hz₀⟩ : ∃ z₀ : Fin (d + 1) → K2, eval z₀ H ≠ 0 := by
      by_contra hall
      exact hHne (mvPoly_k2_eq_zero H fun z => by by_contra hz; exact hall ⟨z, hz⟩)
    let x₀ : Fin d → K2 := init z₀; let qH : K2[X] := (toPA H).map (eval x₀)
    have hqH_ev : ∀ y : K2, qH.eval y = eval (snoc x₀ y) H := by
      intro y
      have hgen : ∀ R : MvPoly (Fin (d + 1)) K2,
          ((toPA R).map (eval x₀)).eval y = eval (snoc x₀ y) R := by
        intro R
        induction R using MvPolynomial.induction_on with
        | C c =>
          simp only [toPA, MvPolynomial.eval₂Hom_C, RingHom.coe_comp, Function.comp_apply,
            Polynomial.map_C, Polynomial.eval_C]; rw [eval_C, eval_C]
        | add a b ha hb => simp [map_add, Polynomial.map_add, ha, hb]
        | mul_X a i ha =>
          simp only [map_mul, Polynomial.map_mul, eval_mul, ha, toPA, MvPolynomial.eval₂Hom_X']
          refine lastCases ?_ (fun r => ?_) i <;>
            simp [snoc_castSucc (α := fun _ => K2)]
      exact hgen H
    have hqH_ne : qH ≠ 0 := fun hz => hz₀ (by
      have := hqH_ev (z₀ (last d))
      rw [Fin.snoc_init_self, hz, eval_zero] at this
      exact this.symm)
    classical
    obtain ⟨S, hScard⟩ := Infinite.exists_subset_card_eq K2 (qH.natDegree + 2)
    have hex1 : ∃ y₁ ∈ S, qH.eval y₁ ≠ 0 := by
      by_contra hall; have hsub : S.val ⊆ qH.roots := Multiset.subset_iff.mpr fun y hy =>
        (mem_roots hqH_ne).mpr (by by_contra hne; exact hall ⟨y, hy, hne⟩)
      have hle : S.card ≤ qH.natDegree := (Multiset.card_le_card
        (Multiset.le_iff_subset S.nodup |>.mpr hsub)).trans qH.card_roots'
      omega
    obtain ⟨y₁, hy₁S, hy₁⟩ := hex1; have hex2 : ∃ y₂ ∈ S.erase y₁, qH.eval y₂ ≠ 0 := by
      by_contra hall
      have hsub : (S.erase y₁).val ⊆ qH.roots := Multiset.subset_iff.mpr fun y hy =>
        (mem_roots hqH_ne).mpr (by by_contra hne; exact hall ⟨y, hy, hne⟩)
      have hle : (S.erase y₁).card ≤ qH.natDegree := (Multiset.card_le_card
        (Multiset.le_iff_subset (S.erase y₁).nodup |>.mpr hsub)).trans qH.card_roots'
      have hce : (S.erase y₁).card = qH.natDegree + 1 := by
        rw [Finset.card_erase_of_mem hy₁S]; omega
      omega
    obtain ⟨y₂, hy₂E, hy₂⟩ := hex2; have hy21 : y₂ ≠ y₁ := (mem_erase.mp hy₂E).1
    obtain ⟨w₁, hw₁⟩ := hdense (snoc x₀ y₁) (fun Q hQ => by simp [hker0 Q hQ])
      (by rwa [← hqH_ev])
    obtain ⟨w₂, hw₂⟩ := hdense (snoc x₀ y₂) (fun Q hQ => by simp [hker0 Q hQ])
      (by rwa [← hqH_ev])
    have hθeq : evalTuple θ w₁ = evalTuple θ w₂ := by
      ext r; have h1 := hw₁ r.castSucc
      have h2 := hw₂ r.castSucc; simp only [Φ, aeval_X, snoc_castSucc, θK, eval_map] at h1 h2
      exact h1.trans h2.symm
    have hη1 : eval w₁ η = y₁ := by simpa [Φ] using hw₁ (last d)
    have hη2 : eval w₂ η = y₂ := by simpa [Φ] using hw₂ (last d)
    exact hy21 ((hη2.symm.trans (hηu w₂ w₁ hθeq.symm)).trans hη1)
  have hmain : ∀ M : ℕ, ∀ η : MvPoly (Fin n) K2,
      (∀ w₁ w₂ : Fin n → K2, evalTuple θ w₁ = evalTuple θ w₂ → eval w₁ η = eval w₂ η) →
      (∃ P : A[X], P ≠ 0 ∧ polyHom η P = 0 ∧ P.natDegree ≤ M) →
      ∃ (s : ℕ) (g : A), η ^ (2 ^ s) = embA g := by
    intro M
    induction M using Nat.strong_induction_on with
    | h M ih =>
      intro η hηu ⟨P₀, hP₀ne, hP₀ker, hP₀deg⟩
      classical
      let degSet : Set ℕ := {k | ∃ P : A[X], P ≠ 0 ∧ polyHom η P = 0 ∧ P.natDegree = k}
      have hds : degSet.Nonempty := ⟨P₀.natDegree, P₀, hP₀ne, hP₀ker, rfl⟩
      let m : ℕ := Nat.find hds; obtain ⟨P, hPne, hPker, hPdeg⟩ := Nat.find_spec hds
      have hPmin : ∀ Q : A[X], Q ≠ 0 → polyHom η Q = 0 → m ≤ Q.natDegree :=
        fun Q hQ hQk => Nat.find_min' hds ⟨Q, hQ, hQk, rfl⟩
      have hmle : m ≤ M := (hPmin P₀ hP₀ne hP₀ker).trans hP₀deg; have hmpos : 0 < m := by
        by_contra h0; have hm0 : m = 0 := by omega
        rw [eq_C_of_natDegree_eq_zero (hPdeg.trans hm0)] at hPker hPne
        simp only [polyHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C] at hPker
        have hc0 : P.coeff 0 = 0 := hembA_inj (by simpa using hPker); exact hPne (by simp [hc0])
      by_cases hderiv : Polynomial.derivative P = 0
      · have : CharP A 2 := charP_of_injective_algebraMap (C_injective _ K2) 2
        have hodd : ∀ j : ℕ, j % 2 = 1 → P.coeff j = 0 := by
          intro j hj; have hpos : 0 < j := by omega
          have hc := congr_arg (fun q => q.coeff (j - 1)) hderiv
          rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hc
          have hsub : j - 1 + 1 = j := by omega
          rw [hsub] at hc; have hcast : (((j - 1 : ℕ) : A) + 1) = 1 := by
            have hj1 : j - 1 = 2 * (j / 2) := by omega
            have h2A : ((2 : ℕ) : A) = 0 := CharP.cast_eq_zero A 2
            rw [hj1, Nat.cast_mul, h2A, zero_mul, zero_add]
          rwa [hcast, mul_one] at hc
        have hmeven : m % 2 = 0 := by
          by_contra ho; have : m % 2 = 1 := by omega
          exact leadingCoeff_ne_zero.mpr hPne
            (by rw [leadingCoeff, hPdeg]; exact hodd m this)
        let Q : A[X] := ∑ j ∈ range (m / 2 + 1), Polynomial.monomial j (P.coeff (2 * j))
        have hQne : Q ≠ 0 := by
          intro hz; have hc := congr_arg (fun q => q.coeff (m / 2)) hz
          simp only [Q, finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at hc
          rw [sum_eq_single (m / 2) (fun j _ hj => if_neg hj)
            (fun hn => (hn (mem_range.mpr (by omega))).elim), if_pos rfl] at hc
          have h2 : 2 * (m / 2) = m := by omega
          have hPd : m = P.natDegree := hPdeg.symm
          rw [h2, hPd] at hc; exact leadingCoeff_ne_zero.mpr hPne hc
        have hQdeg : Q.natDegree ≤ m / 2 :=
          Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj =>
            (Polynomial.natDegree_monomial_le _).trans (by rw [mem_range] at hj; omega)
        have hQker : polyHom (η ^ 2) Q = 0 := by
          rw [← hPker, P.as_sum_range_C_mul_X_pow, hPdeg]
          simp only [Q, polyHom, map_sum, Polynomial.coe_eval₂RingHom,
            Polynomial.eval₂_monomial, Polynomial.eval₂_mul, Polynomial.eval₂_C,
            Polynomial.eval₂_X_pow, ← pow_mul]
          symm
          have hbij : ∑ i ∈ range (m + 1), embA (P.coeff i) * η ^ i =
              ∑ j ∈ range (m / 2 + 1), embA (P.coeff (2 * j)) * η ^ (2 * j) := by
            have hsub : (range (m / 2 + 1)).image (2 * ·) ⊆ range (m + 1) := by
              intro i hi; obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
              rw [mem_range] at hj ⊢; omega
            rw [← sum_subset hsub]
            · rw [sum_image (fun a _ b _ h => by omega)]
            · intro i hi hni; have ho : i % 2 = 1 := by
                by_contra he; apply hni; refine mem_image.mpr ⟨i / 2, mem_range.mpr ?_, by omega⟩
                rw [mem_range] at hi; omega
              rw [hodd i ho, map_zero, zero_mul]
          simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using hbij
        have hmlt : m / 2 < M := by omega
        obtain ⟨s, g, hsg⟩ := ih (m / 2) hmlt (η ^ 2)
          (fun w₁ w₂ hw => by simp [hηu w₁ w₂ hw]) ⟨Q, hQne, hQker, hQdeg⟩
        refine ⟨s + 1, g, ?_⟩
        rwa [pow_succ', pow_mul]
      · have hm1 : m = 1 := by
          by_contra hmne1; have hmge2 : 2 ≤ m := by omega
          let K := FractionRing A
          let PK : K[X] := P.map (algebraMap A K)
          have hinj : Injective (algebraMap A K) := IsFractionRing.injective A K
          have hPKdeg : PK.natDegree = m := by
            rw [Polynomial.natDegree_map_eq_of_injective hinj, hPdeg]
          have hPK_irr : Irreducible PK := by
            have hPKnu : ¬ IsUnit PK := fun hu => by
              have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
            refine ⟨hPKnu, fun f g hfg => ?_⟩
            by_contra hboth; have hfn : ¬ IsUnit f := fun hu => hboth (Or.inl hu)
            have hgn : ¬ IsUnit g := fun hu => hboth (Or.inr hu)
            have hfne : f ≠ 0 := by
              rintro rfl; rw [zero_mul] at hfg
              rw [hfg, Polynomial.natDegree_zero] at hPKdeg; omega
            have hgne : g ≠ 0 := by
              rintro rfl; rw [mul_zero] at hfg
              rw [hfg, Polynomial.natDegree_zero] at hPKdeg; omega
            have hfpos : 0 < f.natDegree := by
              by_contra h0; have hd : f.natDegree = 0 := by omega
              rw [eq_C_of_natDegree_eq_zero hd] at hfn hfne
              exact hfn (IsUnit.map Polynomial.C (Ne.isUnit (by simpa using hfne)))
            have hgpos : 0 < g.natDegree := by
              by_contra h0; have hd : g.natDegree = 0 := by omega
              rw [eq_C_of_natDegree_eq_zero hd] at hgn hgne
              exact hgn (IsUnit.map Polynomial.C (Ne.isUnit (by simpa using hgne)))
            have hsum_deg : f.natDegree + g.natDegree = m := by
              rw [← hPKdeg, hfg, natDegree_mul hfne hgne]
            have hcl : ∀ q : K[X], ∃ (d : A) (F : A[X]),
                d ≠ 0 ∧ Polynomial.C (algebraMap A K d) * q = F.map (algebraMap A K) := by
              intro q
              induction q using Polynomial.induction_on' with
              | add a b ha hb =>
                obtain ⟨da, Fa, hda, hea⟩ := ha; obtain ⟨db, Fb, hdb, heb⟩ := hb
                refine ⟨da * db, Polynomial.C db * Fa + Polynomial.C da * Fb,
                  mul_ne_zero hda hdb, ?_⟩
                simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, map_mul,
                  mul_add, ← hea, ← heb]; ring
              | monomial i c =>
                obtain ⟨⟨num, den⟩, hden⟩ := IsLocalization.surj (nonZeroDivisors A) c
                refine ⟨den, Polynomial.monomial i num,
                  mem_nonZeroDivisors_iff_ne_zero.mp den.2, ?_⟩
                rw [map_monomial, ← C_mul_X_pow_eq_monomial,
                  ← C_mul_X_pow_eq_monomial, ← mul_assoc, ← map_mul,
                  mul_comm _ c, hden]
            obtain ⟨df, F, hdf, hef⟩ := hcl f; obtain ⟨dg, G, hdg, heg⟩ := hcl g
            have hprod : Polynomial.C (df * dg) * P = F * G := by
              apply Polynomial.map_injective (algebraMap A K) hinj
              simp only [Polynomial.map_mul, Polynomial.map_C, map_mul, ← hef, ← heg]
              change Polynomial.C (algebraMap A K df) * Polynomial.C (algebraMap A K dg) * PK = _
              rw [hfg]; ring
            have hFdeg : F.natDegree = f.natDegree := by
              rw [← Polynomial.natDegree_map_eq_of_injective hinj, ← hef,
                Polynomial.natDegree_C_mul (by intro h; exact hdf (hinj (by rwa [map_zero])))]
            have hGdeg : G.natDegree = g.natDegree := by
              rw [← Polynomial.natDegree_map_eq_of_injective hinj, ← heg,
                Polynomial.natDegree_C_mul (by intro h; exact hdg (hinj (by rwa [map_zero])))]
            have hFGker : polyHom η F * polyHom η G = 0 := by
              rw [← map_mul, ← hprod, map_mul, hPker, mul_zero]
            rcases mul_eq_zero.mp hFGker with hFk | hGk
            · have hFne : F ≠ 0 := fun hz => by rw [hz, Polynomial.natDegree_zero] at hFdeg; omega
              have := hPmin F hFne hFk; omega
            · have hGne : G ≠ 0 := fun hz => by rw [hz, Polynomial.natDegree_zero] at hGdeg; omega
              have := hPmin G hGne hGk; omega
          have hcop_of_not_ker : ∀ Q : A[X], polyHom η Q ≠ 0 →
              IsCoprime PK (Q.map (algebraMap A K)) := by
            intro Q hQk; refine (irreducible_iff_prime.mp hPK_irr).coprime_iff_not_dvd.mpr ?_
            rintro ⟨r, hr⟩
            have hcl : ∃ (d : A) (R : A[X]),
                d ≠ 0 ∧ Polynomial.C (algebraMap A K d) * r = R.map (algebraMap A K) := by
              clear hr
              induction r using Polynomial.induction_on' with
              | add a b ha hb =>
                obtain ⟨da, Fa, hda, hea⟩ := ha; obtain ⟨db, Fb, hdb, heb⟩ := hb
                refine ⟨da * db, Polynomial.C db * Fa + Polynomial.C da * Fb,
                  mul_ne_zero hda hdb, ?_⟩
                simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, map_mul,
                  mul_add, ← hea, ← heb]; ring
              | monomial i c =>
                obtain ⟨⟨num, den⟩, hden⟩ := IsLocalization.surj (nonZeroDivisors A) c
                refine ⟨den, Polynomial.monomial i num,
                  mem_nonZeroDivisors_iff_ne_zero.mp den.2, ?_⟩
                rw [map_monomial, ← C_mul_X_pow_eq_monomial,
                  ← C_mul_X_pow_eq_monomial, ← mul_assoc, ← map_mul,
                  mul_comm _ c, hden]
            obtain ⟨dr, R, hdr, her⟩ := hcl; have heq : Polynomial.C dr * Q = P * R := by
              apply Polynomial.map_injective (algebraMap A K) hinj
              simp only [Polynomial.map_mul, Polynomial.map_C, ← her]
              rw [hr]; ring
            have hmul0 : embA dr * polyHom η Q = 0 := by
              have := congr_arg (polyHom η) heq; rw [map_mul, map_mul, hPker, zero_mul] at this
              rw [show polyHom η (Polynomial.C dr) = embA dr from Polynomial.eval₂_C _ _] at this
              exact this
            have hdr_ne : embA dr ≠ 0 := fun hz => hdr (hembA_inj (by rwa [map_zero]))
            exact hQk ((mul_eq_zero.mp hmul0).resolve_left hdr_ne)
          have hP'nk : polyHom η (Polynomial.derivative P) ≠ 0 := by
            intro hk; have hlt : (Polynomial.derivative P).natDegree < m := by
              have hd0 : P.natDegree ≠ 0 := by omega
              exact (Polynomial.natDegree_derivative_lt hd0).trans_le (by omega)
            exact not_le_of_gt hlt (hPmin _ hderiv hk)
          obtain ⟨Δ₁, U₁, V₁, hΔ₁, hbez₁⟩ :=
            poly_cleared_bezout P (Polynomial.derivative P) (hcop_of_not_ker _ hP'nk)
          let Φ : MvPoly (Fin (d + 1)) K2 →ₐ[K2] MvPoly (Fin n) K2 := aeval (snoc θK η)
          obtain ⟨H, hΦH, hdense⟩ := chevalley_dense_open Φ
          let toPA : MvPoly (Fin (d + 1)) K2 →+* A[X] := eval₂Hom (Polynomial.C.comp C)
              (snoc (fun r => Polynomial.C (X r)) Polynomial.X)
          have hcomp : ∀ Q, polyHom η (toPA Q) = Φ Q := by
            intro Q
            induction Q using MvPolynomial.induction_on with
            | C c =>
              have hL : polyHom η (toPA (C c)) = C c := by
                simp only [toPA, MvPolynomial.eval₂Hom_C, RingHom.coe_comp, Function.comp_apply,
                  polyHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
                  AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
                exact embA.commutes c
              exact hL.trans (Φ.commutes c).symm
            | add a b ha hb => simp [map_add, ha, hb]
            | mul_X a i ha =>
              simp only [map_mul, ha, toPA, Φ, MvPolynomial.eval₂Hom_X', aeval_X]
              refine lastCases ?_ (fun r => ?_) i
              · simp [polyHom]
              · congr 1
                simp only [snoc_castSucc, polyHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
                exact aeval_X θK r
          have htoPA_ev : ∀ Q (x : Fin d → K2) (y : K2), ((toPA Q).map (eval x)).eval y =
                eval (snoc x y) Q := by
            intro Q x y
            induction Q using MvPolynomial.induction_on with
            | C c =>
              simp only [toPA, MvPolynomial.eval₂Hom_C, RingHom.coe_comp, Function.comp_apply,
                Polynomial.map_C, Polynomial.eval_C]; rw [eval_C, eval_C]
            | add a b ha hb => simp [map_add, Polynomial.map_add, ha, hb]
            | mul_X a i ha =>
              simp only [map_mul, Polynomial.map_mul, eval_mul, ha, toPA, MvPolynomial.eval₂Hom_X']
              refine lastCases ?_ (fun r => ?_) i <;>
                simp [snoc_castSucc (α := fun _ => K2)]
          obtain ⟨Δ₂, U₂, V₂, hΔ₂, hbez₂⟩ :=
            poly_cleared_bezout P (toPA H) (hcop_of_not_ker _ (by rwa [hcomp]))
          let prodA : A := P.leadingCoeff * Δ₁ * Δ₂
          have hprod_ne : prodA ≠ 0 :=
            mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr hPne) hΔ₁) hΔ₂
          obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Fin d → K2, eval x₀ prodA ≠ 0 := by
            by_contra hall
            exact hprod_ne (mvPoly_k2_eq_zero prodA fun x => by by_contra hx; exact hall ⟨x, hx⟩)
          simp only [prodA, map_mul] at hx₀
          have ha0 : eval x₀ P.leadingCoeff ≠ 0 := fun hz => hx₀ (by simp [hz])
          have hd1 : eval x₀ Δ₁ ≠ 0 := fun hz => hx₀ (by simp [hz])
          have hd2 : eval x₀ Δ₂ ≠ 0 := fun hz => hx₀ (by simp [hz])
          let p : K2[X] := P.map (eval x₀); have hpdeg : p.natDegree = m := by
            rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ ha0, hPdeg]
          have hpne : p ≠ 0 := fun hz => by rw [hz, Polynomial.natDegree_zero] at hpdeg; omega
          have hpd : 0 < p.degree := by
            rw [degree_eq_natDegree hpne, hpdeg]; exact_mod_cast (by omega : 0 < m)
          obtain ⟨y₁, hy₁⟩ := IsAlgClosed.exists_root p hpd.ne'
          obtain ⟨q, hpq⟩ := dvd_iff_isRoot.mpr hy₁
          have hqne : q ≠ 0 := fun hz => hpne (by simp [hpq, hz])
          have hqdeg : q.natDegree = m - 1 := by
            have := congr_arg natDegree hpq
            rw [hpdeg, natDegree_mul (X_sub_C_ne_zero y₁) hqne, natDegree_X_sub_C] at this; omega
          have hqd : 0 < q.degree := by
            rw [degree_eq_natDegree hqne, hqdeg]
            exact_mod_cast (by omega : 0 < m - 1)
          obtain ⟨y₂, hy₂⟩ := IsAlgClosed.exists_root q hqd.ne'
          have hy₂p : p.eval y₂ = 0 := by rw [hpq, eval_mul, show q.eval y₂ = 0 from hy₂, mul_zero]
          have hy12 : y₁ ≠ y₂ := by
            rintro rfl
            have hp'y : (Polynomial.derivative p).eval y₁ = 0 := by
              rw [hpq, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul,
                eval_add, eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
                Polynomial.eval_C, sub_self, zero_mul, add_zero]
              exact hy₂
            have hb1 := congr_arg (fun F => (F.map (eval x₀)).eval y₁) hbez₁
            simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
              ← Polynomial.derivative_map, eval_add, eval_mul,
              Polynomial.eval_C] at hb1
            change _ * p.eval y₁ + _ * (Polynomial.derivative p).eval y₁ = _ at hb1
            have hy₁' : p.eval y₁ = 0 := hy₁
            rw [hy₁', hp'y, mul_zero, mul_zero, add_zero] at hb1; exact hd1 hb1.symm
          have hlift : ∀ y : K2, p.eval y = 0 →
              ∃ w : Fin n → K2, evalTuple θ w = x₀ ∧ eval w η = y := by
            intro y hpy; have hker_van : ∀ Q, Φ Q = 0 → eval (snoc x₀ y) Q = 0 := by
              intro Q hQ; rw [← htoPA_ev]
              obtain ⟨k, U, R, hpdiv, hR⟩ := poly_pseudo_div P hPne _ (toPA Q) le_rfl
              have hRk : polyHom η R = 0 := by
                have := congr_arg (polyHom η) hpdiv
                simp only [map_mul, map_add, hcomp, hQ, hPker, mul_zero, zero_add] at this
                exact this.symm
              have hR0 : R = 0 := by
                rcases hR with h0 | hlt
                · exact h0
                · by_contra hne
                  have := hPmin R hne hRk; omega
              rw [hR0, add_zero] at hpdiv
              have hev := congr_arg (fun F => (F.map (eval x₀)).eval y) hpdiv
              rw [Polynomial.map_mul, Polynomial.map_C, map_pow, Polynomial.map_mul,
                eval_mul, Polynomial.eval_C, eval_mul] at hev
              have hp0 : ((P.map (eval x₀)).eval y) = 0 := hpy; rw [hp0, mul_zero] at hev
              exact (mul_eq_zero.mp hev).resolve_left (pow_ne_zero k ha0)
            have hHne : eval (snoc x₀ y) H ≠ 0 := by
              rw [← htoPA_ev]
              intro hz; have hb2 := congr_arg (fun F => (F.map (eval x₀)).eval y) hbez₂
              simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
                eval_add, eval_mul, Polynomial.eval_C] at hb2
              change _ * p.eval y + _ * ((toPA H).map (eval x₀)).eval y = _ at hb2
              rw [hpy, hz, mul_zero, mul_zero, add_zero] at hb2; exact hd2 hb2.symm
            obtain ⟨w, hw⟩ := hdense (snoc x₀ y) hker_van hHne
            refine ⟨w, funext fun r => ?_, by simpa [Φ] using hw (last d)⟩
            have hwr := hw r.castSucc; simp only [Φ, aeval_X, snoc_castSucc, θK, eval_map] at hwr
            exact hwr
          obtain ⟨w₁, hw₁x, hw₁y⟩ := hlift y₁ hy₁; obtain ⟨w₂, hw₂x, hw₂y⟩ := hlift y₂ hy₂p
          exact hy12 ((hw₁y.symm.trans (hηu w₁ w₂ (hw₁x.trans hw₂x.symm))).trans hw₂y)
        have hP1 : P = Polynomial.C (P.coeff 1) * Polynomial.X + Polynomial.C (P.coeff 0) := by
          ext i
          rcases i with _ | _ | i
          · simp
          · simp
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
        have ha_ne : P.coeff 1 ≠ 0 := by
          have h1 : P.natDegree = 1 := hPdeg.trans hm1
          rw [← h1]; exact leadingCoeff_ne_zero.mpr hPne
        have hlin : embA (P.coeff 1) * η = embA (P.coeff 0) := by
          have hk := hPker; rw [hP1] at hk
          simp only [polyHom, map_add, map_mul, Polynomial.coe_eval₂RingHom,
            Polynomial.eval₂_C, Polynomial.eval₂_X] at hk
          have : CharP (MvPoly (Fin n) K2) 2 := charP_of_injective_algebraMap (C_injective _ K2) 2
          exact CharTwo.add_eq_zero.mp hk
        have hdiv : ∀ k : ℕ, ∀ a b : A, a ≠ 0 → a.totalDegree ≤ k →
            embA a * η = embA b → ∃ g : A, η = embA g := by
          intro k
          induction k using Nat.strong_induction_on with
          | h k ihk =>
            intro a b hane hadeg hab
            by_cases hu : IsUnit a
            · obtain ⟨u, rfl⟩ := hu; refine ⟨↑(u⁻¹) * b, ?_⟩
              rw [map_mul, ← hab, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
            · obtain ⟨π, hπirr, hπdvd⟩ := WfDvdMonoid.exists_irreducible_factor hu hane
              obtain ⟨a₁, rfl⟩ := hπdvd
              have hπprime : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπirr
              have : (Ideal.span ({π} : Set A)).IsPrime :=
                (span_singleton_prime hπprime.ne_zero).mpr hπprime
              have hbmem : b ∈ vanishingIdeal K2 (zeroLocus K2 (Ideal.span ({π} : Set A))) := by
                rw [mem_vanishingIdeal_iff]
                intro x hx
                have hπx : eval x π = 0 := hx π (subset_span (Set.mem_singleton π))
                obtain ⟨w, rfl⟩ := hθsurj x; change eval (evalTuple θ w) b = 0
                rw [← hembA_ev b w, ← hab, map_mul, map_mul, map_mul, hembA_ev π w, hπx,
                  zero_mul, zero_mul]
              rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus, mem_span_singleton] at hbmem
              obtain ⟨b₁, rfl⟩ := hbmem
              have hπne : embA π ≠ 0 := fun hz => hπprime.ne_zero (hembA_inj (by rwa [map_zero]))
              have ha₁ne : a₁ ≠ 0 := fun hz => hane (by simp [hz])
              have hab₁ : embA a₁ * η = embA b₁ := mul_left_cancel₀ hπne (by
                calc embA π * (embA a₁ * η) = embA (π * a₁) * η := by rw [map_mul, mul_assoc]
                  _ = embA (π * b₁) := hab
                  _ = embA π * embA b₁ := map_mul embA π b₁)
              have hπtd : 0 < π.totalDegree := by
                by_contra h0; have htd0 : π.totalDegree = 0 := by omega
                rw [totalDegree_eq_zero_iff_eq_C.mp htd0] at hπirr
                have hcne : coeff 0 π ≠ 0 := fun hz => hπirr.ne_zero (by simp [hz])
                exact hπirr.not_isUnit (IsUnit.map C (Ne.isUnit hcne))
              have hmul_td : (π * a₁).totalDegree = π.totalDegree + a₁.totalDegree := by
                exact totalDegree_mul_zmod2 hπirr.ne_zero ha₁ne
              exact ihk a₁.totalDegree (by omega) a₁ b₁ ha₁ne le_rfl hab₁
        obtain ⟨g, hg⟩ := hdiv _ (P.coeff 1) (P.coeff 0) ha_ne le_rfl hlin
        exact ⟨0, g, by simpa using hg⟩
  let ζK : MvPoly (Fin n) K2 := MvPolynomial.map ι ζ
  have hζKu : ∀ w₁ w₂, evalTuple θ w₁ = evalTuple θ w₂ → eval w₁ ζK = eval w₂ ζK := by
    intro w₁ w₂ hw; simpa [ζK, eval_map] using huniq w₁ w₂ hw
  obtain ⟨P₀, hP₀ne, hP₀k⟩ := hker_nonempty ζK hζKu
  obtain ⟨s, g, hsg⟩ := hmain P₀.natDegree ζK hζKu ⟨P₀, hP₀ne, hP₀k, le_rfl⟩
  have hgev : ∀ w : Fin n → K2, (eval₂ ι w ζ) ^ (2 ^ s) = eval (evalTuple θ w) g := by
    intro w; have := congr_arg (eval w) hsg; simpa [ζK, eval_map, hembA_ev] using this
  have hgfrob : ∀ x : Fin d → K2, eval (fun r => (x r) ^ 2) g = (eval x g) ^ 2 := by
    intro x; obtain ⟨w, rfl⟩ := hθsurj x
    have hθsq : (fun r => (evalTuple θ w r) ^ 2) = evalTuple θ (fun i => (w i) ^ 2) := by
      ext r; exact (eval₂_frob (θ r) w).symm
    rw [hθsq, ← hgev, ← hgev, eval₂_frob, ← pow_mul, ← pow_mul, mul_comm 2 (2 ^ s)]
  obtain ⟨g₀, rfl⟩ := mvPoly_k2_mem_zmod2 g hgfrob; refine ⟨s, g₀, fun w => ?_⟩
  simpa [eval_map] using hgev w

/-- Fiber reduction along a `StrictTower d`: given a central `G_a`-extension `(θ, ζ)` satisfying an
additive polynomial equation `evalAdd f (ζ w) = g(θ w)` (`f ≠ 0`) with full kernel fibers over `0`,
constructs a new `StrictTower d` and surjective polynomial group hom `θ'` with exact `ZMod 2`
polynomial recovery of both `θ` and `ζ`. -/
private lemma tower_fiber_reduction {n : ℕ} (mulK : (Fin n → K2) → (Fin n → K2) → (Fin n → K2))
    (invK : (Fin n → K2) → (Fin n → K2))
    (hassoc : ∀ a b c, mulK (mulK a b) c = mulK a (mulK b c))
    (hzL : ∀ a, mulK 0 a = a) (hzR : ∀ a, mulK a 0 = a)
    (hinvR : ∀ a, mulK a (invK a) = 0) :
    ∀ d : ℕ, ∀ (T : StrictTower d)
      (θ : Fin d → MvPoly (Fin n) F2)
      (ζ : MvPoly (Fin n) F2)
      (ψ : MvPoly (Fin d ⊕ Fin d) F2)
      (f : F2[X])
      (g : MvPoly (Fin d) F2),
      (∀ r, eval 0 (θ r) = 0) →
      (∀ a b, evalTuple θ (mulK a b) = towerMul T.psi (evalTuple θ a) (evalTuple θ b)) →
      Surjective (evalTuple θ) →
      eval 0 ζ = 0 →
      (∀ y, eval₂ ι (elim 0 y) ψ = 0) →
      (∀ x, eval₂ ι (elim x 0) ψ = 0) →
      (∀ a b, eval₂ ι (mulK a b) ζ = eval₂ ι a ζ + eval₂ ι b ζ +
          eval₂ ι (elim (evalTuple θ a) (evalTuple θ b)) ψ) →
      f ≠ 0 →
      eval 0 g = 0 →
      (∀ w, evalAdd f (eval₂ ι w ζ) = eval₂ ι (evalTuple θ w) g) →
      (∀ e : K2, evalAdd f e = 0 → ∃ w, evalTuple θ w = 0 ∧ eval₂ ι w ζ = e) →
      ∃ (T' : StrictTower d)
        (θ' : Fin d → MvPoly (Fin n) F2)
        (Rx : Fin d → MvPoly (Fin d) F2)
        (Rz : MvPoly (Fin d) F2),
        (∀ r, eval 0 (θ' r) = 0) ∧
        (∀ a b, evalTuple θ' (mulK a b) = towerMul T'.psi (evalTuple θ' a) (evalTuple θ' b)) ∧
        Surjective (evalTuple θ') ∧
        (∀ w, evalTuple θ w = evalTuple Rx (evalTuple θ' w)) ∧
        (∀ w, eval₂ ι w ζ = eval₂ ι (evalTuple θ' w) Rz) ∧
        (∀ w, evalTuple θ w = 0 → eval₂ ι w ζ = 0 → evalTuple θ' w = 0)
  | 0, T, θ, ζ, _, f, g, hθ0, hθmul, hθsurj, hζ0, _, _, _, hf, hg0, hfg, _ => by
    have hg_zero : g = 0 := by
      apply mvPoly_zmod2_eq_zero_of_eval₂
      intro x; have hx0 : x = 0 := funext fun i => elim0 i
      rw [hx0]; exact eval₂_zero_of_eval_zero hg0
    have hcomp0 : compAdd f ζ = 0 := mvPoly_zmod2_eq_zero_of_eval₂ fun w => by
      rw [eval₂_compAdd, hfg w, hg_zero, eval₂_zero]
    have hζ_zero : ζ = 0 := compAdd_eq_zero hf hζ0 hcomp0
    refine ⟨T, θ, elim0, 0, hθ0, hθmul, hθsurj, fun _ => funext fun i => elim0 i,
      fun w => by simp [hζ_zero],
      fun _ _ _ => funext fun i => elim0 i⟩
  | d + 1, T, θ, ζ, ψ, f, g, hθ0, hθmul, hθsurj, hζ0, hψL, hψR, hζmul, hf, hg0, hfg, hker => by
    have hlift_all : ∀ (x : Fin (d + 1) → K2) (z : K2), evalAdd f z = eval₂ ι x g →
        ∃ w, evalTuple θ w = x ∧ eval₂ ι w ζ = z := by
      intro x z hxz; obtain ⟨w₀, hw₀⟩ := hθsurj x; have he : evalAdd f (z + eval₂ ι w₀ ζ) = 0 := by
        rw [evalAdd_add_right, hxz, hfg w₀, hw₀, k2_add_self]
      obtain ⟨w₁, hw₁θ, hw₁ζ⟩ := hker _ he; refine ⟨mulK w₀ w₁, ?_, ?_⟩
      · rw [hθmul, hw₀, hw₁θ, T.zero_right]
      · rw [hζmul, hw₀, hw₁θ, hψR, add_zero, hw₁ζ, add_comm z, ← add_assoc, k2_add_self, zero_add]
    have hgcob : ∀ x y : Fin (d + 1) → K2, eval₂ ι (towerMul T.psi x y) g +
          eval₂ ι x g + eval₂ ι y g =
        evalAdd f (eval₂ ι (elim x y) ψ) := by
      intro x y; obtain ⟨a, rfl⟩ := hθsurj x; obtain ⟨b, rfl⟩ := hθsurj y
      rw [← hθmul, ← hfg, ← hfg, ← hfg, hζmul, evalAdd_add_right, evalAdd_add_right]
      set u := evalAdd f (eval₂ ι a ζ); set v := evalAdd f (eval₂ ι b ζ)
      set c := evalAdd f (eval₂ ι (elim (evalTuple θ a) (evalTuple θ b)) ψ)
      calc u + v + c + u + v = (u + u) + (v + v) + c := by abel
        _ = c := by rw [k2_add_self, k2_add_self, zero_add, zero_add]
    -- Step 1: Restrict to the top central subgroup `(0, t)` and apply `addPoly_of_coboundary_comp`.
    let g₁ : F2[X] := aeval (snoc (0 : Fin d → F2[X]) Polynomial.X) g
    have hg₁_ev : ∀ t : K2, Polynomial.eval₂ ι t g₁ = eval₂ ι (snoc 0 t) g := by
      intro t; rw [poly_eval₂_iota_aeval]; congr 1; ext i
      refine lastCases (by simp) (fun r => by simp) i
    have hg₁0 : g₁.eval 0 = 0 := by
      have : Fact (Nat.Prime 2) := ⟨prime_two⟩
      apply ι.injective
      have hsn0 : (snoc (0 : Fin d → K2) (0 : K2) : Fin (d + 1) → K2) = 0 := by
        ext i; refine lastCases (by simp) (fun r => by simp) i
      have h1 := hg₁_ev 0; rw [hsn0, eval₂_zero_of_eval_zero hg0] at h1
      have h2 : Polynomial.eval₂ ι 0 g₁ = ι (g₁.eval 0) := by
        rw [← Polynomial.eval_map, Polynomial.eval_zero_map]
      rw [map_zero, ← h1, h2]
    let ψ₁ : MvPoly (Fin 2) F2 := aeval (elim (snoc (0 : Fin d → MvPoly (Fin 2) F2) (X 0))
        (snoc (0 : Fin d → MvPoly (Fin 2) F2) (X 1))) ψ
    have hψ₁_ev : ∀ s t : K2, eval₂ ι ![s, t] ψ₁ = eval₂ ι (elim (snoc 0 s) (snoc 0 t)) ψ := by
      intro s t; rw [eval₂_iota_aeval]; congr 1; ext u
      cases u with
      | inl i => refine lastCases (by simp) (fun r => by simp) i
      | inr i => refine lastCases (by simp) (fun r => by simp) i
    have hψ₁0 : eval 0 ψ₁ = 0 := eval_zero_of_eval₂_zero (by
      have h00 : (![0, 0] : Fin 2 → K2) = 0 := by ext i; fin_cases i <;> rfl
      have hsn0 : (snoc (0 : Fin d → K2) (0 : K2) : Fin (d + 1) → K2) = 0 := by
        ext i; refine lastCases (by simp) (fun r => by simp) i
      rw [← h00, hψ₁_ev, hsn0, hψL])
    have hcob₁ : gaCob g₁ = compAdd f ψ₁ := mvPoly_zmod2_eq_of_eval₂ fun x => by
      have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
      rw [hx, eval₂_gaCob, eval₂_compAdd, hψ₁_ev, hg₁_ev, hg₁_ev, hg₁_ev]
      have hmul0 : towerMul T.psi (snoc 0 (x 0)) (snoc 0 (x 1)) = snoc 0 (x 0 + x 1) := by
        rw [towerMul_snoc, T.init.zero_left]; have hz := T.psi_zero_left (last d) 0
        change eval₂ ι (elim 0 0) _ = 0 at hz; rw [hz, add_zero]
      rw [← hmul0]; exact hgcob _ _
    obtain ⟨u, h, hu0, huh⟩ := addPoly_of_coboundary_comp hf g₁.natDegree g₁ ψ₁ le_rfl hg₁0
      hψ₁0 hcob₁
    -- Helper: polynomial tuple of `T.psi` for composing `ZMod 2`-polynomials with `towerMul`.
    let mulPoly : Fin (d + 1) → MvPoly (Fin (d + 1) ⊕ Fin (d + 1)) F2 := fun r =>
      X (inl r) + X (inr r) + rename (fun s : Fin r.1 ⊕ Fin r.1 => match s with
            | inl i => inl ⟨i.1, i.2.trans r.2⟩
            | inr i => inr ⟨i.1, i.2.trans r.2⟩) (T.psi r)
    have hmulPoly_ev : ∀ (q : MvPoly (Fin (d + 1)) F2) (x y : Fin (d + 1) → K2),
        eval₂ ι (elim x y) (aeval mulPoly q) = eval₂ ι (towerMul T.psi x y) q := by
      intro q x y
      induction q using MvPolynomial.induction_on with
      | C c => simp
      | add a b ha hb => simp [-MvPolynomial.aeval_eq_bind₁, map_add, eval₂_add, ha, hb]
      | mul_X a r ha =>
        simp only [map_mul, eval₂_mul, ha, aeval_X, eval₂_X,
          mulPoly, eval₂_add, eval₂_rename, towerMul]
        congr 3; ext s; cases s <;> rfl
    -- Shear 1: `ζ₁ = ζ + u(θ_d)`.
    let uLast : MvPoly (Fin (d + 1)) F2 := Polynomial.aeval (X (last d)) u
    have huLast_ev : ∀ x : Fin (d + 1) → K2,
        eval₂ ι x uLast = Polynomial.eval₂ ι (x (last d)) u := by
      intro x; exact (eval₂_iota_poly_aeval _ u x).trans (by rw [eval₂_X])
    have hu_ev0 : Polynomial.eval₂ ι 0 u = 0 := by
      rw [eval₂_at_zero, coeff_zero_eq_eval_zero, hu0, map_zero]
    let ζ₁ : MvPoly (Fin n) F2 := Polynomial.aeval (θ (last d)) u + ζ
    let g_s1 : MvPoly (Fin (d + 1)) F2 := g + compAdd f uLast
    let ψ_s1 : MvPoly (Fin (d + 1) ⊕ Fin (d + 1)) F2 := ψ + aeval mulPoly uLast +
        rename inl uLast + rename inr uLast
    have hζ₁_ev : ∀ w, eval₂ ι w ζ₁ =
        eval₂ ι w ζ + Polynomial.eval₂ ι (evalTuple θ w (last d)) u := by
      intro w
      have h1 : eval₂ ι w (Polynomial.aeval (θ (last d)) u) =
          Polynomial.eval₂ ι (evalTuple θ w (last d)) u := by
        rw [Polynomial.aeval_def, eval₂_eq_sum, eval₂_eq_sum]
        simp [sum_def, eval₂_sum, eval₂_mul, eval₂_pow, eval₂_C, evalTuple]
      simp [ζ₁, eval₂_add, h1, add_comm]
    have hψ_s1_ev : ∀ x y, eval₂ ι (elim x y) ψ_s1 = eval₂ ι (elim x y) ψ +
          Polynomial.eval₂ ι (towerMul T.psi x y (last d)) u +
          Polynomial.eval₂ ι (x (last d)) u +
          Polynomial.eval₂ ι (y (last d)) u := by
      intro x y; simp [-MvPolynomial.aeval_eq_bind₁, ψ_s1, eval₂_add, hmulPoly_ev, eval₂_rename, huLast_ev]
    have hζ₁_mul : ∀ a b, eval₂ ι (mulK a b) ζ₁ = eval₂ ι a ζ₁ + eval₂ ι b ζ₁ +
          eval₂ ι (elim (evalTuple θ a) (evalTuple θ b)) ψ_s1 := by
      intro a b; simp only [hζ₁_ev, hζmul, hψ_s1_ev, hθmul]
      set U1 := Polynomial.eval₂ ι (evalTuple θ a (last d)) u
      set U2 := Polynomial.eval₂ ι (evalTuple θ b (last d)) u; symm
      calc (eval₂ ι a ζ + U1) + (eval₂ ι b ζ + U2) +
            (eval₂ ι (elim (evalTuple θ a) (evalTuple θ b)) ψ +
              Polynomial.eval₂ ι (towerMul T.psi (evalTuple θ a) (evalTuple θ b)
                (last d)) u + U1 + U2)
          = eval₂ ι a ζ + eval₂ ι b ζ + eval₂ ι (elim (evalTuple θ a) (evalTuple θ b)) ψ +
              Polynomial.eval₂ ι (towerMul T.psi (evalTuple θ a) (evalTuple θ b)
                (last d)) u + (U1 + U1) + (U2 + U2) := by abel
        _ = _ := by rw [k2_add_self, k2_add_self, add_zero, add_zero]
    have hgs1_top : ∀ t : K2, eval₂ ι (snoc 0 t) g_s1 = evalAdd h t := by
      intro t; simp only [g_s1, eval₂_add, eval₂_compAdd, huLast_ev, snoc_last, ← hg₁_ev]
      have := congr_arg (Polynomial.eval₂ ι t) huh
      simpa [Polynomial.eval₂_add, eval₂_comp, evalAdd] using this
    -- Shear 2: `α(x̄, t) = ψ_s1((x̄, 0), (0, t))`, `ζ₂ = ζ₁ + α(θ)`.
    let αPoly : MvPoly (Fin (d + 1)) F2 := aeval (elim (snoc (fun r : Fin d => X r.castSucc) 0)
        (snoc 0 (X (last d)))) ψ_s1
    have hα_ev : ∀ x : Fin (d + 1) → K2, eval₂ ι x αPoly = eval₂ ι
          (elim (snoc (init x) 0) (snoc 0 (x (last d)))) ψ_s1 := by
      intro x; rw [eval₂_iota_aeval]; congr 1; ext s
      cases s with
      | inl i => refine lastCases (by simp) (fun r => by simp [init]) i
      | inr i => refine lastCases (by simp) (fun r => by simp) i
    have hψs1_L : ∀ y, eval₂ ι (elim 0 y) ψ_s1 = 0 := by
      intro y
      rw [hψ_s1_ev, hψL, T.zero_left, Pi.zero_apply, hu_ev0, zero_add, add_zero, k2_add_self]
    have hψs1_R : ∀ x, eval₂ ι (elim x 0) ψ_s1 = 0 := by
      intro x
      rw [hψ_s1_ev, hψR, T.zero_right, Pi.zero_apply, hu_ev0, zero_add, add_zero, k2_add_self]
    have hα0 : eval₂ ι 0 αPoly = 0 := by
      have hsn0 : (snoc (0 : Fin d → K2) (0 : K2) : Fin (d + 1) → K2) = 0 := by
        ext i; refine lastCases (by simp) (fun r => by simp) i
      have hi0 : init (0 : Fin (d + 1) → K2) = 0 := rfl
      rw [hα_ev, hi0, Pi.zero_apply, hsn0, hψs1_L]
    let g₀ : MvPoly (Fin d) F2 := aeval (snoc X 0) g_s1
    have hg₀_ev : ∀ xbar : Fin d → K2, eval₂ ι xbar g₀ = eval₂ ι (snoc xbar 0) g_s1 := by
      intro xbar; rw [eval₂_iota_aeval]; congr 1; ext i
      refine lastCases (by simp) (fun r => by simp) i
    have hg₀0 : eval 0 g₀ = 0 := eval_zero_of_eval₂_zero (by
      have hsn0 : (snoc (0 : Fin d → K2) (0 : K2) : Fin (d + 1) → K2) = 0 := by
        ext i; refine lastCases (by simp) (fun r => by simp) i
      rw [hg₀_ev, hsn0]
      rw [show g_s1 = g + compAdd f uLast from rfl, eval₂_add,
        eval₂_zero_of_eval_zero hg0, eval₂_compAdd, huLast_ev, Pi.zero_apply, hu_ev0,
        evalAdd_zero_right, add_zero])
    let ζ₂ : MvPoly (Fin n) F2 := ζ₁ + aeval θ αPoly
    have hαθ_ev : ∀ w, eval₂ ι w (aeval θ αPoly) = eval₂ ι (evalTuple θ w) αPoly := by
      intro w; exact eval₂_iota_aeval θ αPoly w
    have hζ₂_ev : ∀ w, eval₂ ι w ζ₂ = eval₂ ι w ζ₁ + eval₂ ι (evalTuple θ w) αPoly := by
      intro w; simp [-MvPolynomial.aeval_eq_bind₁, ζ₂, eval₂_add, hαθ_ev]
    let ψ₂ : MvPoly (Fin (d + 1) ⊕ Fin (d + 1)) F2 := ψ_s1 + aeval mulPoly αPoly +
        rename inl αPoly + rename inr αPoly
    have hζ₂_mul : ∀ a b, eval₂ ι (mulK a b) ζ₂ = eval₂ ι a ζ₂ + eval₂ ι b ζ₂ +
          eval₂ ι (elim (evalTuple θ a) (evalTuple θ b)) ψ₂ := by
      intro a b
      have hinl : eval₂ ι (elim (evalTuple θ a) (evalTuple θ b))
          (rename inl αPoly) = eval₂ ι (evalTuple θ a) αPoly :=
        eval₂_rename _ _ _ _
      have hinr : eval₂ ι (elim (evalTuple θ a) (evalTuple θ b))
          (rename inr αPoly) = eval₂ ι (evalTuple θ b) αPoly :=
        eval₂_rename _ _ _ _
      simp only [ψ₂, hζ₂_ev, eval₂_add, hmulPoly_ev, hθmul, hinl, hinr]
      set Z1 := eval₂ ι a ζ₁; set Z2 := eval₂ ι b ζ₁
      set P12 := eval₂ ι (elim (evalTuple θ a) (evalTuple θ b)) ψ_s1
      set A12 := eval₂ ι (towerMul T.psi (evalTuple θ a) (evalTuple θ b)) αPoly
      set A1 := eval₂ ι (evalTuple θ a) αPoly; set A2 := eval₂ ι (evalTuple θ b) αPoly; symm
      calc (Z1 + A1) + (Z2 + A2) + (P12 + A12 + A1 + A2)
          = (Z1 + Z2 + P12 + A12) + (A1 + A1) + (A2 + A2) := by abel
        _ = Z1 + Z2 + P12 + A12 := by rw [k2_add_self, k2_add_self, add_zero, add_zero]
        _ = eval₂ ι (mulK a b) ζ₁ + A12 := congr_arg (· + A12) (hζ₁_mul a b).symm
    have hψ₂_L : ∀ y, eval₂ ι (elim 0 y) ψ₂ = 0 := by
      intro y
      simp [-MvPolynomial.aeval_eq_bind₁, ψ₂, eval₂_add, hψs1_L, hmulPoly_ev, eval₂_rename, T.zero_left, hα0, k2_add_self]
    have hψ₂_R : ∀ x, eval₂ ι (elim x 0) ψ₂ = 0 := by
      intro x
      simp [-MvPolynomial.aeval_eq_bind₁, ψ₂, eval₂_add, hψs1_R, hmulPoly_ev, eval₂_rename, T.zero_right, hα0, k2_add_self]
    have hfg₂ : ∀ w, evalAdd f (eval₂ ι w ζ₂) = eval₂ ι (init (evalTuple θ w)) g₀ +
          evalAdd h (evalTuple θ w (last d)) := by
      intro w; set x := evalTuple θ w
      have hdecomp : towerMul T.psi (snoc (init x) 0) (snoc 0 (x (last d))) = x := by
        have hz := T.psi_zero_right (last d) (init x); change eval₂ ι (elim (init x) 0) _ = 0 at hz
        rw [towerMul_snoc, T.init.zero_right, hz, zero_add, add_zero, Fin.snoc_init_self]
      have hgs1_cob : eval₂ ι x g_s1 = eval₂ ι (snoc (init x) 0) g_s1 +
          eval₂ ι (snoc 0 (x (last d))) g_s1 +
          evalAdd f (eval₂ ι x αPoly) := by
        have hc := hgcob (snoc (init x) 0) (snoc 0 (x (last d)))
        rw [hdecomp] at hc; rw [hα_ev, hψ_s1_ev, hdecomp]
        simp only [g_s1, eval₂_add, eval₂_compAdd, huLast_ev, snoc_last, evalAdd_add_right]
        have hu0' : evalAdd f (Polynomial.eval₂ ι 0 u) = 0 := by rw [hu_ev0, evalAdd_zero_right]
        rw [hu0', add_zero]; set A1 := eval₂ ι x g; set A2 := eval₂ ι (snoc (init x) 0) g
        set A3 := eval₂ ι (snoc 0 (x (last d))) g
        set B1 := evalAdd f (Polynomial.eval₂ ι (x (last d)) u)
        set B2 := evalAdd f (eval₂ ι (elim (snoc (init x) 0) (snoc 0 (x (last d)))) ψ)
        have hA : A1 = A2 + A3 + B2 := by
          calc A1 = (A1 + A2 + A3) + A2 + A3 := by
                calc A1 = A1 + (A2 + A2) + (A3 + A3) := by
                      rw [k2_add_self, k2_add_self, add_zero, add_zero]
                  _ = _ := by abel
            _ = B2 + A2 + A3 := by rw [hc]
            _ = A2 + A3 + B2 := by abel
        rw [hA]
        calc A2 + A3 + B2 + B1 = A2 + (A3 + B1) + (B2 + (B1 + B1)) := by
              rw [k2_add_self, add_zero]; abel
          _ = _ := by abel
      rw [hζ₂_ev, evalAdd_add_right, hζ₁_ev, evalAdd_add_right, hfg w, hg₀_ev, ← hgs1_top]
      have hgs1_x : eval₂ ι x g_s1 = eval₂ ι x g +
          evalAdd f (Polynomial.eval₂ ι (x (last d)) u) := by
        simp [g_s1, eval₂_add, eval₂_compAdd, huLast_ev]
      rw [← hgs1_x, hgs1_cob]; have hc := k2_add_self (evalAdd f (eval₂ ι x αPoly))
      linear_combination hc
    -- Restrict `ψ₂` to the bottom `d` coordinates and prove independence of the top coordinate.
    let ψ₂bar : MvPoly (Fin d ⊕ Fin d) F2 := aeval (elim (snoc (fun r => X (inl r)) 0)
        (snoc (fun r => X (inr r)) 0)) ψ₂
    have hψ₂bar_ev : ∀ xbar ybar : Fin d → K2, eval₂ ι (elim xbar ybar) ψ₂bar =
          eval₂ ι (elim (snoc xbar 0) (snoc ybar 0)) ψ₂ := by
      intro xbar ybar; rw [eval₂_iota_aeval]; congr 1; ext s
      cases s with
      | inl i => refine lastCases (by simp) (fun r => by simp) i
      | inr i => refine lastCases (by simp) (fun r => by simp) i
    have hψ₂_gcob : ∀ x y : Fin (d + 1) → K2, evalAdd f (eval₂ ι (elim x y) ψ₂) +
          evalAdd h (eval₂ ι (elim (init x) (init y)) (T.psi (last d))) =
        eval₂ ι (towerMul T.init.psi (init x) (init y)) g₀ + eval₂ ι (init x) g₀ +
          eval₂ ι (init y) g₀ := by
      intro x y; obtain ⟨a, rfl⟩ := hθsurj x; obtain ⟨b, rfl⟩ := hθsurj y
      have hm := hfg₂ (mulK a b)
      rw [hζ₂_mul, evalAdd_add_right, evalAdd_add_right, hfg₂ a, hfg₂ b, hθmul] at hm
      have hts := towerMul_snoc T (init (evalTuple θ a)) (init (evalTuple θ b))
        (evalTuple θ a (last d)) (evalTuple θ b (last d))
      rw [Fin.snoc_init_self, Fin.snoc_init_self] at hts
      have hinit_eq : init (towerMul T.psi (evalTuple θ a) (evalTuple θ b)) =
          towerMul T.init.psi (init (evalTuple θ a)) (init (evalTuple θ b)) := by
        rw [hts, Fin.init_snoc]
      have hlast_eq : towerMul T.psi (evalTuple θ a) (evalTuple θ b) (last d) =
          evalTuple θ a (last d) + evalTuple θ b (last d) + eval₂ ι
              (elim (init (evalTuple θ a)) (init (evalTuple θ b)))
              (T.psi (last d)) := by
        rw [hts, snoc_last]
      rw [hinit_eq, hlast_eq, evalAdd_add_right, evalAdd_add_right] at hm
      set G1 := eval₂ ι (init (evalTuple θ a)) g₀; set G2 := eval₂ ι (init (evalTuple θ b)) g₀
      set G12 := eval₂ ι
        (towerMul T.init.psi (init (evalTuple θ a)) (init (evalTuple θ b))) g₀
      set H1 := evalAdd h (evalTuple θ a (last d)); set H2 := evalAdd h (evalTuple θ b (last d))
      set Hψ := evalAdd h (eval₂ ι
        (elim (init (evalTuple θ a)) (init (evalTuple θ b))) (T.psi (last d)))
      set Fψ := evalAdd f
        (eval₂ ι (elim (evalTuple θ a) (evalTuple θ b)) ψ₂)
      calc Fψ + Hψ = ((G1 + H1) + (G2 + H2) + Fψ) + (G1 + G2 + H1 + H2 + Hψ) := by
            calc Fψ + Hψ = Fψ + Hψ + (G1 + G1) + (G2 + G2) + (H1 + H1) + (H2 + H2) := by
                  simp only [k2_add_self, add_zero]
              _ = _ := by abel
        _ = (G12 + (H1 + H2 + Hψ)) + (G1 + G2 + H1 + H2 + Hψ) := by rw [hm]
        _ = G12 + G1 + G2 + (H1 + H1) + (H2 + H2) + (Hψ + Hψ) := by abel
        _ = G12 + G1 + G2 := by simp only [k2_add_self, add_zero]
    have hψ₂_indep : ∀ x y : Fin (d + 1) → K2, eval₂ ι (elim x y) ψ₂ =
          eval₂ ι (elim (init x) (init y)) ψ₂bar := by
      let diff : MvPoly (Fin (d + 1) ⊕ Fin (d + 1)) F2 := ψ₂ + rename
          (fun s : Fin d ⊕ Fin d => match s with
            | inl r => inl r.castSucc
            | inr r => inr r.castSucc) ψ₂bar
      have hdiff0 : eval 0 diff = 0 := eval_zero_of_eval₂_zero (by
        have hsn0 : (snoc (0 : Fin d → K2) (0 : K2) : Fin (d + 1) → K2) = 0 := by
          ext i; refine lastCases (by simp) (fun r => by simp) i
        have hfn0 : (elim (0 : Fin (d + 1) → K2) (0 : Fin (d + 1) → K2) ∘
            fun s : Fin d ⊕ Fin d => match s with
            | inl r => inl r.castSucc
            | inr r => inr r.castSucc) = elim (0 : Fin d → K2) 0 := by
          ext s; cases s <;> rfl
        have hL0 : eval₂ ι (elim (0 : Fin (d + 1) → K2) (0 : Fin (d + 1) → K2)) ψ₂ = 0 := hψ₂_L 0
        have hR0 : eval₂ ι
            (elim (0 : Fin (d + 1) → K2) (0 : Fin (d + 1) → K2)) (diff + ψ₂) = 0 := by
          have hd : diff + ψ₂ = rename (fun s : Fin d ⊕ Fin d => match s with
              | inl r => inl r.castSucc
              | inr r => inr r.castSucc) ψ₂bar := by
            simp only [diff]; rw [add_comm ψ₂, add_assoc, mvPoly_zmod2_add_self, add_zero]
          rw [hd, eval₂_rename, hfn0, hψ₂bar_ev, hsn0, hL0]
        rw [eval₂_add, hL0, add_zero] at hR0
        have h00 : elim (0 : Fin (d + 1) → K2) (0 : Fin (d + 1) → K2) = 0 := by
          ext s; cases s <;> rfl
        rwa [h00] at hR0)
      have hcomp0 : compAdd f diff = 0 := mvPoly_zmod2_eq_zero_of_eval₂ fun xy => by
        let x : Fin (d + 1) → K2 := xy ∘ inl; let y : Fin (d + 1) → K2 := xy ∘ inr
        have hxy : xy = elim x y := by ext s; cases s <;> rfl
        rw [hxy, eval₂_compAdd]; simp only [diff, eval₂_add, evalAdd_add_right, eval₂_rename]
        have hfn : (elim x y ∘ fun s : Fin d ⊕ Fin d => match s with
            | inl r => inl r.castSucc
            | inr r => inr r.castSucc) = elim (init x) (init y) := by
          ext s; cases s <;> rfl
        rw [hfn, hψ₂bar_ev]; have h1 := hψ₂_gcob x y
        have h2 := hψ₂_gcob (snoc (init x) 0) (snoc (init y) 0); simp only [Fin.init_snoc] at h2
        have heq : evalAdd f (eval₂ ι (elim x y) ψ₂) = evalAdd f (eval₂ ι
              (elim (snoc (init x) 0) (snoc (init y) 0)) ψ₂) := by
          have := h1.trans h2.symm; exact add_right_cancel this
        rw [heq, k2_add_self]
      have hdz : diff = 0 := compAdd_eq_zero hf hdiff0 hcomp0
      intro x y; have hev := congr_arg (eval₂ ι (elim x y)) hdz
      simp only [diff, eval₂_add, eval₂_rename, eval₂_zero] at hev
      have hfn : (elim x y ∘ fun s : Fin d ⊕ Fin d => match s with
          | inl r => inl r.castSucc
          | inr r => inr r.castSucc) = elim (init x) (init y) := by
        ext s; cases s <;> rfl
      rw [hfn] at hev; exact k2_eq_of_add_eq_zero hev
    -- Step 3: Unified `SL_2((ZMod 2)[X])` Bezout rotation on `(θ_d, ζ₂)`.
    classical
    let d0 : F2[X] := EuclideanDomain.gcd f h
    have hd0_ne : d0 ≠ 0 := fun hz => hf ((EuclideanDomain.gcd_eq_zero_iff.mp hz).1)
    obtain ⟨f', hf'⟩ := EuclideanDomain.gcd_dvd_left f h
    obtain ⟨h', hh'⟩ := EuclideanDomain.gcd_dvd_right f h
    let aP : F2[X] := EuclideanDomain.gcdA f h; let bP : F2[X] := EuclideanDomain.gcdB f h
    have hbez : aP * f' + bP * h' = 1 := mul_left_cancel₀ hd0_ne (by
      have hb : d0 = f * aP + h * bP := EuclideanDomain.gcd_eq_gcd_ab f h
      calc d0 * (aP * f' + bP * h') = d0 * f' * aP + d0 * h' * bP := by ring
        _ = f * aP + h * bP := by rw [← hf', ← hh']
        _ = d0 * 1 := by rw [← hb, mul_one])
    let θbar : Fin d → MvPoly (Fin n) F2 := init θ
    let θd : MvPoly (Fin n) F2 := θ (last d)
    let ξ : MvPoly (Fin n) F2 := compAdd aP θd + compAdd bP ζ₂
    let ζ₃ : MvPoly (Fin n) F2 := compAdd f' ζ₂ + compAdd h' θd
    let ψd : MvPoly (Fin d ⊕ Fin d) F2 := T.psi (last d)
    let ψ₃ : MvPoly (Fin d ⊕ Fin d) F2 := compAdd f' ψ₂bar + compAdd h' ψd
    let ψξ : MvPoly (Fin d ⊕ Fin d) F2 := compAdd aP ψd + compAdd bP ψ₂bar
    have hζ₂0 : eval 0 ζ₂ = 0 := eval_zero_of_eval₂_zero (by
      have hθ0_ev : evalTuple θ 0 = 0 := funext fun r => eval₂_zero_of_eval_zero (hθ0 r)
      rw [hζ₂_ev, hζ₁_ev, hθ0_ev, eval₂_zero_of_eval_zero hζ0, Pi.zero_apply, hu_ev0, hα0,
        add_zero, add_zero])
    have hθd0 : eval 0 θd = 0 := hθ0 (last d)
    have hζ₃0 : eval 0 ζ₃ = 0 := by
      change eval 0 (compAdd f' ζ₂ + compAdd h' θd) = 0
      rw [map_add, compAdd_eval_zero f' hζ₂0, compAdd_eval_zero h' hθd0, add_zero]
    have hξ0 : eval 0 ξ = 0 := by
      change eval 0 (compAdd aP θd + compAdd bP ζ₂) = 0
      rw [map_add, compAdd_eval_zero aP hθd0, compAdd_eval_zero bP hζ₂0, add_zero]
    have hθbar_ev : ∀ w, evalTuple θbar w = init (evalTuple θ w) := fun _ => rfl
    have hθd_mul : ∀ a b, eval₂ ι (mulK a b) θd = eval₂ ι a θd + eval₂ ι b θd +
          eval₂ ι (elim (evalTuple θbar a) (evalTuple θbar b))
            (T.psi (last d)) := by
      intro a b; change evalTuple θ (mulK a b) (last d) = _
      rw [hθmul]; have hts := towerMul_snoc T (init (evalTuple θ a)) (init (evalTuple θ b))
        (evalTuple θ a (last d)) (evalTuple θ b (last d))
      rw [Fin.snoc_init_self, Fin.snoc_init_self] at hts
      rw [hts, snoc_last]; rfl
    have hζ₃_mul : ∀ a b, eval₂ ι (mulK a b) ζ₃ = eval₂ ι a ζ₃ + eval₂ ι b ζ₃ +
          eval₂ ι (elim (evalTuple θbar a) (evalTuple θbar b)) ψ₃ := by
      intro a b
      simp only [ζ₃, ψ₃, eval₂_add, eval₂_compAdd, hζ₂_mul, hθd_mul,
        hψ₂_indep (evalTuple θ a) (evalTuple θ b), evalAdd_add_right, hθbar_ev]
      abel
    have hξ_mul : ∀ a b, eval₂ ι (mulK a b) ξ = eval₂ ι a ξ + eval₂ ι b ξ +
          eval₂ ι (elim (evalTuple θbar a) (evalTuple θbar b)) ψξ := by
      intro a b
      simp only [ξ, ψξ, eval₂_add, eval₂_compAdd, hζ₂_mul, hθd_mul,
        hψ₂_indep (evalTuple θ a) (evalTuple θ b), evalAdd_add_right, hθbar_ev]
      abel
    have hψ₃L : ∀ y, eval₂ ι (elim 0 y) ψ₃ = 0 := by
      intro y; have hsn0 : (snoc (0 : Fin d → K2) (0 : K2) : Fin (d + 1) → K2) = 0 := by
        ext i; refine lastCases (by simp) (fun r => by simp) i
      have hz : eval₂ ι (elim 0 y) ψd = 0 := T.psi_zero_left (last d) y
      simp [ψ₃, eval₂_add, eval₂_compAdd, hψ₂bar_ev, hsn0, hψ₂_L, hz, evalAdd_zero_right]
    have hψ₃R : ∀ x, eval₂ ι (elim x 0) ψ₃ = 0 := by
      intro x; have hsn0 : (snoc (0 : Fin d → K2) (0 : K2) : Fin (d + 1) → K2) = 0 := by
        ext i; refine lastCases (by simp) (fun r => by simp) i
      have hz : eval₂ ι (elim x 0) ψd = 0 := T.psi_zero_right (last d) x
      simp [ψ₃, eval₂_add, eval₂_compAdd, hψ₂bar_ev, hsn0, hψ₂_R, hz, evalAdd_zero_right]
    have hd0g₀ : ∀ w, evalAdd d0 (eval₂ ι w ζ₃) = eval₂ ι (evalTuple θbar w) g₀ := by
      intro w
      rw [show ζ₃ = compAdd f' ζ₂ + compAdd h' θd from rfl, eval₂_add,
        eval₂_compAdd, eval₂_compAdd, evalAdd_add_right, ← evalAdd_mul, ← evalAdd_mul, ← hf', ← hh']
      change evalAdd f (eval₂ ι w ζ₂) + evalAdd h (evalTuple θ w (last d)) = _
      rw [hfg₂, add_assoc, k2_add_self, add_zero]; rfl
    have hlift₂ : ∀ (xbar : Fin d → K2) (t z : K2), evalAdd f z + evalAdd h t = eval₂ ι xbar g₀ →
        ∃ w, evalTuple θ w = snoc xbar t ∧ eval₂ ι w ζ₂ = z := by
      intro xbar t z hrel; let x : Fin (d + 1) → K2 := snoc xbar t
      let z_orig : K2 := z + eval₂ ι x αPoly + Polynomial.eval₂ ι t u
      have hfzo : evalAdd f z_orig = eval₂ ι x g := by
        obtain ⟨w₀, hw₀⟩ := hθsurj x; have h0 := hfg₂ w₀
        rw [hζ₂_ev, hζ₁_ev, hw₀, evalAdd_add_right, evalAdd_add_right, hfg w₀, hw₀] at h0
        simp only [x, Fin.init_snoc, snoc_last] at h0; simp only [z_orig, x, evalAdd_add_right]
        have hrel' : evalAdd f z = eval₂ ι xbar g₀ + evalAdd h t := by
          rw [← hrel, add_assoc, k2_add_self, add_zero]
        rw [hrel', ← h0]; set A := eval₂ ι (snoc xbar t) g
        set B := evalAdd f (Polynomial.eval₂ ι t u)
        set C := evalAdd f (eval₂ ι (snoc xbar t) αPoly)
        calc A + B + C + C + B = A + (B + B) + (C + C) := by abel
          _ = A := by rw [k2_add_self, k2_add_self, add_zero, add_zero]
      obtain ⟨w, hwx, hwz⟩ := hlift_all x z_orig hfzo; refine ⟨w, hwx, ?_⟩
      rw [hζ₂_ev, hζ₁_ev, hwx, hwz]; simp only [z_orig, x, snoc_last]
      set B := Polynomial.eval₂ ι t u; set C := eval₂ ι (snoc xbar t) αPoly
      calc z + C + B + B + C = z + (B + B) + (C + C) := by abel
        _ = z := by rw [k2_add_self, k2_add_self, add_zero, add_zero]
    have hker₃ : ∀ e : K2, evalAdd d0 e = 0 → ∃ w, evalTuple θbar w = 0 ∧ eval₂ ι w ζ₃ = e := by
      intro e he
      let t := evalAdd bP e
      let z := evalAdd aP e
      have hrel : evalAdd f z + evalAdd h t = eval₂ ι 0 g₀ := by
        rw [eval₂_zero_of_eval_zero hg₀0]; have hfz : evalAdd f z = evalAdd (d0 * f' * aP) e := by
          rw [show z = evalAdd aP e from rfl, ← evalAdd_mul, ← hf']
        have hht : evalAdd h t = evalAdd (d0 * h' * bP) e := by
          rw [show t = evalAdd bP e from rfl, ← evalAdd_mul, ← hh']
        rw [hfz, hht]
        calc evalAdd (d0 * f' * aP) e + evalAdd (d0 * h' * bP) e
            = evalAdd (d0 * (aP * f' + bP * h')) e := by rw [← evalAdd_add_left]; congr 1; ring
          _ = evalAdd d0 e := by rw [hbez, mul_one]
          _ = 0 := he
      obtain ⟨w, hwx, hwz⟩ := hlift₂ 0 t z hrel
      refine ⟨w, by rw [hθbar_ev, hwx, Fin.init_snoc], ?_⟩
      have hwd : eval₂ ι w θd = t := by change evalTuple θ w (last d) = t; rw [hwx, snoc_last]
      simp only [ζ₃, eval₂_add, eval₂_compAdd, hwz, hwd, z, t, ← evalAdd_mul, ← evalAdd_add_left]
      rw [show f' * aP + h' * bP = aP * f' + bP * h' by ring, hbez, evalAdd_one_left]
    have hθbar_mul : ∀ a b, evalTuple θbar (mulK a b) =
        towerMul T.init.psi (evalTuple θbar a) (evalTuple θbar b) := by
      intro a b; rw [hθbar_ev, hθmul]
      have hts := towerMul_snoc T (init (evalTuple θ a)) (init (evalTuple θ b))
        (evalTuple θ a (last d)) (evalTuple θ b (last d))
      rw [Fin.snoc_init_self, Fin.snoc_init_self] at hts
      rw [hts, Fin.init_snoc]; rfl
    have hθbar_surj : Surjective (evalTuple θbar) := by
      intro xbar; obtain ⟨w, hw⟩ := hθsurj (snoc xbar 0)
      exact ⟨w, by rw [hθbar_ev, hw, Fin.init_snoc]⟩
    -- Apply inductive hypothesis in dimension `d` to `(T.init, θbar, ζ₃, ψ₃, d0, g₀)`.
    obtain ⟨Tbar', θbar', Rxbar, Rz₃, hθbar'0, hθbar'mul, hθbar'surj, hRxbar, hRz₃, hzero'⟩ :=
      tower_fiber_reduction mulK invK hassoc hzL hzR hinvR d T.init θbar ζ₃ ψ₃ d0 g₀
        (fun r => hθ0 r.castSucc) hθbar_mul hθbar_surj hζ₃0 hψ₃L hψ₃R hζ₃_mul hd0_ne hg₀0
        hd0g₀ hker₃
    -- Assemble `T' : StrictTower (d + 1)` by putting `ξ` on top of `Tbar'`.
    let ψξ' : MvPoly (Fin d ⊕ Fin d) F2 := aeval (elim (fun r => rename inl (Rxbar r))
        (fun r => rename inr (Rxbar r))) ψξ
    have hψξ'_ev : ∀ u' v' : Fin d → K2, eval₂ ι (elim u' v') ψξ' =
          eval₂ ι (elim (evalTuple Rxbar u') (evalTuple Rxbar v')) ψξ := by
      intro u' v'; rw [eval₂_iota_aeval]; congr 1; ext s
      cases s <;> simp [eval₂_rename, evalTuple]
    let θ' : Fin (d + 1) → MvPoly (Fin n) F2 := snoc θbar' ξ
    have hθ'0 : ∀ r, eval 0 (θ' r) = 0 := fun r =>
      lastCases (by simpa [θ'] using hξ0) (fun i => by simpa [θ'] using hθbar'0 i) r
    have hθ'0_ev : evalTuple θ' 0 = 0 := funext fun r => eval₂_zero_of_eval_zero (hθ'0 r)
    have hθ'_ev : ∀ w, evalTuple θ' w = snoc (evalTuple θbar' w) (eval₂ ι w ξ) := fun w =>
      funext fun i => lastCases (by simp [θ', evalTuple]) (fun r => by simp [θ', evalTuple]) i
    have hθ'mul : ∀ a b, evalTuple θ' (mulK a b) =
        towerMul (snocPsi Tbar'.psi ψξ') (evalTuple θ' a) (evalTuple θ' b) := by
      intro a b; rw [towerMul_snocPsi, hθ'_ev, hθ'_ev, hθ'_ev]
      simp only [Fin.init_snoc, snoc_last, hθbar'mul, hξ_mul, hψξ'_ev, ← hRxbar]
    have hθ'surj : Surjective (evalTuple θ') := by
      intro y; obtain ⟨w₀, hw₀⟩ := hθbar'surj (init y)
      let δ : K2 := y (last d) + eval₂ ι w₀ ξ
      let t := evalAdd f' δ
      let z := evalAdd h' δ
      have hrel : evalAdd f z + evalAdd h t = eval₂ ι 0 g₀ := by
        rw [eval₂_zero_of_eval_zero hg₀0]; have hfz : evalAdd f z = evalAdd (d0 * f' * h') δ := by
          rw [show z = evalAdd h' δ from rfl, ← evalAdd_mul, ← hf']
        have hht : evalAdd h t = evalAdd (d0 * h' * f') δ := by
          rw [show t = evalAdd f' δ from rfl, ← evalAdd_mul, ← hh']
        rw [hfz, hht, show d0 * h' * f' = d0 * f' * h' by ring, k2_add_self]
      obtain ⟨w₁, hw₁x, hw₁z⟩ := hlift₂ 0 t z hrel
      have hw₁d : eval₂ ι w₁ θd = t := by change evalTuple θ w₁ (last d) = t; rw [hw₁x, snoc_last]
      have hw₁bar : evalTuple θbar w₁ = 0 := by rw [hθbar_ev, hw₁x, Fin.init_snoc]
      have hw₁ζ₃ : eval₂ ι w₁ ζ₃ = 0 := by
        simp only [ζ₃, eval₂_add, eval₂_compAdd, hw₁z, hw₁d, z, t, ← evalAdd_mul]
        rw [mul_comm h' f', k2_add_self]
      have hw₁bar' : evalTuple θbar' w₁ = 0 := hzero' w₁ hw₁bar hw₁ζ₃
      have hw₁ξ : eval₂ ι w₁ ξ = δ := by
        simp only [ξ, eval₂_add, eval₂_compAdd, hw₁d, hw₁z, t, z, ← evalAdd_mul,
          ← evalAdd_add_left, hbez, evalAdd_one_left]
      refine ⟨mulK w₀ w₁, ?_⟩
      rw [hθ'mul, towerMul_snocPsi, hθ'_ev, hθ'_ev]
      simp only [Fin.init_snoc, snoc_last, hw₀, hw₁bar', Tbar'.zero_right, hw₁ξ]
      have hψξR : eval₂ ι (elim (init y) 0) ψξ' = 0 := by
        rw [hψξ'_ev, ← hw₀, ← hRxbar]; have h0r : evalTuple Rxbar 0 = 0 := by
          have := hRxbar 0; have hbar0 : evalTuple θbar 0 = 0 := funext fun r =>
            eval₂_zero_of_eval_zero (hθ0 r.castSucc)
          have hbar'0 : evalTuple θbar' 0 = 0 := funext fun r =>
            eval₂_zero_of_eval_zero (hθbar'0 r)
          rw [hbar0, hbar'0] at this; exact this.symm
        have hsn0 : (snoc (0 : Fin d → K2) (0 : K2) : Fin (d + 1) → K2) = 0 := by
          ext i; refine lastCases (by simp) (fun r => by simp) i
        rw [h0r]
        have hz : eval₂ ι (elim (evalTuple θbar w₀) 0) ψd = 0 := T.psi_zero_right (last d) _
        simp [ψξ, eval₂_add, eval₂_compAdd, hz, hψ₂bar_ev, hsn0, hψ₂_R, evalAdd_zero_right]
      rw [hψξR, add_zero]
      have hδ : eval₂ ι w₀ ξ + δ = y (last d) := by
        simp only [δ]; rw [add_comm (y _), ← add_assoc, k2_add_self, zero_add]
      rw [hδ, Fin.snoc_init_self]
    let T' : StrictTower (d + 1) :=
      Tbar'.snocOfSurj ψξ' mulK hassoc hzL hzR θ' hθ'0_ev hθ'mul hθ'surj
    -- Exact `ZMod 2`-polynomial recovery of `θ` and `ζ` from `θ' = (θbar', ξ)`.
    let liftBar : MvPoly (Fin d) F2 →ₐ[F2] MvPoly (Fin (d + 1)) F2 := rename castSucc
    let Rxd : MvPoly (Fin (d + 1)) F2 := compAdd f' (X (last d)) + compAdd bP (liftBar Rz₃)
    let Rx : Fin (d + 1) → MvPoly (Fin (d + 1)) F2 := snoc (fun r => liftBar (Rxbar r)) Rxd
    let Rz₂ : MvPoly (Fin (d + 1)) F2 := compAdd h' (X (last d)) + compAdd aP (liftBar Rz₃)
    let Rz : MvPoly (Fin (d + 1)) F2 := Rz₂ + aeval Rx αPoly + Polynomial.aeval Rxd u
    have hθd_rec : ∀ w, eval₂ ι w θd = eval₂ ι (evalTuple θ' w) Rxd := by
      intro w
      simp only [Rxd, liftBar, eval₂_add, eval₂_compAdd, eval₂_X, eval₂_rename, hθ'_ev, snoc_last]
      have hfn : snoc (evalTuple θbar' w) (eval₂ ι w ξ) ∘ castSucc =
          evalTuple θbar' w := by ext r; simp
      rw [hfn, ← hRz₃]
      simp only [ξ, ζ₃, eval₂_add, eval₂_compAdd, evalAdd_add_right, ← evalAdd_mul]
      have h1 : evalAdd (f' * aP) (eval₂ ι w θd) +
          evalAdd (bP * h') (eval₂ ι w θd) = eval₂ ι w θd := by
        rw [← evalAdd_add_left, show f' * aP + bP * h' = aP * f' + bP * h' by ring, hbez,
          evalAdd_one_left]
      have h2 : evalAdd (f' * bP) (eval₂ ι w ζ₂) + evalAdd (bP * f') (eval₂ ι w ζ₂) = 0 := by
        rw [mul_comm f' bP, k2_add_self]
      symm
      calc (evalAdd (f' * aP) (eval₂ ι w θd) + evalAdd (f' * bP) (eval₂ ι w ζ₂)) +
            (evalAdd (bP * f') (eval₂ ι w ζ₂) + evalAdd (bP * h') (eval₂ ι w θd))
          = (evalAdd (f' * aP) (eval₂ ι w θd) + evalAdd (bP * h') (eval₂ ι w θd)) +
            (evalAdd (f' * bP) (eval₂ ι w ζ₂) + evalAdd (bP * f') (eval₂ ι w ζ₂)) := by abel
        _ = eval₂ ι w θd := by rw [h1, h2, add_zero]
    have hRx_all : ∀ w, evalTuple θ w = evalTuple Rx (evalTuple θ' w) := by
      intro w; ext i; refine lastCases ?_ (fun r => ?_) i
      · simpa [Rx, evalTuple] using hθd_rec w
      · simp only [Rx, liftBar, evalTuple, snoc_castSucc, eval₂_rename, hθ'_ev]
        have hfn : snoc (evalTuple θbar' w) (eval₂ ι w ξ) ∘ castSucc =
            evalTuple θbar' w := by ext j; simp
        rw [hfn]; exact congr_fun (hRxbar w) r
    have hRz₂_rec : ∀ w, eval₂ ι w ζ₂ = eval₂ ι (evalTuple θ' w) Rz₂ := by
      intro w
      simp only [Rz₂, liftBar, eval₂_add, eval₂_compAdd, eval₂_X, eval₂_rename, hθ'_ev, snoc_last]
      have hfn : snoc (evalTuple θbar' w) (eval₂ ι w ξ) ∘ castSucc =
          evalTuple θbar' w := by ext r; simp
      rw [hfn, ← hRz₃]
      simp only [ξ, ζ₃, eval₂_add, eval₂_compAdd, evalAdd_add_right, ← evalAdd_mul]
      have h1 : evalAdd (h' * bP) (eval₂ ι w ζ₂) +
          evalAdd (aP * f') (eval₂ ι w ζ₂) = eval₂ ι w ζ₂ := by
        rw [← evalAdd_add_left, show h' * bP + aP * f' = aP * f' + bP * h' by ring, hbez,
          evalAdd_one_left]
      have h2 : evalAdd (h' * aP) (eval₂ ι w θd) + evalAdd (aP * h') (eval₂ ι w θd) = 0 := by
        rw [mul_comm h' aP, k2_add_self]
      symm
      calc (evalAdd (h' * aP) (eval₂ ι w θd) + evalAdd (h' * bP) (eval₂ ι w ζ₂)) +
            (evalAdd (aP * f') (eval₂ ι w ζ₂) + evalAdd (aP * h') (eval₂ ι w θd))
          = (evalAdd (h' * bP) (eval₂ ι w ζ₂) + evalAdd (aP * f') (eval₂ ι w ζ₂)) +
            (evalAdd (h' * aP) (eval₂ ι w θd) + evalAdd (aP * h') (eval₂ ι w θd)) := by abel
        _ = eval₂ ι w ζ₂ := by rw [h1, h2, add_zero]
    have hRz_all : ∀ w, eval₂ ι w ζ = eval₂ ι (evalTuple θ' w) Rz := by
      intro w
      have hαrec : eval₂ ι (evalTuple θ' w) (aeval Rx αPoly) = eval₂ ι (evalTuple θ w) αPoly := by
        rw [hRx_all w]; exact eval₂_iota_aeval Rx αPoly (evalTuple θ' w)
      have hurec : eval₂ ι (evalTuple θ' w) (Polynomial.aeval Rxd u) =
          Polynomial.eval₂ ι (evalTuple θ w (last d)) u := by
        have h1 : eval₂ ι (evalTuple θ' w) (Polynomial.aeval Rxd u) =
            Polynomial.eval₂ ι (eval₂ ι (evalTuple θ' w) Rxd) u := by
          rw [Polynomial.aeval_def, eval₂_eq_sum, eval₂_eq_sum]
          simp [sum_def, eval₂_sum, eval₂_mul, eval₂_pow, eval₂_C]
        rw [h1, ← hθd_rec w]; rfl
      simp only [Rz, eval₂_add, ← hRz₂_rec, hαrec, hurec, hζ₂_ev, hζ₁_ev]; set Z := eval₂ ι w ζ
      set B := Polynomial.eval₂ ι (evalTuple θ w (last d)) u
      set C := eval₂ ι (evalTuple θ w) αPoly; symm
      calc Z + B + C + C + B = Z + (B + B) + (C + C) := by abel
        _ = Z := by rw [k2_add_self, k2_add_self, add_zero, add_zero]
    refine ⟨T', θ', Rx, Rz, hθ'0, hθ'mul, hθ'surj, hRx_all, hRz_all, ?_⟩
    intro w hwθ hwζ
    have hwd : eval₂ ι w θd = 0 := by change evalTuple θ w (last d) = 0; rw [hwθ]; rfl
    have hwζ₂ : eval₂ ι w ζ₂ = 0 := by
      rw [hζ₂_ev, hζ₁_ev, hwθ, hwζ, Pi.zero_apply, hu_ev0, hα0, add_zero, add_zero]
    have hwζ₃ : eval₂ ι w ζ₃ = 0 := by
      simp [ζ₃, eval₂_add, eval₂_compAdd, hwζ₂, hwd, evalAdd_zero_right]
    have hwξ : eval₂ ι w ξ = 0 := by
      simp [ξ, eval₂_add, eval₂_compAdd, hwζ₂, hwd, evalAdd_zero_right]
    have hwbar' : evalTuple θbar' w = 0 := hzero' w (by rw [hθbar_ev, hwθ]; rfl) hwζ₃
    rw [hθ'_ev, hwbar', hwξ]; ext i; refine lastCases (by simp) (fun r => by simp) i

/-- Single central-extension step: adjoining a new polynomial `ζ` whose coboundary is a polynomial
in `θ` either increases the strict-tower length to `d + 1` or stays at `d`, with exact `ZMod 2`
polynomial recovery in both cases. -/
private lemma central_ext_step {n d : ℕ} (mulK : (Fin n → K2) → (Fin n → K2) → (Fin n → K2))
    (invK : (Fin n → K2) → (Fin n → K2))
    (hassoc : ∀ a b c, mulK (mulK a b) c = mulK a (mulK b c))
    (hzL : ∀ a, mulK 0 a = a) (hzR : ∀ a, mulK a 0 = a)
    (hinvR : ∀ a, mulK a (invK a) = 0)
    (T : StrictTower d)
    (θ : Fin d → MvPoly (Fin n) F2)
    (hθ0 : ∀ r, eval 0 (θ r) = 0)
    (hθmul : ∀ a b, evalTuple θ (mulK a b) = towerMul T.psi (evalTuple θ a) (evalTuple θ b))
    (hθsurj : Surjective (evalTuple θ))
    (ζ : MvPoly (Fin n) F2)
    (hζ0 : eval 0 ζ = 0)
    (ψ : MvPoly (Fin d ⊕ Fin d) F2)
    (hζmul : ∀ a b, eval₂ ι (mulK a b) ζ = eval₂ ι a ζ + eval₂ ι b ζ +
        eval₂ ι (elim (evalTuple θ a) (evalTuple θ b)) ψ) :
    ∃ (d' : ℕ) (T' : StrictTower d')
      (θ' : Fin d' → MvPoly (Fin n) F2)
      (Rx : Fin d → MvPoly (Fin d') F2)
      (Rz : MvPoly (Fin d') F2),
      (∀ r, eval 0 (θ' r) = 0) ∧
      (∀ a b, evalTuple θ' (mulK a b) = towerMul T'.psi (evalTuple θ' a) (evalTuple θ' b)) ∧
      Surjective (evalTuple θ') ∧
      (∀ w, evalTuple θ w = evalTuple Rx (evalTuple θ' w)) ∧
      (∀ w, eval₂ ι w ζ = eval₂ ι (evalTuple θ' w) Rz) := by
  have hθ0_ev : evalTuple θ 0 = 0 := funext fun r => eval₂_zero_of_eval_zero (hθ0 r)
  have hζ0_ev : eval₂ ι 0 ζ = 0 := eval₂_zero_of_eval_zero hζ0
  have hψL : ∀ y, eval₂ ι (elim 0 y) ψ = 0 := by
    intro y; obtain ⟨b, rfl⟩ := hθsurj y; have h := hζmul 0 b
    rw [hzL, hθ0_ev, hζ0_ev, zero_add] at h; exact add_eq_left.mp h.symm
  have hψR : ∀ x, eval₂ ι (elim x 0) ψ = 0 := by
    intro x; obtain ⟨a, rfl⟩ := hθsurj x; have h := hζmul a 0
    rw [hzR, hθ0_ev, hζ0_ev, add_zero] at h; exact add_eq_left.mp h.symm
  let E : Set K2 := {z | ∃ w : Fin n → K2, evalTuple θ w = 0 ∧ eval₂ ι w ζ = z}
  have hE0 : (0 : K2) ∈ E := ⟨0, hθ0_ev, hζ0_ev⟩; have hEadd : ∀ a ∈ E, ∀ b ∈ E, a + b ∈ E := by
    rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩
    refine ⟨mulK w₁ w₂, by rw [hθmul, hw₁, hw₂, T.zero_left], ?_⟩
    rw [hζmul, hw₁, hw₂, hψL, add_zero]
  have hEfrob : ∀ a ∈ E, a ^ 2 ∈ E := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨fun i => (w i) ^ 2, ?_, eval₂_frob ζ w⟩
    ext r; change eval₂ ι (fun i => w i ^ 2) (θ r) = 0
    rw [eval₂_frob, show eval₂ ι w (θ r) = 0 from congr_fun hw r, sq, mul_zero]
  by_cases hEuniv : E = Set.univ
  · let θ' : Fin (d + 1) → MvPoly (Fin n) F2 := snoc θ ζ
    have hθ'0 : ∀ r, eval 0 (θ' r) = 0 := fun r =>
      lastCases (by simpa [θ'] using hζ0) (fun i => by simpa [θ'] using hθ0 i) r
    have hθ'_ev : ∀ w, evalTuple θ' w = snoc (evalTuple θ w) (eval₂ ι w ζ) := by
      intro w; ext i
      refine lastCases (by simp [θ', evalTuple]) (fun r => by simp [θ', evalTuple]) i
    have hθ'mul : ∀ a b, evalTuple θ' (mulK a b) =
        towerMul (snocPsi T.psi ψ) (evalTuple θ' a) (evalTuple θ' b) := by
      intro a b; rw [towerMul_snocPsi, hθ'_ev, hθ'_ev, hθ'_ev]; simp [hθmul, hζmul]
    have hθ'surj : Surjective (evalTuple θ') := by
      intro y; obtain ⟨w₀, hw₀⟩ := hθsurj (init y)
      have hmem : y (last d) + eval₂ ι w₀ ζ ∈ E := hEuniv ▸ Set.mem_univ _
      obtain ⟨w₁, hw₁θ, hw₁ζ⟩ := hmem; refine ⟨mulK w₀ w₁, ?_⟩
      rw [hθ'_ev, hθmul, hw₀, hw₁θ, T.zero_right, hζmul, hw₀, hw₁θ, hψR, add_zero, hw₁ζ,
        add_comm (y _), ← add_assoc, k2_add_self, zero_add, Fin.snoc_init_self]
    let T' : StrictTower (d + 1) := T.snocOfSurj ψ mulK hassoc hzL hzR θ'
      (funext fun r => eval₂_zero_of_eval_zero (hθ'0 r)) hθ'mul hθ'surj
    refine ⟨d + 1, T', θ', fun r => X r.castSucc, X (last d), hθ'0, hθ'mul, hθ'surj,
      fun w => by ext r; simp [evalTuple, hθ'_ev],
      fun w => by simp [hθ'_ev]⟩
  · -- Show `E` is finite using Chevalley's theorem.
    have : Fact (Nat.Prime 2) := ⟨prime_two⟩; have : Infinite K2 := infinite_K2
    have hEfin : E.Finite := by
      let Φ : MvPoly (Fin (d + 1)) K2 →ₐ[K2] MvPoly (Fin n) K2 :=
        aeval (snoc (fun r => MvPolynomial.map ι (θ r)) (MvPolynomial.map ι ζ))
      have hΦ_ev : ∀ Q w, eval w (Φ Q) = eval (snoc (evalTuple θ w) (eval₂ ι w ζ)) Q := by
        intro Q w
        induction Q using MvPolynomial.induction_on with
        | C c => simp [Φ]
        | add a b ha hb => simp [map_add, ha, hb]
        | mul_X a i ha =>
          simp only [map_mul, ha, Φ, aeval_X, eval_X]
          refine lastCases ?_ (fun r => ?_) i <;> simp [eval_map, evalTuple]
      by_cases hker : ∃ Q : MvPoly (Fin (d + 1)) K2, Q ≠ 0 ∧ Φ Q = 0
      · obtain ⟨Q, hQne, hQ0⟩ := hker
        obtain ⟨z₀, hz₀⟩ : ∃ z₀ : Fin (d + 1) → K2, eval z₀ Q ≠ 0 := by
          by_contra hall
          exact hQne (mvPoly_k2_eq_zero Q fun z => by by_contra hz; exact hall ⟨z, hz⟩)
        let x₀ := init z₀
        let q : K2[X] := eval₂Hom Polynomial.C
          (snoc (fun r => Polynomial.C (x₀ r)) Polynomial.X) Q
        have hq_ev : ∀ y : K2, q.eval y = eval (snoc x₀ y) Q := by
          have hgen : ∀ (R : MvPoly (Fin (d + 1)) K2) (y : K2), (eval₂Hom Polynomial.C
                (snoc (fun r => Polynomial.C (x₀ r)) Polynomial.X) R).eval y =
                eval (snoc x₀ y) R := fun R y => by
            induction R using MvPolynomial.induction_on with
            | C c => simp
            | add a b ha hb => rw [map_add, map_add, eval_add, ha, hb]
            | mul_X a i ha =>
              simp only [map_mul, eval_mul, ha, MvPolynomial.eval₂Hom_X']
              refine lastCases (by simp) (fun r => by simp) i
          exact hgen Q
        have hqne : q ≠ 0 := fun hz => hz₀ (by
          have := hq_ev (z₀ (last d))
          rw [Fin.snoc_init_self, hz, eval_zero] at this
          exact this.symm)
        obtain ⟨w₀, hw₀⟩ := hθsurj x₀
        let y₀ := eval₂ ι w₀ ζ
        classical
        let rootsShift : Finset K2 := q.roots.toFinset.image (· + y₀)
        refine rootsShift.finite_toSet.subset fun e he => ?_
        obtain ⟨w₁, hw₁θ, hw₁ζ⟩ := he; have hev := congr_arg (eval (mulK w₀ w₁)) hQ0
        rw [hΦ_ev, map_zero, hθmul, hw₀, hw₁θ, T.zero_right, hζmul, hw₀, hw₁θ, hψR, add_zero,
          hw₁ζ, ← hq_ev] at hev
        refine mem_image.mpr ⟨y₀ + e, ?_, ?_⟩
        · exact Multiset.mem_toFinset.mpr ((mem_roots hqne).mpr hev)
        · rw [add_comm y₀, add_assoc, k2_add_self, add_zero]
      · exfalso
        obtain ⟨H, hΦH, hdense⟩ := chevalley_dense_open Φ
        have hHne : H ≠ 0 := fun hz => hΦH (by simp [hz])
        obtain ⟨z₀, hz₀⟩ : ∃ z₀ : Fin (d + 1) → K2, eval z₀ H ≠ 0 := by
          by_contra hall
          exact hHne (mvPoly_k2_eq_zero H fun z => by by_contra hz; exact hall ⟨z, hz⟩)
        let x₀ := init z₀
        let q : K2[X] := eval₂Hom Polynomial.C
          (snoc (fun r => Polynomial.C (x₀ r)) Polynomial.X) H
        have hq_ev : ∀ y : K2, q.eval y = eval (snoc x₀ y) H := by
          have hgen : ∀ (R : MvPoly (Fin (d + 1)) K2) (y : K2), (eval₂Hom Polynomial.C
                (snoc (fun r => Polynomial.C (x₀ r)) Polynomial.X) R).eval y =
                eval (snoc x₀ y) R := fun R y => by
            induction R using MvPolynomial.induction_on with
            | C c => simp
            | add a b ha hb => rw [map_add, map_add, eval_add, ha, hb]
            | mul_X a i ha =>
              simp only [map_mul, eval_mul, ha, MvPolynomial.eval₂Hom_X']
              refine lastCases (by simp) (fun r => by simp) i
          exact hgen H
        have hqne : q ≠ 0 := fun hz => hz₀ (by
          have := hq_ev (z₀ (last d))
          rw [Fin.snoc_init_self, hz, eval_zero] at this
          exact this.symm)
        obtain ⟨w₀, hw₀⟩ := hθsurj x₀
        let w₀i := invK w₀
        have hw₀i_θ : evalTuple θ w₀i = T.inv x₀ := by
          have h1 : towerMul T.psi x₀ (evalTuple θ w₀i) = 0 := by
            rw [← hw₀, ← hθmul, hinvR, hθ0_ev]
          calc evalTuple θ w₀i = towerMul T.psi 0 (evalTuple θ w₀i) := (T.zero_left _).symm
            _ = towerMul T.psi (towerMul T.psi (T.inv x₀) x₀) (evalTuple θ w₀i) := by
                rw [T.mul_inv_left]
            _ = towerMul T.psi (T.inv x₀) (towerMul T.psi x₀ (evalTuple θ w₀i)) := T.assoc _ _ _
            _ = T.inv x₀ := by rw [h1, T.zero_right]
        let c₀ : K2 := eval₂ ι w₀i ζ + eval₂ ι (elim x₀ (T.inv x₀)) ψ
        have hcofin : ∀ y : K2, q.eval y ≠ 0 → y + c₀ ∈ E := by
          intro y hy; obtain ⟨w, hw⟩ := hdense (snoc x₀ y)
            (fun Q hQ => by
              have hQz : Q = 0 := by by_contra hne; exact hker ⟨Q, hne, hQ⟩
              simp [hQz])
            (by rwa [← hq_ev])
          have hwθ : evalTuple θ w = x₀ := funext fun r => by
            simpa [Φ, eval_map, evalTuple] using hw r.castSucc
          have hwζ : eval₂ ι w ζ = y := by simpa [Φ, eval_map] using hw (last d)
          refine ⟨mulK w w₀i, by rw [hθmul, hwθ, hw₀i_θ, T.mul_inv_right], ?_⟩
          rw [hζmul, hwθ, hwζ, hw₀i_θ, add_assoc]
        have ha_not : ∃ a : K2, a ∉ E := by
          by_contra hall
          exact hEuniv (Set.eq_univ_iff_forall.mpr fun a => by by_contra ha; exact hall ⟨a, ha⟩)
        obtain ⟨a, haE⟩ := ha_not
        classical
        have hEc_fin : Eᶜ.Finite := by
          refine (q.roots.toFinset.image (· + c₀)).finite_toSet.subset fun z hz => ?_
          refine mem_image.mpr ⟨z + c₀, ?_, by rw [add_assoc, k2_add_self, add_zero]⟩
          refine Multiset.mem_toFinset.mpr ((mem_roots hqne).mpr ?_)
          by_contra hne; have hmem := hcofin (z + c₀) hne
          rw [add_assoc, k2_add_self, add_zero] at hmem; exact hz hmem
        have hE_fin : E.Finite := by
          have hsub : (fun e => a + e) '' E ⊆ Eᶜ := by
            rintro _ ⟨e, he, rfl⟩ hmem
            have : a ∈ E := by
              have := hEadd (a + e) hmem e he; rwa [add_assoc, k2_add_self, add_zero] at this
            exact haE this
          exact Set.Finite.of_finite_image (hEc_fin.subset hsub)
            (fun x _ y _ h => add_left_cancel h)
        exact Set.infinite_univ (by rw [← Set.union_compl_self E]; exact hE_fin.union hEc_fin)
    obtain ⟨PE, hPEne, hPEker⟩ := exists_addPoly_of_finite_subgroup hEfin.toFinset
      (hEfin.mem_toFinset.mpr hE0)
      (fun a ha b hb => hEfin.mem_toFinset.mpr
        (hEadd a (hEfin.mem_toFinset.mp ha) b (hEfin.mem_toFinset.mp hb)))
      (fun a ha => hEfin.mem_toFinset.mpr (hEfrob a (hEfin.mem_toFinset.mp ha)))
    let ζhat : MvPoly (Fin n) F2 := compAdd PE ζ
    have huniq : ∀ w₁ w₂ : Fin n → K2, evalTuple θ w₁ = evalTuple θ w₂ →
        eval₂ ι w₁ ζhat = eval₂ ι w₂ ζhat := by
      intro w₁ w₂ hw
      let u := mulK w₁ (invK w₂)
      have huw₂ : mulK u w₂ = w₁ := by
        simp only [u, hassoc, show mulK (invK w₂) w₂ = 0 from by
          have h1 := hinvR w₂; have h2 := hinvR (invK w₂); have heq : w₂ = invK (invK w₂) := by
            calc w₂ = mulK w₂ 0 := (hzR w₂).symm
              _ = mulK w₂ (mulK (invK w₂) (invK (invK w₂))) := by rw [h2]
              _ = mulK (mulK w₂ (invK w₂)) (invK (invK w₂)) := (hassoc _ _ _).symm
              _ = invK (invK w₂) := by rw [h1, hzL]
          conv_rhs => rw [← h2]
          exact congr_arg (mulK (invK w₂)) heq, hzR]
      have huθ : evalTuple θ u = 0 := by
        have h1 : towerMul T.psi (evalTuple θ u) (evalTuple θ w₂) = evalTuple θ w₂ := by
          rw [← hθmul, huw₂, hw]
        calc evalTuple θ u = towerMul T.psi (evalTuple θ u) 0 := (T.zero_right _).symm
          _ = towerMul T.psi (evalTuple θ u)
                (towerMul T.psi (evalTuple θ w₂) (T.inv (evalTuple θ w₂))) := by
              rw [T.mul_inv_right]
          _ = towerMul T.psi (towerMul T.psi (evalTuple θ u) (evalTuple θ w₂))
                (T.inv (evalTuple θ w₂)) := (T.assoc _ _ _).symm
          _ = 0 := by rw [h1, T.mul_inv_right]
      have hζ1 : eval₂ ι w₁ ζ = eval₂ ι u ζ + eval₂ ι w₂ ζ := by
        rw [← huw₂, hζmul, huθ, hψL, add_zero]
      have huE : eval₂ ι u ζ ∈ hEfin.toFinset := hEfin.mem_toFinset.mpr ⟨u, huθ, rfl⟩
      simp only [ζhat, eval₂_compAdd, hζ1, evalAdd_add_right, (hPEker _).mpr huE, zero_add]
    obtain ⟨s, g, hsg⟩ := exists_two_pow_eq_poly θ hθsurj ζhat huniq
    let f : F2[X] := Polynomial.X ^ s * PE
    have hfne : f ≠ 0 := mul_ne_zero (pow_ne_zero s X_ne_zero) hPEne
    have hfg : ∀ w, evalAdd f (eval₂ ι w ζ) = eval₂ ι (evalTuple θ w) g := by
      intro w; rw [evalAdd_mul, evalAdd_X_pow, ← eval₂_compAdd]; exact hsg w
    have hg0 : eval 0 g = 0 := eval_zero_of_eval₂_zero (by
      have := hfg 0
      rw [hθ0_ev, hζ0_ev, evalAdd_zero_right] at this
      exact this.symm)
    have hker : ∀ e : K2, evalAdd f e = 0 → ∃ w, evalTuple θ w = 0 ∧ eval₂ ι w ζ = e := by
      intro e he; rw [evalAdd_mul, evalAdd_X_pow] at he
      have hpe : evalAdd PE e = 0 := eq_zero_of_pow_eq_zero he
      exact hEfin.mem_toFinset.mp ((hPEker e).mp hpe)
    obtain ⟨T', θ', Rx, Rz, h1, h2, h3, h4, h5, _⟩ :=
      tower_fiber_reduction mulK invK hassoc hzL hzR hinvR d T θ ζ ψ f g
        hθ0 hθmul hθsurj hζ0 hψL hψR hζmul hfne hg0 hfg hker
    exact ⟨d, T', θ', Rx, Rz, h1, h2, h3, h4, h5⟩

/-- Strict central-series normal form over `ZMod 2` (Rosenlicht tower theorem): every
`n`-dimensional unipotent polynomial group law over `ZMod 2` has `ZMod 2`-points group isomorphic
to `TowerF2 T` for a `StrictTower n` of the same length `n`. -/
private theorem exists_strictTower_iso {n : ℕ} (m : MulPolynomial 2 n) (inv : InvPolynomial 2 n)
    (hU : @IsUnipotentGroupLaw 2 n ⟨prime_two⟩ m inv)
    {Γ : Type} [Group Γ] (e : Γ ≃ (Fin n → F2))
    (he : ∀ x y : Γ, e (x * y) = evalMul (RingHom.id F2) m (e x) (e y)) :
    ∃ (T : StrictTower n), Nonempty (Γ ≃* TowerF2 T) := by
  have : Fact (Nat.Prime 2) := ⟨prime_two⟩
  obtain ⟨N, ρ, γ, hdiag, hlow, hup0, hρmul, hrec⟩ := exists_unitriangular_embedding m inv hU
  obtain ⟨hassoc, hid, _⟩ := hU
  let mulK := evalMul ι m
  let invK := evalInv ι inv
  -- Induct on `(gap, idx)` across all strict upper-triangular entries `(i, j)` with `j - i < g`,
  -- or `j - i = g ∧ i < idx`.
  let before (g idx : ℕ) (i j : Fin N) : Prop :=
    i < j ∧ (j.1 - i.1 < g ∨ (j.1 - i.1 = g ∧ i.1 < idx))
  have step_all : ∀ (g idx : ℕ), 1 ≤ g → idx ≤ N →
      ∃ (d : ℕ) (T : StrictTower d) (θ : Fin d → MvPoly (Fin n) F2)
        (R : Fin N → Fin N → MvPoly (Fin d) F2),
        (∀ r, eval 0 (θ r) = 0) ∧
        (∀ a b, evalTuple θ (mulK a b) = towerMul T.psi (evalTuple θ a) (evalTuple θ b)) ∧
        Surjective (evalTuple θ) ∧
        (∀ i j : Fin N, before g idx i j → ∀ w, eval₂ ι w (ρ i j) =
            eval₂ ι (evalTuple θ w) (R i j)) := by
    intro g
    induction g with
    | zero => intro _ hg; omega
    | succ g ihg =>
      intro idx _ hidx
      by_cases hg0 : g = 0
      · subst hg0
        let T0 : StrictTower 0 :=
          { psi := fun r => elim0 r
            assoc := fun _ _ _ => funext fun r => elim0 r
            zero_left := fun _ => funext fun r => elim0 r
            zero_right := fun _ => funext fun r => elim0 r }
        have hbase : ∀ k : ℕ, k ≤ N → ∃ (d : ℕ) (T : StrictTower d) (θ : Fin d → MvPoly (Fin n) F2)
              (R : Fin N → Fin N → MvPoly (Fin d) F2),
              (∀ r, eval 0 (θ r) = 0) ∧
              (∀ a b, evalTuple θ (mulK a b) = towerMul T.psi (evalTuple θ a) (evalTuple θ b)) ∧
              Surjective (evalTuple θ) ∧
              (∀ i j : Fin N, before 1 k i j → ∀ w, eval₂ ι w (ρ i j) =
                  eval₂ ι (evalTuple θ w) (R i j)) := by
          intro k
          induction k with
          | zero =>
            intro _
            refine ⟨0, T0, elim0, fun _ _ => 0, fun r => elim0 r,
              fun _ _ => funext fun r => elim0 r,
              fun x => ⟨0, funext fun r => elim0 r⟩, fun i j hij => ?_⟩
            rcases hij with ⟨hlt, h1 | ⟨_, h2⟩⟩ <;> omega
          | succ k ihk =>
            intro hkN; obtain ⟨d, T, θ, R, hθ0, hθmul, hθsurj, hR⟩ := ihk (by omega)
            by_cases hjN : k + 1 < N
            · let i0 : Fin N := ⟨k, by omega⟩
              let j0 : Fin N := ⟨k + 1, hjN⟩
              have hadd_ρ : ∀ a b, eval₂ ι (mulK a b) (ρ i0 j0) =
                  eval₂ ι a (ρ i0 j0) + eval₂ ι b (ρ i0 j0) +
                    eval₂ ι (elim (evalTuple θ a) (evalTuple θ b)) 0 := by
                intro a b; have hm := congr_arg (fun A => A i0 j0) (hρmul a b)
                simp only [Matrix.of_apply, mul_apply, eval₂_zero, add_zero] at hm ⊢; rw [hm]
                have hpair : ∑ l : Fin N, eval₂ ι a (ρ i0 l) * eval₂ ι b (ρ l j0) =
                    eval₂ ι a (ρ i0 i0) * eval₂ ι b (ρ i0 j0) +
                    eval₂ ι a (ρ i0 j0) * eval₂ ι b (ρ j0 j0) := by
                  classical
                  have hne : i0 ≠ j0 := fun h => by
                    have := congr_arg Fin.val h; simp [i0, j0] at this
                  rw [← sum_subset (show ({i0, j0} : Finset (Fin N)) ⊆ univ from
                    Finset.subset_univ _), Finset.sum_pair hne]
                  intro l _ hl; simp only [mem_insert, mem_singleton] at hl
                  by_cases hli : l.1 < k
                  · rw [hlow i0 l hli, eval₂_zero, zero_mul]
                  · have hlj : k + 1 < l.1 := by
                      have h1 : l.1 ≠ k := fun h => hl (Or.inl (Fin.ext h))
                      have h2 : l.1 ≠ k + 1 := fun h => hl (Or.inr (Fin.ext h))
                      omega
                    rw [hlow l j0 hlj, eval₂_zero, mul_zero]
                rw [hpair, hdiag i0, hdiag j0, eval₂_one, eval₂_one, one_mul, mul_one, add_comm]
              obtain ⟨d', T', θ', Rx, Rz, hθ'0, hθ'mul, hθ'surj, hRx, hRz⟩ :=
                central_ext_step mulK invK hassoc (fun a => (hid a).1) (fun a => (hid a).2.1)
                  (fun a => (hid a).2.2.2) T θ hθ0 hθmul hθsurj (ρ i0 j0)
                  (hup0 i0 j0 (by change k < k + 1; omega)) 0 hadd_ρ
              classical
              let R' (i j : Fin N) : MvPoly (Fin d') F2 :=
                if i = i0 ∧ j = j0 then Rz else aeval Rx (R i j)
              have hcomp_R : ∀ (q : MvPoly (Fin d) F2) (w : Fin n → K2),
                  eval₂ ι (evalTuple θ' w) (aeval Rx q) = eval₂ ι (evalTuple θ w) q := by
                intro q w; rw [hRx w]; exact eval₂_iota_aeval Rx q (evalTuple θ' w)
              refine ⟨d', T', θ', R', hθ'0, hθ'mul, hθ'surj, fun i j hij w => ?_⟩
              by_cases heq : i = i0 ∧ j = j0
              · simp only [R', if_pos heq]; rw [heq.1, heq.2]; exact hRz w
              · simp only [R', if_neg heq, hcomp_R]; refine hR i j ⟨hij.1, ?_⟩ w
                rcases hij.2 with h1 | ⟨h1, h2⟩
                · exact Or.inl h1
                · right; refine ⟨h1, ?_⟩
                  have hne : i.1 ≠ k := fun hik =>
                    heq ⟨Fin.ext hik, Fin.ext (by change j.1 = k + 1; omega)⟩
                  omega
            · refine ⟨d, T, θ, R, hθ0, hθmul, hθsurj, fun i j hij w => ?_⟩
              refine hR i j ⟨hij.1, ?_⟩ w
              rcases hij.2 with h1 | ⟨h1, h2⟩
              · exact Or.inl h1
              · right; refine ⟨h1, ?_⟩; have := j.2; omega
        exact hbase idx hidx
      · have hgpos : 1 ≤ g := by omega
        have hstep : ∀ k : ℕ, k ≤ N → ∃ (d : ℕ) (T : StrictTower d) (θ : Fin d → MvPoly (Fin n) F2)
              (R : Fin N → Fin N → MvPoly (Fin d) F2),
              (∀ r, eval 0 (θ r) = 0) ∧
              (∀ a b, evalTuple θ (mulK a b) = towerMul T.psi (evalTuple θ a) (evalTuple θ b)) ∧
              Surjective (evalTuple θ) ∧
              (∀ i j : Fin N, before (g + 1) k i j → ∀ w, eval₂ ι w (ρ i j) =
                  eval₂ ι (evalTuple θ w) (R i j)) := by
          intro k
          induction k with
          | zero =>
            intro _; obtain ⟨d, T, θ, R, h1, h2, h3, hR⟩ := ihg N hgpos le_rfl
            refine ⟨d, T, θ, R, h1, h2, h3, fun i j hij w => hR i j ⟨hij.1, ?_⟩ w⟩
            rcases hij.2 with hlt | ⟨_, hlt⟩
            · by_cases hlt' : j.1 - i.1 < g
              · exact Or.inl hlt'
              · exact Or.inr ⟨by omega, i.2⟩
            · omega
          | succ k ihk =>
            intro hkN; obtain ⟨d, T, θ, R, hθ0, hθmul, hθsurj, hR⟩ := ihk (by omega)
            by_cases hjN : k + (g + 1) < N
            · let i0 : Fin N := ⟨k, by omega⟩
              let j0 : Fin N := ⟨k + (g + 1), hjN⟩
              classical
              let mid : Finset (Fin N) := univ.filter fun l => i0 < l ∧ l < j0
              let ψ : MvPoly (Fin d ⊕ Fin d) F2 := ∑ l ∈ mid, rename inl (R i0 l) *
                  rename inr (R l j0)
              have hadd_ρ : ∀ a b, eval₂ ι (mulK a b) (ρ i0 j0) =
                  eval₂ ι a (ρ i0 j0) + eval₂ ι b (ρ i0 j0) +
                    eval₂ ι (elim (evalTuple θ a) (evalTuple θ b)) ψ := by
                intro a b; have hm := congr_arg (fun A => A i0 j0) (hρmul a b)
                simp only [Matrix.of_apply, mul_apply] at hm; rw [hm]
                have hne : i0 ≠ j0 := fun h => by
                  have := congr_arg Fin.val h; simp [i0, j0] at this
                have hni : i0 ∉ mid := by simp [mid]
                have hnj : j0 ∉ mid := by simp [mid]
                have hsub : insert i0 (insert j0 mid) ⊆ univ := Finset.subset_univ _
                rw [← sum_subset hsub]
                · rw [sum_insert (by simp [hne, hni]), sum_insert hnj,
                    hdiag i0, hdiag j0, eval₂_one, eval₂_one,
                    one_mul, mul_one]
                  have hmid_eq : ∑ l ∈ mid, eval₂ ι a (ρ i0 l) * eval₂ ι b (ρ l j0) =
                      eval₂ ι (elim (evalTuple θ a) (evalTuple θ b)) ψ := by
                    simp only [ψ, eval₂_sum, eval₂_mul, eval₂_rename]
                    refine sum_congr rfl fun l hl => ?_
                    obtain ⟨hil, hlj⟩ := (mem_filter.mp hl).2
                    have hb1 : before (g + 1) k i0 l := ⟨hil, Or.inl (by
                        change l.1 - k < g + 1; change l.1 < k + (g + 1) at hlj; omega)⟩
                    have hb2 : before (g + 1) k l j0 := ⟨hlj, Or.inl (by
                        change k + (g + 1) - l.1 < g + 1; change k < l.1 at hil; omega)⟩
                    rw [hR i0 l hb1 a, hR l j0 hb2 b]; rfl
                  rw [hmid_eq]; abel
                · intro l _ hl; simp only [mem_insert, mid, mem_filter, mem_univ, true_and] at hl
                  by_cases hli : l < i0
                  · rw [hlow i0 l hli, eval₂_zero, zero_mul]
                  · have hlj : j0 < l := by
                      have h1 : l ≠ i0 := fun h => hl (Or.inl h)
                      have h2 : l ≠ j0 := fun h => hl (Or.inr (Or.inl h))
                      have h3 : ¬ (i0 < l ∧ l < j0) := fun h => hl (Or.inr (Or.inr h))
                      change k + (g + 1) < l.1
                      have hi0l : i0.1 < l.1 :=
                        lt_of_le_of_ne (not_lt.mp hli) (Fin.val_ne_of_ne h1.symm)
                      have hnlj : ¬ l.1 < j0.1 := fun h => h3 ⟨hi0l, h⟩
                      have hnelj : l.1 ≠ j0.1 := Fin.val_ne_of_ne h2
                      have hj0v : j0.1 = k + (g + 1) := rfl; omega
                    rw [hlow l j0 hlj, eval₂_zero, mul_zero]
              obtain ⟨d', T', θ', Rx, Rz, hθ'0, hθ'mul, hθ'surj, hRx, hRz⟩ :=
                central_ext_step mulK invK hassoc (fun a => (hid a).1) (fun a => (hid a).2.1)
                  (fun a => (hid a).2.2.2) T θ hθ0 hθmul hθsurj (ρ i0 j0)
                  (hup0 i0 j0 (by change k < k + (g + 1); omega)) ψ hadd_ρ
              let R' (i j : Fin N) : MvPoly (Fin d') F2 :=
                if i = i0 ∧ j = j0 then Rz else aeval Rx (R i j)
              have hcomp_R : ∀ (q : MvPoly (Fin d) F2) (w : Fin n → K2),
                  eval₂ ι (evalTuple θ' w) (aeval Rx q) = eval₂ ι (evalTuple θ w) q := by
                intro q w; rw [hRx w]; exact eval₂_iota_aeval Rx q (evalTuple θ' w)
              refine ⟨d', T', θ', R', hθ'0, hθ'mul, hθ'surj, fun i j hij w => ?_⟩
              by_cases heq : i = i0 ∧ j = j0
              · simp only [R', if_pos heq]; rw [heq.1, heq.2]; exact hRz w
              · simp only [R', if_neg heq, hcomp_R]; refine hR i j ⟨hij.1, ?_⟩ w
                rcases hij.2 with h1 | ⟨h1, h2⟩
                · exact Or.inl h1
                · right; refine ⟨h1, ?_⟩
                  have hne : i.1 ≠ k := fun hik =>
                    heq ⟨Fin.ext hik, Fin.ext (by change j.1 = k + (g + 1); omega)⟩
                  omega
            · refine ⟨d, T, θ, R, hθ0, hθmul, hθsurj, fun i j hij w => ?_⟩
              refine hR i j ⟨hij.1, ?_⟩ w
              rcases hij.2 with h1 | ⟨h1, h2⟩
              · exact Or.inl h1
              · right; refine ⟨h1, ?_⟩; have := j.2; omega
        exact hstep idx hidx
  obtain ⟨d, T, θ, R, _, hθmul, hθsurj, hR⟩ := step_all (N + 1) N (by omega) le_rfl
  -- Build exact `ZMod 2`-polynomial left inverse `S` of `θ` from `R` and `γ`.
  let Rfull (i j : Fin N) : MvPoly (Fin d) F2 := if i = j then 1 else if i < j then R i j else 0
  let S (s : Fin n) : MvPoly (Fin d) F2 := ∑ i : Fin N, ∑ j : Fin N, C (γ s i j) * Rfull i j
  have hSθ : ∀ w : Fin n → K2, evalTuple S (evalTuple θ w) = w := by
    intro w; ext s; rw [hrec w s]; simp only [evalTuple, S, eval₂_sum, eval₂_mul, eval₂_C]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    congr 1
    by_cases hij : i = j
    · subst hij; simp [Rfull, hdiag]
    · by_cases hlt : i < j
      · simp only [Rfull, if_neg hij, if_pos hlt]; exact (hR i j ⟨hlt, Or.inl (by omega)⟩ w).symm
      · have hgt : j < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij)
        simp [Rfull, if_neg hij, if_neg hlt, hlow i j hgt]
  -- Restrict `evalTuple θ : K2^n → K2^d` to a bijection `(Fin n → ZMod 2) ≃ TowerF2 T`.
  let θF2 (u : Fin n → F2) : Fin d → F2 := fun r => eval u (θ r)
  let SF2 (v : Fin d → F2) : Fin n → F2 := fun s => eval v (S s)
  have hθF2_iota : ∀ u, evalTuple θ (ι ∘ u) = ι ∘ θF2 u := by
    intro u; ext r; exact eval₂_iota_comp (θ r) u
  have hSF2_iota : ∀ v, evalTuple S (ι ∘ v) = ι ∘ SF2 v := by
    intro v; ext s; exact eval₂_iota_comp (S s) v
  have hleft : Function.LeftInverse SF2 θF2 := by
    intro u; ext s; apply ι.injective
    have := congr_fun (hSθ (ι ∘ u)) s
    rw [hθF2_iota, hSF2_iota] at this; exact this
  have hright : Function.RightInverse SF2 θF2 := by
    intro v; obtain ⟨w, hw⟩ := hθsurj (ι ∘ v)
    have hw_eq : w = ι ∘ SF2 v := by rw [← hSθ w, hw, hSF2_iota]
    ext r; apply ι.injective
    have : (ι ∘ θF2 (SF2 v)) r = (ι ∘ v) r := by rw [← hθF2_iota, ← hw_eq, hw]
    exact this
  let bijF2 : (Fin n → F2) ≃ (Fin d → F2) :=
    { toFun := θF2, invFun := SF2, left_inv := hleft, right_inv := hright }
  have hdn : d = n := by
    have hc := Fintype.card_congr bijF2
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin] at hc
    exact pow_right_injective (by norm_num) hc.symm
  subst hdn; refine ⟨T, ⟨?_⟩⟩
  refine
    { toFun := fun g => ⟨θF2 (e g)⟩, invFun := fun v => e.symm (SF2 v.val)
      left_inv := fun g => by simp [hleft (e g)]
      right_inv := fun v => by apply TowerF2.ext; ext r; simp [congr_fun (hright v.val) r]
      map_mul' := fun g₁ g₂ => ?_ }
  apply TowerF2.ext; ext r; apply ι.injective
  have hmul_iota : evalMul ι m (ι ∘ e g₁) (ι ∘ e g₂) = ι ∘ e (g₁ * g₂) := by
    ext s; rw [Function.comp_apply, he g₁ g₂]; simp only [evalMul]
    have hsum : elim (ι ∘ e g₁) (ι ∘ e g₂) =
        fun t => ι (elim (e g₁) (e g₂) t) := by ext t; cases t <;> rfl
    rw [hsum, eval₂_iota_comp]; rfl
  have hm := congr_fun (hθmul (ι ∘ e g₁) (ι ∘ e g₂)) r
  change evalTuple θ (evalMul ι m (ι ∘ e g₁) (ι ∘ e g₂)) r = _ at hm
  rw [hmul_iota, hθF2_iota, hθF2_iota, hθF2_iota, towerMul_iota] at hm; exact hm

end StrictTowerSection

/-! ### Section 4: The irreducible-curve obstruction in dimension `4` and main theorems -/

section Obstruction

/-- Equip `Fin 4 → K2` with the group structure of `T : StrictTower 4`. -/
private structure TowerK2 (T : StrictTower 4) where
  val : Fin 4 → K2

private lemma TowerK2.ext {T : StrictTower 4} {a b : TowerK2 T} (h : a.val = b.val) :
    a = b := by cases a; cases b; cases h; rfl

private noncomputable instance instGroupTowerK2 (T : StrictTower 4) : Group (TowerK2 T) where
  mul a b := ⟨towerMul T.psi a.val b.val⟩
  one := ⟨0⟩
  inv a := ⟨T.inv a.val⟩
  mul_assoc a b c := TowerK2.ext (T.assoc a.val b.val c.val)
  one_mul a := TowerK2.ext (T.zero_left a.val)
  mul_one a := TowerK2.ext (T.zero_right a.val)
  inv_mul_cancel a := TowerK2.ext (T.mul_inv_left a.val)

/-- Group commutator `[g, h] = g * h * g⁻¹ * h⁻¹`. -/
private def gcomm {G : Type} [Group G] (g h : G) : G := g * h * g⁻¹ * h⁻¹

private lemma gcomm_sq_left {G : Type} [Group G] (g h : G)
    (_hz : ∀ x : G, gcomm g (gcomm g h) * x = x * gcomm g (gcomm g h)) :
    gcomm (g * g) h = gcomm g (gcomm g h) * (gcomm g h * gcomm g h) := by
  set w := gcomm g h; have hconj1 : g * h * g⁻¹ = w * h := by simp [w, gcomm, mul_assoc]
  have hconj2 : g * w * g⁻¹ = gcomm g w * w := by simp [gcomm, mul_assoc]
  calc g * g * h * (g * g)⁻¹ * h⁻¹
      = g * (g * h * g⁻¹) * g⁻¹ * h⁻¹ := by group
    _ = (g * w * g⁻¹) * (g * h * g⁻¹) * h⁻¹ := by (conv_lhs => rw [hconj1]); group
    _ = gcomm g w * w * (w * h) * h⁻¹ := by rw [hconj1, hconj2]
    _ = gcomm g w * (w * w) := by group

/-- The embedding `TowerF2 T →* TowerK2 T`. -/
private noncomputable def embedF2 (T : StrictTower 4) : TowerF2 T →* TowerK2 T where
  toFun a := ⟨ι ∘ a.val⟩
  map_one' := TowerK2.ext (by ext r; exact map_zero ι)
  map_mul' a b := TowerK2.ext (towerMul_iota T a.val b.val).symm

private lemma embedF2_injective (T : StrictTower 4) : Injective (embedF2 T) := by
  have : Fact (Nat.Prime 2) := ⟨prime_two⟩
  intro a b h; apply TowerF2.ext; ext r; apply ι.injective
  exact congr_fun (congr_arg TowerK2.val h) r

private lemma tower4_mul_val (T : StrictTower 4) (a b : TowerK2 T) :
    (a * b).val = towerMul T.psi a.val b.val := rfl

private lemma tower4_one_val (T : StrictTower 4) : (1 : TowerK2 T).val = 0 := rfl

private lemma tower4_mul_coord0 (T : StrictTower 4) (a b : TowerK2 T) :
    (a * b).val 0 = a.val 0 + b.val 0 := by
  have h0 : eval₂ ι (elim (takeFin 0 a.val) (takeFin 0 b.val)) (T.psi 0) = 0 := by
    have : elim (takeFin 0 a.val) (takeFin 0 b.val) = elim (0 : Fin 0 → K2) (0 : Fin 0 → K2) := by
      ext s; cases s with | inl i => exact elim0 i | inr i => exact elim0 i
    rw [this]; exact T.psi_zero_left 0 0
  simp [tower4_mul_val, towerMul, h0]

private lemma tower4_inv_coord0 (T : StrictTower 4) (a : TowerK2 T) : a⁻¹.val 0 = a.val 0 := by
  have := tower4_mul_coord0 T a a⁻¹; rw [mul_inv_cancel, tower4_one_val, Pi.zero_apply] at this
  exact (k2_eq_of_add_eq_zero this.symm).symm

/-- Elements of `G₁ = {![0, 0, 0, t]}` are central in `TowerK2 T` and multiply additively. -/
private noncomputable def mkG1 (T : StrictTower 4) (t : K2) : TowerK2 T := ⟨![0, 0, 0, t]⟩

private lemma mkG1_mul_left (T : StrictTower 4) (t : K2) (g : TowerK2 T) :
    (mkG1 T t * g).val = ![g.val 0, g.val 1, g.val 2, t + g.val 3] := by
  ext r; have hzero : ∀ s : Fin 4, takeFin s (![0, 0, 0, t] : Fin 4 → K2) = 0 := by
    intro s; ext i
    have hi : i.1 < 3 := by have := s.2; have := i.2; omega
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨_ + 3, _⟩ => omega
  simp only [tower4_mul_val, towerMul, mkG1, hzero, T.psi_zero_left, add_zero]
  fin_cases r <;> simp

private lemma mkG1_mul_right (T : StrictTower 4) (g : TowerK2 T) (t : K2) :
    (g * mkG1 T t).val = ![g.val 0, g.val 1, g.val 2, g.val 3 + t] := by
  ext r; have hzero : ∀ s : Fin 4, takeFin s (![0, 0, 0, t] : Fin 4 → K2) = 0 := by
    intro s; ext i
    have hi : i.1 < 3 := by have := s.2; have := i.2; omega
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨_ + 3, _⟩ => omega
  simp only [tower4_mul_val, towerMul, mkG1, hzero, T.psi_zero_right, add_zero]
  fin_cases r <;> simp

private lemma mkG1_comm (T : StrictTower 4) (t : K2) (g : TowerK2 T) :
    mkG1 T t * g = g * mkG1 T t :=
  TowerK2.ext (by rw [mkG1_mul_left, mkG1_mul_right, add_comm t])

private lemma mkG1_add (T : StrictTower 4) (s t : K2) : mkG1 T s * mkG1 T t = mkG1 T (s + t) :=
  TowerK2.ext (by rw [mkG1_mul_left]; rfl)

private lemma eq_mkG1_of_coords {T : StrictTower 4} {g : TowerK2 T}
    (h0 : g.val 0 = 0) (h1 : g.val 1 = 0) (h2 : g.val 2 = 0) :
    g = mkG1 T (g.val 3) :=
  TowerK2.ext (by ext r; fin_cases r <;> simp [mkG1, h0, h1, h2])

/-- Elements of `G₂ = {x | x 0 = 0 ∧ x 1 = 0}` form a normal subgroup with `[G, G₂] ⊆ G₁`. -/
private def inG2 {T : StrictTower 4} (g : TowerK2 T) : Prop := g.val 0 = 0 ∧ g.val 1 = 0

private lemma mul_inG2_left {T : StrictTower 4} {h : TowerK2 T} (hh : inG2 h) (g : TowerK2 T) :
    (h * g).val 0 = g.val 0 ∧ (h * g).val 1 = g.val 1 ∧ (h * g).val 2 = h.val 2 + g.val 2 := by
  have ht1 : takeFin 1 h.val = 0 := by ext i; fin_cases i; exact hh.1
  have ht2 : takeFin 2 h.val = 0 := by
    ext i; fin_cases i
    · exact hh.1
    · exact hh.2
  refine ⟨by rw [tower4_mul_coord0, hh.1, zero_add], ?_, ?_⟩
  · simp [tower4_mul_val, towerMul, hh.2, ht1, T.psi_zero_left]
  · simp [tower4_mul_val, towerMul, ht2, T.psi_zero_left]

private lemma mul_inG2_right {T : StrictTower 4} (g : TowerK2 T) {h : TowerK2 T} (hh : inG2 h) :
    (g * h).val 0 = g.val 0 ∧ (g * h).val 1 = g.val 1 ∧ (g * h).val 2 = g.val 2 + h.val 2 := by
  have ht1 : takeFin 1 h.val = 0 := by ext i; fin_cases i; exact hh.1
  have ht2 : takeFin 2 h.val = 0 := by
    ext i; fin_cases i
    · exact hh.1
    · exact hh.2
  refine ⟨by rw [tower4_mul_coord0, hh.1, add_zero], ?_, ?_⟩
  · simp [tower4_mul_val, towerMul, hh.2, ht1, T.psi_zero_right]
  · simp [tower4_mul_val, towerMul, ht2, T.psi_zero_right]

private lemma inG2_mul {T : StrictTower 4} {a b : TowerK2 T} (ha : inG2 a) (hb : inG2 b) :
    inG2 (a * b) :=
  ⟨(mul_inG2_left ha b).1.trans hb.1, (mul_inG2_left ha b).2.1.trans hb.2⟩

private lemma inG2_inv {T : StrictTower 4} {h : TowerK2 T} (hh : inG2 h) : inG2 h⁻¹ := by
  have hm := mul_inG2_left hh h⁻¹
  rw [mul_inv_cancel, tower4_one_val] at hm; exact ⟨hm.1.symm, hm.2.1.symm⟩

private lemma inv_coord2_of_inG2 {T : StrictTower 4} {h : TowerK2 T} (hh : inG2 h) :
    h⁻¹.val 2 = h.val 2 := by
  have hm := (mul_inG2_left hh h⁻¹).2.2; rw [mul_inv_cancel, tower4_one_val, Pi.zero_apply] at hm
  exact (k2_eq_of_add_eq_zero hm.symm).symm

private lemma gcomm_inG2_eq_mkG1 {T : StrictTower 4} (g : TowerK2 T) {h : TowerK2 T}
    (hh : inG2 h) : gcomm g h = mkG1 T ((gcomm g h).val 3) := by
  have h1 := mul_inG2_right g hh
  have h2 : (g * h * g⁻¹).val 0 = 0 ∧ (g * h * g⁻¹).val 1 = 0 ∧ (g * h * g⁻¹).val 2 = h.val 2 := by
    have hgi := T.mul_inv_right g.val
    have ht1 : takeFin 1 (g * h).val = takeFin 1 g.val := by ext i; fin_cases i; exact h1.1
    have ht2 : takeFin 2 (g * h).val = takeFin 2 g.val := by
      ext i; fin_cases i
      · exact h1.1
      · exact h1.2.1
    have hgi' : towerMul T.psi g.val g⁻¹.val = 0 := hgi; refine ⟨?_, ?_, ?_⟩
    · rw [tower4_mul_coord0, h1.1, ← tower4_mul_coord0, mul_inv_cancel]; rfl
    · have h0 := congr_fun hgi' 1
      change (g * h).val 1 + g⁻¹.val 1 + eval₂ ι (elim (takeFin 1 (g * h).val) (takeFin 1 g⁻¹.val))
          (T.psi 1) = 0
      rw [h1.2.1, ht1]; exact h0
    · have h0 := congr_fun hgi' 2; simp only [towerMul, Pi.zero_apply] at h0
      change (g * h).val 2 + g⁻¹.val 2 + eval₂ ι (elim (takeFin 2 (g * h).val) (takeFin 2 g⁻¹.val))
          (T.psi 2) = h.val 2
      rw [h1.2.2, ht2]; set p2 := eval₂ ι (elim (takeFin 2 g.val) (takeFin 2 g⁻¹.val)) (T.psi 2)
      calc g.val 2 + h.val 2 + g⁻¹.val 2 + p2 = h.val 2 + (g.val 2 + g⁻¹.val 2 + p2) := by abel
        _ = h.val 2 := by rw [h0, add_zero]
  have h3 := mul_inG2_right (g * h * g⁻¹) (inG2_inv hh)
  apply eq_mkG1_of_coords (h3.1.trans h2.1) (h3.2.1.trans h2.2.1)
  rw [h3.2.2, h2.2.2, inv_coord2_of_inG2 hh, k2_add_self]

private lemma gcomm_inG2_central {T : StrictTower 4} (g : TowerK2 T) {h : TowerK2 T}
    (hh : inG2 h) (x : TowerK2 T) : gcomm g h * x = x * gcomm g h := by
  rw [gcomm_inG2_eq_mkG1 g hh]; exact mkG1_comm T _ x

private lemma gcomm_inG2_mul_left {T : StrictTower 4} (g₁ g₂ : TowerK2 T) {h : TowerK2 T}
    (hh : inG2 h) : gcomm (g₁ * g₂) h = gcomm g₁ h * gcomm g₂ h := by
  have hc1 : g₂ * h * g₂⁻¹ = gcomm g₂ h * h := by simp [gcomm, mul_assoc]
  have hz := gcomm_inG2_central g₂ hh g₁; have hzc : g₁ * gcomm g₂ h * g₁⁻¹ = gcomm g₂ h := by
    rw [← hz, mul_assoc, mul_inv_cancel, mul_one]
  calc g₁ * g₂ * h * (g₁ * g₂)⁻¹ * h⁻¹
      = g₁ * (g₂ * h * g₂⁻¹) * g₁⁻¹ * h⁻¹ := by group
    _ = (g₁ * gcomm g₂ h * g₁⁻¹) * (g₁ * h * g₁⁻¹ * h⁻¹) := by rw [hc1]; group
    _ = gcomm g₂ h * gcomm g₁ h := by rw [hzc]; rfl
    _ = gcomm g₁ h * gcomm g₂ h := gcomm_inG2_central g₂ hh _

/-- Shearing coordinate `1` of a `StrictTower 4` by a polynomial `h(x 0)` with `h(0) = 0` yields a
new `StrictTower 4` with isomorphic `TowerF2` group and `psi 1` shifted by `gaCob h`. -/
private lemma shear_coord1 (T : StrictTower 4) (h : F2[X]) (hh0 : h.eval 0 = 0) :
    ∃ T' : StrictTower 4, Nonempty (TowerF2 T ≃* TowerF2 T') ∧
      ∀ u v : K2, eval₂ ι (elim ![u] ![v]) (T'.psi 1) = eval₂ ι (elim ![u] ![v]) (T.psi 1) +
          eval₂ ι ![u, v] (gaCob h) := by
  have hh0K : Polynomial.eval₂ ι 0 h = 0 := by
    have h1 := congr_arg ι hh0
    rwa [Polynomial.eval, Polynomial.hom_eval₂, RingHom.comp_id, map_zero] at h1
  let sh (x : Fin 4 → K2) : Fin 4 → K2 := ![x 0, x 1 + Polynomial.eval₂ ι (x 0) h, x 2, x 3]
  have hsh_inv : ∀ x, sh (sh x) = x := by
    intro x; ext r; fin_cases r <;> simp [sh, add_assoc, k2_add_self]
  have hsh0 : sh 0 = 0 := by ext r; fin_cases r <;> simp [sh, hh0K]
  let shPoly {m : ℕ} (r : Fin m) : Fin r.1 ⊕ Fin r.1 → MvPoly (Fin r.1 ⊕ Fin r.1) F2 :=
    fun s => match s with
      | inl i =>
        if i.1 = 1 then
          if h0 : 0 < r.1 then
            X (inl i) + Polynomial.aeval (X (inl ⟨0, h0⟩)) h
          else X (inl i)
        else X (inl i)
      | inr i =>
        if i.1 = 1 then
          if h0 : 0 < r.1 then
            X (inr i) + Polynomial.aeval (X (inr ⟨0, h0⟩)) h
          else X (inr i)
        else X (inr i)
  have hshPoly_ev : ∀ (r : Fin 4) (q : MvPoly (Fin r.1 ⊕ Fin r.1) F2) (x y : Fin 4 → K2),
      eval₂ ι (elim (takeFin r x) (takeFin r y))
        (aeval (shPoly r) q) =
      eval₂ ι (elim (takeFin r (sh x)) (takeFin r (sh y))) q := by
    intro r q x y
    have hpe : ∀ (z : MvPoly (Fin r.1 ⊕ Fin r.1) F2),
        eval₂ ι (elim (takeFin r x) (takeFin r y)) (Polynomial.aeval z h) = Polynomial.eval₂ ι
            (eval₂ ι (elim (takeFin r x) (takeFin r y)) z) h := by
      intro z; rw [Polynomial.aeval_def, eval₂_eq_sum, eval₂_eq_sum]
      simp [sum_def, eval₂_sum, eval₂_mul, eval₂_pow, eval₂_C]
    induction q using MvPolynomial.induction_on with
    | C c => simp
    | add a b ha hb => simp [-MvPolynomial.aeval_eq_bind₁, map_add, eval₂_add, ha, hb]
    | mul_X a s ha =>
      simp only [map_mul, eval₂_mul, ha, aeval_X, eval₂_X]; congr 1
      cases s with
      | inl i =>
        by_cases hi : i.1 = 1
        · have h0 : 0 < r.1 := by have := i.2; omega
          simp only [shPoly, if_pos hi, dif_pos h0, eval₂_add, hpe, eval₂_X, Sum.elim_inl, takeFin]
          have h1 : (⟨i.1, i.2.trans r.2⟩ : Fin 4) = 1 := Fin.ext hi
          rw [h1]; rfl
        · simp only [shPoly, if_neg hi, eval₂_X, Sum.elim_inl, takeFin]
          have : i.1 = 0 ∨ i.1 = 2 := by have := i.2; have := r.2; omega
          rcases this with hz | h2
          · have he : (⟨i.1, i.2.trans r.2⟩ : Fin 4) = 0 := Fin.ext hz
            rw [he]; rfl
          · have he : (⟨i.1, i.2.trans r.2⟩ : Fin 4) = 2 := Fin.ext h2
            rw [he]; rfl
      | inr i =>
        by_cases hi : i.1 = 1
        · have h0 : 0 < r.1 := by have := i.2; omega
          simp only [shPoly, if_pos hi, dif_pos h0, eval₂_add, hpe, eval₂_X, Sum.elim_inr, takeFin]
          have h1 : (⟨i.1, i.2.trans r.2⟩ : Fin 4) = 1 := Fin.ext hi
          rw [h1]; rfl
        · simp only [shPoly, if_neg hi, eval₂_X, Sum.elim_inr, takeFin]
          have : i.1 = 0 ∨ i.1 = 2 := by have := i.2; have := r.2; omega
          rcases this with hz | h2
          · have he : (⟨i.1, i.2.trans r.2⟩ : Fin 4) = 0 := Fin.ext hz
            rw [he]; rfl
          · have he : (⟨i.1, i.2.trans r.2⟩ : Fin 4) = 2 := Fin.ext h2
            rw [he]; rfl
  let cob1 : MvPoly (Fin (1 : Fin 4).1 ⊕ Fin (1 : Fin 4).1) F2 :=
    aeval ![X (inl ⟨0, Nat.zero_lt_one⟩), X (inr ⟨0, Nat.zero_lt_one⟩)] (gaCob h)
  have hcob1_ev : ∀ u v : K2, eval₂ ι (elim ![u] ![v]) cob1 = eval₂ ι ![u, v] (gaCob h) := by
    intro u v; simp only [cob1, eval₂_iota_aeval]
    congr 1; ext i; fin_cases i <;> simp
  let psi' : (r : Fin 4) → MvPoly (Fin r.1 ⊕ Fin r.1) F2 := fun r =>
    if hr : r = 1 then hr ▸ (aeval (shPoly 1) (T.psi 1) + cob1)
    else aeval (shPoly r) (T.psi r)
  have hconj : ∀ x y : Fin 4 → K2, towerMul psi' x y = sh (towerMul T.psi (sh x) (sh y)) := by
    intro x y; ext r
    fin_cases r
    · have h0 : towerMul T.psi (sh x) (sh y) 0 = x 0 + y 0 := tower4_mul_coord0 T ⟨sh x⟩ ⟨sh y⟩
      have h01 : (0 : Fin 4) ≠ 1 := fun h => nomatch h
      change x 0 + y 0 + eval₂ ι (elim (takeFin 0 x) (takeFin 0 y))
        (psi' 0) = sh (towerMul T.psi (sh x) (sh y)) 0
      simp only [psi', dif_neg h01, hshPoly_ev, sh, cons_val_zero, h0]
      have : elim (takeFin 0 (sh x)) (takeFin 0 (sh y)) =
          elim (0 : Fin 0 → K2) (0 : Fin 0 → K2) := by
        ext s; cases s with | inl i => exact elim0 i | inr i => exact elim0 i
      rw [this, T.psi_zero_left 0 0, add_zero]
    · have h0 : towerMul T.psi (sh x) (sh y) 0 = x 0 + y 0 := tower4_mul_coord0 T ⟨sh x⟩ ⟨sh y⟩
      have hpsi1 : psi' 1 = aeval (shPoly 1) (T.psi 1) + cob1 := dif_pos rfl
      change x 1 + y 1 + eval₂ ι (elim (takeFin 1 x) (takeFin 1 y))
        (psi' 1) = sh (towerMul T.psi (sh x) (sh y)) 1
      rw [hpsi1, eval₂_add, hshPoly_ev]; simp only [sh, cons_val_one, towerMul, cons_val_zero]
      have h0e : eval₂ ι (elim (takeFin 0 (sh x)) (takeFin 0 (sh y))) (T.psi 0) = 0 := by
        convert T.psi_zero_left 0 0 using 2; ext s
        cases s with | inl i => exact elim0 i | inr i => exact elim0 i
      rw [h0e, add_zero]
      have htf : ∀ z : Fin 4 → K2, takeFin 1 z = ![z 0] := fun z => by ext i; fin_cases i; rfl
      rw [htf x, htf y, hcob1_ev, eval₂_gaCob]; set hx := Polynomial.eval₂ ι (x 0) h
      set hy := Polynomial.eval₂ ι (y 0) h; set hxy := Polynomial.eval₂ ι (x 0 + y 0) h
      set p1 := eval₂ ι (elim (takeFin 1 (sh x)) (takeFin 1 (sh y))) (T.psi 1)
      apply k2_eq_of_add_eq_zero
      calc x 1 + y 1 + (p1 + (hxy + hx + hy)) + (x 1 + hx + (y 1 + hy) + p1 + hxy)
          = (x 1 + x 1) + (y 1 + y 1) + (p1 + p1) + (hxy + hxy) + (hx + hx) + (hy + hy) := by abel
        _ = 0 := by simp only [k2_add_self, add_zero]
    · have h21 : (2 : Fin 4) ≠ 1 := fun h => nomatch h
      simp [-MvPolynomial.aeval_eq_bind₁, psi', dif_neg h21, towerMul, hshPoly_ev, sh]
    · have h31 : (3 : Fin 4) ≠ 1 := fun h => nomatch h
      simp [-MvPolynomial.aeval_eq_bind₁, psi', dif_neg h31, towerMul, hshPoly_ev, sh]
  let T' : StrictTower 4 :=
    { psi := psi'
      assoc := fun x y z => by simp only [hconj, hsh_inv, T.assoc]
      zero_left := fun x => by rw [hconj, hsh0, T.zero_left, hsh_inv]
      zero_right := fun x => by rw [hconj, hsh0, T.zero_right, hsh_inv] }
  let shF2 (u : Fin 4 → F2) : Fin 4 → F2 := ![u 0, u 1 + h.eval (u 0), u 2, u 3]
  have hshF2_iota : ∀ u, ι ∘ shF2 u = sh (ι ∘ u) := by
    intro u; ext r; have hpe : ι (h.eval (u 0)) = Polynomial.eval₂ ι (ι (u 0)) h := by
      rw [Polynomial.eval, Polynomial.hom_eval₂, RingHom.comp_id]
    fin_cases r
    · rfl
    · change ι (u 1 + h.eval (u 0)) = ι (u 1) + Polynomial.eval₂ ι (ι (u 0)) h; rw [map_add, hpe]
    · rfl
    · rfl
  have hshF2_inv : ∀ u, shF2 (shF2 u) = u := by
    intro u; ext r; fin_cases r <;> simp [shF2, add_assoc, zmod2_add_self]
  have : Fact (Nat.Prime 2) := ⟨prime_two⟩
  refine ⟨T', ⟨
  { toFun := fun a => ⟨shF2 a.val⟩, invFun := fun b => ⟨shF2 b.val⟩
    left_inv := fun a => TowerF2.ext (hshF2_inv a.val)
    right_inv := fun b => TowerF2.ext (hshF2_inv b.val)
    map_mul' := fun a b => by
      apply TowerF2.ext; ext r; apply ι.injective
      have hm : (ι ∘ towerMulF2 T'.psi (shF2 a.val) (shF2 b.val)) r =
          (ι ∘ shF2 (towerMulF2 T.psi a.val b.val)) r := by
        rw [← towerMul_iota T', hshF2_iota, hshF2_iota, hconj, hsh_inv, hsh_inv,
          towerMul_iota T, hshF2_iota]
      exact hm.symm }⟩, ?_⟩
  intro u v
  have hpsi1 : T'.psi 1 = aeval (shPoly 1) (T.psi 1) + cob1 := show psi' 1 = _ from dif_pos rfl
  rw [hpsi1, eval₂_add, hcob1_ev]; congr 1
  have h1 := hshPoly_ev 1 (T.psi 1) ![u, 0, 0, 0] ![v, 0, 0, 0]
  have ht : ∀ w : K2, takeFin 1 (![w, 0, 0, 0] : Fin 4 → K2) = ![w] :=
    fun _ => by ext i; fin_cases i; rfl
  have hts : ∀ w : K2, takeFin 1 (sh ![w, 0, 0, 0]) = ![w] := fun _ => by ext i; fin_cases i; rfl
  simpa only [ht, hts] using h1

/-- Auxiliary plane-curve lemma: the zero locus in `K2^2` of any irreducible polynomial in
`MvPolynomial (Fin 2) K2` is infinite. -/
private lemma infinite_zeroLocus_irreducible (P : MvPoly (Fin 2) K2) (hP : Irreducible P) :
    {p : Fin 2 → K2 | eval p P = 0}.Infinite := by
  have : Fact (Nat.Prime 2) := ⟨prime_two⟩; have : Infinite K2 := infinite_K2
  have hnonconst : ∃ i : Fin 2, 0 < MvPolynomial.degreeOf i P := by
    by_contra hall; have htd : P.totalDegree = 0 := by
      rw [totalDegree]; refine Finset.sup_eq_zero.mpr fun μ hμ => ?_
      have h0 : μ 0 = 0 := by
        by_contra hne
        apply hall ⟨0, lt_of_lt_of_le (Nat.pos_of_ne_zero hne) ?_⟩
        rw [MvPolynomial.degreeOf_eq_sup]; exact le_sup (f := fun s : Fin 2 →₀ ℕ => s 0) hμ
      have h1 : μ 1 = 0 := by
        by_contra hne
        apply hall ⟨1, lt_of_lt_of_le (Nat.pos_of_ne_zero hne) ?_⟩
        rw [MvPolynomial.degreeOf_eq_sup]; exact le_sup (f := fun s : Fin 2 →₀ ℕ => s 1) hμ
      simp [sum_fintype, sum_univ_two, h0, h1]
    rw [totalDegree_eq_zero_iff_eq_C.mp htd] at hP
    have hc : coeff 0 P ≠ 0 := fun hz => hP.ne_zero (by simp [hz])
    exact hP.not_isUnit (IsUnit.map C (Ne.isUnit hc))
  have axis_case : ∀ Q : MvPoly (Fin 2) K2, 0 < MvPolynomial.degreeOf 1 Q →
      {p : Fin 2 → K2 | eval p Q = 0}.Infinite := by
    intro Q hdeg; let F : Polynomial (K2[X]) := aeval ![Polynomial.C Polynomial.X, Polynomial.X] Q
    have hF_ev : ∀ u v : K2, (F.map (Polynomial.evalRingHom u)).eval v = eval ![u, v] Q := by
      have hgen : ∀ (R : MvPoly (Fin 2) K2) (u v : K2),
          ((aeval ![(Polynomial.C Polynomial.X : Polynomial (K2[X])),
            Polynomial.X] R).map (Polynomial.evalRingHom u)).eval v =
            eval ![u, v] R := fun R u v => by
        induction R using MvPolynomial.induction_on with
        | C c => simp
        | add a b ha hb => simp [map_add, Polynomial.map_add, ha, hb]
        | mul_X a i ha =>
          simp only [map_mul, Polynomial.map_mul, eval_mul, ha, aeval_X, eval_X]
          fin_cases i <;> simp
      exact hgen Q
    have hF_coeff : ∀ (j k : ℕ), (F.coeff k).coeff j = coeff (single 0 j + single 1 k) Q := by
      intro j k
      have hmon : ∀ μ : Fin 2 →₀ ℕ, (aeval ![(Polynomial.C Polynomial.X : Polynomial (K2[X])),
            Polynomial.X] (monomial μ (coeff μ Q))).coeff k =
          if μ 1 = k then Polynomial.monomial (μ 0) (coeff μ Q) else 0 := fun μ => by
        rw [aeval_monomial,
          Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
          prod_univ_two]
        have h0 : (![(Polynomial.C Polynomial.X : Polynomial (K2[X])), Polynomial.X]
            (0 : Fin 2)) = Polynomial.C Polynomial.X := rfl
        have h1 : (![(Polynomial.C Polynomial.X : Polynomial (K2[X])), Polynomial.X]
            (1 : Fin 2)) = Polynomial.X := rfl
        have halg : (algebraMap K2 (Polynomial (K2[X]))) (coeff μ Q) =
            Polynomial.C (Polynomial.C (coeff μ Q)) := rfl
        rw [h0, h1, ← map_pow, halg, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul, coeff_X_pow]
        by_cases h : μ 1 = k
        · rw [if_pos h, if_pos h.symm, mul_one, C_mul_X_pow_eq_monomial]
        · rw [if_neg h, if_neg (Ne.symm h), mul_zero]
      have hFsum : F = ∑ μ ∈ Q.support, aeval ![(Polynomial.C Polynomial.X : Polynomial (K2[X])),
            Polynomial.X] (monomial μ (coeff μ Q)) := by
        change aeval _ Q = _
        conv_lhs => rw [Q.as_sum]
        exact map_sum _ _ _
      rw [hFsum, finsetSum_coeff]
      simp_rw [hmon]
      rw [finsetSum_coeff]
      set ν := single (0 : Fin 2) j + single 1 k
      by_cases hν : ν ∈ Q.support
      · rw [sum_eq_single ν]
        · simp [ν]
        · intro μ _ hμ
          split_ifs with h1
          · rw [Polynomial.coeff_monomial, if_neg]
            intro h0; apply hμ; ext t; fin_cases t <;> simp [ν, h0, h1]
          · simp
        · intro hn; exact (hn hν).elim
      · rw [notMem_support_iff.mp hν]; refine sum_eq_zero fun μ hμ => ?_
        split_ifs with h1
        · rw [Polynomial.coeff_monomial, if_neg]
          intro h0; apply hν; convert hμ using 1; ext t; fin_cases t <;> simp [ν, h0, h1]
        · simp
    have hFdeg_pos : 0 < F.natDegree := by
      rw [MvPolynomial.degreeOf_eq_sup] at hdeg
      obtain ⟨μ, hμ, hμpos⟩ : ∃ μ ∈ Q.support, 0 < μ 1 := by
        by_contra hall
        have : Q.support.sup (fun s => s 1) = 0 :=
          Finset.sup_eq_zero.mpr fun s hs => by by_contra hne; exact hall ⟨s, hs, by omega⟩
        omega
      refine lt_of_lt_of_le hμpos (Polynomial.le_natDegree_of_ne_zero fun hz => ?_)
      have hc := congr_arg (fun p => p.coeff (μ 0)) hz; rw [hF_coeff, Polynomial.coeff_zero] at hc
      have hmu : single (0 : Fin 2) (μ 0) + single 1 (μ 1) = μ := by ext t; fin_cases t <;> simp
      rw [hmu] at hc; exact mem_support_iff.mp hμ hc
    have hFne : F ≠ 0 := fun hz => by rw [hz] at hFdeg_pos; simp at hFdeg_pos
    let L : K2[X] := F.leadingCoeff; have hLne : L ≠ 0 := leadingCoeff_ne_zero.mpr hFne
    classical
    have hUinf : {u : K2 | L.eval u ≠ 0}.Infinite := by
      intro hfin
      have huniv : (Set.univ : Set K2) ⊆ {u | L.eval u ≠ 0} ∪ (L.roots.toFinset : Set K2) := by
        intro u _
        by_cases hu : L.eval u = 0
        · exact Or.inr (Multiset.mem_toFinset.mpr ((mem_roots hLne).mpr hu))
        · exact Or.inl hu
      exact Set.infinite_univ ((hfin.union L.roots.toFinset.finite_toSet).subset huniv)
    have hroot : ∀ u : {u : K2 | L.eval u ≠ 0}, ∃ v : K2, eval ![u.1, v] Q = 0 := by
      intro ⟨u, hu⟩; let q : K2[X] := F.map (Polynomial.evalRingHom u)
      have hqd : q.natDegree = F.natDegree := Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hu
      have hqne : q ≠ 0 := fun hz => by rw [hz, Polynomial.natDegree_zero] at hqd; omega
      have hqpos : 0 < q.degree := by rw [degree_eq_natDegree hqne, hqd]; exact_mod_cast hFdeg_pos
      obtain ⟨v, hv⟩ := IsAlgClosed.exists_root q hqpos.ne'; exact ⟨v, by rw [← hF_ev]; exact hv⟩
    choose v hv using hroot
    have : Infinite {u : K2 | L.eval u ≠ 0} := hUinf.to_subtype
    exact Set.infinite_of_injective_forall_mem
      (f := fun u : {u : K2 | L.eval u ≠ 0} => (![u.1, v u] : Fin 2 → K2))
      (fun u₁ u₂ h => Subtype.ext (congr_fun h 0))
      (fun u => hv u)
  obtain ⟨i, hi⟩ := hnonconst; fin_cases i
  · let Q := rename (Equiv.swap (0 : Fin 2) 1) P
    have hQd : 0 < MvPolynomial.degreeOf 1 Q := by
      rw [MvPolynomial.degreeOf_eq_sup] at hi ⊢
      obtain ⟨μ, hμ, hμpos⟩ : ∃ μ ∈ P.support, 0 < μ 0 := by
        by_contra hall
        have hz : P.support.sup (fun s => s 0) = 0 :=
          Finset.sup_eq_zero.mpr fun s hs => by by_contra hne; exact hall ⟨s, hs, by omega⟩
        exact (lt_irrefl 0 (hz ▸ hi)).elim
      let ν := μ.mapDomain (Equiv.swap (0 : Fin 2) 1)
      have hν : ν ∈ Q.support := by
        rw [mem_support_iff]
        simpa [Q, ν, MvPolynomial.coeff_rename_mapDomain _ (Equiv.swap (0 : Fin 2) 1).injective]
          using mem_support_iff.mp hμ
      have hν1 : ν 1 = μ 0 := by
        change (μ.mapDomain (Equiv.swap (0 : Fin 2) 1)) (Equiv.swap (0 : Fin 2) 1 0) = μ 0
        exact Finsupp.mapDomain_apply (Equiv.swap (0 : Fin 2) 1).injective μ 0
      exact lt_of_lt_of_le (hν1 ▸ hμpos) (le_sup (f := fun s : Fin 2 →₀ ℕ => s 1) hν)
    have hinf := axis_case Q hQd
    refine Set.Infinite.of_image (fun p : Fin 2 → K2 => ![p 1, p 0]) (hinf.mono ?_)
    intro q hq; refine ⟨![q 1, q 0], ?_, by ext t; fin_cases t <;> rfl⟩
    change eval q Q = 0 at hq; rw [MvPolynomial.eval_rename] at hq
    have hv : (![q 1, q 0] : Fin 2 → K2) = q ∘ Equiv.swap (0 : Fin 2) 1 := by
      ext t; fin_cases t <;> rfl
    change eval ![q 1, q 0] P = 0; rwa [hv]
  · exact axis_case P hi

/-- Non-abelian quotient branch 1 (`∃ v₀, φ₁ 1 v₀ ≠ 0`) for `strictTower4_class3_false`. -/
private lemma strictTower4_nonabelian_b1_false (T : StrictTower 4)
    (S : Finset (ℕ × ℕ)) (hSeven : (S.card : F2) = 0)
    (hψ1 : ∀ u v : K2, eval₂ ι (elim ![u] ![v]) (T.psi 1) = ∑ p ∈ S, u ^ (2 ^ p.1) * v ^ (2 ^ p.2))
    (hψ1_f2 : ∀ u v : K2, IsF2 u → IsF2 v → eval₂ ι (elim ![u] ![v]) (T.psi 1) =
        ι (S.card : F2) * u * v)
    (hf1_eq : eval₂ ι (elim ![0, 0, 1] ![0, 0, 1]) (T.psi 3) = 1)
    (hB01 : eval₂ ι (elim ![0, 1] ![1, 0]) (T.psi 2) +
      eval₂ ι (elim ![1, 0] ![0, 1]) (T.psi 2) = 1)
    (hβ_homR : ∀ (t : K2) (p q : Fin 2 → K2),
      let ψ₂ev (x y : Fin 2 → K2) : K2 := eval₂ ι (elim x y) (T.psi 2)
      let Bform (x y : Fin 2 → K2) : K2 := ψ₂ev x y + ψ₂ev y x
      let qMul (x y : Fin 2 → K2) : Fin 2 → K2 :=
        ![x 0 + y 0, x 1 + y 1 + ∑ s ∈ S, (x 0) ^ (2 ^ s.1) * (y 0) ^ (2 ^ s.2)]
      Bform ![0, t] (qMul p q) = Bform ![0, t] p + Bform ![0, t] q)
    (hβ_center : ∀ t s : K2, eval₂ ι (elim ![0, t] ![0, s]) (T.psi 2) +
        eval₂ ι (elim ![0, s] ![0, t]) (T.psi 2) = 0)
    (hφ₁_surj : ∀ s : K2, ∃ u v : K2,
      ∑ p ∈ S, (u ^ (2 ^ p.1) * v ^ (2 ^ p.2) + v ^ (2 ^ p.1) * u ^ (2 ^ p.2)) = s)
    (M : ℕ) (A : ℕ → F2[X])
    (hγ_dec : ∀ t w : K2, eval₂ ι (elim ![0, t] ![w, 0]) (T.psi 2) +
        eval₂ ι (elim ![w, 0] ![0, t]) (T.psi 2) =
      ∑ j ∈ range M, evalAdd (A j) t * w ^ (2 ^ j))
    (hφ1_one : ∃ v₀ : K2, ∑ p ∈ S, ((1 : K2) ^ (2 ^ p.1) * v₀ ^ (2 ^ p.2) +
        v₀ ^ (2 ^ p.1) * (1 : K2) ^ (2 ^ p.2)) ≠ 0) : False := by
  have : Fact (Nat.Prime 2) := ⟨prime_two⟩; have : CharP K2 2 := charP_K2
  let ψ₂ev (p q : Fin 2 → K2) : K2 := eval₂ ι (elim p q) (T.psi 2)
  let Bform (p q : Fin 2 → K2) : K2 := ψ₂ev p q + ψ₂ev q p
  let qMul (p q : Fin 2 → K2) : Fin 2 → K2 :=
    ![p 0 + q 0, p 1 + q 1 + ∑ s ∈ S, (p 0) ^ (2 ^ s.1) * (q 0) ^ (2 ^ s.2)]
  let φ₁ (u v : K2) : K2 :=
    ∑ p ∈ S, (u ^ (2 ^ p.1) * v ^ (2 ^ p.2) + v ^ (2 ^ p.1) * u ^ (2 ^ p.2))
  have hψ₂_zL : ∀ q, ψ₂ev 0 q = 0 := T.psi_zero_left 2
  have hψ₂_zR : ∀ p, ψ₂ev p 0 = 0 := T.psi_zero_right 2
  have hqMul_center : ∀ (t : K2) (p : Fin 2 → K2),
      qMul ![0, t] p = ![p 0, t + p 1] ∧ qMul p ![0, t] = ![p 0, p 1 + t] := fun t p =>
    ⟨by simp [qMul], by simp [qMul]⟩
  have hB01 : Bform ![0, 1] ![1, 0] = 1 := hB01
  have hβ_center : ∀ t s : K2, Bform ![0, t] ![0, s] = 0 := hβ_center
  have hβ_homR : ∀ (t : K2) (p q : Fin 2 → K2),
      Bform ![0, t] (qMul p q) = Bform ![0, t] p + Bform ![0, t] q := hβ_homR
  have hγ_dec : ∀ t w : K2, Bform ![0, t] ![w, 0] =
      ∑ j ∈ range M, evalAdd (A j) t * w ^ (2 ^ j) := hγ_dec
  have hz0 : ∀ x : K2, ∑ s ∈ S, (0 : K2) ^ (2 ^ s.1) * x ^ (2 ^ s.2) = 0 := fun x =>
    sum_eq_zero fun s _ => by rw [zero_pow (by positivity), zero_mul]
  have hq_comm_eq : ∀ u v : K2,
      qMul ![0, φ₁ u v] (qMul ![v, 0] ![u, 0]) = qMul ![u, 0] ![v, 0] := fun u v => by
    ext i; fin_cases i
    · simp [qMul, add_comm]
    · change φ₁ u v + (0 + 0 + ∑ x ∈ S, v ^ (2 ^ x.1) * u ^ (2 ^ x.2)) +
          ∑ s ∈ S, (0 : K2) ^ (2 ^ s.1) * (v + u) ^ (2 ^ s.2) =
        0 + 0 + ∑ x ∈ S, u ^ (2 ^ x.1) * v ^ (2 ^ x.2)
      simp only [hz0, add_zero, zero_add, φ₁, sum_add_distrib]
      rw [add_assoc, k2_add_self, add_zero]
  obtain ⟨v₀, hv₀⟩ := hφ1_one
  have hφ1_one_surj : Surjective (φ₁ 1) := by
    let q : K2[X] := ∑ p ∈ S, (Polynomial.monomial (2 ^ p.2) 1 + Polynomial.monomial (2 ^ p.1) 1)
    have hq_ev : ∀ v, q.eval v = φ₁ 1 v := fun v => by
      simp [q, φ₁, eval_finsetSum]
    have hq0 : q.eval 0 = 0 := by
      rw [hq_ev]; simp only [φ₁]; exact sum_eq_zero fun p _ => by
        simp [zero_pow (by positivity : 2 ^ p.1 ≠ 0), zero_pow (by positivity : 2 ^ p.2 ≠ 0)]
    have hqpos : 0 < q.natDegree := by
      by_contra h0; rw [eq_C_of_natDegree_eq_zero (show q.natDegree = 0 by omega)] at hq0 hq_ev
      rw [Polynomial.eval_C] at hq0; exact hv₀ (by change φ₁ 1 v₀ = 0; rw [← hq_ev v₀, hq0]; simp)
    have hqnz : q ≠ 0 := fun hz => by simp [hz] at hqpos
    intro s
    have hqd : (0 : WithBot ℕ) < q.degree := by rw [degree_eq_natDegree hqnz]; exact_mod_cast hqpos
    have hd : 0 < (q - Polynomial.C s).degree := by
      rw [degree_sub_eq_left_of_degree_lt (degree_C_le.trans_lt hqd)]; exact hqd
    obtain ⟨v, hv⟩ := IsAlgClosed.exists_root (q - Polynomial.C s) hd.ne'
    exact ⟨v, sub_eq_zero.mp (by rw [← hq_ev]; simpa [IsRoot] using hv)⟩
  have hγ_surj : ∀ u : K2, Bform ![0, 1] ![u, 0] ≠ 0 →
      Surjective (fun t => Bform ![0, t] ![u, 0]) := by
    intro u hu; let q : K2[X] := ∑ j ∈ range M,
      (Polynomial.map ι (toAddPoly (A j))) * Polynomial.C (u ^ (2 ^ j))
    have hq_ev : ∀ t, q.eval t = Bform ![0, t] ![u, 0] := fun t => by
      rw [hγ_dec]; simp [q, eval_finsetSum, evalAdd, Polynomial.eval_map]
    have hq0 : q.eval 0 = 0 := by
        have hz2 : (![0, 0] : Fin 2 → K2) = 0 := by ext i; fin_cases i <;> rfl
        rw [hq_ev]; simp [Bform, hz2, hψ₂_zL, hψ₂_zR]
    have hqpos : 0 < q.natDegree := by
      by_contra h0; rw [eq_C_of_natDegree_eq_zero (show q.natDegree = 0 by omega)] at hq0 hq_ev
      rw [Polynomial.eval_C] at hq0; exact hu (by rw [← hq_ev 1, hq0]; simp)
    have hqnz : q ≠ 0 := fun hz => by simp [hz] at hqpos
    intro s
    have hqd : (0 : WithBot ℕ) < q.degree := by rw [degree_eq_natDegree hqnz]; exact_mod_cast hqpos
    have hd : 0 < (q - Polynomial.C s).degree := by
      rw [degree_sub_eq_left_of_degree_lt (degree_C_le.trans_lt hqd)]; exact hqd
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (q - Polynomial.C s) hd.ne'
    have : (q - Polynomial.C s).eval t = 0 := ht
    rw [Polynomial.eval_sub, Polynomial.eval_C, hq_ev t] at this; exact ⟨t, sub_eq_zero.mp this⟩
  have hγ1_surj : Surjective (fun u => Bform ![0, 1] ![u, 0]) := by
    let q : K2[X] := ∑ j ∈ range M, Polynomial.monomial (2 ^ j) (evalAdd (A j) 1)
    have hq_ev : ∀ u, q.eval u = Bform ![0, 1] ![u, 0] := fun u => by
      rw [hγ_dec]; simp [q, eval_finsetSum]
    have hq0 : q.eval 0 = 0 := by
        have hz2 : (![0, 0] : Fin 2 → K2) = 0 := by ext i; fin_cases i <;> rfl
        rw [hq_ev]; simp [Bform, hz2, hψ₂_zL, hψ₂_zR]
    have hqpos : 0 < q.natDegree := by
      by_contra h0; rw [eq_C_of_natDegree_eq_zero (show q.natDegree = 0 by omega)] at hq0 hq_ev
      rw [Polynomial.eval_C] at hq0; exact one_ne_zero (by rw [← hB01, ← hq_ev 1, hq0]; simp)
    have hqnz : q ≠ 0 := fun hz => by simp [hz] at hqpos
    intro s
    have hqd : (0 : WithBot ℕ) < q.degree := by rw [degree_eq_natDegree hqnz]; exact_mod_cast hqpos
    have hd : 0 < (q - Polynomial.C s).degree := by
      rw [degree_sub_eq_left_of_degree_lt (degree_C_le.trans_lt hqd)]; exact hqd
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_root (q - Polynomial.C s) hd.ne'
    have : (q - Polynomial.C s).eval u = 0 := hu
    rw [Polynomial.eval_sub, Polynomial.eval_C, hq_ev u] at this; exact ⟨u, sub_eq_zero.mp this⟩
  -- Helper: `[g, h]` when `takeFin 2 g.val = ![0, t]` lies in `G₂` with coord 2 = `Bform`.
  have hcomm_center : ∀ (g x : TowerK2 T) (t : K2), takeFin 2 g.val = ![0, t] →
      inG2 (gcomm g x) ∧ (gcomm g x).val 2 = Bform ![0, t] (takeFin 2 x.val) := by
    intro g x t hgt; have hg0 : g.val 0 = 0 := congr_fun hgt (0 : Fin 2)
    have hg1 : g.val 1 = t := congr_fun hgt (1 : Fin 2)
    have h0eq : (g * x).val 0 = (x * g).val 0 := by
      rw [tower4_mul_coord0, tower4_mul_coord0, add_comm]
    have h1eq : (g * x).val 1 = (x * g).val 1 := by
      have ht1g : takeFin 1 g.val = 0 := by ext i; fin_cases i; exact hg0
      simp [tower4_mul_val, towerMul, ht1g, T.psi_zero_left, T.psi_zero_right, add_comm]
    have hrel : g * x = gcomm g x * (x * g) := by simp [gcomm, mul_assoc]
    have hc0 : (gcomm g x).val 0 = 0 := by
      have := congr_arg (fun z : TowerK2 T => z.val 0) hrel
      rw [tower4_mul_coord0, tower4_mul_coord0, add_comm (g.val 0), ← tower4_mul_coord0] at this
      exact right_eq_add.mp this
    have hc1 : (gcomm g x).val 1 = 0 := by
      have := congr_arg (fun z : TowerK2 T => z.val 1) hrel
      have ht1 : takeFin 1 (gcomm g x).val = 0 := by ext i; fin_cases i; exact hc0
      simp only [tower4_mul_val, towerMul, ht1, T.psi_zero_left, add_zero, h1eq] at this
      exact right_eq_add.mp this
    have hG2 : inG2 (gcomm g x) := ⟨hc0, hc1⟩; refine ⟨hG2, ?_⟩
    have hc2 := congr_arg (fun z : TowerK2 T => z.val 2) hrel
    rw [(mul_inG2_left hG2 (x * g)).2.2] at hc2; simp only [tower4_mul_val, towerMul, hgt] at hc2
    change g.val 2 + x.val 2 + ψ₂ev ![0, t] (takeFin 2 x.val) =
      (gcomm g x).val 2 + (x.val 2 + g.val 2 + ψ₂ev (takeFin 2 x.val) ![0, t]) at hc2
    apply k2_eq_of_add_eq_zero
    simp only [Bform]; set c2 := (gcomm g x).val 2
    set p1 := ψ₂ev ![0, t] (takeFin 2 x.val); set p2 := ψ₂ev (takeFin 2 x.val) ![0, t]
    have hstep : c2 + (p1 + p2) + ((g.val 2 + g.val 2) + (x.val 2 + x.val 2)) =
        (c2 + (x.val 2 + g.val 2 + p2)) + (g.val 2 + x.val 2 + p1) := by abel
    rw [← hc2] at hstep; simpa only [k2_add_self, add_zero] using hstep
  -- `G₂` is abelian over `K2`.
  have hcomm_comm_G2 : ∀ (x y h : TowerK2 T), inG2 h → gcomm (gcomm x y) h = 1 := by
    intro x y h hh; have h1 : gcomm 1 h = 1 := by simp [gcomm]
    have hxi : gcomm x h * gcomm x⁻¹ h = 1 := by
      rw [← gcomm_inG2_mul_left x x⁻¹ hh, mul_inv_cancel, h1]
    have hyi : gcomm y h * gcomm y⁻¹ h = 1 := by
      rw [← gcomm_inG2_mul_left y y⁻¹ hh, mul_inv_cancel, h1]
    calc gcomm (x * y * x⁻¹ * y⁻¹) h
        = gcomm x h * gcomm y h * gcomm x⁻¹ h * gcomm y⁻¹ h := by
          simp only [gcomm_inG2_mul_left _ _ hh, mul_assoc]
      _ = gcomm x h * (gcomm x⁻¹ h * gcomm y h) * gcomm y⁻¹ h := by
          have hc := gcomm_inG2_central y hh (gcomm x⁻¹ h)
          simp only [mul_assoc]; rw [← mul_assoc (gcomm y h), hc, mul_assoc]
      _ = (gcomm x h * gcomm x⁻¹ h) * (gcomm y h * gcomm y⁻¹ h) := by group
      _ = 1 := by rw [hxi, hyi, mul_one]
  have hG2_comm : ∀ h₁ h₂ : TowerK2 T, inG2 h₁ → inG2 h₂ → h₁ * h₂ = h₂ * h₁ := by
    intro h₁ h₂ hh₁ hh₂; obtain ⟨u, hu⟩ := hγ1_surj (h₁.val 2)
    let w : TowerK2 T := gcomm ⟨![0, 1, 0, 0]⟩ ⟨![u, 0, 0, 0]⟩
    have hw := hcomm_center ⟨![0, 1, 0, 0]⟩ ⟨![u, 0, 0, 0]⟩ 1 (by ext i; fin_cases i <;> rfl)
    have htu : takeFin 2 (![u, 0, 0, 0] : Fin 4 → K2) = ![u, 0] := by ext i; fin_cases i <;> rfl
    have hw2 : w.val 2 = h₁.val 2 := hw.2.trans (by rw [htu]; exact hu)
    have hd : inG2 (w⁻¹ * h₁) := inG2_mul (inG2_inv hw.1) hh₁
    have hd2 : (w⁻¹ * h₁).val 2 = 0 := by
      rw [(mul_inG2_left (inG2_inv hw.1) h₁).2.2, inv_coord2_of_inG2 hw.1, hw2, k2_add_self]
    have hh₁_eq : h₁ = w * mkG1 T ((w⁻¹ * h₁).val 3) := by
      rw [← eq_mkG1_of_coords hd.1 hd.2 hd2]; group
    have hwh₂ : w * h₂ = h₂ * w := by
      have hc := hcomm_comm_G2 ⟨![0, 1, 0, 0]⟩ ⟨![u, 0, 0, 0]⟩ h₂ hh₂
      calc w * h₂ = gcomm w h₂ * (h₂ * w) := by simp [gcomm, mul_assoc]
        _ = h₂ * w := by rw [hc, one_mul]
    rw [hh₁_eq, mul_assoc, mkG1_comm, ← mul_assoc, hwh₂, mul_assoc]
  let Fev (z : K2) : K2 := eval₂ ι (elim ![0, 0, z] ![0, 0, z]) (T.psi 3)
  have hG2_sq : ∀ h : TowerK2 T, inG2 h → h * h = mkG1 T (Fev (h.val 2)) := by
    intro h hh; have m := mul_inG2_left hh h; have ht : takeFin 3 h.val = ![0, 0, h.val 2] := by
      ext i; fin_cases i
      · exact hh.1
      · exact hh.2
      · rfl
    apply TowerK2.ext; ext r; fin_cases r
    · simp [mkG1, m.1, hh.1]
    · simp [mkG1, m.2.1, hh.2]
    · simp [mkG1, m.2.2, k2_add_self]
    · simp [mkG1, tower4_mul_val, towerMul, ht, k2_add_self, Fev]
  have hF1 : Fev 1 = 1 := hf1_eq
  let mkG2 (z : K2) : TowerK2 T := ⟨![0, 0, z, 0]⟩
  have hmkG2 : ∀ z, inG2 (mkG2 z) := fun _ => ⟨rfl, rfl⟩
  let Cev (p : Fin 2 → K2) (z : K2) : K2 := (gcomm ⟨![p 0, p 1, 0, 0]⟩ (mkG2 z)).val 3
  have hgcomm_C : ∀ (g h : TowerK2 T), inG2 h →
      gcomm g h = mkG1 T (Cev (takeFin 2 g.val) (h.val 2)) := by
    intro g h hh; let g₀ : TowerK2 T := ⟨![g.val 0, g.val 1, 0, 0]⟩
    have hdg : inG2 (g₀⁻¹ * g) := by
      refine ⟨by rw [tower4_mul_coord0, tower4_inv_coord0]; exact k2_add_self _, ?_⟩
      have hi := congr_fun (T.mul_inv_left g₀.val) 1
      have ht : takeFin 1 g.val = takeFin 1 g₀.val := by ext i; fin_cases i; rfl
      have hg1 : g.val 1 = g₀.val 1 := rfl; change (T.inv g₀.val) 1 + g.val 1 +
        eval₂ ι (elim (takeFin 1 (T.inv g₀.val)) (takeFin 1 g.val))
          (T.psi 1) = 0
      rw [ht, hg1]; exact hi
    have hgeq : g = g₀ * (g₀⁻¹ * g) := by group
    have hdh : inG2 ((mkG2 (h.val 2))⁻¹ * h) := inG2_mul (inG2_inv (hmkG2 _)) hh
    have hdh2 : ((mkG2 (h.val 2))⁻¹ * h).val 2 = 0 := by
      rw [(mul_inG2_left (inG2_inv (hmkG2 _)) h).2.2, inv_coord2_of_inG2 (hmkG2 _)]
      exact k2_add_self _
    set th := ((mkG2 (h.val 2))⁻¹ * h).val 3; have hheq : h = mkG2 (h.val 2) * mkG1 T th := by
      rw [← eq_mkG1_of_coords hdh.1 hdh.2 hdh2]; group
    have h1 : gcomm g h = gcomm g₀ h := by
      conv_lhs => rw [hgeq]
      rw [gcomm_inG2_mul_left _ _ hh]; have hcm := hG2_comm (g₀⁻¹ * g) h hdg hh
      have hz : gcomm (g₀⁻¹ * g) h = 1 := by simp [gcomm, hcm, mul_assoc]
      rw [hz, mul_one]
    have h2 : gcomm g₀ h = gcomm g₀ (mkG2 (h.val 2)) := by
      conv_lhs => rw [hheq]
      simp only [gcomm, mul_inv_rev]; have hc := mkG1_comm T th g₀⁻¹
      calc g₀ * (mkG2 (h.val 2) * mkG1 T th) * g₀⁻¹ * ((mkG1 T th)⁻¹ * (mkG2 (h.val 2))⁻¹)
          = g₀ * mkG2 (h.val 2) * (mkG1 T th * g₀⁻¹) * (mkG1 T th)⁻¹ *
            (mkG2 (h.val 2))⁻¹ := by group
        _ = g₀ * mkG2 (h.val 2) * g₀⁻¹ * (mkG1 T th * (mkG1 T th)⁻¹) *
            (mkG2 (h.val 2))⁻¹ := by rw [hc]; group
        _ = g₀ * mkG2 (h.val 2) * g₀⁻¹ * (mkG2 (h.val 2))⁻¹ := by rw [mul_inv_cancel, mul_one]
    rw [h1, h2, gcomm_inG2_eq_mkG1 g₀ (hmkG2 _)]; rfl
  have hC_hom : ∀ (p q : Fin 2 → K2) (z : K2), Cev (qMul p q) z = Cev p z + Cev q z := by
    intro p q z; let gp : TowerK2 T := ⟨![p 0, p 1, 0, 0]⟩
    let gq : TowerK2 T := ⟨![q 0, q 1, 0, 0]⟩; have ht : takeFin 2 (gp * gq).val = qMul p q := by
      ext i
      have ht1 : ∀ x : Fin 2 → K2, takeFin 1 (![x 0, x 1, 0, 0] : Fin 4 → K2) = ![x 0] :=
        fun _ => by ext j; fin_cases j; rfl
      fin_cases i
      · exact tower4_mul_coord0 T gp gq
      · simp [takeFin, tower4_mul_val, towerMul, gp, gq, ht1, hψ1, qMul]
    have hm := gcomm_inG2_mul_left gp gq (hmkG2 z)
    have htp : takeFin 2 gp.val = p := by ext i; fin_cases i <;> rfl
    have htq : takeFin 2 gq.val = q := by ext i; fin_cases i <;> rfl
    rw [hgcomm_C _ _ (hmkG2 z), hgcomm_C _ _ (hmkG2 z), hgcomm_C _ _ (hmkG2 z),
      ht, htp, htq, mkG1_add] at hm
    exact congr_fun (congr_arg TowerK2.val hm) 3
  have hC_center : ∀ s z : K2, Cev ![0, s] z = 0 := by
    intro s z; obtain ⟨u, v, rfl⟩ := hφ₁_surj s
    have h := congr_arg (fun p => Cev p z) (hq_comm_eq u v)
    rw [hC_hom, hC_hom, hC_hom, add_comm (Cev ![v, 0] z)] at h
    set X := Cev ![u, 0] z + Cev ![v, 0] z
    calc Cev ![0, φ₁ u v] z = (Cev ![0, φ₁ u v] z + X) + X := by
          rw [add_assoc, k2_add_self, add_zero]
      _ = 0 := by rw [h, k2_add_self]
  let bEl (s : K2) : TowerK2 T := ⟨![0, s, 0, 0]⟩
  let aEl (u : K2) : TowerK2 T := ⟨![u, 0, 0, 0]⟩
  have htb : ∀ s, takeFin 2 (bEl s).val = ![0, s] := fun _ => by ext i; fin_cases i <;> rfl
  have hta : ∀ u, takeFin 2 (aEl u).val = ![u, 0] := fun _ => by ext i; fin_cases i <;> rfl
  have hmkG1_zero : mkG1 T 0 = 1 := TowerK2.ext (by ext r; fin_cases r <;> rfl)
  have hmkG1_inv : ∀ t, (mkG1 T t)⁻¹ = mkG1 T t := fun t => mul_left_cancel (a := mkG1 T t)
      (by rw [mul_inv_cancel, mkG1_add, k2_add_self, hmkG1_zero])
  have hb_comm_G2 : ∀ (s : K2) (h : TowerK2 T), inG2 h → bEl s * h = h * bEl s := by
    intro s h hh; have hc := hgcomm_C (bEl s) h hh; rw [htb, hC_center, hmkG1_zero] at hc
    calc bEl s * h = gcomm (bEl s) h * (h * bEl s) := by simp [gcomm, mul_assoc]
      _ = h * bEl s := by rw [hc, one_mul]
  let Kev (s t : K2) : K2 := (gcomm (bEl s) (bEl t)).val 3
  have hb_gcomm : ∀ s t : K2, gcomm (bEl s) (bEl t) = mkG1 T (Kev s t) := by
    intro s t; obtain ⟨hG, h2⟩ := hcomm_center (bEl s) (bEl t) s (htb s)
    rw [htb, hβ_center] at h2; exact eq_mkG1_of_coords hG.1 hG.2 h2
  have hK0L : ∀ t, Kev 0 t = 0 := by
    intro t
    have : bEl 0 = 1 := TowerK2.ext (by ext r; fin_cases r <;> rfl)
    change (gcomm (bEl 0) (bEl t)).val 3 = 0; rw [this]; simp [gcomm]; rfl
  -- Eq A: `Kev (ψ₁ u u) t = Cev ![u, 0] (γ t u) + Fev (γ t u)`.
  let ψ₁d (u : K2) : K2 := ∑ p ∈ S, u ^ (2 ^ p.1) * u ^ (2 ^ p.2)
  have hEqA : ∀ u t : K2,
      Kev (ψ₁d u) t = Cev ![u, 0] (Bform ![0, t] ![u, 0]) + Fev (Bform ![0, t] ![u, 0]) := by
    intro u t; have hsq_t : takeFin 2 (aEl u * aEl u).val = ![0, ψ₁d u] := by
      have ht1 : takeFin 1 (aEl u).val = ![u] := by ext j; fin_cases j; rfl
      ext i; fin_cases i
      · exact (tower4_mul_coord0 T _ _).trans (k2_add_self u)
      · simp [takeFin, tower4_mul_val, towerMul, aEl, ht1, hψ1, ψ₁d]
    let hu : TowerK2 T := (bEl (ψ₁d u))⁻¹ * (aEl u * aEl u); have hhu : inG2 hu := by
      have hsq0 : (aEl u * aEl u).val 0 = 0 := congr_fun hsq_t (0 : Fin 2)
      refine ⟨by rw [tower4_mul_coord0, tower4_inv_coord0, hsq0]; exact k2_add_self 0, ?_⟩
      have hi := congr_fun (T.mul_inv_left (bEl (ψ₁d u)).val) 1
      have ht1 : takeFin 1 (aEl u * aEl u).val = takeFin 1 (bEl (ψ₁d u)).val := by
        ext j; fin_cases j; exact hsq0
      have h1 : (aEl u * aEl u).val 1 = (bEl (ψ₁d u)).val 1 := congr_fun hsq_t (1 : Fin 2)
      change (T.inv (bEl (ψ₁d u)).val) 1 + (aEl u * aEl u).val 1 + eval₂ ι
          (elim (takeFin 1 (T.inv (bEl (ψ₁d u)).val)) (takeFin 1 (aEl u * aEl u).val))
          (T.psi 1) = 0
      rw [ht1, h1]; exact hi
    have hlhs : gcomm (aEl u * aEl u) (bEl t) = mkG1 T (Kev (ψ₁d u) t) := by
      have heq : aEl u * aEl u = bEl (ψ₁d u) * hu := by simp [hu]
      rw [heq]; have hcm := (hb_comm_G2 t hu hhu).symm
      have hci : hu * (bEl t)⁻¹ = (bEl t)⁻¹ * hu := by
        calc hu * (bEl t)⁻¹ = (bEl t)⁻¹ * (bEl t * hu) * (bEl t)⁻¹ := by group
          _ = (bEl t)⁻¹ * hu := by rw [← hcm]; group
      have : gcomm (bEl (ψ₁d u) * hu) (bEl t) = gcomm (bEl (ψ₁d u)) (bEl t) := by
        calc bEl (ψ₁d u) * hu * bEl t * (bEl (ψ₁d u) * hu)⁻¹ * (bEl t)⁻¹
            = bEl (ψ₁d u) * (hu * bEl t) * hu⁻¹ * (bEl (ψ₁d u))⁻¹ * (bEl t)⁻¹ := by group
          _ = bEl (ψ₁d u) * bEl t * (bEl (ψ₁d u))⁻¹ * (bEl t)⁻¹ := by rw [hcm]; group
      rw [this, hb_gcomm]
    let w := gcomm (aEl u) (bEl t)
    have hwi : w = (gcomm (bEl t) (aEl u))⁻¹ := by simp [w, gcomm, mul_assoc]
    obtain ⟨hwG', hw2'⟩ := hcomm_center (bEl t) (aEl u) t (htb t); rw [hta] at hw2'
    have hwG : inG2 w := hwi ▸ inG2_inv hwG'
    have hw2 : w.val 2 = Bform ![0, t] ![u, 0] := by rw [hwi, inv_coord2_of_inG2 hwG', hw2']
    have hrhs := gcomm_sq_left (aEl u) (bEl t) (gcomm_inG2_central (aEl u) hwG)
    change gcomm (aEl u * aEl u) (bEl t) = gcomm (aEl u) w * (w * w) at hrhs
    rw [hlhs, hgcomm_C _ _ hwG, hta, hw2, hG2_sq w hwG, hw2, mkG1_add] at hrhs
    exact congr_fun (congr_arg TowerK2.val hrhs) 3
  -- At `u = 1`: `Cev ![1, 0] z = Fev z` for all `z`.
  have hψ₁d_1 : ψ₁d 1 = 0 := by
    have := hψ1_f2 1 1 (by simp [IsF2]) (by simp [IsF2])
    rw [hψ1, hSeven, map_zero, zero_mul, zero_mul] at this; simpa [ψ₁d] using this
  have hC1_eq_F : ∀ z : K2, Cev ![1, 0] z = Fev z := by
    intro z
    obtain ⟨t, rfl⟩ := hγ_surj 1 (by rw [hB01]; exact one_ne_zero) z
    have h := hEqA 1 t
    rw [hψ₁d_1, hK0L] at h; exact (k2_eq_of_add_eq_zero h.symm)
  -- Eq C at `u = 1`: `σ_d s = Bform ![0, s] ![1, 0]` for all `s`.
  let σd (s : K2) : K2 := ψ₂ev ![0, s] ![0, s]
  have hC1_add : ∀ z₁ z₂, Cev ![1, 0] (z₁ + z₂) = Cev ![1, 0] z₁ + Cev ![1, 0] z₂ := by
    intro z₁ z₂; have hprod : inG2 (mkG2 z₁ * mkG2 z₂) := inG2_mul (hmkG2 z₁) (hmkG2 z₂)
    have hp2 : (mkG2 z₁ * mkG2 z₂).val 2 = z₁ + z₂ := (mul_inG2_left (hmkG2 z₁) _).2.2
    have h1 := hgcomm_C (aEl 1) (mkG2 z₁ * mkG2 z₂) hprod; rw [hta, hp2] at h1
    have hcj : ∀ z, aEl 1 * mkG2 z * (aEl 1)⁻¹ = mkG1 T (Cev ![1, 0] z) * mkG2 z := by
      intro z; have := hgcomm_C (aEl 1) (mkG2 z) (hmkG2 z); rw [hta] at this
      calc aEl 1 * mkG2 z * (aEl 1)⁻¹ = gcomm (aEl 1) (mkG2 z) * mkG2 z := by
            simp [gcomm, mul_assoc]
        _ = mkG1 T (Cev ![1, 0] z) * mkG2 z := by rw [this]; rfl
    have h2 : gcomm (aEl 1) (mkG2 z₁ * mkG2 z₂) = mkG1 T (Cev ![1, 0] z₁ + Cev ![1, 0] z₂) := by
      calc aEl 1 * (mkG2 z₁ * mkG2 z₂) * (aEl 1)⁻¹ * (mkG2 z₁ * mkG2 z₂)⁻¹
          = (aEl 1 * mkG2 z₁ * (aEl 1)⁻¹) * (aEl 1 * mkG2 z₂ * (aEl 1)⁻¹) *
            ((mkG2 z₂)⁻¹ * (mkG2 z₁)⁻¹) := by group
        _ = mkG1 T (Cev ![1, 0] z₁) * (mkG2 z₁ * mkG1 T (Cev ![1, 0] z₂)) *
            (mkG2 z₂ * (mkG2 z₂)⁻¹) * (mkG2 z₁)⁻¹ := by rw [hcj z₁, hcj z₂]; group
        _ = mkG1 T (Cev ![1, 0] z₁ + Cev ![1, 0] z₂) := by
            rw [mul_inv_cancel, mul_one, ← mkG1_comm, ← mul_assoc, mkG1_add, mul_assoc,
              mul_inv_cancel, mul_one]
    exact congr_fun (congr_arg TowerK2.val (h1.symm.trans h2)) 3
  have hσd_eq : ∀ s : K2, σd s = Bform ![0, s] ![1, 0] := by
    have hC1_eq : ∀ s : K2, Cev ![1, 0] (σd s + Bform ![0, s] ![1, 0]) = 0 := by
      intro s; have hbsq_G : inG2 (bEl s * bEl s) := by
        have ht1 : takeFin 1 (bEl s).val = 0 := by ext j; fin_cases j; rfl
        exact ⟨by rw [tower4_mul_coord0]; exact k2_add_self 0,
          by rw [tower4_mul_val]; simp only [towerMul, ht1, T.psi_zero_left 1 0, add_zero, bEl,
            cons_val_one, k2_add_self]⟩
      have hbsq_2 : (bEl s * bEl s).val 2 = σd s := by
        simp [tower4_mul_val, towerMul, htb, bEl, σd, ψ₂ev]
      have hlhs : gcomm (bEl s * bEl s) (aEl 1) = mkG1 T (Cev ![1, 0] (σd s)) := by
        have hi : gcomm (bEl s * bEl s) (aEl 1) = (gcomm (aEl 1) (bEl s * bEl s))⁻¹ := by
          simp [gcomm, mul_assoc]
        rw [hi, hgcomm_C _ _ hbsq_G, hta, hbsq_2, hmkG1_inv]
      obtain ⟨hwG, hw2⟩ := hcomm_center (bEl s) (aEl 1) s (htb s); rw [hta] at hw2
      have hrhs := gcomm_sq_left (bEl s) (aEl 1) (gcomm_inG2_central (bEl s) hwG)
      have hbw : gcomm (bEl s) (gcomm (bEl s) (aEl 1)) = 1 := by
        rw [hgcomm_C _ _ hwG, htb, hC_center, hmkG1_zero]
      rw [hlhs, hbw, one_mul, hG2_sq _ hwG, hw2] at hrhs
      have heq : Cev ![1, 0] (σd s) = Fev (Bform ![0, s] ![1, 0]) :=
        congr_fun (congr_arg TowerK2.val hrhs) 3
      rw [hC1_add, heq, ← hC1_eq_F, k2_add_self]
    have hC1_poly : ∃ PC : F2[X], PC ≠ 0 ∧ ∀ z, evalAdd PC z = Cev ![1, 0] z := by
      let cP : F2[X] := aeval (elim ![1, 0, 0] ![0, 0, Polynomial.X]) (T.psi 3) +
          aeval (elim ![0, 0, Polynomial.X] ![1, 0, 0]) (T.psi 3)
      have hcP_ev : ∀ z, Polynomial.eval₂ ι z cP = Cev ![1, 0] z := by
        intro z; have hrel : aEl 1 * mkG2 z = mkG1 T (Cev ![1, 0] z) * (mkG2 z * aEl 1) := by
          have hc := hgcomm_C (aEl 1) (mkG2 z) (hmkG2 z)
          rw [hta 1, show (mkG2 z).val 2 = z from rfl] at hc
          rw [← hc]; simp [gcomm, mul_assoc]
        have hc3 := congr_arg (fun x : TowerK2 T => x.val 3) hrel
        rw [mkG1_mul_left] at hc3; simp only [tower4_mul_val, towerMul, aEl, mkG2] at hc3
        have hv3 : ∀ a b c d : K2, (![a, b, c, d] : Fin 4 → K2) 3 = d := fun _ _ _ _ => rfl
        simp only [hv3, zero_add] at hc3
        have ht1 : takeFin 3 (![1, 0, 0, 0] : Fin 4 → K2) = ![1, 0, 0] := by
          ext i; fin_cases i <;> rfl
        have ht2 : takeFin 3 (![0, 0, z, 0] : Fin 4 → K2) = ![0, 0, z] := by
          ext i; fin_cases i <;> rfl
        rw [ht1, ht2] at hc3
        have hev : ∀ (p q : Fin 3 → F2[X]), Polynomial.eval₂ ι z (aeval (elim p q) (T.psi 3)) =
              eval₂ ι
                (elim (fun i => Polynomial.eval₂ ι z (p i))
                  (fun i => Polynomial.eval₂ ι z (q i))) (T.psi 3) := by
          intro p q
          rw [poly_eval₂_iota_aeval]; congr 1; ext s; cases s <;> rfl
        simp only [cP, Polynomial.eval₂_add, hev]
        have e1 : (fun i : Fin 3 => Polynomial.eval₂ ι z
            ((![1, 0, 0] : Fin 3 → F2[X]) i)) = ![1, 0, 0] := by
          ext i; fin_cases i <;> simp
        have e2 : (fun i : Fin 3 => Polynomial.eval₂ ι z
            ((![0, 0, Polynomial.X] : Fin 3 → F2[X]) i)) = ![0, 0, z] := by
          ext i; fin_cases i <;> simp
        rw [e1, e2, hc3, add_assoc, k2_add_self, add_zero]
      obtain ⟨PC, hPC⟩ := exists_addPoly_of_additive_zmod2 cP
        (fun z₁ z₂ => by simp only [hcP_ev, hC1_add])
      have hPCev : ∀ z, evalAdd PC z = Cev ![1, 0] z := fun z => by
        rw [← hcP_ev, ← hPC]; rfl
      refine ⟨PC, fun hz => ?_, hPCev⟩
      have := hPCev 1; rw [hz, evalAdd_zero_left, hC1_eq_F, hF1] at this; exact zero_ne_one this
    obtain ⟨PC, hPCne, hPCev⟩ := hC1_poly
    let diffP : MvPoly (Fin 1) F2 := aeval (elim ![0, X 0] ![0, X 0]) (T.psi 2) +
      aeval (elim ![0, X 0] ![1, 0]) (T.psi 2) +
      aeval (elim ![1, 0] ![0, X 0]) (T.psi 2)
    have hdiff_ev : ∀ s, eval₂ ι ![s] diffP = σd s + Bform ![0, s] ![1, 0] := by
      intro s
      have hev : ∀ (p q : Fin 2 → MvPoly (Fin 1) F2), eval₂ ι ![s] (aeval (elim p q) (T.psi 2)) =
            ψ₂ev (fun i => eval₂ ι ![s] (p i))
              (fun i => eval₂ ι ![s] (q i)) := by
        intro p q
        rw [eval₂_iota_aeval]; dsimp only [ψ₂ev]; congr 1; ext u; cases u <;> rfl
      simp only [diffP, eval₂_add, hev, σd, Bform, add_assoc]
      have h20 : (fun i : Fin 2 => eval₂ ι ![s]
          ((![0, X 0] : Fin 2 → MvPoly (Fin 1) F2) i)) = ![0, s] := by
        ext i; fin_cases i <;> simp
      have h10 : (fun i : Fin 2 => eval₂ ι ![s]
          ((![1, 0] : Fin 2 → MvPoly (Fin 1) F2) i)) = ![1, 0] := by
        ext i; fin_cases i <;> simp
      rw [h20, h10]
    have hdiff0 : eval 0 diffP = 0 := eval_zero_of_eval₂_zero (by
      have h0 : (0 : Fin 1 → K2) = ![0] := by ext i; fin_cases i; rfl
      have h00 : (![0, (0 : K2)] : Fin 2 → K2) = 0 := by ext i; fin_cases i <;> rfl
      rw [h0, hdiff_ev]; simp [σd, Bform, h00, hψ₂_zL, hψ₂_zR])
    have hcz : compAdd PC diffP = 0 := mvPoly_zmod2_eq_zero_of_eval₂ fun x => by
      have hx : x = ![x 0] := by ext i; fin_cases i; rfl
      rw [hx, eval₂_compAdd, hdiff_ev, hPCev, hC1_eq]
    have hdz : diffP = 0 := compAdd_eq_zero hPCne hdiff0 hcz
    intro s; have := congr_arg (eval₂ ι ![s]) hdz
    rw [hdiff_ev, eval₂_zero] at this; exact k2_eq_of_add_eq_zero this
  -- Order-2 identity on `g_s = aEl 1 * bEl s` vs `aEl v` proves `Kev s (φ₁ 1 v) = 0`.
  have hK_zero : ∀ s t : K2, Kev s t = 0 := by
    intro s t; obtain ⟨v, rfl⟩ := hφ1_one_surj t; set tv := φ₁ 1 v
    have hgs_id : ∀ r : K2, gcomm ((aEl 1 * bEl r) * (aEl 1 * bEl r)) (aEl v) =
          mkG1 T (Cev ![v, 0] ((aEl 1 * aEl 1).val 2)) := by
      intro r
      have hsq : (aEl 1 * bEl r) * (aEl 1 * bEl r) =
          (aEl 1 * aEl 1) * gcomm (aEl 1)⁻¹ (bEl r) * (bEl r * bEl r) := by
        simp [gcomm]; group
      have ha1sq : inG2 (aEl 1 * aEl 1) := by
        have ht1 : takeFin 1 (aEl 1).val = ![1] := by ext j; fin_cases j; rfl
        refine ⟨by rw [tower4_mul_coord0, k2_add_self], ?_⟩
        simp [tower4_mul_val, towerMul, aEl, ht1, hψ1, show ∑ p ∈ S, (1 : K2) = 0 from by
          simpa [ψ₁d] using hψ₁d_1]
      have hcm_r : gcomm (aEl 1)⁻¹ (bEl r) = (gcomm (bEl r) (aEl 1)⁻¹)⁻¹ := by
        simp [gcomm, mul_assoc]
      have hta1i : takeFin 2 (aEl 1)⁻¹.val = ![1, (aEl 1)⁻¹.val 1] := by
        ext i; fin_cases i
        · exact tower4_inv_coord0 T (aEl 1)
        · rfl
      obtain ⟨hcG', hc2'⟩ := hcomm_center (bEl r) (aEl 1)⁻¹ r (htb r)
      have hc2'' : Bform ![0, r] (takeFin 2 (aEl 1)⁻¹.val) = Bform ![0, r] ![1, 0] := by
        rw [hta1i]
        have : (![1, (aEl 1)⁻¹.val 1] : Fin 2 → K2) = qMul ![1, 0] ![0, (aEl 1)⁻¹.val 1] := by
          simp [(hqMul_center _ ![1, 0]).2]
        rw [this, hβ_homR, hβ_center, add_zero]
      have hcG : inG2 (gcomm (aEl 1)⁻¹ (bEl r)) := hcm_r ▸ inG2_inv hcG'
      have hc2 : (gcomm (aEl 1)⁻¹ (bEl r)).val 2 = Bform ![0, r] ![1, 0] := by
        rw [hcm_r, inv_coord2_of_inG2 hcG', hc2', hc2'']
      have hbsq : inG2 (bEl r * bEl r) := by
        have ht1 : takeFin 1 (bEl r).val = 0 := by ext j; fin_cases j; rfl
        exact ⟨by rw [tower4_mul_coord0, k2_add_self],
          by rw [tower4_mul_val]; simp only [towerMul, ht1, T.psi_zero_left 1 0, add_zero, bEl,
            cons_val_one, k2_add_self]⟩
      have hbsq2 : (bEl r * bEl r).val 2 = σd r := by
        simp [tower4_mul_val, towerMul, htb, bEl, σd, ψ₂ev]
      have htotG : inG2 ((aEl 1 * bEl r) * (aEl 1 * bEl r)) := by
        rw [hsq]; exact inG2_mul (inG2_mul ha1sq hcG) hbsq
      have htot2 : ((aEl 1 * bEl r) * (aEl 1 * bEl r)).val 2 = (aEl 1 * aEl 1).val 2 := by
        rw [hsq, (mul_inG2_left (inG2_mul ha1sq hcG) _).2.2, (mul_inG2_left ha1sq _).2.2,
          hc2, hbsq2, hσd_eq, add_assoc, k2_add_self, add_zero]
      have hi : gcomm ((aEl 1 * bEl r) * (aEl 1 * bEl r)) (aEl v) =
          (gcomm (aEl v) ((aEl 1 * bEl r) * (aEl 1 * bEl r)))⁻¹ := by
        simp [gcomm, mul_assoc]
      rw [hi, hgcomm_C _ _ htotG, hta, htot2, hmkG1_inv]
    have hgs_rhs : ∀ r : K2, gcomm ((aEl 1 * bEl r) * (aEl 1 * bEl r)) (aEl v) =
          mkG1 T (Kev r tv) * (gcomm (aEl 1) (bEl tv) * (bEl tv * bEl tv)) := by
      intro r; set gr := aEl 1 * bEl r; set w := gcomm gr (aEl v)
      have hgr_t : takeFin 2 gr.val = ![1, r] := by
        have ht1 : takeFin 1 (aEl 1).val = ![1] := by ext j; fin_cases j; rfl
        have ht0 : takeFin 1 (bEl r).val = 0 := by ext j; fin_cases j; rfl
        ext i; fin_cases i
        · exact (tower4_mul_coord0 T _ _).trans (add_zero 1)
        · change (aEl 1 * bEl r).val 1 = r
          simp [tower4_mul_val, towerMul, aEl, bEl, ht1, ht0, T.psi_zero_right 1]
      have hwt : takeFin 2 w.val = ![0, tv] := by
        have hrel : gr * aEl v = w * (aEl v * gr) := by simp [w, gcomm, mul_assoc]
        have h0 : w.val 0 = 0 := by
          have := congr_arg (fun z : TowerK2 T => z.val 0) hrel
          rw [tower4_mul_coord0 T gr, tower4_mul_coord0 T w, tower4_mul_coord0 T (aEl v),
            add_comm (gr.val 0) ((aEl v).val 0)] at this
          exact right_eq_add.mp this
        have h1 : w.val 1 = tv := by
          have := congr_arg (fun z : TowerK2 T => z.val 1) hrel
          have ht0 : takeFin 1 w.val = 0 := by ext j; fin_cases j; exact h0
          have htg : takeFin 1 gr.val = ![1] := by
            ext j; fin_cases j; exact congr_fun hgr_t (0 : Fin 2)
          have htv : takeFin 1 (aEl v).val = ![v] := by ext j; fin_cases j; rfl
          simp only [tower4_mul_val, towerMul, ht0, T.psi_zero_left, add_zero, htg, htv,
            hψ1, show gr.val 1 = r from congr_fun hgr_t (1 : Fin 2), aEl,
            cons_val_one] at this
          apply k2_eq_of_add_eq_zero; simp only [tv, φ₁, sum_add_distrib]
          set P1 := ∑ x ∈ S, (1 : K2) ^ (2 ^ x.1) * v ^ (2 ^ x.2)
          set P2 := ∑ x ∈ S, v ^ (2 ^ x.1) * (1 : K2) ^ (2 ^ x.2)
          have hthis : r + P1 = w.val 1 + (r + P2) := by
            simpa only [cons_val_zero, zero_add, add_zero] using this
          have hstep : w.val 1 + (P1 + P2) + (r + r) = (w.val 1 + (r + P2)) + (r + P1) := by abel
          rw [← hthis, k2_add_self, k2_add_self, add_zero] at hstep; exact hstep
        ext i; fin_cases i
        · exact h0
        · exact h1
      let w₂ : TowerK2 T := (bEl tv)⁻¹ * w; have hw₂G : inG2 w₂ := by
        have hw0 : w.val 0 = 0 := congr_fun hwt (0 : Fin 2)
        refine ⟨by rw [tower4_mul_coord0, tower4_inv_coord0, hw0]; exact k2_add_self 0, ?_⟩
        have hi := congr_fun (T.mul_inv_left (bEl tv).val) 1
        have ht1 : takeFin 1 w.val = takeFin 1 (bEl tv).val := by ext j; fin_cases j; exact hw0
        have h1 : w.val 1 = (bEl tv).val 1 := congr_fun hwt (1 : Fin 2)
        change (T.inv (bEl tv).val) 1 + w.val 1 + eval₂ ι
            (elim (takeFin 1 (T.inv (bEl tv).val)) (takeFin 1 w.val)) (T.psi 1) = 0
        rw [ht1, h1]; exact hi
      have hweq : w = bEl tv * w₂ := by simp [w₂]
      have hwsq : w * w = (bEl tv * bEl tv) * mkG1 T (Fev (w₂.val 2)) := by
        rw [hweq]
        calc bEl tv * w₂ * (bEl tv * w₂)
            = bEl tv * (w₂ * bEl tv) * w₂ := by group
          _ = (bEl tv * bEl tv) * (w₂ * w₂) := by rw [← hb_comm_G2 tv w₂ hw₂G]; group
          _ = (bEl tv * bEl tv) * mkG1 T (Fev (w₂.val 2)) := by rw [hG2_sq w₂ hw₂G]
      have hgr_c : gr * bEl tv * gr⁻¹ = mkG1 T (Kev r tv) * gcomm (aEl 1) (bEl tv) * bEl tv := by
        have hbc : bEl r * bEl tv * (bEl r)⁻¹ = mkG1 T (Kev r tv) * bEl tv := by
          rw [← hb_gcomm]; simp [gcomm, mul_assoc]
        calc aEl 1 * bEl r * bEl tv * (aEl 1 * bEl r)⁻¹
            = aEl 1 * (bEl r * bEl tv * (bEl r)⁻¹) * (aEl 1)⁻¹ := by group
          _ = (aEl 1 * mkG1 T (Kev r tv)) * bEl tv * (aEl 1)⁻¹ := by rw [hbc]; group
          _ = mkG1 T (Kev r tv) * gcomm (aEl 1) (bEl tv) * bEl tv := by
              rw [← mkG1_comm]; simp [gcomm, mul_assoc]
      have hgr_w₂ : gr * w₂ * gr⁻¹ = mkG1 T (Fev (w₂.val 2)) * w₂ := by
        have hCgr : Cev (takeFin 2 gr.val) (w₂.val 2) = Fev (w₂.val 2) := by
          rw [hgr_t]; have : (![1, r] : Fin 2 → K2) = qMul ![1, 0] ![0, r] := by
            simp [(hqMul_center r ![1, 0]).2]
          rw [this, hC_hom, hC_center, add_zero, hC1_eq_F]
        calc gr * w₂ * gr⁻¹ = gcomm gr w₂ * w₂ := by simp [gcomm, mul_assoc]
          _ = mkG1 T (Fev (w₂.val 2)) * w₂ := by rw [hgcomm_C _ _ hw₂G, hCgr]
      have hgr_w : gcomm gr w = mkG1 T (Kev r tv + Fev (w₂.val 2)) * gcomm (aEl 1) (bEl tv) := by
        conv_lhs => rw [hweq]
        calc gr * (bEl tv * w₂) * gr⁻¹ * (bEl tv * w₂)⁻¹
            = (gr * bEl tv * gr⁻¹) * (gr * w₂ * gr⁻¹) * (w₂⁻¹ * (bEl tv)⁻¹) := by group
          _ = mkG1 T (Kev r tv) * gcomm (aEl 1) (bEl tv) *
              (bEl tv * mkG1 T (Fev (w₂.val 2))) * (w₂ * w₂⁻¹) * (bEl tv)⁻¹ := by
              rw [hgr_c, hgr_w₂]; group
          _ = mkG1 T (Kev r tv) * (gcomm (aEl 1) (bEl tv) * mkG1 T (Fev (w₂.val 2))) *
              (bEl tv * (bEl tv)⁻¹) := by
              rw [mul_inv_cancel, mul_one, ← mkG1_comm]; group
          _ = mkG1 T (Kev r tv + Fev (w₂.val 2)) * gcomm (aEl 1) (bEl tv) := by
              rw [mul_inv_cancel, mul_one, ← mkG1_comm, ← mul_assoc, mkG1_add]
      have hexp : gcomm (gr * gr) (aEl v) = gcomm gr w * (w * w) := by
        have h1 : gr * aEl v * gr⁻¹ = w * aEl v := by simp [w, gcomm, mul_assoc]
        have h2 : gr * w * gr⁻¹ = gcomm gr w * w := by simp [gcomm, mul_assoc]
        calc gr * gr * aEl v * (gr * gr)⁻¹ * (aEl v)⁻¹
            = gr * (gr * aEl v * gr⁻¹) * gr⁻¹ * (aEl v)⁻¹ := by group
          _ = (gr * w * gr⁻¹) * (gr * aEl v * gr⁻¹) * (aEl v)⁻¹ := by
              conv_lhs => rw [h1]
              group
          _ = gcomm gr w * (w * w) := by rw [h1, h2]; group
      rw [hexp, hgr_w, hwsq]; set X := gcomm (aEl 1) (bEl tv) * (bEl tv * bEl tv)
      calc mkG1 T (Kev r tv + Fev (w₂.val 2)) * gcomm (aEl 1) (bEl tv) *
            (bEl tv * bEl tv * mkG1 T (Fev (w₂.val 2)))
          = mkG1 T (Kev r tv + Fev (w₂.val 2)) * (X * mkG1 T (Fev (w₂.val 2))) := by
              simp only [X, mul_assoc]
        _ = (mkG1 T (Kev r tv + Fev (w₂.val 2)) * mkG1 T (Fev (w₂.val 2))) * X := by
            rw [← mkG1_comm, mul_assoc]
        _ = mkG1 T (Kev r tv) * X := by rw [mkG1_add, add_assoc, k2_add_self, add_zero]
    have heq := ((hgs_rhs s).symm.trans (hgs_id s)).trans ((hgs_id 0).symm.trans (hgs_rhs 0))
    rw [hK0L, hmkG1_zero, one_mul] at heq
    have hmk : mkG1 T (Kev s tv) = 1 := mul_right_cancel (heq.trans (one_mul _).symm)
    exact congr_fun (congr_arg TowerK2.val hmk) 3
  -- With `Kev = 0` in `hEqA`: for cofinitely many `u`, `Cev ![u, 0] 1 = 1`, hence at `0`!
  let pU : Polynomial K2 := ∑ j ∈ range M, Polynomial.monomial (2 ^ j) (evalAdd (A j) 1)
  have hpU_ev : ∀ u, pU.eval u = Bform ![0, 1] ![u, 0] := fun u => by
    rw [hγ_dec]; simp [pU, eval_finsetSum]
  have hpU_ne : pU ≠ 0 := fun hz => one_ne_zero (by
    have := hpU_ev 1; rw [hz, eval_zero, hB01] at this; exact this.symm)
  let cU : Polynomial K2 := Polynomial.map ι
    (aeval (elim ![Polynomial.X, 0, 0] ![0, 0, 1]) (T.psi 3) +
      aeval (elim ![0, 0, 1] ![Polynomial.X, 0, 0]) (T.psi 3)) + 1
  have hcU_ev : ∀ u, cU.eval u = Cev ![u, 0] 1 + 1 := by
    intro u; have hrel : aEl u * mkG2 1 = mkG1 T (Cev ![u, 0] 1) * (mkG2 1 * aEl u) := by
      have hc := hgcomm_C (aEl u) (mkG2 1) (hmkG2 1)
      rw [hta u, show (mkG2 1).val 2 = 1 from rfl] at hc
      rw [← hc]; simp [gcomm, mul_assoc]
    have hc3 := congr_arg (fun x : TowerK2 T => x.val 3) hrel
    rw [mkG1_mul_left] at hc3; simp only [tower4_mul_val, towerMul, aEl, mkG2] at hc3
    have hv3 : ∀ a b c d : K2, (![a, b, c, d] : Fin 4 → K2) 3 = d := fun _ _ _ _ => rfl
    simp only [hv3, zero_add] at hc3
    have ht1 : takeFin 3 (![u, 0, 0, 0] : Fin 4 → K2) = ![u, 0, 0] := by ext i; fin_cases i <;> rfl
    have ht2 : takeFin 3 (![0, 0, 1, 0] : Fin 4 → K2) = ![0, 0, 1] := by ext i; fin_cases i <;> rfl
    rw [ht1, ht2] at hc3
    have hev : ∀ (p q : Fin 3 → F2[X]), Polynomial.eval₂ ι u (aeval (elim p q) (T.psi 3)) = eval₂ ι
            (elim (fun i => Polynomial.eval₂ ι u (p i))
              (fun i => Polynomial.eval₂ ι u (q i))) (T.psi 3) := by
      intro p q
      rw [poly_eval₂_iota_aeval]; congr 1; ext s; cases s <;> rfl
    simp only [cU, eval_add, eval_one, Polynomial.eval_map, Polynomial.eval₂_add, hev]; congr 1
    have e1 : (fun i : Fin 3 => Polynomial.eval₂ ι u
        ((![Polynomial.X, 0, 0] : Fin 3 → F2[X]) i)) = ![u, 0, 0] := by
      ext i; fin_cases i <;> simp
    have e2 : (fun i : Fin 3 => Polynomial.eval₂ ι u
        ((![0, 0, 1] : Fin 3 → F2[X]) i)) = ![0, 0, 1] := by
      ext i; fin_cases i <;> simp
    rw [e1, e2, hc3, add_assoc, k2_add_self, add_zero]
  have hprod0 : pU * cU = 0 := poly_k2_eq_zero (pU * cU) fun u => by
    rw [eval_mul]
    by_cases hu : pU.eval u = 0
    · rw [hu, zero_mul]
    · obtain ⟨t, ht⟩ := hγ_surj u (by rwa [← hpU_ev]) 1; have he := hEqA u t
      have ht' : Bform ![0, t] ![u, 0] = 1 := ht
      have h1e : Kev (ψ₁d u) t = Cev ![u, 0] 1 + 1 := by
        have := he; rw [ht', hF1] at this; exact this
      rw [hK_zero] at h1e; rw [hcU_ev, h1e.symm, mul_zero]
  have hcU0 : cU = 0 := (mul_eq_zero.mp hprod0).resolve_left hpU_ne
  have h0 := congr_arg (Polynomial.eval 0) hcU0; rw [hcU_ev, eval_zero] at h0
  have hC0 : Cev ![0, 0] 1 = 0 := by simpa using hC_center 0 1
  rw [hC0, zero_add] at h0; exact one_ne_zero h0

/-- Non-abelian quotient branch 2 (`∀ v, φ₁ 1 v = 0`) for `strictTower4_class3_false`: invokes
`cocycle_zero_of_biadd_three_coboundary`. -/
private lemma strictTower4_nonabelian_b2_false (T : StrictTower 4)
    (S : Finset (ℕ × ℕ)) (hSle : ∀ p ∈ S, p.1 ≤ p.2) (hSeven : (S.card : F2) = 0)
    (hψ1 : ∀ u v : K2, eval₂ ι (elim ![u] ![v]) (T.psi 1) = ∑ p ∈ S, u ^ (2 ^ p.1) * v ^ (2 ^ p.2))
    (hψ₂_coc : ∀ p q r : Fin 2 → K2,
      let ψ₂ev (x y : Fin 2 → K2) : K2 := eval₂ ι (elim x y) (T.psi 2)
      let qMul (x y : Fin 2 → K2) : Fin 2 → K2 :=
        ![x 0 + y 0, x 1 + y 1 + ∑ s ∈ S, (x 0) ^ (2 ^ s.1) * (y 0) ^ (2 ^ s.2)]
      ψ₂ev p q + ψ₂ev (qMul p q) r = ψ₂ev q r + ψ₂ev p (qMul q r))
    (hβ_center : ∀ t s : K2, eval₂ ι (elim ![0, t] ![0, s]) (T.psi 2) +
        eval₂ ι (elim ![0, s] ![0, t]) (T.psi 2) = 0)
    (M : ℕ) (A : ℕ → F2[X])
    (hγ_dec : ∀ t w : K2, eval₂ ι (elim ![0, t] ![w, 0]) (T.psi 2) +
        eval₂ ι (elim ![w, 0] ![0, t]) (T.psi 2) =
      ∑ j ∈ range M, evalAdd (A j) t * w ^ (2 ^ j))
    (hγ1 : ∑ j ∈ range M, (A j).eval 1 = 1)
    (hφ1_one : ¬ ∃ v₀ : K2, ∑ p ∈ S, ((1 : K2) ^ (2 ^ p.1) * v₀ ^ (2 ^ p.2) +
        v₀ ^ (2 ^ p.1) * (1 : K2) ^ (2 ^ p.2)) ≠ 0) : S = ∅ := by
  have : Fact (Nat.Prime 2) := ⟨prime_two⟩; have : CharP K2 2 := charP_K2
  let ψ₂ev (p q : Fin 2 → K2) : K2 := eval₂ ι (elim p q) (T.psi 2)
  let Bform (p q : Fin 2 → K2) : K2 := ψ₂ev p q + ψ₂ev q p
  let qMul (p q : Fin 2 → K2) : Fin 2 → K2 :=
    ![p 0 + q 0, p 1 + q 1 + ∑ s ∈ S, (p 0) ^ (2 ^ s.1) * (q 0) ^ (2 ^ s.2)]
  let φ₁ (u v : K2) : K2 :=
    ∑ p ∈ S, (u ^ (2 ^ p.1) * v ^ (2 ^ p.2) + v ^ (2 ^ p.1) * u ^ (2 ^ p.2))
  have hψ₂_zL : ∀ q, ψ₂ev 0 q = 0 := T.psi_zero_left 2
  have hψ₂_zR : ∀ p, ψ₂ev p 0 = 0 := T.psi_zero_right 2
  have hqMul_center : ∀ (t : K2) (p : Fin 2 → K2),
      qMul ![0, t] p = ![p 0, t + p 1] ∧ qMul p ![0, t] = ![p 0, p 1 + t] := fun t p =>
    ⟨by simp [qMul], by simp [qMul]⟩
  have hβ_center : ∀ t s : K2, Bform ![0, t] ![0, s] = 0 := hβ_center
  have hγ_dec : ∀ t w : K2, Bform ![0, t] ![w, 0] =
      ∑ j ∈ range M, evalAdd (A j) t * w ^ (2 ^ j) := hγ_dec
  have hψ₂_coc : ∀ p q r : Fin 2 → K2,
      ψ₂ev p q + ψ₂ev (qMul p q) r = ψ₂ev q r + ψ₂ev p (qMul q r) := hψ₂_coc
  have hpsi0 : ∀ x y : Fin 0 → K2, eval₂ ι (elim x y) (T.psi 0) = 0 := fun x y => by
    have : elim x y = elim (0 : Fin 0 → K2) 0 := by
      ext s; cases s with | inl i => exact elim0 i | inr i => exact elim0 i
    rw [this]; exact T.psi_zero_left 0 0
  have htf1 : ∀ a b : K2, takeFin 1 (![a, b, 0, 0] : Fin 4 → K2) = ![a] := fun a b => by
    ext l; fin_cases l; rfl
  have hqa : ∀ p q r : Fin 2 → K2, qMul (qMul p q) r = qMul p (qMul q r) := fun p q r => by
    ext i; have ha := T.assoc ![p 0, p 1, 0, 0] ![q 0, q 1, 0, 0] ![r 0, r 1, 0, 0]
    have hi := congr_fun (congr_arg (takeFin 2) ha) i
    have htm : ∀ x y : Fin 2 → K2,
        takeFin 2 (towerMul T.psi ![x 0, x 1, 0, 0] ![y 0, y 1, 0, 0]) = qMul x y := by
      intro x y; ext j; fin_cases j <;> simp [takeFin, towerMul, qMul, hpsi0, htf1, hψ1]
    have h2l : ∀ (z : Fin 4 → K2) (x : Fin 2 → K2), takeFin 2 z = x →
        takeFin 2 (towerMul T.psi z ![r 0, r 1, 0, 0]) = qMul x r := fun z x hx => by
      rw [← htm x r]; ext j; have h0 : z 0 = x 0 := congr_fun hx (0 : Fin 2)
      have h1' : z 1 = x 1 := congr_fun hx (1 : Fin 2)
      have ht1 : takeFin 1 z = ![x 0] := by ext l; fin_cases l; exact h0
      fin_cases j <;> simp [takeFin, towerMul, h0, h1', ht1, hpsi0, htf1, hψ1]
    have h2r : ∀ (z : Fin 4 → K2) (y : Fin 2 → K2), takeFin 2 z = y →
        takeFin 2 (towerMul T.psi ![p 0, p 1, 0, 0] z) = qMul p y := fun z y hy => by
      rw [← htm p y]; ext j; have h0 : z 0 = y 0 := congr_fun hy (0 : Fin 2)
      have h1' : z 1 = y 1 := congr_fun hy (1 : Fin 2)
      have ht1 : takeFin 1 z = ![y 0] := by ext l; fin_cases l; exact h0
      fin_cases j <;> simp [takeFin, towerMul, h0, h1', ht1, hpsi0, htf1, hψ1]
    exact (congr_fun (h2l _ _ (htm p q)) i).symm.trans
      (hi.trans (congr_fun (h2r _ _ (htm q r)) i))
  let fsh (p : Fin 2 → K2) : K2 := ψ₂ev ![p 0, 0] ![0, p 1]
  let ψ₂' (p q : Fin 2 → K2) : K2 := ψ₂ev p q + fsh (qMul p q) + fsh p + fsh q
  have hz2 : (![0, 0] : Fin 2 → K2) = 0 := by ext i; fin_cases i <;> rfl
  have hfsh0 : ∀ u t : K2, fsh ![u, 0] = 0 ∧ fsh ![0, t] = 0 := fun u t =>
    ⟨by simp [fsh, hz2, hψ₂_zR], by simp [fsh, hz2, hψ₂_zL]⟩
  have hψ₂'_coc : ∀ p q r, ψ₂' p q + ψ₂' (qMul p q) r = ψ₂' q r + ψ₂' p (qMul q r) := by
    intro p q r; simp only [ψ₂', hqa]; have hc := hψ₂_coc p q r
    set c1 := fsh (qMul p q); set c2 := fsh (qMul q r)
    calc ψ₂ev p q + c1 + fsh p + fsh q + (ψ₂ev (qMul p q) r + fsh (qMul p (qMul q r)) + c1 + fsh r)
        = (ψ₂ev p q + ψ₂ev (qMul p q) r) + fsh p + fsh q + fsh r +
          fsh (qMul p (qMul q r)) + (c1 + c1) := by abel
      _ = (ψ₂ev q r + ψ₂ev p (qMul q r)) + fsh p + fsh q + fsh r +
          fsh (qMul p (qMul q r)) + (c2 + c2) := by rw [hc, k2_add_self, k2_add_self]
      _ = _ := by abel
  have h1 : ∀ u t, ψ₂' ![u, 0] ![0, t] = 0 := fun u t => by
    simp [ψ₂', (hqMul_center t ![u, 0]).2, fsh, hz2, hψ₂_zL, hψ₂_zR, k2_add_self]
  have h2 : ∀ t v, ψ₂' ![0, t] ![v, 0] = Bform ![0, t] ![v, 0] := fun t v => by
    simp [ψ₂', (hqMul_center t ![v, 0]).1, fsh, hz2, hψ₂_zL, hψ₂_zR, Bform]
  have hφ1_zero : ∀ v : K2, φ₁ 1 v = 0 := fun v => by
    by_contra hne; exact hφ1_one ⟨v, hne⟩
  have hD1_zero : (∑ p ∈ S, (X p.1 + X p.2 : MvPoly ℕ F2)) = 0 := by
    let q : K2[X] := ∑ p ∈ S, (Polynomial.monomial (2 ^ p.1) 1 + Polynomial.monomial (2 ^ p.2) 1)
    have hq0 : q = 0 := poly_k2_eq_zero q fun v => by
      simpa [q, φ₁, eval_finsetSum, add_comm] using hφ1_zero v
    ext μ
    simp only [coeff_sum, coeff_add, X, coeff_monomial, coeff_zero]
    by_cases hex : ∃ r : ℕ, μ = single r 1
    · obtain ⟨r, rfl⟩ := hex; have hc := congr_arg (fun f => f.coeff (2 ^ r)) hq0
      simp only [q, finsetSum_coeff, Polynomial.coeff_add,
        Polynomial.coeff_monomial, Polynomial.coeff_zero] at hc
      have heq_iff : ∀ a : ℕ, (single a 1 = single r 1) ↔ (2 ^ a = 2 ^ r) := fun a => ⟨fun h => by
            have : a = r := by
              by_contra hne; have := congr_arg (fun f : ℕ →₀ ℕ => f a) h; simp [hne] at this
            rw [this],
          fun h => by rw [pow_right_injective (by norm_num) h]⟩
      simp_rw [heq_iff]
      apply ι.injective
      rw [map_zero, map_sum]; simpa only [map_add, apply_ite ι, map_one, map_zero] using hc
    · refine sum_eq_zero fun p _ => ?_
      rw [if_neg (fun h => hex ⟨p.1, h.symm⟩), if_neg (fun h => hex ⟨p.2, h.symm⟩), add_zero]
  -- Decompose the symmetric additive 2-cocycle `σ₀(s, t) = ψ₂' ![0, s] ![0, t]`.
  let σPoly : MvPoly (Fin 2) F2 := aeval (elim ![0, X 0] ![0, X 1]) (T.psi 2)
  have hσP_ev : ∀ s t, eval₂ ι ![s, t] σPoly = ψ₂' ![0, s] ![0, t] := by
    intro s t; have e1 : qMul ![0, s] ![0, t] = ![0, s + t] := by simp [(hqMul_center s ![0, t]).1]
    simp only [ψ₂', e1, (hfsh0 0 _).2, add_zero]
    simp only [σPoly, eval₂_iota_aeval, ψ₂ev]; congr 1; ext u
    cases u with | inl i => fin_cases i <;> simp | inr i => fin_cases i <;> simp
  have hσ_sym : ∀ s t, ψ₂' ![0, s] ![0, t] = ψ₂' ![0, t] ![0, s] := by
    intro s t; have e1 : qMul ![0, s] ![0, t] = ![0, s + t] := by simp [(hqMul_center s ![0, t]).1]
    have e2 : qMul ![0, t] ![0, s] = ![0, s + t] := by simp [(hqMul_center t ![0, s]).1, add_comm]
    simp only [ψ₂', e1, e2, (hfsh0 0 _).2, add_zero]; exact k2_eq_of_add_eq_zero (hβ_center s t)
  have hσP_coc : IsGaTwoCocycle σPoly := by
    have hev2 : ∀ {τ : Type} (f : Fin 2 → MvPoly τ F2) (x : τ → K2), eval₂ ι x (aeval f σPoly) =
          eval₂ ι ![eval₂ ι x (f 0), eval₂ ι x (f 1)] σPoly := by
      intro τ f x
      induction σPoly using MvPolynomial.induction_on with
      | C c => simp
      | add a d ha hd => simp [-MvPolynomial.aeval_eq_bind₁, map_add, eval₂_add, ha, hd]
      | mul_X a i ha => simp only [map_mul, eval₂_mul, ha]; fin_cases i <;> simp
    refine ⟨mvPoly_zmod2_eq_of_eval₂ fun x => ?_, ?_, ?_⟩
    · simp only [eval₂_add, hev2, cons_val_zero, cons_val_one, eval₂_X, hσP_ev]
      have hc := hψ₂'_coc ![0, x 0] ![0, x 1] ![0, x 2]
      have e1 : qMul ![0, x 0] ![0, x 1] = ![0, x 0 + x 1] := by
        simp [(hqMul_center (x 0) ![0, x 1]).1]
      have e2 : qMul ![0, x 1] ![0, x 2] = ![0, x 1 + x 2] := by
        simp [(hqMul_center (x 1) ![0, x 2]).1]
      rwa [e1, e2] at hc
    · apply Polynomial.map_injective ι ι.injective
      refine (poly_k2_eq_zero _ ?_).trans (Polynomial.map_zero ι).symm; intro s
      rw [Polynomial.eval_map]
      have : Polynomial.eval₂ ι s (aeval ![Polynomial.X, (0 : F2[X])] σPoly) =
          eval₂ ι ![s, 0] σPoly := by
        induction σPoly using MvPolynomial.induction_on with
        | C c => simp
        | add a d ha hd =>
          simp [map_add, Polynomial.eval₂_add, eval₂_add, ha, hd]
        | mul_X a i ha =>
          simp only [map_mul, Polynomial.eval₂_mul, eval₂_mul, ha]
          fin_cases i <;> simp
      have h00 : (![0, (0 : K2)] : Fin 2 → K2) = 0 := by ext i; fin_cases i <;> rfl
      rw [this, hσP_ev]; simp [ψ₂', (hqMul_center s 0).1, fsh, h00, hψ₂_zL, hψ₂_zR]
    · apply Polynomial.map_injective ι ι.injective
      refine (poly_k2_eq_zero _ ?_).trans (Polynomial.map_zero ι).symm; intro t
      rw [Polynomial.eval_map]
      have : Polynomial.eval₂ ι t (aeval ![(0 : F2[X]), Polynomial.X] σPoly) =
          eval₂ ι ![0, t] σPoly := by
        induction σPoly using MvPolynomial.induction_on with
        | C c => simp
        | add a d ha hd =>
          simp [map_add, Polynomial.eval₂_add, eval₂_add, ha, hd]
        | mul_X a i ha =>
          simp only [map_mul, Polynomial.eval₂_mul, eval₂_mul, ha]
          fin_cases i <;> simp
      rw [this, hσP_ev, h1]
  obtain ⟨hσ, Tσ, hhσ0, hTσle, hσ_dec⟩ :=
    ga_two_cocycle_decomp σPoly.totalDegree σPoly le_rfl hσP_coc
  have hTσ_diag : ∀ p ∈ Tσ, p.1 = p.2 := by
    intro p₀ hp₀; have hle0 := hTσle p₀ hp₀
    by_contra hne; have hlt0 : p₀.1 < p₀.2 := by omega
    let diff : MvPoly (Fin 2) F2 := ∑ p ∈ Tσ, ((X 0) ^ (2 ^ p.1) * (X 1) ^ (2 ^ p.2) +
        (X 1) ^ (2 ^ p.1) * (X 0) ^ (2 ^ p.2))
    have hdiff0 : diff = 0 := mvPoly_zmod2_eq_zero_of_eval₂ fun x => by
      have hsym := hσ_sym (x 0) (x 1)
      rw [← hσP_ev, ← hσP_ev, hσ_dec, eval₂_add, eval₂_add, eval₂_gaCob, eval₂_gaCob] at hsym
      have hcs : Polynomial.eval₂ ι (x 0 + x 1) hσ + Polynomial.eval₂ ι (x 0) hσ +
          Polynomial.eval₂ ι (x 1) hσ =
          Polynomial.eval₂ ι (x 1 + x 0) hσ + Polynomial.eval₂ ι (x 1) hσ +
          Polynomial.eval₂ ι (x 0) hσ := by rw [add_comm (x 0)]; abel
      rw [← hcs] at hsym; have heq := add_left_cancel hsym
      simp only [diff, eval₂_sum, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, sum_add_distrib]
      simp only [eval₂_sum, eval₂_mul, eval₂_pow, eval₂_X, cons_val_zero, cons_val_one] at heq
      rw [heq, k2_add_self]
    set μ := single (0 : Fin 2) (2 ^ p₀.1) + single 1 (2 ^ p₀.2)
    have hc := congr_arg (coeff μ) hdiff0
    have hm1 : ∀ a d : ℕ, (X (0 : Fin 2) ^ a * X 1 ^ d : MvPoly (Fin 2) F2) =
        monomial (single 0 a + single 1 d) 1 :=
      fun _ _ => by simp [X_pow_eq_monomial, monomial_mul]
    have hm2 : ∀ a d : ℕ, (X (1 : Fin 2) ^ a * X 0 ^ d : MvPoly (Fin 2) F2) =
        monomial (single 0 d + single 1 a) 1 :=
      fun a d => by rw [mul_comm, hm1]
    simp only [diff, hm1, hm2, coeff_sum, coeff_add, coeff_monomial, coeff_zero] at hc
    rw [sum_eq_single p₀] at hc
    · rw [if_pos rfl, if_neg] at hc
      · simp at hc
      · intro he; have c0 : 2 ^ p₀.2 = 2 ^ p₀.1 := by
          simpa [μ] using congr_arg (fun f : Fin 2 →₀ ℕ => f 0) he
        have := pow_right_injective (by norm_num : 1 < 2) c0; omega
    · intro p hp hpne; have hlep := hTσle p hp; rw [if_neg, if_neg, add_zero]
      · intro he
        have c0 : 2 ^ p.2 = 2 ^ p₀.1 := by simpa [μ] using congr_arg (fun f : Fin 2 →₀ ℕ => f 0) he
        have c1 : 2 ^ p.1 = 2 ^ p₀.2 := by simpa [μ] using congr_arg (fun f : Fin 2 →₀ ℕ => f 1) he
        have := pow_right_injective (by norm_num : 1 < 2) c0
        have := pow_right_injective (by norm_num : 1 < 2) c1; omega
      · intro he
        have c0 : 2 ^ p.1 = 2 ^ p₀.1 := by simpa [μ] using congr_arg (fun f : Fin 2 →₀ ℕ => f 0) he
        have c1 : 2 ^ p.2 = 2 ^ p₀.2 := by simpa [μ] using congr_arg (fun f : Fin 2 →₀ ℕ => f 1) he
        exact hpne (Prod.ext (pow_right_injective (by norm_num) c0)
          (pow_right_injective (by norm_num) c1))
    · intro hn; exact (hn hp₀).elim
  classical
  let Kσ : Finset ℕ := Tσ.image Prod.fst
  let σbi (s t : K2) : K2 := ∑ k ∈ Kσ, s ^ (2 ^ k) * t ^ (2 ^ k)
  have hhσ0K : Polynomial.eval₂ ι 0 hσ = 0 := by
    rw [eval₂_at_zero, coeff_zero_eq_eval_zero, hhσ0, map_zero]
  let ψ₂'' (p q : Fin 2 → K2) : K2 := ψ₂' p q + Polynomial.eval₂ ι ((qMul p q) 1) hσ +
    Polynomial.eval₂ ι (p 1) hσ + Polynomial.eval₂ ι (q 1) hσ
  have hψ₂''_coc : ∀ p q r, ψ₂'' p q + ψ₂'' (qMul p q) r = ψ₂'' q r + ψ₂'' p (qMul q r) := by
    intro p q r; have hqa1 : (qMul (qMul p q) r) 1 = (qMul p (qMul q r)) 1 := by
      simp only [qMul, cons_val_zero, cons_val_one]
      have hadd : ∀ u v w : K2, ∑ x ∈ S, (u + v) ^ (2 ^ x.1) * w ^ (2 ^ x.2) =
          ∑ x ∈ S, u ^ (2 ^ x.1) * w ^ (2 ^ x.2) +
            ∑ x ∈ S, v ^ (2 ^ x.1) * w ^ (2 ^ x.2) := fun u v w => by
        rw [← sum_add_distrib]; exact sum_congr rfl fun x _ => by rw [k2_add_pow_two_pow, add_mul]
      have haddR : ∀ u v w : K2, ∑ x ∈ S, u ^ (2 ^ x.1) * (v + w) ^ (2 ^ x.2) =
          ∑ x ∈ S, u ^ (2 ^ x.1) * v ^ (2 ^ x.2) +
            ∑ x ∈ S, u ^ (2 ^ x.1) * w ^ (2 ^ x.2) := fun u v w => by
        rw [← sum_add_distrib]; exact sum_congr rfl fun x _ => by rw [k2_add_pow_two_pow, mul_add]
      rw [hadd, haddR]; abel
    simp only [ψ₂'', hqa1]; have hc := hψ₂'_coc p q r
    set c1 := Polynomial.eval₂ ι ((qMul p q) 1) hσ; set c2 := Polynomial.eval₂ ι ((qMul q r) 1) hσ
    set c3 := Polynomial.eval₂ ι ((qMul p (qMul q r)) 1) hσ
    set a1 := Polynomial.eval₂ ι (p 1) hσ; set a2 := Polynomial.eval₂ ι (q 1) hσ
    set a3 := Polynomial.eval₂ ι (r 1) hσ
    calc ψ₂' p q + c1 + a1 + a2 + (ψ₂' (qMul p q) r + c3 + c1 + a3)
        = (ψ₂' p q + ψ₂' (qMul p q) r) + c3 + a1 + a2 + a3 + (c1 + c1) := by abel
      _ = (ψ₂' q r + ψ₂' p (qMul q r)) + c3 + a1 + a2 + a3 + (c2 + c2) := by
          rw [hc, k2_add_self, k2_add_self]
      _ = _ := by abel
  have hpp1 : ∀ u t, ψ₂'' ![u, 0] ![0, t] = 0 := fun u t => by
    simp [ψ₂'', h1, (hqMul_center t ![u, 0]).2, hhσ0K, k2_add_self]
  have hpp2 : ∀ t v, ψ₂'' ![0, t] ![v, 0] = Bform ![0, t] ![v, 0] := fun t v => by
    simp [ψ₂'', h2, (hqMul_center t ![v, 0]).1, hhσ0K, add_assoc, k2_add_self]
  have hpp0 : ∀ s t, ψ₂'' ![0, s] ![0, t] = σbi s t := by
    intro s t; have e1 : qMul ![0, s] ![0, t] = ![0, s + t] := by simp [(hqMul_center s ![0, t]).1]
    simp only [ψ₂'', e1, ← hσP_ev, hσ_dec, eval₂_add, eval₂_gaCob, cons_val_one]
    have hsum : eval₂ ι ![s, t] (∑ p ∈ Tσ, (X 0) ^ (2 ^ p.1) * (X 1) ^ (2 ^ p.2)) = σbi s t := by
      simp only [σbi, Kσ, eval₂_sum, eval₂_mul, eval₂_pow, eval₂_X, cons_val_zero, cons_val_one]
      rw [sum_image (fun p hp q hq h => Prod.ext h (by rw [← hTσ_diag p hp, ← hTσ_diag q hq, h]))]
      exact sum_congr rfl fun p hp => by rw [← hTσ_diag p hp]
    rw [hsum]; set C := Polynomial.eval₂ ι (s + t) hσ + Polynomial.eval₂ ι s hσ +
      Polynomial.eval₂ ι t hσ
    calc C + σbi s t + Polynomial.eval₂ ι (s + t) hσ + Polynomial.eval₂ ι s hσ +
          Polynomial.eval₂ ι t hσ
        = σbi s t + (C + (Polynomial.eval₂ ι (s + t) hσ + Polynomial.eval₂ ι s hσ +
            Polynomial.eval₂ ι t hσ)) := by abel
      _ = σbi s t + (C + C) := rfl
      _ = σbi s t := by rw [k2_add_self, add_zero]
  have hpp_wt : ∀ w s t, ψ₂'' ![w, s] ![0, t] = σbi s t := by
    intro w s t; have cc := hψ₂''_coc ![w, 0] ![0, s] ![0, t]
    have e1 : qMul ![w, 0] ![0, s] = ![w, s] := by simp [(hqMul_center s ![w, 0]).2]
    have e2 : qMul ![0, s] ![0, t] = ![0, s + t] := by simp [(hqMul_center s ![0, t]).1]
    rw [hpp1, zero_add, e1, hpp0, e2, hpp1, add_zero] at cc; exact cc
  have hpp_uvt : ∀ u v t, ψ₂'' ![u, 0] ![v, t] =
      ψ₂'' ![u, 0] ![v, 0] + σbi (∑ p ∈ S, u ^ (2 ^ p.1) * v ^ (2 ^ p.2)) t := by
    intro u v t; have cc := hψ₂''_coc ![u, 0] ![v, 0] ![0, t]
    have e1 : qMul ![v, 0] ![0, t] = ![v, t] := by simp [(hqMul_center t ![v, 0]).2]
    have e2 : qMul ![u, 0] ![v, 0] =
        ![u + v, ∑ p ∈ S, u ^ (2 ^ p.1) * v ^ (2 ^ p.2)] := by simp [qMul]
    rw [e1, e2, hpp_wt, hpp1, zero_add] at cc; exact cc.symm
  have hpp_utv : ∀ u t v, ψ₂'' ![u, t] ![v, 0] = ψ₂'' ![u, 0] ![v, 0] + Bform ![0, t] ![v, 0] +
        σbi (∑ p ∈ S, u ^ (2 ^ p.1) * v ^ (2 ^ p.2)) t := by
    intro u t v; have cc := hψ₂''_coc ![u, 0] ![0, t] ![v, 0]
    have e1 : qMul ![u, 0] ![0, t] = ![u, t] := by simp [(hqMul_center t ![u, 0]).2]
    have e2 : qMul ![0, t] ![v, 0] = ![v, t] := by simp [(hqMul_center t ![v, 0]).1]
    rw [hpp1, zero_add, e1, hpp2, e2, hpp_uvt] at cc
    rw [cc]; abel
  -- Build `α ∈ MvPolynomial (Fin 2) (ZMod 2)` with `α(u, v) = ψ₂'' ![u, 0] ![v, 0]`.
  let ψ₁Poly : MvPoly (Fin 2) F2 := ∑ p ∈ S, (X 0) ^ (2 ^ p.1) * (X 1) ^ (2 ^ p.2)
  let αPoly : MvPoly (Fin 2) F2 := aeval (elim ![X 0, 0] ![X 1, 0]) (T.psi 2) +
    aeval (elim ![X 0 + X 1, 0] ![0, ψ₁Poly])
      (T.psi 2) + Polynomial.aeval ψ₁Poly hσ
  have hα_ev : ∀ u v, eval₂ ι ![u, v] αPoly = ψ₂'' ![u, 0] ![v, 0] := by
    intro u v; have hpe : eval₂ ι ![u, v] ψ₁Poly = ∑ p ∈ S, u ^ (2 ^ p.1) * v ^ (2 ^ p.2) := by
      simp [ψ₁Poly, eval₂_sum, eval₂_mul, eval₂_pow]
    have hev : ∀ (p q : Fin 2 → MvPoly (Fin 2) F2), eval₂ ι ![u, v] (aeval (elim p q) (T.psi 2)) =
          ψ₂ev (fun i => eval₂ ι ![u, v] (p i))
            (fun i => eval₂ ι ![u, v] (q i)) := by
      intro p q
      rw [eval₂_iota_aeval]; dsimp only [ψ₂ev]; congr 1; ext s; cases s <;> rfl
    have hhe : eval₂ ι ![u, v] (Polynomial.aeval ψ₁Poly hσ) =
        Polynomial.eval₂ ι (eval₂ ι ![u, v] ψ₁Poly) hσ := by
      rw [Polynomial.aeval_def, eval₂_eq_sum, eval₂_eq_sum]
      simp [sum_def, eval₂_sum, eval₂_mul, eval₂_pow, eval₂_C]
    simp only [αPoly, ψ₂'', ψ₂', eval₂_add, hev, hhe, hpe,
      hhσ0K, add_zero, qMul, fsh, hz2, hψ₂_zR, cons_val_zero, cons_val_one,
      zero_add]
    have ev0 : ∀ (q : MvPoly (Fin 2) F2), (fun i : Fin 2 => eval₂ ι ![u, v]
          ((![q, 0] : Fin 2 → MvPoly (Fin 2) F2) i)) =
        ![eval₂ ι ![u, v] q, 0] := fun _ => by ext i; fin_cases i <;> simp
    have ev1 : ∀ (q : MvPoly (Fin 2) F2), (fun i : Fin 2 => eval₂ ι ![u, v]
          ((![0, q] : Fin 2 → MvPoly (Fin 2) F2) i)) =
        ![0, eval₂ ι ![u, v] q] := fun _ => by ext i; fin_cases i <;> simp
    simp [ev0, ev1, hpe]
  have h3cob : ∀ u v w : K2, eval₂ ι ![u, v] αPoly + eval₂ ι ![u + v, w] αPoly +
      eval₂ ι ![v, w] αPoly + eval₂ ι ![u, v + w] αPoly =
      (∑ j ∈ range M, evalAdd (A j) (∑ p ∈ S, u ^ (2 ^ p.1) * v ^ (2 ^ p.2)) * w ^ (2 ^ j)) +
      ∑ k ∈ Kσ, ((∑ p ∈ S, u ^ (2 ^ p.1) * w ^ (2 ^ p.2)) *
          ((∑ p ∈ S, u ^ (2 ^ p.1) * v ^ (2 ^ p.2)) +
            (∑ p ∈ S, v ^ (2 ^ p.1) * w ^ (2 ^ p.2)))) ^ (2 ^ k) := by
    intro u v w; simp only [hα_ev]; have cc := hψ₂''_coc ![u, 0] ![v, 0] ![w, 0]
    set p_uv := ∑ p ∈ S, u ^ (2 ^ p.1) * v ^ (2 ^ p.2)
    set p_vw := ∑ p ∈ S, v ^ (2 ^ p.1) * w ^ (2 ^ p.2)
    set p_uw := ∑ p ∈ S, u ^ (2 ^ p.1) * w ^ (2 ^ p.2)
    have e1 : qMul ![u, 0] ![v, 0] = ![u + v, p_uv] := by simp [qMul, p_uv]
    have e2 : qMul ![v, 0] ![w, 0] = ![v + w, p_vw] := by simp [qMul, p_vw]
    have hp_uvw : ∑ p ∈ S, (u + v) ^ (2 ^ p.1) * w ^ (2 ^ p.2) = p_uw + p_vw := by
      simp only [p_uw, p_vw, ← sum_add_distrib]
      exact sum_congr rfl fun p _ => by rw [k2_add_pow_two_pow, add_mul]
    have hp_uv_w : ∑ p ∈ S, u ^ (2 ^ p.1) * (v + w) ^ (2 ^ p.2) = p_uv + p_uw := by
      simp only [p_uv, p_uw, ← sum_add_distrib]
      exact sum_congr rfl fun p _ => by rw [k2_add_pow_two_pow, mul_add]
    have hgd := hγ_dec p_uv w
    rw [e1, e2, hpp_utv (u + v) p_uv w, hpp_uvt u (v + w) p_vw, hp_uvw, hp_uv_w, hgd] at cc
    have hσ_eq : σbi (p_uw + p_vw) p_uv + σbi (p_uv + p_uw) p_vw =
        ∑ k ∈ Kσ, (p_uw * (p_uv + p_vw)) ^ (2 ^ k) := by
      simp only [σbi, ← sum_add_distrib]; refine sum_congr rfl fun k _ => ?_
      rw [k2_add_pow_two_pow, k2_add_pow_two_pow, mul_pow, k2_add_pow_two_pow,
        add_mul, add_mul, mul_add]
      set X := p_uv ^ (2 ^ k) * p_vw ^ (2 ^ k)
      calc p_uw ^ (2 ^ k) * p_uv ^ (2 ^ k) + p_vw ^ (2 ^ k) * p_uv ^ (2 ^ k) +
            (p_uv ^ (2 ^ k) * p_vw ^ (2 ^ k) + p_uw ^ (2 ^ k) * p_vw ^ (2 ^ k))
          = p_uw ^ (2 ^ k) * p_uv ^ (2 ^ k) + p_uw ^ (2 ^ k) * p_vw ^ (2 ^ k) + (X + X) := by ring
        _ = _ := by rw [k2_add_self, add_zero]
    rw [← hσ_eq]
    set A1 := ψ₂'' ![u, 0] ![v, 0]; set A2 := ψ₂'' ![u + v, 0] ![w, 0]
    set A3 := ψ₂'' ![v, 0] ![w, 0]; set A4 := ψ₂'' ![u, 0] ![v + w, 0]
    set G := ∑ j ∈ range M, evalAdd (A j) p_uv * w ^ (2 ^ j)
    set S1 := σbi (p_uw + p_vw) p_uv; set S2 := σbi (p_uv + p_uw) p_vw; apply k2_eq_of_add_eq_zero
    calc A1 + A2 + A3 + A4 + (G + (S1 + S2))
        = (A1 + (A2 + G + S1)) + (A3 + (A4 + S2)) := by abel
      _ = 0 := by rw [cc, k2_add_self]
  exact cocycle_zero_of_biadd_three_coboundary S hSle hSeven hD1_zero M A hγ1 Kσ αPoly h3cob

/-- The quotient `Q = G / G₂` in `strictTower4_class3_false` has `S = ∅` (`T.psi 1 = 0`). -/
private lemma strictTower4_S_empty (T : StrictTower 4)
    (S : Finset (ℕ × ℕ)) (hSle : ∀ p ∈ S, p.1 ≤ p.2) (hSeven : (S.card : F2) = 0)
    (hψ1 : ∀ u v : K2, eval₂ ι (elim ![u] ![v]) (T.psi 1) = ∑ p ∈ S, u ^ (2 ^ p.1) * v ^ (2 ^ p.2))
    (hψ1_f2 : ∀ u v : K2, IsF2 u → IsF2 v → eval₂ ι (elim ![u] ![v]) (T.psi 1) =
        ι (S.card : F2) * u * v)
    (hf1_eq : eval₂ ι (elim ![0, 0, 1] ![0, 0, 1]) (T.psi 3) = 1)
    (hB01 : eval₂ ι (elim ![0, 1] ![1, 0]) (T.psi 2) +
      eval₂ ι (elim ![1, 0] ![0, 1]) (T.psi 2) = 1)
    (hψ₂_coc : ∀ p q r : Fin 2 → K2,
      let ψ₂ev (x y : Fin 2 → K2) : K2 := eval₂ ι (elim x y) (T.psi 2)
      let qMul (x y : Fin 2 → K2) : Fin 2 → K2 :=
        ![x 0 + y 0, x 1 + y 1 + ∑ s ∈ S, (x 0) ^ (2 ^ s.1) * (y 0) ^ (2 ^ s.2)]
      ψ₂ev p q + ψ₂ev (qMul p q) r = ψ₂ev q r + ψ₂ev p (qMul q r))
    (hβ_addL : ∀ t₁ t₂ : K2, ∀ p : Fin 2 → K2,
      let ψ₂ev (x y : Fin 2 → K2) : K2 := eval₂ ι (elim x y) (T.psi 2)
      let Bform (x y : Fin 2 → K2) : K2 := ψ₂ev x y + ψ₂ev y x
      Bform ![0, t₁ + t₂] p = Bform ![0, t₁] p + Bform ![0, t₂] p)
    (hβ_homR : ∀ (t : K2) (p q : Fin 2 → K2),
      let ψ₂ev (x y : Fin 2 → K2) : K2 := eval₂ ι (elim x y) (T.psi 2)
      let Bform (x y : Fin 2 → K2) : K2 := ψ₂ev x y + ψ₂ev y x
      let qMul (x y : Fin 2 → K2) : Fin 2 → K2 :=
        ![x 0 + y 0, x 1 + y 1 + ∑ s ∈ S, (x 0) ^ (2 ^ s.1) * (y 0) ^ (2 ^ s.2)]
      Bform ![0, t] (qMul p q) = Bform ![0, t] p + Bform ![0, t] q) : S = ∅ := by
  have : Fact (Nat.Prime 2) := ⟨prime_two⟩; have : CharP K2 2 := charP_K2
  let ψ₂ev (p q : Fin 2 → K2) : K2 := eval₂ ι (elim p q) (T.psi 2)
  let Bform (p q : Fin 2 → K2) : K2 := ψ₂ev p q + ψ₂ev q p
  let qMul (p q : Fin 2 → K2) : Fin 2 → K2 :=
    ![p 0 + q 0, p 1 + q 1 + ∑ s ∈ S, (p 0) ^ (2 ^ s.1) * (q 0) ^ (2 ^ s.2)]
  have hψ₂_zL : ∀ q, ψ₂ev 0 q = 0 := T.psi_zero_left 2
  have hψ₂_zR : ∀ p, ψ₂ev p 0 = 0 := T.psi_zero_right 2
  have hqMul_center : ∀ (t : K2) (p : Fin 2 → K2),
      qMul ![0, t] p = ![p 0, t + p 1] ∧ qMul p ![0, t] = ![p 0, p 1 + t] := fun t p =>
    ⟨by simp [qMul], by simp [qMul]⟩
  have hB01 : Bform ![0, 1] ![1, 0] = 1 := hB01
  have hψ₂_coc : ∀ p q r : Fin 2 → K2,
      ψ₂ev p q + ψ₂ev (qMul p q) r = ψ₂ev q r + ψ₂ev p (qMul q r) := hψ₂_coc
  have hβ_addL : ∀ t₁ t₂ : K2, ∀ p : Fin 2 → K2,
      Bform ![0, t₁ + t₂] p = Bform ![0, t₁] p + Bform ![0, t₂] p := hβ_addL
  have hβ_homR : ∀ (t : K2) (p q : Fin 2 → K2),
      Bform ![0, t] (qMul p q) = Bform ![0, t] p + Bform ![0, t] q := hβ_homR
  by_cases hdiag : ∀ p ∈ S, p.1 = p.2
  · -- Abelian `Q`: `Bform ![0, t] ![1, 0]` is a nonzero additive polynomial killing `ψ₁(u, u)`.
    have hq_sq : ∀ u : K2, qMul ![u, 0] ![u, 0] = ![0, ∑ p ∈ S, u ^ (2 ^ (p.1 + 1))] := by
      intro u; simp only [qMul, k2_add_self, zero_add]
      ext i; fin_cases i
      · rfl
      · simp only [cons_val_zero]; refine sum_congr rfl fun p hp => ?_
        rw [← hdiag p hp, ← pow_add, pow_succ, mul_two]
    have hq_comm : ∀ p q, qMul p q = qMul q p := by
      intro p q; simp only [qMul, add_comm (p 0), add_comm (p 1)]
      ext i; fin_cases i
      · rfl
      · change q 1 + p 1 + ∑ s ∈ S, (p 0) ^ (2 ^ s.1) * (q 0) ^ (2 ^ s.2) =
          q 1 + p 1 + ∑ s ∈ S, (q 0) ^ (2 ^ s.1) * (p 0) ^ (2 ^ s.2)
        congr 1; refine sum_congr rfl fun s hs => ?_
        rw [← hdiag s hs, mul_comm]
    have hB_sq : ∀ u : K2, Bform ![0, ∑ p ∈ S, u ^ (2 ^ (p.1 + 1))] ![1, 0] = 0 := by
      intro u
      rw [← hq_sq u]; simp only [Bform]; have c1 := hψ₂_coc ![1, 0] ![u, 0] ![u, 0]
      have c2 := hψ₂_coc ![u, 0] ![1, 0] ![u, 0]; have c3 := hψ₂_coc ![u, 0] ![u, 0] ![1, 0]
      rw [hq_comm ![1, 0] ![u, 0]] at c1 c2
      set X := ψ₂ev (qMul ![u, 0] ![1, 0]) ![u, 0]; set Y := ψ₂ev ![u, 0] (qMul ![u, 0] ![1, 0])
      set Z := ψ₂ev ![u, 0] ![u, 0]
      set A := ψ₂ev ![1, 0] ![u, 0]; set D := ψ₂ev ![u, 0] ![1, 0]
      set L1 := ψ₂ev (qMul ![u, 0] ![u, 0]) ![1, 0]; set L2 := ψ₂ev ![1, 0] (qMul ![u, 0] ![u, 0])
      have hcc : ((A + X) + (A + Y) + (Z + L1)) + ((Z + L2) + (D + X) + (D + Y)) = 0 := by
        rw [c1, ← c2, c3, k2_add_self]
      have hre : ((A + X) + (A + Y) + (Z + L1)) + ((Z + L2) + (D + X) + (D + Y)) =
          (L1 + L2) + (A + A) + (D + D) + (X + X) + (Y + Y) + (Z + Z) := by abel
      simpa only [hre, k2_add_self, add_zero] using hcc
    have hfPoly_ex : ∃ fPoly : Polynomial F2,
        ∀ t : K2, Polynomial.eval₂ ι t fPoly = Bform ![0, t] ![1, 0] :=
      ⟨aeval (elim ![0, Polynomial.X] ![1, 0]) (T.psi 2) +
        aeval (elim ![1, 0] ![0, Polynomial.X]) (T.psi 2), fun t => by
        simp only [Polynomial.eval₂_add, poly_eval₂_iota_aeval, Bform, ψ₂ev]
        have h1 : (fun s : Fin 2 ⊕ Fin 2 => Polynomial.eval₂ ι t
            ((elim ![0, Polynomial.X] ![1, (0 : Polynomial F2)]) s)) =
            elim ![0, t] ![1, 0] := by
          ext s; cases s with
          | inl i => fin_cases i <;> simp
          | inr i => fin_cases i <;> simp
        have h2 : (fun s : Fin 2 ⊕ Fin 2 => Polynomial.eval₂ ι t
            ((elim ![1, 0] ![0, (Polynomial.X : Polynomial F2)]) s)) =
            elim ![1, 0] ![0, t] := by
          ext s; cases s with
          | inl i => fin_cases i <;> simp
          | inr i => fin_cases i <;> simp
        rw [h1, h2]⟩
    obtain ⟨fPoly, hfPoly_ev⟩ := hfPoly_ex
    obtain ⟨Pf, hPf⟩ := exists_addPoly_of_additive_zmod2 fPoly
      (fun s t => by simp only [hfPoly_ev, hβ_addL])
    have hPf_ev : ∀ t, evalAdd Pf t = Bform ![0, t] ![1, 0] := fun t => by
      rw [← hfPoly_ev, ← hPf]; rfl
    have hPf_ne : Pf ≠ 0 := fun hz => by
      have h1 := hPf_ev 1; rw [hz, evalAdd_zero_left, hB01] at h1; exact zero_ne_one h1
    have hdp0 : (∑ p ∈ S, Polynomial.monomial (2 ^ (p.1 + 1)) (1 : K2)) = 0 := by
      have hqz : (∑ p ∈ S, (X 0 : MvPoly (Fin 1) F2) ^ (2 ^ (p.1 + 1))) = 0 := by
        refine compAdd_eq_zero hPf_ne ?_ (mvPoly_zmod2_eq_zero_of_eval₂ fun x => ?_)
        · simp only [map_sum, map_pow, eval_X, Pi.zero_apply]
          exact sum_eq_zero fun _ _ => zero_pow (by positivity)
        · rw [eval₂_compAdd, hPf_ev]; simpa [eval₂_sum, eval₂_pow] using hB_sq (x 0)
      apply poly_k2_eq_zero; intro u
      have hu := congr_arg (eval₂ ι ![u]) hqz
      simpa [eval₂_sum, eval₂_pow, eval_finsetSum] using hu
    exact eq_empty_of_forall_notMem fun p₀ hp₀ => by
      have hc := congr_arg (fun q : K2[X] => q.coeff (2 ^ (p₀.1 + 1))) hdp0
      simp only [finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at hc
      rw [sum_eq_single p₀] at hc
      · rw [if_pos rfl] at hc; exact one_ne_zero hc
      · intro p hp hne; rw [if_neg]; intro he
        have h1 : p.1 = p₀.1 := by have := pow_right_injective (by norm_num) he; omega
        exact hne (Prod.ext h1 (by rw [← hdiag p hp, ← hdiag p₀ hp₀, h1]))
      · intro hn; exact (hn hp₀).elim
  · -- Non-abelian `Q`: reduce to `cocycle_zero_of_biadd_three_coboundary`.
    obtain ⟨p_na, hp_na, hlt_na⟩ : ∃ p ∈ S, p.1 < p.2 := by
      by_contra hall
      apply hdiag; intro p hp
      have := hSle p hp
      by_contra hne; exact hall ⟨p, hp, by omega⟩
    let φ₁ (u v : K2) : K2 :=
      ∑ p ∈ S, (u ^ (2 ^ p.1) * v ^ (2 ^ p.2) + v ^ (2 ^ p.1) * u ^ (2 ^ p.2))
    have hq_comm_eq : ∀ u v : K2,
        qMul ![0, φ₁ u v] (qMul ![v, 0] ![u, 0]) = qMul ![u, 0] ![v, 0] := by
      intro u v; rw [(hqMul_center (φ₁ u v) _).1]
      simp only [qMul, cons_val_zero, cons_val_one, zero_add, add_comm v u, φ₁, sum_add_distrib]
      ext i; fin_cases i
      · rfl
      · dsimp only; set A := ∑ x ∈ S, u ^ (2 ^ x.1) * v ^ (2 ^ x.2)
        set D := ∑ x ∈ S, v ^ (2 ^ x.1) * u ^ (2 ^ x.2)
        calc A + D + D = A + (D + D) := by abel
          _ = A := by rw [k2_add_self, add_zero]
    -- Show `φ₁` is surjective onto `K2`.
    have hφ₁_surj : ∀ s : K2, ∃ u v : K2, φ₁ u v = s := by
      classical
      let Slt : Finset (ℕ × ℕ) := S.filter fun p => p.1 < p.2
      have hφ₁_lt : ∀ u v, φ₁ u v =
          ∑ p ∈ Slt, (u ^ (2 ^ p.1) * v ^ (2 ^ p.2) + v ^ (2 ^ p.1) * u ^ (2 ^ p.2)) := by
        intro u v; simp only [φ₁]; rw [← sum_subset (filter_subset (fun p : ℕ × ℕ => p.1 < p.2) S)]
        intro p hp hnp; have hnl : ¬ p.1 < p.2 := fun hl => hnp (mem_filter.mpr ⟨hp, hl⟩)
        have heq : p.1 = p.2 := by have := hSle p hp; omega
        rw [heq, mul_comm (v ^ _), k2_add_self]
      let F : MvPoly (Fin 2) K2 := ∑ p ∈ Slt, ((X 0) ^ (2 ^ p.1) * (X 1) ^ (2 ^ p.2) +
          (X 1) ^ (2 ^ p.1) * (X 0) ^ (2 ^ p.2))
      have hFne : F ≠ 0 := by
        intro hz
        set μ := single (0 : Fin 2) (2 ^ p_na.1) + single 1 (2 ^ p_na.2)
        have hc := congr_arg (coeff μ) hz
        have hmon : ∀ a d : ℕ, (X (0 : Fin 2) ^ a * X 1 ^ d : MvPoly (Fin 2) K2) =
            monomial (single 0 a + single 1 d) 1 := by
          intro a d; simp [X_pow_eq_monomial, monomial_mul]
        have hmon' : ∀ a d : ℕ, (X (1 : Fin 2) ^ a * X 0 ^ d : MvPoly (Fin 2) K2) =
            monomial (single 0 d + single 1 a) 1 := by
          intro a d; rw [mul_comm, hmon]
        simp only [F, hmon, hmon', coeff_sum, coeff_add, coeff_monomial, coeff_zero] at hc
        rw [sum_eq_single p_na] at hc
        · rw [if_pos rfl, if_neg] at hc
          · simp at hc
          · intro he; have c0 : 2 ^ p_na.2 = 2 ^ p_na.1 := by
              simpa [μ] using congr_arg (fun f : Fin 2 →₀ ℕ => f 0) he
            have := pow_right_injective (by norm_num : 1 < 2) c0; omega
        · intro p hp hne; have hplt := (mem_filter.mp hp).2; rw [if_neg, if_neg, add_zero]
          · intro he; have c0 : 2 ^ p.2 = 2 ^ p_na.1 := by
              simpa [μ] using congr_arg (fun f : Fin 2 →₀ ℕ => f 0) he
            have c1 : 2 ^ p.1 = 2 ^ p_na.2 := by
              simpa [μ] using congr_arg (fun f : Fin 2 →₀ ℕ => f 1) he
            have := pow_right_injective (by norm_num : 1 < 2) c0
            have := pow_right_injective (by norm_num : 1 < 2) c1; omega
          · intro he; have c0 : 2 ^ p.1 = 2 ^ p_na.1 := by
              simpa [μ] using congr_arg (fun f : Fin 2 →₀ ℕ => f 0) he
            have c1 : 2 ^ p.2 = 2 ^ p_na.2 := by
              simpa [μ] using congr_arg (fun f : Fin 2 →₀ ℕ => f 1) he
            exact hne (Prod.ext (pow_right_injective (by norm_num) c0)
              (pow_right_injective (by norm_num) c1))
        · intro hn; exact (hn (show p_na ∈ Slt from mem_filter.mpr ⟨hp_na, hlt_na⟩)).elim
      obtain ⟨xy, hxy⟩ : ∃ xy : Fin 2 → K2, eval xy F ≠ 0 := by
        by_contra hall
        exact hFne (mvPoly_k2_eq_zero F fun z => by by_contra hz; exact hall ⟨z, hz⟩)
      let u₀ := xy 0
      let q : K2[X] := ∑ p ∈ Slt, (Polynomial.monomial (2 ^ p.2) (u₀ ^ (2 ^ p.1)) +
          Polynomial.monomial (2 ^ p.1) (u₀ ^ (2 ^ p.2)))
      have hq_ev : ∀ v, q.eval v = φ₁ u₀ v := by
        intro v; rw [hφ₁_lt]; simp [q, eval_finsetSum, mul_comm]
      have hq0 : q.eval 0 = 0 := by
        rw [hq_ev, hφ₁_lt]; exact sum_eq_zero fun p _ => by
          simp [zero_pow (by positivity : 2 ^ p.1 ≠ 0), zero_pow (by positivity : 2 ^ p.2 ≠ 0)]
      have hqne : q.eval (xy 1) ≠ 0 := by rw [hq_ev, hφ₁_lt]; simpa [F] using hxy
      have hqpos : 0 < q.natDegree := by
        by_contra h0; have hd : q.natDegree = 0 := by omega
        rw [eq_C_of_natDegree_eq_zero hd] at hq0 hqne
        simp at hq0; simp [hq0] at hqne
      intro s; have hdeg : 0 < (q - Polynomial.C s).degree := by
        have hqnz : q ≠ 0 := fun hz => by simp [hz] at hqpos
        have hqd : (0 : WithBot ℕ) < q.degree := by
          rw [degree_eq_natDegree hqnz]; exact_mod_cast hqpos
        rw [degree_sub_eq_left_of_degree_lt (degree_C_le.trans_lt hqd)]; exact hqd
      obtain ⟨v, hv⟩ := IsAlgClosed.exists_root (q - Polynomial.C s) hdeg.ne'
      refine ⟨u₀, v, sub_eq_zero.mp ?_⟩
      rw [← hq_ev]; simpa [IsRoot] using hv
    -- Thus `Bform ![0, t] ![0, s] = 0` for all `t, s`.
    have hβ_center : ∀ t s : K2, Bform ![0, t] ![0, s] = 0 := by
      intro t s; obtain ⟨u, v, rfl⟩ := hφ₁_surj s
      have h := hβ_homR t ![0, φ₁ u v] (qMul ![v, 0] ![u, 0])
      rw [hq_comm_eq, hβ_homR, hβ_homR, add_comm (Bform ![0, t] ![v, 0])] at h
      set X := Bform ![0, t] ![u, 0] + Bform ![0, t] ![v, 0]
      calc Bform ![0, t] ![0, φ₁ u v]
          = (Bform ![0, t] ![0, φ₁ u v] + X) + X := by rw [add_assoc, k2_add_self, add_zero]
        _ = X + X := by rw [← h]
        _ = 0 := k2_add_self X
    -- Define bi-additive `γ(t, w) = Bform ![0, t] ![w, 0]`, with `γ(1, 1) = 1`.
    let γPoly : MvPoly (Fin 2) F2 :=
      aeval (elim ![0, MvPolynomial.X 0] ![MvPolynomial.X 1, 0]) (T.psi 2) +
        aeval (elim ![MvPolynomial.X 1, 0] ![0, MvPolynomial.X 0]) (T.psi 2)
    have hγ_ev : ∀ t w : K2, eval₂ ι ![t, w] γPoly = Bform ![0, t] ![w, 0] := by
      intro t w
      have hev : ∀ (p q : Fin 2 → MvPoly (Fin 2) F2),
          eval₂ ι ![t, w] (aeval (elim p q) (T.psi 2)) = ψ₂ev (fun i => eval₂ ι ![t, w] (p i))
              (fun i => eval₂ ι ![t, w] (q i)) := by
        intro p q; rw [eval₂_iota_aeval]; dsimp only [ψ₂ev]
        congr 1; ext s; cases s <;> rfl
      simp only [γPoly, eval₂_add, hev, Bform]
      congr 2 <;> (ext i; fin_cases i <;> simp)
    have hγ_addR : ∀ t w₁ w₂ : K2,
        Bform ![0, t] ![w₁ + w₂, 0] = Bform ![0, t] ![w₁, 0] + Bform ![0, t] ![w₂, 0] := by
      intro t w₁ w₂
      have hsplit : qMul ![w₁, 0] ![w₂, 0] =
          qMul ![w₁ + w₂, 0] ![0, ∑ p ∈ S, w₁ ^ (2 ^ p.1) * w₂ ^ (2 ^ p.2)] := by
        rw [(hqMul_center _ ![w₁ + w₂, 0]).2]; simp [qMul]
      have h := hβ_homR t ![w₁, 0] ![w₂, 0]
      rw [hsplit, hβ_homR, hβ_center, add_zero] at h; exact h
    obtain ⟨M, A, _, hγ_dec⟩ := biadd_poly_decomp γPoly
      (fun s t w => by simp only [hγ_ev, hβ_addL])
      (fun t w₁ w₂ => by simp only [hγ_ev, hγ_addR])
    have hγ1 : ∑ j ∈ range M, (A j).eval 1 = 1 := by
      have hev1 : ∀ U : Polynomial F2, evalAdd U 1 = ι (U.eval 1) := by
        intro U
        induction U using Polynomial.induction_on' with
        | add a d ha hd => simp [evalAdd_add_left, ha, hd]
        | monomial i c => simp [evalAdd, toAddPoly_monomial]
      have h := (hγ_ev 1 1).symm.trans (hγ_dec 1 1)
      rw [hB01] at h; simp only [one_pow, mul_one, hev1, ← map_sum] at h
      exact ι.injective (by simpa using h.symm)
    have hγ_dec' : ∀ t w : K2, Bform ![0, t] ![w, 0] =
        ∑ j ∈ range M, evalAdd (A j) t * w ^ (2 ^ j) := fun t w => by
      rw [← hγ_ev, hγ_dec]
    by_cases hφ1_one : ∃ v₀ : K2, φ₁ 1 v₀ ≠ 0
    · exact (strictTower4_nonabelian_b1_false T S hSeven hψ1 hψ1_f2 hf1_eq hB01 hβ_homR
        hβ_center hφ₁_surj M A hγ_dec' hφ1_one).elim
    · exact strictTower4_nonabelian_b2_false T S hSle hSeven hψ1 hψ₂_coc hβ_center M A
        hγ_dec' hγ1 hφ1_one

/-- Abelian quotient case (`S = ∅`, `Q = G_a^2`) for `strictTower4_class3_false`: Hilbert
Nullstellensatz embeds an irreducible curve into the finite alternating kernel `kerB`. -/
private lemma strictTower4_abelian_Q_false (T : StrictTower 4)
    (S : Finset (ℕ × ℕ)) (hS_empty : S = ∅)
    (hψ1 : ∀ u v : K2, eval₂ ι (elim ![u] ![v]) (T.psi 1) = ∑ p ∈ S, u ^ (2 ^ p.1) * v ^ (2 ^ p.2))
    (g₀F : TowerF2 T) (hg₀2 : (embedF2 T g₀F * embedF2 T g₀F).val 2 = 1)
    (hf1_eq : eval₂ ι (elim ![0, 0, 1] ![0, 0, 1]) (T.psi 3) = 1)
    (hB01 : eval₂ ι (elim ![0, 1] ![1, 0]) (T.psi 2) +
      eval₂ ι (elim ![1, 0] ![0, 1]) (T.psi 2) = 1)
    (hψ₂_coc : ∀ p q r : Fin 2 → K2,
      let ψ₂ev (x y : Fin 2 → K2) : K2 := eval₂ ι (elim x y) (T.psi 2)
      let qMul (x y : Fin 2 → K2) : Fin 2 → K2 :=
        ![x 0 + y 0, x 1 + y 1 + ∑ s ∈ S, (x 0) ^ (2 ^ s.1) * (y 0) ^ (2 ^ s.2)]
      ψ₂ev p q + ψ₂ev (qMul p q) r = ψ₂ev q r + ψ₂ev p (qMul q r)) : False := by
  have : Fact (Nat.Prime 2) := ⟨prime_two⟩; have : CharP K2 2 := charP_K2
  let ψ₂ev (p q : Fin 2 → K2) : K2 := eval₂ ι (elim p q) (T.psi 2)
  let Bform (p q : Fin 2 → K2) : K2 := ψ₂ev p q + ψ₂ev q p
  let qMul (p q : Fin 2 → K2) : Fin 2 → K2 :=
    ![p 0 + q 0, p 1 + q 1 + ∑ s ∈ S, (p 0) ^ (2 ^ s.1) * (q 0) ^ (2 ^ s.2)]
  have hψ₂_zL : ∀ q, ψ₂ev 0 q = 0 := T.psi_zero_left 2
  have hψ₂_zR : ∀ p, ψ₂ev p 0 = 0 := T.psi_zero_right 2
  have hB01 : Bform ![0, 1] ![1, 0] = 1 := hB01
  have hψ₂_coc : ∀ p q r : Fin 2 → K2,
      ψ₂ev p q + ψ₂ev (qMul p q) r = ψ₂ev q r + ψ₂ev p (qMul q r) := hψ₂_coc
  -- Step 4.3: Now `S = ∅`, so `T.psi 1 = 0` (`Q = G_a^2`), `Bform` is alternating bi-additive
  -- with finite left kernel `kerB`, and `G₂` is abelian over `K2`.
  have hqMul_add : ∀ p q : Fin 2 → K2, qMul p q = p + q := by
    intro p q; ext i; fin_cases i <;> simp [qMul, hS_empty]
  have hB_addL : ∀ p₁ p₂ q : Fin 2 → K2, Bform (p₁ + p₂) q = Bform p₁ q + Bform p₂ q := by
    intro p₁ p₂ q; have c1 := hψ₂_coc p₁ p₂ q
    have c2 := hψ₂_coc p₁ q p₂; have c3 := hψ₂_coc q p₁ p₂
    simp only [hqMul_add, add_comm q p₁] at c1 c2 c3; apply k2_eq_of_add_eq_zero; simp only [Bform]
    set X := ψ₂ev p₁ (p₂ + q); set Y := ψ₂ev (p₁ + q) p₂; set Z := ψ₂ev p₁ p₂
    have hstep : ψ₂ev (p₁ + p₂) q + ψ₂ev q (p₁ + p₂) +
          (ψ₂ev p₁ q + ψ₂ev q p₁ + (ψ₂ev p₂ q + ψ₂ev q p₂)) + ((Z + Z) + (Y + Y)) =
        ((Z + ψ₂ev (p₁ + p₂) q) + (ψ₂ev p₁ q + Y) + (ψ₂ev q p₁ + Y)) +
          (Z + ψ₂ev q (p₁ + p₂) + ψ₂ev p₂ q + ψ₂ev q p₂) := by abel
    have hrhs : ((Z + ψ₂ev (p₁ + p₂) q) + (ψ₂ev p₁ q + Y) + (ψ₂ev q p₁ + Y)) +
          (Z + ψ₂ev q (p₁ + p₂) + ψ₂ev p₂ q + ψ₂ev q p₂) = 0 := by
      rw [c1, c2, c3, add_comm q p₂]
      calc ((ψ₂ev p₂ q + X) + (ψ₂ev q p₂ + X) + (Z + ψ₂ev q (p₁ + p₂))) +
            (Z + ψ₂ev q (p₁ + p₂) + ψ₂ev p₂ q + ψ₂ev q p₂)
          = (X + X) + (Z + Z) + (ψ₂ev q (p₁ + p₂) + ψ₂ev q (p₁ + p₂)) +
            (ψ₂ev p₂ q + ψ₂ev p₂ q) + (ψ₂ev q p₂ + ψ₂ev q p₂) := by abel
        _ = 0 := by simp only [k2_add_self, add_zero]
    rw [hrhs, k2_add_self, k2_add_self, add_zero, add_zero] at hstep; exact hstep
  have hB_addR : ∀ p q₁ q₂ : Fin 2 → K2, Bform p (q₁ + q₂) = Bform p q₁ + Bform p q₂ := by
    intro p q₁ q₂; have hs : ∀ x y, Bform x y = Bform y x := fun _ _ => add_comm _ _
    rw [hs, hB_addL, hs q₁, hs q₂]
  have hB_alt : ∀ p : Fin 2 → K2, Bform p p = 0 := fun _ => k2_add_self _
  let swapSum : Fin 2 ⊕ Fin 2 ≃ Fin 2 ⊕ Fin 2 :=
    { toFun := Sum.swap, invFun := Sum.swap
      left_inv := Sum.swap_swap, right_inv := Sum.swap_swap }
  let ψ2P : MvPoly (Fin 2 ⊕ Fin 2) F2 := T.psi 2
  let βPoly : MvPoly (Fin 2 ⊕ Fin 2) F2 := ψ2P + rename swapSum ψ2P
  have hβP_ev : ∀ p q, eval₂ ι (elim p q) βPoly = Bform p q := by
    intro p q; simp only [βPoly, ψ2P, eval₂_add, eval₂_rename, Bform, ψ₂ev]
    congr 1; congr 1; ext s; cases s <;> rfl
  let kerB : Set (Fin 2 → K2) := {p | ∀ q, Bform p q = 0}; have hkerB_fin : kerB.Finite := by
    have hf := biadd_alt_ker_finite_of_f2_nonzero βPoly
      (fun p₁ p₂ q => by simp only [hβP_ev, hB_addL])
      (fun p q₁ q₂ => by simp only [hβP_ev, hB_addR])
      (fun p => by simp only [hβP_ev, hB_alt])
      ⟨![0, 1], ![1, 0], fun i => by fin_cases i <;> simp [IsF2],
        fun i => by fin_cases i <;> simp [IsF2], by rw [hβP_ev, hB01]; exact one_ne_zero⟩
    exact hf.subset fun p hp q => by rw [hβP_ev]; exact hp q
  have hcomm_G2 : ∀ g h : TowerK2 T,
      inG2 (gcomm g h) ∧ (gcomm g h).val 2 = Bform (takeFin 2 g.val) (takeFin 2 h.val) := by
    intro g h
    have hψ1z : ∀ u v, eval₂ ι (elim ![u] ![v]) (T.psi 1) = 0 := by intro u v; simp [hψ1, hS_empty]
    have hrel : g * h = gcomm g h * (h * g) := by simp [gcomm, mul_assoc]
    have h0 : (gcomm g h).val 0 = 0 := by
      have := congr_arg (fun z : TowerK2 T => z.val 0) hrel
      rw [tower4_mul_coord0, tower4_mul_coord0, add_comm (g.val 0), ← tower4_mul_coord0] at this
      exact right_eq_add.mp this
    have h1 : (gcomm g h).val 1 = 0 := by
      have := congr_arg (fun z : TowerK2 T => z.val 1) hrel
      have ht : ∀ z : Fin 4 → K2, takeFin 1 z = ![z 0] := fun _ => by ext j; fin_cases j; rfl
      simp only [tower4_mul_val, towerMul, ht, hψ1z, add_zero, add_comm (h.val 1)] at this
      exact right_eq_add.mp this
    refine ⟨⟨h0, h1⟩, ?_⟩
    have hc2 := congr_arg (fun z : TowerK2 T => z.val 2) hrel
    rw [(mul_inG2_left ⟨h0, h1⟩ (h * g)).2.2] at hc2; simp only [tower4_mul_val, towerMul] at hc2
    change g.val 2 + h.val 2 + ψ₂ev (takeFin 2 g.val) (takeFin 2 h.val) =
      (gcomm g h).val 2 + (h.val 2 + g.val 2 + ψ₂ev (takeFin 2 h.val) (takeFin 2 g.val)) at hc2
    apply k2_eq_of_add_eq_zero
    simp only [Bform]; set p1 := ψ₂ev (takeFin 2 g.val) (takeFin 2 h.val)
    set p2 := ψ₂ev (takeFin 2 h.val) (takeFin 2 g.val)
    have hstep : (gcomm g h).val 2 + (p1 + p2) + ((g.val 2 + g.val 2) + (h.val 2 + h.val 2)) =
        ((gcomm g h).val 2 + (h.val 2 + g.val 2 + p2)) + (g.val 2 + h.val 2 + p1) := by abel
    rw [← hc2] at hstep; simpa only [k2_add_self, add_zero] using hstep
  -- For any `p ∉ kerB` and any `s ∈ K2`, there exists `q ∈ K2^2` with `Bform p q = s`.
  have hB_surj : ∀ p : Fin 2 → K2, p ∉ kerB → Surjective (Bform p) := by
    intro p hp s; have hex : ∃ q₀ : Fin 2 → K2, Bform p q₀ ≠ 0 := by
      by_contra hall; exact hp fun q => by by_contra hne; exact hall ⟨q, hne⟩
    obtain ⟨q₀, hq₀⟩ := hex; let f : K2[X] := eval₂Hom Polynomial.C
      (elim (fun i => Polynomial.C (p i)) (fun i => Polynomial.C (q₀ i) * Polynomial.X))
      (MvPolynomial.map ι βPoly)
    have hf_ev : ∀ t : K2, f.eval t = Bform p (fun i => q₀ i * t) := by
      intro t; rw [← hβP_ev, ← eval_map]; dsimp only [f]
      induction (MvPolynomial.map ι βPoly) using MvPolynomial.induction_on with
      | C c => simp
      | add a d ha hd =>
        rw [map_add, eval_add, map_add]; exact congr_arg₂ (· + ·) ha hd
      | mul_X a u ha => simp only [map_mul, eval_mul, ha]; cases u <;> simp
    have hf0 : f.eval 0 = 0 := by
      rw [hf_ev]
      have : (fun i : Fin 2 => q₀ i * 0) = 0 := by ext i; simp
      rw [this]; simp [Bform, hψ₂_zL, hψ₂_zR]
    have hfpos : 0 < f.natDegree := by
      by_contra h0; rw [eq_C_of_natDegree_eq_zero (show f.natDegree = 0 by omega)] at hf0 hf_ev
      rw [Polynomial.eval_C] at hf0; apply hq₀
      have h1 := hf_ev 1; rw [hf0, Polynomial.eval_C] at h1; simpa only [mul_one] using h1.symm
    have hfnz : f ≠ 0 := fun hz => by simp [hz] at hfpos
    have hfd : (0 : WithBot ℕ) < f.degree := by rw [degree_eq_natDegree hfnz]; exact_mod_cast hfpos
    have hd : 0 < (f - Polynomial.C s).degree := by
      rw [degree_sub_eq_left_of_degree_lt (degree_C_le.trans_lt hfd)]; exact hfd
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (f - Polynomial.C s) hd.ne'
    exact ⟨fun i => q₀ i * t, sub_eq_zero.mp (by rw [← hf_ev]; simpa [IsRoot] using ht)⟩
  -- `G₂` is abelian over `K2`.
  have hG2_ab : ∀ h₁ h₂ : TowerK2 T, inG2 h₁ → inG2 h₂ → h₁ * h₂ = h₂ * h₁ := by
    intro h₁ h₂ hh₁ hh₂; have h01_nker : (![0, 1] : Fin 2 → K2) ∉ kerB := fun hk =>
      one_ne_zero (hB01.symm.trans (hk ![1, 0]))
    obtain ⟨q, hq⟩ := hB_surj ![0, 1] h01_nker (h₁.val 2); let g₁ : TowerK2 T := ⟨![0, 1, 0, 0]⟩
    let g₂ : TowerK2 T := ⟨![q 0, q 1, 0, 0]⟩
    let w := gcomm g₁ g₂
    obtain ⟨hwG, hw2⟩ := hcomm_G2 g₁ g₂
    have htg1 : takeFin 2 g₁.val = ![0, 1] := by ext i; fin_cases i <;> rfl
    have htg2 : takeFin 2 g₂.val = q := by ext i; fin_cases i <;> rfl
    rw [htg1, htg2, hq] at hw2; have hwh₂ : gcomm w h₂ = 1 := by
      have h1 : gcomm 1 h₂ = 1 := by simp [gcomm]
      have hx : gcomm g₁ h₂ * gcomm g₁⁻¹ h₂ = 1 := by
        rw [← gcomm_inG2_mul_left g₁ g₁⁻¹ hh₂, mul_inv_cancel, h1]
      have hy : gcomm g₂ h₂ * gcomm g₂⁻¹ h₂ = 1 := by
        rw [← gcomm_inG2_mul_left g₂ g₂⁻¹ hh₂, mul_inv_cancel, h1]
      calc gcomm (g₁ * g₂ * g₁⁻¹ * g₂⁻¹) h₂
          = gcomm g₁ h₂ * (gcomm g₂ h₂ * gcomm g₁⁻¹ h₂) * gcomm g₂⁻¹ h₂ := by
            simp only [gcomm_inG2_mul_left _ _ hh₂, mul_assoc]
        _ = (gcomm g₁ h₂ * gcomm g₁⁻¹ h₂) * (gcomm g₂ h₂ * gcomm g₂⁻¹ h₂) := by
            rw [gcomm_inG2_central g₂ hh₂]; group
        _ = 1 := by rw [hx, hy, mul_one]
    have hd : inG2 (w⁻¹ * h₁) := inG2_mul (inG2_inv hwG) hh₁; have hd2 : (w⁻¹ * h₁).val 2 = 0 := by
      rw [(mul_inG2_left (inG2_inv hwG) h₁).2.2, inv_coord2_of_inG2 hwG, hw2, k2_add_self]
    have hheq : h₁ = w * mkG1 T ((w⁻¹ * h₁).val 3) := by
      rw [← eq_mkG1_of_coords hd.1 hd.2 hd2]; group
    have hcm : w * h₂ = h₂ * w := by
      calc w * h₂ = gcomm w h₂ * (h₂ * w) := by simp [gcomm, mul_assoc]
        _ = h₂ * w := by rw [hwh₂, one_mul]
    rw [hheq, mul_assoc, mkG1_comm, ← mul_assoc, hcm, mul_assoc]
  -- Step 4.4: Irreducible plane-curve obstruction via Hilbert's Nullstellensatz.
  let Fev (z : K2) : K2 := eval₂ ι (elim ![0, 0, z] ![0, 0, z]) (T.psi 3)
  have hG2_sq : ∀ h : TowerK2 T, inG2 h → h * h = mkG1 T (Fev (h.val 2)) := by
    intro h hh; have m := mul_inG2_left hh h; have ht : takeFin 3 h.val = ![0, 0, h.val 2] := by
      ext i; fin_cases i
      · exact hh.1
      · exact hh.2
      · rfl
    apply TowerK2.ext; ext r; fin_cases r
    · simp [mkG1, m.1, hh.1]
    · simp [mkG1, m.2.1, hh.2]
    · simp [mkG1, m.2.2, k2_add_self]
    · simp [mkG1, tower4_mul_val, towerMul, ht, k2_add_self, Fev]
  let C1Poly : MvPoly (Fin 2) K2 := MvPolynomial.map ι
      (aeval (elim ![X 0, X 1, 0] ![0, 0, 1]) (T.psi 3) + aeval (elim ![0, 0, 1] ![X 0, X 1, 0])
          (T.psi 3)) + 1
  have hC1_zero : eval 0 C1Poly = 1 := by
    have hev : ∀ (p q : Fin 3 → MvPoly (Fin 2) F2), eval₂ ι 0 (aeval (elim p q) (T.psi 3)) =
          eval₂ ι
            (elim (fun i => eval₂ ι 0 (p i)) (fun i => eval₂ ι 0 (q i))) (T.psi 3) := by
      intro p q
      rw [eval₂_iota_aeval]; congr 1; ext s; cases s <;> rfl
    simp only [C1Poly, map_add, map_one, eval_map, hev]
    have hz : (fun i : Fin 3 => eval₂ ι (0 : Fin 2 → K2) ((![X 0, X 1, 0] :
          Fin 3 → MvPoly (Fin 2) F2) i)) = 0 := by ext i; fin_cases i <;> simp
    rw [hz, T.psi_zero_left 3, T.psi_zero_right 3, add_zero, zero_add]
  have hC1_comm : ∀ (p : Fin 2 → K2) (h : TowerK2 T), inG2 h → h.val 2 = 1 →
      (gcomm ⟨![p 0, p 1, 0, 0]⟩ h).val 3 + 1 = eval p C1Poly := by
    intro p h hh hh2; let h₀ : TowerK2 T := ⟨![0, 0, 1, 0]⟩
    have hh₀G : inG2 h₀ := ⟨rfl, rfl⟩; have hd : inG2 (h₀⁻¹ * h) := inG2_mul (inG2_inv hh₀G) hh
    have hd2 : (h₀⁻¹ * h).val 2 = 0 := by
      rw [(mul_inG2_left (inG2_inv hh₀G) h).2.2, inv_coord2_of_inG2 hh₀G, hh2]; exact k2_add_self 1
    set th := (h₀⁻¹ * h).val 3
    have hheq : h = h₀ * mkG1 T th := by rw [← eq_mkG1_of_coords hd.1 hd.2 hd2]; group
    let gp : TowerK2 T := ⟨![p 0, p 1, 0, 0]⟩; have hred : gcomm gp h = gcomm gp h₀ := by
      rw [hheq]; simp only [gcomm, mul_inv_rev]
      calc gp * (h₀ * mkG1 T th) * gp⁻¹ * ((mkG1 T th)⁻¹ * h₀⁻¹)
          = gp * h₀ * (mkG1 T th * gp⁻¹) * (mkG1 T th)⁻¹ * h₀⁻¹ := by group
        _ = gp * h₀ * gp⁻¹ * (mkG1 T th * (mkG1 T th)⁻¹) * h₀⁻¹ := by
            rw [mkG1_comm T th gp⁻¹]; group
        _ = gp * h₀ * gp⁻¹ * h₀⁻¹ := by rw [mul_inv_cancel, mul_one]
    rw [hred]; have hrel : gp * h₀ = mkG1 T ((gcomm gp h₀).val 3) * (h₀ * gp) := by
      rw [← gcomm_inG2_eq_mkG1 gp hh₀G]; simp [gcomm, mul_assoc]
    have hc3 := congr_arg (fun z : TowerK2 T => z.val 3) hrel
    rw [mkG1_mul_left] at hc3; simp only [tower4_mul_val, towerMul, gp, h₀] at hc3
    have hv3 : ∀ a b c d : K2, (![a, b, c, d] : Fin 4 → K2) 3 = d := fun _ _ _ _ => rfl
    simp only [hv3, zero_add] at hc3
    have ht1 : takeFin 3 (![p 0, p 1, 0, 0] : Fin 4 → K2) = ![p 0, p 1, 0] := by
      ext i; fin_cases i <;> rfl
    have ht2 : takeFin 3 (![0, 0, 1, 0] : Fin 4 → K2) = ![0, 0, 1] := by ext i; fin_cases i <;> rfl
    rw [ht1, ht2] at hc3
    have hev : ∀ (u v : Fin 3 → MvPoly (Fin 2) F2), eval₂ ι p (aeval (elim u v) (T.psi 3)) =
          eval₂ ι
            (elim (fun i => eval₂ ι p (u i)) (fun i => eval₂ ι p (v i))) (T.psi 3) := by
      intro u v
      rw [eval₂_iota_aeval]; congr 1; ext s; cases s <;> rfl
    simp only [C1Poly, map_add, map_one, eval_map, hev]; congr 1
    have e1 : (fun i : Fin 3 => eval₂ ι p (![X 0, X 1, 0] i)) = ![p 0, p 1, 0] := by
      ext i; fin_cases i <;> simp
    have e2 : (fun i : Fin 3 => eval₂ ι p
        ((![0, 0, 1] : Fin 3 → MvPoly (Fin 2) F2) i)) = ![0, 0, 1] := by
      ext i; fin_cases i <;> simp
    rw [e1, e2]; rw [hc3, add_assoc, k2_add_self, add_zero]
  -- Squaring polynomial `SPoly(p) = ψ₂(p, p)` satisfies `SPoly(0) = 0` and `SPoly(π₂ g₀) = 1`.
  let SPoly : MvPoly (Fin 2) K2 := MvPolynomial.map ι (aeval (elim X X) (T.psi 2))
  have hS_ev : ∀ p : Fin 2 → K2, eval p SPoly = ψ₂ev p p := by
    intro p; simp only [SPoly, eval_map]
    rw [eval₂_iota_aeval]; dsimp only [ψ₂ev]; congr 1; ext s; cases s <;> simp
  have hS_zero : eval 0 SPoly = 0 := by rw [hS_ev, hψ₂_zL]
  have hS_g₀ : eval (takeFin 2 (embedF2 T g₀F).val) SPoly = 1 := by
    rw [hS_ev]; have := hg₀2
    simp only [tower4_mul_val, towerMul, k2_add_self, zero_add] at this; exact this
  have hS_ne : SPoly ≠ 0 := fun hz => one_ne_zero (by rw [hz, map_zero] at hS_g₀; exact hS_g₀.symm)
  obtain ⟨fcts, hfcts_irr, hS_assoc⟩ := WfDvdMonoid.exists_factors SPoly hS_ne
  obtain ⟨uS, huS⟩ := hS_assoc; have huS0 : eval 0 (uS : MvPoly (Fin 2) K2) ≠ 0 := by
    intro hz
    have h1 : eval 0 ((uS : MvPoly (Fin 2) K2) * ((uS⁻¹ : (MvPoly (Fin 2) K2)ˣ) :
          MvPoly (Fin 2) K2)) = 1 := by
      rw [Units.mul_inv, map_one]
    rw [map_mul, hz, zero_mul] at h1; exact zero_ne_one h1
  have hprod_zero : eval 0 fcts.prod = 0 := by
    have := congr_arg (eval 0) huS
    rw [hS_zero, map_mul] at this; exact (mul_eq_zero.mp this).resolve_right huS0
  have hex_P : ∃ P ∈ fcts, eval 0 P = 0 := by
    rw [map_multiset_prod, Multiset.prod_eq_zero_iff] at hprod_zero
    exact Multiset.mem_map.mp hprod_zero
  obtain ⟨P, hPmem, hP0⟩ := hex_P; have hPirr : Irreducible P := hfcts_irr P hPmem
  have hPdvd : P ∣ SPoly := by
    obtain ⟨q, hq⟩ := Multiset.dvd_prod hPmem; exact ⟨q * uS, by rw [← huS, hq, mul_assoc]⟩
  -- Every `p ∈ V(P) \ kerB` satisfies `eval p C1Poly = 0`.
  have hVP_C1 : ∀ p : Fin 2 → K2, eval p P = 0 → p ∉ kerB → eval p C1Poly = 0 := by
    intro p hpP hpnk; have hSp : ψ₂ev p p = 0 := by
      rw [← hS_ev]; rcases hPdvd with ⟨q, hq⟩; rw [hq, map_mul, hpP, zero_mul]
    obtain ⟨q, hBpq⟩ := hB_surj p hpnk 1; let gp : TowerK2 T := ⟨![p 0, p 1, 0, 0]⟩
    let gq : TowerK2 T := ⟨![q 0, q 1, 0, 0]⟩
    have hgpsq : gp * gp = mkG1 T ((gp * gp).val 3) := by
      have ht1 : takeFin 1 gp.val = ![p 0] := by ext j; fin_cases j; rfl
      have htp : takeFin 2 gp.val = p := by ext i; fin_cases i <;> rfl
      refine eq_mkG1_of_coords (by rw [tower4_mul_coord0, k2_add_self])
        (by simp [tower4_mul_val, towerMul, gp, ht1, hψ1, hS_empty, k2_add_self]) ?_
      simpa [tower4_mul_val, towerMul, gp, htp, k2_add_self] using hSp
    have hlhs : gcomm (gp * gp) gq = 1 := by
      have hcm : gp * gp * gq = gq * (gp * gp) := by rw [hgpsq, mkG1_comm]
      simp [gcomm, hcm, mul_assoc]
    obtain ⟨hwG, hw2⟩ := hcomm_G2 gp gq
    have htp : takeFin 2 gp.val = p := by ext i; fin_cases i <;> rfl
    have htq : takeFin 2 gq.val = q := by ext i; fin_cases i <;> rfl
    rw [htp, htq, hBpq] at hw2; have hrhs := gcomm_sq_left gp gq (gcomm_inG2_central gp hwG)
    have hfe : Fev 1 = 1 := hf1_eq
    rw [hlhs, gcomm_inG2_eq_mkG1 gp hwG, hG2_sq _ hwG, hw2, hfe, mkG1_add] at hrhs
    have h3 : (gcomm gp (gcomm gp gq)).val 3 + 1 = 0 :=
      (congr_fun (congr_arg TowerK2.val hrhs) 3).symm
    rw [← hC1_comm p _ hwG hw2]; exact h3
  -- Hilbert's Nullstellensatz on the prime ideal `(P)` forces `V(P) ⊆ kerB`.
  have hVP_sub : {p : Fin 2 → K2 | eval p P = 0} ⊆ kerB := by
    intro pstar hpstar; by_contra hpnk
    classical
    have hidx : ∀ r ∈ hkerB_fin.toFinset, ∃ i : Fin 2, pstar i ≠ r i := by
      intro r hr; by_contra hall; apply hpnk
      have : pstar = r := funext fun i => by by_contra hi; exact hall ⟨i, hi⟩
      rw [this]; exact hkerB_fin.mem_toFinset.mp hr
    choose idx hidx_ne using hidx
    let KPoly : MvPoly (Fin 2) K2 := ∏ r ∈ hkerB_fin.toFinset.attach,
        (X (idx r.1 r.2) - C (r.1 (idx r.1 r.2)))
    have hPprime : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hPirr
    have : (Ideal.span ({P} : Set (MvPoly (Fin 2) K2))).IsPrime :=
      (span_singleton_prime hPprime.ne_zero).mpr hPprime
    have hmem : KPoly * C1Poly ∈ vanishingIdeal K2
        (zeroLocus K2 (Ideal.span ({P} : Set (MvPoly (Fin 2) K2)))) := by
      rw [mem_vanishingIdeal_iff]
      intro p hp; have hae : ∀ Q : MvPoly (Fin 2) K2, aeval p Q = eval p Q := fun _ => rfl
      have hpP : eval p P = 0 := (hae P).symm.trans (hp P (subset_span (Set.mem_singleton P)))
      rw [hae, map_mul]
      by_cases hpk : p ∈ kerB
      · have hpr : p ∈ hkerB_fin.toFinset := hkerB_fin.mem_toFinset.mpr hpk
        have hk0 : eval p KPoly = 0 := by
          simp only [KPoly, map_prod, map_sub, eval_X, eval_C]
          exact prod_eq_zero (mem_attach _ ⟨p, hpr⟩) (sub_self _)
        rw [hk0, zero_mul]
      · rw [hVP_C1 p hpP hpk, mul_zero]
    rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus] at hmem
    rcases Ideal.IsPrime.mem_or_mem ‹_› hmem with hkI | hcI
    · obtain ⟨q, hq⟩ := mem_span_singleton.mp hkI; have hev := congr_arg (eval pstar) hq
      rw [map_mul, hpstar, zero_mul] at hev
      simp only [KPoly, map_prod, map_sub, eval_X, eval_C, prod_eq_zero_iff, sub_eq_zero] at hev
      obtain ⟨⟨r, hr⟩, _, he⟩ := hev
      exact hidx_ne r hr he
    · obtain ⟨q, hq⟩ := mem_span_singleton.mp hcI; have hev := congr_arg (eval 0) hq
      rw [hC1_zero, map_mul, hP0, zero_mul] at hev; exact one_ne_zero hev
  -- Contradiction: `V(P)` is infinite while `kerB` is finite!
  exact infinite_zeroLocus_irreducible P hPirr (hkerB_fin.subset hVP_sub)

/-- Core geometric impossibility theorem: no strict central `G_a`-tower of length `4` over `ZMod 2`
has `ZMod 2`-points group of nilpotency class greater than `2`. -/
private theorem strictTower4_class3_false (T₀ : StrictTower 4)
    (hcls : ∃ a b c : TowerF2 T₀, a * gcomm b c ≠ gcomm b c * a) : False := by
  have : Fact (Nat.Prime 2) := ⟨prime_two⟩; have : CharP K2 2 := charP_K2
  -- Step 4.0: Apply Lazard's `H^2(G_a, G_a)` decomposition to `T₀.psi 1` and shear coordinate `1`.
  let φ₀ : MvPoly (Fin 2) F2 := aeval (elim ![X 0] ![X 1]) (T₀.psi 1)
  have hφ₀_ev : ∀ u v : K2, eval₂ ι ![u, v] φ₀ = eval₂ ι (elim ![u] ![v]) (T₀.psi 1) := by
    intro u v; simp only [φ₀, eval₂_iota_aeval]
    congr 1; ext s; cases s with | inl i => fin_cases i; simp | inr i => fin_cases i; simp
  have hφ₀_coc : IsGaTwoCocycle φ₀ := by
    have hev2 : ∀ {σ : Type} (f : Fin 2 → MvPoly σ F2) (x : σ → K2), eval₂ ι x (aeval f φ₀) =
          eval₂ ι ![eval₂ ι x (f 0), eval₂ ι x (f 1)] φ₀ := by
      intro σ f x
      rw [eval₂_iota_aeval]; congr 1; ext i; fin_cases i <;> rfl
    refine ⟨mvPoly_zmod2_eq_of_eval₂ fun x => ?_, ?_, ?_⟩
    · simp only [eval₂_add, hev2, cons_val_zero, cons_val_one, eval₂_X, hφ₀_ev]
      have ha := congr_fun (T₀.assoc ![x 0, 0, 0, 0] ![x 1, 0, 0, 0] ![x 2, 0, 0, 0]) 1
      have h0 : ∀ u v : K2, towerMul T₀.psi ![u, 0, 0, 0] ![v, 0, 0, 0] 0 = u + v :=
        fun u v => tower4_mul_coord0 T₀ ⟨![u, 0, 0, 0]⟩ ⟨![v, 0, 0, 0]⟩
      have ht : ∀ z : Fin 4 → K2, takeFin 1 z = ![z 0] := fun _ => by ext i; fin_cases i; rfl
      simp only [towerMul, ht, cons_val_one, cons_val_zero, zero_add, add_zero] at ha
      have hz : _ = _ := ha
      have h00 : ∀ u v : K2, u + v + eval₂ ι (elim (takeFin 0 ![u, 0, 0, 0])
          (takeFin 0 ![v, 0, 0, 0])) (T₀.psi 0) = u + v := fun u v => h0 u v
      simp only [h00] at hz; exact hz
    · apply Polynomial.map_injective ι ι.injective
      refine (poly_k2_eq_zero _ ?_).trans (Polynomial.map_zero ι).symm; intro u
      rw [Polynomial.eval_map]
      have : Polynomial.eval₂ ι u (aeval ![Polynomial.X, (0 : F2[X])] φ₀) =
          eval₂ ι ![u, 0] φ₀ := by
        induction φ₀ using MvPolynomial.induction_on with
        | C c => simp
        | add a b ha hb => simp [map_add, Polynomial.eval₂_add, eval₂_add, ha, hb]
        | mul_X a i ha =>
          simp only [map_mul, Polynomial.eval₂_mul, eval₂_mul, ha]
          fin_cases i <;> simp
      rw [this, hφ₀_ev]
      have hz : (![0] : Fin 1 → K2) = 0 := by ext i; fin_cases i; rfl
      rw [hz]; exact T₀.psi_zero_right 1 ![u]
    · apply Polynomial.map_injective ι ι.injective
      refine (poly_k2_eq_zero _ ?_).trans (Polynomial.map_zero ι).symm; intro v
      rw [Polynomial.eval_map]
      have : Polynomial.eval₂ ι v (aeval ![(0 : F2[X]), Polynomial.X] φ₀) =
          eval₂ ι ![0, v] φ₀ := by
        induction φ₀ using MvPolynomial.induction_on with
        | C c => simp
        | add a b ha hb => simp [map_add, Polynomial.eval₂_add, eval₂_add, ha, hb]
        | mul_X a i ha =>
          simp only [map_mul, Polynomial.eval₂_mul, eval₂_mul, ha]
          fin_cases i <;> simp
      rw [this, hφ₀_ev]
      have hz : (![0] : Fin 1 → K2) = 0 := by ext i; fin_cases i; rfl
      rw [hz]; exact T₀.psi_zero_left 1 ![v]
  obtain ⟨hsh, S, hhsh0, hSle, hφ₀_dec⟩ := ga_two_cocycle_decomp φ₀.totalDegree φ₀ le_rfl hφ₀_coc
  obtain ⟨T, ⟨isoT⟩, hTpsi1⟩ := shear_coord1 T₀ hsh hhsh0
  have hψ1 : ∀ u v : K2, eval₂ ι (elim ![u] ![v]) (T.psi 1) =
      ∑ p ∈ S, u ^ (2 ^ p.1) * v ^ (2 ^ p.2) := by
    intro u v
    rw [hTpsi1, ← hφ₀_ev, hφ₀_dec, eval₂_add,
      add_comm (eval₂ ι ![u, v] (gaCob hsh)), add_assoc, k2_add_self, add_zero]
    simp [eval₂_sum, eval₂_mul, eval₂_pow]
  -- Transport the class-3 witness from `TowerF2 T₀` to `TowerF2 T`.
  obtain ⟨a₀, b₀, c₀, hne₀⟩ := hcls; let aF : TowerF2 T := isoT a₀
  let bF : TowerF2 T := isoT b₀; let cF : TowerF2 T := isoT c₀
  have hneF : aF * gcomm bF cF ≠ gcomm bF cF * aF := by
    intro he; apply hne₀; apply isoT.injective
    have hmc : isoT (gcomm b₀ c₀) = gcomm bF cF := by simp [gcomm, bF, cF]
    simpa only [map_mul, hmc, aF] using he
  -- Step 4.1: Finite-group (Taussky) analysis in `TowerF2 T` embedded in `TowerK2 T`.
  let a : TowerK2 T := embedF2 T aF; let b : TowerK2 T := embedF2 T bF
  let c : TowerK2 T := embedF2 T cF; let w₀ : TowerK2 T := gcomm b c
  have hneK : gcomm a w₀ ≠ 1 := by
    intro h1; apply hneF
    apply embedF2_injective T
    have hc : a * w₀ = w₀ * a := by
      calc a * w₀ = (a * w₀ * a⁻¹ * w₀⁻¹) * (w₀ * a) := by group
        _ = 1 * (w₀ * a) := by change gcomm a w₀ * (w₀ * a) = _; rw [h1]
        _ = w₀ * a := one_mul _
    simpa [a, b, c, w₀, gcomm, map_mul, map_inv] using hc
  have hψ1_f2 : ∀ u v : K2, IsF2 u → IsF2 v →
      eval₂ ι (elim ![u] ![v]) (T.psi 1) = ι (S.card : F2) * u * v := by
    intro u v hu hv
    rcases (isF2_iff u).mp hu with rfl | rfl
    · rw [mul_zero, zero_mul, hψ1]
      exact sum_eq_zero fun p _ => by rw [zero_pow (by positivity), zero_mul]
    · rcases (isF2_iff v).mp hv with rfl | rfl
      · rw [mul_zero, hψ1]; exact sum_eq_zero fun p _ => by rw [zero_pow (by positivity), mul_zero]
      · simp [hψ1]
  have hf2_comm_inG2 : ∀ x y : TowerF2 T, inG2 (gcomm (embedF2 T x) (embedF2 T y)) := by
    intro x y; set gx := embedF2 T x; set gy := embedF2 T y
    have hxy0 : (gx * gy).val 0 = (gy * gx).val 0 := by
      rw [tower4_mul_coord0, tower4_mul_coord0, add_comm]
    have hxy1 : (gx * gy).val 1 = (gy * gx).val 1 := by
      have ht : ∀ z : Fin 4 → K2, takeFin 1 z = ![z 0] := fun _ => by ext i; fin_cases i; rfl
      have hx0 : IsF2 (gx.val 0) := isF2_iota (x.val 0)
      have hy0 : IsF2 (gy.val 0) := isF2_iota (y.val 0)
      simp only [tower4_mul_val, towerMul, ht, hψ1_f2 _ _ hx0 hy0, hψ1_f2 _ _ hy0 hx0]; ring
    have heq : gx * gy = gcomm gx gy * (gy * gx) := by simp [gcomm, mul_assoc]
    have hc0 : (gcomm gx gy).val 0 = 0 := by
      have := congr_arg (fun z : TowerK2 T => z.val 0) heq
      rw [tower4_mul_coord0, tower4_mul_coord0, add_comm (gx.val 0), ← tower4_mul_coord0] at this
      exact right_eq_add.mp this
    refine ⟨hc0, ?_⟩
    have := congr_arg (fun z : TowerK2 T => z.val 1) heq
    have ht0 : takeFin 1 (gcomm gx gy).val = 0 := by ext i; fin_cases i; exact hc0
    simp only [tower4_mul_val, towerMul, ht0, T.psi_zero_left, add_zero, hxy1] at this
    exact right_eq_add.mp this
  have hw₀_G2 : inG2 w₀ := hf2_comm_inG2 bF cF; have hw₀2_f2 : IsF2 (w₀.val 2) := by
    have : w₀ = embedF2 T (gcomm bF cF) := by simp [w₀, b, c, gcomm]
    rw [this]; exact isF2_iota _
  have hw₀2 : w₀.val 2 = 1 := by
    rcases (isF2_iff _).mp hw₀2_f2 with hz | h1
    · exfalso; apply hneK
      have hmk := eq_mkG1_of_coords hw₀_G2.1 hw₀_G2.2 hz
      have hcm : a * w₀ = w₀ * a := by rw [hmk, mkG1_comm]
      simp [gcomm, hcm]
    · exact h1
  -- Prove `(S.card : ZMod 2) = 0` (otherwise `Q(F_2) ≅ C_4` is cyclic and `[b, c] ∈ G₁`).
  have hSeven : (S.card : F2) = 0 := by
    rcases zmod2_eq_zero_or_one (S.card : F2) with h0 | h1
    · exact h0
    · exfalso
      let uF : TowerF2 T := ⟨![1, 0, 0, 0]⟩; let u : TowerK2 T := embedF2 T uF
      have hu_pow : ∀ x : TowerF2 T, ∃ m : Fin 4, inG2 ((u ^ m.1)⁻¹ * embedF2 T x) := by
        intro x
        have hu1 : u.val 0 = 1 ∧ u.val 1 = 0 := ⟨by simp [u, uF, embedF2], by simp [u, uF, embedF2]⟩
        have hu2 : (u * u).val 0 = 0 ∧ (u * u).val 1 = 1 := by
          have ht : ∀ z : Fin 4 → K2, takeFin 1 z = ![z 0] := fun _ => by ext i; fin_cases i; rfl
          refine ⟨by rw [tower4_mul_coord0, hu1.1, k2_add_self], ?_⟩
          simp [tower4_mul_val, towerMul, ht, hu1.1, hu1.2, hψ1_f2 1 1 (by simp [IsF2])
            (by simp [IsF2]), h1]
        have hu3 : (u * u * u).val 0 = 1 ∧ (u * u * u).val 1 = 1 := by
          have ht : ∀ z : Fin 4 → K2, takeFin 1 z = ![z 0] := fun _ => by ext i; fin_cases i; rfl
          refine ⟨by rw [tower4_mul_coord0, hu2.1, hu1.1, zero_add], ?_⟩
          have hz1 : takeFin 1 (u * u).val = 0 := by ext i; fin_cases i; exact hu2.1
          change (u * u).val 1 + u.val 1 + eval₂ ι (elim (takeFin 1 (u * u).val) (takeFin 1 u.val))
              (T.psi 1) = 1
          rw [hu2.2, hu1.2, hz1, T.psi_zero_left 1, add_zero, add_zero]
        have hmatch : ∃ m : Fin 4,
            (u ^ m.1).val 0 = (embedF2 T x).val 0 ∧ (u ^ m.1).val 1 = (embedF2 T x).val 1 := by
          rcases zmod2_eq_zero_or_one (x.val 0) with hx0 | hx0 <;>
            rcases zmod2_eq_zero_or_one (x.val 1) with hx1 | hx1
          · exact ⟨0, by simp [embedF2, hx0, tower4_one_val],
              by simp [embedF2, hx1, tower4_one_val]⟩
          · exact ⟨2, by simp [embedF2, hx0, sq, hu2.1], by simp [embedF2, hx1, sq, hu2.2]⟩
          · exact ⟨1, by simp [embedF2, hx0, hu1.1], by simp [embedF2, hx1, hu1.2]⟩
          · exact ⟨3, by simp [embedF2, hx0, pow_succ, hu3.1],
              by simp [embedF2, hx1, pow_succ, hu3.2]⟩
        obtain ⟨m, hm0, hm1⟩ := hmatch; refine ⟨m, ?_, ?_⟩
        · rw [tower4_mul_coord0, tower4_inv_coord0, hm0, k2_add_self]
        · have hinv := congr_fun (T.mul_inv_left (u ^ m.1).val) 1
          have ht : takeFin 1 (embedF2 T x).val = takeFin 1 (u ^ m.1).val := by
            ext i; fin_cases i; exact hm0.symm
          simp only [tower4_mul_val, towerMul, ht, ← hm1, Pi.zero_apply] at hinv ⊢; exact hinv
      obtain ⟨mb, hmb⟩ := hu_pow bF; obtain ⟨mc, hmc⟩ := hu_pow cF
      set hb := (u ^ mb.1)⁻¹ * b; set hc := (u ^ mc.1)⁻¹ * c
      have hb_eq : b = u ^ mb.1 * hb := by simp [hb]
      have hc_eq : c = u ^ mc.1 * hc := by simp [hc]
      have hcomm_mod : ∀ (p q h₁ h₂ : TowerK2 T), p * q = q * p → inG2 h₁ → inG2 h₂ →
          (gcomm (p * h₁) (q * h₂)).val 2 = (gcomm h₁ h₂).val 2 := by
        intro p q h₁ h₂ hpq hh₁ hh₂
        have hc1 : q * h₁ * q⁻¹ = gcomm q h₁ * h₁ := by simp [gcomm, mul_assoc]
        have hc2 : p * h₂ * p⁻¹ = gcomm p h₂ * h₂ := by simp [gcomm, mul_assoc]
        have hz1 := gcomm_inG2_eq_mkG1 q hh₁; have hz2 := gcomm_inG2_eq_mkG1 p hh₂
        set t1 := (gcomm q h₁).val 3; set t2 := (gcomm p h₂).val 3
        have hr1 : p * h₁ * (q * h₂) = p * q * (h₁ * h₂) * mkG1 T t1 := by
          have : h₁ * q = q * h₁ * mkG1 T t1 := by
            have hq : q * h₁ = mkG1 T t1 * h₁ * q := by
              rw [← hz1, ← hc1, mul_assoc, inv_mul_cancel, mul_one]
            calc h₁ * q = mkG1 T t1 * (mkG1 T t1 * h₁ * q) := by
                  rw [← mul_assoc, ← mul_assoc, mkG1_add, k2_add_self]
                  have h0 : mkG1 T 0 = 1 := TowerK2.ext (by ext r; fin_cases r <;> rfl)
                  rw [h0, one_mul]
              _ = mkG1 T t1 * (q * h₁) := by rw [← hq]
              _ = q * h₁ * mkG1 T t1 := mkG1_comm T t1 _
          calc p * h₁ * (q * h₂) = p * (h₁ * q) * h₂ := by group
            _ = p * q * h₁ * (mkG1 T t1 * h₂) := by rw [this]; group
            _ = p * q * (h₁ * h₂) * mkG1 T t1 := by rw [mkG1_comm T t1 h₂]; group
        have hr2 : q * h₂ * (p * h₁) = p * q * (h₂ * h₁) * mkG1 T t2 := by
          have : h₂ * p = p * h₂ * mkG1 T t2 := by
            have hp : p * h₂ = mkG1 T t2 * h₂ * p := by
              rw [← hz2, ← hc2, mul_assoc, inv_mul_cancel, mul_one]
            calc h₂ * p = mkG1 T t2 * (mkG1 T t2 * h₂ * p) := by
                  rw [← mul_assoc, ← mul_assoc, mkG1_add, k2_add_self]
                  have h0 : mkG1 T 0 = 1 := TowerK2.ext (by ext r; fin_cases r <;> rfl)
                  rw [h0, one_mul]
              _ = mkG1 T t2 * (p * h₂) := by rw [← hp]
              _ = p * h₂ * mkG1 T t2 := mkG1_comm T t2 _
          calc q * h₂ * (p * h₁) = q * (h₂ * p) * h₁ := by group
            _ = (q * p) * h₂ * (mkG1 T t2 * h₁) := by rw [this]; group
            _ = p * q * (h₂ * h₁) * mkG1 T t2 := by rw [hpq, mkG1_comm T t2 h₁]; group
        have hrel : gcomm (p * h₁) (q * h₂) =
            (p * q) * gcomm h₁ h₂ * (p * q)⁻¹ * mkG1 T (t1 + t2) := by
          have hinv_mk : (mkG1 T t2)⁻¹ = mkG1 T t2 := by
            apply mul_left_cancel (a := mkG1 T t2)
            rw [mul_inv_cancel, mkG1_add, k2_add_self]
            exact TowerK2.ext (by ext r; fin_cases r <;> rfl)
          calc gcomm (p * h₁) (q * h₂) = (p * h₁ * (q * h₂)) * (q * h₂ * (p * h₁))⁻¹ := by
                simp [gcomm, mul_assoc]
            _ = (p * q * (h₁ * h₂) * mkG1 T t1) * (p * q * (h₂ * h₁) * mkG1 T t2)⁻¹ := by
                rw [hr1, hr2]
            _ = p * q * (h₁ * h₂) * (mkG1 T t1 * ((mkG1 T t2)⁻¹ *
                ((h₂ * h₁)⁻¹ * (p * q)⁻¹))) := by group
            _ = p * q * (h₁ * h₂) * ((h₂ * h₁)⁻¹ * (p * q)⁻¹ * mkG1 T (t1 + t2)) := by
                rw [hinv_mk, ← mul_assoc (mkG1 T t1), mkG1_add, mkG1_comm]
            _ = (p * q) * gcomm h₁ h₂ * (p * q)⁻¹ * mkG1 T (t1 + t2) := by simp [gcomm, mul_assoc]
        have hch : inG2 (gcomm h₁ h₂) :=
          inG2_mul (inG2_mul (inG2_mul hh₁ hh₂) (inG2_inv hh₁)) (inG2_inv hh₂)
        have hcj : (p * q) * gcomm h₁ h₂ * (p * q)⁻¹ =
            gcomm (p * q) (gcomm h₁ h₂) * gcomm h₁ h₂ := by simp [gcomm, mul_assoc]
        rw [hrel, hcj, gcomm_inG2_eq_mkG1 (p * q) hch, mkG1_mul_right, mkG1_mul_left]; rfl
      have hc2 : w₀.val 2 = (gcomm hb hc).val 2 := by
        change (gcomm b c).val 2 = _
        conv_lhs => rw [hb_eq, hc_eq]
        exact hcomm_mod _ _ hb hc (by rw [← pow_add, ← pow_add, add_comm]) hmb hmc
      have hg2c : (gcomm hb hc).val 2 = 0 := by
        have h1 := (mul_inG2_left hmb hc).2.2
        have h2 := (mul_inG2_left (inG2_mul hmb hmc) hb⁻¹).2.2
        have h3 := (mul_inG2_left (inG2_mul (inG2_mul hmb hmc) (inG2_inv hmb)) hc⁻¹).2.2
        simp only [gcomm]; rw [h3, h2, h1, inv_coord2_of_inG2 hmb, inv_coord2_of_inG2 hmc]
        calc hb.val 2 + hc.val 2 + hb.val 2 + hc.val 2
            = (hb.val 2 + hb.val 2) + (hc.val 2 + hc.val 2) := by abel
          _ = 0 := by rw [k2_add_self, k2_add_self, add_zero]
      rw [hc2, hg2c] at hw₀2; exact zero_ne_one hw₀2
  -- Squares in `TowerF2 T` lie in `G₂`, `G₂(F_2)` is abelian, `F(1) = 1`, `∃ g₀, (g₀^2) 2 = 1`.
  have hf2_sq_inG2 : ∀ x : TowerF2 T, inG2 (embedF2 T x * embedF2 T x) := by
    intro x; set gx := embedF2 T x
    have ht : takeFin 1 gx.val = ![gx.val 0] := by ext i; fin_cases i; rfl
    refine ⟨by rw [tower4_mul_coord0, k2_add_self], ?_⟩
    have hgx0 : IsF2 (gx.val 0) := isF2_iota (x.val 0)
    simp [tower4_mul_val, towerMul, ht, hψ1_f2 _ _ hgx0 hgx0, hSeven, k2_add_self]
  let f1 : K2 := eval₂ ι (elim ![0, 0, 1] ![0, 0, 1]) (T.psi 3)
  have hg2_f2_mul3 : ∀ h₁ h₂ : TowerK2 T, inG2 h₁ → inG2 h₂ → IsF2 (h₁.val 2) → IsF2 (h₂.val 2) →
      (h₁ * h₂).val 3 = h₁.val 3 + h₂.val 3 + f1 * h₁.val 2 * h₂.val 2 := by
    intro h₁ h₂ hh₁ hh₂ hs₁ hs₂
    have ht : ∀ z : TowerK2 T, inG2 z → takeFin 3 z.val = ![0, 0, z.val 2] := by
      intro z hz; ext i; fin_cases i
      · exact hz.1
      · exact hz.2
      · rfl
    simp only [tower4_mul_val, towerMul, ht h₁ hh₁, ht h₂ hh₂]; congr 1
    rcases (isF2_iff _).mp hs₁ with r0 | r1
    · have hz : (![0, 0, (0 : K2)] : Fin 3 → K2) = 0 := by ext i; fin_cases i <;> rfl
      rw [r0, hz, T.psi_zero_left 3, mul_zero, zero_mul]
    · rcases (isF2_iff _).mp hs₂ with s0 | s1
      · have hz : (![0, 0, (0 : K2)] : Fin 3 → K2) = 0 := by ext i; fin_cases i <;> rfl
        rw [s0, hz, T.psi_zero_right 3, mul_zero]
      · rw [r1, s1, mul_one, mul_one]
  have hg2_f2_comm : ∀ h₁ h₂ : TowerK2 T, inG2 h₁ → inG2 h₂ →
      IsF2 (h₁.val 2) → IsF2 (h₂.val 2) → h₁ * h₂ = h₂ * h₁ := by
    intro h₁ h₂ hh₁ hh₂ hs₁ hs₂; have m1 := mul_inG2_left hh₁ h₂; have m2 := mul_inG2_left hh₂ h₁
    apply TowerK2.ext; ext r; fin_cases r
    · exact (m1.1.trans hh₂.1).trans (m2.1.trans hh₁.1).symm
    · exact (m1.2.1.trans hh₂.2).trans (m2.2.1.trans hh₁.2).symm
    · exact (m1.2.2.trans (add_comm _ _)).trans m2.2.2.symm
    · change (h₁ * h₂).val 3 = (h₂ * h₁).val 3
      rw [hg2_f2_mul3 h₁ h₂ hh₁ hh₂ hs₁ hs₂, hg2_f2_mul3 h₂ h₁ hh₂ hh₁ hs₂ hs₁]; ring
  have hg2_f2_sq : ∀ h : TowerK2 T, inG2 h → IsF2 (h.val 2) → h * h = mkG1 T (f1 * h.val 2) := by
    intro h hh hs; have m := mul_inG2_left hh h
    apply TowerK2.ext; ext r; fin_cases r
    · simp [mkG1, m.1, hh.1]
    · simp [mkG1, m.2.1, hh.2]
    · simp [mkG1, m.2.2, k2_add_self]
    · change (h * h).val 3 = f1 * h.val 2
      rw [hg2_f2_mul3 h h hh hh hs hs, k2_add_self, zero_add, mul_assoc, ← sq, hs]
  have hw₀_sq : w₀ * w₀ = mkG1 T f1 := by simpa [hw₀2] using hg2_f2_sq w₀ hw₀_G2 hw₀2_f2
  -- Show `b, c` span `Q(F_2)` and analyze `φ(g) = (gcomm g w₀).val 3`.
  let phi (g : TowerK2 T) : K2 := (gcomm g w₀).val 3
  have hphi_mk : ∀ g, gcomm g w₀ = mkG1 T (phi g) := fun g => gcomm_inG2_eq_mkG1 g hw₀_G2
  have hphi_mul : ∀ g₁ g₂, phi (g₁ * g₂) = phi g₁ + phi g₂ := by
    intro g₁ g₂; have := gcomm_inG2_mul_left g₁ g₂ hw₀_G2
    rw [hphi_mk, hphi_mk, hphi_mk, mkG1_add] at this
    exact congr_fun (congr_arg TowerK2.val this) 3
  have hphi_g2 : ∀ h, inG2 h → IsF2 (h.val 2) → phi h = 0 := by
    intro h hh hs; have hcm := hg2_f2_comm h w₀ hh hw₀_G2 hs hw₀2_f2
    have h1 : gcomm h w₀ = 1 := by simp [gcomm, hcm]
    change (gcomm h w₀).val 3 = 0; rw [h1]; rfl
  have hphi_a : phi a ≠ 0 := by
    intro hz; apply hneK
    rw [hphi_mk a, hz]; exact TowerK2.ext (by ext r; fin_cases r <;> rfl)
  have hbc_span : ∃ eb ec : F2,
      inG2 ((if eb = 1 then b else 1) * (if ec = 1 then c else 1) * a⁻¹) := by
    have hpi_ne : ∀ (p q : Fin 2 → F2),
        (bF.val 0 = p 0 ∧ bF.val 1 = p 1) → (cF.val 0 = q 0 ∧ cF.val 1 = q 1) →
        p ≠ 0 ∧ q ≠ 0 ∧ p ≠ q := by
      intro p q hp hq; have hnb : p ≠ 0 := by
        rintro rfl
        have hbG : inG2 b := ⟨by simp [b, embedF2, hp.1], by simp [b, embedF2, hp.2]⟩
        have hmk := gcomm_inG2_eq_mkG1 c hbG
        have hinv : w₀ = (gcomm c b)⁻¹ := by simp [w₀, gcomm, mul_assoc]
        have h2 : w₀.val 2 = 0 := by
          have : gcomm c b * w₀ = 1 := by rw [hinv, mul_inv_cancel]
          have := congr_arg (fun z : TowerK2 T => z.val 2) this
          rw [hmk, mkG1_mul_left, cons_val_two, tower4_one_val, Pi.zero_apply] at this; exact this
        exact one_ne_zero (hw₀2.symm.trans h2)
      have hnc : q ≠ 0 := by
        rintro rfl
        have hcG : inG2 c := ⟨by simp [c, embedF2, hq.1], by simp [c, embedF2, hq.2]⟩
        have hmk := gcomm_inG2_eq_mkG1 b hcG
        have : w₀.val 2 = 0 := by change (gcomm b c).val 2 = 0; rw [hmk]; rfl
        exact one_ne_zero (hw₀2.symm.trans this)
      refine ⟨hnb, hnc, ?_⟩
      rintro rfl
      have hcb : inG2 (b⁻¹ * c) := by
        have h0 : b.val 0 = c.val 0 := by simp [b, c, embedF2, hp.1, hq.1]
        have h1 : b.val 1 = c.val 1 := by simp [b, c, embedF2, hp.2, hq.2]
        refine ⟨by rw [tower4_mul_coord0, tower4_inv_coord0, h0, k2_add_self], ?_⟩
        have hi := congr_fun (T.mul_inv_left b.val) 1
        have ht : takeFin 1 c.val = takeFin 1 b.val := by ext i; fin_cases i; exact h0.symm
        simp only [tower4_mul_val, towerMul, ht, ← h1, Pi.zero_apply] at hi ⊢; exact hi
      set h := b⁻¹ * c; have hceq : c = b * h := by simp [h]
      have hw : w₀ = gcomm b h := by
        have hcent := gcomm_inG2_eq_mkG1 b hcb; have hconj : b * gcomm b h * b⁻¹ = gcomm b h := by
          rw [hcent, ← mkG1_comm T _ b, mul_assoc, mul_inv_cancel, mul_one]
        calc w₀ = b * (b * h) * b⁻¹ * (b * h)⁻¹ := by change b * c * b⁻¹ * c⁻¹ = _; rw [hceq]
          _ = b * (b * h * b⁻¹ * h⁻¹) * b⁻¹ := by group
          _ = gcomm b h := hconj
      have : w₀.val 2 = 0 := by rw [hw, gcomm_inG2_eq_mkG1 b hcb]; rfl
      exact one_ne_zero (hw₀2.symm.trans this)
    let pb : Fin 2 → F2 := ![bF.val 0, bF.val 1]; let pc : Fin 2 → F2 := ![cF.val 0, cF.val 1]
    let pa : Fin 2 → F2 := ![aF.val 0, aF.val 1]
    obtain ⟨hpb, hpc, hpbc⟩ := hpi_ne pb pc ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    have hgen : ∃ eb ec : F2, (if eb = 1 then pb else 0) + (if ec = 1 then pc else 0) = pa := by
      have h4 : pa = 0 ∨ pa = pb ∨ pa = pc ∨ pa = pb + pc := by
        classical
        by_contra hall
        have h0s : (0 : Fin 2 → F2) ≠ pb + pc := fun h => hpbc (by
          ext i; exact CharTwo.add_eq_zero.mp (congr_fun h.symm i))
        have hpbs : pb ≠ pb + pc := fun h => hpc (left_eq_add.mp h)
        have hpcs : pc ≠ pb + pc := fun h => hpb (right_eq_add.mp h)
        let S5 : Finset (Fin 2 → F2) := {pa, 0, pb, pc, pb + pc}; have hc5 : S5.card = 5 := by
          have m1 : pa ∉ ({0, pb, pc, pb + pc} : Finset (Fin 2 → F2)) := by
            simp only [mem_insert, mem_singleton]; exact hall
          have m2 : (0 : Fin 2 → F2) ∉ ({pb, pc, pb + pc} : Finset (Fin 2 → F2)) := by
            simp [hpb.symm, hpc.symm, h0s]
          have m3 : pb ∉ ({pc, pb + pc} : Finset (Fin 2 → F2)) := by simp [hpbc, hpbs]
          have m4 : pc ∉ ({pb + pc} : Finset (Fin 2 → F2)) := by simp [hpcs]
          simp only [S5, card_insert_of_notMem m1, card_insert_of_notMem m2,
            card_insert_of_notMem m3, card_insert_of_notMem m4,
            Finset.card_singleton]
        have hle : S5.card ≤ Fintype.card (Fin 2 → F2) := Finset.card_le_univ S5
        have hcard : Fintype.card (Fin 2 → F2) = 4 := by simp
        omega
      rcases h4 with h | h | h | h
      · exact ⟨0, 0, by simp [h]⟩
      · exact ⟨1, 0, by simp [h]⟩
      · exact ⟨0, 1, by simp [h]⟩
      · exact ⟨1, 1, by simp [h]⟩
    obtain ⟨eb, ec, heb⟩ := hgen; refine ⟨eb, ec, ?_⟩
    set g := (if eb = 1 then b else 1) * (if ec = 1 then c else 1)
    have hg0 : g.val 0 = a.val 0 := by
      have := congr_fun heb 0; have h00 := congr_arg ι this
      rcases zmod2_eq_zero_or_one eb with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one ec with rfl | rfl <;>
        simpa [g, a, b, c, pb, pc, pa, embedF2, tower4_mul_coord0, tower4_one_val,
          map_add] using h00
    have hg1 : g.val 1 = a.val 1 := by
      have h11 := congr_arg ι (congr_fun heb 1)
      have ht : ∀ z : Fin 4 → K2, takeFin 1 z = ![z 0] := fun _ => by ext i; fin_cases i; rfl
      have hbc1 : (b * c).val 1 = b.val 1 + c.val 1 := by
        have hb0 : IsF2 (b.val 0) := isF2_iota (bF.val 0)
        have hc0 : IsF2 (c.val 0) := isF2_iota (cF.val 0)
        simp [tower4_mul_val, towerMul, ht, hψ1_f2 _ _ hb0 hc0, hSeven]
      rcases zmod2_eq_zero_or_one eb with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one ec with rfl | rfl
      · simpa [g, a, pb, pc, pa, embedF2, tower4_one_val] using h11
      · simpa [g, a, c, pb, pc, pa, embedF2] using h11
      · simpa [g, a, b, pb, pc, pa, embedF2] using h11
      · simp only [g, ↓reduceIte]; rw [hbc1]
        simpa [a, b, c, pb, pc, pa, embedF2, map_add] using h11
    refine ⟨by rw [tower4_mul_coord0, hg0, tower4_inv_coord0, k2_add_self], ?_⟩
    have hi := congr_fun (T.mul_inv_right a.val) 1
    have ht : takeFin 1 g.val = takeFin 1 a.val := by ext i; fin_cases i; exact hg0
    simp only [tower4_mul_val, towerMul, ht, hg1, Pi.zero_apply] at hi ⊢; exact hi
  have hphi_bc : phi b ≠ 0 ∨ phi c ≠ 0 := by
    by_contra hboth
    have hpb : phi b = 0 := by by_contra h; exact hboth (Or.inl h)
    have hpc : phi c = 0 := by by_contra h; exact hboth (Or.inr h)
    obtain ⟨eb, ec, hG⟩ := hbc_span; set g := (if eb = 1 then b else 1) * (if ec = 1 then c else 1)
    have hgf2 : IsF2 ((g * a⁻¹).val 2) := by
      let gF : TowerF2 T := (if eb = 1 then bF else 1) * (if ec = 1 then cF else 1) * aF⁻¹
      have : g * a⁻¹ = embedF2 T gF := by
        rcases zmod2_eq_zero_or_one eb with rfl | rfl <;>
          rcases zmod2_eq_zero_or_one ec with rfl | rfl <;>
          simp [g, gF, a, b, c, map_mul, map_inv]
      rw [this]; exact isF2_iota _
    have h0 := hphi_g2 (g * a⁻¹) hG hgf2; have hpg : phi g = 0 := by
      rw [hphi_mul]; have h1 : phi 1 = 0 := hphi_g2 1 ⟨rfl, rfl⟩ (by simp [tower4_one_val, IsF2])
      rcases zmod2_eq_zero_or_one eb with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one ec with rfl | rfl <;>
        simp [hpb, hpc, h1]
    have hpai : phi a⁻¹ = phi a := by
      have := hphi_mul a a⁻¹
      rw [mul_inv_cancel, hphi_g2 1 ⟨rfl, rfl⟩ (by simp [tower4_one_val, IsF2])] at this
      exact (k2_eq_of_add_eq_zero this.symm).symm
    rw [hphi_mul, hpg, zero_add, hpai] at h0; exact hphi_a h0
  have hphi_f2 : ∀ x : TowerF2 T, IsF2 (phi (embedF2 T x)) := by
    intro x
    have : gcomm (embedF2 T x) w₀ = embedF2 T (gcomm x (gcomm bF cF)) := by simp [w₀, b, c, gcomm]
    change IsF2 ((gcomm (embedF2 T x) w₀).val 3)
    rw [this]; exact isF2_iota _
  have hf1_isF2 : IsF2 f1 := isF2_eval₂ _ fun s => by
    cases s with | inl i => fin_cases i <;> simp [IsF2] | inr i => fin_cases i <;> simp [IsF2]
  -- Helper evaluating `[x^2, y]` when `x, y ∈ TowerF2 T` and `[x, y] ∈ w₀ * G₁`.
  have hsq_comm : ∀ x y : TowerF2 T, let gx := embedF2 T x; let gy := embedF2 T y;
      (gcomm gx gy).val 2 = 1 →
      (gcomm (gx * gx) gy).val 3 = phi gx + f1 ∧ ((phi gy = 0 → (gcomm (gx * gx) gy).val 3 = 0) ∧
         (phi gx + f1 ≠ 0 → (gx * gx).val 2 = 1)) := by
    intro x y gx gy hxy2; set w := gcomm gx gy; have hwG : inG2 w := hf2_comm_inG2 x y
    have hww : ∃ t : K2, w = w₀ * mkG1 T t := by
      have hd : inG2 (w₀⁻¹ * w) := inG2_mul (inG2_inv hw₀_G2) hwG
      have hd2 : (w₀⁻¹ * w).val 2 = 0 := by
        rw [(mul_inG2_left (inG2_inv hw₀_G2) w).2.2, inv_coord2_of_inG2 hw₀_G2, hw₀2, hxy2,
          k2_add_self]
      exact ⟨(w₀⁻¹ * w).val 3, by rw [← eq_mkG1_of_coords hd.1 hd.2 hd2]; group⟩
    obtain ⟨tw, htw⟩ := hww; have hgw : gcomm gx w = mkG1 T (phi gx) := by
      have : gcomm gx w = gcomm gx w₀ := by
        rw [htw]; simp only [gcomm]; have hc1 := mkG1_comm T tw gx⁻¹
        have hinv : (w₀ * mkG1 T tw)⁻¹ = (mkG1 T tw)⁻¹ * w₀⁻¹ := mul_inv_rev _ _; rw [hinv]
        calc gx * (w₀ * mkG1 T tw) * gx⁻¹ * ((mkG1 T tw)⁻¹ * w₀⁻¹)
            = gx * w₀ * (mkG1 T tw * gx⁻¹) * (mkG1 T tw)⁻¹ * w₀⁻¹ := by group
          _ = gx * w₀ * gx⁻¹ * (mkG1 T tw * (mkG1 T tw)⁻¹) * w₀⁻¹ := by rw [hc1]; group
          _ = gx * w₀ * gx⁻¹ * w₀⁻¹ := by rw [mul_inv_cancel, mul_one]
      rw [this, hphi_mk]
    have hwsq : w * w = mkG1 T f1 := by simpa [hxy2] using hg2_f2_sq w hwG (by simp [hxy2, IsF2])
    have hlhs : gcomm (gx * gx) gy = mkG1 T (phi gx + f1) := by
      rw [gcomm_sq_left gx gy (gcomm_inG2_central gx hwG), hgw, hwsq, mkG1_add]
    have hlhs3 : (gcomm (gx * gx) gy).val 3 = phi gx + f1 := by rw [hlhs]; rfl
    refine ⟨hlhs3, fun hpy => ?_, fun hne => ?_⟩
    · have hsqG : inG2 (gx * gx) := hf2_sq_inG2 x; have hsq2 : IsF2 ((gx * gx).val 2) := by
        have : gx * gx = embedF2 T (x * x) := (map_mul _ _ _).symm
        rw [this]; exact isF2_iota _
      rcases (isF2_iff _).mp hsq2 with hz | h1
      · have hmk := eq_mkG1_of_coords hsqG.1 hsqG.2 hz
        have hcm : gx * gx * gy = gy * (gx * gx) := by rw [hmk, mkG1_comm]
        have : gcomm (gx * gx) gy = 1 := by simp [gcomm, hcm, mul_assoc]
        rw [this]; rfl
      · have hd : inG2 (w₀⁻¹ * (gx * gx)) := inG2_mul (inG2_inv hw₀_G2) hsqG
        have hd2 : (w₀⁻¹ * (gx * gx)).val 2 = 0 := by
          rw [(mul_inG2_left (inG2_inv hw₀_G2) _).2.2, inv_coord2_of_inG2 hw₀_G2, hw₀2, h1,
            k2_add_self]
        obtain ⟨ts, hts⟩ : ∃ ts, gx * gx = w₀ * mkG1 T ts :=
          ⟨_, by rw [← eq_mkG1_of_coords hd.1 hd.2 hd2]; group⟩
        have hgyw : gcomm gy (gx * gx) = gcomm gy w₀ := by
          rw [hts]; simp only [gcomm]; have hc1 := mkG1_comm T ts gy⁻¹; rw [mul_inv_rev]
          calc gy * (w₀ * mkG1 T ts) * gy⁻¹ * ((mkG1 T ts)⁻¹ * w₀⁻¹)
              = gy * w₀ * (mkG1 T ts * gy⁻¹) * (mkG1 T ts)⁻¹ * w₀⁻¹ := by group
            _ = gy * w₀ * gy⁻¹ * (mkG1 T ts * (mkG1 T ts)⁻¹) * w₀⁻¹ := by rw [hc1]; group
            _ = gy * w₀ * gy⁻¹ * w₀⁻¹ := by rw [mul_inv_cancel, mul_one]
        have h1' : gcomm gy (gx * gx) = 1 := by
          rw [hgyw, hphi_mk, hpy]; exact TowerK2.ext (by ext r; fin_cases r <;> rfl)
        have : gcomm (gx * gx) gy = 1 := by
          have : gcomm (gx * gx) gy = (gcomm gy (gx * gx))⁻¹ := by simp [gcomm, mul_assoc]
          rw [this, h1', inv_one]
        rw [this]; rfl
    · have hsqG : inG2 (gx * gx) := hf2_sq_inG2 x; have hsq2 : IsF2 ((gx * gx).val 2) := by
        have : gx * gx = embedF2 T (x * x) := (map_mul _ _ _).symm
        rw [this]; exact isF2_iota _
      rcases (isF2_iff _).mp hsq2 with hz | h1
      · exfalso; apply hne; rw [← hlhs3]
        have hmk := eq_mkG1_of_coords hsqG.1 hsqG.2 hz
        have hcm : gx * gx * gy = gy * (gx * gx) := by rw [hmk, mkG1_comm]
        have : gcomm (gx * gx) gy = 1 := by simp [gcomm, hcm, mul_assoc]
        rw [this]; rfl
      · exact h1
  have hcb2 : (gcomm c b).val 2 = 1 := by
    have : gcomm c b = w₀⁻¹ := by simp [w₀, gcomm, mul_assoc]
    rw [this, inv_coord2_of_inG2 hw₀_G2, hw₀2]
  have hbcc2 : (gcomm (embedF2 T (bF * cF)) c).val 2 = 1 := by
    have : gcomm (b * c) c = b * c * c * (b * c)⁻¹ * c⁻¹ := rfl
    have heq : gcomm (b * c) c = w₀ := by simp [w₀, gcomm, mul_assoc]
    simpa [b, c, map_mul, heq] using hw₀2
  have hf1_eq : f1 = 1 := by
    rcases (isF2_iff f1).mp hf1_isF2 with hf0 | hf1'
    · exfalso
      rcases (isF2_iff _).mp (hphi_f2 bF) with hpb | hpb <;>
        rcases (isF2_iff _).mp (hphi_f2 cF) with hpc | hpc
      · exact hphi_bc.elim (fun h => h hpb) (fun h => h hpc)
      · obtain ⟨h1, h2, _⟩ := hsq_comm cF bF hcb2
        rw [h2 hpb, hpc, hf0, add_zero] at h1; exact zero_ne_one h1
      · obtain ⟨h1, h2, _⟩ := hsq_comm bF cF hw₀2
        rw [h2 hpc, hpb, hf0, add_zero] at h1; exact zero_ne_one h1
      · obtain ⟨h1, h2, _⟩ := hsq_comm cF (bF * cF) (by
          have : gcomm c (embedF2 T (bF * cF)) = (gcomm (embedF2 T (bF * cF)) c)⁻¹ := by
            simp [gcomm, mul_assoc]
          rw [this, inv_coord2_of_inG2 (hf2_comm_inG2 (bF * cF) cF), hbcc2])
        have hpbc : phi (embedF2 T (bF * cF)) = 0 := by
          rw [map_mul, hphi_mul]; change phi b + phi c = 0; rw [hpb, hpc, k2_add_self]
        rw [h2 hpbc, hpc, hf0, add_zero] at h1; exact zero_ne_one h1
    · exact hf1'
  have hg₀_exists : ∃ g₀ : TowerF2 T, (embedF2 T g₀ * embedF2 T g₀).val 2 = 1 := by
    rcases (isF2_iff _).mp (hphi_f2 bF) with hpb | hpb
    · exact ⟨bF, (hsq_comm bF cF hw₀2).2.2 (by rw [hpb, hf1_eq, zero_add]; exact one_ne_zero)⟩
    · rcases (isF2_iff _).mp (hphi_f2 cF) with hpc | hpc
      · exact ⟨cF, (hsq_comm cF bF hcb2).2.2 (by rw [hpc, hf1_eq, zero_add]; exact one_ne_zero)⟩
      · refine ⟨bF * cF, (hsq_comm (bF * cF) cF hbcc2).2.2 ?_⟩
        have hpbc : phi (embedF2 T (bF * cF)) = 0 := by
          rw [map_mul, hphi_mul]; change phi b + phi c = 0; rw [hpb, hpc, k2_add_self]
        rw [hpbc, hf1_eq, zero_add]; exact one_ne_zero
  obtain ⟨g₀F, hg₀2⟩ := hg₀_exists
  -- Step 4.2: Prove `S = ∅`, i.e. `T.psi 1 = 0`, so `Q = G / G₂ = G_a^2` over `K2`.
  let ψ₂ev (p q : Fin 2 → K2) : K2 := eval₂ ι (elim p q) (T.psi 2)
  let Bform (p q : Fin 2 → K2) : K2 := ψ₂ev p q + ψ₂ev q p
  let qMul (p q : Fin 2 → K2) : Fin 2 → K2 :=
    ![p 0 + q 0, p 1 + q 1 + ∑ s ∈ S, (p 0) ^ (2 ^ s.1) * (q 0) ^ (2 ^ s.2)]
  have hψ₂_coc : ∀ p q r : Fin 2 → K2,
      ψ₂ev p q + ψ₂ev (qMul p q) r = ψ₂ev q r + ψ₂ev p (qMul q r) := by
    intro p q r
    have ha := congr_fun (T.assoc ![p 0, p 1, 0, 0] ![q 0, q 1, 0, 0] ![r 0, r 1, 0, 0]) 2
    have htm : ∀ x y : Fin 2 → K2,
        takeFin 2 (towerMul T.psi ![x 0, x 1, 0, 0] ![y 0, y 1, 0, 0]) = qMul x y := by
      intro x y; ext i
      have ht1 : ∀ z : Fin 2 → K2, takeFin 1 (![z 0, z 1, 0, 0] : Fin 4 → K2) = ![z 0] :=
        fun _ => by ext j; fin_cases j; rfl
      fin_cases i
      · exact tower4_mul_coord0 T ⟨![x 0, x 1, 0, 0]⟩ ⟨![y 0, y 1, 0, 0]⟩
      · simp [takeFin, towerMul, ht1, hψ1, qMul]
    have ht2 : ∀ x : Fin 2 → K2, takeFin 2 (![x 0, x 1, 0, 0] : Fin 4 → K2) = x := by
      intro x; ext i; fin_cases i <;> rfl
    have hvt : ∀ z : K2, Matrix.vecHead (Matrix.vecTail (![z, 0, 0] : Fin 3 → K2)) = 0 :=
      fun _ => rfl
    simpa only [towerMul, htm, ht2, cons_val_two, hvt, zero_add, add_zero] using ha
  have hψ₂_zL : ∀ q, ψ₂ev 0 q = 0 := T.psi_zero_left 2
  have hψ₂_zR : ∀ p, ψ₂ev p 0 = 0 := T.psi_zero_right 2
  have hqMul_center : ∀ (t : K2) (p : Fin 2 → K2),
      qMul ![0, t] p = ![p 0, t + p 1] ∧ qMul p ![0, t] = ![p 0, p 1 + t] := by
    intro t p
    have hz1 : ∑ s ∈ S, (0 : K2) ^ (2 ^ s.1) * (p 0) ^ (2 ^ s.2) = 0 :=
      sum_eq_zero fun s _ => by rw [zero_pow (by positivity), zero_mul]
    have hz2 : ∑ s ∈ S, (p 0) ^ (2 ^ s.1) * (0 : K2) ^ (2 ^ s.2) = 0 :=
      sum_eq_zero fun s _ => by rw [zero_pow (by positivity), mul_zero]
    exact ⟨by simp [qMul], by simp [qMul]⟩
  have hβ_homR : ∀ (t : K2) (p q : Fin 2 → K2),
      Bform ![0, t] (qMul p q) = Bform ![0, t] p + Bform ![0, t] q := by
    intro t p q; have c1 := hψ₂_coc ![0, t] p q
    have c2 := hψ₂_coc p ![0, t] q; have c3 := hψ₂_coc p q ![0, t]
    have hq1 : qMul ![0, t] p = qMul p ![0, t] := by
      rw [(hqMul_center t p).1, (hqMul_center t p).2, add_comm t]
    have hq2 : qMul ![0, t] q = qMul q ![0, t] := by
      rw [(hqMul_center t q).1, (hqMul_center t q).2, add_comm t]
    rw [hq1] at c1; rw [hq2] at c2
    set X := ψ₂ev (qMul p ![0, t]) q; set Y := ψ₂ev p (qMul q ![0, t]); set Z := ψ₂ev p q
    have hsum : (ψ₂ev ![0, t] p + X) + (ψ₂ev ![0, t] q + Y) + (Z + ψ₂ev (qMul p q) ![0, t]) =
        (Z + ψ₂ev ![0, t] (qMul p q)) + (ψ₂ev p ![0, t] + X) + (ψ₂ev q ![0, t] + Y) := by
      rw [c1, ← c2, c3]
    simp only [Bform]
    have hkey : ψ₂ev ![0, t] (qMul p q) + ψ₂ev (qMul p q) ![0, t] =
        (ψ₂ev ![0, t] p + ψ₂ev p ![0, t]) + (ψ₂ev ![0, t] q + ψ₂ev q ![0, t]) := by
      set L1 := ψ₂ev ![0, t] (qMul p q); set L2 := ψ₂ev (qMul p q) ![0, t]
      set R1 := ψ₂ev ![0, t] p; set R2 := ψ₂ev p ![0, t]
      set R3 := ψ₂ev ![0, t] q; set R4 := ψ₂ev q ![0, t]
      have h0 : L1 + L2 + ((R1 + R2) + (R3 + R4)) = 0 := by
        have hadd : ((Z + L1) + (R2 + X) + (R4 + Y)) + ((R1 + X) + (R3 + Y) + (Z + L2)) = 0 := by
          rw [hsum, k2_add_self]
        have hrearr : (((Z + L1) + (R2 + X) + (R4 + Y)) + ((R1 + X) + (R3 + Y) + (Z + L2))) =
            (L1 + L2 + ((R1 + R2) + (R3 + R4))) + (X + X) + (Y + Y) + (Z + Z) := by abel
        rw [hrearr, k2_add_self, k2_add_self, k2_add_self, add_zero, add_zero, add_zero] at hadd
        exact hadd
      exact k2_eq_of_add_eq_zero h0
    exact hkey
  have hβ_addL : ∀ (s t : K2) (p : Fin 2 → K2),
      Bform ![0, s + t] p = Bform ![0, s] p + Bform ![0, t] p := by
    intro s t p
    have hq : qMul ![0, s] ![0, t] = ![0, s + t] := by rw [(hqMul_center s ![0, t]).1]; simp
    have hsym : ∀ a b, Bform a b = Bform b a := fun a b => add_comm _ _
    have := hβ_homR s ![0, t] p -- use symmetry directly from 3 cocycles:
    clear this
    have c1 := hψ₂_coc ![0, s] ![0, t] p; have c2 := hψ₂_coc ![0, s] p ![0, t]
    have c3 := hψ₂_coc p ![0, s] ![0, t]; have hq1 : qMul ![0, s] p = qMul p ![0, s] := by
      rw [(hqMul_center s p).1, (hqMul_center s p).2, add_comm s]
    have hq2 : qMul ![0, t] p = qMul p ![0, t] := by
      rw [(hqMul_center t p).1, (hqMul_center t p).2, add_comm t]
    rw [hq] at c1 c3; rw [hq1] at c2; rw [← hq2] at c2
    set X := ψ₂ev ![0, s] (qMul ![0, t] p); set Y := ψ₂ev (qMul p ![0, s]) ![0, t]
    set Z := ψ₂ev ![0, s] ![0, t]
    have h0 : Bform ![0, s + t] p + (Bform ![0, s] p + Bform ![0, t] p) = 0 := by
      simp only [Bform]
      have hsum3 : ((Z + ψ₂ev ![0, s + t] p) + (ψ₂ev ![0, s] p + Y) + (ψ₂ev p ![0, s] + Y)) +
          (Z + ψ₂ev p ![0, s + t] + ψ₂ev ![0, t] p + ψ₂ev p ![0, t]) = 0 := by
        rw [c1, c2, c3]
        calc ((ψ₂ev ![0, t] p + X) + (ψ₂ev p ![0, t] + X) + (Z + ψ₂ev p ![0, s + t])) +
              (Z + ψ₂ev p ![0, s + t] + ψ₂ev ![0, t] p + ψ₂ev p ![0, t])
            = (X + X) + (Z + Z) + (ψ₂ev p ![0, s + t] + ψ₂ev p ![0, s + t]) +
              (ψ₂ev ![0, t] p + ψ₂ev ![0, t] p) + (ψ₂ev p ![0, t] + ψ₂ev p ![0, t]) := by abel
          _ = 0 := by simp only [k2_add_self, add_zero]
      have hre : ((Z + ψ₂ev ![0, s + t] p) + (ψ₂ev ![0, s] p + Y) + (ψ₂ev p ![0, s] + Y)) +
          (Z + ψ₂ev p ![0, s + t] + ψ₂ev ![0, t] p + ψ₂ev p ![0, t]) =
          (ψ₂ev ![0, s + t] p + ψ₂ev p ![0, s + t] +
            (ψ₂ev ![0, s] p + ψ₂ev p ![0, s] + (ψ₂ev ![0, t] p + ψ₂ev p ![0, t]))) +
            (Y + Y) + (Z + Z) := by abel
      rw [hre, k2_add_self, k2_add_self, add_zero, add_zero] at hsum3; exact hsum3
    exact k2_eq_of_add_eq_zero h0
  -- Check `Bform ![0, 1] ![1, 0] = 1` using `w₀.val 2 = 1`.
  have hB_bc : Bform (takeFin 2 b.val) (takeFin 2 c.val) = 1 := by
    have hrel : b * c = w₀ * (c * b) := by simp [w₀, gcomm, mul_assoc]
    have hc2 := congr_arg (fun z : TowerK2 T => z.val 2) hrel
    rw [(mul_inG2_left hw₀_G2 (c * b)).2.2, hw₀2] at hc2
    simp only [tower4_mul_val, towerMul] at hc2
    change b.val 2 + c.val 2 + ψ₂ev (takeFin 2 b.val) (takeFin 2 c.val) =
      1 + (c.val 2 + b.val 2 + ψ₂ev (takeFin 2 c.val) (takeFin 2 b.val)) at hc2
    have h0 : Bform (takeFin 2 b.val) (takeFin 2 c.val) + 1 = 0 := by
      simp only [Bform]
      set u := b.val 2; set v := c.val 2; set p1 := ψ₂ev (takeFin 2 b.val) (takeFin 2 c.val)
      set p2 := ψ₂ev (takeFin 2 c.val) (takeFin 2 b.val)
      calc p1 + p2 + 1 = (u + v + p1) + (u + v + p2 + 1) := by
            rw [show (u + v + p1) + (u + v + p2 + 1) = (p1 + p2 + 1) + (u + u) + (v + v) by abel,
              k2_add_self, k2_add_self, add_zero, add_zero]
        _ = (1 + (v + u + p2)) + (u + v + p2 + 1) := by rw [hc2]
        _ = (u + u) + (v + v) + (p2 + p2) + (1 + 1) := by abel
        _ = 0 := by simp only [k2_add_self, add_zero]
    exact k2_eq_of_add_eq_zero h0
  have hB01 : Bform ![0, 1] ![1, 0] = 1 := by
    have halt : ∀ p, Bform p p = 0 := fun p => k2_add_self _
    have hqF2 : ∀ p q : Fin 2 → K2, (∀ i, IsF2 (p i)) → (∀ i, IsF2 (q i)) → qMul p q = p + q := by
      intro p q hp hq; ext i; fin_cases i
      · rfl
      · have := hψ1_f2 (p 0) (q 0) (hp 0) (hq 0)
        rw [hψ1, hSeven, map_zero, zero_mul, zero_mul] at this; simp [qMul, this]
    have hB01_f2 : IsF2 (Bform ![0, 1] ![1, 0]) := by
      have h1 : IsF2 (ψ₂ev ![0, 1] ![1, 0]) := isF2_eval₂ _ fun s => by
        cases s with | inl i => fin_cases i <;> simp [IsF2] | inr i => fin_cases i <;> simp [IsF2]
      have h2 : IsF2 (ψ₂ev ![1, 0] ![0, 1]) := isF2_eval₂ _ fun s => by
        cases s with | inl i => fin_cases i <;> simp [IsF2] | inr i => fin_cases i <;> simp [IsF2]
      rcases (isF2_iff _).mp h1 with a | a <;> rcases (isF2_iff _).mp h2 with d | d <;>
        simp [Bform, a, d, IsF2, k2_add_self]
    rcases (isF2_iff _).mp hB01_f2 with hz | h1
    · exfalso
      have hvan : ∀ p q : Fin 2 → K2, (∀ i, IsF2 (p i)) → (∀ i, IsF2 (q i)) → Bform p q = 0 := by
        intro p q hp hq; have h0L : Bform 0 q = 0 := by simp [Bform, hψ₂_zL, hψ₂_zR]
        have h0R : Bform p 0 = 0 := by simp [Bform, hψ₂_zL, hψ₂_zR]
        have h11 : (![1, 1] : Fin 2 → K2) = qMul ![0, 1] ![1, 0] := by
          rw [hqF2 _ _ (fun i => by fin_cases i <;> simp [IsF2])
            (fun i => by fin_cases i <;> simp [IsF2])]
          ext i; fin_cases i <;> simp
        have hB01_11 : Bform ![0, 1] ![1, 1] = 0 := by rw [h11, hβ_homR, halt, hz, add_zero]
        have hB10_11 : Bform ![1, 0] ![1, 1] = 0 := by
          have : ![1, 0] = qMul ![0, 1] ![1, 1] := by
            rw [hqF2 _ _ (fun i => by fin_cases i <;> simp [IsF2])
              (fun i => by fin_cases i <;> simp [IsF2])]
            ext i; fin_cases i <;> simp [k2_add_self]
          clear this
          have hc1 := hψ₂_coc ![1, 0] ![0, 1] ![1, 0]
          have hq1 : qMul ![1, 0] ![0, 1] = ![1, 1] := by
            rw [hqF2 _ _ (fun i => by fin_cases i <;> simp [IsF2])
              (fun i => by fin_cases i <;> simp [IsF2])]; ext i; fin_cases i <;> simp
          have hq2 : qMul ![0, 1] ![1, 0] = ![1, 1] := by
            rw [hqF2 _ _ (fun i => by fin_cases i <;> simp [IsF2])
              (fun i => by fin_cases i <;> simp [IsF2])]; ext i; fin_cases i <;> simp
          rw [hq1, hq2] at hc1
          have he : ψ₂ev ![1, 0] ![0, 1] = ψ₂ev ![0, 1] ![1, 0] := (k2_eq_of_add_eq_zero hz).symm
          rw [he] at hc1
          exact k2_eq_of_add_eq_zero (by
            have := add_left_cancel hc1
            simp only [Bform, this, k2_add_self, add_zero])
        have h4 : ∀ x : Fin 2 → K2, (∀ i, IsF2 (x i)) →
            x = 0 ∨ x = ![1, 0] ∨ x = ![0, 1] ∨ x = ![1, 1] := by
          intro x hx
          rcases (isF2_iff _).mp (hx 0) with x0 | x0 <;>
            rcases (isF2_iff _).mp (hx 1) with x1 | x1
          · left; ext i; fin_cases i <;> simp [x0, x1]
          · right; right; left; ext i; fin_cases i <;> simp [x0, x1]
          · right; left; ext i; fin_cases i <;> simp [x0, x1]
          · right; right; right; ext i; fin_cases i <;> simp [x0, x1]
        have hsym : ∀ x y, Bform x y = Bform y x := fun _ _ => add_comm _ _
        rcases h4 p hp with rfl | rfl | rfl | rfl <;>
          rcases h4 q hq with rfl | rfl | rfl | rfl
        all_goals try simp only [h0L, h0R, halt, hz, hB01_11, hB10_11]
        · rw [hsym]; exact hz
        · rw [hsym]; exact hB10_11
        · rw [hsym]; exact hB01_11
      have := hvan (takeFin 2 b.val) (takeFin 2 c.val)
        (fun i => isF2_iota _) (fun i => isF2_iota _)
      exact one_ne_zero (hB_bc.symm.trans this)
    · exact h1
  have hS_empty : S = ∅ := strictTower4_S_empty T S hSle hSeven hψ1 hψ1_f2 hf1_eq hB01
    hψ₂_coc hβ_addL hβ_homR
  exact strictTower4_abelian_Q_false T S hS_empty hψ1 g₀F hg₀2 hf1_eq hB01 hψ₂_coc

end Obstruction


/-! ### Main theorems -/

/-- No finite group `Γ` of order `16 = 2^4` of nilpotency class greater than `2` (namely `D_16`,
`SD_16`, and `Q_16`) occurs as the `ZMod 2`-points of a `4`-dimensional unipotent algebraic group
over `ZMod 2`. -/
theorem not_unipotent_of_order16_class3 (Γ : Type) [Group Γ]
    (hcls : ∃ x y z : Γ, x * (y * z * y⁻¹ * z⁻¹) ≠ (y * z * y⁻¹ * z⁻¹) * x) :
    ¬ ∃ (m : MulPolynomial 2 4) (inv : InvPolynomial 2 4),
      @IsUnipotentGroupLaw 2 4 ⟨Nat.prime_two⟩ m inv ∧
      ∃ e : Γ ≃ (Fin 4 → ZMod 2), ∀ x y,
        e (x * y) = evalMul (RingHom.id (ZMod 2)) m (e x) (e y) := by
  rintro ⟨m, inv, hU, e, he⟩
  obtain ⟨T, ⟨iso⟩⟩ := exists_strictTower_iso m inv hU e he
  obtain ⟨x, y, z, hne⟩ := hcls
  refine strictTower4_class3_false T ⟨iso x, iso y, iso z, ?_⟩
  intro heq
  apply hne
  apply iso.injective
  simpa only [gcomm, map_mul, map_inv] using heq

/-- Speyer's conjectured counterexample: `DihedralGroup 8` (the dihedral group `D_16` of order
`16 = 2^4`) is not the `ZMod 2`-points of any `4`-dimensional unipotent algebraic group over
`ZMod 2`. -/
theorem dihedral16_not_unipotent :
    ¬ ∃ (m : MulPolynomial 2 4) (inv : InvPolynomial 2 4),
      @IsUnipotentGroupLaw 2 4 ⟨Nat.prime_two⟩ m inv ∧
      ∃ e : DihedralGroup 8 ≃ (Fin 4 → ZMod 2), ∀ x y,
        e (x * y) = evalMul (RingHom.id (ZMod 2)) m (e x) (e y) := by
  refine not_unipotent_of_order16_class3 (DihedralGroup 8)
    ⟨DihedralGroup.sr 0, DihedralGroup.sr 0, DihedralGroup.r 1, ?_⟩
  have hcomm : DihedralGroup.sr (0 : ZMod 8) * DihedralGroup.r 1 *
      (DihedralGroup.sr 0)⁻¹ * (DihedralGroup.r 1)⁻¹ = DihedralGroup.r (-2) := by
    simp only [DihedralGroup.sr_mul_r, DihedralGroup.inv_sr, DihedralGroup.inv_r,
      DihedralGroup.sr_mul_sr, DihedralGroup.r_mul_r, zero_add]
    congr 1
  rw [hcomm, DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr, zero_add, zero_sub, neg_neg]
  intro heq
  have hval : ((-2 : ZMod 8)).val = ((2 : ZMod 8)).val :=
    congr_arg ZMod.val (DihedralGroup.sr.inj heq)
  have hm2 : ((-2 : ZMod 8)).val = 6 := rfl
  have hp2 : ((2 : ZMod 8)).val = 2 := rfl
  omega

/-- Sharpness in dimension `3` (order `8 = 2^3`, nilpotency class `2`): the dihedral group
`D_8 = DihedralGroup 4` IS realized as the `ZMod 2`-points of the `3`-dimensional Heisenberg
unipotent group `U_3` over `ZMod 2`. -/
theorem dihedral8_unipotent_realizable :
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    Nat.card (DihedralGroup 4) = 2 ^ 3 ∧
    ∃ (m : MulPolynomial 2 3) (inv : InvPolynomial 2 3),
      IsUnipotentGroupLaw m inv ∧
      ∃ e : DihedralGroup 4 ≃ (Fin 3 → ZMod 2), ∀ x y,
        e (x * y) = evalMul (RingHom.id (ZMod 2)) m (e x) (e y) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : CharP K2 2 := charP_K2
  refine ⟨by rw [DihedralGroup.nat_card]; norm_num, ?_⟩
  let m : MulPolynomial 2 3 :=
    ![MvPolynomial.X (Sum.inl 0) + MvPolynomial.X (Sum.inr 0),
      MvPolynomial.X (Sum.inl 1) + MvPolynomial.X (Sum.inr 1),
      MvPolynomial.X (Sum.inl 2) + MvPolynomial.X (Sum.inr 2) +
        MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inr 1)]
  let inv : InvPolynomial 2 3 :=
    ![MvPolynomial.X 0, MvPolynomial.X 1,
      MvPolynomial.X 2 + MvPolynomial.X 0 * MvPolynomial.X 1]
  have hm_ev : ∀ {K : Type} [CommRing K] (c : ZMod 2 →+* K) (x y : Fin 3 → K),
      evalMul c m x y = ![x 0 + y 0, x 1 + y 1, x 2 + y 2 + x 0 * y 1] := by
    intro K _ c x y; ext i; fin_cases i <;> simp [evalMul, m]
  have hi_ev : ∀ {K : Type} [CommRing K] (c : ZMod 2 →+* K) (x : Fin 3 → K),
      evalInv c inv x = ![x 0, x 1, x 2 + x 0 * x 1] := by
    intro K _ c x; ext i; fin_cases i <;> simp [evalInv, inv]
  have hU : IsUnipotentGroupLaw m inv := by
    refine ⟨fun x y z => ?_, fun x => ⟨?_, ?_, ?_, ?_⟩, 2, fun x => ?_⟩
    · simp only [hm_ev]; ext i; fin_cases i <;> simp <;> ring
    · simp only [hm_ev]; ext i; fin_cases i <;> simp
    · simp only [hm_ev]; ext i; fin_cases i <;> simp
    · simp only [hm_ev, hi_ev]; ext i; fin_cases i
      · exact k2_add_self _
      · exact k2_add_self _
      · simp only [Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        calc x 2 + x 0 * x 1 + x 2 + x 0 * x 1
            = (x 2 + x 2) + (x 0 * x 1 + x 0 * x 1) := by abel
          _ = 0 := by rw [k2_add_self, k2_add_self, add_zero]
    · simp only [hm_ev, hi_ev]; ext i; fin_cases i
      · exact k2_add_self _
      · exact k2_add_self _
      · simp only [Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        calc x 2 + (x 2 + x 0 * x 1) + x 0 * x 1
            = (x 2 + x 2) + (x 0 * x 1 + x 0 * x 1) := by abel
          _ = 0 := by rw [k2_add_self, k2_add_self, add_zero]
    · have h2 : productPower 0 (evalMul ι m) x 2 = ![0, 0, x 0 * x 1] := by
        change evalMul ι m (evalMul ι m 0 x) x = _
        simp only [hm_ev]; ext i; fin_cases i <;> simp [k2_add_self]
      have h4 : productPower 0 (evalMul ι m) x 4 = 0 := by
        change evalMul ι m (evalMul ι m (productPower 0 (evalMul ι m) x 2) x) x = 0
        rw [h2]; simp only [hm_ev]; ext i; fin_cases i <;> simp [add_assoc, k2_add_self]
      exact h4
  let toVec : DihedralGroup 4 → (Fin 3 → ZMod 2)
    | DihedralGroup.r j =>
      if j.val = 0 then ![0, 0, 0]
      else if j.val = 1 then ![1, 1, 0]
      else if j.val = 2 then ![0, 0, 1]
      else ![1, 1, 1]
    | DihedralGroup.sr j =>
      if j.val = 0 then ![1, 0, 0]
      else if j.val = 1 then ![0, 1, 1]
      else if j.val = 2 then ![1, 0, 1]
      else ![0, 1, 0]
  let fromVec (v : Fin 3 → ZMod 2) : DihedralGroup 4 :=
    if v 0 = 0 then
      if v 1 = 0 then (if v 2 = 0 then DihedralGroup.r 0 else DihedralGroup.r 2)
      else (if v 2 = 0 then DihedralGroup.sr 3 else DihedralGroup.sr 1)
    else
      if v 1 = 0 then (if v 2 = 0 then DihedralGroup.sr 0 else DihedralGroup.sr 2)
      else (if v 2 = 0 then DihedralGroup.r 1 else DihedralGroup.r 3)
  refine ⟨m, inv, hU, {
    toFun := toVec
    invFun := fromVec
    left_inv := fun g => by
      cases g with
      | r j => fin_cases j <;> rfl
      | sr j => fin_cases j <;> rfl
    right_inv := fun v => by
      ext i
      have hv : ∀ a b c : ZMod 2, toVec (fromVec ![a, b, c]) = ![a, b, c] := by
        intro a b c
        rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
          rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
          rcases zmod2_eq_zero_or_one c with rfl | rfl <;>
          (ext j; fin_cases j <;> rfl)
      have hveq : v = ![v 0, v 1, v 2] := by ext j; fin_cases j <;> rfl
      have hres : toVec (fromVec v) = v :=
        (congr_arg (fun w => toVec (fromVec w)) hveq).trans
          ((hv (v 0) (v 1) (v 2)).trans hveq.symm)
      exact congr_fun hres i }, ?_⟩
  have hm_f2 : ∀ a b : Fin 3 → ZMod 2,
      evalMul (RingHom.id (ZMod 2)) m a b = ![a 0 + b 0, a 1 + b 1, a 2 + b 2 + a 0 * b 1] :=
    fun a b => hm_ev (RingHom.id (ZMod 2)) a b
  intro x y; rw [hm_f2]
  cases x with
  | r j =>
    cases y with
    | r l => fin_cases j <;> fin_cases l <;> (ext i; fin_cases i <;> rfl)
    | sr l => fin_cases j <;> fin_cases l <;> (ext i; fin_cases i <;> rfl)
  | sr j =>
    cases y with
    | r l => fin_cases j <;> fin_cases l <;> (ext i; fin_cases i <;> rfl)
    | sr l => fin_cases j <;> fin_cases l <;> (ext i; fin_cases i <;> rfl)

/-- Negative resolution of MathOverflow 262745 (Speyer, 2017) and MathOverflow 69397 (Georges,
2011): not every finite group of order `p ^ n` occurs as the `ZMod p`-points of an `n`-dimensional
unipotent algebraic group over `ZMod p`. -/
theorem mathoverflow_262745 :
    ¬ (∀ (p n : ℕ) [Fact p.Prime] (Γ : Type) [Group Γ] [Finite Γ],
        Nat.card Γ = p ^ n →
        ∃ (m : MulPolynomial p n) (inv : InvPolynomial p n),
          IsUnipotentGroupLaw m inv ∧
          ∃ e : Γ ≃ (Fin n → ZMod p), ∀ x y,
            e (x * y) = evalMul (RingHom.id (ZMod p)) m (e x) (e y)) := by
  intro hall
  have hcard : Nat.card (DihedralGroup 8) = 2 ^ 4 := by
    rw [DihedralGroup.nat_card]; norm_num
  exact dihedral16_not_unipotent (@hall 2 4 ⟨Nat.prime_two⟩ (DihedralGroup 8) _ inferInstance hcard)

end Mathoverflow262745

private lemma Mathoverflow262745.productPower_eq_oma {A : Type} (idA : A) (mul : A → A → A)
    (x : A) : ∀ k : ℕ, OMA.S_mo_262745.productPower idA mul x k =
      Mathoverflow262745.productPower idA mul x k
  | 0 => rfl
  | k + 1 => by
    simp [OMA.S_mo_262745.productPower, Mathoverflow262745.productPower,
      Mathoverflow262745.productPower_eq_oma idA mul x k]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_262745.main) := by
  intro hall
  refine Mathoverflow262745.mathoverflow_262745 fun p n hp Γ hG hF hcard => ?_
  obtain ⟨m, inv, ⟨ha, hi, k, hk⟩, e, he⟩ := @hall p n hp Γ hG hF hcard
  refine ⟨m, inv, ⟨ha, hi, k, fun x => ?_⟩, e, he⟩
  exact (Mathoverflow262745.productPower_eq_oma (0 : Fin n → AlgebraicClosure (ZMod p))
    (OMA.S_mo_262745.evalMul (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) m)
    x (p ^ k)).symm.trans (hk x)
