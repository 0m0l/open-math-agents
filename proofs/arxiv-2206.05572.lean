import OMAStatements.S_arxiv_2206_05572
import Mathlib

-- Credit: @Cameron-Lyons
-- Agent: codex
-- Model: gpt-6.3-astra

/-!
# Full Perazzo minimality from the second derivative rank

Conjecture 2.6 of Bezerra, Gondim, Ilardi and Zappalà, arXiv:2206.05572.
The statement was formalized by @romechenko.

We prove a stronger theorem, Perazzo.second_entry. Once the first rank
has the prescribed value, the upper bound on the second rank suffices.

* Realize the derivatives as powers of a subspace V of a finite commutative
  algebra with a perfect pairing between complementary degrees.
* For a general w, filter a degree-i quotient by the images of multiplication
  by w^(i-j). Specializing a polynomial family of linear maps shows that the
  successive differences themselves form a Hilbert function (flag_exists).
  Induction gives the strict growth bound needed here (growth).
* Write X for the kernel of multiplication by a general linear form l on V.
  Specialization along the pencil l+t w gives the rank estimate pencil_estimate.
  Applying growth to the quotient by the annihilator of X fixes its top and
  quadratic dimensions (kernel_info).
* Distinct such kernels annihilate each other. Their sum is square-zero
  and sufficiently large (big_space). The complementary dimensions in the
  annihilator quotient force all interior ranks (forced_vector).
-/

/-! ## Multiplication, quotient ranks and pairings -/

noncomputable section
namespace Perazzo
open Module

universe u
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]

def mc (s i : ℕ) : ℕ := (s + i - 1).choose i

def times (a : A) : A →ₗ[K] A := LinearMap.mul K A a

def im (a : A) (U : Submodule K A) : Submodule K A := U.map (times a)

def nullOn (a : A) (U : Submodule K A) : Submodule K A :=
  U ⊓ LinearMap.ker (times a)

def ann (X : Submodule K A) : Submodule K A where
  carrier := {x | ∀ y ∈ X, x * y = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy z hz
    rw [add_mul, hx z hz, hy z hz, add_zero]
  smul_mem' := by
    intro a x hx z hz
    rw [smul_mul_assoc, hx z hz, smul_zero]

def rk (U R : Submodule K A) (n : ℕ) (w : A) : ℕ :=
  finrank K ((im (w ^ n) U).map R.mkQ)

def MaxAt (V U R : Submodule K A) (n : ℕ) (w : A) : Prop :=
  ∀ v ∈ V, rk U R n v ≤ rk U R n w

def Stable (V : Submodule K A) (R : ℕ → Submodule K A) : Prop :=
  ∀ (j : ℕ) (v : A), v ∈ V → ∀ x ∈ R j, v * x ∈ R (j+1)

def hilb (V : Submodule K A) (R : ℕ → Submodule K A) (i : ℕ) : ℕ :=
  finrank K ((V ^ i).map (R i).mkQ)

def cut (V : Submodule K A) (R : ℕ → Submodule K A) (w : A)
    (i : ℕ) : Submodule K A :=
  if i = 0 then R i else R i ⊔ im w (V ^ (i-1))

def FlagMax (V : Submodule K A) (R : ℕ → Submodule K A) (i : ℕ) (w : A) : Prop :=
  ∀ j ≤ i, MaxAt V (V ^ j) (R i) (i-j) w

def flagRank (V : Submodule K A) (R : ℕ → Submodule K A) (i : ℕ) (w : A)
    (j : ℕ) : ℕ := rk (V ^ j) (R i) (i-j) w

def bx (V X : Submodule K A) : ℕ → ℕ := hilb V (fun _ => ann X)

structure Perfect (V : Submodule K A) (d : ℕ) (L : A →ₗ[K] K) : Prop where
  top : ∃ x ∈ V ^ d, L x ≠ 0
  sep : ∀ i j : ℕ, i + j = d → ∀ x ∈ V ^ i, (∀ y ∈ V ^ j, L (x * y) = 0) → x = 0

def Good (V : Submodule K A) (d : ℕ) (L : A →ₗ[K] K) (w : A) : Prop :=
  w ∈ V ∧ MaxAt V V ⊥ 1 w ∧ L (w ^ d) ≠ 0

def dr {r : ℕ} (F : MvPolynomial (Fin r) K) (i : ℕ) : ℕ :=
  finrank K (Submodule.span K
    {P : MvPolynomial (Fin r) K |
      ∃ indices : List (Fin r), indices.length = i ∧
        P = indices.foldl (fun f j => MvPolynomial.pderiv j f) F})

end Perazzo
end

/-! ## Monomial counts -/

namespace Perazzo
theorem mc_zero (s : ℕ) : mc s 0 = 1 := by simp [mc]

theorem mc_one (s : ℕ) : mc s 1 = s := by simp [mc]

theorem mc_empty {j : ℕ} (hj : 0 < j) : mc 0 j = 0 :=
  Nat.choose_eq_zero_of_lt (by omega)

theorem mc_pos {s : ℕ} (hs : 0 < s) (j : ℕ) : 0 < mc s j :=
  Nat.choose_pos (by omega)

theorem mc_mono {s t : ℕ} (h : s ≤ t) (j : ℕ) : mc s j ≤ mc t j :=
  Nat.choose_le_choose j (by omega)

theorem mc_step (s j : ℕ) : mc (s+1) (j+1) = mc (s+1) j + mc s (j+1) := by
  unfold mc
  rw [show s+1+(j+1)-1 = s+j+1 by omega, show s+1+j-1 = s+j by omega,
    show s+(j+1)-1 = s+j by omega, Nat.choose_succ_succ]

theorem mc_sum (s j : ℕ) : (∑ a ∈ Finset.range (j+1), mc s a) = mc (s+1) j := by
  induction j with
  | zero => simp [mc_zero]
  | succ j ih => rw [Finset.sum_range_succ, ih, mc_step]

end Perazzo

/-! ## The algebra of operators on the span of the derivatives -/

noncomputable section
namespace Perazzo
open Module MvPolynomial

universe u

namespace Apolar
variable {K : Type u} [Field K] {r d : ℕ}
variable (F : MvPolynomial (Fin r) K)

def iter (l : List (Fin r)) : MvPolynomial (Fin r) K :=
  l.foldl (fun f j => pderiv j f) F

lemma iter_append (l : List (Fin r)) (j : Fin r) :
    iter F (l ++ [j]) = pderiv j (iter F l) := by
  unfold iter
  rw [List.foldl_append]
  rfl

lemma iter_homogeneous (hF : F.IsHomogeneous d) (l : List (Fin r)) :
    (iter F l).IsHomogeneous (d - l.length) := by
  induction l using List.reverseRec with
  | nil => exact hF
  | append_singleton l j ih =>
    rw [iter_append, List.length_append, List.length_singleton, ← Nat.sub_sub]
    exact ih.pderiv

lemma partials_commute (i j : Fin r) :
    pderiv i (pderiv j F) = pderiv j (pderiv i F) := by
  obtain rfl | hij := eq_or_ne i j
  · rfl
  apply MvPolynomial.ext
  intro m
  simp only [coeff_pderiv, Finsupp.add_apply, Finsupp.single_eq_of_ne hij,
    Finsupp.single_eq_of_ne hij.symm, add_zero]
  rw [add_right_comm m, mul_right_comm]

/-- Euler’s identity supplies a nonzero partial at each positive degree. -/
lemma exists_nonzero [CharZero K] (hF : F.IsHomogeneous d) (hne : F ≠ 0) :
    ∃ l : List (Fin r), l.length = d ∧ coeff 0 (iter F l) ≠ 0 := by
  induction d generalizing F with
  | zero =>
    refine ⟨[], rfl, ?_⟩
    change coeff 0 F ≠ 0
    intro h
    apply hne
    have hc := totalDegree_eq_zero_iff_eq_C.mp
      ((totalDegree_zero_iff_isHomogeneous _).mpr hF)
    rwa [h, map_zero] at hc
  | succ d ih =>
    have hex : ∃ j : Fin r, pderiv j F ≠ 0 := by
      by_contra! h
      have he := hF.sum_X_mul_pderiv
      simp only [h, mul_zero, Finset.sum_const_zero, ← Nat.cast_smul_eq_nsmul K] at he
      exact smul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)) hne he.symm
    obtain ⟨j, hj⟩ := hex
    obtain ⟨l, hl, hn⟩ := ih (pderiv j F) hF.pderiv hj
    exact ⟨j :: l, by simp [hl], hn⟩

/-- The cyclic space of all derivatives, including the original polynomial. -/
def space : Submodule K (MvPolynomial (Fin r) K) :=
  Submodule.span K (Set.range (iter F))

def vec (l : List (Fin r)) : space F :=
  ⟨iter F l, Submodule.subset_span (Set.mem_range_self l)⟩

lemma space_finite (hF : F.IsHomogeneous d) : FiniteDimensional K (space F) := by
  apply Submodule.finiteDimensional_of_le (S₂ := restrictTotalDegree (Fin r) K d)
  apply Submodule.span_le.mpr
  rintro _ ⟨l, rfl⟩
  exact (mem_restrictTotalDegree _ _ _).mpr
    ((iter_homogeneous F hF l).totalDegree_le.trans (Nat.sub_le ..))

lemma partial_mem (j : Fin r) (p : MvPolynomial (Fin r) K) (hp : p ∈ space F) :
    pderiv j p ∈ space F := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨l, rfl⟩
    rw [← iter_append]
    exact (vec F (l ++ [j])).property
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro p q _ _ hp hq
    rw [map_add]
    exact Submodule.add_mem _ hp hq
  · intro c p _ hp
    rw [(pderiv j).map_smul]
    exact Submodule.smul_mem _ c hp

def step (j : Fin r) : Module.End K (space F) :=
  (pderiv j).toLinearMap.restrict (partial_mem F j)

lemma step_comm (i j : Fin r) : step F i * step F j = step F j * step F i := by
  apply LinearMap.ext
  intro p
  exact Subtype.ext (partials_commute p.val i j)

def operators : Subalgebra K (Module.End K (space F)) :=
  Algebra.adjoin K (Set.range (step F))

def atF : operators F →ₗ[K] MvPolynomial (Fin r) K :=
  (space F).subtype.comp ((LinearMap.applyₗ (vec F [])).comp (operators F).val.toLinearMap)

lemma step_comm_operator (T : operators F) (j : Fin r) :
    step F j * T.val = T.val * step F j := by
  apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute
    (R := K) (s := Set.range (step F)) T.property
  rintro _ ⟨k, rfl⟩
  exact step_comm F j k

/-- Commutation propagates equality at the cyclic vector to every derivative. -/
lemma atF_injective : Function.Injective (atF F) := by
  intro T U h
  have hvec (l : List (Fin r)) : T.val (vec F l) = U.val (vec F l) := by
    induction l using List.reverseRec with
    | nil => exact Subtype.ext h
    | append_singleton l j ih =>
      have e : vec F (l ++ [j]) = step F j (vec F l) := Subtype.ext (iter_append F l j)
      rw [e, ← Module.End.mul_apply, ← step_comm_operator, Module.End.mul_apply, ih,
        ← Module.End.mul_apply, step_comm_operator, Module.End.mul_apply]
  apply Subtype.ext
  apply LinearMap.ext
  rintro ⟨p, hp⟩
  refine Submodule.span_induction
    (p := fun p hp => T.val ⟨p, hp⟩ = U.val ⟨p, hp⟩) ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨l, rfl⟩
    exact hvec l
  · change T.val 0 = U.val 0
    rw [map_zero, map_zero]
  · intro p q hp hq ep eq
    change T.val (⟨p, hp⟩ + ⟨q, hq⟩) = U.val (⟨p, hp⟩ + ⟨q, hq⟩)
    rw [map_add, map_add, ep, eq]
  · intro c p hp ep
    change T.val (c • (⟨p, hp⟩ : space F)) = U.val (c • (⟨p, hp⟩ : space F))
    rw [map_smul, map_smul, ep]

lemma operators_comm : IsMulCommutative (operators F) := by
  apply Algebra.isMulCommutative_adjoin
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  exact step_comm F i j

def gen (j : Fin r) : operators F :=
  ⟨step F j, Algebra.subset_adjoin (Set.mem_range_self j)⟩

lemma atF_mul (a : operators F) (j : Fin r) :
    atF F (a * gen F j) = pderiv j (atF F a) := by
  have e : a * gen F j = gen F j * a := Subtype.ext (step_comm_operator F a j).symm
  rw [e]
  rfl

section
open scoped Pointwise
variable {A : Type u} [CommRing A] [Algebra K A]
variable (g : Fin r → A) (J : A →ₗ[K] MvPolynomial (Fin r) K)
  (hJ : ∀ a j, J (a * g j) = pderiv j (J a))
include hJ

lemma act_iter (a : A) (l : List (Fin r)) :
    ∃ b ∈ (Set.range g) ^ l.length, J (a * b) = iter (J a) l := by
  induction l using List.reverseRec with
  | nil => exact ⟨1, by simp, by simp [iter]⟩
  | append_singleton l j ih =>
    obtain ⟨b, hb, e⟩ := ih
    refine ⟨b * g j, ?_, ?_⟩
    · rw [List.length_append, List.length_singleton, pow_succ]
      exact Set.mem_mul.mpr ⟨b, hb, g j, ⟨j, rfl⟩, rfl⟩
    · rw [← mul_assoc, hJ, e, iter_append]

lemma pow_iter (i : ℕ) (x : A) (hx : x ∈ (Set.range g) ^ i) :
    ∃ l : List (Fin r), l.length = i ∧ J x = iter (J 1) l := by
  induction i generalizing x with
  | zero =>
    rw [pow_zero, Set.mem_one] at hx
    subst x
    exact ⟨[], rfl, rfl⟩
  | succ i ih =>
    rw [pow_succ, Set.mem_mul] at hx
    obtain ⟨a, ha, _, ⟨j, rfl⟩, rfl⟩ := hx
    obtain ⟨l, hl, e⟩ := ih a ha
    exact ⟨l ++ [j], by simp [hl], by rw [hJ, e, iter_append]⟩

/-- Products of generators give exactly the iterated partials in the definition of `dr`. -/
lemma map_power (i : ℕ) :
    ((Submodule.span K (Set.range g)) ^ i).map J =
      Submodule.span K {p | ∃ l : List (Fin r), l.length = i ∧ p = iter (J 1) l} := by
  rw [Submodule.span_pow, Submodule.map_span]
  congr 1
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact pow_iter g J hJ i x hx
  · rintro ⟨l, rfl, rfl⟩
    obtain ⟨b, hb, e⟩ := act_iter g J hJ 1 l
    rw [one_mul] at e
    exact ⟨b, hb, e⟩

lemma detect [CharZero K] (a : A) (h : (J a).IsHomogeneous d) (hn : J a ≠ 0) :
    ∃ b ∈ (Submodule.span K (Set.range g)) ^ d, coeff 0 (J (a * b)) ≠ 0 := by
  obtain ⟨l, hl, hc⟩ := exists_nonzero (J a) h hn
  obtain ⟨b, hb, e⟩ := act_iter g J hJ a l
  refine ⟨b, ?_, by rwa [e]⟩
  rw [← hl, Submodule.span_pow]
  exact Submodule.subset_span hb

lemma represent [CharZero K] (hinj : Function.Injective J) (hne : J 1 ≠ 0)
    (hF : (J 1).IsHomogeneous d) :
    Perfect (Submodule.span K (Set.range g)) d ((lcoeff K 0).comp J) ∧
      ∀ i, finrank K ((Submodule.span K (Set.range g)) ^ i : Submodule K A) = dr (J 1) i := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · obtain ⟨b, hb, hn⟩ := detect g J hJ 1 hF hne
    rw [one_mul] at hn
    exact ⟨b, hb, hn⟩
  · intro i j hij x hx hzero
    have incl : ((Submodule.span K (Set.range g)) ^ i).map J ≤
        homogeneousSubmodule (Fin r) K j := by
      rw [map_power g J hJ]
      apply Submodule.span_le.mpr
      rintro _ ⟨l, hl, rfl⟩
      have he := iter_homogeneous (J 1) hF l
      rw [hl, ← hij, Nat.add_sub_cancel_left] at he
      exact he
    have hom : (J x).IsHomogeneous j := incl (Submodule.mem_map.mpr ⟨x, hx, rfl⟩)
    by_contra hn
    have hnx : J x ≠ 0 := fun h => hn (hinj (h.trans (map_zero J).symm))
    obtain ⟨b, hb, hc⟩ := detect g J hJ x hom hnx
    exact hc (hzero b hb)
  · intro i
    rw [(Submodule.equivMapOfInjective J hinj _).finrank_eq, map_power g J hJ]
    rfl

end

open scoped IsMulCommutative in
lemma realize_end [CharZero K] {M : Type u} [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] (S : Subalgebra K (Module.End K M))
    (comm : IsMulCommutative S)
    (g : Fin r → S) (J : S →ₗ[K] MvPolynomial (Fin r) K)
    (hJ : ∀ a j, J (a * g j) = pderiv j (J a)) (hinj : Function.Injective J)
    (he : J 1 = F) (hne : F ≠ 0) (hF : F.IsHomogeneous d) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra K A) (_ : FiniteDimensional K A)
      (V : Submodule K A) (L : A →ₗ[K] K), Perfect V d L ∧
        ∀ i, finrank K (V ^ i : Submodule K A) = dr F i := by
  subst F
  refine ⟨S, inferInstance, inferInstance, inferInstance,
    Submodule.span K (Set.range g), (lcoeff K 0).comp J, ?_⟩
  exact represent g J hJ hinj hne hF

end Apolar

variable {K : Type u} [Field K] {d : ℕ}

open Apolar in
theorem apolar [CharZero K] {r : ℕ} (F : MvPolynomial (Fin r) K)
    (hne : F ≠ 0) (hF : F.IsHomogeneous d) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra K A) (_ : FiniteDimensional K A)
      (V : Submodule K A) (L : A →ₗ[K] K), Perfect V d L ∧
        ∀ i, finrank K (V ^ i : Submodule K A) = dr F i := by
  let : FiniteDimensional K (space F) := space_finite F hF
  exact realize_end F (M := space F) (operators F) (operators_comm F)
    (gen F) (atF F) (atF_mul F) (atF_injective F) rfl hne hF

end Perazzo
end

/-! ## Pure powers and the independence of quadratic products -/

noncomputable section
namespace Perazzo
open Module

universe u
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]
variable {V : Submodule K A}

namespace PPolar

open Polynomial in
lemma mixed_mem [CharZero K] {x y : A} (hx : x ∈ V) (hy : y ∈ V) (i : ℕ) :
    x * y ^ i ∈ Submodule.span K {z : A | ∃ v ∈ V, z = v ^ (i+1)} := by
  by_contra h
  obtain ⟨f, hne, hf⟩ := Submodule.exists_le_ker_of_notMem h
  -- Extract the linear coefficient of f((t x + y)^(i+1)).
  let p : Polynomial K := ∑ j ∈ Finset.range (i+2),
    C (f (x ^ j * y ^ (i+1-j) * (i+1).choose j)) * X ^ j
  have hp : p = 0 := by
    apply Polynomial.funext
    intro t
    have ht : f ((t • x + y) ^ (i+1)) = 0 :=
      hf (Submodule.subset_span ⟨_, V.add_mem (V.smul_mem t hx) hy, rfl⟩)
    rw [add_pow, map_sum] at ht
    rw [eval_zero, ← ht]
    simp only [p, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [_root_.smul_pow, smul_mul_assoc, smul_mul_assoc, map_smul, smul_eq_mul, mul_comm]
  have h1 : p.coeff 1 = 0 := by rw [hp, coeff_zero]
  simp only [p, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range,
    show 1 < i+2 by omega, if_true, pow_one, Nat.add_sub_cancel, Nat.choose_one_right] at h1
  rw [← nsmul_eq_mul', map_nsmul, nsmul_eq_mul] at h1
  exact mul_ne_zero (Nat.cast_ne_zero.mpr i.succ_ne_zero) hne h1

end PPolar

theorem pure_span [CharZero K] (V : Submodule K A) (i : ℕ) :
    V ^ i = Submodule.span K {z : A | ∃ x ∈ V, z = x ^ i} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · induction i with
    | zero =>
      rw [pow_zero, Submodule.one_eq_span, Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span ⟨0, V.zero_mem, (pow_zero _).symm⟩
    | succ i ih =>
      rw [pow_succ']
      apply le_trans (mul_le_mul_right ih V)
      conv_lhs =>
        lhs
        rw [← V.span_eq]
      rw [Submodule.span_mul_span, Submodule.span_le]
      rintro _ ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩
      exact PPolar.mixed_mem hx hy i
  · rintro _ ⟨x, hx, rfl⟩
    exact V.pow_mem_pow hx i

namespace PPolar

variable {B : ℕ → Submodule K A} {x : A}

lemma split_off [FiniteDimensional K A] (hx : x ∈ V) (hx' : x ∉ B 1) :
    ∃ W ≤ V, W ⊔ Submodule.span K {x} = V ∧ hilb V B 1 = hilb W B 1 + 1 := by
  obtain ⟨f, hfx, hf⟩ := Submodule.exists_le_ker_of_notMem hx'
  let W := V ⊓ f.ker
  have he : W ⊔ Submodule.span K {x} = V := by
    have hle := (Submodule.span_singleton_le_iff_mem x V).mpr hx
    rw [sup_comm, show W = f.ker ⊓ V from inf_comm _ _, ← sup_inf_assoc_of_le _ hle,
      f.span_singleton_sup_ker_eq_top hfx, top_inf_eq]
  have hxq : (B 1).mkQ x ∉ W.map (B 1).mkQ := by
    intro hxq
    change x ∈ (W.map (B 1).mkQ).comap (B 1).mkQ at hxq
    rw [Submodule.comap_map_mkQ] at hxq
    exact hfx (show x ∈ f.ker from sup_le hf (show W ≤ f.ker from inf_le_right) hxq)
  refine ⟨W, inf_le_left, he, ?_⟩
  rw [hilb, hilb, pow_one, pow_one, ← he, Submodule.map_sup, Submodule.map_span, Set.image_singleton,
    Submodule.finrank_sup_span_singleton hxq]

lemma split_square {W : Submodule K A} (hw : W ≤ V)
    (he : W ⊔ Submodule.span K {x} = V) :
    V ^ 2 ≤ W ^ 2 ⊔ im x V := by
  have him : Submodule.span K {x} * V = im x V :=
    Submodule.ext fun _ => Submodule.mem_span_singleton_mul
  rw [pow_two, pow_two, ← him]
  calc
    V * V = W * V ⊔ Submodule.span K {x} * V := by rw [← Submodule.sup_mul, he]
    _ = W * W ⊔ Submodule.span K {x} * W ⊔ Submodule.span K {x} * V := by
      rw [mul_comm (Submodule.span K {x}) W, ← Submodule.mul_sup, he]
    _ ≤ _ := sup_le (sup_le_sup le_rfl (mul_le_mul_right hw _)) le_sup_right

-- Adjoining x contributes at most the rank of multiplication by x.
lemma step [FiniteDimensional K A] (hs : Stable V B) (hx : x ∈ V) (hx' : x ∉ B 1) :
    ∃ W ≤ V, hilb V B 1 = hilb W B 1 + 1 ∧
      hilb V B 2 ≤ hilb W B 2 + hilb V B 1 ∧
      ∀ y ∈ V, x * y ∈ B 2 → y ∉ B 1 → hilb V B 2 < hilb W B 2 + hilb V B 1 := by
  obtain ⟨W, hw, he, hd⟩ := split_off hx hx'
  refine ⟨W, hw, hd, ?_⟩
  let f := (B 1).mkQ.domRestrict V
  let g := ((B 2).mkQ.comp (times x)).domRestrict V
  have hf (z : V) : z ∈ f.ker ↔ (z : A) ∈ B 1 := Submodule.Quotient.mk_eq_zero _
  have hg (z : V) : z ∈ g.ker ↔ x * (z : A) ∈ B 2 := Submodule.Quotient.mk_eq_zero _
  have hle : f.ker ≤ g.ker := fun z hz => (hg z).mpr (hs 1 x hx _ ((hf z).mp hz))
  have h1 : hilb V B 1 + finrank K f.ker = finrank K V := by
    rw [hilb, pow_one, ← LinearMap.range_domRestrict]
    exact f.finrank_range_add_finrank_ker
  have h2 : hilb V B 2 ≤ hilb W B 2 + finrank K g.range := by
    have hmap := Submodule.map_mono (f := (B 2).mkQ) (split_square hw he)
    rw [Submodule.map_sup] at hmap
    unfold g
    rw [LinearMap.range_domRestrict, Submodule.map_comp]
    exact (Submodule.finrank_mono hmap).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
  have hr := g.finrank_range_add_finrank_ker
  constructor
  · have := Submodule.finrank_mono hle
    omega
  · intro y hy hxy hy'
    have hlt : f.ker < g.ker := lt_of_le_not_ge hle fun h =>
      hy' ((hf ⟨y, hy⟩).mp (h ((hg ⟨y, hy⟩).mpr hxy)))
    have := Submodule.finrank_lt_finrank_of_lt hlt
    omega

lemma mc_two_succ (n : ℕ) : mc (n+1) 2 = mc n 2 + (n+1) := by
  change (n+1).succ.choose 2 = (n+1).choose 2 + (n+1)
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

lemma bound [FiniteDimensional K A] (hs : Stable V B) :
    hilb V B 2 ≤ mc (hilb V B 1) 2 := by
  induction hn : hilb V B 1 using Nat.strong_induction_on generalizing V with
  | h n ih =>
    by_cases hv : V ≤ B 1
    · have hv2 : V ^ 2 ≤ B 2 := by
        rw [pow_two]
        exact Submodule.mul_le.mpr fun x hx y hy => hs 1 x hx y (hv hy)
      have hmap := Submodule.map_mono (f := (B 2).mkQ) hv2
      rw [Submodule.mkQ_map_self, le_bot_iff] at hmap
      rw [hilb, hmap, finrank_bot]
      exact Nat.zero_le _
    obtain ⟨x, hx, hx'⟩ := SetLike.not_le_iff_exists.mp hv
    obtain ⟨W, hw, hd, hle, -⟩ := step hs hx hx'
    have hi := ih (hilb W B 1) (by omega) (V := W) (fun j v hv => hs j v (hw hv)) rfl
    rw [← hn, hd, mc_two_succ]
    omega

end PPolar

theorem hilb_two_zero [FiniteDimensional K A] {B : ℕ → Submodule K A}
    (hs : Stable V B) (h : hilb V B 2 = mc (hilb V B 1) 2)
    (x : A) (hx : x ∈ V) (y : A) (hy : y ∈ V) (hxy : x * y ∈ B 2) :
    x ∈ B 1 ∨ y ∈ B 1 := by
  by_cases hx' : x ∈ B 1
  · exact Or.inl hx'
  right
  by_contra hy'
  obtain ⟨W, hw, hd, -, hlt⟩ := PPolar.step hs hx hx'
  have hi := PPolar.bound (V := W) (B := B) (fun j v hv => hs j v (hw hv))
  have := hlt y hy hxy hy'
  rw [hd, PPolar.mc_two_succ] at h
  omega

end Perazzo
end

/-! ## Polynomial rank specialization and its first-order consequence -/

noncomputable section
namespace Perazzo
open Module Filter

universe u
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]
variable {V U R : Submodule K A} {n : ℕ} {w l : A}

namespace PGeneric
open Polynomial

section
variable {M N P : Type u} [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] [AddCommGroup P] [Module K P]

-- Each linear functional on the target gives a scalar polynomial in t.
def Poly (f : K → M) : Prop :=
  ∀ p : M →ₗ[K] K, ∃ q : K[X], ∀ t, q.eval t = p (f t)

theorem const (x : M) : Poly (fun _ : K => x) :=
  fun p => ⟨C (p x), fun _ => eval_C⟩

theorem Poly.map {f : K → M} (h : Poly f) (a : M →ₗ[K] N) :
    Poly (fun t => a (f t)) :=
  fun p => h (p.comp a)

theorem Poly.add {f g : K → M} (h : Poly f) (k : Poly g) :
    Poly (fun t => f t + g t) := by
  intro p
  obtain ⟨a, ha⟩ := h p
  obtain ⟨b, hb⟩ := k p
  exact ⟨a + b, fun t => by rw [eval_add, ha, hb, map_add]⟩

theorem Poly.smul {f : K → M} (h : Poly f) : Poly (fun t => t • f t) := by
  intro p
  obtain ⟨a, ha⟩ := h p
  exact ⟨X * a, fun t => by rw [eval_mul, eval_X, ha, map_smul, smul_eq_mul]⟩

theorem Poly.pair {f : K → M} {g : K → N} (h : Poly f) (k : Poly g) :
    Poly (fun t => (f t, g t)) := by
  simpa only [LinearMap.inl_apply, LinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add]
    using (h.map (LinearMap.inl K M N)).add (k.map (LinearMap.inr K M N))

theorem polyDet [FiniteDimensional K M] (F : K → M →ₗ[K] M)
    (h : ∀ x, Poly (fun t => F t x)) :
    ∃ q : K[X], ∀ t, q.eval t = LinearMap.det (F t) := by
  let b := finBasis K M
  choose a ha using fun i j => h (b j) (b.coord i)
  let D := Matrix.of a
  refine ⟨D.det, fun t => ?_⟩
  have hm : (evalRingHom t).mapMatrix D = LinearMap.toMatrix b b (F t) := by
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, coe_evalRingHom, LinearMap.toMatrix_apply]
    exact ha i j t
  change (evalRingHom t) D.det = _
  rw [RingHom.map_det, hm, LinearMap.det_toMatrix]

-- Restrict to a section of the image at s and project back to the same image.
theorem rank_generic [FiniteDimensional K M] (F : K → M →ₗ[K] N)
    (h : ∀ x, Poly (fun t => F t x)) (s : K) :
    ∀ᶠ t in cofinite, finrank K (F s).range ≤ finrank K (F t).range := by
  obtain ⟨g, hg⟩ := (F s).rangeRestrict.exists_rightInverse_of_surjective
    (F s).range_rangeRestrict
  let p := (F s).range.subtype.leftInverse
  let D := fun t => p.comp ((F t).comp g)
  have hs : D s = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change p ((F s).range.subtype ((F s).rangeRestrict (g x))) = x
    rw [LinearMap.leftInverse_apply_of_inj (F s).range.ker_subtype]
    exact LinearMap.congr_fun hg x
  obtain ⟨q, hq⟩ := polyDet D (fun x => (h (g x)).map p)
  have hq0 : q ≠ 0 := by
    intro hzero
    have := hq s
    rw [hzero, eval_zero, hs, LinearMap.det_id] at this
    exact zero_ne_one this
  filter_upwards [(finite_setOfPred_isRoot hq0).eventually_cofinite_notMem] with t ht
  have hd : LinearMap.det (D t) ≠ 0 := by
    rw [← hq]
    exact ht
  have hinj : Function.Injective (D t) := by
    rw [← LinearMap.ker_eq_bot]
    exact not_ne_iff.mp (mt LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hd)
  apply LinearMap.finrank_le_finrank_of_injective (f := (F t).rangeRestrict.comp g)
  exact fun _ _ he => hinj (congrArg (fun z => p ((F t).range.subtype z)) he)

theorem ker_specialize [Infinite K] [FiniteDimensional K M]
    (F : K → M →ₗ[K] N) (G : K → M →ₗ[K] P)
    (hF : ∀ x, Poly (fun t => F t x)) (hG : ∀ x, Poly (fun t => G t x))
    (hm : ∀ t, finrank K (F t).range ≤ finrank K (F 0).range)
    (hk : ∀ᶠ t in cofinite, (F t).ker ≤ (G t).ker) :
    (F 0).ker ≤ (G 0).ker := by
  -- The augmented map has the same kernel as F away from finitely many parameters.
  let B := fun t => (F t).prod (G t)
  obtain ⟨t, hr, ht⟩ :=
    ((rank_generic B (fun x => (hF x).pair (hG x)) 0).and hk).exists
  have hker (z : K) : (B z).ker = (F z).ker ⊓ (G z).ker := LinearMap.ker_prod _ _
  have hbt : (B t).ker = (F t).ker := by rw [hker, inf_eq_left.mpr ht]
  have hb := (B t).finrank_range_add_finrank_ker
  rw [hbt] at hb
  have he : (B 0).ker = (F 0).ker := by
    apply Submodule.eq_of_le_of_finrank_le
    · rw [hker]
      exact inf_le_left
    have := (F 0).finrank_range_add_finrank_ker
    have := (F t).finrank_range_add_finrank_ker
    have := (B 0).finrank_range_add_finrank_ker
    specialize hm t
    omega
  rw [← he, hker]
  exact inf_le_right

end

theorem line_poly (w v : A) (n : ℕ) :
    Poly (fun t : K => (w + t • v) ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (const (K := K) (1 : A))
  | succ n ih =>
    simp only [pow_succ, mul_add, mul_smul_comm]
    exact (ih.map (LinearMap.mulRight K w)).add (ih.map (LinearMap.mulRight K v)).smul

def block (U R : Submodule K A) (a : A) : U →ₗ[K] A ⧸ R :=
  R.mkQ.comp ((times a).comp U.subtype)

theorem block_ker (U R : Submodule K A) (a : A) (x : U) :
    x ∈ (block U R a).ker ↔ a * (x : A) ∈ R := by
  rw [LinearMap.mem_ker]
  exact Submodule.Quotient.mk_eq_zero R

theorem rank_block (U R : Submodule K A) (n : ℕ) (w : A) :
    finrank K (block U R (w ^ n)).range = rk U R n w := by
  rw [block, LinearMap.range_comp, LinearMap.range_comp, Submodule.range_subtype]
  rfl

theorem block_poly (U R : Submodule K A) {a : K → A} (h : Poly a) (x : U) :
    Poly (fun t => block U R (a t) x) :=
  (h.map (LinearMap.mulRight K (x : A))).map R.mkQ

theorem line_generic [FiniteDimensional K A] (U R : Submodule K A)
    (n : ℕ) (w v : A) (s : K) :
    ∀ᶠ t : K in cofinite, rk U R n (w + s • v) ≤ rk U R n (w + t • v) := by
  simpa only [rank_block] using
    rank_generic (fun t : K => block U R ((w + t • v)^n))
      (block_poly U R (line_poly w v n)) s

theorem specialize_line [Infinite K] [FiniteDimensional K A] {v : A}
    (hw : w ∈ V) (hv : v ∈ V) (hm : MaxAt V U R n w)
    (S : Submodule K A) {a : K → A} (ha : Poly a)
    (hk : ∀ᶠ t : K in cofinite, ∀ x ∈ U, (w + t • v)^n * x ∈ R → a t * x ∈ S) :
    ∀ x ∈ U, w^n * x ∈ R → a 0 * x ∈ S := by
  have hc := ker_specialize (fun t : K => block U R ((w + t • v)^n))
    (fun t => block U S (a t)) (block_poly U R (line_poly w v n)) (block_poly U S ha)
    (by
      intro t
      rw [rank_block, rank_block, zero_smul, add_zero]
      exact hm _ (V.add_mem hw (V.smul_mem t hv)))
    (by
      filter_upwards [hk] with t ht
      intro x hx
      exact (block_ker U S (a t) x).mpr (ht x x.2 ((block_ker U R _ x).mp hx)))
  rw [zero_smul, add_zero] at hc
  intro x hx hxr
  exact (block_ker U S (a 0) ⟨x, hx⟩).mp (hc ((block_ker U R _ ⟨x, hx⟩).mpr hxr))

-- Polynomial divided difference, including its value at the origin.
def diff (w v : A) : ℕ → K → A
  | 0, _ => 0
  | n + 1, t => diff w v n t * w + (w + t • v)^n * v

theorem diff_poly (w v : A) (n : ℕ) : Poly (diff w v n : K → A) := by
  induction n with
  | zero => exact const 0
  | succ n ih =>
    exact (ih.map (LinearMap.mulRight K w)).add
      ((line_poly w v n).map (LinearMap.mulRight K v))

theorem diff_mul (w v : A) (n : ℕ) (t : K) :
    t • diff w v n t = (w + t • v)^n - w^n := by
  induction n with
  | zero => simp [diff]
  | succ n ih =>
    rw [diff, smul_add, ← smul_mul_assoc, ih, ← mul_smul_comm,
        pow_succ, pow_succ w, mul_add, sub_mul]
    abel

theorem diff_zero (w v : A) (n : ℕ) :
    diff w v n (0 : K) = n • (w^(n-1) * v) := by
  induction n with
  | zero => simp [diff]
  | succ n ih =>
    rw [diff, ih, zero_smul, add_zero, Nat.add_sub_cancel, succ_nsmul, smul_mul_assoc]
    cases n with
    | zero => simp
    | succ n => rw [Nat.add_sub_cancel, pow_succ, mul_right_comm (w ^ n) v w]

end PGeneric

open PGeneric

theorem simultaneous [CharZero K] [FiniteDimensional K A] {ι : Type} [Finite ι]
    (V : Submodule K A) (U R : ι → Submodule K A) (n : ι → ℕ) :
    ∃ w ∈ V, ∀ k, MaxAt V (U k) (R k) (n k) w := by
  classical
  let _ := Fintype.ofFinite ι
  -- Any strict gain along one component can be retained along with all old ranks.
  let f (w : A) := ∑ k, rk (U k) (R k) (n k) w
  have hf : (f '' (V : Set A)).Finite := by
    apply (Set.finite_Iic (∑ k, finrank K (U k))).subset
    rintro _ ⟨w, -, rfl⟩
    change f w ≤ _
    apply Finset.sum_le_sum
    intro k _
    rw [← rank_block]
    exact LinearMap.finrank_range_le _
  obtain ⟨_, ⟨w, hw, rfl⟩, hmax⟩ := Set.exists_max_image _ id hf
    ⟨f 0, 0, V.zero_mem, rfl⟩
  refine ⟨w, hw, ?_⟩
  intro k v hv
  have hall : ∀ᶠ t : K in cofinite, ∀ j,
      rk (U j) (R j) (n j) w ≤ rk (U j) (R j) (n j) (w + t • (v - w)) := by
    rw [eventually_all]
    intro j
    simpa only [zero_smul, add_zero] using
      line_generic (U j) (R j) (n j) w (v - w) (0 : K)
  have hk := line_generic (U k) (R k) (n k) w (v - w) (1 : K)
  rw [show w + (1 : K) • (v - w) = v by rw [one_smul]; abel] at hk
  obtain ⟨t, ht, htk⟩ := (hall.and hk).exists
  have hv' := V.add_mem hw (V.smul_mem t (V.sub_mem hv hw))
  by_contra! hlt
  exact (not_lt_of_ge (hmax _ ⟨_, hv', rfl⟩))
    (Finset.sum_lt_sum (fun j _ => ht j) ⟨k, Finset.mem_univ _, hlt.trans_le htk⟩)

theorem pencil_closed [CharZero K] [FiniteDimensional K A]
    (hl : l ∈ V) (hw : w ∈ V) (hm : MaxAt V V ⊥ 1 l)
    (S : Submodule K A) (E : Finset K)
    (hs : ∀ t : K, t ∉ E → MaxAt V V ⊥ 1 (l + t • w) →
      nullOn (l + t • w) V ≤ S) : nullOn l V ≤ S := by
  have hg := line_generic V ⊥ 1 l w (0 : K)
  rw [zero_smul, add_zero] at hg
  have hh : ∀ᶠ t : K in cofinite, ∀ x ∈ V,
      (l + t • w)^1 * x ∈ (⊥ : Submodule K A) → (1 : A) * x ∈ S := by
    filter_upwards [hg, E.eventually_cofinite_notMem] with t h ht
    intro x hx hz
    rw [pow_one, Submodule.mem_bot] at hz
    rw [one_mul]
    exact hs t ht (fun z hz' => (hm z hz').trans h) ⟨hx, hz⟩
  intro x hx
  have hx0 : l^1 * x ∈ (⊥ : Submodule K A) := by
    rw [pow_one, Submodule.mem_bot]
    exact hx.2
  simpa only [one_mul] using specialize_line hl hw hm S (PGeneric.const 1) hh x hx.1 hx0

theorem tangent [CharZero K] [FiniteDimensional K A] (hw : w ∈ V)
    (hm : MaxAt V U R n w) (hn : 0 < n)
    (v : A) (hv : v ∈ V) (x : A) (hx : x ∈ U) (hk : w^n * x ∈ R) :
    w^(n-1) * v * x ∈ R ⊔ im (w^n) U := by
  let S := R ⊔ im (w^n) U
  have hh : ∀ᶠ t : K in cofinite, ∀ y ∈ U,
      (w + t • v)^n * y ∈ R → diff w v n t * y ∈ S := by
    filter_upwards [eventually_cofinite_ne (0 : K)] with t ht
    intro y hy hf
    apply (S.smul_mem_iff ht).mp
    rw [← smul_mul_assoc, diff_mul, sub_mul]
    exact S.sub_mem (Submodule.mem_sup_left hf)
      (Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨y, hy, rfl⟩))
  have h := specialize_line hw hv hm S (diff_poly w v n) hh x hx hk
  rw [diff_zero, smul_mul_assoc, ← Nat.cast_smul_eq_nsmul K] at h
  exact (S.smul_mem_iff (Nat.cast_ne_zero.mpr hn.ne' : (n : K) ≠ 0)).mp h

end Perazzo
end

/-! ## Complementary ranks via the perfect pairing -/

noncomputable section
namespace Perazzo
open Module
universe u
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]
variable {V X Y U R : Submodule K A} {L : A →ₗ[K] K}
variable {d i j n : ℕ} {w : A}

namespace PDual

lemma map_dim [FiniteDimensional K A] {M : Type u} [AddCommGroup M] [Module K M]
    (U : Submodule K A) (f : A →ₗ[K] M) :
    finrank K (U.map f) + finrank K (U ⊓ LinearMap.ker f : Submodule K A) = finrank K U := by
  have h := (f.domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq U, Submodule.map_comap_subtype] at h
  exact h

lemma quotient_dim [FiniteDimensional K A] (U R : Submodule K A) :
    finrank K (U.map R.mkQ) + finrank K R = finrank K (U ⊔ R : Submodule K A) := by
  have h := map_dim U R.mkQ
  rw [Submodule.ker_mkQ] at h
  have h' := Submodule.finrank_sup_add_finrank_inf_eq U R
  omega

lemma cut_rank [FiniteDimensional K A] (hy : Y ≤ U) (R : Submodule K A) :
    finrank K (Y.map R.mkQ) + finrank K (U.map (R ⊔ Y).mkQ) = finrank K (U.map R.mkQ) := by
  have h := quotient_dim U (R ⊔ Y)
  have h' := quotient_dim Y R
  rw [show U ⊔ (R ⊔ Y) = U ⊔ R by rw [sup_comm R Y, ← sup_assoc, sup_eq_left.mpr hy]] at h
  rw [sup_comm Y R] at h'
  have h'' := quotient_dim U R
  omega

-- The pairing embeds Y into the dual of V^i. Its transpose has the same kernel as f.
lemma pairing_rank [FiniteDimensional K A] {M : Type u} [AddCommGroup M] [Module K M]
    (hp : Perfect V d L) (hij : i + j = d) (hy : Y ≤ V ^ j) (f : A →ₗ[K] M)
    (hf : ∀ x ∈ V ^ i, f x = 0 ↔ ∀ y ∈ Y, L (x * y) = 0) :
    finrank K ((V ^ i : Submodule K A).map f) = finrank K Y := by
  let P := ((LinearMap.mul K A).compr₂ L).flip.domRestrict₁₂ Y (V ^ i)
  have hinj : Function.Injective P := by
    apply LinearMap.ker_eq_bot.mp
    refine LinearMap.ker_eq_bot'.mpr ?_
    intro y he
    apply Subtype.ext
    refine hp.sep j i ((add_comm j i).trans hij) y (hy y.property) ?_
    intro x hx
    rw [mul_comm]
    exact LinearMap.congr_fun he ⟨x, hx⟩
  have hk : LinearMap.ker P.flip = LinearMap.ker (f.domRestrict (V ^ i)) := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.ext_iff]
    change (∀ y : Y, L ((x : A) * (y : A)) = 0) ↔ f x = 0
    rw [hf x x.property]
    exact ⟨fun h y hy' => h ⟨y, hy'⟩, fun h y => h _ y.property⟩
  have h := Subspace.finrank_add_finrank_dualCoannihilator_eq (LinearMap.range P)
  rw [LinearMap.dualCoannihilator_range_eq_ker_flip, hk,
    LinearMap.finrank_range_of_inj hinj] at h
  rw [← LinearMap.range_domRestrict]
  exact Nat.add_right_cancel ((f.domRestrict (V ^ i)).finrank_range_add_finrank_ker.trans h.symm)

lemma ann_iff (hp : Perfect V d L) (hx : X ≤ V) (hij : i + j + 1 = d)
    {a : A} (ha : a ∈ V ^ i) :
    a ∈ ann X ↔ ∀ y ∈ X * V ^ j, L (a * y) = 0 := by
  change (∀ z ∈ X, a * z = 0) ↔ _
  constructor
  · intro h
    have H : X * V ^ j ≤ LinearMap.ker (L.comp (times a)) := by
      refine Submodule.mul_le.mpr ?_
      intro z hz b _
      change L (a * (z * b)) = 0
      rw [← mul_assoc, h z hz, zero_mul, map_zero]
    exact fun _ hy => H hy
  · intro h z hz
    refine hp.sep (i+1) j (by omega) (a*z) ?_ ?_
    · rw [pow_succ]
      exact Submodule.mul_mem_mul ha (hx hz)
    · intro b hb
      rw [mul_assoc]
      exact h _ (Submodule.mul_mem_mul hz hb)

lemma im_rank [FiniteDimensional K A] (hp : Perfect V d L) (hx : X ≤ V)
    {a : A} (ha : a ∈ V ^ j) (hij : i + j + 1 = d) :
    finrank K ((im a (V ^ i)).map (ann X).mkQ) = finrank K (im a X) := by
  have hY : im a X ≤ V ^ (j+1) := by
    rw [pow_succ]
    rintro _ ⟨x, hx', rfl⟩
    exact Submodule.mul_mem_mul ha (hx hx')
  rw [im, ← Submodule.map_comp]
  refine pairing_rank hp (show i + (j+1) = d by omega) hY _ ?_
  intro z hz
  rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  change a * z ∈ ann X ↔ _
  have haz : a * z ∈ V ^ (j+i) := by
    rw [pow_add]
    exact Submodule.mul_mem_mul ha hz
  have h := ann_iff (i := j+i) (j := 0) hp hx (by omega) haz
  rw [pow_zero, mul_one] at h
  rw [h]
  constructor
  · rintro h' _ ⟨x, hx', rfl⟩
    change L (z * (a * x)) = 0
    rw [← mul_assoc, mul_comm z a]
    exact h' _ hx'
  · intro h' x hx'
    rw [mul_comm a z, mul_assoc]
    exact h' _ ⟨x, hx', rfl⟩

end PDual

theorem bx_eq [FiniteDimensional K A] (hp : Perfect V d L) (hx : X ≤ V)
    (hij : i + j + 1 = d) : bx V X i = finrank K (X * V^j) := by
  have hY : X * V ^ j ≤ V ^ (j+1) := by
    rw [pow_succ']
    exact Submodule.mul_le.mpr fun _ hz _ hb => Submodule.mul_mem_mul (hx hz) hb
  refine PDual.pairing_rank hp (show i + (j+1) = d by omega) hY (ann X).mkQ ?_
  intro a ha
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact PDual.ann_iff hp hx hij ha

theorem bx_rk [FiniteDimensional K A] (hp : Perfect V d L) (hx : X ≤ V)
    (hw : w ∈ V) (hn : n + 2 = d) :
    rk V (ann X) n w = finrank K (im (w^n) X) := by
  have h := PDual.im_rank hp hx (V.pow_mem_pow hw n) (show 1 + n + 1 = d by omega)
  rw [pow_one] at h
  exact h

theorem bx_cut [FiniteDimensional K A] (hp : Perfect V d L) (hx : X ≤ V)
    (hw : w ∈ V) (hi : i + 1 = d) (hi' : 1 ≤ i) :
    hilb V (cut V (fun _ => ann X) w) i = finrank K (nullOn w X) := by
  have hsub : im w (V ^ (i-1)) ≤ V ^ i := by
    rintro _ ⟨x, hx', rfl⟩
    have ht := Submodule.mul_mem_mul hw hx'
    rw [← pow_succ', Nat.sub_add_cancel hi'] at ht
    exact ht
  have h := PDual.cut_rank hsub (ann X)
  have htop := bx_eq (i := i) (j := 0) hp hx hi
  rw [pow_zero, mul_one] at htop
  change finrank K ((V ^ i : Submodule K A).map (ann X).mkQ) = finrank K X at htop
  have him := PDual.im_rank hp hx (show w ∈ V ^ 1 by simpa using hw)
    (show (i-1) + 1 + 1 = d by omega)
  rw [him, htop, ← PDual.map_dim X (times w)] at h
  unfold hilb cut
  rw [if_neg (by omega : i ≠ 0)]
  exact Nat.add_left_cancel h

theorem perp_dim [FiniteDimensional K A] (hp : Perfect V d L) (hij : i + j = d)
    (hx : X ≤ V ^ i) (hy : Y ≤ V ^ j)
    (hxy : ∀ x ∈ X, ∀ y ∈ Y, L (x*y) = 0) :
    finrank K X + finrank K Y ≤ finrank K (V^i : Submodule K A) := by
  let F := ((LinearMap.mul K A).compr₂ L).domRestrict₂ Y
  have hF (x : A) : F x = 0 ↔ ∀ y ∈ Y, L (x * y) = 0 := by
    rw [LinearMap.ext_iff]
    exact ⟨fun h y hy' => h ⟨y, hy'⟩, fun h y => h _ y.property⟩
  have hle : X ≤ V ^ i ⊓ LinearMap.ker F :=
    le_inf hx fun x hx' => LinearMap.mem_ker.mpr ((hF x).mpr (hxy x hx'))
  have h := PDual.map_dim (V ^ i) F
  rw [PDual.pairing_rank hp hij hy F (fun x _ => hF x), add_comm] at h
  exact (Nat.add_le_add_right (Submodule.finrank_mono hle) _).trans_eq h

end Perazzo
end

/-! ## The Hilbert function of a flag of images -/

noncomputable section
namespace Perazzo
open Module

universe u
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]
variable {V U R : Submodule K A} {B : ℕ → Submodule K A} {i j : ℕ} {w v x : A}

namespace FlagAux

lemma mul_next (hv : v ∈ V) (hx : x ∈ V ^ j) : v * x ∈ V ^ (j+1) := by
  rw [pow_succ']
  exact Submodule.mul_mem_mul hv hx

lemma mul_image (hv : v ∈ V) (hx : x ∈ im w (V ^ j)) : v * x ∈ im w (V ^ (j+1)) := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨v * y, mul_next hv hy, mul_left_comm w v y⟩

lemma image_le (hw : w ∈ V) (j : ℕ) : im w (V ^ j) ≤ V ^ (j+1) := by
  rintro _ ⟨x, hx, rfl⟩
  exact mul_next hw hx

def lower (V : Submodule K A) (w : A) : ℕ → Submodule K A
  | 0 => ⊥
  | j+1 => im w (V ^ j)

lemma lower_spec (hw : w ∈ V) : Stable V (lower V w) ∧ ∀ j, lower V w j ≤ V ^ j := by
  constructor
  · intro j v hv x hx
    cases j with
    | zero =>
      rw [lower, Submodule.mem_bot] at hx
      rw [hx, mul_zero]
      exact Submodule.zero_mem _
    | succ j => exact mul_image hv hx
  · intro j
    cases j with
    | zero => exact bot_le
    | succ j => exact image_le hw j

lemma cut_eq (V : Submodule K A) (B : ℕ → Submodule K A) (w : A) (j : ℕ) :
    cut V B w j = B j ⊔ lower V w j := by
  cases j <;> simp [cut, lower]

lemma rank_nullity [FiniteDimensional K A] {M : Type u} [AddCommGroup M] [Module K M]
    (U : Submodule K A) (f : A →ₗ[K] M) :
    finrank K (U.map f) + finrank K ↥(U ⊓ LinearMap.ker f) = finrank K U := by
  have h := (f.domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, ← Submodule.finrank_map_subtype_eq U,
    LinearMap.ker_domRestrict, Submodule.map_comap_eq, Submodule.range_subtype] at h
  exact h

lemma image_rank_add [FiniteDimensional K A] (a : A) (U R : Submodule K A) :
    finrank K ((im a U).map R.mkQ) + finrank K ↥(U ⊓ R.comap (times a)) = finrank K U := by
  have h := rank_nullity U (R.mkQ.comp (times a))
  rw [Submodule.map_comp, LinearMap.ker_comp, Submodule.ker_mkQ] at h
  exact h

lemma quotient_rank_add [FiniteDimensional K A] (U R : Submodule K A) :
    finrank K (U.map R.mkQ) + finrank K R = finrank K ↥(R ⊔ U) := by
  have h := rank_nullity U R.mkQ
  rw [Submodule.ker_mkQ] at h
  have h' := Submodule.finrank_sup_add_finrank_inf_eq U R
  rw [sup_comm] at h'
  omega

lemma quotient_split [FiniteDimensional K A] {W : Submodule K A} (hw : W ≤ U)
    (R : Submodule K A) :
    finrank K (U.map R.mkQ) =
      finrank K (W.map R.mkQ) + finrank K (U.map (R ⊔ W).mkQ) := by
  have h₁ := quotient_rank_add U R
  have h₂ := quotient_rank_add W R
  have h₃ := quotient_rank_add U (R ⊔ W)
  rw [sup_assoc, sup_eq_right.mpr hw] at h₃
  omega

end FlagAux

open FlagAux in
theorem cut_stable {B : ℕ → Submodule K A} (hs : Stable V B)
    (hw : w ∈ V) : Stable V (cut V B w) := by
  intro j v hv x hx
  rw [cut_eq] at hx ⊢
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  rw [mul_add]
  exact Submodule.add_mem_sup (hs j v hv y hy) ((lower_spec hw).1 j v hv z hz)

open FlagAux in
theorem cut_step [FiniteDimensional K A] {B : ℕ → Submodule K A} (hs : Stable V B)
    (hw : w ∈ V) (i : ℕ) :
    hilb V B (i+1) ≤ hilb V B i + hilb V (cut V B w) (i+1) := by
  simp only [hilb, cut, Nat.succ_sub_one]
  rw [quotient_split (image_le hw i) (B (i+1))]
  apply Nat.add_le_add_right
  have h := rank_nullity (V ^ i) (B i).mkQ
  rw [Submodule.ker_mkQ] at h
  have h' := image_rank_add w (V ^ i) (B (i+1))
  have hle : V ^ i ⊓ B i ≤ V ^ i ⊓ (B (i+1)).comap (times w) :=
    fun x hx => ⟨hx.1, hs i w hw x hx.2⟩
  have := Submodule.finrank_mono hle
  omega

namespace FlagAux

lemma im_one (U : Submodule K A) : im 1 U = U := by
  have h : times (K := K) (1 : A) = LinearMap.id := LinearMap.ext fun x => one_mul x
  rw [im, h, Submodule.map_id]

lemma im_mul (a b : A) (U : Submodule K A) : im a (im b U) = im (a*b) U := by
  have h : (times (K := K) a).comp (times b) = times (a*b) :=
    LinearMap.ext fun x => (mul_assoc a b x).symm
  rw [im, im, ← Submodule.map_comp, h]
  rfl

-- The previous image in degree i, including the relations in that degree.
def previous (V R : Submodule K A) (i : ℕ) (w : A) (j : ℕ) : Submodule K A :=
  R ⊔ im (w ^ (i-j)) (lower V w j)

lemma im_lower (hj : j+1 ≤ i) (V : Submodule K A) (w : A) :
    im (w ^ (i-(j+1))) (lower V w (j+1)) = im (w ^ (i-j)) (V ^ j) := by
  rw [lower, im_mul, ← pow_succ, show i - (j+1) + 1 = i-j by omega]

lemma previous_succ (hj : j+1 ≤ i) (V R : Submodule K A) (w : A) :
    previous V R i w (j+1) = R ⊔ im (w ^ (i-j)) (V ^ j) := by
  rw [previous, im_lower hj]

def relations (V R : Submodule K A) (i : ℕ) (w : A) (j : ℕ) : Submodule K A :=
  if j ≤ i then V ^ j ⊓ (previous V R i w j).comap (times (w ^ (i-j))) else ⊤

-- The flag quotient kills the old relations and all multiples of w.
lemma cut_le_preimage (hs : Stable V B) (hw : w ∈ V) (hj : j ≤ i) :
    cut V B w j ≤ (previous V (B i) i w j).comap (times (w ^ (i-j))) := by
  rw [cut_eq]
  refine sup_le ?_ fun y hy => Submodule.mem_sup_right ⟨y, hy, rfl⟩
  intro y hy
  have h (n : ℕ) : w ^ n * y ∈ B (j+n) := by
    induction n with
    | zero => simpa only [pow_zero, one_mul, Nat.add_zero] using hy
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      exact hs (j+n) w hw _ ih
  have hy' := h (i-j)
  rw [Nat.add_sub_of_le hj] at hy'
  exact Submodule.mem_sup_left hy'

lemma relations_stable [CharZero K] [FiniteDimensional K A]
    (hs : Stable V B) (hw : w ∈ V) (hm : FlagMax V B i w) : Stable V (relations V (B i) i w) := by
  intro j v hv x hx
  by_cases hj : j+1 ≤ i
  · have hji : j ≤ i := by omega
    rw [relations, if_pos hji] at hx
    rw [relations, if_pos hj]
    refine ⟨mul_next hv hx.1, ?_⟩
    have hx' : w^(i-j) * x ∈ B i ⊔ im (w^(i-j)) (lower V w j) := hx.2
    obtain ⟨r, hr, z, hz, he⟩ := Submodule.mem_sup.mp hx'
    obtain ⟨y, hy, rfl⟩ := hz
    change r + w^(i-j) * y = w^(i-j) * x at he
    have hk : w^(i-j) * (x-y) ∈ B i := by
      rw [mul_sub, ← he, add_sub_cancel_right]
      exact hr
    have htan : w^(i-(j+1)) * (v * (x-y)) ∈ previous V (B i) i w (j+1) := by
      rw [previous_succ hj, ← Nat.sub_sub, ← mul_assoc]
      exact tangent hw (hm j hji) (by omega) v hv (x-y)
        ((V ^ j).sub_mem hx.1 ((lower_spec hw).2 j hy)) hk
    have hycut : y ∈ cut V B w j := by
      rw [cut_eq]
      exact Submodule.mem_sup_right hy
    have hy' : w^(i-(j+1)) * (v*y) ∈ previous V (B i) i w (j+1) :=
      cut_le_preimage hs hw hj (cut_stable hs hw j v hv y hycut)
    rw [mul_sub, mul_sub] at htan
    exact ((previous V (B i) i w (j+1)).sub_mem_iff_left hy').mp htan
  · rw [relations, if_neg hj]
    exact Submodule.mem_top

lemma relations_rank [FiniteDimensional K A] (hj : j ≤ i) (V R : Submodule K A) (w : A) :
    hilb V (relations V R i w) j =
      finrank K ((im (w ^ (i-j)) (V ^ j)).map (previous V R i w j).mkQ) := by
  rw [hilb, relations, if_pos hj]
  have h := rank_nullity (V ^ j) (V ^ j ⊓ (previous V R i w j).comap (times (w ^ (i-j)))).mkQ
  rw [Submodule.ker_mkQ, inf_left_idem] at h
  exact Nat.add_right_cancel (h.trans
    (image_rank_add (w ^ (i-j)) (V ^ j) (previous V R i w j)).symm)

lemma rank_sum [FiniteDimensional K A] (hw : w ∈ V) (B : ℕ → Submodule K A) (i : ℕ) :
    ∀ j ≤ i, flagRank V B i w j =
      ∑ a ∈ Finset.range (j+1), hilb V (relations V (B i) i w) a := by
  intro j hj
  induction j with
  | zero =>
    have h : previous V (B i) i w 0 = B i := by
      rw [previous, lower, im, Submodule.map_bot, sup_bot_eq]
    rw [Finset.sum_range_one, relations_rank hj, h]
    rfl
  | succ j ih =>
    rw [Finset.sum_range_succ, ← ih (by omega), relations_rank hj, previous_succ hj]
    have hle : im (w ^ (i-j)) (V ^ j) ≤ im (w ^ (i-(j+1))) (V ^ (j+1)) := by
      rw [← im_lower hj V w]
      exact Submodule.map_mono ((lower_spec hw).2 (j+1))
    exact quotient_split hle (B i)

lemma rank_zero [CharZero K]
    (hb : 0 < hilb V B i) (hm : FlagMax V B i w) : flagRank V B i w 0 = 1 := by
  obtain ⟨v, hv, hv'⟩ : ∃ v ∈ V, v^i ∉ B i := by
    by_contra! h
    have hle : V ^ i ≤ B i := by
      rw [pure_span, Submodule.span_le]
      rintro _ ⟨v, hv, rfl⟩
      exact h v hv
    have hbot : (V ^ i).map (B i).mkQ = ⊥ := by
      rw [eq_bot_iff, Submodule.map_le_iff_le_comap, Submodule.comap_bot, Submodule.ker_mkQ]
      exact hle
    rw [hilb, hbot, finrank_bot] at hb
    exact (lt_irrefl 0) hb
  have hlin (x : A) :
      flagRank V B i x 0 = finrank K (Submodule.span K {(B i).mkQ (x^i)}) := by
    rw [flagRank, rk, Nat.sub_zero, pow_zero, im, Submodule.one_eq_span,
      Submodule.map_span, Set.image_singleton, Submodule.map_span, Set.image_singleton]
    change finrank K (Submodule.span K {(B i).mkQ (x^i * 1)}) = _
    rw [mul_one]
  have hne : (B i).mkQ (v^i) ≠ 0 := by
    rw [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
    exact hv'
  have hpos : flagRank V B i v 0 ≤ flagRank V B i w 0 := hm 0 (Nat.zero_le _) v hv
  rw [hlin v, finrank_span_singleton hne, hlin w] at hpos
  rw [hlin w]
  apply finrank_span_singleton
  intro he
  rw [he, Submodule.span_zero_singleton, finrank_bot] at hpos
  exact Nat.not_succ_le_zero _ hpos

end FlagAux

open FlagAux in
theorem flag_exists [CharZero K] [FiniteDimensional K A] {B : ℕ → Submodule K A}
    (hs : Stable V B) (hi : 0 < i) (hb : 0 < hilb V B i)
    (hw : w ∈ V) (hm : FlagMax V B i w) :
    ∃ C : ℕ → Submodule K A, Stable V C ∧ hilb V C 0 = 1 ∧
      (∀ j ≤ i, flagRank V B i w j = ∑ a ∈ Finset.range (j+1), hilb V C a) ∧
      (hilb V B i = ∑ a ∈ Finset.range (i+1), hilb V C a) ∧
      hilb V C i = hilb V (cut V B w) i := by
  have hsum := rank_sum hw B i
  refine ⟨relations V (B i) i w, relations_stable hs hw hm, ?_, hsum, ?_, ?_⟩
  · have h := hsum 0 hi.le
    rw [Finset.sum_range_one, rank_zero hb hm] at h
    exact h.symm
  · have h := hsum i le_rfl
    rw [flagRank, rk, Nat.sub_self, pow_zero, im_one] at h
    exact h
  · rw [relations_rank le_rfl, previous, Nat.sub_self, pow_zero, im_one, im_one, hilb, cut_eq]

end Perazzo
end

/-! ## Growth by induction on the number of variables -/

noncomputable section
namespace Perazzo

universe u
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]
variable {V : Submodule K A} {i s : ℕ} {w : A}

namespace PGrowth

theorem hilb_zero_iff [FiniteDimensional K A] {B : ℕ → Submodule K A} :
    hilb V B i = 0 ↔ V ^ i ≤ B i := by
  rw [hilb, Submodule.finrank_eq_zero, eq_bot_iff, Submodule.map_le_iff_le_comap,
    Submodule.comap_bot, Submodule.ker_mkQ]

/-- A lower bound on the last flag entry propagates to the earlier entries.
Keep the last entry separate in the sum to preserve any strict excess. -/
theorem transfer [CharZero K] [FiniteDimensional K A] {B : ℕ → Submodule K A}
    (hs : Stable V B) (hi : 1 ≤ i) (hw : w ∈ V) (hm : FlagMax V B i w)
    (hinc : ∀ {C : ℕ → Submodule K A} {j : ℕ}, Stable V C → 1 ≤ j →
      hilb V C j ≤ mc s j → hilb V C (j+1) + mc s j ≤ hilb V C j + mc s (j+1))
    (h : mc s i ≤ hilb V (cut V B w) i) (hp : 0 < hilb V (cut V B w) i) :
    mc (s+1) i + hilb V (cut V B w) i ≤ hilb V B i + mc s i := by
  have hb : 0 < hilb V B i := by
    apply Nat.pos_of_ne_zero
    intro hz
    apply hp.ne'
    rw [hilb_zero_iff, cut, if_neg (Nat.ne_of_gt hi)]
    exact (hilb_zero_iff.mp hz).trans le_sup_left
  obtain ⟨C, hC, hzero, _, hsum, htop⟩ := flag_exists hs hi hb hw hm
  have lower : ∀ a ≤ i, mc s a ≤ hilb V C a := by
    intro a ha
    induction ha using Nat.decreasingInduction with
    | self => rwa [htop]
    | of_succ a _ ih =>
      rcases Nat.eq_zero_or_pos a with rfl | ha'
      · rw [mc_zero, hzero]
      by_contra! hlt
      have := hinc hC ha' hlt.le
      omega
  have hprev : (∑ a ∈ Finset.range i, mc s a) ≤ ∑ a ∈ Finset.range i, hilb V C a :=
    Finset.sum_le_sum fun a ha => lower a (Finset.mem_range.mp ha).le
  rw [hsum, ← mc_sum, Finset.sum_range_succ, Finset.sum_range_succ, htop]
  omega

end PGrowth

theorem growth [CharZero K] [FiniteDimensional K A] {B : ℕ → Submodule K A}
    (hs : Stable V B) (hi : 1 ≤ i) (hle : hilb V B i ≤ mc s i) :
    hilb V B (i+1) ≤ mc s (i+1) ∧
    hilb V B (i+1) + mc s i ≤ hilb V B i + mc s (i+1) ∧
    (2 ≤ s → hilb V B i < mc s i →
      hilb V B (i+1) + mc s i < hilb V B i + mc s (i+1)) := by
  induction s generalizing B i with
  | zero =>
    rw [mc_empty hi] at hle
    have hz := PGrowth.hilb_zero_iff.mp (Nat.eq_zero_of_le_zero hle)
    have hn : hilb V B (i+1) = 0 := by
      rw [PGrowth.hilb_zero_iff, pow_succ', Submodule.mul_le]
      exact fun v hv x hx => hs i v hv x (hz hx)
    rw [mc_empty hi, mc_empty (Nat.succ_pos i)]
    omega
  | succ s ih =>
    obtain ⟨w, hw, hmax⟩ := simultaneous V
      (fun k : Fin (i+1) => V ^ k.val) (fun _ => B i) (fun k => i - k.val)
    have hm : FlagMax V B i w := fun j hj => hmax ⟨j, Nat.lt_succ_of_le hj⟩
    have ht := PGrowth.transfer (s := s) hs hi hw hm
      (fun {_ _} hC hj h => (ih hC hj h).2.1)
    have hc : hilb V (cut V B w) i ≤ mc s i := by
      by_contra! hgt
      have := ht hgt.le (Nat.zero_lt_of_lt hgt)
      omega
    have hinc := (ih (cut_stable hs hw) hi hc).2.1
    have hstep := cut_step hs hw i
    rw [mc_step]
    refine ⟨by omega, by omega, ?_⟩
    intro hs2 hlt
    have hc' : hilb V (cut V B w) i < mc s i := by
      by_contra! hge
      have := ht hge ((mc_pos (by omega : 0 < s) i).trans_le hge)
      omega
    omega

theorem from_cut [CharZero K] [FiniteDimensional K A] {B : ℕ → Submodule K A}
    (hs : Stable V B) (hi : 1 ≤ i) (hs' : 1 ≤ s) (hw : w ∈ V)
    (hm : FlagMax V B i w) (h : mc s i ≤ hilb V (cut V B w) i) :
    mc (s+1) i ≤ hilb V B i := by
  have := PGrowth.transfer (s := s) hs hi hw hm
    (fun {_ _} hC hj hle => (growth hC hj hle).2.1) h ((mc_pos hs' i).trans_le h)
  omega

end Perazzo
end

/-! ## The kernel along a pencil of linear forms -/

noncomputable section
namespace Perazzo
open Module
universe u
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]
variable {V : Submodule K A} {L : A →ₗ[K] K}
variable {d i : ℕ} {w l : A}

namespace PPencil

lemma kill_pow {x : A} (hx : x ∈ nullOn l V) (hi : 0 < i) : l^i * x = 0 :=
  pow_mul_eq_zero_of_le hi (by rw [pow_one]; exact hx.2)

-- For nonzero pencil parameters the entire kernel annihilates w^i ker l.
lemma powered [CharZero K] [FiniteDimensional K A]
    (hl : l ∈ V) (hw : w ∈ V) (hm : MaxAt V V ⊥ 1 l) (hi : 0 < i) :
    im (w^i) (nullOn l V) ≤ im (l^i) (V ⊓ ann (im (w^i) (nullOn l V))) := by
  unfold im
  refine Submodule.map_le_iff_le_comap.mpr (pencil_closed hl hw hm _ {0} ?_)
  intro t ht _ x hx
  have hti : (-t)^i ≠ 0 := pow_ne_zero i (neg_ne_zero.mpr (by simpa using ht))
  have h : (l + t • w) * x = 0 := hx.2
  rw [add_mul, smul_mul_assoc] at h
  have he : l * x = (-t) • (w * x) := by
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left h
  have hp (j : ℕ) : l^j * x = (-t)^j • (w^j * x) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ l, mul_assoc, he, mul_smul_comm, mul_left_comm, ih,
        mul_smul_comm, smul_smul, ← mul_assoc w, pow_succ' w, pow_succ' (-t)]
  change w^i * x ∈ im (l^i) (V ⊓ ann (im (w^i) (nullOn l V)))
  apply (Submodule.smul_mem_iff _ hti).mp
  rw [← hp i]
  refine ⟨x, ⟨hx.1, ?_⟩, rfl⟩
  rintro _ ⟨y, hy, rfl⟩
  change x * (w^i * y) = 0
  apply (smul_eq_zero_iff_right hti).mp
  rw [← mul_assoc, mul_comm x, ← smul_mul_assoc, ← hp i,
    mul_right_comm, kill_pow hy hi, zero_mul]

lemma products [CharZero K] [FiniteDimensional K A]
    (hl : l ∈ V) (hm : MaxAt V V ⊥ 1 l) (i : ℕ) :
    nullOn l V * V^i ≤ im (l^i) V := by
  refine Submodule.mul_le.mpr ?_
  intro x hx
  suffices h : V^i ≤ (im (l^i) V).comap (times x) from fun _ hy => h hy
  rw [pure_span]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨w, hw, rfl⟩
  change x * w^i ∈ im (l^i) V
  rw [mul_comm]
  by_cases hi : i = 0
  · rw [hi, pow_zero, pow_zero]
    exact ⟨x, hx.1, rfl⟩
  have h : im (w^i) (nullOn l V) ≤ im (l^i) V :=
    (powered hl hw hm (Nat.pos_of_ne_zero hi)).trans (Submodule.map_mono inf_le_left)
  exact h ⟨x, hx, rfl⟩

lemma rank_on [FiniteDimensional K A] (a : A) (U : Submodule K A) :
    finrank K (im a U) + finrank K (nullOn a U) = finrank K U := by
  have h := ((times (K := K) a).comp U.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp,
    ← Submodule.finrank_map_subtype_eq U, Submodule.map_comap_subtype] at h
  exact h

-- Z lies in l^i U for U = V ∩ ann Z, and the extra line comes from l.
lemma dim_bound [FiniteDimensional K A] (hp : Perfect V d L) (hi : i + 2 = d)
    (hl : l ∈ V) (htop : L (l^d) ≠ 0) (Z : Submodule K A) (ha : l ∈ ann Z)
    (hZ : Z ≤ im (l^i) (V ⊓ ann Z)) :
    2 * finrank K Z + 1 ≤ finrank K (im (l^i) V) := by
  let U := V ⊓ ann Z
  have hline : l^i * l ∉ Z := by
    intro hz
    apply htop
    rw [← hi, pow_succ, pow_succ, mul_comm _ l, ha _ hz, map_zero]
  have hlow : finrank K Z + 1 ≤ finrank K (im (l^i) U) := by
    rw [← Submodule.finrank_sup_span_singleton hline]
    exact Submodule.finrank_mono (sup_le hZ
      ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨l, ⟨hl, ha⟩, rfl⟩))
  have hz : Z ≤ V^(i+1) := by
    rw [pow_succ]
    intro z hz
    obtain ⟨x, hx, rfl⟩ := hZ hz
    exact Submodule.mul_mem_mul (V.pow_mem_pow hl i) hx.1
  have hperp := perp_dim hp (show 1 + (i+1) = d by omega)
    (show U ≤ V^1 by rw [pow_one]; exact inf_le_left) hz
    (fun x hx y hy => by rw [hx.2 y hy, map_zero])
  rw [pow_one] at hperp
  have hk : nullOn (l^i) V ≤ nullOn (l^i) U := by
    intro x hx
    refine ⟨⟨hx.1, ?_⟩, hx.2⟩
    intro z hz
    obtain ⟨y, _, rfl⟩ := hZ hz
    change x * (l^i * y) = 0
    rw [mul_left_comm, ← mul_assoc, show l^i * x = 0 from hx.2, zero_mul]
  have hrU := rank_on (l^i) U
  have hrV := rank_on (l^i) V
  have hkm := Submodule.finrank_mono hk
  omega

end PPencil

theorem pencil_estimate [CharZero K] [FiniteDimensional K A]
    (hp : Perfect V d L) (hd : 4 ≤ d) (hl : Good V d L l) :
    (∀ i : ℕ, nullOn l V * V^i ≤ im (l^i) V) ∧
    (∀ x ∈ nullOn l V, ∀ y ∈ nullOn l V, x*y = 0) ∧
    (∀ w ∈ V, 2 * finrank K (im (w^(d-2)) (nullOn l V)) + 1 ≤
      finrank K (im (l^(d-2)) V)) := by
  obtain ⟨hl, hm, htop⟩ := hl
  have hi : 0 < d - 2 := by omega
  have hprod := PPencil.products hl hm
  refine ⟨hprod, ?_, ?_⟩
  · intro x hx y hy
    apply hp.sep 2 (d-2) (by omega)
    · rw [pow_two]
      exact Submodule.mul_mem_mul hx.1 hy.1
    intro z hz
    obtain ⟨v, _, hv⟩ := hprod (d-2) (Submodule.mul_mem_mul hx hz)
    change l^(d-2) * v = x * z at hv
    rw [mul_right_comm, ← hv, mul_right_comm, PPencil.kill_pow hy hi, zero_mul, map_zero]
  · intro w hw
    refine PPencil.dim_bound hp (by omega) hl htop _ ?_ (PPencil.powered hl hw hm hi)
    rintro _ ⟨x, hx, rfl⟩
    change l * (w^(d-2) * x) = 0
    rw [mul_left_comm, show l * x = 0 from hx.2, mul_zero]

end Perazzo
end

/-! ## Propagating strictness and the equality case of the flag bound -/

noncomputable section
namespace Perazzo.Core
open Module
universe u
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]
variable {V X Y U R : Submodule K A} {L : A →ₗ[K] K}
variable {d i j n m s : ℕ} {w l : A} {B : ℕ → Submodule K A}

theorem stable_ann (V X : Submodule K A) : Stable V (fun _ => ann X) := by
  intro j v hv x hx y hy
  rw [mul_assoc, show x * y = 0 from hx y hy, mul_zero]

variable [CharZero K] [FiniteDimensional K A]

theorem growth_many (hs : Stable V B) (hi : 1 ≤ i) (hij : i ≤ j)
    (hle : hilb V B i ≤ mc s i) :
    hilb V B j ≤ mc s j ∧ hilb V B j + mc s i ≤ hilb V B i + mc s j := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨hle, le_rfl⟩
  | succ j hj ih =>
    obtain ⟨h, h', -⟩ := growth hs (hi.trans hj) ih.1
    exact ⟨h, by omega⟩

theorem backwards (hs : Stable V B) (hi : 1 ≤ i) (hij : i ≤ j)
    (hj : mc s j ≤ hilb V B j) : mc s i ≤ hilb V B i := by
  by_contra! h
  have := (growth_many hs hi hij h.le).2
  omega

theorem forward_strict (hs : Stable V B) (hi : 1 ≤ i) (hij : i < j)
    (hs' : 2 ≤ s) (hle : hilb V B i < mc s i) :
    hilb V B j + mc s i < hilb V B i + mc s j := by
  obtain ⟨h, -, h'⟩ := growth hs hi hle.le
  have := h' hs' hle
  have := (growth_many hs (i := i+1) (by omega) hij h).2
  omega

theorem flag_bounds (hs : Stable V B) (hi : 1 ≤ i) (hb : 0 < hilb V B i)
    (hw : w ∈ V) (hm : FlagMax V B i w)
    (hr : flagRank V B i w 1 ≤ s + 1) :
    hilb V B i ≤ mc (s+1) i ∧
    (hilb V B i = mc (s+1) i → ∀ j ≤ i, flagRank V B i w j = mc (s+1) j) := by
  obtain ⟨C, hc, hc0, he, he', -⟩ := flag_exists hs hi hb hw hm
  have h1 := he 1 hi
  rw [Finset.sum_range_succ, Finset.sum_range_one, hc0] at h1
  have hle : ∀ a, hilb V C a ≤ mc s a := by
    intro a
    rcases Nat.eq_zero_or_pos a with ha | ha
    · simp [ha, hc0, mc_zero]
    · exact (growth_many hc (i := 1) le_rfl ha (by rw [mc_one]; omega)).1
  refine ⟨?_, ?_⟩
  · rw [he', ← mc_sum]
    exact Finset.sum_le_sum fun a _ => hle a
  · intro h j hj
    rw [he', ← mc_sum] at h
    have ha := (Finset.sum_eq_sum_iff_of_le (fun a (_ : a ∈ Finset.range (i+1)) => hle a)).mp h
    rw [he j hj, ← mc_sum]
    exact Finset.sum_congr rfl fun a ha' => ha a (Finset.range_mono (Nat.succ_le_succ hj) ha')

end Perazzo.Core
end

/-! ## Simultaneous choice of the linear form -/

noncomputable section
namespace Perazzo.Core
open Module
universe u
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]
variable {V X Y U R : Submodule K A} {L : A →ₗ[K] K}
variable {d i j n m s : ℕ} {w l : A}

theorem im_mem {x a : A} : x ∈ im a U ↔ ∃ y ∈ U, a * y = x := Iff.rfl

variable [FiniteDimensional K A]

theorem im_dim (U : Submodule K A) (x : A) :
    finrank K (im x U) + finrank K (nullOn x U) = finrank K U :=
  PDual.map_dim U (times x)

theorem rk_zero_iff (V R : Submodule K A) (n : ℕ) (w : A) :
    rk V R n w = 0 ↔ ∀ x ∈ V, w^n * x ∈ R := by
  rw [rk, Submodule.finrank_eq_zero, eq_bot_iff, Submodule.map_le_iff_le_comap]
  constructor
  · intro h x hx
    have hq := h (show w^n * x ∈ im (w^n) V from ⟨x, hx, rfl⟩)
    exact (Submodule.Quotient.mk_eq_zero R).mp hq
  · rintro h _ ⟨x, hx, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero R).mpr (h x hx)

theorem choose_good [CharZero K] (hp : Perfect V d L) (X : Submodule K A) (i : ℕ) :
    ∃ w, Good V d L w ∧ FlagMax V (fun _ => ann X) i w := by
  let I := Option (Option (Fin (i+1)))
  let U : I → Submodule K A
    | none => V
    | some none => 1
    | some (some j) => V ^ (j : ℕ)
  let R : I → Submodule K A
    | none => ⊥
    | some none => LinearMap.ker L
    | some (some _) => ann X
  let n : I → ℕ
    | none => 1
    | some none => d
    | some (some j) => i - (j : ℕ)
  obtain ⟨w, hw, hm⟩ := simultaneous V U R n
  refine ⟨w, ⟨hw, hm none, ?_⟩, fun j hj => hm (some (some ⟨j, Nat.lt_succ_of_le hj⟩))⟩
  intro he
  have hz : rk (1 : Submodule K A) (LinearMap.ker L) d w = 0 := by
    apply (rk_zero_iff ..).mpr
    intro x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_one.mp hx
    rw [mul_comm, ← Algebra.smul_def, LinearMap.mem_ker, map_smul, he, smul_zero]
  have h : V ^ d ≤ LinearMap.ker L := by
    rw [pure_span, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    have hz' := Nat.eq_zero_of_le_zero ((hm (some none) y hy).trans_eq hz)
    simpa using (rk_zero_iff (1 : Submodule K A) (LinearMap.ker L) d y).mp hz' 1
      (Submodule.one_le.mp le_rfl)
  obtain ⟨x, hx, hn⟩ := hp.top
  exact hn (h hx)

end Perazzo.Core
end

/-! ## Equality in degree two and multiplication on the kernel -/

noncomputable section
namespace Perazzo.Core
open Module
universe u
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]
variable {V X Y : Submodule K A} {L : A →ₗ[K] K}
variable {d i j n m s T : ℕ} {w l : A}

theorem mul_pow_le (hx : X ≤ V) (j : ℕ) : X * V ^ j ≤ V ^ (j+1) := by
  rw [pow_succ']
  exact Submodule.mul_le.mpr fun _ hx' _ hy => Submodule.mul_mem_mul (hx hx') hy

theorem im_sub (hw : w ∈ V) (X : Submodule K A) (i : ℕ) :
    im (w^i) X ≤ X * V ^ i := by
  rintro _ ⟨x, hx, rfl⟩
  change w^i * x ∈ _
  rw [mul_comm (w^i) x]
  exact Submodule.mul_mem_mul hx (V.pow_mem_pow hw _)

theorem im_next (hw : w ∈ V) (hi : 1 ≤ i) (he : im (w^i) X = X * V ^ i) :
    im (w^(i+1)) X = X * V ^ (i+1) := by
  apply le_antisymm (im_sub hw X _)
  rw [pow_succ V, ← mul_assoc, ← he]
  apply Submodule.mul_le.mpr
  rintro _ ⟨x, hx, rfl⟩ v hv
  have hu : x * (w^(i-1)*v) ∈ X * V^i := by
    refine Submodule.mul_mem_mul hx ?_
    have h := Submodule.mul_mem_mul (V.pow_mem_pow hw (i-1)) hv
    rwa [← pow_succ, Nat.sub_add_cancel hi] at h
  rw [← he, im_mem] at hu
  obtain ⟨y, hy, eq⟩ := hu
  refine im_mem.mpr ⟨y, hy, ?_⟩
  change w^(i+1) * y = w^i * x * v
  calc
    _ = w * (w^i * y) := by rw [pow_succ', mul_assoc]
    _ = (w^(i-1) * w) * x * v := by rw [eq]; ring
    _ = _ := by rw [← pow_succ, Nat.sub_add_cancel hi]

variable [FiniteDimensional K A]

theorem top_bx (hp : Perfect V d L) (hx : X ≤ V) (ht : T+1 = d) :
    bx V X T = finrank K X := by
  have h := bx_eq (i := T) (j := 0) hp hx ht
  rw [pow_zero, mul_one] at h
  exact h

theorem at_flag (hp : Perfect V d L) (hx : X ≤ V) (ht : T+1 = d)
    (hw : w ∈ V) (hj : j ≤ T) :
    flagRank V (fun _ => ann X) T w j = finrank K (im (w^(T-j)) X) :=
  PDual.im_rank hp hx (V.pow_mem_pow hw (T-j)) (show j+(T-j)+1 = d by omega)

theorem equality_one (hp : Perfect V d L) (hx : X ≤ V) (ht : T+1 = d)
    (ht' : 3 ≤ T) (hw : w ∈ V)
    (hf : ∀ j ≤ T, flagRank V (fun _ => ann X) T w j = mc s j)
    (h2 : bx V X 2 = mc s 2) : bx V X 1 = s := by
  have h1 := hf 1 (by omega)
  have h2' := hf 2 (by omega)
  rw [at_flag hp hx ht hw (by omega : 1 ≤ T), mc_one] at h1
  rw [at_flag hp hx ht hw (by omega : 2 ≤ T)] at h2'
  rw [bx_eq (i := 2) (j := T-2) hp hx (by omega)] at h2
  have he := Submodule.eq_of_le_of_finrank_le (im_sub hw X (T-2))
    (h2.trans h2'.symm).le
  have h := im_next hw (by omega) he
  rw [show T-2+1 = T-1 by omega] at h
  rw [bx_eq (i := 1) (j := T-1) hp hx (by omega), ← h]
  exact h1

theorem pair_bound (hp : Perfect V d L) (hx : X ≤ V) (ht : T+1 = d)
    (ht' : 3 ≤ T) (hl : l ∈ V) (hk : X ≤ nullOn l V) :
    finrank K (im l V) + bx V X 2 ≤ finrank K (V^2 : Submodule K A) := by
  rw [bx_eq (i := 2) (j := T-2) hp hx (by omega)]
  have hu : im l V ≤ V ^ 2 := by
    rw [pow_two]
    rintro _ ⟨x, hx', rfl⟩
    exact Submodule.mul_mem_mul hl hx'
  refine perp_dim hp (show 2 + (T-2+1) = d by omega) hu (mul_pow_le hx (T-2)) ?_
  rintro _ ⟨x, hx', rfl⟩ y hy
  have h : X * V^(T-2) ≤ LinearMap.ker (times l) := by
    refine Submodule.mul_le.mpr ?_
    intro z hz a _
    change l*(z*a) = 0
    rw [← mul_assoc, show l*z = 0 from (hk hz).2, zero_mul]
  change L (l*x*y) = 0
  rw [mul_comm l x, mul_assoc, show l*y = 0 from h hy, mul_zero, map_zero]

theorem image_step (hp : Perfect V d L) (hx : X ≤ V)
    (hi : i+j+1=d) (hk : X ≤ nullOn l V) (hall : X * V^i ≤ im (l^i) V) :
    finrank K (im (l^(i+1)) V) + bx V X j ≤ finrank K (im (l^i) V) := by
  have h : X * V^i ≤ nullOn l (im (l^i) V) := by
    refine le_inf hall (Submodule.mul_le.mpr ?_)
    intro z hz a _
    change l*(z*a) = 0
    rw [← mul_assoc, show l*z = 0 from (hk hz).2, zero_mul]
  have he : im l (im (l^i) V) = im (l^(i+1)) V := by
    unfold im
    rw [← Submodule.map_comp]
    congr 1
    ext x
    change l*(l^i*x) = l^(i+1)*x
    rw [pow_succ', mul_assoc]
  rw [bx_eq (i := j) (j := i) hp hx (by omega), ← he]
  exact (Nat.add_le_add_left (Submodule.finrank_mono h) _).trans_eq (im_dim _ _)

end Perazzo.Core
end

/-! ## The degree-two hypothesis fixes the kernel dimensions -/

noncomputable section
namespace Perazzo.Core
open Module
universe u
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]
variable {V X : Submodule K A} {L : A →ₗ[K] K}
variable {d i j s T : ℕ} {w l : A}

theorem chain {a : ℕ → ℕ}
    (h : ∀ j, 2 ≤ j → j < T → a (T-j+1) + mc s j ≤ a (T-j))
    (hi : 1 ≤ i) (hi' : i < T) :
    a (T-1) + mc (s+1) i ≤ a (T-i) + (s+1) := by
  induction i, hi using Nat.le_induction with
  | base => rw [mc_one]
  | succ i hi ih =>
    have ht := h (i+1) (by omega) hi'
    rw [show T-(i+1)+1 = T-i by omega] at ht
    specialize ih (by omega)
    rw [mc_step]
    omega

variable [CharZero K] [FiniteDimensional K A]

theorem lower_kernel (hp : Perfect V d L) (ht : T+1 = d) (ht' : 3 ≤ T)
    (hs : 2 ≤ s) (hv : finrank K V = (s+1) + mc (s+1) T)
    (hu : finrank K (V^2 : Submodule K A) ≤ mc (s+1) 2 + mc (s+1) (T-1))
    (hl : l ∈ V) (he : X = nullOn l V) :
    bx V X 2 + mc s T ≤ bx V X T + mc s 2 ∧ mc s T ≤ bx V X T := by
  have hx : X ≤ V := he ▸ inf_le_left
  have h1 := pair_bound hp hx ht ht' hl he.le
  have h2 := im_dim V l
  rw [← he, ← top_bx hp hx ht] at h2
  have h3 : mc (s+1) 2 = (s+1) + mc s 2 := by rw [mc_step s 1, mc_one]
  have h4 : mc (s+1) T = mc (s+1) (T-1) + mc s T := by
    simpa [Nat.sub_add_cancel (show 1 ≤ T by omega)] using mc_step s (T-1)
  have h5 : bx V X 2 + mc s T ≤ bx V X T + mc s 2 := by omega
  refine ⟨h5, ?_⟩
  by_contra! h
  have h6 : bx V X 2 < mc s 2 := by omega
  exact (Nat.not_lt_of_ge h5) (forward_strict (stable_ann V X) (by decide) ht' hs h6)

theorem pencil_bound (hp : Perfect V d L) (ht : T+1 = d) (ht' : 3 ≤ T)
    (hu : finrank K (V^2 : Submodule K A) ≤ mc (s+1) 2 + mc (s+1) (T-1))
    (hl : Good V d L l) (he : X = nullOn l V) (hlo : mc s T ≤ bx V X T)
    (w : A) (hw : w ∈ V) : flagRank V (fun _ => ann X) T w 1 ≤ s := by
  have hx : X ≤ V := he ▸ inf_le_left
  have hb : ∀ j, 1 ≤ j → j ≤ T → mc s j ≤ bx V X j := fun _ hj hj' =>
    backwards (stable_ann V X) hj hj' hlo
  obtain ⟨hinc, -, hpen⟩ := pencil_estimate hp (by omega) hl
  rw [← he] at hinc hpen
  let a := fun i : ℕ => finrank K (im (l^i) V)
  have hstep : ∀ j, 2 ≤ j → j < T → a (T-j+1) + mc s j ≤ a (T-j) := by
    intro j hj hj'
    have h := image_step (i := T-j) (j := j) hp hx (by omega) he.le (hinc _)
    exact (Nat.add_le_add_left (hb j (by omega) hj'.le) _).trans h
  have hchain := chain hstep (i := T-1) (by omega) (by omega)
  unfold a at hchain
  rw [show T-(T-1) = 1 by omega, pow_one] at hchain
  have h1 := pair_bound hp hx ht ht' hl.1 he.le
  have h2 := hb 2 (by decide) (by omega)
  have h3 : mc (s+1) 2 = (s+1) + mc s 2 := by rw [mc_step s 1, mc_one]
  specialize hpen w hw
  rw [show d-2 = T-1 by omega] at hpen
  rw [at_flag hp hx ht hw (by omega : 1 ≤ T)]
  omega

theorem kernel_info (hp : Perfect V d L) (ht : T+1 = d) (ht' : 3 ≤ T)
    (hs : 2 ≤ s) (hv : finrank K V = (s+1) + mc (s+1) T)
    (hu : finrank K (V^2 : Submodule K A) ≤ mc (s+1) 2 + mc (s+1) (T-1))
    (hl : Good V d L l) (he : X = nullOn l V) :
    finrank K X = mc s T ∧ bx V X 2 = mc (bx V X 1) 2 := by
  have hx : X ≤ V := he ▸ inf_le_left
  obtain ⟨h0, h1⟩ := lower_kernel hp ht ht' hs hv hu hl.1 he
  obtain ⟨w, hw, hm⟩ := choose_good hp X T
  have hb : 0 < bx V X T := (mc_pos (by omega : 0 < s) T).trans_le h1
  have hf := pencil_bound hp ht ht' hu hl he h1 w hw.1
  have hfr : flagRank V (fun _ => ann X) T w 1 ≤ s-1+1 := by omega
  obtain ⟨hle, hall⟩ := flag_bounds (stable_ann V X) (by omega : 1 ≤ T) hb hw.1 hm hfr
  rw [Nat.sub_add_cancel (by omega : 1 ≤ s)] at hle hall
  have htq : bx V X T = mc s T := le_antisymm hle h1
  have h2' : mc s 2 ≤ bx V X 2 := backwards (stable_ann V X) (by decide) (by omega) h1
  have h2 : bx V X 2 = mc s 2 := by omega
  exact ⟨(top_bx hp hx ht).symm.trans htq,
    by rw [equality_one hp hx ht ht' hw.1 (hall htq) h2, h2]⟩

end Perazzo.Core
end

/-! ## The sum of the kernels is square-zero -/

noncomputable section
namespace Perazzo.Core
open Module
universe u
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]
variable {V X Y : Submodule K A} {L : A →ₗ[K] K}
variable {d i j s T : ℕ} {w l : A}
variable [CharZero K] [FiniteDimensional K A]

theorem kernel_pair (hp : Perfect V d L) (ht : T+1 = d) (ht' : 3 ≤ T)
    (hs : 2 ≤ s) (hv : finrank K V = (s+1) + mc (s+1) T)
    (hu : finrank K (V^2 : Submodule K A) ≤ mc (s+1) 2 + mc (s+1) (T-1))
    (hl : Good V d L l) (hw : Good V d L w) :
    nullOn l V * nullOn w V ≤ (⊥ : Submodule K A) := by
  obtain ⟨he, hq⟩ := kernel_info hp ht ht' hs hv hu hl rfl
  obtain ⟨he', -⟩ := kernel_info hp ht ht' hs hv hu hw rfl
  refine Submodule.mul_le.mpr ?_
  intro x hx y hy
  change x*y = 0
  by_cases h : w ∈ ann (nullOn l V)
  · have hsub : nullOn l V ≤ nullOn w V := fun z hz => ⟨hz.1, h z hz⟩
    have eq := Submodule.eq_of_le_of_finrank_le hsub (he'.trans he.symm).le
    rw [← eq] at hy
    exact (pencil_estimate hp (by omega) hl).2.1 x hx y hy
  · have hzero : w*y ∈ ann (nullOn l V) := by
      rw [show w*y = 0 from hy.2]
      exact Submodule.zero_mem _
    have hy' := (hilb_two_zero (stable_ann V (nullOn l V)) hq w hw.1 y hy.1 hzero).resolve_left h
    rw [mul_comm]
    exact hy' x hx

theorem big_space (hp : Perfect V d L) (ht : T+1 = d) (ht' : 3 ≤ T)
    (hs : 2 ≤ s) (hv : finrank K V = (s+1) + mc (s+1) T)
    (hu : finrank K (V^2 : Submodule K A) ≤ mc (s+1) 2 + mc (s+1) (T-1)) :
    ∃ X : Submodule K A, X ≤ V ∧ X*X = ⊥ ∧ mc (s+1) T ≤ bx V X T := by
  let I := {l : A // Good V d L l}
  let X : Submodule K A := ⨆ l : I, nullOn l.val V
  have hx : X ≤ V := iSup_le fun _ => inf_le_left
  refine ⟨X, hx, ?_, ?_⟩
  · apply eq_bot_iff.mpr
    unfold X
    rw [Submodule.iSup_mul]
    refine iSup_le fun l => ?_
    rw [Submodule.mul_iSup]
    exact iSup_le fun w => kernel_pair hp ht ht' hs hv hu l.property w.property
  · obtain ⟨l, hl, hm⟩ := choose_good hp X T
    have hk := (kernel_info hp ht ht' hs hv hu hl rfl).1
    have hle : nullOn l V ≤ X :=
      le_iSup (fun l : I => nullOn l.val V) (⟨l, hl⟩ : I)
    have hn : nullOn l V ≤ nullOn l X := le_inf hle inf_le_right
    apply from_cut (stable_ann V X) (by omega : 1 ≤ T) (by omega : 1 ≤ s) hl.1 hm
    rw [bx_cut hp hx hl.1 ht (by omega), ← hk]
    exact Submodule.finrank_mono hn

omit [CharZero K] in
theorem orthogonal (hp : Perfect V d L) (hx : X ≤ V) (hz : X*X = ⊥)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (he : i+j = d) :
    bx V X i + bx V X j ≤ finrank K (V ^ i : Submodule K A) := by
  rw [bx_eq (i := i) (j := j-1) hp hx (by omega),
    bx_eq (i := j) (j := i-1) hp hx (by omega), add_comm]
  have hu := mul_pow_le hx (i-1)
  have hv := mul_pow_le hx (j-1)
  rw [Nat.sub_add_cancel hi] at hu
  rw [Nat.sub_add_cancel hj] at hv
  apply perp_dim hp he hu hv
  intro x hx' y hy'
  have ha := Submodule.mul_mem_mul hx' hy'
  rw [mul_mul_mul_comm, hz, Submodule.bot_mul] at ha
  rw [show x*y = 0 from ha, map_zero]

end Perazzo.Core
end

/-! ## The forced Hilbert vector -/

noncomputable section
namespace Perazzo.Core
open Module
universe u
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]
variable {V X : Submodule K A} {L : A →ₗ[K] K}
variable {d i j s m T : ℕ}

def generated (V X : Submodule K A) : ℕ → Submodule K A
  | 0 => ⊥
  | n+1 => X * V^n

theorem stable_gen (V X : Submodule K A) : Stable V (generated V X) := by
  intro j v hv x hx
  cases j with
  | zero =>
    rw [show x = 0 from hx, mul_zero]
    exact Submodule.zero_mem _
  | succ j =>
    change x ∈ X * V^j at hx
    change v*x ∈ X * V^(j+1)
    rw [pow_succ, ← mul_assoc, mul_comm v]
    exact Submodule.mul_mem_mul hx hv

theorem sum_identity [FiniteDimensional K A] (hp : Perfect V d L)
    (hx : X ≤ V) (hi : 1 ≤ i) (he : i+j=d) :
    hilb V (generated V X) i + bx V X j = finrank K (V ^ i : Submodule K A) := by
  have hsub := mul_pow_le hx (i-1)
  rw [Nat.sub_add_cancel hi] at hsub
  have heq : generated V X i = X * V^(i-1) := by
    cases i with
    | zero => omega
    | succ i => rfl
  rw [bx_eq (i := j) (j := i-1) hp hx (by omega), hilb, heq,
    PDual.quotient_dim, sup_eq_left.mpr hsub]

theorem forced_vector [CharZero K] [FiniteDimensional K A]
    (hp : Perfect V d L) (ht : T+1 = d) (ht' : 3 ≤ T)
    (hs : 2 ≤ s) (hv : finrank K V = (s+1) + mc (s+1) T)
    (hu : finrank K (V^2 : Submodule K A) ≤ mc (s+1) 2 + mc (s+1) (T-1))
    (hi : 1 ≤ i) (hi' : i ≤ T) :
    finrank K (V ^ i : Submodule K A) = mc (s+1) i + mc (s+1) (d-i) := by
  obtain ⟨X, hx, hz, hb⟩ := big_space hp ht ht' hs hv hu
  have hlo : ∀ j, 1 ≤ j → j ≤ T → mc (s+1) j ≤ bx V X j :=
    fun _ hj hj' => backwards (stable_ann V X) hj hj' hb
  have ha := hlo 1 le_rfl (by omega)
  have hsum := sum_identity hp hx (i := 1) (j := T) le_rfl (by omega)
  have hperp := orthogonal hp hx hz (i := 1) (j := T) le_rfl (by omega) (by omega)
  rw [pow_one, hv] at hsum hperp
  have hmc := mc_one (s+1)
  have h₀ : bx V X 1 ≤ mc (s+1) 1 := by omega
  have h₁ : hilb V (generated V X) 1 ≤ mc (s+1) 1 := by omega
  have h₂ : bx V X (d-i) ≤ mc (s+1) (d-i) :=
    (growth_many (stable_ann V X) le_rfl (by omega) h₀).1
  have h₃ := (growth_many (stable_gen V X) le_rfl hi h₁).1
  apply le_antisymm
  · rw [← sum_identity hp hx hi (show i+(d-i)=d by omega)]
    exact Nat.add_le_add h₃ h₂
  · exact (Nat.add_le_add (hlo i hi hi') (hlo (d-i) (by omega) (by omega))).trans
      (orthogonal hp hx hz hi (by omega) (by omega))

end Perazzo.Core

namespace Perazzo
open Module
universe u

/-- The second entry suffices for the full Perazzo vector in characteristic zero. -/
theorem second_entry {K : Type u} [Field K] [CharZero K]
    {m d r : ℕ} (hm : 3 ≤ m) (hd : 4 ≤ d)
    (F : MvPolynomial (Fin r) K) (hne : F ≠ 0) (hF : F.IsHomogeneous d)
    (h1 : dr F 1 = m + (m+d-2).choose (d-1))
    (h2 : dr F 2 ≤ mc m 2 + mc m (d-2)) (i : ℕ) (hi : 1 ≤ i) (hi' : i < d) :
    dr F i = mc m i + mc m (d-i) := by
  obtain ⟨A, instA, alg, fd, V, L, hp, he⟩ := apolar F hne hF
  have hv : finrank K V = (m-1+1) + mc (m-1+1) (d-1) := by
    have h := he 1
    rw [pow_one] at h
    rw [h, h1, Nat.sub_add_cancel (by omega : 1 ≤ m), mc,
      show m+(d-1)-1 = m+d-2 by omega]
  have hu : finrank K (V^2 : Submodule K A) ≤ mc (m-1+1) 2 + mc (m-1+1) (d-1-1) := by
    rw [he, Nat.sub_add_cancel (by omega : 1 ≤ m), show d-1-1 = d-2 by omega]
    exact h2
  have h := Core.forced_vector hp (T := d-1) (by omega) (by omega)
    (s := m-1) (by omega) hv hu hi (by omega)
  rwa [he, Nat.sub_add_cancel (by omega : 1 ≤ m)] at h

end Perazzo
end

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_05572.main := by
  intro K _ _ m d hm hd r F hne hF h1 hupper i hi hi'
  exact Perazzo.second_entry hm hd F hne hF h1 (hupper 2 le_rfl (by omega))
    i (by omega) (by omega)
