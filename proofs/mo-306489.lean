import OMAStatements.S_mo_306489
import Mathlib.Algebra.LinearRecurrence
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.RingTheory.Polynomial.IsIntegral

/-!
# Explicit lower bound for coefficients of rational recurrence solutions
MathOverflow 306489, question by mathstudent42. Lean statement by Asaf Steier's project.
Proof by @brennanmceachran with OpenAI Codex.

Apply the complementary polynomial in the shift to isolate one characteristic
root z at a time. For multiplicity m this leaves an invertible m by m system
over ℚ(z), using only the initial r terms. Clearing a common denominator and
bounding every conjugate of its entries gives a lower bound by Cramer's rule
and the nonzero integral norm. Crucially the number field degree is at most r,
even when the splitting field has much larger degree.
-/

open Polynomial
noncomputable section
namespace RecBound

def block (r m : ℕ) (Q : ℂ[X]) (z : ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  fun n j => ∑ i ∈ Finset.range (r - m + 1), Q.coeff i * (((n.val + i : ℕ) : ℂ) ^ j.val * z ^ (n.val + i))

def rhs (r m : ℕ) (Q : ℂ[X]) (u : ℕ → ℚ) : Fin m → ℂ :=
  fun n => ∑ i ∈ Finset.range (r - m + 1), Q.coeff i * (u (n.val + i) : ℂ)

def small (z : ℂ) (B : ℝ) (a : ℂ) : Prop :=
  a ∈ IntermediateField.adjoin ℚ ({z} : Set ℂ) ∧ IsIntegral ℤ a ∧
    ∀ σ : ℂ →ₐ[ℚ] ℂ, ‖σ a‖ ≤ B

end RecBound
end

open Polynomial
noncomputable section
namespace RecBound
def shiftOp : Module.End ℂ (ℕ → ℂ) where
  toFun v n := v (n+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def act (Q : ℂ[X]) := aeval shiftOp Q
def wave (z : ℂ) (P : ℂ[X]) : ℕ → ℂ := fun n => P.eval (n : ℂ) * z ^ n
end RecBound
end

open Polynomial
noncomputable section
namespace RecBound

theorem wave_step (z : ℂ) (v : ℕ → ℂ) (n : ℕ) :
    act (X - C z) v n = v (n + 1) - z * v n := by
  rw [act, map_sub, aeval_X, aeval_C]
  rfl

theorem zero_initial (z : ℂ) (m : ℕ) (v : ℕ → ℂ) (hv : act ((X - C z)^m) v = 0)
    (h0 : ∀ n < m, v n = 0) : v = 0 := by
  induction m generalizing v with
  | zero =>
    rw [pow_zero, act, map_one] at hv
    exact hv
  | succ m ih =>
    have hd : act (X - C z) v = 0 := by
      apply ih
      · rw [pow_succ, act, map_mul] at hv
        exact hv
      · intro n hn
        rw [wave_step, h0 (n+1) (Nat.succ_lt_succ hn), h0 n (Nat.lt_succ_of_lt hn),
          mul_zero, sub_zero]
    funext n
    change v n = 0
    induction n with
    | zero => exact h0 0 (Nat.succ_pos m)
    | succ n h =>
      have w := congrFun hd n
      rw [wave_step, h, mul_zero, sub_zero] at w
      exact w

theorem wave_inj (z : ℂ) (hz : z ≠ 0) (P : ℂ[X]) (hp : wave z P = 0) : P = 0 := by
  have hinj : Function.Injective (fun i : ℕ => (i : ℂ)) := Nat.cast_injective
  apply eq_zero_of_degree_lt_of_eval_index_eq_zero (Finset.range (P.natDegree+1)) hinj.injOn
  · rw [Finset.card_range]
    exact lt_of_le_of_lt degree_le_natDegree (Nat.cast_lt.mpr (Nat.lt_succ_self _))
  · intro i _
    have hi : P.eval (i : ℂ) * z ^ i = 0 := congrFun hp i
    exact (mul_eq_zero.mp hi).resolve_right (pow_ne_zero _ hz)

theorem wave_diff (z : ℂ) (P : ℂ[X]) (m n : ℕ) :
    act ((X - C z)^m) (wave z P) n =
      (fwdDiff (1 : ℂ))^[m] P.eval (n : ℂ) * z ^ (n + m) := by
  induction m generalizing n with
  | zero =>
    rw [pow_zero, act, map_one]
    rfl
  | succ m ih =>
    have h : act ((X - C z) ^ (m+1)) (wave z P) =
        act (X - C z) (act ((X - C z)^m) (wave z P)) := by
      rw [pow_succ', act, map_mul]
      rfl
    rw [h, wave_step, ih, ih, Function.iterate_succ_apply', fwdDiff, Nat.cast_add, Nat.cast_one,
      show n+1+m = n+m+1 by omega, ← Nat.add_assoc n m 1, pow_succ]
    ring

theorem wave_zero (z : ℂ) (P : ℂ[X]) (m : ℕ) (hP : P.natDegree < m) :
    act ((X - C z)^m) (wave z P) = 0 := by
  funext n
  rw [wave_diff, Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hP, Pi.zero_apply, zero_mul]
  rfl

theorem wave_iff (z : ℂ) (hz : z ≠ 0) (m : ℕ) (hm : 0 < m) (v : ℕ → ℂ) :
    act ((X - C z)^m) v = 0 ↔ ∃ P : ℂ[X], P.natDegree < m ∧ v = wave z P := by
  constructor
  · intro hv
    let g : ℕ → ℂ := fun i => v i / z ^ i
    let P := Lagrange.interpolate (Finset.range m) (fun i => (i : ℂ)) g
    have hinj : Function.Injective (fun i : ℕ => (i : ℂ)) := Nat.cast_injective
    have hh : Set.InjOn (fun i : ℕ => (i : ℂ)) (Finset.range m) := hinj.injOn
    have hP : P.natDegree < m := by
      by_cases h : P = 0
      · simpa [h] using hm
      rw [natDegree_lt_iff_degree_lt h]
      simpa only [Finset.card_range] using Lagrange.degree_interpolate_lt g hh
    refine ⟨P, hP, sub_eq_zero.mp (zero_initial z m (v - wave z P) ?_ ?_)⟩
    · rw [map_sub, hv, wave_zero z P m hP, sub_zero]
    · intro n hn
      rw [Pi.sub_apply, sub_eq_zero]
      change v n = (Lagrange.interpolate (Finset.range m) (fun i => (i : ℂ)) g).eval (n : ℂ) * z ^ n
      rw [Lagrange.eval_interpolate_at_node g hh (Finset.mem_range.mpr hn)]
      exact (div_mul_cancel₀ (v n) (pow_ne_zero n hz)).symm
  · rintro ⟨P, hP, rfl⟩
    exact wave_zero z P m hP

end RecBound
end

open Polynomial
noncomputable section
namespace RecBound

lemma shiftOp_pow_apply (i : ℕ) (v : ℕ → ℂ) (n : ℕ) :
    (shiftOp ^ i) v n = v (n + i) := by
  induction i generalizing n with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (shiftOp ^ i) v (n + 1) = _
    rw [ih, Nat.add_assoc, Nat.add_comm 1]

theorem act_coeff (Q : ℂ[X]) (d : ℕ) (hd : Q.natDegree ≤ d) (v : ℕ → ℂ) (n : ℕ) :
    act Q v n = ∑ i ∈ Finset.range (d + 1), Q.coeff i * v (n+i) := by
  unfold act
  conv_lhs => rw [Q.as_sum_range' (d + 1) (Nat.lt_succ_of_le hd)]
  simp only [map_sum, LinearMap.sum_apply, Finset.sum_apply, aeval_monomial, Module.End.mul_apply,
    Module.algebraMap_end_apply, Pi.smul_apply, shiftOp_pow_apply, smul_eq_mul]

theorem act_init (E : LinearRecurrence ℚ) (u : ℕ → ℚ) (hu : E.IsSolution u) :
    act (E.charPoly.map (Rat.castHom ℂ)) (fun n => (u n : ℂ)) = 0 := by
  funext n
  simp only [act, LinearRecurrence.charPoly, Polynomial.map_sub, Polynomial.map_sum,
    Polynomial.map_monomial, map_sub, map_sum, aeval_monomial, LinearMap.sub_apply,
    LinearMap.sum_apply, Pi.sub_apply, Finset.sum_apply, Module.End.mul_apply,
    Module.algebraMap_end_apply, Pi.smul_apply, shiftOp_pow_apply, smul_eq_mul,
    map_one, one_mul, Pi.zero_apply]
  rw [sub_eq_zero]
  rw [hu n, Rat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => Rat.cast_mul _ _

private lemma split_shift_kernel (f : ℂ → ℂ[X]) (hf : Pairwise (fun i j => IsCoprime (f i) (f j)))
    (s : Finset ℂ) (v : ℕ → ℂ) (hv : act (∏ i ∈ s, f i) v = 0) :
    ∃ w : ℂ → ℕ → ℂ, v = ∑ i ∈ s, w i ∧ ∀ i ∈ s, act (f i) (w i) = 0 := by
  classical
  induction s using Finset.induction_on generalizing v with
  | empty =>
    refine ⟨0, ?_, by simp⟩
    simpa [act] using hv
  | @insert a s ha ih =>
    have hc : IsCoprime (f a) (∏ i ∈ s, f i) :=
      IsCoprime.prod_right fun i hi => hf (show a ≠ i from fun h => ha (h.symm ▸ hi))
    have hv' : v ∈ LinearMap.ker (aeval shiftOp (∏ i ∈ insert a s, f i)) :=
      LinearMap.mem_ker.mpr hv
    rw [Finset.prod_insert ha, ← sup_ker_aeval_eq_ker_aeval_mul_of_coprime shiftOp hc] at hv'
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp hv'
    obtain ⟨w, hw, hw'⟩ := ih y (LinearMap.mem_ker.mp hy)
    refine ⟨fun i => if i = a then x else w i, ?_, ?_⟩
    · rw [Finset.sum_insert ha, if_pos rfl, ← hxy, hw]
      congr 1
      exact Finset.sum_congr rfl fun i hi => (if_neg (show i ≠ a from fun h => ha (h ▸ hi))).symm
    · intro i hi
      dsimp only
      split
      · subst i
        exact LinearMap.mem_ker.mp hx
      · exact hw' i ((Finset.mem_insert.mp hi).resolve_left (by assumption))

theorem decomp (F : ℂ[X]) (hF : F.Monic) (v : ℕ → ℂ) (hv : act F v = 0) :
    ∃ w : ℂ → ℕ → ℂ, v = ∑ z ∈ F.roots.toFinset, w z ∧ ∀ z ∈ F.roots.toFinset,
      act ((X - C z)^(rootMultiplicity z F)) (w z) = 0 ∧
      act (F /ₘ ((X - C z)^(rootMultiplicity z F))) (w z) =
        act (F /ₘ ((X - C z)^(rootMultiplicity z F))) v := by
  classical
  let s := F.roots.toFinset
  let f := fun z => (X - C z)^(rootMultiplicity z F)
  have hf : Pairwise (fun i j => IsCoprime (f i) (f j)) := by
    intro i j hij
    exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hij).isUnit).pow
  have hprod : (∏ i ∈ s, f i) = F := by
    exact (prod_multiset_root_eq_finset_root (p := F)).symm.trans
      ((IsAlgClosed.splits F).eq_prod_roots_of_monic hF).symm
  obtain ⟨w, hw, hw'⟩ := split_shift_kernel f hf s v (hprod.symm ▸ hv)
  refine ⟨w, hw, fun z hz => ⟨hw' z hz, ?_⟩⟩
  change act (F /ₘ f z) (w z) = act (F /ₘ f z) v
  have he : F /ₘ f z = ∏ i ∈ s.erase z, f i := by
    have h : F = f z * ∏ i ∈ s.erase z, f i := hprod.symm.trans (Finset.mul_prod_erase s f hz).symm
    exact (congrArg (· /ₘ f z) h).trans
      (mul_divByMonic_cancel_left _ ((monic_X_sub_C z).pow _))
  rw [he, hw, map_sum]
  symm
  refine Finset.sum_eq_single_of_mem z hz ?_
  intro i hi hiz
  have hd : f i ∣ ∏ j ∈ s.erase z, f j :=
    Finset.dvd_prod_of_mem f (Finset.mem_erase.mpr ⟨hiz, hi⟩)
  obtain ⟨p, hp⟩ := hd
  unfold act
  rw [hp, mul_comm, aeval_mul, Module.End.mul_apply, show aeval shiftOp (f i) (w i) = 0 from hw' i hi,
    map_zero]

end RecBound
end

open Polynomial
noncomputable section
namespace RecBound

theorem block_mul_eval {r m : ℕ} (Q : ℂ[X]) (hd : Q.natDegree ≤ r - m)
    (z : ℂ) (P : ℂ[X]) (hp : P.natDegree < m) (n : Fin m) :
    (block r m Q z).mulVec (fun j => P.coeff j.val) n = act Q (wave z P) n.val := by
  rw [Matrix.mulVec, dotProduct, act_coeff Q (r - m) hd]
  simp only [block, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [wave, eval_eq_sum_range' hp, Finset.sum_range, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem block_system {r m : ℕ} (Q : ℂ[X]) (hd : Q.natDegree ≤ r - m)
    (z : ℂ) (P : ℂ[X]) (hp : P.natDegree < m) (u : ℕ → ℚ)
    (he : act Q (wave z P) = act Q (fun n => (u n : ℂ))) :
    (block r m Q z).mulVec (fun j => P.coeff j.val) = rhs r m Q u := by
  funext n
  rw [block_mul_eval Q hd z P hp n, he, act_coeff Q (r - m) hd]
  rfl

theorem block_invertible {r m : ℕ} (hm : 0 < m) (Q : ℂ[X]) (hd : Q.natDegree ≤ r - m)
    (z : ℂ) (hz : z ≠ 0) (hq : Q.eval z ≠ 0) : (block r m Q z).det ≠ 0 := by
  classical
  intro he
  obtain ⟨c, hc, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  let P := Polynomial.ofFn m c
  have hp : P.natDegree < m := ofFn_natDegree_lt hm c
  have hcoeff : (fun j : Fin m => P.coeff j.val) = c :=
    funext fun j => ofFn_coeff_eq_val_of_lt c j.isLt
  have hw : act ((X - C z)^m) (wave z P) = 0 := wave_zero z P m hp
  have hwq : act Q (wave z P) = 0 := by
    apply zero_initial z m
    · have hcomm : act ((X - C z)^m) (act Q (wave z P)) =
          act Q (act ((X - C z)^m) (wave z P)) := by
        simp only [act, ← Module.End.mul_apply, ← map_mul, mul_comm Q]
      rw [hcomm, hw, map_zero]
    · intro n hn
      have hn' := block_mul_eval Q hd z P hp ⟨n, hn⟩
      rw [hcoeff, hc0] at hn'
      exact hn'.symm
  have hcop : IsCoprime ((X - C z)^m) Q := by
    apply IsCoprime.pow_left
    exact (irreducible_X_sub_C z).coprime_iff_not_dvd.mpr fun h => hq (dvd_iff_isRoot.mp h)
  obtain ⟨a, b, hab⟩ := hcop
  have h1 : act 1 (wave z P) = 0 := by
    rw [← hab]
    unfold act at hw hwq
    simp only [act, map_add, map_mul, LinearMap.add_apply, Module.End.mul_apply,
      hw, hwq, map_zero, add_zero]
  rw [act, map_one] at h1
  have hp0 : P = 0 := wave_inj z hz P h1
  apply hc
  rw [← hcoeff, hp0]
  funext j
  exact coeff_zero _

end RecBound
end

noncomputable section
namespace RecBound
open Polynomial Matrix Cardinal
open scoped Cardinal

/-- The extra transcendence basis of ℂ causes no restriction on the embeddings
of a number field used in the product formula. -/
theorem rec_equiv (K L M : Type) [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M] [IsAlgClosed L] [IsAlgClosed M]
    (hK : #K ≤ ℵ₀) (hL : ℵ₀ < #L) (he : #L = #M) :
    ∃ e : L ≃+* M, ∀ x : K, e (algebraMap K L x) = algebraMap K M x := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K L
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis K M
  have hc : #s = #t := by
    rw [← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs hK hL,
      ← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht hK
        (hL.trans_eq he)]
    exact he
  obtain ⟨e⟩ := Cardinal.eq.mp hc
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let f : MvPolynomial s K ≃ₐ[K] MvPolynomial t K :=
    AlgEquiv.ofAlgHom (MvPolynomial.rename e) (MvPolynomial.rename e.symm)
      (by ext; simp) (by ext; simp)
  let g := (hs.1.aevalEquiv.symm.trans f).trans ht.1.aevalEquiv
  refine ⟨IsAlgClosure.equivOfEquiv L M g.toRingEquiv, fun x => ?_⟩
  rw [IsScalarTower.algebraMap_apply K (Algebra.adjoin K (Set.range ((↑) : s → L))) L x,
    IsAlgClosure.equivOfEquiv_algebraMap]
  exact (congrArg (algebraMap _ M) (g.commutes x)).trans
    (IsScalarTower.algebraMap_apply K _ M x).symm

theorem rec_extend (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (σ : K →ₐ[ℚ] ℂ) :
    ∃ e : ℂ →ₐ[ℚ] ℂ, ∀ x : K, e x = σ x := by
  have hc : #K ≤ ℵ₀ := (Algebra.IsAlgebraic.cardinalMk_le_max ℚ K).trans
    (max_le mk_le_aleph0 le_rfl)
  obtain ⟨e, he⟩ := @rec_equiv K ℂ ℂ _ _ _ (inferInstance : Algebra K ℂ)
    σ.toRingHom.toAlgebra _ _ hc (mk_complex.symm ▸ aleph0_lt_continuum) rfl
  exact ⟨{ e.toRingHom with commutes' := fun x => by simp }, he⟩


theorem rec_lower_aux (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    {x : ℂ} (hK : x ∈ K) (hx : IsIntegral ℤ x) (hn : x ≠ 0)
    {B : ℝ} (hB : 1 ≤ B) (h : ∀ σ : ℂ →ₐ[ℚ] ℂ, ‖σ x‖ ≤ B)
    {a : ℝ} (ha : 0 ≤ a) (hab : ‖x‖ ≤ a * B) :
    1 ≤ a * B ^ Module.finrank ℚ K := by
  classical
  let y : K := ⟨x,hK⟩
  have hy : IsIntegral ℤ y :=
    (isIntegral_algebraMap_iff (A := K) (B := ℂ) (algebraMap K ℂ).injective).mp hx
  obtain ⟨n, hn'⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hy)
  have hn0 : n ≠ 0 := by
    intro hn0
    apply hn
    have h0 : Algebra.norm ℚ y = 0 := by rw [← hn', hn0, map_zero]
    have hy0 : y = 0 := not_ne_iff.mp (Algebra.norm_ne_zero_iff.not.mp (not_ne_iff.mpr h0))
    exact congrArg K.val hy0 |>.trans (map_zero _)
  have hnorm : 1 ≤ ‖algebraMap ℚ ℂ (Algebra.norm ℚ y)‖ := by
    rw [← hn', ← IsScalarTower.algebraMap_apply, algebraMap_int_eq, Int.coe_castRingHom,
      Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hn0
  have hyB (σ : K →ₐ[ℚ] ℂ) : ‖σ y‖ ≤ B := by
    obtain ⟨e, he⟩ := rec_extend K σ
    rw [← he y]
    exact h e
  rw [Algebra.norm_eq_prod_embeddings ℚ ℂ, norm_prod] at hnorm
  refine hnorm.trans ?_
  let S := (Finset.univ : Finset (K →ₐ[ℚ] ℂ)).erase K.val
  have hS : S.card + 1 = Module.finrank ℚ K := by
    rw [← AlgHom.card ℚ K ℂ, ← Finset.card_univ]
    exact Finset.card_erase_add_one (Finset.mem_univ _)
  erw [← Finset.mul_prod_erase _ (fun σ : K →ₐ[ℚ] ℂ => ‖σ y‖) (Finset.mem_univ K.val), ← hS, pow_succ', ← mul_assoc]
  refine mul_le_mul hab ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _) (mul_nonneg ha (zero_le_one.trans hB))
  have hu :=
    (Finset.prod_le_prod (s := S) (f := fun σ => ‖σ y‖) (g := fun _ => B)
      (fun _ _ => norm_nonneg _) (fun σ _ => hyB σ))
  rw [Finset.prod_const] at hu
  exact hu

theorem rec_det {m : ℕ} {z : ℂ} {B : ℝ} {A : Matrix (Fin m) (Fin m) ℂ}
    (ha : ∀ i j, small z B (A i j)) : small z ((m.factorial : ℝ) * B^m) A.det := by
  classical
  rw [det_apply]
  refine ⟨?_, ?_, ?_⟩
  · refine sum_mem fun σ _ => ?_
    have hm : ∏ i, A (σ i) i ∈ IntermediateField.adjoin ℚ ({z} : Set ℂ) :=
      prod_mem fun i _ => (ha (σ i) i).1
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;> simp [e, hm]
  · refine IsIntegral.sum _ fun σ _ => ?_
    have hm : IsIntegral ℤ (∏ i, A (σ i) i) :=
      IsIntegral.prod _ fun i _ => (ha (σ i) i).2.1
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;> simp [e, hm, hm.neg]
  · intro τ
    rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _σ : Equiv.Perm (Fin m), B^m := by
        refine Finset.sum_le_sum fun σ _ => ?_
        have hp : ∏ i, ‖τ (A (σ i) i)‖ ≤ B ^ m := by
          simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
            (Finset.prod_le_prod (s := Finset.univ) (f := fun i => ‖τ (A (σ i) i)‖)
              (g := fun _ => B) (fun _ _ => norm_nonneg _) (fun i _ => (ha (σ i) i).2.2 τ))
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;>
          simpa [e, map_prod, norm_prod] using hp
      _ = _ := by simp [Fintype.card_perm]

theorem matrix_lower {r m : ℕ} {z : ℂ} (hz : IsAlgebraic ℚ z)
    (hd : (minpoly ℚ z).natDegree ≤ r) {A : Matrix (Fin m) (Fin m) ℂ}
    {b c : Fin m → ℂ} {B : ℝ} (hB : 1 ≤ B) (ha : ∀ i j, small z B (A i j))
    (hb : ∀ i, small z B (b i)) (hdet : A.det ≠ 0) (hc : A.mulVec c = b)
    (j : Fin m) (hj : c j ≠ 0) : 1 ≤ ‖c j‖ * ((m.factorial : ℝ) * B^m)^r := by
  let K := IntermediateField.adjoin ℚ ({z} : Set ℂ)
  let : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hz.isIntegral
  have hk : Module.finrank ℚ K ≤ r := (IntermediateField.adjoin.finrank hz.isIntegral).trans_le hd
  have hdB : 1 ≤ (m.factorial : ℝ) * B ^ m :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos m) (one_le_pow₀ hB)
  have hcr : (A.updateCol j b).det = A.det * c j := by
    rw [← cramer_apply, cramer_eq_adjugate_mulVec, ← hc, mulVec_mulVec, adjugate_mul,
      smul_mulVec, one_mulVec]
    rfl
  have hnum := rec_det (A := A.updateCol j b) (z := z) (B := B) (by
    intro i k
    rw [updateCol_apply]
    split
    · exact hb i
    · exact ha i k)
  rw [hcr] at hnum
  have hsize : ‖A.det * c j‖ ≤ ‖c j‖ * ((m.factorial : ℝ) * B ^ m) := by
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left ((rec_det ha).2.2 (AlgHom.id ℚ ℂ)) (norm_nonneg _)
  exact (rec_lower_aux K hnum.1 hnum.2.1 (mul_ne_zero hdet hj) hdB hnum.2.2 (norm_nonneg _)
    hsize).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hdB hk) (norm_nonneg _))

end RecBound
end

open Polynomial
noncomputable section
namespace RecBound

private lemma input_char_coeff (E : LinearRecurrence ℚ) (i : ℕ) (hi : i < E.order) :
    E.charPoly.coeff i = -E.coeffs ⟨i, hi⟩ := by
  rw [LinearRecurrence.charPoly, coeff_sub, coeff_monomial, if_neg hi.ne', zero_sub,
    finsetSum_coeff, Finset.sum_eq_single_of_mem (⟨i, hi⟩ : Fin E.order) (Finset.mem_univ _)]
  · rw [coeff_monomial, if_pos rfl]
  · intro j _ hj
    exact coeff_monomial.trans (if_neg fun h => hj (Fin.ext h))

private lemma input_rat {D H : ℕ} (q : ℚ) (hq : q.num.natAbs ≤ 2^H) (hd : q.den ∣ D) :
    IsIntegral ℤ ((D:ℂ) * (q:ℂ)) ∧ ‖(q:ℂ)‖ ≤ (2:ℝ)^H := by
  have hdp : 1 ≤ (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hdn : (q.den : ℂ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  rw [Rat.cast_def]
  constructor
  · obtain ⟨k, rfl⟩ := hd
    rw [Nat.cast_mul, mul_comm (q.den:ℂ), mul_assoc, mul_div_cancel₀ _ hdn]
    exact (isIntegral_natCast k).mul (isIntegral_intCast q.num)
  · rw [norm_div, Complex.norm_natCast, Complex.norm_intCast]
    apply (div_le_self (abs_nonneg _) hdp).trans
    simpa only [Nat.cast_natAbs, Int.cast_abs, Nat.cast_pow, Nat.cast_ofNat] using
      (Nat.cast_le (α := ℝ)).mpr hq

private lemma input_scale {F : ℂ[X]} (hF : F.Monic) (hdeg : F.natDegree ≠ 0)
    (D : ℕ) (hc : ∀ i, IsIntegral ℤ ((D : ℂ) * F.coeff i))
    (z : ℂ) (hz : F.IsRoot z) : IsIntegral ℤ ((D:ℂ)*z) := by
  refine IsIntegral.of_aeval_monic_of_isIntegral_coeff
    ((monic_scaleRoots_iff (D:ℂ)).mpr hF) (by rw [natDegree_scaleRoots]; exact hdeg) ?_ ?_
  · rw [scaleRoots_eval_mul, hz, mul_zero]
    exact isIntegral_zero
  · intro i
    rw [coeff_scaleRoots]
    rcases lt_trichotomy i F.natDegree with hi | rfl | hi
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hi)
      rw [hk, pow_succ', ← mul_assoc, mul_comm (F.coeff i)]
      exact (hc i).mul ((isIntegral_natCast D).pow _)
    · rw [Nat.sub_self, pow_zero, mul_one, coeff_natDegree, hF.leadingCoeff]
      exact isIntegral_one
    · rw [coeff_eq_zero_of_natDegree_lt hi, zero_mul]
      exact isIntegral_zero

private lemma input_size {F : ℂ[X]} (hF : F.Monic) (H : ℕ) (hc : ∀ i, ‖F.coeff i‖ ≤ (2:ℝ)^H)
    (z : ℂ) (hz : F.IsRoot z) : ‖z‖ ≤ (2:ℝ)^H + 1 := by
  have h : F.cauchyBound ≤ (2:NNReal)^H + 1 := by
    rw [cauchyBound, hF.leadingCoeff, nnnorm_one, div_one]
    refine add_le_add_left (Finset.sup_le ?_) _
    intro n _
    exact NNReal.coe_le_coe.mp (by simpa only [coe_nnnorm, NNReal.coe_pow,
      NNReal.coe_ofNat] using (hc n))
  have hx := NNReal.coe_le_coe.mpr ((hz.norm_lt_cauchyBound hF.ne_zero).le.trans h)
  simpa using hx

private lemma input_total {D r H : ℕ} (hd : D ≤ (2^H)^r * (2^H)^r) :
    (D : ℝ) * ((2:ℝ)^H + 1) ≤ (2:ℝ)^((H+1)*(2*r+1)) := by
  have hd' : (D:ℝ) ≤ ((2:ℝ)^H)^r * ((2:ℝ)^H)^r := by exact_mod_cast hd
  have hp : 1 ≤ (2:ℝ)^H := one_le_pow₀ (by norm_num)
  calc
    _ ≤ ((2:ℝ)^H)^r * ((2:ℝ)^H)^r * (2:ℝ)^(H+1) := by
      apply mul_le_mul hd' _ (by positivity) (by positivity)
      rw [pow_succ]
      linarith
    _ = (2:ℝ)^(H*r+H*r+(H+1)) := by rw [← pow_mul, ← pow_add, ← pow_add]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by nlinarith)

private lemma input_small {D H : ℕ} {U : ℝ}
    (hU : (D : ℝ) * ((2:ℝ)^H + 1) ≤ U) (z : ℂ) (q : ℚ)
    (hq : q.num.natAbs ≤ 2^H) (hd : q.den ∣ D) : small z U ((D:ℂ) * (q:ℂ)) := by
  obtain ⟨hint, hnorm⟩ := input_rat q hq hd
  refine ⟨mul_mem (natCast_mem _ D) (IntermediateField.algebraMap_mem _ q), hint, ?_⟩
  intro σ
  rw [map_mul, map_natCast, map_ratCast, norm_mul, Complex.norm_natCast]
  apply le_trans _ hU
  exact mul_le_mul_of_nonneg_left (hnorm.trans (le_add_of_nonneg_right zero_le_one)) (by positivity)

theorem inputs (E : LinearRecurrence ℚ) (hr : 0 < E.order) (u : ℕ → ℚ) (H : ℕ)
    (h₁ : ∀ i, (E.coeffs i).num.natAbs ≤ 2^H) (h₂ : ∀ i, (E.coeffs i).den ≤ 2^H)
    (h₃ : ∀ i : Fin E.order, (u i.val).num.natAbs ≤ 2^H)
    (h₄ : ∀ i : Fin E.order, (u i.val).den ≤ 2^H)
    (z : ℂ) (hz : (E.charPoly.map (Rat.castHom ℂ)).IsRoot z) :
    let U := (2:ℝ)^((H+1)*(2*E.order+1))
    ∃ D : ℕ, 0 < D ∧ (D:ℝ) ≤ U ∧ small z U ((D:ℂ)*z) ∧
      (∀ i, small z U ((D:ℂ)*(E.charPoly.map (Rat.castHom ℂ)).coeff i)) ∧
      (∀ n < E.order, small z U ((D:ℂ)*(u n:ℂ))) := by
  intro U
  let a := fun i : Fin E.order => (E.coeffs i).den
  let b := fun i : Fin E.order => (u i.val).den
  let D := (∏ i, a i) * (∏ i, b i)
  have hpos : 0 < D := mul_pos (Finset.prod_pos fun i _ => Rat.den_pos _)
    (Finset.prod_pos fun i _ => Rat.den_pos _)
  have hU : (D:ℝ) * ((2:ℝ)^H + 1) ≤ U := by
    apply input_total
    apply Nat.mul_le_mul
    · simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.prod_le_pow_card Finset.univ a (2^H) fun i _ => h₂ i
    · simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.prod_le_pow_card Finset.univ b (2^H) fun i _ => h₄ i
  have hDU : (D:ℝ) ≤ U := le_trans (le_mul_of_one_le_right (by positivity)
    (le_add_of_nonneg_left (by positivity))) hU
  let F := E.charPoly.map (Rat.castHom ℂ)
  have hF : F.Monic := E.charPoly_monic.map _
  have hd : E.charPoly.natDegree = E.order := natDegree_eq_of_degree_eq_some E.charPoly_degree_eq_order
  have hf : F.natDegree = E.order := (natDegree_map _).trans hd
  have hq : ∀ i, (E.charPoly.coeff i).num.natAbs ≤ 2^H ∧ (E.charPoly.coeff i).den ∣ D := by
    intro i
    rcases lt_trichotomy i E.order with hi | hi | hi
    · rw [input_char_coeff E i hi, Rat.neg_num, Int.natAbs_neg, Rat.neg_den]
      exact ⟨h₁ _, dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem a (Finset.mem_univ ⟨i,hi⟩)) _⟩
    · rw [hi, ← hd, coeff_natDegree, E.charPoly_monic.leadingCoeff, Rat.num_one,
          Rat.den_one, Int.natAbs_one]
      exact ⟨one_le_pow₀ (by decide), one_dvd _⟩
    · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi), Rat.num_zero, Rat.den_zero]
      exact ⟨Nat.zero_le _, one_dvd _⟩
  have hs : ∀ i, small z U ((D:ℂ) * F.coeff i) := by
    intro i
    unfold F
    rw [coeff_map]
    exact input_small hU z _ (hq i).1 (hq i).2
  refine ⟨D, hpos, hDU, ?_, hs, ?_⟩
  · refine ⟨mul_mem (natCast_mem _ D) (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton z)),
      input_scale hF (hf.trans_ne hr.ne') D (fun i => (hs i).2.1) z hz, ?_⟩
    intro σ
    have hmap : F.map σ.toRingHom = F := by
      unfold F
      rw [Polynomial.map_map, RingHom.ext_rat (σ.toRingHom.comp (Rat.castHom ℂ)) (Rat.castHom ℂ)]
    have hz' : F.IsRoot (σ z) := by
      rw [← hmap]
      exact hz.map (f := σ.toRingHom)
    have hc : ∀ i, ‖F.coeff i‖ ≤ (2:ℝ)^H := by
      intro i
      unfold F
      rw [coeff_map]
      exact (input_rat _ (hq i).1 (hq i).2).2
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left (input_size hF H hc _ hz') (by positivity)).trans hU
  · intro n hn
    exact input_small hU z _ (h₃ ⟨n,hn⟩)
      (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem b (Finset.mem_univ ⟨n,hn⟩)) _)

end RecBound
end

open Polynomial
noncomputable section
namespace RecBound

def sized (z : ℂ) (D : ℕ) (U : ℝ) (k : ℕ) (a : ℂ) : Prop :=
  small z (U^(2*k)) ((D:ℂ)^k*a)

section
variable {z : ℂ} {U : ℝ} {D k l : ℕ} {x y : ℂ}

lemma sized.first (hu : 1 ≤ U) (h : small z U ((D:ℂ)*x)) : sized z D U 1 x := by
  unfold sized
  rw [pow_one]
  refine ⟨h.1,h.2.1,fun σ => (h.2.2 σ).trans ?_⟩
  simpa using (pow_le_pow_right₀ hu (show 1 ≤ 2*1 by decide))

lemma sized.prod (hx : sized z D U k x) (hy : sized z D U l y) :
    sized z D U (k+l) (x*y) := by
  unfold sized
  rw [pow_add, mul_mul_mul_comm, mul_add, pow_add]
  refine ⟨mul_mem hx.1 hy.1,hx.2.1.mul hy.2.1, fun σ => ?_⟩
  rw [map_mul, norm_mul]
  exact mul_le_mul (hx.2.2 σ) (hy.2.2 σ) (norm_nonneg _) ((norm_nonneg _).trans (hx.2.2 σ))

lemma sized.power (hx : sized z D U 1 x) (n : ℕ) :
    sized z D U n (x^n) := by
  induction n with
  | zero => simp [sized, small, isIntegral_one]
  | succ n ih => rw [pow_succ]; exact ih.prod hx

lemma sized.pad (hu : 1 ≤ U) (hd : (D:ℝ) ≤ U) (hx : sized z D U k x) (hkl : k ≤ l) :
    sized z D U l x := by
  have h : sized z D U 1 1 := by
    apply sized.first hu
    rw [mul_one]
    refine ⟨natCast_mem _ _,isIntegral_natCast _,fun σ => ?_⟩
    simpa using hd
  have ht := hx.prod (h.power (l-k))
  rwa [Nat.add_sub_of_le hkl, one_pow, mul_one] at ht

lemma sized.sum {ι : Type} (s : Finset ι) (f : ι → ℂ) (hd : (D:ℝ) ≤ U)
    (hc : (s.card:ℝ) ≤ U) (h : ∀ i ∈ s, sized z D U k (f i)) :
    sized z D U (k+1) (∑ i ∈ s, f i) := by
  unfold sized
  rw [pow_succ', mul_assoc, Finset.mul_sum]
  refine ⟨mul_mem (natCast_mem _ _) (sum_mem fun i hi => (h i hi).1),
    (isIntegral_natCast _).mul (IsIntegral.sum _ fun i hi => (h i hi).2.1), fun σ => ?_⟩
  rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, map_sum]
  have hu : 0 ≤ U := le_trans (by positivity) hd
  calc
    _ ≤ U * (s.card * U ^ (2*k)) := by
      apply mul_le_mul hd _ (norm_nonneg _) hu
      exact (norm_sum_le _ _).trans (by simpa using Finset.sum_le_sum (s := s) (fun i hi => (h i hi).2.2 σ))
    _ ≤ U * (U * U ^ (2*k)) := by gcongr
    _ = _ := by rw [mul_add, pow_add]; ring

end

lemma reduceQ (F : ℂ[X]) (z : ℂ) (m : ℕ) (hm : (X-C z)^(m+1) ∣ F) :
    F /ₘ (X-C z)^(m+1) = F /ₘ (X-C z)^m /ₘ (X-C z) := by
  obtain ⟨W,rfl⟩ := hm
  rw [mul_divByMonic_cancel_left W ((monic_X_sub_C z).pow _),pow_succ,mul_assoc,
    mul_divByMonic_cancel_left _ ((monic_X_sub_C z).pow _),mul_divByMonic_cancel_left W (monic_X_sub_C z)]

variable {z : ℂ} {U : ℝ} {D r : ℕ}

lemma quotient_size (hu : ((r+1:ℕ):ℝ) ≤ U) (hd : (D:ℝ) ≤ U)
    (hz : sized z D U 1 z) (F : ℂ[X]) (hf : F.natDegree ≤ r)
    (hc : ∀ i, sized z D U 1 (F.coeff i)) (m : ℕ) (hm : (X-C z)^m ∣ F) (i : ℕ) :
    sized z D U (1 + m*(r+1)) ((F /ₘ (X-C z)^m).coeff i) := by
  have hu' : 1 ≤ U := le_trans (by simp) hu
  induction m generalizing i with
  | zero => simpa using hc i
  | succ m ih =>
    have h : (X-C z)^m ∣ F := dvd_trans (pow_dvd_pow _ (Nat.le_succ _)) hm
    have hp : (F /ₘ (X-C z)^m).natDegree ≤ r := by
      rw [natDegree_divByMonic _ ((monic_X_sub_C z).pow _)]
      omega
    rw [reduceQ F z m hm, coeff_divByMonic_X_sub_C, Nat.succ_mul,
      ← Nat.add_assoc, ← Nat.add_assoc]
    apply sized.sum _ _ hd
    · rw [Nat.card_Icc]
      exact le_trans (Nat.cast_le.mpr (by omega)) hu
    · intro j hj
      obtain ⟨_,hj'⟩ := Finset.mem_Icc.mp hj
      exact ((hz.power _).prod (ih h j)).pad hu' hd (by omega)

lemma sized.natval (n : ℕ) (hn : (n:ℝ) ≤ U) (hd : (D:ℝ) ≤ U) :
    sized z D U 1 (n : ℂ) := by
  unfold sized
  rw [pow_one]
  refine ⟨mul_mem (natCast_mem _ _) (natCast_mem _ _),
    (isIntegral_natCast _).mul (isIntegral_natCast _), fun σ => ?_⟩
  rw [map_mul,map_natCast,map_natCast,norm_mul,Complex.norm_natCast,Complex.norm_natCast, mul_one, sq]
  exact mul_le_mul hd hn (by positivity) ((Nat.cast_nonneg _).trans hd)

lemma block_bounds (hu : ((r+1:ℕ):ℝ) ≤ U) (hd : (D:ℝ) ≤ U) (hr : 0 < r)
    (hz : sized z D U 1 z) (F : ℂ[X]) (hf : F.natDegree ≤ r)
    (hc : ∀ i, sized z D U 1 (F.coeff i)) (u : ℕ → ℚ) (hi : ∀ n < r, sized z D U 1 (u n:ℂ))
    (m : ℕ) (hm : (X-C z)^m ∣ F) (hmr : m ≤ r) :
    let Q := F /ₘ (X-C z)^m
    let k := (1+m*(r+1))+(r+r)+1
    (∀ i j, sized z D U k (block r m Q z i j)) ∧
      (∀ i, sized z D U k (rhs r m Q u i)) := by
  have hu' : 1 ≤ U := le_trans (by simp) hu
  have hcard : (((Finset.range (r-m+1)).card:ℕ):ℝ) ≤ U := by
    rw [Finset.card_range]
    exact le_trans (Nat.cast_le.mpr (by omega)) hu
  have hh := quotient_size hu hd hz F hf hc m hm
  constructor
  · intro n j
    apply sized.sum _ _ hd hcard
    intro i hi'
    have him := Finset.mem_range.mp hi'
    have h := sized.natval (z := z) (n.val+i) ((Nat.cast_le.mpr (by omega)).trans hu) hd
    exact (hh i).prod (((h.power j.val).prod (hz.power (n.val+i))).pad hu' hd (by omega))
  · intro n
    apply sized.sum _ _ hd hcard
    intro i hi'
    have him := Finset.mem_range.mp hi'
    exact (hh i).prod ((hi (n.val+i) (by omega)).pad hu' hd (by omega))
end RecBound
end

namespace RecBound

theorem growth (H r m : ℕ) (hm : m ≤ r) :
    let U := (2:ℝ)^((H+1)*(2*r+1))
    let k := (1 + m*(r+1)) + (r+r) + 1
    ((r+1:ℕ):ℝ) ≤ U ∧
      ((m.factorial : ℝ) * (U^(2*k))^m)^r ≤ (2:ℝ)^((H+1)*(r+2)^6) := by
  intro U k
  have hU : ((r+1:ℕ):ℝ) ≤ U := by
    have hexp : r ≤ (H+1)*(2*r+1) := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have h : r+1 ≤ 2^((H+1)*(2*r+1)) :=
      Nat.le_trans (Nat.succ_le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by decide) hexp)
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr h
  refine ⟨hU, ?_⟩
  have hfac : (m.factorial : ℝ) ≤ U ^ m := by
    have h : m.factorial ≤ (r+1)^m :=
      m.factorial_le_pow.trans (Nat.pow_le_pow_left (Nat.le_succ_of_le hm) m)
    rw [← Nat.cast_le (α := ℝ), Nat.cast_pow] at h
    exact h.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hU m)
  have hexp : (2*r+1) * (m + 2*k*m) * r ≤ (r+2)^6 := by
    calc
      _ ≤ (2*r+1) * (r + 2*((1 + r*(r+1)) + (r+r) + 1)*r) * r := by
        unfold k
        gcongr
      _ ≤ (2*r+1) * (r + 2*((1 + r*(r+1)) + (r+r) + 1)*r) * r +
          (r^6 + 8*r^5 + 46*r^4 + 144*r^3 + 235*r^2 + 192*r + 64) :=
        Nat.le_add_right _ _
      _ = (r+2)^6 := by ring
  calc
    _ ≤ (U^m * (U^(2*k))^m)^r := by
      have hu0 : 0 ≤ U := by unfold U; positivity
      gcongr
    _ = (2:ℝ)^((H+1)*((2*r+1)*(m+2*k*m)*r)) := by
      rw [← pow_mul U (2*k) m, ← pow_add, ← pow_mul U _ r]
      unfold U
      rw [← pow_mul]
      congr 1
      ring
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left (H+1) hexp)

end RecBound

open Polynomial
noncomputable section
namespace RecBound

lemma scaled_lower {r m : ℕ} {z : ℂ} (hz : IsAlgebraic ℚ z)
    (hd : (minpoly ℚ z).natDegree ≤ r) {A : Matrix (Fin m) (Fin m) ℂ}
    {b c : Fin m → ℂ} {D k : ℕ} {U : ℝ} (hU : 1 ≤ U) (hD : 0 < D)
    (ha : ∀ i j, sized z D U k (A i j)) (hb : ∀ i, sized z D U k (b i))
    (hdet : A.det ≠ 0) (hc : A.mulVec c = b) (j : Fin m) (hj : c j ≠ 0) :
    1 ≤ ‖c j‖ * ((m.factorial : ℝ) * (U^(2*k))^m)^r := by
  apply matrix_lower hz hd (A := (D:ℂ)^k • A) (b := (D:ℂ)^k • b)
    (c := c) (one_le_pow₀ hU) ha hb _ _ j hj
  · rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero k (by exact_mod_cast hD.ne'))) hdet
  · rw [Matrix.smul_mulVec,hc]

lemma expansion (F : ℂ[X]) (hF : F.Monic) (h0 : F.coeff 0 ≠ 0)
    (u : ℕ → ℚ) (hv : act F (fun n => (u n : ℂ)) = 0) :
    ∃ P : ℂ → ℂ[X],
      (∀ n : ℕ, (u n : ℂ) = ∑ z ∈ F.roots.toFinset, (P z).eval (n : ℂ)*z^n) ∧
      (∀ z ∈ F.roots.toFinset, (P z).natDegree < rootMultiplicity z F) ∧
      (∀ z ∈ F.roots.toFinset, z ≠ 0 ∧
        act (F /ₘ (X-C z)^(rootMultiplicity z F)) (wave z (P z)) =
        act (F /ₘ (X-C z)^(rootMultiplicity z F)) (fun n => (u n : ℂ))) := by
  classical
  obtain ⟨w,hw,h⟩ := decomp F hF _ hv
  have hn (z : ℂ) (hz : z ∈ F.roots.toFinset) : z ≠ 0 := by
    have H := (mem_roots hF.ne_zero).mp (Multiset.mem_toFinset.mp hz)
    rintro rfl
    exact h0 (by simpa [IsRoot,coeff_zero_eq_eval_zero] using H)
  have hh (z : ℂ) (hz : z ∈ F.roots.toFinset) :=
    (wave_iff z (hn z hz) _ ((rootMultiplicity_pos hF.ne_zero).mpr
      ((mem_roots hF.ne_zero).mp (Multiset.mem_toFinset.mp hz))) (w z)).mp (h z hz).1
  choose! P hp he using hh
  refine ⟨P,?_,hp,fun z hz => ⟨hn z hz,?_⟩⟩
  · intro n
    have heq := congrFun hw n
    rw [Finset.sum_apply] at heq
    exact heq.trans (Finset.sum_congr rfl (fun z hz => by rw [he z hz]; rfl))
  · rw [← he z hz]
    exact (h z hz).2
end RecBound
end

open Polynomial RecBound

theorem OMA.solution : type_of% @OMA.S_mo_306489.main := by
  classical
  intro E hr u hu H h₁ h₂ h₃ h₄ h₀ F
  have hm : F.Monic := E.charPoly_monic.map _
  have hdeg : E.charPoly.natDegree = E.order :=
    natDegree_eq_of_degree_eq_some E.charPoly_degree_eq_order
  have hdeg' : F.natDegree = E.order := (natDegree_map _).trans hdeg
  have h0 : F.coeff 0 ≠ 0 := by
    rw [show F = E.charPoly.map (Rat.castHom ℂ) from rfl, coeff_map]
    exact (map_ne_zero (Rat.castHom ℂ)).mpr h₀
  obtain ⟨P,hrep,hdegP,hQ⟩ := expansion F hm h0 u (act_init E u hu)
  refine ⟨P,hrep,hdegP,?_⟩
  intro z hz j hj
  have hroot : F.IsRoot z := (mem_roots hm.ne_zero).mp (Multiset.mem_toFinset.mp hz)
  have ha : aeval z E.charPoly = 0 := (eval_map_algebraMap E.charPoly z).symm.trans hroot
  have halg : IsAlgebraic ℚ z := ⟨E.charPoly,E.charPoly_monic.ne_zero,ha⟩
  have hd : (minpoly ℚ z).natDegree ≤ E.order :=
    (natDegree_le_of_dvd (minpoly.dvd ℚ z ha) E.charPoly_monic.ne_zero).trans_eq hdeg
  let m := rootMultiplicity z F
  let Q := F /ₘ (X-C z)^m
  have he : ((X-C z)^m).natDegree = m := by rw [natDegree_pow,natDegree_X_sub_C,mul_one]
  have hmr : m ≤ E.order := he ▸
    (natDegree_le_of_dvd (pow_rootMultiplicity_dvd F z) hm.ne_zero).trans_eq hdeg'
  have hm0 : 0 < m := (rootMultiplicity_pos hm.ne_zero).mpr hroot
  have hdq : Q.natDegree ≤ E.order - m := by
    rw [show Q = F /ₘ (X-C z)^m from rfl,natDegree_divByMonic _ ((monic_X_sub_C z).pow _),he,hdeg']
  have hdet := block_invertible hm0 Q hdq z (hQ z hz).1
    (eval_divByMonic_pow_rootMultiplicity_ne_zero z hm.ne_zero)
  have hsys := block_system Q hdq z (P z) (hdegP z hz) u (hQ z hz).2
  let U := (2:ℝ)^((H+1)*(2*E.order+1))
  obtain ⟨hU,hgrow⟩ := growth H E.order m hmr
  have hu1 : 1 ≤ U := le_trans (by simp) hU
  obtain ⟨D,hd0,hD,hzD,hFD,huD⟩ := inputs E hr u H h₁ h₂ h₃ h₄ z hroot
  obtain ⟨hA,hb⟩ := block_bounds hU hD hr (sized.first hu1 hzD) F hdeg'.le
    (fun i => sized.first hu1 (hFD i)) u (fun n hn => sized.first hu1 (huD n hn))
    m (pow_rootMultiplicity_dvd F z) hmr
  have hjm : j < m := lt_of_le_of_lt (le_natDegree_of_ne_zero hj) (hdegP z hz)
  exact (scaled_lower halg hd hu1 hd0 hA hb hdet hsys ⟨j,hjm⟩ hj).trans
    (mul_le_mul_of_nonneg_left hgrow (norm_nonneg _))
