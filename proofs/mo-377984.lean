import OMAStatements.S_mo_377984

-- Problem: Degeneration of spectral sequence computing Hochschild cohomology of enveloping algebra of Lie algebroid
-- Upstream: formal-conjectures statements/mo-377984.lean:0 (declaration OMA.S_mo_377984.main)
-- Credit: @qadmium (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Counterexample in characteristic two. Take k = R = ZMod 2, zero anchor and the
three dimensional Lie algebra L = k x + V, where V has basis e1, e2 and ad x acts on V by
the matrix A with A e1 = e2, A e2 = e1 + e2. The square x ^ 2 is a Poisson central
element of Sym L, since the bracket with it is ad x composed with itself, which
preserves the order filtration. It does not lift to a central element of U L modulo the
next filtration step, since A ^ 2 is not a multiple of A. So the differential on page 2
is not zero in cohomological degree 0.
-/

namespace OMA.S_mo_377984.Counterexample

open OMA.S_mo_377984

abbrev K := ZMod 2
abbrev M3 := Matrix (Fin 3) (Fin 3) K

lemma ring_id1 {A : Type*} [Ring A] (X Y W Z : A) (h : X * Y - Y * X = Z) :
    X * (Y * W) - Y * W * X = Z * W + Y * (X * W - W * X) := by
  rw [← h]; noncomm_ring

lemma ring_id2 {A : Type*} [Ring A] (h : (2 : A) = 0) (X a : A) :
    a * (X * X) - X * X * a = X * (X * a - a * X) - (X * a - a * X) * X := by
  have e : a * (X * X) - X * X * a =
      (X * (X * a - a * X) - (X * a - a * X) * X) + 2 * (X * a * X - X * X * a) := by
    noncomm_ring
  rw [e, h, zero_mul, add_zero]

lemma ring_id3 {A : Type*} [Ring A] (X a b : A) :
    X * a - a * X + (X * b - b * X) = X * (a + b) - (a + b) * X := by
  noncomm_ring

lemma ring_id4 {A : Type*} [Ring A] (a b : A) :
    a + 0 + (-1) ^ (0 + 1) * b = a - b := by
  noncomm_ring

/-- The commutator bracket on matrices. -/
instance instLieRingM3 : LieRing M3 := LieRing.ofAssociativeRing

/-- Matrices of the shape a A + (b, c) in the affine Lie algebra of the plane. -/
def g3 : LieSubalgebra K M3 where
  carrier := {M | M 0 0 = 0 ∧ M 1 0 = M 0 1 ∧ M 1 1 = M 0 1 ∧ M 2 0 = 0 ∧ M 2 1 = 0 ∧ M 2 2 = 0}
  add_mem' := by
    rintro M N ⟨h1, h2, h3, h4, h5, h6⟩ ⟨k1, k2, k3, k4, k5, k6⟩
    simp only [Set.mem_ofPred_eq, Matrix.add_apply, h1, h2, h3, h4, h5, h6, k1, k2, k3, k4, k5, k6]
    simp
  zero_mem' := by simp
  smul_mem' := by
    rintro c M ⟨h1, h2, h3, h4, h5, h6⟩
    simp only [Set.mem_ofPred_eq, Matrix.smul_apply, h1, h2, h3, h4, h5, h6]
    simp
  lie_mem' := by
    rintro M N ⟨h1, h2, h3, h4, h5, h6⟩ ⟨k1, k2, k3, k4, k5, k6⟩
    simp only [Set.mem_ofPred_eq, Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_three, h1, h2, h3, h4, h5, h6, k1, k2, k3, k4, k5, k6]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

abbrev L := ↥g3

def anc : L →ₗ⁅K⁆ Derivation K K K := 0

abbrev U := Envelope K K L anc

/-- The defining matrix representation. -/
def genMap : (K × L) →ₗ[K] M3 :=
  LinearMap.coprod (Algebra.linearMap K M3) g3.toSubmodule.subtype

def rhoT : Generators K K L →ₐ[K] M3 := TensorAlgebra.lift K genMap

lemma rhoT_base (r : K) : rhoT (baseGen K K L r) = algebraMap K M3 r := by
  simp [rhoT, baseGen, genMap]

lemma rhoT_lie (x : L) : rhoT (lieGen K K L x) = (x : M3) := by
  have h : g3.toSubmodule.subtype x = (x : M3) := rfl
  simp only [rhoT, lieGen, genMap, TensorAlgebra.lift_ι_apply, LinearMap.coprod_apply, map_zero,
    zero_add, h]

lemma rhoT_rel ⦃a b : Generators K K L⦄ (h : EnvelopeRel K K L anc a b) : rhoT a = rhoT b := by
  induction h with
  | baseOne => rw [rhoT_base]; simp
  | baseMul r s => rw [map_mul, rhoT_base, rhoT_base, rhoT_base, map_mul]
  | baseLie r x =>
    rw [map_mul, rhoT_base, rhoT_lie, rhoT_lie, ← Algebra.smul_def]; rfl
  | anchorLie r x =>
    rw [map_sub, map_mul, map_mul, rhoT_base, rhoT_lie, rhoT_base, Algebra.commutes]
    simp [anc]
  | lieLie x y =>
    rw [map_sub, map_mul, map_mul, rhoT_lie, rhoT_lie, rhoT_lie, LieSubalgebra.coe_bracket,
      Ring.lie_def]

def rho : U →ₐ[K] M3 := RingQuot.liftAlgHom K ⟨rhoT, rhoT_rel⟩

lemma rho_base (r : K) : rho (base anc r) = algebraMap K M3 r := by
  rw [← rhoT_base]; exact RingQuot.liftAlgHom_mkAlgHom_apply K rhoT rhoT_rel _

lemma rho_lie (x : L) : rho (lie anc x) = (x : M3) := by
  rw [← rhoT_lie]; exact RingQuot.liftAlgHom_mkAlgHom_apply K rhoT rhoT_rel _

lemma lie_mul_base (x : L) (r : K) : lie anc x * base anc r = base anc r * lie anc x := by
  have h := RingQuot.mkAlgHom_rel K (EnvelopeRel.anchorLie (anchor := anc) r x)
  rw [map_sub, map_mul, map_mul] at h
  have h0 : RingQuot.mkAlgHom K (EnvelopeRel K K L anc) (baseGen K K L (anc x r)) = 0 := by
    have h1 : baseGen K K L (anc x r) = 0 := (TensorAlgebra.ι K).map_zero
    rw [h1, map_zero]
  rw [h0] at h
  exact sub_eq_zero.mp h

lemma lie_mul_lie (x y : L) :
    lie anc x * lie anc y - lie anc y * lie anc x = lie anc ⁅x, y⁆ := by
  have h := RingQuot.mkAlgHom_rel K (EnvelopeRel.lieLie (anchor := anc) x y)
  rw [map_sub, map_mul, map_mul] at h
  exact h

lemma wordOrder_nonneg : ∀ w : List (K ⊕ L), 0 ≤ wordOrder w
  | [] => le_refl _
  | .inl _ :: w => wordOrder_nonneg w
  | .inr _ :: w => by have := wordOrder_nonneg w; simp only [wordOrder]; omega

lemma word_mem (w : List (K ⊕ L)) {p : ℤ} (h : wordOrder w ≤ p) :
    wordEval anc w ∈ order anc p := Submodule.subset_span ⟨w, h, rfl⟩

lemma lie_mem (x : L) : lie anc x ∈ order anc 1 := by
  have := word_mem [.inr x] (p := 1) (by simp [wordOrder])
  simpa [wordEval] using this

lemma base_mul_mem (r : K) {p : ℤ} {a : U} (ha : a ∈ order anc p) :
    base anc r * a ∈ order anc p := by
  induction ha using Submodule.span_induction with
  | mem a h =>
    obtain ⟨w, hw, rfl⟩ := h
    exact word_mem (.inl r :: w) (by simpa [wordOrder] using hw)
  | zero => rw [mul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha

lemma lie_mul_mem (x : L) {p : ℤ} {a : U} (ha : a ∈ order anc p) :
    lie anc x * a ∈ order anc (p + 1) := by
  induction ha using Submodule.span_induction with
  | mem a h =>
    obtain ⟨w, hw, rfl⟩ := h
    exact word_mem (.inr x :: w) (by simpa [wordOrder] using hw)
  | zero => rw [mul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha

/-- The inner derivation of a Lie generator preserves the order filtration. -/
lemma ad_word (x : L) : ∀ w : List (K ⊕ L),
    lie anc x * wordEval anc w - wordEval anc w * lie anc x ∈ order anc (wordOrder w)
  | [] => by simp [wordEval]
  | .inl r :: w => by
    have h := base_mul_mem r (ad_word x w)
    have e : lie anc x * wordEval anc (.inl r :: w) - wordEval anc (.inl r :: w) * lie anc x
        = base anc r * (lie anc x * wordEval anc w - wordEval anc w * lie anc x) := by
      simp only [wordEval]
      rw [← mul_assoc, lie_mul_base, mul_sub, mul_assoc, mul_assoc]
    rw [e]; exact h
  | .inr y :: w => by
    have h := lie_mul_mem y (ad_word x w)
    have h2 := lie_mul_mem ⁅x, y⁆ (word_mem w le_rfl)
    have e : lie anc x * wordEval anc (.inr y :: w) - wordEval anc (.inr y :: w) * lie anc x
        = lie anc ⁅x, y⁆ * wordEval anc w +
          lie anc y * (lie anc x * wordEval anc w - wordEval anc w * lie anc x) :=
      ring_id1 _ _ _ _ (lie_mul_lie x y)
    rw [e]; exact add_mem h2 h

lemma ad_mem (x : L) {p : ℤ} {a : U} (ha : a ∈ order anc p) :
    lie anc x * a - a * lie anc x ∈ order anc p := by
  induction ha using Submodule.span_induction with
  | mem a h =>
    obtain ⟨w, hw, rfl⟩ := h
    refine Submodule.span_mono ?_ (ad_word x w)
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨v, hv.trans hw, rfl⟩
  | zero => simp
  | add a b _ _ ha hb =>
    have := add_mem ha hb
    rw [ring_id3] at this; exact this
  | smul c a _ ha =>
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]; exact Submodule.smul_mem _ _ ha

lemma two_zero : (2 : U) = 0 := by
  have h : algebraMap K U 2 = 0 := by
    rw [show (2 : K) = 0 from rfl, map_zero]
  rw [← h]; exact (map_ofNat (algebraMap K U) 2).symm

/-- The square of a Lie generator acts by the iterated derivation. -/
lemma sq_mem (x : L) {p : ℤ} {a : U} (ha : a ∈ order anc p) :
    a * (lie anc x * lie anc x) - lie anc x * lie anc x * a ∈ order anc p := by
  have h := ad_mem x (ad_mem x ha)
  have e := ring_id2 two_zero (lie anc x) a
  rw [e]; exact h

lemma rho_word0 : ∀ w : List (K ⊕ L), wordOrder w ≤ 0 →
    ∃ c : K, rho (wordEval anc w) = algebraMap K M3 c
  | [], _ => ⟨1, by simp [wordEval]⟩
  | .inl r :: w, h => by
    obtain ⟨c, hc⟩ := rho_word0 w h
    exact ⟨r * c, by rw [wordEval, map_mul, rho_base, hc, map_mul]⟩
  | .inr y :: w, h => by
    have := wordOrder_nonneg w
    simp only [wordOrder] at h; omega

lemma rho_word1 : ∀ w : List (K ⊕ L), wordOrder w ≤ 1 →
    ∃ (c : K) (l : L), rho (wordEval anc w) = algebraMap K M3 c + (l : M3)
  | [], _ => ⟨1, 0, by simp [wordEval]⟩
  | .inl r :: w, h => by
    obtain ⟨c, l, hc⟩ := rho_word1 w h
    refine ⟨r * c, r • l, ?_⟩
    rw [wordEval, map_mul, rho_base, hc, map_mul, mul_add, ← Algebra.smul_def r (l : M3)]; rfl
  | .inr y :: w, h => by
    obtain ⟨c, hc⟩ := rho_word0 w (by simp only [wordOrder] at h; omega)
    refine ⟨0, c • y, ?_⟩
    rw [wordEval, map_mul, rho_lie, hc, map_zero, zero_add, ← Algebra.commutes,
      ← Algebra.smul_def]; rfl

lemma rho_order0 {a : U} (ha : a ∈ order anc 0) : rho a 0 2 = 0 := by
  induction ha using Submodule.span_induction with
  | mem a h =>
    obtain ⟨w, hw, rfl⟩ := h
    obtain ⟨c, hc⟩ := rho_word0 w hw
    rw [hc, Matrix.algebraMap_matrix_apply]; simp
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, Matrix.add_apply, ha, hb, add_zero]
  | smul c a _ ha => rw [map_smul, Matrix.smul_apply, ha, smul_zero]

lemma rho_order1 {a : U} (ha : a ∈ order anc 1) : rho a 0 0 = rho a 2 2 := by
  induction ha using Submodule.span_induction with
  | mem a h =>
    obtain ⟨w, hw, rfl⟩ := h
    obtain ⟨c, l, hc⟩ := rho_word1 w hw
    obtain ⟨h1, -, -, -, -, h6⟩ := l.2
    rw [hc, Matrix.add_apply, Matrix.add_apply, h1, h6, Matrix.algebraMap_matrix_apply,
      Matrix.algebraMap_matrix_apply]; simp
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, Matrix.add_apply, Matrix.add_apply, ha, hb]
  | smul c a _ ha => rw [map_smul, Matrix.smul_apply, Matrix.smul_apply, ha]

/-- The element x. -/
def xL : L := ⟨!![0, 1, 0; 1, 1, 0; 0, 0, 0], by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl⟩

/-- The element e1. -/
def eL : L := ⟨!![0, 0, 1; 0, 0, 0; 0, 0, 0], by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl⟩

lemma cob_zero (f : Cochain K U 0) (a : Fin 1 → U) :
    coboundary f a = a 0 * f 0 - f 0 * a 0 := by
  have h1 : (fun i : Fin 0 => a i.succ) = 0 := Subsingleton.elim _ _
  have h2 : (fun i : Fin 0 => a i.castSucc) = 0 := Subsingleton.elim _ _
  unfold coboundary
  rw [h1, h2, Fin.sum_univ_zero]
  exact ring_id4 _ _

theorem not_degenerates : ¬ Degenerates (order anc) := by
  intro H
  obtain ⟨g, hg, hd⟩ := H 0 2 2 le_rfl
    (MultilinearMap.constOfIsEmpty K (fun _ : Fin 0 => U) (lie anc xL * lie anc xL)) (by
      intro w a _
      have := lie_mul_mem xL (lie_mem xL)
      simpa using this) (by
      intro w a ha
      rw [cob_zero]
      have := sq_mem xL (ha 0)
      simpa using this)
  have hG : g 0 ∈ order anc 1 := by
    have := hg (fun _ => 0) 0 (fun i => i.elim0)
    simpa using this
  have h := hd (fun _ => 1) (fun _ => lie anc eL) (fun _ => lie_mem eL)
  simp only [cob_zero] at h
  have h0 : lie anc eL * (lie anc xL * lie anc xL) - lie anc xL * lie anc xL * lie anc eL -
      (lie anc eL * g 0 - g 0 * lie anc eL) ∈ order anc 0 := by
    simpa using h
  have h1 := rho_order0 h0
  have h2 := rho_order1 hG
  simp only [map_sub, map_mul, rho_lie] at h1
  generalize rho (g 0) = M at h1 h2
  simp only [xL, eL, Matrix.mul_apply, Fin.sum_univ_three, Matrix.sub_apply, h2] at h1
  simp at h1

end OMA.S_mo_377984.Counterexample

open OMA.S_mo_377984 OMA.S_mo_377984.Counterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_377984.main) := by
  intro H
  exact not_degenerates (H K K L anc (by intro r x; simp [anc]) (by intro r x y; simp [anc]))
