import OMAStatements.S_mo_378052
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

namespace OMA.S_mo_378052
open Matrix Polynomial
open scoped BigOperators Matrix

/- PLAN (multi-session handover)
Overall route.  `main` = necessity (`nec`) + sufficiency (`suff`).

NECESSITY (W*V = (1-X^2)^d • 1  →  semigeneral):
  nec_of_kernel : if for some ζ : ℂ with ζ^2 ≠ 1 the matrix V(ζ) has a nonzero kernel vector,
     no W exists.  [DONE via `core_kernel`, f = eval₂ at ζ; f((1-X^2)^d) = (1-ζ^2)^d ≠ 0]
  nec_core (STUB, research core): ¬ semigeneral → ∃ ζ, ζ^2 ≠ 1 ∧ ∃ y ≠ 0, V(ζ) *ᵥ y = 0.
     Intended split:
     N1a localization: pick x0, I0 = {i | v i ⬝ᵥ x0 = c i} with dependent normals. Chambers whose sign
        pattern outside I0 equals that of x0 ("local chambers") ↔ chambers of the central
        arrangement (v i)_{i∈I0}; for every chamber R, sep(R,Q) = const(R) + |(R∆Q)∩I0| for local Q.
        So a kernel vector of the central Varchenko matrix extends by zero.
     N1b central (hard): central arrangement with dependent normals has singular V(ζ) for some
        ζ with ζ^2≠1 (Varchenko determinant: factor (1-t^{2 m_X}), m_X ≥ 2). Repeated-hyperplane
        special case is `no_inverse_of_pair` (ζ = I).
SUFFICIENCY (semigeneral → ∃ W):
  faceNE P S := ∃ x, v i ⬝ᵥ x = c i (i ∈ S), strict P-sign for i ∉ S.
  Wmat P Q := ∑_{S, faceNE P S, P∆Q ⊆ S} (1-X^2)^(d-|S|) * ∏_{i∈S} (if i∈P ↔ i∈Q then X^2 else -X)
  card_le_of_face : semigeneral ∧ faceNE P S → |S| ≤ d (LinearIndependent.fintype_card_le_finrank)
  local_chambers (S1): semigeneral ∧ faceNE P S → ∀ T ⊆ S, P∆T is a chamber
     (independent rows ⇒ ∃ u, v_i⬝u = ±1 on S; x+εu for small ε; Filter.eventually_all)
  inner_sum (pure algebra, Finset.prod_add): ∑_{T⊆S} ∏_{i∈S}(i∈T ? -X : X^2) * X^{|D∆T|}
       = if S ⊆ D then (-X)^{|S|}(1-X^2)^{|S|} X^{|D|-|S|} else 0
  row_identity: (Wmat*V) P R = (1-X^2)^d * X^{|D|} * ∑_{S⊆D, faceNE P S} (-1)^{|S|},  D = P∆R
  euler (STUB, core): semigeneral, P,R chambers, D = P∆R ≠ ∅ → ∑_{S⊆D, faceNE P S} (-1)^{|S|} = 0
     (Euler characteristic of the partially closed chamber; idea: induction on |D| / sweep)
-/

lemma core_kernel {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [IsDomain R]
    (f : Polynomial ℤ →+* R) (W V : Matrix ι ι (Polynomial ℤ)) (c : Polynomial ℤ)
    (h : W * V = c • (1 : Matrix ι ι (Polynomial ℤ))) (hc : f c ≠ 0)
    (y : ι → R) (hy : y ≠ 0) (hV : (V.map f) *ᵥ y = 0) : False := by
  have h2 : (W.map f * V.map f) *ᵥ y = f c • y := by
    rw [← Matrix.map_mul, h]
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.one_apply, Matrix.smul_apply, apply_ite f]
  rw [← Matrix.mulVec_mulVec, hV, Matrix.mulVec_zero] at h2
  apply hy
  funext i
  have := congrFun h2 i
  simp at this
  rcases this.symm with h3 | h3
  · exact h3
  · exact absurd h3 hc


lemma two_rows {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [IsDomain R]
    (f : Polynomial ℤ →+* R) (W V : Matrix ι ι (Polynomial ℤ)) (c : Polynomial ℤ)
    (h : W * V = c • (1 : Matrix ι ι (Polynomial ℤ))) (hc : f c ≠ 0)
    (P P' : ι) (hP : P ≠ P') (hrow : ∀ Q, f (V Q P') = - f (V Q P)) : False := by
  refine core_kernel f W V c h hc (Pi.single P 1 + Pi.single P' 1) ?_ ?_
  · intro h0
    have := congrFun h0 P
    simp [hP] at this
  · funext Q
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_add_distrib, mul_add, hrow]


lemma card_symmDiff_pair {α : Type*} [DecidableEq α] (S : Finset α) {i j : α} (hij : i ≠ j)
    (hc : (i ∈ S ↔ j ∈ S)) :
    (symmDiff S {i, j}).card + 2 = S.card ∨ (symmDiff S {i, j}).card = S.card + 2 := by
  by_cases hi : i ∈ S
  · left
    have hsub : ({i, j} : Finset α) ⊆ S := by
      intro x hx; simp at hx; rcases hx with rfl | rfl
      · exact hi
      · exact hc.1 hi
    rw [symmDiff_of_ge hsub, Finset.card_sdiff_of_subset hsub, Finset.card_pair hij]
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hij] at this
    omega
  · right
    have hdis : Disjoint S {i, j} := by
      rw [Finset.disjoint_iff_ne]
      intro a ha b hb; simp at hb; rcases hb with rfl | rfl
      · rintro rfl; exact hi ha
      · rintro rfl; exact hi (hc.2 ha)
    rw [Finset.symmDiff_eq_union hdis, Finset.card_union_of_disjoint hdis, Finset.card_pair hij]


lemma sep_eq_card {d m : ℕ} {v : Fin m → Point d} {c : Fin m → ℝ} (P Q : Chamber v c) :
    sep P Q = (symmDiff P.val Q.val).card := rfl

lemma pow_neg_of_pair {R : Type*} [CommRing R] (ζ : R) (hζ : ζ ^ 2 = -1) (a b : ℕ)
    (h : a + 2 = b ∨ a = b + 2) : ζ ^ a = - ζ ^ b := by
  rcases h with rfl | rfl
  · have h4 : ζ ^ (a + 2 + 2) = ζ ^ a := by rw [pow_add, pow_add, hζ]; ring
    rw [pow_add ζ (a + 2), hζ] at h4
    rw [← h4]; ring
  · rw [pow_add, hζ]; ring

lemma sep_pair {d m : ℕ} {v : Fin m → Point d} {c : Fin m → ℝ} {i j : Fin m} (hij : i ≠ j)
    (hcouple : ∀ R S : Chamber v c, ((i ∈ R.val ↔ j ∈ R.val) ↔ (i ∈ S.val ↔ j ∈ S.val)))
    (P P' Q : Chamber v c) (hP' : P'.val = symmDiff P.val {i, j}) :
    (sep Q P' + 2 = sep Q P) ∨ (sep Q P' = sep Q P + 2) := by
  rw [sep_eq_card, sep_eq_card, hP', ← symmDiff_assoc]
  apply card_symmDiff_pair _ hij
  have := hcouple P Q
  simp only [Finset.mem_symmDiff]
  tauto


/-- Necessity, algebraic half of the repeated-hyperplane case: if two indices are coupled
(same support) and some chamber `P` has its mirror `P' = P ∆ {i,j}` also a chamber,
then no polynomial left inverse exists. -/
lemma no_inverse_of_pair {d m : ℕ} {v : Fin m → Point d} {c : Fin m → ℝ} {i j : Fin m}
    (hij : i ≠ j)
    (hcouple : ∀ R S : Chamber v c, ((i ∈ R.val ↔ j ∈ R.val) ↔ (i ∈ S.val ↔ j ∈ S.val)))
    (P P' : Chamber v c) (hP' : P'.val = symmDiff P.val {i, j})
    (W : Matrix (Chamber v c) (Chamber v c) (Polynomial ℤ))
    (hW : W * varchenko v c = ((1 - X ^ 2 : Polynomial ℤ) ^ d) • (1 : Matrix _ _ _)) :
    False := by
  have hne : P ≠ P' := by
    intro h
    have hm : (i ∈ P'.val) ↔ ¬ (i ∈ P.val) := by
      rw [hP', Finset.mem_symmDiff]; simp
    rw [← h] at hm
    tauto
  let f : Polynomial ℤ →+* ℂ := Polynomial.eval₂RingHom (Int.castRingHom ℂ) Complex.I
  have hfX : f X = Complex.I := by simp [f]
  refine two_rows f W (varchenko v c) _ hW ?_ P P' hne ?_
  · simp only [map_pow, map_sub, map_one, hfX, Complex.I_sq]
    norm_num
  · intro Q
    simp only [varchenko, map_pow, hfX]
    exact pow_neg_of_pair _ Complex.I_sq _ _ (sep_pair hij hcouple P P' Q hP')


lemma mem_iff_of_parallel {d m : ℕ} {v : Fin m → Point d} {c : Fin m → ℝ} {i j : Fin m}
    {a : ℝ} (hv : v j = a • v i) (hc : c j = a * c i) (R : Chamber v c) :
    (0 < a → (i ∈ R.val ↔ j ∈ R.val)) ∧ (a < 0 → (i ∈ R.val ↔ j ∉ R.val)) := by
  obtain ⟨x, hx⟩ := R.2
  have hi := hx i
  have hj := hx j
  have hdot : v j ⬝ᵥ x = a * (v i ⬝ᵥ x) := by rw [hv, smul_dotProduct, smul_eq_mul]
  rw [hdot, hc] at hj
  constructor
  · intro ha
    by_cases h1 : i ∈ R.val <;> by_cases h2 : j ∈ R.val <;> simp only [h1, h2, if_true,
      if_false] at hi hj <;> simp only [h1, h2, true_iff, iff_true, not_true, iff_false]
    · nlinarith
    · nlinarith
  · intro ha
    by_cases h1 : i ∈ R.val <;> by_cases h2 : j ∈ R.val <;> simp only [h1, h2, if_true,
      if_false] at hi hj <;> simp only [h1, h2, true_iff, iff_true, not_true, iff_false,
      not_false_eq_true, true_and]
    · nlinarith
    · nlinarith

/-! ## Necessity skeleton -/

lemma nec_of_kernel {d m : ℕ} {v : Fin m → Point d} {c : Fin m → ℝ}
    (W : Matrix (Chamber v c) (Chamber v c) (Polynomial ℤ))
    (hW : W * varchenko v c = ((1 - X ^ 2 : Polynomial ℤ) ^ d) • (1 : Matrix _ _ _))
    (ζ : ℂ) (hζ : ζ ^ 2 ≠ 1) (y : Chamber v c → ℂ) (hy : y ≠ 0)
    (hk : (varchenko v c).map (Polynomial.eval₂RingHom (Int.castRingHom ℂ) ζ) *ᵥ y = 0) :
    False := by
  refine core_kernel _ W _ _ hW ?_ y hy hk
  simp only [map_pow, map_sub, map_one, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  exact pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm hζ))

/-! ## Sufficiency skeleton -/

lemma pow_card_eq_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Finset ι) (x : Polynomial ℤ) :
    x ^ A.card = ∏ i, (if i ∈ A then x else 1) := by
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

lemma prod_ite_split {ι M : Type*} [CommMonoid M] [DecidableEq ι] (S T : Finset ι) (hT : T ⊆ S)
    (a b : ι → M) :
    ∏ i ∈ S, (if i ∈ T then a i else b i) = (∏ i ∈ T, a i) * ∏ i ∈ S \ T, b i := by
  rw [Finset.prod_ite]
  congr 2
  · ext i; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hT h, h⟩⟩
  · ext i; simp [Finset.mem_sdiff]

lemma inner_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (S D : Finset ι) :
    ∑ T ∈ S.powerset, (∏ i ∈ S, (if i ∈ T then (-X : Polynomial ℤ) else X ^ 2)) *
      X ^ (symmDiff D T).card
      = if S ⊆ D then (-X) ^ S.card * (1 - X ^ 2) ^ S.card * X ^ (D.card - S.card) else 0 := by
  set α : ι → Polynomial ℤ := fun i => -X * (if i ∈ D then 1 else X) with hα
  set β : ι → Polynomial ℤ := fun i => X ^ 2 * (if i ∈ D then X else 1) with hβ
  have key : ∀ T ∈ S.powerset, (∏ i ∈ S, (if i ∈ T then (-X : Polynomial ℤ) else X ^ 2)) *
      X ^ (symmDiff D T).card
      = (∏ i ∈ Finset.univ \ S, (if i ∈ D then X else 1)) *
        ((∏ i ∈ T, α i) * ∏ i ∈ S \ T, β i) := by
    intro T hT
    rw [Finset.mem_powerset] at hT
    rw [← prod_ite_split S T hT α β, pow_card_eq_prod, ← Finset.prod_sdiff (Finset.subset_univ S)]
    rw [mul_comm, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    · apply Finset.prod_congr rfl; intro i hi
      have : i ∉ T := fun h => (Finset.mem_sdiff.mp hi).2 (hT h)
      simp [Finset.mem_symmDiff, this]
    · apply Finset.prod_congr rfl; intro i hi
      by_cases h1 : i ∈ T <;> by_cases h2 : i ∈ D <;>
        simp [α, β, Finset.mem_symmDiff, h1, h2] <;> ring
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum, ← Finset.prod_add]
  split_ifs with hSD
  · have h1 : ∏ i ∈ S, (α i + β i) = ∏ i ∈ S, (-X * (1 - X ^ 2)) := by
      apply Finset.prod_congr rfl; intro i hi
      simp [α, β, hSD hi]; ring
    have h2 : ∏ i ∈ Finset.univ \ S, (if i ∈ D then (X : Polynomial ℤ) else 1)
        = X ^ (D.card - S.card) := by
      rw [Finset.prod_ite_mem, Finset.prod_const, ← Finset.card_sdiff_of_subset hSD]
      congr 2; ext i; simp [and_comm]
    rw [h1, h2, Finset.prod_const, mul_pow]; ring
  · obtain ⟨i, hiS, hiD⟩ := Finset.not_subset.mp hSD
    rw [Finset.prod_eq_zero hiS (by simp [α, β, hiD]; ring), mul_zero]


def faceNE {d m : ℕ} (v : Fin m → Point d) (c : Fin m → ℝ) (P S : Finset (Fin m)) : Prop :=
  ∃ x : Point d, ∀ i, if i ∈ S then v i ⬝ᵥ x = c i else
    (if i ∈ P then c i < v i ⬝ᵥ x else v i ⬝ᵥ x < c i)

open Classical in
noncomputable def Wmat {d m : ℕ} (v : Fin m → Point d) (c : Fin m → ℝ) :
    Matrix (Chamber v c) (Chamber v c) (Polynomial ℤ) := fun P Q =>
  ∑ S ∈ Finset.univ.filter (fun S => faceNE v c P.val S ∧ symmDiff P.val Q.val ⊆ S),
    (1 - X ^ 2) ^ (d - S.card) * ∏ i ∈ S, (if (i ∈ P.val ↔ i ∈ Q.val) then X ^ 2 else -X)

lemma card_le_of_face {d m : ℕ} {v : Fin m → Point d} {c : Fin m → ℝ} (hs : semigeneral v c)
    {P S : Finset (Fin m)} (hf : faceNE v c P S) : S.card ≤ d := by
  obtain ⟨x, hx⟩ := hf
  have hI := hs S ⟨x, fun i hi => by simpa [hi] using hx i⟩
  have := hI.fintype_card_le_finrank
  simpa [Fintype.card_coe, Module.finrank_fin_fun] using this

lemma exists_dot_eq {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → Point d)
    (hw : LinearIndependent ℝ w) (s : ι → ℝ) : ∃ u : Point d, ∀ i, w i ⬝ᵥ u = s i := by
  let A : Matrix ι (Fin d) ℝ := Matrix.of w
  have hr : Module.finrank ℝ (LinearMap.range A.mulVecLin) = Fintype.card ι := by
    rw [Matrix.range_mulVecLin, ← Matrix.rank_eq_finrank_span_cols,
      Matrix.rank_eq_finrank_span_row]
    exact finrank_span_eq_card hw
  have htop : LinearMap.range A.mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hr, Module.finrank_fintype_fun_eq_card])
  obtain ⟨u, hu⟩ := LinearMap.range_eq_top.mp htop s
  refine ⟨u, fun i => ?_⟩
  rw [← hu, Matrix.mulVecLin_apply]
  rfl

lemma eventually_side {d : ℕ} (a x0 u : Point d) (b : ℝ) (pos : Prop) [Decidable pos]
    (h : if pos then b < a ⬝ᵥ x0 else a ⬝ᵥ x0 < b) :
    ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      if pos then b < a ⬝ᵥ (x0 + ε • u) else a ⬝ᵥ (x0 + ε • u) < b := by
  have ht : Filter.Tendsto (fun ε : ℝ => a ⬝ᵥ (x0 + ε • u)) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (a ⬝ᵥ x0)) := by
    have : Filter.Tendsto (fun ε : ℝ => a ⬝ᵥ x0 + ε * (a ⬝ᵥ u)) (nhds 0)
        (nhds (a ⬝ᵥ x0 + 0 * (a ⬝ᵥ u))) :=
      ((continuous_const.add (continuous_id.mul continuous_const)).tendsto 0)
    rw [zero_mul, add_zero] at this
    refine (this.mono_left nhdsWithin_le_nhds).congr (fun ε => ?_)
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  split_ifs at h ⊢
  · exact ht.eventually_const_lt h
  · exact ht.eventually_lt_const h

lemma local_chambers {d m : ℕ} {v : Fin m → Point d} {c : Fin m → ℝ} (hs : semigeneral v c)
    {P S : Finset (Fin m)} (hf : faceNE v c P S) {T : Finset (Fin m)} (hT : T ⊆ S) :
    ∃ x : Point d, ∀ i, if i ∈ symmDiff P T then c i < v i ⬝ᵥ x else v i ⬝ᵥ x < c i := by
  classical
  obtain ⟨x0, hx0⟩ := hf
  have hI := hs S ⟨x0, fun i hi => by simpa [hi] using hx0 i⟩
  obtain ⟨u, hu⟩ := exists_dot_eq _ hI
    (fun i => if (i : Fin m) ∈ symmDiff P T then 1 else -1)
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i,
      if i ∈ symmDiff P T then c i < v i ⬝ᵥ (x0 + ε • u) else v i ⬝ᵥ (x0 + ε • u) < c i := by
    rw [Filter.eventually_all]
    intro i
    by_cases hiS : i ∈ S
    · have h0 : v i ⬝ᵥ x0 = c i := by simpa [hiS] using hx0 i
      have h1 := hu ⟨i, hiS⟩
      simp only at h1
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, h0, h1]
      have hε' : (0 : ℝ) < ε := hε
      split_ifs <;> linarith
    · have hiT : i ∉ T := fun h => hiS (hT h)
      apply eventually_side
      have := hx0 i
      simp only [hiS, if_false] at this
      simpa [Finset.mem_symmDiff, hiT] using this
  obtain ⟨ε, hε⟩ := hev.exists
  exact ⟨x0 + ε • u, hε⟩

lemma chamber_sum {d m : ℕ} {v : Fin m → Point d} {c : Fin m → ℝ} (hs : semigeneral v c)
    (P R : Chamber v c) (S : Finset (Fin m)) (hS : faceNE v c P.val S) :
    ∑ Q ∈ Finset.univ.filter (fun Q : Chamber v c => symmDiff P.val Q.val ⊆ S),
      (∏ i ∈ S, (if (i ∈ P.val ↔ i ∈ Q.val) then (X ^ 2 : Polynomial ℤ) else -X)) * X ^ sep Q R
    = ∑ T ∈ S.powerset, (∏ i ∈ S, (if i ∈ T then (-X : Polynomial ℤ) else X ^ 2)) *
        X ^ (symmDiff (symmDiff P.val R.val) T).card := by
  symm
  refine Finset.sum_bij' (fun T hT => (⟨symmDiff P.val T,
      local_chambers hs hS (Finset.mem_powerset.mp hT)⟩ : Chamber v c))
    (fun Q _ => symmDiff P.val Q.val) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    show symmDiff P.val (symmDiff P.val T) ⊆ S
    rw [symmDiff_symmDiff_cancel_left]
    exact Finset.mem_powerset.mp hT
  · intro Q hQ
    exact Finset.mem_powerset.mpr (Finset.mem_filter.mp hQ).2
  · intro T hT
    exact symmDiff_symmDiff_cancel_left P.val T
  · intro Q hQ
    apply Subtype.ext
    show symmDiff P.val (symmDiff P.val Q.val) = Q.val
    exact symmDiff_symmDiff_cancel_left _ _
  · intro T hT
    show _ = (∏ i ∈ S, (if (i ∈ P.val ↔ i ∈ symmDiff P.val T) then (X ^ 2 : Polynomial ℤ)
      else -X)) * X ^ (symmDiff (symmDiff P.val T) R.val).card
    congr 1
    · apply Finset.prod_congr rfl
      intro i _
      by_cases h1 : i ∈ T <;> by_cases h2 : i ∈ P.val <;> simp [Finset.mem_symmDiff, h1, h2]
    · congr 2
      rw [symmDiff_assoc, symmDiff_comm R.val T, ← symmDiff_assoc]

open Classical in
lemma row_identity {d m : ℕ} (v : Fin m → Point d) (c : Fin m → ℝ) (hs : semigeneral v c)
    (P R : Chamber v c) :
    (Wmat v c * varchenko v c) P R = (1 - X ^ 2) ^ d * X ^ (symmDiff P.val R.val).card *
      ∑ S ∈ (symmDiff P.val R.val).powerset.filter (fun S => faceNE v c P.val S),
        ((-1) ^ S.card : Polynomial ℤ) := by
  classical
  set D := symmDiff P.val R.val with hD
  have hidx : D.powerset.filter (fun S => faceNE v c P.val S)
      = Finset.univ.filter (fun S => faceNE v c P.val S ∧ S ⊆ D) := by
    ext S; simp [and_comm]
  rw [hidx, Finset.sum_filter, Finset.mul_sum, Matrix.mul_apply]
  simp only [Wmat, varchenko, Finset.sum_mul, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hf : faceNE v c P.val S
  · have e : ∀ Q : Chamber v c, (if faceNE v c P.val S ∧ symmDiff P.val Q.val ⊆ S then
        (1 - X ^ 2) ^ (d - S.card) * (∏ i ∈ S, (if (i ∈ P.val ↔ i ∈ Q.val) then
          (X ^ 2 : Polynomial ℤ) else -X)) else 0) * X ^ sep Q R
        = if symmDiff P.val Q.val ⊆ S then (1 - X ^ 2) ^ (d - S.card) *
          ((∏ i ∈ S, (if (i ∈ P.val ↔ i ∈ Q.val) then (X ^ 2 : Polynomial ℤ) else -X)) *
            X ^ sep Q R) else 0 := by
      intro Q
      simp only [hf, true_and]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun Q _ => e Q), ← Finset.sum_filter, ← Finset.mul_sum]
    rw [chamber_sum hs P R S hf, inner_sum]
    have hSd := card_le_of_face hs hf
    by_cases hSD : S ⊆ D
    · have hSDc := Finset.card_le_card hSD
      rw [if_pos hSD, if_pos ⟨hf, hSD⟩]
      rw [show ((1 : Polynomial ℤ) - X ^ 2) ^ d = (1 - X ^ 2) ^ (d - S.card) * (1 - X ^ 2) ^ S.card
        from by rw [← pow_add, Nat.sub_add_cancel hSd]]
      rw [show (X : Polynomial ℤ) ^ D.card = X ^ (D.card - S.card) * X ^ S.card
        from by rw [← pow_add, Nat.sub_add_cancel hSDc]]
      rw [neg_pow]; ring
    · rw [if_neg hSD, if_neg (fun h => hSD h.2), mul_zero, mul_zero]
  · simp [hf]

/-! ### Euler identity via induction on |D| (relative version with equality set `E`) -/

lemma local_faces {d m : ℕ} {v : Fin m → Point d} {c : Fin m → ℝ} (hs : semigeneral v c)
    {Q S E' T : Finset (Fin m)} (hf : faceNE v c Q S) (hE : E' ⊆ S) (hT : T ⊆ S) :
    faceNE v c (symmDiff Q T) E' := by
  classical
  obtain ⟨x0, hx0⟩ := hf
  have hI := hs S ⟨x0, fun i hi => by simpa [hi] using hx0 i⟩
  obtain ⟨u, hu⟩ := exists_dot_eq _ hI
    (fun i => if (i : Fin m) ∈ E' then 0 else if (i : Fin m) ∈ symmDiff Q T then 1 else -1)
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i,
      if i ∈ E' then v i ⬝ᵥ (x0 + ε • u) = c i else
      (if i ∈ symmDiff Q T then c i < v i ⬝ᵥ (x0 + ε • u) else v i ⬝ᵥ (x0 + ε • u) < c i) := by
    rw [Filter.eventually_all]
    intro i
    by_cases hiS : i ∈ S
    · have h0 : v i ⬝ᵥ x0 = c i := by simpa [hiS] using hx0 i
      have h1 := hu ⟨i, hiS⟩
      simp only at h1
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, h0, h1]
      have hε' : (0 : ℝ) < ε := hε
      split_ifs <;> linarith
    · have hiT : i ∉ T := fun h => hiS (hT h)
      have hiE : i ∉ E' := fun h => hiS (hE h)
      simp only [hiE, if_false]
      apply eventually_side
      have := hx0 i
      simp only [hiS, if_false] at this
      simpa [Finset.mem_symmDiff, hiT] using this
  obtain ⟨ε, hε⟩ := hev.exists
  exact ⟨x0 + ε • u, hε⟩

lemma faceNE_congr {d m : ℕ} {v : Fin m → Point d} {c : Fin m → ℝ} {Q Q' S : Finset (Fin m)}
    (h : ∀ i, i ∉ S → (i ∈ Q ↔ i ∈ Q')) (hf : faceNE v c Q S) : faceNE v c Q' S := by
  obtain ⟨x, hx⟩ := hf
  refine ⟨x, fun i => ?_⟩
  have := hx i
  by_cases hi : i ∈ S
  · simpa [hi] using this
  · simp only [hi, if_false] at this ⊢
    by_cases hq : i ∈ Q
    · simp only [hq, if_true] at this; simp only [(h i hi).mp hq, if_true]; exact this
    · simp only [hq, if_false] at this
      simp only [show i ∉ Q' from fun h' => hq ((h i hi).mpr h'), if_false]; exact this

lemma face_mono {d m : ℕ} {v : Fin m → Point d} {c : Fin m → ℝ} (hs : semigeneral v c)
    {P E S : Finset (Fin m)} (hf : faceNE v c P (E ∪ S)) : faceNE v c P E := by
  have := local_faces hs hf Finset.subset_union_left (Finset.empty_subset _)
  rwa [← Finset.bot_eq_empty, symmDiff_bot] at this

/-- Walking from `y` (pattern `R`) towards `x` (pattern `P`) inside the flat `L_E`, the first
crossing happens at a point lying on the hyperplanes `K ⊆ D`, `k ∈ K`, with pattern `R`
elsewhere. -/
lemma segment_cross {d m : ℕ} {v : Fin m → Point d} {c : Fin m → ℝ}
    {E R P : Finset (Fin m)} (hy : faceNE v c R E) (hx : faceNE v c P E)
    (hD : (symmDiff R P) \ E ≠ ∅) :
    ∃ K ⊆ (symmDiff R P) \ E, K ≠ ∅ ∧ faceNE v c R (E ∪ K) := by
  classical
  obtain ⟨y, hy⟩ := hy
  obtain ⟨x, hx⟩ := hx
  set D := (symmDiff R P) \ E with hDdef
  set a : Fin m → ℝ := fun i => v i ⬝ᵥ y - c i with ha
  set b : Fin m → ℝ := fun i => v i ⬝ᵥ x - c i with hb
  have hval : ∀ (s : ℝ) i, v i ⬝ᵥ (y + s • (x - y)) - c i = (1 - s) * a i + s * b i := by
    intro s i
    simp only [a, b, dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul]
    ring
  -- sign information
  have hE : ∀ i ∈ E, a i = 0 ∧ b i = 0 := by
    intro i hi
    have h1 := hy i; have h2 := hx i
    simp only [hi, if_true] at h1 h2
    exact ⟨by simp [a, h1], by simp [b, h2]⟩
  have hDs : ∀ i ∈ D, (0 < a i ∧ b i < 0) ∨ (a i < 0 ∧ 0 < b i) := by
    intro i hi
    have hiE : i ∉ E := (Finset.mem_sdiff.mp hi).2
    have hRP := (Finset.mem_sdiff.mp hi).1
    have h1 := hy i; have h2 := hx i
    simp only [hiE, if_false] at h1 h2
    rw [Finset.mem_symmDiff] at hRP
    rcases hRP with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · simp only [h3, h4, if_true, if_false] at h1 h2
      left; constructor <;> simp only [a, b] <;> linarith
    · simp only [h3, h4, if_true, if_false] at h1 h2
      right; constructor <;> simp only [a, b] <;> linarith
  set s : Fin m → ℝ := fun i => a i / (a i - b i) with hsdef
  have hs01 : ∀ i ∈ D, 0 < s i ∧ s i < 1 := by
    intro i hi
    rcases hDs i hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hab : 0 < a i - b i := by linarith
      refine ⟨div_pos h1 hab, (div_lt_one hab).mpr (by linarith)⟩
    · have hab : a i - b i < 0 := by linarith
      refine ⟨div_pos_of_neg_of_neg h1 hab, (div_lt_one_of_neg hab).mpr (by linarith)⟩
  have hDne : D.Nonempty := Finset.nonempty_iff_ne_empty.mpr hD
  obtain ⟨k, hkD, hkmin⟩ := Finset.exists_min_image D s hDne
  set t := s k
  obtain ⟨ht0, ht1⟩ := hs01 k hkD
  refine ⟨D.filter (fun i => s i = t), Finset.filter_subset _ _, ?_, y + t • (x - y), ?_⟩
  · rw [← Finset.nonempty_iff_ne_empty]
    exact ⟨k, Finset.mem_filter.mpr ⟨hkD, rfl⟩⟩
  intro i
  have hv := hval t i
  by_cases hiE : i ∈ E
  · rw [if_pos (Finset.mem_union_left _ hiE)]
    obtain ⟨h1, h2⟩ := hE i hiE
    rw [h1, h2] at hv
    linarith
  by_cases hiD : i ∈ D
  · by_cases hiK : s i = t
    · rw [if_pos (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hiD, hiK⟩))]
      have hsi : s i = a i / (a i - b i) := rfl
      have hab : a i - b i ≠ 0 := by
        rcases hDs i hiD with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> intro h <;> linarith
      rw [hiK] at hsi
      have : t * (a i - b i) = a i := by rw [hsi]; field_simp
      have : (1 - t) * a i + t * b i = 0 := by linarith
      linarith
    · have hiU : i ∉ E ∪ D.filter (fun i => s i = t) := by
        simp only [Finset.mem_union, Finset.mem_filter, not_or, not_and]
        exact ⟨hiE, fun _ => hiK⟩
      rw [if_neg hiU]
      have hlt : t < s i := lt_of_le_of_ne (hkmin i hiD) (Ne.symm hiK)
      have hRP := (Finset.mem_sdiff.mp hiD).1
      rw [Finset.mem_symmDiff] at hRP
      have h1 := hy i
      simp only [hiE, if_false] at h1
      rcases hDs i hiD with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩
      · have hab : 0 < a i - b i := by linarith
        have : t * (a i - b i) < a i := (lt_div_iff₀ hab).mp hlt
        have hiR : i ∈ R := by
          by_contra hiR; simp only [hiR, if_false] at h1; simp only [a] at ha1; linarith
        rw [if_pos hiR]; nlinarith
      · have hab : a i - b i < 0 := by linarith
        have : a i < t * (a i - b i) := (lt_div_iff_of_neg hab).mp hlt
        have hiR : i ∉ R := by
          intro hiR; simp only [hiR, if_true] at h1; simp only [a] at ha1; linarith
        rw [if_neg hiR]; nlinarith
  · have hiU : i ∉ E ∪ D.filter (fun i => s i = t) := by
      simp only [Finset.mem_union, Finset.mem_filter, not_or, not_and]
      exact ⟨hiE, fun h => absurd h hiD⟩
    rw [if_neg hiU]
    have hRP : ¬ (i ∈ symmDiff R P) := fun h => hiD (Finset.mem_sdiff.mpr ⟨h, hiE⟩)
    rw [Finset.mem_symmDiff] at hRP
    have h1 := hy i
    have h2 := hx i
    simp only [hiE, if_false] at h1 h2
    by_cases hiR : i ∈ R
    · have hiP : i ∈ P := by tauto
      simp only [hiR, hiP, if_true] at h1 h2 ⊢
      have : 0 < a i := by simp only [a]; linarith
      have : 0 < b i := by simp only [b]; linarith
      nlinarith
    · have hiP : i ∉ P := by tauto
      simp only [hiR, hiP, if_false] at h1 h2 ⊢
      have : a i < 0 := by simp only [a]; linarith
      have : b i < 0 := by simp only [b]; linarith
      nlinarith

open Classical in
lemma euler_rel {d m : ℕ} {v : Fin m → Point d} {c : Fin m → ℝ} (hs : semigeneral v c) :
    ∀ n : ℕ, ∀ E R P : Finset (Fin m), ((symmDiff R P) \ E).card = n → faceNE v c R E →
      (symmDiff R P) \ E ≠ ∅ →
      ∑ S ∈ ((symmDiff R P) \ E).powerset,
        (if faceNE v c P (E ∪ S) then ((-1) ^ S.card : Polynomial ℤ) else 0) = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro E R P hn hy hD
  by_cases hxP : faceNE v c P E
  swap
  · apply Finset.sum_eq_zero
    intro S _
    rw [if_neg]
    intro h
    exact hxP (face_mono hs h)
  obtain ⟨K, hKD, hK0, hz⟩ := segment_cross hy hxP hD
  obtain ⟨k, hkK⟩ := Finset.nonempty_iff_ne_empty.mpr hK0
  have hkD : k ∈ (symmDiff R P) \ E := hKD hkK
  have hkE : k ∉ E := (Finset.mem_sdiff.mp hkD).2
  have hy' : faceNE v c (symmDiff R {k}) E :=
    local_faces hs hz Finset.subset_union_left (by
      intro i hi
      rw [Finset.mem_singleton] at hi
      subst hi
      exact Finset.mem_union_right _ hkK)
  have hz' : faceNE v c R (insert k E) := by
    have := local_faces hs hz (E' := insert k E) (T := ∅) (by
      intro i hi
      rw [Finset.mem_insert] at hi
      rcases hi with rfl | hi
      · exact Finset.mem_union_right _ hkK
      · exact Finset.mem_union_left _ hi) (Finset.empty_subset _)
    rwa [← Finset.bot_eq_empty, symmDiff_bot] at this
  have hD' : (symmDiff (symmDiff R {k}) P) \ E = ((symmDiff R P) \ E).erase k := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
    by_cases hik : i = k
    · subst hik
      have h := hkD
      simp only [Finset.mem_sdiff, Finset.mem_symmDiff] at h
      simp only [not_true_eq_false, and_false, false_and, iff_false, not_and, not_not]
      tauto
    · simp only [hik, and_true, iff_true, not_false_eq_true]
      tauto
  have hD'' : (symmDiff R P) \ (insert k E) = ((symmDiff R P) \ E).erase k := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
    tauto
  have hlt : (((symmDiff R P) \ E).erase k).card < n := by
    rw [← hn]; exact Finset.card_erase_lt_of_mem hkD
  rw [← Finset.insert_erase hkD, Finset.sum_powerset_insert (Finset.notMem_erase k _)]
  have e2 : ∀ S ∈ (((symmDiff R P) \ E).erase k).powerset,
      (if faceNE v c P (E ∪ insert k S) then ((-1) ^ (insert k S).card : Polynomial ℤ) else 0)
      = - (if faceNE v c P (insert k E ∪ S) then ((-1) ^ S.card : Polynomial ℤ) else 0) := by
    intro S hS
    have hkS : k ∉ S := fun h => Finset.notMem_erase k _ (Finset.mem_powerset.mp hS h)
    rw [Finset.card_insert_of_notMem hkS, show E ∪ insert k S = insert k E ∪ S by
      ext i; simp only [Finset.mem_union, Finset.mem_insert]; tauto]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl e2, Finset.sum_neg_distrib, ← sub_eq_add_neg, sub_eq_zero]
  by_cases hD0 : ((symmDiff R P) \ E).erase k = ∅
  · rw [hD0]
    simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.union_empty,
      Finset.card_empty, pow_zero]
    have hzP : faceNE v c P (insert k E) := by
      refine faceNE_congr (fun i hi => ?_) hz'
      have : i ∉ (symmDiff R P) \ (insert k E) := by rw [hD'', hD0]; simp
      simp only [Finset.mem_sdiff, Finset.mem_symmDiff] at this
      tauto
    rw [if_pos hxP, if_pos hzP]
  · have h1 := ih _ hlt E (symmDiff R {k}) P (by rw [hD']) hy' (by rw [hD']; exact hD0)
    have h2 := ih _ hlt (insert k E) R P (by rw [hD'']) hz' (by rw [hD'']; exact hD0)
    rw [hD'] at h1
    rw [hD''] at h2
    rw [h1, h2]

open Classical in
lemma euler {d m : ℕ} (v : Fin m → Point d) (c : Fin m → ℝ) (hs : semigeneral v c)
    (P R : Chamber v c) (hPR : P ≠ R) :
    ∑ S ∈ (symmDiff P.val R.val).powerset.filter (fun S => faceNE v c P.val S),
        ((-1) ^ S.card : Polynomial ℤ) = 0 := by
  have h := euler_rel hs _ ∅ R.val P.val rfl
    (by obtain ⟨x, hx⟩ := R.2; exact ⟨x, fun i => by simpa using hx i⟩)
    (by
      rw [Finset.sdiff_empty]
      intro h
      exact hPR (Subtype.ext (Finset.symmDiff_eq_empty.mp h).symm))
  rw [Finset.sdiff_empty, symmDiff_comm] at h
  simp only [Finset.empty_union] at h
  rw [Finset.sum_filter]
  exact h

lemma suff {d m : ℕ} (v : Fin m → Point d) (c : Fin m → ℝ) (hs : semigeneral v c) :
    ∃ W : Matrix (Chamber v c) (Chamber v c) (Polynomial ℤ),
      W * varchenko v c = ((1 - X ^ 2 : Polynomial ℤ) ^ d) • (1 : Matrix _ _ _) := by
  classical
  refine ⟨Wmat v c, ?_⟩
  ext P R
  rw [row_identity v c hs P R]
  by_cases hPR : P = R
  · subst hPR
    have hf : (symmDiff P.val P.val).powerset.filter (fun S => faceNE v c P.val S) = {∅} := by
      rw [symmDiff_self]
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
      constructor
      · rintro ⟨h, -⟩; exact Finset.subset_empty.mp h
      · rintro rfl
        refine ⟨le_refl _, ?_⟩
        obtain ⟨x, hx⟩ := P.2
        exact ⟨x, fun i => by simpa using hx i⟩
    rw [hf]
    simp
  · rw [euler v c hs P R hPR]
    simp [Matrix.one_apply_ne hPR]

/-! ## Necessity: localization and central core -/

/-- realizable sign pattern of the central arrangement `(v i)_{i ∈ I0}` -/
def centralReal {d m : ℕ} (v : Fin m → Point d) (I0 T : Finset (Fin m)) : Prop :=
  T ⊆ I0 ∧ ∃ u : Point d, ∀ i ∈ I0, if i ∈ T then 0 < v i ⬝ᵥ u else v i ⬝ᵥ u < 0

lemma local_chamber_exists {d m : ℕ} (v : Fin m → Point d) (c : Fin m → ℝ) (x0 : Point d)
    {T : Finset (Fin m)}
    (hT : centralReal v (Finset.univ.filter (fun i => v i ⬝ᵥ x0 = c i)) T) :
    ∃ x : Point d, ∀ i, if i ∈ T ∪ Finset.univ.filter
        (fun i => ¬ (v i ⬝ᵥ x0 = c i) ∧ c i < v i ⬝ᵥ x0)
      then c i < v i ⬝ᵥ x else v i ⬝ᵥ x < c i := by
  classical
  obtain ⟨hTI, u, hu⟩ := hT
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i,
      if i ∈ T ∪ Finset.univ.filter (fun i => ¬ (v i ⬝ᵥ x0 = c i) ∧ c i < v i ⬝ᵥ x0)
      then c i < v i ⬝ᵥ (x0 + ε • u) else v i ⬝ᵥ (x0 + ε • u) < c i := by
    rw [Filter.eventually_all]
    intro i
    by_cases hi : v i ⬝ᵥ x0 = c i
    · have hiI : i ∈ Finset.univ.filter (fun i => v i ⬝ᵥ x0 = c i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      have h1 := hu i hiI
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε' : (0 : ℝ) < ε := hε
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hi]
      by_cases hiT : i ∈ T
      · rw [if_pos (Finset.mem_union_left _ hiT)]
        rw [if_pos hiT] at h1
        nlinarith
      · rw [if_neg (by simp [hiT, hi])]
        rw [if_neg hiT] at h1
        nlinarith
    · have hiT : i ∉ T := fun h => hi (Finset.mem_filter.mp (hTI h)).2
      apply eventually_side
      rcases lt_or_gt_of_ne hi with h | h
      · rw [if_neg (by simp [hiT, hi]; linarith)]; exact h
      · rw [if_pos (by simp [hi, h])]; exact h
  obtain ⟨ε, hε⟩ := hev.exists
  exact ⟨x0 + ε • u, hε⟩

/-- N1a localization: a kernel vector of the central Varchenko matrix at `x0` extends to one
of the global matrix. -/
lemma nec_local {d m : ℕ} (v : Fin m → Point d) (c : Fin m → ℝ) (x0 : Point d) (ζ : ℂ)
    (z : Finset (Fin m) → ℂ)
    (hz0 : ∃ T, centralReal v (Finset.univ.filter (fun i => v i ⬝ᵥ x0 = c i)) T ∧ z T ≠ 0)
    (hzs : ∀ T, ¬ centralReal v (Finset.univ.filter (fun i => v i ⬝ᵥ x0 = c i)) T → z T = 0)
    (hk : ∀ T, centralReal v (Finset.univ.filter (fun i => v i ⬝ᵥ x0 = c i)) T →
      ∑ T' ∈ (Finset.univ.filter (fun i => v i ⬝ᵥ x0 = c i)).powerset,
        ζ ^ (symmDiff T T').card * z T' = 0) :
    ∃ y : Chamber v c → ℂ, y ≠ 0 ∧
      (varchenko v c).map (Polynomial.eval₂RingHom (Int.castRingHom ℂ) ζ) *ᵥ y = 0 := by
  classical
  set I0 := Finset.univ.filter (fun i => v i ⬝ᵥ x0 = c i) with hI0
  set Pos := Finset.univ.filter (fun i => ¬ (v i ⬝ᵥ x0 = c i) ∧ c i < v i ⬝ᵥ x0) with hPos
  have hdisj : Disjoint Pos I0 := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    exact (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2
  -- local chamber from a central pattern
  have hloc : ∀ T, centralReal v I0 T → ∃ R : Chamber v c, R.val = T ∪ Pos := by
    intro T hT
    obtain ⟨x, hx⟩ := local_chamber_exists v c x0 hT
    exact ⟨⟨T ∪ Pos, x, hx⟩, rfl⟩
  have hTP1 : ∀ T, T ⊆ I0 → (T ∪ Pos) ∩ I0 = T := by
    intro T hT
    rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hT,
      Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.union_empty]
  have hTP2 : ∀ T, T ⊆ I0 → (T ∪ Pos) \ I0 = Pos := by
    intro T hT
    rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.mpr hT, Finset.empty_union,
      Finset.sdiff_eq_self_of_disjoint hdisj]
  let y : Chamber v c → ℂ := fun R => if R.val \ I0 = Pos then z (R.val ∩ I0) else 0
  refine ⟨y, ?_, ?_⟩
  · obtain ⟨T, hT, hzT⟩ := hz0
    obtain ⟨R, hR⟩ := hloc T hT
    intro h0
    have := congrFun h0 R
    simp only [y, Pi.zero_apply, hR, hTP2 T hT.1, hTP1 T hT.1, if_true] at this
    exact hzT this
  · funext Q
    obtain ⟨x, hx⟩ := Q.2
    have hTQ : centralReal v I0 (Q.val ∩ I0) := by
      refine ⟨Finset.inter_subset_right, x - x0, fun i hi => ?_⟩
      have hc : v i ⬝ᵥ x0 = c i := (Finset.mem_filter.mp hi).2
      have := hx i
      rw [dotProduct_sub, hc]
      by_cases hq : i ∈ Q.val
      · rw [if_pos hq] at this; rw [if_pos (Finset.mem_inter.mpr ⟨hq, hi⟩)]; linarith
      · rw [if_neg hq] at this
        rw [if_neg (fun h => hq (Finset.mem_inter.mp h).1)]; linarith
    have hsum := hk _ hTQ
    set c0 := (symmDiff (Q.val \ I0) Pos).card
    have hcard : ∀ R : Chamber v c, R.val \ I0 = Pos →
        (symmDiff Q.val R.val).card = c0 + (symmDiff (Q.val ∩ I0) (R.val ∩ I0)).card := by
      intro R hR
      have e1 : symmDiff Q.val R.val \ I0 = symmDiff (Q.val \ I0) Pos := by
        rw [← hR]; ext i; simp only [Finset.mem_sdiff, Finset.mem_symmDiff]; tauto
      have e2 : symmDiff Q.val R.val ∩ I0 = symmDiff (Q.val ∩ I0) (R.val ∩ I0) := by
        ext i; simp only [Finset.mem_inter, Finset.mem_symmDiff]; tauto
      rw [← Finset.card_sdiff_add_card_inter (symmDiff Q.val R.val) I0, e1, e2]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, varchenko, map_pow,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X_pow, Polynomial.eval₂_X, Pi.zero_apply]
    have hgoal : ∑ R : Chamber v c, ζ ^ sep Q R * y R =
        ∑ T' ∈ I0.powerset, ζ ^ c0 * (ζ ^ (symmDiff (Q.val ∩ I0) T').card * z T') := by
      apply Finset.sum_bij_ne_zero (fun R _ _ => R.val ∩ I0)
      · intro R _ _; exact Finset.mem_powerset.mpr Finset.inter_subset_right
      · intro R1 _ h1 R2 _ h2 he
        have hl1 : R1.val \ I0 = Pos := by
          by_contra hn; apply h1; simp [y, hn]
        have hl2 : R2.val \ I0 = Pos := by
          by_contra hn; apply h2; simp [y, hn]
        apply Subtype.ext
        rw [← Finset.sdiff_union_inter R1.val I0, ← Finset.sdiff_union_inter R2.val I0, hl1, hl2]
        exact congrArg (Pos ∪ ·) he
      · intro T' hT' hne
        have hz : z T' ≠ 0 := fun h => hne (by rw [h]; ring)
        have hreal : centralReal v I0 T' := by
          by_contra hn; exact hz (hzs T' hn)
        obtain ⟨R, hR⟩ := hloc T' hreal
        have hl : R.val \ I0 = Pos := by rw [hR]; exact hTP2 T' hreal.1
        have hi : R.val ∩ I0 = T' := by rw [hR]; exact hTP1 T' hreal.1
        refine ⟨R, Finset.mem_univ _, ?_, hi⟩
        simp only [y, if_pos hl, hi, sep_eq_card]
        rw [hcard R hl, hi, pow_add]
        intro h0; apply hne; rw [← h0]; ring
      · intro R _ hne
        have hl : R.val \ I0 = Pos := by
          by_contra hn; apply hne; simp [y, hn]
        simp only [y, if_pos hl, sep_eq_card]
        rw [hcard R hl, pow_add]; ring
    rw [hgoal, ← Finset.mul_sum, hsum, mul_zero]


/-! ## Central core: determinant argument -/

lemma prod_pm (s : Multiset ℂ) (hs : ∀ r ∈ s, r = 1 ∨ r = -1) :
    (s.map fun a => (X : ℂ[X]) - C a).prod = (X - 1) ^ (s.count 1) * (X + 1) ^ (s.count (-1)) := by
  have hne : (-1 : ℂ) ≠ 1 := by norm_num
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ih' := ih (fun r hr => hs r (Multiset.mem_cons_of_mem hr))
    rw [Multiset.map_cons, Multiset.prod_cons, ih']
    rcases hs a (Multiset.mem_cons_self a s) with rfl | rfl
    · rw [Multiset.count_cons_self, Multiset.count_cons_of_ne hne]
      simp only [map_one, pow_succ]; ring
    · rw [Multiset.count_cons_self, Multiset.count_cons_of_ne hne.symm]
      simp only [map_neg, map_one, sub_neg_eq_add, pow_succ]; ring

lemma coeff_two_one_sub_sq (a : ℕ) : ((1 - X ^ 2 : ℂ[X]) ^ a).coeff 2 = -(a : ℂ) := by
  induction a with
  | zero => simp [Polynomial.coeff_one]
  | succ a ih =>
    have h0 : ((1 - X ^ 2 : ℂ[X]) ^ a).coeff 0 = 1 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]; simp
    rw [pow_succ, mul_sub, mul_one, Polynomial.coeff_sub, ih, Polynomial.coeff_mul_X_pow', if_pos le_rfl,
      Nat.sub_self, h0]
    push_cast; ring

lemma poly_core (q : ℂ[X]) (hr : ∀ ζ, q.eval ζ = 0 → ζ ^ 2 = 1) (h0 : q.eval 0 = 1)
    (hsym : q.eval (-2) = q.eval 2) (M : ℕ)
    (hrev : ‖q.eval 2‖ = 2 ^ M * ‖q.eval (1 / 2)‖) :
    ∃ a : ℕ, q = (1 - X ^ 2) ^ a ∧ 2 * a = M := by
  have hq0 : q ≠ 0 := by
    rintro rfl; simp at h0
  have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := q))
  have hpm : ∀ r ∈ q.roots, r = 1 ∨ r = -1 := by
    intro r hr'
    have := hr r ((Polynomial.mem_roots hq0).mp hr')
    have h2 : (r - 1) * (r + 1) = 0 := by ring_nf; rw [this]; ring
    rcases mul_eq_zero.mp h2 with h | h
    · left; linear_combination h
    · right; linear_combination h
  rw [prod_pm _ hpm] at hfac
  set a := q.roots.count 1
  set b := q.roots.count (-1)
  set l := q.leadingCoeff
  have hev : ∀ z, q.eval z = l * (z - 1) ^ a * (z + 1) ^ b := by
    intro z; rw [← hfac]; simp; ring
  have hl : l ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq0
  rw [hev] at h0
  rw [hev, hev] at hsym
  rw [hev, hev] at hrev
  have hab : a = b := by
    have h1 : ‖l * (-2 - 1) ^ a * (-2 + 1) ^ b‖ = ‖l * (2 - 1) ^ a * (2 + 1) ^ b‖ := by rw [hsym]
    simp only [norm_mul, norm_pow] at h1
    norm_num at h1
    rcases h1 with h1 | h1
    · exact h1
    · exact absurd h1 (by simpa using hl)
  have hM : a + b = M := by
    simp only [norm_mul, norm_pow] at hrev
    norm_num at hrev
    have hl' : ‖l‖ ≠ 0 := by simpa using hl
    have h4 : (2 : ℝ) ^ (a + b) = 2 ^ M := by
      have e : ‖l‖ * 3 ^ b = 2 ^ M * (‖l‖ * (1 / 2) ^ a * (3 / 2) ^ b) := hrev
      rw [div_pow, div_pow, one_pow] at e
      field_simp at e
      rw [pow_add]; exact e
    exact Nat.pow_right_injective (le_refl 2) (by exact_mod_cast h4 : (2:ℕ) ^ (a + b) = 2 ^ M)
  refine ⟨a, ?_, by omega⟩
  have hl2 : l = (-1) ^ a := by
    have : l * (-1) ^ a = 1 := by simpa using h0
    have h5 : ((-1 : ℂ) ^ a) * (-1) ^ a = 1 := by rw [← mul_pow]; simp
    calc l = l * ((-1) ^ a * (-1) ^ a) := by rw [h5, mul_one]
      _ = (-1) ^ a := by rw [← mul_assoc, this, one_mul]
  rw [← hfac, ← hab, hl2, map_pow, map_neg, map_one, ← mul_pow, ← mul_pow]
  congr 1; ring


def CC {d m : ℕ} (v : Fin m → Point d) (I0 : Finset (Fin m)) :=
  {T : Finset (Fin m) // centralReal v I0 T}

open Classical in
noncomputable instance {d m : ℕ} (v : Fin m → Point d) (I0 : Finset (Fin m)) :
    Fintype (CC v I0) := inferInstanceAs (Fintype {T : Finset (Fin m) // _})

noncomputable instance {d m : ℕ} (v : Fin m → Point d) (I0 : Finset (Fin m)) :
    DecidableEq (CC v I0) := Classical.decEq _

noncomputable def Mz {d m : ℕ} (v : Fin m → Point d) (I0 : Finset (Fin m)) (ζ : ℂ) :
    Matrix (CC v I0) (CC v I0) ℂ := Matrix.of fun P Q => ζ ^ (symmDiff P.val Q.val).card

lemma Mz_zero {d m : ℕ} (v : Fin m → Point d) (I0 : Finset (Fin m)) : Mz v I0 0 = 1 := by
  ext P Q
  simp only [Mz, Matrix.of_apply, Matrix.one_apply]
  by_cases h : P = Q
  · subst h; simp
  · rw [if_neg h, zero_pow]
    intro hc
    apply h
    exact Subtype.ext (by
      have := Finset.card_eq_zero.mp hc
      rwa [Finset.symmDiff_eq_empty] at this)

lemma card_symmDiff_parity {α : Type*} [DecidableEq α] (P Q : Finset α) :
    (-1 : ℂ) ^ (symmDiff P Q).card = (-1) ^ P.card * (-1) ^ Q.card := by
  have h1 := Finset.card_sdiff_add_card_inter P Q
  have h2 := Finset.card_sdiff_add_card_inter Q P
  have h3 : (symmDiff P Q).card = (P \ Q).card + (Q \ P).card := by
    rw [symmDiff_def, Finset.sup_eq_union, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  rw [h3, ← pow_add, ← h1, ← h2, Finset.inter_comm Q P]
  rw [show (P \ Q).card + (P ∩ Q).card + ((Q \ P).card + (P ∩ Q).card)
    = (P \ Q).card + (Q \ P).card + 2 * (P ∩ Q).card by ring, pow_add (-1 : ℂ) _ (2 * _),
    pow_mul]
  simp [pow_add]

lemma det_Mz_neg {d m : ℕ} (v : Fin m → Point d) (I0 : Finset (Fin m)) (ζ : ℂ) :
    (Mz v I0 (-ζ)).det = (Mz v I0 ζ).det := by
  set D : Matrix (CC v I0) (CC v I0) ℂ := Matrix.diagonal fun P => (-1) ^ P.val.card
  have hD : D * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext P; rw [← mul_pow]; simp
  have hM : Mz v I0 (-ζ) = D * Mz v I0 ζ * D := by
    ext P Q
    simp only [D, Mz, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply]
    rw [neg_pow, card_symmDiff_parity]; ring
  have hdD : D.det * D.det = 1 := by rw [← Matrix.det_mul, hD, Matrix.det_one]
  rw [hM, Matrix.det_mul, Matrix.det_mul]
  linear_combination (Mz v I0 ζ).det * hdD

lemma centralReal_compl {d m : ℕ} {v : Fin m → Point d} {I0 T : Finset (Fin m)}
    (h : centralReal v I0 T) : centralReal v I0 (I0 \ T) := by
  obtain ⟨hT, u, hu⟩ := h
  refine ⟨Finset.sdiff_subset, -u, fun i hi => ?_⟩
  have := hu i hi
  rw [dotProduct_neg]
  by_cases hiT : i ∈ T
  · rw [if_pos hiT] at this
    rw [if_neg (by simp [hiT])]; linarith
  · rw [if_neg hiT] at this
    rw [if_pos (by simp [hi, hiT])]; linarith

noncomputable def antip {d m : ℕ} (v : Fin m → Point d) (I0 : Finset (Fin m)) : Equiv.Perm (CC v I0) where
  toFun P := ⟨I0 \ P.val, centralReal_compl P.2⟩
  invFun P := ⟨I0 \ P.val, centralReal_compl P.2⟩
  left_inv P := Subtype.ext (Finset.sdiff_sdiff_eq_self P.2.1)
  right_inv P := Subtype.ext (Finset.sdiff_sdiff_eq_self P.2.1)

lemma card_symmDiff_compl {α : Type*} [DecidableEq α] {I0 P Q : Finset α} (hP : P ⊆ I0)
    (hQ : Q ⊆ I0) : (symmDiff P (I0 \ Q)).card + (symmDiff P Q).card = I0.card := by
  have e : symmDiff P (I0 \ Q) = I0 \ symmDiff P Q := by
    ext i
    simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
    have := @hP i; have := @hQ i
    tauto
  have hs : symmDiff P Q ⊆ I0 := by
    intro i hi
    rcases Finset.mem_symmDiff.mp hi with h | h
    · exact hP h.1
    · exact hQ h.1
  rw [e, Finset.card_sdiff_of_subset hs, Nat.sub_add_cancel (Finset.card_le_card hs)]

lemma det_Mz_inv {d m : ℕ} (v : Fin m → Point d) (I0 : Finset (Fin m)) (ζ : ℂ) (hζ : ζ ≠ 0) :
    ‖(Mz v I0 ζ).det‖ = ‖ζ‖ ^ (Fintype.card (CC v I0) * I0.card) * ‖(Mz v I0 ζ⁻¹).det‖ := by
  have hM : (Mz v I0 ζ).submatrix id (antip v I0) = ζ ^ I0.card • Mz v I0 ζ⁻¹ := by
    ext P Q
    simp only [Matrix.submatrix_apply, id, Mz, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    have := card_symmDiff_compl (I0 := I0) P.2.1 Q.2.1
    show ζ ^ (symmDiff P.val (I0 \ Q.val)).card = _
    rw [← this, pow_add, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hζ), mul_one]
  have h2 := congrArg Matrix.det hM
  rw [Matrix.det_permute', Matrix.det_smul] at h2
  have h3 := congrArg norm h2
  simp only [norm_mul, norm_pow] at h3
  have hs : ‖((Equiv.Perm.sign (antip v I0) : ℤ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (antip v I0)) with h | h <;> simp [h]
  rw [hs, one_mul] at h3
  rw [h3, ← pow_mul, mul_comm I0.card]


noncomputable def sP {d m : ℕ} {v : Fin m → Point d} {I0 : Finset (Fin m)} (σ : Equiv.Perm (CC v I0)) : ℕ :=
  ∑ i, (symmDiff (σ i).val i.val).card

lemma one_le_sep_of_ne {d m : ℕ} {v : Fin m → Point d} {I0 : Finset (Fin m)} {P Q : CC v I0}
    (h : P ≠ Q) : 1 ≤ (symmDiff P.val Q.val).card := by
  rw [Nat.one_le_iff_ne_zero]
  intro hc
  apply h
  exact Subtype.ext (by
    have := Finset.card_eq_zero.mp hc
    rwa [Finset.symmDiff_eq_empty] at this)

lemma support_le_sP {d m : ℕ} {v : Fin m → Point d} {I0 : Finset (Fin m)}
    (σ : Equiv.Perm (CC v I0)) : σ.support.card ≤ sP σ := by
  classical
  rw [Finset.card_eq_sum_ones]
  calc ∑ i ∈ σ.support, 1 ≤ ∑ i ∈ σ.support, (symmDiff (σ i).val i.val).card :=
        Finset.sum_le_sum (fun i hi => one_le_sep_of_ne (Equiv.Perm.mem_support.mp hi))
    _ ≤ sP σ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

lemma isSwap_of_sP {d m : ℕ} {v : Fin m → Point d} {I0 : Finset (Fin m)}
    (σ : Equiv.Perm (CC v I0)) (h : sP σ = 2) : σ.IsSwap := by
  rw [← Equiv.Perm.card_support_eq_two]
  have h1 := support_le_sP σ
  have h2 := Equiv.Perm.card_support_ne_one σ
  have h3 : σ.support.card ≠ 0 := by
    intro h0
    rw [Finset.card_eq_zero, Equiv.Perm.support_eq_empty_iff] at h0
    subst h0
    simp [sP] at h
  omega

noncomputable def Xmat {d m : ℕ} (v : Fin m → Point d) (I0 : Finset (Fin m)) :
    Matrix (CC v I0) (CC v I0) ℂ[X] := Matrix.of fun P Q => X ^ (symmDiff P.val Q.val).card

lemma eval_Xmat {d m : ℕ} (v : Fin m → Point d) (I0 : Finset (Fin m)) (ζ : ℂ) :
    (Xmat v I0).det.eval ζ = (Mz v I0 ζ).det := by
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext P Q
  simp [Xmat, Mz]

lemma coeff_Xmat {d m : ℕ} (v : Fin m → Point d) (I0 : Finset (Fin m)) :
    (Xmat v I0).det.coeff 2 =
      -(((Finset.univ.filter (fun σ : Equiv.Perm (CC v I0) => sP σ = 2)).card : ℕ) : ℂ) := by
  rw [Matrix.det_apply, Polynomial.finset_sum_coeff]
  have e : ∀ σ : Equiv.Perm (CC v I0),
      (Equiv.Perm.sign σ • ∏ i, Xmat v I0 (σ i) i).coeff 2 = if sP σ = 2 then -1 else 0 := by
    intro σ
    have hp : ∏ i, Xmat v I0 (σ i) i = X ^ sP σ := by
      simp only [Xmat, Matrix.of_apply, Finset.prod_pow_eq_pow_sum]; rfl
    rw [hp, Units.smul_def, Polynomial.coeff_smul, Polynomial.coeff_X_pow]
    by_cases h : sP σ = 2
    · rw [if_pos h.symm, if_pos h, (isSwap_of_sP σ h).sign_eq]; simp
    · rw [if_neg (Ne.symm h), if_neg h]; simp
  rw [Finset.sum_congr rfl (fun σ _ => e σ), ← Finset.sum_filter]
  simp


lemma swap_eq_of_isSwap {α : Type*} [DecidableEq α] {σ : Equiv.Perm α} (hσ : σ.IsSwap) {P : α}
    (hP : σ P ≠ P) : σ = Equiv.swap P (σ P) := by
  obtain ⟨x, y, hxy, rfl⟩ := hσ
  by_cases h1 : P = x
  · subst h1; simp
  · by_cases h2 : P = y
    · subst h2; rw [Equiv.swap_apply_right, Equiv.swap_comm]
    · exact absurd (Equiv.swap_apply_of_ne_of_ne h1 h2) hP

lemma sep_one_of_sP {d m : ℕ} {v : Fin m → Point d} {I0 : Finset (Fin m)}
    {σ : Equiv.Perm (CC v I0)} (h : sP σ = 2) {P : CC v I0} (hP : σ P ≠ P) :
    (symmDiff P.val (σ P).val).card = 1 := by
  have hs := swap_eq_of_isSwap (isSwap_of_sP σ h) hP
  have hσσ : σ (σ P) = P := by
    set Q := σ P with hQ
    rw [hs]; exact Equiv.swap_apply_right P Q
  have hle : (symmDiff (σ P).val P.val).card + (symmDiff (σ (σ P)).val (σ P).val).card ≤ sP σ := by
    have := Finset.sum_le_sum_of_subset (f := fun i => (symmDiff (σ i).val i.val).card)
      (Finset.subset_univ ({P, σ P} : Finset (CC v I0)))
    rw [Finset.sum_pair (Ne.symm hP)] at this
    exact this
  rw [hσσ, symmDiff_comm (σ P).val] at hle
  have h1 := one_le_sep_of_ne (Ne.symm hP)
  omega

lemma two_K_eq {d m : ℕ} (v : Fin m → Point d) (I0 : Finset (Fin m)) :
    2 * (Finset.univ.filter (fun σ : Equiv.Perm (CC v I0) => sP σ = 2)).card =
      ∑ P : CC v I0, ((Finset.univ.filter (fun σ : Equiv.Perm (CC v I0) => sP σ = 2)).filter
        (fun σ => σ P ≠ P)).card := by
  classical
  set S2 := Finset.univ.filter (fun σ : Equiv.Perm (CC v I0) => sP σ = 2)
  have e1 : ∀ σ ∈ S2, σ.support.card = ∑ P : CC v I0, if σ P ≠ P then 1 else 0 := by
    intro σ _
    rw [← Finset.card_filter]
    congr 1
  calc 2 * S2.card = ∑ σ ∈ S2, σ.support.card := by
        rw [mul_comm, Finset.card_eq_sum_ones, Finset.sum_mul, one_mul]
        apply Finset.sum_congr rfl
        intro σ hσ
        exact (Equiv.Perm.card_support_eq_two.mpr
          (isSwap_of_sP σ (Finset.mem_filter.mp hσ).2)).symm
    _ = ∑ σ ∈ S2, ∑ P : CC v I0, if σ P ≠ P then 1 else 0 := Finset.sum_congr rfl e1
    _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro P _
        rw [Finset.card_filter]

open Classical in
lemma fiber_le {d m : ℕ} (v : Fin m → Point d) (I0 : Finset (Fin m)) (P : CC v I0) :
    ((Finset.univ.filter (fun σ : Equiv.Perm (CC v I0) => sP σ = 2)).filter
        (fun σ => σ P ≠ P)).card ≤
      (I0.filter (fun i => centralReal v I0 (symmDiff P.val {i}))).card := by
  classical
  set T := I0.filter (fun i => centralReal v I0 (symmDiff P.val {i}))
  calc _ ≤ (T.image (fun i => symmDiff P.val {i})).card := by
        apply Finset.card_le_card_of_injOn (fun σ => (σ P).val)
        · intro σ hσ
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hσ
          have h1 := sep_one_of_sP hσ.1.2 hσ.2
          obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
          have hiI : i ∈ I0 := by
            have : i ∈ symmDiff P.val (σ P).val := by rw [hi]; simp
            rcases Finset.mem_symmDiff.mp this with h | h
            · exact P.2.1 h.1
            · exact (σ P).2.1 h.1
          have hQ : symmDiff P.val {i} = (σ P).val := by
            rw [← hi, symmDiff_symmDiff_cancel_left]
          simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
          refine ⟨i, Finset.mem_filter.mpr ⟨hiI, ?_⟩, hQ⟩
          rw [hQ]; exact (σ P).2
        · intro σ hσ τ hτ hst
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hσ hτ
          have e : σ P = τ P := Subtype.ext hst
          rw [swap_eq_of_isSwap (isSwap_of_sP σ hσ.1.2) hσ.2,
            swap_eq_of_isSwap (isSwap_of_sP τ hτ.1.2) hτ.2, e]
    _ ≤ T.card := Finset.card_image_le

open Classical in
lemma all_flips {d m : ℕ} (v : Fin m → Point d) (I0 : Finset (Fin m))
    (hK : 2 * (Finset.univ.filter (fun σ : Equiv.Perm (CC v I0) => sP σ = 2)).card =
      Fintype.card (CC v I0) * I0.card) :
    ∀ P : CC v I0, ∀ i ∈ I0, centralReal v I0 (symmDiff P.val {i}) := by
  classical
  intro P i hi
  by_contra hbad
  have hlt : (I0.filter (fun i => centralReal v I0 (symmDiff P.val {i}))).card < I0.card := by
    apply Finset.card_lt_card
    refine ⟨Finset.filter_subset _ _, fun h => hbad (Finset.mem_filter.mp (h hi)).2⟩
  have hsum : ∑ Q : CC v I0, (I0.filter (fun i => centralReal v I0 (symmDiff Q.val {i}))).card
      < ∑ Q : CC v I0, I0.card :=
    Finset.sum_lt_sum (fun Q _ => Finset.card_filter_le _ _) ⟨P, Finset.mem_univ _, hlt⟩
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  have := two_K_eq v I0
  have h2 := Finset.sum_le_sum (fun Q (_ : Q ∈ Finset.univ) => fiber_le v I0 Q)
  omega


lemma walk {d m : ℕ} (v : Fin m → Point d) (I0 : Finset (Fin m))
    (hall : ∀ P : CC v I0, ∀ i ∈ I0, centralReal v I0 (symmDiff P.val {i}))
    (P0 : Finset (Fin m)) (hP0 : centralReal v I0 P0) :
    ∀ k : ℕ, ∀ T ⊆ I0, (symmDiff T P0).card = k → centralReal v I0 T := by
  intro k
  induction k with
  | zero =>
    intro T _ hk
    have := Finset.card_eq_zero.mp hk
    rw [Finset.symmDiff_eq_empty] at this
    rw [this]; exact hP0
  | succ k ih =>
    intro T hT hk
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < (symmDiff T P0).card)
    have hiI : i ∈ I0 := by
      rcases Finset.mem_symmDiff.mp hi with h | h
      · exact hT h.1
      · exact hP0.1 h.1
    have hT' : symmDiff T {i} ⊆ I0 := by
      intro j hj
      rcases Finset.mem_symmDiff.mp hj with h | h
      · exact hT h.1
      · rw [Finset.mem_singleton.mp h.1]; exact hiI
    have hsub : ({i} : Finset (Fin m)) ⊆ symmDiff T P0 := Finset.singleton_subset_iff.mpr hi
    have hcard : (symmDiff (symmDiff T {i}) P0).card = k := by
      rw [symmDiff_assoc, symmDiff_comm {i} P0, ← symmDiff_assoc, symmDiff_of_ge hsub,
        Finset.card_sdiff_of_subset hsub, hk, Finset.card_singleton]
      rfl
    have h1 := ih _ hT' hcard
    have h2 := hall ⟨_, h1⟩ i hiI
    simpa [symmDiff_assoc] using h2

lemma exists_nonreal {d m : ℕ} (v : Fin m → Point d) (I0 : Finset (Fin m))
    (hdep : ¬ LinearIndependent ℝ (fun i : I0 => v i.val)) :
    ∃ T ⊆ I0, ¬ centralReal v I0 T := by
  classical
  obtain ⟨g, hg, i0, hi0⟩ := Fintype.not_linearIndependent_iff.mp hdep
  let G : Fin m → ℝ := fun j => if h : j ∈ I0 then g ⟨j, h⟩ else 0
  refine ⟨I0.filter (fun j => 0 < G j), Finset.filter_subset _ _, ?_⟩
  rintro ⟨-, u, hu⟩
  have h0 : ∑ i : I0, g i * (v i.val ⬝ᵥ u) = 0 := by
    have := congrArg (fun w => w ⬝ᵥ u) hg
    simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct] at this
    exact this
  have hpos : 0 < ∑ i : I0, g i * (v i.val ⬝ᵥ u) := by
    have hterm : ∀ i : I0, 0 ≤ g i * (v i.val ⬝ᵥ u) ∧ (g i ≠ 0 → 0 < g i * (v i.val ⬝ᵥ u)) := by
      intro i
      have hGi : G i.val = g i := by simp [G, i.2]
      have := hu i.val i.2
      by_cases hp : 0 < g i
      · rw [if_pos (Finset.mem_filter.mpr ⟨i.2, by rw [hGi]; exact hp⟩)] at this
        exact ⟨by positivity, fun _ => mul_pos hp this⟩
      · rw [if_neg (fun h => hp (by rw [← hGi]; exact (Finset.mem_filter.mp h).2))] at this
        push_neg at hp
        refine ⟨mul_nonneg_of_nonpos_of_nonpos hp this.le, fun hne => ?_⟩
        exact mul_pos_of_neg_of_neg (lt_of_le_of_ne hp hne) this
    exact Finset.sum_pos' (fun i _ => (hterm i).1) ⟨i0, Finset.mem_univ _, (hterm i0).2 hi0⟩
  linarith

lemma exists_generic {d m : ℕ} (v : Fin m → Point d) (hv : ∀ i, v i ≠ 0) (I0 : Finset (Fin m)) :
    ∃ u : Point d, ∀ i ∈ I0, v i ⬝ᵥ u ≠ 0 := by
  classical
  let p : Fin m → ℝ[X] := fun i => ∑ j : Fin d, C (v i j) * X ^ (j : ℕ)
  have hp : ∀ i, p i ≠ 0 := by
    intro i hpi
    apply hv i
    funext j
    have := congrArg (fun q => Polynomial.coeff q (j : ℕ)) hpi
    simp only [p, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at this
    rw [Finset.sum_eq_single j (fun b _ hb => if_neg (fun h => hb (Fin.ext h.symm)))
      (fun h => absurd (Finset.mem_univ j) h), if_pos rfl] at this
    exact this
  have hP : ∏ i ∈ I0, p i ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hp i)
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (∏ i ∈ I0, p i).roots.toFinset
  have hne : (∏ i ∈ I0, p i).eval t ≠ 0 := by
    intro h0
    apply ht
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP]
    exact h0
  rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff] at hne
  refine ⟨fun j => t ^ (j : ℕ), fun i hi => ?_⟩
  have := hne i hi
  simpa [p, Polynomial.eval_finset_sum, dotProduct] using this

lemma exists_central {d m : ℕ} (v : Fin m → Point d) (hv : ∀ i, v i ≠ 0) (I0 : Finset (Fin m)) :
    ∃ T, centralReal v I0 T := by
  classical
  obtain ⟨u, hu⟩ := exists_generic v hv I0
  refine ⟨I0.filter (fun i => 0 < v i ⬝ᵥ u), Finset.filter_subset _ _, u, fun i hi => ?_⟩
  by_cases h : 0 < v i ⬝ᵥ u
  · rw [if_pos (Finset.mem_filter.mpr ⟨hi, h⟩)]; exact h
  · have hn : i ∉ I0.filter (fun i => 0 < v i ⬝ᵥ u) := fun h' => h (Finset.mem_filter.mp h').2
    rw [if_neg hn]
    exact lt_of_le_of_ne (not_lt.mp h) (hu i hi)

/-- N1b central core (research part): a dependent central arrangement has a singular
Varchenko matrix at some `ζ` with `ζ^2 ≠ 1`. -/
lemma central_core {d m : ℕ} (v : Fin m → Point d) (hv : ∀ i, v i ≠ 0) (I0 : Finset (Fin m))
    (hdep : ¬ LinearIndependent ℝ (fun i : I0 => v i.val)) :
    ∃ ζ : ℂ, ζ ^ 2 ≠ 1 ∧ ∃ z : Finset (Fin m) → ℂ, (∃ T, centralReal v I0 T ∧ z T ≠ 0) ∧
      (∀ T, ¬ centralReal v I0 T → z T = 0) ∧
      (∀ T, centralReal v I0 T → ∑ T' ∈ I0.powerset, ζ ^ (symmDiff T T').card * z T' = 0) := by
  classical
  by_cases hall : ∀ ζ : ℂ, (Mz v I0 ζ).det = 0 → ζ ^ 2 = 1
  · exfalso
    have hr : ∀ ζ, (Xmat v I0).det.eval ζ = 0 → ζ ^ 2 = 1 :=
      fun ζ h => hall ζ (by rwa [eval_Xmat] at h)
    have h0 : (Xmat v I0).det.eval 0 = 1 := by rw [eval_Xmat, Mz_zero, Matrix.det_one]
    have hsym : (Xmat v I0).det.eval (-2) = (Xmat v I0).det.eval 2 := by
      rw [eval_Xmat, eval_Xmat, det_Mz_neg]
    have hrev : ‖(Xmat v I0).det.eval 2‖ =
        2 ^ (Fintype.card (CC v I0) * I0.card) * ‖(Xmat v I0).det.eval (1 / 2)‖ := by
      rw [eval_Xmat, eval_Xmat, det_Mz_inv v I0 2 two_ne_zero, one_div]
      norm_num
    obtain ⟨a, hqa, ha⟩ := poly_core _ hr h0 hsym _ hrev
    have hc := coeff_Xmat v I0
    rw [hqa, coeff_two_one_sub_sq, neg_inj] at hc
    have hc' := Nat.cast_injective hc
    have hK := all_flips v I0 (by rw [← hc']; exact ha)
    obtain ⟨P0, hP0⟩ := exists_central v hv I0
    obtain ⟨T, hT, hnot⟩ := exists_nonreal v I0 hdep
    exact hnot (walk v I0 hK P0 hP0 _ T hT rfl)
  · push_neg at hall
    obtain ⟨ζ, hdet, hζ⟩ := hall
    obtain ⟨y, hy, hMy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    refine ⟨ζ, hζ, fun T => if h : centralReal v I0 T then y ⟨T, h⟩ else 0, ?_, ?_, ?_⟩
    · obtain ⟨P, hP⟩ := Function.ne_iff.mp hy
      refine ⟨P.val, P.2, ?_⟩
      dsimp only
      split_ifs with h
      · exact hP
      · exact absurd P.2 h
    · intro T hT; simp [hT]
    · intro T hT
      have this : ∑ Q : CC v I0, ζ ^ (symmDiff T Q.val).card * y Q = 0 := congrFun hMy ⟨T, hT⟩
      refine Eq.trans ?_ this
      symm
      rw [show (∑ Q : CC v I0, ζ ^ (symmDiff T Q.val).card * y Q) =
          ∑ T' ∈ Finset.univ.map (Function.Embedding.subtype (centralReal v I0)),
            ζ ^ (symmDiff T T').card * (if h : centralReal v I0 T' then y ⟨T', h⟩ else 0) from by
        rw [Finset.sum_map]
        apply Finset.sum_congr rfl
        intro Q _
        show _ = ζ ^ (symmDiff T Q.val).card * (if h : centralReal v I0 Q.val then y ⟨Q.val, h⟩ else 0)
        split_ifs with h
        · rfl
        · exact absurd Q.2 h]
      apply Finset.sum_subset
      · intro T' hT'
        simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.subtype_apply] at hT'
        obtain ⟨Q, rfl⟩ := hT'
        exact Finset.mem_powerset.mpr Q.2.1
      · intro T' _ hnot
        have : ¬ centralReal v I0 T' := by
          intro h; apply hnot
          simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.subtype_apply]
          exact ⟨⟨T', h⟩, rfl⟩
        simp [this]

lemma nec_core {d m : ℕ} (v : Fin m → Point d) (c : Fin m → ℝ) (hv : ∀ i, v i ≠ 0)
    (hns : ¬ semigeneral v c) :
    ∃ ζ : ℂ, ζ ^ 2 ≠ 1 ∧ ∃ y : Chamber v c → ℂ, y ≠ 0 ∧
      (varchenko v c).map (Polynomial.eval₂RingHom (Int.castRingHom ℂ) ζ) *ᵥ y = 0 := by
  classical
  unfold semigeneral at hns
  push_neg at hns
  obtain ⟨I, ⟨x0, hx0⟩, hdep⟩ := hns
  set I0 := Finset.univ.filter (fun i => v i ⬝ᵥ x0 = c i) with hI0
  have hII0 : I ⊆ I0 := fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0 i hi⟩
  have hdep0 : ¬ LinearIndependent ℝ (fun i : I0 => v i.val) := by
    intro h
    apply hdep
    have := h.comp (fun i : I => (⟨i.val, hII0 i.2⟩ : I0)) (fun a b hab => by
      apply Subtype.ext; simpa using congrArg Subtype.val hab)
    exact this
  obtain ⟨ζ, hζ, z, hz0, hzs, hk⟩ := central_core v hv I0 hdep0
  exact ⟨ζ, hζ, nec_local v c x0 ζ z hz0 hzs hk⟩

theorem final_result : ∀ (d m : ℕ), 0 < d → ∀ (v : Fin m → Point d) (c : Fin m → ℝ),
    (∀ i, v i ≠ 0) →
    ((∃ W : Matrix (Chamber v c) (Chamber v c) (Polynomial ℤ),
      W * varchenko v c = ((1-X^2 : Polynomial ℤ)^d) • (1 : Matrix _ _ _)) ↔
      semigeneral v c) := by
  intro d m _ v c hv
  constructor
  · rintro ⟨W, hW⟩
    by_contra hns
    obtain ⟨ζ, hζ, y, hy, hk⟩ := nec_core v c hv hns
    exact nec_of_kernel W hW ζ hζ y hy hk
  · exact suff v c

end OMA.S_mo_378052

theorem OMA.solution : type_of% @OMA.S_mo_378052.main := OMA.S_mo_378052.final_result
