import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Localizing iterated Lefschetz caps on arbitrary linear sections

Credit: @William7743
Statement by @Hennyrick. Uses R1 by @AnilAlapati and the linear
section construction from the parent by @jimmyvosika.
The cap and prism calculations below adapt my earlier work on pencils.
They are proved here with only the indicated imports.

This is a conditional reduction. H1 asks only about an inverse in
ordinary rational homology preserving Hodge type. H2 is the small
chains theorem for two open sets. H3 asks that a closed cochain
vanishing on chains in a projective subset test trivially on cycles
sufficiently near it. It follows classically from a compatible
triangulation of the pair and a regular neighborhood. There is no
smoothness, transversality or proper intersection assumption on any
linear section.

For H1 use a cocycle for the hyperplane class. See the parent for the
period comparison and Voisin, Hodge structures and the topology of
algebraic varieties, section 2. For H2 see Hatcher, Algebraic Topology,
Proposition 2.21, or the registered subdivision in the merged proof of
R2.H2. For compatible triangulations see Ohmoto and Shiota,
arXiv:1505.03970, section 2. None of H1, H2 or H3 is assumed as an axiom.
-/

open OMA.S_wp_hodge_conjecture
open OMA.R_wp_hodge_conjecture_R1
open OMA.R_wp_hodge_conjecture_R1_H3_R1 (projAlg_linSection)
open Set
open scoped BigOperators

noncomputable section
namespace OMA.R_wp_hodge_conjecture_R1_H3_R1_H1_R1

variable {E G : Type} [TopologicalSpace E] [TopologicalSpace G] {p t j k n d m : ℕ}

/-- Hard Lefschetz on Hodge homology without support conditions.
The intermediate cycles record ordinary successive caps up to boundaries.
No geometric support or linear forms are given or requested. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    ∀ (k m : ℕ), 2*k+m=d → 0 < m →
    ∀ c : Chain (2*k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
    (∀ ω, OffDiagonalTest X d k ω → period ω c = 0) →
    ∃ (α : Chain 2 (HSpace n) →ₗ[ℚ] ℚ) (w : (i : ℕ) → Chain (2*(k+i)) (HSpace n)),
      (∀ b, ChainIn {x | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x} b →
        α (boundary 2 b) = 0) ∧
      w 0 = c ∧ (∀ i ≤ m, ChainIn X (w i) ∧ IsCycle (w i)) ∧
      IsSmoothChain (w m) ∧
      (∀ ω, OffDiagonalTest X d (k+m) ω → period ω (w m) = 0) ∧
      ∀ i < m, let t := 2*(k+i)
        let f : C(BarySimplex 2,BarySimplex (t+2)) :=
          ⟨_root_.stdSimplex.map (fun a : Fin 3 => (⟨a.val, by omega⟩ : Fin (t+3))),
            _root_.stdSimplex.continuous_map _⟩
        let g : C(BarySimplex t,BarySimplex (t+2)) :=
          ⟨_root_.stdSimplex.map (fun a : Fin (t+1) => (⟨2+a.val, by omega⟩ : Fin (t+3))),
            _root_.stdSimplex.continuous_map _⟩
        ∃ b, ChainIn X b ∧ boundary t b = w i -
          Finsupp.linearCombination ℚ (fun s : Simplex (t+2) (HSpace n) =>
            α (Finsupp.single (s.comp f) 1) • Finsupp.single (s.comp g) (1 : ℚ)) (w (i+1))

/-- Ordinary small chains. The filling never leaves the given set. -/
def H2 : Prop :=
  ∀ (E : Type) [TopologicalSpace E] (Y U V : Set E), IsOpen U → IsOpen V → Y ⊆ U ∪ V →
    ∀ (j : ℕ) (a : Chain j E), ChainIn Y a → IsCycle a →
    ∃ u : Chain j E, ChainIn Y u ∧ IsCycle u ∧
      (∀ s, u s ≠ 0 → (∀ x, s x ∈ U) ∨ (∀ x, s x ∈ V)) ∧
      ∃ b, ChainIn Y b ∧ boundary j b = a-u

/-- Ordinary topology of compact projective pairs. The cochain is zero
on every chain in T. In a neighborhood we only ask about cycles. -/
def H3 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    ∀ T : Set (HSpace n), T ⊆ X → ProjAlg n T →
    ∀ (j : ℕ) (L : Chain j (HSpace n) →ₗ[ℚ] ℚ),
      (∀ b, ChainIn X b → L (boundary j b) = 0) →
      (∀ a, ChainIn T a → L a = 0) →
      ∃ V, IsOpen V ∧ T ⊆ V ∧ ∀ u, ChainIn (X ∩ V) u → IsCycle u → L u = 0

theorem atom_decomp (c : Chain j E) :
    ∑ σ ∈ c.support, c σ • (Finsupp.single σ (1 : ℚ)) = c := by
  simpa only [Finsupp.smul_single, smul_eq_mul, mul_one] using
    (show ∑ σ ∈ c.support, Finsupp.single σ (c σ) = c from Finsupp.sum_single c)

theorem on_eq {V : Type*} [AddCommGroup V] [Module ℚ V]
    (L M : Chain j E →ₗ[ℚ] V) (c : Chain j E)
    (h : ∀ σ, c σ ≠ 0 → L (Finsupp.single σ 1) = M (Finsupp.single σ 1)) : L c = M c := by
  rw [← atom_decomp c,map_sum,map_sum]
  exact Finset.sum_congr rfl fun σ hs ↦ by
    rw [map_smul,map_smul,h σ (Finsupp.mem_support_iff.mp hs)]

theorem map_ext {V : Type*} [AddCommGroup V] [Module ℚ V]
    {L M : Chain j E →ₗ[ℚ] V} (h : ∀ σ, L (Finsupp.single σ 1) = M (Finsupp.single σ 1)) : L = M :=
  LinearMap.ext fun c ↦ on_eq _ _ c fun σ _ ↦ h σ

theorem boundary_atom (σ : Simplex (j+1) E) :
    boundary j (Finsupp.single σ 1) = ∑ i : Fin (j+2), ((-1:ℚ)^i.val) • (Finsupp.single (simplexFace σ i) (1 : ℚ)) := by
  simp only [boundary,Finsupp.linearCombination_single,one_smul,
    Finsupp.smul_single, smul_eq_mul, mul_one]

theorem face_pair (σ : Simplex (j+2) E) (i : Fin (j+3)) (k : Fin (j+2)) :
    simplexFace (simplexFace σ (i.succAbove k)) (k.predAbove i) =
    simplexFace (simplexFace σ i) k := by
  apply ContinuousMap.ext
  intro x
  change σ (_root_.stdSimplex.map _ (_root_.stdSimplex.map _ x)) =
    σ (_root_.stdSimplex.map _ (_root_.stdSimplex.map _ x))
  rw [_root_.stdSimplex.map_comp_apply,_root_.stdSimplex.map_comp_apply]
  congr 2
  exact funext (Fin.succAbove_succAbove_succAbove_predAbove i k)

theorem sign_pair (i : Fin (j+3)) (k : Fin (j+2)) :
    (-1:ℚ) ^ (i.succAbove k).val * (-1:ℚ) ^ (k.predAbove i).val =
      - ((-1:ℚ) ^ i.val * (-1:ℚ) ^ k.val) := by
  rw [← pow_add, ← pow_add]
  rcases lt_or_ge k.castSucc i with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.predAbove_of_castSucc_lt _ _ h]
    have he : k.castSucc.val + (i.pred (by intro e; rw [e] at h; exact (Fin.not_lt_zero _) h)).val + 1 = i.val + k.val := by
      simp only [Fin.val_castSucc,Fin.val_pred]; omega
    rw [← he,pow_succ]; ring
  · rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.predAbove_of_le_castSucc _ _ h]
    have he : k.succ.val + (i.castPred (by intro e; rw [e] at h; exact (not_lt.mpr h) (Fin.castSucc_lt_last k))).val = i.val + k.val + 1 := by
      simp only [Fin.val_succ,Fin.coe_castPred]; omega
    rw [he,pow_succ]; ring

theorem boundary_boundary (c : Chain (j+2) E) :
    boundary j (boundary (j+1) c) = 0 := by
  suffices h : (boundary (E:=E) j).comp (boundary (j+1)) = 0 from
    DFunLike.congr_fun h c
  apply map_ext
  intro σ
  simp only [LinearMap.comp_apply, boundary_atom, map_sum, map_smul, Finset.smul_sum,
    smul_smul, LinearMap.zero_apply]
  let f := fun p : Fin (j+3) × Fin (j+2) =>
    ((-1:ℚ)^p.1.val * (-1:ℚ)^p.2.val) • (Finsupp.single (simplexFace (simplexFace σ p.1) p.2) (1 : ℚ))
  suffices h : ∑ p, f p = 0 by rw [Fintype.sum_prod_type] at h; exact h
  apply Finset.sum_involution (fun p _ => (p.1.succAbove p.2, p.2.predAbove p.1))
  · rintro ⟨i,k⟩ _
    simp only [f,face_pair,sign_pair,neg_smul, add_neg_cancel]
  · rintro ⟨i,k⟩ _ _ he
    exact Fin.succAbove_ne i k (congrArg Prod.fst he)
  · rintro ⟨i,k⟩ _
    simp only [Fin.succAbove_succAbove_predAbove, Fin.predAbove_predAbove_succAbove]
  · intro p _; exact Finset.mem_univ _


lemma split_faces {M : Type} [AddCommMonoid M] (d : t + p = j)
    (f : Fin (j+2) → M) :
    ∑ i, f i =
      (∑ i : Fin (p+1), f ⟨i.val, by omega⟩) +
      (∑ i : Fin (t+1), f ⟨p+i.val+1, by omega⟩) := by
  let e : Fin (p+1) ⊕ Fin (t+1) → Fin (j+2) :=
    Sum.elim (fun i => ⟨i.val, by omega⟩) (fun i => ⟨p+i.val+1, by omega⟩)
  have he : Function.Bijective e := by
    constructor
    · rintro (i|i) (a|a) h <;>
        simp only [e, Sum.elim_inl, Sum.elim_inr, Fin.mk.injEq] at h <;>
        (try simp only [Sum.inl.injEq,Sum.inr.injEq,Fin.ext_iff]) <;> omega
    · intro i
      by_cases h : i.val ≤ p
      · exact ⟨.inl ⟨i.val, by omega⟩, rfl⟩
      · refine ⟨.inr ⟨i.val-p-1, by omega⟩, Fin.ext ?_⟩
        simp only [e,Sum.elim_inr]
        omega
  rw [← Equiv.sum_comp (Equiv.ofBijective e he) f, Fintype.sum_sum_type]
  rfl

section Cap

variable {fr : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex p V}
  {bk : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex t V}
  {C₀ : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → (Chain p V →ₗ[ℚ] ℚ) → Chain j V →ₗ[ℚ] Chain t V}

/-- The two blocks of faces and the common face at the cut. -/
lemma cut_faces
    (hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (d : t+p=j) (s : Simplex (j+1) E) :
    (∀ i : Fin (p+1),
      fr p t d (simplexFace s ⟨i.val, by omega⟩) =
        simplexFace (fr (p+1) t (by omega) s) i.castSucc ∧
      bk p t d (simplexFace s ⟨i.val, by omega⟩) = bk (p+1) t (by omega) s) ∧
    (∀ i : Fin (t+1),
      fr p t d (simplexFace s ⟨p+i.val+1, by omega⟩) = fr p (t+1) (by omega) s ∧
      bk p t d (simplexFace s ⟨p+i.val+1, by omega⟩) =
        simplexFace (bk p (t+1) (by omega) s) i.succ) ∧
    simplexFace (fr (p+1) t (by omega) s) (Fin.last (p+1)) = fr p (t+1) (by omega) s ∧
    simplexFace (bk p (t+1) (by omega) s) 0 = bk (p+1) t (by omega) s := by
  refine ⟨fun i => ⟨?_,?_⟩,fun i => ⟨?_,?_⟩,?_,?_⟩
  all_goals
    apply ContinuousMap.ext
    intro x
    simp only [hf,hb,simplexFace,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
      _root_.stdSimplex.map_comp_apply]
    congr 2
    funext a
    apply Fin.ext
    simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc,
      Fin.val_succ, Fin.val_last, Fin.val_zero, apply_ite Fin.val] <;>
    split_ifs <;> omega

/-- Alexander–Whitney on the exact singular chains of the statement. -/
lemma cap_boundary
    (hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ))
    (d : t+p=j) (α : Chain p E →ₗ[ℚ] ℚ) (c : Chain (j+1) E) :
    C₀ p t d α (boundary j c) =
      C₀ (p+1) t (by omega) (α.comp (boundary p)) c +
        (-1:ℚ)^p • boundary t (C₀ p (t+1) (by omega) α c) := by
  suffices he : (C₀ p t d α).comp (boundary j) =
      C₀ (p+1) t (by omega) (α.comp (boundary p)) +
        (-1:ℚ)^p • (boundary t).comp (C₀ p (t+1) (by omega) α) from
    DFunLike.congr_fun he c
  apply map_ext
  intro s
  obtain ⟨hl,hr,hf',hb'⟩ := cut_faces hf hb d s
  simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,boundary_atom,
    map_sum,map_smul,hc,Finset.sum_smul,Finset.smul_sum]
  rw [split_faces d,Fin.sum_univ_castSucc (n := p+1), Fin.sum_univ_succ (n := t+1)]
  simp only [hf',hb',Fin.val_last,Fin.val_zero,Fin.val_castSucc,Fin.val_succ,
    pow_zero,one_smul,pow_succ, mul_neg_one, neg_smul, smul_eq_mul,← smul_smul]
  rw [add_assoc,neg_add_cancel_left]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by rw [(hl i).1,(hl i).2]
  · apply Finset.sum_congr rfl
    intro i _
    rw [(hr i).1,(hr i).2, pow_add, mul_smul,smul_neg,smul_neg]
    congr 2
    exact smul_comm _ _ _

lemma single_in {A : Set E} (s : Simplex j E) (h : ∀ x, s x ∈ A) :
    ChainIn A (Finsupp.single s 1) := by
  intro r hr
  by_cases he : r = s
  · exact he.symm ▸ h
  · simp [Ne.symm he] at hr

lemma linear_in {A : Set G} (L : Chain j E →ₗ[ℚ] Chain t G) (c : Chain j E)
    (h : ∀ s, c s ≠ 0 → ChainIn A (L (Finsupp.single s 1))) :
    ChainIn A (L c) := by
  rw [← atom_decomp c,map_sum]
  intro r hr x
  by_contra hx
  apply hr
  rw [Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro s hs
  rw [map_smul,Finsupp.smul_apply]
  have he : (L (Finsupp.single s 1)) r = 0 := by
    by_contra hn
    exact hx (h s (Finsupp.mem_support_iff.mp hs) r hn x)
  rw [he,smul_zero]

lemma cap_in
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ))
    (d : t+p=j) (α : Chain p E →ₗ[ℚ] ℚ)
    {A : Set E} {c : Chain j E} (hs : ChainIn A c) :
    ChainIn A (C₀ p t d α c) := by
  apply linear_in
  intro s h r hr
  rw [hc,Finsupp.smul_apply] at hr
  apply single_in (bk p t d s) _ r (right_ne_zero_of_smul hr)
  rw [hb]
  exact fun x => hs s h _


lemma cap_zero
    (hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ))
    (d : t+p=j) (α : Chain p E →ₗ[ℚ] ℚ)
    {A : Set E} {c : Chain j E} (hs : ChainIn A c)
    (hα : ∀ b, ChainIn A b → α b = 0) :
    C₀ p t d α c = 0 := by
  rw [← atom_decomp c,map_sum]
  apply Finset.sum_eq_zero
  intro s h
  rw [map_smul,hc,hα _ (single_in _ ?_),zero_smul,smul_zero]
  rw [hf]
  exact fun x => hs s (Finsupp.mem_support_iff.mp h) _

lemma cap_cycle
    (hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ))
    (α : Chain 2 E →ₗ[ℚ] ℚ) {A : Set E}
    (hα : ∀ b, ChainIn A b → α (boundary 2 b) = 0)
    {c : Chain (t+2) E} (hs : ChainIn A c) (z : IsCycle c) :
    IsCycle (C₀ 2 t rfl α c) := by
  cases t with
  | zero => trivial
  | succ t =>
    change boundary t _ = 0
    have e := cap_boundary hf hb hc (show t+2=t+2 from rfl) α c
    change boundary (t+2) c = 0 at z
    rw [z,map_zero,cap_zero hf hc _ _ hs hα, zero_add] at e
    simpa using e.symm

lemma cap_coboundary
    (hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ))
    (β : Chain 1 E →ₗ[ℚ] ℚ) {c : Chain (t+2) E} (z : IsCycle c) :
    boundary t (C₀ 1 (t+1) rfl β c) =
      C₀ 2 t rfl (β.comp (boundary 1)) c := by
  have e := cap_boundary hf hb hc (show t+1=t+1 from rfl) β c
  change boundary (t+1) c = 0 at z
  rw [z,map_zero,pow_one,neg_one_smul,← sub_eq_add_neg] at e
  exact (sub_eq_zero.mp e.symm).symm

/-- Cancellation of the twelve oriented facets in the triangular prism. -/
lemma prism_facets (v : (Fin 3 → Fin 3) → (Fin 3 → Fin 2) → ℚ)
    (h : ∀ (f : Fin 4 → Fin 3) (u : Fin 4 → Fin 2),
      ∑ i : Fin 4, (-1:ℚ)^i.val * v (f ∘ i.succAbove) (u ∘ i.succAbove) = 0) :
    v id (fun _ => 1) - v id (fun _ => 0) =
      ∑ i : Fin 3, (-1:ℚ)^i.val *
        (v (i.succAbove ∘ ![0,0,1]) ![0,1,1] - v (i.succAbove ∘ ![0,1,1]) ![0,0,1]) := by
  have h0 := h ![0,0,1,2] ![0,1,1,1]
  have h1 := h ![0,1,1,2] ![0,0,1,1]
  have h2 := h ![0,1,2,2] ![0,0,0,1]
  rw [Fin.sum_univ_three]
  simp only [Fin.sum_univ_four] at h0 h1 h2
  let w (a b c : Fin 3) (x y z : Fin 2) := v ![a,b,c] ![x,y,z]
  have expand (f : Fin 3 → Fin 3) (u : Fin 3 → Fin 2) :
      v f u = w (f 0) (f 1) (f 2) (u 0) (u 1) (u 2) := by
    unfold w
    congr 1 <;> funext i <;> fin_cases i <;> rfl
  simp only [expand] at h0 h1 h2 ⊢
  norm_num at h0 h1 h2 ⊢
  linarith!

/-- Pullbacks of a 2-cocycle by maps homotopic just on D differ there by a
coboundary. No continuity of the homotopy over the exceptional set is assumed. -/
lemma local_prism {D : Set E} {P : Set G} (F J : C(E,G))
    (K : C((↥D) × ℝ, G)) (hk : ∀ x t, K (x,t) ∈ P)
    (h0 : ∀ x, K (x,0) = F x.val) (h1 : ∀ x, K (x,1) = J x.val)
    (α : Chain 2 G →ₗ[ℚ] ℚ) (hα : ∀ b, ChainIn P b → α (boundary 2 b) = 0) :
    ∃ β : Chain 1 E →ₗ[ℚ] ℚ, ∀ s : Simplex 2 E, (∀ x, s x ∈ D) →
      α (Finsupp.single (J.comp s) 1) - α (Finsupp.single (F.comp s) 1) =
        β (boundary 1 (Finsupp.single s 1)) := by
  classical
  let T : ∀ {r k : ℕ} (s : Simplex r E), (∀ x, s x ∈ D) →
      (Fin (k+1) → Fin (r+1)) → (Fin (k+1) → Fin 2) → Simplex k G :=
    fun {r k} s hs f u =>
      ⟨fun y => K (⟨s (_root_.stdSimplex.map f y), hs _⟩, (_root_.stdSimplex.map u y).val 1),
        K.continuous.comp (((s.continuous.comp (_root_.stdSimplex.continuous_map f)).subtype_mk _).prodMk
          ((continuous_apply 1).comp (continuous_subtype_val.comp (_root_.stdSimplex.continuous_map u))))⟩
  let val := fun (s : Simplex 1 E) => if hs : ∀ x, s x ∈ D then
      α (Finsupp.single (T s hs ![0,0,1] ![0,1,1]) 1) -
        α (Finsupp.single (T s hs ![0,1,1] ![0,0,1]) 1)
    else 0
  refine ⟨Finsupp.linearCombination ℚ val, ?_⟩
  intro s hs
  let v := fun (f : Fin 3 → Fin 3) (u : Fin 3 → Fin 2) =>
    α (Finsupp.single (T s hs f u) 1)
  have h : ∀ (f : Fin 4 → Fin 3) (u : Fin 4 → Fin 2),
      ∑ i : Fin 4, (-1:ℚ)^i.val * v (f ∘ i.succAbove) (u ∘ i.succAbove) = 0 := by
    intro f u
    have e := hα _ (single_in (T s hs f u) (fun x => hk _ _))
    rw [boundary_atom,map_sum] at e
    rw [← e]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,smul_eq_mul]
    have hface : simplexFace (T s hs f u) i =
        T s hs (f ∘ i.succAbove) (u ∘ i.succAbove) := by
      apply ContinuousMap.ext
      intro x
      simp only [T,simplexFace,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
        _root_.stdSimplex.map_comp_apply]
    rw [hface]
  have top : T s hs id (fun _ => 1) = J.comp s := by
    apply ContinuousMap.ext
    intro x
    have e : (_root_.stdSimplex.map (fun _ : Fin 3 => (1 : Fin 2)) x).val 1 = 1 := by
      simp [_root_.stdSimplex.map,FunOnFinite.linearMap_apply_apply,_root_.stdSimplex.sum_eq_one]
    simp only [T,ContinuousMap.coe_mk,ContinuousMap.comp_apply,_root_.stdSimplex.map_id_apply,e,h1]
  have bot : T s hs id (fun _ => 0) = F.comp s := by
    apply ContinuousMap.ext
    intro x
    have e : (_root_.stdSimplex.map (fun _ : Fin 3 => (0 : Fin 2)) x).val 1 = 0 := by
      simp [_root_.stdSimplex.map,FunOnFinite.linearMap_apply_apply]
    simp only [T,ContinuousMap.coe_mk,ContinuousMap.comp_apply,_root_.stdSimplex.map_id_apply,e,h0]
  rw [← top,← bot,boundary_atom,map_sum]
  refine (prism_facets v h).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  have hi : ∀ x, simplexFace s i x ∈ D := fun x => hs _
  have ef (f : Fin 3 → Fin 2) (u : Fin 3 → Fin 2) :
      T (simplexFace s i) hi f u = T s hs (i.succAbove ∘ f) u := by
    apply ContinuousMap.ext
    intro x
    simp only [T,simplexFace,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
      _root_.stdSimplex.map_comp_apply]
  rw [map_smul,Finsupp.linearCombination_single,one_smul,smul_eq_mul]
  simp only [val,dif_pos hi,ef,v]

theorem projPt_smul (z : Fin (n+1) → ℂ) {c : ℂ} (hc : c ≠ 0) :
    projPt (fun i ↦ c * z i) = projPt z := by
  by_cases hz : z = 0
  · subst z
    exact congrArg projPt (funext fun i => mul_zero c)
  have hn : (fun i => c * z i) ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
    exact fun eq => mul_ne_zero hc hi (congrFun eq i)
  exact (projPt_eq_iff hn hz).mpr ⟨c,hc,fun _ => rfl⟩


lemma projector_continuous {z : Fin (n+1) → ℂ} (hz : z ≠ 0) :
    ContinuousAt projPt z := by
  apply continuousAt_pi.mpr
  intro ij
  exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
    (continuous_finsetSum _ (fun i _ => (continuous_apply i).mul (continuous_apply i).star)).continuousAt
    (sum_mul_star_ne_zero hz)

/-- A linear projection is homotopic to inclusion off its center. Work in
the projector model. A nonzero column provides a local continuous lift. -/
lemma projection_path {D : Set E} (F J : C(E,HSpace n))
    (R : (Fin (n+1) → ℂ) →ₗ[ℂ] (Fin (n+1) → ℂ)) (hR : ∀ z, R (R z) = R z)
    (h : ∀ x ∈ D, ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = F x ∧
      R z ≠ 0 ∧ projPt (R z) = J x) :
    ∃ K : C((↥D) × ℝ, HSpace n), (∀ x a, K (x,a) ∈
      {x : HSpace n | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x}) ∧
      (∀ x, K (x,0) = F x.val) ∧ ∀ x, K (x,1) = J x.val := by
  classical
  choose z hz hf hn hj using fun x : D => h x.val x.property
  let L := fun (t : ℝ) (w : Fin (n+1) → ℂ) => (1-(t:ℂ)) • w + (t:ℂ) • R w
  have Lne (x : D) (t : ℝ) : L t (z x) ≠ 0 := by
    intro he
    have he' := congrArg R he
    simp only [L,map_add,map_smul,hR,map_zero,← add_smul,sub_add_cancel,one_smul] at he'
    exact hn x he'
  let H := fun y : (↥D) × ℝ => projPt (L y.2 (z y.1))
  have hH : Continuous H := by
    apply continuous_iff_continuousAt.mpr
    intro y
    obtain ⟨i,hi⟩ : ∃ i, z y.1 i ≠ 0 := by
      by_contra! he
      exact hz y.1 (funext he)
    let col := fun w : (↥D) × ℝ => fun j => F w.1.val (j,i)
    have hc : Continuous col := continuous_pi fun j =>
      (continuous_apply (j,i)).comp (F.continuous.comp (continuous_subtype_val.comp continuous_fst))
    let a := fun x : D => star (z x i) / (∑ j, z x j * star (z x j))
    have eq (w : (↥D) × ℝ) : col w = a w.1 • z w.1 := by
      funext j
      simp only [col,← hf,projPt,a,Pi.smul_apply,smul_eq_mul]
      ring
    have nc : col y ≠ 0 := by
      rw [eq]
      exact smul_ne_zero (div_ne_zero (star_ne_zero.mpr hi) (sum_mul_star_ne_zero (hz _))) (hz _)
    have fit (w : (↥D) × ℝ) (hw : col w ≠ 0) :
        L w.2 (col w) = a w.1 • L w.2 (z w.1) ∧ a w.1 ≠ 0 := by
      rw [eq] at hw ⊢
      refine ⟨?_,left_ne_zero_of_smul hw⟩
      simp only [L,map_smul,smul_add]
      rw [smul_comm (1-(w.2:ℂ)) (a w.1),smul_comm (w.2:ℂ) (a w.1)]
    have nl : L y.2 (col y) ≠ 0 := by
      rw [(fit y nc).1]
      exact smul_ne_zero (fit y nc).2 (Lne _ _)
    have cl : Continuous (fun w : (↥D) × ℝ => L w.2 (col w)) := by
      have ct : Continuous (fun w : (↥D) × ℝ => (w.2:ℂ)) :=
        Complex.continuous_ofReal.comp continuous_snd
      exact ((continuous_const.sub ct).smul hc).add (ct.smul (R.continuous_of_finiteDimensional.comp hc))
    apply ((projector_continuous nl).comp (f := fun w : (↥D) × ℝ => L w.2 (col w)) cl.continuousAt).congr_of_eventuallyEq
    filter_upwards [hc.continuousAt.eventually_ne nc] with w hw
    exact (congrArg projPt (fit w hw).1 |>.trans (projPt_smul _ (fit w hw).2)).symm
  refine ⟨⟨H,hH⟩,fun x t => ⟨_,Lne x t,rfl⟩,?_,?_⟩
  · intro x
    simpa [H,L] using hf x
  · intro x
    simpa [H,L] using hj x

lemma ambient_projective {X : Set (HSpace n)} (hX : ProjAlg n X) :
    X ⊆ {x : HSpace n | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x} := by
  obtain ⟨_,_,h⟩ := hX
  intro x hx
  obtain ⟨z,hz,he,_⟩ := (h x).mp hx
  exact ⟨z,hz,he⟩

/-- The pullback to a point may be nonzero as a cochain on unnormalized
singular chains. The constant 1-cochain corrects that term. -/
lemma constant_primitive (x : E) (α : Chain 2 E →ₗ[ℚ] ℚ) :
    ∃ K : Chain 1 E →ₗ[ℚ] ℚ, ∀ s : Simplex 2 E,
      K (boundary 1 (Finsupp.single s 1)) =
        α (Finsupp.single ((ContinuousMap.const E x).comp s) 1) := by
  let a := α (Finsupp.single (ContinuousMap.const (BarySimplex 2) x) 1)
  let K := Finsupp.linearCombination ℚ (fun _ : Simplex 1 E => a)
  refine ⟨K,fun s => ?_⟩
  change K (boundary 1 (Finsupp.single s 1)) = a
  rw [boundary_atom,map_sum]
  simp [K,Fin.sum_univ_succ,Finsupp.linearCombination_single]

lemma open_affine (l : Fin (n+1) → ℂ) :
    IsOpen {x : HSpace n | ∃ i, ∑ j, l j * x (j,i) ≠ 0} := by
  simp only [Set.ofPred_exists]
  exact isOpen_iUnion fun i => isOpen_ne_fun
    (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply (j,i)))
    continuous_const

lemma affine_coord (l z : Fin (n+1) → ℂ) (i : Fin (n+1)) :
    (∑ j, l j * projPt z (j,i)) =
      ((∑ j, l j * z j) * star (z i)) / (∑ j, z j * star (z j)) := by
  simp only [projPt,Finset.sum_mul,Finset.sum_div,mul_div_assoc',mul_assoc]

lemma affine_iff (l z : Fin (n+1) → ℂ) (hz : z ≠ 0) :
    (∃ i, ∑ j, l j * projPt z (j,i) ≠ 0) ↔ (∑ j, l j * z j) ≠ 0 := by
  constructor
  · rintro ⟨i,hi⟩ h
    exact hi (by rw [affine_coord,h,zero_mul,zero_div])
  · intro h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
    refine ⟨i,?_⟩
    rw [affine_coord]
    exact div_ne_zero (mul_ne_zero h (star_ne_zero.mpr hi)) (sum_mul_star_ne_zero hz)

/-- Contract the affine complement in projective space itself. A linear
form identically zero is permitted and gives an empty complement. -/
lemma chart_primitive (l : Fin (n+1) → ℂ) (α : Chain 2 (HSpace n) →ₗ[ℚ] ℚ)
    (hα : ∀ b, ChainIn {x | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x} b →
      α (boundary 2 b) = 0) :
    ∃ β : Chain 1 (HSpace n) →ₗ[ℚ] ℚ, ∀ s : Simplex 2 (HSpace n),
      (∀ x, ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = s x ∧ (∑ j, l j * z j) ≠ 0) →
      α (Finsupp.single s 1) = β (boundary 1 (Finsupp.single s 1)) := by
  let D := {x | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x ∧ (∑ j, l j * z j) ≠ 0}
  rcases D.eq_empty_or_nonempty with he | ⟨_,u,_,_,hu⟩
  · refine ⟨0,fun s hs => ?_⟩
    have ht : s (_root_.stdSimplex.vertex 0) ∈ D := hs _
    rw [he] at ht
    exact ht.elim
  let A : (Fin (n+1) → ℂ) →ₗ[ℂ] ℂ := ∑ j, l j • LinearMap.proj j
  have eA (z) : A z = ∑ j, l j * z j := by
    simp [A,LinearMap.sum_apply]
  have au : A u ≠ 0 := by rwa [eA]
  have un : u ≠ 0 := fun h => au (by rw [h,map_zero])
  let R : (Fin (n+1) → ℂ) →ₗ[ℂ] (Fin (n+1) → ℂ) := ((A u)⁻¹ • A).smulRight u
  have eR (z) : R z = ((A u)⁻¹ * A z) • u := rfl
  have rr (z) : R (R z) = R z := by
    rw [eR (R z),eR z,map_smul,smul_eq_mul]
    congr 1
    field_simp
  let F := ContinuousMap.id (HSpace n)
  let J := ContinuousMap.const (HSpace n) (projPt u)
  obtain ⟨H,hH,h0,h1⟩ := projection_path (D := D) F J R rr (by
    rintro _ ⟨z,hz,rfl,hl⟩
    have hn : (A u)⁻¹ * A z ≠ 0 := mul_ne_zero (inv_ne_zero au) (by rwa [eA])
    refine ⟨z,hz,rfl,?_,?_⟩
    · rw [eR]
      exact smul_ne_zero hn un
    · rw [eR]
      exact projPt_smul _ hn)
  obtain ⟨β,hβ⟩ := local_prism F J H hH h0 h1 α hα
  obtain ⟨K,hK⟩ := constant_primitive (projPt u) α
  refine ⟨K-β,fun s hs => ?_⟩
  rw [LinearMap.sub_apply,hK,hβ s hs |>.symm]
  exact (sub_sub_cancel _ _).symm

-- Elementary chain facts from @matthewalbert-tech's R2.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/reductions/wp-hodge-conjecture.R2.lean#L67-L97 (via LTS Wiki)
theorem chainIn_add {j : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E} {b e : Chain j E}
    (hb : ChainIn X b) (he : ChainIn X e) : ChainIn X (b + e) := by
  intro s hs t
  by_cases h : b s = 0
  · have h' : e s ≠ 0 := by
      intro h'
      apply hs
      rw [Finsupp.add_apply, h, h', add_zero]
    exact he s h' t
  · exact hb s h t

theorem chainIn_mono {j : ℕ} {E : Type*} [TopologicalSpace E] {X Z : Set E} {b : Chain j E}
    (h : X ⊆ Z) (hb : ChainIn X b) : ChainIn Z b := fun s hs t => h (hb s hs t)

section Basic
variable {E : Type*} [TopologicalSpace E]

theorem chainIn_zero' {k : ℕ} (X : Set E) : ChainIn X (0 : Chain k E) := by
  intro s hs
  exact absurd rfl hs

end Basic

lemma scale_in {n r : ℕ} {X : Set (HSpace n)} {a : Chain r (HSpace n)}
    (q : ℚ) (ha : ChainIn X a) : ChainIn X (q • a) := by
  intro s hs
  apply ha
  intro h
  exact hs (by rw [Finsupp.smul_apply, h, smul_zero])

lemma sub_cycles {a b : Chain j E} (ha : IsCycle a) (hb : IsCycle b) :
    IsCycle (a-b) := by
  cases j with
  | zero => trivial
  | succ j =>
    change boundary j a = 0 at ha
    change boundary j b = 0 at hb
    change boundary j _ = 0
    rw [map_sub,ha,hb,sub_zero]

lemma boundary_cycle (c : Chain (j+1) E) : IsCycle (boundary j c) := by
  cases j with
  | zero => trivial
  | succ j => exact boundary_boundary c


/-- Any class carried arbitrarily close to T is carried on T. We separate
using the sum of all chains in T and the boundaries in X. The representative
thus obtained is automatically a cycle. -/
lemma from_neighborhoods (tame : H3) {X T : Set (HSpace n)}
    (hX : SmoothProj n d X) (sub : T ⊆ X) (alg : ProjAlg n T)
    {c : Chain j (HSpace n)} (zc : IsCycle c)
    (near : ∀ V, IsOpen V → T ⊆ V →
      ∃ a : Chain j (HSpace n), ChainIn (X ∩ V) a ∧ IsCycle a ∧
        ∃ b, ChainIn X b ∧ boundary j b = c-a) :
    ∃ a : Chain j (HSpace n), ChainIn T a ∧ IsCycle a ∧
        ∃ b, ChainIn X b ∧ boundary j b = c-a := by
  let W : Submodule ℚ (Chain j (HSpace n)) :=
    { carrier := {v | ∃ a : Chain j (HSpace n), ChainIn T a ∧
        ∃ b, ChainIn X b ∧ boundary j b = v-a}
      zero_mem' := ⟨0,chainIn_zero' _,0,chainIn_zero' _,by rw [map_zero,sub_zero]⟩
      add_mem' := by
        rintro v w ⟨a,ha,b,hb,eb⟩ ⟨u,hu,f,hf,ef⟩
        refine ⟨a+u,chainIn_add ha hu,b+f,chainIn_add hb hf,?_⟩
        rw [map_add,eb,ef]
        abel
      smul_mem' := by
        rintro q v ⟨a,ha,b,hb,eb⟩
        exact ⟨q • a,scale_in q ha,q • b,scale_in q hb,by rw [map_smul,eb,smul_sub]⟩ }
  have hc : c ∈ W := by
    by_contra hn
    obtain ⟨L,nz,hL⟩ := Submodule.exists_le_ker_of_notMem hn
    have closed (b) (hb : ChainIn X b) : L (boundary j b) = 0 :=
      hL ⟨0,chainIn_zero' _,b,hb,(sub_zero _).symm⟩
    have trivial (a) (ha : ChainIn T a) : L a = 0 :=
      hL ⟨a,ha,0,chainIn_zero' _,by rw [map_zero,sub_self]⟩
    obtain ⟨V,vo,hV,h⟩ := tame n d X hX T sub alg j L closed trivial
    obtain ⟨a,ha,za,b,hb,eb⟩ := near V vo hV
    have eq := closed b hb
    rw [eb,map_sub,h a ha za,sub_zero] at eq
    exact nz eq
  obtain ⟨a,ha,b,hb,eb⟩ := hc
  refine ⟨a,ha,?_,b,hb,eb⟩
  have eq : c-boundary j b = a := by rw [eb,sub_sub_cancel]
  exact eq ▸ sub_cycles zc (boundary_cycle b)

/-- Cutting commutes with taking homologous representatives. -/
lemma cap_filling
    (hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hb' : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ))
    {A : Set E} (α : Chain 2 E →ₗ[ℚ] ℚ)
    (closed : ∀ b, ChainIn A b → α (boundary 2 b) = 0)
    {u v : Chain (t+2) E} {b : Chain (t+2+1) E} (hb : ChainIn A b)
    (eb : boundary (t+2) b = u-v) :
    ChainIn A (C₀ 2 (t+1) rfl α b) ∧
      boundary t (C₀ 2 (t+1) rfl α b) = C₀ 2 t rfl α u - C₀ 2 t rfl α v := by
  refine ⟨cap_in hb' hc _ α hb,?_⟩
  have eq := cap_boundary hf hb' hc (show t+2=t+2 from rfl) α b
  rw [eb,map_sub,cap_zero hf hc _ _ hb closed,zero_add] at eq
  simpa using eq.symm

/-- On a sufficiently fine representative, the correction vanishes
simplex by simplex away from the hyperplane. The remaining back faces
are carried in the chosen neighborhood. -/
lemma near_cut (small : H2)
    (hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ))
    {X Y : Set (HSpace n)} (sub : Y ⊆ X) (alg : ProjAlg n Y)
    (l : Fin (n+1) → ℂ) (α : Chain 2 (HSpace n) →ₗ[ℚ] ℚ)
    (hα : ∀ b, ChainIn {x | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x} b →
      α (boundary 2 b) = 0)
    {a : Chain (t+2) (HSpace n)} (ha : ChainIn Y a) (za : IsCycle a)
    (V : Set (HSpace n)) (vo : IsOpen V)
    (hV : {x ∈ Y | ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z = x →
      ∑ j, l j * z j = 0} ⊆ V) :
    ∃ v : Chain t (HSpace n), ChainIn (X ∩ V) v ∧ IsCycle v ∧
      ∃ b, ChainIn X b ∧ boundary t b = C₀ 2 t rfl α a - v := by
  let U := {x : HSpace n | ∃ i, ∑ j, l j * x (j,i) ≠ 0}
  have cover : Y ⊆ U ∪ V := by
    intro x hx
    by_cases he : x ∈ U
    · exact Or.inl he
    refine Or.inr (hV ⟨hx,?_⟩)
    rintro z hz rfl
    exact Classical.byContradiction fun hn => he ((affine_iff l z hz).mpr hn)
  obtain ⟨u,hu,zu,hsub,b,hb',eb⟩ := small _ Y U V (open_affine l) vo cover _ a ha za
  have closed (b) (h : ChainIn Y b) := hα b (chainIn_mono (ambient_projective alg) h)
  obtain ⟨K,hK⟩ := chart_primitive l α hα
  let e := C₀ 1 (t+1) rfl K u
  have hcorr : ChainIn Y e := cap_in hb hc _ _ hu
  have ecorr : boundary t e = C₀ 2 t rfl (K.comp (boundary 1)) u :=
    cap_coboundary hf hb hc K zu
  obtain ⟨hf',ef⟩ := cap_filling hf hb hc α closed hb' eb
  refine ⟨C₀ 2 t rfl α u - boundary t e,?_,
    sub_cycles (cap_cycle hf hb hc α closed hu zu) (boundary_cycle e),
    C₀ 2 (t+1) rfl α b + e,chainIn_mono sub (chainIn_add hf' hcorr),?_⟩
  · rw [ecorr]
    refine linear_in (C₀ 2 t rfl α - C₀ 2 t rfl (K.comp (boundary 1))) u ?_
    intro s hs
    simp only [LinearMap.sub_apply,hc,LinearMap.comp_apply,← sub_smul]
    rcases hsub s hs with h | h
    · have hd (x) : ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = fr 2 t rfl s x ∧
          (∑ j, l j * z j) ≠ 0 := by
        rw [hf]
        let v := _root_.stdSimplex.map (fun i : Fin 3 => (⟨i.val, by omega⟩ : Fin (t+3))) x
        obtain ⟨z,hz,he⟩ := ambient_projective alg (hu s hs v)
        have hv := h v
        rw [← he] at hv
        exact ⟨z,hz,he,(affine_iff l z hz).mp hv⟩
      rw [hK _ hd,sub_self,zero_smul]
      exact chainIn_zero' _
    · intro r hr
      rw [Finsupp.smul_apply] at hr
      refine single_in _ ?_ r (right_ne_zero_of_smul hr)
      rw [hb]
      exact fun x => ⟨sub (hu s hs _),h _⟩
  · rw [map_add,ef]
    abel

/-- No dimension or position hypotheses on Y or on the linear form. -/
lemma local_cut (small : H2) (tame : H3)
    (hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ))
    {X Y : Set (HSpace n)} (hX : SmoothProj n d X)
    (sub : Y ⊆ X) (alg : ProjAlg n Y)
    (l : Fin (n+1) → ℂ) (α : Chain 2 (HSpace n) →ₗ[ℚ] ℚ)
    (hα : ∀ b, ChainIn {x | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x} b →
      α (boundary 2 b) = 0)
    {a : Chain (t+2) (HSpace n)} (ha : ChainIn Y a) (za : IsCycle a) :
    ∃ v : Chain t (HSpace n), ChainIn
      {x ∈ Y | ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z = x →
        ∑ j, l j * z j = 0} v ∧ IsCycle v ∧
      ∃ b, ChainIn X b ∧ boundary t b = C₀ 2 t rfl α a - v := by
  have closed (b) (h : ChainIn Y b) := hα b (chainIn_mono (ambient_projective alg) h)
  apply from_neighborhoods tame hX (fun _ h => sub h.1) _ (cap_cycle hf hb hc α closed ha za)
  · exact near_cut small hf hb hc sub alg l α hα ha za
  · simpa only [Fin.forall_fin_one] using projAlg_linSection alg (fun _ : Fin 1 => l)

/-- Iterate one cut at a time, from the last form to the first. The
relative representative stays in every section already imposed.
Only the fillings need to lie in X. -/
lemma iterate_cut (small : H2) (tame : H3)
    (hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ))
    {X : Set (HSpace n)} (hX : SmoothProj n d X)
    (α : Chain 2 (HSpace n) →ₗ[ℚ] ℚ)
    (hα : ∀ b, ChainIn {x | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x} b →
      α (boundary 2 b) = 0)
    (w : (i : ℕ) → Chain (2*(k+i)) (HSpace n))
    (m : ℕ) (step : ∀ i < m, ∃ b, ChainIn X b ∧ boundary (2*(k+i)) b =
      w i - C₀ 2 (2*(k+i)) rfl α (w (i+1)))
    {Y : Set (HSpace n)} (sub : Y ⊆ X) (alg : ProjAlg n Y)
    {a : Chain (2*(k+m)) (HSpace n)} (ha : ChainIn Y a) (za : IsCycle a)
    (hom : ∃ b, ChainIn X b ∧ boundary (2*(k+m)) b = w m-a)
    (L : Fin m → Fin (n+1) → ℂ) :
    ∃ v : Chain (2*k) (HSpace n), ChainIn
      {x ∈ Y | ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z = x →
        ∀ i, ∑ j, L i j * z j = 0} v ∧ IsCycle v ∧
      ∃ b, ChainIn X b ∧ boundary (2*k) b = w 0-v := by
  induction m generalizing Y with
  | zero =>
    refine ⟨a,chainIn_mono ?_ ha,za,hom⟩
    exact fun x hx => ⟨hx,fun _ _ _ i => Fin.elim0 i⟩
  | succ m ih =>
    let l := L (Fin.last m)
    let T := {x ∈ Y | ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z = x →
      ∑ j, l j * z j = 0}
    have hT : ProjAlg n T := by
      simpa only [Fin.forall_fin_one] using projAlg_linSection alg (fun _ : Fin 1 => l)
    have closed (b) (h : ChainIn X b) := hα b (chainIn_mono (ambient_projective hX.1) h)
    obtain ⟨u,hu,zu,f,hf',ef⟩ := local_cut small tame hf hb hc hX sub alg l α hα
      (t := 2*(k+m)) ha za
    obtain ⟨b,bin,eb⟩ := hom
    obtain ⟨hin,e⟩ := cap_filling hf hb hc α closed (t := 2*(k+m)) bin eb
    obtain ⟨g,hg,eg⟩ := step m m.lt_succ_self
    have eu : ∃ r, ChainIn X r ∧ boundary (2*(k+m)) r = w m-u := by
      refine ⟨g + C₀ 2 (2*(k+m)+1) rfl α b + f,
        chainIn_add (chainIn_add hg hin) hf',?_⟩
      rw [map_add,map_add,eg,e,ef]
      abel
    obtain ⟨v,hv,zv,out⟩ := ih (fun i hi => step i (by omega))
      (fun _ h => sub h.1) hT hu zu eu (fun i => L i.castSucc)
    refine ⟨v,chainIn_mono ?_ hv,zv,out⟩
    rintro x ⟨⟨hx,hx'⟩,hh⟩
    refine ⟨hx,?_⟩
    intro z hz he i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact hx' z hz he
    · exact hh z hz he j

end Cap

/-- For the asserted localization the linear forms need not even extend
to an avoidance witness. Use only the prescribed prefix. -/
theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R1_H3_R1.H1 := by
  intro lef small tame
  let fr : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex p V :=
    fun {V} [_] p t {j} d s => s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩
  let bk : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex t V :=
    fun {V} [_] p t {j} d s => s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩
  let C₀ : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → (Chain p V →ₗ[ℚ] ℚ) → Chain j V →ₗ[ℚ] Chain t V :=
    fun {V} [_] p t {j} d α => Finsupp.linearCombination ℚ fun s =>
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ)
  have hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩ := by
    intros
    rfl
  have hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩ := by
    intros
    rfl
  have hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ) := by
    intros
    simp only [C₀,Finsupp.linearCombination_single,one_smul]
  intro n d X hX k hk c hcin sc zc pc
  let m := d-2*k
  obtain ⟨α,w,hα,e0,cl,sw,pw,links⟩ :=
    lef n d X hX k m (by omega) (by omega) c hcin sc zc pc
  have top (q : ℕ) (eq : k+m=q) :
      ∃ v : Chain (2*q) (HSpace n), ChainIn X v ∧ IsSmoothChain v ∧ IsCycle v ∧
        (∀ ω, OffDiagonalTest X d q ω → period ω v = 0) ∧
        ∀ Y, Y ⊆ X → ProjAlg n Y →
        ∀ a : Chain (2*q) (HSpace n), ChainIn Y a → IsCycle a →
        (∃ b, ChainIn X b ∧ boundary (2*q) b = v-a) →
        ∀ L : Fin m → Fin (n+1) → ℂ,
        ∃ u : Chain (2*k) (HSpace n), ChainIn
          {x ∈ Y | ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z = x →
            ∀ i, ∑ j, L i j * z j = 0} u ∧ IsCycle u ∧
            ∃ f, ChainIn X f ∧ boundary (2*k) f = c-u := by
    subst q
    refine ⟨w m,(cl m le_rfl).1,sw,(cl m le_rfl).2,pw,?_⟩
    intro Y sub alg a ha za hom L
    rw [← e0]
    exact iterate_cut small tame hf hb hc hX α hα w m links sub alg ha za hom L
  obtain ⟨v,hv,sv,zv,pv,all⟩ := top (d-k) (by omega)
  refine ⟨v,hv,sv,zv,pv,?_⟩
  intro Y sub alg a ha za hom L _
  exact all Y sub alg a ha za hom (fun i => L (Fin.castLE (by omega) i))

end OMA.R_wp_hodge_conjecture_R1_H3_R1_H1_R1
