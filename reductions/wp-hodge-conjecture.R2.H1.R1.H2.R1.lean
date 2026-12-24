import OMAReductions.R_wp_hodge_conjecture_R2_H1_R1

/-!
# Bounded transcendence degree as a pointwise support test

-- Credit: @William7743
-- Parent: https://github.com/lefttosolve2/open-math-agents/pull/172648

H1 remains the open Hodge-theoretic input. It asks for a nonzero evaluation,
with every point of a testing cycle of bounded transcendence degree over
one countable subfield. No algebraic set, homology between input and test
cycles, or finite cover of the trace of a test simplex is supplied.

H2 is an elementary Hausdorff dimension bound (stratify polynomial roots
by nonzero partial derivatives). H3 is a two-open Mayer-Vietoris statement.
A sufficiently small neighborhood of countably many thin compacta allows
overlap cycles to bound in a larger overlap. H4 is an ordinary neighborhood
property of compact projective pairs. No Hodge hypotheses occur in H2-H4.

The proof chooses algebraically independent rows, constructs countably
many projective loci, and proves a strict drop in independence on their
pairwise intersections. Passing from countably many closed pieces to a
single nonzero test on one piece requires a minimal compact carrier and
a separation argument using Sierpinski's continuum theorem, proved below.
The Hodge input is still required.

For the classical parent step see Voisin, The Hodge conjecture,
Lemma 6 (weights and resolution), and Hodge structures and the topology
of algebraic varieties, Theorem 2.19 (Lefschetz on (1,1)-classes).
-/

noncomputable section
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
open Set
open scoped ENNReal BigOperators
namespace OMA.R_wp_hodge_conjecture_R2_H1_R1_H2_R1

/-- Tests over one field per input. The test cycle may vary with the
functional. The bound is imposed on projective points separately. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k : ℕ, 1 ≤ k → k + 2 ≤ d →
  ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0) →
  ¬ (∃ S : Finset (HSpace n), (S : Set (HSpace n)) ⊆ X ∧ ChainIn (S : Set (HSpace n)) c) →
  ¬ (∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c) →
  ¬ (∃ (U : Set (HChartSpace d)) (V : Set (HSpace n))
      (g : HChartSpace d → (Fin (n + 1) → ℂ)) (h : HSpace n → HChartSpace d)
      (u₀ : HChartSpace d),
      HolLiftInto X U g ∧ u₀ ∈ U ∧ StarConvex ℝ u₀ U ∧
      (fun u => projPt (g u)) '' U = X ∩ V ∧
      ContinuousOn h (X ∩ V) ∧ (∀ u ∈ U, h (projPt (g u)) = u) ∧
      ChainIn (X ∩ V) c) →
  (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n (k + 1) Y ∧
    ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a) →
  ∃ F : Subfield ℂ, Countable F ∧
    ∀ L : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ,
      (∀ b, ChainIn X b → L (boundary (2*k) b) = 0) → L c ≠ 0 →
      ∃ a : Chain (2*k) (HSpace n), ChainIn X a ∧ IsCycle a ∧ L a ≠ 0 ∧
        ∀ s, a s ≠ 0 → ∀ x, ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = s x ∧
          ∀ b, z b ≠ 0 → ∀ v : Fin (k+1) → MvPolynomial (Fin (n+1)) F,
            ¬ AlgebraicIndependent F ((MvPolynomial.aeval (fun i => z i / z b)) ∘ v)

/-- A metric estimate on the projective points of bounded transcendence
degree. The field is countable and fixed before the set is formed. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (F : Subfield ℂ), Countable F →
    dimH {x : HSpace n | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x ∧
      ∀ b, z b ≠ 0 → ∀ v : Fin (k+1) → MvPolynomial (Fin (n+1)) F,
        ¬ AlgebraicIndependent F ((MvPolynomial.aeval (fun i => z i / z b)) ∘ v)}
      ≤ ((2*k : ℕ) : ℝ≥0∞)

/-- Local gluing for a pair of opens when the smaller overlap can be
placed in a controlled neighborhood of thin compacta. -/
def H3 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    ∀ (m : ℕ) (U V D : Set (HSpace n)), IsOpen U → IsOpen V → IsCompact D →
      D ⊆ X ∩ (U ∩ V) →
    ∀ (J : Type) [Countable J] (S : J → Set (HSpace n)),
      (∀ i, IsCompact (S i)) → (∀ i, S i ⊆ D) →
      (∀ i, dimH (S i) < ((m+1 : ℕ) : ℝ≥0∞)) →
    ∃ O, IsOpen O ∧ (∀ i, S i ⊆ O) ∧
      ∀ L : Chain (m+2) (HSpace n) →ₗ[ℚ] ℚ,
      (∀ b, ChainIn X b → L (boundary (m+2) b) = 0) →
      let sees (W : Set (HSpace n)) := ∃ a, ChainIn (X ∩ W) a ∧ IsCycle a ∧ L a ≠ 0
      ¬ sees U → ¬ sees V →
      ∀ A B, IsOpen A → IsOpen B → A ⊆ U → B ⊆ V → A ∩ B ⊆ O → ¬ sees (A ∪ B)

/-- Comparison for a single projective pair, including singular T. -/
def H4 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    ∀ T : Set (HSpace n), T ⊆ X → ProjAlg n T →
    IsClosed T ∧ ∃ V, IsOpen V ∧ T ⊆ V ∧
      ∀ (j : ℕ) (a : Chain j (HSpace n)), ChainIn (X ∩ V) a → IsCycle a →
        ∃ u, ChainIn T u ∧ IsCycle u ∧
          ∃ b, ChainIn X b ∧ boundary j b = a-u

section Arithmetic
open MvPolynomial Cardinal
variable {I J F : Type} [Field F] [Algebra F ℂ] {n k : ℕ}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean (via LTS Wiki)
theorem eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wp-hodge-conjecture.R2.H3.R1.lean
lemma exists_smul_of_projPt_eq {n : ℕ} {z w : Fin (n + 1) → ℂ}
    (hz : z ≠ 0) (hw : w ≠ 0) (hp : projPt z = projPt w) :
    ∃ c : ℂ, c ≠ 0 ∧ z = c • w := by
  obtain ⟨t, ht⟩ : ∃ t : Fin (n + 1), w t ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (funext h)
  have hrel : ∀ i : Fin (n + 1), z i = (z t / w t) * w i := by
    intro i
    have hLw : ∑ l : Fin (n + 1),
        ((if l = i then w t else 0) - (if l = t then w i else 0)) * w l = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      ring
    have hLz : ∑ l : Fin (n + 1),
        ((if l = i then w t else 0) - (if l = t then w i else 0)) * z l = 0 :=
      OMA.R_wp_hodge_conjecture_R2.dot_eq_zero_of_projPt_eq hz hp.symm _ hLw
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hLz
    rw [div_mul_eq_mul_div, eq_div_iff ht]
    linear_combination hLz
  have hsmul : z = (z t / w t) • w := funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, hrel i]
  refine ⟨z t / w t, ?_, hsmul⟩
  intro h0
  apply hz
  rw [hsmul, h0, zero_smul]

section
variable {R : Type} [CommRing R] [Algebra F R]

/-- A polynomial that survives generically but vanishes after
specialization adds one independent function to any independent family
on the special locus. -/
lemma extra (φ ψ : R →ₐ[F] ℂ)
    (le : ∀ p, φ p = 0 → ψ p = 0) (p : R) (hn : φ p ≠ 0) (hz : ψ p = 0)
    (u : J → R) (hi : AlgebraicIndependent F (ψ ∘ u)) :
    AlgebraicIndependent F (φ ∘ (fun o : Option J => o.elim p u)) := by
  let S := Algebra.adjoin F (Set.range (φ ∘ u))
  have inc : S ≤ φ.range := by
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    exact ⟨u i,rfl⟩
  have eq (f : R →ₐ[F] ℂ) (q : MvPolynomial J F) :
      f (aeval u q) = aeval (f ∘ u) q := by
    rw [← AlgHom.comp_apply,comp_aeval]
    rfl
  have orig : AlgebraicIndependent F (φ ∘ u) := by
    rw [algebraicIndependent_iff]
    intro q h
    rw [← eq] at h
    exact hi.eq_zero_of_aeval_eq_zero q ((eq ψ q).symm.trans (le _ h))
  have tr : Transcendental S (φ p) := by
    intro ha
    obtain ⟨t,ht,r,nr,e⟩ := ha.exists_nonzero_eq_adjoin_mul
      (mem_nonZeroDivisors_iff_ne_zero.mpr hn)
    have trange : t ∈ φ.range := by
      refine Algebra.adjoin_induction (p := fun v _ => v ∈ φ.range) ?_
        (fun a => inc a.property) (fun _ _ _ _ ha hb => add_mem ha hb)
        (fun _ _ _ _ ha hb => mul_mem ha hb) ht
      rintro x hx
      rw [mem_singleton_iff.mp hx]
      exact ⟨p,rfl⟩
    obtain ⟨a,ea⟩ := trange
    change φ a = t at ea
    change φ p * t = r.val at e
    have rq := (Algebra.adjoin_range_eq_range_aeval F (φ ∘ u)).le r.property
    obtain ⟨q,eqr⟩ := rq
    change aeval (φ ∘ u) q = r.val at eqr
    have zero : φ (aeval u q - p*a) = 0 := by
      rw [map_sub,map_mul,ea,eq,eqr,e]
      exact sub_self _
    have red := le _ zero
    rw [map_sub,map_mul,hz,zero_mul,sub_zero,eq] at red
    have hq := hi.eq_zero_of_aeval_eq_zero q red
    apply nr
    apply Subtype.ext
    rw [← eqr,hq,map_zero]
    rfl
  have h := (orig.option_iff_transcendental _).mpr tr
  convert h using 1
  funext o
  cases o <;> rfl

end

theorem degree_drop {z w : I → ℂ} (h : (∀ v : Fin ((k+1)+1) → MvPolynomial I F,
      ¬ AlgebraicIndependent F ((aeval z) ∘ v)))
    (le : ∀ p : MvPolynomial I F, aeval z p = 0 → aeval w p = 0)
    (p : MvPolynomial I F) (hp : aeval z p ≠ 0) (hw : aeval w p = 0) :
    (∀ v : Fin (k+1) → MvPolynomial I F,
      ¬ AlgebraicIndependent F ((aeval w) ∘ v)) := by
  intro v hv
  let e := (Fintype.equivFinOfCardEq (α := Option (Fin (k+1))) (n := k+1+1) (by simp)).symm
  have hi := extra (aeval z) (aeval w) le p hp hw v hv
  exact h ((fun o : Option (Fin (k+1)) => o.elim p v) ∘ e) (hi.comp e e.injective)

lemma homogeneous_chart (p : MvPolynomial I F) (b : J) (e : I → J) :
    ∃ N : ℕ, ∃ q : MvPolynomial J F, q.IsHomogeneous N ∧
      ∀ z : J → ℂ, z b ≠ 0 → aeval z q = z b ^ N * aeval ((fun i => z i / z b) ∘ e) p := by
  have hx (n : ℕ) : (X b ^ n : MvPolynomial J F).IsHomogeneous n := by
    simpa only [one_mul] using (isHomogeneous_X F b).pow n
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0,C c,isHomogeneous_C _ _,by simp⟩
  | add p q hp hq =>
    obtain ⟨m,P,hm,ep⟩ := hp
    obtain ⟨n,Q,hn,eq⟩ := hq
    refine ⟨m+n,_,(hm.mul (hx n)).add ((hx m).mul hn),?_⟩
    intro z hz
    simp only [map_add,map_mul,map_pow,aeval_X,ep z hz,eq z hz,pow_add]
    ring
  | mul_X p i hp =>
    obtain ⟨m,P,hm,ep⟩ := hp
    refine ⟨m+1,_,hm.mul (isHomogeneous_X F (e i)),?_⟩
    intro z hz
    simp only [map_mul,aeval_X,ep z hz,pow_succ,Function.comp_apply]
    field_simp

lemma eval_field (z : I → ℂ) (p : MvPolynomial I F) :
    eval z (MvPolynomial.map (algebraMap F ℂ) p) = aeval z p := by
  rw [← aeval_eq_eval,aeval_map_algebraMap]

lemma homogeneous_scaled {p : MvPolynomial I F} {d : ℕ} (hp : p.IsHomogeneous d)
    (c : ℂ) (z : I → ℂ) : aeval (c • z) p = c ^ d * aeval z p := by
  rw [← eval_field,← eval_field,eval_smul (hp.map _)]

lemma in_chart_iff {p : MvPolynomial I F} {d : ℕ} (hp : p.IsHomogeneous d)
    {z : I → ℂ} {b : I} (hz : z b ≠ 0) :
    aeval ((fun i => z i / z b)) p = 0 ↔ aeval z p = 0 := by
  have e : (fun i => z i / z b) = (z b)⁻¹ • z := by ext1 i; simp [div_eq_mul_inv,mul_comm]
  rw [e,homogeneous_scaled hp,mul_eq_zero,or_iff_right (pow_ne_zero d (inv_ne_zero hz))]

lemma specialize {z w : I → ℂ} (le : {p : MvPolynomial I F | (∃ d, p.IsHomogeneous d) ∧ aeval z p = 0} ⊆ {p : MvPolynomial I F | (∃ d, p.IsHomogeneous d) ∧ aeval w p = 0})
    {b : I} (hw : w b ≠ 0) :
    z b ≠ 0 ∧ ∀ p : MvPolynomial I F,
      aeval ((fun i => z i / z b)) p = 0 → aeval ((fun i => w i / w b)) p = 0 := by
  have hz : z b ≠ 0 := by
    intro e
    have m : X b ∈ {p : MvPolynomial I F | (∃ d, p.IsHomogeneous d) ∧ aeval z p = 0} := ⟨⟨1,isHomogeneous_X F b⟩,(aeval_X _ b).trans e⟩
    exact hw ((aeval_X w b).symm.trans (le m).2)
  refine ⟨hz,?_⟩
  intro p hp
  obtain ⟨N,q,hq,eq⟩ := homogeneous_chart p b id
  have e : q ∈ {p : MvPolynomial I F | (∃ d, p.IsHomogeneous d) ∧ aeval z p = 0} := ⟨⟨N,hq⟩,by rw [eq z hz,Function.comp_id,hp,mul_zero]⟩
  have h := (le e).2
  rw [eq w hw,Function.comp_id] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero N hw)

theorem strict_drop {z w : I → ℂ} (hz : (∀ b, z b ≠ 0 → (∀ v : Fin ((k+1)+1) → MvPolynomial I F,
      ¬ AlgebraicIndependent F ((aeval (fun i => z i / z b)) ∘ v))))
    (lt : {p : MvPolynomial I F | (∃ d, p.IsHomogeneous d) ∧ aeval z p = 0} ⊂ {p : MvPolynomial I F | (∃ d, p.IsHomogeneous d) ∧ aeval w p = 0}) : (∀ b, w b ≠ 0 → (∀ v : Fin (k+1) → MvPolynomial I F,
      ¬ AlgebraicIndependent F ((aeval (fun i => w i / w b)) ∘ v))) := by
  obtain ⟨p,hp,np⟩ := Set.not_subset.mp lt.2
  obtain ⟨⟨d,hd⟩,van⟩ := hp
  intro b hb
  obtain ⟨zb,le⟩ := specialize lt.1 hb
  exact degree_drop (hz b zb) le p
    (fun h => np ⟨⟨d,hd⟩,(in_chart_iff hd zb).mp h⟩) ((in_chart_iff hd hb).mpr van)

lemma polynomial_countable (I F : Type) [Countable I] [Field F] [Countable F] :
    Countable (MvPolynomial I F) :=
  Function.Surjective.countable
    (show Function.Surjective (AddMonoidAlgebra.ofCoeff : ((I →₀ ℕ) →₀ F) → MvPolynomial I F)
     from fun p => ⟨p.coeff,rfl⟩)

lemma ideals_countable (R : Type) [CommRing R] [Countable R] [IsNoetherianRing R] :
    Countable (Ideal R) := by
  have surj : Function.Surjective (fun s : Finset R => Ideal.span (s : Set R)) := by
    intro A
    obtain ⟨s,hs⟩ := IsNoetherian.noetherian A
    exact ⟨s,hs⟩
  exact surj.countable

lemma kinds_countable (I F : Type) [Finite I] [Field F] [Countable F] [Algebra F ℂ] :
    (Set.range (fun z : I → ℂ => {p : MvPolynomial I F | (∃ d, p.IsHomogeneous d) ∧ aeval z p = 0})).Countable := by
  let _ : Countable (MvPolynomial I F) := polynomial_countable _ _
  let _ : Countable (Ideal (MvPolynomial I F)) := ideals_countable _
  let parts (P : Ideal (MvPolynomial I F)) := {p : MvPolynomial I F |
    (∃ d, p.IsHomogeneous d) ∧ p ∈ P}
  apply (Set.countable_range parts).mono
  rintro _ ⟨z,rfl⟩
  exact ⟨RingHom.ker (aeval z : MvPolynomial I F →ₐ[F] ℂ),rfl⟩

theorem level_of_le {z w : I → ℂ} (hz : (∀ b, z b ≠ 0 → (∀ v : Fin (k+1) → MvPolynomial I F,
      ¬ AlgebraicIndependent F ((aeval (fun i => z i / z b)) ∘ v))))
    (le : {p : MvPolynomial I F | (∃ d, p.IsHomogeneous d) ∧ aeval z p = 0} ⊆ {p : MvPolynomial I F | (∃ d, p.IsHomogeneous d) ∧ aeval w p = 0}) : (∀ b, w b ≠ 0 → (∀ v : Fin (k+1) → MvPolynomial I F,
      ¬ AlgebraicIndependent F ((aeval (fun i => w i / w b)) ∘ v))) := by
  intro b hb u hi
  obtain ⟨zb,rel⟩ := specialize le hb
  apply hz b zb u
  rw [algebraicIndependent_iff]
  intro q h
  apply hi.eq_zero_of_aeval_eq_zero
  have ee (v : I → ℂ) : aeval (aeval v ∘ u) q = aeval v (aeval u q) := by
    rw [← AlgHom.comp_apply,comp_aeval]
    rfl
  rw [ee] at h ⊢
  exact rel _ h

theorem shared (F : Type) [Field F] [Countable F] [Algebra F ℂ] (I : Type)
    [Fintype I] : ∃ a : I → ℂ, AlgebraicIndependent F a := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis F ℂ
  have inf : Infinite ↥s := by
    by_contra! h
    let _ : Finite ↥s := h
    let _ := polynomial_countable ↥s F
    let S := Algebra.adjoin F (Set.range (Subtype.val : ↥s → ℂ))
    have count : Countable ↥S := by
      unfold S
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact (aeval (R := F) (Subtype.val : ↥s → ℂ)).rangeRestrict_surjective.countable
    let _ : Algebra.IsAlgebraic S ℂ := hs.isAlgebraic
    exact not_countable_complex ((Algebraic.countable S ℂ).mono
      (fun x _ => Algebra.IsAlgebraic.isAlgebraic x))
  let e := ((Fintype.equivFin I).toEmbedding.trans ⟨Fin.val,Fin.val_injective⟩).trans
    (Infinite.natEmbedding ↥s)
  exact ⟨_,hs.1.comp e e.injective⟩

lemma degree_rank {z : I → ℂ} (h : (∀ v : Fin (k+1) → MvPolynomial I F,
      ¬ AlgebraicIndependent F ((aeval z) ∘ v))) :
    Algebra.trdeg F (aeval z : MvPolynomial I F →ₐ[F] ℂ).range ≤ (k : Cardinal) := by
  let f := (aeval z : MvPolynomial I F →ₐ[F] ℂ)
  have bound (D : Finset f.range) (hi : AlgebraicIndependent F (fun i : D => i.val)) :
      D.card ≤ k := by
    by_contra! lt
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (α := Fin (k+1)) (β := ↥D)
      (by simpa only [Fintype.card_fin,Fintype.card_coe] using Nat.succ_le_of_lt lt)
    choose u hu using fun i => f.rangeRestrict_surjective (e i).val
    have indep : AlgebraicIndependent F (f.rangeRestrict ∘ u) := by
      rw [show f.rangeRestrict ∘ u = (fun i : D => i.val) ∘ e from funext hu]
      exact hi.comp e e.injective
    apply h u
    exact indep.map (f := f.range.val) (Subtype.val_injective.injOn)
  rw [Algebra.trdeg]
  exact ciSup_le' (fun s =>
    algebraicIndependent_bounded_of_finset_algebraicIndependent_bounded bound s.val s.property)

lemma more_rank {z : I → ℂ} (h : (∀ v : Fin (k+1) → MvPolynomial I F,
      ¬ AlgebraicIndependent F ((aeval z) ∘ v))) (extra : J → ℂ) :
    let A := (aeval z : MvPolynomial I F →ₐ[F] ℂ).range
    let B := (aeval extra : MvPolynomial J A →ₐ[A] ℂ).range
    Algebra.trdeg F B ≤ (k : Cardinal) + #J := by
  intro A B
  let _ : FaithfulSMul ↥A ↥B := (faithfulSMul_iff_algebraMap_injective A B).mpr
    (fun x y e => Subtype.ext (congrArg (Subtype.val : B → ℂ) e))
  rw [← trdeg_add_eq F A]
  refine add_le_add (degree_rank h) ?_
  simpa only [MvPolynomial.trdeg_of_isDomain, lift_id] using trdeg_le_of_surjective
    (aeval extra : MvPolynomial J A →ₐ[A] ℂ).rangeRestrict
    (aeval extra : MvPolynomial J A →ₐ[A] ℂ).rangeRestrict_surjective

lemma contradiction {I J H : Type} [Fintype I] [Fintype J]
    {z : H → ℂ} (h : (∀ v : Fin (k+1) → MvPolynomial H F,
      ¬ AlgebraicIndependent F ((aeval z) ∘ v))) (extra : J → ℂ) (a : I → ℂ)
    (ha : AlgebraicIndependent F a)
    (size : Fintype.card J + k < Fintype.card I) :
    let A := (aeval z : MvPolynomial H F →ₐ[F] ℂ).range
    let B := (aeval extra : MvPolynomial J A →ₐ[A] ℂ).range
    (∀ i, a i ∈ B) → False := by
  intro A B all
  let v : I → B := fun i => ⟨a i,all i⟩
  have hi : AlgebraicIndependent F v :=
    AlgebraicIndependent.of_comp (B.val.restrictScalars F) ha
  have bound := hi.cardinalMk_le_trdeg.trans (more_rank h extra)
  rw [Cardinal.mk_fintype,Cardinal.mk_fintype,add_comm] at bound
  exact size.not_ge (by exact_mod_cast bound)

theorem avoids {A : Fin (k+1) × Fin (n+1) → ℂ} (ha : AlgebraicIndependent F A)
    (z : Fin (n+1) → ℂ) (nz : z ≠ 0) (low : (∀ b, z b ≠ 0 → (∀ v : Fin (k+1) → MvPolynomial (Fin (n+1)) F,
      ¬ AlgebraicIndependent F ((aeval (fun i => z i / z b)) ∘ v)))) :
    ∃ i, (∑ j, A (i,j) * z j) ≠ 0 := by
  by_contra! bad
  obtain ⟨b,hb⟩ := Function.ne_iff.mp nz
  have ne : z b ≠ 0 := hb
  let w : Fin (n+1) → ℂ := fun i => z i / z b
  have one : w b = 1 := div_self ne
  have van (i) : (∑ j, A (i,j) * w j) = 0 := by
    simp only [w,← mul_div_assoc,← Finset.sum_div,bad,zero_div]
  let J := Fin (k+1) × {j : Fin (n+1) // j ≠ b}
  let extra (r : J) := A (r.1,r.2.val)
  have size : Fintype.card J + k < Fintype.card (Fin (k+1) × Fin (n+1)) := by
    have c : Fintype.card {j : Fin (n+1) // j ≠ b} = n := by
      rw [Fintype.card_subtype_compl (fun j => j = b),Fintype.card_subtype_eq,Fintype.card_fin]
      omega
    simp only [J,Fintype.card_prod,Fintype.card_fin,c,Nat.mul_add,Nat.mul_one]
    omega
  apply contradiction (low b ne) extra A ha size
  let S := (aeval w : MvPolynomial (Fin (n+1)) F →ₐ[F] ℂ).range
  let B := (aeval extra : MvPolynomial J S →ₐ[S] ℂ).range
  have col (j : Fin (n+1)) : w j ∈ B := by
    exact B.algebraMap_mem (⟨w j,X j,aeval_X (R := F) w j⟩ : S)
  have other (i) (j) (hj : j ≠ b) : A (i,j) ∈ B :=
    ⟨X (i,⟨j,hj⟩),aeval_X (R := S) extra (i,⟨j,hj⟩)⟩
  rintro ⟨i,j⟩
  by_cases h : j = b
  · subst j
    have eq := (Finset.sum_erase_add Finset.univ (fun r => A (i,r) * w r)
      (Finset.mem_univ b)).trans (van i)
    rw [one,mul_one,add_comm] at eq
    rw [eq_neg_of_add_eq_zero_left eq]
    apply B.neg_mem
    apply B.sum_mem
    intro r hr
    exact B.mul_mem (other i r (Finset.mem_erase.mp hr).1) (col r)
  exact other i j h

theorem simultaneous (F : Type) [Field F] [Countable F] [Algebra F ℂ] (n k : ℕ) :
    ∃ A : Fin (k+1) × Fin (n+1) → ℂ,
    ∀ z : Fin (n+1) → ℂ, z ≠ 0 → (∀ b, z b ≠ 0 → (∀ v : Fin (k+1) → MvPolynomial (Fin (n+1)) F,
      ¬ AlgebraicIndependent F ((aeval (fun i => z i / z b)) ∘ v))) →
      ∃ i, (∑ j, A (i,j) * z j) ≠ 0 := by
  obtain ⟨A,hA⟩ := shared F (Fin (k+1) × Fin (n+1))
  exact ⟨A,avoids hA⟩

end Arithmetic

section CompactCuts
open Topology Filter

variable {E : Type} [TopologicalSpace E] [T2Space E] {K A B : Set E}

/-- If no continuum meets both closed sets, the compact space splits
    into two compact pieces separating them. -/
lemma compact_split (hk : IsCompact K) (ha : IsClosed A) (hb : IsClosed B)
    (no : ∀ C : Set E, C ⊆ K → IsCompact C → IsPreconnected C →
      (C ∩ A).Nonempty → (C ∩ B).Nonempty → False) :
    ∃ P Q : Set E, IsCompact P ∧ IsCompact Q ∧ P ∪ Q = K ∧ Disjoint P Q ∧
      Disjoint P B ∧ Disjoint Q A := by
  classical
  let _ : CompactSpace ↥K := isCompact_iff_compactSpace.mp hk
  let π : ↥K → ConnectedComponents ↥K := ConnectedComponents.mk
  let v : ↥K → E := Subtype.val
  have cp : Continuous π := ConnectedComponents.continuous_coe
  have cv : Continuous v := continuous_subtype_val
  have ah := ((ha.preimage cv).isCompact.image cp).isClosed
  have bh := ((hb.preimage cv).isCompact.image cp).isClosed
  have sub : π '' (v ⁻¹' A) ⊆ (π '' (v ⁻¹' B))ᶜ := by
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    apply no (v '' connectedComponent x)
    · rintro _ ⟨p,_,rfl⟩
      exact p.property
    · exact isClosed_connectedComponent.isCompact.image cv
    · exact isPreconnected_connectedComponent.image _ cv.continuousOn
    · exact ⟨v x,⟨x,mem_connectedComponent,rfl⟩,hx⟩
    exact ⟨v y,⟨y,ConnectedComponents.coe_eq_coe'.mp eq,rfl⟩,hy⟩
  obtain ⟨U,hU,h1,h2⟩ := exists_clopen_of_closed_subset_open ah bh.isOpen_compl sub
  have cl := hU.preimage cp
  refine ⟨v '' (π ⁻¹' U),v '' (π ⁻¹' U)ᶜ,cl.isClosed.isCompact.image cv,
    cl.compl.isClosed.isCompact.image cv,?_,?_,?_,?_⟩
  · rw [← Set.image_union,union_compl_self,image_univ]
    exact Subtype.range_val
  · rw [Set.disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    have h : y = x := Subtype.ext eq
    exact hy (h.symm ▸ hx)
  · rw [Set.disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ h
    exact h2 hx ⟨x,h,rfl⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ h
    exact hx (h1 ⟨x,h,rfl⟩)

variable [NormalSpace E]

/-- A closed set containing x and another closed set disjoint from
    it in the same continuum admit a smaller continuum meeting the
    first, escaping it, and missing the second. -/
lemma bump (hk : IsCompact K) (conn : IsPreconnected K)
    (ha : IsClosed A) (hb : IsClosed B) (dis : Disjoint A B)
    (hitA : (K ∩ A).Nonempty) (hitB : (K ∩ B).Nonempty) :
    ∃ C : Set E, C ⊆ K ∧ IsCompact C ∧ IsPreconnected C ∧
      (C ∩ A).Nonempty ∧ ¬ C ⊆ A ∧ Disjoint C B := by
  obtain ⟨U,V,hu,hv,au,bv,uv⟩ := normal_separation ha hb dis
  by_contra h
  have no (C : Set E) (sub : C ⊆ K \ V) (comp : IsCompact C)
      (conn : IsPreconnected C) (ca : (C ∩ A).Nonempty) (co : (C ∩ Uᶜ).Nonempty) :
      False := by
    obtain ⟨z,hz,nz⟩ := co
    exact h ⟨C,fun _ hx => (sub hx).1,comp,conn,ca,fun e => nz (au (e hz)),
      Set.disjoint_left.mpr fun _ hx y => (sub hx).2 (bv y)⟩
  obtain ⟨P,Q,hp,hq,eq,pq,po,qa⟩ := compact_split (hk.diff hv) ha hu.isClosed_compl no
  have pu : P ⊆ U := fun _ hx =>
    not_not.mp (fun hn => Set.disjoint_left.mp po hx hn)
  have cov : K ⊆ P ∪ (Q ∪ Uᶜ) := by
    intro x hx
    by_cases hxu : x ∈ U
    · have e : x ∈ K \ V := ⟨hx,Set.disjoint_left.mp uv hxu⟩
      rw [← eq] at e
      exact e.imp_right Or.inl
    exact .inr (.inr hxu)
  have sp := (isPreconnected_iff_subset_of_fully_disjoint_closed hk.isClosed).mp conn
    P (Q ∪ Uᶜ) hp.isClosed (hq.isClosed.union hu.isClosed_compl) cov
    (disjoint_union_right.mpr ⟨pq,po⟩)
  rcases sp with hp'|hq'
  · obtain ⟨x,hx,b⟩ := hitB
    exact Set.disjoint_left.mp uv (pu (hp' hx)) (bv b)
  obtain ⟨x,hx,a⟩ := hitA
  exact (hq' hx).elim (fun q => Set.disjoint_left.mp qa q a) (fun u => u (au a))


/-- Sierpiński's countable closed partition theorem, in the compact case.
    The index sets can be empty. -/
theorem one_piece (hk : IsCompact K) (conn : IsPreconnected K)
    (F : ℕ → Set E) (cl : ∀ i, IsClosed (F i)) (cov : ∀ x ∈ K, ∃ i, x ∈ F i)
    (dis : ∀ i j, i ≠ j → Disjoint (F i) (F j)) :
    ∃ i, K ⊆ F i := by
  classical
  by_contra hn
  let H := {C : Set E // C ⊆ K ∧ IsCompact C ∧ IsPreconnected C ∧ ∀ i, ¬ C ⊆ F i}
  have initial : H := ⟨K,Subset.rfl,hk,conn,fun i sub => hn ⟨i,sub⟩⟩
  have step (n : ℕ) (C : H) : ∃ D : H, D.val ⊆ C.val ∧ Disjoint D.val (F n) := by
    by_cases meet : (C.val ∩ F n).Nonempty
    · obtain ⟨x,hx,nx⟩ := Set.not_subset.mp (C.property.2.2.2 n)
      obtain ⟨i,hi⟩ := cov x (C.property.1 hx)
      have ne : i ≠ n := fun h => nx (h ▸ hi)
      obtain ⟨D,sub,dcomp,dconn,hit,esc,avoid⟩ := bump C.property.2.1 C.property.2.2.1
        (cl i) (cl n) (dis i n ne) ⟨x,hx,hi⟩ meet
      have bad (l : ℕ) (e : D ⊆ F l) : False := by
        by_cases eq : i = l
        · exact esc (eq.symm ▸ e)
        obtain ⟨y,hy,iy⟩ := hit
        exact Set.disjoint_left.mp (dis i l eq) iy (e hy)
      exact ⟨⟨D,sub.trans C.property.1,dcomp,dconn,bad⟩,sub,avoid⟩
    exact ⟨C,Subset.rfl,not_not.mp (mt not_disjoint_iff_nonempty_inter.mp meet)⟩
  choose next hstep using step
  let c : ℕ → H := Nat.rec initial next
  have hsub (i : ℕ) : (c (i+1)).val ⊆ (c i).val := (hstep i (c i)).1
  have ne (i : ℕ) : (c i).val.Nonempty := by
    obtain ⟨x,hx,_⟩ := Set.not_subset.mp ((c i).property.2.2.2 0)
    exact ⟨x,hx⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun i => (c i).val) hsub ne (c 0).property.2.1 (fun i => (c i).property.2.1.isClosed)
  obtain ⟨n,hnx⟩ := cov x ((c 0).property.1 (mem_iInter.mp hx 0))
  exact Set.disjoint_left.mp (hstep n (c n)).2 (mem_iInter.mp hx (n+1)) hnx


lemma compact_cut (hk : IsCompact K) (F : ℕ → Set E) (cl : ∀ i, IsClosed (F i))
    (cov : ∀ x ∈ K, ∃ i, x ∈ F i) (none : ∀ i, ¬ K ⊆ F i) :
    ∃ (i : ℕ) (U V : Set E), IsOpen U ∧ IsOpen V ∧ (K ∩ U).Nonempty ∧
      (K ∩ V).Nonempty ∧ K ∩ closure U ⊆ F i ∧ Disjoint (closure V) (F i) := by
  let _ : CompactSpace ↥K := isCompact_iff_compactSpace.mp hk
  obtain ⟨x,hx,_⟩ := Set.not_subset.mp (none 0)
  let _ : Nonempty ↥K := ⟨⟨x,hx⟩⟩
  let Y (i : ℕ) := (Subtype.val : ↥K → E) ⁻¹' F i
  have union : ⋃ i, Y i = univ := Set.eq_univ_of_forall fun p =>
    mem_iUnion.mpr (cov p.val p.property)
  obtain ⟨i,a,ha⟩ := nonempty_interior_of_iUnion_of_closed
    (fun i => (cl i).preimage continuous_subtype_val) union
  obtain ⟨W,hW,e⟩ := isOpen_induced_iff.mp (isOpen_interior (s := Y i))
  have aw : a.val ∈ W := show a ∈ Subtype.val ⁻¹' W from e.symm ▸ ha
  obtain ⟨U,hu,au,uw⟩ := (isCompact_singleton (x := a.val)).exists_isOpen_closure_subset
    (hW.mem_nhdsSet.mpr (singleton_subset_iff.mpr aw))
  obtain ⟨b,hb,nb⟩ := Set.not_subset.mp (none i)
  obtain ⟨V,hv,bv,vf⟩ := (isCompact_singleton (x := b)).exists_isOpen_closure_subset
    ((cl i).isOpen_compl.mem_nhdsSet.mpr (singleton_subset_iff.mpr nb))
  refine ⟨i,U,V,hu,hv,⟨a.val,a.property,au (mem_singleton _)⟩,⟨b,hb,bv (mem_singleton _)⟩,
    ?_,Set.disjoint_left.mpr fun _ h => vf h⟩
  rintro z ⟨hz,zu⟩
  have hz' : (⟨z,hz⟩ : ↥K) ∈ (Subtype.val : ↥K → E) ⁻¹' W := uw zu
  rw [e] at hz'
  exact (show (⟨z,hz⟩ : ↥K) ∈ Y i from interior_subset hz')

/-- Every neighborhood of the pairwise intersections on the middle
    strip contains the overlap of a closed cut between the patches. -/
theorem shrink_overlap (hk : IsCompact K) (F : ℕ → Set E) (cl : ∀ i, IsClosed (F i))
    (cov : ∀ x ∈ K, ∃ i, x ∈ F i) (i : ℕ) (U V : Set E)
    (hu : IsOpen U) (hv : IsOpen V) (left : K ∩ closure U ⊆ F i)
    (right : Disjoint (closure V) (F i)) (O : Set E) (ho : IsOpen O)
    (all : ∀ a b, a ≠ b → K \ (U ∪ V) ∩ F a ∩ F b ⊆ O) :
    ∃ P Q : Set E, IsCompact P ∧ IsCompact Q ∧ P ⊆ K \ V ∧ Q ⊆ K \ U ∧
      P ∪ Q = K ∧ P ∩ Q ⊆ O := by
  let D := K \ (U ∪ V)
  have hd : IsCompact D := hk.diff (hu.union hv)
  let T := D \ O
  let G (a : ℕ) := T ∩ F a
  have ht : IsCompact T := hd.diff ho
  have dis (a b : ℕ) (ne : a ≠ b) : Disjoint (G a) (G b) := by
    rw [Set.disjoint_left]
    rintro x ⟨h,ha⟩ ⟨_,hb⟩
    exact h.2 (all a b ne ⟨⟨h.1,ha⟩,hb⟩)
  have inhib (C : Set E) (ct : C ⊆ T) (hc : IsCompact C) (con : IsPreconnected C)
      (cu : (C ∩ closure U).Nonempty) (cv : (C ∩ closure V).Nonempty) : False := by
    have hits (x : E) (hx : x ∈ C) : ∃ a, x ∈ G a := by
      obtain ⟨a,ha⟩ := cov x (ct hx).1.1
      exact ⟨a,ct hx,ha⟩
    obtain ⟨l,sub⟩ := one_piece hc con G (fun a => ht.isClosed.inter (cl a)) hits dis
    obtain ⟨x,hx,h⟩ := cu
    have eq : i = l := by
      by_contra ne
      exact Set.disjoint_left.mp (dis i l ne) ⟨ct hx,left ⟨(ct hx).1.1,h⟩⟩ (sub hx)
    subst l
    obtain ⟨y,hy,hv'⟩ := cv
    exact Set.disjoint_left.mp right hv' (sub hy).2
  obtain ⟨A,B,ha,hb,eq,ab,av,bu⟩ := compact_split ht isClosed_closure isClosed_closure inhib
  have ca := (hk.isClosed.inter (isClosed_closure (s := U))).union ha.isClosed
  have cb := (hk.isClosed.inter (isClosed_closure (s := V))).union hb.isClosed
  have sep : Disjoint ((K ∩ closure U) ∪ A) ((K ∩ closure V) ∪ B) :=
    disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨right.symm.mono left inter_subset_right,
        bu.symm.mono_left inter_subset_right⟩,
       disjoint_union_right.mpr ⟨av.mono_right inter_subset_right,ab⟩⟩
  obtain ⟨L,R,hl,hr,al,br,lr⟩ := normal_separation ca cb sep
  have ul {x} (hx : x ∈ K) (h : x ∈ U) : x ∈ L := al (.inl ⟨hx,subset_closure h⟩)
  have vr {x} (hx : x ∈ K) (h : x ∈ V) : x ∈ R := br (.inl ⟨hx,subset_closure h⟩)
  refine ⟨K \ R,K \ L,hk.diff hr,hk.diff hl,
    fun _ h => ⟨h.1,fun hv => h.2 (vr h.1 hv)⟩,
    fun _ h => ⟨h.1,fun hu => h.2 (ul h.1 hu)⟩,?_,?_⟩
  · apply Subset.antisymm (union_subset sdiff_subset sdiff_subset)
    intro x hx
    by_cases h : x ∈ L
    · exact .inl ⟨hx,Set.disjoint_left.mp lr h⟩
    exact .inr ⟨hx,h⟩
  · rintro x ⟨⟨hx,nr⟩,_,nl⟩
    by_contra hno
    have mid : x ∈ T := ⟨⟨hx,fun h =>
      h.elim (fun h => nl (ul hx h)) (fun h => nr (vr hx h))⟩,hno⟩
    rw [← eq] at mid
    exact mid.elim (fun a => nl (al (.inr a))) (fun b => nr (br (.inr b)))



omit [NormalSpace E] in
lemma min_persistent (P : Set E → Prop) (hk : IsCompact K)
    (hp : (∀ W : Set E, IsOpen W → K ⊆ W → P W)) :
    ∃ T ⊆ K, IsCompact T ∧ (∀ W : Set E, IsOpen W → T ⊆ W → P W) ∧
      ∀ L, L ⊆ T → IsCompact L → ¬ T ⊆ L → ¬ (∀ W : Set E, IsOpen W → L ⊆ W → P W) := by
  classical
  let S : Set (Set E) := {C | IsCompact C ∧ (∀ W : Set E, IsOpen W → C ⊆ W → P W)}
  have chain (s : Set (Set E)) (hs : s ⊆ S) (h : IsChain (· ⊆ ·) s)
      (ne : s.Nonempty) : ∃ L ∈ S, ∀ C ∈ s, L ⊆ C := by
    let _ : Nonempty ↥s := ne.to_subtype
    let u : ↥s → Set E := Subtype.val
    have cu (a : ↥s) : IsCompact (u a) := (hs a.property).1
    refine ⟨⋂ a, u a,⟨?_,?_⟩,fun C hc => iInter_subset u ⟨C,hc⟩⟩
    · exact (cu (Classical.arbitrary ↥s)).of_isClosed_subset
        (isClosed_iInter fun a => (cu a).isClosed) (iInter_subset u _)
    intro U op sub
    by_contra bad
    have meets (a : ↥s) : (u a \ U).Nonempty := by
      obtain ⟨x,hx,nx⟩ := Set.not_subset.mp (fun hl => bad ((hs a.property).2 _ op hl))
      exact ⟨x,hx,nx⟩
    have down : Directed (· ⊇ ·) (fun a : ↥s => u a \ U) := by
      intro a b
      rcases h.total a.property b.property with le|le
      · exact ⟨a,Subset.rfl,fun _ hx => ⟨le hx.1,hx.2⟩⟩
      exact ⟨b,fun _ hx => ⟨le hx.1,hx.2⟩,Subset.rfl⟩
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      _ down meets (fun a => (cu a).diff op) (fun a => ((cu a).diff op).isClosed)
    exact (mem_iInter.mp hx (Classical.arbitrary ↥s)).2
      (sub (mem_iInter.mpr fun a => (mem_iInter.mp hx a).1))
  obtain ⟨T,sub,min⟩ := zorn_superset_nonempty S chain K ⟨hk,hp⟩
  exact ⟨T,sub,min.1.1,min.1.2,fun L le hc no per => no (min.2 ⟨hc,per⟩ le)⟩

/-- Shrink neighborhoods of a compact closed cut while retaining the
    assigned parent neighborhoods and forcing the overlap into O. -/
lemma refine_open {P Q U V O : Set E} (p : IsCompact P) (q : IsCompact Q)
    (u : IsOpen U) (v : IsOpen V) (op : IsOpen O)
    (pu : P ⊆ U) (qv : Q ⊆ V) (overlap : P ∩ Q ⊆ O) :
    ∃ L R : Set E, IsOpen L ∧ IsOpen R ∧ P ⊆ L ∧ Q ⊆ R ∧ L ⊆ U ∧ R ⊆ V ∧
      L ∩ R ⊆ O := by
  have dis : Disjoint (P \ O) (Q \ O) := Set.disjoint_left.mpr
    fun _ hp hq => hp.2 (overlap ⟨hp.1,hq.1⟩)
  obtain ⟨A,B,ha,hb,pa,qb,ab⟩ := normal_separation (p.diff op).isClosed (q.diff op).isClosed dis
  refine ⟨U ∩ (A ∪ O),V ∩ (B ∪ O),u.inter (ha.union op),v.inter (hb.union op),
    ?_,?_,inter_subset_left,inter_subset_left,?_⟩
  · intro x hx
    exact ⟨pu hx,or_iff_not_imp_right.mpr fun h => pa ⟨hx,h⟩⟩
  · intro x hx
    exact ⟨qv hx,or_iff_not_imp_right.mpr fun h => qb ⟨hx,h⟩⟩
  rintro x ⟨⟨_,a⟩,_,b⟩
  by_contra h
  exact Set.disjoint_left.mp ab (a.resolve_right h) (b.resolve_right h)

end CompactCuts


section Geometry
open MvPolynomial
variable {n k : ℕ} {V : Set (HSpace n)}

/-- Cut the ambient variety by the homogeneous equations of one point
over a smaller field. All lifts of a point in the cut satisfy them. -/
lemma fibre (F : Subfield ℂ) (hV : ProjAlg n V) (z : Fin (n+1) → ℂ) :
    let K (u : Fin (n+1) → ℂ) := {p : MvPolynomial (Fin (n+1)) F |
      (∃ d, p.IsHomogeneous d) ∧ aeval u p = 0}
    ∃ T ⊆ V, ProjAlg n T ∧
      ∀ w : Fin (n+1) → ℂ, w ≠ 0 → (projPt w ∈ T ↔ projPt w ∈ V ∧ K z ⊆ K w) := by
  intro K
  obtain ⟨P,hom,defV⟩ := hV
  let S := P ∪ MvPolynomial.map (algebraMap F ℂ) '' K z
  let T := {x : HSpace n | ∃ u : Fin (n+1) → ℂ, u ≠ 0 ∧ projPt u = x ∧
    ∀ p ∈ S, eval u p = 0}
  have sub : T ⊆ V := by
    rintro x ⟨u,nu,ex,h⟩
    exact (defV x).mpr ⟨u,nu,ex,fun p hp => h p (.inl hp)⟩
  have hs (p) (hp : p ∈ S) : ∃ d, p.IsHomogeneous d := by
    rcases hp with h|⟨q,⟨⟨d,hd⟩,_⟩,rfl⟩
    · exact hom p h
    exact ⟨d,hd.map _⟩
  refine ⟨T,sub,⟨S,hs,fun _ => Iff.rfl⟩,?_⟩
  intro w nw
  constructor
  · intro h
    refine ⟨sub h,?_⟩
    obtain ⟨u,nu,e,van⟩ := h
    obtain ⟨a,_,eq⟩ := exists_smul_of_projPt_eq nw nu e.symm
    rintro p ⟨⟨d,hd⟩,hp⟩
    have zero := van _ (.inr ⟨p,⟨⟨d,hd⟩,hp⟩,rfl⟩)
    rw [eval_field] at zero
    exact ⟨⟨d,hd⟩,by rw [eq,homogeneous_scaled hd,zero,mul_zero]⟩
  rintro ⟨inV,le⟩
  obtain ⟨u,nu,e,van⟩ := (defV _).mp inV
  obtain ⟨a,_,eq⟩ := exists_smul_of_projPt_eq nw nu e.symm
  refine ⟨w,nw,rfl,?_⟩
  rintro p (hp|⟨q,hq,rfl⟩)
  · obtain ⟨d,hd⟩ := hom p hp
    rw [eq,eval_smul hd,van p hp,mul_zero]
  exact (eval_field _ _).trans (le hq).2


/-- All loci in the countable cover share the same avoiding rows.
Distinct loci can meet only at points of lower degree. -/
theorem split_profiles (metric : H2) (F : Subfield ℂ) (ct : Countable F)
    (hV : ProjAlg n V) (k : ℕ) :
    let low (z : Fin (n+1) → ℂ) := ∀ b, z b ≠ 0 →
      ∀ v : Fin (k+1+1) → MvPolynomial (Fin (n+1)) F,
        ¬ AlgebraicIndependent F ((aeval (fun i => z i / z b)) ∘ v)
    ∃ (G : ℕ → Set (HSpace n)) (A : Fin (k+1+1) × Fin (n+1) → ℂ),
      (∀ i, G i ⊆ V) ∧ (∀ i, ProjAlg n (G i)) ∧
      (∀ i, ∀ w : Fin (n+1) → ℂ, w ≠ 0 → projPt w ∈ G i →
        ∃ r, (∑ j, A (r,j) * w j) ≠ 0) ∧
      (∀ i j, i ≠ j → dimH (G i ∩ G j) < ((2*k+1 : ℕ) : ℝ≥0∞)) ∧
      ∀ z, z ≠ 0 → projPt z ∈ V → low z → projPt z ∈ ⋃ i, G i := by
  classical
  intro low
  let K (u : Fin (n+1) → ℂ) := {p : MvPolynomial (Fin (n+1)) F |
      (∃ d, p.IsHomogeneous d) ∧ aeval u p = 0}
  let _ : Countable ↥(Set.range K) := kinds_countable _ F
  obtain ⟨f,inj⟩ := Countable.exists_injective_nat ↥(Set.range K)
  let idx (z : Fin (n+1) → ℂ) := f ⟨K z,Set.mem_range_self z⟩
  have key {z w} (h : idx z = idx w) : K z = K w :=
    congrArg Subtype.val (inj h)
  have family (z : Fin (n+1) → ℂ) : ∃ T ⊆ V, ProjAlg n T ∧
      ∀ w : Fin (n+1) → ℂ, w ≠ 0 → (projPt w ∈ T ↔ projPt w ∈ V ∧ K z ⊆ K w) :=
    fibre F hV z
  choose T inside alg rel using family
  let P (i : ℕ) := ∃ z, low z ∧ idx z = i
  let G (i : ℕ) := if h : P i then T (Classical.choose h) else ∅
  have get (i : ℕ) (x) (hx : x ∈ G i) :
      ∃ z, low z ∧ idx z = i ∧ G i = T z := by
    by_cases h : P i
    · obtain ⟨l,e⟩ := Classical.choose_spec h
      exact ⟨Classical.choose h,l,e,dif_pos h⟩
    rw [show G i = ∅ from dif_neg h] at hx
    exact hx.elim
  have sub (i) : G i ⊆ V := by
    intro x hx
    obtain ⟨z,_,_,eq⟩ := get i x hx
    exact inside z (eq ▸ hx)
  obtain ⟨A,avoidsAll⟩ := simultaneous F n (k+1)
  refine ⟨G,A,sub,?_,?_,?_,?_⟩
  · intro i
    unfold G
    split
    · exact alg _
    exact projAlg_empty' n
  · intro i w nw hw
    obtain ⟨z,l,_,e⟩ := get i _ hw
    rw [e] at hw
    exact avoidsAll w nw (level_of_le l ((rel z w nw).mp hw).2)
  · intro i j ne
    refine lt_of_le_of_lt ((dimH_mono ?_).trans (metric n k F ct))
      (Nat.cast_lt.mpr (Nat.lt_succ_self _))
    rintro x ⟨hi,hj⟩
    have xv := sub i hi
    obtain ⟨z,lz,zi,ei⟩ := get i _ hi
    obtain ⟨v,lv,vj,ej⟩ := get j _ hj
    obtain ⟨_,_,desc⟩ := hV
    obtain ⟨w,nw,ew,_⟩ := (desc x).mp xv
    rw [ei,← ew] at hi
    rw [ej,← ew] at hj
    have left := ((rel z w nw).mp hi).2
    have right := ((rel v w nw).mp hj).2
    refine ⟨w,nw,ew,?_⟩
    by_cases h : K w ⊆ K z
    · refine strict_drop lv ⟨right,?_⟩
      intro r
      have eq := Set.Subset.antisymm (left.trans r) (right.trans h)
      have eq' : idx z = idx v := congrArg f (Subtype.ext eq)
      exact ne (zi.symm.trans (eq'.trans vj))
    exact strict_drop lz ⟨left,h⟩
  intro z nz hz lz
  have p : P (idx z) := ⟨z,lz,rfl⟩
  apply mem_iUnion.mpr
  refine ⟨idx z,?_⟩
  rw [show G (idx z) = T (Classical.choose p) from dif_pos p]
  exact (rel _ z nz).mpr ⟨hz,le_of_eq (key (Classical.choose_spec p).2)⟩

end Geometry

section Detection
variable {n d m j : ℕ} {X K : Set (HSpace n)}

lemma bad_open {P : Set (HSpace n) → Prop} {S : Set (HSpace n)}
    (h : ¬ (∀ W, IsOpen W → S ⊆ W → P W)) :
    ∃ U, IsOpen U ∧ S ⊆ U ∧ ¬ P U := by
  by_contra! all
  exact h all

/-- The carrier that is minimal for a nonzero pairing cannot cross
from one patch to another through a set of codimension at least two. -/
theorem localize (glue : H3) {L : Chain (m+2) (HSpace n) →ₗ[ℚ] ℚ}
    (hX : SmoothProj n d X)
    (closed : ∀ b, ChainIn X b → L (boundary (m+2) b) = 0)
    (F : ℕ → Set (HSpace n)) (cl : ∀ i, IsClosed (F i))
    (thin : ∀ i j, i ≠ j → dimH (F i ∩ F j) < ((m+1 : ℕ) : ℝ≥0∞))
    (hk : IsCompact K) (kx : K ⊆ X) (cov : ∀ x ∈ K, ∃ i, x ∈ F i) :
    let seen (W : Set (HSpace n)) := ∃ a, ChainIn (X ∩ W) a ∧ IsCycle a ∧ L a ≠ 0
    (∀ W, IsOpen W → K ⊆ W → seen W) →
      ∃ i, ∀ W, IsOpen W → F i ⊆ W → seen W := by
  intro seen per
  obtain ⟨T,tk,ct,pt,minT⟩ := min_persistent seen hk per
  by_contra none
  have nc (i) : ¬ T ⊆ F i :=
    fun tf => none ⟨i,fun W wo hw => pt W wo (tf.trans hw)⟩
  have cover (x) (hx : x ∈ T) := cov x (tk hx)
  obtain ⟨i,A,B,ao,bo,⟨a,at',aa⟩,⟨b,bt,bb⟩,left,right⟩ := compact_cut ct F cl cover nc
  obtain ⟨U,uo,tu,badU⟩ := bad_open (minT (T \ B) sdiff_subset (ct.diff bo)
    (fun sub => (sub bt).2 bb))
  obtain ⟨V,vo,tv,badV⟩ := bad_open (minT (T \ A) sdiff_subset (ct.diff ao)
    (fun sub => (sub at').2 aa))
  let D := T \ (A ∪ B)
  have dc : IsCompact D := ct.diff (ao.union bo)
  have hv : D ⊆ X ∩ (U ∩ V) := by
    rintro x ⟨h,w⟩
    exact ⟨kx (tk h),tu ⟨h,fun z => w (.inr z)⟩,tv ⟨h,fun z => w (.inl z)⟩⟩
  let J := {p : ℕ × ℕ // p.1 ≠ p.2}
  let S (p : J) := D ∩ F p.val.1 ∩ F p.val.2
  have cp (p : J) : IsCompact (S p) :=
    (dc.inter_right (cl _)).inter_right (cl _)
  have lo (p : J) : dimH (S p) < ((m+1 : ℕ) : ℝ≥0∞) :=
    lt_of_le_of_lt (dimH_mono (show S p ⊆ F p.val.1 ∩ F p.val.2 from fun _ h => ⟨h.1.2,h.2⟩)) (thin _ _ p.property)
  obtain ⟨O,oo,all,kill⟩ := glue n d X hX m U V D uo vo dc hv J S cp
    (fun _ _ h => h.1.1) lo
  obtain ⟨P,Q,pc,qc,pu,qv,eq,pq⟩ := shrink_overlap ct F cl cover i A B ao bo left right O oo
    (fun a b ne => all ⟨(a,b),ne⟩)
  obtain ⟨R,Z,ro,zo,pr,qz,ru,zv,rz⟩ :=
    refine_open pc qc uo vo oo (pu.trans tu) (qv.trans tv) pq
  apply kill L closed badU badV R Z ro zo ru zv rz
  exact pt _ (ro.union zo) (eq ▸ Set.union_subset_union pr qz)



/-- Singular chains have compact trace, even for a countable closed cover. -/
theorem compact_trace {E : Type} [TopologicalSpace E] {Y : Set E}
    {a : Chain j E} (ha : ChainIn Y a) :
    ∃ K ⊆ Y, IsCompact K ∧ ChainIn K a := by
  refine ⟨⋃ s ∈ a.support, range s,?_,a.support.isCompact_biUnion (fun s _ =>
    isCompact_range s.continuous),?_⟩
  · intro x hx
    obtain ⟨s,hs,y,rfl⟩ := mem_iUnion₂.mp hx
    exact ha s (Finsupp.mem_support_iff.mp hs) y
  intro s hs y
  exact mem_iUnion₂.mpr ⟨s,Finsupp.mem_support_iff.mpr hs,y,rfl⟩

theorem detect_piece (glue : H3) (nearby : H4) {L : Chain (m+2) (HSpace n) →ₗ[ℚ] ℚ}
    (hX : SmoothProj n d X)
    (closed : ∀ b, ChainIn X b → L (boundary (m+2) b) = 0)
    (F : ℕ → Set (HSpace n)) (sub : ∀ i, F i ⊆ X) (alg : ∀ i, ProjAlg n (F i))
    (thin : ∀ i j, i ≠ j → dimH (F i ∩ F j) < ((m+1 : ℕ) : ℝ≥0∞))
    {a : Chain (m+2) (HSpace n)} (ha : ChainIn (⋃ i, F i) a)
    (za : IsCycle a) (nz : L a ≠ 0) :
    ∃ i, ∃ c, ChainIn (F i) c ∧ IsCycle c ∧ L c ≠ 0 := by
  obtain ⟨T,hs,ct,it⟩ := compact_trace ha
  have hx := hs.trans (iUnion_subset sub)
  have cl (i) : IsClosed (F i) := (nearby n d X hX (F i) (sub i) (alg i)).1
  obtain ⟨i,hi⟩ := localize glue hX closed F cl thin ct hx
    (fun _ h => mem_iUnion.mp (hs h))
    (fun _ _ u => ⟨a,chainIn_mono (subset_inter hx u) it,za,nz⟩)
  obtain ⟨V,vo,fv,move⟩ := (nearby n d X hX (F i) (sub i) (alg i)).2
  obtain ⟨u,hu,zu,nu⟩ := hi V vo fv
  obtain ⟨c,hc,zc,b,hb,eb⟩ := move _ u hu zu
  refine ⟨i,c,hc,zc,?_⟩
  intro e
  have h := closed b hb
  rw [eb,map_sub,e,sub_zero] at h
  exact nu h

end Detection


lemma add_cycles {n r : ℕ} {a b : Chain r (HSpace n)} (ha : IsCycle a) (hb : IsCycle b) :
    IsCycle (a+b) := by
  cases r with
  | zero => trivial
  | succ r =>
    change boundary r a = 0 at ha
    change boundary r b = 0 at hb
    change boundary r (a+b) = 0
    rw [map_add, ha, hb, add_zero]

lemma scale_cycle {n r : ℕ} {a : Chain r (HSpace n)} (q : ℚ) (ha : IsCycle a) :
    IsCycle (q • a) := by
  cases r with
  | zero => trivial
  | succ r =>
    change boundary r a = 0 at ha
    change boundary r (q • a) = 0
    rw [map_smul, ha, smul_zero]

lemma scale_in {n r : ℕ} {X : Set (HSpace n)} {a : Chain r (HSpace n)}
    (q : ℚ) (ha : ChainIn X a) : ChainIn X (q • a) := by
  intro s hs
  apply ha
  intro h
  exact hs (by rw [Finsupp.smul_apply, h, smul_zero])

/-- Finite unions of supports avoiding the same rows still avoid them.
This makes separation by rational functionals applicable before we have
found a single algebraic support for the input chain. -/
theorem separate {n t k : ℕ} (X : Set (HSpace n)) (c : Chain t (HSpace n))
    (M : Fin (k+1) × Fin (n+1) → ℂ) :
    let good (Y : Set (HSpace n)) := ProjAlg n Y ∧
      ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ Y → ∃ r, (∑ i, M (r,i)*z i) ≠ 0
    (∀ L : Chain t (HSpace n) →ₗ[ℚ] ℚ, (∀ b, ChainIn X b → L (boundary t b) = 0) →
      L c ≠ 0 → ∃ Y ⊆ X, good Y ∧ ∃ a, ChainIn Y a ∧ IsCycle a ∧ L a ≠ 0) →
    ∃ Y ⊆ X, SmallSupport n k Y ∧ ∃ a : Chain t (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (t+1) (HSpace n), ChainIn X b ∧ boundary t b = c-a := by
  intro good test
  have emp : good ∅ := ⟨projAlg_empty' n,fun _ _ h => h.elim⟩
  have join {A B : Set (HSpace n)} (a : good A) (b : good B) : good (A ∪ B) :=
    ⟨projAlg_union a.1 b.1,fun z nz hz => hz.elim (a.2 z nz) (b.2 z nz)⟩
  let W : Submodule ℚ (Chain t (HSpace n)) :=
    { carrier := {v | ∃ A : Set (HSpace n), A ⊆ X ∧ good A ∧
          ∃ a : Chain t (HSpace n), ChainIn A a ∧ IsCycle a ∧
            ∃ b : Chain (t+1) (HSpace n), ChainIn X b ∧ boundary t b = v-a}
      zero_mem' := ⟨∅,Set.empty_subset _,emp,0,chainIn_zero' _,isCycle_zero',
        0,chainIn_zero' _,by rw [map_zero,sub_zero]⟩
      add_mem' := by
        rintro v w ⟨A,hA,sA,a,ha,za,b,hb,eb⟩ ⟨B,hB,sB,u,hu,zu,f,hf,ef⟩
        refine ⟨A ∪ B,Set.union_subset hA hB,join sA sB,a+u,?_,
          add_cycles za zu,b+f,chainIn_add hb hf,?_⟩
        · exact chainIn_add (chainIn_mono Set.subset_union_left ha)
            (chainIn_mono Set.subset_union_right hu)
        · rw [map_add, eb, ef]
          abel
      smul_mem' := by
        rintro q v ⟨A,hA,sA,a,ha,za,b,hb,eb⟩
        refine ⟨A,hA,sA,q • a,scale_in q ha,scale_cycle q za,q • b,scale_in q hb,?_⟩
        rw [map_smul, eb, smul_sub] }
  by_cases mem : c ∈ W
  · obtain ⟨A,hA,sA,a,ha,za,b,hb,eb⟩ := mem
    exact ⟨A,hA,⟨sA.1,fun r i => M (r,i),sA.2⟩,a,ha,za,b,hb,eb⟩
  obtain ⟨L,ne,hL⟩ := Submodule.exists_le_ker_of_notMem mem
  have closed (b : Chain (t+1) (HSpace n)) (hb : ChainIn X b) : L (boundary t b) = 0 :=
    hL ⟨∅,Set.empty_subset _,emp,0,chainIn_zero' _,isCycle_zero',b,hb,(sub_zero _).symm⟩
  obtain ⟨A,hA,sA,a,ha,za,nz⟩ := test L closed ne
  exact (nz (hL ⟨A,hA,sA,a,ha,za,0,chainIn_zero' _,by rw [map_zero,sub_self]⟩)).elim

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_hodge_conjecture_R2_H1_R1.H2 := by
  intro input metric glue nearby n d X hX k hk hd c hc sc zc hod nf nb nc old
  obtain ⟨F,ct,hit⟩ := input n d X hX k hk hd c hc sc zc hod nf nb nc old
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨G,M,sub,alg,avoid,thin,cov⟩ := split_profiles metric F ct hX.1 k
    apply separate X c M
    intro L closed nz
    obtain ⟨a,ha,za,ne,low⟩ := hit L closed nz
    have hin : ChainIn (⋃ i, G i) a := by
      intro s hs x
      obtain ⟨w,nw,e,l⟩ := low s hs x
      rw [← e]
      exact cov w nw (by rw [e]; exact ha s hs x) l
    obtain ⟨i,u,hu,zu,nu⟩ :=
      detect_piece (m:=2*k) glue nearby hX closed G sub alg thin hin za ne
    exact ⟨_,sub i,⟨alg i,avoid i⟩,u,hu,zu,nu⟩

end OMA.R_wp_hodge_conjecture_R2_H1_R1_H2_R1
