import OMAStatements.S_mo_104683

/-!
# Disjoint coordinate tests for sparse complementary subspaces

On Hilbert space take the orthogonal projection onto the second closed span.
For finite p above two, the inclusion of l² into lᵖ is continuous by the
closed graph theorem, and finite coordinate vectors have dense image. A
uniform p-estimate on these vectors extends the projection to lᵖ and puts
each of the two components in the required closed span.

H1 asks only about the part of the projection measured *outside* the input
coordinates. H2 is a general matrix estimate, independent of the sparsity
and orthogonality problem: recover the off-diagonal part of a finite matrix
by averaging the blocks across all cuts, and control its diagonal by the
Hilbert operator norm.
-/

noncomputable section

namespace OMA.R_mo_104683_R1
open OMA.S_mo_104683 Filter Set
open scoped ENNReal Topology

lemma continuous_inclusion {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) :
    Continuous (lp.linearMapOfLE ℝ (fun _ : ℕ => ℝ) hp) := by
  apply LinearMap.continuous_of_seq_closed_graph
  intro u x y hu hv
  apply lp.ext
  funext n
  have ha := ((lp.evalCLM ℝ (fun _ : ℕ => ℝ) p n).continuous.tendsto y).comp hv
  have hb := ((lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 n).continuous.tendsto x).comp hu
  exact tendsto_nhds_unique ha hb

lemma inclusion_span {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (v : ℕ → ℕ → ℝ) :
    spanClosure 2 v ≤ (spanClosure p v).comap (lp.linearMapOfLE ℝ _ hp) := by
  apply Submodule.topologicalClosure_minimal
  · apply Submodule.span_le.mpr
    rintro x ⟨i,hi⟩
    apply Submodule.le_topologicalClosure
    exact Submodule.subset_span ⟨i,hi⟩
  · exact (Submodule.isClosed_topologicalClosure _).preimage (continuous_inclusion hp)

lemma dense_inclusion {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hfin : p ≠ ⊤) :
    DenseRange (lp.linearMapOfLE ℝ (fun _ : ℕ => ℝ) hp) := by
  intro x
  apply isClosed_closure.mem_of_tendsto (lp.hasSum_single hfin x)
  apply Eventually.of_forall
  intro s
  apply subset_closure
  change (∑ n ∈ s, lp.single p n (x n)) ∈ LinearMap.range _
  apply Submodule.sum_mem
  intro n _
  exact ⟨lp.single 2 n (x n),rfl⟩

lemma closed_span (p : ℝ≥0∞) [Fact (1 ≤ p)] (v : ℕ → ℕ → ℝ) :
    IsClosed (spanClosure p v : Set (lp (fun _ : ℕ => ℝ) p)) := Submodule.isClosed_topologicalClosure _

set_option maxHeartbeats 3000000 in
/-- Extend the Hilbert-space splitting to the full Banach space in the p-norm. -/
lemma bounded_projection_suffices {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hfin : p ≠ ⊤)
    (a b : ℕ → ℕ → ℝ) (T : lp (fun _ : ℕ => ℝ) 2 →L[ℝ] lp (fun _ : ℕ => ℝ) 2)
    (hB : ∀ x, T x ∈ spanClosure 2 b) (hA : ∀ x, x - T x ∈ spanClosure 2 a)
    (bound : ∃ C : ℝ, ∀ x, ‖lp.linearMapOfLE ℝ _ hp (T x)‖ ≤ C * ‖lp.linearMapOfLE ℝ _ hp x‖) :
    spanClosure p a ⊔ spanClosure p b = ⊤ := by
  let e := lp.linearMapOfLE ℝ (fun _ : ℕ => ℝ) hp
  let L := e.comp T.toLinearMap
  let P := L.extendOfNorm e
  have hd := dense_inclusion hp hfin
  have agrees (x) : P (e x) = e (T x) := LinearMap.extendOfNorm_eq hd bound x
  have inB (x) : P x ∈ spanClosure p b := by
    refine hd.induction_on (p := fun z => P z ∈ spanClosure p b) x ((closed_span p b).preimage P.continuous) ?_
    intro y
    rw [show lp.linearMapOfLE ℝ _ hp y = e y from rfl,agrees]
    exact inclusion_span hp b (hB y)
  have inA (x) : x - P x ∈ spanClosure p a := by
    refine hd.induction_on (p := fun z => z - P z ∈ spanClosure p a) x
      ((closed_span p a).preimage (continuous_id.sub P.continuous)) ?_
    intro y
    change e y - P (e y) ∈ _
    rw [agrees,← map_sub]
    exact inclusion_span hp a (hA y)
  apply top_unique
  intro x _
  exact Submodule.mem_sup.mpr ⟨x-P x,inA x,P x,inB x,sub_add_cancel _ _⟩

/-- The problem-specific estimate only tests disjoint finite row and column sets. -/
def H1 : Prop := ∀ K : ℝ, 1 < K →
  ∃ (p : ℝ≥0∞) (_ : Fact (1 ≤ p)), 2 < p ∧ p ≠ ⊤ ∧
    ∀ a b : ℕ → ℕ → ℝ,
  (∀ v ∈ ({a,b} : Set (ℕ → ℕ → ℝ)), ∀ i, ∃ S T : Finset ℕ,
    (S.card : ℝ) < K ∧ (T.card : ℝ) < K ∧
    v i = fun n => (S : Set ℕ).indicator (fun _ => (1 : ℝ)) n -
      (T : Set ℕ).indicator (fun _ => (1 : ℝ)) n) →
  (∀ n, {i | a i n ≠ 0 ∨ b i n ≠ 0}.Finite ∧
    ((({i | a i n ≠ 0 ∨ b i n ≠ 0} : Set ℕ).ncard : ℝ) < K)) →
    spanClosure 2 a = (spanClosure 2 b)ᗮ →
    letI : CompleteSpace (spanClosure 2 b) := (closed_span 2 b).completeSpace_coe
    let T := (spanClosure 2 b).starProjection
    let vec (r : ℝ≥0∞) (s : Finset ℕ) (c : ℕ → ℝ) := ∑ i ∈ s, lp.single r i (c i)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s t : Finset ℕ), Disjoint s t → ∀ c : ℕ → ℝ,
      ‖vec p t (T (vec 2 s c))‖ ≤ C * ‖vec p s c‖

/-- General random-cut estimate for contractions on Hilbert space. -/
def H2 : Prop := ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 2 ≤ p), p ≠ ⊤ →
  ∀ T : lp (fun _ : ℕ => ℝ) 2 →L[ℝ] lp (fun _ : ℕ => ℝ) 2, ‖T‖ ≤ 1 →
    let vec (r : ℝ≥0∞) (s : Finset ℕ) (c : ℕ → ℝ) := ∑ i ∈ s, lp.single r i (c i)
    (∃ C : ℝ, 0 ≤ C ∧ ∀ (s t : Finset ℕ), Disjoint s t → ∀ c : ℕ → ℝ,
      ‖vec p t (T (vec 2 s c))‖ ≤ C * ‖vec p s c‖) →
    ∃ C : ℝ, ∀ x, ‖lp.linearMapOfLE ℝ _ hp (T x)‖ ≤ C * ‖lp.linearMapOfLE ℝ _ hp x‖

set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → type_of% @OMA.S_mo_104683.main := by
  intro h₁ h₂ K hK
  obtain ⟨p,hp1,hp,hfin,h⟩ := h₁ K hK
  letI := hp1
  refine ⟨p,hp1,hp.ne',?_⟩
  intro a b hs hn hab
  letI : CompleteSpace (spanClosure 2 b) := (closed_span 2 b).completeSpace_coe
  let T := (spanClosure 2 b).starProjection
  apply bounded_projection_suffices hp.le hfin a b T
  · exact (spanClosure 2 b).starProjection_apply_mem
  · intro x
    rw [hab]
    exact Submodule.sub_starProjection_mem_orthogonal _
  · exact h₂ p hp.le hfin T (spanClosure 2 b).starProjection_norm_le (h a b hs hn hab)

end OMA.R_mo_104683_R1
