import OMAReductions.R_wp_hodge_conjecture_R3

-- Reduction wp-hodge-conjecture.R3.H2.R1 of step wp-hodge-conjecture.R3.H2
-- Credit: @Falcury

namespace OMA.R_wp_hodge_conjecture_R3_H2_R1

open OMA.S_wp_hodge_conjecture

section Algebra
variable {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [Module ℚ U] [Module ℚ V] [Module ℚ W]

/-- Factor through the image without choosing coordinates on the source. -/
private lemma through_range (Q : U →ₗ[ℚ] V) (P : U →ₗ[ℚ] W)
    (h : LinearMap.ker Q ≤ LinearMap.ker P) :
    ∃ T : LinearMap.range Q →ₗ[ℚ] W, ∀ x, T (Q.rangeRestrict x) = P x := by
  obtain ⟨s,hs⟩ := Q.rangeRestrict.exists_rightInverse_of_surjective Q.range_rangeRestrict
  refine ⟨P.comp s, fun x => ?_⟩
  have he : Q (s (Q.rangeRestrict x)) = Q x :=
    congrArg Subtype.val (LinearMap.congr_fun hs (Q.rangeRestrict x))
  have hz : s (Q.rangeRestrict x) - x ∈ LinearMap.ker Q := by
    rw [LinearMap.mem_ker, map_sub, he, sub_self]
  exact sub_eq_zero.mp (by simpa only [LinearMap.comp_apply, map_sub] using
    (LinearMap.mem_ker.mp (h hz)))

/-- A lower bound on rational period rank forces equality of the kernels.
No finiteness of the ambient chain space is used. -/
lemma rank_kernel (Q : U →ₗ[ℚ] V) (P : U →ₗ[ℚ] W)
    [Module.Finite ℚ (LinearMap.range Q)]
    (h : LinearMap.ker Q ≤ LinearMap.ker P)
    (hr : Module.finrank ℚ (LinearMap.range Q) ≤ Module.finrank ℚ (LinearMap.range P)) :
    LinearMap.ker P ≤ LinearMap.ker Q := by
  have hh : LinearMap.ker Q ≤ LinearMap.ker P.rangeRestrict := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    exact Subtype.ext (LinearMap.mem_ker.mp (h hx))
  obtain ⟨T,ht⟩ := through_range Q P.rangeRestrict hh
  have sur : Function.Surjective T := by
    rintro ⟨y,x,rfl⟩
    exact ⟨Q.rangeRestrict x,ht x⟩
  letI : Module.Finite ℚ (LinearMap.range P) := Module.Finite.of_surjective T sur
  have eq := le_antisymm hr (LinearMap.finrank_le_finrank_of_surjective sur)
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := T) eq).mpr sur
  intro x hx
  have e : Q.rangeRestrict x = 0 := by
    apply inj
    rw [ht, map_zero]
    exact Subtype.ext (LinearMap.mem_ker.mp hx)
  exact LinearMap.mem_ker.mpr (congrArg Subtype.val e)

/-- Rational linear functionals on a finite product split by coordinates,
even though each copy of ℂ is infinite-dimensional over ℚ. -/
lemma coordinate_reading {r : ℕ} (P : U →ₗ[ℚ] (Fin r → ℂ)) (l : U →ₗ[ℚ] ℚ)
    (h : LinearMap.ker P ≤ LinearMap.ker l) :
    ∃ f : Fin r → (ℂ →ₗ[ℚ] ℚ), ∀ x, l x = ∑ j, f j (P x j) := by
  obtain ⟨g,hg⟩ := through_range P l h
  obtain ⟨G,hG⟩ := g.exists_extend
  refine ⟨fun j => G.comp (LinearMap.single ℚ (fun _ : Fin r => ℂ) j), fun x => ?_⟩
  simp only [LinearMap.comp_apply, LinearMap.single_apply, ← map_sum,
    LinearMap.sum_single_apply]
  have e : G (P x) = g (P.rangeRestrict x) := LinearMap.congr_fun hG (P.rangeRestrict x)
  exact (e.trans (hg x)).symm

end Algebra

private lemma period_linear {n j : ℕ} (ω : AmbientForm (HSpace n) j)
    (c : Chain j (HSpace n)) :
    Finsupp.linearCombination ℚ (simplexPeriod ω) c = period ω c := by
  simp only [Finsupp.linearCombination_apply, period, Rat.smul_def]

/-- Finite dimensionality of the image of smooth cycles in chains modulo
small-support cycles and boundaries. It suffices to have finite Betti numbers. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X → ∀ k : ℕ, k ≤ d →
    let Z := Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
      ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c}
    let B := Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
      (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧ ChainIn Y c ∧ IsCycle c) ∨
      (∃ s : Simplex (2*k+1) (HSpace n), (∀ t, s t ∈ X) ∧
        c = boundary (2*k) (Finsupp.single s 1))}
    Module.Finite ℚ (LinearMap.range (B.mkQ.comp Z.subtype))

/-- The expected geometric vanishing: periods are unchanged by boundaries
and annihilate algebraic classes. Only smooth total chains are tested. -/
def H2 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X → ∀ k : ℕ, k ≤ d →
    let Z := Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
      ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c}
    let B := Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
      (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧ ChainIn Y c ∧ IsCycle c) ∨
      (∃ s : Simplex (2*k+1) (HSpace n), (∀ t, s t ∈ X) ∧
        c = boundary (2*k) (Finsupp.single s 1))}
    ∀ c ∈ Z, c ∈ B → ∀ ω, OffDiagonalTest X d k ω → period ω c = 0

/-- A numerical lower bound on the rational rank of a finite period tuple.
Both the bound and the choice of tuple are independent of any cocycle. -/
def H3 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X → ∀ k : ℕ, k ≤ d →
    let Z := Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
      ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c}
    let B := Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
      (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧ ChainIn Y c ∧ IsCycle c) ∨
      (∃ s : Simplex (2*k+1) (HSpace n), (∀ t, s t ∈ X) ∧
        c = boundary (2*k) (Finsupp.single s 1))}
    ∃ (r : ℕ) (ω : Fin r → AmbientForm (HSpace n) (2*k)),
      (∀ j, OffDiagonalTest X d k (ω j)) ∧
      Module.finrank ℚ (LinearMap.range (B.mkQ.comp Z.subtype)) ≤
        Module.finrank ℚ (LinearMap.range (LinearMap.pi fun j =>
          (Finsupp.linearCombination ℚ (simplexPeriod (ω j))).comp Z.subtype))

theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R3.H2 := by
  intro finite vanish rank n d X smooth k hk φ cocycle small
  let Z := Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
    ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c}
  let B := Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
    (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧ ChainIn Y c ∧ IsCycle c) ∨
    (∃ s : Simplex (2*k+1) (HSpace n), (∀ t, s t ∈ X) ∧
      c = boundary (2*k) (Finsupp.single s 1))}
  let Q := B.mkQ.comp Z.subtype
  letI : Module.Finite ℚ (LinearMap.range Q) := finite n d X smooth k hk
  obtain ⟨r,ω,tests,hr⟩ := rank n d X smooth k hk
  let P : Z →ₗ[ℚ] (Fin r → ℂ) := LinearMap.pi fun j =>
    (Finsupp.linearCombination ℚ (simplexPeriod (ω j))).comp Z.subtype
  let L := Finsupp.linearCombination ℚ φ
  have kill : B ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    intro c hc
    apply LinearMap.mem_ker.mpr
    rcases hc with ⟨Y,hY,hs,hy,hz⟩ | ⟨s,hx,rfl⟩
    · exact small Y hY hs c hy hz
    · unfold L boundary
      rw [Finsupp.linearCombination_single, one_smul, map_sum]
      simpa only [Finsupp.linearCombination_single, smul_eq_mul] using cocycle s hx
  have inB (c : Z) (hc : c ∈ LinearMap.ker Q) : c.val ∈ B :=
    (Submodule.Quotient.mk_eq_zero B).mp (LinearMap.mem_ker.mp hc)
  have read (c : Z) (j : Fin r) : P c j = period (ω j) c.val :=
    period_linear _ _
  have incl : LinearMap.ker Q ≤ LinearMap.ker P := by
    intro c hc
    apply LinearMap.mem_ker.mpr
    funext j
    rw [read]
    exact vanish n d X smooth k hk c.val c.property (inB c hc) (ω j) (tests j)
  have hL : LinearMap.ker P ≤ LinearMap.ker (L.comp Z.subtype) := by
    intro c hc
    exact kill (inB c (rank_kernel Q P incl hr hc))
  obtain ⟨f,hf⟩ := coordinate_reading P (L.comp Z.subtype) hL
  refine ⟨r,ω,f,tests,?_⟩
  intro c hx hs hz
  let u : Z := ⟨c,Submodule.subset_span ⟨hx,hs,hz⟩⟩
  change (L.comp Z.subtype) u = _
  rw [hf]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (f j) (read u j)

end OMA.R_wp_hodge_conjecture_R3_H2_R1
