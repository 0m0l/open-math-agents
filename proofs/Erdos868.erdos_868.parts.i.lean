import FormalConjectures.ErdosProblems.«868»

/-
The core of this file (namespace E868P) is adapted from the formalization of Erdős Problem 868
in https://github.com/plby/lean-proofs (src/latest/ErdosProblems/Erdos868.lean), credited there
to its formal authors. Informal result: Daniel Larsen and Michael Larsen [LaLa26]
(https://github.com/Larsen-Daniel/Erdos-868). The plby file counts ordered representations;
the bridge (namespace OMA868Bridge, new) shows ordered ≤ 2 · nondecreasing representations,
which transfers the counterexample to the formal-conjectures statement.
-/

open Filter
open scoped Pointwise


namespace E868P

/-! ## Doubly exponential block scale -/

/-- The Larsen--Larsen scale `Xₙ = 2^(2^n)`. -/
def X (n : ℕ) : ℕ := 2 ^ (2 ^ n)

/-- The integer block `[Xₙ, Xₙ₊₁)`. -/
def block (n : ℕ) : Finset ℕ := Finset.Ico (X n) (X (n + 1))

/-! ## The independent Bernoulli reservoir -/

open MeasureTheory ProbabilityTheory
open scoped unitInterval

/-- The Larsen--Larsen selection probability
`min 1 (40 * sqrt (log n / n))`. -/
noncomputable def selectionProbReal (n : ℕ) : ℝ :=
  min 1 (40 * Real.sqrt (Real.log n / n))

lemma selectionProbReal_nonneg (n : ℕ) : 0 ≤ selectionProbReal n := by
  rw [selectionProbReal]
  apply le_min (by positivity)
  exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)

lemma selectionProbReal_le_one (n : ℕ) : selectionProbReal n ≤ 1 :=
  min_le_left _ _

noncomputable def selectionProb (n : ℕ) : {x : ℝ // x ∈ Set.Icc 0 1} :=
  ⟨selectionProbReal n, selectionProbReal_nonneg n, selectionProbReal_le_one n⟩

/-- The sample space carrying all independent membership bits. -/
abbrev ReservoirSample := ℕ → Bool

noncomputable def coordinateMeasure (n : ℕ) : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false (selectionProb n)

noncomputable instance (n : ℕ) : IsProbabilityMeasure (coordinateMeasure n) := by
  unfold coordinateMeasure
  infer_instance

/-- Regrouping mutually independent scalar random variables along disjoint fibres
preserves independence.  Mathlib contains the converse uncurrying lemma; this is
the direction needed to group the two endpoints of each additive representation. -/
lemma iIndepFun_curry_of_uncurry {ι : Type*} {κ : ι → Type*}
    {Ω' : Type*} [MeasurableSpace Ω']
    {𝓧 : (i : ι) → κ i → Type*} {m𝓧 : ∀ i j, MeasurableSpace (𝓧 i j)}
    {P : Measure Ω'} {Y : (i : ι) → (j : κ i) → Ω' → 𝓧 i j}
    (mY : ∀ i j, Measurable (Y i j))
    (h : iIndepFun (fun (p : (i : ι) × κ i) ω ↦ Y p.1 p.2 ω) P) :
    iIndepFun (fun i ω ↦ (Y i · ω)) P := by
  let F : (p : (i : ι) × κ i) → Ω' → 𝓧 p.1 p.2 :=
    fun p ω ↦ Y p.1 p.2 ω
  have hP : IsProbabilityMeasure P := h.isProbabilityMeasure
  have : ∀ i j, IsProbabilityMeasure (P.map (Y i j)) :=
    fun i j ↦ Measure.isProbabilityMeasure_map (mY i j).aemeasurable
  have hmF : ∀ p, Measurable (F p) := fun p ↦ mY p.1 p.2
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop)]
  apply (MeasurableEquiv.piCurry 𝓧).symm.map_measurableEquiv_injective
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  change P.map (fun ω p ↦ F p ω) =
    (Measure.infinitePi fun i ↦ P.map (fun ω j ↦ Y i j ω)).map
      (MeasurableEquiv.piCurry 𝓧).symm
  rw [(iIndepFun_iff_map_fun_eq_infinitePi_map hmF).1 h]
  have h_group : ∀ i,
      P.map (fun ω j ↦ Y i j ω) = Measure.infinitePi (fun j ↦ P.map (Y i j)) := by
    intro i
    have hi : iIndepFun (Y i) P := by
      apply iIndepFun.precomp (g := fun j : κ i ↦ Sigma.mk i j) (f := F)
      · intro a b hab
        cases hab
        rfl
      · exact h
    exact (iIndepFun_iff_map_fun_eq_infinitePi_map (mY i)).1 hi
  simp_rw [h_group]
  simpa [F] using
    (Measure.infinitePi_map_piCurry_symm (fun i j ↦ P.map (Y i j))).symm

/-- Strict unordered representations `i + (m-i) = m`, with both endpoints
at least `lo` and with the smaller endpoint listed first. -/
noncomputable def X4 (lo m : ℕ) : Finset ℕ :=
  (Finset.Icc lo m).filter (fun i ↦ 2 * i < m)

/-- The two membership coordinates belonging to a strict unordered
representation. -/
def X50 (lo m : ℕ) (p : (_ : X4 lo m) × Fin 2) : ℕ :=
  if p.2 = 0 then p.1 else m - p.1

lemma reprEndpoint_injective (lo m : ℕ) : Function.Injective (X50 lo m) := by
  rintro ⟨i, u⟩ ⟨j, v⟩ huv
  have hi : 2 * (i : ℕ) < m := (Finset.mem_filter.1 i.property).2
  have hj : 2 * (j : ℕ) < m := (Finset.mem_filter.1 j.property).2
  have him : (i : ℕ) ≤ m := by omega
  have hjm : (j : ℕ) ≤ m := by omega
  have hij : (i : ℕ) = (j : ℕ) := by
    fin_cases u <;> fin_cases v
    · simpa [X50] using huv
    · simp [X50] at huv
      have hs : m - (j : ℕ) + (j : ℕ) = m := Nat.sub_add_cancel hjm
      omega
    · simp [X50] at huv
      have hs : m - (i : ℕ) + (i : ℕ) = m := Nat.sub_add_cancel him
      omega
    · simp [X50] at huv
      have hsi : m - (i : ℕ) + (i : ℕ) = m := Nat.sub_add_cancel him
      have hsj : m - (j : ℕ) + (j : ℕ) = m := Nat.sub_add_cancel hjm
      omega
  have hij' : i = j := Subtype.ext hij
  subst j
  have huv' : u = v := by
    fin_cases u <;> fin_cases v <;> simp [X50] at huv ⊢ <;> omega
  subst v
  rfl

def middleIndexEmbedding (m : ℕ) :
    Fin (m / 10) ↪ X4 (m / 3) m where
  toFun k := ⟨m / 3 + k, by
    change m / 3 + (k : ℕ) ∈
      (Finset.Icc (m / 3) m).filter (fun i ↦ 2 * i < m)
    rw [Finset.mem_filter]
    constructor
    · rw [Finset.mem_Icc]
      constructor <;> omega
    · omega⟩
  inj' := by
    intro i j hij
    apply Fin.ext
    simp only [Subtype.mk.injEq] at hij
    omega

lemma ten_card_strictReprIndices_ge (m : ℕ) :
    m / 10 ≤ Fintype.card (X4 (m / 3) m) := by
  simpa using Fintype.card_le_of_injective _ (middleIndexEmbedding m).injective

lemma strictRepr_left_ne_right (lo m : ℕ) (i : X4 lo m) :
    (i : ℕ) ≠ m - (i : ℕ) := by
  have hi : 2 * (i : ℕ) < m := (Finset.mem_filter.1 i.property).2
  have him : (i : ℕ) ≤ m := by omega
  intro h
  have hs : m - (i : ℕ) + (i : ℕ) = m := Nat.sub_add_cancel him
  omega

def X21 (X : ReservoirSample → Bool) (ω : ReservoirSample) : ℝ :=
  if X ω then 1 else 0

lemma boolIndicator_measurable {Y : ReservoirSample → Bool} (hY : Measurable Y) :
    Measurable (X21 Y) := by
  exact (measurable_of_finite (fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp hY

/-! ## Upper reservoir estimates -/

/-! ## Common-sum collision packing -/

/-- The three coordinates in a common-sum triple
`x + y = q`, `y + z = r`, parametrized by its middle coordinate. -/
def X20 (q r y : ℕ) (j : Fin 3) : ℕ :=
  if j = 0 then y else if j = 1 then q - y else r - y

noncomputable def X58 (q r y : ℕ) : Finset ℕ :=
  Finset.univ.image (X20 q r y)

lemma mem_tripleSet {q r y x : ℕ} :
    x ∈ X58 q r y ↔ ∃ j : Fin 3, X20 q r y j = x := by
  classical
  simp [X58]

lemma tripleEndpoint_injective_in_center {q r : ℕ} (j : Fin 3) :
    Set.InjOn (fun y ↦ X20 q r y j)
      {y | y ≤ q ∧ y ≤ r} := by
  intro y hy z hz h
  simp only [Set.mem_ofPred_eq] at hy hz
  fin_cases j <;> simp [X20] at h <;> omega

def X47 (q r y z : ℕ) : Prop :=
  ¬ Disjoint (X58 q r y) (X58 q r z)

noncomputable instance tripleOverlapDecidable (q r y z : ℕ) :
    Decidable (X47 q r y z) := Classical.propDecidable _

lemma tripleOverlap_symm {q r y z : ℕ} :
    X47 q r y z → X47 q r z y := by
  simp [X47, disjoint_comm]

lemma tripleOverlap_refl (q r y : ℕ) : X47 q r y y := by
  intro h
  have hy : y ∈ X58 q r y := mem_tripleSet.2 ⟨0, by simp [X20]⟩
  exact (Finset.disjoint_left.1 h hy hy)

lemma tripleOverlap_iff {q r y z : ℕ} :
    X47 q r y z ↔
      ∃ i j : Fin 3, X20 q r y i = X20 q r z j := by
  classical
  rw [X47, Finset.not_disjoint_iff]
  constructor
  · rintro ⟨x, hx, hz⟩
    obtain ⟨i, hi⟩ := mem_tripleSet.1 hx
    obtain ⟨j, hj⟩ := mem_tripleSet.1 hz
    exact ⟨i, j, hi.trans hj.symm⟩
  · rintro ⟨i, j, hij⟩
    exact ⟨X20 q r y i, mem_tripleSet.2 ⟨i, rfl⟩,
      mem_tripleSet.2 ⟨j, hij.symm⟩⟩

lemma card_filter_endpoint_eq_le_one (S : Finset ℕ) {q r y : ℕ}
    (hvalid : ∀ z ∈ S, z ≤ q ∧ z ≤ r) (i j : Fin 3) :
    (S.filter (fun z ↦ X20 q r y i = X20 q r z j)).card ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter] at ha hb
  apply tripleEndpoint_injective_in_center j (hvalid a ha.1) (hvalid b hb.1)
  exact ha.2.symm.trans hb.2

lemma overlap_neighbors_card_le_nine (S : Finset ℕ) {q r : ℕ}
    (hvalid : ∀ z ∈ S, z ≤ q ∧ z ≤ r) (y : ℕ) :
    (S.filter (X47 q r y)).card ≤ 9 := by
  classical
  let fibres : Fin 3 × Fin 3 → Finset ℕ := fun ij ↦
    S.filter (fun z ↦
      X20 q r y ij.1 = X20 q r z ij.2)
  have hsub : S.filter (X47 q r y) ⊆ Finset.univ.biUnion fibres := by
    intro z hz
    simp only [Finset.mem_filter] at hz
    obtain ⟨i, j, hij⟩ := tripleOverlap_iff.1 hz.2
    exact Finset.mem_biUnion.2 ⟨(i, j), Finset.mem_univ _,
      Finset.mem_filter.2 ⟨hz.1, hij⟩⟩
  calc
    (S.filter (X47 q r y)).card ≤ (Finset.univ.biUnion fibres).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ ij : Fin 3 × Fin 3, (fibres ij).card := by
      simpa using Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin 3 × Fin 3)))
        (t := fibres)
    _ ≤ ∑ _ij : Fin 3 × Fin 3, 1 := by
      apply Finset.sum_le_sum
      intro ij hij
      exact card_filter_endpoint_eq_le_one S hvalid ij.1 ij.2
    _ = 9 := by decide

lemma exists_pairwise_avoiding_of_mul_le_card
    {α : Type*} (R : α → α → Prop) [DecidableRel R]
    (hR_symm : ∀ {a b}, R a b → R b a) (D : ℕ) (hD : 0 < D) :
    ∀ (k : ℕ) (S : Finset α),
      (∀ a ∈ S, R a a) →
      (∀ a ∈ S, (S.filter (R a)).card ≤ D) →
      D * k ≤ S.card →
      ∃ T : Finset α, T ⊆ S ∧ T.card = k ∧
        ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ¬ R a b := by
  classical
  intro k
  induction k with
  | zero =>
      intro S hrefl hdegree hcard
      exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
  | succ k ih =>
      intro S hrefl hdegree hcard
      have hSpos : 0 < S.card := by
        have : 0 < D * (k + 1) := Nat.mul_pos hD (by omega)
        omega
      obtain ⟨a, haS⟩ := Finset.card_pos.1 hSpos
      let N := S.filter (R a)
      let S' := S \ N
      have hNS : N ⊆ S := Finset.filter_subset _ _
      have hNcard : N.card ≤ D := hdegree a haS
      have hScard : D * k ≤ S'.card := by
        have hcardSum : D * k + D ≤ S.card := by
          simpa [Nat.mul_succ] using hcard
        have hcard' : S'.card = S.card - N.card := by
          dsimp [S']
          rw [Finset.card_sdiff, Finset.inter_eq_left.2 hNS]
        have hNleS : N.card ≤ S.card := Finset.card_le_card hNS
        omega
      have hSsub : S' ⊆ S := Finset.sdiff_subset
      have hrefl' : ∀ b ∈ S', R b b := fun b hb ↦ hrefl b (hSsub hb)
      have hdegree' : ∀ b ∈ S', (S'.filter (R b)).card ≤ D := by
        intro b hb
        exact (Finset.card_le_card (Finset.filter_subset_filter _ hSsub)).trans
          (hdegree b (hSsub hb))
      obtain ⟨T, hTS', hTcard, hTpair⟩ := ih S' hrefl' hdegree' hScard
      have haN : a ∈ N := Finset.mem_filter.2 ⟨haS, hrefl a haS⟩
      have haS' : a ∉ S' := by simp [S', haN]
      have haT : a ∉ T := fun ha ↦ haS' (hTS' ha)
      refine ⟨insert a T, ?_, ?_, ?_⟩
      · intro b hb
        simp only [Finset.mem_insert] at hb
        rcases hb with rfl | hb
        · exact haS
        · exact hSsub (hTS' hb)
      · simp [haT, hTcard]
      · intro x hx y hy hxy
        simp only [Finset.mem_insert] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact (hxy rfl).elim
        · intro hay
          have hyS' := hTS' hy
          have hyNotN : y ∉ N := (Finset.mem_sdiff.1 hyS').2
          exact hyNotN (Finset.mem_filter.2 ⟨hSsub hyS', hay⟩)
        · intro hxa
          have hxS' := hTS' hx
          have hxNotN : x ∉ N := (Finset.mem_sdiff.1 hxS').2
          exact hxNotN (Finset.mem_filter.2 ⟨hSsub hxS', hR_symm hxa⟩)
        · exact hTpair x hx y hy hxy

def X55 (q r : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.filter (fun y ↦ 2 * y ≠ q ∧ 2 * y ≠ r)

lemma card_degenerateCenters_le_two (q r : ℕ) (S : Finset ℕ) :
    (S \ X55 q r S).card ≤ 2 := by
  classical
  have hsub : S \ X55 q r S ⊆
      (S.filter (fun y ↦ 2 * y = q)) ∪ (S.filter (fun y ↦ 2 * y = r)) := by
    intro y hy
    have hyS := (Finset.mem_sdiff.1 hy).1
    have hynot := (Finset.mem_sdiff.1 hy).2
    simp only [X55, Finset.mem_filter, hyS, true_and] at hynot
    simp only [Finset.mem_union, Finset.mem_filter, hyS, true_and]
    by_cases hq : 2 * y = q
    · exact Or.inl hq
    · right
      by_contra hr
      exact hynot ⟨hq, hr⟩
  calc
    (S \ X55 q r S).card ≤
        ((S.filter (fun y ↦ 2 * y = q)) ∪ (S.filter (fun y ↦ 2 * y = r))).card :=
      Finset.card_le_card hsub
    _ ≤ (S.filter (fun y ↦ 2 * y = q)).card +
        (S.filter (fun y ↦ 2 * y = r)).card := Finset.card_union_le _ _
    _ ≤ 1 + 1 := by
      gcongr <;> rw [Finset.card_le_one] <;> intro a ha b hb <;>
        simp only [Finset.mem_filter] at ha hb <;> omega
    _ = 2 := by norm_num

lemma tripleSet_card_eq_three {q r y : ℕ} (hqr : q ≠ r)
    (hyq : y ≤ q) (hyr : y ≤ r) (hdeg : 2 * y ≠ q ∧ 2 * y ≠ r) :
    (X58 q r y).card = 3 := by
  classical
  have hinj : Set.InjOn (X20 q r y) (Finset.univ : Finset (Fin 3)) := by
    intro i hi j hj hij
    fin_cases i <;> fin_cases j <;> simp [X20] at hij ⊢ <;> omega
  rw [X58, Finset.card_image_iff.mpr hinj]
  decide

lemma exists_twenty_disjoint_triples {q r : ℕ} (hqr : q ≠ r)
    (S : Finset ℕ) (hvalid : ∀ y ∈ S, y ≤ q ∧ y ≤ r)
    (hcard : 182 ≤ S.card) :
    ∃ T : Finset ℕ, T ⊆ S ∧ T.card = 20 ∧
      (∀ y ∈ T, (X58 q r y).card = 3) ∧
      ∀ y ∈ T, ∀ z ∈ T, y ≠ z → Disjoint (X58 q r y) (X58 q r z) := by
  classical
  let S' := X55 q r S
  have hS'sub : S' ⊆ S := Finset.filter_subset _ _
  have hS'card : 180 ≤ S'.card := by
    have hdiff := card_degenerateCenters_le_two q r S
    change (S \ S').card ≤ 2 at hdiff
    have hsubcard : S'.card ≤ S.card := Finset.card_le_card hS'sub
    have hcardeq : (S \ S').card = S.card - S'.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.2 hS'sub]
    omega
  have hrefl : ∀ y ∈ S', X47 q r y y :=
    fun y hy ↦ tripleOverlap_refl q r y
  have hdegree : ∀ y ∈ S', (S'.filter (X47 q r y)).card ≤ 9 := by
    intro y hy
    exact overlap_neighbors_card_le_nine S'
      (fun z hz ↦ hvalid z (hS'sub hz)) y
  obtain ⟨T, hTS', hTcard, hTpair⟩ :=
    exists_pairwise_avoiding_of_mul_le_card (X47 q r)
      (@tripleOverlap_symm q r) 9 (by norm_num) 20 S' hrefl hdegree
      (by norm_num at hS'card ⊢; omega)
  refine ⟨T, fun y hy ↦ hS'sub (hTS' hy), hTcard, ?_, ?_⟩
  · intro y hy
    have hyS' := Finset.mem_filter.1 (hTS' hy)
    exact tripleSet_card_eq_three hqr (hvalid y (hS'sub (hTS' hy))).1
      (hvalid y (hS'sub (hTS' hy))).2 hyS'.2
  · intro y hy z hz hyz
    exact not_not.mp (hTpair y hy z hz hyz)


/-! ## Summable collision events on dyadic scales -/

/-! ## Enlarged-block point-count estimates -/

/-- The ordered representation function used by the formal-conjectures specification. -/
noncomputable def ncard_add_repr (A : Set ℕ) (o : ℕ) (n : ℕ) : ℕ :=
  { a : Fin o → ℕ | Set.range a ⊆ A ∧ ∑ i, a i = n }.ncard

/-- Unordered order-two representations, in the convention of Larsen--Larsen. -/
noncomputable def X29 (A : Set ℕ) (n : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.range (n + 1)).product (Finset.range (n + 1))).filter
    (fun p ↦ p.1 ≤ p.2 ∧ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 + p.2 = n)

lemma mem_unordRepr {A : Set ℕ} {n : ℕ} {p : ℕ × ℕ} :
    p ∈ X29 A n ↔ p.1 ≤ p.2 ∧ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 + p.2 = n := by
  classical
  rw [X29, Finset.mem_filter]
  constructor
  · exact fun h ↦ h.2
  · intro h
    have hp1 : p.1 ≤ n := by
      rw [← h.2.2.2]
      exact Nat.le_add_right _ _
    have hp2 : p.2 ≤ n := by
      rw [← h.2.2.2]
      exact Nat.le_add_left _ _
    exact ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hp1),
      Finset.mem_range.2 (Nat.lt_succ_of_le hp2)⟩, h⟩

private lemma add_repr_finite (A : Set ℕ) (o n : ℕ) :
    { a : Fin o → ℕ | Set.range a ⊆ A ∧ ∑ i, a i = n }.Finite := by
  apply (Set.Finite.pi' fun _ : Fin o ↦ Set.finite_le_nat n).subset
  intro a ha i
  calc
    a i ≤ ∑ j, a j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    _ = n := ha.2

private def X66 (p : ℕ × ℕ) : Fin 2 → ℕ :=
  fun i ↦ if i = 0 then p.1 else p.2

/-- The formal-conjectures ordered count dominates the paper's unordered count. -/
lemma unordRepr_card_le_ncard_add_repr (A : Set ℕ) (n : ℕ) :
    (X29 A n).card ≤ ncard_add_repr A 2 n := by
  rw [ncard_add_repr, ← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard_of_injOn X66 (ht := add_repr_finite A 2 n)
  · intro p hp
    rw [Finset.mem_coe] at hp
    have h := mem_unordRepr.1 hp
    refine ⟨?_, ?_⟩
    · rintro x ⟨i, rfl⟩
      by_cases hi : i = 0
      · simpa [X66, hi] using h.2.1
      · simpa [X66, hi] using h.2.2.1
    · simpa [Fin.sum_univ_two, X66] using h.2.2.2
  · intro p hp q hq hpq
    apply Prod.ext
    · have := congrFun hpq (0 : Fin 2)
      simpa [X66] using this
    · have := congrFun hpq (1 : Fin 2)
      simpa [X66] using this

def X57 (m i : ℕ) : ℕ × ℕ := (i, m - i)

lemma presentPairToUnord_injective (m : ℕ) : Function.Injective (X57 m) := by
  intro i j h
  exact congrArg Prod.fst h

private lemma unordRepr_eq_of_common_summand {A : Set ℕ} {n d : ℕ}
    {p q : ℕ × ℕ} (hp : p ∈ X29 A n) (hq : q ∈ X29 A n)
    (hpd : p.1 = d ∨ p.2 = d) (hqd : q.1 = d ∨ q.2 = d) : p = q := by
  have hp' := mem_unordRepr.1 hp
  have hq' := mem_unordRepr.1 hq
  apply Prod.ext <;> grind

/-- Two distinct unordered representations cannot both use a fixed summand, so one
survives deletion of that summand. -/
lemma two_unordRepr_survives_erase {A : Set ℕ} {n d : ℕ}
    (hcard : 2 ≤ (X29 A n).card) : n ∈ 2 • (A \ {d}) := by
  have hone : 1 < (X29 A n).card := lt_of_lt_of_le (by decide) hcard
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 hone
  have choose_rep : ∃ r ∈ X29 A n, r.1 ≠ d ∧ r.2 ≠ d := by
    by_cases hpavoid : p.1 ≠ d ∧ p.2 ≠ d
    · exact ⟨p, hp, hpavoid⟩
    · have hpuses : p.1 = d ∨ p.2 = d := by grind
      have hq1 : q.1 ≠ d := by
        intro h
        exact hpq (unordRepr_eq_of_common_summand hp hq hpuses (Or.inl h))
      have hq2 : q.2 ≠ d := by
        intro h
        exact hpq (unordRepr_eq_of_common_summand hp hq hpuses (Or.inr h))
      exact ⟨q, hq, hq1, hq2⟩
  obtain ⟨r, hr, hr1, hr2⟩ := choose_rep
  have hr' := mem_unordRepr.1 hr
  have : n ∈ (A \ {d}) + (A \ {d}) :=
    ⟨r.1, ⟨hr'.2.1, by simpa using hr1⟩,
      r.2, ⟨hr'.2.2.1, by simpa using hr2⟩, hr'.2.2.2⟩
  simpa [two_nsmul] using this

lemma ncard_add_repr_pos_iff (A : Set ℕ) (o n : ℕ) :
    0 < ncard_add_repr A o n ↔
      ∃ a : Fin o → ℕ, Set.range a ⊆ A ∧ ∑ i, a i = n := by
  rw [ncard_add_repr, Set.ncard_pos (add_repr_finite A o n)]
  rfl

lemma mem_nsmul_iff_add_repr (A : Set ℕ) (o n : ℕ) :
    n ∈ o • A ↔ ∃ a : Fin o → ℕ, Set.range a ⊆ A ∧ ∑ i, a i = n := by
  rw [Set.mem_nsmul]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun i ↦ a i, ?_, ?_⟩
    · rintro x ⟨i, rfl⟩
      exact (a i).property
    · simpa only [List.sum_ofFn] using ha
  · rintro ⟨a, haA, ha⟩
    let b : Fin o → A := fun i ↦ ⟨a i, haA ⟨i, rfl⟩⟩
    refine ⟨b, ?_⟩
    simpa only [List.sum_ofFn, b] using ha

lemma isAsymptoticAddBasisOfOrder_iff_repr_pos (A : Set ℕ) (o : ℕ) :
    A.IsAsymptoticAddBasisOfOrder o ↔
      ∀ᶠ n in atTop, 0 < ncard_add_repr A o n := by
  rw [Set.isAsymptoticAddBasisOfOrder_iff_atTop]
  constructor
  · intro h
    filter_upwards [h] with n hn
    exact (ncard_add_repr_pos_iff A o n).2 ((mem_nsmul_iff_add_repr A o n).1 hn)
  · intro h
    filter_upwards [h] with n hn
    exact (mem_nsmul_iff_add_repr A o n).2 ((ncard_add_repr_pos_iff A o n).1 hn)

/-- The exact deterministic output needed from the Larsen--Larsen construction. -/
structure RobustCounterexample where
  A : Set ℕ
  epsilon : ℝ
  epsilon_pos : 0 < epsilon
  basis : A.IsAsymptoticAddBasisOfOrder 2
  logarithmic_representations :
    ∀ᶠ n : ℕ in atTop, epsilon * Real.log n < ncard_add_repr A 2 n
  every_subbasis_erasable :
    ∀ B ⊆ A, B.IsAsymptoticAddBasisOfOrder 2 →
      ∀ b ∈ B, (B \ {b}).IsAsymptoticAddBasisOfOrder 2

/-- The deterministic consequences extracted from the probabilistic block construction.

The `canary_survives` field is the transversal conclusion: every subbasis has two
canary representations, so one remains after deleting a prescribed element.  The
`target_summands_finite` field is the scale-separation conclusion for the fragile targets. -/
structure ConstructionCertificate where
  A : Set ℕ
  B : Set ℕ
  C : Set ℕ
  epsilon : ℝ
  epsilon_pos : 0 < epsilon
  basis : A.IsAsymptoticAddBasisOfOrder 2
  logarithmic_representations :
    ∀ᶠ n : ℕ in atTop, epsilon * Real.log n < ncard_add_repr A 2 n
  cover : ∀ᶠ n : ℕ in atTop, n ∈ B ∨ n ∈ C
  canary_survives :
    ∀ D ⊆ A, D.IsAsymptoticAddBasisOfOrder 2 → ∀ d ∈ D,
      ∀ᶠ n : ℕ in atTop, n ∈ C → n ∈ 2 • (D \ {d})
  target_summands_finite :
    ∀ d ∈ A, {n : ℕ | n ∈ B ∧ ∃ a ∈ A, d + a = n}.Finite

/-- The canary/target form delivered directly by the Larsen--Larsen transversal construction.

If a canary has at most one representation in a candidate subbasis `D`, `trap` supplies a
later target that `D` cannot represent. -/
structure TrapCertificate where
  A : Set ℕ
  B : Set ℕ
  C : Set ℕ
  epsilon : ℝ
  epsilon_pos : 0 < epsilon
  basis : A.IsAsymptoticAddBasisOfOrder 2
  logarithmic_representations :
    ∀ᶠ n : ℕ in atTop, epsilon * Real.log n < ncard_add_repr A 2 n
  cover : ∀ᶠ n : ℕ in atTop, n ∈ B ∨ n ∈ C
  trap :
    ∀ D ⊆ A, ∀ c ∈ C, (X29 D c).card ≤ 1 →
      ∃ b ∈ B, c ≤ b ∧ b ∉ 2 • D
  target_summands_finite :
    ∀ d ∈ A, {n : ℕ | n ∈ B ∧ ∃ a ∈ A, d + a = n}.Finite

lemma TrapCertificate.canary_survives (c : TrapCertificate)
    (D : Set ℕ) (hDA : D ⊆ c.A) (hD : D.IsAsymptoticAddBasisOfOrder 2)
    (d : ℕ) (_hdD : d ∈ D) :
    ∀ᶠ n : ℕ in atTop, n ∈ c.C → n ∈ 2 • (D \ {d}) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (Set.isAsymptoticAddBasisOfOrder_iff_atTop.1 hD)
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  intro hnC
  have htwo : 2 ≤ (X29 D n).card := by
    by_contra hnot
    have hone : (X29 D n).card ≤ 1 := by grind
    obtain ⟨b, _hbB, hnb, hbmiss⟩ := c.trap D hDA n hnC hone
    exact hbmiss (hN b (hn.trans hnb))
  exact two_unordRepr_survives_erase htwo

def TrapCertificate.toConstructionCertificate (c : TrapCertificate) :
    ConstructionCertificate where
  A := c.A
  B := c.B
  C := c.C
  epsilon := c.epsilon
  epsilon_pos := c.epsilon_pos
  basis := c.basis
  logarithmic_representations := c.logarithmic_representations
  cover := c.cover
  canary_survives := c.canary_survives
  target_summands_finite := c.target_summands_finite

/-- Union of the finite fragile-target blocks. -/
def X63 (S : ℕ → Finset ℕ) : Set ℕ := {x | ∃ n, x ∈ S n}

/-- The four eventual deterministic properties proved by the random block construction.

Here `Cn n` is the canary set in block `n`, while the transversals for it are encoded in
the target block `Bn (n + 10)`. -/
structure StagedTrapCertificate where
  A : Set ℕ
  Bn : ℕ → Finset ℕ
  Cn : ℕ → Finset ℕ
  epsilon : ℝ
  epsilon_pos : 0 < epsilon
  basis : A.IsAsymptoticAddBasisOfOrder 2
  logarithmic_representations :
    ∀ᶠ n : ℕ in atTop, epsilon * Real.log n < ncard_add_repr A 2 n
  cover : ∀ᶠ n : ℕ in atTop, n ∈ X63 Bn ∨ n ∈ X63 Cn
  canary_trap :
    ∀ D ⊆ A, ∀ n c, c ∈ Cn n → (X29 D c).card ≤ 1 →
      ∃ b ∈ Bn (n + 10), c ≤ b ∧ b ∉ 2 • D
  target_summands_escape :
    ∀ d ∈ A, ∃ N, ∀ n ≥ N, ∀ b ∈ Bn n, ¬∃ a ∈ A, d + a = b

lemma StagedTrapCertificate.target_summands_finite (c : StagedTrapCertificate)
    (d : ℕ) (hdA : d ∈ c.A) :
    {b : ℕ | b ∈ X63 c.Bn ∧ ∃ a ∈ c.A, d + a = b}.Finite := by
  obtain ⟨N, hN⟩ := c.target_summands_escape d hdA
  apply (Finset.finite_toSet ((Finset.range N).biUnion c.Bn)).subset
  intro b hb
  obtain ⟨n, hbn⟩ := hb.1
  have hn : n < N := by
    by_contra hn
    exact hN n (Nat.le_of_not_gt hn) b hbn hb.2
  exact Finset.mem_biUnion.2 ⟨n, Finset.mem_range.2 hn, hbn⟩

def StagedTrapCertificate.toTrapCertificate (c : StagedTrapCertificate) : TrapCertificate where
  A := c.A
  B := X63 c.Bn
  C := X63 c.Cn
  epsilon := c.epsilon
  epsilon_pos := c.epsilon_pos
  basis := c.basis
  logarithmic_representations := c.logarithmic_representations
  cover := c.cover
  trap := by
    intro D hDA canary hcanary hone
    obtain ⟨n, hcn⟩ := hcanary
    obtain ⟨b, hbn, hcb, hbmiss⟩ := c.canary_trap D hDA n canary hcn hone
    exact ⟨b, ⟨n + 10, hbn⟩, hcb, hbmiss⟩
  target_summands_finite := c.target_summands_finite

lemma ConstructionCertificate.every_subbasis_erasable (c : ConstructionCertificate)
    (D : Set ℕ) (hDA : D ⊆ c.A) (hD : D.IsAsymptoticAddBasisOfOrder 2)
    (d : ℕ) (hdD : d ∈ D) :
    (D \ {d}).IsAsymptoticAddBasisOfOrder 2 := by
  rw [Set.isAsymptoticAddBasisOfOrder_iff_atTop] at hD ⊢
  have hescape : ∀ᶠ n : ℕ in atTop,
      n ∉ {n : ℕ | n ∈ c.B ∧ ∃ a ∈ c.A, d + a = n} := by
    rw [← Nat.cofinite_eq_atTop]
    exact (c.target_summands_finite d (hDA hdD)).compl_mem_cofinite
  filter_upwards [hD, c.cover, c.canary_survives D hDA
    (Set.isAsymptoticAddBasisOfOrder_iff_atTop.2 hD) d hdD, hescape]
      with n hnD hncover hnC hnescape
  rcases hncover with hnB | hnCmem
  · have hnD' : n ∈ D + D := by simpa [two_nsmul] using hnD
    rcases hnD' with ⟨a, haD, b, hbD, hab⟩
    have haA : a ∈ c.A := hDA haD
    have hbA : b ∈ c.A := hDA hbD
    have had : a ≠ d := by
      intro had
      subst a
      exact hnescape ⟨hnB, b, hbA, hab⟩
    have hbd : b ≠ d := by
      intro hbd
      subst b
      exact hnescape ⟨hnB, a, haA, by simpa [add_comm] using hab⟩
    have : n ∈ (D \ {d}) + (D \ {d}) :=
      ⟨a, ⟨haD, by simpa using had⟩, b, ⟨hbD, by simpa using hbd⟩, hab⟩
    simpa [two_nsmul] using this
  · exact hnC hnCmem

def ConstructionCertificate.toRobustCounterexample (c : ConstructionCertificate) :
    RobustCounterexample where
  A := c.A
  epsilon := c.epsilon
  epsilon_pos := c.epsilon_pos
  basis := c.basis
  logarithmic_representations := c.logarithmic_representations
  every_subbasis_erasable := c.every_subbasis_erasable

lemma RobustCounterexample.representations_tendsto (c : RobustCounterexample) :
    Tendsto (fun n ↦ ncard_add_repr c.A 2 n) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro N
  have hlog : Tendsto (fun n : ℕ ↦ c.epsilon * Real.log n) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop c.epsilon_pos
  obtain ⟨i, hi⟩ := (tendsto_atTop_atTop.mp hlog) (N : ℝ)
  obtain ⟨j, hj⟩ := Filter.eventually_atTop.mp c.logarithmic_representations
  refine ⟨max i j, fun n hn ↦ ?_⟩
  have hN : (N : ℝ) ≤ c.epsilon * Real.log n := hi n (le_trans (le_max_left _ _) hn)
  have hrepr := hj n (le_trans (le_max_right _ _) hn)
  exact_mod_cast (hN.trans hrepr.le)

lemma RobustCounterexample.no_minimal_subbasis (c : RobustCounterexample) :
    ¬∃ B ⊆ c.A, B.IsAsymptoticAddBasisOfOrder 2 ∧
      ∀ b ∈ B, ¬(B \ {b}).IsAsymptoticAddBasisOfOrder 2 := by
  rintro ⟨B, hBA, hB, hminimal⟩
  have hBne : B.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h] at hB
    rw [isAsymptoticAddBasisOfOrder_iff_repr_pos] at hB
    obtain ⟨n, hn⟩ := hB.exists
    simp [ncard_add_repr_pos_iff] at hn
  obtain ⟨b, hb⟩ := hBne
  exact hminimal b hb (c.every_subbasis_erasable B hBA hB b hb)

lemma parts_i_of_robustCounterexample (c : RobustCounterexample) :
    ¬ ∀ (A : Set ℕ), A.IsAsymptoticAddBasisOfOrder 2 →
      atTop.Tendsto (fun n ↦ ncard_add_repr A 2 n) atTop → ∃ B ⊆ A,
      B.IsAsymptoticAddBasisOfOrder 2 ∧
        ∀ b ∈ B, ¬(B \ {b}).IsAsymptoticAddBasisOfOrder 2 := by
  intro h
  exact c.no_minimal_subbasis (h c.A c.basis c.representations_tendsto)

/-- The wider geometric scale used for the dense auxiliary reservoir.  Its
ratio `256` makes the probability `8⁻ⁿ` equal to the power law `x⁻³˸⁸`
up to a fixed factor on each block. -/
def Z (k : ℕ) : ℕ := 256 ^ k

def X8 (k : ℕ) : Finset ℕ := Finset.Ico (Z k) (Z (k + 1))

lemma Z_pos (k : ℕ) : 0 < Z k := pow_pos (by decide) _

lemma Z_succ (k : ℕ) : Z (k + 1) = 256 * Z k := by
  simp [Z, pow_succ, mul_comm]

lemma Z_mono : Monotone Z := by
  intro a b hab
  exact Nat.pow_le_pow_right (by norm_num) hab

lemma Z_eq_two_pow (k : ℕ) : Z k = 2 ^ (8 * k) := by
  rw [Z, show 256 = 2 ^ 8 by norm_num, ← pow_mul]

lemma nat_le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ]
      have hpos : 0 < 2 ^ n := pow_pos (by decide) _
      omega

lemma mem_zBlock {k n : ℕ} : n ∈ X8 k ↔ Z k ≤ n ∧ n < Z (k + 1) := by
  simp [X8]

noncomputable def X1 (n : ℕ) : ℝ :=
  if n = 0 then 1 else (1 / 8 : ℝ) ^ Nat.log 256 n

lemma denseProbReal_nonneg (n : ℕ) : 0 ≤ X1 n := by
  unfold X1
  split_ifs <;> positivity

lemma denseProbReal_le_one (n : ℕ) : X1 n ≤ 1 := by
  unfold X1
  split_ifs
  · exact le_rfl
  · exact pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 8)
      (by norm_num : (1 / 8 : ℝ) ≤ 1)

noncomputable def denseProb (n : ℕ) : {x : ℝ // x ∈ Set.Icc 0 1} :=
  ⟨X1 n, denseProbReal_nonneg n, denseProbReal_le_one n⟩

noncomputable def X27 (n : ℕ) : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false (denseProb n)

noncomputable instance (n : ℕ) : IsProbabilityMeasure (X27 n) := by
  unfold X27
  infer_instance

abbrev X2 := ℕ → Bool

noncomputable def denseMeasure : Measure X2 :=
  Measure.infinitePi X27

noncomputable local instance : IsProbabilityMeasure denseMeasure := by
  unfold denseMeasure
  infer_instance

def X19 (n : ℕ) (ω : X2) : Bool := ω n

lemma denseBit_measurable (n : ℕ) : Measurable (X19 n) := by
  exact measurable_pi_apply n

lemma denseBit_iIndep : iIndepFun X19 denseMeasure := by
  change iIndepFun (fun i (ω : ℕ → Bool) ↦ ω i)
    (Measure.infinitePi X27)
  exact iIndepFun_infinitePi (P := X27) (X := fun _ ↦ id)
    (fun _ ↦ measurable_id)

lemma denseBit_true_probability (n : ℕ) :
    denseMeasure.real {ω | X19 n ω = true} = X1 n := by
  change denseMeasure.real ((X19 n) ⁻¹' {true}) = X1 n
  rw [← map_measureReal_apply (denseBit_measurable n) (MeasurableSet.singleton true)]
  change ((Measure.infinitePi X27).map
    (fun ω : ℕ → Bool ↦ ω n)).real {true} = _
  rw [Measure.infinitePi_map_eval]
  simp [X27, denseProb]

lemma nat_log_256_eq_of_mem_zBlock {k n : ℕ} (hn : n ∈ X8 k) :
    Nat.log 256 n = k := by
  have h := mem_zBlock.1 hn
  exact Nat.log_eq_of_pow_le_of_lt_pow h.1 h.2

lemma denseProbReal_of_mem_zBlock {k n : ℕ} (hn : n ∈ X8 k) :
    X1 n = (1 / 8 : ℝ) ^ k := by
  have hn0 : n ≠ 0 := by
    intro hzero
    subst n
    exact (Nat.not_le_of_gt (Z_pos k)) (mem_zBlock.1 hn).1
  simp [X1, hn0, nat_log_256_eq_of_mem_zBlock hn]

lemma denseProbReal_lower_of_lt_Z_succ {k n : ℕ} (hn0 : n ≠ 0)
    (hn : n < Z (k + 1)) : (1 / 8 : ℝ) ^ k ≤ X1 n := by
  rw [X1, if_neg hn0]
  have hlog : Nat.log 256 n ≤ k := by
    rw [← Nat.lt_succ_iff, Nat.log_lt_iff_lt_pow (by norm_num) hn0]
    simpa [Z] using hn
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hlog

lemma denseProbReal_lower_of_lt_Z_succ' {k n : ℕ}
    (hn : n < Z (k + 1)) : (1 / 8 : ℝ) ^ k ≤ X1 n := by
  by_cases hn0 : n = 0
  · subst n
    rw [X1, if_pos rfl]
    exact pow_le_one₀ (by positivity) (by norm_num)
  · exact denseProbReal_lower_of_lt_Z_succ hn0 hn

lemma denseProbReal_upper_of_Z_le {k n : ℕ} (hk : Z k ≤ n) :
    X1 n ≤ (1 / 8 : ℝ) ^ k := by
  have hn0 : n ≠ 0 := by
    intro hzero
    subst n
    exact (Nat.not_le_of_gt (Z_pos k)) hk
  rw [X1, if_neg hn0]
  have hlog : k ≤ Nat.log 256 n := (Nat.le_log_iff_pow_le (by norm_num) hn0).2 hk
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hlog

def X9 (lo m : ℕ) (i : X4 lo m)
    (ω : X2) : Bool :=
  X19 i ω && X19 (m - i) ω

lemma densePairPresent_measurable (lo m : ℕ) (i : X4 lo m) :
    Measurable (X9 lo m i) := by
  unfold X9
  simpa only [Function.comp_def] using
    (measurable_of_finite (fun x : Bool × Bool ↦ x.1 && x.2)).comp
      ((denseBit_measurable i).prodMk (denseBit_measurable (m - i)))

lemma densePairPresent_iIndep (lo m : ℕ) :
    iIndepFun (X9 lo m) denseMeasure := by
  let Y : (i : X4 lo m) → (j : Fin 2) → X2 → Bool :=
    fun i j ω ↦ X19 (X50 lo m ⟨i, j⟩) ω
  have hflat : iIndepFun
      (fun (p : (i : X4 lo m) × Fin 2) ω ↦ Y p.1 p.2 ω)
      denseMeasure := by
    exact iIndepFun.precomp (reprEndpoint_injective lo m) denseBit_iIndep
  have hgroup : iIndepFun (fun i ω ↦ (Y i · ω)) denseMeasure :=
    iIndepFun_curry_of_uncurry
      (fun i j ↦ denseBit_measurable (X50 lo m ⟨i, j⟩)) hflat
  have hcomp := hgroup.comp (fun _ x ↦ x 0 && x 1) (fun _ ↦ by fun_prop)
  unfold X9
  change iIndepFun (fun (i : X4 lo m) ω ↦
    X19 (i : ℕ) ω && X19 (m - (i : ℕ)) ω) denseMeasure
  convert hcomp using 1
  funext i ω
  simp [Y, X50]

noncomputable def X17 (lo m : ℕ) (i : X4 lo m) :
    {x : ℝ // x ∈ Set.Icc 0 1} :=
  ⟨X1 i * X1 (m - i),
    mul_nonneg (denseProbReal_nonneg _) (denseProbReal_nonneg _),
    mul_le_one₀ (denseProbReal_le_one _) (denseProbReal_nonneg _)
      (denseProbReal_le_one _)⟩

noncomputable def X36 (lo m : ℕ) : ℝ :=
  ∑ i : X4 lo m, (X17 lo m i : ℝ)

noncomputable def X34 (lo m : ℕ) (ω : X2) : ℝ :=
  ∑ i : X4 lo m, X21 (X9 lo m i) ω

lemma densePairPresent_true_probability (lo m : ℕ) (i : X4 lo m) :
    denseMeasure.real {ω | X9 lo m i ω = true} =
      X1 i * X1 (m - i) := by
  have hind := denseBit_iIndep.indepFun (strictRepr_left_ne_right lo m i)
  have h := hind.measure_inter_preimage_eq_mul {true} {true}
    (MeasurableSet.singleton true) (MeasurableSet.singleton true)
  have hr := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_mul] at hr
  change denseMeasure.real
      (X19 i ⁻¹' {true} ∩ X19 (m - i) ⁻¹' {true}) =
    denseMeasure.real (X19 i ⁻¹' {true}) *
      denseMeasure.real (X19 (m - i) ⁻¹' {true}) at hr
  have hpi : denseMeasure.real (X19 i ⁻¹' {true}) = X1 i := by
    rw [show X19 i ⁻¹' {true} = {ω | X19 i ω = true} by ext ω; simp]
    exact denseBit_true_probability i
  have hpj : denseMeasure.real (X19 (m - i) ⁻¹' {true}) =
      X1 (m - i) := by
    rw [show X19 (m - i) ⁻¹' {true} =
        {ω | X19 (m - i) ω = true} by ext ω; simp]
    exact denseBit_true_probability (m - i)
  rw [hpi, hpj] at hr
  rw [show {ω | X9 lo m i ω = true} =
      X19 i ⁻¹' {true} ∩ X19 (m - i) ⁻¹' {true} by
    ext ω
    simp [X9]]
  exact hr

lemma densePairPresent_map (lo m : ℕ) (i : X4 lo m) :
    denseMeasure.map (X9 lo m i) =
      ProbabilityTheory.bernoulliMeasure true false (X17 lo m i) := by
  let : IsProbabilityMeasure (denseMeasure.map (X9 lo m i)) :=
    Measure.isProbabilityMeasure_map (densePairPresent_measurable lo m i).aemeasurable
  apply Measure.ext_of_measureReal_singleton
  intro b
  rw [map_measureReal_apply (densePairPresent_measurable lo m i)
    (MeasurableSet.singleton b)]
  cases b with
  | false =>
      have hcompl : {ω | X9 lo m i ω = false} =
          {ω | X9 lo m i ω = true}ᶜ := by
        ext ω
        cases h : X9 lo m i ω <;> simp [h]
      rw [show (X9 lo m i ⁻¹' {false}) =
          {ω | X9 lo m i ω = false} by rfl, hcompl,
        measureReal_compl (s := {ω | X9 lo m i ω = true})
          (densePairPresent_measurable lo m i (MeasurableSet.singleton true))]
      simp [X17, densePairPresent_true_probability]
  | true =>
      rw [show (X9 lo m i ⁻¹' {true}) =
          {ω | X9 lo m i ω = true} by ext ω; simp]
      simpa [X17] using densePairPresent_true_probability lo m i

lemma densePairIndicator_mgf (lo m : ℕ) (i : X4 lo m) (t : ℝ) :
    mgf (X21 (X9 lo m i)) denseMeasure t =
      (1 - X17 lo m i : ℝ) +
        (X17 lo m i : ℝ) * Real.exp t := by
  unfold X21
  change mgf ((fun b : Bool ↦ if b then (1 : ℝ) else 0) ∘ X9 lo m i)
    denseMeasure t = _
  rw [← mgf_map (Y := X9 lo m i)
    (densePairPresent_measurable lo m i).aemeasurable (by fun_prop)]
  rw [densePairPresent_map, mgf, ProbabilityTheory.integral_bernoulliMeasure]
  simp [mul_comm, add_comm]

lemma densePairIndicator_iIndep (lo m : ℕ) :
    iIndepFun (fun i ↦ X21 (X9 lo m i)) denseMeasure := by
  exact (densePairPresent_iIndep lo m).comp (mγ := fun _ ↦ Real.measurableSpace)
    (fun _ b ↦ if b then (1 : ℝ) else 0) (fun _ ↦ by fun_prop)

lemma densePairSum_measurable (lo m : ℕ) : Measurable (X34 lo m) := by
  unfold X34
  apply Finset.measurable_sum Finset.univ
  intro i hi
  exact boolIndicator_measurable (densePairPresent_measurable lo m i)

lemma densePairSum_mgf_le (lo m : ℕ) (t : ℝ) :
    mgf (X34 lo m) denseMeasure t ≤
      Real.exp ((Real.exp t - 1) * X36 lo m) := by
  unfold X34
  calc
    mgf (fun ω ↦ ∑ i : X4 lo m,
        X21 (X9 lo m i) ω) denseMeasure t =
      mgf (∑ i : X4 lo m,
        X21 (X9 lo m i)) denseMeasure t := by
          congr 1
          funext ω
          simp
    _ = ∏ i : X4 lo m,
        mgf (X21 (X9 lo m i)) denseMeasure t := by
      simpa using (densePairIndicator_iIndep lo m).mgf_sum
        (fun i ↦ boolIndicator_measurable (densePairPresent_measurable lo m i))
        Finset.univ (t := t)
    _ = ∏ i : X4 lo m,
        ((1 - X17 lo m i : ℝ) +
          (X17 lo m i : ℝ) * Real.exp t) := by
      apply Finset.prod_congr rfl
      intro i hi
      exact densePairIndicator_mgf lo m i t
    _ ≤ ∏ i : X4 lo m,
        Real.exp ((X17 lo m i : ℝ) * (Real.exp t - 1)) := by
      apply Finset.prod_le_prod
      · intro i hi
        have hp0 := (X17 lo m i).property.1
        have hp1 := (X17 lo m i).property.2
        positivity
      · intro i hi
        calc
          (1 - X17 lo m i : ℝ) +
              (X17 lo m i : ℝ) * Real.exp t =
            1 + (X17 lo m i : ℝ) * (Real.exp t - 1) := by ring
          _ ≤ _ := by simpa [add_comm] using
            Real.add_one_le_exp ((X17 lo m i : ℝ) * (Real.exp t - 1))
    _ = Real.exp (∑ i : X4 lo m,
        (X17 lo m i : ℝ) * (Real.exp t - 1)) := by
      rw [← Real.exp_sum]
    _ = Real.exp ((Real.exp t - 1) * X36 lo m) := by
      congr 1
      unfold X36
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring

lemma densePairMean_nonneg (lo m : ℕ) : 0 ≤ X36 lo m := by
  unfold X36
  exact Finset.sum_nonneg fun i hi ↦ (X17 lo m i).property.1

lemma densePairSum_nonneg (lo m : ℕ) (ω : X2) : 0 ≤ X34 lo m ω := by
  unfold X34
  apply Finset.sum_nonneg
  intro i hi
  cases h : X9 lo m i ω <;> simp [X21, h]

lemma densePairSum_le_card (lo m : ℕ) (ω : X2) :
    X34 lo m ω ≤ Fintype.card (X4 lo m) := by
  unfold X34
  calc
    (∑ i : X4 lo m, X21 (X9 lo m i) ω) ≤
        ∑ _i : X4 lo m, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      cases h : X9 lo m i ω <;> simp [X21, h]
    _ = _ := by simp

lemma densePairSum_exp_integrable (lo m : ℕ) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * X34 lo m ω)) denseMeasure := by
  apply Integrable.of_bound ((densePairSum_measurable lo m).const_mul t).exp.aestronglyMeasurable
    (Real.exp (|t| * Fintype.card (X4 lo m)))
  filter_upwards [] with ω
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  have h0 := densePairSum_nonneg lo m ω
  have hc := densePairSum_le_card lo m ω
  have ht : t ≤ |t| := le_abs_self t
  nlinarith [abs_nonneg t]

lemma densePairSum_lower_tail (lo m : ℕ) (a t : ℝ) (ht : t ≤ 0) :
    denseMeasure.real {ω | X34 lo m ω ≤ a} ≤
      Real.exp (-t * a + (Real.exp t - 1) * X36 lo m) := by
  calc
    denseMeasure.real {ω | X34 lo m ω ≤ a} ≤
        Real.exp (-t * a) * mgf (X34 lo m) denseMeasure t :=
      measure_le_le_exp_mul_mgf a ht (densePairSum_exp_integrable lo m t)
    _ ≤ Real.exp (-t * a) *
        Real.exp ((Real.exp t - 1) * X36 lo m) :=
      mul_le_mul_of_nonneg_left (densePairSum_mgf_le lo m t) (Real.exp_nonneg _)
    _ = _ := by rw [Real.exp_add]

lemma densePairSum_half_mean_tail (lo m : ℕ) :
    denseMeasure.real {ω | X34 lo m ω ≤ X36 lo m / 2} ≤
      Real.exp (-(X36 lo m) / 10) := by
  have hexp : Real.exp (-1) ≤ (2 / 5 : ℝ) :=
    Real.exp_neg_one_lt_d9.le.trans (by norm_num)
  calc
    denseMeasure.real {ω | X34 lo m ω ≤ X36 lo m / 2} ≤
      Real.exp (-(-1 : ℝ) * (X36 lo m / 2) +
        (Real.exp (-1) - 1) * X36 lo m) :=
      densePairSum_lower_tail lo m _ (-1) (by norm_num)
    _ ≤ Real.exp (-(X36 lo m) / 10) := by
      apply Real.exp_le_exp.mpr
      have hm := densePairMean_nonneg lo m
      nlinarith

lemma densePairProbability_lower_on_zBlock {k m : ℕ} (hm : m ∈ X8 k)
    (i : X4 (m / 3) m) :
    (1 / 64 : ℝ) ^ k ≤ (X17 (m / 3) m i : ℝ) := by
  have hi := Finset.mem_filter.1 i.property
  have hilo : m / 3 ≤ (i : ℕ) := (Finset.mem_Icc.1 hi.1).1
  have histrict : 2 * (i : ℕ) < m := hi.2
  have him : (i : ℕ) < Z (k + 1) :=
    (Finset.mem_Icc.1 hi.1).2.trans_lt (mem_zBlock.1 hm).2
  have hjpos : m - (i : ℕ) ≠ 0 := by omega
  have hjm : m - (i : ℕ) < Z (k + 1) :=
    (Nat.sub_le m i).trans_lt (mem_zBlock.1 hm).2
  have hpi := denseProbReal_lower_of_lt_Z_succ' him
  have hpj := denseProbReal_lower_of_lt_Z_succ hjpos hjm
  change (1 / 64 : ℝ) ^ k ≤ X1 i * X1 (m - i)
  calc
    (1 / 64 : ℝ) ^ k = (1 / 8 : ℝ) ^ k * (1 / 8 : ℝ) ^ k := by
      rw [← mul_pow]
      norm_num
    _ ≤ _ := mul_le_mul hpi hpj (by positivity) (denseProbReal_nonneg _)

lemma densePairMean_lower_on_zBlock {k m : ℕ} (hm : m ∈ X8 k)
    (hm20 : 20 ≤ m) :
    (4 : ℝ) ^ k / 20 ≤ X36 (m / 3) m := by
  have hcardNat := ten_card_strictReprIndices_ge m
  have hfloor : m ≤ 20 * (m / 10) := by omega
  have hcard : (m : ℝ) / 20 ≤
      Fintype.card (X4 (m / 3) m) := by
    have hfloorR : (m : ℝ) ≤ 20 * (m / 10 : ℕ) := by exact_mod_cast hfloor
    have hc : (m / 10 : ℕ) ≤
        (Fintype.card (X4 (m / 3) m) : ℝ) := by exact_mod_cast hcardNat
    nlinarith
  have hmZ : (Z k : ℝ) ≤ m := by exact_mod_cast (mem_zBlock.1 hm).1
  have hp0 : 0 ≤ (1 / 64 : ℝ) ^ k := by positivity
  calc
    (4 : ℝ) ^ k / 20 = (Z k : ℝ) / 20 * (1 / 64 : ℝ) ^ k := by
      rw [Z, Nat.cast_pow, Nat.cast_ofNat]
      rw [div_mul_eq_mul_div, ← mul_pow]
      norm_num
    _ ≤ (m : ℝ) / 20 * (1 / 64 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmZ (by norm_num)) hp0
    _ ≤ (Fintype.card (X4 (m / 3) m) : ℝ) *
        (1 / 64 : ℝ) ^ k := mul_le_mul_of_nonneg_right hcard hp0
    _ = ∑ _i : X4 (m / 3) m, (1 / 64 : ℝ) ^ k := by simp
    _ ≤ ∑ i : X4 (m / 3) m,
        (X17 (m / 3) m i : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      exact densePairProbability_lower_on_zBlock hm i
    _ = X36 (m / 3) m := rfl

def X61 (k m : ℕ) : Set X2 :=
  {ω | X34 (m / 3) m ω ≤ (4 : ℝ) ^ k / 40}

lemma denseReprBad_measureReal_le {k m : ℕ} (hm : m ∈ X8 k)
    (hm20 : 20 ≤ m) :
    denseMeasure.real (X61 k m) ≤
      Real.exp (-((4 : ℝ) ^ k) / 200) := by
  have hmean := densePairMean_lower_on_zBlock hm hm20
  calc
    denseMeasure.real (X61 k m) ≤
        denseMeasure.real
          {ω | X34 (m / 3) m ω ≤ X36 (m / 3) m / 2} := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro ω hω
      change X34 (m / 3) m ω ≤ (4 : ℝ) ^ k / 40 at hω
      change X34 (m / 3) m ω ≤ X36 (m / 3) m / 2
      nlinarith
    _ ≤ Real.exp (-(X36 (m / 3) m) / 10) :=
      densePairSum_half_mean_tail (m / 3) m
    _ ≤ Real.exp (-((4 : ℝ) ^ k) / 200) := by
      apply Real.exp_le_exp.mpr
      nlinarith

def X43 (k : ℕ) : Set X2 :=
  ⋃ m ∈ X8 k, X61 k m

lemma denseReprStageBad_measureReal_le_sum (k : ℕ) :
    denseMeasure.real (X43 k) ≤
      ∑ m ∈ X8 k, denseMeasure.real (X61 k m) := by
  exact measureReal_biUnion_finset_le (X8 k) (X61 k)

lemma zBlock_card_le_Z_succ (k : ℕ) : (X8 k).card ≤ Z (k + 1) := by
  rw [X8, Nat.card_Ico]
  omega

lemma denseReprStageBad_measureReal_le {k : ℕ} (hk : 1 ≤ k) :
    denseMeasure.real (X43 k) ≤
      (Z (k + 1) : ℝ) * Real.exp (-((4 : ℝ) ^ k) / 200) := by
  have hZ20 : 20 ≤ Z k := by
    calc
      20 ≤ Z 1 := by norm_num [Z]
      _ ≤ Z k := by
        exact Nat.pow_le_pow_right (by norm_num) hk
  calc
    denseMeasure.real (X43 k) ≤
        ∑ m ∈ X8 k, denseMeasure.real (X61 k m) :=
      denseReprStageBad_measureReal_le_sum k
    _ ≤ ∑ _m ∈ X8 k, Real.exp (-((4 : ℝ) ^ k) / 200) := by
      apply Finset.sum_le_sum
      intro m hm
      exact denseReprBad_measureReal_le hm
        (hZ20.trans (mem_zBlock.1 hm).1)
    _ = (X8 k).card * Real.exp (-((4 : ℝ) ^ k) / 200) := by simp
    _ ≤ (Z (k + 1) : ℝ) * Real.exp (-((4 : ℝ) ^ k) / 200) := by
      apply mul_le_mul_of_nonneg_right
      · exact_mod_cast zBlock_card_le_Z_succ k
      · positivity

lemma two_thousand_mul_le_four_pow {k : ℕ} (hk : 8 ≤ k) :
    2000 * k ≤ 4 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk h =>
      calc
        2000 * (k + 1) ≤ 4 * (2000 * k) := by omega
        _ ≤ 4 * 4 ^ k := Nat.mul_le_mul_left 4 h
        _ = 4 ^ (k + 1) := by rw [pow_succ]; ring

lemma Z_cast_le_exp_eight_mul (k : ℕ) :
    (Z k : ℝ) ≤ Real.exp (8 * k) := by
  have hbase : (256 : ℝ) ≤ Real.exp 8 := by
    calc
      (256 : ℝ) = (2 : ℝ) ^ 8 := by norm_num
      _ ≤ (Real.exp 1) ^ 8 :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 8
      _ = Real.exp 8 := by
        rw [← Real.exp_nat_mul]
        norm_num
  rw [Z, Nat.cast_pow, Nat.cast_ofNat]
  calc
    (256 : ℝ) ^ k ≤ (Real.exp 8) ^ k :=
      pow_le_pow_left₀ (by norm_num) hbase k
    _ = Real.exp (8 * k) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring

lemma denseReprStageBad_measureReal_le_exp_neg {k : ℕ} (hk : 8 ≤ k) :
    denseMeasure.real (X43 k) ≤ Real.exp (-(k : ℝ)) := by
  have hpowNat := two_thousand_mul_le_four_pow hk
  have hpow : (2000 : ℝ) * k ≤ (4 : ℝ) ^ k := by exact_mod_cast hpowNat
  have hkR : (8 : ℝ) ≤ k := by exact_mod_cast hk
  calc
    denseMeasure.real (X43 k) ≤
        (Z (k + 1) : ℝ) * Real.exp (-((4 : ℝ) ^ k) / 200) :=
      denseReprStageBad_measureReal_le (by omega)
    _ ≤ Real.exp (8 * (k + 1)) * Real.exp (-((4 : ℝ) ^ k) / 200) := by
      gcongr
      simpa only [Nat.cast_add, Nat.cast_one] using Z_cast_le_exp_eight_mul (k + 1)
    _ = Real.exp (8 * (k + 1) - (4 : ℝ) ^ k / 200) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (-(k : ℝ)) := by
      apply Real.exp_le_exp.mpr
      nlinarith

lemma summable_denseReprStageBad_measureReal :
    Summable (fun k : ℕ ↦ denseMeasure.real (X43 k)) := by
  apply Real.summable_exp_neg_nat.of_norm_bounded_eventually_nat
  filter_upwards [Filter.eventually_ge_atTop 8] with k hk
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  exact denseReprStageBad_measureReal_le_exp_neg hk

lemma tsum_denseReprStageBad_ne_top :
    (∑' k : ℕ, denseMeasure (X43 k)) ≠ ⊤ := by
  rw [show (fun k : ℕ ↦ denseMeasure (X43 k)) =
      (fun k ↦ ((denseMeasure (X43 k)).toNNReal : ENNReal)) by
    funext k
    exact (ENNReal.coe_toNNReal (measure_ne_top _ _)).symm]
  apply ENNReal.tsum_coe_ne_top_iff_summable_coe.2
  simpa only [Measure.real, ENNReal.coe_toNNReal_eq_toReal] using
    summable_denseReprStageBad_measureReal

lemma ae_eventually_dense_pair_lower :
    ∀ᵐ ω ∂denseMeasure, ∀ᶠ k : ℕ in atTop, ∀ m ∈ X8 k,
      (4 : ℝ) ^ k / 40 < X34 (m / 3) m ω := by
  have hae : ∀ᵐ ω ∂denseMeasure, ∀ᶠ k : ℕ in atTop,
      ω ∉ X43 k :=
    MeasureTheory.ae_eventually_notMem tsum_denseReprStageBad_ne_top
  filter_upwards [hae] with ω hω
  filter_upwards [hω] with k hk
  intro m hm
  have hnot : ω ∉ X61 k m := by
    intro hbad
    exact hk (by
      unfold X43
      exact Set.mem_iUnion_of_mem m (Set.mem_iUnion_of_mem hm hbad))
  exact lt_of_not_ge hnot

/-! Dense-reservoir point-count estimates. -/

lemma denseBit_map (n : ℕ) :
    denseMeasure.map (X19 n) = X27 n := by
  change (Measure.infinitePi X27).map
      (fun ω : ℕ → Bool ↦ ω n) = X27 n
  exact Measure.infinitePi_map_eval X27 n

lemma densePointIndicator_mgf (n : ℕ) (t : ℝ) :
    mgf (X21 (X19 n)) denseMeasure t =
      (1 - X1 n) + X1 n * Real.exp t := by
  unfold X21
  change mgf ((fun b : Bool ↦ if b then (1 : ℝ) else 0) ∘ X19 n)
    denseMeasure t = _
  rw [← mgf_map (Y := X19 n)
    (denseBit_measurable n).aemeasurable (by fun_prop)]
  rw [denseBit_map, X27, mgf,
    ProbabilityTheory.integral_bernoulliMeasure]
  simp [denseProb, mul_comm, add_comm]

noncomputable def X35 (S : Finset ℕ) : ℝ :=
  ∑ n ∈ S, X1 n

noncomputable def X39 (S : Finset ℕ) (ω : X2) : ℝ :=
  ∑ n ∈ S, X21 (X19 n) ω

lemma densePointIndicator_iIndep (S : Finset ℕ) :
    iIndepFun (fun n : S ↦ X21 (X19 n)) denseMeasure := by
  have hbits : iIndepFun (fun n : S ↦ X19 n) denseMeasure :=
    iIndepFun.precomp Subtype.val_injective denseBit_iIndep
  exact hbits.comp (mγ := fun _ ↦ Real.measurableSpace)
    (fun _ b ↦ if b then (1 : ℝ) else 0) (fun _ ↦ by fun_prop)

lemma densePointSum_measurable (S : Finset ℕ) : Measurable (X39 S) := by
  unfold X39
  apply Finset.measurable_sum S
  intro n _hn
  exact boolIndicator_measurable (denseBit_measurable n)

lemma densePointSum_mgf_le (S : Finset ℕ) (t : ℝ) :
    mgf (X39 S) denseMeasure t ≤
      Real.exp ((Real.exp t - 1) * X35 S) := by
  calc
    mgf (X39 S) denseMeasure t =
        mgf (fun ω ↦ ∑ n : S, X21 (X19 n) ω)
          denseMeasure t := by
      congr 1
      funext ω
      unfold X39
      have huniv : (Finset.univ : Finset S) = S.attach := by ext n; simp
      rw [huniv]
      exact (Finset.sum_attach S
        (fun n ↦ X21 (X19 n) ω)).symm
    _ = mgf (∑ n : S, X21 (X19 n)) denseMeasure t := by
      congr 1
      funext ω
      simp
    _ = ∏ n : S, mgf (X21 (X19 n)) denseMeasure t := by
      simpa using (densePointIndicator_iIndep S).mgf_sum
        (fun n ↦ boolIndicator_measurable (denseBit_measurable n)) Finset.univ (t := t)
    _ = ∏ n : S, ((1 - X1 n) + X1 n * Real.exp t) := by
      apply Finset.prod_congr rfl
      intro n _hn
      exact densePointIndicator_mgf n t
    _ ≤ ∏ n : S, Real.exp (X1 n * (Real.exp t - 1)) := by
      apply Finset.prod_le_prod
      · intro n _hn
        have hp0 := denseProbReal_nonneg n
        have hp1 := denseProbReal_le_one n
        positivity
      · intro n _hn
        calc
          (1 - X1 n) + X1 n * Real.exp t =
              1 + X1 n * (Real.exp t - 1) := by ring
          _ ≤ Real.exp (X1 n * (Real.exp t - 1)) :=
            by simpa [add_comm] using
              Real.add_one_le_exp (X1 n * (Real.exp t - 1))
    _ = Real.exp (∑ n : S, X1 n * (Real.exp t - 1)) := by
      rw [← Real.exp_sum]
    _ = Real.exp ((Real.exp t - 1) * X35 S) := by
      congr 1
      unfold X35
      rw [Finset.mul_sum]
      rw [Finset.sum_subtype S (fun x ↦ Iff.rfl)]
      apply Finset.sum_congr rfl
      intro n _hn
      ring

lemma densePointMean_nonneg (S : Finset ℕ) : 0 ≤ X35 S := by
  unfold X35
  exact Finset.sum_nonneg fun n _hn ↦ denseProbReal_nonneg n

lemma densePointSum_nonneg (S : Finset ℕ) (ω : X2) :
    0 ≤ X39 S ω := by
  unfold X39
  apply Finset.sum_nonneg
  intro n _hn
  cases h : X19 n ω <;> simp [X21, h]

lemma densePointSum_le_card (S : Finset ℕ) (ω : X2) :
    X39 S ω ≤ S.card := by
  unfold X39
  calc
    (∑ n ∈ S, X21 (X19 n) ω) ≤ ∑ _n ∈ S, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro n _hn
      cases h : X19 n ω <;> simp [X21, h]
    _ = S.card := by simp

lemma densePointSum_exp_integrable (S : Finset ℕ) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * X39 S ω)) denseMeasure := by
  apply Integrable.of_bound ((densePointSum_measurable S).const_mul t).exp.aestronglyMeasurable
    (Real.exp (|t| * S.card))
  filter_upwards [] with ω
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  have h0 := densePointSum_nonneg S ω
  have hc := densePointSum_le_card S ω
  have ht : t ≤ |t| := le_abs_self t
  nlinarith [abs_nonneg t]

lemma densePointSum_upper_tail (S : Finset ℕ) (a t : ℝ) (ht : 0 ≤ t) :
    denseMeasure.real {ω | a ≤ X39 S ω} ≤
      Real.exp (-t * a + (Real.exp t - 1) * X35 S) := by
  calc
    denseMeasure.real {ω | a ≤ X39 S ω} ≤
        Real.exp (-t * a) * mgf (X39 S) denseMeasure t :=
      measure_ge_le_exp_mul_mgf a ht (densePointSum_exp_integrable S t)
    _ ≤ Real.exp (-t * a) *
        Real.exp ((Real.exp t - 1) * X35 S) :=
      mul_le_mul_of_nonneg_left (densePointSum_mgf_le S t) (Real.exp_nonneg _)
    _ = _ := by rw [Real.exp_add]

def X10 (k : ℕ) : Finset ℕ := Finset.range (Z (k + 1))

lemma denseProbSum_zBlock_le (k : ℕ) :
    ∑ n ∈ X8 k, X1 n ≤ (256 : ℝ) * 32 ^ k := by
  calc
    ∑ n ∈ X8 k, X1 n =
        ∑ _n ∈ X8 k, (1 / 8 : ℝ) ^ k := by
      apply Finset.sum_congr rfl
      intro n hn
      exact denseProbReal_of_mem_zBlock hn
    _ = (X8 k).card * (1 / 8 : ℝ) ^ k := by simp
    _ ≤ (Z (k + 1) : ℝ) * (1 / 8 : ℝ) ^ k := by
      apply mul_le_mul_of_nonneg_right
      · exact_mod_cast zBlock_card_le_Z_succ k
      · positivity
    _ = (256 : ℝ) * 32 ^ k := by
      rw [Z, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
      calc
        (256 : ℝ) ^ k * 256 * (1 / 8 : ℝ) ^ k =
            256 * ((256 : ℝ) ^ k * (1 / 8 : ℝ) ^ k) := by ring
        _ = 256 * (((256 : ℝ) * (1 / 8 : ℝ)) ^ k) := by rw [mul_pow]
        _ = (256 : ℝ) * 32 ^ k := by norm_num

lemma densePointMean_initial_le (k : ℕ) :
    X35 (X10 k) ≤ (300 : ℝ) * 32 ^ (k + 1) := by
  induction k with
  | zero =>
      unfold X35 X10
      calc
        ∑ n ∈ Finset.range (Z (0 + 1)), X1 n ≤
            ∑ _n ∈ Finset.range (Z (0 + 1)), (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro n _hn
          exact denseProbReal_le_one n
        _ = (Z 1 : ℕ) := by simp
        _ ≤ (300 : ℝ) * 32 ^ (0 + 1) := by norm_num [Z]
  | succ k h =>
      have hZ : Z (k + 1) ≤ Z (k + 2) := by
        unfold Z
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have hsplit : X35 (X10 (k + 1)) =
          X35 (X10 k) +
            ∑ n ∈ X8 (k + 1), X1 n := by
        unfold X35 X10 X8
        rw [Finset.sum_range_add_sum_Ico _ hZ]
      rw [hsplit]
      calc
        X35 (X10 k) +
              ∑ n ∈ X8 (k + 1), X1 n ≤
            (300 : ℝ) * 32 ^ (k + 1) + 256 * 32 ^ (k + 1) :=
          add_le_add h (denseProbSum_zBlock_le (k + 1))
        _ ≤ (300 : ℝ) * 32 ^ ((k + 1) + 1) := by
          calc
            (300 : ℝ) * 32 ^ (k + 1) + 256 * 32 ^ (k + 1) =
                556 * 32 ^ (k + 1) := by ring
            _ ≤ 9600 * 32 ^ (k + 1) := by gcongr; norm_num
            _ = 300 * 32 ^ ((k + 1) + 1) := by rw [pow_succ]; ring

lemma densePoint_threshold_domination {k : ℕ} (hk : 10 ≤ k) :
    600 * 32 ^ (k + 1) + k ≤ 64 ^ (k + 1) := by
  have hpow : 1200 ≤ 2 ^ (k + 1) := by
    calc
      1200 ≤ 2 ^ 11 := by norm_num
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hlarge : 1200 * 32 ^ (k + 1) ≤ 64 ^ (k + 1) := by
    rw [show (64 : ℕ) = 2 * 32 by norm_num, mul_pow]
    exact Nat.mul_le_mul_right (32 ^ (k + 1)) hpow
  have hkpow : k ≤ 600 * 32 ^ (k + 1) := by
    have htwo : k < 2 ^ k := k.lt_two_pow_self
    have hbase : 2 ^ k ≤ 32 ^ k := Nat.pow_le_pow_left (by norm_num) k
    have hstep : 32 ^ k ≤ 32 ^ (k + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  omega

def X49 (k : ℕ) : Set X2 :=
  {ω | (64 : ℝ) ^ (k + 1) ≤ X39 (X10 k) ω}

lemma densePointUpperBad_measureReal_le_exp_neg {k : ℕ} (hk : 10 ≤ k) :
    denseMeasure.real (X49 k) ≤ Real.exp (-(k : ℝ)) := by
  have hmean := densePointMean_initial_le k
  have hexp : Real.exp 1 - 1 ≤ 2 := by
    have h := Real.exp_one_lt_d9
    norm_num at h ⊢
    linarith
  have hterm : (Real.exp 1 - 1) * X35 (X10 k) ≤
      600 * 32 ^ (k + 1) := by
    calc
      (Real.exp 1 - 1) * X35 (X10 k) ≤
          2 * X35 (X10 k) :=
        mul_le_mul_of_nonneg_right hexp (densePointMean_nonneg _)
      _ ≤ 600 * 32 ^ (k + 1) := by nlinarith
  have hdomNat := densePoint_threshold_domination hk
  have hdom : (600 : ℝ) * 32 ^ (k + 1) + k ≤ 64 ^ (k + 1) := by
    exact_mod_cast hdomNat
  calc
    denseMeasure.real (X49 k) ≤
        Real.exp (-(1 : ℝ) * (64 : ℝ) ^ (k + 1) +
          (Real.exp 1 - 1) * X35 (X10 k)) :=
      densePointSum_upper_tail _ _ 1 (by norm_num)
    _ ≤ Real.exp (-(k : ℝ)) := by
      apply Real.exp_le_exp.mpr
      nlinarith

lemma summable_densePointUpperBad_measureReal :
    Summable (fun k : ℕ ↦ denseMeasure.real (X49 k)) := by
  apply Real.summable_exp_neg_nat.of_norm_bounded_eventually_nat
  filter_upwards [Filter.eventually_ge_atTop 10] with k hk
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  exact densePointUpperBad_measureReal_le_exp_neg hk

lemma tsum_densePointUpperBad_ne_top :
    (∑' k : ℕ, denseMeasure (X49 k)) ≠ ⊤ := by
  rw [show (fun k : ℕ ↦ denseMeasure (X49 k)) =
      (fun k ↦ ((denseMeasure (X49 k)).toNNReal : ENNReal)) by
    funext k
    exact (ENNReal.coe_toNNReal (measure_ne_top _ _)).symm]
  apply ENNReal.tsum_coe_ne_top_iff_summable_coe.2
  simpa only [Measure.real, ENNReal.coe_toNNReal_eq_toReal] using
    summable_densePointUpperBad_measureReal

lemma ae_eventually_dense_point_upper :
    ∀ᵐ ω ∂denseMeasure, ∀ᶠ k : ℕ in atTop,
      X39 (X10 k) ω < (64 : ℝ) ^ (k + 1) := by
  have hae : ∀ᵐ ω ∂denseMeasure, ∀ᶠ k : ℕ in atTop,
      ω ∉ X49 k :=
    MeasureTheory.ae_eventually_notMem tsum_densePointUpperBad_ne_top
  filter_upwards [hae] with ω hω
  filter_upwards [hω] with k hk
  exact lt_of_not_ge hk

/-! Collision control for the dense reservoir. -/

def denseAllSelected {ι : Type*} [Fintype ι] (e : ι → ℕ) : Set X2 :=
  {ω | ∀ i, X19 (e i) ω = true}

lemma denseMeasureReal_allSelected_eq_prod {ι : Type*} [Fintype ι]
    (e : ι → ℕ) (he : Function.Injective e) :
    denseMeasure.real (denseAllSelected e) = ∏ i, X1 (e i) := by
  have hind : iIndepFun (fun i ω ↦ X19 (e i) ω) denseMeasure :=
    iIndepFun.precomp he denseBit_iIndep
  have h := hind.measure_inter_preimage_eq_mul (Finset.univ : Finset ι)
    (sets := fun _ ↦ {true}) (fun _ _ ↦ MeasurableSet.singleton true)
  have hr := congrArg ENNReal.toReal h
  have hset : (⋂ i ∈ (Finset.univ : Finset ι),
      (fun ω ↦ X19 (e i) ω) ⁻¹' {true}) = denseAllSelected e := by
    ext ω
    simp [denseAllSelected]
  rw [hset] at hr
  rw [ENNReal.toReal_prod] at hr
  have hcoord : ∀ i : ι,
      (denseMeasure ((fun ω ↦ X19 (e i) ω) ⁻¹' {true})).toReal =
        X1 (e i) := by
    intro i
    change denseMeasure.real {ω | X19 (e i) ω = true} = _
    exact denseBit_true_probability (e i)
  simp_rw [hcoord] at hr
  exact hr

/-! A weighted collision estimate without a lower cutoff on the two complementary
endpoints.  This is the form used by the deletion construction. -/

noncomputable def X53 (S : Finset ℕ) : ℝ :=
  ∑ n ∈ S, (X1 n) ^ 2

lemma denseProbSqSum_zBlock_le (k : ℕ) :
    X53 (X8 k) ≤ (256 : ℝ) * 4 ^ k := by
  unfold X53
  calc
    ∑ n ∈ X8 k, X1 n ^ 2 =
        ∑ _n ∈ X8 k, (1 / 64 : ℝ) ^ k := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [denseProbReal_of_mem_zBlock hn, pow_two, ← mul_pow]
      norm_num
    _ = (X8 k).card * (1 / 64 : ℝ) ^ k := by simp
    _ ≤ (Z (k + 1) : ℝ) * (1 / 64 : ℝ) ^ k := by
      apply mul_le_mul_of_nonneg_right
      · exact_mod_cast zBlock_card_le_Z_succ k
      · positivity
    _ = (256 : ℝ) * 4 ^ k := by
      rw [Z, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
      calc
        (256 : ℝ) ^ k * 256 * (1 / 64 : ℝ) ^ k =
            256 * ((256 : ℝ) ^ k * (1 / 64 : ℝ) ^ k) := by ring
        _ = 256 * (((256 : ℝ) * (1 / 64 : ℝ)) ^ k) := by rw [mul_pow]
        _ = (256 : ℝ) * 4 ^ k := by norm_num

lemma denseSqMean_initial_le (k : ℕ) :
    X53 (X10 k) ≤ (300 : ℝ) * 4 ^ (k + 1) := by
  induction k with
  | zero =>
      unfold X53 X10
      calc
        ∑ n ∈ Finset.range (Z (0 + 1)), X1 n ^ 2 ≤
            ∑ _n ∈ Finset.range (Z (0 + 1)), (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro n _hn
          have hp0 := denseProbReal_nonneg n
          have hp1 := denseProbReal_le_one n
          nlinarith
        _ = (Z 1 : ℕ) := by simp
        _ ≤ (300 : ℝ) * 4 ^ (0 + 1) := by norm_num [Z]
  | succ k h =>
      have hZ : Z (k + 1) ≤ Z (k + 2) := by
        unfold Z
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have hsplit : X53 (X10 (k + 1)) =
          X53 (X10 k) + X53 (X8 (k + 1)) := by
        unfold X53 X10 X8
        rw [Finset.sum_range_add_sum_Ico _ hZ]
      rw [hsplit]
      calc
        X53 (X10 k) + X53 (X8 (k + 1)) ≤
            (300 : ℝ) * 4 ^ (k + 1) + 256 * 4 ^ (k + 1) :=
          add_le_add h (denseProbSqSum_zBlock_le (k + 1))
        _ ≤ (300 : ℝ) * 4 ^ ((k + 1) + 1) := by
          calc
            (300 : ℝ) * 4 ^ (k + 1) + 256 * 4 ^ (k + 1) =
                556 * 4 ^ (k + 1) := by ring
            _ ≤ 1200 * 4 ^ (k + 1) := by gcongr; norm_num
            _ = 300 * 4 ^ ((k + 1) + 1) := by rw [pow_succ]; ring

def X6 (q r : ℕ) : Finset ℕ := Finset.Icc 0 (min q r)

lemma mem_denseCenterDomain {q r y : ℕ} :
    y ∈ X6 q r ↔ y ≤ q ∧ y ≤ r := by
  simp [X6]

lemma denseCenterDomain_coordinate_sq_le {k q r : ℕ}
    (_hq : q ∈ X8 k) (f : ℕ → ℕ)
    (hfmem : ∀ y ∈ X6 q r, f y < Z (k + 1))
    (hfinj : Set.InjOn f (X6 q r : Set ℕ)) :
    ∑ y ∈ X6 q r, X1 (f y) ^ 2 ≤
      (300 : ℝ) * 4 ^ (k + 1) := by
  classical
  have hsub : (X6 q r).image f ⊆ X10 k := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_range.2 (hfmem y hy)
  calc
    ∑ y ∈ X6 q r, X1 (f y) ^ 2 =
        ∑ x ∈ (X6 q r).image f, X1 x ^ 2 := by
      symm
      exact Finset.sum_image hfinj
    _ ≤ ∑ x ∈ X10 k, X1 x ^ 2 := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun i _hi _hnot ↦ sq_nonneg (X1 i))
    _ = X53 (X10 k) := rfl
    _ ≤ (300 : ℝ) * 4 ^ (k + 1) := denseSqMean_initial_le k

lemma denseProbReal_upper_of_Z_third_le {k x : ℕ} (hk : 1 ≤ k)
    (hx : Z k / 3 ≤ x) :
    X1 x ≤ 8 * (1 / 8 : ℝ) ^ k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hlo : Z j ≤ x := by
    rw [Z_succ] at hx
    have hZpos := Z_pos j
    omega
  calc
    X1 x ≤ (1 / 8 : ℝ) ^ j := denseProbReal_upper_of_Z_le hlo
    _ = 8 * (1 / 8 : ℝ) ^ (j + 1) := by rw [pow_succ]; ring

noncomputable def X26 (q r y : ℕ) : ℝ :=
  X1 y * X1 (q - y) * X1 (r - y)

lemma denseTripleWeight_nonneg (q r y : ℕ) : 0 ≤ X26 q r y := by
  unfold X26
  exact mul_nonneg
    (mul_nonneg (denseProbReal_nonneg y) (denseProbReal_nonneg (q - y)))
    (denseProbReal_nonneg (r - y))

lemma denseTripleWeightSum_le {k q r : ℕ} (hk : 1 ≤ k)
    (hq : q ∈ X8 k) (hr : r ∈ X8 k) :
    ∑ y ∈ X6 q r, X26 q r y ≤
      (28800 : ℝ) * (1 / 2 : ℝ) ^ k := by
  let M : ℝ := 300 * 4 ^ (k + 1)
  let P : ℝ := 8 * (1 / 8 : ℝ) ^ k
  have hqtop : q < Z (k + 1) := (mem_zBlock.1 hq).2
  have hrtop : r < Z (k + 1) := (mem_zBlock.1 hr).2
  have hsqY : ∑ y ∈ X6 q r, X1 y ^ 2 ≤ M := by
    exact denseCenterDomain_coordinate_sq_le hq id
      (fun y _hy ↦ by simpa using (mem_denseCenterDomain.1 _hy).1.trans_lt hqtop)
      (fun _x _hx _y _hy hxy ↦ hxy)
  have hsqQ : ∑ y ∈ X6 q r, X1 (q - y) ^ 2 ≤ M := by
    apply denseCenterDomain_coordinate_sq_le hq (fun y ↦ q - y)
    · intro y hy
      exact (Nat.sub_le q y).trans_lt hqtop
    · intro y hy z hz heq
      change q - y = q - z at heq
      have hyq := (mem_denseCenterDomain.1 hy).1
      have hzq := (mem_denseCenterDomain.1 hz).1
      omega
  have hsqR : ∑ y ∈ X6 q r, X1 (r - y) ^ 2 ≤ M := by
    apply denseCenterDomain_coordinate_sq_le hq (fun y ↦ r - y)
    · intro y hy
      exact (Nat.sub_le r y).trans_lt hrtop
    · intro y hy z hz heq
      change r - y = r - z at heq
      have hyr := (mem_denseCenterDomain.1 hy).2
      have hzr := (mem_denseCenterDomain.1 hz).2
      omega
  have hpairYQ : ∑ y ∈ X6 q r,
      X1 y * X1 (q - y) ≤ M := by
    calc
      ∑ y ∈ X6 q r, X1 y * X1 (q - y) ≤
          ∑ y ∈ X6 q r,
            (X1 y ^ 2 + X1 (q - y) ^ 2) / 2 := by
        apply Finset.sum_le_sum
        intro y _hy
        nlinarith [sq_nonneg (X1 y - X1 (q - y))]
      _ = ((∑ y ∈ X6 q r, X1 y ^ 2) +
          (∑ y ∈ X6 q r, X1 (q - y) ^ 2)) / 2 := by
        simp_rw [div_eq_mul_inv, add_mul]
        rw [Finset.sum_add_distrib]
        rw [Finset.sum_mul, Finset.sum_mul]
      _ ≤ M := by linarith
  have hpairYR : ∑ y ∈ X6 q r,
      X1 y * X1 (r - y) ≤ M := by
    calc
      ∑ y ∈ X6 q r, X1 y * X1 (r - y) ≤
          ∑ y ∈ X6 q r,
            (X1 y ^ 2 + X1 (r - y) ^ 2) / 2 := by
        apply Finset.sum_le_sum
        intro y _hy
        nlinarith [sq_nonneg (X1 y - X1 (r - y))]
      _ = ((∑ y ∈ X6 q r, X1 y ^ 2) +
          (∑ y ∈ X6 q r, X1 (r - y) ^ 2)) / 2 := by
        simp_rw [div_eq_mul_inv, add_mul]
        rw [Finset.sum_add_distrib]
        rw [Finset.sum_mul, Finset.sum_mul]
      _ ≤ M := by linarith
  have hpairQR : ∑ y ∈ X6 q r,
      X1 (q - y) * X1 (r - y) ≤ M := by
    calc
      ∑ y ∈ X6 q r,
          X1 (q - y) * X1 (r - y) ≤
          ∑ y ∈ X6 q r,
            (X1 (q - y) ^ 2 + X1 (r - y) ^ 2) / 2 := by
        apply Finset.sum_le_sum
        intro y _hy
        nlinarith [sq_nonneg (X1 (q - y) - X1 (r - y))]
      _ = ((∑ y ∈ X6 q r, X1 (q - y) ^ 2) +
          (∑ y ∈ X6 q r, X1 (r - y) ^ 2)) / 2 := by
        simp_rw [div_eq_mul_inv, add_mul]
        rw [Finset.sum_add_distrib]
        rw [Finset.sum_mul, Finset.sum_mul]
      _ ≤ M := by linarith
  have hpoint : ∀ y ∈ X6 q r,
      X26 q r y ≤ P *
        (X1 y * X1 (q - y) +
          X1 y * X1 (r - y) +
          X1 (q - y) * X1 (r - y)) := by
    intro y hy
    have hyq := (mem_denseCenterDomain.1 hy).1
    have hqlo := (mem_zBlock.1 hq).1
    have hlarge : Z k / 3 ≤ y ∨ Z k / 3 ≤ q - y := by omega
    have ha0 := denseProbReal_nonneg y
    have hb0 := denseProbReal_nonneg (q - y)
    have hc0 := denseProbReal_nonneg (r - y)
    have hP0 : 0 ≤ P := by dsimp [P]; positivity
    rcases hlarge with hlarge | hlarge
    · have haP := denseProbReal_upper_of_Z_third_le hk hlarge
      have haP' : X1 y ≤ P := by simpa [P] using haP
      unfold X26
      calc
        X1 y * X1 (q - y) * X1 (r - y) =
            X1 y *
              (X1 (q - y) * X1 (r - y)) := by ring
        _ ≤
            P * (X1 (q - y) * X1 (r - y)) := by
          exact mul_le_mul_of_nonneg_right haP' (mul_nonneg hb0 hc0)
        _ ≤ P *
            (X1 y * X1 (q - y) +
              X1 y * X1 (r - y) +
              X1 (q - y) * X1 (r - y)) := by
          apply mul_le_mul_of_nonneg_left _ hP0
          nlinarith [mul_nonneg ha0 hb0, mul_nonneg ha0 hc0]
    · have hbP := denseProbReal_upper_of_Z_third_le hk hlarge
      have hbP' : X1 (q - y) ≤ P := by simpa [P] using hbP
      unfold X26
      calc
        X1 y * X1 (q - y) * X1 (r - y) =
            X1 (q - y) *
              (X1 y * X1 (r - y)) := by ring
        _ ≤ P * (X1 y * X1 (r - y)) := by
          exact mul_le_mul_of_nonneg_right hbP' (mul_nonneg ha0 hc0)
        _ ≤ P *
            (X1 y * X1 (q - y) +
              X1 y * X1 (r - y) +
              X1 (q - y) * X1 (r - y)) := by
          apply mul_le_mul_of_nonneg_left _ hP0
          nlinarith [mul_nonneg ha0 hb0, mul_nonneg hb0 hc0]
  calc
    ∑ y ∈ X6 q r, X26 q r y ≤
        ∑ y ∈ X6 q r, P *
          (X1 y * X1 (q - y) +
            X1 y * X1 (r - y) +
            X1 (q - y) * X1 (r - y)) := by
      apply Finset.sum_le_sum
      intro y hy
      exact hpoint y hy
    _ = P * ((∑ y ∈ X6 q r,
          X1 y * X1 (q - y)) +
        (∑ y ∈ X6 q r,
          X1 y * X1 (r - y)) +
        (∑ y ∈ X6 q r,
          X1 (q - y) * X1 (r - y))) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ P * (3 * M) := by
      apply mul_le_mul_of_nonneg_left
      · linarith
      · dsimp [P]
        positivity
    _ = (28800 : ℝ) * (1 / 2 : ℝ) ^ k := by
      dsimp [P, M]
      rw [pow_succ]
      calc
        8 * (1 / 8 : ℝ) ^ k * (3 * (300 * (4 ^ k * 4))) =
            28800 * ((1 / 8 : ℝ) ^ k * 4 ^ k) := by ring
        _ = 28800 * (1 / 2 : ℝ) ^ k := by
          rw [← mul_pow]
          norm_num

lemma sum_fun_prod_eq_pow {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq ι] (w : α → ℝ) :
    (∑ y : α, w y) ^ Fintype.card ι =
      ∑ f : ι → α, ∏ i : ι, w (f i) := by
  classical
  have h := Finset.prod_sum (Finset.univ : Finset ι)
    (fun _ ↦ (Finset.univ : Finset α)) (fun _ y ↦ w y)
  let P := (i : ι) → i ∈ (Finset.univ : Finset ι) → α
  let e : P ≃ (ι → α) :=
    { toFun := fun p i ↦ p i (Finset.mem_univ i)
      invFun := fun f i _hi ↦ f i
      left_inv := fun p ↦ by funext i hi; rfl
      right_inv := fun f ↦ by funext i; rfl }
  have h' : (∑ y : α, w y) ^ Fintype.card ι =
      ∑ p : P, ∏ i : ι, w (p i (Finset.mem_univ i)) := by
    simpa [P] using h
  rw [h']
  exact Fintype.sum_equiv e _ _ (by intro p; rfl)

abbrev DenseCenter (q r : ℕ) := {y : ℕ // y ∈ X6 q r}

abbrev X16 (q r : ℕ) := Fin 20 → DenseCenter q r

def denseGlobalTupleEndpoint (q r : ℕ) (ys : X16 q r)
    (p : Fin 20 × Fin 3) : ℕ :=
  X20 q r (ys p.1) p.2

def denseGlobalTupleGood (q r : ℕ) (ys : X16 q r) : Prop :=
  q ≠ r ∧ Function.Injective (denseGlobalTupleEndpoint q r ys)

noncomputable def X25 (q r : ℕ)
    (ys : X16 q r) : Set X2 := by
  classical
  exact if denseGlobalTupleGood q r ys then
    denseAllSelected (denseGlobalTupleEndpoint q r ys)
  else ∅

lemma denseTripleWeight_eq_endpoint_prod (q r y : ℕ) :
    X26 q r y =
      ∏ j : Fin 3, X1 (X20 q r y j) := by
  simp [X26, X20, Fin.prod_univ_succ]
  ring

lemma denseGlobalTupleEvent_measureReal_le (q r : ℕ)
    (ys : X16 q r) :
    denseMeasure.real (X25 q r ys) ≤
      ∏ i : Fin 20, X26 q r (ys i) := by
  classical
  unfold X25
  split_ifs with hgood
  · rw [denseMeasureReal_allSelected_eq_prod _ hgood.2]
    rw [Fintype.prod_prod_type]
    apply le_of_eq
    apply Finset.prod_congr rfl
    intro i _hi
    exact (denseTripleWeight_eq_endpoint_prod q r (ys i)).symm
  · simp only [measureReal_empty]
    exact Finset.prod_nonneg fun i _hi ↦ denseTripleWeight_nonneg q r (ys i)

lemma denseGlobalTupleEvent_measureReal_sum_le (q r : ℕ) :
    ∑ ys : X16 q r,
        denseMeasure.real (X25 q r ys) ≤
      (∑ y ∈ X6 q r, X26 q r y) ^ 20 := by
  classical
  calc
    ∑ ys : X16 q r,
        denseMeasure.real (X25 q r ys) ≤
        ∑ ys : X16 q r,
          ∏ i : Fin 20, X26 q r (ys i) := by
      apply Finset.sum_le_sum
      intro ys _hys
      exact denseGlobalTupleEvent_measureReal_le q r ys
    _ = (∑ y : DenseCenter q r, X26 q r y) ^ 20 := by
      symm
      simpa using sum_fun_prod_eq_pow (ι := Fin 20) (α := DenseCenter q r)
        (fun y ↦ X26 q r y)
    _ = (∑ y ∈ X6 q r, X26 q r y) ^ 20 := by
      congr 1
      rw [Finset.sum_subtype (X6 q r) (fun _ ↦ Iff.rfl)]

noncomputable def X31 (k : ℕ) : Set X2 :=
  ⋃ q ∈ X8 k, ⋃ r ∈ X8 k,
    ⋃ ys : X16 q r, X25 q r ys

lemma denseGlobalCollisionBad_measureReal_le_sum (k : ℕ) :
    denseMeasure.real (X31 k) ≤
      ∑ q ∈ X8 k, ∑ r ∈ X8 k,
        ∑ ys : X16 q r,
          denseMeasure.real (X25 q r ys) := by
  classical
  unfold X31
  calc
    denseMeasure.real
        (⋃ q ∈ X8 k, ⋃ r ∈ X8 k,
          ⋃ ys : X16 q r, X25 q r ys) ≤
      ∑ q ∈ X8 k,
        denseMeasure.real
          (⋃ r ∈ X8 k,
            ⋃ ys : X16 q r, X25 q r ys) :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ q ∈ X8 k, ∑ r ∈ X8 k,
        denseMeasure.real
          (⋃ ys : X16 q r, X25 q r ys) := by
      apply Finset.sum_le_sum
      intro q _hq
      exact measureReal_biUnion_finset_le _ _
    _ ≤ ∑ q ∈ X8 k, ∑ r ∈ X8 k,
        ∑ ys : X16 q r,
          denseMeasure.real (X25 q r ys) := by
      apply Finset.sum_le_sum
      intro q _hq
      apply Finset.sum_le_sum
      intro r _hr
      exact measureReal_iUnion_fintype_le _

lemma denseGlobalCollision_scale_identity (k : ℕ) :
    (Z k : ℝ) ^ 2 * (((1 / 2 : ℝ) ^ k) ^ 20) =
      (1 / 16 : ℝ) ^ k := by
  rw [Z, Nat.cast_pow, Nat.cast_ofNat]
  rw [pow_right_comm (256 : ℝ) k 2,
    pow_right_comm (1 / 2 : ℝ) k 20]
  rw [← mul_pow]
  norm_num

noncomputable def denseGlobalCollisionConstant : ℝ :=
  (256 : ℝ) ^ 2 * 28800 ^ 20

lemma denseGlobalCollisionBad_measureReal_le_geometric (k : ℕ) (hk : 1 ≤ k) :
    denseMeasure.real (X31 k) ≤
      denseGlobalCollisionConstant * (1 / 16 : ℝ) ^ k := by
  let W : ℝ := 28800 * (1 / 2 : ℝ) ^ k
  have hcard : ((X8 k).card : ℝ) ≤ 256 * Z k := by
    have h := zBlock_card_le_Z_succ k
    rw [Z_succ] at h
    exact_mod_cast h
  calc
    denseMeasure.real (X31 k) ≤
        ∑ q ∈ X8 k, ∑ r ∈ X8 k,
          ∑ ys : X16 q r,
            denseMeasure.real (X25 q r ys) :=
      denseGlobalCollisionBad_measureReal_le_sum k
    _ ≤ ∑ _q ∈ X8 k, ∑ _r ∈ X8 k, W ^ 20 := by
      apply Finset.sum_le_sum
      intro q hq
      apply Finset.sum_le_sum
      intro r hr
      calc
        ∑ ys : X16 q r,
            denseMeasure.real (X25 q r ys) ≤
            (∑ y ∈ X6 q r, X26 q r y) ^ 20 :=
          denseGlobalTupleEvent_measureReal_sum_le q r
        _ ≤ W ^ 20 := by
          apply pow_le_pow_left₀
          · exact Finset.sum_nonneg fun y _hy ↦ denseTripleWeight_nonneg q r y
          · exact denseTripleWeightSum_le hk hq hr
    _ = ((X8 k).card : ℝ) ^ 2 * W ^ 20 := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ ((256 : ℝ) * Z k) ^ 2 * W ^ 20 := by
      apply mul_le_mul_of_nonneg_right
      · exact pow_le_pow_left₀ (by positivity) hcard 2
      · positivity
    _ = denseGlobalCollisionConstant * (1 / 16 : ℝ) ^ k := by
      dsimp [W]
      calc
        ((256 : ℝ) * Z k) ^ 2 *
            (28800 * (1 / 2 : ℝ) ^ k) ^ 20 =
            ((256 : ℝ) ^ 2 * 28800 ^ 20) *
              ((Z k : ℝ) ^ 2 * (((1 / 2 : ℝ) ^ k) ^ 20)) := by ring
        _ = ((256 : ℝ) ^ 2 * 28800 ^ 20) * (1 / 16 : ℝ) ^ k := by
          rw [denseGlobalCollision_scale_identity]
        _ = denseGlobalCollisionConstant * (1 / 16 : ℝ) ^ k := rfl

lemma summable_denseGlobalCollisionBad_measureReal :
    Summable (fun k : ℕ ↦ denseMeasure.real (X31 k)) := by
  have hgeom : Summable (fun k : ℕ ↦
      denseGlobalCollisionConstant * (1 / 16 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  apply hgeom.of_norm_bounded_eventually_nat
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  exact denseGlobalCollisionBad_measureReal_le_geometric k hk

lemma tsum_denseGlobalCollisionBad_ne_top :
    (∑' k : ℕ, denseMeasure (X31 k)) ≠ ⊤ := by
  rw [show (fun k : ℕ ↦ denseMeasure (X31 k)) =
      (fun k ↦ ((denseMeasure (X31 k)).toNNReal : ENNReal)) by
    funext k
    exact (ENNReal.coe_toNNReal (measure_ne_top _ _)).symm]
  apply ENNReal.tsum_coe_ne_top_iff_summable_coe.2
  simpa only [Measure.real, ENNReal.coe_toNNReal_eq_toReal] using
    summable_denseGlobalCollisionBad_measureReal

noncomputable def X7
    (q r : ℕ) (ω : X2) : Finset ℕ := by
  classical
  exact (X6 q r).filter (fun y ↦
    ∀ j : Fin 3, X19 (X20 q r y j) ω = true)

lemma mem_denseGlobalCommonCenters {q r y : ℕ} {ω : X2} :
    y ∈ X7 q r ω ↔
      (y ≤ q ∧ y ≤ r) ∧
        ∀ j : Fin 3, X19 (X20 q r y j) ω = true := by
  classical
  simp [X7, mem_denseCenterDomain]

lemma denseGlobalCollisionBad_of_many {k q r : ℕ} {ω : X2}
    (hq : q ∈ X8 k) (hr : r ∈ X8 k) (hqr : q ≠ r)
    (hmany : 182 ≤ (X7 q r ω).card) :
    ω ∈ X31 k := by
  classical
  let S := X7 q r ω
  have hvalid : ∀ y ∈ S, y ≤ q ∧ y ≤ r := by
    intro y hy
    exact (mem_denseGlobalCommonCenters.1 hy).1
  obtain ⟨T, hTS, hTcard, hTthree, hTdisj⟩ :=
    exists_twenty_disjoint_triples hqr S hvalid hmany
  let eT : Fin 20 ≃ T := (T.equivFin.trans (finCongr hTcard)).symm
  let ys : X16 q r := fun i ↦
    ⟨(eT i : ℕ), mem_denseCenterDomain.2
      ((mem_denseGlobalCommonCenters.1 (hTS (eT i).property)).1)⟩
  have hysT (i : Fin 20) : (ys i : ℕ) ∈ T := (eT i).property
  have hcenter (i : Fin 20) : (ys i : ℕ) ∈ S := hTS (hysT i)
  have hendpoint_inj : Function.Injective (denseGlobalTupleEndpoint q r ys) := by
    rintro ⟨i, a⟩ ⟨j, b⟩ hab
    by_cases hij : i = j
    · subst j
      have hwithin : Function.Injective (X20 q r (ys i)) := by
        have hcard := hTthree (ys i) (hysT i)
        have hinjOn : Set.InjOn (X20 q r (ys i))
            (Finset.univ : Finset (Fin 3)) :=
          Finset.card_image_iff.mp (by simpa [X58] using hcard)
        exact fun a b hab ↦ hinjOn (Finset.mem_univ a) (Finset.mem_univ b) hab
      have : a = b := hwithin hab
      subst b
      rfl
    · have hdisj := hTdisj (ys i) (hysT i) (ys j) (hysT j) (by
          intro hy
          have := eT.injective (Subtype.ext hy)
          exact hij this)
      exfalso
      exact Finset.disjoint_left.1 hdisj
        (mem_tripleSet.2 ⟨a, rfl⟩)
        (mem_tripleSet.2 ⟨b, hab.symm⟩)
  have hgood : denseGlobalTupleGood q r ys := ⟨hqr, hendpoint_inj⟩
  unfold X31
  exact Set.mem_iUnion_of_mem q (Set.mem_iUnion_of_mem hq
    (Set.mem_iUnion_of_mem r (Set.mem_iUnion_of_mem hr
      (Set.mem_iUnion_of_mem ys (by
        rw [X25, if_pos hgood]
        rintro ⟨i, j⟩
        exact (mem_denseGlobalCommonCenters.1 (hcenter i)).2 j)))))

lemma ae_eventually_dense_global_collision_bound :
    ∀ᵐ ω ∂denseMeasure, ∀ᶠ k : ℕ in atTop,
      ∀ q ∈ X8 k, ∀ r ∈ X8 k, q ≠ r →
        (X7 q r ω).card < 182 := by
  have hae : ∀ᵐ ω ∂denseMeasure, ∀ᶠ k : ℕ in atTop,
      ω ∉ X31 k :=
    MeasureTheory.ae_eventually_notMem tsum_denseGlobalCollisionBad_ne_top
  filter_upwards [hae] with ω hω
  filter_upwards [hω] with k hk
  intro q hq r hr hqr
  by_contra hmany
  exact hk (denseGlobalCollisionBad_of_many hq hr hqr (by omega))

def X42 (ω : X2) : Set ℕ :=
  {n | X19 n ω = true}

noncomputable def X11 (lo m : ℕ) (ω : X2) :
    Finset (X4 lo m) :=
  Finset.univ.filter (fun i ↦ X9 lo m i ω = true)

lemma mem_densePresentPairs {lo m : ℕ} {ω : X2}
    {i : X4 lo m} :
    i ∈ X11 lo m ω ↔
      X19 i ω = true ∧ X19 (m - i) ω = true := by
  classical
  simp [X11, X9, Bool.and_eq_true]

lemma densePairSum_eq_presentPairs_card (lo m : ℕ) (ω : X2) :
    X34 lo m ω = (X11 lo m ω).card := by
  classical
  have aux : ∀ s : Finset (X4 lo m),
      (∑ i ∈ s, X21 (X9 lo m i) ω) =
        ((s.filter (fun i ↦ X9 lo m i ω = true)).card : ℝ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
        cases h : X9 lo m i ω <;>
          simp [Finset.sum_insert hi, Finset.filter_insert, X21, h, hi];
          ring
  unfold X34 X11
  simpa using aux Finset.univ

noncomputable def X30 (k : ℕ) (ω : X2) : Finset ℕ :=
  (X10 k).filter (fun n ↦ X19 n ω = true)

lemma mem_denseSelectedInitial {k n : ℕ} {ω : X2} :
    n ∈ X30 k ω ↔ n < Z (k + 1) ∧ X19 n ω = true := by
  classical
  simp [X30, X10]

lemma densePointSum_eq_selectedInitial_card (k : ℕ) (ω : X2) :
    X39 (X10 k) ω = (X30 k ω).card := by
  classical
  have aux : ∀ s : Finset ℕ,
      (∑ n ∈ s, X21 (X19 n) ω) =
        ((s.filter (fun n ↦ X19 n ω = true)).card : ℝ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert n s hn ih =>
        cases h : X19 n ω <;>
          simp [Finset.sum_insert hn, Finset.filter_insert, X21, h, hn];
          ring
  unfold X39 X30
  exact aux (X10 k)

lemma exists_dense_master_reservoir : ∃ ω : X2,
    (∀ᶠ k : ℕ in atTop, ∀ m ∈ X8 k,
      (4 : ℝ) ^ k / 40 < (X11 (m / 3) m ω).card) ∧
    (∀ᶠ k : ℕ in atTop,
      (X30 k ω).card < (64 : ℝ) ^ (k + 1)) ∧
    (∀ᶠ k : ℕ in atTop, ∀ q ∈ X8 k, ∀ r ∈ X8 k,
      q ≠ r → (X7 q r ω).card < 182) := by
  have hall := (ae_eventually_dense_pair_lower.and ae_eventually_dense_point_upper).and
    ae_eventually_dense_global_collision_bound
  obtain ⟨ω, ⟨⟨hpair, hpoint⟩, hcollision⟩⟩ := hall.exists
  refine ⟨ω, ?_, ?_, hcollision⟩
  · filter_upwards [hpair] with k hk m hm
    rw [← densePairSum_eq_presentPairs_card]
    exact hk m hm
  · filter_upwards [hpoint] with k hk
    rw [← densePointSum_eq_selectedInitial_card]
    exact hk

/-! Finite target selection for the staged construction. -/

def X3 (k : ℕ) : ℕ := 1000 * (k + 1)

def X48 (k : ℕ) : Finset ℕ :=
  Finset.Ico (20 * Z (X3 k)) (30 * Z (X3 k))

lemma mem_targetInterval {k b : ℕ} :
    b ∈ X48 k ↔
      20 * Z (X3 k) ≤ b ∧ b < 30 * Z (X3 k) := by
  simp [X48]

lemma targetInterval_card (k : ℕ) :
    (X48 k).card = 10 * Z (X3 k) := by
  rw [X48, Nat.card_Ico]
  omega

lemma targetStage_strictMono : StrictMono X3 := by
  intro a b hab
  unfold X3
  omega

lemma targetStage_gt (k : ℕ) : k < X3 k := by
  unfold X3
  omega

lemma source_succ_le_targetStage (k : ℕ) : k + 1 ≤ X3 k := by
  unfold X3
  omega

noncomputable def X60 (A S : Finset ℕ) : Finset ℤ :=
  (A.product S).image (fun p ↦ (p.1 : ℤ) - (p.2 : ℤ))

lemma mem_diffFinset {A S : Finset ℕ} {e : ℤ} :
    e ∈ X60 A S ↔
      ∃ a ∈ A, ∃ s ∈ S, (a : ℤ) - (s : ℤ) = e := by
  classical
  constructor
  · rw [X60, Finset.mem_image]
    rintro ⟨⟨a, s⟩, has, rfl⟩
    exact ⟨a, (Finset.mem_product.1 has).1,
      s, (Finset.mem_product.1 has).2, rfl⟩
  · rintro ⟨a, ha, s, hs, rfl⟩
    exact Finset.mem_image.2
      ⟨(a, s), Finset.mem_product.2 ⟨ha, hs⟩, rfl⟩

lemma sub_mem_diffFinset {A S : Finset ℕ} {a s : ℕ}
    (ha : a ∈ A) (hs : s ∈ S) :
    (a : ℤ) - (s : ℤ) ∈ X60 A S :=
  mem_diffFinset.2 ⟨a, ha, s, hs, rfl⟩

lemma diffFinset_card_le (A S : Finset ℕ) :
    (X60 A S).card ≤ A.card * S.card := by
  classical
  calc
    (X60 A S).card ≤ (A.product S).card := Finset.card_image_le
    _ = A.card * S.card := Finset.card_product A S

noncomputable def X40 (A S : Finset ℕ) : Finset ℤ :=
  X60 A S ∪ (X60 A S).image (-·)

lemma eq_of_pairwise_symmetricDiff_avoiding
    {P : Type*} {A S : Finset ℕ} (f : P → ℕ)
    (havoid : ∀ p q, p ≠ q →
      ((f p : ℤ) - (f q : ℤ)) ∉ X40 A S)
    {p q : P} {a s : ℕ} (ha : a ∈ A) (hs : s ∈ S)
    (heq : (f p : ℤ) - (f q : ℤ) = (a : ℤ) - (s : ℤ)) :
    p = q := by
  by_contra hpq
  apply havoid p q hpq
  rw [heq]
  exact Finset.mem_union.2 (Or.inl (sub_mem_diffFinset ha hs))

lemma symmetricDiffFinset_neg_mem {A S : Finset ℕ} {e : ℤ}
    (he : e ∈ X40 A S) :
    -e ∈ X40 A S := by
  classical
  simp only [X40, Finset.mem_union, Finset.mem_image] at he ⊢
  rcases he with he | ⟨d, hd, hde⟩
  · right
    exact ⟨e, he, rfl⟩
  · left
    subst e
    simpa using hd

lemma symmetricDiffFinset_card_le (A S : Finset ℕ) :
    (X40 A S).card ≤ 2 * (A.card * S.card) := by
  classical
  calc
    (X40 A S).card ≤
        (X60 A S).card + ((X60 A S).image (-·)).card :=
      Finset.card_union_le _ _
    _ ≤ (A.card * S.card) + (A.card * S.card) := by
      gcongr
      · exact diffFinset_card_le A S
      · exact Finset.card_image_le.trans (diffFinset_card_le A S)
    _ = 2 * (A.card * S.card) := by omega

noncomputable def X54 (A S : Finset ℕ) (x y : ℕ) : Prop :=
  x = y ∨ (x : ℤ) - (y : ℤ) ∈ X40 A S

noncomputable instance targetConflict_decidable (A S : Finset ℕ) :
    DecidableRel (X54 A S) := Classical.decRel _

lemma targetConflict_refl (A S : Finset ℕ) (x : ℕ) :
    X54 A S x x := Or.inl rfl

lemma targetConflict_symm (A S : Finset ℕ) {x y : ℕ}
    (h : X54 A S x y) : X54 A S y x := by
  rcases h with rfl | h
  · exact Or.inl rfl
  · right
    have hneg := symmetricDiffFinset_neg_mem h
    convert hneg using 1; ring

noncomputable def X56 (x : ℕ) (e : ℤ) : ℕ :=
  Int.toNat ((x : ℤ) - e)

lemma targetConflict_neighbors_card_le (A S Q : Finset ℕ) (x : ℕ) :
    (Q.filter (X54 A S x)).card ≤ 1 + 2 * (A.card * S.card) := by
  classical
  let E := X40 A S
  have hsub : Q.filter (X54 A S x) ⊆
      insert x (E.image (X56 x)) := by
    intro y hy
    have hyc := (Finset.mem_filter.1 hy).2
    rcases hyc with rfl | he
    · simp
    · have hnonneg : (0 : ℤ) ≤ (x : ℤ) - ((x : ℤ) - (y : ℤ)) := by
        simp
      have hyEq : X56 x ((x : ℤ) - (y : ℤ)) = y := by
        unfold X56
        have heq : (x : ℤ) - ((x : ℤ) - (y : ℤ)) = (y : ℤ) := by ring
        rw [heq]
        simp
      exact Finset.mem_insert.2 (Or.inr (Finset.mem_image.2
        ⟨(x : ℤ) - (y : ℤ), he, hyEq⟩))
  calc
    (Q.filter (X54 A S x)).card ≤
        (insert x (E.image (X56 x))).card := Finset.card_le_card hsub
    _ ≤ 1 + (E.image (X56 x)).card := by
      simpa [Nat.add_comm] using
        (Finset.card_insert_le x (E.image (X56 x)))
    _ ≤ 1 + E.card := Nat.add_le_add_left Finset.card_image_le 1
    _ ≤ 1 + 2 * (A.card * S.card) :=
      Nat.add_le_add_left (symmetricDiffFinset_card_le A S) 1

lemma exists_target_embedding
    {P : Type*} [Fintype P]
    (Q A S : Finset ℕ)
    (hsize : (1 + 2 * (A.card * S.card)) * Fintype.card P ≤ Q.card) :
    ∃ f : P → ℕ, Function.Injective f ∧
      (∀ p, f p ∈ Q) ∧
      ∀ p p', p ≠ p' →
        (f p : ℤ) - (f p' : ℤ) ∉ X40 A S := by
  classical
  let D := 1 + 2 * (A.card * S.card)
  obtain ⟨T, hTQ, hTcard, hTpair⟩ :=
    exists_pairwise_avoiding_of_mul_le_card (X54 A S)
      (@targetConflict_symm A S) D (by dsimp [D]; omega)
      (Fintype.card P) Q
      (fun x _hx ↦ targetConflict_refl A S x)
      (fun x _hx ↦ targetConflict_neighbors_card_le A S Q x)
      hsize
  have hcardP : Fintype.card P = Fintype.card T := by simp [hTcard]
  let e : P ≃ T := Fintype.equivOfCardEq hcardP
  refine ⟨fun p ↦ e p, fun p p' h ↦ e.injective (Subtype.ext h),
    fun p ↦ hTQ (e p).property, ?_⟩
  intro p p' hpp' hmem
  have hne : (e p : ℕ) ≠ e p' := by
    intro heq
    exact hpp' (e.injective (Subtype.ext heq))
  exact hTpair (e p) (e p).property (e p') (e p').property hne (Or.inr hmem)

/-! Canonical finite truncation and the finite state of the construction. -/

noncomputable def X67 {α : Type*} [DecidableEq α] (n : ℕ) (S : Finset α) : Finset α :=
  (S.toList.take n).toFinset

lemma firstN_subset {α : Type*} [DecidableEq α] (n : ℕ) (S : Finset α) :
    X67 n S ⊆ S := by
  intro x hx
  rw [X67, List.mem_toFinset] at hx
  exact Finset.mem_toList.1 (List.take_subset n S.toList hx)

lemma firstN_card {α : Type*} [DecidableEq α] (n : ℕ) (S : Finset α)
    (hn : n ≤ S.card) :
    (X67 n S).card = n := by
  rw [X67, List.toFinset_card_of_nodup]
  · simp [Finset.length_toList, hn]
  · exact (Finset.nodup_toList S).sublist (List.take_sublist n S.toList)

lemma firstN_card_le {α : Type*} [DecidableEq α] (n : ℕ) (S : Finset α) :
    (X67 n S).card ≤ n := by
  rw [X67, List.toFinset_card_of_nodup]
  · simp [Finset.length_toList]
  · exact (Finset.nodup_toList S).sublist (List.take_sublist n S.toList)

structure DenseBuildState where
  deleted : Finset ℕ
  added : Finset ℕ
  targets : Finset ℕ

def DenseBuildState.empty : DenseBuildState := ⟨∅, ∅, ∅⟩

def DenseBuildState.currentSet (ω : X2) (s : DenseBuildState) : Set ℕ :=
  (X42 ω \ (s.deleted : Set ℕ)) ∪ (s.added : Set ℕ)

noncomputable def DenseBuildState.currentPrefix
    (ω : X2) (s : DenseBuildState) (N : ℕ) : Finset ℕ :=
  by
    classical
    exact (Finset.range N).filter (fun x ↦ x ∈ s.currentSet ω)

lemma mem_currentPrefix {ω : X2} {s : DenseBuildState} {N x : ℕ} :
    x ∈ s.currentPrefix ω N ↔ x < N ∧ x ∈ s.currentSet ω := by
  classical
  simp [DenseBuildState.currentPrefix]

noncomputable def X41
    (ω : X2) (s : DenseBuildState) (m : ℕ) :
    Finset (X4 (m / 3) m) :=
  (X11 (m / 3) m ω).filter
    (fun i ↦ (i : ℕ) ∉ s.deleted ∧ m - (i : ℕ) ∉ s.deleted)

lemma mem_availableDensePairs {ω : X2} {s : DenseBuildState}
    {m : ℕ} {i : X4 (m / 3) m} :
    i ∈ X41 ω s m ↔
      i ∈ X11 (m / 3) m ω ∧
        (i : ℕ) ∉ s.deleted ∧ m - (i : ℕ) ∉ s.deleted := by
  classical
  simp [X41]

noncomputable def X22
    (ω : X2) (s : DenseBuildState) (k c : ℕ) :
    Finset (X4 (c / 3) c) :=
  X67 (k + 1) (X41 ω s c)

lemma chosenDensePairs_subset_available
    (ω : X2) (s : DenseBuildState) (k c : ℕ) :
    X22 ω s k c ⊆ X41 ω s c :=
  firstN_subset _ _

lemma chosenDensePairs_card (ω : X2) (s : DenseBuildState) (k c : ℕ)
    (hcard : k + 1 ≤ (X41 ω s c).card) :
    (X22 ω s k c).card = k + 1 :=
  firstN_card _ _ hcard

def X23 (K k : ℕ) (s : DenseBuildState) : Finset ℕ :=
  if K ≤ k then X8 k \ s.targets else ∅

lemma mem_stageCanaries {K k c : ℕ} {s : DenseBuildState} :
    c ∈ X23 K k s ↔ K ≤ k ∧ c ∈ X8 k ∧ c ∉ s.targets := by
  classical
  unfold X23
  by_cases hk : K ≤ k <;> simp [hk]

def boolFin2 (b : Bool) : Fin 2 := if b then 1 else 0

def X12 {c : ℕ} (i : X4 (c / 3) c)
    (b : Bool) : ℕ :=
  if b then c - (i : ℕ) else (i : ℕ)

lemma chosenPairEndpoint_eq_reprEndpoint {c : ℕ}
    (i : X4 (c / 3) c) (b : Bool) :
    X12 i b = X50 (c / 3) c ⟨i, boolFin2 b⟩ := by
  cases b <;> simp [X12, boolFin2, X50]

lemma chosenPairEndpoint_injective {c : ℕ}
    {ι : Type*} (i : ι → X4 (c / 3) c)
    (hi : Function.Injective i) (choice : ι → Bool) :
    Function.Injective (fun x ↦ X12 (i x) (choice x)) := by
  intro x y hxy
  have hp : (⟨i x, boolFin2 (choice x)⟩ :
      (a : X4 (c / 3) c) × Fin 2) =
      ⟨i y, boolFin2 (choice y)⟩ :=
    reprEndpoint_injective (c / 3) c (by
      simpa only [← chosenPairEndpoint_eq_reprEndpoint] using hxy)
  exact hi (congrArg Sigma.fst hp)

noncomputable def X33
    (ω : X2) (K k : ℕ) (s : DenseBuildState) : Finset ℕ := by
  classical
  exact (X23 K k s).biUnion fun c ↦
    (X22 ω s k c).biUnion fun i ↦ {(i : ℕ), c - (i : ℕ)}

lemma mem_stageEndpointPool {ω : X2} {K k : ℕ} {s : DenseBuildState}
    {x : ℕ} :
    x ∈ X33 ω K k s ↔
      ∃ c ∈ X23 K k s,
        ∃ i ∈ X22 ω s k c,
          x = (i : ℕ) ∨ x = c - (i : ℕ) := by
  classical
  simp only [X33, Finset.mem_biUnion, Finset.mem_insert,
    Finset.mem_singleton]

abbrev X38
    (ω : X2) (s : DenseBuildState) (k c : ℕ) :=
  {i : X4 (c / 3) c // i ∈ X22 ω s k c}

abbrev X13 (ω : X2) (K k : ℕ) (s : DenseBuildState) :=
  Σ c : {c // c ∈ X23 K k s},
    X38 ω s k c × (X38 ω s k c → Bool)

noncomputable def X15
    (ω : X2) (K k : ℕ) (s : DenseBuildState)
    (p : X13 ω K k s) : Finset ℕ := by
  classical
  exact ((Finset.univ : Finset (X38 ω s k p.1)).filter
      (fun i ↦ i ≠ p.2.1)).image
    (fun i : X38 ω s k p.1 ↦ X12 i.1 (p.2.2 i))

lemma mem_patternTransversal {ω : X2} {K k : ℕ} {s : DenseBuildState}
    {p : X13 ω K k s} {x : ℕ} :
    x ∈ X15 ω K k s p ↔
      ∃ i : X38 ω s k p.1,
        i ≠ p.2.1 ∧
          X12 (i : X4 (p.1 / 3) p.1) (p.2.2 i) = x := by
  classical
  unfold X15
  simp

lemma patternTransversal_subset_endpointPool
    (ω : X2) (K k : ℕ) (s : DenseBuildState)
    (p : X13 ω K k s) :
    X15 ω K k s p ⊆ X33 ω K k s := by
  intro x hx
  obtain ⟨i, _hiomit, rfl⟩ := mem_patternTransversal.1 hx
  rw [mem_stageEndpointPool]
  refine ⟨p.1, p.1.property, i, i.property, ?_⟩
  cases h : p.2.2 i <;> simp [X12]

lemma patternTransversal_card
    (ω : X2) (K k : ℕ) (s : DenseBuildState)
    (p : X13 ω K k s) :
    (X15 ω K k s p).card =
      (X22 ω s k p.1).card - 1 := by
  classical
  rw [X15, Finset.card_image_iff.mpr]
  · have hfilter :
        (Finset.univ.filter (fun i : X38 ω s k p.1 ↦ i ≠ p.2.1)) =
          Finset.univ.erase p.2.1 := by
        ext i
        simp
    rw [hfilter, Finset.card_erase_of_mem (Finset.mem_univ p.2.1)]
    simp
  · intro i hi j hj hij
    exact chosenPairEndpoint_injective (fun x :
      X38 ω s k p.1 ↦
        (x : X4 (p.1 / 3) p.1)) Subtype.val_injective p.2.2 hij

lemma stageEndpointPool_card_le
    (ω : X2) (K k : ℕ) (s : DenseBuildState) :
    (X33 ω K k s).card ≤
      2 * ((X23 K k s).card * (k + 1)) := by
  classical
  calc
    (X33 ω K k s).card ≤
        ∑ c ∈ X23 K k s,
          ∑ _i ∈ X22 ω s k c, 2 := by
      unfold X33
      refine (Finset.card_biUnion_le).trans ?_
      apply Finset.sum_le_sum
      intro c hc
      refine (Finset.card_biUnion_le).trans ?_
      apply Finset.sum_le_sum
      intro i hi
      exact (Finset.card_insert_le (i : ℕ) {c - (i : ℕ)}).trans (by simp)
    _ = ∑ c ∈ X23 K k s,
        2 * (X22 ω s k c).card := by simp [mul_comm]
    _ ≤ ∑ _c ∈ X23 K k s, 2 * (k + 1) := by
      apply Finset.sum_le_sum
      intro c hc
      gcongr
      exact firstN_card_le _ _
    _ = 2 * ((X23 K k s).card * (k + 1)) := by
      simp
      ring

lemma stagePattern_card_eq
    (ω : X2) (K k : ℕ) (s : DenseBuildState) :
    Fintype.card (X13 ω K k s) =
      ∑ c ∈ X23 K k s,
        (X22 ω s k c).card *
          2 ^ (X22 ω s k c).card := by
  classical
  simp only [Fintype.card_sigma, Finset.univ_eq_attach, Fintype.card_prod,
    Fintype.card_coe, Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_attach]
  exact Finset.sum_attach (X23 K k s)
    (fun c ↦ (X22 ω s k c).card *
      2 ^ (X22 ω s k c).card)

lemma stagePattern_card_le
    (ω : X2) (K k : ℕ) (s : DenseBuildState) :
    Fintype.card (X13 ω K k s) ≤
      (X23 K k s).card * ((k + 1) * 2 ^ (k + 1)) := by
  rw [stagePattern_card_eq]
  calc
    (∑ c ∈ X23 K k s,
        (X22 ω s k c).card *
          2 ^ (X22 ω s k c).card) ≤
        ∑ _c ∈ X23 K k s, (k + 1) * 2 ^ (k + 1) := by
      apply Finset.sum_le_sum
      intro c hc
      have hcard := firstN_card_le (k + 1) (X41 ω s c)
      exact Nat.mul_le_mul hcard (Nat.pow_le_pow_right (by omega) hcard)
    _ = (X23 K k s).card * ((k + 1) * 2 ^ (k + 1)) := by simp

def X5
    (ω : X2) (K k : ℕ) (s : DenseBuildState) : Prop :=
  (1 + 2 * ((s.currentPrefix ω (30 * Z (X3 k))).card *
      (X33 ω K k s).card)) *
      Fintype.card (X13 ω K k s) ≤ (X48 k).card

noncomputable def X14
    (ω : X2) (K k : ℕ) (s : DenseBuildState) :
    X13 ω K k s → ℕ := by
  classical
  by_cases h : X5 ω K k s
  · exact Classical.choose (exists_target_embedding
      (X48 k)
      (s.currentPrefix ω (30 * Z (X3 k)))
      (X33 ω K k s) h)
  · exact fun _ ↦ 20 * Z (X3 k)

lemma stageTarget_spec
    (ω : X2) (K k : ℕ) (s : DenseBuildState)
    (hsize : X5 ω K k s) :
    Function.Injective (X14 ω K k s) ∧
      (∀ p, X14 ω K k s p ∈ X48 k) ∧
      ∀ p p', p ≠ p' →
        ((X14 ω K k s p : ℤ) - (X14 ω K k s p' : ℤ)) ∉
          X40
            (s.currentPrefix ω (30 * Z (X3 k)))
            (X33 ω K k s) := by
  classical
  unfold X14
  rw [dif_pos hsize]
  exact Classical.choose_spec (exists_target_embedding
    (X48 k)
    (s.currentPrefix ω (30 * Z (X3 k)))
    (X33 ω K k s) hsize)

noncomputable def X32
    (ω : X2) (K k : ℕ) (s : DenseBuildState) : Finset ℕ := by
  classical
  exact Finset.univ.image (X14 ω K k s)

lemma mem_stageTargets {ω : X2} {K k : ℕ} {s : DenseBuildState}
    {b : ℕ} :
    b ∈ X32 ω K k s ↔
      ∃ p : X13 ω K k s, X14 ω K k s p = b := by
  classical
  simp [X32]

lemma stageTargets_subset_targetInterval
    (ω : X2) (K k : ℕ) (s : DenseBuildState)
    (hsize : X5 ω K k s) :
    X32 ω K k s ⊆ X48 k := by
  intro b hb
  obtain ⟨p, rfl⟩ := mem_stageTargets.1 hb
  exact (stageTarget_spec ω K k s hsize).2.1 p

noncomputable def X37
    (ω : X2) (s : DenseBuildState) (b : ℕ) : Finset ℕ := by
  classical
  exact (X29 (s.currentSet ω) b).image Prod.snd

lemma mem_oldHighEndpoints {ω : X2} {s : DenseBuildState} {b d : ℕ} :
    d ∈ X37 ω s b ↔
      ∃ p ∈ X29 (s.currentSet ω) b, p.2 = d := by
  classical
  simp [X37]

noncomputable def X44
    (ω : X2) (K k : ℕ) (s : DenseBuildState) : Finset ℕ :=
  (X32 ω K k s).biUnion (X37 ω s)

lemma mem_stageDeleted {ω : X2} {K k : ℕ} {s : DenseBuildState}
    {d : ℕ} :
    d ∈ X44 ω K k s ↔
      ∃ b ∈ X32 ω K k s,
        ∃ p ∈ X29 (s.currentSet ω) b, p.2 = d := by
  classical
  simp only [X44, Finset.mem_biUnion, mem_oldHighEndpoints]

noncomputable def X64
    (ω : X2) (K k : ℕ) (s : DenseBuildState)
    (p : X13 ω K k s) : Finset ℕ := by
  classical
  exact (X15 ω K k s p).image
    (fun x ↦ X14 ω K k s p - x)

lemma mem_patternAdded {ω : X2} {K k : ℕ} {s : DenseBuildState}
    {p : X13 ω K k s} {a : ℕ} :
    a ∈ X64 ω K k s p ↔
      ∃ x ∈ X15 ω K k s p,
        X14 ω K k s p - x = a := by
  classical
  simp [X64]

noncomputable def X45
    (ω : X2) (K k : ℕ) (s : DenseBuildState) : Finset ℕ := by
  classical
  exact Finset.univ.biUnion (X64 ω K k s)

lemma mem_stageAdded {ω : X2} {K k : ℕ} {s : DenseBuildState}
    {a : ℕ} :
    a ∈ X45 ω K k s ↔
      ∃ p : X13 ω K k s,
        ∃ x ∈ X15 ω K k s p,
          X14 ω K k s p - x = a := by
  classical
  simp only [X45, Finset.mem_biUnion, Finset.mem_univ, true_and,
    mem_patternAdded]

lemma patternAdded_card_le
    (ω : X2) (K k : ℕ) (s : DenseBuildState)
    (p : X13 ω K k s) :
    (X64 ω K k s p).card ≤ (X22 ω s k p.1).card - 1 := by
  exact Finset.card_image_le.trans (patternTransversal_card ω K k s p).le

lemma stageAdded_card_le
    (ω : X2) (K k : ℕ) (s : DenseBuildState) :
    (X45 ω K k s).card ≤
      Fintype.card (X13 ω K k s) * k := by
  classical
  calc
    (X45 ω K k s).card ≤
        ∑ p : X13 ω K k s, (X64 ω K k s p).card := by
      exact Finset.card_biUnion_le
    _ ≤ ∑ _p : X13 ω K k s, k := by
      apply Finset.sum_le_sum
      intro p hp
      exact (patternAdded_card_le ω K k s p).trans (by
        have hchosen : (X22 ω s k p.1).card ≤ k + 1 := by
          simpa [X22] using
            firstN_card_le (k + 1) (X41 ω s p.1)
        omega)
    _ = Fintype.card (X13 ω K k s) * k := by simp

noncomputable def X46
    (ω : X2) (K k : ℕ) (s : DenseBuildState) : DenseBuildState where
  deleted := s.deleted ∪ X44 ω K k s
  added := (s.added \ X44 ω K k s) ∪ X45 ω K k s
  targets := s.targets ∪ X32 ω K k s

noncomputable def X0 (ω : X2) (K : ℕ) : ℕ → DenseBuildState
  | 0 => DenseBuildState.empty
  | k + 1 => X46 ω K k (X0 ω K k)

@[simp] lemma denseBuildState_zero (ω : X2) (K : ℕ) :
    X0 ω K 0 = DenseBuildState.empty := rfl

@[simp] lemma denseBuildState_succ (ω : X2) (K k : ℕ) :
    X0 ω K (k + 1) =
      X46 ω K k (X0 ω K k) := rfl

noncomputable def X62 (ω : X2) (K k : ℕ) : Finset ℕ :=
  X32 ω K k (X0 ω K k)

noncomputable def X59 (ω : X2) (K k : ℕ) : Finset ℕ :=
  X23 K k (X0 ω K k)

noncomputable def X52 (ω : X2) (K k : ℕ) : Finset ℕ :=
  X44 ω K k (X0 ω K k)

noncomputable def X65 (ω : X2) (K k : ℕ) : Finset ℕ :=
  X45 ω K k (X0 ω K k)

def finalDeleted (ω : X2) (K : ℕ) : Set ℕ :=
  X63 (X52 ω K)

def finalAdded (ω : X2) (K : ℕ) : Set ℕ :=
  X63 (X65 ω K)

def X18 (ω : X2) (K : ℕ) : Set ℕ :=
  (X42 ω \ finalDeleted ω K) ∪ finalAdded ω K

noncomputable def X51 (ω : X2) (K : ℕ) : ℕ → Finset ℕ
  | n => if 10 ≤ n then X62 ω K (n - 10) else ∅

noncomputable def finalCanaryBlocks (ω : X2) (K : ℕ) : ℕ → Finset ℕ :=
  X59 ω K

@[simp] lemma finalTargetBlocks_add_ten (ω : X2) (K n : ℕ) :
    X51 ω K (n + 10) = X62 ω K n := by
  simp [X51]

lemma stageEndpointPool_lt_Z
    {ω : X2} {K k : ℕ} {s : DenseBuildState} {x : ℕ}
    (hx : x ∈ X33 ω K k s) :
    x < Z (k + 1) := by
  obtain ⟨c, hc, i, hi, hxi⟩ := mem_stageEndpointPool.1 hx
  have hcz : c < Z (k + 1) := (mem_zBlock.1 (mem_stageCanaries.1 hc).2.1).2
  rcases hxi with hxi | hxi
  · subst x
    have hii := Finset.mem_filter.1 i.property
    exact (Finset.mem_Icc.1 hii.1).2.trans_lt hcz
  · subst x
    exact (Nat.sub_le c i).trans_lt hcz

lemma patternTransversal_lt_Z
    {ω : X2} {K k : ℕ} {s : DenseBuildState}
    {p : X13 ω K k s} {x : ℕ}
    (hx : x ∈ X15 ω K k s p) :
    x < Z (k + 1) :=
  stageEndpointPool_lt_Z (patternTransversal_subset_endpointPool ω K k s p hx)

lemma stageDeleted_mem_zBlock
    {ω : X2} {K k : ℕ} {s : DenseBuildState}
    (hsize : X5 ω K k s) {d : ℕ}
    (hd : d ∈ X44 ω K k s) :
    d ∈ X8 (X3 k) := by
  obtain ⟨b, hb, p, hp, rfl⟩ := mem_stageDeleted.1 hd
  have hbI := stageTargets_subset_targetInterval ω K k s hsize hb
  have hbnds := mem_targetInterval.1 hbI
  have hp' := mem_unordRepr.1 hp
  have hdouble : 20 * Z (X3 k) ≤ 2 * p.2 := by
    calc
      20 * Z (X3 k) ≤ b := hbnds.1
      _ = p.1 + p.2 := hp'.2.2.2.symm
      _ ≤ p.2 + p.2 := Nat.add_le_add_right hp'.1 p.2
      _ = 2 * p.2 := by omega
  rw [mem_zBlock]
  constructor
  · omega
  · calc
      p.2 ≤ b := by omega
      _ < 30 * Z (X3 k) := hbnds.2
      _ < Z (X3 k + 1) := by
        rw [Z_succ]
        have := Z_pos (X3 k)
        omega

lemma stageDeleted_bounds
    {ω : X2} {K k : ℕ} {s : DenseBuildState}
    (hsize : X5 ω K k s) {d : ℕ}
    (hd : d ∈ X44 ω K k s) :
    10 * Z (X3 k) ≤ d ∧ d < 30 * Z (X3 k) := by
  obtain ⟨b, hb, p, hp, rfl⟩ := mem_stageDeleted.1 hd
  have hbnds := mem_targetInterval.1
    (stageTargets_subset_targetInterval ω K k s hsize hb)
  have hp' := mem_unordRepr.1 hp
  constructor
  · have hdouble : 20 * Z (X3 k) ≤ 2 * p.2 := by
      calc
        20 * Z (X3 k) ≤ b := hbnds.1
        _ = p.1 + p.2 := hp'.2.2.2.symm
        _ ≤ p.2 + p.2 := Nat.add_le_add_right hp'.1 p.2
        _ = 2 * p.2 := by omega
    omega
  · exact (show p.2 ≤ b by omega).trans_lt hbnds.2

lemma stageAdded_mem_zBlock
    {ω : X2} {K k : ℕ} {s : DenseBuildState}
    (hsize : X5 ω K k s) {a : ℕ}
    (ha : a ∈ X45 ω K k s) :
    a ∈ X8 (X3 k) := by
  obtain ⟨p, x, hx, rfl⟩ := mem_stageAdded.1 ha
  have hbI := (stageTarget_spec ω K k s hsize).2.1 p
  have hbnds := mem_targetInterval.1 hbI
  have hxlt := patternTransversal_lt_Z hx
  have hZle : Z (k + 1) ≤ Z (X3 k) :=
    Z_mono (source_succ_le_targetStage k)
  rw [mem_zBlock]
  constructor
  · have hxle : x ≤ Z (X3 k) := hxlt.le.trans hZle
    omega
  · calc
      X14 ω K k s p - x ≤ X14 ω K k s p := Nat.sub_le _ _
      _ < 30 * Z (X3 k) := hbnds.2
      _ < Z (X3 k + 1) := by
        rw [Z_succ]
        have := Z_pos (X3 k)
        omega

lemma stageAdded_bounds
    {ω : X2} {K k : ℕ} {s : DenseBuildState}
    (hsize : X5 ω K k s) {a : ℕ}
    (ha : a ∈ X45 ω K k s) :
    19 * Z (X3 k) ≤ a ∧ a < 30 * Z (X3 k) := by
  obtain ⟨p, x, hx, rfl⟩ := mem_stageAdded.1 ha
  have hbnds := mem_targetInterval.1
    ((stageTarget_spec ω K k s hsize).2.1 p)
  have hxlt := patternTransversal_lt_Z hx
  have hZle : Z (k + 1) ≤ Z (X3 k) :=
    Z_mono (source_succ_le_targetStage k)
  constructor
  · have hxle : x ≤ Z (X3 k) := hxlt.le.trans hZle
    omega
  · exact (Nat.sub_le _ _).trans_lt hbnds.2

lemma stageTargets_mem_zBlock
    {ω : X2} {K k : ℕ} {s : DenseBuildState}
    (hsize : X5 ω K k s) {b : ℕ}
    (hb : b ∈ X32 ω K k s) :
    b ∈ X8 (X3 k) := by
  have hbnds := mem_targetInterval.1
    (stageTargets_subset_targetInterval ω K k s hsize hb)
  rw [mem_zBlock]
  constructor
  · have hz := Z_pos (X3 k)
    omega
  · calc
      b < 30 * Z (X3 k) := hbnds.2
      _ < Z (X3 k + 1) := by
        rw [Z_succ]
        have := Z_pos (X3 k)
        omega

lemma stageCanaries_card_le_Z
    (K k : ℕ) (s : DenseBuildState) :
    (X23 K k s).card ≤ Z (k + 1) := by
  calc
    (X23 K k s).card ≤ (X8 k).card := by
      apply Finset.card_le_card
      intro c hc
      exact (mem_stageCanaries.1 hc).2.1
    _ ≤ Z (k + 1) := zBlock_card_le_Z_succ k

lemma stagePattern_card_le_two_pow
    (ω : X2) (K k : ℕ) (s : DenseBuildState) :
    Fintype.card (X13 ω K k s) ≤ 2 ^ (10 * (k + 1)) := by
  let u := k + 1
  have hcan : (X23 K k s).card ≤ 2 ^ (8 * u) := by
    simpa [u, Z_eq_two_pow] using stageCanaries_card_le_Z K k s
  have hu : u ≤ 2 ^ u := nat_le_two_pow u
  calc
    Fintype.card (X13 ω K k s) ≤
        (X23 K k s).card * (u * 2 ^ u) := by
      simpa [u] using stagePattern_card_le ω K k s
    _ ≤ 2 ^ (8 * u) * (2 ^ u * 2 ^ u) :=
      Nat.mul_le_mul hcan (Nat.mul_le_mul hu le_rfl)
    _ = 2 ^ (10 * u) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    _ = 2 ^ (10 * (k + 1)) := rfl

lemma stageAdded_card_le_two_pow
    (ω : X2) (K k : ℕ) (s : DenseBuildState) :
    (X45 ω K k s).card ≤ 2 ^ (11 * (k + 1)) := by
  have hk : k ≤ 2 ^ (k + 1) :=
    (nat_le_two_pow k).trans (Nat.pow_le_pow_right (by decide) (by omega))
  calc
    (X45 ω K k s).card ≤
        Fintype.card (X13 ω K k s) * k :=
      stageAdded_card_le ω K k s
    _ ≤ 2 ^ (10 * (k + 1)) * 2 ^ (k + 1) :=
      Nat.mul_le_mul (stagePattern_card_le_two_pow ω K k s) hk
    _ = 2 ^ (11 * (k + 1)) := by
      rw [← pow_add]
      congr 1
      omega

lemma denseBuildState_added_card_le
    (ω : X2) (K k : ℕ) :
    (X0 ω K k).added.card ≤ 2 ^ (12 * k) := by
  induction k with
  | zero => simp [DenseBuildState.empty]
  | succ k ih =>
      have hold : (X0 ω K k).added.card ≤ 2 ^ (12 * k) := ih
      have hnew := stageAdded_card_le_two_pow ω K k (X0 ω K k)
      have hcard :
          (((X0 ω K k).added \
              X44 ω K k (X0 ω K k)) ∪
            X45 ω K k (X0 ω K k)).card ≤
            (X0 ω K k).added.card +
              (X45 ω K k (X0 ω K k)).card :=
        (Finset.card_union_le _ _).trans
          (Nat.add_le_add_right
            (Finset.card_le_card (Finset.sdiff_subset)) _)
      rw [denseBuildState_succ, X46]
      calc
        (((X0 ω K k).added \
            X44 ω K k (X0 ω K k)) ∪
            X45 ω K k (X0 ω K k)).card ≤
            (X0 ω K k).added.card +
              (X45 ω K k (X0 ω K k)).card := hcard
        _ ≤ 2 ^ (12 * k) + 2 ^ (11 * (k + 1)) := Nat.add_le_add hold hnew
        _ ≤ 2 ^ (12 * k + 11) + 2 ^ (12 * k + 11) := by
          apply Nat.add_le_add
          · exact Nat.pow_le_pow_right (by decide) (by omega)
          · exact Nat.pow_le_pow_right (by decide) (by omega)
        _ = 2 ^ (12 * (k + 1)) := by
          calc
            2 ^ (12 * k + 11) + 2 ^ (12 * k + 11) =
                2 * 2 ^ (12 * k + 11) := by omega
            _ = 2 ^ ((12 * k + 11) + 1) := by
              conv_rhs => rw [pow_succ]
              exact Nat.mul_comm _ _
            _ = 2 ^ (12 * (k + 1)) := by congr 1

lemma stageTargets_card_le_two_pow
    (ω : X2) (K k : ℕ) (s : DenseBuildState) :
    (X32 ω K k s).card ≤ 2 ^ (10 * (k + 1)) := by
  exact Finset.card_image_le.trans (stagePattern_card_le_two_pow ω K k s)

lemma currentPrefix_card_le_selected_add
    (ω : X2) (s : DenseBuildState) (t N : ℕ)
    (hN : N ≤ Z (t + 1)) :
    (s.currentPrefix ω N).card ≤
      (X30 t ω).card + s.added.card := by
  classical
  have hsub : s.currentPrefix ω N ⊆ X30 t ω ∪ s.added := by
    intro x hx
    have hx' := mem_currentPrefix.1 hx
    rcases hx'.2 with hxR | hxadd
    · exact Finset.mem_union.2 (Or.inl (mem_denseSelectedInitial.2
        ⟨hx'.1.trans_le hN, hxR.1⟩))
    · exact Finset.mem_union.2 (Or.inr hxadd)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

lemma endpointPool_card_le_two_pow
    (ω : X2) (K k : ℕ) (s : DenseBuildState) :
    (X33 ω K k s).card ≤ 2 ^ (10 * (k + 1)) := by
  let u := k + 1
  have hcan : (X23 K k s).card ≤ 2 ^ (8 * u) := by
    simpa [u, Z_eq_two_pow] using stageCanaries_card_le_Z K k s
  have hu : u ≤ 2 ^ u := nat_le_two_pow u
  calc
    (X33 ω K k s).card ≤
        2 * ((X23 K k s).card * u) := by
      simpa [u] using stageEndpointPool_card_le ω K k s
    _ ≤ 2 ^ 1 * (2 ^ (8 * u) * 2 ^ u) := by
      exact Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul hcan hu)
    _ = 2 ^ (9 * u + 1) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    _ ≤ 2 ^ (10 * u) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 2 ^ (10 * (k + 1)) := rfl

lemma currentPrefix_target_card_le_two_pow
    (ω : X2) (K k : ℕ)
    (hpoint : (X30 (X3 k) ω).card ≤
      64 ^ (X3 k + 1)) :
    ((X0 ω K k).currentPrefix ω
      (30 * Z (X3 k))).card ≤ 2 ^ (7000 * (k + 1)) := by
  let u := k + 1
  let t := X3 k
  have ht : t = 1000 * u := rfl
  have hN : 30 * Z t ≤ Z (t + 1) := by
    rw [Z_succ]
    have := Z_pos t
    omega
  have hprefix := currentPrefix_card_le_selected_add ω
    (X0 ω K k) t (30 * Z t) hN
  have hselected : (X30 t ω).card ≤ 2 ^ (6999 * u) := by
    calc
      (X30 t ω).card ≤ 64 ^ (t + 1) := hpoint
      _ = 2 ^ (6 * (t + 1)) := by
        rw [show 64 = 2 ^ 6 by norm_num, ← pow_mul]
      _ ≤ 2 ^ (6999 * u) := Nat.pow_le_pow_right (by decide) (by
        rw [ht]
        omega)
  have hadd : (X0 ω K k).added.card ≤ 2 ^ (6999 * u) :=
    (denseBuildState_added_card_le ω K k).trans
      (Nat.pow_le_pow_right (by decide) (by dsimp [u]; omega))
  calc
    ((X0 ω K k).currentPrefix ω (30 * Z t)).card ≤
        (X30 t ω).card +
          (X0 ω K k).added.card := hprefix
    _ ≤ 2 ^ (6999 * u) + 2 ^ (6999 * u) := Nat.add_le_add hselected hadd
    _ = 2 ^ (6999 * u + 1) := by
      calc
        2 ^ (6999 * u) + 2 ^ (6999 * u) = 2 * 2 ^ (6999 * u) := by omega
        _ = 2 ^ (6999 * u + 1) := by
          conv_rhs => rw [pow_succ]
          exact Nat.mul_comm _ _
    _ ≤ 2 ^ (7000 * u) := Nat.pow_le_pow_right (by decide) (by omega)

lemma targetSizeCondition_of_point_bound
    (ω : X2) (K k : ℕ)
    (hpoint : (X30 (X3 k) ω).card ≤
      64 ^ (X3 k + 1)) :
    X5 ω K k (X0 ω K k) := by
  let u := k + 1
  let A := ((X0 ω K k).currentPrefix ω
    (30 * Z (X3 k))).card
  let S := (X33 ω K k (X0 ω K k)).card
  let P := Fintype.card (X13 ω K k (X0 ω K k))
  have hA : A ≤ 2 ^ (7000 * u) := by
    simpa [A, u] using currentPrefix_target_card_le_two_pow ω K k hpoint
  have hS : S ≤ 2 ^ (10 * u) := by
    simpa [S, u] using endpointPool_card_le_two_pow ω K k (X0 ω K k)
  have hP : P ≤ 2 ^ (10 * u) := by
    simpa [P, u] using stagePattern_card_le_two_pow ω K k (X0 ω K k)
  have hAS : A * S ≤ 2 ^ (7010 * u) := by
    calc
      A * S ≤ 2 ^ (7000 * u) * 2 ^ (10 * u) := Nat.mul_le_mul hA hS
      _ = 2 ^ (7010 * u) := by
        rw [← pow_add]
        congr 1
        omega
  have hD : 1 + 2 * (A * S) ≤ 2 ^ (7020 * u) := by
    have hbase : 1 ≤ 2 ^ (7011 * u) := by
      have hp : 0 < 2 ^ (7011 * u) := pow_pos (by decide) _
      omega
    have htwo : 2 * (A * S) ≤ 2 ^ (7011 * u) := by
      calc
        2 * (A * S) ≤ 2 * 2 ^ (7010 * u) := Nat.mul_le_mul_left 2 hAS
        _ = 2 ^ (7010 * u + 1) := by
          conv_rhs => rw [pow_succ]
          exact Nat.mul_comm _ _
        _ ≤ 2 ^ (7011 * u) := Nat.pow_le_pow_right (by decide) (by omega)
    calc
      1 + 2 * (A * S) ≤ 2 ^ (7011 * u) + 2 ^ (7011 * u) :=
        Nat.add_le_add hbase htwo
      _ = 2 ^ (7011 * u + 1) := by
        calc
          2 ^ (7011 * u) + 2 ^ (7011 * u) = 2 * 2 ^ (7011 * u) := by omega
          _ = 2 ^ (7011 * u + 1) := by
            conv_rhs => rw [pow_succ]
            exact Nat.mul_comm _ _
      _ ≤ 2 ^ (7020 * u) := Nat.pow_le_pow_right (by decide) (by omega)
  have hDP : (1 + 2 * (A * S)) * P ≤ 2 ^ (7030 * u) := by
    calc
      (1 + 2 * (A * S)) * P ≤ 2 ^ (7020 * u) * 2 ^ (10 * u) :=
        Nat.mul_le_mul hD hP
      _ = 2 ^ (7030 * u) := by
        rw [← pow_add]
        congr 1
        omega
  have hQ : 2 ^ (7030 * u) ≤ (X48 k).card := by
    rw [targetInterval_card, Z_eq_two_pow]
    calc
      2 ^ (7030 * u) ≤ 2 ^ (8000 * u) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ 10 * 2 ^ (8 * X3 k) := by
        have ht : 8 * X3 k = 8000 * u := by
          dsimp [X3, u]
          omega
        rw [ht]
        have hp : 0 < 2 ^ (8000 * u) := pow_pos (by decide) _
        omega
  exact hDP.trans hQ

lemma denseStageStep_currentSet
    (ω : X2) (K k : ℕ) (s : DenseBuildState) :
    (X46 ω K k s).currentSet ω =
      (s.currentSet ω \ (X44 ω K k s : Set ℕ)) ∪
        (X45 ω K k s : Set ℕ) := by
  ext x
  simp only [DenseBuildState.currentSet, X46, Set.mem_union,
    Set.mem_sdiff, Finset.mem_coe, Finset.mem_union, Finset.mem_sdiff]
  aesop

lemma stageAdded_decompose
    {ω : X2} {K k : ℕ} {s : DenseBuildState}
    (hsize : X5 ω K k s) {a : ℕ}
    (ha : a ∈ X45 ω K k s) :
    ∃ p : X13 ω K k s,
      ∃ x ∈ X15 ω K k s p,
        a + x = X14 ω K k s p := by
  obtain ⟨p, x, hx, hax⟩ := mem_stageAdded.1 ha
  refine ⟨p, x, hx, ?_⟩
  have hbnds := mem_targetInterval.1
    ((stageTarget_spec ω K k s hsize).2.1 p)
  have hxlt := patternTransversal_lt_Z hx
  have hZle : Z (k + 1) ≤ Z (X3 k) :=
    Z_mono (source_succ_le_targetStage k)
  have hxb : x ≤ X14 ω K k s p := by omega
  omega

lemma two_stageAdded_sum_gt_target
    {ω : X2} {K k : ℕ} {s : DenseBuildState}
    (hsize : X5 ω K k s)
    {a₁ a₂ : ℕ} (ha₁ : a₁ ∈ X45 ω K k s)
    (ha₂ : a₂ ∈ X45 ω K k s)
    (p : X13 ω K k s) :
    X14 ω K k s p < a₁ + a₂ := by
  have h₁ := (stageAdded_bounds hsize ha₁).1
  have h₂ := (stageAdded_bounds hsize ha₂).1
  have hb := (mem_targetInterval.1
    ((stageTarget_spec ω K k s hsize).2.1 p)).2
  have hz := Z_pos (X3 k)
  omega

lemma cross_stageAdded_eq_source
    {ω : X2} {K k : ℕ} {s : DenseBuildState}
    (hsize : X5 ω K k s)
    {p q : X13 ω K k s} {a z x : ℕ}
    (ha : a + x = X14 ω K k s q)
    (hx : x ∈ X15 ω K k s q)
    (hz : z ∈ s.currentSet ω)
    (hsum : z + a = X14 ω K k s p) :
    q = p ∧ z = x := by
  have hpb := (mem_targetInterval.1
    ((stageTarget_spec ω K k s hsize).2.1 p)).2
  have hzlt : z < 30 * Z (X3 k) := by omega
  have hzpre : z ∈ s.currentPrefix ω (30 * Z (X3 k)) :=
    mem_currentPrefix.2 ⟨hzlt, hz⟩
  have hxpool := patternTransversal_subset_endpointPool ω K k s q hx
  have haZ : (a : ℤ) + (x : ℤ) = (X14 ω K k s q : ℤ) := by
    exact_mod_cast ha
  have hsumZ : (z : ℤ) + (a : ℤ) = (X14 ω K k s p : ℤ) := by
    exact_mod_cast hsum
  have heq :
      (X14 ω K k s p : ℤ) - (X14 ω K k s q : ℤ) =
        (z : ℤ) - (x : ℤ) := by
    omega
  have hpq : p = q := eq_of_pairwise_symmetricDiff_avoiding
    (X14 ω K k s) (stageTarget_spec ω K k s hsize).2.2
    hzpre hxpool heq
  have hqp : q = p := hpq.symm
  subst q
  exact ⟨rfl, by omega⟩

lemma stageTarget_representation_hits_transversal
    {ω : X2} {K k : ℕ} {s : DenseBuildState}
    (hsize : X5 ω K k s)
    (p : X13 ω K k s) {r : ℕ × ℕ}
    (hr : r ∈ X29 ((X46 ω K k s).currentSet ω)
      (X14 ω K k s p)) :
    r.1 ∈ X15 ω K k s p ∨
      r.2 ∈ X15 ω K k s p := by
  have hr' := mem_unordRepr.1 hr
  have hr1 := hr'.2.1
  have hr2 := hr'.2.2.1
  rw [denseStageStep_currentSet] at hr1 hr2
  rcases hr1 with hr1old | hr1add
  · rcases hr2 with hr2old | hr2add
    · exfalso
      have hrold : r ∈ X29 (s.currentSet ω)
          (X14 ω K k s p) :=
        mem_unordRepr.2 ⟨hr'.1, hr1old.1, hr2old.1, hr'.2.2.2⟩
      have hb : X14 ω K k s p ∈ X32 ω K k s :=
        mem_stageTargets.2 ⟨p, rfl⟩
      have hd : r.2 ∈ X44 ω K k s :=
        mem_stageDeleted.2 ⟨X14 ω K k s p, hb, r, hrold, rfl⟩
      exact hr2old.2 hd
    · obtain ⟨q, x, hx, hax⟩ := stageAdded_decompose hsize hr2add
      have hcross := cross_stageAdded_eq_source hsize hax hx hr1old.1
        (by simpa [add_comm] using hr'.2.2.2)
      rcases hcross with ⟨rfl, hzx⟩
      exact Or.inl (hzx ▸ hx)
  · rcases hr2 with hr2old | hr2add
    · obtain ⟨q, x, hx, hax⟩ := stageAdded_decompose hsize hr1add
      have hcross := cross_stageAdded_eq_source hsize hax hx hr2old.1
        (by simpa [add_comm] using hr'.2.2.2)
      rcases hcross with ⟨rfl, hzx⟩
      exact Or.inr (hzx ▸ hx)
    · exfalso
      have htoo := two_stageAdded_sum_gt_target hsize hr1add hr2add p
      omega

lemma mem_denseBuildState_deleted_iff
    {ω : X2} {K n x : ℕ} :
    x ∈ (X0 ω K n).deleted ↔
      ∃ j < n, x ∈ X52 ω K j := by
  induction n with
  | zero => simp [DenseBuildState.empty]
  | succ n ih =>
      rw [denseBuildState_succ]
      simp only [X46, Finset.mem_union, ih, X52]
      constructor
      · rintro (⟨j, hj, hx⟩ | hx)
        · exact ⟨j, hj.trans (Nat.lt_succ_self n), hx⟩
        · exact ⟨n, Nat.lt_succ_self n, hx⟩
      · rintro ⟨j, hj, hx⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact Or.inl ⟨j, hj, hx⟩
        · exact Or.inr hx

lemma mem_denseBuildState_targets_iff
    {ω : X2} {K n x : ℕ} :
    x ∈ (X0 ω K n).targets ↔
      ∃ j < n, x ∈ X62 ω K j := by
  induction n with
  | zero => simp [DenseBuildState.empty]
  | succ n ih =>
      rw [denseBuildState_succ]
      simp only [X46, Finset.mem_union, ih, X62]
      constructor
      · rintro (⟨j, hj, hx⟩ | hx)
        · exact ⟨j, hj.trans (Nat.lt_succ_self n), hx⟩
        · exact ⟨n, Nat.lt_succ_self n, hx⟩
      · rintro ⟨j, hj, hx⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact Or.inl ⟨j, hj, hx⟩
        · exact Or.inr hx

lemma denseBuildState_added_mem_stage
    {ω : X2} {K n x : ℕ}
    (hx : x ∈ (X0 ω K n).added) :
    ∃ j < n, x ∈ X65 ω K j := by
  induction n with
  | zero => simp [DenseBuildState.empty] at hx
  | succ n ih =>
      rw [denseBuildState_succ] at hx
      simp only [X46, Finset.mem_union, Finset.mem_sdiff] at hx
      rcases hx with hx | hx
      · obtain ⟨j, hj, hxj⟩ := ih hx.1
        exact ⟨j, hj.trans (Nat.lt_succ_self n), hxj⟩
      · exact ⟨n, Nat.lt_succ_self n, hx⟩

lemma targetStage_lt_of_lt {i j : ℕ} (hij : i < j) :
    X3 i < X3 j := targetStage_strictMono hij

lemma zBlock_disjoint_of_lt {i j : ℕ} (hij : i < j) :
    Disjoint (X8 i) (X8 j) := by
  apply Finset.disjoint_left.2
  intro x hxi hxj
  have hi := mem_zBlock.1 hxi
  have hj := mem_zBlock.1 hxj
  have hsucc : i + 1 ≤ j := Nat.succ_le_iff.2 hij
  have hZ := Z_mono hsucc
  omega

lemma buildAdded_disjoint_buildDeleted
    (ω : X2) (K : ℕ)
    (hsize : ∀ j, X5 ω K j (X0 ω K j))
    {i j : ℕ} (hij : i ≠ j) :
    Disjoint (X65 ω K i) (X52 ω K j) := by
  apply Finset.disjoint_left.2
  intro x hxi hxj
  have hi : x ∈ X8 (X3 i) :=
    stageAdded_mem_zBlock (hsize i) hxi
  have hj : x ∈ X8 (X3 j) :=
    stageDeleted_mem_zBlock (hsize j) hxj
  rcases lt_or_gt_of_ne hij with hij | hji
  · exact Finset.disjoint_left.1
      (zBlock_disjoint_of_lt (targetStage_lt_of_lt hij)) hi hj
  · exact Finset.disjoint_left.1
      (zBlock_disjoint_of_lt (targetStage_lt_of_lt hji)) hj hi

lemma mem_denseBuildState_added_iff
    (ω : X2) (K : ℕ)
    (hsize : ∀ j, X5 ω K j (X0 ω K j))
    {n x : ℕ} :
    x ∈ (X0 ω K n).added ↔
      ∃ j < n, x ∈ X65 ω K j := by
  constructor
  · exact denseBuildState_added_mem_stage
  · rintro ⟨j, hj, hxj⟩
    induction n with
    | zero => omega
    | succ n ih =>
        rw [denseBuildState_succ]
        simp only [X46, Finset.mem_union, Finset.mem_sdiff]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · left
          refine ⟨ih hj, ?_⟩
          intro hdel
          exact Finset.disjoint_left.1
            (buildAdded_disjoint_buildDeleted ω K hsize (by omega : j ≠ n)) hxj hdel
        · exact Or.inr hxj

lemma future_buildDeleted_not_mem
    (ω : X2) (K : ℕ)
    (hsize : ∀ j, X5 ω K j (X0 ω K j))
    {n j x : ℕ} (hnj : n ≤ j) (hxlt : x < Z (X3 n)) :
    x ∉ X52 ω K j := by
  intro hx
  have hxblock : x ∈ X8 (X3 j) :=
    stageDeleted_mem_zBlock (hsize j) hx
  have hxlow := (mem_zBlock.1 hxblock).1
  have hstage : X3 n ≤ X3 j := targetStage_strictMono.monotone hnj
  have hZ := Z_mono hstage
  omega

lemma future_buildAdded_not_mem
    (ω : X2) (K : ℕ)
    (hsize : ∀ j, X5 ω K j (X0 ω K j))
    {n j x : ℕ} (hnj : n ≤ j) (hxlt : x < Z (X3 n)) :
    x ∉ X65 ω K j := by
  intro hx
  have hxblock : x ∈ X8 (X3 j) :=
    stageAdded_mem_zBlock (hsize j) hx
  have hxlow := (mem_zBlock.1 hxblock).1
  have hstage : X3 n ≤ X3 j := targetStage_strictMono.monotone hnj
  have hZ := Z_mono hstage
  omega

lemma mem_finalDeleted_iff_state
    (ω : X2) (K : ℕ)
    (hsize : ∀ j, X5 ω K j (X0 ω K j))
    {n x : ℕ} (hxlt : x < Z (X3 n)) :
    x ∈ finalDeleted ω K ↔ x ∈ (X0 ω K n).deleted := by
  constructor
  · rintro ⟨j, hxj⟩
    by_cases hj : j < n
    · exact mem_denseBuildState_deleted_iff.2 ⟨j, hj, hxj⟩
    · exact False.elim
        ((future_buildDeleted_not_mem ω K hsize (Nat.le_of_not_gt hj) hxlt) hxj)
  · intro hx
    obtain ⟨j, hj, hxj⟩ := mem_denseBuildState_deleted_iff.1 hx
    exact ⟨j, hxj⟩

lemma mem_finalAdded_iff_state
    (ω : X2) (K : ℕ)
    (hsize : ∀ j, X5 ω K j (X0 ω K j))
    {n x : ℕ} (hxlt : x < Z (X3 n)) :
    x ∈ finalAdded ω K ↔ x ∈ (X0 ω K n).added := by
  constructor
  · rintro ⟨j, hxj⟩
    by_cases hj : j < n
    · exact (mem_denseBuildState_added_iff ω K hsize).2 ⟨j, hj, hxj⟩
    · exact False.elim
        ((future_buildAdded_not_mem ω K hsize (Nat.le_of_not_gt hj) hxlt) hxj)
  · intro hx
    obtain ⟨j, hj, hxj⟩ :=
      (mem_denseBuildState_added_iff ω K hsize).1 hx
    exact ⟨j, hxj⟩

lemma mem_denseFinalSet_iff_state
    (ω : X2) (K : ℕ)
    (hsize : ∀ j, X5 ω K j (X0 ω K j))
    {n x : ℕ} (hxlt : x < Z (X3 n)) :
    x ∈ X18 ω K ↔ x ∈ (X0 ω K n).currentSet ω := by
  rw [X18, DenseBuildState.currentSet]
  simp only [Set.mem_union, Set.mem_sdiff, Finset.mem_coe]
  rw [mem_finalDeleted_iff_state ω K hsize hxlt,
    mem_finalAdded_iff_state ω K hsize hxlt]

lemma target_lt_next_stage
    {ω : X2} {K k : ℕ} {s : DenseBuildState}
    (hsize : X5 ω K k s)
    (p : X13 ω K k s) :
    X14 ω K k s p < Z (X3 (k + 1)) := by
  have hb := (mem_targetInterval.1
    ((stageTarget_spec ω K k s hsize).2.1 p)).2
  have hstage : X3 k + 1 ≤ X3 (k + 1) := by
    unfold X3
    omega
  calc
    X14 ω K k s p < 30 * Z (X3 k) := hb
    _ < Z (X3 k + 1) := by
      rw [Z_succ]
      have := Z_pos (X3 k)
      omega
    _ ≤ Z (X3 (k + 1)) := Z_mono hstage

lemma finalTarget_representation_hits_transversal
    (ω : X2) (K : ℕ)
    (hsize : ∀ j, X5 ω K j (X0 ω K j))
    (k : ℕ)
    (p : X13 ω K k (X0 ω K k))
    {r : ℕ × ℕ}
    (hr : r ∈ X29 (X18 ω K)
      (X14 ω K k (X0 ω K k) p)) :
    r.1 ∈ X15 ω K k (X0 ω K k) p ∨
      r.2 ∈ X15 ω K k (X0 ω K k) p := by
  let s := X0 ω K k
  have hb := target_lt_next_stage (hsize k) p
  have hr' := mem_unordRepr.1 hr
  have hr1lt : r.1 < Z (X3 (k + 1)) := by omega
  have hr2lt : r.2 < Z (X3 (k + 1)) := by omega
  have hr1state := (mem_denseFinalSet_iff_state ω K hsize hr1lt).1 hr'.2.1
  have hr2state := (mem_denseFinalSet_iff_state ω K hsize hr2lt).1 hr'.2.2.1
  have hrstep : r ∈ X29
      ((X46 ω K k s).currentSet ω)
      (X14 ω K k s p) := by
    apply mem_unordRepr.2
    simpa [s] using ⟨hr'.1, hr1state, hr2state, hr'.2.2.2⟩
  exact stageTarget_representation_hits_transversal (hsize k) p hrstep

noncomputable def X24
    (ω : X2) (m : ℕ) (E : Finset ℕ) :
    Finset (X4 (m / 3) m) :=
  (X11 (m / 3) m ω).filter
    (fun i ↦ (i : ℕ) ∈ E ∨ m - (i : ℕ) ∈ E)

lemma mem_pairsKilledBy {ω : X2} {m : ℕ} {E : Finset ℕ}
    {i : X4 (m / 3) m} :
    i ∈ X24 ω m E ↔
      i ∈ X11 (m / 3) m ω ∧
        ((i : ℕ) ∈ E ∨ m - (i : ℕ) ∈ E) := by
  classical
  simp [X24]

noncomputable def X28
    (ω : X2) (s : DenseBuildState) (b m : ℕ) : Finset ℕ :=
  by
    classical
    exact (X37 ω s b).filter fun d ↦
      d ∈ X42 ω ∧ d ≤ m ∧ m - d ∈ X42 ω

lemma mem_deletionBaseCandidates
    {ω : X2} {s : DenseBuildState} {b m d : ℕ} :
    d ∈ X28 ω s b m ↔
      d ∈ X37 ω s b ∧
        d ∈ X42 ω ∧ d ≤ m ∧ m - d ∈ X42 ω := by
  classical
  simp [X28]

lemma pairsKilledBy_oldHigh_card_le
    (ω : X2) (s : DenseBuildState) (b m : ℕ) :
    (X24 ω m (X37 ω s b)).card ≤
      2 * (X28 ω s b m).card := by
  classical
  let L : Finset (X4 (m / 3) m) :=
    (X11 (m / 3) m ω).filter
      (fun i : X4 (m / 3) m ↦
        (i : ℕ) ∈ X37 ω s b)
  let H : Finset (X4 (m / 3) m) :=
    (X11 (m / 3) m ω).filter
      (fun i : X4 (m / 3) m ↦
        m - (i : ℕ) ∈ X37 ω s b)
  have hsub : X24 ω m (X37 ω s b) ⊆ L ∪ H := by
    intro i hi
    have hi' := mem_pairsKilledBy.1 hi
    rcases hi'.2 with hlo | hhi
    · exact Finset.mem_union.2 (Or.inl (Finset.mem_filter.2 ⟨hi'.1, hlo⟩))
    · exact Finset.mem_union.2 (Or.inr (Finset.mem_filter.2 ⟨hi'.1, hhi⟩))
  have hL : L.card ≤ (X28 ω s b m).card := by
    apply Finset.card_le_card_of_injOn (fun i : X4 (m / 3) m ↦ (i : ℕ))
    · intro i hi
      have hi' := Finset.mem_filter.1 hi
      have hp := mem_densePresentPairs.1 hi'.1
      have him : (i : ℕ) ≤ m := by
        have hii := Finset.mem_filter.1 i.property
        exact (Finset.mem_Icc.1 hii.1).2
      exact mem_deletionBaseCandidates.2
        ⟨hi'.2, hp.1, him, hp.2⟩
    · intro i hi j hj hij
      exact Subtype.ext hij
  have hH : H.card ≤ (X28 ω s b m).card := by
    apply Finset.card_le_card_of_injOn
      (fun i : X4 (m / 3) m ↦ m - (i : ℕ))
    · intro i hi
      have hi' := Finset.mem_filter.1 hi
      have hp := mem_densePresentPairs.1 hi'.1
      have him : (i : ℕ) ≤ m := by
        have hii := Finset.mem_filter.1 i.property
        exact (Finset.mem_Icc.1 hii.1).2
      apply mem_deletionBaseCandidates.2
      refine ⟨hi'.2, hp.2, Nat.sub_le _ _, ?_⟩
      rw [Nat.sub_sub_self him]
      change X19 (i : ℕ) ω = true
      exact hp.1
    · intro i hi j hj hij
      apply Subtype.ext
      have hii := Finset.mem_filter.1 i.property
      have hjj := Finset.mem_filter.1 j.property
      have him := (Finset.mem_Icc.1 hii.1).2
      have hjm := (Finset.mem_Icc.1 hjj.1).2
      change m - (i : ℕ) = m - (j : ℕ) at hij
      omega
  calc
    (X24 ω m (X37 ω s b)).card ≤ (L ∪ H).card :=
      Finset.card_le_card hsub
    _ ≤ L.card + H.card := Finset.card_union_le _ _
    _ ≤ (X28 ω s b m).card +
        (X28 ω s b m).card := Nat.add_le_add hL hH
    _ = 2 * (X28 ω s b m).card := by omega

lemma deletionBaseCandidates_subset_centers_union_added
    (ω : X2) (s : DenseBuildState) (b m : ℕ) :
    X28 ω s b m ⊆
      X7 b m ω ∪ s.added.image (fun a ↦ b - a) := by
  classical
  intro d hd
  have hd' := mem_deletionBaseCandidates.1 hd
  obtain ⟨p, hp, hpd⟩ := mem_oldHighEndpoints.1 hd'.1
  subst d
  have hp' := mem_unordRepr.1 hp
  have hp1eq : p.1 = b - p.2 := by omega
  rcases hp'.2.1 with hp1R | hp1add
  · apply Finset.mem_union.2 (Or.inl ?_)
    rw [mem_denseGlobalCommonCenters]
    refine ⟨⟨by omega, hd'.2.2.1⟩, ?_⟩
    intro j
    fin_cases j
    · simpa [X20, X42] using hd'.2.1
    · simpa [X20, hp1eq, X42] using hp1R.1
    · simpa [X20, X42] using hd'.2.2.2
  · apply Finset.mem_union.2 (Or.inr ?_)
    exact Finset.mem_image.2 ⟨p.1, hp1add, by simp [hp1eq]; omega⟩

lemma deletionBaseCandidates_card_le
    (ω : X2) (s : DenseBuildState) (b m : ℕ) :
    (X28 ω s b m).card ≤
      (X7 b m ω).card + s.added.card := by
  calc
    (X28 ω s b m).card ≤
        (X7 b m ω ∪
          s.added.image (fun a ↦ b - a)).card :=
      Finset.card_le_card (deletionBaseCandidates_subset_centers_union_added ω s b m)
    _ ≤ (X7 b m ω).card +
        (s.added.image (fun a ↦ b - a)).card := Finset.card_union_le _ _
    _ ≤ (X7 b m ω).card + s.added.card :=
      Nat.add_le_add_left Finset.card_image_le _

lemma pairsKilledBy_stageDeleted_card_le
    (ω : X2) (K k : ℕ) (s : DenseBuildState) (m : ℕ)
    (hnotTarget : m ∉ X32 ω K k s)
    (hcollision : ∀ b ∈ X32 ω K k s, b ≠ m →
      (X7 b m ω).card < 182) :
    (X24 ω m (X44 ω K k s)).card ≤
      (X32 ω K k s).card * (2 * (181 + s.added.card)) := by
  classical
  have hsub : X24 ω m (X44 ω K k s) ⊆
      (X32 ω K k s).biUnion
        (fun b ↦ X24 ω m (X37 ω s b)) := by
    intro i hi
    have hi' := mem_pairsKilledBy.1 hi
    rcases hi'.2 with hlo | hhi
    · obtain ⟨b, hb, p, hp, hpd⟩ := mem_stageDeleted.1 hlo
      apply Finset.mem_biUnion.2
      exact ⟨b, hb, mem_pairsKilledBy.2 ⟨hi'.1, Or.inl (hpd ▸
        (mem_oldHighEndpoints.2 ⟨p, hp, rfl⟩))⟩⟩
    · obtain ⟨b, hb, p, hp, hpd⟩ := mem_stageDeleted.1 hhi
      apply Finset.mem_biUnion.2
      exact ⟨b, hb, mem_pairsKilledBy.2 ⟨hi'.1, Or.inr (hpd ▸
        (mem_oldHighEndpoints.2 ⟨p, hp, rfl⟩))⟩⟩
  calc
    (X24 ω m (X44 ω K k s)).card ≤
        ((X32 ω K k s).biUnion
          (fun b ↦ X24 ω m (X37 ω s b))).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ b ∈ X32 ω K k s,
        (X24 ω m (X37 ω s b)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _b ∈ X32 ω K k s, 2 * (181 + s.added.card) := by
      apply Finset.sum_le_sum
      intro b hb
      have hbm : b ≠ m := by
        intro h
        subst b
        exact hnotTarget hb
      calc
        (X24 ω m (X37 ω s b)).card ≤
            2 * (X28 ω s b m).card :=
          pairsKilledBy_oldHigh_card_le ω s b m
        _ ≤ 2 * ((X7 b m ω).card + s.added.card) :=
          Nat.mul_le_mul_left 2 (deletionBaseCandidates_card_le ω s b m)
        _ ≤ 2 * (181 + s.added.card) := by
          gcongr
          exact Nat.le_pred_of_lt (hcollision b hb hbm)
    _ = (X32 ω K k s).card * (2 * (181 + s.added.card)) := by simp

lemma strictPair_endpoint_bounds
    {k m : ℕ} (hm : m ∈ X8 k)
    (i : X4 (m / 3) m) :
    m / 3 ≤ (i : ℕ) ∧ m / 3 ≤ m - (i : ℕ) ∧
      (i : ℕ) < Z (k + 1) ∧ m - (i : ℕ) < Z (k + 1) := by
  have hi := Finset.mem_filter.1 i.property
  have him := (Finset.mem_Icc.1 hi.1).2
  have hilow := (Finset.mem_Icc.1 hi.1).1
  have histrict := hi.2
  have hmhi := (mem_zBlock.1 hm).2
  constructor
  · exact hilow
  constructor
  · omega
  constructor
  · exact him.trans_lt hmhi
  · exact (Nat.sub_le m i).trans_lt hmhi

lemma deletion_stage_eq_block_of_endpoint
    (ω : X2) (K : ℕ)
    (hsize : ∀ j, X5 ω K j (X0 ω K j))
    {j k m : ℕ} (hm : m ∈ X8 k)
    (i : X4 (m / 3) m)
    (hj : (i : ℕ) ∈ X52 ω K j ∨
      m - (i : ℕ) ∈ X52 ω K j) :
    X3 j = k := by
  let d := if (i : ℕ) ∈ X52 ω K j then (i : ℕ) else m - (i : ℕ)
  have hd : d ∈ X52 ω K j := by
    dsimp [d]
    split_ifs with h
    · exact h
    · exact hj.resolve_left h
  have hdb := stageDeleted_bounds (hsize j) hd
  have hib := strictPair_endpoint_bounds hm i
  have hdlow : m / 3 ≤ d := by
    dsimp [d]
    split_ifs
    · exact hib.1
    · exact hib.2.1
  have hdhigh : d < Z (k + 1) := by
    dsimp [d]
    split_ifs
    · exact hib.2.2.1
    · exact hib.2.2.2
  by_contra hne
  rcases lt_or_gt_of_ne hne with ht | ht
  · have ht' : X3 j + 1 ≤ k := Nat.succ_le_iff.2 ht
    have hZ : Z (X3 j + 1) ≤ Z k := Z_mono ht'
    rw [Z_succ] at hZ
    have hmlo := (mem_zBlock.1 hm).1
    have hz := Z_pos (X3 j)
    omega
  · have hk' : k + 1 ≤ X3 j := Nat.succ_le_iff.2 ht
    have hZ : Z (k + 1) ≤ Z (X3 j) := Z_mono hk'
    omega

lemma pairsKilledBy_state_subset_matching_stage
    (ω : X2) (K : ℕ)
    (hsize : ∀ j, X5 ω K j (X0 ω K j))
    {j k m : ℕ} (_hj : j < k) (ht : X3 j = k)
    (hm : m ∈ X8 k) :
    X24 ω m (X0 ω K k).deleted ⊆
      X24 ω m (X52 ω K j) := by
  intro i hi
  have hi' := mem_pairsKilledBy.1 hi
  rcases hi'.2 with hlo | hhi
  · obtain ⟨j', hj'k, hdj'⟩ := mem_denseBuildState_deleted_iff.1 hlo
    have ht' := deletion_stage_eq_block_of_endpoint ω K hsize hm i (Or.inl hdj')
    have hj'eq : j' = j := targetStage_strictMono.injective (ht'.trans ht.symm)
    subst j'
    exact mem_pairsKilledBy.2 ⟨hi'.1, Or.inl hdj'⟩
  · obtain ⟨j', hj'k, hdj'⟩ := mem_denseBuildState_deleted_iff.1 hhi
    have ht' := deletion_stage_eq_block_of_endpoint ω K hsize hm i (Or.inr hdj')
    have hj'eq : j' = j := targetStage_strictMono.injective (ht'.trans ht.symm)
    subst j'
    exact mem_pairsKilledBy.2 ⟨hi'.1, Or.inr hdj'⟩

lemma pairsKilledBy_state_empty_of_no_matching_stage
    (ω : X2) (K : ℕ)
    (hsize : ∀ j, X5 ω K j (X0 ω K j))
    {k m : ℕ} (hm : m ∈ X8 k)
    (hnone : ¬∃ j < k, X3 j = k) :
    X24 ω m (X0 ω K k).deleted = ∅ := by
  ext i
  constructor
  · intro hi
    exfalso
    have hi' := mem_pairsKilledBy.1 hi
    rcases hi'.2 with hlo | hhi
    · obtain ⟨j, hj, hd⟩ := mem_denseBuildState_deleted_iff.1 hlo
      exact hnone ⟨j, hj,
        deletion_stage_eq_block_of_endpoint ω K hsize hm i (Or.inl hd)⟩
    · obtain ⟨j, hj, hd⟩ := mem_denseBuildState_deleted_iff.1 hhi
      exact hnone ⟨j, hj,
        deletion_stage_eq_block_of_endpoint ω K hsize hm i (Or.inr hd)⟩
  · simp

lemma densePresentPairs_card_le_available_add_killed
    (ω : X2) (s : DenseBuildState) (m : ℕ) :
    (X11 (m / 3) m ω).card ≤
      (X41 ω s m).card +
        (X24 ω m s.deleted).card := by
  classical
  have hsub : X11 (m / 3) m ω ⊆
      X41 ω s m ∪ X24 ω m s.deleted := by
    intro i hi
    by_cases hlo : (i : ℕ) ∈ s.deleted
    · exact Finset.mem_union.2 (Or.inr
        (mem_pairsKilledBy.2 ⟨hi, Or.inl hlo⟩))
    · by_cases hhi : m - (i : ℕ) ∈ s.deleted
      · exact Finset.mem_union.2 (Or.inr
          (mem_pairsKilledBy.2 ⟨hi, Or.inr hhi⟩))
      · exact Finset.mem_union.2 (Or.inl
          (mem_availableDensePairs.2 ⟨hi, hlo, hhi⟩))
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

lemma matched_stage_loss_le_two_pow
    (ω : X2) (K : ℕ)
    (hsize : ∀ j, X5 ω K j (X0 ω K j))
    (hcollision : ∀ k ≥ K, ∀ q, q ∈ X8 k → ∀ r, r ∈ X8 k → q ≠ r →
      (X7 q r ω).card < 182)
    {j k m : ℕ} (hkK : K ≤ k) (hj : j < k) (ht : X3 j = k)
    (hm : m ∈ X8 k) (hmnot : m ∉ (X0 ω K k).targets) :
    (X24 ω m (X0 ω K k).deleted).card ≤
      2 ^ (24 * (j + 1)) := by
  let s := X0 ω K j
  have hnotStage : m ∉ X32 ω K j s := by
    intro hmj
    exact hmnot (mem_denseBuildState_targets_iff.2 ⟨j, hj, by simpa [s, X62]⟩)
  have hcoll : ∀ b ∈ X32 ω K j s, b ≠ m →
      (X7 b m ω).card < 182 := by
    intro b hb hbm
    have hbblock : b ∈ X8 k := by
      rw [← ht]
      exact stageTargets_mem_zBlock (hsize j) hb
    exact hcollision k hkK b hbblock m hm hbm
  have hstage := pairsKilledBy_stageDeleted_card_le ω K j s m hnotStage hcoll
  have hsub := Finset.card_le_card
    (pairsKilledBy_state_subset_matching_stage ω K hsize hj ht hm)
  have hraw :
      (X24 ω m (X0 ω K k).deleted).card ≤
        (X32 ω K j s).card * (2 * (181 + s.added.card)) :=
    hsub.trans hstage
  let u := j + 1
  have htargets : (X32 ω K j s).card ≤ 2 ^ (10 * u) := by
    simpa [u, s] using stageTargets_card_le_two_pow ω K j s
  have hadd : s.added.card ≤ 2 ^ (12 * u) := by
    have h := denseBuildState_added_card_le ω K j
    exact h.trans (Nat.pow_le_pow_right (by decide) (by dsimp [u]; omega))
  have h181 : 181 ≤ 2 ^ (12 * u) := by
    have hu : 1 ≤ u := by dsimp [u]; omega
    calc
      181 ≤ 2 ^ 12 := by norm_num
      _ ≤ 2 ^ (12 * u) := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    (X24 ω m (X0 ω K k).deleted).card ≤
        (X32 ω K j s).card * (2 * (181 + s.added.card)) := hraw
    _ ≤ 2 ^ (10 * u) * (2 * (2 ^ (12 * u) + 2 ^ (12 * u))) := by
      exact Nat.mul_le_mul htargets (Nat.mul_le_mul_left 2 (Nat.add_le_add h181 hadd))
    _ = 2 ^ (22 * u + 2) := by
      calc
        2 ^ (10 * u) * (2 * (2 ^ (12 * u) + 2 ^ (12 * u))) =
            2 ^ (10 * u) * (2 ^ 2 * 2 ^ (12 * u)) := by
          congr 1
          have hp : 2 ^ (12 * u) + 2 ^ (12 * u) = 2 * 2 ^ (12 * u) := by omega
          rw [hp]
          norm_num
          ring
        _ = 2 ^ (22 * u + 2) := by
          rw [← pow_add, ← pow_add]
          congr 1
          omega
    _ ≤ 2 ^ (24 * u) := Nat.pow_le_pow_right (by decide) (by
      dsimp [u]
      omega)

lemma targetStage_succ_le_two_pow (j : ℕ) :
    X3 j + 1 ≤ 2 ^ (24 * (j + 1)) := by
  let u := j + 1
  have hu : u ≤ 2 ^ u := nat_le_two_pow u
  have hu1 : 1 ≤ u := by dsimp [u]; omega
  calc
    X3 j + 1 = 1000 * u + 1 := rfl
    _ ≤ 2 ^ 11 * 2 ^ u := by
      norm_num
      have hp : 0 < 2 ^ u := pow_pos (by decide) _
      omega
    _ = 2 ^ (u + 11) := by rw [← pow_add]; congr 1; omega
    _ ≤ 2 ^ (24 * u) := Nat.pow_le_pow_right (by decide) (by omega)

lemma linear_block_room {k : ℕ} (hk : 10 ≤ k) :
    (k + 1 : ℝ) < (4 : ℝ) ^ k / 40 := by
  have hlin : k + 1 ≤ 2 ^ (k + 1) := nat_le_two_pow (k + 1)
  have hpow : 40 * 2 ^ (k + 1) < (4 : ℕ) ^ k := by
    calc
      40 * 2 ^ (k + 1) < 2 ^ 6 * 2 ^ (k + 1) := by
        have hp : 0 < 2 ^ (k + 1) := pow_pos (by decide) _
        norm_num
      _ = 2 ^ (k + 7) := by rw [← pow_add]; congr 1; omega
      _ ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 4 ^ k := by
        rw [show 4 = 2 ^ 2 by norm_num, ← pow_mul]
  have hnat : 40 * (k + 1) < (4 : ℕ) ^ k :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 40 hlin) hpow
  have hreal : (40 : ℝ) * (k + 1 : ℝ) < (4 : ℝ) ^ k := by
    exact_mod_cast hnat
  nlinarith

lemma matched_sum_le_power (j : ℕ) :
    2 ^ (24 * (j + 1)) + (X3 j + 1) ≤
      2 ^ (24 * (j + 1) + 1) := by
  have hlin := targetStage_succ_le_two_pow j
  calc
    2 ^ (24 * (j + 1)) + (X3 j + 1) ≤
        2 ^ (24 * (j + 1)) + 2 ^ (24 * (j + 1)) :=
      Nat.add_le_add_left hlin _
    _ = 2 ^ (24 * (j + 1) + 1) := by
      calc
        2 ^ (24 * (j + 1)) + 2 ^ (24 * (j + 1)) =
            2 * 2 ^ (24 * (j + 1)) := by omega
        _ = 2 ^ (24 * (j + 1) + 1) := by
          conv_rhs => rw [pow_succ]
          exact Nat.mul_comm _ _

lemma matched_scaled_power_lt (j : ℕ) :
    40 * 2 ^ (24 * (j + 1) + 1) < (4 : ℕ) ^ (X3 j) := by
  let u := j + 1
  have hu : 1 ≤ u := by dsimp [u]; omega
  calc
    40 * 2 ^ (24 * (j + 1) + 1) = 40 * 2 ^ (24 * u + 1) := rfl
    _ < 2 ^ 6 * 2 ^ (24 * u + 1) := by
      have hp : 0 < 2 ^ (24 * u + 1) := pow_pos (by decide) _
      norm_num
    _ = 2 ^ (24 * u + 7) := by rw [← pow_add]; congr 1; omega
    _ ≤ 2 ^ (2000 * u) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 4 ^ (X3 j) := by
      have hexp : 2 * X3 j = 2000 * u := by
        dsimp [X3, u]
        omega
      rw [show 4 = 2 ^ 2 by norm_num, ← pow_mul, hexp]

lemma matched_block_room_nat (j : ℕ) :
    40 * (2 ^ (24 * (j + 1)) + (X3 j + 1)) <
      (4 : ℕ) ^ (X3 j) :=
  lt_of_le_of_lt (Nat.mul_le_mul_left 40 (matched_sum_le_power j))
    (matched_scaled_power_lt j)

lemma matched_block_room (j : ℕ) :
    ((2 ^ (24 * (j + 1)) + (X3 j + 1) : ℕ) : ℝ) <
      (4 : ℝ) ^ (X3 j) / 40 := by
  have hreal : (40 : ℝ) *
      (2 ^ (24 * (j + 1)) + (X3 j + 1) : ℕ) <
      (4 : ℝ) ^ (X3 j) := by
    exact_mod_cast matched_block_room_nat j
  nlinarith

lemma natCast_le_natCast_of_le {a b : ℕ} (h : a ≤ b) : (a : ℝ) ≤ (b : ℝ) := by
  exact_mod_cast h

lemma nat_lt_of_natCast_lt {a b : ℕ} (h : (a : ℝ) < (b : ℝ)) : a < b := by
  exact_mod_cast h

lemma available_card_of_real_loss_room {present available loss quota : ℕ}
    (hdecomp : present ≤ available + loss)
    (hroom : ((loss + quota : ℕ) : ℝ) < (present : ℝ)) :
    quota ≤ available := by
  have hnat : loss + quota < present := nat_lt_of_natCast_lt hroom
  omega

lemma stageCanary_available_pairs
    (ω : X2) (K : ℕ) (hK : 10 ≤ K)
    (hpair : ∀ k ≥ K, ∀ m ∈ X8 k,
      (4 : ℝ) ^ k / 40 < (X11 (m / 3) m ω).card)
    (hcollision : ∀ k ≥ K, ∀ q, q ∈ X8 k → ∀ r, r ∈ X8 k → q ≠ r →
      (X7 q r ω).card < 182)
    (hsize : ∀ j, X5 ω K j (X0 ω K j))
    {k m : ℕ} (hm : m ∈ X59 ω K k) :
    k + 1 ≤ (X41 ω (X0 ω K k) m).card := by
  have hm' := mem_stageCanaries.1 hm
  have hkK := hm'.1
  have hmblock := hm'.2.1
  have hmnot := hm'.2.2
  have hpresent := hpair k hkK m hmblock
  have hdecomp := densePresentPairs_card_le_available_add_killed
    ω (X0 ω K k) m
  by_cases hmatch : ∃ j < k, X3 j = k
  · obtain ⟨j, hj, ht⟩ := hmatch
    have hloss := matched_stage_loss_le_two_pow ω K hsize hcollision
      hkK hj ht hmblock hmnot
    have hroom :
        (((2 ^ (24 * (j + 1)) + (k + 1) : ℕ) : ℝ)) <
          (4 : ℝ) ^ k / 40 := by
      have h := matched_block_room j
      rw [ht] at h
      exact h
    have hleNat :
        (X24 ω m (X0 ω K k).deleted).card + (k + 1) ≤
          2 ^ (24 * (j + 1)) + (k + 1) := Nat.add_le_add_right hloss _
    have hleReal := natCast_le_natCast_of_le hleNat
    have hltReal :
        (((X24 ω m (X0 ω K k).deleted).card +
          (k + 1) : ℕ) : ℝ) <
            ((X11 (m / 3) m ω).card : ℝ) :=
      hleReal.trans_lt (hroom.trans hpresent)
    exact available_card_of_real_loss_room hdecomp hltReal
  · have hk10 : 10 ≤ k := hK.trans hkK
    have hroom := linear_block_room hk10
    have hkill :
        X24 ω m (X0 ω K k).deleted = ∅ :=
      pairsKilledBy_state_empty_of_no_matching_stage ω K hsize hmblock hmatch
    have hltReal : (k + 1 : ℝ) <
        ((X11 (m / 3) m ω).card : ℝ) := hroom.trans hpresent
    rw [hkill] at hdecomp
    simp only [Finset.card_empty, add_zero] at hdecomp
    have hroom0 : (((0 : ℕ) + (k + 1) : ℕ) : ℝ) <
        ((X11 (m / 3) m ω).card : ℝ) := by simpa using hltReal
    exact available_card_of_real_loss_room hdecomp hroom0

lemma buildCanary_chosenPairs_card
    (ω : X2) (K : ℕ) (hK : 10 ≤ K)
    (hpair : ∀ k ≥ K, ∀ m ∈ X8 k,
      (4 : ℝ) ^ k / 40 < (X11 (m / 3) m ω).card)
    (hcollision : ∀ k ≥ K, ∀ q, q ∈ X8 k → ∀ r, r ∈ X8 k → q ≠ r →
      (X7 q r ω).card < 182)
    (hsize : ∀ j, X5 ω K j (X0 ω K j))
    {k m : ℕ} (hm : m ∈ X59 ω K k) :
    (X22 ω (X0 ω K k) k m).card = k + 1 :=
  chosenDensePairs_card _ _ _ _
    (stageCanary_available_pairs ω K hK hpair hcollision hsize hm)

lemma chosenDensePair_endpoint_mem_final
    (ω : X2) (K : ℕ)
    (hsize : ∀ j, X5 ω K j (X0 ω K j))
    {k c : ℕ} (hc : c ∈ X59 ω K k)
    (i : X38 ω (X0 ω K k) k c) (b : Bool) :
    X12
        (i : X4 (c / 3) c) b ∈ X18 ω K := by
  have hiavail := chosenDensePairs_subset_available
    ω (X0 ω K k) k c i.property
  have hi := mem_availableDensePairs.1 hiavail
  have hpresent := mem_densePresentPairs.1 hi.1
  have hcblock := (mem_stageCanaries.1 hc).2.1
  have hclt := (mem_zBlock.1 hcblock).2
  have hi_le_c : (i : ℕ) ≤ c := by
    exact Finset.mem_Icc.1
      (Finset.mem_filter.1
        ((i : X4 (c / 3) c).property)).1 |>.2
  have hxlt : X12
      (i : X4 (c / 3) c) b < Z (k + 1) := by
    cases b with
    | false =>
        simpa [X12] using
          (show (i : ℕ) < Z (k + 1) from hi_le_c.trans_lt hclt)
    | true =>
        simpa [X12] using
          (show c - (i : ℕ) < Z (k + 1) from (Nat.sub_le c i).trans_lt hclt)
  have hsource : k + 1 ≤ X3 k := source_succ_le_targetStage k
  have hxltTarget : X12
      (i : X4 (c / 3) c) b < Z (X3 k) :=
    hxlt.trans_le (Z_mono hsource)
  rw [X18]
  left
  constructor
  · cases b with
    | false => simpa [X12, X42] using hpresent.1
    | true => simpa [X12, X42] using hpresent.2
  · intro hdeleted
    have hstate := (mem_finalDeleted_iff_state ω K hsize hxltTarget).1 hdeleted
    cases b with
    | false => simpa [X12] using hi.2.1 hstate
    | true => simpa [X12] using hi.2.2 hstate

lemma patternTransversal_subset_denseFinalSet
    (ω : X2) (K : ℕ)
    (hsize : ∀ j, X5 ω K j (X0 ω K j))
    {k : ℕ}
    (p : X13 ω K k (X0 ω K k)) :
    (X15 ω K k (X0 ω K k) p : Set ℕ) ⊆
      X18 ω K := by
  intro x hx
  obtain ⟨i, _hiomit, rfl⟩ := mem_patternTransversal.1 hx
  exact chosenDensePair_endpoint_mem_final ω K hsize p.1.property i (p.2.2 i)

lemma patternComplement_mem_finalAdded
    (ω : X2) (K : ℕ) {k : ℕ}
    (p : X13 ω K k (X0 ω K k))
    {x : ℕ} (hx : x ∈ X15 ω K k (X0 ω K k) p) :
    X14 ω K k (X0 ω K k) p - x ∈ finalAdded ω K := by
  refine ⟨k, ?_⟩
  exact mem_stageAdded.2 ⟨p, x, hx, rfl⟩

lemma patternComplement_mem_denseFinalSet
    (ω : X2) (K : ℕ) {k : ℕ}
    (p : X13 ω K k (X0 ω K k))
    {x : ℕ} (hx : x ∈ X15 ω K k (X0 ω K k) p) :
    X14 ω K k (X0 ω K k) p - x ∈
      X18 ω K := by
  rw [X18]
  exact Or.inr (patternComplement_mem_finalAdded ω K p hx)

lemma strictPair_mem_unordRepr
    {D : Set ℕ} {c : ℕ} (i : X4 (c / 3) c)
    (hlo : (i : ℕ) ∈ D) (hhi : c - (i : ℕ) ∈ D) :
    X57 c i ∈ X29 D c := by
  have hstrict : 2 * (i : ℕ) < c := (Finset.mem_filter.1 i.property).2
  have hic : (i : ℕ) ≤ c := by omega
  rw [mem_unordRepr]
  change (i : ℕ) ≤ c - (i : ℕ) ∧ (i : ℕ) ∈ D ∧
    c - (i : ℕ) ∈ D ∧ (i : ℕ) + (c - (i : ℕ)) = c
  exact ⟨by omega, hlo, hhi, Nat.add_sub_of_le hic⟩

lemma fullChosenPair_unique
    {ω : X2} {k c : ℕ} {D : Set ℕ}
    {s : DenseBuildState}
    (hone : (X29 D c).card ≤ 1)
    (i j : X38 ω s k c)
    (hi : (i : ℕ) ∈ D ∧ c - (i : ℕ) ∈ D)
    (hj : (j : ℕ) ∈ D ∧ c - (j : ℕ) ∈ D) :
    i = j := by
  have hip := strictPair_mem_unordRepr
    (i : X4 (c / 3) c) hi.1 hi.2
  have hjp := strictPair_mem_unordRepr
    (j : X4 (c / 3) c) hj.1 hj.2
  have hpairs : X57 c (i : ℕ) =
      X57 c (j : ℕ) :=
    (Finset.card_le_one.mp hone) _ hip _ hjp
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg Prod.fst hpairs

lemma exists_omitted_chosenPair
    (ω : X2) (K : ℕ) (hK : 10 ≤ K)
    (hpair : ∀ k ≥ K, ∀ m ∈ X8 k,
      (4 : ℝ) ^ k / 40 < (X11 (m / 3) m ω).card)
    (hcollision : ∀ k ≥ K, ∀ q, q ∈ X8 k → ∀ r, r ∈ X8 k → q ≠ r →
      (X7 q r ω).card < 182)
    (hsize : ∀ j, X5 ω K j (X0 ω K j))
    {D : Set ℕ} {k c : ℕ} (hc : c ∈ X59 ω K k)
    (hone : (X29 D c).card ≤ 1) :
    ∃ o : X38 ω (X0 ω K k) k c,
      ∀ i : X38 ω (X0 ω K k) k c,
        i ≠ o → ¬((i : ℕ) ∈ D ∧ c - (i : ℕ) ∈ D) := by
  classical
  by_cases hfull : ∃ i : X38 ω (X0 ω K k) k c,
      (i : ℕ) ∈ D ∧ c - (i : ℕ) ∈ D
  · obtain ⟨o, ho⟩ := hfull
    refine ⟨o, ?_⟩
    intro i hio hi
    exact hio (fullChosenPair_unique hone i o hi ho)
  · have hcard := buildCanary_chosenPairs_card
      ω K hK hpair hcollision hsize hc
    have hne : (X22 ω (X0 ω K k) k c).Nonempty :=
      Finset.card_pos.1 (by rw [hcard]; omega)
    obtain ⟨o, ho⟩ := hne
    refine ⟨⟨o, ho⟩, ?_⟩
    intro i _hio hi
    exact hfull ⟨i, hi⟩

lemma dense_canary_trap
    (ω : X2) (K : ℕ) (hK : 10 ≤ K)
    (hpair : ∀ k ≥ K, ∀ m ∈ X8 k,
      (4 : ℝ) ^ k / 40 < (X11 (m / 3) m ω).card)
    (hcollision : ∀ k ≥ K, ∀ q, q ∈ X8 k → ∀ r, r ∈ X8 k → q ≠ r →
      (X7 q r ω).card < 182)
    (hsize : ∀ j, X5 ω K j (X0 ω K j))
    (D : Set ℕ) (_hDA : D ⊆ X18 ω K)
    (k c : ℕ) (hc : c ∈ finalCanaryBlocks ω K k)
    (hone : (X29 D c).card ≤ 1) :
    ∃ b ∈ X51 ω K (k + 10), c ≤ b ∧ b ∉ 2 • D := by
  classical
  let s := X0 ω K k
  obtain ⟨o, ho⟩ := exists_omitted_chosenPair
    ω K hK hpair hcollision hsize hc hone
  have hendpoint : ∀ i : X38 ω s k c, i ≠ o →
      ∃ e : Bool,
        X12 (i : X4 (c / 3) c) e ∉ D := by
    intro i hio
    have hnot := ho i hio
    by_cases hlo : (i : ℕ) ∈ D
    · refine ⟨true, ?_⟩
      simpa [X12] using (fun hhi ↦ hnot ⟨hlo, hhi⟩)
    · exact ⟨false, by simpa [X12] using hlo⟩
  let choice : X38 ω s k c → Bool := fun i ↦
    if h : i = o then false else Classical.choose (hendpoint i h)
  have hchoice : ∀ i : X38 ω s k c, i ≠ o →
      X12 (i : X4 (c / 3) c) (choice i) ∉ D := by
    intro i hio
    rw [show choice i = Classical.choose (hendpoint i hio) by simp [choice, hio]]
    exact Classical.choose_spec (hendpoint i hio)
  let p : X13 ω K k s := ⟨⟨c, hc⟩, ⟨o, choice⟩⟩
  let b := X14 ω K k s p
  have hbtarget : b ∈ X62 ω K k := by
    exact mem_stageTargets.2 ⟨p, rfl⟩
  have hcb : c ≤ b := by
    have hcblock := (mem_stageCanaries.1 hc).2.1
    have hclt := (mem_zBlock.1 hcblock).2
    have hZmono := Z_mono (source_succ_le_targetStage k)
    have hbI := (stageTarget_spec ω K k s (hsize k)).2.1 p
    have hblow := (mem_targetInterval.1 hbI).1
    have hzpos := Z_pos (X3 k)
    dsimp [b]
    omega
  have htransOutside : ∀ x ∈ X15 ω K k s p, x ∉ D := by
    intro x hx
    obtain ⟨i, hio, hix⟩ := mem_patternTransversal.1 hx
    have hout := hchoice i hio
    simpa [p] using hix ▸ hout
  have hbmiss : b ∉ 2 • D := by
    intro hbD
    have hbDD : b ∈ D + D := by simpa [two_nsmul] using hbD
    obtain ⟨x, hxD, y, hyD, hxy⟩ := hbDD
    by_cases hxyord : x ≤ y
    · have hr : (x, y) ∈ X29 (X18 ω K) b := by
        rw [mem_unordRepr]
        exact ⟨hxyord, _hDA hxD, _hDA hyD, hxy⟩
      rcases finalTarget_representation_hits_transversal ω K hsize k p hr with hx | hy
      · exact htransOutside x hx hxD
      · exact htransOutside y hy hyD
    · have hyx : y ≤ x := Nat.le_of_not_ge hxyord
      have hr : (y, x) ∈ X29 (X18 ω K) b := by
        rw [mem_unordRepr]
        exact ⟨hyx, _hDA hyD, _hDA hxD, by simpa [add_comm] using hxy⟩
      rcases finalTarget_representation_hits_transversal ω K hsize k p hr with hy | hx
      · exact htransOutside y hy hyD
      · exact htransOutside x hx hxD
  refine ⟨b, ?_, hcb, hbmiss⟩
  simpa using hbtarget

lemma patternTransversal_bounds
    {ω : X2} {K k : ℕ} {s : DenseBuildState}
    {p : X13 ω K k s} {x : ℕ}
    (hx : x ∈ X15 ω K k s p) :
    Z k / 3 ≤ x ∧ x < Z (k + 1) := by
  obtain ⟨i, _hiomit, hix⟩ := mem_patternTransversal.1 hx
  have hcblock := (mem_stageCanaries.1 p.1.property).2.1
  have hclow := (mem_zBlock.1 hcblock).1
  have hiIcc := Finset.mem_Icc.1
    (Finset.mem_filter.1
      ((i : X4 ((p.1 : ℕ) / 3) p.1).property)).1
  have hstrict : 2 * (i : ℕ) < p.1 :=
    (Finset.mem_filter.1
      ((i : X4 ((p.1 : ℕ) / 3) p.1).property)).2
  have hendpoint : (p.1 : ℕ) / 3 ≤
      X12
        (i : X4 ((p.1 : ℕ) / 3) p.1) (p.2.2 i) := by
    cases hchoice : p.2.2 i with
    | false => simpa [X12, hchoice] using hiIcc.1
    | true =>
        simp only [X12, ↓reduceIte]
        omega
  constructor
  · rw [← hix]
    exact (Nat.div_le_div_right hclow).trans hendpoint
  · exact patternTransversal_lt_Z hx

lemma dense_staged_cover (ω : X2) (K : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      n ∈ X63 (X51 ω K) ∨
        n ∈ X63 (finalCanaryBlocks ω K) := by
  filter_upwards [Filter.eventually_ge_atTop (Z K)] with n hn
  have hn0 : n ≠ 0 := by
    have := Z_pos K
    omega
  let k := Nat.log 256 n
  have hnblock : n ∈ X8 k := by
    rw [mem_zBlock]
    exact ⟨Nat.pow_log_le_self 256 hn0,
      by simpa [Z, k, Nat.succ_eq_add_one] using
        Nat.lt_pow_succ_log_self (by norm_num : 1 < 256) n⟩
  have hkK : K ≤ k := by
    apply (Nat.le_log_iff_pow_le (by norm_num : 1 < 256) hn0).2
    simpa [Z] using hn
  by_cases ht : n ∈ (X0 ω K k).targets
  · left
    obtain ⟨j, hjk, hj⟩ := mem_denseBuildState_targets_iff.1 ht
    exact ⟨j + 10, by simpa using hj⟩
  · right
    refine ⟨k, ?_⟩
    exact mem_stageCanaries.2 ⟨hkK, hnblock, ht⟩

lemma dense_target_summands_escape
    (ω : X2) (K : ℕ)
    (hsize : ∀ j, X5 ω K j (X0 ω K j))
    (d : ℕ) (hdA : d ∈ X18 ω K) :
    ∃ N, ∀ n ≥ N, ∀ b ∈ X51 ω K n,
      ¬∃ a ∈ X18 ω K, d + a = b := by
  refine ⟨3 * (d + 1) + 10, ?_⟩
  intro n hn b hb
  have hn10 : 10 ≤ n := by omega
  let j := n - 10
  have hj : 3 * (d + 1) ≤ j := by
    dsimp [j]
    omega
  have hjpow : j ≤ 2 ^ j := nat_le_two_pow j
  have htwoZ : 2 ^ j ≤ Z j := by
    unfold Z
    exact Nat.pow_le_pow_left (by norm_num) j
  have hZd : 3 * (d + 1) ≤ Z j := hj.trans (hjpow.trans htwoZ)
  have hdlt : d < Z j / 3 := by omega
  have hb' : b ∈ X62 ω K j := by
    simpa [X51, hn10, j] using hb
  obtain ⟨p, rfl⟩ := mem_stageTargets.1 hb'
  intro haexists
  obtain ⟨a, haA, hda⟩ := haexists
  let s := X0 ω K j
  change d + a = X14 ω K j s p at hda
  have hsource : Z j ≤ Z (X3 j) :=
    Z_mono (Nat.le_of_lt (targetStage_gt j))
  have hdltTarget : d < Z (X3 j) := hdlt.trans_le
    ((Nat.div_le_self (Z j) 3).trans hsource)
  have hdold : d ∈ s.currentSet ω := by
    exact (mem_denseFinalSet_iff_state ω K hsize hdltTarget).1 hdA
  have hbnext : X14 ω K j s p < Z (X3 (j + 1)) :=
    target_lt_next_stage (hsize j) p
  have halt : a < Z (X3 (j + 1)) := by omega
  have hanext := (mem_denseFinalSet_iff_state ω K hsize halt).1 haA
  have hastep : a ∈ (X46 ω K j s).currentSet ω := by
    simpa [s] using hanext
  rw [denseStageStep_currentSet] at hastep
  rcases hastep with haold | haadded
  · have hbI := (stageTarget_spec ω K j s (hsize j)).2.1 p
    have hblow := (mem_targetInterval.1 hbI).1
    have hdle : d ≤ a := by
      have hz := Z_pos (X3 j)
      omega
    have hr : (d, a) ∈ X29 (s.currentSet ω)
        (X14 ω K j s p) := by
      rw [mem_unordRepr]
      exact ⟨hdle, hdold, haold.1, hda⟩
    have hadeleted : a ∈ X44 ω K j s := by
      apply mem_stageDeleted.2
      refine ⟨X14 ω K j s p, mem_stageTargets.2 ⟨p, rfl⟩,
        (d, a), hr, rfl⟩
    exact haold.2 hadeleted
  · obtain ⟨q, x, hx, hax⟩ := stageAdded_decompose (hsize j) haadded
    have hcross := cross_stageAdded_eq_source (hsize j) hax hx hdold hda
    have hdx : d = x := hcross.2
    have hxlow := (patternTransversal_bounds hx).1
    rw [← hdx] at hxlow
    exact (Nat.not_le_of_gt hdlt) hxlow

lemma chosenDensePairs_card_le_final_unordRepr
    (ω : X2) (K : ℕ)
    (hsize : ∀ j, X5 ω K j (X0 ω K j))
    {k c : ℕ} (hc : c ∈ X59 ω K k) :
    (X22 ω (X0 ω K k) k c).card ≤
      (X29 (X18 ω K) c).card := by
  classical
  apply Finset.card_le_card_of_injOn
      (fun i : X4 (c / 3) c ↦ X57 c i)
  · intro i hi
    let i' : X38 ω (X0 ω K k) k c := ⟨i, hi⟩
    apply strictPair_mem_unordRepr (D := X18 ω K) i
    · simpa [i', X12] using
        chosenDensePair_endpoint_mem_final ω K hsize hc i' false
    · simpa [i', X12] using
        chosenDensePair_endpoint_mem_final ω K hsize hc i' true
  · intro i _hi j _hj hij
    exact Subtype.ext ((presentPairToUnord_injective c) hij)

lemma canary_unordRepr_lower
    (ω : X2) (K : ℕ) (hK : 10 ≤ K)
    (hpair : ∀ k ≥ K, ∀ m ∈ X8 k,
      (4 : ℝ) ^ k / 40 < (X11 (m / 3) m ω).card)
    (hcollision : ∀ k ≥ K, ∀ q, q ∈ X8 k → ∀ r, r ∈ X8 k → q ≠ r →
      (X7 q r ω).card < 182)
    (hsize : ∀ j, X5 ω K j (X0 ω K j))
    {k c : ℕ} (hc : c ∈ X59 ω K k) :
    k + 1 ≤ (X29 (X18 ω K) c).card := by
  rw [← buildCanary_chosenPairs_card ω K hK hpair hcollision hsize hc]
  exact chosenDensePairs_card_le_final_unordRepr ω K hsize hc

lemma patternTransversal_card_eq_source
    (ω : X2) (K : ℕ) (hK : 10 ≤ K)
    (hpair : ∀ k ≥ K, ∀ m ∈ X8 k,
      (4 : ℝ) ^ k / 40 < (X11 (m / 3) m ω).card)
    (hcollision : ∀ k ≥ K, ∀ q, q ∈ X8 k → ∀ r, r ∈ X8 k → q ≠ r →
      (X7 q r ω).card < 182)
    (hsize : ∀ j, X5 ω K j (X0 ω K j))
    {k : ℕ} (p : X13 ω K k (X0 ω K k)) :
    (X15 ω K k (X0 ω K k) p).card = k := by
  rw [patternTransversal_card,
    buildCanary_chosenPairs_card ω K hK hpair hcollision hsize p.1.property]
  omega

lemma patternTransversal_card_le_final_unordRepr
    (ω : X2) (K : ℕ)
    (hsize : ∀ j, X5 ω K j (X0 ω K j))
    {k : ℕ} (p : X13 ω K k (X0 ω K k)) :
    (X15 ω K k (X0 ω K k) p).card ≤
      (X29 (X18 ω K)
        (X14 ω K k (X0 ω K k) p)).card := by
  classical
  let s := X0 ω K k
  let b := X14 ω K k s p
  apply Finset.card_le_card_of_injOn
      (fun x : ℕ ↦ (x, b - x))
  · intro x hx
    have hxlt := patternTransversal_lt_Z hx
    have hxTarget : x < Z (X3 k) := hxlt.trans_le
      (Z_mono (source_succ_le_targetStage k))
    have hbI := (stageTarget_spec ω K k s (hsize k)).2.1 p
    have hblow := (mem_targetInterval.1 hbI).1
    have hxb : x ≤ b := by
      have hz := Z_pos (X3 k)
      omega
    change (x, b - x) ∈ X29 (X18 ω K) b
    rw [mem_unordRepr]
    refine ⟨?_, patternTransversal_subset_denseFinalSet ω K hsize p hx,
      patternComplement_mem_denseFinalSet ω K p hx, Nat.add_sub_of_le hxb⟩
    have hz := Z_pos (X3 k)
    omega
  · intro x _hx y _hy hxy
    exact congrArg Prod.fst hxy

lemma target_unordRepr_lower
    (ω : X2) (K : ℕ) (hK : 10 ≤ K)
    (hpair : ∀ k ≥ K, ∀ m ∈ X8 k,
      (4 : ℝ) ^ k / 40 < (X11 (m / 3) m ω).card)
    (hcollision : ∀ k ≥ K, ∀ q, q ∈ X8 k → ∀ r, r ∈ X8 k → q ≠ r →
      (X7 q r ω).card < 182)
    (hsize : ∀ j, X5 ω K j (X0 ω K j))
    {k : ℕ} (p : X13 ω K k (X0 ω K k)) :
    k ≤ (X29 (X18 ω K)
      (X14 ω K k (X0 ω K k) p)).card := by
  calc
    k = (X15 ω K k (X0 ω K k) p).card :=
      (patternTransversal_card_eq_source ω K hK hpair hcollision hsize p).symm
    _ ≤ (X29 (X18 ω K)
        (X14 ω K k (X0 ω K k) p)).card :=
      patternTransversal_card_le_final_unordRepr ω K hsize p

lemma dense_block_unordRepr_lower
    (ω : X2) (K : ℕ) (hK : 10 ≤ K)
    (hpair : ∀ k ≥ K, ∀ m ∈ X8 k,
      (4 : ℝ) ^ k / 40 < (X11 (m / 3) m ω).card)
    (hcollision : ∀ k ≥ K, ∀ q, q ∈ X8 k → ∀ r, r ∈ X8 k → q ≠ r →
      (X7 q r ω).card < 182)
    (hsize : ∀ j, X5 ω K j (X0 ω K j))
    {k m : ℕ} (hk : K ≤ k) (hm : m ∈ X8 k) :
    k + 1 ≤ (X29 (X18 ω K) m).card ∨
      ∃ j, K ≤ j ∧ X3 j = k ∧
        j ≤ (X29 (X18 ω K) m).card := by
  by_cases ht : m ∈ (X0 ω K k).targets
  · obtain ⟨j, hjk, hjtarget⟩ := mem_denseBuildState_targets_iff.1 ht
    obtain ⟨p, hp⟩ := mem_stageTargets.1 hjtarget
    have hmj : m ∈ X8 (X3 j) :=
      stageTargets_mem_zBlock (hsize j) hjtarget
    have hstage : X3 j = k := by
      rw [← nat_log_256_eq_of_mem_zBlock hmj,
        nat_log_256_eq_of_mem_zBlock hm]
    have hjK : K ≤ j := (mem_stageCanaries.1 p.1.property).1
    right
    refine ⟨j, hjK, hstage, ?_⟩
    rw [← hp]
    exact target_unordRepr_lower ω K hK hpair hcollision hsize p
  · left
    exact canary_unordRepr_lower ω K hK hpair hcollision hsize
      (mem_stageCanaries.2 ⟨hk, hm, ht⟩)

lemma real_log_le_block_scale {k n : ℕ} (hn : n ∈ X8 k) :
    Real.log n ≤ 256 * (k + 1 : ℕ) := by
  have hnpos : (0 : ℝ) < n := by
    exact_mod_cast (lt_of_lt_of_le (Z_pos k) (mem_zBlock.1 hn).1)
  have hZpos : (0 : ℝ) < Z (k + 1) := by
    exact_mod_cast Z_pos (k + 1)
  have hnle : (n : ℝ) ≤ Z (k + 1) := by
    exact_mod_cast (mem_zBlock.1 hn).2.le
  have hlogmono := Real.strictMonoOn_log.monotoneOn hnpos hZpos hnle
  have hlog256 : Real.log (256 : ℝ) ≤ 255 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 256)
    norm_num at h ⊢
    exact h
  calc
    Real.log n ≤ Real.log (Z (k + 1) : ℕ) := hlogmono
    _ = (k + 1 : ℕ) * Real.log 256 := by
      rw [Z, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    _ ≤ (k + 1 : ℕ) * 255 := by gcongr
    _ ≤ 256 * (k + 1 : ℕ) := by
      push_cast
      have hk0 : (0 : ℝ) ≤ (k + 1 : ℕ) := by positivity
      nlinarith

lemma dense_logarithmic_representations
    (ω : X2) (K : ℕ) (hK : 10 ≤ K)
    (hpair : ∀ k ≥ K, ∀ m ∈ X8 k,
      (4 : ℝ) ^ k / 40 < (X11 (m / 3) m ω).card)
    (hcollision : ∀ k ≥ K, ∀ q, q ∈ X8 k → ∀ r, r ∈ X8 k → q ≠ r →
      (X7 q r ω).card < 182)
    (hsize : ∀ j, X5 ω K j (X0 ω K j)) :
    ∀ᶠ n : ℕ in atTop,
      (1 / 1000000 : ℝ) * Real.log n <
        ncard_add_repr (X18 ω K) 2 n := by
  filter_upwards [Filter.eventually_ge_atTop (Z K)] with n hn
  have hn0 : n ≠ 0 := by
    have := Z_pos K
    omega
  let k := Nat.log 256 n
  have hm : n ∈ X8 k := by
    rw [mem_zBlock]
    exact ⟨Nat.pow_log_le_self 256 hn0,
      by simpa [Z, k, Nat.succ_eq_add_one] using
        Nat.lt_pow_succ_log_self (by norm_num : 1 < 256) n⟩
  have hk : K ≤ k := by
    apply (Nat.le_log_iff_pow_le (by norm_num : 1 < 256) hn0).2
    simpa [Z] using hn
  have hlog := real_log_le_block_scale hm
  have hcount := dense_block_unordRepr_lower
    ω K hK hpair hcollision hsize hk hm
  have hunord := unordRepr_card_le_ncard_add_repr (X18 ω K) n
  rcases hcount with hcanary | ⟨j, hjK, hjstage, hjcount⟩
  · have hnat : k + 1 ≤ ncard_add_repr (X18 ω K) 2 n :=
      hcanary.trans hunord
    have hkpos : (0 : ℝ) < k + 1 := by positivity
    calc
      (1 / 1000000 : ℝ) * Real.log n ≤
          (1 / 1000000 : ℝ) * (256 * (k + 1 : ℕ)) := by gcongr
      _ < (k + 1 : ℕ) := by
        push_cast
        nlinarith
      _ ≤ ncard_add_repr (X18 ω K) 2 n := by exact_mod_cast hnat
  · have hnat : j ≤ ncard_add_repr (X18 ω K) 2 n :=
      hjcount.trans hunord
    have hjpos : (0 : ℝ) < j := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < K) hjK)
    have hscale : k + 1 = 1000 * (j + 1) + 1 := by
      rw [← hjstage]
      rfl
    calc
      (1 / 1000000 : ℝ) * Real.log n ≤
          (1 / 1000000 : ℝ) * (256 * (k + 1 : ℕ)) := by gcongr
      _ < (j : ℕ) := by
        rw [hscale]
        push_cast
        have hjten : (10 : ℝ) ≤ j := by exact_mod_cast hK.trans hjK
        nlinarith
      _ ≤ ncard_add_repr (X18 ω K) 2 n := by exact_mod_cast hnat

lemma dense_basis
    (ω : X2) (K : ℕ) (hK : 10 ≤ K)
    (hpair : ∀ k ≥ K, ∀ m ∈ X8 k,
      (4 : ℝ) ^ k / 40 < (X11 (m / 3) m ω).card)
    (hcollision : ∀ k ≥ K, ∀ q, q ∈ X8 k → ∀ r, r ∈ X8 k → q ≠ r →
      (X7 q r ω).card < 182)
    (hsize : ∀ j, X5 ω K j (X0 ω K j)) :
    (X18 ω K).IsAsymptoticAddBasisOfOrder 2 := by
  rw [isAsymptoticAddBasisOfOrder_iff_repr_pos]
  filter_upwards [dense_logarithmic_representations
    ω K hK hpair hcollision hsize,
    Filter.eventually_ge_atTop 2] with n hn hntwo
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by
    have hn1 : 1 ≤ n := by omega
    exact_mod_cast hn1)
  have hposReal : (0 : ℝ) < ncard_add_repr (X18 ω K) 2 n := by
    exact lt_of_le_of_lt (mul_nonneg (by norm_num) hlog) hn
  exact_mod_cast hposReal

lemma targetSizeCondition_of_lt_start
    (ω : X2) (K j : ℕ) (hj : j < K) :
    X5 ω K j (X0 ω K j) := by
  have hnot : ¬K ≤ j := Nat.not_le_of_gt hj
  have hcan : X23 K j (X0 ω K j) = ∅ := by
    simp [X23, hnot]
  have hcard : Fintype.card
      (X13 ω K j (X0 ω K j)) = 0 := by
    rw [stagePattern_card_eq, hcan]
    simp
  unfold X5
  rw [hcard]
  simp

lemma exists_dense_construction_data :
    ∃ ω : X2, ∃ K : ℕ,
      10 ≤ K ∧
      (∀ k ≥ K, ∀ m ∈ X8 k,
        (4 : ℝ) ^ k / 40 < (X11 (m / 3) m ω).card) ∧
      (∀ k ≥ K, ∀ q, q ∈ X8 k → ∀ r, r ∈ X8 k → q ≠ r →
        (X7 q r ω).card < 182) ∧
      (∀ j, X5 ω K j (X0 ω K j)) := by
  obtain ⟨ω, hpairEv, hpointEv, hcollisionEv⟩ := exists_dense_master_reservoir
  obtain ⟨Npair, hpairN⟩ := Filter.eventually_atTop.1 hpairEv
  obtain ⟨Npoint, hpointN⟩ := Filter.eventually_atTop.1 hpointEv
  obtain ⟨Ncollision, hcollisionN⟩ := Filter.eventually_atTop.1 hcollisionEv
  let K := max 10 (max Npair (max Npoint Ncollision))
  have hK10 : 10 ≤ K := le_max_left _ _
  have hKpair : Npair ≤ K :=
    (le_max_left Npair (max Npoint Ncollision)).trans (le_max_right 10 _)
  have hKpoint : Npoint ≤ K :=
    (le_max_left Npoint Ncollision).trans
      ((le_max_right Npair (max Npoint Ncollision)).trans (le_max_right 10 _))
  have hKcollision : Ncollision ≤ K :=
    (le_max_right Npoint Ncollision).trans
      ((le_max_right Npair (max Npoint Ncollision)).trans (le_max_right 10 _))
  refine ⟨ω, K, hK10, ?_, ?_, ?_⟩
  · intro k hk m hm
    exact hpairN k (hKpair.trans hk) m hm
  · intro k hk q hq r hr hqr
    exact hcollisionN k (hKcollision.trans hk) q hq r hr hqr
  · intro j
    by_cases hj : j < K
    · exact targetSizeCondition_of_lt_start ω K j hj
    · have hjK : K ≤ j := Nat.le_of_not_gt hj
      have hpointReal := hpointN (X3 j)
        (hKpoint.trans (hjK.trans (Nat.le_of_lt (targetStage_gt j))))
      have hpointNat : (X30 (X3 j) ω).card ≤
          64 ^ (X3 j + 1) := by
        exact_mod_cast hpointReal.le
      exact targetSizeCondition_of_point_bound ω K j hpointNat

lemma exists_dense_stagedTrapCertificate : ∃ c : StagedTrapCertificate,
    c.epsilon = (1 / 1000000 : ℝ) := by
  obtain ⟨ω, K, hK, hpair, hcollision, hsize⟩ := exists_dense_construction_data
  let c : StagedTrapCertificate :=
    { A := X18 ω K
      Bn := X51 ω K
      Cn := finalCanaryBlocks ω K
      epsilon := (1 / 1000000 : ℝ)
      epsilon_pos := by norm_num
      basis := dense_basis ω K hK hpair hcollision hsize
      logarithmic_representations :=
        dense_logarithmic_representations ω K hK hpair hcollision hsize
      cover := dense_staged_cover ω K
      canary_trap := by
        intro D hDA n canary hcanary hone
        exact dense_canary_trap ω K hK hpair hcollision hsize
          D hDA n canary hcanary hone
      target_summands_escape := by
        intro d hdA
        exact dense_target_summands_escape ω K hsize d hdA }
  exact ⟨c, rfl⟩

lemma exists_robustCounterexample : ∃ c : RobustCounterexample,
    c.epsilon = (1 / 1000000 : ℝ) := by
  obtain ⟨c, hc⟩ := exists_dense_stagedTrapCertificate
  exact ⟨c.toTrapCertificate.toConstructionCertificate.toRobustCounterexample, hc⟩

theorem not_erdos_868 :
    ¬ ∀ (A : Set ℕ), A.IsAsymptoticAddBasisOfOrder 2 →
      atTop.Tendsto (fun n ↦ ncard_add_repr A 2 n) atTop → ∃ B ⊆ A,
      B.IsAsymptoticAddBasisOfOrder 2 ∧
        ∀ b ∈ B, ¬(B \ {b}).IsAsymptoticAddBasisOfOrder 2 := by
  obtain ⟨c, _hc⟩ := exists_robustCounterexample
  exact parts_i_of_robustCounterexample c

end E868P

namespace OMA868Bridge

open Filter

theorem fin2_monotone {a : Fin 2 → ℕ} (h : a 0 ≤ a 1) : Monotone a := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

def sw (c : Fin 2 → ℕ) : Fin 2 → ℕ := ![c 1, c 0]

theorem finite_sum (n : ℕ) : {a : Fin 2 → ℕ | ∑ i, a i = n}.Finite := by
  apply (Set.Finite.pi (t := fun _ : Fin 2 => Set.Iic n) (fun _ => Set.finite_Iic n)).subset
  intro a ha
  simp only [Set.mem_ofPred_eq, Fin.sum_univ_two] at ha
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Iic, forall_const]
  intro i
  fin_cases i <;> simp <;> omega

theorem key (A : Set ℕ) (n : ℕ) :
    E868P.ncard_add_repr A 2 n ≤ 2 * Erdos868.ncard_add_repr A 2 n := by
  unfold E868P.ncard_add_repr Erdos868.ncard_add_repr
  set S := {a : Fin 2 → ℕ | Monotone a ∧ Set.range a ⊆ A ∧ ∑ i, a i = n} with hS
  have hSfin : S.Finite := (finite_sum n).subset (fun a ha => ha.2.2)
  have hsub : {a : Fin 2 → ℕ | Set.range a ⊆ A ∧ ∑ i, a i = n} ⊆ S ∪ sw '' S := by
    rintro a ⟨hA, hsum⟩
    by_cases h : a 0 ≤ a 1
    · exact Or.inl ⟨fin2_monotone h, hA, hsum⟩
    · right
      refine ⟨sw a, ⟨fin2_monotone (by simp [sw]; omega), ?_, ?_⟩, ?_⟩
      · rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact hA ⟨1, rfl⟩
        · exact hA ⟨0, rfl⟩
      · simp only [Fin.sum_univ_two] at hsum ⊢
        simp [sw]; omega
      · funext i
        fin_cases i <;> simp [sw]
  calc _ ≤ (S ∪ sw '' S).ncard := Set.ncard_le_ncard hsub (hSfin.union (hSfin.image _))
    _ ≤ S.ncard + (sw '' S).ncard := Set.ncard_union_le _ _
    _ ≤ S.ncard + S.ncard := by
        have := Set.ncard_image_le (f := sw) hSfin
        omega
    _ = 2 * S.ncard := by ring

end OMA868Bridge

theorem OMA.solution : type_of% @Erdos868.erdos_868.parts.i := by
  intro H
  apply E868P.not_erdos_868
  intro A hA ht
  apply H A hA
  refine tendsto_atTop.2 (fun b => (tendsto_atTop.1 ht (2 * b)).mono (fun n hn => ?_))
  have := OMA868Bridge.key A n
  omega

