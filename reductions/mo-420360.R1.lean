import OMAStatements.S_mo_420360

namespace OMA.R_mo_420360_R1
open Set Metric Topology Filter OMA.S_mo_420360

def H1 : Prop :=
  (let E := Fin 3 → ℝ
   ∀ (U : Set E) (g : E → E) (x : E), IsOpen U → IsPreconnected U → MapsTo g U U → ContinuousOn g U → (∀ z ∈ U, g (g z) = z) → (∃ z ∈ U, g z ≠ z) → x ∈ U → g x = x →
     (∃ V ∈ 𝓝 x, ∀ O : Set E, IsOpen O → IsPreconnected O → x ∈ O → closure O ⊆ U ∩ V → IsCompact (closure O) → (∀ z ∈ U, g z ∈ O ↔ z ∈ O) → ¬ IsPreconnected {z ∈ O | g z ≠ z}) →
     ∃ f : (Fin 2 → ℝ) → E, ContinuousOn f (closedBall 0 1) ∧ InjOn f (closedBall 0 1) ∧ f 0 = x ∧ ∃ W, IsOpen W ∧ f '' ball 0 1 = {z ∈ U | g z = z} ∩ W) ∧
  let D := Fin 2 → ℝ
  let F := ZMod 2
  let A := fun (p q : D) (K : Set D) ↦ ∃ f : ℝ → D, ∃ a b, a < b ∧ ContinuousOn f (Icc a b) ∧ InjOn f (Icc a b) ∧ f a = p ∧ f b = q ∧ f '' Icc a b = K
  let C := fun (K : Set D) a b ↦ b ∈ connectedComponentIn Kᶜ a
  ∀ r : ℝ, 0 < r → ∃ (t : D → D → D → F) (s : ℝ) (w : D), r < s ∧ w ∉ ball 0 s ∧ t w = 0 ∧
    ∀ K ⊆ ball 0 r, IsCompact K →
    (∀ z, z ∉ ball 0 s → C K z w) ∧
    (∀ a, a ∉ K → ∃ e > 0, ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, dist x y < e → dist y z < e → dist x z < e → t a x y + t a y z + t a x z = 0) ∧
    (∀ a b, a ∉ K → b ∉ K → (C K a b ↔ ∃ u : D → F, ∃ e > 0, ∀ x ∈ K, ∀ y ∈ K, dist x y < e → t a x y + t b x y = u x + u y)) ∧
    (∀ p q I J, A p q I → A p q J → I ∩ J = {p,q} → K = I ∪ J → ∃ a b, a ∉ K ∧ b ∉ K ∧ ¬ C K a b)

def H2 : Prop :=
  (let E := Fin 3 → ℝ
   ∀ (U : Set E) (g : E → E) (x : E), IsOpen U → IsPreconnected U → MapsTo g U U → ContinuousOn g U → (∀ z ∈ U, g (g z) = z) → (∃ z ∈ U, g z ≠ z) → x ∈ U → g x = x →
     (∃ V ∈ 𝓝 x, ∀ O : Set E, IsOpen O → IsPreconnected O → x ∈ O → closure O ⊆ U ∩ V → IsCompact (closure O) → (∀ z ∈ U, g z ∈ O ↔ z ∈ O) → ¬ IsPreconnected {z ∈ O | g z ≠ z}) →
     ∃ f : (Fin 2 → ℝ) → E, ContinuousOn f (closedBall 0 1) ∧ InjOn f (closedBall 0 1) ∧ f 0 = x ∧ ∃ W, IsOpen W ∧ f '' ball 0 1 = {z ∈ U | g z = z} ∩ W) →
  ∀ (Γ M : Type) [Group Γ] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (Fin 3 → ℝ) M] [MulAction Γ M] [ContinuousConstSMul Γ M]
      [ProperlyDiscontinuousSMul Γ M],
  let D := Fin 2 → ℝ
  let X := ↥(singularLocus Γ M)
  let T := fun {Y : Type} [TopologicalSpace Y] (S : Set Y) (x : Y) ↦
    ∃ L : Set (Set Y), L.Finite ∧ (∀ A ∈ L, ∃ f : ℝ → Y, ∃ a b, a < b ∧ ContinuousOn f (Icc a b) ∧ InjOn f (Icc a b) ∧ f a = x ∧ f '' Icc a b = A) ∧
    (∀ A ∈ L, ∀ B ∈ L, A ≠ B → A ∩ B ⊆ {x}) ∧ ∀ᶠ y in 𝓝 x, y ∈ S ↔ y = x ∨ y ∈ ⋃₀ L
  ∃ S : Set X, IsClosed S ∧ (∀ x ∈ S, T S x) ∧ ∀ x : X,
  let B := insert x S
  let Q := fun (q : D → X) ↦
    ∃ U, IsOpen U ∧ 0 ∈ U ∧ ContinuousOn q U ∧ q 0 = x ∧ (∀ z ∈ U, q z = x → z = 0) ∧
    (∀ y, (U ∩ q ⁻¹' {y}).Finite) ∧ T (q ⁻¹' B) 0 ∧
    (∀ V ⊆ U \ q ⁻¹' B, IsOpen V → IsOpen (q '' V)) ∧
    ∃ G : Set (D → D), G.Finite ∧
      (∀ g ∈ G, ContinuousOn g U ∧ MapsTo g U U ∧ EqOn (q ∘ g) q U ∧ ∃ n : ℕ, 0 < n ∧ EqOn g^[n] id U ∧ ∀ z ∈ U, q z ∉ B → g z ≠ z) ∧
      ∀ y ∈ U, ∀ z ∈ U, y ≠ z → q y ∉ B → q y = q z → ∃ g ∈ G, g y = z
  ∃ L : Set (D → X), L.Finite ∧ (∀ q ∈ L, Q q) ∧
    ∀ V ∈ 𝓝 (0 : D), B ∪ (⋃ q ∈ L, q '' V) ∈ 𝓝 x

def H3 : Prop :=
  (let D := Fin 2 → ℝ
  let F := ZMod 2
  let A := fun (p q : D) (K : Set D) ↦ ∃ f : ℝ → D, ∃ a b, a < b ∧ ContinuousOn f (Icc a b) ∧ InjOn f (Icc a b) ∧ f a = p ∧ f b = q ∧ f '' Icc a b = K
  let C := fun (K : Set D) a b ↦ b ∈ connectedComponentIn Kᶜ a
  ∀ r : ℝ, 0 < r → ∃ (t : D → D → D → F) (s : ℝ) (w : D), r < s ∧ w ∉ ball 0 s ∧ t w = 0 ∧
    ∀ K ⊆ ball 0 r, IsCompact K →
    (∀ z, z ∉ ball 0 s → C K z w) ∧
    (∀ a, a ∉ K → ∃ e > 0, ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, dist x y < e → dist y z < e → dist x z < e → t a x y + t a y z + t a x z = 0) ∧
    (∀ a b, a ∉ K → b ∉ K → (C K a b ↔ ∃ u : D → F, ∃ e > 0, ∀ x ∈ K, ∀ y ∈ K, dist x y < e → t a x y + t b x y = u x + u y)) ∧
    (∀ p q I J, A p q I → A p q J → I ∩ J = {p,q} → K = I ∪ J → ∃ a b, a ∉ K ∧ b ∉ K ∧ ¬ C K a b)) →
  let D := Fin 2 → ℝ
  let T := fun (S : Set D) (x : D) ↦
    ∃ L : Set (Set D), L.Finite ∧ (∀ A ∈ L, ∃ f : ℝ → D, ∃ a b, a < b ∧ ContinuousOn f (Icc a b) ∧ InjOn f (Icc a b) ∧ f a = x ∧ f '' Icc a b = A) ∧
    (∀ A ∈ L, ∀ B ∈ L, A ≠ B → A ∩ B ⊆ {x}) ∧ ∀ᶠ y in 𝓝 x, y ∈ S ↔ y = x ∨ y ∈ ⋃₀ L
  ∀ (X : Type) [MetricSpace X] (S : Set X) (x : X) (q : D → X), IsClosed S → x ∈ S →
  (∃ U, IsOpen U ∧ 0 ∈ U ∧ ContinuousOn q U ∧ q 0 = x ∧ (∀ z ∈ U, q z = x → z = 0) ∧
    (∀ y, (U ∩ q ⁻¹' {y}).Finite) ∧ T (q ⁻¹' S) 0 ∧
    (∀ V ⊆ U \ q ⁻¹' S, IsOpen V → IsOpen (q '' V)) ∧
    ∃ G : Set (D → D), G.Finite ∧
      (∀ g ∈ G, ContinuousOn g U ∧ MapsTo g U U ∧ EqOn (q ∘ g) q U ∧ ∃ n : ℕ, 0 < n ∧ EqOn g^[n] id U ∧ ∀ z ∈ U, q z ∉ S → g z ≠ z) ∧
      ∀ y ∈ U, ∀ z ∈ U, y ≠ z → q y ∉ S → q y = q z → ∃ g ∈ G, g y = z) →
  let P := fun (f : D → X) ↦ ContinuousOn f (closedBall 0 1) ∧
    (∀ y, (closedBall 0 1 ∩ f ⁻¹' {y}).Finite) ∧ (∀ z ∈ ball 0 1, f z ∈ S → z = 0) ∧
    (∀ᶠ y in 𝓝 x, y ∈ f '' sphere 0 1 → y ∈ S) ∧
    ∀ V ⊆ ball 0 1, IsOpen V → IsOpen (f '' V \ S) ∧ InjOn f (V \ f ⁻¹' S)
  ∃ L : Set (D → X), L.Finite ∧ (∀ f ∈ L, P f) ∧ ∀ᶠ z in 𝓝 0, q z ∉ S → ∃ f ∈ L, q z ∈ f '' ball 0 1

def H4 : Prop :=
  (let D := Fin 2 → ℝ
   let F := ZMod 2
   let A := fun (p q : D) (K : Set D) ↦ ∃ f : ℝ → D, ∃ a b, a < b ∧ ContinuousOn f (Icc a b) ∧ InjOn f (Icc a b) ∧ f a = p ∧ f b = q ∧ f '' Icc a b = K
   let C := fun (K : Set D) a b ↦ b ∈ connectedComponentIn Kᶜ a
   ∀ r : ℝ, 0 < r → ∃ (t : D → D → D → F) (s : ℝ) (w : D), r < s ∧ w ∉ ball 0 s ∧ t w = 0 ∧
     ∀ K ⊆ ball 0 r, IsCompact K →
     (∀ z, z ∉ ball 0 s → C K z w) ∧
     (∀ a, a ∉ K → ∃ e > 0, ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, dist x y < e → dist y z < e → dist x z < e → t a x y + t a y z + t a x z = 0) ∧
     (∀ a b, a ∉ K → b ∉ K → (C K a b ↔ ∃ u : D → F, ∃ e > 0, ∀ x ∈ K, ∀ y ∈ K, dist x y < e → t a x y + t b x y = u x + u y)) ∧
     (∀ p q I J, A p q I → A p q J → I ∩ J = {p,q} → K = I ∪ J → ∃ a b, a ∉ K ∧ b ∉ K ∧ ¬ C K a b)) →
  let D := Fin 2 → ℝ
  let T := fun {Y : Type} [TopologicalSpace Y] (S : Set Y) (x : Y) ↦
    ∃ L : Set (Set Y), L.Finite ∧ (∀ A ∈ L, ∃ f : ℝ → Y, ∃ a b, a < b ∧ ContinuousOn f (Icc a b) ∧ InjOn f (Icc a b) ∧ f a = x ∧ f '' Icc a b = A) ∧
    (∀ A ∈ L, ∀ B ∈ L, A ≠ B → A ∩ B ⊆ {x}) ∧ ∀ᶠ y in 𝓝 x, y ∈ S ↔ y = x ∨ y ∈ ⋃₀ L
  ∀ (X : Type) [MetricSpace X] [SecondCountableTopology X] (S : Set X),
    IsClosed S → (∀ x ∈ S, T S x) →
    (∀ x : X,
    let B := insert x S
    let P := fun (f : D → X) ↦ ContinuousOn f (closedBall 0 1) ∧
    (∀ y, (closedBall 0 1 ∩ f ⁻¹' {y}).Finite) ∧ (∀ z ∈ ball 0 1, f z ∈ B → z = 0) ∧
    (∀ᶠ y in 𝓝 x, y ∈ f '' sphere 0 1 → y ∈ B) ∧
    ∀ V ⊆ ball 0 1, IsOpen V → IsOpen (f '' V \ B) ∧ InjOn f (V \ f ⁻¹' B)
    ∃ L : Set (D → X), L.Finite ∧ (∀ f ∈ L, P f) ∧ B ∪ (⋃ f ∈ L, f '' ball 0 1) ∈ 𝓝 x) →
    Nonempty (CWComplex (univ : Set X))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_420360.main := by
  classical
  intro h1 h2 h3 h4 Γ M _ _ _ _ _ _ _ _
  let X := ↥(singularLocus Γ M)
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Fin 3 → ℝ) M
  have hπ : IsOpenQuotientMap (Quotient.mk (MulAction.orbitRel Γ M)) :=
    MulAction.isOpenQuotientMap_quotientMk
  have : LocallyCompactSpace (Quotient (MulAction.orbitRel Γ M)) := hπ.locallyCompactSpace
  have : SecondCountableTopology (Quotient (MulAction.orbitRel Γ M)) :=
    ContinuousConstSMul.secondCountableTopology
  have : TopologicalSpace.MetrizableSpace X :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable X
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨S, hc, hs, h⟩ := h2 h1.1 Γ M
  apply h4 h1.2 X S hc hs
  intro x
  obtain ⟨L, hL, hQ, hcov⟩ := h x
  have : Finite L := hL
  choose Z hf hp hz using fun q : L ↦
    h3 h1.2 X (insert x S) x q.val (isClosed_singleton.union hc) (mem_insert x S) (hQ q.val q.property)
  refine ⟨⋃ q, Z q, finite_iUnion hf, ?_, ?_⟩
  · intro f hmem
    obtain ⟨q, hq⟩ := mem_iUnion.1 hmem
    exact hp q f hq
  · have hv := eventually_all.2 hz
    apply mem_of_superset (hcov _ hv)
    rintro y (hy | hy)
    · exact Or.inl hy
    by_cases hys : y ∈ insert x S
    · exact Or.inl hys
    obtain ⟨q, hq, z, hz', rfl⟩ := mem_iUnion₂.1 hy
    obtain ⟨f, hf, h⟩ := hz' ⟨q, hq⟩ hys
    exact Or.inr (mem_iUnion₂.2 ⟨f, mem_iUnion.2 ⟨⟨q, hq⟩, hf⟩, h⟩)

end OMA.R_mo_420360_R1