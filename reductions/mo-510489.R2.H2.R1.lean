import OMAReductions.R_mo_510489_R2

namespace OMA.R_mo_510489_R2_H2_R1
open Set Metric
open scoped NNReal InnerProductSpace
open OMA.S_mo_510489

/-- Exhaustion by nested Jordan polygons with compact closures. -/
def H1 : Prop :=
  let polygon (P : Set Plane) :=
    IsOpen P ∧ Bornology.IsBounded P ∧ OMA.S_mo_510489.IsSimplyConnected P ∧
    ∃ (s : Curve) (m : ℕ) (t : Fin (m+1) → ℝ),
      3 ≤ m ∧ StrictMono t ∧ t 0 = 0 ∧ t (Fin.last m) = 1 ∧
      ContinuousOn s interval ∧ InjOn s (Ico 0 1) ∧ s 0 = s 1 ∧ s '' interval = frontier P ∧
      ∀ i : Fin m, MapsTo s (Icc (t i.castSucc) (t i.succ))
        (segment ℝ (s (t i.castSucc)) (s (t i.succ)))
  ∀ U : Set Plane, IsOpen U → OMA.S_mo_510489.IsSimplyConnected U →
    ∃ P : ℕ → Set Plane, (∀ n, polygon (P n)) ∧
      (∀ n, IsOpen (P n) ∧ IsCompact (closure (P n))) ∧
      (∀ n, closure (P n) ⊆ P (n+1)) ∧ (⋃ n, P n) = U

/-- Select supported cuts along a polygon exhaustion with absolute constants. -/
def H2 : Prop :=
  let polygon (P : Set Plane) :=
    IsOpen P ∧ Bornology.IsBounded P ∧ OMA.S_mo_510489.IsSimplyConnected P ∧
    ∃ (s : Curve) (m : ℕ) (t : Fin (m+1) → ℝ),
      3 ≤ m ∧ StrictMono t ∧ t 0 = 0 ∧ t (Fin.last m) = 1 ∧
      ContinuousOn s interval ∧ InjOn s (Ico 0 1) ∧ s 0 = s 1 ∧ s '' interval = frontier P ∧
      ∀ i : Fin m, MapsTo s (Icc (t i.castSucc) (t i.succ))
        (segment ℝ (s (t i.castSucc)) (s (t i.succ)))
  let interior (g : Curve) := g '' Ioo 0 1
  let good (A : ℝ≥0) (b M k : ℝ) (P : Set Plane) (G : Set Curve) : Prop :=
      (∀ g ∈ G, IsCrosscut P g ∧
        ∃ (a v : ℂ) (w : ℝ) (c : Plane) (r : ℝ),
          EqOn g (fun t => Complex.orthonormalBasisOneI.repr
            (a + v * (t : ℂ) * dslope Complex.exp 0 ((w : ℂ) * Complex.I * (t : ℂ)))) interval ∧
          |w| ≤ 2 * Real.pi ∧ ball c r ⊆ P ∧ MapsTo g interval (closedBall c r) ∧
          g 0 ∈ sphere c r ∧ g 1 ∈ sphere c r ∧ ‖v‖ ≤ M * dist (g 0) (g 1) ∧
          k * ‖v‖ * r ≤ |⟪Complex.orthonormalBasisOneI.repr v, g 0 - c⟫_ℝ|) ∧
      (∀ g ∈ G, ∀ h ∈ G, g ≠ h → ∀ x ∈ interior g, ∀ y ∈ interior h,
        ∀ r > 0, ball x r ⊆ P → ball y r ⊆ P → b * r ≤ dist x y) ∧
      ∀ x y, (∃ g : Curve, IsPath (remainder P G) x y g) →
        ∃ g : Curve, IsPath (remainder P G) x y g ∧
          LipschitzOnWith (A * ⟨dist x y, dist_nonneg⟩) g interval ∧
          ∀ t ∈ Ioo 0 1, ∀ z ∉ remainder P G,
            dist x y / (A : ℝ) * min t (1-t) ≤ dist (g t) z
  ∃ (A : ℝ≥0) (b M k : ℝ), 1 ≤ A ∧ 0 < b ∧ 0 < M ∧ 0 < k ∧
    ∀ P : ℕ → Set Plane, (∀ n, polygon (P n)) →
    (∀ n, IsOpen (P n) ∧ IsCompact (closure (P n))) →
    (∀ n, closure (P n) ⊆ P (n+1)) →
    ∃ G : ℕ → Set Curve, ∀ n, good A b M k (P n) (G n)

/-- Stability of the path bound under nested exhaustion, given supported cuts. -/
def H3 : Prop :=
  let interior (g : Curve) := g '' Ioo 0 1
  let good (A : ℝ≥0) (b M k : ℝ) (P : Set Plane) (G : Set Curve) : Prop :=
      (∀ g ∈ G, IsCrosscut P g ∧
        ∃ (a v : ℂ) (w : ℝ) (c : Plane) (r : ℝ),
          EqOn g (fun t => Complex.orthonormalBasisOneI.repr
            (a + v * (t : ℂ) * dslope Complex.exp 0 ((w : ℂ) * Complex.I * (t : ℂ)))) interval ∧
          |w| ≤ 2 * Real.pi ∧ ball c r ⊆ P ∧ MapsTo g interval (closedBall c r) ∧
          g 0 ∈ sphere c r ∧ g 1 ∈ sphere c r ∧ ‖v‖ ≤ M * dist (g 0) (g 1) ∧
          k * ‖v‖ * r ≤ |⟪Complex.orthonormalBasisOneI.repr v, g 0 - c⟫_ℝ|) ∧
      (∀ g ∈ G, ∀ h ∈ G, g ≠ h → ∀ x ∈ interior g, ∀ y ∈ interior h,
        ∀ r > 0, ball x r ⊆ P → ball y r ⊆ P → b * r ≤ dist x y) ∧
      ∀ x y, (∃ g : Curve, IsPath (remainder P G) x y g) →
        ∃ g : Curve, IsPath (remainder P G) x y g ∧
          LipschitzOnWith (A * ⟨dist x y, dist_nonneg⟩) g interval ∧
          ∀ t ∈ Ioo 0 1, ∀ z ∉ remainder P G,
            dist x y / (A : ℝ) * min t (1-t) ≤ dist (g t) z
  ∀ (A : ℝ≥0) (b M k : ℝ), 1 ≤ A → 0 < b → 0 < M → 0 < k →
    (∀ U : Set Plane, IsOpen U → OMA.S_mo_510489.IsSimplyConnected U →
      (∀ v : Plane, v ≠ 0 → ∀ d : ℝ, ∃ z ∉ U, d < ⟪z, v⟫_ℝ) →
      ∃ (P : ℕ → Set Plane) (G : ℕ → Set Curve),
        (∀ n, IsOpen (P n) ∧ IsCompact (closure (P n))) ∧
        (∀ n, closure (P n) ⊆ P (n+1)) ∧ (⋃ n, P n) = U ∧
        (∀ n, good A b M k (P n) (G n))) →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ U : Set Plane, IsOpen U → OMA.S_mo_510489.IsSimplyConnected U →
      ∃ cuts : Set Curve,
        cuts.Countable ∧
        (∀ γ ∈ cuts, IsCrosscut U γ) ∧
        (∀ γ ∈ cuts, ∀ η ∈ cuts, γ ≠ η →
          Disjoint (γ '' Ioo 0 1) (η '' Ioo 0 1)) ∧
        IsOpen (remainder U cuts) ∧
        ComponentsQuasiconvex (remainder U cuts) C

theorem main : H1 → H2 → H3 → OMA.R_mo_510489_R2.H2 := by
  intro exhaust selectCuts transfer
  obtain ⟨A,b,M,k,hA,hb,hM,hk,select⟩ := selectCuts
  have ready := transfer A b M k hA hb hM hk (by
    intro U ho hs _
    obtain ⟨P,hP,hc,hn,hu⟩ := exhaust U ho hs
    obtain ⟨G,hG⟩ := select P hP hc hn
    exact ⟨P,G,hc,hn,hu,hG⟩)
  obtain ⟨C,hC,h⟩ := ready
  exact ⟨C,hC,fun U ho hs _ => h U ho hs⟩

end OMA.R_mo_510489_R2_H2_R1
