import OMAStatements.S_mo_358098
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Topology.UrysohnsLemma

open OMA.S_mo_358098

namespace OMA.P_mo_358098

abbrev q {G : Type*} [Group G] := Quotient.mk (conjSetoid G)

theorem qopen (G : Type*) [TopologicalSpace G] [Group G] [IsTopologicalGroup G] :
    IsOpenMap (q : G → _) := by
  have he : conjSetoid G = MulAction.orbitRel (ConjAct G) G := by
    refine Setoid.ext fun x y => ?_
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    constructor
    · intro h
      obtain ⟨g, hg⟩ := (conjSetoid G).symm h
      exact ⟨ConjAct.toConjAct g, hg⟩
    · rintro ⟨g, hg⟩
      exact (conjSetoid G).symm ⟨ConjAct.ofConjAct g, hg⟩
  unfold q
  rw [he]
  exact isOpenMap_quotient_mk'_mul

theorem qt2 (G : Type*) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] : T2Space (Quotient (conjSetoid G)) := by
  apply (t2Space_iff_of_isOpenQuotientMap
    ⟨Quot.mk_surjective, continuous_quot_mk, qopen G⟩).2
  let F : G × G → G × G := fun p => (p.1, p.2 * p.1 * p.2⁻¹)
  have hc : Continuous F := by dsimp [F]; fun_prop
  have he : {p : G × G | q p.1 = q p.2} = Set.range F := by
    ext ⟨x, y⟩
    constructor
    · intro h
      obtain ⟨g, hg⟩ := Quotient.exact h
      exact ⟨(x, g), Prod.ext rfl hg⟩
    · rintro ⟨⟨a, g⟩, h⟩
      cases h
      exact Quotient.sound ⟨g, rfl⟩
  change IsClosed {p : G × G | q p.1 = q p.2}
  rw [he]
  exact (isCompact_range hc).isClosed

theorem class_iff {G : Type*} [TopologicalSpace G] [Group G] (f : C(G, ℂ)) :
    f ∈ classFunctionSubalgebra G ↔ ∀ x y : G, q x = q y → f x = f y := by
  constructor
  · intro h x y he
    obtain ⟨g, hg⟩ := Quotient.exact he
    rw [← hg]
    have hh := (show ∀ a b : G, f (a * b) = f (b * a) from h) (g * x) g⁻¹
    rw [← mul_assoc, inv_mul_cancel, one_mul] at hh
    exact hh.symm
  · intro h
    change ∀ x y : G, f (x * y) = f (y * x)
    intro x y
    exact h _ _ (Quotient.sound ⟨y, by group⟩)

def descend {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
    (f : C(G, X)) (h : ∀ x y : G, q x = q y → f x = f y) :
    C(Quotient (conjSetoid G), X) :=
  ⟨Quotient.lift f (fun x y e => h x y (Quotient.sound e)), f.continuous.quotient_lift _⟩

theorem separate {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {x y : X} (h : ∀ f : C(X, ℂ), f x = f y) : x = y := by
  by_contra hn
  obtain ⟨f, hx, hy, _⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := x)) (isClosed_singleton (x := y)) (Set.disjoint_singleton.mpr hn)
  have hx' : f x = 0 := hx (Set.mem_singleton x)
  have hy' : f y = 1 := hy (Set.mem_singleton y)
  let coeR : C(ℝ, ℂ) := ⟨Complex.ofReal, Complex.continuous_ofReal⟩
  have hh := congrArg Complex.re (h (coeR.comp f))
  change f x = f y at hh
  rw [hx', hy'] at hh
  exact zero_ne_one hh

theorem preserving_iff {G H : Type*} [Group G] [Group H] (φ : G → H) :
    IsConjPreserving φ ↔ ∀ x y : G, q x = q y → q (φ x) = q (φ y) := by
  constructor
  · intro h x y he
    obtain ⟨g, hg⟩ := Quotient.exact he
    exact Quotient.sound (hg ▸ h g x)
  · intro h g x
    exact Quotient.exact (h x _ (Quotient.sound ⟨g, rfl⟩))

theorem classical_eq (G : Type*) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [CompactSpace G] : cocommSubalgebra (classicalCoprod G) (classicalFlip G) =
      classFunctionSubalgebra G := by
  apply StarSubalgebra.ext
  intro f
  change classicalCoprod G f = classicalFlip G (classicalCoprod G f) ↔
    ∀ x y : G, f (x * y) = f (y * x)
  exact ⟨fun h x y => DFunLike.congr_fun h (x, y),
    fun h => ContinuousMap.ext fun p => h p.1 p.2⟩

end OMA.P_mo_358098

open OMA.P_mo_358098
open scoped CStarAlgebra

theorem OMA.solution : type_of% @OMA.S_mo_358098.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G _ _ _ _ _
    let Q := Quotient (conjSetoid G)
    let qm : C(G, Q) := ⟨q, continuous_quot_mk⟩
    let P := ContinuousMap.compStarAlgHom' ℂ ℂ qm
    let R := P.codRestrict (classFunctionSubalgebra G)
      (fun f => (class_iff _).2 fun _ _ h => congrArg f h)
    have hinj : Function.Injective R := by
      intro f g h
      apply ContinuousMap.ext
      rintro ⟨x⟩
      exact congrArg (fun k : classFunctionSubalgebra G => (k : C(G, ℂ)) x) h
    have hsur : Function.Surjective R := by
      intro f
      refine ⟨descend f.val ((class_iff _).1 f.property), Subtype.ext ?_⟩
      exact ContinuousMap.ext fun _ => rfl
    refine ⟨inferInstance, qt2 G, qopen G, StarAlgEquiv.ofBijective R ⟨hinj, hsur⟩,
      fun _ _ => rfl, fun f => ?_⟩
    change ‖P f‖ = ‖f‖
    apply le_antisymm
    · exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x => f.norm_coe_le_norm (q x)
    · apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
      rintro ⟨x⟩
      exact (P f).norm_coe_le_norm x
  · intro G H _ _ _ _ _ _ _
    letI := qt2 H
    refine ⟨fun φ => ?_, ?_, ?_⟩
    · rw [preserving_iff]
      constructor
      · rintro ⟨ψ, hψ⟩ x y h
        exact separate fun f => ((hψ f x).symm.trans (congrArg (ψ f) h)).trans (hψ f y)
      · intro h
        let F : C(G, Quotient (conjSetoid H)) := ⟨q ∘ φ, continuous_quot_mk.comp φ.continuous⟩
        exact ⟨ContinuousMap.compStarAlgHom' ℂ ℂ (descend F h), fun _ _ => rfl⟩
    · intro φ hm g x
      rcases hm with h | h
      · have h1 : φ 1 = 1 := mul_right_cancel (b := φ 1) (by simpa using (h 1 1).symm)
        have hi : (φ g)⁻¹ = φ g⁻¹ := inv_eq_of_mul_eq_one_right (by rw [← h, mul_inv_cancel, h1])
        exact ⟨φ g, by rw [hi, ← h, ← h]⟩
      · have h1 : φ 1 = 1 := mul_right_cancel (b := φ 1) (by simpa using (h 1 1).symm)
        have hi : (φ g⁻¹)⁻¹ = φ g := inv_eq_of_mul_eq_one_right (by rw [← h, mul_inv_cancel, h1])
        exact ⟨φ g⁻¹, by rw [hi, h, h, mul_assoc]⟩
    · intro K _ _ φ₁ φ₂ h₁ h₂
      refine ⟨(preserving_iff _).2 fun x y h =>
        (preserving_iff _).1 h₂ _ _ ((preserving_iff _).1 h₁ x y h), ?_⟩
      intro ψ₁ ψ₂ ψ₁₂ e₁ e₂ e₁₂
      apply StarAlgHom.ext
      intro f
      apply ContinuousMap.ext
      rintro ⟨x⟩
      exact (e₁₂ f x).trans ((e₁ (ψ₂ f) x).trans (e₂ f (φ₁ x))).symm
  · intro A A₂ _ _ Δ σ
    exact isClosed_eq (map_continuous Δ) ((map_continuous σ).comp (map_continuous Δ))
  · intro A A₂ B B₂ _ _ _ _ ΔA σA ΔB σB Φ
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro ⟨Ψ, hΨ⟩ a ha
      rw [← hΨ ⟨a, ha⟩]
      exact (Ψ ⟨a, ha⟩).property
    · intro h
      exact ⟨(Φ.comp (cocommSubalgebra ΔA σA).subtype).codRestrict _
        (fun a => h a a.property), fun _ => rfl⟩
    · rintro ⟨Φ₂, hs, hc⟩ a ha
      change ΔA a = σA (ΔA a) at ha
      change ΔB (Φ a) = σB (ΔB (Φ a))
      have he : Φ₂ (ΔA a) = σB (Φ₂ (ΔA a)) := (congrArg Φ₂ ha).trans (hs _)
      rcases hc with hc | hc
      · rw [hc a]
        exact he
      · rw [hc a]
        exact congrArg σB he
  · intro G H _ _ _ _ _ _ _ _ _
    letI := qt2 H
    refine ⟨classical_eq G, fun φ => ?_⟩
    rw [classical_eq G, classical_eq H, preserving_iff]
    constructor
    · intro h x y he
      apply separate
      intro f
      let F : C(H, ℂ) := f.comp ⟨q, continuous_quot_mk⟩
      exact (class_iff _).1 (h F ((class_iff F).2 fun _ _ e => congrArg f e)) x y he
    · intro h f hf
      exact (class_iff _).2 fun x y he => (class_iff _).1 hf _ _ (h x y he)
