import OMAStatements.S_mo_61136

open OMA.S_mo_61136

namespace OMA.P_mo_61136

lemma wedge_ne_zero {d n : ℕ} {v : Fin n → Coord d} (hv : LinearIndependent ℝ v) :
    exteriorPower.ιMulti ℝ n v ≠ 0 := by
  let s := Set.powersetCard.ofFinEmbEquiv ((OrderIso.refl (Fin n)).toOrderEmbedding)
  have hs := (exteriorPower.ιMulti_family_linearIndependent_field n hv).ne_zero s
  simpa [exteriorPower.ιMulti_family, s, Function.comp_def] using hs

lemma carrier_eq_span {d n : ℕ} {v : Fin n → Coord d} (hv : LinearIndependent ℝ v) :
    carrier (exteriorPower.ιMulti ℝ n v) =
      (Submodule.span ℝ (Set.range v) : Set (Coord d)) := by
  ext x
  have hmul : ExteriorAlgebra.ιMulti ℝ (n + 1) (Fin.cons x v) =
      ExteriorAlgebra.ι ℝ x * (exteriorPower.ιMulti ℝ n v : ExteriorAlgebra ℝ (Coord d)) := by
    simp [Matrix.vecTail]
  change ExteriorAlgebra.ι ℝ x * (exteriorPower.ιMulti ℝ n v : ExteriorAlgebra ℝ (Coord d)) =
    0 ↔ x ∈ Submodule.span ℝ (Set.range v)
  rw [← hmul]
  constructor
  · intro h
    by_contra hx
    have hcons := linearIndependent_finCons.mpr ⟨hv, hx⟩
    exact wedge_ne_zero hcons (Subtype.ext h)
  · intro hx
    exact (ExteriorAlgebra.ιMulti ℝ (n + 1)).map_linearDependent _
      (fun h => (linearIndependent_finCons.mp h).2 hx)

lemma represent_plane (d k : ℕ) (P : Submodule ℝ (Coord d)) (hk : Module.finrank ℝ P = k) :
    ∃ b : Module.Basis (Fin k) ℝ P,
      let v : Fin k → Coord d := fun i => b i
      let z := exteriorPower.ιMulti ℝ k v
      z ≠ 0 ∧
      tangentLine k P = Submodule.span ℝ {z} ∧
      carrier z = (P : Set (Coord d)) ∧
      (∀ (j : ℕ) (ω : Form d j), ω.compLinearMap P.subtype = 0 ↔
        ∀ s : Fin j → Fin k, Function.Injective s →
          exteriorPower.alternatingMapLinearEquiv ω
            (exteriorPower.ιMulti ℝ j (v ∘ s)) = 0) ∧
      (∀ ω : Form d k, ω.compLinearMap P.subtype = 0 ↔
        exteriorPower.alternatingMapLinearEquiv ω z = 0) := by
  let b := Module.finBasisOfFinrankEq ℝ P hk
  let v : Fin k → Coord d := P.subtype ∘ b
  let z := exteriorPower.ιMulti ℝ k v
  have hv : LinearIndependent ℝ v := b.linearIndependent.map' _
    (LinearMap.ker_eq_bot.mpr P.subtype_injective)
  have hz : z ≠ 0 := wedge_ne_zero hv
  have hspan : Submodule.span ℝ (Set.range v) = P := by
    rw [show v = P.subtype ∘ b from rfl, Set.range_comp, ← Submodule.map_span,
      b.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hzmem : z ∈ tangentLine k P := by
    exact ⟨exteriorPower.ιMulti ℝ k b, exteriorPower.map_apply_ιMulti P.subtype b⟩
  have hdim : Module.finrank ℝ (tangentLine k P) = 1 := by
    unfold tangentLine
    rw [LinearMap.finrank_range_of_inj
      (exteriorPower.map_injective_field (n := k) P.subtype_injective),
      exteriorPower.finrank_eq, hk, Nat.choose_self]
  have hline : tangentLine k P = Submodule.span ℝ {z} := by
    symm
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hzmem)
    rw [hdim, finrank_span_singleton hz]
  have hall (j : ℕ) (ω : Form d j) : ω.compLinearMap P.subtype = 0 ↔
      ∀ s : Fin j → Fin k, Function.Injective s →
        exteriorPower.alternatingMapLinearEquiv ω (exteriorPower.ιMulti ℝ j (v ∘ s)) = 0 := by
    constructor
    · intro h s _
      simpa [v, Function.comp_def, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti] using
        AlternatingMap.congr_fun h (b ∘ s)
    · intro h
      apply b.ext_alternating
      intro s hs
      simpa [v, Function.comp_def, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti] using h s hs
  refine ⟨b, hz, hline, ?_, hall, ?_⟩
  · change carrier z = _
    rw [show z = exteriorPower.ιMulti ℝ k v from rfl, carrier_eq_span hv, hspan]
  · intro ω
    constructor
    · intro h
      simpa [z, v, Function.comp_def] using (hall k ω).mp h id Function.injective_id
    · intro h
      let L := exteriorPower.alternatingMapLinearEquiv ω
      have hker : tangentLine k P ≤ L.ker := by
        rw [hline, Submodule.span_singleton_le_iff_mem]
        exact h
      ext a
      have hm : exteriorPower.ιMulti ℝ k (P.subtype ∘ a) ∈ tangentLine k P :=
        ⟨exteriorPower.ιMulti ℝ k a, exteriorPower.map_apply_ιMulti P.subtype a⟩
      have ha : L (exteriorPower.ιMulti ℝ k (P.subtype ∘ a)) = 0 := hker hm
      simpa [L, Function.comp_def, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti] using ha

lemma represent_laplace (u : Coord 2 → ℝ) (x : Coord 2) (hu : DifferentiableAt ℝ u x)
    (hp : ∀ i, DifferentiableAt ℝ (coordinateDeriv i u) x) :
    jetBivector u x ≠ 0 ∧
    laplacePairing (jetBivector u x) =
      coordinateDeriv 0 (coordinateDeriv 0 u) x + coordinateDeriv 1 (coordinateDeriv 1 u) x := by
  have hD : DifferentiableAt ℝ (firstJet u) x := by
    apply differentiableAt_pi.mpr
    intro i
    fin_cases i
    · exact differentiableAt_apply (𝕜 := ℝ) (0 : Fin 2) x
    · exact differentiableAt_apply (𝕜 := ℝ) (1 : Fin 2) x
    · exact hu
    · exact hp 0
    · exact hp 1
  let v (i : Fin 2) := fderiv ℝ (firstJet u) x (Pi.single i 1)
  have hcoord (i : Fin 2) (j : Fin 5) :
      v i j = fderiv ℝ (fun y => firstJet u y j) x (Pi.single i 1) := by
    rw [fderiv_apply hD j]
    rfl
  have h0 (i : Fin 2) : v i 0 = (Pi.single i 1 : Coord 2) 0 := by
    rw [hcoord]
    change fderiv ℝ (ContinuousLinearMap.proj 0 : Coord 2 →L[ℝ] ℝ) x _ = _
    simp
  have h1 (i : Fin 2) : v i 1 = (Pi.single i 1 : Coord 2) 1 := by
    rw [hcoord]
    change fderiv ℝ (ContinuousLinearMap.proj 1 : Coord 2 →L[ℝ] ℝ) x _ = _
    simp
  have h3 (i : Fin 2) : v i 3 = coordinateDeriv i (coordinateDeriv 0 u) x := hcoord i 3
  have h4 (i : Fin 2) : v i 4 = coordinateDeriv i (coordinateDeriv 1 u) x := hcoord i 4
  change exteriorPower.ιMulti ℝ 2 v ≠ 0 ∧
    laplacePairing (exteriorPower.ιMulti ℝ 2 v) = _
  constructor
  · let test := exteriorPower.alternatingMapToDual ℝ (Coord 5) 2
      ![LinearMap.proj 0, LinearMap.proj 1]
    have heval : test (exteriorPower.ιMulti ℝ 2 v) = 1 := by
      norm_num [test, exteriorPower.alternatingMapToDual_apply_ιMulti,
        Matrix.det_fin_two, h0, h1, Pi.single_apply]
    intro hz
    rw [hz, map_zero] at heval
    exact zero_ne_one heval
  · norm_num [laplacePairing, exteriorPower.alternatingMapToDual_apply_ιMulti,
      Matrix.det_fin_two, h0, h1, h3, h4, Pi.single_apply]

end OMA.P_mo_61136

theorem OMA.solution : type_of% @OMA.S_mo_61136.main :=
  ⟨OMA.P_mo_61136.represent_plane, OMA.P_mo_61136.represent_laplace⟩
