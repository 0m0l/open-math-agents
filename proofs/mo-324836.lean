import OMAStatements.S_mo_324836
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open OMA.S_mo_324836 Module Topology

/-- Unique solvability after fixing kernel coordinates, together with
surjective compatibility data, gives the full Fredholm description. -/
private theorem normalizedSolve {X Y K C : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
    (L : X →L[ℝ] Y) (N : X →L[ℝ] K) (A : Y →L[ℝ] C)
    (hs : Function.Surjective A) (hz : ∀ x, A (L x) = 0)
    (solve : ∀ y k, A y = 0 → ∃! x, L x = y ∧ N x = k)
    {n m : ℕ} {i : ℤ} (hn : finrank ℝ K = n) (hm : finrank ℝ C = m)
    (hi : (n : ℤ) - m = i) : FredholmData L N A n m i := by
  have ran : L.range = A.ker := by
    ext y
    change (∃ x, L x = y) ↔ A y = 0
    constructor
    · rintro ⟨x, rfl⟩
      exact hz x
    · intro hy
      obtain ⟨x, hx, _⟩ := solve y 0 hy
      exact ⟨x, hx.1⟩
  have bij : Function.Bijective (N.domRestrict L.ker) := by
    constructor
    · intro x y h
      apply Subtype.ext
      exact (solve 0 (N y) (map_zero A)).unique ⟨x.2, h⟩ ⟨y.2, rfl⟩
    · intro k
      obtain ⟨x, hx, _⟩ := solve 0 k (map_zero A)
      exact ⟨⟨x, hx.1⟩, hx.2⟩
  let kerE := LinearEquiv.ofBijective (N.domRestrict L.ker).toLinearMap bij
  let cokerE : (Y ⧸ L.range) ≃ₗ[ℝ] C := by
    rw [ran]
    exact A.toLinearMap.quotKerEquivOfSurjective hs
  have : FiniteDimensional ℝ L.ker :=
    FiniteDimensional.of_injective kerE.toLinearMap kerE.injective
  have : FiniteDimensional ℝ (Y ⧸ L.range) :=
    FiniteDimensional.of_injective cokerE.toLinearMap cokerE.injective
  have closed : IsClosed (L.range : Set Y) := by
    rw [ran]
    exact A.isClosed_ker
  have : CompleteSpace L.range := closed.completeSpace_coe
  have strict : IsStrictMap L := L.rangeRestrict.isQuotientMap (fun y => by
    obtain ⟨x, hx⟩ := y.property
    exact ⟨x, Subtype.ext hx⟩)
  have fred : L.IsFredholm :=
    ⟨strict, closed, inferInstance, inferInstance,
      Submodule.ClosedComplemented.of_finiteDimensional L.ker⟩
  have hker := kerE.finrank_eq.trans hn
  have hcoker := cokerE.finrank_eq.trans hm
  exact ⟨fred, ran, bij, hker, hcoker, by rw [hker, hcoker, hi]⟩

theorem OMA.solution : type_of% @OMA.S_mo_324836.main := by
  intro E F T Y _ _ _ _ _ _ _ _ _ _ _ b c d tr B meanU meanF meanT meanY
    ontoF ontoY compatD compatB dirichlet poisson
  let N := meanU.prod (meanT.comp tr)
  let A := meanF.prodMap meanY
  let P := d.prod (B.comp tr)
  -- Solve on the boundary first. The resulting trace, together with
  -- interior forcing and closed-component means, determines u uniquely.
  have solve : ∀ p k, A p = 0 → ∃! u, P u = p ∧ N u = k := by
    rintro ⟨f, y⟩ ⟨a, z⟩ h
    obtain ⟨t, ht, uniqueT⟩ := poisson y z (congrArg Prod.snd h)
    obtain ⟨u, hu, uniqueU⟩ := dirichlet f t a (congrArg Prod.fst h)
    refine ⟨u, ⟨Prod.ext hu.1 ?_, Prod.ext hu.2.2 ?_⟩, ?_⟩
    · exact (congrArg B hu.2.1).trans ht.1
    · exact (congrArg meanT hu.2.1).trans ht.2
    · intro v hv
      have htr := uniqueT (tr v) ⟨congrArg Prod.snd hv.1, congrArg Prod.snd hv.2⟩
      exact uniqueU v ⟨congrArg Prod.fst hv.1, htr, congrArg Prod.fst hv.2⟩
  have rankB : finrank ℝ (Fin b → ℝ) = b := by rw [finrank_pi, Fintype.card_fin]
  have rankCB : finrank ℝ ((Fin c → ℝ) × (Fin b → ℝ)) = c+b := by
    rw [finrank_prod, rankB, finrank_pi, Fintype.card_fin]
  constructor
  · have ontoA : Function.Surjective A := by
      rintro ⟨a, z⟩
      obtain ⟨f, hf⟩ := ontoF a
      obtain ⟨y, hy⟩ := ontoY z
      exact ⟨(f, y), Prod.ext hf hy⟩
    exact normalizedSolve P N A ontoA (fun u => Prod.ext (compatD u) (compatB (tr u)))
      solve rankCB rankCB (sub_self _)
  · -- Setting the interior forcing to zero removes exactly c obstructions.
    have : CompleteSpace d.ker := d.isClosed_ker.completeSpace_coe
    refine normalizedSolve ((B.comp tr).domRestrict d.ker) (N.domRestrict d.ker) meanY
      ontoY (fun u => compatB (tr u)) ?_ rankCB rankB (i := (c : ℤ)) (by simp)
    intro y k hy
    obtain ⟨u, hu, uniqueU⟩ := solve (0, y) k (Prod.ext (map_zero meanF) hy)
    refine ⟨⟨u, congrArg Prod.fst hu.1⟩, ⟨congrArg Prod.snd hu.1, hu.2⟩, ?_⟩
    intro v hv
    exact Subtype.ext (uniqueU v ⟨Prod.ext v.2 hv.1, hv.2⟩)
