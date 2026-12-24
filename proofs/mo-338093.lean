import OMAStatements.S_mo_338093

-- Source: https://mathoverflow.net/questions/338093
-- Credit: @PianothShaveck
-- Crux. Restrict a character to C(X) and use covariance. Only the fixed
-- points survive. The implementing unitary is then free on the circle.
-- Integrate all those scalar pairs at once into C(Fin n × Circle, ℂ).

noncomputable section
namespace ShiftCharacters
open OMA.S_mo_338093 OnePoint
open scoped OnePoint

variable {n : ℕ}

def tip (i : Fin n) : X n := (i,∞)

lemma fixed (x : X n) : shift n x = x ↔ ∃ i, tip i = x := by
  obtain ⟨i,x⟩ := x
  induction x using OnePoint.rec with
  | infty => exact iff_of_true rfl ⟨i,rfl⟩
  | coe k =>
    change (i, ((k+1 : ℤ) : OnePoint ℤ)) = (i,↑k) ↔ _
    simp [tip]

lemma single (i : Fin n) : MinSystem {tip i} := by
  refine ⟨⟨⟨_,rfl⟩,isClosed_singleton,?_⟩,?_⟩
  · intro x
    change shift n x = shift n (tip i) ↔ x = tip i
    exact (shift n).injective.eq_iff
  · intro T h sub
    obtain ⟨x,hx⟩ := h.1
    have e : x = tip i := sub hx
    exact Set.singleton_subset_iff.mpr (e ▸ hx)

lemma minimal : Nonempty ({S : Set (X n) // MinSystem S} ≃ Fin n) := by
  let f : Fin n → {S : Set (X n) // MinSystem S} := fun i => ⟨_,single i⟩
  suffices Function.Bijective f from ⟨(Equiv.ofBijective f this).symm⟩
  constructor
  · intro i j h
    have h' : ({tip i} : Set (X n)) = {tip j} := congrArg Subtype.val h
    exact congrArg Prod.fst (Set.singleton_injective h')
  · rintro ⟨S,hS⟩
    obtain ⟨⟨i,x⟩,hx⟩ := hS.1.1
    have hi : tip i ∈ S := by
      induction x using OnePoint.rec with
      | infty => exact hx
      | coe k =>
        have step (l : ℤ) : (i, ((l+1:ℤ) : OnePoint ℤ)) ∈ S ↔ (i,↑l) ∈ S :=
          hS.1.2.2 (i,↑l)
        have all (j : ℤ) : (i,(j : OnePoint ℤ)) ∈ S := by
          refine Int.inductionOn' j k hx (fun l _ ih => (step l).mpr ih) ?_
          intro l _ ih
          exact (step (l-1)).mp (by simpa using ih)
        exact OnePoint.denseRange_coe.induction_on (p := fun y => (i,y) ∈ S) (∞ : OnePoint ℤ)
          (hS.1.2.1.preimage (continuous_const.prodMk continuous_id)) all
    have sub := Set.singleton_subset_iff.mpr hi
    exact ⟨i,Subtype.ext (Set.Subset.antisymm sub (hS.2 _ (single i).1 sub))⟩

open WeakDual

lemma eval (χ : C(X n,ℂ) →⋆ₐ[ℂ] ℂ) : ∃ x, ∀ f, χ f = f x := by
  obtain ⟨x,hx⟩ := (CharacterSpace.homeoEval (X n) ℂ).surjective
    (CharacterSpace.equivAlgHom.symm χ.toAlgHom)
  exact ⟨x, fun f => congrArg (fun ψ => ψ f) hx.symm⟩

lemma sep (x y : X n) (h : ∀ f : C(X n, ℂ), f x = f y) : x = y := by
  apply (CharacterSpace.homeoEval (X n) ℂ).injective
  exact DFunLike.ext _ _ h

variable {A : Type} [CStarAlgebra A] {j : C(X n, ℂ) →⋆ₐ[ℂ] A} {u : A}

lemma fixedChar (h : Cov j u) (χ : A →⋆ₐ[ℂ] ℂ) :
    ∃ i, ∀ f, χ (j f) = f (tip i) := by
  obtain ⟨x,hx⟩ := eval (χ.comp j)
  change ∀ f, χ (j f) = f x at hx
  have he : shift n x = x := by
    apply sep
    intro f
    change (f.comp (shift n : C(X n, X n))) x = f x
    rw [← hx, ← hx, ← h.2, map_mul, map_mul, mul_comm (χ u), mul_assoc,
      ← map_mul, h.1.2, map_one, mul_one]
  obtain ⟨i,rfl⟩ := (fixed x).mp he
  exact ⟨i,hx⟩

abbrev Y (n : ℕ) := Fin n × Circle

def base (n : ℕ) : C(Y n, X n) :=
  ⟨fun y => tip y.1, continuous_fst.prodMk continuous_const⟩

def phase (n : ℕ) : C(Y n, ℂ) :=
  ⟨fun y => (y.2 : ℂ), continuous_subtype_val.comp continuous_snd⟩

lemma phaseUnit (z : Circle) : (z : ℂ) * star (z : ℂ) = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]

lemma family (n : ℕ) : Cov ((base n).compStarAlgHom' ℂ ℂ) (phase n) := by
  constructor
  · constructor
    · ext y
      change star (y.2 : ℂ) * (y.2 : ℂ) = 1
      rw [mul_comm, phaseUnit]
    · ext y
      exact phaseUnit y.2
  · intro f
    apply ContinuousMap.ext
    intro y
    change (y.2 : ℂ) * f (tip y.1) * star (y.2 : ℂ) = f (tip y.1)
    rw [mul_comm _ (f _), mul_assoc, phaseUnit, mul_one]

lemma classify (h : Crossed j u) : Nonempty (Y n ≃ₜ ↥(Chars A)) := by
  obtain ⟨F,⟨hF,hU⟩,_⟩ := h.2 _ _ _ (family n)
  let e (y : Y n) : A →⋆ₐ[ℂ] ℂ := (ContinuousMap.evalStarAlgHom ℂ ℂ y).comp F
  let r (y : Y n) : ↥(Chars A) := ⟨fun a => F a y, e y,rfl⟩
  have ea (y : Y n) (f : C(X n,ℂ)) : e y (j f) = f (tip y.1) := by
    change F (j f) y = _
    rw [hF]
    rfl
  have eu (y : Y n) : e y u = (y.2 : ℂ) := by
    change F u y = _
    rw [hU]
    rfl
  have bi : Function.Bijective r := by
    constructor
    · intro y z h
      have hh (a : A) : e y a = e z a := congrArg (fun t => t.val a) h
      have ht := sep (tip y.1) (tip z.1) (fun f => (ea y f).symm.trans
        ((hh (j f)).trans (ea z f)))
      exact Prod.ext (show y.1 = z.1 from congrArg (fun t : X n => t.1) ht) (Circle.ext ((eu y).symm.trans
        ((hh u).trans (eu z))))
    · rintro ⟨w,χ,rfl⟩
      obtain ⟨i,hi⟩ := fixedChar h.1 χ
      have hu : χ u ∈ unitary ℂ := by
        constructor
        · rw [← map_star, ← map_mul, h.1.1.1, map_one]
        · rw [← map_star, ← map_mul, h.1.1.2, map_one]
      let z : Circle := ⟨χ u, mem_sphere_zero_iff_norm.mpr (CStarRing.norm_of_mem_unitary hu)⟩
      let π := (ContinuousMap.evalStarAlgHom ℂ ℂ (tip i))
      have hc : Cov π (χ u) := by
        refine ⟨hu, ?_⟩
        intro f
        rw [mul_comm _ (π _), mul_assoc, hu.2, mul_one]
        rfl
      have he : e (i,z) = χ :=
        (h.2 ℂ π (χ u) hc).unique ⟨ea (i,z),eu (i,z)⟩ ⟨hi,rfl⟩
      exact ⟨(i,z),Subtype.ext (funext fun a => DFunLike.congr_fun he a)⟩
  have hr : Continuous r := (continuous_pi fun a => (F a).continuous).subtype_mk _
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective r bi) hr⟩

lemma count {W : Type} [TopologicalSpace W] (e : Y n ≃ₜ W) :
    Nonempty (ConnectedComponents W ≃ Fin n) := by
  let c (i : Fin n) := ConnectedComponents.mk (e (i,1))
  suffices Function.Bijective c from ⟨(Equiv.ofBijective c this).symm⟩
  constructor
  · intro i j h
    let U : Set W := (fun w => (e.symm w).1) ⁻¹' {j}
    have hc : IsClopen U :=
      (isClopen_discrete _).preimage (continuous_fst.comp e.symm.continuous)
    have hi := hc.connectedComponent_subset (show e (j,1) ∈ U by simp [U])
      (ConnectedComponents.coe_eq_coe'.mp h)
    simpa [U] using hi
  · intro w
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe w
    obtain ⟨⟨i,z⟩,rfl⟩ := e.surjective x
    refine ⟨i, ConnectedComponents.coe_eq_coe'.mpr ?_⟩
    have hc : Continuous (fun t : Circle => e (i,t)) :=
      e.continuous.comp (continuous_const.prodMk continuous_id)
    exact (isPreconnected_range hc).subset_connectedComponent ⟨z,rfl⟩ ⟨1,rfl⟩

end ShiftCharacters

theorem OMA.solution : type_of% @OMA.S_mo_338093.main := by
  intro n _
  refine ⟨ShiftCharacters.minimal, ?_⟩
  intro A _ j u h
  obtain ⟨e⟩ := ShiftCharacters.classify h
  exact ⟨⟨e⟩, ShiftCharacters.count e⟩
