import OMAStatements.S_mo_365435
import Mathlib

-- Problem: mo-365435
-- Upstream: https://mathoverflow.net/questions/365435
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_365435

theorem OMA.solution : type_of% @OMA.S_mo_365435.main := by
  intro A B _ _ _ _ m hm h
  let S := pinchSubring A B m
  let I := pinchIdeal A B m
  let J := m.map (algebraMap A B)
  let f := pinchAlgebraMap A B m
  have inc : m ≤ I.comap f := fun _ ha => Ideal.mem_map_of_mem (algebraMap A B) ha
  have hc : I.comap f = m := by
    refine (hm.eq_of_le ((Ideal.ne_top_iff_one _).mpr ?_) inc).symm
    rw [Ideal.mem_comap, map_one]
    exact (Ideal.ne_top_iff_one J).mp h
  let g := Ideal.Quotient.lift m ((Ideal.Quotient.mk I).comp f)
    (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (inc ha))
  have bij : Function.Bijective g := by
    constructor
    · intro x y
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      change Ideal.Quotient.mk I (f a) = Ideal.Quotient.mk I (f b) → _
      rw [Ideal.Quotient.eq, Ideal.Quotient.eq, ← map_sub, ← Ideal.mem_comap, hc]
      exact id
    · intro x
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨a, ha⟩ := z.property
      change z - f a ∈ I at ha
      exact ⟨Ideal.Quotient.mk m a, (Ideal.Quotient.eq.mpr ha).symm⟩
  let e := RingEquiv.ofBijective g bij
  have hi : I.IsMaximal := by
    let := Ideal.Quotient.field m
    exact Ideal.Quotient.maximal_of_isField I
      (e.symm.toMulEquiv.isField (Field.toIsField _))
  refine ⟨⟨e⟩, hi, hc, ?_⟩
  intro P hp hP
  refine (hi.eq_of_le hp.ne_top ?_).symm
  intro z hz
  let liftJ (x : B) (hx : x ∈ J) : S := ⟨x, 0, by simpa using hx⟩
  have prod (x : B) (hx : x ∈ J) : ∀ (y : B) (hy : y ∈ J),
      liftJ (x * y) (J.mul_mem_left x hy) ∈ P := by
    change x ∈ Submodule.span B (algebraMap A B '' (m : Set A)) at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      intro y hy
      have haf : f a ∈ P := by
        change a ∈ P.comap (pinchAlgebraMap A B m)
        rwa [hP]
      exact P.mul_mem_right (liftJ y hy) haf
    | zero =>
      intro y hy
      convert P.zero_mem using 1
      exact Subtype.ext (zero_mul y)
    | add a b _ _ h₁ h₂ =>
      intro y hy
      convert P.add_mem (h₁ y hy) (h₂ y hy) using 1
      exact Subtype.ext (add_mul a b y)
    | smul a b _ ih =>
      intro y hy
      convert ih (a * y) (J.mul_mem_left a hy) using 1
      apply Subtype.ext
      change a * b * y = b * (a * y)
      ring
  exact or_self_iff.mp (hp.mem_or_mem (x := z) (y := z) (prod z.val hz z.val hz))
