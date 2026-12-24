import OMAStatements.S_mo_394454
namespace OMA.P_mo_394454
open OMA.S_mo_394454

theorem key {I : Type} {a e : I → Int} (hT : TraitData I a e) :
    ∃ d : Int, ∀ i, a i = d * e i := by
  obtain ⟨m, h, edge, ⟨hm, he⟩, ⟨i0, hi0⟩, hconn, Scalar, z, Pic, H, K, zero, ell, pow, cl, res,
    zeroK, PicF, ofK, toF, hsec, hlift, hcomm, hell, hinj0, trivial, htriv, ⟨hres0, hresinj⟩,
    R, ord, val, hval, hunit⟩ := hT
  obtain ⟨v, hedge, hvz, hpow⟩ := hsec (h i0) hi0
  have hv0 : v i0 ≠ z := fun h' => Int.lt_irrefl _ ((hvz i0).1 h')
  have hall : ∀ j, v j = v i0 :=
    hconn i0 (fun j => v j = v i0) rfl (fun j k hjk hj => (hedge j k hjk).symm.trans hj)
  have hp := hpow (fun j => by rw [hall j]; exact hv0)
  obtain ⟨x, hx⟩ := hlift hp
  have h1 : res x = zeroK := hinj0 _ (by rw [hcomm, hx, hell])
  have h2 : x = trivial := hresinj _ _ (h1.trans hres0.symm)
  have h3 : ell = zero := by rw [← hx, h2, htriv]
  obtain ⟨u, hu⟩ := hunit h3
  exact ⟨ord u, fun i => (hu i).trans (hval u i)⟩

end OMA.P_mo_394454

/-- At the minimal h the edge-constant section is nowhere zero, so ell^m is trivial, ell lifts to H,
injectivity forces ell = 0, and the provided unit gives a i = ord u * e i. -/
theorem OMA.solution : type_of% @OMA.S_mo_394454.main := by
  intro B I coeff mult hT
  refine ⟨fun b => ?_, fun b => ?_⟩
  · exact Classical.choose (OMA.P_mo_394454.key (hT b))
  · exact Classical.choose_spec (OMA.P_mo_394454.key (hT b))
