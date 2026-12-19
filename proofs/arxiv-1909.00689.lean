import OMAStatements.S_arxiv_1909_00689

open Set
open OMA.S_arxiv_1909_00689

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1909_00689.main) := by
  rintro ⟨V, B, _, _, _, _, D, hD⟩
  rcases hD with ⟨X, _, _, p, _, _, hfinite, happrox, _, hrange, _, _, _, _, _, _, hcomm⟩
  have hzero (n : ℕ) (x : D.domain) (hx : x ∈ X n) : D.trace x = 0 := by
    let _ : Module.Finite ℂ (X n) := hfinite n
    let K : Submodule ℂ V := (X n ⊓ LinearMap.ker D.trace).map D.domain.subtype
    have hclosed : IsClosed (K : Set V) := K.closed_of_finiteDimensional
    have hpre : IsClosed ((p n) ⁻¹' (K : Set V)) :=
      hclosed.preimage (p n).continuous
    have hincl : ((↑) '' (LinearMap.ker D.trace : Set D.domain) : Set V) ⊆
        (p n) ⁻¹' (K : Set V) := by
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨v, hv, _, hvtrace⟩ := hcomm n u
      have hvrange : (p n) (u : V) ∈ LinearMap.range (p n).toLinearMap :=
        ⟨(u : V), rfl⟩
      rw [hrange n] at hvrange
      obtain ⟨w, hw, hwval⟩ := Submodule.mem_map.mp hvrange
      have hwv : w = v := Subtype.ext (hwval.trans hv.symm)
      subst w
      have hz : D.trace v = 0 := by
        rw [hvtrace, LinearMap.mem_ker.mp hu, map_zero]
      exact Submodule.mem_map.mpr ⟨v, ⟨hw, LinearMap.mem_ker.mpr hz⟩, hv⟩
    have hall := closure_minimal hincl hpre
    rw [D.denseZeroTrace.closure_eq] at hall
    have hxrange : (x : V) ∈ LinearMap.range (p n).toLinearMap := by
      rw [hrange n]
      exact Submodule.mem_map.mpr ⟨x, hx, rfl⟩
    obtain ⟨a, ha⟩ := hxrange
    change p n a = (x : V) at ha
    have hxK : (x : V) ∈ K := by
      have hm : p n a ∈ K := hall (mem_univ a)
      rwa [ha] at hm
    obtain ⟨v, hv, heq⟩ := Submodule.mem_map.mp hxK
    have hvx : v = x := Subtype.ext heq
    subst v
    exact LinearMap.mem_ker.mp hv.2
  apply D.nonzeroTrace
  ext u
  change D.trace u = 0
  by_contra hu
  have hpos : 0 < ‖D.trace u‖ := norm_pos_iff.mpr hu
  obtain ⟨n, v, hv, hlt⟩ := (happrox u ‖D.trace u‖ hpos).exists
  rw [hzero n v hv, sub_zero] at hlt
  nlinarith [sq_nonneg ‖((u : V) - (v : V))‖, sq_nonneg ‖D.curl u - D.curl v‖]
