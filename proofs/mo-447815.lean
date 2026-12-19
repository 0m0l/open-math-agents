import OMAStatements.S_mo_447815

open OMA.S_mo_447815
open Set TopologicalSpace ContinuousMap unitInterval
open scoped ContDiff

namespace OMA.P_mo_447815

noncomputable def affine (y : LineFrame) : LineEmbedding :=
  ⟨fun x => y.1 + y.2.val * x, by
    constructor
    · fun_prop
    · intro x
      have hd : HasDerivAt (fun x => y.1 + y.2.val * x) y.2.val x := by
        simpa using ((hasDerivAt_id' x).const_mul y.2.val).const_add y.1
      rw [hd.deriv]
      exact y.2.property⟩

lemma frame_affine (y : LineFrame) : frame (affine y) = y := by
  have hd : HasDerivAt (fun x => y.1 + y.2.val * x) y.2.val 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul y.2.val).const_add y.1
  apply Prod.ext
  · simp [frame, affine]
  · apply Subtype.ext
    exact hd.deriv

lemma cubic_deriv (x : ℝ) :
    deriv (fun x : ℝ => x + x ^ 3) x = 1 + 3 * x ^ 2 := by
  simpa using ((hasDerivAt_id' x).add ((hasDerivAt_id' x).pow 3)).deriv

noncomputable def cubic : LineEmbedding :=
  ⟨fun x => x + x ^ 3, by
    constructor
    · fun_prop
    · intro x
      rw [cubic_deriv]
      nlinarith [sq_nonneg x]⟩

lemma affine_ne_cubic (y : LineFrame) : affine y ≠ cubic := by
  intro h
  have eq (x : ℝ) : y.1 + y.2.val * x = x + x ^ 3 :=
    congrArg (fun f : LineEmbedding => f.val x) h
  have h0 := eq 0
  have h1 := eq 1
  have h2 := eq 2
  norm_num at h0 h1 h2
  linarith

noncomputable abbrev topo (U : Set LineEmbedding) : TopologicalSpace LineEmbedding :=
  frameTopology ⊓ generateFrom {U}

lemma extra_open (U : Set LineEmbedding) : @IsOpen _ (topo U) U :=
  (TopologicalSpace.le_def.mp (inf_le_right : topo U ≤ generateFrom {U})) U
    (isOpen_generateFrom_of_mem (mem_singleton U))

lemma reasonable_extra (U : Set LineEmbedding)
    (hU : (∀ y, affine y ∈ U) ∨ (∀ y, affine y ∉ U)) :
    Reasonable (topo U) := by
  classical
  letI : TopologicalSpace LineEmbedding := topo U
  have cf : Continuous frame := continuous_iff_le_induced.mpr inf_le_left
  have openU : IsOpen U := extra_open U
  have ca : Continuous affine := by
    apply (continuous_inf_rng (t₂ := frameTopology) (t₃ := generateFrom {U})).mpr
    constructor
    · apply (continuous_induced_rng (g := _) (f := frame)).mpr
      have eq : frame ∘ affine = id := funext frame_affine
      rw [eq]
      exact continuous_id
    · apply continuous_generateFrom_iff.mpr
      intro V hV
      have hv : V = U := mem_singleton_iff.mp hV
      subst V
      rcases hU with h | h
      · convert isOpen_univ using 1
        ext y
        simp [h y]
      · convert isOpen_empty using 1
        ext y
        simp [h y]
  let F : C(LineEmbedding, LineFrame) := ⟨frame, cf⟩
  let A : C(LineFrame, LineEmbedding) := ⟨affine, ca⟩
  have rightEq : F.comp A = ContinuousMap.id LineFrame := by
    apply DFunLike.ext
    intro y
    exact frame_affine y
  have ne01 : (0 : I) ≠ 1 := by
    intro h
    have := congrArg Subtype.val h
    norm_num at this
  refine ⟨⟨F, A, ?_, rightEq ▸ Homotopic.refl (ContinuousMap.id LineFrame)⟩, fun _ => rfl⟩
  rcases hU with h | h
  · let H : I × LineEmbedding → LineEmbedding :=
      fun p => if p.1 = 1 then p.2 else affine (frame p.2)
    refine ⟨⟨⟨H, ?_⟩, ?_, ?_⟩⟩
    · apply (continuous_inf_rng (t₂ := frameTopology) (t₃ := generateFrom {U})).mpr
      constructor
      · apply (continuous_induced_rng (g := _) (f := frame)).mpr
        convert cf.comp continuous_snd using 1
        funext p
        by_cases hp : p.1 = 1 <;> simp [H, hp, Function.comp_def, frame_affine]
      · apply continuous_generateFrom_iff.mpr
        intro V hV
        have hv : V = U := mem_singleton_iff.mp hV
        subst V
        have ho : IsOpen (({1} : Set I)ᶜ) := isClosed_singleton.isOpen_compl
        convert (ho.preimage continuous_fst).union (openU.preimage continuous_snd) using 1
        ext p
        by_cases hp : p.1 = 1 <;> simp [H, hp, h]
    · intro x
      simp [H, ne01, F, A]
    · intro x
      simp [H]
  · let H : I × LineEmbedding → LineEmbedding :=
      fun p => if p.1 = 0 then affine (frame p.2) else p.2
    refine ⟨⟨⟨H, ?_⟩, ?_, ?_⟩⟩
    · apply (continuous_inf_rng (t₂ := frameTopology) (t₃ := generateFrom {U})).mpr
      constructor
      · apply (continuous_induced_rng (g := _) (f := frame)).mpr
        convert cf.comp continuous_snd using 1
        funext p
        by_cases hp : p.1 = 0 <;> simp [H, hp, Function.comp_def, frame_affine]
      · apply continuous_generateFrom_iff.mpr
        intro V hV
        have hv : V = U := mem_singleton_iff.mp hV
        subst V
        have ho : IsOpen (({0} : Set I)ᶜ) := isClosed_singleton.isOpen_compl
        convert (ho.preimage continuous_fst).inter (openU.preimage continuous_snd) using 1
        ext p
        by_cases hp : p.1 = 0 <;> simp [H, hp, h]
    · intro x
      simp [H, F, A]
    · intro x
      simp [H, Ne.symm ne01]

end OMA.P_mo_447815

open OMA.P_mo_447815

theorem OMA.solution : type_of% @OMA.S_mo_447815.main := by
  classical
  change ReasonableExtrema
  refine ⟨?_, ?_, ?_⟩
  · have ht : topo ∅ = frameTopology := by
      apply inf_eq_left.mpr
      apply le_generateFrom
      intro V hV
      have hv : V = ∅ := mem_singleton_iff.mp hV
      subst V
      exact @isOpen_empty _ frameTopology
    rw [← ht]
    exact reasonable_extra ∅ (Or.inr fun _ h => h)
  · intro T ⟨e, he⟩
    apply continuous_iff_le_induced.mp
    letI : TopologicalSpace LineEmbedding := T
    exact (funext he) ▸ e.continuous
  · rintro ⟨T, ⟨e, he⟩, hT⟩
    letI : TopologicalSpace LineEmbedding := T
    let U : Set LineEmbedding := {cubic}
    have hU : Reasonable (topo U) := reasonable_extra U (Or.inr fun y => affine_ne_cubic y)
    have hcU : Reasonable (topo Uᶜ) := reasonable_extra Uᶜ (Or.inl fun y => affine_ne_cubic y)
    have ho : IsOpen U := TopologicalSpace.le_def.mp (hT _ hU) U (extra_open U)
    have hc : IsClosed U := isOpen_compl_iff.mp
      (TopologicalSpace.le_def.mp (hT _ hcU) Uᶜ (extra_open Uᶜ))
    obtain ⟨H⟩ := e.left_inv
    have hp (x : LineEmbedding) : e.invFun (e x) ∈ U ↔ x ∈ U := by
      let p : I → LineEmbedding := fun t => H (t, x)
      have cp : Continuous p := (map_continuous H).comp (continuous_id.prodMk continuous_const)
      have eq : ∀ t : I, t ∈ p ⁻¹' U → p ⁻¹' U = univ :=
        fun t ht => IsClopen.eq_univ ⟨hc.preimage cp, ho.preimage cp⟩ ⟨t, ht⟩
      have z : p 0 = e.invFun (e x) := H.apply_zero x
      have o : p 1 = x := H.apply_one x
      rw [← z, ← o]
      constructor
      · intro hz
        have h := eq 0 hz
        change (1 : I) ∈ p ⁻¹' U
        rw [h]
        exact mem_univ _
      · intro hz
        have h := eq 1 hz
        change (0 : I) ∈ p ⁻¹' U
        rw [h]
        exact mem_univ _
    have hsame : e (affine (frame cubic)) = e cubic := by
      rw [he, he, frame_affine]
    have hm : e.invFun (e cubic) ∈ U := (hp cubic).mpr (mem_singleton cubic)
    rw [← hsame] at hm
    exact affine_ne_cubic _ ((hp _).mp hm)
