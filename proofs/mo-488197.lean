import OMAStatements.S_mo_488197

open Filter Set Function Topology TopologicalSpace
open scoped Topology

namespace OMA.S_mo_488197

private abbrev Cantor := ℕ → Bool
private abbrev K (Y : Set Cantor) := ↥(closure Y)

private def coord {Y : Set Cantor} (m : ℕ) (y : K Y) : Bool := y.1 m

private def original (Y : Set Cantor) : Set (K Y) := {y | y.1 ∈ Y}

private lemma original_dense (Y : Set Cantor) : Dense (original Y) := by
  intro y
  rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
  have he : Subtype.val '' original Y = Y := by
    ext a
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hp
    · intro ha
      exact ⟨⟨a, subset_closure ha⟩, ha, rfl⟩
  rw [he]
  exact y.2

private lemma matching_finitely {Y : Set Cantor} {p : K Y → Bool}
    (hp : p ∈ closure (range (@coord Y))) (y : K Y) (u : ℕ → K Y) (j : ℕ) :
    ∃ m : ℕ, coord m y = p y ∧ ∀ i ≤ j, coord m (u i) = p (u i) := by
  let V : Set (K Y → Bool) :=
    {g | g y = p y} ∩ ⋂ i : Fin (j + 1), {g | g (u i) = p (u i)}
  have hV : IsOpen V := by
    apply IsOpen.inter
    · change IsOpen ((fun g : K Y → Bool => g y) ⁻¹' {p y})
      exact (isOpen_discrete ({p y} : Set Bool)).preimage
        (show Continuous (fun g : K Y → Bool => g y) from continuous_apply y)
    · apply isOpen_iInter_of_finite
      intro i
      change IsOpen ((fun g : K Y → Bool => g (u i)) ⁻¹' {p (u i)})
      exact (isOpen_discrete ({p (u i)} : Set Bool)).preimage
        (show Continuous (fun g : K Y → Bool => g (u i)) from continuous_apply (u i))
  obtain ⟨g, hg, hm, rfl⟩ := mem_closure_iff_nhds.mp hp V
    (hV.mem_nhds (by simp [V]))
  refine ⟨hm, hg.1, fun i hi => ?_⟩
  exact mem_iInter.mp hg.2 ⟨i, by omega⟩

private lemma realBit_injective : Injective realBit := by
  intro a b h
  cases a <;> cases b <;> first | rfl | norm_num [realBit] at h

private lemma seq_agreement {Y : Set Cantor} (hY : DLC Y) {p : K Y → Bool}
    (hp : p ∈ closure (range (@coord Y))) (y : K Y) :
    y ∉ closure {u : K Y | u ∈ original Y ∧ p u ≠ p y} := by
  classical
  intro h
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp h
  let v (i : ℕ) : Y := ⟨(u i).1, (hu i).1⟩
  have hn (i : ℕ) : p (u i) = !(p y) := by
    have hi := (hu i).2
    cases h₁ : p y <;> cases h₂ : p (u i) <;> simp_all
  choose x hxy hxu using matching_finitely hp y u
  have hf : Continuous realBit := continuous_of_discreteTopology
  have ha (m : ℕ) :
      Tendsto (fun n => realBit ((v n).1 (x m))) atTop (𝓝 (realBit (p y))) := by
    have hc : Continuous (fun z : K Y => realBit (coord (x m) z)) :=
      hf.comp ((continuous_apply (x m)).comp continuous_subtype_val)
    have ht' : Tendsto ((fun z : K Y => realBit (coord (x m) z)) ∘ u)
        atTop (𝓝 (realBit (coord (x m) y))) := hc.continuousAt.tendsto.comp ht
    rw [hxy m] at ht'
    exact ht'
  have hb (n : ℕ) :
      Tendsto (fun m => realBit ((v n).1 (x m))) atTop (𝓝 (realBit (!(p y)))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n] with m hm
    have he := (hxu m n hm).trans (hn n)
    exact (congrArg realBit he).symm
  have hab := hY x v (fun _ => realBit (p y)) (fun _ => realBit (!(p y))) _ _
    ha hb tendsto_const_nhds tendsto_const_nhds
  have he := realBit_injective hab
  cases hg : p y <;> simp [hg] at he

private lemma closure_coord_continuous {Y : Set Cantor} (hY : DLC Y) {p : K Y → Bool}
    (hp : p ∈ closure (range (@coord Y))) : Continuous p := by
  have hloc (y : K Y) :
      ∃ U : Set (K Y), IsOpen U ∧ y ∈ U ∧ ∀ z ∈ U, z ∈ original Y → p z = p y := by
    refine ⟨(closure {u : K Y | u ∈ original Y ∧ p u ≠ p y})ᶜ,
      isClosed_closure.isOpen_compl, seq_agreement hY hp y, ?_⟩
    intro z hz hz'
    by_contra hn
    exact hz (subset_closure ⟨hz', hn⟩)
  apply IsLocallyConstant.continuous
  apply (IsLocallyConstant.iff_exists_open p).2
  intro y
  obtain ⟨U, ho, hy, he⟩ := hloc y
  refine ⟨U, ho, hy, fun z hz => ?_⟩
  obtain ⟨V, hVo, hVz, hVe⟩ := hloc z
  obtain ⟨s, hs, hsY⟩ := (original_dense Y).inter_open_nonempty (U ∩ V)
    (ho.inter hVo) ⟨z, hz, hVz⟩
  exact (hVe s hs.2 hsY).symm.trans (he s hs.1 hsY)

private lemma countable_continuous_bool (X : Type) [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [TotallyDisconnectedSpace X] [SecondCountableTopology X] :
    Countable C(X, Bool) := by
  let q (f : C(X, Bool)) : Clopens X :=
    ⟨f ⁻¹' ({true} : Set Bool), (IsLocallyConstant.iff_continuous f).2 f.continuous |>.isClopen_fiber true⟩
  let : Countable (Clopens X) := Clopens.countable_iff_secondCountable.2 inferInstance
  apply Injective.countable (f := q)
  intro f g h
  ext z
  have he : f z = true ↔ g z = true := by
    have hs := congrArg (fun U : Clopens X => z ∈ U.carrier) h
    exact Iff.of_eq hs
  cases hf : f z <;> cases hg : g z <;> simp_all

private lemma countable_dlc (Y : Set Cantor) (hY : DLC Y) : Y.Countable := by
  classical
  let : CompactSpace (K Y) := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  let T := ↥(closure (range (@coord Y)))
  let : CompactSpace T := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  let e (t : T) : C(K Y, Bool) := ⟨t.1, closure_coord_continuous hY t.2⟩
  let : Countable C(K Y, Bool) := countable_continuous_bool (K Y)
  let : Countable T := Injective.countable (f := e) (fun a b hab =>
    Subtype.ext (congrArg ContinuousMap.toFun hab))
  let I := {p : T × T // p.1 ≠ p.2}
  have hsep (i : I) : ∃ x : K Y, i.1.1.1 x ≠ i.1.2.1 x :=
    Function.ne_iff.mp (fun h => i.2 (Subtype.ext h))
  let pick (i : I) := (hsep i).choose
  let e' (t : T) (i : I) : Bool := t.1 (pick i)
  have he' : Continuous e' := continuous_pi (fun i =>
    (continuous_apply (pick i)).comp continuous_subtype_val)
  have hei : Injective e' := by
    intro t u htu
    by_contra hne
    let i : I := ⟨(t, u), hne⟩
    exact (hsep i).choose_spec (congrFun htu i)
  let : SecondCountableTopology T := (he'.isClosedEmbedding hei).isEmbedding.secondCountableTopology
  let : Countable C(T, Bool) := countable_continuous_bool T
  let e'' (y : K Y) : C(T, Bool) :=
    ⟨fun t => t.1 y, (continuous_apply y).comp continuous_subtype_val⟩
  have hcount : Countable (K Y) := Injective.countable (f := e'') (by
    intro y w he
    apply Subtype.ext
    funext m
    let t : T := ⟨coord m, subset_closure (mem_range_self m)⟩
    exact congrArg (fun f : C(T, Bool) => f t) he)
  exact (show (closure Y).Countable from hcount).mono subset_closure

private lemma not_countable_perfect {Y : Set Cantor} (hY : Y.Nonempty) (hP : Perfect Y) :
    ¬ Y.Countable := by
  intro hcount
  let : Countable Y := hcount
  let : CompactSpace Y := isCompact_iff_compactSpace.mp hP.closed.isCompact
  have hne : (univ : Set Y).Nonempty := by obtain ⟨x, hx⟩ := hY; exact ⟨⟨x, hx⟩, mem_univ _⟩
  have hd (x : Y) : Dense ({x}ᶜ : Set Y) := by
    rw [dense_compl_singleton_iff_not_open]
    intro h
    obtain ⟨U, hU, hpre⟩ := isOpen_induced_iff.mp h
    have hxu : x.1 ∈ U := by
      change x ∈ Subtype.val ⁻¹' U
      rw [hpre]
      exact mem_singleton x
    obtain ⟨y, ⟨hy, hyY⟩, hne⟩ := preperfect_iff_nhds.mp hP.acc x.1 x.2 U (hU.mem_nhds hxu)
    have hsub : (⟨y, hyY⟩ : Y) ∈ ({x} : Set Y) := by
      rw [← hpre]
      exact hy
    exact hne (congrArg Subtype.val (mem_singleton_iff.mp hsub))
  have hd' : Dense (⋂ x : Y, ({x}ᶜ : Set Y)) :=
    dense_iInter_of_isOpen (fun _ => isOpen_compl_singleton) hd
  obtain ⟨x, _, hx⟩ := hd'.inter_open_nonempty univ isOpen_univ hne
  exact (mem_iInter.mp hx x) (mem_singleton x)

end OMA.S_mo_488197

open OMA.S_mo_488197 in
theorem OMA.solution : type_of% @OMA.S_mo_488197.main := by
  refine ⟨countable_dlc, ?_⟩
  rintro ⟨Y, hY, hP, hd⟩
  exact not_countable_perfect hY hP (countable_dlc Y hd)
