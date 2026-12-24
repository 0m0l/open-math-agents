import OMAStatements.S_mo_179199

open OMA.S_mo_179199

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable (W : Submodule K V)

private theorem apex {x : V} (hx : x ∈ W) (v : V) : x ∈ flat W v :=
  ⟨0, by simpa using hx⟩

private theorem selfFlat (v : V) : v ∈ flat W v := ⟨1, by simp⟩

private theorem edge {v x y : V} (hx : x ∈ flat W v) (hy : y ∈ flat W v) (hne : x ≠ y) :
    (skeleton (rankOne W)).Adj x y := by
  classical
  refine ⟨hne, {x,y}, ⟨by simp, v, ?_⟩, by simp, by simp⟩
  intro z hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact hx
  · exact hy

private theorem universal {x : V} (hx : x ∈ W) {y : V} (hne : x ≠ y) :
    (skeleton (rankOne W)).Adj x y :=
  edge W (apex W hx y) (selfFlat W y) hne

private theorem connected : (skeleton (rankOne W)).Connected := by
  have reach (y : V) : (skeleton (rankOne W)).Reachable 0 y := by
    by_cases h : (0:V) = y
    · subst y
      exact SimpleGraph.Reachable.refl _
    · exact (universal W W.zero_mem h).reachable
  exact ⟨fun x y => (reach x).symm.trans (reach y)⟩

private theorem nested {x y z : V} (hx : x ∈ flat W y) (hy : y ∈ flat W z) :
    x ∈ flat W z := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  refine ⟨a*b, ?_⟩
  rw [mul_smul, show x - a • b • z = x - a • y + a • (y - b • z) by
    rw [smul_sub]; abel]
  exact W.add_mem ha (W.smul_mem a hb)

private theorem reverseFlat {x v : V} (hx : x ∉ W) (h : x ∈ flat W v) :
    v ∈ flat W x := by
  obtain ⟨a, ha⟩ := h
  have hn : a ≠ 0 := by
    intro hz
    apply hx
    simpa [hz] using ha
  refine ⟨a⁻¹, ?_⟩
  have hm := W.smul_mem a⁻¹ (W.neg_mem ha)
  simpa only [neg_sub, smul_sub, inv_smul_smul₀ hn] using hm

private theorem edgeFlat {x y : V} (hx : x ∉ W)
    (h : (skeleton (rankOne W)).Adj x y) : y ∈ flat W x := by
  obtain ⟨_, s, ⟨_, v, hv⟩, hs, ht⟩ := h
  exact nested W (hv y ht) (reverseFlat W hx (hv x hs))

private theorem finiteFlat (hk : Finite K) (hw : Finite W) (x : V) :
    (flat W x).Finite := by
  refine (Set.finite_range (fun p : K × W => (p.2 : V) + p.1 • x)).subset ?_
  rintro z ⟨a, ha⟩
  exact ⟨(a, ⟨z - a • x, ha⟩), sub_add_cancel _ _⟩

private theorem noRay (hk : Finite K) (hw : Finite W) : Rayless (rankOne W) := by
  rintro ⟨f, hi, hs⟩
  have fw : (W : Set V).Finite := Set.finite_coe_iff.mp hw
  obtain ⟨N,hN⟩ := (fw.preimage hi.injOn).bddAbove
  let g (n : ℕ) := f (N+1+n)
  have out (n : ℕ) : g n ∉ W := by
    intro h
    have ha : N + 1 + n ≤ N := hN (show N+1+n ∈ f ⁻¹' (W : Set V) from h)
    omega
  have stay (n : ℕ) : g n ∈ flat W (g 0) := by
    induction n with
    | zero => exact selfFlat W _
    | succ n ih => exact nested W (edgeFlat W (out n) (hs (N+1+n))) ih
  have hg : Function.Injective g := fun _ _ h => Nat.add_left_cancel (hi h)
  exact Set.infinite_range_of_injective hg
    ((finiteFlat W hk hw _).subset (Set.range_subset_iff.mpr stay))

private theorem rayFrom {v : V} {s : Set V} (hs : s.Infinite) (h : s ⊆ flat W v) :
    ¬ Rayless (rankOne W) := by
  intro hr
  let g := hs.natEmbedding s
  have hi : Function.Injective (fun i => (g i : V)) :=
    Subtype.val_injective.comp g.injective
  apply hr
  refine ⟨fun i => (g i : V), hi, fun n => ?_⟩
  exact edge W (h (g n).property) (h (g (n+1)).property) (hi.ne (Nat.ne_of_lt (Nat.lt_succ_self n)))

private theorem lineInfinite [Infinite K] {x : V} (hx : x ≠ 0) :
    (flat W x).Infinite := by
  have hi : Function.Injective (fun a : K => a • x) := smul_left_injective K hx
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨a, rfl⟩
  exact ⟨a, by simp⟩

private theorem classify [Nontrivial V] : Rayless (rankOne W) ↔ Finite K ∧ Finite W := by
  refine ⟨fun hr => ⟨?_, ?_⟩, fun h => noRay W h.1 h.2⟩
  · by_contra! hk
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    exact rayFrom W (lineInfinite W hx) (Set.Subset.rfl) hr
  · by_contra! hw
    have hi : (W : Set V).Infinite := Set.infinite_coe_iff.mp hw
    exact rayFrom W hi (fun _ h => apex W h 0) hr

private theorem singular (x : V) :
    ((skeleton (rankOne W)).neighborSet x).Infinite ↔
      Infinite V ∧ (x ∈ W ∨ Infinite K ∨ Infinite W) := by
  constructor
  · intro hi
    refine ⟨Set.infinite_univ_iff.mp (hi.mono (Set.subset_univ _)), ?_⟩
    by_contra! h
    apply hi
    exact (finiteFlat W h.2.1 h.2.2 x).subset (fun _ hy => edgeFlat W h.1 hy)
  · rintro ⟨hV, hx⟩
    by_cases hw : x ∈ W
    · apply (Set.infinite_univ.sdiff (Set.finite_singleton x)).mono
      intro y hy
      exact universal W hw (Ne.symm hy.2)
    have h : (flat W x).Infinite := by
      rcases hx with ha | hk | hi
      · contradiction
      · exact lineInfinite W (fun e => hw (e.symm ▸ W.zero_mem))
      · have hin : (W : Set V).Infinite := Set.infinite_coe_iff.mp hi
        exact hin.mono (fun _ h => apex W h x)
    apply (h.sdiff (Set.finite_singleton x)).mono
    intro y hy
    exact edge W (selfFlat W x) hy.1 (Ne.symm hy.2)

private theorem notCompact {X : Type} (C : AbstractSimplicialComplex X) (hi : Infinite X) :
    ¬ IsCompact (realization C) := by
  classical
  intro hc
  let U (i : X) : Set (X → ℝ) := {f | 0 < f i}
  have ho (i : X) : IsOpen (U i) := isOpen_lt continuous_const (continuous_apply i)
  have cover : realization C ⊆ ⋃ i, U i := by
    rintro f ⟨s, _, hp, _, he⟩
    by_contra h
    have hz (i : X) : f i = 0 := le_antisymm
      (not_lt.mp (fun hl => h (Set.mem_iUnion.mpr ⟨i, hl⟩))) (hp i)
    simp [hz] at he
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover U ho cover
  obtain ⟨x, _, hx⟩ := Set.infinite_univ.exists_notMem_finset t
  let v : X → ℝ := fun i => if i = x then 1 else 0
  have hv : v ∈ realization C := by
    refine ⟨{x}, C.singleton_mem x, fun i => ?_, fun i hi => ?_, ?_⟩
    · unfold v
      split <;> norm_num
    · simp only [Finset.mem_singleton] at hi
      simp [v, hi]
    · simp [v]
  obtain ⟨i, hit, h⟩ := Set.mem_iUnion₂.mp (ht hv)
  have hne : i ≠ x := by rintro rfl; contradiction
  change 0 < v i at h
  simp [v, hne] at h

theorem OMA.solution : type_of% @OMA.S_mo_179199.main := by
  constructor
  · intro F X _ _ _ _ U
    exact ⟨connected U, classify U, singular U, notCompact _⟩
  · let X := ℕ → ZMod 2
    let U : Submodule (ZMod 2) X := ⊥
    have hi : Infinite X := by
      apply Infinite.of_injective (fun i : ℕ => fun j : ℕ => if j = i then (1 : ZMod 2) else 0)
      intro i j h
      by_contra hn
      have he := congrFun h i
      simp [hn] at he
    have hu : Finite U := by
      let _ : Subsingleton U := ⟨by
        intro x y
        apply Subtype.ext
        exact (Submodule.mem_bot (R := ZMod 2) (M := X)).mp x.property |>.trans
          ((Submodule.mem_bot (R := ZMod 2) (M := X)).mp y.property).symm⟩
      infer_instance
    refine ⟨X, rankOne U, hi, connected U, noRay U inferInstance hu,
      ⟨0, (singular U _).mpr ⟨hi, Or.inl U.zero_mem⟩⟩, notCompact _ hi⟩
