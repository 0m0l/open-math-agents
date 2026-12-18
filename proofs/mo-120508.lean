import OMAStatements.S_mo_120508

open Function Set Filter TopologicalSpace
open scoped Topology

namespace OMA.S_mo_120508

private def orbit {X : Type*} [TopologicalSpace X] (T : X → X) (x : X) :=
  closure (range fun n : ℕ ↦ (T^[n]) x)

private theorem orbit_mem {X : Type*} [TopologicalSpace X] (T : X → X) (x : X) (n : ℕ) :
    (T^[n]) x ∈ orbit T x := subset_closure ⟨n, rfl⟩

private theorem map_closure_range {X Y ι : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] (g : ι → X) (f : X → Y) (hf : Continuous f) :
    f '' closure (range g) = closure (range (f ∘ g)) := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have hsub : range g ⊆ f ⁻¹' closure (range (f ∘ g)) := by
      rintro _ ⟨i, rfl⟩
      exact subset_closure (mem_range_self i)
    exact (closure_minimal hsub (isClosed_closure.preimage hf)) hx
  · apply closure_minimal _ (isClosed_closure.isCompact.image hf).isClosed
    rintro _ ⟨i, rfl⟩
    exact ⟨g i, subset_closure ⟨i, rfl⟩, rfl⟩

private theorem rec_iff {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {T : X → X} (hT : Continuous T) (y : X) :
    UniformRec T y ↔ ∀ v ∈ orbit T y, y ∈ orbit T v := by
  constructor
  · intro hy v hv
    by_contra h
    obtain ⟨W, hWy, hW, hWV⟩ :=
      exists_mem_nhds_isClosed_subset (isClosed_closure.isOpen_compl.mem_nhds h)
    obtain ⟨L, hL⟩ := hy (interior W) isOpen_interior (mem_interior_iff_mem_nhds.mpr hWy)
    let F := ⋃ k ∈ Finset.range (L + 1), (T^[k]) ⁻¹' W
    have hF : IsClosed F :=
      (Finset.range (L + 1)).finite_toSet.isClosed_biUnion fun k _ ↦ hW.preimage (hT.iterate k)
    have hsub : orbit T y ⊆ F := by
      apply closure_minimal _ hF
      rintro _ ⟨m, rfl⟩
      obtain ⟨k, hk, hmk⟩ := hL m
      refine mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), ?_⟩
      change (T^[k]) ((T^[m]) y) ∈ W
      rw [← iterate_add_apply, Nat.add_comm]
      exact interior_subset hmk
    obtain ⟨k, _, hk⟩ := mem_iUnion₂.mp (hsub hv)
    exact hWV hk (orbit_mem T v k)
  · intro hy U hU hyU
    have hcov : orbit T y ⊆ ⋃ k : ℕ, (T^[k]) ⁻¹' U := by
      intro v hv
      obtain ⟨_, hzU, k, rfl⟩ := mem_closure_iff.1 (hy v hv) U hU hyU
      exact mem_iUnion.mpr ⟨k, hzU⟩
    obtain ⟨s, hs⟩ := isClosed_closure.isCompact.elim_finite_subcover
      (fun k : ℕ ↦ (T^[k]) ⁻¹' U) (fun k ↦ hU.preimage (hT.iterate k)) hcov
    refine ⟨s.sup id, fun m ↦ ?_⟩
    obtain ⟨k, hk, hmk⟩ := mem_iUnion₂.mp (hs (orbit_mem T y m))
    refine ⟨k, Finset.le_sup (f := id) hk, ?_⟩
    rwa [Nat.add_comm, iterate_add_apply]

/-- Compactness gives a minimal nonempty closed member of any family stable
under nonempty chain intersections. -/
private theorem minimal_closed {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (P : Set X → Prop)
    (hP : ∀ c : Set (Set X), (∀ K ∈ c, P K) → P (⋂₀ c))
    (A : Set X) (hA : IsClosed A) (hne : A.Nonempty) (hPA : P A) :
    ∃ I : Set X, I ⊆ A ∧ I.Nonempty ∧ IsClosed I ∧ P I ∧
      ∀ K : Set X, K ⊆ I → K.Nonempty → IsClosed K → P K → K = I := by
  let F := {K : Set X | K.Nonempty ∧ IsClosed K ∧ P K}
  have hchain' : ∀ c ⊆ F, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ I ∈ F, ∀ K ∈ c, I ⊆ K := by
    intro c hc hchain hcn
    obtain ⟨K, hK⟩ := hcn
    let _ : Nonempty c := ⟨⟨K, hK⟩⟩
    have hdir : DirectedOn (· ⊇ ·) c := by
      intro a ha b hb
      rcases eq_or_ne a b with rfl | hab
      · exact ⟨a, ha, Subset.rfl, Subset.rfl⟩
      · rcases hchain ha hb hab with h | h
        · exact ⟨a, ha, Subset.rfl, h⟩
        · exact ⟨b, hb, h, Subset.rfl⟩
    refine ⟨⋂₀ c, ⟨?_, isClosed_sInter (fun K hK ↦ (hc hK).2.1),
      hP c (fun K hK ↦ (hc hK).2.2)⟩, fun K hK ↦ sInter_subset_of_mem hK⟩
    exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed hdir
      (fun K hK ↦ (hc hK).1) (fun K hK ↦ (hc hK).2.1.isCompact) (fun K hK ↦ (hc hK).2.1)
  obtain ⟨I, hIA, hI⟩ := zorn_superset_nonempty F hchain' A ⟨hne, hA, hPA⟩
  obtain ⟨hIn, hIc, hIp⟩ := hI.prop
  exact ⟨I, hIA, hIn, hIc, hIp, fun K hKI hn hcl hp ↦ hI.eq_of_le ⟨hn, hcl, hp⟩ hKI⟩

private def iterates {X : Type*} [TopologicalSpace X] (T : X → X) : Set (X → X) :=
  closure (range fun n : ℕ ↦ T^[n])

private theorem eval_cont {X : Type*} [TopologicalSpace X] (x : X) :
    Continuous (fun p : X → X ↦ p x) := continuous_apply x

private theorem right_comp_cont {X : Type*} [TopologicalSpace X] (q : X → X) :
    Continuous (fun p : X → X ↦ p ∘ q) :=
  continuous_pi fun x ↦ eval_cont (q x)

private theorem iterates_comp {X : Type*} [TopologicalSpace X] {T : X → X}
    (hT : Continuous T) {p q : X → X} (hp : p ∈ iterates T) (hq : q ∈ iterates T) :
    p ∘ q ∈ iterates T := by
  apply (closure_minimal ?_ (isClosed_closure.preimage (right_comp_cont q))) hp
  rintro _ ⟨n, rfl⟩
  have hcont : Continuous (fun r : X → X ↦ T^[n] ∘ r) :=
    continuous_pi fun x ↦ (hT.iterate n).comp (eval_cont x)
  apply (closure_minimal ?_ (isClosed_closure.preimage hcont)) hq
  rintro _ ⟨m, rfl⟩
  exact subset_closure ⟨n + m, iterate_add T n m⟩

/-- A compact closed family of transformations closed under composition
contains an idempotent. Only continuity of right composition is needed. -/
private theorem compact_idempotent {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (A : Set (X → X)) (hA : IsClosed A) (hn : A.Nonempty)
    (hmul : ∀ p ∈ A, ∀ q ∈ A, p ∘ q ∈ A) :
    ∃ p ∈ A, p ∘ p = p := by
  let P := fun K : Set (X → X) ↦ ∀ p ∈ K, ∀ q ∈ K, p ∘ q ∈ K
  have hint : ∀ c : Set (Set (X → X)), (∀ K ∈ c, P K) → P (⋂₀ c) := by
    intro c hc p hp q hq
    exact mem_sInter.mpr fun K hK ↦ hc K hK p (mem_sInter.mp hp K hK) q (mem_sInter.mp hq K hK)
  obtain ⟨I, hIA, ⟨p, hp⟩, hIc, hI, hmin⟩ := minimal_closed P hint A hA hn hmul
  have hIp : (fun q : X → X ↦ q ∘ p) '' I = I := by
    apply hmin
    · rintro _ ⟨q, hq, rfl⟩
      exact hI q hq p hp
    · exact ⟨p ∘ p, p, hp, rfl⟩
    · exact (hIc.isCompact.image (right_comp_cont p)).isClosed
    · rintro _ ⟨q, hq, rfl⟩ _ ⟨r, hr, rfl⟩
      exact ⟨(q ∘ p) ∘ r, hI _ (hI _ hq _ hp) _ hr, rfl⟩
  obtain ⟨r, hr, hrp⟩ := (show p ∈ (fun q : X → X ↦ q ∘ p) '' I by rwa [hIp])
  let K := I ∩ {q : X → X | q ∘ p = p}
  have hKI : K = I := by
    apply hmin
    · exact inter_subset_left
    · exact ⟨r, hr, hrp⟩
    · exact hIc.inter (isClosed_eq (right_comp_cont p) continuous_const)
    · intro q hq s hs
      refine ⟨hI q hq.1 s hs.1, ?_⟩
      change (q ∘ s) ∘ p = p
      rw [comp_assoc, show s ∘ p = p from hs.2]
      exact hq.2
  have hpK : p ∈ K := by rwa [hKI]
  exact ⟨p, hIA hp, hpK.2⟩

private theorem iterate_invariant {X : Type*} [TopologicalSpace X] {T : X → X}
    (hT : Continuous T) {x v : X} (hv : v ∈ orbit T x) (k : ℕ) :
    (T^[k]) v ∈ orbit T x := by
  apply (closure_minimal ?_ (isClosed_closure.preimage (hT.iterate k))) hv
  rintro _ ⟨n, rfl⟩
  exact subset_closure ⟨k + n, iterate_add_apply T k n x⟩

private theorem proximal_mem_orbit {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {T : X → X} (hT : Continuous T) {x y : X}
    (hp : Proximal T x y) (hy : UniformRec T y) : y ∈ orbit T x := by
  obtain ⟨w, hw⟩ := hp
  let g := fun n : ℕ ↦ ((T^[n]) x, (T^[n]) y)
  have hx : w ∈ orbit T x := by
    apply (closure_minimal ?_ (isClosed_closure.preimage continuous_fst)) hw
    rintro _ ⟨n, rfl⟩
    exact orbit_mem T x n
  have hyw : w ∈ orbit T y := by
    apply (closure_minimal ?_ (isClosed_closure.preimage continuous_snd)) hw
    rintro _ ⟨n, rfl⟩
    exact orbit_mem T y n
  apply (closure_minimal ?_ isClosed_closure) ((rec_iff hT y).mp hy w hyw)
  rintro _ ⟨n, rfl⟩
  exact iterate_invariant hT hx n

/-- A uniformly recurrent proximal point lifts through a product extension.
The only transformations used are pointwise limits of iterates. -/
private theorem lift {X Z : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    {T : X → X} {V : Z → Z} (hT : Continuous T) (hV : Continuous V)
    {x y : X} (hy : UniformRec T y) (hxy : Proximal T x y) (ξ : Z) :
    let R := fun a : X × Z ↦ (T a.1, V a.2)
    ∃ η : Z, UniformRec R (y, η) ∧ Proximal R (x, ξ) (y, η) := by
  intro R
  let a : X × Z := (x, ξ)
  let b : X × Z := (y, ξ)
  let E := iterates R
  have hR : Continuous R := (hT.comp continuous_fst).prodMk (hV.comp continuous_snd)
  have hfst (n : ℕ) (c : X × Z) : ((R^[n]) c).1 = (T^[n]) c.1 := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [iterate_succ_apply', R, ih]
  have hcomm (p : X × Z → X × Z) (hp : p ∈ E) (c d : X × Z) (hcd : c.1 = d.1) :
      (p c).1 = (p d).1 := by
    apply (closure_minimal ?_ (isClosed_eq (continuous_fst.comp (eval_cont c))
      (continuous_fst.comp (eval_cont d)))) hp
    rintro _ ⟨n, rfl⟩
    exact (hfst n c).trans ((congrArg (T^[n]) hcd).trans (hfst n d).symm)
  -- Proximality gives a transformation that identifies the two base points.
  let A := E ∩ {p | (p a).1 = (p b).1}
  have hAc : IsClosed A := isClosed_closure.inter
    (isClosed_eq (continuous_fst.comp (eval_cont a)) (continuous_fst.comp (eval_cont b)))
  have hAn : A.Nonempty := by
    obtain ⟨w, hw⟩ := hxy
    let f := fun p : X × Z → X × Z ↦ ((p a).1, (p b).1)
    have hf : Continuous f := (continuous_fst.comp (eval_cont a)).prodMk
      (continuous_fst.comp (eval_cont b))
    have heq : f '' E = closure (range fun n : ℕ ↦ ((T^[n]) x, (T^[n]) y)) := by
      simpa only [E, iterates, comp_def, f, hfst, a, b] using
        map_closure_range (fun n : ℕ ↦ R^[n]) f hf
    obtain ⟨p, hp, hpe⟩ := (show (w, w) ∈ f '' E by rwa [heq])
    exact ⟨p, hp, (congrArg Prod.fst hpe).trans (congrArg Prod.snd hpe).symm⟩
  let P := fun K : Set (X × Z → X × Z) ↦ ∀ p ∈ K, ∀ q ∈ E, q ∘ p ∈ K
  have hPA : P A := by
    intro p hp q hq
    exact ⟨iterates_comp hR hq hp.1, hcomm q hq (p a) (p b) hp.2⟩
  have hint : ∀ c : Set (Set (X × Z → X × Z)), (∀ K ∈ c, P K) → P (⋂₀ c) := by
    intro c hc p hp q hq
    exact mem_sInter.mpr fun K hK ↦ hc K hK p (mem_sInter.mp hp K hK) q hq
  obtain ⟨I, hIA, hIn, hIc, hI, hmin⟩ := minimal_closed P hint A hAc hAn hPA
  have hIE : I ⊆ E := fun _ hp ↦ (hIA hp).1
  let f := fun p : X × Z → X × Z ↦ (p b).1
  have hf : Continuous f := continuous_fst.comp (eval_cont b)
  -- The recurrent base orbit returns to y inside the compact projection of I.
  have hfix : ∃ p ∈ I, f p = y := by
    obtain ⟨p, hp⟩ := hIn
    have hv : f p ∈ orbit T y := by
      apply (closure_minimal ?_ (isClosed_closure.preimage hf)) (hIE hp)
      rintro _ ⟨n, rfl⟩
      change ((R^[n]) b).1 ∈ orbit T y
      rw [hfst]
      exact orbit_mem T y n
    have hw : orbit T (f p) ⊆ f '' I := by
      apply closure_minimal _ (hIc.isCompact.image hf).isClosed
      rintro _ ⟨n, rfl⟩
      exact ⟨R^[n] ∘ p, hI p hp _ (subset_closure ⟨n, rfl⟩), hfst n (p b)⟩
    exact hw ((rec_iff hT y).mp hy (f p) hv)
  let A' := I ∩ {p | f p = y}
  obtain ⟨e, he, hee⟩ := compact_idempotent A'
    (hIc.inter (isClosed_eq hf continuous_const))
    (by obtain ⟨p, hp, hpy⟩ := hfix; exact ⟨p, hp, hpy⟩)
    (by
      intro p hp q hq
      refine ⟨hI q hq.1 p (hIE hp.1), ?_⟩
      exact (hcomm p (hIE hp.1) (q b) b hq.2).trans hp.2)
  have hey : (e a).1 = y := (hIA he.1).2.trans he.2
  have hprox : Proximal R a (e a) := by
    let g := fun p : X × Z → X × Z ↦ (p a, p (e a))
    have hg : Continuous g := (eval_cont a).prodMk (eval_cont (e a))
    refine ⟨e a, ?_⟩
    have hm : (e a, e a) ∈ g '' E := ⟨e, hIE he.1, Prod.ext rfl (congrFun hee a)⟩
    exact (map_closure_range (fun n : ℕ ↦ R^[n]) g hg) ▸ hm
  have hrec : UniformRec R (e a) := by
    apply (rec_iff hR (e a)).mpr
    intro w hw
    let g := fun p : X × Z → X × Z ↦ p a
    have hsub : orbit R (e a) ⊆ g '' I := by
      apply closure_minimal _ (hIc.isCompact.image (eval_cont a)).isClosed
      rintro _ ⟨n, rfl⟩
      exact ⟨R^[n] ∘ e, hI e he.1 _ (subset_closure ⟨n, rfl⟩), rfl⟩
    obtain ⟨p, hp, rfl⟩ := hsub hw
    have hIp : (fun q : X × Z → X × Z ↦ q ∘ p) '' I = I := by
      apply hmin
      · rintro _ ⟨q, hq, rfl⟩
        exact hI p hp q (hIE hq)
      · exact hIn.image _
      · exact (hIc.isCompact.image (right_comp_cont p)).isClosed
      · rintro _ ⟨q, hq, rfl⟩ r hr
        exact ⟨r ∘ q, hI q hq r hr, rfl⟩
    obtain ⟨q, hq, hqp⟩ :=
      (show e ∈ (fun q : X × Z → X × Z ↦ q ∘ p) '' I by
        rw [hIp]
        exact he.1)
    have hm : e a ∈ (fun r : X × Z → X × Z ↦ r (p a)) '' E :=
      ⟨q, hIE hq, congrFun hqp a⟩
    change e a ∈ (fun r : X × Z → X × Z ↦ r (p a)) ''
      closure (range fun n : ℕ ↦ R^[n]) at hm
    rw [map_closure_range (fun n : ℕ ↦ R^[n]) (fun r ↦ r (p a)) (eval_cont (p a))] at hm
    exact hm
  refine ⟨(e a).2, ?_⟩
  have hea : e a = (y, (e a).2) := Prod.ext hey rfl
  rw [← hea]
  exact ⟨hrec, hprox⟩

end OMA.S_mo_120508

open OMA.S_mo_120508

theorem OMA.solution : type_of% @OMA.S_mo_120508.main := by
  classical
  intro S q B hS hB
  obtain ⟨D, x, y, U, hU, hyU, hy, hxy, rfl⟩ := hS
  let T := D.step
  have hx := proximal_mem_orbit D.continuous_step hxy hy
  obtain ⟨_, hnU, n, rfl⟩ := mem_closure_iff.1 hx U hU hyU
  obtain ⟨j₀, _⟩ := hB n hnU
  let _ : TopologicalSpace (Fin q) := ⊥
  let _ : DiscreteTopology (Fin q) := ⟨rfl⟩
  let ξ : ℕ → Fin q := fun n ↦
    if hn : (T^[n]) x ∈ U then Classical.choose (hB n hn) else j₀
  let V : (ℕ → Fin q) → (ℕ → Fin q) := fun s n ↦ s (n + 1)
  have hV : Continuous V := continuous_pi fun n ↦ continuous_apply (n + 1)
  obtain ⟨η, hrec, hprox⟩ := lift D.continuous_step hV hy hxy ξ
  let R : D.X × (ℕ → Fin q) → D.X × (ℕ → Fin q) := fun a ↦ (T a.1, V a.2)
  let DS : System :=
    { X := D.X × (ℕ → Fin q)
      step := R
      continuous_step := (D.continuous_step.comp continuous_fst).prodMk (hV.comp continuous_snd) }
  have hiter (n : ℕ) (c : D.X × (ℕ → Fin q)) (m : ℕ) :
      ((R^[n]) c).1 = (T^[n]) c.1 ∧ ((R^[n]) c).2 m = c.2 (m + n) := by
    induction n generalizing m with
    | zero => simp
    | succ n ih =>
      constructor
      · simp only [iterate_succ_apply', R, (ih m).1]
      · simp only [iterate_succ_apply', R, V, (ih (m + 1)).2]
        rw [show m + 1 + n = m + (n + 1) by omega]
  let j := η 0
  let atZero := fun c : ℕ → Fin q ↦ c 0
  have hatZero : Continuous atZero := continuous_apply 0
  let W : Set DS.X := U ×ˢ (atZero ⁻¹' {j})
  have hW : IsOpen W := hU.prod ((isOpen_discrete ({j} : Set (Fin q))).preimage hatZero)
  let C : Set ℕ := {n | (R^[n]) (x, ξ) ∈ W}
  refine ⟨j, C, ?_, DS, (x, ξ), (y, η), W, hW, ⟨hyU, rfl⟩, hrec, hprox, rfl⟩
  intro n hn
  change (R^[n]) (x, ξ) ∈ W at hn
  obtain ⟨hnU, hnj⟩ := hn
  change ((R^[n]) (x, ξ)).1 ∈ U at hnU
  change ((R^[n]) (x, ξ)).2 0 = j at hnj
  rw [(hiter n (x, ξ) 0).1] at hnU
  rw [(hiter n (x, ξ) 0).2, Nat.zero_add] at hnj
  change ξ n = j at hnj
  have hnB := Classical.choose_spec (hB n hnU)
  rw [show ξ n = Classical.choose (hB n hnU) by simp only [ξ, dif_pos hnU]] at hnj
  simpa only [hnj] using hnB
