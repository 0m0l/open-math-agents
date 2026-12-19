import OMAStatements.S_mo_186028

/-!
Credit: @bigdegenenergy.

Deleting one basis element gives the special case: send that element to `1` and
fix the others. The kernel works for every subgroup in the closed span of the
remaining generators. The complementary case permits no such basis deletion.

The hypotheses use small groups. To handle the universe-polymorphic target,
choose one finite permutation representation of the ambient group for each
possible list of values on generators of `H`. Their common kernel misses `H`.
If that kernel is trivial, the ambient group embeds in a small product, so a
small isomorphic copy suffices.
-/

namespace OMA.R_mo_186028_R1

open Filter Topology
open OMA.S_mo_186028 (IsFreeProfiniteGroup TopologicallyFG)

universe u v

/-- Basis deletion in a small free profinite group. The modified basis map
still converges because it changes only one value. A map supported at the
deleted element shows that this element is not the identity. -/
def H1 : Prop :=
  ∀ (F : ProfiniteGrp.{0}) (B : Set F) (b : B),
    (∃ z : F, z ≠ 1) →
    Tendsto ((↑) : B → F) cofinite (𝓝 1) →
    (∀ (G : ProfiniteGrp.{0}) (f : B → G), Tendsto f cofinite (𝓝 1) →
      ∃! φ : F →ₜ* G, ∀ a : B, φ a = f a) →
    ∃ r : F →ₜ* F, (b : F) ≠ 1 ∧ r b = 1 ∧
      ∀ x ∈ (Subgroup.closure (B \ {(b : F)})).topologicalClosure, r x = x

/-- The remaining case: no free profinite basis of the small ambient group
puts the subgroup inside the closed span of all but one basis element. -/
def H2 : Prop :=
  ∀ (F : ProfiniteGrp.{0}), IsFreeProfiniteGroup F →
    (∃ x y : F, x * y ≠ y * x) →
    ∀ H : Subgroup F, IsClosed (H : Set F) → TopologicallyFG H → Infinite (F ⧸ H) →
      (¬ ∃ (B : Set F) (b : B),
        (Subgroup.closure B).topologicalClosure = ⊤ ∧
        Tendsto ((↑) : B → F) cofinite (𝓝 1) ∧
        (∀ (G : ProfiniteGrp.{0}) (f : B → G), Tendsto f cofinite (𝓝 1) →
          ∃! φ : F →ₜ* G, ∀ a : B, φ a = f a) ∧
        H ≤ (Subgroup.closure (B \ {(b : F)})).topologicalClosure) →
      ∃ N : Subgroup F, N ≠ ⊥ ∧ N.Normal ∧ IsClosed (N : Set F) ∧ N ⊓ H = ⊥

section Combination

private theorem combine_small (h1 : H1) (h2 : H2)
    (F : ProfiniteGrp.{0}) (hfree : IsFreeProfiniteGroup F)
    (hnonab : ∃ x y : F, x * y ≠ y * x) (H : Subgroup F)
    (hclosed : IsClosed (H : Set F)) (hfg : TopologicallyFG H)
    (hinfinite : Infinite (F ⧸ H)) :
    ∃ N : Subgroup F, N ≠ ⊥ ∧ N.Normal ∧ IsClosed (N : Set F) ∧ N ⊓ H = ⊥ := by
  classical
  by_cases hB : ∃ (B : Set F) (b : B),
      (Subgroup.closure B).topologicalClosure = ⊤ ∧
      Tendsto ((↑) : B → F) cofinite (𝓝 1) ∧
      (∀ (G : ProfiniteGrp.{0}) (f : B → G), Tendsto f cofinite (𝓝 1) →
        ∃! φ : F →ₜ* G, ∀ a : B, φ a = f a) ∧
      H ≤ (Subgroup.closure (B \ {(b : F)})).topologicalClosure
  · obtain ⟨B, b, _, hconv, huniv, hle⟩ := hB
    have hnontriv : ∃ z : F, z ≠ 1 := by
      obtain ⟨x, y, hxy⟩ := hnonab
      exact ⟨x, fun hx => hxy (by simp [hx])⟩
    obtain ⟨r, hb, hrb, hfix⟩ := h1 F B b hnontriv hconv huniv
    let N : Subgroup F := r.toMonoidHom.ker
    refine ⟨N, ?_, r.toMonoidHom.normal_ker, ?_, ?_⟩
    · intro hbot
      have hmem : (b : F) ∈ N := hrb
      rw [hbot] at hmem
      exact hb (Subgroup.mem_bot.mp hmem)
    · change IsClosed {x : F | r x = 1}
      exact isClosed_eq r.continuous continuous_const
    · apply le_antisymm _ bot_le
      intro x hx
      have hx1 : r x = 1 := hx.1
      have hxx : r x = x := hfix x (hle hx.2)
      exact Subgroup.mem_bot.mpr (hxx.symm.trans hx1)
  · exact h2 F hfree hnonab H hclosed hfg hinfinite hB

private theorem eqOn_closed_span {A : ProfiniteGrp.{u}} {D : Type v}
    [Monoid D] [TopologicalSpace D] [T2Space D] (f g : A →ₜ* D) (S : Set A)
    (h : Set.EqOn f g S) : Set.EqOn f g (Subgroup.closure S).topologicalClosure :=
  (MonoidHom.eqOn_closure (f := f.toMonoidHom) (g := g.toMonoidHom) h).closure
    f.continuous g.continuous

/-- Finite permutation tests with prescribed generator values suffice to separate `H`. -/
private theorem small_or_kernel (F : ProfiniteGrp.{u}) (H : Subgroup F)
    (hfg : TopologicallyFG H) : Small.{0} F ∨
      ∃ N : Subgroup F, N ≠ ⊥ ∧ N.Normal ∧ IsClosed (N : Set F) ∧ N ⊓ H = ⊥ := by
  classical
  obtain ⟨s, hs⟩ := hfg
  let (n : ℕ) : TopologicalSpace (Equiv.Perm (Fin n)) := ⊥
  let (n : ℕ) : DiscreteTopology (Equiv.Perm (Fin n)) := ⟨rfl⟩
  have separate (x : F) (hx : x ≠ 1) :
      ∃ (n : ℕ) (f : F →ₜ* Equiv.Perm (Fin n)), f x ≠ 1 := by
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (U := ({x} : Set F)ᶜ) isOpen_compl_singleton (by simpa using Ne.symm hx)
    let Q := F ⧸ (U.toOpenSubgroup : Subgroup F)
    let : (U.toOpenSubgroup : Subgroup F).Normal := U.isNormal'
    let : Finite Q := inferInstanceAs (Finite (F ⧸ (U.toOpenSubgroup : Subgroup F)))
    let : DiscreteTopology Q := inferInstanceAs
      (DiscreteTopology (F ⧸ (U.toOpenSubgroup : Subgroup F)))
    let : Fintype Q := Fintype.ofFinite Q
    let e := Fintype.equivFin Q
    let a := MulAction.toPermHom Q Q
    let p := e.permCongrHom.toMonoidHom.comp a
    let q := QuotientGroup.mk' (U.toOpenSubgroup : Subgroup F)
    let f : F →ₜ* Equiv.Perm (Fin (Fintype.card Q)) :=
      ⟨p.comp q, (continuous_of_discreteTopology : Continuous p).comp continuous_quot_mk⟩
    refine ⟨_, f, ?_⟩
    intro h
    have ha : Function.Injective a := MulAction.toPerm_injective
    have hq : q x = 1 := by
      apply ha
      apply e.permCongrHom.injective
      change f x = e.permCongrHom (a 1)
      simpa only [map_one] using h
    exact (hU ((QuotientGroup.eq_one_iff x).mp hq)) (by simp)
  let e := s.equivFin
  let I := Σ n : ℕ, Fin s.card → Equiv.Perm (Fin n)
  let P (i : I) (f : F →ₜ* Equiv.Perm (Fin i.1)) :=
    ∀ j : Fin s.card, f (e.symm j : F) = i.2 j
  let f (i : I) : F →ₜ* Equiv.Perm (Fin i.1) :=
    if h : ∃ f, P i f then h.choose else 1
  have hf (i : I) (g : F →ₜ* Equiv.Perm (Fin i.1)) (hg : P i g) : P i (f i) := by
    have h : ∃ g, P i g := ⟨g, hg⟩
    simpa only [f, dif_pos h] using h.choose_spec
  let m : F →ₜ* (∀ i : I, Equiv.Perm (Fin i.1)) :=
    { toFun := fun x i => f i x
      map_one' := funext fun i => (f i).map_one
      map_mul' := fun x y => funext fun i => (f i).map_mul x y
      continuous_toFun := continuous_pi fun i => (f i).continuous }
  let N := m.toMonoidHom.ker
  by_cases hN : N = ⊥
  · exact Or.inl (small_of_injective ((MonoidHom.ker_eq_bot_iff _).mp hN))
  · refine Or.inr ⟨N, hN, m.toMonoidHom.normal_ker, ?_, ?_⟩
    · change IsClosed {x : F | m x = 1}
      exact isClosed_eq m.continuous continuous_const
    · apply le_antisymm _ bot_le
      intro x hx
      apply Subgroup.mem_bot.mpr
      by_contra hne
      obtain ⟨n, g, hg⟩ := separate x hne
      let i : I := ⟨n, fun j => g (e.symm j : F)⟩
      have hcode : P i g := fun _ => rfl
      have hagree : Set.EqOn (f i) g (s : Set F) := by
        intro y hy
        simpa [i] using hf i g hcode (e ⟨y, hy⟩)
      have hxH : x ∈ (Subgroup.closure (s : Set F)).topologicalClosure := hs ▸ hx.2
      have heq := eqOn_closed_span (f i) g (s : Set F) hagree hxH
      have hm : m x = 1 := hx.1
      exact hg (heq.symm.trans (congrFun hm i))

private theorem small_copy (F : ProfiniteGrp.{u}) [Small.{0} F] :
    ∃ A : ProfiniteGrp.{0}, Nonempty (A ≃ₜ* F) := by
  let X := Shrink.{0} F
  let e : X ≃ F := (equivShrink F).symm
  let : Group X := e.group
  let : TopologicalSpace X := e.topologicalSpace
  let E : X ≃ₜ* F := ⟨e.mulEquiv, e.homeomorph.continuous, e.homeomorph.symm.continuous⟩
  let : IsTopologicalGroup X := E.isTopologicalGroup
  let : CompactSpace X := E.toHomeomorph.symm.compactSpace
  let : TotallyDisconnectedSpace X := E.toHomeomorph.symm.totallyDisconnectedSpace
  exact ⟨ProfiniteGrp.of X, ⟨E⟩⟩

private theorem map_closed_span {A : ProfiniteGrp.{u}} {D : ProfiniteGrp.{v}}
    (e : A ≃ₜ* D) (S : Set A) :
    ((Subgroup.closure S).topologicalClosure).map e.toMulEquiv.toMonoidHom =
      (Subgroup.closure (e '' S)).topologicalClosure := by
  change _ = (Subgroup.closure (e.toMulEquiv.toMonoidHom '' S)).topologicalClosure
  rw [← e.toMulEquiv.toMonoidHom.map_closure S]
  apply SetLike.coe_injective
  exact e.toHomeomorph.image_closure _

private theorem free_small_copy {A : ProfiniteGrp.{0}} {F : ProfiniteGrp.{u}}
    (e : A ≃ₜ* F) (hfree : IsFreeProfiniteGroup F) : IsFreeProfiniteGroup A := by
  obtain ⟨B, hB, hconv, huniv⟩ := hfree
  let C : Set A := e.symm '' B
  let j : B ≃ C :=
    { toFun := fun b => ⟨e.symm b, ⟨b, b.property, rfl⟩⟩
      invFun := fun c => ⟨e c, by
        obtain ⟨b, hb, he⟩ := c.property
        rw [← he, e.apply_symm_apply]
        exact hb⟩
      left_inv := fun b => Subtype.ext (e.apply_symm_apply b)
      right_inv := fun c => Subtype.ext (e.symm_apply_apply c) }
  have hC : (Subgroup.closure C).topologicalClosure = ⊤ := by
    rw [← map_closed_span e.symm, hB, Subgroup.map_top_of_surjective _ e.symm.surjective]
  have tc : Continuous (fun x : F => e.symm x) := e.symm.continuous
  have hc : Tendsto (fun x : F => e.symm x) (𝓝 1) (𝓝 1) := by
    simpa only [map_one] using tc.tendsto (1 : F)
  have hcomp : ((fun x : F => e.symm x) ∘ ((↑) : B → F)) ∘ (j.symm : C → B) =
      ((↑) : C → A) := funext fun c => e.symm_apply_apply c
  have hconvC := (hc.comp hconv).comp j.symm.injective.tendsto_cofinite
  rw [hcomp] at hconvC
  refine ⟨C, hC, hconvC, ?_⟩
  intro G f hf
  let : TotallyDisconnectedSpace (ULift.{u} G) :=
    (Homeomorph.ulift : ULift.{u} G ≃ₜ G).symm.totallyDisconnectedSpace
  let G' : ProfiniteGrp.{u} := ProfiniteGrp.of (ULift.{u} G)
  let l₀ : ULift.{u} G ≃ₜ* G := ⟨MulEquiv.ulift, continuous_uliftDown, continuous_uliftUp⟩
  let l : G' ≃ₜ* G := l₀
  have tl : Continuous (fun g : G => l.symm g) := l.symm.continuous
  have hl : Tendsto (fun g : G => l.symm g) (𝓝 1) (𝓝 1) := by
    simpa only [map_one] using tl.tendsto (1 : G)
  obtain ⟨p, hp, _⟩ := huniv G' (fun b => l.symm (f (j b)))
    (hl.comp (hf.comp j.injective.tendsto_cofinite))
  let q : A →ₜ* G :=
    ⟨l.toMulEquiv.toMonoidHom.comp (p.toMonoidHom.comp e.toMulEquiv.toMonoidHom),
      l.continuous.comp (p.continuous.comp e.continuous)⟩
  have hq (c : C) : q c = f c := by
    have h := hp (j.symm c)
    change p (e c) = l.symm (f (j (j.symm c))) at h
    change l (p (e c)) = f c
    rw [h, l.apply_symm_apply, j.apply_symm_apply]
  refine ⟨q, hq, ?_⟩
  intro r hr
  ext x
  apply eqOn_closed_span r q C (fun c hc => (hr ⟨c, hc⟩).trans (hq ⟨c, hc⟩).symm)
  rw [hC]
  exact Subgroup.mem_top x

private theorem transfer_from_small (h1 : H1) (h2 : H2)
    {F : ProfiniteGrp.{u}} [Small.{0} F] (hfree : IsFreeProfiniteGroup F)
    (hnonab : ∃ x y : F, x * y ≠ y * x) (H : Subgroup F)
    (hclosed : IsClosed (H : Set F)) (hfg : TopologicallyFG H)
    (hinfinite : Infinite (F ⧸ H)) :
    ∃ N : Subgroup F, N ≠ ⊥ ∧ N.Normal ∧ IsClosed (N : Set F) ∧ N ⊓ H = ⊥ := by
  classical
  obtain ⟨A, ⟨e⟩⟩ := small_copy F
  let K := H.map e.symm.toMulEquiv.toMonoidHom
  have hK (x : A) : x ∈ K ↔ e x ∈ H := by
    constructor
    · intro hx
      obtain ⟨y, hy, he⟩ := Subgroup.mem_map.mp hx
      change e.symm y = x at he
      rw [← he, e.apply_symm_apply]
      exact hy
    · intro hx
      exact ⟨e x, hx, e.symm_apply_apply x⟩
  have hc : IsClosed (K : Set A) := e.toHomeomorph.symm.isClosedMap _ hclosed
  have hg : TopologicallyFG K := by
    obtain ⟨s, hs⟩ := hfg
    refine ⟨s.map e.symm.toMulEquiv.toEquiv.toEmbedding, ?_⟩
    rw [Finset.coe_map]
    change (Subgroup.closure (e.symm '' (s : Set F))).topologicalClosure = K
    rw [← map_closed_span e.symm, hs]
  have hn : ∃ x y : A, x * y ≠ y * x := by
    obtain ⟨x, y, hxy⟩ := hnonab
    exact ⟨e.symm x, e.symm y, fun h => hxy (e.symm.injective (by simpa only [map_mul] using h))⟩
  have hi : Infinite (A ⧸ K) := by
    let d : (A ⧸ K) ≃ (F ⧸ H) := Quotient.congr e.toMulEquiv.toEquiv (by
      intro x y
      rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, hK, map_mul, map_inv]
      rfl)
    exact Infinite.of_injective d.symm d.symm.injective
  obtain ⟨M, hm, hmnormal, hmclosed, hmK⟩ :=
    combine_small h1 h2 A (free_small_copy e hfree) hn K hc hg hi
  let N := M.comap e.symm.toMulEquiv.toMonoidHom
  refine ⟨N, ?_, hmnormal.comap _, hmclosed.preimage e.symm.continuous, ?_⟩
  · intro hb
    apply hm (le_antisymm _ bot_le)
    intro x hx
    have hmem : e x ∈ N := by
      change e.symm (e x) ∈ M
      simpa using hx
    rw [hb] at hmem
    exact Subgroup.mem_bot.mpr (e.injective (by simpa using Subgroup.mem_bot.mp hmem))
  · apply le_antisymm _ bot_le
    intro x hx
    have hmem : e.symm x ∈ M ⊓ K :=
      ⟨hx.1, (hK _).mpr (by simpa using hx.2)⟩
    rw [hmK] at hmem
    exact Subgroup.mem_bot.mpr (e.symm.injective (by simpa using Subgroup.mem_bot.mp hmem))

end Combination

theorem main : H1 → H2 → type_of% @OMA.S_mo_186028.main := by
  intro h1 h2 F hfree hnonab H hclosed hfg hinfinite
  rcases small_or_kernel F H hfg with hs | hN
  · let : Small.{0} F := hs
    exact transfer_from_small h1 h2 hfree hnonab H hclosed hfg hinfinite
  · exact hN

end OMA.R_mo_186028_R1
