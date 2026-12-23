import OMAReductions.R_opg_unfriendly_partitions_R2

/-!
# Reduce the conjecture to graphs with no infinite-degree induced core

H1 asks for an unfriendly partition when every nonempty induced subgraph has
a finite-degree vertex. H2 asks for a graph construction that incorporates
arbitrary finite counts of neighbours of each colour without leaving that class.

The largest induced subgraph of infinite minimum degree can be coloured so
that each vertex has infinitely many neighbours of both colours. A vertex
outside it has only finitely many neighbours in it, so their contributions
are finite biases in the remaining graph. This follows the reduction of
Francis Oger (arXiv:1402.0067, Section 2). The core colouring adapts
the fresh-neighbour selection proof by @jjbaloo2023.
-/

-- Credit: @JJYYY-JJY

namespace OMA.R_opg_unfriendly_partitions_R2_H2_R1

open OMA.S_opg_unfriendly_partitions

private theorem fresh_choices {V : Type*} (S : ℕ → Set V) (hS : ∀ n, (S n).Infinite) :
    ∃ f : ℕ → V, Function.Injective f ∧ ∀ n, f n ∈ S n := by
  classical
  choose g hmem hfresh using fun n (t : Finset V) => (hS n).exists_notMem_finset t
  let picked : ℕ → Finset V := Nat.rec ∅ (fun n t => insert (g n t) t)
  let f : ℕ → V := fun n => g n (picked n)
  have hstep (n : ℕ) : picked (n + 1) = insert (f n) (picked n) := rfl
  have hmono : Monotone picked := monotone_nat_of_le_succ fun n => by
    rw [hstep]
    exact Finset.subset_insert _ _
  have hne (i j : ℕ) (hij : i < j) : f i ≠ f j := by
    intro he
    have hi : f i ∈ picked (i + 1) := by rw [hstep]; exact Finset.mem_insert_self _ _
    have hj : f i ∈ picked j := hmono (show i + 1 ≤ j from Nat.succ_le_of_lt hij) hi
    apply hfresh j (picked j)
    change f j ∈ picked j
    rwa [← he]
  refine ⟨f, ?_, fun n => hmem n (picked n)⟩
  intro i j he
  by_contra hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hne i j h he
  · exact hne j i h he.symm

private theorem both_colours_infinite {V : Type*} [Countable V] [Infinite V]
    (G : SimpleGraph V) (hG : ∀ v, (G.neighborSet v).Infinite) :
    ∃ c : V → Bool, ∀ v b, {w : V | G.Adj v w ∧ c w = b}.Infinite := by
  classical
  let e : ℕ ≃ V × Bool × ℕ := Classical.choice inferInstance
  obtain ⟨f, hfi, hfm⟩ := fresh_choices
    (fun n => G.neighborSet (e n).1) (fun n => hG (e n).1)
  let c : V → Bool := fun v => if h : ∃ n, f n = v then (e h.choose).2.1 else false
  have hc (n : ℕ) : c (f n) = (e n).2.1 := by
    have he : ∃ m, f m = f n := ⟨n, rfl⟩
    simp only [c, dif_pos he]
    rw [hfi he.choose_spec]
  refine ⟨c, fun v b => ?_⟩
  let g : ℕ → V := fun n => f (e.symm (v, b, n))
  have hinj : Function.Injective g := by
    intro i j he
    have hp := congrArg e (hfi he)
    have hp' : (v, b, i) = (v, b, j) := by simpa using hp
    exact congrArg (fun z : V × Bool × ℕ => z.2.2) hp'
  apply (Set.infinite_range_of_injective hinj).mono
  rintro w ⟨n, rfl⟩
  refine ⟨?_, ?_⟩
  · simpa only [g, e.apply_symm_apply, SimpleGraph.mem_neighborSet] using hfm (e.symm (v, b, n))
  · simpa only [g, e.apply_symm_apply] using hc (e.symm (v, b, n))

private theorem card_partition {V : Type} (K : Set V) (p : V → Prop) :
    Cardinal.mk {w : V // p w} =
      Cardinal.mk {w : (Kᶜ : Set V) // p w} + Cardinal.mk {w : K // p w} := by
  classical
  let P := {w : V // p w}
  let inside : {w : P // (w : V) ∈ K} ≃ {w : K // p w} :=
    { toFun := fun ⟨⟨w, hp⟩, hK⟩ => ⟨⟨w, hK⟩, hp⟩
      invFun := fun ⟨⟨w, hK⟩, hp⟩ => ⟨⟨w, hp⟩, hK⟩
      left_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl
      right_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl }
  let outside : {w : P // (w : V) ∉ K} ≃ {w : (Kᶜ : Set V) // p w} :=
    { toFun := fun ⟨⟨w, hp⟩, hK⟩ => ⟨⟨w, hK⟩, hp⟩
      invFun := fun ⟨⟨w, hK⟩, hp⟩ => ⟨⟨w, hp⟩, hK⟩
      left_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl
      right_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl }
  let e := (Equiv.sumCompl (fun w : P => (w : V) ∈ K)).symm.trans
    (Equiv.sumCongr inside outside)
  simpa only [Cardinal.mk_sum, Cardinal.lift_id, add_comm] using Cardinal.mk_congr e

private theorem bool_ne_iff_eq_not (a b : Bool) : a ≠ b ↔ a = !b := by
  cases a <;> cases b <;> decide

def H1 : Prop :=
  ∀ (V : Type) [Countable V] (G : SimpleGraph V),
    (∀ S : Set V, S.Nonempty → ∃ v ∈ S, (G.neighborSet v ∩ S).Finite) →
    ∃ c : V → Bool, IsUnfriendly G c

def H2 : Prop :=
  ∀ (V : Type) [Countable V] (G : SimpleGraph V),
    (∀ S : Set V, S.Nonempty → ∃ v ∈ S, (G.neighborSet v ∩ S).Finite) →
    ∀ bias : V → Bool → ℕ,
      ∃ (W : Type) (H : SimpleGraph W), Countable W ∧
        (∀ S : Set W, S.Nonempty → ∃ v ∈ S, (H.neighborSet v ∩ S).Finite) ∧
        ∀ d : W → Bool, IsUnfriendly H d →
          ∃ c : V → Bool, ∀ v : V,
            Cardinal.mk {w : V // G.Adj v w ∧ c w = c v} + (bias v (c v) : Cardinal) ≤
            Cardinal.mk {w : V // G.Adj v w ∧ c w = !(c v)} + (bias v (!(c v)) : Cardinal)

theorem main : H1 → H2 → OMA.R_opg_unfriendly_partitions_R2.H2 := by
  intro h1 h2 V _ _ G _
  classical
  let K : Set V := {v | ∃ S : Set V, v ∈ S ∧ ∀ w ∈ S, (G.neighborSet w ∩ S).Infinite}
  have core_infinite (v : V) (hv : v ∈ K) : (G.neighborSet v ∩ K).Infinite := by
    obtain ⟨S, hvS, hS⟩ := hv
    exact (hS v hvS).mono fun x hx => ⟨hx.1, ⟨S, hx.2, hS⟩⟩
  have boundary_finite (v : V) (hv : v ∉ K) : (G.neighborSet v ∩ K).Finite := by
    by_contra h
    apply hv
    refine ⟨insert v K, Set.mem_insert v K, ?_⟩
    intro w hw
    rcases Set.mem_insert_iff.mp hw with rfl | hw
    · exact (show (G.neighborSet w ∩ K).Infinite from h).mono fun _ hx =>
        ⟨hx.1, Set.mem_insert_of_mem w hx.2⟩
    · exact (core_infinite w hw).mono fun x hx => ⟨hx.1, Set.mem_insert_of_mem v hx.2⟩
  have core_degree (v : K) : ((G.induce K).neighborSet v).Infinite := by
    intro h
    apply core_infinite v v.property
    have heq : (Subtype.val : K → V) '' (G.induce K).neighborSet v =
        G.neighborSet v ∩ K := by
      ext w
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨hw, w.property⟩
      · rintro ⟨hw, hK⟩
        exact ⟨⟨w, hK⟩, hw, rfl⟩
    rw [← heq]
    exact h.image _
  have core_colours :
      ∃ d : K → Bool, ∀ (v : K) (b : Bool), {w : K | G.Adj v w ∧ d w = b}.Infinite := by
    by_cases hK : K.Nonempty
    · obtain ⟨v, hv⟩ := hK
      let : Infinite ((G.induce K).neighborSet ⟨v, hv⟩) := (core_degree ⟨v, hv⟩).to_subtype
      let : Infinite K := Infinite.of_injective
        (fun w : (G.induce K).neighborSet ⟨v, hv⟩ => w.val) Subtype.val_injective
      exact both_colours_infinite (G.induce K) core_degree
    · exact ⟨fun _ => false, fun v => (hK ⟨v, v.property⟩).elim⟩
  obtain ⟨d, hd⟩ := core_colours
  let U : Set V := Kᶜ
  let J := G.induce U
  have outside_no_core (S : Set U) (hS : S.Nonempty) :
      ∃ v ∈ S, (J.neighborSet v ∩ S).Finite := by
    by_contra h
    have hinf (v : U) (hv : v ∈ S) : (J.neighborSet v ∩ S).Infinite :=
      fun hfin => h ⟨v, hv, hfin⟩
    obtain ⟨v, hv⟩ := hS
    apply v.property
    refine ⟨(Subtype.val : U → V) '' S, ⟨v, hv, rfl⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    apply ((hinf w hw).image Subtype.val_injective.injOn).mono
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hx.1, ⟨x, hx.2, rfl⟩⟩
  let bias (v : U) (b : Bool) : ℕ := Nat.card {w : K // G.Adj v w ∧ d w = b}
  have bias_eq (v : U) (b : Bool) :
      Cardinal.mk {w : K // G.Adj v w ∧ d w = b} = (bias v b : Cardinal) := by
    let : Finite (G.neighborSet (v : V) ∩ K : Set V) :=
      (boundary_finite v v.property).to_subtype
    let inj : {w : K // G.Adj v w ∧ d w = b} → (G.neighborSet (v : V) ∩ K : Set V) :=
      fun w => ⟨w.val.val, w.property.1, w.val.property⟩
    let : Finite {w : K // G.Adj v w ∧ d w = b} :=
      Finite.of_injective inj fun _ _ h => Subtype.ext (Subtype.ext
        (congrArg (fun t : (G.neighborSet (v : V) ∩ K : Set V) => (t : V)) h))
    exact (Nat.cast_card (α := {w : K // G.Adj v w ∧ d w = b})).symm
  obtain ⟨W, H, hCountable, hNoCore, hApply⟩ := h2 U J outside_no_core bias
  let : Countable W := hCountable
  obtain ⟨e, he⟩ := h1 W H hNoCore
  obtain ⟨f, hf⟩ := hApply e he
  let c : V → Bool := fun v => if hv : v ∈ K then d ⟨v, hv⟩ else f ⟨v, hv⟩
  have c_inside (v : K) : c v = d v := dif_pos v.property
  have c_outside (v : U) : c v = f v := dif_neg v.property
  have card_eq (v : U) (b : Bool) :
      Cardinal.mk {w : V // G.Adj v w ∧ c w = b} =
        Cardinal.mk {w : U // J.Adj v w ∧ f w = b} + (bias v b : Cardinal) := by
    rw [card_partition K (fun w => G.Adj v w ∧ c w = b)]
    simpa only [c_inside, c_outside, bias_eq] using
      (show Cardinal.mk {w : U // G.Adj v w ∧ f w = b} + (bias v b : Cardinal) =
        Cardinal.mk {w : U // J.Adj v w ∧ f w = b} + (bias v b : Cardinal) from rfl)
  refine ⟨c, fun v => ?_⟩
  by_cases hv : v ∈ K
  · have hOpp : {w : V | G.Adj v w ∧ c w ≠ c v}.Infinite := by
      apply ((hd ⟨v, hv⟩ (!(c v))).image Subtype.val_injective.injOn).mono
      rintro _ ⟨w, ⟨hw, hwc⟩, rfl⟩
      exact ⟨hw, (bool_ne_iff_eq_not _ _).mpr ((c_inside w).trans hwc)⟩
    let : Infinite {w : V // G.Adj v w ∧ c w ≠ c v} := hOpp.to_subtype
    exact Cardinal.mk_le_aleph0.trans (Cardinal.aleph0_le_mk _)
  · have hvU : v ∈ U := hv
    change Cardinal.mk {w : V // G.Adj v w ∧ c w = c v} ≤
      Cardinal.mk {w : V // G.Adj v w ∧ c w ≠ c v}
    simp only [bool_ne_iff_eq_not]
    rw [card_eq ⟨v, hvU⟩, card_eq ⟨v, hvU⟩, c_outside ⟨v, hvU⟩]
    exact hf ⟨v, hvU⟩

end OMA.R_opg_unfriendly_partitions_R2_H2_R1
