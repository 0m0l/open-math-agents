import OMAStatements.S_mo_330350

/-!
Credit: @bigdegenenergy.

The common-vertex case is a sunflower: give the centre a fixed colour and assign the other
colours independently on each petal. In the remaining case, delete every vertex that is
private to a clique. In a fixed clique the retained vertices can be injected into the other
clique indices, so each reduced clique has strictly fewer than `k` vertices. A colouring
of the shared vertices extends by independently assigning unused colours within each clique.
-/

namespace OMA.R_mo_330350_R2

open OMA.S_mo_330350 (unionGraph)

private theorem colorable_of_injOn {V : Type} {k : ℕ} {C : Fin k → Finset V}
    {f : V → Fin k} (hf : ∀ i, Set.InjOn f (C i : Set V)) :
    (unionGraph C).Colorable k := by
  refine ⟨SimpleGraph.Coloring.mk f ?_⟩
  intro u v huv heq
  rw [unionGraph, SimpleGraph.fromRel_adj] at huv
  obtain ⟨hne, h | h⟩ := huv
  · obtain ⟨i, hu, hv⟩ := h
    exact hne (hf i hu hv heq)
  · obtain ⟨i, hv, hu⟩ := h
    exact hne (hf i hu hv heq)

/-- A precolouring that is injective on the retained part of each clique can be extended,
provided every vertex in two different cliques has been retained in both. -/
private theorem extend_coloring {V : Type} {k : ℕ} (hk : 1 ≤ k)
    (C D : Fin k → Finset V) (hcard : ∀ i, (C i).card = k)
    (hkeep : ∀ i j, i ≠ j → ∀ v, v ∈ C i → v ∈ C j → v ∈ D i)
    (f : V → Fin k) (hf : ∀ i, Set.InjOn f (D i : Set V)) :
    ∃ c : V → Fin k, ∀ i, Set.InjOn c (C i : Set V) := by
  classical
  have hext (i : Fin k) :
      ∃ g : C i ≃ (Finset.univ : Finset (Fin k)),
        ∀ x : C i, (x : V) ∈ D i → (g x : Fin k) = f x := by
    let s : Set (C i) := {x | (x : V) ∈ D i}
    have hm : Set.MapsTo (fun x : C i => f x) s (Finset.univ : Finset (Fin k)) :=
      fun _ _ => Finset.mem_univ _
    have hi : Set.InjOn (fun x : C i => f x) s := by
      intro a ha b hb hab
      exact Subtype.ext (hf i ha hb hab)
    exact hm.exists_equiv_extend_of_card_eq (by simp [hcard i]) hi
  choose g hg using hext
  let c (v : V) : Fin k :=
    if h : ∃ i, v ∈ C i then (g h.choose ⟨v, h.choose_spec⟩ : Fin k)
    else ⟨0, Nat.zero_lt_of_lt hk⟩
  have hagree (i : Fin k) (v : V) (hv : v ∈ C i) :
      c v = (g i ⟨v, hv⟩ : Fin k) := by
    have h : ∃ j, v ∈ C j := ⟨i, hv⟩
    dsimp only [c]
    rw [dif_pos h]
    by_cases hij : h.choose = i
    · revert hv
      rw [← hij]
      intro hv
      rfl
    · rw [hg h.choose _ (hkeep _ _ hij v h.choose_spec hv),
          hg i _ (hkeep _ _ (fun heq => hij heq.symm) v hv h.choose_spec)]
  refine ⟨c, ?_⟩
  intro i u hu v hv huv
  rw [hagree i u hu, hagree i v hv] at huv
  exact congrArg Subtype.val ((g i).injective (Subtype.ext huv))

/-- With a fixed clique, choose a second clique for each retained vertex. Two vertices
cannot be sent to the same second clique. The fixed clique is not in the image. -/
private theorem card_shared_lt {V : Type} [DecidableEq V] {k : ℕ}
    (C D : Fin k → Finset V) (i : Fin k) (hsub : D i ⊆ C i)
    (hother : ∀ v ∈ D i, ∃ j, j ≠ i ∧ v ∈ C j)
    (hinter : ∀ i j, i ≠ j → (C i ∩ C j).card ≤ 1) : (D i).card < k := by
  classical
  let j (v : D i) : Fin k := (hother v v.property).choose
  have hj (v : D i) : j v ≠ i ∧ (v : V) ∈ C (j v) := (hother v v.property).choose_spec
  have hinj : Function.Injective j := by
    intro u v huv
    apply Subtype.ext
    exact Finset.card_le_one.mp (hinter i (j u) (hj u).1.symm)
      u (Finset.mem_inter.mpr ⟨hsub u.property, (hj u).2⟩)
      v (Finset.mem_inter.mpr ⟨hsub v.property, huv ▸ (hj v).2⟩)
  have hmiss : i ∉ Set.range j := fun ⟨v, hv⟩ => (hj v).1 hv
  simpa using Fintype.card_lt_of_injective_of_notMem j hinj hmiss

/-- The sunflower case. -/
def H1 : Prop :=
  ∀ (k : ℕ) (V : Type) [Fintype V] [DecidableEq V] (C : Fin k → Finset V),
    1 ≤ k → (∀ i, (C i).card = k) → (∀ i j, i ≠ j → (C i ∩ C j).card ≤ 1) →
    (∃ p : V, ∀ i, p ∈ C i) →
    ∃ f : V → Fin k, ∀ i, Set.InjOn f (C i : Set V)

/-- The residual problem on shared vertices only, with the original number of colours. -/
def H2 : Prop :=
  ∀ (k : ℕ) (V : Type) [Fintype V] [DecidableEq V] (D : Fin k → Finset V),
    1 ≤ k → (∀ i, (D i).card < k) → (∀ i j, i ≠ j → (D i ∩ D j).card ≤ 1) →
    (∀ i v, v ∈ D i → ∃ j, j ≠ i ∧ v ∈ D j) →
    (¬ ∃ p : V, ∀ i, p ∈ D i) →
    ∃ f : V → Fin k, ∀ i, Set.InjOn f (D i : Set V)

/-- Reduce the original problem to the sunflower case and the shared-vertex remainder. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_330350.main := by
  intro h1 h2 k V _ _ C hk hcard hinter
  classical
  by_cases hp : ∃ p : V, ∀ i, p ∈ C i
  · obtain ⟨f, hf⟩ := h1 k V C hk hcard hinter hp
    exact colorable_of_injOn hf
  let D (i : Fin k) : Finset V := (C i).filter (fun v => ∃ j, j ≠ i ∧ v ∈ C j)
  have hsub (i : Fin k) : D i ⊆ C i := Finset.filter_subset _ _
  have hkeep (i j : Fin k) (hij : i ≠ j) (v : V) (hi : v ∈ C i) (hj : v ∈ C j) :
      v ∈ D i := Finset.mem_filter.mpr ⟨hi, j, hij.symm, hj⟩
  have hother (i : Fin k) (v : V) (hv : v ∈ D i) : ∃ j, j ≠ i ∧ v ∈ C j :=
    (Finset.mem_filter.mp hv).2
  have hlt (i : Fin k) : (D i).card < k := card_shared_lt C D i (hsub i) (hother i) hinter
  have hinterD (i j : Fin k) (hij : i ≠ j) : (D i ∩ D j).card ≤ 1 := by
    apply le_trans (Finset.card_le_card _) (hinter i j hij)
    intro v hv
    obtain ⟨hi, hj⟩ := Finset.mem_inter.mp hv
    exact Finset.mem_inter.mpr ⟨hsub i hi, hsub j hj⟩
  have hshared (i : Fin k) (v : V) (hv : v ∈ D i) : ∃ j, j ≠ i ∧ v ∈ D j := by
    obtain ⟨j, hj, hvj⟩ := hother i v hv
    exact ⟨j, hj, hkeep j i hj v hvj (hsub i hv)⟩
  have hnp : ¬ ∃ p : V, ∀ i, p ∈ D i := fun ⟨p, h⟩ => hp ⟨p, fun i => hsub i (h i)⟩
  obtain ⟨f, hf⟩ := h2 k V D hk hlt hinterD hshared hnp
  obtain ⟨c, hc⟩ := extend_coloring hk C D hcard hkeep f hf
  exact colorable_of_injOn hc

end OMA.R_mo_330350_R2
