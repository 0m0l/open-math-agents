import OMAStatements.S_mo_316943

open OMA.S_mo_316943

namespace OMA_Helpers

open Heyting
noncomputable section

variable {P : Type} [Preorder P]

-- Complete the preorder using the regular elements of its lattice of lower sets.
abbrev BA (P : Type) [Preorder P] := Regular (LowerSet P)

instance cba : CompleteBooleanAlgebra (BA P) where
  __ := (inferInstance : BooleanAlgebra (Regular (LowerSet P)))
  __ := (Regular.gi (α := LowerSet P)).liftCompleteLattice

def cone (x : P) : BA P := Regular.toRegular (LowerSet.Iic x)

theorem cone_le {x : P} {b : BA P} : cone x ≤ b ↔ x ∈ b.val := by
  rw [cone, Regular.gi.gc]
  exact ⟨fun h => h (show x ∈ LowerSet.Iic x from le_rfl),
    fun h _ hy => b.val.lower hy h⟩

theorem pos (x : P) : ⊥ < cone x := by
  rw [bot_lt_iff_ne_bot]
  intro e
  have h := cone_le.mp e.le
  exact h

theorem hasCone {b : BA P} (hb : ⊥ < b) : ∃ x : P, cone x ≤ b := by
  by_contra! h
  apply hb.not_ge
  apply Regular.coe_le_coe.mp
  intro x hx
  exact (h x (cone_le.mpr hx)).elim

theorem monoCone {x y : P} (h : x ≤ y) : cone x ≤ cone y :=
  Regular.toRegular.monotone (show LowerSet.Iic x ≤ LowerSet.Iic y from
    fun _ hz => le_trans hz h)

theorem sep {x y : P} (h : ∀ z : P, z ≤ x → z ≤ y → False) :
    Disjoint (cone x) (cone y) := by
  rw [← le_compl_iff_disjoint_right, cone, cone, Regular.gi.gc, Regular.coe_compl,
    Regular.coe_toRegular, compl_compl_compl, le_compl_iff_disjoint_right,
    disjoint_iff_inf_le]
  intro z hz
  exact (h z hz.1 hz.2).elim

theorem refineRow (x : P) (f : ℕ → BA P) (hx : cone x ≤ ⨆ n, f n) :
    ∃ y : P, y ≤ x ∧ ∃ n, cone y ≤ f n := by
  by_contra! h
  have H : (⨆ n, f n) ≤ (cone x)ᶜ := by
    refine iSup_le fun n => le_compl_iff_disjoint_left.mpr ?_
    rw [← le_compl_iff_disjoint_right, cone, Regular.gi.gc, Regular.coe_compl,
      le_compl_iff_disjoint_right, disjoint_iff_inf_le]
    intro y hy
    exact (h y hy.1 n (cone_le.mpr hy.2)).elim
  have hd := le_compl_iff_disjoint_right.mp (hx.trans H)
  exact (pos x).not_ge (hd le_rfl le_rfl)

open Cardinal

-- T is infinite and large enough to index all the rows.
-- Cantor gives us strictly more coordinates in I than any condition can use.
abbrev T := OmegaTwo ⊕ ℕ
abbrev I := Set T

-- Conditions are consistent sets of bit assignments, ordered by reverse inclusion.
structure C where
  s : Set (I × Bool)
  small : #s ≤ #T
  good : ∀ i : I, (i, true) ∈ s → (i, false) ∈ s → False

instance : Preorder C where
  le x y := y.s ⊆ x.s
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ a b := Set.Subset.trans b a

theorem sizeΩ : #OmegaTwo ≤ #T := mk_le_of_injective Sum.inl_injective

-- Include x in the union so the bound also works for an empty initial segment.
theorem bound {J : Type} [LinearOrder J] (hj : #J ≤ #T) (x : C) (f : J → C)
    (hx : ∀ j, f j ≤ x) (hm : Antitone f) :
    ∃ z : C, z ≤ x ∧ ∀ j, z ≤ f j := by
  let s := ⋃ j, (f j).s
  have hs : #s ≤ #T := by
    refine (mk_iUnion_le (fun j => (f j).s)).trans ?_
    exact (mul_le_mul' hj (ciSup_le' (fun j => (f j).small))).trans_eq
      (Cardinal.mul_eq_self (aleph0_le_mk T))
  have hg : ∀ i : I, (i, true) ∈ x.s ∪ s → (i, false) ∈ x.s ∪ s → False := by
    intro i ht hf
    rcases ht with t | t <;> rcases hf with u | u
    · exact x.good i t u
    · obtain ⟨j, h⟩ := Set.mem_iUnion.mp u
      exact (f j).good i (hx j t) h
    · obtain ⟨j, h⟩ := Set.mem_iUnion.mp t
      exact (f j).good i h (hx j u)
    · obtain ⟨j, h⟩ := Set.mem_iUnion.mp t
      obtain ⟨k, g⟩ := Set.mem_iUnion.mp u
      rcases le_total j k with a | a
      · exact (f k).good i (hm a h) g
      · exact (f j).good i h (hm a g)
  refine ⟨⟨x.s ∪ s, (mk_union_le _ _).trans ((add_le_add x.small hs).trans_eq
    (Cardinal.add_eq_self (aleph0_le_mk T))), hg⟩, Set.subset_union_left, ?_⟩
  intro j
  exact Set.Subset.trans (Set.subset_iUnion (fun j => (f j).s) j) Set.subset_union_right

-- Opposite assignments at a fresh coordinate give incompatible extensions.
theorem splitC (x : C) :
    ∃ a b : C, a ≤ x ∧ b ≤ x ∧ Disjoint (cone a) (cone b) := by
  have fresh : ∃ i : I, ∀ b : Bool, (i, b) ∉ x.s := by
    by_contra! h
    have surj : Function.Surjective (fun z : x.s => z.val.1) := by
      intro i
      obtain ⟨b, hb⟩ := h i
      exact ⟨⟨(i, b), hb⟩, rfl⟩
    have hle : #(Set T) ≤ #T := (mk_le_of_surjective surj).trans x.small
    rw [mk_set] at hle
    exact (Cardinal.cantor _).not_ge hle
  obtain ⟨i, hi⟩ := fresh
  have extend : ∀ b : Bool, ∃ y : C, y ≤ x ∧ (i, b) ∈ y.s := by
    intro b
    have hs : #(x.s ∪ {(i, b)} : Set (I × Bool)) ≤ #T := by
      refine (mk_union_le _ _).trans ?_
      rw [mk_singleton]
      exact (add_le_add x.small (one_le_aleph0.trans (aleph0_le_mk T))).trans_eq
        (Cardinal.add_eq_self (aleph0_le_mk T))
    refine ⟨⟨_, hs, ?_⟩, Set.subset_union_left, Or.inr rfl⟩
    intro j ht hf
    rcases ht with t | t <;> rcases hf with u | u
    · exact x.good j t u
    · have hji : j = i := congrArg Prod.fst (show (j, false) = (i, b) from u)
      exact hi true (hji ▸ t)
    · have hji : j = i := congrArg Prod.fst (show (j, true) = (i, b) from t)
      exact hi false (hji ▸ u)
    · have he := (show (j, true) = (i, b) from t).trans (show (j, false) = (i, b) from u).symm
      cases he
  obtain ⟨a, ha, ta⟩ := extend true
  obtain ⟨b, hb, fb⟩ := extend false
  exact ⟨a, b, ha, hb, sep fun z za zb => z.good i (za ta) (zb fb)⟩

-- At each stage extend a bound for all earlier choices to meet the next dense set.
-- One final bound then belongs to every set by downward closure.
theorem meetRows (x : C) (D : OmegaTwo → C → Prop)
    (dense : ∀ i y, y ≤ x → ∃ z, z ≤ y ∧ D i z)
    (down : ∀ i y z, z ≤ y → D i y → D i z) :
    ∃ z, z ≤ x ∧ ∀ i, D i z := by
  let _ : Nonempty C := ⟨x⟩
  let good (i : OmegaTwo) (f : ∀ j, j < i → C) (y : C) :=
    y ≤ x ∧ (∀ j hj, y ≤ f j hj) ∧ D i y
  let step (i : OmegaTwo) (f : ∀ j, j < i → C) := Classical.epsilon (good i f)
  let wf : WellFounded ((· < ·) : OmegaTwo → OmegaTwo → Prop) := wellFounded_lt
  let g : OmegaTwo → C := wf.fix (C := fun _ => C) step
  have hg (i : OmegaTwo) : good i (fun j _ => g j) (g i) := by
    induction i using wf.induction
    rename_i k ih
    have hm : Antitone (fun j : Set.Iio k => g j.val) := by
      intro a b hab
      rcases lt_or_eq_of_le hab with h | h
      · exact (ih b.val b.property).2.1 a.val h
      · subst b
        exact le_rfl
    obtain ⟨y, hy, hy'⟩ := bound ((mk_subtype_le (· < k)).trans sizeΩ) x
      (fun j : Set.Iio k => g j.val) (fun j => (ih j.val j.property).1) hm
    obtain ⟨z, hz, hD⟩ := dense k y hy
    have eq : g k = step k (fun j _ => g j) := wf.fix_eq (C := fun _ => C) step k
    rw [eq]
    apply Classical.epsilon_spec
    exact ⟨z, hz.trans hy, fun j hj => hz.trans (hy' ⟨j, hj⟩), hD⟩
  have hm : Antitone g := by
    intro i j hij
    rcases lt_or_eq_of_le hij with h | h
    · exact (hg j).2.1 i h
    · subst j
      exact le_rfl
  obtain ⟨z, hz, hz'⟩ := bound sizeΩ x g (fun j => (hg j).1) hm
  exact ⟨z, hz, fun i => down i (g i) z (hz' i) (hg i).2.2⟩

end
end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_316943.main := by
  classical
  let e : C := ⟨∅, by simp, fun _ h => h.elim⟩
  refine ⟨BA C, cba, ⟨⊥, cone e, (pos e).ne⟩, ?_, ?_⟩
  · intro p hp
    obtain ⟨x, hx⟩ := hasCone hp
    obtain ⟨a, b, ha, hb, hd⟩ := splitC x
    refine ⟨cone a, pos a, lt_of_le_not_ge ((monoCone ha).trans hx) ?_⟩
    intro h
    exact (pos b).not_ge (hd (((monoCone hb).trans hx).trans h) le_rfl)
  · intro p hp f hf
    obtain ⟨x, hx⟩ := hasCone hp
    -- Deciding a single value at each row suffices, even without pairwise disjointness.
    let D (i : OmegaTwo) (y : C) := ∃ n, cone y ≤ f i n
    have dense : ∀ i y, y ≤ x → ∃ z, z ≤ y ∧ D i z := by
      intro i y hy
      apply refineRow y (f i)
      rw [(hf i).1]
      exact (monoCone hy).trans hx
    have down : ∀ i y z, z ≤ y → D i y → D i z := by
      rintro i y z hz ⟨n, hn⟩
      exact ⟨n, (monoCone hz).trans hn⟩
    obtain ⟨z, hz, hD⟩ := meetRows x D dense down
    change ∀ i, ∃ n, cone z ≤ f i n at hD
    choose N hN using hD
    refine ⟨fun i => {N i}, cone z, pos z, (monoCone hz).trans hx, ?_⟩
    intro i
    exact (hN i).trans (le_iSup₂_of_le (N i) (Finset.mem_singleton_self _) le_rfl)
