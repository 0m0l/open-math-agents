import OMAStatements.S_mo_349151
import Mathlib

namespace MO349151

universe u

/-- Points of the Cantor cube with at most `n` coordinates equal to `true`. -/
def F (I : Type u) (n : ℕ) : Set (I → Bool) :=
  {x | ∀ T : Finset I, T.card = n + 1 → ∃ i ∈ T, x i = false}

/-- Points whose `true` coordinates lie in a single row. -/
def K (S : Type u) : Set (S × ℕ → Bool) :=
  {x | ∀ a b : S × ℕ, x a = true → x b = true → a.1 = b.1}

/-- The space: a sigma-compact dense subspace of the Cantor cube. -/
def XS (S : Type u) : Set (S × ℕ → Bool) := (⋃ n, F (S × ℕ) n) ∪ K S

/-- The cells. -/
def C (S : Type u) (s : S) : Set (XS S) := {y | ∀ i : ℕ, y.1 (s, i) = true}

theorem isClosed_F (I : Type u) (n : ℕ) : IsClosed (F I n) := by
  have h : F I n = ⋂ (T : Finset I), ⋂ (_ : T.card = n + 1),
      ⋃ i ∈ (T : Set I), {x : I → Bool | x i = false} := by
    ext x
    simp [F]
  rw [h]
  refine isClosed_iInter fun T => isClosed_iInter fun _ => ?_
  refine T.finite_toSet.isClosed_biUnion fun i _ => ?_
  exact isClosed_eq (continuous_apply i) continuous_const

theorem isClosed_K (S : Type u) : IsClosed (K S) := by
  have h : K S = ⋂ (a : S × ℕ), ⋂ (b : S × ℕ),
      {x : S × ℕ → Bool | x a = true → x b = true → a.1 = b.1} := by
    ext x
    simp [K]
  rw [h]
  refine isClosed_iInter fun a => isClosed_iInter fun b => ?_
  have hc : Continuous (fun x : S × ℕ → Bool => (x a, x b)) :=
    (continuous_apply a).prodMk (continuous_apply b)
  exact (isClosed_discrete {p : Bool × Bool | p.1 = true → p.2 = true → a.1 = b.1}).preimage hc

theorem lindelof_XS (S : Type u) : LindelofSpace (XS S) := by
  rw [← isLindelof_iff_lindelofSpace]
  exact (isLindelof_iUnion fun n => (isClosed_F _ n).isCompact.isLindelof).union
    (isClosed_K S).isCompact.isLindelof

theorem mem_XS_of_support {S : Type u} (W : Finset (S × ℕ)) (x : S × ℕ → Bool)
    (h : ∀ i, i ∉ W → x i = false) : x ∈ XS S := by
  refine Or.inl (Set.mem_iUnion.2 ⟨W.card, fun T hT => ?_⟩)
  obtain ⟨i, hiT, hiW⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := W) (t := T) (by omega)
  exact ⟨i, hiT, h i hiW⟩

theorem bool_eq_of_ne_ne : ∀ (p q r : Bool), p ≠ r → q ≠ r → p = q := by decide

theorem antichain_finite {I : Type*} {α : Type*} (n : ℕ) :
    ∀ (A : Set α) (t : α → Finset I) (x : α → I → Bool),
      (∀ a ∈ A, (t a).card ≤ n) →
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∃ i, i ∈ t a ∧ i ∈ t b ∧ x a i ≠ x b i) →
      A.Finite := by
  classical
  induction n with
  | zero =>
    intro A t x hcard hinc
    refine Set.Subsingleton.finite ?_
    intro a ha b hb
    by_contra hab
    obtain ⟨i, hia, -, -⟩ := hinc a ha b hb hab
    have h0 : t a = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 (hcard a ha))
    rw [h0] at hia
    exact absurd hia (Finset.notMem_empty i)
  | succ n ih =>
    intro A t x hcard hinc
    rcases A.eq_empty_or_nonempty with rfl | ⟨a0, ha0⟩
    · exact Set.finite_empty
    · have hsub : A ⊆ {a0} ∪ ⋃ i ∈ (t a0 : Set I), {a ∈ A | i ∈ t a ∧ x a i ≠ x a0 i} := by
        intro a ha
        by_cases h : a = a0
        · exact Or.inl h
        · obtain ⟨i, hia, hi0, hne⟩ := hinc a ha a0 ha0 h
          exact Or.inr (Set.mem_iUnion₂.2 ⟨i, Finset.mem_coe.2 hi0, ha, hia, hne⟩)
      refine Set.Finite.subset ((Set.finite_singleton a0).union ?_) hsub
      refine Set.Finite.biUnion (t a0).finite_toSet fun i _ => ?_
      refine ih {a ∈ A | i ∈ t a ∧ x a i ≠ x a0 i} (fun a => (t a).erase i) x ?_ ?_
      · intro a ha
        have h1 := hcard a ha.1
        rw [Finset.card_erase_of_mem ha.2.1]
        omega
      · intro a ha b hb hab
        obtain ⟨j, hja, hjb, hne⟩ := hinc a ha.1 b hb.1 hab
        have hji : j ≠ i := by
          rintro rfl
          exact hne (bool_eq_of_ne_ne _ _ _ ha.2.2 hb.2.2)
        exact ⟨j, Finset.mem_erase.2 ⟨hji, hja⟩, Finset.mem_erase.2 ⟨hji, hjb⟩, hne⟩

theorem ccc_XS (S : Type u) : OMA.S_mo_349151.CCC (XS S) := by
  intro 𝒰 h𝒰 hdisj
  have key : ∀ U : 𝒰, ∃ (T : Finset (S × ℕ)) (x : S × ℕ → Bool),
      ∀ y : XS S, (∀ i ∈ T, y.1 i = x i) → y ∈ U.1 := by
    intro U
    obtain ⟨hopen, ⟨x, hx⟩⟩ := h𝒰 U.1 U.2
    obtain ⟨V, hV, hVU⟩ := isOpen_induced_iff.1 hopen
    have hxV : x.1 ∈ V := by
      rw [← hVU] at hx
      exact hx
    obtain ⟨T, v, hv, hsub⟩ := isOpen_pi_iff.1 hV x.1 hxV
    refine ⟨T, x.1, fun y hy => ?_⟩
    have hyV : y.1 ∈ V := hsub (Set.mem_pi.2 fun i hi => by
      rw [hy i hi]
      exact (hv i hi).2)
    rw [← hVU]
    exact hyV
  choose T x hTx using key
  have hfin : ∀ n, {U : 𝒰 | (T U).card ≤ n}.Finite := by
    intro n
    refine antichain_finite n _ T x (fun U hU => hU) ?_
    intro U _ V _ hUV
    by_contra hcon0
    have hcon : ∀ i, i ∈ T U → i ∈ T V → x U i = x V i :=
      fun i h1 h2 => by_contra fun h3 => hcon0 ⟨i, h1, h2, h3⟩
    classical
    let z : S × ℕ → Bool := fun i => if i ∈ T U then x U i else if i ∈ T V then x V i else false
    have hz : z ∈ XS S := mem_XS_of_support (T U ∪ T V) z (by
      intro i hi
      simp only [Finset.mem_union, not_or] at hi
      simp [z, hi.1, hi.2])
    have hzU : (⟨z, hz⟩ : XS S) ∈ U.1 := hTx U ⟨z, hz⟩ (by
      intro i hi
      simp [z, hi])
    have hzV : (⟨z, hz⟩ : XS S) ∈ V.1 := hTx V ⟨z, hz⟩ (by
      intro i hi
      by_cases hiU : i ∈ T U
      · simp [z, hiU, hcon i hiU hi]
      · simp [z, hiU, hi])
    have hne : U.1 ≠ V.1 := fun h => hUV (Subtype.ext h)
    have hd : Disjoint U.1 V.1 := hdisj U.2 V.2 hne
    exact Set.disjoint_left.1 hd hzU hzV
  have hcount : (Set.univ : Set 𝒰).Countable :=
    (Set.countable_iUnion fun n => (hfin n).countable).mono
      (fun U _ => Set.mem_iUnion.2 ⟨(T U).card, Nat.le_refl _⟩)
  exact Set.countable_coe_iff.1 (Set.countable_univ_iff.1 hcount)

theorem isGδ_C (S : Type u) (s : S) : IsGδ (C S s) := by
  have h : C S s = ⋂ i : ℕ, {y : XS S | y.1 (s, i) = true} := by
    ext y
    simp [C]
  rw [h]
  refine IsGδ.iInter_of_isOpen fun i => ?_
  have hc : Continuous fun y : XS S => y.1 (s, i) :=
    (continuous_apply (s, i)).comp continuous_subtype_val
  exact (isOpen_discrete {true}).preimage hc

theorem C_witness {S : Type u} (s : S) :
    ∃ y : XS S, y ∈ C S s ∧ ∀ t : S, y ∈ C S t → t = s := by
  classical
  have hK : (fun b : S × ℕ => decide (b.1 = s)) ∈ XS S := by
    refine Or.inr ?_
    intro a b ha hb
    simp only [decide_eq_true_eq] at ha hb
    rw [ha, hb]
  refine ⟨⟨_, hK⟩, ?_, ?_⟩
  · intro i
    simp
  · intro t ht
    have h0 := ht 0
    simpa using h0

theorem C_disjoint {S : Type u} {s t : S} (y : XS S) (hs : y ∈ C S s) (ht : y ∈ C S t) :
    s = t := by
  rcases y.2 with h | h
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 h
    exfalso
    obtain ⟨i, hi, hfalse⟩ := hn
      ((Finset.range (n + 1)).map ⟨fun k => (s, k), fun a b hab => (Prod.mk.inj hab).2⟩)
      (by simp)
    obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 hi
    exact absurd ((hs k).symm.trans hfalse) (by decide)
  · exact h (s, 0) (t, 0) (hs 0) (ht 0)

end MO349151

theorem OMA.solution : type_of% @OMA.S_mo_349151.main := by
  intro κ
  refine ⟨↥(MO349151.XS (Set κ.out)), inferInstance, MO349151.lindelof_XS _, inferInstance,
    MO349151.ccc_XS _, Set.range (MO349151.C (Set κ.out)), ?_, ?_, ?_⟩
  · rintro U ⟨s, rfl⟩
    refine ⟨TopologicalSpace.isOpen_generateFrom_of_mem (MO349151.isGδ_C _ s), ?_⟩
    obtain ⟨y, hy, -⟩ := MO349151.C_witness s
    exact ⟨y, hy⟩
  · rintro U ⟨s, rfl⟩ V ⟨t, rfl⟩ hne
    show Disjoint (MO349151.C _ s) (MO349151.C _ t)
    refine Set.disjoint_left.2 fun y hs ht => hne ?_
    exact congrArg _ (MO349151.C_disjoint y hs ht)
  · have hinj : Function.Injective (MO349151.C (Set κ.out)) := by
      intro s t hst
      obtain ⟨y, hy, huniq⟩ := MO349151.C_witness s
      exact (huniq t (hst ▸ hy)).symm
    rw [Cardinal.mk_range_eq _ hinj, Cardinal.mk_set, Cardinal.mk_out]
    exact Cardinal.cantor κ

