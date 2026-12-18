import OMAStatements.S_mo_412330
import Mathlib.Tactic
import Mathlib.Topology.NoetherianSpace
import Mathlib.Data.Finset.Order

open TopologicalSpace

theorem W30_p1 {I : Type*} [Preorder I] [IsDirected I (· ≤ ·)]
    (M : I → Type*) [∀ i, Zero (M i)]
    (ψ : ∀ {i j : I}, i ≤ j → M i → M j)
    (hcomp : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) (v : M i),
          ψ (hij.trans hjk) v = ψ hjk (ψ hij v))
    (hzero : ∀ {i j : I} (hij : i ≤ j), ψ hij 0 = 0)
    (i : I) (G : Finset (M i))
    (hG : ∀ {j : I} (hij : i ≤ j), (∀ g ∈ G, ψ hij g = 0) → ∀ v : M i, ψ hij v = 0)
    (hv : ∀ v : M i, ∃ j : I, ∃ hij : i ≤ j, ψ hij v = 0) :
    ∃ j : I, ∃ hij : i ≤ j, ∀ v : M i, ψ hij v = 0 := by
  classical
  choose jv hjv hψ using hv
  haveI : Nonempty I := ⟨i⟩
  obtain ⟨j, hj⟩ := Finset.exists_le (insert i (G.image jv))
  have hij : i ≤ j := hj i (Finset.mem_insert_self _ _)
  refine ⟨j, hij, hG hij ?_⟩
  intro g hg
  have h1 : jv g ≤ j := hj _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hg))
  have := hcomp (hjv g) h1 g
  rw [hψ, hzero] at this
  exact this

theorem W30_p2 {X : Type*} [TopologicalSpace X] [NoetherianSpace X]
    {I : Type*} [Preorder I] [IsDirected I (· ≤ ·)]
    (F : I → X → Type*) [∀ i x, Zero (F i x)]
    (φ : ∀ {i j : I}, i ≤ j → ∀ x : X, F i x → F j x)
    (hgen : ∀ Z : Set X, IsClosed Z → IsIrreducible Z → ∃ η ∈ Z, closure ({η} : Set X) = Z)
    (hcomp : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) (x : X) (v : F i x),
          φ (hij.trans hjk) x v = φ hjk x (φ hij x v))
    (hzero : ∀ {i j : I} (hij : i ≤ j) (x : X), φ hij x 0 = 0)
    (hfg : ∀ (i : I) (x : X), ∃ G : Finset (F i x),
          ∀ {j : I} (hij : i ≤ j), (∀ g ∈ G, φ hij x g = 0) → ∀ v : F i x, φ hij x v = 0)
    (hspread : ∀ {i j : I} (hij : i ≤ j) (Z : Set X) (η : X),
          IsClosed Z → IsIrreducible Z → η ∈ Z → closure ({η} : Set X) = Z →
          (∀ v : F i η, φ hij η v = 0) →
          ∃ U : Set X, IsOpen U ∧ η ∈ U ∧ ∀ x ∈ Z ∩ U, ∀ v : F i x, φ hij x v = 0)
    (hvan : ∀ (x : X) (i : I) (v : F i x), ∃ j : I, ∃ hij : i ≤ j, φ hij x v = 0)
    (i : I) : ∃ j : I, ∃ hij : i ≤ j, ∀ (x : X) (v : F i x), φ hij x v = 0 := by
  let Good : Set X → Prop := fun S =>
    ∃ j : I, ∃ hij : i ≤ j, ∀ x ∈ S, ∀ v : F i x, φ hij x v = 0
  have good_union : ∀ A B, Good A → Good B → Good (A ∪ B) := by
    rintro A B ⟨j₁, h₁, hA⟩ ⟨j₂, h₂, hB⟩
    obtain ⟨j, hj₁, hj₂⟩ := exists_ge_ge j₁ j₂
    refine ⟨j, h₁.trans hj₁, ?_⟩
    rintro x (hx | hx) v
    · have := hcomp h₁ hj₁ x v
      rw [hA x hx v, hzero] at this
      exact this
    · have := hcomp h₂ hj₂ x v
      rw [hB x hx v, hzero] at this
      exact this
  have good_mono : ∀ A B, A ⊆ B → Good B → Good A := by
    rintro A B hAB ⟨j, hij, hB⟩
    exact ⟨j, hij, fun x hx v => hB x (hAB hx) v⟩
  have key : ∀ Z : Closeds X, Good (Z : Set X) := by
    intro Z
    apply WellFounded.induction (wellFounded_lt (α := Closeds X))
      (C := fun Z : Closeds X => Good (Z : Set X))
    intro Z IH
    by_cases hne : (Z : Set X).Nonempty
    swap
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      show Good (Z : Set X)
      rw [hne]
      exact ⟨i, le_rfl, fun x hx => absurd hx (Set.notMem_empty x)⟩
    by_cases hpre : IsPreirreducible (Z : Set X)
    · have hirr : IsIrreducible (Z : Set X) := ⟨hne, hpre⟩
      obtain ⟨η, hηZ, hcl⟩ := hgen Z Z.isClosed hirr
      obtain ⟨G, hG⟩ := hfg i η
      obtain ⟨j₀, h₀, hj₀⟩ := W30_p1 (fun j => F j η) (fun {i j} hij v => φ hij η v)
        (fun hij hjk v => hcomp hij hjk η v) (fun hij => hzero hij η) i G
        (fun hij hg => hG hij hg) (fun v => hvan η i v)
      obtain ⟨U, hU, hηU, hZU⟩ := hspread h₀ Z η Z.isClosed hirr hηZ hcl hj₀
      have hgoodZU : Good ((Z : Set X) ∩ U) := ⟨j₀, h₀, hZU⟩
      let Z' : Closeds X := ⟨(Z : Set X) \ U, Z.isClosed.sdiff hU⟩
      have hlt : Z' < Z := by
        refine lt_of_le_of_ne ?_ ?_
        · intro x hx; exact hx.1
        · intro h
          have : η ∈ (Z' : Set X) := by rw [h]; exact hηZ
          exact this.2 hηU
      have hgoodZ' := IH Z' hlt
      refine good_mono _ _ ?_ (good_union _ _ hgoodZU hgoodZ')
      intro x hx
      by_cases hxU : x ∈ U
      · exact Or.inl ⟨hx, hxU⟩
      · exact Or.inr ⟨hx, hxU⟩
    · rw [isPreirreducible_iff_isClosed_union_isClosed] at hpre
      push_neg at hpre
      obtain ⟨z₁, z₂, hz₁, hz₂, hsub, hn₁, hn₂⟩ := hpre
      let Z₁ : Closeds X := ⟨(Z : Set X) ∩ z₁, Z.isClosed.inter hz₁⟩
      let Z₂ : Closeds X := ⟨(Z : Set X) ∩ z₂, Z.isClosed.inter hz₂⟩
      have hl1 : Z₁ < Z := by
        refine lt_of_le_of_ne (fun x hx => hx.1) ?_
        intro h; apply hn₁; intro x hx
        have : x ∈ (Z₁ : Set X) := by rw [h]; exact hx
        exact this.2
      have hl2 : Z₂ < Z := by
        refine lt_of_le_of_ne (fun x hx => hx.1) ?_
        intro h; apply hn₂; intro x hx
        have : x ∈ (Z₂ : Set X) := by rw [h]; exact hx
        exact this.2
      refine good_mono _ _ ?_ (good_union _ _ (IH Z₁ hl1) (IH Z₂ hl2))
      intro x hx
      rcases hsub hx with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
  obtain ⟨j, hij, h⟩ := key ⊤
  exact ⟨j, hij, fun x v => h x (by simp) v⟩

def W30top : TopologicalSpace Bool where
  IsOpen s := false ∈ s → s = Set.univ
  isOpen_univ := fun _ => rfl
  isOpen_inter s t hs ht := fun h => by rw [hs h.1, ht h.2, Set.univ_inter]
  isOpen_sUnion S hS := fun h => by
    obtain ⟨s, hsS, hs⟩ := h
    apply Set.eq_univ_of_univ_subset
    rw [← hS s hsS hs]
    exact Set.subset_sUnion_of_mem hsS

theorem W30_isOpen (s : Set Bool) : @IsOpen Bool W30top s ↔ (false ∈ s → s = Set.univ) :=
  Iff.rfl

theorem W30_isClosed (s : Set Bool) : @IsClosed Bool W30top s ↔ (false ∉ s → s = ∅) := by
  letI := W30top
  rw [← isOpen_compl_iff, W30_isOpen]
  constructor
  · intro h hf
    have := h hf
    rw [Set.compl_eq_univ_diff] at this
    ext x; constructor
    · intro hx
      have : x ∈ sᶜ := by rw [h hf]; trivial
      exact absurd hx this
    · intro hx; exact absurd hx (Set.notMem_empty x)
  · intro h hf
    rw [h hf, Set.compl_empty]

theorem W30_clos_true : @closure Bool W30top {true} = Set.univ := by
  letI := W30top
  apply Set.eq_univ_of_forall
  intro x
  rw [mem_closure_iff]
  intro o ho hxo
  refine ⟨true, ?_, rfl⟩
  cases x
  · rw [(W30_isOpen o).1 ho hxo]; trivial
  · exact hxo

theorem W30_closed_false : @IsClosed Bool W30top {false} := by
  rw [W30_isClosed]
  intro h; exact absurd rfl h

theorem W30_clos_false : @closure Bool W30top {false} = {false} := by
  letI := W30top
  exact W30_closed_false.closure_eq

theorem W30_p3 : ∃ (X : Type) (_ : TopologicalSpace X) (_ : NoetherianSpace X)
        (I : Type) (_ : Preorder I) (_ : IsDirected I (· ≤ ·))
        (F : I → X → Type) (_ : ∀ i x, Zero (F i x))
        (φ : ∀ {i j : I}, i ≤ j → ∀ x : X, F i x → F j x),
        (∀ Z : Set X, IsClosed Z → IsIrreducible Z → ∃ η ∈ Z, closure ({η} : Set X) = Z) ∧
        (∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) (x : X) (v : F i x),
          φ (hij.trans hjk) x v = φ hjk x (φ hij x v)) ∧
        (∀ {i j : I} (hij : i ≤ j) (x : X), φ hij x 0 = 0) ∧
        (∀ (i : I) (x : X), ∃ G : Finset (F i x),
          ∀ {j : I} (hij : i ≤ j), (∀ g ∈ G, φ hij x g = 0) → ∀ v : F i x, φ hij x v = 0) ∧
        (∀ {i j : I} (hij : i ≤ j) (Z : Set X) (η : X),
          IsClosed Z → IsIrreducible Z → η ∈ Z → closure ({η} : Set X) = Z →
          (∀ v : F i η, φ hij η v = 0) →
          ∃ U : Set X, IsOpen U ∧ η ∈ U ∧ ∀ x ∈ Z ∩ U, ∀ v : F i x, φ hij x v = 0) ∧
        (∀ x : X, IsClosed ({x} : Set X) → ∀ (i : I) (v : F i x), v = 0) ∧
        (∃ (η : X) (i : I) (v : F i η), ∀ (j : I) (hij : i ≤ j), φ hij η v ≠ 0) := by
  letI : TopologicalSpace Bool := W30top
  refine ⟨Bool, W30top, inferInstance, Unit, inferInstance, inferInstance,
    (fun _ x => {n : ℕ // x = false → n = 0}), (fun _ _ => ⟨⟨0, fun _ => rfl⟩⟩),
    (fun _ _ v => v), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Z hZc hZi
    have hfZ : false ∈ Z := by
      by_contra hf
      rw [W30_isClosed] at hZc
      have := hZi.nonempty
      rw [hZc hf] at this
      exact Set.not_nonempty_empty this
    by_cases ht : true ∈ Z
    · refine ⟨true, ht, ?_⟩
      rw [W30_clos_true]
      symm
      apply Set.eq_univ_of_forall
      intro x; cases x
      · exact hfZ
      · exact ht
    · refine ⟨false, hfZ, ?_⟩
      rw [W30_clos_false]
      ext x; cases x
      · simp [hfZ]
      · simp [ht]
  · intros; rfl
  · intros; rfl
  · intro i x
    cases x
    · refine ⟨∅, fun _ _ v => Subtype.ext (v.2 rfl)⟩
    · refine ⟨{⟨1, fun h => absurd h (by decide)⟩}, ?_⟩
      intro j hij hg
      exfalso
      have := congrArg Subtype.val (hg _ (Finset.mem_singleton_self _))
      exact Nat.one_ne_zero this
  · intro i j hij Z η hZc hZi hηZ hcl hv
    cases η
    · refine ⟨Set.univ, isOpen_univ, trivial, ?_⟩
      intro x hx v
      rw [← hcl, W30_clos_false] at hx
      have hx' : x = false := hx.1
      subst hx'
      exact Subtype.ext (v.2 rfl)
    · exfalso
      have := congrArg Subtype.val (hv ⟨1, fun h => absurd h (by decide)⟩)
      exact Nat.one_ne_zero this
  · intro x hx i v
    cases x
    · exact Subtype.ext (v.2 rfl)
    · exfalso
      rw [W30_isClosed] at hx
      have := hx (by simp)
      have h2 : true ∈ ({true} : Set Bool) := rfl
      rw [this] at h2
      exact h2
  · refine ⟨true, (), ⟨1, fun h => absurd h (by decide)⟩, ?_⟩
    intro j hij h
    have := congrArg Subtype.val h
    exact Nat.one_ne_zero this

theorem OMA.solution : type_of% @OMA.S_mo_412330.main := by
  refine ⟨?_, ?_, W30_p3⟩
  · intro I _ _ M _ ψ hcomp hzero i G hG hv
    exact W30_p1 M ψ hcomp hzero i G hG hv
  · intro X _ _ I _ _ F _ φ hgen hcomp hzero hfg hspread hvan i
    exact W30_p2 F φ hgen hcomp hzero hfg hspread hvan i
