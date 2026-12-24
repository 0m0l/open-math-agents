import OMAStatements.S_mo_357695
import Mathlib

-- Problem: Selecting an almost disjoint family in a given family of sets
-- Statement: statements/mo-357695.lean (declaration OMA.S_mo_357695.main)
-- Credit: @mjkang-estrella

namespace OMA.S_mo_357695

open Set
open scoped Cardinal

universe u

private theorem mk_branches : #(ℕ → Bool) = 𝔠 := by
  simp only [Cardinal.mk_arrow, Cardinal.lift_uzero, Cardinal.mk_bool, Cardinal.mk_nat,
    Cardinal.two_power_aleph0]

-- Two branches of the binary tree share only prefixes before their first disagreement.
private theorem branch_templates (s : Set ℕ) (hs : s.Infinite) :
    ∃ S : (ℕ → Bool) → Set ℕ,
      (∀ x, (S x).Infinite ∧ S x ⊆ s) ∧ Pairwise (fun x y => (S x ∩ S y).Finite) := by
  classical
  let code : List Bool ↪ s := (Encodable.encode' (List Bool)).trans (hs.natEmbedding s)
  let initialSegment (x : ℕ → Bool) (n : ℕ) : List Bool := List.ofFn (fun i : Fin n => x i)
  let branch (x : ℕ → Bool) (n : ℕ) : ℕ := (code (initialSegment x n)).val
  have prefix_length (x : ℕ → Bool) (n : ℕ) : (initialSegment x n).length = n :=
    List.length_ofFn
  have prefix_eq {x y : ℕ → Bool} {m n : ℕ} (h : branch x m = branch y n) :
      initialSegment x m = initialSegment y n :=
    code.injective (Subtype.ext h)
  have same_length {x y : ℕ → Bool} {m n : ℕ} (h : branch x m = branch y n) : m = n := by
    simpa only [prefix_length] using congrArg List.length (prefix_eq h)
  refine ⟨fun x => range (branch x), ?_, ?_⟩
  · intro x
    refine ⟨infinite_range_of_injective (fun _ _ h => same_length h), ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (code (initialSegment x n)).property
  · intro x y hxy
    have hdiff : ∃ k, x k ≠ y k := by
      by_contra! heq
      exact hxy (funext heq)
    obtain ⟨k, hk⟩ := hdiff
    apply ((finite_Iic k).image (branch x)).subset
    rintro _ ⟨⟨m, rfl⟩, ⟨n, hn⟩⟩
    have hmn : m = n := same_length hn.symm
    subst n
    refine ⟨m, ?_, rfl⟩
    change m ≤ k
    by_contra! hlt
    have hget := congrArg (fun xs : List Bool => xs[k]?) (prefix_eq hn.symm)
    exact hk (by simpa [initialSegment, List.getElem?_ofFn, hlt] using hget)

private theorem mk_iUnion_le_bound {ι J : Type u} {μ : Cardinal.{u}}
    (hμ : ℵ₀ ≤ μ) (hι : #ι ≤ μ) (B : ι → Set J) (hB : ∀ i, #(B i) ≤ μ) :
    #(⋃ i, B i) ≤ μ :=
  calc
    _ ≤ #ι * ⨆ i, #(B i) := Cardinal.mk_iUnion_le B
    _ ≤ μ * μ := mul_le_mul' hι (ciSup_le' hB)
    _ = μ := Cardinal.mul_eq_self hμ

-- At each step, both the forbidden set and the set of earlier choices have size at most μ.
private theorem injective_choice_avoiding {ι J : Type u} [LinearOrder ι] [WellFoundedLT ι]
    {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hι : #ι ≤ μ) (good forbidden : ι → Set J)
    (hgood : ∀ i, μ < #(good i)) (hforbidden : ∀ i, #(forbidden i) ≤ μ) :
    ∃ pick : ι → J, (∀ i, pick i ∈ good i ∧ pick i ∉ forbidden i) ∧
      Function.Injective pick := by
  classical
  have step_exists (i : ι) (prev : {k : ι // k < i} → J) :
      ∃ j, j ∈ good i ∧ j ∉ forbidden i ∪ range prev := by
    have hprev : #(range prev) ≤ μ :=
      Cardinal.mk_range_le.trans ((Cardinal.mk_set_le _).trans hι)
    have havoid : #(forbidden i ∪ range prev : Set J) ≤ μ := by
      calc
        _ ≤ #(forbidden i) + #(range prev) := Cardinal.mk_union_le _ _
        _ ≤ μ + μ := add_le_add (hforbidden i) hprev
        _ = μ := Cardinal.add_eq_self hμ
    by_contra! h
    exact (hgood i).not_ge ((Cardinal.mk_le_mk_of_subset h).trans havoid)
  let chooseNext (i : ι) (prev : ∀ k, k < i → J) : J :=
    Classical.choose (step_exists i (fun k => prev k.1 k.2))
  let pick : ι → J := wellFounded_lt.fix chooseNext
  have hpick (i : ι) : pick i ∈ good i ∧
      pick i ∉ forbidden i ∪ range (fun k : {k : ι // k < i} => pick k.1) := by
    have hfix : pick i = chooseNext i (fun k _ => pick k) := WellFounded.fix_eq _ _ _
    rw [hfix]
    exact Classical.choose_spec (step_exists i (fun k => pick k.1))
  refine ⟨pick, fun i => ⟨(hpick i).1, fun h => (hpick i).2 (Or.inl h)⟩, ?_⟩
  intro i k heq
  rcases lt_trichotomy i k with hik | hik | hki
  · exact False.elim ((hpick k).2 (Or.inr ⟨⟨i, hik⟩, heq⟩))
  · exact hik
  · exact False.elim ((hpick i).2 (Or.inr ⟨⟨k, hki⟩, heq.symm⟩))

private theorem refine_below_continuum (ι : Type u) (hι : #ι < 𝔠) (X : ι → Set ℕ)
    (hX : ∀ i, (X i).Infinite) :
    ∃ A : ι → Set ℕ, (∀ i, (A i).Infinite ∧ A i ⊆ X i) ∧
      Pairwise (fun i k => (A i ∩ A k).Finite) := by
  classical
  obtain ⟨_, _⟩ := exists_wellFoundedLT ι
  let μ : Cardinal.{u} := max #ι ℵ₀
  have hμ : ℵ₀ ≤ μ := le_max_right _ _
  have hιμ : #ι ≤ μ := le_max_left _ _
  have hμc : μ < 𝔠 := max_lt hι Cardinal.aleph0_lt_continuum
  let J := ULift.{u} (ℕ → Bool)
  have hJ : #J = 𝔠 := by simp [J]
  choose T hT hTpair using fun i => branch_templates (X i) (hX i)
  let S (i : ι) (j : J) := T i j.down
  let good (a i : ι) : Set J := {j | (S a j ∩ X i).Infinite}
  let candidates (i : ι) : Set ι := {a | μ < #(good a i)}
  have hnonempty (i : ι) : (candidates i).Nonempty := by
    refine ⟨i, ?_⟩
    have hself : good i i = univ := eq_univ_of_forall fun j => by
      change (S i j ∩ X i).Infinite
      rw [inter_eq_left.mpr (hT i j.down).2]
      exact (hT i j.down).1
    change μ < #(good i i)
    rwa [hself, Cardinal.mk_univ, hJ]
  let anchor (i : ι) := (wellFounded_lt (α := ι)).min (candidates i) (hnonempty i)
  have hbig (i : ι) : μ < #(good (anchor i) i) :=
    wellFounded_lt.min_mem (candidates i) (hnonempty i)
  let forbidden (a : ι) : Set J := ⋃ i, if a < anchor i then good a i else ∅
  have hforbidden (a : ι) : #(forbidden a) ≤ μ := by
    apply mk_iUnion_le_bound hμ hιμ
    intro i
    split_ifs with hai
    · exact not_lt.mp (WellFounded.notMem_of_lt_min (wf := wellFounded_lt)
        (s := candidates i) (hs := hnonempty i) hai)
    · simp
  obtain ⟨pick, hpick, hinj⟩ :=
    injective_choice_avoiding hμ hιμ (fun i => good (anchor i) i)
      (fun i => forbidden (anchor i)) hbig (fun i => hforbidden (anchor i))
  let A (i : ι) := S (anchor i) (pick i) ∩ X i
  have hordered {i k : ι} (hik : anchor i < anchor k) : (A i ∩ A k).Finite := by
    have hnot : pick i ∉ good (anchor i) k := by
      intro hmem
      apply (hpick i).2
      exact mem_iUnion.mpr ⟨k, by simpa only [if_pos hik] using hmem⟩
    have hfin : (S (anchor i) (pick i) ∩ X k).Finite := not_infinite.mp hnot
    exact hfin.subset fun _ h => ⟨h.1.1, h.2.2⟩
  refine ⟨A, fun i => ⟨(hpick i).1, inter_subset_right⟩, ?_⟩
  intro i k hik
  rcases lt_trichotomy (anchor i) (anchor k) with hlt | heq | hgt
  · exact hordered hlt
  · have hp : (pick i).down ≠ (pick k).down := fun h =>
      hinj.ne hik (ULift.ext _ _ h)
    have hfin := hTpair (anchor i) hp
    apply hfin.subset
    intro n hn
    have hi : n ∈ S (anchor i) (pick i) := hn.1.1
    have hk : n ∈ S (anchor k) (pick k) := hn.2.1
    exact ⟨hi, heq.symm ▸ hk⟩
  · simpa only [inter_comm] using hordered hgt

private abbrev InfiniteSubsets := {s : Set ℕ // s.Infinite}

private theorem mk_infiniteSubsets : #InfiniteSubsets = 𝔠 := by
  obtain ⟨S, hS, hpair⟩ := branch_templates univ infinite_univ
  let toInfinite (x : ℕ → Bool) : InfiniteSubsets := ⟨S x, (hS x).1⟩
  have hinj : Function.Injective toInfinite := by
    intro x y h
    by_contra hxy
    have heq : S x = S y := congrArg Subtype.val h
    apply (hS x).1
    simpa only [← heq, inter_self] using hpair hxy
  apply le_antisymm
  · exact (Cardinal.mk_le_of_injective Subtype.val_injective).trans_eq Cardinal.mk_set_nat
  · exact mk_branches ▸ Cardinal.mk_le_of_injective hinj

private theorem no_all_refinement :
    ¬ HasRefinement (fun s : ULift.{u} InfiniteSubsets => s.down.val) := by
  rintro ⟨A, hA, hpair⟩
  let root : ULift.{u} InfiniteSubsets := ⟨⟨univ, infinite_univ⟩⟩
  obtain ⟨p, hp⟩ := (hA root).1.nonempty
  let tail : ULift.{u} InfiniteSubsets :=
    ⟨⟨A root \ {p}, (hA root).1.sdiff (finite_singleton p)⟩⟩
  have hsub : A tail ⊆ A root := (hA tail).2.trans sdiff_subset
  have hne : A tail ≠ A root := by
    intro heq
    have hmem : p ∈ A tail := heq ▸ hp
    have hremoved : p ∈ A root \ {p} := (hA tail).2 hmem
    exact hremoved.2 (mem_singleton p)
  have hfin := hpair (mem_range_self tail) (mem_range_self root) hne
  exact (hA tail).1 (by simpa only [inter_eq_left.mpr hsub] using hfin)

private theorem greatest_refinement_bound :
    IsGreatest {b : Cardinal.{u} | RefinementBound b} 𝔠 := by
  constructor
  · change RefinementBound 𝔠
    intro ι hι X hX
    obtain ⟨A, hA, hpair⟩ := refine_below_continuum ι hι X hX
    refine ⟨A, hA, ?_⟩
    rintro s ⟨i, rfl⟩ t ⟨j, rfl⟩ hne
    exact hpair (fun h : i = j => hne (congrArg A h))
  · intro b hb
    change RefinementBound b at hb
    by_contra! h
    have hcard : #(ULift.{u} InfiniteSubsets) = 𝔠 := by simp [mk_infiniteSubsets]
    exact no_all_refinement (hb (ULift.{u} InfiniteSubsets) (hcard ▸ h)
      (fun s => s.down.val) (fun s => s.down.property))

end OMA.S_mo_357695

theorem OMA.solution : type_of% @OMA.S_mo_357695.main :=
  ⟨OMA.S_mo_357695.greatest_refinement_bound, OMA.S_mo_357695.refine_below_continuum⟩
