import OMAReductions.R_mo_514705_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Canonical minimal-counterexample and small-universe sub-reduction for the degree-zero
union-closed step mo-514705.R1.H2.R1.H1.

By inserting the empty set, quotienting active coordinates by identical incidence columns,
eliminating singleton and two-element quotient members via the Sarvate-Renaud injection, and
applying strong induction over family cardinality by erasing a minimum-size nonempty member,
every counterexample reduces to an odd-cardinality point-separating family containing both
the empty set and the full ground set, with all nonempty members of size at least three:

* H1 handles all normalized point-separating ground sets of size at most eight (Poonen).
* H2 establishes the Roberts-Simpson structural lower bound 2 * m - 1 <= r on minimal
  point-separating odd-cardinality families of size 2 * r + 1.
* H3 establishes the local triple-trace obstruction: every three-element member in a
  counterexample admits at least three disjoint members with selective one-point extensions.
* H4 is the remaining open core for m >= 9 and family size 2 * r + 1 >= 4 * m - 1 >= 35.
-/

namespace OMA.R_mo_514705_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ (m : ℕ) (F : Finset (Finset (Fin m))),
    0 < m → m ≤ 8 → ∅ ∈ F → Finset.univ ∈ F →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) →
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card

def H2 : Prop :=
  ∀ (m r : ℕ) (F : Finset (Finset (Fin m))),
    8 < m → ∅ ∈ F → Finset.univ ∈ F →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    Function.Injective (fun i : Fin m => F.filter (i ∈ ·)) →
    F.card = 2 * r + 1 →
    (∀ i : Fin m, (F.filter (i ∈ ·)).card ≤ r) →
    (∃ i : Fin m, (F.filter (i ∈ ·)).card = r) →
    (∀ G : Finset (Finset (Fin m)), G ⊆ F → G.card < F.card → ∅ ∈ G → G ≠ {∅} →
      (∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G) →
      ∃ i : Fin m, G.card ≤ 2 * (G.filter (i ∈ ·)).card) →
    2 * m - 1 ≤ r

def H3 : Prop :=
  ∀ (m : ℕ) (F : Finset (Finset (Fin m))) (S : Finset (Fin m)),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    S ∈ F → S.card = 3 →
    (∀ i ∈ S, 2 * (F.filter (i ∈ ·)).card < F.card) →
    3 ≤ (F.filter (fun B =>
      Disjoint B S ∧ (∃ a ∈ S, insert a B ∈ F) ∧ (∃ c ∈ S, insert c B ∉ F))).card

def H4 : Prop :=
  ∀ (m r : ℕ) (F : Finset (Finset (Fin m))),
    9 ≤ m → 2 * m - 1 ≤ r →
    ∅ ∈ F → Finset.univ ∈ F →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) →
    Function.Injective (fun i : Fin m => F.filter (i ∈ ·)) →
    F.card = 2 * r + 1 →
    (∀ S ∈ F, S.card = 3 →
      3 ≤ (F.filter (fun B =>
        Disjoint B S ∧ (∃ a ∈ S, insert a B ∈ F) ∧ (∃ c ∈ S, insert c B ∉ F))).card) →
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card

section Helpers

private lemma biUnion_mem {α : Type*} [DecidableEq α] {F B : Finset (Finset α)}
    (huc : ∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F) (hsub : B ⊆ F) (hne : B.Nonempty) :
    B.biUnion id ∈ F := by
  classical
  induction B using Finset.induction_on with
  | empty => simp at hne
  | @insert X B _ ih =>
    have hXF : X ∈ F := hsub (Finset.mem_insert_self X B)
    by_cases hBne : B.Nonempty
    · rw [Finset.biUnion_insert]
      exact huc X hXF (B.biUnion id) (ih (fun Y hY => hsub (Finset.mem_insert_of_mem hY)) hBne)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hBne]
      simpa using hXF

private lemma small_member {m : ℕ} (F : Finset (Finset (Fin m)))
    (huc : ∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F) (a b : Fin m)
    (hpair : ({a, b} : Finset (Fin m)) ∈ F) :
    ∃ i : Fin m, F.card ≤ 2 * (F.filter (i ∈ ·)).card := by
  let A := F.filter (a ∈ ·)
  let B := F.filter (b ∈ ·)
  let none := F \ (A ∪ B)
  have hfrom {X : Finset (Fin m)} (hX : X ∈ none) : X ∈ F ∧ a ∉ X ∧ b ∉ X := by
    have h := Finset.mem_sdiff.mp hX
    simpa [A, B, h.1] using h
  have hinj : none.card ≤ (A ∩ B).card := by
    apply Finset.card_le_card_of_injOn (fun X => X ∪ {a, b})
    · intro X hX
      obtain ⟨hXF, _, _⟩ := hfrom hX
      have hu := huc X hXF {a, b} hpair
      exact Finset.mem_coe.mpr (Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨hu, by simp⟩, Finset.mem_filter.mpr ⟨hu, by simp⟩⟩)
    · intro X hX Y hY heq
      have hx := hfrom hX
      have hy := hfrom hY
      ext i
      by_cases hia : i = a
      · simp [hia, hx.2.1, hy.2.1]
      by_cases hib : i = b
      · simp [hib, hx.2.2, hy.2.2]
      simpa [hia, hib] using Finset.ext_iff.mp heq i
  have hsub : A ∪ B ⊆ F :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hpart := Finset.card_sdiff_add_card_eq_card hsub
  have hover := Finset.card_union_add_card_inter A B
  change none.card + (A ∪ B).card = F.card at hpart
  by_cases ha : F.card ≤ 2 * A.card
  · exact ⟨a, ha⟩
  · exact ⟨b, by change F.card ≤ 2 * B.card; omega⟩

private lemma normalize_empty {n : ℕ} (F : Finset (Finset (Fin n)))
    (hempty : ∅ ∈ F) (hnt : F ≠ {∅}) (huc : ∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F)
    (go : ∀ m : ℕ, 0 < m → ∀ B : Finset (Finset (Fin m)),
      B.card = F.card → ∅ ∈ B → Finset.univ ∈ B → B ≠ {∅} →
      (∀ X ∈ B, ∀ Y ∈ B, X ∪ Y ∈ B) →
      Function.Injective (fun i : Fin m => B.filter (i ∈ ·)) →
      ∃ i : Fin m, B.card ≤ 2 * (B.filter (i ∈ ·)).card) :
    ∃ i : Fin n, F.card ≤ 2 * (F.filter (i ∈ ·)).card := by
  classical
  have hsome : ∃ S ∈ F, S.Nonempty := by
    by_contra hno
    apply hnt
    ext X
    simp only [Finset.mem_singleton]
    refine ⟨fun hX => ?_, fun hX => hX ▸ hempty⟩
    rw [← Finset.not_nonempty_iff_eq_empty]
    exact fun hne => hno ⟨X, hX, hne⟩
  let T := F.biUnion id
  let col (i : Fin n) := F.filter (i ∈ ·)
  let P := T.image col
  let m := P.card
  let e : Fin m ≃ ↥P := (Fintype.equivFinOfCardEq (by simp [m])).symm
  have hrep (i : Fin m) : ∃ a ∈ T, col a = (e i).val := Finset.mem_image.mp (e i).property
  choose f fmem feq using hrep
  have hsame (i : Fin m) (a : Fin n) (h : col a = (e i).val)
      (X : Finset (Fin n)) (hX : X ∈ F) : a ∈ X ↔ f i ∈ X := by
    have ht : X ∈ col a ↔ X ∈ col (f i) := by rw [h, feq]
    simpa [col, hX] using ht
  let pull (X : Finset (Fin n)) : Finset (Fin m) :=
    Finset.univ.filter (fun i : Fin m => f i ∈ X)
  let B : Finset (Finset (Fin m)) := F.image pull
  have hpmem (X : Finset (Fin n)) (i : Fin m) : i ∈ pull X ↔ f i ∈ X := by simp [pull]
  have hsubT (X : Finset (Fin n)) (hX : X ∈ F) : X ⊆ T :=
    fun _ ha => Finset.mem_biUnion.mpr ⟨X, hX, ha⟩
  have hinj : Set.InjOn pull (F : Set (Finset (Fin n))) := by
    intro X hX Y hY heq
    ext a
    by_cases ha : a ∈ T
    · let p : ↥P := ⟨col a, Finset.mem_image_of_mem _ ha⟩
      let i := e.symm p
      have h : col a = (e i).val := by simp [i, p]
      rw [hsame i a h X hX, hsame i a h Y hY, ← hpmem X, ← hpmem Y, heq]
    · have hnx : a ∉ X := fun h => ha (hsubT X hX h)
      have hny : a ∉ Y := fun h => ha (hsubT Y hY h)
      simp [hnx, hny]
  have hBcard : B.card = F.card := Finset.card_image_of_injOn hinj
  have hBempty : ∅ ∈ B := by
    refine Finset.mem_image.mpr ⟨∅, hempty, ?_⟩
    ext i
    simp [pull]
  have hBuc : ∀ U ∈ B, ∀ V ∈ B, U ∪ V ∈ B := by
    intro U hU V hV
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hV
    refine Finset.mem_image.mpr ⟨X ∪ Y, huc X hX Y hY, ?_⟩
    ext i
    simp [pull]
  have hBact : ∀ i : Fin m, ∃ U ∈ B, i ∈ U := by
    intro i
    obtain ⟨X, hX, hi⟩ := Finset.mem_biUnion.mp (fmem i)
    exact ⟨pull X, Finset.mem_image_of_mem _ hX, (hpmem X i).mpr hi⟩
  have hBuniv : Finset.univ ∈ B := by
    have hmem := biUnion_mem hBuc (Finset.Subset.refl B) ⟨∅, hBempty⟩
    have heq : B.biUnion id = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro i
      obtain ⟨U, hU, hi⟩ := hBact i
      exact Finset.mem_biUnion.mpr ⟨U, hU, hi⟩
    rwa [heq] at hmem
  obtain ⟨S₀, hS₀, a₀, ha₀⟩ := hsome
  have hm : 0 < m :=
    Finset.card_pos.mpr ⟨col a₀, Finset.mem_image_of_mem _ (hsubT S₀ hS₀ ha₀)⟩
  have hBnt : B ≠ {∅} := by
    intro h
    obtain ⟨U, hU, hi⟩ := hBact ⟨0, hm⟩
    have hU0 := Finset.mem_singleton.mp (h ▸ hU)
    subst hU0
    simp at hi
  have hBsep : Function.Injective (fun i : Fin m => B.filter (i ∈ ·)) := by
    intro i j heq
    change B.filter (i ∈ ·) = B.filter (j ∈ ·) at heq
    apply e.injective
    apply Subtype.ext
    rw [← feq i, ← feq j]
    ext X
    by_cases hX : X ∈ F
    · have hb : pull X ∈ B := Finset.mem_image_of_mem _ hX
      have ht : pull X ∈ B.filter (i ∈ ·) ↔ pull X ∈ B.filter (j ∈ ·) := by rw [heq]
      simpa [col, hX, hb, hpmem] using ht
    · simp [col, hX]
  obtain ⟨i, hi⟩ := go m hm B hBcard hBempty hBuniv hBnt hBuc hBsep
  have heqf : B.filter (i ∈ ·) = (F.filter (f i ∈ ·)).image pull := by
    ext U
    constructor
    · intro hU
      obtain ⟨hUB, hu⟩ := Finset.mem_filter.mp hU
      obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hUB
      exact Finset.mem_image.mpr ⟨X, Finset.mem_filter.mpr ⟨hX, (hpmem X i).mp hu⟩, rfl⟩
    · intro hU
      obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hU
      obtain ⟨hXF, hfi⟩ := Finset.mem_filter.mp hX
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hXF, (hpmem X i).mpr hfi⟩
  have hfi : Set.InjOn pull (↑(F.filter (f i ∈ ·)) : Set (Finset (Fin n))) :=
    hinj.mono (fun _ hs => (Finset.mem_filter.mp hs).1)
  have hff : (B.filter (i ∈ ·)).card = (F.filter (f i ∈ ·)).card := by
    rw [heqf, Finset.card_image_of_injOn hfi]
  exact ⟨f i, by rwa [← hBcard, ← hff]⟩

private lemma min_nonempty_erase {m : ℕ} {B : Finset (Finset (Fin m))}
    (hempty : ∅ ∈ B) (hnt : B ≠ {∅}) (huc : ∀ X ∈ B, ∀ Y ∈ B, X ∪ Y ∈ B) :
    ∃ S ∈ B, S.Nonempty ∧ ∅ ∈ B.erase S ∧
      (∀ X ∈ B.erase S, ∀ Y ∈ B.erase S, X ∪ Y ∈ B.erase S) := by
  classical
  have hsome : (B.erase ∅).Nonempty := by
    by_contra hno
    rw [Finset.not_nonempty_iff_eq_empty] at hno
    apply hnt
    ext X
    simp only [Finset.mem_singleton]
    refine ⟨fun hX => ?_, fun hX => hX ▸ hempty⟩
    by_contra hne0
    have hmem : X ∈ B.erase ∅ := Finset.mem_erase.mpr ⟨hne0, hX⟩
    rw [hno] at hmem
    exact Finset.notMem_empty X hmem
  obtain ⟨S, hSe, hmin⟩ := (B.erase ∅).exists_min_image Finset.card hsome
  obtain ⟨hSne0, hSB⟩ := Finset.mem_erase.mp hSe
  refine ⟨S, hSB, Finset.nonempty_iff_ne_empty.mpr hSne0,
    Finset.mem_erase.mpr ⟨hSne0.symm, hempty⟩, ?_⟩
  intro X hX Y hY
  obtain ⟨hXS, hXB⟩ := Finset.mem_erase.mp hX
  obtain ⟨hYS, hYB⟩ := Finset.mem_erase.mp hY
  refine Finset.mem_erase.mpr ⟨?_, huc X hXB Y hYB⟩
  intro heq
  by_cases hX0 : X = ∅
  · subst hX0
    rw [Finset.empty_union] at heq
    exact hYS heq
  · have hXe : X ∈ B.erase ∅ := Finset.mem_erase.mpr ⟨hX0, hXB⟩
    have hle : S.card ≤ X.card := hmin X hXe
    have hsub : X ⊆ S := heq ▸ Finset.subset_union_left
    exact hXS (Finset.eq_of_subset_of_card_le hsub hle)

private lemma empty_mem_frankl (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (k : ℕ) :
    ∀ (n : ℕ), 0 < n → ∀ (F : Finset (Finset (Fin n))),
      F.card = k → ∅ ∈ F → F ≠ {∅} → (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
      ∃ i : Fin n, F.card ≤ 2 * (F.filter (i ∈ ·)).card := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro n _ F hfk hempty hnt huc
    apply normalize_empty F hempty hnt huc
    intro m hm B hBcard hBempty hBuniv hBnt hBuc hBsep
    have hBk : B.card = k := hBcard.trans hfk
    by_cases hsmall : ∃ X ∈ B, X.Nonempty ∧ X.card ≤ 2
    · obtain ⟨X, hXB, hXne, hXle⟩ := hsmall
      have hXpos : 0 < X.card := hXne.card_pos
      by_cases h1c : X.card = 1
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1c
        exact small_member B hBuc a a (by simpa using hXB)
      · obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp (show X.card = 2 by omega)
        exact small_member B hBuc a b hXB
    have hmin3 : ∀ X ∈ B, X.Nonempty → 3 ≤ X.card := by
      intro X hXB hXne
      by_contra hlt
      exact hsmall ⟨X, hXB, hXne, by omega⟩
    by_cases hm8 : m ≤ 8
    · exact h1 m B hm hm8 hBempty hBuniv hBuc hmin3
    have hm_gt8 : 8 < m := by omega
    have hm_ge9 : 9 ≤ m := by omega
    by_contra hcounter
    have hstrict : ∀ i : Fin m, 2 * (B.filter (i ∈ ·)).card < B.card :=
      fun i => lt_of_not_ge (fun h => hcounter ⟨i, h⟩)
    obtain ⟨S, hSB, hSne, hEempty, hEuc⟩ := min_nonempty_erase hBempty hBnt hBuc
    have hEnt : B.erase S ≠ {∅} := by
      intro heq
      have hB2 : B = insert S {∅} := by
        rw [← heq, Finset.insert_erase hSB]
      have hcard2 : B.card ≤ 2 := by
        rw [hB2]
        exact (Finset.card_insert_le S {∅}).trans (by simp)
      obtain ⟨x₀, hx₀⟩ := hSne
      have hpos : 0 < (B.filter (x₀ ∈ ·)).card :=
        Finset.card_pos.mpr ⟨S, Finset.mem_filter.mpr ⟨hSB, hx₀⟩⟩
      have hst := hstrict x₀
      omega
    have hEcard : (B.erase S).card < k := by
      rw [← hBk]
      exact Finset.card_erase_lt_of_mem hSB
    obtain ⟨z, hz⟩ := ih (B.erase S).card hEcard m hm (B.erase S) rfl hEempty hEnt hEuc
    have hmono : ((B.erase S).filter (z ∈ ·)).card ≤ (B.filter (z ∈ ·)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset S B))
    have hadd := Finset.card_erase_add_one hSB
    let r := (B.filter (z ∈ ·)).card
    have hodd : B.card = 2 * r + 1 := by
      have := hstrict z
      dsimp [r]
      omega
    have hcap : ∀ i : Fin m, (B.filter (i ∈ ·)).card ≤ r := by
      intro i
      have := hstrict i
      omega
    have hrec : ∀ G : Finset (Finset (Fin m)), G ⊆ B → G.card < B.card → ∅ ∈ G → G ≠ {∅} →
        (∀ A ∈ G, ∀ B' ∈ G, A ∪ B' ∈ G) →
        ∃ i : Fin m, G.card ≤ 2 * (G.filter (i ∈ ·)).card := by
      intro G _ hGlt hGe hGnt hGuc
      exact ih G.card (by omega) m hm G rfl hGe hGnt hGuc
    have hr : 2 * m - 1 ≤ r :=
      h2 m r B hm_gt8 hBempty hBuniv hBuc hBsep hodd hcap ⟨z, rfl⟩ hrec
    have htriples : ∀ S' ∈ B, S'.card = 3 →
        3 ≤ (B.filter (fun D =>
          Disjoint D S' ∧ (∃ a ∈ S', insert a D ∈ B) ∧ (∃ c ∈ S', insert c D ∉ B))).card :=
      fun S' hS' hS'3 => h3 m B S' hBuc hS' hS'3 (fun i _ => hstrict i)
    exact hcounter (h4 m r B hm_ge9 hr hBempty hBuniv hBuc hmin3 hBsep hodd htriples)

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_514705_R1_H2_R1.H1 := by
  classical
  intro h1 h2 h3 h4 n F huc hne _
  obtain ⟨A₀, hA₀, x₀, hx₀⟩ := hne
  have hn : 0 < n := x₀.pos
  let F' : Finset (Finset (Fin n)) := insert ∅ F
  have hF'empty : ∅ ∈ F' := Finset.mem_insert_self ∅ F
  have hF'nt : F' ≠ {∅} := by
    intro heq
    have hmem : A₀ ∈ ({∅} : Finset (Finset (Fin n))) := heq ▸ Finset.mem_insert_of_mem hA₀
    have hA₀0 : A₀ = ∅ := Finset.mem_singleton.mp hmem
    rw [hA₀0] at hx₀
    exact Finset.notMem_empty x₀ hx₀
  have hF'uc : ∀ A ∈ F', ∀ B ∈ F', A ∪ B ∈ F' := by
    intro A hA B hB
    rcases Finset.mem_insert.mp hA with rfl | hAF
    · rw [Finset.empty_union]
      exact hB
    rcases Finset.mem_insert.mp hB with rfl | hBF
    · rw [Finset.union_empty]
      exact Finset.mem_insert_of_mem hAF
    exact Finset.mem_insert_of_mem (huc A hAF B hBF)
  obtain ⟨k, hk⟩ := empty_mem_frankl h1 h2 h3 h4 F'.card n hn F' rfl hF'empty hF'nt hF'uc
  have hfilt : F'.filter (k ∈ ·) = F.filter (k ∈ ·) := by
    dsimp [F']
    rw [Finset.filter_insert, if_neg (Finset.notMem_empty k)]
  have hle : F.card ≤ F'.card := Finset.card_le_card (Finset.subset_insert ∅ F)
  have hpart := Finset.card_filter_add_card_filter_not (s := F) (p := (k ∈ ·))
  refine ⟨k, ?_⟩
  rw [hfilt] at hk
  omega

end OMA.R_mo_514705_R1_H2_R1_H1_R1
