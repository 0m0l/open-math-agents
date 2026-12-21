-- Credit: @dynamicwebpaige
import OMAReductions.R_arxiv_2004_10840_R1

/-!
# Proof of H1 (Continuum Regime of the Hein-Spinas Conjecture via Baire Category for Splitting Trees)

Complete proof of `OMA.R_arxiv_2004_10840_R1.H1`: every eventually unbounded family
`U : Set (ℕ → ℕ)` admitting an injection `(ℕ → Bool) ↪ U` indexes a family of splitting-tree
meager sets whose union is not splitting-tree meager.

Mathematical structure:
1. `cone_isSplittingTree`: for any splitting tree `T` and any node `s ∈ T`, the cone
   `cone T s = {u ∈ T | u <+: s ∨ s <+: u}` is a splitting subtree of `T`.
2. `exists_mem_of_length_ge`: any node `s` in a splitting tree `T` extends to nodes of arbitrarily
   large length in `T`.
3. `singleton_isSPNowhereDense` and `subsingleton_isSPMeager`: every singleton `{x}` in `ℕ → Bool`
   is splitting-tree nowhere dense, hence every subsingleton is splitting-tree meager.
4. `not_isSPMeager_univ`: Baire Category Theorem for the splitting-tree ideal — `Set.univ` is not
   splitting-tree meager, proved by inductively building a shrinking sequence of splitting trees
   `T_n` avoiding `B n` and a strictly extending chain of stems `s_n ∈ T_n` whose limit branch
   `y : ℕ → Bool` lies in `branches T_{n+1}` for all `n`.
5. `OMA.solution`: given `e : (ℕ → Bool) ↪ U`, the fibers `A f = {x | e x = f}` are subsingletons
   (hence splitting-tree meager) whose union is `Set.univ` (not splitting-tree meager).
-/

open OMA.S_arxiv_2004_10840 (IsSplittingTree branches IsSPNowhereDense IsSPMeager)

private lemma eq_take_of_isPrefix {α : Type*} {a b : List α} (h : a <+: b) :
    a = b.take a.length := by
  rcases h with ⟨r, rfl⟩
  simp

private lemma isPrefix_of_isPrefix_of_length_le {α : Type*} {a b c : List α}
    (ha : a <+: c) (hb : b <+: c) (hle : a.length ≤ b.length) : a <+: b := by
  rw [eq_take_of_isPrefix ha, eq_take_of_isPrefix hb]
  have htake : c.take a.length = (c.take b.length).take a.length := by
    rw [List.take_take, Nat.min_eq_left hle]
  rw [htake]
  exact List.take_prefix a.length (c.take b.length)

private lemma isPrefix_or_isPrefix_of_isPrefix {α : Type*} {a b c : List α}
    (ha : a <+: c) (hb : b <+: c) : a <+: b ∨ b <+: a := by
  rcases le_total a.length b.length with hle | hle
  · exact Or.inl (isPrefix_of_isPrefix_of_length_le ha hb hle)
  · exact Or.inr (isPrefix_of_isPrefix_of_length_le hb ha hle)

private lemma eq_of_isPrefix_of_length_eq {α : Type*} {a b : List α}
    (h : a <+: b) (hlen : a.length = b.length) : a = b := by
  rw [eq_take_of_isPrefix h, hlen, List.take_length]

private lemma getElem?_eq_of_isPrefix {α : Type*} {a b : List α} (h : a <+: b)
    {n : ℕ} (hn : n < a.length) : b[n]? = a[n]? := by
  rcases h with ⟨r, rfl⟩
  exact List.getElem?_append_left hn

private lemma ofFn_isPrefix_of_getElem? {x : ℕ → Bool} {s : List Bool} {k : ℕ}
    (hk : k ≤ s.length) (hget : ∀ j < k, s[j]? = some (x j)) :
    List.ofFn (fun i : Fin k => x i.val) <+: s := by
  have heq : List.ofFn (fun i : Fin k => x i.val) = s.take k := by
    apply List.ext_getElem
    · simp [Nat.min_eq_left hk]
    · intro j hj1 hj2
      have hjk : j < k := by simpa using hj1
      have hjs : j < s.length := lt_of_lt_of_le hjk hk
      have hsj : s[j] = x j := by
        have h := hget j hjk
        rw [List.getElem?_eq_getElem hjs] at h
        exact Option.some.inj h
      simp [hsj]
  rw [heq]
  exact List.take_prefix k s

/-- The cone of nodes in `T` comparable with `s`. -/
private def cone (T : Set (List Bool)) (s : List Bool) : Set (List Bool) :=
  {u ∈ T | u <+: s ∨ s <+: u}

private lemma cone_subset (T : Set (List Bool)) (s : List Bool) : cone T s ⊆ T :=
  fun _ hu => hu.1

/-- For any splitting tree `T` and node `s ∈ T`, the cone `cone T s` is a splitting tree. -/
private lemma cone_isSplittingTree {T : Set (List Bool)} {s : List Bool}
    (hT : IsSplittingTree T) (hs : s ∈ T) : IsSplittingTree (cone T s) := by
  refine ⟨⟨s, hs, Or.inl (List.prefix_refl s)⟩, ?_, ?_⟩
  · intro u v hv huv
    refine ⟨hT.2.1 u v hv.1 huv, ?_⟩
    rcases hv.2 with hvs | hsv
    · exact Or.inl (huv.trans hvs)
    · exact isPrefix_or_isPrefix_of_isPrefix huv hsv
  · intro u hu
    rcases hu.2 with hus | hsu
    · obtain ⟨k, hk⟩ := hT.2.2 s hs
      refine ⟨k, fun n hn i => ?_⟩
      obtain ⟨t, htT, hst, htn⟩ := hk n hn i
      exact ⟨t, ⟨htT, Or.inr hst⟩, hus.trans hst, htn⟩
    · obtain ⟨k, hk⟩ := hT.2.2 u hu.1
      refine ⟨k, fun n hn i => ?_⟩
      obtain ⟨t, htT, hut, htn⟩ := hk n hn i
      exact ⟨t, ⟨htT, Or.inr (hsu.trans hut)⟩, hut, htn⟩

/-- Every node in a splitting tree extends to nodes of arbitrarily large length. -/
private lemma exists_mem_of_length_ge {T : Set (List Bool)} {s : List Bool}
    (hT : IsSplittingTree T) (hs : s ∈ T) (m : ℕ) :
    ∃ t ∈ T, s <+: t ∧ m ≤ t.length := by
  obtain ⟨k, hk⟩ := hT.2.2 s hs
  obtain ⟨t, htT, hst, htn⟩ := hk (max k m) (le_max_left k m) true
  have hlt : max k m < t.length := (List.getElem?_eq_some_iff.mp htn).1
  exact ⟨t, htT, hst, le_trans (le_max_right k m) (le_of_lt hlt)⟩

/-- Every singleton `{x}` in `ℕ → Bool` is splitting-tree nowhere dense. -/
private lemma singleton_isSPNowhereDense (x : ℕ → Bool) : IsSPNowhereDense ({x} : Set (ℕ → Bool)) := by
  intro T hT
  obtain ⟨s, hs⟩ := hT.1
  obtain ⟨k, hk⟩ := hT.2.2 s hs
  obtain ⟨t, htT, _, htk⟩ := hk k le_rfl (!x k)
  refine ⟨cone T t, cone_isSplittingTree hT htT, cone_subset T t, ?_⟩
  rw [Set.disjoint_singleton_right]
  intro hx
  let u : List Bool := List.ofFn (fun i : Fin t.length => x i.val)
  have huS : u ∈ cone T t := hx t.length
  have hlen : u.length = t.length := by simp [u]
  have hut : u = t := by
    rcases huS.2 with h1 | h2
    · exact eq_of_isPrefix_of_length_eq h1 hlen
    · exact (eq_of_isPrefix_of_length_eq h2 hlen.symm).symm
  obtain ⟨hkt, _⟩ := List.getElem?_eq_some_iff.mp htk
  have huk : u[k]'(by omega) = x k := by simp [u]
  have huget : u[k]? = some (x k) := by
    rw [List.getElem?_eq_getElem (by omega), huk]
  have heq : x k = !x k := Option.some.inj (by rw [← huget, hut, htk])
  cases hxk : x k <;> simp [hxk] at heq

/-- Every singleton `{x}` is splitting-tree meager. -/
private lemma singleton_isSPMeager (x : ℕ → Bool) : IsSPMeager ({x} : Set (ℕ → Bool)) := by
  refine ⟨fun _ => {x}, fun _ => singleton_isSPNowhereDense x, ?_⟩
  intro y hy
  exact Set.mem_iUnion.mpr ⟨0, hy⟩

/-- Splitting-tree meagerness is downward closed under inclusion. -/
private lemma isSPMeager_mono {A B : Set (ℕ → Bool)} (hAB : A ⊆ B) (hB : IsSPMeager B) :
    IsSPMeager A := by
  obtain ⟨F, hF, hcov⟩ := hB
  exact ⟨F, hF, hAB.trans hcov⟩

/-- Every subsingleton set in `ℕ → Bool` is splitting-tree meager. -/
private lemma subsingleton_isSPMeager {A : Set (ℕ → Bool)} (hA : A.Subsingleton) :
    IsSPMeager A := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact isSPMeager_mono (Set.empty_subset _) (singleton_isSPMeager (fun _ => false))
  · refine isSPMeager_mono ?_ (singleton_isSPMeager x)
    intro y hy
    exact Set.mem_singleton_iff.mpr (hA hy hx)

/-- The full binary tree `Set.univ : Set (List Bool)` is a splitting tree. -/
private lemma univ_isSplittingTree : IsSplittingTree (Set.univ : Set (List Bool)) := by
  refine ⟨⟨[], Set.mem_univ []⟩, fun _ _ _ _ => Set.mem_univ _, ?_⟩
  intro s _
  refine ⟨s.length, fun n hn i => ?_⟩
  refine ⟨s ++ List.replicate (n - s.length + 1) i, Set.mem_univ _,
    ⟨List.replicate (n - s.length + 1) i, rfl⟩, ?_⟩
  rw [List.getElem?_append_right hn, List.getElem?_replicate]
  simp

/-- One inductive step of the splitting-tree fusion / Baire category construction. -/
private lemma exists_next_stage {T : Set (List Bool)} {s : List Bool}
    (hT : IsSplittingTree T) (hs : s ∈ T)
    {A : Set (ℕ → Bool)} (hA : IsSPNowhereDense A) (n : ℕ) :
    ∃ p : Set (List Bool) × List Bool,
      IsSplittingTree p.1 ∧ p.2 ∈ p.1 ∧ p.1 ⊆ T ∧
      s <+: p.2 ∧ n < p.2.length ∧ Disjoint (branches p.1) A := by
  have hcone : IsSplittingTree (cone T s) := cone_isSplittingTree hT hs
  obtain ⟨T', hT', hT'sub, hdisj⟩ := hA (cone T s) hcone
  obtain ⟨u, hu⟩ := hT'.1
  obtain ⟨s', hs'T', _, hs'len⟩ := exists_mem_of_length_ge hT' hu (max (s.length + 1) (n + 1))
  have hs'cone : s' ∈ cone T s := hT'sub hs'T'
  have hss' : s <+: s' := by
    rcases hs'cone.2 with hle | hge
    · have : s'.length ≤ s.length := hle.length_le
      omega
    · exact hge
  have hnlt : n < s'.length := by omega
  exact ⟨(T', s'), hT', hs'T', hT'sub.trans (cone_subset T s), hss', hnlt, hdisj⟩

/-- Baire Category Theorem for splitting trees: `Set.univ : Set (ℕ → Bool)` is not
splitting-tree meager. -/
private lemma not_isSPMeager_univ : ¬ IsSPMeager (Set.univ : Set (ℕ → Bool)) := by
  rintro ⟨B, hB, hcov⟩
  let Stage := {p : Set (List Bool) × List Bool // IsSplittingTree p.1 ∧ p.2 ∈ p.1}
  let next : ℕ → Stage → Stage := fun n cur =>
    let h := exists_next_stage cur.2.1 cur.2.2 (hB n) n
    ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2.1⟩
  let seq : ℕ → Stage :=
    Nat.rec ⟨(Set.univ, []), univ_isSplittingTree, Set.mem_univ []⟩ next
  let Tseq : ℕ → Set (List Bool) := fun n => (seq n).1.1
  let sseq : ℕ → List Bool := fun n => (seq n).1.2
  have hstep : ∀ n,
      Tseq (n + 1) ⊆ Tseq n ∧
      sseq n <+: sseq (n + 1) ∧
      n < (sseq (n + 1)).length ∧
      Disjoint (branches (Tseq (n + 1))) (B n) := by
    intro n
    have hspec := Classical.choose_spec (exists_next_stage (seq n).2.1 (seq n).2.2 (hB n) n)
    exact ⟨hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1, hspec.2.2.2.2.2⟩
  have hT_anti : ∀ {a b}, a ≤ b → Tseq b ⊆ Tseq a := by
    intro a b hab
    induction hab with
    | refl => exact Set.Subset.rfl
    | @step m _ ih => exact (hstep m).1.trans ih
  have hs_mono : ∀ {a b}, a ≤ b → sseq a <+: sseq b := by
    intro a b hab
    induction hab with
    | refl => exact List.prefix_refl _
    | @step m _ ih => exact ih.trans (hstep m).2.1
  let y : ℕ → Bool := fun m => (sseq (m + 1))[m]'((hstep m).2.2.1)
  have hy_get : ∀ {m N}, m + 1 ≤ N → (sseq N)[m]? = some (y m) := by
    intro m N hle
    have hpre : sseq (m + 1) <+: sseq N := hs_mono hle
    have hlt : m < (sseq (m + 1)).length := (hstep m).2.2.1
    rw [getElem?_eq_of_isPrefix hpre hlt, List.getElem?_eq_getElem hlt]
  have hy_branch : ∀ n, y ∈ branches (Tseq (n + 1)) := by
    intro n k
    let N := max n k + 1
    have hN_sub : Tseq N ⊆ Tseq (n + 1) := hT_anti (a := n + 1) (b := N) (by omega)
    have hsN_mem : sseq N ∈ Tseq (n + 1) := hN_sub (seq N).2.2
    have hk_len : k ≤ (sseq N).length := by
      have hlenN : max n k < (sseq N).length := (hstep (max n k)).2.2.1
      omega
    have hpre : List.ofFn (fun i : Fin k => y i.val) <+: sseq N :=
      ofFn_isPrefix_of_getElem? hk_len (fun j hj => hy_get (m := j) (N := N) (by omega))
    exact (seq (n + 1)).2.1.2.1 _ _ hsN_mem hpre
  have hy_mem : y ∈ ⋃ n, B n := hcov (Set.mem_univ y)
  obtain ⟨n, hyn⟩ := Set.mem_iUnion.mp hy_mem
  exact Set.disjoint_left.mp (hstep n).2.2.2 (hy_branch n) hyn

theorem OMA.solution : OMA.R_arxiv_2004_10840_R1.H1 := by
  intro U _ ⟨e⟩
  refine ⟨fun f => {x | e x = f}, ?_, ?_⟩
  · intro f
    refine subsingleton_isSPMeager ?_
    intro x hx y hy
    exact e.injective (hx.trans hy.symm)
  · have huniv : (⋃ f : U, {x : ℕ → Bool | e x = f}) = Set.univ := by
      ext x
      exact ⟨fun _ => Set.mem_univ x, fun _ => Set.mem_iUnion.mpr ⟨e x, rfl⟩⟩
    rw [huniv]
    exact not_isSPMeager_univ
