import OMAStatements.S_mo_458089
import Mathlib
-- Credit: @pankajarm

open Cardinal Set Topology

namespace CofNM

variable {D : Type}

/-- The first `n` letters of a sequence. -/
def pre (x : ℕ → D) (n : ℕ) : List D := (List.range n).map x

@[simp] lemma pre_length (x : ℕ → D) (n : ℕ) : (pre x n).length = n := by simp [pre]

lemma pre_succ (x : ℕ → D) (n : ℕ) : pre x (n + 1) = pre x n ++ [x n] := by
  simp [pre, List.range_succ]

lemma pre_take (x : ℕ → D) {m n : ℕ} (h : m ≤ n) : (pre x n).take m = pre x m := by
  simp [pre, ← List.map_take, List.take_range, h]

lemma pre_prefix (x : ℕ → D) {m n : ℕ} (h : m ≤ n) : pre x m <+: pre x n := by
  rw [← pre_take x h]; exact List.take_prefix _ _

def cyl (s : List D) : Set (ℕ → D) := {x | pre x s.length = s}

lemma mem_cyl {s : List D} {x : ℕ → D} : x ∈ cyl s ↔ pre x s.length = s := Iff.rfl

lemma mem_cyl_pre (x : ℕ → D) (n : ℕ) : x ∈ cyl (pre x n) := by simp [cyl]

lemma cyl_anti {s t : List D} (h : s <+: t) : cyl t ⊆ cyl s := by
  intro x hx
  have h1 : pre x s.length <+: pre x t.length := pre_prefix x h.length_le
  rw [mem_cyl.1 hx] at h1
  exact mem_cyl.2 (List.prefix_of_prefix_length_le h1 h (by simp) |>.eq_of_length (by simp))

/-- Put a finite word in front of a sequence. -/
def app (u : List D) (a : ℕ → D) : ℕ → D := fun i => if h : i < u.length then u[i] else a (i - u.length)

lemma pre_app (u : List D) (a : ℕ → D) (n : ℕ) : pre (app u a) (u.length + n) = u ++ pre a n := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [pre, List.getElem_map, List.getElem_range, app]
    by_cases h : i < u.length
    · simp [h, List.getElem_append_left]
    · simp [h, List.getElem_append_right (not_lt.1 h)]

lemma app_mem_cyl (u s : List D) (a : ℕ → D) : app u a ∈ cyl (u ++ s) ↔ a ∈ cyl s := by
  rw [mem_cyl, mem_cyl, List.length_append, pre_app]
  exact List.append_cancel_left_eq _ _ _ |>.to_iff

variable [TopologicalSpace D] [DiscreteTopology D]

lemma isOpen_cyl (s : List D) : IsOpen (cyl s) := by
  have : cyl s = ⋂ i ∈ Finset.univ (α := Fin s.length), (fun x : ℕ → D => x i) ⁻¹' {s[i]} := by
    ext x
    simp only [mem_cyl, Finset.mem_univ, iInter_true, mem_iInter, mem_preimage, mem_singleton_iff]
    constructor
    · intro h i
      have := congrArg (fun l => l[i.1]?) h
      simp [pre] at this
      exact this
    · intro h
      apply List.ext_getElem (by simp)
      intro i h1 h2
      simpa [pre] using h ⟨i, h2⟩
  rw [this]
  exact isOpen_biInter_finset fun i _ => (isOpen_discrete _).preimage (continuous_apply _)

omit [DiscreteTopology D] in
lemma exists_cyl_subset {U : Set (ℕ → D)} (hU : IsOpen U) {x : ℕ → D} (hx : x ∈ U) :
    ∃ n, cyl (pre x n) ⊆ U := by
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.1 hU x hx
  obtain ⟨n, hn⟩ := I.exists_nat_subset_range
  refine ⟨n, fun y hy => hsub ?_⟩
  intro i hi
  have hin : i < n := Finset.mem_range.1 (hn hi)
  have h1 : pre y n = pre x n := by simpa [cyl] using hy
  have h2 := congrArg (fun l => l[i]?) h1
  simp [pre, hin] at h2
  rw [h2]; exact (hu i hi).2

/-- Combinatorial form of being nowhere dense. -/
lemma nwd_iff {A : Set (ℕ → D)} :
    IsNowhereDense A ↔ ∀ s : List D, ∃ t, Disjoint (cyl (s ++ t)) A := by
  constructor
  · intro h s
    by_contra hcon
    push Not at hcon
    have h1 : cyl s ⊆ closure A := by
      intro x hx
      rw [mem_closure_iff]
      intro U hU hxU
      obtain ⟨n, hn⟩ := exists_cyl_subset (hU.inter (isOpen_cyl s)) ⟨hxU, hx⟩
      have hsn : s <+: pre x (max n s.length) := by
        have := pre_prefix x (le_max_right n s.length)
        rwa [mem_cyl.1 hx] at this
      obtain ⟨t, ht⟩ := hsn
      have := hcon t
      rw [ht, Set.not_disjoint_iff] at this
      obtain ⟨y, hy, hyA⟩ := this
      exact ⟨y, (hn (cyl_anti (pre_prefix x (le_max_left _ _)) hy)).1, hyA⟩
    by_cases hD : Nonempty D
    · obtain ⟨d⟩ := hD
      have hne : app s (fun _ => d) ∈ cyl s := by
        have := (app_mem_cyl s [] (fun _ => d)).2 (by simp [cyl, pre])
        simpa using this
      have h2 := interior_maximal h1 (isOpen_cyl s) hne
      rw [h] at h2
      exact h2
    · have := hcon []
      rw [Set.not_disjoint_iff] at this
      obtain ⟨y, _⟩ := this
      exact hD ⟨y 0⟩
  · intro h
    rw [IsNowhereDense, Set.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨n, hn⟩ := exists_cyl_subset isOpen_interior hx
    obtain ⟨t, ht⟩ := h (pre x n)
    have hD : Nonempty D := ⟨x 0⟩
    obtain ⟨d⟩ := hD
    have hne : app (pre x n ++ t) (fun _ => d) ∈ cyl (pre x n ++ t) := by
      have := (app_mem_cyl (pre x n ++ t) [] (fun _ => d)).2 (by simp [cyl, pre])
      simpa using this
    have h3 := interior_subset (hn (cyl_anti (List.prefix_append _ _) hne))
    obtain ⟨y, hy, hyA⟩ := mem_closure_iff.1 h3 _ (isOpen_cyl _) hne
    exact Set.disjoint_left.1 ht hy hyA

lemma nwd_preimage {A : Set (ℕ → D)} (h : IsNowhereDense A) (u : List D) :
    IsNowhereDense (app u ⁻¹' A) := by
  rw [nwd_iff] at h ⊢
  intro s
  obtain ⟨t, ht⟩ := h (u ++ s)
  refine ⟨t, Set.disjoint_left.2 fun x hx hxA => Set.disjoint_left.1 ht ?_ hxA⟩
  rw [List.append_assoc]
  exact (app_mem_cyl u _ x).2 hx


section Machine

open Classical in
/-- One letter of the restart machine for `A`: a live state is the word read since the last restart.
Once that word has left the tree of `A`, the next letter must be `d₀`, which restarts the machine. -/
noncomputable def step (A : Set (ℕ → D)) (d₀ : D) : Option (List D) → D → Option (List D)
  | none, _ => none
  | some w, c => if (cyl w ∩ A).Nonempty then some (w ++ [c]) else if c = d₀ then some [] else none

noncomputable def run (A : Set (ℕ → D)) (d₀ : D) (o : Option (List D)) (s : List D) : Option (List D) :=
  s.foldl (step A d₀) o

omit [TopologicalSpace D] [DiscreteTopology D] in
lemma run_append (A : Set (ℕ → D)) (d₀ : D) (o : Option (List D)) (s t : List D) :
    run A d₀ o (s ++ t) = run A d₀ (run A d₀ o s) t := by simp [run]

omit [TopologicalSpace D] [DiscreteTopology D] in
lemma run_none (A : Set (ℕ → D)) (d₀ : D) (s : List D) : run A d₀ none s = none := by
  induction s with
  | nil => rfl
  | cons c s ih => simpa [run, step] using ih

open Classical in
omit [TopologicalSpace D] [DiscreteTopology D] in
/-- From a live state one can reach the exit and then read any letter `c`. -/
lemma run_exit (A : Set (ℕ → D)) (d₀ c : D) (t : List D) :
    ∀ w : List D, ¬ (cyl (w ++ t) ∩ A).Nonempty →
      ∃ t', run A d₀ (some w) t' = if c = d₀ then some [] else none := by
  induction t with
  | nil =>
    intro w hw
    rw [List.append_nil] at hw
    exact ⟨[c], by simp [run, step, hw]⟩
  | cons e t ih =>
    intro w hw
    by_cases h : (cyl w ∩ A).Nonempty
    · obtain ⟨t', ht'⟩ := ih (w ++ [e]) (by simpa using hw)
      refine ⟨e :: t', ?_⟩
      rw [← ht']
      simp [run, step, h]
    · exact ⟨[c], by simp [run, step, h]⟩

omit [TopologicalSpace D] [DiscreteTopology D] in
lemma run_live (A : Set (ℕ → D)) (d₀ : D) {a : ℕ → D} (ha : a ∈ A) (n : ℕ) :
    run A d₀ (some []) (pre a n) = some (pre a n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pre_succ, run_append, ih]
    have h : (cyl (pre a n) ∩ A).Nonempty := ⟨a, mem_cyl_pre a n, ha⟩
    simp [run, step, h]

/-- The set of sequences on which the restart machine never dies. -/
def hull (A : Set (ℕ → D)) (d₀ : D) : Set (ℕ → D) :=
  {x | ∀ n, run A d₀ (some []) (pre x n) ≠ none}

lemma hull_nwd {A : Set (ℕ → D)} (hA : IsNowhereDense A) (d₀ d₁ : D) (hd : d₁ ≠ d₀) :
    IsNowhereDense (hull A d₀) := by
  rw [nwd_iff] at hA ⊢
  intro s
  have key : ∃ t, run A d₀ (some []) (s ++ t) = none := by
    cases h : run A d₀ (some []) s with
    | none => exact ⟨[], by simpa using h⟩
    | some w =>
      obtain ⟨t, ht⟩ := hA w
      obtain ⟨t', ht'⟩ := run_exit A d₀ d₁ t w (by
        rw [Set.not_nonempty_iff_eq_empty]; exact ht.inter_eq)
      exact ⟨t', by rw [run_append, h, ht']; simp [hd]⟩
  obtain ⟨t, ht⟩ := key
  refine ⟨t, Set.disjoint_left.2 fun x hx hxh => hxh (s ++ t).length ?_⟩
  rw [mem_cyl.1 hx, ht]

/-- The diagonal argument: if the hull of `A` is covered by countably many closed sets, then one of
them contains a shifted copy of the whole of `A`. -/
lemma exists_shift {A : Set (ℕ → D)} (hA : IsNowhereDense A) (d₀ : D)
    (F : ℕ → Set (ℕ → D)) (hF : ∀ n, IsClosed (F n)) (hcov : hull A d₀ ⊆ ⋃ n, F n) :
    ∃ n u, A ⊆ app u ⁻¹' F n := by
  by_contra hcon
  push Not at hcon
  have hA' := nwd_iff.1 hA
  have next : ∀ (n : ℕ) (u : {u : List D // run A d₀ (some []) u = some []}),
      ∃ v : {u : List D // run A d₀ (some []) u = some []},
        u.1 <+: v.1 ∧ u.1.length < v.1.length ∧ Disjoint (cyl v.1) (F n) := by
    rintro n ⟨u, hu⟩
    obtain ⟨a, ha, haF⟩ := Set.not_subset.1 (hcon n u)
    obtain ⟨m, hm⟩ := exists_cyl_subset (hF n).isOpen_compl haF
    obtain ⟨t, ht⟩ := hA' (pre a (m + 1))
    obtain ⟨t', ht'⟩ := run_exit A d₀ d₀ t (pre a (m + 1)) (by
        rw [Set.not_nonempty_iff_eq_empty]; exact ht.inter_eq)
    refine ⟨⟨u ++ (pre a (m + 1) ++ t'), ?_⟩, List.prefix_append _ _, ?_, ?_⟩
    · rw [run_append, hu, run_append, run_live A d₀ ha, ht']; simp
    · simp
    · refine Set.disjoint_left.2 fun x hx hxF => hm ?_ hxF
      refine cyl_anti ?_ hx
      have h1 : pre (app u a) (u.length + (m + 1)) = u ++ pre a (m + 1) := pre_app u a (m + 1)
      have h2 : pre (app u a) m <+: u ++ pre a (m + 1) := by
        rw [← h1]; exact pre_prefix _ (by omega)
      exact h2.trans ⟨t', by simp⟩
  choose f hf1 hf2 hf3 using next
  let U : ℕ → {u : List D // run A d₀ (some []) u = some []} := fun n =>
    Nat.rec ⟨[], rfl⟩ (fun n u => f n u) n
  have hU : ∀ n, U (n + 1) = f n (U n) := fun n => rfl
  have hpre : ∀ n k, (U n).1 <+: (U (n + k)).1 := by
    intro n k
    induction k with
    | zero => exact List.prefix_rfl
    | succ k ih => exact ih.trans (by rw [← add_assoc, hU]; exact hf1 _ _)
  have hlen : ∀ n, n ≤ (U n).1.length := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => have := hf2 n (U n); rw [← hU] at this; omega
  let x : ℕ → D := fun i => (U (i + 1)).1[i]'(hlen (i + 1))
  have hx : ∀ n, x ∈ cyl (U n).1 := by
    intro n
    rw [mem_cyl]
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [pre, List.getElem_map, List.getElem_range]
    rcases le_total n (i + 1) with h | h
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
      have := hpre n k
      rw [← hk] at this
      exact (this.getElem h2).symm
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
      have := hpre (i + 1) k
      rw [← hk] at this
      exact this.getElem (hlen (i + 1))
  have hxh : x ∈ hull A d₀ := by
    intro n hn
    have h1 : pre x n <+: (U n).1 := by
      have := pre_prefix x (hlen n)
      rwa [mem_cyl.1 (hx n)] at this
    obtain ⟨t, ht⟩ := h1
    have h2 := (U n).2
    rw [← ht, run_append, hn, run_none] at h2
    exact absurd h2 (by simp)
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (hcov hxh)
  exact Set.disjoint_left.1 (hf3 n (U n)) (by rw [← hU]; exact hx (n + 1)) hn

end Machine

omit [DiscreteTopology D] in
/-- A meagre set lies in a union of a sequence of closed nowhere dense sets. -/
lemma meagre_seq {M : Set (ℕ → D)} (hM : IsMeagre M) :
    ∃ F : ℕ → Set (ℕ → D), (∀ n, IsClosed (F n)) ∧ (∀ n, IsNowhereDense (F n)) ∧ M ⊆ ⋃ n, F n := by
  obtain ⟨S, hS, hc, hsub⟩ := isMeagre_iff_countable_union_isNowhereDense.1 hM
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => ∅, fun _ => isClosed_empty, fun _ => isNowhereDense_empty, by simpa using hsub⟩
  · obtain ⟨e, rfl⟩ := hc.exists_eq_range hne
    refine ⟨fun n => closure (e n), fun n => isClosed_closure, fun n => (hS _ ⟨n, rfl⟩).closure, ?_⟩
    refine hsub.trans ?_
    rw [Set.sUnion_range]
    exact Set.iUnion_mono fun n => subset_closure

/-- Upper bound: shifts of the closed pieces of a cofinal family of meagre sets are cofinal among
the nowhere dense sets. -/
lemma nwd_le (𝓕 : Set (Set (ℕ → D))) (h1 : ∀ B ∈ 𝓕, IsMeagre B)
    (h2 : ∀ A : Set (ℕ → D), IsMeagre A → ∃ B ∈ 𝓕, A ⊆ B) (d₀ d₁ : D) (hd : d₁ ≠ d₀) :
    ∃ 𝓖 : Set (Set (ℕ → D)), #𝓖 ≤ #𝓕 * (#(List D) * ℵ₀) ∧ (∀ B ∈ 𝓖, IsNowhereDense B) ∧
      ∀ A : Set (ℕ → D), IsNowhereDense A → ∃ B ∈ 𝓖, A ⊆ B := by
  choose F hF1 hF2 hF3 using fun B : 𝓕 => meagre_seq (h1 B.1 B.2)
  refine ⟨Set.range fun p : 𝓕 × List D × ℕ => app p.2.1 ⁻¹' F p.1 p.2.2, ?_, ?_, ?_⟩
  · refine mk_range_le.trans ?_
    simp
  · rintro _ ⟨p, rfl⟩
    exact nwd_preimage (hF2 _ _) _
  · intro A hA
    obtain ⟨B, hB, hsub⟩ := h2 _ (hull_nwd hA d₀ d₁ hd).isMeagre
    obtain ⟨n, u, hu⟩ := exists_shift hA d₀ (F ⟨B, hB⟩) (hF1 _) (hsub.trans (hF3 ⟨B, hB⟩))
    exact ⟨_, ⟨(⟨B, hB⟩, u, n), rfl⟩, hu⟩

/-- Lower bound: a sequence of nowhere dense sets is coded by one nowhere dense set. -/
lemma meagre_le (𝓖 : Set (Set (ℕ → D))) (h1 : ∀ B ∈ 𝓖, IsNowhereDense B)
    (h2 : ∀ A : Set (ℕ → D), IsNowhereDense A → ∃ B ∈ 𝓖, A ⊆ B) (e : ℕ ↪ D) :
    ∃ 𝓕 : Set (Set (ℕ → D)), #𝓕 ≤ #𝓖 ∧ (∀ B ∈ 𝓕, IsMeagre B) ∧
      ∀ A : Set (ℕ → D), IsMeagre A → ∃ B ∈ 𝓕, A ⊆ B := by
  refine ⟨(fun G => ⋃ n, app [e n] ⁻¹' G) '' 𝓖, mk_image_le, ?_, ?_⟩
  · rintro _ ⟨G, hG, rfl⟩
    exact isMeagre_iUnion fun n => (nwd_preimage (h1 G hG) _).isMeagre
  · intro M hM
    obtain ⟨F, -, hF, hsub⟩ := meagre_seq hM
    let C : Set (ℕ → D) := {x | ∃ n, x 0 = e n ∧ (fun i => x (i + 1)) ∈ F n}
    have happ : ∀ (c : D) (a : ℕ → D), app [c] a = fun i => Nat.casesOn i c a := by
      intro c a
      funext i
      cases i <;> simp [app]
    have hC' : ∀ n a, app [e n] a ∈ C ↔ a ∈ F n := by
      intro n a
      rw [happ]
      constructor
      · rintro ⟨k, hk, hk'⟩
        have : n = k := e.injective hk
        subst this; exact hk'
      · intro ha; exact ⟨n, rfl, ha⟩
    have hC : IsNowhereDense C := by
      rw [nwd_iff]
      have key : ∀ (c : D) (r : List D), ∃ t, Disjoint (cyl (c :: r ++ t)) C := by
        intro c r
        by_cases hc : ∃ n, c = e n
        · obtain ⟨n, rfl⟩ := hc
          obtain ⟨t, ht⟩ := nwd_iff.1 (hF n) r
          refine ⟨t, Set.disjoint_left.2 fun x hx hxC => ?_⟩
          have hx0 : x 0 = e n := by
            have := congrArg (fun l => l[0]?) (mem_cyl.1 hx)
            simpa [pre] using this
          have hxe : x = app [e n] (fun i => x (i + 1)) := by
            rw [happ]; funext i; cases i <;> simp [hx0]
          rw [hxe] at hx hxC
          exact Set.disjoint_left.1 ht ((app_mem_cyl [e n] (r ++ t) _).1 hx) ((hC' n _).1 hxC)
        · refine ⟨[], Set.disjoint_left.2 fun x hx hxC => hc ?_⟩
          obtain ⟨n, hn, -⟩ := hxC
          refine ⟨n, ?_⟩
          rw [← hn]
          have := congrArg (fun l => l[0]?) (mem_cyl.1 hx)
          simpa [pre] using this.symm
      intro s
      cases s with
      | nil =>
        obtain ⟨t, ht⟩ := key (e 0) []
        exact ⟨[e 0] ++ t, by simpa using ht⟩
      | cons c r => exact key c r
    obtain ⟨G, hG, hCG⟩ := h2 C hC
    refine ⟨_, ⟨G, hG, rfl⟩, hsub.trans (Set.iUnion_mono fun n a ha => ?_)⟩
    exact hCG ((hC' n a).2 ha)

lemma cof_le {X : Type} {P : Set X → Prop} (F : Set (Set X)) (h1 : ∀ B ∈ F, P B)
    (h2 : ∀ A, P A → ∃ B ∈ F, A ⊆ B) : OMA.S_mo_458089.cofinality P ≤ #F := by
  unfold OMA.S_mo_458089.cofinality
  exact csInf_le' ⟨F, rfl, h1, h2⟩

end CofNM

theorem OMA.solution : type_of% @OMA.S_mo_458089.main := by
  intro D
  let _ : TopologicalSpace D := ⊥
  have : DiscreteTopology D := ⟨rfl⟩
  have hD : #D = aleph 1 := mk_out _
  have hinf : Infinite D := by
    rw [infinite_iff, hD]; exact aleph0_le_aleph 1
  let e : ℕ ↪ D := Infinite.natEmbedding D
  have hd : e 1 ≠ e 0 := fun h => by simpa using e.injective h
  -- the two sets of cardinals are nonempty
  have ne1 : {c | ∃ F : Set (Set (ℕ → D)), #F = c ∧ (∀ B ∈ F, IsNowhereDense B) ∧
      (∀ A : Set (ℕ → D), IsNowhereDense A → ∃ B ∈ F, A ⊆ B)}.Nonempty :=
    ⟨_, {A | IsNowhereDense A}, rfl, fun B hB => hB, fun A hA => ⟨A, hA, subset_rfl⟩⟩
  have ne2 : {c | ∃ F : Set (Set (ℕ → D)), #F = c ∧ (∀ B ∈ F, IsMeagre B) ∧
      (∀ A : Set (ℕ → D), IsMeagre A → ∃ B ∈ F, A ⊆ B)}.Nonempty :=
    ⟨_, {A | IsMeagre A}, rfl, fun B hB => hB, fun A hA => ⟨A, hA, subset_rfl⟩⟩
  apply le_antisymm
  · obtain ⟨𝓕, hc, h1, h2⟩ := csInf_mem ne2
    obtain ⟨𝓖, hG, g1, g2⟩ := CofNM.nwd_le 𝓕 h1 h2 (e 0) (e 1) hd
    refine (CofNM.cof_le 𝓖 g1 g2).trans (hG.trans ?_)
    have hunc : aleph 1 ≤ #𝓕 := by
      by_contra hlt
      rw [not_le, ← succ_aleph0, Order.lt_succ_iff] at hlt
      have hcount : 𝓕.Countable := (le_aleph0_iff_set_countable).1 hlt
      have : Nonempty (ℕ → D) := ⟨fun _ => e 0⟩
      have huniv : IsMeagre (⋃ B ∈ 𝓕, B) := isMeagre_biUnion hcount h1
      refine not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty (huniv.mono ?_)
      intro x _
      obtain ⟨n⟩ : Nonempty ℕ := ⟨0⟩
      have hsing : IsNowhereDense ({x} : Set (ℕ → D)) := by
        rw [CofNM.nwd_iff]
        intro s
        by_cases hx : x s.length = e 0
        · refine ⟨[e 1], Set.disjoint_left.2 fun y hy hyx => hd ?_⟩
          rw [Set.mem_singleton_iff] at hyx
          subst hyx
          have := congrArg (fun l => l[s.length]?) (CofNM.mem_cyl.1 hy)
          simp [CofNM.pre] at this
          rw [← this, hx]
        · refine ⟨[e 0], Set.disjoint_left.2 fun y hy hyx => hx ?_⟩
          rw [Set.mem_singleton_iff] at hyx
          subst hyx
          have := congrArg (fun l => l[s.length]?) (CofNM.mem_cyl.1 hy)
          simp [CofNM.pre] at this
          exact this
      obtain ⟨B, hB, hxB⟩ := h2 _ hsing.isMeagre
      exact Set.mem_biUnion hB (hxB rfl)
    have hunc' : ℵ₀ ≤ #𝓕 := (aleph0_le_aleph 1).trans hunc
    have hl : #(List D) = aleph 1 := by rw [mk_list_eq_mk, hD]
    rw [hl, aleph_mul_aleph0, mul_eq_left hunc' hunc (aleph_pos 1).ne', hc]
    exact le_rfl
  · obtain ⟨𝓖, hc, h1, h2⟩ := csInf_mem ne1
    obtain ⟨𝓕, hF, f1, f2⟩ := CofNM.meagre_le 𝓖 h1 h2 e
    exact (CofNM.cof_le 𝓕 f1 f2).trans (hF.trans hc.le)
