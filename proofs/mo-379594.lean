import OMAStatements.S_mo_379594
import Mathlib

namespace OMA.P_mo_379594

open OMA.S_mo_379594

abbrev Pt := ℕ → ℕ

/-- `x` extends the finite sequence `p`. -/
def Ext (p : List ℕ) (x : Pt) : Prop := ∀ j < p.length, x j = p.getD j 0

/-- Basic set: the points that do not extend `p`, or whose next value is `< k`. -/
def Bs (p : List ℕ) (k : ℕ) : Set Pt := {x | ¬ Ext p x ∨ x p.length < k}

/-- The family: all unions of basic sets. -/
def Fam : Set (Set Pt) := {S | ∃ T : Set (List ℕ × ℕ), S = ⋃ t ∈ T, Bs t.1 t.2}

theorem bs_mem (p : List ℕ) (k : ℕ) : Bs p k ∈ Fam :=
  ⟨{(p, k)}, by simp⟩

theorem bs_mono {p : List ℕ} {k k' : ℕ} (h : k ≤ k') : Bs p k ⊆ Bs p k' := by
  rintro x (hx | hx)
  · exact Or.inl hx
  · exact Or.inr (lt_of_lt_of_le hx h)

theorem not_mem_bs {p : List ℕ} {k : ℕ} {x : Pt} : x ∉ Bs p k ↔ Ext p x ∧ k ≤ x p.length := by
  simp only [Bs, Set.mem_setOf_eq, not_or, not_not, not_lt]

theorem union_closed (S : Set (Set Pt)) (hS : S ⊆ Fam) : ⋃₀ S ∈ Fam := by
  refine ⟨{t | ∃ s ∈ S, Bs t.1 t.2 ⊆ s}, ?_⟩
  ext x
  simp only [Set.mem_sUnion, Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]
  constructor
  · rintro ⟨s, hs, hx⟩
    obtain ⟨T, hT⟩ := hS hs
    rw [hT] at hx
    simp only [Set.mem_iUnion, exists_prop] at hx
    obtain ⟨t, ht, hxt⟩ := hx
    refine ⟨t, ⟨s, hs, ?_⟩, hxt⟩
    rw [hT]
    exact Set.subset_biUnion_of_mem (u := fun t : List ℕ × ℕ => Bs t.1 t.2) ht
  · rintro ⟨t, ⟨s, hs, hts⟩, hxt⟩
    exact ⟨s, hs, hts hxt⟩

theorem cover_range (p : List ℕ) : ⋃₀ Set.range (Bs p) = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  exact ⟨Bs p (x p.length + 1), ⟨_, rfl⟩, Or.inr (Nat.lt_succ_self _)⟩

/-! ### ONE wins -/

open Classical in
/-- The next value of ONE's branch: the least bound for TWO's finite answer. -/
noncomputable def dec (p : List ℕ) (V : Set (Set Pt)) : ℕ :=
  if h : ∃ K, ∀ s ∈ V, s ⊆ Bs p K then Nat.find h else 0

/-- ONE's branch after the answers `l`. -/
noncomputable def pre (l : List (Set (Set Pt))) : List ℕ :=
  l.foldl (fun p V => p ++ [dec p V]) []

theorem pre_append (l : List (Set (Set Pt))) (V : Set (Set Pt)) :
    pre (l ++ [V]) = pre l ++ [dec (pre l) V] := by
  simp [pre, List.foldl_append]

theorem pre_length (l : List (Set (Set Pt))) : (pre l).length = l.length := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l V ih => simp [pre_append, ih]

/-- ONE's strategy. -/
noncomputable def strat (l : List (Set (Set Pt))) : Set (Set Pt) := Set.range (Bs (pre l))

theorem finite_bound (p : List ℕ) (V : Set (Set Pt)) (hV : V.Finite)
    (hsub : V ⊆ Set.range (Bs p)) : ∃ K, ∀ s ∈ V, s ⊆ Bs p K := by
  classical
  let kf : Set Pt → ℕ := fun s => if h : ∃ k, Bs p k = s then Nat.find h else 0
  obtain ⟨K, hK⟩ := (hV.image kf).bddAbove
  refine ⟨K, fun s hs => ?_⟩
  have h : ∃ k, Bs p k = s := hsub hs
  have hks : Bs p (kf s) = s := by
    simp only [kf, dif_pos h]
    exact Nat.find_spec h
  rw [← hks]
  exact bs_mono (hK ⟨s, hs, rfl⟩)

theorem oneWins : OneWins Fam := by
  classical
  refine ⟨strat, fun l => ⟨?_, cover_range _⟩, ?_⟩
  · rintro s ⟨k, rfl⟩
    exact bs_mem _ _
  intro V hV hcov
  let P : ℕ → List ℕ := fun n => pre ((List.range n).map V)
  have hPs : ∀ n, P (n + 1) = P n ++ [dec (P n) (V n)] := by
    intro n
    simp only [P, List.range_succ, List.map_append, List.map_cons, List.map_nil, pre_append]
  have hPl : ∀ n, (P n).length = n := by
    intro n
    simp [P, pre_length]
  let y : Pt := fun j => dec (P j) (V j)
  have hext : ∀ n, Ext (P n) y := by
    intro n
    induction n with
    | zero => intro j hj; simp [hPl] at hj
    | succ n ih =>
      intro j hj
      rw [hPl] at hj
      rw [hPs]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · rw [List.getD_append _ _ _ _ (by rw [hPl]; exact hj)]
        exact ih j (by rw [hPl]; exact hj)
      · rw [List.getD_append_right _ _ _ _ (by rw [hPl])]
        simp [hPl, y]
  have hy : y ∈ ⋃₀ (⋃ n, V n) := by rw [hcov]; trivial
  obtain ⟨s, hs, hys⟩ := hy
  obtain ⟨n, hsn⟩ := Set.mem_iUnion.mp hs
  have hex : ∃ K, ∀ s ∈ V n, s ⊆ Bs (P n) K :=
    finite_bound _ _ (hV n).2 (hV n).1
  have hdec : dec (P n) (V n) = Nat.find hex := by
    classical
    simp only [dec, dif_pos hex]
  have hK := Nat.find_spec hex s hsn hys
  rcases hK with h | h
  · exact h (hext n)
  · rw [hPl] at h
    have h' : dec (P n) (V n) < Nat.find hex := h
    rw [hdec] at h'
    exact lt_irrefl _ h'

/-! ### S_fin -/

/-- The point that follows `Q` and is constant `c` afterwards. -/
def ptOf (Q : List ℕ) (c : ℕ) : Pt := fun j => if j < Q.length then Q.getD j 0 else c

/-- The longest sequence chosen so far. -/
def Qs (tf : ℕ → Pt → List ℕ × ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => if (Qs tf n).length < (tf n (ptOf (Qs tf n) n)).1.length
      then (tf n (ptOf (Qs tf n) n)).1 else Qs tf n

theorem Qs_succ_len (tf : ℕ → Pt → List ℕ × ℕ) (n : ℕ) :
    (Qs tf n).length ≤ (Qs tf (n + 1)).length := by
  simp only [Qs]
  split_ifs with h
  · exact h.le
  · exact le_rfl

theorem Qs_eq_of_len (tf : ℕ → Pt → List ℕ × ℕ) (n : ℕ)
    (h : (Qs tf (n + 1)).length = (Qs tf n).length) :
    Qs tf (n + 1) = Qs tf n ∧ (tf n (ptOf (Qs tf n) n)).1.length ≤ (Qs tf n).length := by
  simp only [Qs] at h ⊢
  split_ifs at h ⊢ with hlt
  · omega
  · exact ⟨rfl, not_lt.mp hlt⟩

/-- Two points avoiding all chosen basic sets coincide. -/
theorem subsingleton_avoid (tf : ℕ → Pt → List ℕ × ℕ)
    (htf : ∀ n z, z ∈ Bs (tf n z).1 (tf n z).2) (a b : Pt)
    (ha : ∀ n, a ∉ Bs (tf n (ptOf (Qs tf n) n)).1 (tf n (ptOf (Qs tf n) n)).2)
    (hb : ∀ n, b ∉ Bs (tf n (ptOf (Qs tf n) n)).1 (tf n (ptOf (Qs tf n) n)).2) : a = b := by
  by_contra hab
  obtain ⟨d, hd⟩ := Function.ne_iff.mp hab
  set t : ℕ → List ℕ × ℕ := fun n => tf n (ptOf (Qs tf n) n) with ht
  have F1 : ∀ n, Ext (t n).1 a ∧ (t n).1.length ≤ d := by
    intro n
    have h1 := not_mem_bs.mp (ha n)
    have h2 := not_mem_bs.mp (hb n)
    refine ⟨h1.1, ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    exact hd ((h1.1 d hlt).trans (h2.1 d hlt).symm)
  have F2 : ∀ n, Ext (Qs tf n) a ∧ (Qs tf n).length ≤ d := by
    intro n
    induction n with
    | zero => exact ⟨fun j hj => by simp [Qs] at hj, by simp [Qs]⟩
    | succ n ih =>
      simp only [Qs]
      split_ifs
      · exact F1 n
      · exact ih
  -- the lengths are monotone and bounded, so they stabilize
  let f : ℕ → ℕ := fun n => (Qs tf n).length
  have hfmono : Monotone f := monotone_nat_of_le_succ (Qs_succ_len tf)
  have hbdd : BddAbove (Set.range f) := ⟨d, by rintro _ ⟨n, rfl⟩; exact (F2 n).2⟩
  obtain ⟨N, hN⟩ : sSup (Set.range f) ∈ Set.range f := Nat.sSup_mem (Set.range_nonempty f) hbdd
  have hconst : ∀ n, N ≤ n → f n = f N := by
    intro n hn
    exact le_antisymm ((le_csSup hbdd ⟨n, rfl⟩).trans hN.ge) (hfmono hn)
  have hQ : ∀ n, N ≤ n → Qs tf n = Qs tf N ∧ (t n).1.length ≤ (Qs tf N).length := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      have h := Qs_eq_of_len tf N (by
        have := hconst (N + 1) (Nat.le_succ N); exact this)
      exact ⟨rfl, h.2⟩
    | succ n hn ih =>
      have h := Qs_eq_of_len tf n (by
        rw [show (Qs tf (n + 1)).length = f (n + 1) from rfl,
          show (Qs tf n).length = f n from rfl, hconst (n + 1) (by omega), hconst n hn])
      have h' := Qs_eq_of_len tf (n + 1) (by
        rw [show (Qs tf (n + 1 + 1)).length = f (n + 1 + 1) from rfl,
          show (Qs tf (n + 1)).length = f (n + 1) from rfl, hconst (n + 1 + 1) (by omega),
          hconst (n + 1) (by omega)])
      refine ⟨h.1.trans ih.1, ?_⟩
      exact h'.2.trans (le_of_eq (congrArg List.length (h.1.trans ih.1)))
  set Q := Qs tf N with hQdef
  -- now take a late step
  set n := N + a Q.length with hn
  obtain ⟨hQn, hlen⟩ := hQ n (by omega)
  have hz : ptOf (Qs tf n) n ∈ Bs (t n).1 (t n).2 := htf n _
  rw [hQn] at hz
  have ha' : Ext (t n).1 a ∧ (t n).2 ≤ a (t n).1.length := not_mem_bs.mp (ha n)
  have hQa : Ext Q a := (F2 N).1
  rcases hz with hz | hz
  · apply hz
    intro j hj
    have hjQ : j < Q.length := lt_of_lt_of_le hj hlen
    simp only [ptOf, if_pos hjQ]
    rw [← hQa j hjQ]
    exact ha'.1 j hj
  · rcases lt_or_eq_of_le hlen with hl | hl
    · simp only [ptOf, if_pos hl] at hz
      rw [← hQa _ hl] at hz
      exact absurd ha'.2 (not_le.mpr hz)
    · simp [ptOf, hl] at hz
      have := ha'.2
      rw [hl] at this
      omega

theorem sfin : SFin Fam := by
  intro U hU
  have hch : ∀ n (z : Pt), ∃ W ∈ U n, ∃ t : List ℕ × ℕ, z ∈ Bs t.1 t.2 ∧ Bs t.1 t.2 ⊆ W := by
    intro n z
    have hz : z ∈ ⋃₀ U n := by rw [(hU n).2]; trivial
    obtain ⟨W, hW, hzW⟩ := hz
    obtain ⟨T, hT⟩ := (hU n).1 hW
    rw [hT] at hzW
    simp only [Set.mem_iUnion, exists_prop] at hzW
    obtain ⟨t, ht, hzt⟩ := hzW
    refine ⟨W, hW, t, hzt, ?_⟩
    rw [hT]
    exact Set.subset_biUnion_of_mem (u := fun t : List ℕ × ℕ => Bs t.1 t.2) ht
  choose Wf hWf tf htf using hch
  have htf1 : ∀ n z, z ∈ Bs (tf n z).1 (tf n z).2 := fun n z => (htf n z).1
  let W : ℕ → Set Pt := fun n => Wf n (ptOf (Qs tf n) n)
  have hWU : ∀ n, W n ∈ U n := fun n => hWf n _
  have hcovW : ∀ n x, x ∈ Bs (tf n (ptOf (Qs tf n) n)).1 (tf n (ptOf (Qs tf n) n)).2 → x ∈ W n :=
    fun n x hx => (htf n _).2 hx
  by_cases hy : ∃ y, ∀ n, y ∉ Bs (tf n (ptOf (Qs tf n) n)).1 (tf n (ptOf (Qs tf n) n)).2
  · obtain ⟨y, hy⟩ := hy
    have hy0 : y ∈ ⋃₀ U 0 := by rw [(hU 0).2]; trivial
    obtain ⟨W', hW'U, hyW'⟩ := hy0
    refine ⟨fun n => if n = 0 then {W n, W'} else {W n}, fun n => ⟨?_, ?_⟩, ?_⟩
    · by_cases hn : n = 0
      · subst hn
        simp only [if_pos rfl]
        rintro s (rfl | rfl)
        · exact hWU 0
        · exact hW'U
      · simp only [if_neg hn]
        rintro s rfl
        exact hWU n
    · by_cases hn : n = 0
      · simp only [if_pos hn]
        exact (Set.finite_singleton _).insert _
      · simp only [if_neg hn]
        exact Set.finite_singleton _
    · refine Set.eq_univ_of_forall fun x => ?_
      by_cases hx : ∃ n, x ∈ Bs (tf n (ptOf (Qs tf n) n)).1 (tf n (ptOf (Qs tf n) n)).2
      · obtain ⟨n, hxn⟩ := hx
        refine ⟨W n, Set.mem_iUnion.mpr ⟨n, ?_⟩, hcovW n x hxn⟩
        by_cases hn : n = 0
        · simp [hn]
        · simp [hn]
      · simp only [not_exists] at hx
        have hxy : x = y := subsingleton_avoid tf htf1 x y hx hy
        subst hxy
        exact ⟨W', Set.mem_iUnion.mpr ⟨0, by simp⟩, hyW'⟩
  · simp only [not_exists, not_forall, not_not] at hy
    refine ⟨fun n => {W n}, fun n => ⟨?_, Set.finite_singleton _⟩, ?_⟩
    · rintro s rfl
      exact hWU n
    · refine Set.eq_univ_of_forall fun x => ?_
      obtain ⟨n, hxn⟩ := hy x
      exact ⟨W n, Set.mem_iUnion.mpr ⟨n, rfl⟩, hcovW n x hxn⟩

end OMA.P_mo_379594

open OMA.P_mo_379594 in
theorem OMA.solution : type_of% @OMA.S_mo_379594.main :=
  ⟨Pt, Fam, union_closed, oneWins, sfin⟩
