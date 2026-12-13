import OMAStatements.S_mo_92647

open OMA.S_mo_92647

noncomputable section

/-- An optional extra object contains all the ordinary objects. -/
private def classMem {T : Type} : Sum ZFSet.{0} T → Sum ZFSet.{0} T → Prop
  | .inl x, .inl y => x ∈ y
  | .inl _, .inr _ => True
  | .inr _, _ => False

private abbrev Instances (o : Ordinal.{0}) :=
  (n : ℕ) × (MemFormula (n + 1) × (Fin n → ↥(ZFSet.vonNeumann o)))

private def extension (T : Type) {o : Ordinal.{0}} (i : Instances o)
    (x : ZFSet.{0}) : Prop :=
  i.2.1.realize (@classMem T) (Fin.cons (.inl x) fun j => .inl (i.2.2 j).val)

private def rankBound (p : ZFSet.{0} → Prop) : Ordinal.{0} := by
  classical
  exact if h : ∃ o, ∀ x, p x → x.rank < o then Classical.choose h else 0

private theorem lt_rankBound {p : ZFSet.{0} → Prop}
    (h : ∃ o, ∀ x, p x → x.rank < o) {x : ZFSet.{0}} (hx : p x) :
    x.rank < rankBound p := by
  rw [rankBound, dif_pos h]
  exact Classical.choose_spec h x hx

private def nextRank (T : Type) (o : Ordinal.{0}) : Ordinal.{0} :=
  max o (ZFSet.range (fun i : Instances o =>
    ZFSet.vonNeumann (rankBound (extension T i)))).rank

private theorem rankBound_lt_nextRank (T : Type) {o : Ordinal.{0}} (i : Instances o) :
    rankBound (extension T i) < nextRank T o := by
  have h := ZFSet.rank_lt_of_mem (ZFSet.mem_range_self
    (f := fun j : Instances o => ZFSet.vonNeumann (rankBound (extension T j))) i)
  exact (by simpa only [ZFSet.rank_vonNeumann] using h :
    rankBound (extension T i) < _).trans_le (le_max_right _ _)

private def stage (T : Type) : ℕ → Ordinal.{0}
  | 0 => 1
  | k + 1 => nextRank T (stage T k)

private theorem stage_mono (T : Type) : Monotone (stage T) :=
  monotone_nat_of_le_succ fun _ => le_max_left _ _

private def sets (T : Type) : ZFSet.{0} :=
  ZFSet.iUnion (fun k : ℕ => ZFSet.vonNeumann (stage T k))

private theorem mem_sets (T : Type) (x : ZFSet.{0}) :
    x ∈ sets T ↔ ∃ k, x ∈ ZFSet.vonNeumann (stage T k) :=
  ZFSet.mem_iUnion

private theorem params_in_stage (T : Type) {n : ℕ} (a : Fin n → ZFSet.{0})
    (ha : ∀ j, a j ∈ sets T) :
    ∃ k, ∀ j, a j ∈ ZFSet.vonNeumann (stage T k) := by
  classical
  choose k hk using fun j => (mem_sets T (a j)).mp (ha j)
  refine ⟨Finset.univ.sup k, fun j => ?_⟩
  have hj : k j ≤ Finset.univ.sup k := Finset.le_sup (Finset.mem_univ j)
  exact ZFSet.vonNeumann_subset_of_le (stage_mono T hj) (hk j)

private theorem classMem_wf (T : Type) : WellFounded (@classMem T) := by
  have old : ∀ x, Acc (@classMem T) (.inl x) := by
    intro x
    induction x using ZFSet.mem_wf.induction with
    | h x ih =>
      constructor
      intro y hy
      cases y with
      | inl y => exact ih y hy
      | inr y => exact False.elim hy
  constructor
  intro x
  cases x with
  | inl x => exact old x
  | inr x =>
    constructor
    intro y hy
    cases y with
    | inl y => exact old y
    | inr y => exact False.elim hy

private theorem pure_comprehension (T : Type) {n : ℕ} (p : MemFormula (n + 1))
    (a : Fin n → Sum ZFSet.{0} T) (ha : ∀ j, classMem (a j) (.inl (sets T)))
    (hp : ∀ x, p.realize classMem (Fin.cons x a) → classMem x (.inl (sets T))) :
    ∃ y, classMem y (.inl (sets T)) ∧ ∀ x, classMem x y ↔
      p.realize classMem (Fin.cons x a) := by
  classical
  have hparam (j : Fin n) : ∃ z, a j = .inl z ∧ z ∈ sets T := by
    have hj := ha j
    cases h : a j with
    | inl z => exact ⟨z, rfl, by simpa [h, classMem] using hj⟩
    | inr z => simp [h, classMem] at hj
  choose b hb hbmem using hparam
  have hab : a = fun j => .inl (b j) := funext hb
  subst a
  obtain ⟨k, hk⟩ := params_in_stage T b hbmem
  let i : Instances (stage T k) := ⟨n, p, fun j => ⟨b j, hk j⟩⟩
  let q := extension T i
  have hbounded : ∃ o, ∀ x, q x → x.rank < o :=
    ⟨(sets T).rank, fun x hx => ZFSet.rank_lt_of_mem (hp (.inl x) hx)⟩
  let y := ZFSet.sep q (ZFSet.vonNeumann (rankBound q))
  have hy : y.rank ≤ rankBound q := by
    simpa only [ZFSet.rank_vonNeumann] using ZFSet.rank_mono (ZFSet.sep_subset (x :=
      ZFSet.vonNeumann (rankBound q)) (p := q))
  refine ⟨.inl y, (mem_sets T y).mpr ⟨k + 1, ZFSet.mem_vonNeumann.mpr
    (hy.trans_lt (rankBound_lt_nextRank T i))⟩, ?_⟩
  rintro (x | x)
  · change x ∈ y ↔ q x
    exact ZFSet.mem_sep.trans ⟨And.right, fun hx =>
      ⟨ZFSet.mem_vonNeumann.mpr (lt_rankBound hbounded hx), hx⟩⟩
  · exact ⟨False.elim, fun hx => hp (.inr x) hx⟩

private theorem model (T : Type) [Subsingleton T] :
    Ackermann (@classMem T) (.inl (sets T)) where
  extensionality := by
    rintro (x | x) (y | y) h
    · exact congrArg Sum.inl (ZFSet.ext fun z => h (.inl z))
    · exact False.elim ((lt_irrefl x.rank) (ZFSet.rank_lt_of_mem ((h (.inl x)).mpr trivial)))
    · exact False.elim ((lt_irrefl y.rank) (ZFSet.rank_lt_of_mem ((h (.inl y)).mp trivial)))
    · exact congrArg Sum.inr (Subsingleton.elim x y)
  completeness := by
    rintro (x | x) hx (y | y) hy
    · obtain ⟨k, hk⟩ := (mem_sets T x).mp hx
      have hr : y.rank ≤ x.rank := by
        rcases hy with h | h
        · exact (ZFSet.rank_lt_of_mem h).le
        · exact ZFSet.rank_mono (ZFSet.subset_def.mpr fun {z} hz => h (.inl z) hz)
      exact (mem_sets T y).mpr ⟨k, ZFSet.mem_vonNeumann.mpr
        (hr.trans_lt (ZFSet.mem_vonNeumann.mp hk))⟩
    · rcases hy with h | h
      · exact h
      · have hself : x ∈ x := h (.inl x) trivial
        exact lt_irrefl x.rank (ZFSet.rank_lt_of_mem hself)
    · exact False.elim hx
    · exact False.elim hx
  classComprehension := by
    intro n p a
    refine ⟨.inl (ZFSet.sep (fun x => p.realize classMem
      (Fin.cons (.inl x) (Fin.cons (.inl (sets T)) a))) (sets T)), ?_⟩
    rintro (x | x)
    · exact ZFSet.mem_sep
    · exact ⟨False.elim, And.left⟩
  setComprehension := fun _ => pure_comprehension T
  foundation := classMem_wf T

private theorem power_of_ordinary (T : Type) (x : ZFSet.{0}) :
    HasPower (@classMem T) (.inl x) := by
  refine ⟨.inl x.powerset, ?_⟩
  rintro (z | z)
  · exact ZFSet.mem_powerset.trans ⟨fun h y => by
      cases y with
      | inl y => exact fun hy => ZFSet.subset_def.mp h hy
      | inr y => exact False.elim,
    fun h => ZFSet.subset_def.mpr fun {y} hy => h (.inl y) hy⟩
  · refine ⟨False.elim, fun h => ?_⟩
    exact lt_irrefl x.rank (ZFSet.rank_lt_of_mem (h (.inl x) trivial))

private theorem powers_in_full_model (x : Sum ZFSet.{0} Empty) : HasPower classMem x := by
  rcases x with x | x
  · exact power_of_ordinary Empty x
  · exact x.elim

private theorem no_power_of_top :
    ¬ HasPower (@classMem Unit) (.inr ()) := by
  rintro ⟨y, hy⟩
  have hs : Subclass (@classMem Unit) (.inr ()) (.inr ()) := fun _ h => h
  have h := (hy (.inr ())).mpr hs
  cases y <;> exact h

theorem OMA.solution : type_of% @OMA.S_mo_92647.main := by
  exact ⟨⟨_, _, _, model Empty, powers_in_full_model⟩,
    ⟨_, _, _, model Unit, power_of_ordinary Unit (sets Unit), .inr (), id, no_power_of_top⟩⟩
