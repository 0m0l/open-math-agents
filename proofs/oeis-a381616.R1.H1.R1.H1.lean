import OMAReductions.R_oeis_a381616_R1_H1_R1

namespace A381616Certificate

open OMA.S_oeis_a381616

def Eligible (history : List ℕ) (m : ℕ) : Prop :=
  0 < m ∧ m ∉ history ∧
    ∀ i < min m history.length, Nat.Coprime m (history.getD i 0)

/-- The last one-based position occupied by a multiple of each prime, or zero. -/
def LastFactors (history : List ℕ) (last : ℕ → ℕ) : Prop :=
  ∀ p : ℕ, p.Prime →
    (∀ i < history.length, p ∣ history.getD i 0 → history.length - i ≤ last p) ∧
    (last p = 0 ∨ ∃ i < history.length, p ∣ history.getD i 0 ∧ last p = history.length - i)

theorem eligible_iff_deadline {history : List ℕ} {last : ℕ → ℕ} (h : LastFactors history last)
    (m : ℕ) : Eligible history m ↔
      0 < m ∧ m ∉ history ∧ ∀ p : ℕ, p.Prime → p ∣ m → last p = 0 ∨ last p + m ≤ history.length := by
  constructor
  · rintro ⟨hm, hu, hc⟩
    refine ⟨hm, hu, fun p hp hd => ?_⟩
    rcases (h p hp).2 with hz | ⟨i, hi, hdiv, he⟩
    · exact Or.inl hz
    · right
      by_contra! hlate
      have hit : i < min m history.length := by apply lt_min <;> omega
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hd, hdiv⟩) (hc i hit)
  · rintro ⟨hm, hu, hcheck⟩
    refine ⟨hm, hu, fun i hi => ?_⟩
    by_contra hc
    obtain ⟨p, hp, hd, hdiv⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hl := (lt_min_iff.mp hi).2
    have hlast := (h p hp).1 i hl hdiv
    rcases hcheck p hp hd with hz | htime <;> omega

theorem lastFactors_cons {history : List ℕ} {last : ℕ → ℕ} (h : LastFactors history last)
    (value : ℕ) : LastFactors (value :: history)
      (fun p => if p ∣ value then history.length + 1 else last p) := by
  intro p hp
  by_cases hv : p ∣ value
  · simp only [hv, if_true, List.length_cons]
    exact ⟨fun i _ _ => Nat.sub_le _ _, Or.inr ⟨0, by omega, by simpa using hv, by simp⟩⟩
  · simp only [hv, if_false, List.length_cons]
    constructor
    · intro i hi hd
      cases i with
      | zero => exact (hv (by simpa using hd)).elim
      | succ i =>
        have hl := (h p hp).1 i (by omega) (by simpa using hd)
        omega
    · rcases (h p hp).2 with hz | ⟨i, hi, hd, he⟩
      · exact Or.inl hz
      · exact Or.inr ⟨i + 1, by omega, by simpa using hd, by omega⟩

/-- A candidate is prohibited until the indexed history entry leaves its window. -/
def BlockedUntil (history : List ℕ) (m deadline : ℕ) : Prop :=
  ∀ newer : List ℕ, (newer ++ history).length < deadline → ¬ Eligible (newer ++ history) m

theorem blockedUntil_of_index {history : List ℕ} {m i : ℕ} (hi : i < history.length)
    (hc : ¬ Nat.Coprime m (history.getD i 0)) : BlockedUntil history m (history.length - i + m) := by
  intro newer ht hel
  rw [List.length_append] at ht
  have hidx : newer.length + i < min m (newer ++ history).length := by
    rw [List.length_append]
    apply lt_min <;> omega
  have hd := hel.2.2 (newer.length + i) hidx
  rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left] at hd
  exact hc hd

theorem BlockedUntil.cons {history : List ℕ} {m deadline : ℕ} (h : BlockedUntil history m deadline)
    (value : ℕ) : BlockedUntil (value :: history) m deadline := by
  intro newer ht
  simpa only [List.append_assoc, List.singleton_append] using h (newer ++ [value]) (by
    simpa only [List.append_assoc, List.singleton_append] using ht)

theorem build_succ_of_least {n m : ℕ} (h : Eligible (build n) m)
    (least : ∀ k < m, ¬ Eligible (build n) k) : build (n + 1) = m :: build n := by
  change sInf {x | Eligible (build n) x} :: build n = m :: build n
  congr 1
  apply le_antisymm (Nat.sInf_le h)
  by_contra! hlt
  exact least _ hlt (Nat.sInf_mem (s := {x | Eligible (build n) x}) ⟨m, h⟩)

/-- All smaller positive candidates can be discharged by use or by a live deadline. -/
theorem build_succ_of_classified {n m : ℕ} (h : Eligible (build n) m)
    (classified : ∀ k, 0 < k → k < m → k ∈ build n ∨
      ∃ deadline, (build n).length < deadline ∧ BlockedUntil (build n) k deadline) :
    build (n + 1) = m :: build n := by
  apply build_succ_of_least h
  intro k hk hel
  rcases classified k hel.1 hk with used | ⟨deadline, htime, hblocked⟩
  · exact hel.2.1 used
  · exact hblocked [] (by simpa using htime) (by simpa using hel)

/-- Every positive integer below the frontier is used or has a recorded deadline.
An expired deadline remains a valid record but cannot justify skipping a candidate. -/
def Covered (history : List ℕ) (frontier : ℕ) (due : ℕ → ℕ) : Prop :=
  ∀ k, 0 < k → k < frontier → k ∈ history ∨ BlockedUntil history k (due k)

theorem covered_one (history : List ℕ) (due : ℕ → ℕ) : Covered history 1 due := by
  intro k hk hf
  omega

theorem Covered.defer {history : List ℕ} {frontier m deadline : ℕ} {due : ℕ → ℕ}
    (h : Covered history frontier due) (hm : m ≤ frontier)
    (blocked : BlockedUntil history m deadline) :
    Covered history (max frontier (m + 1)) (Function.update due m deadline) := by
  intro k hk hf
  by_cases he : k = m
  · subst k
    exact Or.inr (by simpa using blocked)
  · have hlt : k < frontier := by omega
    simpa [Function.update_of_ne he] using h k hk hlt

theorem Covered.take {history : List ℕ} {frontier m : ℕ} {due : ℕ → ℕ}
    (h : Covered history frontier due) (hm : m ≤ frontier) :
    Covered (m :: history) (max frontier (m + 1)) due := by
  intro k hk hf
  by_cases he : k = m
  · subst k
    exact Or.inl List.mem_cons_self
  · have hlt : k < frontier := by omega
    rcases h k hk hlt with used | blocked
    · exact Or.inl (List.mem_cons_of_mem _ used)
    · exact Or.inr (blocked.cons m)

theorem build_succ_of_covered {n m frontier : ℕ} {due : ℕ → ℕ}
    (h : Eligible (build n) m) (covered : Covered (build n) frontier due)
    (hm : m ≤ frontier)
    (live : ∀ k, 0 < k → k < m → k ∉ build n → (build n).length < due k) :
    build (n + 1) = m :: build n := by
  apply build_succ_of_classified h
  intro k hk hkm
  rcases covered k hk (lt_of_lt_of_le hkm hm) with used | blocked
  · exact Or.inl used
  · by_cases used : k ∈ build n
    · exact Or.inl used
    · exact Or.inr ⟨due k, live k hk hkm used, blocked⟩

/-- Deadlines on a power-of-two interval, with uniform subintervals compressed. -/
inductive DeadlineTree where
  | uniform (due : ℕ)
  | split (least : ℕ) (left right : DeadlineTree)
  deriving DecidableEq

namespace DeadlineTree

def least : DeadlineTree → ℕ
  | .uniform due => due
  | .split due _ _ => due

def lookup : ℕ → DeadlineTree → ℕ → ℕ
  | _, .uniform due, _ => due
  | 0, .split due _ _, _ => due
  | depth + 1, .split _ left right, i =>
    if i < 2 ^ depth then left.lookup depth i else right.lookup depth (i - 2 ^ depth)

def Valid : ℕ → DeadlineTree → Prop
  | _, .uniform _ => True
  | 0, .split _ _ _ => False
  | depth + 1, .split due left right =>
    due = min left.least right.least ∧ left.Valid depth ∧ right.Valid depth

def first : ℕ → DeadlineTree → ℕ → ℕ
  | depth, .uniform due, time => if due ≤ time then 0 else 2 ^ depth
  | 0, .split due _ _, time => if due ≤ time then 0 else 1
  | depth + 1, .split _ left right, time =>
    if left.least ≤ time then left.first depth time
    else 2 ^ depth + right.first depth time

theorem least_le_lookup {depth : ℕ} {tree : DeadlineTree} (valid : tree.Valid depth) (i : ℕ) :
    tree.least ≤ tree.lookup depth i := by
  induction depth generalizing tree i with
  | zero => cases tree <;> simp [Valid, least, lookup] at *
  | succ depth ih =>
    cases tree with
    | uniform => simp [least, lookup]
    | split due left right =>
      obtain ⟨rfl, hl, hr⟩ := valid
      change min left.least right.least ≤ (if i < 2 ^ depth then left.lookup depth i
        else right.lookup depth (i - 2 ^ depth))
      split
      · exact le_trans (min_le_left _ _) (ih hl i)
      · exact le_trans (min_le_right _ _) (ih hr (i - 2 ^ depth))

theorem first_le_size {depth : ℕ} {tree : DeadlineTree} (valid : tree.Valid depth) (time : ℕ) :
    tree.first depth time ≤ 2 ^ depth := by
  induction depth generalizing tree with
  | zero =>
    cases tree with
    | uniform => simp only [first]; split <;> simp
    | split => exact False.elim valid
  | succ depth ih =>
    cases tree with
    | uniform => simp only [first]; split <;> simp
    | split due left right =>
      obtain ⟨_, hl, hr⟩ := valid
      simp only [first, pow_succ]
      split
      · have := ih hl
        omega
      · have := ih hr
        omega

theorem before_first {depth : ℕ} {tree : DeadlineTree} (valid : tree.Valid depth) {i time : ℕ}
    (hi : i < tree.first depth time) : time < tree.lookup depth i := by
  induction depth generalizing tree i with
  | zero =>
    cases tree with
    | uniform due =>
      by_cases h : due ≤ time <;> simp_all [first, lookup]
    | split => exact False.elim valid
  | succ depth ih =>
    cases tree with
    | uniform due =>
      by_cases h : due ≤ time <;> simp_all [first, lookup]
    | split due left right =>
      obtain ⟨_, hl, hr⟩ := valid
      simp only [first] at hi
      simp only [lookup]
      split at hi
      · rw [if_pos (lt_of_lt_of_le hi (first_le_size hl time))]
        exact ih hl hi
      · split
        · exact lt_of_lt_of_le (Nat.lt_of_not_ge (by assumption)) (least_le_lookup hl i)
        · exact ih hr (by omega)

private def children : DeadlineTree → DeadlineTree × DeadlineTree
  | .uniform due => (.uniform due, .uniform due)
  | .split _ left right => (left, right)

private def join (left right : DeadlineTree) : DeadlineTree :=
  .split (min left.least right.least) left right

private theorem lookup_children (tree : DeadlineTree) (depth i : ℕ) :
    tree.lookup (depth + 1) i =
      if i < 2 ^ depth then tree.children.1.lookup depth i
      else tree.children.2.lookup depth (i - 2 ^ depth) := by
  cases tree <;> simp [lookup, children]

private theorem valid_children {tree : DeadlineTree} {depth : ℕ}
    (valid : tree.Valid (depth + 1)) :
    tree.children.1.Valid depth ∧ tree.children.2.Valid depth := by
  cases tree with
  | uniform => cases depth <;> simp [Valid, children]
  | split => exact valid.2

def set : ℕ → DeadlineTree → ℕ → ℕ → DeadlineTree
  | 0, _, _, due => .uniform due
  | depth + 1, tree, i, due =>
    if i < 2 ^ depth then join (tree.children.1.set depth i due) tree.children.2
    else join tree.children.1 (tree.children.2.set depth (i - 2 ^ depth) due)

theorem valid_set {depth : ℕ} {tree : DeadlineTree} (valid : tree.Valid depth) (i due : ℕ) :
    (tree.set depth i due).Valid depth := by
  induction depth generalizing tree i with
  | zero => trivial
  | succ depth ih =>
    obtain ⟨hl, hr⟩ := valid_children valid
    simp only [set]
    split
    · exact ⟨rfl, ih hl i, hr⟩
    · exact ⟨rfl, hl, ih hr (i - 2 ^ depth)⟩

theorem lookup_set {depth : ℕ} (tree : DeadlineTree) {i j : ℕ}
    (hi : i < 2 ^ depth) (hj : j < 2 ^ depth) (due : ℕ) :
    (tree.set depth i due).lookup depth j = if j = i then due else tree.lookup depth j := by
  induction depth generalizing tree i j with
  | zero =>
    simp at hi hj
    simp [hi, hj, set, lookup]
  | succ depth ih =>
    rw [lookup_children tree]
    simp only [set]
    by_cases hil : i < 2 ^ depth <;> by_cases hjl : j < 2 ^ depth
    · simp [hil, hjl, join, lookup, ih _ hil hjl]
    · have hne : j ≠ i := by omega
      simp [hil, hjl, hne, join, lookup]
    · have hne : j ≠ i := by omega
      simp [hil, hjl, hne, join, lookup]
    · rw [pow_succ] at hi hj
      have hir : i - 2 ^ depth < 2 ^ depth := by omega
      have hjr : j - 2 ^ depth < 2 ^ depth := by omega
      have he : j - 2 ^ depth = i - 2 ^ depth ↔ j = i := by omega
      simp [hil, hjl, join, lookup, ih _ hir hjr, he]

theorem first_lt_size_of_ready {depth : ℕ} {tree : DeadlineTree} (valid : tree.Valid depth)
    {time : ℕ} (ready : tree.least ≤ time) : tree.first depth time < 2 ^ depth := by
  induction depth generalizing tree with
  | zero => cases tree <;> simp_all [Valid, least, first]
  | succ depth ih =>
    cases tree with
    | uniform due => simp_all [least, first]
    | split due left right =>
      obtain ⟨rfl, hl, hr⟩ := valid
      change min left.least right.least ≤ time at ready
      simp only [first, pow_succ]
      split
      · have := ih hl (by assumption)
        omega
      · have hright : right.least ≤ time := (min_le_iff.mp ready).resolve_left (by assumption)
        have := ih hr hright
        omega

theorem first_ready {depth : ℕ} {tree : DeadlineTree} (valid : tree.Valid depth) {time : ℕ}
    (inside : tree.first depth time < 2 ^ depth) :
    tree.lookup depth (tree.first depth time) ≤ time := by
  induction depth generalizing tree with
  | zero =>
    cases tree with
    | uniform due =>
      by_cases h : due ≤ time <;> simp_all [first, lookup]
    | split => exact False.elim valid
  | succ depth ih =>
    cases tree with
    | uniform due =>
      by_cases h : due ≤ time <;> simp_all [first, lookup]
    | split due left right =>
      obtain ⟨_, hl, hr⟩ := valid
      simp only [first] at inside ⊢
      by_cases h : left.least ≤ time
      · rw [if_pos h] at inside ⊢
        have hex := first_lt_size_of_ready hl h
        simpa [lookup, hex] using ih hl hex
      · rw [if_neg h] at inside ⊢
        have hex : right.first depth time < 2 ^ depth := by
          rw [pow_succ] at inside
          omega
        have hidx : ¬ 2 ^ depth + right.first depth time < 2 ^ depth := by omega
        simpa [lookup, hidx] using ih hr hex

/-- Return the first ready index and an update that uses the same search path. -/
def prepare : ℕ → DeadlineTree → ℕ → ℕ × (ℕ → DeadlineTree)
  | depth, .uniform due, time =>
    (if due ≤ time then 0 else 2 ^ depth, fun value => set depth (.uniform due) 0 value)
  | 0, .split due left right, time =>
    (if due ≤ time then 0 else 1, fun value => set 0 (.split due left right) 0 value)
  | depth + 1, .split _ left right, time =>
    if left.least ≤ time then
      let ready := left.prepare depth time
      (ready.1, fun value => join (ready.2 value) right)
    else
      let ready := right.prepare depth time
      (2 ^ depth + ready.1, fun value => join left (ready.2 value))

theorem prepare_first (tree : DeadlineTree) (depth time : ℕ) :
    (tree.prepare depth time).1 = tree.first depth time := by
  induction depth generalizing tree with
  | zero => cases tree <;> rfl
  | succ depth ih =>
    cases tree with
    | uniform => rfl
    | split due left right =>
      simp only [prepare, first]
      split <;> simp only [ih]

theorem prepare_update {tree : DeadlineTree} {depth time : ℕ} (valid : tree.Valid depth)
    (ready : tree.first depth time < 2 ^ depth) :
    (tree.prepare depth time).2 = tree.set depth (tree.first depth time) := by
  funext value
  induction depth generalizing tree with
  | zero =>
    cases tree with
    | uniform => rfl
    | split => exact False.elim valid
  | succ depth ih =>
    cases tree with
    | uniform due =>
      have h : due ≤ time := by by_contra hn; simp [first, hn] at ready
      simp only [prepare, first, if_pos h]
    | split due left right =>
      obtain ⟨_, hl, hr⟩ := valid
      by_cases h : left.least ≤ time
      · have hi := first_lt_size_of_ready hl h
        simp only [prepare, first, if_pos h, set, children, if_pos hi]
        rw [ih hl hi]
      · have hi : right.first depth time < 2 ^ depth := by
          simp only [first, if_neg h, pow_succ] at ready
          omega
        have hn : ¬ 2 ^ depth + right.first depth time < 2 ^ depth := by omega
        simp only [prepare, first, if_neg h, set, children, if_neg hn, Nat.add_sub_cancel_left]
        rw [ih hr hi]

/-- The mask identifies nonzero leaves. Values occupy consecutive 18-bit digits. -/
private def unpackSnapshot : ℕ → ℕ → ℕ → DeadlineTree × ℕ
  | 0, mask, word =>
    if mask = 0 then (.uniform 0, word)
    else (.uniform (word % 262144), word / 262144)
  | depth + 1, mask, word =>
    if mask = 0 then (.uniform 0, word)
    else
      let radix := 2 ^ (2 ^ depth)
      let left := unpackSnapshot depth (mask % radix) word
      let right := unpackSnapshot depth (mask / radix) left.2
      (join left.1 right.1, right.2)

def snapshotBlock (depth packed : ℕ) : DeadlineTree :=
  let radix := 2 ^ (2 ^ depth)
  (unpackSnapshot depth (packed % radix) (packed / radix)).1

private theorem unpackSnapshot_valid (depth mask word : ℕ) :
    (unpackSnapshot depth mask word).1.Valid depth := by
  induction depth generalizing mask word with
  | zero =>
    simp only [unpackSnapshot]
    split <;> trivial
  | succ depth ih =>
    simp only [unpackSnapshot]
    split
    · trivial
    · exact ⟨rfl, ih _ _, ih _ _⟩

theorem snapshotBlock_valid (depth packed : ℕ) : (snapshotBlock depth packed).Valid depth :=
  unpackSnapshot_valid _ _ _

/-- A decoded block paired with kernel evidence for the original packed word. -/
def ComputedSnapshotBlock (depth packed : ℕ) :=
  { tree : DeadlineTree // snapshotBlock depth packed = tree }

theorem ComputedSnapshotBlock.valid {depth packed : ℕ} (block : ComputedSnapshotBlock depth packed) :
    block.val.Valid depth := block.property ▸ snapshotBlock_valid depth packed

end DeadlineTree

theorem build_succ_of_tree {n m depth : ℕ} {tree : DeadlineTree}
    (valid : tree.Valid depth) (h : Eligible (build n) m)
    (ready : m - 1 = tree.first depth (build n).length)
    (covered : Covered (build n) m (fun k => tree.lookup depth (k - 1))) :
    build (n + 1) = m :: build n := by
  apply build_succ_of_covered h covered le_rfl
  intro k hk hkm _
  apply DeadlineTree.before_first valid
  omega

/-- Index zero represents candidate one. Used values carry a deadline at least
as large as the replay limit. Untested values start with deadline zero. -/
def ReplayValid (depth limit : ℕ) (history : List ℕ) (tree : DeadlineTree) : Prop :=
  tree.Valid depth ∧ ∀ i < 2 ^ depth,
    (i + 1 ∈ history → limit ≤ tree.lookup depth i) ∧
    (i + 1 ∉ history → BlockedUntil history (i + 1) (tree.lookup depth i))

theorem replay_empty (depth limit : ℕ) : ReplayValid depth limit [] (.uniform 0) := by
  constructor
  · cases depth <;> trivial
  · intro i hi
    constructor
    · simp
    · intro _ newer ht
      cases depth <;> simp [DeadlineTree.lookup] at ht

theorem ReplayValid.defer {depth limit i deadline : ℕ} {history : List ℕ}
    {tree : DeadlineTree} (valid : ReplayValid depth limit history tree)
    (hi : i < 2 ^ depth) (unused : i + 1 ∉ history)
    (blocked : BlockedUntil history (i + 1) deadline) :
    ReplayValid depth limit history (tree.set depth i deadline) := by
  refine ⟨tree.valid_set valid.1 i deadline, fun j hj => ?_⟩
  rw [tree.lookup_set hi hj]
  by_cases he : j = i
  · subst j
    simp [unused, blocked]
  · simpa [he] using valid.2 j hj

theorem ReplayValid.take {depth limit i : ℕ} {history : List ℕ} {tree : DeadlineTree}
    (valid : ReplayValid depth limit history tree) (hi : i < 2 ^ depth) :
    ReplayValid depth limit ((i + 1) :: history) (tree.set depth i limit) := by
  refine ⟨tree.valid_set valid.1 i limit, fun j hj => ?_⟩
  rw [tree.lookup_set hi hj]
  by_cases he : j = i
  · subst j
    simp
  · have hne : j + 1 ≠ i + 1 := by omega
    rw [if_neg he, List.mem_cons, or_iff_right hne]
    exact ⟨(valid.2 j hj).1, fun h => ((valid.2 j hj).2 h).cons (i + 1)⟩

theorem ReplayValid.first_unused {depth limit : ℕ} {history : List ℕ} {tree : DeadlineTree}
    (valid : ReplayValid depth limit history tree) (ht : history.length < limit)
    (hi : tree.first depth history.length < 2 ^ depth) :
    tree.first depth history.length + 1 ∉ history := by
  intro used
  have hd := (valid.2 _ hi).1 used
  have hr := DeadlineTree.first_ready valid.1 hi
  omega

theorem ReplayValid.build_succ {depth limit n i : ℕ} {tree : DeadlineTree}
    (valid : ReplayValid depth limit (build n) tree) (hi : i < 2 ^ depth)
    (first : i = tree.first depth (build n).length) (eligible : Eligible (build n) (i + 1)) :
    build (n + 1) = (i + 1) :: build n := by
  apply build_succ_of_tree valid.1 eligible (by simpa using first)
  intro k hk hki
  by_cases h : k ∈ build n
  · exact Or.inl h
  · have hidx : k - 1 < 2 ^ depth := by omega
    have he : k - 1 + 1 = k := by omega
    exact Or.inr (by simpa only [he] using (valid.2 (k - 1) hidx).2 (by simpa only [he] using h))

theorem blockedUntil_of_lastFactor {history : List ℕ} {last : ℕ → ℕ} {p m : ℕ}
    (h : LastFactors history last) (hp : p.Prime) (hm : p ∣ m) (seen : last p ≠ 0) :
    BlockedUntil history m (last p + m) := by
  rcases (h p hp).2 with hz | ⟨i, hi, hd, he⟩
  · exact (seen hz).elim
  · rw [he]
    exact blockedUntil_of_index hi (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hm, hd⟩)

/-- The factor list may contain repeated primes, so its product is the candidate. -/
def Factors (m : ℕ) (ps : List ℕ) : Prop :=
  ps.prod = m ∧ ∀ p ∈ ps, Nat.Prime p

theorem Factors.mem_iff {m p : ℕ} {ps : List ℕ} (h : Factors m ps) (hp : p.Prime) :
    p ∈ ps ↔ p ∣ m := by
  rw [← h.1]
  refine ⟨List.dvd_prod, ?_⟩
  have hall := h.2
  clear h
  induction ps with
  | nil => simp [hp.not_dvd_one]
  | cons q qs ih =>
    intro hd
    rcases hp.dvd_mul.mp hd with hd | hd
    · have hq := hall q List.mem_cons_self
      exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd))
    · exact List.mem_cons_of_mem q (ih (fun r hr => hall r (List.mem_cons_of_mem q hr)) hd)

def blocker (last : ℕ → ℕ) (time m : ℕ) (ps : List ℕ) : Option ℕ :=
  ps.find? fun p => last p != 0 && time < last p + m

theorem eligible_of_no_blocker {history : List ℕ} {last : ℕ → ℕ} {m : ℕ} {ps : List ℕ}
    (h : LastFactors history last) (factors : Factors m ps)
    (positive : 0 < m) (unused : m ∉ history)
    (ready : blocker last history.length m ps = none) : Eligible history m := by
  apply (eligible_iff_deadline h m).mpr
  refine ⟨positive, unused, fun p hp hd => ?_⟩
  have hn := List.find?_eq_none.mp ready p ((factors.mem_iff hp).mpr hd)
  by_cases hz : last p = 0
  · exact Or.inl hz
  · exact Or.inr (by simpa [hz] using hn)

theorem blocked_of_blocker {history : List ℕ} {last : ℕ → ℕ} {m p : ℕ} {ps : List ℕ}
    (h : LastFactors history last) (factors : Factors m ps)
    (found : blocker last history.length m ps = some p) :
    BlockedUntil history m (last p + m) ∧ history.length < last p + m := by
  have hp := factors.2 p (List.mem_of_find?_eq_some found)
  have ht : last p ≠ 0 ∧ history.length < last p + m := by
    simpa using List.find?_some found
  exact ⟨blockedUntil_of_lastFactor h hp ((factors.mem_iff hp).mp (List.mem_of_find?_eq_some found))
    ht.1, ht.2⟩

/-- The first five primes block most deferred candidates. Test them before factoring. -/
def smallBlocker (last : ℕ → ℕ) (time m : ℕ) : Option ℕ :=
  [2, 3, 5, 7, 11].find? fun p => m % p == 0 && last p != 0 && time < last p + m

def candidateBlocker (last : ℕ → ℕ) (time m : ℕ) (factor : ℕ → List ℕ) : Option ℕ :=
  match smallBlocker last time m with
  | some p => some p
  | none => blocker last time m (factor m)

theorem candidateBlocker_none {last : ℕ → ℕ} {time m : ℕ} {factor : ℕ → List ℕ}
    (h : candidateBlocker last time m factor = none) : blocker last time m (factor m) = none := by
  unfold candidateBlocker at h
  split at h
  · contradiction
  · exact h

theorem blocked_of_candidateBlocker {history : List ℕ} {last : ℕ → ℕ} {m p : ℕ}
    {factor : ℕ → List ℕ} (h : LastFactors history last) (factors : Factors m (factor m))
    (found : candidateBlocker last history.length m factor = some p) :
    BlockedUntil history m (last p + m) := by
  unfold candidateBlocker at found
  split at found
  · rename_i q hq
    cases found
    have mem : p ∈ [2, 3, 5, 7, 11] := List.mem_of_find?_eq_some hq
    have prime : p.Prime := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl <;> decide
    have hb : (m % p = 0 ∧ last p ≠ 0) ∧ history.length < last p + m := by
      simpa using List.find?_some hq
    exact blockedUntil_of_lastFactor h prime (Nat.dvd_of_mod_eq_zero hb.1.1) hb.1.2
  · exact (blocked_of_blocker h factors found).1

theorem lastFactors_empty : LastFactors [] (fun _ => 0) := by
  intro p hp
  simp

/-- Write the new position only to the listed prime factors. -/
def markFactors (position : ℕ) (ps : List ℕ) (last : ℕ → ℕ) : ℕ → ℕ :=
  fun p => if ps.contains p then position else last p

theorem lastFactors_mark {history : List ℕ} {last : ℕ → ℕ} {m : ℕ} {ps : List ℕ}
    (h : LastFactors history last) (factors : Factors m ps) :
    LastFactors (m :: history) (markFactors (history.length + 1) ps last) := by
  intro p hp
  simpa only [markFactors, List.contains_iff_mem, factors.mem_iff hp] using lastFactors_cons h m p hp

def lastAt (depth : ℕ) (tree : DeadlineTree) (p : ℕ) : ℕ :=
  if 0 < p ∧ p ≤ 2 ^ depth then tree.lookup depth (p - 1) else 0

def writeFactors (depth position : ℕ) : List ℕ → DeadlineTree → DeadlineTree
  | [], tree => tree
  | p :: ps, tree => writeFactors depth position ps (tree.set depth (p - 1) position)

theorem lastAt_writeFactors {depth position : ℕ} {ps : List ℕ} (tree : DeadlineTree)
    (bounds : ∀ q ∈ ps, 0 < q ∧ q ≤ 2 ^ depth) (p : ℕ) :
    lastAt depth (writeFactors depth position ps tree) p =
      markFactors position ps (lastAt depth tree) p := by
  induction ps generalizing tree with
  | nil => simp [writeFactors, markFactors]
  | cons q qs ih =>
    have hq := bounds q List.mem_cons_self
    have hqs : ∀ r ∈ qs, 0 < r ∧ r ≤ 2 ^ depth :=
      fun r hr => bounds r (List.mem_cons_of_mem q hr)
    rw [writeFactors, ih _ hqs]
    by_cases h : p ∈ qs
    · simp [markFactors, h]
    · by_cases he : p = q
      · subst p
        have hi : q - 1 < 2 ^ depth := by omega
        simp [markFactors, h, lastAt, hq, tree.lookup_set hi hi]
      · by_cases hp : 0 < p ∧ p ≤ 2 ^ depth
        · have hi : q - 1 < 2 ^ depth := by omega
          have hj : p - 1 < 2 ^ depth := by omega
          have hne : p - 1 ≠ q - 1 := by omega
          simp [markFactors, h, he, lastAt, hp, tree.lookup_set hi hj, hne]
        · simp [markFactors, h, he, lastAt, hp]

structure ReplayState where
  history : List ℕ
  deadlines : DeadlineTree
  lastPositions : DeadlineTree
  deriving DecidableEq

def ReplayState.initial : ReplayState := ⟨[], .uniform 0, .uniform 0⟩

def ReplayState.Sound (depth limit n : ℕ) (state : ReplayState) : Prop :=
  state.history = build n ∧ ReplayValid depth limit state.history state.deadlines ∧
  LastFactors state.history (lastAt depth state.lastPositions)

theorem initial_sound (depth limit : ℕ) : ReplayState.initial.Sound depth limit 0 := by
  refine ⟨rfl, replay_empty depth limit, ?_⟩
  have he : lastAt depth (.uniform 0) = fun _ => 0 := by
    funext p
    cases depth <;> simp [lastAt, DeadlineTree.lookup]
  simpa only [ReplayState.initial, he] using lastFactors_empty

theorem build_length (n : ℕ) : (build n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [build, List.length_cons, ih]

/-- Process the first candidate with an expired deadline, if one exists. -/
private def ReplayState.stepAt (depth limit : ℕ) (factor : ℕ → List ℕ) (time i : ℕ)
    (record : ℕ → DeadlineTree) (state : ReplayState) : Option (Bool × ReplayState) :=
  if i < 2 ^ depth then
    let m := i + 1
    let last := lastAt depth state.lastPositions
    match candidateBlocker last time m factor with
    | some p =>
      some (false, { state with deadlines := record (last p + m) })
    | none =>
      some (true, ⟨m :: state.history, record limit,
        writeFactors depth (time + 1) (factor m) state.lastPositions⟩)
  else none

def ReplayState.step (depth limit : ℕ) (factor : ℕ → List ℕ) (time : ℕ)
    (state : ReplayState) : Option (Bool × ReplayState) :=
  let ready := state.deadlines.prepare depth time
  state.stepAt depth limit factor time ready.1 ready.2

theorem ReplayState.step_sound {depth limit n : ℕ} {factor : ℕ → List ℕ}
    {state next : ReplayState} {taken : Bool} (sound : state.Sound depth limit n)
    (ht : n < limit) (hf : ∀ m, 0 < m → m ≤ 2 ^ depth → Factors m (factor m))
    (step : state.step depth limit factor n = some (taken, next)) :
    next.Sound depth limit (if taken then n + 1 else n) := by
  obtain ⟨history, valid, last⟩ := sound
  have hlen : state.history.length = n := history ▸ build_length n
  have htHistory := hlen.symm ▸ ht
  let i := state.deadlines.first depth state.history.length
  have hs : state.step depth limit factor state.history.length = some (taken, next) := by simpa only [hlen] using step
  unfold ReplayState.step ReplayState.stepAt at hs
  dsimp only at hs
  rw [DeadlineTree.prepare_first] at hs
  change (if i < 2 ^ depth then _ else none) = some (taken, next) at hs
  split at hs
  · rename_i hi
    rw [DeadlineTree.prepare_update valid.1 hi] at hs
    have factors := hf (i + 1) (by omega) (by omega)
    have unused := valid.first_unused htHistory hi
    split at hs
    · rename_i p hp
      cases hs
      exact ⟨history, valid.defer hi unused (blocked_of_candidateBlocker last factors hp), last⟩
    · rename_i hp
      cases hs
      have eligible := eligible_of_no_blocker last factors (by omega) unused (candidateBlocker_none hp)
      have greedy : build (n + 1) = (i + 1) :: state.history := by
        rw [history] at valid eligible ⊢
        exact valid.build_succ hi (by simp only [i, history]) eligible
      refine ⟨greedy.symm, valid.take hi, ?_⟩
      have bounds : ∀ q ∈ factor (i + 1), 0 < q ∧ q ≤ 2 ^ depth := by
        intro q hq
        have prime := factors.2 q hq
        exact ⟨prime.pos, le_trans (Nat.le_of_dvd (by omega) ((factors.mem_iff prime).mp hq))
          (by omega)⟩
      have he := funext (lastAt_writeFactors (position := state.history.length + 1)
        state.lastPositions bounds)
      exact he ▸ lastFactors_mark last factors
  · simp at hs

/-- A lane contains increasing candidate values. When all values in the lane
share a prime, its last occurrence supplies a cutoff for the whole lane. -/
def laneFirst (depth time lastPosition : ℕ) (tree : DeadlineTree) (value : ℕ → ℕ) : ℕ :=
  let first := tree.first depth time
  if first < 2 ^ depth ∧ (lastPosition = 0 ∨ lastPosition + value first ≤ time)
    then first
    else 2 ^ depth

theorem before_laneFirst {depth time lastPosition i : ℕ} {tree : DeadlineTree}
    {value : ℕ → ℕ} (valid : tree.Valid depth) (ordered : Monotone value)
    (inside : i < 2 ^ depth) (before : i < laneFirst depth time lastPosition tree value) :
    time < tree.lookup depth i ∨ (lastPosition ≠ 0 ∧ time < lastPosition + value i) := by
  let first := tree.first depth time
  by_cases earlier : i < first
  · exact Or.inl (DeadlineTree.before_first valid earlier)
  · unfold laneFirst at before
    change i < (if first < 2 ^ depth ∧ (lastPosition = 0 ∨ lastPosition + value first ≤ time)
      then first else 2 ^ depth) at before
    have rejected : ¬ (first < 2 ^ depth ∧ (lastPosition = 0 ∨ lastPosition + value first ≤ time)) :=
      fun h => earlier (by simpa only [if_pos h] using before)
    have hfirst : first < 2 ^ depth := (le_of_not_gt earlier).trans_lt inside
    have rejectedTime := not_or.mp (fun h => rejected ⟨hfirst, h⟩)
    have hle := ordered (le_of_not_gt earlier)
    exact Or.inr ⟨rejectedTime.1, by omega⟩

theorem laneFirst_ready {depth time lastPosition : ℕ} {tree : DeadlineTree}
    {value : ℕ → ℕ} (valid : tree.Valid depth)
    (ready : laneFirst depth time lastPosition tree value < 2 ^ depth) :
    tree.lookup depth (laneFirst depth time lastPosition tree value) ≤ time ∧
      (lastPosition = 0 ∨ lastPosition + value (laneFirst depth time lastPosition tree value) ≤ time) := by
  unfold laneFirst at ready ⊢
  dsimp only at ready ⊢
  split at ready
  · rename_i h
    rw [if_pos h]
    exact ⟨DeadlineTree.first_ready valid ready, h.2⟩
  · exact (Nat.lt_irrefl _ ready).elim

theorem lanePrime_blocked {history : List ℕ} {last : ℕ → ℕ} {m p : ℕ}
    (valid : LastFactors history last) (prime : p.Prime) (divides : p ∣ m)
    (seen : last p ≠ 0) (blocked : history.length < last p + m) :
    ¬ Eligible history m := by
  have h := blockedUntil_of_lastFactor valid prime divides seen
  simpa only [List.nil_append] using h [] (by simpa only [List.nil_append] using blocked)

inductive ResidueLane where
  | even
  | oddMultipleOfThree
  | coprimeToSix
  deriving DecidableEq

def ResidueLane.value : ResidueLane → ℕ → ℕ
  | .even, i => 2 * (i + 1)
  | .oddMultipleOfThree, i => 6 * i + 3
  | .coprimeToSix, i => 3 * i + i % 2 + 1

def ResidueLane.ofCandidate (m : ℕ) : ResidueLane :=
  if m % 2 = 0 then .even
  else if m % 3 = 0 then .oddMultipleOfThree
  else .coprimeToSix

def ResidueLane.index (lane : ResidueLane) (m : ℕ) : ℕ :=
  match lane with
  | .even => m / 2 - 1
  | .oddMultipleOfThree => m / 6
  | .coprimeToSix => m / 3

theorem ResidueLane.value_index {m : ℕ} (hm : 0 < m) :
    (ofCandidate m).value ((ofCandidate m).index m) = m := by
  unfold ofCandidate
  split
  · simp only [value, index]
    omega
  · split <;> simp only [value, index] <;> omega

theorem ResidueLane.index_lt_size {m depth : ℕ} (hm : 0 < m) (bound : m ≤ 2 ^ (depth + 1)) :
    (ofCandidate m).index m < 2 ^ depth := by
  rw [pow_succ] at bound
  unfold ofCandidate
  split
  · simp only [index]
    have hpos : 0 < 2 ^ depth := by positivity
    omega
  · split <;> simp only [index] <;> omega

theorem ResidueLane.ofCandidate_value (lane : ResidueLane) (i : ℕ) :
    ofCandidate (lane.value i) = lane := by
  cases lane with
  | even =>
    have h : 2 * (i + 1) % 2 = 0 := by omega
    simp [ofCandidate, value, h]
  | oddMultipleOfThree =>
    have h₂ : (6 * i + 3) % 2 ≠ 0 := by omega
    have h₃ : (6 * i + 3) % 3 = 0 := by omega
    simp [ofCandidate, value, h₂, h₃]
  | coprimeToSix =>
    have h₂ : (3 * i + i % 2 + 1) % 2 ≠ 0 := by omega
    have h₃ : (3 * i + i % 2 + 1) % 3 ≠ 0 := by omega
    simp [ofCandidate, value, h₂, h₃]

theorem ResidueLane.index_value (lane : ResidueLane) (i : ℕ) :
    lane.index (lane.value i) = i := by
  cases lane <;> simp only [index, value] <;> omega

theorem ResidueLane.value_inj {a b : ResidueLane} {i j : ℕ} (same : a.value i = b.value j) :
    a = b ∧ i = j := by
  have lane : a = b := by
    simpa only [ofCandidate_value] using congrArg ofCandidate same
  subst b
  exact ⟨rfl, by simpa only [index_value] using congrArg (a.index) same⟩

theorem ResidueLane.ordered (lane : ResidueLane) : Monotone lane.value := by
  intro i j h
  rcases Nat.eq_or_lt_of_le h with rfl | lt
  · rfl
  · cases lane <;> simp only [value] <;> omega

def ResidueLane.lastPosition (last : ℕ → ℕ) : ResidueLane → ℕ
  | .even => last 2
  | .oddMultipleOfThree => last 3
  | .coprimeToSix => 0

theorem ResidueLane.cutoff_blocked {history : List ℕ} {last : ℕ → ℕ}
    (valid : LastFactors history last) (lane : ResidueLane) (i : ℕ)
    (seen : lane.lastPosition last ≠ 0)
    (late : history.length < lane.lastPosition last + lane.value i) :
    ¬ Eligible history (lane.value i) := by
  cases lane with
  | even =>
    exact lanePrime_blocked valid Nat.prime_two (dvd_mul_right 2 (i + 1)) seen late
  | oddMultipleOfThree =>
    have hd : 3 ∣ 6 * i + 3 := ⟨2 * i + 1, by omega⟩
    exact lanePrime_blocked valid Nat.prime_three hd seen late
  | coprimeToSix => exact (seen rfl).elim

def LaneCoverage (depth : ℕ) (history : List ℕ) (trees : ResidueLane → DeadlineTree) : Prop :=
  ∀ (lane : ResidueLane) i, i < 2 ^ depth → lane.value i ∈ history ∨
    BlockedUntil history (lane.value i) ((trees lane).lookup depth i)

theorem build_succ_of_lanes {n m depth : ℕ} {last : ℕ → ℕ} {trees : ResidueLane → DeadlineTree}
    (h : Eligible (build n) m) (hm : m ≤ 2 ^ (depth + 1))
    (lastValid : LastFactors (build n) last)
    (valid : ∀ lane, (trees lane).Valid depth)
    (covered : LaneCoverage depth (build n) trees)
    (least : ∀ (lane : ResidueLane), m ≤ lane.value
      (laneFirst depth (build n).length (lane.lastPosition last) (trees lane) lane.value)) :
    build (n + 1) = m :: build n := by
  apply build_succ_of_least h
  intro k hk heligible
  let lane := ResidueLane.ofCandidate k
  let i := lane.index k
  have he : lane.value i = k := ResidueLane.value_index heligible.1
  have inside : i < 2 ^ depth :=
    ResidueLane.index_lt_size heligible.1 (lt_of_lt_of_le hk hm).le
  have before : i < laneFirst depth (build n).length (lane.lastPosition last)
      (trees lane) lane.value := by
    by_contra! hle
    have hu := lane.ordered hle
    have hl := least lane
    omega
  have hki : Eligible (build n) (lane.value i) := he ▸ heligible
  rcases before_laneFirst (valid lane) lane.ordered inside before with deadline | ⟨seen, late⟩
  · rcases covered lane i inside with used | blocked
    · exact hki.2.1 used
    · exact blocked [] (by simpa only [List.nil_append] using deadline)
        (by simpa only [List.nil_append] using hki)
  · exact lane.cutoff_blocked lastValid i seen late hki

theorem LaneCoverage.defer {depth : ℕ} {history : List ℕ} {trees : ResidueLane → DeadlineTree}
    (covered : LaneCoverage depth history trees) (lane : ResidueLane) {i deadline : ℕ}
    (inside : i < 2 ^ depth) (blocked : BlockedUntil history (lane.value i) deadline) :
    LaneCoverage depth history (Function.update trees lane ((trees lane).set depth i deadline)) := by
  intro l j hj
  by_cases hl : l = lane
  · subst l
    rw [Function.update_self, DeadlineTree.lookup_set _ inside hj]
    by_cases h : j = i
    · subst j
      exact Or.inr (by simpa using blocked)
    · simpa only [if_neg h] using covered lane j hj
  · simpa only [Function.update_of_ne hl] using covered l j hj

theorem LaneCoverage.take {depth limit : ℕ} {history : List ℕ} {trees : ResidueLane → DeadlineTree}
    (covered : LaneCoverage depth history trees) (lane : ResidueLane) {i : ℕ}
    (inside : i < 2 ^ depth) :
    LaneCoverage depth (lane.value i :: history)
      (Function.update trees lane ((trees lane).set depth i limit)) := by
  intro l j hj
  have old := covered l j hj
  by_cases hl : l = lane
  · subst l
    rw [Function.update_self, DeadlineTree.lookup_set _ inside hj]
    by_cases h : j = i
    · subst j
      exact Or.inl List.mem_cons_self
    · rw [if_neg h]
      exact old.elim (fun used => Or.inl (List.mem_cons_of_mem _ used)) (fun blocked => Or.inr (blocked.cons _))
  · rw [Function.update_of_ne hl]
    exact old.elim (fun used => Or.inl (List.mem_cons_of_mem _ used)) (fun blocked => Or.inr (blocked.cons _))

structure LaneTrees where
  evens : DeadlineTree
  oddMultiples : DeadlineTree
  coprime : DeadlineTree
  deriving DecidableEq

def LaneTrees.get (trees : LaneTrees) : ResidueLane → DeadlineTree
  | .even => trees.evens
  | .oddMultipleOfThree => trees.oddMultiples
  | .coprimeToSix => trees.coprime

def LaneTrees.initial : LaneTrees := ⟨.uniform 0, .uniform 0, .uniform 0⟩

def LaneTrees.set (trees : LaneTrees) (lane : ResidueLane) (tree : DeadlineTree) : LaneTrees :=
  match lane with
  | .even => { trees with evens := tree }
  | .oddMultipleOfThree => { trees with oddMultiples := tree }
  | .coprimeToSix => { trees with coprime := tree }

theorem LaneTrees.get_set (trees : LaneTrees) (lane : ResidueLane) (tree : DeadlineTree) :
    (trees.set lane tree).get = Function.update trees.get lane tree := by
  funext k
  cases lane <;> cases k <;> simp [LaneTrees.set, LaneTrees.get, Function.update]

def LaneTrees.headIndex (trees : LaneTrees) (depth time : ℕ) (last : ℕ → ℕ)
    (lane : ResidueLane) : ℕ :=
  laneFirst depth time (lane.lastPosition last) (trees.get lane) lane.value

def chooseLane (head : ResidueLane → ℕ) : ResidueLane × ℕ :=
  let twice := head .even
  let thrice := head .oddMultipleOfThree
  let rest := head .coprimeToSix
  let a := ResidueLane.even.value twice
  let b := ResidueLane.oddMultipleOfThree.value thrice
  let c := ResidueLane.coprimeToSix.value rest
  if a ≤ b ∧ a ≤ c then (.even, twice)
  else if b ≤ c then (.oddMultipleOfThree, thrice)
  else (.coprimeToSix, rest)

def LaneTrees.pick (trees : LaneTrees) (depth time : ℕ) (last : ℕ → ℕ) : ResidueLane × ℕ :=
  chooseLane (trees.headIndex depth time last)

theorem LaneTrees.pick_spec (trees : LaneTrees) (depth time : ℕ) (last : ℕ → ℕ) :
    let pick := trees.pick depth time last
    pick.2 = trees.headIndex depth time last pick.1 ∧
      ∀ (lane : ResidueLane), pick.1.value pick.2 ≤ lane.value (trees.headIndex depth time last lane) := by
  unfold pick chooseLane
  dsimp only
  split
  · rename_i h
    refine ⟨rfl, ?_⟩
    intro lane
    cases lane <;> dsimp only
    · exact le_rfl
    · exact h.1
    · exact h.2
  · rename_i h
    split
    · rename_i hbc
      refine ⟨rfl, ?_⟩
      intro lane
      cases lane <;> dsimp only
      · omega
      · exact le_rfl
      · exact hbc
    · rename_i hbc
      refine ⟨rfl, ?_⟩
      intro lane
      cases lane <;> dsimp only
      · omega
      · omega
      · exact le_rfl

def LaneValid (depth limit : ℕ) (history : List ℕ) (trees : LaneTrees) : Prop :=
  (∀ lane, (trees.get lane).Valid depth) ∧ LaneCoverage depth history trees.get ∧
  ∀ (lane : ResidueLane) i, i < 2 ^ depth → lane.value i ∈ history →
    limit ≤ (trees.get lane).lookup depth i

theorem LaneValid.initial (depth limit : ℕ) : LaneValid depth limit [] LaneTrees.initial := by
  refine ⟨?_, ?_, by simp⟩
  · intro lane
    cases lane <;> cases depth <;> trivial
  · intro lane i hi
    right
    intro newer ht
    cases lane <;> cases depth <;> simp [LaneTrees.initial, LaneTrees.get, DeadlineTree.lookup] at ht

theorem LaneValid.defer {depth limit i deadline : ℕ} {history : List ℕ} {trees : LaneTrees}
    (valid : LaneValid depth limit history trees) (lane : ResidueLane) (inside : i < 2 ^ depth)
    (unused : lane.value i ∉ history) (blocked : BlockedUntil history (lane.value i) deadline) :
    LaneValid depth limit history (trees.set lane ((trees.get lane).set depth i deadline)) := by
  unfold LaneValid
  rw [LaneTrees.get_set]
  refine ⟨?_, valid.2.1.defer lane inside blocked, ?_⟩
  · intro l
    by_cases h : l = lane
    · subst l
      simpa only [Function.update_self] using DeadlineTree.valid_set (valid.1 lane) i deadline
    · simpa only [Function.update_of_ne h] using valid.1 l
  · intro l j hj used
    by_cases hl : l = lane
    · subst l
      rw [Function.update_self, DeadlineTree.lookup_set _ inside hj]
      have he : j ≠ i := fun h => unused (h ▸ used)
      simpa only [if_neg he] using valid.2.2 lane j hj used
    · simpa only [Function.update_of_ne hl] using valid.2.2 l j hj used

theorem LaneValid.take {depth limit i : ℕ} {history : List ℕ} {trees : LaneTrees}
    (valid : LaneValid depth limit history trees) (lane : ResidueLane) (inside : i < 2 ^ depth) :
    LaneValid depth limit (lane.value i :: history) (trees.set lane ((trees.get lane).set depth i limit)) := by
  unfold LaneValid
  rw [LaneTrees.get_set]
  refine ⟨?_, valid.2.1.take lane inside, ?_⟩
  · intro l
    by_cases h : l = lane
    · subst l
      simpa only [Function.update_self] using DeadlineTree.valid_set (valid.1 lane) i limit
    · simpa only [Function.update_of_ne h] using valid.1 l
  · intro l j hj used
    rcases List.mem_cons.mp used with eq | old
    · obtain ⟨rfl, rfl⟩ := ResidueLane.value_inj eq
      rw [Function.update_self, DeadlineTree.lookup_set _ inside hj, if_pos rfl]
    · by_cases hl : l = lane
      · subst l
        rw [Function.update_self, DeadlineTree.lookup_set _ inside hj]
        split
        · exact le_rfl
        · exact valid.2.2 lane j hj old
      · simpa only [Function.update_of_ne hl] using valid.2.2 l j hj old

theorem LaneValid.unused {depth limit : ℕ} {history : List ℕ} {trees : LaneTrees} {last : ℕ → ℕ}
    (valid : LaneValid depth limit history trees) (ht : history.length < limit)
    (lane : ResidueLane) (h : trees.headIndex depth history.length last lane < 2 ^ depth) :
    lane.value (trees.headIndex depth history.length last lane) ∉ history := by
  intro used
  have hd := valid.2.2 lane _ h used
  have hr := (laneFirst_ready (valid.1 lane) h).1
  unfold LaneTrees.headIndex at hd
  omega

structure LaneReplayState where
  history : List ℕ
  queues : LaneTrees
  lastPositions : DeadlineTree
  deriving DecidableEq

def LaneReplayState.initial : LaneReplayState := ⟨[], LaneTrees.initial, .uniform 0⟩

def LaneReplayState.Sound (depth limit n : ℕ) (state : LaneReplayState) : Prop :=
  state.history = build n ∧ LaneValid depth limit state.history state.queues ∧
  LastFactors state.history (lastAt (depth + 1) state.lastPositions)

theorem LaneReplayState.initial_sound (depth limit : ℕ) :
    LaneReplayState.initial.Sound depth limit 0 :=
  ⟨rfl, LaneValid.initial depth limit, (A381616Certificate.initial_sound (depth + 1) limit).2.2⟩

def LaneReplayState.step (depth limit : ℕ) (factor : ℕ → List ℕ) (time : ℕ)
    (state : LaneReplayState) : Option (Bool × LaneReplayState) :=
  let last := lastAt (depth + 1) state.lastPositions
  let chosen := state.queues.pick depth time last
  let lane := chosen.1
  let i := chosen.2
  let m := lane.value i
  if i < 2 ^ depth ∧ m ≤ 2 ^ (depth + 1) then
    let tree := state.queues.get lane
    match candidateBlocker last time m factor with
    | some p =>
      some (false, { state with queues := state.queues.set lane (tree.set depth i (last p + m)) })
    | none =>
      some (true, ⟨m :: state.history, state.queues.set lane (tree.set depth i limit),
        writeFactors (depth + 1) (time + 1) (factor m) state.lastPositions⟩)
  else none

theorem LaneReplayState.step_sound {depth limit n : ℕ} {factor : ℕ → List ℕ}
    {state next : LaneReplayState} {taken : Bool} (sound : state.Sound depth limit n)
    (ht : n < limit) (hf : ∀ m, 0 < m → m ≤ 2 ^ (depth + 1) → Factors m (factor m))
    (step : state.step depth limit factor n = some (taken, next)) :
    next.Sound depth limit (if taken then n + 1 else n) := by
  obtain ⟨history, valid, lastValid⟩ := sound
  have hlen : state.history.length = n := history ▸ build_length n
  let last := lastAt (depth + 1) state.lastPositions
  let chosen := state.queues.pick depth state.history.length last
  let lane := chosen.1
  let i := chosen.2
  let m := lane.value i
  have spec := state.queues.pick_spec depth state.history.length last
  have head : i = state.queues.headIndex depth state.history.length last lane := spec.1
  have hs : state.step depth limit factor state.history.length = some (taken, next) := by
    simpa only [hlen] using step
  unfold LaneReplayState.step at hs
  dsimp only at hs
  change (if i < 2 ^ depth ∧ m ≤ 2 ^ (depth + 1) then _ else none) = some (taken, next) at hs
  split at hs
  · rename_i hbounds
    have positive : 0 < m := by
      change 0 < lane.value i
      cases lane <;> simp [ResidueLane.value]
    have factors := hf m positive hbounds.2
    have unused : m ∉ state.history := by
      have hh := valid.unused (last := last) (hlen.symm ▸ ht) lane (head ▸ hbounds.1)
      simpa only [m, ← head] using hh
    split at hs
    · rename_i p hp
      cases hs
      exact ⟨history, valid.defer lane hbounds.1 unused (blocked_of_candidateBlocker lastValid factors hp),
        lastValid⟩
    · rename_i hp
      cases hs
      have eligible := eligible_of_no_blocker lastValid factors positive unused (candidateBlocker_none hp)
      have least : ∀ (l : ResidueLane), m ≤ l.value
          (laneFirst depth state.history.length (l.lastPosition last) (state.queues.get l) l.value) :=
        spec.2
      have greedy : build (n + 1) = m :: state.history := by
        rw [history] at eligible lastValid valid least ⊢
        exact build_succ_of_lanes eligible hbounds.2 lastValid valid.1 valid.2.1 least
      refine ⟨greedy.symm, valid.take lane hbounds.1, ?_⟩
      have bounds : ∀ q ∈ factor m, 0 < q ∧ q ≤ 2 ^ (depth + 1) := by
        intro q hq
        have prime := factors.2 q hq
        exact ⟨prime.pos, (Nat.le_of_dvd positive ((factors.mem_iff prime).mp hq)).trans hbounds.2⟩
      have he := funext (lastAt_writeFactors (position := state.history.length + 1)
        state.lastPositions bounds)
      exact he ▸ lastFactors_mark lastValid factors
  · simp at hs

def LaneReplayState.run (depth limit : ℕ) (factor : ℕ → List ℕ) :
    ℕ → ℕ → LaneReplayState → ℕ × LaneReplayState
  | 0, n, state => (n, state)
  | fuel + 1, n, state =>
    if n < limit then
      match state.step depth limit factor n with
      | none => (n, state)
      | some (taken, next) => run depth limit factor fuel (if taken then n + 1 else n) next
    else (n, state)

theorem LaneReplayState.run_sound {depth limit : ℕ} {factor : ℕ → List ℕ}
    (hf : ∀ m, 0 < m → m ≤ 2 ^ (depth + 1) → Factors m (factor m))
    (fuel n : ℕ) (state : LaneReplayState) (sound : state.Sound depth limit n) :
    let result := state.run depth limit factor fuel n
    result.2.Sound depth limit result.1 := by
  induction fuel generalizing n state with
  | zero => exact sound
  | succ fuel ih =>
    simp only [run]
    split
    · rename_i ht
      split
      · exact sound
      · exact ih _ _ (step_sound sound ht hf (by assumption))
    · exact sound

/-- Verify a saved tree's minima and check every nonzero leaf. -/
def DeadlineTree.checkLeaves (check : ℕ → ℕ → Bool) : ℕ → ℕ → DeadlineTree → Bool
  | depth, start, .uniform due =>
      due == 0 || (depth == 0 && check start due)
  | 0, _, .split _ _ _ => false
  | depth + 1, start, .split due left right =>
      due == min left.least right.least && left.checkLeaves check depth start &&
        right.checkLeaves check depth (start + 2 ^ depth)

theorem DeadlineTree.checkLeaves_sound {check : ℕ → ℕ → Bool} {depth start : ℕ}
    {tree : DeadlineTree} (checked : tree.checkLeaves check depth start = true) :
    tree.Valid depth ∧
      ∀ i < 2 ^ depth, tree.lookup depth i = 0 ∨ check (start + i) (tree.lookup depth i) = true := by
  induction depth generalizing start tree with
  | zero =>
    cases tree with
    | uniform due =>
      have h : due = 0 ∨ check start due = true := by simpa [checkLeaves] using checked
      refine ⟨trivial, fun i hi => ?_⟩
      have hz : i = 0 := by simpa using hi
      simpa [hz, lookup] using h
    | split => simp [checkLeaves] at checked
  | succ depth ih =>
    cases tree with
    | uniform due =>
      have hz : due = 0 := by simpa [checkLeaves] using checked
      exact ⟨trivial, fun i _ => Or.inl (by simpa [lookup] using hz)⟩
    | split due left right =>
      simp only [checkLeaves, Bool.and_eq_true, beq_iff_eq] at checked
      obtain ⟨⟨minimum, hl⟩, hr⟩ := checked
      obtain ⟨vl, fl⟩ := ih hl
      obtain ⟨vr, fr⟩ := ih hr
      refine ⟨⟨minimum, vl, vr⟩, fun i hi => ?_⟩
      by_cases h : i < 2 ^ depth
      · simpa only [lookup, if_pos h] using fl i h
      · rw [lookup, if_neg h]
        have inside : i - 2 ^ depth < 2 ^ depth := by rw [pow_succ] at hi; omega
        have offset : start + 2 ^ depth + (i - 2 ^ depth) = start + i := by omega
        simpa only [offset] using fr (i - 2 ^ depth) inside

def checkSavedDeadline (time : ℕ) (used : ℕ → Bool) (last : ℕ → ℕ)
    (factor : ℕ → List ℕ) (m due : ℕ) : Bool :=
  decide (due ≤ time) || used m ||
    (factor m).any (fun p => last p != 0 && due ≤ last p + m)

theorem savedDeadline_sound {history : List ℕ} {used : ℕ → Bool} {last : ℕ → ℕ}
    {factor : ℕ → List ℕ} {m due : ℕ}
    (usedSound : ∀ k, used k = true → k ∈ history) (lastValid : LastFactors history last)
    (factors : Factors m (factor m))
    (checked : checkSavedDeadline history.length used last factor m due = true) :
    m ∈ history ∨ BlockedUntil history m due := by
  simp only [checkSavedDeadline, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at checked
  rcases checked with (expired | usedYes) | ⟨p, mem, ready⟩
  · right
    intro newer ht
    simp only [List.length_append] at ht
    omega
  · exact Or.inl (usedSound _ usedYes)
  · have hp := factors.2 p mem
    have includes := (factors.mem_iff hp).mp mem
    have hs : last p ≠ 0 ∧ due ≤ last p + m := by simpa using ready
    right
    intro newer ht
    exact blockedUntil_of_lastFactor lastValid hp includes hs.1 newer (ht.trans_le hs.2)

def savedQueuesProtected (depth limit : ℕ) (history : List ℕ) (trees : LaneTrees) : Bool :=
  history.all fun m =>
    let lane := ResidueLane.ofCandidate m
    let i := lane.index m
    i < 2 ^ depth && limit ≤ (trees.get lane).lookup depth i

theorem savedQueuesProtected_append (depth limit : ℕ) (left right : List ℕ)
    (trees : LaneTrees) :
    savedQueuesProtected depth limit (left ++ right) trees =
      (savedQueuesProtected depth limit left trees && savedQueuesProtected depth limit right trees) := by
  simp only [savedQueuesProtected, List.all_append]

theorem LaneValid.of_saved {depth limit : ℕ} {history : List ℕ} {trees : LaneTrees}
    {used : ℕ → Bool} {last : ℕ → ℕ} {factor : ℕ → List ℕ}
    (usedSound : ∀ k, used k = true → k ∈ history) (lastValid : LastFactors history last)
    (factors : ∀ m, 0 < m → Factors m (factor m))
    (checks : ∀ lane, (trees.get lane).checkLeaves
      (fun i d => checkSavedDeadline history.length used last factor (lane.value i) d) depth 0 = true)
    (checkedUsed : savedQueuesProtected depth limit history trees = true) :
    LaneValid depth limit history trees := by
  have sound := fun lane => DeadlineTree.checkLeaves_sound (checks lane)
  refine ⟨fun lane => (sound lane).1, ?_, ?_⟩
  · intro lane i hi
    rcases (sound lane).2 i hi with zero | checked
    · exact Or.inr (fun newer ht => by rw [zero] at ht; omega)
    · apply savedDeadline_sound usedSound lastValid (factors _ ?_) (by simpa using checked)
      cases lane <;> simp [ResidueLane.value]
  · intro lane i hi used
    have h := List.all_eq_true.mp checkedUsed (lane.value i) used
    simp only [ResidueLane.ofCandidate_value, ResidueLane.index_value,
      Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2

structure HistoryIndex where
  size : ℕ
  lastPositions : DeadlineTree
  used : DeadlineTree

def HistoryIndex.contains (depth : ℕ) (index : HistoryIndex) (m : ℕ) : Bool :=
  lastAt depth index.used m != 0

def HistoryIndex.extend (depth : ℕ) (factor : ℕ → List ℕ) :
    List ℕ → HistoryIndex → HistoryIndex
  | [], index => index
  | m :: history, index =>
    let tail := extend depth factor history index
    ⟨tail.size + 1, writeFactors depth (tail.size + 1) (factor m) tail.lastPositions,
      writeFactors depth 1 [m] tail.used⟩

def indexHistory (depth : ℕ) (factor : ℕ → List ℕ) (history : List ℕ) : HistoryIndex :=
  HistoryIndex.extend depth factor history ⟨0, .uniform 0, .uniform 0⟩

theorem HistoryIndex.extend_append (depth : ℕ) (factor : ℕ → List ℕ)
    (newer older : List ℕ) (index : HistoryIndex) :
    HistoryIndex.extend depth factor (newer ++ older) index =
      HistoryIndex.extend depth factor newer (HistoryIndex.extend depth factor older index) := by
  induction newer with
  | nil => rfl
  | cons m newer ih => simp only [List.cons_append, HistoryIndex.extend, ih]

theorem indexHistory_append (depth : ℕ) (factor : ℕ → List ℕ)
    (newer older : List ℕ) :
    indexHistory depth factor (newer ++ older) =
      HistoryIndex.extend depth factor newer (indexHistory depth factor older) :=
  HistoryIndex.extend_append depth factor newer older _

def ComputedHistoryIndex (depth : ℕ) (factor : ℕ → List ℕ)
    (terms : List ℕ) (previous : HistoryIndex) :=
  { next : HistoryIndex // HistoryIndex.extend depth factor terms previous = next }

theorem ComputedHistoryIndex.index_eq {depth : ℕ} {factor : ℕ → List ℕ}
    {terms older : List ℕ} {previous : HistoryIndex}
    (checked : ComputedHistoryIndex depth factor terms previous)
    (olderEq : indexHistory depth factor older = previous) :
    indexHistory depth factor (terms ++ older) = checked.val := by
  rw [indexHistory_append, olderEq]
  exact checked.property

theorem indexHistory_sound {depth : ℕ} {factor : ℕ → List ℕ} {history : List ℕ}
    (bounds : ∀ m ∈ history, 0 < m ∧ m ≤ 2 ^ depth)
    (factors : ∀ m ∈ history, 0 < m → Factors m (factor m)) :
    let index := indexHistory depth factor history
    index.size = history.length ∧ LastFactors history (lastAt depth index.lastPositions) ∧
      ∀ m, index.contains depth m = true ↔ m ∈ history := by
  induction history with
  | nil =>
    refine ⟨rfl, (initial_sound depth 1).2.2, fun m => ?_⟩
    cases depth <;> simp [HistoryIndex.contains, indexHistory, HistoryIndex.extend, lastAt, DeadlineTree.lookup]
  | cons m history ih =>
    have head := bounds m List.mem_cons_self
    have tailBounds : ∀ a ∈ history, 0 < a ∧ a ≤ 2 ^ depth :=
      fun a ha => bounds a (List.mem_cons_of_mem _ ha)
    have tailFactors : ∀ a ∈ history, 0 < a → Factors a (factor a) :=
      fun a ha => factors a (List.mem_cons_of_mem _ ha)
    obtain ⟨size, lastValid, usedValid⟩ := ih tailBounds tailFactors
    have mFactors := factors m List.mem_cons_self head.1
    have factorBounds : ∀ p ∈ factor m, 0 < p ∧ p ≤ 2 ^ depth := by
      intro p hp
      have prime := mFactors.2 p hp
      exact ⟨prime.pos, (Nat.le_of_dvd head.1 ((mFactors.mem_iff prime).mp hp)).trans head.2⟩
    change ((indexHistory depth factor history).size + 1 = history.length + 1) ∧ _
    simp only [size, true_and]
    refine ⟨?_, ?_⟩
    · change LastFactors (m :: history) (lastAt depth (writeFactors depth
        ((indexHistory depth factor history).size + 1) (factor m)
        (indexHistory depth factor history).lastPositions))
      rw [size]
      have eq := funext (lastAt_writeFactors
        (position := history.length + 1) (indexHistory depth factor history).lastPositions factorBounds)
      exact eq ▸ lastFactors_mark lastValid mFactors
    · intro a
      change (lastAt depth (writeFactors depth 1 [m] (indexHistory depth factor history).used) a != 0) = true ↔ _
      rw [lastAt_writeFactors _ (ps := [m]) (by simpa using head)]
      by_cases eq : a = m
      · subst a
        simp [markFactors]
      · simpa only [markFactors, List.contains_iff_mem, List.mem_singleton, if_neg eq,
          List.mem_cons, or_iff_right eq, List.not_mem_nil, if_false, HistoryIndex.contains] using usedValid a

theorem LaneReplayState.sound_of_saved_index {depth limit n : ℕ} {state : LaneReplayState}
    {factor historyFactor : ℕ → List ℕ} {index : HistoryIndex}
    (history : state.history = build n)
    (bounds : ∀ m ∈ state.history, 0 < m ∧ m ≤ 2 ^ (depth + 1))
    (factors : ∀ m, 0 < m → Factors m (factor m))
    (historyFactors : ∀ m ∈ state.history, 0 < m → Factors m (historyFactor m))
    (indexEq : indexHistory (depth + 1) historyFactor state.history = index)
    (lastEq : state.lastPositions = index.lastPositions)
    (checks : ∀ lane, (state.queues.get lane).checkLeaves
      (fun i d => checkSavedDeadline state.history.length
        (index.contains (depth + 1))
        (lastAt (depth + 1) state.lastPositions) factor (lane.value i) d) depth 0 = true)
    (checkedUsed : savedQueuesProtected depth limit state.history state.queues = true) :
    state.Sound depth limit n := by
  have indexSound := indexHistory_sound bounds historyFactors
  rw [indexEq] at indexSound
  obtain ⟨_, lastValid, usedValid⟩ := indexSound
  have indexed : LastFactors state.history (lastAt (depth + 1) state.lastPositions) := by
    simpa only [lastEq] using lastValid
  exact ⟨history, LaneValid.of_saved (fun k => (usedValid k).mp) indexed factors checks checkedUsed,
    indexed⟩

theorem LaneReplayState.sound_of_saved {depth limit n : ℕ} {state : LaneReplayState}
    {factor : ℕ → List ℕ}
    (history : state.history = build n)
    (bounds : ∀ m ∈ state.history, 0 < m ∧ m ≤ 2 ^ (depth + 1))
    (factors : ∀ m, 0 < m → Factors m (factor m))
    (lastEq : state.lastPositions = (indexHistory (depth + 1) factor state.history).lastPositions)
    (checks : ∀ lane, (state.queues.get lane).checkLeaves
      (fun i d => checkSavedDeadline state.history.length
        ((indexHistory (depth + 1) factor state.history).contains (depth + 1))
        (lastAt (depth + 1) state.lastPositions) factor (lane.value i) d) depth 0 = true)
    (checkedUsed : savedQueuesProtected depth limit state.history state.queues = true) :
    state.Sound depth limit n :=
  sound_of_saved_index history bounds factors (fun m _ => factors m) rfl lastEq checks checkedUsed

theorem factors_primeFactorsList {m : ℕ} (hm : 0 < m) : Factors m m.primeFactorsList :=
  ⟨Nat.prod_primeFactorsList hm.ne', fun _ => Nat.prime_of_mem_primeFactorsList⟩

def ReplayState.run (depth limit : ℕ) (factor : ℕ → List ℕ) :
    ℕ → ℕ → ReplayState → ℕ × ReplayState
  | 0, n, state => (n, state)
  | fuel + 1, n, state =>
    if n < limit then
      match state.step depth limit factor n with
      | none => (n, state)
      | some (taken, next) => run depth limit factor fuel (if taken then n + 1 else n) next
    else (n, state)

theorem ReplayState.run_sound {depth limit : ℕ} {factor : ℕ → List ℕ}
    (hf : ∀ m, 0 < m → m ≤ 2 ^ depth → Factors m (factor m))
    (fuel n : ℕ) (state : ReplayState) (sound : state.Sound depth limit n) :
    let result := state.run depth limit factor fuel n
    result.2.Sound depth limit result.1 := by
  induction fuel generalizing n state with
  | zero => exact sound
  | succ fuel ih =>
    simp only [run]
    split
    · rename_i ht
      split
      · exact sound
      · exact ih _ _ (step_sound sound ht hf (by assumption))
    · exact sound

/-- Run from a checkpoint without separately passing its index and state. -/
def advance (depth limit : ℕ) (factor : ℕ → List ℕ) (fuel : ℕ)
    (prior : ℕ × ReplayState) : ℕ × ReplayState :=
  prior.2.run depth limit factor fuel prior.1

theorem advance_add (depth limit : ℕ) (factor : ℕ → List ℕ) (a b : ℕ)
    (prior : ℕ × ReplayState) :
    advance depth limit factor (a + b) prior =
      advance depth limit factor b (advance depth limit factor a prior) := by
  induction a generalizing prior with
  | zero =>
    cases prior
    simp [advance, ReplayState.run]
  | succ a ih =>
    rcases prior with ⟨index, state⟩
    simp only [advance, Nat.succ_add, ReplayState.run]
    split
    · rename_i h
      split
      · rename_i hn
        cases b <;> simp [ReplayState.run, h, hn]
      · rename_i taken next hs
        exact ih (if taken then index + 1 else index, next)
    · rename_i ht
      cases b <;> simp [ReplayState.run, ht]

theorem ReplayState.checkpoint {depth limit fuel n nextIndex : ℕ} {factor : ℕ → List ℕ}
    {state next : ReplayState}
    (hf : ∀ m, 0 < m → m ≤ 2 ^ depth → Factors m (factor m))
    (sound : state.Sound depth limit n)
    (computed : state.run depth limit factor fuel n = (nextIndex, next)) :
    next.Sound depth limit nextIndex := by
  simpa only [computed] using run_sound hf fuel n state sound

def ComputedLaneCheckpoint (depth limit fuel : ℕ) (prior : ℕ × LaneReplayState) :=
  { next : ℕ × LaneReplayState //
    prior.2.run depth limit Nat.primeFactorsList fuel prior.1 = next }

def ComputedLaneCheckpoint.Valid {depth limit fuel : ℕ} {prior : ℕ × LaneReplayState}
    (checked : ComputedLaneCheckpoint depth limit fuel prior) : Prop :=
  checked.val.2.Sound depth limit checked.val.1

theorem ComputedLaneCheckpoint.sound {depth limit fuel : ℕ} {prior : ℕ × LaneReplayState}
    (checked : ComputedLaneCheckpoint depth limit fuel prior)
    (previous : prior.2.Sound depth limit prior.1) : checked.Valid := by
  obtain ⟨⟨index, state⟩, h⟩ := checked
  have sound := LaneReplayState.run_sound (fun _ hm _ => factors_primeFactorsList hm)
    fuel prior.1 prior.2 previous
  change state.Sound depth limit index
  simpa only [h] using sound

/-- A concrete next state paired with a kernel-checked reduction from its predecessor. -/
def ComputedCheckpoint (depth limit fuel : ℕ) (prior : ℕ × ReplayState) :=
  { next : ℕ × ReplayState //
    prior.2.run depth limit Nat.primeFactorsList fuel prior.1 = next }

def ComputedCheckpoint.Valid {depth limit fuel : ℕ} {prior : ℕ × ReplayState}
    (checked : ComputedCheckpoint depth limit fuel prior) : Prop :=
  checked.val.2.Sound depth limit checked.val.1

theorem ComputedCheckpoint.sound {depth limit fuel : ℕ} {prior : ℕ × ReplayState}
    (checked : ComputedCheckpoint depth limit fuel prior)
    (previous : prior.2.Sound depth limit prior.1) :
    checked.Valid := by
  obtain ⟨⟨index, state⟩, h⟩ := checked
  exact ReplayState.checkpoint (fun _ hm _ => factors_primeFactorsList hm) previous h

theorem term_of_build {j n : ℕ} (hj : 0 < j) (hn : j ≤ n) :
    (build n).getD (n - j) 0 = A j := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : j = n + 1
    · subst j
      simp [A, build, List.getD]
    · have hle : j ≤ n := by omega
      have hidx : n + 1 - j = (n - j) + 1 := by omega
      rw [hidx, build]
      simpa using ih hle

/-- Test divisors from the square root down to two. -/
def noDivisors (n : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => n % (k + 2) != 0 && noDivisors n k

theorem noDivisors_spec (n count : ℕ) :
    noDivisors n count = true ↔ ∀ d, 2 ≤ d → d ≤ count + 1 → ¬ d ∣ n := by
  induction count with
  | zero =>
    simp only [noDivisors, true_iff]
    intro d hlo hhi
    omega
  | succ k ih =>
    simp only [noDivisors, Bool.and_eq_true, bne_iff_ne, ih]
    constructor
    · rintro ⟨last, earlier⟩ d hlo hhi
      by_cases h : d = k + 2
      · subst d
        exact fun hd => last (Nat.mod_eq_zero_of_dvd hd)
      · exact earlier d hlo (by omega)
    · intro h
      refine ⟨?_, fun d hlo hhi => h d hlo (by omega)⟩
      exact fun he => h (k + 2) (by omega) (by omega) (Nat.dvd_of_mod_eq_zero he)

def primeTest (n : ℕ) : Bool :=
  decide (2 ≤ n) && noDivisors n (n.sqrt - 1)

theorem primeTest_spec (n : ℕ) : primeTest n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [primeTest, Bool.and_eq_true, decide_eq_true_eq, noDivisors_spec]
  constructor
  · rintro ⟨h, check⟩
    exact ⟨h, fun d hlo hhi => check d hlo (by omega)⟩
  · rintro ⟨h, check⟩
    exact ⟨h, fun d hlo hhi => check d hlo (by omega)⟩

theorem build_cons (n : ℕ) : build (n + 1) = A (n + 1) :: build n := rfl

private theorem next_eligible_and_closed (n : ℕ) :
    Eligible (build n) (A (n + 1)) ∧
    (∀ a ∈ build (n + 1), 0 < a) ∧
    ∀ a ∈ build (n + 1), ∀ d, d ∣ a → d ∈ build (n + 1) := by
  induction n with
  | zero =>
    have h : Eligible (build 0) 1 := by simp [Eligible, build]
    have he := build_succ_of_least h (fun k hk hk' => by have := hk'.1; omega)
    rw [build_cons] at he
    have head : A 1 = 1 := (List.cons.inj he).1
    refine ⟨head.symm ▸ h, ?_⟩
    rw [build_cons, he]
    simp [build, Nat.dvd_one]
  | succ n ih =>
    let history := build (n + 1)
    obtain ⟨p, hlarge, prime⟩ := Nat.exists_infinite_primes (history.sum + 1)
    have small : ∀ a ∈ history, a < p := fun a ha =>
      lt_of_lt_of_le (Nat.lt_succ_of_le (List.le_sum_of_mem ha)) hlarge
    have hp : Eligible history p := by
      refine ⟨prime.pos, fun hm => (Nat.lt_irrefl _) (small _ hm), fun i hi => ?_⟩
      have hi' := lt_of_lt_of_le hi (min_le_right _ _)
      rw [List.getD_eq_getElem _ _ hi']
      exact prime.coprime_iff_not_dvd.mpr fun hd =>
        (not_le_of_gt (small _ (List.getElem_mem hi'))) (Nat.le_of_dvd (ih.2.1 _ (List.getElem_mem hi')) hd)
    have chosen : Eligible history (A (n + 2)) :=
      Nat.sInf_mem (s := {m | Eligible history m}) ⟨p, hp⟩
    refine ⟨chosen, ?_⟩
    rw [build_cons]
    constructor
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact chosen.1
      · exact ih.2.1 _ ha
    · intro a ha d hd
      rcases List.mem_cons.mp ha with rfl | ha
      · by_cases eq : d = A (n + 2)
        · exact List.mem_cons.mpr (.inl eq)
        · by_cases used : d ∈ history
          · exact List.mem_cons.mpr (.inr used)
          · have lt : d < A (n + 2) := lt_of_le_of_ne (Nat.le_of_dvd chosen.1 hd) eq
            have hdEligible : Eligible history d :=
              ⟨Nat.pos_of_dvd_of_pos hd chosen.1, used, fun i hi =>
                (chosen.2.2 i (hi.trans_le (min_le_min_right _ lt.le))).of_dvd_left hd⟩
            exact (not_le_of_gt lt (Nat.sInf_le (s := {m | Eligible history m}) hdEligible)).elim
      · exact List.mem_cons_of_mem _ (ih.2.2 a ha d hd)

private theorem unused_prime_eligible {n p : ℕ} (prime : p.Prime) (unused : p ∉ build n) :
    Eligible (build n) p := by
  refine ⟨prime.pos, unused, ?_⟩
  cases n with
  | zero => simp [build]
  | succ n =>
    intro i hi
    have hi' := lt_of_lt_of_le hi (min_le_right _ _)
    rw [List.getD_eq_getElem _ _ hi']
    exact prime.coprime_iff_not_dvd.mpr fun divides =>
      unused ((next_eligible_and_closed n).2.2 _ (List.getElem_mem hi') _ divides)

/-- A position known to be prime is determined by the unused primes in the prefix. -/
theorem prime_step_of_least_unused {n p : ℕ} (chosenPrime : (A (n + 1)).Prime)
    (prime : p.Prime) (unused : p ∉ build n)
    (least : ∀ q : ℕ, q.Prime → q ∉ build n → p ≤ q) :
    build (n + 1) = p :: build n := by
  rw [build_cons]
  congr 1
  apply le_antisymm
  · exact Nat.sInf_le (s := {m | Eligible (build n) m}) (unused_prime_eligible prime unused)
  · exact least _ chosenPrime (next_eligible_and_closed n).1.2.1

/-- The nonprime table specifies a value at each marked position. Unmarked
positions must contain primes. -/
def PrefixProfile (label : ℕ → Option ℕ) (n : ℕ) : Prop :=
  ∀ i, 1 ≤ i → i ≤ n →
    match label i with
    | some m => A i = m
    | none => (A i).Prime

/-- Each inferred prime is the least prime absent from the preceding terms. -/
inductive PrefixTrace (label : ℕ → Option ℕ) : ℕ → List ℕ → Prop where
  | empty : PrefixTrace label 0 []
  | marked {n m : ℕ} {history : List ℕ} :
      PrefixTrace label n history → label (n + 1) = some m →
      PrefixTrace label (n + 1) (m :: history)
  | prime {n p : ℕ} {history : List ℕ} :
      PrefixTrace label n history → label (n + 1) = none →
      p.Prime → p ∉ history → (∀ q : ℕ, q.Prime → q ∉ history → p ≤ q) →
      PrefixTrace label (n + 1) (p :: history)

theorem PrefixTrace.build_eq {label : ℕ → Option ℕ} {n : ℕ} {history : List ℕ}
    (trace : PrefixTrace label n history) (profile : PrefixProfile label n) :
    build n = history := by
  induction trace with
  | empty => rfl
  | @marked n m _ step mark ih =>
    have old := ih (fun i hi hn => profile i hi (by omega))
    have value := profile (n + 1) (by omega) le_rfl
    rw [mark] at value
    rw [build_cons, value, old]
  | @prime n p _ step mark prime unused least ih =>
    have old := ih (fun i hi hn => profile i hi (by omega))
    have value := profile (n + 1) (by omega) le_rfl
    rw [mark] at value
    rw [prime_step_of_least_unused value prime (old ▸ unused) (old ▸ least), old]

theorem PrefixTrace.profile {label : ℕ → Option ℕ} {n : ℕ} {history : List ℕ}
    (trace : PrefixTrace label n history) (correct : build n = history) :
    PrefixProfile label n := by
  induction trace with
  | empty => intro i hi hn; omega
  | @marked n m _ _ mark ih =>
    rw [build_cons] at correct
    obtain ⟨this, old⟩ := List.cons.inj correct
    intro i hi hn
    by_cases h : i = n + 1
    · subst i
      simpa only [mark] using this
    · exact ih old i hi (by omega)
  | @prime n p _ _ mark prime _ _ ih =>
    rw [build_cons] at correct
    obtain ⟨this, old⟩ := List.cons.inj correct
    intro i hi hn
    by_cases h : i = n + 1
    · subst i
      simpa only [mark, this] using prime
    · exact ih old i hi (by omega)

theorem PrefixTrace.large_prime {label : ℕ → Option ℕ} {n cut : ℕ} {history : List ℕ}
    (trace : PrefixTrace label n history) (small : ∀ i m, label i = some m → m ≤ cut) :
    ∀ x ∈ history, cut < x → x.Prime := by
  induction trace with
  | empty => simp
  | @marked n m _ step mark ih =>
    intro x hx larger
    rcases List.mem_cons.mp hx with rfl | old
    · exact (not_lt_of_ge (small _ _ mark) larger).elim
    · exact ih x old larger
  | @prime n p _ step mark prime unused least ih =>
    intro x hx larger
    rcases List.mem_cons.mp hx with rfl | old
    · exact prime
    · exact ih x old larger

/-- Only marked nonprime values need to be factored when indexing a known prefix. -/
def historyFactors (cut m : ℕ) : List ℕ :=
  if cut < m then [m] else m.primeFactorsList

theorem historyFactors_spec {cut m : ℕ} (positive : 0 < m) (large : cut < m → m.Prime) :
    Factors m (historyFactors cut m) := by
  unfold historyFactors
  split
  · rename_i h
    exact ⟨by simp, by simpa using large h⟩
  · exact factors_primeFactorsList positive

theorem PrefixTrace.historyIndex {label : ℕ → Option ℕ} {n depth cut : ℕ} {history : List ℕ}
    (trace : PrefixTrace label n history) (small : ∀ i m, label i = some m → m ≤ cut)
    (bounds : ∀ m ∈ history, 0 < m ∧ m ≤ 2 ^ depth) :
    let index := indexHistory depth (historyFactors cut) history
    index.size = history.length ∧ LastFactors history (lastAt depth index.lastPositions) ∧
      ∀ m, index.contains depth m = true ↔ m ∈ history :=
  indexHistory_sound bounds (fun m mem pos => historyFactors_spec pos (trace.large_prime small m mem))

def PrimePool (bound : ℕ) (history primes : List ℕ) : Prop :=
  primes.Pairwise (· < ·) ∧
  ∀ p : ℕ, p ∈ primes ↔ p.Prime ∧ p ≤ bound ∧ p ∉ history

def initialPrimes (bound : ℕ) : List ℕ := (List.range (bound + 1)).filter primeTest

theorem initialPrimes_spec (bound : ℕ) : PrimePool bound [] (initialPrimes bound) := by
  refine ⟨List.pairwise_lt_range.filter _, fun p => ?_⟩
  simp only [initialPrimes, List.mem_filter, List.mem_range, primeTest_spec, List.not_mem_nil,
    not_false_eq_true, and_true, Nat.lt_succ_iff]
  exact and_comm

/-- Trial division with a shared table of small primes. -/
def primeTestUsing (basis : List ℕ) (n : ℕ) : Bool :=
  decide (2 ≤ n) && basis.all fun p => n == p || n % p != 0

theorem primeTestUsing_spec {basis : List ℕ} {bound n : ℕ}
    (complete : ∀ p : ℕ, p ∈ basis ↔ p.Prime ∧ p ≤ bound) (within : n.sqrt ≤ bound) :
    primeTestUsing basis n = true ↔ n.Prime := by
  simp only [primeTestUsing, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq, bne_iff_ne]
  constructor
  · intro h
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨h.1, fun d hd hsmall divides => ?_⟩
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
    have hle : p ≤ d := Nat.le_of_dvd (by omega) hpd
    have mem := (complete p).mpr ⟨hp, hle.trans (hsmall.trans within)⟩
    rcases h.2 p mem with same | rejects
    · have hpWithin : p ≤ n.sqrt := hle.trans hsmall
      rw [← same] at hpWithin
      exact (not_le_of_gt (Nat.sqrt_lt_self (by omega : 1 < n))) hpWithin
    · exact rejects (Nat.mod_eq_zero_of_dvd (hpd.trans divides))
  · intro prime
    refine ⟨prime.two_le, fun p hp => ?_⟩
    by_cases divides : p ∣ n
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq (complete p |>.mp hp).1 prime).mp divides).symm
    · exact Or.inr fun h => divides (Nat.dvd_of_mod_eq_zero h)

def primeSegment (basis : List ℕ) (start count : ℕ) : List ℕ :=
  (List.range' start count).filter (primeTestUsing basis)

theorem primeSegment_append (basis : List ℕ) (start left right : ℕ) :
    primeSegment basis start (left + right) =
      primeSegment basis start left ++ primeSegment basis (start + left) right := by
  unfold primeSegment
  rw [← List.filter_append]
  congr 1
  apply List.range'_eq_append_iff.mpr
  exact ⟨left, by omega, rfl, by simp⟩

theorem primeSegment_pool {basis : List ℕ} {basisBound bound : ℕ}
    (complete : ∀ p : ℕ, p ∈ basis ↔ p.Prime ∧ p ≤ basisBound)
    (within : bound.sqrt ≤ basisBound) :
    PrimePool bound [] (primeSegment basis 0 (bound + 1)) := by
  have eq : primeSegment basis 0 (bound + 1) = initialPrimes bound := by
    unfold primeSegment initialPrimes
    rw [← List.range_eq_range']
    apply List.filter_congr
    intro n hn
    apply Bool.eq_iff_iff.mpr
    have le : n ≤ bound := Nat.lt_succ_iff.mp (List.mem_range.mp hn)
    exact (primeTestUsing_spec complete ((Nat.sqrt_le_sqrt le).trans within)).trans
      (primeTest_spec n).symm
  rw [eq]
  exact initialPrimes_spec bound

/-- Each row gives the interval length and exactly the primes in that interval. -/
def PrimeChunks (basis : List ℕ) : ℕ → List (ℕ × List ℕ) → Prop
  | _, [] => True
  | start, (size, primes) :: rest =>
    primeSegment basis start size = primes ∧ PrimeChunks basis (start + size) rest

theorem PrimeChunks.concat {basis : List ℕ} {start : ℕ} {chunks : List (ℕ × List ℕ)}
    (checked : PrimeChunks basis start chunks) :
    primeSegment basis start (chunks.map Prod.fst).sum = chunks.flatMap Prod.snd := by
  induction chunks generalizing start with
  | nil => simp [primeSegment]
  | cons chunk chunks ih =>
    rcases chunk with ⟨size, primes⟩
    obtain ⟨first, rest⟩ := checked
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons]
    rw [primeSegment_append, first, ih rest]

theorem PrimeChunks.pool {basis : List ℕ} {basisBound bound : ℕ} {chunks : List (ℕ × List ℕ)}
    (complete : ∀ p : ℕ, p ∈ basis ↔ p.Prime ∧ p ≤ basisBound)
    (within : bound.sqrt ≤ basisBound) (size : (chunks.map Prod.fst).sum = bound + 1)
    (checked : PrimeChunks basis 0 chunks) :
    PrimePool bound [] (chunks.flatMap Prod.snd) := by
  rw [← checked.concat, size]
  exact primeSegment_pool complete within

private theorem PrimePool.marked {bound m : ℕ} {history primes : List ℕ}
    (pool : PrimePool bound history primes) (composite : ¬ m.Prime) :
    PrimePool bound (m :: history) primes := by
  refine ⟨pool.1, fun p => ?_⟩
  simp only [pool.2, List.mem_cons, not_or]
  constructor
  · intro h
    exact ⟨h.1, h.2.1, fun eq => composite (eq ▸ h.1), h.2.2⟩
  · intro h
    exact ⟨h.1, h.2.1, h.2.2.2⟩

private theorem PrimePool.take {bound p : ℕ} {history rest : List ℕ}
    (pool : PrimePool bound history (p :: rest)) :
    p.Prime ∧ p ∉ history ∧ (∀ q : ℕ, q.Prime → q ∉ history → p ≤ q) ∧
      PrimePool bound (p :: history) rest := by
  have hp := (pool.2 p).mp List.mem_cons_self
  obtain ⟨lower, ordered⟩ := List.pairwise_cons.mp pool.1
  refine ⟨hp.1, hp.2.2, ?_, ordered, fun q => ?_⟩
  · intro q hq unused
    by_cases hbound : q ≤ bound
    · rcases List.mem_cons.mp ((pool.2 q).mpr ⟨hq, hbound, unused⟩) with rfl | inRest
      · exact le_rfl
      · exact (lower q inRest).le
    · exact hp.2.1.trans (lt_of_not_ge hbound).le
  · constructor
    · intro inRest
      have hq := (pool.2 q).mp (List.mem_cons_of_mem _ inRest)
      exact ⟨hq.1, hq.2.1, fun used => (List.mem_cons.mp used).elim
        (fun eq => (ne_of_lt (lower q inRest)) eq.symm) hq.2.2⟩
    · rintro ⟨hq, hqBound, unused⟩
      rcases List.mem_cons.mp ((pool.2 q).mpr ⟨hq, hqBound,
        fun old => unused (List.mem_cons_of_mem _ old)⟩) with eq | inRest
      · exact (unused (List.mem_cons.mpr (.inl eq))).elim
      · exact inRest

/-- Append the requested prefix positions, using the next unused prime at
every unmarked position. A marked prime or exhausted pool is rejected. -/
def reconstructPrefix (label : ℕ → Option ℕ) :
    ℕ → ℕ → List ℕ → List ℕ → Option (List ℕ × List ℕ)
  | 0, _, history, primes => some (history, primes)
  | fuel + 1, n, history, primes =>
    match label (n + 1) with
    | some m =>
      if primeTest m then none else reconstructPrefix label fuel (n + 1) (m :: history) primes
    | none =>
      match primes with
      | [] => none
      | p :: rest => reconstructPrefix label fuel (n + 1) (p :: history) rest

theorem reconstructPrefix_sound {label : ℕ → Option ℕ} {bound fuel n : ℕ}
    {history primes next rest : List ℕ} (trace : PrefixTrace label n history)
    (pool : PrimePool bound history primes)
    (result : reconstructPrefix label fuel n history primes = some (next, rest)) :
    PrefixTrace label (n + fuel) next ∧ PrimePool bound next rest := by
  induction fuel generalizing n history primes with
  | zero =>
    simp only [reconstructPrefix, Option.some.injEq, Prod.mk.injEq] at result
    obtain ⟨rfl, rfl⟩ := result
    exact ⟨trace, pool⟩
  | succ fuel ih =>
    simp only [reconstructPrefix] at result
    rw [show n + (fuel + 1) = n + 1 + fuel by omega]
    split at result
    · rename_i m mark
      split at result
      · contradiction
      · rename_i hn
        have hcomposite : ¬ m.Prime := fun hp => hn ((primeTest_spec m).mpr hp)
        exact ih (trace.marked mark) (pool.marked hcomposite) result
    · rename_i mark
      split at result
      · contradiction
      · obtain ⟨prime, unused, least, more⟩ := pool.take
        exact ih (trace.prime mark prime unused least) more result

/-- The scan retains precisely the future part of the ordered nonprime table. -/
def MarkCursor (label : ℕ → Option ℕ) (n : ℕ) (marks : List (ℕ × ℕ)) : Prop :=
  marks.Pairwise (fun a b => a.1 < b.1) ∧
  (∀ entry ∈ marks, n < entry.1) ∧
  ∀ i, n < i → marks.lookup i = label i

private theorem lookup_none_before {marks : List (ℕ × ℕ)} {i : ℕ}
    (above : ∀ entry ∈ marks, i < entry.1) : marks.lookup i = none := by
  induction marks with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨index, value⟩ := entry
    have ne : i ≠ index := (above _ List.mem_cons_self).ne
    have no : (i == index) = false := Bool.eq_false_iff.mpr (fun h => ne (beq_iff_eq.mp h))
    simp [List.lookup, no, ih (fun a ha => above a (List.mem_cons_of_mem _ ha))]

def nextMark (i : ℕ) (marks : List (ℕ × ℕ)) : Option ℕ × List (ℕ × ℕ) :=
  match marks with
  | [] => (none, [])
  | (index, value) :: rest =>
    if i = index then (some value, rest) else (none, marks)

theorem MarkCursor.next {label : ℕ → Option ℕ} {n : ℕ} {marks : List (ℕ × ℕ)}
    (cursor : MarkCursor label n marks) :
    (nextMark (n + 1) marks).1 = label (n + 1) ∧
      MarkCursor label (n + 1) (nextMark (n + 1) marks).2 := by
  obtain ⟨ordered, later, lookup⟩ := cursor
  cases marks with
  | nil =>
    exact ⟨lookup _ (by omega), .nil, by simp [nextMark], fun i hi => lookup i (by omega)⟩
  | cons entry rest =>
    obtain ⟨index, value⟩ := entry
    obtain ⟨before, orderRest⟩ := List.pairwise_cons.mp ordered
    have nextLe : n + 1 ≤ index := later _ List.mem_cons_self
    by_cases h : n + 1 = index
    · simp only [nextMark, if_pos h]
      refine ⟨?_, orderRest, ?_, ?_⟩
      · simpa only [h, List.lookup_cons_self] using lookup (n + 1) (by omega)
      · intro entry mem
        exact h.symm ▸ before entry mem
      · intro i hi
        have ne : i ≠ index := by omega
        have no : (i == index) = false := Bool.eq_false_iff.mpr (fun he => ne (beq_iff_eq.mp he))
        simpa [List.lookup, no] using lookup i (by omega)
    · simp only [nextMark, if_neg h]
      have allLater : ∀ entry ∈ (index, value) :: rest, n + 1 < entry.1 := by
        intro entry mem
        rcases List.mem_cons.mp mem with rfl | inRest
        · exact lt_of_le_of_ne nextLe h
        · exact (lt_of_le_of_ne nextLe h).trans (before entry inRest)
      refine ⟨?_, ordered, allLater, fun i hi => lookup i (by omega)⟩
      simpa only [lookup_none_before allLater] using lookup (n + 1) (by omega)

/-- Check proposed terms in forward order. Both the marked positions and
the unused prime table are consumed by a single scan. -/
def verifyPrefix : ℕ → List ℕ → List (ℕ × ℕ) → List ℕ →
    Option (List (ℕ × ℕ) × List ℕ)
  | _, [], marks, primes => some (marks, primes)
  | n, m :: terms, marks, primes =>
    let (mark, more) := nextMark (n + 1) marks
    match mark with
    | some expected =>
      if m == expected && !primeTest m then verifyPrefix (n + 1) terms more primes else none
    | none =>
      match primes with
      | [] => none
      | p :: rest => if m == p then verifyPrefix (n + 1) terms more rest else none

theorem verifyPrefix_append (n : ℕ) (front back : List ℕ)
    (marks : List (ℕ × ℕ)) (primes : List ℕ) :
    verifyPrefix n (front ++ back) marks primes =
      (verifyPrefix n front marks primes).bind
        (fun (more, rest) => verifyPrefix (n + front.length) back more rest) := by
  induction front generalizing n marks primes with
  | nil => simp [verifyPrefix]
  | cons m front ih =>
    simp only [List.cons_append, List.length_cons, verifyPrefix]
    rw [show n + (front.length + 1) = n + 1 + front.length by omega]
    cases (nextMark (n + 1) marks).1 with
    | some expected =>
      by_cases good : (m == expected && !primeTest m) = true
      · simp [good, ih]
      · simp [good]
    | none =>
      cases primes with
      | nil => simp
      | cons p rest =>
        by_cases good : (m == p) = true
        · simp [good, ih]
        · simp [good]

theorem verifyPrefix_sound {label : ℕ → Option ℕ} {bound n : ℕ}
    {terms history primes remaining : List ℕ} {marks unmarked : List (ℕ × ℕ)}
    (trace : PrefixTrace label n history) (pool : PrimePool bound history primes)
    (cursor : MarkCursor label n marks)
    (checked : verifyPrefix n terms marks primes = some (unmarked, remaining)) :
    PrefixTrace label (n + terms.length) (terms.reverse ++ history) ∧
      PrimePool bound (terms.reverse ++ history) remaining ∧
      MarkCursor label (n + terms.length) unmarked := by
  induction terms generalizing n history primes marks with
  | nil =>
    simp only [verifyPrefix, Option.some.injEq, Prod.mk.injEq] at checked
    obtain ⟨rfl, rfl⟩ := checked
    simpa using And.intro trace (And.intro pool cursor)
  | cons m terms ih =>
    have step := cursor.next
    have checked' := checked
    simp only [verifyPrefix] at checked'
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      show n + (terms.length + 1) = n + 1 + terms.length by omega]
    split at checked'
    · rename_i expected specified
      split at checked'
      · rename_i ok
        have ok' : m = expected ∧ ¬ m.Prime := by
          simpa [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, primeTest_spec] using ok
        have point : label (n + 1) = some m := step.1.symm.trans (specified.trans (congrArg some ok'.1.symm))
        exact ih (trace.marked point) (pool.marked ok'.2) step.2 checked'
      · contradiction
    · rename_i unspecified
      have point : label (n + 1) = none := step.1.symm.trans unspecified
      split at checked'
      · contradiction
      · rename_i p rest
        split at checked'
        · rename_i eq
          have hm : m = p := by simpa using eq
          subst m
          obtain ⟨prime, unused, least, restPool⟩ := pool.take
          exact ih (trace.prime point prime unused least) restPool step.2 checked'
        · contradiction

theorem verifyPrefix_trace {bound : ℕ} {terms primes : List ℕ} {marks : List (ℕ × ℕ)}
    (pool : PrimePool bound [] primes)
    (ordered : marks.Pairwise (fun a b => a.1 < b.1))
    (positive : ∀ entry ∈ marks, 0 < entry.1)
    (checked : (verifyPrefix 0 terms marks primes).isSome = true) :
    PrefixTrace (fun i => marks.lookup i) terms.length terms.reverse := by
  cases h : verifyPrefix 0 terms marks primes with
  | none => simp [h] at checked
  | some pair =>
    obtain ⟨unmarked, remaining⟩ := pair
    have cursor : MarkCursor (fun i => marks.lookup i) 0 marks :=
      ⟨ordered, positive, fun _ _ => rfl⟩
    simpa using (verifyPrefix_sound .empty pool cursor h).1

private theorem history_lt_unused_prime {n p : ℕ} (prime : p.Prime) (unused : p ∉ build n) :
    ∀ a ∈ build n, a < p := by
  induction n with
  | zero => simp [build]
  | succ n ih =>
    rw [build_cons] at unused ⊢
    intro a ha
    have oldUnused : p ∉ build n := fun h => unused (List.mem_cons_of_mem _ h)
    rcases List.mem_cons.mp ha with rfl | ha
    · exact lt_of_le_of_ne
        (Nat.sInf_le (s := {m | Eligible (build n) m}) (unused_prime_eligible prime oldUnused))
        (fun he => unused (List.mem_cons.mpr (.inl he.symm)))
    · exact ih oldUnused _ ha

theorem link_iff_prime_pair {j : ℕ} (hj : 0 < j) : Link j ↔ (A j).Prime ∧ (A (j + 1)).Prime := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  constructor
  · exact fun h => ⟨h.1, h.2.1⟩
  · rintro ⟨prime, nextPrime⟩
    have unused := (next_eligible_and_closed n).1.2.1
    have nextUnused := (next_eligible_and_closed (n + 1)).1.2.1
    refine ⟨prime, nextPrime, history_lt_unused_prime nextPrime nextUnused _ ?_, ?_⟩
    · rw [build_cons]
      exact List.mem_cons_self
    · intro q low high qp
      have qUnused : q ∉ build (n + 1) := by
        rw [build_cons]
        rintro h
        rcases List.mem_cons.mp h with eq | old
        · exact (ne_of_lt low eq.symm).elim
        · exact (not_lt_of_ge low.le) (history_lt_unused_prime prime unused q old)
      exact (not_le_of_gt high) (Nat.sInf_le (s := {m | Eligible (build (n + 1)) m})
        (unused_prime_eligible qp qUnused))

def primePair (a b : ℕ) : Bool := primeTest a && primeTest b

def replayTerm (history : List ℕ) (j : ℕ) : ℕ :=
  history.getD (history.length - j) 0

def replayLink (history : List ℕ) (j : ℕ) : Bool :=
  primePair (replayTerm history j) (replayTerm history (j + 1))

theorem replayTerm_spec {j n : ℕ} (hj : 0 < j) (hn : j ≤ n) :
    replayTerm (build n) j = A j := by
  rw [replayTerm, build_length]
  exact term_of_build hj hn

theorem replayLink_spec {j n : ℕ} (hj : 0 < j) (hn : j + 1 ≤ n) :
    replayLink (build n) j = true ↔ Link j := by
  rw [replayLink, replayTerm_spec hj (by omega), replayTerm_spec (by omega) hn]
  simpa only [primePair, Bool.and_eq_true, primeTest_spec] using (link_iff_prime_pair hj).symm

def runBy (term : ℕ → ℕ) (len j : ℕ) : Bool :=
  let link := fun i => primePair (term i) (term (i + 1))
  primeTest (term j) &&
    (j == 1 || !link (j - 1)) &&
    (List.range (len - 1)).all (fun i => link (j + i)) &&
    !link (j + len - 1)

def replayRun (history : List ℕ) (len j : ℕ) : Bool :=
  runBy (replayTerm history) len j

theorem replayRun_sound {len j n : ℕ} (hlen : 0 < len) (hj : 0 < j) (hn : j + len ≤ n)
    (h : replayRun (build n) len j = true) : IsRunStart len j := by
  simp only [replayRun, runBy, Bool.and_eq_true] at h
  change ((primeTest (replayTerm (build n) j) = true ∧
      (j == 1 || !replayLink (build n) (j - 1)) = true) ∧
      (List.range (len - 1)).all (fun i => replayLink (build n) (j + i)) = true) ∧
      (!replayLink (build n) (j + len - 1)) = true at h
  obtain ⟨⟨⟨hprime, hprev⟩, hlinks⟩, hnext⟩ := h
  have negLink : ∀ k, 0 < k → k + 1 ≤ n → (!replayLink (build n) k) = true → ¬ Link k := by
    intro k hk hkn hno hlink
    have he := (replayLink_spec hk hkn).mpr hlink
    simp [he] at hno
  refine ⟨?_, ?_, ?_, negLink _ (by omega) (by omega) hnext⟩
  · rw [replayTerm_spec hj (by omega)] at hprime
    exact (primeTest_spec _).mp hprime
  · intro htwo
    have hne : j ≠ 1 := by omega
    exact negLink _ (by omega) (by omega) (by simpa [hne] using hprev)
  · intro i hi
    have hmem : i ∈ List.range (len - 1) := List.mem_range.mpr (by omega)
    exact (replayLink_spec (by omega) (by omega)).mp (List.all_eq_true.mp hlinks _ hmem)

theorem runBy_congr {f g : ℕ → ℕ} {len j : ℕ} (hj : 0 < j) (hlen : 0 < len)
    (same : ∀ i, j - 1 ≤ i → i ≤ j + len → f i = g i) : runBy f len j = runBy g len j := by
  have links : ∀ i, j - 1 ≤ i → i + 1 ≤ j + len →
      primePair (f i) (f (i + 1)) = primePair (g i) (g (i + 1)) := by
    intro i hlo hi
    rw [same i hlo (by omega), same (i + 1) (by omega) hi]
  have middle :
      (List.range (len - 1)).all (fun i => primePair (f (j + i)) (f (j + i + 1))) =
      (List.range (len - 1)).all (fun i => primePair (g (j + i)) (g (j + i + 1))) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_range]
    refine ⟨fun h i hi => ?_, fun h i hi => ?_⟩
    · rw [← links (j + i) (by omega) (by omega)]
      exact h i hi
    · rw [links (j + i) (by omega) (by omega)]
      exact h i hi
  simp only [runBy]
  rw [same j (by omega) (by omega), links (j - 1) le_rfl (by omega), middle,
    links (j + len - 1) (by omega) (by omega)]

private theorem getD_drop_nat (history : List ℕ) (offset i : ℕ) :
    (history.drop offset).getD i 0 = history.getD (offset + i) 0 := by
  induction offset generalizing history with
  | zero => simp
  | succ offset ih =>
    cases history with
    | nil => simp
    | cons x xs =>
      simpa only [List.drop_succ_cons, Nat.succ_add, List.getD_cons_succ] using ih xs

private theorem getD_take_nat (history : List ℕ) {size i : ℕ} (hi : i < size) :
    (history.take size).getD i 0 = history.getD i 0 := by
  induction size generalizing history i with
  | zero => omega
  | succ size ih =>
    cases history with
    | nil => simp
    | cons x xs =>
      cases i with
      | zero => simp
      | succ i =>
        simpa only [List.take_succ_cons, List.getD_cons_succ] using ih xs (by omega : i < size)

def witnessSlice (history : List ℕ) (tick len j : ℕ) : List ℕ :=
  (history.drop (tick - (j + len))).take (len + 2)

def sliceRun (window : List ℕ) (len j : ℕ) : Bool :=
  runBy (fun i => window.getD (j + len - i) 0) len j

def windowRun (history : List ℕ) (tick len j : ℕ) : Bool :=
  sliceRun (witnessSlice history tick len j) len j

theorem windowRun_sound {history : List ℕ} {tick len j : ℕ}
    (correct : history = build tick) (hj : 0 < j) (hlen : 0 < len) (bound : j + len ≤ tick)
    (checked : windowRun history tick len j = true) : IsRunStart len j := by
  rw [correct] at checked
  apply replayRun_sound hlen hj bound
  unfold windowRun sliceRun witnessSlice at checked
  rw [runBy_congr hj hlen (g := replayTerm (build tick))] at checked
  · exact checked
  · intro i hlo hi
    rw [getD_take_nat _ (by omega), getD_drop_nat, replayTerm, build_length]
    congr 1
    omega

theorem sliceRun_sound {history window : List ℕ} {tick len j : ℕ}
    (correct : history = build tick) (hj : 0 < j) (hlen : 0 < len) (bound : j + len ≤ tick)
    (slice : witnessSlice history tick len j = window)
    (checked : sliceRun window len j = true) : IsRunStart len j := by
  apply windowRun_sound correct hj hlen bound
  simpa only [windowRun, slice] using checked

end A381616Certificate

open A381616Certificate
def initialCheckpoint : ℕ × LaneReplayState := (0, LaneReplayState.initial)
theorem sound0 : initialCheckpoint.2.Sound 16 2000 initialCheckpoint.1 :=
  LaneReplayState.initial_sound _ _

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint1 : ComputedLaneCheckpoint 16 2000 50 initialCheckpoint := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound1 : checkpoint1.Valid := checkpoint1.sound sound0
def checkpointState1 : ℕ × LaneReplayState := checkpoint1.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint2 : ComputedLaneCheckpoint 16 2000 50 checkpointState1 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound2 : checkpoint2.Valid := checkpoint2.sound sound1
def checkpointState2 : ℕ × LaneReplayState := checkpoint2.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint3 : ComputedLaneCheckpoint 16 2000 50 checkpointState2 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound3 : checkpoint3.Valid := checkpoint3.sound sound2
def checkpointState3 : ℕ × LaneReplayState := checkpoint3.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint4 : ComputedLaneCheckpoint 16 2000 50 checkpointState3 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound4 : checkpoint4.Valid := checkpoint4.sound sound3
def checkpointState4 : ℕ × LaneReplayState := checkpoint4.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint5 : ComputedLaneCheckpoint 16 2000 50 checkpointState4 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound5 : checkpoint5.Valid := checkpoint5.sound sound4
def checkpointState5 : ℕ × LaneReplayState := checkpoint5.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint6 : ComputedLaneCheckpoint 16 2000 50 checkpointState5 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound6 : checkpoint6.Valid := checkpoint6.sound sound5
def checkpointState6 : ℕ × LaneReplayState := checkpoint6.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint7 : ComputedLaneCheckpoint 16 2000 50 checkpointState6 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound7 : checkpoint7.Valid := checkpoint7.sound sound6
def checkpointState7 : ℕ × LaneReplayState := checkpoint7.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint8 : ComputedLaneCheckpoint 16 2000 50 checkpointState7 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound8 : checkpoint8.Valid := checkpoint8.sound sound7
def checkpointState8 : ℕ × LaneReplayState := checkpoint8.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint9 : ComputedLaneCheckpoint 16 2000 50 checkpointState8 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound9 : checkpoint9.Valid := checkpoint9.sound sound8
def checkpointState9 : ℕ × LaneReplayState := checkpoint9.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint10 : ComputedLaneCheckpoint 16 2000 50 checkpointState9 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound10 : checkpoint10.Valid := checkpoint10.sound sound9
def checkpointState10 : ℕ × LaneReplayState := checkpoint10.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint11 : ComputedLaneCheckpoint 16 2000 50 checkpointState10 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound11 : checkpoint11.Valid := checkpoint11.sound sound10
def checkpointState11 : ℕ × LaneReplayState := checkpoint11.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint12 : ComputedLaneCheckpoint 16 2000 50 checkpointState11 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound12 : checkpoint12.Valid := checkpoint12.sound sound11
def checkpointState12 : ℕ × LaneReplayState := checkpoint12.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint13 : ComputedLaneCheckpoint 16 2000 50 checkpointState12 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound13 : checkpoint13.Valid := checkpoint13.sound sound12
def checkpointState13 : ℕ × LaneReplayState := checkpoint13.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint14 : ComputedLaneCheckpoint 16 2000 50 checkpointState13 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound14 : checkpoint14.Valid := checkpoint14.sound sound13
def checkpointState14 : ℕ × LaneReplayState := checkpoint14.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint15 : ComputedLaneCheckpoint 16 2000 50 checkpointState14 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound15 : checkpoint15.Valid := checkpoint15.sound sound14
def checkpointState15 : ℕ × LaneReplayState := checkpoint15.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint16 : ComputedLaneCheckpoint 16 2000 50 checkpointState15 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound16 : checkpoint16.Valid := checkpoint16.sound sound15
def checkpointState16 : ℕ × LaneReplayState := checkpoint16.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint17 : ComputedLaneCheckpoint 16 2000 50 checkpointState16 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound17 : checkpoint17.Valid := checkpoint17.sound sound16
def checkpointState17 : ℕ × LaneReplayState := checkpoint17.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint18 : ComputedLaneCheckpoint 16 2000 50 checkpointState17 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound18 : checkpoint18.Valid := checkpoint18.sound sound17
def checkpointState18 : ℕ × LaneReplayState := checkpoint18.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint19 : ComputedLaneCheckpoint 16 2000 50 checkpointState18 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound19 : checkpoint19.Valid := checkpoint19.sound sound18
def checkpointState19 : ℕ × LaneReplayState := checkpoint19.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint20 : ComputedLaneCheckpoint 16 2000 50 checkpointState19 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound20 : checkpoint20.Valid := checkpoint20.sound sound19
def checkpointState20 : ℕ × LaneReplayState := checkpoint20.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint21 : ComputedLaneCheckpoint 16 2000 50 checkpointState20 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound21 : checkpoint21.Valid := checkpoint21.sound sound20
def checkpointState21 : ℕ × LaneReplayState := checkpoint21.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint22 : ComputedLaneCheckpoint 16 2000 50 checkpointState21 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound22 : checkpoint22.Valid := checkpoint22.sound sound21
def checkpointState22 : ℕ × LaneReplayState := checkpoint22.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint23 : ComputedLaneCheckpoint 16 2000 50 checkpointState22 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound23 : checkpoint23.Valid := checkpoint23.sound sound22
def checkpointState23 : ℕ × LaneReplayState := checkpoint23.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint24 : ComputedLaneCheckpoint 16 2000 50 checkpointState23 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound24 : checkpoint24.Valid := checkpoint24.sound sound23
def checkpointState24 : ℕ × LaneReplayState := checkpoint24.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint25 : ComputedLaneCheckpoint 16 2000 50 checkpointState24 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound25 : checkpoint25.Valid := checkpoint25.sound sound24
def checkpointState25 : ℕ × LaneReplayState := checkpoint25.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint26 : ComputedLaneCheckpoint 16 2000 50 checkpointState25 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound26 : checkpoint26.Valid := checkpoint26.sound sound25
def checkpointState26 : ℕ × LaneReplayState := checkpoint26.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint27 : ComputedLaneCheckpoint 16 2000 50 checkpointState26 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound27 : checkpoint27.Valid := checkpoint27.sound sound26
def checkpointState27 : ℕ × LaneReplayState := checkpoint27.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint28 : ComputedLaneCheckpoint 16 2000 50 checkpointState27 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound28 : checkpoint28.Valid := checkpoint28.sound sound27
def checkpointState28 : ℕ × LaneReplayState := checkpoint28.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint29 : ComputedLaneCheckpoint 16 2000 50 checkpointState28 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound29 : checkpoint29.Valid := checkpoint29.sound sound28
def checkpointState29 : ℕ × LaneReplayState := checkpoint29.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint30 : ComputedLaneCheckpoint 16 2000 50 checkpointState29 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound30 : checkpoint30.Valid := checkpoint30.sound sound29
def checkpointState30 : ℕ × LaneReplayState := checkpoint30.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint31 : ComputedLaneCheckpoint 16 2000 50 checkpointState30 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound31 : checkpoint31.Valid := checkpoint31.sound sound30
def checkpointState31 : ℕ × LaneReplayState := checkpoint31.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint32 : ComputedLaneCheckpoint 16 2000 50 checkpointState31 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound32 : checkpoint32.Valid := checkpoint32.sound sound31
def checkpointState32 : ℕ × LaneReplayState := checkpoint32.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint33 : ComputedLaneCheckpoint 16 2000 50 checkpointState32 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound33 : checkpoint33.Valid := checkpoint33.sound sound32
def checkpointState33 : ℕ × LaneReplayState := checkpoint33.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint34 : ComputedLaneCheckpoint 16 2000 50 checkpointState33 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound34 : checkpoint34.Valid := checkpoint34.sound sound33
def checkpointState34 : ℕ × LaneReplayState := checkpoint34.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint35 : ComputedLaneCheckpoint 16 2000 50 checkpointState34 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound35 : checkpoint35.Valid := checkpoint35.sound sound34
def checkpointState35 : ℕ × LaneReplayState := checkpoint35.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint36 : ComputedLaneCheckpoint 16 2000 50 checkpointState35 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound36 : checkpoint36.Valid := checkpoint36.sound sound35
def checkpointState36 : ℕ × LaneReplayState := checkpoint36.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint37 : ComputedLaneCheckpoint 16 2000 50 checkpointState36 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound37 : checkpoint37.Valid := checkpoint37.sound sound36
def checkpointState37 : ℕ × LaneReplayState := checkpoint37.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint38 : ComputedLaneCheckpoint 16 2000 50 checkpointState37 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound38 : checkpoint38.Valid := checkpoint38.sound sound37
def checkpointState38 : ℕ × LaneReplayState := checkpoint38.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint39 : ComputedLaneCheckpoint 16 2000 50 checkpointState38 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound39 : checkpoint39.Valid := checkpoint39.sound sound38
def checkpointState39 : ℕ × LaneReplayState := checkpoint39.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint40 : ComputedLaneCheckpoint 16 2000 50 checkpointState39 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound40 : checkpoint40.Valid := checkpoint40.sound sound39
def checkpointState40 : ℕ × LaneReplayState := checkpoint40.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint41 : ComputedLaneCheckpoint 16 2000 50 checkpointState40 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound41 : checkpoint41.Valid := checkpoint41.sound sound40
def checkpointState41 : ℕ × LaneReplayState := checkpoint41.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint42 : ComputedLaneCheckpoint 16 2000 50 checkpointState41 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound42 : checkpoint42.Valid := checkpoint42.sound sound41
def checkpointState42 : ℕ × LaneReplayState := checkpoint42.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint43 : ComputedLaneCheckpoint 16 2000 50 checkpointState42 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound43 : checkpoint43.Valid := checkpoint43.sound sound42
def checkpointState43 : ℕ × LaneReplayState := checkpoint43.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint44 : ComputedLaneCheckpoint 16 2000 50 checkpointState43 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound44 : checkpoint44.Valid := checkpoint44.sound sound43
def checkpointState44 : ℕ × LaneReplayState := checkpoint44.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint45 : ComputedLaneCheckpoint 16 2000 50 checkpointState44 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound45 : checkpoint45.Valid := checkpoint45.sound sound44
def checkpointState45 : ℕ × LaneReplayState := checkpoint45.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint46 : ComputedLaneCheckpoint 16 2000 50 checkpointState45 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound46 : checkpoint46.Valid := checkpoint46.sound sound45
def checkpointState46 : ℕ × LaneReplayState := checkpoint46.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint47 : ComputedLaneCheckpoint 16 2000 50 checkpointState46 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound47 : checkpoint47.Valid := checkpoint47.sound sound46
def checkpointState47 : ℕ × LaneReplayState := checkpoint47.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint48 : ComputedLaneCheckpoint 16 2000 50 checkpointState47 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound48 : checkpoint48.Valid := checkpoint48.sound sound47
def checkpointState48 : ℕ × LaneReplayState := checkpoint48.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint49 : ComputedLaneCheckpoint 16 2000 50 checkpointState48 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound49 : checkpoint49.Valid := checkpoint49.sound sound48
def checkpointState49 : ℕ × LaneReplayState := checkpoint49.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint50 : ComputedLaneCheckpoint 16 2000 50 checkpointState49 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound50 : checkpoint50.Valid := checkpoint50.sound sound49
def checkpointState50 : ℕ × LaneReplayState := checkpoint50.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint51 : ComputedLaneCheckpoint 16 2000 50 checkpointState50 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound51 : checkpoint51.Valid := checkpoint51.sound sound50
def checkpointState51 : ℕ × LaneReplayState := checkpoint51.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint52 : ComputedLaneCheckpoint 16 2000 50 checkpointState51 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound52 : checkpoint52.Valid := checkpoint52.sound sound51
def checkpointState52 : ℕ × LaneReplayState := checkpoint52.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint53 : ComputedLaneCheckpoint 16 2000 50 checkpointState52 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound53 : checkpoint53.Valid := checkpoint53.sound sound52
def checkpointState53 : ℕ × LaneReplayState := checkpoint53.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint54 : ComputedLaneCheckpoint 16 2000 50 checkpointState53 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound54 : checkpoint54.Valid := checkpoint54.sound sound53
def checkpointState54 : ℕ × LaneReplayState := checkpoint54.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint55 : ComputedLaneCheckpoint 16 2000 50 checkpointState54 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound55 : checkpoint55.Valid := checkpoint55.sound sound54
def checkpointState55 : ℕ × LaneReplayState := checkpoint55.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint56 : ComputedLaneCheckpoint 16 2000 50 checkpointState55 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound56 : checkpoint56.Valid := checkpoint56.sound sound55
def checkpointState56 : ℕ × LaneReplayState := checkpoint56.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint57 : ComputedLaneCheckpoint 16 2000 50 checkpointState56 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound57 : checkpoint57.Valid := checkpoint57.sound sound56
def checkpointState57 : ℕ × LaneReplayState := checkpoint57.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint58 : ComputedLaneCheckpoint 16 2000 50 checkpointState57 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound58 : checkpoint58.Valid := checkpoint58.sound sound57
def checkpointState58 : ℕ × LaneReplayState := checkpoint58.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint59 : ComputedLaneCheckpoint 16 2000 50 checkpointState58 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound59 : checkpoint59.Valid := checkpoint59.sound sound58
def checkpointState59 : ℕ × LaneReplayState := checkpoint59.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint60 : ComputedLaneCheckpoint 16 2000 50 checkpointState59 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound60 : checkpoint60.Valid := checkpoint60.sound sound59
def checkpointState60 : ℕ × LaneReplayState := checkpoint60.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint61 : ComputedLaneCheckpoint 16 2000 50 checkpointState60 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound61 : checkpoint61.Valid := checkpoint61.sound sound60
def checkpointState61 : ℕ × LaneReplayState := checkpoint61.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint62 : ComputedLaneCheckpoint 16 2000 50 checkpointState61 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound62 : checkpoint62.Valid := checkpoint62.sound sound61
def checkpointState62 : ℕ × LaneReplayState := checkpoint62.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint63 : ComputedLaneCheckpoint 16 2000 50 checkpointState62 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound63 : checkpoint63.Valid := checkpoint63.sound sound62
def checkpointState63 : ℕ × LaneReplayState := checkpoint63.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint64 : ComputedLaneCheckpoint 16 2000 50 checkpointState63 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound64 : checkpoint64.Valid := checkpoint64.sound sound63
def checkpointState64 : ℕ × LaneReplayState := checkpoint64.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint65 : ComputedLaneCheckpoint 16 2000 50 checkpointState64 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound65 : checkpoint65.Valid := checkpoint65.sound sound64
def checkpointState65 : ℕ × LaneReplayState := checkpoint65.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint66 : ComputedLaneCheckpoint 16 2000 50 checkpointState65 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound66 : checkpoint66.Valid := checkpoint66.sound sound65
def checkpointState66 : ℕ × LaneReplayState := checkpoint66.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint67 : ComputedLaneCheckpoint 16 2000 50 checkpointState66 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound67 : checkpoint67.Valid := checkpoint67.sound sound66
def checkpointState67 : ℕ × LaneReplayState := checkpoint67.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint68 : ComputedLaneCheckpoint 16 2000 50 checkpointState67 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound68 : checkpoint68.Valid := checkpoint68.sound sound67
def checkpointState68 : ℕ × LaneReplayState := checkpoint68.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint69 : ComputedLaneCheckpoint 16 2000 50 checkpointState68 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound69 : checkpoint69.Valid := checkpoint69.sound sound68
def checkpointState69 : ℕ × LaneReplayState := checkpoint69.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint70 : ComputedLaneCheckpoint 16 2000 50 checkpointState69 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound70 : checkpoint70.Valid := checkpoint70.sound sound69
def checkpointState70 : ℕ × LaneReplayState := checkpoint70.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint71 : ComputedLaneCheckpoint 16 2000 50 checkpointState70 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound71 : checkpoint71.Valid := checkpoint71.sound sound70
def checkpointState71 : ℕ × LaneReplayState := checkpoint71.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint72 : ComputedLaneCheckpoint 16 2000 50 checkpointState71 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound72 : checkpoint72.Valid := checkpoint72.sound sound71
def checkpointState72 : ℕ × LaneReplayState := checkpoint72.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint73 : ComputedLaneCheckpoint 16 2000 50 checkpointState72 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound73 : checkpoint73.Valid := checkpoint73.sound sound72
def checkpointState73 : ℕ × LaneReplayState := checkpoint73.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint74 : ComputedLaneCheckpoint 16 2000 50 checkpointState73 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound74 : checkpoint74.Valid := checkpoint74.sound sound73
def checkpointState74 : ℕ × LaneReplayState := checkpoint74.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint75 : ComputedLaneCheckpoint 16 2000 50 checkpointState74 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound75 : checkpoint75.Valid := checkpoint75.sound sound74
def checkpointState75 : ℕ × LaneReplayState := checkpoint75.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint76 : ComputedLaneCheckpoint 16 2000 50 checkpointState75 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound76 : checkpoint76.Valid := checkpoint76.sound sound75
def checkpointState76 : ℕ × LaneReplayState := checkpoint76.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint77 : ComputedLaneCheckpoint 16 2000 50 checkpointState76 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound77 : checkpoint77.Valid := checkpoint77.sound sound76
def checkpointState77 : ℕ × LaneReplayState := checkpoint77.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint78 : ComputedLaneCheckpoint 16 2000 50 checkpointState77 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound78 : checkpoint78.Valid := checkpoint78.sound sound77
def checkpointState78 : ℕ × LaneReplayState := checkpoint78.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint79 : ComputedLaneCheckpoint 16 2000 50 checkpointState78 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound79 : checkpoint79.Valid := checkpoint79.sound sound78
def checkpointState79 : ℕ × LaneReplayState := checkpoint79.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint80 : ComputedLaneCheckpoint 16 2000 50 checkpointState79 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound80 : checkpoint80.Valid := checkpoint80.sound sound79
def checkpointState80 : ℕ × LaneReplayState := checkpoint80.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint81 : ComputedLaneCheckpoint 16 2000 50 checkpointState80 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound81 : checkpoint81.Valid := checkpoint81.sound sound80
def checkpointState81 : ℕ × LaneReplayState := checkpoint81.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint82 : ComputedLaneCheckpoint 16 2000 50 checkpointState81 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound82 : checkpoint82.Valid := checkpoint82.sound sound81
def checkpointState82 : ℕ × LaneReplayState := checkpoint82.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint83 : ComputedLaneCheckpoint 16 2000 50 checkpointState82 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound83 : checkpoint83.Valid := checkpoint83.sound sound82
def checkpointState83 : ℕ × LaneReplayState := checkpoint83.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint84 : ComputedLaneCheckpoint 16 2000 50 checkpointState83 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound84 : checkpoint84.Valid := checkpoint84.sound sound83
def checkpointState84 : ℕ × LaneReplayState := checkpoint84.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint85 : ComputedLaneCheckpoint 16 2000 50 checkpointState84 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound85 : checkpoint85.Valid := checkpoint85.sound sound84
def checkpointState85 : ℕ × LaneReplayState := checkpoint85.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint86 : ComputedLaneCheckpoint 16 2000 50 checkpointState85 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound86 : checkpoint86.Valid := checkpoint86.sound sound85
def checkpointState86 : ℕ × LaneReplayState := checkpoint86.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint87 : ComputedLaneCheckpoint 16 2000 50 checkpointState86 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound87 : checkpoint87.Valid := checkpoint87.sound sound86
def checkpointState87 : ℕ × LaneReplayState := checkpoint87.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint88 : ComputedLaneCheckpoint 16 2000 50 checkpointState87 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound88 : checkpoint88.Valid := checkpoint88.sound sound87
def checkpointState88 : ℕ × LaneReplayState := checkpoint88.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint89 : ComputedLaneCheckpoint 16 2000 50 checkpointState88 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound89 : checkpoint89.Valid := checkpoint89.sound sound88
def checkpointState89 : ℕ × LaneReplayState := checkpoint89.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint90 : ComputedLaneCheckpoint 16 2000 50 checkpointState89 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound90 : checkpoint90.Valid := checkpoint90.sound sound89
def checkpointState90 : ℕ × LaneReplayState := checkpoint90.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint91 : ComputedLaneCheckpoint 16 2000 50 checkpointState90 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound91 : checkpoint91.Valid := checkpoint91.sound sound90
def checkpointState91 : ℕ × LaneReplayState := checkpoint91.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint92 : ComputedLaneCheckpoint 16 2000 50 checkpointState91 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound92 : checkpoint92.Valid := checkpoint92.sound sound91
def checkpointState92 : ℕ × LaneReplayState := checkpoint92.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint93 : ComputedLaneCheckpoint 16 2000 50 checkpointState92 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound93 : checkpoint93.Valid := checkpoint93.sound sound92
def checkpointState93 : ℕ × LaneReplayState := checkpoint93.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint94 : ComputedLaneCheckpoint 16 2000 50 checkpointState93 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound94 : checkpoint94.Valid := checkpoint94.sound sound93
def checkpointState94 : ℕ × LaneReplayState := checkpoint94.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint95 : ComputedLaneCheckpoint 16 2000 50 checkpointState94 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound95 : checkpoint95.Valid := checkpoint95.sound sound94
def checkpointState95 : ℕ × LaneReplayState := checkpoint95.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint96 : ComputedLaneCheckpoint 16 2000 50 checkpointState95 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound96 : checkpoint96.Valid := checkpoint96.sound sound95
def checkpointState96 : ℕ × LaneReplayState := checkpoint96.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint97 : ComputedLaneCheckpoint 16 2000 50 checkpointState96 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound97 : checkpoint97.Valid := checkpoint97.sound sound96
def checkpointState97 : ℕ × LaneReplayState := checkpoint97.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint98 : ComputedLaneCheckpoint 16 2000 50 checkpointState97 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound98 : checkpoint98.Valid := checkpoint98.sound sound97
def checkpointState98 : ℕ × LaneReplayState := checkpoint98.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint99 : ComputedLaneCheckpoint 16 2000 50 checkpointState98 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound99 : checkpoint99.Valid := checkpoint99.sound sound98
def checkpointState99 : ℕ × LaneReplayState := checkpoint99.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint100 : ComputedLaneCheckpoint 16 2000 50 checkpointState99 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound100 : checkpoint100.Valid := checkpoint100.sound sound99
def checkpointState100 : ℕ × LaneReplayState := checkpoint100.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint101 : ComputedLaneCheckpoint 16 2000 50 checkpointState100 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound101 : checkpoint101.Valid := checkpoint101.sound sound100
def checkpointState101 : ℕ × LaneReplayState := checkpoint101.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint102 : ComputedLaneCheckpoint 16 2000 50 checkpointState101 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound102 : checkpoint102.Valid := checkpoint102.sound sound101
def checkpointState102 : ℕ × LaneReplayState := checkpoint102.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint103 : ComputedLaneCheckpoint 16 2000 50 checkpointState102 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound103 : checkpoint103.Valid := checkpoint103.sound sound102
def checkpointState103 : ℕ × LaneReplayState := checkpoint103.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint104 : ComputedLaneCheckpoint 16 2000 50 checkpointState103 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound104 : checkpoint104.Valid := checkpoint104.sound sound103
def checkpointState104 : ℕ × LaneReplayState := checkpoint104.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint105 : ComputedLaneCheckpoint 16 2000 50 checkpointState104 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound105 : checkpoint105.Valid := checkpoint105.sound sound104
def checkpointState105 : ℕ × LaneReplayState := checkpoint105.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint106 : ComputedLaneCheckpoint 16 2000 50 checkpointState105 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound106 : checkpoint106.Valid := checkpoint106.sound sound105
def checkpointState106 : ℕ × LaneReplayState := checkpoint106.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint107 : ComputedLaneCheckpoint 16 2000 50 checkpointState106 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound107 : checkpoint107.Valid := checkpoint107.sound sound106
def checkpointState107 : ℕ × LaneReplayState := checkpoint107.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint108 : ComputedLaneCheckpoint 16 2000 50 checkpointState107 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound108 : checkpoint108.Valid := checkpoint108.sound sound107
def checkpointState108 : ℕ × LaneReplayState := checkpoint108.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint109 : ComputedLaneCheckpoint 16 2000 50 checkpointState108 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound109 : checkpoint109.Valid := checkpoint109.sound sound108
def checkpointState109 : ℕ × LaneReplayState := checkpoint109.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint110 : ComputedLaneCheckpoint 16 2000 50 checkpointState109 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound110 : checkpoint110.Valid := checkpoint110.sound sound109
def checkpointState110 : ℕ × LaneReplayState := checkpoint110.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint111 : ComputedLaneCheckpoint 16 2000 50 checkpointState110 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound111 : checkpoint111.Valid := checkpoint111.sound sound110
def checkpointState111 : ℕ × LaneReplayState := checkpoint111.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint112 : ComputedLaneCheckpoint 16 2000 50 checkpointState111 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound112 : checkpoint112.Valid := checkpoint112.sound sound111
def checkpointState112 : ℕ × LaneReplayState := checkpoint112.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint113 : ComputedLaneCheckpoint 16 2000 50 checkpointState112 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound113 : checkpoint113.Valid := checkpoint113.sound sound112
def checkpointState113 : ℕ × LaneReplayState := checkpoint113.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint114 : ComputedLaneCheckpoint 16 2000 50 checkpointState113 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound114 : checkpoint114.Valid := checkpoint114.sound sound113
def checkpointState114 : ℕ × LaneReplayState := checkpoint114.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint115 : ComputedLaneCheckpoint 16 2000 50 checkpointState114 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound115 : checkpoint115.Valid := checkpoint115.sound sound114
def checkpointState115 : ℕ × LaneReplayState := checkpoint115.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint116 : ComputedLaneCheckpoint 16 2000 50 checkpointState115 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound116 : checkpoint116.Valid := checkpoint116.sound sound115
def checkpointState116 : ℕ × LaneReplayState := checkpoint116.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint117 : ComputedLaneCheckpoint 16 2000 50 checkpointState116 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound117 : checkpoint117.Valid := checkpoint117.sound sound116
def checkpointState117 : ℕ × LaneReplayState := checkpoint117.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint118 : ComputedLaneCheckpoint 16 2000 50 checkpointState117 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound118 : checkpoint118.Valid := checkpoint118.sound sound117
def checkpointState118 : ℕ × LaneReplayState := checkpoint118.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint119 : ComputedLaneCheckpoint 16 2000 50 checkpointState118 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound119 : checkpoint119.Valid := checkpoint119.sound sound118
def checkpointState119 : ℕ × LaneReplayState := checkpoint119.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint120 : ComputedLaneCheckpoint 16 2000 50 checkpointState119 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound120 : checkpoint120.Valid := checkpoint120.sound sound119
def checkpointState120 : ℕ × LaneReplayState := checkpoint120.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint121 : ComputedLaneCheckpoint 16 2000 50 checkpointState120 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound121 : checkpoint121.Valid := checkpoint121.sound sound120
def checkpointState121 : ℕ × LaneReplayState := checkpoint121.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint122 : ComputedLaneCheckpoint 16 2000 50 checkpointState121 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound122 : checkpoint122.Valid := checkpoint122.sound sound121
def checkpointState122 : ℕ × LaneReplayState := checkpoint122.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint123 : ComputedLaneCheckpoint 16 2000 50 checkpointState122 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound123 : checkpoint123.Valid := checkpoint123.sound sound122
def checkpointState123 : ℕ × LaneReplayState := checkpoint123.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint124 : ComputedLaneCheckpoint 16 2000 50 checkpointState123 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound124 : checkpoint124.Valid := checkpoint124.sound sound123
def checkpointState124 : ℕ × LaneReplayState := checkpoint124.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint125 : ComputedLaneCheckpoint 16 2000 50 checkpointState124 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound125 : checkpoint125.Valid := checkpoint125.sound sound124
def checkpointState125 : ℕ × LaneReplayState := checkpoint125.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint126 : ComputedLaneCheckpoint 16 2000 50 checkpointState125 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound126 : checkpoint126.Valid := checkpoint126.sound sound125
def checkpointState126 : ℕ × LaneReplayState := checkpoint126.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint127 : ComputedLaneCheckpoint 16 2000 50 checkpointState126 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound127 : checkpoint127.Valid := checkpoint127.sound sound126
def checkpointState127 : ℕ × LaneReplayState := checkpoint127.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint128 : ComputedLaneCheckpoint 16 2000 50 checkpointState127 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound128 : checkpoint128.Valid := checkpoint128.sound sound127
def checkpointState128 : ℕ × LaneReplayState := checkpoint128.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint129 : ComputedLaneCheckpoint 16 2000 50 checkpointState128 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound129 : checkpoint129.Valid := checkpoint129.sound sound128
def checkpointState129 : ℕ × LaneReplayState := checkpoint129.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkpoint130 : ComputedLaneCheckpoint 16 2000 50 checkpointState129 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
theorem sound130 : checkpoint130.Valid := checkpoint130.sound sound129
def checkpointState130 : ℕ × LaneReplayState := checkpoint130.val

open A381616Certificate
def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127]
theorem smallPrimesEq : smallPrimes = initialPrimes 128 := by decide +kernel
theorem smallPrimesComplete (p : ℕ) : p ∈ smallPrimes ↔ p.Prime ∧ p ≤ 128 := by
  rw [smallPrimesEq]
  simpa using (initialPrimes_spec 128).2 p

def primeValues0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem primeCheck0 : primeSegment smallPrimes 0 1024 = primeValues0 := by
  decide +kernel

def primeValues1 : List ℕ := [1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem primeCheck1 : primeSegment smallPrimes 1024 1024 = primeValues1 := by
  decide +kernel

def primeValues2 : List ℕ := [2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem primeCheck2 : primeSegment smallPrimes 2048 1024 = primeValues2 := by
  decide +kernel

def primeValues3 : List ℕ := [3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem primeCheck3 : primeSegment smallPrimes 3072 1024 = primeValues3 := by
  decide +kernel

def primeValues4 : List ℕ := [4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem primeCheck4 : primeSegment smallPrimes 4096 1024 = primeValues4 := by
  decide +kernel

def primeValues5 : List ℕ := [5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem primeCheck5 : primeSegment smallPrimes 5120 1024 = primeValues5 := by
  decide +kernel

def primeValues6 : List ℕ := [6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem primeCheck6 : primeSegment smallPrimes 6144 1024 = primeValues6 := by
  decide +kernel

def primeValues7 : List ℕ := [7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179, 8191]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem primeCheck7 : primeSegment smallPrimes 7168 1024 = primeValues7 := by
  decide +kernel

def primeValues8 : List ℕ := [8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317, 8329, 8353, 8363, 8369, 8377, 8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8599, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831, 8837, 8839, 8849, 8861, 8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem primeCheck8 : primeSegment smallPrimes 8192 1024 = primeValues8 := by
  decide +kernel

def primeValues9 : List ℕ := [9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9403, 9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467, 9473, 9479, 9491, 9497, 9511, 9521, 9533, 9539, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9661, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9743, 9749, 9767, 9769, 9781, 9787, 9791, 9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857, 9859, 9871, 9883, 9887, 9901, 9907, 9923, 9929, 9931, 9941, 9949, 9967, 9973, 10007, 10009, 10037, 10039, 10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103, 10111, 10133, 10139, 10141, 10151, 10159, 10163, 10169, 10177, 10181, 10193, 10211, 10223]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem primeCheck9 : primeSegment smallPrimes 9216 1024 = primeValues9 := by
  decide +kernel

def primeValues10 : List ℕ := [10243, 10247, 10253, 10259, 10267, 10271, 10273, 10289, 10301, 10303, 10313, 10321, 10331, 10333, 10337, 10343, 10357, 10369, 10391, 10399, 10427, 10429, 10433, 10453, 10457, 10459, 10463, 10477, 10487, 10499, 10501, 10513, 10529, 10531, 10559, 10567, 10589, 10597, 10601, 10607, 10613, 10627, 10631, 10639, 10651, 10657, 10663, 10667, 10687, 10691, 10709, 10711, 10723, 10729, 10733, 10739, 10753, 10771, 10781, 10789, 10799, 10831, 10837, 10847, 10853, 10859, 10861, 10867, 10883, 10889, 10891, 10903, 10909, 10937, 10939, 10949, 10957, 10973, 10979, 10987, 10993, 11003, 11027, 11047, 11057, 11059, 11069, 11071, 11083, 11087, 11093, 11113, 11117, 11119, 11131, 11149, 11159, 11161, 11171, 11173, 11177, 11197, 11213, 11239, 11243, 11251, 11257, 11261]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem primeCheck10 : primeSegment smallPrimes 10240 1024 = primeValues10 := by
  decide +kernel

def primeValues11 : List ℕ := [11273, 11279, 11287, 11299, 11311, 11317, 11321, 11329, 11351, 11353, 11369, 11383, 11393, 11399, 11411, 11423, 11437, 11443, 11447, 11467, 11471, 11483, 11489, 11491, 11497, 11503, 11519, 11527, 11549, 11551, 11579, 11587, 11593, 11597, 11617, 11621, 11633, 11657, 11677, 11681, 11689, 11699, 11701, 11717, 11719, 11731, 11743, 11777, 11779, 11783, 11789, 11801, 11807, 11813, 11821, 11827, 11831, 11833, 11839, 11863, 11867, 11887, 11897, 11903, 11909, 11923, 11927, 11933, 11939, 11941, 11953, 11959, 11969, 11971, 11981, 11987, 12007, 12011, 12037, 12041, 12043, 12049, 12071, 12073, 12097, 12101, 12107, 12109, 12113, 12119, 12143, 12149, 12157, 12161, 12163, 12197, 12203, 12211, 12227, 12239, 12241, 12251, 12253, 12263, 12269, 12277, 12281]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem primeCheck11 : primeSegment smallPrimes 11264 1024 = primeValues11 := by
  decide +kernel

def primeValues12 : List ℕ := [12289, 12301, 12323, 12329, 12343, 12347, 12373, 12377, 12379, 12391, 12401, 12409, 12413, 12421, 12433, 12437, 12451, 12457, 12473, 12479, 12487, 12491, 12497, 12503, 12511, 12517, 12527, 12539, 12541, 12547, 12553, 12569, 12577, 12583, 12589, 12601, 12611, 12613, 12619, 12637, 12641, 12647, 12653, 12659, 12671, 12689, 12697, 12703, 12713, 12721, 12739, 12743, 12757, 12763, 12781, 12791, 12799, 12809, 12821, 12823, 12829, 12841, 12853, 12889, 12893, 12899, 12907, 12911, 12917, 12919, 12923, 12941, 12953, 12959, 12967, 12973, 12979, 12983, 13001, 13003, 13007, 13009, 13033, 13037, 13043, 13049, 13063, 13093, 13099, 13103, 13109, 13121, 13127, 13147, 13151, 13159, 13163, 13171, 13177, 13183, 13187, 13217, 13219, 13229, 13241, 13249, 13259, 13267, 13291, 13297, 13309]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem primeCheck12 : primeSegment smallPrimes 12288 1024 = primeValues12 := by
  decide +kernel

def primeValues13 : List ℕ := [13313, 13327, 13331, 13337, 13339, 13367, 13381, 13397, 13399, 13411, 13417, 13421, 13441, 13451, 13457, 13463, 13469, 13477, 13487, 13499, 13513, 13523, 13537, 13553, 13567, 13577, 13591, 13597, 13613, 13619, 13627, 13633, 13649, 13669, 13679, 13681, 13687, 13691, 13693, 13697, 13709, 13711, 13721, 13723, 13729, 13751, 13757, 13759, 13763, 13781, 13789, 13799, 13807, 13829, 13831, 13841, 13859, 13873, 13877, 13879, 13883, 13901, 13903, 13907, 13913, 13921, 13931, 13933, 13963, 13967, 13997, 13999, 14009, 14011, 14029, 14033, 14051, 14057, 14071, 14081, 14083, 14087, 14107, 14143, 14149, 14153, 14159, 14173, 14177, 14197, 14207, 14221, 14243, 14249, 14251, 14281, 14293, 14303, 14321, 14323, 14327]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem primeCheck13 : primeSegment smallPrimes 13312 1024 = primeValues13 := by
  decide +kernel

def primeValues14 : List ℕ := [14341, 14347, 14369, 14387, 14389, 14401, 14407, 14411, 14419, 14423, 14431, 14437, 14447, 14449, 14461, 14479, 14489, 14503, 14519, 14533, 14537, 14543, 14549, 14551, 14557, 14561, 14563, 14591, 14593, 14621, 14627, 14629, 14633, 14639, 14653, 14657, 14669, 14683, 14699, 14713, 14717, 14723, 14731, 14737, 14741, 14747, 14753, 14759, 14767, 14771, 14779, 14783, 14797, 14813, 14821, 14827, 14831, 14843, 14851, 14867, 14869, 14879, 14887, 14891, 14897, 14923, 14929, 14939, 14947, 14951, 14957, 14969, 14983, 15013, 15017, 15031, 15053, 15061, 15073, 15077, 15083, 15091, 15101, 15107, 15121, 15131, 15137, 15139, 15149, 15161, 15173, 15187, 15193, 15199, 15217, 15227, 15233, 15241, 15259, 15263, 15269, 15271, 15277, 15287, 15289, 15299, 15307, 15313, 15319, 15329, 15331, 15349, 15359]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem primeCheck14 : primeSegment smallPrimes 14336 1024 = primeValues14 := by
  decide +kernel

def primeValues15 : List ℕ := [15361, 15373, 15377, 15383, 15391, 15401, 15413, 15427, 15439, 15443, 15451, 15461, 15467, 15473, 15493, 15497, 15511, 15527, 15541, 15551, 15559, 15569, 15581, 15583, 15601, 15607, 15619, 15629, 15641, 15643, 15647, 15649, 15661, 15667, 15671, 15679, 15683, 15727, 15731, 15733, 15737, 15739, 15749, 15761, 15767, 15773, 15787, 15791, 15797, 15803, 15809, 15817, 15823, 15859, 15877, 15881, 15887, 15889, 15901, 15907, 15913, 15919, 15923, 15937, 15959, 15971, 15973, 15991, 16001, 16007, 16033, 16057, 16061, 16063, 16067, 16069, 16073, 16087, 16091, 16097, 16103, 16111, 16127, 16139, 16141, 16183, 16187, 16189, 16193, 16217, 16223, 16229, 16231, 16249, 16253, 16267, 16273, 16301, 16319, 16333, 16339, 16349, 16361, 16363, 16369, 16381]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem primeCheck15 : primeSegment smallPrimes 15360 1024 = primeValues15 := by
  decide +kernel

def primeValues16 : List ℕ := [16411, 16417, 16421, 16427, 16433, 16447]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem primeCheck16 : primeSegment smallPrimes 16384 64 = primeValues16 := by
  decide +kernel

def primeBlocks16 : List (ℕ × List ℕ) := (64, primeValues16) :: []
theorem primeCertificate16 : PrimeChunks smallPrimes 16384 primeBlocks16 :=
  ⟨primeCheck16, trivial⟩

def primeBlocks15 : List (ℕ × List ℕ) := (1024, primeValues15) :: primeBlocks16
theorem primeCertificate15 : PrimeChunks smallPrimes 15360 primeBlocks15 :=
  ⟨primeCheck15, primeCertificate16⟩

def primeBlocks14 : List (ℕ × List ℕ) := (1024, primeValues14) :: primeBlocks15
theorem primeCertificate14 : PrimeChunks smallPrimes 14336 primeBlocks14 :=
  ⟨primeCheck14, primeCertificate15⟩

def primeBlocks13 : List (ℕ × List ℕ) := (1024, primeValues13) :: primeBlocks14
theorem primeCertificate13 : PrimeChunks smallPrimes 13312 primeBlocks13 :=
  ⟨primeCheck13, primeCertificate14⟩

def primeBlocks12 : List (ℕ × List ℕ) := (1024, primeValues12) :: primeBlocks13
theorem primeCertificate12 : PrimeChunks smallPrimes 12288 primeBlocks12 :=
  ⟨primeCheck12, primeCertificate13⟩

def primeBlocks11 : List (ℕ × List ℕ) := (1024, primeValues11) :: primeBlocks12
theorem primeCertificate11 : PrimeChunks smallPrimes 11264 primeBlocks11 :=
  ⟨primeCheck11, primeCertificate12⟩

def primeBlocks10 : List (ℕ × List ℕ) := (1024, primeValues10) :: primeBlocks11
theorem primeCertificate10 : PrimeChunks smallPrimes 10240 primeBlocks10 :=
  ⟨primeCheck10, primeCertificate11⟩

def primeBlocks9 : List (ℕ × List ℕ) := (1024, primeValues9) :: primeBlocks10
theorem primeCertificate9 : PrimeChunks smallPrimes 9216 primeBlocks9 :=
  ⟨primeCheck9, primeCertificate10⟩

def primeBlocks8 : List (ℕ × List ℕ) := (1024, primeValues8) :: primeBlocks9
theorem primeCertificate8 : PrimeChunks smallPrimes 8192 primeBlocks8 :=
  ⟨primeCheck8, primeCertificate9⟩

def primeBlocks7 : List (ℕ × List ℕ) := (1024, primeValues7) :: primeBlocks8
theorem primeCertificate7 : PrimeChunks smallPrimes 7168 primeBlocks7 :=
  ⟨primeCheck7, primeCertificate8⟩

def primeBlocks6 : List (ℕ × List ℕ) := (1024, primeValues6) :: primeBlocks7
theorem primeCertificate6 : PrimeChunks smallPrimes 6144 primeBlocks6 :=
  ⟨primeCheck6, primeCertificate7⟩

def primeBlocks5 : List (ℕ × List ℕ) := (1024, primeValues5) :: primeBlocks6
theorem primeCertificate5 : PrimeChunks smallPrimes 5120 primeBlocks5 :=
  ⟨primeCheck5, primeCertificate6⟩

def primeBlocks4 : List (ℕ × List ℕ) := (1024, primeValues4) :: primeBlocks5
theorem primeCertificate4 : PrimeChunks smallPrimes 4096 primeBlocks4 :=
  ⟨primeCheck4, primeCertificate5⟩

def primeBlocks3 : List (ℕ × List ℕ) := (1024, primeValues3) :: primeBlocks4
theorem primeCertificate3 : PrimeChunks smallPrimes 3072 primeBlocks3 :=
  ⟨primeCheck3, primeCertificate4⟩

def primeBlocks2 : List (ℕ × List ℕ) := (1024, primeValues2) :: primeBlocks3
theorem primeCertificate2 : PrimeChunks smallPrimes 2048 primeBlocks2 :=
  ⟨primeCheck2, primeCertificate3⟩

def primeBlocks1 : List (ℕ × List ℕ) := (1024, primeValues1) :: primeBlocks2
theorem primeCertificate1 : PrimeChunks smallPrimes 1024 primeBlocks1 :=
  ⟨primeCheck1, primeCertificate2⟩

def primeBlocks0 : List (ℕ × List ℕ) := (1024, primeValues0) :: primeBlocks1
theorem primeCertificate0 : PrimeChunks smallPrimes 0 primeBlocks0 :=
  ⟨primeCheck0, primeCertificate1⟩

def verifiedPrimes : List ℕ := primeBlocks0.flatMap Prod.snd
set_option maxRecDepth 100000 in
theorem verifiedPrimePool : PrimePool 16447 [] verifiedPrimes :=
  PrimeChunks.pool smallPrimesComplete (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by decide)))
    (by decide +kernel) primeCertificate0

open OMA.S_oeis_a381616
def proposedTerms15 : List ℕ := 15671 :: 15679 :: 15683 :: 15727 :: 15731 :: 15733 :: 15737 :: 15739 :: 15749 :: 15761 :: 15767 :: 15773 :: 15787 :: 15791 :: 15797 :: 15803 :: 15809 :: 15817 :: 15823 :: 15859 :: 15877 :: 15881 :: 15887 :: 15889 :: 15901 :: 88 :: 15907 :: 15913 :: 15919 :: 15923 :: 15937 :: 15959 :: 15971 :: 15973 :: 15991 :: 16001 :: 16007 :: 16033 :: 16057 :: 16061 :: 16063 :: 16067 :: 16069 :: 16073 :: 16087 :: 16091 :: 16097 :: 16103 :: 16111 :: 16127 :: 16139 :: 16141 :: 16183 :: 16187 :: 16189 :: 16193 :: 16217 :: 16223 :: 16229 :: 16231 :: 16249 :: 16253 :: 16267 :: 16273 :: 16301 :: 16319 :: 16333 :: 16339 :: 16349 :: 16361 :: 16363 :: 16369 :: 16381 :: 16411 :: 16417 :: 16421 :: 16427 :: 16433 :: 16447 :: 105 :: []
def proposedTerms14 : List ℕ := 14557 :: 14561 :: 14563 :: 14591 :: 14593 :: 14621 :: 14627 :: 14629 :: 14633 :: 14639 :: 14653 :: 14657 :: 14669 :: 14683 :: 14699 :: 14713 :: 14717 :: 14723 :: 14731 :: 14737 :: 14741 :: 14747 :: 14753 :: 14759 :: 14767 :: 14771 :: 217 :: 14779 :: 14783 :: 14797 :: 14813 :: 14821 :: 14827 :: 14831 :: 14843 :: 14851 :: 14867 :: 14869 :: 14879 :: 14887 :: 14891 :: 14897 :: 14923 :: 14929 :: 14939 :: 14947 :: 14951 :: 14957 :: 14969 :: 14983 :: 15013 :: 15017 :: 15031 :: 391 :: 15053 :: 15061 :: 15073 :: 15077 :: 15083 :: 15091 :: 15101 :: 15107 :: 15121 :: 15131 :: 86 :: 15137 :: 15139 :: 15149 :: 15161 :: 15173 :: 15187 :: 15193 :: 15199 :: 15217 :: 15227 :: 15233 :: 15241 :: 15259 :: 15263 :: 15269 :: 15271 :: 15277 :: 15287 :: 15289 :: 185 :: 15299 :: 15307 :: 15313 :: 15319 :: 15329 :: 15331 :: 15349 :: 15359 :: 15361 :: 15373 :: 15377 :: 15383 :: 15391 :: 15401 :: 15413 :: 15427 :: 123 :: 15439 :: 15443 :: 15451 :: 15461 :: 15467 :: 15473 :: 15493 :: 15497 :: 15511 :: 15527 :: 15541 :: 15551 :: 15559 :: 15569 :: 15581 :: 15583 :: 15601 :: 15607 :: 15619 :: 15629 :: 15641 :: 15643 :: 15647 :: 15649 :: 15661 :: 15667 :: proposedTerms15
def proposedTerms13 : List ℕ := 13327 :: 13331 :: 13337 :: 13339 :: 13367 :: 13381 :: 13397 :: 13399 :: 13411 :: 13417 :: 13421 :: 13441 :: 13451 :: 13457 :: 13463 :: 117 :: 13469 :: 13477 :: 13487 :: 13499 :: 13513 :: 13523 :: 13537 :: 13553 :: 13567 :: 13577 :: 80 :: 13591 :: 13597 :: 13613 :: 13619 :: 13627 :: 13633 :: 13649 :: 13669 :: 13679 :: 13681 :: 13687 :: 13691 :: 13693 :: 13697 :: 13709 :: 13711 :: 13721 :: 13723 :: 13729 :: 13751 :: 13757 :: 13759 :: 13763 :: 13781 :: 13789 :: 13799 :: 13807 :: 13829 :: 13831 :: 13841 :: 13859 :: 13873 :: 13877 :: 13879 :: 13883 :: 13901 :: 13903 :: 13907 :: 13913 :: 13921 :: 13931 :: 13933 :: 13963 :: 13967 :: 13997 :: 209 :: 13999 :: 14009 :: 14011 :: 14029 :: 14033 :: 14051 :: 14057 :: 14071 :: 14081 :: 14083 :: 14087 :: 14107 :: 14143 :: 14149 :: 14153 :: 14159 :: 14173 :: 14177 :: 14197 :: 14207 :: 14221 :: 14243 :: 14249 :: 14251 :: 14281 :: 14293 :: 14303 :: 14321 :: 14323 :: 14327 :: 14341 :: 14347 :: 78 :: 14369 :: 14387 :: 14389 :: 14401 :: 14407 :: 14411 :: 14419 :: 14423 :: 14431 :: 14437 :: 14447 :: 14449 :: 14461 :: 14479 :: 14489 :: 14503 :: 14519 :: 14533 :: 14537 :: 14543 :: 14549 :: 14551 :: proposedTerms14
def proposedTerms12 : List ℕ := 155 :: 12197 :: 12203 :: 12211 :: 12227 :: 12239 :: 12241 :: 12251 :: 12253 :: 12263 :: 12269 :: 12277 :: 12281 :: 12289 :: 12301 :: 12323 :: 12329 :: 12343 :: 12347 :: 12373 :: 12377 :: 12379 :: 12391 :: 12401 :: 12409 :: 111 :: 12413 :: 12421 :: 12433 :: 12437 :: 12451 :: 12457 :: 12473 :: 12479 :: 12487 :: 12491 :: 12497 :: 12503 :: 12511 :: 12517 :: 12527 :: 12539 :: 12541 :: 12547 :: 12553 :: 12569 :: 12577 :: 12583 :: 12589 :: 12601 :: 12611 :: 12613 :: 12619 :: 12637 :: 12641 :: 12647 :: 12653 :: 12659 :: 12671 :: 12689 :: 12697 :: 12703 :: 12713 :: 12721 :: 203 :: 12739 :: 12743 :: 12757 :: 12763 :: 12781 :: 12791 :: 12799 :: 12809 :: 82 :: 12821 :: 12823 :: 12829 :: 12841 :: 12853 :: 12889 :: 12893 :: 12899 :: 12907 :: 12911 :: 12917 :: 12919 :: 12923 :: 12941 :: 12953 :: 12959 :: 12967 :: 12973 :: 12979 :: 12983 :: 13001 :: 13003 :: 13007 :: 13009 :: 13033 :: 13037 :: 13043 :: 13049 :: 13063 :: 13093 :: 13099 :: 13103 :: 13109 :: 13121 :: 13127 :: 13147 :: 13151 :: 13159 :: 13163 :: 13171 :: 13177 :: 13183 :: 13187 :: 13217 :: 13219 :: 13229 :: 13241 :: 13249 :: 13259 :: 13267 :: 13291 :: 13297 :: 13309 :: 13313 :: proposedTerms13
def proposedTerms11 : List ℕ := 10979 :: 10987 :: 10993 :: 11003 :: 11027 :: 11047 :: 11057 :: 11059 :: 11069 :: 11071 :: 11083 :: 11087 :: 11093 :: 11113 :: 11117 :: 11119 :: 11131 :: 11149 :: 11159 :: 11161 :: 11171 :: 11173 :: 11177 :: 11197 :: 11213 :: 11239 :: 11243 :: 11251 :: 11257 :: 11261 :: 11273 :: 11279 :: 11287 :: 11299 :: 11311 :: 11317 :: 11321 :: 11329 :: 11351 :: 11353 :: 11369 :: 72 :: 11383 :: 11393 :: 11399 :: 289 :: 11411 :: 11423 :: 11437 :: 11443 :: 11447 :: 11467 :: 11471 :: 11483 :: 11489 :: 11491 :: 11497 :: 11503 :: 11519 :: 11527 :: 11549 :: 11551 :: 11579 :: 11587 :: 11593 :: 11597 :: 11617 :: 11621 :: 11633 :: 11657 :: 11677 :: 11681 :: 11689 :: 11699 :: 11701 :: 11717 :: 11719 :: 11731 :: 11743 :: 11777 :: 11779 :: 11783 :: 11789 :: 11801 :: 11807 :: 11813 :: 11821 :: 11827 :: 11831 :: 11833 :: 11839 :: 11863 :: 11867 :: 11887 :: 11897 :: 11903 :: 11909 :: 11923 :: 11927 :: 11933 :: 11939 :: 11941 :: 11953 :: 11959 :: 11969 :: 11971 :: 11981 :: 11987 :: 12007 :: 12011 :: 12037 :: 12041 :: 12043 :: 12049 :: 12071 :: 12073 :: 12097 :: 12101 :: 76 :: 12107 :: 12109 :: 12113 :: 12119 :: 12143 :: 12149 :: 12157 :: 12161 :: 12163 :: proposedTerms12
def proposedTerms10 : List ℕ := 9817 :: 9829 :: 9833 :: 9839 :: 9851 :: 9857 :: 9859 :: 9871 :: 99 :: 9883 :: 9887 :: 9901 :: 9907 :: 9923 :: 9929 :: 9931 :: 9941 :: 9949 :: 9967 :: 9973 :: 10007 :: 10009 :: 10037 :: 10039 :: 10061 :: 10067 :: 10069 :: 10079 :: 10091 :: 74 :: 10093 :: 10099 :: 10103 :: 10111 :: 10133 :: 10139 :: 10141 :: 10151 :: 10159 :: 10163 :: 10169 :: 10177 :: 10181 :: 10193 :: 10211 :: 10223 :: 10243 :: 10247 :: 10253 :: 10259 :: 10267 :: 247 :: 10271 :: 10273 :: 10289 :: 10301 :: 10303 :: 10313 :: 10321 :: 10331 :: 10333 :: 10337 :: 10343 :: 10357 :: 10369 :: 10391 :: 10399 :: 10427 :: 10429 :: 10433 :: 10453 :: 10457 :: 10459 :: 10463 :: 10477 :: 10487 :: 10499 :: 10501 :: 10513 :: 10529 :: 10531 :: 10559 :: 10567 :: 10589 :: 10597 :: 10601 :: 10607 :: 10613 :: 10627 :: 10631 :: 10639 :: 10651 :: 10657 :: 10663 :: 10667 :: 10687 :: 66 :: 10691 :: 10709 :: 10711 :: 145 :: 10723 :: 10729 :: 10733 :: 10739 :: 10753 :: 10771 :: 10781 :: 10789 :: 10799 :: 10831 :: 10837 :: 10847 :: 10853 :: 10859 :: 10861 :: 161 :: 10867 :: 10883 :: 10889 :: 10891 :: 10903 :: 10909 :: 10937 :: 10939 :: 10949 :: 10957 :: 10973 :: proposedTerms11
def proposedTerms9 : List ℕ := 8713 :: 8719 :: 8731 :: 8737 :: 8741 :: 8747 :: 8753 :: 8761 :: 8779 :: 8783 :: 8803 :: 68 :: 8807 :: 8819 :: 8821 :: 8831 :: 8837 :: 8839 :: 8849 :: 8861 :: 8863 :: 8867 :: 8887 :: 8893 :: 8923 :: 8929 :: 8933 :: 8941 :: 8951 :: 8963 :: 8969 :: 8971 :: 8999 :: 9001 :: 9007 :: 9011 :: 93 :: 9013 :: 9029 :: 9041 :: 9043 :: 9049 :: 9059 :: 9067 :: 9091 :: 9103 :: 9109 :: 9127 :: 9133 :: 9137 :: 9151 :: 9157 :: 9161 :: 9173 :: 9181 :: 9187 :: 9199 :: 9203 :: 9209 :: 9221 :: 9227 :: 9239 :: 9241 :: 9257 :: 9277 :: 9281 :: 9283 :: 9293 :: 9311 :: 9319 :: 9323 :: 9337 :: 9341 :: 9343 :: 9349 :: 9371 :: 9377 :: 9391 :: 9397 :: 9403 :: 9413 :: 9419 :: 70 :: 9421 :: 9431 :: 9433 :: 9437 :: 9439 :: 9461 :: 9463 :: 9467 :: 9473 :: 9479 :: 9491 :: 9497 :: 9511 :: 9521 :: 9533 :: 9539 :: 9547 :: 9551 :: 9587 :: 9601 :: 9613 :: 9619 :: 9623 :: 9629 :: 9631 :: 9643 :: 9649 :: 9661 :: 9677 :: 9679 :: 9689 :: 9697 :: 9719 :: 9721 :: 9733 :: 9739 :: 9743 :: 9749 :: 9767 :: 9769 :: 9781 :: 9787 :: 9791 :: 9803 :: 9811 :: proposedTerms10
def proposedTerms8 : List ℕ := 7583 :: 7589 :: 7591 :: 7603 :: 7607 :: 7621 :: 7639 :: 75 :: 7643 :: 58 :: 7649 :: 7669 :: 7673 :: 7681 :: 7687 :: 7691 :: 7699 :: 7703 :: 7717 :: 7723 :: 7727 :: 7741 :: 7753 :: 7757 :: 7759 :: 7789 :: 7793 :: 7817 :: 7823 :: 7829 :: 7841 :: 7853 :: 7867 :: 7873 :: 7877 :: 7879 :: 7883 :: 7901 :: 7907 :: 7919 :: 7927 :: 7933 :: 7937 :: 7949 :: 7951 :: 7963 :: 7993 :: 8009 :: 8011 :: 8017 :: 8039 :: 8053 :: 8059 :: 8069 :: 8081 :: 8087 :: 8089 :: 8093 :: 8101 :: 221 :: 8111 :: 8117 :: 8123 :: 8147 :: 8161 :: 8167 :: 8171 :: 8179 :: 8191 :: 8209 :: 60 :: 8219 :: 8221 :: 8231 :: 8233 :: 8237 :: 8243 :: 8263 :: 8269 :: 8273 :: 8287 :: 8291 :: 8293 :: 8297 :: 8311 :: 8317 :: 8329 :: 8353 :: 8363 :: 8369 :: 8377 :: 8387 :: 8389 :: 8419 :: 8423 :: 8429 :: 8431 :: 253 :: 8443 :: 8447 :: 8461 :: 8467 :: 8501 :: 8513 :: 8521 :: 8527 :: 8537 :: 8539 :: 8543 :: 8563 :: 8573 :: 8581 :: 8597 :: 8599 :: 8609 :: 8623 :: 8627 :: 8629 :: 8641 :: 8647 :: 8663 :: 8669 :: 8677 :: 8681 :: 8689 :: 8693 :: 8699 :: 8707 :: proposedTerms9
def proposedTerms7 : List ℕ := 6473 :: 6481 :: 6491 :: 6521 :: 6529 :: 6547 :: 6551 :: 6553 :: 6563 :: 6569 :: 6571 :: 6577 :: 6581 :: 62 :: 6599 :: 6607 :: 6619 :: 6637 :: 6653 :: 6659 :: 6661 :: 6673 :: 6679 :: 6689 :: 6691 :: 6701 :: 6703 :: 125 :: 6709 :: 6719 :: 6733 :: 6737 :: 6761 :: 6763 :: 6779 :: 6781 :: 6791 :: 6793 :: 6803 :: 6823 :: 6827 :: 6829 :: 6833 :: 6841 :: 6857 :: 6863 :: 6869 :: 6871 :: 6883 :: 6899 :: 6907 :: 6911 :: 6917 :: 6947 :: 6949 :: 6959 :: 6961 :: 6967 :: 6971 :: 87 :: 6977 :: 6983 :: 6991 :: 6997 :: 7001 :: 7013 :: 7019 :: 7027 :: 7039 :: 7043 :: 7057 :: 7069 :: 7079 :: 7103 :: 7109 :: 7121 :: 7127 :: 7129 :: 64 :: 7151 :: 7159 :: 7177 :: 7187 :: 7193 :: 133 :: 7207 :: 7211 :: 7213 :: 7219 :: 7229 :: 7237 :: 7243 :: 7247 :: 7253 :: 7283 :: 7297 :: 7307 :: 7309 :: 7321 :: 7331 :: 7333 :: 7349 :: 7351 :: 7369 :: 7393 :: 7411 :: 7417 :: 7433 :: 7451 :: 7457 :: 7459 :: 7477 :: 7481 :: 7487 :: 7489 :: 7499 :: 7507 :: 7517 :: 7523 :: 7529 :: 7537 :: 7541 :: 7547 :: 7549 :: 7559 :: 7561 :: 7573 :: 7577 :: proposedTerms8
def proposedTerms6 : List ℕ := 5437 :: 5441 :: 5443 :: 5449 :: 5471 :: 5477 :: 5479 :: 5483 :: 5501 :: 5503 :: 5507 :: 5519 :: 5521 :: 5527 :: 5531 :: 5557 :: 5563 :: 5569 :: 5573 :: 5581 :: 5591 :: 54 :: 5623 :: 5639 :: 5641 :: 5647 :: 5651 :: 5653 :: 5657 :: 115 :: 5659 :: 5669 :: 5683 :: 5689 :: 5693 :: 5701 :: 5711 :: 5717 :: 5737 :: 5741 :: 5743 :: 5749 :: 5779 :: 5783 :: 5791 :: 5801 :: 5807 :: 5813 :: 5821 :: 5827 :: 5839 :: 5843 :: 5849 :: 5851 :: 5857 :: 5861 :: 5867 :: 5869 :: 5879 :: 5881 :: 5897 :: 5903 :: 5923 :: 5927 :: 5939 :: 5953 :: 5981 :: 5987 :: 6007 :: 6011 :: 6029 :: 6037 :: 6043 :: 6047 :: 6053 :: 6067 :: 6073 :: 6079 :: 56 :: 6089 :: 6091 :: 6101 :: 6113 :: 6121 :: 6131 :: 841 :: 6133 :: 6143 :: 6151 :: 6163 :: 6173 :: 6197 :: 6199 :: 187 :: 6203 :: 6211 :: 6217 :: 6221 :: 6229 :: 69 :: 6247 :: 6257 :: 6263 :: 6269 :: 6271 :: 6277 :: 6287 :: 6299 :: 6301 :: 6311 :: 6317 :: 6323 :: 6329 :: 6337 :: 6343 :: 6353 :: 6359 :: 6361 :: 6367 :: 6373 :: 6379 :: 6389 :: 6397 :: 6421 :: 6427 :: 6449 :: 6451 :: 6469 :: proposedTerms7
def proposedTerms5 : List ℕ := 4357 :: 4363 :: 4373 :: 4391 :: 4397 :: 4409 :: 4421 :: 4423 :: 4441 :: 4447 :: 4451 :: 4457 :: 4463 :: 4481 :: 4483 :: 4493 :: 4507 :: 4513 :: 4517 :: 4519 :: 4523 :: 4547 :: 4549 :: 4561 :: 81 :: 4567 :: 4583 :: 4591 :: 4597 :: 4603 :: 4621 :: 4637 :: 4639 :: 143 :: 4643 :: 4649 :: 4651 :: 4657 :: 4663 :: 4673 :: 4679 :: 50 :: 4691 :: 4703 :: 4721 :: 4723 :: 4729 :: 4733 :: 4751 :: 4759 :: 4783 :: 4787 :: 4789 :: 4793 :: 4799 :: 4801 :: 4813 :: 4817 :: 4831 :: 4861 :: 4871 :: 4877 :: 4889 :: 4903 :: 4909 :: 4919 :: 4931 :: 4933 :: 4937 :: 4943 :: 4951 :: 4957 :: 4967 :: 4969 :: 4973 :: 4987 :: 4993 :: 4999 :: 5003 :: 5009 :: 5011 :: 5021 :: 5023 :: 5039 :: 5051 :: 5059 :: 5077 :: 5081 :: 63 :: 5087 :: 5099 :: 5101 :: 5107 :: 5113 :: 52 :: 5119 :: 5147 :: 5153 :: 5167 :: 5171 :: 5179 :: 5189 :: 5197 :: 5209 :: 5227 :: 5231 :: 5233 :: 5237 :: 5261 :: 5273 :: 5279 :: 5281 :: 5297 :: 5303 :: 5309 :: 5323 :: 5333 :: 5347 :: 5351 :: 5381 :: 5387 :: 5393 :: 5399 :: 5407 :: 5413 :: 5417 :: 5419 :: 5431 :: proposedTerms6
def proposedTerms4 : List ℕ := 3361 :: 3371 :: 3373 :: 3389 :: 3391 :: 3407 :: 3413 :: 3433 :: 3449 :: 3457 :: 3461 :: 3463 :: 3467 :: 3469 :: 3491 :: 3499 :: 3511 :: 44 :: 3517 :: 3527 :: 3529 :: 45 :: 3533 :: 3539 :: 3541 :: 3547 :: 3557 :: 3559 :: 529 :: 3571 :: 3581 :: 3583 :: 3593 :: 3607 :: 3613 :: 3617 :: 3623 :: 3631 :: 3637 :: 3643 :: 3659 :: 3671 :: 3673 :: 3677 :: 3691 :: 3697 :: 3701 :: 3709 :: 3719 :: 3727 :: 3733 :: 3739 :: 3761 :: 3767 :: 3769 :: 3779 :: 3793 :: 3797 :: 3803 :: 3821 :: 3823 :: 3833 :: 3847 :: 3851 :: 3853 :: 3863 :: 3877 :: 3881 :: 3889 :: 3907 :: 48 :: 3911 :: 3917 :: 3919 :: 3923 :: 3929 :: 3931 :: 3943 :: 3947 :: 3967 :: 3989 :: 4001 :: 4003 :: 4007 :: 4013 :: 4019 :: 4021 :: 4027 :: 4049 :: 4051 :: 4057 :: 4073 :: 119 :: 4079 :: 4091 :: 4093 :: 4099 :: 4111 :: 4127 :: 4129 :: 4133 :: 4139 :: 4153 :: 4157 :: 4159 :: 4177 :: 4201 :: 4211 :: 4217 :: 4219 :: 4229 :: 4231 :: 4241 :: 4243 :: 4253 :: 4259 :: 4261 :: 46 :: 95 :: 4271 :: 4273 :: 4283 :: 4289 :: 4297 :: 4327 :: 4337 :: 4339 :: 4349 :: proposedTerms5
def proposedTerms3 : List ℕ := 2377 :: 2381 :: 2383 :: 2389 :: 2393 :: 2399 :: 2411 :: 2417 :: 2423 :: 2437 :: 2441 :: 2447 :: 2459 :: 2467 :: 2473 :: 2477 :: 2503 :: 2521 :: 2531 :: 2539 :: 40 :: 2543 :: 2549 :: 2551 :: 2557 :: 2579 :: 2591 :: 2593 :: 2609 :: 2617 :: 2621 :: 2633 :: 2647 :: 2657 :: 2659 :: 2663 :: 2671 :: 91 :: 2677 :: 2683 :: 2687 :: 2689 :: 2693 :: 2699 :: 2707 :: 2711 :: 2713 :: 2719 :: 2729 :: 2731 :: 2741 :: 2749 :: 2753 :: 2767 :: 2777 :: 2789 :: 2791 :: 36 :: 2797 :: 2801 :: 2803 :: 2819 :: 2833 :: 2837 :: 2843 :: 2851 :: 2857 :: 2861 :: 2879 :: 2887 :: 2897 :: 2903 :: 2909 :: 2917 :: 2927 :: 2939 :: 2953 :: 2957 :: 2963 :: 2969 :: 2971 :: 2999 :: 3001 :: 121 :: 3011 :: 3019 :: 3023 :: 3037 :: 3041 :: 3049 :: 3061 :: 3067 :: 3079 :: 3083 :: 3089 :: 3109 :: 3119 :: 3121 :: 3137 :: 3163 :: 42 :: 3167 :: 3169 :: 65 :: 3181 :: 3187 :: 3191 :: 3203 :: 3209 :: 3217 :: 3221 :: 3229 :: 3251 :: 3253 :: 3257 :: 3259 :: 3271 :: 3299 :: 3301 :: 3307 :: 3313 :: 3319 :: 3323 :: 3329 :: 3331 :: 3343 :: 3347 :: 3359 :: proposedTerms4
def proposedTerms2 : List ℕ := 1459 :: 1471 :: 57 :: 1481 :: 1483 :: 1487 :: 1489 :: 1493 :: 1499 :: 1511 :: 1523 :: 1531 :: 1543 :: 1549 :: 1553 :: 1559 :: 1567 :: 1571 :: 1579 :: 1583 :: 1597 :: 1601 :: 77 :: 1607 :: 1609 :: 1613 :: 1619 :: 1621 :: 1627 :: 1637 :: 1657 :: 1663 :: 1667 :: 30 :: 1669 :: 1693 :: 1697 :: 1699 :: 1709 :: 1721 :: 1723 :: 1733 :: 1741 :: 1747 :: 1753 :: 1759 :: 1777 :: 1783 :: 1787 :: 1789 :: 1801 :: 1811 :: 1823 :: 1831 :: 1847 :: 1861 :: 1867 :: 1871 :: 1873 :: 1877 :: 1879 :: 1889 :: 1901 :: 1907 :: 1913 :: 1931 :: 1933 :: 1949 :: 34 :: 1951 :: 1973 :: 1979 :: 1987 :: 39 :: 1993 :: 1997 :: 1999 :: 2003 :: 2011 :: 2017 :: 2027 :: 2029 :: 2039 :: 2053 :: 2063 :: 2069 :: 2081 :: 2083 :: 2087 :: 55 :: 2089 :: 2099 :: 2111 :: 2113 :: 2129 :: 2131 :: 2137 :: 2141 :: 2143 :: 2153 :: 2161 :: 2179 :: 2203 :: 2207 :: 2213 :: 2221 :: 2237 :: 38 :: 2239 :: 2243 :: 2251 :: 2267 :: 2269 :: 2273 :: 2281 :: 2287 :: 2293 :: 2297 :: 2309 :: 2311 :: 2333 :: 2339 :: 2341 :: 2347 :: 2351 :: 51 :: 2357 :: 2371 :: proposedTerms3
def proposedTerms1 : List ℕ := 617 :: 619 :: 631 :: 641 :: 643 :: 647 :: 653 :: 659 :: 661 :: 673 :: 677 :: 683 :: 691 :: 18 :: 701 :: 709 :: 719 :: 727 :: 733 :: 739 :: 35 :: 743 :: 751 :: 757 :: 761 :: 769 :: 773 :: 787 :: 797 :: 809 :: 811 :: 821 :: 823 :: 827 :: 829 :: 839 :: 853 :: 857 :: 24 :: 859 :: 863 :: 877 :: 881 :: 883 :: 887 :: 907 :: 911 :: 919 :: 929 :: 169 :: 937 :: 941 :: 947 :: 953 :: 967 :: 971 :: 977 :: 983 :: 991 :: 997 :: 1009 :: 1013 :: 1019 :: 1021 :: 1031 :: 1033 :: 1039 :: 28 :: 1049 :: 1051 :: 1061 :: 1063 :: 33 :: 1069 :: 1087 :: 1091 :: 1093 :: 1097 :: 1103 :: 1109 :: 1117 :: 1123 :: 1129 :: 1151 :: 1153 :: 1163 :: 1171 :: 1181 :: 1187 :: 1193 :: 1201 :: 1213 :: 1217 :: 1223 :: 26 :: 1229 :: 1231 :: 1237 :: 1249 :: 1259 :: 1277 :: 1279 :: 1283 :: 1289 :: 1291 :: 1297 :: 85 :: 1301 :: 1303 :: 1307 :: 1319 :: 1321 :: 1327 :: 1361 :: 1367 :: 1373 :: 1381 :: 1399 :: 1409 :: 1423 :: 1427 :: 1429 :: 1433 :: 1439 :: 1447 :: 1451 :: 1453 :: 32 :: proposedTerms2
def proposedTerms0 : List ℕ := 1 :: 2 :: 3 :: 5 :: 7 :: 11 :: 4 :: 13 :: 17 :: 19 :: 23 :: 29 :: 9 :: 31 :: 37 :: 8 :: 41 :: 43 :: 47 :: 53 :: 59 :: 61 :: 6 :: 67 :: 71 :: 73 :: 79 :: 83 :: 89 :: 25 :: 97 :: 101 :: 103 :: 107 :: 109 :: 12 :: 113 :: 127 :: 131 :: 137 :: 139 :: 149 :: 151 :: 157 :: 163 :: 167 :: 10 :: 173 :: 179 :: 181 :: 191 :: 193 :: 197 :: 199 :: 49 :: 211 :: 223 :: 227 :: 229 :: 233 :: 239 :: 241 :: 15 :: 16 :: 251 :: 257 :: 263 :: 269 :: 271 :: 277 :: 281 :: 283 :: 293 :: 307 :: 311 :: 313 :: 317 :: 331 :: 14 :: 337 :: 347 :: 349 :: 353 :: 359 :: 367 :: 373 :: 379 :: 383 :: 389 :: 397 :: 27 :: 401 :: 409 :: 419 :: 421 :: 431 :: 433 :: 439 :: 443 :: 20 :: 449 :: 457 :: 461 :: 463 :: 467 :: 479 :: 487 :: 491 :: 499 :: 503 :: 509 :: 521 :: 21 :: 523 :: 541 :: 547 :: 557 :: 563 :: 569 :: 571 :: 577 :: 587 :: 22 :: 593 :: 599 :: 601 :: 607 :: 613 :: proposedTerms1

def prefixTable : List (ℕ × ℕ) := [(1, 1), (7, 4), (13, 9), (16, 8), (23, 6), (30, 25), (36, 12), (47, 10), (55, 49), (63, 15), (64, 16), (79, 14), (91, 27), (100, 20), (113, 21), (123, 22), (142, 18), (149, 35), (167, 24), (178, 169), (196, 28), (201, 33), (223, 26), (235, 85), (256, 32), (259, 57), (279, 77), (290, 30), (325, 34), (330, 39), (346, 55), (364, 38), (382, 51), (405, 40), (422, 91), (442, 36), (468, 121), (485, 42), (488, 65), (530, 44), (534, 45), (541, 529), (583, 48), (605, 119), (630, 46), (631, 95), (665, 81), (674, 143), (682, 50), (729, 63), (735, 52), (790, 54), (798, 115), (847, 56), (854, 841), (862, 187), (868, 69), (910, 62), (924, 125), (956, 87), (975, 64), (981, 133), (1032, 75), (1034, 58), (1084, 221), (1095, 60), (1122, 253), (1164, 68), (1189, 93), (1235, 70), (1289, 99), (1310, 74), (1332, 247), (1377, 66), (1381, 145), (1397, 161), (1450, 72), (1454, 289), (1527, 76), (1537, 155), (1562, 111), (1601, 203), (1610, 82), (1680, 117), (1691, 80), (1737, 209), (1770, 78), (1819, 217), (1846, 391), (1857, 86), (1877, 185), (1894, 123), (1946, 88), (2000, 105)]
def packedTable : List (ℕ × ℕ) :=
  let data : ℕ := 0x69fa02c79a1efb3173d5456e82c3f363678d89dba8d1d922869b1d7480a5928cbc8237e1a26f008997dd21b5c245aa286ba92359442ac27bd3412a8f0c7424469a62eca5112461fb1883c88e6ec3c0ea05097020857aa203cf15dde0fae703e71c22b642edaf692d583869e39b1e0d98b068b7c3f5b2192aa23d510a2a645f4ee172761dd2e86091e1143a16a160b1090827a02a3ca3c9d4090dd0b66982832a1997e098b606e56827294111450789109a45c39206101001547583437c211920e0c42a45903029c2312a0908e0583d82a1c4140c80d85b038278201000f07e18837028178180901903c03017020080120340400e00801
  (List.range 94).map fun k =>
    let word := data / (2 ^ (21 * k))
    (word % 2048, word / 2048 % 1024)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem marksEq : packedTable = prefixTable := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedPrefix : (verifyPrefix 0 proposedTerms0 prefixTable verifiedPrimes).isSome = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem prefixTrace : PrefixTrace (fun i => prefixTable.lookup i) 2000 proposedTerms0.reverse := by
  have ht := verifyPrefix_trace verifiedPrimePool (marks := prefixTable) (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp
      (show prefixTable.all (fun e => 0 < e.1) = true by decide) e he)) checkedPrefix
  rw [show proposedTerms0.length = 2000 by decide +kernel] at ht
  exact ht

theorem fromPackedProfile (known : PrefixProfile (fun i => packedTable.lookup i) 2000) :
    build 2000 = proposedTerms0.reverse := by
  rw [marksEq] at known
  exact prefixTrace.build_eq known

def replayBoundary := checkpointState130
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem replayBoundaryIndex : replayBoundary.1 = 2000 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem replayBoundaryHistory : replayBoundary.2.history = proposedTerms0.reverse := by
  decide +kernel
theorem replayBoundaryCorrect : replayBoundary.2.history = build 2000 :=
  replayBoundaryIndex ▸ sound130.1
theorem firstSegmentProfile : PrefixProfile (fun i => packedTable.lookup i) 2000 := by
  rw [marksEq]
  exact prefixTrace.profile (replayBoundaryCorrect.symm.trans replayBoundaryHistory)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstSegmentRun1 : IsRunStart 1 1033 := by
  apply sliceRun_sound (window := [58, 7643, 75]) replayBoundaryCorrect (by decide)
    (by decide) (by decide) (by rfl)
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstSegmentRun2 : IsRunStart 2 14 := by
  apply sliceRun_sound (window := [8, 37, 31, 9]) replayBoundaryCorrect (by decide)
    (by decide) (by decide) (by rfl)
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstSegmentRun3 : IsRunStart 3 531 := by
  apply sliceRun_sound (window := [45, 3529, 3527, 3517, 44]) replayBoundaryCorrect (by decide)
    (by decide) (by decide) (by rfl)
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstSegmentRun4 : IsRunStart 4 197 := by
  apply sliceRun_sound (window := [33, 1063, 1061, 1051, 1049, 28]) replayBoundaryCorrect (by decide)
    (by decide) (by decide) (by rfl)
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstSegmentRun5 : IsRunStart 5 2 := by
  apply sliceRun_sound (window := [4, 11, 7, 5, 3, 2, 1]) replayBoundaryCorrect (by decide)
    (by decide) (by decide) (by rfl)
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstSegmentRun6 : IsRunStart 6 17 := by
  apply sliceRun_sound (window := [6, 61, 59, 53, 47, 43, 41, 8]) replayBoundaryCorrect (by decide)
    (by decide) (by decide) (by rfl)
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstSegmentRun7 : IsRunStart 7 48 := by
  apply sliceRun_sound (window := [49, 199, 197, 193, 191, 181, 179, 173, 10]) replayBoundaryCorrect (by decide)
    (by decide) (by decide) (by rfl)
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstSegmentRun8 : IsRunStart 8 92 := by
  apply sliceRun_sound (window := [20, 443, 439, 433, 431, 421, 419, 409, 401, 27]) replayBoundaryCorrect (by decide)
    (by decide) (by decide) (by rfl)
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstSegmentRun9 : IsRunStart 9 114 := by
  apply sliceRun_sound (window := [22, 587, 577, 571, 569, 563, 557, 547, 541, 523, 21]) replayBoundaryCorrect (by decide)
    (by decide) (by decide) (by rfl)
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstSegmentRun10 : IsRunStart 10 37 := by
  apply sliceRun_sound (window := [10, 167, 163, 157, 151, 149, 139, 137, 131, 127, 113, 12]) replayBoundaryCorrect (by decide)
    (by decide) (by decide) (by rfl)
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstSegmentRun11 : IsRunStart 11 80 := by
  apply sliceRun_sound (window := [27, 397, 389, 383, 379, 373, 367, 359, 353, 349, 347, 337, 14]) replayBoundaryCorrect (by decide)
    (by decide) (by decide) (by rfl)
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstSegmentRun12 : IsRunStart 12 101 := by
  apply sliceRun_sound (window := [21, 521, 509, 503, 499, 491, 487, 479, 467, 463, 461, 457, 449, 20]) replayBoundaryCorrect (by decide)
    (by decide) (by decide) (by rfl)
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstSegmentRun13 : IsRunStart 13 911 := by
  apply sliceRun_sound (window := [125, 6703, 6701, 6691, 6689, 6679, 6673, 6661, 6659, 6653, 6637, 6619, 6607, 6599, 62]) replayBoundaryCorrect (by decide)
    (by decide) (by decide) (by rfl)
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstSegmentRun14 : IsRunStart 14 65 := by
  apply sliceRun_sound (window := [14, 331, 317, 313, 311, 307, 293, 283, 281, 277, 271, 269, 263, 257, 251, 16]) replayBoundaryCorrect (by decide)
    (by decide) (by decide) (by rfl)
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstSegmentRun15 : IsRunStart 15 331 := by
  apply sliceRun_sound (window := [55, 2087, 2083, 2081, 2069, 2063, 2053, 2039, 2029, 2027, 2017, 2011, 2003, 1999, 1997, 1993, 39]) replayBoundaryCorrect (by decide)
    (by decide) (by decide) (by rfl)
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstSegmentRun16 : IsRunStart 16 406 := by
  apply sliceRun_sound (window := [91, 2671, 2663, 2659, 2657, 2647, 2633, 2621, 2617, 2609, 2593, 2591, 2579, 2557, 2551, 2549, 2543, 40]) replayBoundaryCorrect (by decide)
    (by decide) (by decide) (by rfl)
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstSegmentRun17 : IsRunStart 17 150 := by
  apply sliceRun_sound (window := [24, 857, 853, 839, 829, 827, 823, 821, 811, 809, 797, 787, 773, 769, 761, 757, 751, 743, 35]) replayBoundaryCorrect (by decide)
    (by decide) (by decide) (by rfl)
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstSegmentRun18 : IsRunStart 18 124 := by
  apply sliceRun_sound (window := [18, 691, 683, 677, 673, 661, 659, 653, 647, 643, 641, 631, 619, 617, 613, 607, 601, 599, 593, 22]) replayBoundaryCorrect (by decide)
    (by decide) (by decide) (by rfl)
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstSegmentRun19 : IsRunStart 19 260 := by
  apply sliceRun_sound (window := [77, 1601, 1597, 1583, 1579, 1571, 1567, 1559, 1553, 1549, 1543, 1531, 1523, 1511, 1499, 1493, 1489, 1487, 1483, 1481, 57]) replayBoundaryCorrect (by decide)
    (by decide) (by decide) (by rfl)
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstSegmentRun20 : IsRunStart 20 236 := by
  apply sliceRun_sound (window := [32, 1453, 1451, 1447, 1439, 1433, 1429, 1427, 1423, 1409, 1399, 1381, 1373, 1367, 1361, 1327, 1321, 1319, 1307, 1303, 1301, 85]) replayBoundaryCorrect (by decide)
    (by decide) (by decide) (by rfl)
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstSegmentRun21 : IsRunStart 21 202 := by
  apply sliceRun_sound (window := [26, 1223, 1217, 1213, 1201, 1193, 1187, 1181, 1171, 1163, 1153, 1151, 1129, 1123, 1117, 1109, 1103, 1097, 1093, 1091, 1087, 1069, 33]) replayBoundaryCorrect (by decide)
    (by decide) (by decide) (by rfl)
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstSegmentRun22 : IsRunStart 22 383 := by
  apply sliceRun_sound (window := [40, 2539, 2531, 2521, 2503, 2477, 2473, 2467, 2459, 2447, 2441, 2437, 2423, 2417, 2411, 2399, 2393, 2389, 2383, 2381, 2377, 2371, 2357, 51]) replayBoundaryCorrect (by decide)
    (by decide) (by decide) (by rfl)
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstSegmentRun24 : IsRunStart 24 606 := by
  apply sliceRun_sound (window := [46, 4261, 4259, 4253, 4243, 4241, 4231, 4229, 4219, 4217, 4211, 4201, 4177, 4159, 4157, 4153, 4139, 4133, 4129, 4127, 4111, 4099, 4093, 4091, 4079, 119]) replayBoundaryCorrect (by decide)
    (by decide) (by decide) (by rfl)
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstSegmentRun25 : IsRunStart 25 443 := by
  apply sliceRun_sound (window := [121, 3001, 2999, 2971, 2969, 2963, 2957, 2953, 2939, 2927, 2917, 2909, 2903, 2897, 2887, 2879, 2861, 2857, 2851, 2843, 2837, 2833, 2819, 2803, 2801, 2797, 36]) replayBoundaryCorrect (by decide)
    (by decide) (by decide) (by rfl)
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstSegmentRun26 : IsRunStart 26 1096 := by
  apply sliceRun_sound (window := [253, 8431, 8429, 8423, 8419, 8389, 8387, 8377, 8369, 8363, 8353, 8329, 8317, 8311, 8297, 8293, 8291, 8287, 8273, 8269, 8263, 8243, 8237, 8233, 8231, 8221, 8219, 60]) replayBoundaryCorrect (by decide)
    (by decide) (by decide) (by rfl)
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstSegmentRun31 : IsRunStart 31 925 := by
  apply sliceRun_sound (window := [87, 6971, 6967, 6961, 6959, 6949, 6947, 6917, 6911, 6907, 6899, 6883, 6871, 6869, 6863, 6857, 6841, 6833, 6829, 6827, 6823, 6803, 6793, 6791, 6781, 6779, 6763, 6761, 6737, 6733, 6719, 6709, 125]) replayBoundaryCorrect (by decide)
    (by decide) (by decide) (by rfl)
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstSegmentRun32 : IsRunStart 32 1738 := by
  apply sliceRun_sound (window := [78, 14347, 14341, 14327, 14323, 14321, 14303, 14293, 14281, 14251, 14249, 14243, 14221, 14207, 14197, 14177, 14173, 14159, 14153, 14149, 14143, 14107, 14087, 14083, 14081, 14071, 14057, 14051, 14033, 14029, 14011, 14009, 13999, 209]) replayBoundaryCorrect (by decide)
    (by decide) (by decide) (by rfl)
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstSegmentRun33 : IsRunStart 33 632 := by
  apply sliceRun_sound (window := [81, 4561, 4549, 4547, 4523, 4519, 4517, 4513, 4507, 4493, 4483, 4481, 4463, 4457, 4451, 4447, 4441, 4423, 4421, 4409, 4397, 4391, 4373, 4363, 4357, 4349, 4339, 4337, 4327, 4297, 4289, 4283, 4273, 4271, 95]) replayBoundaryCorrect (by decide)
    (by decide) (by decide) (by rfl)
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstSegmentRun34 : IsRunStart 34 291 := by
  apply sliceRun_sound (window := [34, 1949, 1933, 1931, 1913, 1907, 1901, 1889, 1879, 1877, 1873, 1871, 1867, 1861, 1847, 1831, 1823, 1811, 1801, 1789, 1787, 1783, 1777, 1759, 1753, 1747, 1741, 1733, 1723, 1721, 1709, 1699, 1697, 1693, 1669, 30]) replayBoundaryCorrect (by decide)
    (by decide) (by decide) (by rfl)
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstSegmentRun38 : IsRunStart 38 1563 := by
  apply sliceRun_sound (window := [203, 12721, 12713, 12703, 12697, 12689, 12671, 12659, 12653, 12647, 12641, 12637, 12619, 12613, 12611, 12601, 12589, 12583, 12577, 12569, 12553, 12547, 12541, 12539, 12527, 12517, 12511, 12503, 12497, 12491, 12487, 12479, 12473, 12457, 12451, 12437, 12433, 12421, 12413, 111]) replayBoundaryCorrect (by decide)
    (by decide) (by decide) (by rfl)
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstSegmentRun41 : IsRunStart 41 489 := by
  apply sliceRun_sound (window := [44, 3511, 3499, 3491, 3469, 3467, 3463, 3461, 3457, 3449, 3433, 3413, 3407, 3391, 3389, 3373, 3371, 3361, 3359, 3347, 3343, 3331, 3329, 3323, 3319, 3313, 3307, 3301, 3299, 3271, 3259, 3257, 3253, 3251, 3229, 3221, 3217, 3209, 3203, 3191, 3187, 3181, 65]) replayBoundaryCorrect (by decide)
    (by decide) (by decide) (by rfl)
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a381616_R1_H1_R1.H1 := by
  refine ⟨firstSegmentProfile, ?_⟩
  intro n hn hmax
  interval_cases n
  · intros; exact ⟨1033, by decide, firstSegmentRun1⟩
  · intros; exact ⟨14, by decide, firstSegmentRun2⟩
  · intros; exact ⟨531, by decide, firstSegmentRun3⟩
  · intros; exact ⟨197, by decide, firstSegmentRun4⟩
  · intros; exact ⟨2, by decide, firstSegmentRun5⟩
  · intros; exact ⟨17, by decide, firstSegmentRun6⟩
  · intros; exact ⟨48, by decide, firstSegmentRun7⟩
  · intros; exact ⟨92, by decide, firstSegmentRun8⟩
  · intros; exact ⟨114, by decide, firstSegmentRun9⟩
  · intros; exact ⟨37, by decide, firstSegmentRun10⟩
  · intros; exact ⟨80, by decide, firstSegmentRun11⟩
  · intros; exact ⟨101, by decide, firstSegmentRun12⟩
  · intros; exact ⟨911, by decide, firstSegmentRun13⟩
  · intros; exact ⟨65, by decide, firstSegmentRun14⟩
  · intros; exact ⟨331, by decide, firstSegmentRun15⟩
  · intros; exact ⟨406, by decide, firstSegmentRun16⟩
  · intros; exact ⟨150, by decide, firstSegmentRun17⟩
  · intros; exact ⟨124, by decide, firstSegmentRun18⟩
  · intros; exact ⟨260, by decide, firstSegmentRun19⟩
  · intros; exact ⟨236, by decide, firstSegmentRun20⟩
  · intros; exact ⟨202, by decide, firstSegmentRun21⟩
  · intros; exact ⟨383, by decide, firstSegmentRun22⟩
  · intros; contradiction
  · intros; exact ⟨606, by decide, firstSegmentRun24⟩
  · intros; exact ⟨443, by decide, firstSegmentRun25⟩
  · intros; exact ⟨1096, by decide, firstSegmentRun26⟩
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; exact ⟨925, by decide, firstSegmentRun31⟩
  · intros; exact ⟨1738, by decide, firstSegmentRun32⟩
  · intros; exact ⟨632, by decide, firstSegmentRun33⟩
  · intros; exact ⟨291, by decide, firstSegmentRun34⟩
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; exact ⟨1563, by decide, firstSegmentRun38⟩
  · intros; contradiction
  · intros; contradiction
  · intros; exact ⟨489, by decide, firstSegmentRun41⟩
  · intros; contradiction
  · intros; contradiction
