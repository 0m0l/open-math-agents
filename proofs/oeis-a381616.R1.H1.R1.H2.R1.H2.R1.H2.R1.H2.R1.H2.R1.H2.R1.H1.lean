import OMAReductions.R_oeis_a381616_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

theorem LastFactors.congr_prime {history : List ℕ} {a b : ℕ → ℕ}
    (valid : LastFactors history a) (agree : ∀ p : ℕ, p.Prime → a p = b p) :
    LastFactors history b := by
  intro p hp
  rw [← agree p hp]
  exact valid p hp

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

/-- The mask identifies nonzero leaves. Saturated leaves use the limit without
consuming a digit, and the remaining leaves store offsets in a fixed radix. -/
private def unpackSnapshot (offset limit radix : ℕ) : ℕ → ℕ → ℕ → ℕ → DeadlineTree × ℕ
  | 0, mask, saturated, word =>
    if mask = 0 then (.uniform 0, word)
    else if saturated ≠ 0 then (.uniform limit, word)
    else (.uniform (offset + word % radix), word / radix)
  | depth + 1, mask, saturated, word =>
    if mask = 0 then (.uniform 0, word)
    else
      let half := 2 ^ (2 ^ depth)
      let left := unpackSnapshot offset limit radix depth (mask % half) (saturated % half) word
      let right := unpackSnapshot offset limit radix depth (mask / half) (saturated / half) left.2
      (join left.1 right.1, right.2)

def snapshotBlock (depth packed : ℕ) : DeadlineTree :=
  let radix := 2 ^ (2 ^ depth)
  (unpackSnapshot 0 0 262144 depth (packed % radix) 0 (packed / radix)).1

def boundedSnapshotBlock (depth packed offset limit digitRadix : ℕ) : DeadlineTree :=
  let radix := 2 ^ (2 ^ depth)
  (unpackSnapshot offset limit digitRadix depth (packed % radix)
    (packed / radix % radix) (packed / radix / radix)).1

private theorem unpackSnapshot_valid (offset limit radix depth mask saturated word : ℕ) :
    (unpackSnapshot offset limit radix depth mask saturated word).1.Valid depth := by
  induction depth generalizing mask saturated word with
  | zero =>
    simp only [unpackSnapshot]
    split <;> try trivial
    split <;> trivial
  | succ depth ih =>
    simp only [unpackSnapshot]
    split
    · trivial
    · exact ⟨rfl, ih _ _ _, ih _ _ _⟩

theorem snapshotBlock_valid (depth packed : ℕ) : (snapshotBlock depth packed).Valid depth :=
  unpackSnapshot_valid _ _ _ _ _ _ _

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

/-- A composite below the next unused prime is blocked if its window covers
the full history: its least prime factor has already occurred. -/
theorem large_composite_blocked {n p m : ℕ}
    (least : ∀ q : ℕ, q.Prime → q ∉ build n → p ≤ q)
    (two : 2 ≤ m) (composite : ¬ m.Prime) (below : m < p) (window : n ≤ m) :
    ¬ Eligible (build n) m := by
  intro candidate
  have factorPrime := Nat.minFac_prime (show m ≠ 1 by omega)
  have factorBelow := (Nat.not_prime_iff_minFac_lt two).mp composite
  have used : m.minFac ∈ build n := by
    by_contra absent
    exact (not_le_of_gt (factorBelow.trans below)) (least _ factorPrime absent)
  obtain ⟨i, inside, occurrence⟩ := List.mem_iff_getElem.mp used
  have near : i < min m (build n).length := by
    rw [min_eq_right ((build_length n).le.trans window)]
    exact inside
  have coprime := candidate.2.2 i near
  rw [List.getD_eq_getElem _ _ inside, occurrence] at coprime
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨m.minFac, factorPrime, Nat.minFac_dvd m, dvd_rfl⟩) coprime

theorem one_mem_build_succ (n : ℕ) : 1 ∈ build (n + 1) := by
  induction n with
  | zero =>
    have eligible : Eligible (build 0) 1 := by simp [Eligible, build]
    rw [build_succ_of_least eligible (fun k lower h => by have := h.1; omega)]
    exact List.mem_cons_self
  | succ n ih =>
    rw [build_cons]
    exact List.mem_cons_of_mem _ ih

/-- Once 1 is used, only smaller composites with short windows can prevent
an eligible candidate at or below the next unused prime from being chosen. -/
theorem build_succ_of_small_composites {n p m : ℕ} (started : 0 < n)
    (least : ∀ q : ℕ, q.Prime → q ∉ build n → p ≤ q)
    (chosen : Eligible (build n) m) (bound : m ≤ p)
    (checked : ∀ k, 2 ≤ k → k < m → k < n → ¬ k.Prime → ¬ Eligible (build n) k) :
    build (n + 1) = m :: build n := by
  apply build_succ_of_least chosen
  intro k smaller candidate
  by_cases one : k = 1
  · subst k
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero started.ne'
    exact candidate.2.1 (one_mem_build_succ n)
  have two : 2 ≤ k := by have positive := candidate.1; omega
  by_cases prime : k.Prime
  · exact (not_le_of_gt (smaller.trans_le bound)) (least k prime candidate.2.1)
  by_cases short : k < n
  · exact checked k two smaller short prime candidate
  · exact large_composite_blocked least two prime (smaller.trans_le bound) (by omega) candidate

/-- Large primes cannot divide a smaller candidate. Replace them by 1
while retaining their positions for the candidate's lookback window. -/
def shortHistory (cap : ℕ) (history : List ℕ) : List ℕ :=
  history.map (fun m => if cap < m then 1 else m)

theorem eligible_shortHistory {cap m : ℕ} {history : List ℕ}
    (two : 2 ≤ m) (small : m ≤ cap)
    (large : ∀ a ∈ history, cap < a → a.Prime) :
    Eligible (shortHistory cap history) m ↔ Eligible history m := by
  have lengthEq : (shortHistory cap history).length = history.length := by simp [shortHistory]
  have membership : m ∈ shortHistory cap history ↔ m ∈ history := by
    unfold shortHistory
    constructor
    · intro present
      obtain ⟨a, ha, value⟩ := List.mem_map.mp present
      by_cases aboveCap : cap < a
      · simp [aboveCap] at value
        omega
      · rw [if_neg aboveCap] at value
        exact value ▸ ha
    · intro present
      exact List.mem_map.mpr ⟨m, present, if_neg (not_lt_of_ge small)⟩
  have entries (i : ℕ) (inside : i < history.length) :
      Nat.Coprime m ((shortHistory cap history).getD i 0) ↔
        Nat.Coprime m (history.getD i 0) := by
    rw [List.getD_eq_getElem _ _ (by simpa only [lengthEq] using inside),
      List.getD_eq_getElem _ _ inside]
    simp only [shortHistory, List.getElem_map]
    split
    · rename_i aboveCap
      have prime := large _ (List.getElem_mem inside) aboveCap
      have notDivides : ¬ history[i] ∣ m := by
        intro divides
        have le := Nat.le_of_dvd (show 0 < m by omega) divides
        omega
      exact iff_of_true (Nat.coprime_one_right _) (prime.coprime_iff_not_dvd.mpr notDivides).symm
    · rfl
  unfold Eligible
  rw [lengthEq, membership]
  constructor
  · intro h
    exact ⟨h.1, h.2.1, fun i near => (entries i ((lt_min_iff.mp near).2)).mp (h.2.2 i near)⟩
  · intro h
    exact ⟨h.1, h.2.1, fun i near => (entries i ((lt_min_iff.mp near).2)).mpr (h.2.2 i near)⟩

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

/-- Decode proposed prime positions. Each interval is checked independently
against `primeSegment`; the gaps alone carry no primality claim. -/
def unpackPrimeGaps (radix : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | count + 1, start, packed =>
    let next := start + packed % radix
    next :: unpackPrimeGaps radix count next (packed / radix)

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


namespace A381616Certificate

def HistoryIndex.extendShort (depth cap : ℕ) : List ℕ → HistoryIndex → HistoryIndex
  | [], index => index
  | m :: history, index =>
    let prior := extendShort depth cap history index
    let pos := prior.size + 1
    if cap < m then { prior with size := pos }
    else ⟨pos, writeFactors depth pos m.primeFactorsList prior.lastPositions,
      writeFactors depth 1 [m] prior.used⟩

def shortHistoryIndex (depth cap : ℕ) (history : List ℕ) : HistoryIndex :=
  HistoryIndex.extendShort depth cap history ⟨0, .uniform 0, .uniform 0⟩

theorem shortHistoryIndex_sound {depth cap : ℕ} {history : List ℕ}
    (capBound : cap ≤ 2 ^ depth) (positive : ∀ m ∈ history, 0 < m) :
    let index := shortHistoryIndex depth cap history
    index.size = history.length ∧
      LastFactors (shortHistory cap history) (lastAt depth index.lastPositions) ∧
      ∀ m, 2 ≤ m → m ≤ cap → (index.contains depth m = true ↔ m ∈ history) := by
  induction history with
  | nil =>
    refine ⟨rfl, (initial_sound depth 1).2.2, fun m _ _ => ?_⟩
    cases depth <;> simp [HistoryIndex.contains, shortHistoryIndex,
      HistoryIndex.extendShort, lastAt, DeadlineTree.lookup]
  | cons m history ih =>
    let prior := shortHistoryIndex depth cap history
    obtain ⟨size, lastValid, usedValid⟩ := ih (fun a ha => positive a (List.mem_cons_of_mem _ ha))
    have head := positive m List.mem_cons_self
    by_cases large : cap < m
    · simp only [shortHistoryIndex, HistoryIndex.extendShort, if_pos large]
      refine ⟨congrArg (· + 1) size, ?_, ?_⟩
      · change LastFactors (shortHistory cap (m :: history)) (lastAt depth prior.lastPositions)
        have retained := (lastFactors_cons lastValid 1).congr_prime
          (b := lastAt depth (shortHistoryIndex depth cap history).lastPositions)
          (fun p hp => by simp [hp.not_dvd_one])
        simpa only [shortHistory, List.map_cons, if_pos large] using retained
      · intro a ha bound
        have different : a ≠ m := by omega
        change (prior.contains depth a = true ↔ a ∈ m :: history)
        simpa only [List.mem_cons, or_iff_right different] using usedValid a ha bound
    · simp only [shortHistoryIndex, HistoryIndex.extendShort, if_neg large]
      have mBound : m ≤ 2 ^ depth := (le_of_not_gt large).trans capBound
      have factorBounds : ∀ p ∈ m.primeFactorsList, 0 < p ∧ p ≤ 2 ^ depth := by
        intro p hp
        exact ⟨(Nat.prime_of_mem_primeFactorsList hp).pos,
          (Nat.le_of_dvd head (Nat.dvd_of_mem_primeFactorsList hp)).trans mBound⟩
      refine ⟨congrArg (· + 1) size, ?_, ?_⟩
      · change LastFactors (shortHistory cap (m :: history)) (lastAt depth
          (writeFactors depth (prior.size + 1) m.primeFactorsList prior.lastPositions))
        have lengthEq : (shortHistory cap history).length = history.length := by simp [shortHistory]
        rw [show prior.size = history.length from size, ← lengthEq]
        have eq := funext (lastAt_writeFactors
          (position := (shortHistory cap history).length + 1) prior.lastPositions factorBounds)
        have marked := eq ▸ lastFactors_mark lastValid (factors_primeFactorsList head)
        simpa only [shortHistory, List.map_cons, if_neg large] using marked
      · intro a ha bound
        change (lastAt depth (writeFactors depth 1 [m] prior.used) a != 0) = true ↔ _
        rw [lastAt_writeFactors _ (ps := [m]) (by simpa using And.intro head mBound)]
        by_cases eq : a = m
        · subst a
          simp [markFactors]
        · simpa only [markFactors, List.contains_iff_mem, List.mem_singleton, if_neg eq,
            List.mem_cons, or_iff_right eq, List.not_mem_nil, if_false, HistoryIndex.contains]
            using usedValid a ha bound


theorem HistoryIndex.extendShort_append (depth cap : ℕ)
    (newer older : List ℕ) (index : HistoryIndex) :
    HistoryIndex.extendShort depth cap (newer ++ older) index =
      HistoryIndex.extendShort depth cap newer (HistoryIndex.extendShort depth cap older index) := by
  induction newer with
  | nil => rfl
  | cons m newer ih => simp only [List.cons_append, HistoryIndex.extendShort, ih]

def ComputedShortHistoryIndex (depth cap : ℕ)
    (terms : List ℕ) (prior : HistoryIndex) :=
  { next : HistoryIndex // HistoryIndex.extendShort depth cap terms prior = next }

theorem ComputedShortHistoryIndex.index_eq {depth cap : ℕ} {terms older : List ℕ}
    {prior : HistoryIndex} (checked : ComputedShortHistoryIndex depth cap terms prior)
    (olderEq : shortHistoryIndex depth cap older = prior) :
    shortHistoryIndex depth cap (terms ++ older) = checked.val := by
  unfold shortHistoryIndex at *
  rw [HistoryIndex.extendShort_append, olderEq]
  exact checked.property

end A381616Certificate


open A381616Certificate
def emptyIndex := shortHistoryIndex 14 12110 []

def indexTerms1 : List ℕ := [613, 607, 601, 599, 593, 22, 587, 577, 571, 569, 563, 557, 547, 541, 523, 21, 521, 509, 503, 499, 491, 487, 479, 467, 463, 461, 457, 449, 20, 443, 439, 433, 431, 421, 419, 409, 401, 27, 397, 389, 383, 379, 373, 367, 359, 353, 349, 347, 337, 14, 331, 317, 313, 311, 307, 293, 283, 281, 277, 271, 269, 263, 257, 251, 16, 15, 241, 239, 233, 229, 227, 223, 211, 49, 199, 197, 193, 191, 181, 179, 173, 10, 167, 163, 157, 151, 149, 139, 137, 131, 127, 113, 12, 109, 107, 103, 101, 97, 25, 89, 83, 79, 73, 71, 67, 6, 61, 59, 53, 47, 43, 41, 8, 37, 31, 9, 29, 23, 19, 17, 13, 4, 11, 7, 5, 3, 2, 1]
def indexHistory1 := indexTerms1 ++ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint1 : ComputedShortHistoryIndex 14 12110 indexTerms1 emptyIndex := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState1 : HistoryIndex := indexCheckpoint1.val
theorem indexEq1 : shortHistoryIndex 14 12110 indexHistory1 = indexState1 :=
  indexCheckpoint1.index_eq rfl

def indexTerms2 : List ℕ := [32, 1453, 1451, 1447, 1439, 1433, 1429, 1427, 1423, 1409, 1399, 1381, 1373, 1367, 1361, 1327, 1321, 1319, 1307, 1303, 1301, 85, 1297, 1291, 1289, 1283, 1279, 1277, 1259, 1249, 1237, 1231, 1229, 26, 1223, 1217, 1213, 1201, 1193, 1187, 1181, 1171, 1163, 1153, 1151, 1129, 1123, 1117, 1109, 1103, 1097, 1093, 1091, 1087, 1069, 33, 1063, 1061, 1051, 1049, 28, 1039, 1033, 1031, 1021, 1019, 1013, 1009, 997, 991, 983, 977, 971, 967, 953, 947, 941, 937, 169, 929, 919, 911, 907, 887, 883, 881, 877, 863, 859, 24, 857, 853, 839, 829, 827, 823, 821, 811, 809, 797, 787, 773, 769, 761, 757, 751, 743, 35, 739, 733, 727, 719, 709, 701, 18, 691, 683, 677, 673, 661, 659, 653, 647, 643, 641, 631, 619, 617]
def indexHistory2 := indexTerms2 ++ indexHistory1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint2 : ComputedShortHistoryIndex 14 12110 indexTerms2 indexState1 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState2 : HistoryIndex := indexCheckpoint2.val
theorem indexEq2 : shortHistoryIndex 14 12110 indexHistory2 = indexState2 :=
  indexCheckpoint2.index_eq indexEq1

def indexTerms3 : List ℕ := [2371, 2357, 51, 2351, 2347, 2341, 2339, 2333, 2311, 2309, 2297, 2293, 2287, 2281, 2273, 2269, 2267, 2251, 2243, 2239, 38, 2237, 2221, 2213, 2207, 2203, 2179, 2161, 2153, 2143, 2141, 2137, 2131, 2129, 2113, 2111, 2099, 2089, 55, 2087, 2083, 2081, 2069, 2063, 2053, 2039, 2029, 2027, 2017, 2011, 2003, 1999, 1997, 1993, 39, 1987, 1979, 1973, 1951, 34, 1949, 1933, 1931, 1913, 1907, 1901, 1889, 1879, 1877, 1873, 1871, 1867, 1861, 1847, 1831, 1823, 1811, 1801, 1789, 1787, 1783, 1777, 1759, 1753, 1747, 1741, 1733, 1723, 1721, 1709, 1699, 1697, 1693, 1669, 30, 1667, 1663, 1657, 1637, 1627, 1621, 1619, 1613, 1609, 1607, 77, 1601, 1597, 1583, 1579, 1571, 1567, 1559, 1553, 1549, 1543, 1531, 1523, 1511, 1499, 1493, 1489, 1487, 1483, 1481, 57, 1471, 1459]
def indexHistory3 := indexTerms3 ++ indexHistory2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint3 : ComputedShortHistoryIndex 14 12110 indexTerms3 indexState2 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState3 : HistoryIndex := indexCheckpoint3.val
theorem indexEq3 : shortHistoryIndex 14 12110 indexHistory3 = indexState3 :=
  indexCheckpoint3.index_eq indexEq2

def indexTerms4 : List ℕ := [3359, 3347, 3343, 3331, 3329, 3323, 3319, 3313, 3307, 3301, 3299, 3271, 3259, 3257, 3253, 3251, 3229, 3221, 3217, 3209, 3203, 3191, 3187, 3181, 65, 3169, 3167, 42, 3163, 3137, 3121, 3119, 3109, 3089, 3083, 3079, 3067, 3061, 3049, 3041, 3037, 3023, 3019, 3011, 121, 3001, 2999, 2971, 2969, 2963, 2957, 2953, 2939, 2927, 2917, 2909, 2903, 2897, 2887, 2879, 2861, 2857, 2851, 2843, 2837, 2833, 2819, 2803, 2801, 2797, 36, 2791, 2789, 2777, 2767, 2753, 2749, 2741, 2731, 2729, 2719, 2713, 2711, 2707, 2699, 2693, 2689, 2687, 2683, 2677, 91, 2671, 2663, 2659, 2657, 2647, 2633, 2621, 2617, 2609, 2593, 2591, 2579, 2557, 2551, 2549, 2543, 40, 2539, 2531, 2521, 2503, 2477, 2473, 2467, 2459, 2447, 2441, 2437, 2423, 2417, 2411, 2399, 2393, 2389, 2383, 2381, 2377]
def indexHistory4 := indexTerms4 ++ indexHistory3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint4 : ComputedShortHistoryIndex 14 12110 indexTerms4 indexState3 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState4 : HistoryIndex := indexCheckpoint4.val
theorem indexEq4 : shortHistoryIndex 14 12110 indexHistory4 = indexState4 :=
  indexCheckpoint4.index_eq indexEq3

def indexTerms5 : List ℕ := [4349, 4339, 4337, 4327, 4297, 4289, 4283, 4273, 4271, 95, 46, 4261, 4259, 4253, 4243, 4241, 4231, 4229, 4219, 4217, 4211, 4201, 4177, 4159, 4157, 4153, 4139, 4133, 4129, 4127, 4111, 4099, 4093, 4091, 4079, 119, 4073, 4057, 4051, 4049, 4027, 4021, 4019, 4013, 4007, 4003, 4001, 3989, 3967, 3947, 3943, 3931, 3929, 3923, 3919, 3917, 3911, 48, 3907, 3889, 3881, 3877, 3863, 3853, 3851, 3847, 3833, 3823, 3821, 3803, 3797, 3793, 3779, 3769, 3767, 3761, 3739, 3733, 3727, 3719, 3709, 3701, 3697, 3691, 3677, 3673, 3671, 3659, 3643, 3637, 3631, 3623, 3617, 3613, 3607, 3593, 3583, 3581, 3571, 529, 3559, 3557, 3547, 3541, 3539, 3533, 45, 3529, 3527, 3517, 44, 3511, 3499, 3491, 3469, 3467, 3463, 3461, 3457, 3449, 3433, 3413, 3407, 3391, 3389, 3373, 3371, 3361]
def indexHistory5 := indexTerms5 ++ indexHistory4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint5 : ComputedShortHistoryIndex 14 12110 indexTerms5 indexState4 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState5 : HistoryIndex := indexCheckpoint5.val
theorem indexEq5 : shortHistoryIndex 14 12110 indexHistory5 = indexState5 :=
  indexCheckpoint5.index_eq indexEq4

def indexTerms6 : List ℕ := [5431, 5419, 5417, 5413, 5407, 5399, 5393, 5387, 5381, 5351, 5347, 5333, 5323, 5309, 5303, 5297, 5281, 5279, 5273, 5261, 5237, 5233, 5231, 5227, 5209, 5197, 5189, 5179, 5171, 5167, 5153, 5147, 5119, 52, 5113, 5107, 5101, 5099, 5087, 63, 5081, 5077, 5059, 5051, 5039, 5023, 5021, 5011, 5009, 5003, 4999, 4993, 4987, 4973, 4969, 4967, 4957, 4951, 4943, 4937, 4933, 4931, 4919, 4909, 4903, 4889, 4877, 4871, 4861, 4831, 4817, 4813, 4801, 4799, 4793, 4789, 4787, 4783, 4759, 4751, 4733, 4729, 4723, 4721, 4703, 4691, 50, 4679, 4673, 4663, 4657, 4651, 4649, 4643, 143, 4639, 4637, 4621, 4603, 4597, 4591, 4583, 4567, 81, 4561, 4549, 4547, 4523, 4519, 4517, 4513, 4507, 4493, 4483, 4481, 4463, 4457, 4451, 4447, 4441, 4423, 4421, 4409, 4397, 4391, 4373, 4363, 4357]
def indexHistory6 := indexTerms6 ++ indexHistory5
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint6 : ComputedShortHistoryIndex 14 12110 indexTerms6 indexState5 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState6 : HistoryIndex := indexCheckpoint6.val
theorem indexEq6 : shortHistoryIndex 14 12110 indexHistory6 = indexState6 :=
  indexCheckpoint6.index_eq indexEq5

def indexTerms7 : List ℕ := [6469, 6451, 6449, 6427, 6421, 6397, 6389, 6379, 6373, 6367, 6361, 6359, 6353, 6343, 6337, 6329, 6323, 6317, 6311, 6301, 6299, 6287, 6277, 6271, 6269, 6263, 6257, 6247, 69, 6229, 6221, 6217, 6211, 6203, 187, 6199, 6197, 6173, 6163, 6151, 6143, 6133, 841, 6131, 6121, 6113, 6101, 6091, 6089, 56, 6079, 6073, 6067, 6053, 6047, 6043, 6037, 6029, 6011, 6007, 5987, 5981, 5953, 5939, 5927, 5923, 5903, 5897, 5881, 5879, 5869, 5867, 5861, 5857, 5851, 5849, 5843, 5839, 5827, 5821, 5813, 5807, 5801, 5791, 5783, 5779, 5749, 5743, 5741, 5737, 5717, 5711, 5701, 5693, 5689, 5683, 5669, 5659, 115, 5657, 5653, 5651, 5647, 5641, 5639, 5623, 54, 5591, 5581, 5573, 5569, 5563, 5557, 5531, 5527, 5521, 5519, 5507, 5503, 5501, 5483, 5479, 5477, 5471, 5449, 5443, 5441, 5437]
def indexHistory7 := indexTerms7 ++ indexHistory6
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint7 : ComputedShortHistoryIndex 14 12110 indexTerms7 indexState6 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState7 : HistoryIndex := indexCheckpoint7.val
theorem indexEq7 : shortHistoryIndex 14 12110 indexHistory7 = indexState7 :=
  indexCheckpoint7.index_eq indexEq6

def indexTerms8 : List ℕ := [7577, 7573, 7561, 7559, 7549, 7547, 7541, 7537, 7529, 7523, 7517, 7507, 7499, 7489, 7487, 7481, 7477, 7459, 7457, 7451, 7433, 7417, 7411, 7393, 7369, 7351, 7349, 7333, 7331, 7321, 7309, 7307, 7297, 7283, 7253, 7247, 7243, 7237, 7229, 7219, 7213, 7211, 7207, 133, 7193, 7187, 7177, 7159, 7151, 64, 7129, 7127, 7121, 7109, 7103, 7079, 7069, 7057, 7043, 7039, 7027, 7019, 7013, 7001, 6997, 6991, 6983, 6977, 87, 6971, 6967, 6961, 6959, 6949, 6947, 6917, 6911, 6907, 6899, 6883, 6871, 6869, 6863, 6857, 6841, 6833, 6829, 6827, 6823, 6803, 6793, 6791, 6781, 6779, 6763, 6761, 6737, 6733, 6719, 6709, 125, 6703, 6701, 6691, 6689, 6679, 6673, 6661, 6659, 6653, 6637, 6619, 6607, 6599, 62, 6581, 6577, 6571, 6569, 6563, 6553, 6551, 6547, 6529, 6521, 6491, 6481, 6473]
def indexHistory8 := indexTerms8 ++ indexHistory7
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint8 : ComputedShortHistoryIndex 14 12110 indexTerms8 indexState7 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState8 : HistoryIndex := indexCheckpoint8.val
theorem indexEq8 : shortHistoryIndex 14 12110 indexHistory8 = indexState8 :=
  indexCheckpoint8.index_eq indexEq7

def indexTerms9 : List ℕ := [8707, 8699, 8693, 8689, 8681, 8677, 8669, 8663, 8647, 8641, 8629, 8627, 8623, 8609, 8599, 8597, 8581, 8573, 8563, 8543, 8539, 8537, 8527, 8521, 8513, 8501, 8467, 8461, 8447, 8443, 253, 8431, 8429, 8423, 8419, 8389, 8387, 8377, 8369, 8363, 8353, 8329, 8317, 8311, 8297, 8293, 8291, 8287, 8273, 8269, 8263, 8243, 8237, 8233, 8231, 8221, 8219, 60, 8209, 8191, 8179, 8171, 8167, 8161, 8147, 8123, 8117, 8111, 221, 8101, 8093, 8089, 8087, 8081, 8069, 8059, 8053, 8039, 8017, 8011, 8009, 7993, 7963, 7951, 7949, 7937, 7933, 7927, 7919, 7907, 7901, 7883, 7879, 7877, 7873, 7867, 7853, 7841, 7829, 7823, 7817, 7793, 7789, 7759, 7757, 7753, 7741, 7727, 7723, 7717, 7703, 7699, 7691, 7687, 7681, 7673, 7669, 7649, 58, 7643, 75, 7639, 7621, 7607, 7603, 7591, 7589, 7583]
def indexHistory9 := indexTerms9 ++ indexHistory8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint9 : ComputedShortHistoryIndex 14 12110 indexTerms9 indexState8 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState9 : HistoryIndex := indexCheckpoint9.val
theorem indexEq9 : shortHistoryIndex 14 12110 indexHistory9 = indexState9 :=
  indexCheckpoint9.index_eq indexEq8

def indexTerms10 : List ℕ := [9811, 9803, 9791, 9787, 9781, 9769, 9767, 9749, 9743, 9739, 9733, 9721, 9719, 9697, 9689, 9679, 9677, 9661, 9649, 9643, 9631, 9629, 9623, 9619, 9613, 9601, 9587, 9551, 9547, 9539, 9533, 9521, 9511, 9497, 9491, 9479, 9473, 9467, 9463, 9461, 9439, 9437, 9433, 9431, 9421, 70, 9419, 9413, 9403, 9397, 9391, 9377, 9371, 9349, 9343, 9341, 9337, 9323, 9319, 9311, 9293, 9283, 9281, 9277, 9257, 9241, 9239, 9227, 9221, 9209, 9203, 9199, 9187, 9181, 9173, 9161, 9157, 9151, 9137, 9133, 9127, 9109, 9103, 9091, 9067, 9059, 9049, 9043, 9041, 9029, 9013, 93, 9011, 9007, 9001, 8999, 8971, 8969, 8963, 8951, 8941, 8933, 8929, 8923, 8893, 8887, 8867, 8863, 8861, 8849, 8839, 8837, 8831, 8821, 8819, 8807, 68, 8803, 8783, 8779, 8761, 8753, 8747, 8741, 8737, 8731, 8719, 8713]
def indexHistory10 := indexTerms10 ++ indexHistory9
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint10 : ComputedShortHistoryIndex 14 12110 indexTerms10 indexState9 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState10 : HistoryIndex := indexCheckpoint10.val
theorem indexEq10 : shortHistoryIndex 14 12110 indexHistory10 = indexState10 :=
  indexCheckpoint10.index_eq indexEq9

def indexTerms11 : List ℕ := [10973, 10957, 10949, 10939, 10937, 10909, 10903, 10891, 10889, 10883, 10867, 161, 10861, 10859, 10853, 10847, 10837, 10831, 10799, 10789, 10781, 10771, 10753, 10739, 10733, 10729, 10723, 145, 10711, 10709, 10691, 66, 10687, 10667, 10663, 10657, 10651, 10639, 10631, 10627, 10613, 10607, 10601, 10597, 10589, 10567, 10559, 10531, 10529, 10513, 10501, 10499, 10487, 10477, 10463, 10459, 10457, 10453, 10433, 10429, 10427, 10399, 10391, 10369, 10357, 10343, 10337, 10333, 10331, 10321, 10313, 10303, 10301, 10289, 10273, 10271, 247, 10267, 10259, 10253, 10247, 10243, 10223, 10211, 10193, 10181, 10177, 10169, 10163, 10159, 10151, 10141, 10139, 10133, 10111, 10103, 10099, 10093, 74, 10091, 10079, 10069, 10067, 10061, 10039, 10037, 10009, 10007, 9973, 9967, 9949, 9941, 9931, 9929, 9923, 9907, 9901, 9887, 9883, 99, 9871, 9859, 9857, 9851, 9839, 9833, 9829, 9817]
def indexHistory11 := indexTerms11 ++ indexHistory10
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint11 : ComputedShortHistoryIndex 14 12110 indexTerms11 indexState10 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState11 : HistoryIndex := indexCheckpoint11.val
theorem indexEq11 : shortHistoryIndex 14 12110 indexHistory11 = indexState11 :=
  indexCheckpoint11.index_eq indexEq10

def indexTerms12 : List ℕ := [12163, 12161, 12157, 12149, 12143, 12119, 12113, 12109, 12107, 76, 12101, 12097, 12073, 12071, 12049, 12043, 12041, 12037, 12011, 12007, 11987, 11981, 11971, 11969, 11959, 11953, 11941, 11939, 11933, 11927, 11923, 11909, 11903, 11897, 11887, 11867, 11863, 11839, 11833, 11831, 11827, 11821, 11813, 11807, 11801, 11789, 11783, 11779, 11777, 11743, 11731, 11719, 11717, 11701, 11699, 11689, 11681, 11677, 11657, 11633, 11621, 11617, 11597, 11593, 11587, 11579, 11551, 11549, 11527, 11519, 11503, 11497, 11491, 11489, 11483, 11471, 11467, 11447, 11443, 11437, 11423, 11411, 289, 11399, 11393, 11383, 72, 11369, 11353, 11351, 11329, 11321, 11317, 11311, 11299, 11287, 11279, 11273, 11261, 11257, 11251, 11243, 11239, 11213, 11197, 11177, 11173, 11171, 11161, 11159, 11149, 11131, 11119, 11117, 11113, 11093, 11087, 11083, 11071, 11069, 11059, 11057, 11047, 11027, 11003, 10993, 10987, 10979]
def indexHistory12 := indexTerms12 ++ indexHistory11
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint12 : ComputedShortHistoryIndex 14 12110 indexTerms12 indexState11 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState12 : HistoryIndex := indexCheckpoint12.val
theorem indexEq12 : shortHistoryIndex 14 12110 indexHistory12 = indexState12 :=
  indexCheckpoint12.index_eq indexEq11

def indexTerms13 : List ℕ := [13313, 13309, 13297, 13291, 13267, 13259, 13249, 13241, 13229, 13219, 13217, 13187, 13183, 13177, 13171, 13163, 13159, 13151, 13147, 13127, 13121, 13109, 13103, 13099, 13093, 13063, 13049, 13043, 13037, 13033, 13009, 13007, 13003, 13001, 12983, 12979, 12973, 12967, 12959, 12953, 12941, 12923, 12919, 12917, 12911, 12907, 12899, 12893, 12889, 12853, 12841, 12829, 12823, 12821, 82, 12809, 12799, 12791, 12781, 12763, 12757, 12743, 12739, 203, 12721, 12713, 12703, 12697, 12689, 12671, 12659, 12653, 12647, 12641, 12637, 12619, 12613, 12611, 12601, 12589, 12583, 12577, 12569, 12553, 12547, 12541, 12539, 12527, 12517, 12511, 12503, 12497, 12491, 12487, 12479, 12473, 12457, 12451, 12437, 12433, 12421, 12413, 111, 12409, 12401, 12391, 12379, 12377, 12373, 12347, 12343, 12329, 12323, 12301, 12289, 12281, 12277, 12269, 12263, 12253, 12251, 12241, 12239, 12227, 12211, 12203, 12197, 155]
def indexHistory13 := indexTerms13 ++ indexHistory12
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint13 : ComputedShortHistoryIndex 14 12110 indexTerms13 indexState12 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState13 : HistoryIndex := indexCheckpoint13.val
theorem indexEq13 : shortHistoryIndex 14 12110 indexHistory13 = indexState13 :=
  indexCheckpoint13.index_eq indexEq12

def indexTerms14 : List ℕ := [14551, 14549, 14543, 14537, 14533, 14519, 14503, 14489, 14479, 14461, 14449, 14447, 14437, 14431, 14423, 14419, 14411, 14407, 14401, 14389, 14387, 14369, 78, 14347, 14341, 14327, 14323, 14321, 14303, 14293, 14281, 14251, 14249, 14243, 14221, 14207, 14197, 14177, 14173, 14159, 14153, 14149, 14143, 14107, 14087, 14083, 14081, 14071, 14057, 14051, 14033, 14029, 14011, 14009, 13999, 209, 13997, 13967, 13963, 13933, 13931, 13921, 13913, 13907, 13903, 13901, 13883, 13879, 13877, 13873, 13859, 13841, 13831, 13829, 13807, 13799, 13789, 13781, 13763, 13759, 13757, 13751, 13729, 13723, 13721, 13711, 13709, 13697, 13693, 13691, 13687, 13681, 13679, 13669, 13649, 13633, 13627, 13619, 13613, 13597, 13591, 80, 13577, 13567, 13553, 13537, 13523, 13513, 13499, 13487, 13477, 13469, 117, 13463, 13457, 13451, 13441, 13421, 13417, 13411, 13399, 13397, 13381, 13367, 13339, 13337, 13331, 13327]
def indexHistory14 := indexTerms14 ++ indexHistory13
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint14 : ComputedShortHistoryIndex 14 12110 indexTerms14 indexState13 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState14 : HistoryIndex := indexCheckpoint14.val
theorem indexEq14 : shortHistoryIndex 14 12110 indexHistory14 = indexState14 :=
  indexCheckpoint14.index_eq indexEq13

def indexTerms15 : List ℕ := [15667, 15661, 15649, 15647, 15643, 15641, 15629, 15619, 15607, 15601, 15583, 15581, 15569, 15559, 15551, 15541, 15527, 15511, 15497, 15493, 15473, 15467, 15461, 15451, 15443, 15439, 123, 15427, 15413, 15401, 15391, 15383, 15377, 15373, 15361, 15359, 15349, 15331, 15329, 15319, 15313, 15307, 15299, 185, 15289, 15287, 15277, 15271, 15269, 15263, 15259, 15241, 15233, 15227, 15217, 15199, 15193, 15187, 15173, 15161, 15149, 15139, 15137, 86, 15131, 15121, 15107, 15101, 15091, 15083, 15077, 15073, 15061, 15053, 391, 15031, 15017, 15013, 14983, 14969, 14957, 14951, 14947, 14939, 14929, 14923, 14897, 14891, 14887, 14879, 14869, 14867, 14851, 14843, 14831, 14827, 14821, 14813, 14797, 14783, 14779, 217, 14771, 14767, 14759, 14753, 14747, 14741, 14737, 14731, 14723, 14717, 14713, 14699, 14683, 14669, 14657, 14653, 14639, 14633, 14629, 14627, 14621, 14593, 14591, 14563, 14561, 14557]
def indexHistory15 := indexTerms15 ++ indexHistory14
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint15 : ComputedShortHistoryIndex 14 12110 indexTerms15 indexState14 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState15 : HistoryIndex := indexCheckpoint15.val
theorem indexEq15 : shortHistoryIndex 14 12110 indexHistory15 = indexState15 :=
  indexCheckpoint15.index_eq indexEq14

def indexTerms16 : List ℕ := [16931, 16927, 16921, 16903, 16901, 16889, 16883, 16879, 16871, 92, 16843, 16831, 16829, 16823, 16811, 16787, 16763, 16759, 16747, 16741, 16729, 16703, 16699, 16693, 16691, 16673, 16661, 16657, 16651, 16649, 16633, 16631, 16619, 16607, 16603, 16573, 16567, 16561, 16553, 16547, 16529, 16519, 16493, 16487, 16481, 16477, 16453, 16451, 105, 16447, 16433, 16427, 16421, 16417, 16411, 16381, 16369, 16363, 16361, 16349, 16339, 16333, 16319, 16301, 16273, 16267, 16253, 16249, 16231, 16229, 16223, 16217, 16193, 16189, 16187, 16183, 16141, 16139, 16127, 16111, 16103, 16097, 16091, 16087, 16073, 16069, 16067, 16063, 16061, 16057, 16033, 16007, 16001, 15991, 15973, 15971, 15959, 15937, 15923, 15919, 15913, 15907, 88, 15901, 15889, 15887, 15881, 15877, 15859, 15823, 15817, 15809, 15803, 15797, 15791, 15787, 15773, 15767, 15761, 15749, 15739, 15737, 15733, 15731, 15727, 15683, 15679, 15671]
def indexHistory16 := indexTerms16 ++ indexHistory15
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint16 : ComputedShortHistoryIndex 14 12110 indexTerms16 indexState15 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState16 : HistoryIndex := indexCheckpoint16.val
theorem indexEq16 : shortHistoryIndex 14 12110 indexHistory16 = indexState16 :=
  indexCheckpoint16.index_eq indexEq15

def indexTerms17 : List ℕ := [18131, 18127, 18121, 18119, 18097, 18089, 18077, 18061, 18059, 18049, 18047, 18043, 18041, 18013, 17989, 17987, 17981, 17977, 17971, 17959, 17957, 17939, 17929, 17923, 17921, 17911, 17909, 17903, 377, 17891, 17881, 17863, 17851, 17839, 17837, 17827, 17807, 17791, 17789, 17783, 17761, 17749, 17747, 17737, 17729, 17713, 17707, 17683, 17681, 17669, 17659, 17657, 84, 17627, 17623, 17609, 17599, 17597, 17581, 17579, 17573, 17569, 17551, 17539, 17519, 17509, 17497, 17491, 17489, 17483, 17477, 17471, 17467, 17449, 17443, 17431, 17419, 361, 17417, 17401, 17393, 17389, 17387, 17383, 17377, 17359, 17351, 17341, 17333, 17327, 17321, 17317, 17299, 17293, 17291, 17257, 17239, 17231, 17209, 17207, 17203, 17191, 17189, 17183, 17167, 17159, 17137, 17123, 17117, 17107, 17099, 17093, 17077, 17053, 17047, 17041, 17033, 17029, 17027, 17021, 17011, 16993, 16987, 16981, 16979, 16963, 16943, 16937]
def indexHistory17 := indexTerms17 ++ indexHistory16
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint17 : ComputedShortHistoryIndex 14 12110 indexTerms17 indexState16 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState17 : HistoryIndex := indexCheckpoint17.val
theorem indexEq17 : shortHistoryIndex 14 12110 indexHistory17 = indexState17 :=
  indexCheckpoint17.index_eq indexEq16

def indexTerms18 : List ℕ := [19429, 19427, 19423, 19421, 19417, 19403, 19391, 19387, 19381, 19379, 19373, 19333, 19319, 19309, 19301, 19289, 341, 19273, 19267, 19259, 19249, 19237, 19231, 19219, 19213, 19211, 19207, 19183, 19181, 19163, 19157, 19141, 19139, 19121, 19087, 19081, 19079, 19073, 19069, 19051, 19037, 19031, 19013, 19009, 19001, 18979, 18973, 18959, 18947, 18919, 129, 18917, 18913, 18911, 18899, 18869, 18859, 18839, 18803, 18797, 18793, 18787, 18773, 18757, 18749, 18743, 18731, 18719, 18713, 18701, 18691, 18679, 18671, 18661, 18637, 18617, 18593, 18587, 18583, 18553, 18541, 18539, 18523, 18521, 18517, 94, 18503, 18493, 18481, 18461, 18457, 18451, 18443, 18439, 18433, 18427, 18413, 18401, 205, 18397, 18379, 18371, 18367, 18353, 18341, 18329, 18313, 18311, 18307, 18301, 18289, 18287, 18269, 18257, 18253, 18251, 18233, 18229, 18223, 18217, 18211, 18199, 18191, 18181, 18169, 18149, 18143, 18133]
def indexHistory18 := indexTerms18 ++ indexHistory17
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint18 : ComputedShortHistoryIndex 14 12110 indexTerms18 indexState17 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState18 : HistoryIndex := indexCheckpoint18.val
theorem indexEq18 : shortHistoryIndex 14 12110 indexHistory18 = indexState18 :=
  indexCheckpoint18.index_eq indexEq17

def indexTerms19 : List ℕ := [20639, 20627, 20611, 20599, 20593, 20563, 20551, 20549, 323, 104, 20543, 20533, 20521, 20509, 20507, 20483, 20479, 20477, 20443, 20441, 20431, 20411, 20407, 20399, 20393, 20389, 20369, 20359, 20357, 20353, 20347, 20341, 20333, 20327, 20323, 20297, 20287, 20269, 20261, 20249, 20233, 20231, 135, 20219, 20201, 20183, 20177, 20173, 20161, 20149, 20147, 20143, 20129, 20123, 20117, 20113, 20107, 20101, 20089, 20071, 20063, 20051, 20047, 20029, 20023, 20021, 20011, 19997, 19993, 19991, 19979, 19973, 19963, 19961, 19949, 19937, 19927, 19919, 19913, 19891, 19889, 19867, 19861, 19853, 19843, 19841, 19819, 19813, 19801, 19793, 19777, 19763, 19759, 19753, 19751, 19739, 19727, 19717, 19709, 19699, 19697, 19687, 19681, 19661, 19609, 19603, 19597, 19583, 19577, 19571, 19559, 19553, 19543, 19541, 98, 19531, 19507, 19501, 19489, 19483, 19477, 19471, 19469, 19463, 19457, 19447, 19441, 19433]
def indexHistory19 := indexTerms19 ++ indexHistory18
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint19 : ComputedShortHistoryIndex 14 12110 indexTerms19 indexState18 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState19 : HistoryIndex := indexCheckpoint19.val
theorem indexEq19 : shortHistoryIndex 14 12110 indexHistory19 = indexState19 :=
  indexCheckpoint19.index_eq indexEq18

def indexTerms20 : List ℕ := [21863, 21859, 21851, 21841, 21839, 21821, 21817, 21803, 21799, 21787, 21773, 21767, 21757, 21751, 21739, 21737, 21727, 21713, 21701, 21683, 21673, 21661, 21649, 21647, 21617, 21613, 21611, 21601, 21599, 21589, 21587, 21577, 21569, 21563, 21559, 21557, 21529, 21523, 21521, 21517, 21503, 21499, 21493, 21491, 21487, 21481, 90, 21467, 21433, 21419, 21407, 21401, 21397, 21391, 21383, 21379, 21377, 21347, 21341, 21323, 21319, 21317, 21313, 21283, 21277, 21269, 21247, 21227, 21221, 21211, 21193, 21191, 21187, 21179, 21169, 21163, 21157, 21149, 21143, 21139, 21121, 21107, 21101, 21089, 21067, 21061, 21059, 21031, 21023, 21019, 21017, 21013, 21011, 21001, 20983, 20981, 20963, 20959, 20947, 20939, 20929, 20921, 20903, 20899, 20897, 20887, 20879, 20873, 20857, 20849, 20809, 20807, 20789, 20773, 20771, 20759, 20753, 20749, 20747, 20743, 20731, 20719, 20717, 20707, 20693, 20681, 20663, 20641]
def indexHistory20 := indexTerms20 ++ indexHistory19
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint20 : ComputedShortHistoryIndex 14 12110 indexTerms20 indexState19 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState20 : HistoryIndex := indexCheckpoint20.val
theorem indexEq20 : shortHistoryIndex 14 12110 indexHistory20 = indexState20 :=
  indexCheckpoint20.index_eq indexEq19

def indexTerms21 : List ℕ := [23081, 23071, 23063, 23059, 23057, 23053, 23041, 23039, 23029, 23027, 23021, 23017, 23011, 23003, 22993, 22973, 22963, 22961, 22943, 22937, 22921, 22907, 22901, 22877, 22871, 22861, 22859, 22853, 22817, 22811, 22807, 22787, 22783, 22777, 22769, 22751, 22741, 22739, 22727, 22721, 22717, 22709, 22699, 22697, 22691, 22679, 22669, 22651, 22643, 22639, 22637, 22621, 22619, 22613, 22573, 22571, 22567, 22549, 22543, 22541, 22531, 22511, 22501, 22483, 22481, 22469, 22453, 22447, 22441, 22433, 22409, 22397, 22391, 22381, 22369, 22367, 22349, 96, 22343, 22307, 319, 22303, 22291, 22283, 22279, 22277, 22273, 22271, 22259, 22247, 22229, 22193, 22189, 22171, 22159, 22157, 22153, 22147, 22133, 22129, 22123, 22111, 22109, 22093, 22091, 22079, 22073, 22067, 22063, 22051, 259, 22039, 22037, 22031, 22027, 22013, 22003, 21997, 21991, 21977, 21961, 21943, 21937, 21929, 21911, 21893, 21881, 21871]
def indexHistory21 := indexTerms21 ++ indexHistory20
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint21 : ComputedShortHistoryIndex 14 12110 indexTerms21 indexState20 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState21 : HistoryIndex := indexCheckpoint21.val
theorem indexEq21 : shortHistoryIndex 14 12110 indexHistory21 = indexState21 :=
  indexCheckpoint21.index_eq indexEq20

def indexTerms22 : List ℕ := [24337, 24329, 24317, 24281, 24251, 24247, 24239, 24229, 24223, 24203, 24197, 24181, 24179, 24169, 24151, 24137, 24133, 24121, 24113, 24109, 24107, 24103, 24097, 24091, 24083, 24077, 24071, 24061, 24049, 24043, 24029, 24023, 24019, 24007, 24001, 23993, 23981, 23977, 23971, 23957, 23929, 23917, 23911, 23909, 23899, 23893, 23887, 23879, 23873, 23869, 23857, 23833, 23831, 23827, 23819, 23813, 23801, 23789, 23773, 23767, 23761, 23753, 23747, 141, 23743, 23741, 23719, 23689, 23687, 23677, 23671, 23669, 23663, 23633, 23629, 23627, 23623, 23609, 23603, 23599, 23593, 23581, 23567, 23563, 23561, 23557, 23549, 23539, 23537, 23531, 23509, 23497, 23473, 299, 23459, 23447, 23431, 23417, 23399, 23371, 23369, 23357, 23339, 23333, 100, 23327, 23321, 23311, 23297, 23293, 23291, 23279, 23269, 23251, 23227, 23209, 23203, 23201, 23197, 23189, 23173, 23167, 23159, 23143, 23131, 23117, 23099, 23087]
def indexHistory22 := indexTerms22 ++ indexHistory21
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint22 : ComputedShortHistoryIndex 14 12110 indexTerms22 indexState21 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState22 : HistoryIndex := indexCheckpoint22.val
theorem indexEq22 : shortHistoryIndex 14 12110 indexHistory22 = indexState22 :=
  indexCheckpoint22.index_eq indexEq21

def indexTerms23 : List ℕ := [25657, 25643, 25639, 25633, 25621, 25609, 25603, 25601, 116, 25589, 25583, 25579, 25577, 25561, 25541, 25537, 215, 25523, 25471, 25469, 25463, 25457, 25453, 25447, 25439, 25423, 25411, 25409, 25391, 25373, 25367, 25357, 25349, 25343, 25339, 25321, 25309, 153, 25307, 25303, 25301, 25261, 25253, 25247, 25243, 25237, 25229, 25219, 25189, 25183, 25171, 25169, 25163, 25153, 25147, 25127, 25121, 25117, 25111, 25097, 25087, 25073, 25057, 25037, 25033, 25031, 25013, 24989, 24979, 24977, 24971, 24967, 24953, 24943, 24923, 24919, 24917, 24907, 287, 24889, 24877, 24859, 24851, 24847, 24841, 24821, 24809, 24799, 24793, 24781, 24767, 24763, 24749, 24733, 24709, 24697, 24691, 24683, 24677, 24671, 24659, 24631, 24623, 24611, 24593, 24571, 24551, 24547, 24533, 24527, 24517, 24509, 24499, 24481, 24473, 24469, 24443, 24439, 24421, 24419, 24413, 24407, 24391, 24379, 24373, 106, 24371, 24359]
def indexHistory23 := indexTerms23 ++ indexHistory22
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint23 : ComputedShortHistoryIndex 14 12110 indexTerms23 indexState22 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState23 : HistoryIndex := indexCheckpoint23.val
theorem indexEq23 : shortHistoryIndex 14 12110 indexHistory23 = indexState23 :=
  indexCheckpoint23.index_eq indexEq22

def indexTerms24 : List ℕ := [26893, 26891, 26881, 26879, 26863, 26861, 26849, 26839, 26833, 26821, 26813, 26801, 26783, 26777, 26759, 26737, 26731, 26729, 26723, 26717, 26713, 26711, 26701, 26699, 26693, 26687, 26683, 26681, 26669, 26647, 26641, 26633, 26627, 102, 26597, 26591, 26573, 26561, 26557, 26539, 26513, 26501, 26497, 26489, 26479, 26459, 26449, 26437, 26431, 26423, 26417, 26407, 26399, 26393, 26387, 26371, 407, 26357, 589, 26347, 26339, 26321, 26317, 26309, 26297, 26293, 26267, 26263, 26261, 26251, 26249, 26237, 26227, 26209, 26203, 26189, 26183, 26177, 26171, 26161, 26153, 26141, 26119, 26113, 26111, 26107, 26099, 26083, 26053, 26041, 26029, 26021, 26017, 26003, 25999, 25997, 25981, 25969, 25951, 25943, 25939, 25933, 25931, 25919, 25913, 25903, 25889, 25873, 25867, 25849, 25847, 25841, 25819, 25801, 25799, 25793, 25771, 25763, 25759, 25747, 25741, 25733, 25717, 25703, 25693, 25679, 25673, 25667]
def indexHistory24 := indexTerms24 ++ indexHistory23
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint24 : ComputedShortHistoryIndex 14 12110 indexTerms24 indexState23 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState24 : HistoryIndex := indexCheckpoint24.val
theorem indexEq24 : shortHistoryIndex 14 12110 indexHistory24 = indexState24 :=
  indexCheckpoint24.index_eq indexEq23

def indexTerms25 : List ℕ := [28229, 28219, 28211, 28201, 28183, 28181, 28163, 28151, 28123, 28111, 28109, 28099, 28097, 28087, 28081, 28069, 28057, 28051, 28031, 28027, 28019, 28001, 27997, 27983, 27967, 27961, 27953, 27947, 27943, 27941, 27919, 27917, 27901, 27893, 27883, 27851, 27847, 27827, 27823, 27817, 27809, 27803, 27799, 27793, 27791, 27779, 27773, 27767, 27763, 27751, 27749, 27743, 108, 27739, 27737, 27733, 27701, 27697, 27691, 27689, 27673, 27653, 27647, 27631, 27617, 27611, 27583, 27581, 27551, 27541, 27539, 27529, 27527, 27509, 27487, 27481, 27479, 27457, 27449, 27437, 27431, 27427, 27409, 27407, 27397, 27367, 27361, 27337, 27329, 27299, 27283, 27281, 27277, 27271, 27259, 27253, 175, 27241, 27239, 27211, 27197, 27191, 27179, 27143, 27127, 27109, 27107, 27103, 27091, 27077, 27073, 27067, 27061, 27059, 27043, 27031, 27017, 27011, 26993, 26987, 26981, 26959, 26953, 26951, 26947, 26927, 26921, 26903]
def indexHistory25 := indexTerms25 ++ indexHistory24
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint25 : ComputedShortHistoryIndex 14 12110 indexTerms25 indexState24 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState25 : HistoryIndex := indexCheckpoint25.val
theorem indexEq25 : shortHistoryIndex 14 12110 indexHistory25 = indexState25 :=
  indexCheckpoint25.index_eq indexEq24

def indexTerms26 : List ℕ := [29483, 29473, 29453, 29443, 29437, 29429, 29423, 29411, 29401, 29399, 29389, 29387, 29383, 29363, 29347, 29339, 29333, 29327, 29311, 29303, 29297, 29287, 29269, 29251, 29243, 29231, 29221, 29209, 29207, 29201, 29191, 29179, 147, 29173, 29167, 29153, 29147, 29137, 29131, 29129, 29123, 29101, 29077, 29063, 29059, 29033, 29027, 29023, 29021, 29017, 29009, 28979, 28961, 28949, 28933, 28927, 28921, 28909, 28901, 28879, 28871, 28867, 28859, 28843, 28837, 28817, 28813, 28807, 28793, 110, 28789, 28771, 28759, 28753, 28751, 28729, 28723, 28711, 28703, 28697, 28687, 28669, 28663, 28661, 28657, 28649, 28643, 28631, 28627, 28621, 28619, 28607, 28603, 28597, 28591, 28579, 28573, 28571, 28559, 28549, 28547, 28541, 28537, 28517, 28513, 28499, 28493, 28477, 28463, 28447, 28439, 28433, 28429, 28411, 28409, 28403, 28393, 28387, 28351, 28349, 28319, 28309, 28307, 28297, 28289, 28283, 28279, 28277]
def indexHistory26 := indexTerms26 ++ indexHistory25
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint26 : ComputedShortHistoryIndex 14 12110 indexTerms26 indexState25 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState26 : HistoryIndex := indexCheckpoint26.val
theorem indexEq26 : shortHistoryIndex 14 12110 indexHistory26 = indexState26 :=
  indexCheckpoint26.index_eq indexEq25

def indexTerms27 : List ℕ := [159, 30853, 30851, 30841, 437, 30839, 30829, 30817, 30809, 30803, 30781, 30773, 30763, 30757, 30727, 30713, 30707, 30703, 30697, 30689, 30677, 30671, 30661, 30649, 30643, 30637, 30631, 30593, 30577, 30559, 30557, 30553, 30539, 30529, 30517, 30509, 30497, 30493, 30491, 30469, 30467, 30449, 30431, 30427, 30403, 30391, 30389, 30367, 30347, 30341, 30323, 30319, 30313, 30307, 30293, 30271, 30269, 30259, 30253, 30241, 30223, 30211, 30203, 30197, 30187, 30181, 30169, 30161, 30139, 30137, 30133, 30119, 30113, 30109, 30103, 30097, 30091, 30089, 118, 30071, 30059, 30047, 30029, 30013, 30011, 29989, 29983, 29959, 29947, 29927, 29921, 611, 29917, 29881, 29879, 29873, 29867, 29863, 29851, 29837, 29833, 29819, 29803, 29789, 29761, 29759, 29753, 29741, 29723, 29717, 29683, 29671, 29669, 29663, 29641, 29633, 29629, 29611, 29599, 29587, 29581, 29573, 29569, 29567, 29537, 29531, 29527, 29501]
def indexHistory27 := indexTerms27 ++ indexHistory26
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint27 : ComputedShortHistoryIndex 14 12110 indexTerms27 indexState26 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState27 : HistoryIndex := indexCheckpoint27.val
theorem indexEq27 : shortHistoryIndex 14 12110 indexHistory27 = indexState27 :=
  indexCheckpoint27.index_eq indexEq26

def indexTerms28 : List ℕ := [32183, 32173, 32159, 32143, 32141, 32119, 32117, 32099, 32089, 32083, 32077, 32069, 32063, 32059, 32057, 32051, 32029, 32027, 32009, 32003, 31991, 31981, 31973, 31963, 31957, 31907, 31891, 31883, 31873, 31859, 31849, 31847, 31817, 31799, 31793, 31771, 31769, 31751, 31741, 31729, 31727, 31723, 31721, 31699, 31687, 31667, 31663, 31657, 31649, 275, 31643, 493, 31627, 31607, 31601, 31583, 31573, 31567, 31547, 31543, 31541, 31531, 31517, 31513, 31511, 31489, 31481, 31477, 31469, 31397, 31393, 31391, 31387, 31379, 31357, 31337, 31333, 31327, 31321, 31319, 31307, 31277, 31271, 31267, 31259, 31253, 31249, 31247, 31237, 31231, 31223, 31219, 31193, 112, 31189, 31183, 31181, 31177, 31159, 31153, 31151, 31147, 31139, 31123, 31121, 31091, 31081, 31079, 31069, 31063, 31051, 31039, 31033, 31019, 31013, 30983, 30977, 30971, 30949, 30941, 30937, 30931, 30911, 30893, 30881, 30871, 30869, 30859]
def indexHistory28 := indexTerms28 ++ indexHistory27
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint28 : ComputedShortHistoryIndex 14 12110 indexTerms28 indexState27 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState28 : HistoryIndex := indexCheckpoint28.val
theorem indexEq28 : shortHistoryIndex 14 12110 indexHistory28 = indexState28 :=
  indexCheckpoint28.index_eq indexEq27

def indexTerms29 : List ℕ := [33413, 33409, 33403, 33391, 33377, 33359, 33353, 33349, 33347, 33343, 33331, 33329, 33317, 33311, 33301, 33289, 33287, 33247, 33223, 33211, 33203, 33199, 33191, 33181, 33179, 33161, 33151, 33149, 33119, 33113, 33107, 33091, 33083, 33073, 33071, 33053, 33049, 33037, 33029, 33023, 33013, 32999, 32993, 32987, 32983, 32971, 32969, 32957, 32941, 32939, 32933, 32917, 32911, 32909, 32887, 32869, 32843, 32839, 32833, 32831, 32803, 32801, 32797, 32789, 32783, 32779, 32771, 32749, 32719, 32717, 32713, 32707, 32693, 32687, 32653, 32647, 32633, 32621, 32611, 32609, 32603, 32587, 32579, 32573, 32569, 32563, 32561, 32537, 32533, 32531, 32507, 32503, 32497, 32491, 32479, 32467, 32443, 32441, 32429, 32423, 32413, 32411, 32401, 32381, 32377, 32371, 114, 32369, 32363, 32359, 32353, 32341, 32327, 32323, 32321, 32309, 32303, 32299, 32297, 32261, 32257, 32251, 32237, 32233, 32213, 32203, 32191, 32189]
def indexHistory29 := indexTerms29 ++ indexHistory28
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint29 : ComputedShortHistoryIndex 14 12110 indexTerms29 indexState28 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState29 : HistoryIndex := indexCheckpoint29.val
theorem indexEq29 : shortHistoryIndex 14 12110 indexHistory29 = indexState29 :=
  indexCheckpoint29.index_eq indexEq28

def indexTerms30 : List ℕ := [34673, 34667, 34651, 34649, 34631, 34613, 34607, 34603, 34591, 34589, 34583, 34549, 34543, 34537, 34519, 34513, 34511, 34501, 34499, 34487, 34483, 34471, 34469, 34457, 34439, 34429, 34421, 34403, 34381, 34369, 34367, 34361, 34351, 34337, 34327, 34319, 34313, 34303, 34301, 34297, 34283, 34273, 34267, 34261, 34259, 34253, 34231, 301, 34217, 34213, 34211, 34183, 34171, 34159, 34157, 34147, 34141, 34129, 34127, 34123, 34061, 34057, 34039, 34033, 34031, 34019, 33997, 33967, 33961, 33941, 33937, 403, 33931, 33923, 33911, 33893, 33889, 33871, 33863, 33857, 33851, 33829, 33827, 33811, 33809, 33797, 33791, 33773, 33769, 33767, 33757, 33751, 33749, 33739, 33721, 33713, 3721, 33703, 33679, 33647, 33641, 33637, 33629, 33623, 33619, 33617, 33613, 33601, 33599, 33589, 33587, 33581, 33577, 120, 33569, 33563, 33547, 33533, 33529, 33521, 33503, 33493, 33487, 33479, 33469, 33461, 33457, 33427]
def indexHistory30 := indexTerms30 ++ indexHistory29
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint30 : ComputedShortHistoryIndex 14 12110 indexTerms30 indexState29 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState30 : HistoryIndex := indexCheckpoint30.val
theorem indexEq30 : shortHistoryIndex 14 12110 indexHistory30 = indexState30 :=
  indexCheckpoint30.index_eq indexEq29

def indexTerms31 : List ℕ := [36037, 36017, 36013, 36011, 36007, 35999, 35993, 35983, 35977, 35969, 35963, 35951, 35933, 35923, 35911, 35899, 35897, 35879, 35869, 35863, 35851, 35839, 35837, 35831, 35809, 35803, 35801, 35797, 35771, 35759, 35753, 35747, 35731, 35729, 35677, 35671, 35617, 35603, 35597, 35593, 35591, 35573, 35569, 35543, 35537, 35533, 35531, 35527, 35521, 35509, 35507, 35491, 35461, 35449, 35447, 35437, 35423, 35419, 35407, 35401, 35393, 35381, 35363, 35353, 35339, 35327, 35323, 35317, 35311, 35291, 35281, 35279, 35267, 35257, 35251, 165, 35227, 35221, 35201, 35171, 35159, 35153, 35149, 35141, 35129, 35117, 35111, 35107, 35099, 35089, 35083, 35081, 35069, 35059, 35053, 35051, 35027, 35023, 34981, 34963, 34961, 34949, 34939, 34919, 34913, 34897, 34883, 34877, 34871, 34849, 34847, 34843, 128, 34841, 34819, 34807, 34781, 34763, 34759, 34757, 34747, 34739, 34729, 34721, 34703, 34693, 34687, 34679]
def indexHistory31 := indexTerms31 ++ indexHistory30
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint31 : ComputedShortHistoryIndex 14 12110 indexTerms31 indexState30 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState31 : HistoryIndex := indexCheckpoint31.val
theorem indexEq31 : shortHistoryIndex 14 12110 indexHistory31 = indexState31 :=
  indexCheckpoint31.index_eq indexEq30

def indexTerms32 : List ℕ := [37357, 37339, 37337, 37321, 37313, 37309, 37307, 37277, 37273, 37253, 37243, 37223, 37217, 37201, 37199, 37189, 37181, 37171, 37159, 37139, 37123, 37117, 37097, 37087, 37061, 37057, 37049, 37039, 37021, 37019, 37013, 171, 37003, 36997, 36979, 36973, 36947, 36943, 36931, 36929, 36923, 36919, 36913, 36901, 36899, 36887, 36877, 36871, 36857, 36847, 36833, 36821, 36809, 36793, 36791, 36787, 36781, 36779, 36767, 36761, 36749, 36739, 36721, 36713, 36709, 36697, 36691, 36683, 36677, 36671, 36653, 36643, 36637, 36629, 36607, 36599, 36587, 36583, 36571, 36563, 36559, 36551, 36541, 36529, 36527, 36523, 36497, 36493, 36479, 36473, 36469, 36467, 36457, 36451, 36433, 36389, 36383, 36373, 36353, 36343, 36341, 36319, 36313, 36307, 36299, 36293, 36277, 36269, 36263, 36251, 36241, 36229, 36217, 36209, 36191, 36187, 36161, 122, 36151, 36137, 36131, 36109, 36107, 36097, 36083, 36073, 36067, 36061]
def indexHistory32 := indexTerms32 ++ indexHistory31
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint32 : ComputedShortHistoryIndex 14 12110 indexTerms32 indexState31 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState32 : HistoryIndex := indexCheckpoint32.val
theorem indexEq32 : shortHistoryIndex 14 12110 indexHistory32 = indexState32 :=
  indexCheckpoint32.index_eq indexEq31

def indexTerms33 : List ℕ := [38707, 38699, 38693, 38677, 38671, 38669, 38653, 38651, 38639, 38629, 38611, 38609, 38603, 38593, 38569, 38567, 38561, 38557, 38543, 38501, 38461, 38459, 38453, 667, 38449, 38447, 38431, 38393, 38377, 38371, 38351, 38333, 38329, 38327, 38321, 38317, 38303, 38299, 38287, 38281, 38273, 38261, 38239, 38237, 38231, 38219, 38201, 38197, 38189, 38183, 38177, 38167, 38153, 38149, 38119, 38113, 38083, 38069, 38053, 38047, 38039, 629, 38011, 37997, 37993, 265, 37991, 37987, 37967, 37963, 37957, 37951, 37907, 37897, 37889, 37879, 37871, 37861, 37853, 37847, 37831, 37813, 37811, 37799, 37783, 37781, 37747, 37717, 37699, 37693, 37691, 37663, 37657, 37649, 37643, 37633, 37619, 37607, 37591, 37589, 37579, 329, 37573, 37571, 37567, 37561, 37549, 37547, 37537, 37529, 37517, 37511, 37507, 37501, 37493, 37489, 37483, 37463, 37447, 37441, 124, 37423, 37409, 37397, 37379, 37369, 37363, 37361]
def indexHistory33 := indexTerms33 ++ indexHistory32
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint33 : ComputedShortHistoryIndex 14 12110 indexTerms33 indexState32 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState33 : HistoryIndex := indexCheckpoint33.val
theorem indexEq33 : shortHistoryIndex 14 12110 indexHistory33 = indexState33 :=
  indexCheckpoint33.index_eq indexEq32

def indexTerms34 : List ℕ := [40009, 39989, 39983, 39979, 39971, 39953, 39937, 39929, 39901, 39887, 39883, 39877, 39869, 39863, 39857, 39847, 39841, 39839, 39829, 39827, 39821, 39799, 39791, 39779, 39769, 39761, 39749, 39733, 39727, 39719, 39709, 39703, 39679, 39671, 39667, 39659, 39631, 39623, 39619, 39607, 39581, 39569, 39563, 39551, 39541, 39521, 39511, 39509, 39503, 533, 39499, 39461, 39451, 39443, 39439, 39419, 39409, 39397, 39383, 39373, 39371, 39367, 39359, 39343, 39341, 39323, 39317, 39313, 39301, 39293, 39251, 39241, 39239, 39233, 39229, 39227, 39217, 39209, 39199, 39191, 39181, 39163, 39161, 39157, 39139, 39133, 39119, 39113, 39107, 39103, 39097, 39089, 39079, 39047, 39043, 39041, 39023, 39019, 38993, 38977, 38971, 38959, 38953, 38933, 38923, 38921, 38917, 38903, 38891, 38873, 38867, 38861, 38851, 38839, 38833, 132, 38821, 38803, 38791, 38783, 38767, 38749, 38747, 38737, 38729, 38723, 38713, 38711]
def indexHistory34 := indexTerms34 ++ indexHistory33
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint34 : ComputedShortHistoryIndex 14 12110 indexTerms34 indexState33 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState34 : HistoryIndex := indexCheckpoint34.val
theorem indexEq34 : shortHistoryIndex 14 12110 indexHistory34 = indexState34 :=
  indexCheckpoint34.index_eq indexEq33

def indexTerms35 : List ℕ := [41387, 41381, 41357, 41351, 41341, 41333, 41299, 41281, 41269, 41263, 41257, 41243, 41233, 41231, 41227, 41221, 41213, 41203, 41201, 41189, 41183, 41179, 41177, 41161, 41149, 41143, 41141, 41131, 41117, 41113, 41081, 41077, 41057, 41051, 41047, 41039, 41023, 41017, 41011, 40993, 40973, 40961, 40949, 40939, 40933, 40927, 40903, 40897, 40883, 40879, 40867, 40853, 40849, 40847, 40841, 40829, 40823, 40819, 40813, 40801, 40787, 40771, 40763, 40759, 40751, 40739, 40709, 40699, 40697, 40693, 40639, 40637, 40627, 40609, 40597, 40591, 40583, 40577, 40559, 40543, 40531, 40529, 40519, 40507, 40499, 235, 40493, 40487, 40483, 40471, 40459, 40433, 40429, 40427, 40423, 40387, 40361, 40357, 40351, 40343, 40289, 40283, 40277, 40253, 40241, 40237, 40231, 40213, 40193, 40189, 40177, 40169, 40163, 40153, 40151, 40129, 126, 40127, 40123, 40111, 40099, 40093, 40087, 40063, 40039, 40037, 40031, 40013]
def indexHistory35 := indexTerms35 ++ indexHistory34
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint35 : ComputedShortHistoryIndex 14 12110 indexTerms35 indexState34 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState35 : HistoryIndex := indexCheckpoint35.val
theorem indexEq35 : shortHistoryIndex 14 12110 indexHistory35 = indexState35 :=
  indexCheckpoint35.index_eq indexEq34

def indexTerms36 : List ℕ := [42641, 42611, 42589, 42577, 42571, 42569, 42557, 42533, 42509, 42499, 42491, 42487, 42473, 42467, 42463, 42461, 42457, 42451, 42443, 42437, 42433, 42409, 42407, 42403, 42397, 42391, 42379, 42373, 42359, 42349, 42337, 42331, 42323, 42307, 42299, 42293, 42283, 42281, 42257, 42239, 42227, 42223, 42221, 42209, 42197, 42193, 42187, 42181, 42179, 42169, 42157, 42139, 42131, 42101, 42089, 42083, 42073, 42071, 42061, 42043, 42023, 42019, 42017, 42013, 41999, 41983, 177, 41981, 41969, 41959, 41957, 41953, 41947, 41941, 41927, 41911, 41903, 41897, 41893, 41887, 41879, 41863, 41851, 41849, 41843, 41813, 41809, 41801, 41777, 41771, 41761, 41759, 41737, 41729, 41719, 41687, 41681, 41669, 41659, 41651, 41647, 41641, 41627, 41621, 41617, 41611, 41609, 41603, 41597, 134, 41593, 41579, 41549, 41543, 41539, 41521, 41519, 41513, 41507, 41491, 41479, 41467, 41453, 41443, 41413, 41411, 41399, 41389]
def indexHistory36 := indexTerms36 ++ indexHistory35
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint36 : ComputedShortHistoryIndex 14 12110 indexTerms36 indexState35 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState36 : HistoryIndex := indexCheckpoint36.val
theorem indexEq36 : shortHistoryIndex 14 12110 indexHistory36 = indexState36 :=
  indexCheckpoint36.index_eq indexEq35

def indexTerms37 : List ℕ := [43997, 43991, 43987, 43973, 43969, 43963, 43961, 43951, 43943, 43933, 183, 43913, 43891, 43889, 43867, 43853, 43801, 43793, 43789, 43787, 43783, 43781, 43777, 43759, 43753, 473, 43721, 43717, 343, 43711, 43691, 43669, 43661, 43651, 43649, 43633, 43627, 43613, 43609, 43607, 43597, 43591, 43579, 43577, 43573, 527, 43543, 43541, 43517, 43499, 43487, 43481, 43457, 43451, 43441, 43427, 43411, 43403, 43399, 43397, 43391, 43331, 43321, 43319, 43313, 43291, 43283, 43271, 43261, 43237, 43223, 43207, 43201, 43189, 43177, 43159, 43151, 43133, 43117, 43103, 43093, 43067, 43063, 43051, 43049, 43037, 43019, 43013, 43003, 42989, 42979, 42967, 42961, 42953, 42943, 42937, 42929, 42923, 42901, 42899, 42863, 42859, 42853, 42841, 42839, 42829, 130, 42821, 42797, 42793, 42787, 42773, 42767, 42751, 42743, 42737, 42727, 42719, 42709, 42703, 42701, 42697, 42689, 42683, 42677, 42667, 42649, 42643]
def indexHistory37 := indexTerms37 ++ indexHistory36
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint37 : ComputedShortHistoryIndex 14 12110 indexTerms37 indexState36 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState37 : HistoryIndex := indexCheckpoint37.val
theorem indexEq37 : shortHistoryIndex 14 12110 indexHistory37 = indexState37 :=
  indexCheckpoint37.index_eq indexEq36

def indexTerms38 : List ℕ := [45341, 45337, 45329, 45319, 45317, 45307, 45293, 45289, 45281, 45263, 45259, 45247, 45233, 45197, 45191, 45181, 45179, 45161, 45139, 45137, 45131, 45127, 45121, 45119, 45083, 45077, 45061, 45053, 45013, 45007, 44987, 44983, 44971, 44963, 44959, 44953, 44939, 44927, 44917, 44909, 44893, 44887, 44879, 44867, 44851, 44843, 44839, 44819, 44809, 44797, 44789, 44777, 44773, 44771, 44753, 44741, 44729, 44711, 44701, 44699, 44687, 44683, 44657, 44651, 44647, 44641, 44633, 44623, 44621, 44617, 44587, 44579, 44563, 44549, 44543, 44537, 44533, 44531, 44519, 44507, 44501, 44497, 44491, 44483, 44453, 44449, 44417, 44389, 44383, 44381, 44371, 142, 44357, 44351, 44293, 44281, 44279, 44273, 44269, 44267, 44263, 44257, 44249, 44221, 44207, 44203, 44201, 44189, 44179, 44171, 44159, 551, 44131, 44129, 44123, 44119, 44111, 44101, 44089, 44087, 44071, 44059, 44053, 44041, 44029, 44027, 44021, 44017]
def indexHistory38 := indexTerms38 ++ indexHistory37
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint38 : ComputedShortHistoryIndex 14 12110 indexTerms38 indexState37 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState38 : HistoryIndex := indexCheckpoint38.val
theorem indexEq38 : shortHistoryIndex 14 12110 indexHistory38 = indexState38 :=
  indexCheckpoint38.index_eq indexEq37

def indexTerms39 : List ℕ := [46747, 46727, 46723, 46703, 46691, 46687, 46681, 46679, 46663, 46649, 46643, 46639, 46633, 46619, 46601, 46591, 46589, 46573, 46567, 46559, 46549, 46523, 46511, 46507, 46499, 46489, 46477, 46471, 46457, 46451, 46447, 46441, 46439, 46411, 46399, 46381, 46351, 46349, 46337, 46327, 46309, 46307, 46301, 46279, 46273, 46271, 46261, 46237, 46229, 46219, 46199, 46187, 46183, 46181, 46171, 46153, 46147, 46141, 46133, 46103, 46099, 46093, 46091, 46073, 46061, 46051, 295, 46049, 46027, 46021, 45989, 45979, 45971, 45959, 45953, 45949, 189, 45943, 45893, 45887, 45869, 45863, 136, 45853, 45841, 45833, 45827, 45823, 45821, 45817, 45779, 45767, 45763, 45757, 45751, 45737, 45707, 45697, 45691, 45677, 45673, 45667, 45659, 45641, 45631, 45613, 45599, 45589, 45587, 45569, 45557, 45553, 45541, 45533, 45523, 45503, 45497, 45491, 45481, 45439, 45433, 45427, 45413, 45403, 45389, 45377, 45361, 45343]
def indexHistory39 := indexTerms39 ++ indexHistory38
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint39 : ComputedShortHistoryIndex 14 12110 indexTerms39 indexState38 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState39 : HistoryIndex := indexCheckpoint39.val
theorem indexEq39 : shortHistoryIndex 14 12110 indexHistory39 = indexState39 :=
  indexCheckpoint39.index_eq indexEq38

def indexTerms40 : List ℕ := [48119, 48109, 201, 48091, 48079, 48073, 48049, 48029, 48023, 48017, 47981, 47977, 47969, 47963, 47951, 47947, 47939, 47933, 47917, 47911, 47903, 47881, 47869, 47857, 47843, 47837, 47819, 47809, 47807, 47797, 47791, 47779, 47777, 47743, 47741, 47737, 47717, 47713, 47711, 47701, 47699, 47681, 47659, 47657, 47653, 47639, 47629, 47623, 47609, 47599, 47591, 47581, 47569, 47563, 47543, 47533, 47527, 47521, 47513, 47507, 47501, 47497, 47491, 146, 47459, 47441, 47431, 851, 47419, 47417, 47407, 47389, 47387, 47381, 47363, 47353, 47351, 47339, 47317, 47309, 47303, 47297, 47293, 47287, 47279, 47269, 47251, 47237, 47221, 47207, 47189, 47161, 47149, 47147, 47143, 47137, 47129, 47123, 47119, 47111, 47093, 47087, 47059, 47057, 47051, 47041, 47017, 46997, 46993, 46957, 46933, 46919, 46901, 46889, 46877, 46867, 46861, 46853, 46831, 46829, 46819, 46817, 46811, 46807, 46771, 46769, 46757, 46751]
def indexHistory40 := indexTerms40 ++ indexHistory39
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint40 : ComputedShortHistoryIndex 14 12110 indexTerms40 indexState39 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState40 : HistoryIndex := indexCheckpoint40.val
theorem indexEq40 : shortHistoryIndex 14 12110 indexHistory40 = indexState40 :=
  indexCheckpoint40.index_eq indexEq39

def indexTerms41 : List ℕ := [49433, 49429, 49417, 49411, 49409, 49393, 49391, 49369, 49367, 49363, 49339, 49333, 49331, 49307, 49297, 49279, 49277, 49261, 49253, 49223, 49211, 49207, 49201, 49199, 49193, 49177, 49171, 49169, 49157, 49139, 49123, 49121, 49117, 49109, 49103, 49081, 49069, 49057, 49043, 49037, 49033, 49031, 148, 49019, 49009, 49003, 48991, 48989, 48973, 48953, 48947, 48907, 48889, 48883, 48871, 48869, 48859, 48857, 48847, 48823, 48821, 48817, 48809, 48799, 48787, 48781, 48779, 48767, 48761, 48757, 48751, 48733, 48731, 48679, 48677, 48673, 245, 48661, 48649, 48647, 48623, 48619, 48611, 48593, 48589, 451, 48571, 48563, 48541, 48539, 48533, 48527, 48523, 48497, 48491, 48487, 48481, 48479, 48473, 48463, 48449, 48437, 48413, 48409, 48407, 48397, 48383, 48371, 48353, 48341, 48337, 48313, 48311, 48299, 48281, 48271, 48259, 48247, 48239, 48221, 48197, 48193, 48187, 48179, 48163, 48157, 48131, 48121]
def indexHistory41 := indexTerms41 ++ indexHistory40
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint41 : ComputedShortHistoryIndex 14 12110 indexTerms41 indexState40 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState41 : HistoryIndex := indexCheckpoint41.val
theorem indexEq41 : shortHistoryIndex 14 12110 indexHistory41 = indexState41 :=
  indexCheckpoint41.index_eq indexEq40

def indexTerms42 : List ℕ := [50821, 50789, 50777, 50773, 50767, 50753, 50741, 50723, 50707, 50683, 50671, 50651, 50647, 50627, 50599, 50593, 50591, 50587, 50581, 50551, 50549, 50543, 50539, 50527, 50513, 50503, 50497, 50461, 50459, 140, 50441, 50423, 50417, 50411, 50387, 50383, 50377, 50363, 50359, 50341, 50333, 50329, 50321, 50311, 50291, 50287, 50273, 50263, 50261, 50231, 207, 50227, 50221, 50207, 50177, 50159, 50153, 50147, 50131, 50129, 50123, 50119, 50111, 50101, 50093, 50087, 50077, 50069, 50053, 50051, 50047, 50033, 50023, 50021, 49999, 49993, 49991, 49957, 49943, 49939, 49937, 49927, 49921, 49919, 49891, 49877, 49871, 49853, 49843, 49831, 49823, 49811, 49807, 49801, 49789, 49787, 49783, 49757, 49747, 49741, 49739, 49727, 49711, 49697, 49681, 559, 49669, 49667, 49663, 49639, 49633, 49627, 49613, 49603, 49597, 49559, 49549, 49547, 49537, 49531, 49529, 49523, 49499, 49481, 49477, 49463, 49459, 49451]
def indexHistory42 := indexTerms42 ++ indexHistory41
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint42 : ComputedShortHistoryIndex 14 12110 indexTerms42 indexState41 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState42 : HistoryIndex := indexCheckpoint42.val
theorem indexEq42 : shortHistoryIndex 14 12110 indexHistory42 = indexState42 :=
  indexCheckpoint42.index_eq indexEq41

def indexTerms43 : List ℕ := [52153, 52147, 52127, 52121, 52103, 52081, 52069, 52067, 52057, 52051, 52027, 52021, 52009, 51991, 51977, 51973, 51971, 51949, 138, 51941, 51929, 51913, 51907, 51899, 51893, 51871, 51869, 51859, 51853, 51839, 51829, 51827, 51817, 51803, 51797, 51787, 51769, 51767, 51749, 51721, 51719, 51713, 51691, 51683, 51679, 51673, 51659, 51647, 51637, 51631, 51613, 51607, 51599, 51593, 51581, 51577, 51563, 51551, 51539, 51521, 51517, 51511, 51503, 51487, 51481, 51479, 51473, 51461, 51449, 51439, 51437, 51431, 51427, 51421, 51419, 51413, 51407, 51383, 51361, 51349, 51347, 51343, 51341, 51329, 51307, 51287, 51283, 51263, 51257, 51241, 51239, 51229, 51217, 51203, 51199, 51197, 51193, 51169, 51157, 51151, 51137, 51133, 51131, 51109, 51071, 51061, 51059, 51047, 51043, 51031, 51001, 50993, 50989, 50971, 50969, 50957, 50951, 50929, 50923, 50909, 50893, 50891, 50873, 50867, 50857, 50849, 50839, 50833]
def indexHistory43 := indexTerms43 ++ indexHistory42
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint43 : ComputedShortHistoryIndex 14 12110 indexTerms43 indexState42 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState43 : HistoryIndex := indexCheckpoint43.val
theorem indexEq43 : shortHistoryIndex 14 12110 indexHistory43 = indexState43 :=
  indexCheckpoint43.index_eq indexEq42

def indexTerms44 : List ℕ := [53591, 144, 53569, 53551, 53549, 53527, 53507, 53503, 53479, 53453, 53441, 53437, 53419, 53411, 53407, 53401, 53381, 53377, 53359, 53353, 53327, 53323, 53309, 53299, 53281, 53279, 53269, 53267, 53239, 53233, 53231, 53201, 53197, 53189, 53173, 53171, 53161, 53149, 53147, 53129, 53117, 53113, 53101, 53093, 53089, 53087, 53077, 53069, 53051, 53047, 53017, 53003, 52999, 52981, 52973, 52967, 52963, 52957, 52951, 52937, 52919, 52903, 52901, 52889, 52883, 52879, 52861, 52859, 52837, 52817, 52813, 52807, 52783, 52769, 52757, 52747, 52733, 52727, 52721, 52711, 52709, 52697, 52691, 52673, 52667, 52639, 52631, 52627, 52609, 52583, 52579, 52571, 52567, 52561, 52553, 52543, 52541, 52529, 52517, 52511, 52501, 52489, 52457, 52453, 52433, 52391, 52387, 52379, 52369, 52363, 52361, 52321, 52313, 52301, 52291, 52289, 52267, 52259, 52253, 52249, 52237, 52223, 52201, 52189, 52183, 52181, 52177, 52163]
def indexHistory44 := indexTerms44 ++ indexHistory43
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint44 : ComputedShortHistoryIndex 14 12110 indexTerms44 indexState43 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState44 : HistoryIndex := indexCheckpoint44.val
theorem indexEq44 : shortHistoryIndex 14 12110 indexHistory44 = indexState44 :=
  indexCheckpoint44.index_eq indexEq43

def indexTerms45 : List ℕ := [54907, 54881, 54877, 54869, 54851, 54833, 54829, 481, 54799, 54787, 54779, 54773, 54767, 54751, 54727, 54721, 54713, 54709, 54679, 54673, 54667, 54647, 54631, 54629, 54623, 54617, 54601, 54583, 54581, 54577, 54563, 54559, 54547, 54541, 54539, 54521, 54517, 54503, 54499, 54497, 54493, 371, 54469, 54449, 54443, 54437, 54421, 54419, 54413, 54409, 54403, 54401, 54377, 54371, 54367, 54361, 54347, 54331, 54323, 54319, 54311, 54293, 54287, 54277, 54269, 54251, 54217, 54193, 54181, 54167, 54163, 54151, 54139, 54133, 54121, 54101, 54091, 54083, 54059, 54049, 54037, 54013, 54011, 54001, 53993, 53987, 53959, 53951, 53939, 53927, 53923, 53917, 53899, 53897, 53891, 53887, 53881, 53861, 53857, 53849, 53831, 53819, 53813, 53791, 53783, 53777, 899, 305, 53773, 53759, 53731, 53719, 53717, 893, 53699, 53693, 53681, 53657, 53653, 53639, 53633, 53629, 53623, 53617, 53611, 53609, 53597, 53593]
def indexHistory45 := indexTerms45 ++ indexHistory44
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint45 : ComputedShortHistoryIndex 14 12110 indexTerms45 indexState44 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState45 : HistoryIndex := indexCheckpoint45.val
theorem indexEq45 : shortHistoryIndex 14 12110 indexHistory45 = indexState45 :=
  indexCheckpoint45.index_eq indexEq44

def indexTerms46 : List ℕ := [56249, 56239, 56237, 56209, 56207, 56197, 56179, 56171, 56167, 56149, 56131, 56123, 56113, 56101, 56099, 56093, 56087, 56081, 56053, 56041, 56039, 56009, 56003, 55997, 55987, 55967, 55949, 697, 55933, 55931, 55927, 55921, 55903, 55901, 55897, 55889, 55871, 55849, 55843, 55837, 55829, 55823, 55819, 213, 55817, 55813, 55807, 55799, 55793, 55787, 55763, 55733, 55721, 55717, 55711, 55697, 55691, 55681, 55673, 55667, 55663, 55661, 55639, 55633, 55631, 55621, 55619, 55609, 55603, 55589, 55579, 55547, 55541, 55529, 55511, 649, 55501, 55487, 55469, 55457, 55441, 55439, 55411, 55399, 55381, 55373, 55351, 55343, 55339, 55337, 55333, 55331, 55313, 55291, 55259, 55249, 55243, 55229, 158, 55219, 55217, 55213, 55207, 55201, 55171, 55163, 55147, 55127, 55117, 55109, 55103, 55079, 55073, 55061, 55057, 55051, 55049, 55021, 55009, 55001, 54983, 54979, 54973, 54959, 54949, 54941, 54919, 54917]
def indexHistory46 := indexTerms46 ++ indexHistory45
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint46 : ComputedShortHistoryIndex 14 12110 indexTerms46 indexState45 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState46 : HistoryIndex := indexCheckpoint46.val
theorem indexEq46 : shortHistoryIndex 14 12110 indexHistory46 = indexState46 :=
  indexCheckpoint46.index_eq indexEq45

def indexTerms47 : List ℕ := [57559, 57557, 57529, 57527, 57503, 57493, 57487, 57467, 57457, 57427, 57413, 57397, 57389, 57383, 57373, 57367, 57349, 57347, 57331, 57329, 57301, 57287, 57283, 57271, 57269, 57259, 57251, 335, 57241, 57223, 57221, 57203, 57193, 57191, 57179, 57173, 57163, 57149, 57143, 57139, 57131, 57119, 57107, 57097, 57089, 57077, 57073, 57059, 57047, 57041, 57037, 56999, 56993, 56989, 56983, 56963, 56957, 56951, 56941, 56929, 56923, 56921, 56911, 56909, 56897, 56893, 56891, 56873, 56857, 56843, 56827, 56821, 56813, 152, 56809, 56807, 56783, 56779, 56773, 56767, 56747, 56737, 56731, 56713, 56711, 56701, 56687, 56681, 56671, 56663, 56659, 56633, 56629, 56611, 56599, 56597, 56591, 56569, 56543, 56533, 56531, 56527, 56519, 56509, 56503, 56501, 56489, 56479, 56477, 56473, 56467, 56453, 56443, 56437, 56431, 56417, 56401, 56393, 56383, 56377, 56369, 56359, 56333, 56311, 56299, 56269, 56267, 56263]
def indexHistory47 := indexTerms47 ++ indexHistory46
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint47 : ComputedShortHistoryIndex 14 12110 indexTerms47 indexState46 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState47 : HistoryIndex := indexCheckpoint47.val
theorem indexEq47 : shortHistoryIndex 14 12110 indexHistory47 = indexState47 :=
  indexCheckpoint47.index_eq indexEq46

def indexTerms48 : List ℕ := [58943, 58937, 58921, 58913, 58909, 58907, 58901, 58897, 58889, 58831, 58789, 58787, 58771, 58763, 58757, 58741, 58733, 58727, 58711, 58699, 58693, 58687, 58679, 58661, 58657, 58631, 58613, 58603, 58601, 58579, 58573, 58567, 58549, 58543, 58537, 58511, 58481, 58477, 58453, 58451, 58441, 58439, 58427, 58417, 58411, 58403, 154, 58393, 58391, 58379, 58369, 58367, 58363, 58337, 58321, 58313, 58309, 58271, 58243, 58237, 58231, 58229, 58217, 58211, 58207, 58199, 58193, 58189, 58171, 58169, 58153, 58151, 58147, 58129, 58111, 58109, 58099, 58073, 58067, 219, 58061, 58057, 58049, 58043, 58031, 58027, 58013, 57991, 57977, 57973, 57947, 57943, 57923, 57917, 57901, 57899, 57881, 57859, 57853, 57847, 57839, 57829, 57809, 57803, 57793, 57791, 57787, 57781, 57773, 57751, 57737, 57731, 57727, 57719, 57713, 57709, 57697, 57689, 57679, 57667, 57653, 57649, 57641, 57637, 57601, 57593, 57587, 57571]
def indexHistory48 := indexTerms48 ++ indexHistory47
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint48 : ComputedShortHistoryIndex 14 12110 indexTerms48 indexState47 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState48 : HistoryIndex := indexCheckpoint48.val
theorem indexEq48 : shortHistoryIndex 14 12110 indexHistory48 = indexState48 :=
  indexCheckpoint48.index_eq indexEq47

def indexTerms49 : List ℕ := [60293, 60289, 60271, 60259, 60257, 60251, 60223, 60217, 60209, 60169, 60167, 60161, 60149, 60139, 60133, 60127, 60107, 60103, 60101, 60091, 60089, 60083, 60077, 150, 60041, 60037, 60029, 60017, 60013, 59999, 59981, 59971, 59957, 59951, 59929, 59921, 59887, 59879, 59863, 59833, 59809, 59797, 59791, 59779, 59771, 59753, 59747, 59743, 59729, 59723, 59707, 59699, 59693, 59671, 59669, 59663, 59659, 59651, 59629, 59627, 59621, 59617, 59611, 59581, 59567, 59561, 59557, 59539, 59513, 59509, 59497, 59473, 59471, 59467, 59453, 59447, 59443, 59441, 59419, 59417, 59407, 59399, 59393, 59387, 59377, 59369, 59359, 59357, 59351, 59341, 59333, 59281, 59273, 59263, 59243, 59239, 59233, 59221, 59219, 59209, 59207, 59197, 59183, 59167, 59159, 59149, 59141, 59123, 59119, 59113, 59107, 59093, 59083, 59077, 59069, 59063, 59053, 59051, 59029, 59023, 59021, 59011, 59009, 58997, 58991, 58979, 58967, 58963]
def indexHistory49 := indexTerms49 ++ indexHistory48
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint49 : ComputedShortHistoryIndex 14 12110 indexTerms49 indexState48 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState49 : HistoryIndex := indexCheckpoint49.val
theorem indexEq49 : shortHistoryIndex 14 12110 indexHistory49 = indexState49 :=
  indexCheckpoint49.index_eq indexEq48

def indexTerms50 : List ℕ := [61729, 61723, 61717, 61703, 61687, 61681, 61673, 61667, 61657, 61651, 61643, 61637, 61631, 61627, 61613, 61609, 61603, 61583, 61561, 61559, 61553, 61547, 61543, 61519, 61511, 61507, 61493, 61487, 61483, 61471, 61469, 61463, 713, 61441, 61417, 61409, 61403, 61381, 61379, 61363, 61357, 61343, 61339, 61333, 61331, 61297, 61291, 61283, 61261, 61253, 61231, 61223, 61211, 61169, 61153, 61151, 61141, 61129, 61121, 61099, 61091, 61057, 61051, 61043, 61031, 61027, 61007, 61001, 60961, 60953, 60943, 60937, 60923, 60919, 60917, 60913, 60901, 60899, 60889, 60887, 60869, 60859, 60821, 60811, 60793, 60779, 60773, 60763, 60761, 60757, 60737, 60733, 60727, 60719, 60703, 60689, 60679, 60661, 60659, 60649, 60647, 60637, 60631, 60623, 60617, 60611, 60607, 60601, 60589, 60539, 60527, 60521, 60509, 60497, 60493, 60457, 60449, 60443, 60427, 60413, 60397, 60383, 60373, 60353, 60343, 60337, 60331, 60317]
def indexHistory50 := indexTerms50 ++ indexHistory49
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint50 : ComputedShortHistoryIndex 14 12110 indexTerms50 indexState49 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState50 : HistoryIndex := indexCheckpoint50.val
theorem indexEq50 : shortHistoryIndex 14 12110 indexHistory50 = indexState50 :=
  indexCheckpoint50.index_eq indexEq49

def indexTerms51 : List ℕ := [63247, 63241, 63211, 63199, 63197, 63179, 63149, 63131, 63127, 63113, 63103, 63097, 63079, 63073, 63067, 63059, 413, 63031, 63029, 62989, 62987, 62983, 62981, 62971, 62969, 62939, 62929, 62927, 62921, 62903, 62897, 62873, 62869, 62861, 62851, 62827, 62819, 62801, 62791, 62773, 62761, 62753, 62743, 62731, 62723, 62701, 62687, 62683, 62659, 62653, 62639, 62633, 62627, 62617, 62603, 62597, 62591, 62581, 62563, 62549, 62539, 62533, 62507, 62501, 62497, 62483, 62477, 62473, 62467, 62459, 62423, 62417, 62401, 62383, 62351, 62347, 62327, 62323, 62311, 62303, 62299, 62297, 62273, 62233, 62219, 62213, 62207, 62201, 62191, 62189, 62171, 62143, 62141, 62137, 62131, 62129, 62119, 62099, 62081, 62071, 62057, 62053, 62047, 62039, 62017, 62011, 62003, 61991, 61987, 61981, 61979, 61967, 61961, 61949, 61933, 61927, 61909, 61879, 61871, 61861, 61843, 61837, 156, 61819, 61813, 61781, 61757, 61751]
def indexHistory51 := indexTerms51 ++ indexHistory50
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint51 : ComputedShortHistoryIndex 14 12110 indexTerms51 indexState50 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState51 : HistoryIndex := indexCheckpoint51.val
theorem indexEq51 : shortHistoryIndex 14 12110 indexHistory51 = indexState51 :=
  indexCheckpoint51.index_eq indexEq50

def indexTerms52 : List ℕ := [64609, 64601, 64591, 64579, 64577, 64567, 64553, 64513, 64499, 703, 64489, 64483, 237, 64453, 64451, 64439, 64433, 64403, 64399, 64381, 64373, 64333, 64327, 64319, 64303, 64301, 64283, 64279, 64271, 64237, 64231, 64223, 64217, 64189, 64187, 64171, 64157, 64153, 64151, 64123, 517, 64109, 64091, 64081, 64067, 64063, 64037, 64033, 64019, 64013, 64007, 63997, 63977, 63949, 63929, 63913, 63907, 63901, 63863, 63857, 63853, 63841, 63839, 731, 63823, 63809, 63803, 63799, 63793, 63781, 63773, 63761, 63743, 63737, 63727, 63719, 63709, 63703, 63697, 63691, 63689, 63671, 63667, 63659, 63649, 63647, 63629, 63617, 63611, 160, 63607, 63601, 63599, 63589, 63587, 63577, 63559, 63541, 63533, 63527, 63521, 63499, 63493, 63487, 63473, 63467, 63463, 63443, 63439, 63421, 63419, 63409, 63397, 63391, 63389, 63377, 63367, 63361, 63353, 63347, 63337, 63331, 63317, 63313, 63311, 63299, 63281, 63277]
def indexHistory52 := indexTerms52 ++ indexHistory51
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint52 : ComputedShortHistoryIndex 14 12110 indexTerms52 indexState51 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState52 : HistoryIndex := indexCheckpoint52.val
theorem indexEq52 : shortHistoryIndex 14 12110 indexHistory52 = indexState52 :=
  indexCheckpoint52.index_eq indexEq51

def indexTerms53 : List ℕ := [65963, 65957, 65951, 65929, 65927, 65921, 65899, 65881, 65867, 65851, 65843, 65839, 65837, 65831, 65827, 65809, 65789, 65777, 65761, 65731, 65729, 65719, 65717, 65713, 65707, 65701, 65699, 65687, 65677, 65657, 65651, 65647, 65633, 65629, 65617, 65609, 65599, 65587, 65581, 65579, 65563, 65557, 65551, 65543, 65539, 65537, 65521, 65519, 65497, 65479, 65449, 65447, 164, 65437, 65423, 65419, 65413, 65407, 65393, 65381, 65371, 65357, 65353, 65327, 65323, 65309, 65293, 65287, 65269, 65267, 65257, 65239, 65213, 65203, 65183, 65179, 65173, 65171, 65167, 65147, 65141, 65129, 65123, 65119, 65111, 65101, 65099, 65089, 65071, 65063, 65053, 65033, 65029, 65027, 65011, 65003, 64997, 64969, 64951, 64937, 64927, 64921, 64919, 64901, 64891, 64879, 64877, 64871, 64853, 64849, 64817, 64811, 64793, 64783, 64781, 64763, 64747, 64717, 64709, 64693, 64679, 64667, 64663, 64661, 64633, 64627, 64621, 64613]
def indexHistory53 := indexTerms53 ++ indexHistory52
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint53 : ComputedShortHistoryIndex 14 12110 indexTerms53 indexState52 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState53 : HistoryIndex := indexCheckpoint53.val
theorem indexEq53 : shortHistoryIndex 14 12110 indexHistory53 = indexState53 :=
  indexCheckpoint53.index_eq indexEq52

def indexTerms54 : List ℕ := [67411, 67409, 67399, 67391, 67369, 67349, 67343, 67339, 67307, 67289, 67273, 67271, 67261, 166, 67247, 67231, 67219, 67217, 67213, 67211, 67189, 67187, 67181, 67169, 67157, 67153, 67141, 67139, 67129, 67121, 67103, 67079, 67073, 67061, 67057, 67049, 67043, 67033, 67021, 67003, 66977, 66973, 66959, 66949, 66947, 66943, 66931, 66923, 66919, 66889, 66883, 66877, 66863, 66853, 66851, 66841, 66821, 66809, 66797, 66791, 66763, 66751, 66749, 66739, 66733, 66721, 66713, 66701, 66697, 66683, 66653, 66643, 195, 66629, 66617, 66601, 66593, 66587, 66571, 66569, 66553, 66541, 66533, 66529, 66523, 66509, 66499, 66491, 66467, 66463, 66457, 66449, 66431, 66413, 66403, 66383, 66377, 66373, 66361, 66359, 66347, 66343, 66337, 66301, 66293, 66271, 66239, 66221, 66191, 66179, 66173, 66169, 66161, 66137, 66109, 66107, 66103, 66089, 66083, 66071, 66067, 66047, 66041, 66037, 66029, 65993, 65983, 65981]
def indexHistory54 := indexTerms54 ++ indexHistory53
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint54 : ComputedShortHistoryIndex 14 12110 indexTerms54 indexState53 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState54 : HistoryIndex := indexCheckpoint54.val
theorem indexEq54 : shortHistoryIndex 14 12110 indexHistory54 = indexState54 :=
  indexCheckpoint54.index_eq indexEq53

def indexTerms55 : List ℕ := [68821, 68819, 68813, 68791, 68777, 68771, 68767, 68749, 68743, 68737, 68729, 68713, 68711, 68699, 68687, 68683, 68669, 68659, 68639, 68633, 68611, 68597, 68581, 68567, 68543, 68539, 68531, 68521, 68507, 68501, 68491, 68489, 68483, 68477, 68473, 68449, 68447, 68443, 68437, 68399, 68389, 68371, 68351, 68329, 68311, 68281, 68279, 68261, 68239, 68227, 68219, 68213, 68209, 68207, 68171, 68161, 68147, 68141, 68113, 68111, 68099, 68087, 68071, 68059, 68053, 68041, 68023, 67993, 67987, 67979, 67967, 67961, 67957, 67943, 67939, 67933, 67931, 67927, 67901, 67891, 67883, 67867, 67853, 67843, 67829, 67819, 67807, 67801, 67789, 67783, 67777, 67763, 67759, 67757, 67751, 67741, 67733, 67723, 67709, 67699, 427, 67679, 67651, 67631, 67619, 67607, 67601, 67589, 67579, 67577, 67567, 67559, 67547, 67537, 67531, 67523, 67511, 67499, 67493, 67489, 67481, 67477, 67453, 67447, 67433, 67429, 67427, 67421]
def indexHistory55 := indexTerms55 ++ indexHistory54
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint55 : ComputedShortHistoryIndex 14 12110 indexTerms55 indexState54 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState55 : HistoryIndex := indexCheckpoint55.val
theorem indexEq55 : shortHistoryIndex 14 12110 indexHistory55 = indexState55 :=
  indexCheckpoint55.index_eq indexEq54

def indexTerms56 : List ℕ := [70297, 70289, 325, 70271, 70249, 70241, 70237, 70229, 70223, 70207, 70201, 70199, 70183, 70181, 70177, 70163, 70157, 70141, 70139, 70123, 70121, 70117, 70111, 70099, 70079, 70067, 70061, 70051, 70039, 70019, 70009, 70003, 70001, 69997, 69991, 69959, 69941, 69931, 69929, 69911, 69899, 69877, 69859, 69857, 69847, 69833, 69829, 69827, 69821, 69809, 69779, 69767, 69763, 69761, 69739, 69737, 69709, 69697, 69691, 69677, 69661, 69653, 69623, 69593, 69557, 69539, 69499, 69497, 69493, 69491, 69481, 69473, 69467, 69463, 69457, 69439, 69431, 69427, 69403, 69401, 69389, 69383, 69379, 69371, 69341, 69337, 69317, 69313, 69263, 69259, 69257, 69247, 69239, 69233, 69221, 69203, 69197, 69193, 69191, 69163, 69151, 69149, 69143, 69127, 69119, 69109, 162, 69073, 69067, 69061, 69031, 69029, 69019, 69011, 69001, 68993, 68963, 68947, 68927, 68917, 68909, 68903, 68899, 68897, 68891, 68881, 68879, 68863]
def indexHistory56 := indexTerms56 ++ indexHistory55
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint56 : ComputedShortHistoryIndex 14 12110 indexTerms56 indexState55 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState56 : HistoryIndex := indexCheckpoint56.val
theorem indexEq56 : shortHistoryIndex 14 12110 indexHistory56 = indexState56 :=
  indexCheckpoint56.index_eq indexEq55

def indexTerms57 : List ℕ := [71647, 71633, 71597, 71593, 71569, 71563, 71551, 71549, 71537, 71527, 71503, 71483, 71479, 71473, 71471, 71453, 71443, 71437, 71429, 71419, 71413, 71411, 71399, 71389, 71387, 71363, 71359, 71353, 71347, 71341, 71339, 71333, 71329, 71327, 71317, 71293, 71287, 71263, 71261, 71257, 71249, 71237, 71233, 71209, 71191, 71171, 71167, 71161, 71153, 71147, 71143, 71129, 71119, 71089, 71081, 71069, 71059, 71039, 71023, 71011, 70999, 70997, 70991, 70981, 70979, 168, 70969, 70957, 70951, 70949, 70937, 70921, 70919, 70913, 70901, 70891, 70879, 70877, 70867, 70853, 70849, 70843, 70841, 70823, 70793, 70783, 70769, 70753, 70729, 70717, 70709, 70687, 70667, 70663, 70657, 70639, 583, 70627, 70621, 70619, 70607, 70589, 70583, 70573, 70571, 70549, 70537, 70529, 70507, 70501, 70489, 70487, 70481, 70459, 70457, 70451, 70439, 70429, 70423, 70393, 70381, 70379, 70373, 70351, 70327, 70321, 70313, 70309]
def indexHistory57 := indexTerms57 ++ indexHistory56
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint57 : ComputedShortHistoryIndex 14 12110 indexTerms57 indexState56 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState57 : HistoryIndex := indexCheckpoint57.val
theorem indexEq57 : shortHistoryIndex 14 12110 indexHistory57 = indexState57 :=
  indexCheckpoint57.index_eq indexEq56

def indexTerms58 : List ℕ := [73009, 72997, 72977, 72973, 72959, 72953, 72949, 72937, 72931, 72923, 72911, 72907, 72901, 72893, 72889, 72883, 72871, 72869, 72859, 72823, 72817, 72797, 170, 72767, 72763, 72739, 72733, 72727, 72719, 72707, 72701, 72689, 72679, 72673, 72671, 72661, 72649, 72647, 72643, 72623, 72617, 72613, 72577, 72559, 72551, 72547, 72533, 72503, 72497, 72493, 72481, 72469, 72467, 72461, 72431, 72421, 72383, 72379, 72367, 72353, 72341, 72337, 72313, 72307, 72287, 72277, 72271, 72269, 72253, 72251, 72229, 72227, 72223, 72221, 72211, 72173, 72169, 72167, 72161, 72139, 72109, 72103, 72101, 72091, 72089, 72077, 72073, 72053, 72047, 72043, 72031, 72019, 71999, 71993, 961, 71987, 71983, 71971, 71963, 71947, 71941, 71933, 71917, 71909, 71899, 71887, 71881, 71879, 71867, 71861, 71849, 71843, 71837, 71821, 71809, 71807, 71789, 71777, 71761, 71741, 71719, 71713, 71711, 71707, 71699, 71693, 71671, 71663]
def indexHistory58 := indexTerms58 ++ indexHistory57
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint58 : ComputedShortHistoryIndex 14 12110 indexTerms58 indexState57 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState58 : HistoryIndex := indexCheckpoint58.val
theorem indexEq58 : shortHistoryIndex 14 12110 indexHistory58 = indexState58 :=
  indexCheckpoint58.index_eq indexEq57

def indexTerms59 : List ℕ := [74453, 74449, 74441, 74419, 74413, 74411, 74383, 74381, 74377, 74363, 74357, 74353, 74323, 74317, 74311, 74297, 74293, 74287, 74279, 74257, 74231, 74219, 74209, 74203, 74201, 74197, 74189, 74177, 74167, 74161, 74159, 74149, 74143, 74131, 74101, 74099, 74093, 74077, 74071, 74051, 74047, 74027, 74021, 74017, 73999, 73973, 73961, 73951, 73943, 73939, 73907, 73897, 73883, 73877, 73867, 73859, 73849, 73847, 73823, 73819, 73783, 73771, 73757, 73751, 73727, 73721, 73709, 73699, 73693, 73681, 73679, 73673, 73651, 73643, 73637, 73613, 73609, 73607, 73597, 73589, 73583, 73571, 73561, 73553, 73547, 73529, 73523, 817, 73517, 231, 73483, 73477, 73471, 73459, 73453, 73433, 73421, 73417, 73387, 73379, 73369, 73363, 73361, 73351, 73331, 73327, 73309, 73303, 73291, 73277, 73259, 73243, 73237, 73189, 73181, 73141, 73133, 73127, 73121, 73091, 73079, 73063, 73061, 73043, 73039, 73037, 73019, 73013]
def indexHistory59 := indexTerms59 ++ indexHistory58
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint59 : ComputedShortHistoryIndex 14 12110 indexTerms59 indexState58 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState59 : HistoryIndex := indexCheckpoint59.val
theorem indexEq59 : shortHistoryIndex 14 12110 indexHistory59 = indexState59 :=
  indexCheckpoint59.index_eq indexEq58

def indexTerms60 : List ℕ := [75833, 75821, 75797, 75793, 943, 75787, 75781, 75773, 75767, 75743, 75731, 75721, 75709, 75707, 75703, 75689, 75683, 75679, 75659, 75653, 75641, 75629, 75619, 75617, 75611, 75583, 75577, 75571, 75557, 75553, 75541, 75539, 75533, 75527, 75521, 75511, 75503, 75479, 75437, 75431, 75407, 75403, 75401, 75391, 75389, 75377, 75367, 75353, 75347, 75337, 75329, 75323, 75307, 75289, 75277, 75269, 75253, 75239, 75227, 75223, 75217, 75211, 75209, 75193, 75181, 75169, 75167, 75161, 75149, 75133, 75109, 75083, 75079, 75041, 75037, 75029, 75017, 75013, 75011, 74959, 74941, 74933, 74929, 74923, 74903, 74897, 74891, 74887, 74873, 74869, 74861, 74857, 74843, 74831, 74827, 74821, 74797, 74779, 74771, 178, 74761, 74759, 74747, 74731, 74729, 74719, 74717, 74713, 74707, 74699, 74687, 74653, 74623, 74611, 74609, 74597, 74587, 74573, 74567, 74561, 74551, 74531, 74527, 74521, 74509, 74507, 74489, 74471]
def indexHistory60 := indexTerms60 ++ indexHistory59
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint60 : ComputedShortHistoryIndex 14 12110 indexTerms60 indexState59 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState60 : HistoryIndex := indexCheckpoint60.val
theorem indexEq60 : shortHistoryIndex 14 12110 indexHistory60 = indexState60 :=
  indexCheckpoint60.index_eq indexEq59

def indexTerms61 : List ℕ := [77317, 77291, 77279, 77269, 77267, 77263, 77261, 77249, 77243, 77239, 77237, 77213, 77201, 77191, 77171, 77167, 77153, 77141, 77137, 77101, 77093, 77081, 77069, 77047, 77041, 77029, 77023, 77017, 77003, 76991, 76963, 76961, 76949, 76943, 76919, 76913, 76907, 76883, 76873, 76871, 76847, 76837, 76831, 76829, 76819, 76801, 76781, 76777, 76771, 76757, 76753, 76733, 76717, 76697, 172, 76679, 76673, 76667, 76651, 76649, 76631, 76607, 76603, 76597, 76579, 76561, 76543, 76541, 76537, 76519, 76511, 76507, 76493, 76487, 76481, 76471, 76463, 76441, 76423, 76421, 76403, 76387, 76379, 76369, 76367, 76343, 76333, 1073, 76303, 76289, 76283, 76261, 76259, 76253, 76249, 76243, 76231, 76213, 76207, 76163, 76159, 76157, 76147, 76129, 76123, 76103, 76099, 76091, 76081, 76079, 76039, 76031, 76003, 76001, 75997, 75991, 75989, 75983, 75979, 225, 75967, 75941, 75937, 75931, 75913, 75883, 75869, 75853]
def indexHistory61 := indexTerms61 ++ indexHistory60
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint61 : ComputedShortHistoryIndex 14 12110 indexTerms61 indexState60 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState61 : HistoryIndex := indexCheckpoint61.val
theorem indexEq61 : shortHistoryIndex 14 12110 indexHistory61 = indexState61 :=
  indexCheckpoint61.index_eq indexEq60

def indexTerms62 : List ℕ := [78707, 78697, 78691, 469, 78653, 78649, 78643, 174, 78623, 78607, 78593, 78583, 78577, 78571, 78569, 78553, 78541, 78539, 78517, 78511, 78509, 78497, 78487, 78479, 78467, 78439, 78437, 78427, 78401, 78367, 78347, 78341, 78317, 78311, 78307, 78301, 78283, 78277, 78259, 78241, 78233, 78229, 78203, 78193, 78191, 78179, 689, 78173, 78167, 78163, 78157, 78139, 78137, 78121, 78101, 78079, 78059, 78049, 78041, 78031, 78017, 78007, 77999, 77983, 77977, 77969, 77951, 77933, 77929, 77899, 77893, 77867, 77863, 77849, 77839, 77813, 77801, 77797, 77783, 77773, 77761, 77747, 77743, 77731, 77723, 77719, 77713, 77711, 77699, 77689, 77687, 77681, 77659, 77647, 77641, 77621, 77617, 77611, 77591, 77587, 77573, 77569, 77563, 77557, 77551, 77549, 77543, 77527, 77521, 77513, 77509, 77491, 77489, 77479, 77477, 77471, 77447, 77431, 77419, 77417, 77383, 77377, 77369, 77359, 77351, 77347, 77339, 77323]
def indexHistory62 := indexTerms62 ++ indexHistory61
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint62 : ComputedShortHistoryIndex 14 12110 indexTerms62 indexState61 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState62 : HistoryIndex := indexCheckpoint62.val
theorem indexEq62 : shortHistoryIndex 14 12110 indexHistory62 = indexState62 :=
  indexCheckpoint62.index_eq indexEq61

def indexTerms63 : List ℕ := [80153, 80149, 80147, 80141, 80111, 80107, 80077, 80071, 80051, 80039, 80021, 79999, 79997, 79987, 79979, 79973, 79967, 79943, 79939, 355, 79907, 79903, 79901, 79889, 79873, 79867, 79861, 79847, 79843, 79841, 79829, 79823, 79817, 79813, 79811, 79801, 79777, 79769, 79757, 79699, 79697, 79693, 79691, 79687, 79669, 79657, 79633, 79631, 79627, 79621, 79613, 79609, 79601, 79589, 79579, 79561, 79559, 79549, 79537, 79531, 79493, 79481, 79451, 79433, 79427, 79423, 79411, 79399, 79397, 79393, 79379, 79367, 79357, 79349, 79337, 79333, 79319, 79309, 79301, 79283, 79279, 79273, 79259, 79241, 79231, 79229, 79201, 79193, 79187, 79181, 79159, 79153, 79151, 79147, 79139, 79133, 79111, 79103, 79087, 79063, 79043, 79039, 79031, 78989, 78979, 78977, 78941, 78929, 78919, 78901, 78893, 78889, 78887, 78877, 78857, 78853, 78839, 78823, 78809, 78803, 78797, 78791, 78787, 78781, 78779, 78737, 78721, 78713]
def indexHistory63 := indexTerms63 ++ indexHistory62
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint63 : ComputedShortHistoryIndex 14 12110 indexTerms63 indexState62 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState63 : HistoryIndex := indexCheckpoint63.val
theorem indexEq63 : shortHistoryIndex 14 12110 indexHistory63 = indexState63 :=
  indexCheckpoint63.index_eq indexEq62

def indexTerms64 : List ℕ := [81533, 81527, 81517, 81509, 81463, 81457, 81439, 81421, 81409, 81401, 81373, 81371, 81359, 81353, 81349, 81343, 81331, 81307, 81299, 243, 81293, 81283, 81281, 81239, 81233, 81223, 81203, 81199, 81197, 81181, 81173, 81163, 81157, 81131, 81119, 81101, 81097, 81083, 81077, 81071, 81049, 81047, 81043, 81041, 81031, 81023, 81019, 81017, 81013, 81001, 80989, 80963, 80953, 80933, 80929, 80923, 80917, 80911, 80909, 80897, 80863, 80849, 80833, 80831, 80819, 80809, 80803, 80789, 80783, 80779, 80777, 80761, 80749, 80747, 80737, 80713, 80701, 80687, 80683, 80681, 80677, 80671, 80669, 80657, 80651, 80629, 176, 80627, 80621, 80611, 80603, 80599, 80567, 80557, 80537, 80527, 80513, 80491, 80489, 80473, 80471, 80449, 80447, 80429, 80407, 80387, 80369, 80363, 80347, 80341, 80329, 80317, 80309, 80287, 80279, 80273, 80263, 80251, 80239, 80233, 80231, 80221, 80209, 80207, 80191, 80177, 80173, 80167]
def indexHistory64 := indexTerms64 ++ indexHistory63
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint64 : ComputedShortHistoryIndex 14 12110 indexTerms64 indexState63 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState64 : HistoryIndex := indexCheckpoint64.val
theorem indexEq64 : shortHistoryIndex 14 12110 indexHistory64 = indexState64 :=
  indexCheckpoint64.index_eq indexEq63

def indexTerms65 : List ℕ := [82891, 82889, 82883, 82847, 82837, 82813, 82811, 82799, 82793, 82787, 82781, 82763, 82759, 82757, 82729, 82727, 82723, 82721, 82699, 82657, 82651, 82633, 82619, 82613, 82609, 82601, 82591, 82571, 82567, 82561, 82559, 182, 82549, 82531, 82529, 82507, 82499, 82493, 82487, 82483, 82471, 82469, 82463, 82457, 82421, 82393, 82387, 82373, 82361, 82351, 82349, 82339, 82307, 82301, 82279, 82267, 82261, 82241, 82237, 82231, 82223, 82219, 82217, 82207, 82193, 82189, 82183, 82171, 82163, 82153, 82141, 82139, 82129, 82073, 82067, 82051, 82039, 82037, 82031, 82021, 82013, 82009, 82007, 82003, 81973, 81971, 81967, 81953, 81943, 81937, 81931, 81929, 81919, 81901, 81899, 81883, 81869, 81853, 81847, 81839, 81817, 81799, 81773, 81769, 81761, 81749, 81737, 81727, 81707, 81703, 81701, 81689, 81677, 81671, 81667, 81649, 81647, 81637, 799, 81629, 81619, 81611, 81569, 81563, 81559, 81553, 81551, 81547]
def indexHistory65 := indexTerms65 ++ indexHistory64
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint65 : ComputedShortHistoryIndex 14 12110 indexTerms65 indexState64 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState65 : HistoryIndex := indexCheckpoint65.val
theorem indexEq65 : shortHistoryIndex 14 12110 indexHistory65 = indexState65 :=
  indexCheckpoint65.index_eq indexEq64

def indexTerms66 : List ℕ := [84401, 84391, 84389, 84377, 84349, 84347, 84319, 84317, 84313, 84307, 84299, 84263, 84247, 84239, 84229, 84223, 84221, 84211, 84199, 84191, 84181, 84179, 84163, 84143, 84137, 249, 84131, 84127, 84121, 84089, 84067, 84061, 84059, 84053, 84047, 84017, 84011, 365, 83987, 83983, 83969, 83939, 83933, 83921, 83911, 83903, 83891, 83873, 83869, 83857, 83843, 83833, 83813, 83791, 83777, 83773, 83761, 83737, 83719, 83717, 83701, 83689, 83663, 83653, 83641, 83639, 83621, 83617, 83609, 83597, 83591, 83579, 83563, 83561, 83557, 83537, 83497, 83477, 83471, 83459, 83449, 83443, 83437, 83431, 83423, 83417, 83407, 83401, 83399, 83389, 83383, 83357, 83341, 83339, 83311, 83299, 83273, 83269, 83267, 83257, 83243, 83233, 83231, 83227, 83221, 83219, 83207, 83203, 83177, 83137, 83117, 83101, 83093, 83089, 83077, 83071, 83063, 83059, 83047, 83023, 83009, 83003, 82997, 82981, 82963, 82939, 82913, 82903]
def indexHistory66 := indexTerms66 ++ indexHistory65
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint66 : ComputedShortHistoryIndex 14 12110 indexTerms66 indexState65 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState66 : HistoryIndex := indexCheckpoint66.val
theorem indexEq66 : shortHistoryIndex 14 12110 indexHistory66 = indexState66 :=
  indexCheckpoint66.index_eq indexEq65

def indexTerms67 : List ℕ := [85837, 85831, 85829, 85819, 85817, 85793, 85781, 85751, 85733, 85717, 85711, 85703, 85691, 85669, 85667, 85661, 85643, 85639, 85627, 85621, 85619, 85607, 85601, 85597, 85577, 85571, 85549, 85531, 85523, 85517, 85513, 85487, 85469, 85453, 85451, 85447, 85439, 85429, 85427, 85411, 85381, 85369, 85363, 85361, 85333, 85331, 85313, 85303, 85297, 85259, 85247, 85243, 85237, 85229, 85223, 85213, 85201, 85199, 85193, 85159, 85147, 85133, 85121, 85109, 85103, 85093, 85091, 85087, 85081, 85061, 85049, 85037, 85027, 85021, 85009, 84991, 84979, 84977, 84967, 84961, 84947, 84919, 84913, 84871, 84869, 84859, 84857, 84827, 84811, 84809, 84793, 84787, 84761, 84751, 84737, 84731, 84719, 84713, 84701, 84697, 84691, 84673, 184, 84659, 84653, 84649, 84631, 84629, 84589, 84559, 84551, 84533, 84523, 84521, 84509, 84503, 84499, 84481, 84467, 84463, 779, 84457, 84449, 84443, 84437, 84431, 84421, 84407]
def indexHistory67 := indexTerms67 ++ indexHistory66
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint67 : ComputedShortHistoryIndex 14 12110 indexTerms67 indexState66 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState67 : HistoryIndex := indexCheckpoint67.val
theorem indexEq67 : shortHistoryIndex 14 12110 indexHistory67 = indexState67 :=
  indexCheckpoint67.index_eq indexEq66

def indexTerms68 : List ℕ := [87317, 87313, 87299, 87293, 87281, 87277, 87257, 87253, 87251, 87223, 87221, 87211, 87187, 87181, 87179, 87151, 87149, 87133, 87121, 87119, 87107, 87103, 87083, 87071, 87049, 87041, 87037, 87013, 87011, 86993, 86981, 86969, 86959, 86951, 86939, 86929, 86927, 86923, 86869, 86861, 86857, 86851, 86843, 86837, 86813, 86783, 86771, 86767, 86753, 180, 86743, 86729, 86719, 86711, 86693, 86689, 86677, 86629, 86627, 86599, 86587, 86579, 86573, 86561, 86539, 86533, 86531, 86509, 86501, 86491, 86477, 86467, 86461, 86453, 86441, 86423, 86413, 86399, 86389, 86381, 86371, 86369, 86357, 86353, 86351, 86341, 86323, 86311, 86297, 86293, 86291, 86287, 86269, 86263, 86257, 86249, 86243, 86239, 86209, 86201, 86197, 86183, 86179, 86171, 86161, 86143, 86137, 86131, 86117, 86113, 86111, 86083, 86077, 86069, 86029, 86027, 86017, 86011, 85999, 85991, 85933, 85931, 85909, 85903, 85889, 85853, 85847, 85843]
def indexHistory68 := indexTerms68 ++ indexHistory67
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint68 : ComputedShortHistoryIndex 14 12110 indexTerms68 indexState67 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState68 : HistoryIndex := indexCheckpoint68.val
theorem indexEq68 : shortHistoryIndex 14 12110 indexHistory68 = indexState68 :=
  indexCheckpoint68.index_eq indexEq67

def indexTerms69 : List ℕ := [88819, 88817, 88813, 88811, 88807, 88801, 88799, 88793, 88789, 88771, 88747, 88741, 88729, 88721, 88681, 88667, 88663, 88661, 88657, 88651, 88643, 88609, 88607, 88591, 88589, 88547, 88523, 88513, 88499, 88493, 88471, 88469, 88463, 88427, 88423, 88411, 88397, 88379, 88339, 88337, 88327, 88321, 88301, 88289, 88261, 497, 88259, 88241, 88237, 88223, 88211, 88177, 88169, 88129, 671, 88117, 88093, 88079, 88069, 88037, 88019, 88007, 88003, 88001, 87991, 87977, 87973, 87961, 87959, 87943, 87931, 87917, 87911, 87887, 87881, 87877, 87869, 87853, 87833, 87811, 87803, 87797, 87793, 87767, 87751, 87743, 87739, 87721, 87719, 87701, 87697, 87691, 87683, 87679, 87671, 87649, 87643, 87641, 87631, 87629, 87623, 87613, 87589, 87587, 87583, 87559, 87557, 87553, 87547, 87541, 87539, 87523, 87517, 87511, 87509, 87491, 87481, 87473, 87443, 87433, 87427, 87421, 87407, 87403, 87383, 87359, 87337, 87323]
def indexHistory69 := indexTerms69 ++ indexHistory68
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint69 : ComputedShortHistoryIndex 14 12110 indexTerms69 indexState68 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState69 : HistoryIndex := indexCheckpoint69.val
theorem indexEq69 : shortHistoryIndex 14 12110 indexHistory69 = indexState69 :=
  indexCheckpoint69.index_eq indexEq68

def indexTerms70 : List ℕ := [90173, 90163, 90149, 90127, 90121, 90107, 90089, 90073, 90071, 90067, 90059, 90053, 90031, 90023, 90019, 90017, 90011, 90007, 90001, 89989, 89983, 89977, 89963, 89959, 89939, 89923, 89917, 89909, 89899, 89897, 89891, 89867, 89849, 89839, 89833, 89821, 89819, 89809, 89797, 89783, 89779, 89767, 89759, 89753, 89689, 89681, 89671, 89669, 89659, 89657, 89653, 89633, 89627, 89611, 89603, 89599, 89597, 89591, 89567, 89563, 89561, 89533, 89527, 89521, 89519, 89513, 89501, 89491, 89477, 89459, 89449, 89443, 89431, 89417, 89413, 89399, 89393, 89387, 89381, 89371, 89363, 89329, 89317, 89303, 89293, 89273, 89269, 89261, 89237, 89231, 89227, 89213, 89209, 89203, 89189, 89153, 89137, 89123, 89119, 89113, 89107, 89101, 89087, 89083, 89071, 89069, 89057, 89051, 89041, 89021, 89017, 89009, 89003, 88997, 88993, 88969, 88951, 88937, 186, 88919, 88903, 88897, 88883, 88873, 88867, 88861, 88853, 88843]
def indexHistory70 := indexTerms70 ++ indexHistory69
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint70 : ComputedShortHistoryIndex 14 12110 indexTerms70 indexState69 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState70 : HistoryIndex := indexCheckpoint70.val
theorem indexEq70 : shortHistoryIndex 14 12110 indexHistory70 = indexState70 :=
  indexCheckpoint70.index_eq indexEq69

def indexTerms71 : List ℕ := [91621, 91591, 91583, 91577, 91573, 91571, 91541, 91529, 91513, 91499, 91493, 91463, 91459, 91457, 91453, 91433, 91423, 91411, 91397, 91393, 91387, 91381, 91373, 91369, 91367, 91331, 91309, 91303, 91297, 91291, 91283, 767, 91253, 91249, 91243, 91237, 91229, 395, 91199, 91193, 91183, 91163, 91159, 91153, 91151, 91141, 91139, 91129, 91127, 91121, 91099, 91097, 91081, 91079, 91033, 91019, 91009, 188, 90997, 90989, 90977, 90971, 90947, 90931, 90917, 90911, 90907, 90901, 90887, 90863, 90847, 90841, 90833, 90823, 90821, 90803, 90793, 90787, 90749, 90731, 90709, 90703, 90697, 90679, 90677, 90659, 90647, 90641, 90631, 90619, 90617, 90599, 90583, 90547, 90533, 90529, 90527, 90523, 90511, 90499, 90481, 90473, 90469, 90439, 90437, 90407, 90403, 90401, 90397, 90379, 90373, 90371, 90359, 90353, 90313, 90289, 90281, 90271, 90263, 90247, 90239, 90227, 90217, 90203, 90199, 90197, 90191, 90187]
def indexHistory71 := indexTerms71 ++ indexHistory70
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint71 : ComputedShortHistoryIndex 14 12110 indexTerms71 indexState70 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState71 : HistoryIndex := indexCheckpoint71.val
theorem indexEq71 : shortHistoryIndex 14 12110 indexHistory71 = indexState71 :=
  indexCheckpoint71.index_eq indexEq70

def indexTerms72 : List ℕ := [92959, 92957, 92951, 92941, 92927, 92921, 92899, 92893, 92867, 92863, 92861, 92857, 92849, 92831, 92821, 92809, 92801, 92791, 92789, 92779, 92767, 92761, 92753, 92737, 92723, 92717, 92707, 92699, 92693, 92683, 92681, 92671, 92669, 92657, 92647, 92641, 92639, 92627, 92623, 92593, 92581, 92569, 92567, 92557, 92551, 92507, 92503, 92489, 92479, 92467, 92461, 92459, 92431, 92419, 92413, 92401, 92399, 92387, 92383, 92381, 92377, 92369, 92363, 92357, 92353, 92347, 92333, 92317, 92311, 92297, 92269, 92251, 92243, 92237, 92233, 92227, 92221, 92219, 92203, 92189, 92179, 92177, 92173, 92153, 92143, 92119, 92111, 92107, 92083, 92077, 92051, 92041, 92033, 92009, 92003, 91997, 91969, 91967, 91961, 91957, 91951, 91943, 91939, 91921, 91909, 91873, 91867, 91841, 91837, 91823, 91813, 901, 261, 91811, 91807, 91801, 91781, 91771, 91757, 91753, 91733, 91711, 91703, 91691, 91673, 1369, 91639, 91631]
def indexHistory72 := indexTerms72 ++ indexHistory71
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint72 : ComputedShortHistoryIndex 14 12110 indexTerms72 indexState71 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState72 : HistoryIndex := indexCheckpoint72.val
theorem indexEq72 : shortHistoryIndex 14 12110 indexHistory72 = indexState72 :=
  indexCheckpoint72.index_eq indexEq71

def indexTerms73 : List ℕ := [94439, 94433, 94427, 94421, 94399, 94397, 94379, 94351, 94349, 94343, 94331, 94327, 94321, 94309, 94307, 94291, 94273, 94261, 94253, 94229, 94219, 94207, 94201, 94169, 94153, 94151, 94121, 94117, 94111, 94109, 94099, 94079, 94063, 94057, 94049, 94033, 94009, 94007, 93997, 93983, 93979, 93971, 93967, 93949, 93941, 511, 93937, 93923, 93913, 93911, 93901, 93893, 93889, 93887, 93871, 93851, 93827, 93811, 93809, 93787, 93763, 93761, 93739, 93719, 93703, 93701, 93683, 93637, 93629, 93607, 93601, 93581, 93563, 93559, 93557, 93553, 93529, 93523, 93503, 93497, 93493, 93491, 93487, 93481, 93479, 93463, 93427, 93419, 93407, 93383, 93377, 93371, 93337, 93329, 93323, 93319, 93307, 93287, 93283, 93281, 93263, 93257, 93253, 93251, 93241, 93239, 93229, 93199, 93187, 93179, 93169, 93151, 93139, 93133, 93131, 93113, 93103, 93097, 194, 93089, 93083, 93077, 93059, 93053, 93047, 93001, 92993, 92987]
def indexHistory73 := indexTerms73 ++ indexHistory72
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint73 : ComputedShortHistoryIndex 14 12110 indexTerms73 indexState72 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState73 : HistoryIndex := indexCheckpoint73.val
theorem indexEq73 : shortHistoryIndex 14 12110 indexHistory73 = indexState73 :=
  indexCheckpoint73.index_eq indexEq72

def indexTerms74 : List ℕ := [95791, 95789, 95783, 95773, 95747, 95737, 95731, 95723, 989, 95717, 95713, 95707, 95701, 95651, 95633, 95629, 95621, 95617, 95603, 95597, 95581, 95569, 95561, 95549, 95539, 95531, 95527, 95507, 95483, 95479, 95471, 95467, 95461, 95443, 95441, 95429, 95419, 95413, 95401, 95393, 95383, 95369, 95339, 202, 95327, 95317, 95311, 95287, 95279, 95273, 95267, 95261, 95257, 95239, 95233, 95231, 95219, 95213, 95203, 95191, 95189, 95177, 95153, 95143, 95131, 95111, 95107, 95101, 95093, 95089, 95087, 95083, 95071, 95063, 95027, 95021, 95009, 95003, 94999, 94993, 94961, 94951, 94949, 94933, 94907, 94903, 94889, 94873, 94849, 94847, 94841, 94837, 94823, 94819, 94811, 94793, 94789, 94781, 94777, 94771, 94747, 94727, 94723, 94709, 94693, 94687, 94651, 94649, 94621, 94613, 94603, 255, 94597, 94583, 94573, 94561, 94559, 94547, 94543, 94541, 94531, 94529, 94513, 94483, 94477, 94463, 94447, 94441]
def indexHistory74 := indexTerms74 ++ indexHistory73
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint74 : ComputedShortHistoryIndex 14 12110 indexTerms74 indexState73 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState74 : HistoryIndex := indexCheckpoint74.val
theorem indexEq74 : shortHistoryIndex 14 12110 indexHistory74 = indexState74 :=
  indexCheckpoint74.index_eq indexEq73

def indexTerms75 : List ℕ := [96137, 96097, 96079, 96059, 96053, 96043, 96017, 96013, 96001, 95989, 95987, 95971, 95959, 95957, 95947, 95929, 95923, 95917, 95911, 95891, 95881, 95873, 95869, 95857, 95819, 95813, 95803, 95801]
def indexHistory75 := indexTerms75 ++ indexHistory74
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint75 : ComputedShortHistoryIndex 14 12110 indexTerms75 indexState74 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState75 : HistoryIndex := indexCheckpoint75.val
theorem indexEq75 : shortHistoryIndex 14 12110 indexHistory75 = indexState75 :=
  indexCheckpoint75.index_eq indexEq74

def indexedPrefix : List ℕ := indexHistory75
def verifiedIndex : HistoryIndex := indexState75
theorem verifiedIndex_eq : shortHistoryIndex 14 12110 indexedPrefix = verifiedIndex :=
  indexEq75

namespace A381616Certificate

open OMA.S_oeis_a381616

theorem LaneValid.prepend_used {depth limit u : ℕ} {history : List ℕ}
    {trees : LaneTrees} (valid : LaneValid depth limit history trees) (used : u ∈ history) :
    LaneValid depth limit (u :: history) trees := by
  refine ⟨valid.1, ?_, ?_⟩
  · intro lane i inside
    exact (valid.2.1 lane i inside).elim
      (fun old => Or.inl (List.mem_cons_of_mem _ old))
      (fun blocked => Or.inr (blocked.cons _))
  · intro lane i inside present
    exact valid.2.2 lane i inside ((List.mem_cons.mp present).elim (fun eq => eq ▸ used) id)

theorem LaneValid.not_eligible_below_heads {depth limit k : ℕ}
    {history : List ℕ} {trees : LaneTrees} {last : ℕ → ℕ}
    (valid : LaneValid depth limit history trees) (factors : LastFactors history last)
    (bound : k ≤ 2 ^ (depth + 1))
    (below : ∀ lane : ResidueLane, k < lane.value (trees.headIndex depth history.length last lane)) :
    ¬ Eligible history k := by
  intro candidate
  let lane := ResidueLane.ofCandidate k
  let i := lane.index k
  have represents : lane.value i = k := ResidueLane.value_index candidate.1
  have inside : i < 2 ^ depth := ResidueLane.index_lt_size candidate.1 bound
  have earlier : i < trees.headIndex depth history.length last lane := by
    by_contra! h
    exact (not_le_of_gt (below lane)) (represents ▸ lane.ordered h)
  have eligible : Eligible history (lane.value i) := represents ▸ candidate
  rcases before_laneFirst (valid.1 lane) lane.ordered inside earlier with due | ⟨seen, late⟩
  · rcases valid.2.1 lane i inside with used | blocked
    · exact eligible.2.1 used
    · exact blocked [] (by simpa only [List.nil_append] using due)
        (by simpa only [List.nil_append] using eligible)
  · exact lane.cutoff_blocked factors i seen late eligible

structure ShortReplayState where
  history : List ℕ
  queues : LaneTrees
  lastPositions : DeadlineTree
  primes : List ℕ

def ShortReplayState.Sound (depth limit primeBound n : ℕ) (state : ShortReplayState) : Prop :=
  state.history = build n ∧ 0 < n ∧
  LaneValid depth limit (shortHistory limit state.history) state.queues ∧
  LastFactors (shortHistory limit state.history) (lastAt (depth + 1) state.lastPositions) ∧
  PrimePool primeBound state.history state.primes ∧
  (∀ a ∈ state.history, limit < a → a.Prime)

def ShortReplayState.take (depth limit time m : ℕ) (factor : ℕ → List ℕ)
    (state : ShortReplayState) (primes : List ℕ) : ShortReplayState :=
  if m ≤ limit then
    let lane := ResidueLane.ofCandidate m
    let i := lane.index m
    ⟨m :: state.history, state.queues.set lane ((state.queues.get lane).set depth i limit),
      writeFactors (depth + 1) (time + 1) (factor m) state.lastPositions, primes⟩
  else { state with history := m :: state.history, primes := primes }

theorem ShortReplayState.take_sound {depth limit primeBound n m : ℕ} {factor : ℕ → List ℕ}
    {state : ShortReplayState} {primes : List ℕ}
    (sound : state.Sound depth limit primeBound n)
    (cap : limit ≤ 2 ^ (depth + 1))
    (positive : 0 < m) (largePrime : limit < m → m.Prime)
    (factors : m ≤ limit → Factors m (factor m))
    (greedy : build (n + 1) = m :: state.history)
    (pool : PrimePool primeBound (m :: state.history) primes) :
    (state.take depth limit n m factor primes).Sound depth limit primeBound (n + 1) := by
  obtain ⟨history, started, valid, lastValid, _, large⟩ := sound
  have large' : ∀ a ∈ m :: state.history, limit < a → a.Prime := by
    intro a ha above
    rcases List.mem_cons.mp ha with rfl | earlier
    · exact largePrime above
    · exact large a earlier above
  unfold take
  split
  · rename_i small
    let lane := ResidueLane.ofCandidate m
    let i := lane.index m
    have represents : lane.value i = m := ResidueLane.value_index positive
    have inside : i < 2 ^ depth := ResidueLane.index_lt_size positive (small.trans cap)
    refine ⟨greedy.symm, Nat.succ_pos _, ?_, ?_, pool, large'⟩
    · simpa only [shortHistory, List.map_cons, if_neg (not_lt_of_ge small), represents, lane, i]
        using valid.take lane inside
    · have factorBounds : ∀ q ∈ factor m, 0 < q ∧ q ≤ 2 ^ (depth + 1) := by
        intro q hq
        have prime := (factors small).2 q hq
        exact ⟨prime.pos,
          (Nat.le_of_dvd positive (((factors small).mem_iff prime).mp hq)).trans (small.trans cap)⟩
      have clock : (shortHistory limit state.history).length = n := by
        simpa [shortHistory, history] using build_length n
      have eq := funext (lastAt_writeFactors (position := n + 1) state.lastPositions factorBounds)
      change LastFactors (shortHistory limit (m :: state.history))
        (lastAt (depth + 1) (writeFactors (depth + 1) (n + 1) (factor m) state.lastPositions))
      rw [eq]
      have marked := lastFactors_mark lastValid (factors small)
      rw [clock] at marked
      simpa only [shortHistory, List.map_cons, if_neg (not_lt_of_ge small)] using marked
  · rename_i largeValue
    have one : 1 ∈ shortHistory limit state.history := by
      have original : 1 ∈ state.history := by
        rw [history]
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero started.ne'
        exact one_mem_build_succ k
      exact List.mem_map.mpr ⟨1, original, by split <;> rfl⟩
    refine ⟨greedy.symm, Nat.succ_pos _, ?_, ?_, pool, large'⟩
    · simpa only [shortHistory, List.map_cons, if_pos (lt_of_not_ge largeValue)]
        using valid.prepend_used one
    · have extended := (lastFactors_cons lastValid 1).congr_prime
        (b := lastAt (depth + 1) state.lastPositions) (fun p hp => by simp [hp.not_dvd_one])
      simpa only [shortHistory, List.map_cons, if_pos (lt_of_not_ge largeValue)] using extended


private theorem shortHistory_one {limit n : ℕ} (started : 0 < n) :
    1 ∈ shortHistory limit (build n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero started.ne'
  exact List.mem_map.mpr ⟨1, one_mem_build_succ k, by split <;> rfl⟩

private theorem ResidueLane.positive_value (lane : ResidueLane) (i : ℕ) :
    0 < lane.value i := by
  cases lane <;> simp [value]

private theorem ResidueLane.inside_of_value_le {lane : ResidueLane} {i depth : ℕ}
    (bounded : lane.value i ≤ 2 ^ (depth + 1)) : i < 2 ^ depth := by
  simpa only [ofCandidate_value, index_value] using
    (index_lt_size (lane.positive_value i) bounded)

def ShortReplayState.step (depth limit n : ℕ) (factor : ℕ → List ℕ)
    (state : ShortReplayState) : Option (Bool × ShortReplayState) :=
  match state.primes with
  | [] => none
  | p :: rest =>
    let last := lastAt (depth + 1) state.lastPositions
    let choice := state.queues.pick depth n last
    let lane := choice.1
    let i := choice.2
    let m := lane.value i
    if m < n ∧ m < p then
      match candidateBlocker last n m factor with
      | none => some (true, state.take depth limit n m factor state.primes)
      | some q =>
        let updated := (state.queues.get lane).set depth i (last q + m)
        some (false, { state with queues := state.queues.set lane updated })
    else some (true, state.take depth limit n p factor rest)

theorem ShortReplayState.step_sound {depth limit primeBound n : ℕ} {factor : ℕ → List ℕ}
    {state next : ShortReplayState} {taken : Bool} (sound : state.Sound depth limit primeBound n)
    (cap : limit ≤ 2 ^ (depth + 1)) (time : n < limit)
    (factorSpec : ∀ m, 0 < m → m ≤ limit → Factors m (factor m))
    (stepEq : state.step depth limit n factor = some (taken, next)) :
    next.Sound depth limit primeBound (if taken then n + 1 else n) := by
  have initialSound := sound
  obtain ⟨history, started, valid, lastValid, pool, large⟩ := sound
  have clock : (shortHistory limit state.history).length = n := by
    simpa [shortHistory, history] using build_length n
  let last := lastAt (depth + 1) state.lastPositions
  let choice := state.queues.pick depth n last
  let lane := choice.1
  let i := choice.2
  let m := lane.value i
  have spec := state.queues.pick_spec depth n last
  have head : i = state.queues.headIndex depth n last lane := spec.1
  have belowHeads {k : ℕ} (small : 2 ≤ k) (short : k < n) (earlier : k < m) :
      ¬ Eligible (build n) k := by
    rw [← history, ← eligible_shortHistory small (short.trans time).le large]
    exact valid.not_eligible_below_heads lastValid ((short.trans time).le.trans cap)
      (fun l => by rw [clock]; exact earlier.trans_le (spec.2 l))
  unfold ShortReplayState.step at stepEq
  cases current : state.primes with
  | nil => simp [current] at stepEq
  | cons p rest =>
    obtain ⟨prime, unused, least, restPool⟩ := (current ▸ pool).take
    have leastBuild : ∀ q : ℕ, q.Prime → q ∉ build n → p ≤ q := by
      simpa only [history] using least
    have primeEligible : Eligible (build n) p := unused_prime_eligible prime (history ▸ unused)
    simp only [current] at stepEq
    change (if m < n ∧ m < p then _ else _) = some (taken, next) at stepEq
    split at stepEq
    · rename_i smaller
      rw [← current] at stepEq
      have positive : 0 < m := lane.positive_value i
      have fits : m ≤ limit := (smaller.1.trans time).le
      have inside : i < 2 ^ depth := ResidueLane.inside_of_value_le (fits.trans cap)
      have unusedShort : m ∉ shortHistory limit state.history := by
        have h : state.queues.headIndex depth (shortHistory limit state.history).length last lane < 2 ^ depth := by
          rw [clock, ← head]
          exact inside
        simpa only [clock, ← head, m] using valid.unused (clock.symm ▸ time) lane h
      have two : 2 ≤ m := by
        by_contra! h
        have one : m = 1 := by omega
        exact unusedShort (one.symm ▸ (history.symm ▸ shortHistory_one (limit := limit) started))
      have factors := factorSpec m positive fits
      split at stepEq
      · rename_i ready
        cases stepEq
        have eligible : Eligible (build n) m := by
          rw [← history, ← eligible_shortHistory two fits large]
          apply eligible_of_no_blocker lastValid factors positive unusedShort
          rw [clock]
          exact candidateBlocker_none ready
        have composite : ¬ m.Prime := by
          intro h
          exact (not_le_of_gt smaller.2) (leastBuild m h eligible.2.1)
        have actual : build (n + 1) = m :: state.history := by
          rw [history]
          exact build_succ_of_small_composites started leastBuild eligible smaller.2.le
            (fun _ small earlier short _ => belowHeads small short earlier)
        exact take_sound initialSound cap positive (fun h => (not_lt_of_ge fits h).elim)
          (fun _ => factors) actual (pool.marked composite)
      · rename_i q blocked
        cases stepEq
        have proof : BlockedUntil (shortHistory limit state.history) m (last q + m) := by
          apply blocked_of_candidateBlocker lastValid factors
          rw [clock]
          exact blocked
        exact ⟨history, started, valid.defer lane inside unusedShort proof, lastValid, pool, large⟩
    · rename_i later
      cases stepEq
      have actual : build (n + 1) = p :: state.history := by
        rw [history]
        apply build_succ_of_small_composites started leastBuild primeEligible le_rfl
        intro k small earlier short _
        apply belowHeads small short
        omega
      exact take_sound initialSound cap prime.pos (fun _ => prime)
        (fun h => factorSpec _ prime.pos h) actual restPool


def ShortReplayState.run (depth limit : ℕ) (factor : ℕ → List ℕ) :
    ℕ → ℕ → ShortReplayState → ℕ × ShortReplayState
  | 0, n, state => (n, state)
  | fuel + 1, n, state =>
    if n < limit then
      match state.step depth limit n factor with
      | none => (n, state)
      | some (taken, next) => run depth limit factor fuel (if taken then n + 1 else n) next
    else (n, state)

theorem ShortReplayState.run_sound {depth limit bound : ℕ} {factor : ℕ → List ℕ}
    (cap : limit ≤ 2 ^ (depth + 1)) (factorSpec : ∀ m, 0 < m → m ≤ limit → Factors m (factor m))
    (fuel n : ℕ) (state : ShortReplayState) (sound : state.Sound depth limit bound n) :
    let result := state.run depth limit factor fuel n
    result.2.Sound depth limit bound result.1 := by
  induction fuel generalizing state n with
  | zero => exact sound
  | succ fuel ih =>
    simp only [run]
    split
    · rename_i ht
      split
      · exact sound
      · exact ih _ _ (step_sound sound cap ht factorSpec (by assumption))
    · exact sound


def ShortReplayState.initial (depth limit : ℕ) (primes : List ℕ) : ShortReplayState :=
  ⟨[1], LaneTrees.initial.set .coprimeToSix ((DeadlineTree.uniform 0).set depth 0 limit),
    .uniform 0, primes⟩

theorem ShortReplayState.initial_sound {depth limit bound : ℕ} {primes : List ℕ}
    (positive : 0 < limit) (pool : PrimePool bound [] primes) : (initial depth limit primes).Sound depth limit bound 1 := by
  have eligible : Eligible (build 0) 1 := by simp [Eligible, build]
  have first := build_succ_of_least eligible (fun k lower h => by have := h.1; omega)
  have short : shortHistory limit [1] = [1] := by simp [shortHistory]
  refine ⟨first.symm, by decide, ?_, ?_, pool.marked (by decide), ?_⟩
  · have take := (LaneValid.initial depth limit).take .coprimeToSix (i := 0) (by positivity)
    simpa only [initial, LaneTrees.initial, LaneTrees.get, ResidueLane.value,
      Nat.mul_zero, Nat.zero_mod, Nat.zero_add, short] using take
  · have zero := (A381616Certificate.initial_sound (depth + 1) limit).2.2
    have extended := (lastFactors_cons zero 1).congr_prime
      (b := lastAt (depth + 1) (.uniform 0)) (fun p hp => by
        simp [hp.not_dvd_one, ReplayState.initial])
    simpa only [initial, short, ReplayState.initial] using extended
  · intro a ha above
    have eq : a = 1 := by simpa [initial] using ha
    subst a
    omega


theorem verifyPrefix_remaining {bound : ℕ} {terms primes rest : List ℕ}
    {marks remaining : List (ℕ × ℕ)}
    (pool : PrimePool bound [] primes)
    (ordered : marks.Pairwise (fun a b => a.1 < b.1))
    (positive : ∀ entry ∈ marks, 0 < entry.1)
    (checked : verifyPrefix 0 terms marks primes = some (remaining, rest)) :
    PrimePool bound terms.reverse rest := by
  have cursor : MarkCursor (fun i => marks.lookup i) 0 marks :=
    ⟨ordered, positive, fun _ _ => rfl⟩
  simpa using (verifyPrefix_sound .empty pool cursor checked).2.1

def HistoryIndex.usedShort (depth limit : ℕ) (index : HistoryIndex) (m : ℕ) : Bool :=
  m == 1 || (decide (2 ≤ m ∧ m ≤ limit) && index.contains depth m)

theorem ShortReplayState.sound_of_saved_short {depth limit bound n : ℕ} {state : ShortReplayState}
    {index : HistoryIndex}
    (correct : state.history = build n) (started : 0 < n)
    (cap : limit ≤ 2 ^ (depth + 1))
    (positive : ∀ a ∈ state.history, 0 < a)
    (large : ∀ a ∈ state.history, limit < a → a.Prime)
    (pool : PrimePool bound state.history state.primes)
    (indexEq : shortHistoryIndex (depth + 1) limit state.history = index)
    (lastEq : state.lastPositions = index.lastPositions)
    (guards : ∀ lane, (state.queues.get lane).checkLeaves
      (fun i d => checkSavedDeadline (shortHistory limit state.history).length
        (index.usedShort (depth + 1) limit) (lastAt (depth + 1) state.lastPositions)
        Nat.primeFactorsList (lane.value i) d) depth 0 = true)
    (usedGuard : savedQueuesProtected depth limit (shortHistory limit state.history) state.queues = true) :
    state.Sound depth limit bound n := by
  have indexSound := shortHistoryIndex_sound cap positive
  rw [indexEq] at indexSound
  obtain ⟨_, lastValid, usedValid⟩ := indexSound
  have indexed : LastFactors (shortHistory limit state.history) (lastAt (depth + 1) state.lastPositions) :=
    lastEq.symm ▸ lastValid
  have used : ∀ m, index.usedShort (depth + 1) limit m = true → m ∈ shortHistory limit state.history := by
    intro m marked
    simp only [HistoryIndex.usedShort, Bool.or_eq_true, beq_iff_eq,
      Bool.and_eq_true, decide_eq_true_eq] at marked
    rcases marked with rfl | ⟨small, stored⟩
    · exact correct.symm ▸ shortHistory_one started
    · exact List.mem_map.mpr ⟨m, (usedValid m small.1 small.2).mp stored, if_neg (not_lt_of_ge small.2)⟩
  exact ⟨correct, started, LaneValid.of_saved used indexed (fun _ => factors_primeFactorsList)
    guards usedGuard, indexed, pool, large⟩

def ComputedShortCheckpoint (depth limit fuel : ℕ) (prior : ℕ × ShortReplayState) :=
  { next : ℕ × ShortReplayState //
      prior.2.run depth limit Nat.primeFactorsList fuel prior.1 = next }

theorem ComputedShortCheckpoint.sound {depth limit fuel bound : ℕ} {prior : ℕ × ShortReplayState}
    (checked : ComputedShortCheckpoint depth limit fuel prior)
    (cap : limit ≤ 2 ^ (depth + 1)) (sound : prior.2.Sound depth limit bound prior.1) :
    checked.val.2.Sound depth limit bound checked.val.1 := by
  have result := ShortReplayState.run_sound cap (fun _ positive _ => factors_primeFactorsList positive)
    fuel prior.1 prior.2 sound
  change (prior.2.run depth limit Nat.primeFactorsList fuel prior.1).2.Sound depth limit bound
    (prior.2.run depth limit Nat.primeFactorsList fuel prior.1).1 at result
  rw [checked.property] at result
  exact result

end A381616Certificate
namespace A381616Certificate

namespace Packed

private def sextet (c : Char) : Option ℕ :=
  let n := c.toNat
  if 65 ≤ n ∧ n ≤ 90 then some (n - 65)
  else if 97 ≤ n ∧ n ≤ 122 then some (n - 97 + 26)
  else if 48 ≤ n ∧ n ≤ 57 then some (n - 48 + 52)
  else if c = '+' then some 62
  else if c = '/' then some 63
  else none

private def base64Groups : List Char → List ℕ → Option (List ℕ)
  | [], bytes => some bytes.reverse
  | a :: b :: c :: d :: rest, bytes => do
    let x ← sextet a
    let y ← sextet b
    let first := x * 4 + y / 16
    if c = '=' then
      if d = '=' && rest.isEmpty && y % 16 == 0 then some (first :: bytes).reverse
      else none
    else
      let z ← sextet c
      let second := y % 16 * 16 + z / 4
      if d = '=' then
        if rest.isEmpty && z % 4 == 0 then some (second :: first :: bytes).reverse
        else none
      else
        let w ← sextet d
        let third := z % 4 * 64 + w
        base64Groups rest (third :: second :: first :: bytes)
  | _, _ => none

def base64 (s : String) : Option (List ℕ) :=
  base64Groups s.toList []

private inductive WordTrie where
  | empty
  | value (word : ℕ)
  | branch (left right : WordTrie)

private def WordTrie.put : ℕ → WordTrie → ℕ → ℕ → WordTrie
  | 0, _, _, word => .value word
  | depth + 1, tree, index, word =>
    let (left, right) := match tree with
      | .branch left right => (left, right)
      | _ => (.empty, .empty)
    if index % 2 == 0 then .branch (left.put depth (index / 2) word) right
    else .branch left (right.put depth (index / 2) word)

private def WordTrie.read : WordTrie → ℕ → ℕ
  | .empty, _ => 0
  | .value word, _ => word
  | .branch left right, index =>
    if index % 2 == 0 then left.read (index / 2) else right.read (index / 2)

/-- Finished 64-byte words in the trie, plus the partially written word. -/
private structure Buffer where
  size : ℕ := 0
  trie : WordTrie := .empty
  word : ℕ := 0
  reversed : List ℕ := []

private def Buffer.push (out : Buffer) (depth byte : ℕ) : Buffer :=
  let word := out.word * 256 + byte
  if out.size % 64 == 63 then
    ⟨out.size + 1, out.trie.put depth (out.size / 64) word, 0, byte :: out.reversed⟩
  else
    ⟨out.size + 1, out.trie, word, byte :: out.reversed⟩

private def Buffer.read (out : Buffer) (index : ℕ) : ℕ :=
  if index / 64 == out.size / 64 then
    out.word / (256 ^ (out.size % 64 - 1 - index % 64)) % 256
  else
    out.trie.read (index / 64) / (256 ^ (63 - index % 64)) % 256

private def literals (depth : ℕ) : ℕ → List ℕ → Buffer → Option (List ℕ × Buffer)
  | 0, input, out => some (input, out)
  | n + 1, byte :: input, out => literals depth n input (out.push depth byte)
  | _ + 1, [], _ => none

private def backwardCopy (depth distance : ℕ) : ℕ → Buffer → Buffer
  | 0, out => out
  | n + 1, out =>
    let byte := out.read (out.size - distance)
    backwardCopy depth distance n (out.push depth byte)

private def inflateSteps (depth : ℕ) : ℕ → List ℕ → Buffer → Option (List ℕ)
  | _, [], out => some out.reversed.reverse
  | 0, _ :: _, _ => none
  | fuel + 1, op :: input, out => do
    if op < 128 then
      if op == 0 then none
      else
        let (remaining, out) ← literals depth op input out
        inflateSteps depth fuel remaining out
    else
      match input with
      | lo :: hi :: remaining =>
        let distance := lo + 256 * hi
        if distance == 0 || out.size < distance then none
        else
          let out := backwardCopy depth distance (op - 128 + 4) out
          inflateSteps depth fuel remaining out
      | _ => none

def decode (s : String) : Option (List ℕ) := do
  let bytes ← base64 s
  let depth := Nat.log2 (bytes.length * 131 / 64) + 1
  inflateSteps depth bytes.length bytes {}

/-- The patch format needs at most three bytes per natural. -/
private def varintFrom (place : ℕ) : ℕ → List ℕ → Option (ℕ × List ℕ)
  | fuel + 1, byte :: rest =>
    if byte < 128 then some (byte * place, rest)
    else do
      let (tail, remaining) ← varintFrom (128 * place) fuel rest
      pure (byte % 128 * place + tail, remaining)
  | _, _ => none

private def varint := varintFrom 1 3

private def prependTerms : ℕ → List ℕ → List ℕ → Option (List ℕ × List ℕ)
  | 0, bytes, history => some (history, bytes)
  | n + 1, bytes, history => do
    let (value, rest) ← varint bytes
    prependTerms n rest (value :: history)

private def applyPoints (depth : ℕ) (valueAt : ℕ → ℕ → ℕ) :
    ℕ → ℕ → List ℕ → List ℕ → DeadlineTree → Option (DeadlineTree × List ℕ × List ℕ)
  | 0, _, keys, values, tree => some (tree, keys, values)
  | n + 1, base, keys, values, tree => do
    let (gap, keys) ← varint keys
    let (value, values) ← varint values
    let index := base + gap
    if index < 2 ^ depth then
      applyPoints depth valueAt n (index + 1) keys values
        (tree.set depth index (valueAt index value))
    else none

structure Cursor where
  history : List ℕ
  deadlineKeys : List ℕ
  deadlineValues : List ℕ
  lastKeys : List ℕ
  lastValues : List ℕ

def Cursor.decode (history deadlineKeys deadlineValues lastKeys lastValues : String) :
    Option Cursor := do
  pure ⟨← Packed.decode history, ← Packed.decode deadlineKeys, ← Packed.decode deadlineValues,
    ← Packed.decode lastKeys, ← Packed.decode lastValues⟩

def Cursor.apply (depth limit tick : ℕ) (state : ReplayState) (cursor : Cursor) :
    Option ((ℕ × ReplayState) × Cursor) := do
  let (termCount, terms) ← varint cursor.history
  let (history, terms) ← prependTerms termCount terms state.history
  let (deadlineCount, deadlineKeys) ← varint cursor.deadlineKeys
  let (deadlines, deadlineKeys, deadlineValues) ←
    applyPoints depth (fun index value => if value == 0 then limit else index + value)
      deadlineCount 0 deadlineKeys cursor.deadlineValues state.deadlines
  let (lastCount, lastKeys) ← varint cursor.lastKeys
  let (lastPositions, lastKeys, lastValues) ←
    applyPoints depth (fun _ value => tick + value)
      lastCount 0 lastKeys cursor.lastValues state.lastPositions
  pure ((tick + termCount, ⟨history, deadlines, lastPositions⟩),
    ⟨terms, deadlineKeys, deadlineValues, lastKeys, lastValues⟩)

/-- A patch is usable only if the independent verified runner agrees with its state. -/
def Cursor.check (depth limit fuel tick : ℕ) (state : ReplayState) (cursor : Cursor) : Bool :=
  match cursor.apply depth limit tick state with
  | none => false
  | some (result, _) => decide (state.run depth limit Nat.primeFactorsList fuel tick = result)

theorem Cursor.apply_sound {depth limit fuel tick nextTick : ℕ} {state next : ReplayState}
    {cursor rest : Cursor} (sound : state.Sound depth limit tick)
    (applied : cursor.apply depth limit tick state = some ((nextTick, next), rest))
    (checked : cursor.check depth limit fuel tick state = true) :
    next.Sound depth limit nextTick := by
  simp only [Cursor.check, applied, decide_eq_true_eq] at checked
  exact ReplayState.checkpoint (fun _ hm _ => factors_primeFactorsList hm) sound checked

end Packed

end A381616Certificate

namespace A381616Certificate

inductive SnapshotBlock where
  | absolute (depth packed : ℕ)
  | bounded (depth packed offset limit digitRadix : ℕ)

def SnapshotBlock.decode : SnapshotBlock → DeadlineTree
  | .absolute depth packed => DeadlineTree.snapshotBlock depth packed
  | .bounded depth packed offset limit digitRadix =>
    DeadlineTree.boundedSnapshotBlock depth packed offset limit digitRadix

/-- A saved subtree stays encoded until an operation needs its interior. -/
inductive PackedDeadlineTree where
  | plain (tree : DeadlineTree)
  | split (least : ℕ) (left right : PackedDeadlineTree)
  | block (encoded : SnapshotBlock) (least : ℕ) (minimum : encoded.decode.least = least)

namespace PackedDeadlineTree

def expand : PackedDeadlineTree → DeadlineTree
  | .plain tree => tree
  | .split minimum left right => .split minimum left.expand right.expand
  | .block encoded _ _ => encoded.decode

def least : PackedDeadlineTree → ℕ
  | .plain tree => tree.least
  | .split minimum _ _ => minimum
  | .block _ minimum _ => minimum

theorem least_expand (tree : PackedDeadlineTree) : tree.least = tree.expand.least := by
  cases tree with
  | plain => rfl
  | split => rfl
  | block _ _ minimum => exact minimum.symm

def lookup : ℕ → PackedDeadlineTree → ℕ → ℕ
  | depth, .plain tree, i => tree.lookup depth i
  | depth, .block encoded _ _, i => encoded.decode.lookup depth i
  | 0, .split minimum _ _, _ => minimum
  | depth + 1, .split _ left right, i =>
    if i < 2 ^ depth then left.lookup depth i else right.lookup depth (i - 2 ^ depth)

def first : ℕ → PackedDeadlineTree → ℕ → ℕ
  | depth, .plain tree, time => tree.first depth time
  | depth, .block encoded _ _, time => encoded.decode.first depth time
  | 0, .split minimum _ _, time => if minimum ≤ time then 0 else 1
  | depth + 1, .split _ left right, time =>
    if left.least ≤ time then left.first depth time else 2 ^ depth + right.first depth time

private def join (left right : PackedDeadlineTree) : PackedDeadlineTree :=
  .split (min left.least right.least) left right

def set : ℕ → PackedDeadlineTree → ℕ → ℕ → PackedDeadlineTree
  | depth, .plain tree, i, due => .plain (tree.set depth i due)
  | depth, .block encoded _ _, i, due =>
    .plain (encoded.decode.set depth i due)
  | 0, .split _ _ _, _, due => .plain (.uniform due)
  | depth + 1, .split _ left right, i, due =>
    if i < 2 ^ depth then join (left.set depth i due) right
    else join left (right.set depth (i - 2 ^ depth) due)

theorem lookup_expand (depth : ℕ) (tree : PackedDeadlineTree) (i : ℕ) :
    tree.lookup depth i = tree.expand.lookup depth i := by
  induction depth generalizing tree i with
  | zero => cases tree <;> rfl
  | succ depth ih =>
    cases tree with
    | plain => rfl
    | block => rfl
    | split => simp only [lookup, expand, DeadlineTree.lookup, ih]

theorem first_expand (depth : ℕ) (tree : PackedDeadlineTree) (time : ℕ) :
    tree.first depth time = tree.expand.first depth time := by
  induction depth generalizing tree with
  | zero => cases tree <;> rfl
  | succ depth ih =>
    cases tree with
    | plain => rfl
    | block => rfl
    | split => simp only [first, expand, DeadlineTree.first, least_expand, ih]

private theorem join_expand (left right : PackedDeadlineTree) :
    (join left right).expand = DeadlineTree.join left.expand right.expand := by
  simp only [join, expand, DeadlineTree.join, least_expand]

theorem set_expand (depth : ℕ) (tree : PackedDeadlineTree) (i due : ℕ) :
    (tree.set depth i due).expand = tree.expand.set depth i due := by
  induction depth generalizing tree i with
  | zero => cases tree <;> rfl
  | succ depth ih =>
    cases tree with
    | plain => rfl
    | block => rfl
    | split =>
      simp only [set, expand, DeadlineTree.set, DeadlineTree.children]
      split <;> rw [join_expand, ih]

/-- Check each saved block independently, using cached minima at joins. -/
def checkLeaves (check : ℕ → ℕ → Bool) : ℕ → ℕ → PackedDeadlineTree → Bool
  | depth, start, .plain tree => tree.checkLeaves check depth start
  | depth, start, .block encoded _ _ =>
      encoded.decode.checkLeaves check depth start
  | 0, _, .split _ _ _ => false
  | depth + 1, start, .split due left right =>
      due == min left.least right.least && left.checkLeaves check depth start &&
        right.checkLeaves check depth (start + 2 ^ depth)

theorem checkLeaves_expand (check : ℕ → ℕ → Bool) (depth start : ℕ)
    (tree : PackedDeadlineTree) :
    tree.checkLeaves check depth start = tree.expand.checkLeaves check depth start := by
  induction depth generalizing tree start with
  | zero => cases tree <;> rfl
  | succ depth ih =>
    cases tree with
    | plain => rfl
    | block => rfl
    | split => simp only [checkLeaves, expand, DeadlineTree.checkLeaves, least_expand, ih]

theorem checkLeaves_split {check : ℕ → ℕ → Bool} {depth start due : ℕ}
    {left right : PackedDeadlineTree}
    (minimum : due = min left.least right.least)
    (checkedLeft : left.checkLeaves check depth start = true)
    (checkedRight : right.checkLeaves check depth (start + 2 ^ depth) = true) :
    (PackedDeadlineTree.split due left right).checkLeaves check (depth + 1) start = true := by
  simp [checkLeaves, minimum, checkedLeft, checkedRight]

end PackedDeadlineTree

end A381616Certificate

namespace A381616Certificate

def PackedDeadlineTree.lastAt (depth : ℕ) (tree : PackedDeadlineTree) (p : ℕ) : ℕ :=
  if 0 < p ∧ p ≤ 2 ^ depth then tree.lookup depth (p - 1) else 0

theorem PackedDeadlineTree.lastAt_expand (depth : ℕ) (tree : PackedDeadlineTree) :
    tree.lastAt depth = A381616Certificate.lastAt depth tree.expand := by
  funext p
  simp only [PackedDeadlineTree.lastAt, A381616Certificate.lastAt, PackedDeadlineTree.lookup_expand]

def PackedDeadlineTree.mark (depth position : ℕ) : List ℕ → PackedDeadlineTree → PackedDeadlineTree
  | [], tree => tree
  | p :: ps, tree => mark depth position ps (tree.set depth (p - 1) position)

theorem PackedDeadlineTree.mark_expand (depth position : ℕ) (ps : List ℕ) (tree : PackedDeadlineTree) :
    (tree.mark depth position ps).expand = writeFactors depth position ps tree.expand := by
  induction ps generalizing tree with
  | nil => rfl
  | cons p ps ih => simp only [mark, writeFactors, ih, set_expand]

structure PackedLaneTrees where
  evens : PackedDeadlineTree
  oddMultiples : PackedDeadlineTree
  coprime : PackedDeadlineTree

def PackedLaneTrees.expand (trees : PackedLaneTrees) : LaneTrees :=
  ⟨trees.evens.expand, trees.oddMultiples.expand, trees.coprime.expand⟩

def PackedLaneTrees.get (trees : PackedLaneTrees) : ResidueLane → PackedDeadlineTree
  | .even => trees.evens
  | .oddMultipleOfThree => trees.oddMultiples
  | .coprimeToSix => trees.coprime

theorem PackedLaneTrees.get_expand (trees : PackedLaneTrees) (lane : ResidueLane) :
    (trees.get lane).expand = trees.expand.get lane := by
  cases lane <;> rfl

def PackedLaneTrees.set (trees : PackedLaneTrees) (lane : ResidueLane) (tree : PackedDeadlineTree) :
    PackedLaneTrees :=
  match lane with
  | .even => { trees with evens := tree }
  | .oddMultipleOfThree => { trees with oddMultiples := tree }
  | .coprimeToSix => { trees with coprime := tree }

theorem PackedLaneTrees.set_expand (trees : PackedLaneTrees) (lane : ResidueLane)
    (tree : PackedDeadlineTree) :
    (trees.set lane tree).expand = trees.expand.set lane tree.expand := by
  cases lane <;> rfl

def PackedLaneTrees.headIndex (trees : PackedLaneTrees) (depth time : ℕ) (last : ℕ → ℕ)
    (lane : ResidueLane) : ℕ :=
  let first := (trees.get lane).first depth time
  let pos := lane.lastPosition last
  if first < 2 ^ depth ∧ (pos = 0 ∨ pos + lane.value first ≤ time)
    then first
    else 2 ^ depth

theorem PackedLaneTrees.headIndex_expand (trees : PackedLaneTrees) (depth time : ℕ)
    (last : ℕ → ℕ) :
    trees.headIndex depth time last = trees.expand.headIndex depth time last := by
  funext lane
  simp only [headIndex, LaneTrees.headIndex, laneFirst, PackedDeadlineTree.first_expand, get_expand]

structure PackedLaneState where
  history : List ℕ
  queues : PackedLaneTrees
  lastPositions : PackedDeadlineTree

def PackedLaneState.expand (state : PackedLaneState) : LaneReplayState :=
  ⟨state.history, state.queues.expand, state.lastPositions.expand⟩

def PackedLaneState.step (depth limit : ℕ) (factor : ℕ → List ℕ) (time : ℕ)
    (state : PackedLaneState) : Option (Bool × PackedLaneState) :=
  let last := state.lastPositions.lastAt (depth + 1)
  let chosen := chooseLane (state.queues.headIndex depth time last)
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
        state.lastPositions.mark (depth + 1) (time + 1) (factor m)⟩)
  else none

theorem PackedLaneState.step_expand (depth limit : ℕ) (factor : ℕ → List ℕ) (time : ℕ)
    (state : PackedLaneState) :
    (state.step depth limit factor time).map (fun (taken, next) => (taken, next.expand)) =
      state.expand.step depth limit factor time := by
  unfold step LaneReplayState.step
  dsimp only [expand, LaneTrees.pick]
  simp only [PackedDeadlineTree.lastAt_expand, PackedLaneTrees.headIndex_expand]
  split
  · split
    · simp [PackedLaneTrees.set_expand, PackedDeadlineTree.set_expand, PackedLaneTrees.get_expand]
    · simp [PackedLaneTrees.set_expand, PackedDeadlineTree.set_expand,
        PackedLaneTrees.get_expand, PackedDeadlineTree.mark_expand]
  · rfl

def PackedLaneState.run (depth limit : ℕ) (factor : ℕ → List ℕ) :
    ℕ → ℕ → PackedLaneState → ℕ × PackedLaneState
  | 0, n, state => (n, state)
  | fuel + 1, n, state =>
    if n < limit then
      match state.step depth limit factor n with
      | none => (n, state)
      | some (taken, next) => run depth limit factor fuel (if taken then n + 1 else n) next
    else (n, state)

theorem PackedLaneState.run_expand (depth limit : ℕ) (factor : ℕ → List ℕ) (fuel n : ℕ)
    (state : PackedLaneState) :
    let result := state.run depth limit factor fuel n
    (result.1, result.2.expand) = state.expand.run depth limit factor fuel n := by
  induction fuel generalizing state n with
  | zero => rfl
  | succ fuel ih =>
    simp only [run, LaneReplayState.run]
    split
    · rw [← step_expand]
      cases state.step depth limit factor n with
      | none => rfl
      | some pair =>
        obtain ⟨taken, next⟩ := pair
        exact ih _ _
    · rfl

def ComputedPackedCheckpoint (depth limit fuel : ℕ) (prior : ℕ × PackedLaneState) :=
  { next : ℕ × PackedLaneState //
    prior.2.run depth limit Nat.primeFactorsList fuel prior.1 = next }

theorem ComputedPackedCheckpoint.sound {depth limit fuel : ℕ} {prior : ℕ × PackedLaneState}
    (checked : ComputedPackedCheckpoint depth limit fuel prior)
    (sound : prior.2.expand.Sound depth limit prior.1) :
    checked.val.2.expand.Sound depth limit checked.val.1 := by
  have refines := PackedLaneState.run_expand depth limit Nat.primeFactorsList fuel prior.1 prior.2
  have runs := LaneReplayState.run_sound (fun _ hm _ => factors_primeFactorsList hm)
    fuel prior.1 prior.2.expand sound
  rw [← refines, checked.property] at runs
  exact runs

end A381616Certificate

namespace A381616Certificate

structure PackedShortReplayState where
  added : List ℕ
  queues : PackedLaneTrees
  lastPositions : PackedDeadlineTree
  primes : List ℕ

def PackedShortReplayState.expand (state : PackedShortReplayState) (base : List ℕ) : ShortReplayState :=
  ⟨state.added ++ base, state.queues.expand, state.lastPositions.expand, state.primes⟩

def PackedShortReplayState.take (depth limit n m : ℕ) (factor : ℕ → List ℕ)
    (state : PackedShortReplayState) (primes : List ℕ) : PackedShortReplayState :=
  if m ≤ limit then
    let lane := ResidueLane.ofCandidate m
    let i := lane.index m
    ⟨m :: state.added, state.queues.set lane ((state.queues.get lane).set depth i limit),
      state.lastPositions.mark (depth + 1) (n + 1) (factor m), primes⟩
  else { state with added := m :: state.added, primes := primes }

theorem PackedShortReplayState.take_expand (depth limit n m : ℕ) (factor : ℕ → List ℕ)
    (state : PackedShortReplayState) (primes base : List ℕ) :
    (state.take depth limit n m factor primes).expand base =
      (state.expand base).take depth limit n m factor primes := by
  unfold take ShortReplayState.take
  split
  · simp [expand, PackedLaneTrees.set_expand, PackedLaneTrees.get_expand,
      PackedDeadlineTree.set_expand, PackedDeadlineTree.mark_expand]
  · rfl

def PackedShortReplayState.step (depth limit n : ℕ) (factor : ℕ → List ℕ)
    (state : PackedShortReplayState) : Option (Bool × PackedShortReplayState) :=
  match state.primes with
  | [] => none
  | p :: rest =>
    let last := state.lastPositions.lastAt (depth + 1)
    let choice := chooseLane (state.queues.headIndex depth n last)
    let lane := choice.1
    let i := choice.2
    let m := lane.value i
    if m < n ∧ m < p then
      match candidateBlocker last n m factor with
      | none => some (true, state.take depth limit n m factor state.primes)
      | some q =>
        let updated := (state.queues.get lane).set depth i (last q + m)
        some (false, { state with queues := state.queues.set lane updated })
    else some (true, state.take depth limit n p factor rest)

theorem PackedShortReplayState.step_expand (depth limit n : ℕ) (factor : ℕ → List ℕ)
    (state : PackedShortReplayState) (base : List ℕ) :
    (state.step depth limit n factor).map (fun (taken, next) => (taken, next.expand base)) =
      (state.expand base).step depth limit n factor := by
  have primes_eq : (state.expand base).primes = state.primes := rfl
  have queues_eq : (state.expand base).queues = state.queues.expand := rfl
  have last_eq : (state.expand base).lastPositions = state.lastPositions.expand := rfl
  unfold step ShortReplayState.step
  simp only [primes_eq, queues_eq, last_eq, LaneTrees.pick, PackedDeadlineTree.lastAt_expand,
    PackedLaneTrees.headIndex_expand]
  cases current : state.primes with
  | nil => rfl
  | cons p rest =>
    simp only [current]
    split
    · split
      · simp only [Option.map_some, take_expand]
      · simp [expand, PackedLaneTrees.set_expand, PackedLaneTrees.get_expand,
          PackedDeadlineTree.set_expand, current]
    · simp only [Option.map_some, take_expand]

def PackedShortReplayState.run (depth limit : ℕ) (factor : ℕ → List ℕ) :
    ℕ → ℕ → PackedShortReplayState → ℕ × PackedShortReplayState
  | 0, n, state => (n, state)
  | fuel + 1, n, state =>
    if n < limit then
      match state.step depth limit n factor with
      | none => (n, state)
      | some (taken, next) => run depth limit factor fuel (if taken then n + 1 else n) next
    else (n, state)

theorem PackedShortReplayState.run_expand (depth limit : ℕ) (factor : ℕ → List ℕ) (fuel n : ℕ)
    (state : PackedShortReplayState) (base : List ℕ) :
    let result := state.run depth limit factor fuel n
    (result.1, result.2.expand base) = (state.expand base).run depth limit factor fuel n := by
  induction fuel generalizing state n with
  | zero => rfl
  | succ fuel ih =>
    simp only [run, ShortReplayState.run]
    split
    · rw [← step_expand]
      cases state.step depth limit n factor with
      | none => rfl
      | some pair =>
        obtain ⟨taken, next⟩ := pair
        exact ih _ _
    · rfl

def ComputedPackedShortCheckpoint (depth limit fuel : ℕ) (prior : ℕ × PackedShortReplayState) :=
  { next : ℕ × PackedShortReplayState //
      prior.2.run depth limit Nat.primeFactorsList fuel prior.1 = next }

theorem ComputedPackedShortCheckpoint.sound {depth limit fuel bound : ℕ}
    {prior : ℕ × PackedShortReplayState}
    (checked : ComputedPackedShortCheckpoint depth limit fuel prior)
    (cap : limit ≤ 2 ^ (depth + 1))
    {base : List ℕ}
    (sound : (prior.2.expand base).Sound depth limit bound prior.1) :
    (checked.val.2.expand base).Sound depth limit bound checked.val.1 := by
  have refines := PackedShortReplayState.run_expand depth limit Nat.primeFactorsList fuel prior.1 prior.2 base
  have result := ShortReplayState.run_sound cap (fun _ positive _ => factors_primeFactorsList positive)
    fuel prior.1 (prior.2.expand base) sound
  rw [← refines, checked.property] at result
  exact result

end A381616Certificate

open A381616Certificate
def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331]
theorem smallPrimesEq : smallPrimes = initialPrimes 333 := by decide +kernel
theorem smallPrimesComplete (p : ℕ) : p ∈ smallPrimes ↔ p.Prime ∧ p ≤ 333 := by
  rw [smallPrimesEq]
  simpa using (initialPrimes_spec 333).2 p

def primeValues0 : List ℕ := unpackPrimeGaps 32 172 0 0x1188c320c6238c62214825082238822394220942629c4410c8218c85214831182318825304431846328c231946909862208861044418861284a41106218c83104a33882239422184631942310446304412846310c6128462388220888310c22184631044308c41104410822
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck0 : primeSegment smallPrimes 0 1024 = primeValues0 := by
  decide +kernel

def primeValues1 : List ℕ := unpackPrimeGaps 64 137 1024 0xa08a18810210620658240248618c28210210639020c28c08419218618828230a08460210650a18218408610e10810818418c20c30610210228c18210818408438a48818688608c10210608610248a306086184308186288282586188186102112182282286087
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck1 : primeSegment smallPrimes 1024 1024 = primeValues1 := by
  decide +kernel

def primeValues2 : List ℕ := unpackPrimeGaps 32 130 2048 0xcc411c44285c118c47314831948910c8311d0110c2629c44284a308883104431904129cc22202658c23110a96886430c4718cc310c2219c621846b098431904141041410626248508861404c5088261945
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck2 : primeSegment smallPrimes 2048 1024 = primeValues2 := by
  decide +kernel

def primeValues3 : List ℕ := unpackPrimeGaps 32 125 3072 0x261a06158c23188265a84608c411892411ca111ca148c472846b18c8520867104c818c8310ce5094c128c23104a33116110444428680a0250984608c4318c2e3044159044198433044d404aa1887
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck3 : primeSegment smallPrimes 3072 1024 = primeValues3 := by
  decide +kernel

def primeValues4 : List ℕ := unpackPrimeGaps 32 121 4096 0x63184c312486404a1188633882519062098a33986579c4608c411308910c293186518c231050918c881982c104433942918c43484c61a4a3214257906509423284a1284656242238c414183
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck4 : primeSegment smallPrimes 4096 1024 = primeValues4 := by
  decide +kernel

def primeValues5 : List ℕ := unpackPrimeGaps 64 116 5120 0x28228830a08a18638610621211419c38c11419008a08610608610c18818628811e18211418a20418e28210210609080a20418668418230409210219618210630210620618678438a38619008631810211230828810e19b
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck5 : primeSegment smallPrimes 5120 1024 = primeValues5 := by
  decide +kernel

def primeValues6 : List ℕ := unpackPrimeGaps 32 115 6144 0x22c2330d8531c4620cc21906310c250bc62220c118d041044a284a14058239461284a3304684988910c232844923ca41242b1b08518c611946418c65098a308c65490432082c2987
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck6 : primeSegment smallPrimes 6144 1024 = primeValues6 := by
  decide +kernel

def primeValues7 : List ℕ := unpackPrimeGaps 32 112 7168 0x62086760c65208233146758c287982610c861a44110ce630c6c13c2231c43388821904a1892711823188c12846220c6521423124234a06962428094c129de310c85184471949
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck7 : primeSegment smallPrimes 7168 1024 = primeValues7 := by
  decide +kernel

def primeValues8 : List ℕ := unpackPrimeGaps 64 114 8192 0x18430620c10638419218c60828608c40210609c08630a20419e19410230a08628230450448818610630618818420420640630210e28240829410228620c88638430218478228818a60c18e10210e106506102282291
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck8 : primeSegment smallPrimes 8192 1024 = primeValues8 := by
  decide +kernel

def primeValues9 : List ℕ := unpackPrimeGaps 64 112 9216 0x31230420610828219620418230a08658270288648828219018e10c30218c18430620c10630248610630258828240c18c08610630e90420630a38630618409608408a08628618e19618210e10848a08451008c185
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck9 : primeSegment smallPrimes 9216 1024 = primeValues9 := by
  decide +kernel

def primeValues10 : List ℕ := unpackPrimeGaps 64 108 10240 0x10620469050408a08a48c08450610c08a08a51828620640828270630219018218628680a20a48e18418c09211410618c20438618421621c09030230a38408450409c21630e18408a20a08c402108186103
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck10 : primeSegment smallPrimes 10240 1024 = primeValues10 := by
  decide +kernel

def primeValues11 : List ℕ := unpackPrimeGaps 64 107 11264 0x420628228231020688210819818408611809618211a11418a08a18c08618438618a50460608418818630610288c30240228811460c11410621c09621018608630450418e30c18a39009620418c308189
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck11 : primeSegment smallPrimes 11264 1024 = primeValues11 := by
  decide +kernel

def primeValues12 : List ℕ := unpackPrimeGaps 64 111 12288 0xc19820a20c28278418620420450630610678e18611808409210618818c48408610818490c30608c28829218e11220a18848c18618448608a30618840618230a18818610819018e10c20420a30211a10e196301
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck12 : primeSegment smallPrimes 12288 1024 = primeValues12 := by
  decide +kernel

def primeValues13 : List ℕ := unpackPrimeGaps 64 101 13312 0x409228c78219638a50438610691410228e19211208a09e11e08a20610248408439228258828848408658608a08c10210608a51018819018e28e40e28e30a20618629410630240e702184381
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck13 : primeSegment smallPrimes 13312 1024 = primeValues13 := by
  decide +kernel

def primeValues14 : List ℕ := unpackPrimeGaps 32 113 14336 0xa90946321425184624906548c67318a1194e3290623116713ce6188851b4622142821843220e22088318c4320c4741cc238c411b82e0886118c4741ca9304a3208821982958c5
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck14 : primeSegment smallPrimes 14336 1024 = primeValues14 := by
  decide +kernel

def primeValues15 : List ℕ := unpackPrimeGaps 64 106 15360 0x30608c286392706384482186604084a8231020618438408408461a18a48231638418618c08611290620618610e18630a084084b0420418c08408c28c19208c28828e40e11418628810c38c288184301
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck15 : primeSegment smallPrimes 15360 1024 = primeValues15 := by
  decide +kernel

def primeValues16 : List ℕ := unpackPrimeGaps 64 102 16384 0x20408419220a2061844860a248858210c08640858e18a20641818620408629218609050618419208c18421c30218c61810c18c68418248c10609008c30478618819229a18611808438618419b
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck16 : primeSegment smallPrimes 16384 1024 = primeValues16 := by
  decide +kernel

def primeValues17 : List ℕ := unpackPrimeGaps 32 108 17408 0x73092411cc640443305261052218c66214ca1942218564320250882e604621982928c2508cc5498c12a9011acc129103604c50bc472850118926514c308c63124663049
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck17 : primeSegment smallPrimes 17408 1024 = primeValues17 := by
  decide +kernel

def primeValues18 : List ℕ := unpackPrimeGaps 64 95 18432 0x620408408438c106086a0e28831018828c18c18211809219009288608611238648421618e31c08408c78a52418418e40818c30630a30829851818478c09008438a314106204181
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck18 : primeSegment smallPrimes 18432 1024 = primeValues18 := by
  decide +kernel

def primeValues19 : List ℕ := unpackPrimeGaps 64 107 19456 0x288229410818450a08418620611a29220c40231248610c30210e18610618c48830448608a38408c18a08c30a20658258620a09618c21038418230c28828228653418638618c18a08a606306186086181
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck19 : primeSegment smallPrimes 19456 1024 = primeValues19 := by
  decide +kernel

def primeValues20 : List ℕ := unpackPrimeGaps 64 101 20480 0x41821063a238c18418810278648408478621650629208420a18620611238631618270810210229209210c20a21210228819022809240230610210c30228e31258231030678c08628c302603
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck20 : primeSegment smallPrimes 20480 1024 = primeValues20 := by
  decide +kernel

def primeValues21 : List ℕ := unpackPrimeGaps 64 104 21504 0x29208c40618860c18a30248690430810210230c4a411230210638418c09008c18610c30218438a18639048621248c28810828248438430e18a18c08a38c48a30c09e10228228228818409c18210d
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck21 : primeSegment smallPrimes 21504 1024 = primeValues21 := by
  decide +kernel

def primeValues22 : List ℕ := unpackPrimeGaps 64 101 22528 0xa08658c60e31039270231218618a38408c29261218210840621030e48c18a20408430228218418829428248640e19818a08690611410621228230610828218c292204090086a02112182283
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck22 : primeSegment smallPrimes 22528 1024 = primeValues22 := by
  decide +kernel

def primeValues23 : List ℕ := unpackPrimeGaps 64 107 23552 0x1410e18a20a48811a11208619030608c58832478420a19419008a48e10c20408418620618a30638610c18830418e70c18228618818431808420630c40618818409678228608678408438610630e102105
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck23 : primeSegment smallPrimes 23552 1024 = primeValues23 := by
  decide +kernel

def primeValues24 : List ℕ := unpackPrimeGaps 64 93 24576 0x610241410ed0218610621030249218a206112302102a0818418829e18c08628650610638a39050409260a08610e29410229231220419430a18c38439060c18818631c20c491
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck24 : primeSegment smallPrimes 24576 1024 = primeValues24 := by
  decide +kernel

def primeValues25 : List ℕ := unpackPrimeGaps 32 100 25600 0x349849698442a8a61906520c6839489110c268825098a919c631948658c22221e6310471050649043098653a06908d6908d641186441ca718ca710cc61841
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck25 : primeSegment smallPrimes 25600 1024 = primeValues25 := by
  decide +kernel

def primeValues26 : List ℕ := unpackPrimeGaps 64 98 26624 0x40e19c09e28228249618258830611208a78660879008418c18c09c38632441208430e10618240c38648619618211419228228240230a18c20c486496182186102282186102316188183
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck26 : primeSegment smallPrimes 26624 1024 = primeValues26 := by
  decide +kernel

def primeValues27 : List ℕ := unpackPrimeGaps 64 108 27648 0x18210818c10608c10618c18230a08611410e19039020611208628690278a08a206102c0a20a48248c70c08a08a18c30650421210e4062061025824082a011410620610608c18610c086102120106090505
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck27 : primeSegment smallPrimes 27648 1024 = primeValues27 := by
  decide +kernel

def primeValues28 : List ℕ := unpackPrimeGaps 32 97 28672 0xc11ac82498c32082f189a92a8a320cc509422520831a0832a524314c1194c319c651846b61c4d1882223d2640c6622c822206a10ce24986158cc4194f
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck28 : primeSegment smallPrimes 28672 1024 = primeValues28 := by
  decide +kernel

def primeValues29 : List ℕ := unpackPrimeGaps 64 93 29696 0x610620c18a30618699048210e28c20c10258249211830259419210618e58228631230818a18c21608438610618609230c49009619831418490218610c38439039c086312195
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck29 : primeSegment smallPrimes 29696 1024 = primeValues29 := by
  decide +kernel

def primeValues30 : List ℕ := unpackPrimeGaps 128 100 30720 0x18082022c30a040c20310281890a0c5020214382022c2020890101041058a040c1810c3c182080c1010a0c2021a08181042418104104011e1408506183030e0c783062c20206284860a0428302140850c1018b081418f07
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck30 : primeSegment smallPrimes 30720 1024 = primeValues30 := by
  decide +kernel

def primeValues31 : List ℕ := unpackPrimeGaps 64 98 31744 0x78210638688638c28219020610609810260418630c60230628229410608610630e10230610290418e11428c08628e40258248a18620610219609218c288286c9020a38a09e486582487
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck31 : primeSegment smallPrimes 31744 1024 = primeValues31 := by
  decide +kernel

def primeValues32 : List ℕ := unpackPrimeGaps 64 107 32768 0x1210228608a48829880610818408430228218420640e10848a18828811e38418c39218408430230628c0a860c20420a09228278619020a09210c20628e18610c08c402190182592684182702108184203
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck32 : primeSegment smallPrimes 32768 1024 = primeValues32 := by
  decide +kernel

def primeValues33 : List ℕ := unpackPrimeGaps 64 97 33792 0x1a48408a20a21228620619009248610c08688619218228230430231228849630218a38a20628210e28618219638409c30c08a18c084f8448608c59e19410620c484488186582402305
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck33 : primeSegment smallPrimes 33792 1024 = primeValues33 := by
  decide +kernel

def primeValues34 : List ℕ := unpackPrimeGaps 64 92 34816 0x8658608468c186402d06d8e18409211a18408418c09078c08a38430620c48a38c10619428230a19819478c18420c30610828608c28609812a48230a50640e186582102583
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck34 : primeSegment smallPrimes 34816 1024 = primeValues34 := by
  decide +kernel

def primeValues35 : List ℕ := unpackPrimeGaps 64 100 35840 0x28e30c40210608c18c29220430620619228621620c10c20420a30211a10e18408a192b0629428258618819020630a30c21211a28e19608a38a18661410210818a18818c48a30c09228630b
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck35 : primeSegment smallPrimes 35840 1024 = primeValues35 := by
  decide +kernel

def primeValues36 : List ℕ := unpackPrimeGaps 64 98 36864 0x20a20641208c40289e48609c18818a38c40228608418c08a20c18418810651019238c48a18211209020409e11429419008a20a31440650a68420a48218a19219a10c08610630230a187
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck36 : primeSegment smallPrimes 36864 1024 = primeValues36 := by
  decide +kernel

def primeValues37 : List ℕ := unpackPrimeGaps 64 92 37888 0x31218628c18c48c21048228818a08420640609008c29208629808610eaa808610242640651210218438430620c58218c48420618a38478678e40621c384084504186b0a201
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck37 : primeSegment smallPrimes 37888 1024 = primeValues37 := by
  decide +kernel

def primeValues38 : List ℕ := unpackPrimeGaps 64 99 38912 0x1c38418818628608a08658830a20c40620a19820421c20431a30630a50a08612628811428c38a084210092184308a8a0861022882882920844863861841882a010248469018c194282105
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck38 : primeSegment smallPrimes 38912 1024 = primeValues38 := by
  decide +kernel

def primeValues39 : List ℕ := unpackPrimeGaps 64 91 39936 0xa18660638430e10218c18418c39020420c78a084d8229230620649030228c20618430c68408491a10623618660c10649410c20628258210c306198602192114184212401
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck39 : primeSegment smallPrimes 39936 1024 = primeValues39 := by
  decide +kernel

def primeValues40 : List ℕ := unpackPrimeGaps 64 103 40960 0x230a08418639020610621030219e1086062825882a018c28810638610608618439e18448218640c30e29e08c28219818a22248c18638a08418828230610240c18228e120114184210186494301
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck40 : primeSegment smallPrimes 40960 1024 = primeValues40 := by
  decide +kernel

def primeValues41 : List ℕ := unpackPrimeGaps 64 104 41984 0x38a30620a1881960a410630228860418e19020628828608420618a48609e58c18231860a20438610210620611808418630638a30621020628261230408c30418608a31221e30628229250408438f
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck41 : primeSegment smallPrimes 41984 1024 = primeValues41 := by
  decide +kernel

def primeValues42 : List ℕ := unpackPrimeGaps 64 88 43008 0x8611418438418228829458258ed081021021121a010651620a09018e10228630211e09848c19818a390204086f0a08658830a60e40630c48849038a684302312185
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck42 : primeSegment smallPrimes 43008 1024 = primeValues42 := by
  decide +kernel

def primeValues43 : List ℕ := unpackPrimeGaps 64 95 44032 0x2819410c20418e30a21018831020450a30830409230c48a08c11a18418828211e21038618408c30610621e12070608a386e8c08610210621c38408c28831c08610828c090306309
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck43 : primeSegment smallPrimes 44032 1024 = primeValues43 := by
  decide +kernel

def primeValues44 : List ℕ := unpackPrimeGaps 64 89 45056 0xc28258680a20c1841b219218a30818408498c10618e78a18e10621229238a0923043082941862aa18638a38c41208420a08a38421210c3a418a092582184182906405
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck44 : primeSegment smallPrimes 45056 1024 = primeValues44 := by
  decide +kernel

def primeValues45 : List ℕ := unpackPrimeGaps 64 91 46080 0x670218a61412460e48c30a18858228218490230611411430418240e18418e48a09018829a30420a30638610609c31278230a48219618229820a50c10229218621e10608b
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck45 : primeSegment smallPrimes 46080 1024 = primeValues45 := by
  decide +kernel

def primeValues46 : List ℕ := unpackPrimeGaps 64 98 47104 0x8a48c1985061a410818c10819018858c30e19228228630288211410228249608438a18e28828c19428618818610681228c08a48219228231620618418829239039270c084188184207
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck46 : primeSegment smallPrimes 47104 1024 = primeValues46 := by
  decide +kernel

def primeValues47 : List ℕ := unpackPrimeGaps 64 95 48128 0x1008420658c30e18408c2863024141a848630228229808420a30608c1841920b408430c09810848448858218611a18418218a38c60408a38c48c11808c48a30c212604188406683
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck47 : primeSegment smallPrimes 48128 1024 = primeValues47 := by
  decide +kernel

def primeValues48 : List ℕ := unpackPrimeGaps 64 101 49152 0x619008610828818a21008438a09618288e10228609c38648a30830418c08468a18231039030211818638a1a628228608661210e10848430609009608460609829209021e304182190182305
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck48 : primeSegment smallPrimes 49152 1024 = primeValues48 := by
  decide +kernel

def primeValues49 : List ℕ := unpackPrimeGaps 64 87 50176 0x211830638409698a08c10c78811208c19618e40248628828632030418e31241831411470608419e08610c38a1a409248619810638448810829410e28278418e781
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck49 : primeSegment smallPrimes 50176 1024 = primeValues49 := by
  decide +kernel

def primeValues50 : List ℕ := unpackPrimeGaps 32 100 51200 0xb30c223946a1a5660946c1992710564320641ac2519ca129c654852e08d6410ce628d2320cc2398c910c88184663142310c231b166088265a84a1a02531c3
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck50 : primeSegment smallPrimes 51200 1024 = primeValues50 := by
  decide +kernel

def primeValues51 : List ℕ := unpackPrimeGaps 64 93 52224 0x609e10840228c09230430810228848478e11220610618e49008c18448259410660e30a38618a08c19219c20449a10810620a08c30628c80452a1082860a820c28258818430d
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck51 : primeSegment smallPrimes 52224 1024 = primeValues51 := by
  decide +kernel

def primeValues52 : List ℕ := unpackPrimeGaps 64 88 53248 0x4a260c38430c18c50a21828c60228819c20c30419208610650421230658818439c30248631810e18418618230409648259411868c11220419411219a10e29208a093
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck52 : primeSegment smallPrimes 53248 1024 = primeValues52 := by
  decide +kernel

def primeValues53 : List ℕ := unpackPrimeGaps 64 96 54272 0x80a18e28210619e21050a20660630418270c21210638a21608a68421248478c20619060620478619440218641208438430609210e10211850619008610609818418e408108486285
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck53 : primeSegment smallPrimes 54272 1024 = primeValues53 := by
  decide +kernel

def primeValues54 : List ℕ := unpackPrimeGaps 64 95 55296 0xc78210e28270229220449220a30218619c30278618a51240210648210849618620610210620619878c10638628818409618228228638a80631228e48c40270c488588102102491
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck54 : primeSegment smallPrimes 55296 1024 = primeValues54 := by
  decide +kernel

def primeValues55 : List ℕ := unpackPrimeGaps 64 103 56320 0x270e10c08a20a48248a08c18a38610830c28830438c18498610650618a30608a08c10249039018810260418650a19208a38628811a11230219668a08420a18230a08418e28618e40828620a68d
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck55 : primeSegment smallPrimes 56320 1024 = primeValues55 := by
  decide +kernel

def primeValues56 : List ℕ := unpackPrimeGaps 64 94 57344 0x11a40812670618230610818448240211248229a18610818c10e58e11a11419009258618829418a08418858e18420610c20a30e10812420640c09c09828650a78e40818a192083
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck56 : primeSegment smallPrimes 57344 1024 = primeValues56 := by
  decide +kernel

def primeValues57 : List ℕ := unpackPrimeGaps 64 95 58368 0xa20a086288d0829410630228228e40828848418638a18818a09618228230630c114190204086108eaa09020640819030618848469228258619218669e11808a08c28620a08c281
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck57 : primeSegment smallPrimes 58368 1024 = primeValues57 := by
  decide +kernel

def primeValues58 : List ℕ := unpackPrimeGaps 64 91 59392 0x1038a50a18639811230219c188a0218c28619410228218690420c10e48a38658888841e60c18c21218438640819608610858218419e386112684318084386102582288181
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck58 : primeSegment smallPrimes 59392 1024 = primeValues58 := by
  decide +kernel

def primeValues59 : List ℕ := unpackPrimeGaps 64 85 60416 0x819609018e1060a218858858832a40228c216222188304506a0828638408430228248a98a48e18a08450418840e29208a08a18818610633230630c12420640b
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck59 : primeSegment smallPrimes 60416 1024 = primeValues59 := by
  decide +kernel

def primeValues60 : List ℕ := unpackPrimeGaps 64 91 61440 0x241904a011410c204098a0e18618a09270210608a51228e1062161883041823063101927882921921a060658618e40620628620618438419458218611820438610c086581
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck60 : primeSegment smallPrimes 61440 1024 = primeValues60 := by
  decide +kernel

def primeValues61 : List ℕ := unpackPrimeGaps 64 93 62464 0xe18450448228c18230a18818a18e10231211e19e30249e48438a19218621c0a808408a09e28219219810829821229230828c21638460638618a38618a48e28668610e184183
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck61 : primeSegment smallPrimes 62464 1024 = primeValues61 := by
  decide +kernel

def primeValues62 : List ℕ := unpackPrimeGaps 64 90 63488 0x286782306784488a0621009210888620670240e10270e48a38468438618a51c51018698610c09038610630831218a20a18618248420a09230610608a08a492206196185
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck62 : primeSegment smallPrimes 63488 1024 = primeValues62 := by
  decide +kernel

def primeValues63 : List ℕ := unpackPrimeGaps 64 89 64512 0x259278228e10618e30a38468439019208a49a29410608450630610828229220a50409020671238a18248a30219212019228249078840e30409c18620420a30228ea01
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck63 : primeSegment smallPrimes 64512 1024 = primeValues63 := by
  decide +kernel

def primeValues64 : List ℕ := unpackPrimeGaps 64 94 65536 0x30810638a21810621248a50610c08c1069085a049e30610861c08438630450610890a09218658219648e40810218449431078228210618230a50610e10c20a306090186204081
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck64 : primeSegment smallPrimes 65536 1024 = primeValues64 := by
  decide +kernel

def primeValues65 : List ℕ := unpackPrimeGaps 64 98 66560 0x8a20c28620c30610811818e10218a08a21650612049008a39030210258218c30430228849818c10818a31268438a08430811e18638a08a50c30670c08a18c20c10e78a38c408190089
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck65 : primeSegment smallPrimes 66560 1024 = primeValues65 := by
  decide +kernel

def primeValues66 : List ℕ := unpackPrimeGaps 64 86 67584 0x40e60420a3862821861180841a629251649e09258c20610290a38670230c40c18c49e18830610e10608468a21038a38a30630618e10218a20a38a51c50c306305
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck66 : primeSegment smallPrimes 67584 1024 = primeValues66 := by
  decide +kernel

def primeValues67 : List ℕ := unpackPrimeGaps 64 86 68608 0x7a44a808408a20610648811808c18421e11413210228818c48610270c0864082a418678228828879050a20610218a090a8219638611218621008c30438a506583
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck67 : primeSegment smallPrimes 68608 1024 = primeValues67 := by
  decide +kernel

def primeValues68 : List ℕ := unpackPrimeGaps 64 93 69632 0xc18231218a09630858630219608630a19e30219660620430849620420640609008438640240210631430628c50a18210681228248c59208a38408631e30409609c306390215
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck68 : primeSegment smallPrimes 69632 1024 = primeValues68 := by
  decide +kernel

def primeValues69 : List ℕ := unpackPrimeGaps 64 96 70656 0x2103a411818c08c29850418248a18828608c28260418618218408a60660210830461250418818438a78830a51030c08628228c18231008630a30228e10609278a39060c216504181
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck69 : primeSegment smallPrimes 70656 1024 = primeValues69 := by
  decide +kernel

def primeValues70 : List ℕ := unpackPrimeGaps 64 95 71680 0xc28608a30211418491220439e18430c08678a98430e30460650a1824025821022a610219678608a08c11418430c50618430840621020a30608c18c18640c09231051618210818d
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck70 : primeSegment smallPrimes 71680 1024 = primeValues70 := by
  decide +kernel

def primeValues71 : List ℕ := unpackPrimeGaps 64 91 72704 0x630a18c08658819810228818c28819218688618c19430478828608a50448630e4901b022820619e31009210248610c50438610c1883041881063022a4194784606188303
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck71 : primeSegment smallPrimes 72704 1024 = primeValues71 := by
  decide +kernel

def primeValues72 : List ℕ := unpackPrimeGaps 64 90 73728 0x40228210620c89e30230a38618a50418c09249210858609c08438611e18638418859a30a18210830a18228631e08640650450611268c28812028e18a20a09812430e197
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck72 : primeSegment smallPrimes 73728 1024 = primeValues72 := by
  decide +kernel

def primeValues73 : List ℕ := unpackPrimeGaps 64 94 74752 0x19830a30210e18450630c28219c18638430218618a218a8660408a08c28e18a20641230840e30418609030c08631061a1261083040b448810650618438420438c10661220a087
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck73 : primeSegment smallPrimes 74752 1024 = primeValues73 := by
  decide +kernel

def primeValues74 : List ℕ := unpackPrimeGaps 64 85 75776 0x418e11441448619009260419249208448810e18628859209240828260a78e1960861063121ac102292194108282a0870210608610c68419278e414318106185
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck74 : primeSegment smallPrimes 75776 1024 = primeValues74 := by
  decide +kernel

def primeValues75 : List ℕ := unpackPrimeGaps 64 99 76800 0xc10e28c38430810608c28219630650419410e10618608640620448228219840c0a218828810840668c28210230610260c29410e30490830c58630618e31c08c19818660a09828608a481
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck75 : primeSegment smallPrimes 76800 1024 = primeValues75 := by
  decide +kernel

def primeValues76 : List ℕ := unpackPrimeGaps 64 84 77824 0x40e186184182a9020628698419440e28618240c09618230a20c70229a89419818419219248811a28230618419209051650a20a38a21018849211e19a10e28f
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck76 : primeSegment smallPrimes 77824 1024 = primeValues76 := by
  decide +kernel

def primeValues77 : List ℕ := unpackPrimeGaps 64 91 78848 0x638408c18610229820ce8210211231808418810830a48228c1a631e48610c30210e30a20c10e28848418e48a09c206196182108196210614108a8a0a430a488102294105
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck77 : primeSegment smallPrimes 78848 1024 = primeValues77 := by
  decide +kernel

def primeValues78 : List ℕ := unpackPrimeGaps 64 91 79872 0xe40230a18e18409030229830e10210608c19608628812029428e58240258249651219018c30858818a30c18228c09038418e10219e11e19431258228818660480408c401
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck78 : primeSegment smallPrimes 79872 1024 = primeValues78 := by
  decide +kernel

def primeValues79 : List ℕ := unpackPrimeGaps 64 94 80896 0x48240e40621649a10830c29410230c184482288288a86106084386288b86492308702306106318206282a8629410240828668c48438619608408a20408430c68a504186182301
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck79 : primeSegment smallPrimes 80896 1024 = primeValues79 := by
  decide +kernel

def primeValues80 : List ℕ := unpackPrimeGaps 64 94 81920 0x68a3021a429808c1861921027021025aa19238610829410608a48258818610c0861a470638c2822a019630650418810228e10630828c08ae0640c08628810211e08438a186089
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck80 : primeSegment smallPrimes 81920 1024 = primeValues80 := by
  decide +kernel

def primeValues81 : List ℕ := unpackPrimeGaps 64 84 82944 0x18c28831210c38a51638431848240c68a30248420c18c402114a1418c28618620628608a19a40270c68408a38a0841823046a8510204306204318386190493
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck81 : primeSegment smallPrimes 82944 1024 = primeValues81 := by
  decide +kernel

def primeValues82 : List ℕ := unpackPrimeGaps 64 90 83968 0x30228639c1aa08a09e40240668a3863063041923861120a878848a08c18448e10620618628e18a08c70270210622440828608a308282414186106816182186786604381
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck82 : primeSegment smallPrimes 83968 1024 = primeValues82 := by
  decide +kernel

def primeValues83 : List ℕ := unpackPrimeGaps 64 86 84992 0x308e825863a418418608a09831e49018831608648430608c18450659220611a49008420a09078c18270248a1a630418818a3021a230e30c18a08419430c286311
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck83 : primeSegment smallPrimes 84992 1024 = primeValues83 := by
  decide +kernel

def primeValues84 : List ℕ := unpackPrimeGaps 64 90 86016 0x60248c30a20c28213620418819878c10e28e28848433009c30818c58609620a38a18831228e28828230408a48c38408448618818478810e10829218638409c188a02281
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck84 : primeSegment smallPrimes 86016 1024 = primeValues84 := by
  decide +kernel

def primeValues85 : List ℕ := unpackPrimeGaps 32 95 87040 0x4984129c460a0c71b0622214b20c4d410490a4432088b184a1195811302218c2818c29291e518ce253167188e3309420b82560c2e0a0c1309465901
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck85 : primeSegment smallPrimes 87040 1024 = primeValues85 := by
  decide +kernel

def primeValues86 : List ℕ := unpackPrimeGaps 64 82 88064 0x10c08c18a50420618461239240638a18620a602102106086112606308a0e1021062220900aa60a3865821a410c392a0228650c70248438c888a0c60e285
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck86 : primeSegment smallPrimes 88064 1024 = primeValues86 := by
  decide +kernel

def primeValues87 : List ℕ := unpackPrimeGaps 128 97 89088 0x1220082080c584040418206181830e085080610281063048506180850c1c106080d0040a0428104281880808083180808e060c0830c143890a0c307041c18306142110c1c28a0410603041c1030e48407040c1830d
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck87 : primeSegment smallPrimes 89088 1024 = primeValues87 := by
  decide +kernel

def primeValues88 : List ℕ := unpackPrimeGaps 64 85 90112 0x21960900ae38a30830661038610639840620a09228699258619209230628c09242438408430c48811e09e102112182306a1820a21020c28e10218438a396189
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck88 : primeSegment smallPrimes 90112 1024 = primeValues88 := by
  decide +kernel

def primeValues89 : List ℕ := unpackPrimeGaps 64 87 91136 0xa60811819a28860619c08610620448c90668438a08419428e11458831288829e20610278c40e19e10211428c3841862040a458618621e10618878629410608a083
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck89 : primeSegment smallPrimes 91136 1024 = primeValues89 := by
  decide +kernel

def primeValues90 : List ℕ := unpackPrimeGaps 64 101 92160 0xa48c18248a1881864861ae20670218a38658668408421228c20a08a30621038628818a08a08c28608c11e30c08a1ac10e28c18270c18c08c10210818610639018e71220610618240e28210d
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck90 : primeSegment smallPrimes 92160 1024 = primeValues90 := by
  decide +kernel

def primeValues91 : List ℕ := unpackPrimeGaps 64 87 93184 0x681009e10608a51018841808a38420448810e2822881024146100966025944024ae21619448408460650610210609090831818688818431410248610228229e303
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck91 : primeSegment smallPrimes 93184 1024 = primeValues91 := by
  decide +kernel

def primeValues92 : List ℕ := unpackPrimeGaps 64 93 94208 0xc18a30231828c50418810210c22418c1841a028241a10e41808610e1084842041985043901a409c20a18e28c08c10228241e18e40608618658249c08630418c09048c21828b
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck92 : primeSegment smallPrimes 94208 1024 = primeValues92 := by
  decide +kernel

def primeValues93 : List ℕ := unpackPrimeGaps 64 91 95232 0xa08a31208c28832849418a68430c09030229218619428810c98628228218a68a188184186c9210810e19030830a20451810810648230a18c20a39e30a198206186112181
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck93 : primeSegment smallPrimes 95232 1024 = primeValues93 := by
  decide +kernel

def primeValues94 : List ℕ := unpackPrimeGaps 64 86 96256 0x48a49a28608a08660a39622248e10210828638659410e90611410258228828618828219c19a1064aa30219811a29410620a20418830c49861018219e108306103
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck94 : primeSegment smallPrimes 96256 1024 = primeValues94 := by
  decide +kernel

def primeValues95 : List ℕ := unpackPrimeGaps 64 82 97280 0x9c30660620672438659460a19818258e18648c10890420a08a08408c41808a1aa4983960a410260408628810260c28290418c30668a1821840a8602483
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck95 : primeSegment smallPrimes 97280 1024 = primeValues95 := by
  decide +kernel

def primeValues96 : List ℕ := unpackPrimeGaps 64 94 98304 0x70c48218a20a80a21828210230a18e18468c48610e18c48a18828240228210638409231c08658690608c10259419608c19860a09228e31030618818a38a20448228859410210d
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck96 : primeSegment smallPrimes 98304 1024 = primeValues96 := by
  decide +kernel

def primeValues97 : List ℕ := unpackPrimeGaps 64 85 99328 0xa51018c20479818e10639009650688c20661030248a80640650418c50610618840650670c08610248a30649430468418810858211a292788588106386112093
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck97 : primeSegment smallPrimes 99328 1024 = primeValues97 := by
  decide +kernel

def primeValues98 : List ℕ := unpackPrimeGaps 64 90 100352 0x10c18829e1860861ae30210638a30228858210211221231818c28c198386184386d8648630a08c49618878419411470811280a08a38408628828e28c78620a08c402105
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck98 : primeSegment smallPrimes 100352 1024 = primeValues98 := by
  decide +kernel

def primeValues99 : List ℕ := unpackPrimeGaps 64 97 101376 0x1e21620c4021a218228810c38408629430a48e10258218a09030810630230a38648a20468c18419808468a21258218438448831228c39020448831810210e28230618a494288310181
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck99 : primeSegment smallPrimes 101376 1024 = primeValues99 := by
  decide +kernel

def primeValues100 : List ℕ := unpackPrimeGaps 64 81 102400 0x230a18211e21038c402d063a218679260608420a0921a419240e58240278418c48c48e118182f1608418e18480438660420420629410241428e118087
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck100 : primeSegment smallPrimes 102400 1024 = primeValues100 := by
  decide +kernel

def primeValues101 : List ℕ := unpackPrimeGaps 64 85 103424 0x1218a08c59410c08c28698418261810630c09810619209c18638c30618408a08a08432018a39660211808a392b9410c18c30621819620610618811449c30e19b
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck101 : primeSegment smallPrimes 103424 1024 = primeValues101 := by
  decide +kernel

def primeValues102 : List ℕ := unpackPrimeGaps 64 91 104448 0x1231e18420a18618248418812a20628230a09031a19819e29a88620450c40c18639019430a48248460230a18c09038618610620a08448831068439228218628e58c18230b
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck102 : primeSegment smallPrimes 104448 1024 = primeValues102 := by
  decide +kernel

def primeValues103 : List ℕ := unpackPrimeGaps 64 89 105472 0x2208a20628638648610621228230418630210c4980841920864a218230643608c19038618438a39018840c22233008629219a288286384786186986408102288184213
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck103 : primeSegment smallPrimes 105472 1024 = primeValues103 := by
  decide +kernel

def primeValues104 : List ℕ := unpackPrimeGaps 128 85 106496 0x244187041100a06082080e3c18212104090808386221c1090214303021810a0c383880208206101c10d0608181063c5870404583020820606241030c1818104103050604718020818f05
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck104 : primeSegment smallPrimes 106496 1024 = primeValues104 := by
  decide +kernel

def primeValues105 : List ℕ := unpackPrimeGaps 64 88 107520 0x20430e102882112488316092304a8810240840e28618828210849620448248a49410e28210848a50a38450640818a38408a90e10c38658210e1864181943061124ab
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck105 : primeSegment smallPrimes 107520 1024 = primeValues105 := by
  decide +kernel

def primeValues106 : List ℕ := unpackPrimeGaps 64 92 108544 0x50611208a68a09008a20a68610830419a28828648c39848a09c08a30608630a20660a38c60c29410608a08438618a3861021081a419210609620a30c48279c1861ac40e109
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck106 : primeSegment smallPrimes 108544 1024 = primeValues106 := by
  decide +kernel

def primeValues107 : List ℕ := unpackPrimeGaps 64 83 109568 0x620408418e28660228c09248418cf1440229428810828e10c99680a90e18420c40679a48648628618828e28210228228c38498a504b0a09648228c20610b
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck107 : primeSegment smallPrimes 109568 1024 = primeValues107 := by
  decide +kernel

def primeValues108 : List ℕ := unpackPrimeGaps 64 45 110592 0x6326106302a0c21210818610210829209039c08619e19211209279e106306386185
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck108 : primeSegment smallPrimes 110592 518 = primeValues108 := by
  decide +kernel

def primeBlocks108 : List (ℕ × List ℕ) := (518, primeValues108) :: []
theorem primeCertificate108 : PrimeChunks smallPrimes 110592 primeBlocks108 :=
  ⟨primeCheck108, trivial⟩

def primeBlocks107 : List (ℕ × List ℕ) := (1024, primeValues107) :: primeBlocks108
theorem primeCertificate107 : PrimeChunks smallPrimes 109568 primeBlocks107 :=
  ⟨primeCheck107, primeCertificate108⟩

def primeBlocks106 : List (ℕ × List ℕ) := (1024, primeValues106) :: primeBlocks107
theorem primeCertificate106 : PrimeChunks smallPrimes 108544 primeBlocks106 :=
  ⟨primeCheck106, primeCertificate107⟩

def primeBlocks105 : List (ℕ × List ℕ) := (1024, primeValues105) :: primeBlocks106
theorem primeCertificate105 : PrimeChunks smallPrimes 107520 primeBlocks105 :=
  ⟨primeCheck105, primeCertificate106⟩

def primeBlocks104 : List (ℕ × List ℕ) := (1024, primeValues104) :: primeBlocks105
theorem primeCertificate104 : PrimeChunks smallPrimes 106496 primeBlocks104 :=
  ⟨primeCheck104, primeCertificate105⟩

def primeBlocks103 : List (ℕ × List ℕ) := (1024, primeValues103) :: primeBlocks104
theorem primeCertificate103 : PrimeChunks smallPrimes 105472 primeBlocks103 :=
  ⟨primeCheck103, primeCertificate104⟩

def primeBlocks102 : List (ℕ × List ℕ) := (1024, primeValues102) :: primeBlocks103
theorem primeCertificate102 : PrimeChunks smallPrimes 104448 primeBlocks102 :=
  ⟨primeCheck102, primeCertificate103⟩

def primeBlocks101 : List (ℕ × List ℕ) := (1024, primeValues101) :: primeBlocks102
theorem primeCertificate101 : PrimeChunks smallPrimes 103424 primeBlocks101 :=
  ⟨primeCheck101, primeCertificate102⟩

def primeBlocks100 : List (ℕ × List ℕ) := (1024, primeValues100) :: primeBlocks101
theorem primeCertificate100 : PrimeChunks smallPrimes 102400 primeBlocks100 :=
  ⟨primeCheck100, primeCertificate101⟩

def primeBlocks99 : List (ℕ × List ℕ) := (1024, primeValues99) :: primeBlocks100
theorem primeCertificate99 : PrimeChunks smallPrimes 101376 primeBlocks99 :=
  ⟨primeCheck99, primeCertificate100⟩

def primeBlocks98 : List (ℕ × List ℕ) := (1024, primeValues98) :: primeBlocks99
theorem primeCertificate98 : PrimeChunks smallPrimes 100352 primeBlocks98 :=
  ⟨primeCheck98, primeCertificate99⟩

def primeBlocks97 : List (ℕ × List ℕ) := (1024, primeValues97) :: primeBlocks98
theorem primeCertificate97 : PrimeChunks smallPrimes 99328 primeBlocks97 :=
  ⟨primeCheck97, primeCertificate98⟩

def primeBlocks96 : List (ℕ × List ℕ) := (1024, primeValues96) :: primeBlocks97
theorem primeCertificate96 : PrimeChunks smallPrimes 98304 primeBlocks96 :=
  ⟨primeCheck96, primeCertificate97⟩

def primeBlocks95 : List (ℕ × List ℕ) := (1024, primeValues95) :: primeBlocks96
theorem primeCertificate95 : PrimeChunks smallPrimes 97280 primeBlocks95 :=
  ⟨primeCheck95, primeCertificate96⟩

def primeBlocks94 : List (ℕ × List ℕ) := (1024, primeValues94) :: primeBlocks95
theorem primeCertificate94 : PrimeChunks smallPrimes 96256 primeBlocks94 :=
  ⟨primeCheck94, primeCertificate95⟩

def primeBlocks93 : List (ℕ × List ℕ) := (1024, primeValues93) :: primeBlocks94
theorem primeCertificate93 : PrimeChunks smallPrimes 95232 primeBlocks93 :=
  ⟨primeCheck93, primeCertificate94⟩

def primeBlocks92 : List (ℕ × List ℕ) := (1024, primeValues92) :: primeBlocks93
theorem primeCertificate92 : PrimeChunks smallPrimes 94208 primeBlocks92 :=
  ⟨primeCheck92, primeCertificate93⟩

def primeBlocks91 : List (ℕ × List ℕ) := (1024, primeValues91) :: primeBlocks92
theorem primeCertificate91 : PrimeChunks smallPrimes 93184 primeBlocks91 :=
  ⟨primeCheck91, primeCertificate92⟩

def primeBlocks90 : List (ℕ × List ℕ) := (1024, primeValues90) :: primeBlocks91
theorem primeCertificate90 : PrimeChunks smallPrimes 92160 primeBlocks90 :=
  ⟨primeCheck90, primeCertificate91⟩

def primeBlocks89 : List (ℕ × List ℕ) := (1024, primeValues89) :: primeBlocks90
theorem primeCertificate89 : PrimeChunks smallPrimes 91136 primeBlocks89 :=
  ⟨primeCheck89, primeCertificate90⟩

def primeBlocks88 : List (ℕ × List ℕ) := (1024, primeValues88) :: primeBlocks89
theorem primeCertificate88 : PrimeChunks smallPrimes 90112 primeBlocks88 :=
  ⟨primeCheck88, primeCertificate89⟩

def primeBlocks87 : List (ℕ × List ℕ) := (1024, primeValues87) :: primeBlocks88
theorem primeCertificate87 : PrimeChunks smallPrimes 89088 primeBlocks87 :=
  ⟨primeCheck87, primeCertificate88⟩

def primeBlocks86 : List (ℕ × List ℕ) := (1024, primeValues86) :: primeBlocks87
theorem primeCertificate86 : PrimeChunks smallPrimes 88064 primeBlocks86 :=
  ⟨primeCheck86, primeCertificate87⟩

def primeBlocks85 : List (ℕ × List ℕ) := (1024, primeValues85) :: primeBlocks86
theorem primeCertificate85 : PrimeChunks smallPrimes 87040 primeBlocks85 :=
  ⟨primeCheck85, primeCertificate86⟩

def primeBlocks84 : List (ℕ × List ℕ) := (1024, primeValues84) :: primeBlocks85
theorem primeCertificate84 : PrimeChunks smallPrimes 86016 primeBlocks84 :=
  ⟨primeCheck84, primeCertificate85⟩

def primeBlocks83 : List (ℕ × List ℕ) := (1024, primeValues83) :: primeBlocks84
theorem primeCertificate83 : PrimeChunks smallPrimes 84992 primeBlocks83 :=
  ⟨primeCheck83, primeCertificate84⟩

def primeBlocks82 : List (ℕ × List ℕ) := (1024, primeValues82) :: primeBlocks83
theorem primeCertificate82 : PrimeChunks smallPrimes 83968 primeBlocks82 :=
  ⟨primeCheck82, primeCertificate83⟩

def primeBlocks81 : List (ℕ × List ℕ) := (1024, primeValues81) :: primeBlocks82
theorem primeCertificate81 : PrimeChunks smallPrimes 82944 primeBlocks81 :=
  ⟨primeCheck81, primeCertificate82⟩

def primeBlocks80 : List (ℕ × List ℕ) := (1024, primeValues80) :: primeBlocks81
theorem primeCertificate80 : PrimeChunks smallPrimes 81920 primeBlocks80 :=
  ⟨primeCheck80, primeCertificate81⟩

def primeBlocks79 : List (ℕ × List ℕ) := (1024, primeValues79) :: primeBlocks80
theorem primeCertificate79 : PrimeChunks smallPrimes 80896 primeBlocks79 :=
  ⟨primeCheck79, primeCertificate80⟩

def primeBlocks78 : List (ℕ × List ℕ) := (1024, primeValues78) :: primeBlocks79
theorem primeCertificate78 : PrimeChunks smallPrimes 79872 primeBlocks78 :=
  ⟨primeCheck78, primeCertificate79⟩

def primeBlocks77 : List (ℕ × List ℕ) := (1024, primeValues77) :: primeBlocks78
theorem primeCertificate77 : PrimeChunks smallPrimes 78848 primeBlocks77 :=
  ⟨primeCheck77, primeCertificate78⟩

def primeBlocks76 : List (ℕ × List ℕ) := (1024, primeValues76) :: primeBlocks77
theorem primeCertificate76 : PrimeChunks smallPrimes 77824 primeBlocks76 :=
  ⟨primeCheck76, primeCertificate77⟩

def primeBlocks75 : List (ℕ × List ℕ) := (1024, primeValues75) :: primeBlocks76
theorem primeCertificate75 : PrimeChunks smallPrimes 76800 primeBlocks75 :=
  ⟨primeCheck75, primeCertificate76⟩

def primeBlocks74 : List (ℕ × List ℕ) := (1024, primeValues74) :: primeBlocks75
theorem primeCertificate74 : PrimeChunks smallPrimes 75776 primeBlocks74 :=
  ⟨primeCheck74, primeCertificate75⟩

def primeBlocks73 : List (ℕ × List ℕ) := (1024, primeValues73) :: primeBlocks74
theorem primeCertificate73 : PrimeChunks smallPrimes 74752 primeBlocks73 :=
  ⟨primeCheck73, primeCertificate74⟩

def primeBlocks72 : List (ℕ × List ℕ) := (1024, primeValues72) :: primeBlocks73
theorem primeCertificate72 : PrimeChunks smallPrimes 73728 primeBlocks72 :=
  ⟨primeCheck72, primeCertificate73⟩

def primeBlocks71 : List (ℕ × List ℕ) := (1024, primeValues71) :: primeBlocks72
theorem primeCertificate71 : PrimeChunks smallPrimes 72704 primeBlocks71 :=
  ⟨primeCheck71, primeCertificate72⟩

def primeBlocks70 : List (ℕ × List ℕ) := (1024, primeValues70) :: primeBlocks71
theorem primeCertificate70 : PrimeChunks smallPrimes 71680 primeBlocks70 :=
  ⟨primeCheck70, primeCertificate71⟩

def primeBlocks69 : List (ℕ × List ℕ) := (1024, primeValues69) :: primeBlocks70
theorem primeCertificate69 : PrimeChunks smallPrimes 70656 primeBlocks69 :=
  ⟨primeCheck69, primeCertificate70⟩

def primeBlocks68 : List (ℕ × List ℕ) := (1024, primeValues68) :: primeBlocks69
theorem primeCertificate68 : PrimeChunks smallPrimes 69632 primeBlocks68 :=
  ⟨primeCheck68, primeCertificate69⟩

def primeBlocks67 : List (ℕ × List ℕ) := (1024, primeValues67) :: primeBlocks68
theorem primeCertificate67 : PrimeChunks smallPrimes 68608 primeBlocks67 :=
  ⟨primeCheck67, primeCertificate68⟩

def primeBlocks66 : List (ℕ × List ℕ) := (1024, primeValues66) :: primeBlocks67
theorem primeCertificate66 : PrimeChunks smallPrimes 67584 primeBlocks66 :=
  ⟨primeCheck66, primeCertificate67⟩

def primeBlocks65 : List (ℕ × List ℕ) := (1024, primeValues65) :: primeBlocks66
theorem primeCertificate65 : PrimeChunks smallPrimes 66560 primeBlocks65 :=
  ⟨primeCheck65, primeCertificate66⟩

def primeBlocks64 : List (ℕ × List ℕ) := (1024, primeValues64) :: primeBlocks65
theorem primeCertificate64 : PrimeChunks smallPrimes 65536 primeBlocks64 :=
  ⟨primeCheck64, primeCertificate65⟩

def primeBlocks63 : List (ℕ × List ℕ) := (1024, primeValues63) :: primeBlocks64
theorem primeCertificate63 : PrimeChunks smallPrimes 64512 primeBlocks63 :=
  ⟨primeCheck63, primeCertificate64⟩

def primeBlocks62 : List (ℕ × List ℕ) := (1024, primeValues62) :: primeBlocks63
theorem primeCertificate62 : PrimeChunks smallPrimes 63488 primeBlocks62 :=
  ⟨primeCheck62, primeCertificate63⟩

def primeBlocks61 : List (ℕ × List ℕ) := (1024, primeValues61) :: primeBlocks62
theorem primeCertificate61 : PrimeChunks smallPrimes 62464 primeBlocks61 :=
  ⟨primeCheck61, primeCertificate62⟩

def primeBlocks60 : List (ℕ × List ℕ) := (1024, primeValues60) :: primeBlocks61
theorem primeCertificate60 : PrimeChunks smallPrimes 61440 primeBlocks60 :=
  ⟨primeCheck60, primeCertificate61⟩

def primeBlocks59 : List (ℕ × List ℕ) := (1024, primeValues59) :: primeBlocks60
theorem primeCertificate59 : PrimeChunks smallPrimes 60416 primeBlocks59 :=
  ⟨primeCheck59, primeCertificate60⟩

def primeBlocks58 : List (ℕ × List ℕ) := (1024, primeValues58) :: primeBlocks59
theorem primeCertificate58 : PrimeChunks smallPrimes 59392 primeBlocks58 :=
  ⟨primeCheck58, primeCertificate59⟩

def primeBlocks57 : List (ℕ × List ℕ) := (1024, primeValues57) :: primeBlocks58
theorem primeCertificate57 : PrimeChunks smallPrimes 58368 primeBlocks57 :=
  ⟨primeCheck57, primeCertificate58⟩

def primeBlocks56 : List (ℕ × List ℕ) := (1024, primeValues56) :: primeBlocks57
theorem primeCertificate56 : PrimeChunks smallPrimes 57344 primeBlocks56 :=
  ⟨primeCheck56, primeCertificate57⟩

def primeBlocks55 : List (ℕ × List ℕ) := (1024, primeValues55) :: primeBlocks56
theorem primeCertificate55 : PrimeChunks smallPrimes 56320 primeBlocks55 :=
  ⟨primeCheck55, primeCertificate56⟩

def primeBlocks54 : List (ℕ × List ℕ) := (1024, primeValues54) :: primeBlocks55
theorem primeCertificate54 : PrimeChunks smallPrimes 55296 primeBlocks54 :=
  ⟨primeCheck54, primeCertificate55⟩

def primeBlocks53 : List (ℕ × List ℕ) := (1024, primeValues53) :: primeBlocks54
theorem primeCertificate53 : PrimeChunks smallPrimes 54272 primeBlocks53 :=
  ⟨primeCheck53, primeCertificate54⟩

def primeBlocks52 : List (ℕ × List ℕ) := (1024, primeValues52) :: primeBlocks53
theorem primeCertificate52 : PrimeChunks smallPrimes 53248 primeBlocks52 :=
  ⟨primeCheck52, primeCertificate53⟩

def primeBlocks51 : List (ℕ × List ℕ) := (1024, primeValues51) :: primeBlocks52
theorem primeCertificate51 : PrimeChunks smallPrimes 52224 primeBlocks51 :=
  ⟨primeCheck51, primeCertificate52⟩

def primeBlocks50 : List (ℕ × List ℕ) := (1024, primeValues50) :: primeBlocks51
theorem primeCertificate50 : PrimeChunks smallPrimes 51200 primeBlocks50 :=
  ⟨primeCheck50, primeCertificate51⟩

def primeBlocks49 : List (ℕ × List ℕ) := (1024, primeValues49) :: primeBlocks50
theorem primeCertificate49 : PrimeChunks smallPrimes 50176 primeBlocks49 :=
  ⟨primeCheck49, primeCertificate50⟩

def primeBlocks48 : List (ℕ × List ℕ) := (1024, primeValues48) :: primeBlocks49
theorem primeCertificate48 : PrimeChunks smallPrimes 49152 primeBlocks48 :=
  ⟨primeCheck48, primeCertificate49⟩

def primeBlocks47 : List (ℕ × List ℕ) := (1024, primeValues47) :: primeBlocks48
theorem primeCertificate47 : PrimeChunks smallPrimes 48128 primeBlocks47 :=
  ⟨primeCheck47, primeCertificate48⟩

def primeBlocks46 : List (ℕ × List ℕ) := (1024, primeValues46) :: primeBlocks47
theorem primeCertificate46 : PrimeChunks smallPrimes 47104 primeBlocks46 :=
  ⟨primeCheck46, primeCertificate47⟩

def primeBlocks45 : List (ℕ × List ℕ) := (1024, primeValues45) :: primeBlocks46
theorem primeCertificate45 : PrimeChunks smallPrimes 46080 primeBlocks45 :=
  ⟨primeCheck45, primeCertificate46⟩

def primeBlocks44 : List (ℕ × List ℕ) := (1024, primeValues44) :: primeBlocks45
theorem primeCertificate44 : PrimeChunks smallPrimes 45056 primeBlocks44 :=
  ⟨primeCheck44, primeCertificate45⟩

def primeBlocks43 : List (ℕ × List ℕ) := (1024, primeValues43) :: primeBlocks44
theorem primeCertificate43 : PrimeChunks smallPrimes 44032 primeBlocks43 :=
  ⟨primeCheck43, primeCertificate44⟩

def primeBlocks42 : List (ℕ × List ℕ) := (1024, primeValues42) :: primeBlocks43
theorem primeCertificate42 : PrimeChunks smallPrimes 43008 primeBlocks42 :=
  ⟨primeCheck42, primeCertificate43⟩

def primeBlocks41 : List (ℕ × List ℕ) := (1024, primeValues41) :: primeBlocks42
theorem primeCertificate41 : PrimeChunks smallPrimes 41984 primeBlocks41 :=
  ⟨primeCheck41, primeCertificate42⟩

def primeBlocks40 : List (ℕ × List ℕ) := (1024, primeValues40) :: primeBlocks41
theorem primeCertificate40 : PrimeChunks smallPrimes 40960 primeBlocks40 :=
  ⟨primeCheck40, primeCertificate41⟩

def primeBlocks39 : List (ℕ × List ℕ) := (1024, primeValues39) :: primeBlocks40
theorem primeCertificate39 : PrimeChunks smallPrimes 39936 primeBlocks39 :=
  ⟨primeCheck39, primeCertificate40⟩

def primeBlocks38 : List (ℕ × List ℕ) := (1024, primeValues38) :: primeBlocks39
theorem primeCertificate38 : PrimeChunks smallPrimes 38912 primeBlocks38 :=
  ⟨primeCheck38, primeCertificate39⟩

def primeBlocks37 : List (ℕ × List ℕ) := (1024, primeValues37) :: primeBlocks38
theorem primeCertificate37 : PrimeChunks smallPrimes 37888 primeBlocks37 :=
  ⟨primeCheck37, primeCertificate38⟩

def primeBlocks36 : List (ℕ × List ℕ) := (1024, primeValues36) :: primeBlocks37
theorem primeCertificate36 : PrimeChunks smallPrimes 36864 primeBlocks36 :=
  ⟨primeCheck36, primeCertificate37⟩

def primeBlocks35 : List (ℕ × List ℕ) := (1024, primeValues35) :: primeBlocks36
theorem primeCertificate35 : PrimeChunks smallPrimes 35840 primeBlocks35 :=
  ⟨primeCheck35, primeCertificate36⟩

def primeBlocks34 : List (ℕ × List ℕ) := (1024, primeValues34) :: primeBlocks35
theorem primeCertificate34 : PrimeChunks smallPrimes 34816 primeBlocks34 :=
  ⟨primeCheck34, primeCertificate35⟩

def primeBlocks33 : List (ℕ × List ℕ) := (1024, primeValues33) :: primeBlocks34
theorem primeCertificate33 : PrimeChunks smallPrimes 33792 primeBlocks33 :=
  ⟨primeCheck33, primeCertificate34⟩

def primeBlocks32 : List (ℕ × List ℕ) := (1024, primeValues32) :: primeBlocks33
theorem primeCertificate32 : PrimeChunks smallPrimes 32768 primeBlocks32 :=
  ⟨primeCheck32, primeCertificate33⟩

def primeBlocks31 : List (ℕ × List ℕ) := (1024, primeValues31) :: primeBlocks32
theorem primeCertificate31 : PrimeChunks smallPrimes 31744 primeBlocks31 :=
  ⟨primeCheck31, primeCertificate32⟩

def primeBlocks30 : List (ℕ × List ℕ) := (1024, primeValues30) :: primeBlocks31
theorem primeCertificate30 : PrimeChunks smallPrimes 30720 primeBlocks30 :=
  ⟨primeCheck30, primeCertificate31⟩

def primeBlocks29 : List (ℕ × List ℕ) := (1024, primeValues29) :: primeBlocks30
theorem primeCertificate29 : PrimeChunks smallPrimes 29696 primeBlocks29 :=
  ⟨primeCheck29, primeCertificate30⟩

def primeBlocks28 : List (ℕ × List ℕ) := (1024, primeValues28) :: primeBlocks29
theorem primeCertificate28 : PrimeChunks smallPrimes 28672 primeBlocks28 :=
  ⟨primeCheck28, primeCertificate29⟩

def primeBlocks27 : List (ℕ × List ℕ) := (1024, primeValues27) :: primeBlocks28
theorem primeCertificate27 : PrimeChunks smallPrimes 27648 primeBlocks27 :=
  ⟨primeCheck27, primeCertificate28⟩

def primeBlocks26 : List (ℕ × List ℕ) := (1024, primeValues26) :: primeBlocks27
theorem primeCertificate26 : PrimeChunks smallPrimes 26624 primeBlocks26 :=
  ⟨primeCheck26, primeCertificate27⟩

def primeBlocks25 : List (ℕ × List ℕ) := (1024, primeValues25) :: primeBlocks26
theorem primeCertificate25 : PrimeChunks smallPrimes 25600 primeBlocks25 :=
  ⟨primeCheck25, primeCertificate26⟩

def primeBlocks24 : List (ℕ × List ℕ) := (1024, primeValues24) :: primeBlocks25
theorem primeCertificate24 : PrimeChunks smallPrimes 24576 primeBlocks24 :=
  ⟨primeCheck24, primeCertificate25⟩

def primeBlocks23 : List (ℕ × List ℕ) := (1024, primeValues23) :: primeBlocks24
theorem primeCertificate23 : PrimeChunks smallPrimes 23552 primeBlocks23 :=
  ⟨primeCheck23, primeCertificate24⟩

def primeBlocks22 : List (ℕ × List ℕ) := (1024, primeValues22) :: primeBlocks23
theorem primeCertificate22 : PrimeChunks smallPrimes 22528 primeBlocks22 :=
  ⟨primeCheck22, primeCertificate23⟩

def primeBlocks21 : List (ℕ × List ℕ) := (1024, primeValues21) :: primeBlocks22
theorem primeCertificate21 : PrimeChunks smallPrimes 21504 primeBlocks21 :=
  ⟨primeCheck21, primeCertificate22⟩

def primeBlocks20 : List (ℕ × List ℕ) := (1024, primeValues20) :: primeBlocks21
theorem primeCertificate20 : PrimeChunks smallPrimes 20480 primeBlocks20 :=
  ⟨primeCheck20, primeCertificate21⟩

def primeBlocks19 : List (ℕ × List ℕ) := (1024, primeValues19) :: primeBlocks20
theorem primeCertificate19 : PrimeChunks smallPrimes 19456 primeBlocks19 :=
  ⟨primeCheck19, primeCertificate20⟩

def primeBlocks18 : List (ℕ × List ℕ) := (1024, primeValues18) :: primeBlocks19
theorem primeCertificate18 : PrimeChunks smallPrimes 18432 primeBlocks18 :=
  ⟨primeCheck18, primeCertificate19⟩

def primeBlocks17 : List (ℕ × List ℕ) := (1024, primeValues17) :: primeBlocks18
theorem primeCertificate17 : PrimeChunks smallPrimes 17408 primeBlocks17 :=
  ⟨primeCheck17, primeCertificate18⟩

def primeBlocks16 : List (ℕ × List ℕ) := (1024, primeValues16) :: primeBlocks17
theorem primeCertificate16 : PrimeChunks smallPrimes 16384 primeBlocks16 :=
  ⟨primeCheck16, primeCertificate17⟩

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
set_option maxRecDepth 10000 in
theorem verifiedPrimePool : PrimePool 111109 [] verifiedPrimes :=
  PrimeChunks.pool smallPrimesComplete (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by decide)))
    (by decide +kernel) primeCertificate0

open OMA.S_oeis_a381616
def proposedTerms0 := indexedPrefix.reverse

def prefixTable : List (ℕ × ℕ) := [(1, 1), (7, 4), (13, 9), (16, 8), (23, 6), (30, 25), (36, 12), (47, 10), (55, 49), (63, 15), (64, 16), (79, 14), (91, 27), (100, 20), (113, 21), (123, 22), (142, 18), (149, 35), (167, 24), (178, 169), (196, 28), (201, 33), (223, 26), (235, 85), (256, 32), (259, 57), (279, 77), (290, 30), (325, 34), (330, 39), (346, 55), (364, 38), (382, 51), (405, 40), (422, 91), (442, 36), (468, 121), (485, 42), (488, 65), (530, 44), (534, 45), (541, 529), (583, 48), (605, 119), (630, 46), (631, 95), (665, 81), (674, 143), (682, 50), (729, 63), (735, 52), (790, 54), (798, 115), (847, 56), (854, 841), (862, 187), (868, 69), (910, 62), (924, 125), (956, 87), (975, 64), (981, 133), (1032, 75), (1034, 58), (1084, 221), (1095, 60), (1122, 253), (1164, 68), (1189, 93), (1235, 70), (1289, 99), (1310, 74), (1332, 247), (1377, 66), (1381, 145), (1397, 161), (1450, 72), (1454, 289), (1527, 76), (1537, 155), (1562, 111), (1601, 203), (1610, 82), (1680, 117), (1691, 80), (1737, 209), (1770, 78), (1819, 217), (1846, 391), (1857, 86), (1877, 185), (1894, 123), (1946, 88), (2000, 105), (2039, 92), (2099, 361), (2124, 84), (2148, 377), (2206, 205), (2219, 94), (2254, 129), (2288, 341), (2318, 98), (2390, 135), (2423, 104), (2424, 323), (2514, 90), (2578, 259), (2608, 319), (2611, 96), (2712, 100), (2723, 299), (2753, 141), (2819, 106), (2866, 287), (2907, 153), (2928, 215), (2936, 116), (3014, 589), (3016, 407), (3039, 102), (3104, 175), (3148, 108), (3259, 110), (3296, 147), (3365, 611), (3378, 118), (3452, 437), (3456, 159), (3491, 112), (3533, 493), (3535, 275), (3606, 114), (3727, 120), (3744, 3721), (3769, 403), (3793, 301), (3856, 128), (3893, 165), (3979, 122), (4065, 171), (4104, 124), (4123, 329), (4159, 265), (4163, 629), (4201, 667), (4237, 132), (4303, 533), (4364, 126), (4395, 235), (4499, 134), (4542, 177), (4630, 130), (4691, 527), (4708, 343), (4711, 473), (4726, 183), (4753, 551), (4773, 142), (4910, 136), (4916, 189), (4926, 295), (5053, 851), (5057, 146), (5118, 201), (5163, 451), (5172, 245), (5206, 148), (5271, 559), (5326, 207), (5347, 140), (5486, 138), (5631, 144), (5647, 893), (5653, 305), (5654, 899), (5719, 371), (5753, 481), (5790, 158), (5813, 649), (5845, 213), (5861, 697), (5943, 152), (5989, 335), (6065, 219), (6098, 154), (6249, 150), (6368, 713), (6406, 156), (6512, 413), (6567, 160), (6593, 731), (6616, 517), (6644, 237), (6647, 703), (6732, 164), (6840, 195), (6899, 166), (6940, 427), (7062, 162), (7166, 325), (7200, 583), (7231, 168), (7330, 961), (7402, 170), (7463, 231), (7465, 817), (7581, 178), (7676, 943), (7689, 225), (7721, 1073), (7754, 172), (7890, 689), (7929, 174), (7933, 469), (8045, 355), (8106, 176), (8173, 243), (8202, 799), (8289, 182), (8411, 365), (8423, 249), (8456, 779), (8474, 184), (8655, 180), (8778, 671), (8787, 497), (8842, 186), (9031, 188), (9051, 395), (9057, 767), (9091, 1369), (9104, 261), (9105, 901), (9226, 194), (9299, 511), (9361, 255), (9429, 202), (9464, 989)]
def packedTable : List (ℕ × ℕ) :=
  let data : ℕ := 0xf764f80ca93543fe4911ff914c30a40a3858e444163905598e0cbfe36118b8d6c2f23470ba8a287c625329f89282d21cf0b88468c2e1080f9839c5b60db0b68184c7e00a0f37fb42c1faa1637db4755efd0ae7be4ac5ed20ac79290c5e290e17824ebddfc0b27674cc5d290e7749c2a9cea3c172882a1c3f2477080515bfe0a26e586adb1c0a66bcc30dab80a46930afd9f70ed67d08159d82db67042819a719d65c02719062c9638025986909a5f4836d7b114f5d942617372b95b943556d52895ad427969e1e159e45cd65738358584c561537d583c2415ff08a55b82314e30cf53388bd49709451583d54341c350ac3253fe0924f04d4d3bd1274cf82f53340884cb82392a52274a442dd2761d9499c55d26420f494c2092160b146f82191930eb44ac1f910c215433c21108d29b41a49d504310940fc52501b07c40202acfe107a3e2c294f350803c404b4ed11933ae7a24ea00783a3c1c8e16113373c7b4dcd070368c27cd801b535f01d8d32263349424cce006e32ec1b0c4c0af3080198bdf1972f20934bc60742de035cb700992d6c47cb3206a2c0c234ac112b2a8c190a9806028cc4fca3010328481689d214325e01a0977087255818890e15523c02048ce05e22ac33489e179219015084c16920cc1707f70691f4016079a07b1d982e47550561d0461c7360d91c6c1386ea0d11b2414069b0751a4014864a0cb19041bc61a09b18041305f712116b81205aa0a115d424456504215843dc53404a147818c509046134c1744a504412303f446203c111c37443c03a102812c4080850f541003cf0570ef01f439c03e0e381143640bb0d78d243560380d3c1cc31e0360c580d02df03f0b640c82aa08f0a8814429905f09dc0b827607709740c024721108740b421602c08481041e802a07941e41d402406e816c1a602806540cc17e02605b00dc15a027052808814501e0488134117039040c08010005503ac0680df02103240700c40a902c80600a7023025404808e01601ec054071014019006c05b00e013c04004000f00fc0c403700a00bc0300240190078018017008004002400d004001c004001
  (List.range 239).map fun k =>
    let word := data / (2 ^ (26 * k))
    (word % 16384, word / 16384 % 4096)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem marksEq : packedTable = prefixTable := by decide +kernel


def prefixRemainingPrimes : List ℕ := unpackPrimeGaps 128 1283 96137 0x18626081860250304120820306080820814481101c701060c7831208481123c7820618187060c2830808082061c283180428602244820618f0a100428a0a101040a1c106262c805241c18208184031e34483120c28306102870a041010a042860e089851408b05022c4810a18203041850304240851a1408802142051a0c1040c0818d0a10283121838c121408e0214303020c305080c6050e186060a2810302140820e0c1850e0c10104101920624103022c2050c184811e38183065840704182020c1c1012204109121030b02243022a1010110104070a0c1840a04104122c202120448512281070a0410412145050e0850310101850e08085241c1060e0c581041c183103018a0c0c109126c091061c1044028182082038f060848410242020e1888704240850c0c086042830e0e2008208184070434182060418f161c101160c0820818189040c30606041040c141811c60082063c39102142030a0c383120c10308242810c081830c041061230082062408312441810c0c41b02181880e0c1820e1438806104060844318020c28906342840a0c3821e0c183260c4040404284060820c12187830410283060c089040c2022a1018502182811018683180c7851a4418404283080c0c187100c5060a2408904300860a0c301101c18306081840a04109081840d041c485020c1850e2c3030218a89061408616281060218283260818118301030c1808c040c18902381830e18303060808502140820c401850e2c60104300850e24b8a04181860c0c20c062c203040c184042848e0c1c18e02182830208784101c3080268187220c18f12301810410281120c903122038b022008f040c3090c24382180c09e16041030e0c110041c18c0410104061450202205050e086010a3c20b081840106441810a101060e080830a28305121c10116041850220304040c3010c1438312142021a1818206300821a1420916041820e084840c242860e20202121030c04041070a04303061448a0a10308061c106061028f060c083065c301040c3850c04284160410104242090c301860a1818c0e0c1820e0cd83120c305021848b0610782062810a1c1010920140850e080830a102870a18783081408610041070a284030c1010f180c382061c40116281910c1018c10180890a4018806281030c28182060c208062818e0c04182022428606245060434103080820b0208685123c20b080818706084811e38309020c2840a40284181408202182830e0c10d0c241820e0c3090a0c2050220085020818704044861c0418b06481810c0808b140c5810c0c60c0a044850e18406060c2030a1c2840424085082c50202084811c1818c061018e241c18b1430283180c08b0e0c1890c0821204102810a041010c206010a0ca89181c581240808c0404185080808c0c14092040c3060634283020c101283008918242891a141810a0418c0a1c58422243820208205061c18b14083920608502022c085081418308140831c0c6820624a86020c6021a145020610284040c2060c2460c100c0831e082060608685021430902182840c

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedPrefixExact :
    verifyPrefix 0 proposedTerms0 prefixTable verifiedPrimes = some ([], prefixRemainingPrimes) := by
  decide +kernel

theorem checkedPrefix : (verifyPrefix 0 proposedTerms0 prefixTable verifiedPrimes).isSome = true := by
  rw [checkedPrefixExact]
  rfl


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem prefixTrace : PrefixTrace (fun i => prefixTable.lookup i) 9500 proposedTerms0.reverse := by
  have ht := verifyPrefix_trace verifiedPrimePool (marks := prefixTable) (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp
      (show prefixTable.all (fun e => 0 < e.1) = true by decide) e he)) checkedPrefix
  rw [show proposedTerms0.length = 9500 by decide +kernel] at ht
  exact ht

theorem fromPackedProfile (known : PrefixProfile (fun i => packedTable.lookup i) 9500) :
    build 9500 = proposedTerms0.reverse := by
  rw [marksEq] at known
  exact prefixTrace.build_eq known

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def startPackedQueues : PackedLaneTrees := ⟨(.split 0 (.split 0 (.split 0 (.split 0 (.split 0 (.split 0 (.block (.bounded 7 0x3d03b035033000000113fffffffffffffffffffffff0000001dffffffffffffffffffffffff 9500 12110 4096) 0 (by decide +kernel)) (.plain (.uniform 0))) (.plain (.uniform 0))) (.plain (.uniform 0))) (.plain (.uniform 0))) (.plain (.uniform 0))) (.plain (.uniform 0))), (.split 0 (.split 0 (.split 0 (.split 0 (.split 0 (.split 0 (.block (.bounded 7 0xfffffffffff000000000000000000000fffffffffff 9500 12110 4096) 0 (by decide +kernel)) (.plain (.uniform 0))) (.plain (.uniform 0))) (.plain (.uniform 0))) (.plain (.uniform 0))) (.plain (.uniform 0))) (.plain (.uniform 0))), (.split 0 (.split 0 (.split 0 (.split 0 (.split 0 (.split 9506 (.block (.bounded 7 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 9500 12110 4096) 12110 (by decide +kernel)) (.block (.bounded 7 0x3213202412800f1140082401fa0f60ec1de0d80ce1b40ba0b01a609c09217c07e07416006015205604203802401a00613211e1140f6b4dcb76bdbe67dbd6ed3f6fdbf6fdbfeffffffffffffffffffffffffffffffff 9500 12110 4096) 9506 (by decide +kernel))) (.split 0 (.block (.bounded 7 0x1e92b83ac2e82ae19b19e04d29a1852903820f003727c0e615935839438a34a28224837623626426012009608c1011040780f606e1fa05a0da0501e00cc0bf1c81be0b01aa1ac0931a00862b80782a429a05115e04e15003b1468152bc36659b16ad2f24daf0f99f664bfffffffffffffffffffffffffdffffff 9500 12110 4096) 0 (by decide +kernel)) (.block (.bounded 7 0x2b20872a81344540d70710321c90284fc4021023f84ee09f3e42cf3da4c40ce3c60713bc1792a32a83b415721c29a2123c714b1fe08c1311f402d3802702a32611e00e23662540ce0c40e50e322a33003232621c35320944e31217c0c142c0741dd06a3193d61c70563c804c0732ca488be45cbc2413a0058f6e0916b12a49fffffffffffffffffffffffffff7ffff 9500 12110 4096) 0 (by decide +kernel)))) (.split 9514 (.split 9514 (.block (.bounded 7 0x36b5ba0551fd4a05a64d159c4923fc1d13f222b06731f2761bb17c4931725906f525a0c515e24c15442f0ab1400cc0c61362cf0be54c1225321180a23ed52a10408c0fa1ec2873ce60a27d28d6003c03ab4b61b815f4ac3d939525f39649830237a2ee49e36c2e42150b32d03502c61502034752a27d084891d055262701d025bb0ccb4ffffffffffffffffffffffffffffffff 9500 12110 4096) 9585 (by decide +kernel)) (.block (.bounded 7 0x6363892d05a00f459605d41a1de58240e5783fe4b53a15643f055a38f01f3da4523d409844819426215d3c008243435d2bc2460702a829e05668c15204628a04028003858b1080240fe11801400e0df0ea63e0e03dd71e11375471074a4f57366f472c4df4e65f00b63915e25d81744ca5d60675c426f35384e12c041276189e290994f4a0618ffffffffffffffffffffffffffffffff 9500 12110 4096) 9514 (by decide +kernel))) (.split 9697 (.block (.bounded 7 0x28436023b35626826622363d25a21925035036d20523e1fb6176252300fd1e73f21dd77b12c1d51070e31c91bf3171b31021ab0db1a19088125c95b10c57fe7e65a57f47f82bc8de7e059b7d66c31178c27c26ad8b47b825317a3447a489879a68a5fa53f5f042966e4765dc5d20e745c51139f6445be5b4d4e423218816c9040348b0a8b742da06ffffffffffffffffffffffffffffffff 9500 12110 4096) 9697 (by decide +kernel)) (.block (.bounded 7 0x50c7388a251b9156d188e71c71a88470e7c33458707724916f25883b463355775e75461d53d6c874034b7366ba54e4784495b443f5aa50935869059634e58c4ef34295e51057850256e2e531c31655a4e65504da4af4d853c5322ea4bc9002a151e2d424d5146a746d2bc5004f62ae2a837e39a3747130c9806b0892a4834b0876243265cbffffffffffffffffffffffffffffffff 9500 12110 4096) 10089 (by decide +kernel))))) (.split 9502 (.split 9510 (.split 9510 (.block (.bounded 7 0x20a1cf20022f95b1c12239611ec2191451e21a59379356731ce1c40f71ed17b1b01a616d7f719218814303602c5eaa078c36aa01800e8048936579c57d09b687b9e799985163698c84d73b97e5717823c15ed9577685fc9548059416f3938210286999e6f58667f5bb8f5c923d0bcffffffffffffffffffffffffffffffff 9500 12110 4096) 9514 (by decide +kernel)) (.block (.bounded 7 0x6036c97007005ed6b53be5c36ab3745ee6973a068d5e05b74496795ab26966f37a37449365b56533d57f4775514695473fb32e53344d5293e100a43f2f55153083c54231df3b13ad2633a72a83f939371f3893eb29d37536b35f3c124627123c1733453a525b2281ed1eb21e155260f09a055934b8854b43646db94481fffffffffffffffffffffffffffffffff 9500 12110 4096) 9510 (by decide +kernel))) (.split 9627 (.block (.bounded 7 0x5afa1d4b1a11962979854407a1883e91e55d9149fc9cf3d99008188f68127cf5f78e27fc8d86c77ee7ad7638c48ba6ad7d27d049c0b98a689c7b67a888867987e79a34f4b907f78e86a7474528603c57787706e784c84275482e3f974682470361162f6f172a6216e73b871c6d32c57f65970b8458a1605ae2040c6ec1309cffffffffffffffffffffffffffffffff 9500 12110 4096) 9627 (by decide +kernel)) (.block (.bounded 7 0x76590ca256eb8e685b52781d89affffffffffffeffffffffb77c7ffff6fffffffffffffffffffffffffffffffff 9500 12110 4096) 10819 (by decide +kernel)))) (.split 9502 (.split 9502 (.block (.bounded 7 0x19719b18706d19117b0ac17d16d17309603915f15102d14307301f01900f08805705403a04606002d02801f02d0020120169cf9914394b89562b7ad33ffdffffffefffff7ffffffffffffffffffffffffffffffff 9500 12110 4096) 9502 (by decide +kernel)) (.block (.bounded 7 0x4c640a4c04bc22a4a13fc00c4a83f52503ef3763e72db4403db0ce3d13cb38f3ba2b93bd3b33a43342043a139f2a51f63953931713813062753771573663623693631bc3591c817034d24f12323f2451922b815c2312232aa22701221516c2132091301f90d51f511a26e1eb1210bb0f41cf1d713a1cd1c10ee10e1b91af0fa00c242a1a203c1124c2a0558b048966dffffffffffffffffffffffffffffffff 9500 12110 4096) 9512 (by decide +kernel))) (.split 9618 (.block (.bounded 7 0x7dc7745887ae76057247375647d79274b5c67425527385465ac5f472414a71a5e65d45ca57c57840d5bc5005b63223725ac55e4ee3525a050d59859258e33449b57a5762e45705f93185684ac55c5524c354c5cb53e3854805344dc5225204d00765165144c250228f4f843e4ea4e44284da31f4ce276170293427d840093500d8e0e817474aaffffffffffffffffffffffffffffffff 9500 12110 4096) 9618 (by decide +kernel)) (.block (.bounded 7 0x9c28e1a2c9a68d59a0a18a0e8fe9569149fa9466509f07f38d49dc8ec9d29a28e091a8b89be93a8aa9b48c68a08596d485088e84484662d8e08808d89568328928288f686481b81681476980880a8d48be67e83a7f67ec82c8807d87ce82a7bc8027ba8547b080e7e65b479c7d87927cc6df78552c77e7bcdf236542d20c0a0108c0a19b6c52a4c0ffffffffffffffffffffffffffffffff 9500 12110 4096) 10824 (by decide +kernel)))))) (.split 0 (.split 11673 (.split 11673 (.split 11673 (.block (.bounded 7 0x8d8a1a882a189849ca9e3a288ab9b09f887d98091390a900ffeffffbff7fffffbfffbfee57ff36cfffffffffffffffffffffffffffffffff 9500 12110 4096) 11673 (by decide +kernel)) (.block (.bounded 7 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 9500 12110 4096) 12110 (by decide +kernel))) (.split 12110 (.block (.bounded 7 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 9500 12110 4096) 12110 (by decide +kernel)) (.block (.bounded 7 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 9500 12110 4096) 12110 (by decide +kernel)))) (.split 12110 (.split 12110 (.block (.bounded 7 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 9500 12110 4096) 12110 (by decide +kernel)) (.block (.bounded 7 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 9500 12110 4096) 12110 (by decide +kernel))) (.split 12110 (.block (.bounded 7 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 9500 12110 4096) 12110 (by decide +kernel)) (.block (.bounded 7 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 9500 12110 4096) 12110 (by decide +kernel))))) (.split 0 (.split 0 (.split 0 (.block (.bounded 7 0x800ca243fffffffffffffffffffffff0800ca243fffffffffffffffffffffff 9500 12110 4096) 0 (by decide +kernel)) (.block (.bounded 7 0x14126850c468b148d182d181261146d114126850c468b148d182d181261146d1 9500 12110 4096) 0 (by decide +kernel))) (.split 0 (.block (.bounded 7 0x10b92621cac088232c9a04d89a06018010b92621cac088232c9a04d89a060180 9500 12110 4096) 0 (by decide +kernel)) (.block (.bounded 7 0xb460c0d44c2b20480611890f03804810b460c0d44c2b20480611890f0380481 9500 12110 4096) 0 (by decide +kernel)))) (.split 0 (.split 0 (.block (.bounded 7 0x4702c66408094a126014685a940092414702c66408094a126014685a94009241 9500 12110 4096) 0 (by decide +kernel)) (.block (.bounded 7 0x8568c0d088a421813444a34c021039908568c0d088a421813444a34c02103990 9500 12110 4096) 0 (by decide +kernel))) (.split 0 (.block (.bounded 7 0xa40c05d2a2e004461930202303480604a40c05d2a2e004461930202303480604 9500 12110 4096) 0 (by decide +kernel)) (.block (.bounded 7 0x1b0181700c0a651ac2000000000000001b0181700c0a651ac2 9500 12110 4096) 0 (by decide +kernel))))))) (.plain (.uniform 0)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def startPackedLast : PackedDeadlineTree := (.split 0 (.split 0 (.split 0 (.split 0 (.split 0 (.split 0 (.split 0 (.block (.absolute 7 0x2600094002300088002109354240a0767420e708d6c24530894c1efd08928236108e442347093e0210808e0c228a08e4024f808420249108d84224a0914c24910924424d540011451010441441410451050451456) 0 (by decide +kernel)) (.block (.absolute 7 0x41000f8003d000f0003b000e80039000e00036000d40034000cc0032000c40030000b8002d000b0002b000a80029000a0002704014114400400514014104410500504) 0 (by decide +kernel))) (.split 0 (.block (.absolute 7 0x160005700158005500150005300148005100140004e00134004c0012c004a0012400480011c00460011400440010c004244104041140104001144001005105041) 0 (by decide +kernel)) (.block (.absolute 7 0x6f001b8006d001b0006b001a80069001a000670019800650018c00620018400600017c005e00174005c00168005910440440400451010441401401011010) 0 (by decide +kernel)))) (.split 0 (.split 0 (.block (.absolute 7 0x20c0082002040080001fc007e001f4007c001e80079001e00077001d80075001d00073001c8007000400510414104010504100410000500) 0 (by decide +kernel)) (.block (.absolute 7 0x26400980025c009600250009300248009100240008f00234008c0022c008a0022400880021c008600214008401104044104040101004041100141045) 0 (by decide +kernel))) (.split 0 (.block (.absolute 7 0xad002b000ab002a800a9002a000a60029400a40028c00a20028400a00027c009e00274009c0026c009a00451000451000401450050010040011) 0 (by decide +kernel)) (.block (.absolute 7 0x30000bf002f800bd002f000bb002e800b9002e000b7002d800b5002d000b3002c400b0002bc00ae14110010404104400104110100404400) 0 (by decide +kernel))))) (.split 0 (.split 0 (.split 0 (.block (.absolute 7 0x35000d30034800d10034000cf0033800cd0033000cb0032800c80031c00c60031400c30030800c140000104101041144000105005004140) 0 (by decide +kernel)) (.block (.absolute 7 0xe60039400e40038c00e20038400e00037800dd0037000db0036800d90036000d70035800d550000401001050411001010410040401) 0 (by decide +kernel))) (.split 0 (.block (.absolute 7 0xf6003d400f4003cc00f2003c400f0003bc00ee003b400ec003a800e9003a000e700400010104100000000414004510504) 0 (by decide +kernel)) (.block (.absolute 7 0x430010b0042801090042001070041801050041001020040400ff003f800fd003f000fb003e800f9003e000f704040040041145004004144041144001) 0 (by decide +kernel)))) (.split 0 (.split 0 (.block (.absolute 7 0x1200047c011e00474011c0046c011a00464011800458011500450011300448011100440010f00438010d41000010041411411000440440411040) 0 (by decide +kernel)) (.block (.absolute 7 0x132004c40130004bc012e004b4012c004ac012a004a401280049c01260049401240048c012114410000410410100500100510000014) 0 (by decide +kernel))) (.split 0 (.block (.absolute 7 0x14100500013f004f8013d004f0013b004e80139004e00137004d80135004d0013301041001005144100040004040040100) 0 (by decide +kernel)) (.block (.absolute 7 0x54c01520054401500053c014e00534014c0052c01490052001470051801440050c014200401401040451040410000050001400) 0 (by decide +kernel)))))) (.split 0 (.split 0 (.split 0 (.split 0 (.block (.absolute 7 0x16500590016300588016100580015f00578015d00570015b0056401580055c015600554015400010100510500014004014500104010) 0 (by decide +kernel)) (.block (.absolute 7 0x5d80175005d00173005c80171005c0016f005b8016d005ac016a005a401680059c016601104101140004045000101044000004) 0 (by decide +kernel))) (.split 0 (.block (.absolute 7 0x62401880061c01860061401840060c0182006040180005fc017d005f0017b005e80179005e0017700410400411051040010441410000050) 0 (by decide +kernel)) (.block (.absolute 7 0x1990066001970065801940064c01920064401900063c018e00634018c0062c018a10504404010000400000110404004110) 0 (by decide +kernel)))) (.split 0 (.split 0 (.block (.absolute 7 0x1a9006a001a70069401a40068c01a20068401a00067c019e00674019c0066c019a44104045004001001101000140040000) 0 (by decide +kernel)) (.block (.absolute 7 0x1bd006f001bb006e401b8006dc01b6006d401b4006cc01b2006c401b0006bc01ae006b401ac006ac01aa00051050010040011010050041440411) 0 (by decide +kernel))) (.split 0 (.block (.absolute 7 0x1cc0072c01ca0072401c80071c01c60071401c40070c01c20070401c0006fc01be04004010104100404000110404110004) 0 (by decide +kernel)) (.block (.absolute 7 0x1dc0076c01da0076401d80075c01d60075401d30074801d10074001cf0073801cd04100101100044040140000005041100) 0 (by decide +kernel))))) (.split 0 (.split 0 (.split 0 (.block (.absolute 7 0x1eb007a801e90079c01e60079001e30078801e10078001df0077801dd00441001440000010001401000010440) 0 (by decide +kernel)) (.block (.absolute 7 0x7ec01fa007e401f8007dc01f6007d401f4007cc01f2007c401f0007bc01ee007b401ec04410414000000400514000010110104) 0 (by decide +kernel))) (.split 0 (.block (.absolute 7 0x82402080081c02060081402040080c0202008040200007fc01fe007f401fc01000100001040005000140140044005) 0 (by decide +kernel)) (.block (.absolute 7 0x880021f00878021c0086c021a0086402180085c02150085002130084402100083c020e00834020c0082c020a50040050041411401040040400001451) 0 (by decide +kernel)))) (.split 0 (.split 0 (.block (.absolute 7 0x8c0022f008b8022d008b0022b008a80229008a0022700898022500890022300888022110110400114004000410404110400100) 0 (by decide +kernel)) (.block (.absolute 7 0x8f8023d008f0023b008e80239008e00237008d80235008d00233008c8023101005000041100040141000004104040) 0 (by decide +kernel))) (.split 0 (.block (.absolute 7 0x2500093c024e00934024c0092c024a00924024800918024500910024300908024100900023f40000440050450440001011000401440) 0 (by decide +kernel)) (.block (.absolute 7 0x2600097c025e00970025b00968025900960025700958025500950025300948025114004100010500000414104500100000) 0 (by decide +kernel))))))) (.split 0 (.split 0 (.split 0 (.split 0 (.split 0 (.block (.absolute 7 0x9b8026d009b0026b009a80269009a0026700998026500990026300988026105040100000100005100041140004004) 0 (by decide +kernel)) (.block (.absolute 7 0xa00027f009f8027d009f0027b009e80279009e00275009d00273009c80271009c0026f10050040000001010401401410050050) 0 (by decide +kernel))) (.split 0 (.block (.absolute 7 0x28d00a30028b00a28028900a20028700a18028500a10028300a08028100004104410000500100104000100410) 0 (by decide +kernel)) (.block (.absolute 7 0xa78029d00a70029b00a68029800a5c029600a54029400a4c029200a44029000a3c028e04104040004100140000045104001005) 0 (by decide +kernel)))) (.split 0 (.split 0 (.block (.absolute 7 0xac002af00ab802ad00ab002ab00aa402a800a9c02a600a9402a400a8c02a100a80029f11050000400400410041050450001000) 0 (by decide +kernel)) (.block (.absolute 7 0xaf002bb00ae802b900ae002b700ad802b500ad002b300ac802b110000000400110014114400000404000) 0 (by decide +kernel))) (.split 0 (.block (.absolute 7 0xb3002cb00b2802c900b2002c700b1802c500b1002c300b0802c100b0002bf00af802bd04001140104041140040104001001040) 0 (by decide +kernel)) (.block (.absolute 7 0xb8002de00b7402dc00b6c02da00b6002d700b5802d500b5002d300b4802d100b4002cf00b3802cd41041400411000040400400050050441) 0 (by decide +kernel))))) (.split 0 (.split 0 (.split 0 (.block (.absolute 7 0xbb002eb00ba802e900ba002e700b9802e500b9002e300b8802e100114400010010100404400104000000) 0 (by decide +kernel)) (.block (.absolute 7 0x2f700bd802f500bd002f300bc802f100bc002ef00bb802ed00000044001004001041000141001000) 0 (by decide +kernel))) (.split 0 (.block (.absolute 7 0x30a00c24030800c1c030600c14030400c0c030200c04030000bfc02fe00bf402fc00bec02fa00be402f850000450400001051040051040410410) 0 (by decide +kernel)) (.block (.absolute 7 0xc5c031500c50031300c48031100c40030f00c38030d00c30030b00400000004010110410000004414004) 0 (by decide +kernel)))) (.split 0 (.split 0 (.block (.absolute 7 0xca8032900ca0032700c98032500c90032300c88032100c80031f00c74031c00c6c031a00c64031800105100001040101104001005144140) 0 (by decide +kernel)) (.block (.absolute 7 0xcf0033b00ce8033900ce0033700cd8033500cd0033300cc8033100cc0032f00cb8032d00cb0032b01401411050440041010410040440000) 0 (by decide +kernel))) (.split 0 (.block (.absolute 7 0xd18034500d10034300d08034100d00033f00cf8033d04400004100000010004004400004100) 0 (by decide +kernel)) (.block (.absolute 7 0xd60035700d54035400d4c035200d44035000d38034d00d30034b00d28034900d20034740140101001005004104001044101000) 0 (by decide +kernel)))))) (.split 0 (.split 0 (.split 0 (.split 0 (.block (.absolute 7 0x36900da0036700d98036500d8c036200d84036000d7c035d00d70035b00d68035950410040001011040450000010040040) 0 (by decide +kernel)) (.block (.absolute 7 0xdec037a00de4037800ddc037600dd4037400dcc037200dc4037000dbc036e00db4036c00dac036a10100410414100410104104014004010) 0 (by decide +kernel))) (.split 0 (.block (.absolute 7 0x38400e0c038200e04038000dfc037e00df4037c01000000040101100005000004100000) 0 (by decide +kernel)) (.block (.absolute 7 0xe4c039200e44039000e3c038d00e30038b00e28038900e20038700e18038510001000040040400011050401440001) 0 (by decide +kernel)))) (.split 0 (.split 0 (.block (.absolute 7 0xe9003a300e8803a100e80039f00e78039d00e6c039a00e64039800e5c039600e54039414000500000110004010500500410014) 0 (by decide +kernel)) (.block (.absolute 7 0xed003b300ec803b100ec003af00eb803ad00eb003ab00ea803a900ea003a700e9803a544040004005041000101144000040140) 0 (by decide +kernel))) (.split 0 (.block (.absolute 7 0xf1403c400f0c03c200f0403c000efc03be00ef403bb00ee803b900ee003b700ed803b540040410011040410441401400000010) 0 (by decide +kernel)) (.block (.absolute 7 0x3d100f4003ce00f3403cc00f2c03ca00f2403c800f1c03c600404000014100104000004010010004) 0 (by decide +kernel))))) (.split 0 (.split 0 (.split 0 (.block (.absolute 7 0x3df00f7803dd00f7003db00f6803d900f6003d700f5803d400f4c03d200040000001044101004144001040100) 0 (by decide +kernel)) (.block (.absolute 7 0xfac03ea00fa403e800f9c03e600f9403e400f8c03e200f8403e001040001000001000050001401001401) 0 (by decide +kernel))) (.split 0 (.block (.absolute 7 0x3fc00fec03fa00fe403f800fdc03f600fd403f400fcc03f200fc403f000fbc03ee00fb403ec14110104100404014110000504000100) 0 (by decide +kernel)) (.block (.absolute 7 0x40d01030040b0102404070101804050101004030100804010100003ff00ff803fd01100001044000100044005041100140) 0 (by decide +kernel)))) (.split 0 (.split 0 (.block (.absolute 7 0x106c041a0106404180105c04160105404140104c04120104404100103c040e00011000000051001000441000440441) 0 (by decide +kernel)) (.block (.absolute 7 0x42a010a404280109c04260109404240108c04220108404200107c041e01074041c10404004100004510400100100104100) 0 (by decide +kernel))) (.split 0 (.block (.absolute 7 0x435010d00433010c80431010c0042f010b8042d010b0042b04100040000105000100000004005001) 0 (by decide +kernel)) (.block (.absolute 7 0x44501110044301108044101100043f010f8043d010ec043a010e40438010dc043640040441000400000410401011410010) 0 (by decide +kernel)))))))) (.split 0 (.split 0 (.split 0 (.split 0 (.split 0 (.split 0 (.block (.absolute 7 0x1158045501150045301148045101140044f01138044d01130044b01128044901120044610400114400110400004114014010000) 0 (by decide +kernel)) (.block (.absolute 7 0x4640118c046101180045f01178045d01170045b01168045901160045744005044000000140101040100000100) 0 (by decide +kernel))) (.split 0 (.block (.absolute 7 0x46f011b8046d011b0046b011a80469011a0046701198046510040000450041010010000000041000) 0 (by decide +kernel)) (.block (.absolute 7 0x11fc047e011f4047c011ec047a011e40478011dc0476011d40474011cc0472011c4047004110110104000410014400100500010) 0 (by decide +kernel)))) (.split 0 (.split 0 (.block (.absolute 7 0x1240048f01238048d0122c048a0122404880121c04860121404840120c048201204048040140044000044000101041104004104) 0 (by decide +kernel)) (.block (.absolute 7 0x49d01270049b01268049901260049701258049501250049301248049100401011040000001040000450010050) 0 (by decide +kernel))) (.split 0 (.block (.absolute 7 0x12b004ab012a804a9012a004a70129804a40128c04a20128404a00127c049e00000404010500100014414000000504) 0 (by decide +kernel)) (.block (.absolute 7 0x4bb012e804b9012e004b7012d804b5012d004b3012c804b1012c004af012b804ad01044004101001104001104000104004) 0 (by decide +kernel))))) (.split 0 (.split 0 (.split 0 (.block (.absolute 7 0x4ca0132404c80131c04c60131404c40130c04c20130404c0012fc04be012f404bc51000440400010051000010001400410) 0 (by decide +kernel)) (.block (.absolute 7 0x136c04da0136404d80135c04d60135404d40134804d10134004cf0133804cd0133004cb04500000514014100410400104000010) 0 (by decide +kernel))) (.split 0 (.block (.absolute 7 0x4e60139404e40138c04e20138404e00137c04de0137404dc00040000000044041001004001040041) 0 (by decide +kernel)) (.block (.absolute 7 0x4f5013d004f3013c804f1013c004ef013b804ed013b004eb013a804e9013a004e701400001010050001001040050441001) 0 (by decide +kernel)))) (.split 0 (.split 0 (.block (.absolute 7 0x141405040140c0502014040500013fc04fe013f404fc013ec04fa013e404f8013dc04f604004110010404004410014000104410) 0 (by decide +kernel)) (.block (.absolute 7 0x1450051301448051101440050f01438050d01430050b0142805080141c050600104000101005040004100044004005) 0 (by decide +kernel))) (.split 0 (.block (.absolute 7 0x5220148405200147c051d01470051b01468051901460051701458051540441400401410000050000001400000) 0 (by decide +kernel)) (.block (.absolute 7 0x14b8052d014b0052b014a80529014a0052701498052501490052300004004000100110104404014100000) 0 (by decide +kernel)))))) (.split 0 (.split 0 (.split 0 (.split 0 (.block (.absolute 7 0x540014fc053e014f4053c014ec053a014e40538014dc0536014d40533014c80531014c0052f00100041140101005001000144041044) 0 (by decide +kernel)) (.block (.absolute 7 0x1530054b01528054901520054701518054501510054301508054100401000451000011400000040400001) 0 (by decide +kernel))) (.split 0 (.block (.absolute 7 0x1560055701558055501550055301548055101540054f01538054d00104110100000404000000500010014) 0 (by decide +kernel)) (.block (.absolute 7 0x569015a005670159805640158c056201580055f01578055d01570055b01568055900041104005000044000044104004044) 0 (by decide +kernel)))) (.split 0 (.split 0 (.block (.absolute 7 0x15d80574015cc0572015c40570015bc056e015b4056c015ac056a00041410401040000000401010040001) 0 (by decide +kernel)) (.block (.absolute 7 0x1610058301608058101600057f015f8057d015f0057b015e80579015e0057704010404100010100500000010400504) 0 (by decide +kernel))) (.split 0 (.block (.absolute 7 0x59101640058f01638058d01630058b01628058901620058701618058504005100001044005005004000040000) 0 (by decide +kernel)) (.block (.absolute 7 0x59e01674059c0166c059a0166405980165c05960165405940164c059211040440000010001000011401401000) 0 (by decide +kernel))))) (.split 0 (.split 0 (.split 0 (.block (.absolute 7 0x16ac05a9016a005a70169805a50169005a30168805a101680059f00400100014000010110400400404100) 0 (by decide +kernel)) (.block (.absolute 7 0x5bb016e805b9016e005b7016d805b5016d005b3016c805b1016c005af016b405ac40004105040044000044100040040041) 0 (by decide +kernel))) (.split 0 (.block (.absolute 7 0x171405c40170c05c20170405c0016fc05be016f405bc00010011000011040400000050000040) 0 (by decide +kernel)) (.block (.absolute 7 0x173c05ce0173405cc0172c05ca0172405c80171c05c600000000400400500014010110000100) 0 (by decide +kernel)))) (.split 0 (.split 0 (.block (.absolute 7 0x5e00177c05de0177405dc0176c05da0176405d80175c05d60175405d40174c05d20174405d041004000044000004144101041001045) 0 (by decide +kernel)) (.block (.absolute 7 0x17b805ed017b005eb017a805e9017a005e70179805e50179005e30178805e100000440000410050041001410440010) 0 (by decide +kernel))) (.split 0 (.block (.absolute 7 0x17e405f8017d805f5017d005f3017c805f1017c005ef00000000000014110000014000010510) 0 (by decide +kernel)) (.plain (.uniform 0))))))) (.plain (.uniform 0))))
def startQueues := startPackedQueues.expand
def startLast := startPackedLast.expand
def startPacked : PackedShortReplayState :=
  ⟨[], startPackedQueues, startPackedLast, prefixRemainingPrimes⟩
def startState : ShortReplayState := startPacked.expand indexedPrefix

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem startLastEq : startLast = verifiedIndex.lastPositions := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem startPool : PrimePool 111109 indexedPrefix prefixRemainingPrimes := by
  have pool := verifyPrefix_remaining verifiedPrimePool (marks := prefixTable) (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp
      (show prefixTable.all (fun e => 0 < e.1) = true by decide) e he)) checkedPrefixExact
  simpa only [proposedTerms0, List.reverse_reverse] using pool

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem startGuard (lane : ResidueLane) : (startQueues.get lane).checkLeaves
    (fun i d => checkSavedDeadline (shortHistory 12110 indexedPrefix).length
      (verifiedIndex.usedShort 14 12110) (lastAt 14 startLast)
      Nat.primeFactorsList (lane.value i) d) 13 0 = true := by
  cases lane <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem startProtected : savedQueuesProtected 13 12110
    (shortHistory 12110 indexedPrefix) startQueues = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem startPositive : ∀ a ∈ indexedPrefix, 0 < a := by
  have check : indexedPrefix.all (fun a => decide (0 < a)) = true := by decide +kernel
  exact fun a h => of_decide_eq_true (List.all_eq_true.mp check a h)

theorem startLarge (a : ℕ) (member : a ∈ indexedPrefix) (above : 12110 < a) : a.Prime := by
  have trace : PrefixTrace (fun i => prefixTable.lookup i) 9500 indexedPrefix := by
    simpa only [proposedTerms0, List.reverse_reverse] using prefixTrace
  have markBound (i m : ℕ) (mark : prefixTable.lookup i = some m) : m ≤ 12110 := by
    obtain ⟨earlier, later, eq, _⟩ := List.lookup_eq_some_iff.mp mark
    have mem : (i, m) ∈ prefixTable := by rw [eq]; simp
    have checked : prefixTable.all (fun e => decide (e.2 ≤ 12110)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp checked _ mem)
  exact trace.large_prime markBound a member above

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem startSound (profile : PrefixProfile (fun i => packedTable.lookup i) 9500) :
    startState.Sound 13 12110 111109 9500 := by
  have eq : indexedPrefix = build 9500 := by
    symm
    simpa only [proposedTerms0, List.reverse_reverse] using fromPackedProfile profile
  exact ShortReplayState.sound_of_saved_short eq (by decide) (by decide) startPositive startLarge
    startPool verifiedIndex_eq startLastEq startGuard startProtected

namespace NextProfile

open OMA.S_oeis_a381616
def proposedTerms84 : List ℕ := 110569 :: 110573 :: 110581 :: 110587 :: 110597 :: 110603 :: 110609 :: 110623 :: 110629 :: 110641 :: 110647 :: 110651 :: 110681 :: 110711 :: 110729 :: 110731 :: 110749 :: 110753 :: 110771 :: 110777 :: 110807 :: 110813 :: 110819 :: 110821 :: 110849 :: 110863 :: 110879 :: 110881 :: 110899 :: 110909 :: 110917 :: 110921 :: 110923 :: 110927 :: 110933 :: 110939 :: 110947 :: 110951 :: 110969 :: 110977 :: 110989 :: 111029 :: 111031 :: 111043 :: 111049 :: 111053 :: 111091 :: 111103 :: []
def proposedTerms83 : List ℕ := 109063 :: 109073 :: 109097 :: 1007 :: 109103 :: 109111 :: 109121 :: 109133 :: 109139 :: 109141 :: 109147 :: 109159 :: 109169 :: 109171 :: 109199 :: 109201 :: 109211 :: 109229 :: 109253 :: 109267 :: 109279 :: 109297 :: 109303 :: 109313 :: 109321 :: 109331 :: 109357 :: 109363 :: 109367 :: 109379 :: 109387 :: 109391 :: 109397 :: 109423 :: 109433 :: 109441 :: 109451 :: 109453 :: 109469 :: 109471 :: 109481 :: 109507 :: 109517 :: 109519 :: 109537 :: 109541 :: 109547 :: 109567 :: 109579 :: 109583 :: 109589 :: 109597 :: 109609 :: 109619 :: 109621 :: 109639 :: 109661 :: 109663 :: 109673 :: 109717 :: 109721 :: 109741 :: 109751 :: 109789 :: 109793 :: 109807 :: 109819 :: 109829 :: 109831 :: 109841 :: 109843 :: 109847 :: 109849 :: 109859 :: 109873 :: 109883 :: 109891 :: 109897 :: 109903 :: 109913 :: 109919 :: 109937 :: 109943 :: 109961 :: 109987 :: 110017 :: 110023 :: 110039 :: 110051 :: 110059 :: 110063 :: 110069 :: 110083 :: 110119 :: 110129 :: 110161 :: 110183 :: 110221 :: 110233 :: 110237 :: 110251 :: 110261 :: 110269 :: 110273 :: 110281 :: 110291 :: 110311 :: 110321 :: 110323 :: 110339 :: 110359 :: 110419 :: 553 :: 110431 :: 110437 :: 110441 :: 110459 :: 110477 :: 110479 :: 110491 :: 110501 :: 110503 :: 110527 :: 110533 :: 110543 :: 110557 :: 110563 :: 110567 :: proposedTerms84
def proposedTerms82 : List ℕ := 107641 :: 107647 :: 107671 :: 107687 :: 107693 :: 107699 :: 107713 :: 107717 :: 107719 :: 107741 :: 107747 :: 107761 :: 107773 :: 107777 :: 107791 :: 107827 :: 107837 :: 107839 :: 107843 :: 107857 :: 107867 :: 107873 :: 107881 :: 107897 :: 107903 :: 107923 :: 107927 :: 107941 :: 107951 :: 107971 :: 107981 :: 107999 :: 108007 :: 108011 :: 108013 :: 108023 :: 108037 :: 108041 :: 108061 :: 108079 :: 108089 :: 108107 :: 108109 :: 108127 :: 108131 :: 108139 :: 108161 :: 108179 :: 108187 :: 108191 :: 108193 :: 108203 :: 108211 :: 108217 :: 108223 :: 108233 :: 108247 :: 108263 :: 108271 :: 108287 :: 108289 :: 108293 :: 108301 :: 108343 :: 108347 :: 108359 :: 108377 :: 108379 :: 108401 :: 108413 :: 108421 :: 108439 :: 108457 :: 108461 :: 108463 :: 108497 :: 108499 :: 108503 :: 108517 :: 108529 :: 108533 :: 108541 :: 108553 :: 108557 :: 108571 :: 108587 :: 108631 :: 108637 :: 108643 :: 108649 :: 108677 :: 108707 :: 108709 :: 108727 :: 108739 :: 108751 :: 108761 :: 108769 :: 108791 :: 108793 :: 108799 :: 108803 :: 108821 :: 108827 :: 108863 :: 108869 :: 108877 :: 108881 :: 108883 :: 108887 :: 108893 :: 108907 :: 108917 :: 108923 :: 108929 :: 108943 :: 108947 :: 108949 :: 108959 :: 108961 :: 198 :: 108967 :: 108971 :: 108991 :: 109001 :: 109013 :: 109037 :: 109049 :: proposedTerms83
def proposedTerms81 : List ℕ := 106181 :: 106187 :: 106189 :: 106207 :: 106213 :: 106217 :: 106219 :: 106243 :: 106261 :: 106273 :: 106277 :: 106279 :: 106291 :: 106297 :: 106303 :: 106307 :: 106319 :: 106321 :: 106331 :: 106349 :: 106357 :: 106363 :: 106367 :: 106373 :: 106391 :: 106397 :: 106411 :: 106417 :: 106427 :: 106433 :: 106441 :: 106451 :: 106453 :: 106487 :: 106501 :: 106531 :: 106537 :: 106541 :: 106543 :: 106591 :: 106619 :: 106621 :: 106627 :: 106637 :: 106649 :: 106657 :: 106661 :: 106663 :: 106669 :: 192 :: 106681 :: 106693 :: 106699 :: 106703 :: 106721 :: 106727 :: 106739 :: 106747 :: 106751 :: 106753 :: 106759 :: 106781 :: 106783 :: 106787 :: 106801 :: 415 :: 106823 :: 106853 :: 106859 :: 106861 :: 106867 :: 106871 :: 106877 :: 106903 :: 106907 :: 106921 :: 106937 :: 106949 :: 106957 :: 106961 :: 106963 :: 106979 :: 106993 :: 107021 :: 107033 :: 107053 :: 107057 :: 107069 :: 107071 :: 107077 :: 107089 :: 107099 :: 107101 :: 107119 :: 107123 :: 107137 :: 107171 :: 107183 :: 107197 :: 1363 :: 107201 :: 107209 :: 107227 :: 107243 :: 107251 :: 107269 :: 107273 :: 107279 :: 107309 :: 107323 :: 107339 :: 107347 :: 107351 :: 107357 :: 107377 :: 107441 :: 107449 :: 107453 :: 107467 :: 107473 :: 107507 :: 107509 :: 107563 :: 107581 :: 107599 :: 107603 :: 107609 :: 107621 :: proposedTerms82
def proposedTerms80 : List ℕ := 104681 :: 104683 :: 104693 :: 104701 :: 104707 :: 104711 :: 104717 :: 104723 :: 104729 :: 104743 :: 104759 :: 104761 :: 104773 :: 104779 :: 104789 :: 104801 :: 104803 :: 104827 :: 104831 :: 104849 :: 104851 :: 104869 :: 104879 :: 104891 :: 104911 :: 104917 :: 104933 :: 104947 :: 104953 :: 104959 :: 104971 :: 104987 :: 104999 :: 105019 :: 105023 :: 105031 :: 105037 :: 105071 :: 105097 :: 105107 :: 105137 :: 105143 :: 105167 :: 105173 :: 105199 :: 105211 :: 105227 :: 105229 :: 105239 :: 105251 :: 105253 :: 105263 :: 105269 :: 105277 :: 105319 :: 105323 :: 105331 :: 781 :: 105337 :: 105341 :: 105359 :: 105361 :: 105367 :: 105373 :: 105379 :: 105389 :: 105397 :: 105401 :: 105407 :: 105437 :: 105449 :: 105467 :: 105491 :: 105499 :: 105503 :: 105509 :: 105517 :: 105527 :: 105529 :: 105533 :: 105541 :: 105557 :: 105563 :: 105601 :: 105607 :: 105613 :: 105619 :: 105649 :: 105653 :: 105667 :: 105673 :: 105683 :: 105691 :: 105701 :: 105727 :: 105733 :: 105751 :: 105761 :: 105767 :: 105769 :: 105817 :: 105829 :: 105863 :: 105871 :: 105883 :: 105899 :: 105907 :: 105913 :: 105929 :: 105943 :: 105953 :: 105967 :: 105971 :: 105977 :: 105983 :: 105997 :: 106013 :: 106019 :: 106031 :: 106033 :: 106087 :: 106103 :: 106109 :: 106121 :: 1003 :: 106123 :: 106129 :: 106163 :: proposedTerms81
def proposedTerms79 : List ℕ := 103171 :: 103177 :: 103183 :: 103217 :: 103231 :: 103237 :: 103289 :: 103291 :: 103307 :: 103319 :: 103333 :: 103349 :: 103357 :: 103387 :: 103391 :: 103393 :: 103399 :: 103409 :: 103421 :: 103423 :: 103451 :: 103457 :: 103471 :: 103483 :: 103511 :: 1681 :: 103529 :: 103549 :: 103553 :: 103561 :: 103567 :: 103573 :: 103577 :: 103583 :: 103591 :: 103613 :: 103619 :: 103643 :: 103651 :: 103657 :: 103669 :: 103681 :: 103687 :: 103699 :: 103703 :: 103723 :: 103769 :: 103787 :: 103801 :: 103811 :: 103813 :: 103837 :: 103841 :: 103843 :: 103867 :: 103889 :: 103903 :: 103913 :: 103919 :: 103951 :: 103963 :: 103967 :: 103969 :: 103979 :: 103981 :: 103991 :: 103993 :: 103997 :: 104003 :: 104009 :: 273 :: 104021 :: 104033 :: 104047 :: 104053 :: 104059 :: 104087 :: 104089 :: 104107 :: 104113 :: 104119 :: 104123 :: 104147 :: 104149 :: 104161 :: 104173 :: 104179 :: 104183 :: 104207 :: 104231 :: 104233 :: 104239 :: 104243 :: 104281 :: 104287 :: 104297 :: 104309 :: 104311 :: 104323 :: 104327 :: 104347 :: 104369 :: 104381 :: 104383 :: 104393 :: 104399 :: 104417 :: 104459 :: 104471 :: 104473 :: 104479 :: 104491 :: 206 :: 104513 :: 104527 :: 104537 :: 104543 :: 104549 :: 104551 :: 104561 :: 104579 :: 104593 :: 104597 :: 104623 :: 104639 :: 104651 :: 104659 :: 104677 :: proposedTerms80
def proposedTerms78 : List ℕ := 101719 :: 101723 :: 101737 :: 101741 :: 101747 :: 101749 :: 101771 :: 101789 :: 101797 :: 101807 :: 101833 :: 101837 :: 101839 :: 101863 :: 101869 :: 101873 :: 101879 :: 101891 :: 101917 :: 101921 :: 101929 :: 101939 :: 101957 :: 101963 :: 101977 :: 101987 :: 101999 :: 102001 :: 102013 :: 102019 :: 102023 :: 102031 :: 102043 :: 200 :: 102059 :: 102061 :: 102071 :: 102077 :: 102079 :: 102101 :: 102103 :: 102107 :: 102121 :: 102139 :: 102149 :: 102161 :: 102181 :: 102191 :: 102197 :: 102199 :: 102203 :: 102217 :: 102229 :: 102233 :: 102241 :: 102251 :: 102253 :: 102259 :: 102293 :: 102299 :: 102301 :: 102317 :: 102329 :: 102337 :: 102359 :: 102367 :: 102397 :: 102407 :: 102409 :: 102433 :: 102437 :: 102451 :: 102461 :: 102481 :: 102497 :: 102499 :: 102503 :: 102523 :: 102533 :: 102539 :: 102547 :: 102551 :: 102559 :: 102563 :: 102587 :: 102593 :: 102607 :: 102611 :: 102643 :: 102647 :: 102653 :: 102667 :: 102673 :: 102677 :: 102679 :: 102701 :: 102761 :: 102763 :: 102769 :: 102793 :: 102797 :: 102811 :: 102829 :: 102841 :: 102859 :: 102871 :: 102877 :: 102881 :: 102911 :: 102913 :: 102929 :: 102931 :: 102953 :: 102967 :: 102983 :: 103001 :: 103007 :: 103043 :: 103049 :: 103067 :: 103069 :: 103079 :: 103087 :: 103091 :: 103093 :: 103099 :: 103123 :: 103141 :: proposedTerms79
def proposedTerms77 : List ℕ := 100279 :: 100291 :: 100297 :: 100313 :: 100333 :: 100343 :: 100357 :: 100361 :: 100363 :: 100379 :: 100391 :: 100393 :: 100403 :: 100411 :: 100417 :: 100447 :: 100459 :: 100469 :: 100483 :: 100493 :: 100501 :: 100511 :: 100517 :: 100519 :: 100523 :: 100537 :: 100547 :: 100549 :: 100559 :: 100591 :: 100609 :: 100613 :: 100621 :: 100649 :: 100669 :: 100673 :: 100693 :: 100699 :: 100703 :: 100733 :: 100741 :: 100747 :: 100769 :: 100787 :: 100799 :: 100801 :: 100811 :: 100823 :: 100829 :: 100847 :: 100853 :: 100907 :: 279 :: 100913 :: 100927 :: 100931 :: 100937 :: 100943 :: 100957 :: 100981 :: 100987 :: 100999 :: 101009 :: 101021 :: 101027 :: 101051 :: 101063 :: 101081 :: 101089 :: 101107 :: 101111 :: 101113 :: 101117 :: 101119 :: 101141 :: 101149 :: 101159 :: 101161 :: 101173 :: 101183 :: 101197 :: 101203 :: 101207 :: 101209 :: 101221 :: 101267 :: 101273 :: 101279 :: 101281 :: 101287 :: 101293 :: 101323 :: 101333 :: 101341 :: 101347 :: 101359 :: 101363 :: 101377 :: 101383 :: 101399 :: 101411 :: 101419 :: 101429 :: 101449 :: 101467 :: 101477 :: 101483 :: 101489 :: 101501 :: 101503 :: 101513 :: 101527 :: 101531 :: 101533 :: 101537 :: 101561 :: 101573 :: 101581 :: 101599 :: 101603 :: 101611 :: 101627 :: 101641 :: 101653 :: 101663 :: 101681 :: 101693 :: 101701 :: proposedTerms78
def proposedTerms76 : List ℕ := 98849 :: 98867 :: 98869 :: 98873 :: 98887 :: 98893 :: 98897 :: 98899 :: 98909 :: 98911 :: 98927 :: 98929 :: 98939 :: 98947 :: 98953 :: 98963 :: 98981 :: 98993 :: 98999 :: 99013 :: 99017 :: 99023 :: 99041 :: 99053 :: 99079 :: 99083 :: 99089 :: 99103 :: 99109 :: 99119 :: 99131 :: 99133 :: 99137 :: 99139 :: 99149 :: 99173 :: 99181 :: 99191 :: 99223 :: 99233 :: 99241 :: 99251 :: 99257 :: 99259 :: 99277 :: 99289 :: 99317 :: 99347 :: 99349 :: 99367 :: 99371 :: 99377 :: 99391 :: 99397 :: 99401 :: 99409 :: 99431 :: 99439 :: 99469 :: 99487 :: 99497 :: 99523 :: 99527 :: 99529 :: 99551 :: 99559 :: 99563 :: 99571 :: 99577 :: 99581 :: 99607 :: 99611 :: 99623 :: 99643 :: 99661 :: 99667 :: 99679 :: 99689 :: 99707 :: 99709 :: 99713 :: 99719 :: 99721 :: 99733 :: 99761 :: 99767 :: 99787 :: 99793 :: 196 :: 99809 :: 99817 :: 99823 :: 99829 :: 99833 :: 99839 :: 99859 :: 99871 :: 99877 :: 99881 :: 99901 :: 99907 :: 99923 :: 99929 :: 99961 :: 99971 :: 99989 :: 99991 :: 100003 :: 100019 :: 100043 :: 100049 :: 100057 :: 100069 :: 100103 :: 100109 :: 100129 :: 100151 :: 100153 :: 100169 :: 100183 :: 100189 :: 100193 :: 793 :: 100207 :: 100213 :: 100237 :: 100267 :: 100271 :: proposedTerms77
def proposedTerms75 : List ℕ := 97327 :: 97367 :: 97369 :: 97373 :: 97379 :: 97381 :: 97387 :: 97397 :: 97423 :: 97429 :: 97441 :: 97453 :: 97459 :: 97463 :: 97499 :: 97501 :: 97511 :: 97523 :: 97547 :: 190 :: 97549 :: 97553 :: 97561 :: 97571 :: 97577 :: 97579 :: 97583 :: 97607 :: 267 :: 97609 :: 97613 :: 97649 :: 97651 :: 97673 :: 97687 :: 97711 :: 97729 :: 97771 :: 97777 :: 97787 :: 97789 :: 97813 :: 97829 :: 97841 :: 97843 :: 97847 :: 97849 :: 97859 :: 97861 :: 97871 :: 97879 :: 97883 :: 97919 :: 97927 :: 97931 :: 97943 :: 97961 :: 97967 :: 97973 :: 97987 :: 98009 :: 98011 :: 98017 :: 98041 :: 98047 :: 98057 :: 98081 :: 98101 :: 98123 :: 98129 :: 98143 :: 98179 :: 98207 :: 98213 :: 98221 :: 98227 :: 98251 :: 98257 :: 98269 :: 98297 :: 98299 :: 98317 :: 98321 :: 98323 :: 98327 :: 98347 :: 98369 :: 98377 :: 98387 :: 98389 :: 98407 :: 98411 :: 98419 :: 98429 :: 98443 :: 98453 :: 98459 :: 98467 :: 98473 :: 98479 :: 98491 :: 98507 :: 98519 :: 98533 :: 98543 :: 98561 :: 98563 :: 98573 :: 98597 :: 98621 :: 98627 :: 98639 :: 98641 :: 98663 :: 98669 :: 98689 :: 98711 :: 98713 :: 98717 :: 98729 :: 98731 :: 98737 :: 98773 :: 98779 :: 98801 :: 98807 :: 98809 :: 98837 :: proposedTerms76
def proposedTerms74 : List ℕ := 95801 :: 95803 :: 95813 :: 95819 :: 95857 :: 95869 :: 95873 :: 95881 :: 95891 :: 95911 :: 95917 :: 95923 :: 95929 :: 95947 :: 95957 :: 95959 :: 95971 :: 95987 :: 95989 :: 96001 :: 96013 :: 96017 :: 96043 :: 96053 :: 96059 :: 96079 :: 96097 :: 96137 :: 96149 :: 96157 :: 96167 :: 96179 :: 96181 :: 96199 :: 96211 :: 96221 :: 96223 :: 96233 :: 96259 :: 96263 :: 96269 :: 96281 :: 96289 :: 737 :: 96293 :: 96323 :: 96329 :: 96331 :: 96337 :: 96353 :: 96377 :: 96401 :: 96419 :: 96431 :: 96443 :: 96451 :: 96457 :: 96461 :: 96469 :: 96479 :: 96487 :: 96493 :: 96497 :: 96517 :: 96527 :: 96553 :: 96557 :: 96581 :: 96587 :: 96589 :: 96601 :: 96643 :: 96661 :: 96667 :: 96671 :: 96697 :: 96703 :: 96731 :: 96737 :: 96739 :: 96749 :: 96757 :: 96763 :: 96769 :: 96779 :: 96787 :: 96797 :: 96799 :: 96821 :: 96823 :: 96827 :: 96847 :: 96851 :: 96857 :: 96893 :: 96907 :: 96911 :: 96931 :: 96953 :: 96959 :: 96973 :: 96979 :: 96989 :: 96997 :: 97001 :: 97003 :: 97007 :: 97021 :: 97039 :: 97073 :: 97081 :: 97103 :: 97117 :: 97127 :: 97151 :: 97157 :: 97159 :: 97169 :: 97171 :: 97177 :: 97187 :: 97213 :: 97231 :: 97241 :: 97259 :: 97283 :: 97301 :: 97303 :: proposedTerms75
def proposedTerms73 : List ℕ := 94441 :: 94447 :: 94463 :: 94477 :: 94483 :: 94513 :: 94529 :: 94531 :: 94541 :: 94543 :: 94547 :: 94559 :: 94561 :: 94573 :: 94583 :: 94597 :: 255 :: 94603 :: 94613 :: 94621 :: 94649 :: 94651 :: 94687 :: 94693 :: 94709 :: 94723 :: 94727 :: 94747 :: 94771 :: 94777 :: 94781 :: 94789 :: 94793 :: 94811 :: 94819 :: 94823 :: 94837 :: 94841 :: 94847 :: 94849 :: 94873 :: 94889 :: 94903 :: 94907 :: 94933 :: 94949 :: 94951 :: 94961 :: 94993 :: 94999 :: 95003 :: 95009 :: 95021 :: 95027 :: 95063 :: 95071 :: 95083 :: 95087 :: 95089 :: 95093 :: 95101 :: 95107 :: 95111 :: 95131 :: 95143 :: 95153 :: 95177 :: 95189 :: 95191 :: 95203 :: 95213 :: 95219 :: 95231 :: 95233 :: 95239 :: 95257 :: 95261 :: 95267 :: 95273 :: 95279 :: 95287 :: 95311 :: 95317 :: 95327 :: 202 :: 95339 :: 95369 :: 95383 :: 95393 :: 95401 :: 95413 :: 95419 :: 95429 :: 95441 :: 95443 :: 95461 :: 95467 :: 95471 :: 95479 :: 95483 :: 95507 :: 95527 :: 95531 :: 95539 :: 95549 :: 95561 :: 95569 :: 95581 :: 95597 :: 95603 :: 95617 :: 95621 :: 95629 :: 95633 :: 95651 :: 95701 :: 95707 :: 95713 :: 95717 :: 989 :: 95723 :: 95731 :: 95737 :: 95747 :: 95773 :: 95783 :: 95789 :: 95791 :: proposedTerms74
def proposedTerms72 : List ℕ := 92987 :: 92993 :: 93001 :: 93047 :: 93053 :: 93059 :: 93077 :: 93083 :: 93089 :: 194 :: 93097 :: 93103 :: 93113 :: 93131 :: 93133 :: 93139 :: 93151 :: 93169 :: 93179 :: 93187 :: 93199 :: 93229 :: 93239 :: 93241 :: 93251 :: 93253 :: 93257 :: 93263 :: 93281 :: 93283 :: 93287 :: 93307 :: 93319 :: 93323 :: 93329 :: 93337 :: 93371 :: 93377 :: 93383 :: 93407 :: 93419 :: 93427 :: 93463 :: 93479 :: 93481 :: 93487 :: 93491 :: 93493 :: 93497 :: 93503 :: 93523 :: 93529 :: 93553 :: 93557 :: 93559 :: 93563 :: 93581 :: 93601 :: 93607 :: 93629 :: 93637 :: 93683 :: 93701 :: 93703 :: 93719 :: 93739 :: 93761 :: 93763 :: 93787 :: 93809 :: 93811 :: 93827 :: 93851 :: 93871 :: 93887 :: 93889 :: 93893 :: 93901 :: 93911 :: 93913 :: 93923 :: 93937 :: 511 :: 93941 :: 93949 :: 93967 :: 93971 :: 93979 :: 93983 :: 93997 :: 94007 :: 94009 :: 94033 :: 94049 :: 94057 :: 94063 :: 94079 :: 94099 :: 94109 :: 94111 :: 94117 :: 94121 :: 94151 :: 94153 :: 94169 :: 94201 :: 94207 :: 94219 :: 94229 :: 94253 :: 94261 :: 94273 :: 94291 :: 94307 :: 94309 :: 94321 :: 94327 :: 94331 :: 94343 :: 94349 :: 94351 :: 94379 :: 94397 :: 94399 :: 94421 :: 94427 :: 94433 :: 94439 :: proposedTerms73
def proposedTerms71 : List ℕ := 91631 :: 91639 :: 1369 :: 91673 :: 91691 :: 91703 :: 91711 :: 91733 :: 91753 :: 91757 :: 91771 :: 91781 :: 91801 :: 91807 :: 91811 :: 261 :: 901 :: 91813 :: 91823 :: 91837 :: 91841 :: 91867 :: 91873 :: 91909 :: 91921 :: 91939 :: 91943 :: 91951 :: 91957 :: 91961 :: 91967 :: 91969 :: 91997 :: 92003 :: 92009 :: 92033 :: 92041 :: 92051 :: 92077 :: 92083 :: 92107 :: 92111 :: 92119 :: 92143 :: 92153 :: 92173 :: 92177 :: 92179 :: 92189 :: 92203 :: 92219 :: 92221 :: 92227 :: 92233 :: 92237 :: 92243 :: 92251 :: 92269 :: 92297 :: 92311 :: 92317 :: 92333 :: 92347 :: 92353 :: 92357 :: 92363 :: 92369 :: 92377 :: 92381 :: 92383 :: 92387 :: 92399 :: 92401 :: 92413 :: 92419 :: 92431 :: 92459 :: 92461 :: 92467 :: 92479 :: 92489 :: 92503 :: 92507 :: 92551 :: 92557 :: 92567 :: 92569 :: 92581 :: 92593 :: 92623 :: 92627 :: 92639 :: 92641 :: 92647 :: 92657 :: 92669 :: 92671 :: 92681 :: 92683 :: 92693 :: 92699 :: 92707 :: 92717 :: 92723 :: 92737 :: 92753 :: 92761 :: 92767 :: 92779 :: 92789 :: 92791 :: 92801 :: 92809 :: 92821 :: 92831 :: 92849 :: 92857 :: 92861 :: 92863 :: 92867 :: 92893 :: 92899 :: 92921 :: 92927 :: 92941 :: 92951 :: 92957 :: 92959 :: proposedTerms72
def proposedTerms70 : List ℕ := 90187 :: 90191 :: 90197 :: 90199 :: 90203 :: 90217 :: 90227 :: 90239 :: 90247 :: 90263 :: 90271 :: 90281 :: 90289 :: 90313 :: 90353 :: 90359 :: 90371 :: 90373 :: 90379 :: 90397 :: 90401 :: 90403 :: 90407 :: 90437 :: 90439 :: 90469 :: 90473 :: 90481 :: 90499 :: 90511 :: 90523 :: 90527 :: 90529 :: 90533 :: 90547 :: 90583 :: 90599 :: 90617 :: 90619 :: 90631 :: 90641 :: 90647 :: 90659 :: 90677 :: 90679 :: 90697 :: 90703 :: 90709 :: 90731 :: 90749 :: 90787 :: 90793 :: 90803 :: 90821 :: 90823 :: 90833 :: 90841 :: 90847 :: 90863 :: 90887 :: 90901 :: 90907 :: 90911 :: 90917 :: 90931 :: 90947 :: 90971 :: 90977 :: 90989 :: 90997 :: 188 :: 91009 :: 91019 :: 91033 :: 91079 :: 91081 :: 91097 :: 91099 :: 91121 :: 91127 :: 91129 :: 91139 :: 91141 :: 91151 :: 91153 :: 91159 :: 91163 :: 91183 :: 91193 :: 91199 :: 395 :: 91229 :: 91237 :: 91243 :: 91249 :: 91253 :: 767 :: 91283 :: 91291 :: 91297 :: 91303 :: 91309 :: 91331 :: 91367 :: 91369 :: 91373 :: 91381 :: 91387 :: 91393 :: 91397 :: 91411 :: 91423 :: 91433 :: 91453 :: 91457 :: 91459 :: 91463 :: 91493 :: 91499 :: 91513 :: 91529 :: 91541 :: 91571 :: 91573 :: 91577 :: 91583 :: 91591 :: 91621 :: proposedTerms71
def proposedTerms69 : List ℕ := 88843 :: 88853 :: 88861 :: 88867 :: 88873 :: 88883 :: 88897 :: 88903 :: 88919 :: 186 :: 88937 :: 88951 :: 88969 :: 88993 :: 88997 :: 89003 :: 89009 :: 89017 :: 89021 :: 89041 :: 89051 :: 89057 :: 89069 :: 89071 :: 89083 :: 89087 :: 89101 :: 89107 :: 89113 :: 89119 :: 89123 :: 89137 :: 89153 :: 89189 :: 89203 :: 89209 :: 89213 :: 89227 :: 89231 :: 89237 :: 89261 :: 89269 :: 89273 :: 89293 :: 89303 :: 89317 :: 89329 :: 89363 :: 89371 :: 89381 :: 89387 :: 89393 :: 89399 :: 89413 :: 89417 :: 89431 :: 89443 :: 89449 :: 89459 :: 89477 :: 89491 :: 89501 :: 89513 :: 89519 :: 89521 :: 89527 :: 89533 :: 89561 :: 89563 :: 89567 :: 89591 :: 89597 :: 89599 :: 89603 :: 89611 :: 89627 :: 89633 :: 89653 :: 89657 :: 89659 :: 89669 :: 89671 :: 89681 :: 89689 :: 89753 :: 89759 :: 89767 :: 89779 :: 89783 :: 89797 :: 89809 :: 89819 :: 89821 :: 89833 :: 89839 :: 89849 :: 89867 :: 89891 :: 89897 :: 89899 :: 89909 :: 89917 :: 89923 :: 89939 :: 89959 :: 89963 :: 89977 :: 89983 :: 89989 :: 90001 :: 90007 :: 90011 :: 90017 :: 90019 :: 90023 :: 90031 :: 90053 :: 90059 :: 90067 :: 90071 :: 90073 :: 90089 :: 90107 :: 90121 :: 90127 :: 90149 :: 90163 :: 90173 :: proposedTerms70
def proposedTerms68 : List ℕ := 87323 :: 87337 :: 87359 :: 87383 :: 87403 :: 87407 :: 87421 :: 87427 :: 87433 :: 87443 :: 87473 :: 87481 :: 87491 :: 87509 :: 87511 :: 87517 :: 87523 :: 87539 :: 87541 :: 87547 :: 87553 :: 87557 :: 87559 :: 87583 :: 87587 :: 87589 :: 87613 :: 87623 :: 87629 :: 87631 :: 87641 :: 87643 :: 87649 :: 87671 :: 87679 :: 87683 :: 87691 :: 87697 :: 87701 :: 87719 :: 87721 :: 87739 :: 87743 :: 87751 :: 87767 :: 87793 :: 87797 :: 87803 :: 87811 :: 87833 :: 87853 :: 87869 :: 87877 :: 87881 :: 87887 :: 87911 :: 87917 :: 87931 :: 87943 :: 87959 :: 87961 :: 87973 :: 87977 :: 87991 :: 88001 :: 88003 :: 88007 :: 88019 :: 88037 :: 88069 :: 88079 :: 88093 :: 88117 :: 671 :: 88129 :: 88169 :: 88177 :: 88211 :: 88223 :: 88237 :: 88241 :: 88259 :: 497 :: 88261 :: 88289 :: 88301 :: 88321 :: 88327 :: 88337 :: 88339 :: 88379 :: 88397 :: 88411 :: 88423 :: 88427 :: 88463 :: 88469 :: 88471 :: 88493 :: 88499 :: 88513 :: 88523 :: 88547 :: 88589 :: 88591 :: 88607 :: 88609 :: 88643 :: 88651 :: 88657 :: 88661 :: 88663 :: 88667 :: 88681 :: 88721 :: 88729 :: 88741 :: 88747 :: 88771 :: 88789 :: 88793 :: 88799 :: 88801 :: 88807 :: 88811 :: 88813 :: 88817 :: 88819 :: proposedTerms69
def proposedTerms67 : List ℕ := 85843 :: 85847 :: 85853 :: 85889 :: 85903 :: 85909 :: 85931 :: 85933 :: 85991 :: 85999 :: 86011 :: 86017 :: 86027 :: 86029 :: 86069 :: 86077 :: 86083 :: 86111 :: 86113 :: 86117 :: 86131 :: 86137 :: 86143 :: 86161 :: 86171 :: 86179 :: 86183 :: 86197 :: 86201 :: 86209 :: 86239 :: 86243 :: 86249 :: 86257 :: 86263 :: 86269 :: 86287 :: 86291 :: 86293 :: 86297 :: 86311 :: 86323 :: 86341 :: 86351 :: 86353 :: 86357 :: 86369 :: 86371 :: 86381 :: 86389 :: 86399 :: 86413 :: 86423 :: 86441 :: 86453 :: 86461 :: 86467 :: 86477 :: 86491 :: 86501 :: 86509 :: 86531 :: 86533 :: 86539 :: 86561 :: 86573 :: 86579 :: 86587 :: 86599 :: 86627 :: 86629 :: 86677 :: 86689 :: 86693 :: 86711 :: 86719 :: 86729 :: 86743 :: 180 :: 86753 :: 86767 :: 86771 :: 86783 :: 86813 :: 86837 :: 86843 :: 86851 :: 86857 :: 86861 :: 86869 :: 86923 :: 86927 :: 86929 :: 86939 :: 86951 :: 86959 :: 86969 :: 86981 :: 86993 :: 87011 :: 87013 :: 87037 :: 87041 :: 87049 :: 87071 :: 87083 :: 87103 :: 87107 :: 87119 :: 87121 :: 87133 :: 87149 :: 87151 :: 87179 :: 87181 :: 87187 :: 87211 :: 87221 :: 87223 :: 87251 :: 87253 :: 87257 :: 87277 :: 87281 :: 87293 :: 87299 :: 87313 :: 87317 :: proposedTerms68
def proposedTerms66 : List ℕ := 84407 :: 84421 :: 84431 :: 84437 :: 84443 :: 84449 :: 84457 :: 779 :: 84463 :: 84467 :: 84481 :: 84499 :: 84503 :: 84509 :: 84521 :: 84523 :: 84533 :: 84551 :: 84559 :: 84589 :: 84629 :: 84631 :: 84649 :: 84653 :: 84659 :: 184 :: 84673 :: 84691 :: 84697 :: 84701 :: 84713 :: 84719 :: 84731 :: 84737 :: 84751 :: 84761 :: 84787 :: 84793 :: 84809 :: 84811 :: 84827 :: 84857 :: 84859 :: 84869 :: 84871 :: 84913 :: 84919 :: 84947 :: 84961 :: 84967 :: 84977 :: 84979 :: 84991 :: 85009 :: 85021 :: 85027 :: 85037 :: 85049 :: 85061 :: 85081 :: 85087 :: 85091 :: 85093 :: 85103 :: 85109 :: 85121 :: 85133 :: 85147 :: 85159 :: 85193 :: 85199 :: 85201 :: 85213 :: 85223 :: 85229 :: 85237 :: 85243 :: 85247 :: 85259 :: 85297 :: 85303 :: 85313 :: 85331 :: 85333 :: 85361 :: 85363 :: 85369 :: 85381 :: 85411 :: 85427 :: 85429 :: 85439 :: 85447 :: 85451 :: 85453 :: 85469 :: 85487 :: 85513 :: 85517 :: 85523 :: 85531 :: 85549 :: 85571 :: 85577 :: 85597 :: 85601 :: 85607 :: 85619 :: 85621 :: 85627 :: 85639 :: 85643 :: 85661 :: 85667 :: 85669 :: 85691 :: 85703 :: 85711 :: 85717 :: 85733 :: 85751 :: 85781 :: 85793 :: 85817 :: 85819 :: 85829 :: 85831 :: 85837 :: proposedTerms67
def proposedTerms65 : List ℕ := 82903 :: 82913 :: 82939 :: 82963 :: 82981 :: 82997 :: 83003 :: 83009 :: 83023 :: 83047 :: 83059 :: 83063 :: 83071 :: 83077 :: 83089 :: 83093 :: 83101 :: 83117 :: 83137 :: 83177 :: 83203 :: 83207 :: 83219 :: 83221 :: 83227 :: 83231 :: 83233 :: 83243 :: 83257 :: 83267 :: 83269 :: 83273 :: 83299 :: 83311 :: 83339 :: 83341 :: 83357 :: 83383 :: 83389 :: 83399 :: 83401 :: 83407 :: 83417 :: 83423 :: 83431 :: 83437 :: 83443 :: 83449 :: 83459 :: 83471 :: 83477 :: 83497 :: 83537 :: 83557 :: 83561 :: 83563 :: 83579 :: 83591 :: 83597 :: 83609 :: 83617 :: 83621 :: 83639 :: 83641 :: 83653 :: 83663 :: 83689 :: 83701 :: 83717 :: 83719 :: 83737 :: 83761 :: 83773 :: 83777 :: 83791 :: 83813 :: 83833 :: 83843 :: 83857 :: 83869 :: 83873 :: 83891 :: 83903 :: 83911 :: 83921 :: 83933 :: 83939 :: 83969 :: 83983 :: 83987 :: 365 :: 84011 :: 84017 :: 84047 :: 84053 :: 84059 :: 84061 :: 84067 :: 84089 :: 84121 :: 84127 :: 84131 :: 249 :: 84137 :: 84143 :: 84163 :: 84179 :: 84181 :: 84191 :: 84199 :: 84211 :: 84221 :: 84223 :: 84229 :: 84239 :: 84247 :: 84263 :: 84299 :: 84307 :: 84313 :: 84317 :: 84319 :: 84347 :: 84349 :: 84377 :: 84389 :: 84391 :: 84401 :: proposedTerms66
def proposedTerms64 : List ℕ := 81547 :: 81551 :: 81553 :: 81559 :: 81563 :: 81569 :: 81611 :: 81619 :: 81629 :: 799 :: 81637 :: 81647 :: 81649 :: 81667 :: 81671 :: 81677 :: 81689 :: 81701 :: 81703 :: 81707 :: 81727 :: 81737 :: 81749 :: 81761 :: 81769 :: 81773 :: 81799 :: 81817 :: 81839 :: 81847 :: 81853 :: 81869 :: 81883 :: 81899 :: 81901 :: 81919 :: 81929 :: 81931 :: 81937 :: 81943 :: 81953 :: 81967 :: 81971 :: 81973 :: 82003 :: 82007 :: 82009 :: 82013 :: 82021 :: 82031 :: 82037 :: 82039 :: 82051 :: 82067 :: 82073 :: 82129 :: 82139 :: 82141 :: 82153 :: 82163 :: 82171 :: 82183 :: 82189 :: 82193 :: 82207 :: 82217 :: 82219 :: 82223 :: 82231 :: 82237 :: 82241 :: 82261 :: 82267 :: 82279 :: 82301 :: 82307 :: 82339 :: 82349 :: 82351 :: 82361 :: 82373 :: 82387 :: 82393 :: 82421 :: 82457 :: 82463 :: 82469 :: 82471 :: 82483 :: 82487 :: 82493 :: 82499 :: 82507 :: 82529 :: 82531 :: 82549 :: 182 :: 82559 :: 82561 :: 82567 :: 82571 :: 82591 :: 82601 :: 82609 :: 82613 :: 82619 :: 82633 :: 82651 :: 82657 :: 82699 :: 82721 :: 82723 :: 82727 :: 82729 :: 82757 :: 82759 :: 82763 :: 82781 :: 82787 :: 82793 :: 82799 :: 82811 :: 82813 :: 82837 :: 82847 :: 82883 :: 82889 :: 82891 :: proposedTerms65
def proposedTerms63 : List ℕ := 80167 :: 80173 :: 80177 :: 80191 :: 80207 :: 80209 :: 80221 :: 80231 :: 80233 :: 80239 :: 80251 :: 80263 :: 80273 :: 80279 :: 80287 :: 80309 :: 80317 :: 80329 :: 80341 :: 80347 :: 80363 :: 80369 :: 80387 :: 80407 :: 80429 :: 80447 :: 80449 :: 80471 :: 80473 :: 80489 :: 80491 :: 80513 :: 80527 :: 80537 :: 80557 :: 80567 :: 80599 :: 80603 :: 80611 :: 80621 :: 80627 :: 176 :: 80629 :: 80651 :: 80657 :: 80669 :: 80671 :: 80677 :: 80681 :: 80683 :: 80687 :: 80701 :: 80713 :: 80737 :: 80747 :: 80749 :: 80761 :: 80777 :: 80779 :: 80783 :: 80789 :: 80803 :: 80809 :: 80819 :: 80831 :: 80833 :: 80849 :: 80863 :: 80897 :: 80909 :: 80911 :: 80917 :: 80923 :: 80929 :: 80933 :: 80953 :: 80963 :: 80989 :: 81001 :: 81013 :: 81017 :: 81019 :: 81023 :: 81031 :: 81041 :: 81043 :: 81047 :: 81049 :: 81071 :: 81077 :: 81083 :: 81097 :: 81101 :: 81119 :: 81131 :: 81157 :: 81163 :: 81173 :: 81181 :: 81197 :: 81199 :: 81203 :: 81223 :: 81233 :: 81239 :: 81281 :: 81283 :: 81293 :: 243 :: 81299 :: 81307 :: 81331 :: 81343 :: 81349 :: 81353 :: 81359 :: 81371 :: 81373 :: 81401 :: 81409 :: 81421 :: 81439 :: 81457 :: 81463 :: 81509 :: 81517 :: 81527 :: 81533 :: proposedTerms64
def proposedTerms62 : List ℕ := 78713 :: 78721 :: 78737 :: 78779 :: 78781 :: 78787 :: 78791 :: 78797 :: 78803 :: 78809 :: 78823 :: 78839 :: 78853 :: 78857 :: 78877 :: 78887 :: 78889 :: 78893 :: 78901 :: 78919 :: 78929 :: 78941 :: 78977 :: 78979 :: 78989 :: 79031 :: 79039 :: 79043 :: 79063 :: 79087 :: 79103 :: 79111 :: 79133 :: 79139 :: 79147 :: 79151 :: 79153 :: 79159 :: 79181 :: 79187 :: 79193 :: 79201 :: 79229 :: 79231 :: 79241 :: 79259 :: 79273 :: 79279 :: 79283 :: 79301 :: 79309 :: 79319 :: 79333 :: 79337 :: 79349 :: 79357 :: 79367 :: 79379 :: 79393 :: 79397 :: 79399 :: 79411 :: 79423 :: 79427 :: 79433 :: 79451 :: 79481 :: 79493 :: 79531 :: 79537 :: 79549 :: 79559 :: 79561 :: 79579 :: 79589 :: 79601 :: 79609 :: 79613 :: 79621 :: 79627 :: 79631 :: 79633 :: 79657 :: 79669 :: 79687 :: 79691 :: 79693 :: 79697 :: 79699 :: 79757 :: 79769 :: 79777 :: 79801 :: 79811 :: 79813 :: 79817 :: 79823 :: 79829 :: 79841 :: 79843 :: 79847 :: 79861 :: 79867 :: 79873 :: 79889 :: 79901 :: 79903 :: 79907 :: 355 :: 79939 :: 79943 :: 79967 :: 79973 :: 79979 :: 79987 :: 79997 :: 79999 :: 80021 :: 80039 :: 80051 :: 80071 :: 80077 :: 80107 :: 80111 :: 80141 :: 80147 :: 80149 :: 80153 :: proposedTerms63
def proposedTerms61 : List ℕ := 77323 :: 77339 :: 77347 :: 77351 :: 77359 :: 77369 :: 77377 :: 77383 :: 77417 :: 77419 :: 77431 :: 77447 :: 77471 :: 77477 :: 77479 :: 77489 :: 77491 :: 77509 :: 77513 :: 77521 :: 77527 :: 77543 :: 77549 :: 77551 :: 77557 :: 77563 :: 77569 :: 77573 :: 77587 :: 77591 :: 77611 :: 77617 :: 77621 :: 77641 :: 77647 :: 77659 :: 77681 :: 77687 :: 77689 :: 77699 :: 77711 :: 77713 :: 77719 :: 77723 :: 77731 :: 77743 :: 77747 :: 77761 :: 77773 :: 77783 :: 77797 :: 77801 :: 77813 :: 77839 :: 77849 :: 77863 :: 77867 :: 77893 :: 77899 :: 77929 :: 77933 :: 77951 :: 77969 :: 77977 :: 77983 :: 77999 :: 78007 :: 78017 :: 78031 :: 78041 :: 78049 :: 78059 :: 78079 :: 78101 :: 78121 :: 78137 :: 78139 :: 78157 :: 78163 :: 78167 :: 78173 :: 689 :: 78179 :: 78191 :: 78193 :: 78203 :: 78229 :: 78233 :: 78241 :: 78259 :: 78277 :: 78283 :: 78301 :: 78307 :: 78311 :: 78317 :: 78341 :: 78347 :: 78367 :: 78401 :: 78427 :: 78437 :: 78439 :: 78467 :: 78479 :: 78487 :: 78497 :: 78509 :: 78511 :: 78517 :: 78539 :: 78541 :: 78553 :: 78569 :: 78571 :: 78577 :: 78583 :: 78593 :: 78607 :: 78623 :: 174 :: 78643 :: 78649 :: 78653 :: 469 :: 78691 :: 78697 :: 78707 :: proposedTerms62
def proposedTerms60 : List ℕ := 75853 :: 75869 :: 75883 :: 75913 :: 75931 :: 75937 :: 75941 :: 75967 :: 225 :: 75979 :: 75983 :: 75989 :: 75991 :: 75997 :: 76001 :: 76003 :: 76031 :: 76039 :: 76079 :: 76081 :: 76091 :: 76099 :: 76103 :: 76123 :: 76129 :: 76147 :: 76157 :: 76159 :: 76163 :: 76207 :: 76213 :: 76231 :: 76243 :: 76249 :: 76253 :: 76259 :: 76261 :: 76283 :: 76289 :: 76303 :: 1073 :: 76333 :: 76343 :: 76367 :: 76369 :: 76379 :: 76387 :: 76403 :: 76421 :: 76423 :: 76441 :: 76463 :: 76471 :: 76481 :: 76487 :: 76493 :: 76507 :: 76511 :: 76519 :: 76537 :: 76541 :: 76543 :: 76561 :: 76579 :: 76597 :: 76603 :: 76607 :: 76631 :: 76649 :: 76651 :: 76667 :: 76673 :: 76679 :: 172 :: 76697 :: 76717 :: 76733 :: 76753 :: 76757 :: 76771 :: 76777 :: 76781 :: 76801 :: 76819 :: 76829 :: 76831 :: 76837 :: 76847 :: 76871 :: 76873 :: 76883 :: 76907 :: 76913 :: 76919 :: 76943 :: 76949 :: 76961 :: 76963 :: 76991 :: 77003 :: 77017 :: 77023 :: 77029 :: 77041 :: 77047 :: 77069 :: 77081 :: 77093 :: 77101 :: 77137 :: 77141 :: 77153 :: 77167 :: 77171 :: 77191 :: 77201 :: 77213 :: 77237 :: 77239 :: 77243 :: 77249 :: 77261 :: 77263 :: 77267 :: 77269 :: 77279 :: 77291 :: 77317 :: proposedTerms61
def proposedTerms59 : List ℕ := 74471 :: 74489 :: 74507 :: 74509 :: 74521 :: 74527 :: 74531 :: 74551 :: 74561 :: 74567 :: 74573 :: 74587 :: 74597 :: 74609 :: 74611 :: 74623 :: 74653 :: 74687 :: 74699 :: 74707 :: 74713 :: 74717 :: 74719 :: 74729 :: 74731 :: 74747 :: 74759 :: 74761 :: 178 :: 74771 :: 74779 :: 74797 :: 74821 :: 74827 :: 74831 :: 74843 :: 74857 :: 74861 :: 74869 :: 74873 :: 74887 :: 74891 :: 74897 :: 74903 :: 74923 :: 74929 :: 74933 :: 74941 :: 74959 :: 75011 :: 75013 :: 75017 :: 75029 :: 75037 :: 75041 :: 75079 :: 75083 :: 75109 :: 75133 :: 75149 :: 75161 :: 75167 :: 75169 :: 75181 :: 75193 :: 75209 :: 75211 :: 75217 :: 75223 :: 75227 :: 75239 :: 75253 :: 75269 :: 75277 :: 75289 :: 75307 :: 75323 :: 75329 :: 75337 :: 75347 :: 75353 :: 75367 :: 75377 :: 75389 :: 75391 :: 75401 :: 75403 :: 75407 :: 75431 :: 75437 :: 75479 :: 75503 :: 75511 :: 75521 :: 75527 :: 75533 :: 75539 :: 75541 :: 75553 :: 75557 :: 75571 :: 75577 :: 75583 :: 75611 :: 75617 :: 75619 :: 75629 :: 75641 :: 75653 :: 75659 :: 75679 :: 75683 :: 75689 :: 75703 :: 75707 :: 75709 :: 75721 :: 75731 :: 75743 :: 75767 :: 75773 :: 75781 :: 75787 :: 943 :: 75793 :: 75797 :: 75821 :: 75833 :: proposedTerms60
def proposedTerms58 : List ℕ := 73013 :: 73019 :: 73037 :: 73039 :: 73043 :: 73061 :: 73063 :: 73079 :: 73091 :: 73121 :: 73127 :: 73133 :: 73141 :: 73181 :: 73189 :: 73237 :: 73243 :: 73259 :: 73277 :: 73291 :: 73303 :: 73309 :: 73327 :: 73331 :: 73351 :: 73361 :: 73363 :: 73369 :: 73379 :: 73387 :: 73417 :: 73421 :: 73433 :: 73453 :: 73459 :: 73471 :: 73477 :: 73483 :: 231 :: 73517 :: 817 :: 73523 :: 73529 :: 73547 :: 73553 :: 73561 :: 73571 :: 73583 :: 73589 :: 73597 :: 73607 :: 73609 :: 73613 :: 73637 :: 73643 :: 73651 :: 73673 :: 73679 :: 73681 :: 73693 :: 73699 :: 73709 :: 73721 :: 73727 :: 73751 :: 73757 :: 73771 :: 73783 :: 73819 :: 73823 :: 73847 :: 73849 :: 73859 :: 73867 :: 73877 :: 73883 :: 73897 :: 73907 :: 73939 :: 73943 :: 73951 :: 73961 :: 73973 :: 73999 :: 74017 :: 74021 :: 74027 :: 74047 :: 74051 :: 74071 :: 74077 :: 74093 :: 74099 :: 74101 :: 74131 :: 74143 :: 74149 :: 74159 :: 74161 :: 74167 :: 74177 :: 74189 :: 74197 :: 74201 :: 74203 :: 74209 :: 74219 :: 74231 :: 74257 :: 74279 :: 74287 :: 74293 :: 74297 :: 74311 :: 74317 :: 74323 :: 74353 :: 74357 :: 74363 :: 74377 :: 74381 :: 74383 :: 74411 :: 74413 :: 74419 :: 74441 :: 74449 :: 74453 :: proposedTerms59
def proposedTerms57 : List ℕ := 71663 :: 71671 :: 71693 :: 71699 :: 71707 :: 71711 :: 71713 :: 71719 :: 71741 :: 71761 :: 71777 :: 71789 :: 71807 :: 71809 :: 71821 :: 71837 :: 71843 :: 71849 :: 71861 :: 71867 :: 71879 :: 71881 :: 71887 :: 71899 :: 71909 :: 71917 :: 71933 :: 71941 :: 71947 :: 71963 :: 71971 :: 71983 :: 71987 :: 961 :: 71993 :: 71999 :: 72019 :: 72031 :: 72043 :: 72047 :: 72053 :: 72073 :: 72077 :: 72089 :: 72091 :: 72101 :: 72103 :: 72109 :: 72139 :: 72161 :: 72167 :: 72169 :: 72173 :: 72211 :: 72221 :: 72223 :: 72227 :: 72229 :: 72251 :: 72253 :: 72269 :: 72271 :: 72277 :: 72287 :: 72307 :: 72313 :: 72337 :: 72341 :: 72353 :: 72367 :: 72379 :: 72383 :: 72421 :: 72431 :: 72461 :: 72467 :: 72469 :: 72481 :: 72493 :: 72497 :: 72503 :: 72533 :: 72547 :: 72551 :: 72559 :: 72577 :: 72613 :: 72617 :: 72623 :: 72643 :: 72647 :: 72649 :: 72661 :: 72671 :: 72673 :: 72679 :: 72689 :: 72701 :: 72707 :: 72719 :: 72727 :: 72733 :: 72739 :: 72763 :: 72767 :: 170 :: 72797 :: 72817 :: 72823 :: 72859 :: 72869 :: 72871 :: 72883 :: 72889 :: 72893 :: 72901 :: 72907 :: 72911 :: 72923 :: 72931 :: 72937 :: 72949 :: 72953 :: 72959 :: 72973 :: 72977 :: 72997 :: 73009 :: proposedTerms58
def proposedTerms56 : List ℕ := 70309 :: 70313 :: 70321 :: 70327 :: 70351 :: 70373 :: 70379 :: 70381 :: 70393 :: 70423 :: 70429 :: 70439 :: 70451 :: 70457 :: 70459 :: 70481 :: 70487 :: 70489 :: 70501 :: 70507 :: 70529 :: 70537 :: 70549 :: 70571 :: 70573 :: 70583 :: 70589 :: 70607 :: 70619 :: 70621 :: 70627 :: 583 :: 70639 :: 70657 :: 70663 :: 70667 :: 70687 :: 70709 :: 70717 :: 70729 :: 70753 :: 70769 :: 70783 :: 70793 :: 70823 :: 70841 :: 70843 :: 70849 :: 70853 :: 70867 :: 70877 :: 70879 :: 70891 :: 70901 :: 70913 :: 70919 :: 70921 :: 70937 :: 70949 :: 70951 :: 70957 :: 70969 :: 168 :: 70979 :: 70981 :: 70991 :: 70997 :: 70999 :: 71011 :: 71023 :: 71039 :: 71059 :: 71069 :: 71081 :: 71089 :: 71119 :: 71129 :: 71143 :: 71147 :: 71153 :: 71161 :: 71167 :: 71171 :: 71191 :: 71209 :: 71233 :: 71237 :: 71249 :: 71257 :: 71261 :: 71263 :: 71287 :: 71293 :: 71317 :: 71327 :: 71329 :: 71333 :: 71339 :: 71341 :: 71347 :: 71353 :: 71359 :: 71363 :: 71387 :: 71389 :: 71399 :: 71411 :: 71413 :: 71419 :: 71429 :: 71437 :: 71443 :: 71453 :: 71471 :: 71473 :: 71479 :: 71483 :: 71503 :: 71527 :: 71537 :: 71549 :: 71551 :: 71563 :: 71569 :: 71593 :: 71597 :: 71633 :: 71647 :: proposedTerms57
def proposedTerms55 : List ℕ := 68863 :: 68879 :: 68881 :: 68891 :: 68897 :: 68899 :: 68903 :: 68909 :: 68917 :: 68927 :: 68947 :: 68963 :: 68993 :: 69001 :: 69011 :: 69019 :: 69029 :: 69031 :: 69061 :: 69067 :: 69073 :: 162 :: 69109 :: 69119 :: 69127 :: 69143 :: 69149 :: 69151 :: 69163 :: 69191 :: 69193 :: 69197 :: 69203 :: 69221 :: 69233 :: 69239 :: 69247 :: 69257 :: 69259 :: 69263 :: 69313 :: 69317 :: 69337 :: 69341 :: 69371 :: 69379 :: 69383 :: 69389 :: 69401 :: 69403 :: 69427 :: 69431 :: 69439 :: 69457 :: 69463 :: 69467 :: 69473 :: 69481 :: 69491 :: 69493 :: 69497 :: 69499 :: 69539 :: 69557 :: 69593 :: 69623 :: 69653 :: 69661 :: 69677 :: 69691 :: 69697 :: 69709 :: 69737 :: 69739 :: 69761 :: 69763 :: 69767 :: 69779 :: 69809 :: 69821 :: 69827 :: 69829 :: 69833 :: 69847 :: 69857 :: 69859 :: 69877 :: 69899 :: 69911 :: 69929 :: 69931 :: 69941 :: 69959 :: 69991 :: 69997 :: 70001 :: 70003 :: 70009 :: 70019 :: 70039 :: 70051 :: 70061 :: 70067 :: 70079 :: 70099 :: 70111 :: 70117 :: 70121 :: 70123 :: 70139 :: 70141 :: 70157 :: 70163 :: 70177 :: 70181 :: 70183 :: 70199 :: 70201 :: 70207 :: 70223 :: 70229 :: 70237 :: 70241 :: 70249 :: 70271 :: 325 :: 70289 :: 70297 :: proposedTerms56
def proposedTerms54 : List ℕ := 67421 :: 67427 :: 67429 :: 67433 :: 67447 :: 67453 :: 67477 :: 67481 :: 67489 :: 67493 :: 67499 :: 67511 :: 67523 :: 67531 :: 67537 :: 67547 :: 67559 :: 67567 :: 67577 :: 67579 :: 67589 :: 67601 :: 67607 :: 67619 :: 67631 :: 67651 :: 67679 :: 427 :: 67699 :: 67709 :: 67723 :: 67733 :: 67741 :: 67751 :: 67757 :: 67759 :: 67763 :: 67777 :: 67783 :: 67789 :: 67801 :: 67807 :: 67819 :: 67829 :: 67843 :: 67853 :: 67867 :: 67883 :: 67891 :: 67901 :: 67927 :: 67931 :: 67933 :: 67939 :: 67943 :: 67957 :: 67961 :: 67967 :: 67979 :: 67987 :: 67993 :: 68023 :: 68041 :: 68053 :: 68059 :: 68071 :: 68087 :: 68099 :: 68111 :: 68113 :: 68141 :: 68147 :: 68161 :: 68171 :: 68207 :: 68209 :: 68213 :: 68219 :: 68227 :: 68239 :: 68261 :: 68279 :: 68281 :: 68311 :: 68329 :: 68351 :: 68371 :: 68389 :: 68399 :: 68437 :: 68443 :: 68447 :: 68449 :: 68473 :: 68477 :: 68483 :: 68489 :: 68491 :: 68501 :: 68507 :: 68521 :: 68531 :: 68539 :: 68543 :: 68567 :: 68581 :: 68597 :: 68611 :: 68633 :: 68639 :: 68659 :: 68669 :: 68683 :: 68687 :: 68699 :: 68711 :: 68713 :: 68729 :: 68737 :: 68743 :: 68749 :: 68767 :: 68771 :: 68777 :: 68791 :: 68813 :: 68819 :: 68821 :: proposedTerms55
def proposedTerms53 : List ℕ := 65981 :: 65983 :: 65993 :: 66029 :: 66037 :: 66041 :: 66047 :: 66067 :: 66071 :: 66083 :: 66089 :: 66103 :: 66107 :: 66109 :: 66137 :: 66161 :: 66169 :: 66173 :: 66179 :: 66191 :: 66221 :: 66239 :: 66271 :: 66293 :: 66301 :: 66337 :: 66343 :: 66347 :: 66359 :: 66361 :: 66373 :: 66377 :: 66383 :: 66403 :: 66413 :: 66431 :: 66449 :: 66457 :: 66463 :: 66467 :: 66491 :: 66499 :: 66509 :: 66523 :: 66529 :: 66533 :: 66541 :: 66553 :: 66569 :: 66571 :: 66587 :: 66593 :: 66601 :: 66617 :: 66629 :: 195 :: 66643 :: 66653 :: 66683 :: 66697 :: 66701 :: 66713 :: 66721 :: 66733 :: 66739 :: 66749 :: 66751 :: 66763 :: 66791 :: 66797 :: 66809 :: 66821 :: 66841 :: 66851 :: 66853 :: 66863 :: 66877 :: 66883 :: 66889 :: 66919 :: 66923 :: 66931 :: 66943 :: 66947 :: 66949 :: 66959 :: 66973 :: 66977 :: 67003 :: 67021 :: 67033 :: 67043 :: 67049 :: 67057 :: 67061 :: 67073 :: 67079 :: 67103 :: 67121 :: 67129 :: 67139 :: 67141 :: 67153 :: 67157 :: 67169 :: 67181 :: 67187 :: 67189 :: 67211 :: 67213 :: 67217 :: 67219 :: 67231 :: 67247 :: 166 :: 67261 :: 67271 :: 67273 :: 67289 :: 67307 :: 67339 :: 67343 :: 67349 :: 67369 :: 67391 :: 67399 :: 67409 :: 67411 :: proposedTerms54
def proposedTerms52 : List ℕ := 64613 :: 64621 :: 64627 :: 64633 :: 64661 :: 64663 :: 64667 :: 64679 :: 64693 :: 64709 :: 64717 :: 64747 :: 64763 :: 64781 :: 64783 :: 64793 :: 64811 :: 64817 :: 64849 :: 64853 :: 64871 :: 64877 :: 64879 :: 64891 :: 64901 :: 64919 :: 64921 :: 64927 :: 64937 :: 64951 :: 64969 :: 64997 :: 65003 :: 65011 :: 65027 :: 65029 :: 65033 :: 65053 :: 65063 :: 65071 :: 65089 :: 65099 :: 65101 :: 65111 :: 65119 :: 65123 :: 65129 :: 65141 :: 65147 :: 65167 :: 65171 :: 65173 :: 65179 :: 65183 :: 65203 :: 65213 :: 65239 :: 65257 :: 65267 :: 65269 :: 65287 :: 65293 :: 65309 :: 65323 :: 65327 :: 65353 :: 65357 :: 65371 :: 65381 :: 65393 :: 65407 :: 65413 :: 65419 :: 65423 :: 65437 :: 164 :: 65447 :: 65449 :: 65479 :: 65497 :: 65519 :: 65521 :: 65537 :: 65539 :: 65543 :: 65551 :: 65557 :: 65563 :: 65579 :: 65581 :: 65587 :: 65599 :: 65609 :: 65617 :: 65629 :: 65633 :: 65647 :: 65651 :: 65657 :: 65677 :: 65687 :: 65699 :: 65701 :: 65707 :: 65713 :: 65717 :: 65719 :: 65729 :: 65731 :: 65761 :: 65777 :: 65789 :: 65809 :: 65827 :: 65831 :: 65837 :: 65839 :: 65843 :: 65851 :: 65867 :: 65881 :: 65899 :: 65921 :: 65927 :: 65929 :: 65951 :: 65957 :: 65963 :: proposedTerms53
def proposedTerms51 : List ℕ := 63277 :: 63281 :: 63299 :: 63311 :: 63313 :: 63317 :: 63331 :: 63337 :: 63347 :: 63353 :: 63361 :: 63367 :: 63377 :: 63389 :: 63391 :: 63397 :: 63409 :: 63419 :: 63421 :: 63439 :: 63443 :: 63463 :: 63467 :: 63473 :: 63487 :: 63493 :: 63499 :: 63521 :: 63527 :: 63533 :: 63541 :: 63559 :: 63577 :: 63587 :: 63589 :: 63599 :: 63601 :: 63607 :: 160 :: 63611 :: 63617 :: 63629 :: 63647 :: 63649 :: 63659 :: 63667 :: 63671 :: 63689 :: 63691 :: 63697 :: 63703 :: 63709 :: 63719 :: 63727 :: 63737 :: 63743 :: 63761 :: 63773 :: 63781 :: 63793 :: 63799 :: 63803 :: 63809 :: 63823 :: 731 :: 63839 :: 63841 :: 63853 :: 63857 :: 63863 :: 63901 :: 63907 :: 63913 :: 63929 :: 63949 :: 63977 :: 63997 :: 64007 :: 64013 :: 64019 :: 64033 :: 64037 :: 64063 :: 64067 :: 64081 :: 64091 :: 64109 :: 517 :: 64123 :: 64151 :: 64153 :: 64157 :: 64171 :: 64187 :: 64189 :: 64217 :: 64223 :: 64231 :: 64237 :: 64271 :: 64279 :: 64283 :: 64301 :: 64303 :: 64319 :: 64327 :: 64333 :: 64373 :: 64381 :: 64399 :: 64403 :: 64433 :: 64439 :: 64451 :: 64453 :: 237 :: 64483 :: 64489 :: 703 :: 64499 :: 64513 :: 64553 :: 64567 :: 64577 :: 64579 :: 64591 :: 64601 :: 64609 :: proposedTerms52
def proposedTerms50 : List ℕ := 61751 :: 61757 :: 61781 :: 61813 :: 61819 :: 156 :: 61837 :: 61843 :: 61861 :: 61871 :: 61879 :: 61909 :: 61927 :: 61933 :: 61949 :: 61961 :: 61967 :: 61979 :: 61981 :: 61987 :: 61991 :: 62003 :: 62011 :: 62017 :: 62039 :: 62047 :: 62053 :: 62057 :: 62071 :: 62081 :: 62099 :: 62119 :: 62129 :: 62131 :: 62137 :: 62141 :: 62143 :: 62171 :: 62189 :: 62191 :: 62201 :: 62207 :: 62213 :: 62219 :: 62233 :: 62273 :: 62297 :: 62299 :: 62303 :: 62311 :: 62323 :: 62327 :: 62347 :: 62351 :: 62383 :: 62401 :: 62417 :: 62423 :: 62459 :: 62467 :: 62473 :: 62477 :: 62483 :: 62497 :: 62501 :: 62507 :: 62533 :: 62539 :: 62549 :: 62563 :: 62581 :: 62591 :: 62597 :: 62603 :: 62617 :: 62627 :: 62633 :: 62639 :: 62653 :: 62659 :: 62683 :: 62687 :: 62701 :: 62723 :: 62731 :: 62743 :: 62753 :: 62761 :: 62773 :: 62791 :: 62801 :: 62819 :: 62827 :: 62851 :: 62861 :: 62869 :: 62873 :: 62897 :: 62903 :: 62921 :: 62927 :: 62929 :: 62939 :: 62969 :: 62971 :: 62981 :: 62983 :: 62987 :: 62989 :: 63029 :: 63031 :: 413 :: 63059 :: 63067 :: 63073 :: 63079 :: 63097 :: 63103 :: 63113 :: 63127 :: 63131 :: 63149 :: 63179 :: 63197 :: 63199 :: 63211 :: 63241 :: 63247 :: proposedTerms51
def proposedTerms49 : List ℕ := 60317 :: 60331 :: 60337 :: 60343 :: 60353 :: 60373 :: 60383 :: 60397 :: 60413 :: 60427 :: 60443 :: 60449 :: 60457 :: 60493 :: 60497 :: 60509 :: 60521 :: 60527 :: 60539 :: 60589 :: 60601 :: 60607 :: 60611 :: 60617 :: 60623 :: 60631 :: 60637 :: 60647 :: 60649 :: 60659 :: 60661 :: 60679 :: 60689 :: 60703 :: 60719 :: 60727 :: 60733 :: 60737 :: 60757 :: 60761 :: 60763 :: 60773 :: 60779 :: 60793 :: 60811 :: 60821 :: 60859 :: 60869 :: 60887 :: 60889 :: 60899 :: 60901 :: 60913 :: 60917 :: 60919 :: 60923 :: 60937 :: 60943 :: 60953 :: 60961 :: 61001 :: 61007 :: 61027 :: 61031 :: 61043 :: 61051 :: 61057 :: 61091 :: 61099 :: 61121 :: 61129 :: 61141 :: 61151 :: 61153 :: 61169 :: 61211 :: 61223 :: 61231 :: 61253 :: 61261 :: 61283 :: 61291 :: 61297 :: 61331 :: 61333 :: 61339 :: 61343 :: 61357 :: 61363 :: 61379 :: 61381 :: 61403 :: 61409 :: 61417 :: 61441 :: 713 :: 61463 :: 61469 :: 61471 :: 61483 :: 61487 :: 61493 :: 61507 :: 61511 :: 61519 :: 61543 :: 61547 :: 61553 :: 61559 :: 61561 :: 61583 :: 61603 :: 61609 :: 61613 :: 61627 :: 61631 :: 61637 :: 61643 :: 61651 :: 61657 :: 61667 :: 61673 :: 61681 :: 61687 :: 61703 :: 61717 :: 61723 :: 61729 :: proposedTerms50
def proposedTerms48 : List ℕ := 58963 :: 58967 :: 58979 :: 58991 :: 58997 :: 59009 :: 59011 :: 59021 :: 59023 :: 59029 :: 59051 :: 59053 :: 59063 :: 59069 :: 59077 :: 59083 :: 59093 :: 59107 :: 59113 :: 59119 :: 59123 :: 59141 :: 59149 :: 59159 :: 59167 :: 59183 :: 59197 :: 59207 :: 59209 :: 59219 :: 59221 :: 59233 :: 59239 :: 59243 :: 59263 :: 59273 :: 59281 :: 59333 :: 59341 :: 59351 :: 59357 :: 59359 :: 59369 :: 59377 :: 59387 :: 59393 :: 59399 :: 59407 :: 59417 :: 59419 :: 59441 :: 59443 :: 59447 :: 59453 :: 59467 :: 59471 :: 59473 :: 59497 :: 59509 :: 59513 :: 59539 :: 59557 :: 59561 :: 59567 :: 59581 :: 59611 :: 59617 :: 59621 :: 59627 :: 59629 :: 59651 :: 59659 :: 59663 :: 59669 :: 59671 :: 59693 :: 59699 :: 59707 :: 59723 :: 59729 :: 59743 :: 59747 :: 59753 :: 59771 :: 59779 :: 59791 :: 59797 :: 59809 :: 59833 :: 59863 :: 59879 :: 59887 :: 59921 :: 59929 :: 59951 :: 59957 :: 59971 :: 59981 :: 59999 :: 60013 :: 60017 :: 60029 :: 60037 :: 60041 :: 150 :: 60077 :: 60083 :: 60089 :: 60091 :: 60101 :: 60103 :: 60107 :: 60127 :: 60133 :: 60139 :: 60149 :: 60161 :: 60167 :: 60169 :: 60209 :: 60217 :: 60223 :: 60251 :: 60257 :: 60259 :: 60271 :: 60289 :: 60293 :: proposedTerms49
def proposedTerms47 : List ℕ := 57571 :: 57587 :: 57593 :: 57601 :: 57637 :: 57641 :: 57649 :: 57653 :: 57667 :: 57679 :: 57689 :: 57697 :: 57709 :: 57713 :: 57719 :: 57727 :: 57731 :: 57737 :: 57751 :: 57773 :: 57781 :: 57787 :: 57791 :: 57793 :: 57803 :: 57809 :: 57829 :: 57839 :: 57847 :: 57853 :: 57859 :: 57881 :: 57899 :: 57901 :: 57917 :: 57923 :: 57943 :: 57947 :: 57973 :: 57977 :: 57991 :: 58013 :: 58027 :: 58031 :: 58043 :: 58049 :: 58057 :: 58061 :: 219 :: 58067 :: 58073 :: 58099 :: 58109 :: 58111 :: 58129 :: 58147 :: 58151 :: 58153 :: 58169 :: 58171 :: 58189 :: 58193 :: 58199 :: 58207 :: 58211 :: 58217 :: 58229 :: 58231 :: 58237 :: 58243 :: 58271 :: 58309 :: 58313 :: 58321 :: 58337 :: 58363 :: 58367 :: 58369 :: 58379 :: 58391 :: 58393 :: 154 :: 58403 :: 58411 :: 58417 :: 58427 :: 58439 :: 58441 :: 58451 :: 58453 :: 58477 :: 58481 :: 58511 :: 58537 :: 58543 :: 58549 :: 58567 :: 58573 :: 58579 :: 58601 :: 58603 :: 58613 :: 58631 :: 58657 :: 58661 :: 58679 :: 58687 :: 58693 :: 58699 :: 58711 :: 58727 :: 58733 :: 58741 :: 58757 :: 58763 :: 58771 :: 58787 :: 58789 :: 58831 :: 58889 :: 58897 :: 58901 :: 58907 :: 58909 :: 58913 :: 58921 :: 58937 :: 58943 :: proposedTerms48
def proposedTerms46 : List ℕ := 56263 :: 56267 :: 56269 :: 56299 :: 56311 :: 56333 :: 56359 :: 56369 :: 56377 :: 56383 :: 56393 :: 56401 :: 56417 :: 56431 :: 56437 :: 56443 :: 56453 :: 56467 :: 56473 :: 56477 :: 56479 :: 56489 :: 56501 :: 56503 :: 56509 :: 56519 :: 56527 :: 56531 :: 56533 :: 56543 :: 56569 :: 56591 :: 56597 :: 56599 :: 56611 :: 56629 :: 56633 :: 56659 :: 56663 :: 56671 :: 56681 :: 56687 :: 56701 :: 56711 :: 56713 :: 56731 :: 56737 :: 56747 :: 56767 :: 56773 :: 56779 :: 56783 :: 56807 :: 56809 :: 152 :: 56813 :: 56821 :: 56827 :: 56843 :: 56857 :: 56873 :: 56891 :: 56893 :: 56897 :: 56909 :: 56911 :: 56921 :: 56923 :: 56929 :: 56941 :: 56951 :: 56957 :: 56963 :: 56983 :: 56989 :: 56993 :: 56999 :: 57037 :: 57041 :: 57047 :: 57059 :: 57073 :: 57077 :: 57089 :: 57097 :: 57107 :: 57119 :: 57131 :: 57139 :: 57143 :: 57149 :: 57163 :: 57173 :: 57179 :: 57191 :: 57193 :: 57203 :: 57221 :: 57223 :: 57241 :: 335 :: 57251 :: 57259 :: 57269 :: 57271 :: 57283 :: 57287 :: 57301 :: 57329 :: 57331 :: 57347 :: 57349 :: 57367 :: 57373 :: 57383 :: 57389 :: 57397 :: 57413 :: 57427 :: 57457 :: 57467 :: 57487 :: 57493 :: 57503 :: 57527 :: 57529 :: 57557 :: 57559 :: proposedTerms47
def proposedTerms45 : List ℕ := 54917 :: 54919 :: 54941 :: 54949 :: 54959 :: 54973 :: 54979 :: 54983 :: 55001 :: 55009 :: 55021 :: 55049 :: 55051 :: 55057 :: 55061 :: 55073 :: 55079 :: 55103 :: 55109 :: 55117 :: 55127 :: 55147 :: 55163 :: 55171 :: 55201 :: 55207 :: 55213 :: 55217 :: 55219 :: 158 :: 55229 :: 55243 :: 55249 :: 55259 :: 55291 :: 55313 :: 55331 :: 55333 :: 55337 :: 55339 :: 55343 :: 55351 :: 55373 :: 55381 :: 55399 :: 55411 :: 55439 :: 55441 :: 55457 :: 55469 :: 55487 :: 55501 :: 649 :: 55511 :: 55529 :: 55541 :: 55547 :: 55579 :: 55589 :: 55603 :: 55609 :: 55619 :: 55621 :: 55631 :: 55633 :: 55639 :: 55661 :: 55663 :: 55667 :: 55673 :: 55681 :: 55691 :: 55697 :: 55711 :: 55717 :: 55721 :: 55733 :: 55763 :: 55787 :: 55793 :: 55799 :: 55807 :: 55813 :: 55817 :: 213 :: 55819 :: 55823 :: 55829 :: 55837 :: 55843 :: 55849 :: 55871 :: 55889 :: 55897 :: 55901 :: 55903 :: 55921 :: 55927 :: 55931 :: 55933 :: 697 :: 55949 :: 55967 :: 55987 :: 55997 :: 56003 :: 56009 :: 56039 :: 56041 :: 56053 :: 56081 :: 56087 :: 56093 :: 56099 :: 56101 :: 56113 :: 56123 :: 56131 :: 56149 :: 56167 :: 56171 :: 56179 :: 56197 :: 56207 :: 56209 :: 56237 :: 56239 :: 56249 :: proposedTerms46
def proposedTerms44 : List ℕ := 53593 :: 53597 :: 53609 :: 53611 :: 53617 :: 53623 :: 53629 :: 53633 :: 53639 :: 53653 :: 53657 :: 53681 :: 53693 :: 53699 :: 893 :: 53717 :: 53719 :: 53731 :: 53759 :: 53773 :: 305 :: 899 :: 53777 :: 53783 :: 53791 :: 53813 :: 53819 :: 53831 :: 53849 :: 53857 :: 53861 :: 53881 :: 53887 :: 53891 :: 53897 :: 53899 :: 53917 :: 53923 :: 53927 :: 53939 :: 53951 :: 53959 :: 53987 :: 53993 :: 54001 :: 54011 :: 54013 :: 54037 :: 54049 :: 54059 :: 54083 :: 54091 :: 54101 :: 54121 :: 54133 :: 54139 :: 54151 :: 54163 :: 54167 :: 54181 :: 54193 :: 54217 :: 54251 :: 54269 :: 54277 :: 54287 :: 54293 :: 54311 :: 54319 :: 54323 :: 54331 :: 54347 :: 54361 :: 54367 :: 54371 :: 54377 :: 54401 :: 54403 :: 54409 :: 54413 :: 54419 :: 54421 :: 54437 :: 54443 :: 54449 :: 54469 :: 371 :: 54493 :: 54497 :: 54499 :: 54503 :: 54517 :: 54521 :: 54539 :: 54541 :: 54547 :: 54559 :: 54563 :: 54577 :: 54581 :: 54583 :: 54601 :: 54617 :: 54623 :: 54629 :: 54631 :: 54647 :: 54667 :: 54673 :: 54679 :: 54709 :: 54713 :: 54721 :: 54727 :: 54751 :: 54767 :: 54773 :: 54779 :: 54787 :: 54799 :: 481 :: 54829 :: 54833 :: 54851 :: 54869 :: 54877 :: 54881 :: 54907 :: proposedTerms45
def proposedTerms43 : List ℕ := 52163 :: 52177 :: 52181 :: 52183 :: 52189 :: 52201 :: 52223 :: 52237 :: 52249 :: 52253 :: 52259 :: 52267 :: 52289 :: 52291 :: 52301 :: 52313 :: 52321 :: 52361 :: 52363 :: 52369 :: 52379 :: 52387 :: 52391 :: 52433 :: 52453 :: 52457 :: 52489 :: 52501 :: 52511 :: 52517 :: 52529 :: 52541 :: 52543 :: 52553 :: 52561 :: 52567 :: 52571 :: 52579 :: 52583 :: 52609 :: 52627 :: 52631 :: 52639 :: 52667 :: 52673 :: 52691 :: 52697 :: 52709 :: 52711 :: 52721 :: 52727 :: 52733 :: 52747 :: 52757 :: 52769 :: 52783 :: 52807 :: 52813 :: 52817 :: 52837 :: 52859 :: 52861 :: 52879 :: 52883 :: 52889 :: 52901 :: 52903 :: 52919 :: 52937 :: 52951 :: 52957 :: 52963 :: 52967 :: 52973 :: 52981 :: 52999 :: 53003 :: 53017 :: 53047 :: 53051 :: 53069 :: 53077 :: 53087 :: 53089 :: 53093 :: 53101 :: 53113 :: 53117 :: 53129 :: 53147 :: 53149 :: 53161 :: 53171 :: 53173 :: 53189 :: 53197 :: 53201 :: 53231 :: 53233 :: 53239 :: 53267 :: 53269 :: 53279 :: 53281 :: 53299 :: 53309 :: 53323 :: 53327 :: 53353 :: 53359 :: 53377 :: 53381 :: 53401 :: 53407 :: 53411 :: 53419 :: 53437 :: 53441 :: 53453 :: 53479 :: 53503 :: 53507 :: 53527 :: 53549 :: 53551 :: 53569 :: 144 :: 53591 :: proposedTerms44
def proposedTerms42 : List ℕ := 50833 :: 50839 :: 50849 :: 50857 :: 50867 :: 50873 :: 50891 :: 50893 :: 50909 :: 50923 :: 50929 :: 50951 :: 50957 :: 50969 :: 50971 :: 50989 :: 50993 :: 51001 :: 51031 :: 51043 :: 51047 :: 51059 :: 51061 :: 51071 :: 51109 :: 51131 :: 51133 :: 51137 :: 51151 :: 51157 :: 51169 :: 51193 :: 51197 :: 51199 :: 51203 :: 51217 :: 51229 :: 51239 :: 51241 :: 51257 :: 51263 :: 51283 :: 51287 :: 51307 :: 51329 :: 51341 :: 51343 :: 51347 :: 51349 :: 51361 :: 51383 :: 51407 :: 51413 :: 51419 :: 51421 :: 51427 :: 51431 :: 51437 :: 51439 :: 51449 :: 51461 :: 51473 :: 51479 :: 51481 :: 51487 :: 51503 :: 51511 :: 51517 :: 51521 :: 51539 :: 51551 :: 51563 :: 51577 :: 51581 :: 51593 :: 51599 :: 51607 :: 51613 :: 51631 :: 51637 :: 51647 :: 51659 :: 51673 :: 51679 :: 51683 :: 51691 :: 51713 :: 51719 :: 51721 :: 51749 :: 51767 :: 51769 :: 51787 :: 51797 :: 51803 :: 51817 :: 51827 :: 51829 :: 51839 :: 51853 :: 51859 :: 51869 :: 51871 :: 51893 :: 51899 :: 51907 :: 51913 :: 51929 :: 51941 :: 138 :: 51949 :: 51971 :: 51973 :: 51977 :: 51991 :: 52009 :: 52021 :: 52027 :: 52051 :: 52057 :: 52067 :: 52069 :: 52081 :: 52103 :: 52121 :: 52127 :: 52147 :: 52153 :: proposedTerms43
def proposedTerms41 : List ℕ := 49451 :: 49459 :: 49463 :: 49477 :: 49481 :: 49499 :: 49523 :: 49529 :: 49531 :: 49537 :: 49547 :: 49549 :: 49559 :: 49597 :: 49603 :: 49613 :: 49627 :: 49633 :: 49639 :: 49663 :: 49667 :: 49669 :: 559 :: 49681 :: 49697 :: 49711 :: 49727 :: 49739 :: 49741 :: 49747 :: 49757 :: 49783 :: 49787 :: 49789 :: 49801 :: 49807 :: 49811 :: 49823 :: 49831 :: 49843 :: 49853 :: 49871 :: 49877 :: 49891 :: 49919 :: 49921 :: 49927 :: 49937 :: 49939 :: 49943 :: 49957 :: 49991 :: 49993 :: 49999 :: 50021 :: 50023 :: 50033 :: 50047 :: 50051 :: 50053 :: 50069 :: 50077 :: 50087 :: 50093 :: 50101 :: 50111 :: 50119 :: 50123 :: 50129 :: 50131 :: 50147 :: 50153 :: 50159 :: 50177 :: 50207 :: 50221 :: 50227 :: 207 :: 50231 :: 50261 :: 50263 :: 50273 :: 50287 :: 50291 :: 50311 :: 50321 :: 50329 :: 50333 :: 50341 :: 50359 :: 50363 :: 50377 :: 50383 :: 50387 :: 50411 :: 50417 :: 50423 :: 50441 :: 140 :: 50459 :: 50461 :: 50497 :: 50503 :: 50513 :: 50527 :: 50539 :: 50543 :: 50549 :: 50551 :: 50581 :: 50587 :: 50591 :: 50593 :: 50599 :: 50627 :: 50647 :: 50651 :: 50671 :: 50683 :: 50707 :: 50723 :: 50741 :: 50753 :: 50767 :: 50773 :: 50777 :: 50789 :: 50821 :: proposedTerms42
def proposedTerms40 : List ℕ := 48121 :: 48131 :: 48157 :: 48163 :: 48179 :: 48187 :: 48193 :: 48197 :: 48221 :: 48239 :: 48247 :: 48259 :: 48271 :: 48281 :: 48299 :: 48311 :: 48313 :: 48337 :: 48341 :: 48353 :: 48371 :: 48383 :: 48397 :: 48407 :: 48409 :: 48413 :: 48437 :: 48449 :: 48463 :: 48473 :: 48479 :: 48481 :: 48487 :: 48491 :: 48497 :: 48523 :: 48527 :: 48533 :: 48539 :: 48541 :: 48563 :: 48571 :: 451 :: 48589 :: 48593 :: 48611 :: 48619 :: 48623 :: 48647 :: 48649 :: 48661 :: 245 :: 48673 :: 48677 :: 48679 :: 48731 :: 48733 :: 48751 :: 48757 :: 48761 :: 48767 :: 48779 :: 48781 :: 48787 :: 48799 :: 48809 :: 48817 :: 48821 :: 48823 :: 48847 :: 48857 :: 48859 :: 48869 :: 48871 :: 48883 :: 48889 :: 48907 :: 48947 :: 48953 :: 48973 :: 48989 :: 48991 :: 49003 :: 49009 :: 49019 :: 148 :: 49031 :: 49033 :: 49037 :: 49043 :: 49057 :: 49069 :: 49081 :: 49103 :: 49109 :: 49117 :: 49121 :: 49123 :: 49139 :: 49157 :: 49169 :: 49171 :: 49177 :: 49193 :: 49199 :: 49201 :: 49207 :: 49211 :: 49223 :: 49253 :: 49261 :: 49277 :: 49279 :: 49297 :: 49307 :: 49331 :: 49333 :: 49339 :: 49363 :: 49367 :: 49369 :: 49391 :: 49393 :: 49409 :: 49411 :: 49417 :: 49429 :: 49433 :: proposedTerms41
def proposedTerms39 : List ℕ := 46751 :: 46757 :: 46769 :: 46771 :: 46807 :: 46811 :: 46817 :: 46819 :: 46829 :: 46831 :: 46853 :: 46861 :: 46867 :: 46877 :: 46889 :: 46901 :: 46919 :: 46933 :: 46957 :: 46993 :: 46997 :: 47017 :: 47041 :: 47051 :: 47057 :: 47059 :: 47087 :: 47093 :: 47111 :: 47119 :: 47123 :: 47129 :: 47137 :: 47143 :: 47147 :: 47149 :: 47161 :: 47189 :: 47207 :: 47221 :: 47237 :: 47251 :: 47269 :: 47279 :: 47287 :: 47293 :: 47297 :: 47303 :: 47309 :: 47317 :: 47339 :: 47351 :: 47353 :: 47363 :: 47381 :: 47387 :: 47389 :: 47407 :: 47417 :: 47419 :: 851 :: 47431 :: 47441 :: 47459 :: 146 :: 47491 :: 47497 :: 47501 :: 47507 :: 47513 :: 47521 :: 47527 :: 47533 :: 47543 :: 47563 :: 47569 :: 47581 :: 47591 :: 47599 :: 47609 :: 47623 :: 47629 :: 47639 :: 47653 :: 47657 :: 47659 :: 47681 :: 47699 :: 47701 :: 47711 :: 47713 :: 47717 :: 47737 :: 47741 :: 47743 :: 47777 :: 47779 :: 47791 :: 47797 :: 47807 :: 47809 :: 47819 :: 47837 :: 47843 :: 47857 :: 47869 :: 47881 :: 47903 :: 47911 :: 47917 :: 47933 :: 47939 :: 47947 :: 47951 :: 47963 :: 47969 :: 47977 :: 47981 :: 48017 :: 48023 :: 48029 :: 48049 :: 48073 :: 48079 :: 48091 :: 201 :: 48109 :: 48119 :: proposedTerms40
def proposedTerms38 : List ℕ := 45343 :: 45361 :: 45377 :: 45389 :: 45403 :: 45413 :: 45427 :: 45433 :: 45439 :: 45481 :: 45491 :: 45497 :: 45503 :: 45523 :: 45533 :: 45541 :: 45553 :: 45557 :: 45569 :: 45587 :: 45589 :: 45599 :: 45613 :: 45631 :: 45641 :: 45659 :: 45667 :: 45673 :: 45677 :: 45691 :: 45697 :: 45707 :: 45737 :: 45751 :: 45757 :: 45763 :: 45767 :: 45779 :: 45817 :: 45821 :: 45823 :: 45827 :: 45833 :: 45841 :: 45853 :: 136 :: 45863 :: 45869 :: 45887 :: 45893 :: 45943 :: 189 :: 45949 :: 45953 :: 45959 :: 45971 :: 45979 :: 45989 :: 46021 :: 46027 :: 46049 :: 295 :: 46051 :: 46061 :: 46073 :: 46091 :: 46093 :: 46099 :: 46103 :: 46133 :: 46141 :: 46147 :: 46153 :: 46171 :: 46181 :: 46183 :: 46187 :: 46199 :: 46219 :: 46229 :: 46237 :: 46261 :: 46271 :: 46273 :: 46279 :: 46301 :: 46307 :: 46309 :: 46327 :: 46337 :: 46349 :: 46351 :: 46381 :: 46399 :: 46411 :: 46439 :: 46441 :: 46447 :: 46451 :: 46457 :: 46471 :: 46477 :: 46489 :: 46499 :: 46507 :: 46511 :: 46523 :: 46549 :: 46559 :: 46567 :: 46573 :: 46589 :: 46591 :: 46601 :: 46619 :: 46633 :: 46639 :: 46643 :: 46649 :: 46663 :: 46679 :: 46681 :: 46687 :: 46691 :: 46703 :: 46723 :: 46727 :: 46747 :: proposedTerms39
def proposedTerms37 : List ℕ := 44017 :: 44021 :: 44027 :: 44029 :: 44041 :: 44053 :: 44059 :: 44071 :: 44087 :: 44089 :: 44101 :: 44111 :: 44119 :: 44123 :: 44129 :: 44131 :: 551 :: 44159 :: 44171 :: 44179 :: 44189 :: 44201 :: 44203 :: 44207 :: 44221 :: 44249 :: 44257 :: 44263 :: 44267 :: 44269 :: 44273 :: 44279 :: 44281 :: 44293 :: 44351 :: 44357 :: 142 :: 44371 :: 44381 :: 44383 :: 44389 :: 44417 :: 44449 :: 44453 :: 44483 :: 44491 :: 44497 :: 44501 :: 44507 :: 44519 :: 44531 :: 44533 :: 44537 :: 44543 :: 44549 :: 44563 :: 44579 :: 44587 :: 44617 :: 44621 :: 44623 :: 44633 :: 44641 :: 44647 :: 44651 :: 44657 :: 44683 :: 44687 :: 44699 :: 44701 :: 44711 :: 44729 :: 44741 :: 44753 :: 44771 :: 44773 :: 44777 :: 44789 :: 44797 :: 44809 :: 44819 :: 44839 :: 44843 :: 44851 :: 44867 :: 44879 :: 44887 :: 44893 :: 44909 :: 44917 :: 44927 :: 44939 :: 44953 :: 44959 :: 44963 :: 44971 :: 44983 :: 44987 :: 45007 :: 45013 :: 45053 :: 45061 :: 45077 :: 45083 :: 45119 :: 45121 :: 45127 :: 45131 :: 45137 :: 45139 :: 45161 :: 45179 :: 45181 :: 45191 :: 45197 :: 45233 :: 45247 :: 45259 :: 45263 :: 45281 :: 45289 :: 45293 :: 45307 :: 45317 :: 45319 :: 45329 :: 45337 :: 45341 :: proposedTerms38
def proposedTerms36 : List ℕ := 42643 :: 42649 :: 42667 :: 42677 :: 42683 :: 42689 :: 42697 :: 42701 :: 42703 :: 42709 :: 42719 :: 42727 :: 42737 :: 42743 :: 42751 :: 42767 :: 42773 :: 42787 :: 42793 :: 42797 :: 42821 :: 130 :: 42829 :: 42839 :: 42841 :: 42853 :: 42859 :: 42863 :: 42899 :: 42901 :: 42923 :: 42929 :: 42937 :: 42943 :: 42953 :: 42961 :: 42967 :: 42979 :: 42989 :: 43003 :: 43013 :: 43019 :: 43037 :: 43049 :: 43051 :: 43063 :: 43067 :: 43093 :: 43103 :: 43117 :: 43133 :: 43151 :: 43159 :: 43177 :: 43189 :: 43201 :: 43207 :: 43223 :: 43237 :: 43261 :: 43271 :: 43283 :: 43291 :: 43313 :: 43319 :: 43321 :: 43331 :: 43391 :: 43397 :: 43399 :: 43403 :: 43411 :: 43427 :: 43441 :: 43451 :: 43457 :: 43481 :: 43487 :: 43499 :: 43517 :: 43541 :: 43543 :: 527 :: 43573 :: 43577 :: 43579 :: 43591 :: 43597 :: 43607 :: 43609 :: 43613 :: 43627 :: 43633 :: 43649 :: 43651 :: 43661 :: 43669 :: 43691 :: 43711 :: 343 :: 43717 :: 43721 :: 473 :: 43753 :: 43759 :: 43777 :: 43781 :: 43783 :: 43787 :: 43789 :: 43793 :: 43801 :: 43853 :: 43867 :: 43889 :: 43891 :: 43913 :: 183 :: 43933 :: 43943 :: 43951 :: 43961 :: 43963 :: 43969 :: 43973 :: 43987 :: 43991 :: 43997 :: proposedTerms37
def proposedTerms35 : List ℕ := 41389 :: 41399 :: 41411 :: 41413 :: 41443 :: 41453 :: 41467 :: 41479 :: 41491 :: 41507 :: 41513 :: 41519 :: 41521 :: 41539 :: 41543 :: 41549 :: 41579 :: 41593 :: 134 :: 41597 :: 41603 :: 41609 :: 41611 :: 41617 :: 41621 :: 41627 :: 41641 :: 41647 :: 41651 :: 41659 :: 41669 :: 41681 :: 41687 :: 41719 :: 41729 :: 41737 :: 41759 :: 41761 :: 41771 :: 41777 :: 41801 :: 41809 :: 41813 :: 41843 :: 41849 :: 41851 :: 41863 :: 41879 :: 41887 :: 41893 :: 41897 :: 41903 :: 41911 :: 41927 :: 41941 :: 41947 :: 41953 :: 41957 :: 41959 :: 41969 :: 41981 :: 177 :: 41983 :: 41999 :: 42013 :: 42017 :: 42019 :: 42023 :: 42043 :: 42061 :: 42071 :: 42073 :: 42083 :: 42089 :: 42101 :: 42131 :: 42139 :: 42157 :: 42169 :: 42179 :: 42181 :: 42187 :: 42193 :: 42197 :: 42209 :: 42221 :: 42223 :: 42227 :: 42239 :: 42257 :: 42281 :: 42283 :: 42293 :: 42299 :: 42307 :: 42323 :: 42331 :: 42337 :: 42349 :: 42359 :: 42373 :: 42379 :: 42391 :: 42397 :: 42403 :: 42407 :: 42409 :: 42433 :: 42437 :: 42443 :: 42451 :: 42457 :: 42461 :: 42463 :: 42467 :: 42473 :: 42487 :: 42491 :: 42499 :: 42509 :: 42533 :: 42557 :: 42569 :: 42571 :: 42577 :: 42589 :: 42611 :: 42641 :: proposedTerms36
def proposedTerms34 : List ℕ := 40013 :: 40031 :: 40037 :: 40039 :: 40063 :: 40087 :: 40093 :: 40099 :: 40111 :: 40123 :: 40127 :: 126 :: 40129 :: 40151 :: 40153 :: 40163 :: 40169 :: 40177 :: 40189 :: 40193 :: 40213 :: 40231 :: 40237 :: 40241 :: 40253 :: 40277 :: 40283 :: 40289 :: 40343 :: 40351 :: 40357 :: 40361 :: 40387 :: 40423 :: 40427 :: 40429 :: 40433 :: 40459 :: 40471 :: 40483 :: 40487 :: 40493 :: 235 :: 40499 :: 40507 :: 40519 :: 40529 :: 40531 :: 40543 :: 40559 :: 40577 :: 40583 :: 40591 :: 40597 :: 40609 :: 40627 :: 40637 :: 40639 :: 40693 :: 40697 :: 40699 :: 40709 :: 40739 :: 40751 :: 40759 :: 40763 :: 40771 :: 40787 :: 40801 :: 40813 :: 40819 :: 40823 :: 40829 :: 40841 :: 40847 :: 40849 :: 40853 :: 40867 :: 40879 :: 40883 :: 40897 :: 40903 :: 40927 :: 40933 :: 40939 :: 40949 :: 40961 :: 40973 :: 40993 :: 41011 :: 41017 :: 41023 :: 41039 :: 41047 :: 41051 :: 41057 :: 41077 :: 41081 :: 41113 :: 41117 :: 41131 :: 41141 :: 41143 :: 41149 :: 41161 :: 41177 :: 41179 :: 41183 :: 41189 :: 41201 :: 41203 :: 41213 :: 41221 :: 41227 :: 41231 :: 41233 :: 41243 :: 41257 :: 41263 :: 41269 :: 41281 :: 41299 :: 41333 :: 41341 :: 41351 :: 41357 :: 41381 :: 41387 :: proposedTerms35
def proposedTerms33 : List ℕ := 38711 :: 38713 :: 38723 :: 38729 :: 38737 :: 38747 :: 38749 :: 38767 :: 38783 :: 38791 :: 38803 :: 38821 :: 132 :: 38833 :: 38839 :: 38851 :: 38861 :: 38867 :: 38873 :: 38891 :: 38903 :: 38917 :: 38921 :: 38923 :: 38933 :: 38953 :: 38959 :: 38971 :: 38977 :: 38993 :: 39019 :: 39023 :: 39041 :: 39043 :: 39047 :: 39079 :: 39089 :: 39097 :: 39103 :: 39107 :: 39113 :: 39119 :: 39133 :: 39139 :: 39157 :: 39161 :: 39163 :: 39181 :: 39191 :: 39199 :: 39209 :: 39217 :: 39227 :: 39229 :: 39233 :: 39239 :: 39241 :: 39251 :: 39293 :: 39301 :: 39313 :: 39317 :: 39323 :: 39341 :: 39343 :: 39359 :: 39367 :: 39371 :: 39373 :: 39383 :: 39397 :: 39409 :: 39419 :: 39439 :: 39443 :: 39451 :: 39461 :: 39499 :: 533 :: 39503 :: 39509 :: 39511 :: 39521 :: 39541 :: 39551 :: 39563 :: 39569 :: 39581 :: 39607 :: 39619 :: 39623 :: 39631 :: 39659 :: 39667 :: 39671 :: 39679 :: 39703 :: 39709 :: 39719 :: 39727 :: 39733 :: 39749 :: 39761 :: 39769 :: 39779 :: 39791 :: 39799 :: 39821 :: 39827 :: 39829 :: 39839 :: 39841 :: 39847 :: 39857 :: 39863 :: 39869 :: 39877 :: 39883 :: 39887 :: 39901 :: 39929 :: 39937 :: 39953 :: 39971 :: 39979 :: 39983 :: 39989 :: 40009 :: proposedTerms34
def proposedTerms32 : List ℕ := 37361 :: 37363 :: 37369 :: 37379 :: 37397 :: 37409 :: 37423 :: 124 :: 37441 :: 37447 :: 37463 :: 37483 :: 37489 :: 37493 :: 37501 :: 37507 :: 37511 :: 37517 :: 37529 :: 37537 :: 37547 :: 37549 :: 37561 :: 37567 :: 37571 :: 37573 :: 329 :: 37579 :: 37589 :: 37591 :: 37607 :: 37619 :: 37633 :: 37643 :: 37649 :: 37657 :: 37663 :: 37691 :: 37693 :: 37699 :: 37717 :: 37747 :: 37781 :: 37783 :: 37799 :: 37811 :: 37813 :: 37831 :: 37847 :: 37853 :: 37861 :: 37871 :: 37879 :: 37889 :: 37897 :: 37907 :: 37951 :: 37957 :: 37963 :: 37967 :: 37987 :: 37991 :: 265 :: 37993 :: 37997 :: 38011 :: 629 :: 38039 :: 38047 :: 38053 :: 38069 :: 38083 :: 38113 :: 38119 :: 38149 :: 38153 :: 38167 :: 38177 :: 38183 :: 38189 :: 38197 :: 38201 :: 38219 :: 38231 :: 38237 :: 38239 :: 38261 :: 38273 :: 38281 :: 38287 :: 38299 :: 38303 :: 38317 :: 38321 :: 38327 :: 38329 :: 38333 :: 38351 :: 38371 :: 38377 :: 38393 :: 38431 :: 38447 :: 38449 :: 667 :: 38453 :: 38459 :: 38461 :: 38501 :: 38543 :: 38557 :: 38561 :: 38567 :: 38569 :: 38593 :: 38603 :: 38609 :: 38611 :: 38629 :: 38639 :: 38651 :: 38653 :: 38669 :: 38671 :: 38677 :: 38693 :: 38699 :: 38707 :: proposedTerms33
def proposedTerms31 : List ℕ := 36061 :: 36067 :: 36073 :: 36083 :: 36097 :: 36107 :: 36109 :: 36131 :: 36137 :: 36151 :: 122 :: 36161 :: 36187 :: 36191 :: 36209 :: 36217 :: 36229 :: 36241 :: 36251 :: 36263 :: 36269 :: 36277 :: 36293 :: 36299 :: 36307 :: 36313 :: 36319 :: 36341 :: 36343 :: 36353 :: 36373 :: 36383 :: 36389 :: 36433 :: 36451 :: 36457 :: 36467 :: 36469 :: 36473 :: 36479 :: 36493 :: 36497 :: 36523 :: 36527 :: 36529 :: 36541 :: 36551 :: 36559 :: 36563 :: 36571 :: 36583 :: 36587 :: 36599 :: 36607 :: 36629 :: 36637 :: 36643 :: 36653 :: 36671 :: 36677 :: 36683 :: 36691 :: 36697 :: 36709 :: 36713 :: 36721 :: 36739 :: 36749 :: 36761 :: 36767 :: 36779 :: 36781 :: 36787 :: 36791 :: 36793 :: 36809 :: 36821 :: 36833 :: 36847 :: 36857 :: 36871 :: 36877 :: 36887 :: 36899 :: 36901 :: 36913 :: 36919 :: 36923 :: 36929 :: 36931 :: 36943 :: 36947 :: 36973 :: 36979 :: 36997 :: 37003 :: 171 :: 37013 :: 37019 :: 37021 :: 37039 :: 37049 :: 37057 :: 37061 :: 37087 :: 37097 :: 37117 :: 37123 :: 37139 :: 37159 :: 37171 :: 37181 :: 37189 :: 37199 :: 37201 :: 37217 :: 37223 :: 37243 :: 37253 :: 37273 :: 37277 :: 37307 :: 37309 :: 37313 :: 37321 :: 37337 :: 37339 :: 37357 :: proposedTerms32
def proposedTerms30 : List ℕ := 34679 :: 34687 :: 34693 :: 34703 :: 34721 :: 34729 :: 34739 :: 34747 :: 34757 :: 34759 :: 34763 :: 34781 :: 34807 :: 34819 :: 34841 :: 128 :: 34843 :: 34847 :: 34849 :: 34871 :: 34877 :: 34883 :: 34897 :: 34913 :: 34919 :: 34939 :: 34949 :: 34961 :: 34963 :: 34981 :: 35023 :: 35027 :: 35051 :: 35053 :: 35059 :: 35069 :: 35081 :: 35083 :: 35089 :: 35099 :: 35107 :: 35111 :: 35117 :: 35129 :: 35141 :: 35149 :: 35153 :: 35159 :: 35171 :: 35201 :: 35221 :: 35227 :: 165 :: 35251 :: 35257 :: 35267 :: 35279 :: 35281 :: 35291 :: 35311 :: 35317 :: 35323 :: 35327 :: 35339 :: 35353 :: 35363 :: 35381 :: 35393 :: 35401 :: 35407 :: 35419 :: 35423 :: 35437 :: 35447 :: 35449 :: 35461 :: 35491 :: 35507 :: 35509 :: 35521 :: 35527 :: 35531 :: 35533 :: 35537 :: 35543 :: 35569 :: 35573 :: 35591 :: 35593 :: 35597 :: 35603 :: 35617 :: 35671 :: 35677 :: 35729 :: 35731 :: 35747 :: 35753 :: 35759 :: 35771 :: 35797 :: 35801 :: 35803 :: 35809 :: 35831 :: 35837 :: 35839 :: 35851 :: 35863 :: 35869 :: 35879 :: 35897 :: 35899 :: 35911 :: 35923 :: 35933 :: 35951 :: 35963 :: 35969 :: 35977 :: 35983 :: 35993 :: 35999 :: 36007 :: 36011 :: 36013 :: 36017 :: 36037 :: proposedTerms31
def proposedTerms29 : List ℕ := 33427 :: 33457 :: 33461 :: 33469 :: 33479 :: 33487 :: 33493 :: 33503 :: 33521 :: 33529 :: 33533 :: 33547 :: 33563 :: 33569 :: 120 :: 33577 :: 33581 :: 33587 :: 33589 :: 33599 :: 33601 :: 33613 :: 33617 :: 33619 :: 33623 :: 33629 :: 33637 :: 33641 :: 33647 :: 33679 :: 33703 :: 3721 :: 33713 :: 33721 :: 33739 :: 33749 :: 33751 :: 33757 :: 33767 :: 33769 :: 33773 :: 33791 :: 33797 :: 33809 :: 33811 :: 33827 :: 33829 :: 33851 :: 33857 :: 33863 :: 33871 :: 33889 :: 33893 :: 33911 :: 33923 :: 33931 :: 403 :: 33937 :: 33941 :: 33961 :: 33967 :: 33997 :: 34019 :: 34031 :: 34033 :: 34039 :: 34057 :: 34061 :: 34123 :: 34127 :: 34129 :: 34141 :: 34147 :: 34157 :: 34159 :: 34171 :: 34183 :: 34211 :: 34213 :: 34217 :: 301 :: 34231 :: 34253 :: 34259 :: 34261 :: 34267 :: 34273 :: 34283 :: 34297 :: 34301 :: 34303 :: 34313 :: 34319 :: 34327 :: 34337 :: 34351 :: 34361 :: 34367 :: 34369 :: 34381 :: 34403 :: 34421 :: 34429 :: 34439 :: 34457 :: 34469 :: 34471 :: 34483 :: 34487 :: 34499 :: 34501 :: 34511 :: 34513 :: 34519 :: 34537 :: 34543 :: 34549 :: 34583 :: 34589 :: 34591 :: 34603 :: 34607 :: 34613 :: 34631 :: 34649 :: 34651 :: 34667 :: 34673 :: proposedTerms30
def proposedTerms28 : List ℕ := 32189 :: 32191 :: 32203 :: 32213 :: 32233 :: 32237 :: 32251 :: 32257 :: 32261 :: 32297 :: 32299 :: 32303 :: 32309 :: 32321 :: 32323 :: 32327 :: 32341 :: 32353 :: 32359 :: 32363 :: 32369 :: 114 :: 32371 :: 32377 :: 32381 :: 32401 :: 32411 :: 32413 :: 32423 :: 32429 :: 32441 :: 32443 :: 32467 :: 32479 :: 32491 :: 32497 :: 32503 :: 32507 :: 32531 :: 32533 :: 32537 :: 32561 :: 32563 :: 32569 :: 32573 :: 32579 :: 32587 :: 32603 :: 32609 :: 32611 :: 32621 :: 32633 :: 32647 :: 32653 :: 32687 :: 32693 :: 32707 :: 32713 :: 32717 :: 32719 :: 32749 :: 32771 :: 32779 :: 32783 :: 32789 :: 32797 :: 32801 :: 32803 :: 32831 :: 32833 :: 32839 :: 32843 :: 32869 :: 32887 :: 32909 :: 32911 :: 32917 :: 32933 :: 32939 :: 32941 :: 32957 :: 32969 :: 32971 :: 32983 :: 32987 :: 32993 :: 32999 :: 33013 :: 33023 :: 33029 :: 33037 :: 33049 :: 33053 :: 33071 :: 33073 :: 33083 :: 33091 :: 33107 :: 33113 :: 33119 :: 33149 :: 33151 :: 33161 :: 33179 :: 33181 :: 33191 :: 33199 :: 33203 :: 33211 :: 33223 :: 33247 :: 33287 :: 33289 :: 33301 :: 33311 :: 33317 :: 33329 :: 33331 :: 33343 :: 33347 :: 33349 :: 33353 :: 33359 :: 33377 :: 33391 :: 33403 :: 33409 :: 33413 :: proposedTerms29
def proposedTerms27 : List ℕ := 30859 :: 30869 :: 30871 :: 30881 :: 30893 :: 30911 :: 30931 :: 30937 :: 30941 :: 30949 :: 30971 :: 30977 :: 30983 :: 31013 :: 31019 :: 31033 :: 31039 :: 31051 :: 31063 :: 31069 :: 31079 :: 31081 :: 31091 :: 31121 :: 31123 :: 31139 :: 31147 :: 31151 :: 31153 :: 31159 :: 31177 :: 31181 :: 31183 :: 31189 :: 112 :: 31193 :: 31219 :: 31223 :: 31231 :: 31237 :: 31247 :: 31249 :: 31253 :: 31259 :: 31267 :: 31271 :: 31277 :: 31307 :: 31319 :: 31321 :: 31327 :: 31333 :: 31337 :: 31357 :: 31379 :: 31387 :: 31391 :: 31393 :: 31397 :: 31469 :: 31477 :: 31481 :: 31489 :: 31511 :: 31513 :: 31517 :: 31531 :: 31541 :: 31543 :: 31547 :: 31567 :: 31573 :: 31583 :: 31601 :: 31607 :: 31627 :: 493 :: 31643 :: 275 :: 31649 :: 31657 :: 31663 :: 31667 :: 31687 :: 31699 :: 31721 :: 31723 :: 31727 :: 31729 :: 31741 :: 31751 :: 31769 :: 31771 :: 31793 :: 31799 :: 31817 :: 31847 :: 31849 :: 31859 :: 31873 :: 31883 :: 31891 :: 31907 :: 31957 :: 31963 :: 31973 :: 31981 :: 31991 :: 32003 :: 32009 :: 32027 :: 32029 :: 32051 :: 32057 :: 32059 :: 32063 :: 32069 :: 32077 :: 32083 :: 32089 :: 32099 :: 32117 :: 32119 :: 32141 :: 32143 :: 32159 :: 32173 :: 32183 :: proposedTerms28
def proposedTerms26 : List ℕ := 29501 :: 29527 :: 29531 :: 29537 :: 29567 :: 29569 :: 29573 :: 29581 :: 29587 :: 29599 :: 29611 :: 29629 :: 29633 :: 29641 :: 29663 :: 29669 :: 29671 :: 29683 :: 29717 :: 29723 :: 29741 :: 29753 :: 29759 :: 29761 :: 29789 :: 29803 :: 29819 :: 29833 :: 29837 :: 29851 :: 29863 :: 29867 :: 29873 :: 29879 :: 29881 :: 29917 :: 611 :: 29921 :: 29927 :: 29947 :: 29959 :: 29983 :: 29989 :: 30011 :: 30013 :: 30029 :: 30047 :: 30059 :: 30071 :: 118 :: 30089 :: 30091 :: 30097 :: 30103 :: 30109 :: 30113 :: 30119 :: 30133 :: 30137 :: 30139 :: 30161 :: 30169 :: 30181 :: 30187 :: 30197 :: 30203 :: 30211 :: 30223 :: 30241 :: 30253 :: 30259 :: 30269 :: 30271 :: 30293 :: 30307 :: 30313 :: 30319 :: 30323 :: 30341 :: 30347 :: 30367 :: 30389 :: 30391 :: 30403 :: 30427 :: 30431 :: 30449 :: 30467 :: 30469 :: 30491 :: 30493 :: 30497 :: 30509 :: 30517 :: 30529 :: 30539 :: 30553 :: 30557 :: 30559 :: 30577 :: 30593 :: 30631 :: 30637 :: 30643 :: 30649 :: 30661 :: 30671 :: 30677 :: 30689 :: 30697 :: 30703 :: 30707 :: 30713 :: 30727 :: 30757 :: 30763 :: 30773 :: 30781 :: 30803 :: 30809 :: 30817 :: 30829 :: 30839 :: 437 :: 30841 :: 30851 :: 30853 :: 159 :: proposedTerms27
def proposedTerms25 : List ℕ := 28277 :: 28279 :: 28283 :: 28289 :: 28297 :: 28307 :: 28309 :: 28319 :: 28349 :: 28351 :: 28387 :: 28393 :: 28403 :: 28409 :: 28411 :: 28429 :: 28433 :: 28439 :: 28447 :: 28463 :: 28477 :: 28493 :: 28499 :: 28513 :: 28517 :: 28537 :: 28541 :: 28547 :: 28549 :: 28559 :: 28571 :: 28573 :: 28579 :: 28591 :: 28597 :: 28603 :: 28607 :: 28619 :: 28621 :: 28627 :: 28631 :: 28643 :: 28649 :: 28657 :: 28661 :: 28663 :: 28669 :: 28687 :: 28697 :: 28703 :: 28711 :: 28723 :: 28729 :: 28751 :: 28753 :: 28759 :: 28771 :: 28789 :: 110 :: 28793 :: 28807 :: 28813 :: 28817 :: 28837 :: 28843 :: 28859 :: 28867 :: 28871 :: 28879 :: 28901 :: 28909 :: 28921 :: 28927 :: 28933 :: 28949 :: 28961 :: 28979 :: 29009 :: 29017 :: 29021 :: 29023 :: 29027 :: 29033 :: 29059 :: 29063 :: 29077 :: 29101 :: 29123 :: 29129 :: 29131 :: 29137 :: 29147 :: 29153 :: 29167 :: 29173 :: 147 :: 29179 :: 29191 :: 29201 :: 29207 :: 29209 :: 29221 :: 29231 :: 29243 :: 29251 :: 29269 :: 29287 :: 29297 :: 29303 :: 29311 :: 29327 :: 29333 :: 29339 :: 29347 :: 29363 :: 29383 :: 29387 :: 29389 :: 29399 :: 29401 :: 29411 :: 29423 :: 29429 :: 29437 :: 29443 :: 29453 :: 29473 :: 29483 :: proposedTerms26
def proposedTerms24 : List ℕ := 26903 :: 26921 :: 26927 :: 26947 :: 26951 :: 26953 :: 26959 :: 26981 :: 26987 :: 26993 :: 27011 :: 27017 :: 27031 :: 27043 :: 27059 :: 27061 :: 27067 :: 27073 :: 27077 :: 27091 :: 27103 :: 27107 :: 27109 :: 27127 :: 27143 :: 27179 :: 27191 :: 27197 :: 27211 :: 27239 :: 27241 :: 175 :: 27253 :: 27259 :: 27271 :: 27277 :: 27281 :: 27283 :: 27299 :: 27329 :: 27337 :: 27361 :: 27367 :: 27397 :: 27407 :: 27409 :: 27427 :: 27431 :: 27437 :: 27449 :: 27457 :: 27479 :: 27481 :: 27487 :: 27509 :: 27527 :: 27529 :: 27539 :: 27541 :: 27551 :: 27581 :: 27583 :: 27611 :: 27617 :: 27631 :: 27647 :: 27653 :: 27673 :: 27689 :: 27691 :: 27697 :: 27701 :: 27733 :: 27737 :: 27739 :: 108 :: 27743 :: 27749 :: 27751 :: 27763 :: 27767 :: 27773 :: 27779 :: 27791 :: 27793 :: 27799 :: 27803 :: 27809 :: 27817 :: 27823 :: 27827 :: 27847 :: 27851 :: 27883 :: 27893 :: 27901 :: 27917 :: 27919 :: 27941 :: 27943 :: 27947 :: 27953 :: 27961 :: 27967 :: 27983 :: 27997 :: 28001 :: 28019 :: 28027 :: 28031 :: 28051 :: 28057 :: 28069 :: 28081 :: 28087 :: 28097 :: 28099 :: 28109 :: 28111 :: 28123 :: 28151 :: 28163 :: 28181 :: 28183 :: 28201 :: 28211 :: 28219 :: 28229 :: proposedTerms25
def proposedTerms23 : List ℕ := 25667 :: 25673 :: 25679 :: 25693 :: 25703 :: 25717 :: 25733 :: 25741 :: 25747 :: 25759 :: 25763 :: 25771 :: 25793 :: 25799 :: 25801 :: 25819 :: 25841 :: 25847 :: 25849 :: 25867 :: 25873 :: 25889 :: 25903 :: 25913 :: 25919 :: 25931 :: 25933 :: 25939 :: 25943 :: 25951 :: 25969 :: 25981 :: 25997 :: 25999 :: 26003 :: 26017 :: 26021 :: 26029 :: 26041 :: 26053 :: 26083 :: 26099 :: 26107 :: 26111 :: 26113 :: 26119 :: 26141 :: 26153 :: 26161 :: 26171 :: 26177 :: 26183 :: 26189 :: 26203 :: 26209 :: 26227 :: 26237 :: 26249 :: 26251 :: 26261 :: 26263 :: 26267 :: 26293 :: 26297 :: 26309 :: 26317 :: 26321 :: 26339 :: 26347 :: 589 :: 26357 :: 407 :: 26371 :: 26387 :: 26393 :: 26399 :: 26407 :: 26417 :: 26423 :: 26431 :: 26437 :: 26449 :: 26459 :: 26479 :: 26489 :: 26497 :: 26501 :: 26513 :: 26539 :: 26557 :: 26561 :: 26573 :: 26591 :: 26597 :: 102 :: 26627 :: 26633 :: 26641 :: 26647 :: 26669 :: 26681 :: 26683 :: 26687 :: 26693 :: 26699 :: 26701 :: 26711 :: 26713 :: 26717 :: 26723 :: 26729 :: 26731 :: 26737 :: 26759 :: 26777 :: 26783 :: 26801 :: 26813 :: 26821 :: 26833 :: 26839 :: 26849 :: 26861 :: 26863 :: 26879 :: 26881 :: 26891 :: 26893 :: proposedTerms24
def proposedTerms22 : List ℕ := 24359 :: 24371 :: 106 :: 24373 :: 24379 :: 24391 :: 24407 :: 24413 :: 24419 :: 24421 :: 24439 :: 24443 :: 24469 :: 24473 :: 24481 :: 24499 :: 24509 :: 24517 :: 24527 :: 24533 :: 24547 :: 24551 :: 24571 :: 24593 :: 24611 :: 24623 :: 24631 :: 24659 :: 24671 :: 24677 :: 24683 :: 24691 :: 24697 :: 24709 :: 24733 :: 24749 :: 24763 :: 24767 :: 24781 :: 24793 :: 24799 :: 24809 :: 24821 :: 24841 :: 24847 :: 24851 :: 24859 :: 24877 :: 24889 :: 287 :: 24907 :: 24917 :: 24919 :: 24923 :: 24943 :: 24953 :: 24967 :: 24971 :: 24977 :: 24979 :: 24989 :: 25013 :: 25031 :: 25033 :: 25037 :: 25057 :: 25073 :: 25087 :: 25097 :: 25111 :: 25117 :: 25121 :: 25127 :: 25147 :: 25153 :: 25163 :: 25169 :: 25171 :: 25183 :: 25189 :: 25219 :: 25229 :: 25237 :: 25243 :: 25247 :: 25253 :: 25261 :: 25301 :: 25303 :: 25307 :: 153 :: 25309 :: 25321 :: 25339 :: 25343 :: 25349 :: 25357 :: 25367 :: 25373 :: 25391 :: 25409 :: 25411 :: 25423 :: 25439 :: 25447 :: 25453 :: 25457 :: 25463 :: 25469 :: 25471 :: 25523 :: 215 :: 25537 :: 25541 :: 25561 :: 25577 :: 25579 :: 25583 :: 25589 :: 116 :: 25601 :: 25603 :: 25609 :: 25621 :: 25633 :: 25639 :: 25643 :: 25657 :: proposedTerms23
def proposedTerms21 : List ℕ := 23087 :: 23099 :: 23117 :: 23131 :: 23143 :: 23159 :: 23167 :: 23173 :: 23189 :: 23197 :: 23201 :: 23203 :: 23209 :: 23227 :: 23251 :: 23269 :: 23279 :: 23291 :: 23293 :: 23297 :: 23311 :: 23321 :: 23327 :: 100 :: 23333 :: 23339 :: 23357 :: 23369 :: 23371 :: 23399 :: 23417 :: 23431 :: 23447 :: 23459 :: 299 :: 23473 :: 23497 :: 23509 :: 23531 :: 23537 :: 23539 :: 23549 :: 23557 :: 23561 :: 23563 :: 23567 :: 23581 :: 23593 :: 23599 :: 23603 :: 23609 :: 23623 :: 23627 :: 23629 :: 23633 :: 23663 :: 23669 :: 23671 :: 23677 :: 23687 :: 23689 :: 23719 :: 23741 :: 23743 :: 141 :: 23747 :: 23753 :: 23761 :: 23767 :: 23773 :: 23789 :: 23801 :: 23813 :: 23819 :: 23827 :: 23831 :: 23833 :: 23857 :: 23869 :: 23873 :: 23879 :: 23887 :: 23893 :: 23899 :: 23909 :: 23911 :: 23917 :: 23929 :: 23957 :: 23971 :: 23977 :: 23981 :: 23993 :: 24001 :: 24007 :: 24019 :: 24023 :: 24029 :: 24043 :: 24049 :: 24061 :: 24071 :: 24077 :: 24083 :: 24091 :: 24097 :: 24103 :: 24107 :: 24109 :: 24113 :: 24121 :: 24133 :: 24137 :: 24151 :: 24169 :: 24179 :: 24181 :: 24197 :: 24203 :: 24223 :: 24229 :: 24239 :: 24247 :: 24251 :: 24281 :: 24317 :: 24329 :: 24337 :: proposedTerms22
def proposedTerms20 : List ℕ := 21871 :: 21881 :: 21893 :: 21911 :: 21929 :: 21937 :: 21943 :: 21961 :: 21977 :: 21991 :: 21997 :: 22003 :: 22013 :: 22027 :: 22031 :: 22037 :: 22039 :: 259 :: 22051 :: 22063 :: 22067 :: 22073 :: 22079 :: 22091 :: 22093 :: 22109 :: 22111 :: 22123 :: 22129 :: 22133 :: 22147 :: 22153 :: 22157 :: 22159 :: 22171 :: 22189 :: 22193 :: 22229 :: 22247 :: 22259 :: 22271 :: 22273 :: 22277 :: 22279 :: 22283 :: 22291 :: 22303 :: 319 :: 22307 :: 22343 :: 96 :: 22349 :: 22367 :: 22369 :: 22381 :: 22391 :: 22397 :: 22409 :: 22433 :: 22441 :: 22447 :: 22453 :: 22469 :: 22481 :: 22483 :: 22501 :: 22511 :: 22531 :: 22541 :: 22543 :: 22549 :: 22567 :: 22571 :: 22573 :: 22613 :: 22619 :: 22621 :: 22637 :: 22639 :: 22643 :: 22651 :: 22669 :: 22679 :: 22691 :: 22697 :: 22699 :: 22709 :: 22717 :: 22721 :: 22727 :: 22739 :: 22741 :: 22751 :: 22769 :: 22777 :: 22783 :: 22787 :: 22807 :: 22811 :: 22817 :: 22853 :: 22859 :: 22861 :: 22871 :: 22877 :: 22901 :: 22907 :: 22921 :: 22937 :: 22943 :: 22961 :: 22963 :: 22973 :: 22993 :: 23003 :: 23011 :: 23017 :: 23021 :: 23027 :: 23029 :: 23039 :: 23041 :: 23053 :: 23057 :: 23059 :: 23063 :: 23071 :: 23081 :: proposedTerms21
def proposedTerms19 : List ℕ := 20641 :: 20663 :: 20681 :: 20693 :: 20707 :: 20717 :: 20719 :: 20731 :: 20743 :: 20747 :: 20749 :: 20753 :: 20759 :: 20771 :: 20773 :: 20789 :: 20807 :: 20809 :: 20849 :: 20857 :: 20873 :: 20879 :: 20887 :: 20897 :: 20899 :: 20903 :: 20921 :: 20929 :: 20939 :: 20947 :: 20959 :: 20963 :: 20981 :: 20983 :: 21001 :: 21011 :: 21013 :: 21017 :: 21019 :: 21023 :: 21031 :: 21059 :: 21061 :: 21067 :: 21089 :: 21101 :: 21107 :: 21121 :: 21139 :: 21143 :: 21149 :: 21157 :: 21163 :: 21169 :: 21179 :: 21187 :: 21191 :: 21193 :: 21211 :: 21221 :: 21227 :: 21247 :: 21269 :: 21277 :: 21283 :: 21313 :: 21317 :: 21319 :: 21323 :: 21341 :: 21347 :: 21377 :: 21379 :: 21383 :: 21391 :: 21397 :: 21401 :: 21407 :: 21419 :: 21433 :: 21467 :: 90 :: 21481 :: 21487 :: 21491 :: 21493 :: 21499 :: 21503 :: 21517 :: 21521 :: 21523 :: 21529 :: 21557 :: 21559 :: 21563 :: 21569 :: 21577 :: 21587 :: 21589 :: 21599 :: 21601 :: 21611 :: 21613 :: 21617 :: 21647 :: 21649 :: 21661 :: 21673 :: 21683 :: 21701 :: 21713 :: 21727 :: 21737 :: 21739 :: 21751 :: 21757 :: 21767 :: 21773 :: 21787 :: 21799 :: 21803 :: 21817 :: 21821 :: 21839 :: 21841 :: 21851 :: 21859 :: 21863 :: proposedTerms20
def proposedTerms18 : List ℕ := 19433 :: 19441 :: 19447 :: 19457 :: 19463 :: 19469 :: 19471 :: 19477 :: 19483 :: 19489 :: 19501 :: 19507 :: 19531 :: 98 :: 19541 :: 19543 :: 19553 :: 19559 :: 19571 :: 19577 :: 19583 :: 19597 :: 19603 :: 19609 :: 19661 :: 19681 :: 19687 :: 19697 :: 19699 :: 19709 :: 19717 :: 19727 :: 19739 :: 19751 :: 19753 :: 19759 :: 19763 :: 19777 :: 19793 :: 19801 :: 19813 :: 19819 :: 19841 :: 19843 :: 19853 :: 19861 :: 19867 :: 19889 :: 19891 :: 19913 :: 19919 :: 19927 :: 19937 :: 19949 :: 19961 :: 19963 :: 19973 :: 19979 :: 19991 :: 19993 :: 19997 :: 20011 :: 20021 :: 20023 :: 20029 :: 20047 :: 20051 :: 20063 :: 20071 :: 20089 :: 20101 :: 20107 :: 20113 :: 20117 :: 20123 :: 20129 :: 20143 :: 20147 :: 20149 :: 20161 :: 20173 :: 20177 :: 20183 :: 20201 :: 20219 :: 135 :: 20231 :: 20233 :: 20249 :: 20261 :: 20269 :: 20287 :: 20297 :: 20323 :: 20327 :: 20333 :: 20341 :: 20347 :: 20353 :: 20357 :: 20359 :: 20369 :: 20389 :: 20393 :: 20399 :: 20407 :: 20411 :: 20431 :: 20441 :: 20443 :: 20477 :: 20479 :: 20483 :: 20507 :: 20509 :: 20521 :: 20533 :: 20543 :: 104 :: 323 :: 20549 :: 20551 :: 20563 :: 20593 :: 20599 :: 20611 :: 20627 :: 20639 :: proposedTerms19
def proposedTerms17 : List ℕ := 18133 :: 18143 :: 18149 :: 18169 :: 18181 :: 18191 :: 18199 :: 18211 :: 18217 :: 18223 :: 18229 :: 18233 :: 18251 :: 18253 :: 18257 :: 18269 :: 18287 :: 18289 :: 18301 :: 18307 :: 18311 :: 18313 :: 18329 :: 18341 :: 18353 :: 18367 :: 18371 :: 18379 :: 18397 :: 205 :: 18401 :: 18413 :: 18427 :: 18433 :: 18439 :: 18443 :: 18451 :: 18457 :: 18461 :: 18481 :: 18493 :: 18503 :: 94 :: 18517 :: 18521 :: 18523 :: 18539 :: 18541 :: 18553 :: 18583 :: 18587 :: 18593 :: 18617 :: 18637 :: 18661 :: 18671 :: 18679 :: 18691 :: 18701 :: 18713 :: 18719 :: 18731 :: 18743 :: 18749 :: 18757 :: 18773 :: 18787 :: 18793 :: 18797 :: 18803 :: 18839 :: 18859 :: 18869 :: 18899 :: 18911 :: 18913 :: 18917 :: 129 :: 18919 :: 18947 :: 18959 :: 18973 :: 18979 :: 19001 :: 19009 :: 19013 :: 19031 :: 19037 :: 19051 :: 19069 :: 19073 :: 19079 :: 19081 :: 19087 :: 19121 :: 19139 :: 19141 :: 19157 :: 19163 :: 19181 :: 19183 :: 19207 :: 19211 :: 19213 :: 19219 :: 19231 :: 19237 :: 19249 :: 19259 :: 19267 :: 19273 :: 341 :: 19289 :: 19301 :: 19309 :: 19319 :: 19333 :: 19373 :: 19379 :: 19381 :: 19387 :: 19391 :: 19403 :: 19417 :: 19421 :: 19423 :: 19427 :: 19429 :: proposedTerms18
def proposedTerms16 : List ℕ := 16937 :: 16943 :: 16963 :: 16979 :: 16981 :: 16987 :: 16993 :: 17011 :: 17021 :: 17027 :: 17029 :: 17033 :: 17041 :: 17047 :: 17053 :: 17077 :: 17093 :: 17099 :: 17107 :: 17117 :: 17123 :: 17137 :: 17159 :: 17167 :: 17183 :: 17189 :: 17191 :: 17203 :: 17207 :: 17209 :: 17231 :: 17239 :: 17257 :: 17291 :: 17293 :: 17299 :: 17317 :: 17321 :: 17327 :: 17333 :: 17341 :: 17351 :: 17359 :: 17377 :: 17383 :: 17387 :: 17389 :: 17393 :: 17401 :: 17417 :: 361 :: 17419 :: 17431 :: 17443 :: 17449 :: 17467 :: 17471 :: 17477 :: 17483 :: 17489 :: 17491 :: 17497 :: 17509 :: 17519 :: 17539 :: 17551 :: 17569 :: 17573 :: 17579 :: 17581 :: 17597 :: 17599 :: 17609 :: 17623 :: 17627 :: 84 :: 17657 :: 17659 :: 17669 :: 17681 :: 17683 :: 17707 :: 17713 :: 17729 :: 17737 :: 17747 :: 17749 :: 17761 :: 17783 :: 17789 :: 17791 :: 17807 :: 17827 :: 17837 :: 17839 :: 17851 :: 17863 :: 17881 :: 17891 :: 377 :: 17903 :: 17909 :: 17911 :: 17921 :: 17923 :: 17929 :: 17939 :: 17957 :: 17959 :: 17971 :: 17977 :: 17981 :: 17987 :: 17989 :: 18013 :: 18041 :: 18043 :: 18047 :: 18049 :: 18059 :: 18061 :: 18077 :: 18089 :: 18097 :: 18119 :: 18121 :: 18127 :: 18131 :: proposedTerms17
def proposedTerms15 : List ℕ := 15671 :: 15679 :: 15683 :: 15727 :: 15731 :: 15733 :: 15737 :: 15739 :: 15749 :: 15761 :: 15767 :: 15773 :: 15787 :: 15791 :: 15797 :: 15803 :: 15809 :: 15817 :: 15823 :: 15859 :: 15877 :: 15881 :: 15887 :: 15889 :: 15901 :: 88 :: 15907 :: 15913 :: 15919 :: 15923 :: 15937 :: 15959 :: 15971 :: 15973 :: 15991 :: 16001 :: 16007 :: 16033 :: 16057 :: 16061 :: 16063 :: 16067 :: 16069 :: 16073 :: 16087 :: 16091 :: 16097 :: 16103 :: 16111 :: 16127 :: 16139 :: 16141 :: 16183 :: 16187 :: 16189 :: 16193 :: 16217 :: 16223 :: 16229 :: 16231 :: 16249 :: 16253 :: 16267 :: 16273 :: 16301 :: 16319 :: 16333 :: 16339 :: 16349 :: 16361 :: 16363 :: 16369 :: 16381 :: 16411 :: 16417 :: 16421 :: 16427 :: 16433 :: 16447 :: 105 :: 16451 :: 16453 :: 16477 :: 16481 :: 16487 :: 16493 :: 16519 :: 16529 :: 16547 :: 16553 :: 16561 :: 16567 :: 16573 :: 16603 :: 16607 :: 16619 :: 16631 :: 16633 :: 16649 :: 16651 :: 16657 :: 16661 :: 16673 :: 16691 :: 16693 :: 16699 :: 16703 :: 16729 :: 16741 :: 16747 :: 16759 :: 16763 :: 16787 :: 16811 :: 16823 :: 16829 :: 16831 :: 16843 :: 92 :: 16871 :: 16879 :: 16883 :: 16889 :: 16901 :: 16903 :: 16921 :: 16927 :: 16931 :: proposedTerms16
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

def prefixTable : List (ℕ × ℕ) := [(1, 1), (7, 4), (13, 9), (16, 8), (23, 6), (30, 25), (36, 12), (47, 10), (55, 49), (63, 15), (64, 16), (79, 14), (91, 27), (100, 20), (113, 21), (123, 22), (142, 18), (149, 35), (167, 24), (178, 169), (196, 28), (201, 33), (223, 26), (235, 85), (256, 32), (259, 57), (279, 77), (290, 30), (325, 34), (330, 39), (346, 55), (364, 38), (382, 51), (405, 40), (422, 91), (442, 36), (468, 121), (485, 42), (488, 65), (530, 44), (534, 45), (541, 529), (583, 48), (605, 119), (630, 46), (631, 95), (665, 81), (674, 143), (682, 50), (729, 63), (735, 52), (790, 54), (798, 115), (847, 56), (854, 841), (862, 187), (868, 69), (910, 62), (924, 125), (956, 87), (975, 64), (981, 133), (1032, 75), (1034, 58), (1084, 221), (1095, 60), (1122, 253), (1164, 68), (1189, 93), (1235, 70), (1289, 99), (1310, 74), (1332, 247), (1377, 66), (1381, 145), (1397, 161), (1450, 72), (1454, 289), (1527, 76), (1537, 155), (1562, 111), (1601, 203), (1610, 82), (1680, 117), (1691, 80), (1737, 209), (1770, 78), (1819, 217), (1846, 391), (1857, 86), (1877, 185), (1894, 123), (1946, 88), (2000, 105), (2039, 92), (2099, 361), (2124, 84), (2148, 377), (2206, 205), (2219, 94), (2254, 129), (2288, 341), (2318, 98), (2390, 135), (2423, 104), (2424, 323), (2514, 90), (2578, 259), (2608, 319), (2611, 96), (2712, 100), (2723, 299), (2753, 141), (2819, 106), (2866, 287), (2907, 153), (2928, 215), (2936, 116), (3014, 589), (3016, 407), (3039, 102), (3104, 175), (3148, 108), (3259, 110), (3296, 147), (3365, 611), (3378, 118), (3452, 437), (3456, 159), (3491, 112), (3533, 493), (3535, 275), (3606, 114), (3727, 120), (3744, 3721), (3769, 403), (3793, 301), (3856, 128), (3893, 165), (3979, 122), (4065, 171), (4104, 124), (4123, 329), (4159, 265), (4163, 629), (4201, 667), (4237, 132), (4303, 533), (4364, 126), (4395, 235), (4499, 134), (4542, 177), (4630, 130), (4691, 527), (4708, 343), (4711, 473), (4726, 183), (4753, 551), (4773, 142), (4910, 136), (4916, 189), (4926, 295), (5053, 851), (5057, 146), (5118, 201), (5163, 451), (5172, 245), (5206, 148), (5271, 559), (5326, 207), (5347, 140), (5486, 138), (5631, 144), (5647, 893), (5653, 305), (5654, 899), (5719, 371), (5753, 481), (5790, 158), (5813, 649), (5845, 213), (5861, 697), (5943, 152), (5989, 335), (6065, 219), (6098, 154), (6249, 150), (6368, 713), (6406, 156), (6512, 413), (6567, 160), (6593, 731), (6616, 517), (6644, 237), (6647, 703), (6732, 164), (6840, 195), (6899, 166), (6940, 427), (7062, 162), (7166, 325), (7200, 583), (7231, 168), (7330, 961), (7402, 170), (7463, 231), (7465, 817), (7581, 178), (7676, 943), (7689, 225), (7721, 1073), (7754, 172), (7890, 689), (7929, 174), (7933, 469), (8045, 355), (8106, 176), (8173, 243), (8202, 799), (8289, 182), (8411, 365), (8423, 249), (8456, 779), (8474, 184), (8655, 180), (8778, 671), (8787, 497), (8842, 186), (9031, 188), (9051, 395), (9057, 767), (9091, 1369), (9104, 261), (9105, 901), (9226, 194), (9299, 511), (9361, 255), (9429, 202), (9464, 989), (9516, 737), (9620, 190), (9629, 267), (9817, 196), (9851, 793), (9909, 279), (10018, 200), (10138, 1681), (10183, 273), (10225, 206), (10298, 781), (10365, 1003), (10418, 192), (10434, 415), (10468, 1363), (10617, 198), (10628, 1007), (10737, 553)]
def packedTable : List (ℕ × ℕ) :=
  let data : ℕ := 0x2296d3ef0b0c6955532219f100c0353eb4330d490ce2a1112d691780c86d1173a319220c4bc10b090be682e1343dd230ca440ff3e1ff490c279385011050d559222ff0618b140bcbd0ba371f10929f7b0b4b50b81230b210f90c16d7a0b65731f1d0f3430b03d163701d5040ae272b1880ac21431200e10d3af5f0b274331020e73d0aa483c1630a81f24722145680a27a1ab290a63b0c36c0a4552bf030ed1c205172db1a0a03719d6a09c262c9770969709a210db4c14f2e098522b9100d5202891709e251e12217341383011310637d100909108a8b08c150cf3722f41094220f5091c32d0c93d092043537f1270a0bd060888908e142271b0b70f1d9031571120f3d082580b12b086680eb1f07e3d215420842429b2627504109241491307c270ab5607a560a5250803f12d1819319e89110787907247113021ed2a0702309f041b54a0760d263450932506e6f06c2c0af41066171970224d4e074080d7150992911f2f06a4208d1e12b0b064650600313f1e1034005a5a1430106821087480621e155220812305e0d0cd3a17918054191693c05c27069360583407b110b9140560b1871b0d93104e210d12e0500b07546052090cb2706f1909b0a04c4912104048350a110091040422d0f71604a15063360462e05d190442a0fd1b03c0b0dd3203a0204b3308506040130572007d0e03e2a045060bb08349070383107308036370340603f2f0320808f090512205f0102e19077160302a2110702d0402c2a0410302a110791a0241405b1102817033120261203710027050222301e0b04d1403903020150550c01a160210501c120a90b0181202307012130160a0150d0140901b0c00e0f0100100f080310800a0b00c06019070060700803009060040600101
  ((List.range 257).foldl (fun (acc : ℕ × List (ℕ × ℕ)) k =>
    let word := data / (2 ^ (20 * k))
    let i := acc.1 + word % 256
    (i, (i, word / 256 % 4096) :: acc.2)) (0, [])).2.reverse
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem marksEq : packedTable = prefixTable := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedPrefix : (verifyPrefix 0 proposedTerms0 prefixTable verifiedPrimes).isSome = true := by
  decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem prefixTrace : PrefixTrace (fun i => prefixTable.lookup i) 10800 proposedTerms0.reverse := by
  have ht := verifyPrefix_trace verifiedPrimePool (marks := prefixTable) (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp
      (show prefixTable.all (fun e => 0 < e.1) = true by decide) e he)) checkedPrefix
  rw [show proposedTerms0.length = 10800 by decide +kernel] at ht
  exact ht

theorem fromPackedProfile (known : PrefixProfile (fun i => packedTable.lookup i) 10800) :
    build 10800 = proposedTerms0.reverse := by
  rw [marksEq] at known
  exact prefixTrace.build_eq known

end NextProfile

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem prefixHandover (known : PrefixProfile (fun i => NextProfile.packedTable.lookup i) 9500) :
    PrefixProfile (fun i => packedTable.lookup i) 9500 := by
  have split : NextProfile.packedTable =
      packedTable ++ NextProfile.packedTable.drop 239 := by decide +kernel
  have checked : (NextProfile.packedTable.drop 239).all
      (fun p => decide (9500 < p.1)) = true := by decide +kernel
  intro i hi upper
  have absent : (NextProfile.packedTable.drop 239).lookup i = none := by
    apply List.lookup_eq_none_iff.mpr
    intro p hp
    have later := of_decide_eq_true (List.all_eq_true.mp checked p hp)
    simpa using (show i ≠ p.1 by omega)
  have lookup : NextProfile.packedTable.lookup i = packedTable.lookup i := by
    rw [split, List.lookup_append, absent]
    cases packedTable.lookup i <;> rfl
  have value := known i hi upper
  dsimp only at value ⊢
  rw [lookup] at value
  exact value

def rangeState0 : ℕ × PackedShortReplayState := (9500, startPacked)
theorem rangeSound0 (known : PrefixProfile (fun i => NextProfile.packedTable.lookup i) 9500) :
    (rangeState0.2.expand indexedPrefix).Sound 13 12110 111109 rangeState0.1 :=
  startSound (prefixHandover known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint1 : ComputedPackedShortCheckpoint 13 12110 50
    rangeState0 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState1 : ℕ × PackedShortReplayState := rangeCheckpoint1.val
theorem rangeSound1 (known : PrefixProfile (fun i => NextProfile.packedTable.lookup i) 9500) :
    (rangeState1.2.expand indexedPrefix).Sound 13 12110 111109 rangeState1.1 :=
  rangeCheckpoint1.sound (by decide) (rangeSound0 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint2 : ComputedPackedShortCheckpoint 13 12110 50
    rangeState1 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState2 : ℕ × PackedShortReplayState := rangeCheckpoint2.val
theorem rangeSound2 (known : PrefixProfile (fun i => NextProfile.packedTable.lookup i) 9500) :
    (rangeState2.2.expand indexedPrefix).Sound 13 12110 111109 rangeState2.1 :=
  rangeCheckpoint2.sound (by decide) (rangeSound1 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint3 : ComputedPackedShortCheckpoint 13 12110 50
    rangeState2 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState3 : ℕ × PackedShortReplayState := rangeCheckpoint3.val
theorem rangeSound3 (known : PrefixProfile (fun i => NextProfile.packedTable.lookup i) 9500) :
    (rangeState3.2.expand indexedPrefix).Sound 13 12110 111109 rangeState3.1 :=
  rangeCheckpoint3.sound (by decide) (rangeSound2 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint4 : ComputedPackedShortCheckpoint 13 12110 50
    rangeState3 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState4 : ℕ × PackedShortReplayState := rangeCheckpoint4.val
theorem rangeSound4 (known : PrefixProfile (fun i => NextProfile.packedTable.lookup i) 9500) :
    (rangeState4.2.expand indexedPrefix).Sound 13 12110 111109 rangeState4.1 :=
  rangeCheckpoint4.sound (by decide) (rangeSound3 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint5 : ComputedPackedShortCheckpoint 13 12110 50
    rangeState4 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState5 : ℕ × PackedShortReplayState := rangeCheckpoint5.val
theorem rangeSound5 (known : PrefixProfile (fun i => NextProfile.packedTable.lookup i) 9500) :
    (rangeState5.2.expand indexedPrefix).Sound 13 12110 111109 rangeState5.1 :=
  rangeCheckpoint5.sound (by decide) (rangeSound4 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint6 : ComputedPackedShortCheckpoint 13 12110 50
    rangeState5 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState6 : ℕ × PackedShortReplayState := rangeCheckpoint6.val
theorem rangeSound6 (known : PrefixProfile (fun i => NextProfile.packedTable.lookup i) 9500) :
    (rangeState6.2.expand indexedPrefix).Sound 13 12110 111109 rangeState6.1 :=
  rangeCheckpoint6.sound (by decide) (rangeSound5 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint7 : ComputedPackedShortCheckpoint 13 12110 50
    rangeState6 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState7 : ℕ × PackedShortReplayState := rangeCheckpoint7.val
theorem rangeSound7 (known : PrefixProfile (fun i => NextProfile.packedTable.lookup i) 9500) :
    (rangeState7.2.expand indexedPrefix).Sound 13 12110 111109 rangeState7.1 :=
  rangeCheckpoint7.sound (by decide) (rangeSound6 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint8 : ComputedPackedShortCheckpoint 13 12110 50
    rangeState7 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState8 : ℕ × PackedShortReplayState := rangeCheckpoint8.val
theorem rangeSound8 (known : PrefixProfile (fun i => NextProfile.packedTable.lookup i) 9500) :
    (rangeState8.2.expand indexedPrefix).Sound 13 12110 111109 rangeState8.1 :=
  rangeCheckpoint8.sound (by decide) (rangeSound7 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint9 : ComputedPackedShortCheckpoint 13 12110 50
    rangeState8 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState9 : ℕ × PackedShortReplayState := rangeCheckpoint9.val
theorem rangeSound9 (known : PrefixProfile (fun i => NextProfile.packedTable.lookup i) 9500) :
    (rangeState9.2.expand indexedPrefix).Sound 13 12110 111109 rangeState9.1 :=
  rangeCheckpoint9.sound (by decide) (rangeSound8 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint10 : ComputedPackedShortCheckpoint 13 12110 50
    rangeState9 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState10 : ℕ × PackedShortReplayState := rangeCheckpoint10.val
theorem rangeSound10 (known : PrefixProfile (fun i => NextProfile.packedTable.lookup i) 9500) :
    (rangeState10.2.expand indexedPrefix).Sound 13 12110 111109 rangeState10.1 :=
  rangeCheckpoint10.sound (by decide) (rangeSound9 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint11 : ComputedPackedShortCheckpoint 13 12110 50
    rangeState10 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState11 : ℕ × PackedShortReplayState := rangeCheckpoint11.val
theorem rangeSound11 (known : PrefixProfile (fun i => NextProfile.packedTable.lookup i) 9500) :
    (rangeState11.2.expand indexedPrefix).Sound 13 12110 111109 rangeState11.1 :=
  rangeCheckpoint11.sound (by decide) (rangeSound10 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint12 : ComputedPackedShortCheckpoint 13 12110 50
    rangeState11 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState12 : ℕ × PackedShortReplayState := rangeCheckpoint12.val
theorem rangeSound12 (known : PrefixProfile (fun i => NextProfile.packedTable.lookup i) 9500) :
    (rangeState12.2.expand indexedPrefix).Sound 13 12110 111109 rangeState12.1 :=
  rangeCheckpoint12.sound (by decide) (rangeSound11 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint13 : ComputedPackedShortCheckpoint 13 12110 50
    rangeState12 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState13 : ℕ × PackedShortReplayState := rangeCheckpoint13.val
theorem rangeSound13 (known : PrefixProfile (fun i => NextProfile.packedTable.lookup i) 9500) :
    (rangeState13.2.expand indexedPrefix).Sound 13 12110 111109 rangeState13.1 :=
  rangeCheckpoint13.sound (by decide) (rangeSound12 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint14 : ComputedPackedShortCheckpoint 13 12110 50
    rangeState13 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState14 : ℕ × PackedShortReplayState := rangeCheckpoint14.val
theorem rangeSound14 (known : PrefixProfile (fun i => NextProfile.packedTable.lookup i) 9500) :
    (rangeState14.2.expand indexedPrefix).Sound 13 12110 111109 rangeState14.1 :=
  rangeCheckpoint14.sound (by decide) (rangeSound13 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint15 : ComputedPackedShortCheckpoint 13 12110 50
    rangeState14 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState15 : ℕ × PackedShortReplayState := rangeCheckpoint15.val
theorem rangeSound15 (known : PrefixProfile (fun i => NextProfile.packedTable.lookup i) 9500) :
    (rangeState15.2.expand indexedPrefix).Sound 13 12110 111109 rangeState15.1 :=
  rangeCheckpoint15.sound (by decide) (rangeSound14 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint16 : ComputedPackedShortCheckpoint 13 12110 50
    rangeState15 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState16 : ℕ × PackedShortReplayState := rangeCheckpoint16.val
theorem rangeSound16 (known : PrefixProfile (fun i => NextProfile.packedTable.lookup i) 9500) :
    (rangeState16.2.expand indexedPrefix).Sound 13 12110 111109 rangeState16.1 :=
  rangeCheckpoint16.sound (by decide) (rangeSound15 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint17 : ComputedPackedShortCheckpoint 13 12110 50
    rangeState16 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState17 : ℕ × PackedShortReplayState := rangeCheckpoint17.val
theorem rangeSound17 (known : PrefixProfile (fun i => NextProfile.packedTable.lookup i) 9500) :
    (rangeState17.2.expand indexedPrefix).Sound 13 12110 111109 rangeState17.1 :=
  rangeCheckpoint17.sound (by decide) (rangeSound16 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint18 : ComputedPackedShortCheckpoint 13 12110 50
    rangeState17 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState18 : ℕ × PackedShortReplayState := rangeCheckpoint18.val
theorem rangeSound18 (known : PrefixProfile (fun i => NextProfile.packedTable.lookup i) 9500) :
    (rangeState18.2.expand indexedPrefix).Sound 13 12110 111109 rangeState18.1 :=
  rangeCheckpoint18.sound (by decide) (rangeSound17 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint19 : ComputedPackedShortCheckpoint 13 12110 50
    rangeState18 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState19 : ℕ × PackedShortReplayState := rangeCheckpoint19.val
theorem rangeSound19 (known : PrefixProfile (fun i => NextProfile.packedTable.lookup i) 9500) :
    (rangeState19.2.expand indexedPrefix).Sound 13 12110 111109 rangeState19.1 :=
  rangeCheckpoint19.sound (by decide) (rangeSound18 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint20 : ComputedPackedShortCheckpoint 13 12110 50
    rangeState19 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState20 : ℕ × PackedShortReplayState := rangeCheckpoint20.val
theorem rangeSound20 (known : PrefixProfile (fun i => NextProfile.packedTable.lookup i) 9500) :
    (rangeState20.2.expand indexedPrefix).Sound 13 12110 111109 rangeState20.1 :=
  rangeCheckpoint20.sound (by decide) (rangeSound19 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint21 : ComputedPackedShortCheckpoint 13 12110 50
    rangeState20 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState21 : ℕ × PackedShortReplayState := rangeCheckpoint21.val
theorem rangeSound21 (known : PrefixProfile (fun i => NextProfile.packedTable.lookup i) 9500) :
    (rangeState21.2.expand indexedPrefix).Sound 13 12110 111109 rangeState21.1 :=
  rangeCheckpoint21.sound (by decide) (rangeSound20 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint22 : ComputedPackedShortCheckpoint 13 12110 50
    rangeState21 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState22 : ℕ × PackedShortReplayState := rangeCheckpoint22.val
theorem rangeSound22 (known : PrefixProfile (fun i => NextProfile.packedTable.lookup i) 9500) :
    (rangeState22.2.expand indexedPrefix).Sound 13 12110 111109 rangeState22.1 :=
  rangeCheckpoint22.sound (by decide) (rangeSound21 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint23 : ComputedPackedShortCheckpoint 13 12110 50
    rangeState22 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState23 : ℕ × PackedShortReplayState := rangeCheckpoint23.val
theorem rangeSound23 (known : PrefixProfile (fun i => NextProfile.packedTable.lookup i) 9500) :
    (rangeState23.2.expand indexedPrefix).Sound 13 12110 111109 rangeState23.1 :=
  rangeCheckpoint23.sound (by decide) (rangeSound22 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint24 : ComputedPackedShortCheckpoint 13 12110 50
    rangeState23 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState24 : ℕ × PackedShortReplayState := rangeCheckpoint24.val
theorem rangeSound24 (known : PrefixProfile (fun i => NextProfile.packedTable.lookup i) 9500) :
    (rangeState24.2.expand indexedPrefix).Sound 13 12110 111109 rangeState24.1 :=
  rangeCheckpoint24.sound (by decide) (rangeSound23 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint25 : ComputedPackedShortCheckpoint 13 12110 50
    rangeState24 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState25 : ℕ × PackedShortReplayState := rangeCheckpoint25.val
theorem rangeSound25 (known : PrefixProfile (fun i => NextProfile.packedTable.lookup i) 9500) :
    (rangeState25.2.expand indexedPrefix).Sound 13 12110 111109 rangeState25.1 :=
  rangeCheckpoint25.sound (by decide) (rangeSound24 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint26 : ComputedPackedShortCheckpoint 13 12110 50
    rangeState25 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState26 : ℕ × PackedShortReplayState := rangeCheckpoint26.val
theorem rangeSound26 (known : PrefixProfile (fun i => NextProfile.packedTable.lookup i) 9500) :
    (rangeState26.2.expand indexedPrefix).Sound 13 12110 111109 rangeState26.1 :=
  rangeCheckpoint26.sound (by decide) (rangeSound25 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint27 : ComputedPackedShortCheckpoint 13 12110 50
    rangeState26 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState27 : ℕ × PackedShortReplayState := rangeCheckpoint27.val
theorem rangeSound27 (known : PrefixProfile (fun i => NextProfile.packedTable.lookup i) 9500) :
    (rangeState27.2.expand indexedPrefix).Sound 13 12110 111109 rangeState27.1 :=
  rangeCheckpoint27.sound (by decide) (rangeSound26 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint28 : ComputedPackedShortCheckpoint 13 12110 50
    rangeState27 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState28 : ℕ × PackedShortReplayState := rangeCheckpoint28.val
theorem rangeSound28 (known : PrefixProfile (fun i => NextProfile.packedTable.lookup i) 9500) :
    (rangeState28.2.expand indexedPrefix).Sound 13 12110 111109 rangeState28.1 :=
  rangeCheckpoint28.sound (by decide) (rangeSound27 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint29 : ComputedPackedShortCheckpoint 13 12110 50
    rangeState28 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState29 : ℕ × PackedShortReplayState := rangeCheckpoint29.val
theorem rangeSound29 (known : PrefixProfile (fun i => NextProfile.packedTable.lookup i) 9500) :
    (rangeState29.2.expand indexedPrefix).Sound 13 12110 111109 rangeState29.1 :=
  rangeCheckpoint29.sound (by decide) (rangeSound28 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint30 : ComputedPackedShortCheckpoint 13 12110 50
    rangeState29 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState30 : ℕ × PackedShortReplayState := rangeCheckpoint30.val
theorem rangeSound30 (known : PrefixProfile (fun i => NextProfile.packedTable.lookup i) 9500) :
    (rangeState30.2.expand indexedPrefix).Sound 13 12110 111109 rangeState30.1 :=
  rangeCheckpoint30.sound (by decide) (rangeSound29 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint31 : ComputedPackedShortCheckpoint 13 12110 50
    rangeState30 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState31 : ℕ × PackedShortReplayState := rangeCheckpoint31.val
theorem rangeSound31 (known : PrefixProfile (fun i => NextProfile.packedTable.lookup i) 9500) :
    (rangeState31.2.expand indexedPrefix).Sound 13 12110 111109 rangeState31.1 :=
  rangeCheckpoint31.sound (by decide) (rangeSound30 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint32 : ComputedPackedShortCheckpoint 13 12110 50
    rangeState31 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState32 : ℕ × PackedShortReplayState := rangeCheckpoint32.val
theorem rangeSound32 (known : PrefixProfile (fun i => NextProfile.packedTable.lookup i) 9500) :
    (rangeState32.2.expand indexedPrefix).Sound 13 12110 111109 rangeState32.1 :=
  rangeCheckpoint32.sound (by decide) (rangeSound31 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint33 : ComputedPackedShortCheckpoint 13 12110 50
    rangeState32 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState33 : ℕ × PackedShortReplayState := rangeCheckpoint33.val
theorem rangeSound33 (known : PrefixProfile (fun i => NextProfile.packedTable.lookup i) 9500) :
    (rangeState33.2.expand indexedPrefix).Sound 13 12110 111109 rangeState33.1 :=
  rangeCheckpoint33.sound (by decide) (rangeSound32 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint34 : ComputedPackedShortCheckpoint 13 12110 50
    rangeState33 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState34 : ℕ × PackedShortReplayState := rangeCheckpoint34.val
theorem rangeSound34 (known : PrefixProfile (fun i => NextProfile.packedTable.lookup i) 9500) :
    (rangeState34.2.expand indexedPrefix).Sound 13 12110 111109 rangeState34.1 :=
  rangeCheckpoint34.sound (by decide) (rangeSound33 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint35 : ComputedPackedShortCheckpoint 13 12110 50
    rangeState34 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState35 : ℕ × PackedShortReplayState := rangeCheckpoint35.val
theorem rangeSound35 (known : PrefixProfile (fun i => NextProfile.packedTable.lookup i) 9500) :
    (rangeState35.2.expand indexedPrefix).Sound 13 12110 111109 rangeState35.1 :=
  rangeCheckpoint35.sound (by decide) (rangeSound34 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint36 : ComputedPackedShortCheckpoint 13 12110 50
    rangeState35 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState36 : ℕ × PackedShortReplayState := rangeCheckpoint36.val
theorem rangeSound36 (known : PrefixProfile (fun i => NextProfile.packedTable.lookup i) 9500) :
    (rangeState36.2.expand indexedPrefix).Sound 13 12110 111109 rangeState36.1 :=
  rangeCheckpoint36.sound (by decide) (rangeSound35 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint37 : ComputedPackedShortCheckpoint 13 12110 50
    rangeState36 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState37 : ℕ × PackedShortReplayState := rangeCheckpoint37.val
theorem rangeSound37 (known : PrefixProfile (fun i => NextProfile.packedTable.lookup i) 9500) :
    (rangeState37.2.expand indexedPrefix).Sound 13 12110 111109 rangeState37.1 :=
  rangeCheckpoint37.sound (by decide) (rangeSound36 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint38 : ComputedPackedShortCheckpoint 13 12110 50
    rangeState37 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState38 : ℕ × PackedShortReplayState := rangeCheckpoint38.val
theorem rangeSound38 (known : PrefixProfile (fun i => NextProfile.packedTable.lookup i) 9500) :
    (rangeState38.2.expand indexedPrefix).Sound 13 12110 111109 rangeState38.1 :=
  rangeCheckpoint38.sound (by decide) (rangeSound37 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint39 : ComputedPackedShortCheckpoint 13 12110 50
    rangeState38 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState39 : ℕ × PackedShortReplayState := rangeCheckpoint39.val
theorem rangeSound39 (known : PrefixProfile (fun i => NextProfile.packedTable.lookup i) 9500) :
    (rangeState39.2.expand indexedPrefix).Sound 13 12110 111109 rangeState39.1 :=
  rangeCheckpoint39.sound (by decide) (rangeSound38 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint40 : ComputedPackedShortCheckpoint 13 12110 50
    rangeState39 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState40 : ℕ × PackedShortReplayState := rangeCheckpoint40.val
theorem rangeSound40 (known : PrefixProfile (fun i => NextProfile.packedTable.lookup i) 9500) :
    (rangeState40.2.expand indexedPrefix).Sound 13 12110 111109 rangeState40.1 :=
  rangeCheckpoint40.sound (by decide) (rangeSound39 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint41 : ComputedPackedShortCheckpoint 13 12110 50
    rangeState40 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState41 : ℕ × PackedShortReplayState := rangeCheckpoint41.val
theorem rangeSound41 (known : PrefixProfile (fun i => NextProfile.packedTable.lookup i) 9500) :
    (rangeState41.2.expand indexedPrefix).Sound 13 12110 111109 rangeState41.1 :=
  rangeCheckpoint41.sound (by decide) (rangeSound40 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint42 : ComputedPackedShortCheckpoint 13 12110 50
    rangeState41 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState42 : ℕ × PackedShortReplayState := rangeCheckpoint42.val
theorem rangeSound42 (known : PrefixProfile (fun i => NextProfile.packedTable.lookup i) 9500) :
    (rangeState42.2.expand indexedPrefix).Sound 13 12110 111109 rangeState42.1 :=
  rangeCheckpoint42.sound (by decide) (rangeSound41 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint43 : ComputedPackedShortCheckpoint 13 12110 50
    rangeState42 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState43 : ℕ × PackedShortReplayState := rangeCheckpoint43.val
theorem rangeSound43 (known : PrefixProfile (fun i => NextProfile.packedTable.lookup i) 9500) :
    (rangeState43.2.expand indexedPrefix).Sound 13 12110 111109 rangeState43.1 :=
  rangeCheckpoint43.sound (by decide) (rangeSound42 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint44 : ComputedPackedShortCheckpoint 13 12110 50
    rangeState43 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState44 : ℕ × PackedShortReplayState := rangeCheckpoint44.val
theorem rangeSound44 (known : PrefixProfile (fun i => NextProfile.packedTable.lookup i) 9500) :
    (rangeState44.2.expand indexedPrefix).Sound 13 12110 111109 rangeState44.1 :=
  rangeCheckpoint44.sound (by decide) (rangeSound43 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint45 : ComputedPackedShortCheckpoint 13 12110 50
    rangeState44 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState45 : ℕ × PackedShortReplayState := rangeCheckpoint45.val
theorem rangeSound45 (known : PrefixProfile (fun i => NextProfile.packedTable.lookup i) 9500) :
    (rangeState45.2.expand indexedPrefix).Sound 13 12110 111109 rangeState45.1 :=
  rangeCheckpoint45.sound (by decide) (rangeSound44 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint46 : ComputedPackedShortCheckpoint 13 12110 50
    rangeState45 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState46 : ℕ × PackedShortReplayState := rangeCheckpoint46.val
theorem rangeSound46 (known : PrefixProfile (fun i => NextProfile.packedTable.lookup i) 9500) :
    (rangeState46.2.expand indexedPrefix).Sound 13 12110 111109 rangeState46.1 :=
  rangeCheckpoint46.sound (by decide) (rangeSound45 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint47 : ComputedPackedShortCheckpoint 13 12110 50
    rangeState46 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState47 : ℕ × PackedShortReplayState := rangeCheckpoint47.val
theorem rangeSound47 (known : PrefixProfile (fun i => NextProfile.packedTable.lookup i) 9500) :
    (rangeState47.2.expand indexedPrefix).Sound 13 12110 111109 rangeState47.1 :=
  rangeCheckpoint47.sound (by decide) (rangeSound46 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint48 : ComputedPackedShortCheckpoint 13 12110 3
    rangeState47 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState48 : ℕ × PackedShortReplayState := rangeCheckpoint48.val
theorem rangeSound48 (known : PrefixProfile (fun i => NextProfile.packedTable.lookup i) 9500) :
    (rangeState48.2.expand indexedPrefix).Sound 13 12110 111109 rangeState48.1 :=
  rangeCheckpoint48.sound (by decide) (rangeSound47 known)

def rangeEnd := rangeState48
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rangeEndIndex : rangeEnd.1 = 10800 := rfl
theorem rangeEndCorrect (known : PrefixProfile (fun i => NextProfile.packedTable.lookup i) 9500) :
    (rangeEnd.2.expand indexedPrefix).history = build 10800 := rangeEndIndex ▸ (rangeSound48 known).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rangeEndHistory : (rangeEnd.2.expand indexedPrefix).history = NextProfile.proposedTerms0.reverse := by
  decide +kernel
theorem rangeEndProfile (known : PrefixProfile (fun i => NextProfile.packedTable.lookup i) 9500) :
    PrefixProfile (fun i => NextProfile.packedTable.lookup i) 10800 := by
  rw [NextProfile.marksEq]
  exact NextProfile.prefixTrace.profile ((rangeEndCorrect known).symm.trans rangeEndHistory)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a381616_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro known
  refine ⟨rangeEndProfile known, ?_⟩
  intro n hn
  exact hn.elim
