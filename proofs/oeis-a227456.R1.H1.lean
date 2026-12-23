import OMAReductions.R_oeis_a227456_R1

/-- Each entry specifies where to insert the new vertex into the preceding cycle.
The rows with explicit seed cycles do not use their insertion entries. -/
def insertionIndex : Array ℕ := #[
  0, 0, 1, 1, 3, 4, 2, 4, 4, 2, 8, 7, 1, 0, 6, 1, 12, 6, 3, 8,
  7, 1, 17, 18, 6, 22, 14, 1, 14, 13, 9, 12, 15, 1, 16, 34, 8, 19, 16, 11,
  0, 16, 3, 21, 29, 1, 34, 32, 2, 25, 19, 10, 23, 19, 8, 38, 30, 4, 27, 25,
  8, 52, 21, 3, 25, 27, 14, 26, 54, 8, 51, 24, 7, 27, 31, 12, 38, 28, 16, 43,
  28, 14, 44, 30, 10, 31, 29, 2, 34, 37, 1, 38, 41, 5, 49, 59, 1, 37, 44, 16,
  35, 38, 9, 42, 35, 1, 72, 43, 26, 41, 90, 2, 48, 49, 11, 46, 48, 13, 63, 40,
  2
]

def cycle : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    if n + 1 = 1 then [0, 1]
    else
    if n + 1 = 13 then [0, 12, 3, 9, 6, 2, 7, 8, 13, 11, 4, 10, 5, 1]
    else
    if n + 1 = 40 then [0, 3, 33, 24, 36, 30, 18, 6, 9, 39, 15, 21, 27, 12, 38, 16, 37, 11, 40, 23, 34, 5, 8, 28, 14, 26, 35, 22, 13, 19, 17, 4, 10, 25, 20, 2, 7, 29, 32, 31, 1]
    else
      (cycle n).insertIdx insertionIndex[n + 1]! (n + 1)

def CheckedCycle (n : ℕ) (xs : List ℕ) : Prop :=
  xs.length = n + 1 ∧ xs.Nodup ∧
    (∀ i : Fin (n + 1), xs[i.val]! < n + 1) ∧
    xs[0]! = 0 ∧ xs[n]! = 1 ∧
    ∀ i : Fin (n + 1), (4 * (xs[i.val]! ^ 2 + xs[(i + 1).val]!) - 1).Prime

/-- In-range distinct list entries give a bijection on the vertices of the cycle. -/
theorem cycleOfList {n : ℕ} (hn : 0 < n) (xs : List ℕ) (h : CheckedCycle n xs) :
    ∃ s : Equiv.Perm (Fin (n + 1)), s 0 = 0 ∧ s (Fin.last n) = 1 ∧
      ∀ k : Fin (n + 1), (4 * ((s k).val ^ 2 + (s (k + 1)).val) - 1).Prime := by
  obtain ⟨hlen, hnodup, hinRange, hzero, hlast, hprime⟩ := h
  let f : Fin (n + 1) → Fin (n + 1) := fun i => ⟨xs[i.val]!, hinRange i⟩
  have hf : Function.Injective f := by
    intro i j hij
    have hi : i.val < xs.length := by rw [hlen]; exact i.isLt
    have hj : j.val < xs.length := by rw [hlen]; exact j.isLt
    have hval : xs[i.val]! = xs[j.val]! := congrArg Fin.val hij
    rw [getElem!_pos xs _ hi, getElem!_pos xs _ hj] at hval
    exact Fin.ext (hnodup.getElem_inj_iff.mp hval)
  let s := Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩
  refine ⟨s, Fin.ext ?_, Fin.ext ?_, hprime⟩
  · simpa [s, f] using hzero
  · simpa [s, f, Fin.val_one, Nat.mod_eq_of_lt (show 1 < n + 1 by omega)] using hlast

def PrimeEdge (u v : ℕ) : Prop := (4 * (u ^ 2 + v) - 1).Prime

def PrimePath (n : ℕ) (xs : List ℕ) : Prop :=
  xs.length = n + 1 ∧ xs.Nodup ∧ xs.head? = some 0 ∧ xs.getLast? = some 1 ∧
    xs.all (fun x => decide (x ≤ n)) = true ∧ xs.IsChain PrimeEdge

/-- Replacing one edge by two edges through the new largest vertex extends the path. -/
theorem insertVertex (n : ℕ) (before : List ℕ) (u v : ℕ) (after : List ℕ)
    (old : PrimePath n (before ++ u :: v :: after))
    (enter : PrimeEdge u (n + 1)) (leave : PrimeEdge (n + 1) v) :
    PrimePath (n + 1) (before ++ u :: (n + 1) :: v :: after) := by
  rcases old with ⟨hlen, hnd, hfirst, hlast, hbound, hchain⟩
  have perm : (before ++ u :: (n + 1) :: v :: after).Perm
      ((n + 1) :: (before ++ u :: v :: after)) := by
    simpa only [List.append_assoc, List.singleton_append] using
      (List.perm_middle (a := n + 1) (l₁ := before ++ [u]) (l₂ := v :: after))
  have small (a : ℕ) (ha : a ∈ before ++ u :: v :: after) : a ≤ n :=
    of_decide_eq_true (List.all_eq_true.1 hbound a ha)
  have newAbsent : n + 1 ∉ before ++ u :: v :: after := by
    intro h
    exact (Nat.not_succ_le_self n) (small _ h)
  refine ⟨?_, perm.symm.nodup (List.nodup_cons.2 ⟨newAbsent, hnd⟩), ?_, ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_cons] at hlen ⊢
    omega
  · cases before <;> simpa using hfirst
  · simpa using hlast
  · apply List.all_eq_true.2
    intro a ha
    rcases List.mem_cons.1 (perm.mem_iff.1 ha) with rfl | ha
    · exact decide_eq_true le_rfl
    · exact decide_eq_true ((small _ ha).trans (Nat.le_succ _))
  · have oldParts := List.isChain_append_cons_cons.1 hchain
    exact List.isChain_append_cons_cons.2 ⟨oldParts.1, enter,
      List.isChain_cons_cons.2 ⟨leave, oldParts.2.2⟩⟩

theorem checkedOfPath {n : ℕ} (xs : List ℕ) (h : PrimePath n xs) :
    CheckedCycle n xs := by
  rcases h with ⟨hlen, hnd, hfirst, hlast, hbound, hchain⟩
  have forwardFirst : xs[0]! = 0 := by
    cases xs with
    | nil => simp at hfirst
    | cons a xs => simpa using hfirst
  have forwardLast : xs[n]! = 1 := by
    have hne : xs ≠ [] := by
      intro he
      simp [he] at hlen
    have hlast' : xs.getLast hne = 1 := Option.some.inj
      ((List.getLast?_eq_some_getLast hne).symm.trans hlast)
    have hpos : xs.length - 1 < xs.length := by omega
    have hvalue : xs[xs.length - 1]! = 1 := by
      rw [getElem!_pos xs _ hpos, ← List.getLast_eq_getElem hne]
      exact hlast'
    simpa only [hlen, Nat.add_sub_cancel] using hvalue
  refine ⟨hlen, hnd, ?_, forwardFirst, forwardLast, ?_⟩
  · intro i
    have hi : i.val < xs.length := by rw [hlen]; exact i.isLt
    rw [getElem!_pos xs _ hi]
    exact Nat.lt_succ_of_le (of_decide_eq_true (List.all_eq_true.1 hbound _ (List.getElem_mem hi)))
  · intro i
    by_cases he : i = Fin.last n
    · subst i
      simp only [Fin.last_add_one, Fin.val_zero, Fin.val_last, forwardFirst, forwardLast]
      decide
    · have hlt := lt_of_le_of_ne (Fin.le_last i) he
      have hnext : i.val + 1 < xs.length := by
        change i.val < n at hlt
        omega
      have hcur : i.val < xs.length := by omega
      rw [Fin.val_add_one_of_lt hlt, getElem!_pos xs _ hcur, getElem!_pos xs _ hnext]
      exact List.isChain_iff_getElem.1 hchain i.val hnext

set_option maxRecDepth 8192 in
theorem certified1 : PrimePath 1 (cycle 1) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  norm_num [cycle, List.isChain_cons_cons, PrimeEdge]

set_option maxRecDepth 8192 in
theorem certified13 : PrimePath 13 (cycle 13) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  norm_num [cycle, List.isChain_cons_cons, PrimeEdge]

set_option maxRecDepth 8192 in
theorem certified40 : PrimePath 40 (cycle 40) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  norm_num [cycle, List.isChain_cons_cons, PrimeEdge]

abbrev Q (p : ℕ) : Prop := 2 ≤ p ∧ p < 58564 ∧ ∀ m < 242, 2 ≤ m → m * m ≤ p → p % m ≠ 0

theorem pc {p : ℕ} (h : Q p) : p.Prime :=
  Nat.prime_def_le_sqrt.2 ⟨h.1, fun m h2 hm hd => h.2.2 m (by
    have := Nat.le_sqrt.1 hm; nlinarith [h.2.1]) h2 (Nat.le_sqrt.1 hm) (Nat.mod_eq_zero_of_dvd hd)⟩

theorem ins {b a : List ℕ} {u v x j : ℕ} (hb : b.length = j) :
    (b ++ u :: v :: a).insertIdx (j + 1) x = b ++ u :: x :: v :: a := by
  subst hb; induction b <;> simp_all [List.insertIdx_succ_cons]

theorem split (l : List ℕ) (j : ℕ) (h : j + 1 < l.length) :
    l = l.take j ++ l[j]! :: l[j + 1]! :: l.drop (j + 2) := by
  rw [getElem!_pos l j (by omega), getElem!_pos l (j + 1) h, ← List.drop_eq_getElem_cons,
    ← List.drop_eq_getElem_cons, List.take_append_drop]

theorem step {n j : ℕ} (h : PrimePath n (cycle n)) (h1 : n ≠ 0) (h13 : n + 1 ≠ 13)
    (h40 : n + 1 ≠ 40) (hj : insertionIndex[n + 1]! = j + 1) (hjn : j + 1 < n + 1)
    (q1 : Q (4 * ((cycle n)[j]! ^ 2 + (n + 1)) - 1))
    (q2 : Q (4 * ((n + 1) ^ 2 + (cycle n)[j + 1]!) - 1)) :
    PrimePath (n + 1) (cycle (n + 1)) := by
  have e := split (cycle n) j (by rw [h.1]; omega)
  rw [cycle, if_neg (show n + 1 ≠ 1 by omega), if_neg h13, if_neg h40, hj, e,
    ins (by simp [h.1]; omega)]
  exact insertVertex n _ _ _ _ (e ▸ h) (pc q1) (pc q2)

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 1000 in
theorem edges : ∀ n < 119, n + 1 + 1 = 13 ∨ n + 1 + 1 = 40 ∨
    0 < insertionIndex[n + 1 + 1]! ∧ insertionIndex[n + 1 + 1]! < n + 1 + 1 ∧
    Q (4 * ((cycle (n + 1))[insertionIndex[n + 1 + 1]! - 1]! ^ 2 + (n + 1 + 1)) - 1) ∧
    Q (4 * ((n + 1 + 1) ^ 2 + (cycle (n + 1))[insertionIndex[n + 1 + 1]! - 1 + 1]!) - 1) := by
  decide +kernel

theorem paths : ∀ n, n < 120 → PrimePath (n + 1) (cycle (n + 1))
  | 0, _ => certified1
  | n + 1, hn =>
    if h13 : n + 1 + 1 = 13 then by rw [h13]; exact certified13
    else if h40 : n + 1 + 1 = 40 then by rw [h40]; exact certified40
    else
      have ⟨a, b, c, d⟩ := ((edges n (by omega)).resolve_left h13).resolve_left h40
      step (paths n (by omega)) (by omega) h13 h40 (by omega) (by omega) c d

theorem OMA.solution : OMA.R_oeis_a227456_R1.H1 := fun
  | n + 1, hn, _ => cycleOfList n.succ_pos _ (checkedOfPath _ (paths n (by omega)))
