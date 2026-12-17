import OMAStatements.S_oeis_a273059

-- Problem: oeis-a273059
-- Credit: @agi2029

namespace OMA.S_oeis_a273059

/-- The letters of the substitution in Queens in Exile, Sections 3 and 4. -/
inductive Letter where
  | a | b | c
  deriving DecidableEq

private def theta : Letter → List Letter
  | .a => [.c, .a, .b, .a, .a, .b, .a]
  | .b => [.c, .a, .b, .a, .b, .a]
  | .c => [.c, .a, .b, .a]

private def tau : Letter → List Letter
  | .a => [.a, .b]
  | .b => [.a, .c]
  | .c => [.a]

private def rho : Letter → List Letter
  | .a => [.b, .a]
  | .b => [.c, .a]
  | .c => [.a]

private def thetaWord : ℕ → List Letter
  | 0 => [.c]
  | n + 1 => (thetaWord n).flatMap theta

private def tauWord : ℕ → List Letter
  | 0 => [.c]
  | n + 1 => (tauWord n).flatMap tau

private def runCode : Letter → ℕ
  | .a => 6
  | .b => 5
  | .c => 3

private def dx : Letter → ℕ
  | .a => 2
  | _ => 1

private def dm : Letter → ℕ
  | .b => 2
  | _ => 1

private def dy (l : Letter) : ℕ := dx l + dm l
private def dp (l : Letter) : ℕ := dx l + dy l

private theorem gapWord_theta (n : ℕ) : gapWord n = (thetaWord n).map runCode := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [gapWord, thetaWord, ih, List.flatMap_map, List.map_flatMap]
    congr 1
    funext l
    cases l <;> rfl

private theorem differences_theta (n : ℕ) :
    differences n = (thetaWord (n + 1)).map dy := by
  rw [differences, gapWord_theta, thetaWord, List.flatMap_map, List.map_flatMap]
  congr 1
  funext l
  cases l <;> rfl

private def tauCubed (l : Letter) : List Letter := (((tau l).flatMap tau).flatMap tau)

private theorem tauCubed_theta (w : List Letter) :
    w.flatMap tauCubed ++ [.a, .b, .a] = [.a, .b, .a] ++ w.flatMap theta := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    simp only [List.flatMap_cons, List.append_assoc, ih]
    rw [← List.append_assoc, ← List.append_assoc [Letter.a, Letter.b, Letter.a]]
    cases l <;> rfl

private theorem tauWord_add_three (n : ℕ) :
    tauWord (n + 3) = (tauWord n).flatMap tauCubed := by
  simp only [tauWord, List.flatMap_assoc]
  congr 1
  funext l
  cases l <;> rfl

private theorem thetaWord_tauWord (n : ℕ) :
    thetaWord n ++ [.c] = .c :: tauWord (3 * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : 3 * (n + 1) = 3 * n + 3 := by omega
    rw [e, tauWord_add_three]
    apply List.append_cancel_right (bs := [.a, .b, .a])
    rw [thetaWord]
    calc
      _ = (thetaWord n ++ [Letter.c]).flatMap theta := by
        rw [List.flatMap_append, List.append_assoc]
        rfl
      _ = theta .c ++ (tauWord (3 * n)).flatMap theta := by rw [ih]; rfl
      _ = _ := by rw [List.cons_append, tauCubed_theta]; rfl

private theorem tau_rho (w : List Letter) :
    w.flatMap tau ++ [.a] = [.a] ++ w.flatMap rho := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    simp only [List.flatMap_cons, List.append_assoc, ih]
    rw [← List.append_assoc, ← List.append_assoc [Letter.a]]
    cases l <;> rfl

private theorem rho_thetaWord (n : ℕ) :
    (thetaWord n).flatMap rho = tauWord (3 * n + 1) := by
  apply List.append_cancel_right (bs := [.a])
  rw [show ([.a] : List Letter) = [.c].flatMap rho by rfl, ← List.flatMap_append,
    thetaWord_tauWord]
  change [.a] ++ (tauWord (3 * n)).flatMap rho = tauWord (3 * n + 1) ++ [.a]
  rw [← tau_rho, tauWord]

private theorem complement_dx_blocks (w : List Letter) :
    (w.map dy).flatMap (fun d => List.replicate (d - 2) 1 ++ [2]) = (w.flatMap rho).map dx := by
  rw [List.flatMap_map, List.map_flatMap]
  congr 1
  funext l
  cases l <;> rfl

private theorem complement_dm_blocks (w : List Letter) :
    (w.map dp).flatMap (fun d => List.replicate (d - 2) 1 ++ [2]) =
      ((w.flatMap rho).flatMap tau).map dm := by
  rw [List.flatMap_map, List.flatMap_assoc, List.map_flatMap]
  congr 1
  funext l
  cases l <;> rfl

private theorem queenIndices_certificate (p : ℕ → Prop)
    (cert : ∀ i, p i ↔ ∀ k, k < i → p k → ¬ attacks (spiralPoint k) (spiralPoint i)) :
    ∀ n k, k ∈ queenIndices n ↔ k < n ∧ p k := by
  intro n
  induction n with
  | zero => simp [queenIndices]
  | succ n ih =>
    intro k
    have hb : (queenIndices n).any (fun j => attacks (spiralPoint j) (spiralPoint n)) = false ↔ p n := by
      rw [List.any_eq_false, cert n]
      simp only [ih, and_imp]
    by_cases h : p n
    · have hfalse := hb.mpr h
      simp only [queenIndices, hfalse, Bool.false_eq_true, if_false, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨hl, hp⟩)
        · exact ⟨by omega, h⟩
        · exact ⟨by omega, hp⟩
      · intro hk
        by_cases he : k = n
        · exact Or.inl he
        · exact Or.inr ⟨by omega, hk.2⟩
    · have htrue : (queenIndices n).any (fun j => attacks (spiralPoint j) (spiralPoint n)) = true := by
        cases hh : (queenIndices n).any (fun j => attacks (spiralPoint j) (spiralPoint n))
        · exact (h (hb.mp hh)).elim
        · rfl
      simp only [queenIndices, htrue, if_true, ih]
      constructor
      · exact fun ⟨hl, hp⟩ => ⟨by omega, hp⟩
      · intro hk
        have he : k ≠ n := by intro e; exact h (e ▸ hk.2)
        exact ⟨by omega, hk.2⟩

private theorem mex_of_least_missing (used : List ℕ) (m : ℕ)
    (hm : m ∉ used) (hsmall : ∀ k < m, k ∈ used) : mex used = m := by
  have hsub : Finset.range m ⊆ used.toFinset := by
    intro k hk
    exact List.mem_toFinset.mpr (hsmall k (Finset.mem_range.mp hk))
  have hbound : m ≤ used.length := by
    calc
      m = (Finset.range m).card := (Finset.card_range m).symm
      _ ≤ used.toFinset.card := Finset.card_le_card hsub
      _ ≤ used.length := List.toFinset_card_le used
  have hprefix : (List.range m).find? (fun k => decide (k ∉ used)) = none := by
    rw [List.find?_eq_none]
    intro k hk
    simp [hsmall k (List.mem_range.mp hk)]
  unfold mex
  rw [show used.length + 1 = (m + 1) + (used.length - m) by omega,
    List.range_add, List.range_succ, List.find?_append, List.find?_append, hprefix]
  simp [hm]

private theorem tauWord_prefix (n : ℕ) : tauWord (n + 1) <+: tauWord (n + 2) := by
  induction n with
  | zero => exact ⟨[Letter.b], rfl⟩
  | succ n ih =>
    obtain ⟨tail, ht⟩ := ih
    refine ⟨tail.flatMap tau, ?_⟩
    change (tauWord (n + 1)).flatMap tau ++ tail.flatMap tau =
      (tauWord (n + 2)).flatMap tau
    rw [← List.flatMap_append, ht]


/-- Each gap contributes the position just before it. -/
private def before : ℕ → List ℕ → List ℕ
  | _, [] => []
  | start, d :: ds => start :: before (start + d) ds

private theorem before_append (start : Nat) (xs ys : List ℕ) :
    before start (xs ++ ys) = before start xs ++ before (start + xs.sum) ys := by
  induction xs generalizing start with
  | nil => simp [before]
  | cons d ds ih => simp [before, ih, Nat.add_assoc]

private theorem before_lower {start k : Nat} {ds : List ℕ}
    (h : k ∈ before start ds) : start ≤ k := by
  induction ds generalizing start with
  | nil => simp [before] at h
  | cons d ds ih =>
    simp only [before, List.mem_cons] at h
    rcases h with rfl | h
    · exact Nat.le_refl _
    · have h' := ih h
      omega

private theorem before_ones_twice (n start k : Nat) :
    k ∈ before start (List.replicate n 1 ++ [2]) ↔ start ≤ k ∧ k ≤ start + n := by
  induction n generalizing start with
  | zero => simp [before]; omega
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, before, List.mem_cons, ih]
    omega

private def complementGaps (ds : List ℕ) : List ℕ :=
  ds.flatMap (fun d => List.replicate (d - 2) 1 ++ [2])

private theorem mem_before_complement (ds : List ℕ) (start k : Nat)
    (h : ∀ d ∈ ds, 2 ≤ d) :
    k ∈ before (start + 1) (complementGaps ds) ↔
      start < k ∧ k < start + ds.sum ∧ k ∉ before start ds := by
  induction ds generalizing start with
  | nil => simp [before, complementGaps]; omega
  | cons d ds ih =>
    have hd := h d (by simp)
    have hds : ∀ d ∈ ds, 2 ≤ d := fun d hm => h d (List.mem_cons_of_mem _ hm)
    have hsum : (List.replicate (d - 2) 1 ++ [2]).sum = d := by
      simp [List.sum_append, List.sum_replicate_nat]
      omega
    rw [show complementGaps (d :: ds) =
          (List.replicate (d - 2) 1 ++ [2]) ++ complementGaps ds by rfl,
      before_append, List.mem_append, before_ones_twice, hsum,
      show start + 1 + d = start + d + 1 by omega, ih (start + d) hds]
    simp only [List.sum_cons, before, List.mem_cons]
    clear hsum
    by_cases hmem : k ∈ before (start + d) ds
    · have hle := before_lower hmem
      simp only [hmem, not_true, and_false, or_true, or_false, iff_false]
      omega
    · by_cases he : k = start + d
      · cases ds with
        | nil => simp [List.sum] at *; omega
        | cons d' ds =>
          have hm : k ∈ before (start + d) (d' :: ds) := by simp [before, he]
          exact (hmem hm).elim
      · simp only [hmem, not_false_eq_true, and_true, or_false]
        by_cases hk : k < start + d
        · have hb : start + 1 + (d - 2) = start + d - 1 := by omega
          rw [hb]
          omega
        · have hg : start + d < k := by omega
          have hb : start + 1 + (d - 2) < k := by omega
          omega

private def ps (ds : List ℕ) (i : Nat) : Nat := (ds.take i).sum

private theorem ps_cons_succ (d : Nat) (ds : List ℕ) (i : Nat) :
    ps (d :: ds) (i + 1) = d + ps ds i := by rfl

private theorem ps_prefix {ds es : List ℕ} (h : ds <+: es) {i : Nat} (hi : i ≤ ds.length) :
    ps ds i = ps es i := by
  obtain ⟨tail, rfl⟩ := h
  simp [ps, List.take_append_of_le_length hi]

private theorem ps_step (ds : List ℕ) (i : Nat) (hi : i < ds.length) :
    ps ds (i + 1) = ps ds i + ds[i] := by
  unfold ps
  rw [List.take_succ_eq_append_getElem hi, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]

private theorem ps_increasing (ds : List ℕ) (h : ∀ d ∈ ds, 0 < d)
    {i j : Nat} (hij : i < j) (hj : j ≤ ds.length) : ps ds i < ps ds j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [ps_step ds j (by omega)]
    have hp : 0 < ds[j] := h _ (List.getElem_mem (by omega))
    by_cases e : i = j
    · subst i; omega
    · have hlt : i < j := by omega
      have hh := ih hlt (by omega)
      omega

private theorem mem_before_iff {k : Nat} (ds : List ℕ) (start : Nat) :
    k ∈ before start ds ↔ ∃ i < ds.length, k = start + ps ds i := by
  induction ds generalizing start with
  | nil => simp [before]
  | cons d ds ih =>
    rw [before, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨0, by simp, by simp [ps]⟩
      · exact ⟨i + 1, by simpa using hi, by simp [ps_cons_succ, Nat.add_assoc]⟩
    · rintro ⟨i, hi, hk⟩
      cases i with
      | zero => exact Or.inl (by simpa [ps] using hk)
      | succ i =>
        exact Or.inr ⟨i, by simpa using hi, by simpa [ps_cons_succ, Nat.add_assoc] using hk⟩

private theorem ps_sum (ds : List ℕ) : ps ds ds.length = ds.sum := by simp [ps]

private theorem ps_codes {α : Type} (w : List α) (f g : α → Nat) (i : Nat) :
    ps (w.map (fun x => f x + g x)) i = ps (w.map f) i + ps (w.map g) i := by
  induction i generalizing w with
  | zero => simp [ps]
  | succ i ih =>
    cases w with
    | nil => simp [ps]
    | cons a w =>
      simp only [List.map_cons, ps_cons_succ, ih]
      omega

private theorem complement_prefix_mex_data (xs ys : List ℕ) (idx : Nat)
    (hi : 0 < idx) (hix : idx < xs.length) (hiy : idx < ys.length)
    (hx : ∀ d ∈ xs, 0 < d) (hy : ∀ d ∈ ys, 2 ≤ d)
    (hxy : ps xs idx ≤ ps ys idx)
    (hpre : xs <+: 1 :: complementGaps ys) :
    (∀ i < idx, ps xs idx ≠ ps xs i ∧ ps xs idx ≠ ps ys i) ∧
    (∀ k < ps xs idx, ∃ i < idx, k = ps xs i ∨ k = ps ys i) := by
  obtain ⟨tail, htail⟩ := hpre
  have hyp : ∀ d ∈ ys, 0 < d := fun d hm => Nat.lt_of_lt_of_le (by decide) (hy d hm)
  have hc : ∀ d ∈ (1 :: complementGaps ys), 0 < d := by
    intro d hd
    simp only [List.mem_cons, complementGaps, List.mem_flatMap, List.mem_append,
      List.mem_replicate, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | ⟨_, _, h | rfl⟩
    · decide
    · omega
    · decide
  have hp (i : Nat) (hli : i ≤ xs.length) : ps xs i = ps (1 :: complementGaps ys) i :=
    ps_prefix ⟨tail, htail⟩ hli
  have hclen : xs.length ≤ (1 :: complementGaps ys).length := by
    rw [← htail, List.length_append]
    omega
  have hsy := ps_increasing ys hyp hiy (Nat.le_refl _)
  rw [ps_sum] at hsy
  have hfree :
      ps xs idx ∈ before 1 (complementGaps ys) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
    apply (mem_before_iff _ _).mpr
    exact ⟨j, by simp only [List.length_cons] at hclen; omega,
      (hp (j + 1) (Nat.le_of_lt hix)).trans (ps_cons_succ _ _ _)⟩
  have hmissing := ((mem_before_complement ys 0 (ps xs idx) hy).mp hfree).2.2
  constructor
  · intro j hj
    refine ⟨Nat.ne_of_gt (ps_increasing xs hx hj (Nat.le_of_lt hix)), ?_⟩
    intro e
    apply hmissing
    exact (mem_before_iff ys 0).mpr ⟨j, by omega, by simpa using e⟩
  · intro k hk
    by_cases hz : k = 0
    · exact ⟨0, hi, Or.inl (by simp [hz, ps])⟩
    by_cases hky : k ∈ before 0 ys
    · obtain ⟨j, hj, hjk⟩ := (mem_before_iff ys 0).mp hky
      simp only [Nat.zero_add] at hjk
      refine ⟨j, ?_, Or.inr hjk⟩
      apply Decidable.byContradiction
      intro hn
      have hle : ps ys idx ≤ ps ys j := by
        by_cases e : idx = j
        · simp [e]
        · exact Nat.le_of_lt (ps_increasing ys hyp (by omega) (by omega))
      omega
    · have hkfree := (mem_before_complement ys 0 k hy).mpr ⟨by omega, by omega, hky⟩
      obtain ⟨j, hj, hjk⟩ := (mem_before_iff _ _).mp hkfree
      have hcj : j + 1 ≤ (1 :: complementGaps ys).length := by simp; omega
      have hj' : k = ps (1 :: complementGaps ys) (j + 1) :=
        hjk.trans (ps_cons_succ _ _ _).symm
      have hjidx : j + 1 < idx := by
        apply Decidable.byContradiction
        intro hn
        have hle : ps (1 :: complementGaps ys) idx ≤ ps (1 :: complementGaps ys) (j + 1) := by
          by_cases e : idx = j + 1
          · simp [e]
          · exact Nat.le_of_lt (ps_increasing _ hc (by omega) hcj)
        rw [← hp idx (by omega), ← hj'] at hle
        omega
      exact ⟨j + 1, hjidx, hj'.trans (hp (j + 1) (by omega)).symm |> Or.inl⟩
private theorem thetaWord_nonempty_tail (n : ℕ) :
    ∃ tail : List Letter, tail ≠ [] ∧ thetaWord n ++ tail = thetaWord (n + 1) := by
  induction n with
  | zero => exact ⟨[.a, .b, .a], by decide, rfl⟩
  | succ n ih =>
    obtain ⟨tail, hne, ht⟩ := ih
    refine ⟨tail.flatMap theta, ?_, ?_⟩
    · cases tail with
      | nil => exact (hne rfl).elim
      | cons l t => cases l <;> simp [theta]
    · change (thetaWord n).flatMap theta ++ tail.flatMap theta =
        (thetaWord (n + 1)).flatMap theta
      rw [← List.flatMap_append, ht]

private theorem thetaWord_complement_prefix (n : ℕ) :
    (thetaWord n).map dx <+: 1 :: complementGaps ((thetaWord n).map dy) ∧
    (thetaWord n).map dm <+: 1 :: complementGaps ((thetaWord n).map dp) := by
  cases n with
  | zero =>
    exact ⟨⟨[2], rfl⟩, ⟨[1, 2], rfl⟩⟩
  | succ n =>
    have h₁ : tauWord (3 * (n + 1)) <+: tauWord (3 * (n + 1) + 1) := by
      simpa only [show 3 * (n + 1) = (3 * n + 2) + 1 by omega] using tauWord_prefix (3 * n + 2)
    have h₂ : tauWord (3 * (n + 1) + 1) <+: tauWord (3 * (n + 1) + 2) :=
      tauWord_prefix (3 * (n + 1))
    have step (f : Letter → ℕ) (hf : f .c = 1) :
        (thetaWord (n + 1)).map f <+: 1 :: (tauWord (3 * (n + 1))).map f := by
      refine ⟨[1], ?_⟩
      simpa only [List.map_append, List.map_cons, List.map_nil, hf]
        using congrArg (List.map f) (thetaWord_tauWord (n + 1))
    constructor
    · unfold complementGaps
      rw [complement_dx_blocks, rho_thetaWord]
      obtain ⟨t, h⟩ := h₁
      exact (step dx rfl).trans ⟨t.map dx, by rw [List.cons_append, ← List.map_append, h]⟩
    · unfold complementGaps
      rw [complement_dm_blocks, rho_thetaWord, ← tauWord]
      obtain ⟨t, h⟩ := h₁.trans h₂
      exact (step dm rfl).trans ⟨t.map dm, by rw [List.cons_append, ← List.map_append, h]⟩

private theorem row_succ (n : ℕ) :
    row (n + 1) =
      let x := mex ((rows n).flatMap (fun r => [r.x, r.y]))
      let d := mex ((rows n).flatMap (fun r => [r.diff, r.sum]))
      ⟨x, x + d, d, x + (x + d)⟩ := rfl

private theorem rows_succ (n : ℕ) : rows (n + 1) = row (n + 1) :: rows n := rfl

private theorem mem_rows (r : Row) (n : ℕ) :
    r ∈ rows n ↔ ∃ j ≤ n, r = row j := by
  induction n with
  | zero => simp [rows, row]
  | succ n ih =>
    rw [rows_succ, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨n + 1, by omega, rfl⟩
      · exact ⟨j, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      by_cases e : j = n + 1
      · exact Or.inl (congrArg row e)
      · exact Or.inr ⟨j, by omega, rfl⟩

private theorem mex_projection (n : ℕ) (f g : Row → ℕ) (xs ys : List ℕ)
    (hrows : ∀ i ≤ n, f (row i) = ps xs i ∧ g (row i) = ps ys i)
    (hix : n + 1 < xs.length) (hiy : n + 1 < ys.length)
    (hx : ∀ d ∈ xs, 0 < d) (hy : ∀ d ∈ ys, 2 ≤ d)
    (hxy : ps xs (n + 1) ≤ ps ys (n + 1))
    (hpre : xs <+: 1 :: complementGaps ys) :
    mex ((rows n).flatMap (fun r => [f r, g r])) = ps xs (n + 1) := by
  have hm (k : ℕ) : k ∈ (rows n).flatMap (fun r => [f r, g r]) ↔
      ∃ j ≤ n, k = ps xs j ∨ k = ps ys j := by
    simp only [List.mem_flatMap, mem_rows, List.mem_cons, List.mem_nil_iff, or_false]
    constructor
    · rintro ⟨r, ⟨j, hj, rfl⟩, he⟩
      exact ⟨j, hj, by simpa only [(hrows j hj).1, (hrows j hj).2] using he⟩
    · rintro ⟨j, hj, he⟩
      exact ⟨row j, ⟨j, hj, rfl⟩, by simpa only [(hrows j hj).1, (hrows j hj).2] using he⟩
  obtain ⟨hfresh, hsmall⟩ := complement_prefix_mex_data xs ys (n + 1) (by omega)
    hix hiy hx hy hxy hpre
  apply mex_of_least_missing
  · rw [hm]
    rintro ⟨j, hj, he⟩
    exact he.elim (hfresh j (by omega)).1 (hfresh j (by omega)).2
  · intro k hk
    obtain ⟨j, hj, he⟩ := hsmall k hk
    exact (hm k).mpr ⟨j, by omega, he⟩

private theorem row_from_word (depth i : ℕ) (hi : i < (thetaWord depth).length) :
    row i =
      ⟨ps ((thetaWord depth).map dx) i, ps ((thetaWord depth).map dy) i,
        ps ((thetaWord depth).map dm) i, ps ((thetaWord depth).map dp) i⟩ := by
  let w := thetaWord depth
  change i < w.length at hi
  change row i = ⟨ps (w.map dx) i, ps (w.map dy) i, ps (w.map dm) i, ps (w.map dp) i⟩
  have hdx : ∀ d ∈ w.map dx, 0 < d := by
    simp only [List.mem_map]
    rintro _ ⟨l, _, rfl⟩
    cases l <;> decide
  have hdm : ∀ d ∈ w.map dm, 0 < d := by
    simp only [List.mem_map]
    rintro _ ⟨l, _, rfl⟩
    cases l <;> decide
  have hdy : ∀ d ∈ w.map dy, 2 ≤ d := by
    simp only [List.mem_map]
    rintro _ ⟨l, _, rfl⟩
    cases l <;> decide
  have hdp : ∀ d ∈ w.map dp, 2 ≤ d := by
    simp only [List.mem_map]
    rintro _ ⟨l, _, rfl⟩
    cases l <;> decide
  obtain ⟨hdxpre, hdmpre⟩ := thetaWord_complement_prefix depth
  change (w.map dx) <+: 1 :: complementGaps (w.map dy) at hdxpre
  change (w.map dm) <+: 1 :: complementGaps (w.map dp) at hdmpre
  induction i using Nat.strongRecOn with
  | ind i ih =>
    cases i with
    | zero => rfl
    | succ n =>
      have hy : ps (w.map dy) (n + 1) = ps (w.map dx) (n + 1) + ps (w.map dm) (n + 1) :=
        ps_codes w dx dm _
      have hp : ps (w.map dp) (n + 1) = ps (w.map dx) (n + 1) + ps (w.map dy) (n + 1) :=
        ps_codes w dx dy _
      have hx := mex_projection n Row.x Row.y (w.map dx) (w.map dy)
        (fun j hj => by rw [ih j (by omega) (by omega)]; exact ⟨rfl, rfl⟩)
        (by simpa using hi) (by simpa using hi) hdx hdy (by omega) hdxpre
      have hd := mex_projection n Row.diff Row.sum (w.map dm) (w.map dp)
        (fun j hj => by rw [ih j (by omega) (by omega)]; exact ⟨rfl, rfl⟩)
        (by simpa using hi) (by simpa using hi) hdm hdp (by omega) hdmpre
      rw [row_succ]
      change Row.mk (mex _) (mex _ + mex _) (mex _) (mex _ + (mex _ + mex _)) = _
      rw [hx, hd, ← hy, ← hp]

private theorem row_differences (depth : ℕ) :
    let ds := differences depth
    (List.range ds.length).map (fun n => (row (n + 1)).y - (row n).y) = ds := by
  change (List.range (differences depth).length).map _ = _
  rw [differences_theta]
  let w := thetaWord (depth + 1)
  let v := thetaWord (depth + 2)
  change (List.range (w.map dy).length).map _ = w.map dy
  obtain ⟨tail, hne, ht⟩ := thetaWord_nonempty_tail (depth + 1)
  change w ++ tail = v at ht
  have hlen : w.length < v.length := by
    rw [← ht, List.length_append]
    cases tail <;> simp_all
  apply List.ext_getElem
  · simp
  intro i hl hr
  simp only [List.getElem_map, List.getElem_range]
  have hw : w.map dy <+: v.map dy := ⟨tail.map dy, by rw [← List.map_append, ht]⟩
  have hin : i < (w.map dy).length := by simpa using hr
  have hiw : i < w.length := by simpa using hr
  rw [row_from_word (depth + 2) (i + 1) (by simpa using (show i + 1 < v.length by simp at hr; omega)),
    row_from_word (depth + 2) i (by simpa using (show i < v.length by simp at hr; omega))]
  change ps (v.map dy) (i + 1) - ps (v.map dy) i = dy w[i]
  rw [← ps_prefix hw (by omega : i + 1 ≤ (w.map dy).length),
    ← ps_prefix hw (by omega : i ≤ (w.map dy).length), ps_step _ i hin]
  rw [List.getElem_map, Nat.add_sub_cancel_left]

private def base (r : ℕ) : ℕ := (2 * r - 1)^2

private def cellLabel (r : ℕ) (s : Fin 4) (a : ℕ) : ℕ := base r + a + 2 * r * s.val

private def turned (t r : ℤ) (s : Fin 4) : ℤ × ℤ :=
  if s.val = 0 then (t, r)
  else if s.val = 1 then (-r, t)
  else if s.val = 2 then (-t, -r)
  else (r, -t)

private theorem base_step {r : ℕ} (hr : 0 < r) : base (r + 1) = base r + 8 * r := by
  unfold base
  have h : 2 * (r + 1) - 1 = (2 * r - 1) + 2 := by omega
  rw [h]
  set k := 2 * r - 1
  have hk : k + 1 = 2 * r := by omega
  calc
    (k + 2)^2 = k^2 + 4 * k + 4 := by
      simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_comm k 2]
      omega
    _ = _ := by omega

private theorem base_mono : Monotone base := by
  intro r t h
  exact Nat.pow_le_pow_left (by omega) _

private theorem cellLabel_bounds {r a : ℕ} (s : Fin 4) (hr : 0 < r) (ha : a < 2 * r) :
    base r ≤ cellLabel r s a ∧ cellLabel r s a < base (r + 1) := by
  have hm := Nat.mul_le_mul_left (2 * r) (show s.val ≤ 3 by have := s.isLt; omega)
  rw [base_step hr]
  unfold cellLabel
  constructor <;> omega

private theorem cellLabel_lt {r t a b : ℕ} {s u : Fin 4}
    (hr : 0 < r) (ha : a < 2 * r) (hrt : r < t) :
    cellLabel r s a < cellLabel t u b :=
  lt_of_lt_of_le (cellLabel_bounds s hr ha).2
    (le_trans (base_mono (show r + 1 ≤ t by omega)) (by unfold cellLabel; omega))

private theorem radius_eq {i r : ℕ} (hr : 0 < r)
    (hlo : base r ≤ i) (hhi : i < base (r + 1)) : (Nat.sqrt i + 1) / 2 = r := by
  have hlo' := Nat.le_sqrt'.mpr hlo
  have hhi' := Nat.sqrt_lt'.mpr hhi
  omega

private theorem cellLabel_spiral {r a : ℕ} (s : Fin 4)
    (hr : 0 < r) (ha : a < 2 * r) :
    spiralPoint (cellLabel r s a) = turned ((r : ℤ) - 1 - (a : ℤ)) (r : ℤ) s := by
  have hbounds := cellLabel_bounds s hr ha
  have hpos : cellLabel r s a ≠ 0 := by
    have := base_mono (show 1 ≤ r by omega)
    have hbase : base 1 = 1 := rfl
    omega
  unfold spiralPoint
  rw [if_neg hpos, radius_eq hr hbounds.1 hbounds.2]
  have hoff : cellLabel r s a - (2 * r - 1)^2 = a + 2 * r * s.val := by
    change cellLabel r s a - base r = _
    unfold cellLabel
    omega
  change (if (cellLabel r s a - (2 * r - 1)^2) / (2 * r) = 0 then _
    else if (cellLabel r s a - (2 * r - 1)^2) / (2 * r) = 1 then _
    else if (cellLabel r s a - (2 * r - 1)^2) / (2 * r) = 2 then _ else _) = _
  rw [hoff, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ha, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  rfl

private theorem cellLabel_repr {i : ℕ} (hi : 0 < i) :
    ∃ (r : ℕ) (s : Fin 4) (a : ℕ), 0 < r ∧ a < 2 * r ∧ i = cellLabel r s a := by
  let r := (i.sqrt + 1) / 2
  have hsr : 1 ≤ i.sqrt := Nat.le_sqrt'.mpr (by simpa using Nat.succ_le_of_lt hi)
  have hr : 0 < r := by dsimp [r]; omega
  have hlo : base r ≤ i := Nat.le_sqrt'.mp (by dsimp [r]; omega)
  have hhi : i < base (r + 1) := Nat.sqrt_lt'.mp (by dsimp [r]; omega)
  let a := (i - base r) % (2 * r)
  let q := (i - base r) / (2 * r)
  have ha : a < 2 * r := Nat.mod_lt _ (by omega)
  have hd : a + 2 * r * q = i - base r := Nat.mod_add_div _ _
  have hq : q < 4 := by
    rw [base_step hr] at hhi
    by_contra hn
    have hmul := Nat.mul_le_mul_left (2 * r) (show 4 ≤ q by omega)
    omega
  exact ⟨r, ⟨q, hq⟩, a, hr, ha, by unfold cellLabel; dsimp; omega⟩

private theorem thetaWord_long (n : ℕ) : n < (thetaWord n).length := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨tail, hne, ht⟩ := thetaWord_nonempty_tail n
    rw [← ht, List.length_append]
    cases tail <;> simp_all
    omega

private theorem row_deltas_pos (i : ℕ) :
    (row i).x < (row (i + 1)).x ∧ (row i).y < (row (i + 1)).y ∧
    (row i).diff < (row (i + 1)).diff ∧ (row i).sum < (row (i + 1)).sum := by
  let depth := i + 1
  let w := thetaWord depth
  have hl : i + 1 < w.length := thetaWord_long depth
  have hlt : i < (thetaWord depth).length := by exact Nat.lt_trans (Nat.lt_succ_self i) hl
  rw [row_from_word depth i hlt, row_from_word depth (i + 1) hl]
  change ps (w.map dx) i < ps (w.map dx) (i+1) ∧ ps (w.map dy) i < ps (w.map dy) (i+1) ∧
    ps (w.map dm) i < ps (w.map dm) (i+1) ∧ ps (w.map dp) i < ps (w.map dp) (i+1)
  have hr (f : Letter → ℕ) (hf : ∀ l, 0 < f l) :
      ps (w.map f) i < ps (w.map f) (i + 1) := by
    apply ps_increasing
    · simp only [List.mem_map]
      rintro _ ⟨l, _, rfl⟩
      exact hf l
    · omega
    · simpa using Nat.le_of_lt hl
  exact ⟨hr dx (by intro l; cases l <;> decide), hr dy (by intro l; cases l <;> decide),
    hr dm (by intro l; cases l <;> decide), hr dp (by intro l; cases l <;> decide)⟩

private theorem row_fields (n : ℕ) :
    0 < (row (n + 1)).x ∧ 0 < (row (n + 1)).diff ∧
    (row (n + 1)).y = (row (n + 1)).x + (row (n + 1)).diff ∧
    (row (n + 1)).sum = (row (n + 1)).x + (row (n + 1)).y := by
  have h₁ := strictMono_nat_of_lt_succ (fun i => (row_deltas_pos i).1) (show 0 < n + 1 by omega)
  have h₂ := strictMono_nat_of_lt_succ (fun i => (row_deltas_pos i).2.2.1) (show 0 < n + 1 by omega)
  exact ⟨h₁, h₂, rfl, rfl⟩

private theorem row_queen_spiral (n : ℕ) (s : Fin 4) :
    spiralPoint (queenLabel (row (n + 1)) s) =
      turned (row (n + 1)).x (row (n + 1)).y s := by
  obtain ⟨hx, hd, he, _⟩ := row_fields n
  let x := (row (n + 1)).x
  let y := (row (n + 1)).y
  have hxy : x < y := by change (row (n + 1)).x < (row (n + 1)).y; omega
  change spiralPoint (cellLabel y s (y - 1 - x)) = _
  rw [cellLabel_spiral s (by omega) (by omega)]
  have heq : (y : ℤ) - 1 - ((y - 1 - x : ℕ) : ℤ) = (x : ℤ) := by omega
  rw [heq]

set_option maxHeartbeats 1200000 in
private theorem attacks_turned (x y t r : ℤ) :
    (∃ s : Fin 4, attacks (turned x y s) (t, r)) ↔
    (t = x ∨ t = -x ∨ t = y ∨ t = -y) ∨
    (r = x ∨ r = -x ∨ r = y ∨ r = -y) ∨
    (t + r = x + y ∨ t + r = -(x + y) ∨ t + r = y - x ∨ t + r = -(y - x)) ∨
    (r - t = x + y ∨ r - t = -(x + y) ∨ r - t = y - x ∨ r - t = -(y - x)) := by
  constructor
  · rintro ⟨s, hs⟩
    fin_cases s <;> norm_num [turned, attacks] at hs <;> omega
  · intro h
    have h₀ : attacks (turned x y 0) (t, r) ∨ attacks (turned x y 1) (t, r) ∨
      attacks (turned x y 2) (t, r) ∨ attacks (turned x y 3) (t, r) := by
      norm_num [turned, attacks]
      omega
    rcases h₀ with h | h | h | h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩

private theorem attacks_same_turn (x y : ℤ) (s u : Fin 4) (h : s ≠ u)
    (hx : 0 < x) (hxy : x < y) :
    ¬attacks (turned x y s) (turned x y u) := by
  fin_cases s <;> fin_cases u <;> norm_num [turned, attacks] at * <;> omega

set_option maxHeartbeats 1200000 in
private theorem attacks_rotate (x y t r : ℤ) (u : Fin 4) :
    (∃ s : Fin 4, attacks (turned x y s) (turned t r u)) ↔
    (∃ s : Fin 4, attacks (turned x y s) (t, r)) := by
  fin_cases u
  · rfl
  · change (∃ s : Fin 4, attacks (turned x y s) (-r, t)) ↔ _
    rw [attacks_turned, attacks_turned]
    omega
  · change (∃ s : Fin 4, attacks (turned x y s) (-t, -r)) ↔ _
    rw [attacks_turned, attacks_turned]
    omega
  · change (∃ s : Fin 4, attacks (turned x y s) (r, -t)) ↔ _
    rw [attacks_turned, attacks_turned]
    omega
private theorem mex_spec (used : List ℕ) :
    mex used ∉ used ∧ ∀ k < mex used, k ∈ used := by
  classical
  have hex : ∃ k, k ∉ used := by
    by_contra! h
    have hsub : Finset.range (used.length + 1) ⊆ used.toFinset := by
      intro k _
      exact List.mem_toFinset.mpr (h k)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    have := List.toFinset_card_le used
    omega
  have hfresh := Nat.find_spec hex
  have hsmall : ∀ k < Nat.find hex, k ∈ used := fun k hk =>
    Classical.byContradiction (fun h => Nat.find_min hex hk h)
  rw [mex_of_least_missing used _ hfresh hsmall]
  exact ⟨hfresh, hsmall⟩

private def axes (n : ℕ) : List ℕ := (rows n).flatMap (fun r => [r.x, r.y])
private def diagonals (n : ℕ) : List ℕ := (rows n).flatMap (fun r => [r.diff, r.sum])

private theorem mem_axes (n k : ℕ) :
    k ∈ axes n ↔ ∃ j ≤ n, k = (row j).x ∨ k = (row j).y := by
  simp only [axes, List.mem_flatMap, mem_rows, List.mem_cons, List.mem_nil_iff, or_false]
  exact ⟨by rintro ⟨_, ⟨j, hj, rfl⟩, h⟩; exact ⟨j, hj, h⟩,
    by rintro ⟨j, hj, h⟩; exact ⟨_, ⟨j, hj, rfl⟩, h⟩⟩

private theorem mem_diagonals (n k : ℕ) :
    k ∈ diagonals n ↔ ∃ j ≤ n, k = (row j).diff ∨ k = (row j).sum := by
  simp only [diagonals, List.mem_flatMap, mem_rows, List.mem_cons, List.mem_nil_iff, or_false]
  exact ⟨by rintro ⟨_, ⟨j, hj, rfl⟩, h⟩; exact ⟨j, hj, h⟩,
    by rintro ⟨j, hj, h⟩; exact ⟨_, ⟨j, hj, rfl⟩, h⟩⟩

private theorem row_y_sub_x (j : ℕ) :
    ((row j).y : ℤ) - (row j).x = (row j).diff := by
  cases j with
  | zero => rfl
  | succ n => have h := (row_fields n).2.2.1; omega

private theorem row_x_add_y (j : ℕ) :
    ((row j).x : ℤ) + (row j).y = (row j).sum := by
  cases j with
  | zero => rfl
  | succ n => have h := (row_fields n).2.2.2; omega

private theorem row_axes_spec (n : ℕ) :
    (row (n + 1)).x ∉ axes n ∧ ∀ k < (row (n + 1)).x, k ∈ axes n := mex_spec (axes n)

private theorem row_diagonals_spec (n : ℕ) :
    (row (n + 1)).diff ∉ diagonals n ∧ ∀ k < (row (n + 1)).diff, k ∈ diagonals n :=
  mex_spec (diagonals n)

private theorem row_attack_abs (j : ℕ) (t r : ℤ) :
    (∃ s : Fin 4, attacks (turned (row j).x (row j).y s) (t, r)) ↔
      (t.natAbs = (row j).x ∨ t.natAbs = (row j).y) ∨
      (r.natAbs = (row j).x ∨ r.natAbs = (row j).y) ∨
      ((t + r).natAbs = (row j).diff ∨ (t + r).natAbs = (row j).sum) ∨
      ((r - t).natAbs = (row j).diff ∨ (r - t).natAbs = (row j).sum) := by
  rw [attacks_turned, row_y_sub_x, row_x_add_y]
  simp only [Int.natAbs_eq_iff]
  tauto

private theorem before_rows_bounds (n r : ℕ) (t : ℤ)
    (ht : t.natAbs ≤ r)
    (hfree : ∀ j ≤ n, ∀ s : Fin 4, ¬attacks (turned (row j).x (row j).y s) (t, (r : ℤ))) :
    (row (n + 1)).x ≤ t.natAbs ∧ (row (n + 1)).diff ≤ r - t.natAbs := by
  constructor
  · by_contra hn
    obtain ⟨j, hj, h⟩ := (mem_axes n t.natAbs).mp ((row_axes_spec n).2 t.natAbs (by omega))
    obtain ⟨s, hs⟩ := (row_attack_abs j t r).mpr (Or.inl h)
    exact hfree j hj s hs
  · by_contra hn
    obtain ⟨j, hj, h⟩ := (mem_diagonals n (r - t.natAbs)).mp ((row_diagonals_spec n).2 (r - t.natAbs) (by omega))
    obtain ⟨s, hs⟩ := (row_attack_abs j t r).mpr (by
      rcases Int.natAbs_eq t with he | he
      · have hb : ((r : ℤ) - t).natAbs = r - t.natAbs := by
          apply Int.natAbs_eq_iff.mpr
          exact Or.inl (by omega)
        exact Or.inr (Or.inr (Or.inr (by rwa [hb])))
      · have hb : (t + (r : ℤ)).natAbs = r - t.natAbs := by
          apply Int.natAbs_eq_iff.mpr
          exact Or.inl (by omega)
        exact Or.inr (Or.inr (Or.inl (by rwa [hb]))))
    exact hfree j hj s hs

private theorem earlier_row_no_attack (j n : ℕ) (hj : j ≤ n) (s u : Fin 4) :
    ¬attacks (turned (row j).x (row j).y s)
      (turned (row (n + 1)).x (row (n + 1)).y u) := by
  have h := Nat.lt_succ_of_le hj
  have hy := strictMono_nat_of_lt_succ (fun i => (row_deltas_pos i).2.1) h
  have hp := strictMono_nat_of_lt_succ (fun i => (row_deltas_pos i).2.2.2) h
  change (row j).y < (row (n + 1)).y at hy
  change (row j).sum < (row (n + 1)).sum at hp
  have hyj : (row j).x ≤ (row j).y := by
    cases j with
    | zero => decide
    | succ k => have := (row_fields k).2.2.1; omega
  have hpj : (row j).diff ≤ (row j).sum := by
    cases j with
    | zero => decide
    | succ k => obtain ⟨_, _, h₁, h₂⟩ := row_fields k; omega
  have hx : (row (n + 1)).x ≠ (row j).x ∧ (row (n + 1)).x ≠ (row j).y := by
    constructor <;> intro he
    · exact (row_axes_spec n).1 ((mem_axes _ _).mpr ⟨j, hj, Or.inl he⟩)
    · exact (row_axes_spec n).1 ((mem_axes _ _).mpr ⟨j, hj, Or.inr he⟩)
  have hd : (row (n + 1)).diff ≠ (row j).diff ∧ (row (n + 1)).diff ≠ (row j).sum := by
    constructor <;> intro he
    · exact (row_diagonals_spec n).1 ((mem_diagonals _ _).mpr ⟨j, hj, Or.inl he⟩)
    · exact (row_diagonals_spec n).1 ((mem_diagonals _ _).mpr ⟨j, hj, Or.inr he⟩)
  intro ha
  have hb := (attacks_rotate _ _ _ _ u).mp ⟨s, ha⟩
  have hc := (row_attack_abs _ _ _).mp hb
  rw [row_x_add_y, row_y_sub_x] at hc
  change
    ((row (n + 1)).x = (row j).x ∨ (row (n + 1)).x = (row j).y) ∨
    ((row (n + 1)).y = (row j).x ∨ (row (n + 1)).y = (row j).y) ∨
    ((row (n + 1)).sum = (row j).diff ∨ (row (n + 1)).sum = (row j).sum) ∨
    ((row (n + 1)).diff = (row j).diff ∨ (row (n + 1)).diff = (row j).sum) at hc
  omega

private theorem queenLabel_eq_cell (n : ℕ) (s : Fin 4) :
    queenLabel (row (n + 1)) s =
      cellLabel (row (n + 1)).y s ((row (n + 1)).y - 1 - (row (n + 1)).x) := rfl

private theorem queenLabel_pos (n : ℕ) (s : Fin 4) : 0 < queenLabel (row (n + 1)) s := by
  obtain ⟨hx, hd, he, _⟩ := row_fields n
  have hy : 1 ≤ (row (n + 1)).y := by omega
  have hlo := base_mono hy
  rw [show base 1 = 1 by rfl] at hlo
  rw [queenLabel_eq_cell]
  unfold cellLabel
  omega

private theorem label_of_earlier_row (j n : ℕ) (h : j < n) (s u : Fin 4) :
    queenLabel (row (j + 1)) s < queenLabel (row (n + 1)) u := by
  have hlt : j + 1 < n + 1 := by omega
  have hy := strictMono_nat_of_lt_succ (fun i => (row_deltas_pos i).2.1) hlt
  obtain ⟨hx, hd, he, _⟩ := row_fields j
  rw [queenLabel_eq_cell, queenLabel_eq_cell]
  exact cellLabel_lt (by omega) (by omega) hy

private theorem row_y_unbounded (n : ℕ) : n ≤ (row n).y := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h := (row_deltas_pos n).2.1
    omega

private def listed (i : ℕ) : Prop :=
  i = 0 ∨ ∃ n : ℕ, ∃ s : Fin 4, i = queenLabel (row (n + 1)) s

private theorem spiralPoint_origin : spiralPoint 0 = (0, 0) := by simp [spiralPoint]

private theorem turned_origin (s : Fin 4) : turned 0 0 s = (0, 0) := by
  simp [turned]

private theorem same_side_attack (t z r : ℤ) (s : Fin 4) :
    attacks (turned t r s) (turned z r s) := by
  fin_cases s <;> norm_num [turned, attacks]

private theorem listed_certificate (i : ℕ) :
    listed i ↔ ∀ k, k < i → listed k → ¬attacks (spiralPoint k) (spiralPoint i) := by
  constructor
  · rintro (rfl | ⟨n, u, rfl⟩) k hk (rfl | ⟨j, s, rfl⟩)
    · omega
    · omega
    · rw [spiralPoint_origin, row_queen_spiral]
      have h := earlier_row_no_attack 0 n (Nat.zero_le n) 0 u
      rw [show (row 0).x = 0 by rfl, show (row 0).y = 0 by rfl] at h
      simp only [Int.natCast_zero, turned_origin] at h
      exact h
    · rw [row_queen_spiral, row_queen_spiral]
      if h : j < n then
        exact earlier_row_no_attack (j + 1) n (by omega) s u
      else if hj : n < j then
        exact (Nat.not_lt_of_ge (Nat.le_of_lt (label_of_earlier_row n j hj u s)) hk).elim
      else
        have hj' : j = n := by omega
        subst j
        have hs : s ≠ u := by intro e; subst s; omega
        obtain ⟨hx, hd, he, _⟩ := row_fields n
        exact attacks_same_turn _ _ _ _ hs (by omega) (by omega)
  · intro h
    by_cases hz : i = 0
    · exact Or.inl hz
    obtain ⟨r, u, a, hr, ha, hi⟩ := cellLabel_repr (Nat.pos_of_ne_zero hz)
    let t : ℤ := (r : ℤ) - 1 - (a : ℤ)
    have hpoint : spiralPoint i = turned t r u := by rw [hi]; exact cellLabel_spiral u hr ha
    let pred : ℕ → Prop := fun n => r ≤ (row (n + 1)).y
    have hex : ∃ n, pred n := ⟨r, by have := row_y_unbounded (r + 1); dsimp [pred]; omega⟩
    let n := Nat.find hex
    have hle : r ≤ (row (n + 1)).y := Nat.find_spec hex
    have hfree : ∀ j ≤ n, ∀ s : Fin 4, ¬attacks (turned (row j).x (row j).y s) (t, (r : ℤ)) := by
      intro j hj s hs
      obtain ⟨v, hv⟩ := (attacks_rotate _ _ _ _ u).mpr ⟨s, hs⟩
      rw [← hpoint] at hv
      cases j with
      | zero =>
        rw [show (row 0).x = 0 by rfl, show (row 0).y = 0 by rfl] at hv
        simp only [Int.natCast_zero, turned_origin, ← spiralPoint_origin] at hv
        exact h 0 (Nat.pos_of_ne_zero hz) (Or.inl rfl) hv
      | succ j =>
        rw [← row_queen_spiral] at hv
        have htest := Nat.find_min hex (m := j) (by change j < n; omega)
        have hsmall : (row (j + 1)).y < r := Nat.lt_of_not_ge htest
        obtain ⟨hx, hd, he, _⟩ := row_fields j
        have hlabel : queenLabel (row (j + 1)) v < i := by
          rw [hi, queenLabel_eq_cell]
          exact cellLabel_lt (by omega) (by omega) hsmall
        exact h _ hlabel (Or.inr ⟨j, v, rfl⟩) hv
    have habs : t.natAbs ≤ r := by
      rcases Int.natAbs_eq t with he | he
      · dsimp [t] at he; omega
      · dsimp [t] at he; omega
    obtain ⟨hx, hd⟩ := before_rows_bounds n r t habs hfree
    obtain ⟨hx', hd', hy, _⟩ := row_fields n
    have hre : r = (row (n + 1)).y := by omega
    have hte : t.natAbs = (row (n + 1)).x := by omega
    rcases Int.natAbs_eq t with htz | htz
    · have hax : a = (row (n + 1)).y - 1 - (row (n + 1)).x := by
        dsimp [t] at htz
        omega
      exact Or.inr ⟨n, u, by rw [hi, queenLabel_eq_cell, hre, hax]⟩
    · have hattack : attacks (spiralPoint (queenLabel (row (n + 1)) u)) (spiralPoint i) := by
        rw [row_queen_spiral, hpoint, hre]
        exact same_side_attack _ _ _ _
      have hlt : queenLabel (row (n + 1)) u < i := by
        rw [queenLabel_eq_cell, hi, hre]
        unfold cellLabel
        dsimp [t] at htz
        omega
      exact (h _ hlt (Or.inr ⟨n, u, rfl⟩) hattack).elim

private theorem spiral_correspondence (i : ℕ) :
    i ∈ queenIndices (i + 1) ↔ listed i := by
  simpa using queenIndices_certificate listed listed_certificate (i + 1) i

end OMA.S_oeis_a273059

open OMA.S_oeis_a273059 in
theorem OMA.solution : type_of% @OMA.S_oeis_a273059.main := by
  exact ⟨spiral_correspondence, row_differences⟩
