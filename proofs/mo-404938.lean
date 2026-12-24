import OMAStatements.S_mo_404938
import Mathlib
open OMA.S_mo_404938 Finset
namespace Diagram
variable {m : Partition} {r c e : ℕ}

lemma mono (m : Partition) : Antitone (rowLen m) := by
  apply antitone_nat_of_succ_le
  intro i
  unfold rowLen
  have aux (l : List ℕ) (h : IsAntitone l) : l.getD (i+1) 0 ≤ l.getD i 0 := by
    induction i generalizing l with
    | zero =>
      match l with
      | [] => exact le_rfl
      | [_] => exact Nat.zero_le _
      | a::b::t => exact h.1
    | succ i ih =>
      match l with
      | [] => exact le_rfl
      | [_] => exact le_rfl
      | a::b::t => exact ih (b::t) h.2
  exact aux _ m.antitone

lemma bound (h : 0 < rowLen m r) : r < m.rows.length := by
  by_contra! hn
  simp [rowLen, List.getD, List.getElem?_eq_none hn] at h

lemma rem (h : isRemovable m r c) :
    rowLen m r = c+1 ∧ rowLen m (r+1) ≤ c := by
  simp [isRemovable] at h
  omega

lemma dec (h : isRemovable m r c) (i : ℕ) :
    rowLen (removeBox m r c h) i = if i = r then c else rowLen m i := by
  obtain ⟨a,b⟩ := rem h
  change (decRow m.rows r).getD i 0 = _
  unfold rowLen at *
  have pos := m.pos
  generalize m.rows = l at a b pos ⊢
  clear h
  induction l generalizing i r with
  | nil => simp [List.getD] at a
  | cons x l ih =>
    cases r with
    | succ r =>
      cases i with
      | zero => rfl
      | succ i => simpa only [Nat.succ.injEq, decRow, List.getD, List.getElem?_cons_succ] using ih (r := r) (i := i) a b (fun y hy => pos y (by simp [hy]))
    | zero =>
      change x = c+1 at a
      subst x
      cases c with
      | succ c => cases i <;> simp [decRow, List.getD]
      | zero =>
        change l.getD 0 0 ≤ 0 at b
        cases l with
        | nil => cases i <;> rfl
        | cons y ys =>
          have := pos y (by simp)
          change y ≤ 0 at b
          omega

lemma dual (m : Partition) (c r : ℕ) :
    r < rowLen (conjugate m) c ↔ c < rowLen m r := by
  by_cases hc : c < rowLen m 0
  · have eq : rowLen (conjugate m) c =
        (m.rows.filter fun x => decide (c < x)).length := by
      change ((List.range (rowLen m 0)).map _).getD c 0 = _
      simp [List.getD, List.getElem?_eq_getElem (show c < (List.range (rowLen m 0)).length by simpa)]
    rw [eq]
    have hm := mono m
    unfold rowLen at *
    generalize m.rows = l at hm ⊢
    clear hc
    induction l generalizing r with
    | nil => simp [List.getD]
    | cons x l ih =>
      have ht : Antitone (fun i => l.getD i 0) :=
        fun i j h => hm (Nat.succ_le_succ h)
      by_cases hx : c < x
      · cases r <;> simp [hx, ih (hm := ht), List.getD]
      · have hb (j : ℕ) : (x::l).getD j 0 ≤ x := hm (Nat.zero_le j)
        have h0 := (ih (r := 0) ht).not.mpr (show ¬c < l.getD 0 0 from
          not_lt_of_ge (le_trans (hb 1) (le_of_not_gt hx)))
        have := hb r
        simp only [List.filter_cons, decide_eq_false hx, Bool.false_eq_true, ↓reduceIte]
        omega
  · have h := mono m (Nat.zero_le r)
    rw [show rowLen (conjugate m) c = 0 from
      List.getD_eq_default _ _ (by simpa [conjugate, conjRows] using le_of_not_gt hc)]
    omega

lemma extP {n : Partition} (h : ∀ i, rowLen m i = rowLen n i) : m = n := by
  have le (p q : Partition) (a : ∀ i, rowLen p i = rowLen q i) :
      p.rows.length ≤ q.rows.length := by
    by_contra! b
    have t := p.pos _ (List.getElem_mem b)
    have u := a q.rows.length
    simp [rowLen, List.getD, b] at u
    omega
  have eq := le_antisymm (le m n h) (le n m fun i => (h i).symm)
  have he : m.rows = n.rows := by
    apply List.ext_getElem eq
    intro i hi hj
    simpa [rowLen, List.getD, hi, hj] using h i
  cases m; cases n; congr

lemma flipR (h : isRemovable m r c) : isRemovable (conjugate m) c r := by
  obtain ⟨a,b⟩ := rem h
  have x := dual m c r
  have y := dual m c (r+1)
  have z := dual m (c+1) r
  simp [isRemovable]
  omega

lemma commute (h : isRemovable m r c) :
    conjugate (removeBox m r c h) = removeBox (conjugate m) c r (flipR h) := by
  apply extP
  intro i
  apply eq_of_forall_lt_iff
  intro j
  rw [dual, dec, dec]
  have := dual m i j
  have := (rem h).1
  have := (rem (flipR h)).1
  split_ifs <;> grind

lemma flipA (h : isAddable m r c) : isAddable (conjugate m) c r := by
  simp [isAddable] at *
  have := dual m c r
  have := dual m c (r-1)
  have := dual m (c-1) r
  omega

lemma negRes {i j : ℕ} (a : boxRes e i j = boxRes e r c) :
    boxRes e j i = boxRes e c r := by
  unfold boxRes at *
  change Int.ModEq (e : ℤ) _ _ at a
  simpa [boxRes] using (show Int.ModEq (e : ℤ) _ _ from a.neg).eq

def nodes (b : Bool) (m : Partition) (e : ℕ) (s : ℤ) (p : ℕ → Bool) :=
  ((List.range (m.rows.length + if b then 0 else 1)).filter fun i =>
    let j := rowLen m i - if b then 1 else 0
    p i && (if b then isRemovable m i j else isAddable m i j) &&
      (boxRes e i j == s)).toFinset

lemma nodeMem (b : Bool) (m : Partition) (e : ℕ) (s : ℤ) (p : ℕ → Bool) (i : ℕ) :
    i ∈ nodes b m e s p ↔ p i ∧ ∃ j,
      (if b then isRemovable m i j else isAddable m i j) = true ∧ boxRes e i j = s := by
  cases b <;> simp [nodes, isAddable, isRemovable]
  · have := @bound m (i-1)
    grind
  · constructor
    · rintro ⟨_,⟨hp,a,d⟩,hs⟩
      exact ⟨hp, _, ⟨a,d⟩,hs⟩
    · rintro ⟨hp,j,⟨a,d⟩,hs⟩
      exact ⟨bound (by omega), ⟨hp,by omega,d⟩, by simpa [← a] using hs⟩

lemma diff (he : 2 ≤ e) (r c : ℕ) : boxRes e r (c+1) ≠ boxRes e r c := by
  intro h
  have t := Int.ModEq.dvd (show Int.ModEq (e : ℤ) _ _ from
    (show Int.ModEq (e : ℤ) ((c:ℤ)-r) (↑(c+1 : ℕ)-r) from h.symm))
  have : (e : ℤ) ∣ 1 := by convert t using 1; push_cast; ring
  have := Int.le_of_dvd (by decide : (0:ℤ) < 1) this
  omega

set_option maxHeartbeats 800000 in
lemma swapCount (b : Bool) (h : isRemovable m r c) (he : 2 ≤ e) :
    (nodes b m e (boxRes e r c) (fun i => decide (i < r))).card =
    (nodes b (conjugate m) e (boxRes e c r) (fun j => decide (c < j))).card := by
  apply card_bij' (fun i _ => rowLen m i - if b then 1 else 0)
    (fun j _ => rowLen (conjugate m) j - if b then 1 else 0)
  all_goals simp only [nodeMem, decide_eq_true_eq]
  · rintro i ⟨hi,j,hj,hs⟩
    have a := mono m (show i+1 ≤ r by omega)
    have d := mono m hi.le
    have := (rem h).1
    cases b
    · have f := flipA hj
      simp [isAddable] at hj
      rw [show rowLen m i - (if false = true then 1 else 0) = j by simp [hj.1]]
      exact ⟨by omega, i, f, negRes hs⟩
    · have f := flipR hj
      obtain ⟨u,v⟩ := rem hj
      rw [show rowLen m i - (if true = true then 1 else 0) = j by simp [u]]
      exact ⟨by omega, i, f, negRes hs⟩
  · rintro j ⟨hj,i,hi,hs⟩
    have a := mono (conjugate m) (show c+1 ≤ j by omega)
    have d := mono (conjugate m) (show c ≤ j-1 by omega)
    obtain ⟨u,v⟩ := rem (flipR h)
    have inv : conjugate (conjugate m) = m := by
      apply extP
      intro k
      apply eq_of_forall_lt_iff
      simp [dual]
    cases b
    · have f := flipA hi
      rw [inv] at f
      simp [isAddable] at hi
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero, ← hi.1]
      have q : i ≠ r := by
        intro eq
        subst i
        have := negRes hs
        simp [isAddable, (rem h).1] at f
        exact diff he r c (by simpa [f.1] using this)
      exact ⟨by omega, j, f, negRes hs⟩
    · have f := flipR hi
      rw [inv] at f
      obtain ⟨w,_⟩ := rem hi
      simp only [↓reduceIte, w, Nat.add_sub_cancel]
      exact ⟨by omega, j, f, negRes hs⟩
  · rintro i ⟨_,j,hj,_⟩
    cases b
    · have f := flipA hj
      simp [isAddable] at *
      grind
    · simp [ (rem hj).1, (rem (flipR hj)).1]
  · rintro j ⟨_,i,hi,_⟩
    have inv : conjugate (conjugate m) = m := by
      apply extP
      intro k
      apply eq_of_forall_lt_iff
      simp [dual]
    cases b
    · have f := flipA hi
      rw [inv] at f
      simp [isAddable] at *
      grind
    · have f := flipR hi
      rw [inv] at f
      simp [(rem hi).1, (rem f).1]

lemma transpose (he : 2 ≤ e) {p} (hp : IsValidSYTPath m p) :
    IsValidSYTPath (conjugate m) (transposePath p) ∧
    bkwDeg e (conjugate m) (transposePath p) = bkwCodeg e m p := by
  induction hp with
  | nil => exact ⟨.nil, rfl⟩
  | @snoc m r c p h _ ih =>
    rw [commute h] at ih
    have eq : degNode e (conjugate m) c r = codegNode e m r c := by
      have a := swapCount false h he
      have b := swapCount true h he
      simp only [nodes, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero, Nat.add_zero,
        List.toFinset_card_of_nodup (List.nodup_range.filter _)] at a b
      dsimp only [degNode, codegNode, countAddable, countRemovable]
      rw [a,b]
    simp only [transposePath, List.map_append, List.map_singleton]
    refine ⟨.snoc (flipR h) ih.1, ?_⟩
    simp only [bkwDeg, bkwCodeg, transposePath, List.reverse_append, List.reverse_singleton,
      List.singleton_append, bkwDegRev, bkwCodegRev, h, flipR h, ↓reduceDIte, eq] at *
    exact congrArg _ ih.2

lemma lenDec (h : isRemovable m r c) :
    (removeBox m r c h).rows.length ≤ m.rows.length := by
  by_contra! a
  have b := (removeBox m r c h).pos _ (List.getElem_mem a)
  have t := dec h m.rows.length
  have := bound (m := m) (r := r) (by have := rem h; omega)
  rw [if_neg (by omega), show rowLen m m.rows.length = 0 from
    List.getD_eq_default _ _ le_rfl] at t
  simp [rowLen, List.getD, a] at t
  omega

lemma large (he : m.rows.length + rowLen m 0 < e) (h : isRemovable m r c) :
    degNode e m r c = 0 := by
  have aux (i j : ℕ) (a : r < i) (b : i ≤ m.rows.length) (d : j ≤ rowLen m i) :
      boxRes e i j ≠ boxRes e r c := by
    intro hs
    have t : (e : ℤ) ∣ ((c:ℤ)-r) - ((j:ℤ)-i) := Int.ModEq.dvd hs
    have := mono m (show r+1 ≤ i by omega)
    have := mono m (Nat.zero_le r)
    obtain ⟨_,_⟩ := rem h
    have := Int.le_of_dvd (by omega) t
    omega
  dsimp only [degNode, countAddable, countRemovable]
  rw [List.filter_eq_nil_iff.mpr, List.filter_eq_nil_iff.mpr]
  · rfl
  all_goals
    simp only [List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    rintro i hi ⟨⟨a,_⟩,s⟩
    exact aux i _ a (by omega) (by omega) s

lemma vanish (he : m.rows.length + rowLen m 0 < e) (p) : bkwDeg e m p = 0 := by
  unfold bkwDeg
  generalize p.reverse = l
  induction l generalizing m with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨r,c⟩ := x
    rw [bkwDegRev]
    split
    · rename_i h
      rw [large he h, ih, add_zero]
      have := lenDec h
      have := rem h
      rw [dec h]
      split <;> grind
    · rfl

def mass (m : Partition) (f : ℤ → ℤ) :=
  ∑ i ∈ range m.rows.length, ∑ j ∈ range (rowLen m i), f (↑j - ↑i)

lemma filt {α : Type} (l : List α) (p : α → Bool) :
    ((l.filter p).length : ℤ) = (l.map fun x => if p x then (1:ℤ) else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [h, ih, add_comm]

lemma rng (n : ℕ) (f : ℕ → ℤ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, ih, sum_range_succ]

def D (e : ℕ) (x : ℤ) (i : ℕ) : ℤ := if x % e = ↑i then 1 else 0

lemma flat (l : List ℕ) (g : ℕ → List ℤ) :
    (l.flatMap g).sum = (l.map fun i => (g i).sum).sum := by
  induction l <;> simp [*]

lemma count (e : ℕ) (m : Partition) (i : ℕ) :
    (resCount e m i : ℤ) = mass m (fun x => D e x i) := by
  simp only [resCount, partBoxes, filt, List.map_flatMap, flat,
    List.map_map, Function.comp_def, rng, boxRes, D, beq_iff_eq, mass]

lemma pad (n : ℕ) (h : m.rows.length ≤ n) (f : ℤ → ℤ) :
    mass m f = ∑ i ∈ range n, ∑ j ∈ range (rowLen m i), f (↑j - ↑i) := by
  apply sum_subset (range_mono h)
  intro i _ hi
  simp only [mem_range, not_lt] at hi
  rw [show rowLen m i = 0 from List.getD_eq_default _ _ hi]
  simp

lemma changeMass (h : isRemovable m r c) (f : ℤ → ℤ) :
    mass m f = mass (removeBox m r c h) f + f (↑c - ↑r) := by
  rw [pad _ (lenDec h)]
  have a := (rem h).1
  have b := bound (m := m) (r := r) (by omega)
  conv_rhs =>
    rhs
    rw [← sum_ite_eq' (range m.rows.length) r (fun _ => f (↑c - ↑r)) |>.trans
      (if_pos (mem_range.mpr b))]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [dec h]
  by_cases u : i = r
  · subst i; simp [a, sum_range_succ]
  · simp [u]

def lap (f : ℤ → ℤ) (x : ℤ) := f (x+1) + f (x-1) - 2*f x

lemma telescope (m : Partition) (f : ℤ → ℤ) :
    mass m (lap f) =
    (∑ i ∈ range m.rows.length,
      (f (↑(rowLen m i) - ↑i) - f (↑(rowLen m i) - ↑i - 1))) -
    (f 0 - f (-↑m.rows.length)) := by
  have t := sum_range_sub (fun i : ℕ => f (-↑i)) m.rows.length
  simp only [Nat.cast_zero, neg_zero] at t
  rw [sub_eq_add_neg, neg_sub, ← t, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have a := sum_range_sub (fun j : ℕ => f (↑j - ↑i) - f (↑j - ↑i - 1)) (rowLen m i)
  push_cast at a ⊢
  simp only [zero_sub, neg_add, ← sub_eq_add_neg] at a ⊢
  refine Eq.trans ?_ (a.trans ?_)
  · apply sum_congr rfl
    intro j _
    unfold lap
    ring_nf
  · ring_nf

def A (m : Partition) (f : ℤ → ℤ) (i : ℕ) :=
  if isAddable m i (rowLen m i) then f (↑(rowLen m i) - ↑i) else 0

def R (m : Partition) (f : ℤ → ℤ) (i : ℕ) :=
  if isRemovable m i (rowLen m i - 1) then f (↑(rowLen m i) - ↑i - 1) else 0

lemma boundary (m : Partition) (f : ℤ → ℤ) :
    (∑ i ∈ range (m.rows.length+1), A m f i) -
    (∑ i ∈ range m.rows.length, R m f i) = f 0 + mass m (lap f) := by
  rw [sum_range_succ', add_sub_right_comm, ← sum_sub_distrib]
  have aux (i : ℕ) : A m f (i+1) - R m f i =
      (f (↑(rowLen m i) - ↑i) - f (↑(rowLen m i) - ↑i - 1)) +
      (f (↑(rowLen m (i+1)) - ↑(i+1 : ℕ)) - f (↑(rowLen m i) - ↑i)) := by
    have := mono m (Nat.le_succ i)
    simp [A, R, isAddable, isRemovable]
    split_ifs <;> try omega
    · rename_i hn _
      have eq := le_antisymm (mono m (show i ≤ i+1 by omega)) (le_of_not_gt hn)
      rw [eq]
      ring_nf
  simp_rw [aux]
  rw [sum_add_distrib, sum_range_sub (fun i => f (↑(rowLen m i) - ↑i)), telescope]
  have z : rowLen m m.rows.length = 0 := List.getD_eq_default _ _ le_rfl
  simp [A, isAddable, z]
  ring

def hit (e : ℕ) (s : ℤ) (x : ℤ) : ℤ := if x % e = s then 1 else 0

lemma counts (e : ℕ) (m : Partition) (s : ℤ) (p : ℕ → Bool) :
    (countAddable e m s p : ℤ) - countRemovable e m s p =
    (∑ i ∈ range (m.rows.length+1), if p i then A m (hit e s) i else 0) -
    (∑ i ∈ range m.rows.length, if p i then R m (hit e s) i else 0) := by
  simp only [countAddable, countRemovable, filt, rng, Bool.and_eq_true, beq_iff_eq]
  congr 1
  · apply sum_congr rfl
    intro i _
    unfold A hit boxRes
    split_ifs <;> grind
  · apply sum_congr rfl
    intro i _
    by_cases h : isRemovable m i (rowLen m i - 1)
    · have a := (rem h).1
      simp [R, h, hit, boxRes, Nat.cast_sub (show 1 ≤ rowLen m i by omega),
        show (↑(rowLen m i):ℤ) - 1 - i = ↑(rowLen m i) - i - 1 by ring, ite_and]
    · simp [R,h]

lemma sides (f : ℕ → ℤ) (n r : ℕ) (hr : r < n) :
    (∑ i ∈ range n, if decide (r < i) then f i else 0) +
    (∑ i ∈ range n, if decide (i < r) then f i else 0) =
    (∑ i ∈ range n, f i) - f r := by
  rw [← sum_add_distrib, eq_sub_iff_add_eq]
  conv_lhs =>
    rhs
    rw [← (sum_ite_eq' (range n) r f).trans (if_pos (mem_range.mpr hr))]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [decide_eq_true_eq]
  split_ifs <;> grind

lemma localDeg (he : 2 ≤ e) (h : isRemovable m r c) :
    degNode e m r c + codegNode e m r c =
    hit e (boxRes e r c) 0 + mass m (lap (hit e (boxRes e r c))) + 1 := by
  dsimp only [degNode, codegNode]
  rw [counts, counts, sub_add_sub_comm, sides, sides, ← boundary]
  · have a : A m (hit e (boxRes e r c)) r = 0 := by
      unfold A
      split
      · rw [(rem h).1]
        exact if_neg (diff he r c)
      · rfl
    have b : R m (hit e (boxRes e r c)) r = 1 := by
      simp [R, (rem h).1, h, hit, boxRes, show (↑c:ℤ)+1-r-1 = ↑c-r by ring]
    rw [a,b]
    ring
  all_goals have := bound (m := m) (r := r) (by have := rem h; omega)
            omega

def idx (e : ℕ) (x : ℤ) := (x % e).toNat

lemma ix (he : 2 ≤ e) (x : ℤ) : (idx e x : ℤ) = x % e :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

lemma ltIx (he : 2 ≤ e) (x : ℤ) : idx e x < e := by
  have := ix he x
  have := Int.emod_lt_of_pos x (show (0:ℤ) < e by omega)
  omega

lemma delta (he : 2 ≤ e) (x : ℤ) (i : ℕ) :
    D e x i = if idx e x = i then 1 else 0 := by
  unfold D
  rw [← ix he]
  simp

lemma nextIx (he : 2 ≤ e) (x : ℤ) :
    (idx e x + 1) % e = idx e (x+1) := by
  apply_fun (fun n : ℕ => (n:ℤ)) using Nat.cast_injective (R := ℤ)
  dsimp only
  push_cast
  rw [ix he, ix he, Int.emod_add_emod]

lemma shift (_he : 2 ≤ e) (x : ℤ) {i : ℕ} (hi : i < e) :
    D e x ((i+1)%e) = D e (x-1) i := by
  unfold D
  push_cast
  have a : x % e = ((i:ℤ)+1) % e ↔ (x-1) % e = ↑i := by
    have t : (i:ℤ) % e = i := Int.emod_eq_of_lt (by omega) (by omega)
    constructor
    · intro h
      have u := Int.ModEq.sub_right 1 (show Int.ModEq (e:ℤ) x (↑i+1) from h)
      simpa [t] using u.eq
    · intro h
      have u := Int.ModEq.add_right 1 (show Int.ModEq (e:ℤ) (x-1) i from h.trans t.symm)
      simpa using u.eq
  simp only [a]

def N (e : ℕ) (m : Partition) (i : ℕ) : ℤ := resCount e m i

lemma neighbor (he : 2 ≤ e) (m : Partition) (x : ℤ) :
    mass m (lap (hit e (x % e))) =
    N e m (idx e (x-1)) + N e m (idx e (x+1)) - 2 * N e m (idx e x) := by
  have eq (y : ℤ) : hit e (x % e) (y+1) = D e y (idx e (x-1)) ∧
      hit e (x % e) (y-1) = D e y (idx e (x+1)) := by
    unfold hit D
    rw [ix he, ix he]
    have a : (y+1) % e = x % e ↔ y % e = (x-1) % e := by
      change Int.ModEq (e:ℤ) _ _ ↔ Int.ModEq (e:ℤ) _ _
      constructor
      · intro h; simpa using h.sub_right 1
      · intro h; simpa using h.add_right 1
    have b : (y-1) % e = x % e ↔ y % e = (x+1) % e := by
      change Int.ModEq (e:ℤ) _ _ ↔ Int.ModEq (e:ℤ) _ _
      constructor
      · intro h; simpa using h.add_right 1
      · intro h; simpa using h.sub_right 1
    simp [a,b]
  simp only [N, count, mass, lap, (eq _).1, (eq _).2, sum_sub_distrib,
    sum_add_distrib, ← mul_sum]
  simp [D, hit, ix he]

lemma fold (f : ℕ → ℤ) (n : ℕ) :
    (List.range n).foldl (fun a i => a + f i) 0 = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, ih, sum_range_succ]

lemma defectEq (m : Partition) (e : ℕ) :
    fockDefect e m = N e m 0 + ∑ i ∈ range e,
      (N e m i * N e m ((i+1)%e) - N e m i * N e m i) := by
  simp only [fockDefect, fold, N, sum_sub_distrib]
  ring

lemma quadratic (he : 2 ≤ e) (x : ℤ) (n v : ℕ → ℤ)
    (a : ∀ i, n i = v i + D e x i) :
    (∑ i ∈ range e, (n i * n ((i+1)%e) - n i * n i)) -
    (∑ i ∈ range e, (v i * v ((i+1)%e) - v i * v i)) =
    n (idx e (x-1)) + n (idx e (x+1)) - 2 * n (idx e x) + 1 := by
  have s (y : ℤ) (f : ℕ → ℤ) :
      ∑ i ∈ range e, D e y i * f i = f (idx e y) := by
    simp [delta he, ite_mul, ltIx he]
  have z : D e x (idx e (x+1)) = 0 := by
    have ne : x % e ≠ (x+1) % e := by
      intro h
      have u := Int.ModEq.dvd (show Int.ModEq (e:ℤ) x (x+1) from h)
      have := Int.le_of_dvd (show 0 < x+1-x by omega) u
      omega
    simp [D, ix he, ne]
  rw [← sum_sub_distrib]
  calc
    _ = ∑ i ∈ range e, (D e (x-1) i * n i +
        D e x i * (n ((i+1)%e) - 2*n i + D e x i - D e x ((i+1)%e))) := by
      apply sum_congr rfl
      intro i hi
      rw [← shift he x (mem_range.mp hi), a i, a ((i+1)%e)]
      ring
    _ = _ := by
      rw [sum_add_distrib, s, s, nextIx he, z]
      simp [delta he]
      ring

lemma step (he : 2 ≤ e) (h : isRemovable m r c) :
    fockDefect e m - fockDefect e (removeBox m r c h) = degNode e m r c + codegNode e m r c := by
  have a (i : ℕ) : N e m i = N e (removeBox m r c h) i + D e (↑c-↑r) i := by
    simp only [N, count, changeMass h]
  rw [defectEq, defectEq, add_sub_add_comm, quadratic he _ _ _ a, localDeg he h]
  unfold boxRes
  rw [neighbor he, a 0]
  have u : D e (↑c-↑r) 0 = hit e ((↑c-↑r:ℤ) % e) 0 := by
    simp [D, hit, eq_comm]
  rw [u]
  ring

lemma defect (he : 2 ≤ e) {p} (hp : IsValidSYTPath m p) :
    bkwDeg e m p + bkwCodeg e m p = fockDefect e m := by
  induction hp with
  | nil => simp [bkwDeg, bkwCodeg, bkwDegRev, bkwCodegRev, defectEq, N, resCount,
      partBoxes, emptyPart]
  | snoc h _ ih =>
    have u := step he h
    simp only [bkwDeg, bkwCodeg, List.reverse_append, List.reverse_singleton,
      List.singleton_append, bkwDegRev, bkwCodegRev, h, ↓reduceDIte] at ih ⊢
    omega

variable {k : ℕ} {u : MultiPartition k} {v : List ℕ}

lemma distinctEntries (hl : v.length = totalSize k u)
    (hb : ∀ x ∈ v, x < totalSize k u)
    (hw : ∀ x < totalSize k u, v.count x = 1)
    {a b} (ha : a ∈ tupleBoxes k u) (hc : b ∈ tupleBoxes k u) (ne : a ≠ b) :
    entryAt k u v a ≠ entryAt k u v b := by
  have nd : v.Nodup := by
    apply List.nodup_iff_count_le_one.mpr
    intro x
    by_cases h : x ∈ v
    · exact (hw x (hb x h)).le
    · rw [List.count_eq_zero_of_not_mem h]; decide
  have lt {x} (h : x ∈ tupleBoxes k u) : (tupleBoxes k u).idxOf x < v.length := by
    rw [hl]
    exact List.idxOf_lt_length_iff.mpr h
  intro eq
  have h : (tupleBoxes k u).idxOf a = (tupleBoxes k u).idxOf b := by
    apply congrArg Fin.val (List.nodup_iff_injective_get.mp nd
      (a₁ := ⟨_,lt ha⟩) (a₂ := ⟨_,lt hc⟩) ?_)
    simpa [entryAt, List.getD, lt ha, lt hc] using eq
  apply ne
  have t := congrArg (fun i => (tupleBoxes k u)[i]?) h
  simpa [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr ha),
    List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr hc)] using t

lemma memBox (i : Fin k) (r c : ℕ) :
    (i,r,c) ∈ tupleBoxes k u ↔ c < rowLen (u i) r := by
  simp [tupleBoxes, partBoxes]
  intro h
  exact bound (by omega)

lemma weight (n : ℕ) (v : List ℕ) :
    hasWeight n (fun _ => 1) v = isMultilinear n v := by
  apply Bool.eq_iff_iff.mpr
  simp [hasWeight, isMultilinear, Fin.forall_iff]

set_option maxHeartbeats 800000 in
lemma standard (k) (u : MultiPartition k) (v : List ℕ) :
    (isSSYT k (totalSize k u) u v && isMultilinear (totalSize k u) v) = isSYT k u v := by
  apply Bool.eq_iff_iff.mpr
  simp only [isSSYT, isSYT, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq, isMultilinear, List.mem_range]
  constructor
  · rintro ⟨⟨⟨hl,hb⟩,hs⟩,hw⟩
    refine ⟨⟨⟨hl,hb⟩,hw⟩,?_⟩
    rintro ⟨i,r,c⟩ h
    obtain ⟨a,b⟩ := hs _ h
    refine ⟨?_,b⟩
    split
    · rename_i h'
      simp [h'] at a
      exact decide_eq_true (lt_of_le_of_ne a
        (distinctEntries hl hb hw h ((memBox i r (c+1)).mpr h') (by simp)))
    · rfl
  · rintro ⟨⟨⟨hl,hb⟩,hw⟩,hs⟩
    refine ⟨⟨⟨hl,hb⟩,?_⟩,hw⟩
    rintro ⟨i,r,c⟩ h
    obtain ⟨a,b⟩ := hs _ h
    refine ⟨?_,b⟩
    split
    · rename_i h'
      simp [h'] at a
      exact decide_eq_true (le_of_lt a)
    · rfl

lemma single (u : MultiPartition 1) (v : List ℕ) : lltInv 1 u v = 0 := by
  have no (a b : Fin 1 × ℕ × ℕ) : isAttacking a b = false := by
    obtain ⟨i,r,c⟩ := a
    obtain ⟨j,s,d⟩ := b
    simp [isAttacking, Subsingleton.elim i j]
  simp [lltInv, no]

lemma off (u : MultiPartition 1) (d : ℕ) (h : d ≠ 0) : lltStdCoeff 1 u d = 0 := by
  simp [lltStdCoeff, single, Ne.symm h]

lemma concrete (z : ℤ) :
    spechtGradedDim 2 part21 z = ([-1,1].filter fun i : ℤ => i == z).length := by
  have h : (enumSYTPaths part21).map (bkwDeg 2 part21) = [-1,1] := by decide +kernel
  rw [← h, List.filter_map, List.length_map]
  rfl

lemma two (d : ℕ) :
    lltStdCoeff 2 mp11 d = ([0,1].filter fun i : ℕ => i == d).length := by
  have h : (((allLists (totalSize 2 mp11) (totalSize 2 mp11)).filter
      (isSYT 2 mp11)).map (lltInv 2 mp11)) = [0,1] := by decide +kernel
  rw [← h, List.filter_map, List.length_map, List.filter_filter]
  simp [lltStdCoeff, Bool.and_comm]

set_option maxHeartbeats 800000 in
lemma one : lltStdCoeff 1 mp21 0 = 2 := by decide +kernel

lemma other (z : ℤ) (a : z ≠ 1) (b : z ≠ -1) : spechtGradedDim 2 part21 z = 0 := by
  simp [concrete, Ne.symm a, Ne.symm b]

lemma matchDim (d : ℕ) :
    spechtGradedDim 2 part21 (2 * (d : ℤ) - 1) = lltStdCoeff 2 mp11 d := by
  rw [concrete, two]
  by_cases a : d = 0
  · subst d; decide
  by_cases b : d = 1
  · subst d; decide
  simp [Ne.symm a, Ne.symm b, show (-1:ℤ) ≠ 2*d-1 by omega, show (1:ℤ) ≠ 2*d-1 by omega]

end Diagram
open Diagram

theorem OMA.solution : type_of% @OMA.S_mo_404938.main := by
  refine ⟨?_, fun u => ⟨single u, off u⟩, fun _ _ _ he hp => defect he hp, ?_,
    fun _ _ _ he hp => Diagram.transpose he hp, ?_, ?_, other, one, off _, matchDim⟩
  · intro k u d
    simp only [lltCoeff, lltStdCoeff, weight, standard]
  · intro e m he
    refine ⟨fun p _ => vanish he p, ?_⟩
    intro z hz
    simp [spechtGradedDim, vanish he, Ne.symm hz]
  · rw [concrete]; decide
  · rw [concrete]; decide
