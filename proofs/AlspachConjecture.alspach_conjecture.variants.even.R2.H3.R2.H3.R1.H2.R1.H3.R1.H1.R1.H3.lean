import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H3_R1_H1_R1

/-
Credit: Bryant, Horsley and Pettersson, Decompositions of complete graphs
into cycles of arbitrary lengths, Section 6.2 of arXiv:1204.3709.
The finite short-gap rows are exact edge certificates. The repeated
pieces implement the paper's strip concatenations, with explicit
projected cycle supports and a bijective indexing of the circulant edges.
-/

/-!
Bryant, Horsley and Pettersson, arXiv:1204.3709, Lemma 86 and Table 19.
Finite replacement pieces and the edge-multiset splice for the long-gap
recurrence on the width-three strip. Vertices in these edge lists are
natural indices; undirected edges are stored with the smaller index first.
-/

namespace WidthThreeSplice

abbrev Edge := ℕ × ℕ

def undirected (p q : ℕ) : Edge := (min p q, max p q)

def shift (n : ℕ) (e : Edge) : Edge := (n + e.1, n + e.2)

def stripRow (i : ℕ) : List Edge :=
  [(i, i + 1), (i + 1, i + 3), (i, i + 3)]

def stripEdges (n : ℕ) : List Edge := (List.range n).flatMap stripRow

def replacementEdges (y : ℕ) : List Edge := (0, 2) :: stripEdges y

def pathEdges (p : List ℕ) : List Edge :=
  (p.zip p.tail).map (fun e => undirected e.1 e.2)

def cycleEdges (p : List ℕ) : List Edge :=
  (p.zip (p.tail ++ p.take 1)).map (fun e => undirected e.1 e.2)

inductive Piece
  | twoFives | mixed | threeFours | fourThrees
  deriving DecidableEq

def Piece.span : Piece → ℕ
  | .twoFives => 5
  | _ => 6

def Piece.threes : Piece → ℕ
  | .mixed => 1
  | .fourThrees => 4
  | _ => 0

def Piece.fours : Piece → ℕ
  | .mixed => 1
  | .threeFours => 3
  | _ => 0

def Piece.fives : Piece → ℕ
  | .twoFives => 2
  | .mixed => 1
  | _ => 0

def Piece.path : Piece → List ℕ
  | .twoFives => [0, 3, 6, 4, 7, 5, 2]
  | _ => [0, 3, 6, 8, 5, 7, 4, 2]

def Piece.cycles : Piece → List (List ℕ)
  | .twoFives => [[0, 1, 4, 3, 2], [1, 2, 4, 5, 3]]
  | .mixed => [[0, 1, 3, 2], [1, 2, 5, 3, 4], [4, 5, 6]]
  | .threeFours => [[0, 1, 3, 2], [1, 2, 5, 4], [3, 4, 6, 5]]
  | .fourThrees => [[0, 1, 2], [1, 3, 4], [2, 3, 5], [4, 5, 6]]

def Piece.valid (p : Piece) : Prop :=
  p.path.head? = some 0 ∧ p.path.getLast? = some 2 ∧ p.path.length = p.span + 2 ∧
  p.path.Nodup ∧ 1 ∉ p.path ∧
  p.path.tail.dropLast.all (fun v => decide (3 ≤ v)) = true ∧ (p.span, p.span + 2) ∈ pathEdges p.path ∧
  p.cycles.all (fun l => decide (3 ≤ l.length ∧ l.Nodup)) = true ∧
  (p.cycles.map List.length).Perm
    (List.replicate p.threes 3 ++ List.replicate p.fours 4 ++ List.replicate p.fives 5) ∧
  let E := pathEdges p.path ++ p.cycles.flatMap cycleEdges
  E.Nodup ∧ E.Perm (replacementEdges p.span)

/-- All four pieces used in the large-gap induction have the exact required
boundary path and cover every edge of their small host once. -/
theorem piece_valid (p : Piece) : p.valid := by
  cases p <;> unfold Piece.valid <;> decide

/-- A strip grows by a shifted disjoint sequence of new edge rows. -/
theorem stripEdges_add (n y : ℕ) :
    stripEdges (n + y) = stripEdges n ++ (stripEdges y).map (shift n) := by
  unfold stripEdges
  rw [List.range_add, List.flatMap_append, List.flatMap_map, List.map_flatMap]
  have hshift (i : ℕ) : stripRow (n + i) = (stripRow i).map (shift n) := by
    simp [stripRow, shift, Nat.add_assoc]
  simp only [hshift]

/-- Inserting the shifted replacement strip while removing the old boundary
edge preserves the exact list of undirected strip edges, with multiplicity. -/
theorem splice_edge_permutation {n : ℕ} (hn : 0 < n) (y : ℕ) :
    ((stripEdges n).erase (n, n + 2) ++ (replacementEdges y).map (shift n)).Perm
      (stripEdges (n + y)) := by
  have hm : (n, n + 2) ∈ stripEdges n := by
    apply List.mem_flatMap.mpr
    refine ⟨n - 1, List.mem_range.mpr (by omega), ?_⟩
    have h1 : n - 1 + 1 = n := by omega
    have h3 : n - 1 + 3 = n + 2 := by omega
    simp [stripRow, h1, h3]
  rw [stripEdges_add]
  simp only [replacementEdges, List.map_cons, shift, Nat.add_zero]
  exact List.perm_middle.trans ((List.perm_cons_erase hm).symm.append_right _)

/-- Complete arithmetic selection of the four replacements in Lemma 86
when the designated cycle has length at most n-6. -/
theorem choose_piece {n k x y z : ℕ} (hk : 6 ≤ k)
    (hgap : k + 6 ≤ n) (hwt : 3*x + 4*y + 5*z + k = 2*n) :
    ∃ (p : Piece) (x' y' z' : ℕ),
      x = x' + p.threes ∧ y = y' + p.fours ∧ z = z' + p.fives ∧
      6 ≤ n - p.span ∧ k ≤ n - p.span ∧
      3*x' + 4*y' + 5*z' + k = 2*(n - p.span) := by
  have hn : 12 ≤ n := by omega
  by_cases hz : 2 ≤ z
  · refine ⟨.twoFives, x, y, z - 2, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Piece.threes, Piece.fours, Piece.fives, Piece.span] <;> omega
  by_cases hxyz : 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z
  · refine ⟨.mixed, x - 1, y - 1, z - 1, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Piece.threes, Piece.fours, Piece.fives, Piece.span] <;> omega
  by_cases hy : 3 ≤ y
  · refine ⟨.threeFours, x, y - 3, z, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Piece.threes, Piece.fours, Piece.fives, Piece.span] <;> omega
  · have hx : 4 ≤ x := by omega
    refine ⟨.fourThrees, x - 4, y, z, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Piece.threes, Piece.fours, Piece.fives, Piece.span] <;> omega


end WidthThreeSplice

namespace WidthThreeSplice

/-- Edges in a path through the given interior vertices. -/
def chain (a : ℕ) : List ℕ → ℕ → List Edge
  | [], b => [undirected a b]
  | c :: cs, b => undirected a c :: chain c cs b

theorem chain_append (a b c : ℕ) (p q : List ℕ) :
    chain a (p ++ b :: q) c = chain a p b ++ chain b q c := by
  induction p generalizing a with
  | nil => rfl
  | cons v vs ih => simp [chain, ih]

theorem pathEdges_chain (a b : ℕ) (xs : List ℕ) :
    pathEdges (a :: (xs ++ [b])) = chain a xs b := by
  induction xs generalizing a with
  | nil => rfl
  | cons v vs ih =>
    change undirected a v :: pathEdges (v :: (vs ++ [b])) = _
    rw [ih]
    rfl

theorem cycleEdges_chain (a : ℕ) (xs : List ℕ) :
    cycleEdges (a :: xs) = chain a xs a := by
  have zip_chain (b c : ℕ) (ys : List ℕ) :
      ((b :: ys).zip (ys ++ [c])).map (fun e => undirected e.1 e.2) =
        chain b ys c := by
    induction ys generalizing b with
    | nil => rfl
    | cons v vs ih => simp [chain, ih]
  exact zip_chain a a xs

theorem chain_shift (n a b : ℕ) (xs : List ℕ) :
    chain (n + a) (xs.map (n + ·)) (n + b) = (chain a xs b).map (shift n) := by
  have one (u v : ℕ) : undirected (n + u) (n + v) = shift n (undirected u v) := by
    rcases le_total u v with h | h
    · have h' := Nat.add_le_add_left h n
      simp [undirected, shift, min_eq_left h, max_eq_right h, min_eq_left h', max_eq_right h']
    · have h' := Nat.add_le_add_left h n
      simp [undirected, shift, min_eq_right h, max_eq_left h, min_eq_right h', max_eq_left h']
  induction xs generalizing a with
  | nil => simp [chain, one]
  | cons v vs ih => simp [chain, one, ih]

def Piece.interior (p : Piece) : List ℕ := p.path.tail.dropLast

theorem piece_path (p : Piece) : p.path = 0 :: (p.interior ++ [2]) := by
  cases p <;> rfl

theorem piece_interior_nodup (p : Piece) : p.interior.Nodup := by
  cases p <;> unfold Piece.interior Piece.path <;> decide

theorem piece_interior_bounds (p : Piece) :
    p.interior.all (fun v => decide (3 ≤ v ∧ v ≤ p.span + 2)) = true := by
  cases p <;> unfold Piece.interior Piece.path Piece.span <;> decide

theorem piece_interior_length (p : Piece) : p.interior.length = p.span := by
  cases p <;> rfl

/-- Glue a long-gap replacement into a Hamiltonian cycle written with the old
boundary as its final edge. The interior of the replacement lies strictly
above every old vertex, and the new cycle has the next boundary in its support
and in its edge list. -/
theorem graft_piece {n : ℕ} (hn : 3 ≤ n) (p : Piece) (old : List ℕ)
    (hnd : ((n + 2) :: (old ++ [n])).Nodup)
    (hLen : ((n + 2) :: (old ++ [n])).length = n)
    (hbound : ∀ v ∈ old, 3 ≤ v ∧ v ≤ n + 2) :
    ∃ newCycle : List ℕ,
      newCycle.Nodup ∧ newCycle.length = n + p.span ∧
      (∀ v ∈ newCycle, 3 ≤ v ∧ v ≤ n + p.span + 2) ∧
      (n + p.span, n + p.span + 2) ∈ cycleEdges newCycle ∧
      cycleEdges newCycle =
        (chain (n + 2) old n) ++ (pathEdges p.path).map (shift n) := by
  let I := p.interior.map (n + ·)
  have hI : ∀ v ∈ I, n + 3 ≤ v ∧ v ≤ n + p.span + 2 := by
    intro v hv
    rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
    have h := of_decide_eq_true ((List.all_eq_true.mp (piece_interior_bounds p)) u hu)
    omega
  let base := (n + 2) :: (old ++ [n])
  have hb : ∀ v ∈ base, 3 ≤ v ∧ v ≤ n + 2 := by
    intro v hv
    simp only [base, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv
    rcases hv with h | h | h
    · subst v
      omega
    · exact hbound v h
    · subst v
      omega
  have hsplice : cycleEdges (base ++ I) =
      chain (n + 2) old n ++ (pathEdges p.path).map (shift n) := by
    change cycleEdges ((n + 2) :: ((old ++ [n]) ++ I)) = _
    rw [List.append_assoc, cycleEdges_chain]
    change chain (n + 2) (old ++ n :: I) (n + 2) = _
    rw [chain_append, piece_path, pathEdges_chain]
    simpa [I] using congrArg (chain (n + 2) old n ++ ·) (chain_shift n 0 2 p.interior)
  refine ⟨base ++ I, ?_, ?_, ?_, ?_, hsplice⟩
  · rw [List.nodup_append]
    refine ⟨hnd, List.pairwise_map.mpr ((piece_interior_nodup p).imp (fun h he => h (Nat.add_left_cancel he))), ?_⟩
    intro x hx y hy
    have hb' := hb x hx
    have hI' := hI y hy
    omega
  · rw [List.length_append]
    change base.length = n at hLen
    rw [hLen]
    simp [I, piece_interior_length]
  · intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · have h := hb v hv
      omega
    · have h := hI v hv
      omega
  · rw [hsplice]
    apply List.mem_append_right _
    have h := (piece_valid p).2.2.2.2.2.2.1
    exact List.mem_map.mpr ⟨_, h, by simp [shift, Nat.add_assoc]⟩


end WidthThreeSplice

namespace WidthThreeSplice

theorem undirected_symm (a b : ℕ) :
    undirected a b = undirected b a := by simp [undirected, min_comm, max_comm]

theorem undirected_eq_iff {a b c d : ℕ} :
    undirected a b = undirected c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro he
    rcases le_total a b with hab | hab <;> rcases le_total c d with hcd | hcd
    · left
      simpa [undirected, min_eq_left hab, max_eq_right hab, min_eq_left hcd, max_eq_right hcd] using he
    · right
      simpa [undirected, min_eq_left hab, max_eq_right hab, min_eq_right hcd, max_eq_left hcd] using he
    · simp [undirected, min_eq_right hab, max_eq_left hab, min_eq_left hcd, max_eq_right hcd] at he
      exact Or.inr ⟨he.2, he.1⟩
    · simp [undirected, min_eq_right hab, max_eq_left hab, min_eq_right hcd, max_eq_left hcd] at he
      exact Or.inl ⟨he.2, he.1⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact undirected_symm _ _

theorem chain_reverse (a b : ℕ) (l : List ℕ) :
    chain b l.reverse a = (chain a l b).reverse := by
  induction l generalizing a with
  | nil => simp [chain, undirected_symm]
  | cons x l ih =>
    rw [List.reverse_cons]
    rw [chain_append, ih]
    simp [chain, undirected_symm]

theorem cycleEdges_zipWith (l : List ℕ) :
    cycleEdges l = List.zipWith undirected l (l.rotate 1) := by
  cases l with
  | nil => simp [cycleEdges]
  | cons a l =>
    rw [show (a::l).rotate 1 = l ++ [a] by simp]
    change ((a::l).zip (l ++ [a])).map (fun e => undirected e.1 e.2) =
      List.zipWith undirected (a::l) (l ++ [a])
    generalize (l ++ [a]) = r
    generalize (a::l) = s
    induction s generalizing r with
    | nil => rfl
    | cons c s ih => cases r <;> simp [ih]

theorem cycleEdges_rotate (l : List ℕ) (j : ℕ) :
    (cycleEdges (l.rotate j)).Perm (cycleEdges l) := by
  simp only [cycleEdges_zipWith]
  rw [List.rotate_rotate, Nat.add_comm j 1, ← List.rotate_rotate]
  rw [← List.zipWith_rotate_distrib _ _ _ _ (by simp)]
  exact List.rotate_perm _ _

theorem cycleEdges_reverse (l : List ℕ) :
    (cycleEdges l.reverse).Perm (cycleEdges l) := by
  cases l with
  | nil => exact List.Perm.refl _
  | cons a l =>
    have h : (a :: l.reverse).rotate 1 = (a :: l).reverse := by simp
    rw [← h]
    refine (cycleEdges_rotate _ _).trans ?_
    rw [cycleEdges_chain, cycleEdges_chain, chain_reverse]
    exact List.reverse_perm _

theorem chain_edge_position (a b : ℕ) (l : List ℕ) (e : Edge)
    (he : e ∈ chain a l b) :
    (∃ p x y q, a :: l = p ++ x :: y :: q ∧ e = undirected x y) ∨
    (∃ p x, a :: l = p ++ [x] ∧ e = undirected x b) := by
  induction l generalizing a with
  | nil =>
    exact Or.inr ⟨[], a, rfl, List.mem_singleton.mp he⟩
  | cons x l ih =>
    rcases List.mem_cons.mp he with h | h
    · exact Or.inl ⟨[], a, x, l, rfl, h⟩
    · rcases ih x h with ⟨p, u, v, q, hp, hu⟩ | ⟨p, u, hp, hu⟩
      · exact Or.inl ⟨a::p, u, v, q, by simp [← hp], hu⟩
      · exact Or.inr ⟨a::p,u, by simp [← hp],hu⟩

theorem rotate_at_append (p q : List ℕ) : (p ++ q).rotate p.length = q ++ p := by
  rw [List.rotate_eq_drop_append_take (by simp)]
  simp

/-- An undirected boundary edge can be made the closing edge by rotation and
reversal, preserving vertex and edge multiplicities. -/
theorem orient_closing_edge {u v : ℕ} (huv : u ≠ v) (l : List ℕ)
    (he : undirected u v ∈ cycleEdges l) :
    ∃ mid : List ℕ, (v :: (mid ++ [u])).Perm l ∧
      (cycleEdges (v :: (mid ++ [u]))).Perm (cycleEdges l) := by
  have flip (x y : ℕ) (mid : List ℕ) :
      (y :: (mid.reverse ++ [x])) = (x :: (mid ++ [y])).reverse := by simp
  have of_oriented (x y : ℕ) (mid : List ℕ)
      (hp : (y :: (mid ++ [x])).Perm l)
      (hs : (cycleEdges (y :: (mid ++ [x]))).Perm (cycleEdges l))
      (heq : undirected u v = undirected x y) :
      ∃ mid : List ℕ, (v :: (mid ++ [u])).Perm l ∧
        (cycleEdges (v :: (mid ++ [u]))).Perm (cycleEdges l) := by
    rcases undirected_eq_iff.mp heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨mid,hp,hs⟩
    · refine ⟨mid.reverse, ?_, ?_⟩ <;> rw [flip]
      · exact (List.reverse_perm _).trans hp
      · exact (cycleEdges_reverse _).trans hs
  cases l with
  | nil => simp [cycleEdges] at he
  | cons a l =>
    rw [cycleEdges_chain] at he
    rcases chain_edge_position a a l (undirected u v) he with
      ⟨p,x,y,q,hs,heq⟩ | ⟨p,x,hs,heq⟩
    · have hrot : (a::l).rotate (p ++ [x]).length = y :: ((q ++ p) ++ [x]) := by
        have hr := rotate_at_append (p ++ [x]) (y::q)
        simpa [List.append_assoc, ← hs] using hr
      apply of_oriented x y (q ++ p) _ _ heq
      · rw [← hrot]
        exact List.rotate_perm _ _
      · rw [← hrot]
        exact cycleEdges_rotate _ _
    · cases p with
      | nil =>
        change a :: l = [x] at hs
        have hax := (List.cons.inj hs).1
        subst x
        rcases undirected_eq_iff.mp heq with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;>
          exact (huv (h1.trans h2.symm)).elim
      | cons z q =>
        change a :: l = z :: (q ++ [x]) at hs
        have hza := (List.cons.inj hs).1
        subst z
        apply of_oriented x a q _ _ heq
        · rw [← hs]
        · rw [← hs]


end WidthThreeSplice

namespace WidthThreeSplice

theorem cycleEdges_shift (n : ℕ) (l : List ℕ) :
    cycleEdges (l.map (n + ·)) = (cycleEdges l).map (shift n) := by
  cases l with
  | nil => rfl
  | cons a l =>
    simp only [List.map_cons, cycleEdges_chain]
    exact chain_shift n a a l

/-- Extend the simple Hamilton cycle and retain exact strip-edge multiplicities.
The edge list of the other old cycles can be passed unchanged. -/
theorem graft_decomposition {n : ℕ} (hn : 3 ≤ n) (p : Piece) (h : List ℕ) (rest : List Edge)
    (hnd : h.Nodup) (hlen : h.length = n)
    (hbound : ∀ v ∈ h, 3 ≤ v ∧ v ≤ n + 2)
    (hboundary : (n, n + 2) ∈ cycleEdges h)
    (hcover : (cycleEdges h ++ rest).Perm (stripEdges n)) :
    ∃ h' : List ℕ,
      h'.Nodup ∧ h'.length = n+p.span ∧
      (∀ v ∈ h', 3 ≤ v ∧ v ≤ n+p.span+2) ∧
      (n+p.span, n+p.span+2) ∈ cycleEdges h' ∧
      ((cycleEdges h' ++ rest) ++
        (p.cycles.map (List.map (n + ·))).flatMap cycleEdges).Perm (stripEdges (n+p.span)) := by
  have hu : undirected n (n+2) = (n,n+2) := by
    simp [undirected, min_eq_left (by omega : n ≤ n+2), max_eq_right (by omega : n ≤ n+2)]
  obtain ⟨mid, hv, he⟩ := orient_closing_edge (by omega : n ≠ n+2) h (hu ▸ hboundary)
  have hn' := hv.nodup_iff.mpr hnd
  have hl' := hv.length_eq.trans hlen
  have hb' : ∀ v ∈ mid, 3 ≤ v ∧ v ≤ n + 2 := by
    intro v hv'
    apply hbound v (hv.mem_iff.mp ?_)
    exact List.mem_cons_of_mem _ (List.mem_append_left _ hv')
  obtain ⟨h', hd, hl, hb, hnext, hpath⟩ := graft_piece hn p mid hn' hl' hb'
  refine ⟨h', hd, hl, hb, hnext, ?_⟩
  let oldChain := chain (n+2) mid n
  let e := (n,n+2)
  have hc' : (e :: (oldChain ++ rest)).Perm (stripEdges n) := by
    have he' : cycleEdges ((n+2) :: (mid ++ [n])) = oldChain ++ [e] := by
      rw [cycleEdges_chain]
      change chain (n+2) (mid ++ n::[]) (n+2) = _
      rw [chain_append]
      simp [chain, oldChain, hu, e]
    rw [he'] at he
    have hp : (e :: (oldChain ++ rest)).Perm ((oldChain ++ [e]) ++ rest) := by
      rw [List.append_assoc]
      exact List.perm_middle.symm
    exact hp.trans ((he.append_right rest).trans hcover)
  have hm : e ∈ stripEdges n := hc'.mem_iff.mp (List.mem_cons_self)
  have hcErase : (oldChain ++ rest).Perm ((stripEdges n).erase e) :=
    (hc'.trans (List.perm_cons_erase hm)).cons_inv
  have localEdges : ((pathEdges p.path).map (shift n) ++
      (p.cycles.map (List.map (n + ·))).flatMap cycleEdges).Perm
        ((replacementEdges p.span).map (shift n)) := by
    rw [List.flatMap_map]
    simp only [cycleEdges_shift, ← List.map_flatMap, ← List.map_append]
    exact ((piece_valid p).2.2.2.2.2.2.2.2.2.2).map (shift n)
  rw [hpath]
  simp only [List.append_assoc]
  have moveRest : (((pathEdges p.path).map (shift n)) ++ rest).Perm
      (rest ++ (pathEdges p.path).map (shift n)) := List.perm_append_comm
  have commute := (moveRest.append_right
      ((p.cycles.map (List.map (n + ·))).flatMap cycleEdges)).append_left oldChain
  simp only [List.append_assoc] at commute
  refine commute.trans ?_
  rw [← List.append_assoc oldChain]
  exact (hcErase.append localEdges).trans (splice_edge_permutation (by omega) _)


end WidthThreeSplice

namespace WidthThreeSplice

/-- Joining the two opposite paths in a Q concatenation forms a simple
cycle if their interiors are disjoint. The edge formula is exact. -/
theorem join_opposite_paths {a b : ℕ} {left right : List ℕ}
    (hp : (a :: (left ++ [b])).Nodup) (hq : (b :: (right ++ [a])).Nodup)
    (hdisj : ∀ v ∈ left, v ∉ right) :
    ∃ c : List ℕ, c.Nodup ∧
      c.length = left.length + right.length + 2 ∧
      (∀ v, v ∈ c ↔ v = a ∨ v = b ∨ v ∈ left ∨ v ∈ right) ∧
      cycleEdges c = chain a left b ++ chain b right a := by
  refine ⟨(a :: (left ++ [b])) ++ right, ?_, by simp; omega, ?_, ?_⟩
  · rw [List.nodup_append]
    have hrseg : (b :: right).Nodup := by
      have hq' : ((b :: right) ++ [a]).Nodup := hq
      exact (List.nodup_append.mp hq').1
    refine ⟨hp, (List.nodup_cons.mp hrseg).2, ?_⟩
    intro x hx y hy he
    subst y
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | hx | rfl
    · have hrall : ((b :: right) ++ [x]).Nodup := hq
      have hn := (List.nodup_append.mp hrall).2.2 x (List.mem_cons_of_mem b hy) x (by simp)
      exact hn rfl
    · exact hdisj x hx hy
    · exact (List.nodup_cons.mp hrseg).1 hy
  · intro v
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    tauto
  · change cycleEdges (a :: ((left ++ [b]) ++ right)) = _
    rw [cycleEdges_chain, List.append_assoc]
    exact chain_append a b a left right

/-- The edge formula when the two fragments of a P piece extend the two
ends of an old path. -/
theorem prepend_append_path (u a b v : ℕ) (l mid r : List ℕ) :
    chain u (l ++ a :: (mid ++ b :: r)) v =
      chain u l a ++ chain a mid b ++ chain b r v := by
  rw [chain_append, chain_append, List.append_assoc]


end WidthThreeSplice

namespace WidthThreeSplice

def endEdges (n : ℕ) : List Edge := [(n,n+1),(n+1,n+2)]
def lEdges (n : ℕ) : List Edge := stripEdges n ++ endEdges n

/-- All P and Q pieces replace exactly the two far edges of the old L strip.
The local certificate supplies those two edges at offsets 0, 1, and 2. -/
theorem local_append_edges (n y : ℕ) (last : List Edge) {replacement : List Edge}
    (h : (endEdges 0 ++ replacement).Perm (stripEdges y ++ last)) :
    (lEdges n ++ replacement.map (shift n)).Perm
      (stripEdges (n+y) ++ last.map (shift n)) := by
  have hshift : (endEdges 0).map (shift n) = endEdges n := by simp [endEdges,shift]
  have hf := h.map (shift n)
  simp only [List.map_append,hshift] at hf
  unfold lEdges
  rw [stripEdges_add, List.append_assoc, List.append_assoc]
  exact hf.append_left _

/-- A path joining the old A/B segments to two new endpoints may be written
with the shared vertices exactly once. This lemma exposes both disjointness
obligations used by each P piece. -/
theorem join_three_open_paths (u a b v : ℕ) (left mid right : List ℕ)
    (hL : (u :: left).Nodup) (hM : (a :: (mid ++ [b])).Nodup)
    (hR : (right ++ [v]).Nodup)
    (hLM : ∀ x ∈ u::left, x ∉ a::(mid ++ [b]))
    (hLR : ∀ x ∈ u::left, x ∉ right ++ [v])
    (hMR : ∀ x ∈ a::(mid ++ [b]), x ∉ right ++ [v]) :
    (u :: (left ++ a::(mid ++ b::(right ++ [v])))).Nodup ∧
      chain u (left ++ a::(mid ++ b::right)) v =
        chain u left a ++ chain a mid b ++ chain b right v := by
  refine ⟨?_, prepend_append_path u a b v left mid right⟩
  have hnd : (((u::left) ++ (a::(mid ++ [b]))) ++ (right ++ [v])).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨List.nodup_append.mpr ⟨hL,hM,?_⟩,hR,?_⟩
    · intro x hx y hy eq
      exact hLM x hx (eq ▸ hy)
    · intro x hx y hy eq
      rcases List.mem_append.mp hx with hx | hx
      · exact hLR x hx (eq ▸ hy)
      · exact hMR x hx (eq ▸ hy)
  simpa only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append] using hnd


end WidthThreeSplice

namespace WidthThreeSplice

/-- Extend an old strip path through two disjoint side fragments.
The side lists omit their endpoints on the old strip. -/
theorem extend_open_with_piece {n a b first last : ℕ} {l mid r : List ℕ}
    (ha : a ≤ 2) (hb : b ≤ 2)
    (hOld : ((n+a) :: (mid ++ [n+b])).Nodup)
    (hBound : ∀ x ∈ mid, x ≤ n+2)
    (hSide : ((first::l) ++ (r ++ [last])).Nodup)
    (hAbove : ∀ x ∈ (first::l) ++ (r ++ [last]), 3 ≤ x) :
    ∃ newMid : List ℕ,
      ((n+first) :: (newMid ++ [n+last])).Nodup ∧
      newMid.length = l.length+mid.length+r.length+2 ∧
      (∀ x, x ∈ newMid ↔ x ∈ l.map (n+·) ∨ x=n+a ∨
        x ∈ mid ∨ x=n+b ∨ x ∈ r.map (n+·)) ∧
      chain (n+first) newMid (n+last) =
        (chain first l a).map (shift n) ++ chain (n+a) mid (n+b) ++
        (chain b r last).map (shift n) := by
  let aff := fun x : ℕ => n+x
  let left := l.map aff
  let right := r.map aff
  have hShift : (((n+first)::left) ++ (right ++ [n+last])).Nodup := by
    have hP : ((first::l) ++ (r++[last])).Pairwise (· ≠ ·) := hSide
    have hS : (((first::l) ++ (r++[last])).map aff).Pairwise (· ≠ ·) :=
      List.pairwise_map.mpr (hP.imp (fun h eq => h (Nat.add_left_cancel eq)))
    change List.Pairwise (· ≠ ·) _
    simpa only [aff,left,right,List.map_append,List.map_cons,List.map_nil] using hS
  obtain ⟨hL,hR,hLR⟩ := List.nodup_append.mp hShift
  have hM : ∀ x ∈ (n+a)::(mid ++ [n+b]), x ≤ n+2 := by
    intro x hx
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | hx | rfl
    · omega
    · exact hBound _ hx
    · omega
  have hLbound : ∀ x ∈ (n+first)::left, n+3 ≤ x := by
    intro x hx
    have hx' : x ∈ (first::l).map aff := by simpa [left,aff] using hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx'
    have h := hAbove y (List.mem_append_left _ hy)
    dsimp [aff]
    omega
  have hRbound : ∀ x ∈ right ++ [n+last], n+3 ≤ x := by
    intro x hx
    have hx' : x ∈ (r ++ [last]).map aff := by simpa [right,aff] using hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx'
    have h := hAbove y (List.mem_append_right _ hy)
    dsimp [aff]
    omega
  have hLM : ∀ x ∈ (n+first)::left, x ∉ (n+a)::(mid ++ [n+b]) := by
    intro x h1 h2
    have h1' := hLbound x h1
    have h2' := hM x h2
    omega
  have hMR : ∀ x ∈ (n+a)::(mid ++ [n+b]), x ∉ right ++ [n+last] := by
    intro x h1 h2
    have h1' := hM x h1
    have h2' := hRbound x h2
    omega
  obtain ⟨hne,hedges⟩ := join_three_open_paths (n+first) (n+a) (n+b) (n+last)
    left mid right hL hOld hR hLM (fun x hx hy => hLR x hx x hy rfl) hMR
  refine ⟨left ++ (n+a) :: (mid ++ (n+b)::right), ?_, ?_, ?_, ?_⟩
  · simpa only [List.append_assoc,List.cons_append,List.nil_append] using hne
  · simp [left,right]
    omega
  · intro x
    simp [left,right,aff]
  · rw [hedges]
    rw [chain_shift,chain_shift]


end WidthThreeSplice

namespace WidthThreeSplice

private theorem perm_interleave {α : Type*} (a b c a' b' c' : List α) :
    ((a ++ a') ++ (b ++ b') ++ (c ++ c')).Perm
      ((a ++ b ++ c) ++ (a' ++ b' ++ c')) := by
  have hb : (a' ++ b).Perm (b ++ a') := List.perm_append_comm
  have hc : ((a' ++ b') ++ c).Perm (c ++ (a' ++ b')) := List.perm_append_comm
  have e1 := (hb.append_right (b' ++ c ++ c')).append_left a
  have e2 := (hc.append_right c').append_left (a ++ b)
  simp only [List.append_assoc] at e1 e2 ⊢
  exact e1.trans e2

private theorem side_left_move (a b c : List Edge) :
    (a ++ b ++ c).Perm (b ++ (a ++ c)) := by
  have h : (a ++ b).Perm (b ++ a) := List.perm_append_comm
  simpa only [List.append_assoc] using h.append_right c

/-- Glue the four oriented arms of a P piece to the two open paths of
the old L strip. No cycle reuses an edge and the entire expanded strip
has exactly the edges given by the new two paths plus the old and new
small cycles. The endpoint matching is allowed to swap either path. -/
theorem extend_P {n y s t u v : ℕ} {a b la ra lb rb : List ℕ}
    {old small : List (List ℕ)}
    (ha : (n::(a++[n+1])).Nodup)
    (hb : ((n+1)::(b++[n+2])).Nodup)
    (hboundA : ∀ x ∈ a, x ≤ n+2) (hboundB : ∀ x ∈ b, x ≤ n+2)
    (hA : ((s::la)++(ra++[t])).Nodup)
    (hB : ((u::lb)++(rb++[v])).Nodup)
    (haboveA : ∀ x ∈ (s::la)++(ra++[t]), 3 ≤ x)
    (haboveB : ∀ x ∈ (u::lb)++(rb++[v]), 3 ≤ x)
    (hOld : (chain n a (n+1) ++ chain (n+1) b (n+2) ++ old.flatMap cycleEdges).Perm
      (lEdges n))
    (hLocal : (endEdges 0 ++ ((chain s la 0 ++ chain 1 ra t) ++
        (chain u lb 1 ++ chain 2 rb v) ++ small.flatMap cycleEdges)).Perm (lEdges y)) :
    ∃ a' b' : List ℕ,
      ((n+s)::(a'++[n+t])).Nodup ∧ ((n+u)::(b'++[n+v])).Nodup ∧
      a'.length=la.length+a.length+ra.length+2 ∧ b'.length=lb.length+b.length+rb.length+2 ∧
      (∀ x, x ∈ a' ↔ x ∈ la.map (n+·) ∨ x=n ∨
        x ∈ a ∨ x=n+1 ∨ x ∈ ra.map (n+·)) ∧
      (∀ x, x ∈ b' ↔ x ∈ lb.map (n+·) ∨ x=n+1 ∨
        x ∈ b ∨ x=n+2 ∨ x ∈ rb.map (n+·)) ∧
      (chain (n+s) a' (n+t) ++ chain (n+u) b' (n+v) ++
        (old ++ small.map (List.map (n+·))).flatMap cycleEdges).Perm (lEdges (n+y)) := by
  have ha0 : ((n+0)::(a++[n+1])).Nodup := by simpa only [Nat.add_zero] using ha
  obtain ⟨a',ha',hLa,hmA,heA⟩ :=
    extend_open_with_piece (a := 0) (b := 1) (by omega) (by omega) ha0 hboundA hA haboveA
  obtain ⟨b',hb',hLb,hmB,heB⟩ :=
    extend_open_with_piece (a := 1) (b := 2) (by omega) (by omega) hb hboundB hB haboveB
  simp only [Nat.add_zero] at hmA heA
  refine ⟨a', b', ha',hb',hLa,hLb,hmA,hmB,?_⟩
  have cshift : (small.map (List.map (n+·))).flatMap cycleEdges =
      (small.flatMap cycleEdges).map (shift n) := by
    rw [List.flatMap_map]
    simp only [cycleEdges_shift, ← List.map_flatMap]
  rw [heA,heB,List.flatMap_append,cshift]
  refine (((side_left_move _ _ _).append (side_left_move _ _ _)).append_right _).trans ?_
  refine (perm_interleave _ _ _ _ _ _).trans ?_
  simp only [← List.map_append]
  refine (hOld.append_right _).trans ?_
  have hEnd : (endEdges y).map (shift n) = endEdges (n+y) := by
    simp [endEdges,shift,Nat.add_assoc]
  have hAll := local_append_edges n y (endEdges y) hLocal
  rwa [hEnd] at hAll


end WidthThreeSplice

namespace WidthThreeSplice

private theorem interleave_three {α : Type*} (a b c a' b' c' : List α) :
    ((a ++ a') ++ (b ++ b') ++ (c ++ c')).Perm
      ((a ++ b ++ c) ++ (a' ++ b' ++ c')) := by
  have hb : (a' ++ b).Perm (b ++ a') := List.perm_append_comm
  have hc : ((a' ++ b') ++ c).Perm (c ++ (a' ++ b')) := List.perm_append_comm
  have e1 := (hb.append_right (b' ++ c ++ c')).append_left a
  have e2 := (hc.append_right c').append_left (a ++ b)
  simp only [List.append_assoc] at e1 e2 ⊢
  exact e1.trans e2

/-- The Q seam closes both original L paths, and the combined family
has exactly the edges of the enlarged J strip. All path inputs are the
interior lists. The two local paths are oriented toward the original
left endpoints of the old paths. -/
theorem close_Q_edges {n y : ℕ} {a b u v : List ℕ} {old small : List (List ℕ)}
    (ha : (n :: (a ++ [n+1])).Nodup)
    (hb : ((n+1) :: (b ++ [n+2])).Nodup)
    (hu : (1 :: (u ++ [0])).Nodup) (hv : (2 :: (v ++ [1])).Nodup)
    (hoA : ∀ x ∈ a, x ≤ n+2) (hoB : ∀ x ∈ b, x ≤ n+2)
    (hlA : ∀ x ∈ u, 3 ≤ x) (hlB : ∀ x ∈ v, 3 ≤ x)
    (hOld : (chain n a (n+1) ++ chain (n+1) b (n+2) ++ old.flatMap cycleEdges).Perm
      (lEdges n))
    (he : (endEdges 0 ++ (chain 1 u 0 ++ chain 2 v 1 ++ small.flatMap cycleEdges)).Perm
      (stripEdges y)) :
    ∃ ca cb : List ℕ,
      ca.Nodup ∧ cb.Nodup ∧
      ca.length = a.length+u.length+2 ∧ cb.length = b.length+v.length+2 ∧
      (∀ x, x ∈ ca ↔ x=n ∨ x=n+1 ∨ x ∈ a ∨ x ∈ u.map (n+·)) ∧
      (∀ x, x ∈ cb ↔ x=n+1 ∨ x=n+2 ∨ x ∈ b ∨ x ∈ v.map (n+·)) ∧
      cycleEdges cb = chain (n+1) b (n+2) ++ (chain 2 v 1).map (shift n) ∧
      ((cycleEdges ca ++ cycleEdges cb) ++
        (old ++ (small.map (List.map (n+·)))).flatMap cycleEdges).Perm
        (stripEdges (n+y)) := by
  have shifted (s t : ℕ) (l : List ℕ) (hh : (s :: (l ++ [t])).Nodup) :
      ((n+s) :: ((l.map (n+·)) ++ [n+t])).Nodup := by
    change List.Pairwise (· ≠ ·) _
    simpa only [List.map_cons,List.map_append,List.map_singleton,List.map_nil] using (List.pairwise_map.mpr (hh.imp (fun h eq => h (Nat.add_left_cancel eq))) :
      ((s :: (l ++ [t])).map (n+·)).Nodup)
  have sep {o l : List ℕ} (ho : ∀ x ∈ o, x ≤ n+2) (hl : ∀ x ∈ l, 3 ≤ x) :
      ∀ x ∈ o, x ∉ l.map (n+·) := by
    intro x hx hxs
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hxs
    have h1 := ho (n+s) hx
    have h2 := hl s hs
    omega
  have hu' := shifted 1 0 u hu
  simp only [Nat.add_zero] at hu'
  obtain ⟨ca,hnA,hA,hmA,heA⟩ := join_opposite_paths ha hu' (sep hoA hlA)
  obtain ⟨cb,hnB,hB,hmB,heB⟩ := join_opposite_paths hb (shifted 2 1 v hv) (sep hoB hlB)
  have ea : chain (n+1) (u.map (n+·)) n = (chain 1 u 0).map (shift n) := by
    simpa using chain_shift n 1 0 u
  have eb : chain (n+2) (v.map (n+·)) (n+1) = (chain 2 v 1).map (shift n) :=
    chain_shift n 2 1 v
  refine ⟨ca,cb,hnA,hnB,by simpa using hA,by simpa using hB,hmA,hmB,?_,?_⟩
  · exact heB.trans (congrArg (_ ++ ·) eb)
  · rw [heA,heB,ea,eb,List.flatMap_append]
    have cshift : (small.map (List.map (n+·))).flatMap cycleEdges =
        (small.flatMap cycleEdges).map (shift n) := by
      rw [List.flatMap_map]
      simp only [cycleEdges_shift, ← List.map_flatMap]
    rw [cshift]
    refine (interleave_three _ _ _ _ _ _).trans ?_
    simp only [← List.map_append]
    refine (hOld.append_right _).trans ?_
    have hh := local_append_edges n y []
      (replacement := chain 1 u 0 ++ chain 2 v 1 ++ small.flatMap cycleEdges)
      (by simpa only [List.append_nil, List.append_assoc] using he)
    simpa only [List.append_assoc,List.map_nil,List.append_nil] using hh


end WidthThreeSplice

/-!
Arithmetic choices for Bryant, Horsley and Pettersson, Lemmas 82, 83 and 85.
The path-routing lemmas for the P and Q pieces are separate.
-/
namespace WidthThreeShortGap

def admissible (x y z : ℕ) : Prop := 0 < y ∨ 0 < z ∨ x % 2 = 1

/-- In each branch a P piece removes one 4, one 5, or two 3 cycles while
leaving an admissible triple. -/
theorem choose_counts {x y z : ℕ}
    (hweight : 6 ≤ 3*x + 4*y + 5*z) (h : admissible x y z) :
    (1 ≤ y ∧ admissible x (y-1) z) ∨
    (1 ≤ z ∧ admissible x y (z-1)) ∨
    (2 ≤ x ∧ admissible (x-2) y z) := by
  unfold admissible at *
  omega

theorem zero_deficit {n x y z : ℕ} (hn : 5 ≤ n)
    (hwt : 3*x + 4*y + 5*z = n+1) (ha : admissible x y z) :
    ∃ s x' y' z', s ∈ [4,5,6] ∧
      2 ≤ n-s ∧ 3*x'+4*y'+5*z' = n-s+1 ∧ admissible x' y' z' ∧
      ((s=4 ∧ x'=x ∧ y'+1=y ∧ z'=z) ∨
        (s=5 ∧ x'=x ∧ y'=y ∧ z'+1=z) ∨
        (s=6 ∧ x'+2=x ∧ y'=y ∧ z'=z)) := by
  rcases choose_counts (by omega : 6 ≤ 3*x+4*y+5*z) ha with ⟨hy,h⟩ | ⟨hz,h⟩ | ⟨hx,h⟩
  · refine ⟨4,x,y-1,z,by simp,?_,?_,h,Or.inl ⟨rfl,rfl,by omega,rfl⟩⟩ <;>
      unfold admissible at h <;> omega
  · refine ⟨5,x,y,z-1,by simp,?_,?_,h,Or.inr (Or.inl ⟨rfl,rfl,rfl,by omega⟩)⟩ <;>
      unfold admissible at h <;> omega
  · refine ⟨6,x-2,y,z,by simp,?_,?_,h,Or.inr (Or.inr ⟨rfl,by omega,rfl,rfl⟩)⟩ <;>
      unfold admissible at h <;> omega

theorem positive_deficit {n j x y z : ℕ} (hj : 1 ≤ j) (hn : 2+5*j ≤ n)
    (hwt : 3*x + 4*y + 5*z = n+1+j) (ha : admissible x y z) :
    ∃ s x' y' z', s ∈ [3,4,5] ∧
      2+5*(j-1) ≤ n-s ∧ 3*x'+4*y'+5*z' = n-s+1+(j-1) ∧ admissible x' y' z' ∧
      ((s=3 ∧ x'=x ∧ y'+1=y ∧ z'=z) ∨
        (s=4 ∧ x'=x ∧ y'=y ∧ z'+1=z) ∨
        (s=5 ∧ x'+2=x ∧ y'=y ∧ z'=z)) := by
  rcases choose_counts (by omega : 6 ≤ 3*x+4*y+5*z) ha with ⟨hy,h⟩ | ⟨hz,h⟩ | ⟨hx,h⟩
  · refine ⟨3,x,y-1,z,by simp,by omega,by omega,h,Or.inl ⟨rfl,rfl,by omega,rfl⟩⟩
  · refine ⟨4,x,y,z-1,by simp,by omega,by omega,h,Or.inr (Or.inl ⟨rfl,rfl,rfl,by omega⟩)⟩
  · refine ⟨5,x-2,y,z,by simp,by omega,by omega,h,Or.inr (Or.inr ⟨rfl,by omega,rfl,rfl⟩)⟩

theorem choose_Q {n j x y z : ℕ} (hn : 33 ≤ n) (hj : j ≤ 5)
    (hwt : 3*x+4*y+5*z = n+j) (hregular : y ≠ 0 ∨ z ≠ 0 ∨ x % 2 = 0) :
    ∃ s x' y' z', s ∈ [4,5,6] ∧
      2+5*j ≤ n-s ∧ 3*x'+4*y'+5*z' = n-s+1+j ∧ admissible x' y' z' ∧
      ((s=4 ∧ x'+1=x ∧ y'=y ∧ z'=z) ∨
        (s=5 ∧ x'=x ∧ y'+1=y ∧ z'=z) ∨
        (s=6 ∧ x'=x ∧ y'=y ∧ z'+1=z)) := by
  by_cases hx : 0 < x
  · refine ⟨4,x-1,y,z,by simp,by omega,by omega,?_,Or.inl ⟨rfl,by omega,rfl,rfl⟩⟩
    unfold admissible
    omega
  by_cases hy : 0 < y
  · refine ⟨5,x,y-1,z,by simp,by omega,by omega,?_,Or.inr (Or.inl ⟨rfl,rfl,by omega,rfl⟩)⟩
    unfold admissible
    omega
  · refine ⟨6,x,y,z-1,by simp,by omega,by omega,?_,Or.inr (Or.inr ⟨rfl,rfl,rfl,by omega⟩)⟩
    unfold admissible
    omega


end WidthThreeShortGap

namespace WidthThreeShortGap

abbrev Family := ℕ → ℕ → ℕ → ℕ → ℕ → Prop

def zeroTransition (s x y z x' y' z' : ℕ) : Prop :=
  (s=4 ∧ x'=x ∧ y'+1=y ∧ z'=z) ∨
  (s=5 ∧ x'=x ∧ y'=y ∧ z'+1=z) ∨
  (s=6 ∧ x'+2=x ∧ y'=y ∧ z'=z)

def positiveTransition (s x y z x' y' z' : ℕ) : Prop :=
  (s=3 ∧ x'=x ∧ y'+1=y ∧ z'=z) ∨
  (s=4 ∧ x'=x ∧ y'=y ∧ z'+1=z) ∨
  (s=5 ∧ x'+2=x ∧ y'=y ∧ z'=z)

def qTransition (s x y z x' y' z' : ℕ) : Prop :=
  (s=4 ∧ x'+1=x ∧ y'=y ∧ z'=z) ∨
  (s=5 ∧ x'=x ∧ y'+1=y ∧ z'=z) ∨
  (s=6 ∧ x'=x ∧ y'=y ∧ z'+1=z)

/-- Assemble the unrestricted L-strip induction from the three initial
certificates and the two kinds of checked P-piece gluing. -/
theorem generate_L (L : Family)
    (seed2 : L 2 0 1 0 0) (seed3 : L 3 0 0 1 0) (seed4 : L 4 0 0 0 1)
    (step0 : ∀ {n s x y z a b c}, 2 ≤ n → zeroTransition s x y z a b c →
      L n 0 a b c → L (n+s) 0 x y z)
    (step1 : ∀ {n j s x y z a b c}, 2 ≤ n → positiveTransition s x y z a b c →
      L n j a b c → L (n+s) (j+1) x y z)
    {n j x y z : ℕ} (hn : 2+5*j ≤ n)
    (hwt : 3*x+4*y+5*z=n+1+j) (ha : admissible x y z) :
    L n j x y z := by
  by_cases hj : j=0
  · subst j
    by_cases hn' : 5 ≤ n
    · obtain ⟨s,a,b,c,hs,hmin,hcount,ha',hshape⟩ :=
        zero_deficit hn' (by simpa using hwt) ha
      have hpos : 0 < s := by
        simp at hs
        omega
      have hns : n-s+s=n := by omega
      rw [← hns]
      exact step0 hmin hshape
        (generate_L L seed2 seed3 seed4 step0 step1 (n := n-s) (j := 0)
          (by simpa using hmin) (by simpa using hcount) ha')
    · have keys : (n=2 ∧ x=1 ∧ y=0 ∧ z=0) ∨
          (n=3 ∧ x=0 ∧ y=1 ∧ z=0) ∨
          (n=4 ∧ x=0 ∧ y=0 ∧ z=1) := by
        simp at hwt
        by_cases hx : x=0
        · by_cases hy : y=0
          · right; right; omega
          · right; left; omega
        · have hy : y=0 := by omega
          have hz : z=0 := by omega
          subst y z
          left
          omega
      rcases keys with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
      · exact seed2
      · exact seed3
      · exact seed4
  · obtain ⟨s,a,b,c,hs,hmin,hcount,ha',hshape⟩ :=
      positive_deficit (by omega) hn hwt ha
    have hpos : 0 < s := by
      simp at hs
      omega
    have hns : n-s+s=n := by omega
    have hjs : j-1+1=j := by omega
    rw [← hns, ← hjs]
    exact step1 (by omega) hshape
      (generate_L L seed2 seed3 seed4 step0 step1
        (n := n-s) (j := j-1) hmin hcount ha')
termination_by n
decreasing_by all_goals omega

/-- Close the regular short-gap case from the L family and the Q join. -/
theorem regular_short_gap (L J : Family)
    (coverL : ∀ {n j x y z}, 2+5*j ≤ n → 3*x+4*y+5*z=n+1+j →
      admissible x y z → L n j x y z)
    (stepQ : ∀ {n j s x y z a b c}, 3 ≤ n → qTransition s x y z a b c →
      L n j a b c → J (n+s) j x y z)
    {n j x y z : ℕ} (hn : 33 ≤ n) (hj : j ≤ 5)
    (hwt : 3*x+4*y+5*z=n+j)
    (hregular : y ≠ 0 ∨ z ≠ 0 ∨ x%2=0) : J n j x y z := by
  obtain ⟨s,a,b,c,hs,hmin,hcount,ha,hshape⟩ := choose_Q hn hj hwt hregular
  have hs' : s ≤ 6 := by
    simp at hs
    omega
  have hns : n-s+s=n := by omega
  rw [← hns]
  exact stepQ (by omega) hshape (coverL hmin hcount ha)


end WidthThreeShortGap

namespace WidthThreeSplice

def SeamFree (n : ℕ) (c : List ℕ) : Prop :=
  ∀ i < 3, i ∈ c → n+i ∉ c

def SquareInStrip (n : ℕ) (c : List ℕ) : Prop :=
  c.length = 4 ∧ c.Nodup ∧ (∀ v ∈ c, v ≤ n+2) ∧ SeamFree n c


def FourCertificate (n : ℕ) (h : List ℕ) (cs : List (List ℕ)) : Prop :=
  h.Nodup ∧ h.length = n ∧
  (∀ v ∈ h, 3 ≤ v ∧ v ≤ n+2) ∧ (n,n+2) ∈ cycleEdges h ∧
  cs.length = n/2 ∧ (∀ c ∈ cs, SquareInStrip n c) ∧
  (cycleEdges h ++ cs.flatMap cycleEdges).Perm (stripEdges n)

theorem four_grow {n : ℕ} (hn : 3 ≤ n) {h : List ℕ} {cs : List (List ℕ)}
    (old : FourCertificate n h cs) :
    ∃ h' cs', FourCertificate (n+6) h' cs' := by
  obtain ⟨hd,hl,hbound,hedge,hnum,hsq,hcover⟩ := old
  let p := Piece.threeFours
  obtain ⟨h',hd',hl',hb',he',hcover'⟩ :=
    graft_decomposition hn p h (cs.flatMap cycleEdges) hd hl hbound hedge hcover
  let new := p.cycles.map (List.map (n + ·))
  refine ⟨h', cs ++ new, hd', hl', hb', he', ?_, ?_, ?_⟩
  · have h3 : new.length = 3 := by rfl
    rw [List.length_append, hnum,h3]
    omega
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨hlen,hdup,hmax,_⟩ := hsq c hc
      refine ⟨hlen,hdup,fun v hv => Nat.le_trans (hmax v hv) (by omega),?_⟩
      intro i hi _ hmi
      have hu := hmax (n+6+i) hmi
      omega
    · rcases List.mem_map.mp hc with ⟨l,hl,rfl⟩
      have hloc : l.length = 4 ∧ l.Nodup ∧
          l.all (fun v => decide (v ≤ 8)) = true := by
        have ha : p.cycles.all (fun l => decide (l.length = 4 ∧ l.Nodup ∧
            l.all (fun v => decide (v ≤ 8)) = true)) = true := by decide
        exact of_decide_eq_true ((List.all_eq_true.mp ha) l hl)
      refine ⟨by simpa using hloc.1, ?_, ?_, ?_⟩
      · exact List.pairwise_map.mpr (hloc.2.1.imp (fun h he => h (Nat.add_left_cancel he)))
      · intro v hv
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
        have hum := of_decide_eq_true ((List.all_eq_true.mp hloc.2.2) u hu)
        omega
      · intro i hi hm
        obtain ⟨u,_,hu⟩ := List.mem_map.mp hm
        omega
  · rw [List.flatMap_append, ← List.append_assoc]
    exact hcover'

structure FourSeed where
  n : ℕ
  h : List ℕ
  cs : List (List ℕ)

def seedSquareCheck (n : ℕ) (c : List ℕ) : Bool :=
  decide (c.length = 4 ∧ c.Nodup) &&
  c.all (fun v => decide (v ≤ n+2)) &&
  [0,1,2].all (fun i => !(c.contains i && c.contains (n+i)))

def FourSeed.Pass (s : FourSeed) : Prop :=
  s.h.Nodup ∧ s.h.length = s.n ∧
  s.h.all (fun v => decide (3 ≤ v ∧ v ≤ s.n+2)) = true ∧
  (s.n,s.n+2) ∈ cycleEdges s.h ∧
  s.cs.length = s.n/2 ∧ s.cs.all (seedSquareCheck s.n) = true ∧
  (cycleEdges s.h ++ s.cs.flatMap cycleEdges).Perm (stripEdges s.n)

instance (s : FourSeed) : Decidable s.Pass := by
  unfold FourSeed.Pass
  infer_instance

theorem FourSeed.certificate {s : FourSeed} (p : s.Pass) : FourCertificate s.n s.h s.cs := by
  obtain ⟨hd,hl,hbounds,he,hnum,hs,hcover⟩ := p
  refine ⟨hd,hl,?_,he,hnum,?_,hcover⟩
  · intro v hv
    exact of_decide_eq_true ((List.all_eq_true.mp hbounds) v hv)
  · intro c hc
    have ha := (List.all_eq_true.mp hs) c hc
    unfold seedSquareCheck at ha
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
    obtain ⟨⟨⟨h4,hd'⟩,hm⟩,hn⟩ := ha
    refine ⟨h4,hd',fun v hv => of_decide_eq_true ((List.all_eq_true.mp hm) v hv),?_⟩
    intro i hi hin hbad
    have hsmall : i ∈ [0,1,2] := by
      simp
      omega
    have hz := (List.all_eq_true.mp hn) i hsmall
    simp [hin,hbad] at hz

def seed12 : FourSeed :=
  ⟨12,[14,11,13,10,8,5,7,4,3,6,9,12],
   [[1,2,3,0],[3,5,4,1],[4,6,5,2],[7,9,8,6],[8,11,10,7],[10,12,11,9]]⟩
def seed14 : FourSeed :=
  ⟨14,[16,13,15,12,10,8,5,7,4,3,6,9,11,14],
   [[1,2,3,0],[3,5,4,1],[4,6,5,2],[7,9,8,6],[8,11,10,7],[10,13,12,9],[12,14,13,11]]⟩
def seed16 : FourSeed :=
  ⟨16,[18,15,17,14,12,10,8,5,7,4,3,6,9,11,13,16],
   [[1,2,3,0],[3,5,4,1],[4,6,5,2],[7,9,8,6],[8,11,10,7],[10,13,12,9],[12,15,14,11],
    [14,16,15,13]]⟩

theorem all_fours {n : ℕ} (hn : 12 ≤ n) (he : n % 2 = 0) :
    ∃ h cs, FourCertificate n h cs := by
  by_cases hlarge : 18 ≤ n
  · obtain ⟨h,cs,hcert⟩ := all_fours (n := n-6) (by omega) (by omega)
    simpa [show n-6+6=n by omega] using four_grow (by omega : 3 ≤ n-6) hcert
  · have hr : n=12 ∨ n=14 ∨ n=16 := by omega
    rcases hr with rfl|rfl|rfl
    · exact ⟨_,_,FourSeed.certificate (s := seed12) (by decide)⟩
    · exact ⟨_,_,FourSeed.certificate (s := seed14) (by decide)⟩
    · exact ⟨_,_,FourSeed.certificate (s := seed16) (by decide)⟩
termination_by n
decreasing_by omega


end WidthThreeSplice

namespace WidthThreeRegistered

open Multiset

def small (x y z : ℕ) : Multiset ℕ :=
  replicate x 3 + replicate y 4 + replicate z 5

theorem small_sum (x y z : ℕ) : (small x y z).sum = 3*x+4*y+5*z := by
  simp [small, sum_add, sum_replicate, Nat.nsmul_eq_mul, Nat.mul_comm]

/-- Normalize the exact length assumptions of the registered H3. A
nonempty E supplies the marked cycle. For empty E, one requested small
cycle supplies the marked cycle, except the separately proved pure-four
family, which can also be covered without a marked cycle. -/
theorem designated_lengths {n x y z : ℕ} {E : Multiset ℕ}
    (hn : 18 ≤ n) (hc : E.card ≤ 1)
    (he : ∀ k ∈ E, 6 ≤ k ∧ k < n)
    (hs : (small x y z + E + replicate 1 n).sum = 3*n) :
    (E = 0 ∧ x = 0 ∧ z = 0 ∧ y = n/2) ∨
    ∃ k x' y' z', 3 ≤ k ∧ k ≤ n ∧
      3*x'+4*y'+5*z'+k=2*n ∧ small x y z + E = small x' y' z' + {k} := by
  have hsum : 3*x+4*y+5*z+E.sum=2*n := by
    simp [sum_add, small_sum] at hs
    omega
  by_cases hzero : E=0
  · subst E
    simp at hsum
    by_cases hx : 0 < x
    · refine Or.inr ⟨3,x-1,y,z,by omega,by omega,by omega,?_⟩
      conv_lhs => rw [show x = (x-1)+1 by omega]
      simp only [small, replicate_add, replicate_one, add_zero]
      ac_rfl
    by_cases hz : 0 < z
    · refine Or.inr ⟨5,x,y,z-1,by omega,by omega,by omega,?_⟩
      conv_lhs => rw [show z = (z-1)+1 by omega]
      simp only [small, replicate_add, replicate_one, add_zero]
      ac_rfl
    · exact Or.inl ⟨rfl,by omega,by omega,by omega⟩
  · have hc1 : E.card = 1 := by
      have hpos : E.card ≠ 0 := fun h => hzero (card_eq_zero.mp h)
      omega
    obtain ⟨k,rfl⟩ := card_eq_one.mp hc1
    have hk := he k (by simp)
    simp at hsum
    exact Or.inr ⟨k,x,y,z,by omega,by omega,hsum,rfl⟩


end WidthThreeRegistered

namespace WidthThreeSplice

theorem vertex_on_edge (a b : ℕ) (l : List ℕ) (v : ℕ)
    (hm : v ∈ a :: (l ++ [b])) :
    ∃ e ∈ chain a l b, v=e.1 ∨ v=e.2 := by
  have endpoints (u w : ℕ) : (u=(undirected u w).1 ∨ u=(undirected u w).2) ∧
      (w=(undirected u w).1 ∨ w=(undirected u w).2) := by
    rcases le_total u w with h | h
    · simp [undirected,min_eq_left h,max_eq_right h]
    · simp [undirected,min_eq_right h,max_eq_left h]
  induction l generalizing a with
  | nil =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨_,List.mem_cons_self, (endpoints _ _).1⟩
    · have he := List.mem_singleton.mp hm
      subst v
      exact ⟨_,List.mem_cons_self, (endpoints _ _).2⟩
  | cons x l ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨_,List.mem_cons_self, (endpoints _ _).1⟩
    · obtain ⟨e,he,hv⟩ := ih x hm
      exact ⟨e,List.mem_cons_of_mem _ he,hv⟩

theorem strip_edge_bounded (n : ℕ) {e : Edge} (hm : e ∈ stripEdges n) :
    e.1 ≤ n+2 ∧ e.2 ≤ n+2 := by
  obtain ⟨i,hi,hrow⟩ := List.mem_flatMap.mp hm
  have hh := List.mem_range.mp hi
  simp only [stripRow,List.mem_cons,List.not_mem_nil,or_false] at hrow
  rcases hrow with rfl | rfl | rfl <;> simp <;> omega

theorem covering_cycle_bounded (n : ℕ) (cs : List (List ℕ))
    (hcover : (cs.flatMap cycleEdges).Perm (stripEdges n)) :
    ∀ l ∈ cs, ∀ v ∈ l, v ≤ n+2 := by
  intro l hl v hv
  cases l with
  | nil => simp at hv
  | cons a tail =>
    obtain ⟨e,he,hv'⟩ := vertex_on_edge a a tail v
      (List.mem_append_left [a] hv)
    have hem : e ∈ cs.flatMap cycleEdges := by
      refine List.mem_flatMap.mpr ⟨a::tail,hl,?_⟩
      rwa [cycleEdges_chain]
    have hb := strip_edge_bounded n (hcover.mem_iff.mp hem)
    omega

/-- Unique edge coverage, in the precise filtered-list form used after
mapping the strip family into a simple graph. -/
theorem filter_exactly_one {A B : Type} [BEq B] [LawfulBEq B]
    (edges : A → List B) (family : List A) (e : B)
    (hn : (family.flatMap edges).Nodup) (hm : e ∈ family.flatMap edges) :
    (family.filter (fun c => (edges c).contains e)).length = 1 := by
  induction family with
  | nil => simp at hm
  | cons c cs ih =>
    rw [List.flatMap_cons] at hn hm
    have hN := List.nodup_append.mp hn
    by_cases hc : e ∈ edges c
    · have hnone : (cs.filter fun x => (edges x).contains e) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx h
        have he := List.mem_flatMap.mpr ⟨x,hx,List.contains_iff_mem.mp h⟩
        exact hN.2.2 e hc e he rfl
      have hc' : (edges c).contains e = true := List.contains_iff_mem.mpr hc
      simp only [List.filter_cons, hc', if_true, hnone, List.length_singleton]
    · have hm' := (List.mem_append.mp hm).resolve_left hc
      simpa [hc] using ih hN.2.1 hm'


end WidthThreeSplice

namespace WidthThreeSplice

abbrev ShortKey := ℕ × ℕ × ℕ × ℕ × ℕ

structure ShortRow where
  n : ℕ
  k : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  small : List (List ℕ)
  ham : List ℕ
  other : List ℕ

def ShortRow.key (r : ShortRow) : ShortKey := (r.n, r.k, r.x, r.y, r.z)

def noSeam (n : ℕ) (vs : List ℕ) : Bool :=
  [0, 1, 2].all (fun i => !(vs.contains i && vs.contains (n + i)))

def ShortRow.Local (r : ShortRow) : Prop :=
  r.ham.length = r.n ∧ r.other.length = r.k ∧
  (r.n, r.n + 2) ∈ cycleEdges r.ham ∧
  r.ham.all (fun v => decide (3 ≤ v)) = true ∧
  (r.ham :: r.other :: r.small).all
    (fun vs => (decide (3 ≤ vs.length ∧ vs.Nodup)) && noSeam r.n vs) = true

instance (r : ShortRow) : Decidable r.Local := by
  unfold ShortRow.Local
  infer_instance

def ShortRow.requiredSizes (r : ShortRow) : List ℕ :=
  List.replicate r.x 3 ++ List.replicate r.y 4 ++ List.replicate r.z 5

def ShortRow.edges (r : ShortRow) : List Edge :=
  (r.ham :: r.other :: r.small).flatMap cycleEdges

def ShortRow.Valid (r : ShortRow) : Prop :=
  r.Local ∧ (r.small.map List.length).Perm r.requiredSizes ∧ r.edges.Perm (stripEdges r.n)

def checkPerm {α : Type} [BEq α] : List α → List α → Bool
  | [], right => right.isEmpty
  | a::left, right => right.contains a && checkPerm left (right.erase a)

theorem perm_of_checkPerm {α : Type} [BEq α] [LawfulBEq α] {left right : List α}
    (h : checkPerm left right = true) : left.Perm right := by
  induction left generalizing right with
  | nil =>
    have hr : right = [] := by simpa [checkPerm] using h
    rw [hr]
  | cons a l ih =>
    have hh : a ∈ right ∧ checkPerm l (right.erase a) = true := by
      simpa [checkPerm] using h
    exact (List.Perm.cons a (ih hh.2)).trans (List.perm_cons_erase hh.1).symm

def ShortRow.check (r : ShortRow) : Bool :=
  decide r.Local &&
    checkPerm (r.small.map List.length) r.requiredSizes &&
    checkPerm r.edges (stripEdges r.n)

theorem ShortRow.ofCheck {r : ShortRow} (h : r.check = true) : r.Valid := by
  simp only [ShortRow.check, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1,perm_of_checkPerm h.1.2,perm_of_checkPerm h.2⟩

/-- Ordered key generation with z determined by the weight equation. -/
def shortKeys (lo hi : ℕ) : List ShortKey :=
  (List.range (hi + 1 - lo)).flatMap fun i =>
    let n := lo + i
    (List.range (n + 1)).flatMap fun k =>
      if 6 ≤ k ∧ n ≤ k + 5 then
        (List.range (2*n/3+1)).flatMap fun x =>
          (List.range ((2*n - (3*x + k))/4+1)).filterMap fun y =>
            let z := (2*n - (3*x + 4*y + k))/5
            if 3*x + 4*y + 5*z + k = 2*n then some (n,k,x,y,z) else none
      else []

theorem mem_shortKeys {lo hi n k x y z : ℕ} (hlo : lo ≤ n) (hhi : n ≤ hi)
    (hk : 6 ≤ k) (hle : k ≤ n) (hgap : n ≤ k + 5)
    (hwt : 3*x + 4*y + 5*z + k = 2*n) : (n,k,x,y,z) ∈ shortKeys lo hi := by
  unfold shortKeys
  apply List.mem_flatMap.mpr
  refine ⟨n-lo, List.mem_range.mpr (by omega), ?_⟩
  rw [show lo + (n-lo) = n by omega]
  apply List.mem_flatMap.mpr
  refine ⟨k, List.mem_range.mpr (by omega), ?_⟩
  rw [if_pos ⟨hk,hgap⟩]
  apply List.mem_flatMap.mpr
  refine ⟨x, List.mem_range.mpr (by omega), ?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨y, List.mem_range.mpr (by omega), ?_⟩
  have hz : (2*n - (3*x + 4*y + k))/5 = z := by omega
  simp [hz, hwt]


end WidthThreeSplice

namespace WidthThreeSplice.Base6_11
def rowChunk0 : List ShortRow := [
  ⟨6, 6, 2, 0, 0, [[1, 2, 3], [4, 5, 6]], [6, 3, 4, 7, 5, 8], [2, 4, 1, 0, 3, 5]⟩,
  ⟨7, 6, 0, 2, 0, [[1, 3, 2, 4], [4, 5, 7, 6]], [7, 4, 3, 5, 8, 6, 9], [2, 1, 0, 3, 6, 5]⟩,
  ⟨7, 6, 1, 0, 1, [[1, 3, 2, 5, 4], [5, 6, 7]], [7, 4, 3, 5, 8, 6, 9], [3, 0, 1, 2, 4, 6]⟩,
  ⟨7, 7, 1, 1, 0, [[1, 2, 3], [4, 5, 7, 6]], [7, 4, 3, 5, 8, 6, 9], [2, 4, 1, 0, 3, 6, 5]⟩,
  ⟨8, 6, 0, 0, 2, [[0, 1, 4, 2, 3], [4, 5, 6, 8, 7]], [8, 5, 3, 4, 6, 9, 7, 10], [2, 1, 3, 6, 7, 5]⟩,
  ⟨8, 6, 2, 1, 0, [[1, 2, 3], [2, 4, 5], [5, 6, 8, 7]], [8, 5, 3, 4, 6, 9, 7, 10], [3, 0, 1, 4, 7, 6]⟩,
  ⟨8, 7, 0, 1, 1, [[1, 3, 2, 4], [4, 5, 6, 8, 7]], [8, 5, 3, 4, 6, 9, 7, 10], [2, 1, 0, 3, 6, 7, 5]⟩,
  ⟨8, 7, 3, 0, 0, [[1, 2, 3], [2, 4, 5], [6, 7, 8]], [8, 5, 3, 4, 6, 9, 7, 10], [4, 1, 0, 3, 6, 5, 7]⟩,
  ⟨8, 8, 0, 2, 0, [[1, 3, 2, 4], [5, 6, 8, 7]], [8, 5, 3, 4, 6, 9, 7, 10], [3, 0, 1, 2, 5, 4, 7, 6]⟩,
  ⟨8, 8, 1, 0, 1, [[1, 2, 3], [4, 5, 6, 8, 7]], [8, 5, 3, 4, 6, 9, 7, 10], [2, 4, 1, 0, 3, 6, 7, 5]⟩,
  ⟨9, 6, 0, 3, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 9, 8]], [9, 6, 3, 4, 5, 7, 10, 8, 11], [4, 1, 3, 5, 8, 7]⟩,
  ⟨9, 6, 1, 1, 1, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 9, 8]], [9, 6, 4, 3, 5, 7, 10, 8, 11], [3, 1, 4, 7, 8, 6]⟩,
  ⟨9, 6, 4, 0, 0, [[0, 1, 3], [2, 3, 4], [5, 6, 7], [7, 8, 9]], [9, 6, 3, 5, 4, 7, 10, 8, 11], [5, 2, 1, 4, 6, 8]⟩,
  ⟨9, 7, 1, 2, 0, [[0, 1, 2, 3], [2, 4, 5], [6, 7, 9, 8]], [9, 6, 4, 3, 5, 7, 10, 8, 11], [4, 1, 3, 6, 5, 8, 7]⟩,
  ⟨9, 7, 2, 0, 1, [[1, 2, 3], [2, 4, 5], [5, 6, 7, 9, 8]], [9, 6, 4, 3, 5, 7, 10, 8, 11], [3, 0, 1, 4, 7, 8, 6]⟩,
  ⟨9, 8, 0, 0, 2, [[1, 3, 2, 5, 4], [5, 6, 7, 9, 8]], [9, 6, 4, 3, 5, 7, 10, 8, 11], [3, 0, 1, 2, 4, 7, 8, 6]⟩,
  ⟨9, 8, 2, 1, 0, [[1, 2, 3], [2, 4, 5], [6, 7, 9, 8]], [9, 6, 4, 3, 5, 7, 10, 8, 11], [4, 1, 0, 3, 6, 5, 8, 7]⟩,
  ⟨9, 9, 0, 1, 1, [[1, 3, 2, 4], [5, 6, 7, 9, 8]], [9, 6, 4, 3, 5, 7, 10, 8, 11], [3, 0, 1, 2, 5, 4, 7, 8, 6]⟩,
  ⟨9, 9, 3, 0, 0, [[0, 1, 3], [2, 4, 5], [6, 7, 8]], [9, 6, 4, 3, 5, 7, 10, 8, 11], [1, 2, 3, 6, 5, 8, 9, 7, 4]⟩,
  ⟨10, 6, 0, 1, 2, [[0, 1, 2, 3], [1, 3, 6, 5, 4], [6, 7, 8, 10, 9]], [10, 7, 5, 3, 4, 6, 8, 11, 9, 12], [4, 2, 5, 8, 9, 7]⟩,
  ⟨10, 6, 2, 2, 0, [[0, 1, 3], [1, 2, 3, 4], [5, 6, 7], [7, 8, 10, 9]], [10, 7, 4, 5, 3, 6, 8, 11, 9, 12], [5, 2, 4, 6, 9, 8]⟩,
  ⟨10, 6, 3, 0, 1, [[0, 1, 3], [1, 2, 4], [2, 3, 5], [6, 7, 8, 10, 9]], [10, 7, 5, 4, 3, 6, 8, 11, 9, 12], [4, 6, 5, 8, 9, 7]⟩,
  ⟨10, 7, 0, 2, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 10, 9]], [10, 7, 5, 4, 3, 6, 8, 11, 9, 12], [4, 1, 3, 5, 8, 9, 7]⟩,
  ⟨10, 7, 1, 0, 2, [[0, 1, 3], [2, 3, 6, 5, 4], [6, 7, 8, 10, 9]], [10, 7, 5, 3, 4, 6, 8, 11, 9, 12], [4, 1, 2, 5, 8, 9, 7]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk0_valid : rowChunk0.all ShortRow.check = true := by rfl

def rowChunk1 : List ShortRow := [
  ⟨10, 7, 3, 1, 0, [[0, 1, 3], [2, 3, 4], [5, 6, 7], [7, 8, 10, 9]], [10, 7, 4, 5, 3, 6, 8, 11, 9, 12], [5, 2, 1, 4, 6, 9, 8]⟩,
  ⟨10, 8, 0, 3, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [7, 8, 10, 9]], [10, 7, 5, 4, 3, 6, 8, 11, 9, 12], [5, 3, 1, 4, 7, 6, 9, 8]⟩,
  ⟨10, 8, 1, 1, 1, [[0, 1, 2, 3], [2, 4, 5], [6, 7, 8, 10, 9]], [10, 7, 5, 3, 4, 6, 8, 11, 9, 12], [4, 1, 3, 6, 5, 8, 9, 7]⟩,
  ⟨10, 8, 4, 0, 0, [[1, 3, 0], [4, 5, 2], [7, 9, 6], [9, 10, 8]], [12, 9, 11, 8, 5, 6, 3, 4, 7, 10], [2, 3, 5, 7, 8, 6, 4, 1]⟩,
  ⟨10, 9, 1, 2, 0, [[1, 2, 3], [2, 4, 6, 5], [7, 8, 10, 9]], [10, 7, 5, 4, 3, 6, 8, 11, 9, 12], [5, 3, 0, 1, 4, 7, 6, 9, 8]⟩,
  ⟨10, 9, 2, 0, 1, [[1, 2, 3], [2, 4, 5], [6, 7, 8, 10, 9]], [10, 7, 5, 3, 4, 6, 8, 11, 9, 12], [4, 1, 0, 3, 6, 5, 8, 9, 7]⟩,
  ⟨10, 10, 0, 0, 2, [[1, 3, 2, 5, 4], [6, 7, 8, 10, 9]], [10, 7, 5, 3, 4, 6, 8, 11, 9, 12], [4, 2, 1, 0, 3, 6, 5, 8, 9, 7]⟩,
  ⟨10, 10, 2, 1, 0, [[1, 2, 3], [4, 5, 6, 7], [8, 9, 10]], [10, 7, 5, 3, 4, 6, 8, 11, 9, 12], [6, 3, 0, 1, 4, 2, 5, 8, 7, 9]⟩,
  ⟨11, 6, 0, 4, 0, [[1, 2, 3, 0], [3, 5, 4, 1], [4, 6, 5, 2], [8, 9, 10, 7]], [13, 10, 12, 9, 6, 3, 4, 7, 5, 8, 11], [7, 9, 11, 10, 8, 6]⟩,
  ⟨11, 6, 1, 2, 1, [[0, 1, 3], [1, 2, 3, 4], [2, 4, 6, 5], [7, 8, 9, 11, 10]], [11, 8, 6, 3, 5, 4, 7, 9, 12, 10, 13], [5, 7, 6, 9, 10, 8]⟩,
  ⟨11, 6, 2, 0, 2, [[0, 1, 3], [1, 2, 4], [2, 3, 4, 6, 5], [7, 8, 9, 11, 10]], [11, 8, 6, 3, 5, 4, 7, 9, 12, 10, 13], [5, 7, 6, 9, 10, 8]⟩,
  ⟨11, 6, 4, 1, 0, [[0, 1, 3], [1, 2, 4], [2, 3, 5], [6, 7, 8, 9], [9, 10, 11]], [11, 8, 6, 3, 4, 5, 7, 9, 12, 10, 13], [7, 4, 6, 5, 8, 10]⟩,
  ⟨11, 7, 0, 0, 3, [[0, 1, 4, 2, 3], [1, 2, 5, 6, 3], [7, 8, 9, 11, 10]], [11, 8, 6, 4, 3, 5, 7, 9, 12, 10, 13], [5, 4, 7, 6, 9, 10, 8]⟩,
  ⟨11, 7, 1, 3, 0, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [8, 9, 11, 10]], [11, 8, 6, 4, 3, 5, 7, 9, 12, 10, 13], [6, 3, 1, 4, 7, 10, 9]⟩,
  ⟨11, 7, 2, 1, 1, [[0, 1, 3], [1, 2, 3, 4], [5, 6, 7], [7, 8, 9, 11, 10]], [11, 8, 6, 3, 5, 4, 7, 9, 12, 10, 13], [5, 2, 4, 6, 9, 10, 8]⟩,
  ⟨11, 7, 5, 0, 0, [[0, 1, 3], [1, 2, 4], [4, 5, 6], [7, 8, 9], [9, 10, 11]], [11, 8, 5, 3, 4, 7, 6, 9, 12, 10, 13], [7, 5, 2, 3, 6, 8, 10]⟩,
  ⟨11, 8, 0, 1, 2, [[0, 1, 2, 3], [1, 3, 5, 6, 4], [7, 8, 9, 11, 10]], [11, 8, 6, 3, 4, 5, 7, 9, 12, 10, 13], [5, 2, 4, 7, 6, 9, 10, 8]⟩,
  ⟨11, 8, 2, 2, 0, [[0, 1, 3], [1, 2, 4], [4, 5, 6, 7], [8, 9, 11, 10]], [11, 8, 6, 4, 3, 5, 7, 9, 12, 10, 13], [6, 3, 2, 5, 8, 7, 10, 9]⟩,
  ⟨11, 8, 3, 0, 1, [[0, 1, 3], [2, 3, 4], [5, 6, 7], [7, 8, 9, 11, 10]], [11, 8, 6, 3, 5, 4, 7, 9, 12, 10, 13], [5, 2, 1, 4, 6, 9, 10, 8]⟩,
  ⟨11, 9, 0, 2, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 11, 10]], [11, 8, 6, 3, 4, 5, 7, 9, 12, 10, 13], [5, 3, 1, 4, 7, 6, 9, 10, 8]⟩,
  ⟨11, 9, 1, 0, 2, [[0, 1, 3], [2, 3, 5, 6, 4], [7, 8, 9, 11, 10]], [11, 8, 6, 3, 4, 5, 7, 9, 12, 10, 13], [5, 2, 1, 4, 7, 6, 9, 10, 8]⟩,
  ⟨11, 9, 3, 1, 0, [[1, 3, 2, 4], [4, 5, 6], [7, 8, 9], [9, 10, 11]], [11, 8, 5, 3, 4, 7, 6, 9, 12, 10, 13], [7, 5, 2, 1, 0, 3, 6, 8, 10]⟩,
  ⟨11, 10, 0, 3, 0, [[1, 3, 2, 4], [4, 5, 6, 7], [8, 9, 11, 10]], [11, 8, 6, 4, 3, 5, 7, 9, 12, 10, 13], [6, 3, 0, 1, 2, 5, 8, 7, 10, 9]⟩,
  ⟨11, 10, 1, 1, 1, [[1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 11, 10]], [11, 8, 6, 3, 4, 5, 7, 9, 12, 10, 13], [5, 3, 0, 1, 4, 7, 6, 9, 10, 8]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk1_valid : rowChunk1.all ShortRow.check = true := by rfl

def rowChunk2 : List ShortRow := [
  ⟨11, 10, 4, 0, 0, [[1, 2, 3], [4, 5, 6], [7, 8, 9], [9, 10, 11]], [11, 8, 5, 3, 4, 7, 6, 9, 12, 10, 13], [7, 5, 2, 4, 1, 0, 3, 6, 8, 10]⟩,
  ⟨11, 11, 1, 2, 0, [[1, 2, 3], [4, 5, 6, 7], [8, 9, 11, 10]], [11, 8, 6, 4, 3, 5, 7, 9, 12, 10, 13], [6, 3, 0, 1, 4, 2, 5, 8, 7, 10, 9]⟩,
  ⟨11, 11, 2, 0, 1, [[1, 2, 3], [4, 5, 8, 7, 6], [9, 10, 11]], [11, 8, 6, 5, 3, 4, 7, 9, 12, 10, 13], [7, 5, 2, 4, 1, 0, 3, 6, 9, 8, 10]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk2_valid : rowChunk2.all ShortRow.check = true := by rfl

def shortTable : List ShortRow := rowChunk0 ++ rowChunk1 ++ rowChunk2

theorem shortTable_valid :
    shortTable.all ShortRow.check = true := by
  simp [shortTable, List.all_append, rowChunk0_valid, rowChunk1_valid, rowChunk2_valid]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem shortTable_exact_keys :
    shortTable.map ShortRow.key = shortKeys 6 11 := by rfl

theorem short_gap_base {n k x y z : ℕ} (hlo : 6 ≤ n) (hhi : n ≤ 11)
    (hk : 6 ≤ k) (hle : k ≤ n) (hgap : n ≤ k + 5)
    (hwt : 3*x + 4*y + 5*z + k = 2*n) :
    ∃ r : ShortRow, r.key = (n,k,x,y,z) ∧ r.Valid := by
  have hm := mem_shortKeys hlo hhi hk hle hgap hwt
  rw [← shortTable_exact_keys] at hm
  rcases List.mem_map.mp hm with ⟨r, hr, hkey⟩
  exact ⟨r, hkey, ShortRow.ofCheck ((List.all_eq_true.mp shortTable_valid) r hr)⟩


end WidthThreeSplice.Base6_11

namespace WidthThreeSplice.Base12_17
def rowChunk0 : List ShortRow := [
  ⟨12, 7, 0, 3, 1, [[0, 1, 2, 3], [1, 3, 6, 5, 4], [6, 7, 8, 9], [9, 10, 12, 11]], [12, 9, 7, 5, 3, 4, 6, 8, 10, 13, 11, 14], [7, 4, 2, 5, 8, 11, 10]⟩,
  ⟨12, 7, 1, 1, 2, [[0, 1, 2, 3], [1, 3, 6, 5, 4], [6, 7, 10, 9, 8], [10, 11, 12]], [12, 9, 6, 4, 3, 5, 7, 8, 10, 13, 11, 14], [8, 5, 2, 4, 7, 9, 11]⟩,
  ⟨12, 7, 3, 2, 0, [[0, 1, 3], [1, 2, 4], [2, 3, 5], [6, 7, 8, 9], [9, 10, 12, 11]], [12, 9, 7, 5, 4, 3, 6, 8, 10, 13, 11, 14], [7, 4, 6, 5, 8, 11, 10]⟩,
  ⟨12, 7, 4, 0, 1, [[0, 1, 3], [1, 2, 4], [2, 3, 5], [6, 7, 10, 9, 8], [10, 11, 12]], [12, 9, 6, 3, 4, 5, 7, 8, 10, 13, 11, 14], [8, 5, 6, 4, 7, 9, 11]⟩,
  ⟨12, 8, 0, 4, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 12, 11]], [12, 9, 7, 5, 4, 3, 6, 8, 10, 13, 11, 14], [7, 4, 1, 3, 5, 8, 11, 10]⟩,
  ⟨12, 8, 1, 2, 1, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [8, 9, 10, 12, 11]], [12, 9, 7, 5, 3, 4, 6, 8, 10, 13, 11, 14], [6, 3, 1, 4, 7, 10, 11, 9]⟩,
  ⟨12, 8, 2, 0, 2, [[0, 1, 3], [1, 2, 4], [4, 5, 8, 7, 6], [8, 9, 10, 12, 11]], [12, 9, 7, 4, 3, 5, 6, 8, 10, 13, 11, 14], [6, 3, 2, 5, 7, 10, 11, 9]⟩,
  ⟨12, 8, 4, 1, 0, [[0, 1, 3], [1, 2, 4], [4, 5, 6], [7, 8, 9], [9, 10, 12, 11]], [12, 9, 6, 7, 4, 3, 5, 8, 10, 13, 11, 14], [7, 5, 2, 3, 6, 8, 11, 10]⟩,
  ⟨12, 9, 0, 0, 3, [[0, 1, 4, 2, 3], [4, 5, 8, 7, 6], [8, 9, 10, 12, 11]], [12, 9, 7, 4, 3, 5, 6, 8, 10, 13, 11, 14], [6, 3, 1, 2, 5, 7, 10, 11, 9]⟩,
  ⟨12, 9, 1, 3, 0, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [9, 10, 12, 11]], [12, 9, 7, 5, 3, 4, 6, 8, 10, 13, 11, 14], [7, 4, 1, 3, 6, 9, 8, 11, 10]⟩,
  ⟨12, 9, 2, 1, 1, [[0, 1, 3], [1, 2, 4], [4, 5, 6, 7], [8, 9, 10, 12, 11]], [12, 9, 7, 5, 3, 4, 6, 8, 10, 13, 11, 14], [6, 3, 2, 5, 8, 7, 10, 11, 9]⟩,
  ⟨12, 9, 5, 0, 0, [[0, 1, 3], [1, 2, 4], [4, 5, 6], [7, 8, 9], [10, 11, 12]], [12, 9, 6, 7, 4, 3, 5, 8, 10, 13, 11, 14], [8, 6, 3, 2, 5, 7, 10, 9, 11]⟩,
  ⟨12, 10, 0, 1, 2, [[1, 3, 2, 4], [4, 5, 8, 7, 6], [8, 9, 10, 12, 11]], [12, 9, 7, 4, 3, 5, 6, 8, 10, 13, 11, 14], [6, 3, 0, 1, 2, 5, 7, 10, 11, 9]⟩,
  ⟨12, 10, 2, 2, 0, [[1, 3, 2, 4], [4, 5, 6], [7, 8, 9], [9, 10, 12, 11]], [12, 9, 6, 7, 4, 3, 5, 8, 10, 13, 11, 14], [7, 5, 2, 1, 0, 3, 6, 8, 11, 10]⟩,
  ⟨12, 10, 3, 0, 1, [[0, 1, 4, 2, 3], [4, 5, 6], [7, 8, 9], [10, 11, 12]], [12, 9, 6, 7, 4, 3, 5, 8, 10, 13, 11, 14], [8, 6, 3, 1, 2, 5, 7, 10, 9, 11]⟩,
  ⟨12, 11, 0, 2, 1, [[1, 3, 2, 4], [4, 5, 6, 7], [8, 9, 10, 12, 11]], [12, 9, 7, 5, 3, 4, 6, 8, 10, 13, 11, 14], [6, 3, 0, 1, 2, 5, 8, 7, 10, 11, 9]⟩,
  ⟨12, 11, 1, 0, 2, [[1, 2, 3], [4, 5, 8, 7, 6], [8, 9, 10, 12, 11]], [12, 9, 7, 4, 3, 5, 6, 8, 10, 13, 11, 14], [6, 3, 0, 1, 4, 2, 5, 7, 10, 11, 9]⟩,
  ⟨12, 11, 3, 1, 0, [[1, 2, 3], [4, 5, 6], [7, 8, 9], [9, 10, 12, 11]], [12, 9, 6, 7, 4, 3, 5, 8, 10, 13, 11, 14], [7, 5, 2, 4, 1, 0, 3, 6, 8, 11, 10]⟩,
  ⟨12, 12, 0, 3, 0, [[1, 3, 2, 4], [5, 6, 7, 8], [9, 10, 12, 11]], [12, 9, 7, 5, 3, 4, 6, 8, 10, 13, 11, 14], [7, 4, 5, 2, 1, 0, 3, 6, 9, 8, 11, 10]⟩,
  ⟨12, 12, 1, 1, 1, [[1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 12, 11]], [12, 9, 7, 5, 3, 4, 6, 8, 10, 13, 11, 14], [6, 3, 0, 1, 4, 2, 5, 8, 7, 10, 11, 9]⟩,
  ⟨12, 12, 4, 0, 0, [[1, 2, 3], [4, 5, 6], [7, 8, 9], [10, 11, 12]], [12, 9, 6, 7, 4, 3, 5, 8, 10, 13, 11, 14], [8, 6, 3, 0, 1, 4, 2, 5, 7, 10, 9, 11]⟩,
  ⟨13, 8, 0, 2, 2, [[0, 1, 2, 3], [1, 3, 6, 5, 4], [6, 7, 8, 9], [9, 10, 11, 13, 12]], [13, 10, 8, 6, 4, 3, 5, 7, 9, 11, 14, 12, 15], [7, 4, 2, 5, 8, 11, 12, 10]⟩,
  ⟨13, 8, 1, 0, 3, [[0, 1, 4, 2, 3], [1, 2, 5, 6, 3], [6, 7, 10, 9, 8], [11, 12, 13]], [13, 10, 8, 7, 5, 3, 4, 6, 9, 11, 14, 12, 15], [9, 7, 4, 5, 8, 11, 10, 12]⟩,
  ⟨13, 8, 2, 3, 0, [[0, 1, 3], [1, 2, 4], [2, 3, 6, 5], [6, 7, 8, 9], [10, 11, 13, 12]], [13, 10, 8, 6, 4, 3, 5, 7, 9, 11, 14, 12, 15], [8, 5, 4, 7, 10, 9, 12, 11]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk0_valid : rowChunk0.all ShortRow.check = true := by rfl

def rowChunk1 : List ShortRow := [
  ⟨13, 8, 3, 1, 1, [[0, 1, 3], [1, 2, 4], [2, 3, 5], [6, 7, 8, 9], [9, 10, 11, 13, 12]], [13, 10, 8, 6, 3, 4, 5, 7, 9, 11, 14, 12, 15], [7, 4, 6, 5, 8, 11, 12, 10]⟩,
  ⟨13, 8, 6, 0, 0, [[0, 1, 3], [1, 2, 4], [2, 3, 5], [6, 7, 8], [9, 10, 11], [11, 12, 13]], [13, 10, 7, 5, 4, 3, 6, 9, 8, 11, 14, 12, 15], [9, 7, 4, 6, 5, 8, 10, 12]⟩,
  ⟨13, 9, 0, 3, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11, 13, 12]], [13, 10, 8, 6, 3, 4, 5, 7, 9, 11, 14, 12, 15], [7, 4, 1, 3, 5, 8, 11, 12, 10]⟩,
  ⟨13, 9, 1, 1, 2, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 9, 8, 7], [9, 10, 11, 13, 12]], [13, 10, 8, 5, 3, 4, 6, 7, 9, 11, 14, 12, 15], [7, 4, 1, 3, 6, 8, 11, 12, 10]⟩,
  ⟨13, 9, 3, 2, 0, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7], [8, 9, 10], [10, 11, 13, 12]], [13, 10, 7, 8, 5, 3, 4, 6, 9, 11, 14, 12, 15], [8, 6, 3, 1, 4, 7, 9, 12, 11]⟩,
  ⟨13, 9, 4, 0, 1, [[0, 1, 3], [1, 2, 4], [4, 5, 6], [7, 8, 9], [9, 10, 11, 13, 12]], [13, 10, 8, 5, 3, 4, 7, 6, 9, 11, 14, 12, 15], [7, 5, 2, 3, 6, 8, 11, 12, 10]⟩,
  ⟨13, 10, 0, 4, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [10, 11, 13, 12]], [13, 10, 8, 6, 3, 4, 5, 7, 9, 11, 14, 12, 15], [8, 5, 3, 1, 4, 7, 10, 9, 12, 11]⟩,
  ⟨13, 10, 1, 2, 1, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [9, 10, 11, 13, 12]], [13, 10, 8, 6, 4, 3, 5, 7, 9, 11, 14, 12, 15], [7, 4, 1, 3, 6, 9, 8, 11, 12, 10]⟩,
  ⟨13, 10, 2, 0, 2, [[0, 1, 4, 2, 3], [4, 5, 6], [7, 8, 9], [9, 10, 11, 13, 12]], [13, 10, 8, 5, 3, 4, 7, 6, 9, 11, 14, 12, 15], [7, 5, 2, 1, 3, 6, 8, 11, 12, 10]⟩,
  ⟨13, 10, 4, 1, 0, [[0, 1, 3], [1, 2, 4], [4, 5, 6], [7, 8, 9], [10, 11, 13, 12]], [13, 10, 8, 5, 3, 4, 7, 6, 9, 11, 14, 12, 15], [8, 6, 3, 2, 5, 7, 10, 9, 12, 11]⟩,
  ⟨13, 11, 0, 0, 3, [[0, 1, 4, 2, 3], [4, 5, 8, 7, 6], [9, 10, 11, 13, 12]], [13, 10, 8, 6, 5, 3, 4, 7, 9, 11, 14, 12, 15], [7, 5, 2, 1, 3, 6, 9, 8, 11, 12, 10]⟩,
  ⟨13, 11, 1, 3, 0, [[0, 1, 2, 3], [2, 4, 5], [6, 7, 8, 9], [10, 11, 13, 12]], [13, 10, 8, 6, 4, 3, 5, 7, 9, 11, 14, 12, 15], [8, 5, 6, 3, 1, 4, 7, 10, 9, 12, 11]⟩,
  ⟨13, 11, 2, 1, 1, [[1, 3, 2, 4], [4, 5, 6], [7, 8, 9], [9, 10, 11, 13, 12]], [13, 10, 8, 5, 3, 4, 7, 6, 9, 11, 14, 12, 15], [7, 5, 2, 1, 0, 3, 6, 8, 11, 12, 10]⟩,
  ⟨13, 11, 5, 0, 0, [[1, 2, 3], [2, 4, 5], [5, 6, 7], [8, 9, 10], [11, 12, 13]], [13, 10, 7, 8, 5, 3, 4, 6, 9, 11, 14, 12, 15], [9, 7, 4, 1, 0, 3, 6, 8, 11, 10, 12]⟩,
  ⟨13, 12, 0, 1, 2, [[1, 3, 2, 4], [4, 5, 8, 7, 6], [9, 10, 11, 13, 12]], [13, 10, 8, 6, 5, 3, 4, 7, 9, 11, 14, 12, 15], [7, 5, 2, 1, 0, 3, 6, 9, 8, 11, 12, 10]⟩,
  ⟨13, 12, 2, 2, 0, [[1, 3, 2, 4], [4, 5, 6], [7, 8, 9], [10, 11, 13, 12]], [13, 10, 8, 5, 3, 4, 7, 6, 9, 11, 14, 12, 15], [8, 6, 3, 0, 1, 2, 5, 7, 10, 9, 12, 11]⟩,
  ⟨13, 12, 3, 0, 1, [[1, 2, 3], [4, 5, 6], [7, 8, 9], [9, 10, 11, 13, 12]], [13, 10, 8, 5, 3, 4, 7, 6, 9, 11, 14, 12, 15], [7, 5, 2, 4, 1, 0, 3, 6, 8, 11, 12, 10]⟩,
  ⟨13, 13, 0, 2, 1, [[1, 3, 2, 4], [5, 6, 7, 8], [9, 10, 11, 13, 12]], [13, 10, 8, 6, 4, 3, 5, 7, 9, 11, 14, 12, 15], [7, 4, 5, 2, 1, 0, 3, 6, 9, 8, 11, 12, 10]⟩,
  ⟨13, 13, 1, 0, 2, [[1, 2, 3], [4, 5, 8, 7, 6], [9, 10, 11, 13, 12]], [13, 10, 8, 6, 5, 3, 4, 7, 9, 11, 14, 12, 15], [7, 5, 2, 4, 1, 0, 3, 6, 9, 8, 11, 12, 10]⟩,
  ⟨13, 13, 3, 1, 0, [[1, 2, 3], [4, 5, 6], [7, 8, 9], [10, 11, 13, 12]], [13, 10, 8, 5, 3, 4, 7, 6, 9, 11, 14, 12, 15], [8, 6, 3, 0, 1, 4, 2, 5, 7, 10, 9, 12, 11]⟩,
  ⟨14, 9, 0, 1, 3, [[0, 1, 2, 3], [1, 3, 6, 5, 4], [6, 7, 10, 9, 8], [10, 11, 12, 14, 13]], [14, 11, 9, 6, 4, 3, 5, 7, 8, 10, 12, 15, 13, 16], [8, 5, 2, 4, 7, 9, 12, 13, 11]⟩,
  ⟨14, 9, 1, 4, 0, [[0, 1, 3], [1, 2, 3, 4], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 14, 13]], [14, 11, 9, 7, 4, 5, 3, 6, 8, 10, 12, 15, 13, 16], [9, 6, 7, 5, 8, 11, 10, 13, 12]⟩,
  ⟨14, 9, 2, 2, 1, [[0, 1, 3], [1, 2, 4], [2, 3, 6, 5], [6, 7, 8, 9], [10, 11, 12, 14, 13]], [14, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 15, 13, 16], [8, 5, 4, 7, 10, 9, 12, 13, 11]⟩,
  ⟨14, 9, 3, 0, 2, [[0, 1, 3], [1, 2, 4], [2, 3, 5], [6, 7, 10, 9, 8], [10, 11, 12, 14, 13]], [14, 11, 9, 6, 3, 4, 5, 7, 8, 10, 12, 15, 13, 16], [8, 5, 6, 4, 7, 9, 12, 13, 11]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk1_valid : rowChunk1.all ShortRow.check = true := by rfl

def rowChunk2 : List ShortRow := [
  ⟨14, 9, 5, 1, 0, [[0, 1, 3], [1, 2, 4], [2, 3, 5], [6, 7, 8], [9, 10, 11], [11, 12, 14, 13]], [14, 11, 8, 9, 6, 3, 4, 5, 7, 10, 12, 15, 13, 16], [9, 7, 4, 6, 5, 8, 10, 13, 12]⟩,
  ⟨14, 10, 0, 2, 2, [[0, 1, 2, 3], [1, 3, 6, 5, 4], [6, 7, 8, 9], [10, 11, 12, 14, 13]], [14, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 15, 13, 16], [8, 5, 2, 4, 7, 10, 9, 12, 13, 11]⟩,
  ⟨14, 10, 1, 0, 3, [[0, 1, 3], [2, 3, 6, 5, 4], [6, 7, 10, 9, 8], [10, 11, 12, 14, 13]], [14, 11, 9, 6, 4, 3, 5, 7, 8, 10, 12, 15, 13, 16], [8, 5, 2, 1, 4, 7, 9, 12, 13, 11]⟩,
  ⟨14, 10, 2, 3, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8], [9, 10, 11], [11, 12, 14, 13]], [14, 11, 8, 9, 6, 3, 4, 5, 7, 10, 12, 15, 13, 16], [9, 7, 4, 1, 3, 5, 8, 10, 13, 12]⟩,
  ⟨14, 10, 3, 1, 1, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7], [8, 9, 10], [10, 11, 12, 14, 13]], [14, 11, 9, 6, 4, 3, 5, 8, 7, 10, 12, 15, 13, 16], [8, 6, 3, 1, 4, 7, 9, 12, 13, 11]⟩,
  ⟨14, 10, 6, 0, 0, [[0, 1, 3], [1, 2, 4], [2, 3, 5], [6, 7, 8], [9, 10, 11], [12, 13, 14]], [14, 11, 8, 9, 6, 3, 4, 5, 7, 10, 12, 15, 13, 16], [10, 8, 5, 6, 4, 7, 9, 12, 11, 13]⟩,
  ⟨14, 11, 0, 3, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [10, 11, 12, 14, 13]], [14, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 15, 13, 16], [8, 5, 3, 1, 4, 7, 10, 9, 12, 13, 11]⟩,
  ⟨14, 11, 1, 1, 2, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 9, 8, 7], [10, 11, 12, 14, 13]], [14, 11, 9, 7, 6, 4, 3, 5, 8, 10, 12, 15, 13, 16], [8, 6, 3, 1, 4, 7, 10, 9, 12, 13, 11]⟩,
  ⟨14, 11, 3, 2, 0, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7], [8, 9, 10], [11, 12, 14, 13]], [14, 11, 9, 6, 4, 3, 5, 8, 7, 10, 12, 15, 13, 16], [9, 7, 4, 1, 3, 6, 8, 11, 10, 13, 12]⟩,
  ⟨14, 11, 4, 0, 1, [[0, 1, 3], [1, 2, 4], [4, 5, 6], [7, 8, 9], [10, 11, 12, 14, 13]], [14, 11, 9, 6, 7, 4, 3, 5, 8, 10, 12, 15, 13, 16], [8, 6, 3, 2, 5, 7, 10, 9, 12, 13, 11]⟩,
  ⟨14, 12, 0, 4, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 14, 13]], [14, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 15, 13, 16], [9, 6, 7, 4, 1, 3, 5, 8, 11, 10, 13, 12]⟩,
  ⟨14, 12, 1, 2, 1, [[0, 1, 2, 3], [2, 4, 5], [6, 7, 8, 9], [10, 11, 12, 14, 13]], [14, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 15, 13, 16], [8, 5, 6, 3, 1, 4, 7, 10, 9, 12, 13, 11]⟩,
  ⟨14, 12, 2, 0, 2, [[0, 1, 4, 2, 3], [4, 5, 6], [7, 8, 9], [10, 11, 12, 14, 13]], [14, 11, 9, 6, 7, 4, 3, 5, 8, 10, 12, 15, 13, 16], [8, 6, 3, 1, 2, 5, 7, 10, 9, 12, 13, 11]⟩,
  ⟨14, 12, 4, 1, 0, [[1, 2, 3], [2, 4, 5], [5, 6, 7], [8, 9, 10], [11, 12, 14, 13]], [14, 11, 9, 6, 4, 3, 5, 8, 7, 10, 12, 15, 13, 16], [9, 7, 4, 1, 0, 3, 6, 8, 11, 10, 13, 12]⟩,
  ⟨14, 13, 0, 0, 3, [[1, 3, 2, 5, 4], [5, 6, 9, 8, 7], [10, 11, 12, 14, 13]], [14, 11, 9, 7, 6, 4, 3, 5, 8, 10, 12, 15, 13, 16], [8, 6, 3, 0, 1, 2, 4, 7, 10, 9, 12, 13, 11]⟩,
  ⟨14, 13, 1, 3, 0, [[1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 14, 13]], [14, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 15, 13, 16], [9, 6, 7, 4, 1, 0, 3, 5, 8, 11, 10, 13, 12]⟩,
  ⟨14, 13, 2, 1, 1, [[1, 3, 2, 4], [4, 5, 6], [7, 8, 9], [10, 11, 12, 14, 13]], [14, 11, 9, 6, 7, 4, 3, 5, 8, 10, 12, 15, 13, 16], [8, 6, 3, 0, 1, 2, 5, 7, 10, 9, 12, 13, 11]⟩,
  ⟨14, 13, 5, 0, 0, [[1, 2, 3], [2, 4, 5], [6, 7, 8], [9, 10, 11], [12, 13, 14]], [14, 11, 8, 9, 6, 4, 3, 5, 7, 10, 12, 15, 13, 16], [10, 8, 5, 6, 3, 0, 1, 4, 7, 9, 12, 11, 13]⟩,
  ⟨14, 14, 0, 1, 2, [[1, 3, 2, 4], [5, 6, 9, 8, 7], [10, 11, 12, 14, 13]], [14, 11, 9, 7, 6, 4, 3, 5, 8, 10, 12, 15, 13, 16], [8, 6, 3, 0, 1, 2, 5, 4, 7, 10, 9, 12, 13, 11]⟩,
  ⟨14, 14, 2, 2, 0, [[1, 3, 2, 4], [5, 6, 7], [8, 9, 10], [11, 12, 14, 13]], [14, 11, 9, 6, 4, 3, 5, 8, 7, 10, 12, 15, 13, 16], [9, 7, 4, 5, 2, 1, 0, 3, 6, 8, 11, 10, 13, 12]⟩,
  ⟨14, 14, 3, 0, 1, [[1, 2, 3], [4, 5, 6], [7, 8, 9], [10, 11, 12, 14, 13]], [14, 11, 9, 6, 7, 4, 3, 5, 8, 10, 12, 15, 13, 16], [8, 6, 3, 0, 1, 4, 2, 5, 7, 10, 9, 12, 13, 11]⟩,
  ⟨15, 10, 0, 0, 4, [[0, 1, 4, 2, 3], [1, 2, 5, 6, 3], [6, 7, 10, 9, 8], [11, 12, 13, 15, 14]], [15, 12, 10, 8, 7, 5, 3, 4, 6, 9, 11, 13, 16, 14, 17], [9, 7, 4, 5, 8, 11, 10, 13, 14, 12]⟩,
  ⟨15, 10, 0, 5, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11, 12], [12, 13, 15, 14]], [15, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 16, 14, 17], [10, 7, 4, 1, 3, 5, 8, 11, 14, 13]⟩,
  ⟨15, 10, 1, 3, 1, [[0, 1, 3], [1, 2, 3, 4], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 15, 14]], [15, 12, 10, 8, 6, 3, 5, 4, 7, 9, 11, 13, 16, 14, 17], [9, 6, 7, 5, 8, 11, 10, 13, 14, 12]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk2_valid : rowChunk2.all ShortRow.check = true := by rfl

def rowChunk3 : List ShortRow := [
  ⟨15, 10, 2, 1, 2, [[0, 1, 2, 3], [1, 3, 6, 5, 4], [6, 7, 8], [9, 10, 11], [11, 12, 13, 15, 14]], [15, 12, 10, 7, 5, 3, 4, 6, 9, 8, 11, 13, 16, 14, 17], [9, 7, 4, 2, 5, 8, 10, 13, 14, 12]⟩,
  ⟨15, 10, 4, 2, 0, [[0, 1, 3], [1, 2, 4], [2, 3, 6, 5], [6, 7, 8], [9, 10, 11], [12, 13, 15, 14]], [15, 12, 10, 7, 5, 3, 4, 6, 9, 8, 11, 13, 16, 14, 17], [10, 8, 5, 4, 7, 9, 12, 11, 14, 13]⟩,
  ⟨15, 10, 5, 0, 1, [[0, 1, 3], [1, 2, 4], [2, 3, 5], [6, 7, 8], [9, 10, 11], [11, 12, 13, 15, 14]], [15, 12, 10, 7, 5, 4, 3, 6, 9, 8, 11, 13, 16, 14, 17], [9, 7, 4, 6, 5, 8, 10, 13, 14, 12]⟩,
  ⟨15, 11, 0, 1, 3, [[0, 1, 2, 3], [1, 3, 6, 5, 4], [6, 7, 10, 9, 8], [11, 12, 13, 15, 14]], [15, 12, 10, 8, 7, 5, 3, 4, 6, 9, 11, 13, 16, 14, 17], [9, 7, 4, 2, 5, 8, 11, 10, 13, 14, 12]⟩,
  ⟨15, 11, 1, 4, 0, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [8, 9, 10, 11], [12, 13, 15, 14]], [15, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 16, 14, 17], [10, 7, 4, 1, 3, 6, 9, 12, 11, 14, 13]⟩,
  ⟨15, 11, 2, 2, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8], [9, 10, 11], [11, 12, 13, 15, 14]], [15, 12, 10, 7, 5, 4, 3, 6, 9, 8, 11, 13, 16, 14, 17], [9, 7, 4, 1, 3, 5, 8, 10, 13, 14, 12]⟩,
  ⟨15, 11, 3, 0, 2, [[0, 1, 3], [2, 3, 6, 5, 4], [6, 7, 8], [9, 10, 11], [11, 12, 13, 15, 14]], [15, 12, 10, 7, 5, 3, 4, 6, 9, 8, 11, 13, 16, 14, 17], [9, 7, 4, 1, 2, 5, 8, 10, 13, 14, 12]⟩,
  ⟨15, 11, 5, 1, 0, [[0, 1, 3], [1, 2, 4], [2, 3, 5], [6, 7, 8], [9, 10, 11], [12, 13, 15, 14]], [15, 12, 10, 7, 5, 4, 3, 6, 9, 8, 11, 13, 16, 14, 17], [10, 8, 5, 6, 4, 7, 9, 12, 11, 14, 13]⟩,
  ⟨15, 12, 0, 2, 2, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 10, 9, 8], [11, 12, 13, 15, 14]], [15, 12, 10, 8, 7, 5, 4, 3, 6, 9, 11, 13, 16, 14, 17], [9, 7, 4, 1, 3, 5, 8, 11, 10, 13, 14, 12]⟩,
  ⟨15, 12, 1, 0, 3, [[0, 1, 3], [2, 3, 6, 5, 4], [6, 7, 10, 9, 8], [11, 12, 13, 15, 14]], [15, 12, 10, 8, 7, 5, 3, 4, 6, 9, 11, 13, 16, 14, 17], [9, 7, 4, 1, 2, 5, 8, 11, 10, 13, 14, 12]⟩,
  ⟨15, 12, 2, 3, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8], [9, 10, 11], [12, 13, 15, 14]], [15, 12, 10, 7, 5, 4, 3, 6, 9, 8, 11, 13, 16, 14, 17], [10, 8, 5, 3, 1, 4, 7, 9, 12, 11, 14, 13]⟩,
  ⟨15, 12, 3, 1, 1, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7], [8, 9, 10], [11, 12, 13, 15, 14]], [15, 12, 10, 7, 8, 5, 3, 4, 6, 9, 11, 13, 16, 14, 17], [9, 7, 4, 1, 3, 6, 8, 11, 10, 13, 14, 12]⟩,
  ⟨15, 12, 6, 0, 0, [[0, 1, 3], [2, 3, 4], [5, 6, 7], [7, 8, 9], [10, 11, 12], [13, 14, 15]], [15, 12, 9, 10, 7, 4, 5, 3, 6, 8, 11, 13, 16, 14, 17], [11, 9, 6, 4, 1, 2, 5, 8, 10, 13, 12, 14]⟩,
  ⟨15, 13, 0, 3, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 15, 14]], [15, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 16, 14, 17], [9, 6, 7, 4, 1, 3, 5, 8, 11, 10, 13, 14, 12]⟩,
  ⟨15, 13, 1, 1, 2, [[0, 1, 2, 3], [2, 4, 5], [6, 7, 10, 9, 8], [11, 12, 13, 15, 14]], [15, 12, 10, 8, 7, 5, 3, 4, 6, 9, 11, 13, 16, 14, 17], [9, 7, 4, 1, 3, 6, 5, 8, 11, 10, 13, 14, 12]⟩,
  ⟨15, 13, 3, 2, 0, [[0, 1, 2, 3], [2, 4, 5], [6, 7, 8], [9, 10, 11], [12, 13, 15, 14]], [15, 12, 10, 7, 5, 3, 4, 6, 9, 8, 11, 13, 16, 14, 17], [10, 8, 5, 6, 3, 1, 4, 7, 9, 12, 11, 14, 13]⟩,
  ⟨15, 13, 4, 0, 1, [[1, 2, 3], [2, 4, 5], [5, 6, 7], [8, 9, 10], [11, 12, 13, 15, 14]], [15, 12, 10, 7, 8, 5, 3, 4, 6, 9, 11, 13, 16, 14, 17], [9, 7, 4, 1, 0, 3, 6, 8, 11, 10, 13, 14, 12]⟩,
  ⟨15, 14, 0, 4, 0, [[1, 3, 2, 4], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 15, 14]], [15, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 16, 14, 17], [10, 7, 8, 5, 2, 1, 0, 3, 6, 9, 12, 11, 14, 13]⟩,
  ⟨15, 14, 1, 2, 1, [[1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 15, 14]], [15, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 16, 14, 17], [9, 6, 7, 4, 1, 0, 3, 5, 8, 11, 10, 13, 14, 12]⟩,
  ⟨15, 14, 2, 0, 2, [[1, 3, 2, 5, 4], [5, 6, 7], [8, 9, 10], [11, 12, 13, 15, 14]], [15, 12, 10, 7, 8, 5, 3, 4, 6, 9, 11, 13, 16, 14, 17], [9, 7, 4, 2, 1, 0, 3, 6, 8, 11, 10, 13, 14, 12]⟩,
  ⟨15, 14, 4, 1, 0, [[1, 2, 3], [2, 4, 5], [6, 7, 8], [9, 10, 11], [12, 13, 15, 14]], [15, 12, 10, 7, 5, 3, 4, 6, 9, 8, 11, 13, 16, 14, 17], [10, 8, 5, 6, 3, 0, 1, 4, 7, 9, 12, 11, 14, 13]⟩,
  ⟨15, 15, 0, 0, 3, [[1, 3, 2, 5, 4], [6, 7, 10, 9, 8], [11, 12, 13, 15, 14]], [15, 12, 10, 8, 7, 5, 3, 4, 6, 9, 11, 13, 16, 14, 17], [9, 7, 4, 2, 1, 0, 3, 6, 5, 8, 11, 10, 13, 14, 12]⟩,
  ⟨15, 15, 1, 3, 0, [[1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 15, 14]], [15, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 16, 14, 17], [10, 7, 8, 5, 2, 4, 1, 0, 3, 6, 9, 12, 11, 14, 13]⟩,
  ⟨15, 15, 2, 1, 1, [[1, 3, 2, 4], [5, 6, 7], [8, 9, 10], [11, 12, 13, 15, 14]], [15, 12, 10, 7, 8, 5, 3, 4, 6, 9, 11, 13, 16, 14, 17], [9, 7, 4, 5, 2, 1, 0, 3, 6, 8, 11, 10, 13, 14, 12]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk3_valid : rowChunk3.all ShortRow.check = true := by rfl

def rowChunk4 : List ShortRow := [
  ⟨15, 15, 5, 0, 0, [[0, 1, 3], [2, 4, 5], [12, 13, 14], [6, 7, 8], [9, 10, 11]], [15, 12, 10, 7, 5, 3, 4, 6, 9, 8, 11, 13, 16, 14, 17], [1, 2, 3, 6, 5, 8, 10, 13, 15, 14, 11, 12, 9, 7, 4]⟩,
  ⟨16, 11, 0, 4, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11, 12], [12, 13, 14, 16, 15]], [16, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 14, 17, 15, 18], [10, 7, 4, 1, 3, 5, 8, 11, 14, 15, 13]⟩,
  ⟨16, 11, 1, 2, 2, [[0, 1, 3], [1, 2, 3, 4], [2, 4, 6, 5], [7, 8, 11, 10, 9], [12, 13, 14, 16, 15]], [16, 13, 11, 9, 8, 6, 3, 5, 4, 7, 10, 12, 14, 17, 15, 18], [10, 8, 5, 7, 6, 9, 12, 11, 14, 15, 13]⟩,
  ⟨16, 11, 2, 0, 3, [[0, 1, 4, 2, 3], [1, 2, 5, 6, 3], [6, 7, 8], [9, 10, 11], [12, 13, 14, 16, 15]], [16, 13, 11, 8, 9, 6, 4, 3, 5, 7, 10, 12, 14, 17, 15, 18], [10, 8, 5, 4, 7, 9, 12, 11, 14, 15, 13]⟩,
  ⟨16, 11, 3, 3, 0, [[0, 1, 3], [1, 2, 3, 4], [2, 4, 6, 5], [7, 8, 9], [10, 11, 12], [13, 14, 16, 15]], [16, 13, 11, 8, 6, 3, 5, 4, 7, 10, 9, 12, 14, 17, 15, 18], [11, 9, 6, 7, 5, 8, 10, 13, 12, 15, 14]⟩,
  ⟨16, 11, 4, 1, 1, [[0, 1, 3], [1, 2, 4], [2, 3, 6, 5], [6, 7, 8], [9, 10, 11], [12, 13, 14, 16, 15]], [16, 13, 11, 8, 9, 6, 4, 3, 5, 7, 10, 12, 14, 17, 15, 18], [10, 8, 5, 4, 7, 9, 12, 11, 14, 15, 13]⟩,
  ⟨16, 11, 7, 0, 0, [[0, 1, 3], [1, 2, 4], [4, 5, 6], [7, 8, 9], [9, 10, 11], [12, 13, 14], [14, 15, 16]], [16, 13, 10, 8, 5, 3, 4, 7, 6, 9, 12, 11, 14, 17, 15, 18], [12, 10, 7, 5, 2, 3, 6, 8, 11, 13, 15]⟩,
  ⟨16, 12, 0, 0, 4, [[0, 1, 4, 2, 3], [1, 2, 5, 6, 3], [7, 8, 11, 10, 9], [12, 13, 14, 16, 15]], [16, 13, 11, 9, 8, 6, 4, 3, 5, 7, 10, 12, 14, 17, 15, 18], [10, 8, 5, 4, 7, 6, 9, 12, 11, 14, 15, 13]⟩,
  ⟨16, 12, 0, 5, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11, 12], [13, 14, 16, 15]], [16, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 14, 17, 15, 18], [11, 8, 5, 3, 1, 4, 7, 10, 13, 12, 15, 14]⟩,
  ⟨16, 12, 1, 3, 1, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [8, 9, 10, 11], [12, 13, 14, 16, 15]], [16, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 17, 15, 18], [10, 7, 4, 1, 3, 6, 9, 12, 11, 14, 15, 13]⟩,
  ⟨16, 12, 2, 1, 2, [[0, 1, 2, 3], [1, 3, 6, 5, 4], [6, 7, 8], [9, 10, 11], [12, 13, 14, 16, 15]], [16, 13, 11, 8, 9, 6, 4, 3, 5, 7, 10, 12, 14, 17, 15, 18], [10, 8, 5, 2, 4, 7, 9, 12, 11, 14, 15, 13]⟩,
  ⟨16, 12, 4, 2, 0, [[0, 1, 3], [1, 2, 3, 4], [5, 6, 7], [7, 8, 9], [10, 11, 12], [13, 14, 16, 15]], [16, 13, 11, 8, 6, 3, 5, 4, 7, 10, 9, 12, 14, 17, 15, 18], [11, 9, 6, 4, 2, 5, 8, 10, 13, 12, 15, 14]⟩,
  ⟨16, 12, 5, 0, 1, [[0, 1, 3], [1, 2, 4], [2, 3, 5], [6, 7, 8], [9, 10, 11], [12, 13, 14, 16, 15]], [16, 13, 11, 8, 9, 6, 3, 4, 5, 7, 10, 12, 14, 17, 15, 18], [10, 8, 5, 6, 4, 7, 9, 12, 11, 14, 15, 13]⟩,
  ⟨16, 13, 0, 1, 3, [[0, 1, 2, 3], [1, 3, 5, 6, 4], [7, 8, 11, 10, 9], [12, 13, 14, 16, 15]], [16, 13, 11, 9, 8, 6, 3, 4, 5, 7, 10, 12, 14, 17, 15, 18], [10, 8, 5, 2, 4, 7, 6, 9, 12, 11, 14, 15, 13]⟩,
  ⟨16, 13, 1, 4, 0, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 16, 15]], [16, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 17, 15, 18], [11, 8, 9, 6, 3, 1, 4, 7, 10, 13, 12, 15, 14]⟩,
  ⟨16, 13, 2, 2, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8], [9, 10, 11], [12, 13, 14, 16, 15]], [16, 13, 11, 8, 9, 6, 3, 4, 5, 7, 10, 12, 14, 17, 15, 18], [10, 8, 5, 3, 1, 4, 7, 9, 12, 11, 14, 15, 13]⟩,
  ⟨16, 13, 3, 0, 2, [[0, 1, 3], [2, 3, 6, 5, 4], [6, 7, 8], [9, 10, 11], [12, 13, 14, 16, 15]], [16, 13, 11, 8, 9, 6, 4, 3, 5, 7, 10, 12, 14, 17, 15, 18], [10, 8, 5, 2, 1, 4, 7, 9, 12, 11, 14, 15, 13]⟩,
  ⟨16, 13, 5, 1, 0, [[0, 1, 3], [2, 3, 4], [5, 6, 7], [7, 8, 9], [10, 11, 12], [13, 14, 16, 15]], [16, 13, 11, 8, 6, 3, 5, 4, 7, 10, 9, 12, 14, 17, 15, 18], [11, 9, 6, 4, 1, 2, 5, 8, 10, 13, 12, 15, 14]⟩,
  ⟨16, 14, 0, 2, 2, [[0, 1, 2, 3], [2, 4, 6, 5], [7, 8, 11, 10, 9], [12, 13, 14, 16, 15]], [16, 13, 11, 9, 8, 6, 3, 4, 5, 7, 10, 12, 14, 17, 15, 18], [10, 8, 5, 3, 1, 4, 7, 6, 9, 12, 11, 14, 15, 13]⟩,
  ⟨16, 14, 1, 0, 3, [[0, 1, 3], [2, 3, 5, 6, 4], [7, 8, 11, 10, 9], [12, 13, 14, 16, 15]], [16, 13, 11, 9, 8, 6, 3, 4, 5, 7, 10, 12, 14, 17, 15, 18], [10, 8, 5, 2, 1, 4, 7, 6, 9, 12, 11, 14, 15, 13]⟩,
  ⟨16, 14, 2, 3, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [7, 8, 9], [10, 11, 12], [13, 14, 16, 15]], [16, 13, 11, 8, 6, 3, 4, 5, 7, 10, 9, 12, 14, 17, 15, 18], [11, 9, 6, 7, 4, 1, 3, 5, 8, 10, 13, 12, 15, 14]⟩,
  ⟨16, 14, 3, 1, 1, [[0, 1, 2, 3], [2, 4, 5], [6, 7, 8], [9, 10, 11], [12, 13, 14, 16, 15]], [16, 13, 11, 8, 9, 6, 4, 3, 5, 7, 10, 12, 14, 17, 15, 18], [10, 8, 5, 6, 3, 1, 4, 7, 9, 12, 11, 14, 15, 13]⟩,
  ⟨16, 14, 6, 0, 0, [[1, 2, 3], [4, 5, 6], [7, 8, 9], [9, 10, 11], [12, 13, 14], [14, 15, 16]], [16, 13, 10, 8, 5, 3, 4, 7, 6, 9, 12, 11, 14, 17, 15, 18], [12, 10, 7, 5, 2, 4, 1, 0, 3, 6, 8, 11, 13, 15]⟩,
  ⟨16, 15, 0, 3, 1, [[1, 3, 2, 4], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14, 16, 15]], [16, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 17, 15, 18], [10, 7, 8, 5, 2, 1, 0, 3, 6, 9, 12, 11, 14, 15, 13]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk4_valid : rowChunk4.all ShortRow.check = true := by rfl

def rowChunk5 : List ShortRow := [
  ⟨16, 15, 1, 1, 2, [[1, 2, 3], [2, 4, 6, 5], [7, 8, 11, 10, 9], [12, 13, 14, 16, 15]], [16, 13, 11, 9, 8, 6, 3, 4, 5, 7, 10, 12, 14, 17, 15, 18], [10, 8, 5, 3, 0, 1, 4, 7, 6, 9, 12, 11, 14, 15, 13]⟩,
  ⟨16, 15, 3, 2, 0, [[1, 2, 3], [2, 4, 6, 5], [7, 8, 9], [10, 11, 12], [13, 14, 16, 15]], [16, 13, 11, 8, 6, 3, 4, 5, 7, 10, 9, 12, 14, 17, 15, 18], [11, 9, 6, 7, 4, 1, 0, 3, 5, 8, 10, 13, 12, 15, 14]⟩,
  ⟨16, 15, 4, 0, 1, [[1, 2, 3], [2, 4, 5], [6, 7, 8], [9, 10, 11], [12, 13, 14, 16, 15]], [16, 13, 11, 8, 9, 6, 4, 3, 5, 7, 10, 12, 14, 17, 15, 18], [10, 8, 5, 6, 3, 0, 1, 4, 7, 9, 12, 11, 14, 15, 13]⟩,
  ⟨16, 16, 0, 4, 0, [[1, 3, 2, 4], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 16, 15]], [16, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 17, 15, 18], [11, 8, 9, 6, 3, 0, 1, 2, 5, 4, 7, 10, 13, 12, 15, 14]⟩,
  ⟨16, 16, 1, 2, 1, [[1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14, 16, 15]], [16, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 17, 15, 18], [10, 7, 8, 5, 2, 4, 1, 0, 3, 6, 9, 12, 11, 14, 15, 13]⟩,
  ⟨16, 16, 2, 0, 2, [[1, 3, 2, 5, 4], [6, 7, 8], [9, 10, 11], [12, 13, 14, 16, 15]], [16, 13, 11, 8, 9, 6, 4, 3, 5, 7, 10, 12, 14, 17, 15, 18], [10, 8, 5, 6, 3, 0, 1, 2, 4, 7, 9, 12, 11, 14, 15, 13]⟩,
  ⟨16, 16, 4, 1, 0, [[1, 2, 3], [4, 5, 6, 7], [8, 9, 10], [11, 12, 13], [14, 15, 16]], [16, 13, 10, 11, 8, 6, 4, 3, 5, 7, 9, 12, 14, 17, 15, 18], [12, 10, 7, 8, 5, 2, 4, 1, 0, 3, 6, 9, 11, 14, 13, 15]⟩,
  ⟨17, 12, 0, 3, 2, [[0, 1, 2, 3], [1, 3, 6, 5, 4], [6, 7, 8, 9], [9, 10, 11, 12], [13, 14, 15, 17, 16]], [17, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 15, 18, 16, 19], [11, 8, 5, 2, 4, 7, 10, 13, 12, 15, 16, 14]⟩,
  ⟨17, 12, 1, 1, 3, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 9, 8, 7], [9, 10, 13, 12, 11], [13, 14, 15, 17, 16]], [17, 14, 12, 9, 7, 6, 4, 3, 5, 8, 10, 11, 13, 15, 18, 16, 19], [11, 8, 6, 3, 1, 4, 7, 10, 12, 15, 16, 14]⟩,
  ⟨17, 12, 2, 4, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11], [12, 13, 14], [14, 15, 17, 16]], [17, 14, 11, 12, 9, 7, 5, 4, 3, 6, 8, 10, 13, 15, 18, 16, 19], [12, 10, 7, 4, 1, 3, 5, 8, 11, 13, 16, 15]⟩,
  ⟨17, 12, 3, 2, 1, [[0, 1, 3], [1, 2, 3, 4], [2, 4, 6, 5], [7, 8, 9], [10, 11, 12], [13, 14, 15, 17, 16]], [17, 14, 12, 9, 10, 7, 4, 5, 3, 6, 8, 11, 13, 15, 18, 16, 19], [11, 9, 6, 7, 5, 8, 10, 13, 12, 15, 16, 14]⟩,
  ⟨17, 12, 4, 0, 2, [[0, 1, 3], [1, 2, 4], [2, 3, 4, 6, 5], [7, 8, 9], [10, 11, 12], [13, 14, 15, 17, 16]], [17, 14, 12, 9, 10, 7, 4, 5, 3, 6, 8, 11, 13, 15, 18, 16, 19], [11, 9, 6, 7, 5, 8, 10, 13, 12, 15, 16, 14]⟩,
  ⟨17, 12, 6, 1, 0, [[0, 1, 3], [1, 2, 4], [4, 5, 6], [7, 8, 9], [9, 10, 11], [12, 13, 14], [14, 15, 17, 16]], [17, 14, 11, 12, 9, 6, 7, 4, 3, 5, 8, 10, 13, 15, 18, 16, 19], [12, 10, 7, 5, 2, 3, 6, 8, 11, 13, 16, 15]⟩,
  ⟨17, 13, 0, 4, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11, 12], [13, 14, 15, 17, 16]], [17, 14, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 15, 18, 16, 19], [11, 8, 5, 3, 1, 4, 7, 10, 13, 12, 15, 16, 14]⟩,
  ⟨17, 13, 1, 2, 2, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [8, 9, 12, 11, 10], [13, 14, 15, 17, 16]], [17, 14, 12, 10, 9, 7, 5, 3, 4, 6, 8, 11, 13, 15, 18, 16, 19], [11, 9, 6, 3, 1, 4, 7, 10, 13, 12, 15, 16, 14]⟩,
  ⟨17, 13, 2, 0, 3, [[0, 1, 4, 2, 3], [1, 2, 5, 6, 3], [7, 8, 9], [10, 11, 12], [13, 14, 15, 17, 16]], [17, 14, 12, 9, 10, 7, 5, 3, 4, 6, 8, 11, 13, 15, 18, 16, 19], [11, 9, 6, 7, 4, 5, 8, 10, 13, 12, 15, 16, 14]⟩,
  ⟨17, 13, 3, 3, 0, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [8, 9, 10], [11, 12, 13], [14, 15, 17, 16]], [17, 14, 12, 9, 7, 5, 3, 4, 6, 8, 11, 10, 13, 15, 18, 16, 19], [12, 10, 7, 4, 1, 3, 6, 9, 11, 14, 13, 16, 15]⟩,
  ⟨17, 13, 4, 1, 1, [[0, 1, 3], [1, 2, 3, 4], [5, 6, 7], [7, 8, 9], [10, 11, 12], [13, 14, 15, 17, 16]], [17, 14, 12, 9, 10, 7, 4, 5, 3, 6, 8, 11, 13, 15, 18, 16, 19], [11, 9, 6, 4, 2, 5, 8, 10, 13, 12, 15, 16, 14]⟩,
  ⟨17, 13, 7, 0, 0, [[0, 1, 3], [1, 2, 4], [4, 5, 6], [7, 8, 9], [9, 10, 11], [12, 13, 14], [15, 16, 17]], [17, 14, 11, 12, 9, 6, 7, 4, 3, 5, 8, 10, 13, 15, 18, 16, 19], [13, 11, 8, 6, 3, 2, 5, 7, 10, 12, 15, 14, 16]⟩,
  ⟨17, 14, 0, 0, 4, [[0, 1, 4, 2, 3], [4, 5, 8, 7, 6], [8, 9, 12, 11, 10], [13, 14, 15, 17, 16]], [17, 14, 12, 10, 9, 7, 4, 3, 5, 6, 8, 11, 13, 15, 18, 16, 19], [11, 9, 6, 3, 1, 2, 5, 7, 10, 13, 12, 15, 16, 14]⟩,
  ⟨17, 14, 0, 5, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [10, 11, 12, 13], [14, 15, 17, 16]], [17, 14, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 15, 18, 16, 19], [12, 9, 10, 7, 4, 1, 3, 5, 8, 11, 14, 13, 16, 15]⟩,
  ⟨17, 14, 1, 3, 1, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 15, 17, 16]], [17, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 15, 18, 16, 19], [11, 8, 9, 6, 3, 1, 4, 7, 10, 13, 12, 15, 16, 14]⟩,
  ⟨17, 14, 2, 1, 2, [[0, 1, 2, 3], [1, 3, 5, 6, 4], [7, 8, 9], [10, 11, 12], [13, 14, 15, 17, 16]], [17, 14, 12, 9, 10, 7, 5, 4, 3, 6, 8, 11, 13, 15, 18, 16, 19], [11, 9, 6, 7, 4, 2, 5, 8, 10, 13, 12, 15, 16, 14]⟩,
  ⟨17, 14, 4, 2, 0, [[0, 1, 3], [1, 2, 4], [4, 5, 6, 7], [8, 9, 10], [11, 12, 13], [14, 15, 17, 16]], [17, 14, 12, 9, 7, 5, 3, 4, 6, 8, 11, 10, 13, 15, 18, 16, 19], [12, 10, 7, 8, 5, 2, 3, 6, 9, 11, 14, 13, 16, 15]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk5_valid : rowChunk5.all ShortRow.check = true := by rfl

def rowChunk6 : List ShortRow := [
  ⟨17, 14, 5, 0, 1, [[0, 1, 3], [2, 3, 4], [5, 6, 7], [7, 8, 9], [10, 11, 12], [13, 14, 15, 17, 16]], [17, 14, 12, 9, 10, 7, 4, 5, 3, 6, 8, 11, 13, 15, 18, 16, 19], [11, 9, 6, 4, 1, 2, 5, 8, 10, 13, 12, 15, 16, 14]⟩,
  ⟨17, 15, 0, 1, 3, [[1, 3, 2, 4], [4, 5, 8, 7, 6], [8, 9, 12, 11, 10], [13, 14, 15, 17, 16]], [17, 14, 12, 10, 9, 7, 4, 3, 5, 6, 8, 11, 13, 15, 18, 16, 19], [11, 9, 6, 3, 0, 1, 2, 5, 7, 10, 13, 12, 15, 16, 14]⟩,
  ⟨17, 15, 1, 4, 0, [[0, 1, 2, 3], [2, 4, 5], [6, 7, 8, 9], [10, 11, 12, 13], [14, 15, 17, 16]], [17, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 15, 18, 16, 19], [12, 9, 10, 7, 4, 1, 3, 6, 5, 8, 11, 14, 13, 16, 15]⟩,
  ⟨17, 15, 2, 2, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [7, 8, 9], [10, 11, 12], [13, 14, 15, 17, 16]], [17, 14, 12, 9, 10, 7, 5, 4, 3, 6, 8, 11, 13, 15, 18, 16, 19], [11, 9, 6, 7, 4, 1, 3, 5, 8, 10, 13, 12, 15, 16, 14]⟩,
  ⟨17, 15, 3, 0, 2, [[0, 1, 3], [2, 3, 5, 6, 4], [7, 8, 9], [10, 11, 12], [13, 14, 15, 17, 16]], [17, 14, 12, 9, 10, 7, 5, 4, 3, 6, 8, 11, 13, 15, 18, 16, 19], [11, 9, 6, 7, 4, 1, 2, 5, 8, 10, 13, 12, 15, 16, 14]⟩,
  ⟨17, 15, 5, 1, 0, [[1, 2, 3], [4, 5, 6], [7, 8, 9], [9, 10, 11], [12, 13, 14], [14, 15, 17, 16]], [17, 14, 11, 12, 9, 6, 7, 4, 3, 5, 8, 10, 13, 15, 18, 16, 19], [12, 10, 7, 5, 2, 4, 1, 0, 3, 6, 8, 11, 13, 16, 15]⟩,
  ⟨17, 16, 0, 2, 2, [[1, 3, 2, 4], [4, 5, 6, 7], [8, 9, 12, 11, 10], [13, 14, 15, 17, 16]], [17, 14, 12, 10, 9, 7, 5, 3, 4, 6, 8, 11, 13, 15, 18, 16, 19], [11, 9, 6, 3, 0, 1, 2, 5, 8, 7, 10, 13, 12, 15, 16, 14]⟩,
  ⟨17, 16, 1, 0, 3, [[1, 2, 3], [4, 5, 8, 7, 6], [8, 9, 12, 11, 10], [13, 14, 15, 17, 16]], [17, 14, 12, 10, 9, 7, 4, 3, 5, 6, 8, 11, 13, 15, 18, 16, 19], [11, 9, 6, 3, 0, 1, 4, 2, 5, 7, 10, 13, 12, 15, 16, 14]⟩,
  ⟨17, 16, 2, 3, 0, [[1, 3, 2, 4], [4, 5, 6, 7], [8, 9, 10], [11, 12, 13], [14, 15, 17, 16]], [17, 14, 12, 9, 7, 5, 3, 4, 6, 8, 11, 10, 13, 15, 18, 16, 19], [12, 10, 7, 8, 5, 2, 1, 0, 3, 6, 9, 11, 14, 13, 16, 15]⟩,
  ⟨17, 16, 3, 1, 1, [[1, 2, 3], [2, 4, 6, 5], [7, 8, 9], [10, 11, 12], [13, 14, 15, 17, 16]], [17, 14, 12, 9, 10, 7, 5, 4, 3, 6, 8, 11, 13, 15, 18, 16, 19], [11, 9, 6, 7, 4, 1, 0, 3, 5, 8, 10, 13, 12, 15, 16, 14]⟩,
  ⟨17, 16, 6, 0, 0, [[1, 2, 3], [4, 5, 6], [7, 8, 9], [9, 10, 11], [12, 13, 14], [15, 16, 17]], [17, 14, 11, 12, 9, 6, 7, 4, 3, 5, 8, 10, 13, 15, 18, 16, 19], [13, 11, 8, 6, 3, 0, 1, 4, 2, 5, 7, 10, 12, 15, 14, 16]⟩,
  ⟨17, 17, 0, 3, 1, [[1, 3, 2, 4], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 15, 17, 16]], [17, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 15, 18, 16, 19], [11, 8, 9, 6, 3, 0, 1, 2, 5, 4, 7, 10, 13, 12, 15, 16, 14]⟩,
  ⟨17, 17, 1, 1, 2, [[1, 2, 3], [4, 5, 6, 7], [8, 9, 12, 11, 10], [13, 14, 15, 17, 16]], [17, 14, 12, 10, 9, 7, 5, 3, 4, 6, 8, 11, 13, 15, 18, 16, 19], [11, 9, 6, 3, 0, 1, 4, 2, 5, 8, 7, 10, 13, 12, 15, 16, 14]⟩,
  ⟨17, 17, 3, 2, 0, [[1, 2, 3], [4, 5, 6, 7], [8, 9, 10], [11, 12, 13], [14, 15, 17, 16]], [17, 14, 12, 9, 7, 5, 3, 4, 6, 8, 11, 10, 13, 15, 18, 16, 19], [12, 10, 7, 8, 5, 2, 4, 1, 0, 3, 6, 9, 11, 14, 13, 16, 15]⟩,
  ⟨17, 17, 4, 0, 1, [[1, 2, 3], [4, 5, 8, 7, 6], [9, 10, 11], [12, 13, 14], [15, 16, 17]], [17, 14, 11, 12, 9, 7, 4, 3, 5, 6, 8, 10, 13, 15, 18, 16, 19], [13, 11, 8, 9, 6, 3, 0, 1, 4, 2, 5, 7, 10, 12, 15, 14, 16]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk6_valid : rowChunk6.all ShortRow.check = true := by rfl

def shortTable : List ShortRow := rowChunk0 ++ rowChunk1 ++ rowChunk2 ++ rowChunk3 ++ rowChunk4 ++ rowChunk5 ++ rowChunk6

theorem shortTable_valid :
    shortTable.all ShortRow.check = true := by
  simp [shortTable, List.all_append, rowChunk0_valid, rowChunk1_valid, rowChunk2_valid, rowChunk3_valid, rowChunk4_valid, rowChunk5_valid, rowChunk6_valid]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem shortTable_exact_keys :
    shortTable.map ShortRow.key = shortKeys 12 17 := by rfl

theorem short_gap_base {n k x y z : ℕ} (hlo : 12 ≤ n) (hhi : n ≤ 17)
    (hk : 6 ≤ k) (hle : k ≤ n) (hgap : n ≤ k + 5)
    (hwt : 3*x + 4*y + 5*z + k = 2*n) :
    ∃ r : ShortRow, r.key = (n,k,x,y,z) ∧ r.Valid := by
  have hm := mem_shortKeys hlo hhi hk hle hgap hwt
  rw [← shortTable_exact_keys] at hm
  rcases List.mem_map.mp hm with ⟨r, hr, hkey⟩
  exact ⟨r, hkey, ShortRow.ofCheck ((List.all_eq_true.mp shortTable_valid) r hr)⟩


end WidthThreeSplice.Base12_17

namespace WidthThreeSplice.Base18_19
def rowChunk0 : List ShortRow := [
  ⟨18, 13, 0, 2, 3, [[0, 1, 2, 3], [1, 3, 6, 5, 4], [6, 7, 8, 9], [9, 10, 13, 12, 11], [14, 15, 16, 18, 17]], [18, 15, 13, 11, 10, 8, 6, 4, 3, 5, 7, 9, 12, 14, 16, 19, 17, 20], [12, 10, 7, 4, 2, 5, 8, 11, 14, 13, 16, 17, 15]⟩,
  ⟨18, 13, 1, 0, 4, [[0, 1, 3], [2, 3, 6, 5, 4], [6, 7, 10, 9, 8], [10, 11, 14, 13, 12], [14, 15, 16, 18, 17]], [18, 15, 13, 10, 8, 7, 5, 3, 4, 6, 9, 11, 12, 14, 16, 19, 17, 20], [12, 9, 7, 4, 1, 2, 5, 8, 11, 13, 16, 17, 15]⟩,
  ⟨18, 13, 1, 5, 0, [[0, 1, 3], [1, 2, 3, 4], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 18, 17]], [18, 15, 13, 11, 9, 7, 4, 5, 3, 6, 8, 10, 12, 14, 16, 19, 17, 20], [13, 10, 11, 8, 5, 7, 6, 9, 12, 15, 14, 17, 16]⟩,
  ⟨18, 13, 2, 3, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11], [12, 13, 14], [14, 15, 16, 18, 17]], [18, 15, 13, 10, 8, 6, 3, 4, 5, 7, 9, 12, 11, 14, 16, 19, 17, 20], [12, 10, 7, 4, 1, 3, 5, 8, 11, 13, 16, 17, 15]⟩,
  ⟨18, 13, 3, 1, 2, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 9, 8, 7], [9, 10, 11], [12, 13, 14], [14, 15, 16, 18, 17]], [18, 15, 13, 10, 8, 5, 3, 4, 6, 7, 9, 12, 11, 14, 16, 19, 17, 20], [12, 10, 7, 4, 1, 3, 6, 8, 11, 13, 16, 17, 15]⟩,
  ⟨18, 13, 5, 2, 0, [[0, 1, 3], [1, 2, 4], [2, 3, 5], [6, 7, 8, 9], [9, 10, 11], [12, 13, 14], [15, 16, 18, 17]], [18, 15, 13, 10, 8, 6, 3, 4, 5, 7, 9, 12, 11, 14, 16, 19, 17, 20], [13, 11, 8, 5, 6, 4, 7, 10, 12, 15, 14, 17, 16]⟩,
  ⟨18, 13, 6, 0, 1, [[0, 1, 3], [1, 2, 4], [4, 5, 6], [7, 8, 9], [9, 10, 11], [12, 13, 14], [14, 15, 16, 18, 17]], [18, 15, 13, 10, 8, 5, 3, 4, 7, 6, 9, 12, 11, 14, 16, 19, 17, 20], [12, 10, 7, 5, 2, 3, 6, 8, 11, 13, 16, 17, 15]⟩,
  ⟨18, 14, 0, 3, 2, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 13, 12, 11], [14, 15, 16, 18, 17]], [18, 15, 13, 11, 10, 8, 6, 3, 4, 5, 7, 9, 12, 14, 16, 19, 17, 20], [12, 10, 7, 4, 1, 3, 5, 8, 11, 14, 13, 16, 17, 15]⟩,
  ⟨18, 14, 1, 1, 3, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 9, 8, 7], [9, 10, 13, 12, 11], [14, 15, 16, 18, 17]], [18, 15, 13, 11, 10, 8, 5, 3, 4, 6, 7, 9, 12, 14, 16, 19, 17, 20], [12, 10, 7, 4, 1, 3, 6, 8, 11, 14, 13, 16, 17, 15]⟩,
  ⟨18, 14, 2, 4, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11], [12, 13, 14], [15, 16, 18, 17]], [18, 15, 13, 10, 8, 6, 3, 4, 5, 7, 9, 12, 11, 14, 16, 19, 17, 20], [13, 11, 8, 5, 3, 1, 4, 7, 10, 12, 15, 14, 17, 16]⟩,
  ⟨18, 14, 3, 2, 1, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [8, 9, 10], [11, 12, 13], [14, 15, 16, 18, 17]], [18, 15, 13, 10, 11, 8, 6, 4, 3, 5, 7, 9, 12, 14, 16, 19, 17, 20], [12, 10, 7, 4, 1, 3, 6, 9, 11, 14, 13, 16, 17, 15]⟩,
  ⟨18, 14, 4, 0, 2, [[0, 1, 3], [1, 2, 4], [4, 5, 8, 7, 6], [8, 9, 10], [11, 12, 13], [14, 15, 16, 18, 17]], [18, 15, 13, 10, 11, 8, 6, 5, 3, 4, 7, 9, 12, 14, 16, 19, 17, 20], [12, 10, 7, 5, 2, 3, 6, 9, 11, 14, 13, 16, 17, 15]⟩,
  ⟨18, 14, 6, 1, 0, [[0, 1, 3], [1, 2, 4], [4, 5, 6], [7, 8, 9], [9, 10, 11], [12, 13, 14], [15, 16, 18, 17]], [18, 15, 13, 10, 8, 5, 3, 4, 7, 6, 9, 12, 11, 14, 16, 19, 17, 20], [13, 11, 8, 6, 3, 2, 5, 7, 10, 12, 15, 14, 17, 16]⟩,
  ⟨18, 15, 0, 4, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [10, 11, 12, 13], [14, 15, 16, 18, 17]], [18, 15, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 14, 16, 19, 17, 20], [12, 9, 10, 7, 4, 1, 3, 5, 8, 11, 14, 13, 16, 17, 15]⟩,
  ⟨18, 15, 1, 2, 2, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [9, 10, 13, 12, 11], [14, 15, 16, 18, 17]], [18, 15, 13, 11, 10, 8, 6, 4, 3, 5, 7, 9, 12, 14, 16, 19, 17, 20], [12, 10, 7, 4, 1, 3, 6, 9, 8, 11, 14, 13, 16, 17, 15]⟩,
  ⟨18, 15, 2, 0, 3, [[0, 1, 4, 2, 3], [4, 5, 8, 7, 6], [8, 9, 10], [11, 12, 13], [14, 15, 16, 18, 17]], [18, 15, 13, 10, 11, 8, 6, 5, 3, 4, 7, 9, 12, 14, 16, 19, 17, 20], [12, 10, 7, 5, 2, 1, 3, 6, 9, 11, 14, 13, 16, 17, 15]⟩,
  ⟨18, 15, 3, 3, 0, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [9, 10, 11], [12, 13, 14], [15, 16, 18, 17]], [18, 15, 13, 10, 8, 6, 4, 3, 5, 7, 9, 12, 11, 14, 16, 19, 17, 20], [13, 11, 8, 9, 6, 3, 1, 4, 7, 10, 12, 15, 14, 17, 16]⟩,
  ⟨18, 15, 4, 1, 1, [[0, 1, 3], [1, 2, 4], [4, 5, 6, 7], [8, 9, 10], [11, 12, 13], [14, 15, 16, 18, 17]], [18, 15, 13, 10, 11, 8, 6, 4, 3, 5, 7, 9, 12, 14, 16, 19, 17, 20], [12, 10, 7, 8, 5, 2, 3, 6, 9, 11, 14, 13, 16, 17, 15]⟩,
  ⟨18, 15, 7, 0, 0, [[0, 1, 3], [1, 2, 4], [4, 5, 6], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18]], [18, 15, 12, 13, 10, 8, 5, 3, 4, 7, 6, 9, 11, 14, 16, 19, 17, 20], [14, 12, 9, 10, 7, 5, 2, 3, 6, 8, 11, 13, 16, 15, 17]⟩,
  ⟨18, 16, 0, 0, 4, [[0, 1, 4, 2, 3], [4, 5, 8, 7, 6], [9, 10, 13, 12, 11], [14, 15, 16, 18, 17]], [18, 15, 13, 11, 10, 8, 6, 5, 3, 4, 7, 9, 12, 14, 16, 19, 17, 20], [12, 10, 7, 5, 2, 1, 3, 6, 9, 8, 11, 14, 13, 16, 17, 15]⟩,
  ⟨18, 16, 0, 5, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 18, 17]], [18, 15, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 14, 16, 19, 17, 20], [13, 10, 11, 8, 5, 3, 1, 4, 7, 6, 9, 12, 15, 14, 17, 16]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk0_valid : rowChunk0.all ShortRow.check = true := by rfl

def rowChunk1 : List ShortRow := [
  ⟨18, 16, 1, 3, 1, [[0, 1, 2, 3], [2, 4, 5], [6, 7, 8, 9], [10, 11, 12, 13], [14, 15, 16, 18, 17]], [18, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 16, 19, 17, 20], [12, 9, 10, 7, 4, 1, 3, 6, 5, 8, 11, 14, 13, 16, 17, 15]⟩,
  ⟨18, 16, 2, 1, 2, [[1, 3, 2, 4], [4, 5, 8, 7, 6], [8, 9, 10], [11, 12, 13], [14, 15, 16, 18, 17]], [18, 15, 13, 10, 11, 8, 6, 5, 3, 4, 7, 9, 12, 14, 16, 19, 17, 20], [12, 10, 7, 5, 2, 1, 0, 3, 6, 9, 11, 14, 13, 16, 17, 15]⟩,
  ⟨18, 16, 4, 2, 0, [[1, 3, 2, 4], [4, 5, 6], [7, 8, 9], [9, 10, 11], [12, 13, 14], [15, 16, 18, 17]], [18, 15, 13, 10, 8, 5, 3, 4, 7, 6, 9, 12, 11, 14, 16, 19, 17, 20], [13, 11, 8, 6, 3, 0, 1, 2, 5, 7, 10, 12, 15, 14, 17, 16]⟩,
  ⟨18, 16, 5, 0, 1, [[1, 2, 3], [4, 5, 6], [7, 8, 9], [9, 10, 11], [12, 13, 14], [14, 15, 16, 18, 17]], [18, 15, 13, 10, 8, 5, 3, 4, 7, 6, 9, 12, 11, 14, 16, 19, 17, 20], [12, 10, 7, 5, 2, 4, 1, 0, 3, 6, 8, 11, 13, 16, 17, 15]⟩,
  ⟨18, 17, 0, 1, 3, [[1, 3, 2, 4], [4, 5, 8, 7, 6], [9, 10, 13, 12, 11], [14, 15, 16, 18, 17]], [18, 15, 13, 11, 10, 8, 6, 5, 3, 4, 7, 9, 12, 14, 16, 19, 17, 20], [12, 10, 7, 5, 2, 1, 0, 3, 6, 9, 8, 11, 14, 13, 16, 17, 15]⟩,
  ⟨18, 17, 1, 4, 0, [[1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 18, 17]], [18, 15, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 14, 16, 19, 17, 20], [13, 10, 11, 8, 5, 3, 0, 1, 4, 7, 6, 9, 12, 15, 14, 17, 16]⟩,
  ⟨18, 17, 2, 2, 1, [[1, 3, 2, 4], [4, 5, 6, 7], [8, 9, 10], [11, 12, 13], [14, 15, 16, 18, 17]], [18, 15, 13, 10, 11, 8, 6, 4, 3, 5, 7, 9, 12, 14, 16, 19, 17, 20], [12, 10, 7, 8, 5, 2, 1, 0, 3, 6, 9, 11, 14, 13, 16, 17, 15]⟩,
  ⟨18, 17, 3, 0, 2, [[1, 2, 3], [4, 5, 8, 7, 6], [8, 9, 10], [11, 12, 13], [14, 15, 16, 18, 17]], [18, 15, 13, 10, 11, 8, 6, 5, 3, 4, 7, 9, 12, 14, 16, 19, 17, 20], [12, 10, 7, 5, 2, 4, 1, 0, 3, 6, 9, 11, 14, 13, 16, 17, 15]⟩,
  ⟨18, 17, 5, 1, 0, [[1, 2, 3], [4, 5, 6], [7, 8, 9], [9, 10, 11], [12, 13, 14], [15, 16, 18, 17]], [18, 15, 13, 10, 8, 5, 3, 4, 7, 6, 9, 12, 11, 14, 16, 19, 17, 20], [13, 11, 8, 6, 3, 0, 1, 4, 2, 5, 7, 10, 12, 15, 14, 17, 16]⟩,
  ⟨18, 18, 0, 2, 2, [[1, 3, 2, 4], [5, 6, 7, 8], [9, 10, 13, 12, 11], [14, 15, 16, 18, 17]], [18, 15, 13, 11, 10, 8, 6, 4, 3, 5, 7, 9, 12, 14, 16, 19, 17, 20], [12, 10, 7, 4, 5, 2, 1, 0, 3, 6, 9, 8, 11, 14, 13, 16, 17, 15]⟩,
  ⟨18, 18, 1, 0, 3, [[1, 2, 3], [4, 5, 8, 7, 6], [9, 10, 13, 12, 11], [14, 15, 16, 18, 17]], [18, 15, 13, 11, 10, 8, 6, 5, 3, 4, 7, 9, 12, 14, 16, 19, 17, 20], [12, 10, 7, 5, 2, 4, 1, 0, 3, 6, 9, 8, 11, 14, 13, 16, 17, 15]⟩,
  ⟨18, 18, 2, 3, 0, [[1, 3, 2, 4], [5, 6, 7, 8], [9, 10, 11], [12, 13, 14], [15, 16, 18, 17]], [18, 15, 13, 10, 8, 6, 4, 3, 5, 7, 9, 12, 11, 14, 16, 19, 17, 20], [13, 11, 8, 9, 6, 3, 0, 1, 2, 5, 4, 7, 10, 12, 15, 14, 17, 16]⟩,
  ⟨18, 18, 3, 1, 1, [[1, 2, 3], [4, 5, 6, 7], [8, 9, 10], [11, 12, 13], [14, 15, 16, 18, 17]], [18, 15, 13, 10, 11, 8, 6, 4, 3, 5, 7, 9, 12, 14, 16, 19, 17, 20], [12, 10, 7, 8, 5, 2, 4, 1, 0, 3, 6, 9, 11, 14, 13, 16, 17, 15]⟩,
  ⟨18, 18, 6, 0, 0, [[1, 2, 3], [4, 5, 6], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18]], [18, 15, 12, 13, 10, 8, 5, 3, 4, 7, 6, 9, 11, 14, 16, 19, 17, 20], [14, 12, 9, 10, 7, 5, 2, 4, 1, 0, 3, 6, 8, 11, 13, 16, 15, 17]⟩,
  ⟨19, 14, 0, 1, 4, [[0, 1, 2, 3], [1, 3, 6, 5, 4], [6, 7, 10, 9, 8], [10, 11, 14, 13, 12], [15, 16, 17, 19, 18]], [19, 16, 14, 12, 11, 9, 6, 4, 3, 5, 7, 8, 10, 13, 15, 17, 20, 18, 21], [13, 11, 8, 5, 2, 4, 7, 9, 12, 15, 14, 17, 18, 16]⟩,
  ⟨19, 14, 0, 6, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11, 12], [12, 13, 14, 15], [16, 17, 19, 18]], [19, 16, 14, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 15, 17, 20, 18, 21], [14, 11, 8, 5, 3, 1, 4, 7, 10, 13, 16, 15, 18, 17]⟩,
  ⟨19, 14, 1, 4, 1, [[0, 1, 3], [1, 2, 3, 4], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 17, 19, 18]], [19, 16, 14, 12, 10, 8, 6, 3, 5, 4, 7, 9, 11, 13, 15, 17, 20, 18, 21], [13, 10, 11, 8, 5, 7, 6, 9, 12, 15, 14, 17, 18, 16]⟩,
  ⟨19, 14, 2, 2, 2, [[0, 1, 2, 3], [1, 3, 6, 5, 4], [6, 7, 8, 9], [9, 10, 11], [12, 13, 14], [15, 16, 17, 19, 18]], [19, 16, 14, 11, 12, 9, 7, 5, 3, 4, 6, 8, 10, 13, 15, 17, 20, 18, 21], [13, 11, 8, 5, 2, 4, 7, 10, 12, 15, 14, 17, 18, 16]⟩,
  ⟨19, 14, 3, 0, 3, [[0, 1, 3], [2, 3, 6, 5, 4], [6, 7, 10, 9, 8], [10, 11, 12], [13, 14, 15], [15, 16, 17, 19, 18]], [19, 16, 14, 11, 9, 6, 4, 3, 5, 7, 8, 10, 13, 12, 15, 17, 20, 18, 21], [13, 11, 8, 5, 2, 1, 4, 7, 9, 12, 14, 17, 18, 16]⟩,
  ⟨19, 14, 4, 3, 0, [[0, 1, 3], [1, 2, 4], [2, 3, 6, 5], [6, 7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 19, 18]], [19, 16, 14, 11, 9, 7, 5, 3, 4, 6, 8, 10, 13, 12, 15, 17, 20, 18, 21], [14, 12, 9, 10, 7, 4, 5, 8, 11, 13, 16, 15, 18, 17]⟩,
  ⟨19, 14, 5, 1, 1, [[0, 1, 3], [1, 2, 4], [2, 3, 5], [6, 7, 8, 9], [9, 10, 11], [12, 13, 14], [15, 16, 17, 19, 18]], [19, 16, 14, 11, 12, 9, 7, 5, 4, 3, 6, 8, 10, 13, 15, 17, 20, 18, 21], [13, 11, 8, 5, 6, 4, 7, 10, 12, 15, 14, 17, 18, 16]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk1_valid : rowChunk1.all ShortRow.check = true := by rfl

def rowChunk2 : List ShortRow := [
  ⟨19, 14, 8, 0, 0, [[0, 1, 3], [1, 2, 4], [2, 3, 5], [6, 7, 8], [9, 10, 11], [11, 12, 13], [14, 15, 16], [17, 18, 19]], [19, 16, 13, 14, 11, 8, 9, 6, 3, 4, 5, 7, 10, 12, 15, 17, 20, 18, 21], [15, 13, 10, 8, 5, 6, 4, 7, 9, 12, 14, 17, 16, 18]⟩,
  ⟨19, 15, 0, 2, 3, [[0, 1, 2, 3], [1, 3, 6, 5, 4], [6, 7, 8, 9], [10, 11, 14, 13, 12], [15, 16, 17, 19, 18]], [19, 16, 14, 12, 11, 9, 7, 5, 3, 4, 6, 8, 10, 13, 15, 17, 20, 18, 21], [13, 11, 8, 5, 2, 4, 7, 10, 9, 12, 15, 14, 17, 18, 16]⟩,
  ⟨19, 15, 1, 0, 4, [[0, 1, 3], [2, 3, 6, 5, 4], [6, 7, 10, 9, 8], [10, 11, 14, 13, 12], [15, 16, 17, 19, 18]], [19, 16, 14, 12, 11, 9, 6, 4, 3, 5, 7, 8, 10, 13, 15, 17, 20, 18, 21], [13, 11, 8, 5, 2, 1, 4, 7, 9, 12, 15, 14, 17, 18, 16]⟩,
  ⟨19, 15, 1, 5, 0, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [8, 9, 10, 11], [12, 13, 14, 15], [16, 17, 19, 18]], [19, 16, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 15, 17, 20, 18, 21], [14, 11, 12, 9, 6, 3, 1, 4, 7, 10, 13, 16, 15, 18, 17]⟩,
  ⟨19, 15, 2, 3, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11], [12, 13, 14], [15, 16, 17, 19, 18]], [19, 16, 14, 11, 12, 9, 7, 5, 4, 3, 6, 8, 10, 13, 15, 17, 20, 18, 21], [13, 11, 8, 5, 3, 1, 4, 7, 10, 12, 15, 14, 17, 18, 16]⟩,
  ⟨19, 15, 3, 1, 2, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 9, 8, 7], [9, 10, 11], [12, 13, 14], [15, 16, 17, 19, 18]], [19, 16, 14, 11, 12, 9, 7, 6, 4, 3, 5, 8, 10, 13, 15, 17, 20, 18, 21], [13, 11, 8, 6, 3, 1, 4, 7, 10, 12, 15, 14, 17, 18, 16]⟩,
  ⟨19, 15, 5, 2, 0, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7], [8, 9, 10], [10, 11, 12], [13, 14, 15], [16, 17, 19, 18]], [19, 16, 14, 11, 9, 6, 4, 3, 5, 8, 7, 10, 13, 12, 15, 17, 20, 18, 21], [14, 12, 9, 7, 4, 1, 3, 6, 8, 11, 13, 16, 15, 18, 17]⟩,
  ⟨19, 15, 6, 0, 1, [[0, 1, 3], [1, 2, 4], [4, 5, 6], [7, 8, 9], [9, 10, 11], [12, 13, 14], [15, 16, 17, 19, 18]], [19, 16, 14, 11, 12, 9, 6, 7, 4, 3, 5, 8, 10, 13, 15, 17, 20, 18, 21], [13, 11, 8, 6, 3, 2, 5, 7, 10, 12, 15, 14, 17, 18, 16]⟩,
  ⟨19, 16, 0, 3, 2, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [10, 11, 14, 13, 12], [15, 16, 17, 19, 18]], [19, 16, 14, 12, 11, 9, 7, 5, 4, 3, 6, 8, 10, 13, 15, 17, 20, 18, 21], [13, 11, 8, 5, 3, 1, 4, 7, 10, 9, 12, 15, 14, 17, 18, 16]⟩,
  ⟨19, 16, 1, 1, 3, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 9, 8, 7], [10, 11, 14, 13, 12], [15, 16, 17, 19, 18]], [19, 16, 14, 12, 11, 9, 7, 6, 4, 3, 5, 8, 10, 13, 15, 17, 20, 18, 21], [13, 11, 8, 6, 3, 1, 4, 7, 10, 9, 12, 15, 14, 17, 18, 16]⟩,
  ⟨19, 16, 2, 4, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 19, 18]], [19, 16, 14, 11, 9, 7, 5, 4, 3, 6, 8, 10, 13, 12, 15, 17, 20, 18, 21], [14, 12, 9, 10, 7, 4, 1, 3, 5, 8, 11, 13, 16, 15, 18, 17]⟩,
  ⟨19, 16, 3, 2, 1, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [9, 10, 11], [12, 13, 14], [15, 16, 17, 19, 18]], [19, 16, 14, 11, 12, 9, 7, 5, 3, 4, 6, 8, 10, 13, 15, 17, 20, 18, 21], [13, 11, 8, 9, 6, 3, 1, 4, 7, 10, 12, 15, 14, 17, 18, 16]⟩,
  ⟨19, 16, 4, 0, 2, [[0, 1, 4, 2, 3], [4, 5, 6], [7, 8, 9], [9, 10, 11], [12, 13, 14], [15, 16, 17, 19, 18]], [19, 16, 14, 11, 12, 9, 6, 7, 4, 3, 5, 8, 10, 13, 15, 17, 20, 18, 21], [13, 11, 8, 6, 3, 1, 2, 5, 7, 10, 12, 15, 14, 17, 18, 16]⟩,
  ⟨19, 16, 6, 1, 0, [[0, 1, 3], [1, 2, 4], [4, 5, 6], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 19, 18]], [19, 16, 14, 11, 9, 6, 7, 4, 3, 5, 8, 10, 13, 12, 15, 17, 20, 18, 21], [14, 12, 9, 10, 7, 5, 2, 3, 6, 8, 11, 13, 16, 15, 18, 17]⟩,
  ⟨19, 17, 0, 4, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 17, 19, 18]], [19, 16, 14, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 15, 17, 20, 18, 21], [13, 10, 11, 8, 5, 3, 1, 4, 7, 6, 9, 12, 15, 14, 17, 18, 16]⟩,
  ⟨19, 17, 1, 2, 2, [[0, 1, 2, 3], [2, 4, 5], [6, 7, 8, 9], [10, 11, 14, 13, 12], [15, 16, 17, 19, 18]], [19, 16, 14, 12, 11, 9, 7, 5, 3, 4, 6, 8, 10, 13, 15, 17, 20, 18, 21], [13, 11, 8, 5, 6, 3, 1, 4, 7, 10, 9, 12, 15, 14, 17, 18, 16]⟩,
  ⟨19, 17, 2, 0, 3, [[0, 1, 4, 2, 3], [4, 5, 8, 7, 6], [9, 10, 11], [12, 13, 14], [15, 16, 17, 19, 18]], [19, 16, 14, 11, 12, 9, 7, 4, 3, 5, 6, 8, 10, 13, 15, 17, 20, 18, 21], [13, 11, 8, 9, 6, 3, 1, 2, 5, 7, 10, 12, 15, 14, 17, 18, 16]⟩,
  ⟨19, 17, 3, 3, 0, [[0, 1, 2, 3], [2, 4, 5], [6, 7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 19, 18]], [19, 16, 14, 11, 9, 7, 5, 3, 4, 6, 8, 10, 13, 12, 15, 17, 20, 18, 21], [14, 12, 9, 10, 7, 4, 1, 3, 6, 5, 8, 11, 13, 16, 15, 18, 17]⟩,
  ⟨19, 17, 4, 1, 1, [[1, 3, 2, 4], [4, 5, 6], [7, 8, 9], [9, 10, 11], [12, 13, 14], [15, 16, 17, 19, 18]], [19, 16, 14, 11, 12, 9, 6, 7, 4, 3, 5, 8, 10, 13, 15, 17, 20, 18, 21], [13, 11, 8, 6, 3, 0, 1, 2, 5, 7, 10, 12, 15, 14, 17, 18, 16]⟩,
  ⟨19, 17, 7, 0, 0, [[1, 2, 3], [2, 4, 5], [5, 6, 7], [8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 19]], [19, 16, 13, 14, 11, 9, 6, 4, 3, 5, 8, 7, 10, 12, 15, 17, 20, 18, 21], [15, 13, 10, 11, 8, 6, 3, 0, 1, 4, 7, 9, 12, 14, 17, 16, 18]⟩,
  ⟨19, 18, 0, 0, 4, [[1, 3, 2, 5, 4], [5, 6, 9, 8, 7], [10, 11, 14, 13, 12], [15, 16, 17, 19, 18]], [19, 16, 14, 12, 11, 9, 7, 6, 4, 3, 5, 8, 10, 13, 15, 17, 20, 18, 21], [13, 11, 8, 6, 3, 0, 1, 2, 4, 7, 10, 9, 12, 15, 14, 17, 18, 16]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk2_valid : rowChunk2.all ShortRow.check = true := by rfl

def rowChunk3 : List ShortRow := [
  ⟨19, 18, 0, 5, 0, [[1, 3, 2, 4], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14, 15], [16, 17, 19, 18]], [19, 16, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 15, 17, 20, 18, 21], [14, 11, 12, 9, 6, 3, 0, 1, 2, 5, 8, 7, 10, 13, 16, 15, 18, 17]⟩,
  ⟨19, 18, 1, 3, 1, [[1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 17, 19, 18]], [19, 16, 14, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 15, 17, 20, 18, 21], [13, 10, 11, 8, 5, 3, 0, 1, 4, 7, 6, 9, 12, 15, 14, 17, 18, 16]⟩,
  ⟨19, 18, 2, 1, 2, [[1, 3, 2, 4], [4, 5, 8, 7, 6], [9, 10, 11], [12, 13, 14], [15, 16, 17, 19, 18]], [19, 16, 14, 11, 12, 9, 7, 4, 3, 5, 6, 8, 10, 13, 15, 17, 20, 18, 21], [13, 11, 8, 9, 6, 3, 0, 1, 2, 5, 7, 10, 12, 15, 14, 17, 18, 16]⟩,
  ⟨19, 18, 4, 2, 0, [[1, 3, 2, 4], [4, 5, 6], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 19, 18]], [19, 16, 14, 11, 9, 6, 7, 4, 3, 5, 8, 10, 13, 12, 15, 17, 20, 18, 21], [14, 12, 9, 10, 7, 5, 2, 1, 0, 3, 6, 8, 11, 13, 16, 15, 18, 17]⟩,
  ⟨19, 18, 5, 0, 1, [[1, 2, 3], [4, 5, 6], [7, 8, 9], [9, 10, 11], [12, 13, 14], [15, 16, 17, 19, 18]], [19, 16, 14, 11, 12, 9, 6, 7, 4, 3, 5, 8, 10, 13, 15, 17, 20, 18, 21], [13, 11, 8, 6, 3, 0, 1, 4, 2, 5, 7, 10, 12, 15, 14, 17, 18, 16]⟩,
  ⟨19, 19, 0, 1, 3, [[1, 3, 2, 4], [5, 6, 9, 8, 7], [10, 11, 14, 13, 12], [15, 16, 17, 19, 18]], [19, 16, 14, 12, 11, 9, 7, 6, 4, 3, 5, 8, 10, 13, 15, 17, 20, 18, 21], [13, 11, 8, 6, 3, 0, 1, 2, 5, 4, 7, 10, 9, 12, 15, 14, 17, 18, 16]⟩,
  ⟨19, 19, 1, 4, 0, [[1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14, 15], [16, 17, 19, 18]], [19, 16, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 15, 17, 20, 18, 21], [14, 11, 12, 9, 6, 3, 0, 1, 4, 2, 5, 8, 7, 10, 13, 16, 15, 18, 17]⟩,
  ⟨19, 19, 2, 2, 1, [[1, 3, 2, 4], [5, 6, 7, 8], [9, 10, 11], [12, 13, 14], [15, 16, 17, 19, 18]], [19, 16, 14, 11, 12, 9, 7, 5, 3, 4, 6, 8, 10, 13, 15, 17, 20, 18, 21], [13, 11, 8, 9, 6, 3, 0, 1, 2, 5, 4, 7, 10, 12, 15, 14, 17, 18, 16]⟩,
  ⟨19, 19, 3, 0, 2, [[1, 2, 3], [4, 5, 8, 7, 6], [9, 10, 11], [12, 13, 14], [15, 16, 17, 19, 18]], [19, 16, 14, 11, 12, 9, 7, 4, 3, 5, 6, 8, 10, 13, 15, 17, 20, 18, 21], [13, 11, 8, 9, 6, 3, 0, 1, 4, 2, 5, 7, 10, 12, 15, 14, 17, 18, 16]⟩,
  ⟨19, 19, 5, 1, 0, [[1, 2, 3], [4, 5, 6], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 19, 18]], [19, 16, 14, 11, 9, 6, 7, 4, 3, 5, 8, 10, 13, 12, 15, 17, 20, 18, 21], [14, 12, 9, 10, 7, 5, 2, 4, 1, 0, 3, 6, 8, 11, 13, 16, 15, 18, 17]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk3_valid : rowChunk3.all ShortRow.check = true := by rfl

def shortTable : List ShortRow := rowChunk0 ++ rowChunk1 ++ rowChunk2 ++ rowChunk3

theorem shortTable_valid :
    shortTable.all ShortRow.check = true := by
  simp [shortTable, List.all_append, rowChunk0_valid, rowChunk1_valid, rowChunk2_valid, rowChunk3_valid]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem shortTable_exact_keys :
    shortTable.map ShortRow.key = shortKeys 18 19 := by decide

theorem short_gap_base {n k x y z : ℕ} (hlo : 18 ≤ n) (hhi : n ≤ 19)
    (hk : 6 ≤ k) (hle : k ≤ n) (hgap : n ≤ k + 5)
    (hwt : 3*x + 4*y + 5*z + k = 2*n) :
    ∃ r : ShortRow, r.key = (n,k,x,y,z) ∧ r.Valid := by
  have hm := mem_shortKeys hlo hhi hk hle hgap hwt
  rw [← shortTable_exact_keys] at hm
  rcases List.mem_map.mp hm with ⟨r, hr, hkey⟩
  exact ⟨r, hkey, ShortRow.ofCheck ((List.all_eq_true.mp shortTable_valid) r hr)⟩


end WidthThreeSplice.Base18_19

namespace WidthThreeSplice.Base20_21
def rowChunk0 : List ShortRow := [
  ⟨20, 15, 0, 0, 5, [[0, 1, 4, 2, 3], [1, 2, 5, 6, 3], [6, 7, 10, 9, 8], [11, 12, 15, 14, 13], [16, 17, 18, 20, 19]], [20, 17, 15, 13, 12, 10, 8, 7, 5, 3, 4, 6, 9, 11, 14, 16, 18, 21, 19, 22], [14, 12, 9, 7, 4, 5, 8, 11, 10, 13, 16, 15, 18, 19, 17]⟩,
  ⟨20, 15, 0, 5, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11, 12], [12, 13, 14, 15], [16, 17, 18, 20, 19]], [20, 17, 15, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 14, 16, 18, 21, 19, 22], [14, 11, 8, 5, 3, 1, 4, 7, 10, 13, 16, 15, 18, 19, 17]⟩,
  ⟨20, 15, 1, 3, 2, [[0, 1, 3], [1, 2, 3, 4], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 15, 14, 13], [16, 17, 18, 20, 19]], [20, 17, 15, 13, 12, 10, 8, 6, 3, 5, 4, 7, 9, 11, 14, 16, 18, 21, 19, 22], [14, 12, 9, 6, 7, 5, 8, 11, 10, 13, 16, 15, 18, 19, 17]⟩,
  ⟨20, 15, 2, 1, 3, [[0, 1, 2, 3], [1, 3, 6, 5, 4], [6, 7, 10, 9, 8], [10, 11, 12], [13, 14, 15], [16, 17, 18, 20, 19]], [20, 17, 15, 12, 13, 10, 8, 7, 5, 3, 4, 6, 9, 11, 14, 16, 18, 21, 19, 22], [14, 12, 9, 7, 4, 2, 5, 8, 11, 13, 16, 15, 18, 19, 17]⟩,
  ⟨20, 15, 3, 4, 0, [[0, 1, 3], [1, 2, 3, 4], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 20, 19]], [20, 17, 15, 12, 10, 8, 6, 3, 5, 4, 7, 9, 11, 14, 13, 16, 18, 21, 19, 22], [15, 13, 10, 11, 8, 5, 7, 6, 9, 12, 14, 17, 16, 19, 18]⟩,
  ⟨20, 15, 4, 2, 1, [[0, 1, 3], [1, 2, 4], [2, 3, 6, 5], [6, 7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18, 20, 19]], [20, 17, 15, 12, 13, 10, 8, 6, 4, 3, 5, 7, 9, 11, 14, 16, 18, 21, 19, 22], [14, 12, 9, 10, 7, 4, 5, 8, 11, 13, 16, 15, 18, 19, 17]⟩,
  ⟨20, 15, 5, 0, 2, [[0, 1, 3], [1, 2, 4], [2, 3, 5], [6, 7, 10, 9, 8], [10, 11, 12], [13, 14, 15], [16, 17, 18, 20, 19]], [20, 17, 15, 12, 13, 10, 8, 7, 5, 4, 3, 6, 9, 11, 14, 16, 18, 21, 19, 22], [14, 12, 9, 7, 4, 6, 5, 8, 11, 13, 16, 15, 18, 19, 17]⟩,
  ⟨20, 15, 7, 1, 0, [[0, 1, 3], [1, 2, 4], [2, 3, 5], [6, 7, 8], [9, 10, 11], [11, 12, 13], [14, 15, 16], [17, 18, 20, 19]], [20, 17, 15, 12, 10, 7, 5, 4, 3, 6, 9, 8, 11, 14, 13, 16, 18, 21, 19, 22], [15, 13, 10, 8, 5, 6, 4, 7, 9, 12, 14, 17, 16, 19, 18]⟩,
  ⟨20, 16, 0, 1, 4, [[0, 1, 2, 3], [1, 3, 6, 5, 4], [6, 7, 10, 9, 8], [11, 12, 15, 14, 13], [16, 17, 18, 20, 19]], [20, 17, 15, 13, 12, 10, 8, 7, 5, 3, 4, 6, 9, 11, 14, 16, 18, 21, 19, 22], [14, 12, 9, 7, 4, 2, 5, 8, 11, 10, 13, 16, 15, 18, 19, 17]⟩,
  ⟨20, 16, 0, 6, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11, 12], [13, 14, 15, 16], [17, 18, 20, 19]], [20, 17, 15, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 14, 16, 18, 21, 19, 22], [15, 12, 13, 10, 7, 4, 1, 3, 5, 8, 11, 14, 17, 16, 19, 18]⟩,
  ⟨20, 16, 1, 4, 1, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [8, 9, 10, 11], [12, 13, 14, 15], [16, 17, 18, 20, 19]], [20, 17, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 16, 18, 21, 19, 22], [14, 11, 12, 9, 6, 3, 1, 4, 7, 10, 13, 16, 15, 18, 19, 17]⟩,
  ⟨20, 16, 2, 2, 2, [[0, 1, 2, 3], [1, 3, 6, 5, 4], [6, 7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18, 20, 19]], [20, 17, 15, 12, 13, 10, 8, 6, 4, 3, 5, 7, 9, 11, 14, 16, 18, 21, 19, 22], [14, 12, 9, 10, 7, 4, 2, 5, 8, 11, 13, 16, 15, 18, 19, 17]⟩,
  ⟨20, 16, 3, 0, 3, [[0, 1, 3], [2, 3, 6, 5, 4], [6, 7, 10, 9, 8], [10, 11, 12], [13, 14, 15], [16, 17, 18, 20, 19]], [20, 17, 15, 12, 13, 10, 8, 7, 5, 3, 4, 6, 9, 11, 14, 16, 18, 21, 19, 22], [14, 12, 9, 7, 4, 1, 2, 5, 8, 11, 13, 16, 15, 18, 19, 17]⟩,
  ⟨20, 16, 4, 3, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8], [9, 10, 11], [11, 12, 13], [14, 15, 16], [17, 18, 20, 19]], [20, 17, 15, 12, 10, 7, 5, 4, 3, 6, 9, 8, 11, 14, 13, 16, 18, 21, 19, 22], [15, 13, 10, 8, 5, 3, 1, 4, 7, 9, 12, 14, 17, 16, 19, 18]⟩,
  ⟨20, 16, 5, 1, 1, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7], [8, 9, 10], [10, 11, 12], [13, 14, 15], [16, 17, 18, 20, 19]], [20, 17, 15, 12, 13, 10, 7, 8, 5, 3, 4, 6, 9, 11, 14, 16, 18, 21, 19, 22], [14, 12, 9, 7, 4, 1, 3, 6, 8, 11, 13, 16, 15, 18, 19, 17]⟩,
  ⟨20, 16, 8, 0, 0, [[0, 1, 3], [1, 2, 4], [2, 3, 5], [6, 7, 8], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20]], [20, 17, 14, 15, 12, 10, 7, 5, 4, 3, 6, 9, 8, 11, 13, 16, 18, 21, 19, 22], [16, 14, 11, 12, 9, 7, 4, 6, 5, 8, 10, 13, 15, 18, 17, 19]⟩,
  ⟨20, 17, 0, 2, 3, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 10, 9, 8], [11, 12, 15, 14, 13], [16, 17, 18, 20, 19]], [20, 17, 15, 13, 12, 10, 8, 7, 5, 4, 3, 6, 9, 11, 14, 16, 18, 21, 19, 22], [14, 12, 9, 7, 4, 1, 3, 5, 8, 11, 10, 13, 16, 15, 18, 19, 17]⟩,
  ⟨20, 17, 1, 0, 4, [[0, 1, 3], [2, 3, 6, 5, 4], [6, 7, 10, 9, 8], [11, 12, 15, 14, 13], [16, 17, 18, 20, 19]], [20, 17, 15, 13, 12, 10, 8, 7, 5, 3, 4, 6, 9, 11, 14, 16, 18, 21, 19, 22], [14, 12, 9, 7, 4, 1, 2, 5, 8, 11, 10, 13, 16, 15, 18, 19, 17]⟩,
  ⟨20, 17, 1, 5, 0, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 15, 16], [17, 18, 20, 19]], [20, 17, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 16, 18, 21, 19, 22], [15, 12, 13, 10, 7, 4, 1, 3, 6, 9, 8, 11, 14, 17, 16, 19, 18]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk0_valid : rowChunk0.all ShortRow.check = true := by rfl

def rowChunk1 : List ShortRow := [
  ⟨20, 17, 2, 3, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18, 20, 19]], [20, 17, 15, 12, 13, 10, 8, 6, 3, 4, 5, 7, 9, 11, 14, 16, 18, 21, 19, 22], [14, 12, 9, 10, 7, 4, 1, 3, 5, 8, 11, 13, 16, 15, 18, 19, 17]⟩,
  ⟨20, 17, 3, 1, 2, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 9, 8, 7], [10, 11, 12], [13, 14, 15], [16, 17, 18, 20, 19]], [20, 17, 15, 12, 13, 10, 8, 5, 3, 4, 6, 7, 9, 11, 14, 16, 18, 21, 19, 22], [14, 12, 9, 10, 7, 4, 1, 3, 6, 8, 11, 13, 16, 15, 18, 19, 17]⟩,
  ⟨20, 17, 5, 2, 0, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7], [8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 20, 19]], [20, 17, 15, 12, 10, 7, 8, 5, 3, 4, 6, 9, 11, 14, 13, 16, 18, 21, 19, 22], [15, 13, 10, 11, 8, 6, 3, 1, 4, 7, 9, 12, 14, 17, 16, 19, 18]⟩,
  ⟨20, 17, 6, 0, 1, [[0, 1, 3], [1, 2, 4], [4, 5, 6], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18, 20, 19]], [20, 17, 15, 12, 13, 10, 8, 5, 3, 4, 7, 6, 9, 11, 14, 16, 18, 21, 19, 22], [14, 12, 9, 10, 7, 5, 2, 3, 6, 8, 11, 13, 16, 15, 18, 19, 17]⟩,
  ⟨20, 18, 0, 3, 2, [[0, 1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 15, 14, 13], [16, 17, 18, 20, 19]], [20, 17, 15, 13, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 14, 16, 18, 21, 19, 22], [14, 12, 9, 6, 7, 4, 1, 3, 5, 8, 11, 10, 13, 16, 15, 18, 19, 17]⟩,
  ⟨20, 18, 1, 1, 3, [[0, 1, 2, 3], [2, 4, 5], [6, 7, 10, 9, 8], [11, 12, 15, 14, 13], [16, 17, 18, 20, 19]], [20, 17, 15, 13, 12, 10, 8, 7, 5, 3, 4, 6, 9, 11, 14, 16, 18, 21, 19, 22], [14, 12, 9, 7, 4, 1, 3, 6, 5, 8, 11, 10, 13, 16, 15, 18, 19, 17]⟩,
  ⟨20, 18, 2, 4, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 20, 19]], [20, 17, 15, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 14, 13, 16, 18, 21, 19, 22], [15, 13, 10, 11, 8, 5, 3, 1, 4, 7, 6, 9, 12, 14, 17, 16, 19, 18]⟩,
  ⟨20, 18, 3, 2, 1, [[0, 1, 2, 3], [2, 4, 5], [6, 7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18, 20, 19]], [20, 17, 15, 12, 13, 10, 8, 6, 4, 3, 5, 7, 9, 11, 14, 16, 18, 21, 19, 22], [14, 12, 9, 10, 7, 4, 1, 3, 6, 5, 8, 11, 13, 16, 15, 18, 19, 17]⟩,
  ⟨20, 18, 4, 0, 2, [[0, 1, 4, 2, 3], [4, 5, 6], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18, 20, 19]], [20, 17, 15, 12, 13, 10, 8, 5, 3, 4, 7, 6, 9, 11, 14, 16, 18, 21, 19, 22], [14, 12, 9, 10, 7, 5, 2, 1, 3, 6, 8, 11, 13, 16, 15, 18, 19, 17]⟩,
  ⟨20, 18, 6, 1, 0, [[1, 2, 3], [2, 4, 5], [5, 6, 7], [8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 20, 19]], [20, 17, 15, 12, 10, 7, 8, 5, 3, 4, 6, 9, 11, 14, 13, 16, 18, 21, 19, 22], [15, 13, 10, 11, 8, 6, 3, 0, 1, 4, 7, 9, 12, 14, 17, 16, 19, 18]⟩,
  ⟨20, 19, 0, 4, 1, [[1, 3, 2, 4], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14, 15], [16, 17, 18, 20, 19]], [20, 17, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 16, 18, 21, 19, 22], [14, 11, 12, 9, 6, 3, 0, 1, 2, 5, 8, 7, 10, 13, 16, 15, 18, 19, 17]⟩,
  ⟨20, 19, 1, 2, 2, [[1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 15, 14, 13], [16, 17, 18, 20, 19]], [20, 17, 15, 13, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 14, 16, 18, 21, 19, 22], [14, 12, 9, 6, 7, 4, 1, 0, 3, 5, 8, 11, 10, 13, 16, 15, 18, 19, 17]⟩,
  ⟨20, 19, 2, 0, 3, [[1, 3, 2, 5, 4], [5, 6, 9, 8, 7], [10, 11, 12], [13, 14, 15], [16, 17, 18, 20, 19]], [20, 17, 15, 12, 13, 10, 8, 5, 3, 4, 6, 7, 9, 11, 14, 16, 18, 21, 19, 22], [14, 12, 9, 10, 7, 4, 2, 1, 0, 3, 6, 8, 11, 13, 16, 15, 18, 19, 17]⟩,
  ⟨20, 19, 3, 3, 0, [[1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 20, 19]], [20, 17, 15, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 14, 13, 16, 18, 21, 19, 22], [15, 13, 10, 11, 8, 5, 3, 0, 1, 4, 7, 6, 9, 12, 14, 17, 16, 19, 18]⟩,
  ⟨20, 19, 4, 1, 1, [[1, 3, 2, 4], [4, 5, 6], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18, 20, 19]], [20, 17, 15, 12, 13, 10, 8, 5, 3, 4, 7, 6, 9, 11, 14, 16, 18, 21, 19, 22], [14, 12, 9, 10, 7, 5, 2, 1, 0, 3, 6, 8, 11, 13, 16, 15, 18, 19, 17]⟩,
  ⟨20, 19, 7, 0, 0, [[1, 2, 3], [2, 4, 5], [6, 7, 8], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20]], [20, 17, 14, 15, 12, 10, 7, 5, 3, 4, 6, 9, 8, 11, 13, 16, 18, 21, 19, 22], [16, 14, 11, 12, 9, 7, 4, 1, 0, 3, 6, 5, 8, 10, 13, 15, 18, 17, 19]⟩,
  ⟨20, 20, 0, 0, 4, [[1, 3, 2, 5, 4], [6, 7, 10, 9, 8], [11, 12, 15, 14, 13], [16, 17, 18, 20, 19]], [20, 17, 15, 13, 12, 10, 8, 7, 5, 3, 4, 6, 9, 11, 14, 16, 18, 21, 19, 22], [14, 12, 9, 7, 4, 2, 1, 0, 3, 6, 5, 8, 11, 10, 13, 16, 15, 18, 19, 17]⟩,
  ⟨20, 20, 0, 5, 0, [[1, 3, 2, 4], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 15, 16], [17, 18, 20, 19]], [20, 17, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 16, 18, 21, 19, 22], [15, 12, 13, 10, 7, 4, 5, 2, 1, 0, 3, 6, 9, 8, 11, 14, 17, 16, 19, 18]⟩,
  ⟨20, 20, 1, 3, 1, [[1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14, 15], [16, 17, 18, 20, 19]], [20, 17, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 16, 18, 21, 19, 22], [14, 11, 12, 9, 6, 3, 0, 1, 4, 2, 5, 8, 7, 10, 13, 16, 15, 18, 19, 17]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk1_valid : rowChunk1.all ShortRow.check = true := by rfl

def rowChunk2 : List ShortRow := [
  ⟨20, 20, 2, 1, 2, [[1, 3, 2, 4], [5, 6, 9, 8, 7], [10, 11, 12], [13, 14, 15], [16, 17, 18, 20, 19]], [20, 17, 15, 12, 13, 10, 8, 5, 3, 4, 6, 7, 9, 11, 14, 16, 18, 21, 19, 22], [14, 12, 9, 10, 7, 4, 5, 2, 1, 0, 3, 6, 8, 11, 13, 16, 15, 18, 19, 17]⟩,
  ⟨20, 20, 4, 2, 0, [[1, 3, 2, 4], [5, 6, 7], [8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 20, 19]], [20, 17, 15, 12, 10, 7, 8, 5, 3, 4, 6, 9, 11, 14, 13, 16, 18, 21, 19, 22], [15, 13, 10, 11, 8, 6, 3, 0, 1, 2, 5, 4, 7, 9, 12, 14, 17, 16, 19, 18]⟩,
  ⟨20, 20, 5, 0, 1, [[1, 2, 3], [4, 5, 6], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18, 20, 19]], [20, 17, 15, 12, 13, 10, 8, 5, 3, 4, 7, 6, 9, 11, 14, 16, 18, 21, 19, 22], [14, 12, 9, 10, 7, 5, 2, 4, 1, 0, 3, 6, 8, 11, 13, 16, 15, 18, 19, 17]⟩,
  ⟨21, 16, 0, 4, 2, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11, 12], [12, 13, 16, 15, 14], [17, 18, 19, 21, 20]], [21, 18, 16, 14, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 15, 17, 19, 22, 20, 23], [15, 13, 10, 7, 4, 1, 3, 5, 8, 11, 14, 17, 16, 19, 20, 18]⟩,
  ⟨21, 16, 1, 2, 3, [[0, 1, 3], [1, 2, 3, 4], [2, 4, 6, 5], [7, 8, 11, 10, 9], [12, 13, 16, 15, 14], [17, 18, 19, 21, 20]], [21, 18, 16, 14, 13, 11, 9, 8, 6, 3, 5, 4, 7, 10, 12, 15, 17, 19, 22, 20, 23], [15, 13, 10, 8, 5, 7, 6, 9, 12, 11, 14, 17, 16, 19, 20, 18]⟩,
  ⟨21, 16, 2, 0, 4, [[0, 1, 4, 2, 3], [1, 2, 5, 6, 3], [6, 7, 10, 9, 8], [11, 12, 13], [14, 15, 16], [17, 18, 19, 21, 20]], [21, 18, 16, 13, 14, 11, 9, 6, 4, 3, 5, 7, 8, 10, 12, 15, 17, 19, 22, 20, 23], [15, 13, 10, 11, 8, 5, 4, 7, 9, 12, 14, 17, 16, 19, 20, 18]⟩,
  ⟨21, 16, 2, 5, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11, 12], [12, 13, 14], [15, 16, 17], [18, 19, 21, 20]], [21, 18, 16, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 15, 14, 17, 19, 22, 20, 23], [16, 14, 11, 8, 5, 3, 1, 4, 7, 10, 13, 15, 18, 17, 20, 19]⟩,
  ⟨21, 16, 3, 3, 1, [[0, 1, 3], [1, 2, 3, 4], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 19, 21, 20]], [21, 18, 16, 13, 14, 11, 9, 7, 4, 5, 3, 6, 8, 10, 12, 15, 17, 19, 22, 20, 23], [15, 13, 10, 11, 8, 5, 7, 6, 9, 12, 14, 17, 16, 19, 20, 18]⟩,
  ⟨21, 16, 4, 1, 2, [[0, 1, 2, 3], [1, 3, 6, 5, 4], [6, 7, 8], [9, 10, 11], [11, 12, 13], [14, 15, 16], [17, 18, 19, 21, 20]], [21, 18, 16, 13, 14, 11, 8, 9, 6, 4, 3, 5, 7, 10, 12, 15, 17, 19, 22, 20, 23], [15, 13, 10, 8, 5, 2, 4, 7, 9, 12, 14, 17, 16, 19, 20, 18]⟩,
  ⟨21, 16, 6, 2, 0, [[0, 1, 3], [1, 2, 4], [2, 3, 6, 5], [6, 7, 8], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 21, 20]], [21, 18, 16, 13, 11, 8, 9, 6, 4, 3, 5, 7, 10, 12, 15, 14, 17, 19, 22, 20, 23], [16, 14, 11, 12, 9, 7, 4, 5, 8, 10, 13, 15, 18, 17, 20, 19]⟩,
  ⟨21, 16, 7, 0, 1, [[0, 1, 3], [1, 2, 4], [2, 3, 5], [6, 7, 8], [9, 10, 11], [11, 12, 13], [14, 15, 16], [17, 18, 19, 21, 20]], [21, 18, 16, 13, 14, 11, 8, 9, 6, 3, 4, 5, 7, 10, 12, 15, 17, 19, 22, 20, 23], [15, 13, 10, 8, 5, 6, 4, 7, 9, 12, 14, 17, 16, 19, 20, 18]⟩,
  ⟨21, 17, 0, 0, 5, [[0, 1, 4, 2, 3], [1, 2, 5, 6, 3], [7, 8, 11, 10, 9], [12, 13, 16, 15, 14], [17, 18, 19, 21, 20]], [21, 18, 16, 14, 13, 11, 9, 8, 6, 4, 3, 5, 7, 10, 12, 15, 17, 19, 22, 20, 23], [15, 13, 10, 8, 5, 4, 7, 6, 9, 12, 11, 14, 17, 16, 19, 20, 18]⟩,
  ⟨21, 17, 0, 5, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11, 12], [13, 14, 15, 16], [17, 18, 19, 21, 20]], [21, 18, 16, 14, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 15, 17, 19, 22, 20, 23], [15, 12, 13, 10, 7, 4, 1, 3, 5, 8, 11, 14, 17, 16, 19, 20, 18]⟩,
  ⟨21, 17, 1, 3, 2, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [8, 9, 10, 11], [12, 13, 16, 15, 14], [17, 18, 19, 21, 20]], [21, 18, 16, 14, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 15, 17, 19, 22, 20, 23], [15, 13, 10, 7, 4, 1, 3, 6, 9, 12, 11, 14, 17, 16, 19, 20, 18]⟩,
  ⟨21, 17, 2, 1, 3, [[0, 1, 2, 3], [1, 3, 6, 5, 4], [6, 7, 10, 9, 8], [11, 12, 13], [14, 15, 16], [17, 18, 19, 21, 20]], [21, 18, 16, 13, 14, 11, 9, 6, 4, 3, 5, 7, 8, 10, 12, 15, 17, 19, 22, 20, 23], [15, 13, 10, 11, 8, 5, 2, 4, 7, 9, 12, 14, 17, 16, 19, 20, 18]⟩,
  ⟨21, 17, 3, 4, 0, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [8, 9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 21, 20]], [21, 18, 16, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 15, 14, 17, 19, 22, 20, 23], [16, 14, 11, 12, 9, 6, 3, 1, 4, 7, 10, 13, 15, 18, 17, 20, 19]⟩,
  ⟨21, 17, 4, 2, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8], [9, 10, 11], [11, 12, 13], [14, 15, 16], [17, 18, 19, 21, 20]], [21, 18, 16, 13, 14, 11, 8, 9, 6, 3, 4, 5, 7, 10, 12, 15, 17, 19, 22, 20, 23], [15, 13, 10, 8, 5, 3, 1, 4, 7, 9, 12, 14, 17, 16, 19, 20, 18]⟩,
  ⟨21, 17, 5, 0, 2, [[0, 1, 3], [2, 3, 6, 5, 4], [6, 7, 8], [9, 10, 11], [11, 12, 13], [14, 15, 16], [17, 18, 19, 21, 20]], [21, 18, 16, 13, 14, 11, 8, 9, 6, 4, 3, 5, 7, 10, 12, 15, 17, 19, 22, 20, 23], [15, 13, 10, 8, 5, 2, 1, 4, 7, 9, 12, 14, 17, 16, 19, 20, 18]⟩,
  ⟨21, 17, 7, 1, 0, [[0, 1, 3], [1, 2, 4], [2, 3, 5], [6, 7, 8], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 21, 20]], [21, 18, 16, 13, 11, 8, 9, 6, 3, 4, 5, 7, 10, 12, 15, 14, 17, 19, 22, 20, 23], [16, 14, 11, 12, 9, 7, 4, 6, 5, 8, 10, 13, 15, 18, 17, 20, 19]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk2_valid : rowChunk2.all ShortRow.check = true := by rfl

def rowChunk3 : List ShortRow := [
  ⟨21, 18, 0, 1, 4, [[0, 1, 2, 3], [1, 3, 5, 6, 4], [7, 8, 11, 10, 9], [12, 13, 16, 15, 14], [17, 18, 19, 21, 20]], [21, 18, 16, 14, 13, 11, 9, 8, 6, 3, 4, 5, 7, 10, 12, 15, 17, 19, 22, 20, 23], [15, 13, 10, 8, 5, 2, 4, 7, 6, 9, 12, 11, 14, 17, 16, 19, 20, 18]⟩,
  ⟨21, 18, 0, 6, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [10, 11, 12, 13], [14, 15, 16, 17], [18, 19, 21, 20]], [21, 18, 16, 14, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 15, 17, 19, 22, 20, 23], [16, 13, 14, 11, 8, 5, 3, 1, 4, 7, 10, 9, 12, 15, 18, 17, 20, 19]⟩,
  ⟨21, 18, 1, 4, 1, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 15, 16], [17, 18, 19, 21, 20]], [21, 18, 16, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 15, 17, 19, 22, 20, 23], [15, 12, 13, 10, 7, 4, 1, 3, 6, 9, 8, 11, 14, 17, 16, 19, 20, 18]⟩,
  ⟨21, 18, 2, 2, 2, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 10, 9, 8], [11, 12, 13], [14, 15, 16], [17, 18, 19, 21, 20]], [21, 18, 16, 13, 14, 11, 9, 6, 3, 4, 5, 7, 8, 10, 12, 15, 17, 19, 22, 20, 23], [15, 13, 10, 11, 8, 5, 3, 1, 4, 7, 9, 12, 14, 17, 16, 19, 20, 18]⟩,
  ⟨21, 18, 3, 0, 3, [[0, 1, 3], [2, 3, 6, 5, 4], [6, 7, 10, 9, 8], [11, 12, 13], [14, 15, 16], [17, 18, 19, 21, 20]], [21, 18, 16, 13, 14, 11, 9, 6, 4, 3, 5, 7, 8, 10, 12, 15, 17, 19, 22, 20, 23], [15, 13, 10, 11, 8, 5, 2, 1, 4, 7, 9, 12, 14, 17, 16, 19, 20, 18]⟩,
  ⟨21, 18, 4, 3, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 21, 20]], [21, 18, 16, 13, 11, 8, 9, 6, 3, 4, 5, 7, 10, 12, 15, 14, 17, 19, 22, 20, 23], [16, 14, 11, 12, 9, 7, 4, 1, 3, 5, 8, 10, 13, 15, 18, 17, 20, 19]⟩,
  ⟨21, 18, 5, 1, 1, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7], [8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 19, 21, 20]], [21, 18, 16, 13, 14, 11, 9, 6, 4, 3, 5, 8, 7, 10, 12, 15, 17, 19, 22, 20, 23], [15, 13, 10, 11, 8, 6, 3, 1, 4, 7, 9, 12, 14, 17, 16, 19, 20, 18]⟩,
  ⟨21, 18, 8, 0, 0, [[0, 1, 3], [2, 3, 4], [5, 6, 7], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21]], [21, 18, 15, 16, 13, 11, 8, 6, 3, 5, 4, 7, 10, 9, 12, 14, 17, 19, 22, 20, 23], [17, 15, 12, 13, 10, 8, 5, 2, 1, 4, 6, 9, 11, 14, 16, 19, 18, 20]⟩,
  ⟨21, 19, 0, 2, 3, [[0, 1, 2, 3], [2, 4, 6, 5], [7, 8, 11, 10, 9], [12, 13, 16, 15, 14], [17, 18, 19, 21, 20]], [21, 18, 16, 14, 13, 11, 9, 8, 6, 3, 4, 5, 7, 10, 12, 15, 17, 19, 22, 20, 23], [15, 13, 10, 8, 5, 3, 1, 4, 7, 6, 9, 12, 11, 14, 17, 16, 19, 20, 18]⟩,
  ⟨21, 19, 1, 0, 4, [[0, 1, 3], [2, 3, 5, 6, 4], [7, 8, 11, 10, 9], [12, 13, 16, 15, 14], [17, 18, 19, 21, 20]], [21, 18, 16, 14, 13, 11, 9, 8, 6, 3, 4, 5, 7, 10, 12, 15, 17, 19, 22, 20, 23], [15, 13, 10, 8, 5, 2, 1, 4, 7, 6, 9, 12, 11, 14, 17, 16, 19, 20, 18]⟩,
  ⟨21, 19, 1, 5, 0, [[0, 1, 2, 3], [2, 4, 5], [6, 7, 8, 9], [10, 11, 12, 13], [14, 15, 16, 17], [18, 19, 21, 20]], [21, 18, 16, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 15, 17, 19, 22, 20, 23], [16, 13, 14, 11, 8, 5, 6, 3, 1, 4, 7, 10, 9, 12, 15, 18, 17, 20, 19]⟩,
  ⟨21, 19, 2, 3, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 19, 21, 20]], [21, 18, 16, 13, 14, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 15, 17, 19, 22, 20, 23], [15, 13, 10, 11, 8, 5, 3, 1, 4, 7, 6, 9, 12, 14, 17, 16, 19, 20, 18]⟩,
  ⟨21, 19, 3, 1, 2, [[0, 1, 2, 3], [2, 4, 5], [6, 7, 10, 9, 8], [11, 12, 13], [14, 15, 16], [17, 18, 19, 21, 20]], [21, 18, 16, 13, 14, 11, 9, 6, 4, 3, 5, 7, 8, 10, 12, 15, 17, 19, 22, 20, 23], [15, 13, 10, 11, 8, 5, 6, 3, 1, 4, 7, 9, 12, 14, 17, 16, 19, 20, 18]⟩,
  ⟨21, 19, 5, 2, 0, [[0, 1, 2, 3], [2, 4, 5], [6, 7, 8], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 21, 20]], [21, 18, 16, 13, 11, 8, 9, 6, 4, 3, 5, 7, 10, 12, 15, 14, 17, 19, 22, 20, 23], [16, 14, 11, 12, 9, 7, 4, 1, 3, 6, 5, 8, 10, 13, 15, 18, 17, 20, 19]⟩,
  ⟨21, 19, 6, 0, 1, [[1, 2, 3], [2, 4, 5], [5, 6, 7], [8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 19, 21, 20]], [21, 18, 16, 13, 14, 11, 9, 6, 4, 3, 5, 8, 7, 10, 12, 15, 17, 19, 22, 20, 23], [15, 13, 10, 11, 8, 6, 3, 0, 1, 4, 7, 9, 12, 14, 17, 16, 19, 20, 18]⟩,
  ⟨21, 20, 0, 3, 2, [[1, 3, 2, 4], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 16, 15, 14], [17, 18, 19, 21, 20]], [21, 18, 16, 14, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 15, 17, 19, 22, 20, 23], [15, 13, 10, 7, 8, 5, 2, 1, 0, 3, 6, 9, 12, 11, 14, 17, 16, 19, 20, 18]⟩,
  ⟨21, 20, 1, 1, 3, [[1, 2, 3], [2, 4, 6, 5], [7, 8, 11, 10, 9], [12, 13, 16, 15, 14], [17, 18, 19, 21, 20]], [21, 18, 16, 14, 13, 11, 9, 8, 6, 3, 4, 5, 7, 10, 12, 15, 17, 19, 22, 20, 23], [15, 13, 10, 8, 5, 3, 0, 1, 4, 7, 6, 9, 12, 11, 14, 17, 16, 19, 20, 18]⟩,
  ⟨21, 20, 2, 4, 0, [[1, 3, 2, 4], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 21, 20]], [21, 18, 16, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 15, 14, 17, 19, 22, 20, 23], [16, 14, 11, 12, 9, 6, 3, 0, 1, 2, 5, 8, 7, 10, 13, 15, 18, 17, 20, 19]⟩,
  ⟨21, 20, 3, 2, 1, [[1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 19, 21, 20]], [21, 18, 16, 13, 14, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 15, 17, 19, 22, 20, 23], [15, 13, 10, 11, 8, 5, 3, 0, 1, 4, 7, 6, 9, 12, 14, 17, 16, 19, 20, 18]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk3_valid : rowChunk3.all ShortRow.check = true := by rfl

def rowChunk4 : List ShortRow := [
  ⟨21, 20, 4, 0, 2, [[1, 3, 2, 5, 4], [5, 6, 7], [8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 19, 21, 20]], [21, 18, 16, 13, 14, 11, 9, 6, 4, 3, 5, 8, 7, 10, 12, 15, 17, 19, 22, 20, 23], [15, 13, 10, 11, 8, 6, 3, 0, 1, 2, 4, 7, 9, 12, 14, 17, 16, 19, 20, 18]⟩,
  ⟨21, 20, 6, 1, 0, [[1, 2, 3], [2, 4, 5], [6, 7, 8], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 21, 20]], [21, 18, 16, 13, 11, 8, 9, 6, 4, 3, 5, 7, 10, 12, 15, 14, 17, 19, 22, 20, 23], [16, 14, 11, 12, 9, 7, 4, 1, 0, 3, 6, 5, 8, 10, 13, 15, 18, 17, 20, 19]⟩,
  ⟨21, 21, 0, 4, 1, [[1, 3, 2, 4], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 15, 16], [17, 18, 19, 21, 20]], [21, 18, 16, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 15, 17, 19, 22, 20, 23], [15, 12, 13, 10, 7, 4, 5, 2, 1, 0, 3, 6, 9, 8, 11, 14, 17, 16, 19, 20, 18]⟩,
  ⟨21, 21, 1, 2, 2, [[1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 16, 15, 14], [17, 18, 19, 21, 20]], [21, 18, 16, 14, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 15, 17, 19, 22, 20, 23], [15, 13, 10, 7, 8, 5, 2, 4, 1, 0, 3, 6, 9, 12, 11, 14, 17, 16, 19, 20, 18]⟩,
  ⟨21, 21, 2, 0, 3, [[1, 3, 2, 5, 4], [6, 7, 10, 9, 8], [11, 12, 13], [14, 15, 16], [17, 18, 19, 21, 20]], [21, 18, 16, 13, 14, 11, 9, 6, 4, 3, 5, 7, 8, 10, 12, 15, 17, 19, 22, 20, 23], [15, 13, 10, 11, 8, 5, 6, 3, 0, 1, 2, 4, 7, 9, 12, 14, 17, 16, 19, 20, 18]⟩,
  ⟨21, 21, 3, 3, 0, [[1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 21, 20]], [21, 18, 16, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 15, 14, 17, 19, 22, 20, 23], [16, 14, 11, 12, 9, 6, 3, 0, 1, 4, 2, 5, 8, 7, 10, 13, 15, 18, 17, 20, 19]⟩,
  ⟨21, 21, 4, 1, 1, [[1, 3, 2, 4], [5, 6, 7], [8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 19, 21, 20]], [21, 18, 16, 13, 14, 11, 9, 6, 4, 3, 5, 8, 7, 10, 12, 15, 17, 19, 22, 20, 23], [15, 13, 10, 11, 8, 6, 3, 0, 1, 2, 5, 4, 7, 9, 12, 14, 17, 16, 19, 20, 18]⟩,
  ⟨21, 21, 7, 0, 0, [[0, 1, 3], [2, 4, 5], [18, 19, 20], [6, 7, 8], [9, 10, 11], [12, 13, 14], [15, 16, 17]], [21, 18, 16, 13, 11, 8, 9, 6, 4, 3, 5, 7, 10, 12, 15, 14, 17, 19, 22, 20, 23], [1, 2, 3, 6, 5, 8, 10, 13, 15, 18, 17, 20, 21, 19, 16, 14, 11, 12, 9, 7, 4]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk4_valid : rowChunk4.all ShortRow.check = true := by rfl

def shortTable : List ShortRow := rowChunk0 ++ rowChunk1 ++ rowChunk2 ++ rowChunk3 ++ rowChunk4

theorem shortTable_valid :
    shortTable.all ShortRow.check = true := by
  simp [shortTable, List.all_append, rowChunk0_valid, rowChunk1_valid, rowChunk2_valid, rowChunk3_valid, rowChunk4_valid]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem shortTable_exact_keys :
    shortTable.map ShortRow.key = shortKeys 20 21 := by decide

theorem short_gap_base {n k x y z : ℕ} (hlo : 20 ≤ n) (hhi : n ≤ 21)
    (hk : 6 ≤ k) (hle : k ≤ n) (hgap : n ≤ k + 5)
    (hwt : 3*x + 4*y + 5*z + k = 2*n) :
    ∃ r : ShortRow, r.key = (n,k,x,y,z) ∧ r.Valid := by
  have hm := mem_shortKeys hlo hhi hk hle hgap hwt
  rw [← shortTable_exact_keys] at hm
  rcases List.mem_map.mp hm with ⟨r, hr, hkey⟩
  exact ⟨r, hkey, ShortRow.ofCheck ((List.all_eq_true.mp shortTable_valid) r hr)⟩


end WidthThreeSplice.Base20_21

namespace WidthThreeSplice.Base22_23
def rowChunk0 : List ShortRow := [
  ⟨22, 17, 0, 3, 3, [[0, 1, 2, 3], [1, 3, 6, 5, 4], [6, 7, 8, 9], [9, 10, 11, 12], [13, 14, 17, 16, 15], [18, 19, 20, 22, 21]], [22, 19, 17, 15, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 16, 18, 20, 23, 21, 24], [16, 14, 11, 8, 5, 2, 4, 7, 10, 13, 12, 15, 18, 17, 20, 21, 19]⟩,
  ⟨22, 17, 1, 1, 4, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 9, 8, 7], [9, 10, 13, 12, 11], [13, 14, 17, 16, 15], [18, 19, 20, 22, 21]], [22, 19, 17, 15, 14, 12, 9, 7, 6, 4, 3, 5, 8, 10, 11, 13, 16, 18, 20, 23, 21, 24], [16, 14, 11, 8, 6, 3, 1, 4, 7, 10, 12, 15, 18, 17, 20, 21, 19]⟩,
  ⟨22, 17, 1, 6, 0, [[0, 1, 3], [1, 2, 3, 4], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 17, 18], [19, 20, 22, 21]], [22, 19, 17, 15, 13, 11, 9, 7, 4, 5, 3, 6, 8, 10, 12, 14, 16, 18, 20, 23, 21, 24], [17, 14, 15, 12, 9, 6, 7, 5, 8, 11, 10, 13, 16, 19, 18, 21, 20]⟩,
  ⟨22, 17, 2, 4, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11, 12], [12, 13, 14], [15, 16, 17], [18, 19, 20, 22, 21]], [22, 19, 17, 14, 15, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 16, 18, 20, 23, 21, 24], [16, 14, 11, 8, 5, 3, 1, 4, 7, 10, 13, 15, 18, 17, 20, 21, 19]⟩,
  ⟨22, 17, 3, 2, 2, [[0, 1, 3], [1, 2, 3, 4], [2, 4, 6, 5], [7, 8, 11, 10, 9], [12, 13, 14], [15, 16, 17], [18, 19, 20, 22, 21]], [22, 19, 17, 14, 15, 12, 10, 7, 4, 5, 3, 6, 8, 9, 11, 13, 16, 18, 20, 23, 21, 24], [16, 14, 11, 12, 9, 6, 7, 5, 8, 10, 13, 15, 18, 17, 20, 21, 19]⟩,
  ⟨22, 17, 4, 0, 3, [[0, 1, 4, 2, 3], [1, 2, 5, 6, 3], [6, 7, 8], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20, 22, 21]], [22, 19, 17, 14, 15, 12, 10, 7, 5, 3, 4, 6, 9, 8, 11, 13, 16, 18, 20, 23, 21, 24], [16, 14, 11, 12, 9, 7, 4, 5, 8, 10, 13, 15, 18, 17, 20, 21, 19]⟩,
  ⟨22, 17, 5, 3, 0, [[0, 1, 3], [1, 2, 3, 4], [2, 4, 6, 5], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 22, 21]], [22, 19, 17, 14, 12, 9, 10, 7, 4, 5, 3, 6, 8, 11, 13, 16, 15, 18, 20, 23, 21, 24], [17, 15, 12, 13, 10, 8, 5, 7, 6, 9, 11, 14, 16, 19, 18, 21, 20]⟩,
  ⟨22, 17, 6, 1, 1, [[0, 1, 3], [1, 2, 4], [2, 3, 6, 5], [6, 7, 8], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20, 22, 21]], [22, 19, 17, 14, 15, 12, 10, 7, 5, 3, 4, 6, 9, 8, 11, 13, 16, 18, 20, 23, 21, 24], [16, 14, 11, 12, 9, 7, 4, 5, 8, 10, 13, 15, 18, 17, 20, 21, 19]⟩,
  ⟨22, 17, 9, 0, 0, [[0, 1, 3], [1, 2, 4], [4, 5, 6], [7, 8, 9], [9, 10, 11], [12, 13, 14], [14, 15, 16], [17, 18, 19], [20, 21, 22]], [22, 19, 16, 17, 14, 11, 12, 9, 6, 7, 4, 3, 5, 8, 10, 13, 15, 18, 20, 23, 21, 24], [18, 16, 13, 11, 8, 6, 3, 2, 5, 7, 10, 12, 15, 17, 20, 19, 21]⟩,
  ⟨22, 18, 0, 4, 2, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11, 12], [13, 14, 17, 16, 15], [18, 19, 20, 22, 21]], [22, 19, 17, 15, 14, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 16, 18, 20, 23, 21, 24], [16, 14, 11, 8, 5, 3, 1, 4, 7, 10, 13, 12, 15, 18, 17, 20, 21, 19]⟩,
  ⟨22, 18, 1, 2, 3, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [8, 9, 12, 11, 10], [13, 14, 17, 16, 15], [18, 19, 20, 22, 21]], [22, 19, 17, 15, 14, 12, 10, 9, 7, 5, 3, 4, 6, 8, 11, 13, 16, 18, 20, 23, 21, 24], [16, 14, 11, 9, 6, 3, 1, 4, 7, 10, 13, 12, 15, 18, 17, 20, 21, 19]⟩,
  ⟨22, 18, 2, 0, 4, [[0, 1, 4, 2, 3], [1, 2, 5, 6, 3], [7, 8, 11, 10, 9], [12, 13, 14], [15, 16, 17], [18, 19, 20, 22, 21]], [22, 19, 17, 14, 15, 12, 10, 7, 5, 3, 4, 6, 8, 9, 11, 13, 16, 18, 20, 23, 21, 24], [16, 14, 11, 12, 9, 6, 7, 4, 5, 8, 10, 13, 15, 18, 17, 20, 21, 19]⟩,
  ⟨22, 18, 2, 5, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 22, 21]], [22, 19, 17, 14, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 16, 15, 18, 20, 23, 21, 24], [17, 15, 12, 13, 10, 7, 4, 1, 3, 5, 8, 11, 14, 16, 19, 18, 21, 20]⟩,
  ⟨22, 18, 3, 3, 1, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [8, 9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20, 22, 21]], [22, 19, 17, 14, 15, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 16, 18, 20, 23, 21, 24], [16, 14, 11, 12, 9, 6, 3, 1, 4, 7, 10, 13, 15, 18, 17, 20, 21, 19]⟩,
  ⟨22, 18, 4, 1, 2, [[0, 1, 2, 3], [1, 3, 6, 5, 4], [6, 7, 8], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20, 22, 21]], [22, 19, 17, 14, 15, 12, 10, 7, 5, 3, 4, 6, 9, 8, 11, 13, 16, 18, 20, 23, 21, 24], [16, 14, 11, 12, 9, 7, 4, 2, 5, 8, 10, 13, 15, 18, 17, 20, 21, 19]⟩,
  ⟨22, 18, 6, 2, 0, [[0, 1, 3], [1, 2, 3, 4], [5, 6, 7], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 22, 21]], [22, 19, 17, 14, 12, 9, 10, 7, 4, 5, 3, 6, 8, 11, 13, 16, 15, 18, 20, 23, 21, 24], [17, 15, 12, 13, 10, 8, 5, 2, 4, 6, 9, 11, 14, 16, 19, 18, 21, 20]⟩,
  ⟨22, 18, 7, 0, 1, [[0, 1, 3], [1, 2, 4], [2, 3, 5], [6, 7, 8], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20, 22, 21]], [22, 19, 17, 14, 15, 12, 10, 7, 5, 4, 3, 6, 9, 8, 11, 13, 16, 18, 20, 23, 21, 24], [16, 14, 11, 12, 9, 7, 4, 6, 5, 8, 10, 13, 15, 18, 17, 20, 21, 19]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk0_valid : rowChunk0.all ShortRow.check = true := by rfl

def rowChunk1 : List ShortRow := [
  ⟨22, 19, 0, 0, 5, [[0, 1, 4, 2, 3], [4, 5, 8, 7, 6], [8, 9, 12, 11, 10], [13, 14, 17, 16, 15], [18, 19, 20, 22, 21]], [22, 19, 17, 15, 14, 12, 10, 9, 7, 4, 3, 5, 6, 8, 11, 13, 16, 18, 20, 23, 21, 24], [16, 14, 11, 9, 6, 3, 1, 2, 5, 7, 10, 13, 12, 15, 18, 17, 20, 21, 19]⟩,
  ⟨22, 19, 0, 5, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [10, 11, 12, 13], [14, 15, 16, 17], [18, 19, 20, 22, 21]], [22, 19, 17, 15, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 14, 16, 18, 20, 23, 21, 24], [16, 13, 14, 11, 8, 5, 3, 1, 4, 7, 10, 9, 12, 15, 18, 17, 20, 21, 19]⟩,
  ⟨22, 19, 1, 3, 2, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 17, 16, 15], [18, 19, 20, 22, 21]], [22, 19, 17, 15, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 16, 18, 20, 23, 21, 24], [16, 14, 11, 8, 9, 6, 3, 1, 4, 7, 10, 13, 12, 15, 18, 17, 20, 21, 19]⟩,
  ⟨22, 19, 2, 1, 3, [[0, 1, 2, 3], [1, 3, 5, 6, 4], [7, 8, 11, 10, 9], [12, 13, 14], [15, 16, 17], [18, 19, 20, 22, 21]], [22, 19, 17, 14, 15, 12, 10, 7, 5, 4, 3, 6, 8, 9, 11, 13, 16, 18, 20, 23, 21, 24], [16, 14, 11, 12, 9, 6, 7, 4, 2, 5, 8, 10, 13, 15, 18, 17, 20, 21, 19]⟩,
  ⟨22, 19, 3, 4, 0, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 22, 21]], [22, 19, 17, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 16, 15, 18, 20, 23, 21, 24], [17, 15, 12, 13, 10, 7, 4, 1, 3, 6, 9, 8, 11, 14, 16, 19, 18, 21, 20]⟩,
  ⟨22, 19, 4, 2, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20, 22, 21]], [22, 19, 17, 14, 15, 12, 10, 7, 5, 4, 3, 6, 9, 8, 11, 13, 16, 18, 20, 23, 21, 24], [16, 14, 11, 12, 9, 7, 4, 1, 3, 5, 8, 10, 13, 15, 18, 17, 20, 21, 19]⟩,
  ⟨22, 19, 5, 0, 2, [[0, 1, 3], [2, 3, 6, 5, 4], [6, 7, 8], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20, 22, 21]], [22, 19, 17, 14, 15, 12, 10, 7, 5, 3, 4, 6, 9, 8, 11, 13, 16, 18, 20, 23, 21, 24], [16, 14, 11, 12, 9, 7, 4, 1, 2, 5, 8, 10, 13, 15, 18, 17, 20, 21, 19]⟩,
  ⟨22, 19, 7, 1, 0, [[0, 1, 3], [2, 3, 4], [5, 6, 7], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 22, 21]], [22, 19, 17, 14, 12, 9, 10, 7, 4, 5, 3, 6, 8, 11, 13, 16, 15, 18, 20, 23, 21, 24], [17, 15, 12, 13, 10, 8, 5, 2, 1, 4, 6, 9, 11, 14, 16, 19, 18, 21, 20]⟩,
  ⟨22, 20, 0, 1, 4, [[1, 3, 2, 4], [4, 5, 8, 7, 6], [8, 9, 12, 11, 10], [13, 14, 17, 16, 15], [18, 19, 20, 22, 21]], [22, 19, 17, 15, 14, 12, 10, 9, 7, 4, 3, 5, 6, 8, 11, 13, 16, 18, 20, 23, 21, 24], [16, 14, 11, 9, 6, 3, 0, 1, 2, 5, 7, 10, 13, 12, 15, 18, 17, 20, 21, 19]⟩,
  ⟨22, 20, 0, 6, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 17, 18], [19, 20, 22, 21]], [22, 19, 17, 15, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 14, 16, 18, 20, 23, 21, 24], [17, 14, 15, 12, 9, 6, 7, 4, 1, 3, 5, 8, 11, 10, 13, 16, 19, 18, 21, 20]⟩,
  ⟨22, 20, 1, 4, 1, [[0, 1, 2, 3], [2, 4, 5], [6, 7, 8, 9], [10, 11, 12, 13], [14, 15, 16, 17], [18, 19, 20, 22, 21]], [22, 19, 17, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 16, 18, 20, 23, 21, 24], [16, 13, 14, 11, 8, 5, 6, 3, 1, 4, 7, 10, 9, 12, 15, 18, 17, 20, 21, 19]⟩,
  ⟨22, 20, 2, 2, 2, [[0, 1, 2, 3], [2, 4, 6, 5], [7, 8, 11, 10, 9], [12, 13, 14], [15, 16, 17], [18, 19, 20, 22, 21]], [22, 19, 17, 14, 15, 12, 10, 7, 5, 4, 3, 6, 8, 9, 11, 13, 16, 18, 20, 23, 21, 24], [16, 14, 11, 12, 9, 6, 7, 4, 1, 3, 5, 8, 10, 13, 15, 18, 17, 20, 21, 19]⟩,
  ⟨22, 20, 3, 0, 3, [[0, 1, 3], [2, 3, 5, 6, 4], [7, 8, 11, 10, 9], [12, 13, 14], [15, 16, 17], [18, 19, 20, 22, 21]], [22, 19, 17, 14, 15, 12, 10, 7, 5, 4, 3, 6, 8, 9, 11, 13, 16, 18, 20, 23, 21, 24], [16, 14, 11, 12, 9, 6, 7, 4, 1, 2, 5, 8, 10, 13, 15, 18, 17, 20, 21, 19]⟩,
  ⟨22, 20, 4, 3, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 22, 21]], [22, 19, 17, 14, 12, 9, 10, 7, 5, 4, 3, 6, 8, 11, 13, 16, 15, 18, 20, 23, 21, 24], [17, 15, 12, 13, 10, 8, 5, 3, 1, 4, 7, 6, 9, 11, 14, 16, 19, 18, 21, 20]⟩,
  ⟨22, 20, 5, 1, 1, [[0, 1, 2, 3], [2, 4, 5], [6, 7, 8], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20, 22, 21]], [22, 19, 17, 14, 15, 12, 10, 7, 5, 3, 4, 6, 9, 8, 11, 13, 16, 18, 20, 23, 21, 24], [16, 14, 11, 12, 9, 7, 4, 1, 3, 6, 5, 8, 10, 13, 15, 18, 17, 20, 21, 19]⟩,
  ⟨22, 20, 8, 0, 0, [[1, 2, 3], [4, 5, 6], [7, 8, 9], [9, 10, 11], [12, 13, 14], [14, 15, 16], [17, 18, 19], [20, 21, 22]], [22, 19, 16, 17, 14, 11, 12, 9, 6, 7, 4, 3, 5, 8, 10, 13, 15, 18, 20, 23, 21, 24], [18, 16, 13, 11, 8, 6, 3, 0, 1, 4, 2, 5, 7, 10, 12, 15, 17, 20, 19, 21]⟩,
  ⟨22, 21, 0, 2, 3, [[1, 3, 2, 4], [4, 5, 6, 7], [8, 9, 12, 11, 10], [13, 14, 17, 16, 15], [18, 19, 20, 22, 21]], [22, 19, 17, 15, 14, 12, 10, 9, 7, 5, 3, 4, 6, 8, 11, 13, 16, 18, 20, 23, 21, 24], [16, 14, 11, 9, 6, 3, 0, 1, 2, 5, 8, 7, 10, 13, 12, 15, 18, 17, 20, 21, 19]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk1_valid : rowChunk1.all ShortRow.check = true := by rfl

def rowChunk2 : List ShortRow := [
  ⟨22, 21, 1, 0, 4, [[1, 2, 3], [4, 5, 8, 7, 6], [8, 9, 12, 11, 10], [13, 14, 17, 16, 15], [18, 19, 20, 22, 21]], [22, 19, 17, 15, 14, 12, 10, 9, 7, 4, 3, 5, 6, 8, 11, 13, 16, 18, 20, 23, 21, 24], [16, 14, 11, 9, 6, 3, 0, 1, 4, 2, 5, 7, 10, 13, 12, 15, 18, 17, 20, 21, 19]⟩,
  ⟨22, 21, 1, 5, 0, [[1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 17, 18], [19, 20, 22, 21]], [22, 19, 17, 15, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 14, 16, 18, 20, 23, 21, 24], [17, 14, 15, 12, 9, 6, 7, 4, 1, 0, 3, 5, 8, 11, 10, 13, 16, 19, 18, 21, 20]⟩,
  ⟨22, 21, 2, 3, 1, [[1, 3, 2, 4], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20, 22, 21]], [22, 19, 17, 14, 15, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 16, 18, 20, 23, 21, 24], [16, 14, 11, 12, 9, 6, 3, 0, 1, 2, 5, 8, 7, 10, 13, 15, 18, 17, 20, 21, 19]⟩,
  ⟨22, 21, 3, 1, 2, [[1, 2, 3], [2, 4, 6, 5], [7, 8, 11, 10, 9], [12, 13, 14], [15, 16, 17], [18, 19, 20, 22, 21]], [22, 19, 17, 14, 15, 12, 10, 7, 5, 4, 3, 6, 8, 9, 11, 13, 16, 18, 20, 23, 21, 24], [16, 14, 11, 12, 9, 6, 7, 4, 1, 0, 3, 5, 8, 10, 13, 15, 18, 17, 20, 21, 19]⟩,
  ⟨22, 21, 5, 2, 0, [[1, 2, 3], [2, 4, 6, 5], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 22, 21]], [22, 19, 17, 14, 12, 9, 10, 7, 5, 4, 3, 6, 8, 11, 13, 16, 15, 18, 20, 23, 21, 24], [17, 15, 12, 13, 10, 8, 5, 3, 0, 1, 4, 7, 6, 9, 11, 14, 16, 19, 18, 21, 20]⟩,
  ⟨22, 21, 6, 0, 1, [[1, 2, 3], [2, 4, 5], [6, 7, 8], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20, 22, 21]], [22, 19, 17, 14, 15, 12, 10, 7, 5, 3, 4, 6, 9, 8, 11, 13, 16, 18, 20, 23, 21, 24], [16, 14, 11, 12, 9, 7, 4, 1, 0, 3, 6, 5, 8, 10, 13, 15, 18, 17, 20, 21, 19]⟩,
  ⟨22, 22, 0, 3, 2, [[1, 3, 2, 4], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 17, 16, 15], [18, 19, 20, 22, 21]], [22, 19, 17, 15, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 16, 18, 20, 23, 21, 24], [16, 14, 11, 8, 9, 6, 3, 0, 1, 2, 5, 4, 7, 10, 13, 12, 15, 18, 17, 20, 21, 19]⟩,
  ⟨22, 22, 1, 1, 3, [[1, 2, 3], [4, 5, 6, 7], [8, 9, 12, 11, 10], [13, 14, 17, 16, 15], [18, 19, 20, 22, 21]], [22, 19, 17, 15, 14, 12, 10, 9, 7, 5, 3, 4, 6, 8, 11, 13, 16, 18, 20, 23, 21, 24], [16, 14, 11, 9, 6, 3, 0, 1, 4, 2, 5, 8, 7, 10, 13, 12, 15, 18, 17, 20, 21, 19]⟩,
  ⟨22, 22, 2, 4, 0, [[1, 3, 2, 4], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 22, 21]], [22, 19, 17, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 16, 15, 18, 20, 23, 21, 24], [17, 15, 12, 13, 10, 7, 4, 5, 2, 1, 0, 3, 6, 9, 8, 11, 14, 16, 19, 18, 21, 20]⟩,
  ⟨22, 22, 3, 2, 1, [[1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20, 22, 21]], [22, 19, 17, 14, 15, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 16, 18, 20, 23, 21, 24], [16, 14, 11, 12, 9, 6, 3, 0, 1, 4, 2, 5, 8, 7, 10, 13, 15, 18, 17, 20, 21, 19]⟩,
  ⟨22, 22, 4, 0, 2, [[1, 3, 2, 5, 4], [6, 7, 8], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20, 22, 21]], [22, 19, 17, 14, 15, 12, 10, 7, 5, 3, 4, 6, 9, 8, 11, 13, 16, 18, 20, 23, 21, 24], [16, 14, 11, 12, 9, 7, 4, 2, 1, 0, 3, 6, 5, 8, 10, 13, 15, 18, 17, 20, 21, 19]⟩,
  ⟨22, 22, 6, 1, 0, [[1, 2, 3], [4, 5, 6, 7], [8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22]], [22, 19, 16, 17, 14, 12, 9, 7, 5, 3, 4, 6, 8, 11, 10, 13, 15, 18, 20, 23, 21, 24], [18, 16, 13, 14, 11, 9, 6, 3, 0, 1, 4, 2, 5, 8, 7, 10, 12, 15, 17, 20, 19, 21]⟩,
  ⟨23, 18, 0, 2, 4, [[0, 1, 2, 3], [1, 3, 6, 5, 4], [6, 7, 8, 9], [9, 10, 13, 12, 11], [14, 15, 18, 17, 16], [19, 20, 21, 23, 22]], [23, 20, 18, 16, 15, 13, 11, 10, 8, 6, 4, 3, 5, 7, 9, 12, 14, 17, 19, 21, 24, 22, 25], [17, 15, 12, 10, 7, 4, 2, 5, 8, 11, 14, 13, 16, 19, 18, 21, 22, 20]⟩,
  ⟨23, 18, 0, 7, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11, 12], [12, 13, 14, 15], [16, 17, 18, 19], [20, 21, 23, 22]], [23, 20, 18, 16, 14, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 15, 17, 19, 21, 24, 22, 25], [18, 15, 16, 13, 10, 7, 4, 1, 3, 5, 8, 11, 14, 17, 20, 19, 22, 21]⟩,
  ⟨23, 18, 1, 0, 5, [[0, 1, 3], [2, 3, 6, 5, 4], [6, 7, 10, 9, 8], [10, 11, 14, 13, 12], [14, 15, 18, 17, 16], [19, 20, 21, 23, 22]], [23, 20, 18, 16, 15, 13, 10, 8, 7, 5, 3, 4, 6, 9, 11, 12, 14, 17, 19, 21, 24, 22, 25], [17, 15, 12, 9, 7, 4, 1, 2, 5, 8, 11, 13, 16, 19, 18, 21, 22, 20]⟩,
  ⟨23, 18, 1, 5, 1, [[0, 1, 3], [1, 2, 3, 4], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 17, 18], [19, 20, 21, 23, 22]], [23, 20, 18, 16, 14, 12, 10, 8, 6, 3, 5, 4, 7, 9, 11, 13, 15, 17, 19, 21, 24, 22, 25], [17, 14, 15, 12, 9, 6, 7, 5, 8, 11, 10, 13, 16, 19, 18, 21, 22, 20]⟩,
  ⟨23, 18, 2, 3, 2, [[0, 1, 2, 3], [1, 3, 6, 5, 4], [6, 7, 8, 9], [9, 10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21, 23, 22]], [23, 20, 18, 15, 16, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 17, 19, 21, 24, 22, 25], [17, 15, 12, 13, 10, 7, 4, 2, 5, 8, 11, 14, 16, 19, 18, 21, 22, 20]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk2_valid : rowChunk2.all ShortRow.check = true := by rfl

def rowChunk3 : List ShortRow := [
  ⟨23, 18, 3, 1, 3, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 9, 8, 7], [9, 10, 13, 12, 11], [13, 14, 15], [16, 17, 18], [19, 20, 21, 23, 22]], [23, 20, 18, 15, 16, 13, 11, 10, 8, 5, 3, 4, 6, 7, 9, 12, 14, 17, 19, 21, 24, 22, 25], [17, 15, 12, 10, 7, 4, 1, 3, 6, 8, 11, 14, 16, 19, 18, 21, 22, 20]⟩,
  ⟨23, 18, 4, 4, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11], [12, 13, 14], [14, 15, 16], [17, 18, 19], [20, 21, 23, 22]], [23, 20, 18, 15, 13, 10, 8, 6, 3, 4, 5, 7, 9, 12, 11, 14, 17, 16, 19, 21, 24, 22, 25], [18, 16, 13, 11, 8, 5, 3, 1, 4, 7, 10, 12, 15, 17, 20, 19, 22, 21]⟩,
  ⟨23, 18, 5, 2, 1, [[0, 1, 3], [1, 2, 3, 4], [2, 4, 6, 5], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21, 23, 22]], [23, 20, 18, 15, 16, 13, 11, 8, 6, 3, 5, 4, 7, 10, 9, 12, 14, 17, 19, 21, 24, 22, 25], [17, 15, 12, 13, 10, 8, 5, 7, 6, 9, 11, 14, 16, 19, 18, 21, 22, 20]⟩,
  ⟨23, 18, 6, 0, 2, [[0, 1, 3], [1, 2, 4], [2, 3, 4, 6, 5], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21, 23, 22]], [23, 20, 18, 15, 16, 13, 11, 8, 6, 3, 5, 4, 7, 10, 9, 12, 14, 17, 19, 21, 24, 22, 25], [17, 15, 12, 13, 10, 8, 5, 7, 6, 9, 11, 14, 16, 19, 18, 21, 22, 20]⟩,
  ⟨23, 18, 8, 1, 0, [[0, 1, 3], [1, 2, 4], [4, 5, 6], [7, 8, 9], [9, 10, 11], [12, 13, 14], [14, 15, 16], [17, 18, 19], [20, 21, 23, 22]], [23, 20, 18, 15, 13, 10, 8, 5, 3, 4, 7, 6, 9, 12, 11, 14, 17, 16, 19, 21, 24, 22, 25], [18, 16, 13, 11, 8, 6, 3, 2, 5, 7, 10, 12, 15, 17, 20, 19, 22, 21]⟩,
  ⟨23, 19, 0, 3, 3, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 13, 12, 11], [14, 15, 18, 17, 16], [19, 20, 21, 23, 22]], [23, 20, 18, 16, 15, 13, 11, 10, 8, 6, 3, 4, 5, 7, 9, 12, 14, 17, 19, 21, 24, 22, 25], [17, 15, 12, 10, 7, 4, 1, 3, 5, 8, 11, 14, 13, 16, 19, 18, 21, 22, 20]⟩,
  ⟨23, 19, 1, 1, 4, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 9, 8, 7], [9, 10, 13, 12, 11], [14, 15, 18, 17, 16], [19, 20, 21, 23, 22]], [23, 20, 18, 16, 15, 13, 11, 10, 8, 5, 3, 4, 6, 7, 9, 12, 14, 17, 19, 21, 24, 22, 25], [17, 15, 12, 10, 7, 4, 1, 3, 6, 8, 11, 14, 13, 16, 19, 18, 21, 22, 20]⟩,
  ⟨23, 19, 1, 6, 0, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [8, 9, 10, 11], [12, 13, 14, 15], [16, 17, 18, 19], [20, 21, 23, 22]], [23, 20, 18, 16, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 24, 22, 25], [18, 15, 16, 13, 10, 7, 4, 1, 3, 6, 9, 12, 11, 14, 17, 20, 19, 22, 21]⟩,
  ⟨23, 19, 2, 4, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21, 23, 22]], [23, 20, 18, 15, 16, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 14, 17, 19, 21, 24, 22, 25], [17, 15, 12, 13, 10, 7, 4, 1, 3, 5, 8, 11, 14, 16, 19, 18, 21, 22, 20]⟩,
  ⟨23, 19, 3, 2, 2, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [8, 9, 12, 11, 10], [13, 14, 15], [16, 17, 18], [19, 20, 21, 23, 22]], [23, 20, 18, 15, 16, 13, 11, 8, 6, 4, 3, 5, 7, 9, 10, 12, 14, 17, 19, 21, 24, 22, 25], [17, 15, 12, 13, 10, 7, 4, 1, 3, 6, 9, 11, 14, 16, 19, 18, 21, 22, 20]⟩,
  ⟨23, 19, 4, 0, 3, [[0, 1, 4, 2, 3], [1, 2, 5, 6, 3], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21, 23, 22]], [23, 20, 18, 15, 16, 13, 11, 8, 6, 4, 3, 5, 7, 10, 9, 12, 14, 17, 19, 21, 24, 22, 25], [17, 15, 12, 13, 10, 8, 5, 4, 7, 6, 9, 11, 14, 16, 19, 18, 21, 22, 20]⟩,
  ⟨23, 19, 5, 3, 0, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 23, 22]], [23, 20, 18, 15, 13, 10, 11, 8, 6, 4, 3, 5, 7, 9, 12, 14, 17, 16, 19, 21, 24, 22, 25], [18, 16, 13, 14, 11, 9, 6, 3, 1, 4, 7, 10, 12, 15, 17, 20, 19, 22, 21]⟩,
  ⟨23, 19, 6, 1, 1, [[0, 1, 3], [1, 2, 3, 4], [5, 6, 7], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21, 23, 22]], [23, 20, 18, 15, 16, 13, 11, 8, 6, 3, 5, 4, 7, 10, 9, 12, 14, 17, 19, 21, 24, 22, 25], [17, 15, 12, 13, 10, 8, 5, 2, 4, 6, 9, 11, 14, 16, 19, 18, 21, 22, 20]⟩,
  ⟨23, 19, 9, 0, 0, [[0, 1, 3], [1, 2, 4], [4, 5, 6], [7, 8, 9], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23]], [23, 20, 17, 18, 15, 13, 10, 8, 5, 3, 4, 7, 6, 9, 12, 11, 14, 16, 19, 21, 24, 22, 25], [19, 17, 14, 15, 12, 10, 7, 5, 2, 3, 6, 8, 11, 13, 16, 18, 21, 20, 22]⟩,
  ⟨23, 20, 0, 4, 2, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [10, 11, 12, 13], [14, 15, 18, 17, 16], [19, 20, 21, 23, 22]], [23, 20, 18, 16, 15, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 14, 17, 19, 21, 24, 22, 25], [17, 15, 12, 9, 10, 7, 4, 1, 3, 5, 8, 11, 14, 13, 16, 19, 18, 21, 22, 20]⟩,
  ⟨23, 20, 1, 2, 3, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [9, 10, 13, 12, 11], [14, 15, 18, 17, 16], [19, 20, 21, 23, 22]], [23, 20, 18, 16, 15, 13, 11, 10, 8, 6, 4, 3, 5, 7, 9, 12, 14, 17, 19, 21, 24, 22, 25], [17, 15, 12, 10, 7, 4, 1, 3, 6, 9, 8, 11, 14, 13, 16, 19, 18, 21, 22, 20]⟩,
  ⟨23, 20, 2, 0, 4, [[0, 1, 4, 2, 3], [4, 5, 8, 7, 6], [8, 9, 12, 11, 10], [13, 14, 15], [16, 17, 18], [19, 20, 21, 23, 22]], [23, 20, 18, 15, 16, 13, 11, 8, 6, 5, 3, 4, 7, 9, 10, 12, 14, 17, 19, 21, 24, 22, 25], [17, 15, 12, 13, 10, 7, 5, 2, 1, 3, 6, 9, 11, 14, 16, 19, 18, 21, 22, 20]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk3_valid : rowChunk3.all ShortRow.check = true := by rfl

def rowChunk4 : List ShortRow := [
  ⟨23, 20, 2, 5, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [10, 11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 23, 22]], [23, 20, 18, 15, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 14, 17, 16, 19, 21, 24, 22, 25], [18, 16, 13, 14, 11, 8, 5, 3, 1, 4, 7, 10, 9, 12, 15, 17, 20, 19, 22, 21]⟩,
  ⟨23, 20, 3, 3, 1, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21, 23, 22]], [23, 20, 18, 15, 16, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 17, 19, 21, 24, 22, 25], [17, 15, 12, 13, 10, 7, 4, 1, 3, 6, 9, 8, 11, 14, 16, 19, 18, 21, 22, 20]⟩,
  ⟨23, 20, 4, 1, 2, [[0, 1, 2, 3], [1, 3, 5, 6, 4], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21, 23, 22]], [23, 20, 18, 15, 16, 13, 11, 8, 6, 3, 4, 5, 7, 10, 9, 12, 14, 17, 19, 21, 24, 22, 25], [17, 15, 12, 13, 10, 8, 5, 2, 4, 7, 6, 9, 11, 14, 16, 19, 18, 21, 22, 20]⟩,
  ⟨23, 20, 6, 2, 0, [[0, 1, 3], [1, 2, 4], [4, 5, 6, 7], [8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 23, 22]], [23, 20, 18, 15, 13, 10, 11, 8, 6, 4, 3, 5, 7, 9, 12, 14, 17, 16, 19, 21, 24, 22, 25], [18, 16, 13, 14, 11, 9, 6, 3, 2, 5, 8, 7, 10, 12, 15, 17, 20, 19, 22, 21]⟩,
  ⟨23, 20, 7, 0, 1, [[0, 1, 3], [2, 3, 4], [5, 6, 7], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21, 23, 22]], [23, 20, 18, 15, 16, 13, 11, 8, 6, 3, 5, 4, 7, 10, 9, 12, 14, 17, 19, 21, 24, 22, 25], [17, 15, 12, 13, 10, 8, 5, 2, 1, 4, 6, 9, 11, 14, 16, 19, 18, 21, 22, 20]⟩,
  ⟨23, 21, 0, 0, 5, [[0, 1, 4, 2, 3], [4, 5, 8, 7, 6], [9, 10, 13, 12, 11], [14, 15, 18, 17, 16], [19, 20, 21, 23, 22]], [23, 20, 18, 16, 15, 13, 11, 10, 8, 6, 5, 3, 4, 7, 9, 12, 14, 17, 19, 21, 24, 22, 25], [17, 15, 12, 10, 7, 5, 2, 1, 3, 6, 9, 8, 11, 14, 13, 16, 19, 18, 21, 22, 20]⟩,
  ⟨23, 21, 0, 5, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 17, 18], [19, 20, 21, 23, 22]], [23, 20, 18, 16, 14, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 15, 17, 19, 21, 24, 22, 25], [17, 14, 15, 12, 9, 6, 7, 4, 1, 3, 5, 8, 11, 10, 13, 16, 19, 18, 21, 22, 20]⟩,
  ⟨23, 21, 1, 3, 2, [[0, 1, 2, 3], [2, 4, 5], [6, 7, 8, 9], [10, 11, 12, 13], [14, 15, 18, 17, 16], [19, 20, 21, 23, 22]], [23, 20, 18, 16, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 17, 19, 21, 24, 22, 25], [17, 15, 12, 9, 10, 7, 4, 1, 3, 6, 5, 8, 11, 14, 13, 16, 19, 18, 21, 22, 20]⟩,
  ⟨23, 21, 2, 1, 3, [[1, 3, 2, 4], [4, 5, 8, 7, 6], [8, 9, 12, 11, 10], [13, 14, 15], [16, 17, 18], [19, 20, 21, 23, 22]], [23, 20, 18, 15, 16, 13, 11, 8, 6, 5, 3, 4, 7, 9, 10, 12, 14, 17, 19, 21, 24, 22, 25], [17, 15, 12, 13, 10, 7, 5, 2, 1, 0, 3, 6, 9, 11, 14, 16, 19, 18, 21, 22, 20]⟩,
  ⟨23, 21, 3, 4, 0, [[0, 1, 2, 3], [2, 4, 5], [6, 7, 8, 9], [10, 11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 23, 22]], [23, 20, 18, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 17, 16, 19, 21, 24, 22, 25], [18, 16, 13, 14, 11, 8, 5, 6, 3, 1, 4, 7, 10, 9, 12, 15, 17, 20, 19, 22, 21]⟩,
  ⟨23, 21, 4, 2, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21, 23, 22]], [23, 20, 18, 15, 16, 13, 11, 8, 6, 3, 4, 5, 7, 10, 9, 12, 14, 17, 19, 21, 24, 22, 25], [17, 15, 12, 13, 10, 8, 5, 3, 1, 4, 7, 6, 9, 11, 14, 16, 19, 18, 21, 22, 20]⟩,
  ⟨23, 21, 5, 0, 2, [[0, 1, 3], [2, 3, 5, 6, 4], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21, 23, 22]], [23, 20, 18, 15, 16, 13, 11, 8, 6, 3, 4, 5, 7, 10, 9, 12, 14, 17, 19, 21, 24, 22, 25], [17, 15, 12, 13, 10, 8, 5, 2, 1, 4, 7, 6, 9, 11, 14, 16, 19, 18, 21, 22, 20]⟩,
  ⟨23, 21, 7, 1, 0, [[1, 2, 3], [4, 5, 6], [7, 8, 9], [9, 10, 11], [12, 13, 14], [14, 15, 16], [17, 18, 19], [20, 21, 23, 22]], [23, 20, 18, 15, 13, 10, 8, 5, 3, 4, 7, 6, 9, 12, 11, 14, 17, 16, 19, 21, 24, 22, 25], [18, 16, 13, 11, 8, 6, 3, 0, 1, 4, 2, 5, 7, 10, 12, 15, 17, 20, 19, 22, 21]⟩,
  ⟨23, 22, 0, 1, 4, [[1, 3, 2, 4], [4, 5, 8, 7, 6], [9, 10, 13, 12, 11], [14, 15, 18, 17, 16], [19, 20, 21, 23, 22]], [23, 20, 18, 16, 15, 13, 11, 10, 8, 6, 5, 3, 4, 7, 9, 12, 14, 17, 19, 21, 24, 22, 25], [17, 15, 12, 10, 7, 5, 2, 1, 0, 3, 6, 9, 8, 11, 14, 13, 16, 19, 18, 21, 22, 20]⟩,
  ⟨23, 22, 0, 6, 0, [[1, 3, 2, 4], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14, 15], [16, 17, 18, 19], [20, 21, 23, 22]], [23, 20, 18, 16, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 24, 22, 25], [18, 15, 16, 13, 10, 7, 8, 5, 2, 1, 0, 3, 6, 9, 12, 11, 14, 17, 20, 19, 22, 21]⟩,
  ⟨23, 22, 1, 4, 1, [[1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 17, 18], [19, 20, 21, 23, 22]], [23, 20, 18, 16, 14, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 15, 17, 19, 21, 24, 22, 25], [17, 14, 15, 12, 9, 6, 7, 4, 1, 0, 3, 5, 8, 11, 10, 13, 16, 19, 18, 21, 22, 20]⟩,
  ⟨23, 22, 2, 2, 2, [[1, 3, 2, 4], [4, 5, 6, 7], [8, 9, 12, 11, 10], [13, 14, 15], [16, 17, 18], [19, 20, 21, 23, 22]], [23, 20, 18, 15, 16, 13, 11, 8, 6, 4, 3, 5, 7, 9, 10, 12, 14, 17, 19, 21, 24, 22, 25], [17, 15, 12, 13, 10, 7, 8, 5, 2, 1, 0, 3, 6, 9, 11, 14, 16, 19, 18, 21, 22, 20]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk4_valid : rowChunk4.all ShortRow.check = true := by rfl

def rowChunk5 : List ShortRow := [
  ⟨23, 22, 3, 0, 3, [[1, 2, 3], [4, 5, 8, 7, 6], [8, 9, 12, 11, 10], [13, 14, 15], [16, 17, 18], [19, 20, 21, 23, 22]], [23, 20, 18, 15, 16, 13, 11, 8, 6, 5, 3, 4, 7, 9, 10, 12, 14, 17, 19, 21, 24, 22, 25], [17, 15, 12, 13, 10, 7, 5, 2, 4, 1, 0, 3, 6, 9, 11, 14, 16, 19, 18, 21, 22, 20]⟩,
  ⟨23, 22, 4, 3, 0, [[1, 3, 2, 4], [4, 5, 6, 7], [8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 23, 22]], [23, 20, 18, 15, 13, 10, 11, 8, 6, 4, 3, 5, 7, 9, 12, 14, 17, 16, 19, 21, 24, 22, 25], [18, 16, 13, 14, 11, 9, 6, 3, 0, 1, 2, 5, 8, 7, 10, 12, 15, 17, 20, 19, 22, 21]⟩,
  ⟨23, 22, 5, 1, 1, [[1, 2, 3], [2, 4, 6, 5], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21, 23, 22]], [23, 20, 18, 15, 16, 13, 11, 8, 6, 3, 4, 5, 7, 10, 9, 12, 14, 17, 19, 21, 24, 22, 25], [17, 15, 12, 13, 10, 8, 5, 3, 0, 1, 4, 7, 6, 9, 11, 14, 16, 19, 18, 21, 22, 20]⟩,
  ⟨23, 22, 8, 0, 0, [[1, 2, 3], [4, 5, 6], [7, 8, 9], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23]], [23, 20, 17, 18, 15, 13, 10, 8, 5, 3, 4, 7, 6, 9, 12, 11, 14, 16, 19, 21, 24, 22, 25], [19, 17, 14, 15, 12, 10, 7, 5, 2, 4, 1, 0, 3, 6, 8, 11, 13, 16, 18, 21, 20, 22]⟩,
  ⟨23, 23, 0, 2, 3, [[1, 3, 2, 4], [5, 6, 7, 8], [9, 10, 13, 12, 11], [14, 15, 18, 17, 16], [19, 20, 21, 23, 22]], [23, 20, 18, 16, 15, 13, 11, 10, 8, 6, 4, 3, 5, 7, 9, 12, 14, 17, 19, 21, 24, 22, 25], [17, 15, 12, 10, 7, 4, 5, 2, 1, 0, 3, 6, 9, 8, 11, 14, 13, 16, 19, 18, 21, 22, 20]⟩,
  ⟨23, 23, 1, 0, 4, [[1, 2, 3], [4, 5, 8, 7, 6], [9, 10, 13, 12, 11], [14, 15, 18, 17, 16], [19, 20, 21, 23, 22]], [23, 20, 18, 16, 15, 13, 11, 10, 8, 6, 5, 3, 4, 7, 9, 12, 14, 17, 19, 21, 24, 22, 25], [17, 15, 12, 10, 7, 5, 2, 4, 1, 0, 3, 6, 9, 8, 11, 14, 13, 16, 19, 18, 21, 22, 20]⟩,
  ⟨23, 23, 1, 5, 0, [[1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14, 15], [16, 17, 18, 19], [20, 21, 23, 22]], [23, 20, 18, 16, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 24, 22, 25], [18, 15, 16, 13, 10, 7, 8, 5, 2, 4, 1, 0, 3, 6, 9, 12, 11, 14, 17, 20, 19, 22, 21]⟩,
  ⟨23, 23, 2, 3, 1, [[1, 3, 2, 4], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21, 23, 22]], [23, 20, 18, 15, 16, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 17, 19, 21, 24, 22, 25], [17, 15, 12, 13, 10, 7, 4, 5, 2, 1, 0, 3, 6, 9, 8, 11, 14, 16, 19, 18, 21, 22, 20]⟩,
  ⟨23, 23, 3, 1, 2, [[1, 2, 3], [4, 5, 6, 7], [8, 9, 12, 11, 10], [13, 14, 15], [16, 17, 18], [19, 20, 21, 23, 22]], [23, 20, 18, 15, 16, 13, 11, 8, 6, 4, 3, 5, 7, 9, 10, 12, 14, 17, 19, 21, 24, 22, 25], [17, 15, 12, 13, 10, 7, 8, 5, 2, 4, 1, 0, 3, 6, 9, 11, 14, 16, 19, 18, 21, 22, 20]⟩,
  ⟨23, 23, 5, 2, 0, [[1, 2, 3], [4, 5, 6, 7], [8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 23, 22]], [23, 20, 18, 15, 13, 10, 11, 8, 6, 4, 3, 5, 7, 9, 12, 14, 17, 16, 19, 21, 24, 22, 25], [18, 16, 13, 14, 11, 9, 6, 3, 0, 1, 4, 2, 5, 8, 7, 10, 12, 15, 17, 20, 19, 22, 21]⟩,
  ⟨23, 23, 6, 0, 1, [[1, 2, 3], [4, 5, 8, 7, 6], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23]], [23, 20, 17, 18, 15, 13, 10, 8, 6, 5, 3, 4, 7, 9, 12, 11, 14, 16, 19, 21, 24, 22, 25], [19, 17, 14, 15, 12, 10, 7, 5, 2, 4, 1, 0, 3, 6, 9, 8, 11, 13, 16, 18, 21, 20, 22]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk5_valid : rowChunk5.all ShortRow.check = true := by rfl

def shortTable : List ShortRow := rowChunk0 ++ rowChunk1 ++ rowChunk2 ++ rowChunk3 ++ rowChunk4 ++ rowChunk5

theorem shortTable_valid :
    shortTable.all ShortRow.check = true := by
  simp [shortTable, List.all_append, rowChunk0_valid, rowChunk1_valid, rowChunk2_valid, rowChunk3_valid, rowChunk4_valid, rowChunk5_valid]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem shortTable_exact_keys :
    shortTable.map ShortRow.key = shortKeys 22 23 := by decide

theorem short_gap_base {n k x y z : ℕ} (hlo : 22 ≤ n) (hhi : n ≤ 23)
    (hk : 6 ≤ k) (hle : k ≤ n) (hgap : n ≤ k + 5)
    (hwt : 3*x + 4*y + 5*z + k = 2*n) :
    ∃ r : ShortRow, r.key = (n,k,x,y,z) ∧ r.Valid := by
  have hm := mem_shortKeys hlo hhi hk hle hgap hwt
  rw [← shortTable_exact_keys] at hm
  rcases List.mem_map.mp hm with ⟨r, hr, hkey⟩
  exact ⟨r, hkey, ShortRow.ofCheck ((List.all_eq_true.mp shortTable_valid) r hr)⟩


end WidthThreeSplice.Base22_23

namespace WidthThreeSplice.Base24_25
def rowChunk0 : List ShortRow := [
  ⟨24, 19, 0, 1, 5, [[0, 1, 2, 3], [1, 3, 6, 5, 4], [6, 7, 10, 9, 8], [10, 11, 14, 13, 12], [15, 16, 19, 18, 17], [20, 21, 22, 24, 23]], [24, 21, 19, 17, 16, 14, 12, 11, 9, 6, 4, 3, 5, 7, 8, 10, 13, 15, 18, 20, 22, 25, 23, 26], [18, 16, 13, 11, 8, 5, 2, 4, 7, 9, 12, 15, 14, 17, 20, 19, 22, 23, 21]⟩,
  ⟨24, 19, 0, 6, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11, 12], [12, 13, 14, 15], [16, 17, 18, 19], [20, 21, 22, 24, 23]], [24, 21, 19, 17, 15, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 14, 16, 18, 20, 22, 25, 23, 26], [18, 15, 16, 13, 10, 7, 4, 1, 3, 5, 8, 11, 14, 17, 20, 19, 22, 23, 21]⟩,
  ⟨24, 19, 1, 4, 2, [[0, 1, 3], [1, 2, 3, 4], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 19, 18, 17], [20, 21, 22, 24, 23]], [24, 21, 19, 17, 16, 14, 12, 10, 8, 6, 3, 5, 4, 7, 9, 11, 13, 15, 18, 20, 22, 25, 23, 26], [18, 16, 13, 10, 11, 8, 5, 7, 6, 9, 12, 15, 14, 17, 20, 19, 22, 23, 21]⟩,
  ⟨24, 19, 2, 2, 3, [[0, 1, 2, 3], [1, 3, 6, 5, 4], [6, 7, 8, 9], [9, 10, 13, 12, 11], [14, 15, 16], [17, 18, 19], [20, 21, 22, 24, 23]], [24, 21, 19, 16, 17, 14, 12, 9, 7, 5, 3, 4, 6, 8, 10, 11, 13, 15, 18, 20, 22, 25, 23, 26], [18, 16, 13, 14, 11, 8, 5, 2, 4, 7, 10, 12, 15, 17, 20, 19, 22, 23, 21]⟩,
  ⟨24, 19, 3, 0, 4, [[0, 1, 3], [2, 3, 6, 5, 4], [6, 7, 10, 9, 8], [10, 11, 14, 13, 12], [14, 15, 16], [17, 18, 19], [20, 21, 22, 24, 23]], [24, 21, 19, 16, 17, 14, 12, 11, 9, 6, 4, 3, 5, 7, 8, 10, 13, 15, 18, 20, 22, 25, 23, 26], [18, 16, 13, 11, 8, 5, 2, 1, 4, 7, 9, 12, 15, 17, 20, 19, 22, 23, 21]⟩,
  ⟨24, 19, 3, 5, 0, [[0, 1, 3], [1, 2, 3, 4], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 24, 23]], [24, 21, 19, 16, 14, 12, 10, 8, 6, 3, 5, 4, 7, 9, 11, 13, 15, 18, 17, 20, 22, 25, 23, 26], [19, 17, 14, 15, 12, 9, 6, 7, 5, 8, 11, 10, 13, 16, 18, 21, 20, 23, 22]⟩,
  ⟨24, 19, 4, 3, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11], [12, 13, 14], [14, 15, 16], [17, 18, 19], [20, 21, 22, 24, 23]], [24, 21, 19, 16, 17, 14, 11, 12, 9, 7, 5, 4, 3, 6, 8, 10, 13, 15, 18, 20, 22, 25, 23, 26], [18, 16, 13, 11, 8, 5, 3, 1, 4, 7, 10, 12, 15, 17, 20, 19, 22, 23, 21]⟩,
  ⟨24, 19, 5, 1, 2, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 9, 8, 7], [9, 10, 11], [12, 13, 14], [14, 15, 16], [17, 18, 19], [20, 21, 22, 24, 23]], [24, 21, 19, 16, 17, 14, 11, 12, 9, 7, 6, 4, 3, 5, 8, 10, 13, 15, 18, 20, 22, 25, 23, 26], [18, 16, 13, 11, 8, 6, 3, 1, 4, 7, 10, 12, 15, 17, 20, 19, 22, 23, 21]⟩,
  ⟨24, 19, 7, 2, 0, [[0, 1, 3], [1, 2, 4], [2, 3, 5], [6, 7, 8, 9], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 24, 23]], [24, 21, 19, 16, 14, 11, 12, 9, 7, 5, 4, 3, 6, 8, 10, 13, 15, 18, 17, 20, 22, 25, 23, 26], [19, 17, 14, 15, 12, 10, 7, 4, 6, 5, 8, 11, 13, 16, 18, 21, 20, 23, 22]⟩,
  ⟨24, 19, 8, 0, 1, [[0, 1, 3], [1, 2, 4], [4, 5, 6], [7, 8, 9], [9, 10, 11], [12, 13, 14], [14, 15, 16], [17, 18, 19], [20, 21, 22, 24, 23]], [24, 21, 19, 16, 17, 14, 11, 12, 9, 6, 7, 4, 3, 5, 8, 10, 13, 15, 18, 20, 22, 25, 23, 26], [18, 16, 13, 11, 8, 6, 3, 2, 5, 7, 10, 12, 15, 17, 20, 19, 22, 23, 21]⟩,
  ⟨24, 20, 0, 2, 4, [[0, 1, 2, 3], [1, 3, 6, 5, 4], [6, 7, 8, 9], [10, 11, 14, 13, 12], [15, 16, 19, 18, 17], [20, 21, 22, 24, 23]], [24, 21, 19, 17, 16, 14, 12, 11, 9, 7, 5, 3, 4, 6, 8, 10, 13, 15, 18, 20, 22, 25, 23, 26], [18, 16, 13, 11, 8, 5, 2, 4, 7, 10, 9, 12, 15, 14, 17, 20, 19, 22, 23, 21]⟩,
  ⟨24, 20, 0, 7, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11, 12], [13, 14, 15, 16], [17, 18, 19, 20], [21, 22, 24, 23]], [24, 21, 19, 17, 15, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 14, 16, 18, 20, 22, 25, 23, 26], [19, 16, 17, 14, 11, 8, 5, 3, 1, 4, 7, 10, 13, 12, 15, 18, 21, 20, 23, 22]⟩,
  ⟨24, 20, 1, 0, 5, [[0, 1, 3], [2, 3, 6, 5, 4], [6, 7, 10, 9, 8], [10, 11, 14, 13, 12], [15, 16, 19, 18, 17], [20, 21, 22, 24, 23]], [24, 21, 19, 17, 16, 14, 12, 11, 9, 6, 4, 3, 5, 7, 8, 10, 13, 15, 18, 20, 22, 25, 23, 26], [18, 16, 13, 11, 8, 5, 2, 1, 4, 7, 9, 12, 15, 14, 17, 20, 19, 22, 23, 21]⟩,
  ⟨24, 20, 1, 5, 1, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [8, 9, 10, 11], [12, 13, 14, 15], [16, 17, 18, 19], [20, 21, 22, 24, 23]], [24, 21, 19, 17, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 25, 23, 26], [18, 15, 16, 13, 10, 7, 4, 1, 3, 6, 9, 12, 11, 14, 17, 20, 19, 22, 23, 21]⟩,
  ⟨24, 20, 2, 3, 2, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 13, 12, 11], [14, 15, 16], [17, 18, 19], [20, 21, 22, 24, 23]], [24, 21, 19, 16, 17, 14, 12, 9, 7, 5, 4, 3, 6, 8, 10, 11, 13, 15, 18, 20, 22, 25, 23, 26], [18, 16, 13, 14, 11, 8, 5, 3, 1, 4, 7, 10, 12, 15, 17, 20, 19, 22, 23, 21]⟩,
  ⟨24, 20, 3, 1, 3, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 9, 8, 7], [9, 10, 13, 12, 11], [14, 15, 16], [17, 18, 19], [20, 21, 22, 24, 23]], [24, 21, 19, 16, 17, 14, 12, 9, 7, 6, 4, 3, 5, 8, 10, 11, 13, 15, 18, 20, 22, 25, 23, 26], [18, 16, 13, 14, 11, 8, 6, 3, 1, 4, 7, 10, 12, 15, 17, 20, 19, 22, 23, 21]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk0_valid : rowChunk0.all ShortRow.check = true := by rfl

def rowChunk1 : List ShortRow := [
  ⟨24, 20, 4, 4, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 24, 23]], [24, 21, 19, 16, 14, 11, 12, 9, 7, 5, 4, 3, 6, 8, 10, 13, 15, 18, 17, 20, 22, 25, 23, 26], [19, 17, 14, 15, 12, 10, 7, 4, 1, 3, 5, 8, 11, 13, 16, 18, 21, 20, 23, 22]⟩,
  ⟨24, 20, 5, 2, 1, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22, 24, 23]], [24, 21, 19, 16, 17, 14, 12, 9, 7, 5, 3, 4, 6, 8, 11, 10, 13, 15, 18, 20, 22, 25, 23, 26], [18, 16, 13, 14, 11, 9, 6, 3, 1, 4, 7, 10, 12, 15, 17, 20, 19, 22, 23, 21]⟩,
  ⟨24, 20, 6, 0, 2, [[0, 1, 3], [1, 2, 4], [4, 5, 8, 7, 6], [8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22, 24, 23]], [24, 21, 19, 16, 17, 14, 12, 9, 7, 4, 3, 5, 6, 8, 11, 10, 13, 15, 18, 20, 22, 25, 23, 26], [18, 16, 13, 14, 11, 9, 6, 3, 2, 5, 7, 10, 12, 15, 17, 20, 19, 22, 23, 21]⟩,
  ⟨24, 20, 8, 1, 0, [[0, 1, 3], [1, 2, 4], [4, 5, 6], [7, 8, 9], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 24, 23]], [24, 21, 19, 16, 14, 11, 12, 9, 6, 7, 4, 3, 5, 8, 10, 13, 15, 18, 17, 20, 22, 25, 23, 26], [19, 17, 14, 15, 12, 10, 7, 5, 2, 3, 6, 8, 11, 13, 16, 18, 21, 20, 23, 22]⟩,
  ⟨24, 21, 0, 3, 3, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [10, 11, 14, 13, 12], [15, 16, 19, 18, 17], [20, 21, 22, 24, 23]], [24, 21, 19, 17, 16, 14, 12, 11, 9, 7, 5, 4, 3, 6, 8, 10, 13, 15, 18, 20, 22, 25, 23, 26], [18, 16, 13, 11, 8, 5, 3, 1, 4, 7, 10, 9, 12, 15, 14, 17, 20, 19, 22, 23, 21]⟩,
  ⟨24, 21, 1, 1, 4, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 9, 8, 7], [10, 11, 14, 13, 12], [15, 16, 19, 18, 17], [20, 21, 22, 24, 23]], [24, 21, 19, 17, 16, 14, 12, 11, 9, 7, 6, 4, 3, 5, 8, 10, 13, 15, 18, 20, 22, 25, 23, 26], [18, 16, 13, 11, 8, 6, 3, 1, 4, 7, 10, 9, 12, 15, 14, 17, 20, 19, 22, 23, 21]⟩,
  ⟨24, 21, 1, 6, 0, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 15, 16], [17, 18, 19, 20], [21, 22, 24, 23]], [24, 21, 19, 17, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 25, 23, 26], [19, 16, 17, 14, 11, 8, 9, 6, 3, 1, 4, 7, 10, 13, 12, 15, 18, 21, 20, 23, 22]⟩,
  ⟨24, 21, 2, 4, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [10, 11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22, 24, 23]], [24, 21, 19, 16, 17, 14, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 15, 18, 20, 22, 25, 23, 26], [18, 16, 13, 14, 11, 8, 5, 3, 1, 4, 7, 10, 9, 12, 15, 17, 20, 19, 22, 23, 21]⟩,
  ⟨24, 21, 3, 2, 2, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [9, 10, 13, 12, 11], [14, 15, 16], [17, 18, 19], [20, 21, 22, 24, 23]], [24, 21, 19, 16, 17, 14, 12, 9, 7, 5, 3, 4, 6, 8, 10, 11, 13, 15, 18, 20, 22, 25, 23, 26], [18, 16, 13, 14, 11, 8, 9, 6, 3, 1, 4, 7, 10, 12, 15, 17, 20, 19, 22, 23, 21]⟩,
  ⟨24, 21, 4, 0, 3, [[0, 1, 4, 2, 3], [4, 5, 8, 7, 6], [8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22, 24, 23]], [24, 21, 19, 16, 17, 14, 12, 9, 7, 4, 3, 5, 6, 8, 11, 10, 13, 15, 18, 20, 22, 25, 23, 26], [18, 16, 13, 14, 11, 9, 6, 3, 1, 2, 5, 7, 10, 12, 15, 17, 20, 19, 22, 23, 21]⟩,
  ⟨24, 21, 5, 3, 0, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 24, 23]], [24, 21, 19, 16, 14, 11, 12, 9, 7, 5, 3, 4, 6, 8, 10, 13, 15, 18, 17, 20, 22, 25, 23, 26], [19, 17, 14, 15, 12, 10, 7, 4, 1, 3, 6, 9, 8, 11, 13, 16, 18, 21, 20, 23, 22]⟩,
  ⟨24, 21, 6, 1, 1, [[0, 1, 3], [1, 2, 4], [4, 5, 6, 7], [8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22, 24, 23]], [24, 21, 19, 16, 17, 14, 12, 9, 7, 5, 3, 4, 6, 8, 11, 10, 13, 15, 18, 20, 22, 25, 23, 26], [18, 16, 13, 14, 11, 9, 6, 3, 2, 5, 8, 7, 10, 12, 15, 17, 20, 19, 22, 23, 21]⟩,
  ⟨24, 21, 9, 0, 0, [[0, 1, 3], [1, 2, 4], [4, 5, 6], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24]], [24, 21, 18, 19, 16, 14, 11, 9, 6, 7, 4, 3, 5, 8, 10, 13, 12, 15, 17, 20, 22, 25, 23, 26], [20, 18, 15, 16, 13, 11, 8, 6, 3, 2, 5, 7, 10, 9, 12, 14, 17, 19, 22, 21, 23]⟩,
  ⟨24, 22, 0, 4, 2, [[0, 1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 19, 18, 17], [20, 21, 22, 24, 23]], [24, 21, 19, 17, 16, 14, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 15, 18, 20, 22, 25, 23, 26], [18, 16, 13, 10, 11, 8, 5, 3, 1, 4, 7, 6, 9, 12, 15, 14, 17, 20, 19, 22, 23, 21]⟩,
  ⟨24, 22, 1, 2, 3, [[0, 1, 2, 3], [2, 4, 5], [6, 7, 8, 9], [10, 11, 14, 13, 12], [15, 16, 19, 18, 17], [20, 21, 22, 24, 23]], [24, 21, 19, 17, 16, 14, 12, 11, 9, 7, 5, 3, 4, 6, 8, 10, 13, 15, 18, 20, 22, 25, 23, 26], [18, 16, 13, 11, 8, 5, 6, 3, 1, 4, 7, 10, 9, 12, 15, 14, 17, 20, 19, 22, 23, 21]⟩,
  ⟨24, 22, 2, 0, 4, [[0, 1, 4, 2, 3], [4, 5, 8, 7, 6], [9, 10, 13, 12, 11], [14, 15, 16], [17, 18, 19], [20, 21, 22, 24, 23]], [24, 21, 19, 16, 17, 14, 12, 9, 7, 4, 3, 5, 6, 8, 10, 11, 13, 15, 18, 20, 22, 25, 23, 26], [18, 16, 13, 14, 11, 8, 9, 6, 3, 1, 2, 5, 7, 10, 12, 15, 17, 20, 19, 22, 23, 21]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk1_valid : rowChunk1.all ShortRow.check = true := by rfl

def rowChunk2 : List ShortRow := [
  ⟨24, 22, 2, 5, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 24, 23]], [24, 21, 19, 16, 14, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 15, 18, 17, 20, 22, 25, 23, 26], [19, 17, 14, 15, 12, 9, 6, 7, 4, 1, 3, 5, 8, 11, 10, 13, 16, 18, 21, 20, 23, 22]⟩,
  ⟨24, 22, 3, 3, 1, [[0, 1, 2, 3], [2, 4, 5], [6, 7, 8, 9], [10, 11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22, 24, 23]], [24, 21, 19, 16, 17, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 15, 18, 20, 22, 25, 23, 26], [18, 16, 13, 14, 11, 8, 5, 6, 3, 1, 4, 7, 10, 9, 12, 15, 17, 20, 19, 22, 23, 21]⟩,
  ⟨24, 22, 4, 1, 2, [[1, 3, 2, 4], [4, 5, 8, 7, 6], [8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22, 24, 23]], [24, 21, 19, 16, 17, 14, 12, 9, 7, 4, 3, 5, 6, 8, 11, 10, 13, 15, 18, 20, 22, 25, 23, 26], [18, 16, 13, 14, 11, 9, 6, 3, 0, 1, 2, 5, 7, 10, 12, 15, 17, 20, 19, 22, 23, 21]⟩,
  ⟨24, 22, 6, 2, 0, [[1, 3, 2, 4], [4, 5, 6], [7, 8, 9], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 24, 23]], [24, 21, 19, 16, 14, 11, 12, 9, 6, 7, 4, 3, 5, 8, 10, 13, 15, 18, 17, 20, 22, 25, 23, 26], [19, 17, 14, 15, 12, 10, 7, 5, 2, 1, 0, 3, 6, 8, 11, 13, 16, 18, 21, 20, 23, 22]⟩,
  ⟨24, 22, 7, 0, 1, [[1, 2, 3], [4, 5, 6], [7, 8, 9], [9, 10, 11], [12, 13, 14], [14, 15, 16], [17, 18, 19], [20, 21, 22, 24, 23]], [24, 21, 19, 16, 17, 14, 11, 12, 9, 6, 7, 4, 3, 5, 8, 10, 13, 15, 18, 20, 22, 25, 23, 26], [18, 16, 13, 11, 8, 6, 3, 0, 1, 4, 2, 5, 7, 10, 12, 15, 17, 20, 19, 22, 23, 21]⟩,
  ⟨24, 23, 0, 0, 5, [[1, 3, 2, 5, 4], [5, 6, 9, 8, 7], [10, 11, 14, 13, 12], [15, 16, 19, 18, 17], [20, 21, 22, 24, 23]], [24, 21, 19, 17, 16, 14, 12, 11, 9, 7, 6, 4, 3, 5, 8, 10, 13, 15, 18, 20, 22, 25, 23, 26], [18, 16, 13, 11, 8, 6, 3, 0, 1, 2, 4, 7, 10, 9, 12, 15, 14, 17, 20, 19, 22, 23, 21]⟩,
  ⟨24, 23, 0, 5, 1, [[1, 3, 2, 4], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14, 15], [16, 17, 18, 19], [20, 21, 22, 24, 23]], [24, 21, 19, 17, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 25, 23, 26], [18, 15, 16, 13, 10, 7, 8, 5, 2, 1, 0, 3, 6, 9, 12, 11, 14, 17, 20, 19, 22, 23, 21]⟩,
  ⟨24, 23, 1, 3, 2, [[1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 19, 18, 17], [20, 21, 22, 24, 23]], [24, 21, 19, 17, 16, 14, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 15, 18, 20, 22, 25, 23, 26], [18, 16, 13, 10, 11, 8, 5, 3, 0, 1, 4, 7, 6, 9, 12, 15, 14, 17, 20, 19, 22, 23, 21]⟩,
  ⟨24, 23, 2, 1, 3, [[1, 3, 2, 4], [4, 5, 8, 7, 6], [9, 10, 13, 12, 11], [14, 15, 16], [17, 18, 19], [20, 21, 22, 24, 23]], [24, 21, 19, 16, 17, 14, 12, 9, 7, 4, 3, 5, 6, 8, 10, 11, 13, 15, 18, 20, 22, 25, 23, 26], [18, 16, 13, 14, 11, 8, 9, 6, 3, 0, 1, 2, 5, 7, 10, 12, 15, 17, 20, 19, 22, 23, 21]⟩,
  ⟨24, 23, 3, 4, 0, [[1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 24, 23]], [24, 21, 19, 16, 14, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 15, 18, 17, 20, 22, 25, 23, 26], [19, 17, 14, 15, 12, 9, 6, 7, 4, 1, 0, 3, 5, 8, 11, 10, 13, 16, 18, 21, 20, 23, 22]⟩,
  ⟨24, 23, 4, 2, 1, [[1, 3, 2, 4], [4, 5, 6, 7], [8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22, 24, 23]], [24, 21, 19, 16, 17, 14, 12, 9, 7, 5, 3, 4, 6, 8, 11, 10, 13, 15, 18, 20, 22, 25, 23, 26], [18, 16, 13, 14, 11, 9, 6, 3, 0, 1, 2, 5, 8, 7, 10, 12, 15, 17, 20, 19, 22, 23, 21]⟩,
  ⟨24, 23, 5, 0, 2, [[1, 2, 3], [4, 5, 8, 7, 6], [8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22, 24, 23]], [24, 21, 19, 16, 17, 14, 12, 9, 7, 4, 3, 5, 6, 8, 11, 10, 13, 15, 18, 20, 22, 25, 23, 26], [18, 16, 13, 14, 11, 9, 6, 3, 0, 1, 4, 2, 5, 7, 10, 12, 15, 17, 20, 19, 22, 23, 21]⟩,
  ⟨24, 23, 7, 1, 0, [[1, 2, 3], [4, 5, 6], [7, 8, 9], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 24, 23]], [24, 21, 19, 16, 14, 11, 12, 9, 6, 7, 4, 3, 5, 8, 10, 13, 15, 18, 17, 20, 22, 25, 23, 26], [19, 17, 14, 15, 12, 10, 7, 5, 2, 4, 1, 0, 3, 6, 8, 11, 13, 16, 18, 21, 20, 23, 22]⟩,
  ⟨24, 24, 0, 1, 4, [[1, 3, 2, 4], [5, 6, 9, 8, 7], [10, 11, 14, 13, 12], [15, 16, 19, 18, 17], [20, 21, 22, 24, 23]], [24, 21, 19, 17, 16, 14, 12, 11, 9, 7, 6, 4, 3, 5, 8, 10, 13, 15, 18, 20, 22, 25, 23, 26], [18, 16, 13, 11, 8, 6, 3, 0, 1, 2, 5, 4, 7, 10, 9, 12, 15, 14, 17, 20, 19, 22, 23, 21]⟩,
  ⟨24, 24, 0, 6, 0, [[1, 3, 2, 4], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 15, 16], [17, 18, 19, 20], [21, 22, 24, 23]], [24, 21, 19, 17, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 25, 23, 26], [19, 16, 17, 14, 11, 8, 9, 6, 3, 0, 1, 2, 5, 4, 7, 10, 13, 12, 15, 18, 21, 20, 23, 22]⟩,
  ⟨24, 24, 1, 4, 1, [[1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14, 15], [16, 17, 18, 19], [20, 21, 22, 24, 23]], [24, 21, 19, 17, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 25, 23, 26], [18, 15, 16, 13, 10, 7, 8, 5, 2, 4, 1, 0, 3, 6, 9, 12, 11, 14, 17, 20, 19, 22, 23, 21]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk2_valid : rowChunk2.all ShortRow.check = true := by rfl

def rowChunk3 : List ShortRow := [
  ⟨24, 24, 2, 2, 2, [[1, 3, 2, 4], [5, 6, 7, 8], [9, 10, 13, 12, 11], [14, 15, 16], [17, 18, 19], [20, 21, 22, 24, 23]], [24, 21, 19, 16, 17, 14, 12, 9, 7, 5, 3, 4, 6, 8, 10, 11, 13, 15, 18, 20, 22, 25, 23, 26], [18, 16, 13, 14, 11, 8, 9, 6, 3, 0, 1, 2, 5, 4, 7, 10, 12, 15, 17, 20, 19, 22, 23, 21]⟩,
  ⟨24, 24, 3, 0, 3, [[1, 2, 3], [4, 5, 8, 7, 6], [9, 10, 13, 12, 11], [14, 15, 16], [17, 18, 19], [20, 21, 22, 24, 23]], [24, 21, 19, 16, 17, 14, 12, 9, 7, 4, 3, 5, 6, 8, 10, 11, 13, 15, 18, 20, 22, 25, 23, 26], [18, 16, 13, 14, 11, 8, 9, 6, 3, 0, 1, 4, 2, 5, 7, 10, 12, 15, 17, 20, 19, 22, 23, 21]⟩,
  ⟨24, 24, 4, 3, 0, [[1, 3, 2, 4], [5, 6, 7, 8], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 24, 23]], [24, 21, 19, 16, 14, 11, 12, 9, 7, 5, 3, 4, 6, 8, 10, 13, 15, 18, 17, 20, 22, 25, 23, 26], [19, 17, 14, 15, 12, 10, 7, 4, 5, 2, 1, 0, 3, 6, 9, 8, 11, 13, 16, 18, 21, 20, 23, 22]⟩,
  ⟨24, 24, 5, 1, 1, [[1, 2, 3], [4, 5, 6, 7], [8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22, 24, 23]], [24, 21, 19, 16, 17, 14, 12, 9, 7, 5, 3, 4, 6, 8, 11, 10, 13, 15, 18, 20, 22, 25, 23, 26], [18, 16, 13, 14, 11, 9, 6, 3, 0, 1, 4, 2, 5, 8, 7, 10, 12, 15, 17, 20, 19, 22, 23, 21]⟩,
  ⟨24, 24, 8, 0, 0, [[1, 2, 3], [4, 5, 6], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24]], [24, 21, 18, 19, 16, 14, 11, 9, 6, 7, 4, 3, 5, 8, 10, 13, 12, 15, 17, 20, 22, 25, 23, 26], [20, 18, 15, 16, 13, 11, 8, 6, 3, 0, 1, 4, 2, 5, 7, 10, 9, 12, 14, 17, 19, 22, 21, 23]⟩,
  ⟨25, 20, 0, 0, 6, [[0, 1, 4, 2, 3], [1, 2, 5, 6, 3], [6, 7, 10, 9, 8], [11, 12, 15, 14, 13], [16, 17, 20, 19, 18], [21, 22, 23, 25, 24]], [25, 22, 20, 18, 17, 15, 13, 12, 10, 8, 7, 5, 3, 4, 6, 9, 11, 14, 16, 19, 21, 23, 26, 24, 27], [19, 17, 14, 12, 9, 7, 4, 5, 8, 11, 10, 13, 16, 15, 18, 21, 20, 23, 24, 22]⟩,
  ⟨25, 20, 0, 5, 2, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11, 12], [12, 13, 14, 15], [16, 17, 20, 19, 18], [21, 22, 23, 25, 24]], [25, 22, 20, 18, 17, 15, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 14, 16, 19, 21, 23, 26, 24, 27], [19, 17, 14, 11, 8, 5, 3, 1, 4, 7, 10, 13, 16, 15, 18, 21, 20, 23, 24, 22]⟩,
  ⟨25, 20, 1, 3, 3, [[0, 1, 3], [1, 2, 3, 4], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 15, 14, 13], [16, 17, 20, 19, 18], [21, 22, 23, 25, 24]], [25, 22, 20, 18, 17, 15, 13, 12, 10, 8, 6, 3, 5, 4, 7, 9, 11, 14, 16, 19, 21, 23, 26, 24, 27], [19, 17, 14, 12, 9, 6, 7, 5, 8, 11, 10, 13, 16, 15, 18, 21, 20, 23, 24, 22]⟩,
  ⟨25, 20, 2, 1, 4, [[0, 1, 2, 3], [1, 3, 6, 5, 4], [6, 7, 10, 9, 8], [10, 11, 14, 13, 12], [15, 16, 17], [18, 19, 20], [21, 22, 23, 25, 24]], [25, 22, 20, 17, 18, 15, 13, 10, 8, 7, 5, 3, 4, 6, 9, 11, 12, 14, 16, 19, 21, 23, 26, 24, 27], [19, 17, 14, 15, 12, 9, 7, 4, 2, 5, 8, 11, 13, 16, 18, 21, 20, 23, 24, 22]⟩,
  ⟨25, 20, 2, 6, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11, 12], [12, 13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 25, 24]], [25, 22, 20, 17, 15, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 14, 16, 19, 18, 21, 23, 26, 24, 27], [20, 18, 15, 16, 13, 10, 7, 4, 1, 3, 5, 8, 11, 14, 17, 19, 22, 21, 24, 23]⟩,
  ⟨25, 20, 3, 4, 1, [[0, 1, 3], [1, 2, 3, 4], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23, 25, 24]], [25, 22, 20, 17, 18, 15, 13, 11, 9, 7, 4, 5, 3, 6, 8, 10, 12, 14, 16, 19, 21, 23, 26, 24, 27], [19, 17, 14, 15, 12, 9, 6, 7, 5, 8, 11, 10, 13, 16, 18, 21, 20, 23, 24, 22]⟩,
  ⟨25, 20, 4, 2, 2, [[0, 1, 2, 3], [1, 3, 6, 5, 4], [6, 7, 8, 9], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23, 25, 24]], [25, 22, 20, 17, 18, 15, 13, 10, 8, 6, 4, 3, 5, 7, 9, 12, 11, 14, 16, 19, 21, 23, 26, 24, 27], [19, 17, 14, 15, 12, 10, 7, 4, 2, 5, 8, 11, 13, 16, 18, 21, 20, 23, 24, 22]⟩,
  ⟨25, 20, 5, 0, 3, [[0, 1, 3], [2, 3, 6, 5, 4], [6, 7, 10, 9, 8], [10, 11, 12], [13, 14, 15], [15, 16, 17], [18, 19, 20], [21, 22, 23, 25, 24]], [25, 22, 20, 17, 18, 15, 12, 13, 10, 8, 7, 5, 3, 4, 6, 9, 11, 14, 16, 19, 21, 23, 26, 24, 27], [19, 17, 14, 12, 9, 7, 4, 1, 2, 5, 8, 11, 13, 16, 18, 21, 20, 23, 24, 22]⟩,
  ⟨25, 20, 6, 3, 0, [[0, 1, 3], [1, 2, 4], [2, 3, 6, 5], [6, 7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 25, 24]], [25, 22, 20, 17, 15, 12, 13, 10, 8, 6, 4, 3, 5, 7, 9, 11, 14, 16, 19, 18, 21, 23, 26, 24, 27], [20, 18, 15, 16, 13, 11, 8, 5, 4, 7, 10, 9, 12, 14, 17, 19, 22, 21, 24, 23]⟩,
  ⟨25, 20, 7, 1, 1, [[0, 1, 3], [1, 2, 4], [2, 3, 5], [6, 7, 8, 9], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23, 25, 24]], [25, 22, 20, 17, 18, 15, 13, 10, 8, 6, 3, 4, 5, 7, 9, 12, 11, 14, 16, 19, 21, 23, 26, 24, 27], [19, 17, 14, 15, 12, 10, 7, 4, 6, 5, 8, 11, 13, 16, 18, 21, 20, 23, 24, 22]⟩,
  ⟨25, 20, 10, 0, 0, [[0, 1, 3], [1, 2, 4], [2, 3, 5], [6, 7, 8], [9, 10, 11], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25]], [25, 22, 19, 20, 17, 15, 12, 10, 7, 5, 4, 3, 6, 9, 8, 11, 14, 13, 16, 18, 21, 23, 26, 24, 27], [21, 19, 16, 17, 14, 12, 9, 7, 4, 6, 5, 8, 10, 13, 15, 18, 20, 23, 22, 24]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk3_valid : rowChunk3.all ShortRow.check = true := by rfl

def rowChunk4 : List ShortRow := [
  ⟨25, 21, 0, 1, 5, [[0, 1, 2, 3], [1, 3, 6, 5, 4], [6, 7, 10, 9, 8], [11, 12, 15, 14, 13], [16, 17, 20, 19, 18], [21, 22, 23, 25, 24]], [25, 22, 20, 18, 17, 15, 13, 12, 10, 8, 7, 5, 3, 4, 6, 9, 11, 14, 16, 19, 21, 23, 26, 24, 27], [19, 17, 14, 12, 9, 7, 4, 2, 5, 8, 11, 10, 13, 16, 15, 18, 21, 20, 23, 24, 22]⟩,
  ⟨25, 21, 0, 6, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11, 12], [13, 14, 15, 16], [17, 18, 19, 20], [21, 22, 23, 25, 24]], [25, 22, 20, 18, 16, 14, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 26, 24, 27], [19, 16, 17, 14, 11, 8, 5, 3, 1, 4, 7, 10, 13, 12, 15, 18, 21, 20, 23, 24, 22]⟩,
  ⟨25, 21, 1, 4, 2, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [8, 9, 10, 11], [12, 13, 14, 15], [16, 17, 20, 19, 18], [21, 22, 23, 25, 24]], [25, 22, 20, 18, 17, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 16, 19, 21, 23, 26, 24, 27], [19, 17, 14, 11, 12, 9, 6, 3, 1, 4, 7, 10, 13, 16, 15, 18, 21, 20, 23, 24, 22]⟩,
  ⟨25, 21, 2, 2, 3, [[0, 1, 2, 3], [1, 3, 6, 5, 4], [6, 7, 8, 9], [10, 11, 14, 13, 12], [15, 16, 17], [18, 19, 20], [21, 22, 23, 25, 24]], [25, 22, 20, 17, 18, 15, 13, 10, 8, 6, 4, 3, 5, 7, 9, 11, 12, 14, 16, 19, 21, 23, 26, 24, 27], [19, 17, 14, 15, 12, 9, 10, 7, 4, 2, 5, 8, 11, 13, 16, 18, 21, 20, 23, 24, 22]⟩,
  ⟨25, 21, 3, 0, 4, [[0, 1, 3], [2, 3, 6, 5, 4], [6, 7, 10, 9, 8], [10, 11, 14, 13, 12], [15, 16, 17], [18, 19, 20], [21, 22, 23, 25, 24]], [25, 22, 20, 17, 18, 15, 13, 10, 8, 7, 5, 3, 4, 6, 9, 11, 12, 14, 16, 19, 21, 23, 26, 24, 27], [19, 17, 14, 15, 12, 9, 7, 4, 1, 2, 5, 8, 11, 13, 16, 18, 21, 20, 23, 24, 22]⟩,
  ⟨25, 21, 3, 5, 0, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [8, 9, 10, 11], [12, 13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 25, 24]], [25, 22, 20, 17, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 16, 19, 18, 21, 23, 26, 24, 27], [20, 18, 15, 16, 13, 10, 7, 4, 1, 3, 6, 9, 12, 11, 14, 17, 19, 22, 21, 24, 23]⟩,
  ⟨25, 21, 4, 3, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23, 25, 24]], [25, 22, 20, 17, 18, 15, 13, 10, 8, 6, 3, 4, 5, 7, 9, 12, 11, 14, 16, 19, 21, 23, 26, 24, 27], [19, 17, 14, 15, 12, 10, 7, 4, 1, 3, 5, 8, 11, 13, 16, 18, 21, 20, 23, 24, 22]⟩,
  ⟨25, 21, 5, 1, 2, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 9, 8, 7], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23, 25, 24]], [25, 22, 20, 17, 18, 15, 13, 10, 8, 5, 3, 4, 6, 7, 9, 12, 11, 14, 16, 19, 21, 23, 26, 24, 27], [19, 17, 14, 15, 12, 10, 7, 4, 1, 3, 6, 8, 11, 13, 16, 18, 21, 20, 23, 24, 22]⟩,
  ⟨25, 21, 7, 2, 0, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7], [8, 9, 10], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 25, 24]], [25, 22, 20, 17, 15, 12, 13, 10, 7, 8, 5, 3, 4, 6, 9, 11, 14, 16, 19, 18, 21, 23, 26, 24, 27], [20, 18, 15, 16, 13, 11, 8, 6, 3, 1, 4, 7, 9, 12, 14, 17, 19, 22, 21, 24, 23]⟩,
  ⟨25, 21, 8, 0, 1, [[0, 1, 3], [1, 2, 4], [4, 5, 6], [7, 8, 9], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23, 25, 24]], [25, 22, 20, 17, 18, 15, 13, 10, 8, 5, 3, 4, 7, 6, 9, 12, 11, 14, 16, 19, 21, 23, 26, 24, 27], [19, 17, 14, 15, 12, 10, 7, 5, 2, 3, 6, 8, 11, 13, 16, 18, 21, 20, 23, 24, 22]⟩,
  ⟨25, 22, 0, 2, 4, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 10, 9, 8], [11, 12, 15, 14, 13], [16, 17, 20, 19, 18], [21, 22, 23, 25, 24]], [25, 22, 20, 18, 17, 15, 13, 12, 10, 8, 7, 5, 4, 3, 6, 9, 11, 14, 16, 19, 21, 23, 26, 24, 27], [19, 17, 14, 12, 9, 7, 4, 1, 3, 5, 8, 11, 10, 13, 16, 15, 18, 21, 20, 23, 24, 22]⟩,
  ⟨25, 22, 0, 7, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [10, 11, 12, 13], [14, 15, 16, 17], [18, 19, 20, 21], [22, 23, 25, 24]], [25, 22, 20, 18, 16, 14, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 26, 24, 27], [20, 17, 18, 15, 12, 9, 10, 7, 4, 1, 3, 5, 8, 11, 14, 13, 16, 19, 22, 21, 24, 23]⟩,
  ⟨25, 22, 1, 0, 5, [[0, 1, 3], [2, 3, 6, 5, 4], [6, 7, 10, 9, 8], [11, 12, 15, 14, 13], [16, 17, 20, 19, 18], [21, 22, 23, 25, 24]], [25, 22, 20, 18, 17, 15, 13, 12, 10, 8, 7, 5, 3, 4, 6, 9, 11, 14, 16, 19, 21, 23, 26, 24, 27], [19, 17, 14, 12, 9, 7, 4, 1, 2, 5, 8, 11, 10, 13, 16, 15, 18, 21, 20, 23, 24, 22]⟩,
  ⟨25, 22, 1, 5, 1, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 15, 16], [17, 18, 19, 20], [21, 22, 23, 25, 24]], [25, 22, 20, 18, 16, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 26, 24, 27], [19, 16, 17, 14, 11, 8, 9, 6, 3, 1, 4, 7, 10, 13, 12, 15, 18, 21, 20, 23, 24, 22]⟩,
  ⟨25, 22, 2, 3, 2, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [10, 11, 14, 13, 12], [15, 16, 17], [18, 19, 20], [21, 22, 23, 25, 24]], [25, 22, 20, 17, 18, 15, 13, 10, 8, 6, 3, 4, 5, 7, 9, 11, 12, 14, 16, 19, 21, 23, 26, 24, 27], [19, 17, 14, 15, 12, 9, 10, 7, 4, 1, 3, 5, 8, 11, 13, 16, 18, 21, 20, 23, 24, 22]⟩,
  ⟨25, 22, 3, 1, 3, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 9, 8, 7], [10, 11, 14, 13, 12], [15, 16, 17], [18, 19, 20], [21, 22, 23, 25, 24]], [25, 22, 20, 17, 18, 15, 13, 10, 8, 5, 3, 4, 6, 7, 9, 11, 12, 14, 16, 19, 21, 23, 26, 24, 27], [19, 17, 14, 15, 12, 9, 10, 7, 4, 1, 3, 6, 8, 11, 13, 16, 18, 21, 20, 23, 24, 22]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk4_valid : rowChunk4.all ShortRow.check = true := by rfl

def rowChunk5 : List ShortRow := [
  ⟨25, 22, 4, 4, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 25, 24]], [25, 22, 20, 17, 15, 12, 13, 10, 8, 6, 3, 4, 5, 7, 9, 11, 14, 16, 19, 18, 21, 23, 26, 24, 27], [20, 18, 15, 16, 13, 11, 8, 5, 3, 1, 4, 7, 10, 9, 12, 14, 17, 19, 22, 21, 24, 23]⟩,
  ⟨25, 22, 5, 2, 1, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23, 25, 24]], [25, 22, 20, 17, 18, 15, 13, 10, 8, 6, 4, 3, 5, 7, 9, 12, 11, 14, 16, 19, 21, 23, 26, 24, 27], [19, 17, 14, 15, 12, 10, 7, 4, 1, 3, 6, 9, 8, 11, 13, 16, 18, 21, 20, 23, 24, 22]⟩,
  ⟨25, 22, 6, 0, 2, [[0, 1, 4, 2, 3], [4, 5, 6], [7, 8, 9], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23, 25, 24]], [25, 22, 20, 17, 18, 15, 13, 10, 8, 5, 3, 4, 7, 6, 9, 12, 11, 14, 16, 19, 21, 23, 26, 24, 27], [19, 17, 14, 15, 12, 10, 7, 5, 2, 1, 3, 6, 8, 11, 13, 16, 18, 21, 20, 23, 24, 22]⟩,
  ⟨25, 22, 8, 1, 0, [[0, 1, 3], [1, 2, 4], [4, 5, 6], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 25, 24]], [25, 22, 20, 17, 15, 12, 13, 10, 8, 5, 3, 4, 7, 6, 9, 11, 14, 16, 19, 18, 21, 23, 26, 24, 27], [20, 18, 15, 16, 13, 11, 8, 6, 3, 2, 5, 7, 10, 9, 12, 14, 17, 19, 22, 21, 24, 23]⟩,
  ⟨25, 23, 0, 3, 3, [[0, 1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 15, 14, 13], [16, 17, 20, 19, 18], [21, 22, 23, 25, 24]], [25, 22, 20, 18, 17, 15, 13, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 14, 16, 19, 21, 23, 26, 24, 27], [19, 17, 14, 12, 9, 6, 7, 4, 1, 3, 5, 8, 11, 10, 13, 16, 15, 18, 21, 20, 23, 24, 22]⟩,
  ⟨25, 23, 1, 1, 4, [[0, 1, 2, 3], [2, 4, 5], [6, 7, 10, 9, 8], [11, 12, 15, 14, 13], [16, 17, 20, 19, 18], [21, 22, 23, 25, 24]], [25, 22, 20, 18, 17, 15, 13, 12, 10, 8, 7, 5, 3, 4, 6, 9, 11, 14, 16, 19, 21, 23, 26, 24, 27], [19, 17, 14, 12, 9, 7, 4, 1, 3, 6, 5, 8, 11, 10, 13, 16, 15, 18, 21, 20, 23, 24, 22]⟩,
  ⟨25, 23, 1, 6, 0, [[0, 1, 2, 3], [2, 4, 5], [6, 7, 8, 9], [10, 11, 12, 13], [14, 15, 16, 17], [18, 19, 20, 21], [22, 23, 25, 24]], [25, 22, 20, 18, 16, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 26, 24, 27], [20, 17, 18, 15, 12, 9, 10, 7, 4, 1, 3, 6, 5, 8, 11, 14, 13, 16, 19, 22, 21, 24, 23]⟩,
  ⟨25, 23, 2, 4, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23, 25, 24]], [25, 22, 20, 17, 18, 15, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 14, 16, 19, 21, 23, 26, 24, 27], [19, 17, 14, 15, 12, 9, 6, 7, 4, 1, 3, 5, 8, 11, 10, 13, 16, 18, 21, 20, 23, 24, 22]⟩,
  ⟨25, 23, 3, 2, 2, [[0, 1, 2, 3], [2, 4, 5], [6, 7, 8, 9], [10, 11, 14, 13, 12], [15, 16, 17], [18, 19, 20], [21, 22, 23, 25, 24]], [25, 22, 20, 17, 18, 15, 13, 10, 8, 6, 4, 3, 5, 7, 9, 11, 12, 14, 16, 19, 21, 23, 26, 24, 27], [19, 17, 14, 15, 12, 9, 10, 7, 4, 1, 3, 6, 5, 8, 11, 13, 16, 18, 21, 20, 23, 24, 22]⟩,
  ⟨25, 23, 4, 0, 3, [[0, 1, 4, 2, 3], [4, 5, 8, 7, 6], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23, 25, 24]], [25, 22, 20, 17, 18, 15, 13, 10, 8, 6, 5, 3, 4, 7, 9, 12, 11, 14, 16, 19, 21, 23, 26, 24, 27], [19, 17, 14, 15, 12, 10, 7, 5, 2, 1, 3, 6, 9, 8, 11, 13, 16, 18, 21, 20, 23, 24, 22]⟩,
  ⟨25, 23, 5, 3, 0, [[0, 1, 2, 3], [2, 4, 5], [6, 7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 25, 24]], [25, 22, 20, 17, 15, 12, 13, 10, 8, 6, 4, 3, 5, 7, 9, 11, 14, 16, 19, 18, 21, 23, 26, 24, 27], [20, 18, 15, 16, 13, 11, 8, 5, 6, 3, 1, 4, 7, 10, 9, 12, 14, 17, 19, 22, 21, 24, 23]⟩,
  ⟨25, 23, 6, 1, 1, [[1, 3, 2, 4], [4, 5, 6], [7, 8, 9], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23, 25, 24]], [25, 22, 20, 17, 18, 15, 13, 10, 8, 5, 3, 4, 7, 6, 9, 12, 11, 14, 16, 19, 21, 23, 26, 24, 27], [19, 17, 14, 15, 12, 10, 7, 5, 2, 1, 0, 3, 6, 8, 11, 13, 16, 18, 21, 20, 23, 24, 22]⟩,
  ⟨25, 23, 9, 0, 0, [[1, 2, 3], [2, 4, 5], [5, 6, 7], [8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25]], [25, 22, 19, 20, 17, 15, 12, 10, 7, 8, 5, 3, 4, 6, 9, 11, 14, 13, 16, 18, 21, 23, 26, 24, 27], [21, 19, 16, 17, 14, 12, 9, 7, 4, 1, 0, 3, 6, 8, 11, 10, 13, 15, 18, 20, 23, 22, 24]⟩,
  ⟨25, 24, 0, 4, 2, [[1, 3, 2, 4], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14, 15], [16, 17, 20, 19, 18], [21, 22, 23, 25, 24]], [25, 22, 20, 18, 17, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 16, 19, 21, 23, 26, 24, 27], [19, 17, 14, 11, 12, 9, 6, 3, 0, 1, 2, 5, 8, 7, 10, 13, 16, 15, 18, 21, 20, 23, 24, 22]⟩,
  ⟨25, 24, 1, 2, 3, [[1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 15, 14, 13], [16, 17, 20, 19, 18], [21, 22, 23, 25, 24]], [25, 22, 20, 18, 17, 15, 13, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 14, 16, 19, 21, 23, 26, 24, 27], [19, 17, 14, 12, 9, 6, 7, 4, 1, 0, 3, 5, 8, 11, 10, 13, 16, 15, 18, 21, 20, 23, 24, 22]⟩,
  ⟨25, 24, 2, 0, 4, [[1, 3, 2, 5, 4], [5, 6, 9, 8, 7], [10, 11, 14, 13, 12], [15, 16, 17], [18, 19, 20], [21, 22, 23, 25, 24]], [25, 22, 20, 17, 18, 15, 13, 10, 8, 5, 3, 4, 6, 7, 9, 11, 12, 14, 16, 19, 21, 23, 26, 24, 27], [19, 17, 14, 15, 12, 9, 10, 7, 4, 2, 1, 0, 3, 6, 8, 11, 13, 16, 18, 21, 20, 23, 24, 22]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk5_valid : rowChunk5.all ShortRow.check = true := by rfl

def rowChunk6 : List ShortRow := [
  ⟨25, 24, 2, 5, 0, [[1, 3, 2, 4], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 25, 24]], [25, 22, 20, 17, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 16, 19, 18, 21, 23, 26, 24, 27], [20, 18, 15, 16, 13, 10, 7, 8, 5, 2, 1, 0, 3, 6, 9, 12, 11, 14, 17, 19, 22, 21, 24, 23]⟩,
  ⟨25, 24, 3, 3, 1, [[1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23, 25, 24]], [25, 22, 20, 17, 18, 15, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 14, 16, 19, 21, 23, 26, 24, 27], [19, 17, 14, 15, 12, 9, 6, 7, 4, 1, 0, 3, 5, 8, 11, 10, 13, 16, 18, 21, 20, 23, 24, 22]⟩,
  ⟨25, 24, 4, 1, 2, [[1, 3, 2, 4], [4, 5, 8, 7, 6], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23, 25, 24]], [25, 22, 20, 17, 18, 15, 13, 10, 8, 6, 5, 3, 4, 7, 9, 12, 11, 14, 16, 19, 21, 23, 26, 24, 27], [19, 17, 14, 15, 12, 10, 7, 5, 2, 1, 0, 3, 6, 9, 8, 11, 13, 16, 18, 21, 20, 23, 24, 22]⟩,
  ⟨25, 24, 6, 2, 0, [[1, 3, 2, 4], [4, 5, 6], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 25, 24]], [25, 22, 20, 17, 15, 12, 13, 10, 8, 5, 3, 4, 7, 6, 9, 11, 14, 16, 19, 18, 21, 23, 26, 24, 27], [20, 18, 15, 16, 13, 11, 8, 6, 3, 0, 1, 2, 5, 7, 10, 9, 12, 14, 17, 19, 22, 21, 24, 23]⟩,
  ⟨25, 24, 7, 0, 1, [[1, 2, 3], [4, 5, 6], [7, 8, 9], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23, 25, 24]], [25, 22, 20, 17, 18, 15, 13, 10, 8, 5, 3, 4, 7, 6, 9, 12, 11, 14, 16, 19, 21, 23, 26, 24, 27], [19, 17, 14, 15, 12, 10, 7, 5, 2, 4, 1, 0, 3, 6, 8, 11, 13, 16, 18, 21, 20, 23, 24, 22]⟩,
  ⟨25, 25, 0, 0, 5, [[1, 3, 2, 5, 4], [6, 7, 10, 9, 8], [11, 12, 15, 14, 13], [16, 17, 20, 19, 18], [21, 22, 23, 25, 24]], [25, 22, 20, 18, 17, 15, 13, 12, 10, 8, 7, 5, 3, 4, 6, 9, 11, 14, 16, 19, 21, 23, 26, 24, 27], [19, 17, 14, 12, 9, 7, 4, 2, 1, 0, 3, 6, 5, 8, 11, 10, 13, 16, 15, 18, 21, 20, 23, 24, 22]⟩,
  ⟨25, 25, 0, 5, 1, [[1, 3, 2, 4], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 15, 16], [17, 18, 19, 20], [21, 22, 23, 25, 24]], [25, 22, 20, 18, 16, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 26, 24, 27], [19, 16, 17, 14, 11, 8, 9, 6, 3, 0, 1, 2, 5, 4, 7, 10, 13, 12, 15, 18, 21, 20, 23, 24, 22]⟩,
  ⟨25, 25, 1, 3, 2, [[1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14, 15], [16, 17, 20, 19, 18], [21, 22, 23, 25, 24]], [25, 22, 20, 18, 17, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 16, 19, 21, 23, 26, 24, 27], [19, 17, 14, 11, 12, 9, 6, 3, 0, 1, 4, 2, 5, 8, 7, 10, 13, 16, 15, 18, 21, 20, 23, 24, 22]⟩,
  ⟨25, 25, 2, 1, 3, [[1, 3, 2, 4], [5, 6, 9, 8, 7], [10, 11, 14, 13, 12], [15, 16, 17], [18, 19, 20], [21, 22, 23, 25, 24]], [25, 22, 20, 17, 18, 15, 13, 10, 8, 5, 3, 4, 6, 7, 9, 11, 12, 14, 16, 19, 21, 23, 26, 24, 27], [19, 17, 14, 15, 12, 9, 10, 7, 4, 5, 2, 1, 0, 3, 6, 8, 11, 13, 16, 18, 21, 20, 23, 24, 22]⟩,
  ⟨25, 25, 3, 4, 0, [[1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 25, 24]], [25, 22, 20, 17, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 16, 19, 18, 21, 23, 26, 24, 27], [20, 18, 15, 16, 13, 10, 7, 8, 5, 2, 4, 1, 0, 3, 6, 9, 12, 11, 14, 17, 19, 22, 21, 24, 23]⟩,
  ⟨25, 25, 4, 2, 1, [[1, 3, 2, 4], [5, 6, 7, 8], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23, 25, 24]], [25, 22, 20, 17, 18, 15, 13, 10, 8, 6, 4, 3, 5, 7, 9, 12, 11, 14, 16, 19, 21, 23, 26, 24, 27], [19, 17, 14, 15, 12, 10, 7, 4, 5, 2, 1, 0, 3, 6, 9, 8, 11, 13, 16, 18, 21, 20, 23, 24, 22]⟩,
  ⟨25, 25, 5, 0, 2, [[1, 2, 3], [4, 5, 8, 7, 6], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23, 25, 24]], [25, 22, 20, 17, 18, 15, 13, 10, 8, 6, 5, 3, 4, 7, 9, 12, 11, 14, 16, 19, 21, 23, 26, 24, 27], [19, 17, 14, 15, 12, 10, 7, 5, 2, 4, 1, 0, 3, 6, 9, 8, 11, 13, 16, 18, 21, 20, 23, 24, 22]⟩,
  ⟨25, 25, 7, 1, 0, [[1, 2, 3], [4, 5, 6], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 25, 24]], [25, 22, 20, 17, 15, 12, 13, 10, 8, 5, 3, 4, 7, 6, 9, 11, 14, 16, 19, 18, 21, 23, 26, 24, 27], [20, 18, 15, 16, 13, 11, 8, 6, 3, 0, 1, 4, 2, 5, 7, 10, 9, 12, 14, 17, 19, 22, 21, 24, 23]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk6_valid : rowChunk6.all ShortRow.check = true := by rfl

def shortTable : List ShortRow := rowChunk0 ++ rowChunk1 ++ rowChunk2 ++ rowChunk3 ++ rowChunk4 ++ rowChunk5 ++ rowChunk6

theorem shortTable_valid :
    shortTable.all ShortRow.check = true := by
  simp [shortTable, List.all_append, rowChunk0_valid, rowChunk1_valid, rowChunk2_valid, rowChunk3_valid, rowChunk4_valid, rowChunk5_valid, rowChunk6_valid]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem shortTable_exact_keys :
    shortTable.map ShortRow.key = shortKeys 24 25 := by decide

theorem short_gap_base {n k x y z : ℕ} (hlo : 24 ≤ n) (hhi : n ≤ 25)
    (hk : 6 ≤ k) (hle : k ≤ n) (hgap : n ≤ k + 5)
    (hwt : 3*x + 4*y + 5*z + k = 2*n) :
    ∃ r : ShortRow, r.key = (n,k,x,y,z) ∧ r.Valid := by
  have hm := mem_shortKeys hlo hhi hk hle hgap hwt
  rw [← shortTable_exact_keys] at hm
  rcases List.mem_map.mp hm with ⟨r, hr, hkey⟩
  exact ⟨r, hkey, ShortRow.ofCheck ((List.all_eq_true.mp shortTable_valid) r hr)⟩


end WidthThreeSplice.Base24_25

namespace WidthThreeSplice.Base26_26
def rowChunk0 : List ShortRow := [
  ⟨26, 21, 0, 4, 3, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11, 12], [12, 13, 16, 15, 14], [17, 18, 21, 20, 19], [22, 23, 24, 26, 25]], [26, 23, 21, 19, 18, 16, 14, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 15, 17, 20, 22, 24, 27, 25, 28], [20, 18, 15, 13, 10, 7, 4, 1, 3, 5, 8, 11, 14, 17, 16, 19, 22, 21, 24, 25, 23]⟩,
  ⟨26, 21, 1, 2, 4, [[0, 1, 3], [1, 2, 3, 4], [2, 4, 6, 5], [7, 8, 11, 10, 9], [12, 13, 16, 15, 14], [17, 18, 21, 20, 19], [22, 23, 24, 26, 25]], [26, 23, 21, 19, 18, 16, 14, 13, 11, 9, 8, 6, 3, 5, 4, 7, 10, 12, 15, 17, 20, 22, 24, 27, 25, 28], [20, 18, 15, 13, 10, 8, 5, 7, 6, 9, 12, 11, 14, 17, 16, 19, 22, 21, 24, 25, 23]⟩,
  ⟨26, 21, 1, 7, 0, [[0, 1, 3], [1, 2, 3, 4], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 17, 18], [19, 20, 21, 22], [23, 24, 26, 25]], [26, 23, 21, 19, 17, 15, 13, 11, 9, 7, 4, 5, 3, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 27, 25, 28], [21, 18, 19, 16, 13, 10, 11, 8, 5, 7, 6, 9, 12, 15, 14, 17, 20, 23, 22, 25, 24]⟩,
  ⟨26, 21, 2, 0, 5, [[0, 1, 4, 2, 3], [1, 2, 5, 6, 3], [6, 7, 10, 9, 8], [11, 12, 15, 14, 13], [16, 17, 18], [19, 20, 21], [22, 23, 24, 26, 25]], [26, 23, 21, 18, 19, 16, 14, 11, 9, 6, 4, 3, 5, 7, 8, 10, 12, 13, 15, 17, 20, 22, 24, 27, 25, 28], [20, 18, 15, 16, 13, 10, 11, 8, 5, 4, 7, 9, 12, 14, 17, 19, 22, 21, 24, 25, 23]⟩,
  ⟨26, 21, 2, 5, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11, 12], [12, 13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24, 26, 25]], [26, 23, 21, 18, 19, 16, 14, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 15, 17, 20, 22, 24, 27, 25, 28], [20, 18, 15, 16, 13, 10, 7, 4, 1, 3, 5, 8, 11, 14, 17, 19, 22, 21, 24, 25, 23]⟩,
  ⟨26, 21, 3, 3, 2, [[0, 1, 3], [1, 2, 3, 4], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 15, 14, 13], [16, 17, 18], [19, 20, 21], [22, 23, 24, 26, 25]], [26, 23, 21, 18, 19, 16, 14, 11, 9, 7, 4, 5, 3, 6, 8, 10, 12, 13, 15, 17, 20, 22, 24, 27, 25, 28], [20, 18, 15, 16, 13, 10, 11, 8, 5, 7, 6, 9, 12, 14, 17, 19, 22, 21, 24, 25, 23]⟩,
  ⟨26, 21, 4, 1, 3, [[0, 1, 2, 3], [1, 3, 6, 5, 4], [6, 7, 10, 9, 8], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24, 26, 25]], [26, 23, 21, 18, 19, 16, 14, 11, 9, 6, 4, 3, 5, 7, 8, 10, 13, 12, 15, 17, 20, 22, 24, 27, 25, 28], [20, 18, 15, 16, 13, 11, 8, 5, 2, 4, 7, 9, 12, 14, 17, 19, 22, 21, 24, 25, 23]⟩,
  ⟨26, 21, 5, 4, 0, [[0, 1, 3], [1, 2, 3, 4], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 26, 25]], [26, 23, 21, 18, 16, 13, 14, 11, 9, 7, 4, 5, 3, 6, 8, 10, 12, 15, 17, 20, 19, 22, 24, 27, 25, 28], [21, 19, 16, 17, 14, 12, 9, 6, 7, 5, 8, 11, 10, 13, 15, 18, 20, 23, 22, 25, 24]⟩,
  ⟨26, 21, 6, 2, 1, [[0, 1, 3], [1, 2, 4], [2, 3, 6, 5], [6, 7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24, 26, 25]], [26, 23, 21, 18, 19, 16, 14, 11, 9, 7, 5, 3, 4, 6, 8, 10, 13, 12, 15, 17, 20, 22, 24, 27, 25, 28], [20, 18, 15, 16, 13, 11, 8, 5, 4, 7, 10, 9, 12, 14, 17, 19, 22, 21, 24, 25, 23]⟩,
  ⟨26, 21, 7, 0, 2, [[0, 1, 3], [1, 2, 4], [2, 3, 5], [6, 7, 10, 9, 8], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24, 26, 25]], [26, 23, 21, 18, 19, 16, 14, 11, 9, 6, 3, 4, 5, 7, 8, 10, 13, 12, 15, 17, 20, 22, 24, 27, 25, 28], [20, 18, 15, 16, 13, 11, 8, 5, 6, 4, 7, 9, 12, 14, 17, 19, 22, 21, 24, 25, 23]⟩,
  ⟨26, 21, 9, 1, 0, [[0, 1, 3], [1, 2, 4], [2, 3, 5], [6, 7, 8], [9, 10, 11], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 26, 25]], [26, 23, 21, 18, 16, 13, 14, 11, 8, 9, 6, 3, 4, 5, 7, 10, 12, 15, 17, 20, 19, 22, 24, 27, 25, 28], [21, 19, 16, 17, 14, 12, 9, 7, 4, 6, 5, 8, 10, 13, 15, 18, 20, 23, 22, 25, 24]⟩,
  ⟨26, 22, 0, 0, 6, [[0, 1, 4, 2, 3], [1, 2, 5, 6, 3], [7, 8, 11, 10, 9], [12, 13, 16, 15, 14], [17, 18, 21, 20, 19], [22, 23, 24, 26, 25]], [26, 23, 21, 19, 18, 16, 14, 13, 11, 9, 8, 6, 4, 3, 5, 7, 10, 12, 15, 17, 20, 22, 24, 27, 25, 28], [20, 18, 15, 13, 10, 8, 5, 4, 7, 6, 9, 12, 11, 14, 17, 16, 19, 22, 21, 24, 25, 23]⟩,
  ⟨26, 22, 0, 5, 2, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11, 12], [13, 14, 15, 16], [17, 18, 21, 20, 19], [22, 23, 24, 26, 25]], [26, 23, 21, 19, 18, 16, 14, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 15, 17, 20, 22, 24, 27, 25, 28], [20, 18, 15, 12, 13, 10, 7, 4, 1, 3, 5, 8, 11, 14, 17, 16, 19, 22, 21, 24, 25, 23]⟩,
  ⟨26, 22, 1, 3, 3, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [8, 9, 10, 11], [12, 13, 16, 15, 14], [17, 18, 21, 20, 19], [22, 23, 24, 26, 25]], [26, 23, 21, 19, 18, 16, 14, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 15, 17, 20, 22, 24, 27, 25, 28], [20, 18, 15, 13, 10, 7, 4, 1, 3, 6, 9, 12, 11, 14, 17, 16, 19, 22, 21, 24, 25, 23]⟩,
  ⟨26, 22, 2, 1, 4, [[0, 1, 2, 3], [1, 3, 6, 5, 4], [6, 7, 10, 9, 8], [11, 12, 15, 14, 13], [16, 17, 18], [19, 20, 21], [22, 23, 24, 26, 25]], [26, 23, 21, 18, 19, 16, 14, 11, 9, 6, 4, 3, 5, 7, 8, 10, 12, 13, 15, 17, 20, 22, 24, 27, 25, 28], [20, 18, 15, 16, 13, 10, 11, 8, 5, 2, 4, 7, 9, 12, 14, 17, 19, 22, 21, 24, 25, 23]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk0_valid : rowChunk0.all ShortRow.check = true := by rfl

def rowChunk1 : List ShortRow := [
  ⟨26, 22, 2, 6, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11, 12], [13, 14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 26, 25]], [26, 23, 21, 18, 16, 14, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 15, 17, 20, 19, 22, 24, 27, 25, 28], [21, 19, 16, 17, 14, 11, 8, 5, 3, 1, 4, 7, 10, 13, 12, 15, 18, 20, 23, 22, 25, 24]⟩,
  ⟨26, 22, 3, 4, 1, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [8, 9, 10, 11], [12, 13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24, 26, 25]], [26, 23, 21, 18, 19, 16, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 15, 17, 20, 22, 24, 27, 25, 28], [20, 18, 15, 16, 13, 10, 7, 4, 1, 3, 6, 9, 12, 11, 14, 17, 19, 22, 21, 24, 25, 23]⟩,
  ⟨26, 22, 4, 2, 2, [[0, 1, 2, 3], [1, 3, 6, 5, 4], [6, 7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24, 26, 25]], [26, 23, 21, 18, 19, 16, 14, 11, 9, 7, 5, 3, 4, 6, 8, 10, 13, 12, 15, 17, 20, 22, 24, 27, 25, 28], [20, 18, 15, 16, 13, 11, 8, 5, 2, 4, 7, 10, 9, 12, 14, 17, 19, 22, 21, 24, 25, 23]⟩,
  ⟨26, 22, 5, 0, 3, [[0, 1, 3], [2, 3, 6, 5, 4], [6, 7, 10, 9, 8], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24, 26, 25]], [26, 23, 21, 18, 19, 16, 14, 11, 9, 6, 4, 3, 5, 7, 8, 10, 13, 12, 15, 17, 20, 22, 24, 27, 25, 28], [20, 18, 15, 16, 13, 11, 8, 5, 2, 1, 4, 7, 9, 12, 14, 17, 19, 22, 21, 24, 25, 23]⟩,
  ⟨26, 22, 6, 3, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8], [9, 10, 11], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 26, 25]], [26, 23, 21, 18, 16, 13, 14, 11, 8, 9, 6, 3, 4, 5, 7, 10, 12, 15, 17, 20, 19, 22, 24, 27, 25, 28], [21, 19, 16, 17, 14, 12, 9, 7, 4, 1, 3, 5, 8, 10, 13, 15, 18, 20, 23, 22, 25, 24]⟩,
  ⟨26, 22, 7, 1, 1, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7], [8, 9, 10], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24, 26, 25]], [26, 23, 21, 18, 19, 16, 14, 11, 9, 6, 4, 3, 5, 8, 7, 10, 13, 12, 15, 17, 20, 22, 24, 27, 25, 28], [20, 18, 15, 16, 13, 11, 8, 6, 3, 1, 4, 7, 9, 12, 14, 17, 19, 22, 21, 24, 25, 23]⟩,
  ⟨26, 22, 10, 0, 0, [[0, 1, 3], [1, 2, 4], [2, 3, 5], [6, 7, 8], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26]], [26, 23, 20, 21, 18, 16, 13, 11, 8, 9, 6, 3, 4, 5, 7, 10, 12, 15, 14, 17, 19, 22, 24, 27, 25, 28], [22, 20, 17, 18, 15, 13, 10, 8, 5, 6, 4, 7, 9, 12, 11, 14, 16, 19, 21, 24, 23, 25]⟩,
  ⟨26, 23, 0, 1, 5, [[0, 1, 2, 3], [1, 3, 5, 6, 4], [7, 8, 11, 10, 9], [12, 13, 16, 15, 14], [17, 18, 21, 20, 19], [22, 23, 24, 26, 25]], [26, 23, 21, 19, 18, 16, 14, 13, 11, 9, 8, 6, 3, 4, 5, 7, 10, 12, 15, 17, 20, 22, 24, 27, 25, 28], [20, 18, 15, 13, 10, 8, 5, 2, 4, 7, 6, 9, 12, 11, 14, 17, 16, 19, 22, 21, 24, 25, 23]⟩,
  ⟨26, 23, 0, 6, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [10, 11, 12, 13], [14, 15, 16, 17], [18, 19, 20, 21], [22, 23, 24, 26, 25]], [26, 23, 21, 19, 17, 15, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 27, 25, 28], [20, 17, 18, 15, 12, 9, 10, 7, 4, 1, 3, 5, 8, 11, 14, 13, 16, 19, 22, 21, 24, 25, 23]⟩,
  ⟨26, 23, 1, 4, 2, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 15, 16], [17, 18, 21, 20, 19], [22, 23, 24, 26, 25]], [26, 23, 21, 19, 18, 16, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 15, 17, 20, 22, 24, 27, 25, 28], [20, 18, 15, 12, 13, 10, 7, 4, 1, 3, 6, 9, 8, 11, 14, 17, 16, 19, 22, 21, 24, 25, 23]⟩,
  ⟨26, 23, 2, 2, 3, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 10, 9, 8], [11, 12, 15, 14, 13], [16, 17, 18], [19, 20, 21], [22, 23, 24, 26, 25]], [26, 23, 21, 18, 19, 16, 14, 11, 9, 6, 3, 4, 5, 7, 8, 10, 12, 13, 15, 17, 20, 22, 24, 27, 25, 28], [20, 18, 15, 16, 13, 10, 11, 8, 5, 3, 1, 4, 7, 9, 12, 14, 17, 19, 22, 21, 24, 25, 23]⟩,
  ⟨26, 23, 3, 0, 4, [[0, 1, 3], [2, 3, 6, 5, 4], [6, 7, 10, 9, 8], [11, 12, 15, 14, 13], [16, 17, 18], [19, 20, 21], [22, 23, 24, 26, 25]], [26, 23, 21, 18, 19, 16, 14, 11, 9, 6, 4, 3, 5, 7, 8, 10, 12, 13, 15, 17, 20, 22, 24, 27, 25, 28], [20, 18, 15, 16, 13, 10, 11, 8, 5, 2, 1, 4, 7, 9, 12, 14, 17, 19, 22, 21, 24, 25, 23]⟩,
  ⟨26, 23, 3, 5, 0, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 26, 25]], [26, 23, 21, 18, 16, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 15, 17, 20, 19, 22, 24, 27, 25, 28], [21, 19, 16, 17, 14, 11, 8, 9, 6, 3, 1, 4, 7, 10, 13, 12, 15, 18, 20, 23, 22, 25, 24]⟩,
  ⟨26, 23, 4, 3, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24, 26, 25]], [26, 23, 21, 18, 19, 16, 14, 11, 9, 7, 5, 4, 3, 6, 8, 10, 13, 12, 15, 17, 20, 22, 24, 27, 25, 28], [20, 18, 15, 16, 13, 11, 8, 5, 3, 1, 4, 7, 10, 9, 12, 14, 17, 19, 22, 21, 24, 25, 23]⟩,
  ⟨26, 23, 5, 1, 2, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 9, 8, 7], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24, 26, 25]], [26, 23, 21, 18, 19, 16, 14, 11, 9, 7, 6, 4, 3, 5, 8, 10, 13, 12, 15, 17, 20, 22, 24, 27, 25, 28], [20, 18, 15, 16, 13, 11, 8, 6, 3, 1, 4, 7, 10, 9, 12, 14, 17, 19, 22, 21, 24, 25, 23]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk1_valid : rowChunk1.all ShortRow.check = true := by rfl

def rowChunk2 : List ShortRow := [
  ⟨26, 23, 7, 2, 0, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7], [8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 26, 25]], [26, 23, 21, 18, 16, 13, 14, 11, 9, 6, 4, 3, 5, 8, 7, 10, 12, 15, 17, 20, 19, 22, 24, 27, 25, 28], [21, 19, 16, 17, 14, 12, 9, 7, 4, 1, 3, 6, 8, 11, 10, 13, 15, 18, 20, 23, 22, 25, 24]⟩,
  ⟨26, 23, 8, 0, 1, [[0, 1, 3], [1, 2, 4], [4, 5, 6], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24, 26, 25]], [26, 23, 21, 18, 19, 16, 14, 11, 9, 6, 7, 4, 3, 5, 8, 10, 13, 12, 15, 17, 20, 22, 24, 27, 25, 28], [20, 18, 15, 16, 13, 11, 8, 6, 3, 2, 5, 7, 10, 9, 12, 14, 17, 19, 22, 21, 24, 25, 23]⟩,
  ⟨26, 24, 0, 2, 4, [[0, 1, 2, 3], [2, 4, 6, 5], [7, 8, 11, 10, 9], [12, 13, 16, 15, 14], [17, 18, 21, 20, 19], [22, 23, 24, 26, 25]], [26, 23, 21, 19, 18, 16, 14, 13, 11, 9, 8, 6, 3, 4, 5, 7, 10, 12, 15, 17, 20, 22, 24, 27, 25, 28], [20, 18, 15, 13, 10, 8, 5, 3, 1, 4, 7, 6, 9, 12, 11, 14, 17, 16, 19, 22, 21, 24, 25, 23]⟩,
  ⟨26, 24, 0, 7, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 17, 18], [19, 20, 21, 22], [23, 24, 26, 25]], [26, 23, 21, 19, 17, 15, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 27, 25, 28], [21, 18, 19, 16, 13, 10, 11, 8, 5, 3, 1, 4, 7, 6, 9, 12, 15, 14, 17, 20, 23, 22, 25, 24]⟩,
  ⟨26, 24, 1, 0, 5, [[0, 1, 3], [2, 3, 5, 6, 4], [7, 8, 11, 10, 9], [12, 13, 16, 15, 14], [17, 18, 21, 20, 19], [22, 23, 24, 26, 25]], [26, 23, 21, 19, 18, 16, 14, 13, 11, 9, 8, 6, 3, 4, 5, 7, 10, 12, 15, 17, 20, 22, 24, 27, 25, 28], [20, 18, 15, 13, 10, 8, 5, 2, 1, 4, 7, 6, 9, 12, 11, 14, 17, 16, 19, 22, 21, 24, 25, 23]⟩,
  ⟨26, 24, 1, 5, 1, [[0, 1, 2, 3], [2, 4, 5], [6, 7, 8, 9], [10, 11, 12, 13], [14, 15, 16, 17], [18, 19, 20, 21], [22, 23, 24, 26, 25]], [26, 23, 21, 19, 17, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 27, 25, 28], [20, 17, 18, 15, 12, 9, 10, 7, 4, 1, 3, 6, 5, 8, 11, 14, 13, 16, 19, 22, 21, 24, 25, 23]⟩,
  ⟨26, 24, 2, 3, 2, [[0, 1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 15, 14, 13], [16, 17, 18], [19, 20, 21], [22, 23, 24, 26, 25]], [26, 23, 21, 18, 19, 16, 14, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 13, 15, 17, 20, 22, 24, 27, 25, 28], [20, 18, 15, 16, 13, 10, 11, 8, 5, 3, 1, 4, 7, 6, 9, 12, 14, 17, 19, 22, 21, 24, 25, 23]⟩,
  ⟨26, 24, 3, 1, 3, [[0, 1, 2, 3], [2, 4, 5], [6, 7, 10, 9, 8], [11, 12, 15, 14, 13], [16, 17, 18], [19, 20, 21], [22, 23, 24, 26, 25]], [26, 23, 21, 18, 19, 16, 14, 11, 9, 6, 4, 3, 5, 7, 8, 10, 12, 13, 15, 17, 20, 22, 24, 27, 25, 28], [20, 18, 15, 16, 13, 10, 11, 8, 5, 6, 3, 1, 4, 7, 9, 12, 14, 17, 19, 22, 21, 24, 25, 23]⟩,
  ⟨26, 24, 4, 4, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 26, 25]], [26, 23, 21, 18, 16, 13, 14, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 15, 17, 20, 19, 22, 24, 27, 25, 28], [21, 19, 16, 17, 14, 12, 9, 6, 7, 4, 1, 3, 5, 8, 11, 10, 13, 15, 18, 20, 23, 22, 25, 24]⟩,
  ⟨26, 24, 5, 2, 1, [[0, 1, 2, 3], [2, 4, 5], [6, 7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24, 26, 25]], [26, 23, 21, 18, 19, 16, 14, 11, 9, 7, 5, 3, 4, 6, 8, 10, 13, 12, 15, 17, 20, 22, 24, 27, 25, 28], [20, 18, 15, 16, 13, 11, 8, 5, 6, 3, 1, 4, 7, 10, 9, 12, 14, 17, 19, 22, 21, 24, 25, 23]⟩,
  ⟨26, 24, 6, 0, 2, [[0, 1, 4, 2, 3], [4, 5, 6], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24, 26, 25]], [26, 23, 21, 18, 19, 16, 14, 11, 9, 6, 7, 4, 3, 5, 8, 10, 13, 12, 15, 17, 20, 22, 24, 27, 25, 28], [20, 18, 15, 16, 13, 11, 8, 6, 3, 1, 2, 5, 7, 10, 9, 12, 14, 17, 19, 22, 21, 24, 25, 23]⟩,
  ⟨26, 24, 8, 1, 0, [[1, 2, 3], [2, 4, 5], [5, 6, 7], [8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 26, 25]], [26, 23, 21, 18, 16, 13, 14, 11, 9, 6, 4, 3, 5, 8, 7, 10, 12, 15, 17, 20, 19, 22, 24, 27, 25, 28], [21, 19, 16, 17, 14, 12, 9, 7, 4, 1, 0, 3, 6, 8, 11, 10, 13, 15, 18, 20, 23, 22, 25, 24]⟩,
  ⟨26, 25, 0, 3, 3, [[1, 3, 2, 4], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 16, 15, 14], [17, 18, 21, 20, 19], [22, 23, 24, 26, 25]], [26, 23, 21, 19, 18, 16, 14, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 15, 17, 20, 22, 24, 27, 25, 28], [20, 18, 15, 13, 10, 7, 8, 5, 2, 1, 0, 3, 6, 9, 12, 11, 14, 17, 16, 19, 22, 21, 24, 25, 23]⟩,
  ⟨26, 25, 1, 1, 4, [[1, 2, 3], [2, 4, 6, 5], [7, 8, 11, 10, 9], [12, 13, 16, 15, 14], [17, 18, 21, 20, 19], [22, 23, 24, 26, 25]], [26, 23, 21, 19, 18, 16, 14, 13, 11, 9, 8, 6, 3, 4, 5, 7, 10, 12, 15, 17, 20, 22, 24, 27, 25, 28], [20, 18, 15, 13, 10, 8, 5, 3, 0, 1, 4, 7, 6, 9, 12, 11, 14, 17, 16, 19, 22, 21, 24, 25, 23]⟩,
  ⟨26, 25, 1, 6, 0, [[1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 17, 18], [19, 20, 21, 22], [23, 24, 26, 25]], [26, 23, 21, 19, 17, 15, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 27, 25, 28], [21, 18, 19, 16, 13, 10, 11, 8, 5, 3, 0, 1, 4, 7, 6, 9, 12, 15, 14, 17, 20, 23, 22, 25, 24]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk2_valid : rowChunk2.all ShortRow.check = true := by rfl

def rowChunk3 : List ShortRow := [
  ⟨26, 25, 2, 4, 1, [[1, 3, 2, 4], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24, 26, 25]], [26, 23, 21, 18, 19, 16, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 15, 17, 20, 22, 24, 27, 25, 28], [20, 18, 15, 16, 13, 10, 7, 8, 5, 2, 1, 0, 3, 6, 9, 12, 11, 14, 17, 19, 22, 21, 24, 25, 23]⟩,
  ⟨26, 25, 3, 2, 2, [[1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 15, 14, 13], [16, 17, 18], [19, 20, 21], [22, 23, 24, 26, 25]], [26, 23, 21, 18, 19, 16, 14, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 13, 15, 17, 20, 22, 24, 27, 25, 28], [20, 18, 15, 16, 13, 10, 11, 8, 5, 3, 0, 1, 4, 7, 6, 9, 12, 14, 17, 19, 22, 21, 24, 25, 23]⟩,
  ⟨26, 25, 4, 0, 3, [[1, 3, 2, 5, 4], [5, 6, 9, 8, 7], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24, 26, 25]], [26, 23, 21, 18, 19, 16, 14, 11, 9, 7, 6, 4, 3, 5, 8, 10, 13, 12, 15, 17, 20, 22, 24, 27, 25, 28], [20, 18, 15, 16, 13, 11, 8, 6, 3, 0, 1, 2, 4, 7, 10, 9, 12, 14, 17, 19, 22, 21, 24, 25, 23]⟩,
  ⟨26, 25, 5, 3, 0, [[1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 26, 25]], [26, 23, 21, 18, 16, 13, 14, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 15, 17, 20, 19, 22, 24, 27, 25, 28], [21, 19, 16, 17, 14, 12, 9, 6, 7, 4, 1, 0, 3, 5, 8, 11, 10, 13, 15, 18, 20, 23, 22, 25, 24]⟩,
  ⟨26, 25, 6, 1, 1, [[1, 3, 2, 4], [4, 5, 6], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24, 26, 25]], [26, 23, 21, 18, 19, 16, 14, 11, 9, 6, 7, 4, 3, 5, 8, 10, 13, 12, 15, 17, 20, 22, 24, 27, 25, 28], [20, 18, 15, 16, 13, 11, 8, 6, 3, 0, 1, 2, 5, 7, 10, 9, 12, 14, 17, 19, 22, 21, 24, 25, 23]⟩,
  ⟨26, 25, 9, 0, 0, [[1, 2, 3], [2, 4, 5], [6, 7, 8], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26]], [26, 23, 20, 21, 18, 16, 13, 11, 8, 9, 6, 4, 3, 5, 7, 10, 12, 15, 14, 17, 19, 22, 24, 27, 25, 28], [22, 20, 17, 18, 15, 13, 10, 8, 5, 6, 3, 0, 1, 4, 7, 9, 12, 11, 14, 16, 19, 21, 24, 23, 25]⟩,
  ⟨26, 26, 0, 4, 2, [[1, 3, 2, 4], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 15, 16], [17, 18, 21, 20, 19], [22, 23, 24, 26, 25]], [26, 23, 21, 19, 18, 16, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 15, 17, 20, 22, 24, 27, 25, 28], [20, 18, 15, 12, 13, 10, 7, 4, 5, 2, 1, 0, 3, 6, 9, 8, 11, 14, 17, 16, 19, 22, 21, 24, 25, 23]⟩,
  ⟨26, 26, 1, 2, 3, [[1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 16, 15, 14], [17, 18, 21, 20, 19], [22, 23, 24, 26, 25]], [26, 23, 21, 19, 18, 16, 14, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 15, 17, 20, 22, 24, 27, 25, 28], [20, 18, 15, 13, 10, 7, 8, 5, 2, 4, 1, 0, 3, 6, 9, 12, 11, 14, 17, 16, 19, 22, 21, 24, 25, 23]⟩,
  ⟨26, 26, 2, 0, 4, [[1, 3, 2, 5, 4], [6, 7, 10, 9, 8], [11, 12, 15, 14, 13], [16, 17, 18], [19, 20, 21], [22, 23, 24, 26, 25]], [26, 23, 21, 18, 19, 16, 14, 11, 9, 6, 4, 3, 5, 7, 8, 10, 12, 13, 15, 17, 20, 22, 24, 27, 25, 28], [20, 18, 15, 16, 13, 10, 11, 8, 5, 6, 3, 0, 1, 2, 4, 7, 9, 12, 14, 17, 19, 22, 21, 24, 25, 23]⟩,
  ⟨26, 26, 2, 5, 0, [[1, 3, 2, 4], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 26, 25]], [26, 23, 21, 18, 16, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 15, 17, 20, 19, 22, 24, 27, 25, 28], [21, 19, 16, 17, 14, 11, 8, 9, 6, 3, 0, 1, 2, 5, 4, 7, 10, 13, 12, 15, 18, 20, 23, 22, 25, 24]⟩,
  ⟨26, 26, 3, 3, 1, [[1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24, 26, 25]], [26, 23, 21, 18, 19, 16, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 15, 17, 20, 22, 24, 27, 25, 28], [20, 18, 15, 16, 13, 10, 7, 8, 5, 2, 4, 1, 0, 3, 6, 9, 12, 11, 14, 17, 19, 22, 21, 24, 25, 23]⟩,
  ⟨26, 26, 4, 1, 2, [[1, 3, 2, 4], [5, 6, 9, 8, 7], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24, 26, 25]], [26, 23, 21, 18, 19, 16, 14, 11, 9, 7, 6, 4, 3, 5, 8, 10, 13, 12, 15, 17, 20, 22, 24, 27, 25, 28], [20, 18, 15, 16, 13, 11, 8, 6, 3, 0, 1, 2, 5, 4, 7, 10, 9, 12, 14, 17, 19, 22, 21, 24, 25, 23]⟩,
  ⟨26, 26, 6, 2, 0, [[1, 3, 2, 4], [5, 6, 7], [8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 26, 25]], [26, 23, 21, 18, 16, 13, 14, 11, 9, 6, 4, 3, 5, 8, 7, 10, 12, 15, 17, 20, 19, 22, 24, 27, 25, 28], [21, 19, 16, 17, 14, 12, 9, 7, 4, 5, 2, 1, 0, 3, 6, 8, 11, 10, 13, 15, 18, 20, 23, 22, 25, 24]⟩,
  ⟨26, 26, 7, 0, 1, [[1, 2, 3], [4, 5, 6], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24, 26, 25]], [26, 23, 21, 18, 19, 16, 14, 11, 9, 6, 7, 4, 3, 5, 8, 10, 13, 12, 15, 17, 20, 22, 24, 27, 25, 28], [20, 18, 15, 16, 13, 11, 8, 6, 3, 0, 1, 4, 2, 5, 7, 10, 9, 12, 14, 17, 19, 22, 21, 24, 25, 23]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk3_valid : rowChunk3.all ShortRow.check = true := by rfl

def shortTable : List ShortRow := rowChunk0 ++ rowChunk1 ++ rowChunk2 ++ rowChunk3

theorem shortTable_valid :
    shortTable.all ShortRow.check = true := by
  simp [shortTable, List.all_append, rowChunk0_valid, rowChunk1_valid, rowChunk2_valid, rowChunk3_valid]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem shortTable_exact_keys :
    shortTable.map ShortRow.key = shortKeys 26 26 := by rfl

theorem short_gap_base {n k x y z : ℕ} (hlo : 26 ≤ n) (hhi : n ≤ 26)
    (hk : 6 ≤ k) (hle : k ≤ n) (hgap : n ≤ k + 5)
    (hwt : 3*x + 4*y + 5*z + k = 2*n) :
    ∃ r : ShortRow, r.key = (n,k,x,y,z) ∧ r.Valid := by
  have hm := mem_shortKeys hlo hhi hk hle hgap hwt
  rw [← shortTable_exact_keys] at hm
  rcases List.mem_map.mp hm with ⟨r, hr, hkey⟩
  exact ⟨r, hkey, ShortRow.ofCheck ((List.all_eq_true.mp shortTable_valid) r hr)⟩


end WidthThreeSplice.Base26_26

namespace WidthThreeSplice.Base27_27
def rowChunk0 : List ShortRow := [
  ⟨27, 22, 0, 3, 4, [[0, 1, 2, 3], [1, 3, 6, 5, 4], [6, 7, 8, 9], [9, 10, 11, 12], [13, 14, 17, 16, 15], [18, 19, 22, 21, 20], [23, 24, 25, 27, 26]], [27, 24, 22, 20, 19, 17, 15, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 16, 18, 21, 23, 25, 28, 26, 29], [21, 19, 16, 14, 11, 8, 5, 2, 4, 7, 10, 13, 12, 15, 18, 17, 20, 23, 22, 25, 26, 24]⟩,
  ⟨27, 22, 0, 8, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11, 12], [12, 13, 14, 15], [16, 17, 18, 19], [20, 21, 22, 23], [24, 25, 27, 26]], [27, 24, 22, 20, 18, 16, 14, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 28, 26, 29], [22, 19, 20, 17, 14, 11, 8, 5, 3, 1, 4, 7, 10, 13, 16, 15, 18, 21, 24, 23, 26, 25]⟩,
  ⟨27, 22, 1, 1, 5, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 9, 8, 7], [9, 10, 13, 12, 11], [13, 14, 17, 16, 15], [18, 19, 22, 21, 20], [23, 24, 25, 27, 26]], [27, 24, 22, 20, 19, 17, 15, 14, 12, 9, 7, 6, 4, 3, 5, 8, 10, 11, 13, 16, 18, 21, 23, 25, 28, 26, 29], [21, 19, 16, 14, 11, 8, 6, 3, 1, 4, 7, 10, 12, 15, 18, 17, 20, 23, 22, 25, 26, 24]⟩,
  ⟨27, 22, 1, 6, 1, [[0, 1, 3], [1, 2, 3, 4], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 17, 18], [19, 20, 21, 22], [23, 24, 25, 27, 26]], [27, 24, 22, 20, 18, 16, 14, 12, 10, 8, 6, 3, 5, 4, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 28, 26, 29], [21, 18, 19, 16, 13, 10, 11, 8, 5, 7, 6, 9, 12, 15, 14, 17, 20, 23, 22, 25, 26, 24]⟩,
  ⟨27, 22, 2, 4, 2, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11, 12], [12, 13, 16, 15, 14], [17, 18, 19], [20, 21, 22], [23, 24, 25, 27, 26]], [27, 24, 22, 19, 20, 17, 15, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 14, 16, 18, 21, 23, 25, 28, 26, 29], [21, 19, 16, 17, 14, 11, 8, 5, 3, 1, 4, 7, 10, 13, 15, 18, 20, 23, 22, 25, 26, 24]⟩,
  ⟨27, 22, 3, 2, 3, [[0, 1, 3], [1, 2, 3, 4], [2, 4, 6, 5], [7, 8, 11, 10, 9], [12, 13, 16, 15, 14], [17, 18, 19], [20, 21, 22], [23, 24, 25, 27, 26]], [27, 24, 22, 19, 20, 17, 15, 12, 10, 7, 4, 5, 3, 6, 8, 9, 11, 13, 14, 16, 18, 21, 23, 25, 28, 26, 29], [21, 19, 16, 17, 14, 11, 12, 9, 6, 7, 5, 8, 10, 13, 15, 18, 20, 23, 22, 25, 26, 24]⟩,
  ⟨27, 22, 4, 0, 4, [[0, 1, 4, 2, 3], [1, 2, 5, 6, 3], [6, 7, 10, 9, 8], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25, 27, 26]], [27, 24, 22, 19, 20, 17, 15, 12, 10, 8, 7, 5, 3, 4, 6, 9, 11, 14, 13, 16, 18, 21, 23, 25, 28, 26, 29], [21, 19, 16, 17, 14, 12, 9, 7, 4, 5, 8, 11, 10, 13, 15, 18, 20, 23, 22, 25, 26, 24]⟩,
  ⟨27, 22, 4, 5, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11, 12], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 27, 26]], [27, 24, 22, 19, 17, 14, 15, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 16, 18, 21, 20, 23, 25, 28, 26, 29], [22, 20, 17, 18, 15, 13, 10, 7, 4, 1, 3, 5, 8, 11, 14, 16, 19, 21, 24, 23, 26, 25]⟩,
  ⟨27, 22, 5, 3, 1, [[0, 1, 3], [1, 2, 3, 4], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25, 27, 26]], [27, 24, 22, 19, 20, 17, 15, 12, 10, 8, 6, 3, 5, 4, 7, 9, 11, 14, 13, 16, 18, 21, 23, 25, 28, 26, 29], [21, 19, 16, 17, 14, 12, 9, 6, 7, 5, 8, 11, 10, 13, 15, 18, 20, 23, 22, 25, 26, 24]⟩,
  ⟨27, 22, 6, 1, 2, [[0, 1, 2, 3], [1, 3, 6, 5, 4], [6, 7, 8], [9, 10, 11], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25, 27, 26]], [27, 24, 22, 19, 20, 17, 15, 12, 10, 7, 5, 3, 4, 6, 9, 8, 11, 14, 13, 16, 18, 21, 23, 25, 28, 26, 29], [21, 19, 16, 17, 14, 12, 9, 7, 4, 2, 5, 8, 10, 13, 15, 18, 20, 23, 22, 25, 26, 24]⟩,
  ⟨27, 22, 8, 2, 0, [[0, 1, 3], [1, 2, 4], [2, 3, 6, 5], [6, 7, 8], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 27, 26]], [27, 24, 22, 19, 17, 14, 15, 12, 10, 7, 5, 3, 4, 6, 9, 8, 11, 13, 16, 18, 21, 20, 23, 25, 28, 26, 29], [22, 20, 17, 18, 15, 13, 10, 8, 5, 4, 7, 9, 12, 11, 14, 16, 19, 21, 24, 23, 26, 25]⟩,
  ⟨27, 22, 9, 0, 1, [[0, 1, 3], [1, 2, 4], [2, 3, 5], [6, 7, 8], [9, 10, 11], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25, 27, 26]], [27, 24, 22, 19, 20, 17, 15, 12, 10, 7, 5, 4, 3, 6, 9, 8, 11, 14, 13, 16, 18, 21, 23, 25, 28, 26, 29], [21, 19, 16, 17, 14, 12, 9, 7, 4, 6, 5, 8, 10, 13, 15, 18, 20, 23, 22, 25, 26, 24]⟩,
  ⟨27, 23, 0, 4, 3, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11, 12], [13, 14, 17, 16, 15], [18, 19, 22, 21, 20], [23, 24, 25, 27, 26]], [27, 24, 22, 20, 19, 17, 15, 14, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 16, 18, 21, 23, 25, 28, 26, 29], [21, 19, 16, 14, 11, 8, 5, 3, 1, 4, 7, 10, 13, 12, 15, 18, 17, 20, 23, 22, 25, 26, 24]⟩,
  ⟨27, 23, 1, 2, 4, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [8, 9, 12, 11, 10], [13, 14, 17, 16, 15], [18, 19, 22, 21, 20], [23, 24, 25, 27, 26]], [27, 24, 22, 20, 19, 17, 15, 14, 12, 10, 9, 7, 5, 3, 4, 6, 8, 11, 13, 16, 18, 21, 23, 25, 28, 26, 29], [21, 19, 16, 14, 11, 9, 6, 3, 1, 4, 7, 10, 13, 12, 15, 18, 17, 20, 23, 22, 25, 26, 24]⟩,
  ⟨27, 23, 1, 7, 0, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [8, 9, 10, 11], [12, 13, 14, 15], [16, 17, 18, 19], [20, 21, 22, 23], [24, 25, 27, 26]], [27, 24, 22, 20, 18, 16, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 28, 26, 29], [22, 19, 20, 17, 14, 11, 12, 9, 6, 3, 1, 4, 7, 10, 13, 16, 15, 18, 21, 24, 23, 26, 25]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk0_valid : rowChunk0.all ShortRow.check = true := by rfl

def rowChunk1 : List ShortRow := [
  ⟨27, 23, 2, 0, 5, [[0, 1, 4, 2, 3], [1, 2, 5, 6, 3], [7, 8, 11, 10, 9], [12, 13, 16, 15, 14], [17, 18, 19], [20, 21, 22], [23, 24, 25, 27, 26]], [27, 24, 22, 19, 20, 17, 15, 12, 10, 7, 5, 3, 4, 6, 8, 9, 11, 13, 14, 16, 18, 21, 23, 25, 28, 26, 29], [21, 19, 16, 17, 14, 11, 12, 9, 6, 7, 4, 5, 8, 10, 13, 15, 18, 20, 23, 22, 25, 26, 24]⟩,
  ⟨27, 23, 2, 5, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11, 12], [13, 14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25, 27, 26]], [27, 24, 22, 19, 20, 17, 15, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 14, 16, 18, 21, 23, 25, 28, 26, 29], [21, 19, 16, 17, 14, 11, 8, 5, 3, 1, 4, 7, 10, 13, 12, 15, 18, 20, 23, 22, 25, 26, 24]⟩,
  ⟨27, 23, 3, 3, 2, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [8, 9, 10, 11], [12, 13, 16, 15, 14], [17, 18, 19], [20, 21, 22], [23, 24, 25, 27, 26]], [27, 24, 22, 19, 20, 17, 15, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 14, 16, 18, 21, 23, 25, 28, 26, 29], [21, 19, 16, 17, 14, 11, 12, 9, 6, 3, 1, 4, 7, 10, 13, 15, 18, 20, 23, 22, 25, 26, 24]⟩,
  ⟨27, 23, 4, 1, 3, [[0, 1, 2, 3], [1, 3, 6, 5, 4], [6, 7, 10, 9, 8], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25, 27, 26]], [27, 24, 22, 19, 20, 17, 15, 12, 10, 8, 7, 5, 3, 4, 6, 9, 11, 14, 13, 16, 18, 21, 23, 25, 28, 26, 29], [21, 19, 16, 17, 14, 12, 9, 7, 4, 2, 5, 8, 11, 10, 13, 15, 18, 20, 23, 22, 25, 26, 24]⟩,
  ⟨27, 23, 5, 4, 0, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [8, 9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 27, 26]], [27, 24, 22, 19, 17, 14, 15, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 16, 18, 21, 20, 23, 25, 28, 26, 29], [22, 20, 17, 18, 15, 13, 10, 7, 4, 1, 3, 6, 9, 12, 11, 14, 16, 19, 21, 24, 23, 26, 25]⟩,
  ⟨27, 23, 6, 2, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8], [9, 10, 11], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25, 27, 26]], [27, 24, 22, 19, 20, 17, 15, 12, 10, 7, 5, 4, 3, 6, 9, 8, 11, 14, 13, 16, 18, 21, 23, 25, 28, 26, 29], [21, 19, 16, 17, 14, 12, 9, 7, 4, 1, 3, 5, 8, 10, 13, 15, 18, 20, 23, 22, 25, 26, 24]⟩,
  ⟨27, 23, 7, 0, 2, [[0, 1, 3], [2, 3, 6, 5, 4], [6, 7, 8], [9, 10, 11], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25, 27, 26]], [27, 24, 22, 19, 20, 17, 15, 12, 10, 7, 5, 3, 4, 6, 9, 8, 11, 14, 13, 16, 18, 21, 23, 25, 28, 26, 29], [21, 19, 16, 17, 14, 12, 9, 7, 4, 1, 2, 5, 8, 10, 13, 15, 18, 20, 23, 22, 25, 26, 24]⟩,
  ⟨27, 23, 9, 1, 0, [[0, 1, 3], [1, 2, 4], [2, 3, 5], [6, 7, 8], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 27, 26]], [27, 24, 22, 19, 17, 14, 15, 12, 10, 7, 5, 4, 3, 6, 9, 8, 11, 13, 16, 18, 21, 20, 23, 25, 28, 26, 29], [22, 20, 17, 18, 15, 13, 10, 8, 5, 6, 4, 7, 9, 12, 11, 14, 16, 19, 21, 24, 23, 26, 25]⟩,
  ⟨27, 24, 0, 0, 6, [[0, 1, 4, 2, 3], [4, 5, 8, 7, 6], [8, 9, 12, 11, 10], [13, 14, 17, 16, 15], [18, 19, 22, 21, 20], [23, 24, 25, 27, 26]], [27, 24, 22, 20, 19, 17, 15, 14, 12, 10, 9, 7, 4, 3, 5, 6, 8, 11, 13, 16, 18, 21, 23, 25, 28, 26, 29], [21, 19, 16, 14, 11, 9, 6, 3, 1, 2, 5, 7, 10, 13, 12, 15, 18, 17, 20, 23, 22, 25, 26, 24]⟩,
  ⟨27, 24, 0, 5, 2, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [10, 11, 12, 13], [14, 15, 16, 17], [18, 19, 22, 21, 20], [23, 24, 25, 27, 26]], [27, 24, 22, 20, 19, 17, 15, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 14, 16, 18, 21, 23, 25, 28, 26, 29], [21, 19, 16, 13, 14, 11, 8, 5, 3, 1, 4, 7, 10, 9, 12, 15, 18, 17, 20, 23, 22, 25, 26, 24]⟩,
  ⟨27, 24, 1, 3, 3, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 17, 16, 15], [18, 19, 22, 21, 20], [23, 24, 25, 27, 26]], [27, 24, 22, 20, 19, 17, 15, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 16, 18, 21, 23, 25, 28, 26, 29], [21, 19, 16, 14, 11, 8, 9, 6, 3, 1, 4, 7, 10, 13, 12, 15, 18, 17, 20, 23, 22, 25, 26, 24]⟩,
  ⟨27, 24, 2, 1, 4, [[0, 1, 2, 3], [1, 3, 5, 6, 4], [7, 8, 11, 10, 9], [12, 13, 16, 15, 14], [17, 18, 19], [20, 21, 22], [23, 24, 25, 27, 26]], [27, 24, 22, 19, 20, 17, 15, 12, 10, 7, 5, 4, 3, 6, 8, 9, 11, 13, 14, 16, 18, 21, 23, 25, 28, 26, 29], [21, 19, 16, 17, 14, 11, 12, 9, 6, 7, 4, 2, 5, 8, 10, 13, 15, 18, 20, 23, 22, 25, 26, 24]⟩,
  ⟨27, 24, 2, 6, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [10, 11, 12, 13], [14, 15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 27, 26]], [27, 24, 22, 19, 17, 15, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 14, 16, 18, 21, 20, 23, 25, 28, 26, 29], [22, 20, 17, 18, 15, 12, 9, 10, 7, 4, 1, 3, 5, 8, 11, 14, 13, 16, 19, 21, 24, 23, 26, 25]⟩,
  ⟨27, 24, 3, 4, 1, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25, 27, 26]], [27, 24, 22, 19, 20, 17, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 16, 18, 21, 23, 25, 28, 26, 29], [21, 19, 16, 17, 14, 11, 8, 9, 6, 3, 1, 4, 7, 10, 13, 12, 15, 18, 20, 23, 22, 25, 26, 24]⟩,
  ⟨27, 24, 4, 2, 2, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 10, 9, 8], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25, 27, 26]], [27, 24, 22, 19, 20, 17, 15, 12, 10, 8, 7, 5, 4, 3, 6, 9, 11, 14, 13, 16, 18, 21, 23, 25, 28, 26, 29], [21, 19, 16, 17, 14, 12, 9, 7, 4, 1, 3, 5, 8, 11, 10, 13, 15, 18, 20, 23, 22, 25, 26, 24]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk1_valid : rowChunk1.all ShortRow.check = true := by rfl

def rowChunk2 : List ShortRow := [
  ⟨27, 24, 5, 0, 3, [[0, 1, 3], [2, 3, 6, 5, 4], [6, 7, 10, 9, 8], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25, 27, 26]], [27, 24, 22, 19, 20, 17, 15, 12, 10, 8, 7, 5, 3, 4, 6, 9, 11, 14, 13, 16, 18, 21, 23, 25, 28, 26, 29], [21, 19, 16, 17, 14, 12, 9, 7, 4, 1, 2, 5, 8, 11, 10, 13, 15, 18, 20, 23, 22, 25, 26, 24]⟩,
  ⟨27, 24, 6, 3, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 27, 26]], [27, 24, 22, 19, 17, 14, 15, 12, 10, 7, 5, 4, 3, 6, 9, 8, 11, 13, 16, 18, 21, 20, 23, 25, 28, 26, 29], [22, 20, 17, 18, 15, 13, 10, 8, 5, 3, 1, 4, 7, 9, 12, 11, 14, 16, 19, 21, 24, 23, 26, 25]⟩,
  ⟨27, 24, 7, 1, 1, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7], [8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25, 27, 26]], [27, 24, 22, 19, 20, 17, 15, 12, 10, 7, 8, 5, 3, 4, 6, 9, 11, 14, 13, 16, 18, 21, 23, 25, 28, 26, 29], [21, 19, 16, 17, 14, 12, 9, 7, 4, 1, 3, 6, 8, 11, 10, 13, 15, 18, 20, 23, 22, 25, 26, 24]⟩,
  ⟨27, 24, 10, 0, 0, [[0, 1, 3], [2, 3, 4], [5, 6, 7], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27]], [27, 24, 21, 22, 19, 17, 14, 12, 9, 10, 7, 4, 5, 3, 6, 8, 11, 13, 16, 15, 18, 20, 23, 25, 28, 26, 29], [23, 21, 18, 19, 16, 14, 11, 9, 6, 4, 1, 2, 5, 8, 10, 13, 12, 15, 17, 20, 22, 25, 24, 26]⟩,
  ⟨27, 25, 0, 1, 5, [[1, 3, 2, 4], [4, 5, 8, 7, 6], [8, 9, 12, 11, 10], [13, 14, 17, 16, 15], [18, 19, 22, 21, 20], [23, 24, 25, 27, 26]], [27, 24, 22, 20, 19, 17, 15, 14, 12, 10, 9, 7, 4, 3, 5, 6, 8, 11, 13, 16, 18, 21, 23, 25, 28, 26, 29], [21, 19, 16, 14, 11, 9, 6, 3, 0, 1, 2, 5, 7, 10, 13, 12, 15, 18, 17, 20, 23, 22, 25, 26, 24]⟩,
  ⟨27, 25, 0, 6, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 17, 18], [19, 20, 21, 22], [23, 24, 25, 27, 26]], [27, 24, 22, 20, 18, 16, 14, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 28, 26, 29], [21, 18, 19, 16, 13, 10, 11, 8, 5, 3, 1, 4, 7, 6, 9, 12, 15, 14, 17, 20, 23, 22, 25, 26, 24]⟩,
  ⟨27, 25, 1, 4, 2, [[0, 1, 2, 3], [2, 4, 5], [6, 7, 8, 9], [10, 11, 12, 13], [14, 15, 16, 17], [18, 19, 22, 21, 20], [23, 24, 25, 27, 26]], [27, 24, 22, 20, 19, 17, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 16, 18, 21, 23, 25, 28, 26, 29], [21, 19, 16, 13, 14, 11, 8, 5, 6, 3, 1, 4, 7, 10, 9, 12, 15, 18, 17, 20, 23, 22, 25, 26, 24]⟩,
  ⟨27, 25, 2, 2, 3, [[0, 1, 2, 3], [2, 4, 6, 5], [7, 8, 11, 10, 9], [12, 13, 16, 15, 14], [17, 18, 19], [20, 21, 22], [23, 24, 25, 27, 26]], [27, 24, 22, 19, 20, 17, 15, 12, 10, 7, 5, 4, 3, 6, 8, 9, 11, 13, 14, 16, 18, 21, 23, 25, 28, 26, 29], [21, 19, 16, 17, 14, 11, 12, 9, 6, 7, 4, 1, 3, 5, 8, 10, 13, 15, 18, 20, 23, 22, 25, 26, 24]⟩,
  ⟨27, 25, 3, 0, 4, [[0, 1, 3], [2, 3, 5, 6, 4], [7, 8, 11, 10, 9], [12, 13, 16, 15, 14], [17, 18, 19], [20, 21, 22], [23, 24, 25, 27, 26]], [27, 24, 22, 19, 20, 17, 15, 12, 10, 7, 5, 4, 3, 6, 8, 9, 11, 13, 14, 16, 18, 21, 23, 25, 28, 26, 29], [21, 19, 16, 17, 14, 11, 12, 9, 6, 7, 4, 1, 2, 5, 8, 10, 13, 15, 18, 20, 23, 22, 25, 26, 24]⟩,
  ⟨27, 25, 3, 5, 0, [[0, 1, 2, 3], [2, 4, 5], [6, 7, 8, 9], [10, 11, 12, 13], [14, 15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 27, 26]], [27, 24, 22, 19, 17, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 16, 18, 21, 20, 23, 25, 28, 26, 29], [22, 20, 17, 18, 15, 12, 9, 10, 7, 4, 1, 3, 6, 5, 8, 11, 14, 13, 16, 19, 21, 24, 23, 26, 25]⟩,
  ⟨27, 25, 4, 3, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25, 27, 26]], [27, 24, 22, 19, 20, 17, 15, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 14, 13, 16, 18, 21, 23, 25, 28, 26, 29], [21, 19, 16, 17, 14, 12, 9, 6, 7, 4, 1, 3, 5, 8, 11, 10, 13, 15, 18, 20, 23, 22, 25, 26, 24]⟩,
  ⟨27, 25, 5, 1, 2, [[0, 1, 2, 3], [2, 4, 5], [6, 7, 10, 9, 8], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25, 27, 26]], [27, 24, 22, 19, 20, 17, 15, 12, 10, 8, 7, 5, 3, 4, 6, 9, 11, 14, 13, 16, 18, 21, 23, 25, 28, 26, 29], [21, 19, 16, 17, 14, 12, 9, 7, 4, 1, 3, 6, 5, 8, 11, 10, 13, 15, 18, 20, 23, 22, 25, 26, 24]⟩,
  ⟨27, 25, 7, 2, 0, [[0, 1, 2, 3], [2, 4, 5], [6, 7, 8], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 27, 26]], [27, 24, 22, 19, 17, 14, 15, 12, 10, 7, 5, 3, 4, 6, 9, 8, 11, 13, 16, 18, 21, 20, 23, 25, 28, 26, 29], [22, 20, 17, 18, 15, 13, 10, 8, 5, 6, 3, 1, 4, 7, 9, 12, 11, 14, 16, 19, 21, 24, 23, 26, 25]⟩,
  ⟨27, 25, 8, 0, 1, [[1, 2, 3], [2, 4, 5], [5, 6, 7], [8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25, 27, 26]], [27, 24, 22, 19, 20, 17, 15, 12, 10, 7, 8, 5, 3, 4, 6, 9, 11, 14, 13, 16, 18, 21, 23, 25, 28, 26, 29], [21, 19, 16, 17, 14, 12, 9, 7, 4, 1, 0, 3, 6, 8, 11, 10, 13, 15, 18, 20, 23, 22, 25, 26, 24]⟩,
  ⟨27, 26, 0, 2, 4, [[1, 3, 2, 4], [4, 5, 6, 7], [8, 9, 12, 11, 10], [13, 14, 17, 16, 15], [18, 19, 22, 21, 20], [23, 24, 25, 27, 26]], [27, 24, 22, 20, 19, 17, 15, 14, 12, 10, 9, 7, 5, 3, 4, 6, 8, 11, 13, 16, 18, 21, 23, 25, 28, 26, 29], [21, 19, 16, 14, 11, 9, 6, 3, 0, 1, 2, 5, 8, 7, 10, 13, 12, 15, 18, 17, 20, 23, 22, 25, 26, 24]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk2_valid : rowChunk2.all ShortRow.check = true := by rfl

def rowChunk3 : List ShortRow := [
  ⟨27, 26, 0, 7, 0, [[1, 3, 2, 4], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14, 15], [16, 17, 18, 19], [20, 21, 22, 23], [24, 25, 27, 26]], [27, 24, 22, 20, 18, 16, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 28, 26, 29], [22, 19, 20, 17, 14, 11, 12, 9, 6, 3, 0, 1, 2, 5, 8, 7, 10, 13, 16, 15, 18, 21, 24, 23, 26, 25]⟩,
  ⟨27, 26, 1, 0, 5, [[1, 2, 3], [4, 5, 8, 7, 6], [8, 9, 12, 11, 10], [13, 14, 17, 16, 15], [18, 19, 22, 21, 20], [23, 24, 25, 27, 26]], [27, 24, 22, 20, 19, 17, 15, 14, 12, 10, 9, 7, 4, 3, 5, 6, 8, 11, 13, 16, 18, 21, 23, 25, 28, 26, 29], [21, 19, 16, 14, 11, 9, 6, 3, 0, 1, 4, 2, 5, 7, 10, 13, 12, 15, 18, 17, 20, 23, 22, 25, 26, 24]⟩,
  ⟨27, 26, 1, 5, 1, [[1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 17, 18], [19, 20, 21, 22], [23, 24, 25, 27, 26]], [27, 24, 22, 20, 18, 16, 14, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 28, 26, 29], [21, 18, 19, 16, 13, 10, 11, 8, 5, 3, 0, 1, 4, 7, 6, 9, 12, 15, 14, 17, 20, 23, 22, 25, 26, 24]⟩,
  ⟨27, 26, 2, 3, 2, [[1, 3, 2, 4], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 16, 15, 14], [17, 18, 19], [20, 21, 22], [23, 24, 25, 27, 26]], [27, 24, 22, 19, 20, 17, 15, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 14, 16, 18, 21, 23, 25, 28, 26, 29], [21, 19, 16, 17, 14, 11, 12, 9, 6, 3, 0, 1, 2, 5, 8, 7, 10, 13, 15, 18, 20, 23, 22, 25, 26, 24]⟩,
  ⟨27, 26, 3, 1, 3, [[1, 2, 3], [2, 4, 6, 5], [7, 8, 11, 10, 9], [12, 13, 16, 15, 14], [17, 18, 19], [20, 21, 22], [23, 24, 25, 27, 26]], [27, 24, 22, 19, 20, 17, 15, 12, 10, 7, 5, 4, 3, 6, 8, 9, 11, 13, 14, 16, 18, 21, 23, 25, 28, 26, 29], [21, 19, 16, 17, 14, 11, 12, 9, 6, 7, 4, 1, 0, 3, 5, 8, 10, 13, 15, 18, 20, 23, 22, 25, 26, 24]⟩,
  ⟨27, 26, 4, 4, 0, [[1, 3, 2, 4], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 27, 26]], [27, 24, 22, 19, 17, 14, 15, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 16, 18, 21, 20, 23, 25, 28, 26, 29], [22, 20, 17, 18, 15, 13, 10, 7, 8, 5, 2, 1, 0, 3, 6, 9, 12, 11, 14, 16, 19, 21, 24, 23, 26, 25]⟩,
  ⟨27, 26, 5, 2, 1, [[1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25, 27, 26]], [27, 24, 22, 19, 20, 17, 15, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 14, 13, 16, 18, 21, 23, 25, 28, 26, 29], [21, 19, 16, 17, 14, 12, 9, 6, 7, 4, 1, 0, 3, 5, 8, 11, 10, 13, 15, 18, 20, 23, 22, 25, 26, 24]⟩,
  ⟨27, 26, 6, 0, 2, [[1, 3, 2, 5, 4], [5, 6, 7], [8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25, 27, 26]], [27, 24, 22, 19, 20, 17, 15, 12, 10, 7, 8, 5, 3, 4, 6, 9, 11, 14, 13, 16, 18, 21, 23, 25, 28, 26, 29], [21, 19, 16, 17, 14, 12, 9, 7, 4, 2, 1, 0, 3, 6, 8, 11, 10, 13, 15, 18, 20, 23, 22, 25, 26, 24]⟩,
  ⟨27, 26, 8, 1, 0, [[1, 2, 3], [2, 4, 5], [6, 7, 8], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 27, 26]], [27, 24, 22, 19, 17, 14, 15, 12, 10, 7, 5, 3, 4, 6, 9, 8, 11, 13, 16, 18, 21, 20, 23, 25, 28, 26, 29], [22, 20, 17, 18, 15, 13, 10, 8, 5, 6, 3, 0, 1, 4, 7, 9, 12, 11, 14, 16, 19, 21, 24, 23, 26, 25]⟩,
  ⟨27, 27, 0, 3, 3, [[1, 3, 2, 4], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 17, 16, 15], [18, 19, 22, 21, 20], [23, 24, 25, 27, 26]], [27, 24, 22, 20, 19, 17, 15, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 16, 18, 21, 23, 25, 28, 26, 29], [21, 19, 16, 14, 11, 8, 9, 6, 3, 0, 1, 2, 5, 4, 7, 10, 13, 12, 15, 18, 17, 20, 23, 22, 25, 26, 24]⟩,
  ⟨27, 27, 1, 1, 4, [[1, 2, 3], [4, 5, 6, 7], [8, 9, 12, 11, 10], [13, 14, 17, 16, 15], [18, 19, 22, 21, 20], [23, 24, 25, 27, 26]], [27, 24, 22, 20, 19, 17, 15, 14, 12, 10, 9, 7, 5, 3, 4, 6, 8, 11, 13, 16, 18, 21, 23, 25, 28, 26, 29], [21, 19, 16, 14, 11, 9, 6, 3, 0, 1, 4, 2, 5, 8, 7, 10, 13, 12, 15, 18, 17, 20, 23, 22, 25, 26, 24]⟩,
  ⟨27, 27, 1, 6, 0, [[1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14, 15], [16, 17, 18, 19], [20, 21, 22, 23], [24, 25, 27, 26]], [27, 24, 22, 20, 18, 16, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 28, 26, 29], [22, 19, 20, 17, 14, 11, 12, 9, 6, 3, 0, 1, 4, 2, 5, 8, 7, 10, 13, 16, 15, 18, 21, 24, 23, 26, 25]⟩,
  ⟨27, 27, 2, 4, 1, [[1, 3, 2, 4], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25, 27, 26]], [27, 24, 22, 19, 20, 17, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 16, 18, 21, 23, 25, 28, 26, 29], [21, 19, 16, 17, 14, 11, 8, 9, 6, 3, 0, 1, 2, 5, 4, 7, 10, 13, 12, 15, 18, 20, 23, 22, 25, 26, 24]⟩,
  ⟨27, 27, 3, 2, 2, [[1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 16, 15, 14], [17, 18, 19], [20, 21, 22], [23, 24, 25, 27, 26]], [27, 24, 22, 19, 20, 17, 15, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 14, 16, 18, 21, 23, 25, 28, 26, 29], [21, 19, 16, 17, 14, 11, 12, 9, 6, 3, 0, 1, 4, 2, 5, 8, 7, 10, 13, 15, 18, 20, 23, 22, 25, 26, 24]⟩,
  ⟨27, 27, 4, 0, 3, [[1, 3, 2, 5, 4], [6, 7, 10, 9, 8], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25, 27, 26]], [27, 24, 22, 19, 20, 17, 15, 12, 10, 8, 7, 5, 3, 4, 6, 9, 11, 14, 13, 16, 18, 21, 23, 25, 28, 26, 29], [21, 19, 16, 17, 14, 12, 9, 7, 4, 2, 1, 0, 3, 6, 5, 8, 11, 10, 13, 15, 18, 20, 23, 22, 25, 26, 24]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk3_valid : rowChunk3.all ShortRow.check = true := by rfl

def rowChunk4 : List ShortRow := [
  ⟨27, 27, 5, 3, 0, [[1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 27, 26]], [27, 24, 22, 19, 17, 14, 15, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 16, 18, 21, 20, 23, 25, 28, 26, 29], [22, 20, 17, 18, 15, 13, 10, 7, 8, 5, 2, 4, 1, 0, 3, 6, 9, 12, 11, 14, 16, 19, 21, 24, 23, 26, 25]⟩,
  ⟨27, 27, 6, 1, 1, [[1, 3, 2, 4], [5, 6, 7], [8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25, 27, 26]], [27, 24, 22, 19, 20, 17, 15, 12, 10, 7, 8, 5, 3, 4, 6, 9, 11, 14, 13, 16, 18, 21, 23, 25, 28, 26, 29], [21, 19, 16, 17, 14, 12, 9, 7, 4, 5, 2, 1, 0, 3, 6, 8, 11, 10, 13, 15, 18, 20, 23, 22, 25, 26, 24]⟩,
  ⟨27, 27, 9, 0, 0, [[0, 1, 3], [2, 4, 5], [24, 25, 26], [6, 7, 8], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23]], [27, 24, 22, 19, 17, 14, 15, 12, 10, 7, 5, 3, 4, 6, 9, 8, 11, 13, 16, 18, 21, 20, 23, 25, 28, 26, 29], [1, 2, 3, 6, 5, 8, 10, 13, 15, 18, 17, 20, 22, 25, 27, 26, 23, 24, 21, 19, 16, 14, 11, 12, 9, 7, 4]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk4_valid : rowChunk4.all ShortRow.check = true := by rfl

def shortTable : List ShortRow := rowChunk0 ++ rowChunk1 ++ rowChunk2 ++ rowChunk3 ++ rowChunk4

theorem shortTable_valid :
    shortTable.all ShortRow.check = true := by
  simp [shortTable, List.all_append, rowChunk0_valid, rowChunk1_valid, rowChunk2_valid, rowChunk3_valid, rowChunk4_valid]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem shortTable_exact_keys :
    shortTable.map ShortRow.key = shortKeys 27 27 := by rfl

theorem short_gap_base {n k x y z : ℕ} (hlo : 27 ≤ n) (hhi : n ≤ 27)
    (hk : 6 ≤ k) (hle : k ≤ n) (hgap : n ≤ k + 5)
    (hwt : 3*x + 4*y + 5*z + k = 2*n) :
    ∃ r : ShortRow, r.key = (n,k,x,y,z) ∧ r.Valid := by
  have hm := mem_shortKeys hlo hhi hk hle hgap hwt
  rw [← shortTable_exact_keys] at hm
  rcases List.mem_map.mp hm with ⟨r, hr, hkey⟩
  exact ⟨r, hkey, ShortRow.ofCheck ((List.all_eq_true.mp shortTable_valid) r hr)⟩


end WidthThreeSplice.Base27_27

namespace WidthThreeSplice.Base28_28
def rowChunk0 : List ShortRow := [
  ⟨28, 23, 0, 2, 5, [[0, 1, 2, 3], [1, 3, 6, 5, 4], [6, 7, 8, 9], [9, 10, 13, 12, 11], [14, 15, 18, 17, 16], [19, 20, 23, 22, 21], [24, 25, 26, 28, 27]], [28, 25, 23, 21, 20, 18, 16, 15, 13, 11, 10, 8, 6, 4, 3, 5, 7, 9, 12, 14, 17, 19, 22, 24, 26, 29, 27, 30], [22, 20, 17, 15, 12, 10, 7, 4, 2, 5, 8, 11, 14, 13, 16, 19, 18, 21, 24, 23, 26, 27, 25]⟩,
  ⟨28, 23, 0, 7, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11, 12], [12, 13, 14, 15], [16, 17, 18, 19], [20, 21, 22, 23], [24, 25, 26, 28, 27]], [28, 25, 23, 21, 19, 17, 15, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 29, 27, 30], [22, 19, 20, 17, 14, 11, 8, 5, 3, 1, 4, 7, 10, 13, 16, 15, 18, 21, 24, 23, 26, 27, 25]⟩,
  ⟨28, 23, 1, 0, 6, [[0, 1, 3], [2, 3, 6, 5, 4], [6, 7, 10, 9, 8], [10, 11, 14, 13, 12], [14, 15, 18, 17, 16], [19, 20, 23, 22, 21], [24, 25, 26, 28, 27]], [28, 25, 23, 21, 20, 18, 16, 15, 13, 10, 8, 7, 5, 3, 4, 6, 9, 11, 12, 14, 17, 19, 22, 24, 26, 29, 27, 30], [22, 20, 17, 15, 12, 9, 7, 4, 1, 2, 5, 8, 11, 13, 16, 19, 18, 21, 24, 23, 26, 27, 25]⟩,
  ⟨28, 23, 1, 5, 2, [[0, 1, 3], [1, 2, 3, 4], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 17, 18], [19, 20, 23, 22, 21], [24, 25, 26, 28, 27]], [28, 25, 23, 21, 20, 18, 16, 14, 12, 10, 8, 6, 3, 5, 4, 7, 9, 11, 13, 15, 17, 19, 22, 24, 26, 29, 27, 30], [22, 20, 17, 14, 15, 12, 9, 6, 7, 5, 8, 11, 10, 13, 16, 19, 18, 21, 24, 23, 26, 27, 25]⟩,
  ⟨28, 23, 2, 3, 3, [[0, 1, 2, 3], [1, 3, 6, 5, 4], [6, 7, 8, 9], [9, 10, 11, 12], [13, 14, 17, 16, 15], [18, 19, 20], [21, 22, 23], [24, 25, 26, 28, 27]], [28, 25, 23, 20, 21, 18, 16, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 15, 17, 19, 22, 24, 26, 29, 27, 30], [22, 20, 17, 18, 15, 12, 13, 10, 7, 4, 2, 5, 8, 11, 14, 16, 19, 21, 24, 23, 26, 27, 25]⟩,
  ⟨28, 23, 3, 1, 4, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 9, 8, 7], [9, 10, 13, 12, 11], [13, 14, 17, 16, 15], [18, 19, 20], [21, 22, 23], [24, 25, 26, 28, 27]], [28, 25, 23, 20, 21, 18, 16, 13, 11, 10, 8, 5, 3, 4, 6, 7, 9, 12, 14, 15, 17, 19, 22, 24, 26, 29, 27, 30], [22, 20, 17, 18, 15, 12, 10, 7, 4, 1, 3, 6, 8, 11, 14, 16, 19, 21, 24, 23, 26, 27, 25]⟩,
  ⟨28, 23, 3, 6, 0, [[0, 1, 3], [1, 2, 3, 4], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 28, 27]], [28, 25, 23, 20, 18, 16, 14, 12, 10, 8, 6, 3, 5, 4, 7, 9, 11, 13, 15, 17, 19, 22, 21, 24, 26, 29, 27, 30], [23, 21, 18, 19, 16, 13, 10, 11, 8, 5, 7, 6, 9, 12, 15, 14, 17, 20, 22, 25, 24, 27, 26]⟩,
  ⟨28, 23, 4, 4, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11, 12], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26, 28, 27]], [28, 25, 23, 20, 21, 18, 16, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 15, 14, 17, 19, 22, 24, 26, 29, 27, 30], [22, 20, 17, 18, 15, 13, 10, 7, 4, 1, 3, 5, 8, 11, 14, 16, 19, 21, 24, 23, 26, 27, 25]⟩,
  ⟨28, 23, 5, 2, 2, [[0, 1, 3], [1, 2, 3, 4], [2, 4, 6, 5], [7, 8, 11, 10, 9], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26, 28, 27]], [28, 25, 23, 20, 21, 18, 16, 13, 11, 9, 8, 6, 3, 5, 4, 7, 10, 12, 15, 14, 17, 19, 22, 24, 26, 29, 27, 30], [22, 20, 17, 18, 15, 13, 10, 8, 5, 7, 6, 9, 12, 11, 14, 16, 19, 21, 24, 23, 26, 27, 25]⟩,
  ⟨28, 23, 6, 0, 3, [[0, 1, 4, 2, 3], [1, 2, 5, 6, 3], [6, 7, 8], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26, 28, 27]], [28, 25, 23, 20, 21, 18, 16, 13, 11, 8, 9, 6, 4, 3, 5, 7, 10, 12, 15, 14, 17, 19, 22, 24, 26, 29, 27, 30], [22, 20, 17, 18, 15, 13, 10, 8, 5, 4, 7, 9, 12, 11, 14, 16, 19, 21, 24, 23, 26, 27, 25]⟩,
  ⟨28, 23, 7, 3, 0, [[0, 1, 3], [1, 2, 3, 4], [2, 4, 6, 5], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 28, 27]], [28, 25, 23, 20, 18, 15, 16, 13, 11, 8, 6, 3, 5, 4, 7, 10, 9, 12, 14, 17, 19, 22, 21, 24, 26, 29, 27, 30], [23, 21, 18, 19, 16, 14, 11, 9, 6, 7, 5, 8, 10, 13, 12, 15, 17, 20, 22, 25, 24, 27, 26]⟩,
  ⟨28, 23, 8, 1, 1, [[0, 1, 3], [1, 2, 4], [2, 3, 6, 5], [6, 7, 8], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26, 28, 27]], [28, 25, 23, 20, 21, 18, 16, 13, 11, 8, 9, 6, 4, 3, 5, 7, 10, 12, 15, 14, 17, 19, 22, 24, 26, 29, 27, 30], [22, 20, 17, 18, 15, 13, 10, 8, 5, 4, 7, 9, 12, 11, 14, 16, 19, 21, 24, 23, 26, 27, 25]⟩,
  ⟨28, 23, 11, 0, 0, [[0, 1, 3], [1, 2, 4], [4, 5, 6], [7, 8, 9], [9, 10, 11], [12, 13, 14], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25], [26, 27, 28]], [28, 25, 22, 23, 20, 18, 15, 13, 10, 8, 5, 3, 4, 7, 6, 9, 12, 11, 14, 17, 16, 19, 21, 24, 26, 29, 27, 30], [24, 22, 19, 20, 17, 15, 12, 10, 7, 5, 2, 3, 6, 8, 11, 13, 16, 18, 21, 23, 26, 25, 27]⟩,
  ⟨28, 24, 0, 3, 4, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 13, 12, 11], [14, 15, 18, 17, 16], [19, 20, 23, 22, 21], [24, 25, 26, 28, 27]], [28, 25, 23, 21, 20, 18, 16, 15, 13, 11, 10, 8, 6, 3, 4, 5, 7, 9, 12, 14, 17, 19, 22, 24, 26, 29, 27, 30], [22, 20, 17, 15, 12, 10, 7, 4, 1, 3, 5, 8, 11, 14, 13, 16, 19, 18, 21, 24, 23, 26, 27, 25]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk0_valid : rowChunk0.all ShortRow.check = true := by rfl

def rowChunk1 : List ShortRow := [
  ⟨28, 24, 0, 8, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11, 12], [13, 14, 15, 16], [17, 18, 19, 20], [21, 22, 23, 24], [25, 26, 28, 27]], [28, 25, 23, 21, 19, 17, 15, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 29, 27, 30], [23, 20, 21, 18, 15, 12, 13, 10, 7, 4, 1, 3, 5, 8, 11, 14, 17, 16, 19, 22, 25, 24, 27, 26]⟩,
  ⟨28, 24, 1, 1, 5, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 9, 8, 7], [9, 10, 13, 12, 11], [14, 15, 18, 17, 16], [19, 20, 23, 22, 21], [24, 25, 26, 28, 27]], [28, 25, 23, 21, 20, 18, 16, 15, 13, 11, 10, 8, 5, 3, 4, 6, 7, 9, 12, 14, 17, 19, 22, 24, 26, 29, 27, 30], [22, 20, 17, 15, 12, 10, 7, 4, 1, 3, 6, 8, 11, 14, 13, 16, 19, 18, 21, 24, 23, 26, 27, 25]⟩,
  ⟨28, 24, 1, 6, 1, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [8, 9, 10, 11], [12, 13, 14, 15], [16, 17, 18, 19], [20, 21, 22, 23], [24, 25, 26, 28, 27]], [28, 25, 23, 21, 19, 17, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 29, 27, 30], [22, 19, 20, 17, 14, 11, 12, 9, 6, 3, 1, 4, 7, 10, 13, 16, 15, 18, 21, 24, 23, 26, 27, 25]⟩,
  ⟨28, 24, 2, 4, 2, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11, 12], [13, 14, 17, 16, 15], [18, 19, 20], [21, 22, 23], [24, 25, 26, 28, 27]], [28, 25, 23, 20, 21, 18, 16, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 14, 15, 17, 19, 22, 24, 26, 29, 27, 30], [22, 20, 17, 18, 15, 12, 13, 10, 7, 4, 1, 3, 5, 8, 11, 14, 16, 19, 21, 24, 23, 26, 27, 25]⟩,
  ⟨28, 24, 3, 2, 3, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [8, 9, 12, 11, 10], [13, 14, 17, 16, 15], [18, 19, 20], [21, 22, 23], [24, 25, 26, 28, 27]], [28, 25, 23, 20, 21, 18, 16, 13, 11, 8, 6, 4, 3, 5, 7, 9, 10, 12, 14, 15, 17, 19, 22, 24, 26, 29, 27, 30], [22, 20, 17, 18, 15, 12, 13, 10, 7, 4, 1, 3, 6, 9, 11, 14, 16, 19, 21, 24, 23, 26, 27, 25]⟩,
  ⟨28, 24, 4, 0, 4, [[0, 1, 4, 2, 3], [1, 2, 5, 6, 3], [7, 8, 11, 10, 9], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26, 28, 27]], [28, 25, 23, 20, 21, 18, 16, 13, 11, 9, 8, 6, 4, 3, 5, 7, 10, 12, 15, 14, 17, 19, 22, 24, 26, 29, 27, 30], [22, 20, 17, 18, 15, 13, 10, 8, 5, 4, 7, 6, 9, 12, 11, 14, 16, 19, 21, 24, 23, 26, 27, 25]⟩,
  ⟨28, 24, 4, 5, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 28, 27]], [28, 25, 23, 20, 18, 15, 16, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 14, 17, 19, 22, 21, 24, 26, 29, 27, 30], [23, 21, 18, 19, 16, 14, 11, 8, 5, 3, 1, 4, 7, 10, 13, 12, 15, 17, 20, 22, 25, 24, 27, 26]⟩,
  ⟨28, 24, 5, 3, 1, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [8, 9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26, 28, 27]], [28, 25, 23, 20, 21, 18, 16, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 15, 14, 17, 19, 22, 24, 26, 29, 27, 30], [22, 20, 17, 18, 15, 13, 10, 7, 4, 1, 3, 6, 9, 12, 11, 14, 16, 19, 21, 24, 23, 26, 27, 25]⟩,
  ⟨28, 24, 6, 1, 2, [[0, 1, 2, 3], [1, 3, 6, 5, 4], [6, 7, 8], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26, 28, 27]], [28, 25, 23, 20, 21, 18, 16, 13, 11, 8, 9, 6, 4, 3, 5, 7, 10, 12, 15, 14, 17, 19, 22, 24, 26, 29, 27, 30], [22, 20, 17, 18, 15, 13, 10, 8, 5, 2, 4, 7, 9, 12, 11, 14, 16, 19, 21, 24, 23, 26, 27, 25]⟩,
  ⟨28, 24, 8, 2, 0, [[0, 1, 3], [1, 2, 3, 4], [5, 6, 7], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 28, 27]], [28, 25, 23, 20, 18, 15, 16, 13, 11, 8, 6, 3, 5, 4, 7, 10, 9, 12, 14, 17, 19, 22, 21, 24, 26, 29, 27, 30], [23, 21, 18, 19, 16, 14, 11, 9, 6, 4, 2, 5, 8, 10, 13, 12, 15, 17, 20, 22, 25, 24, 27, 26]⟩,
  ⟨28, 24, 9, 0, 1, [[0, 1, 3], [1, 2, 4], [2, 3, 5], [6, 7, 8], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26, 28, 27]], [28, 25, 23, 20, 21, 18, 16, 13, 11, 8, 9, 6, 3, 4, 5, 7, 10, 12, 15, 14, 17, 19, 22, 24, 26, 29, 27, 30], [22, 20, 17, 18, 15, 13, 10, 8, 5, 6, 4, 7, 9, 12, 11, 14, 16, 19, 21, 24, 23, 26, 27, 25]⟩,
  ⟨28, 25, 0, 4, 3, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [10, 11, 12, 13], [14, 15, 18, 17, 16], [19, 20, 23, 22, 21], [24, 25, 26, 28, 27]], [28, 25, 23, 21, 20, 18, 16, 15, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 14, 17, 19, 22, 24, 26, 29, 27, 30], [22, 20, 17, 15, 12, 9, 10, 7, 4, 1, 3, 5, 8, 11, 14, 13, 16, 19, 18, 21, 24, 23, 26, 27, 25]⟩,
  ⟨28, 25, 1, 2, 4, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [9, 10, 13, 12, 11], [14, 15, 18, 17, 16], [19, 20, 23, 22, 21], [24, 25, 26, 28, 27]], [28, 25, 23, 21, 20, 18, 16, 15, 13, 11, 10, 8, 6, 4, 3, 5, 7, 9, 12, 14, 17, 19, 22, 24, 26, 29, 27, 30], [22, 20, 17, 15, 12, 10, 7, 4, 1, 3, 6, 9, 8, 11, 14, 13, 16, 19, 18, 21, 24, 23, 26, 27, 25]⟩,
  ⟨28, 25, 1, 7, 0, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 15, 16], [17, 18, 19, 20], [21, 22, 23, 24], [25, 26, 28, 27]], [28, 25, 23, 21, 19, 17, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 29, 27, 30], [23, 20, 21, 18, 15, 12, 13, 10, 7, 4, 1, 3, 6, 9, 8, 11, 14, 17, 16, 19, 22, 25, 24, 27, 26]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk1_valid : rowChunk1.all ShortRow.check = true := by rfl

def rowChunk2 : List ShortRow := [
  ⟨28, 25, 2, 0, 5, [[0, 1, 4, 2, 3], [4, 5, 8, 7, 6], [8, 9, 12, 11, 10], [13, 14, 17, 16, 15], [18, 19, 20], [21, 22, 23], [24, 25, 26, 28, 27]], [28, 25, 23, 20, 21, 18, 16, 13, 11, 8, 6, 5, 3, 4, 7, 9, 10, 12, 14, 15, 17, 19, 22, 24, 26, 29, 27, 30], [22, 20, 17, 18, 15, 12, 13, 10, 7, 5, 2, 1, 3, 6, 9, 11, 14, 16, 19, 21, 24, 23, 26, 27, 25]⟩,
  ⟨28, 25, 2, 5, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [10, 11, 12, 13], [14, 15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26, 28, 27]], [28, 25, 23, 20, 21, 18, 16, 14, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 15, 17, 19, 22, 24, 26, 29, 27, 30], [22, 20, 17, 18, 15, 12, 9, 10, 7, 4, 1, 3, 5, 8, 11, 14, 13, 16, 19, 21, 24, 23, 26, 27, 25]⟩,
  ⟨28, 25, 3, 3, 2, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 17, 16, 15], [18, 19, 20], [21, 22, 23], [24, 25, 26, 28, 27]], [28, 25, 23, 20, 21, 18, 16, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 15, 17, 19, 22, 24, 26, 29, 27, 30], [22, 20, 17, 18, 15, 12, 13, 10, 7, 4, 1, 3, 6, 9, 8, 11, 14, 16, 19, 21, 24, 23, 26, 27, 25]⟩,
  ⟨28, 25, 4, 1, 3, [[0, 1, 2, 3], [1, 3, 5, 6, 4], [7, 8, 11, 10, 9], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26, 28, 27]], [28, 25, 23, 20, 21, 18, 16, 13, 11, 9, 8, 6, 3, 4, 5, 7, 10, 12, 15, 14, 17, 19, 22, 24, 26, 29, 27, 30], [22, 20, 17, 18, 15, 13, 10, 8, 5, 2, 4, 7, 6, 9, 12, 11, 14, 16, 19, 21, 24, 23, 26, 27, 25]⟩,
  ⟨28, 25, 5, 4, 0, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 28, 27]], [28, 25, 23, 20, 18, 15, 16, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 17, 19, 22, 21, 24, 26, 29, 27, 30], [23, 21, 18, 19, 16, 14, 11, 8, 9, 6, 3, 1, 4, 7, 10, 13, 12, 15, 17, 20, 22, 25, 24, 27, 26]⟩,
  ⟨28, 25, 6, 2, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26, 28, 27]], [28, 25, 23, 20, 21, 18, 16, 13, 11, 8, 9, 6, 3, 4, 5, 7, 10, 12, 15, 14, 17, 19, 22, 24, 26, 29, 27, 30], [22, 20, 17, 18, 15, 13, 10, 8, 5, 3, 1, 4, 7, 9, 12, 11, 14, 16, 19, 21, 24, 23, 26, 27, 25]⟩,
  ⟨28, 25, 7, 0, 2, [[0, 1, 3], [2, 3, 6, 5, 4], [6, 7, 8], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26, 28, 27]], [28, 25, 23, 20, 21, 18, 16, 13, 11, 8, 9, 6, 4, 3, 5, 7, 10, 12, 15, 14, 17, 19, 22, 24, 26, 29, 27, 30], [22, 20, 17, 18, 15, 13, 10, 8, 5, 2, 1, 4, 7, 9, 12, 11, 14, 16, 19, 21, 24, 23, 26, 27, 25]⟩,
  ⟨28, 25, 9, 1, 0, [[0, 1, 3], [2, 3, 4], [5, 6, 7], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 28, 27]], [28, 25, 23, 20, 18, 15, 16, 13, 11, 8, 6, 3, 5, 4, 7, 10, 9, 12, 14, 17, 19, 22, 21, 24, 26, 29, 27, 30], [23, 21, 18, 19, 16, 14, 11, 9, 6, 4, 1, 2, 5, 8, 10, 13, 12, 15, 17, 20, 22, 25, 24, 27, 26]⟩,
  ⟨28, 26, 0, 0, 6, [[0, 1, 4, 2, 3], [4, 5, 8, 7, 6], [9, 10, 13, 12, 11], [14, 15, 18, 17, 16], [19, 20, 23, 22, 21], [24, 25, 26, 28, 27]], [28, 25, 23, 21, 20, 18, 16, 15, 13, 11, 10, 8, 6, 5, 3, 4, 7, 9, 12, 14, 17, 19, 22, 24, 26, 29, 27, 30], [22, 20, 17, 15, 12, 10, 7, 5, 2, 1, 3, 6, 9, 8, 11, 14, 13, 16, 19, 18, 21, 24, 23, 26, 27, 25]⟩,
  ⟨28, 26, 0, 5, 2, [[0, 1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 17, 18], [19, 20, 23, 22, 21], [24, 25, 26, 28, 27]], [28, 25, 23, 21, 20, 18, 16, 14, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 15, 17, 19, 22, 24, 26, 29, 27, 30], [22, 20, 17, 14, 15, 12, 9, 6, 7, 4, 1, 3, 5, 8, 11, 10, 13, 16, 19, 18, 21, 24, 23, 26, 27, 25]⟩,
  ⟨28, 26, 1, 3, 3, [[0, 1, 2, 3], [2, 4, 5], [6, 7, 8, 9], [10, 11, 12, 13], [14, 15, 18, 17, 16], [19, 20, 23, 22, 21], [24, 25, 26, 28, 27]], [28, 25, 23, 21, 20, 18, 16, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 17, 19, 22, 24, 26, 29, 27, 30], [22, 20, 17, 15, 12, 9, 10, 7, 4, 1, 3, 6, 5, 8, 11, 14, 13, 16, 19, 18, 21, 24, 23, 26, 27, 25]⟩,
  ⟨28, 26, 2, 1, 4, [[1, 3, 2, 4], [4, 5, 8, 7, 6], [8, 9, 12, 11, 10], [13, 14, 17, 16, 15], [18, 19, 20], [21, 22, 23], [24, 25, 26, 28, 27]], [28, 25, 23, 20, 21, 18, 16, 13, 11, 8, 6, 5, 3, 4, 7, 9, 10, 12, 14, 15, 17, 19, 22, 24, 26, 29, 27, 30], [22, 20, 17, 18, 15, 12, 13, 10, 7, 5, 2, 1, 0, 3, 6, 9, 11, 14, 16, 19, 21, 24, 23, 26, 27, 25]⟩,
  ⟨28, 26, 2, 6, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 28, 27]], [28, 25, 23, 20, 18, 16, 14, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 15, 17, 19, 22, 21, 24, 26, 29, 27, 30], [23, 21, 18, 19, 16, 13, 10, 11, 8, 5, 3, 1, 4, 7, 6, 9, 12, 15, 14, 17, 20, 22, 25, 24, 27, 26]⟩,
  ⟨28, 26, 3, 4, 1, [[0, 1, 2, 3], [2, 4, 5], [6, 7, 8, 9], [10, 11, 12, 13], [14, 15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26, 28, 27]], [28, 25, 23, 20, 21, 18, 16, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 15, 17, 19, 22, 24, 26, 29, 27, 30], [22, 20, 17, 18, 15, 12, 9, 10, 7, 4, 1, 3, 6, 5, 8, 11, 14, 13, 16, 19, 21, 24, 23, 26, 27, 25]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk2_valid : rowChunk2.all ShortRow.check = true := by rfl

def rowChunk3 : List ShortRow := [
  ⟨28, 26, 4, 2, 2, [[0, 1, 2, 3], [2, 4, 6, 5], [7, 8, 11, 10, 9], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26, 28, 27]], [28, 25, 23, 20, 21, 18, 16, 13, 11, 9, 8, 6, 3, 4, 5, 7, 10, 12, 15, 14, 17, 19, 22, 24, 26, 29, 27, 30], [22, 20, 17, 18, 15, 13, 10, 8, 5, 3, 1, 4, 7, 6, 9, 12, 11, 14, 16, 19, 21, 24, 23, 26, 27, 25]⟩,
  ⟨28, 26, 5, 0, 3, [[0, 1, 3], [2, 3, 5, 6, 4], [7, 8, 11, 10, 9], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26, 28, 27]], [28, 25, 23, 20, 21, 18, 16, 13, 11, 9, 8, 6, 3, 4, 5, 7, 10, 12, 15, 14, 17, 19, 22, 24, 26, 29, 27, 30], [22, 20, 17, 18, 15, 13, 10, 8, 5, 2, 1, 4, 7, 6, 9, 12, 11, 14, 16, 19, 21, 24, 23, 26, 27, 25]⟩,
  ⟨28, 26, 6, 3, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 28, 27]], [28, 25, 23, 20, 18, 15, 16, 13, 11, 8, 6, 3, 4, 5, 7, 10, 9, 12, 14, 17, 19, 22, 21, 24, 26, 29, 27, 30], [23, 21, 18, 19, 16, 14, 11, 9, 6, 7, 4, 1, 3, 5, 8, 10, 13, 12, 15, 17, 20, 22, 25, 24, 27, 26]⟩,
  ⟨28, 26, 7, 1, 1, [[0, 1, 2, 3], [2, 4, 5], [6, 7, 8], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26, 28, 27]], [28, 25, 23, 20, 21, 18, 16, 13, 11, 8, 9, 6, 4, 3, 5, 7, 10, 12, 15, 14, 17, 19, 22, 24, 26, 29, 27, 30], [22, 20, 17, 18, 15, 13, 10, 8, 5, 6, 3, 1, 4, 7, 9, 12, 11, 14, 16, 19, 21, 24, 23, 26, 27, 25]⟩,
  ⟨28, 26, 10, 0, 0, [[1, 2, 3], [4, 5, 6], [7, 8, 9], [9, 10, 11], [12, 13, 14], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25], [26, 27, 28]], [28, 25, 22, 23, 20, 18, 15, 13, 10, 8, 5, 3, 4, 7, 6, 9, 12, 11, 14, 17, 16, 19, 21, 24, 26, 29, 27, 30], [24, 22, 19, 20, 17, 15, 12, 10, 7, 5, 2, 4, 1, 0, 3, 6, 8, 11, 13, 16, 18, 21, 23, 26, 25, 27]⟩,
  ⟨28, 27, 0, 1, 5, [[1, 3, 2, 4], [4, 5, 8, 7, 6], [9, 10, 13, 12, 11], [14, 15, 18, 17, 16], [19, 20, 23, 22, 21], [24, 25, 26, 28, 27]], [28, 25, 23, 21, 20, 18, 16, 15, 13, 11, 10, 8, 6, 5, 3, 4, 7, 9, 12, 14, 17, 19, 22, 24, 26, 29, 27, 30], [22, 20, 17, 15, 12, 10, 7, 5, 2, 1, 0, 3, 6, 9, 8, 11, 14, 13, 16, 19, 18, 21, 24, 23, 26, 27, 25]⟩,
  ⟨28, 27, 0, 6, 1, [[1, 3, 2, 4], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14, 15], [16, 17, 18, 19], [20, 21, 22, 23], [24, 25, 26, 28, 27]], [28, 25, 23, 21, 19, 17, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 29, 27, 30], [22, 19, 20, 17, 14, 11, 12, 9, 6, 3, 0, 1, 2, 5, 8, 7, 10, 13, 16, 15, 18, 21, 24, 23, 26, 27, 25]⟩,
  ⟨28, 27, 1, 4, 2, [[1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 17, 18], [19, 20, 23, 22, 21], [24, 25, 26, 28, 27]], [28, 25, 23, 21, 20, 18, 16, 14, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 15, 17, 19, 22, 24, 26, 29, 27, 30], [22, 20, 17, 14, 15, 12, 9, 6, 7, 4, 1, 0, 3, 5, 8, 11, 10, 13, 16, 19, 18, 21, 24, 23, 26, 27, 25]⟩,
  ⟨28, 27, 2, 2, 3, [[1, 3, 2, 4], [4, 5, 6, 7], [8, 9, 12, 11, 10], [13, 14, 17, 16, 15], [18, 19, 20], [21, 22, 23], [24, 25, 26, 28, 27]], [28, 25, 23, 20, 21, 18, 16, 13, 11, 8, 6, 4, 3, 5, 7, 9, 10, 12, 14, 15, 17, 19, 22, 24, 26, 29, 27, 30], [22, 20, 17, 18, 15, 12, 13, 10, 7, 8, 5, 2, 1, 0, 3, 6, 9, 11, 14, 16, 19, 21, 24, 23, 26, 27, 25]⟩,
  ⟨28, 27, 3, 0, 4, [[1, 2, 3], [4, 5, 8, 7, 6], [8, 9, 12, 11, 10], [13, 14, 17, 16, 15], [18, 19, 20], [21, 22, 23], [24, 25, 26, 28, 27]], [28, 25, 23, 20, 21, 18, 16, 13, 11, 8, 6, 5, 3, 4, 7, 9, 10, 12, 14, 15, 17, 19, 22, 24, 26, 29, 27, 30], [22, 20, 17, 18, 15, 12, 13, 10, 7, 5, 2, 4, 1, 0, 3, 6, 9, 11, 14, 16, 19, 21, 24, 23, 26, 27, 25]⟩,
  ⟨28, 27, 3, 5, 0, [[1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 28, 27]], [28, 25, 23, 20, 18, 16, 14, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 15, 17, 19, 22, 21, 24, 26, 29, 27, 30], [23, 21, 18, 19, 16, 13, 10, 11, 8, 5, 3, 0, 1, 4, 7, 6, 9, 12, 15, 14, 17, 20, 22, 25, 24, 27, 26]⟩,
  ⟨28, 27, 4, 3, 1, [[1, 3, 2, 4], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26, 28, 27]], [28, 25, 23, 20, 21, 18, 16, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 15, 14, 17, 19, 22, 24, 26, 29, 27, 30], [22, 20, 17, 18, 15, 13, 10, 7, 8, 5, 2, 1, 0, 3, 6, 9, 12, 11, 14, 16, 19, 21, 24, 23, 26, 27, 25]⟩,
  ⟨28, 27, 5, 1, 2, [[1, 2, 3], [2, 4, 6, 5], [7, 8, 11, 10, 9], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26, 28, 27]], [28, 25, 23, 20, 21, 18, 16, 13, 11, 9, 8, 6, 3, 4, 5, 7, 10, 12, 15, 14, 17, 19, 22, 24, 26, 29, 27, 30], [22, 20, 17, 18, 15, 13, 10, 8, 5, 3, 0, 1, 4, 7, 6, 9, 12, 11, 14, 16, 19, 21, 24, 23, 26, 27, 25]⟩,
  ⟨28, 27, 7, 2, 0, [[1, 2, 3], [2, 4, 6, 5], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 28, 27]], [28, 25, 23, 20, 18, 15, 16, 13, 11, 8, 6, 3, 4, 5, 7, 10, 9, 12, 14, 17, 19, 22, 21, 24, 26, 29, 27, 30], [23, 21, 18, 19, 16, 14, 11, 9, 6, 7, 4, 1, 0, 3, 5, 8, 10, 13, 12, 15, 17, 20, 22, 25, 24, 27, 26]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk3_valid : rowChunk3.all ShortRow.check = true := by rfl

def rowChunk4 : List ShortRow := [
  ⟨28, 27, 8, 0, 1, [[1, 2, 3], [2, 4, 5], [6, 7, 8], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26, 28, 27]], [28, 25, 23, 20, 21, 18, 16, 13, 11, 8, 9, 6, 4, 3, 5, 7, 10, 12, 15, 14, 17, 19, 22, 24, 26, 29, 27, 30], [22, 20, 17, 18, 15, 13, 10, 8, 5, 6, 3, 0, 1, 4, 7, 9, 12, 11, 14, 16, 19, 21, 24, 23, 26, 27, 25]⟩,
  ⟨28, 28, 0, 2, 4, [[1, 3, 2, 4], [5, 6, 7, 8], [9, 10, 13, 12, 11], [14, 15, 18, 17, 16], [19, 20, 23, 22, 21], [24, 25, 26, 28, 27]], [28, 25, 23, 21, 20, 18, 16, 15, 13, 11, 10, 8, 6, 4, 3, 5, 7, 9, 12, 14, 17, 19, 22, 24, 26, 29, 27, 30], [22, 20, 17, 15, 12, 10, 7, 4, 5, 2, 1, 0, 3, 6, 9, 8, 11, 14, 13, 16, 19, 18, 21, 24, 23, 26, 27, 25]⟩,
  ⟨28, 28, 0, 7, 0, [[1, 3, 2, 4], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 15, 16], [17, 18, 19, 20], [21, 22, 23, 24], [25, 26, 28, 27]], [28, 25, 23, 21, 19, 17, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 29, 27, 30], [23, 20, 21, 18, 15, 12, 13, 10, 7, 4, 5, 2, 1, 0, 3, 6, 9, 8, 11, 14, 17, 16, 19, 22, 25, 24, 27, 26]⟩,
  ⟨28, 28, 1, 0, 5, [[1, 2, 3], [4, 5, 8, 7, 6], [9, 10, 13, 12, 11], [14, 15, 18, 17, 16], [19, 20, 23, 22, 21], [24, 25, 26, 28, 27]], [28, 25, 23, 21, 20, 18, 16, 15, 13, 11, 10, 8, 6, 5, 3, 4, 7, 9, 12, 14, 17, 19, 22, 24, 26, 29, 27, 30], [22, 20, 17, 15, 12, 10, 7, 5, 2, 4, 1, 0, 3, 6, 9, 8, 11, 14, 13, 16, 19, 18, 21, 24, 23, 26, 27, 25]⟩,
  ⟨28, 28, 1, 5, 1, [[1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14, 15], [16, 17, 18, 19], [20, 21, 22, 23], [24, 25, 26, 28, 27]], [28, 25, 23, 21, 19, 17, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 29, 27, 30], [22, 19, 20, 17, 14, 11, 12, 9, 6, 3, 0, 1, 4, 2, 5, 8, 7, 10, 13, 16, 15, 18, 21, 24, 23, 26, 27, 25]⟩,
  ⟨28, 28, 2, 3, 2, [[1, 3, 2, 4], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 17, 16, 15], [18, 19, 20], [21, 22, 23], [24, 25, 26, 28, 27]], [28, 25, 23, 20, 21, 18, 16, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 15, 17, 19, 22, 24, 26, 29, 27, 30], [22, 20, 17, 18, 15, 12, 13, 10, 7, 4, 5, 2, 1, 0, 3, 6, 9, 8, 11, 14, 16, 19, 21, 24, 23, 26, 27, 25]⟩,
  ⟨28, 28, 3, 1, 3, [[1, 2, 3], [4, 5, 6, 7], [8, 9, 12, 11, 10], [13, 14, 17, 16, 15], [18, 19, 20], [21, 22, 23], [24, 25, 26, 28, 27]], [28, 25, 23, 20, 21, 18, 16, 13, 11, 8, 6, 4, 3, 5, 7, 9, 10, 12, 14, 15, 17, 19, 22, 24, 26, 29, 27, 30], [22, 20, 17, 18, 15, 12, 13, 10, 7, 8, 5, 2, 4, 1, 0, 3, 6, 9, 11, 14, 16, 19, 21, 24, 23, 26, 27, 25]⟩,
  ⟨28, 28, 4, 4, 0, [[1, 3, 2, 4], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 28, 27]], [28, 25, 23, 20, 18, 15, 16, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 17, 19, 22, 21, 24, 26, 29, 27, 30], [23, 21, 18, 19, 16, 14, 11, 8, 9, 6, 3, 0, 1, 2, 5, 4, 7, 10, 13, 12, 15, 17, 20, 22, 25, 24, 27, 26]⟩,
  ⟨28, 28, 5, 2, 1, [[1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26, 28, 27]], [28, 25, 23, 20, 21, 18, 16, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 15, 14, 17, 19, 22, 24, 26, 29, 27, 30], [22, 20, 17, 18, 15, 13, 10, 7, 8, 5, 2, 4, 1, 0, 3, 6, 9, 12, 11, 14, 16, 19, 21, 24, 23, 26, 27, 25]⟩,
  ⟨28, 28, 6, 0, 2, [[1, 3, 2, 5, 4], [6, 7, 8], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26, 28, 27]], [28, 25, 23, 20, 21, 18, 16, 13, 11, 8, 9, 6, 4, 3, 5, 7, 10, 12, 15, 14, 17, 19, 22, 24, 26, 29, 27, 30], [22, 20, 17, 18, 15, 13, 10, 8, 5, 6, 3, 0, 1, 2, 4, 7, 9, 12, 11, 14, 16, 19, 21, 24, 23, 26, 27, 25]⟩,
  ⟨28, 28, 8, 1, 0, [[1, 2, 3], [4, 5, 6, 7], [8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25], [26, 27, 28]], [28, 25, 22, 23, 20, 18, 15, 13, 10, 11, 8, 6, 4, 3, 5, 7, 9, 12, 14, 17, 16, 19, 21, 24, 26, 29, 27, 30], [24, 22, 19, 20, 17, 15, 12, 10, 7, 8, 5, 2, 4, 1, 0, 3, 6, 9, 11, 14, 13, 16, 18, 21, 23, 26, 25, 27]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk4_valid : rowChunk4.all ShortRow.check = true := by rfl

def shortTable : List ShortRow := rowChunk0 ++ rowChunk1 ++ rowChunk2 ++ rowChunk3 ++ rowChunk4

theorem shortTable_valid :
    shortTable.all ShortRow.check = true := by
  simp [shortTable, List.all_append, rowChunk0_valid, rowChunk1_valid, rowChunk2_valid, rowChunk3_valid, rowChunk4_valid]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem shortTable_exact_keys :
    shortTable.map ShortRow.key = shortKeys 28 28 := by rfl

theorem short_gap_base {n k x y z : ℕ} (hlo : 28 ≤ n) (hhi : n ≤ 28)
    (hk : 6 ≤ k) (hle : k ≤ n) (hgap : n ≤ k + 5)
    (hwt : 3*x + 4*y + 5*z + k = 2*n) :
    ∃ r : ShortRow, r.key = (n,k,x,y,z) ∧ r.Valid := by
  have hm := mem_shortKeys hlo hhi hk hle hgap hwt
  rw [← shortTable_exact_keys] at hm
  rcases List.mem_map.mp hm with ⟨r, hr, hkey⟩
  exact ⟨r, hkey, ShortRow.ofCheck ((List.all_eq_true.mp shortTable_valid) r hr)⟩


end WidthThreeSplice.Base28_28

namespace WidthThreeSplice.Base29_29
def rowChunk0 : List ShortRow := [
  ⟨29, 24, 0, 1, 6, [[0, 1, 2, 3], [1, 3, 6, 5, 4], [6, 7, 10, 9, 8], [10, 11, 14, 13, 12], [15, 16, 19, 18, 17], [20, 21, 24, 23, 22], [25, 26, 27, 29, 28]], [29, 26, 24, 22, 21, 19, 17, 16, 14, 12, 11, 9, 6, 4, 3, 5, 7, 8, 10, 13, 15, 18, 20, 23, 25, 27, 30, 28, 31], [23, 21, 18, 16, 13, 11, 8, 5, 2, 4, 7, 9, 12, 15, 14, 17, 20, 19, 22, 25, 24, 27, 28, 26]⟩,
  ⟨29, 24, 0, 6, 2, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11, 12], [12, 13, 14, 15], [16, 17, 18, 19], [20, 21, 24, 23, 22], [25, 26, 27, 29, 28]], [29, 26, 24, 22, 21, 19, 17, 15, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 14, 16, 18, 20, 23, 25, 27, 30, 28, 31], [23, 21, 18, 15, 16, 13, 10, 7, 4, 1, 3, 5, 8, 11, 14, 17, 20, 19, 22, 25, 24, 27, 28, 26]⟩,
  ⟨29, 24, 1, 4, 3, [[0, 1, 3], [1, 2, 3, 4], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 19, 18, 17], [20, 21, 24, 23, 22], [25, 26, 27, 29, 28]], [29, 26, 24, 22, 21, 19, 17, 16, 14, 12, 10, 8, 6, 3, 5, 4, 7, 9, 11, 13, 15, 18, 20, 23, 25, 27, 30, 28, 31], [23, 21, 18, 16, 13, 10, 11, 8, 5, 7, 6, 9, 12, 15, 14, 17, 20, 19, 22, 25, 24, 27, 28, 26]⟩,
  ⟨29, 24, 2, 2, 4, [[0, 1, 2, 3], [1, 3, 6, 5, 4], [6, 7, 8, 9], [9, 10, 13, 12, 11], [14, 15, 18, 17, 16], [19, 20, 21], [22, 23, 24], [25, 26, 27, 29, 28]], [29, 26, 24, 21, 22, 19, 17, 14, 12, 9, 7, 5, 3, 4, 6, 8, 10, 11, 13, 15, 16, 18, 20, 23, 25, 27, 30, 28, 31], [23, 21, 18, 19, 16, 13, 14, 11, 8, 5, 2, 4, 7, 10, 12, 15, 17, 20, 22, 25, 24, 27, 28, 26]⟩,
  ⟨29, 24, 2, 7, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11, 12], [12, 13, 14, 15], [16, 17, 18, 19], [20, 21, 22], [23, 24, 25], [26, 27, 29, 28]], [29, 26, 24, 21, 19, 17, 15, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 14, 16, 18, 20, 23, 22, 25, 27, 30, 28, 31], [24, 22, 19, 20, 17, 14, 11, 8, 5, 3, 1, 4, 7, 10, 13, 16, 15, 18, 21, 23, 26, 25, 28, 27]⟩,
  ⟨29, 24, 3, 0, 5, [[0, 1, 3], [2, 3, 6, 5, 4], [6, 7, 10, 9, 8], [10, 11, 14, 13, 12], [14, 15, 18, 17, 16], [19, 20, 21], [22, 23, 24], [25, 26, 27, 29, 28]], [29, 26, 24, 21, 22, 19, 17, 14, 12, 11, 9, 6, 4, 3, 5, 7, 8, 10, 13, 15, 16, 18, 20, 23, 25, 27, 30, 28, 31], [23, 21, 18, 19, 16, 13, 11, 8, 5, 2, 1, 4, 7, 9, 12, 15, 17, 20, 22, 25, 24, 27, 28, 26]⟩,
  ⟨29, 24, 3, 5, 1, [[0, 1, 3], [1, 2, 3, 4], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27, 29, 28]], [29, 26, 24, 21, 22, 19, 17, 15, 13, 11, 9, 7, 4, 5, 3, 6, 8, 10, 12, 14, 16, 18, 20, 23, 25, 27, 30, 28, 31], [23, 21, 18, 19, 16, 13, 10, 11, 8, 5, 7, 6, 9, 12, 15, 14, 17, 20, 22, 25, 24, 27, 28, 26]⟩,
  ⟨29, 24, 4, 3, 2, [[0, 1, 2, 3], [1, 3, 6, 5, 4], [6, 7, 8, 9], [9, 10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27, 29, 28]], [29, 26, 24, 21, 22, 19, 17, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 16, 15, 18, 20, 23, 25, 27, 30, 28, 31], [23, 21, 18, 19, 16, 14, 11, 8, 5, 2, 4, 7, 10, 13, 12, 15, 17, 20, 22, 25, 24, 27, 28, 26]⟩,
  ⟨29, 24, 5, 1, 3, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 9, 8, 7], [9, 10, 13, 12, 11], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27, 29, 28]], [29, 26, 24, 21, 22, 19, 17, 14, 12, 9, 7, 6, 4, 3, 5, 8, 10, 11, 13, 16, 15, 18, 20, 23, 25, 27, 30, 28, 31], [23, 21, 18, 19, 16, 14, 11, 8, 6, 3, 1, 4, 7, 10, 12, 15, 17, 20, 22, 25, 24, 27, 28, 26]⟩,
  ⟨29, 24, 6, 4, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11], [12, 13, 14], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25], [26, 27, 29, 28]], [29, 26, 24, 21, 19, 16, 17, 14, 11, 12, 9, 7, 5, 4, 3, 6, 8, 10, 13, 15, 18, 20, 23, 22, 25, 27, 30, 28, 31], [24, 22, 19, 20, 17, 15, 12, 10, 7, 4, 1, 3, 5, 8, 11, 13, 16, 18, 21, 23, 26, 25, 28, 27]⟩,
  ⟨29, 24, 7, 2, 1, [[0, 1, 3], [1, 2, 3, 4], [2, 4, 6, 5], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27, 29, 28]], [29, 26, 24, 21, 22, 19, 17, 14, 12, 9, 10, 7, 4, 5, 3, 6, 8, 11, 13, 16, 15, 18, 20, 23, 25, 27, 30, 28, 31], [23, 21, 18, 19, 16, 14, 11, 9, 6, 7, 5, 8, 10, 13, 12, 15, 17, 20, 22, 25, 24, 27, 28, 26]⟩,
  ⟨29, 24, 8, 0, 2, [[0, 1, 3], [1, 2, 4], [2, 3, 4, 6, 5], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27, 29, 28]], [29, 26, 24, 21, 22, 19, 17, 14, 12, 9, 10, 7, 4, 5, 3, 6, 8, 11, 13, 16, 15, 18, 20, 23, 25, 27, 30, 28, 31], [23, 21, 18, 19, 16, 14, 11, 9, 6, 7, 5, 8, 10, 13, 12, 15, 17, 20, 22, 25, 24, 27, 28, 26]⟩,
  ⟨29, 24, 10, 1, 0, [[0, 1, 3], [1, 2, 4], [4, 5, 6], [7, 8, 9], [9, 10, 11], [12, 13, 14], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25], [26, 27, 29, 28]], [29, 26, 24, 21, 19, 16, 17, 14, 11, 12, 9, 6, 7, 4, 3, 5, 8, 10, 13, 15, 18, 20, 23, 22, 25, 27, 30, 28, 31], [24, 22, 19, 20, 17, 15, 12, 10, 7, 5, 2, 3, 6, 8, 11, 13, 16, 18, 21, 23, 26, 25, 28, 27]⟩,
  ⟨29, 25, 0, 2, 5, [[0, 1, 2, 3], [1, 3, 6, 5, 4], [6, 7, 8, 9], [10, 11, 14, 13, 12], [15, 16, 19, 18, 17], [20, 21, 24, 23, 22], [25, 26, 27, 29, 28]], [29, 26, 24, 22, 21, 19, 17, 16, 14, 12, 11, 9, 7, 5, 3, 4, 6, 8, 10, 13, 15, 18, 20, 23, 25, 27, 30, 28, 31], [23, 21, 18, 16, 13, 11, 8, 5, 2, 4, 7, 10, 9, 12, 15, 14, 17, 20, 19, 22, 25, 24, 27, 28, 26]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk0_valid : rowChunk0.all ShortRow.check = true := by rfl

def rowChunk1 : List ShortRow := [
  ⟨29, 25, 0, 7, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11, 12], [13, 14, 15, 16], [17, 18, 19, 20], [21, 22, 23, 24], [25, 26, 27, 29, 28]], [29, 26, 24, 22, 20, 18, 16, 14, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 30, 28, 31], [23, 20, 21, 18, 15, 12, 13, 10, 7, 4, 1, 3, 5, 8, 11, 14, 17, 16, 19, 22, 25, 24, 27, 28, 26]⟩,
  ⟨29, 25, 1, 0, 6, [[0, 1, 3], [2, 3, 6, 5, 4], [6, 7, 10, 9, 8], [10, 11, 14, 13, 12], [15, 16, 19, 18, 17], [20, 21, 24, 23, 22], [25, 26, 27, 29, 28]], [29, 26, 24, 22, 21, 19, 17, 16, 14, 12, 11, 9, 6, 4, 3, 5, 7, 8, 10, 13, 15, 18, 20, 23, 25, 27, 30, 28, 31], [23, 21, 18, 16, 13, 11, 8, 5, 2, 1, 4, 7, 9, 12, 15, 14, 17, 20, 19, 22, 25, 24, 27, 28, 26]⟩,
  ⟨29, 25, 1, 5, 2, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [8, 9, 10, 11], [12, 13, 14, 15], [16, 17, 18, 19], [20, 21, 24, 23, 22], [25, 26, 27, 29, 28]], [29, 26, 24, 22, 21, 19, 17, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 16, 18, 20, 23, 25, 27, 30, 28, 31], [23, 21, 18, 15, 16, 13, 10, 7, 4, 1, 3, 6, 9, 12, 11, 14, 17, 20, 19, 22, 25, 24, 27, 28, 26]⟩,
  ⟨29, 25, 2, 3, 3, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 13, 12, 11], [14, 15, 18, 17, 16], [19, 20, 21], [22, 23, 24], [25, 26, 27, 29, 28]], [29, 26, 24, 21, 22, 19, 17, 14, 12, 9, 7, 5, 4, 3, 6, 8, 10, 11, 13, 15, 16, 18, 20, 23, 25, 27, 30, 28, 31], [23, 21, 18, 19, 16, 13, 14, 11, 8, 5, 3, 1, 4, 7, 10, 12, 15, 17, 20, 22, 25, 24, 27, 28, 26]⟩,
  ⟨29, 25, 3, 1, 4, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 9, 8, 7], [9, 10, 13, 12, 11], [14, 15, 18, 17, 16], [19, 20, 21], [22, 23, 24], [25, 26, 27, 29, 28]], [29, 26, 24, 21, 22, 19, 17, 14, 12, 9, 7, 6, 4, 3, 5, 8, 10, 11, 13, 15, 16, 18, 20, 23, 25, 27, 30, 28, 31], [23, 21, 18, 19, 16, 13, 14, 11, 8, 6, 3, 1, 4, 7, 10, 12, 15, 17, 20, 22, 25, 24, 27, 28, 26]⟩,
  ⟨29, 25, 3, 6, 0, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [8, 9, 10, 11], [12, 13, 14, 15], [16, 17, 18, 19], [20, 21, 22], [23, 24, 25], [26, 27, 29, 28]], [29, 26, 24, 21, 19, 17, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 16, 18, 20, 23, 22, 25, 27, 30, 28, 31], [24, 22, 19, 20, 17, 14, 11, 12, 9, 6, 3, 1, 4, 7, 10, 13, 16, 15, 18, 21, 23, 26, 25, 28, 27]⟩,
  ⟨29, 25, 4, 4, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27, 29, 28]], [29, 26, 24, 21, 22, 19, 17, 14, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 16, 15, 18, 20, 23, 25, 27, 30, 28, 31], [23, 21, 18, 19, 16, 14, 11, 8, 5, 3, 1, 4, 7, 10, 13, 12, 15, 17, 20, 22, 25, 24, 27, 28, 26]⟩,
  ⟨29, 25, 5, 2, 2, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [8, 9, 12, 11, 10], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27, 29, 28]], [29, 26, 24, 21, 22, 19, 17, 14, 12, 10, 9, 7, 5, 3, 4, 6, 8, 11, 13, 16, 15, 18, 20, 23, 25, 27, 30, 28, 31], [23, 21, 18, 19, 16, 14, 11, 9, 6, 3, 1, 4, 7, 10, 13, 12, 15, 17, 20, 22, 25, 24, 27, 28, 26]⟩,
  ⟨29, 25, 6, 0, 3, [[0, 1, 4, 2, 3], [1, 2, 5, 6, 3], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27, 29, 28]], [29, 26, 24, 21, 22, 19, 17, 14, 12, 9, 10, 7, 5, 3, 4, 6, 8, 11, 13, 16, 15, 18, 20, 23, 25, 27, 30, 28, 31], [23, 21, 18, 19, 16, 14, 11, 9, 6, 7, 4, 5, 8, 10, 13, 12, 15, 17, 20, 22, 25, 24, 27, 28, 26]⟩,
  ⟨29, 25, 7, 3, 0, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25], [26, 27, 29, 28]], [29, 26, 24, 21, 19, 16, 17, 14, 12, 9, 7, 5, 3, 4, 6, 8, 11, 10, 13, 15, 18, 20, 23, 22, 25, 27, 30, 28, 31], [24, 22, 19, 20, 17, 15, 12, 10, 7, 4, 1, 3, 6, 9, 11, 14, 13, 16, 18, 21, 23, 26, 25, 28, 27]⟩,
  ⟨29, 25, 8, 1, 1, [[0, 1, 3], [1, 2, 3, 4], [5, 6, 7], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27, 29, 28]], [29, 26, 24, 21, 22, 19, 17, 14, 12, 9, 10, 7, 4, 5, 3, 6, 8, 11, 13, 16, 15, 18, 20, 23, 25, 27, 30, 28, 31], [23, 21, 18, 19, 16, 14, 11, 9, 6, 4, 2, 5, 8, 10, 13, 12, 15, 17, 20, 22, 25, 24, 27, 28, 26]⟩,
  ⟨29, 25, 11, 0, 0, [[0, 1, 3], [1, 2, 4], [4, 5, 6], [7, 8, 9], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26], [27, 28, 29]], [29, 26, 23, 24, 21, 19, 16, 14, 11, 12, 9, 6, 7, 4, 3, 5, 8, 10, 13, 15, 18, 17, 20, 22, 25, 27, 30, 28, 31], [25, 23, 20, 21, 18, 16, 13, 11, 8, 6, 3, 2, 5, 7, 10, 12, 15, 14, 17, 19, 22, 24, 27, 26, 28]⟩,
  ⟨29, 26, 0, 3, 4, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [10, 11, 14, 13, 12], [15, 16, 19, 18, 17], [20, 21, 24, 23, 22], [25, 26, 27, 29, 28]], [29, 26, 24, 22, 21, 19, 17, 16, 14, 12, 11, 9, 7, 5, 4, 3, 6, 8, 10, 13, 15, 18, 20, 23, 25, 27, 30, 28, 31], [23, 21, 18, 16, 13, 11, 8, 5, 3, 1, 4, 7, 10, 9, 12, 15, 14, 17, 20, 19, 22, 25, 24, 27, 28, 26]⟩,
  ⟨29, 26, 0, 8, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [10, 11, 12, 13], [14, 15, 16, 17], [18, 19, 20, 21], [22, 23, 24, 25], [26, 27, 29, 28]], [29, 26, 24, 22, 20, 18, 16, 14, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 30, 28, 31], [24, 21, 22, 19, 16, 13, 14, 11, 8, 5, 3, 1, 4, 7, 10, 9, 12, 15, 18, 17, 20, 23, 26, 25, 28, 27]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk1_valid : rowChunk1.all ShortRow.check = true := by rfl

def rowChunk2 : List ShortRow := [
  ⟨29, 26, 1, 1, 5, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 9, 8, 7], [10, 11, 14, 13, 12], [15, 16, 19, 18, 17], [20, 21, 24, 23, 22], [25, 26, 27, 29, 28]], [29, 26, 24, 22, 21, 19, 17, 16, 14, 12, 11, 9, 7, 6, 4, 3, 5, 8, 10, 13, 15, 18, 20, 23, 25, 27, 30, 28, 31], [23, 21, 18, 16, 13, 11, 8, 6, 3, 1, 4, 7, 10, 9, 12, 15, 14, 17, 20, 19, 22, 25, 24, 27, 28, 26]⟩,
  ⟨29, 26, 1, 6, 1, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 15, 16], [17, 18, 19, 20], [21, 22, 23, 24], [25, 26, 27, 29, 28]], [29, 26, 24, 22, 20, 18, 16, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 30, 28, 31], [23, 20, 21, 18, 15, 12, 13, 10, 7, 4, 1, 3, 6, 9, 8, 11, 14, 17, 16, 19, 22, 25, 24, 27, 28, 26]⟩,
  ⟨29, 26, 2, 4, 2, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [10, 11, 12, 13], [14, 15, 18, 17, 16], [19, 20, 21], [22, 23, 24], [25, 26, 27, 29, 28]], [29, 26, 24, 21, 22, 19, 17, 14, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 15, 16, 18, 20, 23, 25, 27, 30, 28, 31], [23, 21, 18, 19, 16, 13, 14, 11, 8, 5, 3, 1, 4, 7, 10, 9, 12, 15, 17, 20, 22, 25, 24, 27, 28, 26]⟩,
  ⟨29, 26, 3, 2, 3, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [9, 10, 13, 12, 11], [14, 15, 18, 17, 16], [19, 20, 21], [22, 23, 24], [25, 26, 27, 29, 28]], [29, 26, 24, 21, 22, 19, 17, 14, 12, 9, 7, 5, 3, 4, 6, 8, 10, 11, 13, 15, 16, 18, 20, 23, 25, 27, 30, 28, 31], [23, 21, 18, 19, 16, 13, 14, 11, 8, 9, 6, 3, 1, 4, 7, 10, 12, 15, 17, 20, 22, 25, 24, 27, 28, 26]⟩,
  ⟨29, 26, 4, 0, 4, [[0, 1, 4, 2, 3], [4, 5, 8, 7, 6], [8, 9, 12, 11, 10], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27, 29, 28]], [29, 26, 24, 21, 22, 19, 17, 14, 12, 10, 9, 7, 4, 3, 5, 6, 8, 11, 13, 16, 15, 18, 20, 23, 25, 27, 30, 28, 31], [23, 21, 18, 19, 16, 14, 11, 9, 6, 3, 1, 2, 5, 7, 10, 13, 12, 15, 17, 20, 22, 25, 24, 27, 28, 26]⟩,
  ⟨29, 26, 4, 5, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [10, 11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25], [26, 27, 29, 28]], [29, 26, 24, 21, 19, 16, 17, 14, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 15, 18, 20, 23, 22, 25, 27, 30, 28, 31], [24, 22, 19, 20, 17, 15, 12, 9, 10, 7, 4, 1, 3, 5, 8, 11, 14, 13, 16, 18, 21, 23, 26, 25, 28, 27]⟩,
  ⟨29, 26, 5, 3, 1, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27, 29, 28]], [29, 26, 24, 21, 22, 19, 17, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 16, 15, 18, 20, 23, 25, 27, 30, 28, 31], [23, 21, 18, 19, 16, 14, 11, 8, 9, 6, 3, 1, 4, 7, 10, 13, 12, 15, 17, 20, 22, 25, 24, 27, 28, 26]⟩,
  ⟨29, 26, 6, 1, 2, [[0, 1, 2, 3], [1, 3, 5, 6, 4], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27, 29, 28]], [29, 26, 24, 21, 22, 19, 17, 14, 12, 9, 10, 7, 5, 4, 3, 6, 8, 11, 13, 16, 15, 18, 20, 23, 25, 27, 30, 28, 31], [23, 21, 18, 19, 16, 14, 11, 9, 6, 7, 4, 2, 5, 8, 10, 13, 12, 15, 17, 20, 22, 25, 24, 27, 28, 26]⟩,
  ⟨29, 26, 8, 2, 0, [[0, 1, 3], [1, 2, 4], [4, 5, 6, 7], [8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25], [26, 27, 29, 28]], [29, 26, 24, 21, 19, 16, 17, 14, 12, 9, 7, 5, 3, 4, 6, 8, 11, 10, 13, 15, 18, 20, 23, 22, 25, 27, 30, 28, 31], [24, 22, 19, 20, 17, 15, 12, 10, 7, 8, 5, 2, 3, 6, 9, 11, 14, 13, 16, 18, 21, 23, 26, 25, 28, 27]⟩,
  ⟨29, 26, 9, 0, 1, [[0, 1, 3], [2, 3, 4], [5, 6, 7], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27, 29, 28]], [29, 26, 24, 21, 22, 19, 17, 14, 12, 9, 10, 7, 4, 5, 3, 6, 8, 11, 13, 16, 15, 18, 20, 23, 25, 27, 30, 28, 31], [23, 21, 18, 19, 16, 14, 11, 9, 6, 4, 1, 2, 5, 8, 10, 13, 12, 15, 17, 20, 22, 25, 24, 27, 28, 26]⟩,
  ⟨29, 27, 0, 4, 3, [[0, 1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 19, 18, 17], [20, 21, 24, 23, 22], [25, 26, 27, 29, 28]], [29, 26, 24, 22, 21, 19, 17, 16, 14, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 15, 18, 20, 23, 25, 27, 30, 28, 31], [23, 21, 18, 16, 13, 10, 11, 8, 5, 3, 1, 4, 7, 6, 9, 12, 15, 14, 17, 20, 19, 22, 25, 24, 27, 28, 26]⟩,
  ⟨29, 27, 1, 2, 4, [[0, 1, 2, 3], [2, 4, 5], [6, 7, 8, 9], [10, 11, 14, 13, 12], [15, 16, 19, 18, 17], [20, 21, 24, 23, 22], [25, 26, 27, 29, 28]], [29, 26, 24, 22, 21, 19, 17, 16, 14, 12, 11, 9, 7, 5, 3, 4, 6, 8, 10, 13, 15, 18, 20, 23, 25, 27, 30, 28, 31], [23, 21, 18, 16, 13, 11, 8, 5, 6, 3, 1, 4, 7, 10, 9, 12, 15, 14, 17, 20, 19, 22, 25, 24, 27, 28, 26]⟩,
  ⟨29, 27, 1, 7, 0, [[0, 1, 2, 3], [2, 4, 5], [6, 7, 8, 9], [10, 11, 12, 13], [14, 15, 16, 17], [18, 19, 20, 21], [22, 23, 24, 25], [26, 27, 29, 28]], [29, 26, 24, 22, 20, 18, 16, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 30, 28, 31], [24, 21, 22, 19, 16, 13, 14, 11, 8, 5, 6, 3, 1, 4, 7, 10, 9, 12, 15, 18, 17, 20, 23, 26, 25, 28, 27]⟩,
  ⟨29, 27, 2, 0, 5, [[0, 1, 4, 2, 3], [4, 5, 8, 7, 6], [9, 10, 13, 12, 11], [14, 15, 18, 17, 16], [19, 20, 21], [22, 23, 24], [25, 26, 27, 29, 28]], [29, 26, 24, 21, 22, 19, 17, 14, 12, 9, 7, 4, 3, 5, 6, 8, 10, 11, 13, 15, 16, 18, 20, 23, 25, 27, 30, 28, 31], [23, 21, 18, 19, 16, 13, 14, 11, 8, 9, 6, 3, 1, 2, 5, 7, 10, 12, 15, 17, 20, 22, 25, 24, 27, 28, 26]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk2_valid : rowChunk2.all ShortRow.check = true := by rfl

def rowChunk3 : List ShortRow := [
  ⟨29, 27, 2, 5, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27, 29, 28]], [29, 26, 24, 21, 22, 19, 17, 15, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 14, 16, 18, 20, 23, 25, 27, 30, 28, 31], [23, 21, 18, 19, 16, 13, 10, 11, 8, 5, 3, 1, 4, 7, 6, 9, 12, 15, 14, 17, 20, 22, 25, 24, 27, 28, 26]⟩,
  ⟨29, 27, 3, 3, 2, [[0, 1, 2, 3], [2, 4, 5], [6, 7, 8, 9], [10, 11, 12, 13], [14, 15, 18, 17, 16], [19, 20, 21], [22, 23, 24], [25, 26, 27, 29, 28]], [29, 26, 24, 21, 22, 19, 17, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 15, 16, 18, 20, 23, 25, 27, 30, 28, 31], [23, 21, 18, 19, 16, 13, 14, 11, 8, 5, 6, 3, 1, 4, 7, 10, 9, 12, 15, 17, 20, 22, 25, 24, 27, 28, 26]⟩,
  ⟨29, 27, 4, 1, 3, [[1, 3, 2, 4], [4, 5, 8, 7, 6], [8, 9, 12, 11, 10], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27, 29, 28]], [29, 26, 24, 21, 22, 19, 17, 14, 12, 10, 9, 7, 4, 3, 5, 6, 8, 11, 13, 16, 15, 18, 20, 23, 25, 27, 30, 28, 31], [23, 21, 18, 19, 16, 14, 11, 9, 6, 3, 0, 1, 2, 5, 7, 10, 13, 12, 15, 17, 20, 22, 25, 24, 27, 28, 26]⟩,
  ⟨29, 27, 5, 4, 0, [[0, 1, 2, 3], [2, 4, 5], [6, 7, 8, 9], [10, 11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25], [26, 27, 29, 28]], [29, 26, 24, 21, 19, 16, 17, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 15, 18, 20, 23, 22, 25, 27, 30, 28, 31], [24, 22, 19, 20, 17, 15, 12, 9, 10, 7, 4, 1, 3, 6, 5, 8, 11, 14, 13, 16, 18, 21, 23, 26, 25, 28, 27]⟩,
  ⟨29, 27, 6, 2, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27, 29, 28]], [29, 26, 24, 21, 22, 19, 17, 14, 12, 9, 10, 7, 5, 4, 3, 6, 8, 11, 13, 16, 15, 18, 20, 23, 25, 27, 30, 28, 31], [23, 21, 18, 19, 16, 14, 11, 9, 6, 7, 4, 1, 3, 5, 8, 10, 13, 12, 15, 17, 20, 22, 25, 24, 27, 28, 26]⟩,
  ⟨29, 27, 7, 0, 2, [[0, 1, 3], [2, 3, 5, 6, 4], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27, 29, 28]], [29, 26, 24, 21, 22, 19, 17, 14, 12, 9, 10, 7, 5, 4, 3, 6, 8, 11, 13, 16, 15, 18, 20, 23, 25, 27, 30, 28, 31], [23, 21, 18, 19, 16, 14, 11, 9, 6, 7, 4, 1, 2, 5, 8, 10, 13, 12, 15, 17, 20, 22, 25, 24, 27, 28, 26]⟩,
  ⟨29, 27, 9, 1, 0, [[1, 2, 3], [4, 5, 6], [7, 8, 9], [9, 10, 11], [12, 13, 14], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25], [26, 27, 29, 28]], [29, 26, 24, 21, 19, 16, 17, 14, 11, 12, 9, 6, 7, 4, 3, 5, 8, 10, 13, 15, 18, 20, 23, 22, 25, 27, 30, 28, 31], [24, 22, 19, 20, 17, 15, 12, 10, 7, 5, 2, 4, 1, 0, 3, 6, 8, 11, 13, 16, 18, 21, 23, 26, 25, 28, 27]⟩,
  ⟨29, 28, 0, 0, 6, [[1, 3, 2, 5, 4], [5, 6, 9, 8, 7], [10, 11, 14, 13, 12], [15, 16, 19, 18, 17], [20, 21, 24, 23, 22], [25, 26, 27, 29, 28]], [29, 26, 24, 22, 21, 19, 17, 16, 14, 12, 11, 9, 7, 6, 4, 3, 5, 8, 10, 13, 15, 18, 20, 23, 25, 27, 30, 28, 31], [23, 21, 18, 16, 13, 11, 8, 6, 3, 0, 1, 2, 4, 7, 10, 9, 12, 15, 14, 17, 20, 19, 22, 25, 24, 27, 28, 26]⟩,
  ⟨29, 28, 0, 5, 2, [[1, 3, 2, 4], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14, 15], [16, 17, 18, 19], [20, 21, 24, 23, 22], [25, 26, 27, 29, 28]], [29, 26, 24, 22, 21, 19, 17, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 16, 18, 20, 23, 25, 27, 30, 28, 31], [23, 21, 18, 15, 16, 13, 10, 7, 8, 5, 2, 1, 0, 3, 6, 9, 12, 11, 14, 17, 20, 19, 22, 25, 24, 27, 28, 26]⟩,
  ⟨29, 28, 1, 3, 3, [[1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 19, 18, 17], [20, 21, 24, 23, 22], [25, 26, 27, 29, 28]], [29, 26, 24, 22, 21, 19, 17, 16, 14, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 15, 18, 20, 23, 25, 27, 30, 28, 31], [23, 21, 18, 16, 13, 10, 11, 8, 5, 3, 0, 1, 4, 7, 6, 9, 12, 15, 14, 17, 20, 19, 22, 25, 24, 27, 28, 26]⟩,
  ⟨29, 28, 2, 1, 4, [[1, 3, 2, 4], [4, 5, 8, 7, 6], [9, 10, 13, 12, 11], [14, 15, 18, 17, 16], [19, 20, 21], [22, 23, 24], [25, 26, 27, 29, 28]], [29, 26, 24, 21, 22, 19, 17, 14, 12, 9, 7, 4, 3, 5, 6, 8, 10, 11, 13, 15, 16, 18, 20, 23, 25, 27, 30, 28, 31], [23, 21, 18, 19, 16, 13, 14, 11, 8, 9, 6, 3, 0, 1, 2, 5, 7, 10, 12, 15, 17, 20, 22, 25, 24, 27, 28, 26]⟩,
  ⟨29, 28, 2, 6, 0, [[1, 3, 2, 4], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14, 15], [16, 17, 18, 19], [20, 21, 22], [23, 24, 25], [26, 27, 29, 28]], [29, 26, 24, 21, 19, 17, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 16, 18, 20, 23, 22, 25, 27, 30, 28, 31], [24, 22, 19, 20, 17, 14, 11, 12, 9, 6, 3, 0, 1, 2, 5, 8, 7, 10, 13, 16, 15, 18, 21, 23, 26, 25, 28, 27]⟩,
  ⟨29, 28, 3, 4, 1, [[1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27, 29, 28]], [29, 26, 24, 21, 22, 19, 17, 15, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 14, 16, 18, 20, 23, 25, 27, 30, 28, 31], [23, 21, 18, 19, 16, 13, 10, 11, 8, 5, 3, 0, 1, 4, 7, 6, 9, 12, 15, 14, 17, 20, 22, 25, 24, 27, 28, 26]⟩,
  ⟨29, 28, 4, 2, 2, [[1, 3, 2, 4], [4, 5, 6, 7], [8, 9, 12, 11, 10], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27, 29, 28]], [29, 26, 24, 21, 22, 19, 17, 14, 12, 10, 9, 7, 5, 3, 4, 6, 8, 11, 13, 16, 15, 18, 20, 23, 25, 27, 30, 28, 31], [23, 21, 18, 19, 16, 14, 11, 9, 6, 3, 0, 1, 2, 5, 8, 7, 10, 13, 12, 15, 17, 20, 22, 25, 24, 27, 28, 26]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk3_valid : rowChunk3.all ShortRow.check = true := by rfl

def rowChunk4 : List ShortRow := [
  ⟨29, 28, 5, 0, 3, [[1, 2, 3], [4, 5, 8, 7, 6], [8, 9, 12, 11, 10], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27, 29, 28]], [29, 26, 24, 21, 22, 19, 17, 14, 12, 10, 9, 7, 4, 3, 5, 6, 8, 11, 13, 16, 15, 18, 20, 23, 25, 27, 30, 28, 31], [23, 21, 18, 19, 16, 14, 11, 9, 6, 3, 0, 1, 4, 2, 5, 7, 10, 13, 12, 15, 17, 20, 22, 25, 24, 27, 28, 26]⟩,
  ⟨29, 28, 6, 3, 0, [[1, 3, 2, 4], [4, 5, 6, 7], [8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25], [26, 27, 29, 28]], [29, 26, 24, 21, 19, 16, 17, 14, 12, 9, 7, 5, 3, 4, 6, 8, 11, 10, 13, 15, 18, 20, 23, 22, 25, 27, 30, 28, 31], [24, 22, 19, 20, 17, 15, 12, 10, 7, 8, 5, 2, 1, 0, 3, 6, 9, 11, 14, 13, 16, 18, 21, 23, 26, 25, 28, 27]⟩,
  ⟨29, 28, 7, 1, 1, [[1, 2, 3], [2, 4, 6, 5], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27, 29, 28]], [29, 26, 24, 21, 22, 19, 17, 14, 12, 9, 10, 7, 5, 4, 3, 6, 8, 11, 13, 16, 15, 18, 20, 23, 25, 27, 30, 28, 31], [23, 21, 18, 19, 16, 14, 11, 9, 6, 7, 4, 1, 0, 3, 5, 8, 10, 13, 12, 15, 17, 20, 22, 25, 24, 27, 28, 26]⟩,
  ⟨29, 28, 10, 0, 0, [[1, 2, 3], [4, 5, 6], [7, 8, 9], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26], [27, 28, 29]], [29, 26, 23, 24, 21, 19, 16, 14, 11, 12, 9, 6, 7, 4, 3, 5, 8, 10, 13, 15, 18, 17, 20, 22, 25, 27, 30, 28, 31], [25, 23, 20, 21, 18, 16, 13, 11, 8, 6, 3, 0, 1, 4, 2, 5, 7, 10, 12, 15, 14, 17, 19, 22, 24, 27, 26, 28]⟩,
  ⟨29, 29, 0, 1, 5, [[1, 3, 2, 4], [5, 6, 9, 8, 7], [10, 11, 14, 13, 12], [15, 16, 19, 18, 17], [20, 21, 24, 23, 22], [25, 26, 27, 29, 28]], [29, 26, 24, 22, 21, 19, 17, 16, 14, 12, 11, 9, 7, 6, 4, 3, 5, 8, 10, 13, 15, 18, 20, 23, 25, 27, 30, 28, 31], [23, 21, 18, 16, 13, 11, 8, 6, 3, 0, 1, 2, 5, 4, 7, 10, 9, 12, 15, 14, 17, 20, 19, 22, 25, 24, 27, 28, 26]⟩,
  ⟨29, 29, 0, 6, 1, [[1, 3, 2, 4], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 15, 16], [17, 18, 19, 20], [21, 22, 23, 24], [25, 26, 27, 29, 28]], [29, 26, 24, 22, 20, 18, 16, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 30, 28, 31], [23, 20, 21, 18, 15, 12, 13, 10, 7, 4, 5, 2, 1, 0, 3, 6, 9, 8, 11, 14, 17, 16, 19, 22, 25, 24, 27, 28, 26]⟩,
  ⟨29, 29, 1, 4, 2, [[1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14, 15], [16, 17, 18, 19], [20, 21, 24, 23, 22], [25, 26, 27, 29, 28]], [29, 26, 24, 22, 21, 19, 17, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 16, 18, 20, 23, 25, 27, 30, 28, 31], [23, 21, 18, 15, 16, 13, 10, 7, 8, 5, 2, 4, 1, 0, 3, 6, 9, 12, 11, 14, 17, 20, 19, 22, 25, 24, 27, 28, 26]⟩,
  ⟨29, 29, 2, 2, 3, [[1, 3, 2, 4], [5, 6, 7, 8], [9, 10, 13, 12, 11], [14, 15, 18, 17, 16], [19, 20, 21], [22, 23, 24], [25, 26, 27, 29, 28]], [29, 26, 24, 21, 22, 19, 17, 14, 12, 9, 7, 5, 3, 4, 6, 8, 10, 11, 13, 15, 16, 18, 20, 23, 25, 27, 30, 28, 31], [23, 21, 18, 19, 16, 13, 14, 11, 8, 9, 6, 3, 0, 1, 2, 5, 4, 7, 10, 12, 15, 17, 20, 22, 25, 24, 27, 28, 26]⟩,
  ⟨29, 29, 3, 0, 4, [[1, 2, 3], [4, 5, 8, 7, 6], [9, 10, 13, 12, 11], [14, 15, 18, 17, 16], [19, 20, 21], [22, 23, 24], [25, 26, 27, 29, 28]], [29, 26, 24, 21, 22, 19, 17, 14, 12, 9, 7, 4, 3, 5, 6, 8, 10, 11, 13, 15, 16, 18, 20, 23, 25, 27, 30, 28, 31], [23, 21, 18, 19, 16, 13, 14, 11, 8, 9, 6, 3, 0, 1, 4, 2, 5, 7, 10, 12, 15, 17, 20, 22, 25, 24, 27, 28, 26]⟩,
  ⟨29, 29, 3, 5, 0, [[1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14, 15], [16, 17, 18, 19], [20, 21, 22], [23, 24, 25], [26, 27, 29, 28]], [29, 26, 24, 21, 19, 17, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 16, 18, 20, 23, 22, 25, 27, 30, 28, 31], [24, 22, 19, 20, 17, 14, 11, 12, 9, 6, 3, 0, 1, 4, 2, 5, 8, 7, 10, 13, 16, 15, 18, 21, 23, 26, 25, 28, 27]⟩,
  ⟨29, 29, 4, 3, 1, [[1, 3, 2, 4], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27, 29, 28]], [29, 26, 24, 21, 22, 19, 17, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 16, 15, 18, 20, 23, 25, 27, 30, 28, 31], [23, 21, 18, 19, 16, 14, 11, 8, 9, 6, 3, 0, 1, 2, 5, 4, 7, 10, 13, 12, 15, 17, 20, 22, 25, 24, 27, 28, 26]⟩,
  ⟨29, 29, 5, 1, 2, [[1, 2, 3], [4, 5, 6, 7], [8, 9, 12, 11, 10], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27, 29, 28]], [29, 26, 24, 21, 22, 19, 17, 14, 12, 10, 9, 7, 5, 3, 4, 6, 8, 11, 13, 16, 15, 18, 20, 23, 25, 27, 30, 28, 31], [23, 21, 18, 19, 16, 14, 11, 9, 6, 3, 0, 1, 4, 2, 5, 8, 7, 10, 13, 12, 15, 17, 20, 22, 25, 24, 27, 28, 26]⟩,
  ⟨29, 29, 7, 2, 0, [[1, 2, 3], [4, 5, 6, 7], [8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25], [26, 27, 29, 28]], [29, 26, 24, 21, 19, 16, 17, 14, 12, 9, 7, 5, 3, 4, 6, 8, 11, 10, 13, 15, 18, 20, 23, 22, 25, 27, 30, 28, 31], [24, 22, 19, 20, 17, 15, 12, 10, 7, 8, 5, 2, 4, 1, 0, 3, 6, 9, 11, 14, 13, 16, 18, 21, 23, 26, 25, 28, 27]⟩,
  ⟨29, 29, 8, 0, 1, [[1, 2, 3], [4, 5, 8, 7, 6], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26], [27, 28, 29]], [29, 26, 23, 24, 21, 19, 16, 14, 11, 12, 9, 7, 4, 3, 5, 6, 8, 10, 13, 15, 18, 17, 20, 22, 25, 27, 30, 28, 31], [25, 23, 20, 21, 18, 16, 13, 11, 8, 9, 6, 3, 0, 1, 4, 2, 5, 7, 10, 12, 15, 14, 17, 19, 22, 24, 27, 26, 28]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk4_valid : rowChunk4.all ShortRow.check = true := by rfl

def shortTable : List ShortRow := rowChunk0 ++ rowChunk1 ++ rowChunk2 ++ rowChunk3 ++ rowChunk4

theorem shortTable_valid :
    shortTable.all ShortRow.check = true := by
  simp [shortTable, List.all_append, rowChunk0_valid, rowChunk1_valid, rowChunk2_valid, rowChunk3_valid, rowChunk4_valid]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem shortTable_exact_keys :
    shortTable.map ShortRow.key = shortKeys 29 29 := by rfl

theorem short_gap_base {n k x y z : ℕ} (hlo : 29 ≤ n) (hhi : n ≤ 29)
    (hk : 6 ≤ k) (hle : k ≤ n) (hgap : n ≤ k + 5)
    (hwt : 3*x + 4*y + 5*z + k = 2*n) :
    ∃ r : ShortRow, r.key = (n,k,x,y,z) ∧ r.Valid := by
  have hm := mem_shortKeys hlo hhi hk hle hgap hwt
  rw [← shortTable_exact_keys] at hm
  rcases List.mem_map.mp hm with ⟨r, hr, hkey⟩
  exact ⟨r, hkey, ShortRow.ofCheck ((List.all_eq_true.mp shortTable_valid) r hr)⟩


end WidthThreeSplice.Base29_29

namespace WidthThreeSplice.Base30_30
def rowChunk0 : List ShortRow := [
  ⟨30, 25, 0, 0, 7, [[0, 1, 4, 2, 3], [1, 2, 5, 6, 3], [6, 7, 10, 9, 8], [11, 12, 15, 14, 13], [16, 17, 20, 19, 18], [21, 22, 25, 24, 23], [26, 27, 28, 30, 29]], [30, 27, 25, 23, 22, 20, 18, 17, 15, 13, 12, 10, 8, 7, 5, 3, 4, 6, 9, 11, 14, 16, 19, 21, 24, 26, 28, 31, 29, 32], [24, 22, 19, 17, 14, 12, 9, 7, 4, 5, 8, 11, 10, 13, 16, 15, 18, 21, 20, 23, 26, 25, 28, 29, 27]⟩,
  ⟨30, 25, 0, 5, 3, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11, 12], [12, 13, 14, 15], [16, 17, 20, 19, 18], [21, 22, 25, 24, 23], [26, 27, 28, 30, 29]], [30, 27, 25, 23, 22, 20, 18, 17, 15, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 14, 16, 19, 21, 24, 26, 28, 31, 29, 32], [24, 22, 19, 17, 14, 11, 8, 5, 3, 1, 4, 7, 10, 13, 16, 15, 18, 21, 20, 23, 26, 25, 28, 29, 27]⟩,
  ⟨30, 25, 1, 3, 4, [[0, 1, 3], [1, 2, 3, 4], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 15, 14, 13], [16, 17, 20, 19, 18], [21, 22, 25, 24, 23], [26, 27, 28, 30, 29]], [30, 27, 25, 23, 22, 20, 18, 17, 15, 13, 12, 10, 8, 6, 3, 5, 4, 7, 9, 11, 14, 16, 19, 21, 24, 26, 28, 31, 29, 32], [24, 22, 19, 17, 14, 12, 9, 6, 7, 5, 8, 11, 10, 13, 16, 15, 18, 21, 20, 23, 26, 25, 28, 29, 27]⟩,
  ⟨30, 25, 1, 8, 0, [[0, 1, 3], [1, 2, 3, 4], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 17, 18], [19, 20, 21, 22], [23, 24, 25, 26], [27, 28, 30, 29]], [30, 27, 25, 23, 21, 19, 17, 15, 13, 11, 9, 7, 4, 5, 3, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 31, 29, 32], [25, 22, 23, 20, 17, 14, 15, 12, 9, 6, 7, 5, 8, 11, 10, 13, 16, 19, 18, 21, 24, 27, 26, 29, 28]⟩,
  ⟨30, 25, 2, 1, 5, [[0, 1, 2, 3], [1, 3, 6, 5, 4], [6, 7, 10, 9, 8], [10, 11, 14, 13, 12], [15, 16, 19, 18, 17], [20, 21, 22], [23, 24, 25], [26, 27, 28, 30, 29]], [30, 27, 25, 22, 23, 20, 18, 15, 13, 10, 8, 7, 5, 3, 4, 6, 9, 11, 12, 14, 16, 17, 19, 21, 24, 26, 28, 31, 29, 32], [24, 22, 19, 20, 17, 14, 15, 12, 9, 7, 4, 2, 5, 8, 11, 13, 16, 18, 21, 23, 26, 25, 28, 29, 27]⟩,
  ⟨30, 25, 2, 6, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11, 12], [12, 13, 14, 15], [16, 17, 18, 19], [20, 21, 22], [23, 24, 25], [26, 27, 28, 30, 29]], [30, 27, 25, 22, 23, 20, 18, 16, 14, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 15, 17, 19, 21, 24, 26, 28, 31, 29, 32], [24, 22, 19, 20, 17, 14, 11, 8, 5, 3, 1, 4, 7, 10, 13, 16, 15, 18, 21, 23, 26, 25, 28, 29, 27]⟩,
  ⟨30, 25, 3, 4, 2, [[0, 1, 3], [1, 2, 3, 4], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 19, 18, 17], [20, 21, 22], [23, 24, 25], [26, 27, 28, 30, 29]], [30, 27, 25, 22, 23, 20, 18, 15, 13, 11, 9, 7, 4, 5, 3, 6, 8, 10, 12, 14, 16, 17, 19, 21, 24, 26, 28, 31, 29, 32], [24, 22, 19, 20, 17, 14, 15, 12, 9, 6, 7, 5, 8, 11, 10, 13, 16, 18, 21, 23, 26, 25, 28, 29, 27]⟩,
  ⟨30, 25, 4, 2, 3, [[0, 1, 2, 3], [1, 3, 6, 5, 4], [6, 7, 8, 9], [9, 10, 13, 12, 11], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25], [26, 27, 28, 30, 29]], [30, 27, 25, 22, 23, 20, 18, 15, 13, 11, 10, 8, 6, 4, 3, 5, 7, 9, 12, 14, 17, 16, 19, 21, 24, 26, 28, 31, 29, 32], [24, 22, 19, 20, 17, 15, 12, 10, 7, 4, 2, 5, 8, 11, 14, 13, 16, 18, 21, 23, 26, 25, 28, 29, 27]⟩,
  ⟨30, 25, 5, 0, 4, [[0, 1, 3], [2, 3, 6, 5, 4], [6, 7, 10, 9, 8], [10, 11, 14, 13, 12], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25], [26, 27, 28, 30, 29]], [30, 27, 25, 22, 23, 20, 18, 15, 13, 10, 8, 7, 5, 3, 4, 6, 9, 11, 12, 14, 17, 16, 19, 21, 24, 26, 28, 31, 29, 32], [24, 22, 19, 20, 17, 15, 12, 9, 7, 4, 1, 2, 5, 8, 11, 13, 16, 18, 21, 23, 26, 25, 28, 29, 27]⟩,
  ⟨30, 25, 5, 5, 0, [[0, 1, 3], [1, 2, 3, 4], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26], [27, 28, 30, 29]], [30, 27, 25, 22, 20, 17, 18, 15, 13, 11, 9, 7, 4, 5, 3, 6, 8, 10, 12, 14, 16, 19, 21, 24, 23, 26, 28, 31, 29, 32], [25, 23, 20, 21, 18, 16, 13, 10, 11, 8, 5, 7, 6, 9, 12, 15, 14, 17, 19, 22, 24, 27, 26, 29, 28]⟩,
  ⟨30, 25, 6, 3, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11], [12, 13, 14], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25], [26, 27, 28, 30, 29]], [30, 27, 25, 22, 23, 20, 18, 15, 13, 10, 8, 6, 3, 4, 5, 7, 9, 12, 11, 14, 17, 16, 19, 21, 24, 26, 28, 31, 29, 32], [24, 22, 19, 20, 17, 15, 12, 10, 7, 4, 1, 3, 5, 8, 11, 13, 16, 18, 21, 23, 26, 25, 28, 29, 27]⟩,
  ⟨30, 25, 7, 1, 2, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 9, 8, 7], [9, 10, 11], [12, 13, 14], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25], [26, 27, 28, 30, 29]], [30, 27, 25, 22, 23, 20, 18, 15, 13, 10, 8, 5, 3, 4, 6, 7, 9, 12, 11, 14, 17, 16, 19, 21, 24, 26, 28, 31, 29, 32], [24, 22, 19, 20, 17, 15, 12, 10, 7, 4, 1, 3, 6, 8, 11, 13, 16, 18, 21, 23, 26, 25, 28, 29, 27]⟩,
  ⟨30, 25, 9, 2, 0, [[0, 1, 3], [1, 2, 4], [2, 3, 5], [6, 7, 8, 9], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26], [27, 28, 30, 29]], [30, 27, 25, 22, 20, 17, 18, 15, 13, 10, 8, 6, 3, 4, 5, 7, 9, 12, 11, 14, 16, 19, 21, 24, 23, 26, 28, 31, 29, 32], [25, 23, 20, 21, 18, 16, 13, 11, 8, 5, 6, 4, 7, 10, 12, 15, 14, 17, 19, 22, 24, 27, 26, 29, 28]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk0_valid : rowChunk0.all ShortRow.check = true := by rfl

def rowChunk1 : List ShortRow := [
  ⟨30, 25, 10, 0, 1, [[0, 1, 3], [1, 2, 4], [4, 5, 6], [7, 8, 9], [9, 10, 11], [12, 13, 14], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25], [26, 27, 28, 30, 29]], [30, 27, 25, 22, 23, 20, 18, 15, 13, 10, 8, 5, 3, 4, 7, 6, 9, 12, 11, 14, 17, 16, 19, 21, 24, 26, 28, 31, 29, 32], [24, 22, 19, 20, 17, 15, 12, 10, 7, 5, 2, 3, 6, 8, 11, 13, 16, 18, 21, 23, 26, 25, 28, 29, 27]⟩,
  ⟨30, 26, 0, 1, 6, [[0, 1, 2, 3], [1, 3, 6, 5, 4], [6, 7, 10, 9, 8], [11, 12, 15, 14, 13], [16, 17, 20, 19, 18], [21, 22, 25, 24, 23], [26, 27, 28, 30, 29]], [30, 27, 25, 23, 22, 20, 18, 17, 15, 13, 12, 10, 8, 7, 5, 3, 4, 6, 9, 11, 14, 16, 19, 21, 24, 26, 28, 31, 29, 32], [24, 22, 19, 17, 14, 12, 9, 7, 4, 2, 5, 8, 11, 10, 13, 16, 15, 18, 21, 20, 23, 26, 25, 28, 29, 27]⟩,
  ⟨30, 26, 0, 6, 2, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11, 12], [13, 14, 15, 16], [17, 18, 19, 20], [21, 22, 25, 24, 23], [26, 27, 28, 30, 29]], [30, 27, 25, 23, 22, 20, 18, 16, 14, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 15, 17, 19, 21, 24, 26, 28, 31, 29, 32], [24, 22, 19, 16, 17, 14, 11, 8, 5, 3, 1, 4, 7, 10, 13, 12, 15, 18, 21, 20, 23, 26, 25, 28, 29, 27]⟩,
  ⟨30, 26, 1, 4, 3, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [8, 9, 10, 11], [12, 13, 14, 15], [16, 17, 20, 19, 18], [21, 22, 25, 24, 23], [26, 27, 28, 30, 29]], [30, 27, 25, 23, 22, 20, 18, 17, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 16, 19, 21, 24, 26, 28, 31, 29, 32], [24, 22, 19, 17, 14, 11, 12, 9, 6, 3, 1, 4, 7, 10, 13, 16, 15, 18, 21, 20, 23, 26, 25, 28, 29, 27]⟩,
  ⟨30, 26, 2, 2, 4, [[0, 1, 2, 3], [1, 3, 6, 5, 4], [6, 7, 8, 9], [10, 11, 14, 13, 12], [15, 16, 19, 18, 17], [20, 21, 22], [23, 24, 25], [26, 27, 28, 30, 29]], [30, 27, 25, 22, 23, 20, 18, 15, 13, 10, 8, 6, 4, 3, 5, 7, 9, 11, 12, 14, 16, 17, 19, 21, 24, 26, 28, 31, 29, 32], [24, 22, 19, 20, 17, 14, 15, 12, 9, 10, 7, 4, 2, 5, 8, 11, 13, 16, 18, 21, 23, 26, 25, 28, 29, 27]⟩,
  ⟨30, 26, 2, 7, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11, 12], [13, 14, 15, 16], [17, 18, 19, 20], [21, 22, 23], [24, 25, 26], [27, 28, 30, 29]], [30, 27, 25, 22, 20, 18, 16, 14, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 15, 17, 19, 21, 24, 23, 26, 28, 31, 29, 32], [25, 23, 20, 21, 18, 15, 12, 13, 10, 7, 4, 1, 3, 5, 8, 11, 14, 17, 16, 19, 22, 24, 27, 26, 29, 28]⟩,
  ⟨30, 26, 3, 0, 5, [[0, 1, 3], [2, 3, 6, 5, 4], [6, 7, 10, 9, 8], [10, 11, 14, 13, 12], [15, 16, 19, 18, 17], [20, 21, 22], [23, 24, 25], [26, 27, 28, 30, 29]], [30, 27, 25, 22, 23, 20, 18, 15, 13, 10, 8, 7, 5, 3, 4, 6, 9, 11, 12, 14, 16, 17, 19, 21, 24, 26, 28, 31, 29, 32], [24, 22, 19, 20, 17, 14, 15, 12, 9, 7, 4, 1, 2, 5, 8, 11, 13, 16, 18, 21, 23, 26, 25, 28, 29, 27]⟩,
  ⟨30, 26, 3, 5, 1, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [8, 9, 10, 11], [12, 13, 14, 15], [16, 17, 18, 19], [20, 21, 22], [23, 24, 25], [26, 27, 28, 30, 29]], [30, 27, 25, 22, 23, 20, 18, 16, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 24, 26, 28, 31, 29, 32], [24, 22, 19, 20, 17, 14, 11, 12, 9, 6, 3, 1, 4, 7, 10, 13, 16, 15, 18, 21, 23, 26, 25, 28, 29, 27]⟩,
  ⟨30, 26, 4, 3, 2, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 13, 12, 11], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25], [26, 27, 28, 30, 29]], [30, 27, 25, 22, 23, 20, 18, 15, 13, 11, 10, 8, 6, 3, 4, 5, 7, 9, 12, 14, 17, 16, 19, 21, 24, 26, 28, 31, 29, 32], [24, 22, 19, 20, 17, 15, 12, 10, 7, 4, 1, 3, 5, 8, 11, 14, 13, 16, 18, 21, 23, 26, 25, 28, 29, 27]⟩,
  ⟨30, 26, 5, 1, 3, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 9, 8, 7], [9, 10, 13, 12, 11], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25], [26, 27, 28, 30, 29]], [30, 27, 25, 22, 23, 20, 18, 15, 13, 11, 10, 8, 5, 3, 4, 6, 7, 9, 12, 14, 17, 16, 19, 21, 24, 26, 28, 31, 29, 32], [24, 22, 19, 20, 17, 15, 12, 10, 7, 4, 1, 3, 6, 8, 11, 14, 13, 16, 18, 21, 23, 26, 25, 28, 29, 27]⟩,
  ⟨30, 26, 6, 4, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26], [27, 28, 30, 29]], [30, 27, 25, 22, 20, 17, 18, 15, 13, 10, 8, 6, 3, 4, 5, 7, 9, 12, 11, 14, 16, 19, 21, 24, 23, 26, 28, 31, 29, 32], [25, 23, 20, 21, 18, 16, 13, 11, 8, 5, 3, 1, 4, 7, 10, 12, 15, 14, 17, 19, 22, 24, 27, 26, 29, 28]⟩,
  ⟨30, 26, 7, 2, 1, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25], [26, 27, 28, 30, 29]], [30, 27, 25, 22, 23, 20, 18, 15, 13, 10, 11, 8, 6, 4, 3, 5, 7, 9, 12, 14, 17, 16, 19, 21, 24, 26, 28, 31, 29, 32], [24, 22, 19, 20, 17, 15, 12, 10, 7, 4, 1, 3, 6, 9, 11, 14, 13, 16, 18, 21, 23, 26, 25, 28, 29, 27]⟩,
  ⟨30, 26, 8, 0, 2, [[0, 1, 3], [1, 2, 4], [4, 5, 8, 7, 6], [8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25], [26, 27, 28, 30, 29]], [30, 27, 25, 22, 23, 20, 18, 15, 13, 10, 11, 8, 6, 5, 3, 4, 7, 9, 12, 14, 17, 16, 19, 21, 24, 26, 28, 31, 29, 32], [24, 22, 19, 20, 17, 15, 12, 10, 7, 5, 2, 3, 6, 9, 11, 14, 13, 16, 18, 21, 23, 26, 25, 28, 29, 27]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk1_valid : rowChunk1.all ShortRow.check = true := by rfl

def rowChunk2 : List ShortRow := [
  ⟨30, 26, 10, 1, 0, [[0, 1, 3], [1, 2, 4], [4, 5, 6], [7, 8, 9], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26], [27, 28, 30, 29]], [30, 27, 25, 22, 20, 17, 18, 15, 13, 10, 8, 5, 3, 4, 7, 6, 9, 12, 11, 14, 16, 19, 21, 24, 23, 26, 28, 31, 29, 32], [25, 23, 20, 21, 18, 16, 13, 11, 8, 6, 3, 2, 5, 7, 10, 12, 15, 14, 17, 19, 22, 24, 27, 26, 29, 28]⟩,
  ⟨30, 27, 0, 2, 5, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 10, 9, 8], [11, 12, 15, 14, 13], [16, 17, 20, 19, 18], [21, 22, 25, 24, 23], [26, 27, 28, 30, 29]], [30, 27, 25, 23, 22, 20, 18, 17, 15, 13, 12, 10, 8, 7, 5, 4, 3, 6, 9, 11, 14, 16, 19, 21, 24, 26, 28, 31, 29, 32], [24, 22, 19, 17, 14, 12, 9, 7, 4, 1, 3, 5, 8, 11, 10, 13, 16, 15, 18, 21, 20, 23, 26, 25, 28, 29, 27]⟩,
  ⟨30, 27, 0, 7, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [10, 11, 12, 13], [14, 15, 16, 17], [18, 19, 20, 21], [22, 23, 24, 25], [26, 27, 28, 30, 29]], [30, 27, 25, 23, 21, 19, 17, 15, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 31, 29, 32], [24, 21, 22, 19, 16, 13, 14, 11, 8, 5, 3, 1, 4, 7, 10, 9, 12, 15, 18, 17, 20, 23, 26, 25, 28, 29, 27]⟩,
  ⟨30, 27, 1, 0, 6, [[0, 1, 3], [2, 3, 6, 5, 4], [6, 7, 10, 9, 8], [11, 12, 15, 14, 13], [16, 17, 20, 19, 18], [21, 22, 25, 24, 23], [26, 27, 28, 30, 29]], [30, 27, 25, 23, 22, 20, 18, 17, 15, 13, 12, 10, 8, 7, 5, 3, 4, 6, 9, 11, 14, 16, 19, 21, 24, 26, 28, 31, 29, 32], [24, 22, 19, 17, 14, 12, 9, 7, 4, 1, 2, 5, 8, 11, 10, 13, 16, 15, 18, 21, 20, 23, 26, 25, 28, 29, 27]⟩,
  ⟨30, 27, 1, 5, 2, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 15, 16], [17, 18, 19, 20], [21, 22, 25, 24, 23], [26, 27, 28, 30, 29]], [30, 27, 25, 23, 22, 20, 18, 16, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 24, 26, 28, 31, 29, 32], [24, 22, 19, 16, 17, 14, 11, 8, 9, 6, 3, 1, 4, 7, 10, 13, 12, 15, 18, 21, 20, 23, 26, 25, 28, 29, 27]⟩,
  ⟨30, 27, 2, 3, 3, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [10, 11, 14, 13, 12], [15, 16, 19, 18, 17], [20, 21, 22], [23, 24, 25], [26, 27, 28, 30, 29]], [30, 27, 25, 22, 23, 20, 18, 15, 13, 10, 8, 6, 3, 4, 5, 7, 9, 11, 12, 14, 16, 17, 19, 21, 24, 26, 28, 31, 29, 32], [24, 22, 19, 20, 17, 14, 15, 12, 9, 10, 7, 4, 1, 3, 5, 8, 11, 13, 16, 18, 21, 23, 26, 25, 28, 29, 27]⟩,
  ⟨30, 27, 3, 1, 4, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 9, 8, 7], [10, 11, 14, 13, 12], [15, 16, 19, 18, 17], [20, 21, 22], [23, 24, 25], [26, 27, 28, 30, 29]], [30, 27, 25, 22, 23, 20, 18, 15, 13, 10, 8, 5, 3, 4, 6, 7, 9, 11, 12, 14, 16, 17, 19, 21, 24, 26, 28, 31, 29, 32], [24, 22, 19, 20, 17, 14, 15, 12, 9, 10, 7, 4, 1, 3, 6, 8, 11, 13, 16, 18, 21, 23, 26, 25, 28, 29, 27]⟩,
  ⟨30, 27, 3, 6, 0, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 15, 16], [17, 18, 19, 20], [21, 22, 23], [24, 25, 26], [27, 28, 30, 29]], [30, 27, 25, 22, 20, 18, 16, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 24, 23, 26, 28, 31, 29, 32], [25, 23, 20, 21, 18, 15, 12, 13, 10, 7, 4, 1, 3, 6, 9, 8, 11, 14, 17, 16, 19, 22, 24, 27, 26, 29, 28]⟩,
  ⟨30, 27, 4, 4, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [10, 11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25], [26, 27, 28, 30, 29]], [30, 27, 25, 22, 23, 20, 18, 15, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 14, 17, 16, 19, 21, 24, 26, 28, 31, 29, 32], [24, 22, 19, 20, 17, 15, 12, 9, 10, 7, 4, 1, 3, 5, 8, 11, 14, 13, 16, 18, 21, 23, 26, 25, 28, 29, 27]⟩,
  ⟨30, 27, 5, 2, 2, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [9, 10, 13, 12, 11], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25], [26, 27, 28, 30, 29]], [30, 27, 25, 22, 23, 20, 18, 15, 13, 11, 10, 8, 6, 4, 3, 5, 7, 9, 12, 14, 17, 16, 19, 21, 24, 26, 28, 31, 29, 32], [24, 22, 19, 20, 17, 15, 12, 10, 7, 4, 1, 3, 6, 9, 8, 11, 14, 13, 16, 18, 21, 23, 26, 25, 28, 29, 27]⟩,
  ⟨30, 27, 6, 0, 3, [[0, 1, 4, 2, 3], [4, 5, 8, 7, 6], [8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25], [26, 27, 28, 30, 29]], [30, 27, 25, 22, 23, 20, 18, 15, 13, 10, 11, 8, 6, 5, 3, 4, 7, 9, 12, 14, 17, 16, 19, 21, 24, 26, 28, 31, 29, 32], [24, 22, 19, 20, 17, 15, 12, 10, 7, 5, 2, 1, 3, 6, 9, 11, 14, 13, 16, 18, 21, 23, 26, 25, 28, 29, 27]⟩,
  ⟨30, 27, 7, 3, 0, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26], [27, 28, 30, 29]], [30, 27, 25, 22, 20, 17, 18, 15, 13, 10, 8, 6, 4, 3, 5, 7, 9, 12, 11, 14, 16, 19, 21, 24, 23, 26, 28, 31, 29, 32], [25, 23, 20, 21, 18, 16, 13, 11, 8, 9, 6, 3, 1, 4, 7, 10, 12, 15, 14, 17, 19, 22, 24, 27, 26, 29, 28]⟩,
  ⟨30, 27, 8, 1, 1, [[0, 1, 3], [1, 2, 4], [4, 5, 6, 7], [8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25], [26, 27, 28, 30, 29]], [30, 27, 25, 22, 23, 20, 18, 15, 13, 10, 11, 8, 6, 4, 3, 5, 7, 9, 12, 14, 17, 16, 19, 21, 24, 26, 28, 31, 29, 32], [24, 22, 19, 20, 17, 15, 12, 10, 7, 8, 5, 2, 3, 6, 9, 11, 14, 13, 16, 18, 21, 23, 26, 25, 28, 29, 27]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk2_valid : rowChunk2.all ShortRow.check = true := by rfl

def rowChunk3 : List ShortRow := [
  ⟨30, 27, 11, 0, 0, [[0, 1, 3], [1, 2, 4], [4, 5, 6], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27], [28, 29, 30]], [30, 27, 24, 25, 22, 20, 17, 15, 12, 13, 10, 8, 5, 3, 4, 7, 6, 9, 11, 14, 16, 19, 18, 21, 23, 26, 28, 31, 29, 32], [26, 24, 21, 22, 19, 17, 14, 12, 9, 10, 7, 5, 2, 3, 6, 8, 11, 13, 16, 15, 18, 20, 23, 25, 28, 27, 29]⟩,
  ⟨30, 28, 0, 3, 4, [[0, 1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 15, 14, 13], [16, 17, 20, 19, 18], [21, 22, 25, 24, 23], [26, 27, 28, 30, 29]], [30, 27, 25, 23, 22, 20, 18, 17, 15, 13, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 14, 16, 19, 21, 24, 26, 28, 31, 29, 32], [24, 22, 19, 17, 14, 12, 9, 6, 7, 4, 1, 3, 5, 8, 11, 10, 13, 16, 15, 18, 21, 20, 23, 26, 25, 28, 29, 27]⟩,
  ⟨30, 28, 0, 8, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 17, 18], [19, 20, 21, 22], [23, 24, 25, 26], [27, 28, 30, 29]], [30, 27, 25, 23, 21, 19, 17, 15, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 31, 29, 32], [25, 22, 23, 20, 17, 14, 15, 12, 9, 6, 7, 4, 1, 3, 5, 8, 11, 10, 13, 16, 19, 18, 21, 24, 27, 26, 29, 28]⟩,
  ⟨30, 28, 1, 1, 5, [[0, 1, 2, 3], [2, 4, 5], [6, 7, 10, 9, 8], [11, 12, 15, 14, 13], [16, 17, 20, 19, 18], [21, 22, 25, 24, 23], [26, 27, 28, 30, 29]], [30, 27, 25, 23, 22, 20, 18, 17, 15, 13, 12, 10, 8, 7, 5, 3, 4, 6, 9, 11, 14, 16, 19, 21, 24, 26, 28, 31, 29, 32], [24, 22, 19, 17, 14, 12, 9, 7, 4, 1, 3, 6, 5, 8, 11, 10, 13, 16, 15, 18, 21, 20, 23, 26, 25, 28, 29, 27]⟩,
  ⟨30, 28, 1, 6, 1, [[0, 1, 2, 3], [2, 4, 5], [6, 7, 8, 9], [10, 11, 12, 13], [14, 15, 16, 17], [18, 19, 20, 21], [22, 23, 24, 25], [26, 27, 28, 30, 29]], [30, 27, 25, 23, 21, 19, 17, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 31, 29, 32], [24, 21, 22, 19, 16, 13, 14, 11, 8, 5, 6, 3, 1, 4, 7, 10, 9, 12, 15, 18, 17, 20, 23, 26, 25, 28, 29, 27]⟩,
  ⟨30, 28, 2, 4, 2, [[0, 1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 19, 18, 17], [20, 21, 22], [23, 24, 25], [26, 27, 28, 30, 29]], [30, 27, 25, 22, 23, 20, 18, 15, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 14, 16, 17, 19, 21, 24, 26, 28, 31, 29, 32], [24, 22, 19, 20, 17, 14, 15, 12, 9, 6, 7, 4, 1, 3, 5, 8, 11, 10, 13, 16, 18, 21, 23, 26, 25, 28, 29, 27]⟩,
  ⟨30, 28, 3, 2, 3, [[0, 1, 2, 3], [2, 4, 5], [6, 7, 8, 9], [10, 11, 14, 13, 12], [15, 16, 19, 18, 17], [20, 21, 22], [23, 24, 25], [26, 27, 28, 30, 29]], [30, 27, 25, 22, 23, 20, 18, 15, 13, 10, 8, 6, 4, 3, 5, 7, 9, 11, 12, 14, 16, 17, 19, 21, 24, 26, 28, 31, 29, 32], [24, 22, 19, 20, 17, 14, 15, 12, 9, 10, 7, 4, 1, 3, 6, 5, 8, 11, 13, 16, 18, 21, 23, 26, 25, 28, 29, 27]⟩,
  ⟨30, 28, 4, 0, 4, [[0, 1, 4, 2, 3], [4, 5, 8, 7, 6], [9, 10, 13, 12, 11], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25], [26, 27, 28, 30, 29]], [30, 27, 25, 22, 23, 20, 18, 15, 13, 11, 10, 8, 6, 5, 3, 4, 7, 9, 12, 14, 17, 16, 19, 21, 24, 26, 28, 31, 29, 32], [24, 22, 19, 20, 17, 15, 12, 10, 7, 5, 2, 1, 3, 6, 9, 8, 11, 14, 13, 16, 18, 21, 23, 26, 25, 28, 29, 27]⟩,
  ⟨30, 28, 4, 5, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26], [27, 28, 30, 29]], [30, 27, 25, 22, 20, 17, 18, 15, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 14, 16, 19, 21, 24, 23, 26, 28, 31, 29, 32], [25, 23, 20, 21, 18, 16, 13, 10, 11, 8, 5, 3, 1, 4, 7, 6, 9, 12, 15, 14, 17, 19, 22, 24, 27, 26, 29, 28]⟩,
  ⟨30, 28, 5, 3, 1, [[0, 1, 2, 3], [2, 4, 5], [6, 7, 8, 9], [10, 11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25], [26, 27, 28, 30, 29]], [30, 27, 25, 22, 23, 20, 18, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 17, 16, 19, 21, 24, 26, 28, 31, 29, 32], [24, 22, 19, 20, 17, 15, 12, 9, 10, 7, 4, 1, 3, 6, 5, 8, 11, 14, 13, 16, 18, 21, 23, 26, 25, 28, 29, 27]⟩,
  ⟨30, 28, 6, 1, 2, [[1, 3, 2, 4], [4, 5, 8, 7, 6], [8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25], [26, 27, 28, 30, 29]], [30, 27, 25, 22, 23, 20, 18, 15, 13, 10, 11, 8, 6, 5, 3, 4, 7, 9, 12, 14, 17, 16, 19, 21, 24, 26, 28, 31, 29, 32], [24, 22, 19, 20, 17, 15, 12, 10, 7, 5, 2, 1, 0, 3, 6, 9, 11, 14, 13, 16, 18, 21, 23, 26, 25, 28, 29, 27]⟩,
  ⟨30, 28, 8, 2, 0, [[1, 3, 2, 4], [4, 5, 6], [7, 8, 9], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26], [27, 28, 30, 29]], [30, 27, 25, 22, 20, 17, 18, 15, 13, 10, 8, 5, 3, 4, 7, 6, 9, 12, 11, 14, 16, 19, 21, 24, 23, 26, 28, 31, 29, 32], [25, 23, 20, 21, 18, 16, 13, 11, 8, 6, 3, 0, 1, 2, 5, 7, 10, 12, 15, 14, 17, 19, 22, 24, 27, 26, 29, 28]⟩,
  ⟨30, 28, 9, 0, 1, [[1, 2, 3], [4, 5, 6], [7, 8, 9], [9, 10, 11], [12, 13, 14], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25], [26, 27, 28, 30, 29]], [30, 27, 25, 22, 23, 20, 18, 15, 13, 10, 8, 5, 3, 4, 7, 6, 9, 12, 11, 14, 17, 16, 19, 21, 24, 26, 28, 31, 29, 32], [24, 22, 19, 20, 17, 15, 12, 10, 7, 5, 2, 4, 1, 0, 3, 6, 8, 11, 13, 16, 18, 21, 23, 26, 25, 28, 29, 27]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk3_valid : rowChunk3.all ShortRow.check = true := by rfl

def rowChunk4 : List ShortRow := [
  ⟨30, 29, 0, 4, 3, [[1, 3, 2, 4], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14, 15], [16, 17, 20, 19, 18], [21, 22, 25, 24, 23], [26, 27, 28, 30, 29]], [30, 27, 25, 23, 22, 20, 18, 17, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 16, 19, 21, 24, 26, 28, 31, 29, 32], [24, 22, 19, 17, 14, 11, 12, 9, 6, 3, 0, 1, 2, 5, 8, 7, 10, 13, 16, 15, 18, 21, 20, 23, 26, 25, 28, 29, 27]⟩,
  ⟨30, 29, 1, 2, 4, [[1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 15, 14, 13], [16, 17, 20, 19, 18], [21, 22, 25, 24, 23], [26, 27, 28, 30, 29]], [30, 27, 25, 23, 22, 20, 18, 17, 15, 13, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 14, 16, 19, 21, 24, 26, 28, 31, 29, 32], [24, 22, 19, 17, 14, 12, 9, 6, 7, 4, 1, 0, 3, 5, 8, 11, 10, 13, 16, 15, 18, 21, 20, 23, 26, 25, 28, 29, 27]⟩,
  ⟨30, 29, 1, 7, 0, [[1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 17, 18], [19, 20, 21, 22], [23, 24, 25, 26], [27, 28, 30, 29]], [30, 27, 25, 23, 21, 19, 17, 15, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 31, 29, 32], [25, 22, 23, 20, 17, 14, 15, 12, 9, 6, 7, 4, 1, 0, 3, 5, 8, 11, 10, 13, 16, 19, 18, 21, 24, 27, 26, 29, 28]⟩,
  ⟨30, 29, 2, 0, 5, [[1, 3, 2, 5, 4], [5, 6, 9, 8, 7], [10, 11, 14, 13, 12], [15, 16, 19, 18, 17], [20, 21, 22], [23, 24, 25], [26, 27, 28, 30, 29]], [30, 27, 25, 22, 23, 20, 18, 15, 13, 10, 8, 5, 3, 4, 6, 7, 9, 11, 12, 14, 16, 17, 19, 21, 24, 26, 28, 31, 29, 32], [24, 22, 19, 20, 17, 14, 15, 12, 9, 10, 7, 4, 2, 1, 0, 3, 6, 8, 11, 13, 16, 18, 21, 23, 26, 25, 28, 29, 27]⟩,
  ⟨30, 29, 2, 5, 1, [[1, 3, 2, 4], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14, 15], [16, 17, 18, 19], [20, 21, 22], [23, 24, 25], [26, 27, 28, 30, 29]], [30, 27, 25, 22, 23, 20, 18, 16, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 24, 26, 28, 31, 29, 32], [24, 22, 19, 20, 17, 14, 11, 12, 9, 6, 3, 0, 1, 2, 5, 8, 7, 10, 13, 16, 15, 18, 21, 23, 26, 25, 28, 29, 27]⟩,
  ⟨30, 29, 3, 3, 2, [[1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 19, 18, 17], [20, 21, 22], [23, 24, 25], [26, 27, 28, 30, 29]], [30, 27, 25, 22, 23, 20, 18, 15, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 14, 16, 17, 19, 21, 24, 26, 28, 31, 29, 32], [24, 22, 19, 20, 17, 14, 15, 12, 9, 6, 7, 4, 1, 0, 3, 5, 8, 11, 10, 13, 16, 18, 21, 23, 26, 25, 28, 29, 27]⟩,
  ⟨30, 29, 4, 1, 3, [[1, 3, 2, 4], [4, 5, 8, 7, 6], [9, 10, 13, 12, 11], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25], [26, 27, 28, 30, 29]], [30, 27, 25, 22, 23, 20, 18, 15, 13, 11, 10, 8, 6, 5, 3, 4, 7, 9, 12, 14, 17, 16, 19, 21, 24, 26, 28, 31, 29, 32], [24, 22, 19, 20, 17, 15, 12, 10, 7, 5, 2, 1, 0, 3, 6, 9, 8, 11, 14, 13, 16, 18, 21, 23, 26, 25, 28, 29, 27]⟩,
  ⟨30, 29, 5, 4, 0, [[1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26], [27, 28, 30, 29]], [30, 27, 25, 22, 20, 17, 18, 15, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 14, 16, 19, 21, 24, 23, 26, 28, 31, 29, 32], [25, 23, 20, 21, 18, 16, 13, 10, 11, 8, 5, 3, 0, 1, 4, 7, 6, 9, 12, 15, 14, 17, 19, 22, 24, 27, 26, 29, 28]⟩,
  ⟨30, 29, 6, 2, 1, [[1, 3, 2, 4], [4, 5, 6, 7], [8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25], [26, 27, 28, 30, 29]], [30, 27, 25, 22, 23, 20, 18, 15, 13, 10, 11, 8, 6, 4, 3, 5, 7, 9, 12, 14, 17, 16, 19, 21, 24, 26, 28, 31, 29, 32], [24, 22, 19, 20, 17, 15, 12, 10, 7, 8, 5, 2, 1, 0, 3, 6, 9, 11, 14, 13, 16, 18, 21, 23, 26, 25, 28, 29, 27]⟩,
  ⟨30, 29, 7, 0, 2, [[1, 2, 3], [4, 5, 8, 7, 6], [8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25], [26, 27, 28, 30, 29]], [30, 27, 25, 22, 23, 20, 18, 15, 13, 10, 11, 8, 6, 5, 3, 4, 7, 9, 12, 14, 17, 16, 19, 21, 24, 26, 28, 31, 29, 32], [24, 22, 19, 20, 17, 15, 12, 10, 7, 5, 2, 4, 1, 0, 3, 6, 9, 11, 14, 13, 16, 18, 21, 23, 26, 25, 28, 29, 27]⟩,
  ⟨30, 29, 9, 1, 0, [[1, 2, 3], [4, 5, 6], [7, 8, 9], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26], [27, 28, 30, 29]], [30, 27, 25, 22, 20, 17, 18, 15, 13, 10, 8, 5, 3, 4, 7, 6, 9, 12, 11, 14, 16, 19, 21, 24, 23, 26, 28, 31, 29, 32], [25, 23, 20, 21, 18, 16, 13, 11, 8, 6, 3, 0, 1, 4, 2, 5, 7, 10, 12, 15, 14, 17, 19, 22, 24, 27, 26, 29, 28]⟩,
  ⟨30, 30, 0, 0, 6, [[1, 3, 2, 5, 4], [6, 7, 10, 9, 8], [11, 12, 15, 14, 13], [16, 17, 20, 19, 18], [21, 22, 25, 24, 23], [26, 27, 28, 30, 29]], [30, 27, 25, 23, 22, 20, 18, 17, 15, 13, 12, 10, 8, 7, 5, 3, 4, 6, 9, 11, 14, 16, 19, 21, 24, 26, 28, 31, 29, 32], [24, 22, 19, 17, 14, 12, 9, 7, 4, 2, 1, 0, 3, 6, 5, 8, 11, 10, 13, 16, 15, 18, 21, 20, 23, 26, 25, 28, 29, 27]⟩,
  ⟨30, 30, 0, 5, 2, [[1, 3, 2, 4], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 15, 16], [17, 18, 19, 20], [21, 22, 25, 24, 23], [26, 27, 28, 30, 29]], [30, 27, 25, 23, 22, 20, 18, 16, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 24, 26, 28, 31, 29, 32], [24, 22, 19, 16, 17, 14, 11, 8, 9, 6, 3, 0, 1, 2, 5, 4, 7, 10, 13, 12, 15, 18, 21, 20, 23, 26, 25, 28, 29, 27]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk4_valid : rowChunk4.all ShortRow.check = true := by rfl

def rowChunk5 : List ShortRow := [
  ⟨30, 30, 1, 3, 3, [[1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14, 15], [16, 17, 20, 19, 18], [21, 22, 25, 24, 23], [26, 27, 28, 30, 29]], [30, 27, 25, 23, 22, 20, 18, 17, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 16, 19, 21, 24, 26, 28, 31, 29, 32], [24, 22, 19, 17, 14, 11, 12, 9, 6, 3, 0, 1, 4, 2, 5, 8, 7, 10, 13, 16, 15, 18, 21, 20, 23, 26, 25, 28, 29, 27]⟩,
  ⟨30, 30, 2, 1, 4, [[1, 3, 2, 4], [5, 6, 9, 8, 7], [10, 11, 14, 13, 12], [15, 16, 19, 18, 17], [20, 21, 22], [23, 24, 25], [26, 27, 28, 30, 29]], [30, 27, 25, 22, 23, 20, 18, 15, 13, 10, 8, 5, 3, 4, 6, 7, 9, 11, 12, 14, 16, 17, 19, 21, 24, 26, 28, 31, 29, 32], [24, 22, 19, 20, 17, 14, 15, 12, 9, 10, 7, 4, 5, 2, 1, 0, 3, 6, 8, 11, 13, 16, 18, 21, 23, 26, 25, 28, 29, 27]⟩,
  ⟨30, 30, 2, 6, 0, [[1, 3, 2, 4], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 15, 16], [17, 18, 19, 20], [21, 22, 23], [24, 25, 26], [27, 28, 30, 29]], [30, 27, 25, 22, 20, 18, 16, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 24, 23, 26, 28, 31, 29, 32], [25, 23, 20, 21, 18, 15, 12, 13, 10, 7, 4, 5, 2, 1, 0, 3, 6, 9, 8, 11, 14, 17, 16, 19, 22, 24, 27, 26, 29, 28]⟩,
  ⟨30, 30, 3, 4, 1, [[1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14, 15], [16, 17, 18, 19], [20, 21, 22], [23, 24, 25], [26, 27, 28, 30, 29]], [30, 27, 25, 22, 23, 20, 18, 16, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 24, 26, 28, 31, 29, 32], [24, 22, 19, 20, 17, 14, 11, 12, 9, 6, 3, 0, 1, 4, 2, 5, 8, 7, 10, 13, 16, 15, 18, 21, 23, 26, 25, 28, 29, 27]⟩,
  ⟨30, 30, 4, 2, 2, [[1, 3, 2, 4], [5, 6, 7, 8], [9, 10, 13, 12, 11], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25], [26, 27, 28, 30, 29]], [30, 27, 25, 22, 23, 20, 18, 15, 13, 11, 10, 8, 6, 4, 3, 5, 7, 9, 12, 14, 17, 16, 19, 21, 24, 26, 28, 31, 29, 32], [24, 22, 19, 20, 17, 15, 12, 10, 7, 4, 5, 2, 1, 0, 3, 6, 9, 8, 11, 14, 13, 16, 18, 21, 23, 26, 25, 28, 29, 27]⟩,
  ⟨30, 30, 5, 0, 3, [[1, 2, 3], [4, 5, 8, 7, 6], [9, 10, 13, 12, 11], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25], [26, 27, 28, 30, 29]], [30, 27, 25, 22, 23, 20, 18, 15, 13, 11, 10, 8, 6, 5, 3, 4, 7, 9, 12, 14, 17, 16, 19, 21, 24, 26, 28, 31, 29, 32], [24, 22, 19, 20, 17, 15, 12, 10, 7, 5, 2, 4, 1, 0, 3, 6, 9, 8, 11, 14, 13, 16, 18, 21, 23, 26, 25, 28, 29, 27]⟩,
  ⟨30, 30, 6, 3, 0, [[1, 3, 2, 4], [5, 6, 7, 8], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26], [27, 28, 30, 29]], [30, 27, 25, 22, 20, 17, 18, 15, 13, 10, 8, 6, 4, 3, 5, 7, 9, 12, 11, 14, 16, 19, 21, 24, 23, 26, 28, 31, 29, 32], [25, 23, 20, 21, 18, 16, 13, 11, 8, 9, 6, 3, 0, 1, 2, 5, 4, 7, 10, 12, 15, 14, 17, 19, 22, 24, 27, 26, 29, 28]⟩,
  ⟨30, 30, 7, 1, 1, [[1, 2, 3], [4, 5, 6, 7], [8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25], [26, 27, 28, 30, 29]], [30, 27, 25, 22, 23, 20, 18, 15, 13, 10, 11, 8, 6, 4, 3, 5, 7, 9, 12, 14, 17, 16, 19, 21, 24, 26, 28, 31, 29, 32], [24, 22, 19, 20, 17, 15, 12, 10, 7, 8, 5, 2, 4, 1, 0, 3, 6, 9, 11, 14, 13, 16, 18, 21, 23, 26, 25, 28, 29, 27]⟩,
  ⟨30, 30, 10, 0, 0, [[1, 2, 3], [4, 5, 6], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27], [28, 29, 30]], [30, 27, 24, 25, 22, 20, 17, 15, 12, 13, 10, 8, 5, 3, 4, 7, 6, 9, 11, 14, 16, 19, 18, 21, 23, 26, 28, 31, 29, 32], [26, 24, 21, 22, 19, 17, 14, 12, 9, 10, 7, 5, 2, 4, 1, 0, 3, 6, 8, 11, 13, 16, 15, 18, 20, 23, 25, 28, 27, 29]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk5_valid : rowChunk5.all ShortRow.check = true := by rfl

def shortTable : List ShortRow := rowChunk0 ++ rowChunk1 ++ rowChunk2 ++ rowChunk3 ++ rowChunk4 ++ rowChunk5

theorem shortTable_valid :
    shortTable.all ShortRow.check = true := by
  simp [shortTable, List.all_append, rowChunk0_valid, rowChunk1_valid, rowChunk2_valid, rowChunk3_valid, rowChunk4_valid, rowChunk5_valid]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem shortTable_exact_keys :
    shortTable.map ShortRow.key = shortKeys 30 30 := by rfl

theorem short_gap_base {n k x y z : ℕ} (hlo : 30 ≤ n) (hhi : n ≤ 30)
    (hk : 6 ≤ k) (hle : k ≤ n) (hgap : n ≤ k + 5)
    (hwt : 3*x + 4*y + 5*z + k = 2*n) :
    ∃ r : ShortRow, r.key = (n,k,x,y,z) ∧ r.Valid := by
  have hm := mem_shortKeys hlo hhi hk hle hgap hwt
  rw [← shortTable_exact_keys] at hm
  rcases List.mem_map.mp hm with ⟨r, hr, hkey⟩
  exact ⟨r, hkey, ShortRow.ofCheck ((List.all_eq_true.mp shortTable_valid) r hr)⟩


end WidthThreeSplice.Base30_30

namespace WidthThreeSplice.Base31_31
def rowChunk0 : List ShortRow := [
  ⟨31, 26, 0, 4, 4, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11, 12], [12, 13, 16, 15, 14], [17, 18, 21, 20, 19], [22, 23, 26, 25, 24], [27, 28, 29, 31, 30]], [31, 28, 26, 24, 23, 21, 19, 18, 16, 14, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 15, 17, 20, 22, 25, 27, 29, 32, 30, 33], [25, 23, 20, 18, 15, 13, 10, 7, 4, 1, 3, 5, 8, 11, 14, 17, 16, 19, 22, 21, 24, 27, 26, 29, 30, 28]⟩,
  ⟨31, 26, 0, 9, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11, 12], [12, 13, 14, 15], [16, 17, 18, 19], [20, 21, 22, 23], [24, 25, 26, 27], [28, 29, 31, 30]], [31, 28, 26, 24, 22, 20, 18, 16, 14, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 32, 30, 33], [26, 23, 24, 21, 18, 15, 16, 13, 10, 7, 4, 1, 3, 5, 8, 11, 14, 17, 20, 19, 22, 25, 28, 27, 30, 29]⟩,
  ⟨31, 26, 1, 2, 5, [[0, 1, 3], [1, 2, 3, 4], [2, 4, 6, 5], [7, 8, 11, 10, 9], [12, 13, 16, 15, 14], [17, 18, 21, 20, 19], [22, 23, 26, 25, 24], [27, 28, 29, 31, 30]], [31, 28, 26, 24, 23, 21, 19, 18, 16, 14, 13, 11, 9, 8, 6, 3, 5, 4, 7, 10, 12, 15, 17, 20, 22, 25, 27, 29, 32, 30, 33], [25, 23, 20, 18, 15, 13, 10, 8, 5, 7, 6, 9, 12, 11, 14, 17, 16, 19, 22, 21, 24, 27, 26, 29, 30, 28]⟩,
  ⟨31, 26, 1, 7, 1, [[0, 1, 3], [1, 2, 3, 4], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 17, 18], [19, 20, 21, 22], [23, 24, 25, 26], [27, 28, 29, 31, 30]], [31, 28, 26, 24, 22, 20, 18, 16, 14, 12, 10, 8, 6, 3, 5, 4, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 32, 30, 33], [25, 22, 23, 20, 17, 14, 15, 12, 9, 6, 7, 5, 8, 11, 10, 13, 16, 19, 18, 21, 24, 27, 26, 29, 30, 28]⟩,
  ⟨31, 26, 2, 0, 6, [[0, 1, 4, 2, 3], [1, 2, 5, 6, 3], [6, 7, 10, 9, 8], [11, 12, 15, 14, 13], [16, 17, 20, 19, 18], [21, 22, 23], [24, 25, 26], [27, 28, 29, 31, 30]], [31, 28, 26, 23, 24, 21, 19, 16, 14, 11, 9, 6, 4, 3, 5, 7, 8, 10, 12, 13, 15, 17, 18, 20, 22, 25, 27, 29, 32, 30, 33], [25, 23, 20, 21, 18, 15, 16, 13, 10, 11, 8, 5, 4, 7, 9, 12, 14, 17, 19, 22, 24, 27, 26, 29, 30, 28]⟩,
  ⟨31, 26, 2, 5, 2, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11, 12], [12, 13, 14, 15], [16, 17, 20, 19, 18], [21, 22, 23], [24, 25, 26], [27, 28, 29, 31, 30]], [31, 28, 26, 23, 24, 21, 19, 16, 14, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 15, 17, 18, 20, 22, 25, 27, 29, 32, 30, 33], [25, 23, 20, 21, 18, 15, 16, 13, 10, 7, 4, 1, 3, 5, 8, 11, 14, 17, 19, 22, 24, 27, 26, 29, 30, 28]⟩,
  ⟨31, 26, 3, 3, 3, [[0, 1, 3], [1, 2, 3, 4], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 15, 14, 13], [16, 17, 20, 19, 18], [21, 22, 23], [24, 25, 26], [27, 28, 29, 31, 30]], [31, 28, 26, 23, 24, 21, 19, 16, 14, 11, 9, 7, 4, 5, 3, 6, 8, 10, 12, 13, 15, 17, 18, 20, 22, 25, 27, 29, 32, 30, 33], [25, 23, 20, 21, 18, 15, 16, 13, 10, 11, 8, 5, 7, 6, 9, 12, 14, 17, 19, 22, 24, 27, 26, 29, 30, 28]⟩,
  ⟨31, 26, 4, 1, 4, [[0, 1, 2, 3], [1, 3, 6, 5, 4], [6, 7, 10, 9, 8], [10, 11, 14, 13, 12], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26], [27, 28, 29, 31, 30]], [31, 28, 26, 23, 24, 21, 19, 16, 14, 12, 11, 9, 6, 4, 3, 5, 7, 8, 10, 13, 15, 18, 17, 20, 22, 25, 27, 29, 32, 30, 33], [25, 23, 20, 21, 18, 16, 13, 11, 8, 5, 2, 4, 7, 9, 12, 15, 14, 17, 19, 22, 24, 27, 26, 29, 30, 28]⟩,
  ⟨31, 26, 4, 6, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11, 12], [12, 13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27], [28, 29, 31, 30]], [31, 28, 26, 23, 21, 18, 19, 16, 14, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 15, 17, 20, 22, 25, 24, 27, 29, 32, 30, 33], [26, 24, 21, 22, 19, 17, 14, 11, 8, 5, 3, 1, 4, 7, 10, 13, 16, 15, 18, 20, 23, 25, 28, 27, 30, 29]⟩,
  ⟨31, 26, 5, 4, 1, [[0, 1, 3], [1, 2, 3, 4], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26], [27, 28, 29, 31, 30]], [31, 28, 26, 23, 24, 21, 19, 16, 14, 12, 10, 8, 6, 3, 5, 4, 7, 9, 11, 13, 15, 18, 17, 20, 22, 25, 27, 29, 32, 30, 33], [25, 23, 20, 21, 18, 16, 13, 10, 11, 8, 5, 7, 6, 9, 12, 15, 14, 17, 19, 22, 24, 27, 26, 29, 30, 28]⟩,
  ⟨31, 26, 6, 2, 2, [[0, 1, 2, 3], [1, 3, 6, 5, 4], [6, 7, 8, 9], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26], [27, 28, 29, 31, 30]], [31, 28, 26, 23, 24, 21, 19, 16, 14, 11, 12, 9, 7, 5, 3, 4, 6, 8, 10, 13, 15, 18, 17, 20, 22, 25, 27, 29, 32, 30, 33], [25, 23, 20, 21, 18, 16, 13, 11, 8, 5, 2, 4, 7, 10, 12, 15, 14, 17, 19, 22, 24, 27, 26, 29, 30, 28]⟩,
  ⟨31, 26, 7, 0, 3, [[0, 1, 3], [2, 3, 6, 5, 4], [6, 7, 10, 9, 8], [10, 11, 12], [13, 14, 15], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26], [27, 28, 29, 31, 30]], [31, 28, 26, 23, 24, 21, 19, 16, 14, 11, 9, 6, 4, 3, 5, 7, 8, 10, 13, 12, 15, 18, 17, 20, 22, 25, 27, 29, 32, 30, 33], [25, 23, 20, 21, 18, 16, 13, 11, 8, 5, 2, 1, 4, 7, 9, 12, 14, 17, 19, 22, 24, 27, 26, 29, 30, 28]⟩,
  ⟨31, 26, 8, 3, 0, [[0, 1, 3], [1, 2, 4], [2, 3, 6, 5], [6, 7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27], [28, 29, 31, 30]], [31, 28, 26, 23, 21, 18, 19, 16, 14, 11, 9, 7, 5, 3, 4, 6, 8, 10, 13, 12, 15, 17, 20, 22, 25, 24, 27, 29, 32, 30, 33], [26, 24, 21, 22, 19, 17, 14, 12, 9, 10, 7, 4, 5, 8, 11, 13, 16, 15, 18, 20, 23, 25, 28, 27, 30, 29]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk0_valid : rowChunk0.all ShortRow.check = true := by rfl

def rowChunk1 : List ShortRow := [
  ⟨31, 26, 9, 1, 1, [[0, 1, 3], [1, 2, 4], [2, 3, 5], [6, 7, 8, 9], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26], [27, 28, 29, 31, 30]], [31, 28, 26, 23, 24, 21, 19, 16, 14, 11, 12, 9, 7, 5, 4, 3, 6, 8, 10, 13, 15, 18, 17, 20, 22, 25, 27, 29, 32, 30, 33], [25, 23, 20, 21, 18, 16, 13, 11, 8, 5, 6, 4, 7, 10, 12, 15, 14, 17, 19, 22, 24, 27, 26, 29, 30, 28]⟩,
  ⟨31, 26, 12, 0, 0, [[0, 1, 3], [1, 2, 4], [2, 3, 5], [6, 7, 8], [9, 10, 11], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25], [26, 27, 28], [29, 30, 31]], [31, 28, 25, 26, 23, 21, 18, 16, 13, 14, 11, 8, 9, 6, 3, 4, 5, 7, 10, 12, 15, 17, 20, 19, 22, 24, 27, 29, 32, 30, 33], [27, 25, 22, 23, 20, 18, 15, 13, 10, 8, 5, 6, 4, 7, 9, 12, 14, 17, 16, 19, 21, 24, 26, 29, 28, 30]⟩,
  ⟨31, 27, 0, 0, 7, [[0, 1, 4, 2, 3], [1, 2, 5, 6, 3], [7, 8, 11, 10, 9], [12, 13, 16, 15, 14], [17, 18, 21, 20, 19], [22, 23, 26, 25, 24], [27, 28, 29, 31, 30]], [31, 28, 26, 24, 23, 21, 19, 18, 16, 14, 13, 11, 9, 8, 6, 4, 3, 5, 7, 10, 12, 15, 17, 20, 22, 25, 27, 29, 32, 30, 33], [25, 23, 20, 18, 15, 13, 10, 8, 5, 4, 7, 6, 9, 12, 11, 14, 17, 16, 19, 22, 21, 24, 27, 26, 29, 30, 28]⟩,
  ⟨31, 27, 0, 5, 3, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11, 12], [13, 14, 15, 16], [17, 18, 21, 20, 19], [22, 23, 26, 25, 24], [27, 28, 29, 31, 30]], [31, 28, 26, 24, 23, 21, 19, 18, 16, 14, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 15, 17, 20, 22, 25, 27, 29, 32, 30, 33], [25, 23, 20, 18, 15, 12, 13, 10, 7, 4, 1, 3, 5, 8, 11, 14, 17, 16, 19, 22, 21, 24, 27, 26, 29, 30, 28]⟩,
  ⟨31, 27, 1, 3, 4, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [8, 9, 10, 11], [12, 13, 16, 15, 14], [17, 18, 21, 20, 19], [22, 23, 26, 25, 24], [27, 28, 29, 31, 30]], [31, 28, 26, 24, 23, 21, 19, 18, 16, 14, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 15, 17, 20, 22, 25, 27, 29, 32, 30, 33], [25, 23, 20, 18, 15, 13, 10, 7, 4, 1, 3, 6, 9, 12, 11, 14, 17, 16, 19, 22, 21, 24, 27, 26, 29, 30, 28]⟩,
  ⟨31, 27, 1, 8, 0, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [8, 9, 10, 11], [12, 13, 14, 15], [16, 17, 18, 19], [20, 21, 22, 23], [24, 25, 26, 27], [28, 29, 31, 30]], [31, 28, 26, 24, 22, 20, 18, 16, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 32, 30, 33], [26, 23, 24, 21, 18, 15, 16, 13, 10, 7, 4, 1, 3, 6, 9, 12, 11, 14, 17, 20, 19, 22, 25, 28, 27, 30, 29]⟩,
  ⟨31, 27, 2, 1, 5, [[0, 1, 2, 3], [1, 3, 6, 5, 4], [6, 7, 10, 9, 8], [11, 12, 15, 14, 13], [16, 17, 20, 19, 18], [21, 22, 23], [24, 25, 26], [27, 28, 29, 31, 30]], [31, 28, 26, 23, 24, 21, 19, 16, 14, 11, 9, 6, 4, 3, 5, 7, 8, 10, 12, 13, 15, 17, 18, 20, 22, 25, 27, 29, 32, 30, 33], [25, 23, 20, 21, 18, 15, 16, 13, 10, 11, 8, 5, 2, 4, 7, 9, 12, 14, 17, 19, 22, 24, 27, 26, 29, 30, 28]⟩,
  ⟨31, 27, 2, 6, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11, 12], [13, 14, 15, 16], [17, 18, 19, 20], [21, 22, 23], [24, 25, 26], [27, 28, 29, 31, 30]], [31, 28, 26, 23, 24, 21, 19, 17, 15, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 14, 16, 18, 20, 22, 25, 27, 29, 32, 30, 33], [25, 23, 20, 21, 18, 15, 12, 13, 10, 7, 4, 1, 3, 5, 8, 11, 14, 17, 16, 19, 22, 24, 27, 26, 29, 30, 28]⟩,
  ⟨31, 27, 3, 4, 2, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [8, 9, 10, 11], [12, 13, 14, 15], [16, 17, 20, 19, 18], [21, 22, 23], [24, 25, 26], [27, 28, 29, 31, 30]], [31, 28, 26, 23, 24, 21, 19, 16, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 15, 17, 18, 20, 22, 25, 27, 29, 32, 30, 33], [25, 23, 20, 21, 18, 15, 16, 13, 10, 7, 4, 1, 3, 6, 9, 12, 11, 14, 17, 19, 22, 24, 27, 26, 29, 30, 28]⟩,
  ⟨31, 27, 4, 2, 3, [[0, 1, 2, 3], [1, 3, 6, 5, 4], [6, 7, 8, 9], [10, 11, 14, 13, 12], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26], [27, 28, 29, 31, 30]], [31, 28, 26, 23, 24, 21, 19, 16, 14, 12, 11, 9, 7, 5, 3, 4, 6, 8, 10, 13, 15, 18, 17, 20, 22, 25, 27, 29, 32, 30, 33], [25, 23, 20, 21, 18, 16, 13, 11, 8, 5, 2, 4, 7, 10, 9, 12, 15, 14, 17, 19, 22, 24, 27, 26, 29, 30, 28]⟩,
  ⟨31, 27, 5, 0, 4, [[0, 1, 3], [2, 3, 6, 5, 4], [6, 7, 10, 9, 8], [10, 11, 14, 13, 12], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26], [27, 28, 29, 31, 30]], [31, 28, 26, 23, 24, 21, 19, 16, 14, 12, 11, 9, 6, 4, 3, 5, 7, 8, 10, 13, 15, 18, 17, 20, 22, 25, 27, 29, 32, 30, 33], [25, 23, 20, 21, 18, 16, 13, 11, 8, 5, 2, 1, 4, 7, 9, 12, 15, 14, 17, 19, 22, 24, 27, 26, 29, 30, 28]⟩,
  ⟨31, 27, 5, 5, 0, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [8, 9, 10, 11], [12, 13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27], [28, 29, 31, 30]], [31, 28, 26, 23, 21, 18, 19, 16, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 15, 17, 20, 22, 25, 24, 27, 29, 32, 30, 33], [26, 24, 21, 22, 19, 17, 14, 11, 12, 9, 6, 3, 1, 4, 7, 10, 13, 16, 15, 18, 20, 23, 25, 28, 27, 30, 29]⟩,
  ⟨31, 27, 6, 3, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26], [27, 28, 29, 31, 30]], [31, 28, 26, 23, 24, 21, 19, 16, 14, 11, 12, 9, 7, 5, 4, 3, 6, 8, 10, 13, 15, 18, 17, 20, 22, 25, 27, 29, 32, 30, 33], [25, 23, 20, 21, 18, 16, 13, 11, 8, 5, 3, 1, 4, 7, 10, 12, 15, 14, 17, 19, 22, 24, 27, 26, 29, 30, 28]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk1_valid : rowChunk1.all ShortRow.check = true := by rfl

def rowChunk2 : List ShortRow := [
  ⟨31, 27, 7, 1, 2, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 9, 8, 7], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26], [27, 28, 29, 31, 30]], [31, 28, 26, 23, 24, 21, 19, 16, 14, 11, 12, 9, 7, 6, 4, 3, 5, 8, 10, 13, 15, 18, 17, 20, 22, 25, 27, 29, 32, 30, 33], [25, 23, 20, 21, 18, 16, 13, 11, 8, 6, 3, 1, 4, 7, 10, 12, 15, 14, 17, 19, 22, 24, 27, 26, 29, 30, 28]⟩,
  ⟨31, 27, 9, 2, 0, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7], [8, 9, 10], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27], [28, 29, 31, 30]], [31, 28, 26, 23, 21, 18, 19, 16, 14, 11, 9, 6, 4, 3, 5, 8, 7, 10, 13, 12, 15, 17, 20, 22, 25, 24, 27, 29, 32, 30, 33], [26, 24, 21, 22, 19, 17, 14, 12, 9, 7, 4, 1, 3, 6, 8, 11, 13, 16, 15, 18, 20, 23, 25, 28, 27, 30, 29]⟩,
  ⟨31, 27, 10, 0, 1, [[0, 1, 3], [1, 2, 4], [4, 5, 6], [7, 8, 9], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26], [27, 28, 29, 31, 30]], [31, 28, 26, 23, 24, 21, 19, 16, 14, 11, 12, 9, 6, 7, 4, 3, 5, 8, 10, 13, 15, 18, 17, 20, 22, 25, 27, 29, 32, 30, 33], [25, 23, 20, 21, 18, 16, 13, 11, 8, 6, 3, 2, 5, 7, 10, 12, 15, 14, 17, 19, 22, 24, 27, 26, 29, 30, 28]⟩,
  ⟨31, 28, 0, 1, 6, [[0, 1, 2, 3], [1, 3, 5, 6, 4], [7, 8, 11, 10, 9], [12, 13, 16, 15, 14], [17, 18, 21, 20, 19], [22, 23, 26, 25, 24], [27, 28, 29, 31, 30]], [31, 28, 26, 24, 23, 21, 19, 18, 16, 14, 13, 11, 9, 8, 6, 3, 4, 5, 7, 10, 12, 15, 17, 20, 22, 25, 27, 29, 32, 30, 33], [25, 23, 20, 18, 15, 13, 10, 8, 5, 2, 4, 7, 6, 9, 12, 11, 14, 17, 16, 19, 22, 21, 24, 27, 26, 29, 30, 28]⟩,
  ⟨31, 28, 0, 6, 2, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [10, 11, 12, 13], [14, 15, 16, 17], [18, 19, 20, 21], [22, 23, 26, 25, 24], [27, 28, 29, 31, 30]], [31, 28, 26, 24, 23, 21, 19, 17, 15, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 14, 16, 18, 20, 22, 25, 27, 29, 32, 30, 33], [25, 23, 20, 17, 18, 15, 12, 9, 10, 7, 4, 1, 3, 5, 8, 11, 14, 13, 16, 19, 22, 21, 24, 27, 26, 29, 30, 28]⟩,
  ⟨31, 28, 1, 4, 3, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 15, 16], [17, 18, 21, 20, 19], [22, 23, 26, 25, 24], [27, 28, 29, 31, 30]], [31, 28, 26, 24, 23, 21, 19, 18, 16, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 15, 17, 20, 22, 25, 27, 29, 32, 30, 33], [25, 23, 20, 18, 15, 12, 13, 10, 7, 4, 1, 3, 6, 9, 8, 11, 14, 17, 16, 19, 22, 21, 24, 27, 26, 29, 30, 28]⟩,
  ⟨31, 28, 2, 2, 4, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 10, 9, 8], [11, 12, 15, 14, 13], [16, 17, 20, 19, 18], [21, 22, 23], [24, 25, 26], [27, 28, 29, 31, 30]], [31, 28, 26, 23, 24, 21, 19, 16, 14, 11, 9, 6, 3, 4, 5, 7, 8, 10, 12, 13, 15, 17, 18, 20, 22, 25, 27, 29, 32, 30, 33], [25, 23, 20, 21, 18, 15, 16, 13, 10, 11, 8, 5, 3, 1, 4, 7, 9, 12, 14, 17, 19, 22, 24, 27, 26, 29, 30, 28]⟩,
  ⟨31, 28, 2, 7, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [10, 11, 12, 13], [14, 15, 16, 17], [18, 19, 20, 21], [22, 23, 24], [25, 26, 27], [28, 29, 31, 30]], [31, 28, 26, 23, 21, 19, 17, 15, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 14, 16, 18, 20, 22, 25, 24, 27, 29, 32, 30, 33], [26, 24, 21, 22, 19, 16, 13, 14, 11, 8, 5, 3, 1, 4, 7, 10, 9, 12, 15, 18, 17, 20, 23, 25, 28, 27, 30, 29]⟩,
  ⟨31, 28, 3, 0, 5, [[0, 1, 3], [2, 3, 6, 5, 4], [6, 7, 10, 9, 8], [11, 12, 15, 14, 13], [16, 17, 20, 19, 18], [21, 22, 23], [24, 25, 26], [27, 28, 29, 31, 30]], [31, 28, 26, 23, 24, 21, 19, 16, 14, 11, 9, 6, 4, 3, 5, 7, 8, 10, 12, 13, 15, 17, 18, 20, 22, 25, 27, 29, 32, 30, 33], [25, 23, 20, 21, 18, 15, 16, 13, 10, 11, 8, 5, 2, 1, 4, 7, 9, 12, 14, 17, 19, 22, 24, 27, 26, 29, 30, 28]⟩,
  ⟨31, 28, 3, 5, 1, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 15, 16], [17, 18, 19, 20], [21, 22, 23], [24, 25, 26], [27, 28, 29, 31, 30]], [31, 28, 26, 23, 24, 21, 19, 17, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 25, 27, 29, 32, 30, 33], [25, 23, 20, 21, 18, 15, 12, 13, 10, 7, 4, 1, 3, 6, 9, 8, 11, 14, 17, 16, 19, 22, 24, 27, 26, 29, 30, 28]⟩,
  ⟨31, 28, 4, 3, 2, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [10, 11, 14, 13, 12], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26], [27, 28, 29, 31, 30]], [31, 28, 26, 23, 24, 21, 19, 16, 14, 12, 11, 9, 7, 5, 4, 3, 6, 8, 10, 13, 15, 18, 17, 20, 22, 25, 27, 29, 32, 30, 33], [25, 23, 20, 21, 18, 16, 13, 11, 8, 5, 3, 1, 4, 7, 10, 9, 12, 15, 14, 17, 19, 22, 24, 27, 26, 29, 30, 28]⟩,
  ⟨31, 28, 5, 1, 3, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 9, 8, 7], [10, 11, 14, 13, 12], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26], [27, 28, 29, 31, 30]], [31, 28, 26, 23, 24, 21, 19, 16, 14, 12, 11, 9, 7, 6, 4, 3, 5, 8, 10, 13, 15, 18, 17, 20, 22, 25, 27, 29, 32, 30, 33], [25, 23, 20, 21, 18, 16, 13, 11, 8, 6, 3, 1, 4, 7, 10, 9, 12, 15, 14, 17, 19, 22, 24, 27, 26, 29, 30, 28]⟩,
  ⟨31, 28, 6, 4, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27], [28, 29, 31, 30]], [31, 28, 26, 23, 21, 18, 19, 16, 14, 11, 9, 7, 5, 4, 3, 6, 8, 10, 13, 12, 15, 17, 20, 22, 25, 24, 27, 29, 32, 30, 33], [26, 24, 21, 22, 19, 17, 14, 12, 9, 10, 7, 4, 1, 3, 5, 8, 11, 13, 16, 15, 18, 20, 23, 25, 28, 27, 30, 29]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk2_valid : rowChunk2.all ShortRow.check = true := by rfl

def rowChunk3 : List ShortRow := [
  ⟨31, 28, 7, 2, 1, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26], [27, 28, 29, 31, 30]], [31, 28, 26, 23, 24, 21, 19, 16, 14, 11, 12, 9, 7, 5, 3, 4, 6, 8, 10, 13, 15, 18, 17, 20, 22, 25, 27, 29, 32, 30, 33], [25, 23, 20, 21, 18, 16, 13, 11, 8, 9, 6, 3, 1, 4, 7, 10, 12, 15, 14, 17, 19, 22, 24, 27, 26, 29, 30, 28]⟩,
  ⟨31, 28, 8, 0, 2, [[0, 1, 4, 2, 3], [4, 5, 6], [7, 8, 9], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26], [27, 28, 29, 31, 30]], [31, 28, 26, 23, 24, 21, 19, 16, 14, 11, 12, 9, 6, 7, 4, 3, 5, 8, 10, 13, 15, 18, 17, 20, 22, 25, 27, 29, 32, 30, 33], [25, 23, 20, 21, 18, 16, 13, 11, 8, 6, 3, 1, 2, 5, 7, 10, 12, 15, 14, 17, 19, 22, 24, 27, 26, 29, 30, 28]⟩,
  ⟨31, 28, 10, 1, 0, [[0, 1, 3], [1, 2, 4], [4, 5, 6], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27], [28, 29, 31, 30]], [31, 28, 26, 23, 21, 18, 19, 16, 14, 11, 9, 6, 7, 4, 3, 5, 8, 10, 13, 12, 15, 17, 20, 22, 25, 24, 27, 29, 32, 30, 33], [26, 24, 21, 22, 19, 17, 14, 12, 9, 10, 7, 5, 2, 3, 6, 8, 11, 13, 16, 15, 18, 20, 23, 25, 28, 27, 30, 29]⟩,
  ⟨31, 29, 0, 2, 5, [[0, 1, 2, 3], [2, 4, 6, 5], [7, 8, 11, 10, 9], [12, 13, 16, 15, 14], [17, 18, 21, 20, 19], [22, 23, 26, 25, 24], [27, 28, 29, 31, 30]], [31, 28, 26, 24, 23, 21, 19, 18, 16, 14, 13, 11, 9, 8, 6, 3, 4, 5, 7, 10, 12, 15, 17, 20, 22, 25, 27, 29, 32, 30, 33], [25, 23, 20, 18, 15, 13, 10, 8, 5, 3, 1, 4, 7, 6, 9, 12, 11, 14, 17, 16, 19, 22, 21, 24, 27, 26, 29, 30, 28]⟩,
  ⟨31, 29, 0, 7, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 17, 18], [19, 20, 21, 22], [23, 24, 25, 26], [27, 28, 29, 31, 30]], [31, 28, 26, 24, 22, 20, 18, 16, 14, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 32, 30, 33], [25, 22, 23, 20, 17, 14, 15, 12, 9, 6, 7, 4, 1, 3, 5, 8, 11, 10, 13, 16, 19, 18, 21, 24, 27, 26, 29, 30, 28]⟩,
  ⟨31, 29, 1, 0, 6, [[0, 1, 3], [2, 3, 5, 6, 4], [7, 8, 11, 10, 9], [12, 13, 16, 15, 14], [17, 18, 21, 20, 19], [22, 23, 26, 25, 24], [27, 28, 29, 31, 30]], [31, 28, 26, 24, 23, 21, 19, 18, 16, 14, 13, 11, 9, 8, 6, 3, 4, 5, 7, 10, 12, 15, 17, 20, 22, 25, 27, 29, 32, 30, 33], [25, 23, 20, 18, 15, 13, 10, 8, 5, 2, 1, 4, 7, 6, 9, 12, 11, 14, 17, 16, 19, 22, 21, 24, 27, 26, 29, 30, 28]⟩,
  ⟨31, 29, 1, 5, 2, [[0, 1, 2, 3], [2, 4, 5], [6, 7, 8, 9], [10, 11, 12, 13], [14, 15, 16, 17], [18, 19, 20, 21], [22, 23, 26, 25, 24], [27, 28, 29, 31, 30]], [31, 28, 26, 24, 23, 21, 19, 17, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 25, 27, 29, 32, 30, 33], [25, 23, 20, 17, 18, 15, 12, 9, 10, 7, 4, 1, 3, 6, 5, 8, 11, 14, 13, 16, 19, 22, 21, 24, 27, 26, 29, 30, 28]⟩,
  ⟨31, 29, 2, 3, 3, [[0, 1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 15, 14, 13], [16, 17, 20, 19, 18], [21, 22, 23], [24, 25, 26], [27, 28, 29, 31, 30]], [31, 28, 26, 23, 24, 21, 19, 16, 14, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 13, 15, 17, 18, 20, 22, 25, 27, 29, 32, 30, 33], [25, 23, 20, 21, 18, 15, 16, 13, 10, 11, 8, 5, 3, 1, 4, 7, 6, 9, 12, 14, 17, 19, 22, 24, 27, 26, 29, 30, 28]⟩,
  ⟨31, 29, 3, 1, 4, [[0, 1, 2, 3], [2, 4, 5], [6, 7, 10, 9, 8], [11, 12, 15, 14, 13], [16, 17, 20, 19, 18], [21, 22, 23], [24, 25, 26], [27, 28, 29, 31, 30]], [31, 28, 26, 23, 24, 21, 19, 16, 14, 11, 9, 6, 4, 3, 5, 7, 8, 10, 12, 13, 15, 17, 18, 20, 22, 25, 27, 29, 32, 30, 33], [25, 23, 20, 21, 18, 15, 16, 13, 10, 11, 8, 5, 6, 3, 1, 4, 7, 9, 12, 14, 17, 19, 22, 24, 27, 26, 29, 30, 28]⟩,
  ⟨31, 29, 3, 6, 0, [[0, 1, 2, 3], [2, 4, 5], [6, 7, 8, 9], [10, 11, 12, 13], [14, 15, 16, 17], [18, 19, 20, 21], [22, 23, 24], [25, 26, 27], [28, 29, 31, 30]], [31, 28, 26, 23, 21, 19, 17, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 25, 24, 27, 29, 32, 30, 33], [26, 24, 21, 22, 19, 16, 13, 14, 11, 8, 5, 6, 3, 1, 4, 7, 10, 9, 12, 15, 18, 17, 20, 23, 25, 28, 27, 30, 29]⟩,
  ⟨31, 29, 4, 4, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26], [27, 28, 29, 31, 30]], [31, 28, 26, 23, 24, 21, 19, 16, 14, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 15, 18, 17, 20, 22, 25, 27, 29, 32, 30, 33], [25, 23, 20, 21, 18, 16, 13, 10, 11, 8, 5, 3, 1, 4, 7, 6, 9, 12, 15, 14, 17, 19, 22, 24, 27, 26, 29, 30, 28]⟩,
  ⟨31, 29, 5, 2, 2, [[0, 1, 2, 3], [2, 4, 5], [6, 7, 8, 9], [10, 11, 14, 13, 12], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26], [27, 28, 29, 31, 30]], [31, 28, 26, 23, 24, 21, 19, 16, 14, 12, 11, 9, 7, 5, 3, 4, 6, 8, 10, 13, 15, 18, 17, 20, 22, 25, 27, 29, 32, 30, 33], [25, 23, 20, 21, 18, 16, 13, 11, 8, 5, 6, 3, 1, 4, 7, 10, 9, 12, 15, 14, 17, 19, 22, 24, 27, 26, 29, 30, 28]⟩,
  ⟨31, 29, 6, 0, 3, [[0, 1, 4, 2, 3], [4, 5, 8, 7, 6], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26], [27, 28, 29, 31, 30]], [31, 28, 26, 23, 24, 21, 19, 16, 14, 11, 12, 9, 7, 4, 3, 5, 6, 8, 10, 13, 15, 18, 17, 20, 22, 25, 27, 29, 32, 30, 33], [25, 23, 20, 21, 18, 16, 13, 11, 8, 9, 6, 3, 1, 2, 5, 7, 10, 12, 15, 14, 17, 19, 22, 24, 27, 26, 29, 30, 28]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk3_valid : rowChunk3.all ShortRow.check = true := by rfl

def rowChunk4 : List ShortRow := [
  ⟨31, 29, 7, 3, 0, [[0, 1, 2, 3], [2, 4, 5], [6, 7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27], [28, 29, 31, 30]], [31, 28, 26, 23, 21, 18, 19, 16, 14, 11, 9, 7, 5, 3, 4, 6, 8, 10, 13, 12, 15, 17, 20, 22, 25, 24, 27, 29, 32, 30, 33], [26, 24, 21, 22, 19, 17, 14, 12, 9, 10, 7, 4, 1, 3, 6, 5, 8, 11, 13, 16, 15, 18, 20, 23, 25, 28, 27, 30, 29]⟩,
  ⟨31, 29, 8, 1, 1, [[1, 3, 2, 4], [4, 5, 6], [7, 8, 9], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26], [27, 28, 29, 31, 30]], [31, 28, 26, 23, 24, 21, 19, 16, 14, 11, 12, 9, 6, 7, 4, 3, 5, 8, 10, 13, 15, 18, 17, 20, 22, 25, 27, 29, 32, 30, 33], [25, 23, 20, 21, 18, 16, 13, 11, 8, 6, 3, 0, 1, 2, 5, 7, 10, 12, 15, 14, 17, 19, 22, 24, 27, 26, 29, 30, 28]⟩,
  ⟨31, 29, 11, 0, 0, [[1, 2, 3], [2, 4, 5], [5, 6, 7], [8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25], [26, 27, 28], [29, 30, 31]], [31, 28, 25, 26, 23, 21, 18, 16, 13, 14, 11, 9, 6, 4, 3, 5, 8, 7, 10, 12, 15, 17, 20, 19, 22, 24, 27, 29, 32, 30, 33], [27, 25, 22, 23, 20, 18, 15, 13, 10, 11, 8, 6, 3, 0, 1, 4, 7, 9, 12, 14, 17, 16, 19, 21, 24, 26, 29, 28, 30]⟩,
  ⟨31, 30, 0, 3, 4, [[1, 3, 2, 4], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 16, 15, 14], [17, 18, 21, 20, 19], [22, 23, 26, 25, 24], [27, 28, 29, 31, 30]], [31, 28, 26, 24, 23, 21, 19, 18, 16, 14, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 15, 17, 20, 22, 25, 27, 29, 32, 30, 33], [25, 23, 20, 18, 15, 13, 10, 7, 8, 5, 2, 1, 0, 3, 6, 9, 12, 11, 14, 17, 16, 19, 22, 21, 24, 27, 26, 29, 30, 28]⟩,
  ⟨31, 30, 0, 8, 0, [[1, 3, 2, 4], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14, 15], [16, 17, 18, 19], [20, 21, 22, 23], [24, 25, 26, 27], [28, 29, 31, 30]], [31, 28, 26, 24, 22, 20, 18, 16, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 32, 30, 33], [26, 23, 24, 21, 18, 15, 16, 13, 10, 7, 8, 5, 2, 1, 0, 3, 6, 9, 12, 11, 14, 17, 20, 19, 22, 25, 28, 27, 30, 29]⟩,
  ⟨31, 30, 1, 1, 5, [[1, 2, 3], [2, 4, 6, 5], [7, 8, 11, 10, 9], [12, 13, 16, 15, 14], [17, 18, 21, 20, 19], [22, 23, 26, 25, 24], [27, 28, 29, 31, 30]], [31, 28, 26, 24, 23, 21, 19, 18, 16, 14, 13, 11, 9, 8, 6, 3, 4, 5, 7, 10, 12, 15, 17, 20, 22, 25, 27, 29, 32, 30, 33], [25, 23, 20, 18, 15, 13, 10, 8, 5, 3, 0, 1, 4, 7, 6, 9, 12, 11, 14, 17, 16, 19, 22, 21, 24, 27, 26, 29, 30, 28]⟩,
  ⟨31, 30, 1, 6, 1, [[1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 17, 18], [19, 20, 21, 22], [23, 24, 25, 26], [27, 28, 29, 31, 30]], [31, 28, 26, 24, 22, 20, 18, 16, 14, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 32, 30, 33], [25, 22, 23, 20, 17, 14, 15, 12, 9, 6, 7, 4, 1, 0, 3, 5, 8, 11, 10, 13, 16, 19, 18, 21, 24, 27, 26, 29, 30, 28]⟩,
  ⟨31, 30, 2, 4, 2, [[1, 3, 2, 4], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14, 15], [16, 17, 20, 19, 18], [21, 22, 23], [24, 25, 26], [27, 28, 29, 31, 30]], [31, 28, 26, 23, 24, 21, 19, 16, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 15, 17, 18, 20, 22, 25, 27, 29, 32, 30, 33], [25, 23, 20, 21, 18, 15, 16, 13, 10, 7, 8, 5, 2, 1, 0, 3, 6, 9, 12, 11, 14, 17, 19, 22, 24, 27, 26, 29, 30, 28]⟩,
  ⟨31, 30, 3, 2, 3, [[1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 15, 14, 13], [16, 17, 20, 19, 18], [21, 22, 23], [24, 25, 26], [27, 28, 29, 31, 30]], [31, 28, 26, 23, 24, 21, 19, 16, 14, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 13, 15, 17, 18, 20, 22, 25, 27, 29, 32, 30, 33], [25, 23, 20, 21, 18, 15, 16, 13, 10, 11, 8, 5, 3, 0, 1, 4, 7, 6, 9, 12, 14, 17, 19, 22, 24, 27, 26, 29, 30, 28]⟩,
  ⟨31, 30, 4, 0, 4, [[1, 3, 2, 5, 4], [5, 6, 9, 8, 7], [10, 11, 14, 13, 12], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26], [27, 28, 29, 31, 30]], [31, 28, 26, 23, 24, 21, 19, 16, 14, 12, 11, 9, 7, 6, 4, 3, 5, 8, 10, 13, 15, 18, 17, 20, 22, 25, 27, 29, 32, 30, 33], [25, 23, 20, 21, 18, 16, 13, 11, 8, 6, 3, 0, 1, 2, 4, 7, 10, 9, 12, 15, 14, 17, 19, 22, 24, 27, 26, 29, 30, 28]⟩,
  ⟨31, 30, 4, 5, 0, [[1, 3, 2, 4], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27], [28, 29, 31, 30]], [31, 28, 26, 23, 21, 18, 19, 16, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 15, 17, 20, 22, 25, 24, 27, 29, 32, 30, 33], [26, 24, 21, 22, 19, 17, 14, 11, 12, 9, 6, 3, 0, 1, 2, 5, 8, 7, 10, 13, 16, 15, 18, 20, 23, 25, 28, 27, 30, 29]⟩,
  ⟨31, 30, 5, 3, 1, [[1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26], [27, 28, 29, 31, 30]], [31, 28, 26, 23, 24, 21, 19, 16, 14, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 15, 18, 17, 20, 22, 25, 27, 29, 32, 30, 33], [25, 23, 20, 21, 18, 16, 13, 10, 11, 8, 5, 3, 0, 1, 4, 7, 6, 9, 12, 15, 14, 17, 19, 22, 24, 27, 26, 29, 30, 28]⟩,
  ⟨31, 30, 6, 1, 2, [[1, 3, 2, 4], [4, 5, 8, 7, 6], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26], [27, 28, 29, 31, 30]], [31, 28, 26, 23, 24, 21, 19, 16, 14, 11, 12, 9, 7, 4, 3, 5, 6, 8, 10, 13, 15, 18, 17, 20, 22, 25, 27, 29, 32, 30, 33], [25, 23, 20, 21, 18, 16, 13, 11, 8, 9, 6, 3, 0, 1, 2, 5, 7, 10, 12, 15, 14, 17, 19, 22, 24, 27, 26, 29, 30, 28]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk4_valid : rowChunk4.all ShortRow.check = true := by rfl

def rowChunk5 : List ShortRow := [
  ⟨31, 30, 8, 2, 0, [[1, 3, 2, 4], [4, 5, 6], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27], [28, 29, 31, 30]], [31, 28, 26, 23, 21, 18, 19, 16, 14, 11, 9, 6, 7, 4, 3, 5, 8, 10, 13, 12, 15, 17, 20, 22, 25, 24, 27, 29, 32, 30, 33], [26, 24, 21, 22, 19, 17, 14, 12, 9, 10, 7, 5, 2, 1, 0, 3, 6, 8, 11, 13, 16, 15, 18, 20, 23, 25, 28, 27, 30, 29]⟩,
  ⟨31, 30, 9, 0, 1, [[1, 2, 3], [4, 5, 6], [7, 8, 9], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26], [27, 28, 29, 31, 30]], [31, 28, 26, 23, 24, 21, 19, 16, 14, 11, 12, 9, 6, 7, 4, 3, 5, 8, 10, 13, 15, 18, 17, 20, 22, 25, 27, 29, 32, 30, 33], [25, 23, 20, 21, 18, 16, 13, 11, 8, 6, 3, 0, 1, 4, 2, 5, 7, 10, 12, 15, 14, 17, 19, 22, 24, 27, 26, 29, 30, 28]⟩,
  ⟨31, 31, 0, 4, 3, [[1, 3, 2, 4], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 15, 16], [17, 18, 21, 20, 19], [22, 23, 26, 25, 24], [27, 28, 29, 31, 30]], [31, 28, 26, 24, 23, 21, 19, 18, 16, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 15, 17, 20, 22, 25, 27, 29, 32, 30, 33], [25, 23, 20, 18, 15, 12, 13, 10, 7, 4, 5, 2, 1, 0, 3, 6, 9, 8, 11, 14, 17, 16, 19, 22, 21, 24, 27, 26, 29, 30, 28]⟩,
  ⟨31, 31, 1, 2, 4, [[1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 16, 15, 14], [17, 18, 21, 20, 19], [22, 23, 26, 25, 24], [27, 28, 29, 31, 30]], [31, 28, 26, 24, 23, 21, 19, 18, 16, 14, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 15, 17, 20, 22, 25, 27, 29, 32, 30, 33], [25, 23, 20, 18, 15, 13, 10, 7, 8, 5, 2, 4, 1, 0, 3, 6, 9, 12, 11, 14, 17, 16, 19, 22, 21, 24, 27, 26, 29, 30, 28]⟩,
  ⟨31, 31, 1, 7, 0, [[1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14, 15], [16, 17, 18, 19], [20, 21, 22, 23], [24, 25, 26, 27], [28, 29, 31, 30]], [31, 28, 26, 24, 22, 20, 18, 16, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 32, 30, 33], [26, 23, 24, 21, 18, 15, 16, 13, 10, 7, 8, 5, 2, 4, 1, 0, 3, 6, 9, 12, 11, 14, 17, 20, 19, 22, 25, 28, 27, 30, 29]⟩,
  ⟨31, 31, 2, 0, 5, [[1, 3, 2, 5, 4], [6, 7, 10, 9, 8], [11, 12, 15, 14, 13], [16, 17, 20, 19, 18], [21, 22, 23], [24, 25, 26], [27, 28, 29, 31, 30]], [31, 28, 26, 23, 24, 21, 19, 16, 14, 11, 9, 6, 4, 3, 5, 7, 8, 10, 12, 13, 15, 17, 18, 20, 22, 25, 27, 29, 32, 30, 33], [25, 23, 20, 21, 18, 15, 16, 13, 10, 11, 8, 5, 6, 3, 0, 1, 2, 4, 7, 9, 12, 14, 17, 19, 22, 24, 27, 26, 29, 30, 28]⟩,
  ⟨31, 31, 2, 5, 1, [[1, 3, 2, 4], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 15, 16], [17, 18, 19, 20], [21, 22, 23], [24, 25, 26], [27, 28, 29, 31, 30]], [31, 28, 26, 23, 24, 21, 19, 17, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 25, 27, 29, 32, 30, 33], [25, 23, 20, 21, 18, 15, 12, 13, 10, 7, 4, 5, 2, 1, 0, 3, 6, 9, 8, 11, 14, 17, 16, 19, 22, 24, 27, 26, 29, 30, 28]⟩,
  ⟨31, 31, 3, 3, 2, [[1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14, 15], [16, 17, 20, 19, 18], [21, 22, 23], [24, 25, 26], [27, 28, 29, 31, 30]], [31, 28, 26, 23, 24, 21, 19, 16, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 15, 17, 18, 20, 22, 25, 27, 29, 32, 30, 33], [25, 23, 20, 21, 18, 15, 16, 13, 10, 7, 8, 5, 2, 4, 1, 0, 3, 6, 9, 12, 11, 14, 17, 19, 22, 24, 27, 26, 29, 30, 28]⟩,
  ⟨31, 31, 4, 1, 3, [[1, 3, 2, 4], [5, 6, 9, 8, 7], [10, 11, 14, 13, 12], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26], [27, 28, 29, 31, 30]], [31, 28, 26, 23, 24, 21, 19, 16, 14, 12, 11, 9, 7, 6, 4, 3, 5, 8, 10, 13, 15, 18, 17, 20, 22, 25, 27, 29, 32, 30, 33], [25, 23, 20, 21, 18, 16, 13, 11, 8, 6, 3, 0, 1, 2, 5, 4, 7, 10, 9, 12, 15, 14, 17, 19, 22, 24, 27, 26, 29, 30, 28]⟩,
  ⟨31, 31, 5, 4, 0, [[1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27], [28, 29, 31, 30]], [31, 28, 26, 23, 21, 18, 19, 16, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 15, 17, 20, 22, 25, 24, 27, 29, 32, 30, 33], [26, 24, 21, 22, 19, 17, 14, 11, 12, 9, 6, 3, 0, 1, 4, 2, 5, 8, 7, 10, 13, 16, 15, 18, 20, 23, 25, 28, 27, 30, 29]⟩,
  ⟨31, 31, 6, 2, 1, [[1, 3, 2, 4], [5, 6, 7, 8], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26], [27, 28, 29, 31, 30]], [31, 28, 26, 23, 24, 21, 19, 16, 14, 11, 12, 9, 7, 5, 3, 4, 6, 8, 10, 13, 15, 18, 17, 20, 22, 25, 27, 29, 32, 30, 33], [25, 23, 20, 21, 18, 16, 13, 11, 8, 9, 6, 3, 0, 1, 2, 5, 4, 7, 10, 12, 15, 14, 17, 19, 22, 24, 27, 26, 29, 30, 28]⟩,
  ⟨31, 31, 7, 0, 2, [[1, 2, 3], [4, 5, 8, 7, 6], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26], [27, 28, 29, 31, 30]], [31, 28, 26, 23, 24, 21, 19, 16, 14, 11, 12, 9, 7, 4, 3, 5, 6, 8, 10, 13, 15, 18, 17, 20, 22, 25, 27, 29, 32, 30, 33], [25, 23, 20, 21, 18, 16, 13, 11, 8, 9, 6, 3, 0, 1, 4, 2, 5, 7, 10, 12, 15, 14, 17, 19, 22, 24, 27, 26, 29, 30, 28]⟩,
  ⟨31, 31, 9, 1, 0, [[1, 2, 3], [4, 5, 6], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27], [28, 29, 31, 30]], [31, 28, 26, 23, 21, 18, 19, 16, 14, 11, 9, 6, 7, 4, 3, 5, 8, 10, 13, 12, 15, 17, 20, 22, 25, 24, 27, 29, 32, 30, 33], [26, 24, 21, 22, 19, 17, 14, 12, 9, 10, 7, 5, 2, 4, 1, 0, 3, 6, 8, 11, 13, 16, 15, 18, 20, 23, 25, 28, 27, 30, 29]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk5_valid : rowChunk5.all ShortRow.check = true := by rfl

def shortTable : List ShortRow := rowChunk0 ++ rowChunk1 ++ rowChunk2 ++ rowChunk3 ++ rowChunk4 ++ rowChunk5

theorem shortTable_valid :
    shortTable.all ShortRow.check = true := by
  simp [shortTable, List.all_append, rowChunk0_valid, rowChunk1_valid, rowChunk2_valid, rowChunk3_valid, rowChunk4_valid, rowChunk5_valid]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem shortTable_exact_keys :
    shortTable.map ShortRow.key = shortKeys 31 31 := by rfl

theorem short_gap_base {n k x y z : ℕ} (hlo : 31 ≤ n) (hhi : n ≤ 31)
    (hk : 6 ≤ k) (hle : k ≤ n) (hgap : n ≤ k + 5)
    (hwt : 3*x + 4*y + 5*z + k = 2*n) :
    ∃ r : ShortRow, r.key = (n,k,x,y,z) ∧ r.Valid := by
  have hm := mem_shortKeys hlo hhi hk hle hgap hwt
  rw [← shortTable_exact_keys] at hm
  rcases List.mem_map.mp hm with ⟨r, hr, hkey⟩
  exact ⟨r, hkey, ShortRow.ofCheck ((List.all_eq_true.mp shortTable_valid) r hr)⟩


end WidthThreeSplice.Base31_31

namespace WidthThreeSplice.Base32_32
def rowChunk0 : List ShortRow := [
  ⟨32, 27, 0, 3, 5, [[0, 1, 2, 3], [1, 3, 6, 5, 4], [6, 7, 8, 9], [9, 10, 11, 12], [13, 14, 17, 16, 15], [18, 19, 22, 21, 20], [23, 24, 27, 26, 25], [28, 29, 30, 32, 31]], [32, 29, 27, 25, 24, 22, 20, 19, 17, 15, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 16, 18, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 19, 16, 14, 11, 8, 5, 2, 4, 7, 10, 13, 12, 15, 18, 17, 20, 23, 22, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 27, 0, 8, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11, 12], [12, 13, 14, 15], [16, 17, 18, 19], [20, 21, 22, 23], [24, 25, 26, 27], [28, 29, 30, 32, 31]], [32, 29, 27, 25, 23, 21, 19, 17, 15, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 33, 31, 34], [26, 23, 24, 21, 18, 15, 16, 13, 10, 7, 4, 1, 3, 5, 8, 11, 14, 17, 20, 19, 22, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 27, 1, 1, 6, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 9, 8, 7], [9, 10, 13, 12, 11], [13, 14, 17, 16, 15], [18, 19, 22, 21, 20], [23, 24, 27, 26, 25], [28, 29, 30, 32, 31]], [32, 29, 27, 25, 24, 22, 20, 19, 17, 15, 14, 12, 9, 7, 6, 4, 3, 5, 8, 10, 11, 13, 16, 18, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 19, 16, 14, 11, 8, 6, 3, 1, 4, 7, 10, 12, 15, 18, 17, 20, 23, 22, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 27, 1, 6, 2, [[0, 1, 3], [1, 2, 3, 4], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 17, 18], [19, 20, 21, 22], [23, 24, 27, 26, 25], [28, 29, 30, 32, 31]], [32, 29, 27, 25, 24, 22, 20, 18, 16, 14, 12, 10, 8, 6, 3, 5, 4, 7, 9, 11, 13, 15, 17, 19, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 18, 19, 16, 13, 10, 11, 8, 5, 7, 6, 9, 12, 15, 14, 17, 20, 23, 22, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 27, 2, 4, 3, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11, 12], [12, 13, 16, 15, 14], [17, 18, 21, 20, 19], [22, 23, 24], [25, 26, 27], [28, 29, 30, 32, 31]], [32, 29, 27, 24, 25, 22, 20, 17, 15, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 14, 16, 18, 19, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 22, 19, 16, 17, 14, 11, 8, 5, 3, 1, 4, 7, 10, 13, 15, 18, 20, 23, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 27, 3, 2, 4, [[0, 1, 3], [1, 2, 3, 4], [2, 4, 6, 5], [7, 8, 11, 10, 9], [12, 13, 16, 15, 14], [17, 18, 21, 20, 19], [22, 23, 24], [25, 26, 27], [28, 29, 30, 32, 31]], [32, 29, 27, 24, 25, 22, 20, 17, 15, 12, 10, 7, 4, 5, 3, 6, 8, 9, 11, 13, 14, 16, 18, 19, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 22, 19, 16, 17, 14, 11, 12, 9, 6, 7, 5, 8, 10, 13, 15, 18, 20, 23, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 27, 3, 7, 0, [[0, 1, 3], [1, 2, 3, 4], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 17, 18], [19, 20, 21, 22], [23, 24, 25], [26, 27, 28], [29, 30, 32, 31]], [32, 29, 27, 24, 22, 20, 18, 16, 14, 12, 10, 8, 6, 3, 5, 4, 7, 9, 11, 13, 15, 17, 19, 21, 23, 26, 25, 28, 30, 33, 31, 34], [27, 25, 22, 23, 20, 17, 14, 15, 12, 9, 6, 7, 5, 8, 11, 10, 13, 16, 19, 18, 21, 24, 26, 29, 28, 31, 30]⟩,
  ⟨32, 27, 4, 0, 5, [[0, 1, 4, 2, 3], [1, 2, 5, 6, 3], [6, 7, 10, 9, 8], [11, 12, 15, 14, 13], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27], [28, 29, 30, 32, 31]], [32, 29, 27, 24, 25, 22, 20, 17, 15, 13, 12, 10, 8, 7, 5, 3, 4, 6, 9, 11, 14, 16, 19, 18, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 22, 19, 17, 14, 12, 9, 7, 4, 5, 8, 11, 10, 13, 16, 15, 18, 20, 23, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 27, 4, 5, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11, 12], [12, 13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27], [28, 29, 30, 32, 31]], [32, 29, 27, 24, 25, 22, 20, 17, 15, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 14, 16, 19, 18, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 22, 19, 17, 14, 11, 8, 5, 3, 1, 4, 7, 10, 13, 16, 15, 18, 20, 23, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 27, 5, 3, 2, [[0, 1, 3], [1, 2, 3, 4], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 15, 14, 13], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27], [28, 29, 30, 32, 31]], [32, 29, 27, 24, 25, 22, 20, 17, 15, 13, 12, 10, 8, 6, 3, 5, 4, 7, 9, 11, 14, 16, 19, 18, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 22, 19, 17, 14, 12, 9, 6, 7, 5, 8, 11, 10, 13, 16, 15, 18, 20, 23, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 27, 6, 1, 3, [[0, 1, 2, 3], [1, 3, 6, 5, 4], [6, 7, 10, 9, 8], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27], [28, 29, 30, 32, 31]], [32, 29, 27, 24, 25, 22, 20, 17, 15, 12, 13, 10, 8, 7, 5, 3, 4, 6, 9, 11, 14, 16, 19, 18, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 22, 19, 17, 14, 12, 9, 7, 4, 2, 5, 8, 11, 13, 16, 15, 18, 20, 23, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 27, 7, 4, 0, [[0, 1, 3], [1, 2, 3, 4], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25], [26, 27, 28], [29, 30, 32, 31]], [32, 29, 27, 24, 22, 19, 20, 17, 15, 12, 10, 8, 6, 3, 5, 4, 7, 9, 11, 14, 13, 16, 18, 21, 23, 26, 25, 28, 30, 33, 31, 34], [27, 25, 22, 23, 20, 18, 15, 13, 10, 11, 8, 5, 7, 6, 9, 12, 14, 17, 16, 19, 21, 24, 26, 29, 28, 31, 30]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk0_valid : rowChunk0.all ShortRow.check = true := by rfl

def rowChunk1 : List ShortRow := [
  ⟨32, 27, 8, 2, 1, [[0, 1, 3], [1, 2, 4], [2, 3, 6, 5], [6, 7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27], [28, 29, 30, 32, 31]], [32, 29, 27, 24, 25, 22, 20, 17, 15, 12, 13, 10, 8, 6, 4, 3, 5, 7, 9, 11, 14, 16, 19, 18, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 22, 19, 17, 14, 12, 9, 10, 7, 4, 5, 8, 11, 13, 16, 15, 18, 20, 23, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 27, 9, 0, 2, [[0, 1, 3], [1, 2, 4], [2, 3, 5], [6, 7, 10, 9, 8], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27], [28, 29, 30, 32, 31]], [32, 29, 27, 24, 25, 22, 20, 17, 15, 12, 13, 10, 8, 7, 5, 4, 3, 6, 9, 11, 14, 16, 19, 18, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 22, 19, 17, 14, 12, 9, 7, 4, 6, 5, 8, 11, 13, 16, 15, 18, 20, 23, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 27, 11, 1, 0, [[0, 1, 3], [1, 2, 4], [2, 3, 5], [6, 7, 8], [9, 10, 11], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25], [26, 27, 28], [29, 30, 32, 31]], [32, 29, 27, 24, 22, 19, 20, 17, 15, 12, 10, 7, 5, 4, 3, 6, 9, 8, 11, 14, 13, 16, 18, 21, 23, 26, 25, 28, 30, 33, 31, 34], [27, 25, 22, 23, 20, 18, 15, 13, 10, 8, 5, 6, 4, 7, 9, 12, 14, 17, 16, 19, 21, 24, 26, 29, 28, 31, 30]⟩,
  ⟨32, 28, 0, 4, 4, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11, 12], [13, 14, 17, 16, 15], [18, 19, 22, 21, 20], [23, 24, 27, 26, 25], [28, 29, 30, 32, 31]], [32, 29, 27, 25, 24, 22, 20, 19, 17, 15, 14, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 16, 18, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 19, 16, 14, 11, 8, 5, 3, 1, 4, 7, 10, 13, 12, 15, 18, 17, 20, 23, 22, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 28, 0, 9, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11, 12], [13, 14, 15, 16], [17, 18, 19, 20], [21, 22, 23, 24], [25, 26, 27, 28], [29, 30, 32, 31]], [32, 29, 27, 25, 23, 21, 19, 17, 15, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 33, 31, 34], [27, 24, 25, 22, 19, 16, 17, 14, 11, 8, 5, 3, 1, 4, 7, 10, 13, 12, 15, 18, 21, 20, 23, 26, 29, 28, 31, 30]⟩,
  ⟨32, 28, 1, 2, 5, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [8, 9, 12, 11, 10], [13, 14, 17, 16, 15], [18, 19, 22, 21, 20], [23, 24, 27, 26, 25], [28, 29, 30, 32, 31]], [32, 29, 27, 25, 24, 22, 20, 19, 17, 15, 14, 12, 10, 9, 7, 5, 3, 4, 6, 8, 11, 13, 16, 18, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 19, 16, 14, 11, 9, 6, 3, 1, 4, 7, 10, 13, 12, 15, 18, 17, 20, 23, 22, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 28, 1, 7, 1, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [8, 9, 10, 11], [12, 13, 14, 15], [16, 17, 18, 19], [20, 21, 22, 23], [24, 25, 26, 27], [28, 29, 30, 32, 31]], [32, 29, 27, 25, 23, 21, 19, 17, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 33, 31, 34], [26, 23, 24, 21, 18, 15, 16, 13, 10, 7, 4, 1, 3, 6, 9, 12, 11, 14, 17, 20, 19, 22, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 28, 2, 0, 6, [[0, 1, 4, 2, 3], [1, 2, 5, 6, 3], [7, 8, 11, 10, 9], [12, 13, 16, 15, 14], [17, 18, 21, 20, 19], [22, 23, 24], [25, 26, 27], [28, 29, 30, 32, 31]], [32, 29, 27, 24, 25, 22, 20, 17, 15, 12, 10, 7, 5, 3, 4, 6, 8, 9, 11, 13, 14, 16, 18, 19, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 22, 19, 16, 17, 14, 11, 12, 9, 6, 7, 4, 5, 8, 10, 13, 15, 18, 20, 23, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 28, 2, 5, 2, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11, 12], [13, 14, 15, 16], [17, 18, 21, 20, 19], [22, 23, 24], [25, 26, 27], [28, 29, 30, 32, 31]], [32, 29, 27, 24, 25, 22, 20, 17, 15, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 14, 16, 18, 19, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 22, 19, 16, 17, 14, 11, 8, 5, 3, 1, 4, 7, 10, 13, 12, 15, 18, 20, 23, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 28, 3, 3, 3, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [8, 9, 10, 11], [12, 13, 16, 15, 14], [17, 18, 21, 20, 19], [22, 23, 24], [25, 26, 27], [28, 29, 30, 32, 31]], [32, 29, 27, 24, 25, 22, 20, 17, 15, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 14, 16, 18, 19, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 22, 19, 16, 17, 14, 11, 12, 9, 6, 3, 1, 4, 7, 10, 13, 15, 18, 20, 23, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 28, 4, 1, 4, [[0, 1, 2, 3], [1, 3, 6, 5, 4], [6, 7, 10, 9, 8], [11, 12, 15, 14, 13], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27], [28, 29, 30, 32, 31]], [32, 29, 27, 24, 25, 22, 20, 17, 15, 13, 12, 10, 8, 7, 5, 3, 4, 6, 9, 11, 14, 16, 19, 18, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 22, 19, 17, 14, 12, 9, 7, 4, 2, 5, 8, 11, 10, 13, 16, 15, 18, 20, 23, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 28, 4, 6, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [9, 10, 11, 12], [13, 14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25], [26, 27, 28], [29, 30, 32, 31]], [32, 29, 27, 24, 22, 19, 20, 17, 15, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 14, 16, 18, 21, 23, 26, 25, 28, 30, 33, 31, 34], [27, 25, 22, 23, 20, 18, 15, 12, 13, 10, 7, 4, 1, 3, 5, 8, 11, 14, 17, 16, 19, 21, 24, 26, 29, 28, 31, 30]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk1_valid : rowChunk1.all ShortRow.check = true := by rfl

def rowChunk2 : List ShortRow := [
  ⟨32, 28, 5, 4, 1, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [8, 9, 10, 11], [12, 13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27], [28, 29, 30, 32, 31]], [32, 29, 27, 24, 25, 22, 20, 17, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 16, 19, 18, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 22, 19, 17, 14, 11, 12, 9, 6, 3, 1, 4, 7, 10, 13, 16, 15, 18, 20, 23, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 28, 6, 2, 2, [[0, 1, 2, 3], [1, 3, 6, 5, 4], [6, 7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27], [28, 29, 30, 32, 31]], [32, 29, 27, 24, 25, 22, 20, 17, 15, 12, 13, 10, 8, 6, 4, 3, 5, 7, 9, 11, 14, 16, 19, 18, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 22, 19, 17, 14, 12, 9, 10, 7, 4, 2, 5, 8, 11, 13, 16, 15, 18, 20, 23, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 28, 7, 0, 3, [[0, 1, 3], [2, 3, 6, 5, 4], [6, 7, 10, 9, 8], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27], [28, 29, 30, 32, 31]], [32, 29, 27, 24, 25, 22, 20, 17, 15, 12, 13, 10, 8, 7, 5, 3, 4, 6, 9, 11, 14, 16, 19, 18, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 22, 19, 17, 14, 12, 9, 7, 4, 1, 2, 5, 8, 11, 13, 16, 15, 18, 20, 23, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 28, 8, 3, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8], [9, 10, 11], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25], [26, 27, 28], [29, 30, 32, 31]], [32, 29, 27, 24, 22, 19, 20, 17, 15, 12, 10, 7, 5, 4, 3, 6, 9, 8, 11, 14, 13, 16, 18, 21, 23, 26, 25, 28, 30, 33, 31, 34], [27, 25, 22, 23, 20, 18, 15, 13, 10, 8, 5, 3, 1, 4, 7, 9, 12, 14, 17, 16, 19, 21, 24, 26, 29, 28, 31, 30]⟩,
  ⟨32, 28, 9, 1, 1, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7], [8, 9, 10], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27], [28, 29, 30, 32, 31]], [32, 29, 27, 24, 25, 22, 20, 17, 15, 12, 13, 10, 7, 8, 5, 3, 4, 6, 9, 11, 14, 16, 19, 18, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 22, 19, 17, 14, 12, 9, 7, 4, 1, 3, 6, 8, 11, 13, 16, 15, 18, 20, 23, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 28, 12, 0, 0, [[0, 1, 3], [1, 2, 4], [2, 3, 5], [6, 7, 8], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26], [27, 28, 29], [30, 31, 32]], [32, 29, 26, 27, 24, 22, 19, 17, 14, 15, 12, 10, 7, 5, 4, 3, 6, 9, 8, 11, 13, 16, 18, 21, 20, 23, 25, 28, 30, 33, 31, 34], [28, 26, 23, 24, 21, 19, 16, 14, 11, 12, 9, 7, 4, 6, 5, 8, 10, 13, 15, 18, 17, 20, 22, 25, 27, 30, 29, 31]⟩,
  ⟨32, 29, 0, 0, 7, [[0, 1, 4, 2, 3], [4, 5, 8, 7, 6], [8, 9, 12, 11, 10], [13, 14, 17, 16, 15], [18, 19, 22, 21, 20], [23, 24, 27, 26, 25], [28, 29, 30, 32, 31]], [32, 29, 27, 25, 24, 22, 20, 19, 17, 15, 14, 12, 10, 9, 7, 4, 3, 5, 6, 8, 11, 13, 16, 18, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 19, 16, 14, 11, 9, 6, 3, 1, 2, 5, 7, 10, 13, 12, 15, 18, 17, 20, 23, 22, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 29, 0, 5, 3, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [10, 11, 12, 13], [14, 15, 16, 17], [18, 19, 22, 21, 20], [23, 24, 27, 26, 25], [28, 29, 30, 32, 31]], [32, 29, 27, 25, 24, 22, 20, 19, 17, 15, 13, 11, 9, 7, 5, 4, 3, 6, 8, 10, 12, 14, 16, 18, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 19, 16, 13, 14, 11, 8, 5, 3, 1, 4, 7, 10, 9, 12, 15, 18, 17, 20, 23, 22, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 29, 1, 3, 4, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 17, 16, 15], [18, 19, 22, 21, 20], [23, 24, 27, 26, 25], [28, 29, 30, 32, 31]], [32, 29, 27, 25, 24, 22, 20, 19, 17, 15, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 16, 18, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 19, 16, 14, 11, 8, 9, 6, 3, 1, 4, 7, 10, 13, 12, 15, 18, 17, 20, 23, 22, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 29, 1, 8, 0, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 15, 16], [17, 18, 19, 20], [21, 22, 23, 24], [25, 26, 27, 28], [29, 30, 32, 31]], [32, 29, 27, 25, 23, 21, 19, 17, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 33, 31, 34], [27, 24, 25, 22, 19, 16, 17, 14, 11, 8, 9, 6, 3, 1, 4, 7, 10, 13, 12, 15, 18, 21, 20, 23, 26, 29, 28, 31, 30]⟩,
  ⟨32, 29, 2, 1, 5, [[0, 1, 2, 3], [1, 3, 5, 6, 4], [7, 8, 11, 10, 9], [12, 13, 16, 15, 14], [17, 18, 21, 20, 19], [22, 23, 24], [25, 26, 27], [28, 29, 30, 32, 31]], [32, 29, 27, 24, 25, 22, 20, 17, 15, 12, 10, 7, 5, 4, 3, 6, 8, 9, 11, 13, 14, 16, 18, 19, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 22, 19, 16, 17, 14, 11, 12, 9, 6, 7, 4, 2, 5, 8, 10, 13, 15, 18, 20, 23, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 29, 2, 6, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [10, 11, 12, 13], [14, 15, 16, 17], [18, 19, 20, 21], [22, 23, 24], [25, 26, 27], [28, 29, 30, 32, 31]], [32, 29, 27, 24, 25, 22, 20, 18, 16, 14, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 22, 19, 16, 13, 14, 11, 8, 5, 3, 1, 4, 7, 10, 9, 12, 15, 18, 17, 20, 23, 25, 28, 27, 30, 31, 29]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk2_valid : rowChunk2.all ShortRow.check = true := by rfl

def rowChunk3 : List ShortRow := [
  ⟨32, 29, 3, 4, 2, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 15, 16], [17, 18, 21, 20, 19], [22, 23, 24], [25, 26, 27], [28, 29, 30, 32, 31]], [32, 29, 27, 24, 25, 22, 20, 17, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 16, 18, 19, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 22, 19, 16, 17, 14, 11, 8, 9, 6, 3, 1, 4, 7, 10, 13, 12, 15, 18, 20, 23, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 29, 4, 2, 3, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 10, 9, 8], [11, 12, 15, 14, 13], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27], [28, 29, 30, 32, 31]], [32, 29, 27, 24, 25, 22, 20, 17, 15, 13, 12, 10, 8, 7, 5, 4, 3, 6, 9, 11, 14, 16, 19, 18, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 22, 19, 17, 14, 12, 9, 7, 4, 1, 3, 5, 8, 11, 10, 13, 16, 15, 18, 20, 23, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 29, 5, 0, 4, [[0, 1, 3], [2, 3, 6, 5, 4], [6, 7, 10, 9, 8], [11, 12, 15, 14, 13], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27], [28, 29, 30, 32, 31]], [32, 29, 27, 24, 25, 22, 20, 17, 15, 13, 12, 10, 8, 7, 5, 3, 4, 6, 9, 11, 14, 16, 19, 18, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 22, 19, 17, 14, 12, 9, 7, 4, 1, 2, 5, 8, 11, 10, 13, 16, 15, 18, 20, 23, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 29, 5, 5, 0, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25], [26, 27, 28], [29, 30, 32, 31]], [32, 29, 27, 24, 22, 19, 20, 17, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 16, 18, 21, 23, 26, 25, 28, 30, 33, 31, 34], [27, 25, 22, 23, 20, 18, 15, 12, 13, 10, 7, 4, 1, 3, 6, 9, 8, 11, 14, 17, 16, 19, 21, 24, 26, 29, 28, 31, 30]⟩,
  ⟨32, 29, 6, 3, 1, [[0, 1, 2, 3], [2, 4, 6, 5], [6, 7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27], [28, 29, 30, 32, 31]], [32, 29, 27, 24, 25, 22, 20, 17, 15, 12, 13, 10, 8, 6, 3, 4, 5, 7, 9, 11, 14, 16, 19, 18, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 22, 19, 17, 14, 12, 9, 10, 7, 4, 1, 3, 5, 8, 11, 13, 16, 15, 18, 20, 23, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 29, 7, 1, 2, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 9, 8, 7], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27], [28, 29, 30, 32, 31]], [32, 29, 27, 24, 25, 22, 20, 17, 15, 12, 13, 10, 8, 5, 3, 4, 6, 7, 9, 11, 14, 16, 19, 18, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 22, 19, 17, 14, 12, 9, 10, 7, 4, 1, 3, 6, 8, 11, 13, 16, 15, 18, 20, 23, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 29, 9, 2, 0, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 7], [8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25], [26, 27, 28], [29, 30, 32, 31]], [32, 29, 27, 24, 22, 19, 20, 17, 15, 12, 10, 7, 8, 5, 3, 4, 6, 9, 11, 14, 13, 16, 18, 21, 23, 26, 25, 28, 30, 33, 31, 34], [27, 25, 22, 23, 20, 18, 15, 13, 10, 11, 8, 6, 3, 1, 4, 7, 9, 12, 14, 17, 16, 19, 21, 24, 26, 29, 28, 31, 30]⟩,
  ⟨32, 29, 10, 0, 1, [[0, 1, 3], [1, 2, 4], [4, 5, 6], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27], [28, 29, 30, 32, 31]], [32, 29, 27, 24, 25, 22, 20, 17, 15, 12, 13, 10, 8, 5, 3, 4, 7, 6, 9, 11, 14, 16, 19, 18, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 22, 19, 17, 14, 12, 9, 10, 7, 5, 2, 3, 6, 8, 11, 13, 16, 15, 18, 20, 23, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 30, 0, 1, 6, [[1, 3, 2, 4], [4, 5, 8, 7, 6], [8, 9, 12, 11, 10], [13, 14, 17, 16, 15], [18, 19, 22, 21, 20], [23, 24, 27, 26, 25], [28, 29, 30, 32, 31]], [32, 29, 27, 25, 24, 22, 20, 19, 17, 15, 14, 12, 10, 9, 7, 4, 3, 5, 6, 8, 11, 13, 16, 18, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 19, 16, 14, 11, 9, 6, 3, 0, 1, 2, 5, 7, 10, 13, 12, 15, 18, 17, 20, 23, 22, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 30, 0, 6, 2, [[0, 1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 17, 18], [19, 20, 21, 22], [23, 24, 27, 26, 25], [28, 29, 30, 32, 31]], [32, 29, 27, 25, 24, 22, 20, 18, 16, 14, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 18, 19, 16, 13, 10, 11, 8, 5, 3, 1, 4, 7, 6, 9, 12, 15, 14, 17, 20, 23, 22, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 30, 1, 4, 3, [[0, 1, 2, 3], [2, 4, 5], [6, 7, 8, 9], [10, 11, 12, 13], [14, 15, 16, 17], [18, 19, 22, 21, 20], [23, 24, 27, 26, 25], [28, 29, 30, 32, 31]], [32, 29, 27, 25, 24, 22, 20, 19, 17, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 16, 18, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 19, 16, 13, 14, 11, 8, 5, 6, 3, 1, 4, 7, 10, 9, 12, 15, 18, 17, 20, 23, 22, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 30, 2, 2, 4, [[0, 1, 2, 3], [2, 4, 6, 5], [7, 8, 11, 10, 9], [12, 13, 16, 15, 14], [17, 18, 21, 20, 19], [22, 23, 24], [25, 26, 27], [28, 29, 30, 32, 31]], [32, 29, 27, 24, 25, 22, 20, 17, 15, 12, 10, 7, 5, 4, 3, 6, 8, 9, 11, 13, 14, 16, 18, 19, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 22, 19, 16, 17, 14, 11, 12, 9, 6, 7, 4, 1, 3, 5, 8, 10, 13, 15, 18, 20, 23, 25, 28, 27, 30, 31, 29]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk3_valid : rowChunk3.all ShortRow.check = true := by rfl

def rowChunk4 : List ShortRow := [
  ⟨32, 30, 2, 7, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 17, 18], [19, 20, 21, 22], [23, 24, 25], [26, 27, 28], [29, 30, 32, 31]], [32, 29, 27, 24, 22, 20, 18, 16, 14, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 26, 25, 28, 30, 33, 31, 34], [27, 25, 22, 23, 20, 17, 14, 15, 12, 9, 6, 7, 4, 1, 3, 5, 8, 11, 10, 13, 16, 19, 18, 21, 24, 26, 29, 28, 31, 30]⟩,
  ⟨32, 30, 3, 0, 5, [[0, 1, 3], [2, 3, 5, 6, 4], [7, 8, 11, 10, 9], [12, 13, 16, 15, 14], [17, 18, 21, 20, 19], [22, 23, 24], [25, 26, 27], [28, 29, 30, 32, 31]], [32, 29, 27, 24, 25, 22, 20, 17, 15, 12, 10, 7, 5, 4, 3, 6, 8, 9, 11, 13, 14, 16, 18, 19, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 22, 19, 16, 17, 14, 11, 12, 9, 6, 7, 4, 1, 2, 5, 8, 10, 13, 15, 18, 20, 23, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 30, 3, 5, 1, [[0, 1, 2, 3], [2, 4, 5], [6, 7, 8, 9], [10, 11, 12, 13], [14, 15, 16, 17], [18, 19, 20, 21], [22, 23, 24], [25, 26, 27], [28, 29, 30, 32, 31]], [32, 29, 27, 24, 25, 22, 20, 18, 16, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 22, 19, 16, 13, 14, 11, 8, 5, 6, 3, 1, 4, 7, 10, 9, 12, 15, 18, 17, 20, 23, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 30, 4, 3, 2, [[0, 1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 15, 14, 13], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27], [28, 29, 30, 32, 31]], [32, 29, 27, 24, 25, 22, 20, 17, 15, 13, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 14, 16, 19, 18, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 22, 19, 17, 14, 12, 9, 6, 7, 4, 1, 3, 5, 8, 11, 10, 13, 16, 15, 18, 20, 23, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 30, 5, 1, 3, [[0, 1, 2, 3], [2, 4, 5], [6, 7, 10, 9, 8], [11, 12, 15, 14, 13], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27], [28, 29, 30, 32, 31]], [32, 29, 27, 24, 25, 22, 20, 17, 15, 13, 12, 10, 8, 7, 5, 3, 4, 6, 9, 11, 14, 16, 19, 18, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 22, 19, 17, 14, 12, 9, 7, 4, 1, 3, 6, 5, 8, 11, 10, 13, 16, 15, 18, 20, 23, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 30, 6, 4, 0, [[0, 1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25], [26, 27, 28], [29, 30, 32, 31]], [32, 29, 27, 24, 22, 19, 20, 17, 15, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 14, 13, 16, 18, 21, 23, 26, 25, 28, 30, 33, 31, 34], [27, 25, 22, 23, 20, 18, 15, 13, 10, 11, 8, 5, 3, 1, 4, 7, 6, 9, 12, 14, 17, 16, 19, 21, 24, 26, 29, 28, 31, 30]⟩,
  ⟨32, 30, 7, 2, 1, [[0, 1, 2, 3], [2, 4, 5], [6, 7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27], [28, 29, 30, 32, 31]], [32, 29, 27, 24, 25, 22, 20, 17, 15, 12, 13, 10, 8, 6, 4, 3, 5, 7, 9, 11, 14, 16, 19, 18, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 22, 19, 17, 14, 12, 9, 10, 7, 4, 1, 3, 6, 5, 8, 11, 13, 16, 15, 18, 20, 23, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 30, 8, 0, 2, [[0, 1, 4, 2, 3], [4, 5, 6], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27], [28, 29, 30, 32, 31]], [32, 29, 27, 24, 25, 22, 20, 17, 15, 12, 13, 10, 8, 5, 3, 4, 7, 6, 9, 11, 14, 16, 19, 18, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 22, 19, 17, 14, 12, 9, 10, 7, 5, 2, 1, 3, 6, 8, 11, 13, 16, 15, 18, 20, 23, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 30, 10, 1, 0, [[1, 2, 3], [2, 4, 5], [5, 6, 7], [8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25], [26, 27, 28], [29, 30, 32, 31]], [32, 29, 27, 24, 22, 19, 20, 17, 15, 12, 10, 7, 8, 5, 3, 4, 6, 9, 11, 14, 13, 16, 18, 21, 23, 26, 25, 28, 30, 33, 31, 34], [27, 25, 22, 23, 20, 18, 15, 13, 10, 11, 8, 6, 3, 0, 1, 4, 7, 9, 12, 14, 17, 16, 19, 21, 24, 26, 29, 28, 31, 30]⟩,
  ⟨32, 31, 0, 2, 5, [[1, 3, 2, 4], [4, 5, 6, 7], [8, 9, 12, 11, 10], [13, 14, 17, 16, 15], [18, 19, 22, 21, 20], [23, 24, 27, 26, 25], [28, 29, 30, 32, 31]], [32, 29, 27, 25, 24, 22, 20, 19, 17, 15, 14, 12, 10, 9, 7, 5, 3, 4, 6, 8, 11, 13, 16, 18, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 19, 16, 14, 11, 9, 6, 3, 0, 1, 2, 5, 8, 7, 10, 13, 12, 15, 18, 17, 20, 23, 22, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 31, 0, 7, 1, [[1, 3, 2, 4], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14, 15], [16, 17, 18, 19], [20, 21, 22, 23], [24, 25, 26, 27], [28, 29, 30, 32, 31]], [32, 29, 27, 25, 23, 21, 19, 17, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 33, 31, 34], [26, 23, 24, 21, 18, 15, 16, 13, 10, 7, 8, 5, 2, 1, 0, 3, 6, 9, 12, 11, 14, 17, 20, 19, 22, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 31, 1, 0, 6, [[1, 2, 3], [4, 5, 8, 7, 6], [8, 9, 12, 11, 10], [13, 14, 17, 16, 15], [18, 19, 22, 21, 20], [23, 24, 27, 26, 25], [28, 29, 30, 32, 31]], [32, 29, 27, 25, 24, 22, 20, 19, 17, 15, 14, 12, 10, 9, 7, 4, 3, 5, 6, 8, 11, 13, 16, 18, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 19, 16, 14, 11, 9, 6, 3, 0, 1, 4, 2, 5, 7, 10, 13, 12, 15, 18, 17, 20, 23, 22, 25, 28, 27, 30, 31, 29]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk4_valid : rowChunk4.all ShortRow.check = true := by rfl

def rowChunk5 : List ShortRow := [
  ⟨32, 31, 1, 5, 2, [[1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 17, 18], [19, 20, 21, 22], [23, 24, 27, 26, 25], [28, 29, 30, 32, 31]], [32, 29, 27, 25, 24, 22, 20, 18, 16, 14, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 18, 19, 16, 13, 10, 11, 8, 5, 3, 0, 1, 4, 7, 6, 9, 12, 15, 14, 17, 20, 23, 22, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 31, 2, 3, 3, [[1, 3, 2, 4], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 16, 15, 14], [17, 18, 21, 20, 19], [22, 23, 24], [25, 26, 27], [28, 29, 30, 32, 31]], [32, 29, 27, 24, 25, 22, 20, 17, 15, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 14, 16, 18, 19, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 22, 19, 16, 17, 14, 11, 12, 9, 6, 3, 0, 1, 2, 5, 8, 7, 10, 13, 15, 18, 20, 23, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 31, 3, 1, 4, [[1, 2, 3], [2, 4, 6, 5], [7, 8, 11, 10, 9], [12, 13, 16, 15, 14], [17, 18, 21, 20, 19], [22, 23, 24], [25, 26, 27], [28, 29, 30, 32, 31]], [32, 29, 27, 24, 25, 22, 20, 17, 15, 12, 10, 7, 5, 4, 3, 6, 8, 9, 11, 13, 14, 16, 18, 19, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 22, 19, 16, 17, 14, 11, 12, 9, 6, 7, 4, 1, 0, 3, 5, 8, 10, 13, 15, 18, 20, 23, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 31, 3, 6, 0, [[1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 17, 18], [19, 20, 21, 22], [23, 24, 25], [26, 27, 28], [29, 30, 32, 31]], [32, 29, 27, 24, 22, 20, 18, 16, 14, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 26, 25, 28, 30, 33, 31, 34], [27, 25, 22, 23, 20, 17, 14, 15, 12, 9, 6, 7, 4, 1, 0, 3, 5, 8, 11, 10, 13, 16, 19, 18, 21, 24, 26, 29, 28, 31, 30]⟩,
  ⟨32, 31, 4, 4, 1, [[1, 3, 2, 4], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27], [28, 29, 30, 32, 31]], [32, 29, 27, 24, 25, 22, 20, 17, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 16, 19, 18, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 22, 19, 17, 14, 11, 12, 9, 6, 3, 0, 1, 2, 5, 8, 7, 10, 13, 16, 15, 18, 20, 23, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 31, 5, 2, 2, [[1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 15, 14, 13], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27], [28, 29, 30, 32, 31]], [32, 29, 27, 24, 25, 22, 20, 17, 15, 13, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 14, 16, 19, 18, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 22, 19, 17, 14, 12, 9, 6, 7, 4, 1, 0, 3, 5, 8, 11, 10, 13, 16, 15, 18, 20, 23, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 31, 6, 0, 3, [[1, 3, 2, 5, 4], [5, 6, 9, 8, 7], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27], [28, 29, 30, 32, 31]], [32, 29, 27, 24, 25, 22, 20, 17, 15, 12, 13, 10, 8, 5, 3, 4, 6, 7, 9, 11, 14, 16, 19, 18, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 22, 19, 17, 14, 12, 9, 10, 7, 4, 2, 1, 0, 3, 6, 8, 11, 13, 16, 15, 18, 20, 23, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 31, 7, 3, 0, [[1, 2, 3], [2, 4, 6, 5], [7, 8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25], [26, 27, 28], [29, 30, 32, 31]], [32, 29, 27, 24, 22, 19, 20, 17, 15, 12, 10, 8, 6, 3, 4, 5, 7, 9, 11, 14, 13, 16, 18, 21, 23, 26, 25, 28, 30, 33, 31, 34], [27, 25, 22, 23, 20, 18, 15, 13, 10, 11, 8, 5, 3, 0, 1, 4, 7, 6, 9, 12, 14, 17, 16, 19, 21, 24, 26, 29, 28, 31, 30]⟩,
  ⟨32, 31, 8, 1, 1, [[1, 3, 2, 4], [4, 5, 6], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27], [28, 29, 30, 32, 31]], [32, 29, 27, 24, 25, 22, 20, 17, 15, 12, 13, 10, 8, 5, 3, 4, 7, 6, 9, 11, 14, 16, 19, 18, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 22, 19, 17, 14, 12, 9, 10, 7, 5, 2, 1, 0, 3, 6, 8, 11, 13, 16, 15, 18, 20, 23, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 31, 11, 0, 0, [[1, 2, 3], [2, 4, 5], [6, 7, 8], [9, 10, 11], [12, 13, 14], [15, 16, 17], [18, 19, 20], [21, 22, 23], [24, 25, 26], [27, 28, 29], [30, 31, 32]], [32, 29, 26, 27, 24, 22, 19, 17, 14, 15, 12, 10, 7, 5, 3, 4, 6, 9, 8, 11, 13, 16, 18, 21, 20, 23, 25, 28, 30, 33, 31, 34], [28, 26, 23, 24, 21, 19, 16, 14, 11, 12, 9, 7, 4, 1, 0, 3, 6, 5, 8, 10, 13, 15, 18, 17, 20, 22, 25, 27, 30, 29, 31]⟩,
  ⟨32, 32, 0, 3, 4, [[1, 3, 2, 4], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 17, 16, 15], [18, 19, 22, 21, 20], [23, 24, 27, 26, 25], [28, 29, 30, 32, 31]], [32, 29, 27, 25, 24, 22, 20, 19, 17, 15, 14, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 16, 18, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 19, 16, 14, 11, 8, 9, 6, 3, 0, 1, 2, 5, 4, 7, 10, 13, 12, 15, 18, 17, 20, 23, 22, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 32, 0, 8, 0, [[1, 3, 2, 4], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 15, 16], [17, 18, 19, 20], [21, 22, 23, 24], [25, 26, 27, 28], [29, 30, 32, 31]], [32, 29, 27, 25, 23, 21, 19, 17, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 33, 31, 34], [27, 24, 25, 22, 19, 16, 17, 14, 11, 8, 9, 6, 3, 0, 1, 2, 5, 4, 7, 10, 13, 12, 15, 18, 21, 20, 23, 26, 29, 28, 31, 30]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk5_valid : rowChunk5.all ShortRow.check = true := by rfl

def rowChunk6 : List ShortRow := [
  ⟨32, 32, 1, 1, 5, [[1, 2, 3], [4, 5, 6, 7], [8, 9, 12, 11, 10], [13, 14, 17, 16, 15], [18, 19, 22, 21, 20], [23, 24, 27, 26, 25], [28, 29, 30, 32, 31]], [32, 29, 27, 25, 24, 22, 20, 19, 17, 15, 14, 12, 10, 9, 7, 5, 3, 4, 6, 8, 11, 13, 16, 18, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 19, 16, 14, 11, 9, 6, 3, 0, 1, 4, 2, 5, 8, 7, 10, 13, 12, 15, 18, 17, 20, 23, 22, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 32, 1, 6, 1, [[1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14, 15], [16, 17, 18, 19], [20, 21, 22, 23], [24, 25, 26, 27], [28, 29, 30, 32, 31]], [32, 29, 27, 25, 23, 21, 19, 17, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 33, 31, 34], [26, 23, 24, 21, 18, 15, 16, 13, 10, 7, 8, 5, 2, 4, 1, 0, 3, 6, 9, 12, 11, 14, 17, 20, 19, 22, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 32, 2, 4, 2, [[1, 3, 2, 4], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 15, 16], [17, 18, 21, 20, 19], [22, 23, 24], [25, 26, 27], [28, 29, 30, 32, 31]], [32, 29, 27, 24, 25, 22, 20, 17, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 16, 18, 19, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 22, 19, 16, 17, 14, 11, 8, 9, 6, 3, 0, 1, 2, 5, 4, 7, 10, 13, 12, 15, 18, 20, 23, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 32, 3, 2, 3, [[1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 16, 15, 14], [17, 18, 21, 20, 19], [22, 23, 24], [25, 26, 27], [28, 29, 30, 32, 31]], [32, 29, 27, 24, 25, 22, 20, 17, 15, 12, 10, 8, 6, 4, 3, 5, 7, 9, 11, 13, 14, 16, 18, 19, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 22, 19, 16, 17, 14, 11, 12, 9, 6, 3, 0, 1, 4, 2, 5, 8, 7, 10, 13, 15, 18, 20, 23, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 32, 4, 0, 4, [[1, 3, 2, 5, 4], [6, 7, 10, 9, 8], [11, 12, 15, 14, 13], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27], [28, 29, 30, 32, 31]], [32, 29, 27, 24, 25, 22, 20, 17, 15, 13, 12, 10, 8, 7, 5, 3, 4, 6, 9, 11, 14, 16, 19, 18, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 22, 19, 17, 14, 12, 9, 7, 4, 2, 1, 0, 3, 6, 5, 8, 11, 10, 13, 16, 15, 18, 20, 23, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 32, 4, 5, 0, [[1, 3, 2, 4], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25], [26, 27, 28], [29, 30, 32, 31]], [32, 29, 27, 24, 22, 19, 20, 17, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 16, 18, 21, 23, 26, 25, 28, 30, 33, 31, 34], [27, 25, 22, 23, 20, 18, 15, 12, 13, 10, 7, 4, 5, 2, 1, 0, 3, 6, 9, 8, 11, 14, 17, 16, 19, 21, 24, 26, 29, 28, 31, 30]⟩,
  ⟨32, 32, 5, 3, 1, [[1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27], [28, 29, 30, 32, 31]], [32, 29, 27, 24, 25, 22, 20, 17, 15, 13, 11, 9, 7, 5, 3, 4, 6, 8, 10, 12, 14, 16, 19, 18, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 22, 19, 17, 14, 11, 12, 9, 6, 3, 0, 1, 4, 2, 5, 8, 7, 10, 13, 16, 15, 18, 20, 23, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 32, 6, 1, 2, [[1, 3, 2, 4], [5, 6, 9, 8, 7], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27], [28, 29, 30, 32, 31]], [32, 29, 27, 24, 25, 22, 20, 17, 15, 12, 13, 10, 8, 5, 3, 4, 6, 7, 9, 11, 14, 16, 19, 18, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 22, 19, 17, 14, 12, 9, 10, 7, 4, 5, 2, 1, 0, 3, 6, 8, 11, 13, 16, 15, 18, 20, 23, 25, 28, 27, 30, 31, 29]⟩,
  ⟨32, 32, 8, 2, 0, [[1, 3, 2, 4], [5, 6, 7], [8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22], [23, 24, 25], [26, 27, 28], [29, 30, 32, 31]], [32, 29, 27, 24, 22, 19, 20, 17, 15, 12, 10, 7, 8, 5, 3, 4, 6, 9, 11, 14, 13, 16, 18, 21, 23, 26, 25, 28, 30, 33, 31, 34], [27, 25, 22, 23, 20, 18, 15, 13, 10, 11, 8, 6, 3, 0, 1, 2, 5, 4, 7, 9, 12, 14, 17, 16, 19, 21, 24, 26, 29, 28, 31, 30]⟩,
  ⟨32, 32, 9, 0, 1, [[1, 2, 3], [4, 5, 6], [7, 8, 9], [10, 11, 12], [13, 14, 15], [16, 17, 18], [19, 20, 21], [22, 23, 24], [25, 26, 27], [28, 29, 30, 32, 31]], [32, 29, 27, 24, 25, 22, 20, 17, 15, 12, 13, 10, 8, 5, 3, 4, 7, 6, 9, 11, 14, 16, 19, 18, 21, 23, 26, 28, 30, 33, 31, 34], [26, 24, 21, 22, 19, 17, 14, 12, 9, 10, 7, 5, 2, 4, 1, 0, 3, 6, 8, 11, 13, 16, 15, 18, 20, 23, 25, 28, 27, 30, 31, 29]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowChunk6_valid : rowChunk6.all ShortRow.check = true := by rfl

def shortTable : List ShortRow := rowChunk0 ++ rowChunk1 ++ rowChunk2 ++ rowChunk3 ++ rowChunk4 ++ rowChunk5 ++ rowChunk6

theorem shortTable_valid :
    shortTable.all ShortRow.check = true := by
  simp [shortTable, List.all_append, rowChunk0_valid, rowChunk1_valid, rowChunk2_valid, rowChunk3_valid, rowChunk4_valid, rowChunk5_valid, rowChunk6_valid]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem shortTable_exact_keys :
    shortTable.map ShortRow.key = shortKeys 32 32 := by rfl

theorem short_gap_base {n k x y z : ℕ} (hlo : 32 ≤ n) (hhi : n ≤ 32)
    (hk : 6 ≤ k) (hle : k ≤ n) (hgap : n ≤ k + 5)
    (hwt : 3*x + 4*y + 5*z + k = 2*n) :
    ∃ r : ShortRow, r.key = (n,k,x,y,z) ∧ r.Valid := by
  have hm := mem_shortKeys hlo hhi hk hle hgap hwt
  rw [← shortTable_exact_keys] at hm
  rcases List.mem_map.mp hm with ⟨r, hr, hkey⟩
  exact ⟨r, hkey, ShortRow.ofCheck ((List.all_eq_true.mp shortTable_valid) r hr)⟩


end WidthThreeSplice.Base32_32

namespace WidthThreeSplice

/-- All bounded short-gap cases required by Lemma 84. -/
theorem short_gap_6_32 {n k x y z : ℕ} (hn : 6 ≤ n) (hN : n ≤ 32)
    (hk : 6 ≤ k) (hkn : k ≤ n) (hg : n ≤ k+5)
    (hw : 3*x+4*y+5*z+k=2*n) :
    ∃ r : ShortRow, r.key = (n,k,x,y,z) ∧ r.Valid := by
  by_cases h11 : n ≤ 11
  · exact Base6_11.short_gap_base (by omega) h11 hk hkn hg hw
  ·
    by_cases h17 : n ≤ 17
    · exact Base12_17.short_gap_base (by omega) h17 hk hkn hg hw
    ·
      by_cases h19 : n ≤ 19
      · exact Base18_19.short_gap_base (by omega) h19 hk hkn hg hw
      ·
        by_cases h21 : n ≤ 21
        · exact Base20_21.short_gap_base (by omega) h21 hk hkn hg hw
        ·
          by_cases h23 : n ≤ 23
          · exact Base22_23.short_gap_base (by omega) h23 hk hkn hg hw
          ·
            by_cases h25 : n ≤ 25
            · exact Base24_25.short_gap_base (by omega) h25 hk hkn hg hw
            ·
              by_cases h26 : n ≤ 26
              · exact Base26_26.short_gap_base (by omega) h26 hk hkn hg hw
              ·
                by_cases h27 : n ≤ 27
                · exact Base27_27.short_gap_base (by omega) h27 hk hkn hg hw
                ·
                  by_cases h28 : n ≤ 28
                  · exact Base28_28.short_gap_base (by omega) h28 hk hkn hg hw
                  ·
                    by_cases h29 : n ≤ 29
                    · exact Base29_29.short_gap_base (by omega) h29 hk hkn hg hw
                    ·
                      by_cases h30 : n ≤ 30
                      · exact Base30_30.short_gap_base (by omega) h30 hk hkn hg hw
                      ·
                        by_cases h31 : n ≤ 31
                        · exact Base31_31.short_gap_base (by omega) h31 hk hkn hg hw
                        ·
                          exact Base32_32.short_gap_base (by omega) hN hk hkn hg hw


end WidthThreeSplice

namespace WidthThreeSplice

open SimpleGraph
open scoped Sym2

variable {V : Type*} {G : SimpleGraph V}

theorem sym2_undirected (f : ℕ → V) (a b : ℕ) :
    s(f (undirected a b).1, f (undirected a b).2) = s(f a, f b) := by
  rcases le_total a b with h | h
  · simp [undirected, min_eq_left h, max_eq_right h]
  · simp [undirected, min_eq_right h, max_eq_left h, Sym2.eq_swap]

theorem adj_of_undirected (f : ℕ → V) {a b : ℕ}
    (h : G.Adj (f (undirected a b).1) (f (undirected a b).2)) : G.Adj (f a) (f b) := by
  rcases le_total a b with h' | h'
  · simpa [undirected, min_eq_left h', max_eq_right h'] using h
  · exact (show G.Adj (f b) (f a) by
      simpa [undirected, min_eq_right h', max_eq_left h'] using h).symm

theorem walk_from_chain (f : ℕ → V) (a b : ℕ) (l : List ℕ)
    (h : ∀ e ∈ chain a l b, G.Adj (f e.1) (f e.2)) :
    ∃ w : G.Walk (f a) (f b),
      w.support = (a :: (l ++ [b])).map f ∧
      w.edges = (chain a l b).map (fun e => s(f e.1,f e.2)) := by
  induction l generalizing a with
  | nil =>
    have hab : G.Adj (f a) (f b) := adj_of_undirected f (h _ (by simp [chain]))
    refine ⟨.cons hab .nil, rfl, ?_⟩
    simp [chain, Walk.edges_cons, sym2_undirected]
  | cons c l ih =>
    have hac : G.Adj (f a) (f c) := adj_of_undirected f (h _ (by simp [chain]))
    have tailAdj : ∀ e ∈ chain c l b, G.Adj (f e.1) (f e.2) :=
      fun _ he => h _ (List.mem_cons_of_mem _ he)
    obtain ⟨w,hw,he⟩ := ih c tailAdj
    refine ⟨.cons hac w, ?_, ?_⟩
    · simp [Walk.support_cons, hw]
    · simp [Walk.edges_cons, he, chain, sym2_undirected]

private theorem chain_length (a b : ℕ) (l : List ℕ) :
    (chain a l b).length = l.length + 1 := by
  induction l generalizing a with
  | nil => rfl
  | cons c l ih => simp [chain, ih, Nat.add_assoc]

/-- Construct a simple graph cycle from its projected distinct vertices and
the exact projected edges of the strip list. -/
theorem project_list_cycle (f : ℕ → V) (a : ℕ) (l : List ℕ)
    (hlen : 3 ≤ (a::l).length) (hd : ((a::l).map f).Nodup)
    (h : ∀ e ∈ cycleEdges (a::l), G.Adj (f e.1) (f e.2)) :
    ∃ w : G.Walk (f a) (f a), w.IsCycle ∧ w.length = (a::l).length ∧
      w.edges = (cycleEdges (a::l)).map (fun e => s(f e.1,f e.2)) := by
  rw [cycleEdges_chain] at h ⊢
  obtain ⟨w,hs,he⟩ := walk_from_chain f a a l h
  have hL : w.length = (a::l).length := by
    rw [← Walk.length_edges, he, List.length_map, chain_length, List.length_cons]
  have hnn : ¬ w.Nil := by
    intro hn
    have hwz := Walk.length_eq_zero_iff.mpr hn
    omega
  refine ⟨w, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, by omega⟩,hL,he⟩
  rw [Walk.isPath_def, Walk.support_tail_of_not_nil w hnn, hs]
  simpa only [List.map_cons, List.tail_cons, List.map_append, List.map_singleton, List.map_nil] using
    ((List.perm_append_singleton (f a) (l.map f)).nodup_iff.mpr hd)


end WidthThreeSplice

namespace WidthThreeSplice

structure SidePiece where
  span : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  left : List (List ℕ)
  right : List (List ℕ)
  cs : List (List ℕ)

def pPieces : List SidePiece :=
  [⟨3,0,1,0,[[0,3],[1,4]],[[1,3,5],[2,4]],[[2,3,4,5]]⟩,
   ⟨4,0,1,0,[[0,3,6,5],[1,4]],[[1,3,5],[2,4,6]],[[2,3,4,5]]⟩,
   ⟨4,0,0,1,[[0,3,5],[1,4]],[[1,3,4,6],[2,5]],[[2,3,6,5,4]]⟩,
   ⟨5,0,0,1,[[0,3,5],[1,4,7,6]],[[1,3,4,6],[2,5,7]],[[2,3,6,5,4]]⟩,
   ⟨5,2,0,0,[[0,3,5],[1,4,6]],[[1,3,6],[2,5,4,7]],[[2,3,4],[5,6,7]]⟩,
   ⟨6,2,0,0,[[0,3,5,8,7],[1,4,6]],[[1,3,6,8],[2,5,4,7]],[[2,3,4],[5,6,7]]⟩]

def qPieces : List SidePiece :=
  [⟨4,1,0,0,[[0,3,1]],[[1,4,6,3,5,2]],[[2,3,4]]⟩,
   ⟨5,0,1,0,[[0,3,4,1]],[[1,3,6,4,7,5,2]],[[2,3,5,4]]⟩,
   ⟨6,0,0,1,[[0,3,5,4,1]],[[1,3,6,8,5,7,4,2]],[[2,3,4,6,5]]⟩]

def SidePiece.baseValid (p : SidePiece) (last : List Edge) : Prop :=
  (p.left ++ p.right).all (fun l => decide (2 ≤ l.length ∧ l.Nodup)) = true ∧
  p.cs.all (fun l => decide (3 ≤ l.length ∧ l.Nodup)) = true ∧
  ((p.left ++ p.right ++ p.cs).flatten).all (fun v => decide (v ≤ p.span+2)) = true ∧
  (p.cs.map List.length).Perm
    (List.replicate p.x 3 ++ List.replicate p.y 4 ++ List.replicate p.z 5) ∧
  (endEdges 0 ++ (p.left ++ p.right).flatMap pathEdges ++ p.cs.flatMap cycleEdges).Perm
    (stripEdges p.span ++ last)

def SidePiece.pValid (p : SidePiece) : Prop :=
  p.baseValid (endEdges p.span) ∧
  p.left.flatten.Nodup ∧ p.right.flatten.Nodup ∧
  2 ∉ p.left.flatten ∧ 0 ∉ p.right.flatten ∧
  (p.left.map List.head?) = [some 0, some 1] ∧
  (p.right.map List.head?) = [some 1, some 2] ∧
  (p.left.map List.getLast?).Perm [some p.span, some (p.span+1)] ∧
  (p.right.map List.getLast?).Perm [some (p.span+1), some (p.span+2)] ∧
  (p.right.flatMap pathEdges).length = p.span ∧
  ((p.left.flatMap pathEdges).length = p.span ∨
    (p.left.flatMap pathEdges).length + 1 = p.span)

def SidePiece.qValid (p : SidePiece) : Prop :=
  p.baseValid [] ∧
  (p.left.map List.head?) = [some 0] ∧ (p.left.map List.getLast?) = [some 1] ∧
  (p.right.map List.head?) = [some 1] ∧ (p.right.map List.getLast?) = [some 2] ∧
  [2,p.span,p.span+1,p.span+2].all (fun v => !p.left.flatten.contains v) = true ∧
  0 ∉ p.right.flatten ∧ (p.span,p.span+2) ∈ p.right.flatMap pathEdges ∧
  (p.left.flatMap pathEdges).length+2 = p.span ∧
  (p.right.flatMap pathEdges).length = p.span+1

instance (p : SidePiece) : Decidable p.pValid := by
  unfold SidePiece.pValid SidePiece.baseValid
  infer_instance

instance (p : SidePiece) : Decidable p.qValid := by
  unfold SidePiece.qValid SidePiece.baseValid
  infer_instance

theorem p_pieces_valid (p : SidePiece) (h : p ∈ pPieces) : p.pValid := by
  have hw : pPieces.all (fun p => decide p.pValid) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp hw) p h)

theorem q_pieces_valid (p : SidePiece) (h : p ∈ qPieces) : p.qValid := by
  have hw : qPieces.all (fun p => decide p.qValid) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp hw) p h)


end WidthThreeSplice

/-!
An explicit two-rail form of the odd triangle case of Lemma 85.
It presents the leftover edges as paths and uses the same P seam as the
ordinary case. The data and parameter reduction are certified here.
-/
namespace WidthThreeSplice

def oddStartA : List ℕ := [4,1,2,3,6,5]
def oddStartB : List ℕ := [5,3,4,6]
def oddStartCycles : List (List ℕ) := [[0,1,3],[2,4,5]]

def oddFive : SidePiece :=
  ⟨5,2,0,0,[[0,3,5],[1,4,6]],[[1,3,6],[2,5,4,7]],[[2,3,4],[5,6,7]]⟩

def oddSix : SidePiece :=
  ⟨6,2,0,0,[[0,3,5,8,7],[1,4,6]],[[1,3,6,8],[2,5,4,7]],[[2,3,4],[5,6,7]]⟩

def oddEnd : SidePiece :=
  ⟨5,1,0,0,[[0,3,5,4,1]],[[1,3,6,4,7,5,2]],[[2,3,4]]⟩

theorem odd_start_checked :
    (pathEdges oddStartA ++ pathEdges oddStartB ++
      oddStartCycles.flatMap cycleEdges).Perm (lEdges 4) ∧
    oddStartA.Nodup ∧ oddStartB.Nodup ∧
    oddStartA.head? = some 4 ∧ oddStartA.getLast? = some 5 ∧
    oddStartB.head? = some 5 ∧ oddStartB.getLast? = some 6 ∧
    (pathEdges oddStartA).length = 5 ∧ (pathEdges oddStartB).length = 3 ∧
    oddStartA.all (fun v => decide (1 ≤ v ∧ v ≤ 6)) = true ∧
    oddStartB.all (fun v => decide (3 ≤ v ∧ v ≤ 6)) = true ∧
    oddStartCycles.all (fun l => decide (l.length=3 ∧ l.Nodup)) = true := by decide

theorem odd_five_checked : oddFive.pValid ∧
    (oddFive.left.flatMap pathEdges).length = 4 ∧
    !oddFive.left.flatten.contains 2 = true := by
  have h1 : oddFive.pValid := by unfold SidePiece.pValid SidePiece.baseValid; decide
  exact ⟨h1,by decide, by decide⟩

theorem odd_six_checked : oddSix.pValid ∧
    (oddSix.left.flatMap pathEdges).length = 6 ∧
    !oddSix.left.flatten.contains 2 = true := by
  have h1 : oddSix.pValid := by unfold SidePiece.pValid SidePiece.baseValid; decide
  exact ⟨h1,by decide, by decide⟩

theorem odd_end_checked : oddEnd.baseValid [] ∧
    (oddEnd.left.map List.head?) = [some 0] ∧ (oddEnd.left.map List.getLast?) = [some 1] ∧
    (oddEnd.right.map List.head?) = [some 1] ∧ (oddEnd.right.map List.getLast?) = [some 2] ∧
    [2,6,7].all (fun v => !oddEnd.left.flatten.contains v) = true ∧
    0 ∉ oddEnd.right.flatten ∧ (5,7) ∈ oddEnd.right.flatMap pathEdges ∧
    (oddEnd.left.flatMap pathEdges).length = 4 ∧
    (oddEnd.right.flatMap pathEdges).length = 6 := by
  have h1 : oddEnd.baseValid [] := by unfold SidePiece.baseValid; decide
  exact ⟨h1,by decide⟩

theorem odd_triangle_parameters {n k x : ℕ} (hn : 33 ≤ n)
    (hk : k ≤ n) (hg : n ≤ k+5) (hw : 3*x+k=2*n) (ho : x%2=1) :
    ∃ j p : ℕ, j ≤ 5 ∧ n=9+5*j+6*p ∧ k=9+4*j+6*p ∧ x=3+2*j+2*p := by
  let j := n-k
  let p := (x - (3+2*j))/2
  refine ⟨j,p,?_,?_,?_,?_⟩ <;> dsimp [j,p] <;> omega


end WidthThreeSplice

namespace WidthThreeSplice

open Multiset
abbrev counts := WidthThreeRegistered.small

def cycleLengths (cs : List (List ℕ)) : Multiset ℕ := (cs.map List.length : List ℕ)

def shiftCycles (n : ℕ) (cs : List (List ℕ)) : List (List ℕ) := cs.map (List.map (n + ·))

theorem counts_add (x y z a b c : ℕ) :
    counts x y z + counts a b c = counts (x+a) (y+b) (z+c) := by
  unfold counts WidthThreeRegistered.small
  simp only [Multiset.replicate_add]
  ac_rfl

@[simp] theorem cycleLengths_append (cs ds : List (List ℕ)) :
    cycleLengths (cs ++ ds) = cycleLengths cs + cycleLengths ds := by
  simp [cycleLengths]

@[simp] theorem cycleLengths_shift (n : ℕ) (cs : List (List ℕ)) :
    cycleLengths (shiftCycles n cs) = cycleLengths cs := by
  simp [cycleLengths,shiftCycles,List.map_map,Function.comp_def]

structure GoodCycle (n : ℕ) (c : List ℕ) : Prop where
  size : 3 ≤ c.length
  unique : c.Nodup
  bound : ∀ v ∈ c, v ≤ n+2

theorem GoodCycle.grow {n y : ℕ} {c : List ℕ} (h : GoodCycle n c) :
    GoodCycle (n+y) c :=
  ⟨h.size,h.unique,fun v hv => by have := h.bound v hv; omega⟩

theorem GoodCycle.shift (n : ℕ) {y : ℕ} {c : List ℕ} (h : GoodCycle y c) :
    GoodCycle (n+y) (c.map (n+·)) := by
  refine ⟨by simpa using h.size,
    List.pairwise_map.mpr (h.unique.imp (fun hn e => hn (Nat.add_left_cancel e))),?_⟩
  intro v hv
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hv
  have := h.bound k hk
  omega

theorem seam_of_small {n y : ℕ} {c : List ℕ} (hy : 3 ≤ y) (h : GoodCycle n c) :
    SeamFree (n+y) c := by
  intro i hi h1 h2
  have := h.bound _ h2
  omega

theorem seam_of_high {n : ℕ} {c : List ℕ} (h : ∀ v ∈ c, 3 ≤ v) : SeamFree n c := by
  intro i hi h1
  have := h i h1
  omega

structure LState (n k x y z : ℕ) where
  a : List ℕ
  b : List ℕ
  small : List (List ℕ)
  aSimple : (n :: (a ++ [n+1])).Nodup
  bSimple : ((n+1) :: (b ++ [n+2])).Nodup
  aLen : a.length+1=k
  bLen : b.length+2=n
  aBound : ∀ i ∈ a, i ≤ n+2
  bBound : ∀ i ∈ b, 3 ≤ i ∧ i ≤ n+2
  smallGood : ∀ c ∈ small, GoodCycle n c
  sizes : cycleLengths small = counts x y z
  cover : (chain n a (n+1) ++ chain (n+1) b (n+2) ++ small.flatMap cycleEdges).Perm
    (stripEdges n ++ [(n,n+1),(n+1,n+2)])

structure JState (n k x y z : ℕ) where
  ham : List ℕ
  other : List ℕ
  small : List (List ℕ)
  hamLen : ham.length=n
  otherLen : other.length=k
  good : ∀ c ∈ ham::other::small, GoodCycle n c
  seams : ∀ c ∈ ham::other::small, SeamFree n c
  high : ∀ i ∈ ham, 3 ≤ i
  boundary : (n,n+2) ∈ cycleEdges ham
  sizes : cycleLengths small = counts x y z
  cover : (cycleEdges ham ++ cycleEdges other ++ small.flatMap cycleEdges).Perm (stripEdges n)

theorem shifted_small_good {n y : ℕ} {cs ds : List (List ℕ)}
    (hc : ∀ c ∈ cs, GoodCycle n c) (hd : ∀ d ∈ ds, GoodCycle y d) :
    ∀ l ∈ cs ++ shiftCycles n ds, GoodCycle (n+y) l := by
  intro l hl
  rcases List.mem_append.mp hl with hl|hl
  · exact (hc l hl).grow
  · obtain ⟨d,hmem,rfl⟩ := List.mem_map.mp hl
    exact (hd _ hmem).shift n

end WidthThreeSplice

namespace WidthThreeSplice

structure PArms where
  span : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  ap : ℕ
  aq : ℕ
  bp : ℕ
  bq : ℕ
  la : List ℕ
  ra : List ℕ
  lb : List ℕ
  rb : List ℕ
  small : List (List ℕ)

def PArms.addA (p : PArms) : ℕ := p.la.length+p.ra.length+2

def PArms.Valid (p : PArms) : Prop :=
  (p.ap=p.span ∧ p.aq=p.span+1 ∨ p.ap=p.span+1 ∧ p.aq=p.span) ∧
  (p.bp=p.span+1 ∧ p.bq=p.span+2 ∨ p.bp=p.span+2 ∧ p.bq=p.span+1) ∧
  ((p.ap::p.la)++(p.ra++[p.aq])).Nodup ∧ ((p.bp::p.lb)++(p.rb++[p.bq])).Nodup ∧
  ((p.ap::p.la)++(p.ra++[p.aq])++(p.bp::p.lb)++(p.rb++[p.bq])).all
    (fun i => decide (3 ≤ i ∧ i ≤ p.span+2)) = true ∧
  p.lb.length+p.rb.length+2 = p.span ∧
  p.small.all (fun c => decide (3 ≤ c.length ∧ c.Nodup ∧
    c.all (fun i => decide (i ≤ p.span+2)) = true)) = true ∧
  (p.small.map List.length).Perm
    (List.replicate p.x 3 ++ List.replicate p.y 4 ++ List.replicate p.z 5) ∧
  (endEdges 0 ++ ((chain p.ap p.la 0 ++ chain 1 p.ra p.aq) ++
    (chain p.bp p.lb 1 ++ chain 2 p.rb p.bq) ++ p.small.flatMap cycleEdges)).Perm
    (lEdges p.span)

instance (p : PArms) : Decidable p.Valid := by unfold PArms.Valid; infer_instance

theorem good_of_check {n : ℕ} {c : List ℕ} (h : 3 ≤ c.length ∧ c.Nodup ∧
    c.all (fun i => decide (i ≤ n+2)) = true) : GoodCycle n c :=
  ⟨h.1,h.2.1,fun i hi => of_decide_eq_true ((List.all_eq_true.mp h.2.2) i hi)⟩

theorem lengths_of_perm {cs : List (List ℕ)} {x y z : ℕ}
    (h : (cs.map List.length).Perm
      (List.replicate x 3 ++ List.replicate y 4 ++ List.replicate z 5)) :
    cycleLengths cs = counts x y z := by
  unfold cycleLengths counts WidthThreeRegistered.small
  rw [← Multiset.coe_replicate x 3, ← Multiset.coe_replicate y 4, ← Multiset.coe_replicate z 5]
  simp only [Multiset.coe_add, List.append_assoc]
  exact Multiset.coe_eq_coe.mpr (by simpa only [List.append_assoc] using h)


private theorem orient_open {i j u v : ℕ} (c : List ℕ)
    (hports : (u=i ∧ v=j) ∨ (u=j ∧ v=i))
    (hn : (u::(c++[v])).Nodup) :
    ∃ t, (i::(t++[j])).Nodup ∧ t.length=c.length ∧ (∀ d, d ∈ t ↔ d ∈ c) ∧
      (chain i t j).Perm (chain u c v) := by
  rcases hports with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨c,hn,rfl,fun _ => Iff.rfl,List.Perm.refl _⟩
  · refine ⟨c.reverse, ?_, by simp, by simp, ?_⟩
    · simpa only [List.reverse_cons,List.reverse_append,List.cons_append,List.nil_append,List.reverse_nil,List.singleton_append] using
        (List.nodup_reverse.mpr hn)
    · rw [chain_reverse]
      exact List.reverse_perm _

theorem LState.p_step_preserves_low {n k x y z : ℕ} (p : PArms) (hp : p.Valid)
    (hn : 2 ≤ n) (old : LState n k x y z) :
    ∃ new : LState (n+p.span) (k+p.addA) (x+p.x) (y+p.y) (z+p.z),
      ∀ i < n, i ∈ new.a → i ∈ old.a := by
  obtain ⟨hpa,hpb,hsA,hsB,hAll,hBlen,hgood,hlens,hcover⟩ := hp
  have haV : ∀ i ∈ (p.ap::p.la)++(p.ra++[p.aq]), 3 ≤ i ∧ i ≤ p.span+2 := by
    intro i hi
    exact of_decide_eq_true ((List.all_eq_true.mp hAll) i (by
      simp only [List.mem_append] at hi ⊢
      tauto))
  have hbV : ∀ i ∈ (p.bp::p.lb)++(p.rb++[p.bq]), 3 ≤ i ∧ i ≤ p.span+2 := by
    intro i hi
    exact of_decide_eq_true ((List.all_eq_true.mp hAll) i (by
      simp only [List.mem_append] at hi ⊢
      tauto))
  obtain ⟨a',b',ha',hb',hlenA,hlenB,hmA,hmB,edges⟩ :=
    extend_P old.aSimple old.bSimple old.aBound (fun i hi => (old.bBound i hi).2)
      hsA hsB (fun i hi => (haV i hi).1) (fun i hi => (hbV i hi).1)
      old.cover hcover
  have ap : (n+p.ap=n+p.span ∧ n+p.aq=n+p.span+1) ∨
      (n+p.ap=n+p.span+1 ∧ n+p.aq=n+p.span) := by omega
  have bp : (n+p.bp=n+p.span+1 ∧ n+p.bq=n+p.span+2) ∨
      (n+p.bp=n+p.span+2 ∧ n+p.bq=n+p.span+1) := by omega
  obtain ⟨a,ha,hlA,haM,haE⟩ := orient_open a' ap ha'
  obtain ⟨b,hb,hlB,hbM,hbE⟩ := orient_open b' bp hb'
  refine ⟨⟨a,b,old.small++shiftCycles n p.small,ha,hb,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · have := old.aLen
    unfold PArms.addA
    omega
  · have := old.bLen
    omega
  · intro i hi
    rcases (hmA i).mp ((haM i).mp hi) with hi|rfl|hi|rfl|hi
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
      have := haV v (List.mem_append_left _ (List.mem_cons_of_mem _ hv))
      omega
    · omega
    · have := old.aBound i hi
      omega
    · omega
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
      have := haV v (List.mem_append_right _ (List.mem_append_left _ hv))
      omega
  · intro i hi
    rcases (hmB i).mp ((hbM i).mp hi) with hi|rfl|hi|rfl|hi
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
      have := hbV v (List.mem_append_left _ (List.mem_cons_of_mem _ hv))
      omega
    · omega
    · have := old.bBound i hi
      omega
    · omega
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
      have := hbV v (List.mem_append_right _ (List.mem_append_left _ hv))
      omega
  · exact shifted_small_good old.smallGood (fun c hc =>
      good_of_check (of_decide_eq_true ((List.all_eq_true.mp hgood) c hc)))
  · rw [cycleLengths_append,cycleLengths_shift,old.sizes,lengths_of_perm hlens,counts_add]
  · exact ((haE.append hbE).append_right _).trans edges
  · intro i hi hm
    rcases (hmA i).mp ((haM i).mp hm) with hl|h0|ho|h1|hr
    · obtain ⟨v,hv,h⟩ := List.mem_map.mp hl
      omega
    · omega
    · exact ho
    · omega
    · obtain ⟨v,hv,h⟩ := List.mem_map.mp hr
      omega

theorem LState.p_step {n k x y z : ℕ} (p : PArms) (hp : p.Valid)
    (hn : 2 ≤ n) (old : LState n k x y z) :
    Nonempty (LState (n+p.span) (k+p.addA) (x+p.x) (y+p.y) (z+p.z)) :=
  let ⟨new,_⟩ := LState.p_step_preserves_low p hp hn old
  ⟨new⟩

end WidthThreeSplice

namespace WidthThreeSplice

structure QArms where
  span : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  a : List ℕ
  b : List ℕ
  small : List (List ℕ)

def QArms.addA (p : QArms) : ℕ := p.a.length+1

def QArms.Valid (p : QArms) : Prop :=
  3 ≤ p.span ∧
  (1::(p.a++[0])).Nodup ∧ (2::(p.b++[1])).Nodup ∧
  (p.a++p.b).all (fun i => decide (3 ≤ i)) = true ∧
  p.b.length=p.span ∧
  (p.span,p.span+2) ∈ chain 2 p.b 1 ∧
  p.small.all (fun c => decide (3 ≤ c.length ∧ c.Nodup ∧
    c.all (fun i => decide (i ≤ p.span+2)) = true)) = true ∧
  (p.small.map List.length).Perm
    (List.replicate p.x 3 ++ List.replicate p.y 4 ++ List.replicate p.z 5) ∧
  (endEdges 0 ++ (chain 1 p.a 0 ++ chain 2 p.b 1 ++ p.small.flatMap cycleEdges)).Perm
    (stripEdges p.span)

instance (p : QArms) : Decidable p.Valid := by unfold QArms.Valid; infer_instance

theorem LState.q_close {n k x y z : ℕ} (p : QArms) (hp : p.Valid)
    (hn : 3 ≤ n) (hk : 3 ≤ k+p.addA) (old : LState n k x y z)
    (hseam : ∀ i < 3, i ∈ old.a → p.span+i ∉ p.a) :
    Nonempty (JState (n+p.span) (k+p.addA) (x+p.x) (y+p.y) (z+p.z)) := by
  obtain ⟨hspan,hap,hbp,hmin,hblen,hBedge,hsmall,hsize,hcover⟩ := hp
  have minA : ∀ i ∈ p.a, 3 ≤ i := fun i hi =>
    of_decide_eq_true ((List.all_eq_true.mp hmin) i (List.mem_append_left _ hi))
  have minB : ∀ i ∈ p.b, 3 ≤ i := fun i hi =>
    of_decide_eq_true ((List.all_eq_true.mp hmin) i (List.mem_append_right _ hi))
  obtain ⟨a,b,ha,hb,lenA,lenB,memA,memB,hamEdges,edges⟩ :=
    close_Q_edges old.aSimple old.bSimple hap hbp old.aBound
      (fun i hi => (old.bBound i hi).2) minA minB old.cover hcover
  let small := old.small ++ shiftCycles n p.small
  have ea : (cycleEdges b ++ cycleEdges a ++ small.flatMap cycleEdges).Perm (stripEdges (n+p.span)) := by
    apply (List.perm_append_comm.append_right (small.flatMap cycleEdges)).trans
    exact edges
  have whole : ((b::a::small).flatMap cycleEdges).Perm (stripEdges (n+p.span)) := by
    simpa only [List.flatMap_cons,List.append_assoc] using ea
  have hA : a.length=k+p.addA := by
    have := old.aLen
    unfold QArms.addA
    omega
  have hB : b.length=n+p.span := by
    have := old.bLen
    omega
  have high : ∀ i ∈ b, 3 ≤ i := by
    intro i hi
    rcases (memB i).mp hi with rfl|rfl|hm|hm
    · omega
    · omega
    · exact (old.bBound i hm).1
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
      omega
  refine ⟨⟨b,a,small,hB,hA,?_,?_,high,?_,?_,ea⟩⟩
  · intro c hc
    have upper := covering_cycle_bounded _ _ whole c hc
    rcases List.mem_cons.mp hc with rfl|hc
    · exact ⟨by omega,hb,upper⟩
    rcases List.mem_cons.mp hc with rfl|hc
    · exact ⟨by omega,ha,upper⟩
    · exact shifted_small_good old.smallGood (fun c hc =>
        good_of_check (of_decide_eq_true ((List.all_eq_true.mp hsmall) c hc))) c hc
  · intro c hc
    rcases List.mem_cons.mp hc with rfl|hc
    · exact seam_of_high high
    rcases List.mem_cons.mp hc with rfl|hc
    · intro i hi hsmall_i hlarge_i
      have hlow : i ∈ old.a := by
        rcases (memA i).mp hsmall_i with h|h|h|h
        · omega
        · omega
        · exact h
        · obtain ⟨v,hv,he⟩ := List.mem_map.mp h
          omega
      rcases (memA (n+p.span+i)).mp hlarge_i with h|h|h|h
      · omega
      · omega
      · have := old.aBound _ h
        omega
      · obtain ⟨v,hv,he⟩ := List.mem_map.mp h
        have hv' : v=p.span+i := by omega
        exact hseam i hi hlow (hv' ▸ hv)
    · rcases List.mem_append.mp hc with ho|hp
      · exact seam_of_small hspan (old.smallGood c ho)
      · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hp
        apply seam_of_high
        intro i hi
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
        omega
  · rw [hamEdges]
    apply List.mem_append_right _
    exact List.mem_map.mpr ⟨_,hBedge,by simp [shift,Nat.add_assoc]⟩
  · simp only [small,cycleLengths_append,cycleLengths_shift,old.sizes,lengths_of_perm hsize,
      counts_add]

end WidthThreeSplice

namespace WidthThreeSplice

theorem make_seed {n k x y z : ℕ} (a b : List ℕ) (c : List (List ℕ))
    (ha : (n::(a++[n+1])).Nodup) (hb : ((n+1)::(b++[n+2])).Nodup)
    (hLa : a.length+1=k) (hLb : b.length+2=n)
    (haB : a.all (fun i => decide (i ≤ n+2)) = true)
    (hbB : b.all (fun i => decide (3 ≤ i ∧ i ≤ n+2)) = true)
    (hc : c.all (fun l => decide (3 ≤ l.length ∧ l.Nodup ∧
      l.all (fun i => decide (i ≤ n+2))=true))=true)
    (hs : (c.map List.length).Perm (List.replicate x 3++List.replicate y 4++List.replicate z 5))
    (edges : (chain n a (n+1) ++ chain (n+1) b (n+2) ++ c.flatMap cycleEdges).Perm
     (stripEdges n++[(n,n+1),(n+1,n+2)])) :
    Nonempty (LState n k x y z) :=
  ⟨⟨a,b,c,ha,hb,hLa,hLb,fun i hi => of_decide_eq_true ((List.all_eq_true.mp haB) i hi),
    fun i hi => of_decide_eq_true ((List.all_eq_true.mp hbB) i hi),
    fun d hd => good_of_check (of_decide_eq_true ((List.all_eq_true.mp hc) d hd)),
    lengths_of_perm hs,edges⟩⟩

theorem start2 : Nonempty (LState 2 4 1 0 0) := by
  apply make_seed [4,1,0] [] [[1,2,3]] <;> decide

theorem start3 : Nonempty (LState 3 5 0 1 0) := by
  apply make_seed [0,1,2,5] [3] [[1,3,2,4]] <;> decide

theorem start4 : Nonempty (LState 4 6 0 0 1) := by
  apply make_seed [2,1,0,3,6] [3,4] [[1,3,2,5,4]] <;> decide

theorem startOdd : ∃ c : LState 4 5 2 0 0, 0 ∉ c.a := by
  have h : (4::([1,2,3,6]++[5])).Nodup := by decide
  exact ⟨⟨[1,2,3,6],[3,4],[[0,1,3],[2,4,5]],h,by decide,rfl,rfl,
      fun i hi => of_decide_eq_true ((List.all_eq_true.mp (by decide :
        [1,2,3,6].all (fun i => decide (i ≤ 6)) = true)) i hi),
      fun i hi => of_decide_eq_true ((List.all_eq_true.mp (by decide :
        [3,4].all (fun i => decide (3 ≤ i ∧ i ≤ 6)) = true)) i hi),
      fun d hd => good_of_check (of_decide_eq_true ((List.all_eq_true.mp (by decide :
        ([[0,1,3],[2,4,5]] : List (List ℕ)).all (fun c => decide (3 ≤ c.length ∧ c.Nodup ∧
          c.all (fun i => decide (i ≤ 6))=true))=true)) d hd)),
      lengths_of_perm (by decide),by decide⟩,by change 0 ∉ ([1,2,3,6]:List ℕ); decide⟩

end WidthThreeSplice

namespace WidthThreeSplice

def p3four : PArms := ⟨3, 0, 1, 0, 3, 4, 5, 4, [], [], [3], [], [[2, 3, 4, 5]]⟩
theorem p3four_ok : p3four.Valid := by decide

def p4four : PArms := ⟨4, 0, 1, 0, 5, 4, 5, 6, [6, 3], [], [3], [4], [[2, 3, 4, 5]]⟩
theorem p4four_ok : p4four.Valid := by decide

def p4five : PArms := ⟨4, 0, 0, 1, 5, 4, 6, 5, [3], [], [4, 3], [], [[2, 3, 6, 5, 4]]⟩
theorem p4five_ok : p4five.Valid := by decide

def p5five : PArms := ⟨5, 0, 0, 1, 5, 6, 6, 7, [3], [4, 7], [4, 3], [5], [[2, 3, 6, 5, 4]]⟩
theorem p5five_ok : p5five.Valid := by decide

def p5tris : PArms := ⟨5, 2, 0, 0, 5, 6, 6, 7, [3], [4], [3], [5, 4], [[2, 3, 4], [5, 6, 7]]⟩
theorem p5tris_ok : p5tris.Valid := by decide

def p6tris : PArms := ⟨6, 2, 0, 0, 7, 6, 8, 7, [8, 5, 3], [4], [6, 3], [5, 4], [[2, 3, 4], [5, 6, 7]]⟩
theorem p6tris_ok : p6tris.Valid := by decide

def p5odd : PArms := ⟨5, 2, 0, 0, 5, 6, 6, 7, [3], [4], [3], [5, 4], [[2, 3, 4], [5, 6, 7]]⟩
theorem p5odd_ok : p5odd.Valid := by decide

def p6odd : PArms := ⟨6, 2, 0, 0, 7, 6, 8, 7, [8, 5, 3], [4], [6, 3], [5, 4], [[2, 3, 4], [5, 6, 7]]⟩
theorem p6odd_ok : p6odd.Valid := by decide

def q4 : QArms := ⟨4, 1, 0, 0, [3], [5, 3, 6, 4], [[2, 3, 4]]⟩
theorem q4_ok : q4.Valid := by decide

def q5 : QArms := ⟨5, 0, 1, 0, [4, 3], [5, 7, 4, 6, 3], [[2, 3, 5, 4]]⟩
theorem q5_ok : q5.Valid := by decide

def q6 : QArms := ⟨6, 0, 0, 1, [4, 5, 3], [4, 7, 5, 8, 6, 3], [[2, 3, 4, 6, 5]]⟩
theorem q6_ok : q6.Valid := by decide

def qodd : QArms := ⟨5, 1, 0, 0, [4, 5, 3], [5, 7, 4, 6, 3], [[2, 3, 4]]⟩
theorem qodd_ok : qodd.Valid := by decide

end WidthThreeSplice

namespace WidthThreeSplice
open WidthThreeShortGap

def LFamily (n j x y z : ℕ) : Prop := Nonempty (LState n (n+2-j) x y z)
def JFamily (n j x y z : ℕ) : Prop := Nonempty (JState n (n-j) x y z)

theorem L0_step {n s x y z a b c : ℕ} (hn : 2 ≤ n)
    (hs : zeroTransition s x y z a b c) (h : LFamily n 0 a b c) :
    LFamily (n+s) 0 x y z := by
  obtain ⟨old⟩ := h
  rcases hs with h|h|h
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    simpa [LFamily,p4four,PArms.addA,Nat.add_assoc] using LState.p_step p4four p4four_ok hn old
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    simpa [LFamily,p5five,PArms.addA,Nat.add_assoc] using LState.p_step p5five p5five_ok hn old
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    simpa [LFamily,p6tris,PArms.addA,Nat.add_assoc] using LState.p_step p6tris p6tris_ok hn old

private theorem move_deficit {n j x y z : ℕ} (hn : 2 ≤ n) (p : PArms) (hp : p.Valid)
    (hsize : p.addA+1=p.span) (old : LState n (n+2-j) x y z) :
    LFamily (n+p.span) (j+1) (x+p.x) (y+p.y) (z+p.z) := by
  have hLen := old.aLen
  have hindex : n+2-j+p.addA=n+p.span+2-(j+1) := by omega
  have hs := LState.p_step p hp hn old
  rw [hindex] at hs
  exact hs

theorem L1_step {n j s x y z a b c : ℕ} (hn : 2 ≤ n)
    (hs : positiveTransition s x y z a b c) (h : LFamily n j a b c) :
    LFamily (n+s) (j+1) x y z := by
  obtain ⟨old⟩ := h
  rcases hs with h|h|h
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    simpa [p3four] using move_deficit hn p3four p3four_ok rfl old
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    simpa [p4five] using move_deficit hn p4five p4five_ok rfl old
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    simpa [p5tris] using move_deficit hn p5tris p5tris_ok rfl old

theorem ordinary_L {n j x y z : ℕ} (hn : 2+5*j ≤ n)
    (hwt : 3*x+4*y+5*z=n+1+j) (hgood : admissible x y z) : LFamily n j x y z :=
  generate_L LFamily start2 start3 start4 L0_step L1_step hn hwt hgood

private theorem standard_Q {n j x y z : ℕ} (n3 : 3 ≤ n)
    (p : QArms) (hp : p.Valid) (hsize : p.addA+2=p.span) (hmin : 2 ≤ p.addA)
    (hseam : ∀ i<3, p.span+i ∉ p.a) (old : LState n (n+2-j) x y z) :
    JFamily (n+p.span) j (x+p.x) (y+p.y) (z+p.z) := by
  have hLen := old.aLen
  have hindex : n+2-j+p.addA=n+p.span-j := by omega
  have hs := LState.q_close p hp n3 (by omega) old
    (fun i hi _ => hseam i hi)
  rw [hindex] at hs
  exact hs

theorem Q_step {n j s x y z a b c : ℕ} (n3 : 3 ≤ n)
    (hs : qTransition s x y z a b c) (h : LFamily n j a b c) :
    JFamily (n+s) j x y z := by
  obtain ⟨old⟩ := h
  rcases hs with h|h|h
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    simpa [q4] using standard_Q n3 q4 q4_ok rfl (by decide)
      (fun i hi => by simp [q4]; omega) old
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    simpa [q5] using standard_Q n3 q5 q5_ok rfl (by decide)
      (fun i hi => by simp [q5]; omega) old
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    simpa [q6] using standard_Q n3 q6 q6_ok rfl (by decide)
      (fun i hi => by simp [q6]; omega) old

theorem ordinary_short {n k x y z : ℕ} (hn : 33 ≤ n) (hk : k ≤ n) (hg : n ≤ k+5)
    (hwt : 3*x+4*y+5*z+k=2*n) (hregular : y ≠ 0 ∨ z ≠ 0 ∨ x%2=0) :
    Nonempty (JState n k x y z) := by
  have h := regular_short_gap LFamily JFamily ordinary_L Q_step
    (n := n) (j := n-k) (x := x) (y := y) (z := z)
    hn (by omega) (by omega) hregular
  simpa [JFamily,show n-(n-k)=k by omega] using h

end WidthThreeSplice

namespace WidthThreeSplice

theorem Piece.small_checked (p : Piece) :
    p.cycles.all (fun c => decide (3 ≤ c.length ∧ c.Nodup ∧
      c.all (fun i => decide (i ≤ p.span+2))=true))=true := by
  cases p <;> decide

theorem Piece.span_bounds (p : Piece) : 5 ≤ p.span ∧ p.span ≤ 6 := by
  cases p <;> decide

theorem JState.grow {n k x y z : ℕ} (hn : 3 ≤ n) (p : Piece) (old : JState n k x y z) :
    Nonempty (JState (n+p.span) k (x+p.threes) (y+p.fours) (z+p.fives)) := by
  have bounds := p.span_bounds
  have hh := old.good old.ham (by simp)
  have hhbound : ∀ v ∈ old.ham, 3 ≤ v ∧ v ≤ n+2 := fun v hv =>
    ⟨old.high v hv,hh.bound v hv⟩
  obtain ⟨h,nd,hlen,hhigh,he,edges⟩ :=
    graft_decomposition hn p old.ham (cycleEdges old.other ++ old.small.flatMap cycleEdges)
      hh.unique old.hamLen hhbound old.boundary (by simpa only [List.append_assoc] using old.cover)
  let cs := old.small ++ shiftCycles n p.cycles
  refine ⟨⟨h,old.other,cs,hlen,old.otherLen,?_,?_,fun v hv => (hhigh v hv).1,he,?_,?_⟩⟩
  · intro c hm
    rcases List.mem_cons.mp hm with rfl|hm
    · exact ⟨by omega,nd,fun v hv => (hhigh v hv).2⟩
    rcases List.mem_cons.mp hm with rfl|hm
    · exact (old.good _ (by simp)).grow
    · apply shifted_small_good (fun c hc => old.good c (by simp [hc])) _ c hm
      intro d hd
      exact good_of_check (of_decide_eq_true ((List.all_eq_true.mp p.small_checked) d hd))
  · intro c hm
    rcases List.mem_cons.mp hm with rfl|hm
    · exact seam_of_high (fun v hv => (hhigh v hv).1)
    rcases List.mem_cons.mp hm with rfl|hm
    · exact seam_of_small (by omega) (old.good _ (by simp))
    · rcases List.mem_append.mp hm with ho|hp
      · exact seam_of_small (by omega) (old.good c (by simp [ho]))
      · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hp
        apply seam_of_high
        intro v hv
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
        omega
  · have hshort := (piece_valid p).2.2.2.2.2.2.2.2.1
    rw [cycleLengths_append,cycleLengths_shift,old.sizes,lengths_of_perm hshort,counts_add]
  · simpa only [cs,shiftCycles,List.flatMap_append,List.append_assoc] using edges

/-- With n at least twelve the recurrence also applies to a distinguished
triangle or pentagon. The weight is at least eighteen. -/
theorem choose_piece_from12 {n k x y z : ℕ} (hn : 12 ≤ n)
    (hgap : k+6 ≤ n) (hwt : 3*x+4*y+5*z+k=2*n) :
    ∃ (p : Piece) (a b c : ℕ),
      x=a+p.threes ∧ y=b+p.fours ∧ z=c+p.fives ∧
      6 ≤ n-p.span ∧ k ≤ n-p.span ∧
      3*a+4*b+5*c+k=2*(n-p.span) := by
  by_cases hz : 2 ≤ z
  · refine ⟨.twoFives,x,y,z-2,?_,?_,?_,?_,?_,?_⟩ <;>
      simp [Piece.threes,Piece.fours,Piece.fives,Piece.span] <;> omega
  by_cases hxyz : 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z
  · refine ⟨.mixed,x-1,y-1,z-1,?_,?_,?_,?_,?_,?_⟩ <;>
      simp [Piece.threes,Piece.fours,Piece.fives,Piece.span] <;> omega
  by_cases hy : 3 ≤ y
  · refine ⟨.threeFours,x,y-3,z,?_,?_,?_,?_,?_,?_⟩ <;>
      simp [Piece.threes,Piece.fours,Piece.fives,Piece.span] <;> omega
  · have hx : 4 ≤ x := by omega
    refine ⟨.fourThrees,x-4,y,z,?_,?_,?_,?_,?_,?_⟩ <;>
      simp [Piece.threes,Piece.fours,Piece.fives,Piece.span] <;> omega

end WidthThreeSplice

namespace WidthThreeSplice

def OddOpen (j p : ℕ) : Prop :=
  ∃ s : LState (4+5*j+6*p) (5+4*j+6*p) (2+2*j+2*p) 0 0, 0 ∉ s.a

theorem odd_five_loop (j : ℕ) : OddOpen j 0 := by
  induction j with
  | zero => exact startOdd
  | succ j ih =>
    obtain ⟨old,ho⟩ := ih
    obtain ⟨new,hlow⟩ := LState.p_step_preserves_low p5odd p5odd_ok (by omega) old
    have hnew : 0 ∉ new.a := fun h => ho (hlow 0 (by omega) h)
    have h : ∃ s : LState ((4+5*j)+5) ((5+4*j)+4) ((2+2*j)+2) 0 0, 0 ∉ s.a :=
      ⟨new,hnew⟩
    unfold OddOpen
    rw [show 4+5*(j+1)+6*0=4+5*j+5 by omega,
        show 5+4*(j+1)+6*0=5+4*j+4 by omega,
        show 2+2*(j+1)+2*0=2+2*j+2 by omega]
    exact h

theorem odd_six_loop (j p : ℕ) : OddOpen j p := by
  induction p with
  | zero => exact odd_five_loop j
  | succ p ih =>
    obtain ⟨old,ho⟩ := ih
    obtain ⟨new,hlow⟩ := LState.p_step_preserves_low p6odd p6odd_ok (by omega) old
    have hnew : 0 ∉ new.a := fun h => ho (hlow 0 (by omega) h)
    have h : ∃ s : LState ((4+5*j+6*p)+6) ((5+4*j+6*p)+6)
        ((2+2*j+2*p)+2) 0 0, 0 ∉ s.a := ⟨new,hnew⟩
    unfold OddOpen
    rw [show 4+5*j+6*(p+1)=4+5*j+6*p+6 by omega,
        show 5+4*j+6*(p+1)=5+4*j+6*p+6 by omega,
        show 2+2*j+2*(p+1)=2+2*j+2*p+2 by omega]
    exact h

theorem odd_short {n k x : ℕ} (hn : 33 ≤ n) (hk : k ≤ n) (hg : n ≤ k+5)
    (hwt : 3*x+k=2*n) (ho : x%2=1) :
    Nonempty (JState n k x 0 0) := by
  obtain ⟨j,p,_,rfl,rfl,rfl⟩ := odd_triangle_parameters hn hk hg hwt ho
  obtain ⟨old,hlow⟩ := odd_six_loop j p
  have hclose := LState.q_close qodd qodd_ok (by omega) (by
    change 3 ≤ 5+4*j+6*p+4
    omega) old (fun i hi hm => by
      have hi0 : i ≠ 0 := fun he => hlow (he ▸ hm)
      simp [qodd]
      omega)
  change Nonempty (JState (4+5*j+6*p+5) (5+4*j+6*p+4)
    (2+2*j+2*p+1) 0 0) at hclose
  rw [show 4+5*j+6*p+5=9+5*j+6*p by omega,
      show 5+4*j+6*p+4=9+4*j+6*p by omega,
      show 2+2*j+2*p+1=3+2*j+2*p by omega] at hclose
  exact hclose


end WidthThreeSplice

namespace WidthThreeSplice.SmallExisting

def table0 : List ShortRow := [
  ⟨6, 3, 0, 1, 1, [[1, 2, 3, 0], [3, 5, 2, 4, 1]], [8, 5, 7, 4, 3, 6], [5, 6, 4]⟩,
  ⟨6, 3, 3, 0, 0, [[0, 1, 3], [1, 2, 4], [4, 5, 6]], [6, 3, 4, 7, 5, 8], [2, 3, 5]⟩,
  ⟨6, 5, 1, 1, 0, [[1, 3, 2, 4], [4, 5, 6]], [6, 3, 4, 7, 5, 8], [2, 1, 0, 3, 5]⟩,
  ⟨7, 3, 1, 2, 0, [[1, 3, 0], [2, 5, 4, 1], [3, 6, 4, 2]], [9, 6, 8, 5, 3, 4, 7], [6, 7, 5]⟩,
  ⟨7, 3, 2, 0, 1, [[1, 3, 0], [2, 4, 1], [3, 6, 4, 5, 2]], [9, 6, 8, 5, 3, 4, 7], [6, 7, 5]⟩,
  ⟨7, 5, 0, 1, 1, [[0, 1, 4, 2, 3], [4, 5, 7, 6]], [7, 4, 3, 5, 8, 6, 9], [2, 1, 3, 6, 5]⟩,
  ⟨7, 5, 3, 0, 0, [[1, 2, 3], [2, 4, 5], [5, 6, 7]], [7, 4, 3, 5, 8, 6, 9], [3, 0, 1, 4, 6]⟩,
  ⟨8, 3, 0, 2, 1, [[1, 2, 3, 0], [3, 5, 2, 4, 1], [6, 5, 7, 4]], [10, 7, 9, 6, 3, 4, 5, 8], [7, 8, 6]⟩,
  ⟨8, 3, 1, 0, 2, [[0, 1, 4, 2, 3], [1, 2, 5, 6, 3], [6, 7, 8]], [8, 5, 3, 4, 6, 9, 7, 10], [4, 5, 7]⟩,
  ⟨8, 3, 3, 1, 0, [[0, 1, 3], [1, 2, 4], [2, 3, 6, 5], [6, 7, 8]], [8, 5, 3, 4, 6, 9, 7, 10], [4, 5, 7]⟩,
  ⟨8, 5, 1, 2, 0, [[0, 1, 2, 3], [2, 4, 5], [5, 6, 8, 7]], [8, 5, 3, 4, 6, 9, 7, 10], [3, 1, 4, 7, 6]⟩,
  ⟨8, 5, 2, 0, 1, [[0, 1, 3], [1, 2, 4], [4, 5, 6, 8, 7]], [8, 5, 3, 4, 6, 9, 7, 10], [2, 3, 6, 7, 5]⟩
]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
theorem table0_ok : table0.all ShortRow.check = true := by rfl

def table1 : List ShortRow := [
  ⟨9, 3, 0, 0, 3, [[1, 4, 2, 3, 0], [2, 5, 6, 3, 1], [5, 8, 6, 7, 4]], [11, 8, 10, 7, 5, 3, 4, 6, 9], [8, 9, 7]⟩,
  ⟨9, 3, 1, 3, 0, [[1, 3, 0], [2, 5, 4, 1], [3, 6, 4, 2], [7, 6, 8, 5]], [11, 8, 10, 7, 4, 3, 5, 6, 9], [8, 9, 7]⟩,
  ⟨9, 3, 2, 1, 1, [[0, 1, 2, 3], [1, 3, 5, 2, 4], [4, 6, 7], [7, 8, 9]], [9, 6, 3, 4, 5, 7, 10, 8, 11], [5, 6, 8]⟩,
  ⟨9, 3, 5, 0, 0, [[0, 1, 3], [1, 2, 4], [2, 3, 5], [4, 6, 7], [7, 8, 9]], [9, 6, 3, 4, 5, 7, 10, 8, 11], [5, 6, 8]⟩,
  ⟨9, 5, 0, 2, 1, [[0, 1, 2, 3], [1, 3, 6, 5, 4], [6, 7, 9, 8]], [9, 6, 4, 3, 5, 7, 10, 8, 11], [4, 2, 5, 8, 7]⟩,
  ⟨9, 5, 1, 0, 2, [[0, 1, 4, 2, 3], [1, 2, 5, 6, 3], [7, 8, 9]], [9, 6, 4, 3, 5, 7, 10, 8, 11], [5, 4, 7, 6, 8]⟩,
  ⟨9, 5, 3, 1, 0, [[0, 1, 3], [1, 2, 4], [2, 3, 5], [6, 7, 9, 8]], [9, 6, 3, 4, 5, 7, 10, 8, 11], [4, 6, 5, 8, 7]⟩,
  ⟨10, 3, 0, 3, 1, [[1, 2, 3, 0], [3, 6, 5, 4, 1], [4, 7, 5, 2], [8, 7, 9, 6]], [12, 9, 11, 8, 5, 3, 4, 6, 7, 10], [9, 10, 8]⟩,
  ⟨10, 3, 1, 1, 2, [[1, 3, 0], [2, 5, 7, 4, 1], [3, 6, 5, 4, 2], [8, 7, 9, 6]], [12, 9, 11, 8, 5, 3, 4, 6, 7, 10], [9, 10, 8]⟩,
  ⟨10, 3, 3, 2, 0, [[1, 3, 0], [2, 4, 1], [3, 6, 5, 2], [5, 7, 4], [8, 7, 9, 6]], [12, 9, 11, 8, 5, 3, 4, 6, 7, 10], [9, 10, 8]⟩,
  ⟨10, 3, 4, 0, 1, [[1, 3, 0], [2, 4, 1], [3, 5, 2], [5, 7, 8, 6, 4], [7, 9, 6]], [12, 9, 11, 8, 5, 6, 3, 4, 7, 10], [9, 10, 8]⟩,
  ⟨10, 5, 0, 0, 3, [[0, 1, 4, 2, 3], [1, 2, 5, 6, 3], [6, 7, 8, 10, 9]], [10, 7, 5, 3, 4, 6, 8, 11, 9, 12], [4, 5, 8, 9, 7]⟩
]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
theorem table1_ok : table1.all ShortRow.check = true := by rfl

def table2 : List ShortRow := [
  ⟨10, 5, 1, 3, 0, [[0, 1, 3], [1, 2, 3, 4], [2, 4, 6, 5], [7, 8, 10, 9]], [10, 7, 4, 5, 3, 6, 8, 11, 9, 12], [5, 7, 6, 9, 8]⟩,
  ⟨10, 5, 2, 1, 1, [[0, 1, 3], [1, 2, 4], [2, 3, 6, 5], [6, 7, 8, 10, 9]], [10, 7, 5, 3, 4, 6, 8, 11, 9, 12], [4, 5, 8, 9, 7]⟩,
  ⟨10, 5, 5, 0, 0, [[1, 3, 0], [2, 4, 1], [3, 5, 2], [7, 9, 6], [9, 10, 8]], [12, 9, 11, 8, 5, 6, 3, 4, 7, 10], [5, 7, 8, 6, 4]⟩,
  ⟨11, 3, 0, 1, 3, [[1, 2, 3, 0], [3, 5, 2, 4, 1], [6, 8, 9, 7, 4], [6, 7, 10, 8, 5]], [13, 10, 12, 9, 6, 3, 4, 5, 7, 8, 11], [10, 11, 9]⟩,
  ⟨11, 3, 1, 4, 0, [[1, 2, 3, 0], [3, 5, 4, 1], [4, 6, 5, 2], [7, 8, 6], [9, 8, 10, 7]], [13, 10, 12, 9, 6, 3, 4, 7, 5, 8, 11], [10, 11, 9]⟩,
  ⟨11, 3, 2, 2, 1, [[1, 2, 3, 0], [3, 5, 2, 4, 1], [6, 7, 4], [6, 8, 5], [9, 8, 10, 7]], [13, 10, 12, 9, 6, 3, 4, 5, 7, 8, 11], [10, 11, 9]⟩,
  ⟨11, 3, 3, 0, 2, [[1, 3, 0], [2, 4, 1], [3, 5, 2], [6, 8, 9, 7, 4], [6, 7, 10, 8, 5]], [13, 10, 12, 9, 6, 3, 4, 5, 7, 8, 11], [10, 11, 9]⟩,
  ⟨11, 3, 5, 1, 0, [[1, 3, 0], [2, 4, 1], [3, 5, 2], [6, 7, 4], [6, 8, 5], [9, 8, 10, 7]], [13, 10, 12, 9, 6, 3, 4, 5, 7, 8, 11], [10, 11, 9]⟩,
  ⟨11, 5, 0, 3, 1, [[1, 2, 3, 0], [3, 5, 4, 1], [4, 6, 5, 2], [7, 9, 10, 8, 6]], [13, 10, 12, 9, 6, 3, 4, 7, 5, 8, 11], [8, 9, 11, 10, 7]⟩,
  ⟨11, 5, 1, 1, 2, [[0, 1, 2, 3], [1, 3, 5, 2, 4], [4, 6, 7], [7, 8, 9, 11, 10]], [11, 8, 6, 3, 4, 5, 7, 9, 12, 10, 13], [5, 6, 9, 10, 8]⟩,
  ⟨11, 5, 3, 2, 0, [[0, 1, 3], [1, 2, 4], [2, 3, 6, 5], [6, 7, 8, 9], [9, 10, 11]], [11, 8, 6, 4, 3, 5, 7, 9, 12, 10, 13], [7, 4, 5, 8, 10]⟩,
  ⟨11, 5, 4, 0, 1, [[0, 1, 3], [1, 2, 4], [2, 3, 5], [4, 6, 7], [7, 8, 9, 11, 10]], [11, 8, 6, 3, 4, 5, 7, 9, 12, 10, 13], [5, 6, 9, 10, 8]⟩
]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
theorem table2_ok : table2.all ShortRow.check = true := by rfl

def table : List ShortRow := table0++table1++table2
theorem table_ok : table.all ShortRow.check = true := by
  simp [table,List.all_append,table0_ok,table1_ok,table2_ok]

def keys : List ShortKey :=
  (List.range 6).flatMap fun i =>
    let n := 6+i
    [3,5].flatMap fun k =>
      (List.range 8).flatMap fun x =>
        (List.range 6).filterMap fun y =>
          let z := (2*n-(3*x+4*y+k))/5
          if 3*x+4*y+5*z+k=2*n then some (n,k,x,y,z) else none

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
theorem table_exact : table.map ShortRow.key = keys := by rfl

theorem use {n k x y z : ℕ} (hn : 6 ≤ n) (hn11 : n ≤ 11)
    (hk : k=3∨k=5) (hwt : 3*x+4*y+5*z+k=2*n) :
    ∃ r : ShortRow, r.key = (n,k,x,y,z) ∧ r.Valid := by
  have hmem : (n,k,x,y,z) ∈ keys := by
    unfold keys
    apply List.mem_flatMap.mpr
    refine ⟨n-6,List.mem_range.mpr (by omega),?_⟩
    rw [show 6+(n-6)=n by omega]
    apply List.mem_flatMap.mpr
    refine ⟨k,by simpa using hk,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨x,List.mem_range.mpr (by omega),?_⟩
    apply List.mem_filterMap.mpr
    refine ⟨y,List.mem_range.mpr (by omega),?_⟩
    have hZ : (2*n-(3*x+4*y+k))/5=z := by omega
    simp [hZ,hwt]
  rw [←table_exact] at hmem
  obtain ⟨r,hr,hkey⟩ := List.mem_map.mp hmem
  exact ⟨r,hkey,ShortRow.ofCheck ((List.all_eq_true.mp table_ok) r hr)⟩

end WidthThreeSplice.SmallExisting

namespace WidthThreeSplice

theorem noSeam_sound {n : ℕ} {c : List ℕ} (h : noSeam n c=true) : SeamFree n c := by
  intro i hi hs hbad
  have hm : i ∈ [0,1,2] := by simp; omega
  have hx := (List.all_eq_true.mp h) i hm
  simp [hs,hbad] at hx

private theorem shortRow_state (r : ShortRow) (hr : r.Valid) :
    Nonempty (JState r.n r.k r.x r.y r.z) := by
  obtain ⟨⟨hh,ho,he,hHigh,hAll⟩,hlen,hcov⟩ := hr
  have hprops (c : List ℕ) (hc : c ∈ r.ham::r.other::r.small) :
      (3 ≤ c.length ∧ c.Nodup) ∧ noSeam r.n c=true := by
    have hgood := (List.all_eq_true.mp hAll) c hc
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using hgood
  refine ⟨⟨r.ham,r.other,r.small,hh,ho,?_,?_,?_,he,lengths_of_perm hlen,?_⟩⟩
  · intro c hc
    have hh := (hprops c hc).1
    exact ⟨hh.1,hh.2,covering_cycle_bounded _ _ hcov c hc⟩
  · intro c hc
    exact noSeam_sound (hprops c hc).2
  · intro i hi
    exact of_decide_eq_true ((List.all_eq_true.mp hHigh) i hi)
  · simpa only [ShortRow.edges,List.flatMap_cons,List.append_assoc] using hcov

theorem use_row {n k x y z : ℕ}
    (h : ∃ r : ShortRow, r.key=(n,k,x,y,z) ∧ r.Valid) : Nonempty (JState n k x y z) := by
  obtain ⟨r,keys,ok⟩ := h
  have ht := congrArg (fun q : ShortKey => Nonempty (JState q.1 q.2.1 q.2.2.1
    q.2.2.2.1 q.2.2.2.2)) keys
  exact Eq.mp ht (shortRow_state r ok)

/-- Long gaps subtract a checked R piece. Ordinary and all-triangle short
gaps close using the two L-path constructions. The small initial cases
are from the already generated finite data. -/
theorem all_J {n k x y z : ℕ} (hn : 6 ≤ n) (hk : (k=3∨k=5) ∨ 6 ≤ k)
    (hkn : k ≤ n) (hw : 3*x+4*y+5*z+k=2*n) : Nonempty (JState n k x y z) := by
  by_cases hg : 12 ≤ n ∧ k+6 ≤ n
  · obtain ⟨p,a,b,c,hx,hy,hz,hmin,hmax,hwt⟩ := choose_piece_from12 hg.1 hg.2 hw
    obtain ⟨old⟩ := all_J (n := n-p.span) hmin hk hmax hwt
    have hj := JState.grow (by omega) p old
    have hp := p.span_bounds
    simpa only [show n-p.span+p.span=n by omega,←hx,←hy,←hz] using hj
  · by_cases k6 : 6 ≤ k
    · have short : n ≤ k+5 := by omega
      by_cases n32 : n ≤ 32
      · exact use_row (short_gap_6_32 hn n32 k6 hkn short hw)
      · by_cases hregular : y ≠ 0∨z ≠ 0∨x%2=0
        · exact ordinary_short (by omega) hkn short hw hregular
        · have hy : y=0 := by omega
          have hz : z=0 := by omega
          subst y z
          exact odd_short (by omega) hkn short (by omega) (by omega)
    · have hk' : k=3∨k=5 := hk.resolve_right k6
      have hn11 : n ≤ 11 := by omega
      exact use_row (SmallExisting.use hn hn11 hk' hw)
termination_by n
decreasing_by
  have hp := p.span_bounds
  omega

end WidthThreeSplice

namespace WidthThreeRegistered
open Multiset

theorem designated_lengths_restricted {n x y z : ℕ} {E : Multiset ℕ}
    (hn : 18 ≤ n) (hc : E.card ≤ 1)
    (he : ∀ k ∈ E, 6 ≤ k ∧ k < n)
    (hs : (small x y z + E + replicate 1 n).sum = 3*n) :
    (E = 0 ∧ x = 0 ∧ z = 0 ∧ y = n/2) ∨
    ∃ k x' y' z', ((k=3∨k=5)∨6 ≤ k) ∧ k ≤ n ∧
      3*x'+4*y'+5*z'+k=2*n ∧ small x y z + E = small x' y' z' + {k} := by
  have hsum : 3*x+4*y+5*z+E.sum=2*n := by
    simp [sum_add, small_sum] at hs
    omega
  by_cases hzero : E=0
  · subst E
    simp at hsum
    by_cases hx : 0 < x
    · refine Or.inr ⟨3,x-1,y,z,by omega,by omega,by omega,?_⟩
      conv_lhs => rw [show x = (x-1)+1 by omega]
      simp only [small, replicate_add, replicate_one, add_zero]
      ac_rfl
    by_cases hz : 0 < z
    · refine Or.inr ⟨5,x,y,z-1,by omega,by omega,by omega,?_⟩
      conv_lhs => rw [show z = (z-1)+1 by omega]
      simp only [small, replicate_add, replicate_one, add_zero]
      ac_rfl
    · exact Or.inl ⟨rfl,by omega,by omega,by omega⟩
  · have hc1 : E.card = 1 := by
      have hpos : E.card ≠ 0 := fun h => hzero (card_eq_zero.mp h)
      omega
    obtain ⟨k,rfl⟩ := card_eq_one.mp hc1
    have hk := he k (by simp)
    simp at hsum
    exact Or.inr ⟨k,x,y,z,by omega,by omega,hsum,rfl⟩


end WidthThreeRegistered

namespace WidthThreeSplice

structure StripFamily (n : ℕ) (m : Multiset ℕ) (cs : List (List ℕ)) : Prop where
  good : ∀ c ∈ cs, GoodCycle n c
  seams : ∀ c ∈ cs, SeamFree n c
  lengths : cycleLengths cs=m
  cover : (cs.flatMap cycleEdges).Perm (stripEdges n)

theorem strip_for_registered_lengths {n x y z : ℕ} (hn : 18 ≤ n) (hev : Even n)
    (E : Multiset ℕ) (hc : E.card ≤ 1) (he : ∀ k ∈ E, 6 ≤ k ∧ k<n)
    (hw : (counts x y z+E+Multiset.replicate 1 n).sum=3*n) :
    ∃ cs, StripFamily n (counts x y z+E+Multiset.replicate 1 n) cs := by
  rcases WidthThreeRegistered.designated_lengths_restricted hn hc he hw with
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨k,a,b,c,hk,hkn,hwt,hcounts⟩
  · obtain ⟨h,cs,hd,hl,hbound,hb,hcnt,hs,hedges⟩ :=
      all_fours (by omega : 12 ≤ n) (Nat.even_iff.mp hev)
    have hf : cs.map List.length = List.replicate cs.length 4 := by
      apply List.eq_replicate_iff.mpr
      refine ⟨by simp,?_⟩
      intro i hi
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hi
      exact (hs q hq).1
    refine ⟨h::cs,⟨?_,?_,?_,?_⟩⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · exact ⟨by omega,hd,fun v hv => (hbound v hv).2⟩
      · obtain ⟨hl,hnod,hu,_⟩ := hs q hq
        exact ⟨by omega,hnod,hu⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · exact seam_of_high (fun v hv => (hbound v hv).1)
      · exact (hs q hq).2.2.2
    · unfold cycleLengths
      rw [List.map_cons,hl]
      change n ::ₘ ((List.map List.length cs : List ℕ) : Multiset ℕ) = _
      rw [← Multiset.singleton_add,hf,Multiset.coe_replicate,hcnt]
      simp [counts,WidthThreeRegistered.small,add_comm]
    · simpa only [List.flatMap_cons] using hedges
  · obtain ⟨s⟩ := all_J (by omega) hk hkn hwt
    refine ⟨s.ham::s.other::s.small,⟨s.good,s.seams,?_,?_⟩⟩
    · rw [hcounts]
      unfold cycleLengths
      rw [List.map_cons,List.map_cons,s.hamLen,s.otherLen]
      change n ::ₘ (k ::ₘ ((List.map List.length s.small : List ℕ) : Multiset ℕ)) = _
      rw [← Multiset.singleton_add,← Multiset.singleton_add]
      change {n}+({k}+cycleLengths s.small) = _
      rw [s.sizes]
      simp only [Multiset.replicate_one]
      ac_rfl
    · simpa only [List.flatMap_cons,List.append_assoc] using s.cover

end WidthThreeSplice

/-!
Graph projection used in the last step of Lemma 9 of Bryant, Horsley and
Pettersson, arXiv:1204.3709. The strip has vertices 0 through n+2. Only the
three pairs (i,n+i) are identified. This file checks cycle preservation;
it does not assert that the required strip decompositions exist.
-/

namespace WidthThreeProjection

open SimpleGraph
open scoped Sym2

/-- Injectivity on this walk's support suffices, even for a noninjective graph map. -/
theorem isCycle_map_of_injOn_support {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H)
    {v : V} (p : G.Walk v v) (hp : p.IsCycle)
    (hf : Set.InjOn f {x | x ∈ p.support}) :
    (p.map f).IsCycle := by
  apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  refine ⟨?_, by simpa using hp.three_le_length⟩
  rw [Walk.isPath_def, Walk.support_tail_of_not_nil, Walk.support_map, ← List.map_tail]
  · exact hp.support_nodup.map_on fun x hx y hy hxy =>
      hf (List.mem_of_mem_tail hx) (List.mem_of_mem_tail hy) hxy
  · exact fun h => hp.not_nil ((Walk.nil_map_iff f).mp h)

/-- Reduction modulo the strip length identifies only the three seam pairs. -/
theorem mod_eq_imp_eq_or_seam {n : ℕ} (hn : 3 ≤ n) (a b : Fin (n + 3))
    (heq : a.val % n = b.val % n) :
    a = b ∨
      (a.val < 3 ∧ b.val = n + a.val) ∨
      (b.val < 3 ∧ a.val = n + b.val) := by
  have hn0 : 0 < n := by omega
  have ha := Nat.mod_add_div a.val n
  have hb := Nat.mod_add_div b.val n
  have ha2 : a.val / n < 2 := (Nat.div_lt_iff_lt_mul hn0).2 (by
    have := a.isLt
    omega)
  have hb2 : b.val / n < 2 := (Nat.div_lt_iff_lt_mul hn0).2 (by
    have := b.isLt
    omega)
  have ha01 := Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_lt_succ ha2)
  have hb01 := Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_lt_succ hb2)
  have haLt := a.isLt
  have hbLt := b.isLt
  rcases ha01 with ha0 | ha1 <;> rcases hb01 with hb0 | hb1
  · simp only [ha0, hb0, Nat.mul_zero, Nat.add_zero] at ha hb
    exact Or.inl (Fin.ext (by omega))
  · simp only [ha0, hb1, Nat.mul_zero, Nat.mul_one, Nat.add_zero] at ha hb
    exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · simp only [ha1, hb0, Nat.mul_zero, Nat.mul_one, Nat.add_zero] at ha hb
    exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · simp only [ha1, hb1, Nat.mul_one] at ha hb
    exact Or.inl (Fin.ext (by omega))

/-- A cycle avoiding opposite sides of each seam survives reduction modulo n. -/
theorem isCycle_of_no_seam {n : ℕ} (hn : 3 ≤ n) {W : Type*}
    {G : SimpleGraph (Fin (n + 3))} {H : SimpleGraph W} (f : G →g H)
    (code : W → ℕ) (hcode : ∀ i : Fin (n + 3), code (f i) = i.val % n)
    {v : Fin (n + 3)} (p : G.Walk v v) (hp : p.IsCycle)
    (hseam : ∀ a b : Fin (n + 3), a ∈ p.support → b ∈ p.support →
      a.val < 3 → b.val ≠ n + a.val) :
    (p.map f).IsCycle := by
  refine isCycle_map_of_injOn_support f p hp ?_
  intro a ha b hb hab
  have eqmod : a.val % n = b.val % n := by
    simpa only [hcode] using congrArg code hab
  rcases mod_eq_imp_eq_or_seam hn a b eqmod with eq | ⟨ha3, hbEq⟩ | ⟨hb3, haEq⟩
  · exact eq
  · exact (hseam a b ha hb ha3 hbEq).elim
  · exact (hseam b a hb ha hb3 haEq).elim

/-- An undirected edge of the cycle with forward steps 1, 2, or 3 has only
one such forward orientation and step when n is at least 7. -/
theorem small_forward_step_unique {n a b k l : ℕ}
    (hn : 7 ≤ n) (ha : a < n) (hb : b < n)
    (hk : 1 ≤ k ∧ k ≤ 3) (hl : 1 ≤ l ∧ l ≤ 3)
    (he : s(a, (a + k) % n) = s(b, (b + l) % n)) :
    a = b ∧ k = l := by
  have mod_step (u v : ℕ) (hu : u < n) (hv : v ≤ 3) :
      (u + v) % n = if u + v < n then u + v else u + v - n := by
    split
    · exact Nat.mod_eq_of_lt (by assumption)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [Sym2.eq_iff, mod_step a k ha hk.2, mod_step b l hb hl.2] at he
  rcases he with ⟨hab, hv⟩ | ⟨hab, hv⟩
  · refine ⟨hab, ?_⟩
    split at hv <;> split at hv <;> omega
  · split at hab <;> split at hv <;> omega

/-- The initial endpoint in the paper's strip indexing. Step 2 starts
at i+1, while steps 1 and 3 start at i. -/
def stripStart {n : ℕ} (p : Fin n × Fin 3) : ℕ :=
  p.1.val + if p.2.val = 1 then 1 else 0

/-- The undirected image of the paper edge, after identifying residues modulo n. -/
def stripProjectedEdge {n : ℕ} (p : Fin n × Fin 3) : Sym2 ℕ :=
  s(stripStart p % n, (stripStart p + (p.2.val + 1)) % n)

private theorem increment_mod_inj {n a b : ℕ}
    (ha : a < n) (hb : b < n) (h : (a + 1) % n = (b + 1) % n) : a = b := by
  have hreduce (u : ℕ) (hu : u < n) :
      (u + 1) % n = if u + 1 < n then u + 1 else 0 := by
    split
    · exact Nat.mod_eq_of_lt (by assumption)
    · have hnext : u + 1 = n := by omega
      rw [hnext, Nat.mod_self]
  rw [hreduce a ha, hreduce b hb] at h
  split at h <;> split at h <;> omega

/-- Distinct strip edges project to distinct undirected edges. -/
theorem stripProjectedEdge_injective {n : ℕ} (hn : 7 ≤ n) :
    Function.Injective (@stripProjectedEdge n) := by
  intro p q h
  have hn0 : 0 < n := by omega
  have hp := p.2.isLt
  have hq := q.2.isLt
  change s(stripStart p % n, (stripStart p + (p.2.val + 1)) % n) =
    s(stripStart q % n, (stripStart q + (q.2.val + 1)) % n) at h
  rw [← Nat.mod_add_mod (stripStart p) n (p.2.val + 1),
      ← Nat.mod_add_mod (stripStart q) n (q.2.val + 1)] at h
  obtain ⟨hstart, hstep⟩ := small_forward_step_unique hn
    (Nat.mod_lt _ hn0) (Nat.mod_lt _ hn0) (by omega) (by omega) h
  have hd : p.2 = q.2 := Fin.ext (by omega)
  refine Prod.ext (Fin.ext ?_) hd
  simp only [stripStart, hd] at hstart
  by_cases he : q.2.val = 1
  · simp only [he, if_pos] at hstart
    exact increment_mod_inj p.1.isLt q.1.isLt hstart
  · simpa [he, Nat.mod_eq_of_lt p.1.isLt, Nat.mod_eq_of_lt q.1.isLt] using hstart

/-- Every forward step edge of the desired circulant has exactly one
preimage among the indexed strip edges. -/
theorem existsUnique_stripProjectedEdge {n a k : ℕ}
    (hn : 7 ≤ n) (ha : a < n) (hk : 1 ≤ k ∧ k ≤ 3) :
    ∃! p : Fin n × Fin 3, stripProjectedEdge p = s(a, (a + k) % n) := by
  let d : Fin 3 := ⟨k - 1, by omega⟩
  have hd : d.val + 1 = k := by
    dsimp [d]
    omega
  obtain ⟨i, hi⟩ : ∃ i : Fin n, stripStart (i, d) % n = a := by
    by_cases he : d.val = 1
    · by_cases hzero : a = 0
      · refine ⟨⟨n - 1, by omega⟩, ?_⟩
        simp only [stripStart, he, if_pos]
        rw [show n - 1 + 1 = n by omega, Nat.mod_self, hzero]
      · refine ⟨⟨a - 1, by omega⟩, ?_⟩
        simp only [stripStart, he, if_pos]
        rw [show a - 1 + 1 = a by omega, Nat.mod_eq_of_lt ha]
    · refine ⟨⟨a, ha⟩, ?_⟩
      simpa [stripStart, he] using Nat.mod_eq_of_lt ha
  have h : stripProjectedEdge (i, d) = s(a, (a + k) % n) := by
    change s(stripStart (i, d) % n, (stripStart (i, d) + (d.val + 1)) % n) = _
    rw [← Nat.mod_add_mod (stripStart (i, d)) n, hi, hd]
  exact ⟨(i, d), h, fun q hq => stripProjectedEdge_injective hn (hq.trans h.symm)⟩


end WidthThreeProjection

namespace WidthThreeSplice

open SimpleGraph
open scoped Sym2 Fin.NatCast

def widthThree (n : ℕ) [NeZero n] : SimpleGraph (Fin n) :=
  circulantGraph {d : Fin n | d.val ∈ Finset.Icc 1 3}

def projectEdge (n : ℕ) [NeZero n] (e : Edge) : Sym2 (Fin n) :=
  s((e.1 : Fin n),(e.2 : Fin n))

def indexedStrip (n : ℕ) : List (Fin n×Fin 3) :=
  (List.finRange n).product (List.finRange 3)

def fromIndex {n : ℕ} (p : Fin n×Fin 3) : Edge :=
  (WidthThreeProjection.stripStart p, WidthThreeProjection.stripStart p + (p.2.val+1))

private theorem finRange_vals (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

theorem indexedStrip_maps (n : ℕ) : (indexedStrip n).map fromIndex = stripEdges n := by
  unfold indexedStrip List.product stripEdges
  rw [← finRange_vals]
  simp only [List.map_flatMap,List.flatMap_map,List.map_map]
  have hrow (i : Fin n) :
      (List.finRange 3).map (fun d => fromIndex (i,d)) = stripRow i.val := by
    rw [show List.finRange 3 = [0,1,2] by decide]
    simp [fromIndex,WidthThreeProjection.stripStart,stripRow,Nat.add_assoc]
  simp only [Function.comp_def,hrow]

theorem indexedEdge_map {n : ℕ} [NeZero n] (p : Fin n×Fin 3) :
    Sym2.map Fin.val (projectEdge n (fromIndex p)) =
      WidthThreeProjection.stripProjectedEdge p := by
  simp only [projectEdge,Sym2.map_mk,Fin.val_natCast,fromIndex,
    WidthThreeProjection.stripProjectedEdge]

theorem projectedStrip_nodup {n : ℕ} [NeZero n] (hn : 7 ≤ n) :
    ((stripEdges n).map (projectEdge n)).Nodup := by
  rw [←indexedStrip_maps,List.map_map]
  have htag : (indexedStrip n).Nodup :=
    List.Nodup.product (List.nodup_finRange _) (List.nodup_finRange _)
  apply htag.map
  intro a b hab
  exact WidthThreeProjection.stripProjectedEdge_injective hn
    ((indexedEdge_map a).symm.trans
      ((congrArg (Sym2.map Fin.val) hab).trans (indexedEdge_map b)))

private theorem cast_val_back {n : ℕ} [NeZero n] (u : Fin n) : (u.val : Fin n)=u :=
  Fin.ext (by rw [Fin.val_natCast,Nat.mod_eq_of_lt u.isLt])

theorem widthThree_step {n : ℕ} [NeZero n] (hn : 7 ≤ n) (i d : ℕ) (hd : 1 ≤ d ∧ d ≤ 3) :
    (widthThree n).Adj (i : Fin n) ((i+d : ℕ) : Fin n) := by
  have dval : (d : Fin n).val=d := by rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
  have hsub : ((i+d : ℕ) : Fin n)-(i : Fin n)=(d : Fin n) := by
    rw [Nat.cast_add,add_comm,add_sub_cancel_right]
  have hne : (i : Fin n) ≠ ((i+d : ℕ) : Fin n) := by
    intro eq
    rw [←eq,sub_self] at hsub
    have hv := congrArg Fin.val hsub
    rw [dval] at hv
    have hzero : (0 : Fin n).val=0 := rfl
    omega
  unfold widthThree
  rw [circulantGraph_adj]
  refine ⟨hne, Or.inr ?_⟩
  simp only [Set.mem_ofPred_eq,Finset.mem_Icc,hsub,dval]
  exact hd

theorem projectedStrip_covers {n : ℕ} [NeZero n] (hn : 7 ≤ n) (u v : Fin n) :
    s(u,v) ∈ (stripEdges n).map (projectEdge n) ↔ (widthThree n).Adj u v := by
  rw [←indexedStrip_maps,List.map_map]
  constructor
  · intro hm
    obtain ⟨p,hp,he⟩ := List.mem_map.mp hm
    have hh := widthThree_step hn (WidthThreeProjection.stripStart p) (p.2.val+1) (by
      have := p.2.isLt
      omega)
    change s((WidthThreeProjection.stripStart p : Fin n),
       ((WidthThreeProjection.stripStart p + (p.2.val+1) : ℕ) : Fin n))=s(u,v) at he
    rcases Sym2.eq_iff.mp he with ⟨h1,h2⟩|⟨h1,h2⟩
    · simpa only [h1,h2] using hh
    · simpa only [h1,h2] using hh.symm
  · have fwd (u v : Fin n) (h : 1 ≤ (v-u).val ∧ (v-u).val ≤ 3) :
        s(u,v) ∈ (indexedStrip n).map (projectEdge n ∘ fromIndex) := by
      obtain ⟨p,hp,huniq⟩ := WidthThreeProjection.existsUnique_stripProjectedEdge hn u.isLt h
      have hEnd : ((u.val+(v-u).val : ℕ) : Fin n)=v := by
        rw [Nat.cast_add,cast_val_back,cast_val_back,add_comm,sub_add_cancel]
      have hV := congrArg Fin.val hEnd
      rw [Fin.val_natCast] at hV
      apply List.mem_map.mpr
      refine ⟨p,?_,?_⟩
      · cases p with
        | mk a b => exact List.mem_product.mpr ⟨by simp,by simp⟩
      · apply Sym2.map.injective Fin.val_injective
        simp only [Function.comp_apply,indexedEdge_map,Sym2.map_mk]
        rw [hp,hV]
    intro h
    change (circulantGraph _).Adj u v at h
    rw [circulantGraph_adj] at h
    rcases h.2 with h|h
    · have hs := fwd v u (Finset.mem_Icc.mp h)
      simpa [Sym2.eq_swap] using hs
    · exact fwd u v (Finset.mem_Icc.mp h)

end WidthThreeSplice

namespace WidthThreeSplice
open SimpleGraph
open scoped Sym2 Fin.NatCast

theorem cast_inj_on_seam_free {n : ℕ} [NeZero n] (hn : 3 ≤ n) {c : List ℕ}
    (upper : ∀ i ∈ c, i ≤ n+2) (safe : SeamFree n c) :
    ∀ u ∈ c, ∀ v ∈ c, (u : Fin n)=(v : Fin n) → u=v := by
  intro u hu v hv he
  let p : Fin (n+3) := ⟨u,by have := upper u hu; omega⟩
  let q : Fin (n+3) := ⟨v,by have := upper v hv; omega⟩
  have hv_eq : p.val % n = q.val % n := congrArg Fin.val he
  rcases WidthThreeProjection.mod_eq_imp_eq_or_seam hn p q hv_eq with eq|⟨hl,hr⟩|⟨hl,hr⟩
  · exact congrArg Fin.val eq
  · exact (safe u hl hu (show n+u ∈ c from hr.symm ▸ hv)).elim
  · exact (safe v hl hv (show n+v ∈ c from hr.symm ▸ hu)).elim

theorem strip_edge_adj {n : ℕ} [NeZero n] (hn : 7 ≤ n) {e : Edge}
    (he : e ∈ stripEdges n) : (widthThree n).Adj (e.1 : Fin n) (e.2 : Fin n) := by
  apply (projectedStrip_covers hn _ _).mp
  exact List.mem_map.mpr ⟨e,he,rfl⟩

theorem one_graph_cycle {n : ℕ} [NeZero n] (hn : 7 ≤ n) (c : List ℕ)
    (good : GoodCycle n c) (safe : SeamFree n c)
    (hsub : ∀ e ∈ cycleEdges c, e ∈ stripEdges n) :
    ∃ g : SimpleGraph.Cycle (widthThree n), g.length=c.length ∧
      g.edges=(cycleEdges c).map (projectEdge n) := by
  cases c with
  | nil =>
    have h := good.size
    simp at h
  | cons i l =>
    have hm : (List.map (fun v : ℕ => (v : Fin n)) (i::l)).Nodup :=
      good.unique.map_on (cast_inj_on_seam_free (by omega) good.bound safe)
    obtain ⟨w,hw,hl,he⟩ := project_list_cycle (G := widthThree n) (fun v : ℕ => (v : Fin n))
      i l good.size hm (fun e he => strip_edge_adj hn (hsub e he))
    exact ⟨⟨(i : Fin n),w,hw⟩,hl,he⟩

theorem project_family_lists {n : ℕ} [NeZero n] (hn : 7 ≤ n) (cs : List (List ℕ))
    (good : ∀ c ∈ cs, GoodCycle n c) (safe : ∀ c ∈ cs, SeamFree n c)
    (hb : ∀ c ∈ cs, ∀ e ∈ cycleEdges c, e ∈ stripEdges n) :
    ∃ family : List (SimpleGraph.Cycle (widthThree n)),
      family.map SimpleGraph.Cycle.length=cs.map List.length ∧
      family.flatMap SimpleGraph.Cycle.edges=(cs.flatMap cycleEdges).map (projectEdge n) := by
  induction cs with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons c cs ih =>
    obtain ⟨g,hl,he⟩ := one_graph_cycle hn c (good c (by simp)) (safe c (by simp))
      (hb c (by simp))
    obtain ⟨rest,rl,re⟩ := ih (fun c hc => good c (List.mem_cons_of_mem _ hc))
      (fun c hc => safe c (List.mem_cons_of_mem _ hc))
      (fun c hc => hb c (List.mem_cons_of_mem _ hc))
    exact ⟨g::rest,by simp [hl,rl],by simp [List.flatMap_cons,he,re]⟩

open Classical in
theorem projected_family {n : ℕ} [NeZero n] {m : Multiset ℕ} {cs : List (List ℕ)}
    (hn : 7 ≤ n) (h : StripFamily n m cs) :
    ∃ family : Multiset (SimpleGraph.Cycle (widthThree n)),
      (∀ e ∈ (widthThree n).edgeFinset, (family.filter fun c => e ∈ c.edges).card=1) ∧
      family.map SimpleGraph.Cycle.length=m := by
  obtain ⟨family,hl,he⟩ := project_family_lists hn cs h.good h.seams
    (fun c hc e he => h.cover.mem_iff.mp (List.mem_flatMap.mpr ⟨c,hc,he⟩))
  have cov : (family.flatMap SimpleGraph.Cycle.edges).Perm ((stripEdges n).map (projectEdge n)) :=
    by rw [he]; exact h.cover.map _
  have unique : (family.flatMap SimpleGraph.Cycle.edges).Nodup :=
    cov.nodup_iff.mpr (projectedStrip_nodup hn)
  refine ⟨family,?_,?_⟩
  · intro e he
    have exists_e : e ∈ family.flatMap SimpleGraph.Cycle.edges := by
      apply cov.mem_iff.mpr
      induction e using Sym2.ind with
      | h u v => exact (projectedStrip_covers hn u v).mpr ((widthThree n).mem_edgeFinset.mp he)
    have count := filter_exactly_one SimpleGraph.Cycle.edges family e unique exists_e
    rw [Multiset.filter_coe,Multiset.coe_card]
    convert count using 2
    apply congrArg (fun f => List.filter f family)
    funext c
    apply Bool.eq_iff_iff.mpr
    simp
  · rw [Multiset.map_coe,hl]
    exact h.lengths

open Classical in
theorem prove_registered_graph {n x y z : ℕ} [NeZero n]
    (hn : 18 ≤ n) (hev : Even n) (E : Multiset ℕ)
    (hc : E.card ≤ 1) (he : ∀ k ∈ E, 6 ≤ k ∧ k<n)
    (hw : (counts x y z+E+Multiset.replicate 1 n).sum=3*n) :
    ∃ family : Multiset (SimpleGraph.Cycle (widthThree n)),
      (∀ e ∈ (widthThree n).edgeFinset, (family.filter fun c => e ∈ c.edges).card=1) ∧
      family.map SimpleGraph.Cycle.length = counts x y z+E+Multiset.replicate 1 n := by
  obtain ⟨cs,h⟩ := strip_for_registered_lengths hn hev E hc he hw
  exact projected_family (by omega) h

end WidthThreeSplice

open scoped Classical
theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H3_R1_H1_R1.H3 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H3_R1_H1_R1.H3]
  intro n hev _ inst w x y z l E hnl hwidth _ _ _ hcard he _ hweight
  obtain ⟨hn,rfl⟩ := hnl
  have hw3 : w=3 := by omega
  subst w
  have hmod := Nat.even_iff.mp hev
  have h18 : 18 ≤ n := by omega
  obtain ⟨family,hcover,hlen⟩ :=
    WidthThreeSplice.prove_registered_graph h18 hev E hcard he hweight
  refine ⟨family,?_,hlen⟩
  intro e he
  apply hcover e
  apply (WidthThreeSplice.widthThree n).mem_edgeFinset.mpr
  exact SimpleGraph.mem_edgeFinset.mp he
