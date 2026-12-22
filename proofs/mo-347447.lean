import OMAStatements.S_mo_347447

namespace OMA.P_mo_347447

abbrev A' := { x : ZMod 35 // x ≠ 0 }
abbrev B' := { y : ZMod 5 // y ≠ 0 }
abbrev Letter := Sum A' B'

def isAltB : List Letter → Bool
  | [] => true
  | [_] => true
  | Sum.inl _ :: Sum.inr y :: l => isAltB (Sum.inr y :: l)
  | Sum.inr _ :: Sum.inl x :: l => isAltB (Sum.inl x :: l)
  | _ => false

lemma isAltB_tail {x : Letter} {l : List Letter} (h : isAltB (x :: l) = true) :
    isAltB l = true := by
  cases l with
  | nil => rfl
  | cons y ys => cases x <;> cases y <;> simp_all [isAltB]

def endsA : List Letter → Bool
  | Sum.inl _ :: _ => true
  | _ => false

def endsB : List Letter → Bool
  | Sum.inr _ :: _ => true
  | _ => false

abbrev Word := { l : List Letter // isAltB l = true }
abbrev BlackWord := { w : Word // endsA w.1 = false }
abbrev WhiteWord := { w : Word // endsB w.1 = false }

def stripA (w : Word) : BlackWord :=
  match hw : w.1 with
  | [] => ⟨⟨[], rfl⟩, rfl⟩
  | Sum.inl _ :: rest =>
    ⟨⟨rest, isAltB_tail (hw ▸ w.2)⟩, by
      cases rest with
      | nil => rfl
      | cons y ys =>
        have h := w.2
        rw [hw] at h
        cases y with
        | inl _ => simp [isAltB] at h
        | inr _ => rfl⟩
  | Sum.inr y :: rest => ⟨⟨Sum.inr y :: rest, hw ▸ w.2⟩, rfl⟩

def stripB (w : Word) : WhiteWord :=
  match hw : w.1 with
  | [] => ⟨⟨[], rfl⟩, rfl⟩
  | Sum.inr _ :: rest =>
    ⟨⟨rest, isAltB_tail (hw ▸ w.2)⟩, by
      cases rest with
      | nil => rfl
      | cons x xs =>
        have h := w.2
        rw [hw] at h
        cases x with
        | inl _ => rfl
        | inr _ => simp [isAltB] at h⟩
  | Sum.inl x :: rest => ⟨⟨Sum.inl x :: rest, hw ▸ w.2⟩, rfl⟩

inductive V : Type
  | black : BlackWord → V
  | white : WhiteWord → V
  | edge : Word → V
  deriving DecidableEq

instance : Nonempty V := ⟨V.black ⟨⟨[], rfl⟩, rfl⟩⟩

def TAdj : V → V → Prop
  | V.edge w, V.black u => stripA w = u
  | V.black u, V.edge w => stripA w = u
  | V.edge w, V.white v => stripB w = v
  | V.white v, V.edge w => stripB w = v
  | _, _ => False

def T : SimpleGraph V where
  Adj := TAdj
  symm := ⟨fun {u v} h => by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h => by cases u <;> exact h⟩

def altList : ℕ → List Letter
  | 0 => []
  | n + 1 =>
    (if n % 2 = 0 then Sum.inl ⟨1, by decide⟩ else Sum.inr ⟨1, by decide⟩) :: altList n

lemma altList_isAltB (n : ℕ) : isAltB (altList n) = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ m =>
      dsimp [altList] at ih ⊢
      have hmod : (m % 2 = 0 ∧ (m + 1) % 2 ≠ 0) ∨ (m % 2 ≠ 0 ∧ (m + 1) % 2 = 0) := by omega
      rcases hmod with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [h1] at ih; simp [h1, h2, isAltB]; exact ih
      · simp [h1] at ih; simp [h1, h2, isAltB]; exact ih

lemma altList_length (n : ℕ) : (altList n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [altList, ih]

lemma infinite_V : Infinite V := by
  refine Infinite.of_injective (fun n => V.edge ⟨altList n, altList_isAltB n⟩) ?_
  intro m n h
  have h1 : altList m = altList n := congrArg (fun v => match v with | V.edge w => w.1 | _ => []) h
  have h2 := congrArg List.length h1
  simpa [altList_length] using h2

def endOffset : List Letter → ℕ
  | [] => 0
  | [x] => match x with | Sum.inl _ => 0 | Sum.inr _ => 2
  | _ :: y :: rest => endOffset (y :: rest)

lemma endOffset_cons_cons (x y : Letter) (rest : List Letter) :
    endOffset (x :: y :: rest) = endOffset (y :: rest) := rfl

def depth : V → ℕ
  | V.black u => 2 * u.1.1.length + endOffset u.1.1
  | V.white w => match w.1.1 with | [] => 2 | l => 2 * l.length + endOffset l
  | V.edge w => match w.1 with | [] => 1 | l => 2 * l.length + endOffset l - 1

def parent : V → V
  | V.black u =>
    match u with
    | ⟨⟨[], _⟩, _⟩ => V.black ⟨⟨[], rfl⟩, rfl⟩
    | ⟨⟨Sum.inr y :: rest, hl⟩, _⟩ => V.edge ⟨Sum.inr y :: rest, hl⟩
    | ⟨⟨Sum.inl _ :: _, _⟩, hna⟩ => by simp [endsA] at hna
  | V.white w =>
    match w with
    | ⟨⟨[], _⟩, _⟩ => V.edge ⟨[], rfl⟩
    | ⟨⟨Sum.inl x :: rest, hl⟩, _⟩ => V.edge ⟨Sum.inl x :: rest, hl⟩
    | ⟨⟨Sum.inr _ :: _, _⟩, hnb⟩ => by simp [endsB] at hnb
  | V.edge w =>
    match w with
    | ⟨[], _⟩ => V.black ⟨⟨[], rfl⟩, rfl⟩
    | ⟨Sum.inl a :: rest, hl⟩ => V.black (stripA ⟨Sum.inl a :: rest, hl⟩)
    | ⟨Sum.inr b :: rest, hl⟩ => V.white (stripB ⟨Sum.inr b :: rest, hl⟩)

lemma TAdj_depth_ne {u v : V} (h : T.Adj u v) : depth u ≠ depth v := by
  cases u with
  | black u =>
    cases v with
    | black _ => exact False.elim h
    | white _ => exact False.elim h
    | edge w =>
      dsimp [T, TAdj] at h; subst h
      rcases w with ⟨l, hl⟩
      cases l with
      | nil => simp [stripA, depth, endOffset]
      | cons x xs =>
        cases x with
        | inl a =>
          cases xs with
          | nil => simp [stripA, depth, endOffset]
          | cons y ys =>
            cases y with
            | inl _ => simp [isAltB] at hl
            | inr b => simp [stripA, depth, endOffset]; omega
        | inr b =>
          simp [stripA, depth]
          cases xs with
          | nil => simp [endOffset]
          | cons y ys => simp [endOffset]; omega
  | white w' =>
    cases v with
    | black _ => exact False.elim h
    | white _ => exact False.elim h
    | edge w =>
      dsimp [T, TAdj] at h; subst h
      rcases w with ⟨l, hl⟩
      cases l with
      | nil => simp [stripB, depth]
      | cons x xs =>
        cases x with
        | inl a =>
          simp [stripB, depth]
          cases xs with
          | nil => simp [endOffset]
          | cons y ys => simp [endOffset]; omega
        | inr b =>
          cases xs with
          | nil => simp [stripB, depth, endOffset]
          | cons y ys =>
            cases y with
            | inr _ => simp [isAltB] at hl
            | inl a => simp [stripB, depth, endOffset]; omega
  | edge w =>
    cases v with
    | edge _ => exact False.elim h
    | black u =>
      dsimp [T, TAdj] at h; subst h
      rcases w with ⟨l, hl⟩
      cases l with
      | nil => simp [stripA, depth, endOffset]
      | cons x xs =>
        cases x with
        | inl a =>
          cases xs with
          | nil => simp [stripA, depth, endOffset]
          | cons y ys =>
            cases y with
            | inl _ => simp [isAltB] at hl
            | inr b => simp [stripA, depth, endOffset]; omega
        | inr b =>
          simp [stripA, depth]
          cases xs with
          | nil => simp [endOffset]
          | cons y ys => simp [endOffset]; omega
    | white w' =>
      dsimp [T, TAdj] at h; subst h
      rcases w with ⟨l, hl⟩
      cases l with
      | nil => simp [stripB, depth]
      | cons x xs =>
        cases x with
        | inl a =>
          simp [stripB, depth]
          cases xs with
          | nil => simp [endOffset]
          | cons y ys => simp [endOffset]; omega
        | inr b =>
          cases xs with
          | nil => simp [stripB, depth, endOffset]
          | cons y ys =>
            cases y with
            | inr _ => simp [isAltB] at hl
            | inl a => simp [stripB, depth, endOffset]; omega

lemma eq_parent_of_adj_of_lt {u v : V} (h : T.Adj u v) (hlt : depth u < depth v) :
    u = parent v := by
  cases v with
  | black u' =>
    cases u with
    | black _ => exact False.elim h
    | white _ => exact False.elim h
    | edge w =>
      dsimp [T, TAdj] at h
      rcases u' with ⟨⟨lu, hlu⟩, hna⟩
      cases lu with
      | nil =>
        have h0 : depth (V.black ⟨⟨[], hlu⟩, hna⟩) = 0 := rfl
        omega
      | cons x xs =>
        cases x with
        | inl _ => simp [endsA] at hna
        | inr b =>
          have hpar : parent (V.black ⟨⟨Sum.inr b :: xs, hlu⟩, hna⟩) = V.edge ⟨Sum.inr b :: xs, hlu⟩ := rfl
          rw [hpar]
          congr 1; apply Subtype.ext
          rcases w with ⟨lw, hlw⟩
          cases lw with
          | nil => simp [stripA, Subtype.ext_iff] at h
          | cons y ys =>
            cases y with
            | inr b' =>
              simp [stripA, Subtype.ext_iff] at h
              simp [Subtype.ext_iff, h.1, h.2]
            | inl a =>
              simp [stripA, Subtype.ext_iff] at h
              exfalso
              simp [depth, h] at hlt
              rw [endOffset_cons_cons] at hlt
              omega
  | white w' =>
    cases u with
    | black _ => exact False.elim h
    | white _ => exact False.elim h
    | edge w =>
      dsimp [T, TAdj] at h
      rcases w' with ⟨⟨lw', hlw'⟩, hnb⟩
      cases lw' with
      | nil =>
        have hpar : parent (V.white ⟨⟨[], hlw'⟩, hnb⟩) = V.edge ⟨[], rfl⟩ := rfl
        rw [hpar]; congr 1; apply Subtype.ext
        rcases w with ⟨lw, hlw⟩
        cases lw with
        | nil => rfl
        | cons x xs =>
          cases x with
          | inl _ => simp [stripB, Subtype.ext_iff] at h
          | inr b =>
            simp [stripB, Subtype.ext_iff] at h
            exfalso; simp [depth, h, endOffset] at hlt
      | cons x xs =>
        cases x with
        | inr _ => simp [endsB] at hnb
        | inl a =>
          have hpar : parent (V.white ⟨⟨Sum.inl a :: xs, hlw'⟩, hnb⟩) = V.edge ⟨Sum.inl a :: xs, hlw'⟩ := rfl
          rw [hpar]; congr 1; apply Subtype.ext
          rcases w with ⟨lw, hlw⟩
          cases lw with
          | nil => simp [stripB, Subtype.ext_iff] at h
          | cons y ys =>
            cases y with
            | inl a' =>
              simp [stripB, Subtype.ext_iff] at h
              simp [Subtype.ext_iff, h.1, h.2]
            | inr b =>
              simp [stripB, Subtype.ext_iff] at h
              exfalso
              simp [depth, h] at hlt
              rw [endOffset_cons_cons] at hlt
              omega
  | edge w =>
    rcases w with ⟨lw, hlw⟩
    cases lw with
    | nil =>
      cases u with
      | edge _ => exact False.elim h
      | black u' => dsimp [T, TAdj] at h; subst h; rfl
      | white w' => dsimp [T, TAdj] at h; subst h; exfalso; simp [stripB, depth] at hlt
    | cons x xs =>
      cases x with
      | inl a =>
        have hpar : parent (V.edge ⟨Sum.inl a :: xs, hlw⟩) = V.black (stripA ⟨Sum.inl a :: xs, hlw⟩) := rfl
        rw [hpar]
        cases u with
        | edge _ => exact False.elim h
        | black u' => dsimp [T, TAdj] at h; rw [h]
        | white w' =>
          dsimp [T, TAdj] at h; subst h
          exfalso
          simp [stripB, depth] at hlt
          cases xs with
          | nil => simp [endOffset] at hlt
          | cons y ys => simp [endOffset] at hlt; omega
      | inr b =>
        have hpar : parent (V.edge ⟨Sum.inr b :: xs, hlw⟩) = V.white (stripB ⟨Sum.inr b :: xs, hlw⟩) := rfl
        rw [hpar]
        cases u with
        | edge _ => exact False.elim h
        | white w' => dsimp [T, TAdj] at h; rw [h]
        | black u' =>
          dsimp [T, TAdj] at h; subst h
          exfalso
          simp [stripA, depth] at hlt
          cases xs with
          | nil => simp [endOffset] at hlt
          | cons y ys => simp [endOffset] at hlt; omega

lemma parent_adj_and_lt {v : V} (hv : v ≠ V.black ⟨⟨[], rfl⟩, rfl⟩) :
    T.Adj (parent v) v ∧ depth (parent v) < depth v := by
  cases v with
  | black u =>
    rcases u with ⟨⟨lu, hlu⟩, hna⟩
    cases lu with
    | nil => exact False.elim (hv rfl)
    | cons x xs =>
      cases x with
      | inl _ => simp [endsA] at hna
      | inr b =>
        refine ⟨?_, ?_⟩
        · simp [parent, T, TAdj, stripA]
        · cases xs <;> simp [parent, depth, endOffset]
  | white w =>
    rcases w with ⟨⟨lw, hlw⟩, hnb⟩
    cases lw with
    | nil => exact ⟨by simp [parent, T, TAdj, stripB], by simp [parent, depth]⟩
    | cons x xs =>
      cases x with
      | inr _ => simp [endsB] at hnb
      | inl a =>
        refine ⟨?_, ?_⟩
        · simp [parent, T, TAdj, stripB]
        · cases xs <;> simp [parent, depth, endOffset]
  | edge w =>
    rcases w with ⟨lw, hlw⟩
    cases lw with
    | nil => exact ⟨by simp [parent, T, TAdj, stripA], by simp [parent, depth, endOffset]⟩
    | cons x xs =>
      cases x with
      | inl a =>
        refine ⟨?_, ?_⟩
        · simp [parent, T, TAdj]
        · simp [parent, stripA, depth]
          cases xs with
          | nil => simp [endOffset]
          | cons y ys =>
            cases y with
            | inl _ => simp [isAltB] at hlw
            | inr b => simp [endOffset]; omega
      | inr b =>
        refine ⟨?_, ?_⟩
        · simp [parent, T, TAdj]
        · simp [parent, stripB, depth]
          cases xs with
          | nil => simp [endOffset]
          | cons y ys =>
            cases y with
            | inr _ => simp [isAltB] at hlw
            | inl a => simp [endOffset]; omega

lemma T_connected : T.Connected := by
  let root := V.black ⟨⟨[], rfl⟩, rfl⟩
  have hwalk : ∀ d : ℕ, ∀ v : V, depth v = d → T.Reachable v root := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro v hd
      by_cases hv : v = root
      · subst hv; exact SimpleGraph.Reachable.refl _
      · obtain ⟨hadj, hlt⟩ := parent_adj_and_lt hv
        have hr := ih (depth (parent v)) (hd ▸ hlt) (parent v) rfl
        exact (SimpleGraph.Adj.reachable hadj.symm).trans hr
  exact ⟨fun u v => (hwalk (depth u) u rfl).trans (hwalk (depth v) v rfl).symm⟩

lemma T_isAcyclic : T.IsAcyclic := by
  intro v p hp
  have hlen : 3 ≤ p.length := hp.three_le_length
  have htrail : p.IsTrail := hp.isTrail
  have hne : (Finset.univ : Finset (Fin p.length)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin p.length))
    (fun j : Fin p.length => depth (p.getVert j.1)) hne
  let L := p.length
  let iprev : Fin L := ⟨(i.1 + L - 1) % L, Nat.mod_lt _ (by omega)⟩
  let inext : Fin L := ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩
  have hprev_succ_mod : (iprev.1 + 1) % L = i.1 := by
    have hval : iprev.1 = if i.1 = 0 then L - 1 else i.1 - 1 := by
      dsimp [iprev]
      split_ifs with h0
      · simp [h0, Nat.mod_eq_of_lt (by omega : L - 1 < L)]
      · rw [show i.1 + L - 1 = (i.1 - 1) + L by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
    rw [hval]
    split_ifs with h0
    · rw [show L - 1 + 1 = L by omega, Nat.mod_self, h0]
    · rw [show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt i.2]
  have hprev_ne : iprev ≠ i := by
    intro h
    have hval : iprev.1 = i.1 := congrArg Fin.val h
    have : iprev.1 = if i.1 = 0 then L - 1 else i.1 - 1 := by
      dsimp [iprev]
      split_ifs with h0
      · simp [h0, Nat.mod_eq_of_lt (by omega : L - 1 < L)]
      · rw [show i.1 + L - 1 = (i.1 - 1) + L by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
    rw [this] at hval
    split_ifs at hval <;> omega
  have hprev_succ_vert : p.getVert (iprev.1 + 1) = p.getVert i.1 := by
    rcases eq_or_ne (iprev.1 + 1) L with heq | hne_L
    · rw [heq, p.getVert_length]
      have h0 : i.1 = 0 := by rw [← hprev_succ_mod, heq, Nat.mod_self]
      rw [h0, p.getVert_zero]
    · have hlt : iprev.1 + 1 < L := lt_of_le_of_ne iprev.2 hne_L
      rw [← hprev_succ_mod, Nat.mod_eq_of_lt hlt]
  have hi_succ_vert : p.getVert (i.1 + 1) = p.getVert inext.1 := by
    rcases eq_or_ne (i.1 + 1) L with heq | hne_L
    · rw [heq, p.getVert_length]
      have hin : inext.1 = 0 := by dsimp [inext]; rw [heq, Nat.mod_self]
      rw [hin, p.getVert_zero]
    · have hlt : i.1 + 1 < L := lt_of_le_of_ne i.2 hne_L
      have hin : inext.1 = i.1 + 1 := by dsimp [inext]; exact Nat.mod_eq_of_lt hlt
      rw [hin]
  have hadj_prev : T.Adj (p.getVert iprev.1) (p.getVert i.1) := by
    have h1 := p.adj_getVert_succ iprev.2
    rwa [hprev_succ_vert] at h1
  have hadj_next : T.Adj (p.getVert inext.1) (p.getVert i.1) := by
    have h1 := p.adj_getVert_succ i.2
    rw [hi_succ_vert] at h1
    exact h1.symm
  have hle_prev : depth (p.getVert iprev.1) ≤ depth (p.getVert i.1) :=
    hi_max iprev (Finset.mem_univ _)
  have hle_next : depth (p.getVert inext.1) ≤ depth (p.getVert i.1) :=
    hi_max inext (Finset.mem_univ _)
  have hlt_prev : depth (p.getVert iprev.1) < depth (p.getVert i.1) :=
    lt_of_le_of_ne hle_prev (TAdj_depth_ne hadj_prev)
  have hlt_next : depth (p.getVert inext.1) < depth (p.getVert i.1) :=
    lt_of_le_of_ne hle_next (TAdj_depth_ne hadj_next)
  have heq_vert : p.getVert iprev.1 = p.getVert inext.1 := by
    rw [eq_parent_of_adj_of_lt hadj_prev hlt_prev, eq_parent_of_adj_of_lt hadj_next hlt_next]
  have hlen_edges : p.edges.length = L := p.length_edges
  have hiprev_e : iprev.1 < p.edges.length := by rw [hlen_edges]; exact iprev.2
  have hi_e : i.1 < p.edges.length := by rw [hlen_edges]; exact i.2
  have hedge : p.edges[iprev.1]'hiprev_e = p.edges[i.1]'hi_e := by
    rw [p.getElem_edges hiprev_e, p.getElem_edges hi_e,
        hprev_succ_vert, hi_succ_vert, heq_vert, Sym2.eq_swap]
  have hnodup := htrail.edges_nodup
  exact hprev_ne (Fin.ext (hnodup.getElem_inj_iff.mp hedge))

lemma T_isTree : T.IsTree := ⟨T_connected, T_isAcyclic⟩

-- Group actions by ZMod 35 and ZMod 5 on V
def tailActA (a : ZMod 35) : List Letter → List Letter
  | [] => if h : a = 0 then [] else [Sum.inl ⟨a, h⟩]
  | [x] => match x with
    | Sum.inl x' => if h : a + x'.1 = 0 then [] else [Sum.inl ⟨a + x'.1, h⟩]
    | Sum.inr y' => if h : a = 0 then [Sum.inr y'] else [Sum.inr y', Sum.inl ⟨a, h⟩]
  | x :: y :: rest => x :: tailActA a (y :: rest)

def tailActB (b : ZMod 5) : List Letter → List Letter
  | [] => if h : b = 0 then [] else [Sum.inr ⟨b, h⟩]
  | [x] => match x with
    | Sum.inr y' => if h : b + y'.1 = 0 then [] else [Sum.inr ⟨b + y'.1, h⟩]
    | Sum.inl x' => if h : b = 0 then [Sum.inl x'] else [Sum.inl x', Sum.inr ⟨b, h⟩]
  | x :: y :: rest => x :: tailActB b (y :: rest)

lemma tailActA_cons_cons (a : ZMod 35) (x y : Letter) (rest : List Letter) :
    tailActA a (x :: y :: rest) = x :: tailActA a (y :: rest) := rfl

lemma tailActB_cons_cons (b : ZMod 5) (x y : Letter) (rest : List Letter) :
    tailActB b (x :: y :: rest) = x :: tailActB b (y :: rest) := rfl

lemma tailActA_isAltB (a : ZMod 35) {l : List Letter} (hl : isAltB l = true) :
    isAltB (tailActA a l) = true := by
  induction l with
  | nil => dsimp [tailActA]; split_ifs <;> rfl
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases x with
      | inl x => dsimp [tailActA]; split_ifs <;> rfl
      | inr y => dsimp [tailActA]; split_ifs <;> rfl
    | cons y ys =>
      have hxs : isAltB (y :: ys) = true := isAltB_tail hl
      specialize ih hxs
      cases x with
      | inl x' =>
        cases y with
        | inl _ => simp [isAltB] at hl
        | inr y' =>
          cases ys with
          | nil => dsimp [tailActA]; split_ifs <;> simp [isAltB]
          | cons z zs =>
            change isAltB (Sum.inl x' :: Sum.inr y' :: tailActA a (z :: zs)) = true
            exact ih
      | inr y' =>
        cases y with
        | inr _ => simp [isAltB] at hl
        | inl x' =>
          cases ys with
          | nil => dsimp [tailActA]; split_ifs <;> simp [isAltB]
          | cons z zs =>
            change isAltB (Sum.inr y' :: Sum.inl x' :: tailActA a (z :: zs)) = true
            exact ih

lemma tailActB_isAltB (b : ZMod 5) {l : List Letter} (hl : isAltB l = true) :
    isAltB (tailActB b l) = true := by
  induction l with
  | nil => dsimp [tailActB]; split_ifs <;> rfl
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases x with
      | inr y => dsimp [tailActB]; split_ifs <;> rfl
      | inl x => dsimp [tailActB]; split_ifs <;> rfl
    | cons y ys =>
      have hxs : isAltB (y :: ys) = true := isAltB_tail hl
      specialize ih hxs
      cases x with
      | inr y' =>
        cases y with
        | inr _ => simp [isAltB] at hl
        | inl x' =>
          cases ys with
          | nil => dsimp [tailActB]; split_ifs <;> simp [isAltB]
          | cons z zs =>
            change isAltB (Sum.inr y' :: Sum.inl x' :: tailActB b (z :: zs)) = true
            exact ih
      | inl x' =>
        cases y with
        | inl _ => simp [isAltB] at hl
        | inr y' =>
          cases ys with
          | nil => dsimp [tailActB]; split_ifs <;> simp [isAltB]
          | cons z zs =>
            change isAltB (Sum.inl x' :: Sum.inr y' :: tailActB b (z :: zs)) = true
            exact ih

lemma tailActA_zero (l : List Letter) : tailActA 0 l = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases x with
      | inl x => simp [tailActA, x.2]
      | inr y => rfl
    | cons y ys =>
      rw [tailActA_cons_cons, ih]

lemma tailActB_zero (l : List Letter) : tailActB 0 l = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases x with
      | inr y => simp [tailActB, y.2]
      | inl x => rfl
    | cons y ys =>
      rw [tailActB_cons_cons, ih]

lemma tailActA_add (a₁ a₂ : ZMod 35) {l : List Letter} (hl : isAltB l = true) :
    tailActA a₁ (tailActA a₂ l) = tailActA (a₁ + a₂) l := by
  induction l with
  | nil =>
    by_cases h2 : a₂ = 0
    · subst h2; simp [tailActA]
    · by_cases h12 : a₁ + a₂ = 0
      · simp [tailActA, h2, h12]
      · simp [tailActA, h2, h12]
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases x with
      | inl x =>
        by_cases h2 : a₂ + x.1 = 0
        · by_cases h1 : a₁ = 0
          · have h12 : a₁ + a₂ + x.1 = 0 := by rw [h1, zero_add, h2]
            simp [tailActA, h2, h1, h12]
          · have h12 : a₁ + a₂ + x.1 ≠ 0 := by
              rw [add_assoc, h2, add_zero]; exact h1
            have h_eq : a₁ = a₁ + a₂ + x.1 := by rw [add_assoc, h2, add_zero]
            simp only [tailActA, h2, h1, h12, ↓reduceDIte]
            exact congrArg (fun t => [Sum.inl t]) (Subtype.ext h_eq)
        · by_cases h12 : a₁ + (a₂ + x.1) = 0
          · have h12' : a₁ + a₂ + x.1 = 0 := by rw [add_assoc]; exact h12
            simp [tailActA, h2, h12, h12']
          · have h12' : a₁ + a₂ + x.1 ≠ 0 := by rw [add_assoc]; exact h12
            simp [tailActA, h2, h12, h12', add_assoc]
      | inr y =>
        by_cases h2 : a₂ = 0
        · subst h2; simp [tailActA]
        · by_cases h12 : a₁ + a₂ = 0
          · simp [tailActA, h2, h12]
          · simp [tailActA, h2, h12]
    | cons y ys =>
      have hxs : isAltB (y :: ys) = true := isAltB_tail hl
      specialize ih hxs
      cases ys with
      | nil =>
        cases x with
        | inl _ =>
          cases y with
          | inl _ => simp [isAltB] at hl
          | inr y' =>
            by_cases h2 : a₂ = 0
            · subst h2; simp [tailActA]
            · by_cases h12 : a₁ + a₂ = 0
              · simp [tailActA, h2, h12]
              · simp [tailActA, h2, h12]
        | inr x' =>
          cases y with
          | inr _ => simp [isAltB] at hl
          | inl y' =>
            by_cases h2 : a₂ + y'.1 = 0
            · by_cases h1 : a₁ = 0
              · have h12 : a₁ + a₂ + y'.1 = 0 := by rw [h1, zero_add, h2]
                simp [tailActA, h2, h1, h12]
              · have h12 : a₁ + a₂ + y'.1 ≠ 0 := by rw [add_assoc, h2, add_zero]; exact h1
                have h_eq : a₁ = a₁ + a₂ + y'.1 := by rw [add_assoc, h2, add_zero]
                simp only [tailActA, h2, h1, h12, ↓reduceDIte]
                exact congrArg (fun t => [Sum.inr x', Sum.inl t]) (Subtype.ext h_eq)
            · by_cases h12 : a₁ + (a₂ + y'.1) = 0
              · have h12' : a₁ + a₂ + y'.1 = 0 := by rw [add_assoc]; exact h12
                simp [tailActA, h2, h12, h12']
              · have h12' : a₁ + a₂ + y'.1 ≠ 0 := by rw [add_assoc]; exact h12
                simp [tailActA, h2, h12, h12', add_assoc]
      | cons z zs =>
        have hstep : tailActA a₂ (x :: y :: z :: zs) = x :: y :: tailActA a₂ (z :: zs) := by
          rw [tailActA_cons_cons, tailActA_cons_cons]
        rw [hstep, tailActA_cons_cons, ← tailActA_cons_cons a₂ y z zs, ih,
            ← tailActA_cons_cons]

lemma tailActB_add (b₁ b₂ : ZMod 5) {l : List Letter} (hl : isAltB l = true) :
    tailActB b₁ (tailActB b₂ l) = tailActB (b₁ + b₂) l := by
  induction l with
  | nil =>
    by_cases h2 : b₂ = 0
    · subst h2; simp [tailActB]
    · by_cases h12 : b₁ + b₂ = 0
      · simp [tailActB, h2, h12]
      · simp [tailActB, h2, h12]
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases x with
      | inr y =>
        by_cases h2 : b₂ + y.1 = 0
        · by_cases h1 : b₁ = 0
          · have h12 : b₁ + b₂ + y.1 = 0 := by rw [h1, zero_add, h2]
            simp [tailActB, h2, h1, h12]
          · have h12 : b₁ + b₂ + y.1 ≠ 0 := by rw [add_assoc, h2, add_zero]; exact h1
            have h_eq : b₁ = b₁ + b₂ + y.1 := by rw [add_assoc, h2, add_zero]
            simp only [tailActB, h2, h1, h12, ↓reduceDIte]
            exact congrArg (fun t => [Sum.inr t]) (Subtype.ext h_eq)
        · by_cases h12 : b₁ + (b₂ + y.1) = 0
          · have h12' : b₁ + b₂ + y.1 = 0 := by rw [add_assoc]; exact h12
            simp [tailActB, h2, h12, h12']
          · have h12' : b₁ + b₂ + y.1 ≠ 0 := by rw [add_assoc]; exact h12
            simp [tailActB, h2, h12, h12', add_assoc]
      | inl x =>
        by_cases h2 : b₂ = 0
        · subst h2; simp [tailActB]
        · by_cases h12 : b₁ + b₂ = 0
          · simp [tailActB, h2, h12]
          · simp [tailActB, h2, h12]
    | cons y ys =>
      have hxs : isAltB (y :: ys) = true := isAltB_tail hl
      specialize ih hxs
      cases ys with
      | nil =>
        cases x with
        | inr _ =>
          cases y with
          | inr _ => simp [isAltB] at hl
          | inl x' =>
            by_cases h2 : b₂ = 0
            · subst h2; simp [tailActB]
            · by_cases h12 : b₁ + b₂ = 0
              · simp [tailActB, h2, h12]
              · simp [tailActB, h2, h12]
        | inl x' =>
          cases y with
          | inl _ => simp [isAltB] at hl
          | inr y' =>
            by_cases h2 : b₂ + y'.1 = 0
            · by_cases h1 : b₁ = 0
              · have h12 : b₁ + b₂ + y'.1 = 0 := by rw [h1, zero_add, h2]
                simp [tailActB, h2, h1, h12]
              · have h12 : b₁ + b₂ + y'.1 ≠ 0 := by rw [add_assoc, h2, add_zero]; exact h1
                have h_eq : b₁ = b₁ + b₂ + y'.1 := by rw [add_assoc, h2, add_zero]
                simp only [tailActB, h2, h1, h12, ↓reduceDIte]
                exact congrArg (fun t => [Sum.inl x', Sum.inr t]) (Subtype.ext h_eq)
            · by_cases h12 : b₁ + (b₂ + y'.1) = 0
              · have h12' : b₁ + b₂ + y'.1 = 0 := by rw [add_assoc]; exact h12
                simp [tailActB, h2, h12, h12']
              · have h12' : b₁ + b₂ + y'.1 ≠ 0 := by rw [add_assoc]; exact h12
                simp [tailActB, h2, h12, h12', add_assoc]
      | cons z zs =>
        have hstep : tailActB b₂ (x :: y :: z :: zs) = x :: y :: tailActB b₂ (z :: zs) := by
          rw [tailActB_cons_cons, tailActB_cons_cons]
        rw [hstep, tailActB_cons_cons, ← tailActB_cons_cons b₂ y z zs, ih,
            ← tailActB_cons_cons]

def actAWord (a : ZMod 35) (w : Word) : Word := ⟨tailActA a w.1, tailActA_isAltB a w.2⟩
def actBWord (b : ZMod 5) (w : Word) : Word := ⟨tailActB b w.1, tailActB_isAltB b w.2⟩

def actABlack (a : ZMod 35) (u : BlackWord) : BlackWord :=
  match hu : u.1.1 with
  | [] => ⟨⟨[], rfl⟩, rfl⟩
  | Sum.inr y :: rest =>
    ⟨actAWord a u.1, by
      dsimp [actAWord]
      rw [hu]
      cases rest with
      | nil => dsimp [tailActA]; split_ifs <;> rfl
      | cons z zs => rfl⟩
  | Sum.inl _ :: _ => by exfalso; have := u.2; rw [hu] at this; simp [endsA] at this

def actBBlack (b : ZMod 5) (u : BlackWord) : BlackWord :=
  ⟨actBWord b u.1, by
    dsimp [actBWord]
    rcases u with ⟨⟨l, hl⟩, hna⟩
    cases l with
    | nil => dsimp [tailActB]; split_ifs <;> rfl
    | cons x xs =>
      cases x with
      | inl _ => simp [endsA] at hna
      | inr y =>
        cases xs with
        | nil => dsimp [tailActB]; split_ifs <;> rfl
        | cons z zs => rfl⟩

def actAWhite (a : ZMod 35) (v : WhiteWord) : WhiteWord :=
  ⟨actAWord a v.1, by
    dsimp [actAWord]
    rcases v with ⟨⟨l, hl⟩, hnb⟩
    cases l with
    | nil => dsimp [tailActA]; split_ifs <;> rfl
    | cons x xs =>
      cases x with
      | inr _ => simp [endsB] at hnb
      | inl x' =>
        cases xs with
        | nil => dsimp [tailActA]; split_ifs <;> rfl
        | cons z zs => rfl⟩

def actBWhite (b : ZMod 5) (v : WhiteWord) : WhiteWord :=
  match hv : v.1.1 with
  | [] => ⟨⟨[], rfl⟩, rfl⟩
  | Sum.inl x :: rest =>
    ⟨actBWord b v.1, by
      dsimp [actBWord]
      rw [hv]
      cases rest with
      | nil => dsimp [tailActB]; split_ifs <;> rfl
      | cons z zs => rfl⟩
  | Sum.inr _ :: _ => by exfalso; have := v.2; rw [hv] at this; simp [endsB] at this

def actAV (a : ZMod 35) : V → V
  | V.black u => V.black (actABlack a u)
  | V.white v => V.white (actAWhite a v)
  | V.edge w => V.edge (actAWord a w)

def actBV (b : ZMod 5) : V → V
  | V.black u => V.black (actBBlack b u)
  | V.white v => V.white (actBWhite b v)
  | V.edge w => V.edge (actBWord b w)

lemma actABlack_val (a : ZMod 35) (u : BlackWord) :
    (actABlack a u).1.1 = if u.1.1 = [] then [] else tailActA a u.1.1 := by
  rcases u with ⟨⟨l, hl⟩, hna⟩
  cases l with
  | nil => rfl
  | cons x xs =>
    cases x with
    | inl _ => simp [endsA] at hna
    | inr y => rfl

lemma actBBlack_val (b : ZMod 5) (u : BlackWord) :
    (actBBlack b u).1.1 = tailActB b u.1.1 := rfl

lemma actAWhite_val (a : ZMod 35) (v : WhiteWord) :
    (actAWhite a v).1.1 = tailActA a v.1.1 := rfl

lemma actBWhite_val (b : ZMod 5) (v : WhiteWord) :
    (actBWhite b v).1.1 = if v.1.1 = [] then [] else tailActB b v.1.1 := by
  rcases v with ⟨⟨l, hl⟩, hnb⟩
  cases l with
  | nil => rfl
  | cons x xs =>
    cases x with
    | inr _ => simp [endsB] at hnb
    | inl x' => rfl

lemma actAV_add (a₁ a₂ : ZMod 35) (v : V) : actAV a₁ (actAV a₂ v) = actAV (a₁ + a₂) v := by
  cases v with
  | edge w =>
    apply congrArg V.edge; apply Subtype.ext; exact tailActA_add a₁ a₂ w.2
  | white v =>
    apply congrArg V.white; apply Subtype.ext; apply Subtype.ext; exact tailActA_add a₁ a₂ v.1.2
  | black u =>
    apply congrArg V.black; apply Subtype.ext; apply Subtype.ext
    rw [actABlack_val, actABlack_val, actABlack_val]
    rcases u with ⟨⟨l, hl⟩, hna⟩
    cases l with
    | nil => rfl
    | cons x xs =>
      cases x with
      | inl _ => simp [endsA] at hna
      | inr y =>
        cases xs with
        | nil =>
          by_cases h2 : a₂ = 0
          · subst h2; simp [tailActA]
          · by_cases h12 : a₁ + a₂ = 0
            · simp [tailActA, h2, h12]
            · simp [tailActA, h2, h12]
        | cons z zs =>
          have hne : tailActA a₂ (Sum.inr y :: z :: zs) ≠ [] := by
            rw [tailActA_cons_cons]; simp
          simp [hne, tailActA_add a₁ a₂ hl]

lemma actAV_zero (v : V) : actAV 0 v = v := by
  cases v with
  | edge w => apply congrArg V.edge; apply Subtype.ext; exact tailActA_zero w.1
  | white v => apply congrArg V.white; apply Subtype.ext; apply Subtype.ext; exact tailActA_zero v.1.1
  | black u =>
    apply congrArg V.black; apply Subtype.ext; apply Subtype.ext
    rw [actABlack_val]
    cases h : u.1.1 <;> simp [tailActA_zero, h]

lemma actBV_add (b₁ b₂ : ZMod 5) (v : V) : actBV b₁ (actBV b₂ v) = actBV (b₁ + b₂) v := by
  cases v with
  | edge w => apply congrArg V.edge; apply Subtype.ext; exact tailActB_add b₁ b₂ w.2
  | black u =>
    apply congrArg V.black; apply Subtype.ext; apply Subtype.ext; exact tailActB_add b₁ b₂ u.1.2
  | white v =>
    apply congrArg V.white; apply Subtype.ext; apply Subtype.ext
    rw [actBWhite_val, actBWhite_val, actBWhite_val]
    rcases v with ⟨⟨l, hl⟩, hnb⟩
    cases l with
    | nil => rfl
    | cons x xs =>
      cases x with
      | inr _ => simp [endsB] at hnb
      | inl x' =>
        cases xs with
        | nil =>
          by_cases h2 : b₂ = 0
          · subst h2; simp [tailActB]
          · by_cases h12 : b₁ + b₂ = 0
            · simp [tailActB, h2, h12]
            · simp [tailActB, h2, h12]
        | cons z zs =>
          have hne : tailActB b₂ (Sum.inl x' :: z :: zs) ≠ [] := by
            rw [tailActB_cons_cons]; simp
          simp [hne, tailActB_add b₁ b₂ hl]

lemma actBV_zero (v : V) : actBV 0 v = v := by
  cases v with
  | edge w => apply congrArg V.edge; apply Subtype.ext; exact tailActB_zero w.1
  | black u => apply congrArg V.black; apply Subtype.ext; apply Subtype.ext; exact tailActB_zero u.1.1
  | white v =>
    apply congrArg V.white; apply Subtype.ext; apply Subtype.ext
    rw [actBWhite_val]
    cases h : v.1.1 <;> simp [tailActB_zero, h]

lemma stripA_val (w : Word) :
    (stripA w).1.1 = match w.1 with | Sum.inl _ :: rest => rest | l => l := by
  rcases w with ⟨l, hl⟩
  cases l with
  | nil => rfl
  | cons x xs => cases x <;> rfl

lemma stripB_val (w : Word) :
    (stripB w).1.1 = match w.1 with | Sum.inr _ :: rest => rest | l => l := by
  rcases w with ⟨l, hl⟩
  cases l with
  | nil => rfl
  | cons x xs => cases x <;> rfl

lemma stripA_actAWord (a : ZMod 35) (w : Word) :
    stripA (actAWord a w) = actABlack a (stripA w) := by
  apply Subtype.ext; apply Subtype.ext
  rw [stripA_val, actABlack_val, stripA_val]
  rcases w with ⟨l, hl⟩
  cases l with
  | nil => by_cases ha : a = 0 <;> simp [actAWord, tailActA, ha]
  | cons x xs =>
    cases x with
    | inl x' =>
      cases xs with
      | nil => by_cases ha : a + x'.1 = 0 <;> simp [actAWord, tailActA, ha]
      | cons y ys =>
        cases y with
        | inl _ => simp [isAltB] at hl
        | inr y' =>
          dsimp [actAWord]
          rw [tailActA_cons_cons]
    | inr y' =>
      cases xs with
      | nil => by_cases ha : a = 0 <;> simp [actAWord, tailActA, ha]
      | cons z zs =>
        dsimp [actAWord]
        rw [tailActA_cons_cons]

lemma stripB_actAWord (a : ZMod 35) (w : Word) :
    stripB (actAWord a w) = actAWhite a (stripB w) := by
  apply Subtype.ext; apply Subtype.ext
  rw [stripB_val, actAWhite_val, stripB_val]
  rcases w with ⟨l, hl⟩
  cases l with
  | nil => by_cases ha : a = 0 <;> simp [actAWord, tailActA, ha]
  | cons x xs =>
    cases x with
    | inl x' =>
      cases xs with
      | nil => by_cases ha : a + x'.1 = 0 <;> simp [actAWord, tailActA, ha]
      | cons z zs =>
        dsimp [actAWord]
        rw [tailActA_cons_cons]
    | inr y' =>
      cases xs with
      | nil => by_cases ha : a = 0 <;> simp [actAWord, tailActA, ha]
      | cons z zs =>
        cases z with
        | inr _ => simp [isAltB] at hl
        | inl x' =>
          dsimp [actAWord]
          rw [tailActA_cons_cons]

lemma stripA_actBWord (b : ZMod 5) (w : Word) :
    stripA (actBWord b w) = actBBlack b (stripA w) := by
  apply Subtype.ext; apply Subtype.ext
  rw [stripA_val, actBBlack_val, stripA_val]
  rcases w with ⟨l, hl⟩
  cases l with
  | nil => by_cases hb : b = 0 <;> simp [actBWord, tailActB, hb]
  | cons x xs =>
    cases x with
    | inr y' =>
      cases xs with
      | nil => by_cases hb : b + y'.1 = 0 <;> simp [actBWord, tailActB, hb]
      | cons z zs =>
        dsimp [actBWord]
        rw [tailActB_cons_cons]
    | inl x' =>
      cases xs with
      | nil => by_cases hb : b = 0 <;> simp [actBWord, tailActB, hb]
      | cons z zs =>
        cases z with
        | inl _ => simp [isAltB] at hl
        | inr y' =>
          dsimp [actBWord]
          rw [tailActB_cons_cons]

lemma stripB_actBWord (b : ZMod 5) (w : Word) :
    stripB (actBWord b w) = actBWhite b (stripB w) := by
  apply Subtype.ext; apply Subtype.ext
  rw [stripB_val, actBWhite_val, stripB_val]
  rcases w with ⟨l, hl⟩
  cases l with
  | nil => by_cases hb : b = 0 <;> simp [actBWord, tailActB, hb]
  | cons x xs =>
    cases x with
    | inr y' =>
      cases xs with
      | nil => by_cases hb : b + y'.1 = 0 <;> simp [actBWord, tailActB, hb]
      | cons z zs =>
        cases z with
        | inr _ => simp [isAltB] at hl
        | inl x' =>
          dsimp [actBWord]
          rw [tailActB_cons_cons]
    | inl x' =>
      cases xs with
      | nil => by_cases hb : b = 0 <;> simp [actBWord, tailActB, hb]
      | cons z zs =>
        dsimp [actBWord]
        rw [tailActB_cons_cons]

def autA (a : ZMod 35) : T ≃g T where
  toFun := actAV a
  invFun := actAV (-a)
  left_inv v := by rw [actAV_add, neg_add_cancel, actAV_zero]
  right_inv v := by rw [actAV_add, add_neg_cancel, actAV_zero]
  map_rel_iff' {u v} := by
    have hfwd : ∀ (c : ZMod 35) {x y : V}, T.Adj x y → T.Adj (actAV c x) (actAV c y) := by
      intro c x y h
      cases x with
      | black ux =>
        cases y with
        | black _ => exact False.elim h
        | white _ => exact False.elim h
        | edge wy => dsimp [T, TAdj, actAV] at h ⊢; rw [stripA_actAWord, h]
      | white vx =>
        cases y with
        | black _ => exact False.elim h
        | white _ => exact False.elim h
        | edge wy => dsimp [T, TAdj, actAV] at h ⊢; rw [stripB_actAWord, h]
      | edge wx =>
        cases y with
        | edge _ => exact False.elim h
        | black uy => dsimp [T, TAdj, actAV] at h ⊢; rw [stripA_actAWord, h]
        | white vy => dsimp [T, TAdj, actAV] at h ⊢; rw [stripB_actAWord, h]
    constructor
    · intro h
      have h1 := hfwd (-a) h
      dsimp at h1
      rwa [actAV_add, neg_add_cancel, actAV_zero, actAV_add, neg_add_cancel, actAV_zero] at h1
    · exact hfwd a

def autB (b : ZMod 5) : T ≃g T where
  toFun := actBV b
  invFun := actBV (-b)
  left_inv v := by rw [actBV_add, neg_add_cancel, actBV_zero]
  right_inv v := by rw [actBV_add, add_neg_cancel, actBV_zero]
  map_rel_iff' {u v} := by
    have hfwd : ∀ (c : ZMod 5) {x y : V}, T.Adj x y → T.Adj (actBV c x) (actBV c y) := by
      intro c x y h
      cases x with
      | black ux =>
        cases y with
        | black _ => exact False.elim h
        | white _ => exact False.elim h
        | edge wy => dsimp [T, TAdj, actBV] at h ⊢; rw [stripA_actBWord, h]
      | white vx =>
        cases y with
        | black _ => exact False.elim h
        | white _ => exact False.elim h
        | edge wy => dsimp [T, TAdj, actBV] at h ⊢; rw [stripB_actBWord, h]
      | edge wx =>
        cases y with
        | edge _ => exact False.elim h
        | black uy => dsimp [T, TAdj, actBV] at h ⊢; rw [stripA_actBWord, h]
        | white vy => dsimp [T, TAdj, actBV] at h ⊢; rw [stripB_actBWord, h]
    constructor
    · intro h
      have h1 := hfwd (-b) h
      dsimp at h1
      rwa [actBV_add, neg_add_cancel, actBV_zero, actBV_add, neg_add_cancel, actBV_zero] at h1
    · exact hfwd b

lemma exists_shrink (l : List Letter) (hl : l ≠ []) :
    (∃ a : ZMod 35, (tailActA a l).length < l.length) ∨
    (∃ b : ZMod 5, (tailActB b l).length < l.length) := by
  induction l with
  | nil => exact False.elim (hl rfl)
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases x with
      | inl a => left; exact ⟨-a.1, by simp [tailActA]⟩
      | inr b => right; exact ⟨-b.1, by simp [tailActB]⟩
    | cons y ys =>
      rcases ih (by simp) with ⟨a, ha⟩ | ⟨b, hb⟩
      · left; exact ⟨a, by simpa [tailActA] using Nat.succ_lt_succ ha⟩
      · right; exact ⟨b, by simpa [tailActB] using Nat.succ_lt_succ hb⟩

lemma orbit_edge (w : Word) : ∃ φ : T ≃g T, φ (V.edge w) = V.edge ⟨[], rfl⟩ := by
  suffices h : ∀ n : ℕ, ∀ w : Word, w.1.length = n → ∃ φ : T ≃g T, φ (V.edge w) = V.edge ⟨[], rfl⟩ from
    h w.1.length w rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hw
    cases hwl : w.1 with
    | nil =>
      refine ⟨1, ?_⟩
      change V.edge w = V.edge ⟨[], rfl⟩
      congr 1; exact Subtype.ext hwl
    | cons x xs =>
      rcases exists_shrink w.1 (by rw [hwl]; simp) with ⟨a, ha⟩ | ⟨b, hb⟩
      · obtain ⟨ψ, hψ⟩ := ih (tailActA a w.1).length (hw ▸ ha) (actAWord a w) rfl
        refine ⟨ψ * autA a, ?_⟩
        change ψ (V.edge (actAWord a w)) = V.edge ⟨[], rfl⟩
        exact hψ
      · obtain ⟨ψ, hψ⟩ := ih (tailActB b w.1).length (hw ▸ hb) (actBWord b w) rfl
        refine ⟨ψ * autB b, ?_⟩
        change ψ (V.edge (actBWord b w)) = V.edge ⟨[], rfl⟩
        exact hψ

lemma orbit_black (u : BlackWord) :
    ∃ φ : T ≃g T, φ (V.black u) = V.black ⟨⟨[], rfl⟩, rfl⟩ := by
  suffices h : ∀ n : ℕ, ∀ u : BlackWord, u.1.1.length = n →
      ∃ φ : T ≃g T, φ (V.black u) = V.black ⟨⟨[], rfl⟩, rfl⟩ from h u.1.1.length u rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u hu
    cases hul : u.1.1 with
    | nil =>
      refine ⟨1, ?_⟩
      change V.black u = V.black ⟨⟨[], rfl⟩, rfl⟩
      congr 1; apply Subtype.ext; exact Subtype.ext hul
    | cons x xs =>
      rcases exists_shrink u.1.1 (by rw [hul]; simp) with ⟨a, ha⟩ | ⟨b, hb⟩
      · have hu' : (actABlack a u).1.1.length < n := by
          have hne : u.1.1 ≠ [] := by rw [hul]; simp
          rw [actABlack_val, if_neg hne, ← hu]
          exact ha
        obtain ⟨ψ, hψ⟩ := ih (actABlack a u).1.1.length hu' (actABlack a u) rfl
        refine ⟨ψ * autA a, ?_⟩
        change ψ (V.black (actABlack a u)) = V.black ⟨⟨[], rfl⟩, rfl⟩
        exact hψ
      · obtain ⟨ψ, hψ⟩ := ih (actBBlack b u).1.1.length (hu ▸ hb) (actBBlack b u) rfl
        refine ⟨ψ * autB b, ?_⟩
        change ψ (V.black (actBBlack b u)) = V.black ⟨⟨[], rfl⟩, rfl⟩
        exact hψ

lemma orbit_white (v : WhiteWord) :
    ∃ φ : T ≃g T, φ (V.white v) = V.white ⟨⟨[], rfl⟩, rfl⟩ := by
  suffices h : ∀ n : ℕ, ∀ v : WhiteWord, v.1.1.length = n →
      ∃ φ : T ≃g T, φ (V.white v) = V.white ⟨⟨[], rfl⟩, rfl⟩ from h v.1.1.length v rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro v hv
    cases hvl : v.1.1 with
    | nil =>
      refine ⟨1, ?_⟩
      change V.white v = V.white ⟨⟨[], rfl⟩, rfl⟩
      congr 1; apply Subtype.ext; exact Subtype.ext hvl
    | cons x xs =>
      rcases exists_shrink v.1.1 (by rw [hvl]; simp) with ⟨a, ha⟩ | ⟨b, hb⟩
      · obtain ⟨ψ, hψ⟩ := ih (actAWhite a v).1.1.length (hv ▸ ha) (actAWhite a v) rfl
        refine ⟨ψ * autA a, ?_⟩
        change ψ (V.white (actAWhite a v)) = V.white ⟨⟨[], rfl⟩, rfl⟩
        exact hψ
      · have hv' : (actBWhite b v).1.1.length < n := by
          have hne : v.1.1 ≠ [] := by rw [hvl]; simp
          rw [actBWhite_val, if_neg hne, ← hv]
          exact hb
        obtain ⟨ψ, hψ⟩ := ih (actBWhite b v).1.1.length hv' (actBWhite b v) rfl
        refine ⟨ψ * autB b, ?_⟩
        change ψ (V.white (actBWhite b v)) = V.white ⟨⟨[], rfl⟩, rfl⟩
        exact hψ

lemma finite_orbits : Finite (MulAction.orbitRel.Quotient (T ≃g T) V) := by
  let b0 : V := V.black ⟨⟨[], rfl⟩, rfl⟩
  let w0 : V := V.white ⟨⟨[], rfl⟩, rfl⟩
  let e0 : V := V.edge ⟨[], rfl⟩
  let f : Unit ⊕ Unit ⊕ Unit → MulAction.orbitRel.Quotient (T ≃g T) V
    | Sum.inl () => Quotient.mk'' b0
    | Sum.inr (Sum.inl ()) => Quotient.mk'' w0
    | Sum.inr (Sum.inr ()) => Quotient.mk'' e0
  refine Finite.of_surjective f ?_
  intro q
  rcases Quotient.exists_rep q with ⟨x, rfl⟩
  cases x with
  | black u =>
    obtain ⟨φ, hφ⟩ := orbit_black u
    exact ⟨Sum.inl (), Quotient.sound ⟨φ, hφ⟩⟩
  | white v =>
    obtain ⟨φ, hφ⟩ := orbit_white v
    exact ⟨Sum.inr (Sum.inl ()), Quotient.sound ⟨φ, hφ⟩⟩
  | edge w =>
    obtain ⟨φ, hφ⟩ := orbit_edge w
    exact ⟨Sum.inr (Sum.inr ()), Quotient.sound ⟨φ, hφ⟩⟩

-- Part 2: Adjacency operator A on ℓ²(V) and IsSelfAdjoint A

noncomputable def nbrFinset : V → Finset V
  | V.black u =>
    if h : u.1.1 = [] then
      insert (V.edge ⟨[], rfl⟩) (Finset.univ.image fun a : A' => V.edge ⟨[Sum.inl a], rfl⟩)
    else
      insert (V.edge u.1)
        (Finset.univ.image fun a : A' =>
          V.edge ⟨Sum.inl a :: u.1.1, by
            rcases u with ⟨⟨l, hl⟩, hna⟩
            cases l with
            | nil => exact False.elim (h rfl)
            | cons x xs =>
              cases x with
              | inl _ => simp [endsA] at hna
              | inr y => exact hl⟩)
  | V.white v =>
    if h : v.1.1 = [] then
      insert (V.edge ⟨[], rfl⟩) (Finset.univ.image fun b : B' => V.edge ⟨[Sum.inr b], rfl⟩)
    else
      insert (V.edge v.1)
        (Finset.univ.image fun b : B' =>
          V.edge ⟨Sum.inr b :: v.1.1, by
            rcases v with ⟨⟨l, hl⟩, hnb⟩
            cases l with
            | nil => exact False.elim (h rfl)
            | cons x xs =>
              cases x with
              | inr _ => simp [endsB] at hnb
              | inl x' => exact hl⟩)
  | V.edge w => {V.black (stripA w), V.white (stripB w)}

lemma mem_nbrFinset_iff (u v : V) : v ∈ nbrFinset u ↔ T.Adj u v := by
  classical
  cases u with
  | edge w =>
    cases v with
    | edge _ => simp [nbrFinset, T, TAdj]
    | black u' =>
      simp only [nbrFinset, Finset.mem_insert, Finset.mem_singleton, V.black.injEq,
        reduceCtorEq, or_false, T, TAdj]
      exact eq_comm
    | white v' =>
      simp only [nbrFinset, Finset.mem_insert, Finset.mem_singleton, V.white.injEq,
        reduceCtorEq, false_or, T, TAdj]
      exact eq_comm
  | black u' =>
    cases v with
    | black _ =>
      dsimp [nbrFinset]
      split_ifs <;> simp [T, TAdj]
    | white _ =>
      dsimp [nbrFinset]
      split_ifs <;> simp [T, TAdj]
    | edge w =>
      dsimp [nbrFinset, T, TAdj]
      split_ifs with h
      · simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, V.edge.injEq]
        constructor
        · rintro (rfl | ⟨a, ha⟩)
          · apply Subtype.ext; apply Subtype.ext; exact h.symm
          · rw [← ha]; apply Subtype.ext; apply Subtype.ext; exact h.symm
        · intro hs
          rcases w with ⟨lw, hlw⟩
          cases lw with
          | nil => left; rfl
          | cons x xs =>
            cases x with
            | inr y =>
              have := congrArg (fun z : BlackWord => z.1.1) hs
              rw [stripA_val] at this
              simp [h] at this
            | inl a =>
              have hs' : xs = [] := by
                have := congrArg (fun z : BlackWord => z.1.1) hs
                simp [stripA_val] at this
                exact this.trans h
              right; refine ⟨a, Subtype.ext ?_⟩; simp [hs']
      · simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, V.edge.injEq]
        constructor
        · rintro (rfl | ⟨a, ha⟩)
          · apply Subtype.ext; apply Subtype.ext
            rw [stripA_val]
            rcases u' with ⟨⟨lu, hlu⟩, hna⟩
            cases lu with
            | nil => exact False.elim (h rfl)
            | cons x xs =>
              cases x with
              | inl _ => simp [endsA] at hna
              | inr y => rfl
          · rw [← ha]; apply Subtype.ext; apply Subtype.ext; rfl
        · intro hs
          rcases w with ⟨lw, hlw⟩
          cases lw with
          | nil =>
            exfalso; apply h
            have := congrArg (fun z : BlackWord => z.1.1) hs
            simp [stripA_val] at this
            exact this
          | cons x xs =>
            cases x with
            | inr y =>
              left; apply Subtype.ext
              have := congrArg (fun z : BlackWord => z.1.1) hs
              simp [stripA_val] at this
              exact this
            | inl a =>
              right; refine ⟨a, Subtype.ext ?_⟩
              have := congrArg (fun z : BlackWord => z.1.1) hs
              simp [stripA_val] at this
              simp [this]
  | white v' =>
    cases v with
    | black _ =>
      dsimp [nbrFinset]
      split_ifs <;> simp [T, TAdj]
    | white _ =>
      dsimp [nbrFinset]
      split_ifs <;> simp [T, TAdj]
    | edge w =>
      dsimp [nbrFinset, T, TAdj]
      split_ifs with h
      · simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, V.edge.injEq]
        constructor
        · rintro (rfl | ⟨b, hb⟩)
          · apply Subtype.ext; apply Subtype.ext; exact h.symm
          · rw [← hb]; apply Subtype.ext; apply Subtype.ext; exact h.symm
        · intro hs
          rcases w with ⟨lw, hlw⟩
          cases lw with
          | nil => left; rfl
          | cons x xs =>
            cases x with
            | inl a =>
              have := congrArg (fun z : WhiteWord => z.1.1) hs
              rw [stripB_val] at this
              simp [h] at this
            | inr b =>
              have hs' : xs = [] := by
                have := congrArg (fun z : WhiteWord => z.1.1) hs
                simp [stripB_val] at this
                exact this.trans h
              right; refine ⟨b, Subtype.ext ?_⟩; simp [hs']
      · simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, V.edge.injEq]
        constructor
        · rintro (rfl | ⟨b, hb⟩)
          · apply Subtype.ext; apply Subtype.ext
            rw [stripB_val]
            rcases v' with ⟨⟨lv, hlv⟩, hnb⟩
            cases lv with
            | nil => exact False.elim (h rfl)
            | cons x xs =>
              cases x with
              | inr _ => simp [endsB] at hnb
              | inl a => rfl
          · rw [← hb]; apply Subtype.ext; apply Subtype.ext; rfl
        · intro hs
          rcases w with ⟨lw, hlw⟩
          cases lw with
          | nil =>
            exfalso; apply h
            have := congrArg (fun z : WhiteWord => z.1.1) hs
            simp [stripB_val] at this
            exact this
          | cons x xs =>
            cases x with
            | inl a =>
              left; apply Subtype.ext
              have := congrArg (fun z : WhiteWord => z.1.1) hs
              simp [stripB_val] at this
              exact this
            | inr b =>
              right; refine ⟨b, Subtype.ext ?_⟩
              have := congrArg (fun z : WhiteWord => z.1.1) hs
              simp [stripB_val] at this
              simp [this]

lemma nbrFinset_symm {u v : V} (h : v ∈ nbrFinset u) : u ∈ nbrFinset v := by
  rw [mem_nbrFinset_iff] at h ⊢
  exact h.symm

lemma card_A' : Fintype.card A' = 34 := by decide
lemma card_B' : Fintype.card B' = 4 := by decide

lemma card_nbrFinset_le (u : V) : (nbrFinset u).card ≤ 35 := by
  have hA : ∀ (f : A' → V), (Finset.univ.image f).card ≤ 34 := fun f =>
    Finset.card_image_le.trans (by rw [Finset.card_univ, card_A'])
  have hB : ∀ (f : B' → V), (Finset.univ.image f).card ≤ 4 := fun f =>
    Finset.card_image_le.trans (by rw [Finset.card_univ, card_B'])
  cases u with
  | edge w =>
    dsimp [nbrFinset]
    exact (Finset.card_insert_le _ _).trans (by simp)
  | black u' =>
    dsimp [nbrFinset]
    split_ifs
    · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (hA _))
    · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (hA _))
  | white v' =>
    dsimp [nbrFinset]
    split_ifs
    · exact (Finset.card_insert_le _ _).trans (Nat.le_trans (Nat.succ_le_succ (hB _)) (by decide))
    · exact (Finset.card_insert_le _ _).trans (Nat.le_trans (Nat.succ_le_succ (hB _)) (by decide))

lemma lp_norm_sq_eq_tsum (f : lp (fun _ : V => ℂ) 2) :
    ‖f‖ ^ 2 = ∑' v : V, ‖f v‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) f
  simpa using h

lemma lp_summable_norm_sq (f : lp (fun _ : V => ℂ) 2) :
    Summable (fun v : V => ‖f v‖ ^ 2) := by
  have h := (lp.memℓp f).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
  simpa using h

lemma sum_nbr_norm_sq_le (f : lp (fun _ : V => ℂ) 2) (S : Finset V) :
    ∑ v ∈ S, ∑ w ∈ nbrFinset v, ‖f w‖ ^ 2 ≤ 35 * ‖f‖ ^ 2 := by
  classical
  let W := S.biUnion nbrFinset
  have h1 : ∑ v ∈ S, ∑ w ∈ nbrFinset v, ‖f w‖ ^ 2 =
      ∑ v ∈ S, ∑ w ∈ W, if w ∈ nbrFinset v then ‖f w‖ ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext w
    simp [W]
    exact fun hw => ⟨v, hv, hw⟩
  rw [h1, Finset.sum_comm]
  have h2 : ∑ w ∈ W, ∑ v ∈ S, (if w ∈ nbrFinset v then ‖f w‖ ^ 2 else 0) ≤
      ∑ w ∈ W, 35 * ‖f w‖ ^ 2 := by
    refine Finset.sum_le_sum fun w _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hsub : S.filter (fun v => w ∈ nbrFinset v) ⊆ nbrFinset w := by
      intro v hv
      exact nbrFinset_symm (Finset.mem_filter.mp hv).2
    have hcard : (S.filter (fun v => w ∈ nbrFinset v)).card ≤ 35 :=
      (Finset.card_le_card hsub).trans (card_nbrFinset_le w)
    exact_mod_cast hcard
  refine h2.trans ?_
  rw [← Finset.mul_sum, lp_norm_sq_eq_tsum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact (lp_summable_norm_sq f).sum_le_tsum W (fun _ _ => sq_nonneg _)

noncomputable def adjFun (f : V → ℂ) (v : V) : ℂ := ∑ w ∈ nbrFinset v, f w

lemma adjFun_sum_norm_sq_le (f : lp (fun _ : V => ℂ) 2) (S : Finset V) :
    ∑ v ∈ S, ‖adjFun f v‖ ^ 2 ≤ 35 ^ 2 * ‖f‖ ^ 2 := by
  have h1 : ∀ v : V, ‖adjFun f v‖ ^ 2 ≤ 35 * ∑ w ∈ nbrFinset v, ‖f w‖ ^ 2 := by
    intro v
    have htri : ‖adjFun f v‖ ≤ ∑ w ∈ nbrFinset v, ‖f w‖ := norm_sum_le _ _
    have hsq1 : ‖adjFun f v‖ ^ 2 ≤ (∑ w ∈ nbrFinset v, ‖f w‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcs := sq_sum_le_card_mul_sum_sq (s := nbrFinset v) (f := fun w => ‖f w‖)
    have hcard : ((nbrFinset v).card : ℝ) ≤ 35 := by exact_mod_cast card_nbrFinset_le v
    have hsum_nn : 0 ≤ ∑ w ∈ nbrFinset v, ‖f w‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact hsq1.trans (hcs.trans (mul_le_mul_of_nonneg_right hcard hsum_nn))
  calc
    ∑ v ∈ S, ‖adjFun f v‖ ^ 2
        ≤ ∑ v ∈ S, 35 * ∑ w ∈ nbrFinset v, ‖f w‖ ^ 2 := Finset.sum_le_sum fun v _ => h1 v
    _ = 35 * ∑ v ∈ S, ∑ w ∈ nbrFinset v, ‖f w‖ ^ 2 := by rw [← Finset.mul_sum]
    _ ≤ 35 * (35 * ‖f‖ ^ 2) := mul_le_mul_of_nonneg_left (sum_nbr_norm_sq_le f S) (by norm_num)
    _ = 35 ^ 2 * ‖f‖ ^ 2 := by ring

lemma adjFun_memℓp (f : lp (fun _ : V => ℂ) 2) : Memℓp (adjFun f) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  have hsum : Summable (fun v : V => ‖adjFun f v‖ ^ 2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) (fun S => adjFun_sum_norm_sq_le f S)
  simpa using hsum

noncomputable def adjLM : lp (fun _ : V => ℂ) 2 →ₗ[ℂ] lp (fun _ : V => ℂ) 2 where
  toFun f := ⟨adjFun f, adjFun_memℓp f⟩
  map_add' f g := by
    ext v
    change adjFun (f + g) v = adjFun f v + adjFun g v
    simp [adjFun, Finset.sum_add_distrib]
  map_smul' c f := by
    ext v
    change adjFun (c • f) v = c * adjFun f v
    simp [adjFun, Finset.mul_sum]

noncomputable def A : lp (fun _ : V => ℂ) 2 →L[ℂ] lp (fun _ : V => ℂ) 2 :=
  LinearMap.mkContinuous adjLM 35 (fun f => by
    have hnorm : ‖adjLM f‖ ^ 2 ≤ (35 * ‖f‖) ^ 2 := by
      rw [lp_norm_sq_eq_tsum]
      have hhas := (lp_summable_norm_sq (adjLM f)).hasSum
      have htsum : ∑' v : V, ‖(adjLM f) v‖ ^ 2 ≤ 35 ^ 2 * ‖f‖ ^ 2 :=
        le_of_tendsto hhas (Filter.Eventually.of_forall fun S => adjFun_sum_norm_sq_le f S)
      simpa [mul_pow] using htsum
    nlinarith [norm_nonneg (adjLM f), norm_nonneg f])

lemma A_apply_eq (f : lp (fun _ : V => ℂ) 2) (v : V) :
    (A f) v = ∑' w : T.neighborSet v, f w.1 := by
  have h1 : (A f) v = ∑ w ∈ nbrFinset v, f w := rfl
  rw [h1]
  have hset : (nbrFinset v : Set V) = T.neighborSet v := by
    ext w
    exact mem_nbrFinset_iff v w
  rw [← hset, tsum_subtype (nbrFinset v : Set V) (fun w => f w)]
  rw [tsum_eq_sum (s := nbrFinset v) (fun w hw => Set.indicator_of_notMem hw _)]
  exact Finset.sum_congr rfl fun w hw => (Set.indicator_of_mem hw _).symm

lemma A_isSelfAdjoint : IsSelfAdjoint A := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  change ∑' v : V, inner ℂ ((A f) v) (g v) = ∑' v : V, inner ℂ (f v) ((A g) v)
  let EdgePair := Σ v : V, { w : V // w ∈ nbrFinset v }
  have hsumm : ∀ (x y : lp (fun _ : V => ℂ) 2),
      Summable (fun p : EdgePair => inner ℂ (x p.2.1) (y p.1)) := by
    intro x y
    refine Summable.of_norm_bounded (g := fun p : EdgePair => (‖x p.2.1‖ ^ 2 + ‖y p.1‖ ^ 2) / 2) ?_ ?_
    · refine summable_of_sum_le (c := (35 * ‖x‖ ^ 2 + 35 * ‖y‖ ^ 2) / 2)
        (fun p => by positivity) (fun S => ?_)
      classical
      let U := S.image (fun p => p.2.1)
      let W := S.image (fun p => p.1)
      have hsub1 : ∀ w, (S.filter (fun p : EdgePair => p.2.1 = w)).card ≤ 35 := by
        intro w
        let inj : EdgePair → V := fun p => p.1
        have hinj : Set.InjOn inj (S.filter (fun p : EdgePair => p.2.1 = w)) := by
          intro p1 hp1 p2 hp2 h
          have hp1' := (Finset.mem_filter.mp hp1).2
          have hp2' := (Finset.mem_filter.mp hp2).2
          rcases p1 with ⟨v1, ⟨w1, hw1⟩⟩
          rcases p2 with ⟨v2, ⟨w2, hw2⟩⟩
          dsimp [inj] at h; dsimp at hp1' hp2'
          subst h; subst hp1'; subst hp2'; rfl
        have himg : (S.filter (fun p : EdgePair => p.2.1 = w)).image inj ⊆ nbrFinset w := by
          intro v hv
          rcases Finset.mem_image.mp hv with ⟨p, hp, rfl⟩
          have hpw := (Finset.mem_filter.mp hp).2
          exact nbrFinset_symm (hpw ▸ p.2.2)
        rw [← Finset.card_image_of_injOn hinj]
        exact (Finset.card_le_card himg).trans (card_nbrFinset_le w)
      have hsub2 : ∀ v, (S.filter (fun p : EdgePair => p.1 = v)).card ≤ 35 := by
        intro v
        let inj : EdgePair → V := fun p => p.2.1
        have hinj : Set.InjOn inj (S.filter (fun p : EdgePair => p.1 = v)) := by
          intro p1 hp1 p2 hp2 h
          have hp1' := (Finset.mem_filter.mp hp1).2
          have hp2' := (Finset.mem_filter.mp hp2).2
          rcases p1 with ⟨v1, ⟨w1, hw1⟩⟩
          rcases p2 with ⟨v2, ⟨w2, hw2⟩⟩
          dsimp [inj] at h; dsimp at hp1' hp2'
          subst hp1'; subst hp2'; congr 1; exact Subtype.ext h
        have himg : (S.filter (fun p : EdgePair => p.1 = v)).image inj ⊆ nbrFinset v := by
          intro w hw
          rcases Finset.mem_image.mp hw with ⟨p, hp, rfl⟩
          have hpv := (Finset.mem_filter.mp hp).2
          exact hpv ▸ p.2.2
        rw [← Finset.card_image_of_injOn hinj]
        exact (Finset.card_le_card himg).trans (card_nbrFinset_le v)
      have hsx : ∑ p ∈ S, ‖x p.2.1‖ ^ 2 ≤ 35 * ‖x‖ ^ 2 := by
        calc
          ∑ p ∈ S, ‖x p.2.1‖ ^ 2 = ∑ w ∈ U, ∑ p ∈ S, (if p.2.1 = w then ‖x w‖ ^ 2 else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p hp => ?_
            simp [U, Finset.mem_image.mpr ⟨p, hp, rfl⟩]
          _ = ∑ w ∈ U, ((S.filter (fun p => p.2.1 = w)).card : ℝ) * ‖x w‖ ^ 2 := by
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ w ∈ U, 35 * ‖x w‖ ^ 2 :=
            Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hsub1 w) (sq_nonneg _)
          _ ≤ 35 * ‖x‖ ^ 2 := by
            rw [← Finset.mul_sum, lp_norm_sq_eq_tsum]
            exact mul_le_mul_of_nonneg_left ((lp_summable_norm_sq x).sum_le_tsum U (fun _ _ => sq_nonneg _)) (by norm_num)
      have hsy : ∑ p ∈ S, ‖y p.1‖ ^ 2 ≤ 35 * ‖y‖ ^ 2 := by
        calc
          ∑ p ∈ S, ‖y p.1‖ ^ 2 = ∑ v ∈ W, ∑ p ∈ S, (if p.1 = v then ‖y v‖ ^ 2 else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p hp => ?_
            simp [W, Finset.mem_image.mpr ⟨p, hp, rfl⟩]
          _ = ∑ v ∈ W, ((S.filter (fun p => p.1 = v)).card : ℝ) * ‖y v‖ ^ 2 := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ v ∈ W, 35 * ‖y v‖ ^ 2 :=
            Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hsub2 v) (sq_nonneg _)
          _ ≤ 35 * ‖y‖ ^ 2 := by
            rw [← Finset.mul_sum, lp_norm_sq_eq_tsum]
            exact mul_le_mul_of_nonneg_left ((lp_summable_norm_sq y).sum_le_tsum W (fun _ _ => sq_nonneg _)) (by norm_num)
      calc
        ∑ p ∈ S, (‖x p.2.1‖ ^ 2 + ‖y p.1‖ ^ 2) / 2
            = (∑ p ∈ S, ‖x p.2.1‖ ^ 2 + ∑ p ∈ S, ‖y p.1‖ ^ 2) / 2 := by
              rw [← Finset.sum_div, Finset.sum_add_distrib]
        _ ≤ (35 * ‖x‖ ^ 2 + 35 * ‖y‖ ^ 2) / 2 := by linarith
    · intro p
      have hcs : ‖inner ℂ (x p.2.1) (y p.1)‖ ≤ ‖x p.2.1‖ * ‖y p.1‖ := norm_inner_le_norm _ _
      nlinarith [sq_nonneg (‖x p.2.1‖ - ‖y p.1‖), hcs]
  let swapEP : EdgePair ≃ EdgePair :=
    { toFun := fun p => ⟨p.2.1, ⟨p.1, nbrFinset_symm p.2.2⟩⟩
      invFun := fun p => ⟨p.2.1, ⟨p.1, nbrFinset_symm p.2.2⟩⟩
      left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
  have hL : ∑' v : V, inner ℂ ((A f) v) (g v) = ∑' p : EdgePair, inner ℂ (f p.2.1) (g p.1) := by
    rw [(hsumm f g).tsum_sigma' (fun v => (hasSum_fintype _).summable)]
    refine tsum_congr fun v => ?_
    have hfv : (A f) v = ∑ w ∈ nbrFinset v, f w := rfl
    rw [hfv, sum_inner, tsum_fintype]
    rw [← (nbrFinset v).sum_coe_sort (fun w => inner ℂ (f w) (g v))]
  have hR : ∑' v : V, inner ℂ (f v) ((A g) v) = ∑' p : EdgePair, inner ℂ (f p.1) (g p.2.1) := by
    have hsummR : Summable (fun p : EdgePair => inner ℂ (f p.1) (g p.2.1)) :=
      Summable.of_norm_bounded (g := fun p : EdgePair => ‖inner ℂ (g p.2.1) (f p.1)‖)
        (hsumm g f).norm (fun p => by rw [norm_inner_symm])
    rw [hsummR.tsum_sigma' (fun v => (hasSum_fintype _).summable)]
    refine tsum_congr fun v => ?_
    have hgv : (A g) v = ∑ w ∈ nbrFinset v, g w := rfl
    rw [hgv, inner_sum, tsum_fintype]
    rw [← (nbrFinset v).sum_coe_sort (fun w => inner ℂ (f v) (g w))]
  rw [hL, hR, ← swapEP.tsum_eq]
  rfl

lemma isUnit_of_isSelfAdjoint_of_boundedBelow {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : H →L[ℂ] H)
    (hS : IsSelfAdjoint S) {c : ℝ} (hc : 0 < c) (hb : ∀ x : H, c * ‖x‖ ≤ ‖S x‖) :
    IsUnit S := by
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  refine ⟨?_, ?_⟩
  · intro x y hxy
    have h0 : S (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hle := hb (x - y)
    rw [h0, norm_zero] at hle
    have hn : ‖x - y‖ ≤ 0 := by nlinarith
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hn)
  · change Function.Surjective (S : H →ₗ[ℂ] H)
    rw [← LinearMap.range_eq_top]
    let K : Submodule ℂ H := LinearMap.range (S : H →ₗ[ℂ] H)
    have hK_seq : IsSeqClosed (K : Set H) := by
      intro u y hu hlim
      choose x hx using fun n => hu n
      have hcauchy : CauchySeq u := hlim.cauchySeq
      have hcx : CauchySeq x := by
        rw [Metric.cauchySeq_iff] at hcauchy ⊢
        intro ε hε
        obtain ⟨N, hN⟩ := hcauchy (c * ε) (mul_pos hc hε)
        refine ⟨N, fun m hm n hn => ?_⟩
        have h1 : c * ‖x m - x n‖ ≤ ‖S (x m) - S (x n)‖ := by
          rw [← map_sub]; exact hb (x m - x n)
        have h2 : dist (u m) (u n) < c * ε := hN m hm n hn
        rw [← hx m, ← hx n, dist_eq_norm] at h2
        change ‖S (x m) - S (x n)‖ < c * ε at h2
        rw [dist_eq_norm]
        nlinarith
      obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hcx
      have ht' : u = ⇑S ∘ x := funext fun n => (hx n).symm
      have ht : Filter.Tendsto u Filter.atTop (nhds (S x₀)) := by
        rw [ht']; exact (S.continuous.tendsto x₀).comp hx₀
      exact ⟨x₀, tendsto_nhds_unique ht hlim⟩
    have hK_closed : IsClosed (K : Set H) := hK_seq.isClosed
    have : CompleteSpace K := hK_closed.completeSpace_coe
    rw [← Submodule.orthogonal_eq_bot_iff]
    rw [Submodule.eq_bot_iff]
    intro y hy
    have hsym := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hS)
    have h0 : inner ℂ ((S : H →ₗ[ℂ] H) (S y)) y = 0 := hy (S (S y)) ⟨S y, rfl⟩
    rw [hsym (S y) y] at h0
    have h0' : inner ℂ (S y) (S y) = 0 := h0
    rw [inner_self_eq_norm_sq_to_K] at h0'
    have hSy_norm : ‖S y‖ = 0 := sq_eq_zero_iff.mp (Complex.ofReal_eq_zero.mp (by simpa using h0'))
    have hSy : S y = 0 := norm_eq_zero.mp hSy_norm
    have hle := hb y
    rw [hSy, norm_zero] at hle
    exact norm_le_zero_iff.mp (by nlinarith)

-- Part 3: Spectral gaps at ±3 and ±1

def VEquiv : V ≃ BlackWord ⊕ WhiteWord ⊕ Word where
  toFun
    | V.black u => Sum.inl u
    | V.white v => Sum.inr (Sum.inl v)
    | V.edge w => Sum.inr (Sum.inr w)
  invFun
    | Sum.inl u => V.black u
    | Sum.inr (Sum.inl v) => V.white v
    | Sum.inr (Sum.inr w) => V.edge w
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with u | (v | w) <;> rfl

lemma summable_black (f : lp (fun _ : V => ℂ) 2) :
    Summable (fun u : BlackWord => ‖f (V.black u)‖ ^ 2) :=
  (lp_summable_norm_sq f).comp_injective (fun _ _ h => by injection h)

lemma summable_white (f : lp (fun _ : V => ℂ) 2) :
    Summable (fun v : WhiteWord => ‖f (V.white v)‖ ^ 2) :=
  (lp_summable_norm_sq f).comp_injective (fun _ _ h => by injection h)

lemma summable_edge (f : lp (fun _ : V => ℂ) 2) :
    Summable (fun w : Word => ‖f (V.edge w)‖ ^ 2) :=
  (lp_summable_norm_sq f).comp_injective (fun _ _ h => by injection h)

noncomputable def NU (f : lp (fun _ : V => ℂ) 2) : ℝ :=
  ∑' u : BlackWord, ‖f (V.black u)‖ ^ 2

noncomputable def NW (f : lp (fun _ : V => ℂ) 2) : ℝ :=
  ∑' v : WhiteWord, ‖f (V.white v)‖ ^ 2

noncomputable def NE (f : lp (fun _ : V => ℂ) 2) : ℝ :=
  ∑' w : Word, ‖f (V.edge w)‖ ^ 2

lemma norm_sq_split (f : lp (fun _ : V => ℂ) 2) :
    ‖f‖ ^ 2 = NU f + NW f + NE f := by
  let gB : V → ℝ := fun v => match v with | V.black _ => ‖f v‖ ^ 2 | _ => 0
  let gW : V → ℝ := fun v => match v with | V.white _ => ‖f v‖ ^ 2 | _ => 0
  let gE : V → ℝ := fun v => match v with | V.edge _ => ‖f v‖ ^ 2 | _ => 0
  have hs0 := lp_summable_norm_sq f
  have hsB : Summable gB := Summable.of_nonneg_of_le (fun v => by cases v <;> positivity)
    (fun v => by cases v <;> simp [gB]) hs0
  have hsW : Summable gW := Summable.of_nonneg_of_le (fun v => by cases v <;> positivity)
    (fun v => by cases v <;> simp [gW]) hs0
  have hsE : Summable gE := Summable.of_nonneg_of_le (fun v => by cases v <;> positivity)
    (fun v => by cases v <;> simp [gE]) hs0
  have hsplit : (fun v : V => ‖f v‖ ^ 2) = fun v => gB v + gW v + gE v := by
    ext v; cases v <;> simp [gB, gW, gE]
  have hB : NU f = ∑' v : V, gB v := by
    refine tsum_eq_tsum_of_ne_zero_bij (fun v => match h : v.1 with
      | V.black u => u
      | V.white _ => False.elim (v.2 (by rw [h]))
      | V.edge _ => False.elim (v.2 (by rw [h]))) ?_ ?_ ?_
    · rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ h
      cases v₁ with
      | black u₁ =>
        cases v₂ with
        | black u₂ =>
          dsimp at h
          subst h; rfl
        | white _ => exact False.elim (hv₂ rfl)
        | edge _ => exact False.elim (hv₂ rfl)
      | white _ => exact False.elim (hv₁ rfl)
      | edge _ => exact False.elim (hv₁ rfl)
    · intro u hu
      exact ⟨⟨V.black u, hu⟩, rfl⟩
    · rintro ⟨v, hv⟩
      cases v with
      | black u => rfl
      | white _ => exact False.elim (hv rfl)
      | edge _ => exact False.elim (hv rfl)
  have hW : NW f = ∑' v : V, gW v := by
    refine tsum_eq_tsum_of_ne_zero_bij (fun v => match h : v.1 with
      | V.white w => w
      | V.black _ => False.elim (v.2 (by rw [h]))
      | V.edge _ => False.elim (v.2 (by rw [h]))) ?_ ?_ ?_
    · rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ h
      cases v₁ with
      | white w₁ =>
        cases v₂ with
        | white w₂ =>
          dsimp at h
          subst h; rfl
        | black _ => exact False.elim (hv₂ rfl)
        | edge _ => exact False.elim (hv₂ rfl)
      | black _ => exact False.elim (hv₁ rfl)
      | edge _ => exact False.elim (hv₁ rfl)
    · intro w hw
      exact ⟨⟨V.white w, hw⟩, rfl⟩
    · rintro ⟨v, hv⟩
      cases v with
      | white w => rfl
      | black _ => exact False.elim (hv rfl)
      | edge _ => exact False.elim (hv rfl)
  have hE : NE f = ∑' v : V, gE v := by
    refine tsum_eq_tsum_of_ne_zero_bij (fun v => match h : v.1 with
      | V.edge e => e
      | V.black _ => False.elim (v.2 (by rw [h]))
      | V.white _ => False.elim (v.2 (by rw [h]))) ?_ ?_ ?_
    · rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ h
      cases v₁ with
      | edge e₁ =>
        cases v₂ with
        | edge e₂ =>
          dsimp at h
          subst h; rfl
        | black _ => exact False.elim (hv₂ rfl)
        | white _ => exact False.elim (hv₂ rfl)
      | black _ => exact False.elim (hv₁ rfl)
      | white _ => exact False.elim (hv₁ rfl)
    · intro e he
      exact ⟨⟨V.edge e, he⟩, rfl⟩
    · rintro ⟨v, hv⟩
      cases v with
      | edge e => rfl
      | black _ => exact False.elim (hv rfl)
      | white _ => exact False.elim (hv rfl)
  rw [lp_norm_sq_eq_tsum, hsplit, (hsB.add hsW).tsum_add hsE, hsB.tsum_add hsW, ← hB, ← hW, ← hE]

def consBlack (u : BlackWord) (h : u.1.1 ≠ []) (a : A') : Word :=
  ⟨Sum.inl a :: u.1.1, by
    rcases u with ⟨⟨l, hl⟩, hna⟩
    cases l with
    | nil => exact False.elim (h rfl)
    | cons x xs =>
      cases x with
      | inl _ => simp [endsA] at hna
      | inr _ => exact hl⟩

def consWhite (v : WhiteWord) (h : v.1.1 ≠ []) (b : B') : Word :=
  ⟨Sum.inr b :: v.1.1, by
    rcases v with ⟨⟨l, hl⟩, hnb⟩
    cases l with
    | nil => exact False.elim (h rfl)
    | cons x xs =>
      cases x with
      | inr _ => simp [endsB] at hnb
      | inl _ => exact hl⟩

noncomputable def nbrsBlack (u : BlackWord) : Finset Word :=
  if h : u.1.1 = [] then
    insert ⟨[], rfl⟩ (Finset.univ.image fun a : A' => ⟨[Sum.inl a], rfl⟩)
  else
    insert u.1 (Finset.univ.image fun a : A' => consBlack u h a)

noncomputable def nbrsWhite (v : WhiteWord) : Finset Word :=
  if h : v.1.1 = [] then
    insert ⟨[], rfl⟩ (Finset.univ.image fun b : B' => ⟨[Sum.inr b], rfl⟩)
  else
    insert v.1 (Finset.univ.image fun b : B' => consWhite v h b)

lemma image_nbrsBlack (u : BlackWord) : (nbrsBlack u).image V.edge = nbrFinset (V.black u) := by
  classical
  dsimp [nbrsBlack, nbrFinset, consBlack]
  split_ifs <;> simp [Finset.image_insert, Finset.image_image, Function.comp_def]

lemma image_nbrsWhite (v : WhiteWord) : (nbrsWhite v).image V.edge = nbrFinset (V.white v) := by
  classical
  dsimp [nbrsWhite, nbrFinset, consWhite]
  split_ifs <;> simp [Finset.image_insert, Finset.image_image, Function.comp_def]

lemma mem_nbrsBlack_iff (u : BlackWord) (w : Word) : w ∈ nbrsBlack u ↔ stripA w = u := by
  have hinj : Function.Injective V.edge := fun _ _ h => by injection h
  rw [← hinj.mem_finset_image, image_nbrsBlack, mem_nbrFinset_iff]
  rfl

lemma mem_nbrsWhite_iff (v : WhiteWord) (w : Word) : w ∈ nbrsWhite v ↔ stripB w = v := by
  have hinj : Function.Injective V.edge := fun _ _ h => by injection h
  rw [← hinj.mem_finset_image, image_nbrsWhite, mem_nbrFinset_iff]
  rfl

lemma card_nbrsBlack (u : BlackWord) : (nbrsBlack u).card = 35 := by
  classical
  dsimp [nbrsBlack]
  split_ifs with h
  · have hnot : (⟨[], rfl⟩ : Word) ∉ Finset.univ.image (fun a : A' => (⟨[Sum.inl a], rfl⟩ : Word)) := by
      simp [Subtype.ext_iff]
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective]
    · rw [Finset.card_univ, card_A']
    · intro a₁ a₂ ha; simp [Subtype.ext_iff] at ha; exact Subtype.ext ha
  · have hnot : u.1 ∉ Finset.univ.image (fun a : A' => consBlack u h a) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Subtype.ext_iff, consBlack]
      rintro ⟨a, ha⟩
      rcases u with ⟨⟨l, hl⟩, hna⟩
      cases l with
      | nil => exact h rfl
      | cons x xs =>
        cases x with
        | inl _ => simp [endsA] at hna
        | inr y => simp at ha
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective]
    · rw [Finset.card_univ, card_A']
    · intro a₁ a₂ ha; simp [Subtype.ext_iff, consBlack] at ha; exact Subtype.ext ha

lemma card_nbrsWhite (v : WhiteWord) : (nbrsWhite v).card = 5 := by
  classical
  dsimp [nbrsWhite]
  split_ifs with h
  · have hnot : (⟨[], rfl⟩ : Word) ∉ Finset.univ.image (fun b : B' => (⟨[Sum.inr b], rfl⟩ : Word)) := by
      simp [Subtype.ext_iff]
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective]
    · rw [Finset.card_univ, card_B']
    · intro b₁ b₂ hb; simp [Subtype.ext_iff] at hb; exact Subtype.ext hb
  · have hnot : v.1 ∉ Finset.univ.image (fun b : B' => consWhite v h b) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Subtype.ext_iff, consWhite]
      rintro ⟨b, hb⟩
      rcases v with ⟨⟨l, hl⟩, hnb⟩
      cases l with
      | nil => exact h rfl
      | cons x xs =>
        cases x with
        | inr _ => simp [endsB] at hnb
        | inl a => simp at hb
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective]
    · rw [Finset.card_univ, card_B']
    · intro b₁ b₂ hb; simp [Subtype.ext_iff, consWhite] at hb; exact Subtype.ext hb

lemma A_apply_black (f : lp (fun _ : V => ℂ) 2) (u : BlackWord) :
    (A f) (V.black u) = ∑ w ∈ nbrsBlack u, f (V.edge w) := by
  change ∑ x ∈ nbrFinset (V.black u), f x = _
  rw [← image_nbrsBlack, Finset.sum_image]
  intro x _ y _ h; injection h

lemma A_apply_white (f : lp (fun _ : V => ℂ) 2) (v : WhiteWord) :
    (A f) (V.white v) = ∑ w ∈ nbrsWhite v, f (V.edge w) := by
  change ∑ x ∈ nbrFinset (V.white v), f x = _
  rw [← image_nbrsWhite, Finset.sum_image]
  intro x _ y _ h; injection h

lemma A_apply_edge (f : lp (fun _ : V => ℂ) 2) (w : Word) :
    (A f) (V.edge w) = f (V.black (stripA w)) + f (V.white (stripB w)) := by
  change ∑ x ∈ nbrFinset (V.edge w), f x = _
  dsimp [nbrFinset]
  rw [Finset.sum_pair (by simp)]

noncomputable def rU (μ : ℝ) (f : lp (fun _ : V => ℂ) 2) (u : BlackWord) : ℂ :=
  (μ : ℂ) * (((μ : ℂ) • f - A f) (V.black u)) +
    ∑ w ∈ nbrsBlack u, (((μ : ℂ) • f - A f) (V.edge w))

noncomputable def rW (μ : ℝ) (f : lp (fun _ : V => ℂ) 2) (v : WhiteWord) : ℂ :=
  (μ : ℂ) * (((μ : ℂ) • f - A f) (V.white v)) +
    ∑ w ∈ nbrsWhite v, (((μ : ℂ) • f - A f) (V.edge w))

lemma rU_eq (μ : ℝ) (f : lp (fun _ : V => ℂ) 2) (u : BlackWord) :
    rU μ f u = ((μ ^ 2 - 35 : ℝ) : ℂ) * f (V.black u) -
      ∑ w ∈ nbrsBlack u, f (V.white (stripB w)) := by
  unfold rU
  have hb : ((μ : ℂ) • f - A f) (V.black u) = (μ : ℂ) * f (V.black u) - (A f) (V.black u) := rfl
  have he : ∀ w ∈ nbrsBlack u, ((μ : ℂ) • f - A f) (V.edge w) =
      (μ : ℂ) * f (V.edge w) - (f (V.black u) + f (V.white (stripB w))) := by
    intro w hw
    have hs : stripA w = u := (mem_nbrsBlack_iff u w).mp hw
    change (μ : ℂ) * f (V.edge w) - (A f) (V.edge w) = _
    rw [A_apply_edge, hs]
  rw [hb, Finset.sum_congr rfl he, A_apply_black]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, card_nbrsBlack, nsmul_eq_mul]
  push_cast
  ring

lemma rW_eq (μ : ℝ) (f : lp (fun _ : V => ℂ) 2) (v : WhiteWord) :
    rW μ f v = ((μ ^ 2 - 5 : ℝ) : ℂ) * f (V.white v) -
      ∑ w ∈ nbrsWhite v, f (V.black (stripA w)) := by
  unfold rW
  have hw0 : ((μ : ℂ) • f - A f) (V.white v) = (μ : ℂ) * f (V.white v) - (A f) (V.white v) := rfl
  have he : ∀ w ∈ nbrsWhite v, ((μ : ℂ) • f - A f) (V.edge w) =
      (μ : ℂ) * f (V.edge w) - (f (V.black (stripA w)) + f (V.white v)) := by
    intro w hw
    have hs : stripB w = v := (mem_nbrsWhite_iff v w).mp hw
    change (μ : ℂ) * f (V.edge w) - (A f) (V.edge w) = _
    rw [A_apply_edge, hs]
  rw [hw0, Finset.sum_congr rfl he, A_apply_white]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, card_nbrsWhite, nsmul_eq_mul]
  push_cast
  ring

lemma sum_rU_norm_sq_le (μ : ℝ) (f : lp (fun _ : V => ℂ) 2) (S : Finset BlackWord) :
    ∑ u ∈ S, ‖rU μ f u‖ ^ 2 ≤ 2 * (μ ^ 2 + 35) * ‖(μ : ℂ) • f - A f‖ ^ 2 := by
  classical
  let g := (μ : ℂ) • f - A f
  have hpoint : ∀ u : BlackWord,
      ‖rU μ f u‖ ^ 2 ≤ 2 * (μ ^ 2 * ‖g (V.black u)‖ ^ 2) +
        2 * (35 * ∑ w ∈ nbrsBlack u, ‖g (V.edge w)‖ ^ 2) := by
    intro u
    have htri : ‖rU μ f u‖ ≤ ‖(μ : ℂ) * g (V.black u)‖ + ‖∑ w ∈ nbrsBlack u, g (V.edge w)‖ :=
      norm_add_le _ _
    have hsq1 : ‖rU μ f u‖ ^ 2 ≤
        2 * ‖(μ : ℂ) * g (V.black u)‖ ^ 2 + 2 * ‖∑ w ∈ nbrsBlack u, g (V.edge w)‖ ^ 2 := by
      have h0 : ‖rU μ f u‖ ^ 2 ≤ (‖(μ : ℂ) * g (V.black u)‖ + ‖∑ w ∈ nbrsBlack u, g (V.edge w)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖(μ : ℂ) * g (V.black u)‖ - ‖∑ w ∈ nbrsBlack u, g (V.edge w)‖)]
    have h1 : ‖(μ : ℂ) * g (V.black u)‖ ^ 2 = μ ^ 2 * ‖g (V.black u)‖ ^ 2 := by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h2 : ‖∑ w ∈ nbrsBlack u, g (V.edge w)‖ ^ 2 ≤ 35 * ∑ w ∈ nbrsBlack u, ‖g (V.edge w)‖ ^ 2 := by
      have htri2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le (nbrsBlack u) (fun w => g (V.edge w))) 2
      have hcs := sq_sum_le_card_mul_sum_sq (s := nbrsBlack u) (f := fun w => ‖g (V.edge w)‖)
      rw [card_nbrsBlack] at hcs
      exact htri2.trans (by exact_mod_cast hcs)
    linarith
  have hsum_u : ∑ u ∈ S, ‖g (V.black u)‖ ^ 2 ≤ NU g :=
    (summable_black g).sum_le_tsum S (fun _ _ => sq_nonneg _)
  have hdisj : (S : Set BlackWord).PairwiseDisjoint nbrsBlack := by
    intro u₁ _ u₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    have h1 := (mem_nbrsBlack_iff u₁ w).mp hw₁
    have h2 := (mem_nbrsBlack_iff u₂ w).mp hw₂
    exact hne (h1.symm.trans h2)
  have hsum_e : ∑ u ∈ S, ∑ w ∈ nbrsBlack u, ‖g (V.edge w)‖ ^ 2 ≤ NE g := by
    rw [← Finset.sum_biUnion hdisj]
    exact (summable_edge g).sum_le_tsum (S.biUnion nbrsBlack) (fun _ _ => sq_nonneg _)
  have hsplit := norm_sq_split g
  have hNU : 0 ≤ NU g := tsum_nonneg fun _ => sq_nonneg _
  have hNW : 0 ≤ NW g := tsum_nonneg fun _ => sq_nonneg _
  have hNE : 0 ≤ NE g := tsum_nonneg fun _ => sq_nonneg _
  calc
    ∑ u ∈ S, ‖rU μ f u‖ ^ 2
        ≤ ∑ u ∈ S, (2 * (μ ^ 2 * ‖g (V.black u)‖ ^ 2) +
            2 * (35 * ∑ w ∈ nbrsBlack u, ‖g (V.edge w)‖ ^ 2)) :=
          Finset.sum_le_sum fun u _ => hpoint u
    _ = 2 * μ ^ 2 * ∑ u ∈ S, ‖g (V.black u)‖ ^ 2 +
          70 * ∑ u ∈ S, ∑ w ∈ nbrsBlack u, ‖g (V.edge w)‖ ^ 2 := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    _ ≤ 2 * μ ^ 2 * NU g + 70 * NE g := by
        nlinarith [sq_nonneg μ]
    _ ≤ 2 * (μ ^ 2 + 35) * (NU g + NW g + NE g) := by
        nlinarith [sq_nonneg μ]
    _ = 2 * (μ ^ 2 + 35) * ‖g‖ ^ 2 := by rw [← hsplit]

lemma sum_rW_norm_sq_le (μ : ℝ) (f : lp (fun _ : V => ℂ) 2) (S : Finset WhiteWord) :
    ∑ v ∈ S, ‖rW μ f v‖ ^ 2 ≤ 2 * (μ ^ 2 + 5) * ‖(μ : ℂ) • f - A f‖ ^ 2 := by
  classical
  let g := (μ : ℂ) • f - A f
  have hpoint : ∀ v : WhiteWord,
      ‖rW μ f v‖ ^ 2 ≤ 2 * (μ ^ 2 * ‖g (V.white v)‖ ^ 2) +
        2 * (5 * ∑ w ∈ nbrsWhite v, ‖g (V.edge w)‖ ^ 2) := by
    intro v
    have htri : ‖rW μ f v‖ ≤ ‖(μ : ℂ) * g (V.white v)‖ + ‖∑ w ∈ nbrsWhite v, g (V.edge w)‖ :=
      norm_add_le _ _
    have hsq1 : ‖rW μ f v‖ ^ 2 ≤
        2 * ‖(μ : ℂ) * g (V.white v)‖ ^ 2 + 2 * ‖∑ w ∈ nbrsWhite v, g (V.edge w)‖ ^ 2 := by
      have h0 : ‖rW μ f v‖ ^ 2 ≤ (‖(μ : ℂ) * g (V.white v)‖ + ‖∑ w ∈ nbrsWhite v, g (V.edge w)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖(μ : ℂ) * g (V.white v)‖ - ‖∑ w ∈ nbrsWhite v, g (V.edge w)‖)]
    have h1 : ‖(μ : ℂ) * g (V.white v)‖ ^ 2 = μ ^ 2 * ‖g (V.white v)‖ ^ 2 := by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h2 : ‖∑ w ∈ nbrsWhite v, g (V.edge w)‖ ^ 2 ≤ 5 * ∑ w ∈ nbrsWhite v, ‖g (V.edge w)‖ ^ 2 := by
      have htri2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le (nbrsWhite v) (fun w => g (V.edge w))) 2
      have hcs := sq_sum_le_card_mul_sum_sq (s := nbrsWhite v) (f := fun w => ‖g (V.edge w)‖)
      rw [card_nbrsWhite] at hcs
      exact htri2.trans (by exact_mod_cast hcs)
    linarith
  have hsum_v : ∑ v ∈ S, ‖g (V.white v)‖ ^ 2 ≤ NW g :=
    (summable_white g).sum_le_tsum S (fun _ _ => sq_nonneg _)
  have hdisj : (S : Set WhiteWord).PairwiseDisjoint nbrsWhite := by
    intro v₁ _ v₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    have h1 := (mem_nbrsWhite_iff v₁ w).mp hw₁
    have h2 := (mem_nbrsWhite_iff v₂ w).mp hw₂
    exact hne (h1.symm.trans h2)
  have hsum_e : ∑ v ∈ S, ∑ w ∈ nbrsWhite v, ‖g (V.edge w)‖ ^ 2 ≤ NE g := by
    rw [← Finset.sum_biUnion hdisj]
    exact (summable_edge g).sum_le_tsum (S.biUnion nbrsWhite) (fun _ _ => sq_nonneg _)
  have hsplit := norm_sq_split g
  have hNU : 0 ≤ NU g := tsum_nonneg fun _ => sq_nonneg _
  have hNW : 0 ≤ NW g := tsum_nonneg fun _ => sq_nonneg _
  have hNE : 0 ≤ NE g := tsum_nonneg fun _ => sq_nonneg _
  calc
    ∑ v ∈ S, ‖rW μ f v‖ ^ 2
        ≤ ∑ v ∈ S, (2 * (μ ^ 2 * ‖g (V.white v)‖ ^ 2) +
            2 * (5 * ∑ w ∈ nbrsWhite v, ‖g (V.edge w)‖ ^ 2)) :=
          Finset.sum_le_sum fun v _ => hpoint v
    _ = 2 * μ ^ 2 * ∑ v ∈ S, ‖g (V.white v)‖ ^ 2 +
          10 * ∑ v ∈ S, ∑ w ∈ nbrsWhite v, ‖g (V.edge w)‖ ^ 2 := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    _ ≤ 2 * μ ^ 2 * NW g + 10 * NE g := by
        nlinarith [sq_nonneg μ]
    _ ≤ 2 * (μ ^ 2 + 5) * (NU g + NW g + NE g) := by
        nlinarith [sq_nonneg μ]
    _ = 2 * (μ ^ 2 + 5) * ‖g‖ ^ 2 := by rw [← hsplit]

lemma summable_edge_cross (f : lp (fun _ : V => ℂ) 2) :
    Summable (fun w : Word => ‖f (V.black (stripA w))‖ * ‖f (V.white (stripB w))‖) := by
  classical
  refine summable_of_sum_le (c := 35 * NU f + 5 * NW f)
    (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fun S => ?_)
  have hpt : ∀ w : Word,
      ‖f (V.black (stripA w))‖ * ‖f (V.white (stripB w))‖ ≤
        (‖f (V.black (stripA w))‖ ^ 2 + ‖f (V.white (stripB w))‖ ^ 2) / 2 := fun w => by
    nlinarith [sq_nonneg (‖f (V.black (stripA w))‖ - ‖f (V.white (stripB w))‖)]
  have h1 : ∑ w ∈ S, ‖f (V.black (stripA w))‖ ^ 2 ≤ 35 * NU f := by
    let U := S.image stripA
    calc
      ∑ w ∈ S, ‖f (V.black (stripA w))‖ ^ 2
          = ∑ u ∈ U, ∑ w ∈ S.filter (fun w => stripA w = u), ‖f (V.black u)‖ ^ 2 := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := stripA) (fun w hw => Finset.mem_image_of_mem stripA hw)
              (fun w => ‖f (V.black (stripA w))‖ ^ 2)]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w hw => ?_
            rw [(Finset.mem_filter.mp hw).2]
      _ ≤ ∑ u ∈ U, 35 * ‖f (V.black u)‖ ^ 2 := by
          refine Finset.sum_le_sum fun u _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have hsub : S.filter (fun w => stripA w = u) ⊆ nbrsBlack u := by
            intro w hw; exact (mem_nbrsBlack_iff u w).mpr (Finset.mem_filter.mp hw).2
          exact_mod_cast (Finset.card_le_card hsub).trans (card_nbrsBlack u).le
      _ ≤ 35 * NU f := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left ((summable_black f).sum_le_tsum U (fun _ _ => sq_nonneg _)) (by norm_num)
  have h2 : ∑ w ∈ S, ‖f (V.white (stripB w))‖ ^ 2 ≤ 5 * NW f := by
    let W := S.image stripB
    calc
      ∑ w ∈ S, ‖f (V.white (stripB w))‖ ^ 2
          = ∑ v ∈ W, ∑ w ∈ S.filter (fun w => stripB w = v), ‖f (V.white v)‖ ^ 2 := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := stripB) (fun w hw => Finset.mem_image_of_mem stripB hw)
              (fun w => ‖f (V.white (stripB w))‖ ^ 2)]
            refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w hw => ?_
            rw [(Finset.mem_filter.mp hw).2]
      _ ≤ ∑ v ∈ W, 5 * ‖f (V.white v)‖ ^ 2 := by
          refine Finset.sum_le_sum fun v _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have hsub : S.filter (fun w => stripB w = v) ⊆ nbrsWhite v := by
            intro w hw; exact (mem_nbrsWhite_iff v w).mpr (Finset.mem_filter.mp hw).2
          exact_mod_cast (Finset.card_le_card hsub).trans (card_nbrsWhite v).le
      _ ≤ 5 * NW f := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left ((summable_white f).sum_le_tsum W (fun _ _ => sq_nonneg _)) (by norm_num)
  have h3 : ∑ w ∈ S, ‖f (V.black (stripA w))‖ * ‖f (V.white (stripB w))‖ ≤
      (∑ w ∈ S, ‖f (V.black (stripA w))‖ ^ 2 + ∑ w ∈ S, ‖f (V.white (stripB w))‖ ^ 2) / 2 := by
    calc
      ∑ w ∈ S, ‖f (V.black (stripA w))‖ * ‖f (V.white (stripB w))‖
          ≤ ∑ w ∈ S, (‖f (V.black (stripA w))‖ ^ 2 + ‖f (V.white (stripB w))‖ ^ 2) / 2 :=
            Finset.sum_le_sum fun w _ => hpt w
      _ = _ := by rw [← Finset.sum_div, Finset.sum_add_distrib]
  have hNU : 0 ≤ NU f := tsum_nonneg fun _ => sq_nonneg _
  have hNW : 0 ≤ NW f := tsum_nonneg fun _ => sq_nonneg _
  linarith

lemma edge_cross_tight_bound (f : lp (fun _ : V => ℂ) 2) :
    ∑' w : Word, ‖f (V.black (stripA w))‖ * ‖f (V.white (stripB w))‖ ≤
      (47 / 6 : ℝ) * NU f + 2 * NW f := by
  classical
  have htsum : Summable (fun w : Word => ‖f (V.black (stripA w))‖ * ‖f (V.white (stripB w))‖) :=
    summable_edge_cross f
  refine le_of_tendsto htsum.hasSum (Filter.Eventually.of_forall fun S => ?_)
  let S_up := S.filter (fun w : Word => endsB w.1 = false)
  let S_down := S.filter (fun w : Word => endsB w.1 = true)
  have hsplit_S : ∑ w ∈ S, ‖f (V.black (stripA w))‖ * ‖f (V.white (stripB w))‖ =
      ∑ w ∈ S_up, ‖f (V.black (stripA w))‖ * ‖f (V.white (stripB w))‖ +
      ∑ w ∈ S_down, ‖f (V.black (stripA w))‖ * ‖f (V.white (stripB w))‖ := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun w : Word => endsB w.1 = false)]
    simp [S_up, S_down]
  have hup_inj : Set.InjOn stripB (S_up : Set Word) := by
    intro w₁ hw₁ w₂ hw₂ heq
    have h1 : endsB w₁.1 = false := (Finset.mem_filter.mp hw₁).2
    have h2 : endsB w₂.1 = false := (Finset.mem_filter.mp hw₂).2
    apply Subtype.ext
    have h1' : (stripB w₁).1.1 = w₁.1 := by
      rcases w₁ with ⟨l, hl⟩; cases l with | nil => rfl | cons x xs => cases x with | inl _ => rfl | inr _ => simp [endsB] at h1
    have h2' : (stripB w₂).1.1 = w₂.1 := by
      rcases w₂ with ⟨l, hl⟩; cases l with | nil => rfl | cons x xs => cases x with | inl _ => rfl | inr _ => simp [endsB] at h2
    rw [← h1', ← h2', heq]
  have hup : ∑ w ∈ S_up, ‖f (V.black (stripA w))‖ * ‖f (V.white (stripB w))‖ ≤
      (35 / 6 : ℝ) * NU f + (3 / 2 : ℝ) * NW f := by
    have hpt : ∀ w : Word,
        ‖f (V.black (stripA w))‖ * ‖f (V.white (stripB w))‖ ≤
          (1 / 6 : ℝ) * ‖f (V.black (stripA w))‖ ^ 2 + (3 / 2 : ℝ) * ‖f (V.white (stripB w))‖ ^ 2 := fun w => by
      nlinarith [sq_nonneg (‖f (V.black (stripA w))‖ - 3 * ‖f (V.white (stripB w))‖)]
    have hA : ∑ w ∈ S_up, ‖f (V.black (stripA w))‖ ^ 2 ≤ 35 * NU f := by
      let U := S_up.image stripA
      calc
        ∑ w ∈ S_up, ‖f (V.black (stripA w))‖ ^ 2
            = ∑ u ∈ U, ∑ w ∈ S_up.filter (fun w => stripA w = u), ‖f (V.black u)‖ ^ 2 := by
              rw [← Finset.sum_fiberwise_of_maps_to (g := stripA) (fun w hw => Finset.mem_image_of_mem stripA hw)
                (fun w => ‖f (V.black (stripA w))‖ ^ 2)]
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w hw => ?_
              rw [(Finset.mem_filter.mp hw).2]
        _ ≤ ∑ u ∈ U, 35 * ‖f (V.black u)‖ ^ 2 := by
            refine Finset.sum_le_sum fun u _ => ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            have hsub : S_up.filter (fun w => stripA w = u) ⊆ nbrsBlack u := by
              intro w hw; exact (mem_nbrsBlack_iff u w).mpr (Finset.mem_filter.mp hw).2
            exact_mod_cast (Finset.card_le_card hsub).trans (card_nbrsBlack u).le
        _ ≤ 35 * NU f := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left ((summable_black f).sum_le_tsum U (fun _ _ => sq_nonneg _)) (by norm_num)
    have hB : ∑ w ∈ S_up, ‖f (V.white (stripB w))‖ ^ 2 ≤ NW f := by
      rw [← Finset.sum_image (f := fun v => ‖f (V.white v)‖ ^ 2) hup_inj]
      exact (summable_white f).sum_le_tsum (S_up.image stripB) (fun _ _ => sq_nonneg _)
    calc
      ∑ w ∈ S_up, ‖f (V.black (stripA w))‖ * ‖f (V.white (stripB w))‖
          ≤ ∑ w ∈ S_up, ((1 / 6 : ℝ) * ‖f (V.black (stripA w))‖ ^ 2 +
              (3 / 2 : ℝ) * ‖f (V.white (stripB w))‖ ^ 2) := Finset.sum_le_sum fun w _ => hpt w
      _ = (1 / 6 : ℝ) * ∑ w ∈ S_up, ‖f (V.black (stripA w))‖ ^ 2 +
            (3 / 2 : ℝ) * ∑ w ∈ S_up, ‖f (V.white (stripB w))‖ ^ 2 := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (1 / 6 : ℝ) * (35 * NU f) + (3 / 2 : ℝ) * NW f := by nlinarith
      _ = (35 / 6 : ℝ) * NU f + (3 / 2 : ℝ) * NW f := by ring
  have hdown_inj : Set.InjOn stripA (S_down : Set Word) := by
    intro w₁ hw₁ w₂ hw₂ heq
    have h1 : endsB w₁.1 = true := (Finset.mem_filter.mp hw₁).2
    have h2 : endsB w₂.1 = true := (Finset.mem_filter.mp hw₂).2
    apply Subtype.ext
    have h1' : (stripA w₁).1.1 = w₁.1 := by
      rcases w₁ with ⟨l, hl⟩; cases l with | nil => simp [endsB] at h1 | cons x xs => cases x with | inl _ => simp [endsB] at h1 | inr _ => rfl
    have h2' : (stripA w₂).1.1 = w₂.1 := by
      rcases w₂ with ⟨l, hl⟩; cases l with | nil => simp [endsB] at h2 | cons x xs => cases x with | inl _ => simp [endsB] at h2 | inr _ => rfl
    rw [← h1', ← h2', heq]
  have hdown : ∑ w ∈ S_down, ‖f (V.black (stripA w))‖ * ‖f (V.white (stripB w))‖ ≤
      2 * NU f + (1 / 2 : ℝ) * NW f := by
    have hpt : ∀ w : Word,
        ‖f (V.black (stripA w))‖ * ‖f (V.white (stripB w))‖ ≤
          2 * ‖f (V.black (stripA w))‖ ^ 2 + (1 / 8 : ℝ) * ‖f (V.white (stripB w))‖ ^ 2 := fun w => by
      nlinarith [sq_nonneg (2 * ‖f (V.black (stripA w))‖ - ‖f (V.white (stripB w))‖ / 2)]
    have hA : ∑ w ∈ S_down, ‖f (V.black (stripA w))‖ ^ 2 ≤ NU f := by
      rw [← Finset.sum_image (f := fun u => ‖f (V.black u)‖ ^ 2) hdown_inj]
      exact (summable_black f).sum_le_tsum (S_down.image stripA) (fun _ _ => sq_nonneg _)
    have hB : ∑ w ∈ S_down, ‖f (V.white (stripB w))‖ ^ 2 ≤ 4 * NW f := by
      let W := S_down.image stripB
      calc
        ∑ w ∈ S_down, ‖f (V.white (stripB w))‖ ^ 2
            = ∑ v ∈ W, ∑ w ∈ S_down.filter (fun w => stripB w = v), ‖f (V.white v)‖ ^ 2 := by
              rw [← Finset.sum_fiberwise_of_maps_to (g := stripB) (fun w hw => Finset.mem_image_of_mem stripB hw)
                (fun w => ‖f (V.white (stripB w))‖ ^ 2)]
              refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w hw => ?_
              rw [(Finset.mem_filter.mp hw).2]
        _ ≤ ∑ v ∈ W, 4 * ‖f (V.white v)‖ ^ 2 := by
            refine Finset.sum_le_sum fun v _ => ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            have hinjB : Set.InjOn (fun w : Word => w.1.head?) (S_down.filter (fun w => stripB w = v) : Set Word) := by
              intro w₁ hw₁ w₂ hw₂ hhead
              have h1 := (Finset.mem_filter.mp hw₁).2
              have h2 := (Finset.mem_filter.mp hw₂).2
              have hd1 : endsB w₁.1 = true := (Finset.mem_filter.mp (Finset.mem_filter.mp hw₁).1).2
              have hd2 : endsB w₂.1 = true := (Finset.mem_filter.mp (Finset.mem_filter.mp hw₂).1).2
              rcases w₁ with ⟨l₁, hl₁⟩; rcases w₂ with ⟨l₂, hl₂⟩
              cases l₁ with | nil => simp [endsB] at hd1 | cons x₁ xs₁ =>
              cases l₂ with | nil => simp [endsB] at hd2 | cons x₂ xs₂ =>
              cases x₁ with | inl _ => simp [endsB] at hd1 | inr b₁ =>
              cases x₂ with | inl _ => simp [endsB] at hd2 | inr b₂ =>
              simp at hhead
              have hxs : xs₁ = xs₂ := by
                have := congrArg (fun z : WhiteWord => z.1.1) (h1.trans h2.symm)
                simpa [stripB_val] using this
              apply Subtype.ext; simp [hhead, hxs]
            have himg : (S_down.filter (fun w => stripB w = v)).image (fun w : Word => w.1.head?) ⊆
                Finset.univ.image (fun b : B' => some (Sum.inr b)) := by
              intro o ho
              rcases Finset.mem_image.mp ho with ⟨w, hw, rfl⟩
              have hd : endsB w.1 = true := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
              rcases w with ⟨l, hl⟩
              cases l with | nil => simp [endsB] at hd | cons x xs =>
              cases x with | inl _ => simp [endsB] at hd | inr b =>
              exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩
            rw [← Finset.card_image_of_injOn hinjB]
            have hle := (Finset.card_le_card himg).trans Finset.card_image_le
            rw [Finset.card_univ, card_B'] at hle
            exact_mod_cast hle
        _ ≤ 4 * NW f := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left ((summable_white f).sum_le_tsum W (fun _ _ => sq_nonneg _)) (by norm_num)
    calc
      ∑ w ∈ S_down, ‖f (V.black (stripA w))‖ * ‖f (V.white (stripB w))‖
          ≤ ∑ w ∈ S_down, (2 * ‖f (V.black (stripA w))‖ ^ 2 +
              (1 / 8 : ℝ) * ‖f (V.white (stripB w))‖ ^ 2) := Finset.sum_le_sum fun w _ => hpt w
      _ = 2 * ∑ w ∈ S_down, ‖f (V.black (stripA w))‖ ^ 2 +
            (1 / 8 : ℝ) * ∑ w ∈ S_down, ‖f (V.white (stripB w))‖ ^ 2 := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 2 * NU f + (1 / 8 : ℝ) * (4 * NW f) := by nlinarith
      _ = 2 * NU f + (1 / 2 : ℝ) * NW f := by ring
  linarith

lemma summable_rU (μ : ℝ) (f : lp (fun _ : V => ℂ) 2) :
    Summable (fun u : BlackWord => ‖rU μ f u‖ ^ 2) :=
  summable_of_sum_le (c := 2 * (μ ^ 2 + 35) * ‖(μ : ℂ) • f - A f‖ ^ 2)
    (fun _ => sq_nonneg _) (sum_rU_norm_sq_le μ f)

lemma summable_rW (μ : ℝ) (f : lp (fun _ : V => ℂ) 2) :
    Summable (fun v : WhiteWord => ‖rW μ f v‖ ^ 2) :=
  summable_of_sum_le (c := 2 * (μ ^ 2 + 5) * ‖(μ : ℂ) • f - A f‖ ^ 2)
    (fun _ => sq_nonneg _) (sum_rW_norm_sq_le μ f)

lemma sum_stripA_norm_sq_le (f : lp (fun _ : V => ℂ) 2) (S : Finset Word) :
    ∑ w ∈ S, ‖f (V.black (stripA w))‖ ^ 2 ≤ 35 * NU f := by
  classical
  let U := S.image stripA
  calc
    ∑ w ∈ S, ‖f (V.black (stripA w))‖ ^ 2
        = ∑ u ∈ U, ∑ w ∈ S.filter (fun w => stripA w = u), ‖f (V.black u)‖ ^ 2 := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := stripA) (fun w hw => Finset.mem_image_of_mem _ hw)
            (fun w => ‖f (V.black (stripA w))‖ ^ 2)]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w hw => ?_
          rw [(Finset.mem_filter.mp hw).2]
    _ ≤ ∑ u ∈ U, 35 * ‖f (V.black u)‖ ^ 2 := by
        refine Finset.sum_le_sum fun u _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have hsub : S.filter (fun w => stripA w = u) ⊆ nbrsBlack u := by
          intro w hw; exact (mem_nbrsBlack_iff u w).mpr (Finset.mem_filter.mp hw).2
        exact_mod_cast (Finset.card_le_card hsub).trans (card_nbrsBlack u).le
    _ ≤ 35 * NU f := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left ((summable_black f).sum_le_tsum U (fun _ _ => sq_nonneg _)) (by norm_num)

lemma sum_stripB_norm_sq_le (f : lp (fun _ : V => ℂ) 2) (S : Finset Word) :
    ∑ w ∈ S, ‖f (V.white (stripB w))‖ ^ 2 ≤ 5 * NW f := by
  classical
  let W := S.image stripB
  calc
    ∑ w ∈ S, ‖f (V.white (stripB w))‖ ^ 2
        = ∑ v ∈ W, ∑ w ∈ S.filter (fun w => stripB w = v), ‖f (V.white v)‖ ^ 2 := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := stripB) (fun w hw => Finset.mem_image_of_mem _ hw)
            (fun w => ‖f (V.white (stripB w))‖ ^ 2)]
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w hw => ?_
          rw [(Finset.mem_filter.mp hw).2]
    _ ≤ ∑ v ∈ W, 5 * ‖f (V.white v)‖ ^ 2 := by
        refine Finset.sum_le_sum fun v _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have hsub : S.filter (fun w => stripB w = v) ⊆ nbrsWhite v := by
          intro w hw; exact (mem_nbrsWhite_iff v w).mpr (Finset.mem_filter.mp hw).2
        exact_mod_cast (Finset.card_le_card hsub).trans (card_nbrsWhite v).le
    _ ≤ 5 * NW f := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left ((summable_white f).sum_le_tsum W (fun _ _ => sq_nonneg _)) (by norm_num)

lemma summable_edge_cross_re (f : lp (fun _ : V => ℂ) 2) :
    Summable (fun w : Word => (inner ℂ (f (V.white (stripB w))) (f (V.black (stripA w)))).re) := by
  refine Summable.of_norm_bounded (g := fun w : Word => ‖f (V.black (stripA w))‖ * ‖f (V.white (stripB w))‖)
    (summable_edge_cross f) (fun w => ?_)
  have h1 := Complex.abs_re_le_norm (inner ℂ (f (V.white (stripB w))) (f (V.black (stripA w))))
  have h2 := norm_inner_le_norm (𝕜 := ℂ) (f (V.white (stripB w))) (f (V.black (stripA w)))
  rw [mul_comm ‖f (V.black (stripA w))‖ ‖f (V.white (stripB w))‖]
  exact h1.trans h2

lemma complex_inner_self_re (a : ℂ) : (inner ℂ a a).re = ‖a‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K, sq, Complex.mul_re]
  simp [sq]

lemma complex_inner_re_symm (a b : ℂ) : (inner ℂ a b).re = (inner ℂ b a).re := by
  simpa using inner_re_symm (𝕜 := ℂ) a b

lemma inner_rU_re (μ : ℝ) (f : lp (fun _ : V => ℂ) 2) :
    ∑' u : BlackWord, (inner ℂ (rU μ f u) (f (V.black u))).re =
      (μ ^ 2 - 35) * NU f - ∑' w : Word, (inner ℂ (f (V.white (stripB w))) (f (V.black (stripA w)))).re := by
  have hpt : ∀ u : BlackWord,
      (inner ℂ (rU μ f u) (f (V.black u))).re =
        (μ ^ 2 - 35) * ‖f (V.black u)‖ ^ 2 -
          ∑ w ∈ nbrsBlack u, (inner ℂ (f (V.white (stripB w))) (f (V.black (stripA w)))).re := by
    intro u
    rw [rU_eq, inner_sub_left, Complex.sub_re]
    have hsmul : ((μ ^ 2 - 35 : ℝ) : ℂ) * f (V.black u) = ((μ ^ 2 - 35 : ℝ) : ℂ) • f (V.black u) := rfl
    rw [hsmul, inner_smul_left, Complex.mul_re]
    simp only [Complex.conj_ofReal, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [complex_inner_self_re, sum_inner, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [(mem_nbrsBlack_iff u w).mp hw]
  let EP := Σ u : BlackWord, { w : Word // w ∈ nbrsBlack u }
  let eqv : EP ≃ Word :=
    { toFun := fun p => p.2.1
      invFun := fun w => ⟨stripA w, ⟨w, (mem_nbrsBlack_iff _ _).mpr rfl⟩⟩
      left_inv := fun ⟨u, ⟨w, hw⟩⟩ => by have := (mem_nbrsBlack_iff u w).mp hw; subst this; rfl
      right_inv := fun _ => rfl }
  have hsEP : Summable (fun p : EP => (inner ℂ (f (V.white (stripB p.2.1))) (f (V.black (stripA p.2.1)))).re) :=
    (eqv.summable_iff).mpr (summable_edge_cross_re f)
  have hfib : ∑' w : Word, (inner ℂ (f (V.white (stripB w))) (f (V.black (stripA w)))).re =
      ∑' u : BlackWord, ∑ w ∈ nbrsBlack u, (inner ℂ (f (V.white (stripB w))) (f (V.black (stripA w)))).re := by
    rw [← eqv.tsum_eq (fun w => (inner ℂ (f (V.white (stripB w))) (f (V.black (stripA w)))).re)]
    change ∑' p : EP, (inner ℂ (f (V.white (stripB p.2.1))) (f (V.black (stripA p.2.1)))).re = _
    rw [hsEP.tsum_sigma' (fun u => (hasSum_fintype _).summable)]
    refine tsum_congr fun u => ?_
    rw [tsum_fintype, ← (nbrsBlack u).sum_coe_sort (fun w => (inner ℂ (f (V.white (stripB w))) (f (V.black (stripA w)))).re)]
  have hs_sigma : Summable (fun u : BlackWord =>
      ∑ w ∈ nbrsBlack u, (inner ℂ (f (V.white (stripB w))) (f (V.black (stripA w)))).re) := by
    refine (hsEP.sigma).congr fun u => ?_
    rw [tsum_fintype, ← (nbrsBlack u).sum_coe_sort (fun w => (inner ℂ (f (V.white (stripB w))) (f (V.black (stripA w)))).re)]
  rw [tsum_congr hpt, ((summable_black f).mul_left (μ ^ 2 - 35)).tsum_sub hs_sigma, tsum_mul_left, hfib]
  rfl

lemma inner_rW_re (μ : ℝ) (f : lp (fun _ : V => ℂ) 2) :
    ∑' v : WhiteWord, (inner ℂ (rW μ f v) (f (V.white v))).re =
      (μ ^ 2 - 5) * NW f - ∑' w : Word, (inner ℂ (f (V.white (stripB w))) (f (V.black (stripA w)))).re := by
  have hs2 : Summable (fun w : Word => (inner ℂ (f (V.black (stripA w))) (f (V.white (stripB w)))).re) :=
    (summable_edge_cross_re f).congr fun w => complex_inner_re_symm _ _
  have hpt : ∀ v : WhiteWord,
      (inner ℂ (rW μ f v) (f (V.white v))).re =
        (μ ^ 2 - 5) * ‖f (V.white v)‖ ^ 2 -
          ∑ w ∈ nbrsWhite v, (inner ℂ (f (V.black (stripA w))) (f (V.white (stripB w)))).re := by
    intro v
    rw [rW_eq, inner_sub_left, Complex.sub_re]
    have hsmul : ((μ ^ 2 - 5 : ℝ) : ℂ) * f (V.white v) = ((μ ^ 2 - 5 : ℝ) : ℂ) • f (V.white v) := rfl
    rw [hsmul, inner_smul_left, Complex.mul_re]
    simp only [Complex.conj_ofReal, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [complex_inner_self_re, sum_inner, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [(mem_nbrsWhite_iff v w).mp hw]
  let EP := Σ v : WhiteWord, { w : Word // w ∈ nbrsWhite v }
  let eqv : EP ≃ Word :=
    { toFun := fun p => p.2.1
      invFun := fun w => ⟨stripB w, ⟨w, (mem_nbrsWhite_iff _ _).mpr rfl⟩⟩
      left_inv := fun ⟨v, ⟨w, hw⟩⟩ => by have := (mem_nbrsWhite_iff v w).mp hw; subst this; rfl
      right_inv := fun _ => rfl }
  have hsEP : Summable (fun p : EP => (inner ℂ (f (V.black (stripA p.2.1))) (f (V.white (stripB p.2.1)))).re) :=
    (eqv.summable_iff).mpr hs2
  have hfib : ∑' w : Word, (inner ℂ (f (V.black (stripA w))) (f (V.white (stripB w)))).re =
      ∑' v : WhiteWord, ∑ w ∈ nbrsWhite v, (inner ℂ (f (V.black (stripA w))) (f (V.white (stripB w)))).re := by
    rw [← eqv.tsum_eq (fun w => (inner ℂ (f (V.black (stripA w))) (f (V.white (stripB w)))).re)]
    change ∑' p : EP, (inner ℂ (f (V.black (stripA p.2.1))) (f (V.white (stripB p.2.1)))).re = _
    rw [hsEP.tsum_sigma' (fun v => (hasSum_fintype _).summable)]
    refine tsum_congr fun v => ?_
    rw [tsum_fintype, ← (nbrsWhite v).sum_coe_sort (fun w => (inner ℂ (f (V.black (stripA w))) (f (V.white (stripB w)))).re)]
  have hs_sigma : Summable (fun v : WhiteWord =>
      ∑ w ∈ nbrsWhite v, (inner ℂ (f (V.black (stripA w))) (f (V.white (stripB w)))).re) := by
    refine (hsEP.sigma).congr fun v => ?_
    rw [tsum_fintype, ← (nbrsWhite v).sum_coe_sort (fun w => (inner ℂ (f (V.black (stripA w))) (f (V.white (stripB w)))).re)]
  rw [tsum_congr hpt, ((summable_white f).mul_left (μ ^ 2 - 5)).tsum_sub hs_sigma, tsum_mul_left, ← hfib]
  congr 1
  exact tsum_congr fun w => complex_inner_re_symm _ _

lemma abs_inner_rU_le (μ : ℝ) (f : lp (fun _ : V => ℂ) 2) (α : ℝ) (hα : 0 < α) :
    |∑' u : BlackWord, (inner ℂ (rU μ f u) (f (V.black u))).re| ≤
      (1 / (2 * α)) * (∑' u : BlackWord, ‖rU μ f u‖ ^ 2) + (α / 2) * NU f := by
  have hpt : ∀ u : BlackWord,
      |(inner ℂ (rU μ f u) (f (V.black u))).re| ≤
        (1 / (2 * α)) * ‖rU μ f u‖ ^ 2 + (α / 2) * ‖f (V.black u)‖ ^ 2 := by
    intro u
    have h1 := Complex.abs_re_le_norm (inner ℂ (rU μ f u) (f (V.black u)))
    have h2 := norm_inner_le_norm (𝕜 := ℂ) (rU μ f u) (f (V.black u))
    have hmul : 2 * α * (‖rU μ f u‖ * ‖f (V.black u)‖) ≤ ‖rU μ f u‖ ^ 2 + α ^ 2 * ‖f (V.black u)‖ ^ 2 := by
      nlinarith [sq_nonneg (‖rU μ f u‖ - α * ‖f (V.black u)‖)]
    have hdiv := div_le_div_of_nonneg_right hmul (by positivity : 0 ≤ 2 * α)
    have h3 : ‖rU μ f u‖ * ‖f (V.black u)‖ ≤ (1 / (2 * α)) * ‖rU μ f u‖ ^ 2 + (α / 2) * ‖f (V.black u)‖ ^ 2 := by
      calc
        ‖rU μ f u‖ * ‖f (V.black u)‖ = (2 * α * (‖rU μ f u‖ * ‖f (V.black u)‖)) / (2 * α) := by
          field_simp [ne_of_gt hα]
        _ ≤ (‖rU μ f u‖ ^ 2 + α ^ 2 * ‖f (V.black u)‖ ^ 2) / (2 * α) := hdiv
        _ = (1 / (2 * α)) * ‖rU μ f u‖ ^ 2 + (α / 2) * ‖f (V.black u)‖ ^ 2 := by
          field_simp [ne_of_gt hα]
    exact h1.trans (h2.trans h3)
  have hsum_maj : Summable (fun u : BlackWord => (1 / (2 * α)) * ‖rU μ f u‖ ^ 2 + (α / 2) * ‖f (V.black u)‖ ^ 2) :=
    ((summable_rU μ f).mul_left _).add ((summable_black f).mul_left _)
  have hs1 : Summable (fun u : BlackWord => |(inner ℂ (rU μ f u) (f (V.black u))).re|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hpt hsum_maj
  have hs1_norm : Summable (fun u : BlackWord => ‖(inner ℂ (rU μ f u) (f (V.black u))).re‖) :=
    hs1.congr fun u => (Real.norm_eq_abs _).symm
  have htsum_norm : |∑' u : BlackWord, (inner ℂ (rU μ f u) (f (V.black u))).re| ≤
      ∑' u : BlackWord, |(inner ℂ (rU μ f u) (f (V.black u))).re| := by
    rw [← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hs1_norm).trans_eq (tsum_congr fun u => Real.norm_eq_abs _)
  calc
    |∑' u : BlackWord, (inner ℂ (rU μ f u) (f (V.black u))).re|
        ≤ ∑' u : BlackWord, |(inner ℂ (rU μ f u) (f (V.black u))).re| := htsum_norm
    _ ≤ ∑' u : BlackWord, ((1 / (2 * α)) * ‖rU μ f u‖ ^ 2 + (α / 2) * ‖f (V.black u)‖ ^ 2) :=
        hs1.tsum_le_tsum hpt hsum_maj
    _ = (1 / (2 * α)) * (∑' u : BlackWord, ‖rU μ f u‖ ^ 2) + (α / 2) * NU f := by
        rw [Summable.tsum_add ((summable_rU μ f).mul_left _) ((summable_black f).mul_left _),
          tsum_mul_left, tsum_mul_left]
        rfl

lemma abs_inner_rW_le (μ : ℝ) (f : lp (fun _ : V => ℂ) 2) (α : ℝ) (hα : 0 < α) :
    |∑' v : WhiteWord, (inner ℂ (rW μ f v) (f (V.white v))).re| ≤
      (1 / (2 * α)) * (∑' v : WhiteWord, ‖rW μ f v‖ ^ 2) + (α / 2) * NW f := by
  have hpt : ∀ v : WhiteWord,
      |(inner ℂ (rW μ f v) (f (V.white v))).re| ≤
        (1 / (2 * α)) * ‖rW μ f v‖ ^ 2 + (α / 2) * ‖f (V.white v)‖ ^ 2 := by
    intro v
    have h1 := Complex.abs_re_le_norm (inner ℂ (rW μ f v) (f (V.white v)))
    have h2 := norm_inner_le_norm (𝕜 := ℂ) (rW μ f v) (f (V.white v))
    have hmul : 2 * α * (‖rW μ f v‖ * ‖f (V.white v)‖) ≤ ‖rW μ f v‖ ^ 2 + α ^ 2 * ‖f (V.white v)‖ ^ 2 := by
      nlinarith [sq_nonneg (‖rW μ f v‖ - α * ‖f (V.white v)‖)]
    have hdiv := div_le_div_of_nonneg_right hmul (by positivity : 0 ≤ 2 * α)
    have h3 : ‖rW μ f v‖ * ‖f (V.white v)‖ ≤ (1 / (2 * α)) * ‖rW μ f v‖ ^ 2 + (α / 2) * ‖f (V.white v)‖ ^ 2 := by
      calc
        ‖rW μ f v‖ * ‖f (V.white v)‖ = (2 * α * (‖rW μ f v‖ * ‖f (V.white v)‖)) / (2 * α) := by
          field_simp [ne_of_gt hα]
        _ ≤ (‖rW μ f v‖ ^ 2 + α ^ 2 * ‖f (V.white v)‖ ^ 2) / (2 * α) := hdiv
        _ = (1 / (2 * α)) * ‖rW μ f v‖ ^ 2 + (α / 2) * ‖f (V.white v)‖ ^ 2 := by
          field_simp [ne_of_gt hα]
    exact h1.trans (h2.trans h3)
  have hsum_maj : Summable (fun v : WhiteWord => (1 / (2 * α)) * ‖rW μ f v‖ ^ 2 + (α / 2) * ‖f (V.white v)‖ ^ 2) :=
    ((summable_rW μ f).mul_left _).add ((summable_white f).mul_left _)
  have hs1 : Summable (fun v : WhiteWord => |(inner ℂ (rW μ f v) (f (V.white v))).re|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hpt hsum_maj
  have hs1_norm : Summable (fun v : WhiteWord => ‖(inner ℂ (rW μ f v) (f (V.white v))).re‖) :=
    hs1.congr fun v => (Real.norm_eq_abs _).symm
  have htsum_norm : |∑' v : WhiteWord, (inner ℂ (rW μ f v) (f (V.white v))).re| ≤
      ∑' v : WhiteWord, |(inner ℂ (rW μ f v) (f (V.white v))).re| := by
    rw [← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hs1_norm).trans_eq (tsum_congr fun v => Real.norm_eq_abs _)
  calc
    |∑' v : WhiteWord, (inner ℂ (rW μ f v) (f (V.white v))).re|
        ≤ ∑' v : WhiteWord, |(inner ℂ (rW μ f v) (f (V.white v))).re| := htsum_norm
    _ ≤ ∑' v : WhiteWord, ((1 / (2 * α)) * ‖rW μ f v‖ ^ 2 + (α / 2) * ‖f (V.white v)‖ ^ 2) :=
        hs1.tsum_le_tsum hpt hsum_maj
    _ = (1 / (2 * α)) * (∑' v : WhiteWord, ‖rW μ f v‖ ^ 2) + (α / 2) * NW f := by
        rw [Summable.tsum_add ((summable_rW μ f).mul_left _) ((summable_white f).mul_left _),
          tsum_mul_left, tsum_mul_left]
        rfl

lemma gap_NUNW_le (μ : ℝ) (hμ2 : μ ^ 2 = 9 ∨ μ ^ 2 = 1) (f : lp (fun _ : V => ℂ) 2) :
    NU f + NW f ≤ 60 * ‖(μ : ℂ) • f - A f‖ ^ 2 := by
  have hrU_le : ∑' u : BlackWord, ‖rU μ f u‖ ^ 2 ≤ 2 * (μ ^ 2 + 35) * ‖(μ : ℂ) • f - A f‖ ^ 2 :=
    le_of_tendsto (summable_rU μ f).hasSum (Filter.Eventually.of_forall (sum_rU_norm_sq_le μ f))
  have hrW_le : ∑' v : WhiteWord, ‖rW μ f v‖ ^ 2 ≤ 2 * (μ ^ 2 + 5) * ‖(μ : ℂ) • f - A f‖ ^ 2 :=
    le_of_tendsto (summable_rW μ f).hasSum (Filter.Eventually.of_forall (sum_rW_norm_sq_le μ f))
  have hinnerU := inner_rU_re μ f
  have hinnerW := inner_rW_re μ f
  have hNU : 0 ≤ NU f := tsum_nonneg fun _ => sq_nonneg _
  have hNW : 0 ≤ NW f := tsum_nonneg fun _ => sq_nonneg _
  rcases hμ2 with h9 | h1
  · have hU := abs_inner_rU_le μ f 2 (by norm_num)
    have hW := abs_inner_rW_le μ f 2 (by norm_num)
    have hU' : - (∑' u : BlackWord, (inner ℂ (rU μ f u) (f (V.black u))).re) ≤
        (1 / 4 : ℝ) * (∑' u : BlackWord, ‖rU μ f u‖ ^ 2) + NU f := by
      have := neg_le_abs (∑' u : BlackWord, (inner ℂ (rU μ f u) (f (V.black u))).re)
      linarith
    have hW' : ∑' v : WhiteWord, (inner ℂ (rW μ f v) (f (V.white v))).re ≤
        (1 / 4 : ℝ) * (∑' v : WhiteWord, ‖rW μ f v‖ ^ 2) + NW f := by
      have := le_abs_self (∑' v : WhiteWord, (inner ℂ (rW μ f v) (f (V.white v))).re)
      linarith
    rw [h9] at hinnerU hinnerW hrU_le hrW_le
    linarith
  · have hU := abs_inner_rU_le μ f 1 (by norm_num)
    have hW := abs_inner_rW_le μ f 1 (by norm_num)
    have hU' : - (∑' u : BlackWord, (inner ℂ (rU μ f u) (f (V.black u))).re) ≤
        (1 / 2 : ℝ) * (∑' u : BlackWord, ‖rU μ f u‖ ^ 2) + (1 / 2 : ℝ) * NU f := by
      have := neg_le_abs (∑' u : BlackWord, (inner ℂ (rU μ f u) (f (V.black u))).re)
      linarith
    have hW' : - (∑' v : WhiteWord, (inner ℂ (rW μ f v) (f (V.white v))).re) ≤
        (1 / 2 : ℝ) * (∑' v : WhiteWord, ‖rW μ f v‖ ^ 2) + (1 / 2 : ℝ) * NW f := by
      have := neg_le_abs (∑' v : WhiteWord, (inner ℂ (rW μ f v) (f (V.white v))).re)
      linarith
    have hcs1 : -∑' w : Word, (inner ℂ (f (V.white (stripB w))) (f (V.black (stripA w)))).re ≤
        ∑' w : Word, ‖f (V.black (stripA w))‖ * ‖f (V.white (stripB w))‖ := by
      rw [← tsum_neg]
      refine Summable.tsum_le_tsum (fun w => ?_) (summable_edge_cross_re f).neg (summable_edge_cross f)
      have h1' := (neg_le_abs _).trans (Complex.abs_re_le_norm (inner ℂ (f (V.white (stripB w))) (f (V.black (stripA w)))))
      have h2' := norm_inner_le_norm (𝕜 := ℂ) (f (V.white (stripB w))) (f (V.black (stripA w)))
      rw [mul_comm ‖f (V.black (stripA w))‖ ‖f (V.white (stripB w))‖]
      exact h1'.trans h2'
    have htight := edge_cross_tight_bound f
    rw [h1] at hinnerU hinnerW hrU_le hrW_le
    have hcomb1 : 34 * NU f ≤ (1 / 2 : ℝ) * (∑' u : BlackWord, ‖rU μ f u‖ ^ 2) + (1 / 2 : ℝ) * NU f +
        ∑' w : Word, ‖f (V.black (stripA w))‖ * ‖f (V.white (stripB w))‖ := by linarith
    have hcomb2 : 4 * NW f ≤ (1 / 2 : ℝ) * (∑' v : WhiteWord, ‖rW μ f v‖ ^ 2) + (1 / 2 : ℝ) * NW f +
        ∑' w : Word, ‖f (V.black (stripA w))‖ * ‖f (V.white (stripB w))‖ := by linarith
    have hcomb3 : 34 * NU f + 3 * (4 * NW f) ≤
        (1 / 2 : ℝ) * (2 * (1 + 35) * ‖(μ : ℂ) • f - A f‖ ^ 2) + (1 / 2 : ℝ) * NU f +
        3 * ((1 / 2 : ℝ) * (2 * (1 + 5) * ‖(μ : ℂ) • f - A f‖ ^ 2) + (1 / 2 : ℝ) * NW f) +
        4 * ((47 / 6 : ℝ) * NU f + 2 * NW f) := by linarith
    linarith

lemma not_mem_spectrum_gap (μ : ℝ) (hμ : μ = 3 ∨ μ = -3 ∨ μ = 1 ∨ μ = -1) :
    (μ : ℂ) ∉ spectrum ℂ A := by
  rw [spectrum.mem_iff, not_not]
  have hSA : IsSelfAdjoint ((algebraMap ℂ (lp (fun _ : V => ℂ) 2 →L[ℂ] lp (fun _ : V => ℂ) 2)) (μ : ℂ) - A) := by
    refine IsSelfAdjoint.sub ?_ A_isSelfAdjoint
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change inner ℂ ((μ : ℂ) • x) y = inner ℂ x ((μ : ℂ) • y)
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  have hμ2 : μ ^ 2 = 9 ∨ μ ^ 2 = 1 := by rcases hμ with rfl | rfl | rfl | rfl <;> norm_num
  have hμ1 : 1 ≤ |μ| := by rcases hμ with rfl | rfl | rfl | rfl <;> norm_num
  refine isUnit_of_isSelfAdjoint_of_boundedBelow _ hSA (c := (1 / 200 : ℝ)) (by norm_num) ?_
  intro f
  change (1 / 200 : ℝ) * ‖f‖ ≤ ‖(μ : ℂ) • f - A f‖
  have hNUNW := gap_NUNW_le μ hμ2 f
  have hsum_e : ∀ S : Finset Word, ∑ w ∈ S, ‖f (V.edge w)‖ ^ 2 ≤
      3 * (NE ((μ : ℂ) • f - A f) + 35 * NU f + 5 * NW f) := by
    intro S
    have hpt : ∀ w : Word, ‖f (V.edge w)‖ ^ 2 ≤
        3 * ‖((μ : ℂ) • f - A f) (V.edge w)‖ ^ 2 + 3 * ‖f (V.black (stripA w))‖ ^ 2 +
          3 * ‖f (V.white (stripB w))‖ ^ 2 := by
      intro w
      have heq : (μ : ℂ) * f (V.edge w) =
          ((μ : ℂ) • f - A f) (V.edge w) + f (V.black (stripA w)) + f (V.white (stripB w)) := by
        simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, A_apply_edge]
        ring
      have htri : ‖f (V.edge w)‖ ≤
          ‖((μ : ℂ) • f - A f) (V.edge w)‖ + ‖f (V.black (stripA w))‖ + ‖f (V.white (stripB w))‖ := by
        have hmn : ‖f (V.edge w)‖ ≤ |μ| * ‖f (V.edge w)‖ := le_mul_of_one_le_left (norm_nonneg _) hμ1
        have hmn2 : |μ| * ‖f (V.edge w)‖ = ‖(μ : ℂ) * f (V.edge w)‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        rw [hmn2, heq] at hmn
        have htri1 := norm_add_le (((μ : ℂ) • f - A f) (V.edge w) + f (V.black (stripA w))) (f (V.white (stripB w)))
        have htri2 := add_le_add (norm_add_le (((μ : ℂ) • f - A f) (V.edge w)) (f (V.black (stripA w)))) (le_refl ‖f (V.white (stripB w))‖)
        exact hmn.trans (htri1.trans htri2)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖((μ : ℂ) • f - A f) (V.edge w)‖ - ‖f (V.black (stripA w))‖),
                 sq_nonneg (‖((μ : ℂ) • f - A f) (V.edge w)‖ - ‖f (V.white (stripB w))‖),
                 sq_nonneg (‖f (V.black (stripA w))‖ - ‖f (V.white (stripB w))‖)]
    have h1 : ∑ w ∈ S, ‖((μ : ℂ) • f - A f) (V.edge w)‖ ^ 2 ≤ NE ((μ : ℂ) • f - A f) :=
      (summable_edge ((μ : ℂ) • f - A f)).sum_le_tsum S (fun _ _ => sq_nonneg _)
    have h2 := sum_stripA_norm_sq_le f S
    have h3 := sum_stripB_norm_sq_le f S
    calc
      ∑ w ∈ S, ‖f (V.edge w)‖ ^ 2
          ≤ ∑ w ∈ S, (3 * ‖((μ : ℂ) • f - A f) (V.edge w)‖ ^ 2 +
              3 * ‖f (V.black (stripA w))‖ ^ 2 + 3 * ‖f (V.white (stripB w))‖ ^ 2) :=
            Finset.sum_le_sum fun w _ => hpt w
      _ = 3 * ∑ w ∈ S, ‖((μ : ℂ) • f - A f) (V.edge w)‖ ^ 2 +
            3 * ∑ w ∈ S, ‖f (V.black (stripA w))‖ ^ 2 +
            3 * ∑ w ∈ S, ‖f (V.white (stripB w))‖ ^ 2 := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 3 * (NE ((μ : ℂ) • f - A f) + 35 * NU f + 5 * NW f) := by linarith
  have hNE_bound : NE f ≤ 3 * (NE ((μ : ℂ) • f - A f) + 35 * NU f + 5 * NW f) :=
    le_of_tendsto (summable_edge f).hasSum (Filter.Eventually.of_forall hsum_e)
  have hsplit_g := norm_sq_split ((μ : ℂ) • f - A f)
  have hNUg : 0 ≤ NU ((μ : ℂ) • f - A f) := tsum_nonneg fun _ => sq_nonneg _
  have hNWg : 0 ≤ NW ((μ : ℂ) • f - A f) := tsum_nonneg fun _ => sq_nonneg _
  have hNEg : NE ((μ : ℂ) • f - A f) ≤ ‖(μ : ℂ) • f - A f‖ ^ 2 := by linarith
  have hNUf : 0 ≤ NU f := tsum_nonneg fun _ => sq_nonneg _
  have hNWf : 0 ≤ NW f := tsum_nonneg fun _ => sq_nonneg _
  have hsplit_f := norm_sq_split f
  have htot : ‖f‖ ^ 2 ≤ 40000 * ‖(μ : ℂ) • f - A f‖ ^ 2 := by linarith
  nlinarith [norm_nonneg f, norm_nonneg ((μ : ℂ) • f - A f)]

-- Part 4a: Bipartite spectral symmetry and √5 ∈ σ(A)

noncomputable def Jfun (f : lp (fun _ : V => ℂ) 2) : V → ℂ := fun v =>
  match v with
  | V.black _ => f v
  | V.white _ => f v
  | V.edge _ => -f v

lemma Jfun_mem (f : lp (fun _ : V => ℂ) 2) : Memℓp (Jfun f) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  refine (lp_summable_norm_sq f).congr fun v => ?_
  cases v <;> simp [Jfun]

noncomputable def J : lp (fun _ : V => ℂ) 2 →L[ℂ] lp (fun _ : V => ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨Jfun f, Jfun_mem f⟩
      map_add' := fun f g => by
        ext v
        change Jfun (f + g) v = (⟨Jfun f, Jfun_mem f⟩ + ⟨Jfun g, Jfun_mem g⟩ : lp (fun _ : V => ℂ) 2) v
        rw [lp.coeFn_add, Pi.add_apply]
        cases v <;> simp [Jfun] <;> ring
      map_smul' := fun c f => by
        ext v
        change Jfun (c • f) v = (c • (⟨Jfun f, Jfun_mem f⟩ : lp (fun _ : V => ℂ) 2)) v
        rw [lp.coeFn_smul, Pi.smul_apply]
        cases v <;> simp [Jfun] }
    1
    (fun f => by
      rw [one_mul]
      let jf : lp (fun _ : V => ℂ) 2 := ⟨Jfun f, Jfun_mem f⟩
      have hnorm : ‖jf‖ ^ 2 = ‖f‖ ^ 2 := by
        rw [lp_norm_sq_eq_tsum, lp_norm_sq_eq_tsum]
        refine tsum_congr fun v => ?_
        cases v <;> simp [jf, Jfun]
      change ‖jf‖ ≤ ‖f‖
      nlinarith [norm_nonneg jf, norm_nonneg f])

lemma J_black (f : lp (fun _ : V => ℂ) 2) (u : BlackWord) : (J f) (V.black u) = f (V.black u) := rfl
lemma J_white (f : lp (fun _ : V => ℂ) 2) (v : WhiteWord) : (J f) (V.white v) = f (V.white v) := rfl
lemma J_edge (f : lp (fun _ : V => ℂ) 2) (w : Word) : (J f) (V.edge w) = -f (V.edge w) := rfl

lemma J_mul_J : J * J = 1 := by
  ext f v
  change (J (J f)) v = f v
  cases v <;> simp [J_black, J_white, J_edge]

lemma J_mul_A_mul_J : J * A * J = -A := by
  ext f v
  change (J (A (J f))) v = -(A f) v
  cases v with
  | black u =>
    rw [J_black, A_apply_black, A_apply_black, ← Finset.sum_neg_distrib]
    rfl
  | white v =>
    rw [J_white, A_apply_white, A_apply_white, ← Finset.sum_neg_distrib]
    rfl
  | edge w =>
    rw [J_edge, A_apply_edge, A_apply_edge, J_black, J_white]

lemma spectrum_neg_iff (μ : ℝ) : (μ : ℂ) ∈ spectrum ℂ A ↔ (-μ : ℂ) ∈ spectrum ℂ A := by
  have hstep : ∀ r : ℝ, (r : ℂ) ∈ spectrum ℂ A → (-r : ℂ) ∈ spectrum ℂ A := by
    intro r hr
    rw [spectrum.mem_iff] at hr ⊢
    intro hunit
    apply hr
    rcases hunit with ⟨u, hu⟩
    have hconj : -(J * (u : lp (fun _ : V => ℂ) 2 →L[ℂ] lp (fun _ : V => ℂ) 2) * J) =
        algebraMap ℂ (lp (fun _ : V => ℂ) 2 →L[ℂ] lp (fun _ : V => ℂ) 2) (r : ℂ) - A := by
      have hu' : (u : lp (fun _ : V => ℂ) 2 →L[ℂ] lp (fun _ : V => ℂ) 2) =
          algebraMap ℂ (lp (fun _ : V => ℂ) 2 →L[ℂ] lp (fun _ : V => ℂ) 2) (-r : ℂ) - A := hu
      rw [hu']
      have h1 : algebraMap ℂ (lp (fun _ : V => ℂ) 2 →L[ℂ] lp (fun _ : V => ℂ) 2) (-r : ℂ) =
          (-r : ℂ) • (1 : lp (fun _ : V => ℂ) 2 →L[ℂ] lp (fun _ : V => ℂ) 2) :=
        Algebra.algebraMap_eq_smul_one _
      have h2 : algebraMap ℂ (lp (fun _ : V => ℂ) 2 →L[ℂ] lp (fun _ : V => ℂ) 2) (r : ℂ) =
          (r : ℂ) • (1 : lp (fun _ : V => ℂ) 2 →L[ℂ] lp (fun _ : V => ℂ) 2) :=
        Algebra.algebraMap_eq_smul_one _
      rw [h1, h2]
      calc
        -(J * ((-r : ℂ) • 1 - A) * J)
            = -(J * ((-r : ℂ) • 1) * J - J * A * J) := by simp only [mul_sub, sub_mul]
        _ = -( (-r : ℂ) • (J * 1 * J) - (-A)) := by
            rw [J_mul_A_mul_J]
            congr 2
            simp only [mul_smul_comm, smul_mul_assoc, mul_one]
        _ = -((-r : ℂ) • 1 + A) := by
            rw [mul_one, J_mul_J, sub_neg_eq_add]
        _ = (r : ℂ) • 1 - A := by
            rw [neg_add, neg_smul, neg_neg, sub_eq_add_neg]
    refine ⟨⟨-(J * (u : _) * J), -(J * (u⁻¹ : _) * J), ?_, ?_⟩, hconj⟩
    · calc
        -(J * (u : _) * J) * -(J * (u⁻¹ : _) * J)
            = J * (u : _) * (J * J) * (u⁻¹ : _) * J := by
              simp only [neg_mul, mul_neg, neg_neg, mul_assoc]
        _ = J * ((u : _) * (u⁻¹ : _)) * J := by rw [J_mul_J, mul_one]; simp only [mul_assoc]
        _ = J * 1 * J := by rw [Units.mul_inv]
        _ = 1 := by rw [mul_one, J_mul_J]
    · calc
        -(J * (u⁻¹ : _) * J) * -(J * (u : _) * J)
            = J * (u⁻¹ : _) * (J * J) * (u : _) * J := by
              simp only [neg_mul, mul_neg, neg_neg, mul_assoc]
        _ = J * ((u⁻¹ : _) * (u : _)) * J := by rw [J_mul_J, mul_one]; simp only [mul_assoc]
        _ = J * 1 * J := by rw [Units.inv_mul]
        _ = 1 := by rw [mul_one, J_mul_J]
  exact ⟨hstep μ, fun h => by simpa [Complex.ofReal_neg] using hstep (-μ) (by simpa [Complex.ofReal_neg] using h)⟩

def lvlB (u : BlackWord) : ℕ := (u.1.1.length + 1) / 2
def lvlW (v : WhiteWord) : ℕ := v.1.1.length / 2

def tail2List : List Letter → List Letter
  | _ :: _ :: rest => rest
  | _ => []

def whiteTail2 (v : WhiteWord) : WhiteWord :=
  ⟨⟨tail2List v.1.1, by
    rcases v with ⟨⟨l, hl⟩, hnb⟩
    cases l with
    | nil => rfl
    | cons x xs =>
      cases xs with
      | nil => rfl
      | cons y rest =>
        cases x with
        | inr _ => simp [endsB] at hnb
        | inl _ =>
          cases y with
          | inl _ => simp [isAltB] at hl
          | inr _ => dsimp [tail2List]; exact isAltB_tail (isAltB_tail hl)⟩, by
    rcases v with ⟨⟨l, hl⟩, hnb⟩
    cases l with
    | nil => rfl
    | cons x xs =>
      cases xs with
      | nil => rfl
      | cons y rest =>
        cases x with
        | inr _ => simp [endsB] at hnb
        | inl _ =>
          cases y with
          | inl _ => simp [isAltB] at hl
          | inr _ =>
            dsimp [tail2List]
            cases rest with
            | nil => rfl
            | cons z zs =>
              cases z with
              | inl _ => rfl
              | inr _ => simp [isAltB] at hl⟩

def whiteCons (a : A') (b : B') (v : WhiteWord) : WhiteWord :=
  ⟨⟨Sum.inl a :: Sum.inr b :: v.1.1, by
    rcases v with ⟨⟨l, hl⟩, hnb⟩
    cases l with
    | nil => rfl
    | cons z zs =>
      cases z with
      | inr _ => simp [endsB] at hnb
      | inl _ => exact hl⟩, rfl⟩

lemma whiteTail2_whiteCons (a : A') (b : B') (v : WhiteWord) :
    whiteTail2 (whiteCons a b v) = v := by
  apply Subtype.ext; apply Subtype.ext; rfl

lemma whiteCons_inj : Function.Injective (fun p : A' × B' × WhiteWord => whiteCons p.1 p.2.1 p.2.2) := by
  rintro ⟨a₁, b₁, v₁⟩ ⟨a₂, b₂, v₂⟩ h
  have hv := congrArg (fun x : WhiteWord => x.1.1) h
  dsimp [whiteCons] at hv
  injection hv with ha hv'
  injection hv' with hb hv''
  have ha' : a₁ = a₂ := by injection ha
  have hb' : b₁ = b₂ := by injection hb
  have hv''' : v₁ = v₂ := Subtype.ext (Subtype.ext hv'')
  subst ha'; subst hb'; subst hv'''; rfl

def a0_A' : A' := ⟨1, by decide⟩

noncomputable def g5List : List Letter → ℂ
  | [] => 1
  | [Sum.inl a] => if a = a0_A' then -1 else 0
  | Sum.inl _ :: Sum.inr _ :: rest => (-1 / 34 : ℂ) * g5List rest
  | _ => 0

noncomputable def g5 (v : WhiteWord) : ℂ := g5List v.1.1

lemma g5_whiteCons (a : A') (b : B') (v : WhiteWord) :
    g5 (whiteCons a b v) = (-1 / 34 : ℂ) * g5 v := by
  rfl

lemma whiteWord_eq_whiteCons_of_one_le_lvlW (v : WhiteWord) (hv : 1 ≤ lvlW v) :
    ∃ a : A', ∃ b : B', v = whiteCons a b (whiteTail2 v) := by
  rcases v with ⟨⟨l, hl⟩, hnb⟩
  cases l with
  | nil => simp [lvlW] at hv
  | cons x xs =>
    cases xs with
    | nil => simp [lvlW] at hv
    | cons y rest =>
      cases x with
      | inr _ => simp [endsB] at hnb
      | inl a =>
        cases y with
        | inl _ => simp [isAltB] at hl
        | inr b =>
          refine ⟨a, b, ?_⟩
          apply Subtype.ext; apply Subtype.ext; rfl

lemma lvlW_whiteTail2_lt (v : WhiteWord) (hv : 1 ≤ lvlW v) :
    lvlW (whiteTail2 v) = lvlW v - 1 := by
  obtain ⟨a, b, hab⟩ := whiteWord_eq_whiteCons_of_one_le_lvlW v hv
  have h1 : lvlW (whiteCons a b (whiteTail2 v)) = lvlW (whiteTail2 v) + 1 := by
    dsimp [lvlW, whiteCons]
    omega
  rw [← hab] at h1
  omega

lemma sum_g5_lvl0_le (S : Finset WhiteWord) (hS : ∀ v ∈ S, lvlW v = 0) :
    ∑ v ∈ S, ‖g5 v‖ ^ 2 ≤ 2 := by
  classical
  let vNil : WhiteWord := ⟨⟨[], rfl⟩, rfl⟩
  let vOne : WhiteWord := ⟨⟨[Sum.inl a0_A'], rfl⟩, rfl⟩
  have hzero : ∀ v ∈ S, v ≠ vNil → v ≠ vOne → ‖g5 v‖ ^ 2 = 0 := by
    intro v hv h1 h2
    have h0 : lvlW v = 0 := hS v hv
    rcases v with ⟨⟨l, hl⟩, hnb⟩
    cases l with
    | nil => exact False.elim (h1 (Subtype.ext (Subtype.ext rfl)))
    | cons x xs =>
      cases xs with
      | nil =>
        cases x with
        | inr _ => simp [endsB] at hnb
        | inl a =>
          have ha : a ≠ a0_A' := fun h => h2 (Subtype.ext (Subtype.ext (by simp [vOne, h])))
          simp [g5, g5List, ha]
      | cons y rest => simp [lvlW] at h0
  calc
    ∑ v ∈ S, ‖g5 v‖ ^ 2
        = ∑ v ∈ S ∩ ({vNil, vOne} : Finset WhiteWord), ‖g5 v‖ ^ 2 := by
          refine (Finset.sum_subset Finset.inter_subset_left fun v hv hnot => ?_).symm
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, not_and, not_or] at hnot
          exact hzero v hv (hnot hv).1 (hnot hv).2
    _ ≤ ∑ v ∈ ({vNil, vOne} : Finset WhiteWord), ‖g5 v‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ => sq_nonneg _)
    _ ≤ ‖g5 vNil‖ ^ 2 + ‖g5 vOne‖ ^ 2 := by
        by_cases hne : vNil = vOne
        · rw [hne, Finset.pair_eq_singleton, Finset.sum_singleton]; linarith [sq_nonneg ‖g5 vOne‖]
        · rw [Finset.sum_pair hne]
    _ = 2 := by
        have hn1 : ‖g5 vNil‖ ^ 2 = 1 := by simp [g5, g5List, vNil]
        have hn2 : ‖g5 vOne‖ ^ 2 = 1 := by simp [g5, g5List, vOne]
        linarith

lemma sum_g5_finset_le (N : ℕ) :
    ∀ S : Finset WhiteWord, (∀ v ∈ S, lvlW v ≤ N) → ∑ v ∈ S, ‖g5 v‖ ^ 2 ≤ 3 := by
  classical
  induction N with
  | zero =>
    intro S hS
    exact (sum_g5_lvl0_le S (fun v hv => Nat.eq_zero_of_le_zero (hS v hv))).trans (by norm_num)
  | succ n ih =>
    intro S hS
    let S0 := S.filter (fun v => lvlW v = 0)
    let S1 := S.filter (fun v => 1 ≤ lvlW v)
    have hsplit : ∑ v ∈ S, ‖g5 v‖ ^ 2 = ∑ v ∈ S0, ‖g5 v‖ ^ 2 + ∑ v ∈ S1, ‖g5 v‖ ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun v => lvlW v = 0)]
      congr 2
      ext v; simp [S1]; omega
    have hS0 : ∑ v ∈ S0, ‖g5 v‖ ^ 2 ≤ 2 :=
      sum_g5_lvl0_le S0 (fun v hv => (Finset.mem_filter.mp hv).2)
    let S' := S1.image whiteTail2
    have hS' : ∀ r ∈ S', lvlW r ≤ n := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨v, hv, rfl⟩
      have h1 : 1 ≤ lvlW v := (Finset.mem_filter.mp hv).2
      have hle : lvlW v ≤ n + 1 := hS v (Finset.mem_filter.mp hv).1
      rw [lvlW_whiteTail2_lt v h1]
      omega
    let T := ((Finset.univ : Finset A') ×ˢ (Finset.univ : Finset B') ×ˢ S').image
      (fun p => whiteCons p.1 p.2.1 p.2.2)
    have hsub : S1 ⊆ T := by
      intro v hv
      obtain ⟨a, b, hab⟩ := whiteWord_eq_whiteCons_of_one_le_lvlW v (Finset.mem_filter.mp hv).2
      refine Finset.mem_image.mpr ⟨⟨a, b, whiteTail2 v⟩, ?_, hab.symm⟩
      simp only [Finset.mem_product, Finset.mem_univ, true_and]
      exact Finset.mem_image_of_mem whiteTail2 hv
    have hS1 : ∑ v ∈ S1, ‖g5 v‖ ^ 2 ≤ (2 / 17 : ℝ) * 3 := by
      calc
        ∑ v ∈ S1, ‖g5 v‖ ^ 2 ≤ ∑ v ∈ T, ‖g5 v‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
        _ = ∑ p ∈ (Finset.univ : Finset A') ×ˢ (Finset.univ : Finset B') ×ˢ S',
              ‖g5 (whiteCons p.1 p.2.1 p.2.2)‖ ^ 2 :=
            Finset.sum_image (fun p₁ _ p₂ _ h => whiteCons_inj h)
        _ = ∑ p ∈ (Finset.univ : Finset A') ×ˢ (Finset.univ : Finset B') ×ˢ S',
              ((1 / 34 : ℝ) ^ 2 * ‖g5 p.2.2‖ ^ 2) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [g5_whiteCons, norm_mul, mul_pow]
            congr 1
            have hn : ‖(-1 / 34 : ℂ)‖ = (1 / 34 : ℝ) := by norm_num
            rw [hn]
        _ = 34 * 4 * (1 / 34 : ℝ) ^ 2 * ∑ r ∈ S', ‖g5 r‖ ^ 2 := by
            rw [Finset.sum_product]
            dsimp only
            rw [Finset.sum_const, Finset.card_univ, card_A', nsmul_eq_mul]
            rw [Finset.sum_product]
            dsimp only
            rw [Finset.sum_const, Finset.card_univ, card_B', nsmul_eq_mul]
            rw [← Finset.mul_sum]
            push_cast
            ring
        _ ≤ (2 / 17 : ℝ) * 3 := by
            have hrec := ih S' hS'
            nlinarith
    linarith

lemma summable_g5 : Summable (fun v : WhiteWord => ‖g5 v‖ ^ 2) := by
  refine summable_of_sum_le (c := 3) (fun _ => sq_nonneg _) (fun S => ?_)
  exact sum_g5_finset_le (S.sup lvlW) S (fun v hv => Finset.le_sup hv)

noncomputable def h5Fun : V → ℂ
  | V.black _ => 0
  | V.white v => g5 v
  | V.edge w => ((1 / Real.sqrt 5 : ℝ) : ℂ) * g5 (stripB w)

lemma h5Fun_mem : Memℓp h5Fun 2 := by
  classical
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  refine summable_of_sum_le (c := 6) (fun _ => by positivity) (fun S => ?_)
  have h2r : (2 : ENNReal).toReal = (2 : ℝ) := by norm_num
  rw [h2r]
  have h1 : ∀ v : V, ‖h5Fun v‖ ^ (2 : ℝ) = ‖h5Fun v‖ ^ 2 := fun v => Real.rpow_two _
  simp_rw [h1]
  let SW := S.preimage V.white (fun _ _ _ _ h => by injection h)
  let SE := S.preimage V.edge (fun _ _ _ _ h => by injection h)
  have hsplit : ∑ v ∈ S, ‖h5Fun v‖ ^ 2 ≤
      ∑ v ∈ SW, ‖g5 v‖ ^ 2 + ∑ w ∈ SE, ‖h5Fun (V.edge w)‖ ^ 2 := by
    have hle : ∀ v ∈ S, ‖h5Fun v‖ ^ 2 ≤
        (if ∃ u : WhiteWord, V.white u = v then ‖h5Fun v‖ ^ 2 else 0) +
        (if ∃ w : Word, V.edge w = v then ‖h5Fun v‖ ^ 2 else 0) := by
      intro v _
      cases v with
      | black _ => simp [h5Fun]
      | white u => simp [h5Fun]
      | edge w => simp [h5Fun]
    have hsum1 : ∑ v ∈ S, (if ∃ u : WhiteWord, V.white u = v then ‖h5Fun v‖ ^ 2 else 0) =
        ∑ u ∈ SW, ‖g5 u‖ ^ 2 := by
      rw [← Finset.sum_filter]
      refine (Finset.sum_bij (fun u _ => V.white u) ?_ ?_ ?_ ?_).symm
      · intro u hu; exact Finset.mem_filter.mpr ⟨Finset.mem_preimage.mp hu, ⟨u, rfl⟩⟩
      · intro u₁ _ u₂ _ h; injection h
      · intro v hv
        rcases (Finset.mem_filter.mp hv).2 with ⟨u, rfl⟩
        exact ⟨u, Finset.mem_preimage.mpr (Finset.mem_filter.mp hv).1, rfl⟩
      · intro u _; rfl
    have hsum2 : ∑ v ∈ S, (if ∃ w : Word, V.edge w = v then ‖h5Fun v‖ ^ 2 else 0) =
        ∑ w ∈ SE, ‖h5Fun (V.edge w)‖ ^ 2 := by
      rw [← Finset.sum_filter]
      refine (Finset.sum_bij (fun w _ => V.edge w) ?_ ?_ ?_ ?_).symm
      · intro w hw; exact Finset.mem_filter.mpr ⟨Finset.mem_preimage.mp hw, ⟨w, rfl⟩⟩
      · intro w₁ _ w₂ _ h; injection h
      · intro v hv
        rcases (Finset.mem_filter.mp hv).2 with ⟨w, rfl⟩
        exact ⟨w, Finset.mem_preimage.mpr (Finset.mem_filter.mp hv).1, rfl⟩
      · intro w _; rfl
    calc
      ∑ v ∈ S, ‖h5Fun v‖ ^ 2
          ≤ ∑ v ∈ S, ((if ∃ u : WhiteWord, V.white u = v then ‖h5Fun v‖ ^ 2 else 0) +
              (if ∃ w : Word, V.edge w = v then ‖h5Fun v‖ ^ 2 else 0)) :=
            Finset.sum_le_sum hle
      _ = _ := by rw [Finset.sum_add_distrib, hsum1, hsum2]
  have hSW : ∑ v ∈ SW, ‖g5 v‖ ^ 2 ≤ 3 :=
    sum_g5_finset_le (SW.sup lvlW) SW (fun v hv => Finset.le_sup hv)
  have hSE : ∑ w ∈ SE, ‖h5Fun (V.edge w)‖ ^ 2 ≤ 3 := by
    let W := SE.image stripB
    calc
      ∑ w ∈ SE, ‖h5Fun (V.edge w)‖ ^ 2
          = ∑ w ∈ SE, (1 / 5 : ℝ) * ‖g5 (stripB w)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun w _ => ?_
            dsimp [h5Fun]
            rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, one_div,
              inv_pow, Real.sq_sqrt (by norm_num), ← one_div]
      _ = ∑ v ∈ W, ∑ w ∈ SE.filter (fun w => stripB w = v), (1 / 5 : ℝ) * ‖g5 v‖ ^ 2 := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := stripB) (fun w hw => Finset.mem_image_of_mem _ hw)
              (fun w => (1 / 5 : ℝ) * ‖g5 (stripB w)‖ ^ 2)]
            refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w hw => ?_
            rw [(Finset.mem_filter.mp hw).2]
      _ ≤ ∑ v ∈ W, ‖g5 v‖ ^ 2 := by
            refine Finset.sum_le_sum fun v _ => ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            have hsub : SE.filter (fun w => stripB w = v) ⊆ nbrsWhite v := by
              intro w hw; exact (mem_nbrsWhite_iff v w).mpr (Finset.mem_filter.mp hw).2
            have hcard : ((SE.filter (fun w => stripB w = v)).card : ℝ) ≤ 5 := by
              exact_mod_cast (Finset.card_le_card hsub).trans (card_nbrsWhite v).le
            nlinarith [sq_nonneg ‖g5 v‖]
      _ ≤ 3 := sum_g5_finset_le (W.sup lvlW) W (fun v hv => Finset.le_sup hv)
  linarith

noncomputable def h5 : lp (fun _ : V => ℂ) 2 := ⟨h5Fun, h5Fun_mem⟩

lemma sum_nbrsBlack_g5 (u : BlackWord) :
    ∑ w ∈ nbrsBlack u, g5 (stripB w) = 0 := by
  classical
  dsimp [nbrsBlack]
  split_ifs with h
  · have hnot : (⟨[], rfl⟩ : Word) ∉ Finset.univ.image (fun a : A' => (⟨[Sum.inl a], rfl⟩ : Word)) := by
      simp [Subtype.ext_iff]
    rw [Finset.sum_insert hnot, Finset.sum_image]
    · have h0 : g5 (stripB ⟨[], rfl⟩) = 1 := rfl
      have h1 : ∀ a : A', g5 (stripB ⟨[Sum.inl a], rfl⟩) = if a = a0_A' then -1 else 0 := fun _ => rfl
      simp_rw [h1]
      rw [Finset.sum_ite_eq']
      simp [h0]
    · intro a₁ _ a₂ _ ha; simp [Subtype.ext_iff] at ha; exact Subtype.ext ha
  · have hnot : u.1 ∉ Finset.univ.image (fun a : A' => consBlack u h a) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Subtype.ext_iff, consBlack]
      rintro ⟨a, ha⟩
      rcases u with ⟨⟨l, hl⟩, hna⟩
      cases l with
      | nil => exact h rfl
      | cons x xs =>
        cases x with
        | inl _ => simp [endsA] at hna
        | inr _ => simp at ha
    rw [Finset.sum_insert hnot, Finset.sum_image]
    · rcases u with ⟨⟨l, hl⟩, hna⟩
      cases l with
      | nil => exact False.elim (h rfl)
      | cons x xs =>
        cases x with
        | inl _ => simp [endsA] at hna
        | inr b =>
          let v : WhiteWord := ⟨⟨xs, by
            cases xs with
            | nil => rfl
            | cons z zs =>
              cases z with
              | inl _ => exact hl
              | inr _ => simp [isAltB] at hl⟩, by
            cases xs with
            | nil => rfl
            | cons z zs =>
              cases z with
              | inl _ => rfl
              | inr _ => simp [isAltB] at hl⟩
          have hs0 : g5 (stripB ⟨Sum.inr b :: xs, hl⟩) = g5 v := rfl
          have hs1 : ∀ a : A', g5 (stripB (consBlack ⟨⟨Sum.inr b :: xs, hl⟩, hna⟩ h a)) =
              (-1 / 34 : ℂ) * g5 v := fun a => rfl
          change g5 (stripB ⟨Sum.inr b :: xs, hl⟩) +
              ∑ a : A', g5 (stripB (consBlack ⟨⟨Sum.inr b :: xs, hl⟩, hna⟩ h a)) = 0
          rw [hs0]
          simp_rw [hs1]
          rw [Finset.sum_const, Finset.card_univ, card_A', nsmul_eq_mul]
          push_cast; ring
    · intro a₁ _ a₂ _ ha; simp [Subtype.ext_iff, consBlack] at ha; exact Subtype.ext ha

lemma sqrt_five_mem_spectrum : (Real.sqrt 5 : ℂ) ∈ spectrum ℂ A := by
  rw [spectrum.mem_iff]
  intro hunit
  have hbij := ContinuousLinearMap.isUnit_iff_bijective.mp hunit
  have hker : ((algebraMap ℂ (lp (fun _ : V => ℂ) 2 →L[ℂ] lp (fun _ : V => ℂ) 2)) (Real.sqrt 5 : ℂ) - A) h5 = 0 := by
    ext v
    have hsmul : ((algebraMap ℂ (lp (fun _ : V => ℂ) 2 →L[ℂ] lp (fun _ : V => ℂ) 2)) (Real.sqrt 5 : ℂ) - A) h5 =
        (Real.sqrt 5 : ℂ) • h5 - A h5 := by
      rw [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply]; rfl
    rw [hsmul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, lp.coeFn_zero, Pi.zero_apply]
    have hsq5 : (Real.sqrt 5 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hmul5 : (Real.sqrt 5 : ℂ) * ((1 / Real.sqrt 5 : ℝ) : ℂ) = 1 := by
      push_cast; field_simp
    cases v with
    | black u =>
      rw [A_apply_black]
      have h0 : h5 (V.black u) = 0 := rfl
      have he : ∀ w : Word, h5 (V.edge w) = ((1 / Real.sqrt 5 : ℝ) : ℂ) * g5 (stripB w) := fun _ => rfl
      simp_rw [he, ← Finset.mul_sum, sum_nbrsBlack_g5, mul_zero, h0, mul_zero, sub_zero]
    | white u =>
      rw [A_apply_white]
      have hw : ∀ w ∈ nbrsWhite u, h5 (V.edge w) = ((1 / Real.sqrt 5 : ℝ) : ℂ) * g5 u := by
        intro w hw; change ((1 / Real.sqrt 5 : ℝ) : ℂ) * g5 (stripB w) = _
        rw [(mem_nbrsWhite_iff u w).mp hw]
      rw [Finset.sum_congr rfl hw, Finset.sum_const, card_nbrsWhite, nsmul_eq_mul]
      have hu : h5 (V.white u) = g5 u := rfl
      rw [hu]
      have h5eq : ((5 : ℕ) : ℂ) * ((1 / Real.sqrt 5 : ℝ) : ℂ) = (Real.sqrt 5 : ℂ) := by
        have hreal : (5 : ℝ) * (1 / Real.sqrt 5) = Real.sqrt 5 := by
          have hsq : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
          have hne : Real.sqrt 5 ≠ 0 := by positivity
          field_simp; linarith
        exact_mod_cast hreal
      rw [← mul_assoc, h5eq, sub_self]
    | edge w =>
      rw [A_apply_edge]
      have hb : h5 (V.black (stripA w)) = 0 := rfl
      have hw : h5 (V.white (stripB w)) = g5 (stripB w) := rfl
      have he : h5 (V.edge w) = ((1 / Real.sqrt 5 : ℝ) : ℂ) * g5 (stripB w) := rfl
      rw [hb, hw, he, zero_add, ← mul_assoc, hmul5, one_mul, sub_self]
  have hzero := hbij.1 (hker.trans (map_zero _).symm)
  have hval : h5 (V.white ⟨⟨[], rfl⟩, rfl⟩) = 0 := by rw [hzero]; rfl
  have hone : h5 (V.white ⟨⟨[], rfl⟩, rfl⟩) = 1 := rfl
  rw [hone] at hval
  exact one_ne_zero hval

-- Part 4b: 6 ∈ σ(A)

noncomputable def z6 : ℂ := (-7 + Complex.I * Real.sqrt 495) / 272

lemma z6_sq_eq : 136 * z6 ^ 2 + 7 * z6 + 1 = 0 := by
  have h495 : (Complex.I * Real.sqrt 495) ^ 2 = -495 := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  dsimp [z6]
  linear_combination (1 / 544 : ℂ) * h495

lemma z6_norm_sq : ‖z6‖ ^ 2 = (1 / 136 : ℝ) := by
  have hz : z6 = ((-7 / 272 : ℝ) : ℂ) + ((Real.sqrt 495 / 272 : ℝ) : ℂ) * Complex.I := by
    dsimp [z6]; push_cast; ring
  rw [← Complex.normSq_eq_norm_sq, hz, Complex.normSq_add_mul_I, div_pow, div_pow,
    Real.sq_sqrt (by norm_num)]
  norm_num

lemma z6_norm_le_one : ‖z6‖ ≤ 1 := by
  have h : ‖z6‖ ^ 2 ≤ 1 ^ 2 := by rw [z6_norm_sq]; norm_num
  nlinarith [norm_nonneg z6]

lemma z6_pow_norm_sq (k : ℕ) : ‖z6 ^ k‖ ^ 2 = (1 / 136 : ℝ) ^ k := by
  rw [norm_pow, ← pow_mul, mul_comm k 2, pow_mul, z6_norm_sq]

def blackCons (b : B') (a : A') (u : BlackWord) : BlackWord :=
  ⟨⟨Sum.inr b :: Sum.inl a :: u.1.1, by
    rcases u with ⟨⟨l, hl⟩, hna⟩
    cases l with
    | nil => rfl
    | cons z zs =>
      cases z with
      | inl _ => simp [endsA] at hna
      | inr _ => exact hl⟩, rfl⟩

lemma blackCons_inj : Function.Injective (fun p : B' × A' × BlackWord => blackCons p.1 p.2.1 p.2.2) := by
  rintro ⟨b₁, a₁, u₁⟩ ⟨b₂, a₂, u₂⟩ h
  have hu := congrArg (fun x : BlackWord => x.1.1) h
  dsimp [blackCons] at hu
  injection hu with hb hu'
  injection hu' with ha hu''
  have hb' : b₁ = b₂ := by injection hb
  have ha' : a₁ = a₂ := by injection ha
  have hu''' : u₁ = u₂ := Subtype.ext (Subtype.ext hu'')
  subst hb'; subst ha'; subst hu'''; rfl

noncomputable def whiteLevel : ℕ → Finset WhiteWord
  | 0 => insert ⟨⟨[], rfl⟩, rfl⟩ (Finset.univ.image fun a : A' => ⟨⟨[Sum.inl a], rfl⟩, rfl⟩)
  | k + 1 => ((Finset.univ : Finset A') ×ˢ (Finset.univ : Finset B') ×ˢ whiteLevel k).image
      (fun p => whiteCons p.1 p.2.1 p.2.2)

noncomputable def blackLevel : ℕ → Finset BlackWord
  | 0 => {⟨⟨[], rfl⟩, rfl⟩}
  | 1 => (Finset.univ.image fun b : B' => ⟨⟨[Sum.inr b], rfl⟩, rfl⟩) ∪
      ((Finset.univ : Finset (B' × A')).image
        fun p => ⟨⟨[Sum.inr p.1, Sum.inl p.2], rfl⟩, rfl⟩)
  | k + 2 => ((Finset.univ : Finset B') ×ˢ (Finset.univ : Finset A') ×ˢ blackLevel (k + 1)).image
      (fun p => blackCons p.1 p.2.1 p.2.2)

lemma mem_whiteLevel_iff (k : ℕ) (v : WhiteWord) : v ∈ whiteLevel k ↔ lvlW v = k := by
  induction k generalizing v with
  | zero =>
    constructor
    · intro hv
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · rfl
      · rcases Finset.mem_image.mp hv' with ⟨a, _, rfl⟩
        dsimp [lvlW]
    · intro hv
      rcases v with ⟨⟨l, hl⟩, hnb⟩
      cases l with
      | nil => exact Finset.mem_insert_self _ _
      | cons x xs =>
        cases xs with
        | nil =>
          cases x with
          | inr _ => simp [endsB] at hnb
          | inl a =>
            refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ?_⟩)
            apply Subtype.ext; apply Subtype.ext; rfl
        | cons y rest => simp [lvlW] at hv
  | succ n ih =>
    constructor
    · intro hv
      dsimp [whiteLevel] at hv
      rcases Finset.mem_image.mp hv with ⟨⟨a, b, r⟩, hr, rfl⟩
      simp only [Finset.mem_product, Finset.mem_univ, true_and] at hr
      have hr' := (ih r).mp hr
      dsimp [lvlW] at hr'
      dsimp [lvlW, whiteCons]
      have hdiv : (r.1.1.length + 1 + 1) / 2 = r.1.1.length / 2 + 1 := by
        rw [add_assoc]; exact Nat.add_div_right _ (by norm_num)
      omega
    · intro hv
      have h1 : 1 ≤ lvlW v := by omega
      obtain ⟨a, b, hab⟩ := whiteWord_eq_whiteCons_of_one_le_lvlW v h1
      have htail : lvlW (whiteTail2 v) = n := by rw [lvlW_whiteTail2_lt v h1]; omega
      rw [hab]
      refine Finset.mem_image.mpr ⟨⟨a, b, whiteTail2 v⟩, ?_, rfl⟩
      simp only [Finset.mem_product, Finset.mem_univ, true_and]
      exact (ih (whiteTail2 v)).mpr htail

lemma card_whiteLevel (k : ℕ) : (whiteLevel k).card = 35 * 136 ^ k := by
  classical
  induction k with
  | zero =>
    dsimp [whiteLevel]
    have hnot : (⟨⟨[], rfl⟩, rfl⟩ : WhiteWord) ∉
        Finset.univ.image (fun a : A' => (⟨⟨[Sum.inl a], rfl⟩, rfl⟩ : WhiteWord)) := by
      simp [Subtype.ext_iff]
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective]
    · rw [Finset.card_univ, card_A']
    · intro a₁ a₂ ha; simp [Subtype.ext_iff] at ha; exact Subtype.ext ha
  | succ n ih =>
    dsimp [whiteLevel]
    rw [Finset.card_image_of_injective _ whiteCons_inj, Finset.card_product, Finset.card_product,
      Finset.card_univ, Finset.card_univ, card_A', card_B', ih]
    ring

lemma blackWord_eq_blackCons_of_two_le_lvlB (u : BlackWord) (hu : 2 ≤ lvlB u) :
    ∃ b : B', ∃ a : A', ∃ u' : BlackWord, 1 ≤ lvlB u' ∧ u = blackCons b a u' := by
  rcases u with ⟨⟨l, hl⟩, hna⟩
  cases l with
  | nil => simp [lvlB] at hu
  | cons x xs =>
    cases xs with
    | nil => simp [lvlB] at hu
    | cons y ys =>
      cases ys with
      | nil => simp [lvlB] at hu
      | cons z zs =>
        cases x with
        | inl _ => simp [endsA] at hna
        | inr b =>
          cases y with
          | inr _ => simp [isAltB] at hl
          | inl a =>
            have hz_alt : isAltB (z :: zs) = true := isAltB_tail (isAltB_tail hl)
            have hz_ends : endsA (z :: zs) = false := by
              cases z with
              | inr _ => rfl
              | inl _ => simp [isAltB] at hl
            let u' : BlackWord := ⟨⟨z :: zs, hz_alt⟩, hz_ends⟩
            refine ⟨b, a, u', ?_, ?_⟩
            · dsimp [lvlB, u']; omega
            · apply Subtype.ext; apply Subtype.ext; rfl

lemma mem_blackLevel_iff (k : ℕ) : ∀ u : BlackWord, u ∈ blackLevel k ↔ lvlB u = k := by
  induction k with
  | zero =>
    intro u
    rw [blackLevel, Finset.mem_singleton]
    constructor
    · rintro rfl; rfl
    · intro hu
      rcases u with ⟨⟨l, hl⟩, hna⟩
      cases l with
      | nil => rfl
      | cons x xs => simp [lvlB] at hu
  | succ n ih =>
    cases n with
    | zero =>
      intro u
      dsimp [blackLevel]
      constructor
      · intro hu
        rcases Finset.mem_union.mp hu with hu1 | hu2
        · rcases Finset.mem_image.mp hu1 with ⟨b, _, rfl⟩
          dsimp [lvlB]
        · rcases Finset.mem_image.mp hu2 with ⟨⟨b, a⟩, _, rfl⟩
          dsimp [lvlB]
      · intro hu
        rcases u with ⟨⟨l, hl⟩, hna⟩
        cases l with
        | nil => simp [lvlB] at hu
        | cons x xs =>
          cases xs with
          | nil =>
            cases x with
            | inl _ => simp [endsA] at hna
            | inr b =>
              refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, ?_⟩)
              apply Subtype.ext; apply Subtype.ext; rfl
          | cons y ys =>
            cases ys with
            | nil =>
              cases x with
              | inl _ => simp [endsA] at hna
              | inr b =>
                cases y with
                | inr _ => simp [isAltB] at hl
                | inl a =>
                  refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨b, a⟩, Finset.mem_univ _, ?_⟩)
                  apply Subtype.ext; apply Subtype.ext; rfl
            | cons z zs =>
              dsimp [lvlB] at hu
              omega
    | succ m =>
      intro u
      constructor
      · intro hu
        dsimp [blackLevel] at hu
        rcases Finset.mem_image.mp hu with ⟨⟨b, a, u'⟩, hu', rfl⟩
        simp only [Finset.mem_product, Finset.mem_univ, true_and] at hu'
        have hu'' := (ih u').mp hu'
        dsimp [lvlB] at hu''
        dsimp [lvlB, blackCons]
        have hdiv : (u'.1.1.length + 1 + 1 + 1) / 2 = (u'.1.1.length + 1) / 2 + 1 := by
          rw [add_assoc (u'.1.1.length + 1) 1 1]
          exact Nat.add_div_right _ (by norm_num)
        omega
      · intro hu
        have h2 : 2 ≤ lvlB u := by omega
        obtain ⟨b, a, u', _, hab⟩ := blackWord_eq_blackCons_of_two_le_lvlB u h2
        have hu'' : lvlB u' = m + 1 := by
          have hlen : lvlB (blackCons b a u') = lvlB u' + 1 := by dsimp [lvlB, blackCons]; omega
          rw [← hab] at hlen; omega
        rw [hab]
        refine Finset.mem_image.mpr ⟨⟨b, a, u'⟩, ?_, rfl⟩
        simp only [Finset.mem_product, Finset.mem_univ, true_and]
        exact (ih u').mpr hu''

lemma card_blackLevel (k : ℕ) (hk : 1 ≤ k) : (blackLevel k).card = 140 * 136 ^ (k - 1) := by
  classical
  cases k with
  | zero => exact False.elim (by omega)
  | succ n =>
    induction n with
    | zero =>
      dsimp [blackLevel]
      have hdisj : Disjoint
          (Finset.univ.image fun b : B' => (⟨⟨[Sum.inr b], rfl⟩, rfl⟩ : BlackWord))
          ((Finset.univ : Finset (B' × A')).image
            fun p => (⟨⟨[Sum.inr p.1, Sum.inl p.2], rfl⟩, rfl⟩ : BlackWord)) := by
        rw [Finset.disjoint_left]
        intro u h1 h2
        rcases Finset.mem_image.mp h1 with ⟨b₁, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨⟨b₂, a₂⟩, _, heq⟩
        have hv := congrArg (fun x : BlackWord => x.1.1) heq
        simp at hv
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective,
        Finset.card_image_of_injective]
      · rw [Finset.card_univ, Finset.card_univ, Fintype.card_prod, card_B', card_A']
      · rintro ⟨b₁, a₁⟩ ⟨b₂, a₂⟩ h
        have hv := congrArg (fun x : BlackWord => x.1.1) h
        dsimp at hv
        injection hv with hb hv'
        injection hv' with ha _
        have hb' : b₁ = b₂ := by injection hb
        have ha' : a₁ = a₂ := by injection ha
        subst hb'; subst ha'; rfl
      · intro b₁ b₂ h
        have hv := congrArg (fun x : BlackWord => x.1.1) h
        dsimp at hv
        injection hv with hb _
        injection hb
    | succ m ih =>
      have hrec := ih (by omega)
      dsimp [blackLevel]
      rw [Finset.card_image_of_injective _ blackCons_inj, Finset.card_product, Finset.card_product,
        Finset.card_univ, Finset.card_univ, card_B', card_A', hrec]
      simp only [Nat.add_sub_cancel]
      ring

lemma lvlB_stripA_consWhite (v : WhiteWord) (h : v.1.1 ≠ []) (b : B') :
    lvlB (stripA (consWhite v h b)) = lvlW v + 1 := by
  dsimp [lvlB, lvlW, stripA, consWhite]
  omega

lemma lvlB_stripA_self_white (v : WhiteWord) (h : v.1.1 ≠ []) :
    lvlB (stripA v.1) = lvlW v := by
  rcases v with ⟨⟨l, hl⟩, hnb⟩
  cases l with
  | nil => exact False.elim (h rfl)
  | cons x xs =>
    cases x with
    | inr _ => simp [endsB] at hnb
    | inl a =>
      dsimp [lvlB, lvlW, stripA]

lemma sum_nbrsWhite_lvl (v : WhiteWord) (F : ℕ → ℕ → ℂ) :
    ∑ w ∈ nbrsWhite v, F (lvlB (stripA w)) (lvlW (stripB w)) =
      F (lvlW v) (lvlW v) + 4 * F (lvlW v + 1) (lvlW v) := by
  classical
  dsimp [nbrsWhite]
  split_ifs with h
  · have hv0 : lvlW v = 0 := by dsimp [lvlW]; rw [h]; rfl
    have hnot : (⟨[], rfl⟩ : Word) ∉ Finset.univ.image (fun b : B' => (⟨[Sum.inr b], rfl⟩ : Word)) := by
      simp [Subtype.ext_iff]
    rw [Finset.sum_insert hnot, Finset.sum_image]
    · have h0 : lvlB (stripA ⟨[], rfl⟩) = 0 := rfl
      have h0' : lvlW (stripB ⟨[], rfl⟩) = 0 := rfl
      have hb1 : ∀ b : B', lvlB (stripA ⟨[Sum.inr b], rfl⟩) = 1 := fun _ => by dsimp [lvlB, stripA]
      have hb2 : ∀ b : B', lvlW (stripB ⟨[Sum.inr b], rfl⟩) = 0 := fun _ => by dsimp [lvlW, stripB]
      simp_rw [h0, h0', hb1, hb2, hv0]
      rw [Finset.sum_const, Finset.card_univ, card_B', nsmul_eq_mul]
      push_cast; rfl
    · intro b₁ _ b₂ _ hb; simp [Subtype.ext_iff] at hb; exact Subtype.ext hb
  · have hnot : v.1 ∉ Finset.univ.image (fun b : B' => consWhite v h b) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Subtype.ext_iff, consWhite]
      rintro ⟨b, hb⟩
      rcases v with ⟨⟨l, hl⟩, hnb⟩
      cases l with
      | nil => exact h rfl
      | cons x xs =>
        cases x with
        | inr _ => simp [endsB] at hnb
        | inl _ => simp at hb
    rw [Finset.sum_insert hnot, Finset.sum_image]
    · have hsb : stripB v.1 = v := by
        rcases v with ⟨⟨l, hl⟩, hnb⟩
        cases l with
        | nil => exact False.elim (h rfl)
        | cons x xs =>
          cases x with
          | inr _ => simp [endsB] at hnb
          | inl a => apply Subtype.ext; apply Subtype.ext; rfl
      have hsb2 : ∀ b : B', stripB (consWhite v h b) = v := fun b => rfl
      rw [hsb, lvlB_stripA_self_white v h]
      simp_rw [hsb2, lvlB_stripA_consWhite v h]
      rw [Finset.sum_const, Finset.card_univ, card_B', nsmul_eq_mul]
      push_cast; rfl
    · intro b₁ _ b₂ _ hb; simp [Subtype.ext_iff, consWhite] at hb; exact Subtype.ext hb

lemma lvlW_stripB_self_black (u : BlackWord) (h : u.1.1 ≠ []) :
    lvlW (stripB u.1) = lvlB u - 1 := by
  rcases u with ⟨⟨l, hl⟩, hna⟩
  cases l with
  | nil => exact False.elim (h rfl)
  | cons x xs =>
    cases x with
    | inl _ => simp [endsA] at hna
    | inr b =>
      dsimp [lvlB, lvlW, stripB]
      omega

lemma lvlW_stripB_consBlack (u : BlackWord) (h : u.1.1 ≠ []) (a : A') :
    lvlW (stripB (consBlack u h a)) = lvlB u := by
  dsimp [lvlB, lvlW, stripB, consBlack]

lemma sum_nbrsBlack_lvl (u : BlackWord) (hu : 1 ≤ lvlB u) (F : ℕ → ℕ → ℂ) :
    ∑ w ∈ nbrsBlack u, F (lvlB (stripA w)) (lvlW (stripB w)) =
      F (lvlB u) (lvlB u - 1) + 34 * F (lvlB u) (lvlB u) := by
  classical
  have h : u.1.1 ≠ [] := by
    intro h0; dsimp [lvlB] at hu; rw [h0] at hu; simp at hu
  dsimp [nbrsBlack]
  rw [dif_neg h]
  have hnot : u.1 ∉ Finset.univ.image (fun a : A' => consBlack u h a) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Subtype.ext_iff, consBlack]
    rintro ⟨a, ha⟩
    rcases u with ⟨⟨l, hl⟩, hna⟩
    cases l with
    | nil => exact h rfl
    | cons x xs =>
      cases x with
      | inl _ => simp [endsA] at hna
      | inr _ => simp at ha
  rw [Finset.sum_insert hnot, Finset.sum_image]
  · have hsa : stripA u.1 = u := by
      rcases u with ⟨⟨l, hl⟩, hna⟩
      cases l with
      | nil => exact False.elim (h rfl)
      | cons x xs =>
        cases x with
        | inl _ => simp [endsA] at hna
        | inr b => apply Subtype.ext; apply Subtype.ext; rfl
    have hsa2 : ∀ a : A', stripA (consBlack u h a) = u := fun a => rfl
    rw [hsa, lvlW_stripB_self_black u h]
    simp_rw [hsa2, lvlW_stripB_consBlack u h]
    rw [Finset.sum_const, Finset.card_univ, card_A', nsmul_eq_mul]
    push_cast; rfl
  · intro a₁ _ a₂ _ ha; simp [Subtype.ext_iff, consBlack] at ha; exact Subtype.ext ha

noncomputable def valB (R k : ℕ) : ℂ :=
  if 1 ≤ k ∧ k ≤ R then z6 ^ k else 0

noncomputable def valW (R k : ℕ) : ℂ :=
  if 1 ≤ k ∧ k < R then (z6 ^ k + 4 * z6 ^ (k + 1)) / 31 else 0

noncomputable def hRFun (R : ℕ) : V → ℂ
  | V.black u => valB R (lvlB u)
  | V.white v => valW R (lvlW v)
  | V.edge w => (valB R (lvlB (stripA w)) + valW R (lvlW (stripB w))) / 6

noncomputable def hRSupp (R : ℕ) : Finset V :=
  let SB := (Finset.Icc 1 R).biUnion blackLevel
  let SW := (Finset.Ico 1 R).biUnion whiteLevel
  let SE := (SB.biUnion nbrsBlack) ∪ (SW.biUnion nbrsWhite)
  (SB.image V.black) ∪ (SW.image V.white) ∪ (SE.image V.edge)

lemma hRFun_eq_zero_of_notMem (R : ℕ) (v : V) (hv : v ∉ hRSupp R) : hRFun R v = 0 := by
  dsimp [hRSupp] at hv
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_Icc,
    Finset.mem_Ico, not_or, not_exists, not_and] at hv
  rcases hv with ⟨⟨hb, hw⟩, he⟩
  cases v with
  | black u =>
    dsimp [hRFun, valB]
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hb u ⟨lvlB u, ⟨h1, h2⟩, (mem_blackLevel_iff (lvlB u) u).mpr rfl⟩ rfl
  | white u =>
    dsimp [hRFun, valW]
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hw u ⟨lvlW u, ⟨h1, h2⟩, (mem_whiteLevel_iff (lvlW u) u).mpr rfl⟩ rfl
  | edge w =>
    dsimp [hRFun]
    have hB0 : valB R (lvlB (stripA w)) = 0 := by
      dsimp [valB]; rw [if_neg]
      rintro ⟨h1, h2⟩
      exact he w (Or.inl ⟨stripA w, ⟨lvlB (stripA w), ⟨h1, h2⟩, (mem_blackLevel_iff _ _).mpr rfl⟩,
        (mem_nbrsBlack_iff _ _).mpr rfl⟩) rfl
    have hW0 : valW R (lvlW (stripB w)) = 0 := by
      dsimp [valW]; rw [if_neg]
      rintro ⟨h1, h2⟩
      exact he w (Or.inr ⟨stripB w, ⟨lvlW (stripB w), ⟨h1, h2⟩, (mem_whiteLevel_iff _ _).mpr rfl⟩,
        (mem_nbrsWhite_iff _ _).mpr rfl⟩) rfl
    rw [hB0, hW0, add_zero, zero_div]

lemma memℓp_of_finset_support (f : V → ℂ) (S : Finset V) (hS : ∀ v ∉ S, f v = 0) :
    Memℓp f 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  refine summable_of_ne_finset_zero (s := S) fun v hv => ?_
  rw [hS v hv, norm_zero, Real.zero_rpow (by norm_num)]

noncomputable def hR (R : ℕ) : lp (fun _ : V => ℂ) 2 :=
  ⟨hRFun R, memℓp_of_finset_support (hRFun R) (hRSupp R) (hRFun_eq_zero_of_notMem R)⟩

lemma hR_norm_sq_ge (R : ℕ) : (R : ℝ) ≤ ‖hR R‖ ^ 2 := by
  classical
  have hsplit := norm_sq_split (hR R)
  have hNW : 0 ≤ NW (hR R) := tsum_nonneg fun _ => sq_nonneg _
  have hNE : 0 ≤ NE (hR R) := tsum_nonneg fun _ => sq_nonneg _
  let SB := (Finset.Icc 1 R).biUnion blackLevel
  have hleNU : ∑ u ∈ SB, ‖(hR R) (V.black u)‖ ^ 2 ≤ NU (hR R) :=
    (summable_black (hR R)).sum_le_tsum SB (fun _ _ => sq_nonneg _)
  have hdisj : (Finset.Icc 1 R : Set ℕ).PairwiseDisjoint blackLevel := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro u h1 h2
    exact hne (((mem_blackLevel_iff k₁ u).mp h1).symm.trans ((mem_blackLevel_iff k₂ u).mp h2))
  have hsum : ∑ u ∈ SB, ‖(hR R) (V.black u)‖ ^ 2 = (R : ℝ) * (140 / 136 : ℝ) := by
    rw [Finset.sum_biUnion hdisj]
    calc
      ∑ k ∈ Finset.Icc 1 R, ∑ u ∈ blackLevel k, ‖(hR R) (V.black u)‖ ^ 2
          = ∑ k ∈ Finset.Icc 1 R, ∑ u ∈ blackLevel k, (1 / 136 : ℝ) ^ k := by
            refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun u hu => ?_
            have hk1 : 1 ≤ k ∧ k ≤ R := Finset.mem_Icc.mp hk
            have hul : lvlB u = k := (mem_blackLevel_iff k u).mp hu
            have hv : (hR R) (V.black u) = z6 ^ k := by
              change hRFun R (V.black u) = z6 ^ k
              dsimp [hRFun, valB]; rw [hul, if_pos hk1]
            rw [hv, z6_pow_norm_sq]
      _ = ∑ k ∈ Finset.Icc 1 R, (140 / 136 : ℝ) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
            rw [Finset.sum_const, card_blackLevel k hk1, nsmul_eq_mul]
            have hpow : (136 : ℝ) ^ (k - 1) * (1 / 136 : ℝ) ^ k = (1 / 136 : ℝ) := by
              cases k with
              | zero => exact False.elim (by omega)
              | succ m =>
                rw [Nat.add_sub_cancel, pow_succ']
                field_simp
                rw [← mul_pow, mul_one_div_cancel (by norm_num : (136 : ℝ) ≠ 0), one_pow]
            push_cast
            nlinarith [hpow]
      _ = (R : ℝ) * (140 / 136 : ℝ) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            simp
  have hR_nonneg : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  nlinarith

lemma valB_norm_le_one (R k : ℕ) : ‖valB R k‖ ≤ 1 := by
  dsimp [valB]; split_ifs
  · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) z6_norm_le_one
  · norm_num

lemma valW_norm_le_one (R k : ℕ) : ‖valW R k‖ ≤ 1 := by
  dsimp [valW]; split_ifs
  · rw [norm_div, Complex.norm_ofNat]
    have h1 : ‖z6 ^ k‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) z6_norm_le_one
    have h2 : ‖z6 ^ (k + 1)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) z6_norm_le_one
    have htri := norm_add_le (z6 ^ k) (4 * z6 ^ (k + 1))
    have h4 : ‖(4 : ℂ) * z6 ^ (k + 1)‖ ≤ 4 := by rw [norm_mul, Complex.norm_ofNat]; linarith
    linarith
  · norm_num

lemma S6_err_bound (R : ℕ) (hR2 : 2 ≤ R) :
    ‖(algebraMap ℂ (lp (fun _ : V => ℂ) 2 →L[ℂ] lp (fun _ : V => ℂ) 2) (6 : ℂ) - A) (hR R)‖ ^ 2 ≤
      50000 := by
  classical
  let S6 := algebraMap ℂ (lp (fun _ : V => ℂ) 2 →L[ℂ] lp (fun _ : V => ℂ) 2) (6 : ℂ) - A
  let f := S6 (hR R)
  have hf_eq : ∀ v : V, f v = (6 : ℂ) * (hR R) v - A (hR R) v := fun v => by
    have hsmul : S6 (hR R) = (6 : ℂ) • hR R - A (hR R) := by
      dsimp [S6]
      rw [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self]
    change (S6 (hR R)) v = _
    rw [hsmul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hf_edge : ∀ w : Word, f (V.edge w) = 0 := fun w => by
    rw [hf_eq, A_apply_edge]
    change (6 : ℂ) * hRFun R (V.edge w) - (hRFun R (V.black (stripA w)) + hRFun R (V.white (stripB w))) = 0
    dsimp [hRFun]; ring
  have hf_white_eq : ∀ v : WhiteWord, f (V.white v) =
      (31 * valW R (lvlW v) - (valB R (lvlW v) + 4 * valB R (lvlW v + 1))) / 6 := fun v => by
    rw [hf_eq, A_apply_white]
    have he : ∀ w : Word, (hR R) (V.edge w) = (valB R (lvlB (stripA w)) + valW R (lvlW (stripB w))) / 6 :=
      fun _ => rfl
    simp_rw [he, ← Finset.sum_div]
    rw [sum_nbrsWhite_lvl v (fun kB kW => valB R kB + valW R kW)]
    change (6 : ℂ) * valW R (lvlW v) - _ = _
    ring
  have hf_white_zero : ∀ v : WhiteWord, lvlW v ≠ 0 → lvlW v ≠ R → f (V.white v) = 0 := by
    intro v h0 hRne
    rw [hf_white_eq]
    by_cases hlt : lvlW v < R
    · have hk1 : 1 ≤ lvlW v ∧ lvlW v < R := ⟨by omega, hlt⟩
      have hb1 : 1 ≤ lvlW v ∧ lvlW v ≤ R := ⟨by omega, by omega⟩
      have hb2 : 1 ≤ lvlW v + 1 ∧ lvlW v + 1 ≤ R := ⟨by omega, by omega⟩
      dsimp [valW, valB]
      rw [if_pos hk1, if_pos hb1, if_pos hb2]
      ring
    · have hgt : R < lvlW v := by omega
      dsimp [valW, valB]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      ring
  have hf_black_zero : ∀ u : BlackWord, lvlB u ≠ 0 → lvlB u ≠ 1 → lvlB u ≠ R → f (V.black u) = 0 := by
    intro u h0 h1 hRne
    rw [hf_eq, A_apply_black]
    have he : ∀ w : Word, (hR R) (V.edge w) = (valB R (lvlB (stripA w)) + valW R (lvlW (stripB w))) / 6 :=
      fun _ => rfl
    simp_rw [he, ← Finset.sum_div]
    rw [sum_nbrsBlack_lvl u (by omega) (fun kB kW => valB R kB + valW R kW)]
    change (6 : ℂ) * valB R (lvlB u) - _ = 0
    by_cases hlt : lvlB u < R
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, lvlB u = m + 2 := ⟨lvlB u - 2, by omega⟩
      have hb : 1 ≤ lvlB u ∧ lvlB u ≤ R := ⟨by omega, by omega⟩
      have hw1 : 1 ≤ lvlB u - 1 ∧ lvlB u - 1 < R := ⟨by omega, by omega⟩
      have hw2 : 1 ≤ lvlB u ∧ lvlB u < R := ⟨by omega, hlt⟩
      dsimp [valB, valW]
      rw [if_pos hb, if_pos hw1, if_pos hw2, hm]
      have hm1 : m + 2 - 1 = m + 1 := by omega
      rw [hm1]
      have hzpow : z6 ^ (m + 1) + 38 * z6 ^ (m + 2) + 136 * z6 ^ (m + 3) = 31 * z6 ^ (m + 2) := by
        have hfac : z6 ^ (m + 1) + 38 * z6 ^ (m + 2) + 136 * z6 ^ (m + 3) - 31 * z6 ^ (m + 2) =
            z6 ^ (m + 1) * (136 * z6 ^ 2 + 7 * z6 + 1) := by ring
        rw [z6_sq_eq, mul_zero] at hfac
        exact sub_eq_zero.mp hfac
      linear_combination -(1 / 186 : ℂ) * hzpow
    · have hgt : R < lvlB u := by omega
      dsimp [valB, valW]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      ring
  let SW0 := whiteLevel 0
  let SWR := whiteLevel R
  let SB0 := blackLevel 0
  let SB1 := blackLevel 1
  let SBR := blackLevel R
  let E : Finset V := (SW0 ∪ SWR).image V.white ∪ (SB0 ∪ SB1 ∪ SBR).image V.black
  have hf_supp : ∀ v ∉ E, f v = 0 := by
    intro v hv
    simp only [E, Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hv
    rcases hv with ⟨hw, hb⟩
    cases v with
    | edge w => exact hf_edge w
    | white u =>
      by_cases h0 : lvlW u = 0
      · exact False.elim (hw u (Or.inl ((mem_whiteLevel_iff 0 u).mpr h0)) rfl)
      · by_cases hR : lvlW u = R
        · exact False.elim (hw u (Or.inr ((mem_whiteLevel_iff R u).mpr hR)) rfl)
        · exact hf_white_zero u h0 hR
    | black u =>
      by_cases h0 : lvlB u = 0
      · exact False.elim (hb u (Or.inl (Or.inl ((mem_blackLevel_iff 0 u).mpr h0))) rfl)
      · by_cases h1 : lvlB u = 1
        · exact False.elim (hb u (Or.inl (Or.inr ((mem_blackLevel_iff 1 u).mpr h1))) rfl)
        · by_cases hR : lvlB u = R
          · exact False.elim (hb u (Or.inr ((mem_blackLevel_iff R u).mpr hR)) rfl)
          · exact hf_black_zero u h0 h1 hR
  have hnorm_sum : ‖f‖ ^ 2 = ∑ v ∈ E, ‖f v‖ ^ 2 := by
    rw [lp_norm_sq_eq_tsum]
    exact tsum_eq_sum fun v hv => by rw [hf_supp v hv, norm_zero, zero_pow (by norm_num)]
  have sum_union_le : ∀ {α : Type} [DecidableEq α] (s t : Finset α) (g : α → ℝ),
      (∀ x, 0 ≤ g x) → ∑ x ∈ s ∪ t, g x ≤ ∑ x ∈ s, g x + ∑ x ∈ t, g x := by
    intro α _ s t g hg
    have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := g)
    have hnonneg : 0 ≤ ∑ x ∈ s ∩ t, g x := Finset.sum_nonneg fun x _ => hg x
    linarith
  have hle_split : ∑ v ∈ E, ‖f v‖ ^ 2 ≤
      ∑ u ∈ SW0, ‖f (V.white u)‖ ^ 2 + ∑ u ∈ SWR, ‖f (V.white u)‖ ^ 2 +
      ∑ u ∈ SB0, ‖f (V.black u)‖ ^ 2 + ∑ u ∈ SB1, ‖f (V.black u)‖ ^ 2 +
      ∑ u ∈ SBR, ‖f (V.black u)‖ ^ 2 := by
    have h1 := sum_union_le ((SW0 ∪ SWR).image V.white) ((SB0 ∪ SB1 ∪ SBR).image V.black)
      (fun v => ‖f v‖ ^ 2) (fun _ => sq_nonneg _)
    have h2 : ∑ v ∈ (SW0 ∪ SWR).image V.white, ‖f v‖ ^ 2 =
        ∑ u ∈ SW0 ∪ SWR, ‖f (V.white u)‖ ^ 2 :=
      Finset.sum_image (fun _ _ _ _ h => by injection h)
    have h3 : ∑ v ∈ (SB0 ∪ SB1 ∪ SBR).image V.black, ‖f v‖ ^ 2 =
        ∑ u ∈ SB0 ∪ SB1 ∪ SBR, ‖f (V.black u)‖ ^ 2 :=
      Finset.sum_image (fun _ _ _ _ h => by injection h)
    have h4 := sum_union_le SW0 SWR (fun u => ‖f (V.white u)‖ ^ 2) (fun _ => sq_nonneg _)
    have h5a := sum_union_le (SB0 ∪ SB1) SBR (fun u => ‖f (V.black u)‖ ^ 2) (fun _ => sq_nonneg _)
    have h5b := sum_union_le SB0 SB1 (fun u => ‖f (V.black u)‖ ^ 2) (fun _ => sq_nonneg _)
    linarith
  have hW_pt : ∀ v : WhiteWord, ‖f (V.white v)‖ ^ 2 ≤ 36 := fun v => by
    rw [hf_white_eq, norm_div, Complex.norm_ofNat]
    have h1 := valW_norm_le_one R (lvlW v)
    have h2 := valB_norm_le_one R (lvlW v)
    have h3 := valB_norm_le_one R (lvlW v + 1)
    have htri : ‖31 * valW R (lvlW v) - (valB R (lvlW v) + 4 * valB R (lvlW v + 1))‖ ≤ 36 := by
      have t1 := norm_sub_le (31 * valW R (lvlW v)) (valB R (lvlW v) + 4 * valB R (lvlW v + 1))
      have t2 := norm_add_le (valB R (lvlW v)) (4 * valB R (lvlW v + 1))
      have h31 : ‖(31 : ℂ) * valW R (lvlW v)‖ ≤ 31 := by rw [norm_mul, Complex.norm_ofNat]; linarith
      have h4 : ‖(4 : ℂ) * valB R (lvlW v + 1)‖ ≤ 4 := by rw [norm_mul, Complex.norm_ofNat]; linarith
      linarith
    have hle : ‖31 * valW R (lvlW v) - (valB R (lvlW v) + 4 * valB R (lvlW v + 1))‖ / 6 ≤ 6 := by linarith
    have hsq := pow_le_pow_left₀ (by positivity) hle 2
    norm_num at hsq
    exact hsq
  have hSWR_pt : ∀ v ∈ SWR, ‖f (V.white v)‖ ^ 2 ≤ (1 / 136 : ℝ) ^ R := fun v hv => by
    have hvl : lvlW v = R := (mem_whiteLevel_iff R v).mp hv
    rw [hf_white_eq, hvl]
    have hwR : valW R R = 0 := by dsimp [valW]; rw [if_neg (by omega)]
    have hbR1 : valB R (R + 1) = 0 := by dsimp [valB]; rw [if_neg (by omega)]
    have hbR : valB R R = z6 ^ R := by dsimp [valB]; rw [if_pos ⟨by omega, le_rfl⟩]
    rw [hwR, hbR1, hbR, mul_zero, zero_sub, mul_zero, add_zero, norm_div, norm_neg,
      Complex.norm_ofNat, div_pow, z6_pow_norm_sq]
    have hpos : (0 : ℝ) ≤ (1 / 136 : ℝ) ^ R := by positivity
    linarith
  have hB_pt : ∀ u : BlackWord, ‖f (V.black u)‖ ^ 2 ≤ 324 := fun u => by
    rw [hf_eq, A_apply_black]
    have h6 : ‖(6 : ℂ) * (hR R) (V.black u)‖ ≤ 6 := by
      rw [norm_mul, Complex.norm_ofNat]
      have := valB_norm_le_one R (lvlB u)
      change 6 * ‖valB R (lvlB u)‖ ≤ 6; linarith
    have he : ∀ w : Word, ‖(hR R) (V.edge w)‖ ≤ 1 / 3 := fun w => by
      change ‖(valB R (lvlB (stripA w)) + valW R (lvlW (stripB w))) / 6‖ ≤ 1 / 3
      rw [norm_div, Complex.norm_ofNat]
      have := norm_add_le (valB R (lvlB (stripA w))) (valW R (lvlW (stripB w)))
      have := valB_norm_le_one R (lvlB (stripA w))
      have := valW_norm_le_one R (lvlW (stripB w))
      linarith
    have hA : ‖∑ w ∈ nbrsBlack u, (hR R) (V.edge w)‖ ≤ 35 / 3 := by
      have hs := norm_sum_le (nbrsBlack u) (fun w => (hR R) (V.edge w))
      have hle : ∑ w ∈ nbrsBlack u, ‖(hR R) (V.edge w)‖ ≤ ∑ _w ∈ nbrsBlack u, (1 / 3 : ℝ) :=
        Finset.sum_le_sum fun w _ => he w
      rw [Finset.sum_const, card_nbrsBlack, nsmul_eq_mul] at hle
      linarith
    have htri := (norm_sub_le ((6 : ℂ) * (hR R) (V.black u)) (∑ w ∈ nbrsBlack u, (hR R) (V.edge w))).trans
      (add_le_add h6 hA)
    have hle18 : ‖(6 : ℂ) * (hR R) (V.black u) - ∑ w ∈ nbrsBlack u, (hR R) (V.edge w)‖ ≤ 18 := by linarith
    nlinarith [norm_nonneg ((6 : ℂ) * (hR R) (V.black u) - ∑ w ∈ nbrsBlack u, (hR R) (V.edge w))]
  have hSBR_pt : ∀ u ∈ SBR, ‖f (V.black u)‖ ^ 2 ≤ 100 * (1 / 136 : ℝ) ^ R := fun u hu => by
    have hul : lvlB u = R := (mem_blackLevel_iff R u).mp hu
    rw [hf_eq, A_apply_black]
    have he : ∀ w : Word, (hR R) (V.edge w) = (valB R (lvlB (stripA w)) + valW R (lvlW (stripB w))) / 6 :=
      fun _ => rfl
    simp_rw [he, ← Finset.sum_div]
    rw [sum_nbrsBlack_lvl u (by omega) (fun kB kW => valB R kB + valW R kW)]
    have hvalB_eq : (hR R) (V.black u) = valB R (lvlB u) := rfl
    rw [hvalB_eq, hul]
    have hBR : valB R R = z6 ^ R := by dsimp [valB]; rw [if_pos ⟨by omega, le_rfl⟩]
    have hWR : valW R R = 0 := by dsimp [valW]; rw [if_neg (by omega)]
    have hWR1 : valW R (R - 1) = (z6 ^ (R - 1) + 4 * z6 ^ R) / 31 := by
      dsimp [valW]; rw [if_pos ⟨by omega, by omega⟩, Nat.sub_add_cancel (by omega)]
    rw [hBR, hWR, hWR1]
    have hsimpl : (6 : ℂ) * z6 ^ R - ((z6 ^ R + (z6 ^ (R - 1) + 4 * z6 ^ R) / 31) + 34 * (z6 ^ R + 0)) / 6 =
        (27 * z6 ^ R - z6 ^ (R - 1)) / 186 := by ring
    rw [hsimpl, norm_div, Complex.norm_ofNat]
    have hnormR : ‖z6 ^ (R - 1)‖ = ‖z6 ^ R‖ / ‖z6‖ := by
      have hne : ‖z6‖ ≠ 0 := by
        intro h0; have := z6_norm_sq; rw [h0] at this; norm_num at this
      have hpow : z6 ^ R = z6 * z6 ^ (R - 1) := by
        cases R with
        | zero => exact False.elim (by omega)
        | succ m => rw [Nat.add_sub_cancel, pow_succ']
      rw [hpow, norm_mul, mul_div_cancel_left₀ _ hne]
    have hinv : 1 / ‖z6‖ ≤ 12 := by
      have hne : 0 < ‖z6‖ := by
        by_contra hle
        have h0 : ‖z6‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
        have := z6_norm_sq; rw [h0] at this; norm_num at this
      have hsq : 1 ≤ 144 * ‖z6‖ ^ 2 := by rw [z6_norm_sq]; norm_num
      have hmul12 : 1 ≤ 12 * ‖z6‖ := by nlinarith [norm_nonneg z6]
      exact (div_le_iff₀ hne).mpr hmul12
    have htri : ‖27 * z6 ^ R - z6 ^ (R - 1)‖ ≤ 39 * ‖z6 ^ R‖ := by
      have t1 := norm_sub_le (27 * z6 ^ R) (z6 ^ (R - 1))
      have t27 : ‖(27 : ℂ) * z6 ^ R‖ = 27 * ‖z6 ^ R‖ := by rw [norm_mul, Complex.norm_ofNat]
      have t2 : ‖z6 ^ (R - 1)‖ ≤ 12 * ‖z6 ^ R‖ := by
        rw [hnormR, div_eq_mul_one_div, mul_comm]
        exact mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
      linarith
    have hdiv : ‖27 * z6 ^ R - z6 ^ (R - 1)‖ / 186 ≤ 10 * ‖z6 ^ R‖ := by
      nlinarith [norm_nonneg (z6 ^ R)]
    have hsq : (‖27 * z6 ^ R - z6 ^ (R - 1)‖ / 186) ^ 2 ≤ (10 * ‖z6 ^ R‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hdiv 2
    rw [mul_pow, z6_pow_norm_sq] at hsq
    linarith
  have sW0 : ∑ u ∈ SW0, ‖f (V.white u)‖ ^ 2 ≤ 35 * 36 := by
    have h := Finset.sum_le_sum (s := SW0) fun u _ => hW_pt u
    rw [Finset.sum_const, card_whiteLevel 0, nsmul_eq_mul] at h
    simpa using h
  have sWR : ∑ u ∈ SWR, ‖f (V.white u)‖ ^ 2 ≤ 35 := by
    have h := Finset.sum_le_sum hSWR_pt
    rw [Finset.sum_const, card_whiteLevel R, nsmul_eq_mul] at h
    have hpow : (35 : ℝ) * (136 : ℝ) ^ R * (1 / 136 : ℝ) ^ R = 35 := by
      rw [mul_assoc, ← mul_pow, mul_one_div_cancel (by norm_num : (136 : ℝ) ≠ 0), one_pow, mul_one]
    push_cast at h
    linarith
  have sB0 : ∑ u ∈ SB0, ‖f (V.black u)‖ ^ 2 ≤ 324 := by
    have h := Finset.sum_le_sum (s := SB0) fun u _ => hB_pt u
    have hcard : SB0.card = 1 := by dsimp [SB0, blackLevel]; simp
    rw [Finset.sum_const, hcard, one_nsmul] at h
    exact h
  have sB1 : ∑ u ∈ SB1, ‖f (V.black u)‖ ^ 2 ≤ 140 * 324 := by
    have h := Finset.sum_le_sum (s := SB1) fun u _ => hB_pt u
    rw [Finset.sum_const, card_blackLevel 1 (le_refl 1), nsmul_eq_mul] at h
    simpa using h
  have sBR : ∑ u ∈ SBR, ‖f (V.black u)‖ ^ 2 ≤ 200 := by
    have h := Finset.sum_le_sum hSBR_pt
    rw [Finset.sum_const, card_blackLevel R (by omega), nsmul_eq_mul] at h
    have hpow : (140 : ℝ) * (136 : ℝ) ^ (R - 1) * (100 * (1 / 136 : ℝ) ^ R) = 14000 / 136 := by
      cases R with
      | zero => exact False.elim (by omega)
      | succ m =>
        rw [Nat.add_sub_cancel, pow_succ', one_div, inv_pow]
        have hne : (136 : ℝ) ^ m ≠ 0 := by positivity
        field_simp
        ring
    push_cast at h
    linarith
  linarith

lemma six_mem_spectrum : (6 : ℂ) ∈ spectrum ℂ A := by
  rw [spectrum.mem_iff]
  intro hunit
  rcases hunit with ⟨u, hu⟩
  let S6 : lp (fun _ : V => ℂ) 2 →L[ℂ] lp (fun _ : V => ℂ) 2 :=
    algebraMap ℂ (lp (fun _ : V => ℂ) 2 →L[ℂ] lp (fun _ : V => ℂ) 2) (6 : ℂ) - A
  let T : lp (fun _ : V => ℂ) 2 →L[ℂ] lp (fun _ : V => ℂ) 2 := (u⁻¹ : _)
  have hu' : (u : lp (fun _ : V => ℂ) 2 →L[ℂ] lp (fun _ : V => ℂ) 2) = S6 := hu
  have hTS : T * S6 = 1 := by rw [← hu']; exact Units.inv_mul u
  let R : ℕ := Nat.ceil (50000 * ‖T‖ ^ 2) + 2
  have hR2 : 2 ≤ R := by omega
  have hR_gt : 50000 * ‖T‖ ^ 2 < (R : ℝ) := by
    have hceil : 50000 * ‖T‖ ^ 2 ≤ (Nat.ceil (50000 * ‖T‖ ^ 2) : ℝ) := Nat.le_ceil _
    have hcast : (R : ℝ) = (Nat.ceil (50000 * ‖T‖ ^ 2) : ℝ) + 2 := by
      dsimp [R]; push_cast; ring
    linarith
  have hinv_eq : T (S6 (hR R)) = hR R := by
    change (T * S6) (hR R) = hR R
    rw [hTS, one_apply_eq_self]
  have hnorm_le : ‖hR R‖ ≤ ‖T‖ * ‖S6 (hR R)‖ := by
    calc
      ‖hR R‖ = ‖T (S6 (hR R))‖ := by rw [hinv_eq]
      _ ≤ ‖T‖ * ‖S6 (hR R)‖ := T.le_opNorm _
  have hsq_le : ‖hR R‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖S6 (hR R)‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    rwa [mul_pow] at h1
  have hlow := hR_norm_sq_ge R
  have herr := S6_err_bound R hR2
  have hT2 : 0 ≤ ‖T‖ ^ 2 := sq_nonneg _
  have hupper : ‖T‖ ^ 2 * ‖S6 (hR R)‖ ^ 2 ≤ ‖T‖ ^ 2 * 50000 :=
    mul_le_mul_of_nonneg_left herr hT2
  linarith

-- Part 5: Separating 4 connected components of spectrum ℂ A

lemma components_ne_of_sep {x y : ℂ} (hx : x ∈ spectrum ℂ A) (hy : y ∈ spectrum ℂ A)
    {c : ℝ} (hc : (c : ℂ) ∉ spectrum ℂ A) (hxc : x.re < c) (hcy : c < y.re) :
    ConnectedComponents.mk (⟨x, hx⟩ : spectrum ℂ A) ≠
      ConnectedComponents.mk (⟨y, hy⟩ : spectrum ℂ A) := by
  intro heq
  have hmem_cc : (⟨y, hy⟩ : spectrum ℂ A) ∈ connectedComponent (⟨x, hx⟩ : spectrum ℂ A) := by
    have hcc : connectedComponent (⟨x, hx⟩ : spectrum ℂ A) =
        connectedComponent (⟨y, hy⟩ : spectrum ℂ A) :=
      Quotient.exact heq
    rw [hcc]
    exact mem_connectedComponent
  let K : Set ℂ := Subtype.val '' connectedComponent (⟨x, hx⟩ : spectrum ℂ A)
  have hK_pre : IsPreconnected K :=
    isPreconnected_connectedComponent.image Subtype.val continuous_subtype_val.continuousOn
  let U : Set ℂ := { z : ℂ | z.re < c }
  let W : Set ℂ := { z : ℂ | c < z.re }
  have hU_open : IsOpen U := isOpen_lt Complex.continuous_re continuous_const
  have hW_open : IsOpen W := isOpen_lt continuous_const Complex.continuous_re
  have hUW_disj : Disjoint U W := Set.disjoint_left.mpr fun z hzU hzW => by
    have hz1 : z.re < c := hzU
    have hz2 : c < z.re := hzW
    linarith
  have hKUW : K ⊆ U ∪ W := by
    rintro z ⟨⟨w, hw⟩, _, rfl⟩
    have hw_real := A_isSelfAdjoint.mem_spectrum_eq_re hw
    have hne : w.re ≠ c := by
      intro hceq
      apply hc
      rw [← hceq, ← hw_real]
      exact hw
    rcases lt_trichotomy w.re c with hlt | hceq | hgt
    · exact Or.inl hlt
    · exact False.elim (hne hceq)
    · exact Or.inr hgt
  have hKU_ne : (K ∩ U).Nonempty :=
    ⟨x, ⟨⟨⟨x, hx⟩, mem_connectedComponent, rfl⟩, hxc⟩⟩
  have hK_sub_U : K ⊆ U :=
    hK_pre.subset_left_of_subset_union hU_open hW_open hUW_disj hKUW hKU_ne
  have hyK : y ∈ K := ⟨⟨y, hy⟩, hmem_cc, rfl⟩
  have hyU : y.re < c := hK_sub_U hyK
  linarith

lemma spectrum_gt_three_components :
    3 < ENat.card (ConnectedComponents (spectrum ℂ A)) := by
  have h6 : (6 : ℂ) ∈ spectrum ℂ A := six_mem_spectrum
  have hn6 : (-6 : ℂ) ∈ spectrum ℂ A := by
    simpa [Complex.ofReal_neg] using (spectrum_neg_iff 6).mp h6
  have hs5 : (Real.sqrt 5 : ℂ) ∈ spectrum ℂ A := sqrt_five_mem_spectrum
  have hns5 : (-Real.sqrt 5 : ℂ) ∈ spectrum ℂ A := by
    simpa [Complex.ofReal_neg] using (spectrum_neg_iff (Real.sqrt 5)).mp hs5
  have hm3 : (-3 : ℂ) ∉ spectrum ℂ A := by
    simpa using not_mem_spectrum_gap (-3) (Or.inr (Or.inl rfl))
  have hm1 : (-1 : ℂ) ∉ spectrum ℂ A := by
    simpa using not_mem_spectrum_gap (-1) (Or.inr (Or.inr (Or.inr rfl)))
  have hp1 : (1 : ℂ) ∉ spectrum ℂ A := not_mem_spectrum_gap 1 (Or.inr (Or.inr (Or.inl rfl)))
  have hp3 : (3 : ℂ) ∉ spectrum ℂ A := not_mem_spectrum_gap 3 (Or.inl rfl)
  have hlt1 : 1 < Real.sqrt 5 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt3 : Real.sqrt 5 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  let pts : Fin 4 → spectrum ℂ A := ![⟨-6, hn6⟩, ⟨-Real.sqrt 5, hns5⟩, ⟨Real.sqrt 5, hs5⟩, ⟨6, h6⟩]
  have hinj : Function.Injective (fun i : Fin 4 => ConnectedComponents.mk (pts i)) := by
    have hsep : ∀ {i j : Fin 4}, i < j →
        ConnectedComponents.mk (pts i) ≠ ConnectedComponents.mk (pts j) := by
      intro i j hlt
      rcases i with ⟨i, hi⟩
      rcases j with ⟨j, hj⟩
      have hlt' : i < j := hlt
      interval_cases i <;> interval_cases j <;> try exact False.elim (by omega)
      all_goals (dsimp [pts]; first
        | exact components_ne_of_sep hn6 hns5 (c := -3) (by simpa using hm3) (by norm_num) (by simp; linarith)
        | exact components_ne_of_sep hn6 hs5 (c := -3) (by simpa using hm3) (by norm_num) (by simp; linarith)
        | exact components_ne_of_sep hn6 h6 (c := -3) (by simpa using hm3) (by norm_num) (by norm_num)
        | exact components_ne_of_sep hns5 hs5 (c := 1) (by simpa using hp1) (by simp; linarith) (by simp; linarith)
        | exact components_ne_of_sep hns5 h6 (c := 1) (by simpa using hp1) (by simp; linarith) (by norm_num)
        | exact components_ne_of_sep hs5 h6 (c := 3) (by simpa using hp3) (by simp; linarith) (by norm_num))
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact False.elim (hsep hlt hij)
    · rfl
    · exact False.elim (hsep hgt hij.symm)
  have hcard : (4 : ℕ∞) ≤ ENat.card (ConnectedComponents (spectrum ℂ A)) := by
    have h4 : (4 : ℕ∞) = ENat.card (Fin 4) := by simp
    rw [h4]
    exact ENat.card_le_card_of_injective hinj
  exact lt_of_lt_of_le (by norm_num : (3 : ℕ∞) < 4) hcard

end OMA.P_mo_347447

theorem OMA.solution : type_of% @OMA.S_mo_347447.main :=
  ⟨OMA.P_mo_347447.V, OMA.P_mo_347447.T, OMA.P_mo_347447.A,
    OMA.P_mo_347447.infinite_V, OMA.P_mo_347447.T_isTree,
    OMA.P_mo_347447.finite_orbits, OMA.P_mo_347447.A_apply_eq,
    OMA.P_mo_347447.spectrum_gt_three_components⟩
