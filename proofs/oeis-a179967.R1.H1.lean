import OMAReductions.R_oeis_a179967_R1
import Mathlib

-- Step oeis-a179967.R1.H1: hypothesis H1 of reduction oeis-a179967.R1
-- Credit: @chrisneeley

namespace A179967Proof

/-! ### 1. Colors, Pair Types, and States -/

inductive Color where
  | A | B | C
  deriving DecidableEq, Repr

def Color.toNat : Color → ℕ
  | .A => 0
  | .B => 1
  | .C => 2

instance : LE Color where
  le c1 c2 := c1.toNat ≤ c2.toNat

instance : DecidableRel (· ≤ · : Color → Color → Prop) :=
  fun c1 c2 => inferInstanceAs (Decidable (c1.toNat ≤ c2.toNat))

lemma Color.le_refl (c : Color) : c ≤ c := Nat.le_refl _

lemma Color.le_total (c1 c2 : Color) : c1 ≤ c2 ∨ c2 ≤ c1 := by
  cases c1 <;> cases c2 <;> decide

lemma Color.le_antisymm {c1 c2 : Color} (h1 : c1 ≤ c2) (h2 : c2 ≤ c1) : c1 = c2 := by
  cases c1 <;> cases c2 <;> first | rfl | exact absurd h1 (by decide) | exact absurd h2 (by decide)

inductive PairType where
  | AA | AB | AC | BB | BC | CC
  deriving DecidableEq, Repr

def allPairTypes : Finset PairType := {.AA, .AB, .AC, .BB, .BC, .CC}

lemma mem_allPairTypes (pt : PairType) : pt ∈ allPairTypes := by
  cases pt <;> decide

def PairType.fst : PairType → Color
  | .AA | .AB | .AC => .A
  | .BB | .BC => .B
  | .CC => .C

def PairType.snd : PairType → Color
  | .AA => .A
  | .AB | .BB => .B
  | .AC | .BC | .CC => .C

def PairType.isSame : PairType → Bool
  | .AA | .BB | .CC => true
  | .AB | .AC | .BC => false

def mkPair (c1 c2 : Color) : PairType :=
  match c1, c2 with
  | .A, .A => .AA
  | .A, .B | .B, .A => .AB
  | .A, .C | .C, .A => .AC
  | .B, .B => .BB
  | .B, .C | .C, .B => .BC
  | .C, .C => .CC

lemma mkPair_fst_snd (pt : PairType) : mkPair pt.fst pt.snd = pt := by
  cases pt <;> rfl

lemma fst_mkPair_of_le {c1 c2 : Color} (h : c1 ≤ c2) : (mkPair c1 c2).fst = c1 := by
  cases c1 <;> cases c2 <;> first | rfl | exact absurd h (by decide)

lemma snd_mkPair_of_le {c1 c2 : Color} (h : c1 ≤ c2) : (mkPair c1 c2).snd = c2 := by
  cases c1 <;> cases c2 <;> first | rfl | exact absurd h (by decide)

lemma isSame_iff (pt : PairType) : pt.isSame = true ↔ pt.fst = pt.snd := by
  cases pt <;> decide

structure St where
  aa : ℕ
  ab : ℕ
  ac : ℕ
  bb : ℕ
  bc : ℕ
  cc : ℕ
  deriving DecidableEq, Repr

def St.get (s : St) : PairType → ℕ
  | .AA => s.aa
  | .AB => s.ab
  | .AC => s.ac
  | .BB => s.bb
  | .BC => s.bc
  | .CC => s.cc

def St.inc (s : St) : PairType → St
  | .AA => { s with aa := s.aa + 1 }
  | .AB => { s with ab := s.ab + 1 }
  | .AC => { s with ac := s.ac + 1 }
  | .BB => { s with bb := s.bb + 1 }
  | .BC => { s with bc := s.bc + 1 }
  | .CC => { s with cc := s.cc + 1 }

def St.dec (s : St) : PairType → St
  | .AA => { s with aa := s.aa - 1 }
  | .AB => { s with ab := s.ab - 1 }
  | .AC => { s with ac := s.ac - 1 }
  | .BB => { s with bb := s.bb - 1 }
  | .BC => { s with bc := s.bc - 1 }
  | .CC => { s with cc := s.cc - 1 }

lemma St.ext_get {s1 s2 : St} (h : ∀ pt, s1.get pt = s2.get pt) : s1 = s2 := by
  cases s1; cases s2
  have hAA := h .AA; have hAB := h .AB; have hAC := h .AC
  have hBB := h .BB; have hBC := h .BC; have hCC := h .CC
  simp only [St.get] at hAA hAB hAC hBB hBC hCC
  subst hAA; subst hAB; subst hAC; subst hBB; subst hBC; subst hCC; rfl

lemma St.get_inc (s : St) (p q : PairType) :
    (s.inc p).get q = if p = q then s.get q + 1 else s.get q := by
  cases p <;> cases q <;> rfl

lemma St.get_dec (s : St) (p q : PairType) :
    (s.dec p).get q = if p = q then s.get q - 1 else s.get q := by
  cases p <;> cases q <;> rfl

/-! ### 2. The Graph G_n and Vertex Coloring -/

def adj (n : ℕ) (u v : Fin (2 * n + 9)) : Prop :=
  (n : ℤ) < |(u.val : ℤ) - (v.val : ℤ)|

instance (n : ℕ) : DecidableRel (adj n) := fun u v =>
  inferInstanceAs (Decidable ((n : ℤ) < |(u.val : ℤ) - (v.val : ℤ)|))

lemma adj_symm (n : ℕ) {u v : Fin (2 * n + 9)} (h : adj n u v) : adj n v u := by
  unfold adj at *; rwa [abs_sub_comm]

lemma adj_irrefl (n : ℕ) (u : Fin (2 * n + 9)) : ¬ adj n u u := by
  unfold adj; simp

def vcol (n : ℕ) (v : Fin (2 * n + 9)) : Color :=
  if v.val < n + 1 then .A
  else if v.val < 2 * n + 2 then .B
  else .C

lemma adj_iff (n : ℕ) {u v : Fin (2 * n + 9)} :
    adj n u v ↔ (u.val + n + 1 ≤ v.val ∨ v.val + n + 1 ≤ u.val) := by
  unfold adj
  constructor
  · intro h
    rcases le_total (u.val : ℤ) (v.val : ℤ) with hle | hle
    · left; rw [abs_of_nonpos (sub_nonpos.mpr hle)] at h; omega
    · right; rw [abs_of_nonneg (sub_nonneg.mpr hle)] at h; omega
  · rintro (h | h)
    · rw [abs_of_nonpos (by omega)]; omega
    · rw [abs_of_nonneg (by omega)]; omega

/-! ### 3. Valid Paths, Canonical Paths, and Fintype -/

def ValidPath (n : ℕ) (l : List (Fin (2 * n + 9))) : Prop :=
  l ≠ [] ∧ l.Nodup ∧ l.IsChain (adj n)

lemma validPath_reverse {n : ℕ} {l : List (Fin (2 * n + 9))} (h : ValidPath n l) :
    ValidPath n l.reverse := by
  rcases h with ⟨hne, hnd, hch⟩
  refine ⟨by simp [hne], List.nodup_reverse.mpr hnd, ?_⟩
  rw [List.isChain_reverse]
  exact hch.imp (fun _ _ h => adj_symm n h)

def headCol (n : ℕ) (l : List (Fin (2 * n + 9))) (h : l ≠ []) : Color :=
  vcol n (l.head h)

def lastCol (n : ℕ) (l : List (Fin (2 * n + 9))) (h : l ≠ []) : Color :=
  vcol n (l.getLast h)

lemma headCol_eq {n : ℕ} {l1 l2 : List (Fin (2 * n + 9))} (h : l1 = l2) (h1 : l1 ≠ []) (h2 : l2 ≠ []) :
    headCol n l1 h1 = headCol n l2 h2 := by subst h; rfl

lemma lastCol_eq {n : ℕ} {l1 l2 : List (Fin (2 * n + 9))} (h : l1 = l2) (h1 : l1 ≠ []) (h2 : l2 ≠ []) :
    lastCol n l1 h1 = lastCol n l2 h2 := by subst h; rfl

def isCanon (n : ℕ) (l : List (Fin (2 * n + 9))) : Prop :=
  ∃ h : l ≠ [], headCol n l h ≤ lastCol n l h

instance (n : ℕ) : DecidablePred (isCanon n) := fun l =>
  if h : l = [] then isFalse (by rintro ⟨h', _⟩; exact h' h)
  else if hc : headCol n l h ≤ lastCol n l h then isTrue ⟨h, hc⟩
  else isFalse (by rintro ⟨_, hc'⟩; exact hc hc')

def canonPath (n : ℕ) (l : List (Fin (2 * n + 9))) : List (Fin (2 * n + 9)) :=
  if h : l ≠ [] then
    if headCol n l h ≤ lastCol n l h then l else l.reverse
  else []

lemma canonPath_isCanon {n : ℕ} {l : List (Fin (2 * n + 9))} (h : l ≠ []) :
    isCanon n (canonPath n l) := by
  unfold canonPath; rw [dif_pos h]
  split_ifs with hc
  · exact ⟨h, hc⟩
  · have hrev : l.reverse ≠ [] := by simp [h]
    refine ⟨hrev, ?_⟩
    unfold headCol lastCol at *
    rw [List.head_reverse, List.getLast_reverse]
    rcases Color.le_total (vcol n (l.getLast h)) (vcol n (l.head h)) with h1 | h2
    · exact h1
    · exact absurd h2 hc

lemma canonPath_valid {n : ℕ} {l : List (Fin (2 * n + 9))} (h : ValidPath n l) :
    ValidPath n (canonPath n l) := by
  unfold canonPath; rw [dif_pos h.1]
  split_ifs
  · exact h
  · exact validPath_reverse h

lemma canonPath_of_isCanon {n : ℕ} {l : List (Fin (2 * n + 9))} (h : isCanon n l) :
    canonPath n l = l := by
  rcases h with ⟨hne, hc⟩
  unfold canonPath; rw [dif_pos hne, if_pos hc]

lemma mem_canonPath {n : ℕ} {l : List (Fin (2 * n + 9))} {x : Fin (2 * n + 9)} :
    x ∈ canonPath n l ↔ x ∈ l := by
  unfold canonPath
  split_ifs with h1 h2
  · rfl
  · simp
  · push Not at h1; simp [h1]

lemma canonPath_reverse_of_ne {n : ℕ} {l : List (Fin (2 * n + 9))} (h : l ≠ [])
    (hc : headCol n l h ≤ lastCol n l h) (hne : headCol n l h ≠ lastCol n l h) :
    canonPath n l.reverse = l := by
  have hrev : l.reverse ≠ [] := by simp [h]
  unfold canonPath; rw [dif_pos hrev]
  have hnot : ¬ headCol n l.reverse hrev ≤ lastCol n l.reverse hrev := by
    unfold headCol lastCol at *
    rw [List.head_reverse, List.getLast_reverse]
    intro hle; exact hne (Color.le_antisymm hc hle)
  rw [if_neg hnot, List.reverse_reverse]

abbrev CanPath (n : ℕ) := { l : List (Fin (2 * n + 9)) // ValidPath n l ∧ isCanon n l }

def canPathToSigma (n : ℕ) (p : CanPath n) :
    Σ k : Fin (2 * n + 10), Fin k → Fin (2 * n + 9) :=
  ⟨⟨p.1.length, Nat.lt_succ_of_le (by simpa using p.2.1.2.1.length_le_card)⟩,
   fun i => p.1.get i⟩

def sigmaToList (n : ℕ) (s : Σ k : Fin (2 * n + 10), Fin k → Fin (2 * n + 9)) :
    List (Fin (2 * n + 9)) :=
  List.ofFn s.2

lemma canPathToSigma_injective (n : ℕ) : Function.Injective (canPathToSigma n) := by
  intro p1 p2 h
  apply Subtype.ext
  have h' := congrArg (sigmaToList n) h
  simpa [sigmaToList, canPathToSigma] using h'

noncomputable instance (n : ℕ) : Fintype (CanPath n) :=
  Fintype.ofInjective (canPathToSigma n) (canPathToSigma_injective n)

def pairOf {n : ℕ} (p : CanPath n) : PairType :=
  mkPair (headCol n p.1 p.2.1.1) (lastCol n p.1 p.2.1.1)

def pHead {n : ℕ} (p : CanPath n) : Color := headCol n p.1 p.2.1.1
def pLast {n : ℕ} (p : CanPath n) : Color := lastCol n p.1 p.2.1.1

lemma pHead_le_pLast {n : ℕ} (p : CanPath n) : pHead p ≤ pLast p := p.2.2.2
lemma pairOf_fst {n : ℕ} (p : CanPath n) : (pairOf p).fst = pHead p :=
  fst_mkPair_of_le (pHead_le_pLast p)
lemma pairOf_snd {n : ℕ} (p : CanPath n) : (pairOf p).snd = pLast p :=
  snd_mkPair_of_le (pHead_le_pLast p)

/-! ### 4. Canonical Path Covers -/

def IsCover (n : ℕ) (S : Finset (Fin (2 * n + 9))) (C : Finset (CanPath n)) : Prop :=
  (∀ p ∈ C, ∀ x ∈ p.1, x ∈ S) ∧
  (∀ p ∈ C, ∀ q ∈ C, p ≠ q → ∀ x, x ∈ p.1 → x ∉ q.1) ∧
  (∀ x ∈ S, ∃ p ∈ C, x ∈ p.1)

abbrev CanCover (n : ℕ) (S : Finset (Fin (2 * n + 9))) :=
  { C : Finset (CanPath n) // IsCover n S C }

noncomputable instance (n : ℕ) (S : Finset (Fin (2 * n + 9))) : Fintype (CanCover n S) := by
  classical exact inferInstance

def stateOf {n : ℕ} {S : Finset (Fin (2 * n + 9))} (C : CanCover n S) : St :=
  { aa := (C.1.filter (fun p => pairOf p = .AA)).card
    ab := (C.1.filter (fun p => pairOf p = .AB)).card
    ac := (C.1.filter (fun p => pairOf p = .AC)).card
    bb := (C.1.filter (fun p => pairOf p = .BB)).card
    bc := (C.1.filter (fun p => pairOf p = .BC)).card
    cc := (C.1.filter (fun p => pairOf p = .CC)).card }

lemma stateOf_get {n : ℕ} {S : Finset (Fin (2 * n + 9))} (C : CanCover n S) (pt : PairType) :
    (stateOf C).get pt = (C.1.filter (fun p => pairOf p = pt)).card := by
  cases pt <;> rfl

lemma stateOf_insert {n : ℕ} (C : Finset (CanPath n)) (p : CanPath n) (hp : p ∉ C) :
    ∀ pt, ((insert p C).filter (fun q => pairOf q = pt)).card =
      if pairOf p = pt then (C.filter (fun q => pairOf q = pt)).card + 1
      else (C.filter (fun q => pairOf q = pt)).card := by
  intro pt
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [hp])]
  · rfl

lemma stateOf_erase {n : ℕ} (C : Finset (CanPath n)) (p : CanPath n) (hp : p ∈ C) :
    ∀ pt, ((C.erase p).filter (fun q => pairOf q = pt)).card =
      if pairOf p = pt then (C.filter (fun q => pairOf q = pt)).card - 1
      else (C.filter (fun q => pairOf q = pt)).card := by
  intro pt
  rw [Finset.filter_erase]
  split_ifs with h
  · rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, h⟩)]
  · rw [Finset.erase_eq_of_notMem (by simp [h])]

/-! ### 5. Splitting a Nodup List at an Element -/

def splitAt {α : Type*} [DecidableEq α] (v : α) : List α → List α × List α
  | [] => ([], [])
  | x :: xs =>
    if x = v then ([], xs)
    else let (l, r) := splitAt v xs; (x :: l, r)

lemma splitAt_spec {α : Type*} [DecidableEq α] {v : α} :
    ∀ {l : List α}, v ∈ l → l.Nodup →
      let (L, R) := splitAt v l
      l = L ++ [v] ++ R ∧ v ∉ L ∧ v ∉ R := by
  intro l hv hnd
  induction l with
  | nil => simp at hv
  | cons x xs ih =>
    simp only [splitAt]
    rw [List.nodup_cons] at hnd
    by_cases hxv : x = v
    · subst hxv; simp [hnd.1]
    · simp only [if_neg hxv]
      have hv' : v ∈ xs := by
        rcases List.mem_cons.mp hv with rfl | hmem
        · exact absurd rfl hxv
        · exact hmem
      obtain ⟨heq, hL, hR⟩ := ih hv' hnd.2
      refine ⟨congrArg (x :: ·) heq, ?_, hR⟩
      simp [Ne.symm hxv, hL]

lemma splitAt_unique {α : Type*} [DecidableEq α] {v : α} {L1 R1 L2 R2 : List α}
    (h1 : v ∉ L1) (h2 : v ∉ L2) (heq : L1 ++ [v] ++ R1 = L2 ++ [v] ++ R2) :
    L1 = L2 ∧ R1 = R2 := by
  induction L1 generalizing L2 with
  | nil =>
    cases L2 with
    | nil => simpa using heq
    | cons y ys =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact absurd (by rw [← heq.1]; exact List.mem_cons_self) h2
  | cons x xs ih =>
    cases L2 with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact absurd (by rw [heq.1]; exact List.mem_cons_self) h1
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at heq
      have h1' : v ∉ xs := fun h => h1 (List.mem_cons_of_mem x h)
      have h2' : v ∉ ys := fun h => h2 (List.mem_cons_of_mem y h)
      obtain ⟨hL, hR⟩ := ih h1' h2' heq.2
      exact ⟨by rw [heq.1, hL], hR⟩

lemma splitAt_append {α : Type*} [DecidableEq α] {v : α} {L R : List α}
    (hnd : (L ++ [v] ++ R).Nodup) : splitAt v (L ++ [v] ++ R) = (L, R) := by
  have hv : v ∈ L ++ [v] ++ R := by simp
  have hsp := splitAt_spec hv hnd
  have hvL : v ∉ L := by
    have h1 := (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.2
    intro hvL; exact h1 v hvL v (by simp) rfl
  have huniq := splitAt_unique hsp.2.1 hvL hsp.1.symm
  exact Prod.ext huniq.1 huniq.2

lemma validPath_split_left {n : ℕ} {l L R : List (Fin (2 * n + 9))} {v : Fin (2 * n + 9)}
    (h : ValidPath n l) (heq : l = L ++ [v] ++ R) (hL : L ≠ []) : ValidPath n L := by
  rcases h with ⟨_, hnd, hch⟩
  rw [heq] at hnd hch
  refine ⟨hL, ?_, ?_⟩
  · exact ((List.nodup_append.mp (List.nodup_append.mp hnd).1).1)
  · exact (List.isChain_append.mp (List.isChain_append.mp hch).1).1

lemma validPath_split_right {n : ℕ} {l L R : List (Fin (2 * n + 9))} {v : Fin (2 * n + 9)}
    (h : ValidPath n l) (heq : l = L ++ [v] ++ R) (hR : R ≠ []) : ValidPath n R := by
  rcases h with ⟨_, hnd, hch⟩
  rw [heq] at hnd hch
  refine ⟨hR, (List.nodup_append.mp hnd).2.1, (List.isChain_append.mp hch).2.1⟩

lemma adj_last_v_of_split {n : ℕ} {l L R : List (Fin (2 * n + 9))} {v : Fin (2 * n + 9)}
    (h : ValidPath n l) (heq : l = L ++ [v] ++ R) (hL : L ≠ []) :
    adj n (L.getLast hL) v := by
  have hch := h.2.2; rw [heq] at hch
  have h1 := (List.isChain_append.mp hch).1
  have h2 := (List.isChain_append.mp h1).2.2
  exact h2 (L.getLast hL) (List.getLast?_eq_some_getLast hL) v rfl

lemma adj_v_head_of_split {n : ℕ} {l L R : List (Fin (2 * n + 9))} {v : Fin (2 * n + 9)}
    (h : ValidPath n l) (heq : l = L ++ [v] ++ R) (hR : R ≠ []) :
    adj n v (R.head hR) := by
  have hch := h.2.2; rw [heq] at hch
  have h2 := (List.isChain_append.mp hch).2.2
  have hlast : (L ++ [v]).getLast? = some v := by
    rw [List.getLast?_append_of_ne_nil _ (by simp)]; rfl
  exact h2 v hlast (R.head hR) (List.head?_eq_some_head hR)

lemma validPath_join {n : ℕ} {L R : List (Fin (2 * n + 9))} {v : Fin (2 * n + 9)}
    (hL : L = [] ∨ ValidPath n L) (hR : R = [] ∨ ValidPath n R)
    (hvL : v ∉ L) (hvR : v ∉ R) (hdisj : ∀ x ∈ L, x ∉ R)
    (hadjL : ∀ h : L ≠ [], adj n (L.getLast h) v)
    (hadjR : ∀ h : R ≠ [], adj n v (R.head h)) :
    ValidPath n (L ++ [v] ++ R) := by
  refine ⟨by simp, ?_, ?_⟩
  · rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨?_, List.nodup_singleton v, ?_⟩, ?_, ?_⟩
    · rcases hL with rfl | hL'
      · exact List.nodup_nil
      · exact hL'.2.1
    · intro a ha b hb; simp at hb; subst hb; exact fun h => hvL (h ▸ ha)
    · rcases hR with rfl | hR'
      · exact List.nodup_nil
      · exact hR'.2.1
    · intro a ha b hb
      rcases List.mem_append.mp ha with haL | hav
      · exact fun h => hdisj a haL (h ▸ hb)
      · simp at hav; subst hav; exact fun h => hvR (h ▸ hb)
  · rw [List.isChain_append, List.isChain_append]
    refine ⟨⟨?_, List.isChain_singleton v, ?_⟩, ?_, ?_⟩
    · rcases hL with rfl | hL'
      · exact List.isChain_nil
      · exact hL'.2.2
    · intro x hx y hy
      simp only [List.head?_cons, Option.mem_some_iff] at hy; subst hy
      have hne : L ≠ [] := by intro h; simp [h] at hx
      rw [List.getLast?_eq_some_getLast hne, Option.mem_some_iff] at hx; subst hx
      exact hadjL hne
    · rcases hR with rfl | hR'
      · exact List.isChain_nil
      · exact hR'.2.2
    · intro x hx y hy
      rw [List.getLast?_append_of_ne_nil _ (by simp)] at hx
      simp only [List.getLast?_singleton, Option.mem_some_iff] at hx; subst hx
      have hne : R ≠ [] := by intro h; simp [h] at hy
      rw [List.head?_eq_some_head hne, Option.mem_some_iff] at hy; subst hy
      exact hadjR hne

/-! ### 6. Step Operator and Exact 1-Step Bijection -/

def orientEnds (pt : PairType) (rev : Bool) : Color × Color :=
  if rev then (pt.snd, pt.fst) else (pt.fst, pt.snd)

def extNewPair (cv : Color) (pt : PairType) (prepend rev : Bool) : PairType :=
  let (h, l) := orientEnds pt rev
  if prepend then mkPair cv l else mkPair h cv

def extSpecs (cv : Color) (nbrs : Color → Bool) : Finset (PairType × Bool × Bool) :=
  (allPairTypes ×ˢ (Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset Bool)).filter fun ⟨pt, prepend, rev⟩ =>
    (pt.isSame = true → rev = false) ∧
    let (h, l) := orientEnds pt rev
    if prepend then nbrs h = true ∧ cv ≤ l else nbrs l = true ∧ h ≤ cv

def joinSpecs (nbrs : Color → Bool) : Finset ((PairType × Bool) × (PairType × Bool)) :=
  ((allPairTypes ×ˢ (Finset.univ : Finset Bool)) ×ˢ (allPairTypes ×ˢ (Finset.univ : Finset Bool))).filter
    fun ⟨⟨pt1, rev1⟩, ⟨pt2, rev2⟩⟩ =>
      (pt1.isSame = true → rev1 = false) ∧
      (pt2.isSame = true → rev2 = false) ∧
      let (h1, l1) := orientEnds pt1 rev1
      let (h2, l2) := orientEnds pt2 rev2
      nbrs l1 = true ∧ nbrs h2 = true ∧ h1 ≤ l2

def stepGeneral (cv : Color) (nbrs : Color → Bool) (f : St → ℕ) (s : St) : ℕ :=
  f (s.inc (mkPair cv cv)) +
  (∑ x ∈ extSpecs cv nbrs,
    s.get x.1 * f ((s.dec x.1).inc (extNewPair cv x.1 x.2.1 x.2.2))) +
  (∑ x ∈ joinSpecs nbrs,
    let pt1 := x.1.1; let rev1 := x.1.2
    let pt2 := x.2.1; let rev2 := x.2.2
    let h1 := (orientEnds pt1 rev1).1
    let l2 := (orientEnds pt2 rev2).2
    (if pt1 = pt2 then s.get pt1 * (s.get pt1 - 1) else s.get pt1 * s.get pt2) *
    f (((s.dec pt1).dec pt2).inc (mkPair h1 l2)))

noncomputable def pathOfV {n : ℕ} {S : Finset (Fin (2 * n + 9))} {v : Fin (2 * n + 9)}
    (C' : CanCover n (insert v S)) : CanPath n :=
  Classical.choose (C'.2.2.2 v (Finset.mem_insert_self v S))

lemma pathOfV_mem {n : ℕ} {S : Finset (Fin (2 * n + 9))} {v : Fin (2 * n + 9)}
    (C' : CanCover n (insert v S)) : pathOfV C' ∈ C'.1 :=
  (Classical.choose_spec (C'.2.2.2 v (Finset.mem_insert_self v S))).1

lemma mem_pathOfV {n : ℕ} {S : Finset (Fin (2 * n + 9))} {v : Fin (2 * n + 9)}
    (C' : CanCover n (insert v S)) : v ∈ (pathOfV C').1 :=
  (Classical.choose_spec (C'.2.2.2 v (Finset.mem_insert_self v S))).2

lemma eq_pathOfV_of_mem {n : ℕ} {S : Finset (Fin (2 * n + 9))} {v : Fin (2 * n + 9)}
    (C' : CanCover n (insert v S)) {p : CanPath n} (hp : p ∈ C'.1) (hv : v ∈ p.1) :
    p = pathOfV C' := by
  by_contra hne
  exact C'.2.2.1 p hp (pathOfV C') (pathOfV_mem C') hne v hv (mem_pathOfV C')

noncomputable def removeV {n : ℕ} {S : Finset (Fin (2 * n + 9))} {v : Fin (2 * n + 9)}
    (hv : v ∉ S) (C' : CanCover n (insert v S)) : CanCover n S := by
  let P := pathOfV C'
  have hPmem : P ∈ C'.1 := pathOfV_mem C'
  have hvP : v ∈ P.1 := mem_pathOfV C'
  let lr := splitAt v P.1
  let L := lr.1
  let R := lr.2
  have hsp := splitAt_spec hvP P.2.1.2.1
  have heq : P.1 = L ++ [v] ++ R := hsp.1
  have hvL : v ∉ L := hsp.2.1
  have hvR : v ∉ R := hsp.2.2
  let base := C'.1.erase P
  let base1 := if hL : L ≠ [] then
    insert ⟨canonPath n L, canonPath_valid (validPath_split_left P.2.1 heq hL), canonPath_isCanon hL⟩ base
    else base
  let base2 := if hR : R ≠ [] then
    insert ⟨canonPath n R, canonPath_valid (validPath_split_right P.2.1 heq hR), canonPath_isCanon hR⟩ base1
    else base1
  refine ⟨base2, ?_, ?_, ?_⟩
  · intro p hp x hx
    have hmem_orig : x ∈ S ∨ x = v := by
      have : x ∈ insert v S := by
        dsimp only [base2, base1, base] at hp
        split_ifs at hp with hR hL
        · rcases Finset.mem_insert.mp hp with rfl | hp1
          · exact C'.2.1 P hPmem x (by rw [heq]; simp [mem_canonPath.mp hx])
          · rcases Finset.mem_insert.mp hp1 with rfl | hp0
            · exact C'.2.1 P hPmem x (by rw [heq]; simp [mem_canonPath.mp hx])
            · exact C'.2.1 p (Finset.mem_of_mem_erase hp0) x hx
        · rcases Finset.mem_insert.mp hp with rfl | hp0
          · exact C'.2.1 P hPmem x (by rw [heq]; simp [mem_canonPath.mp hx])
          · exact C'.2.1 p (Finset.mem_of_mem_erase hp0) x hx
        · rcases Finset.mem_insert.mp hp with rfl | hp0
          · exact C'.2.1 P hPmem x (by rw [heq]; simp [mem_canonPath.mp hx])
          · exact C'.2.1 p (Finset.mem_of_mem_erase hp0) x hx
        · exact C'.2.1 p (Finset.mem_of_mem_erase hp) x hx
      simpa [Finset.mem_insert, or_comm] using this
    rcases hmem_orig with hxS | rfl
    · exact hxS
    · exfalso
      dsimp only [base2, base1, base] at hp
      split_ifs at hp with hR hL
      · rcases Finset.mem_insert.mp hp with rfl | hp1
        · exact hvR (mem_canonPath.mp hx)
        · rcases Finset.mem_insert.mp hp1 with rfl | hp0
          · exact hvL (mem_canonPath.mp hx)
          · exact (Finset.mem_erase.mp hp0).1 (eq_pathOfV_of_mem C' (Finset.mem_of_mem_erase hp0) hx)
      · rcases Finset.mem_insert.mp hp with rfl | hp0
        · exact hvR (mem_canonPath.mp hx)
        · exact (Finset.mem_erase.mp hp0).1 (eq_pathOfV_of_mem C' (Finset.mem_of_mem_erase hp0) hx)
      · rcases Finset.mem_insert.mp hp with rfl | hp0
        · exact hvL (mem_canonPath.mp hx)
        · exact (Finset.mem_erase.mp hp0).1 (eq_pathOfV_of_mem C' (Finset.mem_of_mem_erase hp0) hx)
      · exact (Finset.mem_erase.mp hp).1 (eq_pathOfV_of_mem C' (Finset.mem_of_mem_erase hp) hx)
  · have hdisjLR : ∀ x ∈ L, x ∉ R := by
      have hnd := P.2.1.2.1; rw [heq] at hnd
      intro x hxL hxR
      exact (List.nodup_append.mp hnd).2.2 x (List.mem_append_left _ hxL) x hxR rfl
    have hdisjBase : ∀ q ∈ base, ∀ x ∈ q.1, x ∉ P.1 := fun q hq x hx hxP =>
      C'.2.2.1 q (Finset.mem_of_mem_erase hq) P hPmem (Finset.mem_erase.mp hq).1 x hx hxP
    intro p hp q hq hpq x hxp hxq
    have aux : ∀ r ∈ base2, (r ∈ base) ∨ (∃ hL : L ≠ [], r.1 = canonPath n L) ∨ (∃ hR : R ≠ [], r.1 = canonPath n R) := by
      intro r hr; dsimp only [base2, base1] at hr
      split_ifs at hr with hR hL hL
      · rcases Finset.mem_insert.mp hr with rfl | hr1
        · exact Or.inr (Or.inr ⟨hR, rfl⟩)
        · rcases Finset.mem_insert.mp hr1 with rfl | hr0
          · exact Or.inr (Or.inl ⟨hL, rfl⟩)
          · exact Or.inl hr0
      · rcases Finset.mem_insert.mp hr with rfl | hr0
        · exact Or.inr (Or.inr ⟨hR, rfl⟩)
        · exact Or.inl hr0
      · rcases Finset.mem_insert.mp hr with rfl | hr0
        · exact Or.inr (Or.inl ⟨hL, rfl⟩)
        · exact Or.inl hr0
      · exact Or.inl hr
    rcases aux p hp with hpB | ⟨_, hpL⟩ | ⟨_, hpR⟩ <;> rcases aux q hq with hqB | ⟨_, hqL⟩ | ⟨_, hqR⟩
    · exact C'.2.2.1 p (Finset.mem_of_mem_erase hpB) q (Finset.mem_of_mem_erase hqB) hpq x hxp hxq
    · rw [hqL, mem_canonPath] at hxq
      exact hdisjBase p hpB x hxp (by rw [heq]; simp [hxq])
    · rw [hqR, mem_canonPath] at hxq
      exact hdisjBase p hpB x hxp (by rw [heq]; simp [hxq])
    · rw [hpL, mem_canonPath] at hxp
      exact hdisjBase q hqB x hxq (by rw [heq]; simp [hxp])
    · exact hpq (Subtype.ext (hpL.trans hqL.symm))
    · rw [hpL, mem_canonPath] at hxp; rw [hqR, mem_canonPath] at hxq
      exact hdisjLR x hxp hxq
    · rw [hpR, mem_canonPath] at hxp
      exact hdisjBase q hqB x hxq (by rw [heq]; simp [hxp])
    · rw [hpR, mem_canonPath] at hxp; rw [hqL, mem_canonPath] at hxq
      exact hdisjLR x hxq hxp
    · exact hpq (Subtype.ext (hpR.trans hqR.symm))
  · intro x hxS
    have hxv : x ≠ v := fun h => hv (h ▸ hxS)
    obtain ⟨q, hqC', hxq⟩ := C'.2.2.2 x (Finset.mem_insert_of_mem hxS)
    by_cases hqP : q = P
    · subst hqP
      rw [heq] at hxq
      simp only [List.mem_append, List.mem_singleton, hxv, or_false] at hxq
      rcases hxq with hxL | hxR
      · have hL : L ≠ [] := fun h => by simp [h] at hxL
        refine ⟨⟨canonPath n L, canonPath_valid (validPath_split_left P.2.1 heq hL), canonPath_isCanon hL⟩, ?_, mem_canonPath.mpr hxL⟩
        dsimp only [base2, base1]
        by_cases hR : R ≠ []
        · rw [dif_pos hR, dif_pos hL]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · rw [dif_neg hR, dif_pos hL]; exact Finset.mem_insert_self _ _
      · have hR : R ≠ [] := fun h => by simp [h] at hxR
        refine ⟨⟨canonPath n R, canonPath_valid (validPath_split_right P.2.1 heq hR), canonPath_isCanon hR⟩, ?_, mem_canonPath.mpr hxR⟩
        dsimp only [base2]
        rw [dif_pos hR]; exact Finset.mem_insert_self _ _
    · refine ⟨q, ?_, hxq⟩
      have hqB : q ∈ base := Finset.mem_erase.mpr ⟨hqP, hqC'⟩
      dsimp only [base2, base1]
      split_ifs <;> simp [hqB]

-- Helper: oriented list of a CanPath
def orientList {n : ℕ} (p : CanPath n) (rev : Bool) : List (Fin (2 * n + 9)) :=
  if rev then p.1.reverse else p.1

lemma orientList_ne_nil {n : ℕ} (p : CanPath n) (rev : Bool) : orientList p rev ≠ [] := by
  unfold orientList; split_ifs <;> simp [p.2.1.1]

lemma orientList_valid {n : ℕ} (p : CanPath n) (rev : Bool) : ValidPath n (orientList p rev) := by
  unfold orientList; split_ifs
  · exact validPath_reverse p.2.1
  · exact p.2.1

lemma mem_orientList {n : ℕ} (p : CanPath n) (rev : Bool) (x : Fin (2 * n + 9)) :
    x ∈ orientList p rev ↔ x ∈ p.1 := by
  unfold orientList; split_ifs <;> simp

lemma headCol_orientList {n : ℕ} (p : CanPath n) (rev : Bool) :
    headCol n (orientList p rev) (orientList_ne_nil p rev) = (orientEnds (pairOf p) rev).1 := by
  unfold orientList orientEnds headCol
  cases rev
  · simp [pairOf_fst, pHead, headCol]
  · simp [List.head_reverse, pairOf_snd, pLast, lastCol]

lemma lastCol_orientList {n : ℕ} (p : CanPath n) (rev : Bool) :
    lastCol n (orientList p rev) (orientList_ne_nil p rev) = (orientEnds (pairOf p) rev).2 := by
  unfold orientList orientEnds lastCol
  cases rev
  · simp [pairOf_snd, pLast, lastCol]
  · simp [List.getLast_reverse, pairOf_fst, pHead, headCol]

lemma canonPath_orientList {n : ℕ} (p : CanPath n) (rev : Bool)
    (hrev : (pairOf p).isSame = true → rev = false) :
    canonPath n (orientList p rev) = p.1 := by
  cases rev
  · exact canonPath_of_isCanon p.2.2
  · have hne : pHead p ≠ pLast p := by
      intro heq
      have hsame : (pairOf p).isSame = true := by
        rw [isSame_iff, pairOf_fst, pairOf_snd]; exact heq
      exact Bool.noConfusion (hrev hsame)
    exact canonPath_reverse_of_ne p.2.1.1 (pHead_le_pLast p) hne

lemma isCanon_orientList_iff {n : ℕ} (p : CanPath n) (rev : Bool)
    (hrev : (pairOf p).isSame = true → rev = false) :
    isCanon n (orientList p rev) ↔ rev = false := by
  cases rev
  · simp [orientList, p.2.2]
  · simp only [Bool.true_eq_false, iff_false]
    rintro ⟨hne, hc⟩
    have h1 := headCol_orientList p true
    have h2 := lastCol_orientList p true
    simp only [orientEnds, ↓reduceIte, pairOf_fst, pairOf_snd] at h1 h2
    rw [h1, h2] at hc
    have heq : pHead p = pLast p := Color.le_antisymm (pHead_le_pLast p) hc
    have hsame : (pairOf p).isSame = true := by
      rw [isSame_iff, pairOf_fst, pairOf_snd]; exact heq
    exact Bool.noConfusion (hrev hsame)

-- Piece 0: mkSinglePath and mkNewCover
def mkSinglePath {n : ℕ} (v : Fin (2 * n + 9)) : CanPath n :=
  ⟨[v], ⟨by simp, List.nodup_singleton v, List.isChain_singleton v⟩,
   ⟨by simp, Color.le_refl _⟩⟩

lemma pairOf_mkSinglePath {n : ℕ} (v : Fin (2 * n + 9)) :
    pairOf (mkSinglePath v) = mkPair (vcol n v) (vcol n v) := rfl

def mkNewCover {n : ℕ} {S : Finset (Fin (2 * n + 9))} {v : Fin (2 * n + 9)}
    (hv : v ∉ S) (C : CanCover n S) : CanCover n (insert v S) := by
  refine ⟨insert (mkSinglePath v) C.1, ?_, ?_, ?_⟩
  · intro p hp x hx
    rcases Finset.mem_insert.mp hp with rfl | hpC
    · simp only [mkSinglePath, List.mem_singleton] at hx; rw [hx]; exact Finset.mem_insert_self v S
    · exact Finset.mem_insert_of_mem (C.2.1 p hpC x hx)
  · intro p hp q hq hpq x hxp hxq
    rcases Finset.mem_insert.mp hp with rfl | hpC <;> rcases Finset.mem_insert.mp hq with rfl | hqC
    · exact hpq rfl
    · simp only [mkSinglePath, List.mem_singleton] at hxp; rw [hxp] at hxq; exact hv (C.2.1 q hqC v hxq)
    · simp only [mkSinglePath, List.mem_singleton] at hxq; rw [hxq] at hxp; exact hv (C.2.1 p hpC v hxp)
    · exact C.2.2.1 p hpC q hqC hpq x hxp hxq
  · intro x hx
    rcases Finset.mem_insert.mp hx with hxv | hxS
    · rw [hxv]; exact ⟨mkSinglePath v, Finset.mem_insert_self _ _, by simp [mkSinglePath]⟩
    · obtain ⟨p, hpC, hxp⟩ := C.2.2.2 x hxS
      exact ⟨p, Finset.mem_insert_of_mem hpC, hxp⟩

lemma stateOf_mkNewCover {n : ℕ} {S : Finset (Fin (2 * n + 9))} {v : Fin (2 * n + 9)}
    (hv : v ∉ S) (C : CanCover n S) :
    stateOf (mkNewCover hv C) = (stateOf C).inc (mkPair (vcol n v) (vcol n v)) := by
  have hnotmem : mkSinglePath v ∉ C.1 := fun h => hv (C.2.1 _ h v (by simp [mkSinglePath]))
  apply St.ext_get; intro pt
  rw [stateOf_get, St.get_inc, stateOf_get]
  dsimp only [mkNewCover]
  rw [stateOf_insert C.1 (mkSinglePath v) hnotmem pt, pairOf_mkSinglePath]

lemma removeV_mkNewCover {n : ℕ} {S : Finset (Fin (2 * n + 9))} {v : Fin (2 * n + 9)}
    (hv : v ∉ S) (C : CanCover n S) :
    removeV hv (mkNewCover hv C) = C := by
  have hnotmem : mkSinglePath v ∉ C.1 := fun h => hv (C.2.1 _ h v (by simp [mkSinglePath]))
  have hP : pathOfV (mkNewCover hv C) = mkSinglePath v :=
    (eq_pathOfV_of_mem (mkNewCover hv C) (Finset.mem_insert_self _ _) (by simp [mkSinglePath])).symm
  apply Subtype.ext
  dsimp only [removeV]
  have hsp1 : (splitAt v (pathOfV (mkNewCover hv C)).1).1 = [] := by rw [hP]; simp [mkSinglePath, splitAt]
  have hsp2 : (splitAt v (pathOfV (mkNewCover hv C)).1).2 = [] := by rw [hP]; simp [mkSinglePath, splitAt]
  rw [dif_neg (not_not.mpr hsp2), dif_neg (not_not.mpr hsp1), hP]
  exact Finset.erase_insert hnotmem

-- Piece 1: mkExtPath and mkExtCover (with clean term-level .1!)
def extList {n : ℕ} (v : Fin (2 * n + 9)) (p : CanPath n) (prepend rev : Bool) : List (Fin (2 * n + 9)) :=
  (if prepend then [] else orientList p rev) ++ [v] ++ (if prepend then orientList p rev else [])

def mkExtPath {n : ℕ} {S : Finset (Fin (2 * n + 9))} {v : Fin (2 * n + 9)}
    (hv : v ∉ S) {nbrs : Color → Bool}
    (hadj : ∀ u ∈ S, adj n v u ↔ nbrs (vcol n u) = true)
    (C : CanCover n S) (p : CanPath n) (hp : p ∈ C.1)
    (prepend rev : Bool)
    (hspec : (pairOf p, prepend, rev) ∈ extSpecs (vcol n v) nbrs) : CanPath n :=
  ⟨extList v p prepend rev, by
    have hspec' := hspec
    simp only [extSpecs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hspec'
    rcases hspec' with ⟨_, _, hcond⟩
    have hQne : orientList p rev ≠ [] := orientList_ne_nil p rev
    have hQval : ValidPath n (orientList p rev) := orientList_valid p rev
    have hvQ : v ∉ orientList p rev := fun h => hv (C.2.1 p hp v ((mem_orientList p rev v).mp h))
    have hPval : ValidPath n (extList v p prepend rev) := by
      unfold extList
      apply validPath_join
      · cases prepend <;> simp [hQval]
      · cases prepend <;> simp [hQval]
      · cases prepend <;> simp [hvQ]
      · cases prepend <;> simp [hvQ]
      · intro x hxL hxR; cases prepend <;> simp at hxL hxR
      · intro hLne
        cases prepend
        · simp only [Bool.false_eq_true, ↓reduceIte] at hcond hLne ⊢
          have hmemS : (orientList p rev).getLast hQne ∈ S :=
            C.2.1 p hp _ ((mem_orientList p rev _).mp (List.getLast_mem hQne))
          have hcol : vcol n ((orientList p rev).getLast hQne) = (orientEnds (pairOf p) rev).2 :=
            lastCol_orientList p rev
          exact adj_symm n ((hadj _ hmemS).mpr (by rw [hcol]; exact hcond.1))
        · simp at hLne
      · intro hRne
        cases prepend
        · simp at hRne
        · simp only [↓reduceIte] at hcond hRne ⊢
          have hmemS : (orientList p rev).head hQne ∈ S :=
            C.2.1 p hp _ ((mem_orientList p rev _).mp (List.head_mem hQne))
          have hcol : vcol n ((orientList p rev).head hQne) = (orientEnds (pairOf p) rev).1 :=
            headCol_orientList p rev
          exact (hadj _ hmemS).mpr (by rw [hcol]; exact hcond.1)
    refine ⟨hPval, hPval.1, ?_⟩
    cases prepend
    · simp only [Bool.false_eq_true, ↓reduceIte] at hcond
      have hh : headCol n (extList v p false rev) hPval.1 = (orientEnds (pairOf p) rev).1 := by
        unfold headCol extList
        simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
        rw [List.head_append_of_ne_nil hQne]; exact headCol_orientList p rev
      have hl : lastCol n (extList v p false rev) hPval.1 = vcol n v := by
        unfold lastCol extList
        simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
        rw [List.getLast_append_of_ne_nil _ (by simp)]; rfl
      rw [hh, hl]; exact hcond.2
    · simp only [↓reduceIte] at hcond
      have hh : headCol n (extList v p true rev) hPval.1 = vcol n v := by
        unfold headCol extList
        simp only [↓reduceIte, List.nil_append, List.singleton_append]; rfl
      have hl : lastCol n (extList v p true rev) hPval.1 = (orientEnds (pairOf p) rev).2 := by
        unfold lastCol extList
        simp only [↓reduceIte, List.nil_append, List.singleton_append]
        rw [List.getLast_cons hQne]; exact lastCol_orientList p rev
      rw [hh, hl]; exact hcond.2⟩

def mkExtCover {n : ℕ} {S : Finset (Fin (2 * n + 9))} {v : Fin (2 * n + 9)}
    (hv : v ∉ S) {nbrs : Color → Bool}
    (hadj : ∀ u ∈ S, adj n v u ↔ nbrs (vcol n u) = true)
    (C : CanCover n S) (p : CanPath n) (hp : p ∈ C.1)
    (prepend rev : Bool)
    (hspec : (pairOf p, prepend, rev) ∈ extSpecs (vcol n v) nbrs) :
    CanCover n (insert v S) :=
  ⟨insert (mkExtPath hv hadj C p hp prepend rev hspec) (C.1.erase p), by
    let P := mkExtPath hv hadj C p hp prepend rev hspec
    have hmemP : ∀ y, y ∈ P.1 ↔ y = v ∨ y ∈ p.1 := by
      intro y; dsimp only [P, mkExtPath, extList]
      cases prepend <;> simp [mem_orientList, or_comm]
    refine ⟨?_, ?_, ?_⟩
    · intro q hq x hx
      rcases Finset.mem_insert.mp hq with rfl | hqE
      · rcases (hmemP x).mp hx with hxv | hxp
        · rw [hxv]; exact Finset.mem_insert_self v S
        · exact Finset.mem_insert_of_mem (C.2.1 p hp x hxp)
      · exact Finset.mem_insert_of_mem (C.2.1 q (Finset.mem_of_mem_erase hqE) x hx)
    · intro q1 hq1 q2 hq2 hne x hx1 hx2
      rcases Finset.mem_insert.mp hq1 with rfl | hq1E <;> rcases Finset.mem_insert.mp hq2 with rfl | hq2E
      · exact hne rfl
      · rcases (hmemP x).mp hx1 with hxv | hxp
        · rw [hxv] at hx2; exact hv (C.2.1 q2 (Finset.mem_of_mem_erase hq2E) v hx2)
        · exact C.2.2.1 p hp q2 (Finset.mem_of_mem_erase hq2E) (Ne.symm (Finset.mem_erase.mp hq2E).1) x hxp hx2
      · rcases (hmemP x).mp hx2 with hxv | hxp
        · rw [hxv] at hx1; exact hv (C.2.1 q1 (Finset.mem_of_mem_erase hq1E) v hx1)
        · exact C.2.2.1 q1 (Finset.mem_of_mem_erase hq1E) p hp (Finset.mem_erase.mp hq1E).1 x hx1 hxp
      · exact C.2.2.1 q1 (Finset.mem_of_mem_erase hq1E) q2 (Finset.mem_of_mem_erase hq2E) hne x hx1 hx2
    · intro x hx
      rcases Finset.mem_insert.mp hx with hxv | hxS
      · rw [hxv]; exact ⟨P, Finset.mem_insert_self _ _, (hmemP v).mpr (Or.inl rfl)⟩
      · obtain ⟨q, hqC, hxq⟩ := C.2.2.2 x hxS
        by_cases hqp : q = p
        · rw [hqp] at hxq; exact ⟨P, Finset.mem_insert_self _ _, (hmemP x).mpr (Or.inr hxq)⟩
        · exact ⟨q, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hqp, hqC⟩), hxq⟩⟩

lemma pairOf_mkExtPath {n : ℕ} {S : Finset (Fin (2 * n + 9))} {v : Fin (2 * n + 9)}
    (hv : v ∉ S) {nbrs : Color → Bool}
    (hadj : ∀ u ∈ S, adj n v u ↔ nbrs (vcol n u) = true)
    (C : CanCover n S) (p : CanPath n) (hp : p ∈ C.1) (prepend rev : Bool)
    (hspec : (pairOf p, prepend, rev) ∈ extSpecs (vcol n v) nbrs) :
    pairOf (mkExtPath hv hadj C p hp prepend rev hspec) =
      extNewPair (vcol n v) (pairOf p) prepend rev := by
  unfold pairOf extNewPair
  have hQne := orientList_ne_nil p rev
  cases prepend
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hh : headCol n (extList v p false rev) (mkExtPath hv hadj C p hp false rev hspec).2.1.1 =
        (orientEnds (pairOf p) rev).1 := by
      unfold headCol extList
      simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
      rw [List.head_append_of_ne_nil hQne]; exact headCol_orientList p rev
    have hl : lastCol n (extList v p false rev) (mkExtPath hv hadj C p hp false rev hspec).2.1.1 =
        vcol n v := by
      unfold lastCol extList
      simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
      rw [List.getLast_append_of_ne_nil _ (by simp)]; rfl
    exact congrArg₂ mkPair hh hl
  · simp only [↓reduceIte]
    have hh : headCol n (extList v p true rev) (mkExtPath hv hadj C p hp true rev hspec).2.1.1 =
        vcol n v := by
      unfold headCol extList
      simp only [↓reduceIte, List.nil_append, List.singleton_append]; rfl
    have hl : lastCol n (extList v p true rev) (mkExtPath hv hadj C p hp true rev hspec).2.1.1 =
        (orientEnds (pairOf p) rev).2 := by
      unfold lastCol extList
      simp only [↓reduceIte, List.nil_append, List.singleton_append]
      rw [List.getLast_cons hQne]; exact lastCol_orientList p rev
    exact congrArg₂ mkPair hh hl

lemma stateOf_mkExtCover {n : ℕ} {S : Finset (Fin (2 * n + 9))} {v : Fin (2 * n + 9)}
    (hv : v ∉ S) {nbrs : Color → Bool}
    (hadj : ∀ u ∈ S, adj n v u ↔ nbrs (vcol n u) = true)
    (C : CanCover n S) (p : CanPath n) (hp : p ∈ C.1) (prepend rev : Bool)
    (hspec : (pairOf p, prepend, rev) ∈ extSpecs (vcol n v) nbrs) :
    stateOf (mkExtCover hv hadj C p hp prepend rev hspec) =
      ((stateOf C).dec (pairOf p)).inc (extNewPair (vcol n v) (pairOf p) prepend rev) := by
  let P := mkExtPath hv hadj C p hp prepend rev hspec
  have hPnotmem : P ∉ C.1.erase p := fun h =>
    hv (C.2.1 P (Finset.mem_of_mem_erase h) v (by dsimp only [P, mkExtPath, extList]; simp))
  apply St.ext_get; intro pt
  rw [stateOf_get, St.get_inc, St.get_dec, stateOf_get]
  dsimp only [mkExtCover]
  rw [stateOf_insert (C.1.erase p) P hPnotmem pt, stateOf_erase C.1 p hp pt, pairOf_mkExtPath]

lemma removeV_mkExtCover {n : ℕ} {S : Finset (Fin (2 * n + 9))} {v : Fin (2 * n + 9)}
    (hv : v ∉ S) {nbrs : Color → Bool}
    (hadj : ∀ u ∈ S, adj n v u ↔ nbrs (vcol n u) = true)
    (C : CanCover n S) (p : CanPath n) (hp : p ∈ C.1) (prepend rev : Bool)
    (hspec : (pairOf p, prepend, rev) ∈ extSpecs (vcol n v) nbrs) :
    removeV hv (mkExtCover hv hadj C p hp prepend rev hspec) = C := by
  let P := mkExtPath hv hadj C p hp prepend rev hspec
  have hPnotmem : P ∉ C.1.erase p := fun h =>
    hv (C.2.1 P (Finset.mem_of_mem_erase h) v (by dsimp only [P, mkExtPath, extList]; simp))
  have hP : pathOfV (mkExtCover hv hadj C p hp prepend rev hspec) = P :=
    (eq_pathOfV_of_mem _ (Finset.mem_insert_self _ _) (by dsimp only [P, mkExtPath, extList]; simp)).symm
  have hspec' := hspec
  simp only [extSpecs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hspec'
  have hcan : canonPath n (orientList p rev) = p.1 := canonPath_orientList p rev hspec'.2.1
  have hQne : orientList p rev ≠ [] := orientList_ne_nil p rev
  have hsp : splitAt v (pathOfV (mkExtCover hv hadj C p hp prepend rev hspec)).1 =
      (if prepend then [] else orientList p rev, if prepend then orientList p rev else []) := by
    rw [hP]; exact splitAt_append P.2.1.2.1
  apply Subtype.ext
  dsimp only [removeV]
  cases prepend
  · have hsp1 : (splitAt v (pathOfV (mkExtCover hv hadj C p hp false rev hspec)).1).1 = orientList p rev := by
      rw [hsp]; rfl
    have hsp2 : (splitAt v (pathOfV (mkExtCover hv hadj C p hp false rev hspec)).1).2 = [] := by
      rw [hsp]; rfl
    rw [dif_neg (not_not.mpr hsp2), dif_pos (by rw [hsp1]; exact hQne)]
    have h1 : ∀ hpr, (⟨canonPath n (splitAt v (pathOfV (mkExtCover hv hadj C p hp false rev hspec)).1).1, hpr⟩ : CanPath n) = p :=
      fun _ => Subtype.ext (by dsimp only; rw [hsp1]; exact hcan)
    rw [h1, hP]
    exact (congrArg (insert p) (Finset.erase_insert hPnotmem)).trans (Finset.insert_erase hp)
  · have hsp1 : (splitAt v (pathOfV (mkExtCover hv hadj C p hp true rev hspec)).1).1 = [] := by
      rw [hsp]; rfl
    have hsp2 : (splitAt v (pathOfV (mkExtCover hv hadj C p hp true rev hspec)).1).2 = orientList p rev := by
      rw [hsp]; rfl
    rw [dif_pos (by rw [hsp2]; exact hQne), dif_neg (not_not.mpr hsp1)]
    have h1 : ∀ hpr, (⟨canonPath n (splitAt v (pathOfV (mkExtCover hv hadj C p hp true rev hspec)).1).2, hpr⟩ : CanPath n) = p :=
      fun _ => Subtype.ext (by dsimp only; rw [hsp2]; exact hcan)
    rw [h1, hP]
    exact (congrArg (insert p) (Finset.erase_insert hPnotmem)).trans (Finset.insert_erase hp)

-- Piece 2: mkJoinPath and mkJoinCover
def joinList {n : ℕ} (v : Fin (2 * n + 9)) (p1 p2 : CanPath n) (rev1 rev2 : Bool) : List (Fin (2 * n + 9)) :=
  orientList p1 rev1 ++ [v] ++ orientList p2 rev2

def mkJoinPath {n : ℕ} {S : Finset (Fin (2 * n + 9))} {v : Fin (2 * n + 9)}
    (hv : v ∉ S) {nbrs : Color → Bool}
    (hadj : ∀ u ∈ S, adj n v u ↔ nbrs (vcol n u) = true)
    (C : CanCover n S) (p1 p2 : CanPath n) (hp1 : p1 ∈ C.1) (hp2 : p2 ∈ C.1) (hne : p1 ≠ p2)
    (rev1 rev2 : Bool)
    (hspec : ((pairOf p1, rev1), (pairOf p2, rev2)) ∈ joinSpecs nbrs) : CanPath n :=
  ⟨joinList v p1 p2 rev1 rev2, by
    have hspec' := hspec
    simp only [joinSpecs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hspec'
    rcases hspec' with ⟨_, _, _, hl1, hh2, hcan⟩
    have hQ1ne : orientList p1 rev1 ≠ [] := orientList_ne_nil p1 rev1
    have hQ2ne : orientList p2 rev2 ≠ [] := orientList_ne_nil p2 rev2
    have hvQ1 : v ∉ orientList p1 rev1 := fun h => hv (C.2.1 p1 hp1 v ((mem_orientList p1 rev1 v).mp h))
    have hvQ2 : v ∉ orientList p2 rev2 := fun h => hv (C.2.1 p2 hp2 v ((mem_orientList p2 rev2 v).mp h))
    have hPval : ValidPath n (joinList v p1 p2 rev1 rev2) := by
      unfold joinList
      apply validPath_join (Or.inr (orientList_valid p1 rev1)) (Or.inr (orientList_valid p2 rev2)) hvQ1 hvQ2
      · intro x hx1 hx2
        exact C.2.2.1 p1 hp1 p2 hp2 hne x ((mem_orientList p1 rev1 x).mp hx1) ((mem_orientList p2 rev2 x).mp hx2)
      · intro _
        have hmemS : (orientList p1 rev1).getLast hQ1ne ∈ S :=
          C.2.1 p1 hp1 _ ((mem_orientList p1 rev1 _).mp (List.getLast_mem hQ1ne))
        have hcol : vcol n ((orientList p1 rev1).getLast hQ1ne) = (orientEnds (pairOf p1) rev1).2 :=
          lastCol_orientList p1 rev1
        exact adj_symm n ((hadj _ hmemS).mpr (by rw [hcol]; exact hl1))
      · intro _
        have hmemS : (orientList p2 rev2).head hQ2ne ∈ S :=
          C.2.1 p2 hp2 _ ((mem_orientList p2 rev2 _).mp (List.head_mem hQ2ne))
        have hcol : vcol n ((orientList p2 rev2).head hQ2ne) = (orientEnds (pairOf p2) rev2).1 :=
          headCol_orientList p2 rev2
        exact (hadj _ hmemS).mpr (by rw [hcol]; exact hh2)
    refine ⟨hPval, hPval.1, ?_⟩
    have hh : headCol n (joinList v p1 p2 rev1 rev2) hPval.1 = (orientEnds (pairOf p1) rev1).1 := by
      unfold headCol joinList
      have hne1 : orientList p1 rev1 ++ [v] ≠ [] := by simp
      rw [List.head_append_of_ne_nil hne1, List.head_append_of_ne_nil hQ1ne]; exact headCol_orientList p1 rev1
    have hl : lastCol n (joinList v p1 p2 rev1 rev2) hPval.1 = (orientEnds (pairOf p2) rev2).2 := by
      unfold lastCol joinList
      rw [List.getLast_append_of_ne_nil _ hQ2ne]; exact lastCol_orientList p2 rev2
    rw [hh, hl]; exact hcan⟩

def mkJoinCover {n : ℕ} {S : Finset (Fin (2 * n + 9))} {v : Fin (2 * n + 9)}
    (hv : v ∉ S) {nbrs : Color → Bool}
    (hadj : ∀ u ∈ S, adj n v u ↔ nbrs (vcol n u) = true)
    (C : CanCover n S) (p1 p2 : CanPath n) (hp1 : p1 ∈ C.1) (hp2 : p2 ∈ C.1) (hne : p1 ≠ p2)
    (rev1 rev2 : Bool)
    (hspec : ((pairOf p1, rev1), (pairOf p2, rev2)) ∈ joinSpecs nbrs) :
    CanCover n (insert v S) :=
  ⟨insert (mkJoinPath hv hadj C p1 p2 hp1 hp2 hne rev1 rev2 hspec) ((C.1.erase p1).erase p2), by
    let P := mkJoinPath hv hadj C p1 p2 hp1 hp2 hne rev1 rev2 hspec
    have hmemP : ∀ y, y ∈ P.1 ↔ y = v ∨ y ∈ p1.1 ∨ y ∈ p2.1 := by
      intro y; dsimp only [P, mkJoinPath, joinList]
      simp [mem_orientList, or_left_comm]
    refine ⟨?_, ?_, ?_⟩
    · intro q hq x hx
      rcases Finset.mem_insert.mp hq with rfl | hqB
      · rcases (hmemP x).mp hx with hxv | hx1 | hx2
        · rw [hxv]; exact Finset.mem_insert_self v S
        · exact Finset.mem_insert_of_mem (C.2.1 p1 hp1 x hx1)
        · exact Finset.mem_insert_of_mem (C.2.1 p2 hp2 x hx2)
      · exact Finset.mem_insert_of_mem (C.2.1 q (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hqB)) x hx)
    · intro q1 hq1 q2 hq2 hqne x hx1 hx2
      rcases Finset.mem_insert.mp hq1 with rfl | hq1B <;> rcases Finset.mem_insert.mp hq2 with rfl | hq2B
      · exact hqne rfl
      · have hq2C := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq2B)
        have hq2ne2 := (Finset.mem_erase.mp hq2B).1
        have hq2ne1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hq2B)).1
        rcases (hmemP x).mp hx1 with hxv | hx1' | hx2'
        · rw [hxv] at hx2; exact hv (C.2.1 q2 hq2C v hx2)
        · exact C.2.2.1 p1 hp1 q2 hq2C (Ne.symm hq2ne1) x hx1' hx2
        · exact C.2.2.1 p2 hp2 q2 hq2C (Ne.symm hq2ne2) x hx2' hx2
      · have hq1C := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq1B)
        have hq1ne2 := (Finset.mem_erase.mp hq1B).1
        have hq1ne1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hq1B)).1
        rcases (hmemP x).mp hx2 with hxv | hx1' | hx2'
        · rw [hxv] at hx1; exact hv (C.2.1 q1 hq1C v hx1)
        · exact C.2.2.1 q1 hq1C p1 hp1 hq1ne1 x hx1 hx1'
        · exact C.2.2.1 q1 hq1C p2 hp2 hq1ne2 x hx1 hx2'
      · exact C.2.2.1 q1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq1B))
          q2 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq2B)) hqne x hx1 hx2
    · intro x hx
      rcases Finset.mem_insert.mp hx with hxv | hxS
      · rw [hxv]; exact ⟨P, Finset.mem_insert_self _ _, (hmemP v).mpr (Or.inl rfl)⟩
      · obtain ⟨q, hqC, hxq⟩ := C.2.2.2 x hxS
        by_cases hq1 : q = p1
        · rw [hq1] at hxq; exact ⟨P, Finset.mem_insert_self _ _, (hmemP x).mpr (Or.inr (Or.inl hxq))⟩
        · by_cases hq2 : q = p2
          · rw [hq2] at hxq; exact ⟨P, Finset.mem_insert_self _ _, (hmemP x).mpr (Or.inr (Or.inr hxq))⟩
          · exact ⟨q, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hq2, Finset.mem_erase.mpr ⟨hq1, hqC⟩⟩), hxq⟩⟩

lemma pairOf_mkJoinPath {n : ℕ} {S : Finset (Fin (2 * n + 9))} {v : Fin (2 * n + 9)}
    (hv : v ∉ S) {nbrs : Color → Bool}
    (hadj : ∀ u ∈ S, adj n v u ↔ nbrs (vcol n u) = true)
    (C : CanCover n S) (p1 p2 : CanPath n) (hp1 : p1 ∈ C.1) (hp2 : p2 ∈ C.1) (hne : p1 ≠ p2)
    (rev1 rev2 : Bool)
    (hspec : ((pairOf p1, rev1), (pairOf p2, rev2)) ∈ joinSpecs nbrs) :
    pairOf (mkJoinPath hv hadj C p1 p2 hp1 hp2 hne rev1 rev2 hspec) =
      mkPair (orientEnds (pairOf p1) rev1).1 (orientEnds (pairOf p2) rev2).2 := by
  unfold pairOf
  have hQ1ne := orientList_ne_nil p1 rev1
  have hQ2ne := orientList_ne_nil p2 rev2
  have hh : headCol n (joinList v p1 p2 rev1 rev2) (mkJoinPath hv hadj C p1 p2 hp1 hp2 hne rev1 rev2 hspec).2.1.1 =
      (orientEnds (pairOf p1) rev1).1 := by
    have h1 : headCol n (joinList v p1 p2 rev1 rev2) (mkJoinPath hv hadj C p1 p2 hp1 hp2 hne rev1 rev2 hspec).2.1.1 =
        headCol n (orientList p1 rev1 ++ [v] ++ orientList p2 rev2) (by simp) := headCol_eq rfl _ _
    rw [h1]; unfold headCol
    rw [List.head_append_of_ne_nil (by simp), List.head_append_of_ne_nil hQ1ne]; exact headCol_orientList p1 rev1
  have hl : lastCol n (joinList v p1 p2 rev1 rev2) (mkJoinPath hv hadj C p1 p2 hp1 hp2 hne rev1 rev2 hspec).2.1.1 =
      (orientEnds (pairOf p2) rev2).2 := by
    have h1 : lastCol n (joinList v p1 p2 rev1 rev2) (mkJoinPath hv hadj C p1 p2 hp1 hp2 hne rev1 rev2 hspec).2.1.1 =
        lastCol n (orientList p1 rev1 ++ [v] ++ orientList p2 rev2) (by simp) := lastCol_eq rfl _ _
    rw [h1]; unfold lastCol
    rw [List.getLast_append_of_ne_nil _ hQ2ne]; exact lastCol_orientList p2 rev2
  exact congrArg₂ mkPair hh hl

lemma stateOf_mkJoinCover {n : ℕ} {S : Finset (Fin (2 * n + 9))} {v : Fin (2 * n + 9)}
    (hv : v ∉ S) {nbrs : Color → Bool}
    (hadj : ∀ u ∈ S, adj n v u ↔ nbrs (vcol n u) = true)
    (C : CanCover n S) (p1 p2 : CanPath n) (hp1 : p1 ∈ C.1) (hp2 : p2 ∈ C.1) (hne : p1 ≠ p2)
    (rev1 rev2 : Bool)
    (hspec : ((pairOf p1, rev1), (pairOf p2, rev2)) ∈ joinSpecs nbrs) :
    stateOf (mkJoinCover hv hadj C p1 p2 hp1 hp2 hne rev1 rev2 hspec) =
      (((stateOf C).dec (pairOf p1)).dec (pairOf p2)).inc
        (mkPair (orientEnds (pairOf p1) rev1).1 (orientEnds (pairOf p2) rev2).2) := by
  let P := mkJoinPath hv hadj C p1 p2 hp1 hp2 hne rev1 rev2 hspec
  have hPnotmem : P ∉ (C.1.erase p1).erase p2 := fun h =>
    hv (C.2.1 P (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)) v (by dsimp only [P, mkJoinPath, joinList]; simp))
  have hp2E : p2 ∈ C.1.erase p1 := Finset.mem_erase.mpr ⟨Ne.symm hne, hp2⟩
  apply St.ext_get; intro pt
  rw [stateOf_get, St.get_inc, St.get_dec, St.get_dec, stateOf_get]
  dsimp only [mkJoinCover]
  rw [stateOf_insert _ P hPnotmem pt, stateOf_erase (C.1.erase p1) p2 hp2E pt,
    stateOf_erase C.1 p1 hp1 pt, pairOf_mkJoinPath]

lemma removeV_mkJoinCover {n : ℕ} {S : Finset (Fin (2 * n + 9))} {v : Fin (2 * n + 9)}
    (hv : v ∉ S) {nbrs : Color → Bool}
    (hadj : ∀ u ∈ S, adj n v u ↔ nbrs (vcol n u) = true)
    (C : CanCover n S) (p1 p2 : CanPath n) (hp1 : p1 ∈ C.1) (hp2 : p2 ∈ C.1) (hne : p1 ≠ p2)
    (rev1 rev2 : Bool)
    (hspec : ((pairOf p1, rev1), (pairOf p2, rev2)) ∈ joinSpecs nbrs) :
    removeV hv (mkJoinCover hv hadj C p1 p2 hp1 hp2 hne rev1 rev2 hspec) = C := by
  let C' := mkJoinCover hv hadj C p1 p2 hp1 hp2 hne rev1 rev2 hspec
  let P := mkJoinPath hv hadj C p1 p2 hp1 hp2 hne rev1 rev2 hspec
  have hPnotmem : P ∉ (C.1.erase p1).erase p2 := fun h =>
    hv (C.2.1 P (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)) v (by dsimp only [P, mkJoinPath, joinList]; simp))
  have hP : pathOfV C' = P :=
    (eq_pathOfV_of_mem C' (Finset.mem_insert_self _ _) (by dsimp only [P, mkJoinPath, joinList]; simp)).symm
  have hspec' := hspec
  simp only [joinSpecs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hspec'
  have hcan1 : canonPath n (orientList p1 rev1) = p1.1 := canonPath_orientList p1 rev1 hspec'.2.1
  have hcan2 : canonPath n (orientList p2 rev2) = p2.1 := canonPath_orientList p2 rev2 hspec'.2.2.1
  have hQ1ne : orientList p1 rev1 ≠ [] := orientList_ne_nil p1 rev1
  have hQ2ne : orientList p2 rev2 ≠ [] := orientList_ne_nil p2 rev2
  have hsp : splitAt v (pathOfV C').1 = (orientList p1 rev1, orientList p2 rev2) := by
    rw [hP]; exact splitAt_append P.2.1.2.1
  have hsp1 : (splitAt v (pathOfV C').1).1 = orientList p1 rev1 := by rw [hsp]
  have hsp2 : (splitAt v (pathOfV C').1).2 = orientList p2 rev2 := by rw [hsp]
  apply Subtype.ext
  dsimp only [removeV]
  rw [dif_pos (by rw [hsp2]; exact hQ2ne), dif_pos (by rw [hsp1]; exact hQ1ne)]
  have h1 : ∀ hpr, (⟨canonPath n (splitAt v (pathOfV C').1).1, hpr⟩ : CanPath n) = p1 :=
    fun _ => Subtype.ext (by dsimp only; rw [hsp1]; exact hcan1)
  have h2 : ∀ hpr, (⟨canonPath n (splitAt v (pathOfV C').1).2, hpr⟩ : CanPath n) = p2 :=
    fun _ => Subtype.ext (by dsimp only; rw [hsp2]; exact hcan2)
  rw [h1, h2, hP]
  dsimp only [C', mkJoinCover]
  rw [Finset.erase_insert hPnotmem, Finset.insert_comm,
    Finset.insert_erase (Finset.mem_erase.mpr ⟨Ne.symm hne, hp2⟩), Finset.insert_erase hp1]

-- Helper: recover (p, rev) from a nonempty ValidPath Q with canonPath n Q = p.1
lemma orientList_canonPath {n : ℕ} {Q : List (Fin (2 * n + 9))} (hQ : ValidPath n Q) :
    let p : CanPath n := ⟨canonPath n Q, canonPath_valid hQ, canonPath_isCanon hQ.1⟩
    let rev : Bool := decide (¬ isCanon n Q)
    orientList p rev = Q ∧ ((pairOf p).isSame = true → rev = false) := by
  dsimp only
  by_cases hc : isCanon n Q
  · simp [hc, orientList, canonPath_of_isCanon hc]
  · have hrev : decide (¬ isCanon n Q) = true := decide_eq_true hc
    rw [hrev]
    have hnot : ¬ headCol n Q hQ.1 ≤ lastCol n Q hQ.1 := fun hle => hc ⟨hQ.1, hle⟩
    have hcan : canonPath n Q = Q.reverse := by
      unfold canonPath; rw [dif_pos hQ.1, if_neg hnot]
    constructor
    · simp [orientList, hcan]
    · intro hsame
      exfalso
      rw [isSame_iff, pairOf_fst, pairOf_snd] at hsame
      have hheq : headCol n Q.reverse (by simp [hQ.1]) = lastCol n Q.reverse (by simp [hQ.1]) := by
        have h1 : headCol n (canonPath n Q) (canonPath_valid hQ).1 = headCol n Q.reverse (by simp [hQ.1]) :=
          headCol_eq hcan _ _
        have h2 : lastCol n (canonPath n Q) (canonPath_valid hQ).1 = lastCol n Q.reverse (by simp [hQ.1]) :=
          lastCol_eq hcan _ _
        rw [← h1, ← h2]; exact hsame
      unfold headCol lastCol at hheq
      rw [List.head_reverse, List.getLast_reverse] at hheq
      exact hnot (by unfold headCol lastCol; rw [hheq]; exact Color.le_refl _)

lemma card_filter_offDiag {α : Type*} [DecidableEq α] (A B : Finset α) (h : A = B ∨ Disjoint A B) :
    ((A ×ˢ B).filter (fun x => x.1 ≠ x.2)).card =
      if A = B then A.card * (A.card - 1) else A.card * B.card := by
  split_ifs with heq
  · subst heq
    have : (A ×ˢ A).filter (fun x => x.1 ≠ x.2) = A.offDiag := by
      ext ⟨a, b⟩; simp [Finset.mem_offDiag, and_assoc]
    rw [this, Finset.offDiag_card]
    have : A.card * (A.card - 1) = A.card * A.card - A.card := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    exact this.symm
  · have hdisj : Disjoint A B := h.resolve_left heq
    have : (A ×ˢ B).filter (fun x => x.1 ≠ x.2) = A ×ˢ B := by
      rw [Finset.filter_eq_self]
      rintro ⟨a, b⟩ hab heq'
      simp only [Finset.mem_product] at hab
      exact Finset.disjoint_left.mp hdisj hab.1 (by dsimp only at heq'; rw [heq']; exact hab.2)
    rw [this, Finset.card_product]

theorem sum_canCover_insert {n : ℕ} {S : Finset (Fin (2 * n + 9))} {v : Fin (2 * n + 9)}
    (hv : v ∉ S) {nbrs : Color → Bool}
    (hadj : ∀ u ∈ S, adj n v u ↔ nbrs (vcol n u) = true)
    (f : St → ℕ) :
    ∑ C' : CanCover n (insert v S), f (stateOf C') =
      ∑ C : CanCover n S, stepGeneral (vcol n v) nbrs f (stateOf C) := by
  classical
  rw [← Fintype.sum_fiberwise (removeV hv)]
  apply Finset.sum_congr rfl
  intro C _
  have hfib : (∑ C' : { C' : CanCover n (insert v S) // removeV hv C' = C }, f (stateOf C'.1)) =
      ∑ C' ∈ (Finset.univ : Finset (CanCover n (insert v S))).filter (fun C' => removeV hv C' = C),
        f (stateOf C') := by
    exact (Finset.sum_subtype _ (fun _ => by simp) (fun C' => f (stateOf C'))).symm
  rw [hfib]
  let fib := (Finset.univ : Finset (CanCover n (insert v S))).filter (fun C' => removeV hv C' = C)
  let F0 := fib.filter (fun C' => (splitAt v (pathOfV C').1).1 = [] ∧ (splitAt v (pathOfV C').1).2 = [])
  let F1 := fib.filter (fun C' => ((splitAt v (pathOfV C').1).1 = [] ∧ (splitAt v (pathOfV C').1).2 ≠ []) ∨
                                   ((splitAt v (pathOfV C').1).1 ≠ [] ∧ (splitAt v (pathOfV C').1).2 = []))
  let F2 := fib.filter (fun C' => (splitAt v (pathOfV C').1).1 ≠ [] ∧ (splitAt v (pathOfV C').1).2 ≠ [])
  have hpart : ∑ C' ∈ fib, f (stateOf C') =
      (∑ C' ∈ F0, f (stateOf C')) + (∑ C' ∈ F1, f (stateOf C')) + (∑ C' ∈ F2, f (stateOf C')) := by
    have h12 : Disjoint F0 F1 := Finset.disjoint_filter.mpr (fun _ _ h0 h1 => by tauto)
    have h012 : Disjoint (F0 ∪ F1) F2 := by
      rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_filter.mpr (fun _ _ h0 h2 => by tauto),
             Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by tauto)⟩
    have hunion : F0 ∪ F1 ∪ F2 = fib := by
      ext C'; simp only [F0, F1, F2, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases h1 : (splitAt v (pathOfV C').1).1 = [] <;> by_cases h2 : (splitAt v (pathOfV C').1).2 = []
        · exact Or.inl (Or.inl ⟨h, h1, h2⟩)
        · exact Or.inl (Or.inr ⟨h, Or.inl ⟨h1, h2⟩⟩)
        · exact Or.inl (Or.inr ⟨h, Or.inr ⟨h1, h2⟩⟩)
        · exact Or.inr ⟨h, h1, h2⟩
    rw [← hunion, Finset.sum_union h012, Finset.sum_union h12]
  rw [hpart]; unfold stepGeneral
  congr 1
  · congr 1
    · -- Piece 0: F0 = {mkNewCover hv C}
      have hF0 : F0 = {mkNewCover hv C} := by
        ext C'
        simp only [F0, fib, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hrem, hL, hR⟩
          have hPeq : pathOfV C' = mkSinglePath v := by
            apply Subtype.ext
            have hsp := (splitAt_spec (mem_pathOfV C') (pathOfV C').2.1.2.1).1
            rw [hL, hR] at hsp; simpa [mkSinglePath] using hsp
          have hC' : C'.1.erase (pathOfV C') = C.1 := by
            have := congrArg Subtype.val hrem
            dsimp only [removeV] at this
            rw [dif_neg (not_not.mpr hR), dif_neg (not_not.mpr hL)] at this
            exact this
          apply Subtype.ext
          dsimp only [mkNewCover]
          rw [← hC', ← hPeq, Finset.insert_erase (pathOfV_mem C')]
        · rintro rfl
          refine ⟨removeV_mkNewCover hv C, ?_, ?_⟩
          · have hP : pathOfV (mkNewCover hv C) = mkSinglePath v :=
              (eq_pathOfV_of_mem (mkNewCover hv C) (Finset.mem_insert_self _ _) (by simp [mkSinglePath])).symm
            rw [hP]; simp [mkSinglePath, splitAt]
          · have hP : pathOfV (mkNewCover hv C) = mkSinglePath v :=
              (eq_pathOfV_of_mem (mkNewCover hv C) (Finset.mem_insert_self _ _) (by simp [mkSinglePath])).symm
            rw [hP]; simp [mkSinglePath, splitAt]
      rw [hF0, Finset.sum_singleton, stateOf_mkNewCover]
    · -- Piece 1: bijection between S1 and F1
      let S1 := (extSpecs (vcol n v) nbrs).sigma (fun x => C.1.filter (fun p => pairOf p = x.1))
      have hS1_sum : ∑ y ∈ S1, f (((stateOf C).dec y.1.1).inc (extNewPair (vcol n v) y.1.1 y.1.2.1 y.1.2.2)) =
          ∑ x ∈ extSpecs (vcol n v) nbrs, (stateOf C).get x.1 * f (((stateOf C).dec x.1).inc (extNewPair (vcol n v) x.1 x.2.1 x.2.2)) := by
        rw [Finset.sum_sigma]
        apply Finset.sum_congr rfl; intro x _
        dsimp only
        rw [Finset.sum_const, smul_eq_mul, stateOf_get]
      rw [← hS1_sum]
      symm
      let j1 : CanCover n (insert v S) → (x : PairType × Bool × Bool) × CanPath n := fun C' =>
        let P := pathOfV C'; let lr := splitAt v P.1
        if hL : lr.1 = [] then
          if hR : lr.2 ≠ [] then
            let p : CanPath n := ⟨canonPath n lr.2, canonPath_valid (validPath_split_right P.2.1 (splitAt_spec (mem_pathOfV C') P.2.1.2.1).1 hR), canonPath_isCanon hR⟩
            ⟨(pairOf p, true, decide (¬ isCanon n lr.2)), p⟩
          else ⟨(.AA, false, false), mkSinglePath v⟩
        else
          let p : CanPath n := ⟨canonPath n lr.1, canonPath_valid (validPath_split_left P.2.1 (splitAt_spec (mem_pathOfV C') P.2.1.2.1).1 hL), canonPath_isCanon hL⟩
          ⟨(pairOf p, false, decide (¬ isCanon n lr.1)), p⟩
      have hj1_mem : ∀ C' ∈ F1, j1 C' ∈ S1 := by
        intro C' hC'
        simp only [F1, fib, Finset.mem_filter, Finset.mem_univ, true_and] at hC'
        rcases hC' with ⟨hrem, ⟨hL, hR⟩ | ⟨hL, hR⟩⟩
        · dsimp only [j1]; rw [dif_pos hL, dif_pos hR]
          let P := pathOfV C'; have hsp := splitAt_spec (mem_pathOfV C') P.2.1.2.1
          have hRval : ValidPath n (splitAt v P.1).2 := validPath_split_right P.2.1 hsp.1 hR
          let p : CanPath n := ⟨canonPath n (splitAt v P.1).2, canonPath_valid hRval, canonPath_isCanon hR⟩
          have hor := orientList_canonPath hRval
          have hpC : p ∈ C.1 := by rw [← hrem]; dsimp only [removeV]; rw [dif_pos hR, dif_neg (not_not.mpr hL)]; exact Finset.mem_insert_self _ _
          refine Finset.mem_sigma.mpr ⟨?_, Finset.mem_filter.mpr ⟨hpC, rfl⟩⟩
          simp only [extSpecs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true, ↓reduceIte]
          refine ⟨mem_allPairTypes _, hor.2, ?_, ?_⟩
          · have hRmemS : ((splitAt v P.1).2).head hR ∈ S := C.2.1 p hpC _ (mem_canonPath.mpr (List.head_mem hR))
            have hcolH : headCol n (splitAt v P.1).2 hR = (orientEnds (pairOf p) (decide (¬ isCanon n (splitAt v P.1).2))).1 :=
              (headCol_eq hor.1.symm hR (orientList_ne_nil p _)).trans (headCol_orientList p _)
            rw [← hcolH]; exact (hadj _ hRmemS).mp (adj_v_head_of_split P.2.1 hsp.1 hR)
          · have hPeq : P.1 = v :: (splitAt v P.1).2 := by simpa [hL] using hsp.1
            have hh : headCol n P.1 P.2.1.1 = vcol n v := by
              exact (headCol_eq hPeq P.2.1.1 (by simp)).trans rfl
            have hl : lastCol n P.1 P.2.1.1 = (orientEnds (pairOf p) (decide (¬ isCanon n (splitAt v P.1).2))).2 := by
              have h1 : lastCol n P.1 P.2.1.1 = lastCol n (v :: (splitAt v P.1).2) (by simp) := lastCol_eq hPeq _ _
              have h2 : lastCol n (v :: (splitAt v P.1).2) (by simp) = lastCol n (splitAt v P.1).2 hR := by
                unfold lastCol; rw [List.getLast_cons hR]
              exact h1.trans (h2.trans ((lastCol_eq hor.1.symm hR (orientList_ne_nil p _)).trans (lastCol_orientList p _)))
            rw [← hh, ← hl]; exact P.2.2.2
        · dsimp only [j1]; rw [dif_neg hL]
          let P := pathOfV C'; have hsp := splitAt_spec (mem_pathOfV C') P.2.1.2.1
          have hLval : ValidPath n (splitAt v P.1).1 := validPath_split_left P.2.1 hsp.1 hL
          let p : CanPath n := ⟨canonPath n (splitAt v P.1).1, canonPath_valid hLval, canonPath_isCanon hL⟩
          have hor := orientList_canonPath hLval
          have hpC : p ∈ C.1 := by rw [← hrem]; dsimp only [removeV]; rw [dif_neg (not_not.mpr hR), dif_pos hL]; exact Finset.mem_insert_self _ _
          refine Finset.mem_sigma.mpr ⟨?_, Finset.mem_filter.mpr ⟨hpC, rfl⟩⟩
          simp only [extSpecs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true, Bool.false_eq_true, ↓reduceIte]
          refine ⟨mem_allPairTypes _, hor.2, ?_, ?_⟩
          · have hLmemS : ((splitAt v P.1).1).getLast hL ∈ S := C.2.1 p hpC _ (mem_canonPath.mpr (List.getLast_mem hL))
            have hcolL : lastCol n (splitAt v P.1).1 hL = (orientEnds (pairOf p) (decide (¬ isCanon n (splitAt v P.1).1))).2 :=
              (lastCol_eq hor.1.symm hL (orientList_ne_nil p _)).trans (lastCol_orientList p _)
            rw [← hcolL]; exact (hadj _ hLmemS).mp (adj_symm n (adj_last_v_of_split P.2.1 hsp.1 hL))
          · have hPeq : P.1 = (splitAt v P.1).1 ++ [v] := by simpa [hR] using hsp.1
            have hh : headCol n P.1 P.2.1.1 = (orientEnds (pairOf p) (decide (¬ isCanon n (splitAt v P.1).1))).1 := by
              have h1 : headCol n P.1 P.2.1.1 = headCol n ((splitAt v P.1).1 ++ [v]) (by simp) := headCol_eq hPeq _ _
              have h2 : headCol n ((splitAt v P.1).1 ++ [v]) (by simp) = headCol n (splitAt v P.1).1 hL := by
                unfold headCol; rw [List.head_append_of_ne_nil hL]
              exact h1.trans (h2.trans ((headCol_eq hor.1.symm hL (orientList_ne_nil p _)).trans (headCol_orientList p _)))
            have hl : lastCol n P.1 P.2.1.1 = vcol n v := by
              have h1 : lastCol n P.1 P.2.1.1 = lastCol n ((splitAt v P.1).1 ++ [v]) (by simp) := lastCol_eq hPeq _ _
              exact h1.trans (by unfold lastCol; rw [List.getLast_append_of_ne_nil _ (by simp)]; rfl)
            rw [← hh, ← hl]; exact P.2.2.2
      refine Finset.sum_nbij'
        (fun y => if hy : y ∈ S1 then
            mkExtCover hv hadj C y.2 (Finset.mem_filter.mp (Finset.mem_sigma.mp hy).2).1 y.1.2.1 y.1.2.2
              (by rw [(Finset.mem_filter.mp (Finset.mem_sigma.mp hy).2).2]; exact (Finset.mem_sigma.mp hy).1)
          else mkNewCover hv C)
        j1 ?_ hj1_mem ?_ ?_ ?_
      · -- forward maps into F1
        intro y hy; rw [dif_pos hy]
        have hx := (Finset.mem_sigma.mp hy).1
        have hp := (Finset.mem_filter.mp (Finset.mem_sigma.mp hy).2).1
        have hpt := (Finset.mem_filter.mp (Finset.mem_sigma.mp hy).2).2
        have hspec : (pairOf y.2, y.1.2.1, y.1.2.2) ∈ extSpecs (vcol n v) nbrs := by rw [hpt]; exact hx
        simp only [F1, fib, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨removeV_mkExtCover hv hadj C y.2 hp y.1.2.1 y.1.2.2 hspec, ?_⟩
        let P := mkExtPath hv hadj C y.2 hp y.1.2.1 y.1.2.2 hspec
        have hP : pathOfV (mkExtCover hv hadj C y.2 hp y.1.2.1 y.1.2.2 hspec) = P :=
          (eq_pathOfV_of_mem _ (Finset.mem_insert_self _ _) (by dsimp only [P, mkExtPath, extList]; simp)).symm
        have hsp : splitAt v (pathOfV (mkExtCover hv hadj C y.2 hp y.1.2.1 y.1.2.2 hspec)).1 =
            (if y.1.2.1 then [] else orientList y.2 y.1.2.2, if y.1.2.1 then orientList y.2 y.1.2.2 else []) := by
          rw [hP]; exact splitAt_append P.2.1.2.1
        rw [hsp]
        cases y.1.2.1
        · exact Or.inr ⟨orientList_ne_nil y.2 y.1.2.2, rfl⟩
        · exact Or.inl ⟨rfl, orientList_ne_nil y.2 y.1.2.2⟩
      · -- left inverse: j1 (i y) = y
        rintro ⟨⟨pt, prepend, rev⟩, p⟩ hy
        rw [dif_pos hy]
        have hx := (Finset.mem_sigma.mp hy).1
        have hp := (Finset.mem_filter.mp (Finset.mem_sigma.mp hy).2).1
        have hpt := (Finset.mem_filter.mp (Finset.mem_sigma.mp hy).2).2
        have hspec : (pairOf p, prepend, rev) ∈ extSpecs (vcol n v) nbrs := by rw [hpt]; exact hx
        have hspec' := hspec
        simp only [extSpecs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hspec'
        let P := mkExtPath hv hadj C p hp prepend rev hspec
        have hP : pathOfV (mkExtCover hv hadj C p hp prepend rev hspec) = P :=
          (eq_pathOfV_of_mem _ (Finset.mem_insert_self _ _) (by dsimp only [P, mkExtPath, extList]; simp)).symm
        have hsp : splitAt v (pathOfV (mkExtCover hv hadj C p hp prepend rev hspec)).1 =
            (if prepend then [] else orientList p rev, if prepend then orientList p rev else []) := by
          rw [hP]; exact splitAt_append P.2.1.2.1
        have hcan := canonPath_orientList p rev hspec'.2.1
        have hisc := isCanon_orientList_iff p rev hspec'.2.1
        have hrev_eq : decide (¬ isCanon n (orientList p rev)) = rev := by
          cases rev
          · exact decide_eq_false (not_not.mpr (hisc.mpr rfl))
          · exact decide_eq_true (fun h => Bool.noConfusion (hisc.mp h))
        cases prepend
        · have hsp1 : (splitAt v (pathOfV (mkExtCover hv hadj C p hp false rev hspec)).1).1 = orientList p rev := by rw [hsp]; rfl
          dsimp only [j1]; rw [dif_neg (by rw [hsp1]; exact orientList_ne_nil p rev)]
          have hne1 : (splitAt v (pathOfV (mkExtCover hv hadj C p hp false rev hspec)).1).1 ≠ [] := by rw [hsp1]; exact orientList_ne_nil p rev
          have hp_eq : (⟨canonPath n (splitAt v (pathOfV (mkExtCover hv hadj C p hp false rev hspec)).1).1,
              canonPath_valid (validPath_split_left (pathOfV (mkExtCover hv hadj C p hp false rev hspec)).2.1
                (splitAt_spec (mem_pathOfV _) (pathOfV _).2.1.2.1).1 hne1),
              canonPath_isCanon hne1⟩ : CanPath n) = p := Subtype.ext (by dsimp only; rw [hsp1]; exact hcan)
          refine Sigma.ext ?_ (heq_of_eq hp_eq)
          · simp only [Prod.mk.injEq]; exact ⟨by rw [hp_eq]; exact hpt, trivial, by rw [hsp1, hrev_eq]⟩
        · have hsp1 : (splitAt v (pathOfV (mkExtCover hv hadj C p hp true rev hspec)).1).1 = [] := by rw [hsp]; rfl
          have hsp2 : (splitAt v (pathOfV (mkExtCover hv hadj C p hp true rev hspec)).1).2 = orientList p rev := by rw [hsp]; rfl
          dsimp only [j1]; rw [dif_pos hsp1, dif_pos (by rw [hsp2]; exact orientList_ne_nil p rev)]
          have hne2 : (splitAt v (pathOfV (mkExtCover hv hadj C p hp true rev hspec)).1).2 ≠ [] := by rw [hsp2]; exact orientList_ne_nil p rev
          have hp_eq : (⟨canonPath n (splitAt v (pathOfV (mkExtCover hv hadj C p hp true rev hspec)).1).2,
              canonPath_valid (validPath_split_right (pathOfV (mkExtCover hv hadj C p hp true rev hspec)).2.1
                (splitAt_spec (mem_pathOfV _) (pathOfV _).2.1.2.1).1 hne2),
              canonPath_isCanon hne2⟩ : CanPath n) = p := Subtype.ext (by dsimp only; rw [hsp2]; exact hcan)
          refine Sigma.ext ?_ (heq_of_eq hp_eq)
          · simp only [Prod.mk.injEq]; exact ⟨by rw [hp_eq]; exact hpt, trivial, by rw [hsp2, hrev_eq]⟩
      · -- right inverse: i (j1 C') = C'
        intro C' hC'
        have hmem := hj1_mem C' hC'
        rw [dif_pos hmem]
        simp only [F1, fib, Finset.mem_filter, Finset.mem_univ, true_and] at hC'
        rcases hC' with ⟨hrem, ⟨hL, hR⟩ | ⟨hL, hR⟩⟩
        · apply Subtype.ext; dsimp only [mkExtCover]
          let P := pathOfV C'; have hsp := splitAt_spec (mem_pathOfV C') P.2.1.2.1
          have hRval : ValidPath n (splitAt v P.1).2 := validPath_split_right P.2.1 hsp.1 hR
          let p : CanPath n := ⟨canonPath n (splitAt v P.1).2, canonPath_valid hRval, canonPath_isCanon hR⟩
          have hor := orientList_canonPath hRval
          have hCeq : C.1 = insert p (C'.1.erase P) := by
            rw [← hrem]; dsimp only [removeV]; rw [dif_pos hR, dif_neg (not_not.mpr hL)]
          have hpnot : p ∉ C'.1.erase P := by
            intro hpE
            exact C'.2.2.1 p (Finset.mem_of_mem_erase hpE) P (pathOfV_mem C') (Finset.mem_erase.mp hpE).1
              _ (mem_canonPath.mpr (List.head_mem hR)) (Eq.mp (congrArg (fun l => ((splitAt v P.1).2).head hR ∈ l) hsp.1.symm) (List.mem_append_right _ (List.head_mem hR)))
          have hCerase : C.1.erase p = C'.1.erase P := by rw [hCeq, Finset.erase_insert hpnot]
          have hj1_2 : (j1 C').2 = p := by dsimp only [j1]; rw [dif_pos hL, dif_pos hR]
          trans insert P (C'.1.erase P)
          · congr 1
            · apply Subtype.ext; dsimp only [mkExtPath, extList, j1]
              simp only [dif_pos hL, dif_pos hR, ↓reduceIte, List.nil_append]
              rw [hor.1]; simpa [hL] using hsp.1.symm
            · rw [hj1_2, hCerase]
          · exact Finset.insert_erase (pathOfV_mem C')
        · apply Subtype.ext; dsimp only [mkExtCover]
          let P := pathOfV C'; have hsp := splitAt_spec (mem_pathOfV C') P.2.1.2.1
          have hLval : ValidPath n (splitAt v P.1).1 := validPath_split_left P.2.1 hsp.1 hL
          let p : CanPath n := ⟨canonPath n (splitAt v P.1).1, canonPath_valid hLval, canonPath_isCanon hL⟩
          have hor := orientList_canonPath hLval
          have hCeq : C.1 = insert p (C'.1.erase P) := by
            rw [← hrem]; dsimp only [removeV]; rw [dif_neg (not_not.mpr hR), dif_pos hL]
          have hpnot : p ∉ C'.1.erase P := by
            intro hpE
            exact C'.2.2.1 p (Finset.mem_of_mem_erase hpE) P (pathOfV_mem C') (Finset.mem_erase.mp hpE).1
              _ (mem_canonPath.mpr (List.head_mem hL)) (Eq.mp (congrArg (fun l => ((splitAt v P.1).1).head hL ∈ l) hsp.1.symm) (List.mem_append_left _ (List.mem_append_left _ (List.head_mem hL))))
          have hCerase : C.1.erase p = C'.1.erase P := by rw [hCeq, Finset.erase_insert hpnot]
          have hj1_2 : (j1 C').2 = p := by dsimp only [j1]; rw [dif_neg hL]
          trans insert P (C'.1.erase P)
          · congr 1
            · apply Subtype.ext; dsimp only [mkExtPath, extList, j1]
              simp only [dif_neg hL, Bool.false_eq_true, ↓reduceIte, List.append_nil]
              rw [hor.1]; simpa [hR] using hsp.1.symm
            · rw [hj1_2, hCerase]
          · exact Finset.insert_erase (pathOfV_mem C')
      · -- value equality
        intro y hy; rw [dif_pos hy]
        have hpt := (Finset.mem_filter.mp (Finset.mem_sigma.mp hy).2).2
        rw [stateOf_mkExtCover, hpt]
  · -- Piece 2: bijection between S2 and F2
    let S2 := (joinSpecs nbrs).sigma (fun x =>
      ((C.1.filter (fun p => pairOf p = x.1.1)) ×ˢ (C.1.filter (fun p => pairOf p = x.2.1))).filter (fun pq => pq.1 ≠ pq.2))
    have hS2_sum : ∑ y ∈ S2,
        f ((((stateOf C).dec y.1.1.1).dec y.1.2.1).inc (mkPair (orientEnds y.1.1.1 y.1.1.2).1 (orientEnds y.1.2.1 y.1.2.2).2)) =
        ∑ x ∈ joinSpecs nbrs,
          (if x.1.1 = x.2.1 then (stateOf C).get x.1.1 * ((stateOf C).get x.1.1 - 1) else (stateOf C).get x.1.1 * (stateOf C).get x.2.1) *
          f ((((stateOf C).dec x.1.1).dec x.2.1).inc (mkPair (orientEnds x.1.1 x.1.2).1 (orientEnds x.2.1 x.2.2).2)) := by
      rw [Finset.sum_sigma]
      apply Finset.sum_congr rfl; intro x _
      dsimp only
      rw [Finset.sum_const, smul_eq_mul]
      congr 1
      have hdisj : (C.1.filter (fun p => pairOf p = x.1.1)) = (C.1.filter (fun p => pairOf p = x.2.1)) ∨
          Disjoint (C.1.filter (fun p => pairOf p = x.1.1)) (C.1.filter (fun p => pairOf p = x.2.1)) := by
        by_cases heq : x.1.1 = x.2.1
        · left; rw [heq]
        · right; exact Finset.disjoint_filter.mpr (fun _ _ h1 h2 => heq (h1.symm.trans h2))
      rw [card_filter_offDiag _ _ hdisj]
      by_cases heq : x.1.1 = x.2.1
      · simp [heq, stateOf_get]
      · rw [if_neg heq]
        by_cases hfeq : C.1.filter (fun p => pairOf p = x.1.1) = C.1.filter (fun p => pairOf p = x.2.1)
        · have hempty : C.1.filter (fun p => pairOf p = x.1.1) = ∅ := by
            ext p; simp only [Finset.notMem_empty, iff_false]; intro hp
            have hp2 : p ∈ C.1.filter (fun p => pairOf p = x.2.1) := hfeq ▸ hp
            exact heq ((Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hp2).2)
          rw [if_pos hfeq, stateOf_get, stateOf_get, hempty]; simp
        · rw [if_neg hfeq, stateOf_get, stateOf_get]
    rw [← hS2_sum]
    symm
    let j2 : CanCover n (insert v S) → (x : (PairType × Bool) × (PairType × Bool)) × (CanPath n × CanPath n) :=
      fun C' =>
        let P := pathOfV C'; let lr := splitAt v P.1
        if hL : lr.1 ≠ [] then
          if hR : lr.2 ≠ [] then
            let p1 : CanPath n := ⟨canonPath n lr.1, canonPath_valid (validPath_split_left P.2.1 (splitAt_spec (mem_pathOfV C') P.2.1.2.1).1 hL), canonPath_isCanon hL⟩
            let p2 : CanPath n := ⟨canonPath n lr.2, canonPath_valid (validPath_split_right P.2.1 (splitAt_spec (mem_pathOfV C') P.2.1.2.1).1 hR), canonPath_isCanon hR⟩
            ⟨((pairOf p1, decide (¬ isCanon n lr.1)), (pairOf p2, decide (¬ isCanon n lr.2))), (p1, p2)⟩
          else ⟨((.AA, false), (.AA, false)), (mkSinglePath v, mkSinglePath v)⟩
        else ⟨((.AA, false), (.AA, false)), (mkSinglePath v, mkSinglePath v)⟩
    have hj2_mem : ∀ C' ∈ F2, j2 C' ∈ S2 := by
      intro C' hC'
      simp only [F2, fib, Finset.mem_filter, Finset.mem_univ, true_and] at hC'
      rcases hC' with ⟨hrem, hL, hR⟩
      dsimp only [j2]; rw [dif_pos hL, dif_pos hR]
      let P := pathOfV C'; have hsp := splitAt_spec (mem_pathOfV C') P.2.1.2.1
      have hLval : ValidPath n (splitAt v P.1).1 := validPath_split_left P.2.1 hsp.1 hL
      have hRval : ValidPath n (splitAt v P.1).2 := validPath_split_right P.2.1 hsp.1 hR
      let p1 : CanPath n := ⟨canonPath n (splitAt v P.1).1, canonPath_valid hLval, canonPath_isCanon hL⟩
      let p2 : CanPath n := ⟨canonPath n (splitAt v P.1).2, canonPath_valid hRval, canonPath_isCanon hR⟩
      have hor1 := orientList_canonPath hLval
      have hor2 := orientList_canonPath hRval
      have hp1C : p1 ∈ C.1 := by rw [← hrem]; dsimp only [removeV]; rw [dif_pos hR, dif_pos hL]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have hp2C : p2 ∈ C.1 := by rw [← hrem]; dsimp only [removeV]; rw [dif_pos hR, dif_pos hL]; exact Finset.mem_insert_self _ _
      have hpne : p1 ≠ p2 := by
        intro heq
        have hxL : ((splitAt v P.1).1).head hL ∈ (splitAt v P.1).1 := List.head_mem hL
        have hxR : ((splitAt v P.1).1).head hL ∈ (splitAt v P.1).2 := by
          have h1 : ((splitAt v P.1).1).head hL ∈ p1.1 := mem_canonPath.mpr hxL
          rw [heq] at h1; exact mem_canonPath.mp h1
        have hnd := P.2.1.2.1; rw [hsp.1] at hnd
        exact (List.nodup_append.mp hnd).2.2 _ (List.mem_append_left _ hxL) _ hxR rfl
      refine Finset.mem_sigma.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hp1C, rfl⟩, Finset.mem_filter.mpr ⟨hp2C, rfl⟩⟩, hpne⟩⟩
      simp only [joinSpecs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
      refine ⟨⟨mem_allPairTypes _, mem_allPairTypes _⟩, hor1.2, hor2.2, ?_, ?_, ?_⟩
      · have hLmemS : ((splitAt v P.1).1).getLast hL ∈ S := C.2.1 p1 hp1C _ (mem_canonPath.mpr (List.getLast_mem hL))
        have hcolL : lastCol n (splitAt v P.1).1 hL = (orientEnds (pairOf p1) (decide (¬ isCanon n (splitAt v P.1).1))).2 :=
          (lastCol_eq hor1.1.symm hL (orientList_ne_nil p1 _)).trans (lastCol_orientList p1 _)
        rw [← hcolL]; exact (hadj _ hLmemS).mp (adj_symm n (adj_last_v_of_split P.2.1 hsp.1 hL))
      · have hRmemS : ((splitAt v P.1).2).head hR ∈ S := C.2.1 p2 hp2C _ (mem_canonPath.mpr (List.head_mem hR))
        have hcolR : headCol n (splitAt v P.1).2 hR = (orientEnds (pairOf p2) (decide (¬ isCanon n (splitAt v P.1).2))).1 :=
          (headCol_eq hor2.1.symm hR (orientList_ne_nil p2 _)).trans (headCol_orientList p2 _)
        rw [← hcolR]; exact (hadj _ hRmemS).mp (adj_v_head_of_split P.2.1 hsp.1 hR)
      · have hh : headCol n P.1 P.2.1.1 = (orientEnds (pairOf p1) (decide (¬ isCanon n (splitAt v P.1).1))).1 := by
          have h1 : headCol n P.1 P.2.1.1 = headCol n ((splitAt v P.1).1 ++ [v] ++ (splitAt v P.1).2) (by simp) := headCol_eq hsp.1 _ _
          have h2 : headCol n ((splitAt v P.1).1 ++ [v] ++ (splitAt v P.1).2) (by simp) = headCol n (splitAt v P.1).1 hL := by
            unfold headCol; rw [List.head_append_of_ne_nil (by simp), List.head_append_of_ne_nil hL]
          exact h1.trans (h2.trans ((headCol_eq hor1.1.symm hL (orientList_ne_nil p1 _)).trans (headCol_orientList p1 _)))
        have hl : lastCol n P.1 P.2.1.1 = (orientEnds (pairOf p2) (decide (¬ isCanon n (splitAt v P.1).2))).2 := by
          have h1 : lastCol n P.1 P.2.1.1 = lastCol n ((splitAt v P.1).1 ++ [v] ++ (splitAt v P.1).2) (by simp) := lastCol_eq hsp.1 _ _
          have h2 : lastCol n ((splitAt v P.1).1 ++ [v] ++ (splitAt v P.1).2) (by simp) = lastCol n (splitAt v P.1).2 hR := by
            unfold lastCol; rw [List.getLast_append_of_ne_nil _ hR]
          exact h1.trans (h2.trans ((lastCol_eq hor2.1.symm hR (orientList_ne_nil p2 _)).trans (lastCol_orientList p2 _)))
        rw [← hh, ← hl]; exact P.2.2.2
    refine Finset.sum_nbij'
      (fun y => if hy : y ∈ S2 then
          have hy' := Finset.mem_sigma.mp hy
          have hy2 := Finset.mem_filter.mp hy'.2
          have hyp := Finset.mem_product.mp hy2.1
          mkJoinCover hv hadj C y.2.1 y.2.2 (Finset.mem_filter.mp hyp.1).1 (Finset.mem_filter.mp hyp.2).1 hy2.2
            y.1.1.2 y.1.2.2 (by rw [(Finset.mem_filter.mp hyp.1).2, (Finset.mem_filter.mp hyp.2).2]; exact hy'.1)
        else mkNewCover hv C)
      j2 ?_ hj2_mem ?_ ?_ ?_
    · -- forward maps into F2
      intro y hy; rw [dif_pos hy]
      have hy' := Finset.mem_sigma.mp hy
      have hy2 := Finset.mem_filter.mp hy'.2
      have hyp := Finset.mem_product.mp hy2.1
      have hp1 := (Finset.mem_filter.mp hyp.1).1; have hpt1 := (Finset.mem_filter.mp hyp.1).2
      have hp2 := (Finset.mem_filter.mp hyp.2).1; have hpt2 := (Finset.mem_filter.mp hyp.2).2
      have hspec : ((pairOf y.2.1, y.1.1.2), (pairOf y.2.2, y.1.2.2)) ∈ joinSpecs nbrs := by rw [hpt1, hpt2]; exact hy'.1
      simp only [F2, fib, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨removeV_mkJoinCover hv hadj C y.2.1 y.2.2 hp1 hp2 hy2.2 y.1.1.2 y.1.2.2 hspec, ?_, ?_⟩
      · let P := mkJoinPath hv hadj C y.2.1 y.2.2 hp1 hp2 hy2.2 y.1.1.2 y.1.2.2 hspec
        have hP : pathOfV (mkJoinCover hv hadj C y.2.1 y.2.2 hp1 hp2 hy2.2 y.1.1.2 y.1.2.2 hspec) = P :=
          (eq_pathOfV_of_mem _ (Finset.mem_insert_self _ _) (by dsimp only [P, mkJoinPath, joinList]; simp)).symm
        have hsp : splitAt v (pathOfV (mkJoinCover hv hadj C y.2.1 y.2.2 hp1 hp2 hy2.2 y.1.1.2 y.1.2.2 hspec)).1 =
            (orientList y.2.1 y.1.1.2, orientList y.2.2 y.1.2.2) := by rw [hP]; exact splitAt_append P.2.1.2.1
        rw [hsp]; exact orientList_ne_nil y.2.1 y.1.1.2
      · let P := mkJoinPath hv hadj C y.2.1 y.2.2 hp1 hp2 hy2.2 y.1.1.2 y.1.2.2 hspec
        have hP : pathOfV (mkJoinCover hv hadj C y.2.1 y.2.2 hp1 hp2 hy2.2 y.1.1.2 y.1.2.2 hspec) = P :=
          (eq_pathOfV_of_mem _ (Finset.mem_insert_self _ _) (by dsimp only [P, mkJoinPath, joinList]; simp)).symm
        have hsp : splitAt v (pathOfV (mkJoinCover hv hadj C y.2.1 y.2.2 hp1 hp2 hy2.2 y.1.1.2 y.1.2.2 hspec)).1 =
            (orientList y.2.1 y.1.1.2, orientList y.2.2 y.1.2.2) := by rw [hP]; exact splitAt_append P.2.1.2.1
        rw [hsp]; exact orientList_ne_nil y.2.2 y.1.2.2
    · -- left inverse: j2 (i y) = y
      rintro ⟨⟨⟨pt1, rev1⟩, ⟨pt2, rev2⟩⟩, ⟨p1, p2⟩⟩ hy
      rw [dif_pos hy]
      have hy' := Finset.mem_sigma.mp hy
      have hy2 := Finset.mem_filter.mp hy'.2
      have hyp := Finset.mem_product.mp hy2.1
      have hp1 := (Finset.mem_filter.mp hyp.1).1; have hpt1 := (Finset.mem_filter.mp hyp.1).2
      have hp2 := (Finset.mem_filter.mp hyp.2).1; have hpt2 := (Finset.mem_filter.mp hyp.2).2
      have hspec : ((pairOf p1, rev1), (pairOf p2, rev2)) ∈ joinSpecs nbrs := by rw [hpt1, hpt2]; exact hy'.1
      have hspec' := hspec
      simp only [joinSpecs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hspec'
      let P := mkJoinPath hv hadj C p1 p2 hp1 hp2 hy2.2 rev1 rev2 hspec
      have hP : pathOfV (mkJoinCover hv hadj C p1 p2 hp1 hp2 hy2.2 rev1 rev2 hspec) = P :=
        (eq_pathOfV_of_mem _ (Finset.mem_insert_self _ _) (by dsimp only [P, mkJoinPath, joinList]; simp)).symm
      have hsp : splitAt v (pathOfV (mkJoinCover hv hadj C p1 p2 hp1 hp2 hy2.2 rev1 rev2 hspec)).1 =
          (orientList p1 rev1, orientList p2 rev2) := by rw [hP]; exact splitAt_append P.2.1.2.1
      have hsp1 : (splitAt v (pathOfV (mkJoinCover hv hadj C p1 p2 hp1 hp2 hy2.2 rev1 rev2 hspec)).1).1 = orientList p1 rev1 := by rw [hsp]
      have hsp2 : (splitAt v (pathOfV (mkJoinCover hv hadj C p1 p2 hp1 hp2 hy2.2 rev1 rev2 hspec)).1).2 = orientList p2 rev2 := by rw [hsp]
      have hcan1 := canonPath_orientList p1 rev1 hspec'.2.1
      have hcan2 := canonPath_orientList p2 rev2 hspec'.2.2.1
      have hrev1 : decide (¬ isCanon n (orientList p1 rev1)) = rev1 := by
        have h1 := isCanon_orientList_iff p1 rev1 hspec'.2.1
        cases rev1
        · exact decide_eq_false (not_not.mpr (h1.mpr rfl))
        · exact decide_eq_true (fun h => Bool.noConfusion (h1.mp h))
      have hrev2 : decide (¬ isCanon n (orientList p2 rev2)) = rev2 := by
        have h2 := isCanon_orientList_iff p2 rev2 hspec'.2.2.1
        cases rev2
        · exact decide_eq_false (not_not.mpr (h2.mpr rfl))
        · exact decide_eq_true (fun h => Bool.noConfusion (h2.mp h))
      dsimp only [j2]; rw [dif_pos (by rw [hsp1]; exact orientList_ne_nil p1 rev1), dif_pos (by rw [hsp2]; exact orientList_ne_nil p2 rev2)]
      have hne1 : (splitAt v (pathOfV (mkJoinCover hv hadj C p1 p2 hp1 hp2 hy2.2 rev1 rev2 hspec)).1).1 ≠ [] := by rw [hsp1]; exact orientList_ne_nil p1 rev1
      have hne2 : (splitAt v (pathOfV (mkJoinCover hv hadj C p1 p2 hp1 hp2 hy2.2 rev1 rev2 hspec)).1).2 ≠ [] := by rw [hsp2]; exact orientList_ne_nil p2 rev2
      have hp1_eq : (⟨canonPath n (splitAt v (pathOfV (mkJoinCover hv hadj C p1 p2 hp1 hp2 hy2.2 rev1 rev2 hspec)).1).1,
          canonPath_valid (validPath_split_left (pathOfV (mkJoinCover hv hadj C p1 p2 hp1 hp2 hy2.2 rev1 rev2 hspec)).2.1
            (splitAt_spec (mem_pathOfV _) (pathOfV _).2.1.2.1).1 hne1), canonPath_isCanon hne1⟩ : CanPath n) = p1 :=
        Subtype.ext (by dsimp only; rw [hsp1]; exact hcan1)
      have hp2_eq : (⟨canonPath n (splitAt v (pathOfV (mkJoinCover hv hadj C p1 p2 hp1 hp2 hy2.2 rev1 rev2 hspec)).1).2,
          canonPath_valid (validPath_split_right (pathOfV (mkJoinCover hv hadj C p1 p2 hp1 hp2 hy2.2 rev1 rev2 hspec)).2.1
            (splitAt_spec (mem_pathOfV _) (pathOfV _).2.1.2.1).1 hne2), canonPath_isCanon hne2⟩ : CanPath n) = p2 :=
        Subtype.ext (by dsimp only; rw [hsp2]; exact hcan2)
      refine Sigma.ext ?_ (heq_of_eq (Prod.ext hp1_eq hp2_eq))
      · simp only [Prod.mk.injEq]; exact ⟨⟨by rw [hp1_eq]; exact hpt1, by rw [hsp1, hrev1]⟩, ⟨by rw [hp2_eq]; exact hpt2, by rw [hsp2, hrev2]⟩⟩
    · -- right inverse: i (j2 C') = C'
      intro C' hC'
      have hmem := hj2_mem C' hC'
      dsimp only; rw [dif_pos hmem]
      simp only [F2, fib, Finset.mem_filter, Finset.mem_univ, true_and] at hC'
      rcases hC' with ⟨hrem, hL, hR⟩
      apply Subtype.ext; dsimp only [mkJoinCover]
      let P := pathOfV C'; have hsp := splitAt_spec (mem_pathOfV C') P.2.1.2.1
      have hLval : ValidPath n (splitAt v P.1).1 := validPath_split_left P.2.1 hsp.1 hL
      have hRval : ValidPath n (splitAt v P.1).2 := validPath_split_right P.2.1 hsp.1 hR
      let p1 : CanPath n := ⟨canonPath n (splitAt v P.1).1, canonPath_valid hLval, canonPath_isCanon hL⟩
      let p2 : CanPath n := ⟨canonPath n (splitAt v P.1).2, canonPath_valid hRval, canonPath_isCanon hR⟩
      have hor1 := orientList_canonPath hLval
      have hor2 := orientList_canonPath hRval
      have hCeq : C.1 = insert p2 (insert p1 (C'.1.erase P)) := by
        rw [← hrem]; dsimp only [removeV]; rw [dif_pos hR, dif_pos hL]
      have hp1not : p1 ∉ C'.1.erase P := by
        intro hpE
        have hx : ((splitAt v P.1).1).head hL ∈ P.1 :=
          Eq.mp (congrArg (fun l => ((splitAt v P.1).1).head hL ∈ l) hsp.1.symm) (List.mem_append_left _ (List.mem_append_left _ (List.head_mem hL)))
        exact C'.2.2.1 p1 (Finset.mem_of_mem_erase hpE) P (pathOfV_mem C') (Finset.mem_erase.mp hpE).1
          _ (mem_canonPath.mpr (List.head_mem hL)) hx
      have hp2not : p2 ∉ C'.1.erase P := by
        intro hpE
        have hx : ((splitAt v P.1).2).head hR ∈ P.1 :=
          Eq.mp (congrArg (fun l => ((splitAt v P.1).2).head hR ∈ l) hsp.1.symm) (List.mem_append_right _ (List.head_mem hR))
        exact C'.2.2.1 p2 (Finset.mem_of_mem_erase hpE) P (pathOfV_mem C') (Finset.mem_erase.mp hpE).1
          _ (mem_canonPath.mpr (List.head_mem hR)) hx
      have hpne : p1 ≠ p2 := by
        intro heq
        have hxL := List.head_mem hL
        have hxR : ((splitAt v P.1).1).head hL ∈ (splitAt v P.1).2 := by
          have h1 : ((splitAt v P.1).1).head hL ∈ p1.1 := mem_canonPath.mpr hxL
          rw [heq] at h1; exact mem_canonPath.mp h1
        have hnd := P.2.1.2.1; rw [hsp.1] at hnd
        exact (List.nodup_append.mp hnd).2.2 _ (List.mem_append_left _ hxL) _ hxR rfl
      have hCerase : (C.1.erase p1).erase p2 = C'.1.erase P := by
        rw [hCeq, Finset.insert_comm, Finset.erase_insert (by simp [hp1not, hpne]), Finset.erase_insert hp2not]
      have hj2_eq : (j2 C').2 = (p1, p2) := by dsimp only [j2]; rw [dif_pos hL, dif_pos hR]
      trans insert P (C'.1.erase P)
      · congr 1
        · apply Subtype.ext; dsimp only [mkJoinPath, joinList, j2]
          simp only [dif_pos hL, dif_pos hR]
          rw [hor1.1, hor2.1]; exact hsp.1.symm
        · rw [hj2_eq]; exact hCerase
      · exact Finset.insert_erase (pathOfV_mem C')
    · -- value equality
      intro y hy; rw [dif_pos hy]
      have hy' := Finset.mem_sigma.mp hy
      have hy2 := Finset.mem_filter.mp hy'.2
      have hyp := Finset.mem_product.mp hy2.1
      rw [stateOf_mkJoinCover, (Finset.mem_filter.mp hyp.1).2, (Finset.mem_filter.mp hyp.2).2]


/-! ### 7. Hamiltonian Path Bijection -/

def aCount (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : Equiv.Perm (Fin (2 * n + 9)) =>
    ∀ i j : Fin (2 * n + 9), j.val + 1 = i.val →
      (n : ℤ) < |((p i).val : ℤ) - ((p j).val : ℤ)|)).card

def finalWeight (s : St) : ℕ :=
  if s = ⟨1, 0, 0, 0, 0, 0⟩ then 1
  else if s = ⟨0, 1, 0, 0, 0, 0⟩ then 2
  else if s = ⟨0, 0, 1, 0, 0, 0⟩ then 2
  else if s = ⟨0, 0, 0, 1, 0, 0⟩ then 1
  else if s = ⟨0, 0, 0, 0, 1, 0⟩ then 2
  else if s = ⟨0, 0, 0, 0, 0, 1⟩ then 1
  else 0

abbrev GoodPerm (n : ℕ) :=
  { p : Equiv.Perm (Fin (2 * n + 9)) //
    ∀ i j : Fin (2 * n + 9), j.val + 1 = i.val → adj n (p i) (p j) }

lemma perm_ofFn_valid {n : ℕ} (p : GoodPerm n) : ValidPath n (List.ofFn p.1) := by
  refine ⟨?_, List.nodup_ofFn.mpr p.1.injective, ?_⟩
  · intro h
    have := congrArg List.length h
    simp at this
  · rw [List.isChain_iff_getElem]
    intro i hi
    simp only [List.length_ofFn] at hi
    simp only [List.getElem_ofFn]
    exact adj_symm n (p.2 ⟨i + 1, hi⟩ ⟨i, by omega⟩ rfl)

lemma perm_ofFn_mem {n : ℕ} (p : GoodPerm n) (x : Fin (2 * n + 9)) :
    x ∈ List.ofFn p.1 := by
  rw [List.mem_ofFn]
  exact ⟨p.1.symm x, by simp⟩

def permToCover {n : ℕ} (p : GoodPerm n) : CanCover n Finset.univ :=
  let l := List.ofFn p.1
  have hv : ValidPath n l := perm_ofFn_valid p
  let cp : CanPath n := ⟨canonPath n l, canonPath_valid hv, canonPath_isCanon hv.1⟩
  ⟨{cp}, by
    refine ⟨fun _ _ _ _ => Finset.mem_univ _, ?_, ?_⟩
    · intro p1 hp1 p2 hp2 hne
      simp only [Finset.mem_singleton] at hp1 hp2
      exact absurd (hp1.trans hp2.symm) hne
    · intro x _
      exact ⟨cp, Finset.mem_singleton_self _, mem_canonPath.mpr (perm_ofFn_mem p x)⟩⟩

lemma validPath_all_length {n : ℕ} {l : List (Fin (2 * n + 9))}
    (hv : ValidPath n l) (hall : ∀ x : Fin (2 * n + 9), x ∈ l) :
    l.length = 2 * n + 9 := by
  have h1 : l.toFinset = Finset.univ := by
    ext x; simp [hall x]
  have h2 := List.toFinset_card_of_nodup hv.2.1
  rw [h1, Finset.card_univ, Fintype.card_fin] at h2
  exact h2.symm

noncomputable def listToPerm {n : ℕ} {l : List (Fin (2 * n + 9))}
    (hv : ValidPath n l) (hall : ∀ x : Fin (2 * n + 9), x ∈ l) : GoodPerm n :=
  have hlen : l.length = 2 * n + 9 := validPath_all_length hv hall
  let f : Fin (2 * n + 9) → Fin (2 * n + 9) := fun i => l.get (i.cast hlen.symm)
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      have := (List.nodup_iff_injective_get.mp hv.2.1) hij
      exact Fin.ext (by simpa using congrArg Fin.val this)
    · intro x
      obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp (hall x)
      exact ⟨idx.cast hlen, by simpa [f] using hidx⟩
  ⟨Equiv.ofBijective f hbij, by
    intro i j hij
    have hch := (List.isChain_iff_getElem.mp hv.2.2) j.val (by omega)
    have hi_eq : i.val = j.val + 1 := hij.symm
    have h1 : (Equiv.ofBijective f hbij) j = l[j.val]'(by omega) := rfl
    have h2 : (Equiv.ofBijective f hbij) i = l[j.val + 1]'(by omega) := by
      change l.get (i.cast hlen.symm) = l[j.val + 1]'(by omega)
      simp [hi_eq]
    rw [h1, h2]
    exact adj_symm n hch⟩

lemma ofFn_listToPerm {n : ℕ} {l : List (Fin (2 * n + 9))}
    (hv : ValidPath n l) (hall : ∀ x : Fin (2 * n + 9), x ∈ l) :
    List.ofFn (listToPerm hv hall).1 = l := by
  have hlen : l.length = 2 * n + 9 := validPath_all_length hv hall
  apply List.ext_getElem (by simp [hlen])
  intro i hi1 hi2
  rw [List.getElem_ofFn]; rfl

lemma stateOf_sum_eq_card {n : ℕ} {S : Finset (Fin (2 * n + 9))} (C : CanCover n S) :
    (stateOf C).aa + (stateOf C).ab + (stateOf C).ac +
    (stateOf C).bb + (stateOf C).bc + (stateOf C).cc = C.1.card := by
  have hsum : ∑ pt ∈ allPairTypes, (C.1.filter (fun p => pairOf p = pt)).card = C.1.card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext p; simp [mem_allPairTypes]
    · intro p1 _ p2 _ hne
      exact Finset.disjoint_filter.mpr (fun _ _ h1 h2 => hne (h1.symm.trans h2))
  simpa [allPairTypes, stateOf, add_assoc] using hsum

lemma stateOf_singleton {n : ℕ} {S : Finset (Fin (2 * n + 9))} (C : CanCover n S)
    (q : CanPath n) (hC : C.1 = {q}) :
    finalWeight (stateOf C) = if pHead q = pLast q then 1 else 2 := by
  have hget : ∀ pt, (stateOf C).get pt = if pairOf q = pt then 1 else 0 := by
    intro pt
    rw [stateOf_get, hC, Finset.filter_singleton]
    split_ifs <;> simp
  have hs : stateOf C = (St.mk 0 0 0 0 0 0).inc (pairOf q) := by
    apply St.ext_get; intro pt
    rw [hget, St.get_inc]; cases pt <;> cases pairOf q <;> simp [St.get]
  rw [hs]
  have hhl : (pHead q = pLast q) ↔ (pairOf q).isSame = true := by
    rw [isSame_iff, pairOf_fst, pairOf_snd]
  cases hp : pairOf q <;> simp [finalWeight, St.inc, hhl, hp, PairType.isSame]

lemma aCount_eq_sum_finalWeight (n : ℕ) :
    aCount n = ∑ C : CanCover n Finset.univ, finalWeight (stateOf C) := by
  classical
  have ha : aCount n = Fintype.card (GoodPerm n) := by
    rw [Fintype.card_subtype]; rfl
  rw [ha, Fintype.card_eq_sum_ones, ← Fintype.sum_fiberwise (@permToCover n)]
  apply Finset.sum_congr rfl
  intro C _
  by_cases hcard : C.1.card = 1
  · obtain ⟨q, hC⟩ := Finset.card_eq_one.mp hcard
    rw [stateOf_singleton C q hC]
    have hall : ∀ x : Fin (2 * n + 9), x ∈ q.1 := by
      intro x
      obtain ⟨p, hp, hxp⟩ := C.2.2.2 x (Finset.mem_univ x)
      rw [hC, Finset.mem_singleton] at hp
      rwa [← hp]
    have hall_rev : ∀ x : Fin (2 * n + 9), x ∈ q.1.reverse := fun x => List.mem_reverse.mpr (hall x)
    let p_fwd : GoodPerm n := listToPerm q.2.1 hall
    let p_rev : GoodPerm n := listToPerm (validPath_reverse q.2.1) hall_rev
    have hp_fwd_mem : permToCover p_fwd = C := by
      apply Subtype.ext; rw [hC]; dsimp only [permToCover]; congr 1; apply Subtype.ext
      change canonPath n (List.ofFn p_fwd.1) = q.1
      rw [ofFn_listToPerm, canonPath_of_isCanon q.2.2]
    split_ifs with hsame
    · have huniq : ∀ p : GoodPerm n, permToCover p = C → p = p_fwd := by
        intro p hp
        have hcan : canonPath n (List.ofFn p.1) = q.1 := by
          have := congrArg Subtype.val hp
          rw [hC] at this
          have hmem : (⟨canonPath n (List.ofFn p.1), canonPath_valid (perm_ofFn_valid p), canonPath_isCanon (perm_ofFn_valid p).1⟩ : CanPath n) = q := by
            simpa [permToCover] using this
          exact congrArg Subtype.val hmem
        have hl_eq : List.ofFn p.1 = q.1 := by
          have hv := perm_ofFn_valid p
          unfold canonPath at hcan
          rw [dif_pos hv.1] at hcan
          split_ifs at hcan with hle
          · exact hcan
          · exfalso
            have hrev : (List.ofFn p.1).reverse = q.1 := hcan
            have hrev_ne : (List.ofFn p.1).reverse ≠ [] := by simp
            have h1 : headCol n (List.ofFn p.1) hv.1 = lastCol n q.1 q.2.1.1 := by
              rw [← lastCol_eq hrev hrev_ne q.2.1.1]
              unfold headCol lastCol; rw [List.getLast_reverse]
            have h2 : lastCol n (List.ofFn p.1) hv.1 = headCol n q.1 q.2.1.1 := by
              rw [← headCol_eq hrev hrev_ne q.2.1.1]
              unfold headCol lastCol; rw [List.head_reverse]
            have heq : headCol n (List.ofFn p.1) hv.1 = lastCol n (List.ofFn p.1) hv.1 := by
              rw [h1, h2]; exact hsame.symm
            exact hle (by rw [heq]; exact Color.le_refl _)
        apply Subtype.ext; apply Equiv.ext; intro i
        have h1 := congrArg (fun l => l[i.val]?) hl_eq
        have h2 := congrArg (fun l => l[i.val]?) (ofFn_listToPerm q.2.1 hall)
        have h3 := h1.trans h2.symm
        simp only [List.getElem?_ofFn, i.isLt, dite_true, Option.some.injEq] at h3
        exact h3
      have hfib : (Finset.univ : Finset { p : GoodPerm n // permToCover p = C }) =
          {⟨p_fwd, hp_fwd_mem⟩} := by
        ext ⟨p, hp⟩; simp [huniq p hp]
      rw [hfib, Finset.sum_singleton]
    · have hp_rev_mem : permToCover p_rev = C := by
        apply Subtype.ext; rw [hC]; dsimp only [permToCover]; congr 1; apply Subtype.ext
        change canonPath n (List.ofFn p_rev.1) = q.1
        rw [ofFn_listToPerm]
        exact canonPath_reverse_of_ne q.2.1.1 q.2.2.2 hsame
      have hne_pr : p_fwd ≠ p_rev := by
        intro heq
        have h1 := congrArg (fun p : GoodPerm n => List.ofFn p.1) heq
        rw [ofFn_listToPerm, ofFn_listToPerm] at h1
        have h2 : headCol n q.1 q.2.1.1 = headCol n q.1.reverse (by simp [q.2.1.1]) :=
          headCol_eq h1 _ _
        unfold headCol at h2
        rw [List.head_reverse] at h2
        exact hsame h2
      have hmem2 : ∀ p : GoodPerm n, permToCover p = C → p = p_fwd ∨ p = p_rev := by
        intro p hp
        have hcan : canonPath n (List.ofFn p.1) = q.1 := by
          have := congrArg Subtype.val hp
          rw [hC] at this
          have hmem : (⟨canonPath n (List.ofFn p.1), canonPath_valid (perm_ofFn_valid p), canonPath_isCanon (perm_ofFn_valid p).1⟩ : CanPath n) = q := by
            simpa [permToCover] using this
          exact congrArg Subtype.val hmem
        have hv := perm_ofFn_valid p
        unfold canonPath at hcan
        rw [dif_pos hv.1] at hcan
        split_ifs at hcan with hle
        · left
          apply Subtype.ext; apply Equiv.ext; intro i
          have h1 := congrArg (fun l => l[i.val]?) (hcan.trans (ofFn_listToPerm q.2.1 hall).symm)
          simp only [List.getElem?_ofFn, i.isLt, dite_true, Option.some.injEq] at h1
          exact h1
        · right
          have hrev : List.ofFn p.1 = q.1.reverse := by
            rw [← hcan, List.reverse_reverse]
          apply Subtype.ext; apply Equiv.ext; intro i
          have h1 := congrArg (fun l => l[i.val]?) (hrev.trans (ofFn_listToPerm (validPath_reverse q.2.1) hall_rev).symm)
          simp only [List.getElem?_ofFn, i.isLt, dite_true, Option.some.injEq] at h1
          exact h1
      have hfib : (Finset.univ : Finset { p : GoodPerm n // permToCover p = C }) =
          {⟨p_fwd, hp_fwd_mem⟩, ⟨p_rev, hp_rev_mem⟩} := by
        ext ⟨p, hp⟩
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
        exact hmem2 p hp
      rw [hfib, Finset.sum_pair (by intro h; exact hne_pr (congrArg Subtype.val h))]
  · have hfw : finalWeight (stateOf C) = 0 := by
      have hsum := stateOf_sum_eq_card C
      unfold finalWeight
      split_ifs with h1 h2 h3 h4 h5 h6
      all_goals try (exfalso; rw [h1] at hsum; exact hcard (by simpa using hsum.symm))
      all_goals try (exfalso; rw [h2] at hsum; exact hcard (by simpa using hsum.symm))
      all_goals try (exfalso; rw [h3] at hsum; exact hcard (by simpa using hsum.symm))
      all_goals try (exfalso; rw [h4] at hsum; exact hcard (by simpa using hsum.symm))
      all_goals try (exfalso; rw [h5] at hsum; exact hcard (by simpa using hsum.symm))
      all_goals try (exfalso; rw [h6] at hsum; exact hcard (by simpa using hsum.symm))
      rfl
    rw [hfw]
    apply Finset.sum_eq_zero
    intro ⟨p, hp⟩ _
    exfalso
    have := congrArg (fun X : CanCover n Finset.univ => X.1.card) hp
    simp [permToCover] at this
    exact hcard this.symm

/-! ### 8. Vertex Insertion Order and Phase 1 / Phase 2 Reduction -/

def nbrsEmpty : Color → Bool := fun _ => false
def nbrsB     : Color → Bool := fun | .B => true | _ => false
def nbrsC     : Color → Bool := fun | .A => true | _ => false
def nbrsB'    : Color → Bool := fun | .C => true | _ => false
def nbrsA     : Color → Bool := fun | .B | .C => true | .A => false

def stepPair (f : St → ℕ) : St → ℕ :=
  stepGeneral .B nbrsEmpty (stepGeneral .A nbrsB f)

def stepRound (f : St → ℕ) : St → ℕ :=
  stepGeneral .C nbrsC (stepGeneral .B nbrsB' (stepGeneral .A nbrsA f))

def p1Set (n k : ℕ) : Finset (Fin (2 * n + 9)) :=
  Finset.univ.filter fun v =>
    (n + 1 - k ≤ v.val ∧ v.val ≤ n) ∨ (2 * n + 2 - k ≤ v.val ∧ v.val ≤ 2 * n + 1)

def p2Set (n t : ℕ) : Finset (Fin (2 * n + 9)) :=
  Finset.univ.filter fun v =>
    (t ≤ v.val ∧ v.val ≤ n) ∨
    (t + n + 1 ≤ v.val ∧ v.val ≤ 2 * n + 1) ∨
    (t + 2 * n + 2 ≤ v.val ∧ v.val ≤ 2 * n + 8)

lemma sum_canCover_empty (n : ℕ) (f : St → ℕ) :
    ∑ C : CanCover n ∅, f (stateOf C) = f ⟨0, 0, 0, 0, 0, 0⟩ := by
  let c0 : CanCover n ∅ := ⟨∅, by simp [IsCover]⟩
  have huniq : (Finset.univ : Finset (CanCover n ∅)) = {c0} := by
    ext C
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    apply Subtype.ext
    change C.1 = ∅
    ext p
    simp only [Finset.notMem_empty, iff_false]
    intro hp
    have hx := List.head_mem p.2.1.1
    exact Finset.notMem_empty _ (C.2.1 p hp _ hx)
  rw [huniq, Finset.sum_singleton]
  rfl

lemma sum_p1Set (n : ℕ) (hn : 6 ≤ n) :
    ∀ k ≤ n - 6, ∀ f : St → ℕ,
      ∑ C : CanCover n (p1Set n k), f (stateOf C) =
        (stepPair^[k] f) ⟨0, 0, 0, 0, 0, 0⟩ := by
  intro k hk
  induction k with
  | zero =>
    intro f
    have h0 : p1Set n 0 = ∅ := by
      ext v; simp [p1Set]; omega
    rw [h0, sum_canCover_empty]; rfl
  | succ k ih =>
    intro f
    let vB : Fin (2 * n + 9) := ⟨(n - k) + n + 1, by omega⟩
    let vA : Fin (2 * n + 9) := ⟨n - k, by omega⟩
    have hvB_not : vB ∉ p1Set n k := by
      simp [p1Set, vB]; omega
    have hvA_not : vA ∉ insert vB (p1Set n k) := by
      simp [p1Set, vA, vB, Fin.ext_iff]; omega
    have hset : p1Set n (k + 1) = insert vA (insert vB (p1Set n k)) := by
      ext v
      simp only [p1Set, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, vA, vB]
      omega
    have hvB_col : vcol n vB = .B := by
      unfold vcol; dsimp [vB]; split_ifs <;> first | rfl | omega
    have hvA_col : vcol n vA = .A := by
      unfold vcol; dsimp [vA]; split_ifs <;> first | rfl | omega
    have hadjB : ∀ u ∈ p1Set n k, adj n vB u ↔ nbrsEmpty (vcol n u) = true := by
      intro u hu
      simp only [p1Set, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rw [adj_iff]
      simp only [nbrsEmpty, Bool.false_eq_true, iff_false, vB]
      omega
    have hadjA : ∀ u ∈ insert vB (p1Set n k), adj n vA u ↔ nbrsB (vcol n u) = true := by
      intro u hu
      simp only [Finset.mem_insert, p1Set, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.ext_iff, vB] at hu
      rw [adj_iff]
      unfold vcol nbrsB
      dsimp [vA]
      split_ifs <;> simp <;> omega
    rw [hset, sum_canCover_insert hvA_not hadjA, sum_canCover_insert hvB_not hadjB,
      hvA_col, hvB_col, ih (by omega)]
    rw [Function.iterate_succ_apply]
    rfl

lemma sum_p2Set (n : ℕ) (hn : 6 ≤ n) :
    ∀ t ≤ 7, ∀ f : St → ℕ,
      ∑ C : CanCover n (p2Set n (7 - t)), f (stateOf C) =
        ∑ C : CanCover n (p2Set n 7), (stepRound^[t] f) (stateOf C) := by
  intro t ht
  induction t with
  | zero => intro f; simp
  | succ t ih =>
    intro f
    have hidx : 7 - (t + 1) = 6 - t := by omega
    have hidx1 : 7 - t = (6 - t) + 1 := by omega
    rw [hidx]
    let vC : Fin (2 * n + 9) := ⟨(6 - t) + 2 * n + 2, by omega⟩
    let vB : Fin (2 * n + 9) := ⟨(6 - t) + n + 1, by omega⟩
    let vA : Fin (2 * n + 9) := ⟨6 - t, by omega⟩
    have hvC_not : vC ∉ p2Set n ((6 - t) + 1) := by
      simp [p2Set, vC]; omega
    have hvB_not : vB ∉ insert vC (p2Set n ((6 - t) + 1)) := by
      simp [p2Set, vB, vC, Fin.ext_iff]; omega
    have hvA_not : vA ∉ insert vB (insert vC (p2Set n ((6 - t) + 1))) := by
      simp [p2Set, vA, vB, vC, Fin.ext_iff]; omega
    have hset : p2Set n (6 - t) = insert vA (insert vB (insert vC (p2Set n ((6 - t) + 1)))) := by
      ext v
      simp only [p2Set, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, vA, vB, vC]
      omega
    have hvC_col : vcol n vC = .C := by unfold vcol; dsimp [vC]; split_ifs <;> first | rfl | omega
    have hvB_col : vcol n vB = .B := by unfold vcol; dsimp [vB]; split_ifs <;> first | rfl | omega
    have hvA_col : vcol n vA = .A := by unfold vcol; dsimp [vA]; split_ifs <;> first | rfl | omega
    have hadjC : ∀ u ∈ p2Set n ((6 - t) + 1), adj n vC u ↔ nbrsC (vcol n u) = true := by
      intro u hu
      simp only [p2Set, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rw [adj_iff]; unfold vcol nbrsC; dsimp [vC]
      split_ifs <;> simp <;> omega
    have hadjB : ∀ u ∈ insert vC (p2Set n ((6 - t) + 1)), adj n vB u ↔ nbrsB' (vcol n u) = true := by
      intro u hu
      simp only [Finset.mem_insert, p2Set, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.ext_iff, vC] at hu
      rw [adj_iff]; unfold vcol nbrsB'; dsimp [vB]
      split_ifs <;> simp <;> omega
    have hadjA : ∀ u ∈ insert vB (insert vC (p2Set n ((6 - t) + 1))), adj n vA u ↔ nbrsA (vcol n u) = true := by
      intro u hu
      simp only [Finset.mem_insert, p2Set, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.ext_iff, vB, vC] at hu
      rw [adj_iff]; unfold vcol nbrsA; dsimp [vA]
      split_ifs <;> simp <;> omega
    rw [hset, sum_canCover_insert hvA_not hadjA, sum_canCover_insert hvB_not hadjB,
      sum_canCover_insert hvC_not hadjC, hvA_col, hvB_col, hvC_col, ← hidx1, ih (by omega)]
    rw [Function.iterate_succ_apply]
    rfl

theorem aCount_eq_iter (n : ℕ) (hn : 6 ≤ n) :
    aCount n = (stepPair^[n - 6] (stepRound^[7] finalWeight)) ⟨0, 0, 0, 0, 0, 0⟩ := by
  rw [aCount_eq_sum_finalWeight]
  have huniv : (Finset.univ : Finset (Fin (2 * n + 9))) = p2Set n (7 - 7) := by
    ext v; simp [p2Set]; omega
  have hmid : p2Set n 7 = p1Set n (n - 6) := by
    ext v; simp [p2Set, p1Set]; omega
  rw [huniv, sum_p2Set n hn 7 (le_refl 7), hmid, sum_p1Set n hn (n - 6) (le_refl _)]




/-! ### 9. Equivalence of stepGeneral with evalC / evalB / evalA / evalPair -/

def evalC_St (g : St → ℕ) (s : St) : ℕ :=
  let aa := s.aa; let ab := s.ab; let ac := s.ac
  let bb := s.bb; let bc := s.bc; let cc := s.cc
  g ⟨aa, ab, ac, bb, bc, cc + 1⟩ +
  (match Nat.blt 0 aa with
   | true =>
     aa * g ⟨aa - 1, ab, ac + 1, bb, bc, cc⟩ +
     aa * (aa - 1 + ab + ac) * g ⟨aa - 1, ab, ac, bb, bc, cc⟩
   | false => 0) +
  (match Nat.blt 0 ab with
   | true =>
     ab * g ⟨aa, ab - 1, ac, bb, bc + 1, cc⟩ +
     (match Nat.blt 1 ab with | true => ab * (ab - 1) * g ⟨aa, ab - 2, ac, bb + 1, bc, cc⟩ | false => 0) +
     (match Nat.blt 0 ac with | true => ab * ac * g ⟨aa, ab - 1, ac - 1, bb, bc + 1, cc⟩ | false => 0)
   | false => 0) +
  (match Nat.blt 0 ac with
   | true =>
     2 * ac * g ⟨aa, ab, ac - 1, bb, bc, cc + 1⟩ +
     (match Nat.blt 1 ac with | true => ac * (ac - 1) * g ⟨aa, ab, ac - 2, bb, bc, cc + 1⟩ | false => 0)
   | false => 0)

def evalB_St (g : St → ℕ) (s : St) : ℕ :=
  let aa := s.aa; let ab := s.ab; let ac := s.ac
  let bb := s.bb; let bc := s.bc; let cc := s.cc
  g ⟨aa, ab, ac, bb + 1, bc, cc⟩ +
  (match Nat.blt 0 ac with
   | true =>
     ac * g ⟨aa, ab + 1, ac - 1, bb, bc, cc⟩ +
     (match Nat.blt 1 ac with | true => ac * (ac - 1) * g ⟨aa + 1, ab, ac - 2, bb, bc, cc⟩ | false => 0) +
     (match Nat.blt 0 bc with | true => ac * bc * g ⟨aa, ab + 1, ac - 1, bb, bc - 1, cc⟩ | false => 0)
   | false => 0) +
  (match Nat.blt 0 bc with
   | true =>
     2 * bc * g ⟨aa, ab, ac, bb + 1, bc - 1, cc⟩ +
     (match Nat.blt 1 bc with | true => bc * (bc - 1) * g ⟨aa, ab, ac, bb + 1, bc - 2, cc⟩ | false => 0)
   | false => 0) +
  (match Nat.blt 0 cc with
   | true =>
     cc * g ⟨aa, ab, ac, bb, bc + 1, cc - 1⟩ +
     cc * (ac + bc + cc - 1) * g ⟨aa, ab, ac, bb, bc, cc - 1⟩
   | false => 0)

def evalA_St (g : St → ℕ) (s : St) : ℕ :=
  let aa := s.aa; let ab := s.ab; let ac := s.ac
  let bb := s.bb; let bc := s.bc; let cc := s.cc
  g ⟨aa + 1, ab, ac, bb, bc, cc⟩ +
  (match Nat.blt 0 ab with
   | true =>
     2 * ab * g ⟨aa + 1, ab - 1, ac, bb, bc, cc⟩ +
     (match Nat.blt 1 ab with | true => ab * (ab - 1) * g ⟨aa + 1, ab - 2, ac, bb, bc, cc⟩ | false => 0) +
     (match Nat.blt 0 ac with | true => 2 * ab * ac * g ⟨aa + 1, ab - 1, ac - 1, bb, bc, cc⟩ | false => 0) +
     (match Nat.blt 0 bc with | true => ab * bc * g ⟨aa, ab - 1, ac + 1, bb, bc - 1, cc⟩ | false => 0) +
     (match Nat.blt 0 cc with | true => ab * cc * g ⟨aa, ab - 1, ac + 1, bb, bc, cc - 1⟩ | false => 0)
   | false => 0) +
  (match Nat.blt 0 ac with
   | true =>
     2 * ac * g ⟨aa + 1, ab, ac - 1, bb, bc, cc⟩ +
     (match Nat.blt 1 ac with | true => ac * (ac - 1) * g ⟨aa + 1, ab, ac - 2, bb, bc, cc⟩ | false => 0) +
     (match Nat.blt 0 bb with | true => ac * bb * g ⟨aa, ab + 1, ac - 1, bb - 1, bc, cc⟩ | false => 0) +
     (match Nat.blt 0 bc with | true => ac * bc * g ⟨aa, ab + 1, ac - 1, bb, bc - 1, cc⟩ | false => 0)
   | false => 0) +
  (match Nat.blt 0 bb with
   | true =>
     bb * g ⟨aa, ab + 1, ac, bb - 1, bc, cc⟩ +
     bb * (ab + bb - 1 + bc) * g ⟨aa, ab, ac, bb - 1, bc, cc⟩ +
     (match Nat.blt 0 cc with | true => bb * cc * g ⟨aa, ab, ac, bb - 1, bc + 1, cc - 1⟩ | false => 0)
   | false => 0) +
  (match Nat.blt 0 bc with
   | true =>
     bc * g ⟨aa, ab, ac + 1, bb, bc - 1, cc⟩ +
     bc * g ⟨aa, ab + 1, ac, bb, bc - 1, cc⟩ +
     bc * (ab + ac + 2 * bb + bc - 1 + 2 * cc) * g ⟨aa, ab, ac, bb, bc - 1, cc⟩ +
     (match Nat.blt 1 bc with
      | true =>
        bc * (bc - 1) * g ⟨aa, ab, ac, bb, bc - 2, cc + 1⟩ +
        bc * (bc - 1) * g ⟨aa, ab, ac, bb + 1, bc - 2, cc⟩
      | false => 0)
   | false => 0) +
  (match Nat.blt 0 cc with
   | true =>
     cc * g ⟨aa, ab, ac + 1, bb, bc, cc - 1⟩ +
     cc * (ac + bc + cc - 1) * g ⟨aa, ab, ac, bb, bc, cc - 1⟩
   | false => 0)

def evalPair_St (g : St → ℕ) (aa ab bb : ℕ) : ℕ :=
  g ⟨aa + 1, ab, 0, bb + 1, 0, 0⟩ +
  2 * ab * g ⟨aa + 1, ab - 1, 0, bb + 1, 0, 0⟩ +
  (bb + 1) * g ⟨aa, ab + 1, 0, bb, 0, 0⟩ +
  ab * (ab - 1) * g ⟨aa + 1, ab - 2, 0, bb + 1, 0, 0⟩ +
  (bb + 1) * (ab + bb) * g ⟨aa, ab, 0, bb, 0, 0⟩

lemma match_bool_zero (b : Bool) : (match b with | true => (0 : ℕ) | false => 0) = 0 := by
  cases b <;> rfl

lemma blt_zero_match {x : ℕ} {P : ℕ} (h0 : x = 0 → P = 0) :
    (match Nat.blt 0 x with | true => P | false => 0) = P := by
  cases x with
  | zero => simp [Nat.blt, h0 rfl]
  | succ n =>
    have h : Nat.blt 0 (n + 1) = true := Nat.blt_eq.mpr (Nat.zero_lt_succ n)
    rw [h]

lemma blt_one_match {x : ℕ} {P : ℕ} (h0 : x = 0 → P = 0) (h1 : x = 1 → P = 0) :
    (match Nat.blt 1 x with | true => P | false => 0) = P := by
  rcases x with _ | _ | n
  · simp [Nat.blt, h0 rfl]
  · simp [Nat.blt, h1 rfl]
  · have h : Nat.blt 1 (n + 2) = true := Nat.blt_eq.mpr (by omega)
    rw [h]

lemma mul_sub1_add1_l (a b : ℕ) (f : ℕ → ℕ) :
    a * b * f (b - 1 + 1) = a * b * f b := by
  cases b <;> simp

lemma mul_sub1_add1_r (a b : ℕ) (f : ℕ → ℕ) :
    a * b * f (a - 1 + 1) = a * b * f a := by
  cases a <;> simp

lemma mul_sub2_add1 (a : ℕ) (f : ℕ → ℕ) :
    a * (a - 1) * f (a - 2 + 1) = a * (a - 1) * f (a - 1) := by
  rcases a with _ | _ | n <;> simp

lemma sum_eq_list_sum {α : Type*} [DecidableEq α] (S : Finset α) (L : List α)
    (hL : L.Nodup) (hEq : S = L.toFinset) (f : α → ℕ) :
    ∑ x ∈ S, f x = (L.map f).sum := by
  rw [hEq, List.sum_toFinset _ hL]

lemma stepGeneral_C_eq (g : St → ℕ) (s : St) :
    stepGeneral .C nbrsC g s = evalC_St g s := by
  rcases s with ⟨aa, ab, ac, bb, bc, cc⟩
  have hext : extSpecs .C nbrsC =
      ([(.AA, false, false), (.AB, false, true), (.AC, false, true), (.AC, true, false)] :
        List (PairType × Bool × Bool)).toFinset := by decide
  have hjoin : joinSpecs nbrsC =
      ([((.AA, false), (.AA, false)), ((.AA, false), (.AB, false)), ((.AA, false), (.AC, false)),
        ((.AB, true), (.AB, false)), ((.AB, true), (.AC, false)), ((.AC, true), (.AC, false))] :
        List ((PairType × Bool) × (PairType × Bool))).toFinset := by decide
  unfold stepGeneral evalC_St
  rw [sum_eq_list_sum _ _ (by decide) hext, sum_eq_list_sum _ _ (by decide) hjoin]
  dsimp only [List.map, List.sum, List.foldr, St.get, St.inc, St.dec, mkPair, orientEnds, extNewPair,
    PairType.fst, PairType.snd]
  simp only [reduceCtorEq, ↓reduceIte, add_zero, Nat.sub_sub]
  rw [blt_zero_match (by intro h; simp only [h, Nat.sub_self, zero_mul, mul_zero, add_zero, zero_add, match_bool_zero]),
      blt_one_match (by intro h; simp only [h, Nat.sub_self, zero_mul, mul_zero, add_zero, zero_add, match_bool_zero]) (by intro h; simp only [h, Nat.sub_self, zero_mul, mul_zero, add_zero, zero_add, match_bool_zero]),
      blt_zero_match (by intro h; simp only [h, Nat.sub_self, zero_mul, mul_zero, add_zero, zero_add, match_bool_zero]),
      blt_zero_match (by intro h; simp only [h, Nat.sub_self, zero_mul, mul_zero, add_zero, zero_add, match_bool_zero]),
      blt_one_match (by intro h; simp only [h, Nat.sub_self, zero_mul, mul_zero, add_zero, zero_add, match_bool_zero]) (by intro h; simp only [h, Nat.sub_self, zero_mul, mul_zero, add_zero, zero_add, match_bool_zero]),
      blt_zero_match (by intro h; simp only [h, Nat.sub_self, zero_mul, mul_zero, add_zero, zero_add, match_bool_zero])]
  rw [mul_sub2_add1 aa (fun x => g ⟨x, ab, ac, bb, bc, cc⟩),
      mul_sub1_add1_l aa ab (fun x => g ⟨aa - 1, x, ac, bb, bc, cc⟩),
      mul_sub1_add1_l aa ac (fun x => g ⟨aa - 1, ab, x, bb, bc, cc⟩)]
  ring

lemma stepGeneral_B_eq (g : St → ℕ) (s : St) :
    stepGeneral .B nbrsB' g s = evalB_St g s := by
  rcases s with ⟨aa, ab, ac, bb, bc, cc⟩
  have hext : extSpecs .B nbrsB' =
      ([(.AC, false, false), (.BC, false, false), (.BC, true, true), (.CC, true, false)] :
        List (PairType × Bool × Bool)).toFinset := by decide
  have hjoin : joinSpecs nbrsB' =
      ([((.AC, false), (.AC, true)), ((.AC, false), (.BC, true)), ((.AC, false), (.CC, false)),
        ((.BC, false), (.BC, true)), ((.BC, false), (.CC, false)), ((.CC, false), (.CC, false))] :
        List ((PairType × Bool) × (PairType × Bool))).toFinset := by decide
  unfold stepGeneral evalB_St
  rw [sum_eq_list_sum _ _ (by decide) hext, sum_eq_list_sum _ _ (by decide) hjoin]
  dsimp only [List.map, List.sum, List.foldr, St.get, St.inc, St.dec, mkPair, orientEnds, extNewPair,
    PairType.fst, PairType.snd]
  simp only [reduceCtorEq, ↓reduceIte, add_zero, Nat.sub_sub]
  rw [blt_zero_match (by intro h; simp only [h, Nat.sub_self, zero_mul, mul_zero, add_zero, zero_add, match_bool_zero]),
      blt_one_match (by intro h; simp only [h, Nat.sub_self, zero_mul, mul_zero, add_zero, zero_add, match_bool_zero]) (by intro h; simp only [h, Nat.sub_self, zero_mul, mul_zero, add_zero, zero_add, match_bool_zero]),
      blt_zero_match (by intro h; simp only [h, Nat.sub_self, zero_mul, mul_zero, add_zero, zero_add, match_bool_zero]),
      blt_zero_match (by intro h; simp only [h, Nat.sub_self, zero_mul, mul_zero, add_zero, zero_add, match_bool_zero]),
      blt_one_match (by intro h; simp only [h, Nat.sub_self, zero_mul, mul_zero, add_zero, zero_add, match_bool_zero]) (by intro h; simp only [h, Nat.sub_self, zero_mul, mul_zero, add_zero, zero_add, match_bool_zero]),
      blt_zero_match (by intro h; simp only [h, Nat.sub_self, zero_mul, mul_zero, add_zero, zero_add, match_bool_zero])]
  rw [mul_sub1_add1_r ac cc (fun x => g ⟨aa, ab, x, bb, bc, cc - 1⟩),
      mul_sub1_add1_r bc cc (fun x => g ⟨aa, ab, ac, bb, x, cc - 1⟩),
      mul_sub2_add1 cc (fun x => g ⟨aa, ab, ac, bb, bc, x⟩)]
  cases cc with
  | zero => simp; ring
  | succ cc' =>
    have hsub : ac + bc + (cc' + 1) - 1 = ac + bc + cc' := by omega
    rw [hsub]; simp only [Nat.add_sub_cancel]; ring

lemma stepGeneral_A_eq (g : St → ℕ) (s : St) :
    stepGeneral .A nbrsA g s = evalA_St g s := by
  rcases s with ⟨aa, ab, ac, bb, bc, cc⟩
  have hext : extSpecs .A nbrsA =
      ([(.AB, false, false), (.AB, true, true), (.AC, false, false), (.AC, true, true),
        (.BB, true, false), (.BC, true, false), (.BC, true, true), (.CC, true, false)] :
        List (PairType × Bool × Bool)).toFinset := by decide
  have hjoin : joinSpecs nbrsA =
      ([((.AB, false), (.AB, true)), ((.AB, false), (.AC, true)), ((.AB, false), (.BB, false)),
        ((.AB, false), (.BC, false)), ((.AB, false), (.BC, true)), ((.AB, false), (.CC, false))] ++
       [((.AC, false), (.AB, true)), ((.AC, false), (.AC, true)), ((.AC, false), (.BB, false)),
        ((.AC, false), (.BC, false)), ((.AC, false), (.BC, true)), ((.AC, false), (.CC, false))] ++
       [((.BB, false), (.BB, false)), ((.BB, false), (.BC, false)), ((.BB, false), (.BC, true)),
        ((.BB, false), (.CC, false)), ((.BC, false), (.BB, false)), ((.BC, false), (.BC, false))] ++
       [((.BC, false), (.BC, true)), ((.BC, false), (.CC, false)), ((.BC, true), (.BC, false)),
        ((.BC, true), (.CC, false)), ((.CC, false), (.BC, false)), ((.CC, false), (.CC, false))] :
        List ((PairType × Bool) × (PairType × Bool))).toFinset := by decide
  unfold stepGeneral
  rw [sum_eq_list_sum _ _ (by decide) hext, sum_eq_list_sum _ _ (by decide) hjoin]
  simp only [List.map_append, List.sum_append]
  have hE :
      (([(.AB, false, false), (.AB, true, true), (.AC, false, false), (.AC, true, true),
        (.BB, true, false), (.BC, true, false), (.BC, true, true), (.CC, true, false)] :
        List (PairType × Bool × Bool)).map (fun x =>
          St.get ⟨aa, ab, ac, bb, bc, cc⟩ x.1 *
          g ((St.dec ⟨aa, ab, ac, bb, bc, cc⟩ x.1).inc (extNewPair .A x.1 x.2.1 x.2.2)))).sum =
      ab * g ⟨aa + 1, ab - 1, ac, bb, bc, cc⟩ + ab * g ⟨aa + 1, ab - 1, ac, bb, bc, cc⟩ +
      ac * g ⟨aa + 1, ab, ac - 1, bb, bc, cc⟩ + ac * g ⟨aa + 1, ab, ac - 1, bb, bc, cc⟩ +
      bb * g ⟨aa, ab + 1, ac, bb - 1, bc, cc⟩ + bc * g ⟨aa, ab, ac + 1, bb, bc - 1, cc⟩ +
      bc * g ⟨aa, ab + 1, ac, bb, bc - 1, cc⟩ + cc * g ⟨aa, ab, ac + 1, bb, bc, cc - 1⟩ := by
    dsimp only [List.map, List.sum, List.foldr, St.get, St.inc, St.dec, mkPair, orientEnds,
      extNewPair, PairType.fst, PairType.snd]
    simp only [reduceCtorEq, ↓reduceIte, add_zero]
    ring
  have hJ1 :
      (([((.AB, false), (.AB, true)), ((.AB, false), (.AC, true)), ((.AB, false), (.BB, false)),
        ((.AB, false), (.BC, false)), ((.AB, false), (.BC, true)), ((.AB, false), (.CC, false))] :
        List ((PairType × Bool) × (PairType × Bool))).map (fun x =>
          let pt1 := x.1.1; let rev1 := x.1.2
          let pt2 := x.2.1; let rev2 := x.2.2
          let h1 := (orientEnds pt1 rev1).1
          let l2 := (orientEnds pt2 rev2).2
          (if pt1 = pt2 then St.get ⟨aa, ab, ac, bb, bc, cc⟩ pt1 * (St.get ⟨aa, ab, ac, bb, bc, cc⟩ pt1 - 1)
           else St.get ⟨aa, ab, ac, bb, bc, cc⟩ pt1 * St.get ⟨aa, ab, ac, bb, bc, cc⟩ pt2) *
          g (((St.dec ⟨aa, ab, ac, bb, bc, cc⟩ pt1).dec pt2).inc (mkPair h1 l2)))).sum =
      ab * (ab - 1) * g ⟨aa + 1, ab - 2, ac, bb, bc, cc⟩ +
      ab * ac * g ⟨aa + 1, ab - 1, ac - 1, bb, bc, cc⟩ +
      ab * bb * g ⟨aa, ab - 1 + 1, ac, bb - 1, bc, cc⟩ +
      ab * bc * g ⟨aa, ab - 1, ac + 1, bb, bc - 1, cc⟩ +
      ab * bc * g ⟨aa, ab - 1 + 1, ac, bb, bc - 1, cc⟩ +
      ab * cc * g ⟨aa, ab - 1, ac + 1, bb, bc, cc - 1⟩ := by
    dsimp only [List.map, List.sum, List.foldr, St.get, St.inc, St.dec, mkPair, orientEnds,
      PairType.fst, PairType.snd]
    simp only [reduceCtorEq, ↓reduceIte, add_zero, Nat.sub_sub]
    ring
  have hJ2 :
      (([((.AC, false), (.AB, true)), ((.AC, false), (.AC, true)), ((.AC, false), (.BB, false)),
        ((.AC, false), (.BC, false)), ((.AC, false), (.BC, true)), ((.AC, false), (.CC, false))] :
        List ((PairType × Bool) × (PairType × Bool))).map (fun x =>
          let pt1 := x.1.1; let rev1 := x.1.2
          let pt2 := x.2.1; let rev2 := x.2.2
          let h1 := (orientEnds pt1 rev1).1
          let l2 := (orientEnds pt2 rev2).2
          (if pt1 = pt2 then St.get ⟨aa, ab, ac, bb, bc, cc⟩ pt1 * (St.get ⟨aa, ab, ac, bb, bc, cc⟩ pt1 - 1)
           else St.get ⟨aa, ab, ac, bb, bc, cc⟩ pt1 * St.get ⟨aa, ab, ac, bb, bc, cc⟩ pt2) *
          g (((St.dec ⟨aa, ab, ac, bb, bc, cc⟩ pt1).dec pt2).inc (mkPair h1 l2)))).sum =
      ac * ab * g ⟨aa + 1, ab - 1, ac - 1, bb, bc, cc⟩ +
      ac * (ac - 1) * g ⟨aa + 1, ab, ac - 2, bb, bc, cc⟩ +
      ac * bb * g ⟨aa, ab + 1, ac - 1, bb - 1, bc, cc⟩ +
      ac * bc * g ⟨aa, ab, ac - 1 + 1, bb, bc - 1, cc⟩ +
      ac * bc * g ⟨aa, ab + 1, ac - 1, bb, bc - 1, cc⟩ +
      ac * cc * g ⟨aa, ab, ac - 1 + 1, bb, bc, cc - 1⟩ := by
    dsimp only [List.map, List.sum, List.foldr, St.get, St.inc, St.dec, mkPair, orientEnds,
      PairType.fst, PairType.snd]
    simp only [reduceCtorEq, ↓reduceIte, add_zero, Nat.sub_sub]
    ring
  have hJ3 :
      (([((.BB, false), (.BB, false)), ((.BB, false), (.BC, false)), ((.BB, false), (.BC, true)),
        ((.BB, false), (.CC, false)), ((.BC, false), (.BB, false)), ((.BC, false), (.BC, false))] :
        List ((PairType × Bool) × (PairType × Bool))).map (fun x =>
          let pt1 := x.1.1; let rev1 := x.1.2
          let pt2 := x.2.1; let rev2 := x.2.2
          let h1 := (orientEnds pt1 rev1).1
          let l2 := (orientEnds pt2 rev2).2
          (if pt1 = pt2 then St.get ⟨aa, ab, ac, bb, bc, cc⟩ pt1 * (St.get ⟨aa, ab, ac, bb, bc, cc⟩ pt1 - 1)
           else St.get ⟨aa, ab, ac, bb, bc, cc⟩ pt1 * St.get ⟨aa, ab, ac, bb, bc, cc⟩ pt2) *
          g (((St.dec ⟨aa, ab, ac, bb, bc, cc⟩ pt1).dec pt2).inc (mkPair h1 l2)))).sum =
      bb * (bb - 1) * g ⟨aa, ab, ac, bb - 2 + 1, bc, cc⟩ +
      bb * bc * g ⟨aa, ab, ac, bb - 1, bc - 1 + 1, cc⟩ +
      bb * bc * g ⟨aa, ab, ac, bb - 1 + 1, bc - 1, cc⟩ +
      bb * cc * g ⟨aa, ab, ac, bb - 1, bc + 1, cc - 1⟩ +
      bc * bb * g ⟨aa, ab, ac, bb - 1 + 1, bc - 1, cc⟩ +
      bc * (bc - 1) * g ⟨aa, ab, ac, bb, bc - 2 + 1, cc⟩ := by
    dsimp only [List.map, List.sum, List.foldr, St.get, St.inc, St.dec, mkPair, orientEnds,
      PairType.fst, PairType.snd]
    simp only [reduceCtorEq, ↓reduceIte, add_zero, Nat.sub_sub]
    ring
  have hJ4 :
      (([((.BC, false), (.BC, true)), ((.BC, false), (.CC, false)), ((.BC, true), (.BC, false)),
        ((.BC, true), (.CC, false)), ((.CC, false), (.BC, false)), ((.CC, false), (.CC, false))] :
        List ((PairType × Bool) × (PairType × Bool))).map (fun x =>
          let pt1 := x.1.1; let rev1 := x.1.2
          let pt2 := x.2.1; let rev2 := x.2.2
          let h1 := (orientEnds pt1 rev1).1
          let l2 := (orientEnds pt2 rev2).2
          (if pt1 = pt2 then St.get ⟨aa, ab, ac, bb, bc, cc⟩ pt1 * (St.get ⟨aa, ab, ac, bb, bc, cc⟩ pt1 - 1)
           else St.get ⟨aa, ab, ac, bb, bc, cc⟩ pt1 * St.get ⟨aa, ab, ac, bb, bc, cc⟩ pt2) *
          g (((St.dec ⟨aa, ab, ac, bb, bc, cc⟩ pt1).dec pt2).inc (mkPair h1 l2)))).sum =
      bc * (bc - 1) * g ⟨aa, ab, ac, bb, bc - 2, cc + 1⟩ +
      bc * cc * g ⟨aa, ab, ac, bb, bc - 1, cc - 1 + 1⟩ +
      bc * (bc - 1) * g ⟨aa, ab, ac, bb + 1, bc - 2, cc⟩ +
      bc * cc * g ⟨aa, ab, ac, bb, bc - 1 + 1, cc - 1⟩ +
      cc * bc * g ⟨aa, ab, ac, bb, bc - 1, cc - 1 + 1⟩ +
      cc * (cc - 1) * g ⟨aa, ab, ac, bb, bc, cc - 2 + 1⟩ := by
    dsimp only [List.map, List.sum, List.foldr, St.get, St.inc, St.dec, mkPair, orientEnds,
      PairType.fst, PairType.snd]
    simp only [reduceCtorEq, ↓reduceIte, add_zero, Nat.sub_sub]
    ring
  rw [hE, hJ1, hJ2, hJ3, hJ4]
  unfold evalA_St
  dsimp only [St.inc, mkPair]
  rw [blt_one_match (by intro h; simp only [h, Nat.sub_self, zero_mul, mul_zero, add_zero, zero_add, match_bool_zero]) (by intro h; simp only [h, Nat.sub_self, zero_mul, mul_zero, add_zero, zero_add, match_bool_zero]),
      blt_zero_match (by intro h; simp only [h, Nat.sub_self, zero_mul, mul_zero, add_zero, zero_add, match_bool_zero]),
      blt_zero_match (by intro h; simp only [h, Nat.sub_self, zero_mul, mul_zero, add_zero, zero_add, match_bool_zero]),
      blt_zero_match (by intro h; simp only [h, Nat.sub_self, zero_mul, mul_zero, add_zero, zero_add, match_bool_zero]),
      blt_zero_match (by intro h; simp only [h, Nat.sub_self, zero_mul, mul_zero, add_zero, zero_add, match_bool_zero]),
      blt_one_match (by intro h; simp only [h, Nat.sub_self, zero_mul, mul_zero, add_zero, zero_add, match_bool_zero]) (by intro h; simp only [h, Nat.sub_self, zero_mul, mul_zero, add_zero, zero_add, match_bool_zero]),
      blt_zero_match (by intro h; simp only [h, Nat.sub_self, zero_mul, mul_zero, add_zero, zero_add, match_bool_zero]),
      blt_zero_match (by intro h; simp only [h, Nat.sub_self, zero_mul, mul_zero, add_zero, zero_add, match_bool_zero]),
      blt_zero_match (by intro h; simp only [h, Nat.sub_self, zero_mul, mul_zero, add_zero, zero_add, match_bool_zero]),
      blt_zero_match (by intro h; simp only [h, Nat.sub_self, zero_mul, mul_zero, add_zero, zero_add, match_bool_zero]),
      blt_zero_match (by intro h; simp only [h, Nat.sub_self, zero_mul, mul_zero, add_zero, zero_add, match_bool_zero]),
      blt_one_match (by intro h; simp only [h, Nat.sub_self, zero_mul, mul_zero, add_zero, zero_add, match_bool_zero]) (by intro h; simp only [h, Nat.sub_self, zero_mul, mul_zero, add_zero, zero_add, match_bool_zero]),
      blt_zero_match (by intro h; simp only [h, Nat.sub_self, zero_mul, mul_zero, add_zero, zero_add, match_bool_zero]),
      blt_zero_match (by intro h; simp only [h, Nat.sub_self, zero_mul, mul_zero, add_zero, zero_add, match_bool_zero])]
  rw [mul_sub1_add1_r ab bb (fun x => g ⟨aa, x, ac, bb - 1, bc, cc⟩),
      mul_sub1_add1_r ab bc (fun x => g ⟨aa, x, ac, bb, bc - 1, cc⟩),
      mul_sub1_add1_r ac bc (fun x => g ⟨aa, ab, x, bb, bc - 1, cc⟩),
      mul_sub1_add1_r ac cc (fun x => g ⟨aa, ab, x, bb, bc, cc - 1⟩),
      mul_sub2_add1 bb (fun x => g ⟨aa, ab, ac, x, bc, cc⟩),
      mul_sub1_add1_r bb bc (fun x => g ⟨aa, ab, ac, x, bc - 1, cc⟩),
      mul_sub1_add1_l bb bc (fun x => g ⟨aa, ab, ac, bb - 1, x, cc⟩),
      mul_sub1_add1_l bc bb (fun x => g ⟨aa, ab, ac, x, bc - 1, cc⟩),
      mul_sub2_add1 bc (fun x => g ⟨aa, ab, ac, bb, x, cc⟩),
      mul_sub1_add1_r bc cc (fun x => g ⟨aa, ab, ac, bb, x, cc - 1⟩),
      mul_sub1_add1_l bc cc (fun x => g ⟨aa, ab, ac, bb, bc - 1, x⟩),
      mul_sub1_add1_r cc bc (fun x => g ⟨aa, ab, ac, bb, bc - 1, x⟩),
      mul_sub2_add1 cc (fun x => g ⟨aa, ab, ac, bb, bc, x⟩)]
  have hbb : bb * (ab + bb - 1 + bc) = bb * ab + bb * (bb - 1) + bb * bc := by
    cases bb with | zero => simp | succ m => simp [Nat.add_sub_assoc]; ring
  have hbc : bc * (ab + ac + 2 * bb + bc - 1 + 2 * cc) =
      bc * ab + bc * ac + 2 * bc * bb + bc * (bc - 1) + 2 * bc * cc := by
    cases bc with | zero => simp | succ m => simp [Nat.add_sub_assoc]; ring
  have hcc : cc * (ac + bc + cc - 1) = cc * ac + cc * bc + cc * (cc - 1) := by
    cases cc with | zero => simp | succ m => simp [Nat.add_sub_assoc]; ring
  rw [hbb, hbc, hcc]; ring

lemma stepPair_eq (g : St → ℕ) (aa ab bb : ℕ) :
    stepPair g ⟨aa, ab, 0, bb, 0, 0⟩ = evalPair_St g aa ab bb := by
  have hext0 : extSpecs .B nbrsEmpty = ∅ := by decide
  have hjoin0 : joinSpecs nbrsEmpty = ∅ := by decide
  have hext1 : extSpecs .A nbrsB =
      ([(.AB, false, false), (.AB, true, true), (.BB, true, false), (.BC, true, false)] :
        List (PairType × Bool × Bool)).toFinset := by decide
  have hjoin1 : joinSpecs nbrsB =
      ([((.AB, false), (.AB, true)), ((.AB, false), (.BB, false)), ((.AB, false), (.BC, false)),
        ((.BB, false), (.BB, false)), ((.BB, false), (.BC, false)), ((.BC, true), (.BC, false))] :
        List ((PairType × Bool) × (PairType × Bool))).toFinset := by decide
  unfold stepPair stepGeneral evalPair_St
  rw [hext0, hjoin0, sum_eq_list_sum _ _ (by decide) hext1, sum_eq_list_sum _ _ (by decide) hjoin1]
  dsimp only [List.map, List.sum, List.foldr, St.get, St.inc, St.dec, mkPair, orientEnds, extNewPair,
    PairType.fst, PairType.snd]
  simp only [Finset.sum_empty, add_zero, reduceCtorEq, ↓reduceIte, zero_mul, mul_zero,
    Nat.sub_sub, Nat.add_sub_cancel]
  rw [mul_sub1_add1_r ab (bb + 1) (fun x => g ⟨aa, x, 0, bb, 0, 0⟩)]
  cases bb with
  | zero => simp; ring
  | succ bb' => simp only [Nat.add_sub_cancel]; ring




/-! ### 10. Pruning Invariant (okBound) and Vanishing Lemma -/

def okBoundP (ra rb rc : ℕ) (s : St) : Prop :=
  let rem := ra + rb + rc
  let tot := s.aa + s.ab + s.ac + s.bb + s.bc + s.cc
  let ae := 2 * s.aa + s.ab + s.ac
  let be := s.ab + 2 * s.bb + s.bc
  let ce := s.ac + s.bc + 2 * s.cc
  tot ≤ rem + 1 ∧
  ae ≤ 2 * rc + 2 ∧
  be ≤ 2 * ra + 2 ∧
  ce ≤ 2 * (ra + rb) + 2 ∧
  ae + be + 2 * rb ≤ ce + 2 + 2 * rc + 2 * ra ∧
  be + ce + 2 * rc ≤ ae + 2 + 2 * rb + 2 * ra ∧
  ce + 2 * rc ≤ ae + be + 2 + 2 * rb + 2 * ra ∧
  ae + 2 * ra ≤ be + ce + 2 + 2 * rc + 2 * rb

lemma finalWeight_eq_zero_of_not_okBound {s : St} (h : ¬ okBoundP 0 0 0 s) :
    finalWeight s = 0 := by
  unfold finalWeight
  split_ifs with h1 h2 h3 h4 h5 h6
  all_goals try (subst_vars; exfalso; apply h; unfold okBoundP; dsimp only; omega)
  rfl

lemma evalC_St_eq_zero_of_not_okBound {ra rb rc : ℕ} {g : St → ℕ}
    (hg : ∀ t, ¬ okBoundP ra rb rc t → g t = 0)
    {s : St} (hs : ¬ okBoundP ra rb (rc + 1) s) :
    evalC_St g s = 0 := by
  rcases s with ⟨aa, ab, ac, bb, bc, cc⟩
  unfold evalC_St
  have h1 : g ⟨aa, ab, ac, bb, bc, cc + 1⟩ = 0 :=
    hg _ (fun ht => hs (by unfold okBoundP at ht ⊢; dsimp only at ht ⊢; omega))
  have h2 : (match Nat.blt 0 aa with
    | true => aa * g ⟨aa - 1, ab, ac + 1, bb, bc, cc⟩ +
              aa * (aa - 1 + ab + ac) * g ⟨aa - 1, ab, ac, bb, bc, cc⟩
    | false => 0) = 0 := by
    cases h : Nat.blt 0 aa
    · rfl
    · have haa : 0 < aa := Nat.blt_eq.mp h
      have g1 : g ⟨aa - 1, ab, ac + 1, bb, bc, cc⟩ = 0 :=
        hg _ (fun ht => hs (by unfold okBoundP at ht ⊢; dsimp only at ht ⊢; omega))
      have g2 : g ⟨aa - 1, ab, ac, bb, bc, cc⟩ = 0 :=
        hg _ (fun ht => hs (by unfold okBoundP at ht ⊢; dsimp only at ht ⊢; omega))
      simp [g1, g2]
  have h3 : (match Nat.blt 0 ab with
    | true => ab * g ⟨aa, ab - 1, ac, bb, bc + 1, cc⟩ +
              (match Nat.blt 1 ab with | true => ab * (ab - 1) * g ⟨aa, ab - 2, ac, bb + 1, bc, cc⟩ | false => 0) +
              (match Nat.blt 0 ac with | true => ab * ac * g ⟨aa, ab - 1, ac - 1, bb, bc + 1, cc⟩ | false => 0)
    | false => 0) = 0 := by
    cases h : Nat.blt 0 ab
    · rfl
    · have hab : 0 < ab := Nat.blt_eq.mp h
      have g1 : g ⟨aa, ab - 1, ac, bb, bc + 1, cc⟩ = 0 :=
        hg _ (fun ht => hs (by unfold okBoundP at ht ⊢; dsimp only at ht ⊢; omega))
      have g2 : (match Nat.blt 1 ab with | true => ab * (ab - 1) * g ⟨aa, ab - 2, ac, bb + 1, bc, cc⟩ | false => 0) = 0 := by
        cases h' : Nat.blt 1 ab
        · rfl
        · have hab2 : 1 < ab := Nat.blt_eq.mp h'
          rw [hg _ (fun ht => hs (by unfold okBoundP at ht ⊢; dsimp only at ht ⊢; omega))]; simp
      have g3 : (match Nat.blt 0 ac with | true => ab * ac * g ⟨aa, ab - 1, ac - 1, bb, bc + 1, cc⟩ | false => 0) = 0 := by
        cases h' : Nat.blt 0 ac
        · rfl
        · have hac : 0 < ac := Nat.blt_eq.mp h'
          rw [hg _ (fun ht => hs (by unfold okBoundP at ht ⊢; dsimp only at ht ⊢; omega))]; simp
      simp [g1, g2, g3]
  have h4 : (match Nat.blt 0 ac with
    | true => 2 * ac * g ⟨aa, ab, ac - 1, bb, bc, cc + 1⟩ +
              (match Nat.blt 1 ac with | true => ac * (ac - 1) * g ⟨aa, ab, ac - 2, bb, bc, cc + 1⟩ | false => 0)
    | false => 0) = 0 := by
    cases h : Nat.blt 0 ac
    · rfl
    · have hac : 0 < ac := Nat.blt_eq.mp h
      have g1 : g ⟨aa, ab, ac - 1, bb, bc, cc + 1⟩ = 0 :=
        hg _ (fun ht => hs (by unfold okBoundP at ht ⊢; dsimp only at ht ⊢; omega))
      have g2 : (match Nat.blt 1 ac with | true => ac * (ac - 1) * g ⟨aa, ab, ac - 2, bb, bc, cc + 1⟩ | false => 0) = 0 := by
        cases h' : Nat.blt 1 ac
        · rfl
        · have hac2 : 1 < ac := Nat.blt_eq.mp h'
          rw [hg _ (fun ht => hs (by unfold okBoundP at ht ⊢; dsimp only at ht ⊢; omega))]; simp
      simp [g1, g2]
  simp [h1, h2, h3, h4]

lemma evalB_St_eq_zero_of_not_okBound {ra rb rc : ℕ} {g : St → ℕ}
    (hg : ∀ t, ¬ okBoundP ra rb rc t → g t = 0)
    {s : St} (hs : ¬ okBoundP ra (rb + 1) rc s) :
    evalB_St g s = 0 := by
  rcases s with ⟨aa, ab, ac, bb, bc, cc⟩
  unfold evalB_St
  have h1 : g ⟨aa, ab, ac, bb + 1, bc, cc⟩ = 0 :=
    hg _ (fun ht => hs (by unfold okBoundP at ht ⊢; dsimp only at ht ⊢; omega))
  have h2 : (match Nat.blt 0 ac with
    | true => ac * g ⟨aa, ab + 1, ac - 1, bb, bc, cc⟩ +
              (match Nat.blt 1 ac with | true => ac * (ac - 1) * g ⟨aa + 1, ab, ac - 2, bb, bc, cc⟩ | false => 0) +
              (match Nat.blt 0 bc with | true => ac * bc * g ⟨aa, ab + 1, ac - 1, bb, bc - 1, cc⟩ | false => 0)
    | false => 0) = 0 := by
    cases h : Nat.blt 0 ac
    · rfl
    · have hac : 0 < ac := Nat.blt_eq.mp h
      have g1 : g ⟨aa, ab + 1, ac - 1, bb, bc, cc⟩ = 0 :=
        hg _ (fun ht => hs (by unfold okBoundP at ht ⊢; dsimp only at ht ⊢; omega))
      have g2 : (match Nat.blt 1 ac with | true => ac * (ac - 1) * g ⟨aa + 1, ab, ac - 2, bb, bc, cc⟩ | false => 0) = 0 := by
        cases h' : Nat.blt 1 ac
        · rfl
        · have hac2 : 1 < ac := Nat.blt_eq.mp h'
          rw [hg _ (fun ht => hs (by unfold okBoundP at ht ⊢; dsimp only at ht ⊢; omega))]; simp
      have g3 : (match Nat.blt 0 bc with | true => ac * bc * g ⟨aa, ab + 1, ac - 1, bb, bc - 1, cc⟩ | false => 0) = 0 := by
        cases h' : Nat.blt 0 bc
        · rfl
        · have hbc : 0 < bc := Nat.blt_eq.mp h'
          rw [hg _ (fun ht => hs (by unfold okBoundP at ht ⊢; dsimp only at ht ⊢; omega))]; simp
      simp [g1, g2, g3]
  have h3 : (match Nat.blt 0 bc with
    | true => 2 * bc * g ⟨aa, ab, ac, bb + 1, bc - 1, cc⟩ +
              (match Nat.blt 1 bc with | true => bc * (bc - 1) * g ⟨aa, ab, ac, bb + 1, bc - 2, cc⟩ | false => 0)
    | false => 0) = 0 := by
    cases h : Nat.blt 0 bc
    · rfl
    · have hbc : 0 < bc := Nat.blt_eq.mp h
      have g1 : g ⟨aa, ab, ac, bb + 1, bc - 1, cc⟩ = 0 :=
        hg _ (fun ht => hs (by unfold okBoundP at ht ⊢; dsimp only at ht ⊢; omega))
      have g2 : (match Nat.blt 1 bc with | true => bc * (bc - 1) * g ⟨aa, ab, ac, bb + 1, bc - 2, cc⟩ | false => 0) = 0 := by
        cases h' : Nat.blt 1 bc
        · rfl
        · have hbc2 : 1 < bc := Nat.blt_eq.mp h'
          rw [hg _ (fun ht => hs (by unfold okBoundP at ht ⊢; dsimp only at ht ⊢; omega))]; simp
      simp [g1, g2]
  have h4 : (match Nat.blt 0 cc with
    | true => cc * g ⟨aa, ab, ac, bb, bc + 1, cc - 1⟩ +
              cc * (ac + bc + cc - 1) * g ⟨aa, ab, ac, bb, bc, cc - 1⟩
    | false => 0) = 0 := by
    cases h : Nat.blt 0 cc
    · rfl
    · have hcc : 0 < cc := Nat.blt_eq.mp h
      have g1 : g ⟨aa, ab, ac, bb, bc + 1, cc - 1⟩ = 0 :=
        hg _ (fun ht => hs (by unfold okBoundP at ht ⊢; dsimp only at ht ⊢; omega))
      have g2 : g ⟨aa, ab, ac, bb, bc, cc - 1⟩ = 0 :=
        hg _ (fun ht => hs (by unfold okBoundP at ht ⊢; dsimp only at ht ⊢; omega))
      simp [g1, g2]
  simp [h1, h2, h3, h4]

lemma evalA_St_eq_zero_of_not_okBound {ra rb rc : ℕ} {g : St → ℕ}
    (hg : ∀ t, ¬ okBoundP ra rb rc t → g t = 0)
    {s : St} (hs : ¬ okBoundP (ra + 1) rb rc s) :
    evalA_St g s = 0 := by
  rcases s with ⟨aa, ab, ac, bb, bc, cc⟩
  unfold evalA_St
  have h0 : g ⟨aa + 1, ab, ac, bb, bc, cc⟩ = 0 :=
    hg _ (fun ht => hs (by unfold okBoundP at ht ⊢; dsimp only at ht ⊢; omega))
  have h1 : (match Nat.blt 0 ab with
    | true => 2 * ab * g ⟨aa + 1, ab - 1, ac, bb, bc, cc⟩ +
              (match Nat.blt 1 ab with | true => ab * (ab - 1) * g ⟨aa + 1, ab - 2, ac, bb, bc, cc⟩ | false => 0) +
              (match Nat.blt 0 ac with | true => 2 * ab * ac * g ⟨aa + 1, ab - 1, ac - 1, bb, bc, cc⟩ | false => 0) +
              (match Nat.blt 0 bc with | true => ab * bc * g ⟨aa, ab - 1, ac + 1, bb, bc - 1, cc⟩ | false => 0) +
              (match Nat.blt 0 cc with | true => ab * cc * g ⟨aa, ab - 1, ac + 1, bb, bc, cc - 1⟩ | false => 0)
    | false => 0) = 0 := by
    cases h : Nat.blt 0 ab
    · rfl
    · have hab : 0 < ab := Nat.blt_eq.mp h
      have g1 : g ⟨aa + 1, ab - 1, ac, bb, bc, cc⟩ = 0 :=
        hg _ (fun ht => hs (by unfold okBoundP at ht ⊢; dsimp only at ht ⊢; omega))
      have g2 : (match Nat.blt 1 ab with | true => ab * (ab - 1) * g ⟨aa + 1, ab - 2, ac, bb, bc, cc⟩ | false => 0) = 0 := by
        cases h' : Nat.blt 1 ab
        · rfl
        · have hab2 : 1 < ab := Nat.blt_eq.mp h'
          rw [hg _ (fun ht => hs (by unfold okBoundP at ht ⊢; dsimp only at ht ⊢; omega))]; simp
      have g3 : (match Nat.blt 0 ac with | true => 2 * ab * ac * g ⟨aa + 1, ab - 1, ac - 1, bb, bc, cc⟩ | false => 0) = 0 := by
        cases h' : Nat.blt 0 ac
        · rfl
        · have hac : 0 < ac := Nat.blt_eq.mp h'
          rw [hg _ (fun ht => hs (by unfold okBoundP at ht ⊢; dsimp only at ht ⊢; omega))]; simp
      have g4 : (match Nat.blt 0 bc with | true => ab * bc * g ⟨aa, ab - 1, ac + 1, bb, bc - 1, cc⟩ | false => 0) = 0 := by
        cases h' : Nat.blt 0 bc
        · rfl
        · have hbc : 0 < bc := Nat.blt_eq.mp h'
          rw [hg _ (fun ht => hs (by unfold okBoundP at ht ⊢; dsimp only at ht ⊢; omega))]; simp
      have g5 : (match Nat.blt 0 cc with | true => ab * cc * g ⟨aa, ab - 1, ac + 1, bb, bc, cc - 1⟩ | false => 0) = 0 := by
        cases h' : Nat.blt 0 cc
        · rfl
        · have hcc : 0 < cc := Nat.blt_eq.mp h'
          rw [hg _ (fun ht => hs (by unfold okBoundP at ht ⊢; dsimp only at ht ⊢; omega))]; simp
      simp [g1, g2, g3, g4, g5]
  have h2 : (match Nat.blt 0 ac with
    | true => 2 * ac * g ⟨aa + 1, ab, ac - 1, bb, bc, cc⟩ +
              (match Nat.blt 1 ac with | true => ac * (ac - 1) * g ⟨aa + 1, ab, ac - 2, bb, bc, cc⟩ | false => 0) +
              (match Nat.blt 0 bb with | true => ac * bb * g ⟨aa, ab + 1, ac - 1, bb - 1, bc, cc⟩ | false => 0) +
              (match Nat.blt 0 bc with | true => ac * bc * g ⟨aa, ab + 1, ac - 1, bb, bc - 1, cc⟩ | false => 0)
    | false => 0) = 0 := by
    cases h : Nat.blt 0 ac
    · rfl
    · have hac : 0 < ac := Nat.blt_eq.mp h
      have g1 : g ⟨aa + 1, ab, ac - 1, bb, bc, cc⟩ = 0 :=
        hg _ (fun ht => hs (by unfold okBoundP at ht ⊢; dsimp only at ht ⊢; omega))
      have g2 : (match Nat.blt 1 ac with | true => ac * (ac - 1) * g ⟨aa + 1, ab, ac - 2, bb, bc, cc⟩ | false => 0) = 0 := by
        cases h' : Nat.blt 1 ac
        · rfl
        · have hac2 : 1 < ac := Nat.blt_eq.mp h'
          rw [hg _ (fun ht => hs (by unfold okBoundP at ht ⊢; dsimp only at ht ⊢; omega))]; simp
      have g3 : (match Nat.blt 0 bb with | true => ac * bb * g ⟨aa, ab + 1, ac - 1, bb - 1, bc, cc⟩ | false => 0) = 0 := by
        cases h' : Nat.blt 0 bb
        · rfl
        · have hbb : 0 < bb := Nat.blt_eq.mp h'
          rw [hg _ (fun ht => hs (by unfold okBoundP at ht ⊢; dsimp only at ht ⊢; omega))]; simp
      have g4 : (match Nat.blt 0 bc with | true => ac * bc * g ⟨aa, ab + 1, ac - 1, bb, bc - 1, cc⟩ | false => 0) = 0 := by
        cases h' : Nat.blt 0 bc
        · rfl
        · have hbc : 0 < bc := Nat.blt_eq.mp h'
          rw [hg _ (fun ht => hs (by unfold okBoundP at ht ⊢; dsimp only at ht ⊢; omega))]; simp
      simp [g1, g2, g3, g4]
  have h3 : (match Nat.blt 0 bb with
    | true => bb * g ⟨aa, ab + 1, ac, bb - 1, bc, cc⟩ +
              bb * (ab + bb - 1 + bc) * g ⟨aa, ab, ac, bb - 1, bc, cc⟩ +
              (match Nat.blt 0 cc with | true => bb * cc * g ⟨aa, ab, ac, bb - 1, bc + 1, cc - 1⟩ | false => 0)
    | false => 0) = 0 := by
    cases h : Nat.blt 0 bb
    · rfl
    · have hbb : 0 < bb := Nat.blt_eq.mp h
      have g1 : g ⟨aa, ab + 1, ac, bb - 1, bc, cc⟩ = 0 :=
        hg _ (fun ht => hs (by unfold okBoundP at ht ⊢; dsimp only at ht ⊢; omega))
      have g2 : g ⟨aa, ab, ac, bb - 1, bc, cc⟩ = 0 :=
        hg _ (fun ht => hs (by unfold okBoundP at ht ⊢; dsimp only at ht ⊢; omega))
      have g3 : (match Nat.blt 0 cc with | true => bb * cc * g ⟨aa, ab, ac, bb - 1, bc + 1, cc - 1⟩ | false => 0) = 0 := by
        cases h' : Nat.blt 0 cc
        · rfl
        · have hcc : 0 < cc := Nat.blt_eq.mp h'
          rw [hg _ (fun ht => hs (by unfold okBoundP at ht ⊢; dsimp only at ht ⊢; omega))]; simp
      simp [g1, g2, g3]
  have h4 : (match Nat.blt 0 bc with
    | true => bc * g ⟨aa, ab, ac + 1, bb, bc - 1, cc⟩ +
              bc * g ⟨aa, ab + 1, ac, bb, bc - 1, cc⟩ +
              bc * (ab + ac + 2 * bb + bc - 1 + 2 * cc) * g ⟨aa, ab, ac, bb, bc - 1, cc⟩ +
              (match Nat.blt 1 bc with
               | true => bc * (bc - 1) * g ⟨aa, ab, ac, bb, bc - 2, cc + 1⟩ +
                         bc * (bc - 1) * g ⟨aa, ab, ac, bb + 1, bc - 2, cc⟩
               | false => 0)
    | false => 0) = 0 := by
    cases h : Nat.blt 0 bc
    · rfl
    · have hbc : 0 < bc := Nat.blt_eq.mp h
      have g1 : g ⟨aa, ab, ac + 1, bb, bc - 1, cc⟩ = 0 :=
        hg _ (fun ht => hs (by unfold okBoundP at ht ⊢; dsimp only at ht ⊢; omega))
      have g2 : g ⟨aa, ab + 1, ac, bb, bc - 1, cc⟩ = 0 :=
        hg _ (fun ht => hs (by unfold okBoundP at ht ⊢; dsimp only at ht ⊢; omega))
      have g3 : g ⟨aa, ab, ac, bb, bc - 1, cc⟩ = 0 :=
        hg _ (fun ht => hs (by unfold okBoundP at ht ⊢; dsimp only at ht ⊢; omega))
      have g4 : (match Nat.blt 1 bc with
        | true => bc * (bc - 1) * g ⟨aa, ab, ac, bb, bc - 2, cc + 1⟩ +
                  bc * (bc - 1) * g ⟨aa, ab, ac, bb + 1, bc - 2, cc⟩
        | false => 0) = 0 := by
        cases h' : Nat.blt 1 bc
        · rfl
        · have hbc2 : 1 < bc := Nat.blt_eq.mp h'
          rw [hg _ (fun ht => hs (by unfold okBoundP at ht ⊢; dsimp only at ht ⊢; omega)),
              hg _ (fun ht => hs (by unfold okBoundP at ht ⊢; dsimp only at ht ⊢; omega))]; simp
      simp [g1, g2, g3, g4]
  have h5 : (match Nat.blt 0 cc with
    | true => cc * g ⟨aa, ab, ac + 1, bb, bc, cc - 1⟩ +
              cc * (ac + bc + cc - 1) * g ⟨aa, ab, ac, bb, bc, cc - 1⟩
    | false => 0) = 0 := by
    cases h : Nat.blt 0 cc
    · rfl
    · have hcc : 0 < cc := Nat.blt_eq.mp h
      have g1 : g ⟨aa, ab, ac + 1, bb, bc, cc - 1⟩ = 0 :=
        hg _ (fun ht => hs (by unfold okBoundP at ht ⊢; dsimp only at ht ⊢; omega))
      have g2 : g ⟨aa, ab, ac, bb, bc, cc - 1⟩ = 0 :=
        hg _ (fun ht => hs (by unfold okBoundP at ht ⊢; dsimp only at ht ⊢; omega))
      simp [g1, g2]
  simp [h0, h1, h2, h3, h4, h5]

def dpR : ℕ → St → ℕ
  | 0 => finalWeight
  | k + 1 =>
    match k % 3 with
    | 0 => stepGeneral .A nbrsA (dpR k)
    | 1 => stepGeneral .B nbrsB' (dpR k)
    | _ => stepGeneral .C nbrsC (dpR k)

lemma dpR_step_round (r : ℕ) :
    dpR (3 * (r + 1)) = stepRound (dpR (3 * r)) := by
  have h3 : 3 * (r + 1) = (3 * r + 2) + 1 := by omega
  have h2 : 3 * r + 2 = (3 * r + 1) + 1 := by omega
  have hm2 : (3 * r + 2) % 3 = 2 := by omega
  have hm1 : (3 * r + 1) % 3 = 1 := by omega
  have hm0 : (3 * r) % 3 = 0 := by omega
  rw [h3, dpR, hm2, h2, dpR, hm1, dpR, hm0]; rfl

lemma dpR_round (r : ℕ) : dpR (3 * r) = stepRound^[r] finalWeight := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [dpR_step_round, Function.iterate_succ_apply', ih]

lemma dpR_zero_of_not_okBound (r : ℕ) :
    (∀ s, ¬ okBoundP r r r s → dpR (3 * r) s = 0) ∧
    (∀ s, ¬ okBoundP (r + 1) r r s → dpR (3 * r + 1) s = 0) ∧
    (∀ s, ¬ okBoundP (r + 1) (r + 1) r s → dpR (3 * r + 2) s = 0) := by
  induction r with
  | zero =>
    have h0 : ∀ s, ¬ okBoundP 0 0 0 s → dpR 0 s = 0 := fun _ hs => finalWeight_eq_zero_of_not_okBound hs
    have h1 : ∀ s, ¬ okBoundP 1 0 0 s → dpR 1 s = 0 := by
      intro s hs; change stepGeneral .A nbrsA (dpR 0) s = 0
      rw [stepGeneral_A_eq]; exact evalA_St_eq_zero_of_not_okBound h0 hs
    have h2 : ∀ s, ¬ okBoundP 1 1 0 s → dpR 2 s = 0 := by
      intro s hs; change stepGeneral .B nbrsB' (dpR 1) s = 0
      rw [stepGeneral_B_eq]; exact evalB_St_eq_zero_of_not_okBound h1 hs
    exact ⟨h0, h1, h2⟩
  | succ r ih =>
    rcases ih with ⟨_, _, h2⟩
    have h0 : ∀ s, ¬ okBoundP (r + 1) (r + 1) (r + 1) s → dpR (3 * (r + 1)) s = 0 := by
      intro s hs
      have heq : 3 * (r + 1) = (3 * r + 2) + 1 := by omega
      rw [heq]; unfold dpR
      have hmod : (3 * r + 2) % 3 = 2 := by omega
      rw [hmod]; simp only; rw [stepGeneral_C_eq]
      exact evalC_St_eq_zero_of_not_okBound h2 hs
    have h1 : ∀ s, ¬ okBoundP (r + 2) (r + 1) (r + 1) s → dpR (3 * (r + 1) + 1) s = 0 := by
      intro s hs
      unfold dpR
      have hmod : (3 * (r + 1)) % 3 = 0 := by omega
      rw [hmod]; simp only; rw [stepGeneral_A_eq]
      exact evalA_St_eq_zero_of_not_okBound h0 hs
    have h2' : ∀ s, ¬ okBoundP (r + 2) (r + 2) (r + 1) s → dpR (3 * (r + 1) + 2) s = 0 := by
      intro s hs
      have heq : 3 * (r + 1) + 2 = (3 * (r + 1) + 1) + 1 := by omega
      rw [heq]; unfold dpR
      have hmod : (3 * (r + 1) + 1) % 3 = 1 := by omega
      rw [hmod]; simp only; rw [stepGeneral_B_eq]
      exact evalB_St_eq_zero_of_not_okBound h1 hs
    exact ⟨h0, h1, h2'⟩

/-! ### 11. Phase 1 25-State Vector Iteration -/

structure Vec25 where
  v00 : ℕ
  v01 : ℕ
  v02 : ℕ
  v03 : ℕ
  v04 : ℕ
  v05 : ℕ
  v06 : ℕ
  v07 : ℕ
  v08 : ℕ
  v10 : ℕ
  v11 : ℕ
  v12 : ℕ
  v13 : ℕ
  v14 : ℕ
  v15 : ℕ
  v16 : ℕ
  v20 : ℕ
  v21 : ℕ
  v22 : ℕ
  v23 : ℕ
  v24 : ℕ
  v30 : ℕ
  v31 : ℕ
  v32 : ℕ
  v40 : ℕ

def Vec25.get (v : Vec25) : ℕ → ℕ → ℕ
  | 0, 0 => v.v00 | 0, 1 => v.v01 | 0, 2 => v.v02 | 0, 3 => v.v03 | 0, 4 => v.v04
  | 0, 5 => v.v05 | 0, 6 => v.v06 | 0, 7 => v.v07 | 0, 8 => v.v08
  | 1, 0 => v.v10 | 1, 1 => v.v11 | 1, 2 => v.v12 | 1, 3 => v.v13 | 1, 4 => v.v14
  | 1, 5 => v.v15 | 1, 6 => v.v16
  | 2, 0 => v.v20 | 2, 1 => v.v21 | 2, 2 => v.v22 | 2, 3 => v.v23 | 2, 4 => v.v24
  | 3, 0 => v.v30 | 3, 1 => v.v31 | 3, 2 => v.v32
  | 4, 0 => v.v40
  | _, _ => 0

def evalPair25 (v : Vec25) (aa ab : ℕ) : ℕ :=
  v.get (aa + 1) ab +
  2 * ab * v.get (aa + 1) (ab - 1) +
  (aa + 1) * v.get aa (ab + 1) +
  ab * (ab - 1) * v.get (aa + 1) (ab - 2) +
  (aa + 1) * (ab + aa) * v.get aa ab

def stepVec25 (v : Vec25) : Vec25 :=
  { v00 := evalPair25 v 0 0, v01 := evalPair25 v 0 1, v02 := evalPair25 v 0 2,
    v03 := evalPair25 v 0 3, v04 := evalPair25 v 0 4, v05 := evalPair25 v 0 5,
    v06 := evalPair25 v 0 6, v07 := evalPair25 v 0 7, v08 := evalPair25 v 0 8,
    v10 := evalPair25 v 1 0, v11 := evalPair25 v 1 1, v12 := evalPair25 v 1 2,
    v13 := evalPair25 v 1 3, v14 := evalPair25 v 1 4, v15 := evalPair25 v 1 5,
    v16 := evalPair25 v 1 6,
    v20 := evalPair25 v 2 0, v21 := evalPair25 v 2 1, v22 := evalPair25 v 2 2,
    v23 := evalPair25 v 2 3, v24 := evalPair25 v 2 4,
    v30 := evalPair25 v 3 0, v31 := evalPair25 v 3 1, v32 := evalPair25 v 3 2,
    v40 := evalPair25 v 4 0 }

lemma stepVec25_get (v : Vec25) (aa ab : ℕ) :
    (stepVec25 v).get aa ab = if 2 * aa + ab ≤ 8 then evalPair25 v aa ab else 0 := by
  rcases aa with _ | _ | _ | _ | _ | aa'
  · rcases ab with _ | _ | _ | _ | _ | _ | _ | _ | _ | ab' <;> (simp [Vec25.get, stepVec25]; try omega)
  · rcases ab with _ | _ | _ | _ | _ | _ | _ | ab' <;> (simp [Vec25.get, stepVec25]; try omega)
  · rcases ab with _ | _ | _ | _ | _ | ab' <;> (simp [Vec25.get, stepVec25]; try omega)
  · rcases ab with _ | _ | _ | ab' <;> (simp [Vec25.get, stepVec25]; try omega)
  · rcases ab with _ | ab' <;> (simp [Vec25.get, stepVec25]; try omega)
  · simp [Vec25.get]; omega

lemma vec25_get_zero_of_gt (v : Vec25) {aa ab : ℕ} (h : 8 < 2 * aa + ab) :
    v.get aa ab = 0 := by
  rcases aa with _ | _ | _ | _ | _ | aa'
  · rcases ab with _ | _ | _ | _ | _ | _ | _ | _ | _ | ab' <;> first | rfl | omega
  · rcases ab with _ | _ | _ | _ | _ | _ | _ | ab' <;> first | rfl | omega
  · rcases ab with _ | _ | _ | _ | _ | ab' <;> first | rfl | omega
  · rcases ab with _ | _ | _ | ab' <;> first | rfl | omega
  · rcases ab with _ | ab' <;> first | rfl | omega
  · rfl

lemma stepPair_vec25 {g : St → ℕ} {v : Vec25}
    (hg : ∀ aa ab, g ⟨aa, ab, 0, aa, 0, 0⟩ = v.get aa ab) :
    ∀ aa ab, stepPair g ⟨aa, ab, 0, aa, 0, 0⟩ = (stepVec25 v).get aa ab := by
  intro aa ab
  rw [stepPair_eq, stepVec25_get]
  unfold evalPair_St evalPair25
  rw [hg (aa + 1) ab, hg (aa + 1) (ab - 1), hg aa (ab + 1), hg (aa + 1) (ab - 2), hg aa ab]
  split_ifs with hle
  · rfl
  · have hgt : 8 < 2 * aa + ab := by omega
    have h1 : v.get (aa + 1) ab = 0 := vec25_get_zero_of_gt v (by omega)
    have h2 : 2 * ab * v.get (aa + 1) (ab - 1) = 0 := by
      cases ab with | zero => simp | succ ab' => rw [vec25_get_zero_of_gt v (by omega)]; simp
    have h3 : v.get aa (ab + 1) = 0 := vec25_get_zero_of_gt v (by omega)
    have h4 : ab * (ab - 1) * v.get (aa + 1) (ab - 2) = 0 := by
      rcases ab with _ | _ | ab'
      · simp
      · simp
      · rw [vec25_get_zero_of_gt v (by omega)]; simp
    have h5 : v.get aa ab = 0 := vec25_get_zero_of_gt v hgt
    simp [h1, h2, h3, h4, h5]

lemma iter_stepPair_vec25 {g : St → ℕ} {v0 : Vec25}
    (hg : ∀ aa ab, g ⟨aa, ab, 0, aa, 0, 0⟩ = v0.get aa ab) (k : ℕ) :
    ∀ aa ab, (stepPair^[k] g) ⟨aa, ab, 0, aa, 0, 0⟩ = (stepVec25^[k] v0).get aa ab := by
  induction k with
  | zero => exact hg
  | succ k ih =>
    intro aa ab
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact stepPair_vec25 ih aa ab

def v0Cert : Vec25 :=
  { v00 := 13291588850304, v01 := 106332710802432, v02 := 744328975617024,
    v03 := 4465973853702144, v04 := 22329869268510720, v05 := 89319477074042880,
    v06 := 267958431222128640, v07 := 535916862444257280, v08 := 535916862444257280,
    v10 := 166437423031296, v11 := 998624538187776, v12 := 4993122690938880,
    v13 := 19972490763755520, v14 := 59917472291266560, v15 := 119834944582533120,
    v16 := 119834944582533120,
    v20 := 1080689251740672, v21 := 4322757006962688, v22 := 12968271020888064,
    v23 := 25936542041776128, v24 := 25936542041776128,
    v30 := 2641872882885120, v31 := 5283745765770240, v32 := 5283745765770240,
    v40 := 913783813373952 }

lemma closed_form_check (n : ℕ) (h5 : 5 < n) (h25 : n ≤ 25) :
    (((stepVec25^[n - 6] v0Cert).v00 : ℕ) : ℚ) =
      (154924827300000 * (n : ℚ) + 5704752193340625) / 31250000000 * 20 ^ n
        - 3073238635 / 354294 * 18 ^ n - 13406475 / 235298 * 14 ^ n - 105 / 8192 * 8 ^ n := by
  interval_cases n
  · have h : (stepVec25^[0] v0Cert).v00 = 13291588850304 := by rfl
    rw [h]; norm_num
  · have h : (stepVec25^[1] v0Cert).v00 = 272770133833728 := by rfl
    rw [h]; norm_num
  · have h : (stepVec25^[2] v0Cert).v00 = 5592974244848640 := by rfl
    rw [h]; norm_num
  · have h : (stepVec25^[3] v0Cert).v00 = 114589457811509760 := by rfl
    rw [h]; norm_num
  · have h : (stepVec25^[4] v0Cert).v00 = 2346003227357153280 := by rfl
    rw [h]; norm_num
  · have h : (stepVec25^[5] v0Cert).v00 = 47997421109343037440 := by rfl
    rw [h]; norm_num
  · have h : (stepVec25^[6] v0Cert).v00 = 981371075463421009920 := by rfl
    rw [h]; norm_num
  · have h : (stepVec25^[7] v0Cert).v00 = 20053636344632184053760 := by rfl
    rw [h]; norm_num
  · have h : (stepVec25^[8] v0Cert).v00 = 409556768682236598190080 := by rfl
    rw [h]; norm_num
  · have h : (stepVec25^[9] v0Cert).v00 = 8360092086071998742691840 := by rfl
    rw [h]; norm_num
  · have h : (stepVec25^[10] v0Cert).v00 = 170567948261566724975493120 := by rfl
    rw [h]; norm_num
  · have h : (stepVec25^[11] v0Cert).v00 = 3478446688452290960163471360 := by rfl
    rw [h]; norm_num
  · have h : (stepVec25^[12] v0Cert).v00 = 70906470173375431565055098880 := by rfl
    rw [h]; norm_num
  · have h : (stepVec25^[13] v0Cert).v00 = 1444804224341790235429754634240 := by rfl
    rw [h]; norm_num
  · have h : (stepVec25^[14] v0Cert).v00 = 29428214824670023287111753400320 := by rfl
    rw [h]; norm_num
  · have h : (stepVec25^[15] v0Cert).v00 = 599182317318741637876505861160960 := by rfl
    rw [h]; norm_num
  · have h : (stepVec25^[16] v0Cert).v00 = 12195564265150828026329849061703680 := by rfl
    rw [h]; norm_num
  · have h : (stepVec25^[17] v0Cert).v00 = 248141679405848434636506279853424640 := by rfl
    rw [h]; norm_num
  · have h : (stepVec25^[18] v0Cert).v00 = 5047298122875757746555723686892011520 := by rfl
    rw [h]; norm_num
  · have h : (stepVec25^[19] v0Cert).v00 = 102632673035877169157340733018535362560 := by rfl
    rw [h]; norm_num




/-! ### 12. BST Certificate Definitions and Soundness -/

inductive BST where
  | E : BST
  | L : Nat → Nat → BST
  | N : Nat → Nat → BST → BST → BST

def BST.get (k : Nat) : BST → Nat
  | .E => 0
  | .L k0 v => match Nat.beq k k0 with | true => v | false => 0
  | .N k0 v l r =>
    match Nat.blt k k0 with
    | true => BST.get k l
    | false => match Nat.beq k k0 with | true => v | false => BST.get k r

def BST.mem (k : Nat) : BST → Bool
  | .E => false
  | .L k0 _ => Nat.beq k k0
  | .N k0 _ l r =>
    match Nat.blt k k0 with
    | true => BST.mem k l
    | false => match Nat.beq k k0 with | true => true | false => BST.mem k r

def pack (aa ab ac bb bc cc : Nat) : Nat :=
  aa + 16 * (ab + 16 * (ac + 16 * (bb + 16 * (bc + 16 * cc))))

def packSt (s : St) : Nat := pack s.aa s.ab s.ac s.bb s.bc s.cc

def unpack (k : Nat) : St :=
  ⟨k % 16, (k / 16) % 16, (k / 256) % 16,
   (k / 4096) % 16, (k / 65536) % 16, (k / 1048576) % 16⟩

def allCoordsLt16 (s : St) : Prop :=
  s.aa < 16 ∧ s.ab < 16 ∧ s.ac < 16 ∧ s.bb < 16 ∧ s.bc < 16 ∧ s.cc < 16

lemma unpack_packSt {s : St} (h : allCoordsLt16 s) : unpack (packSt s) = s := by
  rcases s with ⟨aa, ab, ac, bb, bc, cc⟩
  rcases h with ⟨h0, h1, h2, h3, h4, h5⟩
  unfold unpack packSt pack
  dsimp only at h0 h1 h2 h3 h4 h5 ⊢
  congr 1 <;> omega

def okBound (ra rb rc aa ab ac bb bc cc : Nat) : Bool :=
  let rem := ra + rb + rc
  let tot := aa + ab + ac + bb + bc + cc
  let ae := 2 * aa + ab + ac
  let be := ab + 2 * bb + bc
  let ce := ac + bc + 2 * cc
  Nat.ble tot (rem + 1) &&
  Nat.ble ae (2 * rc + 2) &&
  Nat.ble be (2 * ra + 2) &&
  Nat.ble ce (2 * (ra + rb) + 2) &&
  Nat.ble (ae + be + 2 * rb) (ce + 2 + 2 * rc + 2 * ra) &&
  Nat.ble (be + ce + 2 * rc) (ae + 2 + 2 * rb + 2 * ra) &&
  Nat.ble (ce + 2 * rc) (ae + be + 2 + 2 * rb + 2 * ra) &&
  Nat.ble (ae + 2 * ra) (be + ce + 2 + 2 * rc + 2 * rb)

lemma okBound_eq_true_iff (ra rb rc : ℕ) (s : St) :
    okBound ra rb rc s.aa s.ab s.ac s.bb s.bc s.cc = true ↔ okBoundP ra rb rc s := by
  unfold okBound okBoundP
  simp only [Bool.and_eq_true, Nat.ble_eq]
  tauto

def targetOk (ra rb rc : Nat) (nxt : BST) (aa ab ac bb bc cc : Nat) : Bool :=
  Nat.blt aa 16 && Nat.blt ab 16 && Nat.blt ac 16 &&
  Nat.blt bb 16 && Nat.blt bc 16 && Nat.blt cc 16 &&
  (match okBound ra rb rc aa ab ac bb bc cc with
   | false => true
   | true => BST.mem (pack aa ab ac bb bc cc) nxt)

def BST.checkAll (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat) : BST → Bool
  | .E => true
  | .L k v =>
    let s := unpack k
    Nat.beq (f s.aa s.ab s.ac s.bb s.bc s.cc) v
  | .N k v l r =>
    let s := unpack k
    Nat.beq (f s.aa s.ab s.ac s.bb s.bc s.cc) v && BST.checkAll f l && BST.checkAll f r

def BST.checkAllClosed (f : Nat → Nat → Nat → Nat → Nat → Nat → Bool) : BST → Bool
  | .E => true
  | .L k _ =>
    let s := unpack k
    f s.aa s.ab s.ac s.bb s.bc s.cc
  | .N k _ l r =>
    let s := unpack k
    f s.aa s.ab s.ac s.bb s.bc s.cc && BST.checkAllClosed f l && BST.checkAllClosed f r

def BST.allKeysOk (ra rb rc : Nat) : BST → Bool
  | .E => true
  | .L k _ =>
    let s := unpack k
    okBound ra rb rc s.aa s.ab s.ac s.bb s.bc s.cc
  | .N k _ l r =>
    let s := unpack k
    okBound ra rb rc s.aa s.ab s.ac s.bb s.bc s.cc &&
    BST.allKeysOk ra rb rc l && BST.allKeysOk ra rb rc r

lemma bst_get_eq_zero_of_not_mem (k : ℕ) (T : BST) (h : BST.mem k T = false) :
    BST.get k T = 0 := by
  induction T with
  | E => rfl
  | L k0 v =>
    unfold BST.mem at h; unfold BST.get
    rw [h]
  | N k0 v l r ihl ihr =>
    unfold BST.mem at h; unfold BST.get
    cases hlt : Nat.blt k k0
    · rw [hlt] at h; dsimp only at h ⊢
      cases heq : Nat.beq k k0
      · rw [heq] at h; dsimp only at h ⊢; exact ihr h
      · rw [heq] at h; cases h
    · rw [hlt] at h; dsimp only at h ⊢; exact ihl h

lemma bst_checkAll_mem (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (k : ℕ) (T : BST)
    (hc : BST.checkAll f T = true) (hm : BST.mem k T = true) :
    BST.get k T = f (unpack k).aa (unpack k).ab (unpack k).ac (unpack k).bb (unpack k).bc (unpack k).cc := by
  induction T with
  | E => cases hm
  | L k0 v =>
    unfold BST.mem at hm; unfold BST.get; rw [hm]; dsimp only
    have hk : k = k0 := Nat.beq_eq.mp hm
    subst hk
    unfold BST.checkAll at hc
    exact (Nat.beq_eq.mp hc).symm
  | N k0 v l r ihl ihr =>
    unfold BST.checkAll at hc
    simp only [Bool.and_eq_true] at hc
    unfold BST.mem at hm; unfold BST.get
    cases hlt : Nat.blt k k0
    · rw [hlt] at hm; dsimp only at hm ⊢
      cases heq : Nat.beq k k0
      · rw [heq] at hm; dsimp only at hm ⊢; exact ihr hc.2 hm
      · rw [heq] at hm; dsimp only at hm ⊢
        have hk : k = k0 := Nat.beq_eq.mp heq
        subst hk
        exact (Nat.beq_eq.mp hc.1.1).symm
    · rw [hlt] at hm; dsimp only at hm ⊢; exact ihl hc.1.2 hm

lemma bst_checkAllClosed_mem (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (k : ℕ) (T : BST)
    (hc : BST.checkAllClosed f T = true) (hm : BST.mem k T = true) :
    f (unpack k).aa (unpack k).ab (unpack k).ac (unpack k).bb (unpack k).bc (unpack k).cc = true := by
  induction T with
  | E => cases hm
  | L k0 v =>
    unfold BST.mem at hm
    have hk : k = k0 := Nat.beq_eq.mp hm
    subst hk; exact hc
  | N k0 v l r ihl ihr =>
    unfold BST.checkAllClosed at hc
    simp only [Bool.and_eq_true] at hc
    unfold BST.mem at hm
    cases hlt : Nat.blt k k0
    · rw [hlt] at hm; dsimp only at hm
      cases heq : Nat.beq k k0
      · rw [heq] at hm; dsimp only at hm; exact ihr hc.2 hm
      · have hk : k = k0 := Nat.beq_eq.mp heq
        subst hk; exact hc.1.1
    · rw [hlt] at hm; dsimp only at hm; exact ihl hc.1.2 hm

lemma bst_allKeysOk_mem (ra rb rc k : ℕ) (T : BST)
    (hc : BST.allKeysOk ra rb rc T = true) (hm : BST.mem k T = true) :
    okBoundP ra rb rc (unpack k) := by
  induction T with
  | E => cases hm
  | L k0 v =>
    unfold BST.mem at hm
    have hk : k = k0 := Nat.beq_eq.mp hm
    subst hk
    exact (okBound_eq_true_iff ra rb rc (unpack k)).mp hc
  | N k0 v l r ihl ihr =>
    unfold BST.allKeysOk at hc
    simp only [Bool.and_eq_true] at hc
    unfold BST.mem at hm
    cases hlt : Nat.blt k k0
    · rw [hlt] at hm; dsimp only at hm
      cases heq : Nat.beq k k0
      · rw [heq] at hm; dsimp only at hm; exact ihr hc.2 hm
      · have hk : k = k0 := Nat.beq_eq.mp heq
        subst hk
        exact (okBound_eq_true_iff ra rb rc (unpack k)).mp hc.1.1
    · rw [hlt] at hm; dsimp only at hm; exact ihl hc.1.2 hm

lemma bst_lookup_eq_of_targetOk {ra rb rc : ℕ} {nxt : BST} {g : St → ℕ}
    (hnxt_eq : ∀ t, allCoordsLt16 t → BST.mem (packSt t) nxt = true → BST.get (packSt t) nxt = g t)
    (hnxt_ok : BST.allKeysOk ra rb rc nxt = true)
    (hg_zero : ∀ t, ¬ okBoundP ra rb rc t → g t = 0)
    {aa ab ac bb bc cc : ℕ}
    (ht : targetOk ra rb rc nxt aa ab ac bb bc cc = true) :
    BST.get (pack aa ab ac bb bc cc) nxt = g ⟨aa, ab, ac, bb, bc, cc⟩ := by
  unfold targetOk at ht
  simp only [Bool.and_eq_true, Nat.blt_eq] at ht
  rcases ht with ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, hmem⟩
  let t : St := ⟨aa, ab, ac, bb, bc, cc⟩
  have hlt : allCoordsLt16 t := ⟨h0, h1, h2, h3, h4, h5⟩
  by_cases hok : okBoundP ra rb rc t
  · have hokb : okBound ra rb rc aa ab ac bb bc cc = true :=
      (okBound_eq_true_iff ra rb rc t).mpr hok
    rw [hokb] at hmem; dsimp only at hmem
    exact hnxt_eq t hlt hmem
  · rw [hg_zero t hok]
    cases hm : BST.mem (pack aa ab ac bb bc cc) nxt
    · exact bst_get_eq_zero_of_not_mem _ _ hm
    · exfalso
      have hbad := bst_allKeysOk_mem ra rb rc (packSt t) nxt hnxt_ok hm
      rw [unpack_packSt hlt] at hbad
      exact hok hbad

def evalC (nxt : BST) (aa ab ac bb bc cc : Nat) : Nat :=
  let g := fun a b c d e f => BST.get (pack a b c d e f) nxt
  g aa ab ac bb bc (cc + 1) +
  (match Nat.blt 0 aa with
   | true => aa * g (aa - 1) ab (ac + 1) bb bc cc +
             aa * (aa - 1 + ab + ac) * g (aa - 1) ab ac bb bc cc
   | false => 0) +
  (match Nat.blt 0 ab with
   | true => ab * g aa (ab - 1) ac bb (bc + 1) cc +
             (match Nat.blt 1 ab with | true => ab * (ab - 1) * g aa (ab - 2) ac (bb + 1) bc cc | false => 0) +
             (match Nat.blt 0 ac with | true => ab * ac * g aa (ab - 1) (ac - 1) bb (bc + 1) cc | false => 0)
   | false => 0) +
  (match Nat.blt 0 ac with
   | true => 2 * ac * g aa ab (ac - 1) bb bc (cc + 1) +
             (match Nat.blt 1 ac with | true => ac * (ac - 1) * g aa ab (ac - 2) bb bc (cc + 1) | false => 0)
   | false => 0)

def closedC (ra rb rc : Nat) (nxt : BST) (aa ab ac bb bc cc : Nat) : Bool :=
  let ok := targetOk ra rb rc nxt
  ok aa ab ac bb bc (cc + 1) &&
  (match Nat.blt 0 aa with
   | true =>
     ok (aa - 1) ab (ac + 1) bb bc cc &&
     (match Nat.blt 0 (aa - 1 + ab + ac) with | true => ok (aa - 1) ab ac bb bc cc | false => true)
   | false => true) &&
  (match Nat.blt 0 ab with
   | true => ok aa (ab - 1) ac bb (bc + 1) cc &&
             (match Nat.blt 1 ab with | true => ok aa (ab - 2) ac (bb + 1) bc cc | false => true) &&
             (match Nat.blt 0 ac with | true => ok aa (ab - 1) (ac - 1) bb (bc + 1) cc | false => true)
   | false => true) &&
  (match Nat.blt 0 ac with
   | true => ok aa ab (ac - 1) bb bc (cc + 1) &&
             (match Nat.blt 1 ac with | true => ok aa ab (ac - 2) bb bc (cc + 1) | false => true)
   | false => true)

def evalB (nxt : BST) (aa ab ac bb bc cc : Nat) : Nat :=
  let g := fun a b c d e f => BST.get (pack a b c d e f) nxt
  g aa ab ac (bb + 1) bc cc +
  (match Nat.blt 0 ac with
   | true => ac * g aa (ab + 1) (ac - 1) bb bc cc +
             (match Nat.blt 1 ac with | true => ac * (ac - 1) * g (aa + 1) ab (ac - 2) bb bc cc | false => 0) +
             (match Nat.blt 0 bc with | true => ac * bc * g aa (ab + 1) (ac - 1) bb (bc - 1) cc | false => 0)
   | false => 0) +
  (match Nat.blt 0 bc with
   | true => 2 * bc * g aa ab ac (bb + 1) (bc - 1) cc +
             (match Nat.blt 1 bc with | true => bc * (bc - 1) * g aa ab ac (bb + 1) (bc - 2) cc | false => 0)
   | false => 0) +
  (match Nat.blt 0 cc with
   | true => cc * g aa ab ac bb (bc + 1) (cc - 1) +
             cc * (ac + bc + cc - 1) * g aa ab ac bb bc (cc - 1)
   | false => 0)

def closedB (ra rb rc : Nat) (nxt : BST) (aa ab ac bb bc cc : Nat) : Bool :=
  let ok := targetOk ra rb rc nxt
  ok aa ab ac (bb + 1) bc cc &&
  (match Nat.blt 0 ac with
   | true => ok aa (ab + 1) (ac - 1) bb bc cc &&
             (match Nat.blt 1 ac with | true => ok (aa + 1) ab (ac - 2) bb bc cc | false => true) &&
             (match Nat.blt 0 bc with | true => ok aa (ab + 1) (ac - 1) bb (bc - 1) cc | false => true)
   | false => true) &&
  (match Nat.blt 0 bc with
   | true => ok aa ab ac (bb + 1) (bc - 1) cc &&
             (match Nat.blt 1 bc with | true => ok aa ab ac (bb + 1) (bc - 2) cc | false => true)
   | false => true) &&
  (match Nat.blt 0 cc with
   | true =>
     ok aa ab ac bb (bc + 1) (cc - 1) &&
     (match Nat.blt 0 (ac + bc + cc - 1) with | true => ok aa ab ac bb bc (cc - 1) | false => true)
   | false => true)

def evalA (nxt : BST) (aa ab ac bb bc cc : Nat) : Nat :=
  let g := fun a b c d e f => BST.get (pack a b c d e f) nxt
  g (aa + 1) ab ac bb bc cc +
  (match Nat.blt 0 ab with
   | true => 2 * ab * g (aa + 1) (ab - 1) ac bb bc cc +
             (match Nat.blt 1 ab with | true => ab * (ab - 1) * g (aa + 1) (ab - 2) ac bb bc cc | false => 0) +
             (match Nat.blt 0 ac with | true => 2 * ab * ac * g (aa + 1) (ab - 1) (ac - 1) bb bc cc | false => 0) +
             (match Nat.blt 0 bc with | true => ab * bc * g aa (ab - 1) (ac + 1) bb (bc - 1) cc | false => 0) +
             (match Nat.blt 0 cc with | true => ab * cc * g aa (ab - 1) (ac + 1) bb bc (cc - 1) | false => 0)
   | false => 0) +
  (match Nat.blt 0 ac with
   | true => 2 * ac * g (aa + 1) ab (ac - 1) bb bc cc +
             (match Nat.blt 1 ac with | true => ac * (ac - 1) * g (aa + 1) ab (ac - 2) bb bc cc | false => 0) +
             (match Nat.blt 0 bb with | true => ac * bb * g aa (ab + 1) (ac - 1) (bb - 1) bc cc | false => 0) +
             (match Nat.blt 0 bc with | true => ac * bc * g aa (ab + 1) (ac - 1) bb (bc - 1) cc | false => 0)
   | false => 0) +
  (match Nat.blt 0 bb with
   | true => bb * g aa (ab + 1) ac (bb - 1) bc cc +
             bb * (ab + bb - 1 + bc) * g aa ab ac (bb - 1) bc cc +
             (match Nat.blt 0 cc with | true => bb * cc * g aa ab ac (bb - 1) (bc + 1) (cc - 1) | false => 0)
   | false => 0) +
  (match Nat.blt 0 bc with
   | true => bc * g aa ab (ac + 1) bb (bc - 1) cc +
             bc * g aa (ab + 1) ac bb (bc - 1) cc +
             bc * (ab + ac + 2 * bb + bc - 1 + 2 * cc) * g aa ab ac bb (bc - 1) cc +
             (match Nat.blt 1 bc with
              | true => bc * (bc - 1) * g aa ab ac bb (bc - 2) (cc + 1) +
                        bc * (bc - 1) * g aa ab ac (bb + 1) (bc - 2) cc
              | false => 0)
   | false => 0) +
  (match Nat.blt 0 cc with
   | true => cc * g aa ab (ac + 1) bb bc (cc - 1) +
             cc * (ac + bc + cc - 1) * g aa ab ac bb bc (cc - 1)
   | false => 0)

def closedA (ra rb rc : Nat) (nxt : BST) (aa ab ac bb bc cc : Nat) : Bool :=
  let ok := targetOk ra rb rc nxt
  ok (aa + 1) ab ac bb bc cc &&
  (match Nat.blt 0 ab with
   | true => ok (aa + 1) (ab - 1) ac bb bc cc &&
             (match Nat.blt 1 ab with | true => ok (aa + 1) (ab - 2) ac bb bc cc | false => true) &&
             (match Nat.blt 0 ac with | true => ok (aa + 1) (ab - 1) (ac - 1) bb bc cc | false => true) &&
             (match Nat.blt 0 bc with | true => ok aa (ab - 1) (ac + 1) bb (bc - 1) cc | false => true) &&
             (match Nat.blt 0 cc with | true => ok aa (ab - 1) (ac + 1) bb bc (cc - 1) | false => true)
   | false => true) &&
  (match Nat.blt 0 ac with
   | true => ok (aa + 1) ab (ac - 1) bb bc cc &&
             (match Nat.blt 1 ac with | true => ok (aa + 1) ab (ac - 2) bb bc cc | false => true) &&
             (match Nat.blt 0 bb with | true => ok aa (ab + 1) (ac - 1) (bb - 1) bc cc | false => true) &&
             (match Nat.blt 0 bc with | true => ok aa (ab + 1) (ac - 1) bb (bc - 1) cc | false => true)
   | false => true) &&
  (match Nat.blt 0 bb with
   | true =>
     ok aa (ab + 1) ac (bb - 1) bc cc &&
     (match Nat.blt 0 (ab + bb - 1 + bc) with | true => ok aa ab ac (bb - 1) bc cc | false => true) &&
     (match Nat.blt 0 cc with | true => ok aa ab ac (bb - 1) (bc + 1) (cc - 1) | false => true)
   | false => true) &&
  (match Nat.blt 0 bc with
   | true =>
     ok aa ab (ac + 1) bb (bc - 1) cc &&
     ok aa (ab + 1) ac bb (bc - 1) cc &&
     (match Nat.blt 0 (ab + ac + 2 * bb + bc - 1 + 2 * cc) with | true => ok aa ab ac bb (bc - 1) cc | false => true) &&
     (match Nat.blt 1 bc with
      | true => ok aa ab ac bb (bc - 2) (cc + 1) && ok aa ab ac (bb + 1) (bc - 2) cc
      | false => true)
   | false => true) &&
  (match Nat.blt 0 cc with
   | true =>
     ok aa ab (ac + 1) bb bc (cc - 1) &&
     (match Nat.blt 0 (ac + bc + cc - 1) with | true => ok aa ab ac bb bc (cc - 1) | false => true)
   | false => true)

private lemma mul_zero_eq_of_blt_false {c a x y : ℕ} (h : Nat.blt 0 c = false) :
    a * c * x = a * c * y := by
  have hc : c = 0 := by
    cases c with
    | zero => rfl
    | succ m => simp [Nat.blt, Nat.ble] at h
  simp [hc]

lemma stepC_sound {ra rb rc : ℕ} {cur nxt : BST} {g : St → ℕ}
    (hchk : BST.checkAll (evalC nxt) cur = true)
    (hcl : BST.checkAllClosed (closedC ra rb rc nxt) cur = true)
    (hok : BST.allKeysOk ra rb rc nxt = true)
    (hnxt : ∀ t, allCoordsLt16 t → BST.mem (packSt t) nxt = true → BST.get (packSt t) nxt = g t)
    (hzero : ∀ t, ¬ okBoundP ra rb rc t → g t = 0) :
    ∀ s, allCoordsLt16 s → BST.mem (packSt s) cur = true →
      BST.get (packSt s) cur = evalC_St g s := by
  intro s hlt hmem
  rw [bst_checkAll_mem (evalC nxt) (packSt s) cur hchk hmem, unpack_packSt hlt]
  have hcls := bst_checkAllClosed_mem (closedC ra rb rc nxt) (packSt s) cur hcl hmem
  rw [unpack_packSt hlt] at hcls
  rcases s with ⟨aa, ab, ac, bb, bc, cc⟩
  unfold evalC evalC_St; unfold closedC at hcls
  dsimp only at hcls ⊢
  have L := fun {a b c d e f} ht => bst_lookup_eq_of_targetOk hnxt hok hzero (aa := a) (ab := b) (ac := c) (bb := d) (bc := e) (cc := f) ht
  simp only [Bool.and_eq_true] at hcls
  rcases hcls with ⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩
  rw [L hc0]
  congr 1; congr 1; congr 1
  · cases ha : Nat.blt 0 aa with
    | false => rfl
    | true =>
      dsimp only
      rw [ha] at hc1; simp only [Bool.and_eq_true] at hc1
      rw [L hc1.1]
      congr 1
      cases hc' : Nat.blt 0 (aa - 1 + ab + ac) with
      | false => exact mul_zero_eq_of_blt_false hc'
      | true => rw [hc'] at hc1; rw [L hc1.2]
  · cases hb : Nat.blt 0 ab with
    | false => rfl
    | true =>
      dsimp only
      rw [hb] at hc2; simp only [Bool.and_eq_true] at hc2
      rw [L hc2.1.1]
      congr 1; congr 1
      · cases hb1 : Nat.blt 1 ab with
        | false => rfl
        | true => rw [hb1] at hc2; rw [L hc2.1.2]
      · cases hc : Nat.blt 0 ac with
        | false => rfl
        | true => rw [hc] at hc2; rw [L hc2.2]
  · cases hc : Nat.blt 0 ac with
    | false => rfl
    | true =>
      dsimp only
      rw [hc] at hc3; simp only [Bool.and_eq_true] at hc3
      rw [L hc3.1]
      congr 1
      cases hc1' : Nat.blt 1 ac with
      | false => rfl
      | true => rw [hc1'] at hc3; rw [L hc3.2]

lemma stepB_sound {ra rb rc : ℕ} {cur nxt : BST} {g : St → ℕ}
    (hchk : BST.checkAll (evalB nxt) cur = true)
    (hcl : BST.checkAllClosed (closedB ra rb rc nxt) cur = true)
    (hok : BST.allKeysOk ra rb rc nxt = true)
    (hnxt : ∀ t, allCoordsLt16 t → BST.mem (packSt t) nxt = true → BST.get (packSt t) nxt = g t)
    (hzero : ∀ t, ¬ okBoundP ra rb rc t → g t = 0) :
    ∀ s, allCoordsLt16 s → BST.mem (packSt s) cur = true →
      BST.get (packSt s) cur = evalB_St g s := by
  intro s hlt hmem
  rw [bst_checkAll_mem (evalB nxt) (packSt s) cur hchk hmem, unpack_packSt hlt]
  have hcls := bst_checkAllClosed_mem (closedB ra rb rc nxt) (packSt s) cur hcl hmem
  rw [unpack_packSt hlt] at hcls
  rcases s with ⟨aa, ab, ac, bb, bc, cc⟩
  unfold evalB evalB_St; unfold closedB at hcls
  dsimp only at hcls ⊢
  have L := fun {a b c d e f} ht => bst_lookup_eq_of_targetOk hnxt hok hzero (aa := a) (ab := b) (ac := c) (bb := d) (bc := e) (cc := f) ht
  simp only [Bool.and_eq_true] at hcls
  rcases hcls with ⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩
  rw [L hc0]
  congr 1; congr 1; congr 1
  · cases ha : Nat.blt 0 ac with
    | false => rfl
    | true =>
      dsimp only
      rw [ha] at hc1; simp only [Bool.and_eq_true] at hc1
      rw [L hc1.1.1]
      congr 1; congr 1
      · cases ha1 : Nat.blt 1 ac with
        | false => rfl
        | true => rw [ha1] at hc1; rw [L hc1.1.2]
      · cases hb : Nat.blt 0 bc with
        | false => rfl
        | true => rw [hb] at hc1; rw [L hc1.2]
  · cases hb : Nat.blt 0 bc with
    | false => rfl
    | true =>
      dsimp only
      rw [hb] at hc2; simp only [Bool.and_eq_true] at hc2
      rw [L hc2.1]
      congr 1
      cases hb1 : Nat.blt 1 bc with
      | false => rfl
      | true => rw [hb1] at hc2; rw [L hc2.2]
  · cases hc : Nat.blt 0 cc with
    | false => rfl
    | true =>
      dsimp only
      rw [hc] at hc3; simp only [Bool.and_eq_true] at hc3
      rw [L hc3.1]
      congr 1
      cases hc' : Nat.blt 0 (ac + bc + cc - 1) with
      | false => exact mul_zero_eq_of_blt_false hc'
      | true => rw [hc'] at hc3; rw [L hc3.2]

lemma stepA_sound {ra rb rc : ℕ} {cur nxt : BST} {g : St → ℕ}
    (hchk : BST.checkAll (evalA nxt) cur = true)
    (hcl : BST.checkAllClosed (closedA ra rb rc nxt) cur = true)
    (hok : BST.allKeysOk ra rb rc nxt = true)
    (hnxt : ∀ t, allCoordsLt16 t → BST.mem (packSt t) nxt = true → BST.get (packSt t) nxt = g t)
    (hzero : ∀ t, ¬ okBoundP ra rb rc t → g t = 0) :
    ∀ s, allCoordsLt16 s → BST.mem (packSt s) cur = true →
      BST.get (packSt s) cur = evalA_St g s := by
  intro s hlt hmem
  rw [bst_checkAll_mem (evalA nxt) (packSt s) cur hchk hmem, unpack_packSt hlt]
  have hcls := bst_checkAllClosed_mem (closedA ra rb rc nxt) (packSt s) cur hcl hmem
  rw [unpack_packSt hlt] at hcls
  rcases s with ⟨aa, ab, ac, bb, bc, cc⟩
  unfold evalA evalA_St; unfold closedA at hcls
  dsimp only at hcls ⊢
  have L := fun {a b c d e f} ht => bst_lookup_eq_of_targetOk hnxt hok hzero (aa := a) (ab := b) (ac := c) (bb := d) (bc := e) (cc := f) ht
  simp only [Bool.and_eq_true] at hcls
  rcases hcls with ⟨⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hc4⟩, hc5⟩
  rw [L hc0]
  congr 1; congr 1; congr 1; congr 1; congr 1
  · cases h : Nat.blt 0 ab with
    | false => rfl
    | true =>
      dsimp only
      rw [h] at hc1; simp only [Bool.and_eq_true] at hc1
      rw [L hc1.1.1.1.1]
      congr 1; congr 1; congr 1; congr 1
      · cases h' : Nat.blt 1 ab with
        | false => rfl
        | true => rw [h'] at hc1; rw [L hc1.1.1.1.2]
      · cases h' : Nat.blt 0 ac with
        | false => rfl
        | true => rw [h'] at hc1; rw [L hc1.1.1.2]
      · cases h' : Nat.blt 0 bc with
        | false => rfl
        | true => rw [h'] at hc1; rw [L hc1.1.2]
      · cases h' : Nat.blt 0 cc with
        | false => rfl
        | true => rw [h'] at hc1; rw [L hc1.2]
  · cases h : Nat.blt 0 ac with
    | false => rfl
    | true =>
      dsimp only
      rw [h] at hc2; simp only [Bool.and_eq_true] at hc2
      rw [L hc2.1.1.1]
      congr 1; congr 1; congr 1
      · cases h' : Nat.blt 1 ac with
        | false => rfl
        | true => rw [h'] at hc2; rw [L hc2.1.1.2]
      · cases h' : Nat.blt 0 bb with
        | false => rfl
        | true => rw [h'] at hc2; rw [L hc2.1.2]
      · cases h' : Nat.blt 0 bc with
        | false => rfl
        | true => rw [h'] at hc2; rw [L hc2.2]
  · cases h : Nat.blt 0 bb with
    | false => rfl
    | true =>
      dsimp only
      rw [h] at hc3; simp only [Bool.and_eq_true] at hc3
      rw [L hc3.1.1]
      congr 1; congr 1
      · cases h' : Nat.blt 0 (ab + bb - 1 + bc) with
        | false => exact mul_zero_eq_of_blt_false h'
        | true => rw [h'] at hc3; rw [L hc3.1.2]
      · cases h' : Nat.blt 0 cc with
        | false => rfl
        | true => rw [h'] at hc3; rw [L hc3.2]
  · cases h : Nat.blt 0 bc with
    | false => rfl
    | true =>
      dsimp only
      rw [h] at hc4; simp only [Bool.and_eq_true] at hc4
      rw [L hc4.1.1.1, L hc4.1.1.2]
      congr 1; congr 1
      · cases h' : Nat.blt 0 (ab + ac + 2 * bb + bc - 1 + 2 * cc) with
        | false => exact mul_zero_eq_of_blt_false h'
        | true => rw [h'] at hc4; rw [L hc4.1.2]
      · cases h' : Nat.blt 1 bc with
        | false => rfl
        | true =>
          rw [h'] at hc4; simp only [Bool.and_eq_true] at hc4
          rw [L hc4.2.1, L hc4.2.2]
  · cases h : Nat.blt 0 cc with
    | false => rfl
    | true =>
      dsimp only
      rw [h] at hc5; simp only [Bool.and_eq_true] at hc5
      rw [L hc5.1]
      congr 1
      cases h' : Nat.blt 0 (ac + bc + cc - 1) with
      | false => exact mul_zero_eq_of_blt_false h'
      | true => rw [h'] at hc5; rw [L hc5.2]



def bst0 : BST := (.N 4145 19972490763755520 (.N 96 267958431222128640 (.N 48 4465973853702144 (.N 16 106332710802432 (.L 0 13291588850304) (.L 32 744328975617024)) (.N 80 89319477074042880 (.L 64 22329869268510720) .E)) (.N 4097 166437423031296 (.N 128 535916862444257280 (.L 112 535916862444257280) .E) (.N 4129 4993122690938880 (.L 4113 998624538187776) .E))) (.N 8242 25936542041776128 (.N 8194 1080689251740672 (.N 4177 119834944582533120 (.L 4161 59917472291266560) (.L 4193 119834944582533120)) (.N 8226 12968271020888064 (.L 8210 4322757006962688) .E)) (.N 12307 5283745765770240 (.N 12291 2641872882885120 (.L 8258 25936542041776128) .E) (.N 16388 913783813373952 (.L 12323 5283745765770240) .E))))
def bst1 : BST := (.N 65632 35931152266629120 (.N 8449 180195466586112 (.N 4384 833629467847680 (.N 4160 489886567142400 (.N 4128 40823880595200 (.N 4112 8164776119040 (.L 4096 1360796019840) .E) (.L 4144 163295522380800)) (.N 4352 30509240967936 (.N 4192 979773134284800 (.L 4176 979773134284800) .E) (.L 4368 174890669688576))) (.N 8193 8769308140800 (.N 4432 17067787825489920 (.N 4416 9023780479887360 (.L 4400 3171222349009920) .E) (.L 4448 16088014691205120)) (.N 8241 210463395379200 (.N 8225 105231697689600 (.L 8209 35077232563200) .E) (.L 8257 210463395379200)))) (.N 12578 709851843025920 (.N 12290 21105833472000 (.N 8497 3693301011929088 (.N 8481 1951882203654144 (.L 8465 685704633781248) .E) (.L 8513 3482837616549888)) (.N 12546 397137588456960 (.N 12322 42211666944000 (.L 12306 42211666944000) .E) (.L 12562 752063509969920))) (.N 65568 364744477840896 (.N 65536 9461990055168 (.N 16643 122953953411072 (.L 16387 6895002009600) .E) (.L 65552 63512338346496)) (.N 65600 6641707467294720 (.L 65584 1742074628014080) (.L 65616 18945349267599360))))) (.N 1048672 139589738602260480 (.N 73762 1660796889366528 (.N 69681 4161475042283520 (.N 69649 381866819420160 (.N 69633 79881087140352 (.L 65648 33971605998059520) .E) (.L 69665 1457312812554240)) (.N 73730 304940592857088 (.N 69713 7481096503050240 (.L 69697 7902023293808640) .E) (.L 73746 872610111627264))) (.N 1048592 96870720747264 (.N 77843 302445902757888 (.N 77827 316235906777088 (.L 73778 1576373555478528) .E) (.L 1048576 13291588850304)) (.N 1048640 14871684189312000 (.N 1048624 3322751763465216 (.L 1048608 614582706884352) .E) (.L 1048656 52845029289953280)))) (.N 1056770 702759702286848 (.N 1052705 3296573206778880 (.N 1052673 135928182063360 (.N 1048704 209276718939832320 (.L 1048688 243248324937891840) .E) (.L 1052689 735688005239808)) (.N 1052753 54148906708992000 (.N 1052737 31025465001400320 (.L 1052721 11728980014561280) .E) (.L 1052769 46667810205941760))) (.N 1060867 1323825116682240 (.N 1056818 11630572185120768 (.N 1056802 6645684537243648 (.L 1056786 2506098216290304) .E) (.L 1056834 10054198629642240)) (.N 1060899 2028968423829504 (.L 1060883 2331414326587392) (.L 1064964 339227975614464))))))
def bst2 : BST := (.N 69632 8636822682624 (.N 12305 35077232563200 (.N 8241 228121588846080 (.N 4208 2079421778810880 (.N 4144 86642574117120 (.N 4112 2888085803904 (.L 4096 412583686272) (.L 4128 17328514823424)) (.N 4176 1039710889405440 (.L 4160 346570296468480) (.L 4192 2079421778810880))) (.N 8209 19010132403840 (.N 8193 3802026480768 (.L 8192 1360796019840) (.L 8208 8164776119040)) (.N 8225 76040529615360 (.L 8224 40823880595200) (.L 8240 163295522380800)))) (.N 8480 746986893730560 (.N 8273 456243177692160 (.N 8257 456243177692160 (.L 8256 489886567142400) (.L 8272 979773134284800)) (.N 8448 27621155164032 (.L 8288 979773134284800) (.L 8464 157562154865152))) (.N 8544 14008592912394240 (.N 8512 7984069590481920 (.L 8496 2824652052541440) (.L 8528 14988366046679040)) (.N 12290 15915878134272 (.L 12289 8769308140800) .E)))) (.N 16418 42211666944000 (.N 12561 609664104165888 (.N 12337 210463395379200 (.N 12321 105231697689600 (.L 12306 47747634402816) (.L 12322 95495268805632)) (.N 12353 210463395379200 (.L 12338 95495268805632) (.L 12545 161185334182272))) (.N 16386 21105833472000 (.N 12593 3237057834236928 (.L 12577 1723760614808064) (.L 12609 3026594438857728)) (.N 16402 42211666944000 (.L 16387 18027125102592) (.L 16403 18027125102592)))) (.N 65568 103921602989568 (.N 20483 6895002009600 (.N 16658 656568241164288 (.L 16642 349389954054144) (.L 16674 614356574220288)) (.N 65536 2062034753664 (.L 20739 104926828308480) (.L 65552 15671110656768))) (.N 65632 29094089961000960 (.N 65600 2771077793218560 (.L 65584 588872588290560) (.L 65616 10391170579937280)) (.N 65664 49870492806758400 (.L 65648 54029336364380160) .E))))) (.N 77859 489505132486656 (.N 73730 132199540154112 (.N 69696 5948566874357760 (.N 69664 330087448194048 (.N 69648 57736166738688 (.L 69633 23080723600512) (.L 69649 130880288641536)) (.N 69680 1568789479779840 (.L 69665 616381178400000) (.L 69681 2313443654369280))) (.N 69728 31772308709007360 (.N 69712 16865927488788480 (.L 69697 6484087785415680) (.L 69713 12055689215447040)) (.N 69744 29812762440437760 (.L 69729 11143202860062720) (.L 73729 72277034178816)))) (.N 73794 2408826813253632 (.N 73762 1395403944238080 (.N 73746 496966404347904 (.L 73745 343846554612480) (.L 73761 1305231753323520)) (.N 73778 2599817350864896 (.L 73777 3705231864591360) (.L 73793 6989536938424320))) (.N 77842 777114842821632 (.N 77826 273108836588544 (.L 73809 6568610147665920) (.L 77827 280806816448512)) (.N 77858 1469806351755264 (.L 77843 525559382691840) .E)))) (.N 1056785 604807716598272 (.N 1052720 2733879175174656 (.N 81939 266391652552704 (.N 81923 280181656571904 (.L 77874 1385383017867264) (.L 81924 83941462646784)) (.N 1052688 81199610090496 (.L 1052672 11229554096640) (.L 1052704 510661103894784))) (.N 1052784 189218988573511680 (.N 1052752 42453858710016000 (.L 1052736 12100606396093440) (.L 1052768 110495648641259520)) (.N 1056769 112847458462848 (.L 1052800 159406226133073920) .E))) (.N 1060898 5250280593005568 (.N 1056849 42093217493544960 (.N 1056817 9415536360192000 (.L 1056801 2680192028378880) (.L 1056833 24541377215984640)) (.N 1060866 570560162132736 (.L 1056865 35524607345879040) (.L 1060882 2009131811942400))) (.N 1064979 1805854943895552 (.N 1060930 7645371816388608 (.L 1060914 9030754834255872) (.L 1064963 1043018300233728)) (.N 1069060 255286512967680 (.L 1064995 1539463291342848) .E))))))
def bst3 : BST := (.N 12547 14183960875776 (.N 4384 36459001906560 (.N 4097 234673413312 (.N 272 3080996681280 (.N 80 64047698265600 (.N 48 5337308188800 (.N 32 1067461637760 (.L 16 177910272960) .E) (.L 64 21349232755200)) (.N 112 128095396531200 (.L 96 128095396531200) (.L 256 465558136320))) (.N 336 852968012198400 (.N 304 81755284060800 (.L 288 17418518449920) (.L 320 305671903488000)) (.N 368 1449745231334400 (.L 352 1577840627865600) (.L 4096 66520136448)))) (.N 4161 28160809597440 (.N 4129 4693468266240 (.N 4113 1173367066560 (.L 4112 399120818688) (.L 4128 1995604093440)) (.N 4145 14080404798720 (.L 4144 7982416373760) (.L 4160 23947249121280))) (.N 4352 1348340336448 (.N 4177 28160809597440 (.L 4176 47894498242560) (.L 4192 47894498242560)) (.N 4368 7690921200000 (.L 4353 3838195284864) (.L 4369 18017609357760))))) (.N 8257 10308338629632 (.N 8193 429514109568 (.N 4417 347940195793920 (.N 4401 188050502695680 (.N 4400 137853591252480 (.L 4385 67376969164800) .E) (.L 4416 389613524636160)) (.N 4433 319779386196480 (.L 4432 731332551029760) (.L 4448 683438052787200))) (.N 8225 5154169314816 (.N 8209 1718056438272 (.L 8194 985945521024) (.L 8210 2957836563072)) (.N 8241 10308338629632 (.L 8226 5915673126144) (.L 8242 5915673126144)))) (.N 8498 67581102267648 (.N 8466 39706224259968 (.N 8450 14221353607680 (.L 8449 7885362234624) (.L 8465 29823392500224)) (.N 8482 73496775393792 (.L 8481 84316008185856) (.L 8497 158323677742080))) (.N 12306 2076108337152 (.N 12290 1038054168576 (.L 8513 148015339112448) (.L 12291 1126695318912)) (.N 12322 2076108337152 (.L 12307 1126695318912) (.L 12546 17172705621888)))))) (.N 73731 17349987922560 (.N 65617 739759671982080 (.N 65553 8042051239680 (.N 16643 5246341415424 (.N 12578 30193194569472 (.N 12563 13057265556864 (.L 12562 32269302906624) .E) (.L 16387 344750100480)) (.N 65537 1418566344384 (.L 65536 420688136256) (.L 65552 2811776680896))) (.N 65585 142067151728640 (.N 65569 37863522065280 (.L 65568 16072418448000) (.L 65584 76370884053120)) (.N 65601 398040645588480 (.L 65600 289518703464960) (.L 65616 820661612152320)))) (.N 69665 63604902995712 (.N 69633 3523856437440 (.N 65633 683438052787200 (.L 65632 1545534227819520) (.L 65648 1449745231334400)) (.N 69649 16760253968064 (.L 69634 8139196838400) (.L 69650 30584896311552))) (.N 69697 340396063455744 (.N 69681 180506370357504 (.L 69666 85839015808512) (.L 69682 159846685364736)) (.N 69713 319779386196480 (.L 69698 148015339112448) (.L 73730 13339625381760))))) (.N 1052673 5504685147840 (.N 1048592 3955840476096 (.N 73778 67581102267648 (.N 73762 71733318941952 (.N 73747 32446585207296 (.L 73746 37942767808128) .E) (.L 73763 30193194569472)) (.N 77828 5246341415424 (.L 77827 13746765757824) (.L 77843 13057265556864))) (.N 1048656 2069042189575680 (.N 1048624 133202221462656 (.L 1048608 24879106651776) (.L 1048640 589640223260160)) (.N 1048688 9227395685329920 (.L 1048672 5386464956574720) (.L 1048704 7777650453995520)))) (.N 1056786 98246391252096 (.N 1052737 1197811140014592 (.N 1052705 130761018279936 (.L 1052689 29504254449600) (.L 1052721 459439170124032)) (.N 1052769 1735446830376960 (.L 1052753 2055226216573440) (.L 1056770 27896504158464))) (.N 1060867 51250381658496 (.N 1056818 441859492954368 (.L 1056802 256796405948160) (.L 1056834 374278390686720)) (.N 1060899 75696732002304 (.L 1060883 88753997559168) (.L 1064964 12764325648384)))))))
def bst4 : BST := (.N 135218 9884954704896 (.N 65632 9554353781760 (.N 8497 942966563328 (.N 4688 47546915834880 (.N 4384 910776111360 (.N 4160 325506078720 (.N 4128 54251013120 (.N 4112 13562753280 (.L 4096 2712550656) .E) (.L 4144 162753039360)) (.N 4352 50963906880 (.L 4176 325506078720) (.L 4368 241256781120))) (.N 4624 3639920676480 (.N 4432 4488138432000 (.N 4416 4813644510720 (.L 4400 2569575294720) .E) (.L 4608 824486847744)) (.N 4656 33075240860160 (.L 4640 12738130483200) (.L 4672 56523192698880)))) (.N 8256 86129381376 (.N 8224 43064690688 (.N 8208 14354896896 (.N 8193 11266550784 (.L 8192 3588724224) .E) (.L 8209 33799652352)) (.N 8240 86129381376 (.L 8225 67599304704) (.L 8241 67599304704))) (.N 8465 539082586368 (.N 8449 190960746240 (.L 8448 83495369472) (.L 8464 319626580992)) (.N 8481 1010565868032 (.L 8480 915815052288) (.L 8496 1745500723200))))) (.N 12561 350669988864 (.N 8753 10055359494144 (.N 8721 6981212178432 (.N 8705 2686459117056 (.N 8704 1577413227648 (.L 8512 1659371341824) .E) (.L 8720 5670399748608)) (.N 8737 11941292620800 (.L 8736 15179569141248) (.L 8752 26868136836096))) (.N 12306 12512600064 (.N 12290 12512600064 (.N 12289 8441123328 (.L 8768 23549394152448) .E) (.L 12305 16882246656)) (.N 12545 183776117760 (.L 12321 16882246656) (.L 12546 192179160576)))) (.N 16642 55138811904 (.N 12817 5471533900800 (.N 12801 3086436939264 (.N 12577 333787742208 (.L 12562 179666560512) .E) (.L 12802 2305272448512)) (.N 12833 4803958416384 (.L 12818 1945939327488) (.L 16386 2492098560))) (.N 65568 506600100480 (.N 65536 18695037120 (.L 16898 834737965056) (.L 65552 106745121408)) (.N 65600 5428189048320 (.L 65584 1917898375680) (.L 65616 10205365939200)))))) (.N 73762 414126812160 (.N 69712 3564352281600 (.N 69633 108213848064 (.N 65856 70010341378560 (.N 65824 7649669400960 (.N 65808 1727756612736 (.L 65792 322738257984) .E) (.L 65840 26859227005440)) (.N 65888 101657397150720 (.L 65872 120188027796480) (.L 69632 36880384128))) (.N 69680 1954434903552 (.N 69664 680188094976 (.N 69649 410322290688 (.L 69648 177224472192) .E) (.L 69665 1163367567360)) (.N 69696 3736611044352 (.L 69681 2191536525312) (.L 69697 2056337915904)))) (.N 69952 57766935034368 (.N 69920 12094446256896 (.N 69904 3353471878464 (.N 69889 1642643414976 (.L 69888 739537417920) .E) (.L 69905 5778329876736)) (.N 69936 32497273762560 (.L 69921 15093456890112) (.L 69937 25974245518848))) (.N 73730 232088606208 (.N 69968 50883840069120 (.L 69953 22031974476288) (.L 73729 140762843136)) (.N 73746 439152012288 (.L 73745 405406282752) (.L 73761 777048072192))))) (.N 131089 3463125508224 (.N 77826 144017326080 (.N 74002 5274107520768 (.N 73986 3048808927104 (.N 73985 2531627789568 (.L 73777 743283578880) .E) (.L 74001 6821924850432)) (.N 74018 4500647587584 (.L 74017 12165461650944) (.L 74033 10754602587648))) (.N 78098 2078305205760 (.N 78082 2327615958528 (.N 77842 139033128960 (.L 77827 68750954496) .E) (.L 78083 785813145984)) (.N 131073 779196180096 (.L 131072 282545747520) (.L 131088 1547752948608)))) (.N 131168 107552957690880 (.N 131136 68378405497344 (.N 131120 25398715037184 (.N 131105 12211212870144 (.L 131104 7029866854272) .E) (.L 131121 31980168340992)) (.N 131152 121810366817280 (.L 131137 55194190580736) (.L 131153 46968838917120))) (.N 135186 6649035001344 (.N 135170 2525796475392 (.L 135169 1496348256384) (.L 135185 5422341652992)) (.N 135202 11541461953536 (.L 135201 14645399827968) (.L 135217 26182607367168))))))) (.N 1060882 1163222046720 (.N 1052753 10411465098240 (.N 1048864 11950494580608 (.N 1048592 159215235840 (.N 139283 1891145636352 (.N 139267 2166149454336 (.N 139266 2916053908992 (.L 135233 23209473051648) .E) (.L 139282 5256038513664)) (.N 143363 796237848576 (.L 139298 4699905997824) (.L 1048576 25415753280))) (.N 1048672 57098018534400 (.N 1048640 13026627095040 (.N 1048624 3736131367680 (.L 1048608 848546293632) .E) (.L 1048656 33651692236800)) (.N 1048832 414726629760 (.L 1048688 47543664752640) (.L 1048848 2421132914496)))) (.N 1052689 810333684096 (.N 1048944 387673831157760 (.N 1048912 357080469696000 (.N 1048896 153580834437120 (.L 1048880 48366672134400) .E) (.L 1048928 536874893061120)) (.N 1052673 183709506432 (.L 1052672 66520136448) (.L 1052688 362240434560))) (.N 1052721 7329669769728 (.N 1052705 2831012445696 (.L 1052704 1633977700608) (.L 1052720 5855722707456)) (.N 1052737 12467803014144 (.L 1052736 15612733218816) (.L 1052752 27488855393280))))) (.N 1056786 1512384174720 (.N 1052977 78032652226560 (.N 1052945 10523650487808 (.N 1052929 2595325517376 (.N 1052928 1215300063552 (.L 1052768 23924503111680) .E) (.L 1052944 6190022528832)) (.N 1052961 33485259628800 (.L 1052960 25962663065088) (.L 1052976 85900483296000))) (.N 1053024 259118752204800 (.N 1053008 333927095385600 (.N 1052993 117623255920128 (.L 1052992 209591442906624) .E) (.L 1053009 85179816345600)) (.N 1056770 581490926976 (.L 1056769 346018740096) (.L 1056785 1243312117248)))) (.N 1057042 16203638502144 (.N 1056833 5128728486912 (.N 1056817 5872012065792 (.N 1056802 2585616337152 (.L 1056801 3324530068992) .E) (.L 1056818 2171489524992)) (.N 1057026 6921610534656 (.L 1057025 5532416157312) (.L 1057041 18354724722432))) (.N 1057074 17875416033792 (.N 1057058 24547553146368 (.L 1057057 44917719247872) (.L 1057073 71797964779008)) (.N 1060866 653619686400 (.L 1057089 55914633704448) (.L 1060867 475082236800)))))) (.N 1118289 120160747883520 (.N 1114176 179761586176512 (.N 1065219 1917116066304 (.N 1061138 14424137793792 (.N 1061122 8957487899520 (.N 1060898 1024188917760 (.L 1060883 406331282304) .E) (.L 1061123 4588366611456)) (.N 1061154 11321643670272 (.L 1061139 3396222183168) (.L 1064963 164381073408))) (.N 1114144 12903151782528 (.N 1114128 2529230933376 (.N 1114113 1095828086400 (.L 1114112 420688136256) .E) (.L 1114129 5428353325440)) (.N 1114160 54217936657152 (.L 1114145 22057973750784) (.L 1114161 70358657241600)))) (.N 1118225 11733209361024 (.N 1114209 180951361966080 (.N 1114193 248743131079680 (.N 1114192 439680886594560 (.L 1114177 164436463844352) .E) (.L 1114208 702573695585280)) (.N 1118209 2784319019520 (.L 1114224 547171731671040) (.L 1118210 4637482312320))) (.N 1118257 95777154703872 (.N 1118241 39023871556608 (.L 1118226 14861150919936) (.L 1118242 34909649409024)) (.N 1118273 153627677908992 (.L 1118258 53106604190208) (.L 1118274 38878670435328))))) (.N 2097280 2060504426373120 (.N 1126404 1278077377536 (.N 1122338 31939995527424 (.N 1122322 19761239067264 (.N 1122307 6811029504000 (.L 1122306 7994844116352) .E) (.L 1122323 10505745080064)) (.N 1122354 25191711694080 (.L 1122339 7801936879104) (.L 1126403 5899813925760))) (.N 2097216 353160744224256 (.N 2097184 19687604512128 (.N 2097168 3535152339840 (.L 1126419 4774813930368) .E) (.L 2097200 92319323507712)) (.N 2097248 2279997640442880 (.L 2097232 1053119804544000) (.L 2097264 3154847889715200)))) (.N 2105362 48568849221888 (.N 2101313 502765784589312 (.N 2101281 77371943611392 (.N 2101265 20167672466688 (.L 2101249 4289385084288) .E) (.L 2101297 231440031332352)) (.N 2101345 457954717593600 (.L 2101329 698276213360640) (.L 2105346 16139634363648))) (.N 2109443 20456199841536 (.N 2105394 148488148007424 (.L 2105378 106184069531136) (.L 2105410 98104724619264)) (.N 2109475 19563143970816 (.L 2109459 29112771831552) (.L 2113540 3123288502272))))))))
def bst5L : BST := (.N 16386 12512600064 (.N 8449 80748733824 (.N 4352 14450185536 (.N 368 5975318522880 (.N 256 2360169216 (.N 64 140950817280 (.N 32 7047540864 (.L 16 1174590144) (.L 48 35237704320)) (.N 96 845704903680 (.L 80 422852451840) (.L 112 845704903680))) (.N 320 1418738872320 (.N 288 85032025344 (.L 272 15346594368) (.L 304 389922422400)) (.N 352 6821023426560 (.L 336 3833364165120) .E))) (.N 4144 114949658880 (.N 4113 7689802560 (.N 4097 1537960512 (.L 4096 957913824) (.L 4112 5747482944)) (.N 4129 30759210240 (.L 4128 28737414720) .E)) (.N 4176 689697953280 (.N 4160 344848976640 (.L 4145 92277630720) (.L 4161 184555261440)) (.N 4192 689697953280 (.L 4177 184555261440) .E)))) (.N 8194 6373777920 (.N 4416 3822670886400 (.N 4384 376030736640 (.N 4368 80953630272 (.L 4353 18573560064) (.L 4369 85177997760)) (.N 4400 1389173287680 (.L 4385 309952780800) (.L 4401 837580711680))) (.N 4448 6265945866240 (.N 4432 6955643819520 (.L 4417 1490606161920) (.L 4433 1306050900480)) (.N 8193 6155098176 (.L 8192 2712550656) .E))) (.N 8240 162753039360 (.N 8224 54251013120 (.N 8209 24620392704 (.L 8208 13562753280) (.L 8210 19121333760)) (.N 8226 38242667520 (.L 8225 73861178112) .E)) (.N 8257 147722356224 (.N 8242 38242667520 (.L 8241 147722356224) (.L 8256 325506078720)) (.N 8448 45216423936 (.L 8272 325506078720) .E))))) (.N 12321 67599304704 (.N 8720 2872479598080 (.N 8496 2224726318080 (.N 8466 173964851712 (.N 8464 212519366400 (.L 8450 64362061824) (.L 8465 298374542592)) (.N 8481 821262449664 (.L 8480 795826452480) (.L 8482 309687035904))) (.N 8513 1347080186880 (.N 8498 271444368384 (.L 8497 1494802543104) (.L 8512 4123946557440)) (.N 8704 659503666176 (.L 8528 3798440478720) .E))) (.N 12290 14722677504 (.N 8784 34645913579520 (.N 8752 25245343825920 (.L 8736 9898265487360) (.L 8768 42242794536960)) (.N 12289 11266550784 (.L 12288 3588724224) .E)) (.N 12306 29445355008 (.N 12304 14354896896 (.L 12291 7038337536) (.L 12305 33799652352)) (.N 12320 43064690688 (.L 12307 7038337536) .E)))) (.N 12578 270650923776 (.N 12547 57382815744 (.N 12352 86129381376 (.N 12336 86129381376 (.L 12322 29445355008) (.L 12337 67599304704)) (.N 12545 166340353536 (.L 12544 69932616192) (.L 12546 164770816896))) (.N 12563 50344478208 (.N 12561 465221408256 (.L 12560 265375567872) (.L 12562 300096278784)) (.N 12577 862843511808 (.L 12576 753062012928) .E))) (.N 12817 5300444611584 (.N 12800 1140064298496 (.N 12593 795244207104 (.L 12592 1419994644480) (.L 12608 1333865263104)) (.N 12816 4029506058240 (.L 12801 2076962476032) .E)) (.N 12849 7284713785344 (.N 12833 8875202199552 (.L 12832 10582394148864) (.L 12848 18324799008768)) (.N 16385 8441123328 (.L 12864 15657068482560) .E)))))) (.N 69713 2933752780800 (.N 65616 8060937937920 (.N 16929 3154579292160 (.N 16657 283070684160 (.N 16417 16882246656 (.N 16401 16882246656 (.L 16387 4692225024) (.L 16402 12512600064)) (.N 16642 162733805568 (.L 16641 149976465408) (.L 16643 44524878336))) (.N 16898 1691003215872 (.N 16673 266188437504 (.L 16658 150221205504) (.L 16897 2126548767744)) (.N 16914 1390560804864 (.L 16913 3686956167168) .E))) (.N 65553 38836270848 (.N 65536 4567233216 (.N 20738 42626211840 (.L 20482 2492098560) (.L 20994 524911104000)) (.N 65552 30054804864 (.L 65537 6985365312) .E)) (.N 65585 653688576000 (.N 65569 178801749120 (.L 65568 168833863296) (.L 65584 786694487040)) (.N 65601 1776510466560 (.L 65600 2916878630400) .E)))) (.N 69634 37870889472 (.N 65840 8985958335360 (.N 65648 13363084062720 (.N 65632 14742479969280 (.L 65617 3183910410240) (.L 65633 2814799887360)) (.N 65808 405947330496 (.L 65792 66414643776) (.L 65824 2104942859136))) (.N 65904 95530345989120 (.N 65872 75039544696320 (.L 65856 30248608135680) (.L 65888 121425321784320)) (.N 69633 36758136192 (.L 69632 16779209472) .E))) (.N 69680 1687999057920 (.N 69664 449125271040 (.N 69649 171480484608 (.L 69648 95250155520) (.L 69650 138736002048)) (.N 69666 377965338624 (.L 69665 636681153024) .E)) (.N 69697 3229197493248 (.N 69682 679445342208 (.L 69681 1762321102848) (.L 69696 4738491095040)) (.N 69712 8825970032640 (.L 69698 602960007168) .E))))) (.N 73778 614747983104 (.N 73728 31455282816 (.N 69936 21023050982400 (.N 69904 1389967948032 (.N 69888 262608491904 (.L 69728 8174957875200) (.L 69889 458946928704)) (.N 69920 6075675736320 (.L 69905 1961756691264) (.L 69921 6613596526848))) (.N 69968 90688555284480 (.N 69952 53881209216000 (.L 69937 16435943578368) (.L 69953 26653084577280)) (.N 69984 74916716451840 (.L 69969 21025171422720) .E))) (.N 73747 134297284608 (.N 73744 150098965632 (.N 73730 131903352192 (.L 73729 95903651712) (.L 73731 74186979840)) (.N 73746 366264701568 (.L 73745 361081505280) .E)) (.N 73763 120220609536 (.N 73761 1015645211136 (.L 73760 571686068736) (.L 73762 673638693120)) (.N 73777 1896091812864 (.L 73776 1628928824832) .E)))) (.N 74034 4425741651456 (.N 74001 4514140428288 (.N 73984 548106931584 (.N 73793 1760893203456 (.L 73792 3085598886912) (.L 73808 2913340124160)) (.N 73986 1374539233920 (.L 73985 1301975660160) (.L 74000 2450570459904))) (.N 74018 5581791482112 (.N 74016 8699844635136 (.L 74002 3427811366400) (.L 74017 11596333257216)) (.N 74033 19570887677952 (.L 74032 22964481054720) .E))) (.N 77828 19181795328 (.N 77825 118229741568 (.N 74049 16219506060288 (.L 74048 40003373933568) (.L 74064 34422303283200)) (.N 77827 125760760704 (.L 77826 202643251200) .E)) (.N 77857 641849462784 (.N 77842 380261302272 (.L 77841 337806978048) (.L 77843 116376310656)) (.N 77873 608084969472 (.L 77858 355236102144) .E)))))))
def bst5R : BST := (.N 1057024 809080955136 (.N 139314 7349477437440 (.N 131184 158286490951680 (.N 131072 87672685056 (.N 78129 7255498613760 (.N 78098 3962033602560 (.N 78083 1052531832960 (.L 78082 2333881257984) (.L 78097 4801975644672)) (.N 78113 8395960458240 (.L 78099 847105765632) (.L 78114 3306355089408))) (.N 82178 1592441690112 (.N 81923 59366504448 (.L 81922 118992125952) (.L 81938 114007928832)) (.N 82194 1393181337600 (.L 82179 573348741120) .E))) (.N 131121 13904892182016 (.N 131104 2898551122944 (.N 131088 546591957504 (.L 131073 184466295360) (.L 131089 959765227392)) (.N 131120 12696254530560 (.L 131105 4112904198528) .E)) (.N 131153 56413994296320 (.N 131137 34665392134656 (.L 131136 44033021890560) (.L 131152 113145101291520)) (.N 131169 44678983173120 (.L 131168 190986322452480) .E)))) (.N 135234 9625767330816 (.N 135201 9602969837568 (.N 135184 1155257360640 (.N 135169 629087714304 (.L 135168 213513081984) (.L 135170 869796337536)) (.N 135186 2951571941376 (.L 135185 2761823964672) (.L 135200 5175890940672))) (.N 135218 12084759263232 (.N 135216 18416819487744 (.L 135202 7389657017856) (.L 135217 24746328668160)) (.N 135233 41908290084864 (.L 135232 48734743163904) .E))) (.N 139281 3928774846464 (.N 139265 1100423453184 (.N 135249 34864717271040 (.L 135248 85127090780160) (.L 135264 73473730283520)) (.N 139267 1455657889536 (.L 139266 1985435510784) .E)) (.N 139298 8770421846016 (.N 139283 2408272736256 (.L 139282 5145733527552) (.L 139297 10435096627200)) (.N 139313 18302795403264 (.L 139299 1942767493632) .E))))) (.N 1052768 42355538565120 (.N 1048688 56542835220480 (.N 147459 549387380736 (.N 143364 325448119296 (.N 143362 2076035549184 (.L 139329 15870455525376) (.L 143363 1649029736448)) (.N 143379 1411563718656 (.L 143378 3676102594560) (.L 143394 3220070879232))) (.N 1048640 4371185952000 (.N 1048608 200068325184 (.L 1048592 32874732864) (.L 1048624 1031576087808)) (.N 1048672 35642657594880 (.L 1048656 14567865177600) .E))) (.N 1052705 962028698112 (.N 1052688 129160430976 (.N 1052672 20848520064 (.L 1048704 43179751157760) (.L 1052673 43909995456)) (.N 1052704 679712430336 (.L 1052689 226701836544) .E)) (.N 1052737 7871979815424 (.N 1052721 3211433639424 (.L 1052720 2949436880640) (.L 1052736 10109748464640)) (.N 1052753 12514762137600 (.L 1052752 25590754298880) .E)))) (.N 1056785 638853199488 (.N 1053008 242564903239680 (.N 1052944 1799770664448 (.N 1052784 34180580689920 (.L 1052769 9581009356800) (.L 1052928 313077083904)) (.N 1052976 34619605424640 (.L 1052960 8728943608320) (.L 1052992 107345622251520))) (.N 1056769 146951370240 (.N 1053040 242988415488000 (.L 1053024 352085712629760) (.L 1056768 49740926976)) (.N 1056784 266990279040 (.L 1056770 202455950976) .E))) (.N 1056818 2661354614016 (.N 1056802 1667496653568 (.N 1056800 1184852429568 (.L 1056786 677920451712) (.L 1056801 2194331292672)) (.N 1056817 5567348666880 (.L 1056816 4167723649536) .E)) (.N 1056848 18662885360640 (.N 1056833 9238605520896 (.L 1056832 10874242123776) (.L 1056834 2046606630912)) (.N 1056864 15749545236480 (.L 1056849 7477712317440) .E)))))) (.N 1118225 3976348154112 (.N 1061153 26932774874112 (.N 1060867 323854671744 (.N 1057088 126296808505344 (.N 1057056 16561519711488 (.N 1057040 4039388520192 (.L 1057025 1891103192064) (.L 1057041 7514687100672)) (.N 1057072 53378510561280 (.L 1057057 23350276681728) (.L 1057073 52887148121088))) (.N 1057120 143755509196800 (.N 1057104 193927357716480 (.L 1057089 76964803043328) (.L 1057105 53267584665600)) (.N 1060866 449587574784 (.L 1060865 250115088384) .E))) (.N 1060913 3975920252928 (.N 1060897 2308884857856 (.N 1060882 1146119473152 (.L 1060881 882230611968) (.L 1060883 521948582784)) (.N 1060899 405572272128 (.L 1060898 1911977644032) .E)) (.N 1061122 4804788787200 (.N 1060929 3367835283456 (.L 1060914 1556741541888) (.L 1061121 3510838563840)) (.N 1061138 10934365630464 (.L 1061137 11347878458880) .E)))) (.N 1065250 6187896115200 (.N 1064978 782960744448 (.N 1061185 30870335139840 (.N 1061169 41493669037056 (.L 1061154 15994720014336) (.L 1061170 11131623383040)) (.N 1064963 349321476096 (.L 1064962 450976435200) (.L 1064964 63008741376))) (.N 1065219 2956503379968 (.N 1064994 668952815616 (.L 1064979 289954971648) (.L 1065218 5312716351488)) (.N 1065235 2093199667200 (.L 1065234 8250030268416) .E))) (.N 1114192 224063151667200 (.N 1114144 3732130861056 (.N 1069315 1009287475200 (.L 1069059 105014568960) (.L 1114128 648149097216)) (.N 1114176 72078917621760 (.L 1114160 18134809182720) .E)) (.N 1118208 286751177856 (.N 1114224 740028290641920 (.L 1114208 507862845112320) (.L 1114240 513380638310400)) (.N 1118224 1694263309056 (.L 1118209 816556434816) .E))))) (.N 1126450 14114003189760 (.N 1122322 10415002073088 (.N 1118289 164115702097920 (.N 1118257 49377209204736 (.N 1118241 15842210406912 (.L 1118240 8476341935616) (.L 1118256 34836113878272)) (.N 1118273 112250601612288 (.L 1118272 112592188726272) (.L 1118288 267293338767360))) (.N 1122305 1824570428544 (.N 1118305 114295560192000 (.L 1118304 412133816033280) (.L 1118320 307160995276800)) (.N 1122321 7522198512768 (.L 1122306 3324903183360) .E))) (.N 1122385 67406853196800 (.N 1122354 35019690356736 (.N 1122338 23807033745408 (.L 1122337 24395557980672) (.L 1122353 58133807599104)) (.N 1122370 24556729835520 (.L 1122369 90012979289088) .E)) (.N 1126419 6919277893632 (.N 1126403 4633475291136 (.L 1126402 4978330103808) (.L 1126418 11957001891840)) (.N 1126435 4927804231680 (.L 1126434 18671979700224) .E)))) (.N 2105377 43763465401344 (.N 2101312 200260537076736 (.N 2101264 2173104679680 (.N 1130500 807429980160 (.L 1130499 3426380476416) (.L 1130515 2666963957760)) (.N 2101296 53986552966656 (.L 2101280 11823206139648) .E)) (.N 2101376 947383647436800 (.N 2101344 1192986635028480 (.L 2101328 575857770854400) (.L 2101360 1561705637990400)) (.N 2105361 11761572485376 (.L 2105345 2568452223744) .E))) (.N 2109474 55235008733184 (.N 2105441 210201578496000 (.N 2105409 262520621733888 (.L 2105393 126262745644032) (.L 2105425 345015284889600)) (.N 2109458 26383004172288 (.L 2109442 9084916094976) .E)) (.N 2113555 14230318878720 (.N 2109506 44898051686400 (.L 2109490 73126058065920) (.L 2113539 10541539915776)) (.N 2117636 1382411059200 (.L 2113571 8896390963200) .E)))))))
def bst5 : BST := .N 78081 1813245184512 bst5L bst5R
def bst6L : BST := (.N 8705 128601816576 (.N 4369 24017119872 (.N 512 15648161280 (.N 256 1159611264 (.N 49 10067915520 (.N 32 2309172480 (.N 16 461834496 (.L 1 167798592) (.L 17 838992960)) (.N 48 9236689920 (.L 33 3355971840) .E)) (.N 80 55420139520 (.N 65 20135831040 (.L 64 27710069760) .E) (.N 96 55420139520 (.L 81 20135831040) .E))) (.N 305 91270575360 (.N 288 30169992960 (.N 272 6495833088 (.L 257 2024572032) (.L 273 9283867200)) (.N 304 111443281920 (.L 289 33779496960) .E)) (.N 336 557819412480 (.N 321 162405319680 (.L 320 306619776000) .E) (.N 352 502399272960 (.L 337 142269488640) .E)))) (.N 4128 3355971840 (.N 4096 167798592 (.N 576 2847859015680 (.N 544 344146521600 (.L 528 80897301504) (.L 560 1153699522560)) (.N 608 3575280660480 (.L 592 4580079206400) .E)) (.N 4112 838992960 (.N 4098 698967552 (.L 4097 496079328) .E) (.N 4114 2096902656 (.L 4113 1984317312) .E))) (.N 4161 11905903872 (.N 4145 11905903872 (.N 4130 4193805312 (.L 4129 5952951936) (.L 4144 10067915520)) (.N 4160 20135831040 (.L 4146 4193805312) .E)) (.N 4353 6500359296 (.N 4352 2792621760 (.L 4176 20135831040) .E) (.N 4368 13124115840 (.L 4354 7052764800) .E))))) (.N 8208 705088512 (.N 4624 177200019840 (.N 4402 29735172864 (.N 4386 33928978176 (.N 4384 49140491520 (.L 4370 19061391744) (.L 4385 66098407680)) (.N 4401 120290911488 (.L 4400 137353559040) .E)) (.N 4432 234435456000 (.N 4417 108385007616 (.L 4416 254571287040) .E) (.N 4609 74283409728 (.L 4608 40689650304) .E))) (.N 4673 772850926080 (.N 4656 1556850170880 (.N 4640 610519096320 (.L 4625 249099399168) (.L 4641 615101382144)) (.N 4672 2604557767680 (.L 4657 989620941312) .E)) (.N 8193 698967552 (.N 8192 176272128 (.L 4688 2135686855680) .E) (.N 8195 782037504 (.L 8194 1194304896) .E)))) (.N 8451 6375868416 (.N 8240 4230531072 (.N 8224 2115265536 (.N 8210 2388609792 (.L 8209 2096902656) (.L 8211 782037504)) (.N 8226 2388609792 (.L 8225 4193805312) .E)) (.N 8448 3428953728 (.N 8256 4230531072 (.L 8241 4193805312) .E) (.N 8450 13356531072 (.L 8449 10307027712) .E))) (.N 8481 53454555648 (.N 8466 24324452352 (.N 8465 28824180480 (.L 8464 13010726400) .E) (.N 8480 36916913664 (.L 8467 5593830912) .E)) (.N 8497 49260750336 (.N 8496 69603296256 (.L 8482 21935842560) .E) (.N 8704 55840945536 (.L 8512 65372765184) .E)))))) (.N 65793 36757628736 (.N 12817 181296990720 (.N 12291 391018752 (.N 8738 157052777472 (.N 8722 200924462592 (.N 8720 197342329344 (.L 8706 124786683648) (.L 8721 328157088768)) (.N 8737 549405066240 (.L 8736 518193160704) .E)) (.N 8768 766434198528 (.N 8753 450883565568 (.L 8752 897179728896) .E) (.N 12290 782037504 (.L 12289 415825920) .E))) (.N 12561 13927942656 (.N 12545 7379797248 (.N 12306 782037504 (.L 12305 831651840) (.L 12321 831651840)) (.N 12547 3710406528 (.L 12546 10170862848) .E)) (.N 12801 104576438016 (.N 12577 13096290816 (.L 12562 9388825344) .E) (.N 12803 26944296192 (.L 12802 105687700992) .E)))) (.N 65569 50978479872 (.N 65537 2945787456 (.N 16642 2131310592 (.N 12833 155104409088 (.L 12818 86910050304) (.L 16386 124604928)) (.N 65536 1033373952 (.L 16898 26245555200) .E)) (.N 65553 13736778624 (.N 65552 5864646528 (.L 65538 4121800320) .E) (.N 65568 27645246720 (.L 65554 15089266176) .E))) (.N 65601 258247263744 (.N 65585 141029535744 (.N 65584 103869043200 (.L 65570 41073993216) .E) (.N 65600 291471298560 (.L 65586 73760375808) .E)) (.N 65617 234435456000 (.N 65616 542670935040 (.L 65602 65372765184) .E) (.N 65792 16157697504 (.L 65632 502399272960) .E))))) (.N 69682 49260750336 (.N 69633 5913977088 (.N 65856 3310427462400 (.N 65825 529189866240 (.N 65809 157050646464 (.L 65808 85496294976) (.L 65824 373587996480)) (.N 65841 1314343247616 (.L 65840 1292201959680) .E)) (.N 65873 1678651937280 (.N 65872 5569041415680 (.L 65857 2129857408512) .E) (.N 69632 1538123328 (.L 65888 4597771230720) .E))) (.N 69664 27942112512 (.N 69649 22257973248 (.N 69635 8112220416 (.L 69634 10598734848) (.L 69648 7338072384)) (.N 69651 14660365824 (.L 69650 29407594752) .E)) (.N 69667 13096290816 (.N 69666 54037969920 (.L 69665 62580114432) .E) (.N 69681 116772618240 (.L 69680 79595806464) .E)))) (.N 69936 1120802049792 (.N 69904 119676864960 (.N 69888 26774568960 (.N 69697 108385007616 (.L 69696 150730550784) (.L 69712 142269488640)) (.N 69890 110418480384 (.L 69889 80231274336) .E)) (.N 69920 424743894528 (.N 69906 275134784256 (.L 69905 278053068672) .E) (.N 69922 447582693888 (.L 69921 713930730624) .E))) (.N 73729 5787513984 (.N 69952 1951666956288 (.N 69938 354450258432 (.L 69937 1204179731712) .E) (.N 69968 1678651937280 (.L 69953 997273223424) .E)) (.N 73732 2131310592 (.N 73731 10170862848 (.L 73730 12531996288) .E) (.N 73746 23499917568 (.L 73745 16530890112) .E)))))))
def bst6R : BST := (.N 1052961 1439825108736 (.N 139268 26245555200 (.N 131105 589493045760 (.N 77826 5843040768 (.N 74001 234816187392 (.N 73985 88702224000 (.N 73762 21935842560 (.L 73761 31398476544) (.L 73777 29735172864)) (.N 73987 85156427520 (.L 73986 144306448128) .E)) (.N 74017 410378012928 (.N 74003 68346789120 (.L 74002 244771252992) .E) (.N 74033 354450258432 (.L 74018 204057759744) .E))) (.N 131073 38657428608 (.N 78083 35834296320 (.N 77842 5593830912 (.L 77827 3710406528) (.L 78082 78203241216)) (.N 131072 10413072384 (.L 78098 68346789120) .E)) (.N 131089 169631234688 (.N 131088 56325940992 (.L 131074 69552478080) .E) (.N 131104 252277415424 (.L 131090 235814972928) .E)))) (.N 135171 116671580928 (.N 131138 766434198528 (.N 131122 963477199872 (.N 131120 897341211648 (.L 131106 589814539776) (.L 131121 1518158679552)) (.N 131137 2569226886144 (.L 131136 2373640409088) .E)) (.N 131168 3575280660480 (.N 131153 2135686855680 (.L 131152 4144358615040) .E) (.N 135170 122147096064 (.L 135169 53688874176) .E))) (.N 135203 155104409088 (.N 135187 192659710464 (.N 135186 316313303040 (.L 135185 191605440768) .E) (.N 135202 538626935808 (.L 135201 508692761856) .E)) (.N 135233 772850926080 (.N 135218 450883565568 (.L 135217 891791617536) .E) (.N 139267 101751676416 (.L 139266 101400132096) .E))))) (.N 1048928 21683814912000 (.N 1048640 622905949440 (.N 1048592 7955407584 (.N 143363 26944296192 (.N 139283 86910050304 (.L 139282 179428101120) (.L 139298 157052777472)) (.N 1048577 3520634496 (.L 1048576 1284111648) .E)) (.N 1048609 77153318976 (.N 1048608 41867798976 (.L 1048593 18178019520) .E) (.N 1048625 257634796032 (.L 1048624 181693748160) .E))) (.N 1048832 19266381504 (.N 1048672 2611822164480 (.N 1048656 1577246549760 (.L 1048641 631874852352) (.L 1048657 1005502440960)) (.N 1048688 2109422891520 (.L 1048673 771066984960) .E)) (.N 1048880 2130444748800 (.N 1048864 537145298688 (.L 1048848 110751565440) .E) (.N 1048912 14932339246080 (.L 1048896 6606671086080) .E)))) (.N 1052722 214414331904 (.N 1052690 54544581888 (.N 1052674 16285829184 (.N 1052672 2432777568 (.L 1048944 14976620789760) (.L 1052673 9067116768)) (.N 1052689 39421606752 (.L 1052688 13058542080) .E)) (.N 1052706 134226150912 (.N 1052705 135428453760 (.L 1052704 57954638016) .E) (.N 1052721 343705246848 (.L 1052720 203876439552) .E))) (.N 1052768 771066984960 (.N 1052738 165153581568 (.N 1052737 570637875456 (.L 1052736 532033512192) .E) (.N 1052753 462252867840 (.L 1052752 913336473600) .E)) (.N 1052944 197360547456 (.N 1052929 116595907776 (.L 1052928 39532276416) .E) (.N 1052960 809171234304 (.L 1052945 463326657792) .E)))))) (.N 1114177 6899344685568 (.N 1057073 2031723546624 (.N 1056787 42311393280 (.N 1053024 7027994142720 (.N 1052993 4748861090304 (.N 1052977 3261839348736 (.L 1052976 2608064603136) (.L 1052992 6171358247424)) (.N 1053009 3289334999040 (.L 1053008 9477713064960) .E)) (.N 1056771 26241128064 (.N 1056770 27838941312 (.L 1056769 12253087296) .E) (.N 1056786 70984827648 (.L 1056785 43224835200) .E))) (.N 1057025 171853011456 (.N 1056817 194888754432 (.N 1056802 118469737728 (.L 1056801 113143615488) (.L 1056803 32922567936)) (.N 1056833 165153581568 (.L 1056818 96533895168) .E)) (.N 1057042 676805439744 (.N 1057041 555484986624 (.L 1057026 297365571840) .E) (.N 1057058 990369888768 (.L 1057057 1318495156992) .E)))) (.N 1061154 304348368384 (.N 1060883 18122185728 (.N 1060867 21832592256 (.N 1057089 1512119706624 (.L 1057074 689778233856) (.L 1060866 22179719808)) (.N 1060882 38516398848 (.L 1060868 5250728448) .E)) (.N 1061123 184781461248 (.N 1061122 261168682752 (.L 1060898 32922567936) .E) (.N 1061139 130824979200 (.L 1061138 405617725440) .E))) (.N 1114129 244460951616 (.N 1114112 13988353536 (.N 1065219 50464373760 (.L 1064963 5250728448) .E) (.N 1114128 82639847232 (.L 1114113 50208768960) .E)) (.N 1114160 1698793599744 (.N 1114145 973830309888 (.L 1114144 413396058240) .E) (.N 1114176 5490080308224 (.L 1114161 3034971286272) .E))))) (.N 1126419 130824979200 (.N 1118258 2156071062528 (.N 1118210 204798052608 (.N 1114209 7027994142720 (.N 1114193 10088186734080 (.L 1114192 13032533491200) (.L 1114208 20094035420160)) (.N 1118209 89075283648 (.L 1114224 14976620789760) .E)) (.N 1118241 1190670366720 (.N 1118226 641367231744 (.L 1118225 367181369472) .E) (.N 1118257 2837031107328 (.L 1118242 1465818736896) .E))) (.N 1122323 427502790144 (.N 1122306 243442698240 (.N 1118274 1512119706624 (.L 1118273 4392493088256) (.L 1118289 3289334999040)) (.N 1122322 584568523008 (.L 1122307 286459825536) .E)) (.N 1122354 689778233856 (.N 1122339 304348368384 (.L 1122338 912676147200) .E) (.N 1126404 50464373760 (.L 1126403 168270732288) .E)))) (.N 2101313 12829315309056 (.N 2097264 76311376404480 (.N 2097216 9771272704512 (.N 2097184 576760682880 (.L 2097168 106005768192) (.L 2097200 2633771980800)) (.N 2097248 58249723622400 (.L 2097232 28104930201600) .E)) (.N 2101265 574329209856 (.N 2101249 125413296192 (.L 2097280 46358134824960) .E) (.N 2101297 6167792507904 (.L 2101281 2137283310336) .E))) (.N 2105394 3581954343936 (.N 2105346 444453879552 (.N 2101345 10294974443520 (.L 2101329 16873644441600) .E) (.N 2105378 2703653319168 (.L 2105362 1290930121728) .E)) (.N 2109459 699557451264 (.N 2109443 518049457920 (.L 2105410 2202397876224) .E) (.N 2113540 69120552960 (.L 2109475 437907492864) .E)))))))
def bst6 : BST := .N 73747 9388825344 bst6L bst6R
def bst7L : BST := (.N 73746 194355072 (.N 12544 82296576 (.N 4864 18099042048 (.N 4129 90914688 (.N 512 545356224 (.N 256 47830656 (.N 48 219709440 (.N 32 73236480 (.L 16 18309120) .E) (.N 80 439418880 (.L 64 439418880) .E)) (.N 304 2210711040 (.N 288 810140160 (.L 272 220844160) .E) (.N 336 3542584320 (.L 320 3982003200) .E))) (.N 4096 8688432 (.N 560 18138850560 (.N 544 7520090880 (.L 528 2285092800) .E) (.N 592 21228526080 (.L 576 28313694720) .E)) (.N 4113 45457344 (.N 4112 34753728 (.L 4097 15152448) .E) (.L 4128 104261184)))) (.N 4401 738531072 (.N 4368 491927616 (.N 4160 208522368 (.N 4145 90914688 (.L 4144 208522368) .E) (.N 4353 168545856 (.L 4352 131670336) .E)) (.N 4385 829445760 (.N 4384 1371521664 (.L 4369 460180224) .E) (.L 4400 2534520960))) (.N 4640 14436014976 (.N 4609 1569632832 (.N 4608 1677552000 (.L 4416 2325998592) .E) (.N 4625 3788538048 (.L 4624 5726352768) .E)) (.N 4657 4441122432 (.N 4656 23802988032 (.L 4641 5918184576) .E) (.L 4672 19150990848))))) (.N 8704 2505118080 (.N 8225 40991040 (.N 8193 20495520 (.N 4912 173277605376 (.N 4896 122343284736 (.L 4880 55217109888) .E) (.N 8192 8562816 (.L 4928 115824632832) .E)) (.N 8209 40991040 (.N 8208 25688448 (.L 8194 16665984) .E) (.N 8224 51376896 (.L 8210 16665984) .E))) (.N 8465 507555648 (.N 8449 274273344 (.N 8448 166474560 (.L 8240 51376896) .E) (.N 8464 473735232 (.L 8450 154713600) .E)) (.N 8481 466564608 (.N 8480 896093568 (.L 8466 138047616) .E) (.L 8496 844716672)))) (.N 8976 71553055104 (.N 8736 11343580416 (.N 8720 6567883776 (.N 8706 1113553152 (.L 8705 2914085952) .E) (.N 8722 837457920 (.L 8721 4813060608) .E)) (.N 8960 30418902144 (.N 8752 9654147072 (.L 8737 3879931392) .E) (.L 8961 24820210944))) (.N 12289 9081216 (.N 8993 23561445888 (.N 8992 109075368960 (.L 8977 35201240064) .E) (.N 12288 2632320 (.L 9008 80112927744) .E)) (.N 12305 9081216 (.N 12304 5264640 (.L 12290 6141312) .E) (.L 12320 5264640)))))) (.N 66064 38266685376 (.N 65537 97699968 (.N 13056 23638442112 (.N 12800 1628555328 (.N 12560 159328512 (.N 12546 76298112 (.L 12545 165994560) .E) (.N 12576 154063872 (.L 12561 156913344) .E)) (.N 12816 2938453632 (.N 12802 658713600 (.L 12801 2152695168) .E) (.N 12832 2630325888 (.L 12817 1838868480) .E))) (.N 16385 576000 (.N 13072 38461523328 (.N 13058 4056666624 (.L 13057 20974588416) .E) (.N 13088 30570545664 (.L 13073 15457982976) .E)) (.N 17153 5161688064 (.N 16897 424818432 (.L 16641 22680576) .E) (.L 65536 59102016)))) (.N 65793 1014006336 (.N 65585 1799311104 (.N 65568 1043025408 (.N 65553 360494976 (.L 65552 278133216) .E) (.N 65584 2920553856 (.L 65569 990570240) .E)) (.N 65616 5007018240 (.N 65601 1617481728 (.L 65600 5424062976) .E) (.L 65792 817382208))) (.N 65841 12870567936 (.N 65824 12154867968 (.N 65809 3358438656 (.L 65808 3545437152) .E) (.N 65840 30801006720 (.L 65825 8164385280) .E)) (.N 65872 41449893120 (.N 65857 9776024064 (.L 65856 51108908544) .E) (.L 66048 9742532736))))) (.N 69906 2561202432 (.N 69664 1024981632 (.N 69633 214770624 (.N 66112 373053920256 (.N 66096 261438856704 (.L 66080 117304300032) .E) (.N 69632 93977952 (.L 66128 251852152320) .E)) (.N 69649 603320832 (.N 69648 358786176 (.L 69634 194216832) .E) (.L 69650 355101696))) (.N 69888 1525692576 (.N 69680 1947209472 (.N 69666 321769728 (.L 69665 1124659584) .E) (.N 69696 1844455680 (.L 69681 1042677504) .E)) (.N 69904 5411035008 (.N 69890 1612865664 (.L 69889 2523054528) .E) (.L 69905 6417296064)))) (.N 70176 155680367616 (.N 69952 21248020224 (.N 69922 1963337472 (.N 69921 10694821248 (.L 69920 14260652928) .E) (.N 69937 8719014528 (.L 69936 24781909248) .E)) (.N 70160 65779147008 (.N 70145 24464126208 (.L 70144 20402863296) .E) (.L 70161 54729614592))) (.N 73729 200452032 (.N 70193 53245573632 (.N 70192 239109755904 (.L 70177 78443465472) .E) (.N 73728 62899200 (.L 70208 177305421312) .E)) (.N 73744 183432960 (.N 73731 50865408 (.L 73730 206637696) .E) (.L 73745 382741632))))))) (.N 139297 2563284096 (.N 131137 18795969792 (.N 77825 62588160 (.N 74017 4299005952 (.N 73986 2013073920 (.N 73776 345807360 (.N 73761 364579200 (.L 73760 356336640) .E) (.N 73985 2846071296 (.L 73984 1333083072) .E)) (.N 74001 4977411840 (.N 74000 3651223104 (.L 73987 322744320) .E) (.N 74016 6627452544 (.L 74002 1666122624) .E))) (.N 74257 48593415168 (.N 74241 31426814592 (.N 74240 21225260544 (.L 74032 5973517440) .E) (.N 74256 53116224768 (.L 74242 14946997248) .E)) (.N 74273 36317666304 (.N 74272 87100637184 (.L 74258 10297324800) .E) (.L 74288 69892950528)))) (.N 131074 1429718400 (.N 78337 16556450688 (.N 78081 1226675520 (.N 77841 61436160 (.L 77826 56056320) .E) (.N 78097 1119878208 (.L 78082 726174720) .E)) (.N 131072 719337984 (.N 78353 13467057408 (.L 78338 6399461376) .E) (.L 131073 1560265824))) (.N 131106 5604168960 (.N 131090 3512287872 (.N 131089 5381980800 (.L 131088 3220778112) .E) (.N 131105 13732659072 (.L 131104 11447967744) .E)) (.N 131122 4317090048 (.N 131121 22966679808 (.L 131120 30243976704) .E) (.L 131136 52699115520))))) (.N 135201 10924282368 (.N 131393 115259134464 (.N 131360 139449976320 (.N 131329 16930250304 (.N 131328 10491813888 (.L 131152 45321292800) .E) (.N 131345 52246802304 (.L 131344 43135521024) .E)) (.N 131377 168931162368 (.N 131376 331063340544 (.L 131361 117338563584) .E) (.L 131392 510299928576))) (.N 135184 2868950400 (.N 135169 2343144192 (.N 135168 780136800 (.L 131408 379986554880) .E) (.N 135171 1000450944 (.L 135170 2687177088) .E)) (.N 135187 796989312 (.N 135186 4547803392 (.L 135185 6227624448) .E) (.L 135200 7873119360)))) (.N 135456 115087850496 (.N 135425 28839121152 (.N 135217 9465965568 (.N 135216 14320892160 (.L 135202 3770383104) .E) (.N 135424 13514142528 (.L 135232 12937662720) .E)) (.N 135441 68905453824 (.N 135440 45855287424 (.L 135426 23213945088) .E) (.L 135442 33827791104))) (.N 139265 1529690688 (.N 135472 189344998656 (.N 135458 23392917504 (.L 135457 106976977920) .E) (.N 135488 152513266176 (.L 135473 80314988544) .E)) (.N 139281 2809028736 (.N 139267 616954752 (.L 139266 2001929472) .E) (.L 139282 1777704192)))))) (.N 1048641 6107931648 (.N 196688 323257996800 (.N 196624 28523707200 (.N 139553 30987657216 (.N 139523 4000631040 (.N 139522 20205821952 (.L 139521 22873092480) .E) (.N 139538 15523418880 (.L 139537 38030454144) .E)) (.N 196608 6640905600 (.N 143618 5313081600 (.L 143362 398290176) .E) (.N 196610 22114156032 (.L 196609 18866312640) .E))) (.N 196656 243404663040 (.N 196640 96881126400 (.N 196626 50219405568 (.L 196625 61406385408) .E) (.N 196642 73151990784 (.L 196641 146853409536) .E)) (.N 196672 400883973120 (.N 196658 50529692160 (.L 196657 228161124864) .E) (.L 196673 171365331456)))) (.N 204803 5722244352 (.N 200723 9421049088 (.N 200707 13122777600 (.N 200706 28587257856 (.L 200705 19693229184) .E) (.N 200722 45162938880 (.L 200721 49901543424) .E)) (.N 200753 67569209856 (.N 200738 34496713728 (.L 200737 82948914432) .E) (.L 204802 15103514880))) (.N 1048608 1735529184 (.N 1048577 119967936 (.N 1048576 76972416 (.L 204818 12713773824) .E) (.N 1048593 502139712 (.L 1048592 402732480) .E)) (.N 1048625 3953621376 (.N 1048624 5899091328 (.L 1048609 1648063872) .E) (.L 1048640 14776720128))))) (.N 1049168 974580480000 (.N 1048881 26155689984 (.N 1048848 4813883904 (.N 1048672 19122359040 (.N 1048657 4490449920 (.L 1048656 24129377280) .E) (.N 1048833 1191449280 (.L 1048832 1005666432) .E)) (.N 1048865 12757898880 (.N 1048864 18788453184 (.L 1048849 4441100352) .E) (.L 1048880 57099853440))) (.N 1049088 11471550720 (.N 1048912 176205381120 (.N 1048897 33332880384 (.L 1048896 125721833472) .E) (.N 1048928 115633128960 (.L 1048913 19066406400) .E)) (.N 1049136 454301701632 (.N 1049120 171451427136 (.L 1049104 49459003776) .E) (.L 1049152 850022581248)))) (.N 1052720 6838839936 (.N 1052689 1242865344 (.N 1052673 364408992 (.N 1052672 167798592 (.L 1049184 491462069760) .E) (.N 1052688 745015008 (.L 1052674 331570944) .E)) (.N 1052705 3125275200 (.N 1052704 2621273856 (.L 1052690 800496000) .E) (.L 1052706 1245890304))) (.N 1052928 2457024576 (.N 1052736 11730470400 (.N 1052722 924120576 (.L 1052721 5125890816) .E) (.N 1052752 9886014720 (.L 1052737 4083213312) .E)) (.N 1052944 10014415296 (.N 1052930 2576173824 (.L 1052929 3962318976) .E) (.L 1052945 12083356032))))))))
def bst7R : BST := (.N 1179681 299648074752 (.N 1114145 25544058240 (.N 1057058 4952828160 (.N 1056770 604767168 (.N 1053200 112198080192 (.N 1052978 3935768832 (.N 1052962 6823226880 (.N 1052961 26707496832 (.L 1052960 32025352320) .E) (.N 1052977 37594281600 (.L 1052976 74976564096) .E)) (.N 1053008 82306713600 (.N 1052993 24792053760 (.L 1052992 113440748544) .E) (.N 1053185 36251169792 (.L 1053184 30525954816) .E))) (.N 1053248 836516570112 (.N 1053217 180976914432 (.N 1053216 318962469120 (.L 1053201 96373840896) .E) (.N 1053233 208321800192 (.L 1053232 651253911552) .E)) (.N 1056768 176272128 (.N 1053264 494597721600 (.L 1053249 105492119040) .E) (.L 1056769 532492992)))) (.N 1056832 2784125952 (.N 1056800 1743134976 (.N 1056785 1397026944 (.N 1056784 642189312 (.L 1056771 217900800) .E) (.N 1056787 167035392 (.L 1056786 1002896640) .E)) (.N 1056816 3129933312 (.N 1056802 808541568 (.L 1056801 2411312256) .E) (.L 1056817 2046733056))) (.N 1057041 15468249024 (.N 1057026 5221731456 (.N 1057025 6570449088 (.L 1057024 3076409472) .E) (.N 1057040 10330365504 (.L 1057027 1206984960) .E)) (.N 1057056 25596738432 (.N 1057043 717205248 (.L 1057042 7427492352) .E) (.L 1057057 23547773952))))) (.N 1061121 5001886656 (.N 1057313 174539787264 (.N 1057282 35565285888 (.N 1057088 32678447616 (.N 1057073 17202034944 (.L 1057072 41436091008) .E) (.N 1057281 65825895936 (.L 1057280 43182763392) .E)) (.N 1057298 41328589824 (.N 1057297 135114375168 (.L 1057296 130845062016) .E) (.L 1057312 288225484416))) (.N 1060866 431885952 (.N 1057329 103818051072 (.N 1057328 406478149632 (.L 1057314 21125608704) .E) (.N 1060865 333529344 (.L 1057344 271228303872) .E)) (.N 1060882 375829632 (.N 1060881 604470528 (.L 1060867 125276544) .E) (.L 1060897 543034368)))) (.N 1061409 54624367872 (.N 1061377 57006279936 (.N 1061137 8172627264 (.N 1061123 797029632 (.L 1061122 4337722368) .E) (.N 1061153 6509714688 (.L 1061138 3235718016) .E)) (.N 1061393 81110854656 (.N 1061379 3431061504 (.L 1061378 32607691776) .E) (.L 1061394 19736794368))) (.N 1114114 1898387712 (.N 1065474 9078013440 (.N 1065218 1034767872 (.L 1064962 78091776) .E) (.N 1114113 2128405248 (.L 1114112 1033373952) .E)) (.N 1114130 5500690560 (.N 1114129 8352942432 (.L 1114128 5145308544) .E) (.L 1114144 21015734592)))))) (.N 1118480 92266714464 (.N 1114464 1058207846400 (.N 1114369 21940903296 (.N 1114177 80079469056 (.N 1114161 56648965248 (.N 1114160 67372422912 (.L 1114146 11388791808) .E) (.N 1114176 158195612160 (.L 1114162 14681634048) .E)) (.N 1114193 53117072640 (.N 1114192 240231168000 (.L 1114178 8516302848) .E) (.N 1114368 14090949600 (.L 1114208 175137845760) .E))) (.N 1114417 384684989184 (.N 1114400 235792543872 (.N 1114385 76496685792 (.L 1114384 63994526016) .E) (.N 1114416 672297071616 (.L 1114401 204029170560) .E)) (.N 1114448 1777945674240 (.N 1114433 445170783744 (.L 1114432 1377679133952) .E) (.L 1114449 227210469120)))) (.N 1118242 16391487744 (.N 1118225 14145007872 (.N 1118210 5123084544 (.N 1118209 4388284512 (.L 1118208 1538123328) .E) (.N 1118224 6557935584 (.L 1118211 2108322432) .E)) (.N 1118240 22078413312 (.N 1118227 2780392320 (.L 1118226 11472542208) .E) (.L 1118241 33413345280))) (.N 1118273 37520352000 (.N 1118257 51079783680 (.N 1118256 54875850624 (.L 1118243 1649332224) .E) (.N 1118272 89170942464 (.L 1118258 11004021504) .E)) (.N 1118465 49526149440 (.N 1118464 23698322304 (.L 1118288 70665027840) .E) (.L 1118466 41151840768))))) (.N 1122561 57235018560 (.N 1118544 590596888320 (.N 1118512 620260100352 (.N 1118496 280472426112 (.N 1118482 78325572096 (.L 1118481 141979570560) .E) (.N 1118498 91576880640 (.L 1118497 292683414528) .E)) (.N 1118528 879132077568 (.N 1118514 47274285312 (.L 1118513 380214519552) .E) (.L 1118529 227975109120))) (.N 1122322 10012197888 (.N 1122307 2891814912 (.N 1122306 6438949632 (.L 1122305 4454430912) .E) (.N 1122321 11166543360 (.L 1122308 229948416) .E)) (.N 1122338 7482834432 (.N 1122337 18315116928 (.L 1122323 2024307072) .E) (.L 1122353 14665764096)))) (.N 1126418 2710039680 (.N 1122593 182632467456 (.N 1122577 127661646528 (.N 1122563 16414140672 (.L 1122562 57190634496) .E) (.N 1122579 8795143296 (.L 1122578 75487804416) .E)) (.N 1126402 3264513408 (.N 1122609 123959616768 (.L 1122594 46010115072) .E) (.L 1126403 1195544448))) (.N 1179650 32571445824 (.N 1126674 23561953920 (.N 1126659 7709250816 (.L 1126658 33654610944) .E) (.N 1179649 28165614720 (.L 1179648 10413072384) .E)) (.N 1179666 87679289088 (.N 1179665 104408622912 (.L 1179664 49685035392) .E) (.L 1179680 193669727424))))))) (.N 2105363 8111031552 (.N 2097408 16698158208 (.N 1187842 52594565760 (.N 1183746 59782565376 (.N 1179713 804394607616 (.N 1179697 618437433600 (.N 1179696 589484130048 (.L 1179682 166928292864) .E) (.N 1179712 1305544324608 (.L 1179698 195138643968) .E)) (.N 1179729 482947868160 (.N 1179728 1853520906240 (.L 1179714 100592865792) .E) (.N 1183745 40174731648 (.L 1179744 1247602798080) .E))) (.N 1183778 164797549056 (.N 1183762 125004639744 (.N 1183761 123187973760 (.L 1183747 30906683136) .E) (.N 1183777 274996204416 (.L 1183763 37123329024) .E)) (.N 1183794 100369497600 (.N 1183793 393783026688 (.L 1183779 19605051648) .E) (.L 1183809 267550760448)))) (.N 2097184 31241584704 (.N 1191939 8615310336 (.N 1187858 77027563008 (.N 1187844 2839574016 (.L 1187843 29122633728) .E) (.N 1187874 53473630464 (.L 1187859 18618211584) .E)) (.N 2097168 6922033632 (.N 2097153 2514968064 (.L 2097152 1284111648) .E) (.L 2097169 10832997888))) (.N 2097232 649491690240 (.N 2097201 98748301824 (.N 2097200 114176454336 (.L 2097185 37459104576) .E) (.N 2097217 182946974976 (.L 2097216 321960971520) .E)) (.N 2097249 99500866560 (.N 2097248 818521044480 (.L 2097233 205735011840) .E) (.L 2097264 468245352960))))) (.N 2101314 21018756096 (.N 2101264 11520418752 (.N 2097504 4534489313280 (.N 2097456 1071580512960 (.N 2097440 331468411008 (.L 2097424 81783174624) .E) (.N 2097488 4454450853120 (.L 2097472 2619766937088) .E)) (.N 2101249 6610092192 (.N 2101248 2432777568 (.L 2097520 1949828267520) .E) (.L 2101250 7632373248))) (.N 2101296 133788063744 (.N 2101280 44486222592 (.N 2101266 20283323904 (.L 2101265 24273891936) .E) (.N 2101282 37904887296 (.L 2101281 68805552000) .E)) (.N 2101312 291612489984 (.N 2101298 43026799104 (.L 2101297 139589965440) .E) (.L 2101313 177020363520)))) (.N 2101553 960399476352 (.N 2101520 149083264320 (.N 2101344 263553039360 (.N 2101329 101979659520 (.L 2101328 404883095040) .E) (.N 2101505 70392744000 (.L 2101504 34666721280) .E)) (.N 2101537 561785423616 (.N 2101536 516396670080 (.L 2101521 228637529184) .E) (.L 2101552 1370853764352))) (.N 2105345 9176677824 (.N 2101584 2997709954560 (.N 2101569 983349550080 (.L 2101568 2580428602368) .E) (.N 2101600 1552963138560 (.L 2101585 425419672320) .E)) (.N 2105361 27797849472 (.N 2105347 6947330688 (.L 2105346 13633057152) .E) (.L 2105362 28021272192)))))) (.N 2166786 96969184704 (.N 2109699 35462665728 (.N 2105634 201196376064 (.N 2105409 56159161344 (.N 2105379 4062417408 (.N 2105378 36018148608 (.L 2105377 61060461696) .E) (.N 2105394 21052479744 (.L 2105393 85490689536) .E)) (.N 2105617 286694045184 (.N 2105602 112165869312 (.L 2105601 107240482944) .E) (.N 2105633 543698380800 (.L 2105618 194095066752) .E))) (.N 2109444 559291392 (.N 2105665 332562742272 (.N 2105650 88123666176 (.L 2105649 636641137152) .E) (.N 2109443 6228109440 (.L 2109442 11508887808) .E)) (.N 2109474 11068669440 (.N 2109459 3837020544 (.L 2109458 16488748800) .E) (.L 2109698 104130800640)))) (.N 2162721 478412481984 (.N 2162688 13988353536 (.N 2109730 66271053312 (.N 2109715 16207143552 (.L 2109714 124463630592) .E) (.N 2113795 10561674240 (.L 2113539 1677874176) .E)) (.N 2162705 147155502336 (.N 2162704 72226774848 (.L 2162689 36117819360) .E) (.L 2162720 310949740800))) (.N 2162769 2065516508160 (.N 2162752 2867202828288 (.N 2162737 1176742674432 (.L 2162736 1078436803968) .E) (.N 2162768 5407294855680 (.L 2162753 2014173225216) .E)) (.N 2162800 3275470033920 (.N 2162785 895661452800 (.L 2162784 6297781708800) .E) (.L 2166785 65376961344))))) (.N 3145776 1631800245888 (.N 2170883 76254224256 (.N 2166834 432537919488 (.N 2166817 610756304640 (.N 2166802 241045493760 (.L 2166801 228181987776) .E) (.N 2166833 1160155581696 (.L 2166818 417084657408) .E)) (.N 2166865 714343887360 (.N 2166850 189693964800 (.L 2166849 1361763730944) .E) (.L 2170882 120063799296))) (.N 2174979 47719819008 (.N 2170914 276936357888 (.N 2170899 81806962176 (.L 2170898 231984490752) .E) (.N 2170930 147851758080 (.L 2170915 36896497920) .E)) (.N 3145744 92017414656 (.N 2174995 27133449984 (.L 2174980 5280837120) .E) (.L 3145760 427441578048)))) (.N 3149905 3332886566400 (.N 3149825 90746574912 (.N 3145824 17057579788800 (.N 3145808 11093154785280 (.L 3145792 4923690817536) .E) (.N 3145856 5395404349440 (.L 3145840 15221814451200) .E)) (.N 3149873 2396518541568 (.N 3149857 1057196863872 (.L 3149841 348348565440) .E) (.L 3149889 3709088879616))) (.N 3153986 251449712640 (.N 3153938 486286834176 (.N 3153922 211619558016 (.L 3149921 1189854904320) .E) (.N 3153970 695004986880 (.L 3153954 762907030272) .E)) (.N 3158051 48647651328 (.N 3158035 130048001280 (.L 3158019 136603729152) .E) (.L 3162116 6739365888))))))))
def bst7 : BST := .N 1052946 5315159808 bst7L bst7R
def bst8L : BST := (.N 69937 10019020608 (.N 12306 16665984 (.N 4608 458016336 (.N 608 10022952960 (.N 273 20617560 (.N 64 252832320 (.N 32 21069360 (.N 16 4213872 (.L 1 533016) (.L 17 2665080)) (.N 48 84277440 (.L 33 10660320) (.L 49 31980960))) (.N 96 505664640 (.N 80 505664640 (.L 65 63961920) (.L 81 63961920)) (.N 257 4656528 (.L 256 7891800) (.L 272 43136928)))) (.N 337 238973760 (.N 305 183448800 (.N 289 71809920 (.L 288 194615280) (.L 304 694183680)) (.N 321 302935680 (.L 320 1829718720) (.L 336 3153772800))) (.N 544 1553158080 (.N 512 79125264 (.L 352 2648108160) (.L 528 388477728)) (.N 576 10813357440 (.L 560 4824264960) (.L 592 15319169280))))) (.N 4352 43616784 (.N 4129 53694720 (.N 4112 18309120 (.N 4097 4474560 (.L 4096 3661824) (.L 4098 2166624)) (.N 4114 6499872 (.L 4113 17898240) (.L 4128 73236480))) (.N 4146 12999744 (.N 4144 219709440 (.L 4130 12999744) (.L 4145 107389440)) (.N 4161 107389440 (.L 4160 439418880) (.L 4176 439418880)))) (.N 4386 61623936 (.N 4369 147559584 (.N 4354 14603904 (.L 4353 41364456) (.L 4368 199774800)) (.N 4384 725862720 (.L 4370 37311840) (.L 4385 388984032))) (.N 4416 3476338560 (.N 4401 670578624 (.L 4400 1957878720) (.L 4402 48624192)) (.N 4432 3036919680 (.L 4417 563189184) .E))))) (.N 8466 131533056 (.N 8209 45457344 (.N 4672 21878225280 (.N 4640 6110402880 (.N 4624 1890532080 (.L 4609 330257040) (.L 4625 1025908992)) (.N 4656 14415451200 (.L 4641 2299758912) (.L 4657 3258360576))) (.N 8193 15152448 (.N 4688 15804385920 (.L 4673 2131982208) (.L 8192 8688432)) (.N 8195 2270304 (.L 8194 10503648) (.L 8208 34753728)))) (.N 8256 208522368 (.N 8225 90914688 (.N 8211 2270304 (.L 8210 21007296) (.L 8224 104261184)) (.N 8240 208522368 (.L 8226 21007296) (.L 8241 90914688))) (.N 8451 10789056 (.N 8449 150647616 (.L 8448 113361216) (.L 8450 76270176)) (.N 8465 406485504 (.L 8464 418691136) .E)))) (.N 8738 418542336 (.N 8704 1269053280 (.N 8482 110525760 (.N 8480 1151812224 (.L 8467 8518752) (.L 8481 722056320)) (.N 8497 631141632 (.L 8496 2095102080) (.L 8512 1886579712))) (.N 8721 2997570240 (.N 8706 451329984 (.L 8705 1270180416) (.L 8720 4238830848)) (.N 8736 10412868096 (.L 8722 639593856) (.L 8737 4551027840)))) (.N 9024 65032339968 (.N 8960 12179259072 (.N 8753 3288744576 (.L 8752 16635532032) (.L 8768 12862372608)) (.N 8992 76763026944 (.L 8976 36000543744) (.L 9008 103619457792))) (.N 12291 3070656 (.N 12289 20495520 (.L 12288 8562816) (.L 12290 16665984)) (.N 12305 40991040 (.L 12304 25688448) .E)))))) (.N 65553 87115200 (.N 16385 9081216 (.N 12802 845946432 (.N 12560 369474048 (.N 12544 131720832 (.N 12321 40991040 (.L 12320 51376896) (.L 12336 51376896)) (.N 12546 133706304 (.L 12545 228816000) (.L 12547 16415136))) (.N 12577 375649920 (.N 12562 117040320 (.L 12561 416640960) (.L 12576 687571200)) (.N 12800 1637430912 (.L 12592 636194304) (.L 12801 2080107648)))) (.N 13056 16798523904 (.N 12818 611865792 (.N 12816 4173344640 (.L 12803 62244288) (.L 12817 3326933376)) (.N 12833 2575633536 (.L 12832 6971546880) (.L 12848 5699158272))) (.N 13088 54836434944 (.N 13072 37875537792 (.L 13057 15369879168) (.L 13073 20758958208)) (.N 13104 37738960128 (.L 13089 13032057600) (.L 16384 2632320))))) (.N 16928 1275955200 (.N 16656 107951616 (.N 16416 5264640 (.N 16400 5264640 (.L 16386 6141312) (.L 16401 9081216)) (.N 16641 125003520 (.L 16640 56608128) (.L 16642 59632128))) (.N 16897 1286081280 (.N 16672 102686976 (.L 16657 115922304) (.L 16896 848616192)) (.N 16912 1481329152 (.L 16898 418491648) (.L 16913 1054236672)))) (.N 20737 13599360 (.N 17168 15047036928 (.N 17153 10191550464 (.L 17152 9745512192) (.L 17154 2122578432)) (.N 17184 11219171328 (.L 17169 7028840448) (.L 20481 576000))) (.N 65537 19212864 (.N 21249 1641185280 (.L 20993 180691200) (.L 65536 16417488)) (.N 65552 91181280 (.L 65538 8857872) .E))))) (.N 66112 182819635200 (.N 65808 957648240 (.N 65600 4152620160 (.N 65570 80294976 (.N 65568 419288160 (.L 65554 31098240) (.L 65569 312664320)) (.N 65585 830603520 (.L 65584 1530679680) (.L 65586 134590464))) (.N 65617 1231649280 (.N 65602 108590976 (.L 65601 1446428160) (.L 65616 7426402560)) (.N 65792 189343848 (.L 65632 6547564800) (.L 65793 173059968)))) (.N 65872 46855416960 (.N 65840 12895208640 (.N 65824 3969403440 (.L 65809 695455728) (.L 65825 2174039424)) (.N 65856 30617248320 (.L 65841 4913546688) (.L 65857 7039507968))) (.N 66064 8792619264 (.N 65888 34234012800 (.L 65873 4681480320) (.L 66048 1937324736)) (.N 66096 90961678080 (.L 66080 32243225280) .E)))) (.N 69681 1584532224 (.N 69649 324698496 (.N 69633 88750848 (.N 66144 128095188480 (.L 66128 228171985920) (.L 69632 51778368)) (.N 69635 14949792 (.L 69634 63350208) (.L 69648 241514976))) (.N 69665 883180800 (.N 69651 25358976 (.L 69650 169043328) (.L 69664 896552448)) (.N 69667 20818368 (.L 69666 296072064) (.L 69680 2481134976)))) (.N 69904 2705530032 (.N 69712 4128180480 (.N 69696 4545225216 (.L 69682 254057472) (.L 69697 1402702848)) (.N 69889 841497144 (.L 69888 634753488) (.L 69890 440855424))) (.N 69921 6523832736 (.N 69906 1000982592 (.L 69905 2739994848) (.L 69920 9088185408)) (.N 69936 22479796800 (.L 69922 1442827008) .E))))))) (.N 131409 59223173760 (.N 77842 161023104 (.N 73985 1879162560 (.N 73728 76601088 (.N 70161 19340940672 (.N 69968 28322824320 (.N 69952 36224164224 (.L 69938 967718016) (.L 69953 7354034496)) (.N 70145 6840322800 (.L 70144 6786504000) (.L 70160 25983353376))) (.N 70193 48819935232 (.N 70177 38980016064 (.L 70176 77279380992) (.L 70192 166052813184)) (.N 70209 27534377088 (.L 70208 226386233856) (.L 70224 144015840000)))) (.N 73747 46206720 (.N 73732 2719872 (.N 73730 173209536 (.L 73729 184465728) (.L 73731 52348032)) (.N 73745 512406144 (.L 73744 289278720) (.L 73746 313087104))) (.N 73776 1530164736 (.N 73761 942830208 (.L 73760 816459264) (.L 73762 279755136)) (.N 73792 1427410944 (.L 73777 860848128) (.L 73984 1039146048))))) (.N 74256 37023992064 (.N 74017 7558786944 (.N 74001 4667449536 (.N 73987 256034304 (.L 73986 1284782112) (.L 74000 3603863808)) (.N 74003 176997312 (.L 74002 1989064512) (.L 74016 9256184064))) (.N 74048 12907261440 (.N 74032 15607060992 (.L 74018 1475228736) (.L 74033 5946638976)) (.N 74241 16021956096 (.L 74240 11876645376) (.L 74242 7687472256)))) (.N 74304 86055782400 (.N 74273 47370067200 (.N 74258 9704922624 (.L 74257 34570753920) (.L 74272 84212918784)) (.N 74288 123268621824 (.L 74274 5530733568) (.L 74289 30325522176))) (.N 77827 44724096 (.N 77825 159460992 (.L 77824 45773568) (.L 77826 173305728)) (.N 77841 300759552 (.L 77840 132056064) .E))))) (.N 82434 2976390144 (.N 78338 8909213184 (.N 78096 1991554560 (.N 78080 745608960 (.N 77857 282597120 (.L 77856 253582848) (.L 77872 243053568)) (.N 78082 1411566912 (.L 78081 1830575808) (.L 78083 241437024))) (.N 78113 2595943296 (.N 78098 1131279552 (.L 78097 3110385024) (.L 78112 3513623040)) (.N 78336 9536357376 (.L 78128 3065195520) (.L 78337 16772310144)))) (.N 81921 44425728 (.N 78354 5809670784 (.N 78352 22928730624 (.L 78339 909672768) (.L 78353 24751687680)) (.N 78369 17451327744 (.L 78368 35867556864) (.L 78384 27185255424))) (.N 82178 429221376 (.N 81937 43273728 (.L 81922 43773696) (.L 82177 634917888)) (.N 82433 6583624704 (.L 82193 564445440) .E)))) (.N 131138 2092739328 (.N 131104 5681548896 (.N 131074 298583712 (.N 131072 256105872 (.L 82449 5093351424) (.L 131073 425695152)) (.N 131089 1773472368 (.L 131088 1329521760) (.L 131090 940934016))) (.N 131121 13852563264 (.N 131106 2146628736 (.L 131105 5795095488) (.L 131120 19139985792)) (.N 131136 47495417472 (.L 131122 3108969216) (.L 131137 21366997632)))) (.N 131360 54624984576 (.N 131328 3015711072 (.N 131153 15756186240 (.L 131152 76809934080) (.L 131168 60297212160)) (.N 131344 14225730720 (.L 131329 3913432320) (.L 131345 14427700656))) (.N 131392 351607027968 (.N 131376 163007210880 (.L 131361 40955727744) (.L 131377 82919289024)) (.N 131408 481507464960 (.L 131393 104395497984) .E)))))) (.N 139569 39490364160 (.N 135474 12343860864 (.N 135218 3274860672 (.N 135186 2823114816 (.N 135170 1171984320 (.N 135168 504900864 (.L 131424 307918955520) (.L 135169 1196313312)) (.N 135184 2218099968 (.L 135171 400324032) (.L 135185 4047390336))) (.N 135202 4393881216 (.N 135200 7715284992 (.L 135187 591255936) (.L 135201 10092546432)) (.N 135216 19880017920 (.L 135203 406429056) (.L 135217 16413772032)))) (.N 135441 34571279616 (.N 135424 6353682048 (.N 135233 12970379520 (.L 135232 33639376896) (.L 135248 27929733120)) (.N 135426 8299043712 (.L 135425 11533830048) (.L 135440 25393726080))) (.N 135458 21519636480 (.N 135456 79444164096 (.L 135442 16934887872) (.L 135457 74951494272)) (.N 135473 103254068736 (.L 135472 181427738112) .E)))) (.N 139312 7783188480 (.N 139268 57639168 (.N 139264 456355584 (.N 135489 66497133312 (.L 135488 266787855360) (.L 135504 187229076480)) (.N 139266 1973331648 (.L 139265 1574976384) (.L 139267 786518208))) (.N 139283 607621824 (.N 139281 4087085184 (.L 139280 1642328064) (.L 139282 3253440384)) (.N 139297 6971132160 (.L 139296 4398759936) (.L 139298 2609347968)))) (.N 139537 37563776640 (.N 139521 16324388352 (.N 139328 6810974208 (.L 139313 5840743680) (.L 139520 6429705984)) (.N 139523 3880293120 (.L 139522 14761074816) (.L 139536 21094060032))) (.N 139553 55714881024 (.N 139539 2306923200 (.L 139538 20622441600) (.L 139552 50917201920)) (.N 139568 79996723200 (.L 139554 13487975424) .E))))) (.N 196688 562910238720 (.N 196608 2727766656 (.N 143617 9981259776 (.N 143363 431917056 (.N 143361 850855680 (.L 139584 60924966912) (.L 143362 1275374592)) (.N 143378 1100279808 (.L 143377 1524008448) (.L 143393 1350913536))) (.N 143634 7595361792 (.N 143619 2302017408 (.L 143618 10412527104) (.L 143633 15898839552)) (.N 147458 210912768 (.L 143649 12290144256) (.L 147714 2054605824)))) (.N 196642 36119827584 (.N 196625 24327026208 (.N 196610 6179519520 (.L 196609 6300981216) (.L 196624 13337194752)) (.N 196640 53377373952 (.L 196626 17686172160) (.L 196641 73023762816))) (.N 196672 382373250048 (.N 196657 158516009856 (.L 196656 167217785856) (.L 196658 45876367872)) (.N 196674 26227203840 (.L 196673 218549387520) .E)))) (.N 200753 120171299328 (.N 200721 35173852416 (.N 200705 11155927680 (.N 196704 395331840000 (.L 196689 140727110400) (.L 200704 3300830208)) (.N 200707 6745923648 (.L 200706 14702148864) (.L 200720 13766017536))) (.N 200737 80999046144 (.N 200723 8772738048 (.L 200722 32266456704) (.L 200736 45210101760)) (.N 200739 5127007104 (.L 200738 45012271104) (.L 200752 109237745664)))) (.N 204804 755806464 (.N 200784 130910515200 (.N 200768 171776360448 (.L 200754 29356183296) (.L 200769 85126837248)) (.N 204802 15708010752 (.L 204801 9136576512) (.L 204803 8089580160))) (.N 204833 35465140224 (.N 204818 23763773952 (.L 204817 22304595456) (.L 204819 5498077824)) (.N 204849 27359659008 (.L 204834 17162095104) .E))))))))
def bst8R : BST := (.N 1122593 132498149760 (.N 1061122 3229226496 (.N 1053280 227614510080 (.N 1052704 1316241024 (.N 1048673 2004186240 (.N 1048609 342477360 (.N 1048577 17521896 (.N 208914 5145956352 (.L 208899 2862397440) (.L 1048576 15730704)) (.N 1048593 85918512 (.L 1048592 93697440) (.L 1048608 471003360))) (.N 1048641 2341131840 (.N 1048625 1057245120 (.L 1048624 1935728640) (.L 1048640 6212234880)) (.N 1048657 3235835520 (.L 1048656 14484084480) (.L 1048672 21541766400)))) (.N 1048928 105077260800 (.N 1048864 4333707840 (.N 1048832 177633504 (.L 1048688 14994201600) (.L 1048848 960393240)) (.N 1048896 43946184960 (.L 1048880 15763407120) (.L 1048912 86737222080))) (.N 1052674 70406064 (.N 1052672 60554928 (.L 1048944 55849046400) (.L 1052673 100755072)) (.N 1052689 415024512 (.L 1052688 311551200) (.L 1052690 218274048))))) (.N 1052960 12688705824 (.N 1052738 421428096 (.N 1052721 3123017856 (.N 1052706 485778816 (.L 1052705 1335399552) (.L 1052720 4368411648)) (.N 1052736 10624099968 (.L 1052722 675485568) (.L 1052737 4661503488))) (.N 1052928 714733344 (.N 1052753 3258800640 (.L 1052752 16702974720) (.L 1052768 12574794240)) (.N 1052944 3342095376 (.L 1052929 927814272) (.L 1052945 3382549704)))) (.N 1053024 63756806400 (.N 1052992 78790781952 (.N 1052976 37298226240 (.L 1052961 9454804416) (.L 1052977 18717562656)) (.N 1053008 104654424960 (.L 1052993 22754601216) (.L 1053009 12141766080))) (.N 1053232 263684633472 (.N 1053200 31050176352 (.L 1053184 7420145184) (.L 1053216 103890116736)) (.N 1053264 499143962880 (.L 1053248 467419523328) .E))))) (.N 1057088 57037271040 (.N 1056832 7185245184 (.N 1056787 126740160 (.N 1056771 89544096 (.N 1056769 275658144 (.L 1056768 116020224) (.L 1056770 268220736)) (.N 1056785 918166848 (.L 1056784 503500032) (.L 1056786 631452672))) (.N 1056803 80533440 (.N 1056801 2242094400 (.L 1056800 1724721408) (.L 1056802 949818240)) (.N 1056817 3541358592 (.L 1056816 4357704960) (.L 1056818 670063104)))) (.N 1057042 3791086560 (.N 1057025 2664432864 (.N 1056848 5757834240 (.L 1056833 2680510464) (.L 1057024 1467103104)) (.N 1057040 5792869440 (.L 1057026 1902440448) (.L 1057041 7860402048))) (.N 1057072 39914788608 (.N 1057057 16671662208 (.L 1057056 17842892544) (.L 1057058 4643290368)) (.N 1057074 2497998528 (.L 1057073 22243178880) .E)))) (.N 1060866 431557632 (.N 1057313 98990697600 (.N 1057281 21844421376 (.N 1057104 38372175360 (.L 1057089 13616029440) (.L 1057280 15937717248)) (.N 1057297 55634925312 (.L 1057296 56226201984) (.L 1057312 152195030784))) (.N 1057345 48567389184 (.N 1057329 106124970240 (.L 1057328 292542596352) (.L 1057344 347742028800)) (.N 1060864 99671040 (.L 1057360 184941895680) (.L 1060865 348027264)))) (.N 1060897 1468482048 (.N 1060881 884620800 (.N 1060868 10295424 (.L 1060867 165552768) (.L 1060880 352910592)) (.N 1060883 120828672 (.L 1060882 689809536) (.L 1060896 926675712))) (.N 1060928 1356715008 (.N 1060912 1599768576 (.L 1060898 528786432) (.L 1060913 1185884928)) (.N 1061121 3622472064 (.L 1061120 1420402176) .E)))))) (.N 1114400 64757288160 (.N 1065218 2102639616 (.N 1061393 59942251008 (.N 1061154 2697010560 (.N 1061138 4357076544 (.N 1061136 4583089152 (.L 1061123 813421440) (.L 1061137 8152219584)) (.N 1061152 10831037184 (.L 1061139 451155744) (.L 1061153 11725572096))) (.N 1061376 16630956288 (.N 1061169 7943743872 (.L 1061168 16548682752) (.L 1061184 12126772224)) (.N 1061378 19213892352 (.L 1061377 31006333440) (.L 1061392 47821289472)))) (.N 1064961 174068352 (.N 1061410 9600726528 (.N 1061408 98873063424 (.L 1061394 20804418432) (.L 1061409 71681670144)) (.N 1061425 38342854656 (.L 1061424 128781204480) (.L 1061440 77342404608))) (.N 1064978 214806528 (.N 1064963 80552448 (.L 1064962 258580224) (.L 1064977 303710976)) (.N 1065217 2057874048 (.L 1064993 260437248) .E)))) (.N 1114128 1486068240 (.N 1065489 24874536960 (.N 1065249 2352236544 (.N 1065233 3177119232 (.L 1065219 418348800) (.L 1065234 1458611712)) (.N 1065474 12961327104 (.L 1065473 18906200064) (.L 1065475 1473997824))) (.N 1069314 331107840 (.N 1065505 15076712448 (.L 1065490 7067713536) (.L 1069058 34318080)) (.N 1114112 266183424 (.L 1069570 2186311680) (.L 1114113 427189032)))) (.N 1114192 165684700800 (.N 1114160 26504895456 (.N 1114144 6963785280 (.L 1114129 1935928896) (.L 1114145 7076123088)) (.N 1114176 78142772736 (.L 1114161 19838597760) (.L 1114177 39417194304))) (.N 1114224 135706717440 (.N 1114208 221153518080 (.L 1114193 48144384000) (.L 1114209 25870596480)) (.N 1114384 15438499152 (.L 1114368 3052820736) .E))))) (.N 1118513 212745155328 (.N 1118257 35719762752 (.N 1118210 1450134000 (.N 1114464 1058504544000 (.N 1114432 553370160384 (.L 1114416 217279149120) (.L 1114448 985237188480)) (.N 1118208 639740736 (.L 1114480 487365258240) (.L 1118209 1481987088))) (.N 1118240 12282415488 (.N 1118225 5662305840 (.L 1118224 3101503104) (.L 1118226 4092110208)) (.N 1118242 8190310464 (.L 1118241 16765499328) (.L 1118256 37964934144)))) (.N 1118464 7687318464 (.N 1118274 5472116352 (.N 1118272 85299374592 (.L 1118258 10087103232) (.L 1118273 47943036288)) (.N 1118289 29611635840 (.L 1118288 122588881920) (.L 1118304 83143480320))) (.N 1118496 119410716672 (.N 1118480 33734519424 (.L 1118465 13803875088) (.L 1118481 46494373824)) (.N 1118512 324547983360 (.L 1118497 118919912256) .E)))) (.N 1122338 9801897984 (.N 1122306 3351308544 (.N 1118545 106466019840 (.N 1118529 229806847872 (.L 1118528 627087260160) (.L 1118544 750723240960)) (.N 1122304 749403648 (.L 1118560 403606333440) (.L 1122305 2551904064))) (.N 1122322 7217478720 (.N 1122320 3091320576 (.L 1122307 1513960416) (.L 1122321 7936585344)) (.N 1122336 10017133056 (.L 1122323 1910297088) (.L 1122337 17953429248)))) (.N 1122560 9727872768 (.N 1122354 6134977152 (.N 1122352 23799287808 (.L 1122339 1061017920) (.L 1122353 25998762240)) (.N 1122369 17786248704 (.L 1122368 36615849984) (.L 1122384 27091445760))) (.N 1122577 68106598272 (.N 1122562 23855821056 (.L 1122561 24903129024) (.L 1122576 36277532928)) (.N 1122592 104832760320 (.L 1122578 43130456640) .E))))))) (.N 2105392 49121372160 (.N 1183824 613229322240 (.N 1130770 6721864704 (.N 1126434 3536158464 (.N 1126401 1998934272 (.N 1122610 22105446912 (.N 1122608 218119716864 (.L 1122594 47122420608) (.L 1122609 159831512064)) (.N 1122625 86667411456 (.L 1122624 286529495040) (.L 1122640 174259537920))) (.N 1126417 4797810432 (.N 1126403 1721843136 (.L 1126402 3429293184) (.L 1126404 148998528)) (.N 1126419 1128821184 (.L 1126418 5066051328) (.L 1126433 7464190464)))) (.N 1126689 58808747520 (.N 1126659 8357898816 (.N 1126657 21052608768 (.L 1126449 5592402432) (.L 1126658 25552611072)) (.N 1126674 31421364480 (.L 1126673 44263008000) (.L 1126675 4090362624))) (.N 1130499 557798400 (.N 1126705 36221727744 (.L 1126690 17372620800) (.L 1130498 1298672640)) (.N 1130754 10457809920 (.L 1130514 1019123712) (.L 1130755 2838011904))))) (.N 1183744 4493021184 (.N 1179697 249335095680 (.N 1179665 28866292704 (.N 1179649 6849203712 (.L 1179648 3045366144) (.L 1179664 16030833408)) (.N 1179681 97355213952 (.L 1179680 70441793280) (.L 1179696 249701930496))) (.N 1179729 482898919680 (.N 1179713 446610226176 (.L 1179712 679730199552) (.L 1179728 1315619850240)) (.N 1179745 223725265920 (.L 1179744 1577973934080) (.L 1179760 850068172800)))) (.N 1183778 92782408320 (.N 1183761 53055379584 (.N 1183746 19853410752 (.L 1183745 14883784704) (.L 1183760 20659682304)) (.N 1183776 77167111680 (.L 1183762 51306259968) (.L 1183777 145301324544))) (.N 1183808 465734541312 (.N 1183793 283091210496 (.L 1183792 223389812736) (.L 1183794 101344953600)) (.N 1183810 47448861696 (.L 1183809 342016072704) .E))))) (.N 2101249 1625546208 (.N 1191939 12241539072 (.N 1187859 19273410432 (.N 1187842 28794772224 (.N 1183840 373953024000 (.L 1183825 185744240640) (.L 1187841 15867244800)) (.N 1187857 46336665600 (.L 1187843 17125181568) (.L 1187858 56959133184))) (.N 1187889 129706417152 (.N 1187874 69890287104 (.L 1187873 97514159616) (.L 1187875 9260047872)) (.N 1187905 79977148416 (.L 1187890 38583558144) (.L 1191938 18359603712)))) (.N 2097200 31541365440 (.N 1191970 15890632704 (.N 1191954 25113083904 (.L 1191940 1351904256) (.L 1191955 7147948032)) (.N 2097168 1507184640 (.L 1196035 2496780288) (.L 2097184 7578156000))) (.N 2097264 469969758720 (.N 2097232 262502599680 (.L 2097216 104697036288) (.L 2097248 456138397440)) (.N 2101248 720283392 (.L 2097280 198556323840) .E)))) (.N 2101536 153077637888 (.N 2101313 99430322688 (.N 2101281 22621903680 (.N 2101265 6789303072 (.L 2101264 3762502272) (.L 2101280 16372007424)) (.N 2101297 56956616064 (.L 2101296 57295206144) (.L 2101312 153250956288))) (.N 2101345 43751301120 (.N 2101329 102974572800 (.L 2101328 289154119680) (.L 2101344 333130475520)) (.N 2101504 8374798080 (.L 2101360 166843514880) (.L 2101520 39486447360)))) (.N 2105346 4591293120 (.N 2101600 1527201423360 (.N 2101568 1074739276800 (.L 2101552 469271549952) (.L 2101584 1680889190400)) (.N 2105344 1032186240 (.L 2101616 553145241600) (.L 2105345 3444607872))) (.N 2105376 17288909568 (.N 2105361 12119231232 (.L 2105360 4694310144) (.L 2105362 11662555392)) (.N 2105378 20552708736 (.L 2105377 32603754240) .E)))))) (.N 2162800 3199219752960 (.N 2109489 26410447872 (.N 2105649 360608592384 (.N 2105440 72116490240 (.N 2105409 71811283968 (.N 2105394 21501621504 (.L 2105393 61904404224) (.L 2105408 99765540864)) (.N 2105424 126299381760 (.L 2105410 9231667200) (.L 2105425 36238786560))) (.N 2105617 99496679040 (.N 2105601 32284433664 (.L 2105600 12670648704) (.L 2105616 51873836544)) (.N 2105633 229169765376 (.L 2105632 169525207296) (.L 2105648 419313936384)))) (.N 2109443 3740321664 (.N 2105681 120169267200 (.N 2105665 329742876672 (.L 2105664 721936834560) (.L 2105680 744515297280)) (.N 2109441 3521553408 (.L 2105696 323879731200) (.L 2109442 6393998592))) (.N 2109473 20669414400 (.N 2109458 12323409408 (.L 2109457 10088345088) (.L 2109459 4036957056)) (.N 2109475 1779314688 (.L 2109474 14514716160) .E)))) (.N 2113555 1337720832 (.N 2109730 66876751872 (.N 2109698 45181910016 (.N 2109505 15225643008 (.L 2109490 7442399232) (.L 2109697 34657262208)) (.N 2109714 72117098496 (.L 2109713 86435486208) (.L 2109729 150111028224))) (.N 2113538 3787186176 (.N 2109746 24689111040 (.L 2109745 156194113536) (.L 2109761 68525015040)) (.N 2113540 240703488 (.L 2113539 2453317632) (.L 2113554 4977027072)))) (.N 2117891 1874534400 (.N 2113810 29677879296 (.N 2113794 27785263104 (.L 2113570 2938779648) (.L 2113795 11456225280)) (.N 2113826 13295370240 (.L 2113811 4442480640) (.L 2117635 401172480))) (.N 2162752 976512430080 (.N 2162720 81954823680 (.L 2162704 17363070720) (.L 2162736 318101340672)) (.N 2162784 3510714286080 (.L 2162768 2240087408640) .E))))) (.N 2174995 27545038848 (.N 2166896 698819788800 (.N 2166832 358422948864 (.N 2166800 26695830528 (.N 2166784 5392320768 (.L 2162816 1165396377600) (.L 2166785 17459563392)) (.N 2166816 109466998272 (.L 2166801 68100595200) (.L 2166817 210153754368))) (.N 2166864 1535008112640 (.N 2166848 888669425664 (.L 2166833 484804859904) (.L 2166849 764423350272)) (.N 2166880 1590958817280 (.L 2166865 701191987200) (.L 2166881 257225932800)))) (.N 2170930 146496356352 (.N 2170898 98739422208 (.N 2170882 42279240960 (.L 2170881 22792227840) (.L 2170897 75183542784)) (.N 2170914 157653181440 (.L 2170913 187884149760) (.L 2170929 327285301248))) (.N 2174978 36281023488 (.N 2170946 54444441600 (.L 2170945 342336872448) (.L 2170961 151931289600)) (.N 2174994 64549490688 (.L 2174979 28467376128) .E)))) (.N 3153937 103310961408 (.N 3149856 136108171008 (.N 2179075 11442733056 (.N 2175011 10573701120 (.L 2175010 68918759424) (.L 2175026 31259934720)) (.N 2179091 5646827520 (.L 2179076 1499627520) (.L 3149840 30885094656))) (.N 3149920 3788606545920 (.N 3149888 1365971309568 (.L 3149872 488248031232) (.L 3149904 2797876961280)) (.N 3149952 707877273600 (.L 3149936 2804336640000) (.L 3153921 28614607488)))) (.N 3158050 166631233536 (.N 3154001 611463168000 (.N 3153969 600364265472 (.L 3153953 291004178688) (.L 3153985 819236892672)) (.N 3158018 57234076416 (.L 3154017 155669299200) (.L 3158034 120093235200))) (.N 3162131 23191142400 (.N 3158082 32726384640 (.L 3158066 126506188800) (.L 3162115 28759670784)) (.N 3166212 796262400 (.L 3162147 6250659840) .E))))))))
def bst8 : BST := .N 208898 6411432960 bst8L bst8R
def bst9L : BST := (.N 66097 5301371520 (.N 8210 1851776 (.N 4112 2809248 (.N 306 11948688 (.N 65 16855488 (.N 33 8427744 (.N 17 2809248 (.N 2 533016 (.L 1 702312) (.L 16 1999240)) (.N 32 7996960 (.L 18 1599048) .E)) (.N 49 16855488 (.N 48 23990880 (.L 34 3198096) .E) (.N 64 47981760 (.L 50 3198096) .E))) (.N 274 9172440 (.N 258 3590496 (.N 256 4756128 (.L 80 47981760) (.L 257 6487176)) (.N 273 23139456 (.L 272 21781400) .E)) (.N 290 15146784 (.N 289 60990624 (.L 288 79128640) .E) (.N 305 105125760 (.L 304 213395040) .E)))) (.N 577 334098432 (.N 529 160808832 (.N 512 49903008 (.N 321 88270272 (.L 320 378808320) (.L 336 330826560)) (.N 528 205952240 (.L 513 51771936) .E)) (.N 560 1569864960 (.N 545 360445248 (.L 544 665551680) .E) (.N 576 2382113280 (.L 561 510638976) .E))) (.N 832 11575180800 (.N 784 1671693360 (.N 768 457910016 (.L 592 1720460160) .E) (.N 816 9360760320 (.L 800 4690118400) .E)) (.N 4097 1662584 (.N 4096 702312 (.L 848 6413800320) .E) (.N 4099 567576 (.L 4098 1665312) .E))))) (.N 4610 71498160 (.N 4355 2697264 (.N 4144 16855488 (.N 4128 8427744 (.N 4114 3330624 (.L 4113 4987752) (.L 4115 567576)) (.N 4130 3330624 (.L 4129 9975504) .E)) (.N 4352 9146200 (.N 4160 16855488 (.L 4145 9975504) .E) (.N 4354 12085128 (.L 4353 16510976) .E))) (.N 4386 17509008 (.N 4371 2129688 (.N 4369 44545176 (.L 4368 33775552) (.L 4370 20839632)) (.N 4385 79114848 (.L 4384 92898912) .E)) (.N 4416 152086848 (.N 4401 69139344 (.L 4400 168942336) .E) (.N 4609 139132224 (.L 4608 102275392) .E)))) (.N 4881 1958117904 (.N 4656 1339822464 (.N 4640 838853568 (.N 4625 328306320 (.L 4624 341550464) (.L 4626 101317056)) (.N 4642 66299040 (.L 4641 498382944) .E)) (.N 4864 980952000 (.N 4672 1035648768 (.L 4657 360104256) .E) (.N 4880 2899156608 (.L 4865 981012288) .E))) (.N 8192 533016 (.N 4912 8342350848 (.N 4897 2421086976 (.L 4896 6180909120) .E) (.N 4928 5235404544 (.L 4913 1340774208) .E)) (.N 8195 511776 (.N 8194 1851776 (.L 8193 1665312) .E) (.N 8209 3330624 (.L 8208 1599048) .E)))))) (.N 13056 480258288 (.N 8962 456286464 (.N 8496 39514896 (.N 8451 2735856 (.N 8448 8184864 (.N 8225 3330624 (.L 8224 3198096) (.L 8240 3198096)) (.N 8450 14856256 (.L 8449 18568592) .E)) (.N 8466 13004480 (.N 8465 33806560 (.L 8464 22955544) .E) (.N 8481 30475936 (.L 8480 42712992) .E))) (.N 8722 67985088 (.N 8707 10374048 (.N 8705 168694368 (.L 8704 101644320) (.L 8706 93994048)) (.N 8721 269775616 (.L 8720 259021872) .E)) (.N 8752 353587968 (.N 8737 208823744 (.L 8736 432617760) .E) (.N 8961 1246161312 (.L 8960 1042159680) .E)))) (.N 12544 2793528 (.N 12288 130176 (.N 8992 3400973568 (.N 8977 1682995776 (.L 8976 2349413424) (.L 8978 252331200)) (.N 9008 2340209664 (.L 8993 1056524544) .E)) (.N 12304 260352 (.N 12290 511776 (.L 12289 567576) .E) (.N 12320 260352 (.L 12305 567576) .E))) (.N 12800 41840208 (.N 12560 5326704 (.N 12546 4969344 (.L 12545 7812720) .E) (.N 12576 5066352 (.L 12561 7245144) .E)) (.N 12816 73027008 (.N 12802 34874304 (.L 12801 80380080) .E) (.N 12832 62894304 (.L 12817 65889792) .E))))) (.N 65600 364537536 (.N 65539 3668328 (.N 16641 679968 (.N 13073 439302528 (.N 13058 176881536 (.L 13057 636971904) (.L 13072 741435552)) (.N 16385 28800 (.L 13088 552752640) .E)) (.N 65536 4161512 (.N 17153 82059264 (.L 16897 9034560) .E) (.N 65538 9916440 (.L 65537 9662120) .E))) (.N 65569 95994432 (.N 65554 26418696 (.N 65553 35323312 (.L 65552 19402936) .E) (.N 65568 71993248 (.L 65555 6201504) .E)) (.N 65584 199124256 (.N 65571 5066352 (.L 65570 46176144) .E) (.N 65586 39514896 (.L 65585 172037856) .E)))) (.N 65841 1087407264 (.N 65809 297974064 (.N 65793 91579832 (.N 65616 330826560 (.L 65601 152086848) (.L 65792 50966632)) (.N 65808 217137824 (.L 65794 69019272) .E)) (.N 65825 708837408 (.N 65824 729006944 (.L 65810 156468864) .E) (.N 65840 1802098752 (.L 65826 225082320) .E))) (.N 66049 744450096 (.N 65857 797041728 (.N 65856 2901775296 (.L 65842 150549408) .E) (.N 66048 544641616 (.L 65872 2266775040) .E)) (.N 66080 6196411776 (.N 66065 2103587808 (.L 66064 2084381648) .E) (.N 66096 13307330688 (.L 66081 4236475968) .E))))))) (.N 131328 392167584 (.N 73746 13004480 (.N 69907 27770544 (.N 69664 50531328 (.N 69635 8268696 (.N 69632 4743960 (.N 66113 2987079552 (.L 66112 18131465856) (.L 66128 11526618240)) (.N 69634 18941520 (.L 69633 14853848) .E)) (.N 69649 41230920 (.N 69648 17909808 (.L 69636 679968) .E) (.N 69651 7245144 (.L 69650 34179488) .E))) (.N 69889 151239608 (.N 69681 69139344 (.N 69666 30475936 (.L 69665 75800592) (.L 69680 94666464)) (.N 69888 64291512 (.L 69696 88270272) .E)) (.N 69904 222886512 (.N 69891 40487400 (.L 69890 140538816) .E) (.N 69906 217185632 (.L 69905 375350720) .E)))) (.N 70176 5203189440 (.N 70144 734404368 (.N 69936 964341792 (.N 69921 607287728 (.L 69920 572217120) (.L 69922 160700736)) (.N 69952 797041728 (.L 69937 477196512) .E)) (.N 70160 2288555808 (.N 70146 841360608 (.L 70145 1289383824) .E) (.N 70162 1060361856 (.L 70161 2780061296) .E))) (.N 73728 2251800 (.N 70192 7612459776 (.N 70178 602990208 (.L 70177 3805995904) .E) (.N 70208 5311200384 (.L 70193 2433955392) .E)) (.N 73731 4969344 (.N 73730 14028032 (.L 73729 9889656) .E) (.N 73745 18644160 (.L 73744 6495048) .E))))) (.N 77841 2129688 (.N 74032 150549408 (.N 73987 26826336 (.N 73984 36652968 (.N 73761 17509008 (.L 73760 12469392) (.L 73776 11948688)) (.N 73986 114310272 (.L 73985 113484816) .E)) (.N 74002 91367104 (.N 74001 192700032 (.L 74000 97876800) .E) (.N 74017 160700736 (.L 74016 172630800) .E))) (.N 74258 469399104 (.N 74243 101074752 (.N 74241 1039693104 (.L 74240 468619344) (.L 74242 721881920)) (.N 74257 1533225984 (.L 74256 1126424016) .E)) (.N 74288 1334644992 (.N 74273 1080044928 (.L 74272 1761532416) .E) (.N 77826 2735856 (.L 77825 2187288) .E)))) (.N 131090 306104832 (.N 131072 31180944 (.N 78337 324174816 (.N 78082 26826336 (.L 78081 31260168) (.L 78097 27770544)) (.N 78353 250564608 (.L 78338 186024384) .E)) (.N 131075 62474832 (.N 131074 127290304 (.L 131073 95906176) .E) (.N 131089 324209312 (.L 131088 136928880) .E))) (.N 131120 1226103552 (.N 131105 807704256 (.N 131104 476076288 (.L 131091 91874880) .E) (.N 131107 62894304 (.L 131106 475491712) .E)) (.N 131136 2073541248 (.N 131122 353587968 (.L 131121 1312206144) .E) (.N 131152 1720460160 (.L 131137 1035648768) .E)))))) (.N 139522 644689536 (.N 135202 208823744 (.N 131393 5311200384 (.N 131361 5998496128 (.N 131345 2769201088 (.N 131330 901965056 (.L 131329 924592208) (.L 131344 1566742992)) (.N 131360 4899349632 (.L 131346 1837635072) .E)) (.N 131377 8255635200 (.N 131376 11183076864 (.L 131362 2331035904) .E) (.N 131392 16435245312 (.L 131378 1334644992) .E))) (.N 135184 80621856 (.N 135170 158476896 (.N 135168 22407264 (.L 131408 11526618240) (.L 135169 97305696)) (.N 135172 9034560 (.L 135171 85767168) .E)) (.N 135187 65889792 (.N 135186 260841664 (.L 135185 252358464) .E) (.N 135201 430140288 (.L 135200 215885376) .E)))) (.N 135457 3436862592 (.N 135427 423759744 (.N 135424 315582480 (.N 135217 360104256 (.L 135216 381893184) (.L 135232 334098432)) (.N 135426 1186209920 (.L 135425 1008399744) .E)) (.N 135442 1654337088 (.N 135441 2318901504 (.L 135440 1035096192) .E) (.N 135456 2497896000 (.L 135443 250564608) .E))) (.N 139266 78928512 (.N 135473 2433955392 (.N 135472 3923375616 (.L 135458 1080044928) .E) (.N 139265 41783472 (.L 135488 2987079552) .E)) (.N 139282 67985088 (.N 139281 74817792 (.L 139267 34874304) .E) (.N 139521 490114944 (.L 139297 66299040) .E))))) (.N 200705 448146144 (.N 196626 2579101056 (.N 196608 161911728 (.N 139553 602990208 (.N 139537 780371424 (.L 139523 186024384) (.L 139538 469399104)) (.N 143618 101074752 (.L 143362 10374048) .E)) (.N 196611 731347200 (.N 196610 1176654144 (.L 196609 687840768) .E) (.N 196625 2167528896 (.L 196624 675115056) .E))) (.N 196656 5354875008 (.N 196641 4988435904 (.N 196640 2216729088 (.L 196627 948091392) .E) (.N 196643 552752640 (.L 196642 3593152128) .E)) (.N 196672 8418390912 (.N 196658 2340209664 (.L 196657 7396030080) .E) (.N 196688 6413800320 (.L 196673 5235404544) .E)))) (.N 1048576 4866456 (.N 200737 1738568448 (.N 200721 1093737600 (.N 200707 648548352 (.L 200706 969003072) (.L 200708 82059264)) (.N 200723 439302528 (.L 200722 1464435072) .E)) (.N 204802 314575488 (.N 200753 1340774208 (.L 200738 1056524544) .E) (.N 204818 252331200 (.L 204803 176881536) .E))) (.N 1048608 105783184 (.N 1048592 25037224 (.N 1048578 11034720 (.L 1048577 10974576) .E) (.N 1048594 34222440 (.L 1048593 45210760) .E)) (.N 1048624 351139488 (.N 1048610 76248624 (.L 1048609 145519728) .E) (.N 1048626 106321104 (.L 1048625 340564752) .E))))))))
def bst9R : BST := (.N 1122337 366653088 (.N 1057296 2350197072 (.N 1052961 1342763920 (.N 1052672 7185984 (.N 1048881 2040142320 (.N 1048833 101025216 (.N 1048657 357004800 (.N 1048642 66806208 (.L 1048641 509091648) (.L 1048656 1344050880)) (.N 1048832 57391416 (.L 1048672 1013224320) .E)) (.N 1048864 1018802192 (.N 1048849 368335488 (.L 1048848 268344640) .E) (.N 1048880 2995062336 (.L 1048865 1029848160) .E))) (.N 1049104 2492095344 (.N 1048913 1329739200 (.N 1048897 2483785728 (.L 1048896 6328794048) (.L 1048912 8411761920)) (.N 1049088 595571040 (.L 1048928 5131762560) .E)) (.N 1049152 37537360128 (.N 1049136 21167426304 (.L 1049120 8338490688) .E) (.N 1049184 18329587200 (.L 1049168 40119730560) .E)))) (.N 1052721 285654288 (.N 1052691 20095416 (.N 1052688 31185960 (.N 1052674 29371216 (.L 1052673 22209992) (.L 1052675 14182056)) (.N 1052690 69172128 (.L 1052689 73986120) .E)) (.N 1052706 104164768 (.N 1052705 180727440 (.L 1052704 106834032) .E) (.N 1052720 269970768 (.L 1052707 12850272) .E))) (.N 1052929 214543272 (.N 1052737 216514944 (.N 1052736 445275072 (.L 1052722 73688832) .E) (.N 1052928 90780336 (.L 1052752 357004800) .E)) (.N 1052945 632947360 (.N 1052944 358424208 (.L 1052930 208302560) .E) (.N 1052960 1103976288 (.L 1052946 415196736) .E))))) (.N 1056786 55951232 (.N 1053217 7972052288 (.N 1053008 2375818560 (.N 1052978 274653504 (.N 1052976 2469740976 (.L 1052962 509043072) (.L 1052977 1792585824)) (.N 1052993 1098874368 (.L 1052992 3529865088) .E)) (.N 1053200 3476892336 (.N 1053185 1758623088 (.L 1053184 985629024) .E) (.N 1053216 9411060960 (.L 1053201 4479213808) .E))) (.N 1056769 21603552 (.N 1053249 3921232896 (.N 1053233 8552937024 (.L 1053232 18090511488) (.L 1053248 21508833024)) (.N 1056768 4905216 (.L 1053264 11445995520) .E)) (.N 1056772 1715904 (.N 1056771 18394752 (.L 1056770 34989632) .E) (.N 1056785 54921000 (.L 1056784 17369064) .E)))) (.N 1057041 505702536 (.N 1056832 66806208 (.N 1056802 42946752 (.N 1056800 45612144 (.L 1056787 13425408) (.L 1056801 91197840)) (.N 1056817 73688832 (.L 1056816 78754896) .E)) (.N 1057026 261757920 (.N 1057025 224702784 (.L 1057024 69844032) .E) (.N 1057040 225354096 (.L 1057027 90380160) .E))) (.N 1057072 813760992 (.N 1057056 532573344 (.N 1057043 50128416 (.L 1057042 353254336) .E) (.N 1057058 218940480 (.L 1057057 727507200) .E)) (.N 1057280 817381152 (.N 1057088 596405376 (.L 1057073 493117632) .E) (.N 1057282 1557629504 (.L 1057281 1922702400) .E)))))) (.N 1114385 3728835008 (.N 1061409 742904064 (.N 1060882 13425408 (.N 1057329 2379497472 (.N 1057313 4445777664 (.N 1057298 1686868416 (.L 1057297 3717009024) (.L 1057312 4859020512)) (.N 1057328 6328986624 (.L 1057314 779588352) .E)) (.N 1060866 16161264 (.N 1060865 8583624 (.L 1057344 3801530880) .E) (.N 1060881 14979960 (.L 1060867 6712704) .E))) (.N 1061153 115956288 (.N 1061123 34862400 (.N 1061121 101408616 (.L 1060897 12850272) (.L 1061122 131414976)) (.N 1061138 91163232 (.L 1061137 156577104) .E)) (.N 1061379 122833152 (.N 1061378 810082944 (.L 1061377 931355136) .E) (.N 1061394 441732096 (.L 1061393 1225381248) .E)))) (.N 1114160 2343735648 (.N 1114128 191534160 (.N 1114112 39514512 (.N 1065218 16555392 (.L 1064962 1715904) (.L 1065474 109315584)) (.N 1114114 157761952 (.L 1114113 118893728) .E)) (.N 1114144 758370000 (.N 1114130 445015072 (.L 1114129 454142480) .E) (.N 1114146 890596128 (.L 1114145 1344388368) .E))) (.N 1114192 7566232320 (.N 1114176 5265161856 (.N 1114162 1097371008 (.L 1114161 2864005968) .E) (.N 1114178 596405376 (.L 1114177 3844497216) .E)) (.N 1114368 474576552 (.N 1114208 5131762560 (.L 1114193 2375818560) .E) (.N 1114384 2082196896 (.L 1114369 1107331248) .E))))) (.N 1118272 1797450048 (.N 1118211 165626784 (.N 1114448 46313677440 (.N 1114417 17059537632 (.N 1114401 9535855856 (.L 1114400 7369023072) (.L 1114416 20025054432)) (.N 1114433 18433771200 (.L 1114432 38687442624) .E)) (.N 1118208 36803808 (.N 1114464 24903659520 (.L 1114449 8549003520) .E) (.N 1118210 269581888 (.L 1118209 157765416) .E))) (.N 1118241 1109446128 (.N 1118226 580289504 (.N 1118225 490548864 (.L 1118224 151801344) .E) (.N 1118240 491845392 (.L 1118227 208696896) .E)) (.N 1118256 1168426512 (.N 1118243 115956288 (.L 1118242 787834880) .E) (.N 1118258 493117632 (.L 1118257 1606356288) .E)))) (.N 1118513 9872556480 (.N 1118481 4208382528 (.N 1118465 1539184176 (.N 1118288 1329739200 (.L 1118273 1098874368) (.L 1118464 477546192)) (.N 1118480 1780659072 (.L 1118466 1919674400) .E)) (.N 1118497 8185394880 (.N 1118496 5144986512 (.L 1118482 3469007936) .E) (.N 1118512 10703490336 (.L 1118498 3789335232) .E))) (.N 1122306 212513712 (.N 1118529 5353491456 (.N 1118528 14058633024 (.L 1118514 1778291712) .E) (.N 1122305 98222040 (.L 1118544 8549003520) .E)) (.N 1122321 235715400 (.N 1122308 16555392 (.L 1122307 139462944) .E) (.N 1122323 91163232 (.L 1122322 313776384) .E))))))) (.N 2101552 20582140608 (.N 1187858 1232433216 (.N 1179682 7429351360 (.N 1126403 34862400 (.N 1122578 1946293056 (.N 1122562 1583794464 (.N 1122353 274653504 (.L 1122338 218940480) (.L 1122561 1034220312)) (.N 1122577 2174013360 (.L 1122563 677539872) .E)) (.N 1122594 1075627008 (.N 1122593 2887848000 (.L 1122579 330627456) .E) (.N 1126402 63934272 (.L 1122609 1778291712) .E))) (.N 1179650 1591212960 (.N 1126674 330627456 (.N 1126658 514941408 (.L 1126418 50128416) (.L 1126659 177375744)) (.N 1179649 918189984 (.L 1179648 220421232) .E)) (.N 1179666 4109870144 (.N 1179665 3272047488 (.L 1179664 1013400432) .E) (.N 1179681 8958465600 (.L 1179680 3784681728) .E)))) (.N 1183761 2273166720 (.N 1179728 30062344320 (.N 1179712 22835267712 (.N 1179697 17449176384 (.L 1179696 10954616256) (.L 1179698 8114211072)) (.N 1179714 3801530880 (.L 1179713 21076897536) .E)) (.N 1183745 778550256 (.N 1179744 18329587200 (.L 1179729 11445995520) .E) (.N 1183747 1376629824 (.L 1183746 1778240064) .E))) (.N 1183793 6360621120 (.N 1183777 4782900960 (.N 1183763 1546859520 (.L 1183762 3515662272) .E) (.N 1183779 742904064 (.L 1183778 4311783936) .E)) (.N 1187842 901372896 (.N 1183809 3921232896 (.L 1183794 2379497472) .E) (.N 1187844 109315584 (.L 1187843 758063232) .E))))) (.N 2097520 34284902400 (.N 2097217 7993140096 (.N 2097169 544781696 (.N 2097152 44483112 (.N 1187874 779588352 (.L 1187859 441732096) (.L 1191939 122833152)) (.N 2097168 232352760 (.L 2097153 130428192) .E)) (.N 2097200 3538501200 (.N 2097185 1815623520 (.L 2097184 1011048240) .E) (.N 2097216 9466533504 (.L 2097201 4573717344) .E))) (.N 2097424 2437425816 (.N 2097249 3545648640 (.N 2097233 8297285760 (.L 2097232 17869276800) (.L 2097248 20606088960)) (.N 2097408 516990240 (.L 2097264 10342563840) .E)) (.N 2097472 66359425536 (.N 2097456 28969016976 (.L 2097440 9449112864) .E) (.N 2097504 94434785280 (.L 2097488 103834114560) .E)))) (.N 2101312 4900013568 (.N 2101280 848994912 (.N 2101264 230519520 (.N 2101249 212968968 (.L 2101248 50687856) (.L 2101250 369470528)) (.N 2101266 938718336 (.L 2101265 749314008) .E)) (.N 2101296 2412288864 (.N 2101282 1655576000 (.L 2101281 2016158304) .E) (.N 2101298 1735482240 (.L 2101297 3829582656) .E))) (.N 2101504 621982440 (.N 2101328 6205127040 (.N 2101314 749246976 (.L 2101313 4446452736) .E) (.N 2101344 3545648640 (.L 2101329 2248704000) .E)) (.N 2101521 6150063000 (.N 2101520 2546282736 (.L 2101505 1995549072) .E) (.N 2101537 14167328640 (.L 2101536 8321100624) .E)))))) (.N 2162768 75285158400 (.N 2105650 1534878720 (.N 2105377 1015930080 (.N 2105345 173057760 (.N 2101584 36556462080 (.N 2101568 35439427584 (.L 2101553 22301613504) (.L 2101569 20411661312)) (.N 2101600 15912806400 (.L 2101585 7455974400) .E)) (.N 2105361 495786960 (.N 2105347 303092736 (.L 2105346 396367584) .E) (.N 2105363 327259584 (.L 2105362 764075328) .E))) (.N 2105602 2800893696 (.N 2105394 462716928 (.N 2105379 144933120 (.L 2105378 900597888) (.L 2105393 1298553984)) (.N 2105601 1702640592 (.L 2105409 749246976) .E)) (.N 2105633 7375047552 (.N 2105618 4471016832 (.L 2105617 4246334784) .E) (.N 2105649 7675845120 (.L 2105634 4148849664) .E)))) (.N 2113539 20058624 (.N 2109474 144933120 (.N 2109444 20058624 (.N 2109442 186529248 (.L 2105665 3370014720) (.L 2109443 153332352)) (.N 2109459 83607552 (.L 2109458 245189952) .E)) (.N 2109714 1461583872 (.N 2109699 716014080 (.L 2109698 1368328320) .E) (.N 2109730 655395840 (.L 2109715 277655040) .E))) (.N 2162720 5369423184 (.N 2162689 1077309624 (.N 2162688 264537432 (.L 2113795 93726720) .E) (.N 2162705 4201539840 (.L 2162704 1309543848) .E)) (.N 2162737 29910657024 (.N 2162736 17579762640 (.L 2162721 12964976208) .E) (.N 2162753 47174452992 (.L 2162752 43585240320) .E))))) (.N 2174995 277655040 (.N 2166849 16796934144 (.N 2166801 3689085528 (.N 2162800 34284902400 (.N 2162784 78035374080 (.L 2162769 43302205440) (.L 2162785 15912806400)) (.N 2166786 2612227056 (.L 2166785 1118460312) .E)) (.N 2166818 9739603584 (.N 2166817 9218434752 (.L 2166802 6099692928) .E) (.N 2166834 9054443520 (.L 2166833 16057642176) .E))) (.N 2170899 1706075136 (.N 2170882 1781796096 (.N 2166865 7455974400 (.L 2166850 3370014720) .E) (.N 2170898 3169584000 (.L 2170883 1764433152) .E)) (.N 2170930 1534878720 (.N 2170915 655395840 (.L 2170914 3383921664) .E) (.N 2174980 93726720 (.L 2174979 563438592) .E)))) (.N 3149889 40211375616 (.N 3145840 137691187200 (.N 3145792 67001774400 (.N 3145760 6676080336 (.L 3145744 1514958840) (.L 3145776 23948212464)) (.N 3145824 185898654720 (.L 3145808 137251376640) .E)) (.N 3149841 5069288232 (.N 3149825 1404111528 (.L 3145856 34836480000) .E) (.N 3149873 29461434048 (.L 3149857 14279184576) .E))) (.N 3153970 6217067520 (.N 3153922 2810777760 (.N 3149921 7664025600 (.L 3149905 30031948800) .E) (.N 3153954 8184416256 (.L 3153938 5897722752) .E)) (.N 3158035 1141516800 (.N 3158019 1415916288 (.L 3153986 1612431360) .E) (.N 3162116 39813120 (.L 3158051 308551680) .E))))))))
def bst9 : BST := .N 1048640 854294208 bst9L bst9R
def bst10L : BST := (.N 139521 22338240 (.N 66097 17604000 (.N 8224 65232 (.N 4128 293760 (.N 513 897024 (.N 257 155104 (.N 33 132000 (.N 17 66000 (.N 16 101536 (.L 1 22000) .E) (.L 32 304608)) (.N 64 609216 (.N 49 132000 (.L 48 609216) .E) (.L 256 251592))) (.N 304 4210560 (.N 288 2409888 (.N 273 399312 (.L 272 904832) .E) (.L 289 666624)) (.N 320 3601344 (.L 305 534624) (.L 512 2124624)))) (.N 800 74878848 (.N 560 22072320 (.N 544 15246720 (.N 529 1892448 (.L 528 6688832) .E) (.L 545 2451648)) (.N 768 15068208 (.N 576 14869632 (.L 561 1382400) .E) (.L 784 40206336))) (.N 4098 23296 (.N 4096 48960 (.N 832 38931840 (.L 816 83540736) .E) (.L 4097 59600)) (.N 4113 119200 (.L 4112 146880) (.L 4114 23296))))) (.N 4641 2952736 (.N 4385 712704 (.N 4354 118448 (.N 4352 563680 (.N 4144 293760 (.L 4129 119200) .E) (.L 4353 475552)) (.N 4370 95152 (.N 4369 831904 (.L 4368 1544160) .E) (.L 4384 2794560))) (.N 4624 12735072 (.N 4609 3020976 (.N 4608 5274464 (.L 4400 2500800) .E) (.L 4610 437120)) (.N 4626 246816 (.L 4625 4378144) (.L 4640 19881024)))) (.N 5120 246190848 (.N 4881 16578048 (.N 4865 14856240 (.N 4864 40220928 (.L 4656 14879424) .E) (.L 4880 82457568)) (.N 4897 7719840 (.L 4896 105272064) (.L 4912 60633792))) (.N 8193 52416 (.N 5168 153861120 (.N 5152 396396288 (.L 5136 408742272) .E) (.L 8192 32616)) (.N 8208 65232 (.L 8194 17472) (.L 8209 52416)))))) (.N 13328 96215040 (.N 9216 315778176 (.N 8720 9515744 (.N 8465 463648 (.N 8450 110272 (.N 8449 516064 (.L 8448 511992) .E) (.L 8464 958752)) (.N 8705 3730816 (.N 8704 5716624 (.L 8480 893520) .E) (.L 8706 463520))) (.N 8962 1203552 (.N 8960 48519312 (.N 8736 7728704 (.L 8721 2803520) .E) (.L 8961 19866048)) (.N 8977 11455488 (.L 8976 68491392) (.L 8992 45305280)))) (.N 12560 138960 (.N 12288 4608 (.N 9233 28823040 (.N 9232 357590784 (.L 9217 74644992) .E) (.L 9248 176369664)) (.N 12544 143568 (.N 12304 4608 (.L 12289 7776) .E) (.L 12545 133920))) (.N 13057 7582464 (.N 12816 1958688 (.N 12801 1253760 (.L 12800 2236608) .E) (.L 13056 22851936)) (.N 13312 164118528 (.L 13072 16975872) (.L 13313 29509632))))) (.N 65793 2864648 (.N 65553 1038632 (.N 17408 21510144 (.N 16896 163008 (.N 16640 4608 (.L 16384 0) .E) (.L 17152 2452032)) (.N 65538 159408 (.N 65537 385944 (.L 65536 325688) .E) (.L 65552 1204832))) (.N 65584 6053952 (.N 65569 1838864 (.N 65568 3320736 (.L 65554 272224) .E) (.L 65570 225632)) (.N 65600 5466432 (.L 65585 1600464) (.L 65792 3403728)))) (.N 65841 6679872 (.N 65824 27439104 (.N 65809 6604208 (.N 65808 11282720 (.L 65794 757224) .E) (.L 65810 1005328)) (.N 65826 589392 (.L 65825 9705744) (.L 65840 43235136))) (.N 66065 32518496 (.N 66049 17256288 (.N 66048 29809424 (.L 65856 32767104) .E) (.L 66064 86123328)) (.N 66081 36869216 (.L 66080 178021632) (.L 66096 229810944))))))) (.N 78352 7589808 (.N 70416 704354016 (.N 69890 1741456 (.N 69635 29760 (.N 66352 869246208 (.N 66320 527863872 (.N 66304 216668928 (.L 66112 134517888) .E) (.L 66336 884611584)) (.N 69633 644608 (.N 69632 400536 (.L 66368 344424960) .E) (.L 69634 325664))) (.N 69665 1079552 (.N 69650 290720 (.N 69649 1184384 (.L 69648 1136376) .E) (.L 69664 2142288)) (.N 69888 4954888 (.L 69680 2011824) (.L 69889 5400952)))) (.N 70146 6640528 (.N 69920 21348816 (.N 69905 8585392 (.N 69904 12704304 (.L 69891 80712) .E) (.L 69906 1230192)) (.N 70144 48269312 (.N 69936 17549952 (.L 69921 6578544) .E) (.L 70145 35283328))) (.N 70177 27170112 (.N 70162 3253104 (.N 70161 45934240 (.L 70160 107966080) .E) (.L 70176 154203040)) (.N 70400 375096960 (.L 70192 103645728) (.L 70401 175715184))))) (.N 74242 4565184 (.N 73760 326304 (.N 73728 172368 (.N 70433 69474240 (.N 70432 809116128 (.L 70417 173895552) .E) (.L 70448 407568384)) (.N 73744 335520 (.N 73730 165408 (.L 73729 376776) .E) (.L 73745 361224))) (.N 74001 3295456 (.N 73986 1080736 (.N 73985 3924520 (.L 73984 2981160) .E) (.L 74000 5339664)) (.N 74240 34992768 (.L 74016 4735440) (.L 74241 28981760)))) (.N 74528 236792448 (.N 74497 153567168 (.N 74272 41444736 (.N 74257 19883328 (.L 74256 54832992) .E) (.L 74496 302640624)) (.N 74512 395078400 (.L 74498 11608704) (.L 74513 78752256))) (.N 78081 726408 (.N 77840 14976 (.N 77825 39744 (.L 77824 14976) .E) (.L 78080 536400)) (.N 78336 8940240 (.L 78096 512208) (.L 78337 6887232)))))) (.N 131648 891100416 (.N 131329 36730752 (.N 131090 3940832 (.N 131073 4771200 (.N 78608 65926656 (.N 78593 40882752 (.L 78592 93600144) .E) (.L 131072 3050528)) (.N 131088 10599968 (.N 131075 333024 (.L 131074 2621744) .E) (.L 131089 11735168))) (.N 131120 45939648 (.N 131105 18732800 (.N 131104 27254400 (.L 131091 213984) .E) (.L 131106 2777952)) (.N 131136 37892352 (.L 131121 14414592) (.L 131328 33469872)))) (.N 131392 225189504 (.N 131360 232308288 (.N 131345 76853280 (.N 131344 103459968 (.L 131330 12998592) .E) (.L 131346 15090528)) (.N 131376 333281664 (.N 131362 7391808 (.L 131361 100632192) .E) (.L 131377 59903424))) (.N 131616 1519718912 (.N 131600 805399936 (.N 131585 226269504 (.L 131584 301349280) .E) (.L 131601 383968640)) (.N 131632 1756062336 (.L 131617 382935936) (.L 131633 154448640))))) (.N 135457 45502944 (.N 135216 10542528 (.N 135184 6594912 (.N 135170 3312896 (.N 135169 5227264 (.L 135168 2428128) .E) (.L 135171 392544)) (.N 135200 11847744 (.N 135186 2651264 (.L 135185 8947424) .E) (.L 135201 7502528))) (.N 135440 77849280 (.N 135426 18200064 (.N 135425 45416400 (.L 135424 32122944) .E) (.L 135427 1081008)) (.N 135442 11225856 (.L 135441 66187296) (.L 135456 122492160)))) (.N 135713 181656064 (.N 135696 675136320 (.N 135681 300248448 (.N 135680 323601984 (.L 135472 93007872) .E) (.L 135682 69758976)) (.N 135698 29046528 (.L 135697 352195264) (.L 135712 885956352))) (.N 139280 1250208 (.N 139265 2054304 (.N 139264 655056 (.L 135728 534161664) .E) (.L 139266 1162176)) (.N 139296 1190304 (.L 139281 1895328) (.L 139520 12396384)))))))) (.N 1052930 2950952 (.N 262177 812030976 (.N 196913 394363008 (.N 196625 98454000 (.N 139808 158936832 (.N 139776 152083296 (.N 139537 17537280 (.N 139536 21396960 (.L 139522 7660992) .E) (.L 139552 18157824)) (.N 139792 225611712 (.N 139778 31554944 (.L 139777 165851136) .E) (.L 139793 103227648))) (.N 196609 43272528 (.N 143873 26587008 (.N 143617 2816208 (.L 143361 146880) .E) (.L 196608 20835216)) (.N 196611 4970160 (.L 196610 30220032) (.L 196624 68772096)))) (.N 196865 341306832 (.N 196642 24655104 (.N 196640 166746816 (.N 196627 2614896 (.L 196626 40562688) .E) (.L 196641 143223456)) (.N 196672 199152000 (.N 196657 98208288 (.L 196656 262407168) .E) (.L 196864 239237568))) (.N 196896 1452479040 (.N 196881 652968096 (.N 196880 695440512 (.L 196866 153081024) .E) (.L 196882 156398976)) (.N 196898 64388736 (.L 196897 765588960) (.L 196912 1907597952))))) (.N 200992 503172000 (.N 200737 39364992 (.N 200707 3585600 (.N 200705 31531392 (.N 200704 10434960 (.L 196928 1150398720) .E) (.L 200706 25084224)) (.N 200722 18111168 (.N 200721 50736960 (.L 200720 27374544) .E) (.L 200736 47247840))) (.N 200963 9758016 (.N 200961 281032128 (.N 200960 147051216 (.L 200752 40106016) .E) (.L 200962 138634944)) (.N 200977 377297856 (.L 200976 339400800) (.L 200978 74557824)))) (.N 262144 99643968 (.N 204817 7199280 (.N 204801 8080560 (.N 201008 354119040 (.L 200993 232709184) .E) (.L 204802 6046272)) (.N 205058 39333888 (.L 205057 90766224) (.L 205073 66669696))) (.N 262161 608963328 (.N 262147 51121152 (.N 262146 253112064 (.L 262145 287071488) .E) (.L 262160 315096192)) (.N 262163 22436352 (.L 262162 305550336) (.L 262176 726292224)))))) (.N 1048882 309312 (.N 1048609 3212176 (.N 266273 148262400 (.N 266241 135250560 (.N 262193 497111040 (.N 262192 1074601728 (.L 262178 160660992) .E) (.L 262208 753753600)) (.N 266257 205856640 (.N 266243 23433984 (.L 266242 139516416) .E) (.L 266258 91146240))) (.N 1048592 1673552 (.N 1048577 450720 (.N 1048576 399848 (.L 270338 22249728) .E) (.L 1048578 178808)) (.N 1048594 377016 (.L 1048593 1416936) (.L 1048608 5489376)))) (.N 1048834 818416 (.N 1048640 20240832 (.N 1048625 4585488 (.N 1048624 13147392 (.L 1048610 481808) .E) (.L 1048626 256176)) (.N 1048832 3956432 (.N 1048656 14774400 (.L 1048641 2985024) .E) (.L 1048833 3209520))) (.N 1048865 15853104 (.N 1048850 1321008 (.N 1048849 8556496 (.L 1048848 14704880) .E) (.L 1048864 42047424)) (.N 1048880 85555776 (.L 1048866 1154880) (.L 1048881 17414976))))) (.N 1049408 987033600 (.N 1049136 426237120 (.N 1049089 18714960 (.N 1048912 60094080 (.N 1048897 7750080 (.L 1048896 107635584) .E) (.L 1049088 33277584)) (.N 1049120 258456768 (.N 1049105 40490560 (.L 1049104 107168736) .E) (.L 1049121 57246976))) (.N 1049344 234505920 (.N 1049153 9690624 (.N 1049152 407392128 (.L 1049137 42794784) .E) (.L 1049168 152686080)) (.N 1049376 1234183680 (.L 1049360 634354464) (.L 1049392 1539228096)))) (.N 1052691 42696 (.N 1052675 72456 (.N 1052673 1098904 (.N 1052672 702312 (.L 1049424 184550400) .E) (.L 1052674 595008)) (.N 1052689 2652104 (.L 1052688 2408712) (.L 1052690 864352))) (.N 1052721 3040272 (.N 1052706 573632 (.N 1052705 4119824 (.L 1052704 6089760) .E) (.L 1052720 10037232)) (.N 1052928 7741576 (.L 1052736 8025408) (.L 1052929 8475024))))))) (.N 1060880 245376 (.N 1056785 1929864 (.N 1053217 83520192 (.N 1052977 12420000 (.N 1052947 51552 (.N 1052945 17372016 (.N 1052944 23602704 (.L 1052931 174960) .E) (.L 1052946 3296096)) (.N 1052962 1492272 (.N 1052961 22038816 (.L 1052960 52014048) .E) (.L 1052976 72642048))) (.N 1053200 184143136 (.N 1053185 52264464 (.N 1053184 69904464 (.L 1052992 47066688) .E) (.L 1053186 10666000)) (.N 1053202 8099280 (.L 1053201 86766032) (.L 1053216 340435232)))) (.N 1053473 201847680 (.N 1053440 515075760 (.N 1053233 31510080 (.N 1053232 381383328 (.L 1053218 1861632) .E) (.L 1053248 183604224)) (.N 1053457 313151904 (.N 1053456 1132776672 (.L 1053441 249721728) .E) (.L 1053472 1672670304))) (.N 1056769 1153320 (.N 1053504 433693440 (.N 1053489 37843200 (.L 1053488 1392074496) .E) (.L 1056768 533016)) (.N 1056771 76128 (.L 1056770 714816) (.L 1056784 1426680))))) (.N 1057296 147418800 (.N 1057041 14212288 (.N 1057024 7118832 (.N 1056801 1568640 (.N 1056800 2517840 (.L 1056786 549408) .E) (.L 1056816 2191536)) (.N 1057027 200592 (.N 1057026 3900736 (.L 1057025 10033336) .E) (.L 1057040 16948656))) (.N 1057280 72102960 (.N 1057057 9348192 (.N 1057056 26039808 (.L 1057042 2270592) .E) (.L 1057072 19112832)) (.N 1057282 14844480 (.L 1057281 66301824) (.L 1057283 246528)))) (.N 1057552 955589760 (.N 1057328 108254592 (.N 1057312 187924992 (.N 1057298 5738112 (.L 1057297 75197312) .E) (.L 1057313 36617600)) (.N 1057537 326814240 (.L 1057536 566828928) (.L 1057538 35596800))) (.N 1057584 390769920 (.N 1057568 952326144 (.N 1057554 6773760 (.L 1057553 274469376) .E) (.L 1057569 85864320)) (.N 1060865 424008 (.L 1060864 130176) (.L 1060866 228384)))))) (.N 1114161 47336160 (.N 1061649 72593280 (.N 1061377 33868800 (.N 1061122 1469376 (.N 1061120 2533176 (.N 1060896 230400 (.L 1060881 384264) .E) (.L 1061121 4584528)) (.N 1061152 3541968 (.N 1061137 3473856 (.L 1061136 4284576) .E) (.L 1061376 31447152))) (.N 1061632 276376320 (.N 1061393 20033856 (.N 1061392 45384912 (.L 1061378 5852544) .E) (.L 1061408 30711168)) (.N 1061634 13271040 (.L 1061633 173577600) (.L 1061648 322997760)))) (.N 1114128 16352408 (.N 1065729 24295680 (.N 1065217 463968 (.N 1064961 24192 (.L 1061664 164937600) .E) (.L 1065473 4352256)) (.N 1114114 3415256 (.N 1114113 6258392 (.L 1114112 4161512) .E) (.L 1114115 440208))) (.N 1114145 37154304 (.N 1114131 402480 (.N 1114130 6434008 (.L 1114129 18064560) .E) (.L 1114144 49992240)) (.N 1114147 103104 (.L 1114146 7198480) (.L 1114160 110542800))))) (.N 1114448 398110080 (.N 1114386 23318272 (.N 1114368 42643608 (.N 1114177 26841024 (.N 1114176 155071488 (.L 1114162 3273264) .E) (.L 1114192 101128320)) (.N 1114384 147912608 (.N 1114370 16217592 (.L 1114369 45849896) .E) (.L 1114385 111654224))) (.N 1114417 180376128 (.N 1114402 17755344 (.N 1114401 186211056 (.L 1114400 390992816) .E) (.L 1114416 726099264)) (.N 1114432 818561280 (.L 1114418 4105728) (.L 1114433 68791680)))) (.N 1114688 3006138624 (.N 1114656 2411277664 (.N 1114640 1091737376 (.N 1114625 272245952 (.L 1114624 365744160) .E) (.L 1114641 534876928)) (.N 1114672 3581045088 (.L 1114657 674707968) (.L 1114673 438687360))) (.N 1118210 6850400 (.N 1118208 4743960 (.N 1114704 951609600 (.L 1114689 83635200) .E) (.L 1118209 9898960)) (.N 1118212 0 (.L 1118211 1090344) (.L 1118224 15481680)))))))))
def bst10R : BST := (.N 2105890 17141760 (.N 1245184 161911728 (.N 1179649 62436304 (.N 1122307 734688 (.N 1118498 13400064 (.N 1118465 78217488 (.N 1118242 5208192 (.N 1118240 36996768 (.N 1118227 545544 (.L 1118226 8958272) .E) (.L 1118241 31518800)) (.N 1118272 42184512 (.N 1118257 20878992 (.L 1118256 57110112) .E) (.L 1118464 54803592))) (.N 1118482 34375296 (.N 1118480 157372080 (.N 1118467 2712024 (.L 1118466 34667552) .E) (.L 1118481 147006416)) (.N 1118496 323372880 (.L 1118483 684288) (.L 1118497 167882160)))) (.N 1118752 2104049088 (.N 1118721 485080368 (.N 1118528 241645824 (.N 1118513 82803840 (.L 1118512 415063872) .E) (.L 1118720 505702080)) (.N 1118737 728376176 (.N 1118736 1240256256 (.L 1118722 125859264) .E) (.L 1118738 83520000))) (.N 1118784 882201600 (.N 1118768 2116164096 (.N 1118754 16197120 (.L 1118753 618398144) .E) (.L 1118769 197899200)) (.N 1122305 6908496 (.L 1122304 2251800) (.L 1122306 5425440))))) (.N 1122818 110814976 (.N 1122563 1934784 (.N 1122337 8250816 (.N 1122322 3806496 (.N 1122321 10914672 (.L 1122320 5839992) .E) (.L 1122336 9939024)) (.N 1122561 61693896 (.N 1122560 32149368 (.L 1122352 8287920) .E) (.L 1122562 29797792))) (.N 1122593 48230016 (.N 1122578 15391552 (.N 1122577 80965824 (.L 1122576 73145376) .E) (.L 1122592 106385616)) (.N 1122816 335518272 (.L 1122608 72855936) (.L 1122817 406474368)))) (.N 1126402 1203552 (.N 1122848 761420160 (.N 1122833 417428352 (.N 1122832 645286464 (.L 1122819 2257920) .E) (.L 1122834 36771840)) (.N 1122864 395349120 (.L 1122849 177672960) (.L 1126401 1650888))) (.N 1126913 135465408 (.N 1126658 7739136 (.N 1126657 18481752 (.L 1126417 1455624) .E) (.L 1126673 13281984)) (.N 1126929 73609920 (.L 1126914 29571840) (.L 1179648 31180944)))))) (.N 1183761 136382880 (.N 1179906 213930240 (.N 1179683 1368576 (.N 1179666 75237568 (.N 1179664 116093664 (.N 1179651 7748592 (.L 1179650 44286400) .E) (.L 1179665 166876848)) (.N 1179681 313524640 (.N 1179680 333675840 (.L 1179667 6165648) .E) (.L 1179682 74079360))) (.N 1179713 176026368 (.N 1179698 28591488 (.N 1179697 357750624 (.L 1179696 686293632) .E) (.L 1179712 881739648)) (.N 1179904 329805696 (.L 1179728 513849600) (.L 1179905 464900448)))) (.N 1179968 4521839616 (.N 1179937 1561126080 (.N 1179922 274801920 (.N 1179921 1038548160 (.L 1179920 1074482880) .E) (.L 1179936 2639326848)) (.N 1179953 1327383936 (.N 1179952 4485716352 (.L 1179938 181624320) .E) (.L 1179954 35043840))) (.N 1183746 57189568 (.N 1183744 22407264 (.N 1179984 1891008000 (.L 1179969 425779200) .E) (.L 1183745 65182752)) (.N 1183748 0 (.L 1183747 11289600) (.L 1183760 70186896))))) (.N 1184034 83537280 (.N 1184001 522309312 (.N 1183778 34256000 (.N 1183776 159826176 (.N 1183763 4765248 (.L 1183762 67593152) .E) (.L 1183777 178370112)) (.N 1183808 159390720 (.N 1183793 106001856 (.L 1183792 232648416) .E) (.L 1184000 270767952))) (.N 1184018 253917312 (.N 1184016 737236224 (.N 1184003 28103040 (.L 1184002 289668288) .E) (.L 1184017 902737344)) (.N 1184032 1419900192 (.L 1184019 5840640) (.L 1184033 925943424)))) (.N 1187873 31068288 (.N 1187842 30143424 (.N 1184064 873504000 (.N 1184049 394312320 (.L 1184048 1678437504) .E) (.L 1187841 29387088)) (.N 1187857 44090064 (.L 1187843 4918272) (.L 1187858 19282944))) (.N 1188114 73774080 (.N 1188099 12574080 (.N 1188098 163347456 (.L 1188097 266861088) .E) (.L 1188113 324938880)) (.N 1191938 4447872 (.L 1188129 174072960) (.L 1192194 27740160))))))) (.N 2101266 16969280 (.N 2097185 54166624 (.N 1249282 343876032 (.N 1245218 541364352 (.N 1245201 1116244800 (.N 1245187 90783936 (.N 1245186 407495424 (.L 1245185 448603200) .E) (.L 1245200 575471088)) (.N 1245216 1565666784 (.N 1245203 62709120 (.L 1245202 626236800) .E) (.L 1245217 1921473792))) (.N 1245248 3553009920 (.N 1245233 1960695936 (.N 1245232 3011751072 (.L 1245219 11681280) .E) (.L 1245234 175167360)) (.N 1245264 1842912000 (.L 1245249 827573760) (.L 1249281 301094928)))) (.N 1253379 22602240 (.N 1249299 29194560 (.N 1249297 591711696 (.N 1249284 0 (.L 1249283 82138176) .E) (.L 1249298 367375104)) (.N 1249329 378354240 (.N 1249314 160531200 (.L 1249313 713026368) .E) (.L 1253378 116881920))) (.N 2097168 20875712 (.N 2097153 7018144 (.N 2097152 4866456 (.L 1253394 67944960) .E) (.L 2097154 3714240)) (.N 2097170 8026448 (.L 2097169 22573936) (.L 2097184 71673744))))) (.N 2097472 1679965440 (.N 2097248 165692160 (.N 2097216 339045888 (.N 2097201 88191264 (.N 2097200 186710496 (.L 2097186 11211328) .E) (.L 2097202 8025696)) (.N 2097232 367948800 (.N 2097218 1479168 (.L 2097217 81710208) .E) (.L 2097233 28028160))) (.N 2097440 531441520 (.N 2097424 179788096 (.N 2097409 49754912 (.L 2097408 47658504) .E) (.L 2097425 134500832)) (.N 2097456 1157069952 (.L 2097441 260528256) (.L 2097457 320971392)))) (.N 2097728 5921209344 (.N 2097664 395204112 (.N 2097489 33868800 (.N 2097488 1354859520 (.L 2097473 199480320) .E) (.L 2097504 392947200)) (.N 2097696 3154443008 (.L 2097680 1280160160) (.L 2097712 5481076800))) (.N 2101250 10223360 (.N 2101248 7185984 (.N 2097760 431308800 (.L 2097744 3120422400) .E) (.L 2101249 14468416)) (.N 2101264 26442000 (.L 2101251 1759152) (.L 2101265 38075744)))))) (.N 2105344 4905216 (.N 2101537 348078528 (.N 2101313 35006976 (.N 2101283 246528 (.N 2101281 69901280 (.N 2101280 74804640 (.L 2101267 1337616) .E) (.L 2101282 16022016)) (.N 2101298 5605632 (.N 2101297 76764960 (.L 2101296 150420384) .E) (.L 2101312 186620544))) (.N 2101520 245992656 (.N 2101505 107960400 (.N 2101504 76408368 (.L 2101328 102251520) .E) (.L 2101506 49426816)) (.N 2101522 61976064 (.L 2101521 237330880) (.L 2101536 594421824)))) (.N 2101776 1824728448 (.N 2101568 955450368 (.N 2101553 283627776 (.N 2101552 986099328 (.L 2101538 39179520) .E) (.L 2101554 6773760)) (.N 2101760 665623584 (.N 2101584 369907200 (.L 2101569 83013120) .E) (.L 2101761 642959968))) (.N 2101809 652233600 (.N 2101793 1228142720 (.N 2101792 3629557632 (.L 2101777 1127017376) .E) (.L 2101808 4708376064)) (.N 2101825 90408960 (.L 2101824 3273523200) (.L 2101840 769305600))))) (.N 2105616 160718400 (.N 2105377 37444992 (.N 2105360 15117264 (.N 2105347 2403648 (.N 2105346 12616320 (.L 2105345 14484720) .E) (.L 2105348 0)) (.N 2105363 934272 (.N 2105362 14381760 (.L 2105361 29637168) .E) (.L 2105376 33671808))) (.N 2105600 60033600 (.N 2105393 20943360 (.N 2105392 47465568 (.L 2105378 6768768) .E) (.L 2105408 30889728)) (.N 2105602 63788288 (.L 2105601 116511552) (.L 2105603 5932800)))) (.N 2105664 167546880 (.N 2105633 193642752 (.N 2105619 1128960 (.N 2105618 53599232 (.L 2105617 196509696) .E) (.L 2105632 302192640)) (.N 2105648 344148480 (.L 2105634 16047360) (.L 2105649 76239360))) (.N 2105873 943987584 (.N 2105858 225804288 (.N 2105857 716651904 (.L 2105856 567436320) .E) (.L 2105872 1277271936)) (.N 2105888 1936857600 (.L 2105874 122780160) (.L 2105889 665832960)))))))) (.N 2240515 12925440 (.N 2167041 772754856 (.N 2162753 596421888 (.N 2109969 316632960 (.N 2109697 55327392 (.N 2109442 6144192 (.N 2105920 536785920 (.N 2105905 158008320 (.L 2105904 1662577920) .E) (.L 2109441 6050448)) (.N 2109458 3737088 (.N 2109457 8799120 (.L 2109443 934272) .E) (.L 2109473 5887872))) (.N 2109729 32440320 (.N 2109713 64892160 (.N 2109699 2211840 (.L 2109698 33050880) .E) (.L 2109714 13835520)) (.N 2109954 115223040 (.L 2109953 358674048) (.L 2109955 2073600)))) (.N 2162705 227441160 (.N 2114050 15068160 (.N 2113538 739584 (.N 2109985 104532480 (.L 2109970 28408320) .E) (.L 2113794 4515840)) (.N 2162690 53545376 (.N 2162689 76250120 (.L 2162688 39514512) .E) (.L 2162704 160353216))) (.N 2162736 1249818048 (.N 2162721 499859456 (.N 2162720 516694752 (.L 2162706 105161984) .E) (.L 2162722 131072256)) (.N 2162738 81941760 (.L 2162737 732726528) (.L 2162752 2076026112))))) (.N 2166785 102961824 (.N 2162977 2384595840 (.N 2162944 395547528 (.N 2162769 174355200 (.N 2162768 2015331840 (.L 2162754 13547520) .E) (.L 2162784 783129600)) (.N 2162961 1359053344 (.N 2162960 1400503824 (.L 2162945 546443240) .E) (.L 2162976 3844873296))) (.N 2163024 6963840000 (.N 2163008 9966875904 (.N 2162993 2602651776 (.L 2162992 7662177792) .E) (.L 2163009 1386858240)) (.N 2163040 1658880000 (.L 2163025 194918400) (.L 2166784 36803808)))) (.N 2166818 116920576 (.N 2166802 140435200 (.N 2166800 129394080 (.N 2166787 20521728 (.L 2166786 93348992) .E) (.L 2166801 252512352)) (.N 2166816 346968000 (.L 2166803 13656960) (.L 2166817 425496960))) (.N 2166848 747588096 (.N 2166833 419363712 (.N 2166832 653908032 (.L 2166819 2257920) .E) (.L 2166834 34871040)) (.N 2166864 367027200 (.L 2166849 165473280) (.L 2167040 403938576)))))) (.N 2175250 44939520 (.N 2170898 78042624 (.N 2167090 38983680 (.N 2167072 2771905536 (.N 2167057 1560865344 (.N 2167056 1228695696 (.L 2167042 449945728) .E) (.L 2167058 502488832)) (.N 2167088 4217622912 (.N 2167074 273024000 (.L 2167073 2058604992) .E) (.L 2167089 1458673920))) (.N 2170882 75308928 (.N 2167120 1193356800 (.N 2167105 352097280 (.L 2167104 3642485760) .E) (.L 2170881 66072672)) (.N 2170884 0 (.L 2170883 17516928) (.L 2170897 127342944)))) (.N 2171155 6497280 (.N 2171137 534407328 (.N 2170914 32002560 (.N 2170913 148907520 (.L 2170899 5811840) .E) (.L 2170929 74995200)) (.N 2171153 831502080 (.N 2171139 41880960 (.L 2171138 373452288) .E) (.L 2171154 276065280))) (.N 2174979 4423680 (.N 2171185 246412800 (.N 2171170 68843520 (.L 2171169 734434560) .E) (.L 2174978 23668992)) (.N 2175234 122745600 (.L 2174994 13294080) (.L 2175235 10160640))))) (.N 2232321 507782304 (.N 2228272 5836494528 (.N 2228241 1632867744 (.N 2228226 536539456 (.N 2228225 588384288 (.L 2228224 220421232) .E) (.L 2228240 851488704)) (.N 2228257 3288931968 (.N 2228256 2588925024 (.L 2228242 957771008) .E) (.L 2228258 1059098624))) (.N 2228290 77967360 (.N 2228288 8870349312 (.N 2228274 567786240 (.L 2228273 4321860480) .E) (.L 2228289 3044874240)) (.N 2228305 727833600 (.L 2228304 7644326400) (.L 2228320 2490393600)))) (.N 2232369 1580618880 (.N 2232339 94631040 (.N 2232337 1164648672 (.N 2232323 164487552 (.L 2232322 603255936) .E) (.L 2232338 820780032)) (.N 2232354 594639360 (.L 2232353 1801150848) (.L 2232355 12994560))) (.N 2236420 0 (.N 2236418 308876544 (.N 2232385 523929600 (.L 2232370 145566720) .E) (.L 2236419 87160320)) (.N 2236435 24261120 (.L 2236434 289313280) (.L 2236450 100247040))))))) (.N 3154241 145566720 (.N 3149890 12441600 (.N 3146032 10748827008 (.N 3145793 1187269632 (.N 3145760 675969840 (.N 3145744 192838248 (.N 3145729 82769688 (.L 3145728 44483112) .E) (.L 3145745 267867768)) (.N 3145777 1128483072 (.N 3145776 1829764944 (.L 3145761 657015360) .E) (.L 3145792 3569605632))) (.N 3145840 566092800 (.N 3145824 2915481600 (.N 3145809 585273600 (.L 3145808 4480738560) .E) (.L 3145825 62208000)) (.N 3146000 1616687280 (.L 3145984 428024016) (.L 3146016 4822642368)))) (.N 3149842 218404608 (.N 3149824 50687856 (.N 3146080 6065280000 (.N 3146064 14936140800 (.L 3146048 16439169024) .E) (.L 3146096 522547200)) (.N 3149840 193715712 (.N 3149826 124612896 (.L 3149825 136560600) .E) (.L 3149841 373917528))) (.N 3149873 937908288 (.N 3149858 233908224 (.N 3149857 738133056 (.L 3149856 580396320) .E) (.L 3149872 1280681280)) (.N 3149888 1880319744 (.L 3149874 117054720) (.L 3149889 617725440))))) (.N 3153923 36029952 (.N 3150128 7699847040 (.N 3150081 980395920 (.N 3149920 416793600 (.N 3149905 121305600 (.L 3149904 1517875200) .E) (.L 3150080 520606728)) (.N 3150112 4324061232 (.N 3150097 2209797504 (.L 3150096 1718108928) .E) (.L 3150113 3418460928))) (.N 3150161 111974400 (.N 3150145 1289571840 (.N 3150144 8566352640 (.L 3150129 3141659520) .E) (.L 3150160 4687372800)) (.N 3153921 113024160 (.L 3150176 690508800) (.L 3153922 134375040)))) (.N 3153985 87505920 (.N 3153954 120268800 (.N 3153939 19509120 (.N 3153938 177198336 (.L 3153937 253878624) .E) (.L 3153953 379607040)) (.N 3153969 312491520 (.L 3153955 2073600) (.L 3153970 24261120))) (.N 3154209 1744053120 (.N 3154193 1539388800 (.N 3154178 632793600 (.L 3154177 849122352) .E) (.L 3154194 600825600)) (.N 3154225 972311040 (.L 3154210 253186560) (.L 3154226 22394880)))))) (.N 3215425 2054730240 (.N 3211297 4615054272 (.N 3158291 3732480 (.N 3158035 4043520 (.N 3158020 0 (.N 3158019 17314560 (.L 3158018 63773568) .E) (.L 3158034 56540160)) (.N 3158275 38257920 (.N 3158274 302123520 (.L 3158050 16657920) .E) (.L 3158290 179470080))) (.N 3211265 681762096 (.N 3162371 3732480 (.N 3162115 2073600 (.L 3158306 27993600) .E) (.L 3211264 264537432)) (.N 3211281 2052298512 (.L 3211280 1089122616) (.L 3211296 3592838160)))) (.N 3211376 1437004800 (.N 3211344 17855251200 (.N 3211328 16075646208 (.N 3211313 7117155072 (.L 3211312 9036623088) .E) (.L 3211329 6510067200)) (.N 3211360 9741772800 (.L 3211345 2650060800) (.L 3211361 223948800))) (.N 3215393 3291150528 (.N 3215377 1823213448 (.N 3215362 860793696 (.L 3215361 714521736) .E) (.L 3215378 1364656896)) (.N 3215409 3710784960 (.L 3215394 1277233920) (.L 3215410 530012160))))) (.N 4194416 5748019200 (.N 3223555 53187840 (.N 3219474 688331520 (.N 3219458 580836096 (.N 3215441 307929600 (.L 3215426 44789760) .E) (.L 3219459 192222720)) (.N 3219491 7464960 (.N 3219490 395642880 (.L 3219475 88335360) .E) (.L 3219506 61585920))) (.N 4194352 12007403712 (.N 4194320 1250421408 (.N 3223571 10264320 (.L 3223556 0) .E) (.L 4194336 4396459392)) (.N 4194384 31259520000 (.L 4194368 23890526208) (.L 4194400 22357555200)))) (.N 4202498 886484736 (.N 4198449 6522819840 (.N 4198417 2442941856 (.N 4198401 883504800 (.L 4194432 0) .E) (.L 4198433 4921855488)) (.N 4198481 1231718400 (.L 4198465 4725319680) (.L 4198497 0))) (.N 4206595 126904320 (.N 4202546 246343680 (.N 4202530 914457600 (.L 4202514 1222594560) .E) (.L 4202562 0)) (.N 4206627 0 (.L 4206611 41057280) (.L 4210692 0)))))))))
def bst10 : BST := .N 1118225 22162976 bst10L bst10R
def bst11L : BST := (.N 131649 23417856 (.N 65600 7686912 (.N 8210 23296 (.N 4112 101536 (.N 306 1728 (.N 65 63936 (.N 33 31968 (.N 17 10656 (.N 2 288 (.L 1 2664) (.L 16 26960)) (.N 32 107840 (.L 18 864) .E)) (.N 49 63936 (.N 48 323520 (.L 34 1728) .E) (.N 64 647040 (.L 50 1728) .E))) (.N 274 2592 (.N 258 1152 (.N 256 46176 (.L 80 647040) (.L 257 16776)) (.N 273 56448 (.L 272 203920) .E)) (.N 290 3456 (.N 289 137376 (.L 288 707840) .E) (.N 305 210816 (.L 304 1800000) .E)))) (.N 577 165888 (.N 529 238464 (.N 512 344352 (.N 321 146880 (.L 320 2952960) (.L 336 2305920)) (.N 528 1313920 (.L 513 87840) .E)) (.N 560 7920000 (.N 545 440640 (.L 544 3840000) .E) (.N 576 9934080 (.L 561 459648) .E))) (.N 832 21980160 (.N 784 7017600 (.N 768 2191872 (.L 592 5322240) .E) (.N 816 25891200 (.L 800 16550400) .E)) (.N 4097 22000 (.N 4096 25384 (.L 848 6013440) .E) (.N 4099 288 (.L 4098 5976) .E))))) (.N 4610 82512 (.N 4355 576 (.N 4144 609216 (.N 4128 304608 (.N 4114 11952 (.L 4113 66000) (.L 4115 288)) (.N 4130 11952 (.L 4129 132000) .E)) (.N 4352 224632 (.N 4160 609216 (.L 4145 132000) .E) (.N 4354 25704 (.L 4353 144448) .E))) (.N 4386 27504 (.N 4371 288 (.N 4369 367344 (.L 4368 796992) (.L 4370 39456)) (.N 4385 602688 (.L 4384 2086368) .E)) (.N 4416 2954304 (.N 4401 470688 (.L 4400 3563520) .E) (.N 4609 783552 (.L 4608 1711456) .E)))) (.N 4881 5279328 (.N 4656 16038528 (.N 4640 11582784 (.N 4625 1615968 (.L 4624 5251840) (.L 4626 86112)) (.N 4642 31104 (.L 4641 2026560) .E)) (.N 4864 11025792 (.N 4672 10129920 (.L 4657 1085184) .E) (.N 4880 28347648 (.L 4865 3375744) .E))) (.N 8192 48960 (.N 4912 52473600 (.N 4897 4478976 (.L 4896 50294592) .E) (.N 4928 22083840 (.L 4913 1223424) .E)) (.N 8195 1296 (.N 8194 23296 (.L 8193 59600) .E) (.N 8209 119200 (.L 8208 146880) .E)))))) (.N 12802 294528 (.N 8962 787968 (.N 8496 1891584 (.N 8451 3024 (.N 8448 462144 (.N 8225 119200 (.L 8224 293760) (.L 8240 293760)) (.N 8450 106496 (.L 8449 409552) .E)) (.N 8466 83200 (.N 8465 699904 (.L 8464 1239552) .E) (.N 8481 580704 (.L 8480 2185344) .E))) (.N 8722 191232 (.N 8707 3456 (.N 8705 2274336 (.L 8704 3636480) (.L 8706 357632)) (.N 8721 3148864 (.L 8720 8430336) .E)) (.N 8752 8706816 (.N 8737 1987456 (.L 8736 12489984) .E) (.N 8961 9854112 (.L 8960 23598720) .E)))) (.N 12290 17472 (.N 9216 123397632 (.N 8992 53540352 (.N 8977 10261632 (.L 8976 45505152) (.L 8978 214272)) (.N 9008 27419904 (.L 8993 4299264) .E)) (.N 9264 52503552 (.N 9248 162183168 (.L 9232 188172288) .E) (.N 12289 52416 (.L 12288 32616) .E))) (.N 12546 86976 (.N 12320 65232 (.N 12305 52416 (.L 12304 65232) .E) (.N 12545 396864 (.L 12544 365112) .E)) (.N 12576 599760 (.N 12561 344448 (.L 12560 664992) .E) (.N 12801 2284416 (.L 12800 3118320) .E))))) (.N 17153 2274048 (.N 13329 9331200 (.N 13072 26822016 (.N 13056 20770992 (.N 12817 1595520 (.L 12816 4906656) (.L 12832 3707136)) (.N 13058 611712 (.L 13057 9780480) .E)) (.N 13312 106465536 (.N 13088 15700608 (.L 13073 4993920) .E) (.N 13328 105643008 (.L 13313 29306880) .E))) (.N 16641 81504 (.N 16385 7776 (.N 16384 4608 (.L 13344 42840576) .E) (.N 16640 78336 (.L 16400 4608) .E)) (.N 16897 529920 (.N 16896 801792 (.L 16656 73728) .E) (.N 17152 5750784 (.L 16912 654336) .E)))) (.N 65539 864 (.N 20992 0 (.N 17424 14266368 (.N 17408 29417472 (.L 17168 3787776) (.L 17409 5999616)) (.N 20736 0 (.L 20480 0) .E)) (.N 65536 104672 (.N 21504 0 (.L 21248 0) .E) (.N 65538 22680 (.L 65537 87640) .E))) (.N 65569 787680 (.N 65554 56088 (.N 65553 306560 (.L 65552 472592) .E) (.N 65568 1687296 (.L 65555 1152) .E)) (.N 65584 4452672 (.N 65571 576 (.L 65570 88272) .E) (.N 65586 64368 (.L 65585 1311360) .E))))))) (.N 74002 850112 (.N 69889 2258536 (.N 66112 114080640 (.N 65841 4416576 (.N 65809 1663008 (.N 65793 564616 (.N 65616 6468480 (.L 65601 1047360) (.L 65792 905008)) (.N 65808 3603184 (.L 65794 95688) .E)) (.N 65825 3466656 (.N 65824 11131456 (.L 65810 179568) .E) (.N 65840 24768960 (.L 65826 191952) .E))) (.N 66064 23233840 (.N 65872 22346880 (.N 65856 34723968 (.L 65842 72576) (.L 65857 2427840)) (.N 66049 3014688 (.L 66048 6772624) .E)) (.N 66081 11331648 (.N 66080 60168768 (.L 66065 7165632) .E) (.N 66097 9777024 (.L 66096 107802816) .E)))) (.N 69636 0 (.N 66368 243388800 (.N 66320 123407616 (.N 66128 49127040 (.L 66113 2750976) (.L 66304 43032144)) (.N 66352 345288960 (.L 66336 256428864) .E)) (.N 69633 341944 (.N 69632 274920 (.L 66384 51840000) .E) (.N 69635 13320 (.L 69634 147456) .E))) (.N 69665 1574864 (.N 69650 248320 (.N 69649 906632 (.L 69648 1001760) .E) (.N 69664 2711520 (.L 69651 10728) .E)) (.N 69681 1336464 (.N 69680 4835520 (.L 69666 201728) .E) (.N 69888 2454912 (.L 69696 4248000) .E))))) (.N 70400 117586368 (.N 70144 18597024 (.N 69920 18490176 (.N 69905 5049872 (.N 69891 28872 (.L 69890 648864) (.L 69904 7893600)) (.N 69907 12096 (.L 69906 836416) .E)) (.N 69936 27774144 (.N 69922 468288 (.L 69921 7125072) .E) (.N 69952 19742976 (.L 69937 4627200) .E))) (.N 70176 100142784 (.N 70160 51327936 (.N 70146 2118528 (.L 70145 12204912) .E) (.N 70162 1848960 (.L 70161 21966320) .E)) (.N 70192 119757312 (.N 70178 529920 (.L 70177 23384768) .E) (.N 70208 62857728 (.L 70193 10155456) .E)))) (.N 73744 842616 (.N 70449 10658304 (.N 70432 416054016 (.N 70416 269164224 (.L 70401 51935856) (.L 70417 70200384)) (.N 70448 365755392 (.L 70433 49723200) .E)) (.N 73729 525408 (.N 73728 302616 (.L 70464 122342400) .E) (.N 73731 27168 (.L 73730 279072) .E))) (.N 73984 2927304 (.N 73760 1554768 (.N 73746 244128 (.L 73745 945984) .E) (.N 73776 1424304 (.L 73761 841152) .E)) (.N 73987 63648 (.N 73986 1268192 (.L 73985 3609216) .E) (.N 74001 5478720 (.L 74000 7209072) .E)))))) (.N 82177 254592 (.N 77840 205056 (.N 74288 38164608 (.N 74243 71424 (.N 74240 22931280 (.N 74017 3948672 (.L 74016 11533392) (.L 74032 8909568)) (.N 74242 4146880 (.L 74241 19605312) .E)) (.N 74258 1857600 (.N 74257 23684352 (.L 74256 48139056) .E) (.N 74273 12595968 (.L 74272 63398016) .E))) (.N 74528 251897472 (.N 74512 247867776 (.N 74497 81366912 (.L 74496 144608976) (.L 74498 8717760)) (.N 74514 1921536 (.L 74513 72119808) .E)) (.N 77824 107136 (.N 74544 106002432 (.L 74529 24344064) .E) (.N 77826 130464 (.L 77825 271944) .E)))) (.N 78353 7145280 (.N 78097 1646208 (.N 78081 2065608 (.N 77856 195840 (.L 77841 256392) (.L 78080 1261440)) (.N 78096 2161152 (.L 78082 639360) .E)) (.N 78337 11497536 (.N 78336 10808064 (.L 78112 1817856) .E) (.N 78352 15690240 (.L 78338 2055168) .E))) (.N 78609 19913472 (.N 78593 45897408 (.N 78592 69735168 (.L 78368 10745856) .E) (.N 78608 80898048 (.L 78594 3856896) .E)) (.N 81921 24192 (.N 81920 5760 (.L 78624 41084928) .E) (.N 82176 109440 (.L 81936 5760) .E))))) (.N 131152 42416640 (.N 131089 4815584 (.N 82704 5114880 (.N 82448 933120 (.N 82432 1140480 (.L 82192 103680) (.L 82433 1585152)) (.N 82689 6276096 (.L 82688 7914240) .E)) (.N 131074 667136 (.N 131073 1545840 (.L 131072 1257312) .E) (.N 131088 5186880 (.L 131075 60192) .E))) (.N 131107 24192 (.N 131104 16740480 (.N 131091 67104 (.L 131090 1411584) .E) (.N 131106 1829888 (.L 131105 10820224) .E)) (.N 131122 1022976 (.N 131121 15340992 (.L 131120 39375360) .E) (.N 131137 9995136 (.L 131136 59408640) .E)))) (.N 131392 257393664 (.N 131360 109095168 (.N 131344 39352512 (.N 131329 9982672 (.L 131328 10871808) (.L 131330 2874496)) (.N 131346 4616448 (.L 131345 26080960) .E)) (.N 131376 213949440 (.N 131362 4057344 (.L 131361 47223168) .E) (.N 131378 1161216 (.L 131377 50605056) .E))) (.N 131601 111269056 (.N 131584 80473344 (.N 131408 136005120 (.L 131393 22101120) .E) (.N 131600 249273600 (.L 131585 53062656) .E)) (.N 131632 892306944 (.N 131617 151495552 (.L 131616 573592320) .E) (.N 131648 790797312 (.L 131633 108241920) .E)))))))) (.N 266243 22049280 (.N 196640 106709184 (.N 139297 3899520 (.N 135457 52962816 (.N 135202 1947136 (.N 135184 6389856 (.N 135170 2019968 (.N 135168 1900080 (.L 131664 267356160) (.L 135169 3359424)) (.N 135172 0 (.L 135171 279168) .E)) (.N 135187 170496 (.N 135186 2923648 (.L 135185 7976640) .E) (.N 135201 12169344 (.L 135200 15799104) .E))) (.N 135427 618624 (.N 135424 17068896 (.N 135217 8804736 (.L 135216 25379136) (.L 135232 19681920)) (.N 135426 8827968 (.L 135425 21979008) .E)) (.N 135442 9659520 (.N 135441 43523520 (.L 135440 50176512) .E) (.N 135456 105894144 (.L 135443 193536) .E)))) (.N 135714 4543488 (.N 135682 28252160 (.N 135488 84955392 (.N 135472 140275584 (.L 135458 4311936) (.L 135473 28363392)) (.N 135681 115734528 (.L 135680 127328832) .E)) (.N 135698 20597760 (.N 135697 181735296 (.L 135696 317237184) .E) (.N 135713 162807552 (.L 135712 547367040) .E))) (.N 139266 2150016 (.N 135744 238021632 (.N 135729 55696896 (.L 135728 560590848) .E) (.N 139265 3006432 (.L 139264 1119744) .E)) (.N 139281 4925088 (.N 139280 2930688 (.L 139267 281280) .E) (.N 139296 5041152 (.L 139282 1628160) .E))))) (.N 143377 764928 (.N 139777 105992064 (.N 139537 27553536 (.N 139522 9494016 (.N 139520 11096064 (.L 139312 4257792) (.L 139521 20370528)) (.N 139536 25311744 (.L 139523 628416) .E)) (.N 139553 17069184 (.N 139552 36937728 (.L 139538 5308416) .E) (.N 139776 85957632 (.L 139568 25408512) .E))) (.N 139809 48167424 (.N 139793 110886912 (.N 139779 640512 (.L 139778 29233152) (.L 139792 164017152)) (.N 139808 191397888 (.L 139794 10395648) .E)) (.N 143361 861696 (.N 143360 161280 (.L 139824 97597440) .E) (.N 143376 299520 (.L 143362 605376) .E)))) (.N 143904 14284800 (.N 143648 2580480 (.N 143618 2813184 (.N 143616 2004480 (.L 143392 276480) (.L 143617 6465024)) (.N 143633 4681728 (.L 143632 3271680) .E)) (.N 143874 8165376 (.N 143873 33970176 (.L 143872 17141760) .E) (.N 143889 18266112 (.L 143888 23178240) .E))) (.N 196610 10438272 (.N 147969 2027520 (.N 147713 357120 (.L 147457 34560) .E) (.N 196609 16777728 (.L 196608 9532512) .E)) (.N 196625 46954368 (.N 196624 36262080 (.L 196611 1542528) .E) (.N 196627 1410048 (.L 196626 19195008) .E)))))) (.N 201008 422682624 (.N 200705 21064320 (.N 196880 271105344 (.N 196672 298391040 (.N 196656 225332928 (.N 196642 20848128 (.L 196641 93003264) (.L 196643 387072)) (.N 196658 9165312 (.L 196657 112990464) .E)) (.N 196864 81956160 (.N 196688 180299520 (.L 196673 60162048) .E) (.N 196866 44659200 (.L 196865 106742016) .E))) (.N 196913 349781760 (.N 196897 390274560 (.N 196882 61814784 (.L 196881 248139648) (.L 196896 676653120)) (.N 196912 1169261568 (.L 196898 44824320) .E)) (.N 196929 119439360 (.N 196928 1198478592 (.L 196914 9787392) .E) (.N 200704 7785216 (.L 196944 508446720) .E)))) (.N 200768 55572480 (.N 200723 1527552 (.N 200720 24422400 (.N 200707 3215232 (.L 200706 17215488) (.L 200708 0)) (.N 200722 21530880 (.L 200721 45154368) .E)) (.N 200738 11761920 (.N 200737 60758208 (.L 200736 55683072) .E) (.N 200753 37361088 (.L 200752 81119232) .E))) (.N 200977 236063808 (.N 200962 72790272 (.N 200961 134480448 (.L 200960 70272000) .E) (.N 200976 190089216 (.L 200963 6929280) .E)) (.N 200992 362714112 (.N 200979 1631232 (.L 200978 67085568) .E) (.N 200994 23473152 (.L 200993 246048192) .E))))) (.N 208913 1071360 (.N 205056 19319040 (.N 204816 4734720 (.N 204801 10340352 (.N 201024 214659072 (.L 201009 106272000) (.L 204800 1900800)) (.N 204803 1734912 (.L 204802 10509696) .E)) (.N 204832 7672320 (.N 204818 6877440 (.L 204817 15510528) .E) (.N 204848 6013440 (.L 204833 10920960) .E))) (.N 205074 20003328 (.N 205059 3566592 (.N 205058 43759872 (.L 205057 68069376) .E) (.N 205073 81838080 (.L 205072 41195520) .E)) (.N 205104 33592320 (.N 205089 42826752 (.L 205088 55088640) .E) (.N 208898 1631232 (.L 208897 1278720) .E)))) (.N 262177 503539200 (.N 262147 20602368 (.N 262144 42522624 (.N 209154 6856704 (.L 209153 9296640) (.L 209169 6082560)) (.N 262146 98468352 (.L 262145 114193152) .E)) (.N 262162 157681152 (.N 262161 288258048 (.L 262160 150331392) .E) (.N 262176 405946368 (.L 262163 15482880) .E))) (.N 262208 895795200 (.N 262192 772374528 (.N 262179 3262464 (.L 262178 143115264) .E) (.N 262194 49019904 (.L 262193 521012736) .E)) (.N 266240 14561280 (.N 262224 451215360 (.L 262209 222124032) .E) (.N 266242 91148544 (.L 266241 78243840) .E))))))) (.N 1053440 117994176 (.N 1049104 21363216 (.N 1048609 815520 (.N 270338 29638656 (.N 266273 179933184 (.N 266258 98219520 (.N 266256 43038720 (.L 266244 0) (.L 266257 152008704)) (.N 266272 91238400 (.L 266259 8169984) .E)) (.N 266289 92565504 (.N 266288 121098240 (.L 266274 43200000) .E) (.N 270337 16450560 (.L 266304 72990720) .E))) (.N 1048577 73632 (.N 270369 14100480 (.N 270353 22671360 (.L 270339 6179328) (.L 270354 16588800)) (.N 1048576 92064 (.L 274434 1935360) .E)) (.N 1048593 280520 (.N 1048592 447712 (.L 1048578 17568) .E) (.N 1048608 1765968 (.L 1048594 47592) .E)))) (.N 1048848 3356656 (.N 1048642 20736 (.N 1048626 85104 (.N 1048624 5376576 (.L 1048610 86688) (.L 1048625 1658880)) (.N 1048641 2006400 (.L 1048640 11677056) .E)) (.N 1048672 9198720 (.N 1048657 959040 (.L 1048656 15667200) .E) (.N 1048833 469056 (.L 1048832 784896) .E))) (.N 1048896 50999424 (.N 1048865 3522048 (.N 1048864 11414128 (.L 1048849 1500144) .E) (.N 1048881 5440608 (.L 1048880 29148480) .E)) (.N 1048913 1071360 (.N 1048912 51607680 (.L 1048897 4458240) .E) (.N 1049088 5808192 (.L 1048928 20062080) .E))))) (.N 1052929 2347608 (.N 1052691 14184 (.N 1052673 363080 (.N 1049168 110401920 (.N 1049136 124550208 (.L 1049120 60753984) (.L 1049152 163848960)) (.N 1052672 295176 (.L 1049184 21150720) .E)) (.N 1052688 1200960 (.N 1052675 13752 (.L 1052674 156128) .E) (.N 1052690 320928 (.L 1052689 1110376) .E))) (.N 1052721 3274128 (.N 1052706 393536 (.N 1052705 2424496 (.L 1052704 3802080) .E) (.N 1052720 8694720 (.L 1052707 3456) .E)) (.N 1052737 1937664 (.N 1052736 12553920 (.L 1052722 191808) .E) (.N 1052928 2557536 (.L 1052752 8305920) .E)))) (.N 1053008 26242560 (.N 1052962 874368 (.N 1052946 1052160 (.N 1052944 9131808 (.L 1052930 673984) (.L 1052945 6021520)) (.N 1052961 10590192 (.L 1052960 24831552) .E)) (.N 1052978 214272 (.N 1052977 10781184 (.L 1052976 47309760) .E) (.N 1052993 4216320 (.L 1052992 54291456) .E))) (.N 1053217 33979456 (.N 1053200 57917760 (.N 1053185 12489168 (.L 1053184 18955680) .E) (.N 1053216 130680000 (.L 1053201 25708720) .E)) (.N 1053248 166215168 (.N 1053233 23011776 (.L 1053232 197277696) .E) (.N 1053264 50872320 (.L 1053249 4423680) .E)))))) (.N 1057568 450358272 (.N 1057041 9530304 (.N 1056786 616032 (.N 1056769 756960 (.N 1053504 319749120 (.N 1053472 533320704 (.L 1053456 298631232) (.L 1053488 592075008)) (.N 1056768 427392 (.L 1053520 44789760) .E)) (.N 1056772 0 (.N 1056771 59136 (.L 1056770 447552) .E) (.N 1056785 1745472 (.L 1056784 1406952) .E))) (.N 1056832 3777408 (.N 1056802 371904 (.N 1056800 3378240 (.L 1056787 31968) (.L 1056801 2544960)) (.N 1056817 1703808 (.L 1056816 5201712) .E)) (.N 1057026 1955456 (.N 1057025 4961664 (.L 1057024 3861072) .E) (.N 1057040 11110032 (.L 1057027 131328) .E)))) (.N 1057297 39745536 (.N 1057073 5384448 (.N 1057057 11036928 (.N 1057043 35712 (.L 1057042 2026688) (.L 1057056 22742784)) (.N 1057072 28750464 (.L 1057058 804672) .E)) (.N 1057281 26137152 (.N 1057280 28894752 (.L 1057088 16063488) .E) (.N 1057296 70427664 (.L 1057282 6250624) .E))) (.N 1057329 10368000 (.N 1057313 33732864 (.N 1057312 117658368 (.L 1057298 4300992) .E) (.N 1057328 114417792 (.L 1057314 834048) .E)) (.N 1057537 106488576 (.N 1057536 176573088 (.L 1057344 44126208) .E) (.N 1057553 118862208 (.L 1057552 350400384) .E))))) (.N 1061376 18164736 (.N 1060897 727488 (.N 1060866 435744 (.N 1057600 67184640 (.N 1057584 305565696 (.L 1057569 64406016) (.L 1057585 8957952)) (.N 1060865 627912 (.L 1060864 230400) .E)) (.N 1060881 983880 (.N 1060880 584064 (.L 1060867 48960) .E) (.N 1060896 963072 (.L 1060882 305280) .E))) (.N 1061136 5121792 (.N 1061121 4269096 (.N 1061120 2322432 (.L 1060912 767232) .E) (.N 1061123 101952 (.L 1061122 1910016) .E)) (.N 1061152 7119360 (.N 1061138 965376 (.L 1061137 5488704) .E) (.N 1061168 4534272 (.L 1061153 3115008) .E)))) (.N 1061648 161049600 (.N 1061408 36956160 (.N 1061392 33442560 (.N 1061378 5810688 (.L 1061377 22192128) (.L 1061379 96768)) (.N 1061394 1824768 (.L 1061393 21909312) .E)) (.N 1061632 110370816 (.N 1061424 17141760 (.L 1061409 8534016) .E) (.N 1061634 10824192 (.L 1061633 84915648) .E))) (.N 1064960 23040 (.N 1061664 130332672 (.N 1061650 1492992 (.L 1061649 58205952) .E) (.N 1061680 37822464 (.L 1061665 12690432) .E)) (.N 1064976 40320 (.N 1064962 97920 (.L 1064961 152064) .E) (.N 1064992 34560 (.L 1064977 127872) .E)))))))))
def bst11R : BST := (.N 2105360 7458048 (.N 1179905 106026624 (.N 1118785 20901888 (.N 1114449 9607680 (.N 1114129 4930320 (.N 1065729 21150720 (.N 1065473 5953536 (.N 1065233 755712 (.N 1065218 437760 (.L 1065217 1138176) (.L 1065232 495360)) (.N 1065472 2903040 (.L 1065248 357120) .E)) (.N 1065489 2856960 (.N 1065488 3674880 (.L 1065474 1179648) .E) (.N 1065728 18385920 (.L 1065504 2027520) .E))) (.N 1069569 0 (.N 1065760 6635520 (.N 1065744 17832960 (.L 1065730 1492992) (.L 1065745 6303744)) (.N 1069313 0 (.L 1069057 0) .E)) (.N 1114113 1440464 (.N 1114112 1199064 (.L 1069825 0) .E) (.N 1114128 5346720 (.L 1114114 601472) .E)))) (.N 1114208 56332800 (.N 1114162 1835136 (.N 1114146 2226048 (.N 1114144 19144800 (.L 1114130 1426496) (.L 1114145 12684944)) (.N 1114161 22385616 (.L 1114160 52234560) .E)) (.N 1114178 428544 (.N 1114177 22881984 (.L 1114176 99938880) .E) (.N 1114193 9011520 (.L 1114192 115361280) .E))) (.N 1114401 54296784 (.N 1114384 39684384 (.N 1114369 9176928 (.L 1114368 10169664) .E) (.N 1114400 121660992 (.L 1114385 26276432) .E)) (.N 1114432 418445568 (.N 1114417 72101184 (.L 1114416 275651136) .E) (.N 1114448 355553280 (.L 1114433 49152960) .E))))) (.N 1118288 35631360 (.N 1118224 8291016 (.N 1114704 690094080 (.N 1114656 628727616 (.N 1114624 74197536 (.L 1114464 110730240) (.L 1114640 247431744)) (.N 1114688 1262214144 (.L 1114672 1128655872) .E)) (.N 1118209 3898752 (.N 1118208 2209176 (.L 1114720 99532800) .E) (.N 1118211 351648 (.L 1118210 2413184) .E))) (.N 1118243 71424 (.N 1118240 23960304 (.N 1118226 4324480 (.L 1118225 10721664) (.L 1118227 305856)) (.N 1118242 4493248 (.L 1118241 20697408) .E)) (.N 1118258 1802304 (.N 1118257 24135552 (.L 1118256 49325328) .E) (.N 1118273 11923200 (.L 1118272 62868096) .E)))) (.N 1118528 252108288 (.N 1118496 152360496 (.N 1118480 62179344 (.N 1118465 24831936 (.L 1118464 19052280) (.L 1118466 10329664)) (.N 1118482 13925632 (.L 1118481 56703744) .E)) (.N 1118512 256376448 (.N 1118498 9645120 (.L 1118497 86829696) .E) (.N 1118514 1921536 (.L 1118513 74487168) .E))) (.N 1118737 232202880 (.N 1118720 138078576 (.N 1118544 99394560 (.L 1118529 23431680) .E) (.N 1118736 380915856 (.L 1118721 128404800) .E)) (.N 1118768 987113088 (.N 1118753 261722880 (.L 1118752 760849920) .E) (.N 1118784 680583168 (.L 1118769 144198144) .E)))))) (.N 1126433 2055168 (.N 1122593 51185664 (.N 1122338 2315520 (.N 1122320 5276160 (.N 1122306 3787872 (.N 1122304 1714176 (.L 1118800 155520000) (.L 1122305 4683672)) (.N 1122308 0 (.L 1122307 679584) .E)) (.N 1122323 300384 (.N 1122322 4554240 (.L 1122321 9788760) .E) (.N 1122337 12684672 (.L 1122336 11729664) .E))) (.N 1122563 1452960 (.N 1122560 15610752 (.N 1122353 7330176 (.L 1122352 16492032) (.L 1122368 10699776)) (.N 1122562 15985536 (.L 1122561 29966040) .E)) (.N 1122578 14102784 (.N 1122577 51200640 (.L 1122576 41425920) .E) (.N 1122592 76992768 (.L 1122579 320256) .E)))) (.N 1122850 3981312 (.N 1122818 48091392 (.N 1122624 41140224 (.N 1122608 86317056 (.L 1122594 4548096) (.L 1122609 20556288)) (.N 1122817 150179904 (.L 1122816 114372864) .E)) (.N 1122834 27122688 (.N 1122833 197762112 (.L 1122832 252352512) .E) (.N 1122849 138447360 (.L 1122848 372169728) .E))) (.N 1126402 2124864 (.N 1122880 92233728 (.N 1122865 32099328 (.L 1122864 306395136) .E) (.N 1126401 2120832 (.L 1126400 368640) .E)) (.N 1126417 3075840 (.N 1126416 898560 (.L 1126403 328320) .E) (.N 1126432 1416960 (.L 1126418 1323648) .E))))) (.N 1130753 1549440 (.N 1126913 68244480 (.N 1126673 16247808 (.N 1126658 8777088 (.N 1126656 3870720 (.L 1126448 1071360) (.L 1126657 14032512)) (.N 1126672 8064000 (.L 1126659 642816) .E)) (.N 1126689 7999488 (.N 1126688 10448640 (.L 1126674 3764736) .E) (.N 1126912 29998080 (.L 1126704 6082560) .E))) (.N 1126944 50411520 (.N 1126928 50918400 (.N 1126915 497664 (.L 1126914 23901696) .E) (.N 1126930 5847552 (.L 1126929 58116096) .E)) (.N 1130497 213120 (.N 1126960 19906560 (.L 1126945 18137088) .E) (.N 1130513 178560 (.L 1130498 271872) .E)))) (.N 1179681 119651712 (.N 1179649 16949184 (.N 1131010 2764800 (.N 1130769 1013760 (.L 1130754 1142784) (.L 1131009 7372800)) (.N 1179648 9740592 (.L 1131025 3317760) .E)) (.N 1179665 52373184 (.N 1179664 40074336 (.L 1179650 10523776) .E) (.N 1179680 130945536 (.L 1179666 22004096) .E))) (.N 1179713 156791808 (.N 1179697 183162240 (.N 1179696 321231744 (.L 1179682 29519360) .E) (.N 1179712 541060992 (.L 1179698 20217600) .E)) (.N 1179729 48936960 (.N 1179728 532258560 (.L 1179714 3843072) .E) (.N 1179904 81542880 (.L 1179744 209433600) .E))))))) (.N 1245249 633526272 (.N 1187857 32629248 (.N 1183794 9787392 (.N 1183745 26245728 (.N 1179968 2094031872 (.N 1179937 492154368 (.N 1179921 271690176 (.L 1179920 291017664) (.L 1179936 804320064)) (.N 1179953 555707520 (.L 1179952 1609953408) .E)) (.N 1179985 44789760 (.N 1179984 1448893440 (.L 1179969 306892800) .E) (.N 1183744 9706752 (.L 1180000 333434880) .E))) (.N 1183776 90040320 (.N 1183761 65183904 (.N 1183747 4651584 (.L 1183746 22548864) (.L 1183760 33891840)) (.N 1183763 3369600 (.L 1183762 35279616) .E)) (.N 1183779 640512 (.N 1183778 30811392 (.L 1183777 111242304) .E) (.N 1183793 110987712 (.L 1183792 167519232) .E)))) (.N 1184048 813542400 (.N 1184016 249103872 (.N 1184000 83142144 (.N 1183809 44305920 (.L 1183808 187951104) (.L 1183824 89579520)) (.N 1184002 93123840 (.L 1184001 161953632) .E)) (.N 1184032 550582272 (.N 1184018 107359488 (.L 1184017 328286016) .E) (.N 1184034 60410880 (.L 1184033 432749376) .E))) (.N 1187840 3110400 (.N 1184064 671182848 (.N 1184050 8957952 (.L 1184049 303720192) .E) (.N 1184080 202383360 (.L 1184065 70917120) .E)) (.N 1187843 4679424 (.N 1187842 19887552 (.L 1187841 17150976) .E) (.N 1187856 9066240 (.L 1187844 0) .E))))) (.N 1191939 1209600 (.N 1188112 70732800 (.N 1187889 18302976 (.N 1187873 37444608 (.N 1187859 1631232 (.L 1187858 20765952) (.L 1187872 18869760)) (.N 1187888 24399360 (.L 1187874 8593920) .E)) (.N 1188097 105477120 (.N 1188096 28650240 (.L 1187904 14100480) .E) (.N 1188099 9262080 (.L 1188098 78612480) .E))) (.N 1188130 13934592 (.N 1188115 1492992 (.N 1188114 57590784 (.L 1188113 159602688) .E) (.N 1188129 134931456 (.L 1188128 119877120) .E)) (.N 1188160 46448640 (.N 1188145 41803776 (.L 1188144 118471680) .E) (.N 1191938 5962752 (.L 1191937 3294720) .E)))) (.N 1245185 122988672 (.N 1192209 21657600 (.N 1192193 20805120 (.N 1191954 3244032 (.L 1191953 4458240) (.L 1191969 2672640)) (.N 1192195 2115072 (.L 1192194 22302720) .E)) (.N 1196034 322560 (.N 1192225 8847360 (.L 1192210 7630848) .E) (.N 1245184 46169856 (.L 1196290 1105920) .E))) (.N 1245217 693741888 (.N 1245201 343275840 (.N 1245200 176256000 (.L 1245186 108122112) .E) (.N 1245216 527597568 (.L 1245202 198726912) .E)) (.N 1245233 910232640 (.N 1245232 1164201984 (.L 1245218 226821888) .E) (.N 1245248 1715116032 (.L 1245234 125660160) .E)))))) (.N 2097408 8859456 (.N 1253380 0 (.N 1249312 155589120 (.N 1249282 127939968 (.N 1245280 418037760 (.N 1245264 1406730240 (.L 1245250 17915904) (.L 1245265 145566720)) (.N 1249281 103209984 (.L 1249280 19296000) .E)) (.N 1249297 231690240 (.N 1249296 63256320 (.L 1249283 35534592) .E) (.N 1249299 20943360 (.L 1249298 173346048) .E))) (.N 1249344 257126400 (.N 1249328 262310400 (.N 1249314 123876864 (.L 1249313 347286528) (.L 1249315 2985984)) (.N 1249330 29113344 (.L 1249329 289972224) .E)) (.N 1253377 28650240 (.N 1249360 99532800 (.L 1249345 87588864) .E) (.N 1253379 18289152 (.L 1253378 59028480) .E)))) (.N 2097169 4542560 (.N 1257474 7188480 (.N 1253409 50042880 (.N 1253394 52641792 (.L 1253393 49731840) (.L 1253395 4852224)) (.N 1253425 19906560 (.L 1253410 16588800) .E)) (.N 2097152 1058832 (.N 1257490 3317760 (.L 1257475 1990656) .E) (.N 2097168 5013696 (.L 2097153 1237248) .E))) (.N 2097217 33345024 (.N 2097200 58654080 (.N 2097185 12852160 (.L 2097184 19388736) .E) (.N 2097216 130147200 (.L 2097201 26038752) .E)) (.N 2097248 150405120 (.N 2097233 20926080 (.L 2097232 190563840) .E) (.N 2097264 37739520 (.L 2097249 2903040) .E))))) (.N 2101344 34629120 (.N 2101266 5078272 (.N 2097520 34836480 (.N 2097472 535076352 (.N 2097440 121221504 (.L 2097424 36663168) (.L 2097456 304131456)) (.N 2097504 294036480 (.L 2097488 577774080) .E)) (.N 2101250 2476160 (.N 2101249 3989952 (.L 2101248 2284200) .E) (.N 2101265 12152256 (.L 2101264 9286848) .E))) (.N 2101298 4185216 (.N 2101282 6585856 (.N 2101281 27165696 (.L 2101280 29852208) .E) (.N 2101297 40102272 (.L 2101296 71488224) .E)) (.N 2101314 580608 (.N 2101313 31933440 (.L 2101312 115814016) .E) (.N 2101329 8087040 (.L 2101328 105891840) .E)))) (.N 2101600 53498880 (.N 2101552 359026560 (.N 2101521 63095232 (.N 2101505 24982272 (.L 2101504 19165896) (.L 2101520 67603968)) (.N 2101537 111807744 (.L 2101536 183808944) .E)) (.N 2101569 62415360 (.N 2101568 448512768 (.L 2101553 121661568) .E) (.N 2101585 7464960 (.L 2101584 286917120) .E))) (.N 2101840 447897600 (.N 2101792 898496640 (.N 2101776 405589248 (.L 2101760 136159056) .E) (.N 2101824 1191449088 (.L 2101808 1354233600) .E)) (.N 2105345 5944752 (.N 2105344 2177280 (.L 2101856 29859840) .E) (.N 2105347 1028352 (.L 2105346 5084736) .E)))))))) (.N 2175249 43868160 (.N 2118146 0 (.N 2109474 1393920 (.N 2105664 128176128 (.N 2105424 14376960 (.N 2105379 96768 (.N 2105376 19279872 (.N 2105362 7678464 (.L 2105361 14411664) (.L 2105363 697536)) (.N 2105378 6248448 (.L 2105377 23657472) .E)) (.N 2105394 1617408 (.N 2105393 21945600 (.L 2105392 34380288) .E) (.N 2105409 7285248 (.L 2105408 35776512) .E))) (.N 2105632 118886400 (.N 2105616 55254528 (.N 2105601 36753840 (.L 2105600 18786816) (.L 2105602 20993280)) (.N 2105618 23330304 (.L 2105617 72671616) .E)) (.N 2105648 168293376 (.N 2105634 12206592 (.L 2105633 91956096) .E) (.N 2105650 1492992 (.L 2105649 59595264) .E)))) (.N 2105936 29859840 (.N 2105888 551393280 (.N 2105857 180072576 (.N 2105680 31518720 (.L 2105665 11197440) (.L 2105856 132544512)) (.N 2105873 274587264 (.L 2105872 323467776) .E)) (.N 2105905 92565504 (.N 2105904 573253632 (.L 2105889 244325376) .E) (.N 2105921 5971968 (.L 2105920 277364736) .E))) (.N 2109456 1751040 (.N 2109442 4145472 (.N 2109441 3603456 (.L 2109440 622080) .E) (.N 2109444 0 (.L 2109443 926208) .E)) (.N 2109459 269568 (.N 2109458 4041216 (.L 2109457 6568704) .E) (.N 2109473 6985728 (.L 2109472 3456000) .E))))) (.N 2109985 54853632 (.N 2109729 25178112 (.N 2109699 1804032 (.N 2109696 5909760 (.N 2109489 2875392 (.L 2109488 4078080) (.L 2109504 1935360)) (.N 2109698 16316928 (.L 2109697 22321152) .E)) (.N 2109714 11038464 (.N 2109713 32329728 (.L 2109712 14146560) .E) (.N 2109728 22855680 (.L 2109715 248832) .E))) (.N 2109953 103956480 (.N 2109745 6303744 (.N 2109744 20736000 (.L 2109730 2115072) .E) (.N 2109952 42923520 (.L 2109760 6635520) .E)) (.N 2109969 110721024 (.N 2109968 83404800 (.L 2109954 43400448) .E) (.N 2109984 102666240 (.L 2109970 16920576) .E)))) (.N 2113795 248832 (.N 2113539 179712 (.N 2110016 9953280 (.N 2110000 63037440 (.L 2109986 995328) (.L 2110001 5971968)) (.N 2113538 1022976 (.L 2113537 552960) .E)) (.N 2113569 322560 (.N 2113554 479232 (.L 2113553 679680) .E) (.N 2113794 3815424 (.L 2113793 3617280) .E))) (.N 2114051 0 (.N 2113825 1105920 (.N 2113810 1050624 (.L 2113809 3456000) .E) (.N 2114050 8626176 (.L 2114049 16081920) .E)) (.N 2114081 1658880 (.N 2114066 995328 (.L 2114065 10506240) .E) (.N 2117890 0 (.L 2117634 0) .E)))))) (.N 2167105 203420160 (.N 2166786 25139616 (.N 2162784 601344000 (.N 2162736 384074352 (.N 2162705 52154304 (.N 2162689 15672096 (.L 2162688 9146520) (.L 2162704 39976056)) (.N 2162721 131720640 (.L 2162720 141133968) .E)) (.N 2162753 253214208 (.N 2162752 750857472 (.L 2162737 233247744) .E) (.N 2162769 128977920 (.L 2162768 938822400) .E))) (.N 2163008 2846257920 (.N 2162960 284532912 (.N 2162800 113218560 (.L 2162785 14929920) (.L 2162944 75132360)) (.N 2162992 1883768832 (.L 2162976 848820240) .E)) (.N 2163056 69672960 (.N 2163040 956759040 (.L 2163024 2514862080) .E) (.N 2166785 28609992 (.L 2166784 10668672) .E)))) (.N 2166864 277585920 (.N 2166832 255439872 (.N 2166816 118520064 (.N 2166801 78669000 (.L 2166800 40243968) (.L 2166802 45291264)) (.N 2166818 49957632 (.L 2166817 155484864) .E)) (.N 2166848 362520576 (.N 2166834 25795584 (.L 2166833 196655040) .E) (.N 2166850 2985984 (.L 2166849 127443456) .E))) (.N 2167057 387251136 (.N 2167040 88122240 (.N 2166880 69672960 (.L 2166865 24261120) .E) (.N 2167056 284631552 (.L 2167041 172667016) .E)) (.N 2167088 1189306368 (.N 2167073 591604416 (.L 2167072 695920896) .E) (.N 2167104 1241726976 (.L 2167089 528747264) .E))))) (.N 2171152 98530560 (.N 2170913 72907776 (.N 2170883 7755264 (.N 2170880 4199040 (.N 2167121 14929920 (.L 2167120 607150080) (.L 2167136 69672960)) (.N 2170882 28429056 (.L 2170881 22985856) .E)) (.N 2170898 37221120 (.N 2170897 50434560 (.L 2170896 13530240) .E) (.N 2170912 32486400 (.L 2170899 4299264) .E))) (.N 2170944 48660480 (.N 2170928 52807680 (.N 2170915 497664 (.L 2170914 24827904) .E) (.N 2170930 4852224 (.L 2170929 56954880) .E)) (.N 2171136 36236160 (.N 2170960 16588800 (.L 2170945 14598144) .E) (.N 2171138 109363968 (.L 2171137 135527040) .E)))) (.N 2174978 12091392 (.N 2171185 125743104 (.N 2171169 251458560 (.N 2171154 101011968 (.L 2171153 236077056) (.L 2171168 191877120)) (.N 2171184 237358080 (.L 2171170 39937536) .E)) (.N 2171201 14929920 (.N 2171200 147640320 (.L 2171186 2985984) .E) (.N 2174977 5829120 (.L 2171216 24883200) .E))) (.N 2175009 9308160 (.N 2174993 9792000 (.N 2174980 0 (.L 2174979 3587328) .E) (.N 2174995 808704 (.L 2174994 10211328) .E)) (.N 2175233 34168320 (.N 2175025 3317760 (.L 2175010 2764800) .E) (.N 2175235 6034176 (.L 2175234 42780672) .E))))))) (.N 3153953 108684288 (.N 2236449 100177920 (.N 2228336 139345920 (.N 2228225 120479328 (.N 2179075 331776 (.N 2175266 2985984 (.N 2175251 497664 (.L 2175250 23113728) (.L 2175265 28200960)) (.N 2179074 1198080 (.L 2175281 4976640) .E)) (.N 2179331 497664 (.N 2179330 3594240 (.L 2179090 552960) .E) (.N 2228224 45748224 (.L 2179346 829440) .E))) (.N 2228288 2489757696 (.N 2228257 811065600 (.N 2228241 362458656 (.L 2228240 185223168) (.L 2228256 597851136)) (.N 2228273 1234839168 (.L 2228272 1459980288) .E)) (.N 2228305 418037760 (.N 2228304 2588958720 (.L 2228289 1097432064) .E) (.N 2228321 29859840 (.L 2228320 1254113280) .E)))) (.N 2232384 512040960 (.N 2232352 214272000 (.N 2232336 78981120 (.N 2232321 118291968 (.L 2232320 22394880) (.L 2232322 151641792)) (.N 2232338 236971008 (.L 2232337 293096448) .E)) (.N 2232368 415964160 (.N 2232354 215336448 (.L 2232353 507267072) .E) (.N 2232370 83607552 (.L 2232369 535597056) .E))) (.N 2236417 40055040 (.N 2232400 315187200 (.N 2232386 5971968 (.L 2232385 263430144) .E) (.N 2232416 49766400 (.L 2232401 29859840) .E)) (.N 2236433 79603200 (.N 2236419 32431104 (.L 2236418 88197120) .E) (.N 2236435 13934592 (.L 2236434 98168832) .E))))) (.N 3149856 136235520 (.N 3145744 36924984 (.N 2240515 6303744 (.N 2236466 5971968 (.N 2236451 995328 (.L 2236450 50208768) (.L 2236465 63037440)) (.N 2240514 14837760 (.L 2236481 9953280) .E)) (.N 2240531 995328 (.N 2240530 10506240 (.L 2240516 0) .E) (.N 2244611 0 (.L 2240546 1658880) .E))) (.N 3145840 339655680 (.N 3145792 887169024 (.N 3145776 407878416 (.L 3145760 138546720) .E) (.N 3145824 1071843840 (.L 3145808 1296103680) .E)) (.N 3149825 28329912 (.N 3149824 10690560 (.L 3145856 0) .E) (.N 3149841 84149496 (.L 3149840 42827904) .E)))) (.N 3150112 777309696 (.N 3149905 72783360 (.N 3149888 536150016 (.N 3149872 325617408 (.L 3149857 184740480) (.L 3149873 272507328)) (.N 3149904 520888320 (.L 3149889 227556864) .E)) (.N 3149936 0 (.N 3149921 0 (.L 3149920 209018880) .E) (.N 3150096 294573312 (.L 3150080 85966848) .E))) (.N 3153921 26790912 (.N 3150160 1119744000 (.N 3150144 1788604416 (.L 3150128 1473168384) .E) (.N 3153920 4976640 (.L 3150176 209018880) .E)) (.N 3153937 64996992 (.N 3153936 17262720 (.L 3153922 34337088) .E) (.N 3153952 45722880 (.L 3153938 52061184) .E)))))) (.N 3211280 179343360 (.N 3158034 19464192 (.N 3154192 119543040 (.N 3153986 0 (.N 3153970 14556672 (.N 3153968 85432320 (.L 3153954 44520192) (.L 3153969 107329536)) (.N 3153985 43794432 (.L 3153984 97873920) .E)) (.N 3154016 0 (.N 3154001 0 (.L 3154000 49766400) .E) (.N 3154177 153404928 (.L 3154176 40919040) .E))) (.N 3154241 44789760 (.N 3154224 364538880 (.N 3154208 256400640 (.L 3154193 295446528) (.L 3154209 364870656)) (.N 3154240 283668480 (.L 3154225 232906752) .E)) (.N 3158018 18579456 (.N 3158017 8398080 (.L 3154256 74649600) .E) (.N 3158033 16104960 (.L 3158019 6594048) .E)))) (.N 3158306 8957952 (.N 3158081 0 (.N 3158051 0 (.N 3158049 18938880 (.L 3158035 2426112) (.L 3158050 8294400)) (.N 3158066 0 (.L 3158065 9953280) .E)) (.N 3158289 68428800 (.N 3158274 63700992 (.L 3158273 46759680) .E) (.N 3158305 54743040 (.L 3158290 43296768) .E))) (.N 3162131 0 (.N 3162115 995328 (.N 3162114 2626560 (.L 3158321 14929920) .E) (.N 3162130 1658880 (.L 3162116 0) .E)) (.N 3162371 1492992 (.N 3162370 7464960 (.L 3162146 0) .E) (.N 3166211 0 (.L 3162386 2488320) .E))))) (.N 3219490 92565504 (.N 3215408 548778240 (.N 3215360 23592960 (.N 3211344 3702620160 (.N 3211312 1618444800 (.L 3211296 614078208) (.L 3211328 3061048320)) (.N 3211376 418037760 (.L 3211360 2299207680) .E)) (.N 3215377 327234816 (.N 3215376 88012800 (.L 3215361 122615424) .E) (.N 3215393 626890752 (.L 3215392 256608000) .E))) (.N 3215456 149299200 (.N 3215425 483729408 (.N 3215424 776355840 (.L 3215409 768393216) .E) (.N 3215441 89579520 (.L 3215440 597196800) .E)) (.N 3219473 105909120 (.N 3219458 110937600 (.L 3219457 48574080) .E) (.N 3219489 152616960 (.L 3219474 142000128) .E)))) (.N 4198464 1000304640 (.N 3223571 2985984 (.N 3223554 23224320 (.N 3219506 17915904 (.L 3219505 119439360) (.L 3219521 29859840)) (.N 3223570 19906560 (.L 3223555 11943936) .E)) (.N 4198416 89948160 (.N 3227651 0 (.L 3223586 4976640) .E) (.N 4198448 639083520 (.L 4198432 277585920) .E))) (.N 4202545 179159040 (.N 4202497 53084160 (.N 4198496 298598400 (.L 4198480 895795200) .E) (.N 4202529 197406720 (.L 4202513 124208640) .E)) (.N 4206610 29859840 (.N 4206594 30689280 (.L 4202561 59719680) .E) (.N 4210691 0 (.L 4206626 9953280) .E)))))))))
def bst11 : BST := .N 1065216 322560 bst11L bst11R
def bst12L : BST := (.N 131602 3227904 (.N 65552 109472 (.N 4624 925536 (.N 576 1587840 (.N 274 17568 (.N 34 5328 (.N 17 16176 (.N 3 288 (.N 2 2664 (.L 1 5392) .E) (.L 16 15936)) (.N 32 47808 (.N 19 288 (.L 18 5328) .E) (.L 33 32352))) (.N 257 35392 (.N 64 95616 (.N 49 32352 (.L 48 95616) .E) (.L 256 35216)) (.N 272 124928 (.N 259 576 (.L 258 11448) .E) (.L 273 90000)))) (.N 514 36720 (.N 304 558336 (.N 289 147648 (.N 288 326976 (.L 275 288) .E) (.L 290 12240)) (.N 512 268208 (.N 320 462720 (.L 305 115296) .E) (.L 513 192000))) (.N 545 496704 (.N 530 38304 (.N 529 396000 (.L 528 822976) .E) (.L 544 1814976)) (.N 560 2513280 (.L 546 13824) (.L 561 266112))))) (.N 4113 18896 (.N 1024 9177600 (.N 800 7888320 (.N 784 4444416 (.N 769 827520 (.L 768 1728336) .E) (.L 785 1294560)) (.N 817 300672 (.N 816 8236800 (.L 801 1099008) .E) (.L 832 3473280))) (.N 4096 5392 (.N 1072 17542656 (.N 1056 25244928 (.L 1040 18932736) .E) (.L 1088 3649536)) (.N 4099 648 (.N 4098 5824 (.L 4097 9448) .E) (.L 4112 16176)))) (.N 4369 110848 (.N 4352 50800 (.N 4129 18896 (.N 4128 32352 (.L 4114 5824) .E) (.L 4144 32352)) (.N 4355 1512 (.N 4354 26624 (.L 4353 64872) .E) (.L 4368 136224))) (.N 4608 399328 (.N 4385 91952 (.N 4384 240096 (.L 4370 20800) .E) (.L 4400 207744)) (.N 4610 89408 (.L 4609 360240) (.L 4611 1728)))))) (.N 8736 301568 (.N 5153 705024 (.N 4881 1627200 (.N 4656 955392 (.N 4640 1370880 (.N 4626 47808 (.L 4625 498784) .E) (.L 4641 314880)) (.N 4866 196992 (.N 4865 1561776 (.L 4864 2590560) .E) (.L 4880 4995072))) (.N 5120 13550208 (.N 4897 682560 (.N 4896 5877504 (.L 4882 53568) .E) (.L 4912 3011328)) (.N 5137 3435264 (.N 5136 20670336 (.L 5121 4972032) .E) (.L 5152 17830656)))) (.N 8450 14496 (.N 8208 5328 (.N 8193 5824 (.N 8192 2664 (.L 5168 5785344) .E) (.L 8194 2912)) (.N 8448 29752 (.N 8224 5328 (.L 8209 5824) .E) (.L 8449 44096))) (.N 8705 253824 (.N 8480 48848 (.N 8465 38272 (.L 8464 54176) .E) (.L 8704 253808)) (.N 8720 399264 (.L 8706 49088) (.L 8721 177280))))) (.N 12800 50112 (.N 9232 8593920 (.N 8977 554880 (.N 8962 101952 (.N 8961 1086720 (.L 8960 1689648) .E) (.L 8976 2181504)) (.N 9217 3256320 (.N 9216 8659968 (.L 8992 1276800) .E) (.L 9218 96768))) (.N 12304 288 (.N 12288 288 (.N 9248 3486720 (.L 9233 1036800) .E) (.L 12289 648)) (.N 12545 6792 (.L 12544 4896) (.L 12560 4608)))) (.N 16640 0 (.N 13072 236736 (.N 13056 359424 (.N 12816 40896 (.L 12801 44160) .E) (.L 13057 189504)) (.N 13328 891648 (.N 13313 499968 (.L 13312 1838592) .E) (.L 16384 0))) (.N 65537 53520 (.N 17408 0 (.N 17152 0 (.L 16896 0) .E) (.L 65536 30064)) (.N 65539 5904 (.L 65538 36072) (.L 65540 0))))))) (.N 70402 1385856 (.N 66321 11019456 (.N 65826 113616 (.N 65792 268248 (.N 65569 245536 (.N 65555 4608 (.N 65554 60496 (.L 65553 141664) .E) (.L 65568 296064)) (.N 65585 207744 (.N 65584 527424 (.L 65570 48848) .E) (.L 65600 462720))) (.N 65809 789632 (.N 65795 12816 (.N 65794 158904 (.L 65793 353680) .E) (.L 65808 861920)) (.N 65824 2017248 (.N 65811 5184 (.L 65810 204064) .E) (.L 65825 1112032)))) (.N 66080 10928640 (.N 66049 1913280 (.N 65856 2148672 (.N 65841 720384 (.L 65840 3026880) .E) (.L 66048 2031808)) (.N 66065 3440096 (.N 66064 5604736 (.L 66050 519408) .E) (.L 66066 451872))) (.N 66112 6853632 (.N 66096 13061760 (.N 66082 129024 (.L 66081 3658560) .E) (.L 66097 1588032)) (.N 66305 8154432 (.L 66304 12852672) (.L 66320 29415360))))) (.N 69891 15912 (.N 69648 68304 (.N 66368 13416192 (.N 66352 39999744 (.N 66337 7808832 (.L 66336 45470016) .E) (.L 66353 1679616)) (.N 69634 44096 (.N 69633 57624 (.L 69632 24544) .E) (.L 69635 6792))) (.N 69680 115296 (.N 69664 125952 (.N 69650 38272 (.L 69649 103600) .E) (.L 69665 91952)) (.N 69889 395896 (.L 69888 237216) (.L 69890 200768)))) (.N 70147 17856 (.N 69921 431504 (.N 69906 133504 (.N 69905 600000 (.L 69904 583840) .E) (.L 69920 933376)) (.N 70145 2151952 (.N 70144 1857568 (.L 69936 720384) .E) (.L 70146 657792))) (.N 70177 1378688 (.N 70162 292608 (.N 70161 2596256 (.L 70160 3897408) .E) (.L 70176 5129536)) (.N 70400 11714784 (.L 70192 3085632) (.L 70401 8942352)))))) (.N 78352 46656 (.N 74241 934976 (.N 73744 12816 (.N 70433 2676672 (.N 70418 304128 (.N 70417 7922496 (.L 70416 20072832) .E) (.L 70432 20394048)) (.N 73729 22096 (.N 73728 6696 (.L 70448 8583552) .E) (.L 73730 14496))) (.N 73986 71040 (.N 73984 78840 (.N 73760 12240 (.L 73745 20800) .E) (.L 73985 167888)) (.N 74016 113616 (.N 74001 133504 (.L 74000 135072) .E) (.L 74240 675504)))) (.N 74528 2567808 (.N 74496 4358448 (.N 74257 579648 (.N 74256 980640 (.L 74242 228352) .E) (.L 74272 671616)) (.N 74512 5056128 (.N 74498 428544 (.L 74497 3735744) .E) (.L 74513 1617792))) (.N 78081 15912 (.N 77840 288 (.N 77825 1512 (.L 77824 288) .E) (.L 78080 5472)) (.N 78336 57024 (.L 78096 5184) (.L 78337 99072))))) (.N 131328 1380064 (.N 131089 868800 (.N 131073 366432 (.N 78608 255744 (.N 78593 392256 (.L 78592 395712) .E) (.L 131072 153680)) (.N 131076 0 (.N 131075 68064 (.L 131074 315520) .E) (.L 131088 516544))) (.N 131106 301568 (.N 131104 1276416 (.N 131091 40896 (.L 131090 454656) .E) (.L 131105 1323200)) (.N 131121 955392 (.L 131120 2049024) (.L 131136 1587840)))) (.N 131362 671616 (.N 131345 4745120 (.N 131331 151200 (.N 131330 1382464 (.L 131329 2399168) .E) (.L 131344 4054848)) (.N 131360 8552768 (.N 131347 46656 (.L 131346 1507200) .E) (.L 131361 5767040))) (.N 131585 12650176 (.N 131392 6853632 (.N 131377 3085632 (.L 131376 11323008) .E) (.L 131584 10295040)) (.N 131600 25640192 (.L 131586 4436736) (.L 131601 19852480)))))))) (.N 1048834 165184 (.N 196881 19066560 (.N 139266 49088 (.N 135427 99072 (.N 135171 44160 (.N 131633 6099840 (.N 131618 714240 (.N 131617 17785856 (.L 131616 44225408) .E) (.L 131632 45286656)) (.N 135169 243232 (.N 135168 69984 (.L 131648 19236864) .E) (.L 135170 235264))) (.N 135201 314880 (.N 135186 177280 (.N 135185 398080 (.L 135184 183168) .E) (.L 135200 315072)) (.N 135425 1648608 (.N 135424 693504 (.L 135216 266112) .E) (.L 135426 1041088)))) (.N 135683 101376 (.N 135457 1378688 (.N 135442 579648 (.N 135441 2227584 (.L 135440 1581984) .E) (.L 135456 2308608)) (.N 135681 8584448 (.N 135680 5372352 (.L 135472 1588032) .E) (.L 135682 3214336))) (.N 135713 3897856 (.N 135698 1141632 (.N 135697 8973824 (.L 135696 10251072) .E) (.L 135712 11962368)) (.N 139264 8064 (.L 135728 6099840) (.L 139265 53856))))) (.N 196609 1701312 (.N 139776 857088 (.N 139521 404064 (.N 139296 13824 (.N 139281 47808 (.L 139280 14976) .E) (.L 139520 100224)) (.N 139537 292608 (.N 139536 163584 (.L 139522 228352) .E) (.L 139552 129024))) (.N 139808 714240 (.N 139792 1158912 (.N 139778 664064 (.L 139777 2123136) .E) (.L 139793 1141632)) (.N 143873 101376 (.N 143617 17856 (.L 143361 1728) .E) (.L 196608 486576)))) (.N 196642 1276800 (.N 196625 3644544 (.N 196612 0 (.N 196611 501696 (.L 196610 1876032) .E) (.L 196624 1526400)) (.N 196640 3480192 (.N 196627 236736 (.L 196626 2340480) .E) (.L 196641 4900608))) (.N 196865 10867584 (.N 196672 3473280 (.N 196657 3011328 (.L 196656 5069952) .E) (.L 196864 4392000)) (.N 196867 1086912 (.L 196866 7954752) (.L 196880 11880576)))))) (.N 262148 0 (.N 200961 4254336 (.N 200705 646272 (.N 196898 2567808 (.N 196896 22669632 (.N 196883 255744 (.L 196882 7322496) .E) (.L 196897 19867008)) (.N 196928 13416192 (.N 196913 8583552 (.L 196912 26417664) .E) (.L 200704 95040))) (.N 200722 554880 (.N 200720 236736 (.N 200707 189504 (.L 200706 849408) .E) (.L 200721 969408)) (.N 200752 300672 (.N 200737 682560 (.L 200736 383616) .E) (.L 200960 965952)))) (.N 204802 101952 (.N 200978 1617792 (.N 200976 2059776 (.N 200963 392256 (.L 200962 3542784) .E) (.L 200977 5114880)) (.N 201008 1679616 (.N 200993 2676672 (.L 200992 2754432) .E) (.L 204801 63936))) (.N 262144 728064 (.N 205058 428544 (.N 205057 464832 (.L 204817 53568) .E) (.L 205073 304128)) (.N 262146 7360512 (.L 262145 4890240) (.L 262147 2407680))))) (.N 1048577 56848 (.N 262208 3649536 (.N 262176 4561920 (.N 262162 7925760 (.N 262161 9500544 (.L 262160 2151936) .E) (.L 262163 891648)) (.N 262192 6054912 (.N 262178 3486720 (.L 262177 11245824) .E) (.L 262193 5785344))) (.N 266258 1036800 (.N 266243 499968 (.N 266242 1852416 (.L 266241 822528) .E) (.L 266257 1133568)) (.N 270338 96768 (.L 266273 705024) (.L 1048576 32264)))) (.N 1048611 1728 (.N 1048594 78648 (.N 1048592 131256 (.N 1048579 6120 (.L 1048578 38240) .E) (.L 1048593 173872)) (.N 1048609 379952 (.N 1048608 415552 (.L 1048595 6336) .E) (.L 1048610 96800))) (.N 1048641 306624 (.N 1048626 47952 (.N 1048625 514368 (.L 1048624 950592) .E) (.L 1048640 1373760)) (.N 1048832 279392 (.L 1048656 911040) (.L 1048833 367776))))))) (.N 1053488 24794496 (.N 1052704 273936 (.N 1049137 3630528 (.N 1048896 5937792 (.N 1048865 1661072 (.N 1048850 258000 (.N 1048849 943552 (.L 1048848 997456) .E) (.L 1048864 2712352)) (.N 1048881 1695744 (.N 1048880 5169216 (.L 1048866 215136) .E) (.L 1048882 53568))) (.N 1049104 6327360 (.N 1049088 2070816 (.N 1048912 2878080 (.L 1048897 668736) .E) (.L 1049089 1958640)) (.N 1049121 5340288 (.N 1049120 14280000 (.L 1049105 4034176) .E) (.L 1049136 21572928)))) (.N 1052672 34656 (.N 1049360 32655168 (.N 1049168 5598720 (.N 1049153 705024 (.L 1049152 18208512) .E) (.L 1049344 12897984)) (.N 1049408 35188992 (.N 1049392 64907136 (.L 1049376 58365312) .E) (.L 1049424 4976640))) (.N 1052688 114080 (.N 1052675 14784 (.N 1052674 70816 (.L 1052673 83056) .E) (.L 1052676 0)) (.N 1052690 97536 (.L 1052689 191544) (.L 1052691 7992))))) (.N 1052992 1302144 (.N 1052944 900000 (.N 1052736 306624 (.N 1052720 421920 (.N 1052706 59264 (.L 1052705 279488) .E) (.L 1052721 187536)) (.N 1052930 309760 (.N 1052929 544336 (.L 1052928 312824) .E) (.L 1052931 32832))) (.N 1052961 1211648 (.N 1052947 8928 (.N 1052946 321216 (.L 1052945 1045568) .E) (.L 1052960 1842224)) (.N 1052976 2329152 (.L 1052962 128448) (.L 1052977 592608)))) (.N 1053232 9268800 (.N 1053201 4363696 (.N 1053186 991680 (.N 1053185 2868928 (.L 1053184 2340240) .E) (.L 1053200 5703392)) (.N 1053217 3707840 (.N 1053216 9528320 (.L 1053202 683136) .E) (.L 1053218 133632))) (.N 1053456 28385088 (.N 1053440 14302512 (.N 1053248 3578880 (.L 1053233 1143936) .E) (.L 1053441 11702784)) (.N 1053472 36497472 (.L 1053457 13074912) (.L 1053473 7103808)))))) (.N 1057568 8145792 (.N 1057056 444960 (.N 1056800 60192 (.N 1056770 48416 (.N 1056768 14400 (.N 1053504 5474304 (.L 1053489 995328) .E) (.L 1056769 51080)) (.N 1056785 80064 (.N 1056784 36504 (.L 1056771 8160) .E) (.L 1056786 33920))) (.N 1057026 212224 (.N 1057024 145152 (.N 1056816 47952 (.L 1056801 59264) .E) (.L 1057025 347112)) (.N 1057041 446272 (.N 1057040 320112 (.L 1057027 16992) .E) (.L 1057042 107264)))) (.N 1057312 2309760 (.N 1057282 645632 (.N 1057280 1135296 (.N 1057072 283392 (.L 1057057 253504) .E) (.L 1057281 1804480)) (.N 1057297 1781440 (.N 1057296 2090160 (.L 1057283 16128) .E) (.L 1057298 202752))) (.N 1057538 1202688 (.N 1057536 6898176 (.N 1057328 1071360 (.L 1057313 694784) .E) (.L 1057537 6909504)) (.N 1057553 4738944 (.L 1057552 10065600) (.L 1057554 165888))))) (.N 1061393 178560 (.N 1061121 71136 (.N 1060866 8160 (.N 1060864 1152 (.N 1057584 2363904 (.L 1057569 1036800) .E) (.L 1060865 9504)) (.N 1060896 1728 (.N 1060881 7992 (.L 1060880 2016) .E) (.L 1061120 16128))) (.N 1061376 145152 (.N 1061137 47232 (.N 1061136 24768 (.L 1061122 36480) .E) (.L 1061152 17856)) (.N 1061378 98304 (.L 1061377 372096) (.L 1061392 183744)))) (.N 1065473 0 (.N 1061648 891648 (.N 1061633 1321920 (.N 1061632 919296 (.L 1061408 101376) .E) (.L 1061634 124416)) (.N 1064961 0 (.N 1061664 331776 (.L 1061649 393984) .E) (.L 1065217 0))) (.N 1114115 86184 (.N 1114113 425576 (.N 1114112 178672 (.L 1065729 0) .E) (.L 1114114 377920)) (.N 1114129 1169760 (.L 1114128 670368) (.L 1114130 676608)))))))))
def bst12R : BST := (.N 2105347 102912 (.N 1183760 453312 (.N 1122304 18432 (.N 1118210 415360 (.N 1114416 20716800 (.N 1114192 2878080 (.N 1114160 3986016 (.N 1114146 703488 (.N 1114145 2257392 (.L 1114144 1936768) .E) (.L 1114147 17856)) (.N 1114176 5079168 (.N 1114162 283392 (.L 1114161 2632608) .E) (.L 1114177 1302144))) (.N 1114385 6192416 (.N 1114370 1621056 (.N 1114369 2712504 (.L 1114368 1540464) .E) (.L 1114384 5026240)) (.N 1114401 9483600 (.N 1114400 12313344 (.L 1114386 2184576) .E) (.L 1114402 1516032)))) (.N 1114656 61519936 (.N 1114448 8037120 (.N 1114432 20373120 (.N 1114418 304128 (.L 1114417 8144256) .E) (.L 1114433 2571264)) (.N 1114640 30798400 (.N 1114625 14044752 (.L 1114624 11165280) .E) (.L 1114641 25406144))) (.N 1114689 2322432 (.N 1114673 15852672 (.N 1114672 79844160 (.L 1114657 28671360) .E) (.L 1114688 55117824)) (.N 1118208 107136 (.L 1114704 12648960) (.L 1118209 379168))))) (.N 1118483 50688 (.N 1118256 1030752 (.N 1118226 498624 (.N 1118224 329760 (.N 1118212 0 (.L 1118211 107712) .E) (.L 1118225 792112)) (.N 1118241 1026016 (.N 1118240 733104 (.L 1118227 47232) .E) (.L 1118242 253504))) (.N 1118466 1755904 (.N 1118464 975672 (.N 1118272 668736 (.L 1118257 592608) .E) (.L 1118465 2426368)) (.N 1118481 4144160 (.N 1118480 2589120 (.L 1118467 230976) .E) (.L 1118482 1547648)))) (.N 1118736 15772032 (.N 1118513 1663872 (.N 1118498 499968 (.N 1118497 4142176 (.L 1118496 4812048) .E) (.L 1118512 5394816)) (.N 1118721 12168736 (.N 1118720 7148304 (.L 1118528 2571264) .E) (.L 1118722 5295168))) (.N 1118754 442368 (.N 1118752 23260608 (.N 1118738 2989440 (.L 1118737 16024480) .E) (.L 1118753 11227904)) (.N 1118769 2612736 (.L 1118768 19149696) (.L 1118784 5764608)))))) (.N 1179648 606672 (.N 1122816 1499904 (.N 1122560 193536 (.N 1122321 192240 (.N 1122307 36480 (.N 1122306 172672 (.L 1122305 132552) .E) (.L 1122320 44928)) (.N 1122337 128448 (.N 1122336 70848 (.L 1122322 107264) .E) (.L 1122352 53568))) (.N 1122577 1015488 (.N 1122563 71424 (.N 1122562 714112 (.L 1122561 877032) .E) (.L 1122576 403200)) (.N 1122593 499968 (.N 1122592 522432 (.L 1122578 305536) .E) (.L 1122608 304128)))) (.N 1126401 10656 (.N 1122833 3632256 (.N 1122819 55296 (.N 1122818 1948672 (.L 1122817 4265280) .E) (.L 1122832 2545920)) (.N 1122849 1133568 (.N 1122848 2520576 (.L 1122834 476928) .E) (.L 1122864 995328))) (.N 1126673 50688 (.N 1126657 77472 (.N 1126417 8928 (.L 1126402 16992) .E) (.L 1126658 71424)) (.N 1126914 172800 (.L 1126913 368640) (.L 1126929 165888))))) (.N 1179905 13094176 (.N 1179682 3362176 (.N 1179665 5265216 (.N 1179651 729792 (.N 1179650 2462016 (.L 1179649 2120800) .E) (.L 1179664 2118240)) (.N 1179680 5627520 (.N 1179667 527040 (.L 1179666 3848576) .E) (.L 1179681 8982656))) (.N 1179712 11746944 (.N 1179697 8960640 (.N 1179696 10469952 (.L 1179683 101376) .E) (.L 1179698 1071360)) (.N 1179728 5598720 (.L 1179713 3578880) (.L 1179904 5196384)))) (.N 1179954 995328 (.N 1179936 34411392 (.N 1179921 26538432 (.N 1179920 15568992 (.L 1179906 10193920) .E) (.L 1179922 11754816)) (.N 1179952 50846400 (.N 1179938 6634368 (.L 1179937 34989440) .E) (.L 1179953 24582528))) (.N 1183745 1071936 (.N 1179984 12648960 (.N 1179969 5764608 (.L 1179968 41948928) .E) (.L 1183744 155520)) (.N 1183747 513984 (.L 1183746 1609408) (.L 1183748 0))))))) (.N 2097186 1035264 (.N 1245185 6450624 (.N 1184034 1133568 (.N 1184000 1432512 (.N 1183777 2340288 (.N 1183763 178560 (.N 1183762 1678720 (.L 1183761 2039328) .E) (.L 1183776 943488)) (.N 1183793 1143936 (.N 1183792 1219968 (.L 1183778 694784) .E) (.L 1183808 705024))) (.N 1184017 9975168 (.N 1184003 1022400 (.N 1184002 6373120 (.L 1184001 6592320) .E) (.L 1184016 3536640)) (.N 1184032 5993856 (.N 1184019 165888 (.L 1184018 4668288) .E) (.L 1184033 8433216)))) (.N 1188097 1040256 (.N 1187842 372672 (.N 1184064 2322432 (.N 1184049 2612736 (.L 1184048 5923584) .E) (.L 1187841 164736)) (.N 1187858 202752 (.N 1187857 222912 (.L 1187843 98304) .E) (.L 1187873 133632))) (.N 1188129 442368 (.N 1188113 1082880 (.N 1188099 172800 (.L 1188098 1393920) .E) (.L 1188114 476928)) (.N 1192194 55296 (.L 1191938 16128) (.L 1245184 964800))))) (.N 1249283 1483776 (.N 1245219 331776 (.N 1245202 14008704 (.N 1245200 3162816 (.N 1245187 3893184 (.L 1245186 10341888) .E) (.L 1245201 14480640)) (.N 1245217 21705408 (.N 1245216 7779456 (.L 1245203 2294784) .E) (.L 1245218 10019328))) (.N 1245249 5474304 (.N 1245234 2363904 (.N 1245233 18123264 (.L 1245232 13115520) .E) (.L 1245248 12856320)) (.N 1249281 1432512 (.L 1245264 4976640) (.L 1249282 3689280)))) (.N 1253394 165888 (.N 1249313 2502144 (.N 1249298 3290112 (.N 1249297 2486592 (.L 1249284 0) .E) (.L 1249299 393984)) (.N 1253378 359424 (.N 1249329 995328 (.L 1249314 1036800) .E) (.L 1253379 124416))) (.N 2097169 1326448 (.N 2097154 388000 (.N 2097153 435520 (.L 2097152 184680) .E) (.L 2097168 750736)) (.N 2097184 2412944 (.L 2097170 796160) (.L 2097185 2966272)))))) (.N 2101281 1914688 (.N 2097488 23239680 (.N 2097408 1549368 (.N 2097217 3502848 (.N 2097202 663552 (.N 2097201 4384032 (.L 2097200 5778240) .E) (.L 2097216 9362688)) (.N 2097233 898560 (.N 2097232 8567040 (.L 2097218 96768) .E) (.L 2097248 2810880))) (.N 2097441 12227392 (.N 2097425 6894624 (.N 2097424 5464544 (.L 2097409 2729216) .E) (.L 2097440 14857296)) (.N 2097472 36276480 (.N 2097457 13330944 (.L 2097456 29024256) .E) (.L 2097473 6870528)))) (.N 2101248 136080 (.N 2097696 72675968 (.N 2097664 11009520 (.N 2097504 4354560 (.L 2097489 829440) .E) (.L 2097680 32797472)) (.N 2097744 36495360 (.N 2097728 96605184 (.L 2097712 109615488) .E) (.L 2097760 2488320))) (.N 2101265 1166304 (.N 2101251 163008 (.N 2101250 557568 (.L 2101249 481160) .E) (.L 2101264 466128)) (.N 2101267 110592 (.L 2101266 841984) (.L 2101280 1204992))))) (.N 2101553 4832256 (.N 2101505 2975592 (.N 2101298 179712 (.N 2101296 2148768 (.N 2101283 16128 (.L 2101282 686720) .E) (.L 2101297 1777344)) (.N 2101328 898560 (.N 2101313 592128 (.L 2101312 2236032) .E) (.L 2101504 1174176))) (.N 2101536 7430400 (.N 2101521 5883328 (.N 2101520 3453408 (.L 2101506 2305856) .E) (.L 2101522 2563776)) (.N 2101538 1345536 (.L 2101537 7446976) (.L 2101552 10518336)))) (.N 2101793 19834112 (.N 2101760 8284032 (.N 2101569 912384 (.N 2101568 8011008 (.L 2101554 165888) .E) (.L 2101584 1969920)) (.N 2101777 22259008 (.N 2101776 20216736 (.L 2101761 14590784) .E) (.L 2101792 34462080))) (.N 2101840 1866240 (.N 2101824 17335296 (.N 2101809 7547904 (.L 2101808 35828352) .E) (.L 2101825 497664)) (.N 2105345 225216 (.L 2105344 31104) (.L 2105346 336768)))))))) (.N 2228256 10713600 (.N 2162944 5507640 (.N 2109442 63936 (.N 2105632 1142784 (.N 2105393 179712 (.N 2105363 29952 (.N 2105361 410544 (.N 2105360 87552 (.L 2105348 0) .E) (.L 2105362 328192)) (.N 2105378 113664 (.N 2105377 436608 (.L 2105376 172800) .E) (.L 2105392 203904))) (.N 2105603 200448 (.N 2105601 1395072 (.N 2105600 295488 (.L 2105408 96768) .E) (.L 2105602 1326976)) (.N 2105618 897536 (.N 2105617 2020608 (.L 2105616 707328) .E) (.L 2105619 27648)))) (.N 2105873 6920064 (.N 2105664 331776 (.N 2105648 1036800 (.N 2105634 172800 (.L 2105633 1573632) .E) (.L 2105649 393984)) (.N 2105858 3537408 (.N 2105857 6497280 (.L 2105856 2146176) .E) (.L 2105872 4170240))) (.N 2105904 3151872 (.N 2105889 3428352 (.N 2105888 5133312 (.L 2105874 1382400) .E) (.L 2105890 82944)) (.N 2105920 497664 (.L 2105905 373248) (.L 2109441 27648))))) (.N 2114050 0 (.N 2109729 55296 (.N 2109697 180864 (.N 2109458 29952 (.N 2109457 33984 (.L 2109443 14976) .E) (.L 2109473 16128)) (.N 2109713 172800 (.N 2109699 20736 (.L 2109698 238464) .E) (.L 2109714 65664))) (.N 2109970 62208 (.N 2109955 0 (.N 2109954 539136 (.L 2109953 804096) .E) (.L 2109969 525312)) (.N 2113538 0 (.L 2109985 82944) (.L 2113794 0)))) (.N 2162736 15964992 (.N 2162705 6356480 (.N 2162690 2747040 (.N 2162689 2312080 (.L 2162688 666792) .E) (.L 2162704 2515248)) (.N 2162721 12562880 (.N 2162720 7407504 (.L 2162706 4948992) .E) (.L 2162722 5465856))) (.N 2162754 331776 (.N 2162752 22657536 (.N 2162738 2833920 (.L 2162737 15893952) .E) (.L 2162753 10311936)) (.N 2162769 1969920 (.L 2162768 17349120) (.L 2162784 4354560)))))) (.N 2167074 3255552 (.N 2166803 472320 (.N 2163024 37946880 (.N 2162977 47873856 (.N 2162961 31320064 (.N 2162960 17789472 (.L 2162945 13963216) .E) (.L 2162976 43495056)) (.N 2163008 77607936 (.N 2162993 42854784 (.L 2162992 74331648) .E) (.L 2163009 16568064))) (.N 2166786 2301568 (.N 2166784 209952 (.N 2163040 4354560 (.L 2163025 1244160) .E) (.L 2166785 1436616)) (.N 2166801 3152160 (.N 2166800 676512 (.L 2166787 853056) .E) (.L 2166802 3012352)))) (.N 2166864 829440 (.N 2166832 2640384 (.N 2166818 2010880 (.N 2166817 4556736 (.L 2166816 1624320) .E) (.L 2166819 55296)) (.N 2166848 2433024 (.N 2166834 393984 (.L 2166833 3559680) .E) (.L 2166849 912384))) (.N 2167057 14754816 (.N 2167042 8870528 (.N 2167041 8470440 (.L 2167040 1811808) .E) (.L 2167056 4926528)) (.N 2167072 9593856 (.L 2167058 8199040) (.L 2167073 15716160))))) (.N 2171139 494208 (.N 2170884 0 (.N 2167105 933120 (.N 2167090 248832 (.N 2167089 7858944 (.L 2167088 11867904) .E) (.L 2167104 7382016)) (.N 2170882 755712 (.N 2170881 291456 (.L 2167120 1244160) .E) (.L 2170883 292224))) (.N 2170914 172800 (.N 2170899 65664 (.N 2170898 638208 (.L 2170897 489600) .E) (.L 2170913 465408)) (.N 2171137 1708416 (.L 2170929 165888) (.L 2171138 2673792)))) (.N 2175234 179712 (.N 2171170 186624 (.N 2171155 41472 (.N 2171154 1444608 (.L 2171153 2193408) .E) (.L 2171169 1410048)) (.N 2174979 20736 (.N 2174978 59904 (.L 2171185 248832) .E) (.L 2174994 27648))) (.N 2228226 12264896 (.N 2228224 1119744 (.N 2175250 41472 (.L 2175235 31104) .E) (.L 2228225 7393248)) (.N 2228241 18318528 (.L 2228240 3949056) (.L 2228242 19169536))))))) (.N 3150128 18226944 (.N 3145792 33509376 (.N 2232355 82944 (.N 2228305 1866240 (.N 2228274 6801408 (.N 2228272 20798208 (.N 2228258 17441792 (.L 2228257 31704192) .E) (.L 2228273 33474816)) (.N 2228290 497664 (.N 2228289 16464384 (.L 2228288 25602048) .E) (.L 2228304 15759360))) (.N 2232337 3980160 (.N 2232322 5512320 (.N 2232321 2002752 (.L 2228320 2488320) .E) (.L 2232323 2635008)) (.N 2232353 5008896 (.N 2232339 1133568 (.L 2232338 6135552) .E) (.L 2232354 3138048)))) (.N 2240515 0 (.N 2236419 393984 (.N 2232385 497664 (.N 2232370 373248 (.L 2232369 3151872) .E) (.L 2236418 741888)) (.N 2236435 62208 (.N 2236434 525312 (.L 2236420 0) .E) (.L 2236450 82944))) (.N 3145760 8514720 (.N 3145744 2676744 (.N 3145729 2289384 (.L 3145728 668160) .E) (.L 3145745 6800064)) (.N 3145776 20351088 (.L 3145761 14930880) (.L 3145777 22034880))))) (.N 3149842 4214784 (.N 3146032 92073024 (.N 3145825 0 (.N 3145809 5909760 (.N 3145808 32555520 (.L 3145793 18422784) .E) (.L 3145824 13063680)) (.N 3146000 18410832 (.N 3145984 5372928 (.L 3145840 0) .E) (.L 3146016 48581856))) (.N 3149825 1674432 (.N 3146080 13063680 (.N 3146064 69984000 (.L 3146048 111787776) .E) (.L 3149824 248832)) (.N 3149840 863136 (.L 3149826 2779872) (.L 3149841 4062312)))) (.N 3149904 2488320 (.N 3149873 6708096 (.N 3149858 3607296 (.N 3149857 6792768 (.L 3149856 2286144) .E) (.L 3149872 4271616)) (.N 3149889 2737152 (.N 3149888 4893696 (.L 3149874 1181952) .E) (.L 3149890 0))) (.N 3150096 5977152 (.N 3150080 2045952 (.N 3149920 0 (.L 3149905 0) .E) (.L 3150081 9587808)) (.N 3150112 12820032 (.L 3150097 18465408) (.L 3150113 22804416)))))) (.N 3211297 39180672 (.N 3154194 2706048 (.N 3153939 196992 (.N 3153921 419904 (.N 3150145 2799360 (.N 3150144 14183424 (.L 3150129 14556672) .E) (.L 3150160 3732480)) (.N 3153937 805248 (.N 3153923 536832 (.L 3153922 1161216) .E) (.L 3153938 1216512))) (.N 3153970 0 (.N 3153955 0 (.N 3153954 518400 (.L 3153953 946944) .E) (.L 3153969 497664)) (.N 3154178 3981312 (.N 3154177 2337984 (.L 3153985 0) .E) (.L 3154193 3421440)))) (.N 3158274 373248 (.N 3158019 62208 (.N 3154225 746496 (.N 3154210 559872 (.L 3154209 2737152) .E) (.L 3158018 131328)) (.N 3158035 0 (.N 3158034 82944 (.L 3158020 0) .E) (.L 3158050 0))) (.N 3211265 7663464 (.N 3162115 0 (.N 3158290 124416 (.L 3158275 93312) .E) (.L 3211264 1179648)) (.N 3211281 20452176 (.L 3211280 4400640) (.L 3211296 12830400))))) (.N 3219474 995328 (.N 3215377 5295456 (.N 3211344 29859840 (.N 3211328 38817792 (.N 3211313 48024576 (.L 3211312 27438912) .E) (.L 3211329 30233088)) (.N 3215361 2428704 (.N 3211360 7464960 (.L 3211345 5598720) .E) (.L 3215362 6933600))) (.N 3215410 1119744 (.N 3215394 5785344 (.N 3215393 7630848 (.L 3215378 8875008) .E) (.L 3215409 5971968)) (.N 3219458 1161216 (.L 3215425 1492992) (.L 3219459 746496)))) (.N 4198401 2654208 (.N 4194336 13879296 (.N 3223555 0 (.N 3219490 248832 (.L 3219475 186624) .E) (.L 4194320 4497408)) (.N 4194384 44789760 (.N 4194368 50015232 (.L 4194352 31954176) .E) (.L 4194400 14929920))) (.N 4202498 1534464 (.N 4198449 8957952 (.N 4198433 9870336 (.L 4198417 6210432) .E) (.L 4198465 2985984)) (.N 4202530 497664 (.L 4202514 1492992) (.L 4206595 0)))))))))
def bst12 : BST := .N 1114131 74736 bst12L bst12R
def bst13L : BST := (.N 266272 55296 (.N 74497 38400 (.N 9488 69120 (.N 4128 1104 (.N 514 48 (.N 257 888 (.N 18 24 (.N 16 1104 (.N 2 24 (.L 1 200) .E) (.L 17 400)) (.N 48 2208 (.N 33 400 (.L 32 2208) .E) (.L 256 2544))) (.N 288 10848 (.N 273 1376 (.N 272 6528 (.L 258 48) .E) (.L 274 24)) (.N 512 14384 (.N 304 8640 (.L 289 976) .E) (.L 513 2928)))) (.N 800 88704 (.N 560 21216 (.N 544 38496 (.N 529 3104 (.L 528 30096) .E) (.L 545 1152)) (.N 784 102096 (.N 769 6384 (.L 768 64128) .E) (.L 785 3456))) (.N 4096 552 (.N 1040 227520 (.N 1024 211968 (.L 816 25056) .E) (.L 1056 100224)) (.N 4112 1104 (.N 4098 48 (.L 4097 392) .E) (.L 4113 392))))) (.N 5136 283776 (.N 4624 37696 (.N 4369 1560 (.N 4354 120 (.N 4353 1952 (.L 4352 4360) .E) (.L 4368 7616)) (.N 4609 6944 (.N 4608 26464 (.L 4384 6512) .E) (.L 4610 144))) (.N 4880 130272 (.N 4864 121680 (.N 4640 24672 (.L 4625 3824) .E) (.L 4865 15936)) (.N 5120 402432 (.N 4896 56256 (.L 4881 4464) .E) (.L 5121 17856)))) (.N 8704 18224 (.N 8193 144 (.N 5392 293760 (.N 5376 856320 (.L 5152 58752) .E) (.L 8192 216)) (.N 8449 992 (.N 8448 2544 (.L 8208 216) .E) (.L 8464 2328))) (.N 8976 47616 (.N 8960 88320 (.N 8720 13568 (.L 8705 3904) .E) (.L 8961 8640)) (.N 9232 92160 (.N 9217 8064 (.L 9216 282624) .E) (.L 9472 529920)))))) (.N 66560 2087040 (.N 65808 57760 (.N 65539 0 (.N 13312 50688 (.N 12800 2736 (.N 12544 216 (.L 12288 0) .E) (.L 13056 16128)) (.N 65537 2600 (.N 65536 3536 (.L 13568 69120) .E) (.L 65538 464))) (.N 65569 3632 (.N 65554 368 (.N 65553 4416 (.L 65552 9504) .E) (.L 65568 16800)) (.N 65793 12056 (.N 65792 25328 (.L 65584 14592) .E) (.L 65794 1040)))) (.N 66065 36480 (.N 65840 55872 (.N 65824 83488 (.N 65810 432 (.L 65809 15792) .E) (.L 65825 9040)) (.N 66050 1152 (.N 66049 40976 (.L 66048 145024) .E) (.L 66064 266624))) (.N 66305 91248 (.N 66096 129792 (.N 66081 10752 (.L 66080 290880) .E) (.L 66304 643584)) (.N 66336 641856 (.N 66321 41184 (.L 66320 887520) .E) (.L 66352 139968))))) (.N 70176 116192 (.N 69889 14944 (.N 69634 496 (.N 69632 3192 (.N 66592 677376 (.L 66576 1906176) .E) (.L 69633 2912)) (.N 69664 5520 (.N 69649 2624 (.L 69648 5952) .E) (.L 69888 26936))) (.N 70144 165376 (.N 69905 10336 (.N 69904 42832 (.L 69890 1272) .E) (.L 69920 32656)) (.N 70160 208640 (.N 70146 1488 (.L 70145 52544) .E) (.L 70161 24064)))) (.N 73728 720 (.N 70432 232896 (.N 70416 676704 (.N 70401 114816 (.L 70400 739632) .E) (.L 70417 25344)) (.N 70672 1309440 (.N 70657 117504 (.L 70656 2290752) .E) (.L 70688 193536))) (.N 74000 8592 (.N 73984 9744 (.N 73744 720 (.L 73729 720) .E) (.L 73985 5088)) (.N 74256 49152 (.N 74241 19264 (.L 74240 71808) .E) (.L 74496 335040))))))) (.N 143872 8064 (.N 131857 279936 (.N 131328 176448 (.N 131072 23888 (.N 77824 0 (.N 74753 27648 (.N 74752 962304 (.L 74512 155328) .E) (.L 74768 239616)) (.N 78592 38016 (.N 78336 6768 (.L 78080 504) .E) (.L 78848 103680))) (.N 131089 33600 (.N 131075 0 (.N 131074 5232 (.L 131073 22624) .E) (.L 131088 58896)) (.N 131105 23104 (.N 131104 93984 (.L 131090 3248) .E) (.L 131120 71904)))) (.N 131585 356992 (.N 131346 3888 (.N 131344 362704 (.N 131330 12224 (.L 131329 106304) .E) (.L 131345 119232)) (.N 131376 257568 (.N 131361 54784 (.L 131360 460096) .E) (.L 131584 1005696))) (.N 131617 59520 (.N 131601 265344 (.N 131600 1630176 (.L 131586 13728) .E) (.L 131616 1505600)) (.N 131841 767616 (.N 131840 4314432 (.L 131632 525696) .E) (.L 131856 5094240))))) (.N 135712 369792 (.N 135425 81280 (.N 135170 3264 (.N 135168 12912 (.N 131888 456192 (.L 131872 2964864) .E) (.L 135169 15776)) (.N 135200 20064 (.N 135185 12896 (.L 135184 22944) .E) (.L 135424 116288))) (.N 135680 713696 (.N 135441 48032 (.N 135440 170656 (.L 135426 8192) .E) (.L 135456 116224)) (.N 135696 798848 (.N 135682 8448 (.L 135681 272320) .E) (.L 135697 99200)))) (.N 139521 17984 (.N 135968 585216 (.N 135952 2315904 (.N 135937 534144 (.L 135936 3026304) .E) (.L 135953 82944)) (.N 139280 1584 (.N 139265 2592 (.L 139264 1584) .E) (.L 139520 24192))) (.N 140032 791424 (.N 139777 61824 (.N 139776 181152 (.L 139536 20592) .E) (.L 139792 112896)) (.N 143360 0 (.N 140048 300672 (.L 140033 101376) .E) (.L 143616 576)))))) (.N 200992 264384 (.N 196912 808128 (.N 196641 104448 (.N 196611 0 (.N 196609 138240 (.N 196608 110976 (.L 144128 41472) .E) (.L 196610 38784)) (.N 196626 19200 (.N 196625 181824 (.L 196624 255456) .E) (.L 196640 373248))) (.N 196880 1577760 (.N 196865 641472 (.N 196864 843648 (.L 196656 252864) .E) (.L 196866 89664)) (.N 196896 1758336 (.N 196882 21312 (.L 196881 613440) .E) (.L 196897 220800)))) (.N 200705 60288 (.N 197137 1230336 (.N 197122 93312 (.N 197121 2045568 (.L 197120 4719936) .E) (.L 197136 6722112)) (.N 197168 1299456 (.N 197153 193536 (.L 197152 5134464) .E) (.L 200704 33264))) (.N 200960 318816 (.N 200721 44736 (.N 200720 57024 (.L 200706 14400) .E) (.L 200736 47520)) (.N 200976 435456 (.N 200962 34368 (.L 200961 302400) .E) (.L 200977 149760))))) (.N 262160 703296 (.N 205056 29376 (.N 201233 248832 (.N 201218 27648 (.N 201217 919296 (.L 201216 1934496) .E) (.L 201232 1911168)) (.N 204801 6048 (.N 204800 1728 (.L 201248 705024) .E) (.L 204816 1728))) (.N 205328 124416 (.N 205312 221184 (.N 205072 24192 (.L 205057 39744) .E) (.L 205313 114048)) (.N 262146 191232 (.N 262145 579264 (.L 262144 323136) .E) (.L 262147 0)))) (.N 262417 2060160 (.N 262192 570240 (.N 262176 950400 (.N 262162 76032 (.L 262161 676224) .E) (.L 262177 318336)) (.N 262402 420096 (.N 262401 2577792 (.L 262400 2525184) .E) (.L 262416 4321728))) (.N 266240 41472 (.N 262433 543744 (.N 262432 4209408 (.L 262418 69120) .E) (.L 262448 1524096)) (.N 266256 69120 (.N 266242 39552 (.L 266241 146880) .E) (.L 266257 98496)))))))) (.N 1114176 108864 (.N 1052960 97408 (.N 1048850 576 (.N 331778 51840 (.N 327681 1512000 (.N 266513 274752 (.N 266498 87552 (.N 266497 691200 (.L 266496 421632) .E) (.L 266512 539136)) (.N 270593 41472 (.N 270337 6912 (.L 266528 290304) .E) (.L 327680 449280))) (.N 327698 184320 (.N 327696 933120 (.N 327683 0 (.L 327682 579840) .E) (.L 327697 1555200)) (.N 327728 622080 (.N 327713 570240 (.L 327712 1175040) .E) (.L 331777 172800)))) (.N 1048609 7472 (.N 1048579 0 (.N 1048577 2848 (.N 1048576 3984 (.L 331793 103680) .E) (.L 1048578 488)) (.N 1048594 512 (.N 1048593 5944 (.L 1048592 12400) .E) (.L 1048608 27696))) (.N 1048832 27248 (.N 1048625 3840 (.N 1048624 38592 (.L 1048610 144) .E) (.L 1048640 24000)) (.N 1048848 71264 (.N 1048834 1064 (.L 1048833 12768) .E) (.L 1048849 20304))))) (.N 1049392 316224 (.N 1049105 45424 (.N 1048896 54720 (.N 1048880 134592 (.N 1048865 17344 (.L 1048864 128336) .E) (.L 1048881 4464)) (.N 1049090 1152 (.N 1049089 42336 (.L 1049088 151248) .E) (.L 1049104 317440))) (.N 1049344 657360 (.N 1049136 297984 (.N 1049121 19680 (.L 1049120 429024) .E) (.L 1049152 58752)) (.N 1049361 50112 (.N 1049360 1033536 (.L 1049345 92544) .E) (.L 1049376 926016)))) (.N 1052690 640 (.N 1052673 5088 (.N 1049632 971136 (.N 1049616 2193792 (.L 1049600 2103744) .E) (.L 1052672 5392)) (.N 1052688 12984 (.N 1052675 0 (.L 1052674 1136) .E) (.L 1052689 7264))) (.N 1052929 23872 (.N 1052720 14496 (.N 1052705 4640 (.L 1052704 20016) .E) (.L 1052928 40016)) (.N 1052945 25536 (.N 1052944 80128 (.L 1052930 2656) .E) (.L 1052946 744)))))) (.N 1057537 105984 (.N 1053728 525312 (.N 1053232 99456 (.N 1053186 2976 (.N 1053184 228480 (.N 1052976 50256 (.L 1052961 10560) .E) (.L 1053185 79968)) (.N 1053216 316160 (.N 1053201 56320 (.L 1053200 359808) .E) (.L 1053217 11136))) (.N 1053472 614208 (.N 1053456 1119696 (.N 1053441 171264 (.L 1053440 979584) .E) (.L 1053457 58752)) (.N 1053697 176256 (.N 1053696 2971776 (.L 1053488 82944) .E) (.L 1053712 2145792)))) (.N 1057040 34496 (.N 1056785 2560 (.N 1056770 640 (.N 1056769 3280 (.L 1056768 2664) .E) (.L 1056784 4608)) (.N 1057025 16768 (.N 1057024 24424 (.L 1056800 3888) .E) (.L 1057026 1440))) (.N 1057282 1344 (.N 1057280 150784 (.N 1057056 22016 (.L 1057041 9120) .E) (.L 1057281 55424)) (.N 1057312 67584 (.N 1057297 17920 (.L 1057296 160768) .E) (.L 1057536 638400))))) (.N 1061888 331776 (.N 1060880 288 (.N 1057793 82944 (.N 1057568 101376 (.N 1057553 13824 (.L 1057552 459456) .E) (.L 1057792 1743360)) (.N 1060864 288 (.N 1057824 41472 (.L 1057808 686592) .E) (.L 1060865 432))) (.N 1061377 9792 (.N 1061136 3528 (.N 1061121 2976 (.L 1061120 4320) .E) (.L 1061376 32256)) (.N 1061633 13824 (.N 1061632 139968 (.L 1061392 18432) .E) (.L 1061648 46656)))) (.N 1114114 6760 (.N 1065472 0 (.N 1064960 0 (.N 1061904 41472 (.L 1061889 0) .E) (.L 1065216 0)) (.N 1114112 30064 (.N 1065984 0 (.L 1065728 0) .E) (.L 1114113 28192))) (.N 1114144 171888 (.N 1114129 51776 (.N 1114128 85584 (.L 1114115 0) .E) (.L 1114130 6016)) (.N 1114160 209760 (.N 1114146 1488 (.L 1114145 55424) .E) (.L 1114161 23040))))))) (.N 1123088 912384 (.N 1118480 343856 (.N 1114688 193536 (.N 1114417 25344 (.N 1114385 175008 (.N 1114370 15208 (.N 1114369 126944 (.L 1114368 208120) .E) (.L 1114384 490416)) (.N 1114401 124288 (.N 1114400 776400 (.L 1114386 6864) .E) (.L 1114416 688128))) (.N 1114640 2113312 (.N 1114625 415488 (.N 1114624 1139200 (.L 1114432 221184) .E) (.L 1114626 16704)) (.N 1114657 132480 (.N 1114656 2437344 (.L 1114641 379520) .E) (.L 1114672 1360512)))) (.N 1118211 0 (.N 1114912 4738752 (.N 1114896 6461472 (.N 1114881 882048 (.L 1114880 4768752) .E) (.L 1114897 397440)) (.N 1118209 30688 (.N 1118208 24544 (.L 1114928 1202688) .E) (.L 1118210 8384))) (.N 1118241 21024 (.N 1118226 3840 (.N 1118225 39040 (.L 1118224 55392) .E) (.L 1118240 78624)) (.N 1118465 142208 (.N 1118464 188128 (.L 1118256 50784) .E) (.L 1118466 19136))))) (.N 1122304 6696 (.N 1118737 258432 (.N 1118512 158400 (.N 1118496 369440 (.N 1118482 4224 (.L 1118481 130560) .E) (.L 1118497 43264)) (.N 1118722 19584 (.N 1118721 451360 (.L 1118720 1055968) .E) (.L 1118736 1464928))) (.N 1118977 871296 (.N 1118768 248832 (.N 1118753 36864 (.L 1118752 1070592) .E) (.L 1118976 4250208)) (.N 1119008 1658880 (.N 1118993 221184 (.L 1118992 4052736) .E) (.L 1119024 124416)))) (.N 1122577 28800 (.N 1122336 9072 (.N 1122320 11232 (.N 1122306 2880 (.L 1122305 12352) .E) (.L 1122321 8896)) (.N 1122562 6400 (.N 1122561 61632 (.L 1122560 65448) .E) (.L 1122576 86832))) (.N 1122832 381312 (.N 1122817 185088 (.N 1122816 400320 (.L 1122592 50112) .E) (.L 1122818 4608)) (.N 1123072 1563840 (.N 1122848 131328 (.L 1122833 46080) .E) (.L 1123073 288000)))))) (.N 1180161 2596160 (.N 1179665 308960 (.N 1126913 19008 (.N 1126416 288 (.N 1126400 288 (.N 1123104 124416 (.L 1123089 20736) .E) (.L 1126401 1008)) (.N 1126672 4032 (.N 1126657 6624 (.L 1126656 4896) .E) (.L 1126912 36864))) (.N 1179648 153680 (.N 1127169 20736 (.N 1127168 145152 (.L 1126928 20736) .E) (.L 1127184 41472)) (.N 1179651 0 (.N 1179650 57664 (.L 1179649 189984) .E) (.L 1179664 405568)))) (.N 1179906 127936 (.N 1179696 791616 (.N 1179681 279936 (.N 1179680 739680 (.L 1179666 43008) .E) (.L 1179682 8448)) (.N 1179904 1072704 (.N 1179712 335616 (.L 1179697 91392) .E) (.L 1179905 837056))) (.N 1179937 568192 (.N 1179922 46656 (.N 1179921 991904 (.L 1179920 2289088) .E) (.L 1179936 3174400)) (.N 1179968 543744 (.N 1179953 82944 (.L 1179952 2321088) .E) (.L 1180160 5696864))))) (.N 1184002 89024 (.N 1183746 41152 (.N 1180193 506880 (.N 1180177 1953664 (.N 1180176 9265472 (.L 1180162 132480) .E) (.L 1180192 8865792)) (.N 1183744 69984 (.N 1180224 290304 (.L 1180208 3672576) .E) (.L 1183745 126944))) (.N 1183776 197856 (.N 1183761 144192 (.N 1183760 149904 (.L 1183747 0) .E) (.L 1183762 15232)) (.N 1184000 553536 (.N 1183792 114048 (.L 1183777 63872) .E) (.L 1184001 564736)))) (.N 1184272 3658752 (.N 1184033 107520 (.N 1184018 13824 (.N 1184017 436352 (.L 1184016 930096) .E) (.L 1184032 879552)) (.N 1184257 1617920 (.N 1184256 3018240 (.L 1184048 300672) .E) (.L 1184258 73728))) (.N 1187840 8064 (.N 1184289 55296 (.N 1184288 2121984 (.L 1184273 703488) .E) (.L 1184304 290304)) (.N 1187856 13248 (.N 1187842 7936 (.L 1187841 29664) .E) (.L 1187857 19584)))))))))
def bst13R : BST := (.N 2228226 407936 (.N 2102033 373248 (.N 1314819 0 (.N 1249280 95040 (.N 1245200 1203264 (.N 1188368 428544 (.N 1188113 53568 (.N 1188098 16896 (.N 1188097 139392 (.L 1188096 84096) .E) (.L 1188112 105984)) (.N 1188353 352512 (.N 1188352 504576 (.L 1188128 55296) .E) (.L 1188354 6912))) (.N 1192449 13824 (.N 1191937 1152 (.N 1188384 110592 (.L 1188369 55296) .E) (.L 1192193 6912)) (.N 1245186 316608 (.N 1245185 857664 (.L 1245184 486576) .E) (.L 1245187 0)))) (.N 1245441 3588672 (.N 1245218 27648 (.N 1245216 2007072 (.N 1245202 195072 (.L 1245201 1232064) .E) (.L 1245217 922752)) (.N 1245248 622080 (.N 1245233 221184 (.L 1245232 1876608) .E) (.L 1245440 3418848))) (.N 1245472 7967808 (.N 1245457 3567744 (.N 1245456 6625728 (.L 1245442 664512) .E) (.L 1245458 179712)) (.N 1245489 124416 (.N 1245488 4572288 (.L 1245473 1534464) .E) (.L 1245504 622080))))) (.N 1253378 10368 (.N 1249536 775872 (.N 1249297 330048 (.N 1249283 0 (.N 1249282 124032 (.L 1249281 327456) .E) (.L 1249296 195264)) (.N 1249313 114048 (.N 1249312 241920 (.L 1249298 36864) .E) (.L 1249328 124416))) (.N 1249554 20736 (.N 1249552 1206144 (.N 1249538 246528 (.L 1249537 1346112) .E) (.L 1249553 834624)) (.N 1249584 248832 (.N 1249569 124416 (.L 1249568 995328) .E) (.L 1253377 34560)))) (.N 1310737 2963520 (.N 1310720 728064 (.N 1253634 20736 (.N 1253633 145152 (.L 1253393 20736) .E) (.L 1253649 41472)) (.N 1310723 0 (.N 1310722 1046400 (.L 1310721 2365056) .E) (.L 1310736 1702656))) (.N 1310768 2115072 (.N 1310753 1731456 (.N 1310752 2612736 (.L 1310738 520704) .E) (.L 1310754 41472)) (.N 1314817 400896 (.N 1310784 497664 (.L 1310769 248832) .E) (.L 1314818 176256)))))) (.N 2097920 4727808 (.N 2097408 214864 (.N 2097169 62016 (.N 2097152 32264 (.N 1314849 82944 (.N 1314834 41472 (.L 1314833 352512) .E) (.L 1318914 0)) (.N 2097155 0 (.N 2097154 7008 (.L 2097153 29600) .E) (.L 2097168 101192))) (.N 2097200 357024 (.N 2097185 82496 (.N 2097184 233600 (.L 2097170 7504) .E) (.L 2097186 2976)) (.N 2097217 8064 (.N 2097216 294528 (.L 2097201 54144) .E) (.L 2097232 76800)))) (.N 2097472 588288 (.N 2097426 8352 (.N 2097424 556888 (.N 2097410 15424 (.L 2097409 130080) .E) (.L 2097425 204416)) (.N 2097456 1129536 (.N 2097441 180736 (.L 2097440 1013120) .E) (.L 2097457 58752))) (.N 2097681 437248 (.N 2097665 419264 (.N 2097664 1146832 (.L 2097488 69120) .E) (.L 2097680 2341984)) (.N 2097712 2211456 (.N 2097697 191232 (.L 2097696 3115072) .E) (.L 2097728 525312))))) (.N 2101520 508256 (.N 2101266 9024 (.N 2101249 43040 (.N 2097968 1990656 (.N 2097952 6034176 (.L 2097936 7075584) .E) (.L 2101248 34656)) (.N 2101264 89536 (.N 2101251 0 (.L 2101250 12896) .E) (.L 2101265 67744))) (.N 2101297 15360 (.N 2101282 1344 (.N 2101281 57408 (.L 2101280 157824) .E) (.L 2101296 158400)) (.N 2101505 189760 (.N 2101504 243512 (.L 2101312 56832) .E) (.L 2101506 28544)))) (.N 2101762 29376 (.N 2101552 461184 (.N 2101536 679232 (.N 2101522 9792 (.L 2101521 217120) .E) (.L 2101537 115712)) (.N 2101760 1296880 (.N 2101568 87552 (.L 2101553 13824) .E) (.L 2101761 587264))) (.N 2101808 714240 (.N 2101792 1888896 (.N 2101777 424832 (.L 2101776 2059072) .E) (.L 2101793 101376)) (.N 2102017 1130112 (.N 2102016 5060160 (.L 2101824 41472) .E) (.L 2102032 5563008))))))) (.N 2162976 4394688 (.N 2109472 1152 (.N 2105633 16896 (.N 2105376 37152 (.N 2105346 8320 (.N 2105344 14400 (.N 2102064 373248 (.L 2102048 2916864) .E) (.L 2105345 26656)) (.N 2105361 28608 (.N 2105360 29808 (.L 2105347 0) .E) (.L 2105362 2560))) (.N 2105602 17664 (.N 2105600 116352 (.N 2105392 19008 (.L 2105377 10816) .E) (.L 2105601 118592)) (.N 2105618 2304 (.N 2105617 85312 (.L 2105616 188352) .E) (.L 2105632 165888)))) (.N 2106112 2353536 (.N 2105872 745920 (.N 2105857 336832 (.N 2105856 641088 (.L 2105648 46656) .E) (.L 2105858 13824)) (.N 2105889 6912 (.N 2105888 397440 (.L 2105873 132864) .E) (.L 2105904 41472))) (.N 2109440 1152 (.N 2106129 62208 (.N 2106128 1695168 (.L 2106113 518400) .E) (.L 2106144 373248)) (.N 2109456 1728 (.N 2109442 1344 (.L 2109441 5184) .E) (.L 2109457 3168))))) (.N 2162689 217456 (.N 2109968 69120 (.N 2109713 7776 (.N 2109698 2304 (.N 2109697 24192 (.L 2109696 13824) .E) (.L 2109712 16128)) (.N 2109953 60480 (.N 2109952 87552 (.L 2109728 6912) .E) (.L 2109954 0))) (.N 2110224 124416 (.N 2110208 311040 (.N 2109984 13824 (.L 2109969 6912) .E) (.L 2110209 62208)) (.N 2114049 0 (.N 2113793 0 (.L 2113537 0) .E) (.L 2162688 178672)))) (.N 2162737 241152 (.N 2162706 61824 (.N 2162704 516688 (.N 2162691 0 (.L 2162690 67648) .E) (.L 2162705 403776)) (.N 2162722 19584 (.N 2162721 457920 (.L 2162720 1076544) .E) (.L 2162736 1434624))) (.N 2162945 930272 (.N 2162768 184320 (.N 2162753 27648 (.L 2162752 969216) .E) (.L 2162944 1183120)) (.N 2162961 1263680 (.N 2162960 2766480 (.L 2162946 147008) .E) (.L 2162962 66240)))))) (.N 2167298 124416 (.N 2166802 40192 (.N 2163232 11988864 (.N 2163024 103680 (.N 2162993 221184 (.N 2162992 4042176 (.L 2162977 915072) .E) (.L 2163008 1550592)) (.N 2163216 10856832 (.N 2163201 2841600 (.L 2163200 6075456) .E) (.L 2163217 2472192))) (.N 2166785 191040 (.N 2163264 870912 (.N 2163248 6372864 (.L 2163233 829440) .E) (.L 2166784 107136)) (.N 2166800 259776 (.N 2166787 0 (.L 2166786 69568) .E) (.L 2166801 265920)))) (.N 2167056 1446048 (.N 2166833 36864 (.N 2166818 4608 (.N 2166817 186240 (.L 2166816 419904) .E) (.L 2166832 369792)) (.N 2167041 800192 (.N 2167040 761400 (.L 2166848 103680) .E) (.L 2167042 145216))) (.N 2167088 902016 (.N 2167072 1681344 (.N 2167058 36864 (.L 2167057 768000) .E) (.L 2167073 306432)) (.N 2167296 3888432 (.N 2167104 103680 (.L 2167089 20736) .E) (.L 2167297 2223744))))) (.N 2171153 162432 (.N 2170896 36864 (.N 2167344 870912 (.N 2167328 3856896 (.N 2167313 1225728 (.L 2167312 5342976) .E) (.L 2167329 165888)) (.N 2170882 24704 (.N 2170881 67104 (.L 2170880 18432) .E) (.L 2170883 0))) (.N 2170928 20736 (.N 2170912 43776 (.N 2170898 6144 (.L 2170897 64512) .E) (.L 2170913 19008)) (.N 2171138 48000 (.N 2171137 277056 (.L 2171136 156672) .E) (.L 2171152 237312)))) (.N 2171424 331776 (.N 2171392 836352 (.N 2171169 20736 (.N 2171168 186624 (.L 2171154 3456) .E) (.L 2171184 41472)) (.N 2171408 850176 (.N 2171394 20736 (.L 2171393 658368) .E) (.L 2171409 165888))) (.N 2175234 3456 (.N 2174993 3456 (.N 2174978 1728 (.L 2174977 5760) .E) (.L 2175233 24192)) (.N 2228224 606672 (.N 2175489 41472 (.L 2175249 6912) .E) (.L 2228225 1048096)))))))) (.N 3154224 124416 (.N 3145745 450912 (.N 2232592 1949184 (.N 2228513 2649600 (.N 2228288 1866240 (.N 2228256 3081024 (.N 2228241 1712896 (.N 2228240 1631664 (.L 2228227 0) .E) (.L 2228242 312320)) (.N 2228272 3549312 (.N 2228258 73728 (.L 2228257 1610880) .E) (.L 2228273 631296))) (.N 2228482 837504 (.N 2228480 3983040 (.N 2228304 207360 (.L 2228289 41472) .E) (.L 2228481 4228416)) (.N 2228498 290304 (.N 2228497 4822656 (.L 2228496 8400240) .E) (.L 2228512 11484288)))) (.N 2232338 105216 (.N 2232321 518400 (.N 2228544 1866240 (.N 2228529 373248 (.L 2228528 8242560) .E) (.L 2232320 155520)) (.N 2232336 358272 (.N 2232323 0 (.L 2232322 226048) .E) (.L 2232337 631872))) (.N 2232369 41472 (.N 2232354 6912 (.N 2232353 345600 (.L 2232352 536832) .E) (.L 2232368 414720)) (.N 2232577 1983744 (.N 2232576 1121472 (.L 2232384 82944) .E) (.L 2232578 426240))))) (.N 2293776 2434752 (.N 2236434 6912 (.N 2232624 746496 (.N 2232608 1949184 (.N 2232594 62208 (.L 2232593 1518912) .E) (.L 2232609 373248)) (.N 2236419 0 (.N 2236418 34560 (.L 2236417 80640) .E) (.L 2236433 69120))) (.N 2240514 0 (.N 2236674 62208 (.N 2236673 290304 (.L 2236449 13824) .E) (.L 2236689 124416)) (.N 2293762 1449216 (.N 2293761 3031776 (.L 2293760 964800) .E) (.L 2293763 0)))) (.N 2297858 342144 (.N 2293794 124416 (.N 2293792 4184064 (.N 2293778 898560 (.L 2293777 4286592) .E) (.L 2293793 3141504)) (.N 2293824 1492992 (.N 2293809 746496 (.L 2293808 4105728) .E) (.L 2297857 656640))) (.N 2301954 0 (.N 2297874 124416 (.N 2297873 684288 (.L 2297859 0) .E) (.L 2297889 248832)) (.N 3145730 68640 (.N 3145729 220656 (.L 3145728 184680) .E) (.L 3145744 572064)))))) (.N 3149904 0 (.N 3146064 311040 (.N 3145824 0 (.N 3145776 2011392 (.N 3145761 592320 (.N 3145760 1310256 (.L 3145746 71616) .E) (.L 3145762 29376)) (.N 3145793 82944 (.N 3145792 1730304 (.L 3145777 403200) .E) (.L 3145808 552960))) (.N 3146016 5183424 (.N 3146000 2958624 (.N 3145985 926208 (.L 3145984 1180008) .E) (.L 3146001 1389312)) (.N 3146033 373248 (.N 3146032 5538240 (.L 3146017 1173888) .E) (.L 3146048 2757888)))) (.N 3149840 358992 (.N 3146304 1617408 (.N 3146272 13948416 (.N 3146256 11377152 (.L 3146240 5920128) .E) (.L 3146288 8750592)) (.N 3149826 91968 (.N 3149825 237648 (.L 3149824 136080) .E) (.L 3149827 0))) (.N 3149858 13824 (.N 3149856 656640 (.N 3149842 67200 (.L 3149841 377472) .E) (.L 3149857 334656)) (.N 3149888 311040 (.N 3149873 110592 (.L 3149872 710208) .E) (.L 3149889 0))))) (.N 3153921 108864 (.N 3150129 62208 (.N 3150097 1061568 (.N 3150082 188352 (.N 3150081 959904 (.L 3150080 902016) .E) (.L 3150096 1866888)) (.N 3150113 546048 (.N 3150112 2472768 (.L 3150098 62208) .E) (.L 3150128 1664064))) (.N 3150353 1693440 (.N 3150337 2621952 (.N 3150336 4403808 (.L 3150144 311040) .E) (.L 3150352 6619968)) (.N 3150384 1617408 (.N 3150369 311040 (.L 3150368 5505408) .E) (.L 3153920 31104)))) (.N 3153969 0 (.N 3153938 18432 (.N 3153936 69120 (.N 3153923 0 (.L 3153922 46272) .E) (.L 3153937 125280)) (.N 3153954 0 (.N 3153953 57024 (.L 3153952 96768) .E) (.L 3153968 62208))) (.N 3154192 393984 (.N 3154177 419904 (.N 3154176 233280 (.L 3153984 0) .E) (.L 3154178 86400)) (.N 3154208 373248 (.N 3154194 10368 (.L 3154193 303264) .E) (.L 3154209 62208))))))) (.N 3276833 4447872 (.N 3211584 3421440 (.N 3211266 451584 (.N 3158033 10368 (.N 3154449 311040 (.N 3154434 41472 (.N 3154433 964224 (.L 3154432 1150848) .E) (.L 3154448 1306368)) (.N 3158018 5184 (.N 3158017 13824 (.L 3154464 622080) .E) (.L 3158019 0))) (.N 3158289 20736 (.N 3158273 51840 (.N 3158049 0 (.L 3158034 0) .E) (.L 3158274 10368)) (.N 3211264 666792 (.N 3162114 0 (.L 3158529 82944) .E) (.L 3211265 1128960)))) (.N 3211329 124416 (.N 3211297 2207232 (.N 3211282 398592 (.N 3211281 2025216 (.L 3211280 1908576) .E) (.L 3211296 3929904)) (.N 3211313 1119744 (.N 3211312 5163264 (.L 3211298 124416) .E) (.L 3211328 3421440))) (.N 3211537 5603328 (.N 3211521 4446720 (.N 3211520 4174056 (.L 3211344 622080) .E) (.L 3211536 9382608)) (.N 3211568 11632896 (.N 3211553 3614976 (.L 3211552 14048640) .E) (.L 3211569 684288))))) (.N 3215648 2923776 (.N 3215394 20736 (.N 3215376 520992 (.N 3215362 319104 (.N 3215361 675216 (.L 3215360 209952) .E) (.L 3215363 0)) (.N 3215392 870912 (.N 3215378 186624 (.L 3215377 927936) .E) (.L 3215393 637632))) (.N 3215617 2470176 (.N 3215424 248832 (.N 3215409 124416 (.L 3215408 808704) .E) (.L 3215616 1391904)) (.N 3215633 2161728 (.N 3215632 2607552 (.L 3215618 584064) .E) (.L 3215634 114048)))) (.N 3219714 114048 (.N 3219459 0 (.N 3219457 134784 (.N 3215664 1368576 (.L 3215649 684288) .E) (.L 3219458 67392)) (.N 3219489 41472 (.N 3219474 20736 (.L 3219473 134784) .E) (.L 3219713 445824))) (.N 3276802 1711872 (.N 3276800 1119744 (.N 3223554 0 (.L 3219729 228096) .E) (.L 3276801 3410208)) (.N 3276818 1223424 (.N 3276817 5254848 (.L 3276816 2984256) .E) (.L 3276832 5533056)))))) (.N 4198656 1548288 (.N 4194368 4976640 (.N 3280929 456192 (.N 3280897 881280 (.N 3276849 1368576 (.N 3276848 6096384 (.L 3276834 228096) .E) (.L 3276864 2737152)) (.N 3280913 1016064 (.N 3280899 0 (.L 3280898 508032) .E) (.L 3280914 228096))) (.N 4194321 2140416 (.N 4194305 1109376 (.N 4194304 668160 (.L 3284994 0) .E) (.L 4194320 2009952)) (.N 4194352 6407424 (.N 4194337 2601216 (.L 4194336 4425408) .E) (.L 4194353 1575936)))) (.N 4198402 384768 (.N 4194592 15344640 (.N 4194560 4036608 (.N 4194384 1244160 (.L 4194369 248832) .E) (.L 4194576 9550080)) (.N 4198400 248832 (.N 4194624 4976640 (.L 4194608 14121216) .E) (.L 4198401 772416))) (.N 4198433 933120 (.N 4198418 262656 (.N 4198417 1161216 (.L 4198416 653184) .E) (.L 4198432 1181952)) (.N 4198449 248832 (.N 4198448 1244160 (.L 4198434 41472) .E) (.L 4198464 497664))))) (.N 4259857 5750784 (.N 4202513 207360 (.N 4198689 995328 (.N 4198673 2643840 (.N 4198672 3068928 (.L 4198657 2737152) .E) (.L 4198688 3732480)) (.N 4202498 103680 (.N 4202497 186624 (.L 4198704 1990656) .E) (.L 4202499 0))) (.N 4202769 331776 (.N 4202753 580608 (.N 4202529 82944 (.L 4202514 41472) .E) (.L 4202754 165888)) (.N 4259841 3489408 (.N 4259840 1179648 (.L 4206594 0) .E) (.L 4259856 3280896)))) (.N 4263969 663552 (.N 4259904 3981312 (.N 4259888 7713792 (.N 4259873 5412096 (.L 4259872 6441984) .E) (.L 4259889 1990656)) (.N 4263953 1285632 (.N 4263938 642816 (.L 4263937 1036800) .E) (.L 4263954 331776))) (.N 5242944 4976640 (.N 5242912 6819840 (.N 5242896 3317760 (.L 4268034 0) .E) (.L 5242928 8709120)) (.N 5247009 829440 (.N 5246993 1451520 (.L 5246977 1105920) .E) (.L 5251074 0)))))))))
def bst13 : BST := .N 1187872 10368 bst13L bst13R
def bst14L : BST := (.N 131616 653056 (.N 65584 19008 (.N 4865 5088 (.N 785 432 (.N 288 4320 (.N 48 2112 (.N 18 0 (.N 16 352 (.N 2 0 (.L 1 24) .E) (.L 17 72)) (.N 33 144 (.L 32 1056) (.L 34 0))) (.N 258 0 (.N 256 536 (.N 64 2112 (.L 49 144) .E) (.L 257 96)) (.N 273 216 (.L 272 1792) (.L 274 0)))) (.N 529 432 (.N 512 2720 (.N 305 144 (.N 304 6528 (.L 289 288) .E) (.L 320 4416)) (.N 514 0 (.L 513 288) (.L 528 7296))) (.N 576 4608 (.N 545 288 (.L 544 13248) (.L 560 13440)) (.N 769 576 (.L 768 11040) (.L 784 22272))))) (.N 4353 816 (.N 4099 0 (.N 1056 27648 (.N 1024 33600 (.N 816 13824 (.L 800 27072) .E) (.L 1040 45312)) (.N 4097 200 (.L 4096 368) (.L 4098 24))) (.N 4128 2208 (.N 4113 400 (.L 4112 1104) (.L 4114 24)) (.N 4144 2208 (.L 4129 400) (.L 4352 2192)))) (.N 4609 2496 (.N 4384 8736 (.N 4369 1232 (.N 4368 5472 (.L 4354 48) .E) (.L 4370 24)) (.N 4400 6528 (.L 4385 832) (.L 4608 10752))) (.N 4640 25152 (.N 4624 21312 (.L 4610 48) (.L 4625 2528)) (.N 4656 12096 (.L 4641 864) (.L 4864 41664)))))) (.N 9248 6912 (.N 8464 5408 (.N 8192 552 (.N 5120 119424 (.N 4896 46656 (.N 4881 2592 (.L 4880 61056) .E) (.L 4912 10368)) (.N 5136 114048 (.L 5121 5184) (.L 5152 41472))) (.N 8224 1104 (.N 8208 1104 (.N 8194 48 (.L 8193 392) .E) (.L 8209 392)) (.N 8449 1552 (.L 8448 3256) (.L 8450 96)))) (.N 8960 52848 (.N 8706 96 (.N 8704 15120 (.N 8480 4304 (.L 8465 1160) .E) (.L 8705 4432)) (.N 8721 2112 (.L 8720 19424) (.L 8736 10816))) (.N 8992 14976 (.N 8976 47424 (.L 8961 8064) (.L 8977 1728)) (.N 9217 6912 (.L 9216 128256) (.L 9232 66816))))) (.N 13328 6912 (.N 12800 6624 (.N 12304 216 (.N 12288 216 (.N 9488 34560 (.L 9472 184320) .E) (.L 12289 144)) (.N 12545 600 (.L 12544 1440) (.L 12560 1224))) (.N 13057 1728 (.N 12816 4176 (.L 12801 1488) (.L 13056 20736)) (.N 13312 39744 (.L 13072 8208) (.L 13313 0)))) (.N 65538 72 (.N 17152 0 (.N 16640 0 (.N 16384 0 (.L 13568 34560) .E) (.L 16896 0)) (.N 65536 1344 (.L 17408 0) (.L 65537 720))) (.N 65554 96 (.N 65552 4640 (.L 65539 0) (.L 65553 1760)) (.N 65569 2720 (.L 65568 11712) (.L 65570 48))))))) (.N 73728 2088 (.N 69635 0 (.N 66065 11008 (.N 65824 45792 (.N 65794 144 (.N 65792 7960 (.N 65600 14592 (.L 65585 1920) .E) (.L 65793 2928)) (.N 65809 5392 (.L 65808 22816) (.L 65810 96))) (.N 66048 38960 (.N 65841 2016 (.N 65840 55104 (.L 65825 5600) .E) (.L 65856 27456)) (.N 66050 144 (.L 66049 8928) (.L 66064 88704)))) (.N 66336 248256 (.N 66304 151200 (.N 66096 103296 (.N 66081 5760 (.L 66080 131904) .E) (.L 66112 24192)) (.N 66320 255360 (.L 66305 18144) (.L 66321 11232))) (.N 66592 228096 (.N 66560 435840 (.L 66352 93312) (.L 66576 483072)) (.N 69633 2200 (.L 69632 2800) (.L 69634 416))))) (.N 70145 24624 (.N 69890 848 (.N 69665 2832 (.N 69650 320 (.N 69649 3616 (.L 69648 7296) .E) (.L 69664 12384)) (.N 69888 15952 (.L 69680 10176) (.L 69889 8592))) (.N 69920 44896 (.N 69905 10464 (.L 69904 34048) (.L 69906 336)) (.N 69936 26112 (.L 69921 5312) (.L 70144 72864)))) (.N 70416 297600 (.N 70177 4608 (.N 70161 19456 (.N 70160 120256 (.L 70146 864) .E) (.L 70176 111872)) (.N 70400 254688 (.L 70192 38016) (.L 70401 45888))) (.N 70656 630528 (.N 70432 164736 (.L 70417 17280) (.L 70448 20736)) (.N 70672 444672 (.L 70657 41472) (.L 70688 96768)))))) (.N 78352 5184 (.N 74272 23616 (.N 74000 17424 (.N 73760 3312 (.N 73744 3744 (.N 73730 400 (.L 73729 2128) .E) (.L 73745 1840)) (.N 73985 7824 (.L 73984 12024) (.L 73986 736))) (.N 74241 19456 (.N 74016 11664 (.L 74001 4784) (.L 74240 51696)) (.N 74256 55296 (.L 74242 576) (.L 74257 6912)))) (.N 77824 288 (.N 74528 20736 (.N 74512 108000 (.N 74497 27648 (.L 74496 157680) .E) (.L 74513 3456)) (.N 74753 13824 (.L 74752 304128) (.L 74768 96768))) (.N 78081 1656 (.N 77840 288 (.L 77825 432) (.L 78080 2016)) (.N 78336 8640 (.L 78096 1728) (.L 78337 3600))))) (.N 131136 56448 (.N 131088 34176 (.N 131072 11344 (.N 78608 6912 (.N 78593 3456 (.L 78592 22464) .E) (.L 78848 27648)) (.N 131074 1808 (.L 131073 9152) (.L 131075 0))) (.N 131105 22848 (.N 131090 1952 (.L 131089 18656) (.L 131104 73344)) (.N 131120 97152 (.L 131106 672) (.L 131121 11520)))) (.N 131376 244992 (.N 131345 53920 (.N 131330 3680 (.N 131329 35648 (.L 131328 63696) .E) (.L 131344 156800)) (.N 131360 260864 (.L 131346 2016) (.L 131361 43136))) (.N 131585 102656 (.N 131392 84096 (.L 131377 10368) (.L 131584 289248)) (.N 131600 551936 (.L 131586 3744) (.L 131601 101632)))))))) (.N 262176 400896 (.N 196611 0 (.N 135713 9216 (.N 135201 10976 (.N 131888 228096 (.N 131841 193920 (.N 131648 48384 (.N 131632 368640 (.L 131617 39168) .E) (.L 131840 1014144)) (.N 131857 93312 (.L 131856 1382016) (.L 131872 996480))) (.N 135184 27504 (.N 135170 3520 (.N 135169 13424 (.L 135168 11952) .E) (.L 135171 0)) (.N 135186 1920 (.L 135185 18336) (.L 135200 40032)))) (.N 135457 16512 (.N 135440 118800 (.N 135425 48128 (.N 135424 64800 (.L 135216 26784) .E) (.L 135426 6592)) (.N 135442 1728 (.L 135441 46624) (.L 135456 127872))) (.N 135682 5760 (.N 135680 269568 (.L 135472 54432) (.L 135681 120480)) (.N 135697 69888 (.L 135696 364320) (.L 135712 251712))))) (.N 139537 9936 (.N 139266 1568 (.N 135953 41472 (.N 135937 180864 (.N 135936 810432 (.L 135728 48384) .E) (.L 135952 707616)) (.N 139264 3456 (.L 135968 228096) (.L 139265 6480))) (.N 139520 19584 (.N 139281 4752 (.L 139280 5760) (.L 139296 4608)) (.N 139522 2496 (.L 139521 21312) (.L 139536 25344)))) (.N 140033 41472 (.N 139792 66816 (.N 139777 43488 (.N 139776 76032 (.L 139552 13824) .E) (.L 139778 1152)) (.N 139808 18432 (.L 139793 9216) (.L 140032 186624))) (.N 143873 2304 (.N 143361 576 (.L 140048 82944) (.L 143617 1728)) (.N 196609 61920 (.L 196608 53136) (.L 196610 18048)))))) (.N 200721 50112 (.N 196897 154368 (.N 196672 114048 (.N 196641 100416 (.N 196626 14976 (.N 196625 105216 (.L 196624 140832) .E) (.L 196640 257472)) (.N 196656 274752 (.L 196642 3456) (.L 196657 34560))) (.N 196880 587808 (.N 196865 220416 (.L 196864 279360) (.L 196866 34176)) (.N 196882 13824 (.L 196881 267264) (.L 196896 793152)))) (.N 197152 1548288 (.N 197121 556608 (.N 196928 103680 (.N 196913 20736 (.L 196912 544320) .E) (.L 197120 1141632)) (.N 197136 1773504 (.L 197122 31104) (.L 197137 412416))) (.N 200705 44496 (.N 197168 497664 (.L 197153 96768) (.L 200704 22464)) (.N 200707 0 (.L 200706 15168) (.L 200720 46656))))) (.N 201232 452736 (.N 200977 101952 (.N 200960 115776 (.N 200737 21600 (.N 200736 58752 (.L 200722 5760) .E) (.L 200752 31104)) (.N 200962 24192 (.L 200961 139968) (.L 200976 183168))) (.N 201008 41472 (.N 200992 155520 (.L 200978 3456) (.L 200993 20736)) (.N 201217 280800 (.L 201216 425088) (.L 201218 13824)))) (.N 205313 27648 (.N 204817 5184 (.N 204801 8640 (.N 201248 193536 (.L 201233 96768) .E) (.L 204802 2592)) (.N 205058 3456 (.L 205057 22464) (.L 205073 6912))) (.N 262147 0 (.N 262145 221184 (.L 262144 109440) (.L 262146 87168)) (.N 262161 307584 (.L 262160 258048) (.L 262162 52992))))))) (.N 1049376 237120 (.N 1048579 0 (.N 266257 55296 (.N 262416 953856 (.N 262208 82944 (.N 262192 331776 (.N 262178 6912 (.L 262177 214272) .E) (.L 262193 41472)) (.N 262401 681984 (.L 262400 534528) (.L 262402 140544))) (.N 262448 414720 (.N 262432 995328 (.N 262418 34560 (.L 262417 618624) .E) (.L 262433 207360)) (.N 266242 27648 (.L 266241 62208) (.L 266243 0)))) (.N 327683 0 (.N 266513 69120 (.N 266497 152064 (.N 266273 13824 (.L 266258 6912) .E) (.L 266498 34560)) (.N 327681 322560 (.L 270338 0) (.L 327682 172800))) (.N 331778 0 (.N 327698 69120 (.L 327697 345600) (.L 327713 138240)) (.N 1048577 544 (.L 1048576 1056) (.L 1048578 48))))) (.N 1048850 72 (.N 1048640 24192 (.N 1048609 2608 (.N 1048594 72 (.N 1048593 1456 (.L 1048592 3936) .E) (.L 1048608 11104)) (.N 1048624 21600 (.L 1048610 48) (.L 1048625 2496))) (.N 1048833 2208 (.N 1048656 9600 (.L 1048641 576) (.L 1048832 6240)) (.N 1048848 19304 (.L 1048834 96) (.L 1048849 4448)))) (.N 1049104 75072 (.N 1048896 45696 (.N 1048880 62496 (.N 1048865 5344 (.L 1048864 43296) .E) (.L 1048881 2592)) (.N 1049088 30528 (.L 1048912 8640) (.L 1049089 6720))) (.N 1049136 118080 (.N 1049120 124992 (.L 1049105 9056) (.L 1049121 5472)) (.N 1049344 118656 (.L 1049152 41472) (.L 1049360 216864)))))) (.N 1053248 6912 (.N 1052930 848 (.N 1052704 15984 (.N 1052675 0 (.N 1052673 2128 (.N 1052672 2640 (.L 1049392 108864) .E) (.L 1052674 416)) (.N 1052689 4184 (.L 1052688 7760) (.L 1052690 416))) (.N 1052721 1920 (.N 1052706 96 (.L 1052705 4752) (.L 1052720 19584)) (.N 1052928 14816 (.L 1052736 9408) (.L 1052929 8288)))) (.N 1053184 67152 (.N 1052961 8960 (.N 1052946 432 (.N 1052945 12088 (.L 1052944 35552) .E) (.L 1052960 56624)) (.N 1052977 1728 (.L 1052976 48768) (.L 1052992 13248))) (.N 1053201 22720 (.N 1053186 864 (.L 1053185 23840) (.L 1053200 124640)) (.N 1053217 8064 (.L 1053216 140416) (.L 1053232 71424))))) (.N 1056800 7632 (.N 1053728 131328 (.N 1053472 210240 (.N 1053456 309696 (.N 1053441 44928 (.L 1053440 234576) .E) (.L 1053457 20736)) (.N 1053696 585408 (.L 1053488 41472) (.L 1053712 472320))) (.N 1056771 0 (.N 1056769 2888 (.L 1056768 2592) (.L 1056770 720)) (.N 1056785 3648 (.L 1056784 5688) (.L 1056786 320)))) (.N 1057056 24192 (.N 1057026 1344 (.N 1057024 14112 (.N 1056816 4320 (.L 1056801 1808) .E) (.L 1057025 10280)) (.N 1057041 9088 (.L 1057040 24624) (.L 1057042 288))) (.N 1057281 25344 (.N 1057072 8208 (.L 1057057 2496) (.L 1057280 58752)) (.N 1057296 75312 (.L 1057282 1152) (.L 1057297 13056)))))))))
def bst14R : BST := (.N 2097409 23664 (.N 1123072 214272 (.N 1114672 460800 (.N 1065473 0 (.N 1061121 3744 (.N 1057793 20736 (.N 1057552 145152 (.N 1057536 176256 (.N 1057328 6912 (.L 1057313 1152) .E) (.L 1057537 36864)) (.N 1057568 41472 (.L 1057553 6912) (.L 1057792 338688))) (.N 1060880 864 (.N 1060865 1152 (.N 1060864 576 (.L 1057808 131328) .E) (.L 1060866 240)) (.N 1060896 576 (.L 1060881 720) (.L 1061120 3456)))) (.N 1061393 1152 (.N 1061376 13824 (.N 1061137 1368 (.N 1061136 4032 (.L 1061122 288) .E) (.L 1061152 1728)) (.N 1061378 0 (.L 1061377 7488) (.L 1061392 10944))) (.N 1061648 13824 (.N 1061632 34560 (.L 1061408 2304) (.L 1061633 6912)) (.N 1064961 0 (.L 1061888 41472) (.L 1065217 0))))) (.N 1114369 30128 (.N 1114145 25584 (.N 1114128 31216 (.N 1114114 1488 (.N 1114113 7736 (.L 1114112 9568) .E) (.L 1114115 0)) (.N 1114130 1824 (.L 1114129 17536) (.L 1114144 75168))) (.N 1114176 104064 (.N 1114160 120192 (.L 1114146 864) (.L 1114161 18816)) (.N 1114192 28800 (.L 1114177 3456) (.L 1114368 53328)))) (.N 1114432 156672 (.N 1114400 265312 (.N 1114385 50752 (.N 1114384 142096 (.L 1114370 3024) .E) (.L 1114386 1872)) (.N 1114416 301632 (.L 1114401 48576) (.L 1114417 17280))) (.N 1114640 499456 (.N 1114624 241440 (.L 1114448 17280) (.L 1114625 87056)) (.N 1114656 665984 (.L 1114641 96384) (.L 1114657 44928)))))) (.N 1118737 87936 (.N 1118257 5760 (.N 1118211 0 (.N 1114928 300672 (.N 1114896 1258176 (.N 1114880 847968 (.L 1114688 96768) .E) (.L 1114912 1033344)) (.N 1118209 14064 (.L 1118208 12096) (.L 1118210 4048))) (.N 1118240 54864 (.N 1118225 22992 (.L 1118224 31248) (.L 1118226 3136)) (.N 1118242 576 (.L 1118241 20352) (.L 1118256 54432)))) (.N 1118497 30720 (.N 1118480 130608 (.N 1118465 49872 (.N 1118464 63720 (.L 1118272 19008) .E) (.L 1118466 7648)) (.N 1118482 2880 (.L 1118481 57936) (.L 1118496 168912))) (.N 1118720 260496 (.N 1118513 3456 (.L 1118512 107136) (.L 1118528 17280)) (.N 1118722 6912 (.L 1118721 124992) (.L 1118736 393696))))) (.N 1122337 3600 (.N 1122304 4608 (.N 1118977 191232 (.N 1118768 96768 (.N 1118753 18432 (.L 1118752 328320) .E) (.L 1118976 776304)) (.N 1118993 55296 (.L 1118992 761184) (.L 1119008 300672))) (.N 1122320 9216 (.N 1122306 3008 (.L 1122305 9288) (.L 1122307 0)) (.N 1122322 960 (.L 1122321 9792) (.L 1122336 10944)))) (.N 1122593 3456 (.N 1122576 36864 (.N 1122561 29160 (.N 1122560 24192 (.L 1122352 5184) .E) (.L 1122562 4608)) (.N 1122578 576 (.L 1122577 19728) (.L 1122592 29376))) (.N 1122818 2304 (.N 1122816 89856 (.L 1122608 6912) (.L 1122817 58176)) (.N 1122833 18432 (.L 1122832 92160) (.L 1122848 36864))))))) (.N 1184273 126720 (.N 1179968 207360 (.N 1179681 123168 (.N 1126913 4608 (.N 1126417 864 (.N 1126401 1440 (.N 1123088 110592 (.L 1123073 55296) .E) (.L 1126402 432)) (.N 1126658 576 (.L 1126657 3744) (.L 1126673 1152))) (.N 1179664 136080 (.N 1179650 16960 (.N 1179649 56240 (.L 1179648 47520) .E) (.L 1179651 0)) (.N 1179666 16640 (.L 1179665 106784) (.L 1179680 278496)))) (.N 1179906 32320 (.N 1179713 6912 (.N 1179697 64512 (.N 1179696 358560 (.L 1179682 5760) .E) (.L 1179712 224640)) (.N 1179904 245664 (.L 1179728 34560) (.L 1179905 199488))) (.N 1179936 843264 (.N 1179921 271264 (.L 1179920 558000) (.L 1179922 15552)) (.N 1179952 702432 (.L 1179937 191616) (.L 1179953 41472))))) (.N 1183778 1152 (.N 1183745 49248 (.N 1180192 1638720 (.N 1180176 1668384 (.N 1180161 505952 (.L 1180160 993600) .E) (.L 1180177 424704)) (.N 1180208 649728 (.L 1180193 126720) (.L 1183744 24192))) (.N 1183761 66096 (.N 1183747 0 (.L 1183746 18976) (.L 1183760 55872)) (.N 1183776 84096 (.L 1183762 10752) (.L 1183777 42912)))) (.N 1184018 6912 (.N 1184001 151776 (.N 1183808 13824 (.N 1183793 6912 (.L 1183792 65664) .E) (.L 1184000 119232)) (.N 1184016 208512 (.L 1184002 30144) (.L 1184017 132624))) (.N 1184256 425088 (.N 1184033 41472 (.L 1184032 210816) (.L 1184048 82944)) (.N 1184258 18432 (.L 1184257 301824) (.L 1184272 498816)))))) (.N 1245488 539136 (.N 1245200 260928 (.N 1188098 6912 (.N 1187857 10944 (.N 1187842 5472 (.N 1187841 12672 (.L 1184288 253440) .E) (.L 1187843 0)) (.N 1187873 2304 (.L 1187858 1152) (.L 1188097 31104))) (.N 1245184 103104 (.N 1188353 36864 (.L 1188113 13824) (.L 1191938 0)) (.N 1245186 88896 (.L 1245185 210960) (.L 1245187 0)))) (.N 1245440 489024 (.N 1245218 13824 (.N 1245216 450432 (.N 1245202 65664 (.L 1245201 327168) .E) (.L 1245217 277344)) (.N 1245233 82944 (.L 1245232 445824) (.L 1245248 165888))) (.N 1245457 653760 (.N 1245442 144000 (.L 1245441 643392) (.L 1245456 934272)) (.N 1245472 1081728 (.L 1245458 44928) (.L 1245473 269568))))) (.N 1314818 0 (.N 1249553 89856 (.N 1249298 13824 (.N 1249283 0 (.N 1249282 37152 (.L 1249281 70848) .E) (.L 1249297 74304)) (.N 1249537 167616 (.L 1249313 27648) (.L 1249538 44928))) (.N 1310723 0 (.N 1310721 315648 (.L 1253378 0) (.L 1310722 186624)) (.N 1310738 89856 (.L 1310737 373248) (.L 1310753 179712)))) (.N 2097186 864 (.N 2097169 14888 (.N 2097154 1120 (.N 2097153 6072 (.L 2097152 7560) .E) (.L 2097168 26224)) (.N 2097184 68688 (.L 2097170 1504) (.L 2097185 24480))) (.N 2097217 6912 (.N 2097201 22272 (.L 2097200 124416) (.L 2097216 132864)) (.N 2097248 0 (.L 2097232 57600) (.L 2097408 41976)))))))) (.N 2167058 9216 (.N 2105632 41472 (.N 2101536 184896 (.N 2101264 30888 (.N 2097664 189936 (.N 2097456 312960 (.N 2097440 242000 (.N 2097425 43176 (.L 2097424 118976) .E) (.L 2097441 46720)) (.N 2097472 202752 (.L 2097457 20736) (.L 2097488 34560))) (.N 2101248 11016 (.N 2097712 486144 (.N 2097696 611008 (.L 2097680 418784) .E) (.L 2097728 131328)) (.N 2101250 3936 (.L 2101249 13040) (.L 2101251 0)))) (.N 2101313 0 (.N 2101282 1152 (.N 2101280 61056 (.N 2101266 3712 (.L 2101265 24032) .E) (.L 2101281 26112)) (.N 2101297 11520 (.L 2101296 73440) (.L 2101312 38016))) (.N 2101506 7488 (.N 2101504 57024 (.L 2101328 0) (.L 2101505 46104)) (.N 2101521 60640 (.L 2101520 126792) (.L 2101522 3456))))) (.N 2105346 3968 (.N 2101792 358272 (.N 2101760 230688 (.N 2101553 6912 (.N 2101552 143424 (.L 2101537 39936) .E) (.L 2101568 34560)) (.N 2101776 378864 (.L 2101761 116240) (.L 2101777 93696))) (.N 2102032 732240 (.N 2101808 131328 (.L 2101793 25344) (.L 2102016 684288)) (.N 2105344 5184 (.L 2102048 331776) (.L 2105345 10656)))) (.N 2105393 0 (.N 2105376 16128 (.N 2105361 13392 (.N 2105360 11520 (.L 2105347 0) .E) (.L 2105362 1920)) (.N 2105378 0 (.L 2105377 7200) (.L 2105392 10368))) (.N 2105602 6144 (.N 2105600 25920 (.L 2105408 0) (.L 2105601 32832)) (.N 2105617 26784 (.L 2105616 43776) (.L 2105618 1152)))))) (.N 2162752 297216 (.N 2109473 0 (.N 2106112 217728 (.N 2105858 3456 (.N 2105856 93312 (.N 2105648 13824 (.L 2105633 6912) .E) (.L 2105857 65088)) (.N 2105873 25344 (.L 2105872 105984) (.L 2105888 50688))) (.N 2109442 864 (.N 2106128 124416 (.L 2106113 62208) (.L 2109441 2304)) (.N 2109457 1728 (.L 2109443 0) (.L 2109458 0)))) (.N 2162704 120096 (.N 2113538 0 (.N 2109713 2304 (.N 2109698 1152 (.L 2109697 5760) .E) (.L 2109953 6912)) (.N 2162689 47152 (.L 2162688 39528) (.L 2162690 14416))) (.N 2162721 127168 (.N 2162706 15872 (.L 2162705 97200) (.L 2162720 266544)) (.N 2162736 387072 (.L 2162722 6912) (.L 2162737 82944))))) (.N 2166785 47952 (.N 2162992 755136 (.N 2162960 487152 (.N 2162944 202104 (.N 2162768 69120 (.L 2162753 13824) .E) (.L 2162945 167248)) (.N 2162976 799632 (.L 2162961 247856) (.L 2162977 200448))) (.N 2163216 1449216 (.N 2163008 276480 (.L 2162993 55296) (.L 2163200 812016)) (.N 2163248 705024 (.L 2163232 1552320) (.L 2166784 23328)))) (.N 2166832 89856 (.N 2166802 13824 (.N 2166800 57888 (.N 2166787 0 (.L 2166786 19904) .E) (.L 2166801 72000)) (.N 2166817 57024 (.L 2166816 96768) (.L 2166818 2304))) (.N 2167041 146232 (.N 2166848 27648 (.L 2166833 13824) (.L 2167040 111456)) (.N 2167056 209088 (.L 2167042 31872) (.L 2167057 143712))))))) (.N 3146032 727056 (.N 2228497 617616 (.N 2171393 41472 (.N 2170881 14976 (.N 2167297 289872 (.N 2167088 110592 (.N 2167073 55296 (.L 2167072 235008) .E) (.L 2167296 388800)) (.N 2167313 138240 (.L 2167312 489024) (.L 2167328 276480))) (.N 2170913 4608 (.N 2170897 14976 (.N 2170883 0 (.L 2170882 7488) .E) (.L 2170898 2304)) (.N 2171138 9216 (.L 2171137 35712) (.L 2171153 18432)))) (.N 2228257 297792 (.N 2228240 239616 (.N 2228225 184752 (.N 2228224 89856 (.L 2174978 0) .E) (.L 2228226 81440)) (.N 2228242 68352 (.L 2228241 310032) (.L 2228256 444672))) (.N 2228288 221184 (.N 2228272 490752 (.L 2228258 18432) (.L 2228273 110592)) (.N 2228481 559872 (.L 2228480 417024) (.L 2228496 838656))))) (.N 2293778 96768 (.N 2232353 36864 (.N 2232322 40896 (.N 2228528 580608 (.N 2228513 290304 (.L 2228512 1043712) .E) (.L 2232321 70848)) (.N 2232337 81792 (.L 2232323 0) (.L 2232338 18432))) (.N 2236418 0 (.N 2232578 48384 (.L 2232577 164160) (.L 2232593 96768)) (.N 2293762 178848 (.L 2293761 282816) (.L 2293777 357696)))) (.N 3145776 373248 (.N 3145744 99144 (.N 3145728 31104 (.N 2297858 0 (.L 2293793 193536) .E) (.L 3145729 37224)) (.N 3145760 234576 (.L 3145745 81888) (.L 3145761 117840))) (.N 3145808 103680 (.N 3145792 331776 (.L 3145777 89856) (.L 3145793 20736)) (.N 3146000 399312 (.L 3145984 157824) (.L 3146016 699840)))))) (.N 3158018 0 (.N 3150097 139320 (.N 3149857 63936 (.N 3149840 54432 (.N 3149825 42768 (.N 3149824 20736 (.L 3146048 311040) .E) (.L 3149826 18672)) (.N 3149842 14976 (.L 3149841 69984) (.L 3149856 98496))) (.N 3149888 41472 (.N 3149872 103680 (.L 3149858 3456) (.L 3149873 20736)) (.N 3150081 129600 (.L 3150080 96768) (.L 3150096 191808)))) (.N 3153923 0 (.N 3150352 440640 (.N 3150128 124416 (.N 3150113 62208 (.L 3150112 233280) .E) (.L 3150336 331776)) (.N 3153921 15552 (.L 3150368 269568) (.L 3153922 8640))) (.N 3154177 36288 (.N 3153938 3456 (.L 3153937 17280) (.L 3153953 6912)) (.N 3154193 20736 (.L 3154178 10368) (.L 3154433 41472))))) (.N 3215378 20736 (.N 3211328 248832 (.N 3211296 402624 (.N 3211280 205056 (.N 3211265 151848 (.L 3211264 73728) .E) (.L 3211281 271296)) (.N 3211312 482112 (.L 3211297 286416) (.L 3211313 124416))) (.N 3211568 559872 (.N 3211536 705024 (.L 3211520 336384) (.L 3211552 927936)) (.N 3215362 40176 (.L 3215361 64800) (.L 3215377 80352)))) (.N 4194320 165888 (.N 3276801 237312 (.N 3215633 93312 (.N 3215617 147744 (.L 3215393 41472) .E) (.L 3219458 0)) (.N 3276833 186624 (.L 3276817 316224) (.L 3280898 0))) (.N 4198401 55296 (.N 4194352 435456 (.L 4194336 340992) (.L 4194368 248832)) (.N 4198433 41472 (.L 4198417 72576) (.L 4202498 0)))))))))
def bst14 : BST := .N 1057312 46944 bst14L bst14R
def bst15L : BST := (.N 131073 2116 (.N 9472 3840 (.N 4112 176 (.N 514 48 (.N 257 360 (.N 18 24 (.N 3 0 (.N 2 24 (.L 1 88) .E) (.N 17 176 (.L 16 270) .E)) (.N 48 540 (.N 33 176 (.L 32 540) .E) (.L 256 536))) (.N 288 2136 (.N 273 544 (.N 272 1338 (.L 258 48) .E) (.L 274 24)) (.N 512 2632 (.N 304 1596 (.L 289 368) .E) (.L 513 1104)))) (.N 816 2592 (.N 768 10224 (.N 544 6168 (.N 529 1120 (.L 528 5220) .E) (.N 560 2976 (.L 545 384) .E)) (.N 785 1152 (.N 784 15012 (.L 769 2256) .E) (.L 800 11520))) (.N 1280 55680 (.N 1040 28224 (.N 1025 2304 (.L 1024 29424) .E) (.L 1056 10368)) (.N 4097 98 (.N 4096 88 (.L 1296 25920) .E) (.L 4098 24))))) (.N 5121 1728 (.N 4610 48 (.N 4368 860 (.N 4352 518 (.N 4128 176 (.L 4113 98) .E) (.N 4354 48 (.L 4353 388) .E)) (.N 4608 2404 (.N 4384 684 (.L 4369 290) .E) (.L 4609 1108))) (.N 4865 2016 (.N 4640 1720 (.N 4625 528 (.L 4624 3088) .E) (.L 4864 8412)) (.N 4896 2400 (.N 4881 432 (.L 4880 7560) .E) (.L 5120 20496)))) (.N 8464 136 (.N 8192 24 (.N 5376 29760 (.N 5152 1152 (.L 5136 10752) .E) (.L 5392 5760)) (.N 8448 160 (.N 8208 24 (.L 8193 24) .E) (.L 8449 100))) (.N 8961 288 (.N 8720 464 (.N 8705 248 (.L 8704 736) .E) (.L 8960 2304)) (.N 9217 0 (.N 9216 4416 (.L 8976 912) .E) (.L 9232 768)))))) (.N 66592 16128 (.N 65810 144 (.N 65553 880 (.N 65536 442 (.N 12800 0 (.N 12544 0 (.L 12288 0) .E) (.N 13312 0 (.L 13056 0) .E)) (.N 65539 0 (.N 65538 184 (.L 65537 538) .E) (.L 65552 1150))) (.N 65792 2518 (.N 65569 684 (.N 65568 1948 (.L 65554 136) .E) (.L 65584 1596)) (.N 65808 5368 (.N 65794 376 (.L 65793 2108) .E) (.L 65809 2560)))) (.N 66096 6048 (.N 66050 384 (.N 65840 4104 (.N 65825 1296 (.L 65824 7068) .E) (.N 66049 6068 (.L 66048 11516) .E)) (.N 66080 17696 (.N 66065 4800 (.L 66064 19004) .E) (.L 66081 1152))) (.N 66336 26400 (.N 66320 47304 (.N 66305 11376 (.L 66304 40380) .E) (.L 66321 4320)) (.N 66561 10368 (.N 66560 100608 (.L 66352 3456) .E) (.L 66576 71616))))) (.N 70416 12000 (.N 69905 756 (.N 69664 368 (.N 69634 100 (.N 69633 338 (.L 69632 232) .E) (.N 69649 290 (.L 69648 416) .E)) (.N 69890 184 (.N 69889 1246 (.L 69888 1336) .E) (.L 69904 1936))) (.N 70160 6144 (.N 70145 3112 (.N 70144 5744 (.L 69920 1296) .E) (.L 70146 144)) (.N 70400 17520 (.N 70176 2624 (.L 70161 1104) .E) (.L 70401 4464)))) (.N 73985 184 (.N 70672 10752 (.N 70656 33792 (.N 70432 2304 (.L 70417 576) .E) (.L 70657 2304)) (.N 73744 24 (.N 73729 48 (.L 73728 24) .E) (.L 73984 168))) (.N 74496 1872 (.N 74241 400 (.N 74240 720 (.L 74000 144) .E) (.L 74256 432)) (.N 74752 2304 (.N 74512 576 (.L 74497 384) .E) (.L 131072 1328))))))) (.N 200961 1872 (.N 135456 1152 (.N 131600 40480 (.N 131330 1632 (.N 131104 4448 (.N 131088 3056 (.N 131075 0 (.L 131074 864) .E) (.N 131090 464 (.L 131089 2880) .E)) (.N 131328 7200 (.N 131120 2976 (.L 131105 1720) .E) (.L 131329 7616))) (.N 131361 2624 (.N 131346 432 (.N 131345 7368 (.L 131344 13200) .E) (.L 131360 14208)) (.N 131585 19192 (.N 131584 29952 (.L 131376 6048) .E) (.L 131586 1440)))) (.N 135169 720 (.N 131841 29184 (.N 131617 1536 (.N 131616 27968 (.L 131601 11200) .E) (.N 131840 90048 (.L 131632 5376) .E)) (.N 131872 25344 (.N 131857 6912 (.L 131856 78624) .E) (.L 135168 288))) (.N 135424 1632 (.N 135185 528 (.N 135184 480 (.L 135170 248) .E) (.L 135200 384)) (.N 135440 2112 (.N 135426 400 (.L 135425 2368) .E) (.L 135441 1104))))) (.N 196641 2400 (.N 139521 144 (.N 135712 1536 (.N 135682 192 (.N 135681 4832 (.L 135680 6336) .E) (.N 135697 1024 (.L 135696 5568) .E)) (.N 135952 6912 (.N 135937 4608 (.L 135936 15552) .E) (.L 139265 48))) (.N 196611 0 (.N 196609 4944 (.N 196608 1872 (.L 139777 192) .E) (.L 196610 2400)) (.N 196626 912 (.N 196625 5568 (.L 196624 3888) .E) (.L 196640 4896)))) (.N 196912 3456 (.N 196880 15264 (.N 196865 15552 (.N 196864 9648 (.L 196656 2592) .E) (.L 196866 3888)) (.N 196896 12960 (.N 196882 576 (.L 196881 11328) .E) (.L 196897 2304))) (.N 197137 10752 (.N 197122 2304 (.N 197121 31200 (.L 197120 35424) .E) (.L 197136 37728)) (.N 200706 288 (.N 200705 720 (.L 197152 16128) .E) (.L 200721 432)))))) (.N 1049090 384 (.N 1048594 184 (.N 262402 3840 (.N 262147 0 (.N 201217 2304 (.N 200977 576 (.L 200962 384) .E) (.N 262146 3072 (.L 262145 5184) .E)) (.N 262177 1152 (.N 262162 768 (.L 262161 4608) .E) (.L 262401 12672))) (.N 1048577 520 (.N 327682 0 (.N 266242 0 (.L 262417 5760) .E) (.L 1048576 416)) (.N 1048592 1222 (.N 1048579 0 (.L 1048578 184) .E) (.L 1048593 1022)))) (.N 1048848 5604 (.N 1048625 480 (.N 1048610 48 (.N 1048609 1164 (.L 1048608 2516) .E) (.L 1048624 3084)) (.N 1048833 2032 (.N 1048832 2336 (.L 1048640 1488) .E) (.L 1048834 376))) (.N 1048880 7704 (.N 1048864 8928 (.N 1048850 192 (.L 1048849 2966) .E) (.L 1048865 2208)) (.N 1049088 10608 (.N 1048896 2112 (.L 1048881 432) .E) (.L 1049089 5872))))) (.N 1052689 578 (.N 1049376 33792 (.N 1049152 1152 (.N 1049120 22264 (.N 1049105 5616 (.L 1049104 19708) .E) (.N 1049136 11424 (.L 1049121 2016) .E)) (.N 1049360 49296 (.N 1049345 11136 (.L 1049344 37200) .E) (.L 1049361 5184))) (.N 1052672 288 (.N 1049616 76224 (.N 1049600 93504 (.L 1049392 6912) .E) (.L 1049632 21888)) (.N 1052675 0 (.N 1052674 180 (.L 1052673 458) .E) (.L 1052688 632)))) (.N 1052946 72 (.N 1052928 1568 (.N 1052705 288 (.N 1052704 848 (.L 1052690 80) .E) (.L 1052720 480)) (.N 1052944 2736 (.N 1052930 336 (.L 1052929 1634) .E) (.L 1052945 1444))) (.N 1053185 4048 (.N 1052976 912 (.N 1052961 400 (.L 1052960 2688) .E) (.L 1053184 6528)) (.N 1053201 2096 (.N 1053200 8368 (.L 1053186 288) .E) (.L 1053216 5216))))))))
def bst15R : BST := (.N 2097185 4120 (.N 1118465 3240 (.N 1114144 6096 (.N 1057056 144 (.N 1056769 128 (.N 1053472 4608 (.N 1053441 5952 (.N 1053440 19584 (.L 1053232 768) .E) (.N 1053457 1152 (.L 1053456 16128) .E)) (.N 1053712 14592 (.N 1053697 3456 (.L 1053696 37632) .E) (.L 1056768 48))) (.N 1057024 288 (.N 1056785 80 (.N 1056784 72 (.L 1056770 40) .E) (.L 1056800 48)) (.N 1057040 336 (.N 1057026 48 (.L 1057025 416) .E) (.L 1057041 152)))) (.N 1060865 0 (.N 1057312 192 (.N 1057282 0 (.N 1057281 832 (.L 1057280 1152) .E) (.N 1057297 128 (.L 1057296 912) .E)) (.N 1057552 1152 (.N 1057537 768 (.L 1057536 2880) .E) (.L 1057792 3456))) (.N 1114114 996 (.N 1114112 1344 (.N 1061377 0 (.L 1061121 0) .E) (.L 1114113 2218)) (.N 1114129 3622 (.N 1114128 3472 (.L 1114115 0) .E) (.L 1114130 768))))) (.N 1114641 14144 (.N 1114386 720 (.N 1114368 7080 (.N 1114160 6048 (.N 1114146 144 (.L 1114145 3208) .E) (.N 1114176 2112 (.L 1114161 912) .E)) (.N 1114384 14512 (.N 1114370 1896 (.L 1114369 7898) .E) (.L 1114385 9188))) (.N 1114432 1920 (.N 1114416 11904 (.N 1114401 4912 (.L 1114400 18768) .E) (.L 1114417 576)) (.N 1114626 1728 (.N 1114625 19936 (.L 1114624 28944) .E) (.L 1114640 43744)))) (.N 1118209 1032 (.N 1114881 30912 (.N 1114672 10752 (.N 1114657 3072 (.L 1114656 36480) .E) (.L 1114880 86256)) (.N 1114912 33408 (.N 1114897 9216 (.L 1114896 84576) .E) (.L 1118208 384))) (.N 1118226 152 (.N 1118224 768 (.N 1118211 0 (.L 1118210 480) .E) (.L 1118225 1088)) (.N 1118256 432 (.N 1118241 400 (.L 1118240 912) .E) (.L 1118464 2016)))))) (.N 1179921 14736 (.N 1122562 64 (.N 1118736 7680 (.N 1118497 384 (.N 1118481 2192 (.N 1118480 3072 (.L 1118466 744) .E) (.N 1118496 2448 (.L 1118482 96) .E)) (.N 1118721 6464 (.N 1118720 7488 (.L 1118512 576) .E) (.L 1118722 384))) (.N 1118992 9216 (.N 1118976 17856 (.N 1118752 3072 (.L 1118737 2048) .E) (.L 1118977 6144)) (.N 1122321 72 (.N 1122306 48 (.L 1122305 120) .E) (.L 1122561 312)))) (.N 1179680 7008 (.N 1179650 3016 (.N 1179648 2016 (.N 1122817 384 (.L 1122577 96) .E) (.L 1179649 5472)) (.N 1179665 7344 (.N 1179664 4656 (.L 1179651 0) .E) (.L 1179666 1712))) (.N 1179712 1152 (.N 1179696 5472 (.N 1179682 192 (.L 1179681 4768) .E) (.L 1179697 768)) (.N 1179906 4864 (.N 1179905 16864 (.L 1179904 9936) .E) (.L 1179920 17376))))) (.N 1187842 0 (.N 1183745 1056 (.N 1180161 33536 (.N 1179937 4608 (.N 1179936 17568 (.L 1179922 1152) .E) (.N 1180160 35424 (.L 1179952 6912) .E)) (.N 1180177 14080 (.N 1180176 41568 (.L 1180162 3072) .E) (.L 1180192 21120))) (.N 1183777 192 (.N 1183761 912 (.N 1183747 0 (.L 1183746 608) .E) (.L 1183762 128)) (.N 1184017 1152 (.N 1184002 768 (.L 1184001 2592) .E) (.L 1184257 3072)))) (.N 1249282 0 (.N 1245202 1536 (.N 1245187 0 (.N 1245186 4128 (.L 1245185 5904) .E) (.L 1245201 6192)) (.N 1245442 4992 (.N 1245441 13968 (.L 1245217 2304) .E) (.L 1245457 7488))) (.N 2097155 0 (.N 2097153 2056 (.N 2097152 1224 (.L 1310722 0) .E) (.L 2097154 968)) (.N 2097170 912 (.N 2097169 3788 (.L 2097168 3432) .E) (.L 2097184 6784))))))) (.N 2162944 9288 (.N 2101505 3648 (.N 2097681 15104 (.N 2097425 9632 (.N 2097232 0 (.N 2097201 1824 (.N 2097200 8160 (.L 2097186 288) .E) (.N 2097217 0 (.L 2097216 4224) .E)) (.N 2097410 1856 (.N 2097409 7304 (.L 2097408 6336) .E) (.L 2097424 14088))) (.N 2097457 1152 (.N 2097441 6400 (.N 2097440 20544 (.L 2097426 864) .E) (.L 2097456 15936)) (.N 2097665 18560 (.N 2097664 25632 (.L 2097472 3840) .E) (.L 2097680 42096)))) (.N 2101264 960 (.N 2097952 36864 (.N 2097712 14592 (.N 2097697 4224 (.L 2097696 39808) .E) (.N 2097936 81360 (.L 2097920 76032) .E)) (.N 2101250 632 (.N 2101249 1184 (.L 2101248 432) .E) (.L 2101251 0))) (.N 2101282 0 (.N 2101280 1344 (.N 2101266 304 (.L 2101265 1488) .E) (.L 2101281 800)) (.N 2101312 0 (.N 2101297 0 (.L 2101296 864) .E) (.L 2101504 2160))))) (.N 2105362 0 (.N 2101776 8832 (.N 2101537 768 (.N 2101521 2976 (.N 2101520 3648 (.L 2101506 992) .E) (.N 2101536 3456 (.L 2101522 192) .E)) (.N 2101761 7232 (.N 2101760 7776 (.L 2101552 1152) .E) (.L 2101762 576))) (.N 2102032 10368 (.N 2102016 18144 (.N 2101792 4224 (.L 2101777 2816) .E) (.L 2102017 6912)) (.N 2105347 0 (.N 2105346 96 (.L 2105345 192) .E) (.L 2105361 144)))) (.N 2162691 0 (.N 2105857 576 (.N 2105602 128 (.N 2105601 480 (.L 2105377 0) .E) (.L 2105617 192)) (.N 2162689 5328 (.N 2162688 1944 (.L 2109442 0) .E) (.L 2162690 3168))) (.N 2162721 6336 (.N 2162706 2208 (.N 2162705 8000 (.L 2162704 4824) .E) (.L 2162720 8064)) (.N 2162737 1536 (.N 2162736 7488 (.L 2162722 384) .E) (.L 2162752 2304)))))) (.N 3145746 2400 (.N 2167042 1024 (.N 2163216 40752 (.N 2162976 19584 (.N 2162960 17424 (.N 2162946 5152 (.L 2162945 16248) .E) (.N 2162962 1536 (.L 2162961 15968) .E)) (.N 2163200 32400 (.N 2162992 9216 (.L 2162977 6144) .E) (.L 2163201 32208))) (.N 2166787 0 (.N 2166785 1248 (.N 2163232 23040 (.L 2163217 15360) .E) (.L 2166786 832)) (.N 2166817 384 (.N 2166802 256 (.L 2166801 1248) .E) (.L 2167041 2976)))) (.N 2228481 13680 (.N 2228226 4544 (.N 2170882 0 (.N 2167297 3456 (.L 2167057 1536) .E) (.L 2228225 5904)) (.N 2228242 2048 (.N 2228241 6816 (.L 2228227 0) .E) (.L 2228257 3072))) (.N 3145728 1728 (.N 2232322 0 (.N 2228497 8064 (.L 2228482 5376) .E) (.L 2293762 0)) (.N 3145744 4536 (.N 3145730 2976 (.L 3145729 4752) .E) (.L 3145745 7776))))) (.N 3149842 384 (.N 3146016 19440 (.N 3145792 3456 (.N 3145762 576 (.N 3145761 7104 (.L 3145760 8208) .E) (.N 3145777 2304 (.L 3145776 8640) .E)) (.N 3146000 15984 (.N 3145985 14400 (.L 3145984 8064) .E) (.L 3146001 15480))) (.N 3146272 22464 (.N 3146240 27648 (.N 3146032 10368 (.L 3146017 6912) .E) (.L 3146256 36720)) (.N 3149827 0 (.N 3149826 960 (.L 3149825 1296) .E) (.L 3149841 1440)))) (.N 3211282 2304 (.N 3150337 3456 (.N 3150082 1152 (.N 3150081 3024 (.L 3149857 576) .E) (.L 3150097 1728)) (.N 3211266 4464 (.N 3211265 5400 (.L 3153922 0) .E) (.L 3211281 6696))) (.N 3276802 0 (.N 3211537 7776 (.N 3211521 12312 (.L 3211297 3456) .E) (.L 3215362 0)) (.N 4194337 3456 (.N 4194321 6048 (.L 4194305 4608) .E) (.L 4198402 0))))))))
def bst15 : BST := .N 1053217 192 bst15L bst15R
def bst16L : BST := (.N 196624 1440 (.N 66560 1728 (.N 4624 96 (.N 528 184 (.N 257 8 (.N 17 4 (.N 2 0 (.L 1 4) (.L 16 28)) (.N 256 58 (.L 32 28) .E)) (.N 288 60 (.N 273 4 (.L 272 88) .E) (.N 513 8 (.L 512 180) .E))) (.N 4112 16 (.N 1024 384 (.N 768 372 (.L 544 64) (.L 784 192)) (.N 4097 4 (.L 4096 16) .E)) (.N 4368 52 (.N 4353 8 (.L 4352 68) .E) (.N 4609 8 (.L 4608 200) .E)))) (.N 65553 22 (.N 8960 72 (.N 8192 0 (.N 4880 72 (.L 4864 360) (.L 5120 288)) (.N 8704 56 (.L 8448 16) .E)) (.N 65537 30 (.N 65536 92 (.L 9216 0) .E) (.N 65552 152 (.L 65538 0) .E))) (.N 66048 1072 (.N 65808 452 (.N 65792 370 (.L 65568 120) (.L 65793 62)) (.N 65824 228 (.L 65809 24) .E)) (.N 66080 192 (.N 66064 840 (.L 66049 64) .E) (.N 66320 720 (.L 66304 1980) .E))))) (.N 131345 72 (.N 73728 0 (.N 70144 668 (.N 69888 252 (.N 69633 16 (.L 69632 56) (.L 69648 56)) (.N 69904 164 (.L 69889 34) .E)) (.N 70400 924 (.N 70160 228 (.L 70145 24) .E) (.N 70656 384 (.L 70416 96) .E))) (.N 131088 584 (.N 131072 404 (.N 74240 112 (.L 73984 40) (.L 74496 96)) (.N 131074 0 (.L 131073 144) .E)) (.N 131328 1568 (.N 131104 360 (.L 131089 80) .E) (.N 131344 1544 (.L 131329 288) .E)))) (.N 135425 84 (.N 131856 1152 (.N 131600 2224 (.N 131584 3992 (.L 131360 528) (.L 131585 240)) (.N 131840 5760 (.L 131616 256) .E)) (.N 135169 40 (.N 135168 128 (.L 132096 3072) .E) (.N 135424 608 (.L 135184 128) .E))) (.N 139264 0 (.N 135681 32 (.N 135680 1344 (.L 135440 320) .E) (.N 135936 1152 (.L 135696 256) .E)) (.N 196608 1104 (.N 139776 96 (.L 139520 48) .E) (.N 196610 0 (.L 196609 420) .E)))))) (.N 1052672 88 (.N 262401 960 (.N 200705 48 (.N 196896 576 (.N 196865 780 (.N 196640 672 (.L 196625 180) (.L 196864 4128)) (.N 196881 96 (.L 196880 3168) .E)) (.N 197136 2688 (.N 197121 384 (.L 197120 8544) .E) (.N 200704 144 (.L 197376 7488) .E))) (.N 262145 576 (.N 200976 288 (.N 200960 720 (.L 200720 144) (.L 200961 96)) (.N 262144 1440 (.L 201216 1152) .E)) (.N 262161 192 (.N 262160 1728 (.L 262146 0) .E) (.N 262400 5184 (.L 262176 576) .E)))) (.N 1048832 356 (.N 1048578 0 (.N 327681 0 (.N 262656 7488 (.L 262416 2880) (.L 266241 0)) (.N 1048577 30 (.L 1048576 90) .E)) (.N 1048608 204 (.N 1048593 30 (.L 1048592 178) .E) (.N 1048624 84 (.L 1048609 8) .E))) (.N 1049089 64 (.N 1048864 384 (.N 1048848 520 (.L 1048833 62) (.L 1048849 32)) (.N 1049088 1028 (.L 1048880 72) .E)) (.N 1049344 1920 (.N 1049120 336 (.L 1049104 972) .E) (.N 1049600 1728 (.L 1049360 864) .E))))) (.N 1057296 32 (.N 1053200 428 (.N 1052929 60 (.N 1052689 14 (.N 1052674 0 (.L 1052673 30) (.L 1052688 120)) (.N 1052928 342 (.L 1052704 64) .E)) (.N 1052960 84 (.N 1052945 12 (.L 1052944 312) .E) (.N 1053185 48 (.L 1053184 860) .E))) (.N 1056784 24 (.N 1053696 576 (.N 1053440 1200 (.L 1053216 32) (.L 1053456 192)) (.N 1056769 8 (.L 1056768 24) .E)) (.N 1057040 48 (.N 1057025 12 (.L 1057024 112) .E) (.N 1057281 0 (.L 1057280 240) .E)))) (.N 1114368 1634 (.N 1114114 0 (.N 1061376 0 (.N 1060864 0 (.L 1057536 192) (.L 1061120 0)) (.N 1114113 168 (.L 1114112 442) .E)) (.N 1114144 668 (.N 1114129 132 (.L 1114128 746) .E) (.N 1114160 180 (.L 1114145 24) .E))) (.N 1114624 4096 (.N 1114385 120 (.N 1114384 1904 (.L 1114369 330) .E) (.N 1114416 96 (.L 1114400 972) .E)) (.N 1114656 512 (.N 1114640 2768 (.L 1114625 288) .E) (.N 1114896 1536 (.L 1114880 6000) .E)))))))
def bst16R : BST := (.N 2105345 16 (.N 1245185 816 (.N 1179664 1952 (.N 1118721 64 (.N 1118464 872 (.N 1118224 288 (.N 1118209 86 (.L 1118208 232) (.L 1118210 0)) (.N 1118240 112 (.L 1118225 30) .E)) (.N 1118481 16 (.N 1118480 624 (.L 1118465 154) .E) (.N 1118720 1792 (.L 1118496 96) .E))) (.N 1122561 16 (.N 1122305 8 (.N 1118976 1536 (.L 1118736 512) (.L 1122304 24)) (.N 1122560 120 (.L 1122320 24) .E)) (.N 1179648 1328 (.N 1122816 192 (.L 1122576 48) .E) (.N 1179650 0 (.L 1179649 548) .E)))) (.N 1180416 8064 (.N 1179920 4064 (.N 1179696 192 (.N 1179680 1312 (.L 1179665 332) (.L 1179681 32)) (.N 1179905 960 (.L 1179904 4544) .E)) (.N 1180160 9120 (.N 1179936 1152 (.L 1179921 192) .E) (.N 1180176 3520 (.L 1180161 512) .E))) (.N 1184000 1056 (.N 1183760 336 (.N 1183745 112 (.L 1183744 288) (.L 1183746 0)) (.N 1183776 96 (.L 1183761 32) .E)) (.N 1184256 1536 (.N 1184016 576 (.L 1184001 192) .E) (.N 1245184 1872 (.L 1187841 0) .E))))) (.N 2097664 3760 (.N 2097154 0 (.N 1245456 3744 (.N 1245216 1152 (.N 1245200 2448 (.L 1245186 0) (.L 1245201 384)) (.N 1245441 1248 (.L 1245440 5904) .E)) (.N 1310721 0 (.N 1249281 0 (.L 1245696 8064) .E) (.N 2097153 164 (.L 2097152 416) .E))) (.N 2097408 1504 (.N 2097185 48 (.N 2097169 156 (.L 2097168 780) (.L 2097184 848)) (.N 2097216 0 (.L 2097200 360) .E)) (.N 2097425 144 (.N 2097424 1968 (.L 2097409 320) .E) (.N 2097456 192 (.L 2097440 1248) .E)))) (.N 2101281 0 (.N 2101248 288 (.N 2097920 5616 (.N 2097680 2912 (.L 2097665 288) (.L 2097696 704)) (.N 2098176 3456 (.L 2097936 1728) .E)) (.N 2101264 400 (.N 2101250 0 (.L 2101249 116) .E) (.N 2101280 224 (.L 2101265 60) .E))) (.N 2101536 192 (.N 2101505 200 (.N 2101504 992 (.L 2101296 0) .E) (.N 2101521 32 (.L 2101520 832) .E)) (.N 2101776 704 (.N 2101761 96 (.L 2101760 1984) .E) (.N 2105344 48 (.L 2102016 1728) .E)))))) (.N 3145730 0 (.N 2163456 7776 (.N 2162704 2144 (.N 2105616 96 (.N 2105376 0 (.N 2105360 48 (.L 2105346 0) (.L 2105361 0)) (.N 2105601 32 (.L 2105600 192) .E)) (.N 2162688 1344 (.N 2109441 0 (.L 2105856 288) .E) (.N 2162690 0 (.L 2162689 584) .E))) (.N 2162960 4352 (.N 2162736 384 (.N 2162720 1728 (.L 2162705 424) (.L 2162721 64)) (.N 2162945 1000 (.L 2162944 4392) .E)) (.N 2163200 8688 (.N 2162976 1536 (.L 2162961 256) .E) (.N 2163216 3840 (.L 2163201 576) .E)))) (.N 2228225 928 (.N 2167040 1248 (.N 2166800 480 (.N 2166785 160 (.L 2166784 384) (.L 2166786 0)) (.N 2166816 192 (.L 2166801 64) .E)) (.N 2167296 1728 (.N 2167056 768 (.L 2167041 256) .E) (.N 2228224 2016 (.L 2170881 0) .E))) (.N 2228496 4032 (.N 2228256 1536 (.N 2228240 2784 (.L 2228226 0) (.L 2228241 512)) (.N 2228481 1344 (.L 2228480 5904) .E)) (.N 2293761 0 (.N 2232321 0 (.L 2228736 7776) .E) (.N 3145729 552 (.L 3145728 1224) .E))))) (.N 3211264 1944 (.N 3146256 3744 (.N 3145985 936 (.N 3145761 96 (.N 3145745 456 (.L 3145744 2088) (.L 3145760 1920)) (.N 3145984 3888 (.L 3145776 576) .E)) (.N 3146016 1728 (.N 3146001 288 (.L 3146000 4176) .E) (.N 3146241 576 (.L 3146240 7632) .E))) (.N 3149856 288 (.N 3149826 0 (.N 3149824 432 (.L 3146496 6912) (.L 3149825 192)) (.N 3149841 96 (.L 3149840 576) .E)) (.N 3150096 864 (.N 3150081 288 (.L 3150080 1296) .E) (.N 3153921 0 (.L 3150336 1728) .E)))) (.N 4194305 864 (.N 3211521 1296 (.N 3211281 576 (.N 3211266 0 (.L 3211265 936) (.L 3211280 2808)) (.N 3211520 5400 (.L 3211296 1728) .E)) (.N 3215361 0 (.N 3211776 6912 (.L 3211536 3888) .E) (.N 4194304 1728 (.L 3276801 0) .E))) (.N 4194561 1152 (.N 4194321 576 (.N 4194320 2592 (.L 4194306 0) .E) (.N 4194560 4608 (.L 4194336 1728) .E)) (.N 4198401 0 (.N 4194816 5760 (.L 4194576 3456) .E) (.N 5242881 0 (.L 4259841 0) .E)))))))
def bst16 : BST := .N 1115136 3456 bst16L bst16R
def bst17 : BST := (.N 1048608 112 (.N 66320 240 (.N 4864 156 (.N 784 72 (.N 272 36 (.N 33 0 (.N 17 0 (.N 16 12 (.L 1 0) .E) (.L 32 24)) (.N 256 16 (.L 48 24) (.L 257 0))) (.N 513 0 (.N 304 24 (.N 288 48 (.L 273 0) .E) (.L 512 48)) (.N 544 48 (.L 528 72) (.L 768 96)))) (.N 4353 8 (.N 4112 28 (.N 4097 4 (.N 4096 14 (.L 1024 96) .E) (.L 4098 0)) (.N 4128 28 (.L 4113 4) (.L 4352 46))) (.N 4608 108 (.N 4369 4 (.L 4368 64) (.L 4384 36)) (.N 4624 88 (.L 4609 8) (.L 4640 16))))) (.N 65538 0 (.N 8704 64 (.N 8208 16 (.N 8192 16 (.N 5120 96 (.L 4880 48) .E) (.L 8193 4)) (.N 8449 4 (.L 8448 40) (.L 8464 24))) (.N 12544 0 (.N 8960 48 (.N 8720 16 (.L 8705 0) .E) (.L 12288 0)) (.N 65536 42 (.L 12800 0) (.L 65537 12)))) (.N 65809 16 (.N 65584 84 (.N 65568 140 (.N 65553 16 (.L 65552 98) .E) (.L 65569 8)) (.N 65793 24 (.L 65792 142) (.L 65808 236))) (.N 66049 24 (.N 65840 48 (.L 65824 204) (.L 66048 348)) (.N 66080 128 (.L 66064 356) (.L 66304 540)))))) (.N 131345 48 (.N 73729 8 (.N 69889 30 (.N 69648 96 (.N 69633 22 (.N 69632 64 (.L 66560 384) .E) (.L 69634 0)) (.N 69664 64 (.L 69649 14) (.L 69888 168))) (.N 70145 16 (.N 69920 48 (.N 69905 8 (.L 69904 160) .E) (.L 70144 288)) (.N 70400 240 (.L 70160 128) (.L 73728 24)))) (.N 131088 368 (.N 74240 48 (.N 73985 8 (.N 73984 48 (.L 73744 24) .E) (.L 74000 24)) (.N 131073 80 (.L 131072 208) (.L 131074 0))) (.N 131120 96 (.N 131104 352 (.L 131089 72) (.L 131105 16)) (.N 131329 120 (.L 131328 560) (.L 131344 640))))) (.N 196608 432 (.N 135184 144 (.N 131840 864 (.N 131585 80 (.N 131584 992 (.L 131360 288) .E) (.L 131600 544)) (.N 135169 48 (.L 135168 120) (.L 135170 0))) (.N 135425 48 (.N 135200 48 (.L 135185 16) (.L 135424 240)) (.N 135680 240 (.L 135440 144) (.L 139265 0)))) (.N 197120 864 (.N 196640 288 (.N 196624 576 (.N 196610 0 (.L 196609 192) .E) (.L 196625 96)) (.N 196865 192 (.L 196864 864) (.L 196880 576))) (.N 1048577 8 (.N 262145 0 (.L 200705 0) (.L 1048576 28)) (.N 1048592 70 (.L 1048578 0) (.L 1048593 12))))))) (.N 1118465 40 (.N 1056769 8 (.N 1052673 18 (.N 1048880 48 (.N 1048833 16 (.N 1048640 0 (.N 1048624 84 (.L 1048609 8) .E) (.L 1048832 96)) (.N 1048849 12 (.L 1048848 172) (.L 1048864 168))) (.N 1049344 384 (.N 1049104 268 (.N 1049089 16 (.L 1049088 240) .E) (.L 1049120 112)) (.N 1049600 288 (.L 1049360 192) (.L 1052672 48)))) (.N 1052944 136 (.N 1052705 0 (.N 1052689 14 (.N 1052688 80 (.L 1052674 0) .E) (.L 1052704 64)) (.N 1052928 128 (.L 1052720 0) (.L 1052929 26))) (.N 1053185 16 (.N 1052960 48 (.L 1052945 8) (.L 1053184 224)) (.N 1053440 192 (.L 1053200 112) (.L 1056768 24))))) (.N 1114160 96 (.N 1060865 0 (.N 1057024 48 (.N 1056785 0 (.N 1056784 24 (.L 1056770 0) .E) (.L 1056800 0)) (.N 1057040 24 (.L 1057025 8) (.L 1057280 48))) (.N 1114128 272 (.N 1114113 58 (.L 1114112 144) (.L 1114114 0)) (.N 1114144 288 (.L 1114129 58) (.L 1114145 16)))) (.N 1114880 624 (.N 1114400 240 (.N 1114384 480 (.N 1114369 90 (.L 1114368 392) .E) (.L 1114385 40)) (.N 1114625 64 (.L 1114624 704) (.L 1114640 416))) (.N 1118224 120 (.N 1118209 40 (.L 1118208 96) (.L 1118210 0)) (.N 1118240 48 (.L 1118225 16) (.L 1118464 192)))))) (.N 2101250 0 (.N 2097154 0 (.N 1179680 240 (.N 1179649 144 (.N 1122305 0 (.N 1118720 192 (.L 1118480 120) .E) (.L 1179648 312)) (.N 1179664 432 (.L 1179650 0) (.L 1179665 80))) (.N 1183745 0 (.N 1179920 432 (.N 1179905 144 (.L 1179904 624) .E) (.L 1180160 624)) (.N 2097152 96 (.L 1245185 0) (.L 2097153 40)))) (.N 2097425 32 (.N 2097200 96 (.N 2097184 224 (.N 2097169 44 (.L 2097168 192) .E) (.L 2097185 16)) (.N 2097409 64 (.L 2097408 264) (.L 2097424 344))) (.N 2097680 304 (.N 2097664 480 (.L 2097440 192) (.L 2097665 48)) (.N 2101248 72 (.L 2097920 432) (.L 2101249 32))))) (.N 2162960 312 (.N 2162688 216 (.N 2101505 32 (.N 2101280 48 (.N 2101265 16 (.L 2101264 96) .E) (.L 2101504 144)) (.N 2101760 144 (.L 2101520 96) (.L 2105345 0))) (.N 2162705 64 (.N 2162690 0 (.L 2162689 104) (.L 2162704 312)) (.N 2162944 432 (.L 2162720 192) (.L 2162945 104)))) (.N 3145760 144 (.N 3145729 72 (.N 2228225 0 (.N 2166785 0 (.L 2163200 432) .E) (.L 3145728 144)) (.N 3145744 216 (.L 3145730 0) (.L 3145745 48))) (.N 3146240 288 (.N 3145985 72 (.L 3145984 288) (.L 3146000 216)) (.N 3211265 0 (.L 3149825 0) (.L 4194305 0))))))))
def bst18 : BST := (.N 131328 40 (.N 8704 0 (.N 768 72 (.N 272 28 (.N 17 4 (.N 2 0 (.L 1 4) (.L 16 12)) (.N 256 20 (.L 32 12) (.L 257 8))) (.N 513 8 (.N 288 16 (.L 273 4) (.L 512 48)) (.N 544 8 (.L 528 40) .E))) (.N 4368 6 (.N 4097 2 (.N 1024 48 (.L 784 24) (.L 4096 4)) (.N 4352 10 (.L 4112 4) (.L 4353 2))) (.N 4864 12 (.N 4609 0 (.L 4608 16) (.L 4624 4)) (.N 8448 0 (.L 8192 0) .E)))) (.N 66304 60 (.N 65793 14 (.N 65552 24 (.N 65537 10 (.L 65536 16) (.L 65538 0)) (.N 65568 16 (.L 65553 6) (.L 65792 42))) (.N 66048 72 (.N 65809 4 (.L 65808 40) (.L 65824 12)) (.N 66064 32 (.L 66049 8) .E))) (.N 70144 8 (.N 69888 8 (.N 69633 2 (.L 69632 4) (.L 69648 4)) (.N 69904 4 (.L 69889 2) .E)) (.N 131088 24 (.N 131073 12 (.L 131072 20) (.L 131074 0)) (.N 131104 8 (.L 131089 4) .E))))) (.N 1052929 2 (.N 1048833 12 (.N 1048578 0 (.N 135169 0 (.N 131344 24 (.L 131329 12) (.L 131584 40)) (.N 1048576 12 (.L 196609 0) (.L 1048577 8))) (.N 1048609 0 (.N 1048593 6 (.L 1048592 20) (.L 1048608 16)) (.N 1048832 32 (.L 1048624 0) .E))) (.N 1052672 4 (.N 1049088 56 (.N 1048849 4 (.L 1048848 34) (.L 1048864 12)) (.N 1049104 28 (.L 1049089 8) (.L 1049344 48))) (.N 1052689 0 (.N 1052674 0 (.L 1052673 2) (.L 1052688 4)) (.N 1052928 8 (.L 1052704 0) .E)))) (.N 1179649 0 (.N 1114129 4 (.N 1114112 16 (.N 1053184 8 (.L 1052944 4) (.L 1056769 0)) (.N 1114114 0 (.L 1114113 10) (.L 1114128 20))) (.N 1114384 20 (.N 1114368 32 (.L 1114144 8) (.L 1114369 10)) (.N 1118209 0 (.L 1114624 32) .E))) (.N 2097408 24 (.N 2097168 16 (.N 2097153 8 (.L 2097152 12) (.L 2097154 0)) (.N 2097184 8 (.L 2097169 4) .E)) (.N 2101249 0 (.N 2097424 16 (.L 2097409 8) (.L 2097664 24)) (.N 3145729 0 (.L 2162689 0) .E))))))
def bst19 : BST := (.N 1048577 0 (.N 65792 10 (.N 4096 2 (.N 256 4 (.N 16 2 (.L 1 0) .E) (.N 512 4 (.L 272 2) .E)) (.N 65536 8 (.N 4608 0 (.L 4352 2) .E) (.N 65552 4 (.L 65537 0) .E))) (.N 131073 0 (.N 69632 4 (.N 66048 4 (.L 65808 2) .E) (.N 131072 20 (.L 69888 2) .E)) (.N 135168 4 (.N 131328 12 (.L 131088 4) .E) (.N 1048576 6 (.L 196608 24) .E)))) (.N 1114113 0 (.N 1052672 4 (.N 1048832 8 (.N 1048608 0 (.L 1048592 4) .E) (.N 1049088 4 (.L 1048848 2) .E)) (.N 1052928 2 (.N 1052688 0 (.L 1052673 0) .E) (.N 1114112 16 (.L 1056768 0) .E))) (.N 2097153 0 (.N 1118208 4 (.N 1114368 10 (.L 1114128 4) .E) (.N 2097152 12 (.L 1179648 20) .E)) (.N 2101248 4 (.N 2097408 8 (.L 2097168 4) .E) (.N 3145728 12 (.L 2162688 16) .E)))))
def bst20 : BST := (.N 65537 0 (.N 4096 2 (.N 256 2 (.N 32 2 (.L 16 2) .E) (.N 512 2 (.L 272 2) .E)) (.N 4352 2 (.N 4112 2 (.L 4097 0) .E) (.N 65536 4 (.L 8192 2) .E))) (.N 1048577 0 (.N 69632 4 (.N 65792 4 (.L 65552 4) .E) (.N 1048576 2 (.L 131072 8) .E)) (.N 1052672 2 (.N 1048832 2 (.L 1048592 2) .E) (.N 2097152 2 (.L 1114112 4) .E))))
def bst21 : BST := (.N 4096 1 (.N 16 2 (.L 1 1) (.L 256 2)) (.N 1048576 1 (.L 65536 2) .E))

lemma chk_21 : BST.checkAll (fun aa ab ac bb bc cc => finalWeight ⟨aa, ab, ac, bb, bc, cc⟩) bst21 = true := by rfl
lemma ok_21 : BST.allKeysOk 0 0 0 bst21 = true := by rfl

lemma chk_20 : BST.checkAll (evalA bst21) bst20 = true := by rfl
lemma cl_20 : BST.checkAllClosed (closedA 0 0 0 bst21) bst20 = true := by rfl
lemma ok_20 : BST.allKeysOk 1 0 0 bst20 = true := by rfl
lemma chk_19 : BST.checkAll (evalB bst20) bst19 = true := by rfl
lemma cl_19 : BST.checkAllClosed (closedB 1 0 0 bst20) bst19 = true := by rfl
lemma ok_19 : BST.allKeysOk 1 1 0 bst19 = true := by rfl
lemma chk_18 : BST.checkAll (evalC bst19) bst18 = true := by decide
lemma cl_18 : BST.checkAllClosed (closedC 1 1 0 bst19) bst18 = true := by rfl
lemma ok_18 : BST.allKeysOk 1 1 1 bst18 = true := by rfl
lemma chk_17 : BST.checkAll (evalA bst18) bst17 = true := by rfl
lemma cl_17 : BST.checkAllClosed (closedA 1 1 1 bst18) bst17 = true := by rfl
lemma ok_17 : BST.allKeysOk 2 1 1 bst17 = true := by rfl
lemma chk_16 : BST.checkAll (evalB bst17) bst16 = true := by rfl
lemma cl_16 : BST.checkAllClosed (closedB 2 1 1 bst17) bst16 = true := by rfl
lemma ok_16 : BST.allKeysOk 2 2 1 bst16 = true := by rfl
lemma chk_15 : BST.checkAll (evalC bst16) bst15 = true := by decide
lemma cl_15 : BST.checkAllClosed (closedC 2 2 1 bst16) bst15 = true := by rfl
lemma ok_15 : BST.allKeysOk 2 2 2 bst15 = true := by rfl
lemma chk_14 : BST.checkAll (evalA bst15) bst14 = true := by rfl
lemma cl_14 : BST.checkAllClosed (closedA 2 2 2 bst15) bst14 = true := by rfl
lemma ok_14 : BST.allKeysOk 3 2 2 bst14 = true := by rfl
lemma chk_13 : BST.checkAll (evalB bst14) bst13 = true := by rfl
lemma cl_13 : BST.checkAllClosed (closedB 3 2 2 bst14) bst13 = true := by rfl
lemma ok_13 : BST.allKeysOk 3 3 2 bst13 = true := by rfl
lemma chk_12 : BST.checkAll (evalC bst13) bst12 = true := by decide
lemma cl_12 : BST.checkAllClosed (closedC 3 3 2 bst13) bst12 = true := by rfl
lemma ok_12 : BST.allKeysOk 3 3 3 bst12 = true := by rfl
lemma chk_11 : BST.checkAll (evalA bst12) bst11 = true := by rfl
lemma cl_11 : BST.checkAllClosed (closedA 3 3 3 bst12) bst11 = true := by rfl
lemma ok_11 : BST.allKeysOk 4 3 3 bst11 = true := by rfl
lemma chk_10 : BST.checkAll (evalB bst11) bst10 = true := by rfl
lemma cl_10 : BST.checkAllClosed (closedB 4 3 3 bst11) bst10 = true := by rfl
lemma ok_10 : BST.allKeysOk 4 4 3 bst10 = true := by rfl
lemma chk_9 : BST.checkAll (evalC bst10) bst9 = true := by decide
lemma cl_9 : BST.checkAllClosed (closedC 4 4 3 bst10) bst9 = true := by rfl
lemma ok_9 : BST.allKeysOk 4 4 4 bst9 = true := by rfl
lemma chk_8 : BST.checkAll (evalA bst9) bst8 = true := by rfl
lemma cl_8 : BST.checkAllClosed (closedA 4 4 4 bst9) bst8 = true := by rfl
lemma ok_8 : BST.allKeysOk 5 4 4 bst8 = true := by rfl
lemma chk_7 : BST.checkAll (evalB bst8) bst7 = true := by rfl
lemma cl_7 : BST.checkAllClosed (closedB 5 4 4 bst8) bst7 = true := by rfl
lemma ok_7 : BST.allKeysOk 5 5 4 bst7 = true := by rfl
lemma chk_6 : BST.checkAll (evalC bst7) bst6 = true := by decide
lemma cl_6 : BST.checkAllClosed (closedC 5 5 4 bst7) bst6 = true := by rfl
lemma ok_6 : BST.allKeysOk 5 5 5 bst6 = true := by rfl
lemma chk_5 : BST.checkAll (evalA bst6) bst5 = true := by rfl
lemma cl_5 : BST.checkAllClosed (closedA 5 5 5 bst6) bst5 = true := by rfl
lemma ok_5 : BST.allKeysOk 6 5 5 bst5 = true := by rfl
lemma chk_4 : BST.checkAll (evalB bst5) bst4 = true := by rfl
lemma cl_4 : BST.checkAllClosed (closedB 6 5 5 bst5) bst4 = true := by rfl
lemma ok_4 : BST.allKeysOk 6 6 5 bst4 = true := by rfl
lemma chk_3 : BST.checkAll (evalC bst4) bst3 = true := by decide
lemma cl_3 : BST.checkAllClosed (closedC 6 6 5 bst4) bst3 = true := by rfl
lemma ok_3 : BST.allKeysOk 6 6 6 bst3 = true := by rfl
lemma chk_2 : BST.checkAll (evalA bst3) bst2 = true := by rfl
lemma cl_2 : BST.checkAllClosed (closedA 6 6 6 bst3) bst2 = true := by rfl
lemma ok_2 : BST.allKeysOk 7 6 6 bst2 = true := by rfl
lemma chk_1 : BST.checkAll (evalB bst2) bst1 = true := by rfl
lemma cl_1 : BST.checkAllClosed (closedB 7 6 6 bst2) bst1 = true := by rfl
lemma ok_1 : BST.allKeysOk 7 7 6 bst1 = true := by rfl
lemma chk_0 : BST.checkAll (evalC bst1) bst0 = true := by decide
lemma cl_0 : BST.checkAllClosed (closedC 7 7 6 bst1) bst0 = true := by rfl

lemma bst21_sound : ∀ s, allCoordsLt16 s → BST.mem (packSt s) bst21 = true →
    BST.get (packSt s) bst21 = dpR 0 s := by
  intro s hlt hmem
  rw [bst_checkAll_mem (fun aa ab ac bb bc cc => finalWeight ⟨aa, ab, ac, bb, bc, cc⟩) (packSt s) bst21 chk_21 hmem,
      unpack_packSt hlt]
  rfl

lemma bst20_sound : ∀ s, allCoordsLt16 s → BST.mem (packSt s) bst20 = true →
    BST.get (packSt s) bst20 = dpR 1 s := by
  intro s hlt hmem
  have hdp : ∀ s, dpR 1 s = evalA_St (dpR 0) s := fun s => by change stepGeneral .A nbrsA (dpR 0) s = _; rw [stepGeneral_A_eq]
  rw [hdp]
  exact stepA_sound chk_20 cl_20 ok_21 bst21_sound (dpR_zero_of_not_okBound 0).1 s hlt hmem

lemma bst19_sound : ∀ s, allCoordsLt16 s → BST.mem (packSt s) bst19 = true →
    BST.get (packSt s) bst19 = dpR 2 s := by
  intro s hlt hmem
  have hdp : ∀ s, dpR 2 s = evalB_St (dpR 1) s := fun s => by change stepGeneral .B nbrsB' (dpR 1) s = _; rw [stepGeneral_B_eq]
  rw [hdp]
  exact stepB_sound chk_19 cl_19 ok_20 bst20_sound (dpR_zero_of_not_okBound 0).2.1 s hlt hmem

lemma bst18_sound : ∀ s, allCoordsLt16 s → BST.mem (packSt s) bst18 = true →
    BST.get (packSt s) bst18 = dpR 3 s := by
  intro s hlt hmem
  have hdp : ∀ s, dpR 3 s = evalC_St (dpR 2) s := fun s => by change stepGeneral .C nbrsC (dpR 2) s = _; rw [stepGeneral_C_eq]
  rw [hdp]
  exact stepC_sound chk_18 cl_18 ok_19 bst19_sound (dpR_zero_of_not_okBound 0).2.2 s hlt hmem

lemma bst17_sound : ∀ s, allCoordsLt16 s → BST.mem (packSt s) bst17 = true →
    BST.get (packSt s) bst17 = dpR 4 s := by
  intro s hlt hmem
  have hdp : ∀ s, dpR 4 s = evalA_St (dpR 3) s := fun s => by change stepGeneral .A nbrsA (dpR 3) s = _; rw [stepGeneral_A_eq]
  rw [hdp]
  exact stepA_sound chk_17 cl_17 ok_18 bst18_sound (dpR_zero_of_not_okBound 1).1 s hlt hmem

lemma bst16_sound : ∀ s, allCoordsLt16 s → BST.mem (packSt s) bst16 = true →
    BST.get (packSt s) bst16 = dpR 5 s := by
  intro s hlt hmem
  have hdp : ∀ s, dpR 5 s = evalB_St (dpR 4) s := fun s => by change stepGeneral .B nbrsB' (dpR 4) s = _; rw [stepGeneral_B_eq]
  rw [hdp]
  exact stepB_sound chk_16 cl_16 ok_17 bst17_sound (dpR_zero_of_not_okBound 1).2.1 s hlt hmem

lemma bst15_sound : ∀ s, allCoordsLt16 s → BST.mem (packSt s) bst15 = true →
    BST.get (packSt s) bst15 = dpR 6 s := by
  intro s hlt hmem
  have hdp : ∀ s, dpR 6 s = evalC_St (dpR 5) s := fun s => by change stepGeneral .C nbrsC (dpR 5) s = _; rw [stepGeneral_C_eq]
  rw [hdp]
  exact stepC_sound chk_15 cl_15 ok_16 bst16_sound (dpR_zero_of_not_okBound 1).2.2 s hlt hmem

lemma bst14_sound : ∀ s, allCoordsLt16 s → BST.mem (packSt s) bst14 = true →
    BST.get (packSt s) bst14 = dpR 7 s := by
  intro s hlt hmem
  have hdp : ∀ s, dpR 7 s = evalA_St (dpR 6) s := fun s => by change stepGeneral .A nbrsA (dpR 6) s = _; rw [stepGeneral_A_eq]
  rw [hdp]
  exact stepA_sound chk_14 cl_14 ok_15 bst15_sound (dpR_zero_of_not_okBound 2).1 s hlt hmem

lemma bst13_sound : ∀ s, allCoordsLt16 s → BST.mem (packSt s) bst13 = true →
    BST.get (packSt s) bst13 = dpR 8 s := by
  intro s hlt hmem
  have hdp : ∀ s, dpR 8 s = evalB_St (dpR 7) s := fun s => by change stepGeneral .B nbrsB' (dpR 7) s = _; rw [stepGeneral_B_eq]
  rw [hdp]
  exact stepB_sound chk_13 cl_13 ok_14 bst14_sound (dpR_zero_of_not_okBound 2).2.1 s hlt hmem

lemma bst12_sound : ∀ s, allCoordsLt16 s → BST.mem (packSt s) bst12 = true →
    BST.get (packSt s) bst12 = dpR 9 s := by
  intro s hlt hmem
  have hdp : ∀ s, dpR 9 s = evalC_St (dpR 8) s := fun s => by change stepGeneral .C nbrsC (dpR 8) s = _; rw [stepGeneral_C_eq]
  rw [hdp]
  exact stepC_sound chk_12 cl_12 ok_13 bst13_sound (dpR_zero_of_not_okBound 2).2.2 s hlt hmem

lemma bst11_sound : ∀ s, allCoordsLt16 s → BST.mem (packSt s) bst11 = true →
    BST.get (packSt s) bst11 = dpR 10 s := by
  intro s hlt hmem
  have hdp : ∀ s, dpR 10 s = evalA_St (dpR 9) s := fun s => by change stepGeneral .A nbrsA (dpR 9) s = _; rw [stepGeneral_A_eq]
  rw [hdp]
  exact stepA_sound chk_11 cl_11 ok_12 bst12_sound (dpR_zero_of_not_okBound 3).1 s hlt hmem

lemma bst10_sound : ∀ s, allCoordsLt16 s → BST.mem (packSt s) bst10 = true →
    BST.get (packSt s) bst10 = dpR 11 s := by
  intro s hlt hmem
  have hdp : ∀ s, dpR 11 s = evalB_St (dpR 10) s := fun s => by change stepGeneral .B nbrsB' (dpR 10) s = _; rw [stepGeneral_B_eq]
  rw [hdp]
  exact stepB_sound chk_10 cl_10 ok_11 bst11_sound (dpR_zero_of_not_okBound 3).2.1 s hlt hmem

lemma bst9_sound : ∀ s, allCoordsLt16 s → BST.mem (packSt s) bst9 = true →
    BST.get (packSt s) bst9 = dpR 12 s := by
  intro s hlt hmem
  have hdp : ∀ s, dpR 12 s = evalC_St (dpR 11) s := fun s => by change stepGeneral .C nbrsC (dpR 11) s = _; rw [stepGeneral_C_eq]
  rw [hdp]
  exact stepC_sound chk_9 cl_9 ok_10 bst10_sound (dpR_zero_of_not_okBound 3).2.2 s hlt hmem

lemma bst8_sound : ∀ s, allCoordsLt16 s → BST.mem (packSt s) bst8 = true →
    BST.get (packSt s) bst8 = dpR 13 s := by
  intro s hlt hmem
  have hdp : ∀ s, dpR 13 s = evalA_St (dpR 12) s := fun s => by change stepGeneral .A nbrsA (dpR 12) s = _; rw [stepGeneral_A_eq]
  rw [hdp]
  exact stepA_sound chk_8 cl_8 ok_9 bst9_sound (dpR_zero_of_not_okBound 4).1 s hlt hmem

lemma bst7_sound : ∀ s, allCoordsLt16 s → BST.mem (packSt s) bst7 = true →
    BST.get (packSt s) bst7 = dpR 14 s := by
  intro s hlt hmem
  have hdp : ∀ s, dpR 14 s = evalB_St (dpR 13) s := fun s => by change stepGeneral .B nbrsB' (dpR 13) s = _; rw [stepGeneral_B_eq]
  rw [hdp]
  exact stepB_sound chk_7 cl_7 ok_8 bst8_sound (dpR_zero_of_not_okBound 4).2.1 s hlt hmem

lemma bst6_sound : ∀ s, allCoordsLt16 s → BST.mem (packSt s) bst6 = true →
    BST.get (packSt s) bst6 = dpR 15 s := by
  intro s hlt hmem
  have hdp : ∀ s, dpR 15 s = evalC_St (dpR 14) s := fun s => by change stepGeneral .C nbrsC (dpR 14) s = _; rw [stepGeneral_C_eq]
  rw [hdp]
  exact stepC_sound chk_6 cl_6 ok_7 bst7_sound (dpR_zero_of_not_okBound 4).2.2 s hlt hmem

lemma bst5_sound : ∀ s, allCoordsLt16 s → BST.mem (packSt s) bst5 = true →
    BST.get (packSt s) bst5 = dpR 16 s := by
  intro s hlt hmem
  have hdp : ∀ s, dpR 16 s = evalA_St (dpR 15) s := fun s => by change stepGeneral .A nbrsA (dpR 15) s = _; rw [stepGeneral_A_eq]
  rw [hdp]
  exact stepA_sound chk_5 cl_5 ok_6 bst6_sound (dpR_zero_of_not_okBound 5).1 s hlt hmem

lemma bst4_sound : ∀ s, allCoordsLt16 s → BST.mem (packSt s) bst4 = true →
    BST.get (packSt s) bst4 = dpR 17 s := by
  intro s hlt hmem
  have hdp : ∀ s, dpR 17 s = evalB_St (dpR 16) s := fun s => by change stepGeneral .B nbrsB' (dpR 16) s = _; rw [stepGeneral_B_eq]
  rw [hdp]
  exact stepB_sound chk_4 cl_4 ok_5 bst5_sound (dpR_zero_of_not_okBound 5).2.1 s hlt hmem

lemma bst3_sound : ∀ s, allCoordsLt16 s → BST.mem (packSt s) bst3 = true →
    BST.get (packSt s) bst3 = dpR 18 s := by
  intro s hlt hmem
  have hdp : ∀ s, dpR 18 s = evalC_St (dpR 17) s := fun s => by change stepGeneral .C nbrsC (dpR 17) s = _; rw [stepGeneral_C_eq]
  rw [hdp]
  exact stepC_sound chk_3 cl_3 ok_4 bst4_sound (dpR_zero_of_not_okBound 5).2.2 s hlt hmem

lemma bst2_sound : ∀ s, allCoordsLt16 s → BST.mem (packSt s) bst2 = true →
    BST.get (packSt s) bst2 = dpR 19 s := by
  intro s hlt hmem
  have hdp : ∀ s, dpR 19 s = evalA_St (dpR 18) s := fun s => by change stepGeneral .A nbrsA (dpR 18) s = _; rw [stepGeneral_A_eq]
  rw [hdp]
  exact stepA_sound chk_2 cl_2 ok_3 bst3_sound (dpR_zero_of_not_okBound 6).1 s hlt hmem

lemma bst1_sound : ∀ s, allCoordsLt16 s → BST.mem (packSt s) bst1 = true →
    BST.get (packSt s) bst1 = dpR 20 s := by
  intro s hlt hmem
  have hdp : ∀ s, dpR 20 s = evalB_St (dpR 19) s := fun s => by change stepGeneral .B nbrsB' (dpR 19) s = _; rw [stepGeneral_B_eq]
  rw [hdp]
  exact stepB_sound chk_1 cl_1 ok_2 bst2_sound (dpR_zero_of_not_okBound 6).2.1 s hlt hmem

lemma bst0_sound : ∀ s, allCoordsLt16 s → BST.mem (packSt s) bst0 = true →
    BST.get (packSt s) bst0 = dpR 21 s := by
  intro s hlt hmem
  have hdp : ∀ s, dpR 21 s = evalC_St (dpR 20) s := fun s => by change stepGeneral .C nbrsC (dpR 20) s = _; rw [stepGeneral_C_eq]
  rw [hdp]
  exact stepC_sound chk_0 cl_0 ok_1 bst1_sound (dpR_zero_of_not_okBound 6).2.2 s hlt hmem

lemma dpR21_eq_v0Cert (aa ab : ℕ) : dpR 21 ⟨aa, ab, 0, aa, 0, 0⟩ = v0Cert.get aa ab := by
  by_cases hle : 2 * aa + ab ≤ 8
  · rcases aa with _ | _ | _ | _ | _ | aa'
    · rcases ab with _ | _ | _ | _ | _ | _ | _ | _ | _ | ab'
      · exact (bst0_sound ⟨0, 0, 0, 0, 0, 0⟩ (by unfold allCoordsLt16; dsimp only; omega) (by rfl)).symm
      · exact (bst0_sound ⟨0, 1, 0, 0, 0, 0⟩ (by unfold allCoordsLt16; dsimp only; omega) (by rfl)).symm
      · exact (bst0_sound ⟨0, 2, 0, 0, 0, 0⟩ (by unfold allCoordsLt16; dsimp only; omega) (by rfl)).symm
      · exact (bst0_sound ⟨0, 3, 0, 0, 0, 0⟩ (by unfold allCoordsLt16; dsimp only; omega) (by rfl)).symm
      · exact (bst0_sound ⟨0, 4, 0, 0, 0, 0⟩ (by unfold allCoordsLt16; dsimp only; omega) (by rfl)).symm
      · exact (bst0_sound ⟨0, 5, 0, 0, 0, 0⟩ (by unfold allCoordsLt16; dsimp only; omega) (by rfl)).symm
      · exact (bst0_sound ⟨0, 6, 0, 0, 0, 0⟩ (by unfold allCoordsLt16; dsimp only; omega) (by rfl)).symm
      · exact (bst0_sound ⟨0, 7, 0, 0, 0, 0⟩ (by unfold allCoordsLt16; dsimp only; omega) (by rfl)).symm
      · exact (bst0_sound ⟨0, 8, 0, 0, 0, 0⟩ (by unfold allCoordsLt16; dsimp only; omega) (by rfl)).symm
      · omega
    · rcases ab with _ | _ | _ | _ | _ | _ | _ | ab'
      · exact (bst0_sound ⟨1, 0, 0, 1, 0, 0⟩ (by unfold allCoordsLt16; dsimp only; omega) (by rfl)).symm
      · exact (bst0_sound ⟨1, 1, 0, 1, 0, 0⟩ (by unfold allCoordsLt16; dsimp only; omega) (by rfl)).symm
      · exact (bst0_sound ⟨1, 2, 0, 1, 0, 0⟩ (by unfold allCoordsLt16; dsimp only; omega) (by rfl)).symm
      · exact (bst0_sound ⟨1, 3, 0, 1, 0, 0⟩ (by unfold allCoordsLt16; dsimp only; omega) (by rfl)).symm
      · exact (bst0_sound ⟨1, 4, 0, 1, 0, 0⟩ (by unfold allCoordsLt16; dsimp only; omega) (by rfl)).symm
      · exact (bst0_sound ⟨1, 5, 0, 1, 0, 0⟩ (by unfold allCoordsLt16; dsimp only; omega) (by rfl)).symm
      · exact (bst0_sound ⟨1, 6, 0, 1, 0, 0⟩ (by unfold allCoordsLt16; dsimp only; omega) (by rfl)).symm
      · omega
    · rcases ab with _ | _ | _ | _ | _ | ab'
      · exact (bst0_sound ⟨2, 0, 0, 2, 0, 0⟩ (by unfold allCoordsLt16; dsimp only; omega) (by rfl)).symm
      · exact (bst0_sound ⟨2, 1, 0, 2, 0, 0⟩ (by unfold allCoordsLt16; dsimp only; omega) (by rfl)).symm
      · exact (bst0_sound ⟨2, 2, 0, 2, 0, 0⟩ (by unfold allCoordsLt16; dsimp only; omega) (by rfl)).symm
      · exact (bst0_sound ⟨2, 3, 0, 2, 0, 0⟩ (by unfold allCoordsLt16; dsimp only; omega) (by rfl)).symm
      · exact (bst0_sound ⟨2, 4, 0, 2, 0, 0⟩ (by unfold allCoordsLt16; dsimp only; omega) (by rfl)).symm
      · omega
    · rcases ab with _ | _ | _ | ab'
      · exact (bst0_sound ⟨3, 0, 0, 3, 0, 0⟩ (by unfold allCoordsLt16; dsimp only; omega) (by rfl)).symm
      · exact (bst0_sound ⟨3, 1, 0, 3, 0, 0⟩ (by unfold allCoordsLt16; dsimp only; omega) (by rfl)).symm
      · exact (bst0_sound ⟨3, 2, 0, 3, 0, 0⟩ (by unfold allCoordsLt16; dsimp only; omega) (by rfl)).symm
      · omega
    · rcases ab with _ | ab'
      · exact (bst0_sound ⟨4, 0, 0, 4, 0, 0⟩ (by unfold allCoordsLt16; dsimp only; omega) (by rfl)).symm
      · omega
    · omega
  · have hnot : ¬ okBoundP 7 7 7 ⟨aa, ab, 0, aa, 0, 0⟩ := by
      unfold okBoundP; dsimp only; omega
    rw [(dpR_zero_of_not_okBound 7).1 _ hnot, vec25_get_zero_of_gt v0Cert (by omega)]

lemma aCount_closed_form (n : ℕ) (h5 : 5 < n) (h25 : n ≤ 25) :
    (aCount n : ℚ) =
      (154924827300000 * (n : ℚ) + 5704752193340625) / 31250000000 * 20 ^ n
        - 3073238635 / 354294 * 18 ^ n - 13406475 / 235298 * 14 ^ n - 105 / 8192 * 8 ^ n := by
  have ha : aCount n = (stepVec25^[n - 6] v0Cert).v00 := by
    rw [aCount_eq_iter n (by omega), ← dpR_round 7]
    exact iter_stepPair_vec25 dpR21_eq_v0Cert (n - 6) 0 0
  rw [ha]
  exact closed_form_check n h5 h25

end A179967Proof

theorem OMA.solution : OMA.R_oeis_a179967_R1.H1 := by
  intro n h5 h25
  exact A179967Proof.aCount_closed_form n h5 h25

