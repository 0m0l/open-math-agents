import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3_H1_R2_H4_R2_H2_R1
import Mathlib

/-!
# Forty vertices for eleven line classes

Each outgoing ray set fits inside one of 198 maximal masks. Their sign
words have one, three or five transitions per half-turn. The outer two
families have sizes at most 11 and 3. In the middle family seven types
of disjointness constraints give at most 27 masks. At equality the
uncovered rows have seven possible count vectors. After fixing one
uncovered row by rotation, the finite proof below exhausts all choices.
Every survivor contains a translate of the same five masks. The three
possible colors of a single edge all violate triangle constraints.

Joint work of codex:4e1cd5b1, codex:d6d80914 and antigravity:62c1c436.
-/

namespace SendovAverage

def Triangle {α : Type*} (d : α → α → ℕ) (P : Finset α) (K : ℕ) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z →
    let a := (d y z + 2*K - d x y) % (2*K)
    let b := (d z x + 2*K - d y z) % (2*K)
    let c := (d x y + 2*K - d z x) % (2*K)
    (2 ≤ a ∧ a ≤ K ∧ 2 ≤ b ∧ b ≤ K ∧ 2 ≤ c ∧ c ≤ K) ∨
    (K ≤ a ∧ a + 2 ≤ 2*K ∧ K ≤ b ∧ b + 2 ≤ 2*K ∧ K ≤ c ∧ c + 2 ≤ 2*K)

end SendovAverage

namespace SendovAverage
variable {α : Type*} (d : α → α → ℕ) (P : Finset α)
def Turns (K : ℕ) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z →
    2 ≤ (d y z + 2*K - d x y) % (2*K) ∧ (d y z + 2*K - d x y) % (2*K) + 2 ≤ 2*K

end SendovAverage


namespace SendovEleven
open Finset
abbrev Idx := Fin 22
abbrev V := ℕ × Idx

/-- Each row lists pairwise incompatible words. The first coordinate is the orbit. -/
def row (k : ℕ) (i : Idx) : List V :=
  match k with
  | 0 => [(3,i+19),(4,i+12),(4,i+19),(5,i+12),(6,i+4),(6,i+11),(6,i+18),(6,i+19)]
  | 1 => [(2,i+12),(3,i+18),(4,i+11),(5,i+11),(5,i+12),(6,i+18)]
  | 2 => [(1,i+12),(3,i+11),(3,i+12),(4,i+12),(5,i+5),(6,i+11)]
  | 3 => [(1,i+12),(2,i+12),(3,i+11),(4,i+11),(4,i+12),(5,i+12),(6,i+11),(6,i+18)]
  | 4 => [(0,i+12),(1,i+11),(2,i+11),(2,i+12),(4,i+11),(5,i+11)]
  | 5 => [(0,i+12),(1,i+11),(1,i+12),(2,i+12),(3,i+11),(4,i+11)]
  | 6 => [(0,i+12),(0,i+13),(1,i+12),(2,i+12)]
  | _ => []

def line (k : ℕ) (i : Idx) : List V := (k+7,i) :: row k i

/-- Appending one indicator for an empty row makes its sum exactly one.
The last field excludes one pattern and its translates. -/
structure Rules (p : V → ℕ) (z : List ℕ) : Prop where
  hit : ∀ k, k < 7 → ∀ i, ((line k i).map p).sum = 1
  cap : ∀ k, k < 7 → (∑ i : Idx, p (k+7,i)) = z[k]?.getD 0
  tri : ∀ i : Idx, p (4,i) ≠ 0 → p (4,i+20) ≠ 0 → p (3,i+6) ≠ 0 →
    p (5,i+14) ≠ 0 → p (0,i) ≠ 0 → False

def Stop (p : V → ℕ) : List V → Prop
  | [] => True
  | v :: l => (p v ≠ 0 → False) ∧ Stop p l

def AllOne (p : V → ℕ) (k : ℕ) : List Idx → Prop
  | [] => True
  | i :: l => p (k+7,i) ≠ 0 ∧ AllOne p k l

variable {p : V → ℕ} {z : List ℕ}

private lemma nilSum {l : List V} (h : Stop p l) : (l.map p).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih h.2, not_not.mp h.1, zero_add]

lemma Rules.cut (h : Rules p z) (k : ℕ) (i : Idx) (hk : k < 7)
    (no : Stop p (line k i)) : False := by
  have he := h.hit k hk i
  rw [nilSum no] at he
  contradiction

private lemma one_le {l : List V} {u : V} (hu : u ∈ l) (ha : p u ≠ 0) :
    1 ≤ (l.map p).sum := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hu with rfl|hu
    · omega
    · exact (ih hu).trans (Nat.le_add_left _ _)

private lemma two_le {l : List V} {u v : V} (hu : u ∈ l) (hv : v ∈ l) (ne : u ≠ v)
    (ha : p u ≠ 0) (hb : p v ≠ 0) : 2 ≤ (l.map p).sum := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hu with e|e <;> rcases List.mem_cons.mp hv with f|f
    · exact (ne (e.trans f.symm)).elim
    · subst a
      have := one_le f hb
      omega
    · subst a
      have := one_le e ha
      omega
    · exact (ih e f).trans (Nat.le_add_left _ _)

lemma Rules.ban (h : Rules p z) (k : ℕ) (i : Idx) {u v : V} (ha : p u ≠ 0)
    (hc : k < 7 ∧ u ∈ line k i ∧ v ∈ line k i ∧ u ≠ v) (hb : p v ≠ 0) : False := by
  have ht := two_le hc.2.1 hc.2.2.1 hc.2.2.2 ha hb
  rw [h.hit k hc.1 i] at ht
  contradiction

private lemma live_count {k : ℕ} {l : List Idx} (a : AllOne p k l) (h : l.Nodup) :
    l.length ≤ ∑ i ∈ l.toFinset, p (k+7,i) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp h
    have := ih a.2 ht
    have ha := a.1
    rw [List.length_cons,List.toFinset_cons,sum_insert (by simpa using hn)]
    omega

lemma Rules.limit (h : Rules p z) (k : ℕ) (l : List Idx)
    (hc : k < 7 ∧ l.Nodup ∧ z[k]?.getD 0 < l.length) (a : AllOne p k l) : False := by
  have ht := (live_count a hc.2.1).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ l.toFinset) (fun _ _ _ => Nat.zero_le _))
  rw [h.cap k hc.1] at ht
  exact Nat.not_lt_of_le ht hc.2.2

private theorem node0 (h : Rules p [0,0,0,2,2,2,0])
    (v151 : p (6,19) ≠ 0) (v220 : p (10,0) ≠ 0) : False :=
  h.cut 2 0 (by decide) ⟨
    (fun q => h.limit 2 [0] (by decide) ⟨q,True.intro⟩),
    h.ban 3 0 v220 (by decide),
    h.ban 3 0 v220 (by decide),
    h.ban 0 15 v151 (by decide),
    h.ban 3 0 v220 (by decide),
    h.ban 0 15 v151 (by decide),
    h.ban 3 0 v220 (by decide),
    True.intro⟩

private theorem node1 (h : Rules p [0,0,0,2,2,2,0])
    (v14 : p (0,14) ≠ 0) (v84 : p (3,18) ≠ 0) (v220 : p (10,0) ≠ 0) (v243 : p (11,1) ≠ 0) : False :=
  h.cut 1 1 (by decide) ⟨
    (fun q => h.limit 1 [1] (by decide) ⟨q,True.intro⟩),
    h.ban 4 1 v243 (by decide),
    h.ban 2 7 v84 (by decide),
    h.ban 3 0 v220 (by decide),
    h.ban 3 0 v220 (by decide),
    h.ban 4 2 v14 (by decide),
    (fun v151 => node0 h v151 v220),
    True.intro⟩

private theorem node2 (h : Rules p [0,0,0,2,2,2,0])
    (v35 : p (1,13) ≠ 0) (v84 : p (3,18) ≠ 0) (v220 : p (10,0) ≠ 0) (v243 : p (11,1) ≠ 0) : False :=
  h.cut 1 1 (by decide) ⟨
    (fun q => h.limit 1 [1] (by decide) ⟨q,True.intro⟩),
    h.ban 4 1 v243 (by decide),
    h.ban 2 7 v84 (by decide),
    h.ban 3 0 v220 (by decide),
    h.ban 3 0 v220 (by decide),
    h.ban 3 1 v35 (by decide),
    h.ban 3 1 v35 (by decide),
    True.intro⟩

private theorem node3 (h : Rules p [0,0,0,2,2,2,0])
    (v12 : p (0,12) ≠ 0) (v84 : p (3,18) ≠ 0) (v220 : p (10,0) ≠ 0) (v243 : p (11,1) ≠ 0) : False :=
  h.cut 6 1 (by decide) ⟨
    (fun q => h.limit 6 [1] (by decide) ⟨q,True.intro⟩),
    h.ban 6 0 v12 (by decide),
    (fun v14 => node1 h v14 v84 v220 v243),
    (fun v35 => node2 h v35 v84 v220 v243),
    h.ban 4 1 v243 (by decide),
    True.intro⟩

private theorem node4 (h : Rules p [0,0,0,2,2,2,0])
    (v57 : p (2,13) ≠ 0) (v84 : p (3,18) ≠ 0) (v115 : p (5,5) ≠ 0) (v220 : p (10,0) ≠ 0) : False :=
  h.cut 0 0 (by decide) ⟨
    (fun q => h.limit 0 [0] (by decide) ⟨q,True.intro⟩),
    h.ban 2 7 v84 (by decide),
    h.ban 3 0 v220 (by decide),
    h.ban 2 7 v84 (by decide),
    h.ban 3 0 v220 (by decide),
    h.ban 0 15 v115 (by decide),
    h.ban 3 0 v220 (by decide),
    h.ban 3 0 v220 (by decide),
    h.ban 1 1 v57 (by decide),
    True.intro⟩

private theorem node5 (h : Rules p [0,0,0,2,2,2,0])
    (v57 : p (2,13) ≠ 0) (v84 : p (3,18) ≠ 0) (v220 : p (10,0) ≠ 0) : False :=
  h.cut 2 0 (by decide) ⟨
    (fun q => h.limit 2 [0] (by decide) ⟨q,True.intro⟩),
    h.ban 3 0 v220 (by decide),
    h.ban 3 0 v220 (by decide),
    h.ban 3 1 v57 (by decide),
    h.ban 3 0 v220 (by decide),
    (fun v115 => node4 h v57 v84 v115 v220),
    h.ban 3 0 v220 (by decide),
    True.intro⟩

private theorem node6 (h : Rules p [0,0,0,2,2,2,0])
    (v12 : p (0,12) ≠ 0) (v84 : p (3,18) ≠ 0) (v220 : p (10,0) ≠ 0) : False :=
  h.cut 4 1 (by decide) ⟨
    (fun v243 => node3 h v12 v84 v220 v243),
    h.ban 6 0 v12 (by decide),
    h.ban 3 0 v220 (by decide),
    h.ban 3 0 v220 (by decide),
    (fun v57 => node5 h v57 v84 v220),
    h.ban 3 0 v220 (by decide),
    h.ban 3 0 v220 (by decide),
    True.intro⟩

private theorem node7 (h : Rules p [0,0,0,2,2,2,0])
    (v12 : p (0,12) ≠ 0) (v220 : p (10,0) ≠ 0) : False :=
  h.cut 1 0 (by decide) ⟨
    (fun q => h.limit 1 [0] (by decide) ⟨q,True.intro⟩),
    h.ban 3 0 v220 (by decide),
    (fun v84 => node6 h v12 v84 v220),
    h.ban 3 0 v220 (by decide),
    h.ban 4 0 v12 (by decide),
    h.ban 3 0 v220 (by decide),
    h.ban 3 0 v220 (by decide),
    True.intro⟩

private theorem node8 (h : Rules p [0,0,0,2,2,2,0])
    (v142 : p (6,10) ≠ 0) (v220 : p (10,0) ≠ 0) : False :=
  h.cut 1 0 (by decide) ⟨
    (fun q => h.limit 1 [0] (by decide) ⟨q,True.intro⟩),
    h.ban 3 0 v220 (by decide),
    h.ban 0 21 v142 (by decide),
    h.ban 3 0 v220 (by decide),
    h.ban 0 21 v142 (by decide),
    h.ban 3 0 v220 (by decide),
    h.ban 3 0 v220 (by decide),
    True.intro⟩

private theorem node9 (h : Rules p [0,0,0,2,2,2,0])
    (v11 : p (0,11) ≠ 0) (v115 : p (5,5) ≠ 0) (v220 : p (10,0) ≠ 0) (v264 : p (12,0) ≠ 0) : False :=
  h.cut 2 21 (by decide) ⟨
    (fun q => h.limit 2 [21] (by decide) ⟨q,True.intro⟩),
    h.ban 5 0 v264 (by decide),
    h.ban 5 21 v11 (by decide),
    h.ban 3 0 v220 (by decide),
    h.ban 3 0 v220 (by decide),
    h.ban 1 15 v115 (by decide),
    (fun v142 => node8 h v142 v220),
    True.intro⟩

private theorem node10 (h : Rules p [0,0,0,2,2,2,0])
    (v55 : p (2,11) ≠ 0) (v115 : p (5,5) ≠ 0) (v220 : p (10,0) ≠ 0) (v264 : p (12,0) ≠ 0) : False :=
  h.cut 2 21 (by decide) ⟨
    (fun q => h.limit 2 [21] (by decide) ⟨q,True.intro⟩),
    h.ban 5 0 v264 (by decide),
    h.ban 3 21 v55 (by decide),
    h.ban 3 0 v220 (by decide),
    h.ban 3 0 v220 (by decide),
    h.ban 1 15 v115 (by decide),
    h.ban 3 21 v55 (by decide),
    True.intro⟩

private theorem node11 (h : Rules p [0,0,0,2,2,2,0])
    (v13 : p (0,13) ≠ 0) (v115 : p (5,5) ≠ 0) (v220 : p (10,0) ≠ 0) (v264 : p (12,0) ≠ 0) : False :=
  h.cut 6 21 (by decide) ⟨
    (fun q => h.limit 6 [21] (by decide) ⟨q,True.intro⟩),
    (fun v11 => node9 h v11 v115 v220 v264),
    h.ban 6 0 v13 (by decide),
    h.ban 5 0 v264 (by decide),
    (fun v55 => node10 h v55 v115 v220 v264),
    True.intro⟩

private theorem node12 (h : Rules p [0,0,0,2,2,2,0])
    (v84 : p (3,18) ≠ 0) (v115 : p (5,5) ≠ 0) (v220 : p (10,0) ≠ 0) : False :=
  h.cut 0 0 (by decide) ⟨
    (fun q => h.limit 0 [0] (by decide) ⟨q,True.intro⟩),
    h.ban 2 7 v84 (by decide),
    h.ban 3 0 v220 (by decide),
    h.ban 2 7 v84 (by decide),
    h.ban 3 0 v220 (by decide),
    h.ban 0 15 v115 (by decide),
    h.ban 3 0 v220 (by decide),
    h.ban 3 0 v220 (by decide),
    h.ban 0 15 v115 (by decide),
    True.intro⟩

private theorem node13 (h : Rules p [0,0,0,2,2,2,0])
    (v33 : p (1,11) ≠ 0) (v115 : p (5,5) ≠ 0) (v220 : p (10,0) ≠ 0) : False :=
  h.cut 1 0 (by decide) ⟨
    (fun q => h.limit 1 [0] (by decide) ⟨q,True.intro⟩),
    h.ban 3 0 v220 (by decide),
    (fun v84 => node12 h v84 v115 v220),
    h.ban 3 0 v220 (by decide),
    h.ban 3 21 v33 (by decide),
    h.ban 3 0 v220 (by decide),
    h.ban 3 0 v220 (by decide),
    True.intro⟩

private theorem node14 (h : Rules p [0,0,0,2,2,2,0])
    (v13 : p (0,13) ≠ 0) (v115 : p (5,5) ≠ 0) (v220 : p (10,0) ≠ 0) : False :=
  h.cut 5 0 (by decide) ⟨
    (fun v264 => node11 h v13 v115 v220 v264),
    h.ban 6 0 v13 (by decide),
    (fun v33 => node13 h v33 v115 v220),
    h.ban 3 0 v220 (by decide),
    h.ban 3 0 v220 (by decide),
    h.ban 3 0 v220 (by decide),
    h.ban 3 0 v220 (by decide),
    True.intro⟩

private theorem node15 (h : Rules p [0,0,0,2,2,2,0])
    (v13 : p (0,13) ≠ 0) (v220 : p (10,0) ≠ 0) : False :=
  h.cut 2 0 (by decide) ⟨
    (fun q => h.limit 2 [0] (by decide) ⟨q,True.intro⟩),
    h.ban 3 0 v220 (by decide),
    h.ban 3 0 v220 (by decide),
    h.ban 5 1 v13 (by decide),
    h.ban 3 0 v220 (by decide),
    (fun v115 => node14 h v13 v115 v220),
    h.ban 3 0 v220 (by decide),
    True.intro⟩

private theorem node16 (h : Rules p [0,0,0,2,2,2,0])
    (v220 : p (10,0) ≠ 0) : False :=
  h.cut 6 0 (by decide) ⟨
    (fun q => h.limit 6 [0] (by decide) ⟨q,True.intro⟩),
    (fun v12 => node7 h v12 v220),
    (fun v13 => node15 h v13 v220),
    h.ban 3 0 v220 (by decide),
    h.ban 3 0 v220 (by decide),
    True.intro⟩

private theorem node17 (h : Rules p [0,1,1,0,0,0,0])
    (v69 : p (3,3) ≠ 0) (v76 : p (3,10) ≠ 0) (v143 : p (6,11) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 0 21 (by decide) ⟨
    (fun q => h.limit 0 [21] (by decide) ⟨q,True.intro⟩),
    h.ban 1 0 v176 (by decide),
    h.ban 1 0 v176 (by decide),
    h.ban 0 6 v69 (by decide),
    h.ban 1 0 v176 (by decide),
    h.ban 0 7 v143 (by decide),
    h.ban 0 14 v143 (by decide),
    h.ban 0 13 v76 (by decide),
    h.ban 1 0 v176 (by decide),
    True.intro⟩

private theorem node18 (h : Rules p [0,1,1,0,0,0,0])
    (v5 : p (0,5) ≠ 0) (v76 : p (3,10) ≠ 0) (v143 : p (6,11) ≠ 0) (v176 : p (8,0) ≠ 0) (v205 : p (9,7) ≠ 0) : False :=
  h.cut 2 14 (by decide) ⟨
    (fun q => h.limit 2 [14,7] (by decide) ⟨q,v205,True.intro⟩),
    h.ban 4 15 v5 (by decide),
    (fun v69 => node17 h v69 v76 v143 v176),
    h.ban 0 7 v143 (by decide),
    h.ban 0 7 v143 (by decide),
    h.ban 0 7 v143 (by decide),
    h.ban 0 7 v143 (by decide),
    True.intro⟩

private theorem node19 (h : Rules p [0,1,1,0,0,0,0])
    (v5 : p (0,5) ≠ 0) (v12 : p (0,12) ≠ 0) (v143 : p (6,11) ≠ 0) (v176 : p (8,0) ≠ 0) (v205 : p (9,7) ≠ 0) : False :=
  h.cut 2 21 (by decide) ⟨
    (fun q => h.limit 2 [21,7] (by decide) ⟨q,v205,True.intro⟩),
    h.ban 4 0 v12 (by decide),
    (fun v76 => node18 h v5 v76 v143 v176 v205),
    h.ban 5 0 v12 (by decide),
    h.ban 1 0 v176 (by decide),
    h.ban 0 14 v143 (by decide),
    h.ban 0 14 v143 (by decide),
    True.intro⟩

private theorem node20 (h : Rules p [0,1,1,0,0,0,0])
    (v5 : p (0,5) ≠ 0) (v12 : p (0,12) ≠ 0) (v20 : p (0,20) ≠ 0) (v57 : p (2,13) ≠ 0) (v143 : p (6,11) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 2 7 (by decide) ⟨
    (fun v205 => node19 h v5 v12 v143 v176 v205),
    h.ban 4 8 v20 (by decide),
    h.ban 1 0 v176 (by decide),
    h.ban 1 1 v57 (by decide),
    h.ban 0 0 v143 (by decide),
    h.ban 1 0 v176 (by decide),
    h.ban 1 0 v176 (by decide),
    True.intro⟩

private theorem node21 (h : Rules p [0,1,1,0,0,0,0])
    (v5 : p (0,5) ≠ 0) (v12 : p (0,12) ≠ 0) (v57 : p (2,13) ≠ 0) (v86 : p (3,20) ≠ 0) (v130 : p (5,20) ≠ 0) (v143 : p (6,11) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 6 8 (by decide) ⟨
    (fun q => h.limit 6 [8] (by decide) ⟨q,True.intro⟩),
    (fun v20 => node20 h v5 v12 v20 v57 v143 v176),
    h.ban 5 9 v86 (by decide),
    h.ban 2 8 v86 (by decide),
    h.ban 1 8 v130 (by decide),
    True.intro⟩

private theorem node22 (h : Rules p [0,1,1,0,0,0,0])
    (v5 : p (0,5) ≠ 0) (v12 : p (0,12) ≠ 0) (v50 : p (2,6) ≠ 0) (v57 : p (2,13) ≠ 0) (v79 : p (3,13) ≠ 0) (v86 : p (3,20) ≠ 0) (v143 : p (6,11) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 1 9 (by decide) ⟨
    (fun q => h.limit 1 [9,0] (by decide) ⟨q,v176,True.intro⟩),
    h.ban 3 9 v86 (by decide),
    h.ban 3 16 v50 (by decide),
    h.ban 0 1 v86 (by decide),
    (fun v130 => node21 h v5 v12 v57 v86 v130 v143 v176),
    h.ban 3 9 v86 (by decide),
    h.ban 0 16 v79 (by decide),
    True.intro⟩

private theorem node23 (h : Rules p [0,1,1,0,0,0,0])
    (v5 : p (0,5) ≠ 0) (v12 : p (0,12) ≠ 0) (v15 : p (0,15) ≠ 0) (v50 : p (2,6) ≠ 0) (v57 : p (2,13) ≠ 0) (v79 : p (3,13) ≠ 0) (v143 : p (6,11) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 1 2 (by decide) ⟨
    (fun q => h.limit 1 [2,0] (by decide) ⟨q,v176,True.intro⟩),
    h.ban 4 2 v57 (by decide),
    (fun v86 => node22 h v5 v12 v50 v57 v79 v86 v143 v176),
    h.ban 3 1 v57 (by decide),
    h.ban 1 1 v57 (by decide),
    h.ban 4 3 v15 (by decide),
    h.ban 0 16 v79 (by decide),
    True.intro⟩

private theorem node24 (h : Rules p [0,1,1,0,0,0,0])
    (v12 : p (0,12) ≠ 0) (v15 : p (0,15) ≠ 0) (v50 : p (2,6) ≠ 0) (v57 : p (2,13) ≠ 0) (v79 : p (3,13) ≠ 0) (v143 : p (6,11) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 6 15 (by decide) ⟨
    (fun q => h.limit 6 [15] (by decide) ⟨q,True.intro⟩),
    (fun v5 => node23 h v5 v12 v15 v50 v57 v79 v143 v176),
    h.ban 4 16 v50 (by decide),
    h.ban 3 15 v143 (by decide),
    h.ban 1 15 v143 (by decide),
    True.intro⟩

private theorem node25 (h : Rules p [0,1,1,0,0,0,0])
    (v12 : p (0,12) ≠ 0) (v15 : p (0,15) ≠ 0) (v57 : p (2,13) ≠ 0) (v79 : p (3,13) ≠ 0) (v143 : p (6,11) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 1 16 (by decide) ⟨
    (fun q => h.limit 1 [16,0] (by decide) ⟨q,v176,True.intro⟩),
    (fun v50 => node24 h v12 v15 v50 v57 v79 v143 v176),
    h.ban 3 1 v57 (by decide),
    h.ban 0 15 v143 (by decide),
    h.ban 0 15 v143 (by decide),
    h.ban 0 16 v79 (by decide),
    h.ban 3 1 v57 (by decide),
    True.intro⟩

private theorem node26 (h : Rules p [0,1,1,0,0,0,0])
    (v12 : p (0,12) ≠ 0) (v15 : p (0,15) ≠ 0) (v57 : p (2,13) ≠ 0) (v143 : p (6,11) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 5 2 (by decide) ⟨
    (fun q => h.limit 5 [2] (by decide) ⟨q,True.intro⟩),
    h.ban 4 2 v57 (by decide),
    h.ban 3 1 v57 (by decide),
    h.ban 4 3 v15 (by decide),
    h.ban 4 2 v57 (by decide),
    (fun v79 => node25 h v12 v15 v57 v79 v143 v176),
    h.ban 3 1 v57 (by decide),
    True.intro⟩

private theorem node27 (h : Rules p [0,1,1,0,0,0,0])
    (v12 : p (0,12) ≠ 0) (v98 : p (4,10) ≠ 0) (v143 : p (6,11) ≠ 0) (v176 : p (8,0) ≠ 0) (v205 : p (9,7) ≠ 0) : False :=
  h.cut 2 21 (by decide) ⟨
    (fun q => h.limit 2 [21,7] (by decide) ⟨q,v205,True.intro⟩),
    h.ban 4 0 v12 (by decide),
    h.ban 0 13 v98 (by decide),
    h.ban 5 0 v12 (by decide),
    h.ban 1 0 v176 (by decide),
    h.ban 0 14 v143 (by decide),
    h.ban 0 14 v143 (by decide),
    True.intro⟩

private theorem node28 (h : Rules p [0,1,1,0,0,0,0])
    (v10 : p (0,10) ≠ 0) (v12 : p (0,12) ≠ 0) (v82 : p (3,16) ≠ 0) (v143 : p (6,11) ≠ 0) (v176 : p (8,0) ≠ 0) (v205 : p (9,7) ≠ 0) : False :=
  h.cut 4 21 (by decide) ⟨
    (fun q => h.limit 4 [21] (by decide) ⟨q,True.intro⟩),
    h.ban 6 21 v12 (by decide),
    h.ban 5 20 v10 (by decide),
    h.ban 1 20 v82 (by decide),
    h.ban 4 0 v12 (by decide),
    (fun v98 => node27 h v12 v98 v143 v176 v205),
    h.ban 1 20 v82 (by decide),
    True.intro⟩

private theorem node29 (h : Rules p [0,1,1,0,0,0,0])
    (v8 : p (0,8) ≠ 0) (v12 : p (0,12) ≠ 0) (v74 : p (3,8) ≠ 0) (v82 : p (3,16) ≠ 0) (v118 : p (5,8) ≠ 0) (v143 : p (6,11) ≠ 0) (v176 : p (8,0) ≠ 0) (v205 : p (9,7) ≠ 0) : False :=
  h.cut 6 19 (by decide) ⟨
    (fun q => h.limit 6 [19] (by decide) ⟨q,True.intro⟩),
    h.ban 6 18 v8 (by decide),
    (fun v10 => node28 h v10 v12 v82 v143 v176 v205),
    h.ban 2 19 v74 (by decide),
    h.ban 1 19 v118 (by decide),
    True.intro⟩

private theorem node30 (h : Rules p [0,1,1,0,0,0,0])
    (v8 : p (0,8) ≠ 0) (v12 : p (0,12) ≠ 0) (v45 : p (2,1) ≠ 0) (v82 : p (3,16) ≠ 0) (v118 : p (5,8) ≠ 0) (v143 : p (6,11) ≠ 0) (v153 : p (6,21) ≠ 0) (v176 : p (8,0) ≠ 0) (v205 : p (9,7) ≠ 0) : False :=
  h.cut 2 18 (by decide) ⟨
    (fun q => h.limit 2 [18,7] (by decide) ⟨q,v205,True.intro⟩),
    h.ban 5 18 v8 (by decide),
    h.ban 0 10 v153 (by decide),
    (fun v74 => node29 h v8 v12 v74 v82 v118 v143 v176 v205),
    h.ban 0 18 v118 (by decide),
    h.ban 1 11 v45 (by decide),
    h.ban 0 3 v153 (by decide),
    True.intro⟩

private theorem node31 (h : Rules p [0,1,1,0,0,0,0])
    (v0 : p (0,0) ≠ 0) (v8 : p (0,8) ≠ 0) (v12 : p (0,12) ≠ 0) (v82 : p (3,16) ≠ 0) (v118 : p (5,8) ≠ 0) (v143 : p (6,11) ≠ 0) (v153 : p (6,21) ≠ 0) (v176 : p (8,0) ≠ 0) (v205 : p (9,7) ≠ 0) : False :=
  h.cut 4 11 (by decide) ⟨
    (fun q => h.limit 4 [11] (by decide) ⟨q,True.intro⟩),
    h.ban 6 10 v0 (by decide),
    h.ban 5 10 v0 (by decide),
    h.ban 4 10 v0 (by decide),
    (fun v45 => node30 h v8 v12 v45 v82 v118 v143 v153 v176 v205),
    h.ban 0 3 v153 (by decide),
    h.ban 0 10 v153 (by decide),
    True.intro⟩

private theorem node32 (h : Rules p [0,1,1,0,0,0,0])
    (v0 : p (0,0) ≠ 0) (v8 : p (0,8) ≠ 0) (v12 : p (0,12) ≠ 0) (v16 : p (0,16) ≠ 0) (v118 : p (5,8) ≠ 0) (v126 : p (5,16) ≠ 0) (v143 : p (6,11) ≠ 0) (v153 : p (6,21) ≠ 0) (v176 : p (8,0) ≠ 0) (v205 : p (9,7) ≠ 0) : False :=
  h.cut 2 4 (by decide) ⟨
    (fun q => h.limit 2 [4,7] (by decide) ⟨q,v205,True.intro⟩),
    h.ban 5 4 v16 (by decide),
    h.ban 5 4 v16 (by decide),
    (fun v82 => node31 h v0 v8 v12 v82 v118 v143 v153 v176 v205),
    h.ban 0 4 v126 (by decide),
    h.ban 1 19 v118 (by decide),
    h.ban 0 4 v126 (by decide),
    True.intro⟩

private theorem node33 (h : Rules p [0,1,1,0,0,0,0])
    (v0 : p (0,0) ≠ 0) (v8 : p (0,8) ≠ 0) (v12 : p (0,12) ≠ 0) (v16 : p (0,16) ≠ 0) (v20 : p (0,20) ≠ 0) (v57 : p (2,13) ≠ 0) (v118 : p (5,8) ≠ 0) (v126 : p (5,16) ≠ 0) (v143 : p (6,11) ≠ 0) (v153 : p (6,21) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 2 7 (by decide) ⟨
    (fun v205 => node32 h v0 v8 v12 v16 v118 v126 v143 v153 v176 v205),
    h.ban 4 8 v20 (by decide),
    h.ban 1 0 v176 (by decide),
    h.ban 1 1 v57 (by decide),
    h.ban 0 0 v143 (by decide),
    h.ban 1 0 v176 (by decide),
    h.ban 1 0 v176 (by decide),
    True.intro⟩

private theorem node34 (h : Rules p [0,1,1,0,0,0,0])
    (v0 : p (0,0) ≠ 0) (v8 : p (0,8) ≠ 0) (v12 : p (0,12) ≠ 0) (v16 : p (0,16) ≠ 0) (v57 : p (2,13) ≠ 0) (v86 : p (3,20) ≠ 0) (v118 : p (5,8) ≠ 0) (v126 : p (5,16) ≠ 0) (v130 : p (5,20) ≠ 0) (v143 : p (6,11) ≠ 0) (v153 : p (6,21) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 6 8 (by decide) ⟨
    (fun q => h.limit 6 [8] (by decide) ⟨q,True.intro⟩),
    (fun v20 => node33 h v0 v8 v12 v16 v20 v57 v118 v126 v143 v153 v176),
    h.ban 5 9 v86 (by decide),
    h.ban 2 8 v86 (by decide),
    h.ban 1 8 v130 (by decide),
    True.intro⟩

private theorem node35 (h : Rules p [0,1,1,0,0,0,0])
    (v0 : p (0,0) ≠ 0) (v8 : p (0,8) ≠ 0) (v12 : p (0,12) ≠ 0) (v16 : p (0,16) ≠ 0) (v57 : p (2,13) ≠ 0) (v72 : p (3,6) ≠ 0) (v86 : p (3,20) ≠ 0) (v118 : p (5,8) ≠ 0) (v126 : p (5,16) ≠ 0) (v143 : p (6,11) ≠ 0) (v153 : p (6,21) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 1 9 (by decide) ⟨
    (fun q => h.limit 1 [9,0] (by decide) ⟨q,v176,True.intro⟩),
    h.ban 3 9 v86 (by decide),
    h.ban 2 16 v72 (by decide),
    h.ban 0 1 v86 (by decide),
    (fun v130 => node34 h v0 v8 v12 v16 v57 v86 v118 v126 v130 v143 v153 v176),
    h.ban 3 9 v86 (by decide),
    h.ban 0 1 v86 (by decide),
    True.intro⟩

private theorem node36 (h : Rules p [0,1,1,0,0,0,0])
    (v0 : p (0,0) ≠ 0) (v8 : p (0,8) ≠ 0) (v12 : p (0,12) ≠ 0) (v16 : p (0,16) ≠ 0) (v36 : p (1,14) ≠ 0) (v57 : p (2,13) ≠ 0) (v72 : p (3,6) ≠ 0) (v86 : p (3,20) ≠ 0) (v126 : p (5,16) ≠ 0) (v143 : p (6,11) ≠ 0) (v153 : p (6,21) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 1 18 (by decide) ⟨
    (fun q => h.limit 1 [18,0] (by decide) ⟨q,v176,True.intro⟩),
    h.ban 4 18 v8 (by decide),
    h.ban 2 2 v36 (by decide),
    h.ban 0 10 v153 (by decide),
    h.ban 2 2 v36 (by decide),
    (fun v118 => node35 h v0 v8 v12 v16 v57 v72 v86 v118 v126 v143 v153 v176),
    h.ban 0 3 v153 (by decide),
    True.intro⟩

private theorem node37 (h : Rules p [0,1,1,0,0,0,0])
    (v0 : p (0,0) ≠ 0) (v12 : p (0,12) ≠ 0) (v16 : p (0,16) ≠ 0) (v36 : p (1,14) ≠ 0) (v57 : p (2,13) ≠ 0) (v72 : p (3,6) ≠ 0) (v86 : p (3,20) ≠ 0) (v126 : p (5,16) ≠ 0) (v143 : p (6,11) ≠ 0) (v153 : p (6,21) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 6 17 (by decide) ⟨
    (fun q => h.limit 6 [17] (by decide) ⟨q,True.intro⟩),
    h.ban 5 17 v72 (by decide),
    (fun v8 => node36 h v0 v8 v12 v16 v36 v57 v72 v86 v126 v143 v153 v176),
    h.ban 2 17 v72 (by decide),
    h.ban 3 17 v72 (by decide),
    True.intro⟩

private theorem node38 (h : Rules p [0,1,1,0,0,0,0])
    (v0 : p (0,0) ≠ 0) (v12 : p (0,12) ≠ 0) (v16 : p (0,16) ≠ 0) (v36 : p (1,14) ≠ 0) (v57 : p (2,13) ≠ 0) (v86 : p (3,20) ≠ 0) (v126 : p (5,16) ≠ 0) (v143 : p (6,11) ≠ 0) (v153 : p (6,21) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 1 10 (by decide) ⟨
    (fun q => h.limit 1 [10,0] (by decide) ⟨q,v176,True.intro⟩),
    h.ban 4 10 v0 (by decide),
    (fun v72 => node37 h v0 v12 v16 v36 v57 v72 v86 v126 v143 v153 v176),
    h.ban 2 9 v86 (by decide),
    h.ban 3 9 v86 (by decide),
    h.ban 0 10 v153 (by decide),
    h.ban 0 2 v153 (by decide),
    True.intro⟩

private theorem node39 (h : Rules p [0,1,1,0,0,0,0])
    (v0 : p (0,0) ≠ 0) (v12 : p (0,12) ≠ 0) (v16 : p (0,16) ≠ 0) (v36 : p (1,14) ≠ 0) (v57 : p (2,13) ≠ 0) (v86 : p (3,20) ≠ 0) (v143 : p (6,11) ≠ 0) (v153 : p (6,21) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 1 4 (by decide) ⟨
    (fun q => h.limit 1 [4,0] (by decide) ⟨q,v176,True.intro⟩),
    h.ban 4 4 v16 (by decide),
    h.ban 0 3 v153 (by decide),
    h.ban 4 4 v16 (by decide),
    h.ban 4 4 v16 (by decide),
    (fun v126 => node38 h v0 v12 v16 v36 v57 v86 v126 v143 v153 v176),
    h.ban 0 3 v153 (by decide),
    True.intro⟩

private theorem node40 (h : Rules p [0,1,1,0,0,0,0])
    (v0 : p (0,0) ≠ 0) (v12 : p (0,12) ≠ 0) (v16 : p (0,16) ≠ 0) (v36 : p (1,14) ≠ 0) (v57 : p (2,13) ≠ 0) (v86 : p (3,20) ≠ 0) (v143 : p (6,11) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 1 3 (by decide) ⟨
    (fun q => h.limit 1 [3,0] (by decide) ⟨q,v176,True.intro⟩),
    h.ban 4 3 v36 (by decide),
    h.ban 2 9 v86 (by decide),
    h.ban 2 2 v36 (by decide),
    h.ban 3 2 v36 (by decide),
    h.ban 4 4 v16 (by decide),
    (fun v153 => node39 h v0 v12 v16 v36 v57 v86 v143 v153 v176),
    True.intro⟩

private theorem node41 (h : Rules p [0,1,1,0,0,0,0])
    (v12 : p (0,12) ≠ 0) (v16 : p (0,16) ≠ 0) (v36 : p (1,14) ≠ 0) (v57 : p (2,13) ≠ 0) (v86 : p (3,20) ≠ 0) (v143 : p (6,11) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 6 9 (by decide) ⟨
    (fun q => h.limit 6 [9] (by decide) ⟨q,True.intro⟩),
    h.ban 5 9 v86 (by decide),
    (fun v0 => node40 h v0 v12 v16 v36 v57 v86 v143 v176),
    h.ban 2 9 v86 (by decide),
    h.ban 3 9 v86 (by decide),
    True.intro⟩

private theorem node42 (h : Rules p [0,1,1,0,0,0,0])
    (v12 : p (0,12) ≠ 0) (v16 : p (0,16) ≠ 0) (v36 : p (1,14) ≠ 0) (v57 : p (2,13) ≠ 0) (v143 : p (6,11) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 1 2 (by decide) ⟨
    (fun q => h.limit 1 [2,0] (by decide) ⟨q,v176,True.intro⟩),
    h.ban 4 2 v57 (by decide),
    (fun v86 => node41 h v12 v16 v36 v57 v86 v143 v176),
    h.ban 3 1 v57 (by decide),
    h.ban 1 1 v57 (by decide),
    h.ban 3 2 v36 (by decide),
    h.ban 3 2 v36 (by decide),
    True.intro⟩

private theorem node43 (h : Rules p [0,1,1,0,0,0,0])
    (v12 : p (0,12) ≠ 0) (v36 : p (1,14) ≠ 0) (v57 : p (2,13) ≠ 0) (v143 : p (6,11) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 6 3 (by decide) ⟨
    (fun q => h.limit 6 [3] (by decide) ⟨q,True.intro⟩),
    h.ban 4 3 v36 (by decide),
    (fun v16 => node42 h v12 v16 v36 v57 v143 v176),
    h.ban 5 3 v36 (by decide),
    h.ban 4 3 v36 (by decide),
    True.intro⟩

private theorem node44 (h : Rules p [0,1,1,0,0,0,0])
    (v12 : p (0,12) ≠ 0) (v57 : p (2,13) ≠ 0) (v143 : p (6,11) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 6 2 (by decide) ⟨
    (fun q => h.limit 6 [2] (by decide) ⟨q,True.intro⟩),
    h.ban 4 2 v57 (by decide),
    (fun v15 => node26 h v12 v15 v57 v143 v176),
    (fun v36 => node43 h v12 v36 v57 v143 v176),
    h.ban 4 2 v57 (by decide),
    True.intro⟩

private theorem node45 (h : Rules p [0,1,1,0,0,0,0])
    (v12 : p (0,12) ≠ 0) (v57 : p (2,13) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 3 0 (by decide) ⟨
    (fun q => h.limit 3 [0] (by decide) ⟨q,True.intro⟩),
    h.ban 5 0 v12 (by decide),
    h.ban 1 0 v176 (by decide),
    h.ban 5 0 v12 (by decide),
    h.ban 1 0 v176 (by decide),
    h.ban 1 1 v57 (by decide),
    h.ban 1 0 v176 (by decide),
    (fun v143 => node44 h v12 v57 v143 v176),
    h.ban 1 0 v176 (by decide),
    True.intro⟩

private theorem node46 (h : Rules p [0,1,1,0,0,0,0])
    (v0 : p (0,0) ≠ 0) (v72 : p (3,6) ≠ 0) (v80 : p (3,14) ≠ 0) (v108 : p (4,20) ≠ 0) (v124 : p (5,14) ≠ 0) : False :=
  h.cut 3 10 (by decide) ⟨
    (fun q => h.limit 3 [10] (by decide) ⟨q,True.intro⟩),
    h.ban 5 10 v0 (by decide),
    h.ban 1 10 v72 (by decide),
    h.ban 0 2 v124 (by decide),
    h.ban 0 9 v72 (by decide),
    (fun v88 => h.tri 0 v88 v108 v72 v124 v0),
    h.ban 1 10 v72 (by decide),
    h.ban 0 17 v80 (by decide),
    h.ban 0 9 v72 (by decide),
    True.intro⟩

private theorem node47 (h : Rules p [0,1,1,0,0,0,0])
    (v72 : p (3,6) ≠ 0) (v80 : p (3,14) ≠ 0) (v108 : p (4,20) ≠ 0) (v124 : p (5,14) ≠ 0) : False :=
  h.cut 6 9 (by decide) ⟨
    (fun q => h.limit 6 [9] (by decide) ⟨q,True.intro⟩),
    h.ban 4 9 v108 (by decide),
    (fun v0 => node46 h v0 v72 v80 v108 v124),
    h.ban 2 9 v124 (by decide),
    h.ban 1 9 v108 (by decide),
    True.intro⟩

private theorem node48 (h : Rules p [0,1,1,0,0,0,0])
    (v72 : p (3,6) ≠ 0) (v80 : p (3,14) ≠ 0) (v100 : p (4,12) ≠ 0) (v116 : p (5,6) ≠ 0) (v124 : p (5,14) ≠ 0) : False :=
  h.cut 0 1 (by decide) ⟨
    (fun q => h.limit 0 [1] (by decide) ⟨q,True.intro⟩),
    h.ban 1 2 v124 (by decide),
    h.ban 3 1 v100 (by decide),
    (fun v108 => node47 h v72 v80 v108 v124),
    h.ban 1 1 v100 (by decide),
    h.ban 0 16 v116 (by decide),
    h.ban 0 15 v100 (by decide),
    h.ban 0 0 v100 (by decide),
    h.ban 0 16 v116 (by decide),
    True.intro⟩

private theorem node49 (h : Rules p [0,1,1,0,0,0,0])
    (v14 : p (0,14) ≠ 0) (v72 : p (3,6) ≠ 0) (v80 : p (3,14) ≠ 0) (v100 : p (4,12) ≠ 0) (v116 : p (5,6) ≠ 0) : False :=
  h.cut 4 3 (by decide) ⟨
    (fun q => h.limit 4 [3] (by decide) ⟨q,True.intro⟩),
    h.ban 6 2 v14 (by decide),
    h.ban 5 2 v14 (by decide),
    h.ban 4 2 v14 (by decide),
    h.ban 3 3 v80 (by decide),
    h.ban 0 17 v80 (by decide),
    (fun v124 => node48 h v72 v80 v100 v116 v124),
    True.intro⟩

private theorem node50 (h : Rules p [0,1,1,0,0,0,0])
    (v14 : p (0,14) ≠ 0) (v100 : p (4,12) ≠ 0) (v102 : p (4,14) ≠ 0) (v116 : p (5,6) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 1 2 (by decide) ⟨
    (fun q => h.limit 1 [2,0] (by decide) ⟨q,v176,True.intro⟩),
    h.ban 4 2 v14 (by decide),
    (fun v86 => h.tri 14 v102 v100 v86 v116 v14),
    h.ban 3 1 v100 (by decide),
    h.ban 1 1 v100 (by decide),
    h.ban 0 2 v102 (by decide),
    h.ban 0 16 v116 (by decide),
    True.intro⟩

private theorem node51 (h : Rules p [0,1,1,0,0,0,0])
    (v14 : p (0,14) ≠ 0) (v72 : p (3,6) ≠ 0) (v100 : p (4,12) ≠ 0) (v116 : p (5,6) ≠ 0) (v176 : p (8,0) ≠ 0) (v205 : p (9,7) ≠ 0) : False :=
  h.cut 2 2 (by decide) ⟨
    (fun q => h.limit 2 [2,7] (by decide) ⟨q,v205,True.intro⟩),
    h.ban 5 2 v14 (by decide),
    h.ban 5 2 v14 (by decide),
    (fun v80 => node49 h v14 v72 v80 v100 v116),
    (fun v102 => node50 h v14 v100 v102 v116 v176),
    h.ban 1 17 v116 (by decide),
    h.ban 0 16 v116 (by decide),
    True.intro⟩

private theorem node52 (h : Rules p [0,1,1,0,0,0,0])
    (v8 : p (0,8) ≠ 0) (v14 : p (0,14) ≠ 0) (v100 : p (4,12) ≠ 0) (v116 : p (5,6) ≠ 0) (v176 : p (8,0) ≠ 0) (v205 : p (9,7) ≠ 0) : False :=
  h.cut 5 17 (by decide) ⟨
    (fun q => h.limit 5 [17] (by decide) ⟨q,True.intro⟩),
    h.ban 4 17 v116 (by decide),
    h.ban 3 16 v116 (by decide),
    h.ban 4 18 v8 (by decide),
    h.ban 1 17 v116 (by decide),
    (fun v72 => node51 h v14 v72 v100 v116 v176 v205),
    h.ban 0 16 v116 (by decide),
    True.intro⟩

private theorem node53 (h : Rules p [0,1,1,0,0,0,0])
    (v100 : p (4,12) ≠ 0) (v116 : p (5,6) ≠ 0) (v131 : p (5,21) ≠ 0) : False :=
  h.cut 0 1 (by decide) ⟨
    (fun q => h.limit 0 [1] (by decide) ⟨q,True.intro⟩),
    h.ban 3 9 v131 (by decide),
    h.ban 3 1 v100 (by decide),
    h.ban 1 9 v131 (by decide),
    h.ban 1 1 v100 (by decide),
    h.ban 0 16 v116 (by decide),
    h.ban 0 15 v100 (by decide),
    h.ban 0 0 v100 (by decide),
    h.ban 0 16 v116 (by decide),
    True.intro⟩

private theorem node54 (h : Rules p [0,1,1,0,0,0,0])
    (v29 : p (1,7) ≠ 0) (v100 : p (4,12) ≠ 0) (v116 : p (5,6) ≠ 0) (v205 : p (9,7) ≠ 0) : False :=
  h.cut 2 16 (by decide) ⟨
    (fun q => h.limit 2 [16,7] (by decide) ⟨q,v205,True.intro⟩),
    h.ban 3 16 v116 (by decide),
    h.ban 3 16 v116 (by decide),
    h.ban 2 17 v29 (by decide),
    h.ban 0 16 v116 (by decide),
    (fun v131 => node53 h v100 v116 v131),
    h.ban 0 16 v116 (by decide),
    True.intro⟩

private theorem node55 (h : Rules p [0,1,1,0,0,0,0])
    (v14 : p (0,14) ≠ 0) (v100 : p (4,12) ≠ 0) (v116 : p (5,6) ≠ 0) (v176 : p (8,0) ≠ 0) (v205 : p (9,7) ≠ 0) : False :=
  h.cut 6 17 (by decide) ⟨
    (fun q => h.limit 6 [17] (by decide) ⟨q,True.intro⟩),
    h.ban 4 17 v116 (by decide),
    (fun v8 => node52 h v8 v14 v100 v116 v176 v205),
    (fun v29 => node54 h v29 v100 v116 v205),
    h.ban 1 17 v116 (by decide),
    True.intro⟩

private theorem node56 (h : Rules p [0,1,1,0,0,0,0])
    (v14 : p (0,14) ≠ 0) (v100 : p (4,12) ≠ 0) (v176 : p (8,0) ≠ 0) (v205 : p (9,7) ≠ 0) : False :=
  h.cut 2 1 (by decide) ⟨
    (fun q => h.limit 2 [1,7] (by decide) ⟨q,v205,True.intro⟩),
    h.ban 3 1 v100 (by decide),
    h.ban 0 15 v100 (by decide),
    h.ban 5 2 v14 (by decide),
    h.ban 3 1 v100 (by decide),
    (fun v116 => node55 h v14 v100 v116 v176 v205),
    h.ban 0 15 v100 (by decide),
    True.intro⟩

private theorem node57 (h : Rules p [0,1,1,0,0,0,0])
    (v21 : p (0,21) ≠ 0) (v41 : p (1,19) ≠ 0) (v100 : p (4,12) ≠ 0) : False :=
  h.cut 3 8 (by decide) ⟨
    (fun q => h.limit 3 [8] (by decide) ⟨q,True.intro⟩),
    h.ban 5 8 v41 (by decide),
    h.ban 4 8 v41 (by decide),
    h.ban 0 0 v100 (by decide),
    h.ban 0 0 v100 (by decide),
    h.ban 4 9 v21 (by decide),
    h.ban 4 9 v21 (by decide),
    h.ban 0 0 v100 (by decide),
    h.ban 0 0 v100 (by decide),
    True.intro⟩

private theorem node58 (h : Rules p [0,1,1,0,0,0,0])
    (v41 : p (1,19) ≠ 0) (v100 : p (4,12) ≠ 0) : False :=
  h.cut 6 8 (by decide) ⟨
    (fun q => h.limit 6 [8] (by decide) ⟨q,True.intro⟩),
    h.ban 4 8 v41 (by decide),
    (fun v21 => node57 h v21 v41 v100),
    h.ban 5 8 v41 (by decide),
    h.ban 4 8 v41 (by decide),
    True.intro⟩

private theorem node59 (h : Rules p [0,1,1,0,0,0,0])
    (v14 : p (0,14) ≠ 0) (v100 : p (4,12) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 2 7 (by decide) ⟨
    (fun v205 => node56 h v14 v100 v176 v205),
    (fun v41 => node58 h v41 v100),
    h.ban 1 0 v176 (by decide),
    h.ban 0 0 v100 (by decide),
    h.ban 0 0 v100 (by decide),
    h.ban 1 0 v176 (by decide),
    h.ban 1 0 v176 (by decide),
    True.intro⟩

private theorem node60 (h : Rules p [0,1,1,0,0,0,0])
    (v12 : p (0,12) ≠ 0) (v100 : p (4,12) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 6 1 (by decide) ⟨
    (fun q => h.limit 6 [1] (by decide) ⟨q,True.intro⟩),
    h.ban 6 0 v12 (by decide),
    (fun v14 => node59 h v14 v100 v176),
    h.ban 3 1 v100 (by decide),
    h.ban 1 1 v100 (by decide),
    True.intro⟩

private theorem node61 (h : Rules p [0,1,1,0,0,0,0])
    (v12 : p (0,12) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 4 1 (by decide) ⟨
    (fun q => h.limit 4 [1] (by decide) ⟨q,True.intro⟩),
    h.ban 6 0 v12 (by decide),
    h.ban 5 0 v12 (by decide),
    h.ban 1 0 v176 (by decide),
    (fun v57 => node45 h v12 v57 v176),
    (fun v100 => node60 h v12 v100 v176),
    h.ban 1 0 v176 (by decide),
    True.intro⟩

private theorem node62 (h : Rules p [0,1,1,0,0,0,0])
    (v106 : p (4,18) ≠ 0) (v113 : p (5,3) ≠ 0) (v205 : p (9,7) ≠ 0) : False :=
  h.cut 2 13 (by decide) ⟨
    (fun q => h.limit 2 [13,7] (by decide) ⟨q,v205,True.intro⟩),
    h.ban 3 13 v113 (by decide),
    h.ban 3 13 v113 (by decide),
    h.ban 0 6 v106 (by decide),
    h.ban 0 6 v106 (by decide),
    h.ban 0 6 v106 (by decide),
    h.ban 0 6 v106 (by decide),
    True.intro⟩

private theorem node63 (h : Rules p [0,1,1,0,0,0,0])
    (v33 : p (1,11) ≠ 0) (v106 : p (4,18) ≠ 0) (v120 : p (5,10) ≠ 0) (v205 : p (9,7) ≠ 0) : False :=
  h.cut 2 20 (by decide) ⟨
    (fun q => h.limit 2 [20,7] (by decide) ⟨q,v205,True.intro⟩),
    h.ban 5 21 v33 (by decide),
    h.ban 3 20 v120 (by decide),
    h.ban 2 21 v33 (by decide),
    h.ban 3 21 v33 (by decide),
    (fun v113 => node62 h v106 v113 v205),
    h.ban 0 20 v120 (by decide),
    True.intro⟩

private theorem node64 (h : Rules p [0,1,1,0,0,0,0])
    (v33 : p (1,11) ≠ 0) (v106 : p (4,18) ≠ 0) (v176 : p (8,0) ≠ 0) (v205 : p (9,7) ≠ 0) : False :=
  h.cut 1 21 (by decide) ⟨
    (fun q => h.limit 1 [21,0] (by decide) ⟨q,v176,True.intro⟩),
    h.ban 3 21 v33 (by decide),
    h.ban 2 6 v106 (by decide),
    h.ban 3 21 v33 (by decide),
    (fun v120 => node63 h v33 v106 v120 v205),
    h.ban 1 0 v176 (by decide),
    h.ban 3 21 v33 (by decide),
    True.intro⟩

private theorem node65 (h : Rules p [0,1,1,0,0,0,0])
    (v33 : p (1,11) ≠ 0) (v106 : p (4,18) ≠ 0) (v143 : p (6,11) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 2 7 (by decide) ⟨
    (fun v205 => node64 h v33 v106 v176 v205),
    h.ban 3 7 v106 (by decide),
    h.ban 1 0 v176 (by decide),
    h.ban 0 0 v143 (by decide),
    h.ban 0 0 v143 (by decide),
    h.ban 1 0 v176 (by decide),
    h.ban 1 0 v176 (by decide),
    True.intro⟩

private theorem node66 (h : Rules p [0,1,1,0,0,0,0])
    (v33 : p (1,11) ≠ 0) (v143 : p (6,11) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 0 21 (by decide) ⟨
    (fun q => h.limit 0 [21] (by decide) ⟨q,True.intro⟩),
    h.ban 1 0 v176 (by decide),
    h.ban 1 0 v176 (by decide),
    (fun v106 => node65 h v33 v106 v143 v176),
    h.ban 1 0 v176 (by decide),
    h.ban 0 7 v143 (by decide),
    h.ban 2 21 v33 (by decide),
    h.ban 3 21 v33 (by decide),
    h.ban 1 0 v176 (by decide),
    True.intro⟩

private theorem node67 (h : Rules p [0,1,1,0,0,0,0])
    (v13 : p (0,13) ≠ 0) (v33 : p (1,11) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 3 0 (by decide) ⟨
    (fun q => h.limit 3 [0] (by decide) ⟨q,True.intro⟩),
    h.ban 4 1 v13 (by decide),
    h.ban 1 0 v176 (by decide),
    h.ban 2 21 v33 (by decide),
    h.ban 1 0 v176 (by decide),
    h.ban 4 1 v13 (by decide),
    h.ban 1 0 v176 (by decide),
    (fun v143 => node66 h v33 v143 v176),
    h.ban 1 0 v176 (by decide),
    True.intro⟩

private theorem node68 (h : Rules p [0,1,1,0,0,0,0])
    (v10 : p (0,10) ≠ 0) (v55 : p (2,11) ≠ 0) (v68 : p (3,2) ≠ 0) (v77 : p (3,11) ≠ 0) (v205 : p (9,7) ≠ 0) : False :=
  h.cut 2 20 (by decide) ⟨
    (fun q => h.limit 2 [20,7] (by decide) ⟨q,v205,True.intro⟩),
    h.ban 4 21 v55 (by decide),
    h.ban 5 20 v10 (by decide),
    h.ban 2 21 v77 (by decide),
    h.ban 1 21 v55 (by decide),
    h.ban 3 13 v68 (by decide),
    h.ban 0 5 v68 (by decide),
    True.intro⟩

private theorem node69 (h : Rules p [0,1,1,0,0,0,0])
    (v10 : p (0,10) ≠ 0) (v18 : p (0,18) ≠ 0) (v55 : p (2,11) ≠ 0) (v77 : p (3,11) ≠ 0) (v106 : p (4,18) ≠ 0) (v176 : p (8,0) ≠ 0) (v205 : p (9,7) ≠ 0) : False :=
  h.cut 1 6 (by decide) ⟨
    (fun q => h.limit 1 [6,0] (by decide) ⟨q,v176,True.intro⟩),
    h.ban 3 6 v106 (by decide),
    (fun v68 => node68 h v10 v55 v68 v77 v205),
    h.ban 3 6 v106 (by decide),
    h.ban 4 6 v18 (by decide),
    h.ban 0 6 v106 (by decide),
    h.ban 0 6 v106 (by decide),
    True.intro⟩

private theorem node70 (h : Rules p [0,1,1,0,0,0,0])
    (v10 : p (0,10) ≠ 0) (v18 : p (0,18) ≠ 0) (v20 : p (0,20) ≠ 0) (v55 : p (2,11) ≠ 0) (v77 : p (3,11) ≠ 0) (v106 : p (4,18) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 2 7 (by decide) ⟨
    (fun v205 => node69 h v10 v18 v55 v77 v106 v176 v205),
    h.ban 3 7 v106 (by decide),
    h.ban 1 0 v176 (by decide),
    h.ban 5 8 v20 (by decide),
    h.ban 3 7 v106 (by decide),
    h.ban 1 0 v176 (by decide),
    h.ban 1 0 v176 (by decide),
    True.intro⟩

private theorem node71 (h : Rules p [0,1,1,0,0,0,0])
    (v10 : p (0,10) ≠ 0) (v18 : p (0,18) ≠ 0) (v55 : p (2,11) ≠ 0) (v77 : p (3,11) ≠ 0) (v106 : p (4,18) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 6 7 (by decide) ⟨
    (fun q => h.limit 6 [7] (by decide) ⟨q,True.intro⟩),
    h.ban 4 7 v106 (by decide),
    (fun v20 => node70 h v10 v18 v20 v55 v77 v106 v176),
    h.ban 3 7 v106 (by decide),
    h.ban 1 7 v106 (by decide),
    True.intro⟩

private theorem node72 (h : Rules p [0,1,1,0,0,0,0])
    (v10 : p (0,10) ≠ 0) (v55 : p (2,11) ≠ 0) (v77 : p (3,11) ≠ 0) (v106 : p (4,18) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 6 6 (by decide) ⟨
    (fun q => h.limit 6 [6] (by decide) ⟨q,True.intro⟩),
    (fun v18 => node71 h v10 v18 v55 v77 v106 v176),
    h.ban 4 7 v106 (by decide),
    h.ban 2 6 v106 (by decide),
    h.ban 3 6 v106 (by decide),
    True.intro⟩

private theorem node73 (h : Rules p [0,1,1,0,0,0,0])
    (v10 : p (0,10) ≠ 0) (v55 : p (2,11) ≠ 0) (v77 : p (3,11) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 0 21 (by decide) ⟨
    (fun q => h.limit 0 [21] (by decide) ⟨q,True.intro⟩),
    h.ban 1 0 v176 (by decide),
    h.ban 1 0 v176 (by decide),
    (fun v106 => node72 h v10 v55 v77 v106 v176),
    h.ban 1 0 v176 (by decide),
    h.ban 0 14 v77 (by decide),
    h.ban 0 14 v77 (by decide),
    h.ban 1 21 v55 (by decide),
    h.ban 1 0 v176 (by decide),
    True.intro⟩

private theorem node74 (h : Rules p [0,1,1,0,0,0,0])
    (v55 : p (2,11) ≠ 0) (v77 : p (3,11) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 6 20 (by decide) ⟨
    (fun q => h.limit 6 [20] (by decide) ⟨q,True.intro⟩),
    (fun v10 => node73 h v10 v55 v77 v176),
    h.ban 4 21 v55 (by decide),
    h.ban 4 21 v55 (by decide),
    h.ban 4 21 v55 (by decide),
    True.intro⟩

private theorem node75 (h : Rules p [0,1,1,0,0,0,0])
    (v13 : p (0,13) ≠ 0) (v77 : p (3,11) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 4 0 (by decide) ⟨
    (fun q => h.limit 4 [0] (by decide) ⟨q,True.intro⟩),
    h.ban 6 0 v13 (by decide),
    h.ban 2 21 v77 (by decide),
    (fun v55 => node74 h v55 v77 v176),
    h.ban 1 0 v176 (by decide),
    h.ban 1 0 v176 (by decide),
    h.ban 1 0 v176 (by decide),
    True.intro⟩

private theorem node76 (h : Rules p [0,1,1,0,0,0,0])
    (v13 : p (0,13) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 5 0 (by decide) ⟨
    (fun q => h.limit 5 [0] (by decide) ⟨q,True.intro⟩),
    h.ban 6 0 v13 (by decide),
    (fun v33 => node67 h v13 v33 v176),
    h.ban 4 1 v13 (by decide),
    h.ban 1 0 v176 (by decide),
    (fun v77 => node75 h v13 v77 v176),
    h.ban 1 0 v176 (by decide),
    True.intro⟩

private theorem node77 (h : Rules p [0,1,1,0,0,0,0])
    (v2 : p (0,2) ≠ 0) (v22 : p (1,0) ≠ 0) (v30 : p (1,8) ≠ 0) (v131 : p (5,21) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 1 11 (by decide) ⟨
    (fun q => h.limit 1 [11,0] (by decide) ⟨q,v176,True.intro⟩),
    h.ban 4 11 v22 (by decide),
    h.ban 2 18 v30 (by decide),
    h.ban 2 10 v22 (by decide),
    h.ban 1 10 v131 (by decide),
    h.ban 4 12 v2 (by decide),
    h.ban 2 18 v30 (by decide),
    True.intro⟩

private theorem node78 (h : Rules p [0,1,1,0,0,0,0])
    (v2 : p (0,2) ≠ 0) (v10 : p (0,10) ≠ 0) (v22 : p (1,0) ≠ 0) (v51 : p (2,7) ≠ 0) (v80 : p (3,14) ≠ 0) (v131 : p (5,21) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 6 18 (by decide) ⟨
    (fun q => h.limit 6 [18] (by decide) ⟨q,True.intro⟩),
    h.ban 4 18 v51 (by decide),
    h.ban 6 19 v10 (by decide),
    (fun v30 => node77 h v2 v22 v30 v131 v176),
    h.ban 1 18 v80 (by decide),
    True.intro⟩

private theorem node79 (h : Rules p [0,1,1,0,0,0,0])
    (v2 : p (0,2) ≠ 0) (v10 : p (0,10) ≠ 0) (v14 : p (0,14) ≠ 0) (v22 : p (1,0) ≠ 0) (v80 : p (3,14) ≠ 0) (v131 : p (5,21) ≠ 0) (v144 : p (6,12) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 1 17 (by decide) ⟨
    (fun q => h.limit 1 [17,0] (by decide) ⟨q,v176,True.intro⟩),
    (fun v51 => node78 h v2 v10 v22 v51 v80 v131 v176),
    h.ban 5 2 v14 (by decide),
    h.ban 0 16 v144 (by decide),
    h.ban 0 16 v144 (by decide),
    h.ban 0 17 v80 (by decide),
    h.ban 0 16 v144 (by decide),
    True.intro⟩

private theorem node80 (h : Rules p [0,1,1,0,0,0,0])
    (v2 : p (0,2) ≠ 0) (v10 : p (0,10) ≠ 0) (v14 : p (0,14) ≠ 0) (v16 : p (0,16) ≠ 0) (v22 : p (1,0) ≠ 0) (v124 : p (5,14) ≠ 0) (v131 : p (5,21) ≠ 0) (v144 : p (6,12) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 5 3 (by decide) ⟨
    (fun q => h.limit 5 [3] (by decide) ⟨q,True.intro⟩),
    h.ban 6 2 v14 (by decide),
    h.ban 5 2 v14 (by decide),
    h.ban 4 4 v16 (by decide),
    h.ban 1 3 v124 (by decide),
    (fun v80 => node79 h v2 v10 v14 v22 v80 v131 v144 v176),
    h.ban 0 2 v124 (by decide),
    True.intro⟩

private theorem node81 (h : Rules p [0,1,1,0,0,0,0])
    (v10 : p (0,10) ≠ 0) (v37 : p (1,15) ≠ 0) (v132 : p (6,0) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 1 19 (by decide) ⟨
    (fun q => h.limit 1 [19,0] (by decide) ⟨q,v176,True.intro⟩),
    h.ban 4 20 v10 (by decide),
    h.ban 2 3 v37 (by decide),
    h.ban 0 11 v132 (by decide),
    h.ban 2 3 v37 (by decide),
    h.ban 4 20 v10 (by decide),
    h.ban 0 4 v132 (by decide),
    True.intro⟩

private theorem node82 (h : Rules p [0,1,1,0,0,0,0])
    (v10 : p (0,10) ≠ 0) (v17 : p (0,17) ≠ 0) (v22 : p (1,0) ≠ 0) (v37 : p (1,15) ≠ 0) (v124 : p (5,14) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 1 4 (by decide) ⟨
    (fun q => h.limit 1 [4,0] (by decide) ⟨q,v176,True.intro⟩),
    h.ban 4 4 v37 (by decide),
    h.ban 2 10 v22 (by decide),
    h.ban 2 3 v37 (by decide),
    h.ban 1 3 v124 (by decide),
    h.ban 4 5 v17 (by decide),
    (fun v132 => node81 h v10 v37 v132 v176),
    True.intro⟩

private theorem node83 (h : Rules p [0,1,1,0,0,0,0])
    (v10 : p (0,10) ≠ 0) (v22 : p (1,0) ≠ 0) (v37 : p (1,15) ≠ 0) (v124 : p (5,14) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 6 4 (by decide) ⟨
    (fun q => h.limit 6 [4] (by decide) ⟨q,True.intro⟩),
    h.ban 4 4 v37 (by decide),
    (fun v17 => node82 h v10 v17 v22 v37 v124 v176),
    h.ban 5 4 v37 (by decide),
    h.ban 4 4 v37 (by decide),
    True.intro⟩

private theorem node84 (h : Rules p [0,1,1,0,0,0,0])
    (v2 : p (0,2) ≠ 0) (v10 : p (0,10) ≠ 0) (v14 : p (0,14) ≠ 0) (v22 : p (1,0) ≠ 0) (v124 : p (5,14) ≠ 0) (v131 : p (5,21) ≠ 0) (v144 : p (6,12) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 6 3 (by decide) ⟨
    (fun q => h.limit 6 [3] (by decide) ⟨q,True.intro⟩),
    h.ban 6 2 v14 (by decide),
    (fun v16 => node80 h v2 v10 v14 v16 v22 v124 v131 v144 v176),
    (fun v37 => node83 h v10 v22 v37 v124 v176),
    h.ban 1 3 v124 (by decide),
    True.intro⟩

private theorem node85 (h : Rules p [0,1,1,0,0,0,0])
    (v10 : p (0,10) ≠ 0) (v14 : p (0,14) ≠ 0) (v22 : p (1,0) ≠ 0) (v124 : p (5,14) ≠ 0) (v131 : p (5,21) ≠ 0) (v144 : p (6,12) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 6 11 (by decide) ⟨
    (fun q => h.limit 6 [11] (by decide) ⟨q,True.intro⟩),
    h.ban 4 11 v22 (by decide),
    (fun v2 => node84 h v2 v10 v14 v22 v124 v131 v144 v176),
    h.ban 5 11 v22 (by decide),
    h.ban 4 11 v22 (by decide),
    True.intro⟩

private theorem node86 (h : Rules p [0,1,1,0,0,0,0])
    (v10 : p (0,10) ≠ 0) (v14 : p (0,14) ≠ 0) (v21 : p (0,21) ≠ 0) (v124 : p (5,14) ≠ 0) (v131 : p (5,21) ≠ 0) (v144 : p (6,12) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 5 10 (by decide) ⟨
    (fun q => h.limit 5 [10] (by decide) ⟨q,True.intro⟩),
    h.ban 6 9 v21 (by decide),
    h.ban 5 9 v21 (by decide),
    (fun v22 => node85 h v10 v14 v22 v124 v131 v144 v176),
    h.ban 1 10 v131 (by decide),
    h.ban 0 2 v124 (by decide),
    h.ban 0 2 v124 (by decide),
    True.intro⟩

private theorem node87 (h : Rules p [0,1,1,0,0,0,0])
    (v10 : p (0,10) ≠ 0) (v14 : p (0,14) ≠ 0) (v21 : p (0,21) ≠ 0) (v85 : p (3,19) ≠ 0) (v124 : p (5,14) ≠ 0) (v144 : p (6,12) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 1 9 (by decide) ⟨
    (fun q => h.limit 1 [9,0] (by decide) ⟨q,v176,True.intro⟩),
    h.ban 4 9 v21 (by decide),
    h.ban 0 8 v144 (by decide),
    h.ban 2 8 v85 (by decide),
    h.ban 3 8 v85 (by decide),
    (fun v131 => node86 h v10 v14 v21 v124 v131 v144 v176),
    h.ban 0 1 v144 (by decide),
    True.intro⟩

private theorem node88 (h : Rules p [0,1,1,0,0,0,0])
    (v10 : p (0,10) ≠ 0) (v14 : p (0,14) ≠ 0) (v21 : p (0,21) ≠ 0) (v85 : p (3,19) ≠ 0) (v144 : p (6,12) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 1 2 (by decide) ⟨
    (fun q => h.limit 1 [2,0] (by decide) ⟨q,v176,True.intro⟩),
    h.ban 4 2 v14 (by decide),
    h.ban 2 8 v85 (by decide),
    h.ban 4 2 v14 (by decide),
    h.ban 4 2 v14 (by decide),
    (fun v124 => node87 h v10 v14 v21 v85 v124 v144 v176),
    h.ban 0 1 v144 (by decide),
    True.intro⟩

private theorem node89 (h : Rules p [0,1,1,0,0,0,0])
    (v10 : p (0,10) ≠ 0) (v14 : p (0,14) ≠ 0) (v21 : p (0,21) ≠ 0) (v34 : p (1,12) ≠ 0) (v85 : p (3,19) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 3 1 (by decide) ⟨
    (fun q => h.limit 3 [1] (by decide) ⟨q,True.intro⟩),
    h.ban 5 1 v34 (by decide),
    h.ban 4 1 v34 (by decide),
    h.ban 2 0 v34 (by decide),
    h.ban 2 0 v34 (by decide),
    h.ban 4 2 v14 (by decide),
    h.ban 4 2 v14 (by decide),
    (fun v144 => node88 h v10 v14 v21 v85 v144 v176),
    h.ban 0 0 v85 (by decide),
    True.intro⟩

private theorem node90 (h : Rules p [0,1,1,0,0,0,0])
    (v10 : p (0,10) ≠ 0) (v14 : p (0,14) ≠ 0) (v34 : p (1,12) ≠ 0) (v85 : p (3,19) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 6 8 (by decide) ⟨
    (fun q => h.limit 6 [8] (by decide) ⟨q,True.intro⟩),
    h.ban 5 8 v85 (by decide),
    (fun v21 => node89 h v10 v14 v21 v34 v85 v176),
    h.ban 2 8 v85 (by decide),
    h.ban 3 8 v85 (by decide),
    True.intro⟩

private theorem node91 (h : Rules p [0,1,1,0,0,0,0])
    (v22 : p (1,0) ≠ 0) (v72 : p (3,6) ≠ 0) (v96 : p (4,8) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 1 11 (by decide) ⟨
    (fun q => h.limit 1 [11,0] (by decide) ⟨q,v176,True.intro⟩),
    h.ban 4 11 v22 (by decide),
    h.ban 2 17 v72 (by decide),
    h.ban 2 10 v22 (by decide),
    h.ban 1 10 v72 (by decide),
    h.ban 0 11 v96 (by decide),
    h.ban 0 11 v96 (by decide),
    True.intro⟩

private theorem node92 (h : Rules p [0,1,1,0,0,0,0])
    (v65 : p (2,21) ≠ 0) (v72 : p (3,6) ≠ 0) (v96 : p (4,8) ≠ 0) (v124 : p (5,14) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 5 10 (by decide) ⟨
    (fun q => h.limit 5 [10] (by decide) ⟨q,True.intro⟩),
    h.ban 4 10 v65 (by decide),
    h.ban 2 9 v124 (by decide),
    (fun v22 => node91 h v22 v72 v96 v176),
    h.ban 4 10 v65 (by decide),
    h.ban 0 2 v124 (by decide),
    h.ban 0 2 v124 (by decide),
    True.intro⟩

private theorem node93 (h : Rules p [0,1,1,0,0,0,0])
    (v8 : p (0,8) ≠ 0) (v10 : p (0,10) ≠ 0) (v65 : p (2,21) ≠ 0) (v72 : p (3,6) ≠ 0) (v80 : p (3,14) ≠ 0) (v124 : p (5,14) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 4 19 (by decide) ⟨
    (fun q => h.limit 4 [19] (by decide) ⟨q,True.intro⟩),
    h.ban 6 19 v10 (by decide),
    h.ban 5 18 v8 (by decide),
    h.ban 1 18 v80 (by decide),
    h.ban 4 20 v10 (by decide),
    (fun v96 => node92 h v65 v72 v96 v124 v176),
    h.ban 1 18 v80 (by decide),
    True.intro⟩

private theorem node94 (h : Rules p [0,1,1,0,0,0,0])
    (v10 : p (0,10) ≠ 0) (v65 : p (2,21) ≠ 0) (v72 : p (3,6) ≠ 0) (v80 : p (3,14) ≠ 0) (v116 : p (5,6) ≠ 0) (v124 : p (5,14) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 6 17 (by decide) ⟨
    (fun q => h.limit 6 [17] (by decide) ⟨q,True.intro⟩),
    h.ban 4 17 v116 (by decide),
    (fun v8 => node93 h v8 v10 v65 v72 v80 v124 v176),
    h.ban 2 17 v72 (by decide),
    h.ban 1 17 v116 (by decide),
    True.intro⟩

private theorem node95 (h : Rules p [0,1,1,0,0,0,0])
    (v10 : p (0,10) ≠ 0) (v65 : p (2,21) ≠ 0) (v80 : p (3,14) ≠ 0) (v116 : p (5,6) ≠ 0) (v124 : p (5,14) ≠ 0) (v151 : p (6,19) ≠ 0) (v176 : p (8,0) ≠ 0) (v205 : p (9,7) ≠ 0) : False :=
  h.cut 2 16 (by decide) ⟨
    (fun q => h.limit 2 [16,7] (by decide) ⟨q,v205,True.intro⟩),
    h.ban 3 16 v116 (by decide),
    h.ban 0 8 v151 (by decide),
    (fun v72 => node94 h v10 v65 v72 v80 v116 v124 v176),
    h.ban 0 16 v116 (by decide),
    h.ban 1 9 v65 (by decide),
    h.ban 0 1 v151 (by decide),
    True.intro⟩

private theorem node96 (h : Rules p [0,1,1,0,0,0,0])
    (v10 : p (0,10) ≠ 0) (v20 : p (0,20) ≠ 0) (v80 : p (3,14) ≠ 0) (v116 : p (5,6) ≠ 0) (v124 : p (5,14) ≠ 0) (v151 : p (6,19) ≠ 0) (v176 : p (8,0) ≠ 0) (v205 : p (9,7) ≠ 0) : False :=
  h.cut 5 9 (by decide) ⟨
    (fun q => h.limit 5 [9] (by decide) ⟨q,True.intro⟩),
    h.ban 6 8 v20 (by decide),
    h.ban 2 8 v151 (by decide),
    h.ban 2 9 v124 (by decide),
    (fun v65 => node95 h v10 v65 v80 v116 v124 v151 v176 v205),
    h.ban 0 1 v151 (by decide),
    h.ban 0 1 v151 (by decide),
    True.intro⟩

private theorem node97 (h : Rules p [0,1,1,0,0,0,0])
    (v10 : p (0,10) ≠ 0) (v14 : p (0,14) ≠ 0) (v20 : p (0,20) ≠ 0) (v34 : p (1,12) ≠ 0) (v80 : p (3,14) ≠ 0) (v124 : p (5,14) ≠ 0) (v151 : p (6,19) ≠ 0) (v176 : p (8,0) ≠ 0) (v205 : p (9,7) ≠ 0) : False :=
  h.cut 2 1 (by decide) ⟨
    (fun q => h.limit 2 [1,7] (by decide) ⟨q,v205,True.intro⟩),
    h.ban 5 1 v34 (by decide),
    h.ban 2 0 v34 (by decide),
    h.ban 5 2 v14 (by decide),
    h.ban 4 2 v14 (by decide),
    (fun v116 => node96 h v10 v20 v80 v116 v124 v151 v176 v205),
    h.ban 0 1 v151 (by decide),
    True.intro⟩

private theorem node98 (h : Rules p [0,1,1,0,0,0,0])
    (v10 : p (0,10) ≠ 0) (v14 : p (0,14) ≠ 0) (v20 : p (0,20) ≠ 0) (v34 : p (1,12) ≠ 0) (v80 : p (3,14) ≠ 0) (v124 : p (5,14) ≠ 0) (v151 : p (6,19) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 2 7 (by decide) ⟨
    (fun v205 => node97 h v10 v14 v20 v34 v80 v124 v151 v176 v205),
    h.ban 4 8 v20 (by decide),
    h.ban 1 0 v176 (by decide),
    h.ban 0 0 v151 (by decide),
    h.ban 0 0 v151 (by decide),
    h.ban 1 0 v176 (by decide),
    h.ban 1 0 v176 (by decide),
    True.intro⟩

private theorem node99 (h : Rules p [0,1,1,0,0,0,0])
    (v41 : p (1,19) ≠ 0) (v55 : p (2,11) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 0 21 (by decide) ⟨
    (fun q => h.limit 0 [21] (by decide) ⟨q,True.intro⟩),
    h.ban 1 0 v176 (by decide),
    h.ban 1 0 v176 (by decide),
    h.ban 3 7 v41 (by decide),
    h.ban 1 0 v176 (by decide),
    h.ban 3 7 v41 (by decide),
    h.ban 3 21 v55 (by decide),
    h.ban 1 21 v55 (by decide),
    h.ban 1 0 v176 (by decide),
    True.intro⟩

private theorem node100 (h : Rules p [0,1,1,0,0,0,0])
    (v21 : p (0,21) ≠ 0) (v55 : p (2,11) ≠ 0) (v151 : p (6,19) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 5 8 (by decide) ⟨
    (fun q => h.limit 5 [8] (by decide) ⟨q,True.intro⟩),
    h.ban 6 8 v21 (by decide),
    (fun v41 => node99 h v41 v55 v176),
    h.ban 2 8 v151 (by decide),
    h.ban 3 8 v151 (by decide),
    h.ban 0 0 v151 (by decide),
    h.ban 0 0 v151 (by decide),
    True.intro⟩

private theorem node101 (h : Rules p [0,1,1,0,0,0,0])
    (v10 : p (0,10) ≠ 0) (v14 : p (0,14) ≠ 0) (v34 : p (1,12) ≠ 0) (v55 : p (2,11) ≠ 0) (v80 : p (3,14) ≠ 0) (v124 : p (5,14) ≠ 0) (v151 : p (6,19) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 6 8 (by decide) ⟨
    (fun q => h.limit 6 [8] (by decide) ⟨q,True.intro⟩),
    (fun v20 => node98 h v10 v14 v20 v34 v80 v124 v151 v176),
    (fun v21 => node100 h v21 v55 v151 v176),
    h.ban 2 8 v151 (by decide),
    h.ban 3 8 v151 (by decide),
    True.intro⟩

private theorem node102 (h : Rules p [0,1,1,0,0,0,0])
    (v10 : p (0,10) ≠ 0) (v14 : p (0,14) ≠ 0) (v16 : p (0,16) ≠ 0) (v34 : p (1,12) ≠ 0) (v55 : p (2,11) ≠ 0) (v124 : p (5,14) ≠ 0) (v151 : p (6,19) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 5 3 (by decide) ⟨
    (fun q => h.limit 5 [3] (by decide) ⟨q,True.intro⟩),
    h.ban 6 2 v14 (by decide),
    h.ban 5 2 v14 (by decide),
    h.ban 4 4 v16 (by decide),
    h.ban 1 3 v124 (by decide),
    (fun v80 => node101 h v10 v14 v34 v55 v80 v124 v151 v176),
    h.ban 0 2 v124 (by decide),
    True.intro⟩

private theorem node103 (h : Rules p [0,1,1,0,0,0,0])
    (v17 : p (0,17) ≠ 0) (v37 : p (1,15) ≠ 0) (v96 : p (4,8) ≠ 0) (v148 : p (6,16) ≠ 0) : False :=
  h.cut 3 4 (by decide) ⟨
    (fun q => h.limit 3 [4] (by decide) ⟨q,True.intro⟩),
    h.ban 5 4 v37 (by decide),
    h.ban 4 4 v37 (by decide),
    h.ban 2 3 v37 (by decide),
    h.ban 2 3 v37 (by decide),
    h.ban 4 5 v17 (by decide),
    h.ban 4 5 v17 (by decide),
    h.ban 0 19 v148 (by decide),
    h.ban 0 11 v96 (by decide),
    True.intro⟩

private theorem node104 (h : Rules p [0,1,1,0,0,0,0])
    (v10 : p (0,10) ≠ 0) (v17 : p (0,17) ≠ 0) (v37 : p (1,15) ≠ 0) (v148 : p (6,16) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 1 19 (by decide) ⟨
    (fun q => h.limit 1 [19,0] (by decide) ⟨q,v176,True.intro⟩),
    h.ban 4 20 v10 (by decide),
    h.ban 2 3 v37 (by decide),
    (fun v96 => node103 h v17 v37 v96 v148),
    h.ban 2 3 v37 (by decide),
    h.ban 4 20 v10 (by decide),
    h.ban 0 19 v148 (by decide),
    True.intro⟩

private theorem node105 (h : Rules p [0,1,1,0,0,0,0])
    (v10 : p (0,10) ≠ 0) (v17 : p (0,17) ≠ 0) (v37 : p (1,15) ≠ 0) (v55 : p (2,11) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 1 20 (by decide) ⟨
    (fun q => h.limit 1 [20,0] (by decide) ⟨q,v176,True.intro⟩),
    h.ban 4 21 v55 (by decide),
    h.ban 5 5 v17 (by decide),
    h.ban 4 20 v10 (by decide),
    h.ban 4 20 v10 (by decide),
    h.ban 1 21 v55 (by decide),
    (fun v148 => node104 h v10 v17 v37 v148 v176),
    True.intro⟩

private theorem node106 (h : Rules p [0,1,1,0,0,0,0])
    (v10 : p (0,10) ≠ 0) (v37 : p (1,15) ≠ 0) (v55 : p (2,11) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 6 4 (by decide) ⟨
    (fun q => h.limit 6 [4] (by decide) ⟨q,True.intro⟩),
    h.ban 4 4 v37 (by decide),
    (fun v17 => node105 h v10 v17 v37 v55 v176),
    h.ban 5 4 v37 (by decide),
    h.ban 4 4 v37 (by decide),
    True.intro⟩

private theorem node107 (h : Rules p [0,1,1,0,0,0,0])
    (v10 : p (0,10) ≠ 0) (v14 : p (0,14) ≠ 0) (v34 : p (1,12) ≠ 0) (v55 : p (2,11) ≠ 0) (v124 : p (5,14) ≠ 0) (v151 : p (6,19) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 6 3 (by decide) ⟨
    (fun q => h.limit 6 [3] (by decide) ⟨q,True.intro⟩),
    h.ban 6 2 v14 (by decide),
    (fun v16 => node102 h v10 v14 v16 v34 v55 v124 v151 v176),
    (fun v37 => node106 h v10 v37 v55 v176),
    h.ban 1 3 v124 (by decide),
    True.intro⟩

private theorem node108 (h : Rules p [0,1,1,0,0,0,0])
    (v10 : p (0,10) ≠ 0) (v14 : p (0,14) ≠ 0) (v34 : p (1,12) ≠ 0) (v55 : p (2,11) ≠ 0) (v151 : p (6,19) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 1 2 (by decide) ⟨
    (fun q => h.limit 1 [2,0] (by decide) ⟨q,v176,True.intro⟩),
    h.ban 4 2 v14 (by decide),
    h.ban 0 1 v151 (by decide),
    h.ban 4 2 v14 (by decide),
    h.ban 4 2 v14 (by decide),
    (fun v124 => node107 h v10 v14 v34 v55 v124 v151 v176),
    h.ban 0 1 v151 (by decide),
    True.intro⟩

private theorem node109 (h : Rules p [0,1,1,0,0,0,0])
    (v10 : p (0,10) ≠ 0) (v14 : p (0,14) ≠ 0) (v34 : p (1,12) ≠ 0) (v55 : p (2,11) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 1 1 (by decide) ⟨
    (fun q => h.limit 1 [1,0] (by decide) ⟨q,v176,True.intro⟩),
    h.ban 4 1 v34 (by decide),
    (fun v85 => node90 h v10 v14 v34 v85 v176),
    h.ban 2 0 v34 (by decide),
    h.ban 1 0 v176 (by decide),
    h.ban 4 2 v14 (by decide),
    (fun v151 => node108 h v10 v14 v34 v55 v151 v176),
    True.intro⟩

private theorem node110 (h : Rules p [0,1,1,0,0,0,0])
    (v14 : p (0,14) ≠ 0) (v34 : p (1,12) ≠ 0) (v55 : p (2,11) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 6 20 (by decide) ⟨
    (fun q => h.limit 6 [20] (by decide) ⟨q,True.intro⟩),
    (fun v10 => node109 h v10 v14 v34 v55 v176),
    h.ban 4 21 v55 (by decide),
    h.ban 4 21 v55 (by decide),
    h.ban 4 21 v55 (by decide),
    True.intro⟩

private theorem node111 (h : Rules p [0,1,1,0,0,0,0])
    (v14 : p (0,14) ≠ 0) (v34 : p (1,12) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 4 0 (by decide) ⟨
    (fun q => h.limit 4 [0] (by decide) ⟨q,True.intro⟩),
    h.ban 5 0 v34 (by decide),
    h.ban 5 0 v34 (by decide),
    (fun v55 => node110 h v14 v34 v55 v176),
    h.ban 1 0 v176 (by decide),
    h.ban 1 0 v176 (by decide),
    h.ban 1 0 v176 (by decide),
    True.intro⟩

private theorem node112 (h : Rules p [0,1,1,0,0,0,0])
    (v34 : p (1,12) ≠ 0) (v176 : p (8,0) ≠ 0) : False :=
  h.cut 6 1 (by decide) ⟨
    (fun q => h.limit 6 [1] (by decide) ⟨q,True.intro⟩),
    h.ban 4 1 v34 (by decide),
    (fun v14 => node111 h v14 v34 v176),
    h.ban 5 1 v34 (by decide),
    h.ban 4 1 v34 (by decide),
    True.intro⟩

private theorem node113 (h : Rules p [0,1,1,0,0,0,0])
    (v176 : p (8,0) ≠ 0) : False :=
  h.cut 6 0 (by decide) ⟨
    (fun q => h.limit 6 [0] (by decide) ⟨q,True.intro⟩),
    (fun v12 => node61 h v12 v176),
    (fun v13 => node76 h v13 v176),
    (fun v34 => node112 h v34 v176),
    h.ban 1 0 v176 (by decide),
    True.intro⟩

private theorem node114 (h : Rules p [1,0,0,0,0,0,1])
    (v57 : p (2,13) ≠ 0) (v77 : p (3,11) ≠ 0) (v130 : p (5,20) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 0 15 (by decide) ⟨
    (fun q => h.limit 0 [15,0] (by decide) ⟨q,v154,True.intro⟩),
    h.ban 3 1 v57 (by decide),
    h.ban 0 8 v130 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 1 15 v77 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 3 1 v57 (by decide),
    True.intro⟩

private theorem node115 (h : Rules p [1,0,0,0,0,0,1])
    (v57 : p (2,13) ≠ 0) (v84 : p (3,18) ≠ 0) (v130 : p (5,20) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 3 0 (by decide) ⟨
    (fun q => h.limit 3 [0] (by decide) ⟨q,True.intro⟩),
    h.ban 4 1 v57 (by decide),
    h.ban 4 1 v57 (by decide),
    (fun v77 => node114 h v57 v77 v130 v154),
    h.ban 0 21 v84 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node116 (h : Rules p [1,0,0,0,0,0,1])
    (v20 : p (0,20) ≠ 0) (v57 : p (2,13) ≠ 0) (v84 : p (3,18) ≠ 0) (v86 : p (3,20) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 4 9 (by decide) ⟨
    (fun q => h.limit 4 [9] (by decide) ⟨q,True.intro⟩),
    h.ban 5 9 v86 (by decide),
    h.ban 2 8 v86 (by decide),
    h.ban 4 8 v20 (by decide),
    h.ban 3 9 v86 (by decide),
    h.ban 0 1 v86 (by decide),
    (fun v130 => node115 h v57 v84 v130 v154),
    True.intro⟩

private theorem node117 (h : Rules p [1,0,0,0,0,0,1])
    (v20 : p (0,20) ≠ 0) (v57 : p (2,13) ≠ 0) (v86 : p (3,20) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 2 7 (by decide) ⟨
    (fun q => h.limit 2 [7] (by decide) ⟨q,True.intro⟩),
    h.ban 4 8 v20 (by decide),
    (fun v84 => node116 h v20 v57 v84 v86 v154),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node118 (h : Rules p [1,0,0,0,0,0,1])
    (v19 : p (0,19) ≠ 0) (v64 : p (2,20) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 2 7 (by decide) ⟨
    (fun q => h.limit 2 [7] (by decide) ⟨q,True.intro⟩),
    h.ban 4 8 v64 (by decide),
    h.ban 5 7 v19 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node119 (h : Rules p [1,0,0,0,0,0,1])
    (v64 : p (2,20) ≠ 0) (v154 : p (7,0) ≠ 0) (v286 : p (13,0) ≠ 0) : False :=
  h.cut 6 7 (by decide) ⟨
    (fun q => h.limit 6 [7,0] (by decide) ⟨q,v286,True.intro⟩),
    (fun v19 => node118 h v19 v64 v154),
    h.ban 4 8 v64 (by decide),
    h.ban 4 8 v64 (by decide),
    h.ban 4 8 v64 (by decide),
    True.intro⟩

private theorem node120 (h : Rules p [1,0,0,0,0,0,1])
    (v57 : p (2,13) ≠ 0) (v86 : p (3,20) ≠ 0) (v154 : p (7,0) ≠ 0) (v286 : p (13,0) ≠ 0) : False :=
  h.cut 6 8 (by decide) ⟨
    (fun q => h.limit 6 [8,0] (by decide) ⟨q,v286,True.intro⟩),
    (fun v20 => node117 h v20 v57 v86 v154),
    h.ban 5 9 v86 (by decide),
    h.ban 2 8 v86 (by decide),
    (fun v64 => node119 h v64 v154 v286),
    True.intro⟩

private theorem node121 (h : Rules p [1,0,0,0,0,0,1])
    (v15 : p (0,15) ≠ 0) (v57 : p (2,13) ≠ 0) (v79 : p (3,13) ≠ 0) (v154 : p (7,0) ≠ 0) (v286 : p (13,0) ≠ 0) : False :=
  h.cut 1 2 (by decide) ⟨
    (fun q => h.limit 1 [2] (by decide) ⟨q,True.intro⟩),
    h.ban 4 2 v57 (by decide),
    (fun v86 => node120 h v57 v86 v154 v286),
    h.ban 3 1 v57 (by decide),
    h.ban 1 1 v57 (by decide),
    h.ban 4 3 v15 (by decide),
    h.ban 0 16 v79 (by decide),
    True.intro⟩

private theorem node122 (h : Rules p [1,0,0,0,0,0,1])
    (v15 : p (0,15) ≠ 0) (v57 : p (2,13) ≠ 0) (v154 : p (7,0) ≠ 0) (v286 : p (13,0) ≠ 0) : False :=
  h.cut 5 2 (by decide) ⟨
    (fun q => h.limit 5 [2] (by decide) ⟨q,True.intro⟩),
    h.ban 4 2 v57 (by decide),
    h.ban 3 1 v57 (by decide),
    h.ban 4 3 v15 (by decide),
    h.ban 4 2 v57 (by decide),
    (fun v79 => node121 h v15 v57 v79 v154 v286),
    h.ban 3 1 v57 (by decide),
    True.intro⟩

private theorem node123 (h : Rules p [1,0,0,0,0,0,1])
    (v57 : p (2,13) ≠ 0) (v116 : p (5,6) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 0 15 (by decide) ⟨
    (fun q => h.limit 0 [15,0] (by decide) ⟨q,v154,True.intro⟩),
    h.ban 3 1 v57 (by decide),
    h.ban 1 16 v116 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 1 16 v116 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 3 1 v57 (by decide),
    True.intro⟩

private theorem node124 (h : Rules p [1,0,0,0,0,0,1])
    (v36 : p (1,14) ≠ 0) (v57 : p (2,13) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 2 1 (by decide) ⟨
    (fun q => h.limit 2 [1] (by decide) ⟨q,True.intro⟩),
    h.ban 3 1 v57 (by decide),
    h.ban 3 1 v57 (by decide),
    h.ban 2 2 v36 (by decide),
    h.ban 3 1 v57 (by decide),
    (fun v116 => node123 h v57 v116 v154),
    h.ban 3 1 v57 (by decide),
    True.intro⟩

private theorem node125 (h : Rules p [1,0,0,0,0,0,1])
    (v57 : p (2,13) ≠ 0) (v154 : p (7,0) ≠ 0) (v286 : p (13,0) ≠ 0) : False :=
  h.cut 6 2 (by decide) ⟨
    (fun q => h.limit 6 [2,0] (by decide) ⟨q,v286,True.intro⟩),
    h.ban 4 2 v57 (by decide),
    (fun v15 => node122 h v15 v57 v154 v286),
    (fun v36 => node124 h v36 v57 v154),
    h.ban 4 2 v57 (by decide),
    True.intro⟩

private theorem node126 (h : Rules p [1,0,0,0,0,0,1])
    (v12 : p (0,12) ≠ 0) (v57 : p (2,13) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 3 0 (by decide) ⟨
    (fun q => h.limit 3 [0] (by decide) ⟨q,True.intro⟩),
    h.ban 4 1 v57 (by decide),
    h.ban 4 1 v57 (by decide),
    h.ban 5 0 v12 (by decide),
    h.ban 4 0 v12 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node127 (h : Rules p [1,0,0,0,0,0,1])
    (v57 : p (2,13) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 6 0 (by decide) ⟨
    (fun v286 => node125 h v57 v154 v286),
    (fun v12 => node126 h v12 v57 v154),
    h.ban 4 1 v57 (by decide),
    h.ban 4 1 v57 (by decide),
    h.ban 4 1 v57 (by decide),
    True.intro⟩

private theorem node128 (h : Rules p [1,0,0,0,0,0,1])
    (v5 : p (0,5) ≠ 0) (v34 : p (1,12) ≠ 0) (v93 : p (4,5) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 1 15 (by decide) ⟨
    (fun q => h.limit 1 [15] (by decide) ⟨q,True.intro⟩),
    h.ban 3 15 v93 (by decide),
    h.ban 2 0 v34 (by decide),
    h.ban 3 15 v93 (by decide),
    h.ban 4 15 v5 (by decide),
    h.ban 2 0 v34 (by decide),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node129 (h : Rules p [1,0,0,0,0,0,1])
    (v34 : p (1,12) ≠ 0) (v93 : p (4,5) ≠ 0) (v154 : p (7,0) ≠ 0) (v287 : p (13,1) ≠ 0) : False :=
  h.cut 6 15 (by decide) ⟨
    (fun q => h.limit 6 [15,1] (by decide) ⟨q,v287,True.intro⟩),
    (fun v5 => node128 h v5 v34 v93 v154),
    h.ban 4 16 v93 (by decide),
    h.ban 2 15 v93 (by decide),
    h.ban 3 15 v93 (by decide),
    True.intro⟩

private theorem node130 (h : Rules p [1,0,0,0,0,0,1])
    (v34 : p (1,12) ≠ 0) (v123 : p (5,13) ≠ 0) (v154 : p (7,0) ≠ 0) (v287 : p (13,1) ≠ 0) : False :=
  h.cut 0 15 (by decide) ⟨
    (fun q => h.limit 0 [15,0] (by decide) ⟨q,v154,True.intro⟩),
    h.ban 3 1 v123 (by decide),
    (fun v93 => node129 h v34 v93 v154 v287),
    h.ban 0 0 v154 (by decide),
    h.ban 2 0 v34 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 1 v123 (by decide),
    True.intro⟩

private theorem node131 (h : Rules p [1,0,0,0,0,0,1])
    (v123 : p (5,13) ≠ 0) (v154 : p (7,0) ≠ 0) (v287 : p (13,1) ≠ 0) : False :=
  h.cut 5 1 (by decide) ⟨
    (fun q => h.limit 5 [1] (by decide) ⟨q,True.intro⟩),
    h.ban 6 1 v287 (by decide),
    (fun v34 => node130 h v34 v123 v154 v287),
    h.ban 3 1 v123 (by decide),
    h.ban 1 1 v123 (by decide),
    h.ban 3 1 v123 (by decide),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node132 (h : Rules p [1,0,0,0,0,0,1])
    (v21 : p (0,21) ≠ 0) (v93 : p (4,5) ≠ 0) (v123 : p (5,13) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 3 8 (by decide) ⟨
    (fun q => h.limit 3 [8] (by decide) ⟨q,True.intro⟩),
    h.ban 2 8 v123 (by decide),
    h.ban 4 9 v21 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 1 v123 (by decide),
    h.ban 0 8 v93 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node133 (h : Rules p [1,0,0,0,0,0,1])
    (v93 : p (4,5) ≠ 0) (v123 : p (5,13) ≠ 0) (v131 : p (5,21) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 5 9 (by decide) ⟨
    (fun q => h.limit 5 [9] (by decide) ⟨q,True.intro⟩),
    (fun v21 => node132 h v21 v93 v123 v154),
    h.ban 2 8 v123 (by decide),
    h.ban 3 9 v131 (by decide),
    h.ban 1 9 v131 (by decide),
    h.ban 0 1 v123 (by decide),
    h.ban 0 1 v123 (by decide),
    True.intro⟩

private theorem node134 (h : Rules p [1,0,0,0,0,0,1])
    (v7 : p (0,7) ≠ 0) (v93 : p (4,5) ≠ 0) (v123 : p (5,13) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 2 16 (by decide) ⟨
    (fun q => h.limit 2 [16] (by decide) ⟨q,True.intro⟩),
    h.ban 3 16 v93 (by decide),
    h.ban 0 8 v93 (by decide),
    h.ban 5 17 v7 (by decide),
    h.ban 3 16 v93 (by decide),
    (fun v131 => node133 h v93 v123 v131 v154),
    h.ban 0 1 v123 (by decide),
    True.intro⟩

private theorem node135 (h : Rules p [1,0,0,0,0,0,1])
    (v79 : p (3,13) ≠ 0) (v93 : p (4,5) ≠ 0) (v123 : p (5,13) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 4 17 (by decide) ⟨
    (fun q => h.limit 4 [17] (by decide) ⟨q,True.intro⟩),
    (fun v7 => node134 h v7 v93 v123 v154),
    h.ban 3 16 v93 (by decide),
    h.ban 1 16 v93 (by decide),
    h.ban 1 17 v79 (by decide),
    h.ban 3 16 v93 (by decide),
    h.ban 1 16 v93 (by decide),
    True.intro⟩

private theorem node136 (h : Rules p [1,0,0,0,0,0,1])
    (v93 : p (4,5) ≠ 0) (v123 : p (5,13) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 2 1 (by decide) ⟨
    (fun q => h.limit 2 [1] (by decide) ⟨q,True.intro⟩),
    h.ban 3 1 v123 (by decide),
    h.ban 3 1 v123 (by decide),
    (fun v79 => node135 h v79 v93 v123 v154),
    h.ban 0 1 v123 (by decide),
    h.ban 1 16 v93 (by decide),
    h.ban 0 1 v123 (by decide),
    True.intro⟩

private theorem node137 (h : Rules p [1,0,0,0,0,0,1])
    (v77 : p (3,11) ≠ 0) (v123 : p (5,13) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 0 15 (by decide) ⟨
    (fun q => h.limit 0 [15,0] (by decide) ⟨q,v154,True.intro⟩),
    h.ban 3 1 v123 (by decide),
    (fun v93 => node136 h v93 v123 v154),
    h.ban 0 0 v154 (by decide),
    h.ban 1 15 v77 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 1 v123 (by decide),
    True.intro⟩

private theorem node138 (h : Rules p [1,0,0,0,0,0,1])
    (v41 : p (1,19) ≠ 0) (v99 : p (4,11) ≠ 0) (v115 : p (5,5) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 0 7 (by decide) ⟨
    (fun q => h.limit 0 [7,0] (by decide) ⟨q,v154,True.intro⟩),
    h.ban 3 15 v115 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 1 15 v115 (by decide),
    h.ban 3 7 v41 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 14 v99 (by decide),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node139 (h : Rules p [1,0,0,0,0,0,1])
    (v99 : p (4,11) ≠ 0) (v115 : p (5,5) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 2 7 (by decide) ⟨
    (fun q => h.limit 2 [7] (by decide) ⟨q,True.intro⟩),
    (fun v41 => node138 h v41 v99 v115 v154),
    h.ban 0 21 v99 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node140 (h : Rules p [1,0,0,0,0,0,1])
    (v13 : p (0,13) ≠ 0) (v115 : p (5,5) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 3 0 (by decide) ⟨
    (fun q => h.limit 3 [0] (by decide) ⟨q,True.intro⟩),
    h.ban 4 1 v13 (by decide),
    h.ban 4 1 v13 (by decide),
    h.ban 1 15 v115 (by decide),
    (fun v99 => node139 h v99 v115 v154),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node141 (h : Rules p [1,0,0,0,0,0,1])
    (v13 : p (0,13) ≠ 0) (v123 : p (5,13) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 2 0 (by decide) ⟨
    (fun q => h.limit 2 [0] (by decide) ⟨q,True.intro⟩),
    h.ban 4 1 v13 (by decide),
    (fun v77 => node137 h v77 v123 v154),
    h.ban 3 1 v123 (by decide),
    h.ban 0 0 v154 (by decide),
    (fun v115 => node140 h v13 v115 v154),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node142 (h : Rules p [1,0,0,0,0,0,1])
    (v123 : p (5,13) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 6 1 (by decide) ⟨
    (fun v287 => node131 h v123 v154 v287),
    (fun v13 => node141 h v13 v123 v154),
    h.ban 4 2 v123 (by decide),
    h.ban 3 1 v123 (by decide),
    h.ban 1 1 v123 (by decide),
    True.intro⟩

private theorem node143 (h : Rules p [1,0,0,0,0,0,1])
    (v154 : p (7,0) ≠ 0) : False :=
  h.cut 1 1 (by decide) ⟨
    (fun q => h.limit 1 [1] (by decide) ⟨q,True.intro⟩),
    (fun v57 => node127 h v57 v154),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    (fun v123 => node142 h v123 v154),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node144 (h : Rules p [1,0,1,1,0,1,0])
    (v8 : p (0,8) ≠ 0) (v93 : p (4,5) ≠ 0) : False :=
  h.cut 6 16 (by decide) ⟨
    (fun q => h.limit 6 [16] (by decide) ⟨q,True.intro⟩),
    h.ban 4 16 v93 (by decide),
    h.ban 6 17 v8 (by decide),
    h.ban 3 16 v93 (by decide),
    h.ban 1 16 v93 (by decide),
    True.intro⟩

private theorem node145 (h : Rules p [1,0,1,1,0,1,0])
    (v8 : p (0,8) ≠ 0) (v57 : p (2,13) ≠ 0) (v154 : p (7,0) ≠ 0) (v198 : p (9,0) ≠ 0) : False :=
  h.cut 0 15 (by decide) ⟨
    (fun q => h.limit 0 [15,0] (by decide) ⟨q,v154,True.intro⟩),
    h.ban 3 1 v57 (by decide),
    (fun v93 => node144 h v8 v93),
    h.ban 0 0 v154 (by decide),
    h.ban 2 0 v198 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 3 1 v57 (by decide),
    True.intro⟩

private theorem node146 (h : Rules p [1,0,1,1,0,1,0])
    (v57 : p (2,13) ≠ 0) (v118 : p (5,8) ≠ 0) (v154 : p (7,0) ≠ 0) (v198 : p (9,0) ≠ 0) : False :=
  h.cut 6 18 (by decide) ⟨
    (fun q => h.limit 6 [18] (by decide) ⟨q,True.intro⟩),
    (fun v8 => node145 h v8 v57 v154 v198),
    h.ban 4 19 v118 (by decide),
    h.ban 3 18 v118 (by decide),
    h.ban 1 18 v118 (by decide),
    True.intro⟩

private theorem node147 (h : Rules p [1,0,1,1,0,1,0])
    (v15 : p (0,15) ≠ 0) (v38 : p (1,16) ≠ 0) (v57 : p (2,13) ≠ 0) (v125 : p (5,15) ≠ 0) (v154 : p (7,0) ≠ 0) (v198 : p (9,0) ≠ 0) : False :=
  h.cut 2 3 (by decide) ⟨
    (fun q => h.limit 2 [3,0] (by decide) ⟨q,v198,True.intro⟩),
    h.ban 5 3 v15 (by decide),
    h.ban 5 3 v15 (by decide),
    h.ban 2 4 v38 (by decide),
    h.ban 3 4 v38 (by decide),
    (fun v118 => node146 h v57 v118 v154 v198),
    h.ban 0 3 v125 (by decide),
    True.intro⟩

private theorem node148 (h : Rules p [1,0,1,1,0,1,0])
    (v12 : p (0,12) ≠ 0) (v84 : p (3,18) ≠ 0) (v115 : p (5,5) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 0 14 (by decide) ⟨
    (fun q => h.limit 0 [14,0] (by decide) ⟨q,v154,True.intro⟩),
    h.ban 5 0 v12 (by decide),
    h.ban 1 15 v115 (by decide),
    h.ban 4 0 v12 (by decide),
    h.ban 1 15 v115 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 21 v84 (by decide),
    h.ban 0 21 v84 (by decide),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node149 (h : Rules p [1,0,1,1,0,1,0])
    (v12 : p (0,12) ≠ 0) (v15 : p (0,15) ≠ 0) (v38 : p (1,16) ≠ 0) (v57 : p (2,13) ≠ 0) (v84 : p (3,18) ≠ 0) (v125 : p (5,15) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 2 0 (by decide) ⟨
    (fun v198 => node147 h v15 v38 v57 v125 v154 v198),
    h.ban 4 1 v57 (by decide),
    h.ban 5 0 v12 (by decide),
    h.ban 3 1 v57 (by decide),
    h.ban 0 0 v154 (by decide),
    (fun v115 => node148 h v12 v84 v115 v154),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node150 (h : Rules p [1,0,1,1,0,1,0])
    (v12 : p (0,12) ≠ 0) (v15 : p (0,15) ≠ 0) (v38 : p (1,16) ≠ 0) (v57 : p (2,13) ≠ 0) (v84 : p (3,18) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 4 4 (by decide) ⟨
    (fun q => h.limit 4 [4] (by decide) ⟨q,True.intro⟩),
    h.ban 6 3 v15 (by decide),
    h.ban 5 3 v15 (by decide),
    h.ban 4 3 v15 (by decide),
    h.ban 3 4 v38 (by decide),
    h.ban 3 4 v38 (by decide),
    (fun v125 => node149 h v12 v15 v38 v57 v84 v125 v154),
    True.intro⟩

private theorem node151 (h : Rules p [1,0,1,1,0,1,0])
    (v20 : p (0,20) ≠ 0) (v84 : p (3,18) ≠ 0) (v93 : p (4,5) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 1 8 (by decide) ⟨
    (fun q => h.limit 1 [8] (by decide) ⟨q,True.intro⟩),
    h.ban 4 8 v20 (by decide),
    h.ban 2 15 v93 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 3 7 v84 (by decide),
    h.ban 0 8 v93 (by decide),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node152 (h : Rules p [1,0,1,1,0,1,0])
    (v20 : p (0,20) ≠ 0) (v57 : p (2,13) ≠ 0) (v84 : p (3,18) ≠ 0) (v154 : p (7,0) ≠ 0) (v198 : p (9,0) ≠ 0) : False :=
  h.cut 0 15 (by decide) ⟨
    (fun q => h.limit 0 [15,0] (by decide) ⟨q,v154,True.intro⟩),
    h.ban 3 1 v57 (by decide),
    (fun v93 => node151 h v20 v84 v93 v154),
    h.ban 0 0 v154 (by decide),
    h.ban 2 0 v198 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 3 1 v57 (by decide),
    True.intro⟩

private theorem node153 (h : Rules p [1,0,1,1,0,1,0])
    (v12 : p (0,12) ≠ 0) (v84 : p (3,18) ≠ 0) (v115 : p (5,5) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 0 14 (by decide) ⟨
    (fun q => h.limit 0 [14,0] (by decide) ⟨q,v154,True.intro⟩),
    h.ban 5 0 v12 (by decide),
    h.ban 1 15 v115 (by decide),
    h.ban 4 0 v12 (by decide),
    h.ban 1 15 v115 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 21 v84 (by decide),
    h.ban 0 21 v84 (by decide),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node154 (h : Rules p [1,0,1,1,0,1,0])
    (v12 : p (0,12) ≠ 0) (v20 : p (0,20) ≠ 0) (v57 : p (2,13) ≠ 0) (v84 : p (3,18) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 2 0 (by decide) ⟨
    (fun v198 => node152 h v20 v57 v84 v154 v198),
    h.ban 4 1 v57 (by decide),
    h.ban 5 0 v12 (by decide),
    h.ban 3 1 v57 (by decide),
    h.ban 0 0 v154 (by decide),
    (fun v115 => node153 h v12 v84 v115 v154),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node155 (h : Rules p [1,0,1,1,0,1,0])
    (v12 : p (0,12) ≠ 0) (v57 : p (2,13) ≠ 0) (v84 : p (3,18) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 6 7 (by decide) ⟨
    (fun q => h.limit 6 [7] (by decide) ⟨q,True.intro⟩),
    h.ban 5 7 v84 (by decide),
    (fun v20 => node154 h v12 v20 v57 v84 v154),
    h.ban 2 7 v84 (by decide),
    h.ban 3 7 v84 (by decide),
    True.intro⟩

private theorem node156 (h : Rules p [1,0,1,1,0,1,0])
    (v12 : p (0,12) ≠ 0) (v57 : p (2,13) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 1 0 (by decide) ⟨
    (fun q => h.limit 1 [0] (by decide) ⟨q,True.intro⟩),
    h.ban 4 1 v57 (by decide),
    (fun v84 => node155 h v12 v57 v84 v154),
    h.ban 4 0 v12 (by decide),
    h.ban 4 0 v12 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node157 (h : Rules p [1,0,1,1,0,1,0])
    (v57 : p (2,13) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 6 0 (by decide) ⟨
    (fun q => h.limit 6 [0] (by decide) ⟨q,True.intro⟩),
    (fun v12 => node156 h v12 v57 v154),
    h.ban 4 1 v57 (by decide),
    h.ban 4 1 v57 (by decide),
    h.ban 4 1 v57 (by decide),
    True.intro⟩

private theorem node158 (h : Rules p [1,0,1,1,0,1,0])
    (v93 : p (4,5) ≠ 0) (v123 : p (5,13) ≠ 0) (v131 : p (5,21) ≠ 0) (v154 : p (7,0) ≠ 0) (v199 : p (9,1) ≠ 0) (v266 : p (12,2) ≠ 0) : False :=
  h.cut 0 16 (by decide) ⟨
    (fun q => h.limit 0 [16,0] (by decide) ⟨q,v154,True.intro⟩),
    h.ban 5 2 v266 (by decide),
    h.ban 3 16 v93 (by decide),
    h.ban 0 1 v123 (by decide),
    h.ban 2 1 v199 (by decide),
    h.ban 0 1 v123 (by decide),
    h.ban 0 1 v123 (by decide),
    h.ban 0 1 v123 (by decide),
    h.ban 0 9 v131 (by decide),
    True.intro⟩

private theorem node159 (h : Rules p [1,0,1,1,0,1,0])
    (v7 : p (0,7) ≠ 0) (v93 : p (4,5) ≠ 0) (v123 : p (5,13) ≠ 0) (v154 : p (7,0) ≠ 0) (v199 : p (9,1) ≠ 0) (v266 : p (12,2) ≠ 0) : False :=
  h.cut 2 16 (by decide) ⟨
    (fun q => h.limit 2 [16,1] (by decide) ⟨q,v199,True.intro⟩),
    h.ban 3 16 v93 (by decide),
    h.ban 0 8 v93 (by decide),
    h.ban 5 17 v7 (by decide),
    h.ban 3 16 v93 (by decide),
    (fun v131 => node158 h v93 v123 v131 v154 v199 v266),
    h.ban 0 1 v123 (by decide),
    True.intro⟩

private theorem node160 (h : Rules p [1,0,1,1,0,1,0])
    (v93 : p (4,5) ≠ 0) (v123 : p (5,13) ≠ 0) (v154 : p (7,0) ≠ 0) (v199 : p (9,1) ≠ 0) (v266 : p (12,2) ≠ 0) : False :=
  h.cut 6 16 (by decide) ⟨
    (fun q => h.limit 6 [16] (by decide) ⟨q,True.intro⟩),
    h.ban 4 16 v93 (by decide),
    (fun v7 => node159 h v7 v93 v123 v154 v199 v266),
    h.ban 3 16 v93 (by decide),
    h.ban 1 16 v93 (by decide),
    True.intro⟩

private theorem node161 (h : Rules p [1,0,1,1,0,1,0])
    (v77 : p (3,11) ≠ 0) (v123 : p (5,13) ≠ 0) (v154 : p (7,0) ≠ 0) (v199 : p (9,1) ≠ 0) (v266 : p (12,2) ≠ 0) : False :=
  h.cut 0 15 (by decide) ⟨
    (fun q => h.limit 0 [15,0] (by decide) ⟨q,v154,True.intro⟩),
    h.ban 3 1 v123 (by decide),
    (fun v93 => node160 h v93 v123 v154 v199 v266),
    h.ban 0 0 v154 (by decide),
    h.ban 1 15 v77 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 1 v123 (by decide),
    True.intro⟩

private theorem node162 (h : Rules p [1,0,1,1,0,1,0])
    (v1 : p (0,1) ≠ 0) (v7 : p (0,7) ≠ 0) (v52 : p (2,8) ≠ 0) (v145 : p (6,13) ≠ 0) (v199 : p (9,1) ≠ 0) : False :=
  h.cut 2 17 (by decide) ⟨
    (fun q => h.limit 2 [17,1] (by decide) ⟨q,v199,True.intro⟩),
    h.ban 5 17 v7 (by decide),
    h.ban 5 17 v7 (by decide),
    h.ban 3 18 v52 (by decide),
    h.ban 0 17 v145 (by decide),
    h.ban 4 11 v1 (by decide),
    h.ban 0 2 v145 (by decide),
    True.intro⟩

private theorem node163 (h : Rules p [1,0,1,1,0,1,0])
    (v7 : p (0,7) ≠ 0) (v43 : p (1,21) ≠ 0) (v52 : p (2,8) ≠ 0) (v125 : p (5,15) ≠ 0) (v145 : p (6,13) ≠ 0) (v199 : p (9,1) ≠ 0) : False :=
  h.cut 6 10 (by decide) ⟨
    (fun q => h.limit 6 [10] (by decide) ⟨q,True.intro⟩),
    h.ban 4 10 v43 (by decide),
    (fun v1 => node162 h v1 v7 v52 v145 v199),
    h.ban 2 10 v125 (by decide),
    h.ban 4 10 v43 (by decide),
    True.intro⟩

private theorem node164 (h : Rules p [1,0,1,1,0,1,0])
    (v7 : p (0,7) ≠ 0) (v52 : p (2,8) ≠ 0) (v123 : p (5,13) ≠ 0) (v125 : p (5,15) ≠ 0) (v145 : p (6,13) ≠ 0) (v199 : p (9,1) ≠ 0) : False :=
  h.cut 2 9 (by decide) ⟨
    (fun q => h.limit 2 [9,1] (by decide) ⟨q,v199,True.intro⟩),
    (fun v43 => node163 h v7 v43 v52 v125 v145 v199),
    h.ban 0 1 v123 (by decide),
    h.ban 0 2 v145 (by decide),
    h.ban 0 2 v145 (by decide),
    h.ban 1 2 v123 (by decide),
    h.ban 0 1 v123 (by decide),
    True.intro⟩

private theorem node165 (h : Rules p [1,0,1,1,0,1,0])
    (v7 : p (0,7) ≠ 0) (v15 : p (0,15) ≠ 0) (v52 : p (2,8) ≠ 0) (v123 : p (5,13) ≠ 0) (v145 : p (6,13) ≠ 0) (v199 : p (9,1) ≠ 0) : False :=
  h.cut 1 3 (by decide) ⟨
    (fun q => h.limit 1 [3] (by decide) ⟨q,True.intro⟩),
    h.ban 4 3 v15 (by decide),
    h.ban 0 2 v145 (by decide),
    h.ban 4 3 v15 (by decide),
    h.ban 1 2 v123 (by decide),
    (fun v125 => node164 h v7 v52 v123 v125 v145 v199),
    h.ban 0 2 v145 (by decide),
    True.intro⟩

private theorem node166 (h : Rules p [1,0,1,1,0,1,0])
    (v7 : p (0,7) ≠ 0) (v15 : p (0,15) ≠ 0) (v123 : p (5,13) ≠ 0) (v145 : p (6,13) ≠ 0) (v199 : p (9,1) ≠ 0) : False :=
  h.cut 4 18 (by decide) ⟨
    (fun q => h.limit 4 [18] (by decide) ⟨q,True.intro⟩),
    h.ban 6 17 v7 (by decide),
    h.ban 5 17 v7 (by decide),
    h.ban 4 17 v7 (by decide),
    (fun v52 => node165 h v7 v15 v52 v123 v145 v199),
    h.ban 0 17 v145 (by decide),
    h.ban 0 17 v145 (by decide),
    True.intro⟩

private theorem node167 (h : Rules p [1,0,1,1,0,1,0])
    (v7 : p (0,7) ≠ 0) (v15 : p (0,15) ≠ 0) (v123 : p (5,13) ≠ 0) (v154 : p (7,0) ≠ 0) (v199 : p (9,1) ≠ 0) (v266 : p (12,2) ≠ 0) : False :=
  h.cut 0 16 (by decide) ⟨
    (fun q => h.limit 0 [16,0] (by decide) ⟨q,v154,True.intro⟩),
    h.ban 5 2 v266 (by decide),
    h.ban 4 17 v7 (by decide),
    h.ban 0 1 v123 (by decide),
    h.ban 2 1 v199 (by decide),
    h.ban 0 1 v123 (by decide),
    h.ban 0 1 v123 (by decide),
    h.ban 0 1 v123 (by decide),
    (fun v145 => node166 h v7 v15 v123 v145 v199),
    True.intro⟩

private theorem node168 (h : Rules p [1,0,1,1,0,1,0])
    (v1 : p (0,1) ≠ 0) (v8 : p (0,8) ≠ 0) (v28 : p (1,6) ≠ 0) (v145 : p (6,13) ≠ 0) (v199 : p (9,1) ≠ 0) : False :=
  h.cut 2 17 (by decide) ⟨
    (fun q => h.limit 2 [17,1] (by decide) ⟨q,v199,True.intro⟩),
    h.ban 5 17 v28 (by decide),
    h.ban 2 16 v28 (by decide),
    h.ban 5 18 v8 (by decide),
    h.ban 4 18 v8 (by decide),
    h.ban 4 11 v1 (by decide),
    h.ban 0 2 v145 (by decide),
    True.intro⟩

private theorem node169 (h : Rules p [1,0,1,1,0,1,0])
    (v8 : p (0,8) ≠ 0) (v28 : p (1,6) ≠ 0) (v43 : p (1,21) ≠ 0) (v125 : p (5,15) ≠ 0) (v145 : p (6,13) ≠ 0) (v199 : p (9,1) ≠ 0) : False :=
  h.cut 6 10 (by decide) ⟨
    (fun q => h.limit 6 [10] (by decide) ⟨q,True.intro⟩),
    h.ban 4 10 v43 (by decide),
    (fun v1 => node168 h v1 v8 v28 v145 v199),
    h.ban 2 10 v125 (by decide),
    h.ban 4 10 v43 (by decide),
    True.intro⟩

private theorem node170 (h : Rules p [1,0,1,1,0,1,0])
    (v8 : p (0,8) ≠ 0) (v28 : p (1,6) ≠ 0) (v123 : p (5,13) ≠ 0) (v125 : p (5,15) ≠ 0) (v145 : p (6,13) ≠ 0) (v199 : p (9,1) ≠ 0) : False :=
  h.cut 2 9 (by decide) ⟨
    (fun q => h.limit 2 [9,1] (by decide) ⟨q,v199,True.intro⟩),
    (fun v43 => node169 h v8 v28 v43 v125 v145 v199),
    h.ban 0 1 v123 (by decide),
    h.ban 0 2 v145 (by decide),
    h.ban 0 2 v145 (by decide),
    h.ban 1 2 v123 (by decide),
    h.ban 0 1 v123 (by decide),
    True.intro⟩

private theorem node171 (h : Rules p [1,0,1,1,0,1,0])
    (v8 : p (0,8) ≠ 0) (v15 : p (0,15) ≠ 0) (v28 : p (1,6) ≠ 0) (v123 : p (5,13) ≠ 0) (v145 : p (6,13) ≠ 0) (v199 : p (9,1) ≠ 0) : False :=
  h.cut 1 3 (by decide) ⟨
    (fun q => h.limit 1 [3] (by decide) ⟨q,True.intro⟩),
    h.ban 4 3 v15 (by decide),
    h.ban 0 2 v145 (by decide),
    h.ban 4 3 v15 (by decide),
    h.ban 1 2 v123 (by decide),
    (fun v125 => node170 h v8 v28 v123 v125 v145 v199),
    h.ban 0 2 v145 (by decide),
    True.intro⟩

private theorem node172 (h : Rules p [1,0,1,1,0,1,0])
    (v8 : p (0,8) ≠ 0) (v15 : p (0,15) ≠ 0) (v28 : p (1,6) ≠ 0) (v123 : p (5,13) ≠ 0) (v199 : p (9,1) ≠ 0) (v266 : p (12,2) ≠ 0) : False :=
  h.cut 2 2 (by decide) ⟨
    (fun q => h.limit 2 [2,1] (by decide) ⟨q,v199,True.intro⟩),
    h.ban 4 3 v15 (by decide),
    h.ban 5 2 v266 (by decide),
    h.ban 5 3 v15 (by decide),
    h.ban 4 3 v15 (by decide),
    h.ban 4 18 v8 (by decide),
    (fun v145 => node171 h v8 v15 v28 v123 v145 v199),
    True.intro⟩

private theorem node173 (h : Rules p [1,0,1,1,0,1,0])
    (v15 : p (0,15) ≠ 0) (v28 : p (1,6) ≠ 0) (v123 : p (5,13) ≠ 0) (v199 : p (9,1) ≠ 0) (v266 : p (12,2) ≠ 0) : False :=
  h.cut 6 17 (by decide) ⟨
    (fun q => h.limit 6 [17] (by decide) ⟨q,True.intro⟩),
    h.ban 4 17 v28 (by decide),
    (fun v8 => node172 h v8 v15 v28 v123 v199 v266),
    h.ban 5 17 v28 (by decide),
    h.ban 4 17 v28 (by decide),
    True.intro⟩

private theorem node174 (h : Rules p [1,0,1,1,0,1,0])
    (v15 : p (0,15) ≠ 0) (v115 : p (5,5) ≠ 0) (v123 : p (5,13) ≠ 0) (v154 : p (7,0) ≠ 0) (v199 : p (9,1) ≠ 0) (v266 : p (12,2) ≠ 0) : False :=
  h.cut 6 16 (by decide) ⟨
    (fun q => h.limit 6 [16] (by decide) ⟨q,True.intro⟩),
    h.ban 4 16 v115 (by decide),
    (fun v7 => node167 h v7 v15 v123 v154 v199 v266),
    (fun v28 => node173 h v15 v28 v123 v199 v266),
    h.ban 1 16 v115 (by decide),
    True.intro⟩

private theorem node175 (h : Rules p [1,0,1,1,0,1,0])
    (v13 : p (0,13) ≠ 0) (v15 : p (0,15) ≠ 0) (v123 : p (5,13) ≠ 0) (v154 : p (7,0) ≠ 0) (v199 : p (9,1) ≠ 0) (v266 : p (12,2) ≠ 0) : False :=
  h.cut 2 0 (by decide) ⟨
    (fun q => h.limit 2 [0,1] (by decide) ⟨q,v199,True.intro⟩),
    h.ban 4 1 v13 (by decide),
    (fun v77 => node161 h v77 v123 v154 v199 v266),
    h.ban 3 1 v123 (by decide),
    h.ban 0 0 v154 (by decide),
    (fun v115 => node174 h v15 v115 v123 v154 v199 v266),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node176 (h : Rules p [1,0,1,1,0,1,0])
    (v116 : p (5,6) ≠ 0) (v123 : p (5,13) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 0 15 (by decide) ⟨
    (fun q => h.limit 0 [15,0] (by decide) ⟨q,v154,True.intro⟩),
    h.ban 3 1 v123 (by decide),
    h.ban 1 16 v116 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 1 16 v116 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 1 v123 (by decide),
    True.intro⟩

private theorem node177 (h : Rules p [1,0,1,1,0,1,0])
    (v13 : p (0,13) ≠ 0) (v15 : p (0,15) ≠ 0) (v123 : p (5,13) ≠ 0) (v154 : p (7,0) ≠ 0) (v266 : p (12,2) ≠ 0) : False :=
  h.cut 2 1 (by decide) ⟨
    (fun v199 => node175 h v13 v15 v123 v154 v199 v266),
    h.ban 3 1 v123 (by decide),
    h.ban 3 1 v123 (by decide),
    h.ban 5 2 v266 (by decide),
    h.ban 0 1 v123 (by decide),
    (fun v116 => node176 h v116 v123 v154),
    h.ban 0 1 v123 (by decide),
    True.intro⟩

private theorem node178 (h : Rules p [1,0,1,1,0,1,0])
    (v7 : p (0,7) ≠ 0) (v79 : p (3,13) ≠ 0) (v93 : p (4,5) ≠ 0) (v131 : p (5,21) ≠ 0) (v228 : p (10,8) ≠ 0) : False :=
  h.cut 3 17 (by decide) ⟨
    (fun q => h.limit 3 [17,8] (by decide) ⟨q,v228,True.intro⟩),
    h.ban 5 17 v7 (by decide),
    h.ban 1 17 v79 (by decide),
    h.ban 5 17 v7 (by decide),
    h.ban 0 16 v79 (by decide),
    (fun v95 => h.tri 7 v95 v93 v79 v131 v7),
    h.ban 1 17 v79 (by decide),
    h.ban 0 9 v131 (by decide),
    h.ban 0 16 v79 (by decide),
    True.intro⟩

private theorem node179 (h : Rules p [1,0,1,1,0,1,0])
    (v7 : p (0,7) ≠ 0) (v79 : p (3,13) ≠ 0) (v93 : p (4,5) ≠ 0) (v123 : p (5,13) ≠ 0) (v129 : p (5,19) ≠ 0) (v131 : p (5,21) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 3 8 (by decide) ⟨
    (fun v228 => node178 h v7 v79 v93 v131 v228),
    h.ban 2 8 v123 (by decide),
    h.ban 1 8 v129 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 1 v123 (by decide),
    h.ban 0 8 v93 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node180 (h : Rules p [1,0,1,1,0,1,0])
    (v7 : p (0,7) ≠ 0) (v79 : p (3,13) ≠ 0) (v93 : p (4,5) ≠ 0) (v123 : p (5,13) ≠ 0) (v129 : p (5,19) ≠ 0) (v154 : p (7,0) ≠ 0) (v205 : p (9,7) ≠ 0) : False :=
  h.cut 2 16 (by decide) ⟨
    (fun q => h.limit 2 [16,7] (by decide) ⟨q,v205,True.intro⟩),
    h.ban 3 16 v93 (by decide),
    h.ban 0 8 v93 (by decide),
    h.ban 5 17 v7 (by decide),
    h.ban 0 16 v79 (by decide),
    (fun v131 => node179 h v7 v79 v93 v123 v129 v131 v154),
    h.ban 0 1 v123 (by decide),
    True.intro⟩

private theorem node181 (h : Rules p [1,0,1,1,0,1,0])
    (v7 : p (0,7) ≠ 0) (v79 : p (3,13) ≠ 0) (v93 : p (4,5) ≠ 0) (v123 : p (5,13) ≠ 0) (v129 : p (5,19) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 2 7 (by decide) ⟨
    (fun v205 => node180 h v7 v79 v93 v123 v129 v154 v205),
    h.ban 3 7 v129 (by decide),
    h.ban 3 7 v129 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node182 (h : Rules p [1,0,1,1,0,1,0])
    (v7 : p (0,7) ≠ 0) (v77 : p (3,11) ≠ 0) (v79 : p (3,13) ≠ 0) (v93 : p (4,5) ≠ 0) (v123 : p (5,13) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 0 7 (by decide) ⟨
    (fun q => h.limit 0 [7,0] (by decide) ⟨q,v154,True.intro⟩),
    h.ban 2 15 v93 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 3 15 v93 (by decide),
    (fun v129 => node181 h v7 v79 v93 v123 v129 v154),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 14 v77 (by decide),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node183 (h : Rules p [1,0,1,1,0,1,0])
    (v5 : p (0,5) ≠ 0) (v7 : p (0,7) ≠ 0) (v79 : p (3,13) ≠ 0) (v93 : p (4,5) ≠ 0) (v123 : p (5,13) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 1 15 (by decide) ⟨
    (fun q => h.limit 1 [15] (by decide) ⟨q,True.intro⟩),
    h.ban 3 15 v93 (by decide),
    (fun v77 => node182 h v7 v77 v79 v93 v123 v154),
    h.ban 3 15 v93 (by decide),
    h.ban 4 15 v5 (by decide),
    h.ban 0 15 v93 (by decide),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node184 (h : Rules p [1,0,1,1,0,1,0])
    (v7 : p (0,7) ≠ 0) (v79 : p (3,13) ≠ 0) (v93 : p (4,5) ≠ 0) (v123 : p (5,13) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 6 15 (by decide) ⟨
    (fun q => h.limit 6 [15] (by decide) ⟨q,True.intro⟩),
    (fun v5 => node183 h v5 v7 v79 v93 v123 v154),
    h.ban 4 16 v93 (by decide),
    h.ban 2 15 v93 (by decide),
    h.ban 3 15 v93 (by decide),
    True.intro⟩

private theorem node185 (h : Rules p [1,0,1,1,0,1,0])
    (v79 : p (3,13) ≠ 0) (v93 : p (4,5) ≠ 0) (v123 : p (5,13) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 6 16 (by decide) ⟨
    (fun q => h.limit 6 [16] (by decide) ⟨q,True.intro⟩),
    h.ban 4 16 v93 (by decide),
    (fun v7 => node184 h v7 v79 v93 v123 v154),
    h.ban 3 16 v93 (by decide),
    h.ban 1 16 v93 (by decide),
    True.intro⟩

private theorem node186 (h : Rules p [1,0,1,1,0,1,0])
    (v33 : p (1,11) ≠ 0) (v84 : p (3,18) ≠ 0) (v115 : p (5,5) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 0 14 (by decide) ⟨
    (fun q => h.limit 0 [14,0] (by decide) ⟨q,v154,True.intro⟩),
    h.ban 1 15 v115 (by decide),
    h.ban 1 15 v115 (by decide),
    h.ban 2 21 v33 (by decide),
    h.ban 1 15 v115 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 21 v84 (by decide),
    h.ban 2 21 v33 (by decide),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node187 (h : Rules p [1,0,1,1,0,1,0])
    (v13 : p (0,13) ≠ 0) (v33 : p (1,11) ≠ 0) (v115 : p (5,5) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 1 0 (by decide) ⟨
    (fun q => h.limit 1 [0] (by decide) ⟨q,True.intro⟩),
    h.ban 4 1 v13 (by decide),
    (fun v84 => node186 h v33 v84 v115 v154),
    h.ban 2 21 v33 (by decide),
    h.ban 3 21 v33 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node188 (h : Rules p [1,0,1,1,0,1,0])
    (v55 : p (2,11) ≠ 0) (v84 : p (3,18) ≠ 0) (v115 : p (5,5) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 0 14 (by decide) ⟨
    (fun q => h.limit 0 [14,0] (by decide) ⟨q,v154,True.intro⟩),
    h.ban 1 15 v115 (by decide),
    h.ban 1 15 v115 (by decide),
    h.ban 3 21 v55 (by decide),
    h.ban 1 15 v115 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 21 v84 (by decide),
    h.ban 3 21 v55 (by decide),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node189 (h : Rules p [1,0,1,1,0,1,0])
    (v13 : p (0,13) ≠ 0) (v55 : p (2,11) ≠ 0) (v115 : p (5,5) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 1 0 (by decide) ⟨
    (fun q => h.limit 1 [0] (by decide) ⟨q,True.intro⟩),
    h.ban 4 1 v13 (by decide),
    (fun v84 => node188 h v55 v84 v115 v154),
    h.ban 3 21 v55 (by decide),
    h.ban 1 21 v55 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node190 (h : Rules p [1,0,1,1,0,1,0])
    (v10 : p (0,10) ≠ 0) (v13 : p (0,13) ≠ 0) (v115 : p (5,5) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 6 21 (by decide) ⟨
    (fun q => h.limit 6 [21] (by decide) ⟨q,True.intro⟩),
    h.ban 6 20 v10 (by decide),
    h.ban 6 0 v13 (by decide),
    (fun v33 => node187 h v13 v33 v115 v154),
    (fun v55 => node189 h v13 v55 v115 v154),
    True.intro⟩

private theorem node191 (h : Rules p [1,0,1,1,0,1,0])
    (v115 : p (5,5) ≠ 0) (v121 : p (5,11) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 0 14 (by decide) ⟨
    (fun q => h.limit 0 [14,0] (by decide) ⟨q,v154,True.intro⟩),
    h.ban 1 15 v115 (by decide),
    h.ban 1 15 v115 (by decide),
    h.ban 0 21 v121 (by decide),
    h.ban 1 15 v115 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 21 v121 (by decide),
    h.ban 0 21 v121 (by decide),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node192 (h : Rules p [1,0,1,1,0,1,0])
    (v11 : p (0,11) ≠ 0) (v115 : p (5,5) ≠ 0) (v148 : p (6,16) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 1 21 (by decide) ⟨
    (fun q => h.limit 1 [21] (by decide) ⟨q,True.intro⟩),
    h.ban 4 21 v11 (by decide),
    h.ban 0 20 v148 (by decide),
    h.ban 4 21 v11 (by decide),
    h.ban 4 21 v11 (by decide),
    (fun v121 => node191 h v115 v121 v154),
    h.ban 0 20 v148 (by decide),
    True.intro⟩

private theorem node193 (h : Rules p [1,0,1,1,0,1,0])
    (v11 : p (0,11) ≠ 0) (v31 : p (1,9) ≠ 0) (v81 : p (3,15) ≠ 0) (v115 : p (5,5) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 1 20 (by decide) ⟨
    (fun q => h.limit 1 [20] (by decide) ⟨q,True.intro⟩),
    h.ban 4 20 v31 (by decide),
    h.ban 2 4 v81 (by decide),
    h.ban 2 19 v31 (by decide),
    h.ban 3 19 v31 (by decide),
    h.ban 4 21 v11 (by decide),
    (fun v148 => node192 h v11 v115 v148 v154),
    True.intro⟩

private theorem node194 (h : Rules p [1,0,1,1,0,1,0])
    (v11 : p (0,11) ≠ 0) (v31 : p (1,9) ≠ 0) (v52 : p (2,8) ≠ 0) (v115 : p (5,5) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 1 19 (by decide) ⟨
    (fun q => h.limit 1 [19] (by decide) ⟨q,True.intro⟩),
    h.ban 4 19 v52 (by decide),
    (fun v81 => node193 h v11 v31 v81 v115 v154),
    h.ban 3 18 v52 (by decide),
    h.ban 1 18 v52 (by decide),
    h.ban 3 19 v31 (by decide),
    h.ban 3 19 v31 (by decide),
    True.intro⟩

private theorem node195 (h : Rules p [1,0,1,1,0,1,0])
    (v31 : p (1,9) ≠ 0) (v52 : p (2,8) ≠ 0) (v115 : p (5,5) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 6 20 (by decide) ⟨
    (fun q => h.limit 6 [20] (by decide) ⟨q,True.intro⟩),
    h.ban 4 20 v31 (by decide),
    (fun v11 => node194 h v11 v31 v52 v115 v154),
    h.ban 5 20 v31 (by decide),
    h.ban 4 20 v31 (by decide),
    True.intro⟩

private theorem node196 (h : Rules p [1,0,1,1,0,1,0])
    (v13 : p (0,13) ≠ 0) (v52 : p (2,8) ≠ 0) (v115 : p (5,5) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 6 19 (by decide) ⟨
    (fun q => h.limit 6 [19] (by decide) ⟨q,True.intro⟩),
    h.ban 4 19 v52 (by decide),
    (fun v10 => node190 h v10 v13 v115 v154),
    (fun v31 => node195 h v31 v52 v115 v154),
    h.ban 4 19 v52 (by decide),
    True.intro⟩

private theorem node197 (h : Rules p [1,0,1,1,0,1,0])
    (v115 : p (5,5) ≠ 0) (v123 : p (5,13) ≠ 0) (v131 : p (5,21) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 0 8 (by decide) ⟨
    (fun q => h.limit 0 [8,0] (by decide) ⟨q,v154,True.intro⟩),
    h.ban 1 9 v131 (by decide),
    h.ban 0 1 v123 (by decide),
    h.ban 0 15 v115 (by decide),
    h.ban 1 9 v131 (by decide),
    h.ban 0 1 v123 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 1 v123 (by decide),
    True.intro⟩

private theorem node198 (h : Rules p [1,0,1,1,0,1,0])
    (v7 : p (0,7) ≠ 0) (v87 : p (3,21) ≠ 0) (v95 : p (4,7) ≠ 0) (v115 : p (5,5) ≠ 0) (v123 : p (5,13) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 1 10 (by decide) ⟨
    (fun q => h.limit 1 [10] (by decide) ⟨q,True.intro⟩),
    h.ban 3 10 v87 (by decide),
    h.ban 5 17 v7 (by decide),
    h.ban 0 2 v87 (by decide),
    (fun v131 => node197 h v115 v123 v131 v154),
    h.ban 0 10 v95 (by decide),
    h.ban 0 10 v95 (by decide),
    True.intro⟩

private theorem node199 (h : Rules p [1,0,1,1,0,1,0])
    (v13 : p (0,13) ≠ 0) (v115 : p (5,5) ≠ 0) (v121 : p (5,11) ≠ 0) (v272 : p (12,8) ≠ 0) : False :=
  h.cut 5 0 (by decide) ⟨
    (fun q => h.limit 5 [0,8] (by decide) ⟨q,v272,True.intro⟩),
    h.ban 6 0 v13 (by decide),
    h.ban 3 21 v121 (by decide),
    h.ban 4 1 v13 (by decide),
    h.ban 4 1 v13 (by decide),
    h.ban 1 15 v115 (by decide),
    h.ban 0 21 v121 (by decide),
    True.intro⟩

private theorem node200 (h : Rules p [1,0,1,1,0,1,0])
    (v13 : p (0,13) ≠ 0) (v19 : p (0,19) ≠ 0) (v105 : p (4,17) ≠ 0) (v115 : p (5,5) ≠ 0) (v129 : p (5,19) ≠ 0) (v205 : p (9,7) ≠ 0) (v272 : p (12,8) ≠ 0) : False :=
  h.cut 2 6 (by decide) ⟨
    (fun q => h.limit 2 [6,7] (by decide) ⟨q,v205,True.intro⟩),
    h.ban 4 7 v19 (by decide),
    h.ban 0 20 v105 (by decide),
    h.ban 3 7 v129 (by decide),
    h.ban 1 7 v129 (by decide),
    (fun v121 => node199 h v13 v115 v121 v272),
    h.ban 0 20 v105 (by decide),
    True.intro⟩

private theorem node201 (h : Rules p [1,0,1,1,0,1,0])
    (v13 : p (0,13) ≠ 0) (v17 : p (0,17) ≠ 0) (v19 : p (0,19) ≠ 0) (v67 : p (3,1) ≠ 0) (v115 : p (5,5) ≠ 0) (v129 : p (5,19) ≠ 0) (v205 : p (9,7) ≠ 0) (v272 : p (12,8) ≠ 0) : False :=
  h.cut 4 6 (by decide) ⟨
    (fun q => h.limit 4 [6] (by decide) ⟨q,True.intro⟩),
    h.ban 6 6 v19 (by decide),
    h.ban 5 5 v17 (by decide),
    h.ban 4 5 v17 (by decide),
    h.ban 4 7 v19 (by decide),
    (fun v105 => node200 h v13 v19 v105 v115 v129 v205 v272),
    h.ban 1 5 v67 (by decide),
    True.intro⟩

private theorem node202 (h : Rules p [1,0,1,1,0,1,0])
    (v1 : p (0,1) ≠ 0) (v13 : p (0,13) ≠ 0) (v17 : p (0,17) ≠ 0) (v19 : p (0,19) ≠ 0) (v111 : p (5,1) ≠ 0) (v115 : p (5,5) ≠ 0) (v125 : p (5,15) ≠ 0) (v129 : p (5,19) ≠ 0) (v205 : p (9,7) ≠ 0) (v272 : p (12,8) ≠ 0) : False :=
  h.cut 2 11 (by decide) ⟨
    (fun q => h.limit 2 [11,7] (by decide) ⟨q,v205,True.intro⟩),
    h.ban 5 11 v1 (by decide),
    h.ban 0 3 v125 (by decide),
    (fun v67 => node201 h v13 v17 v19 v67 v115 v129 v205 v272),
    h.ban 0 11 v111 (by decide),
    h.ban 1 4 v125 (by decide),
    h.ban 0 3 v125 (by decide),
    True.intro⟩

private theorem node203 (h : Rules p [1,0,1,1,0,1,0])
    (v1 : p (0,1) ≠ 0) (v13 : p (0,13) ≠ 0) (v15 : p (0,15) ≠ 0) (v19 : p (0,19) ≠ 0) (v81 : p (3,15) ≠ 0) (v111 : p (5,1) ≠ 0) (v115 : p (5,5) ≠ 0) (v125 : p (5,15) ≠ 0) (v129 : p (5,19) ≠ 0) (v205 : p (9,7) ≠ 0) (v272 : p (12,8) ≠ 0) : False :=
  h.cut 6 4 (by decide) ⟨
    (fun q => h.limit 6 [4] (by decide) ⟨q,True.intro⟩),
    h.ban 6 3 v15 (by decide),
    (fun v17 => node202 h v1 v13 v17 v19 v111 v115 v125 v129 v205 v272),
    h.ban 2 4 v81 (by decide),
    h.ban 1 4 v125 (by decide),
    True.intro⟩

private theorem node204 (h : Rules p [1,0,1,1,0,1,0])
    (v1 : p (0,1) ≠ 0) (v13 : p (0,13) ≠ 0) (v15 : p (0,15) ≠ 0) (v19 : p (0,19) ≠ 0) (v95 : p (4,7) ≠ 0) (v111 : p (5,1) ≠ 0) (v115 : p (5,5) ≠ 0) (v125 : p (5,15) ≠ 0) (v129 : p (5,19) ≠ 0) (v205 : p (9,7) ≠ 0) (v272 : p (12,8) ≠ 0) : False :=
  h.cut 2 3 (by decide) ⟨
    (fun q => h.limit 2 [3,7] (by decide) ⟨q,v205,True.intro⟩),
    h.ban 5 3 v15 (by decide),
    h.ban 5 3 v15 (by decide),
    (fun v81 => node203 h v1 v13 v15 v19 v81 v111 v115 v125 v129 v205 v272),
    h.ban 0 3 v125 (by decide),
    h.ban 1 18 v95 (by decide),
    h.ban 0 10 v95 (by decide),
    True.intro⟩

private theorem node205 (h : Rules p [1,0,1,1,0,1,0])
    (v1 : p (0,1) ≠ 0) (v13 : p (0,13) ≠ 0) (v15 : p (0,15) ≠ 0) (v19 : p (0,19) ≠ 0) (v21 : p (0,21) ≠ 0) (v95 : p (4,7) ≠ 0) (v111 : p (5,1) ≠ 0) (v115 : p (5,5) ≠ 0) (v123 : p (5,13) ≠ 0) (v125 : p (5,15) ≠ 0) (v129 : p (5,19) ≠ 0) (v154 : p (7,0) ≠ 0) (v205 : p (9,7) ≠ 0) : False :=
  h.cut 5 8 (by decide) ⟨
    (fun v272 => node204 h v1 v13 v15 v19 v95 v111 v115 v125 v129 v205 v272),
    h.ban 6 8 v21 (by decide),
    h.ban 3 7 v129 (by decide),
    h.ban 2 8 v123 (by decide),
    h.ban 4 9 v21 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node206 (h : Rules p [1,0,1,1,0,1,0])
    (v1 : p (0,1) ≠ 0) (v13 : p (0,13) ≠ 0) (v15 : p (0,15) ≠ 0) (v19 : p (0,19) ≠ 0) (v21 : p (0,21) ≠ 0) (v95 : p (4,7) ≠ 0) (v111 : p (5,1) ≠ 0) (v115 : p (5,5) ≠ 0) (v123 : p (5,13) ≠ 0) (v125 : p (5,15) ≠ 0) (v129 : p (5,19) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 2 7 (by decide) ⟨
    (fun v205 => node205 h v1 v13 v15 v19 v21 v95 v111 v115 v123 v125 v129 v154 v205),
    h.ban 3 7 v129 (by decide),
    h.ban 3 7 v129 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node207 (h : Rules p [1,0,1,1,0,1,0])
    (v1 : p (0,1) ≠ 0) (v13 : p (0,13) ≠ 0) (v15 : p (0,15) ≠ 0) (v21 : p (0,21) ≠ 0) (v95 : p (4,7) ≠ 0) (v111 : p (5,1) ≠ 0) (v115 : p (5,5) ≠ 0) (v123 : p (5,13) ≠ 0) (v125 : p (5,15) ≠ 0) (v129 : p (5,19) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 6 7 (by decide) ⟨
    (fun q => h.limit 6 [7] (by decide) ⟨q,True.intro⟩),
    (fun v19 => node206 h v1 v13 v15 v19 v21 v95 v111 v115 v123 v125 v129 v154),
    h.ban 6 8 v21 (by decide),
    h.ban 3 7 v129 (by decide),
    h.ban 1 7 v129 (by decide),
    True.intro⟩

private theorem node208 (h : Rules p [1,0,1,1,0,1,0])
    (v1 : p (0,1) ≠ 0) (v13 : p (0,13) ≠ 0) (v15 : p (0,15) ≠ 0) (v21 : p (0,21) ≠ 0) (v95 : p (4,7) ≠ 0) (v111 : p (5,1) ≠ 0) (v115 : p (5,5) ≠ 0) (v123 : p (5,13) ≠ 0) (v125 : p (5,15) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 1 8 (by decide) ⟨
    (fun q => h.limit 1 [8] (by decide) ⟨q,True.intro⟩),
    h.ban 4 9 v21 (by decide),
    h.ban 3 15 v115 (by decide),
    h.ban 0 0 v154 (by decide),
    (fun v129 => node207 h v1 v13 v15 v21 v95 v111 v115 v123 v125 v129 v154),
    h.ban 4 9 v21 (by decide),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node209 (h : Rules p [1,0,1,1,0,1,0])
    (v1 : p (0,1) ≠ 0) (v13 : p (0,13) ≠ 0) (v15 : p (0,15) ≠ 0) (v21 : p (0,21) ≠ 0) (v95 : p (4,7) ≠ 0) (v115 : p (5,5) ≠ 0) (v123 : p (5,13) ≠ 0) (v125 : p (5,15) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 1 11 (by decide) ⟨
    (fun q => h.limit 1 [11] (by decide) ⟨q,True.intro⟩),
    h.ban 4 11 v1 (by decide),
    h.ban 0 10 v95 (by decide),
    h.ban 0 10 v95 (by decide),
    h.ban 0 10 v95 (by decide),
    (fun v111 => node208 h v1 v13 v15 v21 v95 v111 v115 v123 v125 v154),
    h.ban 0 10 v95 (by decide),
    True.intro⟩

private theorem node210 (h : Rules p [1,0,1,1,0,1,0])
    (v13 : p (0,13) ≠ 0) (v15 : p (0,15) ≠ 0) (v21 : p (0,21) ≠ 0) (v95 : p (4,7) ≠ 0) (v109 : p (4,21) ≠ 0) (v115 : p (5,5) ≠ 0) (v123 : p (5,13) ≠ 0) (v125 : p (5,15) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 6 10 (by decide) ⟨
    (fun q => h.limit 6 [10] (by decide) ⟨q,True.intro⟩),
    h.ban 4 10 v109 (by decide),
    (fun v1 => node209 h v1 v13 v15 v21 v95 v115 v123 v125 v154),
    h.ban 2 10 v125 (by decide),
    h.ban 1 10 v109 (by decide),
    True.intro⟩

private theorem node211 (h : Rules p [1,0,1,1,0,1,0])
    (v13 : p (0,13) ≠ 0) (v15 : p (0,15) ≠ 0) (v95 : p (4,7) ≠ 0) (v109 : p (4,21) ≠ 0) (v115 : p (5,5) ≠ 0) (v123 : p (5,13) ≠ 0) (v125 : p (5,15) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 6 9 (by decide) ⟨
    (fun q => h.limit 6 [9] (by decide) ⟨q,True.intro⟩),
    (fun v21 => node210 h v13 v15 v21 v95 v109 v115 v123 v125 v154),
    h.ban 4 10 v109 (by decide),
    h.ban 2 9 v109 (by decide),
    h.ban 3 9 v109 (by decide),
    True.intro⟩

private theorem node212 (h : Rules p [1,0,1,1,0,1,0])
    (v13 : p (0,13) ≠ 0) (v15 : p (0,15) ≠ 0) (v79 : p (3,13) ≠ 0) (v95 : p (4,7) ≠ 0) (v115 : p (5,5) ≠ 0) (v123 : p (5,13) ≠ 0) (v125 : p (5,15) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 0 2 (by decide) ⟨
    (fun q => h.limit 0 [2,0] (by decide) ⟨q,v154,True.intro⟩),
    h.ban 1 3 v125 (by decide),
    h.ban 4 3 v15 (by decide),
    (fun v109 => node211 h v13 v15 v95 v109 v115 v123 v125 v154),
    h.ban 1 2 v123 (by decide),
    h.ban 0 10 v95 (by decide),
    h.ban 0 16 v79 (by decide),
    h.ban 0 1 v123 (by decide),
    h.ban 0 10 v95 (by decide),
    True.intro⟩

private theorem node213 (h : Rules p [1,0,1,1,0,1,0])
    (v7 : p (0,7) ≠ 0) (v13 : p (0,13) ≠ 0) (v15 : p (0,15) ≠ 0) (v79 : p (3,13) ≠ 0) (v95 : p (4,7) ≠ 0) (v115 : p (5,5) ≠ 0) (v123 : p (5,13) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 1 3 (by decide) ⟨
    (fun q => h.limit 1 [3] (by decide) ⟨q,True.intro⟩),
    h.ban 4 3 v15 (by decide),
    (fun v87 => node198 h v7 v87 v95 v115 v123 v154),
    h.ban 4 3 v15 (by decide),
    h.ban 1 2 v123 (by decide),
    (fun v125 => node212 h v13 v15 v79 v95 v115 v123 v125 v154),
    h.ban 0 10 v95 (by decide),
    True.intro⟩

private theorem node214 (h : Rules p [1,0,1,1,0,1,0])
    (v7 : p (0,7) ≠ 0) (v13 : p (0,13) ≠ 0) (v15 : p (0,15) ≠ 0) (v79 : p (3,13) ≠ 0) (v115 : p (5,5) ≠ 0) (v123 : p (5,13) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 4 18 (by decide) ⟨
    (fun q => h.limit 4 [18] (by decide) ⟨q,True.intro⟩),
    h.ban 6 17 v7 (by decide),
    h.ban 5 17 v7 (by decide),
    h.ban 1 17 v79 (by decide),
    (fun v52 => node196 h v13 v52 v115 v154),
    (fun v95 => node213 h v7 v13 v15 v79 v95 v115 v123 v154),
    h.ban 1 17 v79 (by decide),
    True.intro⟩

private theorem node215 (h : Rules p [1,0,1,1,0,1,0])
    (v13 : p (0,13) ≠ 0) (v135 : p (6,3) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 1 0 (by decide) ⟨
    (fun q => h.limit 1 [0] (by decide) ⟨q,True.intro⟩),
    h.ban 4 1 v13 (by decide),
    h.ban 0 21 v135 (by decide),
    h.ban 0 14 v135 (by decide),
    h.ban 0 21 v135 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node216 (h : Rules p [1,0,1,1,0,1,0])
    (v13 : p (0,13) ≠ 0) (v115 : p (5,5) ≠ 0) (v130 : p (5,20) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 0 7 (by decide) ⟨
    (fun q => h.limit 0 [7,0] (by decide) ⟨q,v154,True.intro⟩),
    h.ban 3 15 v115 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 1 15 v115 (by decide),
    h.ban 1 8 v130 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    (fun v135 => node215 h v13 v135 v154),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node217 (h : Rules p [1,0,1,1,0,1,0])
    (v13 : p (0,13) ≠ 0) (v28 : p (1,6) ≠ 0) (v115 : p (5,5) ≠ 0) (v123 : p (5,13) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 0 8 (by decide) ⟨
    (fun q => h.limit 0 [8,0] (by decide) ⟨q,v154,True.intro⟩),
    h.ban 2 16 v28 (by decide),
    h.ban 0 1 v123 (by decide),
    h.ban 0 15 v115 (by decide),
    (fun v130 => node216 h v13 v115 v130 v154),
    h.ban 0 1 v123 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 1 v123 (by decide),
    True.intro⟩

private theorem node218 (h : Rules p [1,0,1,1,0,1,0])
    (v13 : p (0,13) ≠ 0) (v15 : p (0,15) ≠ 0) (v79 : p (3,13) ≠ 0) (v115 : p (5,5) ≠ 0) (v123 : p (5,13) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 6 16 (by decide) ⟨
    (fun q => h.limit 6 [16] (by decide) ⟨q,True.intro⟩),
    h.ban 4 16 v115 (by decide),
    (fun v7 => node214 h v7 v13 v15 v79 v115 v123 v154),
    (fun v28 => node217 h v13 v28 v115 v123 v154),
    h.ban 1 16 v115 (by decide),
    True.intro⟩

private theorem node219 (h : Rules p [1,0,1,1,0,1,0])
    (v13 : p (0,13) ≠ 0) (v15 : p (0,15) ≠ 0) (v79 : p (3,13) ≠ 0) (v123 : p (5,13) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 0 15 (by decide) ⟨
    (fun q => h.limit 0 [15,0] (by decide) ⟨q,v154,True.intro⟩),
    h.ban 3 1 v123 (by decide),
    (fun v93 => node185 h v79 v93 v123 v154),
    h.ban 0 0 v154 (by decide),
    (fun v115 => node218 h v13 v15 v79 v115 v123 v154),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 1 v123 (by decide),
    True.intro⟩

private theorem node220 (h : Rules p [1,0,1,1,0,1,0])
    (v13 : p (0,13) ≠ 0) (v15 : p (0,15) ≠ 0) (v123 : p (5,13) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 5 2 (by decide) ⟨
    (fun v266 => node177 h v13 v15 v123 v154 v266),
    h.ban 4 2 v123 (by decide),
    h.ban 3 1 v123 (by decide),
    h.ban 4 3 v15 (by decide),
    h.ban 1 2 v123 (by decide),
    (fun v79 => node219 h v13 v15 v79 v123 v154),
    h.ban 0 1 v123 (by decide),
    True.intro⟩

private theorem node221 (h : Rules p [1,0,1,1,0,1,0])
    (v6 : p (0,6) ≠ 0) (v94 : p (4,6) ≠ 0) (v123 : p (5,13) ≠ 0) (v199 : p (9,1) ≠ 0) : False :=
  h.cut 1 16 (by decide) ⟨
    (fun q => h.limit 1 [16] (by decide) ⟨q,True.intro⟩),
    h.ban 3 16 v94 (by decide),
    h.ban 3 1 v123 (by decide),
    h.ban 3 16 v94 (by decide),
    h.ban 4 16 v6 (by decide),
    h.ban 2 1 v199 (by decide),
    h.ban 0 1 v123 (by decide),
    True.intro⟩

private theorem node222 (h : Rules p [1,0,1,1,0,1,0])
    (v94 : p (4,6) ≠ 0) (v123 : p (5,13) ≠ 0) (v199 : p (9,1) ≠ 0) : False :=
  h.cut 6 16 (by decide) ⟨
    (fun q => h.limit 6 [16] (by decide) ⟨q,True.intro⟩),
    (fun v6 => node221 h v6 v94 v123 v199),
    h.ban 4 17 v94 (by decide),
    h.ban 2 16 v94 (by decide),
    h.ban 3 16 v94 (by decide),
    True.intro⟩

private theorem node223 (h : Rules p [1,0,1,1,0,1,0])
    (v36 : p (1,14) ≠ 0) (v123 : p (5,13) ≠ 0) (v154 : p (7,0) ≠ 0) (v199 : p (9,1) ≠ 0) : False :=
  h.cut 0 16 (by decide) ⟨
    (fun q => h.limit 0 [16,0] (by decide) ⟨q,v154,True.intro⟩),
    h.ban 2 2 v36 (by decide),
    (fun v94 => node222 h v94 v123 v199),
    h.ban 0 1 v123 (by decide),
    h.ban 2 1 v199 (by decide),
    h.ban 0 1 v123 (by decide),
    h.ban 0 1 v123 (by decide),
    h.ban 0 1 v123 (by decide),
    h.ban 2 2 v36 (by decide),
    True.intro⟩

private theorem node224 (h : Rules p [1,0,1,1,0,1,0])
    (v116 : p (5,6) ≠ 0) (v123 : p (5,13) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 0 15 (by decide) ⟨
    (fun q => h.limit 0 [15,0] (by decide) ⟨q,v154,True.intro⟩),
    h.ban 3 1 v123 (by decide),
    h.ban 1 16 v116 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 1 16 v116 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 1 v123 (by decide),
    True.intro⟩

private theorem node225 (h : Rules p [1,0,1,1,0,1,0])
    (v36 : p (1,14) ≠ 0) (v123 : p (5,13) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 2 1 (by decide) ⟨
    (fun v199 => node223 h v36 v123 v154 v199),
    h.ban 3 1 v123 (by decide),
    h.ban 3 1 v123 (by decide),
    h.ban 2 2 v36 (by decide),
    h.ban 0 1 v123 (by decide),
    (fun v116 => node224 h v116 v123 v154),
    h.ban 0 1 v123 (by decide),
    True.intro⟩

private theorem node226 (h : Rules p [1,0,1,1,0,1,0])
    (v13 : p (0,13) ≠ 0) (v123 : p (5,13) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 6 2 (by decide) ⟨
    (fun q => h.limit 6 [2] (by decide) ⟨q,True.intro⟩),
    h.ban 4 2 v123 (by decide),
    (fun v15 => node220 h v13 v15 v123 v154),
    (fun v36 => node225 h v36 v123 v154),
    h.ban 1 2 v123 (by decide),
    True.intro⟩

private theorem node227 (h : Rules p [1,0,1,1,0,1,0])
    (v123 : p (5,13) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 6 1 (by decide) ⟨
    (fun q => h.limit 6 [1] (by decide) ⟨q,True.intro⟩),
    (fun v13 => node226 h v13 v123 v154),
    h.ban 4 2 v123 (by decide),
    h.ban 3 1 v123 (by decide),
    h.ban 1 1 v123 (by decide),
    True.intro⟩

private theorem node228 (h : Rules p [1,0,1,1,0,1,0])
    (v154 : p (7,0) ≠ 0) : False :=
  h.cut 1 1 (by decide) ⟨
    (fun q => h.limit 1 [1] (by decide) ⟨q,True.intro⟩),
    (fun v57 => node157 h v57 v154),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    (fun v123 => node227 h v123 v154),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node229 (h : Rules p [1,1,0,1,1,0,0])
    (v41 : p (1,19) ≠ 0) (v77 : p (3,11) ≠ 0) (v93 : p (4,5) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 0 7 (by decide) ⟨
    (fun q => h.limit 0 [7,0] (by decide) ⟨q,v154,True.intro⟩),
    h.ban 2 15 v93 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 14 v77 (by decide),
    h.ban 3 7 v41 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 3 7 v41 (by decide),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node230 (h : Rules p [1,1,0,1,1,0,0])
    (v41 : p (1,19) ≠ 0) (v77 : p (3,11) ≠ 0) (v123 : p (5,13) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 0 15 (by decide) ⟨
    (fun q => h.limit 0 [15,0] (by decide) ⟨q,v154,True.intro⟩),
    h.ban 3 1 v123 (by decide),
    (fun v93 => node229 h v41 v77 v93 v154),
    h.ban 0 0 v154 (by decide),
    h.ban 1 15 v77 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 1 v123 (by decide),
    True.intro⟩

private theorem node231 (h : Rules p [1,1,0,1,1,0,0])
    (v41 : p (1,19) ≠ 0) (v115 : p (5,5) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 0 7 (by decide) ⟨
    (fun q => h.limit 0 [7,0] (by decide) ⟨q,v154,True.intro⟩),
    h.ban 3 15 v115 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 1 15 v115 (by decide),
    h.ban 3 7 v41 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 3 7 v41 (by decide),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node232 (h : Rules p [1,1,0,1,1,0,0])
    (v13 : p (0,13) ≠ 0) (v41 : p (1,19) ≠ 0) (v123 : p (5,13) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 2 0 (by decide) ⟨
    (fun q => h.limit 2 [0] (by decide) ⟨q,True.intro⟩),
    h.ban 4 1 v13 (by decide),
    (fun v77 => node230 h v41 v77 v123 v154),
    h.ban 3 1 v123 (by decide),
    h.ban 0 0 v154 (by decide),
    (fun v115 => node231 h v41 v115 v154),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node233 (h : Rules p [1,1,0,1,1,0,0])
    (v41 : p (1,19) ≠ 0) (v123 : p (5,13) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 6 1 (by decide) ⟨
    (fun q => h.limit 6 [1] (by decide) ⟨q,True.intro⟩),
    (fun v13 => node232 h v13 v41 v123 v154),
    h.ban 4 2 v123 (by decide),
    h.ban 3 1 v123 (by decide),
    h.ban 1 1 v123 (by decide),
    True.intro⟩

private theorem node234 (h : Rules p [1,1,0,1,1,0,0])
    (v21 : p (0,21) ≠ 0) (v41 : p (1,19) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 2 8 (by decide) ⟨
    (fun q => h.limit 2 [8] (by decide) ⟨q,True.intro⟩),
    h.ban 5 8 v41 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 5 9 v21 (by decide),
    h.ban 4 9 v21 (by decide),
    (fun v123 => node233 h v41 v123 v154),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node235 (h : Rules p [1,1,0,1,1,0,0])
    (v41 : p (1,19) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 6 8 (by decide) ⟨
    (fun q => h.limit 6 [8] (by decide) ⟨q,True.intro⟩),
    h.ban 4 8 v41 (by decide),
    (fun v21 => node234 h v21 v41 v154),
    h.ban 5 8 v41 (by decide),
    h.ban 4 8 v41 (by decide),
    True.intro⟩

private theorem node236 (h : Rules p [1,1,0,1,1,0,0])
    (v12 : p (0,12) ≠ 0) (v84 : p (3,18) ≠ 0) (v115 : p (5,5) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 0 14 (by decide) ⟨
    (fun q => h.limit 0 [14,0] (by decide) ⟨q,v154,True.intro⟩),
    h.ban 5 0 v12 (by decide),
    h.ban 1 15 v115 (by decide),
    h.ban 0 21 v84 (by decide),
    h.ban 1 15 v115 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 21 v84 (by decide),
    h.ban 0 21 v84 (by decide),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node237 (h : Rules p [1,1,0,1,1,0,0])
    (v12 : p (0,12) ≠ 0) (v57 : p (2,13) ≠ 0) (v84 : p (3,18) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 2 0 (by decide) ⟨
    (fun q => h.limit 2 [0] (by decide) ⟨q,True.intro⟩),
    h.ban 4 1 v57 (by decide),
    h.ban 5 0 v12 (by decide),
    h.ban 3 1 v57 (by decide),
    h.ban 0 0 v154 (by decide),
    (fun v115 => node236 h v12 v84 v115 v154),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node238 (h : Rules p [1,1,0,1,1,0,0])
    (v57 : p (2,13) ≠ 0) (v84 : p (3,18) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 6 0 (by decide) ⟨
    (fun q => h.limit 6 [0] (by decide) ⟨q,True.intro⟩),
    (fun v12 => node237 h v12 v57 v84 v154),
    h.ban 4 1 v57 (by decide),
    h.ban 4 1 v57 (by decide),
    h.ban 1 0 v84 (by decide),
    True.intro⟩

private theorem node239 (h : Rules p [1,1,0,1,1,0,0])
    (v84 : p (3,18) ≠ 0) (v115 : p (5,5) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 0 14 (by decide) ⟨
    (fun q => h.limit 0 [14,0] (by decide) ⟨q,v154,True.intro⟩),
    h.ban 1 15 v115 (by decide),
    h.ban 1 15 v115 (by decide),
    h.ban 0 21 v84 (by decide),
    h.ban 1 15 v115 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 21 v84 (by decide),
    h.ban 0 21 v84 (by decide),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node240 (h : Rules p [1,1,0,1,1,0,0])
    (v28 : p (1,6) ≠ 0) (v79 : p (3,13) ≠ 0) (v84 : p (3,18) ≠ 0) (v123 : p (5,13) ≠ 0) (v154 : p (7,0) ≠ 0) (v183 : p (8,7) ≠ 0) : False :=
  h.cut 1 16 (by decide) ⟨
    (fun q => h.limit 1 [16,7] (by decide) ⟨q,v183,True.intro⟩),
    h.ban 3 16 v28 (by decide),
    h.ban 3 1 v123 (by decide),
    h.ban 3 16 v28 (by decide),
    (fun v115 => node239 h v84 v115 v154),
    h.ban 0 16 v79 (by decide),
    h.ban 0 1 v123 (by decide),
    True.intro⟩

private theorem node241 (h : Rules p [1,1,0,1,1,0,0])
    (v8 : p (0,8) ≠ 0) (v79 : p (3,13) ≠ 0) (v84 : p (3,18) ≠ 0) (v123 : p (5,13) ≠ 0) (v138 : p (6,6) ≠ 0) (v154 : p (7,0) ≠ 0) (v183 : p (8,7) ≠ 0) : False :=
  h.cut 5 17 (by decide) ⟨
    (fun q => h.limit 5 [17] (by decide) ⟨q,True.intro⟩),
    h.ban 6 17 v8 (by decide),
    (fun v28 => node240 h v28 v79 v84 v123 v154 v183),
    h.ban 4 18 v8 (by decide),
    h.ban 1 17 v79 (by decide),
    h.ban 0 9 v138 (by decide),
    h.ban 0 16 v79 (by decide),
    True.intro⟩

private theorem node242 (h : Rules p [1,1,0,1,1,0,0])
    (v8 : p (0,8) ≠ 0) (v15 : p (0,15) ≠ 0) (v79 : p (3,13) ≠ 0) (v84 : p (3,18) ≠ 0) (v118 : p (5,8) ≠ 0) (v123 : p (5,13) ≠ 0) (v125 : p (5,15) ≠ 0) (v154 : p (7,0) ≠ 0) (v183 : p (8,7) ≠ 0) : False :=
  h.cut 0 17 (by decide) ⟨
    (fun q => h.limit 0 [17,0] (by decide) ⟨q,v154,True.intro⟩),
    h.ban 5 3 v15 (by decide),
    h.ban 1 18 v118 (by decide),
    h.ban 4 3 v15 (by decide),
    h.ban 1 17 v79 (by decide),
    h.ban 0 3 v125 (by decide),
    (fun v138 => node241 h v8 v79 v84 v123 v138 v154 v183),
    h.ban 0 16 v79 (by decide),
    h.ban 0 3 v125 (by decide),
    True.intro⟩

private theorem node243 (h : Rules p [1,1,0,1,1,0,0])
    (v15 : p (0,15) ≠ 0) (v79 : p (3,13) ≠ 0) (v84 : p (3,18) ≠ 0) (v118 : p (5,8) ≠ 0) (v123 : p (5,13) ≠ 0) (v125 : p (5,15) ≠ 0) (v154 : p (7,0) ≠ 0) (v183 : p (8,7) ≠ 0) : False :=
  h.cut 6 18 (by decide) ⟨
    (fun q => h.limit 6 [18] (by decide) ⟨q,True.intro⟩),
    (fun v8 => node242 h v8 v15 v79 v84 v118 v123 v125 v154 v183),
    h.ban 4 19 v118 (by decide),
    h.ban 3 18 v118 (by decide),
    h.ban 1 18 v118 (by decide),
    True.intro⟩

private theorem node244 (h : Rules p [1,1,0,1,1,0,0])
    (v15 : p (0,15) ≠ 0) (v38 : p (1,16) ≠ 0) (v79 : p (3,13) ≠ 0) (v84 : p (3,18) ≠ 0) (v123 : p (5,13) ≠ 0) (v125 : p (5,15) ≠ 0) (v154 : p (7,0) ≠ 0) (v183 : p (8,7) ≠ 0) : False :=
  h.cut 2 3 (by decide) ⟨
    (fun q => h.limit 2 [3] (by decide) ⟨q,True.intro⟩),
    h.ban 5 3 v15 (by decide),
    h.ban 5 3 v15 (by decide),
    h.ban 2 4 v38 (by decide),
    h.ban 3 4 v38 (by decide),
    (fun v118 => node243 h v15 v79 v84 v118 v123 v125 v154 v183),
    h.ban 0 3 v125 (by decide),
    True.intro⟩

private theorem node245 (h : Rules p [1,1,0,1,1,0,0])
    (v15 : p (0,15) ≠ 0) (v38 : p (1,16) ≠ 0) (v79 : p (3,13) ≠ 0) (v84 : p (3,18) ≠ 0) (v123 : p (5,13) ≠ 0) (v154 : p (7,0) ≠ 0) (v183 : p (8,7) ≠ 0) (v249 : p (11,7) ≠ 0) : False :=
  h.cut 4 4 (by decide) ⟨
    (fun q => h.limit 4 [4,7] (by decide) ⟨q,v249,True.intro⟩),
    h.ban 6 3 v15 (by decide),
    h.ban 5 3 v15 (by decide),
    h.ban 4 3 v15 (by decide),
    h.ban 3 4 v38 (by decide),
    h.ban 3 4 v38 (by decide),
    (fun v125 => node244 h v15 v38 v79 v84 v123 v125 v154 v183),
    True.intro⟩

private theorem node246 (h : Rules p [1,1,0,1,1,0,0])
    (v10 : p (0,10) ≠ 0) (v55 : p (2,11) ≠ 0) (v134 : p (6,2) ≠ 0) : False :=
  h.cut 2 20 (by decide) ⟨
    (fun q => h.limit 2 [20] (by decide) ⟨q,True.intro⟩),
    h.ban 4 21 v55 (by decide),
    h.ban 5 20 v10 (by decide),
    h.ban 0 13 v134 (by decide),
    h.ban 0 13 v134 (by decide),
    h.ban 0 13 v134 (by decide),
    h.ban 0 5 v134 (by decide),
    True.intro⟩

private theorem node247 (h : Rules p [1,1,0,1,1,0,0])
    (v55 : p (2,11) ≠ 0) (v82 : p (3,16) ≠ 0) (v134 : p (6,2) ≠ 0) : False :=
  h.cut 6 20 (by decide) ⟨
    (fun q => h.limit 6 [20] (by decide) ⟨q,True.intro⟩),
    (fun v10 => node246 h v10 v55 v134),
    h.ban 4 21 v55 (by decide),
    h.ban 4 21 v55 (by decide),
    h.ban 1 20 v82 (by decide),
    True.intro⟩

private theorem node248 (h : Rules p [1,1,0,1,1,0,0])
    (v82 : p (3,16) ≠ 0) (v84 : p (3,18) ≠ 0) (v134 : p (6,2) ≠ 0) (v183 : p (8,7) ≠ 0) : False :=
  h.cut 1 21 (by decide) ⟨
    (fun q => h.limit 1 [21,7] (by decide) ⟨q,v183,True.intro⟩),
    (fun v55 => node247 h v55 v82 v134),
    h.ban 2 6 v84 (by decide),
    h.ban 0 13 v134 (by decide),
    h.ban 1 20 v82 (by decide),
    h.ban 0 21 v84 (by decide),
    h.ban 0 21 v84 (by decide),
    True.intro⟩

private theorem node249 (h : Rules p [1,1,0,1,1,0,0])
    (v18 : p (0,18) ≠ 0) (v67 : p (3,1) ≠ 0) (v82 : p (3,16) ≠ 0) (v84 : p (3,18) ≠ 0) (v183 : p (8,7) ≠ 0) (v249 : p (11,7) ≠ 0) : False :=
  h.cut 1 6 (by decide) ⟨
    (fun q => h.limit 1 [6,7] (by decide) ⟨q,v183,True.intro⟩),
    h.ban 4 6 v18 (by decide),
    h.ban 2 12 v67 (by decide),
    h.ban 4 6 v18 (by decide),
    h.ban 4 6 v18 (by decide),
    h.ban 4 7 v249 (by decide),
    (fun v134 => node248 h v82 v84 v134 v183),
    True.intro⟩

private theorem node250 (h : Rules p [1,1,0,1,1,0,0])
    (v18 : p (0,18) ≠ 0) (v60 : p (2,16) ≠ 0) (v82 : p (3,16) ≠ 0) (v84 : p (3,18) ≠ 0) (v183 : p (8,7) ≠ 0) (v249 : p (11,7) ≠ 0) : False :=
  h.cut 1 5 (by decide) ⟨
    (fun q => h.limit 1 [5,7] (by decide) ⟨q,v183,True.intro⟩),
    h.ban 4 6 v18 (by decide),
    (fun v67 => node249 h v18 v67 v82 v84 v183 v249),
    h.ban 3 4 v60 (by decide),
    h.ban 1 4 v60 (by decide),
    h.ban 4 6 v18 (by decide),
    h.ban 0 19 v82 (by decide),
    True.intro⟩

private theorem node251 (h : Rules p [1,1,0,1,1,0,0])
    (v18 : p (0,18) ≠ 0) (v60 : p (2,16) ≠ 0) (v84 : p (3,18) ≠ 0) (v183 : p (8,7) ≠ 0) (v249 : p (11,7) ≠ 0) : False :=
  h.cut 5 5 (by decide) ⟨
    (fun q => h.limit 5 [5] (by decide) ⟨q,True.intro⟩),
    h.ban 6 5 v18 (by decide),
    h.ban 3 4 v60 (by decide),
    h.ban 4 6 v18 (by decide),
    h.ban 4 6 v18 (by decide),
    (fun v82 => node250 h v18 v60 v82 v84 v183 v249),
    h.ban 3 4 v60 (by decide),
    True.intro⟩

private theorem node252 (h : Rules p [1,1,0,1,1,0,0])
    (v15 : p (0,15) ≠ 0) (v18 : p (0,18) ≠ 0) (v79 : p (3,13) ≠ 0) (v84 : p (3,18) ≠ 0) (v123 : p (5,13) ≠ 0) (v154 : p (7,0) ≠ 0) (v183 : p (8,7) ≠ 0) (v249 : p (11,7) ≠ 0) : False :=
  h.cut 6 4 (by decide) ⟨
    (fun q => h.limit 6 [4] (by decide) ⟨q,True.intro⟩),
    h.ban 6 3 v15 (by decide),
    h.ban 6 5 v18 (by decide),
    (fun v38 => node245 h v15 v38 v79 v84 v123 v154 v183 v249),
    (fun v60 => node251 h v18 v60 v84 v183 v249),
    True.intro⟩

private theorem node253 (h : Rules p [1,1,0,1,1,0,0])
    (v15 : p (0,15) ≠ 0) (v18 : p (0,18) ≠ 0) (v84 : p (3,18) ≠ 0) (v123 : p (5,13) ≠ 0) (v154 : p (7,0) ≠ 0) (v183 : p (8,7) ≠ 0) (v249 : p (11,7) ≠ 0) : False :=
  h.cut 5 2 (by decide) ⟨
    (fun q => h.limit 5 [2] (by decide) ⟨q,True.intro⟩),
    h.ban 4 2 v123 (by decide),
    h.ban 3 1 v123 (by decide),
    h.ban 4 3 v15 (by decide),
    h.ban 1 2 v123 (by decide),
    (fun v79 => node252 h v15 v18 v79 v84 v123 v154 v183 v249),
    h.ban 0 1 v123 (by decide),
    True.intro⟩

private theorem node254 (h : Rules p [1,1,0,1,1,0,0])
    (v116 : p (5,6) ≠ 0) (v123 : p (5,13) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 0 15 (by decide) ⟨
    (fun q => h.limit 0 [15,0] (by decide) ⟨q,v154,True.intro⟩),
    h.ban 3 1 v123 (by decide),
    h.ban 1 16 v116 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 1 16 v116 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 1 v123 (by decide),
    True.intro⟩

private theorem node255 (h : Rules p [1,1,0,1,1,0,0])
    (v36 : p (1,14) ≠ 0) (v123 : p (5,13) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 2 1 (by decide) ⟨
    (fun q => h.limit 2 [1] (by decide) ⟨q,True.intro⟩),
    h.ban 3 1 v123 (by decide),
    h.ban 3 1 v123 (by decide),
    h.ban 2 2 v36 (by decide),
    h.ban 0 1 v123 (by decide),
    (fun v116 => node254 h v116 v123 v154),
    h.ban 0 1 v123 (by decide),
    True.intro⟩

private theorem node256 (h : Rules p [1,1,0,1,1,0,0])
    (v18 : p (0,18) ≠ 0) (v84 : p (3,18) ≠ 0) (v123 : p (5,13) ≠ 0) (v154 : p (7,0) ≠ 0) (v183 : p (8,7) ≠ 0) (v249 : p (11,7) ≠ 0) : False :=
  h.cut 6 2 (by decide) ⟨
    (fun q => h.limit 6 [2] (by decide) ⟨q,True.intro⟩),
    h.ban 4 2 v123 (by decide),
    (fun v15 => node253 h v15 v18 v84 v123 v154 v183 v249),
    (fun v36 => node255 h v36 v123 v154),
    h.ban 1 2 v123 (by decide),
    True.intro⟩

private theorem node257 (h : Rules p [1,1,0,1,1,0,0])
    (v18 : p (0,18) ≠ 0) (v84 : p (3,18) ≠ 0) (v154 : p (7,0) ≠ 0) (v183 : p (8,7) ≠ 0) (v249 : p (11,7) ≠ 0) : False :=
  h.cut 1 1 (by decide) ⟨
    (fun q => h.limit 1 [1,7] (by decide) ⟨q,v183,True.intro⟩),
    (fun v57 => node238 h v57 v84 v154),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    (fun v123 => node256 h v18 v84 v123 v154 v183 v249),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node258 (h : Rules p [1,1,0,1,1,0,0])
    (v69 : p (3,3) ≠ 0) (v84 : p (3,18) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 0 7 (by decide) ⟨
    (fun q => h.limit 0 [7,0] (by decide) ⟨q,v154,True.intro⟩),
    h.ban 2 14 v69 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 2 14 v69 (by decide),
    h.ban 3 7 v84 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 21 v84 (by decide),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node259 (h : Rules p [1,1,0,1,1,0,0])
    (v18 : p (0,18) ≠ 0) (v84 : p (3,18) ≠ 0) (v154 : p (7,0) ≠ 0) (v249 : p (11,7) ≠ 0) : False :=
  h.cut 1 7 (by decide) ⟨
    (fun v183 => node257 h v18 v84 v154 v183 v249),
    h.ban 3 7 v84 (by decide),
    (fun v69 => node258 h v69 v84 v154),
    h.ban 0 21 v84 (by decide),
    h.ban 4 7 v249 (by decide),
    h.ban 3 7 v84 (by decide),
    h.ban 0 21 v84 (by decide),
    True.intro⟩

private theorem node260 (h : Rules p [1,1,0,1,1,0,0])
    (v70 : p (3,4) ≠ 0) (v77 : p (3,11) ≠ 0) (v123 : p (5,13) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 0 15 (by decide) ⟨
    (fun q => h.limit 0 [15,0] (by decide) ⟨q,v154,True.intro⟩),
    h.ban 2 0 v77 (by decide),
    h.ban 2 15 v70 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 3 15 v70 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 1 v123 (by decide),
    True.intro⟩

private theorem node261 (h : Rules p [1,1,0,1,1,0,0])
    (v13 : p (0,13) ≠ 0) (v70 : p (3,4) ≠ 0) (v77 : p (3,11) ≠ 0) (v154 : p (7,0) ≠ 0) (v190 : p (8,14) ≠ 0) : False :=
  h.cut 1 1 (by decide) ⟨
    (fun q => h.limit 1 [1,14] (by decide) ⟨q,v190,True.intro⟩),
    h.ban 4 1 v13 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    (fun v123 => node260 h v70 v77 v123 v154),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node262 (h : Rules p [1,1,0,1,1,0,0])
    (v4 : p (0,4) ≠ 0) (v13 : p (0,13) ≠ 0) (v70 : p (3,4) ≠ 0) (v77 : p (3,11) ≠ 0) (v84 : p (3,18) ≠ 0) (v128 : p (5,18) ≠ 0) (v154 : p (7,0) ≠ 0) (v257 : p (11,15) ≠ 0) : False :=
  h.cut 1 14 (by decide) ⟨
    (fun v190 => node261 h v13 v70 v77 v154 v190),
    h.ban 4 14 v4 (by decide),
    h.ban 2 21 v77 (by decide),
    h.ban 0 6 v128 (by decide),
    h.ban 4 14 v4 (by decide),
    h.ban 4 15 v257 (by decide),
    h.ban 0 21 v84 (by decide),
    True.intro⟩

private theorem node263 (h : Rules p [1,1,0,1,1,0,0])
    (v4 : p (0,4) ≠ 0) (v70 : p (3,4) ≠ 0) (v77 : p (3,11) ≠ 0) (v84 : p (3,18) ≠ 0) (v128 : p (5,18) ≠ 0) (v154 : p (7,0) ≠ 0) (v257 : p (11,15) ≠ 0) : False :=
  h.cut 6 0 (by decide) ⟨
    (fun q => h.limit 6 [0] (by decide) ⟨q,True.intro⟩),
    h.ban 5 0 v77 (by decide),
    (fun v13 => node262 h v4 v13 v70 v77 v84 v128 v154 v257),
    h.ban 2 0 v77 (by decide),
    h.ban 1 0 v84 (by decide),
    True.intro⟩

private theorem node264 (h : Rules p [1,1,0,1,1,0,0])
    (v4 : p (0,4) ≠ 0) (v70 : p (3,4) ≠ 0) (v84 : p (3,18) ≠ 0) (v128 : p (5,18) ≠ 0) (v154 : p (7,0) ≠ 0) (v257 : p (11,15) ≠ 0) : False :=
  h.cut 0 14 (by decide) ⟨
    (fun q => h.limit 0 [14,0] (by decide) ⟨q,v154,True.intro⟩),
    (fun v77 => node263 h v4 v70 v77 v84 v128 v154 v257),
    h.ban 0 7 v70 (by decide),
    h.ban 0 21 v84 (by decide),
    h.ban 4 15 v257 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 21 v84 (by decide),
    h.ban 0 21 v84 (by decide),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node265 (h : Rules p [1,1,0,1,1,0,0])
    (v12 : p (0,12) ≠ 0) (v114 : p (5,4) ≠ 0) (v120 : p (5,10) ≠ 0) : False :=
  h.cut 5 21 (by decide) ⟨
    (fun q => h.limit 5 [21] (by decide) ⟨q,True.intro⟩),
    h.ban 6 21 v12 (by decide),
    h.ban 3 20 v120 (by decide),
    h.ban 2 21 v114 (by decide),
    h.ban 4 0 v12 (by decide),
    h.ban 1 14 v114 (by decide),
    h.ban 0 20 v120 (by decide),
    True.intro⟩

private theorem node266 (h : Rules p [1,1,0,1,1,0,0])
    (v12 : p (0,12) ≠ 0) (v18 : p (0,18) ≠ 0) (v84 : p (3,18) ≠ 0) (v104 : p (4,16) ≠ 0) (v114 : p (5,4) ≠ 0) : False :=
  h.cut 2 5 (by decide) ⟨
    (fun q => h.limit 2 [5] (by decide) ⟨q,True.intro⟩),
    h.ban 4 6 v18 (by decide),
    h.ban 0 19 v104 (by decide),
    h.ban 2 6 v84 (by decide),
    h.ban 4 6 v18 (by decide),
    (fun v120 => node265 h v12 v114 v120),
    h.ban 0 19 v104 (by decide),
    True.intro⟩

private theorem node267 (h : Rules p [1,1,0,1,1,0,0])
    (v12 : p (0,12) ≠ 0) (v16 : p (0,16) ≠ 0) (v18 : p (0,18) ≠ 0) (v66 : p (3,0) ≠ 0) (v84 : p (3,18) ≠ 0) (v114 : p (5,4) ≠ 0) (v243 : p (11,1) ≠ 0) : False :=
  h.cut 4 5 (by decide) ⟨
    (fun q => h.limit 4 [5,1] (by decide) ⟨q,v243,True.intro⟩),
    h.ban 6 5 v18 (by decide),
    h.ban 5 4 v16 (by decide),
    h.ban 4 4 v16 (by decide),
    h.ban 4 6 v18 (by decide),
    (fun v104 => node266 h v12 v18 v84 v104 v114),
    h.ban 1 4 v66 (by decide),
    True.intro⟩

private theorem node268 (h : Rules p [1,1,0,1,1,0,0])
    (v0 : p (0,0) ≠ 0) (v12 : p (0,12) ≠ 0) (v16 : p (0,16) ≠ 0) (v18 : p (0,18) ≠ 0) (v84 : p (3,18) ≠ 0) (v110 : p (5,0) ≠ 0) (v114 : p (5,4) ≠ 0) (v124 : p (5,14) ≠ 0) (v243 : p (11,1) ≠ 0) : False :=
  h.cut 2 10 (by decide) ⟨
    (fun q => h.limit 2 [10] (by decide) ⟨q,True.intro⟩),
    h.ban 5 10 v0 (by decide),
    h.ban 5 10 v0 (by decide),
    (fun v66 => node267 h v12 v16 v18 v66 v84 v114 v243),
    h.ban 0 10 v110 (by decide),
    h.ban 1 3 v124 (by decide),
    h.ban 0 2 v124 (by decide),
    True.intro⟩

private theorem node269 (h : Rules p [1,1,0,1,1,0,0])
    (v0 : p (0,0) ≠ 0) (v8 : p (0,8) ≠ 0) (v12 : p (0,12) ≠ 0) (v16 : p (0,16) ≠ 0) (v18 : p (0,18) ≠ 0) (v84 : p (3,18) ≠ 0) (v94 : p (4,6) ≠ 0) (v114 : p (5,4) ≠ 0) (v124 : p (5,14) ≠ 0) (v243 : p (11,1) ≠ 0) : False :=
  h.cut 2 17 (by decide) ⟨
    (fun q => h.limit 2 [17] (by decide) ⟨q,True.intro⟩),
    h.ban 3 17 v94 (by decide),
    h.ban 0 9 v94 (by decide),
    h.ban 5 18 v8 (by decide),
    h.ban 3 17 v94 (by decide),
    (fun v110 => node268 h v0 v12 v16 v18 v84 v110 v114 v124 v243),
    h.ban 0 2 v124 (by decide),
    True.intro⟩

private theorem node270 (h : Rules p [1,1,0,1,1,0,0])
    (v0 : p (0,0) ≠ 0) (v8 : p (0,8) ≠ 0) (v12 : p (0,12) ≠ 0) (v14 : p (0,14) ≠ 0) (v18 : p (0,18) ≠ 0) (v80 : p (3,14) ≠ 0) (v84 : p (3,18) ≠ 0) (v94 : p (4,6) ≠ 0) (v114 : p (5,4) ≠ 0) (v124 : p (5,14) ≠ 0) (v243 : p (11,1) ≠ 0) : False :=
  h.cut 6 3 (by decide) ⟨
    (fun q => h.limit 6 [3] (by decide) ⟨q,True.intro⟩),
    h.ban 6 2 v14 (by decide),
    (fun v16 => node269 h v0 v8 v12 v16 v18 v84 v94 v114 v124 v243),
    h.ban 2 3 v80 (by decide),
    h.ban 1 3 v124 (by decide),
    True.intro⟩

private theorem node271 (h : Rules p [1,1,0,1,1,0,0])
    (v0 : p (0,0) ≠ 0) (v8 : p (0,8) ≠ 0) (v12 : p (0,12) ≠ 0) (v14 : p (0,14) ≠ 0) (v18 : p (0,18) ≠ 0) (v78 : p (3,12) ≠ 0) (v84 : p (3,18) ≠ 0) (v94 : p (4,6) ≠ 0) (v114 : p (5,4) ≠ 0) (v124 : p (5,14) ≠ 0) (v243 : p (11,1) ≠ 0) : False :=
  h.cut 2 2 (by decide) ⟨
    (fun q => h.limit 2 [2] (by decide) ⟨q,True.intro⟩),
    h.ban 5 2 v14 (by decide),
    h.ban 2 1 v78 (by decide),
    (fun v80 => node270 h v0 v8 v12 v14 v18 v80 v84 v94 v114 v124 v243),
    h.ban 0 2 v124 (by decide),
    h.ban 1 17 v94 (by decide),
    h.ban 0 2 v124 (by decide),
    True.intro⟩

private theorem node272 (h : Rules p [1,1,0,1,1,0,0])
    (v0 : p (0,0) ≠ 0) (v6 : p (0,6) ≠ 0) (v12 : p (0,12) ≠ 0) (v14 : p (0,14) ≠ 0) (v18 : p (0,18) ≠ 0) (v78 : p (3,12) ≠ 0) (v84 : p (3,18) ≠ 0) (v94 : p (4,6) ≠ 0) (v114 : p (5,4) ≠ 0) (v124 : p (5,14) ≠ 0) (v243 : p (11,1) ≠ 0) : False :=
  h.cut 6 17 (by decide) ⟨
    (fun q => h.limit 6 [17] (by decide) ⟨q,True.intro⟩),
    h.ban 6 16 v6 (by decide),
    (fun v8 => node271 h v0 v8 v12 v14 v18 v78 v84 v94 v114 v124 v243),
    h.ban 3 17 v94 (by decide),
    h.ban 1 17 v94 (by decide),
    True.intro⟩

private theorem node273 (h : Rules p [1,1,0,1,1,0,0])
    (v0 : p (0,0) ≠ 0) (v6 : p (0,6) ≠ 0) (v12 : p (0,12) ≠ 0) (v14 : p (0,14) ≠ 0) (v18 : p (0,18) ≠ 0) (v78 : p (3,12) ≠ 0) (v84 : p (3,18) ≠ 0) (v108 : p (4,20) ≠ 0) (v114 : p (5,4) ≠ 0) (v124 : p (5,14) ≠ 0) (v154 : p (7,0) ≠ 0) (v243 : p (11,1) ≠ 0) : False :=
  h.cut 0 16 (by decide) ⟨
    (fun q => h.limit 0 [16,0] (by decide) ⟨q,v154,True.intro⟩),
    h.ban 2 1 v78 (by decide),
    (fun v94 => node272 h v0 v6 v12 v14 v18 v78 v84 v94 v114 v124 v243),
    h.ban 2 1 v78 (by decide),
    h.ban 1 16 v78 (by decide),
    h.ban 0 1 v108 (by decide),
    h.ban 0 1 v108 (by decide),
    h.ban 0 15 v78 (by decide),
    h.ban 0 2 v124 (by decide),
    True.intro⟩

private theorem node274 (h : Rules p [1,1,0,1,1,0,0])
    (v0 : p (0,0) ≠ 0) (v6 : p (0,6) ≠ 0) (v12 : p (0,12) ≠ 0) (v14 : p (0,14) ≠ 0) (v18 : p (0,18) ≠ 0) (v78 : p (3,12) ≠ 0) (v84 : p (3,18) ≠ 0) (v108 : p (4,20) ≠ 0) (v114 : p (5,4) ≠ 0) (v154 : p (7,0) ≠ 0) (v177 : p (8,1) ≠ 0) (v243 : p (11,1) ≠ 0) : False :=
  h.cut 1 2 (by decide) ⟨
    (fun q => h.limit 1 [2,1] (by decide) ⟨q,v177,True.intro⟩),
    h.ban 4 2 v14 (by decide),
    h.ban 0 1 v108 (by decide),
    h.ban 2 1 v78 (by decide),
    h.ban 3 1 v78 (by decide),
    (fun v124 => node273 h v0 v6 v12 v14 v18 v78 v84 v108 v114 v124 v154 v243),
    h.ban 0 1 v108 (by decide),
    True.intro⟩

private theorem node275 (h : Rules p [1,1,0,1,1,0,0])
    (v6 : p (0,6) ≠ 0) (v12 : p (0,12) ≠ 0) (v14 : p (0,14) ≠ 0) (v18 : p (0,18) ≠ 0) (v20 : p (0,20) ≠ 0) (v78 : p (3,12) ≠ 0) (v84 : p (3,18) ≠ 0) (v108 : p (4,20) ≠ 0) (v114 : p (5,4) ≠ 0) (v154 : p (7,0) ≠ 0) (v177 : p (8,1) ≠ 0) (v243 : p (11,1) ≠ 0) : False :=
  h.cut 6 9 (by decide) ⟨
    (fun q => h.limit 6 [9] (by decide) ⟨q,True.intro⟩),
    h.ban 6 8 v20 (by decide),
    (fun v0 => node274 h v0 v6 v12 v14 v18 v78 v84 v108 v114 v154 v177 v243),
    h.ban 3 9 v108 (by decide),
    h.ban 1 9 v108 (by decide),
    True.intro⟩

private theorem node276 (h : Rules p [1,1,0,1,1,0,0])
    (v6 : p (0,6) ≠ 0) (v12 : p (0,12) ≠ 0) (v14 : p (0,14) ≠ 0) (v18 : p (0,18) ≠ 0) (v20 : p (0,20) ≠ 0) (v70 : p (3,4) ≠ 0) (v78 : p (3,12) ≠ 0) (v84 : p (3,18) ≠ 0) (v114 : p (5,4) ≠ 0) (v154 : p (7,0) ≠ 0) (v177 : p (8,1) ≠ 0) (v220 : p (10,0) ≠ 0) (v243 : p (11,1) ≠ 0) : False :=
  h.cut 3 8 (by decide) ⟨
    (fun q => h.limit 3 [8,0] (by decide) ⟨q,v220,True.intro⟩),
    h.ban 5 8 v20 (by decide),
    h.ban 4 8 v20 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    (fun v108 => node275 h v6 v12 v14 v18 v20 v78 v84 v108 v114 v154 v177 v243),
    h.ban 1 8 v70 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node277 (h : Rules p [1,1,0,1,1,0,0])
    (v6 : p (0,6) ≠ 0) (v12 : p (0,12) ≠ 0) (v14 : p (0,14) ≠ 0) (v18 : p (0,18) ≠ 0) (v20 : p (0,20) ≠ 0) (v70 : p (3,4) ≠ 0) (v78 : p (3,12) ≠ 0) (v84 : p (3,18) ≠ 0) (v114 : p (5,4) ≠ 0) (v154 : p (7,0) ≠ 0) (v177 : p (8,1) ≠ 0) (v243 : p (11,1) ≠ 0) : False :=
  h.cut 3 0 (by decide) ⟨
    (fun v220 => node276 h v6 v12 v14 v18 v20 v70 v78 v84 v114 v154 v177 v220 v243),
    h.ban 5 0 v12 (by decide),
    h.ban 1 0 v84 (by decide),
    h.ban 0 14 v114 (by decide),
    h.ban 0 21 v84 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node278 (h : Rules p [1,1,0,1,1,0,0])
    (v6 : p (0,6) ≠ 0) (v12 : p (0,12) ≠ 0) (v14 : p (0,14) ≠ 0) (v18 : p (0,18) ≠ 0) (v20 : p (0,20) ≠ 0) (v70 : p (3,4) ≠ 0) (v78 : p (3,12) ≠ 0) (v84 : p (3,18) ≠ 0) (v114 : p (5,4) ≠ 0) (v154 : p (7,0) ≠ 0) (v243 : p (11,1) ≠ 0) : False :=
  h.cut 1 1 (by decide) ⟨
    (fun v177 => node277 h v6 v12 v14 v18 v20 v70 v78 v84 v114 v154 v177 v243),
    h.ban 3 1 v78 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 3 1 v78 (by decide),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node279 (h : Rules p [1,1,0,1,1,0,0])
    (v6 : p (0,6) ≠ 0) (v12 : p (0,12) ≠ 0) (v14 : p (0,14) ≠ 0) (v18 : p (0,18) ≠ 0) (v20 : p (0,20) ≠ 0) (v70 : p (3,4) ≠ 0) (v78 : p (3,12) ≠ 0) (v84 : p (3,18) ≠ 0) (v114 : p (5,4) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 4 1 (by decide) ⟨
    (fun v243 => node278 h v6 v12 v14 v18 v20 v70 v78 v84 v114 v154 v243),
    h.ban 6 0 v12 (by decide),
    h.ban 5 0 v12 (by decide),
    h.ban 1 0 v84 (by decide),
    h.ban 3 1 v78 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node280 (h : Rules p [1,1,0,1,1,0,0])
    (v6 : p (0,6) ≠ 0) (v12 : p (0,12) ≠ 0) (v18 : p (0,18) ≠ 0) (v20 : p (0,20) ≠ 0) (v70 : p (3,4) ≠ 0) (v78 : p (3,12) ≠ 0) (v84 : p (3,18) ≠ 0) (v114 : p (5,4) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 6 1 (by decide) ⟨
    (fun q => h.limit 6 [1] (by decide) ⟨q,True.intro⟩),
    h.ban 6 0 v12 (by decide),
    (fun v14 => node279 h v6 v12 v14 v18 v20 v70 v78 v84 v114 v154),
    h.ban 2 1 v78 (by decide),
    h.ban 3 1 v78 (by decide),
    True.intro⟩

private theorem node281 (h : Rules p [1,1,0,1,1,0,0])
    (v6 : p (0,6) ≠ 0) (v12 : p (0,12) ≠ 0) (v18 : p (0,18) ≠ 0) (v20 : p (0,20) ≠ 0) (v70 : p (3,4) ≠ 0) (v84 : p (3,18) ≠ 0) (v114 : p (5,4) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 2 0 (by decide) ⟨
    (fun q => h.limit 2 [0] (by decide) ⟨q,True.intro⟩),
    h.ban 5 0 v12 (by decide),
    h.ban 0 14 v114 (by decide),
    (fun v78 => node280 h v6 v12 v18 v20 v70 v78 v84 v114 v154),
    h.ban 0 0 v154 (by decide),
    h.ban 3 15 v70 (by decide),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node282 (h : Rules p [1,1,0,1,1,0,0])
    (v14 : p (0,14) ≠ 0) (v20 : p (0,20) ≠ 0) (v144 : p (6,12) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 2 8 (by decide) ⟨
    (fun q => h.limit 2 [8] (by decide) ⟨q,True.intro⟩),
    h.ban 5 8 v20 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 1 v144 (by decide),
    h.ban 0 1 v144 (by decide),
    h.ban 4 2 v14 (by decide),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node283 (h : Rules p [1,1,0,1,1,0,0])
    (v14 : p (0,14) ≠ 0) (v20 : p (0,20) ≠ 0) (v34 : p (1,12) ≠ 0) (v70 : p (3,4) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 0 15 (by decide) ⟨
    (fun q => h.limit 0 [15,0] (by decide) ⟨q,v154,True.intro⟩),
    h.ban 2 0 v34 (by decide),
    h.ban 2 15 v70 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 3 15 v70 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    (fun v144 => node282 h v14 v20 v144 v154),
    True.intro⟩

private theorem node284 (h : Rules p [1,1,0,1,1,0,0])
    (v20 : p (0,20) ≠ 0) (v34 : p (1,12) ≠ 0) (v70 : p (3,4) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 6 1 (by decide) ⟨
    (fun q => h.limit 6 [1] (by decide) ⟨q,True.intro⟩),
    h.ban 4 1 v34 (by decide),
    (fun v14 => node283 h v14 v20 v34 v70 v154),
    h.ban 5 1 v34 (by decide),
    h.ban 4 1 v34 (by decide),
    True.intro⟩

private theorem node285 (h : Rules p [1,1,0,1,1,0,0])
    (v6 : p (0,6) ≠ 0) (v18 : p (0,18) ≠ 0) (v20 : p (0,20) ≠ 0) (v70 : p (3,4) ≠ 0) (v84 : p (3,18) ≠ 0) (v114 : p (5,4) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 5 0 (by decide) ⟨
    (fun q => h.limit 5 [0] (by decide) ⟨q,True.intro⟩),
    (fun v12 => node281 h v6 v12 v18 v20 v70 v84 v114 v154),
    h.ban 2 21 v114 (by decide),
    (fun v34 => node284 h v20 v34 v70 v154),
    h.ban 1 0 v84 (by decide),
    h.ban 0 14 v114 (by decide),
    h.ban 0 21 v84 (by decide),
    True.intro⟩

private theorem node286 (h : Rules p [1,1,0,1,1,0,0])
    (v4 : p (0,4) ≠ 0) (v6 : p (0,6) ≠ 0) (v18 : p (0,18) ≠ 0) (v20 : p (0,20) ≠ 0) (v70 : p (3,4) ≠ 0) (v84 : p (3,18) ≠ 0) (v128 : p (5,18) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 4 15 (by decide) ⟨
    (fun v257 => node264 h v4 v70 v84 v128 v154 v257),
    h.ban 5 15 v70 (by decide),
    h.ban 2 14 v70 (by decide),
    h.ban 4 14 v4 (by decide),
    h.ban 3 15 v70 (by decide),
    h.ban 0 7 v70 (by decide),
    (fun v114 => node285 h v6 v18 v20 v70 v84 v114 v154),
    True.intro⟩

private theorem node287 (h : Rules p [1,1,0,1,1,0,0])
    (v20 : p (0,20) ≠ 0) (v144 : p (6,12) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 2 8 (by decide) ⟨
    (fun q => h.limit 2 [8] (by decide) ⟨q,True.intro⟩),
    h.ban 5 8 v20 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 1 v144 (by decide),
    h.ban 0 1 v144 (by decide),
    h.ban 0 1 v144 (by decide),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node288 (h : Rules p [1,1,0,1,1,0,0])
    (v20 : p (0,20) ≠ 0) (v70 : p (3,4) ≠ 0) (v77 : p (3,11) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 0 15 (by decide) ⟨
    (fun q => h.limit 0 [15,0] (by decide) ⟨q,v154,True.intro⟩),
    h.ban 2 0 v77 (by decide),
    h.ban 2 15 v70 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 3 15 v70 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    (fun v144 => node287 h v20 v144 v154),
    True.intro⟩

private theorem node289 (h : Rules p [1,1,0,1,1,0,0])
    (v20 : p (0,20) ≠ 0) (v48 : p (2,4) ≠ 0) (v70 : p (3,4) ≠ 0) (v84 : p (3,18) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 0 14 (by decide) ⟨
    (fun q => h.limit 0 [14,0] (by decide) ⟨q,v154,True.intro⟩),
    (fun v77 => node288 h v20 v70 v77 v154),
    h.ban 0 7 v70 (by decide),
    h.ban 0 21 v84 (by decide),
    h.ban 1 14 v48 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 21 v84 (by decide),
    h.ban 0 21 v84 (by decide),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node290 (h : Rules p [1,1,0,1,1,0,0])
    (v6 : p (0,6) ≠ 0) (v18 : p (0,18) ≠ 0) (v20 : p (0,20) ≠ 0) (v70 : p (3,4) ≠ 0) (v84 : p (3,18) ≠ 0) (v128 : p (5,18) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 6 14 (by decide) ⟨
    (fun q => h.limit 6 [14] (by decide) ⟨q,True.intro⟩),
    (fun v4 => node286 h v4 v6 v18 v20 v70 v84 v128 v154),
    h.ban 5 15 v70 (by decide),
    h.ban 2 14 v70 (by decide),
    (fun v48 => node289 h v20 v48 v70 v84 v154),
    True.intro⟩

private theorem node291 (h : Rules p [1,1,0,1,1,0,0])
    (v18 : p (0,18) ≠ 0) (v20 : p (0,20) ≠ 0) (v70 : p (3,4) ≠ 0) (v84 : p (3,18) ≠ 0) (v128 : p (5,18) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 6 15 (by decide) ⟨
    (fun q => h.limit 6 [15] (by decide) ⟨q,True.intro⟩),
    h.ban 5 15 v70 (by decide),
    (fun v6 => node290 h v6 v18 v20 v70 v84 v128 v154),
    h.ban 2 15 v70 (by decide),
    h.ban 3 15 v70 (by decide),
    True.intro⟩

private theorem node292 (h : Rules p [1,1,0,1,1,0,0])
    (v6 : p (0,6) ≠ 0) (v78 : p (3,12) ≠ 0) (v92 : p (4,4) ≠ 0) (v130 : p (5,20) ≠ 0) (v220 : p (10,0) ≠ 0) : False :=
  h.cut 3 16 (by decide) ⟨
    (fun q => h.limit 3 [16,0] (by decide) ⟨q,v220,True.intro⟩),
    h.ban 5 16 v6 (by decide),
    h.ban 4 16 v6 (by decide),
    h.ban 5 16 v6 (by decide),
    h.ban 3 15 v92 (by decide),
    (fun v94 => h.tri 6 v94 v92 v78 v130 v6),
    h.ban 1 16 v78 (by decide),
    h.ban 0 8 v130 (by decide),
    h.ban 0 8 v130 (by decide),
    True.intro⟩

private theorem node293 (h : Rules p [1,1,0,1,1,0,0])
    (v6 : p (0,6) ≠ 0) (v78 : p (3,12) ≠ 0) (v84 : p (3,18) ≠ 0) (v92 : p (4,4) ≠ 0) (v130 : p (5,20) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 3 0 (by decide) ⟨
    (fun v220 => node292 h v6 v78 v92 v130 v220),
    h.ban 2 0 v78 (by decide),
    h.ban 1 0 v84 (by decide),
    h.ban 0 14 v92 (by decide),
    h.ban 0 21 v84 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node294 (h : Rules p [1,1,0,1,1,0,0])
    (v6 : p (0,6) ≠ 0) (v84 : p (3,18) ≠ 0) (v92 : p (4,4) ≠ 0) (v130 : p (5,20) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 0 15 (by decide) ⟨
    (fun q => h.limit 0 [15,0] (by decide) ⟨q,v154,True.intro⟩),
    (fun v78 => node293 h v6 v78 v84 v92 v130 v154),
    h.ban 3 15 v92 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 1 15 v92 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 8 v130 (by decide),
    True.intro⟩

private theorem node295 (h : Rules p [1,1,0,1,1,0,0])
    (v6 : p (0,6) ≠ 0) (v84 : p (3,18) ≠ 0) (v92 : p (4,4) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 2 15 (by decide) ⟨
    (fun q => h.limit 2 [15] (by decide) ⟨q,True.intro⟩),
    h.ban 3 15 v92 (by decide),
    h.ban 0 7 v92 (by decide),
    h.ban 5 16 v6 (by decide),
    h.ban 3 15 v92 (by decide),
    (fun v130 => node294 h v6 v84 v92 v130 v154),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node296 (h : Rules p [1,1,0,1,1,0,0])
    (v84 : p (3,18) ≠ 0) (v92 : p (4,4) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 6 15 (by decide) ⟨
    (fun q => h.limit 6 [15] (by decide) ⟨q,True.intro⟩),
    h.ban 4 15 v92 (by decide),
    (fun v6 => node295 h v6 v84 v92 v154),
    h.ban 3 15 v92 (by decide),
    h.ban 1 15 v92 (by decide),
    True.intro⟩

private theorem node297 (h : Rules p [1,1,0,1,1,0,0])
    (v18 : p (0,18) ≠ 0) (v20 : p (0,20) ≠ 0) (v84 : p (3,18) ≠ 0) (v128 : p (5,18) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 0 7 (by decide) ⟨
    (fun q => h.limit 0 [7,0] (by decide) ⟨q,v154,True.intro⟩),
    (fun v70 => node291 h v18 v20 v70 v84 v128 v154),
    h.ban 0 0 v154 (by decide),
    (fun v92 => node296 h v84 v92 v154),
    h.ban 3 7 v84 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 21 v84 (by decide),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node298 (h : Rules p [1,1,0,1,1,0,0])
    (v18 : p (0,18) ≠ 0) (v20 : p (0,20) ≠ 0) (v84 : p (3,18) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 4 7 (by decide) ⟨
    (fun v249 => node259 h v18 v84 v154 v249),
    h.ban 5 7 v84 (by decide),
    h.ban 2 6 v84 (by decide),
    h.ban 4 6 v18 (by decide),
    h.ban 3 7 v84 (by decide),
    h.ban 0 21 v84 (by decide),
    (fun v128 => node297 h v18 v20 v84 v128 v154),
    True.intro⟩

private theorem node299 (h : Rules p [1,1,0,1,1,0,0])
    (v62 : p (2,18) ≠ 0) (v76 : p (3,10) ≠ 0) (v84 : p (3,18) ≠ 0) (v92 : p (4,4) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 0 6 (by decide) ⟨
    (fun q => h.limit 0 [6,0] (by decide) ⟨q,v154,True.intro⟩),
    h.ban 2 14 v92 (by decide),
    h.ban 0 21 v84 (by decide),
    h.ban 0 13 v76 (by decide),
    h.ban 1 6 v62 (by decide),
    h.ban 0 21 v84 (by decide),
    h.ban 0 21 v84 (by decide),
    h.ban 1 6 v62 (by decide),
    h.ban 0 21 v84 (by decide),
    True.intro⟩

private theorem node300 (h : Rules p [1,1,0,1,1,0,0])
    (v12 : p (0,12) ≠ 0) (v62 : p (2,18) ≠ 0) (v76 : p (3,10) ≠ 0) (v84 : p (3,18) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 0 14 (by decide) ⟨
    (fun q => h.limit 0 [14,0] (by decide) ⟨q,v154,True.intro⟩),
    h.ban 5 0 v12 (by decide),
    (fun v92 => node299 h v62 v76 v84 v92 v154),
    h.ban 0 21 v84 (by decide),
    h.ban 1 14 v76 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 21 v84 (by decide),
    h.ban 0 21 v84 (by decide),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node301 (h : Rules p [1,1,0,1,1,0,0])
    (v12 : p (0,12) ≠ 0) (v62 : p (2,18) ≠ 0) (v84 : p (3,18) ≠ 0) (v120 : p (5,10) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 5 21 (by decide) ⟨
    (fun q => h.limit 5 [21] (by decide) ⟨q,True.intro⟩),
    h.ban 4 21 v120 (by decide),
    h.ban 3 20 v120 (by decide),
    h.ban 4 0 v12 (by decide),
    h.ban 1 21 v120 (by decide),
    (fun v76 => node300 h v12 v62 v76 v84 v154),
    h.ban 0 20 v120 (by decide),
    True.intro⟩

private theorem node302 (h : Rules p [1,1,0,1,1,0,0])
    (v33 : p (1,11) ≠ 0) (v84 : p (3,18) ≠ 0) (v115 : p (5,5) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 0 14 (by decide) ⟨
    (fun q => h.limit 0 [14,0] (by decide) ⟨q,v154,True.intro⟩),
    h.ban 2 21 v33 (by decide),
    h.ban 1 15 v115 (by decide),
    h.ban 0 21 v84 (by decide),
    h.ban 2 21 v33 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 21 v84 (by decide),
    h.ban 0 21 v84 (by decide),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node303 (h : Rules p [1,1,0,1,1,0,0])
    (v13 : p (0,13) ≠ 0) (v33 : p (1,11) ≠ 0) (v84 : p (3,18) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 2 0 (by decide) ⟨
    (fun q => h.limit 2 [0] (by decide) ⟨q,True.intro⟩),
    h.ban 5 0 v33 (by decide),
    h.ban 2 21 v33 (by decide),
    h.ban 5 1 v13 (by decide),
    h.ban 0 0 v154 (by decide),
    (fun v115 => node302 h v33 v84 v115 v154),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node304 (h : Rules p [1,1,0,1,1,0,0])
    (v33 : p (1,11) ≠ 0) (v84 : p (3,18) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 6 0 (by decide) ⟨
    (fun q => h.limit 6 [0] (by decide) ⟨q,True.intro⟩),
    h.ban 4 0 v33 (by decide),
    (fun v13 => node303 h v13 v33 v84 v154),
    h.ban 5 0 v33 (by decide),
    h.ban 1 0 v84 (by decide),
    True.intro⟩

private theorem node305 (h : Rules p [1,1,0,1,1,0,0])
    (v62 : p (2,18) ≠ 0) (v84 : p (3,18) ≠ 0) (v120 : p (5,10) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 6 21 (by decide) ⟨
    (fun q => h.limit 6 [21] (by decide) ⟨q,True.intro⟩),
    h.ban 4 21 v120 (by decide),
    (fun v12 => node301 h v12 v62 v84 v120 v154),
    (fun v33 => node304 h v33 v84 v154),
    h.ban 1 21 v120 (by decide),
    True.intro⟩

private theorem node306 (h : Rules p [1,1,0,1,1,0,0])
    (v69 : p (3,3) ≠ 0) (v77 : p (3,11) ≠ 0) (v84 : p (3,18) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 0 7 (by decide) ⟨
    (fun q => h.limit 0 [7,0] (by decide) ⟨q,v154,True.intro⟩),
    h.ban 2 14 v69 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 14 v77 (by decide),
    h.ban 3 7 v84 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 21 v84 (by decide),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node307 (h : Rules p [1,1,0,1,1,0,0])
    (v62 : p (2,18) ≠ 0) (v77 : p (3,11) ≠ 0) (v84 : p (3,18) ≠ 0) (v154 : p (7,0) ≠ 0) (v194 : p (8,18) ≠ 0) : False :=
  h.cut 1 7 (by decide) ⟨
    (fun q => h.limit 1 [7,18] (by decide) ⟨q,v194,True.intro⟩),
    h.ban 3 7 v84 (by decide),
    (fun v69 => node306 h v69 v77 v84 v154),
    h.ban 0 21 v84 (by decide),
    h.ban 1 6 v62 (by decide),
    h.ban 3 7 v84 (by decide),
    h.ban 0 21 v84 (by decide),
    True.intro⟩

private theorem node308 (h : Rules p [1,1,0,1,1,0,0])
    (v55 : p (2,11) ≠ 0) (v62 : p (2,18) ≠ 0) (v84 : p (3,18) ≠ 0) (v113 : p (5,3) ≠ 0) (v154 : p (7,0) ≠ 0) (v194 : p (8,18) ≠ 0) : False :=
  h.cut 2 21 (by decide) ⟨
    (fun q => h.limit 2 [21] (by decide) ⟨q,True.intro⟩),
    h.ban 3 21 v55 (by decide),
    h.ban 3 21 v55 (by decide),
    (fun v77 => node307 h v62 v77 v84 v154 v194),
    h.ban 0 21 v84 (by decide),
    h.ban 1 14 v113 (by decide),
    h.ban 0 21 v84 (by decide),
    True.intro⟩

private theorem node309 (h : Rules p [1,1,0,1,1,0,0])
    (v55 : p (2,11) ≠ 0) (v62 : p (2,18) ≠ 0) (v84 : p (3,18) ≠ 0) (v148 : p (6,16) ≠ 0) (v154 : p (7,0) ≠ 0) (v194 : p (8,18) ≠ 0) : False :=
  h.cut 2 20 (by decide) ⟨
    (fun q => h.limit 2 [20] (by decide) ⟨q,True.intro⟩),
    h.ban 3 20 v148 (by decide),
    h.ban 0 12 v148 (by decide),
    h.ban 3 21 v55 (by decide),
    h.ban 0 20 v148 (by decide),
    (fun v113 => node308 h v55 v62 v84 v113 v154 v194),
    h.ban 0 5 v148 (by decide),
    True.intro⟩

private theorem node310 (h : Rules p [1,1,0,1,1,0,0])
    (v10 : p (0,10) ≠ 0) (v62 : p (2,18) ≠ 0) (v84 : p (3,18) ≠ 0) (v148 : p (6,16) ≠ 0) (v154 : p (7,0) ≠ 0) (v194 : p (8,18) ≠ 0) (v261 : p (11,19) ≠ 0) : False :=
  h.cut 4 21 (by decide) ⟨
    (fun q => h.limit 4 [21,19] (by decide) ⟨q,v261,True.intro⟩),
    h.ban 6 20 v10 (by decide),
    h.ban 3 20 v148 (by decide),
    h.ban 1 20 v148 (by decide),
    (fun v55 => node309 h v55 v62 v84 v148 v154 v194),
    h.ban 0 20 v148 (by decide),
    h.ban 0 20 v148 (by decide),
    True.intro⟩

private theorem node311 (h : Rules p [1,1,0,1,1,0,0])
    (v8 : p (0,8) ≠ 0) (v10 : p (0,10) ≠ 0) (v62 : p (2,18) ≠ 0) (v74 : p (3,8) ≠ 0) (v81 : p (3,15) ≠ 0) (v84 : p (3,18) ≠ 0) (v148 : p (6,16) ≠ 0) (v154 : p (7,0) ≠ 0) (v194 : p (8,18) ≠ 0) : False :=
  h.cut 4 19 (by decide) ⟨
    (fun v261 => node310 h v10 v62 v84 v148 v154 v194 v261),
    h.ban 6 19 v10 (by decide),
    h.ban 2 18 v74 (by decide),
    h.ban 4 18 v8 (by decide),
    h.ban 1 19 v81 (by decide),
    h.ban 0 18 v81 (by decide),
    h.ban 0 18 v81 (by decide),
    True.intro⟩

private theorem node312 (h : Rules p [1,1,0,1,1,0,0])
    (v8 : p (0,8) ≠ 0) (v10 : p (0,10) ≠ 0) (v62 : p (2,18) ≠ 0) (v74 : p (3,8) ≠ 0) (v81 : p (3,15) ≠ 0) (v84 : p (3,18) ≠ 0) (v148 : p (6,16) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 1 18 (by decide) ⟨
    (fun v194 => node311 h v8 v10 v62 v74 v81 v84 v148 v154 v194),
    h.ban 4 18 v8 (by decide),
    h.ban 2 3 v81 (by decide),
    h.ban 4 18 v8 (by decide),
    h.ban 4 18 v8 (by decide),
    h.ban 0 18 v81 (by decide),
    h.ban 0 18 v81 (by decide),
    True.intro⟩

private theorem node313 (h : Rules p [1,1,0,1,1,0,0])
    (v1 : p (0,1) ≠ 0) (v67 : p (3,1) ≠ 0) (v74 : p (3,8) ≠ 0) (v251 : p (11,9) ≠ 0) : False :=
  h.cut 4 12 (by decide) ⟨
    (fun q => h.limit 4 [12,9] (by decide) ⟨q,v251,True.intro⟩),
    h.ban 5 12 v67 (by decide),
    h.ban 2 11 v67 (by decide),
    h.ban 4 11 v1 (by decide),
    h.ban 1 12 v74 (by decide),
    h.ban 0 11 v74 (by decide),
    h.ban 0 11 v74 (by decide),
    True.intro⟩

private theorem node314 (h : Rules p [1,1,0,1,1,0,0])
    (v1 : p (0,1) ≠ 0) (v20 : p (0,20) ≠ 0) (v67 : p (3,1) ≠ 0) (v71 : p (3,5) ≠ 0) (v74 : p (3,8) ≠ 0) : False :=
  h.cut 4 9 (by decide) ⟨
    (fun v251 => node313 h v1 v67 v74 v251),
    h.ban 6 8 v20 (by decide),
    h.ban 5 8 v20 (by decide),
    h.ban 4 8 v20 (by decide),
    h.ban 1 9 v71 (by decide),
    h.ban 0 8 v71 (by decide),
    h.ban 0 8 v71 (by decide),
    True.intro⟩

private theorem node315 (h : Rules p [1,1,0,1,1,0,0])
    (v1 : p (0,1) ≠ 0) (v7 : p (0,7) ≠ 0) (v20 : p (0,20) ≠ 0) (v67 : p (3,1) ≠ 0) (v74 : p (3,8) ≠ 0) (v138 : p (6,6) ≠ 0) : False :=
  h.cut 2 16 (by decide) ⟨
    (fun q => h.limit 2 [16] (by decide) ⟨q,True.intro⟩),
    h.ban 4 17 v7 (by decide),
    (fun v71 => node314 h v1 v20 v67 v71 v74),
    h.ban 5 17 v7 (by decide),
    h.ban 4 17 v7 (by decide),
    h.ban 0 9 v138 (by decide),
    h.ban 0 9 v138 (by decide),
    True.intro⟩

private theorem node316 (h : Rules p [1,1,0,1,1,0,0])
    (v1 : p (0,1) ≠ 0) (v7 : p (0,7) ≠ 0) (v20 : p (0,20) ≠ 0) (v52 : p (2,8) ≠ 0) (v67 : p (3,1) ≠ 0) (v74 : p (3,8) ≠ 0) : False :=
  h.cut 2 17 (by decide) ⟨
    (fun q => h.limit 2 [17] (by decide) ⟨q,True.intro⟩),
    h.ban 4 18 v52 (by decide),
    h.ban 5 17 v7 (by decide),
    h.ban 2 18 v74 (by decide),
    h.ban 1 18 v52 (by decide),
    h.ban 4 11 v1 (by decide),
    (fun v138 => node315 h v1 v7 v20 v67 v74 v138),
    True.intro⟩

private theorem node317 (h : Rules p [1,1,0,1,1,0,0])
    (v10 : p (0,10) ≠ 0) (v12 : p (0,12) ≠ 0) (v148 : p (6,16) ≠ 0) (v251 : p (11,9) ≠ 0) : False :=
  h.cut 4 21 (by decide) ⟨
    (fun q => h.limit 4 [21,9] (by decide) ⟨q,v251,True.intro⟩),
    h.ban 6 20 v10 (by decide),
    h.ban 3 20 v148 (by decide),
    h.ban 1 20 v148 (by decide),
    h.ban 4 0 v12 (by decide),
    h.ban 0 20 v148 (by decide),
    h.ban 0 20 v148 (by decide),
    True.intro⟩

private theorem node318 (h : Rules p [1,1,0,1,1,0,0])
    (v10 : p (0,10) ≠ 0) (v57 : p (2,13) ≠ 0) (v84 : p (3,18) ≠ 0) (v148 : p (6,16) ≠ 0) (v251 : p (11,9) ≠ 0) : False :=
  h.cut 6 0 (by decide) ⟨
    (fun q => h.limit 6 [0] (by decide) ⟨q,True.intro⟩),
    (fun v12 => node317 h v10 v12 v148 v251),
    h.ban 4 1 v57 (by decide),
    h.ban 4 1 v57 (by decide),
    h.ban 1 0 v84 (by decide),
    True.intro⟩

private theorem node319 (h : Rules p [1,1,0,1,1,0,0])
    (v10 : p (0,10) ≠ 0) (v15 : p (0,15) ≠ 0) (v79 : p (3,13) ≠ 0) (v84 : p (3,18) ≠ 0) (v86 : p (3,20) ≠ 0) (v148 : p (6,16) ≠ 0) (v251 : p (11,9) ≠ 0) : False :=
  h.cut 4 2 (by decide) ⟨
    (fun q => h.limit 4 [2,9] (by decide) ⟨q,v251,True.intro⟩),
    h.ban 6 2 v15 (by decide),
    h.ban 2 1 v79 (by decide),
    (fun v57 => node318 h v10 v57 v84 v148 v251),
    h.ban 4 3 v15 (by decide),
    h.ban 0 16 v79 (by decide),
    h.ban 0 1 v86 (by decide),
    True.intro⟩

private theorem node320 (h : Rules p [1,1,0,1,1,0,0])
    (v0 : p (0,0) ≠ 0) (v10 : p (0,10) ≠ 0) (v15 : p (0,15) ≠ 0) (v20 : p (0,20) ≠ 0) (v71 : p (3,5) ≠ 0) (v79 : p (3,13) ≠ 0) (v84 : p (3,18) ≠ 0) (v86 : p (3,20) ≠ 0) (v148 : p (6,16) ≠ 0) : False :=
  h.cut 4 9 (by decide) ⟨
    (fun v251 => node319 h v10 v15 v79 v84 v86 v148 v251),
    h.ban 6 8 v20 (by decide),
    h.ban 5 8 v20 (by decide),
    h.ban 4 8 v20 (by decide),
    h.ban 4 10 v0 (by decide),
    h.ban 0 1 v86 (by decide),
    h.ban 0 8 v71 (by decide),
    True.intro⟩

private theorem node321 (h : Rules p [1,1,0,1,1,0,0])
    (v0 : p (0,0) ≠ 0) (v7 : p (0,7) ≠ 0) (v10 : p (0,10) ≠ 0) (v15 : p (0,15) ≠ 0) (v20 : p (0,20) ≠ 0) (v79 : p (3,13) ≠ 0) (v84 : p (3,18) ≠ 0) (v86 : p (3,20) ≠ 0) (v138 : p (6,6) ≠ 0) (v148 : p (6,16) ≠ 0) : False :=
  h.cut 2 16 (by decide) ⟨
    (fun q => h.limit 2 [16] (by decide) ⟨q,True.intro⟩),
    h.ban 4 17 v7 (by decide),
    (fun v71 => node320 h v0 v10 v15 v20 v71 v79 v84 v86 v148),
    h.ban 5 17 v7 (by decide),
    h.ban 4 17 v7 (by decide),
    h.ban 4 10 v0 (by decide),
    h.ban 0 9 v138 (by decide),
    True.intro⟩

private theorem node322 (h : Rules p [1,1,0,1,1,0,0])
    (v0 : p (0,0) ≠ 0) (v7 : p (0,7) ≠ 0) (v10 : p (0,10) ≠ 0) (v15 : p (0,15) ≠ 0) (v20 : p (0,20) ≠ 0) (v79 : p (3,13) ≠ 0) (v84 : p (3,18) ≠ 0) (v138 : p (6,6) ≠ 0) (v148 : p (6,16) ≠ 0) : False :=
  h.cut 2 9 (by decide) ⟨
    (fun q => h.limit 2 [9] (by decide) ⟨q,True.intro⟩),
    h.ban 4 10 v0 (by decide),
    (fun v86 => node321 h v0 v7 v10 v15 v20 v79 v84 v86 v138 v148),
    h.ban 5 10 v0 (by decide),
    h.ban 4 10 v0 (by decide),
    h.ban 4 3 v15 (by decide),
    h.ban 0 2 v138 (by decide),
    True.intro⟩

private theorem node323 (h : Rules p [1,1,0,1,1,0,0])
    (v0 : p (0,0) ≠ 0) (v7 : p (0,7) ≠ 0) (v10 : p (0,10) ≠ 0) (v15 : p (0,15) ≠ 0) (v20 : p (0,20) ≠ 0) (v52 : p (2,8) ≠ 0) (v81 : p (3,15) ≠ 0) (v84 : p (3,18) ≠ 0) (v138 : p (6,6) ≠ 0) (v148 : p (6,16) ≠ 0) : False :=
  h.cut 2 2 (by decide) ⟨
    (fun q => h.limit 2 [2] (by decide) ⟨q,True.intro⟩),
    h.ban 4 3 v15 (by decide),
    (fun v79 => node322 h v0 v7 v10 v15 v20 v79 v84 v138 v148),
    h.ban 2 3 v81 (by decide),
    h.ban 4 3 v15 (by decide),
    h.ban 1 18 v52 (by decide),
    h.ban 0 2 v138 (by decide),
    True.intro⟩

private theorem node324 (h : Rules p [1,1,0,1,1,0,0])
    (v0 : p (0,0) ≠ 0) (v7 : p (0,7) ≠ 0) (v10 : p (0,10) ≠ 0) (v15 : p (0,15) ≠ 0) (v20 : p (0,20) ≠ 0) (v45 : p (2,1) ≠ 0) (v52 : p (2,8) ≠ 0) (v74 : p (3,8) ≠ 0) (v81 : p (3,15) ≠ 0) (v84 : p (3,18) ≠ 0) (v148 : p (6,16) ≠ 0) : False :=
  h.cut 2 17 (by decide) ⟨
    (fun q => h.limit 2 [17] (by decide) ⟨q,True.intro⟩),
    h.ban 4 18 v52 (by decide),
    h.ban 5 17 v7 (by decide),
    h.ban 2 18 v74 (by decide),
    h.ban 1 18 v52 (by decide),
    h.ban 1 11 v45 (by decide),
    (fun v138 => node323 h v0 v7 v10 v15 v20 v52 v81 v84 v138 v148),
    True.intro⟩

private theorem node325 (h : Rules p [1,1,0,1,1,0,0])
    (v7 : p (0,7) ≠ 0) (v10 : p (0,10) ≠ 0) (v15 : p (0,15) ≠ 0) (v20 : p (0,20) ≠ 0) (v45 : p (2,1) ≠ 0) (v52 : p (2,8) ≠ 0) (v74 : p (3,8) ≠ 0) (v81 : p (3,15) ≠ 0) (v84 : p (3,18) ≠ 0) (v148 : p (6,16) ≠ 0) : False :=
  h.cut 6 10 (by decide) ⟨
    (fun q => h.limit 6 [10] (by decide) ⟨q,True.intro⟩),
    (fun v0 => node324 h v0 v7 v10 v15 v20 v45 v52 v74 v81 v84 v148),
    h.ban 4 11 v45 (by decide),
    h.ban 4 11 v45 (by decide),
    h.ban 4 11 v45 (by decide),
    True.intro⟩

private theorem node326 (h : Rules p [1,1,0,1,1,0,0])
    (v7 : p (0,7) ≠ 0) (v10 : p (0,10) ≠ 0) (v15 : p (0,15) ≠ 0) (v20 : p (0,20) ≠ 0) (v52 : p (2,8) ≠ 0) (v67 : p (3,1) ≠ 0) (v74 : p (3,8) ≠ 0) (v81 : p (3,15) ≠ 0) (v84 : p (3,18) ≠ 0) (v148 : p (6,16) ≠ 0) : False :=
  h.cut 6 11 (by decide) ⟨
    (fun q => h.limit 6 [11] (by decide) ⟨q,True.intro⟩),
    (fun v1 => node316 h v1 v7 v20 v52 v67 v74),
    h.ban 5 12 v67 (by decide),
    h.ban 2 11 v67 (by decide),
    (fun v45 => node325 h v7 v10 v15 v20 v45 v52 v74 v81 v84 v148),
    True.intro⟩

private theorem node327 (h : Rules p [1,1,0,1,1,0,0])
    (v10 : p (0,10) ≠ 0) (v15 : p (0,15) ≠ 0) (v20 : p (0,20) ≠ 0) (v52 : p (2,8) ≠ 0) (v67 : p (3,1) ≠ 0) (v74 : p (3,8) ≠ 0) (v81 : p (3,15) ≠ 0) (v84 : p (3,18) ≠ 0) (v148 : p (6,16) ≠ 0) : False :=
  h.cut 6 17 (by decide) ⟨
    (fun q => h.limit 6 [17] (by decide) ⟨q,True.intro⟩),
    (fun v7 => node326 h v7 v10 v15 v20 v52 v67 v74 v81 v84 v148),
    h.ban 4 18 v52 (by decide),
    h.ban 4 18 v52 (by decide),
    h.ban 4 18 v52 (by decide),
    True.intro⟩

private theorem node328 (h : Rules p [1,1,0,1,1,0,0])
    (v10 : p (0,10) ≠ 0) (v15 : p (0,15) ≠ 0) (v20 : p (0,20) ≠ 0) (v62 : p (2,18) ≠ 0) (v67 : p (3,1) ≠ 0) (v74 : p (3,8) ≠ 0) (v81 : p (3,15) ≠ 0) (v84 : p (3,18) ≠ 0) (v148 : p (6,16) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 6 18 (by decide) ⟨
    (fun q => h.limit 6 [18] (by decide) ⟨q,True.intro⟩),
    (fun v8 => node312 h v8 v10 v62 v74 v81 v84 v148 v154),
    h.ban 6 19 v10 (by decide),
    h.ban 2 18 v74 (by decide),
    (fun v52 => node327 h v10 v15 v20 v52 v67 v74 v81 v84 v148),
    True.intro⟩

private theorem node329 (h : Rules p [1,1,0,1,1,0,0])
    (v10 : p (0,10) ≠ 0) (v15 : p (0,15) ≠ 0) (v17 : p (0,17) ≠ 0) (v20 : p (0,20) ≠ 0) (v62 : p (2,18) ≠ 0) (v74 : p (3,8) ≠ 0) (v81 : p (3,15) ≠ 0) (v84 : p (3,18) ≠ 0) (v148 : p (6,16) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 0 4 (by decide) ⟨
    (fun q => h.limit 0 [4,0] (by decide) ⟨q,v154,True.intro⟩),
    (fun v67 => node328 h v10 v15 v20 v62 v67 v74 v81 v84 v148 v154),
    h.ban 4 5 v17 (by decide),
    h.ban 0 11 v74 (by decide),
    h.ban 4 5 v17 (by decide),
    h.ban 0 12 v148 (by decide),
    h.ban 0 19 v148 (by decide),
    h.ban 0 18 v81 (by decide),
    h.ban 0 5 v148 (by decide),
    True.intro⟩

private theorem node330 (h : Rules p [1,1,0,1,1,0,0])
    (v10 : p (0,10) ≠ 0) (v15 : p (0,15) ≠ 0) (v17 : p (0,17) ≠ 0) (v20 : p (0,20) ≠ 0) (v62 : p (2,18) ≠ 0) (v81 : p (3,15) ≠ 0) (v84 : p (3,18) ≠ 0) (v148 : p (6,16) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 2 19 (by decide) ⟨
    (fun q => h.limit 2 [19] (by decide) ⟨q,True.intro⟩),
    h.ban 4 20 v10 (by decide),
    (fun v74 => node329 h v10 v15 v17 v20 v62 v74 v81 v84 v148 v154),
    h.ban 0 12 v148 (by decide),
    h.ban 0 12 v148 (by decide),
    h.ban 0 12 v148 (by decide),
    h.ban 0 12 v148 (by decide),
    True.intro⟩

private theorem node331 (h : Rules p [1,1,0,1,1,0,0])
    (v20 : p (0,20) ≠ 0) (v71 : p (3,5) ≠ 0) (v242 : p (11,0) ≠ 0) : False :=
  h.cut 4 9 (by decide) ⟨
    (fun q => h.limit 4 [9,0] (by decide) ⟨q,v242,True.intro⟩),
    h.ban 6 8 v20 (by decide),
    h.ban 5 8 v20 (by decide),
    h.ban 4 8 v20 (by decide),
    h.ban 1 9 v71 (by decide),
    h.ban 0 8 v71 (by decide),
    h.ban 0 8 v71 (by decide),
    True.intro⟩

private theorem node332 (h : Rules p [1,1,0,1,1,0,0])
    (v7 : p (0,7) ≠ 0) (v20 : p (0,20) ≠ 0) (v138 : p (6,6) ≠ 0) (v242 : p (11,0) ≠ 0) : False :=
  h.cut 2 16 (by decide) ⟨
    (fun q => h.limit 2 [16] (by decide) ⟨q,True.intro⟩),
    h.ban 4 17 v7 (by decide),
    (fun v71 => node331 h v20 v71 v242),
    h.ban 5 17 v7 (by decide),
    h.ban 4 17 v7 (by decide),
    h.ban 0 9 v138 (by decide),
    h.ban 0 9 v138 (by decide),
    True.intro⟩

private theorem node333 (h : Rules p [1,1,0,1,1,0,0])
    (v7 : p (0,7) ≠ 0) (v20 : p (0,20) ≠ 0) (v52 : p (2,8) ≠ 0) (v111 : p (5,1) ≠ 0) (v242 : p (11,0) ≠ 0) : False :=
  h.cut 2 17 (by decide) ⟨
    (fun q => h.limit 2 [17] (by decide) ⟨q,True.intro⟩),
    h.ban 4 18 v52 (by decide),
    h.ban 5 17 v7 (by decide),
    h.ban 3 18 v52 (by decide),
    h.ban 1 18 v52 (by decide),
    h.ban 1 11 v111 (by decide),
    (fun v138 => node332 h v7 v20 v138 v242),
    True.intro⟩

private theorem node334 (h : Rules p [1,1,0,1,1,0,0])
    (v7 : p (0,7) ≠ 0) (v20 : p (0,20) ≠ 0) (v31 : p (1,9) ≠ 0) (v52 : p (2,8) ≠ 0) (v81 : p (3,15) ≠ 0) (v242 : p (11,0) ≠ 0) : False :=
  h.cut 2 18 (by decide) ⟨
    (fun q => h.limit 2 [18] (by decide) ⟨q,True.intro⟩),
    h.ban 5 19 v31 (by decide),
    h.ban 3 18 v52 (by decide),
    h.ban 2 19 v31 (by decide),
    h.ban 0 18 v81 (by decide),
    (fun v111 => node333 h v7 v20 v52 v111 v242),
    h.ban 0 18 v81 (by decide),
    True.intro⟩

private theorem node335 (h : Rules p [1,1,0,1,1,0,0])
    (v20 : p (0,20) ≠ 0) (v31 : p (1,9) ≠ 0) (v52 : p (2,8) ≠ 0) (v81 : p (3,15) ≠ 0) (v242 : p (11,0) ≠ 0) : False :=
  h.cut 6 17 (by decide) ⟨
    (fun q => h.limit 6 [17] (by decide) ⟨q,True.intro⟩),
    (fun v7 => node334 h v7 v20 v31 v52 v81 v242),
    h.ban 4 18 v52 (by decide),
    h.ban 4 18 v52 (by decide),
    h.ban 4 18 v52 (by decide),
    True.intro⟩

private theorem node336 (h : Rules p [1,1,0,1,1,0,0])
    (v20 : p (0,20) ≠ 0) (v31 : p (1,9) ≠ 0) (v81 : p (3,15) ≠ 0) (v242 : p (11,0) ≠ 0) : False :=
  h.cut 4 19 (by decide) ⟨
    (fun q => h.limit 4 [19,0] (by decide) ⟨q,v242,True.intro⟩),
    h.ban 5 19 v31 (by decide),
    h.ban 5 19 v31 (by decide),
    (fun v52 => node335 h v20 v31 v52 v81 v242),
    h.ban 1 19 v81 (by decide),
    h.ban 0 18 v81 (by decide),
    h.ban 0 18 v81 (by decide),
    True.intro⟩

private theorem node337 (h : Rules p [1,1,0,1,1,0,0])
    (v11 : p (0,11) ≠ 0) (v20 : p (0,20) ≠ 0) (v81 : p (3,15) ≠ 0) (v148 : p (6,16) ≠ 0) (v242 : p (11,0) ≠ 0) : False :=
  h.cut 4 20 (by decide) ⟨
    (fun q => h.limit 4 [20,0] (by decide) ⟨q,v242,True.intro⟩),
    h.ban 6 20 v11 (by decide),
    (fun v31 => node336 h v20 v31 v81 v242),
    h.ban 1 19 v81 (by decide),
    h.ban 1 20 v148 (by decide),
    h.ban 0 12 v148 (by decide),
    h.ban 0 19 v148 (by decide),
    True.intro⟩

private theorem node338 (h : Rules p [1,1,0,1,1,0,0])
    (v11 : p (0,11) ≠ 0) (v20 : p (0,20) ≠ 0) (v81 : p (3,15) ≠ 0) (v84 : p (3,18) ≠ 0) (v148 : p (6,16) ≠ 0) : False :=
  h.cut 4 0 (by decide) ⟨
    (fun v242 => node337 h v11 v20 v81 v148 v242),
    h.ban 6 21 v11 (by decide),
    h.ban 5 21 v11 (by decide),
    h.ban 4 21 v11 (by decide),
    h.ban 1 0 v84 (by decide),
    h.ban 0 21 v84 (by decide),
    h.ban 0 21 v84 (by decide),
    True.intro⟩

private theorem node339 (h : Rules p [1,1,0,1,1,0,0])
    (v15 : p (0,15) ≠ 0) (v17 : p (0,17) ≠ 0) (v20 : p (0,20) ≠ 0) (v62 : p (2,18) ≠ 0) (v81 : p (3,15) ≠ 0) (v84 : p (3,18) ≠ 0) (v148 : p (6,16) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 6 20 (by decide) ⟨
    (fun q => h.limit 6 [20] (by decide) ⟨q,True.intro⟩),
    (fun v10 => node330 h v10 v15 v17 v20 v62 v81 v84 v148 v154),
    (fun v11 => node338 h v11 v20 v81 v84 v148),
    h.ban 3 20 v148 (by decide),
    h.ban 1 20 v148 (by decide),
    True.intro⟩

private theorem node340 (h : Rules p [1,1,0,1,1,0,0])
    (v17 : p (0,17) ≠ 0) (v62 : p (2,18) ≠ 0) (v66 : p (3,0) ≠ 0) (v148 : p (6,16) ≠ 0) (v177 : p (8,1) ≠ 0) : False :=
  h.cut 1 5 (by decide) ⟨
    (fun q => h.limit 1 [5,1] (by decide) ⟨q,v177,True.intro⟩),
    h.ban 4 6 v62 (by decide),
    h.ban 2 11 v66 (by decide),
    h.ban 4 5 v17 (by decide),
    h.ban 4 5 v17 (by decide),
    h.ban 1 6 v62 (by decide),
    h.ban 0 5 v148 (by decide),
    True.intro⟩

private theorem node341 (h : Rules p [1,1,0,1,1,0,0])
    (v17 : p (0,17) ≠ 0) (v59 : p (2,15) ≠ 0) (v62 : p (2,18) ≠ 0) (v81 : p (3,15) ≠ 0) (v148 : p (6,16) ≠ 0) (v177 : p (8,1) ≠ 0) : False :=
  h.cut 1 4 (by decide) ⟨
    (fun q => h.limit 1 [4,1] (by decide) ⟨q,v177,True.intro⟩),
    h.ban 4 5 v17 (by decide),
    (fun v66 => node340 h v17 v62 v66 v148 v177),
    h.ban 0 18 v81 (by decide),
    h.ban 1 3 v59 (by decide),
    h.ban 4 5 v17 (by decide),
    h.ban 0 18 v81 (by decide),
    True.intro⟩

private theorem node342 (h : Rules p [1,1,0,1,1,0,0])
    (v14 : p (0,14) ≠ 0) (v17 : p (0,17) ≠ 0) (v59 : p (2,15) ≠ 0) (v62 : p (2,18) ≠ 0) (v81 : p (3,15) ≠ 0) (v148 : p (6,16) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 1 1 (by decide) ⟨
    (fun v177 => node341 h v17 v59 v62 v81 v148 v177),
    h.ban 4 2 v14 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 4 2 v14 (by decide),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node343 (h : Rules p [1,1,0,1,1,0,0])
    (v17 : p (0,17) ≠ 0) (v59 : p (2,15) ≠ 0) (v62 : p (2,18) ≠ 0) (v81 : p (3,15) ≠ 0) (v148 : p (6,16) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 6 2 (by decide) ⟨
    (fun q => h.limit 6 [2] (by decide) ⟨q,True.intro⟩),
    (fun v14 => node342 h v14 v17 v59 v62 v81 v148 v154),
    h.ban 4 3 v59 (by decide),
    h.ban 4 3 v59 (by decide),
    h.ban 4 3 v59 (by decide),
    True.intro⟩

private theorem node344 (h : Rules p [1,1,0,1,1,0,0])
    (v17 : p (0,17) ≠ 0) (v20 : p (0,20) ≠ 0) (v62 : p (2,18) ≠ 0) (v81 : p (3,15) ≠ 0) (v84 : p (3,18) ≠ 0) (v148 : p (6,16) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 6 3 (by decide) ⟨
    (fun q => h.limit 6 [3] (by decide) ⟨q,True.intro⟩),
    (fun v15 => node339 h v15 v17 v20 v62 v81 v84 v148 v154),
    h.ban 6 4 v17 (by decide),
    h.ban 2 3 v81 (by decide),
    (fun v59 => node343 h v17 v59 v62 v81 v148 v154),
    True.intro⟩

private theorem node345 (h : Rules p [1,1,0,1,1,0,0])
    (v17 : p (0,17) ≠ 0) (v20 : p (0,20) ≠ 0) (v62 : p (2,18) ≠ 0) (v84 : p (3,18) ≠ 0) (v148 : p (6,16) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 2 4 (by decide) ⟨
    (fun q => h.limit 2 [4] (by decide) ⟨q,True.intro⟩),
    h.ban 4 5 v17 (by decide),
    (fun v81 => node344 h v17 v20 v62 v81 v84 v148 v154),
    h.ban 5 5 v17 (by decide),
    h.ban 4 5 v17 (by decide),
    h.ban 0 19 v148 (by decide),
    h.ban 0 19 v148 (by decide),
    True.intro⟩

private theorem node346 (h : Rules p [1,1,0,1,1,0,0])
    (v17 : p (0,17) ≠ 0) (v20 : p (0,20) ≠ 0) (v62 : p (2,18) ≠ 0) (v84 : p (3,18) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 2 5 (by decide) ⟨
    (fun q => h.limit 2 [5] (by decide) ⟨q,True.intro⟩),
    h.ban 4 6 v62 (by decide),
    h.ban 5 5 v17 (by decide),
    h.ban 2 6 v84 (by decide),
    h.ban 1 6 v62 (by decide),
    (fun v120 => node305 h v62 v84 v120 v154),
    (fun v148 => node345 h v17 v20 v62 v84 v148 v154),
    True.intro⟩

private theorem node347 (h : Rules p [1,1,0,1,1,0,0])
    (v20 : p (0,20) ≠ 0) (v62 : p (2,18) ≠ 0) (v84 : p (3,18) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 6 5 (by decide) ⟨
    (fun q => h.limit 6 [5] (by decide) ⟨q,True.intro⟩),
    (fun v17 => node346 h v17 v20 v62 v84 v154),
    h.ban 4 6 v62 (by decide),
    h.ban 4 6 v62 (by decide),
    h.ban 4 6 v62 (by decide),
    True.intro⟩

private theorem node348 (h : Rules p [1,1,0,1,1,0,0])
    (v20 : p (0,20) ≠ 0) (v84 : p (3,18) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 6 6 (by decide) ⟨
    (fun q => h.limit 6 [6] (by decide) ⟨q,True.intro⟩),
    (fun v18 => node298 h v18 v20 v84 v154),
    h.ban 5 7 v84 (by decide),
    h.ban 2 6 v84 (by decide),
    (fun v62 => node347 h v20 v62 v84 v154),
    True.intro⟩

private theorem node349 (h : Rules p [1,1,0,1,1,0,0])
    (v84 : p (3,18) ≠ 0) (v154 : p (7,0) ≠ 0) : False :=
  h.cut 6 7 (by decide) ⟨
    (fun q => h.limit 6 [7] (by decide) ⟨q,True.intro⟩),
    h.ban 5 7 v84 (by decide),
    (fun v20 => node348 h v20 v84 v154),
    h.ban 2 7 v84 (by decide),
    h.ban 3 7 v84 (by decide),
    True.intro⟩

private theorem node350 (h : Rules p [1,1,0,1,1,0,0])
    (v154 : p (7,0) ≠ 0) : False :=
  h.cut 2 7 (by decide) ⟨
    (fun q => h.limit 2 [7] (by decide) ⟨q,True.intro⟩),
    (fun v41 => node235 h v41 v154),
    (fun v84 => node349 h v84 v154),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    h.ban 0 0 v154 (by decide),
    True.intro⟩

private theorem node351 (h : Rules p [2,0,0,2,1,1,0])
    (v13 : p (0,13) ≠ 0) (v142 : p (6,10) ≠ 0) (v242 : p (11,0) ≠ 0) : False :=
  h.cut 1 0 (by decide) ⟨
    (fun q => h.limit 1 [0] (by decide) ⟨q,True.intro⟩),
    h.ban 4 0 v242 (by decide),
    h.ban 0 21 v142 (by decide),
    h.ban 4 0 v242 (by decide),
    h.ban 4 0 v242 (by decide),
    h.ban 4 1 v13 (by decide),
    h.ban 0 14 v142 (by decide),
    True.intro⟩

private theorem node352 (h : Rules p [2,0,0,2,1,1,0])
    (v11 : p (0,11) ≠ 0) (v13 : p (0,13) ≠ 0) (v115 : p (5,5) ≠ 0) (v242 : p (11,0) ≠ 0) (v264 : p (12,0) ≠ 0) : False :=
  h.cut 2 21 (by decide) ⟨
    (fun q => h.limit 2 [21] (by decide) ⟨q,True.intro⟩),
    h.ban 4 0 v242 (by decide),
    h.ban 5 21 v11 (by decide),
    h.ban 5 0 v264 (by decide),
    h.ban 4 0 v242 (by decide),
    h.ban 1 15 v115 (by decide),
    (fun v142 => node351 h v13 v142 v242),
    True.intro⟩

private theorem node353 (h : Rules p [2,0,0,2,1,1,0])
    (v11 : p (0,11) ≠ 0) (v143 : p (6,11) ≠ 0) (v242 : p (11,0) ≠ 0) (v264 : p (12,0) ≠ 0) : False :=
  h.cut 2 21 (by decide) ⟨
    (fun q => h.limit 2 [21] (by decide) ⟨q,True.intro⟩),
    h.ban 4 0 v242 (by decide),
    h.ban 5 21 v11 (by decide),
    h.ban 5 0 v264 (by decide),
    h.ban 4 0 v242 (by decide),
    h.ban 0 14 v143 (by decide),
    h.ban 0 14 v143 (by decide),
    True.intro⟩

private theorem node354 (h : Rules p [2,0,0,2,1,1,0])
    (v11 : p (0,11) ≠ 0) (v13 : p (0,13) ≠ 0) (v242 : p (11,0) ≠ 0) (v264 : p (12,0) ≠ 0) : False :=
  h.cut 2 0 (by decide) ⟨
    (fun q => h.limit 2 [0] (by decide) ⟨q,True.intro⟩),
    h.ban 4 1 v13 (by decide),
    h.ban 5 0 v264 (by decide),
    h.ban 5 1 v13 (by decide),
    h.ban 4 1 v13 (by decide),
    (fun v115 => node352 h v11 v13 v115 v242 v264),
    (fun v143 => node353 h v11 v143 v242 v264),
    True.intro⟩

private theorem node355 (h : Rules p [2,0,0,2,1,1,0])
    (v11 : p (0,11) ≠ 0) (v84 : p (3,18) ≠ 0) (v242 : p (11,0) ≠ 0) : False :=
  h.cut 1 21 (by decide) ⟨
    (fun q => h.limit 1 [21] (by decide) ⟨q,True.intro⟩),
    h.ban 4 0 v242 (by decide),
    h.ban 2 6 v84 (by decide),
    h.ban 4 21 v11 (by decide),
    h.ban 4 21 v11 (by decide),
    h.ban 4 0 v242 (by decide),
    h.ban 0 21 v84 (by decide),
    True.intro⟩

private theorem node356 (h : Rules p [2,0,0,2,1,1,0])
    (v11 : p (0,11) ≠ 0) (v13 : p (0,13) ≠ 0) (v77 : p (3,11) ≠ 0) (v242 : p (11,0) ≠ 0) : False :=
  h.cut 1 0 (by decide) ⟨
    (fun q => h.limit 1 [0] (by decide) ⟨q,True.intro⟩),
    h.ban 4 0 v242 (by decide),
    (fun v84 => node355 h v11 v84 v242),
    h.ban 4 0 v242 (by decide),
    h.ban 4 0 v242 (by decide),
    h.ban 4 1 v13 (by decide),
    h.ban 0 14 v77 (by decide),
    True.intro⟩

private theorem node357 (h : Rules p [2,0,0,2,1,1,0])
    (v11 : p (0,11) ≠ 0) (v13 : p (0,13) ≠ 0) (v242 : p (11,0) ≠ 0) : False :=
  h.cut 5 0 (by decide) ⟨
    (fun v264 => node354 h v11 v13 v242 v264),
    h.ban 4 0 v242 (by decide),
    h.ban 4 0 v242 (by decide),
    h.ban 4 1 v13 (by decide),
    h.ban 4 0 v242 (by decide),
    (fun v77 => node356 h v11 v13 v77 v242),
    h.ban 4 0 v242 (by decide),
    True.intro⟩

private theorem node358 (h : Rules p [2,0,0,2,1,1,0])
    (v11 : p (0,11) ≠ 0) (v84 : p (3,18) ≠ 0) (v242 : p (11,0) ≠ 0) : False :=
  h.cut 1 21 (by decide) ⟨
    (fun q => h.limit 1 [21] (by decide) ⟨q,True.intro⟩),
    h.ban 4 0 v242 (by decide),
    h.ban 2 6 v84 (by decide),
    h.ban 4 21 v11 (by decide),
    h.ban 4 21 v11 (by decide),
    h.ban 4 0 v242 (by decide),
    h.ban 0 21 v84 (by decide),
    True.intro⟩

private theorem node359 (h : Rules p [2,0,0,2,1,1,0])
    (v11 : p (0,11) ≠ 0) (v34 : p (1,12) ≠ 0) (v242 : p (11,0) ≠ 0) : False :=
  h.cut 1 0 (by decide) ⟨
    (fun q => h.limit 1 [0] (by decide) ⟨q,True.intro⟩),
    h.ban 4 0 v242 (by decide),
    (fun v84 => node358 h v11 v84 v242),
    h.ban 4 0 v242 (by decide),
    h.ban 4 0 v242 (by decide),
    h.ban 3 0 v34 (by decide),
    h.ban 3 0 v34 (by decide),
    True.intro⟩

private theorem node360 (h : Rules p [2,0,0,2,1,1,0])
    (v11 : p (0,11) ≠ 0) (v242 : p (11,0) ≠ 0) : False :=
  h.cut 6 0 (by decide) ⟨
    (fun q => h.limit 6 [0] (by decide) ⟨q,True.intro⟩),
    h.ban 4 0 v242 (by decide),
    (fun v13 => node357 h v11 v13 v242),
    (fun v34 => node359 h v11 v34 v242),
    h.ban 4 0 v242 (by decide),
    True.intro⟩

private theorem node361 (h : Rules p [2,0,0,2,1,1,0])
    (v242 : p (11,0) ≠ 0) : False :=
  h.cut 6 21 (by decide) ⟨
    (fun q => h.limit 6 [21] (by decide) ⟨q,True.intro⟩),
    (fun v11 => node360 h v11 v242),
    h.ban 4 0 v242 (by decide),
    h.ban 4 0 v242 (by decide),
    h.ban 4 0 v242 (by decide),
    True.intro⟩

private theorem node362 (h : Rules p [4,0,0,2,0,0,0])
    (v8 : p (0,8) ≠ 0) (v79 : p (3,13) ≠ 0) (v81 : p (3,15) ≠ 0) : False :=
  h.cut 1 18 (by decide) ⟨
    (fun q => h.limit 1 [18] (by decide) ⟨q,True.intro⟩),
    h.ban 4 18 v8 (by decide),
    h.ban 2 2 v79 (by decide),
    h.ban 4 18 v8 (by decide),
    h.ban 1 17 v79 (by decide),
    h.ban 0 18 v81 (by decide),
    h.ban 0 18 v81 (by decide),
    True.intro⟩

private theorem node363 (h : Rules p [4,0,0,2,0,0,0])
    (v8 : p (0,8) ≠ 0) (v17 : p (0,17) ≠ 0) (v79 : p (3,13) ≠ 0) (v120 : p (5,10) ≠ 0) (v133 : p (6,1) ≠ 0) : False :=
  h.cut 2 4 (by decide) ⟨
    (fun q => h.limit 2 [4] (by decide) ⟨q,True.intro⟩),
    h.ban 4 5 v17 (by decide),
    (fun v81 => node362 h v8 v79 v81),
    h.ban 1 20 v120 (by decide),
    h.ban 4 5 v17 (by decide),
    h.ban 1 20 v120 (by decide),
    h.ban 0 4 v133 (by decide),
    True.intro⟩

private theorem node364 (h : Rules p [4,0,0,2,0,0,0])
    (v2 : p (0,2) ≠ 0) (v8 : p (0,8) ≠ 0) (v17 : p (0,17) ≠ 0) (v62 : p (2,18) ≠ 0) (v79 : p (3,13) ≠ 0) (v120 : p (5,10) ≠ 0) : False :=
  h.cut 1 5 (by decide) ⟨
    (fun q => h.limit 1 [5] (by decide) ⟨q,True.intro⟩),
    h.ban 4 6 v62 (by decide),
    h.ban 5 12 v2 (by decide),
    h.ban 4 5 v17 (by decide),
    h.ban 4 5 v17 (by decide),
    h.ban 1 6 v62 (by decide),
    (fun v133 => node363 h v8 v17 v79 v120 v133),
    True.intro⟩

private theorem node365 (h : Rules p [4,0,0,2,0,0,0])
    (v8 : p (0,8) ≠ 0) (v17 : p (0,17) ≠ 0) (v47 : p (2,3) ≠ 0) (v62 : p (2,18) ≠ 0) (v79 : p (3,13) ≠ 0) (v120 : p (5,10) ≠ 0) : False :=
  h.cut 6 12 (by decide) ⟨
    (fun q => h.limit 6 [12] (by decide) ⟨q,True.intro⟩),
    (fun v2 => node364 h v2 v8 v17 v62 v79 v120),
    h.ban 4 13 v47 (by decide),
    h.ban 4 13 v47 (by decide),
    h.ban 4 13 v47 (by decide),
    True.intro⟩

private theorem node366 (h : Rules p [4,0,0,2,0,0,0])
    (v5 : p (0,5) ≠ 0) (v8 : p (0,8) ≠ 0) (v17 : p (0,17) ≠ 0) (v62 : p (2,18) ≠ 0) (v69 : p (3,3) ≠ 0) (v76 : p (3,10) ≠ 0) (v79 : p (3,13) ≠ 0) (v120 : p (5,10) ≠ 0) : False :=
  h.cut 4 14 (by decide) ⟨
    (fun q => h.limit 4 [14] (by decide) ⟨q,True.intro⟩),
    h.ban 6 14 v5 (by decide),
    h.ban 2 13 v69 (by decide),
    (fun v47 => node365 h v8 v17 v47 v62 v79 v120),
    h.ban 4 15 v5 (by decide),
    h.ban 0 13 v76 (by decide),
    h.ban 0 13 v76 (by decide),
    True.intro⟩

private theorem node367 (h : Rules p [4,0,0,2,0,0,0])
    (v5 : p (0,5) ≠ 0) (v17 : p (0,17) ≠ 0) (v28 : p (1,6) ≠ 0) (v62 : p (2,18) ≠ 0) (v69 : p (3,3) ≠ 0) (v76 : p (3,10) ≠ 0) (v79 : p (3,13) ≠ 0) (v120 : p (5,10) ≠ 0) : False :=
  h.cut 6 17 (by decide) ⟨
    (fun q => h.limit 6 [17] (by decide) ⟨q,True.intro⟩),
    h.ban 4 17 v28 (by decide),
    (fun v8 => node366 h v5 v8 v17 v62 v69 v76 v79 v120),
    h.ban 5 17 v28 (by decide),
    h.ban 1 17 v79 (by decide),
    True.intro⟩

private theorem node368 (h : Rules p [4,0,0,2,0,0,0])
    (v5 : p (0,5) ≠ 0) (v17 : p (0,17) ≠ 0) (v62 : p (2,18) ≠ 0) (v69 : p (3,3) ≠ 0) (v76 : p (3,10) ≠ 0) (v79 : p (3,13) ≠ 0) (v115 : p (5,5) ≠ 0) (v120 : p (5,10) ≠ 0) (v130 : p (5,20) ≠ 0) : False :=
  h.cut 5 16 (by decide) ⟨
    (fun q => h.limit 5 [16] (by decide) ⟨q,True.intro⟩),
    h.ban 4 16 v115 (by decide),
    h.ban 3 15 v115 (by decide),
    (fun v28 => node367 h v5 v17 v28 v62 v69 v76 v79 v120),
    h.ban 1 16 v115 (by decide),
    h.ban 0 8 v130 (by decide),
    h.ban 0 15 v115 (by decide),
    True.intro⟩

private theorem node369 (h : Rules p [4,0,0,2,0,0,0])
    (v5 : p (0,5) ≠ 0) (v62 : p (2,18) ≠ 0) (v69 : p (3,3) ≠ 0) (v76 : p (3,10) ≠ 0) (v79 : p (3,13) ≠ 0) (v115 : p (5,5) ≠ 0) (v120 : p (5,10) ≠ 0) (v130 : p (5,20) ≠ 0) : False :=
  h.cut 6 5 (by decide) ⟨
    (fun q => h.limit 6 [5] (by decide) ⟨q,True.intro⟩),
    (fun v17 => node368 h v5 v17 v62 v69 v76 v79 v115 v120 v130),
    h.ban 4 6 v62 (by decide),
    h.ban 2 5 v120 (by decide),
    h.ban 4 6 v62 (by decide),
    True.intro⟩

private theorem node370 (h : Rules p [4,0,0,2,0,0,0])
    (v5 : p (0,5) ≠ 0) (v69 : p (3,3) ≠ 0) (v76 : p (3,10) ≠ 0) (v79 : p (3,13) ≠ 0) (v84 : p (3,18) ≠ 0) (v115 : p (5,5) ≠ 0) (v120 : p (5,10) ≠ 0) (v130 : p (5,20) ≠ 0) : False :=
  h.cut 4 7 (by decide) ⟨
    (fun q => h.limit 4 [7] (by decide) ⟨q,True.intro⟩),
    h.ban 5 7 v84 (by decide),
    h.ban 2 6 v84 (by decide),
    (fun v62 => node369 h v5 v62 v69 v76 v79 v115 v120 v130),
    h.ban 3 7 v84 (by decide),
    h.ban 0 21 v84 (by decide),
    h.ban 0 6 v69 (by decide),
    True.intro⟩

private theorem node371 (h : Rules p [4,0,0,2,0,0,0])
    (v5 : p (0,5) ≠ 0) (v76 : p (3,10) ≠ 0) (v79 : p (3,13) ≠ 0) (v84 : p (3,18) ≠ 0) (v115 : p (5,5) ≠ 0) (v120 : p (5,10) ≠ 0) (v130 : p (5,20) ≠ 0) : False :=
  h.cut 2 14 (by decide) ⟨
    (fun q => h.limit 2 [14] (by decide) ⟨q,True.intro⟩),
    h.ban 4 15 v5 (by decide),
    (fun v69 => node370 h v5 v69 v76 v79 v84 v115 v120 v130),
    h.ban 3 15 v115 (by decide),
    h.ban 1 15 v115 (by decide),
    h.ban 3 7 v84 (by decide),
    h.ban 0 21 v84 (by decide),
    True.intro⟩

private theorem node372 (h : Rules p [4,0,0,2,0,0,0])
    (v5 : p (0,5) ≠ 0) (v12 : p (0,12) ≠ 0) (v76 : p (3,10) ≠ 0) (v79 : p (3,13) ≠ 0) (v84 : p (3,18) ≠ 0) (v115 : p (5,5) ≠ 0) (v130 : p (5,20) ≠ 0) : False :=
  h.cut 1 21 (by decide) ⟨
    (fun q => h.limit 1 [21] (by decide) ⟨q,True.intro⟩),
    h.ban 4 0 v12 (by decide),
    h.ban 2 6 v84 (by decide),
    h.ban 0 13 v76 (by decide),
    (fun v120 => node371 h v5 v76 v79 v84 v115 v120 v130),
    h.ban 4 0 v12 (by decide),
    h.ban 0 21 v84 (by decide),
    True.intro⟩

private theorem node373 (h : Rules p [4,0,0,2,0,0,0])
    (v5 : p (0,5) ≠ 0) (v12 : p (0,12) ≠ 0) (v79 : p (3,13) ≠ 0) (v84 : p (3,18) ≠ 0) (v115 : p (5,5) ≠ 0) (v130 : p (5,20) ≠ 0) (v220 : p (10,0) ≠ 0) : False :=
  h.cut 2 21 (by decide) ⟨
    (fun q => h.limit 2 [21] (by decide) ⟨q,True.intro⟩),
    h.ban 4 0 v12 (by decide),
    (fun v76 => node372 h v5 v12 v76 v79 v84 v115 v130),
    h.ban 3 0 v220 (by decide),
    h.ban 3 0 v220 (by decide),
    h.ban 1 15 v115 (by decide),
    h.ban 0 21 v84 (by decide),
    True.intro⟩

private theorem node374 (h : Rules p [4,0,0,2,0,0,0])
    (v5 : p (0,5) ≠ 0) (v12 : p (0,12) ≠ 0) (v20 : p (0,20) ≠ 0) (v79 : p (3,13) ≠ 0) (v84 : p (3,18) ≠ 0) (v86 : p (3,20) ≠ 0) (v115 : p (5,5) ≠ 0) (v220 : p (10,0) ≠ 0) : False :=
  h.cut 4 9 (by decide) ⟨
    (fun q => h.limit 4 [9] (by decide) ⟨q,True.intro⟩),
    h.ban 6 8 v20 (by decide),
    h.ban 5 8 v20 (by decide),
    h.ban 4 8 v20 (by decide),
    h.ban 3 9 v86 (by decide),
    h.ban 0 1 v86 (by decide),
    (fun v130 => node373 h v5 v12 v79 v84 v115 v130 v220),
    True.intro⟩

private theorem node375 (h : Rules p [4,0,0,2,0,0,0])
    (v5 : p (0,5) ≠ 0) (v12 : p (0,12) ≠ 0) (v20 : p (0,20) ≠ 0) (v57 : p (2,13) ≠ 0) (v79 : p (3,13) ≠ 0) (v84 : p (3,18) ≠ 0) (v115 : p (5,5) ≠ 0) (v220 : p (10,0) ≠ 0) : False :=
  h.cut 1 2 (by decide) ⟨
    (fun q => h.limit 1 [2] (by decide) ⟨q,True.intro⟩),
    h.ban 4 2 v57 (by decide),
    (fun v86 => node374 h v5 v12 v20 v79 v84 v86 v115 v220),
    h.ban 3 1 v57 (by decide),
    h.ban 1 1 v57 (by decide),
    h.ban 3 2 v79 (by decide),
    h.ban 0 16 v79 (by decide),
    True.intro⟩

private theorem node376 (h : Rules p [4,0,0,2,0,0,0])
    (v5 : p (0,5) ≠ 0) (v12 : p (0,12) ≠ 0) (v20 : p (0,20) ≠ 0) (v57 : p (2,13) ≠ 0) (v84 : p (3,18) ≠ 0) (v115 : p (5,5) ≠ 0) (v220 : p (10,0) ≠ 0) : False :=
  h.cut 2 1 (by decide) ⟨
    (fun q => h.limit 2 [1] (by decide) ⟨q,True.intro⟩),
    h.ban 3 1 v57 (by decide),
    h.ban 3 1 v57 (by decide),
    (fun v79 => node375 h v5 v12 v20 v57 v79 v84 v115 v220),
    h.ban 3 1 v57 (by decide),
    h.ban 1 16 v115 (by decide),
    h.ban 3 1 v57 (by decide),
    True.intro⟩

private theorem node377 (h : Rules p [4,0,0,2,0,0,0])
    (v5 : p (0,5) ≠ 0) (v12 : p (0,12) ≠ 0) (v57 : p (2,13) ≠ 0) (v84 : p (3,18) ≠ 0) (v115 : p (5,5) ≠ 0) (v220 : p (10,0) ≠ 0) : False :=
  h.cut 6 7 (by decide) ⟨
    (fun q => h.limit 6 [7] (by decide) ⟨q,True.intro⟩),
    h.ban 5 7 v84 (by decide),
    (fun v20 => node376 h v5 v12 v20 v57 v84 v115 v220),
    h.ban 2 7 v84 (by decide),
    h.ban 3 7 v84 (by decide),
    True.intro⟩

private theorem node378 (h : Rules p [4,0,0,2,0,0,0])
    (v5 : p (0,5) ≠ 0) (v12 : p (0,12) ≠ 0) (v57 : p (2,13) ≠ 0) (v115 : p (5,5) ≠ 0) (v220 : p (10,0) ≠ 0) : False :=
  h.cut 1 0 (by decide) ⟨
    (fun q => h.limit 1 [0] (by decide) ⟨q,True.intro⟩),
    h.ban 3 0 v220 (by decide),
    (fun v84 => node377 h v5 v12 v57 v84 v115 v220),
    h.ban 3 0 v220 (by decide),
    h.ban 4 0 v12 (by decide),
    h.ban 3 0 v220 (by decide),
    h.ban 3 0 v220 (by decide),
    True.intro⟩

private theorem node379 (h : Rules p [4,0,0,2,0,0,0])
    (v12 : p (0,12) ≠ 0) (v57 : p (2,13) ≠ 0) (v115 : p (5,5) ≠ 0) (v220 : p (10,0) ≠ 0) : False :=
  h.cut 6 15 (by decide) ⟨
    (fun q => h.limit 6 [15] (by decide) ⟨q,True.intro⟩),
    (fun v5 => node378 h v5 v12 v57 v115 v220),
    h.ban 4 16 v115 (by decide),
    h.ban 3 15 v115 (by decide),
    h.ban 1 15 v115 (by decide),
    True.intro⟩

private theorem node380 (h : Rules p [4,0,0,2,0,0,0])
    (v12 : p (0,12) ≠ 0) (v57 : p (2,13) ≠ 0) (v220 : p (10,0) ≠ 0) : False :=
  h.cut 2 0 (by decide) ⟨
    (fun q => h.limit 2 [0] (by decide) ⟨q,True.intro⟩),
    h.ban 3 0 v220 (by decide),
    h.ban 3 0 v220 (by decide),
    h.ban 3 1 v57 (by decide),
    h.ban 3 0 v220 (by decide),
    (fun v115 => node379 h v12 v57 v115 v220),
    h.ban 3 0 v220 (by decide),
    True.intro⟩

private theorem node381 (h : Rules p [4,0,0,2,0,0,0])
    (v12 : p (0,12) ≠ 0) (v220 : p (10,0) ≠ 0) : False :=
  h.cut 4 1 (by decide) ⟨
    (fun q => h.limit 4 [1] (by decide) ⟨q,True.intro⟩),
    h.ban 6 0 v12 (by decide),
    h.ban 3 0 v220 (by decide),
    h.ban 3 0 v220 (by decide),
    (fun v57 => node380 h v12 v57 v220),
    h.ban 3 0 v220 (by decide),
    h.ban 3 0 v220 (by decide),
    True.intro⟩

private theorem node382 (h : Rules p [4,0,0,2,0,0,0])
    (v15 : p (0,15) ≠ 0) (v17 : p (0,17) ≠ 0) (v118 : p (5,8) ≠ 0) : False :=
  h.cut 5 4 (by decide) ⟨
    (fun q => h.limit 5 [4] (by decide) ⟨q,True.intro⟩),
    h.ban 6 3 v15 (by decide),
    h.ban 5 3 v15 (by decide),
    h.ban 4 5 v17 (by decide),
    h.ban 4 5 v17 (by decide),
    h.ban 0 18 v118 (by decide),
    h.ban 0 18 v118 (by decide),
    True.intro⟩

private theorem node383 (h : Rules p [4,0,0,2,0,0,0])
    (v8 : p (0,8) ≠ 0) (v15 : p (0,15) ≠ 0) (v17 : p (0,17) ≠ 0) (v79 : p (3,13) ≠ 0) (v138 : p (6,6) ≠ 0) : False :=
  h.cut 1 18 (by decide) ⟨
    (fun q => h.limit 1 [18] (by decide) ⟨q,True.intro⟩),
    h.ban 4 18 v8 (by decide),
    h.ban 2 2 v79 (by decide),
    h.ban 4 18 v8 (by decide),
    h.ban 1 17 v79 (by decide),
    (fun v118 => node382 h v15 v17 v118),
    h.ban 0 10 v138 (by decide),
    True.intro⟩

private theorem node384 (h : Rules p [4,0,0,2,0,0,0])
    (v1 : p (0,1) ≠ 0) (v8 : p (0,8) ≠ 0) (v15 : p (0,15) ≠ 0) (v17 : p (0,17) ≠ 0) (v28 : p (1,6) ≠ 0) (v79 : p (3,13) ≠ 0) : False :=
  h.cut 2 17 (by decide) ⟨
    (fun q => h.limit 2 [17] (by decide) ⟨q,True.intro⟩),
    h.ban 5 17 v28 (by decide),
    h.ban 2 16 v28 (by decide),
    h.ban 5 18 v8 (by decide),
    h.ban 4 18 v8 (by decide),
    h.ban 4 11 v1 (by decide),
    (fun v138 => node383 h v8 v15 v17 v79 v138),
    True.intro⟩

private theorem node385 (h : Rules p [4,0,0,2,0,0,0])
    (v1 : p (0,1) ≠ 0) (v15 : p (0,15) ≠ 0) (v17 : p (0,17) ≠ 0) (v28 : p (1,6) ≠ 0) (v79 : p (3,13) ≠ 0) : False :=
  h.cut 6 17 (by decide) ⟨
    (fun q => h.limit 6 [17] (by decide) ⟨q,True.intro⟩),
    h.ban 4 17 v28 (by decide),
    (fun v8 => node384 h v1 v8 v15 v17 v28 v79),
    h.ban 5 17 v28 (by decide),
    h.ban 1 17 v79 (by decide),
    True.intro⟩

private theorem node386 (h : Rules p [4,0,0,2,0,0,0])
    (v1 : p (0,1) ≠ 0) (v15 : p (0,15) ≠ 0) (v17 : p (0,17) ≠ 0) (v79 : p (3,13) ≠ 0) (v115 : p (5,5) ≠ 0) (v130 : p (5,20) ≠ 0) : False :=
  h.cut 5 16 (by decide) ⟨
    (fun q => h.limit 5 [16] (by decide) ⟨q,True.intro⟩),
    h.ban 4 16 v115 (by decide),
    h.ban 3 15 v115 (by decide),
    (fun v28 => node385 h v1 v15 v17 v28 v79),
    h.ban 1 16 v115 (by decide),
    h.ban 0 8 v130 (by decide),
    h.ban 0 15 v115 (by decide),
    True.intro⟩

private theorem node387 (h : Rules p [4,0,0,2,0,0,0])
    (v1 : p (0,1) ≠ 0) (v15 : p (0,15) ≠ 0) (v62 : p (2,18) ≠ 0) (v79 : p (3,13) ≠ 0) (v115 : p (5,5) ≠ 0) (v120 : p (5,10) ≠ 0) (v130 : p (5,20) ≠ 0) : False :=
  h.cut 6 5 (by decide) ⟨
    (fun q => h.limit 6 [5] (by decide) ⟨q,True.intro⟩),
    (fun v17 => node386 h v1 v15 v17 v79 v115 v130),
    h.ban 4 6 v62 (by decide),
    h.ban 2 5 v120 (by decide),
    h.ban 4 6 v62 (by decide),
    True.intro⟩

private theorem node388 (h : Rules p [4,0,0,2,0,0,0])
    (v1 : p (0,1) ≠ 0) (v15 : p (0,15) ≠ 0) (v69 : p (3,3) ≠ 0) (v79 : p (3,13) ≠ 0) (v84 : p (3,18) ≠ 0) (v115 : p (5,5) ≠ 0) (v120 : p (5,10) ≠ 0) (v130 : p (5,20) ≠ 0) : False :=
  h.cut 4 7 (by decide) ⟨
    (fun q => h.limit 4 [7] (by decide) ⟨q,True.intro⟩),
    h.ban 5 7 v84 (by decide),
    h.ban 2 6 v84 (by decide),
    (fun v62 => node387 h v1 v15 v62 v79 v115 v120 v130),
    h.ban 3 7 v84 (by decide),
    h.ban 0 21 v84 (by decide),
    h.ban 0 6 v69 (by decide),
    True.intro⟩

private theorem node389 (h : Rules p [4,0,0,2,0,0,0])
    (v1 : p (0,1) ≠ 0) (v5 : p (0,5) ≠ 0) (v15 : p (0,15) ≠ 0) (v79 : p (3,13) ≠ 0) (v84 : p (3,18) ≠ 0) (v115 : p (5,5) ≠ 0) (v120 : p (5,10) ≠ 0) (v130 : p (5,20) ≠ 0) : False :=
  h.cut 2 14 (by decide) ⟨
    (fun q => h.limit 2 [14] (by decide) ⟨q,True.intro⟩),
    h.ban 4 15 v5 (by decide),
    (fun v69 => node388 h v1 v15 v69 v79 v84 v115 v120 v130),
    h.ban 3 15 v115 (by decide),
    h.ban 1 15 v115 (by decide),
    h.ban 3 7 v84 (by decide),
    h.ban 0 21 v84 (by decide),
    True.intro⟩

private theorem node390 (h : Rules p [4,0,0,2,0,0,0])
    (v5 : p (0,5) ≠ 0) (v15 : p (0,15) ≠ 0) (v43 : p (1,21) ≠ 0) (v79 : p (3,13) ≠ 0) (v84 : p (3,18) ≠ 0) (v115 : p (5,5) ≠ 0) (v120 : p (5,10) ≠ 0) (v130 : p (5,20) ≠ 0) : False :=
  h.cut 6 10 (by decide) ⟨
    (fun q => h.limit 6 [10] (by decide) ⟨q,True.intro⟩),
    h.ban 4 10 v43 (by decide),
    (fun v1 => node389 h v1 v5 v15 v79 v84 v115 v120 v130),
    h.ban 5 10 v43 (by decide),
    h.ban 4 10 v43 (by decide),
    True.intro⟩

private theorem node391 (h : Rules p [4,0,0,2,0,0,0])
    (v5 : p (0,5) ≠ 0) (v15 : p (0,15) ≠ 0) (v20 : p (0,20) ≠ 0) (v79 : p (3,13) ≠ 0) (v84 : p (3,18) ≠ 0) (v115 : p (5,5) ≠ 0) (v120 : p (5,10) ≠ 0) (v123 : p (5,13) ≠ 0) (v130 : p (5,20) ≠ 0) : False :=
  h.cut 5 9 (by decide) ⟨
    (fun q => h.limit 5 [9] (by decide) ⟨q,True.intro⟩),
    h.ban 6 8 v20 (by decide),
    h.ban 5 8 v20 (by decide),
    (fun v43 => node390 h v5 v15 v43 v79 v84 v115 v120 v130),
    h.ban 1 9 v130 (by decide),
    h.ban 0 1 v123 (by decide),
    h.ban 0 1 v123 (by decide),
    True.intro⟩

private theorem node392 (h : Rules p [4,0,0,2,0,0,0])
    (v5 : p (0,5) ≠ 0) (v15 : p (0,15) ≠ 0) (v20 : p (0,20) ≠ 0) (v79 : p (3,13) ≠ 0) (v84 : p (3,18) ≠ 0) (v115 : p (5,5) ≠ 0) (v120 : p (5,10) ≠ 0) (v123 : p (5,13) ≠ 0) : False :=
  h.cut 1 8 (by decide) ⟨
    (fun q => h.limit 1 [8] (by decide) ⟨q,True.intro⟩),
    h.ban 4 8 v20 (by decide),
    h.ban 3 15 v115 (by decide),
    h.ban 2 7 v84 (by decide),
    h.ban 3 7 v84 (by decide),
    (fun v130 => node391 h v5 v15 v20 v79 v84 v115 v120 v123 v130),
    h.ban 0 15 v115 (by decide),
    True.intro⟩

private theorem node393 (h : Rules p [4,0,0,2,0,0,0])
    (v5 : p (0,5) ≠ 0) (v15 : p (0,15) ≠ 0) (v20 : p (0,20) ≠ 0) (v33 : p (1,11) ≠ 0) (v79 : p (3,13) ≠ 0) (v84 : p (3,18) ≠ 0) (v115 : p (5,5) ≠ 0) (v123 : p (5,13) ≠ 0) : False :=
  h.cut 1 21 (by decide) ⟨
    (fun q => h.limit 1 [21] (by decide) ⟨q,True.intro⟩),
    h.ban 3 21 v33 (by decide),
    h.ban 2 6 v84 (by decide),
    h.ban 3 21 v33 (by decide),
    (fun v120 => node392 h v5 v15 v20 v79 v84 v115 v120 v123),
    h.ban 3 21 v33 (by decide),
    h.ban 3 21 v33 (by decide),
    True.intro⟩

private theorem node394 (h : Rules p [4,0,0,2,0,0,0])
    (v5 : p (0,5) ≠ 0) (v13 : p (0,13) ≠ 0) (v20 : p (0,20) ≠ 0) (v33 : p (1,11) ≠ 0) (v79 : p (3,13) ≠ 0) (v84 : p (3,18) ≠ 0) (v115 : p (5,5) ≠ 0) (v123 : p (5,13) ≠ 0) : False :=
  h.cut 6 2 (by decide) ⟨
    (fun q => h.limit 6 [2] (by decide) ⟨q,True.intro⟩),
    h.ban 6 1 v13 (by decide),
    (fun v15 => node393 h v5 v15 v20 v33 v79 v84 v115 v123),
    h.ban 2 2 v79 (by decide),
    h.ban 1 2 v123 (by decide),
    True.intro⟩

private theorem node395 (h : Rules p [4,0,0,2,0,0,0])
    (v5 : p (0,5) ≠ 0) (v13 : p (0,13) ≠ 0) (v20 : p (0,20) ≠ 0) (v33 : p (1,11) ≠ 0) (v84 : p (3,18) ≠ 0) (v115 : p (5,5) ≠ 0) (v123 : p (5,13) ≠ 0) : False :=
  h.cut 2 1 (by decide) ⟨
    (fun q => h.limit 2 [1] (by decide) ⟨q,True.intro⟩),
    h.ban 5 1 v13 (by decide),
    h.ban 5 1 v13 (by decide),
    (fun v79 => node394 h v5 v13 v20 v33 v79 v84 v115 v123),
    h.ban 0 1 v123 (by decide),
    h.ban 1 16 v115 (by decide),
    h.ban 0 15 v115 (by decide),
    True.intro⟩

private theorem node396 (h : Rules p [4,0,0,2,0,0,0])
    (v5 : p (0,5) ≠ 0) (v13 : p (0,13) ≠ 0) (v20 : p (0,20) ≠ 0) (v33 : p (1,11) ≠ 0) (v84 : p (3,18) ≠ 0) (v115 : p (5,5) ≠ 0) (v220 : p (10,0) ≠ 0) : False :=
  h.cut 1 1 (by decide) ⟨
    (fun q => h.limit 1 [1] (by decide) ⟨q,True.intro⟩),
    h.ban 4 1 v13 (by decide),
    h.ban 2 7 v84 (by decide),
    h.ban 3 0 v220 (by decide),
    h.ban 3 0 v220 (by decide),
    (fun v123 => node395 h v5 v13 v20 v33 v84 v115 v123),
    h.ban 0 15 v115 (by decide),
    True.intro⟩

private theorem node397 (h : Rules p [4,0,0,2,0,0,0])
    (v5 : p (0,5) ≠ 0) (v13 : p (0,13) ≠ 0) (v33 : p (1,11) ≠ 0) (v84 : p (3,18) ≠ 0) (v115 : p (5,5) ≠ 0) (v220 : p (10,0) ≠ 0) : False :=
  h.cut 6 7 (by decide) ⟨
    (fun q => h.limit 6 [7] (by decide) ⟨q,True.intro⟩),
    h.ban 5 7 v84 (by decide),
    (fun v20 => node396 h v5 v13 v20 v33 v84 v115 v220),
    h.ban 2 7 v84 (by decide),
    h.ban 3 7 v84 (by decide),
    True.intro⟩

private theorem node398 (h : Rules p [4,0,0,2,0,0,0])
    (v5 : p (0,5) ≠ 0) (v13 : p (0,13) ≠ 0) (v33 : p (1,11) ≠ 0) (v115 : p (5,5) ≠ 0) (v220 : p (10,0) ≠ 0) : False :=
  h.cut 1 0 (by decide) ⟨
    (fun q => h.limit 1 [0] (by decide) ⟨q,True.intro⟩),
    h.ban 3 0 v220 (by decide),
    (fun v84 => node397 h v5 v13 v33 v84 v115 v220),
    h.ban 3 0 v220 (by decide),
    h.ban 3 21 v33 (by decide),
    h.ban 3 0 v220 (by decide),
    h.ban 3 0 v220 (by decide),
    True.intro⟩

private theorem node399 (h : Rules p [4,0,0,2,0,0,0])
    (v13 : p (0,13) ≠ 0) (v33 : p (1,11) ≠ 0) (v115 : p (5,5) ≠ 0) (v220 : p (10,0) ≠ 0) : False :=
  h.cut 6 15 (by decide) ⟨
    (fun q => h.limit 6 [15] (by decide) ⟨q,True.intro⟩),
    (fun v5 => node398 h v5 v13 v33 v115 v220),
    h.ban 4 16 v115 (by decide),
    h.ban 3 15 v115 (by decide),
    h.ban 1 15 v115 (by decide),
    True.intro⟩

private theorem node400 (h : Rules p [4,0,0,2,0,0,0])
    (v13 : p (0,13) ≠ 0) (v33 : p (1,11) ≠ 0) (v220 : p (10,0) ≠ 0) : False :=
  h.cut 2 0 (by decide) ⟨
    (fun q => h.limit 2 [0] (by decide) ⟨q,True.intro⟩),
    h.ban 3 0 v220 (by decide),
    h.ban 3 0 v220 (by decide),
    h.ban 5 1 v13 (by decide),
    h.ban 3 0 v220 (by decide),
    (fun v115 => node399 h v13 v33 v115 v220),
    h.ban 3 0 v220 (by decide),
    True.intro⟩

private theorem node401 (h : Rules p [4,0,0,2,0,0,0])
    (v13 : p (0,13) ≠ 0) (v220 : p (10,0) ≠ 0) : False :=
  h.cut 5 0 (by decide) ⟨
    (fun q => h.limit 5 [0] (by decide) ⟨q,True.intro⟩),
    h.ban 6 0 v13 (by decide),
    (fun v33 => node400 h v13 v33 v220),
    h.ban 3 0 v220 (by decide),
    h.ban 3 0 v220 (by decide),
    h.ban 3 0 v220 (by decide),
    h.ban 3 0 v220 (by decide),
    True.intro⟩

private theorem node402 (h : Rules p [4,0,0,2,0,0,0])
    (v220 : p (10,0) ≠ 0) : False :=
  h.cut 6 0 (by decide) ⟨
    (fun q => h.limit 6 [0] (by decide) ⟨q,True.intro⟩),
    (fun v12 => node381 h v12 v220),
    (fun v13 => node401 h v13 v220),
    h.ban 3 0 v220 (by decide),
    h.ban 3 0 v220 (by decide),
    True.intro⟩

theorem solve0 (h : Rules p [0,0,0,2,2,2,0]) (v220 : p (10,0) ≠ 0) : False := node16 h v220

theorem solve1 (h : Rules p [0,1,1,0,0,0,0]) (v176 : p (8,0) ≠ 0) : False := node113 h v176

theorem solve2 (h : Rules p [1,0,0,0,0,0,1]) (v154 : p (7,0) ≠ 0) : False := node143 h v154

theorem solve3 (h : Rules p [1,0,1,1,0,1,0]) (v154 : p (7,0) ≠ 0) : False := node228 h v154

theorem solve4 (h : Rules p [1,1,0,1,1,0,0]) (v154 : p (7,0) ≠ 0) : False := node350 h v154

theorem solve5 (h : Rules p [2,0,0,2,1,1,0]) (v242 : p (11,0) ≠ 0) : False := node361 h v242

theorem solve6 (h : Rules p [4,0,0,2,0,0,0]) (v220 : p (10,0) ≠ 0) : False := node402 h v220

lemma Rules.shift (h : Rules p z) (t : Idx) : Rules (fun v => p (v.1,t+v.2)) z := by
  constructor
  · intro k hk i
    have hh := h.hit k hk (t+i)
    interval_cases k <;> simpa [line,row,add_assoc] using hh
  · intro k hk
    exact (Equiv.sum_comp (Equiv.addLeft t) (fun i => p (k+7,i))).trans (h.cap k hk)
  · intro i
    simpa [add_assoc] using h.tri (t+i)

lemma Rules.pin (h : Rules p z) (k : ℕ) (hk : k < 7 ∧ z[k]?.getD 0 ≠ 0)
    (solve : ∀ {q : V → ℕ}, Rules q z → q (k+7,0) ≠ 0 → False) : False := by
  have he : ∃ t, p (k+7,t) ≠ 0 := by
    by_contra! hno
    exact hk.2 ((h.cap k hk.1).symm.trans (sum_eq_zero (fun i _ => hno i)))
  obtain ⟨t,ht⟩ := he
  exact solve (h.shift t) (by simpa using ht)

private lemma slack_cases (a b c d e f g : ℕ)
    (eq1 : b+c+d+2*g = 2)
    (eq2 : a+b+3*c+2*e+3*g = 4)
    (eq3 : a+3*b+c+2*f+3*g = 4) :
    [a,b,c,d,e,f,g] = [0,0,0,2,2,2,0] ∨
    [a,b,c,d,e,f,g] = [0,1,1,0,0,0,0] ∨
    [a,b,c,d,e,f,g] = [1,0,0,0,0,0,1] ∨
    [a,b,c,d,e,f,g] = [1,0,1,1,0,1,0] ∨
    [a,b,c,d,e,f,g] = [1,1,0,1,1,0,0] ∨
    [a,b,c,d,e,f,g] = [2,0,0,2,1,1,0] ∨
    [a,b,c,d,e,f,g] = [4,0,0,2,0,0,0] := by
  simp only [List.cons.injEq, and_true]
  by_cases hg : 0 < g
  · right; right; left; omega
  by_cases hb : 0 < b
  · by_cases hc : 0 < c
    · right; left; omega
    · right; right; right; right; left; omega
  by_cases hc : 0 < c
  · right; right; right; left; omega
  by_cases he : e = 0
  · right; right; right; right; right; right; omega
  by_cases he' : e = 1
  · right; right; right; right; right; left; omega
  left; omega

def total (p : V → ℕ) (k : ℕ) := ∑ i : Idx, p (k,i)

private lemma cycle (k : ℕ) (j : Idx) :
    ∑ i : Idx, p (k,i+j) = total p k :=
  Equiv.sum_comp (Equiv.addRight j) (fun i => p (k,i))

theorem central_bound
    (hit : ∀ k, k < 7 → ∀ i, ((line k i).map p).sum = 1)
    (tri : ∀ i : Idx, p (4,i) ≠ 0 → p (4,i+20) ≠ 0 → p (3,i+6) ≠ 0 →
      p (5,i+14) ≠ 0 → p (0,i) ≠ 0 → False) :
    total p 0 + total p 1 + total p 2 + total p 3 + total p 4 + total p 5 + total p 6 ≤ 26 := by
  have hh (k : ℕ) (hk : k < 7) : ∑ i : Idx, ((line k i).map p).sum = 22 := by
    simp [hit k hk]
  have r0 := hh 0 (by decide)
  have r1 := hh 1 (by decide)
  have r2 := hh 2 (by decide)
  have r3 := hh 3 (by decide)
  have r4 := hh 4 (by decide)
  have r5 := hh 5 (by decide)
  have r6 := hh 6 (by decide)
  simp only [line, row, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    sum_add_distrib, cycle] at r0 r1 r2 r3 r4 r5 r6
  have s0 : (∑ i : Idx, p (0+7,i)) = total p 7 := rfl
  have s1 : (∑ i : Idx, p (1+7,i)) = total p 8 := rfl
  have s2 : (∑ i : Idx, p (2+7,i)) = total p 9 := rfl
  have s3 : (∑ i : Idx, p (3+7,i)) = total p 10 := rfl
  have s4 : (∑ i : Idx, p (4+7,i)) = total p 11 := rfl
  have s5 : (∑ i : Idx, p (5+7,i)) = total p 12 := rfl
  have s6 : (∑ i : Idx, p (6+7,i)) = total p 13 := rfl
  rw [s0] at r0
  rw [s1] at r1
  rw [s2] at r2
  rw [s3] at r3
  rw [s4] at r4
  rw [s5] at r5
  rw [s6] at r6
  clear s0 s1 s2 s3 s4 s5 s6
  by_contra! hm
  let z := [total p 7,total p 8,total p 9,total p 10,total p 11,total p 12,total p 13]
  have rules : Rules p z := ⟨hit,by intro k hk; interval_cases k <;> rfl,tri⟩
  have hx := slack_cases (total p 7) (total p 8) (total p 9) (total p 10)
    (total p 11) (total p 12) (total p 13) (by omega) (by omega) (by omega)
  rcases hx with e|e|e|e|e|e|e <;> unfold z at rules <;> rw [e] at rules
  · exact rules.pin 3 (by decide) (fun h => solve0 h)
  · exact rules.pin 1 (by decide) (fun h => solve1 h)
  · exact rules.pin 0 (by decide) (fun h => solve2 h)
  · exact rules.pin 0 (by decide) (fun h => solve3 h)
  · exact rules.pin 0 (by decide) (fun h => solve4 h)
  · exact rules.pin 4 (by decide) (fun h => solve5 h)
  · exact rules.pin 3 (by decide) (fun h => solve6 h)

def mask (i : ℕ) : ℕ :=
  ([[9201,18402,36804,73608,147216,294432,588864,1177728,2355456,516609,1033218,2066436,4132872,4071441,3948579,3702855,3211407,2228511,262719,525438,1050876,2101752],
    [17379,34758,69516,139032,278064,556128,1112256,2224512,254721,509442,1018884,2037768,4075536,3956769,3719235,3244167,2294031,393759,787518,1575036,3150072,2105841],
    [25569,51138,102276,204552,409104,818208,1636416,3272832,2351361,508419,1016838,2033676,4067352,3940401,3686499,3178695,2163087,131871,263742,527484,1054968,2109936],
    [33735,67470,134940,269880,539760,1079520,2159040,123777,247554,495108,990216,1980432,3960864,3727425,3260547,2326791,459279,918558,1837116,3674232,3154161,2114019],
    [50115,100230,200460,400920,801840,1603680,3207360,2220417,246531,493062,986124,1972248,3944496,3694689,3195075,2195847,197391,394782,789564,1579128,3158256,2122209],
    [58305,116610,233220,466440,932880,1865760,3731520,3268737,2343171,492039,984078,1968156,3936312,3678321,3162339,2130375,66447,132894,265788,531576,1063152,2126304],
    [99207,198414,396828,793656,1587312,3174624,2154945,115587,231174,462348,924696,1849392,3698784,3203265,2212227,230151,460302,920604,1841208,3682416,3170529,2146755],
    [140049,280098,560196,1120392,2240784,287265,574530,1149060,2298120,401937,803874,1607748,3215496,2236689,279075,558150,1116300,2232600,270897,541794,1083588,2167176],
    [1023,2046,4092,8184,16368,32736,65472,130944,261888,523776,1047552,2095104,4190208,4186113,4177923,4161543,4128783,4063263,3932223,3670143,3145983,2097663]][i/22]?.getD [])[i%22]?.getD 0

def bad (i : ℕ) : ℕ :=
  [7168,14336,28672,57344,114688,229376,458752,917504,1835008,3670016,3145729,2097155,7,14,28,56,112,224,448,896,1792,3584][i]?.getD 0

def Covered (m : ℕ) : Prop :=
  ∀ S : ℕ → Prop, (∀ x, S x → x < 22) →
    (∀ x, S x → ∀ y, S y → (bad x).testBit y = false) →
    (∀ x, S x → m.testBit x = true) →
    ∃ i < 198, ∀ x, S x → (mask i).testBit x = true

private lemma leaf (m i : ℕ) (hi : i < 198) (e : m &&& mask i = m) : Covered m := by
  intro S _ _ hs
  refine ⟨i,hi,fun x hx => ?_⟩
  have he := congrArg (fun z : ℕ => z.testBit x) e
  simpa only [Nat.testBit_and, hs x hx, Bool.true_and] using he

private lemma fork (m i : ℕ) (_hi : i < 22) (a : Covered (m ^^^ (m &&& bad i)))
    (b : Covered (m ^^^ (m &&& 2^i))) : Covered m := by
  intro S bd ban hs
  by_cases h : S i
  · apply a S bd ban
    intro x hx
    simp [Nat.testBit_xor, Nat.testBit_and, hs x hx, ban i h x hx]
  · apply b S bd ban
    intro x hx
    have ne : i ≠ x := by rintro rfl; exact h hx
    simp [Nat.testBit_xor, Nat.testBit_and, hs x hx, ne]


private theorem tree0 : Covered 402193 :=
  fork 402193 8 (by decide) (leaf 140049 154 (by decide) rfl) (leaf 401937 163 (by decide) rfl)

private theorem tree1 : Covered 271345 :=
  fork 271345 18 (by decide) (leaf 270897 172 (by decide) rfl) (leaf 9201 0 (by decide) rfl)

private theorem tree2 : Covered 402417 :=
  fork 402417 17 (by decide) tree0 tree1

private theorem tree3 : Covered 287713 :=
  fork 287713 18 (by decide) (leaf 287265 159 (by decide) rfl) (leaf 25569 44 (by decide) rfl)

private theorem tree4 : Covered 516865 :=
  fork 516865 8 (by decide) (leaf 254721 30 (by decide) rfl) (leaf 516609 9 (by decide) rfl)

private theorem tree5 : Covered 516993 :=
  fork 516993 7 (by decide) (leaf 123777 73 (by decide) rfl) tree4

private theorem tree6 : Covered 517057 :=
  fork 517057 6 (by decide) (leaf 58305 110 (by decide) rfl) tree5

private theorem tree7 : Covered 517089 :=
  fork 517089 5 (by decide) tree3 tree6

private theorem tree8 : Covered 517105 :=
  fork 517105 4 (by decide) tree2 tree7

private theorem tree9 : Covered 279523 :=
  fork 279523 18 (by decide) (leaf 279075 168 (by decide) rfl) (leaf 17379 22 (by decide) rfl)

private theorem tree10 : Covered 508675 :=
  fork 508675 8 (by decide) (leaf 246531 96 (by decide) rfl) (leaf 508419 53 (by decide) rfl)

private theorem tree11 : Covered 508803 :=
  fork 508803 7 (by decide) (leaf 115587 139 (by decide) rfl) tree10

private theorem tree12 : Covered 508867 :=
  fork 508867 6 (by decide) (leaf 50115 88 (by decide) rfl) tree11

private theorem tree13 : Covered 508899 :=
  fork 508899 5 (by decide) tree9 tree12

private theorem tree14 : Covered 492295 :=
  fork 492295 8 (by decide) (leaf 230151 147 (by decide) rfl) (leaf 492039 119 (by decide) rfl)

private theorem tree15 : Covered 492423 :=
  fork 492423 7 (by decide) (leaf 99207 132 (by decide) rfl) tree14

private theorem tree16 : Covered 492487 :=
  fork 492487 6 (by decide) (leaf 33735 66 (by decide) rfl) tree15

private theorem tree17 : Covered 459535 :=
  fork 459535 8 (by decide) (leaf 197391 104 (by decide) rfl) (leaf 459279 82 (by decide) rfl)

private theorem tree18 : Covered 459663 :=
  fork 459663 7 (by decide) (leaf 66447 126 (by decide) rfl) tree17

private theorem tree19 : Covered 394015 :=
  fork 394015 8 (by decide) (leaf 131871 61 (by decide) rfl) (leaf 393759 39 (by decide) rfl)

private theorem tree20 : Covered 263167 :=
  fork 263167 18 (by decide) (leaf 262719 18 (by decide) rfl) (leaf 1023 176 (by decide) rfl)

private theorem tree21 : Covered 394239 :=
  fork 394239 17 (by decide) tree19 tree20

private theorem tree22 : Covered 459775 :=
  fork 459775 16 (by decide) tree18 tree21

private theorem tree23 : Covered 492543 :=
  fork 492543 15 (by decide) tree16 tree22

private theorem tree24 : Covered 508927 :=
  fork 508927 14 (by decide) tree13 tree23

private theorem tree25 : Covered 517119 :=
  fork 517119 13 (by decide) tree8 tree24

private theorem tree26 : Covered 2236913 :=
  fork 2236913 17 (by decide) (leaf 2236689 167 (by decide) rfl) (leaf 2105841 43 (by decide) rfl)

private theorem tree27 : Covered 2351489 :=
  fork 2351489 7 (by decide) (leaf 2220417 95 (by decide) rfl) (leaf 2351361 52 (by decide) rfl)

private theorem tree28 : Covered 2351553 :=
  fork 2351553 6 (by decide) (leaf 2154945 138 (by decide) rfl) tree27

private theorem tree29 : Covered 2351585 :=
  fork 2351585 5 (by decide) (leaf 2122209 109 (by decide) rfl) tree28

private theorem tree30 : Covered 2351601 :=
  fork 2351601 4 (by decide) tree26 tree29

private theorem tree31 : Covered 2343299 :=
  fork 2343299 7 (by decide) (leaf 2212227 146 (by decide) rfl) (leaf 2343171 118 (by decide) rfl)

private theorem tree32 : Covered 2343363 :=
  fork 2343363 6 (by decide) (leaf 2146755 153 (by decide) rfl) tree31

private theorem tree33 : Covered 2343395 :=
  fork 2343395 5 (by decide) (leaf 2114019 87 (by decide) rfl) tree32

private theorem tree34 : Covered 2326919 :=
  fork 2326919 7 (by decide) (leaf 2195847 103 (by decide) rfl) (leaf 2326791 81 (by decide) rfl)

private theorem tree35 : Covered 2326983 :=
  fork 2326983 6 (by decide) (leaf 2130375 125 (by decide) rfl) tree34

private theorem tree36 : Covered 2294159 :=
  fork 2294159 7 (by decide) (leaf 2163087 60 (by decide) rfl) (leaf 2294031 38 (by decide) rfl)

private theorem tree37 : Covered 2228735 :=
  fork 2228735 17 (by decide) (leaf 2228511 17 (by decide) rfl) (leaf 2097663 197 (by decide) rfl)

private theorem tree38 : Covered 2294271 :=
  fork 2294271 16 (by decide) tree36 tree37

private theorem tree39 : Covered 2327039 :=
  fork 2327039 15 (by decide) tree35 tree38

private theorem tree40 : Covered 2343423 :=
  fork 2343423 14 (by decide) tree33 tree39

private theorem tree41 : Covered 2351615 :=
  fork 2351615 13 (by decide) tree30 tree40

private theorem tree42 : Covered 3268801 :=
  fork 3268801 6 (by decide) (leaf 3203265 145 (by decide) rfl) (leaf 3268737 117 (by decide) rfl)

private theorem tree43 : Covered 3268833 :=
  fork 3268833 5 (by decide) (leaf 3170529 152 (by decide) rfl) tree42

private theorem tree44 : Covered 3268849 :=
  fork 3268849 4 (by decide) (leaf 3154161 86 (by decide) rfl) tree43

private theorem tree45 : Covered 3260611 :=
  fork 3260611 6 (by decide) (leaf 3195075 102 (by decide) rfl) (leaf 3260547 80 (by decide) rfl)

private theorem tree46 : Covered 3260643 :=
  fork 3260643 5 (by decide) (leaf 3162339 124 (by decide) rfl) tree45

private theorem tree47 : Covered 3244231 :=
  fork 3244231 6 (by decide) (leaf 3178695 59 (by decide) rfl) (leaf 3244167 37 (by decide) rfl)

private theorem tree48 : Covered 3211519 :=
  fork 3211519 16 (by decide) (leaf 3211407 16 (by decide) rfl) (leaf 3145983 196 (by decide) rfl)

private theorem tree49 : Covered 3244287 :=
  fork 3244287 15 (by decide) tree47 tree48

private theorem tree50 : Covered 3260671 :=
  fork 3260671 14 (by decide) tree46 tree49

private theorem tree51 : Covered 3268863 :=
  fork 3268863 13 (by decide) tree44 tree50

private theorem tree52 : Covered 3727457 :=
  fork 3727457 5 (by decide) (leaf 3694689 101 (by decide) rfl) (leaf 3727425 79 (by decide) rfl)

private theorem tree53 : Covered 3727473 :=
  fork 3727473 4 (by decide) (leaf 3678321 123 (by decide) rfl) tree52

private theorem tree54 : Covered 3719267 :=
  fork 3719267 5 (by decide) (leaf 3686499 58 (by decide) rfl) (leaf 3719235 36 (by decide) rfl)

private theorem tree55 : Covered 3702911 :=
  fork 3702911 15 (by decide) (leaf 3702855 15 (by decide) rfl) (leaf 3670143 195 (by decide) rfl)

private theorem tree56 : Covered 3719295 :=
  fork 3719295 14 (by decide) tree54 tree55

private theorem tree57 : Covered 3727487 :=
  fork 3727487 13 (by decide) tree53 tree56

private theorem tree58 : Covered 3956785 :=
  fork 3956785 4 (by decide) (leaf 3940401 57 (by decide) rfl) (leaf 3956769 35 (by decide) rfl)

private theorem tree59 : Covered 3948607 :=
  fork 3948607 14 (by decide) (leaf 3948579 14 (by decide) rfl) (leaf 3932223 194 (by decide) rfl)

private theorem tree60 : Covered 3956799 :=
  fork 3956799 13 (by decide) tree58 tree59

private theorem tree61 : Covered 4071455 :=
  fork 4071455 13 (by decide) (leaf 4071441 13 (by decide) rfl) (leaf 4063263 193 (by decide) rfl)

private theorem tree62 : Covered 4186115 :=
  fork 4186115 1 (by decide) (leaf 4177923 190 (by decide) rfl) (leaf 4186113 189 (by decide) rfl)

private theorem tree63 : Covered 4186119 :=
  fork 4186119 2 (by decide) (leaf 4161543 191 (by decide) rfl) tree62

private theorem tree64 : Covered 4186127 :=
  fork 4186127 3 (by decide) (leaf 4128783 192 (by decide) rfl) tree63

private theorem tree65 : Covered 4186143 :=
  fork 4186143 4 (by decide) tree61 tree64

private theorem tree66 : Covered 4186175 :=
  fork 4186175 5 (by decide) tree60 tree65

private theorem tree67 : Covered 4186239 :=
  fork 4186239 6 (by decide) tree57 tree66

private theorem tree68 : Covered 4186367 :=
  fork 4186367 7 (by decide) tree51 tree67

private theorem tree69 : Covered 4186623 :=
  fork 4186623 8 (by decide) tree41 tree68

private theorem tree70 : Covered 4187135 :=
  fork 4187135 9 (by decide) tree25 tree69

private theorem tree71 : Covered 3949602 :=
  fork 3949602 10 (by decide) (leaf 803874 164 (by decide) rfl) (leaf 3948578 14 (by decide) rfl)

private theorem tree72 : Covered 3950114 :=
  fork 3950114 9 (by decide) (leaf 280098 155 (by decide) rfl) tree71

private theorem tree73 : Covered 3687522 :=
  fork 3687522 10 (by decide) (leaf 541794 173 (by decide) rfl) (leaf 3686498 58 (by decide) rfl)

private theorem tree74 : Covered 2115554 :=
  fork 2115554 21 (by decide) (leaf 2114018 87 (by decide) rfl) (leaf 18402 1 (by decide) rfl)

private theorem tree75 : Covered 3164130 :=
  fork 3164130 20 (by decide) (leaf 3162338 124 (by decide) rfl) tree74

private theorem tree76 : Covered 3688418 :=
  fork 3688418 19 (by decide) tree73 tree75

private theorem tree77 : Covered 3950562 :=
  fork 3950562 18 (by decide) tree72 tree76

private theorem tree78 : Covered 3720258 :=
  fork 3720258 10 (by decide) (leaf 574530 160 (by decide) rfl) (leaf 3719234 36 (by decide) rfl)

private theorem tree79 : Covered 2148290 :=
  fork 2148290 21 (by decide) (leaf 2146754 153 (by decide) rfl) (leaf 51138 45 (by decide) rfl)

private theorem tree80 : Covered 3196866 :=
  fork 3196866 20 (by decide) (leaf 3195074 102 (by decide) rfl) tree79

private theorem tree81 : Covered 3721154 :=
  fork 3721154 19 (by decide) tree78 tree80

private theorem tree82 : Covered 2213762 :=
  fork 2213762 21 (by decide) (leaf 2212226 146 (by decide) rfl) (leaf 116610 111 (by decide) rfl)

private theorem tree83 : Covered 3262338 :=
  fork 3262338 20 (by decide) (leaf 3260546 80 (by decide) rfl) tree82

private theorem tree84 : Covered 2344706 :=
  fork 2344706 21 (by decide) (leaf 2343170 118 (by decide) rfl) (leaf 247554 74 (by decide) rfl)

private theorem tree85 : Covered 4178946 :=
  fork 4178946 10 (by decide) (leaf 1033218 10 (by decide) rfl) (leaf 4177922 190 (by decide) rfl)

private theorem tree86 : Covered 4179458 :=
  fork 4179458 9 (by decide) (leaf 509442 31 (by decide) rfl) tree85

private theorem tree87 : Covered 4179714 :=
  fork 4179714 8 (by decide) tree84 tree86

private theorem tree88 : Covered 4179842 :=
  fork 4179842 7 (by decide) tree83 tree87

private theorem tree89 : Covered 4179906 :=
  fork 4179906 6 (by decide) tree81 tree88

private theorem tree90 : Covered 4179938 :=
  fork 4179938 5 (by decide) tree77 tree89

private theorem tree91 : Covered 3703878 :=
  fork 3703878 10 (by decide) (leaf 558150 169 (by decide) rfl) (leaf 3702854 15 (by decide) rfl)

private theorem tree92 : Covered 2131910 :=
  fork 2131910 21 (by decide) (leaf 2130374 125 (by decide) rfl) (leaf 34758 23 (by decide) rfl)

private theorem tree93 : Covered 3180486 :=
  fork 3180486 20 (by decide) (leaf 3178694 59 (by decide) rfl) tree92

private theorem tree94 : Covered 3704774 :=
  fork 3704774 19 (by decide) tree91 tree93

private theorem tree95 : Covered 2197382 :=
  fork 2197382 21 (by decide) (leaf 2195846 103 (by decide) rfl) (leaf 100230 89 (by decide) rfl)

private theorem tree96 : Covered 3245958 :=
  fork 3245958 20 (by decide) (leaf 3244166 37 (by decide) rfl) tree95

private theorem tree97 : Covered 2328326 :=
  fork 2328326 21 (by decide) (leaf 2326790 81 (by decide) rfl) (leaf 231174 140 (by decide) rfl)

private theorem tree98 : Covered 4162566 :=
  fork 4162566 10 (by decide) (leaf 1016838 54 (by decide) rfl) (leaf 4161542 191 (by decide) rfl)

private theorem tree99 : Covered 4163078 :=
  fork 4163078 9 (by decide) (leaf 493062 97 (by decide) rfl) tree98

private theorem tree100 : Covered 4163334 :=
  fork 4163334 8 (by decide) tree97 tree99

private theorem tree101 : Covered 4163462 :=
  fork 4163462 7 (by decide) tree96 tree100

private theorem tree102 : Covered 4163526 :=
  fork 4163526 6 (by decide) tree94 tree101

private theorem tree103 : Covered 2164622 :=
  fork 2164622 21 (by decide) (leaf 2163086 60 (by decide) rfl) (leaf 67470 67 (by decide) rfl)

private theorem tree104 : Covered 3213198 :=
  fork 3213198 20 (by decide) (leaf 3211406 16 (by decide) rfl) tree103

private theorem tree105 : Covered 2295566 :=
  fork 2295566 21 (by decide) (leaf 2294030 38 (by decide) rfl) (leaf 198414 133 (by decide) rfl)

private theorem tree106 : Covered 4129806 :=
  fork 4129806 10 (by decide) (leaf 984078 120 (by decide) rfl) (leaf 4128782 192 (by decide) rfl)

private theorem tree107 : Covered 4130318 :=
  fork 4130318 9 (by decide) (leaf 460302 148 (by decide) rfl) tree106

private theorem tree108 : Covered 4130574 :=
  fork 4130574 8 (by decide) tree105 tree107

private theorem tree109 : Covered 4130702 :=
  fork 4130702 7 (by decide) tree104 tree108

private theorem tree110 : Covered 2230046 :=
  fork 2230046 21 (by decide) (leaf 2228510 17 (by decide) rfl) (leaf 132894 127 (by decide) rfl)

private theorem tree111 : Covered 4064286 :=
  fork 4064286 10 (by decide) (leaf 918558 83 (by decide) rfl) (leaf 4063262 193 (by decide) rfl)

private theorem tree112 : Covered 4064798 :=
  fork 4064798 9 (by decide) (leaf 394782 105 (by decide) rfl) tree111

private theorem tree113 : Covered 4065054 :=
  fork 4065054 8 (by decide) tree110 tree112

private theorem tree114 : Covered 3933246 :=
  fork 3933246 10 (by decide) (leaf 787518 40 (by decide) rfl) (leaf 3932222 194 (by decide) rfl)

private theorem tree115 : Covered 3933758 :=
  fork 3933758 9 (by decide) (leaf 263742 62 (by decide) rfl) tree114

private theorem tree116 : Covered 3671166 :=
  fork 3671166 10 (by decide) (leaf 525438 19 (by decide) rfl) (leaf 3670142 195 (by decide) rfl)

private theorem tree117 : Covered 2099198 :=
  fork 2099198 21 (by decide) (leaf 2097662 197 (by decide) rfl) (leaf 2046 177 (by decide) rfl)

private theorem tree118 : Covered 3147774 :=
  fork 3147774 20 (by decide) (leaf 3145982 196 (by decide) rfl) tree117

private theorem tree119 : Covered 3672062 :=
  fork 3672062 19 (by decide) tree116 tree118

private theorem tree120 : Covered 3934206 :=
  fork 3934206 18 (by decide) tree115 tree119

private theorem tree121 : Covered 4065278 :=
  fork 4065278 17 (by decide) tree113 tree120

private theorem tree122 : Covered 4130814 :=
  fork 4130814 16 (by decide) tree109 tree121

private theorem tree123 : Covered 4163582 :=
  fork 4163582 15 (by decide) tree102 tree122

private theorem tree124 : Covered 4179966 :=
  fork 4179966 14 (by decide) tree90 tree123

private theorem tree125 : Covered 3704900 :=
  fork 3704900 11 (by decide) (leaf 1607748 165 (by decide) rfl) (leaf 3702852 15 (by decide) rfl)

private theorem tree126 : Covered 3705924 :=
  fork 3705924 10 (by decide) (leaf 560196 156 (by decide) rfl) tree125

private theorem tree127 : Covered 3180740 :=
  fork 3180740 11 (by decide) (leaf 1083588 174 (by decide) rfl) (leaf 3178692 59 (by decide) rfl)

private theorem tree128 : Covered 2133956 :=
  fork 2133956 21 (by decide) (leaf 2130372 125 (by decide) rfl) (leaf 36804 2 (by decide) rfl)

private theorem tree129 : Covered 3182532 :=
  fork 3182532 20 (by decide) tree127 tree128

private theorem tree130 : Covered 3706820 :=
  fork 3706820 19 (by decide) tree126 tree129

private theorem tree131 : Covered 3246212 :=
  fork 3246212 11 (by decide) (leaf 1149060 161 (by decide) rfl) (leaf 3244164 37 (by decide) rfl)

private theorem tree132 : Covered 2199428 :=
  fork 2199428 21 (by decide) (leaf 2195844 103 (by decide) rfl) (leaf 102276 46 (by decide) rfl)

private theorem tree133 : Covered 3248004 :=
  fork 3248004 20 (by decide) tree131 tree132

private theorem tree134 : Covered 2330372 :=
  fork 2330372 21 (by decide) (leaf 2326788 81 (by decide) rfl) (leaf 233220 112 (by decide) rfl)

private theorem tree135 : Covered 4163588 :=
  fork 4163588 11 (by decide) (leaf 2066436 11 (by decide) rfl) (leaf 4161540 191 (by decide) rfl)

private theorem tree136 : Covered 4164612 :=
  fork 4164612 10 (by decide) (leaf 1018884 32 (by decide) rfl) tree135

private theorem tree137 : Covered 4165124 :=
  fork 4165124 9 (by decide) (leaf 495108 75 (by decide) rfl) tree136

private theorem tree138 : Covered 4165380 :=
  fork 4165380 8 (by decide) tree134 tree137

private theorem tree139 : Covered 4165508 :=
  fork 4165508 7 (by decide) tree133 tree138

private theorem tree140 : Covered 4165572 :=
  fork 4165572 6 (by decide) tree130 tree139

private theorem tree141 : Covered 3213452 :=
  fork 3213452 11 (by decide) (leaf 1116300 170 (by decide) rfl) (leaf 3211404 16 (by decide) rfl)

private theorem tree142 : Covered 2166668 :=
  fork 2166668 21 (by decide) (leaf 2163084 60 (by decide) rfl) (leaf 69516 24 (by decide) rfl)

private theorem tree143 : Covered 3215244 :=
  fork 3215244 20 (by decide) tree141 tree142

private theorem tree144 : Covered 2297612 :=
  fork 2297612 21 (by decide) (leaf 2294028 38 (by decide) rfl) (leaf 200460 90 (by decide) rfl)

private theorem tree145 : Covered 4130828 :=
  fork 4130828 11 (by decide) (leaf 2033676 55 (by decide) rfl) (leaf 4128780 192 (by decide) rfl)

private theorem tree146 : Covered 4131852 :=
  fork 4131852 10 (by decide) (leaf 986124 98 (by decide) rfl) tree145

private theorem tree147 : Covered 4132364 :=
  fork 4132364 9 (by decide) (leaf 462348 141 (by decide) rfl) tree146

private theorem tree148 : Covered 4132620 :=
  fork 4132620 8 (by decide) tree144 tree147

private theorem tree149 : Covered 4132748 :=
  fork 4132748 7 (by decide) tree143 tree148

private theorem tree150 : Covered 2232092 :=
  fork 2232092 21 (by decide) (leaf 2228508 17 (by decide) rfl) (leaf 134940 68 (by decide) rfl)

private theorem tree151 : Covered 4065308 :=
  fork 4065308 11 (by decide) (leaf 1968156 121 (by decide) rfl) (leaf 4063260 193 (by decide) rfl)

private theorem tree152 : Covered 4066332 :=
  fork 4066332 10 (by decide) (leaf 920604 149 (by decide) rfl) tree151

private theorem tree153 : Covered 4066844 :=
  fork 4066844 9 (by decide) (leaf 396828 134 (by decide) rfl) tree152

private theorem tree154 : Covered 4067100 :=
  fork 4067100 8 (by decide) tree150 tree153

private theorem tree155 : Covered 3934268 :=
  fork 3934268 11 (by decide) (leaf 1837116 84 (by decide) rfl) (leaf 3932220 194 (by decide) rfl)

private theorem tree156 : Covered 3935292 :=
  fork 3935292 10 (by decide) (leaf 789564 106 (by decide) rfl) tree155

private theorem tree157 : Covered 3935804 :=
  fork 3935804 9 (by decide) (leaf 265788 128 (by decide) rfl) tree156

private theorem tree158 : Covered 3672188 :=
  fork 3672188 11 (by decide) (leaf 1575036 41 (by decide) rfl) (leaf 3670140 195 (by decide) rfl)

private theorem tree159 : Covered 3673212 :=
  fork 3673212 10 (by decide) (leaf 527484 63 (by decide) rfl) tree158

private theorem tree160 : Covered 3148028 :=
  fork 3148028 11 (by decide) (leaf 1050876 20 (by decide) rfl) (leaf 3145980 196 (by decide) rfl)

private theorem tree161 : Covered 2101244 :=
  fork 2101244 21 (by decide) (leaf 2097660 197 (by decide) rfl) (leaf 4092 178 (by decide) rfl)

private theorem tree162 : Covered 3149820 :=
  fork 3149820 20 (by decide) tree160 tree161

private theorem tree163 : Covered 3674108 :=
  fork 3674108 19 (by decide) tree159 tree162

private theorem tree164 : Covered 3936252 :=
  fork 3936252 18 (by decide) tree157 tree163

private theorem tree165 : Covered 4067324 :=
  fork 4067324 17 (by decide) tree154 tree164

private theorem tree166 : Covered 4132860 :=
  fork 4132860 16 (by decide) tree149 tree165

private theorem tree167 : Covered 4165628 :=
  fork 4165628 15 (by decide) tree140 tree166

private theorem tree168 : Covered 3217544 :=
  fork 3217544 11 (by decide) (leaf 1120392 157 (by decide) rfl) (leaf 3215496 166 (by decide) rfl)

private theorem tree169 : Covered 2170760 :=
  fork 2170760 21 (by decide) (leaf 2167176 175 (by decide) rfl) (leaf 73608 3 (by decide) rfl)

private theorem tree170 : Covered 3219336 :=
  fork 3219336 20 (by decide) tree168 tree169

private theorem tree171 : Covered 2301704 :=
  fork 2301704 21 (by decide) (leaf 2298120 162 (by decide) rfl) (leaf 204552 47 (by decide) rfl)

private theorem tree172 : Covered 4134920 :=
  fork 4134920 11 (by decide) (leaf 2037768 33 (by decide) rfl) (leaf 4132872 12 (by decide) rfl)

private theorem tree173 : Covered 4135944 :=
  fork 4135944 10 (by decide) (leaf 990216 76 (by decide) rfl) tree172

private theorem tree174 : Covered 4136456 :=
  fork 4136456 9 (by decide) (leaf 466440 113 (by decide) rfl) tree173

private theorem tree175 : Covered 4136712 :=
  fork 4136712 8 (by decide) tree171 tree174

private theorem tree176 : Covered 4136840 :=
  fork 4136840 7 (by decide) tree170 tree175

private theorem tree177 : Covered 2236184 :=
  fork 2236184 21 (by decide) (leaf 2232600 171 (by decide) rfl) (leaf 139032 25 (by decide) rfl)

private theorem tree178 : Covered 4069400 :=
  fork 4069400 11 (by decide) (leaf 1972248 99 (by decide) rfl) (leaf 4067352 56 (by decide) rfl)

private theorem tree179 : Covered 4070424 :=
  fork 4070424 10 (by decide) (leaf 924696 142 (by decide) rfl) tree178

private theorem tree180 : Covered 4070936 :=
  fork 4070936 9 (by decide) (leaf 400920 91 (by decide) rfl) tree179

private theorem tree181 : Covered 4071192 :=
  fork 4071192 8 (by decide) tree177 tree180

private theorem tree182 : Covered 3938360 :=
  fork 3938360 11 (by decide) (leaf 1841208 150 (by decide) rfl) (leaf 3936312 122 (by decide) rfl)

private theorem tree183 : Covered 3939384 :=
  fork 3939384 10 (by decide) (leaf 793656 135 (by decide) rfl) tree182

private theorem tree184 : Covered 3939896 :=
  fork 3939896 9 (by decide) (leaf 269880 69 (by decide) rfl) tree183

private theorem tree185 : Covered 3676280 :=
  fork 3676280 11 (by decide) (leaf 1579128 107 (by decide) rfl) (leaf 3674232 85 (by decide) rfl)

private theorem tree186 : Covered 3677304 :=
  fork 3677304 10 (by decide) (leaf 531576 129 (by decide) rfl) tree185

private theorem tree187 : Covered 3152120 :=
  fork 3152120 11 (by decide) (leaf 1054968 64 (by decide) rfl) (leaf 3150072 42 (by decide) rfl)

private theorem tree188 : Covered 2105336 :=
  fork 2105336 21 (by decide) (leaf 2101752 21 (by decide) rfl) (leaf 8184 179 (by decide) rfl)

private theorem tree189 : Covered 3153912 :=
  fork 3153912 20 (by decide) tree187 tree188

private theorem tree190 : Covered 3678200 :=
  fork 3678200 19 (by decide) tree186 tree189

private theorem tree191 : Covered 3940344 :=
  fork 3940344 18 (by decide) tree184 tree190

private theorem tree192 : Covered 4071416 :=
  fork 4071416 17 (by decide) tree181 tree191

private theorem tree193 : Covered 4136952 :=
  fork 4136952 16 (by decide) tree176 tree192

private theorem tree194 : Covered 2244368 :=
  fork 2244368 21 (by decide) (leaf 2240784 158 (by decide) rfl) (leaf 147216 4 (by decide) rfl)

private theorem tree195 : Covered 4077584 :=
  fork 4077584 11 (by decide) (leaf 1980432 77 (by decide) rfl) (leaf 4075536 34 (by decide) rfl)

private theorem tree196 : Covered 4078608 :=
  fork 4078608 10 (by decide) (leaf 932880 114 (by decide) rfl) tree195

private theorem tree197 : Covered 4079120 :=
  fork 4079120 9 (by decide) (leaf 409104 48 (by decide) rfl) tree196

private theorem tree198 : Covered 4079376 :=
  fork 4079376 8 (by decide) tree194 tree197

private theorem tree199 : Covered 3946544 :=
  fork 3946544 11 (by decide) (leaf 1849392 143 (by decide) rfl) (leaf 3944496 100 (by decide) rfl)

private theorem tree200 : Covered 3947568 :=
  fork 3947568 10 (by decide) (leaf 801840 92 (by decide) rfl) tree199

private theorem tree201 : Covered 3948080 :=
  fork 3948080 9 (by decide) (leaf 278064 26 (by decide) rfl) tree200

private theorem tree202 : Covered 3684464 :=
  fork 3684464 11 (by decide) (leaf 1587312 136 (by decide) rfl) (leaf 3682416 151 (by decide) rfl)

private theorem tree203 : Covered 3685488 :=
  fork 3685488 10 (by decide) (leaf 539760 70 (by decide) rfl) tree202

private theorem tree204 : Covered 3160304 :=
  fork 3160304 11 (by decide) (leaf 1063152 130 (by decide) rfl) (leaf 3158256 108 (by decide) rfl)

private theorem tree205 : Covered 2113520 :=
  fork 2113520 21 (by decide) (leaf 2109936 65 (by decide) rfl) (leaf 16368 180 (by decide) rfl)

private theorem tree206 : Covered 3162096 :=
  fork 3162096 20 (by decide) tree204 tree205

private theorem tree207 : Covered 3686384 :=
  fork 3686384 19 (by decide) tree203 tree206

private theorem tree208 : Covered 3948528 :=
  fork 3948528 18 (by decide) tree201 tree207

private theorem tree209 : Covered 4079600 :=
  fork 4079600 17 (by decide) tree198 tree208

private theorem tree210 : Covered 3962912 :=
  fork 3962912 11 (by decide) (leaf 1865760 115 (by decide) rfl) (leaf 3960864 78 (by decide) rfl)

private theorem tree211 : Covered 3963936 :=
  fork 3963936 10 (by decide) (leaf 818208 49 (by decide) rfl) tree210

private theorem tree212 : Covered 3964448 :=
  fork 3964448 9 (by decide) (leaf 294432 5 (by decide) rfl) tree211

private theorem tree213 : Covered 3700832 :=
  fork 3700832 11 (by decide) (leaf 1603680 93 (by decide) rfl) (leaf 3698784 144 (by decide) rfl)

private theorem tree214 : Covered 3701856 :=
  fork 3701856 10 (by decide) (leaf 556128 27 (by decide) rfl) tree213

private theorem tree215 : Covered 3176672 :=
  fork 3176672 11 (by decide) (leaf 1079520 71 (by decide) rfl) (leaf 3174624 137 (by decide) rfl)

private theorem tree216 : Covered 2129888 :=
  fork 2129888 21 (by decide) (leaf 2126304 131 (by decide) rfl) (leaf 32736 181 (by decide) rfl)

private theorem tree217 : Covered 3178464 :=
  fork 3178464 20 (by decide) tree215 tree216

private theorem tree218 : Covered 3702752 :=
  fork 3702752 19 (by decide) tree214 tree217

private theorem tree219 : Covered 3964896 :=
  fork 3964896 18 (by decide) tree212 tree218

private theorem tree220 : Covered 3733568 :=
  fork 3733568 11 (by decide) (leaf 1636416 50 (by decide) rfl) (leaf 3731520 116 (by decide) rfl)

private theorem tree221 : Covered 3734592 :=
  fork 3734592 10 (by decide) (leaf 588864 6 (by decide) rfl) tree220

private theorem tree222 : Covered 3209408 :=
  fork 3209408 11 (by decide) (leaf 1112256 28 (by decide) rfl) (leaf 3207360 94 (by decide) rfl)

private theorem tree223 : Covered 2162624 :=
  fork 2162624 21 (by decide) (leaf 2159040 72 (by decide) rfl) (leaf 65472 182 (by decide) rfl)

private theorem tree224 : Covered 3211200 :=
  fork 3211200 20 (by decide) tree222 tree223

private theorem tree225 : Covered 3735488 :=
  fork 3735488 19 (by decide) tree221 tree224

private theorem tree226 : Covered 3274880 :=
  fork 3274880 11 (by decide) (leaf 1177728 7 (by decide) rfl) (leaf 3272832 51 (by decide) rfl)

private theorem tree227 : Covered 2228096 :=
  fork 2228096 21 (by decide) (leaf 2224512 29 (by decide) rfl) (leaf 130944 183 (by decide) rfl)

private theorem tree228 : Covered 3276672 :=
  fork 3276672 20 (by decide) tree226 tree227

private theorem tree229 : Covered 2359040 :=
  fork 2359040 21 (by decide) (leaf 2355456 8 (by decide) rfl) (leaf 261888 184 (by decide) rfl)

private theorem tree230 : Covered 4192256 :=
  fork 4192256 11 (by decide) (leaf 2095104 187 (by decide) rfl) (leaf 4190208 188 (by decide) rfl)

private theorem tree231 : Covered 4193280 :=
  fork 4193280 10 (by decide) (leaf 1047552 186 (by decide) rfl) tree230

private theorem tree232 : Covered 4193792 :=
  fork 4193792 9 (by decide) (leaf 523776 185 (by decide) rfl) tree231

private theorem tree233 : Covered 4194048 :=
  fork 4194048 8 (by decide) tree229 tree232

private theorem tree234 : Covered 4194176 :=
  fork 4194176 7 (by decide) tree228 tree233

private theorem tree235 : Covered 4194240 :=
  fork 4194240 6 (by decide) tree225 tree234

private theorem tree236 : Covered 4194272 :=
  fork 4194272 5 (by decide) tree219 tree235

private theorem tree237 : Covered 4194288 :=
  fork 4194288 4 (by decide) tree209 tree236

private theorem tree238 : Covered 4194296 :=
  fork 4194296 3 (by decide) tree193 tree237

private theorem tree239 : Covered 4194300 :=
  fork 4194300 2 (by decide) tree167 tree238

private theorem tree240 : Covered 4194302 :=
  fork 4194302 1 (by decide) tree124 tree239

private theorem tree241 : Covered 4194303 :=
  fork 4194303 0 (by decide) tree70 tree240

def opposite (x : ℕ) := if x < 11 then x+11 else x-11

private lemma blocked :
    ∀ x y : Fin 22, (bad x).testBit y = true →
      ¬ (2 ≤ (y.val+22-opposite x) % 22 ∧ (y.val+22-opposite x) % 22 + 2 ≤ 22) := by
  decide +kernel

private lemma full : ∀ i : Fin 22, Nat.testBit 4194303 i = true := by decide

variable {α : Type*} (d : α → α → ℕ) (P : Finset α)

theorem ray_cover
    (bd : ∀ x ∈ P, ∀ y ∈ P, d x y < 22)
    (rev : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → d y x + 11 = d x y ∨ d x y + 11 = d y x)
    (tri : SendovAverage.Turns d P 11) (x : α) (hx : x ∈ P) :
    ∃ i < 198, ∀ y ∈ P, x ≠ y → (mask i).testBit (d x y) = true := by
  let S (r : ℕ) := ∃ y ∈ P, x ≠ y ∧ d x y = r
  have small : ∀ r, S r → r < 22 := by
    rintro r ⟨y,hy,_,rfl⟩
    exact bd x hx y hy
  have ban : ∀ i, S i → ∀ j, S j → (bad i).testBit j = false := by
    rintro i ⟨y,hy,hxy,rfl⟩ j ⟨z,hz,hxz,rfl⟩
    have h := rev x hx y hy hxy
    have e : opposite (d x y) = d y x := by
      have := bd x hx y hy
      have := bd y hy x hx
      unfold opposite
      split <;> omega
    apply Bool.eq_false_iff.mpr
    intro he
    apply blocked ⟨d x y,bd x hx y hy⟩ ⟨d x z,bd x hx z hz⟩ he
    change 2 ≤ (d x z+22-opposite (d x y)) % 22 ∧ (d x z+22-opposite (d x y)) % 22 + 2 ≤ 22
    rw [e]
    by_cases ne : y = z
    · subst z
      rcases h with h | h <;> omega
    exact tri y hy x hx z hz hxy.symm hxz ne
  obtain ⟨i,hi,h⟩ := tree241 S small ban (fun r hr => full ⟨r,small r hr⟩)
  exact ⟨i,hi,fun y hy ne => h _ ⟨y,hy,ne,rfl⟩⟩

def pair (i j : ℕ) := mask i &&& ((mask j >>> 11) ||| (mask j <<< 11))

def Realizes (s : Finset ℕ) : Prop :=
  ∃ (e : ℕ → ℕ → ℕ), (∀ i ∈ s, ∀ j ∈ s, i ≠ j →
    e i j < 22 ∧ (pair i j).testBit (e i j) = true) ∧ SendovAverage.Triangle e s 11

lemma has_bit {i j r : ℕ} (_ht : r < 22)
    (a : (mask i).testBit r = true) (b : (mask j).testBit (opposite r) = true) :
    (pair i j).testBit r = true := by
  unfold pair
  rw [Nat.testBit_and,a,Bool.true_and,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftLeft]
  unfold opposite at b
  split at b
  · rw [Nat.add_comm 11 r,b]; simp
  · rw [b]; simp [show 11 ≤ r by omega]

lemma self_zero : ∀ i : Fin 198, pair i i = 0 := by decide +kernel

def clash (l : List ℕ) := l.Pairwise (fun i j => i ≠ j ∧ pair i j = 0)
instance (l : List ℕ) : Decidable (clash l) := by unfold clash; infer_instance

def bit (s : Finset ℕ) (i : ℕ) : ℕ := if i ∈ s then 1 else 0

lemma block {s : Finset ℕ} (hs : Realizes s) {l : List ℕ} (hc : clash l) :
    (l.map (bit s)).sum ≤ 1 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hl,hr⟩ := List.pairwise_cons.mp hc
    rw [List.map_cons,List.sum_cons]
    by_cases hi : i ∈ s
    · have hzero : (l.map (bit s)).sum = 0 := by
        apply List.sum_eq_zero
        intro z hz
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
        apply if_neg
        intro hjs
        obtain ⟨f,hf,_⟩ := hs
        have hne := (hl j hj).1
        have hq := (hf i hi j hjs hne).2
        rw [(hl j hj).2] at hq
        simp at hq
      rw [hzero]
      simp [bit,hi]
    · simpa [bit,hi] using ih hr

private def okTurn (x y z : ℕ) :=
  let p := (y+22-x)%22
  let q := (z+22-y)%22
  let r := (x+22-z)%22
  (2 ≤ p ∧ p ≤ 11 ∧ 2 ≤ q ∧ q ≤ 11 ∧ 2 ≤ r ∧ r ≤ 11) ∨
    (11 ≤ p ∧ p+2 ≤ 22 ∧ 11 ≤ q ∧ q+2 ≤ 22 ∧ 11 ≤ r ∧ r+2 ≤ 22)

private instance (x y z : ℕ) : Decidable (okTurn x y z) := by unfold okTurn; infer_instance

private def blockedAt (x y w r : ℕ) :=
  y ≠ w ∧ x ≠ w ∧ ∀ u v : Idx,
    (pair y w).testBit u = true → (pair w x).testBit v = true → ¬ okTurn r u v

private instance (x y w r : ℕ) : Decidable (blockedAt x y w r) := by
  unfold blockedAt
  infer_instance


def loc (v : V) := 22*v.1+v.2.val

private lemma central_clash : ∀ k : Fin 7, ∀ i : Idx,
    clash ((row k i).map loc) := by decide +kernel

private lemma five_clash : ∀ i : Idx,
    clash [loc (7,i),loc (7,i+1),loc (7,i+5),loc (7,i+9),loc (7,i+14),loc (7,i+18)] := by
  decide +kernel

private lemma single_clash : ∀ i : Idx, clash [loc (8,i),loc (8,i+1)] := by
  decide +kernel

private lemma table :
    ∀ i r : Idx, 
      let x := loc (4,i)
      let y := loc (4,i+20)
      (pair x y).testBit r = true →
      blockedAt x y (loc (3,i+6)) r ∨ blockedAt x y (loc (5,i+14)) r ∨
      blockedAt x y (loc (0,i)) r := by
  decide +kernel

private lemma missing {s : Finset ℕ} (hs : Realizes s) (i : Idx)
    (hx : loc (4,i) ∈ s) (hy : loc (4,i+20) ∈ s)
    (ha : loc (3,i+6) ∈ s) (hb : loc (5,i+14) ∈ s) (hc : loc (0,i) ∈ s) : False := by
  let x := loc (4,i)
  let y := loc (4,i+20)
  have diff : ∀ j : Idx, loc (4,j) ≠ loc (4,j+20) := by decide +kernel
  have ne : x ≠ y := diff i
  obtain ⟨f,hf,tri⟩ := hs
  obtain ⟨hr,he⟩ := hf x hx y hy ne
  have bad (w) (hw : w ∈ s) (hw' : blockedAt x y w (f x y)) : False := by
    obtain ⟨yw,xw,hh⟩ := hw'
    obtain ⟨hu,hu'⟩ := hf y hy w hw yw
    obtain ⟨hv,hv'⟩ := hf w hw x hx xw.symm
    exact hh ⟨_,hu⟩ ⟨_,hv⟩ hu' hv' (tri x hx y hy w hw ne yw xw)
  rcases table i ⟨_,hr⟩ he with ht|ht|ht
  · exact bad _ ha ht
  · exact bad _ hb ht
  · exact bad _ hc ht

def votes (s : Finset ℕ) (v : V) := bit s (loc v)

def value (s : Finset ℕ) (v : V) :=
  if v.1 < 7 then votes s v else 1 - ((row (v.1-7) v.2).map (votes s)).sum

lemma filled {s : Finset ℕ} (hs : Realizes s) (k : ℕ) (hk : k < 7) (i : Idx) :
    ((line k i).map (value s)).sum = 1 := by
  have b := block hs (central_clash ⟨k,hk⟩ i)
  rw [List.map_map] at b
  change ((row k i).map (votes s)).sum ≤ 1 at b
  have he : (row k i).map (value s) = (row k i).map (votes s) := by
    interval_cases k <;> simp [row,value]
  rw [line,List.map_cons,List.sum_cons,he]
  simp only [value, Nat.add_sub_cancel, if_neg (show ¬ k+7 < 7 by omega)]
  exact Nat.sub_add_cancel b

lemma included {s : Finset ℕ} {v : V} (hv : v.1 < 7) (hn : value s v ≠ 0) : loc v ∈ s := by
  simpa [value,hv,votes,bit] using hn

lemma extremes {s : Finset ℕ} (hs : Realizes s) :
    (∑ i : Idx, votes s (7,i)) ≤ 3 ∧ (∑ i : Idx, votes s (8,i)) ≤ 11 := by
  have h5 (i : Idx) : votes s (7,i) + votes s (7,i+1) + votes s (7,i+5) +
      votes s (7,i+9) + votes s (7,i+14) + votes s (7,i+18) ≤ 1 := by
    simpa [votes,add_assoc] using block hs (five_clash i)
  have h1 (i : Idx) : votes s (8,i) + votes s (8,i+1) ≤ 1 := by
    simpa [votes] using block hs (single_clash i)
  have shift (k : ℕ) (j : Idx) :
      ∑ i : Idx, votes s (k,i+j) = ∑ i : Idx, votes s (k,i) :=
    Equiv.sum_comp (Equiv.addRight j) (fun i => votes s (k,i))
  have a := sum_le_sum (s := (univ : Finset Idx)) (fun i _ => h5 i)
  have b := sum_le_sum (s := (univ : Finset Idx)) (fun i _ => h1 i)
  simp only [sum_add_distrib,shift] at a b
  have h : (∑ _i : Idx, (1 : ℕ)) = 22 := by simp
  omega

private lemma mass (s : Finset ℕ) (sub : s ⊆ range 198) :
    s.card = total (votes s) 0 + total (votes s) 1 + total (votes s) 2 + total (votes s) 3 + total (votes s) 4 + total (votes s) 5 + total (votes s) 6 + total (votes s) 7 + total (votes s) 8 := by
  have hc : s.card = ∑ i ∈ range 198, bit s i := by
    have he : (range 198).filter (fun i => i ∈ s) = s := by
      ext i
      simp
      exact fun hi => mem_range.mp (sub hi)
    unfold bit
    rw [← card_filter,he]
  have block_sum (k : ℕ) :
      total (votes s) k = ∑ i ∈ range 22, bit s (22*k+i) :=
    Fin.sum_univ_eq_sum_range (fun i => bit s (22*k+i)) 22
  simp only [block_sum]
  rw [hc,
    show 198 = 176+22 by rfl, sum_range_add,
    show 176 = 154+22 by rfl, sum_range_add,
    show 154 = 132+22 by rfl, sum_range_add,
    show 132 = 110+22 by rfl, sum_range_add,
    show 110 = 88+22 by rfl, sum_range_add,
    show 88 = 66+22 by rfl, sum_range_add,
    show 66 = 44+22 by rfl, sum_range_add,
    show 44 = 22+22 by rfl, sum_range_add]
  simp only [Nat.mul_zero,zero_add]

theorem certificate {s : Finset ℕ} (hs : Realizes s) (sub : s ⊆ range 198) : s.card ≤ 40 := by
  have hm := central_bound (p := value s) (filled hs) (by
    intro i hi hj ha hb hc
    exact missing hs i (included (by simp) hi) (included (by simp) hj)
      (included (by simp) ha) (included (by simp) hb) (included (by simp) hc))
  have agree (k : ℕ) (hk : k < 7) : total (value s) k = total (votes s) k := by
    unfold total
    simp only [value,hk,if_true]
  rw [agree 0 (by decide), agree 1 (by decide), agree 2 (by decide), agree 3 (by decide), agree 4 (by decide), agree 5 (by decide), agree 6 (by decide)] at hm
  obtain ⟨h5,h1⟩ := extremes hs
  change total (votes s) 7 ≤ 3 at h5
  change total (votes s) 8 ≤ 11 at h1
  rw [mass s sub]
  omega

/-- At most forty vertices occur with eleven line classes. -/
theorem eleven_card [DecidableEq α] (size : 2 ≤ P.card)
    (bd : ∀ x ∈ P, ∀ y ∈ P, d x y < 2*11)
    (rev : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → d y x + 11 = d x y ∨ d x y + 11 = d y x)
    (tri : SendovAverage.Triangle d P 11) :
    P.card ≤ 40 := by
  classical
  have turns : SendovAverage.Turns d P 11 := by
    intro x hx y hy z hz xy yz xz
    rcases tri x hx y hy z hz xy yz xz with h|h <;> omega
  choose! w hw hr using ray_cover d P bd rev turns
  let s := P.image w
  have sub : s ⊆ range 198 := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (hw x hx)
  have pair_bit (x) (hx : x ∈ P) (y) (hy : y ∈ P) (ne : x ≠ y) :
      (pair (w x) (w y)).testBit (d x y) = true := by
    have hh := rev x hx y hy ne
    have hb := bd y hy x hx
    have hb' := bd x hx y hy
    apply has_bit hb' (hr x hx y hy ne)
    have he : opposite (d x y) = d y x := by unfold opposite; split <;> omega
    rw [he]
    exact hr y hy x hx ne.symm
  have inj : Set.InjOn w P := by
    intro x hx y hy hxy
    by_contra hne
    have hh := pair_bit x hx y hy hne
    have h0 : pair (w y) (w y) = 0 := self_zero ⟨_,hw y hy⟩
    rw [hxy,h0] at hh
    simp at hh
  have pos : 0 < P.card := by omega
  obtain ⟨x0,hx0⟩ := card_pos.mp pos
  let _ : Nonempty α := ⟨x0⟩
  choose! v hv hv' using (fun i (hi : i ∈ s) => mem_image.mp hi)
  have sep {i j : ℕ} (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j) : v i ≠ v j := by
    intro he
    exact ne ((hv' i hi).symm.trans ((congrArg w he).trans (hv' j hj)))
  have hs : Realizes s := by
    refine ⟨fun i j => d (v i) (v j),?_,?_⟩
    · intro i hi j hj ne
      refine ⟨bd _ (hv i hi) _ (hv j hj),?_⟩
      have hh := pair_bit _ (hv i hi) _ (hv j hj) (sep hi hj ne)
      rw [hv' i hi,hv' j hj] at hh
      exact hh
    · intro i hi j hj k hk ij jk ik
      exact tri _ (hv i hi) _ (hv j hj) _ (hv k hk) (sep hi hj ij) (sep hj hk jk) (sep hi hk ik)
  exact (card_image_of_injOn inj).symm.le.trans (certificate hs sub)

end SendovEleven

theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3_H1_R2_H4_R2_H2_R1.H1 := by
  intro N hN d bd rev tri
  have b := SendovEleven.eleven_card d Finset.univ (by simpa using hN)
    (fun x _ y _ => bd x y) (fun x _ y _ => rev x y)
    (fun x _ y _ z _ => tri x y z)
  simpa using b
