import OMAReductions.R_Green14_W_3_16_R2_H3_R2
import Mathlib

-- Credit: @bigdegenenergy

/-!
Check three local refutations using their unit propagation hints. Every input
clause follows from a red triple constraint or one of the central pair colors.
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H1

private theorem red_clause (c : Nat → Bool)
    (noRed : ∀ a d : Nat, 0 < d → a+2*d < 238 → ¬ ∀ t ≤ 2, c (a+t*d) = true)
    (a d : Nat) (hd : 0 < d) (he : a+2*d < 238) :
    c a ≠ true ∨ c (a+d) ≠ true ∨ c (a+2*d) ≠ true := by
  classical
  by_contra h
  have hzero : c a = true := Classical.byContradiction fun hn => h (Or.inl hn)
  have hone : c (a+d) = true := Classical.byContradiction fun hn => h (Or.inr (Or.inl hn))
  have htwo : c (a+2*d) = true := Classical.byContradiction fun hn => h (Or.inr (Or.inr hn))
  apply noRed a d hd he
  intro t ht
  rcases show t=0 ∨ t=1 ∨ t=2 by omega with rfl | rfl | rfl
  · simpa using hzero
  · simpa using hone
  · exact htwo

private theorem disagree_clauses {x y : Bool} (h : x ≠ y) :
    (x = true ∨ y = true) ∧ (x ≠ true ∨ y ≠ true) := by
  cases x <;> cases y <;> simp_all

set_option maxHeartbeats 2000000 in
private theorem none_impossible (c : Nat → Bool)
    (noRed : ∀ a d : Nat, 0 < d → a+2*d < 238 → ¬ ∀ t ≤ 2, c (a+t*d) = true)
    (hne : ∀ j < 8, c (110+j) ≠ c (127-j)) : False := by
  have h6 := red_clause c noRed 115 1 (by decide) (by decide)
  have h10 := red_clause c noRed 119 1 (by decide) (by decide)
  have h11 := red_clause c noRed 120 1 (by decide) (by decide)
  have h16 := red_clause c noRed 125 1 (by decide) (by decide)
  have h18 := red_clause c noRed 111 2 (by decide) (by decide)
  have h20 := red_clause c noRed 113 2 (by decide) (by decide)
  have h27 := red_clause c noRed 120 2 (by decide) (by decide)
  have h29 := red_clause c noRed 122 2 (by decide) (by decide)
  have h31 := red_clause c noRed 110 3 (by decide) (by decide)
  have h42 := red_clause c noRed 121 3 (by decide) (by decide)
  have h45 := red_clause c noRed 112 4 (by decide) (by decide)
  have h46 := red_clause c noRed 113 4 (by decide) (by decide)
  have h49 := red_clause c noRed 116 4 (by decide) (by decide)
  have h53 := red_clause c noRed 110 5 (by decide) (by decide)
  have h55 := red_clause c noRed 112 5 (by decide) (by decide)
  have h60 := red_clause c noRed 117 5 (by decide) (by decide)
  have h67 := red_clause c noRed 110 7 (by decide) (by decide)
  have h70 := red_clause c noRed 113 7 (by decide) (by decide)
  have h73 := (disagree_clauses (hne 0 (by decide))).1
  have h75 := (disagree_clauses (hne 1 (by decide))).1
  have h77 := (disagree_clauses (hne 2 (by decide))).1
  have h79 := (disagree_clauses (hne 3 (by decide))).1
  have h83 := (disagree_clauses (hne 5 (by decide))).1
  have h85 := (disagree_clauses (hne 6 (by decide))).1
  have h87 := (disagree_clauses (hne 7 (by decide))).1
  have h89 : c 124 ≠ true ∨ c 126 ≠ true ∨ c 127 ≠ true := by
    clear * - h16 h77 h29 h42 h83 h85 h6 h45 h87
    tauto
  have h90 : c 126 ≠ true ∨ c 127 ≠ true := by
    clear * - h16 h77 h89 h79 h70 h87 h55 h20 h83
    tauto
  have h91 : c 113 ≠ true ∨ c 127 ≠ true := by
    clear * - h90 h75 h18 h70 h83 h87 h60
    tauto
  have h92 : c 124 ≠ true ∨ c 127 ≠ true := by
    clear * - h42 h85 h49 h87 h60 h6 h83
    tauto
  have h93 : c 127 ≠ true := by
    clear * - h91 h79 h92
    tauto
  have h94 : c 110 = true := by
    clear * - h93 h73
    tauto
  have h95 : c 120 ≠ true ∨ c 124 ≠ true := by
    clear * - h94 h27 h53 h83
    tauto
  have h96 : c 124 ≠ true := by
    clear * - h94 h67 h87 h95
    tauto
  have h97 : c 113 = true := by
    clear * - h96 h79
    tauto
  have h98 : c 116 ≠ true := by
    clear * - h97 h94 h31
    tauto
  have h99 : c 121 = true := by
    clear * - h98 h85
    tauto
  have h100 : c 117 ≠ true := by
    clear * - h99 h97 h46
    tauto
  have h101 : c 120 = true := by
    clear * - h100 h87
    tauto
  have h102 : c 115 ≠ true := by
    clear * - h101 h94 h53
    tauto
  have h103 : c 122 ≠ true := by
    clear * - h101 h99 h11
    tauto
  have h104 : c 119 ≠ true := by
    clear * - h101 h99 h10
    tauto
  clear * - h102 h103 h83
  tauto

set_option maxHeartbeats 2000000 in
private theorem six_impossible (c : Nat → Bool)
    (noRed : ∀ a d : Nat, 0 < d → a+2*d < 238 → ¬ ∀ t ≤ 2, c (a+t*d) = true)
    (hne : ∀ j < 6, c (110+j) ≠ c (127-j))
    (hLeft : c 116 = true) (hRight : c 121 = true) : False := by
  have h54 := red_clause c noRed 111 5 (by decide) (by decide)
  have h59 := red_clause c noRed 116 5 (by decide) (by decide)
  have h75 := (disagree_clauses (hne 1 (by decide))).1
  have h85 := hLeft
  have h86 := hRight
  have h87 : c 111 ≠ true := by
    clear * - h85 h86 h54
    tauto
  have h88 : c 126 ≠ true := by
    clear * - h86 h85 h59
    tauto
  clear * - h87 h88 h75
  tauto

set_option maxHeartbeats 2000000 in
private theorem seven_impossible (c : Nat → Bool)
    (noRed : ∀ a d : Nat, 0 < d → a+2*d < 238 → ¬ ∀ t ≤ 2, c (a+t*d) = true)
    (hne : ∀ j < 7, c (110+j) ≠ c (127-j))
    (hLeft : c 117 = true) (hRight : c 120 = true) : False := by
  have h35 := red_clause c noRed 114 3 (by decide) (by decide)
  have h38 := red_clause c noRed 117 3 (by decide) (by decide)
  have h81 := (disagree_clauses (hne 4 (by decide))).1
  have h87 := hLeft
  have h88 := hRight
  have h89 : c 114 ≠ true := by
    clear * - h87 h88 h35
    tauto
  have h90 : c 123 ≠ true := by
    clear * - h88 h87 h38
    tauto
  clear * - h89 h90 h81
  tauto

theorem agreement : OMA.R_Green14_W_3_16_R2_H3_R2.H1 := by
  classical
  intro c noRed
  have someMatch : ∃ i < 8, c (110+i) = c (127-i) := by
    by_contra! noMatch
    exact none_impossible c noRed noMatch
  let i := Nat.find someMatch
  obtain ⟨hi,he⟩ := Nat.find_spec someMatch
  have earlier (j : Nat) (hj : j < i) : c (110+j) ≠ c (127-j) := by
    intro h
    exact Nat.find_min someMatch hj ⟨by omega,h⟩
  refine ⟨i,hi,he,earlier,?_⟩
  intro left
  have right : c (127-i) = true := he.symm.trans left
  by_contra h
  rcases show i = 6 ∨ i = 7 by omega with hi6 | hi7
  · exact six_impossible c noRed (fun j hj => earlier j (by omega))
      (by simpa only [hi6] using left) (by simpa only [hi6] using right)
  · exact seven_impossible c noRed (fun j hj => earlier j (by omega))
      (by simpa only [hi7] using left) (by simpa only [hi7] using right)

end OMA.P_Green14_W_3_16_R2_H3_R2_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2.H1 := by
  exact OMA.P_Green14_W_3_16_R2_H3_R2_H1.agreement
