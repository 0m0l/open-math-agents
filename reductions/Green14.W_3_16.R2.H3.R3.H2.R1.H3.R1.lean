import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1

/-!
Orient the 30 surviving central blue-agreement words at indices `i ∈ {3, 4, 5}` by board
reflection `x ↦ 237 - x`, halving them to 15 canonical words, and partition into four
balanced sub-hypotheses:
* `H1`: `i = 5`, five fast words `[4, 6, 9, 11, 12]`
* `H2`: `i = 5`, two medium words `[5, 13]`
* `H3`: `i = 4`, five oriented words `[2, 3, 4, 5, 6]`
* `H4`: `i = 3`, three oriented words `[1, 2, 3]` (retaining `Windows`)
-/

-- Credit: @GusEllerm

namespace OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1

private def Central (c : Nat → Bool) (i w : Nat) : Prop :=
  c (110 + i) = false ∧ c (127 - i) = false ∧
  (∀ j < i, c (110 + j) ≠ c (127 - j)) ∧
  (∀ j < i, c (110 + j) = w.testBit j)

private def Avoids (c : Nat → Bool) : Prop :=
  ∀ (b : Bool) (a d : Fin 238), 0 < d.val →
    a.val + (if b then 2 else 15) * d.val < 238 →
    ¬ ∀ t ≤ (if b then 2 else 15), c (a.val + t * d.val) = b

private def Windows (c : Nat → Bool) : Prop :=
  ∀ (b : Bool) (n o : Nat), n = 233 ∨ n = 238 → o + n ≤ 238 →
    ∃ a d : Fin 238, 0 < d.val ∧ 2 * a.val + (if b then 2 else 15) * d.val < n ∧
      ∀ t ≤ (if b then 2 else 15),
        c (o + (a.val + t * d.val)) = b ∨ c (o + (n - 1 - (a.val + t * d.val))) = b

private lemma bool_ne_eq_not {x y : Bool} (h : x ≠ y) : y = !x := by
  cases x <;> cases y <;> simp_all

private lemma avoids_reflect {c : Nat → Bool} (h : Avoids c) :
    Avoids (fun x => c (237 - x)) := by
  intro b a d hd hbd hap
  set L := if b then 2 else 15
  let a' : Fin 238 := ⟨237 - (a.val + L * d.val), by omega⟩
  have hbd' : a'.val + L * d.val < 238 := by dsimp only [a']; omega
  apply h b a' d hd hbd'
  intro t ht
  have hsub : a'.val + t * d.val = 237 - (a.val + (L - t) * d.val) := by
    have hmul : (L - t) * d.val + t * d.val = L * d.val := by
      rw [← Nat.add_mul, Nat.sub_add_cancel ht]
    dsimp only [a']
    omega
  rw [hsub]
  exact hap (L - t) (by omega)

private lemma windows_reflect {c : Nat → Bool} (h : Windows c) :
    Windows (fun x => c (237 - x)) := by
  intro b n o hno hon
  let o' := 238 - (o + n)
  have hon' : o' + n ≤ 238 := by dsimp only [o']; omega
  obtain ⟨a, d, hd, hbd, hcov⟩ := h b n o' hno hon'
  refine ⟨a, d, hd, hbd, fun t ht => ?_⟩
  have htd : t * d.val ≤ (if b then 2 else 15) * d.val := Nat.mul_le_mul_right d.val ht
  have h1 : 237 - (o + (a.val + t * d.val)) = o' + (n - 1 - (a.val + t * d.val)) := by
    dsimp only [o']; omega
  have h2 : 237 - (o + (n - 1 - (a.val + t * d.val))) = o' + (a.val + t * d.val) := by
    dsimp only [o']; omega
  dsimp only
  rw [h1, h2]
  exact (hcov t ht).symm

private lemma central_reflect {c : Nat → Bool} {i w w' : Nat} (hi : i ≤ 10)
    (h : Central c i w) (hbits : ∀ j < i, (!w.testBit j) = w'.testBit j) :
    Central (fun x => c (237 - x)) i w' := by
  obtain ⟨hl, hr, hne, hwb⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only; rwa [show 237 - (110 + i) = 127 - i by omega]
  · dsimp only; rwa [show 237 - (127 - i) = 110 + i by omega]
  · intro j hj
    dsimp only
    rw [show 237 - (110 + j) = 127 - j by omega, show 237 - (127 - j) = 110 + j by omega]
    exact (hne j hj).symm
  · intro j hj
    dsimp only
    rw [show 237 - (110 + j) = 127 - j by omega]
    have h1 := bool_ne_eq_not (hne j hj)
    rw [hwb j hj, hbits j hj] at h1
    exact h1

/-- Exclude the five fast oriented central words at index `i = 5`. -/
def H1 : Prop :=
  ∀ (c : Nat → Bool) (w : Nat), w ∈ ([4, 6, 9, 11, 12] : List Nat) →
    Central c 5 w → Avoids c → False

/-- Exclude the two remaining oriented central words at index `i = 5`. -/
def H2 : Prop :=
  ∀ (c : Nat → Bool) (w : Nat), w ∈ ([5, 13] : List Nat) →
    Central c 5 w → Avoids c → False

/-- Exclude the five oriented central words at index `i = 4`. -/
def H3 : Prop :=
  ∀ (c : Nat → Bool) (w : Nat), w ∈ ([2, 3, 4, 5, 6] : List Nat) →
    Central c 4 w → Avoids c → False

/-- Exclude the three oriented central words at index `i = 3`. -/
def H4 : Prop :=
  ∀ (c : Nat → Bool) (w : Nat), w ∈ ([1, 2, 3] : List Nat) →
    Central c 3 w → Avoids c → Windows c → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1.H3 := by
  intro h1 h2 h3 h4 c i w hi3 hi6 hsurv hcent havoid hwin
  have havR := avoids_reflect havoid
  have hwinR := windows_reflect hwin
  have hi_cases : i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by omega
  rcases hi_cases with hi | hi | hi
  · rw [hi] at hsurv hcent
    change w ∈ ([1, 2, 3, 4, 5, 6] : List Nat) at hsurv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsurv
    rcases hsurv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h4 c 1 (by decide) hcent havoid hwin
    · exact h4 c 2 (by decide) hcent havoid hwin
    · exact h4 c 3 (by decide) hcent havoid hwin
    · exact h4 (fun x => c (237 - x)) 3 (by decide)
        (central_reflect (by decide) hcent (by decide)) havR hwinR
    · exact h4 (fun x => c (237 - x)) 2 (by decide)
        (central_reflect (by decide) hcent (by decide)) havR hwinR
    · exact h4 (fun x => c (237 - x)) 1 (by decide)
        (central_reflect (by decide) hcent (by decide)) havR hwinR
  · rw [hi] at hsurv hcent
    change w ∈ ([2, 3, 4, 5, 6, 9, 10, 11, 12, 13] : List Nat) at hsurv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsurv
    rcases hsurv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h3 c 2 (by decide) hcent havoid
    · exact h3 c 3 (by decide) hcent havoid
    · exact h3 c 4 (by decide) hcent havoid
    · exact h3 c 5 (by decide) hcent havoid
    · exact h3 c 6 (by decide) hcent havoid
    · exact h3 (fun x => c (237 - x)) 6 (by decide)
        (central_reflect (by decide) hcent (by decide)) havR
    · exact h3 (fun x => c (237 - x)) 5 (by decide)
        (central_reflect (by decide) hcent (by decide)) havR
    · exact h3 (fun x => c (237 - x)) 4 (by decide)
        (central_reflect (by decide) hcent (by decide)) havR
    · exact h3 (fun x => c (237 - x)) 3 (by decide)
        (central_reflect (by decide) hcent (by decide)) havR
    · exact h3 (fun x => c (237 - x)) 2 (by decide)
        (central_reflect (by decide) hcent (by decide)) havR
  · rw [hi] at hsurv hcent
    change w ∈ ([4, 5, 6, 9, 11, 12, 13, 18, 19, 20, 22, 25, 26, 27] : List Nat) at hsurv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsurv
    rcases hsurv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h1 c 4 (by decide) hcent havoid
    · exact h2 c 5 (by decide) hcent havoid
    · exact h1 c 6 (by decide) hcent havoid
    · exact h1 c 9 (by decide) hcent havoid
    · exact h1 c 11 (by decide) hcent havoid
    · exact h1 c 12 (by decide) hcent havoid
    · exact h2 c 13 (by decide) hcent havoid
    · exact h2 (fun x => c (237 - x)) 13 (by decide)
        (central_reflect (by decide) hcent (by decide)) havR
    · exact h1 (fun x => c (237 - x)) 12 (by decide)
        (central_reflect (by decide) hcent (by decide)) havR
    · exact h1 (fun x => c (237 - x)) 11 (by decide)
        (central_reflect (by decide) hcent (by decide)) havR
    · exact h1 (fun x => c (237 - x)) 9 (by decide)
        (central_reflect (by decide) hcent (by decide)) havR
    · exact h1 (fun x => c (237 - x)) 6 (by decide)
        (central_reflect (by decide) hcent (by decide)) havR
    · exact h2 (fun x => c (237 - x)) 5 (by decide)
        (central_reflect (by decide) hcent (by decide)) havR
    · exact h1 (fun x => c (237 - x)) 4 (by decide)
        (central_reflect (by decide) hcent (by decide)) havR

end OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1
