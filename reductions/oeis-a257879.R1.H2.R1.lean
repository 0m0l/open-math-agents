import OMAReductions.R_oeis_a257879_R1

-- Reduction oeis-a257879.R1.H2.R1 of step oeis-a257879.R1.H2
-- Credit: @a458312

namespace OMA.R_oeis_a257879_R1_H2_R1

open OMA.S_oeis_a257879 OMA.R_oeis_a257879_R1

/-!
For each remaining positive label b, reduce both seed parameters to a finite test.
The first k descents from a large start have sizes 1,...,k, where
k(k+1)/2 < a ≤ (k+1)(k+2)/2. If k exceeds b(b+1)/2, the total possible
displacement from distinct rises smaller than b cannot block a jump of size b.
This extends the initial-run idea noted by @PythonProgrammer77 on A257879.

In the bounded-start case it suffices to check seeds appearing in the finite
zero-seed run. The two walks coincide up to the first use of the new seed by the
reference walk. The finite prefix in H4 may depend on the label and the start.
-/

/-- A quantitative negative-coverage statement for arbitrary nonnegative seeds. -/
def H1 : Prop :=
  ∀ (a : ℕ) (d : ℤ) (b : ℕ), 0 ≤ d → 1 ≤ b →
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ (b+1)^3*5^b*(a+1)+1 ∧ dSeq a d j = -(b : ℤ)

/-- Large starting values, uniformly in the initial difference. -/
def H2 : Prop :=
  ∀ (a : ℕ) (d : ℤ) (b : ℕ), 0 ≤ d → 13 ≤ b →
    let k := b*(b+1)/2+1
    k*(k+1)/2 < a →
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ Nat.sqrt (2*a)+b+2 ∧ dSeq a d j = (b : ℤ)

/-- The first twelve positive labels with a bound uniform in d. -/
def H3 : Prop :=
  ∀ (a : ℕ) (d : ℤ) (b : ℕ), 0 ≤ d → 1 ≤ b → b ≤ 12 →
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ max 107 (Nat.sqrt (2*a)+b+2) ∧ dSeq a d j = (b : ℤ)

/-- A finite certificate per remaining label and bounded initial position. -/
def H4 : Prop :=
  ∀ b : ℕ, 13 ≤ b → ∀ a : ℕ,
    let k := b*(b+1)/2+1
    a ≤ k*(k+1)/2 → ∃ N : ℕ,
      ∀ d ∈ (state a 0 N).2, 0 ≤ d → (b : ℤ) ∈ (state a d N).2

lemma sameLower {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q] (n : ℕ)
    (h : ∀ i : ℕ, 1 ≤ i → i ≤ n → (P i ↔ Q i)) :
    Nat.findGreatest P n = Nat.findGreatest Q n := by
  obtain ⟨hl,hp,hn⟩ := Nat.findGreatest_eq_iff.mp
    (show Nat.findGreatest Q n = Nat.findGreatest Q n from rfl)
  apply Nat.findGreatest_eq_iff.mpr
  refine ⟨hl,fun he => (h _ (by omega) hl).mpr (hp he),?_⟩
  intro i hi hin him
  exact hn hi hin ((h i (by omega) hin).mp him)

lemma firstRising (A : List ℕ) (D : List ℤ) (x : ℕ) :
    {u : ℕ | 0 < u ∧ (u:ℤ) ∉ D ∧ x+u ∉ A}.Nonempty := by
  refine ⟨A.sum+(D.map Int.natAbs).sum+1,by omega,?_,?_⟩
  · intro hm
    have hc : Int.natAbs ((A.sum+(D.map Int.natAbs).sum+1:ℕ):ℤ) ≤
        (D.map Int.natAbs).sum := List.le_sum_of_mem (List.mem_map_of_mem hm)
    rw [Int.natAbs_natCast] at hc
    omega
  · intro hm
    have := List.le_sum_of_mem hm
    omega

lemma seedStep (A : List ℕ) (D E : List ℤ) (d : ℤ) (hd : 0 < d)
    (he : ∀ z : ℤ, z ≠ 0 → (z ∈ E ↔ z=d ∨ z ∈ D))
    (hf : d ∉ (step (A,D)).2) :
    (step (A,E)).1 = (step (A,D)).1 ∧
      ∀ z : ℤ, z ≠ 0 → (z ∈ (step (A,E)).2 ↔ z=d ∨ z ∈ (step (A,D)).2) := by
  unfold step at hf ⊢
  simp only at hf ⊢
  set x := A.getD 0 0
  set p := Nat.findGreatest (fun v => 1 ≤ v ∧ (v:ℤ)-x ∉ D ∧ v ∉ A) (x-1)
  have hlo : Nat.findGreatest (fun v => 1 ≤ v ∧ (v:ℤ)-x ∉ E ∧ v ∉ A) (x-1) = p := by
    refine sameLower _ ?_
    intro i hi hin
    rw [he _ (by omega)]
    simp [show (i:ℤ)-x ≠ d by omega]
  rw [hlo]
  by_cases hp : p ≠ 0
  · rw [if_pos hp,if_pos hp]
    refine ⟨rfl,?_⟩
    intro z hz
    rw [List.mem_cons,List.mem_cons,he z hz]
    tauto
  rw [if_neg hp,if_neg hp]
  rw [if_neg hp] at hf
  let S := {u : ℕ | 0 < u ∧ (u:ℤ) ∉ D ∧ x+u ∉ A}
  let T := {u : ℕ | 0 < u ∧ (u:ℤ) ∉ E ∧ x+u ∉ A}
  have neq : ((sInf S : ℕ):ℤ) ≠ d := by
    intro h
    exact hf (List.mem_cons.mpr (.inl h.symm))
  have hs : sInf S ∈ S := Nat.sInf_mem (firstRising A D x)
  have ht : sInf T ∈ T := Nat.sInf_mem (firstRising A E x)
  have eq : sInf T = sInf S := by
    apply le_antisymm
    · refine Nat.sInf_le (show sInf S ∈ T from ⟨hs.1,?_,hs.2.2⟩)
      rw [he _ (by have := hs.1; omega)]
      exact not_or.mpr ⟨neq,hs.2.1⟩
    · refine Nat.sInf_le (show sInf T ∈ S from ⟨ht.1,?_,ht.2.2⟩)
      exact fun he' => ht.2.1 ((he _ (by have := ht.1; omega)).mpr (.inr he'))
  change (x+sInf T)::A = (x+sInf S)::A ∧
    ∀ z : ℤ, z ≠ 0 → (z ∈ ((sInf T:ℕ):ℤ)::E ↔ z=d ∨ z ∈ ((sInf S:ℕ):ℤ)::D)
  rw [eq]
  refine ⟨rfl,?_⟩
  intro z hz
  rw [List.mem_cons,List.mem_cons,he z hz]
  tauto

lemma referenceTransfer (a : ℕ) (d : ℤ) (hd : 0 < d) (n : ℕ)
    (hf : d ∉ (state a 0 n).2) :
    (state a d n).1 = (state a 0 n).1 ∧
      ∀ z : ℤ, z ≠ 0 → (z ∈ (state a d n).2 ↔ z=d ∨ z ∈ (state a 0 n).2) := by
  induction n with
  | zero => simp [state]; grind
  | succ n ih =>
    have hprev : d ∉ (state a 0 n).2 := by
      intro h
      have hh := (step_spec (state a 0 n).1 (state a 0 n).2)
      obtain ⟨v,e,he,_⟩ := hh
      apply hf
      change d ∈ (step ((state a 0 n).1,(state a 0 n).2)).2
      rw [he]
      exact List.mem_cons.mpr (.inr h)
    obtain ⟨he,hz⟩ := ih hprev
    rw [state,state]
    rw [show state a d n = ((state a 0 n).1,(state a d n).2) by rw [← he]]
    exact seedStep _ _ _ d hd hz hf

lemma pointIndex (a : ℕ) (d z : ℤ) (n : ℕ) (hz : z ∈ (state a d n).2) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n+1 ∧ dSeq a d j = z := by
  have hm := List.mem_reverse.mpr hz
  obtain ⟨i,hi,he⟩ := List.getElem_of_mem hm
  have hl := hi
  rw [List.length_reverse,(inv a d n).2.2.2.1] at hl
  refine ⟨i+1,by omega,by omega,?_⟩
  change (state a d (i+1)).2.reverse.getD i 0 = z
  rw [snd_getD_le a d i (i+1) i (by omega) (by omega),
    ← snd_getD_le a d i n i (by omega) (by omega), List.getD_eq_getElem _ _ hi]
  exact he

lemma seedMem (a : ℕ) (d : ℤ) (n : ℕ) : d ∈ (state a d n).2 := by
  induction n with
  | zero => simp [state]
  | succ n ih =>
    obtain ⟨v,e,he,_⟩ := step_spec (state a d n).1 (state a d n).2
    change d ∈ (step ((state a d n).1,(state a d n).2)).2
    rw [he]
    exact List.mem_cons.mpr (.inr ih)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a257879_R1.H2 := by
  intro h1 h2 h3 h4 a d hd z hz
  rcases lt_trichotomy z 0 with hn|he|hp
  · obtain ⟨j,hj,_,hjz⟩ := h1 a d (-z).toNat hd (by omega)
    exact ⟨j,hj,by omega⟩
  · obtain ⟨j,hj,_,hjz⟩ := pointIndex a d d 0 (seedMem _ _ _)
    exact ⟨j,hj,by omega⟩
  let b := z.toNat
  have hb : (b:ℤ) = z := by unfold b;omega
  rw [← hb]
  by_cases hs : b ≤ 12
  · obtain ⟨j,hj,_,hjz⟩ := h3 a d b hd (by omega) hs
    exact ⟨j,hj,hjz⟩
  let k := b*(b+1)/2+1
  rcases lt_or_ge (k*(k+1)/2) a with hl|hl
  · obtain ⟨j,hj,_,hjz⟩ := h2 a d b hd (by omega) hl
    exact ⟨j,hj,hjz⟩
  obtain ⟨N,hN⟩ := h4 b (by omega) a hl
  have hu : (b:ℤ) ∈ (state a d N).2 := by
    by_cases h : d ∈ (state a 0 N).2
    · exact hN d h hd
    have hpos : 0 < d := by
      by_contra! hle
      exact h (by rw [show d=0 by omega];exact seedMem _ _ _)
    have h0 := hN 0 (seedMem _ _ _) le_rfl
    exact ((referenceTransfer a d hpos N h).2 (b:ℤ) (by omega)).mpr (.inr h0)
  obtain ⟨j,hj,_,hjz⟩ := pointIndex a d _ N hu
  exact ⟨j,hj,hjz⟩

end OMA.R_oeis_a257879_R1_H2_R1
