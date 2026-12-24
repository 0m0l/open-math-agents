import OMAReductions.R_Erdos273_erdos_273_R1_H2_R1

namespace OMA.R_Erdos273_erdos_273_R1_H2_R1_H2_R1

/-- Six classes cover 74 positions in a period of 120. -/
def H1 : Prop :=
  let seed : Finset ℕ := {5,7,11,13,31,41}
  let residue (p : ℕ) : ℕ :=
    if p = 5 then 0 else if p = 7 ∨ p = 11 then 1 else if p = 31 then 3 else 2
  let holes : Finset ℕ :=
    {5,6,9,10,15,17,18,22,23,27,29,30,34,35,39,45,46,47,53,54,57,58,59,
     65,66,69,70,75,77,78,83,87,89,90,94,95,99,102,105,106,107,113,114,117,118,119}
  (∀ p ∈ seed, Nat.Prime p ∧ 5 ≤ p ∧ p-1 ∣ 120) ∧
  ∀ i : Fin 120, i.val ∉ holes →
    ∃ p ∈ seed, i.val % (p-1) = residue p % (p-1)

set_option maxRecDepth 4096 in
theorem seed_certificate : H1 := by
  unfold H1
  decide +kernel

/-- Group the lifts of the 46 holes into blocks with enough distinct
candidate primes in every subfamily. Blocks may overlap. -/
def H2 : Prop :=
  let seed : Finset ℕ := {5,7,11,13,31,41}
  let holes : Finset ℕ :=
    {5,6,9,10,15,17,18,22,23,27,29,30,34,35,39,45,46,47,53,54,57,58,59,
     65,66,69,70,75,77,78,83,87,89,90,94,95,99,102,105,106,107,113,114,117,118,119}
  let choices (L r : ℕ) (B : Finset ℕ) : Finset ℕ :=
    (Finset.range (L+2)).filter fun p =>
      p ∉ seed ∧ Nat.Prime p ∧ 5 ≤ p ∧ p-1 ∣ L ∧
      ∀ x ∈ B, x % (p-1) = r % (p-1)
  ∃ L k : ℕ, 0 < L ∧ 120 ∣ L ∧
    ∃ (B : Fin k → Finset ℕ) (r : Fin k → ℕ),
      (∀ x : Fin L, x.val % 120 ∈ holes → ∃ i, x.val ∈ B i) ∧
      ∀ I : Finset (Fin k), I.card ≤ (I.biUnion fun i => choices L (r i) (B i)).card

theorem main : H1 → H2 → OMA.R_Erdos273_erdos_273_R1_H2_R1.H2 := by
  classical
  let seed : Finset ℕ := {5,7,11,13,31,41}
  let residue (p : ℕ) : ℕ :=
    if p = 5 then 0 else if p = 7 ∨ p = 11 then 1 else if p = 31 then 3 else 2
  let holes : Finset ℕ :=
    {5,6,9,10,15,17,18,22,23,27,29,30,34,35,39,45,46,47,53,54,57,58,59,
     65,66,69,70,75,77,78,83,87,89,90,94,95,99,102,105,106,107,113,114,117,118,119}
  let choices (L r : ℕ) (B : Finset ℕ) : Finset ℕ :=
    (Finset.range (L+2)).filter fun p =>
      p ∉ seed ∧ Nat.Prime p ∧ 5 ≤ p ∧ p-1 ∣ L ∧
      ∀ x ∈ B, x % (p-1) = r % (p-1)
  unfold H1 H2
  dsimp only
  rintro ⟨valid,cover⟩ ⟨L,k,hL,hdiv,B,r,blocks,hall⟩
  obtain ⟨f,inj,hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun i => choices L (r i) (B i))).mp hall
  have good := fun i : Fin k => (Finset.mem_filter.mp (hf i)).2
  let a (p : ℕ) := if h : ∃ i, f i = p then r h.choose else residue p
  apply OMA.R_Erdos273_erdos_273_R1_H2_R1.improve_of_cover
  refine ⟨seed ∪ Finset.univ.image f,a,⟨5,Finset.mem_union_left _ (by decide)⟩,?_,?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with hs | ht
    · exact ⟨(valid p hs).1,(valid p hs).2.1⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    exact ⟨(good i).2.1,(good i).2.2.1⟩
  · intro n _
    by_cases h : n % 120 ∈ holes
    · have h' : n % L % 120 ∈ holes := by rwa [Nat.mod_mod_of_dvd _ hdiv]
      obtain ⟨i,hi⟩ := blocks ⟨n % L,Nat.mod_lt _ hL⟩ h'
      refine ⟨f i,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),?_⟩
      have e : ∃ j, f j = f i := ⟨i,rfl⟩
      have eq := (good i).2.2.2.2 (n % L) hi
      rw [Nat.mod_mod_of_dvd _ (good i).2.2.2.1] at eq
      simpa only [a,dif_pos e,inj e.choose_spec] using eq
    · obtain ⟨p,hp,eq⟩ := cover ⟨n % 120,Nat.mod_lt _ (by decide)⟩ h
      refine ⟨p,Finset.mem_union_left _ hp,?_⟩
      have ne : ¬ ∃ i, f i = p := by
        rintro ⟨i,rfl⟩
        exact (good i).1 hp
      simpa only [a,dif_neg ne,Nat.mod_mod_of_dvd _ (valid p hp).2.2] using eq

end OMA.R_Erdos273_erdos_273_R1_H2_R1_H2_R1
