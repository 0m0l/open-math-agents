import OMAReductions.R_oeis_a336344_R1_H2_R2

-- Credit: @RGerhardt-Pressmind
-- Reconstruct each pair of coprime integers from its two continued fractions.
open OMA.S_oeis_a336344

private def cv (last : ℕ) : List ℕ → ℕ × ℕ
  | [] => (last, 1)
  | a::w => let p := cv last w; (a*p.1+p.2, p.1)

private theorem cv_spec (v : ℕ) (hv : 2 ≤ v) (w : List ℕ)
    (hw : ∀ a ∈ w, 1 ≤ a) :
    let p := cv v w
    0 < p.2 ∧ p.2 < p.1 ∧ Nat.gcd p.1 p.2 = 1 ∧ cfLen p.1 p.2 = w.length+1 := by
  induction w with
  | nil =>
    change 0 < 1 ∧ 1 < v ∧ Nat.gcd v 1 = 1 ∧ cfLen v 1 = 1
    refine ⟨by decide, by omega, by simp, ?_⟩
    rw [OMA.R_oeis_a336344_R1_H2_R2.euclid_step v 1 (by decide), Nat.mod_one]
    rw [cfLen]
  | cons a w ih =>
    have ha := hw a (by simp)
    obtain ⟨hp, hl, hg, hc⟩ := ih (fun x hx => hw x (by simp [hx]))
    let p := cv v w
    change 0 < p.2 at hp
    change p.2 < p.1 at hl
    have hpos : 0 < p.1 := by omega
    have hmod : (a*p.1+p.2)%p.1 = p.2 := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hl]
    change 0 < p.1 ∧ p.1 < a*p.1+p.2 ∧ Nat.gcd (a*p.1+p.2) p.1 = 1 ∧
      cfLen (a*p.1+p.2) p.1 = (a::w).length+1
    refine ⟨hpos, ?_, ?_, ?_⟩
    · have hmul := Nat.mul_le_mul_right p.1 ha
      simp only [one_mul] at hmul
      omega
    · rw [Nat.gcd_comm, Nat.gcd_rec, hmod, Nat.gcd_comm]
      exact hg
    · rw [OMA.R_oeis_a336344_R1_H2_R2.euclid_step _ _ hpos, hmod]
      exact congrArg (·+1) hc

private def hasWitness (n : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n^2) (k^2) = 2*cfLen n k

private theorem fromCV (n k l l' : ℕ) (a b : List ℕ) (hk : 1 ≤ k) (hle : k ≤ n)
    (hl : 2 ≤ l) (hl' : 2 ≤ l')
    (ha : ∀ x ∈ a, 1 ≤ x) (hb : ∀ x ∈ b, 1 ≤ x)
    (h1 : cv l a = (n,k)) (h2 : cv l' b = (n^2,k^2))
    (hsize : b.length+1 = 2*(a.length+1)) : hasWitness n := by
  have c := cv_spec l hl a ha
  have d := cv_spec l' hl' b hb
  rw [h1] at c
  rw [h2] at d
  exact ⟨k, hk, hle, c.2.2.1, d.2.2.2.trans (hsize.trans (congrArg (2*·) c.2.2.2.symm))⟩

private theorem progression_0 (n : ℕ) (hn : 71 ≤ n) (hr : n % 256 = 34) : hasWitness n := by
  let u := n/256 - 2
  by_cases h : 2 ≤ n/256
  · have eqn : n = 256*u+546 := by dsimp [u]; omega
    rw [eqn]
    apply fromCV _ (128*u+269) (2) (6) [2, 16*u+33, 1, 1, 1] [4, 4*u+8, 2, 1, 9, 1, 1*u+1, 4, 1, 2, 1]
    · omega
    · omega
    · omega
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · apply Prod.ext <;> simp only [cv] <;> ring
    · apply Prod.ext <;> simp only [cv] <;> ring
    · rfl
  · have hs : n=290 := by omega
    rcases hs with rfl
    exact ⟨39, by decide, by decide, by decide, by decide +kernel⟩

private theorem progression_1 (n : ℕ) (hn : 71 ≤ n) (hr : n % 256 = 114) : hasWitness n := by
  let u := n/256 - 1
  by_cases h : 1 ≤ n/256
  · have eqn : n = 256*u+370 := by dsimp [u]; omega
    rw [eqn]
    apply fromCV _ (128*u+181) (2) (11) [2, 16*u+22, 1, 1, 1] [4, 4*u+5, 1, 1, 2, 6, 1*u+1, 3, 1, 1, 1]
    · omega
    · omega
    · omega
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · apply Prod.ext <;> simp only [cv] <;> ring
    · apply Prod.ext <;> simp only [cv] <;> ring
    · rfl
  · have hs : n=114 := by omega
    rcases hs with rfl
    exact ⟨37, by decide, by decide, by decide, by decide +kernel⟩

private theorem progression_2 (n : ℕ) (hn : 71 ≤ n) (hr : n % 256 = 130) : hasWitness n := by
  let u := n/256 - 1
  by_cases h : 1 ≤ n/256
  · have eqn : n = 256*u+386 := by dsimp [u]; omega
    rw [eqn]
    apply fromCV _ (128*u+189) (2) (3) [2, 16*u+23, 1, 1, 1] [4, 4*u+5, 1, 5, 2, 2, 1*u+1, 11, 1, 1, 1]
    · omega
    · omega
    · omega
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · apply Prod.ext <;> simp only [cv] <;> ring
    · apply Prod.ext <;> simp only [cv] <;> ring
    · rfl
  · have hs : n=130 := by omega
    rcases hs with rfl
    exact ⟨3, by decide, by decide, by decide, by decide +kernel⟩

private theorem progression_3 (n : ℕ) (hn : 71 ≤ n) (hr : n % 256 = 146) : hasWitness n := by
  let u := n/256 - 2
  by_cases h : 2 ≤ n/256
  · have eqn : n = 256*u+658 := by dsimp [u]; omega
    rw [eqn]
    apply fromCV _ (128*u+325) (2) (2) [2, 16*u+40, 1, 1, 1] [4, 4*u+10, 10, 1, 1, 1, 1*u+1, 1, 8, 1, 5]
    · omega
    · omega
    · omega
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · apply Prod.ext <;> simp only [cv] <;> ring
    · apply Prod.ext <;> simp only [cv] <;> ring
    · rfl
  · have hs : n=146 ∨ n=402 := by omega
    rcases hs with rfl | rfl
    · exact ⟨23, by decide, by decide, by decide, by decide +kernel⟩
    · exact ⟨23, by decide, by decide, by decide, by decide +kernel⟩

private theorem progression_4 (n : ℕ) (hn : 71 ≤ n) (hr : n % 256 = 210) : hasWitness n := by
  let u := n/256 - 1
  by_cases h : 1 ≤ n/256
  · have eqn : n = 256*u+466 := by dsimp [u]; omega
    rw [eqn]
    apply fromCV _ (128*u+229) (2) (4) [2, 16*u+28, 1, 1, 1] [4, 4*u+7, 10, 1, 1, 1, 1*u+1, 6, 1, 2, 1]
    · omega
    · omega
    · omega
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · apply Prod.ext <;> simp only [cv] <;> ring
    · apply Prod.ext <;> simp only [cv] <;> ring
    · rfl
  · have hs : n=210 := by omega
    rcases hs with rfl
    exact ⟨13, by decide, by decide, by decide, by decide +kernel⟩

private theorem progression_5 (n : ℕ) (hn : 71 ≤ n) (hr : n % 256 = 226) : hasWitness n := by
  let u := n/256 - 1
  by_cases h : 1 ≤ n/256
  · have eqn : n = 256*u+482 := by dsimp [u]; omega
    rw [eqn]
    apply fromCV _ (128*u+245) (2) (7) [1, 1, 16*u+29, 1, 1, 1] [3, 1, 4*u+6, 1, 2, 1, 1, 3, 1, 1*u+1, 8, 1, 1]
    · omega
    · omega
    · omega
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · apply Prod.ext <;> simp only [cv] <;> ring
    · apply Prod.ext <;> simp only [cv] <;> ring
    · rfl
  · have hs : n=226 := by omega
    rcases hs with rfl
    exact ⟨29, by decide, by decide, by decide, by decide +kernel⟩

private theorem progression_6 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 10) : hasWitness n := by
  let u := n/2048 - 2
  by_cases h : 2 ≤ n/2048
  · have eqn : n = 2048*u+4106 := by dsimp [u]; omega
    rw [eqn]
    apply fromCV _ (1024*u+2045) (3) (9) [2, 64*u+127, 1, 4] [4, 16*u+31, 1, 8, 6, 1, 1*u+1, 7, 16]
    · omega
    · omega
    · omega
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · apply Prod.ext <;> simp only [cv] <;> ring
    · apply Prod.ext <;> simp only [cv] <;> ring
    · rfl
  · have hs : n=2058 := by omega
    rcases hs with rfl
    exact ⟨59, by decide, by decide, by decide, by decide +kernel⟩

private theorem progression_7 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 26) : hasWitness n := by
  let u := n/2048 - 2
  by_cases h : 2 ≤ n/2048
  · have eqn : n = 2048*u+4122 := by dsimp [u]; omega
    rw [eqn]
    apply fromCV _ (1024*u+2053) (5) (24) [2, 64*u+128, 3] [4, 16*u+32, 63, 1, 1*u+1, 40, 1]
    · omega
    · omega
    · omega
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · apply Prod.ext <;> simp only [cv] <;> ring
    · apply Prod.ext <;> simp only [cv] <;> ring
    · rfl
  · have hs : n=2074 := by omega
    rcases hs with rfl
    exact ⟨3, by decide, by decide, by decide, by decide +kernel⟩

private theorem progression_8 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 274) : hasWitness n := by
  let u := n/2048 - 1
  by_cases h : 1 ≤ n/2048
  · have eqn : n = 2048*u+2322 := by dsimp [u]; omega
    rw [eqn]
    apply fromCV _ (1024*u+1169) (16) (93) [1, 1, 64*u+72] [3, 1, 16*u+17, 3, 21, 1*u+1, 11]
    · omega
    · omega
    · omega
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · apply Prod.ext <;> simp only [cv] <;> ring
    · apply Prod.ext <;> simp only [cv] <;> ring
    · rfl
  · have hs : n=274 := by omega
    rcases hs with rfl
    exact ⟨3, by decide, by decide, by decide, by decide +kernel⟩

private theorem progression_9 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 322) : hasWitness n := by
  let u := n/2048 - 1
  by_cases h : 1 ≤ n/2048
  · have eqn : n = 2048*u+2370 := by dsimp [u]; omega
    rw [eqn]
    apply fromCV _ (1024*u+1177) (2) (2) [2, 64*u+73, 1, 1, 3] [4, 16*u+18, 3, 21, 1*u+1, 9, 2, 1, 1, 6, 1]
    · omega
    · omega
    · omega
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · apply Prod.ext <;> simp only [cv] <;> ring
    · apply Prod.ext <;> simp only [cv] <;> ring
    · rfl
  · have hs : n=322 := by omega
    rcases hs with rfl
    exact ⟨17, by decide, by decide, by decide, by decide +kernel⟩

private theorem progression_10 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 354) : hasWitness n := by
  let u := n/2048 - 2
  by_cases h : 2 ≤ n/2048
  · have eqn : n = 2048*u+4450 := by dsimp [u]; omega
    rw [eqn]
    apply fromCV _ (1024*u+2233) (2) (3) [1, 1, 64*u+138, 1, 1, 3] [3, 1, 16*u+33, 1, 20, 2, 1, 1*u+1, 1, 1, 50, 1, 2]
    · omega
    · omega
    · omega
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · apply Prod.ext <;> simp only [cv] <;> ring
    · apply Prod.ext <;> simp only [cv] <;> ring
    · rfl
  · have hs : n=354 ∨ n=2402 := by omega
    rcases hs with rfl | rfl
    · exact ⟨5, by decide, by decide, by decide, by decide +kernel⟩
    · exact ⟨9, by decide, by decide, by decide, by decide +kernel⟩

private theorem progression_11 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 610) : hasWitness n := by
  let u := n/2048 - 2
  by_cases h : 2 ≤ n/2048
  · have eqn : n = 2048*u+4706 := by dsimp [u]; omega
    rw [eqn]
    apply fromCV _ (1024*u+2345) (2) (3) [2, 64*u+146, 1, 1, 3] [4, 16*u+36, 1, 1, 2, 1, 2, 3, 1*u+1, 1, 340]
    · omega
    · omega
    · omega
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · apply Prod.ext <;> simp only [cv] <;> ring
    · apply Prod.ext <;> simp only [cv] <;> ring
    · rfl
  · have hs : n=610 ∨ n=2658 := by omega
    rcases hs with rfl | rfl
    · exact ⟨7, by decide, by decide, by decide, by decide +kernel⟩
    · exact ⟨35, by decide, by decide, by decide, by decide +kernel⟩

private theorem progression_12 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 650) : hasWitness n := by
  let u := n/2048 - 1
  by_cases h : 1 ≤ n/2048
  · have eqn : n = 2048*u+2698 := by dsimp [u]; omega
    rw [eqn]
    apply fromCV _ (1024*u+1357) (3) (44) [1, 1, 64*u+83, 1, 4] [3, 1, 16*u+20, 3, 1, 3, 4, 1*u+1, 11, 1, 1]
    · omega
    · omega
    · omega
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · apply Prod.ext <;> simp only [cv] <;> ring
    · apply Prod.ext <;> simp only [cv] <;> ring
    · rfl
  · have hs : n=650 := by omega
    rcases hs with rfl
    exact ⟨73, by decide, by decide, by decide, by decide +kernel⟩

private theorem progression_13 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 674) : hasWitness n := by
  let u := n/2048 - 1
  by_cases h : 1 ≤ n/2048
  · have eqn : n = 2048*u+2722 := by dsimp [u]; omega
    rw [eqn]
    apply fromCV _ (1024*u+1369) (2) (4) [1, 1, 64*u+84, 1, 1, 3] [3, 1, 16*u+20, 2, 4, 1, 5, 1*u+1, 6, 4, 1, 5, 1]
    · omega
    · omega
    · omega
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · apply Prod.ext <;> simp only [cv] <;> ring
    · apply Prod.ext <;> simp only [cv] <;> ring
    · rfl
  · have hs : n=674 := by omega
    rcases hs with rfl
    exact ⟨23, by decide, by decide, by decide, by decide +kernel⟩

private theorem progression_14 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 762) : hasWitness n := by
  let u := n/2048 - 1
  by_cases h : 1 ≤ n/2048
  · have eqn : n = 2048*u+2810 := by dsimp [u]; omega
    rw [eqn]
    apply fromCV _ (1024*u+1413) (5) (68) [1, 1, 64*u+87, 3] [3, 1, 16*u+21, 7, 9, 1*u+1, 3, 1, 3]
    · omega
    · omega
    · omega
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · apply Prod.ext <;> simp only [cv] <;> ring
    · apply Prod.ext <;> simp only [cv] <;> ring
    · rfl
  · have hs : n=762 := by omega
    rcases hs with rfl
    exact ⟨19, by decide, by decide, by decide, by decide +kernel⟩

private theorem progression_15 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 770) : hasWitness n := by
  let u := n/2048 - 2
  by_cases h : 2 ≤ n/2048
  · have eqn : n = 2048*u+4866 := by dsimp [u]; omega
    rw [eqn]
    apply fromCV _ (1024*u+2441) (2) (7) [1, 1, 64*u+151, 1, 1, 3] [3, 1, 16*u+37, 4, 1, 11, 1, 1*u+1, 2, 5, 2, 4, 1]
    · omega
    · omega
    · omega
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · apply Prod.ext <;> simp only [cv] <;> ring
    · apply Prod.ext <;> simp only [cv] <;> ring
    · rfl
  · have hs : n=770 ∨ n=2818 := by omega
    rcases hs with rfl | rfl
    · exact ⟨13, by decide, by decide, by decide, by decide +kernel⟩
    · exact ⟨35, by decide, by decide, by decide, by decide +kernel⟩

private theorem progression_16 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 890) : hasWitness n := by
  let u := n/2048 - 1
  by_cases h : 1 ≤ n/2048
  · have eqn : n = 2048*u+2938 := by dsimp [u]; omega
    rw [eqn]
    apply fromCV _ (1024*u+1477) (5) (12) [1, 1, 64*u+91, 3] [3, 1, 16*u+22, 7, 9, 1*u+1, 3, 25, 1]
    · omega
    · omega
    · omega
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · apply Prod.ext <;> simp only [cv] <;> ring
    · apply Prod.ext <;> simp only [cv] <;> ring
    · rfl
  · have hs : n=890 := by omega
    rcases hs with rfl
    exact ⟨63, by decide, by decide, by decide, by decide +kernel⟩

private theorem progression_17 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 962) : hasWitness n := by
  let u := n/2048 - 1
  by_cases h : 1 ≤ n/2048
  · have eqn : n = 2048*u+3010 := by dsimp [u]; omega
    rw [eqn]
    apply fromCV _ (1024*u+1513) (2) (2) [1, 1, 64*u+93, 1, 1, 3] [3, 1, 16*u+22, 1, 2, 2, 1, 2, 2, 1*u+1, 19, 3, 8]
    · omega
    · omega
    · omega
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · apply Prod.ext <;> simp only [cv] <;> ring
    · apply Prod.ext <;> simp only [cv] <;> ring
    · rfl
  · have hs : n=962 := by omega
    rcases hs with rfl
    exact ⟨11, by decide, by decide, by decide, by decide +kernel⟩

private theorem progression_18 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 1090) : hasWitness n := by
  let u := n/2048 - 1
  by_cases h : 1 ≤ n/2048
  · have eqn : n = 2048*u+3138 := by dsimp [u]; omega
    rw [eqn]
    apply fromCV _ (1024*u+1577) (2) (29) [1, 1, 64*u+97, 1, 1, 3] [3, 1, 16*u+23, 1, 2, 2, 1, 2, 2, 1*u+1, 8, 1, 3]
    · omega
    · omega
    · omega
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · apply Prod.ext <;> simp only [cv] <;> ring
    · apply Prod.ext <;> simp only [cv] <;> ring
    · rfl
  · have hs : n=1090 := by omega
    rcases hs with rfl
    exact ⟨9, by decide, by decide, by decide, by decide +kernel⟩

private theorem progression_19 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 1122) : hasWitness n := by
  let u := n/2048 - 1
  by_cases h : 1 ≤ n/2048
  · have eqn : n = 2048*u+3170 := by dsimp [u]; omega
    rw [eqn]
    apply fromCV _ (1024*u+1577) (2) (12) [2, 64*u+98, 1, 1, 3] [4, 16*u+24, 1, 1, 2, 1, 2, 3, 1*u+1, 4, 21]
    · omega
    · omega
    · omega
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · apply Prod.ext <;> simp only [cv] <;> ring
    · apply Prod.ext <;> simp only [cv] <;> ring
    · rfl
  · have hs : n=1122 := by omega
    rcases hs with rfl
    exact ⟨53, by decide, by decide, by decide, by decide +kernel⟩

private theorem progression_20 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 1186) : hasWitness n := by
  let u := n/2048 - 1
  by_cases h : 1 ≤ n/2048
  · have eqn : n = 2048*u+3234 := by dsimp [u]; omega
    rw [eqn]
    apply fromCV _ (1024*u+1625) (2) (2) [1, 1, 64*u+100, 1, 1, 3] [3, 1, 16*u+24, 2, 4, 1, 5, 1*u+1, 2, 2, 3, 5, 5]
    · omega
    · omega
    · omega
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · apply Prod.ext <;> simp only [cv] <;> ring
    · apply Prod.ext <;> simp only [cv] <;> ring
    · rfl
  · have hs : n=1186 := by omega
    rcases hs with rfl
    exact ⟨5, by decide, by decide, by decide, by decide +kernel⟩

private theorem progression_21 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 1194) : hasWitness n := by
  let u := n/2048 - 1
  by_cases h : 1 ≤ n/2048
  · have eqn : n = 2048*u+3242 := by dsimp [u]; omega
    rw [eqn]
    apply fromCV _ (1024*u+1629) (3) (26) [1, 1, 64*u+100, 1, 4] [3, 1, 16*u+24, 1, 1, 15, 2, 1*u+1, 9, 1, 3]
    · omega
    · omega
    · omega
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · apply Prod.ext <;> simp only [cv] <;> ring
    · apply Prod.ext <;> simp only [cv] <;> ring
    · rfl
  · have hs : n=1194 := by omega
    rcases hs with rfl
    exact ⟨7, by decide, by decide, by decide, by decide +kernel⟩

private theorem progression_22 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 1218) : hasWitness n := by
  let u := n/2048 - 1
  by_cases h : 1 ≤ n/2048
  · have eqn : n = 2048*u+3266 := by dsimp [u]; omega
    rw [eqn]
    apply fromCV _ (1024*u+1625) (2) (2) [2, 64*u+101, 1, 1, 3] [4, 16*u+25, 3, 21, 1*u+1, 1, 1, 5, 5, 3, 2]
    · omega
    · omega
    · omega
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · apply Prod.ext <;> simp only [cv] <;> ring
    · apply Prod.ext <;> simp only [cv] <;> ring
    · rfl
  · have hs : n=1218 := by omega
    rcases hs with rfl
    exact ⟨71, by decide, by decide, by decide, by decide +kernel⟩

private theorem progression_23 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 1322) : hasWitness n := by
  let u := n/2048 - 1
  by_cases h : 1 ≤ n/2048
  · have eqn : n = 2048*u+3370 := by dsimp [u]; omega
    rw [eqn]
    apply fromCV _ (1024*u+1693) (3) (9) [1, 1, 64*u+104, 1, 4] [3, 1, 16*u+25, 1, 1, 15, 2, 1*u+1, 6, 16, 1]
    · omega
    · omega
    · omega
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · apply Prod.ext <;> simp only [cv] <;> ring
    · apply Prod.ext <;> simp only [cv] <;> ring
    · rfl
  · have hs : n=1322 := by omega
    rcases hs with rfl
    exact ⟨15, by decide, by decide, by decide, by decide +kernel⟩

private theorem progression_24 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 1514) : hasWitness n := by
  let u := n/2048 - 2
  by_cases h : 2 ≤ n/2048
  · have eqn : n = 2048*u+5610 := by dsimp [u]; omega
    rw [eqn]
    apply fromCV _ (1024*u+2813) (3) (5) [1, 1, 64*u+174, 1, 4] [3, 1, 16*u+43, 63, 1, 1*u+1, 1, 3, 6, 1, 6]
    · omega
    · omega
    · omega
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · apply Prod.ext <;> simp only [cv] <;> ring
    · apply Prod.ext <;> simp only [cv] <;> ring
    · rfl
  · have hs : n=1514 ∨ n=3562 := by omega
    rcases hs with rfl | rfl
    · exact ⟨9, by decide, by decide, by decide, by decide +kernel⟩
    · exact ⟨7, by decide, by decide, by decide, by decide +kernel⟩

private theorem progression_25 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 1538) : hasWitness n := by
  let u := n/2048 - 1
  by_cases h : 1 ≤ n/2048
  · have eqn : n = 2048*u+3586 := by dsimp [u]; omega
    rw [eqn]
    apply fromCV _ (1024*u+1785) (2) (204) [2, 64*u+111, 1, 1, 3] [4, 16*u+27, 1, 4, 1, 4, 1, 1, 1*u+1, 4, 1]
    · omega
    · omega
    · omega
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · apply Prod.ext <;> simp only [cv] <;> ring
    · apply Prod.ext <;> simp only [cv] <;> ring
    · rfl
  · have hs : n=1538 := by omega
    rcases hs with rfl
    exact ⟨17, by decide, by decide, by decide, by decide +kernel⟩

private theorem progression_26 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 1730) : hasWitness n := by
  let u := n/2048 - 1
  by_cases h : 1 ≤ n/2048
  · have eqn : n = 2048*u+3778 := by dsimp [u]; omega
    rw [eqn]
    apply fromCV _ (1024*u+1881) (2) (6) [2, 64*u+117, 1, 1, 3] [4, 16*u+29, 3, 21, 1*u+1, 1, 3, 1, 5, 1, 4]
    · omega
    · omega
    · omega
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · apply Prod.ext <;> simp only [cv] <;> ring
    · apply Prod.ext <;> simp only [cv] <;> ring
    · rfl
  · have hs : n=1730 := by omega
    rcases hs with rfl
    exact ⟨21, by decide, by decide, by decide, by decide +kernel⟩

private theorem progression_27 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 1802) : hasWitness n := by
  let u := n/2048 - 1
  by_cases h : 1 ≤ n/2048
  · have eqn : n = 2048*u+3850 := by dsimp [u]; omega
    rw [eqn]
    apply fromCV _ (1024*u+1917) (3) (4) [2, 64*u+119, 1, 4] [4, 16*u+29, 1, 8, 6, 1, 1*u+1, 60, 4]
    · omega
    · omega
    · omega
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · apply Prod.ext <;> simp only [cv] <;> ring
    · apply Prod.ext <;> simp only [cv] <;> ring
    · rfl
  · have hs : n=1802 := by omega
    rcases hs with rfl
    exact ⟨25, by decide, by decide, by decide, by decide +kernel⟩

private theorem progression_28 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 38) : hasWitness n := by
  let u := n/2048 - 2
  by_cases h : 2 ≤ n/2048
  · have eqn : n = 2048*u+4134 := by dsimp [u]; omega
    rw [eqn]
    apply fromCV _ (1024*u+2059) (5) (8) [2, 64*u+128, 1, 2] [4, 16*u+32, 9, 7, 1*u+1, 1, 6, 1, 15]
    · omega
    · omega
    · omega
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · apply Prod.ext <;> simp only [cv] <;> ring
    · apply Prod.ext <;> simp only [cv] <;> ring
    · rfl
  · have hs : n=2086 := by omega
    rcases hs with rfl
    exact ⟨5, by decide, by decide, by decide, by decide +kernel⟩

private theorem progression_29 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 166) : hasWitness n := by
  let u := n/2048 - 2
  by_cases h : 2 ≤ n/2048
  · have eqn : n = 2048*u+4262 := by dsimp [u]; omega
    rw [eqn]
    apply fromCV _ (1024*u+2123) (5) (16) [2, 64*u+132, 1, 2] [4, 16*u+33, 9, 7, 1*u+1, 1, 14, 1, 3]
    · omega
    · omega
    · omega
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · apply Prod.ext <;> simp only [cv] <;> ring
    · apply Prod.ext <;> simp only [cv] <;> ring
    · rfl
  · have hs : n=166 ∨ n=2214 := by omega
    rcases hs with rfl | rfl
    · exact ⟨3, by decide, by decide, by decide, by decide +kernel⟩
    · exact ⟨7, by decide, by decide, by decide, by decide +kernel⟩

private theorem progression_30 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 358) : hasWitness n := by
  let u := n/2048 - 1
  by_cases h : 1 ≤ n/2048
  · have eqn : n = 2048*u+2406 := by dsimp [u]; omega
    rw [eqn]
    apply fromCV _ (1024*u+1211) (5) (4) [1, 1, 64*u+74, 1, 2] [3, 1, 16*u+17, 1, 63, 1*u+1, 6, 7, 1, 1, 2]
    · omega
    · omega
    · omega
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · apply Prod.ext <;> simp only [cv] <;> ring
    · apply Prod.ext <;> simp only [cv] <;> ring
    · rfl
  · have hs : n=358 := by omega
    rcases hs with rfl
    exact ⟨13, by decide, by decide, by decide, by decide +kernel⟩

private theorem progression_31 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 390) : hasWitness n := by
  let u := n/2048 - 2
  by_cases h : 2 ≤ n/2048
  · have eqn : n = 2048*u+4486 := by dsimp [u]; omega
    rw [eqn]
    apply fromCV _ (1024*u+2251) (5) (2) [1, 1, 64*u+139, 1, 2] [3, 1, 16*u+34, 4, 3, 1, 3, 1*u+1, 1, 13, 36]
    · omega
    · omega
    · omega
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · apply Prod.ext <;> simp only [cv] <;> ring
    · apply Prod.ext <;> simp only [cv] <;> ring
    · rfl
  · have hs : n=390 ∨ n=2438 := by omega
    rcases hs with rfl | rfl
    · exact ⟨23, by decide, by decide, by decide, by decide +kernel⟩
    · exact ⟨9, by decide, by decide, by decide, by decide +kernel⟩

private theorem progression_32 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 486) : hasWitness n := by
  let u := n/2048 - 1
  by_cases h : 1 ≤ n/2048
  · have eqn : n = 2048*u+2534 := by dsimp [u]; omega
    rw [eqn]
    apply fromCV _ (1024*u+1275) (5) (3) [1, 1, 64*u+78, 1, 2] [3, 1, 16*u+18, 1, 63, 1*u+1, 4, 2, 3, 4, 2]
    · omega
    · omega
    · omega
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · apply Prod.ext <;> simp only [cv] <;> ring
    · apply Prod.ext <;> simp only [cv] <;> ring
    · rfl
  · have hs : n=486 := by omega
    rcases hs with rfl
    exact ⟨5, by decide, by decide, by decide, by decide +kernel⟩

private theorem progression_33 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 614) : hasWitness n := by
  let u := n/2048 - 1
  by_cases h : 1 ≤ n/2048
  · have eqn : n = 2048*u+2662 := by dsimp [u]; omega
    rw [eqn]
    apply fromCV _ (1024*u+1339) (5) (2) [1, 1, 64*u+82, 1, 2] [3, 1, 16*u+19, 1, 63, 1*u+1, 3, 2, 8, 5, 1]
    · omega
    · omega
    · omega
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · apply Prod.ext <;> simp only [cv] <;> ring
    · apply Prod.ext <;> simp only [cv] <;> ring
    · rfl
  · have hs : n=614 := by omega
    rcases hs with rfl
    exact ⟨13, by decide, by decide, by decide, by decide +kernel⟩

private theorem progression_34 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 1542) : hasWitness n := by
  let u := n/2048 - 1
  by_cases h : 1 ≤ n/2048
  · have eqn : n = 2048*u+3590 := by dsimp [u]; omega
    rw [eqn]
    apply fromCV _ (1024*u+1803) (5) (17) [1, 1, 64*u+111, 1, 2] [3, 1, 16*u+27, 4, 3, 1, 3, 1*u+1, 2, 27, 1]
    · omega
    · omega
    · omega
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · apply Prod.ext <;> simp only [cv] <;> ring
    · apply Prod.ext <;> simp only [cv] <;> ring
    · rfl
  · have hs : n=1542 := by omega
    rcases hs with rfl
    exact ⟨5, by decide, by decide, by decide, by decide +kernel⟩

private theorem progression_35 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 1830) : hasWitness n := by
  let u := n/2048 - 1
  by_cases h : 1 ≤ n/2048
  · have eqn : n = 2048*u+3878 := by dsimp [u]; omega
    rw [eqn]
    apply fromCV _ (1024*u+1931) (5) (4) [2, 64*u+120, 1, 2] [4, 16*u+30, 9, 7, 1*u+1, 1, 2, 1, 63]
    · omega
    · omega
    · omega
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · apply Prod.ext <;> simp only [cv] <;> ring
    · apply Prod.ext <;> simp only [cv] <;> ring
    · rfl
  · have hs : n=1830 := by omega
    rcases hs with rfl
    exact ⟨23, by decide, by decide, by decide, by decide +kernel⟩

private theorem progression_36 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 1958) : hasWitness n := by
  let u := n/2048 - 1
  by_cases h : 1 ≤ n/2048
  · have eqn : n = 2048*u+4006 := by dsimp [u]; omega
    rw [eqn]
    apply fromCV _ (1024*u+2011) (5) (113) [1, 1, 64*u+124, 1, 2] [3, 1, 16*u+30, 2, 15, 1, 1, 1*u+1, 2, 3, 1]
    · omega
    · omega
    · omega
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · apply Prod.ext <;> simp only [cv] <;> ring
    · apply Prod.ext <;> simp only [cv] <;> ring
    · rfl
  · have hs : n=1958 := by omega
    rcases hs with rfl
    exact ⟨9, by decide, by decide, by decide, by decide +kernel⟩

private theorem progression_37 (n : ℕ) (hn : 71 ≤ n) (hr : n % 256 = 30) : hasWitness n := by
  let u := n/256 - 1
  by_cases h : 1 ≤ n/256
  · have eqn : n = 256*u+286 := by dsimp [u]; omega
    rw [eqn]
    apply fromCV _ (128*u+147) (2) (2) [1, 1, 16*u+17, 2, 1] [3, 1, 4*u+3, 1, 1, 1, 10, 1*u+1, 25, 1, 1]
    · omega
    · omega
    · omega
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · apply Prod.ext <;> simp only [cv] <;> ring
    · apply Prod.ext <;> simp only [cv] <;> ring
    · rfl
  · omega

private theorem progression_38 (n : ℕ) (hn : 71 ≤ n) (hr : n % 256 = 62) : hasWitness n := by
  let u := n/256 - 2
  by_cases h : 2 ≤ n/256
  · have eqn : n = 256*u+574 := by dsimp [u]; omega
    rw [eqn]
    apply fromCV _ (128*u+291) (2) (42) [1, 1, 16*u+35, 2, 1] [3, 1, 4*u+8, 6, 2, 1, 1, 1*u+1, 1, 1, 1]
    · omega
    · omega
    · omega
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · apply Prod.ext <;> simp only [cv] <;> ring
    · apply Prod.ext <;> simp only [cv] <;> ring
    · rfl
  · have hs : n=318 := by omega
    rcases hs with rfl
    exact ⟨35, by decide, by decide, by decide, by decide +kernel⟩

private theorem progression_39 (n : ℕ) (hn : 71 ≤ n) (hr : n % 256 = 190) : hasWitness n := by
  let u := n/256 - 1
  by_cases h : 1 ≤ n/256
  · have eqn : n = 256*u+446 := by dsimp [u]; omega
    rw [eqn]
    apply fromCV _ (128*u+219) (2) (128) [2, 16*u+27, 2, 1] [4, 4*u+6, 1, 3, 1, 1, 2, 1, 1*u+1]
    · omega
    · omega
    · omega
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · apply Prod.ext <;> simp only [cv] <;> ring
    · apply Prod.ext <;> simp only [cv] <;> ring
    · rfl
  · have hs : n=190 := by omega
    rcases hs with rfl
    exact ⟨17, by decide, by decide, by decide, by decide +kernel⟩

private theorem progression_40 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 158) : hasWitness n := by
  let u := n/2048 - 2
  by_cases h : 2 ≤ n/2048
  · have eqn : n = 2048*u+4254 := by dsimp [u]; omega
    rw [eqn]
    apply fromCV _ (1024*u+2119) (2) (20) [2, 64*u+132, 2, 3] [4, 16*u+33, 21, 3, 1*u+1, 1, 2, 1, 12]
    · omega
    · omega
    · omega
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · apply Prod.ext <;> simp only [cv] <;> ring
    · apply Prod.ext <;> simp only [cv] <;> ring
    · rfl
  · have hs : n=158 ∨ n=2206 := by omega
    rcases hs with rfl | rfl
    · exact ⟨17, by decide, by decide, by decide, by decide +kernel⟩
    · exact ⟨19, by decide, by decide, by decide, by decide +kernel⟩

private theorem progression_41 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 478) : hasWitness n := by
  let u := n/2048 - 1
  by_cases h : 1 ≤ n/2048
  · have eqn : n = 2048*u+2526 := by dsimp [u]; omega
    rw [eqn]
    apply fromCV _ (1024*u+1271) (2) (8) [1, 1, 64*u+78, 2, 3] [3, 1, 16*u+18, 1, 11, 1, 4, 1*u+1, 29, 3, 1]
    · omega
    · omega
    · omega
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · apply Prod.ext <;> simp only [cv] <;> ring
    · apply Prod.ext <;> simp only [cv] <;> ring
    · rfl
  · have hs : n=478 := by omega
    rcases hs with rfl
    exact ⟨11, by decide, by decide, by decide, by decide +kernel⟩

private theorem progression_42 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 510) : hasWitness n := by
  let u := n/2048 - 2
  by_cases h : 2 ≤ n/2048
  · have eqn : n = 2048*u+4606 := by dsimp [u]; omega
    rw [eqn]
    apply fromCV _ (1024*u+2311) (2) (204) [1, 1, 64*u+143, 2, 3] [3, 1, 16*u+35, 5, 1, 4, 2, 1*u+1, 1, 3, 1]
    · omega
    · omega
    · omega
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · apply Prod.ext <;> simp only [cv] <;> ring
    · apply Prod.ext <;> simp only [cv] <;> ring
    · rfl
  · have hs : n=510 ∨ n=2558 := by omega
    rcases hs with rfl | rfl
    · exact ⟨83, by decide, by decide, by decide, by decide +kernel⟩
    · exact ⟨21, by decide, by decide, by decide, by decide +kernel⟩

private theorem progression_43 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 1022) : hasWitness n := by
  let u := n/2048 - 1
  by_cases h : 1 ≤ n/2048
  · have eqn : n = 2048*u+3070 := by dsimp [u]; omega
    rw [eqn]
    apply fromCV _ (1024*u+1543) (2) (3) [1, 1, 64*u+95, 2, 3] [3, 1, 16*u+23, 5, 1, 4, 2, 1*u+1, 20, 12, 1]
    · omega
    · omega
    · omega
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · apply Prod.ext <;> simp only [cv] <;> ring
    · apply Prod.ext <;> simp only [cv] <;> ring
    · rfl
  · have hs : n=1022 := by omega
    rcases hs with rfl
    exact ⟨39, by decide, by decide, by decide, by decide +kernel⟩

private theorem progression_44 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 1374) : hasWitness n := by
  let u := n/2048 - 1
  by_cases h : 1 ≤ n/2048
  · have eqn : n = 2048*u+3422 := by dsimp [u]; omega
    rw [eqn]
    apply fromCV _ (1024*u+1719) (2) (19) [1, 1, 64*u+106, 2, 3] [3, 1, 16*u+25, 1, 11, 1, 4, 1*u+1, 2, 8, 3]
    · omega
    · omega
    · omega
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · apply Prod.ext <;> simp only [cv] <;> ring
    · apply Prod.ext <;> simp only [cv] <;> ring
    · rfl
  · have hs : n=1374 := by omega
    rcases hs with rfl
    exact ⟨31, by decide, by decide, by decide, by decide +kernel⟩

private theorem progression_45 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 1438) : hasWitness n := by
  let u := n/2048 - 1
  by_cases h : 1 ≤ n/2048
  · have eqn : n = 2048*u+3486 := by dsimp [u]; omega
    rw [eqn]
    apply fromCV _ (1024*u+1751) (2) (3) [1, 1, 64*u+108, 2, 3] [3, 1, 16*u+26, 2, 2, 1, 2, 2, 1, 1*u+1, 341]
    · omega
    · omega
    · omega
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · apply Prod.ext <;> simp only [cv] <;> ring
    · apply Prod.ext <;> simp only [cv] <;> ring
    · rfl
  · have hs : n=1438 := by omega
    rcases hs with rfl
    exact ⟨15, by decide, by decide, by decide, by decide +kernel⟩

private theorem progression_46 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 1534) : hasWitness n := by
  let u := n/2048 - 1
  by_cases h : 1 ≤ n/2048
  · have eqn : n = 2048*u+3582 := by dsimp [u]; omega
    rw [eqn]
    apply fromCV _ (1024*u+1783) (2) (341) [2, 64*u+111, 2, 3] [4, 16*u+27, 1, 3, 1, 12, 1*u+1, 1, 2]
    · omega
    · omega
    · omega
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · apply Prod.ext <;> simp only [cv] <;> ring
    · apply Prod.ext <;> simp only [cv] <;> ring
    · rfl
  · have hs : n=1534 := by omega
    rcases hs with rfl
    exact ⟨3, by decide, by decide, by decide, by decide +kernel⟩

private theorem progression_47 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 1694) : hasWitness n := by
  let u := n/2048 - 1
  by_cases h : 1 ≤ n/2048
  · have eqn : n = 2048*u+3742 := by dsimp [u]; omega
    rw [eqn]
    apply fromCV _ (1024*u+1863) (2) (3) [2, 64*u+116, 2, 3] [4, 16*u+29, 21, 3, 1*u+1, 2, 50, 1, 2]
    · omega
    · omega
    · omega
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · apply Prod.ext <;> simp only [cv] <;> ring
    · apply Prod.ext <;> simp only [cv] <;> ring
    · rfl
  · have hs : n=1694 := by omega
    rcases hs with rfl
    exact ⟨13, by decide, by decide, by decide, by decide +kernel⟩

private theorem progression_48 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 1918) : hasWitness n := by
  let u := n/2048 - 1
  by_cases h : 1 ≤ n/2048
  · have eqn : n = 2048*u+3966 := by dsimp [u]; omega
    rw [eqn]
    apply fromCV _ (1024*u+1991) (2) (5) [1, 1, 64*u+123, 2, 3] [3, 1, 16*u+30, 5, 1, 4, 2, 1*u+1, 2, 19, 5]
    · omega
    · omega
    · omega
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; intro v hv; omega
    · apply Prod.ext <;> simp only [cv] <;> ring
    · apply Prod.ext <;> simp only [cv] <;> ring
    · rfl
  · have hs : n=1918 := by omega
    rcases hs with rfl
    exact ⟨39, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_oeis_a336344_R1_H2_R2.H2 := by
  intro n hn h
  obtain ⟨w, hw, hr⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact progression_0 n hn hr
  · exact progression_1 n hn hr
  · exact progression_2 n hn hr
  · exact progression_3 n hn hr
  · exact progression_4 n hn hr
  · exact progression_5 n hn hr
  · exact progression_6 n hn hr
  · exact progression_7 n hn hr
  · exact progression_8 n hn hr
  · exact progression_9 n hn hr
  · exact progression_10 n hn hr
  · exact progression_11 n hn hr
  · exact progression_12 n hn hr
  · exact progression_13 n hn hr
  · exact progression_14 n hn hr
  · exact progression_15 n hn hr
  · exact progression_16 n hn hr
  · exact progression_17 n hn hr
  · exact progression_18 n hn hr
  · exact progression_19 n hn hr
  · exact progression_20 n hn hr
  · exact progression_21 n hn hr
  · exact progression_22 n hn hr
  · exact progression_23 n hn hr
  · exact progression_24 n hn hr
  · exact progression_25 n hn hr
  · exact progression_26 n hn hr
  · exact progression_27 n hn hr
  · exact progression_28 n hn hr
  · exact progression_29 n hn hr
  · exact progression_30 n hn hr
  · exact progression_31 n hn hr
  · exact progression_32 n hn hr
  · exact progression_33 n hn hr
  · exact progression_34 n hn hr
  · exact progression_35 n hn hr
  · exact progression_36 n hn hr
  · exact progression_37 n hn hr
  · exact progression_38 n hn hr
  · exact progression_39 n hn hr
  · exact progression_40 n hn hr
  · exact progression_41 n hn hr
  · exact progression_42 n hn hr
  · exact progression_43 n hn hr
  · exact progression_44 n hn hr
  · exact progression_45 n hn hr
  · exact progression_46 n hn hr
  · exact progression_47 n hn hr
  · exact progression_48 n hn hr
