import OMAReductions.R_oeis_a356295_R1

/-!
The last of the 6195 tabulated terms is 78526384. Below and including
this cutoff, only the cubes with bases 0 through 428 can occur.
The two tasks are a finite computation and a representation theorem
for all later numbers. Source: https://oeis.org/A045911/b045911.txt
-/

namespace OMA.R_oeis_a356295_R1_H2_R1

open OMA.S_oeis_a356295

def H1 : Prop :=
  ((Finset.Icc 1 78526384).filter fun n : ℕ =>
    ∀ j : Fin 429, n ≠ (j : ℕ) ^ 3 ∧ ¬ (n - (j : ℕ) ^ 3).Prime).card = 6195

def H2 : Prop :=
  ∀ n : ℕ, 78526384 < n →
    (∃ j : ℕ, n = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ n = j ^ 3 + p

private theorem cubeBaseBound {n j : ℕ} (hn : n ≤ 78526384) (hj : j ^ 3 ≤ n) :
    j < 429 := by
  by_contra! h
  have hpow : 429 ^ 3 ≤ j ^ 3 := Nat.pow_le_pow_left h 3
  exact (by decide : ¬ (429 : ℕ) ^ 3 ≤ 78526384) (hpow.trans (hj.trans hn))

theorem main : H1 → H2 → OMA.R_oeis_a356295_R1.H2 := by
  intro hcount htail
  let s := (Finset.Icc 1 78526384).filter fun n : ℕ =>
    ∀ j : Fin 429, n ≠ (j : ℕ) ^ 3 ∧ ¬ (n - (j : ℕ) ^ 3).Prime
  have heq : {n : ℕ | InSeq n ∧ ¬ ∃ j : ℕ, n = j ^ 3} = (s : Set ℕ) := by
    ext n
    change (InSeq n ∧ ¬ ∃ j : ℕ, n = j ^ 3) ↔ n ∈ (Finset.Icc 1 78526384).filter _
    rw [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hpos,hp⟩,hc⟩
      refine ⟨⟨hpos,?_⟩,?_⟩
      · by_contra! h
        exact (htail n h).elim hc hp
      · intro j
        refine ⟨fun e => hc ⟨j,e⟩,fun prime => hp ⟨j,n - (j : ℕ) ^ 3,prime,?_⟩⟩
        have := prime.pos
        omega
    · rintro ⟨⟨hpos,hmax⟩,hs⟩
      refine ⟨⟨hpos,?_⟩,?_⟩
      · rintro ⟨j,p,hp,rfl⟩
        let k : Fin 429 := ⟨j,cubeBaseBound hmax (by omega)⟩
        exact (hs k).2 (by simpa [k] using hp)
      · rintro ⟨j,rfl⟩
        exact (hs ⟨j,cubeBaseBound hmax le_rfl⟩).1 rfl
  change Set.ncard _ = 6195
  rw [heq, Set.ncard_coe_finset]
  exact hcount

end OMA.R_oeis_a356295_R1_H2_R1
