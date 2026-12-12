import OMAReductions.R_Erdos273_erdos_273_R1

namespace OMA.R_Erdos273_erdos_273_R1_H2_R3

-- Integral rounding on a bipartite graph. Summing over any set of rows
-- gives Hall's inequality for their positive support.
def H1 : Prop :=
  ∀ (k B D : ℕ), 0 < D → ∀ w : Fin k → Fin B → ℕ,
    (∀ i, D ≤ ∑ j, w i j) →
    (∀ j, (∑ i, w i j) ≤ D) →
    ∃ f : Fin k → Fin B, Function.Injective f ∧ ∀ i, 0 < w i (f i)

-- Partition a period into blocks. Each block may split its demand D
-- among all shifted primes dividing the period and constant on that block.
-- No residue representatives or distinct choices are required.
def H2 : Prop :=
  ∃ (N k B D : ℕ) (block : Fin N → Fin k) (w : Fin k → Fin B → ℕ),
    0 < N ∧ 0 < D ∧
    (∀ i, D ≤ ∑ j, w i j) ∧
    (∀ j, (∑ i, w i j) ≤ D) ∧
    ∀ i j, 0 < w i j →
      j.val.Prime ∧ 5 ≤ j.val ∧ j.val - 1 ∣ N ∧
      ∀ x y : Fin N, block x = i → block y = i →
        x.val % (j.val - 1) = y.val % (j.val - 1)

theorem main : H1 → H2 → OMA.R_Erdos273_erdos_273_R1.H2 := by
  intro round cert
  obtain ⟨N, k, B, D, block, w, hN, hD, rows, cols, valid⟩ := cert
  obtain ⟨f, inj, pos⟩ := round k B D hD w rows cols
  let p : Fin k → ℕ := fun i => (f i).val
  have pinj : Function.Injective p := fun _ _ h => inj (Fin.ext h)
  letI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let pick : ℕ → Fin N := Function.invFun (fun x => p (block x))
  refine ⟨Finset.univ.image p, fun q => (pick q).val, ?_, ?_, ?_⟩
  · exact ⟨_, Finset.mem_image_of_mem p (Finset.mem_univ (block ⟨0, hN⟩))⟩
  · intro q hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
    exact ⟨(valid i _ (pos i)).1, (valid i _ (pos i)).2.1⟩
  · intro n _
    let x : Fin N := ⟨n % N, Nat.mod_lt n hN⟩
    let i := block x
    refine ⟨p i, Finset.mem_image_of_mem p (Finset.mem_univ i), ?_⟩
    obtain ⟨_, _, hd, same⟩ := valid i _ (pos i)
    have hp : block (pick (p i)) = i := by
      apply pinj
      exact Function.invFun_eq (f := fun z : Fin N => p (block z)) (b := p i) ⟨x, rfl⟩
    exact (Nat.mod_mod_of_dvd n hd).symm.trans (same x (pick (p i)) rfl hp)

end OMA.R_Erdos273_erdos_273_R1_H2_R3
