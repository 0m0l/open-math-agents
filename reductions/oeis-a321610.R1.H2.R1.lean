import OMAReductions.R_oeis_a321610_R1
import Mathlib.Tactic.IntervalCases

namespace OMA.R_oeis_a321610_R1_H2_R1

private theorem symmetric_form (x y : ℕ) :
    x^2 + x*y + y^2 = y^2 + y*x + x^2 := by ac_rfl

private theorem use_witness {n : ℕ} (forward back : ℕ)
    (h :
      let unpack (packed : ℕ) (i : Fin n) : Fin n :=
        ⟨((packed >>> (8*i.val)) % 256) % n, Nat.mod_lt _ (Fin.pos i)⟩
      ∀ i : Fin n, unpack back (unpack forward i) = i ∧
        Nat.Prime ((i.val+1)^2 + (i.val+1)*((unpack forward i).val+1) +
          ((unpack forward i).val+1)^2)) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, Nat.Prime
      ((i.val+1)^2 + (i.val+1)*((σ i).val+1) + ((σ i).val+1)^2) := by
  let unpack (packed : ℕ) (i : Fin n) : Fin n :=
    ⟨((packed >>> (8*i.val)) % 256) % n, Nat.mod_lt _ (Fin.pos i)⟩
  have hinv : Function.LeftInverse (unpack back) (unpack forward) := fun i => (h i).1
  exact ⟨Equiv.ofBijective (unpack forward)
    ⟨hinv.injective, Finite.surjective_of_injective hinv.injective⟩, fun i => (h i).2⟩

private theorem assemble {n : ℕ} (f : Fin (n/2) ≃ Fin (n/2))
    (h : ∀ i : Fin (n/2), Nat.Prime
      ((2*i.val+1+2*(n%2))^2 +
      (2*i.val+1+2*(n%2))*(2*(f i).val+2) + (2*(f i).val+2)^2)) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, Nat.Prime
      ((i.val+1)^2 + (i.val+1)*((σ i).val+1) + ((σ i).val+1)^2) := by
  let oddIndex (i : Fin (n/2)) : Fin n :=
    ⟨2*i.val+2*(n%2), by have := i.isLt; omega⟩
  let evenIndex (i : Fin (n/2)) : Fin n :=
    ⟨2*i.val+1, by have := i.isLt; omega⟩
  let σ (i : Fin n) : Fin n :=
    if hfix : i.val = 0 ∧ n%2 = 1 then i
    else if hp : i.val%2 = 0 then
      evenIndex (f ⟨i.val/2-n%2, by have := i.isLt; omega⟩)
    else oddIndex (f.symm ⟨i.val/2, by have := i.isLt; omega⟩)
  have σ_odd (i : Fin (n/2)) : σ (oddIndex i) = evenIndex (f i) := by
    have hfix : ¬((oddIndex i).val = 0 ∧ n%2 = 1) := by dsimp [oddIndex]; omega
    have hpar : (oddIndex i).val % 2 = 0 := by dsimp [oddIndex]; omega
    have hd : (⟨(oddIndex i).val/2-n%2, by have := i.isLt; dsimp [oddIndex]; omega⟩ :
        Fin (n/2)) = i := by apply Fin.ext; dsimp [oddIndex]; omega
    simp [σ, hfix, hpar, hd]
  have σ_even (i : Fin (n/2)) : σ (evenIndex i) = oddIndex (f.symm i) := by
    have hpar : (evenIndex i).val % 2 ≠ 0 := by dsimp [evenIndex]; omega
    have hd : (⟨(evenIndex i).val/2, by have := i.isLt; dsimp [evenIndex]; omega⟩ :
        Fin (n/2)) = i := by apply Fin.ext; dsimp [evenIndex]; omega
    simp [σ, hpar, hd]
  have classify (i : Fin n) :
      (i.val = 0 ∧ n%2 = 1) ∨
      (∃ j : Fin (n/2), i = oddIndex j) ∨ (∃ j : Fin (n/2), i = evenIndex j) := by
    by_cases hfix : i.val = 0 ∧ n%2 = 1
    · exact Or.inl hfix
    have hi := i.isLt
    by_cases hp : i.val%2 = 0
    · exact Or.inr (Or.inl ⟨⟨i.val/2-n%2, by omega⟩,
        Fin.ext (by dsimp [oddIndex]; omega)⟩)
    · exact Or.inr (Or.inr ⟨⟨i.val/2, by omega⟩,
        Fin.ext (by dsimp [evenIndex]; omega)⟩)
  have hinv : Function.Involutive σ := by
    intro i
    rcases classify i with hf | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have hs : σ i = i := dif_pos hf
      rw [hs, hs]
    · rw [σ_odd, σ_even, Equiv.symm_apply_apply]
    · rw [σ_even, σ_odd, Equiv.apply_symm_apply]
  refine ⟨⟨σ, σ, hinv, hinv⟩, fun i => ?_⟩
  change Nat.Prime ((i.val+1)^2 + (i.val+1)*((σ i).val+1) + ((σ i).val+1)^2)
  rcases classify i with hf | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have hs : σ i = i := dif_pos hf
    rw [hs, hf.1]
    decide
  · rw [σ_odd]
    have hs : (oddIndex j).val + 1 = 2*j.val+1+2*(n%2) := by dsimp [oddIndex]; omega
    rw [hs]
    exact h j
  · rw [σ_even, symmetric_form]
    have hs : (oddIndex (f.symm j)).val + 1 = 2*(f.symm j).val+1+2*(n%2) := by
      dsimp [oddIndex]
      omega
    rw [hs]
    simpa only [Equiv.apply_symm_apply] using h (f.symm j)

private theorem small_cases (n : ℕ) (lo : 7 ≤ n) (hi : n ≤ 20) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, Nat.Prime
      ((i.val+1)^2 + (i.val+1)*((σ i).val+1) + ((σ i).val+1)^2) := by
  interval_cases n
  · exact use_witness 0x01000304060205 0x02000304010605 (by decide +kernel)
  · exact use_witness 0x0001060304070205 0x0205000304010607 (by decide +kernel)
  · exact use_witness 0x010008060304070205 0x060205000304010807 (by decide +kernel)
  · exact use_witness 0x02090001060304070805 0x08010205000304090607 (by decide +kernel)
  · exact use_witness 0x020a090001060304070805 0x09080102050003040a0607 (by decide +kernel)
  · exact use_witness 0x000b0a090201060304070805 0x0a090801020500030407060b (by decide +kernel)
  · exact use_witness 0x01000b0a090c02060304070805 0x070a0908010205000304060c0b (by decide +kernel)
  · exact use_witness 0x000d040b0a090c01060302070805 0x0c070a0908010205000b0403060d (by decide +kernel)
  · exact use_witness 0x000e0d040b0a090c01060302070805 0x0d0c070a0908010205000b0403060e (by decide +kernel)
  · exact use_witness 0x02070e0d000b0a090c010603040f0805 0x020d0c070a0908010e050003040f060b (by decide +kernel)
  · exact use_witness 0x0002070e0d040b0a090c010603100f0805 0x03020d0c070a0908010e05000b040f0610 (by decide +kernel)
  · exact use_witness 0x041102070e0d000b0a090c010603100f0805 0x1003020d0c070a0908010e050011040f060b (by decide +kernel)
  · exact use_witness 0x07041102000e0d120b0a090c010603100f0805 0x0b1003020d0c070a09080112050011040f060e (by decide +kernel)
  · exact use_witness 0x000b041102070e0d12050a090c010603100f0813 0x000b1003020d0c07120908010e050a11040f0613 (by decide +kernel)

/-- Even size: match positive odd numbers to even numbers. -/
def H1 : Prop :=
  ∀ m : ℕ, 11 ≤ m → ∃ f : Fin m ≃ Fin m, ∀ i : Fin m,
    Nat.Prime ((2*i.val+1)^2 + (2*i.val+1)*(2*(f i).val+2) + (2*(f i).val+2)^2)

/-- Odd size: set 1 aside and match the remaining odds to all evens. -/
def H2 : Prop :=
  ∀ m : ℕ, 10 ≤ m → ∃ f : Fin m ≃ Fin m, ∀ i : Fin m,
    Nat.Prime ((2*i.val+3)^2 + (2*i.val+3)*(2*(f i).val+2) + (2*(f i).val+2)^2)

theorem main : H1 → H2 → OMA.R_oeis_a321610_R1.H2 := by
  intro h1 h2 n hn
  by_cases hs : n ≤ 20
  · exact small_cases n hn hs
  by_cases hp : n % 2 = 0
  · obtain ⟨f, hf⟩ := h1 (n/2) (by omega)
    apply assemble f
    simpa [hp] using hf
  · have hp1 : n % 2 = 1 := by omega
    obtain ⟨f, hf⟩ := h2 (n/2) (by omega)
    apply assemble f
    simpa [hp1, Nat.add_assoc] using hf

end OMA.R_oeis_a321610_R1_H2_R1
