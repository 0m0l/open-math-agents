import OMAReductions.R_oeis_a377182_R1
import Mathlib.Tactic

/-! The local constraints survive stabilization of finite prefixes. Following the
construction described in the registered reduction, minimize one extendible
coordinate at a time, always keeping a valid infinite witness.
Credit: @RGerhardt-Pressmind. -/

namespace PrefixMinimum
open OMA.S_oeis_a377182

private theorem seed : Valid (fun i => 2*(i+1)) := by
  have hr (i : ℕ) : remainder (fun i => 2*(i+1)) i = 2*(i+1) :=
    Nat.mod_eq_of_lt (by dsimp; omega)
  refine ⟨fun i j hij => by dsimp at hij; omega, fun i => by dsimp; omega, ?_, ?_⟩
  · intro i j hij
    rw [hr, hr] at hij
    omega
  · intro i
    rw [hr]
    constructor
    · omega
    · exact lt_of_lt_of_le (by decide : 1 < 2)
        (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by dsimp; omega))
        (Nat.dvd_gcd ⟨i+2+1, rfl⟩ ⟨i+1, rfl⟩))

private abbrev W := {f : ℕ → ℕ // Valid f}

private def permitted (w : W) (n k : ℕ) : Prop :=
  ∃ v : W, (∀ j < n, v.val j = w.val j) ∧ v.val n = k

private theorem inhabitedAt (w : W) (n : ℕ) : ∃ k, permitted w n k :=
  ⟨w.val n, w, fun _ _ => rfl, rfl⟩

private noncomputable def best (w : W) (n : ℕ) : ℕ := by
  classical
  exact Nat.find (inhabitedAt w n)

private theorem attain (w : W) (n : ℕ) : permitted w n (best w n) := by
  classical
  exact Nat.find_spec (inhabitedAt w n)

private noncomputable def chain : ℕ → W
  | 0 => ⟨_, seed⟩
  | n+1 => (attain (chain n) n).choose

private theorem keep (n j : ℕ) (hj : j<n) : (chain (n+1)).val j = (chain n).val j :=
  (attain (chain n) n).choose_spec.1 j hj

private noncomputable def limitSeq (n : ℕ) : ℕ := (chain (n+1)).val n

private theorem stable (n j : ℕ) (h : j<n) : (chain n).val j = limitSeq j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hj | rfl
    · exact (keep n j hj).trans (ih hj)
    · rfl

private theorem validLimit : Valid limitSeq := by
  have remStable (n i : ℕ) (hi : i+1<n) :
      remainder (chain n).val i = remainder limitSeq i := by
    unfold remainder
    rw [stable n i (by omega), stable n (i+1) hi]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j h
    let n := i+j+3
    apply (chain n).property.1
    rwa [stable n i (by dsimp [n]; omega), stable n j (by dsimp [n]; omega)]
  · intro i
    exact (chain (i+1)).property.2.1 i
  · intro i j h
    let n := i+j+3
    apply (chain n).property.2.2.1
    rwa [remStable n i (by dsimp [n]; omega), remStable n j (by dsimp [n]; omega)]
  · intro i
    have q := (chain (i+3)).property.2.2.2 i
    rwa [remStable _ i (by omega),stable _ (i+2) (by omega)] at q

theorem solve : OMA.R_oeis_a377182_R1.H1 := by
  classical
  refine ⟨limitSeq,validLimit,?_⟩
  intro b hb
  by_cases same : limitSeq=b
  · exact Or.inl same
  right
  have ex : ∃ j, limitSeq j ≠ b j := by
    by_contra! h
    exact same (funext h)
  let i := Nat.find ex
  have earlier (j : ℕ) (hj : j < i) : limitSeq j = b j := by
    by_contra h
    exact (Nat.not_le_of_lt hj) (Nat.find_min' ex h)
  have allow : permitted (chain i) i (b i) := by
    refine ⟨⟨b,hb⟩, ?_, rfl⟩
    intro j hj
    exact (earlier j hj).symm.trans (stable i j hj).symm
  have low : best (chain i) i ≤ b i := Nat.find_min' (inhabitedAt (chain i) i) allow
  have eqbest : limitSeq i = best (chain i) i := (attain (chain i) i).choose_spec.2
  exact ⟨i,earlier,lt_of_le_of_ne (eqbest.le.trans low) (Nat.find_spec ex)⟩
end PrefixMinimum
theorem OMA.solution : OMA.R_oeis_a377182_R1.H1 := PrefixMinimum.solve
