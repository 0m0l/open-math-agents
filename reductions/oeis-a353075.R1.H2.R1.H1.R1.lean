import OMAReductions.R_oeis_a353075_R1_H2_R1
import Mathlib

/-!
# The missing even number immediately beyond a skipped even
Credit: @Zihanbubu
Source: OEIS A353075, Michael De Vlieger's 5000-term table
for numerical motivation only.

Count by the output value x, not by the number of visits to a
pattern. Neither hypothesis makes a claim about midpoints.
-/
namespace OMA.R_oeis_a353075_R1_H2_R1_H1_R1
open Finset OMA.S_oeis_a353075

/-- Even runs with a used neighbour and a free slot beyond. -/
def H1 : Prop :=
  let slot := fun x : ℕ => ∃ k : ℕ,
      let l := terms k
      l.getD 0 0 % 2 = 0 ∧ l.getD 1 0 % 2 = 0 ∧
      OMA.S_oeis_a353075.next l = x ∧ x % 2 = 0 ∧ x+2 ∈ l ∧ x+4 ∉ l
  ∀ B : ℕ, ∃ N ≥ B, ∃ S : Finset ℕ, S ⊆ range N ∧
    (∀ x ∈ S, slot x) ∧ N < 25 * S.card

/-- Bound interruptions even without the free-slot condition. -/
def H2 : Prop :=
  let stop := fun x : ℕ => ∃ k : ℕ,
      let l := terms k
      l.getD 0 0 % 2 = 0 ∧ l.getD 1 0 % 2 = 0 ∧
      OMA.S_oeis_a353075.next l = x ∧ x % 2 = 0 ∧ x+2 ∈ l ∧ 
      OMA.S_oeis_a353075.next (x :: l) % 2 = 1
  ∃ B : ℕ, ∀ N ≥ B, ∀ S : Finset ℕ, S ⊆ range N →
    (∀ x ∈ S, stop x) → 30 * S.card ≤ N

lemma frontier (l : List ℕ) (h₀ : l.getD 0 0 % 2 = 0) (h₁ : l.getD 1 0 % 2 = 0) :
    let x := OMA.S_oeis_a353075.next l
    0 < x ∧ x ∉ l ∧ ∀ u : ℕ, 0 < u → u % 2 = 0 → u ∉ l → x ≤ u := by
  let d := l.getD 0 0 * l.getD 1 0 +
    Int.natAbs ((l.getD 0 0 : ℤ) - l.getD 1 0)
  let S := {u : ℕ | 0 < u ∧ u ∉ l ∧ 1 < Nat.gcd u d}
  have hd : 2 ∣ d := by
    have hm : 2 ∣ l.getD 0 0 := by omega
    exact dvd_add (dvd_mul_of_dvd_left hm _) (by omega)
  have good (u : ℕ) (hp : 0 < u) (he : u % 2 = 0) (hu : u ∉ l) : u ∈ S :=
    ⟨hp,hu,Nat.le_of_dvd (Nat.gcd_pos_of_pos_left d hp) (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero he) hd)⟩
  have ne : S.Nonempty := by
    let M := l.toFinset.sup id
    refine ⟨2*(M+1), good _ (by omega) (by omega) ?_⟩
    intro hm
    have h : 2*(M+1) ≤ M := Finset.le_sup (f := id) (List.mem_toFinset.mpr hm)
    omega
  have h := Nat.sInf_mem ne
  exact ⟨h.1,h.2.1,fun u hp he hu => Nat.sInf_le (good u hp he hu)⟩

theorem main : H1 → H2 → OMA.R_oeis_a353075_R1_H2_R1.H1 := by
  classical
  intro h₁ h₂
  obtain ⟨B₀,cut⟩ := h₂
  refine ⟨450,?_⟩
  intro B
  obtain ⟨N,hN,S,hS,slots,hs⟩ := h₁ (B+B₀+1)
  let stop := fun x : ℕ => ∃ k : ℕ,
      let l := terms k
      l.getD 0 0 % 2 = 0 ∧ l.getD 1 0 % 2 = 0 ∧
      OMA.S_oeis_a353075.next l = x ∧ x % 2 = 0 ∧ x+2 ∈ l ∧ 
      OMA.S_oeis_a353075.next (x :: l) % 2 = 1
  let A := S.filter stop
  let R := S \ A
  have hA : A ⊆ S := filter_subset _ _
  have ha : 30 * A.card ≤ N :=
    cut N (by omega) A (hA.trans hS) (fun _ h => (mem_filter.mp h).2)
  refine ⟨N+2,by omega,R.image (fun x => x+2),?_,?_,?_⟩
  · intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    have h := mem_range.mp (hS (mem_sdiff.mp hx).1)
    exact mem_range.mpr (by omega)
  · intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨hx',hx''⟩ := mem_sdiff.mp hx
    obtain ⟨k,hk⟩ := slots x hx'
    let l := terms k
    obtain ⟨h₀,h₁',he,even,used,free⟩ := hk
    have a := frontier l h₀ h₁'
    dsimp only at a
    rw [he] at a
    have b := frontier (x :: l) (by simpa [List.getD] using even)
      (by simpa [List.getD] using h₀)
    let y := OMA.S_oeis_a353075.next (x :: l)
    have hy : y % 2 = 0 := by
      by_contra h
      exact hx'' (mem_filter.mpr ⟨hx',k,h₀,h₁',he,even,used,show y % 2 = 1 by omega⟩)
    have hle : y ≤ x+4 := b.2.2 _ (by omega) (by omega)
      (by simp only [List.mem_cons]; exact not_or.mpr ⟨by omega,free⟩)
    have hy0 : 0 < y := b.1
    have hne : y ≠ x ∧ y ∉ l := by simpa only [List.mem_cons,not_or] using b.2.1
    have hxy := a.2.2 y hy0 hy hne.2
    have hskip : y ≠ x+2 := fun h => hne.2 (h.symm ▸ used)
    have hval : y = x+4 := by omega
    have ht₁ : terms (k+1) = x :: l := by rw [terms,he]
    have ht₂ : terms (k+2) = (x+4) :: x :: l := by
      rw [terms, ht₁]
      exact congrArg (fun v => v :: x :: l) hval
    refine ⟨k+2,?_⟩
    rw [ht₂]
    change x+4+x = 2*(x+2) ∧ Int.natAbs (((x+4:ℕ):ℤ) - x) = 4
    omega
  · rw [card_image_of_injective _ (show Function.Injective (fun x : ℕ => x + 2) by
      intro x y h; exact Nat.add_right_cancel h)]
    have eq : R.card = S.card - A.card := card_sdiff_of_subset hA
    omega

end OMA.R_oeis_a353075_R1_H2_R1_H1_R1
