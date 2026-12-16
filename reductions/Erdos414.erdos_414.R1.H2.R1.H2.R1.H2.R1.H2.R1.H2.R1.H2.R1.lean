import OMAReductions.R_Erdos414_erdos_414_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Take a square `B = h u` with a positive predecessor. If crossings with
successors of the same parity coalesce at both `B` and `B+1`, then all
crossings at `B` coalesce with `B`. A crossing landing on the opposite
parity from `B` already crosses `B+1`. The square gives an odd step
to `h B`, so these two crossings have the same parity at `B+1`.

A finite common time on the orbit of `B` gives the certificate in the
parent. This uses the square-gate idea in Li, arXiv:2606.17926, §12,
with consecutive integer thresholds instead of annular transfers.
-/

namespace OMA.R_Erdos414_erdos_414_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Erdos414
open scoped BigOperators

private theorem grows {n : ℕ} (hn : 0 < n) : n < h n := by
  have hdiv : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd n,hn.ne'⟩
  have hc : 0 < n.divisors.card := Finset.card_pos.mpr ⟨1,hdiv⟩
  change n < n+n.divisors.card
  omega

private theorem odd_product (s : Finset ℕ) (f : ℕ → ℕ)
    (hf : ∀ a ∈ s, Odd (f a)) : Odd (∏ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).mul
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private theorem square_step_changes_parity {k : ℕ} (hk : k ≠ 0) :
    (h (k^2))%2 ≠ (k^2)%2 := by
  have ho : Odd (k^2).divisors.card := by
    rw [Nat.card_divisors (pow_ne_zero _ hk)]
    apply odd_product
    intro p _
    have hfac : (k^2).factorization p = 2*k.factorization p := by
      rw [Nat.factorization_pow]
      simp only [Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_id]
    rw [hfac]
    exact odd_two_mul_add_one _
  have hmod := Nat.odd_iff.mp ho
  change (k^2+(k^2).divisors.card)%2 ≠ (k^2)%2
  omega

private theorem uniform_certificate {B : ℕ} (C : Finset ℕ)
    (hall : ∀ v ∈ C, ∃ i j : ℕ, h^[i] (h v) = h^[j] B) :
    ∃ T x : ℕ, ∀ v ∈ C, ∃ j ∈ Finset.Iic T, h^[j] (h v) = x := by
  classical
  choose i j hjoin using hall
  let I := ∑ u ∈ C.attach, i u u.property
  let J := ∑ u ∈ C.attach, j u u.property
  refine ⟨I+J,h^[J] B,?_⟩
  intro v hv
  have hi : i v hv ≤ I :=
    Finset.single_le_sum (f := fun u : ↥C => i u u.property)
      (fun _ _ => Nat.zero_le _) (Finset.mem_attach C ⟨v,hv⟩)
  have hj : j v hv ≤ J :=
    Finset.single_le_sum (f := fun u : ↥C => j u u.property)
      (fun _ _ => Nat.zero_le _) (Finset.mem_attach C ⟨v,hv⟩)
  refine ⟨J-j v hv+i v hv, Finset.mem_Iic.mpr (by omega), ?_⟩
  rw [Function.iterate_add_apply, hjoin v hv, ← Function.iterate_add_apply,
    show J-j v hv+j v hv = J by omega]

/-- At a square landing, same-parity crossings coalesce at the two consecutive levels. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K, (∃ u : ℕ, 0 < u ∧ h u = k^2) →
    ∀ δ : ℕ, δ ≤ 1 →
    ∀ v w : ℕ, v < k^2+δ → w < k^2+δ → k^2+δ ≤ h v → k^2+δ ≤ h w →
      (h v)%2 = (h w)%2 → ∃ i j : ℕ, h^[i] (h v) = h^[j] (h w)

/-- A forward edge lands exactly on a square for arbitrarily large square indices. -/
def H2 : Prop := ∀ K : ℕ, ∃ k u : ℕ, K ≤ k ∧ 0 < u ∧ h u = k^2

theorem main : H1 → H2 → OMA.R_Erdos414_erdos_414_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  rintro ⟨K,hsync⟩ hgate L
  obtain ⟨k,u,hk,hu,hland⟩ := hgate (max (max K L) 2)
  let B := k^2
  have hkle : k ≤ B := Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) k
  have hKL : max K L ≤ k := (le_max_left _ _).trans hk
  have hk2 : 2 ≤ k := (le_max_right _ _).trans hk
  have hK : K ≤ k := (le_max_left _ _).trans hKL
  have hL : L ≤ B := (le_max_right _ _).trans (hKL.trans hkle)
  have hpos : 0 < B := by omega
  have hlanding : h u = B := hland
  have huB : u < B := by rw [← hlanding]; exact grows hu
  have hnextB : B < h B := grows hpos
  have hflip : (h B)%2 ≠ B%2 := square_step_changes_parity (by omega : k ≠ 0)
  let C := (Finset.Ico (B-2*Nat.sqrt B) B).filter fun v => B ≤ h v
  have hall (v : ℕ) (hv : v ∈ C) : ∃ i j : ℕ, h^[i] (h v) = h^[j] B := by
    have hvB : v < B := (Finset.mem_Ico.mp (Finset.mem_filter.mp hv).1).2
    have hcross : B ≤ h v := (Finset.mem_filter.mp hv).2
    by_cases hpar : (h v)%2 = B%2
    · have hzero := hsync k hK ⟨u,hu,hland⟩ 0 (by decide)
      simp only [add_zero] at hzero
      have hpar' : (h v)%2 = (h u)%2 := by rwa [hlanding]
      obtain ⟨i,j,hij⟩ := hzero v u hvB huB hcross (by omega) hpar'
      exact ⟨i,j,by simpa only [hlanding] using hij⟩
    · have hv' : B < h v := lt_of_le_of_ne hcross fun he => hpar (congrArg (fun z : ℕ => z%2) he.symm)
      have hpar' : (h v)%2 = (h B)%2 := by omega
      obtain ⟨i,j,hij⟩ := hsync k hK ⟨u,hu,hland⟩ 1 (by decide) v B
        (by change v < B+1; omega) (by change B < B+1; omega)
        (by change B+1 ≤ h v; omega) (by change B+1 ≤ h B; omega) hpar'
      exact ⟨i,j+1,by rw [Function.iterate_succ_apply]; exact hij⟩
  obtain ⟨T,x,hcert⟩ := uniform_certificate C hall
  exact ⟨B,T,x,hL,fun v hv hcross => hcert v (Finset.mem_filter.mpr ⟨hv,hcross⟩)⟩

end OMA.R_Erdos414_erdos_414_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
