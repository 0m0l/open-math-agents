import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H1_R1_H2_R1

/-!
Counting pairs of neighbors in an independent set bounds its total degree.
The global count also gives a numerical edge and codegree constraint.
-/

open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H1_R1_H2_R1
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1

private lemma sharpen_order (n a m : ℤ) (hm : 2 ≤ m)
    (hlo : 467 * n ^ 2 < 2500 * a)
    (hpoly : a ^ 2 + n * (m * (a + n)) ≤ n * (a + m * (n * n))) :
    3 * n ≤ 70 * m + 12 := by
  by_contra! hbad
  have hn : 51 ≤ n := by omega
  have hsq : (467 * n ^ 2) ^ 2 < (2500 * a) ^ 2 :=
    (sq_lt_sq₀ (by positivity) (by nlinarith only [hlo, sq_nonneg n])).mpr hlo
  have hscale := mul_le_mul_of_nonneg_left hpoly (show 0 ≤ (2500 : ℤ) ^ 2 by norm_num)
  have hlo' := mul_le_mul_of_nonneg_left hlo.le
    (show 0 ≤ 2500 * n * (m - 1) by
      exact mul_nonneg (mul_nonneg (by norm_num) (by omega)) (by omega))
  have hcoeff : (467 * n) ^ 2 + 2500 * 467 * (m - 1) * n < 2500 ^ 2 * m * (n - 1) := by
    apply lt_of_mul_lt_mul_left (a := n ^ 2) _ (sq_nonneg n)
    nlinarith only [hsq, hlo', hscale]
  have hfactor : 0 ≤ (2500 : ℤ) ^ 2 * (n - 1) - 2500 * 467 * n := by
    linarith only [hn]
  have hgap := mul_nonneg (show 0 ≤ 3 * n - (70 * m + 13) by omega) hfactor
  have hpositive : 0 ≤ 18730 * n ^ 2 + 3097500 * n - 81250000 := by
    nlinarith only [sq_nonneg n, hn]
  nlinarith only [hcoeff, hgap, hpositive]

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (m : ℕ),
    (∀ x y, x ≠ y → ¬ G.Adj x y → (G.neighborSet x ∩ G.neighborSet y).ncard ≤ m) →
    ∀ S : Finset V, G.IsIndepSet (S : Set V) →
      let B := ∑ v ∈ S, (G.neighborSet v).ncard
      B ^ 2 ≤ (Fintype.card V - S.card) * (B + m * S.card * (S.card - 1))

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (a b : V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun v => (N v).ncard
    let c := fun u v => (N u ∩ N v).ncard
    let E := fun S => (G.induce S).edgeSet.ncard
    let D := ∑ v, d v ^ 2
    G.CliqueFree 3 → 16 ≤ n → ¬ G.Colorable 4 →
    934 * n ^ 2 < 10000 * e → 200 * e < 23 * n ^ 2 →
    2 * D ≤ n * e → 11240 * D + 931 * n ^ 3 < 14163 * n * e →
    (∀ I, G.IsIndepSet I → 1000 * I.ncard < 357 * n) →
    (¬ ∃ φ : V → Fin 5, ∀ u v, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∀ u v, ¬ G.Adj u v → 2 * (N u ∪ N v).ncard < n) →
    (∀ u v w, ¬ G.Adj u v → ¬ G.Adj u w → ¬ G.Adj v w →
      2 * (N u ∪ N v ∪ N w).ncard < n) →
    10 * n * e < 6 * D + n ^ 3 →
    3 * n * D + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ v, d v ^ 3) →
    (∀ v, 4 * E (Set.univ \ N v) < (n - 1 - d v) * (n - 2 * d v)) →
    (∀ v, 250 * d v < 67 * n) → (∃ v, 4 * d v < n) →
    (∀ u v, G.Adj u v → 2 * (d u + d v) ≤ n) →
    (∃ u v, let R := Set.univ \ (N u ∪ N v)
      G.Adj u v ∧ d u ≤ d v ∧ 33 * n < 200 * d u ∧ 4 * e ≤ n * (d u + d v) ∧
      (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) ∧
      1000 * E R < 43 * n ^ 2 ∧ ¬ (G.induce R).Colorable 2) →
    a ≠ b → ¬ G.Adj a b → 2 ≤ c a b → n < 24 * c a b + 4 →
    3 * n ≤ 70 * c a b + 12 →
    (∀ x y, x ≠ y → ¬ G.Adj x y → c x y ≤ c a b) →
    D + c a b * (2 * e + n) ≤ 2 * e + c a b * (n * n) →
    (2 * e)^2 + n * (c a b * (2 * e + n)) ≤ n * (2 * e + c a b * (n * n)) →
    (∀ S : Finset V, G.IsIndepSet (S : Set V) →
      let B := ∑ v ∈ S, d v
      B ^ 2 ≤ (n - S.card) * (B + c a b * S.card * (S.card - 1))) →
    (∀ S, n ≤ 2 * S.ncard → 2 * S.ncard ^ 2 < 25 * E S) →
    (∀ S, n ≤ 2 * S.ncard + 1 → n ^ 2 < 50 * E S) → False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro hind hrest
  classical
  intro V _ G a b n e N d c E D hTF hn h4 hf hc hD hm hI hC5 hp ht hq hcu hcomp
    hdeg hmin hsum hedge hab hna hM2 h28 h24 hmax hmom hlarge hhalf
  have hcs : (2 * e)^2 ≤ n * D := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
      (fun _ => (1 : ℕ)) d
    have hsumd : ∑ v : V, d v = 2 * e := (two_mul_edgeSet_ncard G).symm
    have hone : (∑ _v : V, (1 : ℕ)) = n := by simp [n]
    simpa only [one_mul, one_pow, hone, hsumd, D] using h
  have hpoly : (2 * e)^2 + n * (c a b * (2 * e + n)) ≤
      n * (2 * e + c a b * (n * n)) := by
    calc
      _ ≤ n * D + n * (c a b * (2 * e + n)) :=
        Nat.add_le_add_right hcs _
      _ = n * (D + c a b * (2 * e + n)) := (Nat.mul_add ..).symm
      _ ≤ _ := Nat.mul_le_mul_left n hmom
  have hshort : 3 * n ≤ 70 * c a b + 12 := by
    have hlo : (467 : ℤ) * (n : ℤ)^2 < 2500 * (2 * (e : ℤ)) := by
      have h : (934 : ℤ) * (n : ℤ)^2 < 10000 * (e : ℤ) := by exact_mod_cast hf
      linarith only [h]
    exact_mod_cast sharpen_order (n : ℤ) (2 * (e : ℤ)) (c a b : ℤ)
      (by exact_mod_cast hM2) hlo (by exact_mod_cast hpoly)
  exact hrest V G a b hTF hn h4 hf hc hD hm hI hC5 hp ht hq hcu hcomp hdeg hmin hsum hedge
    hab hna hM2 h24 hshort hmax hmom hpoly (hind V G (c a b) hmax) hlarge hhalf

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
