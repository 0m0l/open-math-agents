import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1
import Mathlib.Tactic

/-!
The degree second moment forces a nonadjacent pair with more than one twenty-eighth
of the vertices as common neighbors. H1 proves the numerical bound behind the
count. H2 assumes a pair of maximum codegree in the sparse-half problem.
-/

open scoped BigOperators
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H1_R1

private lemma sq_sum_le_card_mul_sum_sq_int {V : Type} [Fintype V] (f : V → ℤ) :
    (∑ v : V, f v) ^ 2 ≤ (Fintype.card V : ℤ) * ∑ v : V, f v ^ 2 := by
  simpa using
    (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V) (fun _ => (1 : ℤ)) f)

private lemma codegree_moment_bound {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3) (c k : ℕ)
    (hcap : ∀ u v : V, u ≠ v → ¬ G.Adj u v →
      c * (G.neighborSet u ∩ G.neighborSet v).ncard ≤ k) :
    c * (∑ v : V, (G.neighborSet v).ncard ^ 2) +
        k * (2 * G.edgeSet.ncard + Fintype.card V) ≤
      c * (2 * G.edgeSet.ncard) + k * (Fintype.card V * Fintype.card V) := by
  classical
  let d (u : V) := (G.neighborSet u).ncard
  let codeg (u v : V) := (G.neighborSet u ∩ G.neighborSet v).ncard
  have hdsum : ∑ u : V, d u = 2 * G.edgeSet.ncard := (two_mul_edgeSet_ncard G).symm
  have hind (z : V) : (∑ u : V, if G.Adj z u then 1 else 0) = d z := by
    change _ = (G.neighborSet z).ncard
    rw [ncard_neighborSet_eq_card_filter, Finset.card_filter]
  have hcount : (∑ u : V, ∑ v : V, codeg u v) = ∑ z : V, d z ^ 2 := by
    have hform (u v : V) : codeg u v =
        ∑ z : V, (if G.Adj z u then 1 else 0) * (if G.Adj z v then 1 else 0) := by
      have hs : G.neighborSet u ∩ G.neighborSet v =
          ↑((Finset.univ : Finset V).filter fun z => G.Adj z u ∧ G.Adj z v) := by
        ext z
        simp [SimpleGraph.mem_neighborSet, G.adj_comm u z, G.adj_comm v z]
      change (G.neighborSet u ∩ G.neighborSet v).ncard = _
      rw [hs, Set.ncard_coe_finset, Finset.card_filter]
      apply Finset.sum_congr rfl
      intro z _
      by_cases hu : G.Adj z u <;> by_cases hv : G.Adj z v <;> simp [hu, hv]
    simp only [hform]
    calc
      _ = ∑ u : V, ∑ z : V, ∑ v : V,
          (if G.Adj z u then 1 else 0) * (if G.Adj z v then 1 else 0) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ z : V, ∑ u : V, ∑ v : V,
          (if G.Adj z u then 1 else 0) * (if G.Adj z v then 1 else 0) := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro z _
        simp_rw [← Finset.mul_sum, hind]
        rw [← Finset.sum_mul, hind, pow_two]
  have hdiag (u : V) : (∑ v : V, if u = v then d u else 0) = d u := by
    simp
  have hflag (u : V) : (∑ v : V, if u = v ∨ G.Adj u v then 1 else 0) = 1 + d u := by
    have hsplit (v : V) : (if u = v ∨ G.Adj u v then 1 else 0 : ℕ) =
        (if u = v then 1 else 0) + (if G.Adj u v then 1 else 0) := by
      by_cases heq : u = v
      · subst v
        simp
      · simp [heq]
    simp only [hsplit, Finset.sum_add_distrib, hind]
    simp
  have hpoint (u v : V) :
      c * codeg u v + k * (if u = v ∨ G.Adj u v then 1 else 0) ≤
        c * (if u = v then d u else 0) + k := by
    by_cases heq : u = v
    · subst v
      simp [codeg, d]
    · by_cases ha : G.Adj u v
      · have hempty : G.neighborSet u ∩ G.neighborSet v = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro z hz
          exact not_adj_of_cliqueFree_three hTF ha hz.2 hz.1
        simp [heq, ha, codeg, hempty]
      · simpa [heq, ha, codeg] using hcap u v heq ha
  have htotal := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun u _ =>
    Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun v _ => hpoint u v))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hdiag, hflag,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at htotal
  rw [hcount, hdsum] at htotal
  simpa [add_comm, mul_left_comm, mul_comm, mul_assoc] using htotal


def H1 : Prop :=
  ∀ n a D : ℤ, 12 ≤ n → 467 * n ^ 2 < 2500 * a → a ^ 2 ≤ n * D →
    (n < 28 → D ≤ a) →
    (28 ≤ n → 28 * D + n * (a + n) ≤ 28 * a + n ^ 3) → False

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let d := fun v : V => (G.neighborSet v).ncard
    let c := fun u v : V => (G.neighborSet u ∩ G.neighborSet v).ncard
    G.CliqueFree 3 → 12 ≤ n → ¬ G.Colorable 4 →
    934 * n ^ 2 < 10000 * e → 200 * e < 23 * n ^ 2 →
    2 * (∑ v, d v ^ 2) ≤ n * e →
    11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 1000 * I.ncard < 357 * n) →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < n) →
    (∀ a b c : V, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c →
      2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard < n) →
    10 * n * e < 6 * (∑ v, d v ^ 2) + n ^ 3 →
    3 * n * (∑ v, d v ^ 2) + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ v, d v ^ 3) →
    (∀ v : V, 4 * (G.induce (Set.univ \ G.neighborSet v)).edgeSet.ncard <
      (n - 1 - d v) * (n - 2 * d v)) →
    (∀ v : V, 250 * d v < 67 * n) →
    (∃ v : V, 4 * d v < n) →
    (∀ x y : V, G.Adj x y → 2 * (d x + d y) ≤ n) →
    (∃ u v : V, let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
      G.Adj u v ∧ d u ≤ d v ∧ 33 * n < 200 * d u ∧ 4 * e ≤ n * (d u + d v) ∧
      (∀ x y : V, G.Adj x y → d x + d y ≤ d u + d v) ∧
      1000 * (G.induce R).edgeSet.ncard < 43 * n ^ 2 ∧
      ¬ (G.induce R).Colorable 2) →
    (∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ n < 28 * c u v ∧
      ∀ x y : V, x ≠ y → ¬ G.Adj x y → c x y ≤ c u v) →
    (29 ≤ n → ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * (G.induce V').edgeSet.ncard ≤ n ^ 2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1.H1 := by
  intro hnum hrest V _ G n e d hTF hn h4 hf hc hD hm hI hC5 hp ht hq hcu hcomp hdeg hmin hsum hedge hC4
  classical
  apply hrest V G hTF hn h4 hf hc hD hm hI hC5 hp ht hq hcu hcomp hdeg hmin hsum hedge _ hC4
  let pairs := (Finset.univ : Finset (V × V)).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2)
  let codeg (p : V × V) := (G.neighborSet p.1 ∩ G.neighborSet p.2).ncard
  have hpairmem (x y : V) (hne : x ≠ y) (ha : ¬ G.Adj x y) : (x, y) ∈ pairs :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, ha⟩
  suffices hex : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ n < 28 * codeg (u, v) by
    obtain ⟨u, v, huv, ha, hbig⟩ := hex
    obtain ⟨⟨x, y⟩, hxy, hmax⟩ :=
      Finset.exists_max_image pairs codeg ⟨(u, v), hpairmem u v huv ha⟩
    obtain ⟨hne, hnotadj⟩ := (Finset.mem_filter.mp hxy).2
    refine ⟨x, y, hne, hnotadj, ?_, fun w z hne' ha' => hmax (w, z) (hpairmem w z hne' ha')⟩
    exact lt_of_lt_of_le hbig (Nat.mul_le_mul_left _ (hmax (u, v) (hpairmem u v huv ha)))
  by_contra! hlow
  have hcs := sq_sum_le_card_mul_sum_sq_int (fun v : V => (d v : ℤ))
  have hdsum : ∑ v : V, d v = 2 * e := (two_mul_edgeSet_ncard G).symm
  have hzsum : (∑ v : V, (d v : ℤ)) = 2 * (e : ℤ) := by exact_mod_cast hdsum
  rw [hzsum] at hcs
  change (2 * (e : ℤ)) ^ 2 ≤ (n : ℤ) * ∑ v : V, (d v : ℤ) ^ 2 at hcs
  have hdensity : 467 * (n : ℤ) ^ 2 < 2500 * (2 * (e : ℤ)) := by
    have hh : 934 * (n : ℤ) ^ 2 < 10000 * (e : ℤ) := by exact_mod_cast hf
    linarith
  apply hnum (n : ℤ) (2 * (e : ℤ)) (∑ v : V, (d v : ℤ) ^ 2) (by exact_mod_cast hn) hdensity hcs
  · intro hsmall
    have hsmallN : n < 28 := by exact_mod_cast hsmall
    have hzero : ∀ u v : V, u ≠ v → ¬ G.Adj u v →
        1 * (G.neighborSet u ∩ G.neighborSet v).ncard ≤ 0 := by
      intro u v huv ha
      have h := hlow u v huv ha
      change 28 * (G.neighborSet u ∩ G.neighborSet v).ncard ≤ n at h
      omega
    have hh := codegree_moment_bound G hTF 1 0 hzero
    simp only [one_mul, zero_mul, add_zero] at hh
    exact_mod_cast hh
  · intro _
    have hh := codegree_moment_bound G hTF 28 n hlow
    have heq : n * (n * n) = n ^ 3 := by ring
    rw [heq] at hh
    exact_mod_cast hh

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H1_R1
