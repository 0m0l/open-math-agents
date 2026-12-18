import OMAReductions.R_Erdos552_erdos_552_parts_ii_R3
import Mathlib

/-!
# Gaps in plane orders and the quadrilateral versus star problem

Two conjectural inputs suffice. The first predicts a nearby plane order
for a symmetric partial incidence system of nearly constant line size.
It does not ask that the system embed in a plane. The second bounds the
number of distinct prime divisors from any fixed finite initial segment
for sufficiently large plane orders. The threshold may depend on that
segment. The prime power conjecture would give this with m = 2.

We construct a whole interval of excluded orders by imposing disjoint
sets of prime divisors at consecutive offsets. In a graph without a
quadrilateral, counting paths of length two from each vertex then puts
all neighbourhood sizes in the narrow interval required by the first
input. We use a square number of vertices, varying the size of the star.

The two elementary graph embeddings are adapted from
proofs/Erdos552.erdos_552.parts.ii.R1.H1.lean in this repository.
-/

namespace OMA.R_Erdos552_erdos_552_parts_ii_R3_H2_R2

open SimpleGraph Finset

/-- Order stability for symmetric partial incidence systems at square sizes. -/
def H1 : Prop :=
  ∀ c : ℕ, ∃ D : ℕ, ∀ q : ℕ, D ≤ q →
    ∀ A : Fin (q^2) → Finset (Fin (q^2)),
      (∀ i, i ∉ A i) → (∀ i j, i ∈ A j ↔ j ∈ A i) →
      (∀ i j, i ≠ j → (A i ∩ A j).card ≤ 1) →
      (∀ i, q ≤ (A i).card + c ∧ (A i).card ≤ q + c + 1) →
      ∃ r : ℕ, 2 ≤ r ∧ q ≤ r + D ∧ r ≤ q + D ∧
        ∃ L : Fin (r^2+r+1) → Finset (Fin (r^2+r+1)),
          (∀ i, (L i).card = r + 1) ∧ (∀ i j, i ≠ j → (L i ∩ L j).card = 1)

/-- A uniform bound on the number of small prime factors, counted without
multiplicity, for square incidence systems of a projective plane. -/
def H2 : Prop :=
  ∃ m : ℕ, 2 ≤ m ∧ ∀ B : ℕ, ∃ Q : ℕ, ∀ r : ℕ, Q ≤ r → 2 ≤ r →
    ∀ L : Fin (r^2+r+1) → Finset (Fin (r^2+r+1)),
      (∀ i, (L i).card = r + 1) → (∀ i j, i ≠ j → (L i ∩ L j).card = 1) →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≤ B ∧ p ∣ r) → P.card < m

/-- Pick a modulus with m distinct prime divisors avoiding the previous modulus. -/
lemma fresh (M m : ℕ) (hM : 0 < M) :
    ∃ R : ℕ, 0 < R ∧ M.Coprime R ∧ ∃ P : Finset ℕ, P.card = m ∧
      ∀ p ∈ P, p.Prime ∧ p ∣ R := by
  induction m with
  | zero => exact ⟨1, by decide, by simp, ∅, rfl, by simp⟩
  | succ m ih =>
    obtain ⟨R, hR, co, P, size, fac⟩ := ih
    obtain ⟨p, big, hp⟩ := Nat.exists_infinite_primes (M + R + 1)
    have newp : p ∉ P := fun h => by have := Nat.le_of_dvd hR (fac p h).2; omega
    have cop : p.Coprime M := hp.coprime_iff_not_dvd.mpr fun h => by
      have := Nat.le_of_dvd hM h
      omega
    refine ⟨R * p, Nat.mul_pos hR hp.pos, Nat.coprime_mul_iff_right.mpr ⟨co, cop.symm⟩,
      insert p P, by rw [card_insert_of_notMem newp, size], ?_⟩
    intro t ht
    rcases mem_insert.mp ht with rfl | h
    · exact ⟨hp, dvd_mul_left _ _⟩
    · exact ⟨(fac t h).1, dvd_mul_of_dvd_left (fac t h).2 _⟩

/-- One residue class supplies all the divisors for the interval ending at x. -/
private lemma progression (m w : ℕ) :
    ∃ M x : ℕ, 0 < M ∧ ∀ i < w, ∃ P : Finset ℕ, P.card = m ∧
      ∀ p ∈ P, p.Prime ∧ p ∣ M ∧ x ≡ i [MOD p] := by
  induction w with
  | zero => exact ⟨1, 0, by decide, by simp⟩
  | succ w ih =>
    obtain ⟨M, x, hM, old⟩ := ih
    obtain ⟨R, hR, co, P, size, fac⟩ := fresh M m hM
    obtain ⟨y, hx, hw⟩ := Nat.chineseRemainder co x w
    refine ⟨M * R, y, Nat.mul_pos hM hR, ?_⟩
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · obtain ⟨T, sz, ht⟩ := old i h
      refine ⟨T, sz, fun p hp => ?_⟩
      obtain ⟨prime, dvd, eq⟩ := ht p hp
      exact ⟨prime, dvd_mul_of_dvd_left dvd _, (hx.of_dvd dvd).trans eq⟩
    · refine ⟨P, size, fun p hp => ?_⟩
      obtain ⟨prime, dvd⟩ := fac p hp
      exact ⟨prime, dvd_mul_of_dvd_right dvd _, hw.of_dvd dvd⟩

private lemma hole (sieve : H2) (D T : ℕ) :
    ∃ q : ℕ, T ≤ q ∧ ∀ r : ℕ, 2 ≤ r → q ≤ r + D → r ≤ q + D →
      ∀ L : Fin (r^2+r+1) → Finset (Fin (r^2+r+1)),
        (∀ i, (L i).card = r + 1) → (∀ i j, i ≠ j → (L i ∩ L j).card = 1) → False := by
  obtain ⟨m, _, test⟩ := sieve
  obtain ⟨M, x, hM, offsets⟩ := progression m (2 * D + 1)
  obtain ⟨Q, bound⟩ := test M
  let y := x + (T + Q + 2 * D) * M
  have large : T + Q + 2 * D ≤ y := by
    have := Nat.mul_le_mul_left (T + Q + 2 * D) hM
    dsimp [y]
    omega
  have hy : x ≡ y [MOD M] := by
    apply (Nat.modEq_iff_dvd' (show x ≤ y by dsimp [y]; omega)).mpr
    simp [y]
  refine ⟨y - D, by omega, ?_⟩
  intro r hr lo hi L rows pairs
  obtain ⟨P, size, fac⟩ := offsets (y - r) (by omega)
  have small := bound r (by omega) hr L rows pairs P (by
    intro p hp
    obtain ⟨prime, dvd, eq⟩ := fac p hp
    have h := (Nat.modEq_iff_dvd' (show y - r ≤ y by omega)).mp
      (eq.symm.trans (hy.of_dvd dvd))
    rw [show y - (y - r) = r by omega] at h
    exact ⟨prime, Nat.le_of_dvd hM dvd, h⟩)
  omega

private theorem c4_of_two_common {V : Type*} (G : SimpleGraph V) {a b x y : V}
    (hab : a ≠ b) (hxy : x ≠ y) (hax : G.Adj a x) (hbx : G.Adj b x)
    (hay : G.Adj a y) (hby : G.Adj b y) : (cycleGraph 4).IsContained G := by
  have h1 : a ≠ x := G.ne_of_adj hax
  have h2 : a ≠ y := G.ne_of_adj hay
  have h3 : b ≠ x := G.ne_of_adj hbx
  have h4 : b ≠ y := G.ne_of_adj hby
  let F : Fin 4 → V := ![a, x, b, y]
  have hinj : Function.Injective F := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [F] at h ⊢ <;>
      first
      | exact h1 h | exact h1 h.symm | exact h2 h | exact h2 h.symm
      | exact h3 h | exact h3 h.symm | exact h4 h | exact h4 h.symm
      | exact hab h | exact hab h.symm | exact hxy h | exact hxy h.symm
  have hmap : ∀ i j : Fin 4, (cycleGraph 4).Adj i j → G.Adj (F i) (F j) := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd h (by decide)
      | (simp only [F, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Fin.zero_eta,
          Fin.mk_one, Fin.reduceFinMk]
         first
         | exact hax | exact hax.symm | exact hbx | exact hbx.symm
         | exact hay | exact hay.symm | exact hby | exact hby.symm)
  exact ⟨⟨⟨F, fun {i j} h => hmap i j h⟩, hinj⟩⟩

/-- A vertex with at least m neighbours in the complement gives a complement star. -/
private theorem star_of_le_degree {N : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (m : ℕ) (v : Fin N) (hv : m ≤ Hᶜ.degree v) :
    (completeBipartiteGraph (Fin 1) (Fin m)).IsContained Hᶜ := by
  classical
  obtain ⟨t, ht, htc⟩ := Finset.exists_subset_card_eq hv
  let g := t.orderEmbOfFin htc
  have hg : ∀ j, g j ∈ Hᶜ.neighborFinset v := fun j => ht (t.orderEmbOfFin_mem htc j)
  let F : Fin 1 ⊕ Fin m → Fin N := Sum.elim (fun _ => v) (fun j => g j)
  have hinj : Function.Injective F := by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (Subsingleton.elim i j)
    · have := hg j
      simp only [F, Sum.elim_inl, Sum.elim_inr] at h
      rw [← h, mem_neighborFinset] at this
      exact absurd this (Hᶜ.loopless.irrefl v)
    · have := hg i
      simp only [F, Sum.elim_inl, Sum.elim_inr] at h
      rw [h, mem_neighborFinset] at this
      exact absurd this (Hᶜ.loopless.irrefl v)
    · simp only [F, Sum.elim_inr] at h
      exact congrArg Sum.inr (g.injective h)
  have hmap : ∀ x y : Fin 1 ⊕ Fin m, (completeBipartiteGraph (Fin 1) (Fin m)).Adj x y →
      Hᶜ.Adj (F x) (F y) := by
    rintro (i | i) (j | j) h
    · simp [completeBipartiteGraph] at h
    · have := hg j
      rw [mem_neighborFinset] at this
      exact this
    · have := hg i
      rw [mem_neighborFinset] at this
      exact this.symm
    · simp [completeBipartiteGraph] at h
  exact ⟨⟨⟨F, fun {x y} h => hmap x y h⟩, hinj⟩⟩

/-- The second neighbourhoods through different neighbours are disjoint
after deleting the starting vertex. -/
private lemma degree_budget {N d : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (free : ¬ (cycleGraph 4).IsContained G) (low : ∀ u, d ≤ G.degree u) (v : Fin N) :
    G.degree v * (d - 1) ≤ N := by
  let S := G.neighborFinset v
  let A := fun u => (G.neighborFinset u).erase v
  have disj : (S : Set (Fin N)).PairwiseDisjoint A := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨hne, ha'⟩ := mem_erase.mp hx
    have hb' := (mem_erase.mp hy).2
    exact free (c4_of_two_common G hab hne ((mem_neighborFinset _ _ _).mp ha')
      ((mem_neighborFinset _ _ _).mp hb') ((mem_neighborFinset _ _ _).mp ha).symm
      ((mem_neighborFinset _ _ _).mp hb).symm)
  calc
    G.degree v * (d - 1) = ∑ _u ∈ S, (d - 1) := by simp [S]
    _ ≤ ∑ u ∈ S, (A u).card := by
      apply sum_le_sum
      intro u hu
      have hv := ((mem_neighborFinset _ _ _).mp hu).symm
      dsimp only [A]
      rw [card_erase_of_mem ((mem_neighborFinset _ _ _).mpr hv), card_neighborFinset_eq_degree]
      exact Nat.sub_le_sub_right (low u) 1
    _ = (S.biUnion A).card := (card_biUnion disj).symm
    _ ≤ N := by simpa using card_le_univ (S.biUnion A)

private lemma narrow {q c a : ℕ} (big : (c + 1) * (c + 2) < q)
    (budget : a * (q - c - 1) ≤ q^2) : a ≤ q + c + 1 := by
  by_contra! h
  have hq : c + 1 ≤ q := by nlinarith
  have hle := (Nat.mul_le_mul_right (q - c - 1)
    (show q + c + 2 ≤ a by omega)).trans budget
  have eq : (q - c - 1) + (c + 1) = q := by omega
  nlinarith [congrArg (fun z : ℕ => (q + c + 2) * z) eq]

theorem main : H1 → H2 → OMA.R_Erdos552_erdos_552_parts_ii_R3.H2 := by
  classical
  intro stable sieve k
  rw [Set.infinite_iff_exists_gt]
  intro B
  let c := k + 1
  obtain ⟨D, near⟩ := stable c
  obtain ⟨q, large, gap⟩ := hole sieve D (B + D + (c + 1) * (c + 2) + 3)
  have big : (c + 1) * (c + 2) < q := by omega
  have cq : c ≤ q := by nlinarith
  let d := q - c
  let n := q^2 - d
  have hd : d ≤ q := Nat.sub_le _ _
  have hq : 2 ≤ q := by omega
  have hsq : 2 * q ≤ q^2 := by nlinarith
  have size : n + d = q^2 := by dsimp [n]; omega
  refine ⟨n, ?_, by omega⟩
  have cutoff : graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin n)) ≤ q^2 := by
    apply Nat.sInf_le
    intro G
    by_cases red : (cycleGraph 4).IsContained G
    · exact Or.inl red
    right
    by_contra noStar
    have low : ∀ v, d ≤ G.degree v := by
      intro v
      have hlt : Gᶜ.degree v < n := lt_of_not_ge fun h => noStar (star_of_le_degree G n v h)
      have sum := G.degree_compl (v := v)
      rw [Fintype.card_fin] at sum
      omega
    have meet : ∀ i j, i ≠ j → (G.neighborFinset i ∩ G.neighborFinset j).card ≤ 1 := by
      intro i j hij
      apply card_le_one.mpr
      intro a ha b hb
      simp only [mem_inter, mem_neighborFinset] at ha hb
      exact by_contra fun h => red (c4_of_two_common G hij h ha.1 ha.2 hb.1 hb.2)
    obtain ⟨r, hr, lo, hi, L, rows, pairs⟩ := near q (by omega) (fun i => G.neighborFinset i)
      (by simp) (fun i j => by simp only [mem_neighborFinset]; exact G.adj_comm j i) meet (by
        intro i
        rw [card_neighborFinset_eq_degree]
        exact ⟨by have := low i; dsimp [d] at this; omega,
          narrow big (degree_budget G red low i)⟩)
    exact gap r hr lo hi L rows pairs
  have le : graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin n)) + k - n
      ≤ q - 1 := by
    have := show d + k + 1 = q by dsimp [d, c]; omega
    omega
  have sq : (q - 1)^2 ≤ n := by
    have eq : q - 1 + 1 = q := by omega
    nlinarith [congrArg (fun z : ℕ => z^2) eq]
  exact (Nat.pow_le_pow_left le 2).trans sq

end OMA.R_Erdos552_erdos_552_parts_ii_R3_H2_R2
