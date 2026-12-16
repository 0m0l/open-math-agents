-- Credit: @MBimrose
import OMAReductions.R_oeis_a197988_R1_H1_R1
import Mathlib
open scoped BigOperators

/-!
# A197988, step `R1.H1.R1.H1`: finiteness from a bound on cubic vertices

`OMA.R_oeis_a197988_R1_H1_R1.H1` asks, for every `n > 0`, for both
`Nonempty (Classes (boundary n))` and `Finite (Classes (boundary n))`.

This file separates existence from finiteness and replaces the *dart* bound by a
bound on **cubic vertices**, which is the quantity the geometry actually controls
(a rim of fixed length cannot support unboundedly many trivalent interior vertices).

The mathematical content is the Euler bookkeeping `size_euler`

  `M.size = L + 3 * k3 M + 3`   (`L` = exterior face length, `k3` = # cubic vertices),

which is proved here from the patch axioms and Euler's formula, together with the
two consequences used below: `L` is the length of the prescribed rim word, and the
number of darts of a patch of size `≤ N` is finite in a strong sense
(`frameEquiv`: patches of bounded size are a dependent sum of
`Equiv.Perm (Fin k) × Equiv.Perm (Fin k) × Fin k`), so `Classes word` is finite.

* `H1` — a uniform cubic-vertex bound for patches with rim `boundary n`;
* `H2` — existence of at least one marked class at that size.
-/
namespace OMA.R_oeis_a197988_R1_H1_R1_H1_R2
open OMA.S_oeis_a197988

private lemma orbit_same {k : ℕ} {r : Equiv.Perm (Fin k)} {d e : Fin k}
    (h : r.SameCycle d e) : orbit r d = orbit r e := by
  apply Finset.ext
  intro w
  simp only [orbit, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hw
    exact Equiv.Perm.SameCycle.trans (Equiv.Perm.SameCycle.symm h) hw
  · intro hw
    exact Equiv.Perm.SameCycle.trans h hw

private lemma orbits_pairwise {k : ℕ} {r : Equiv.Perm (Fin k)} :
    ∀ x ∈ orbits r, ∀ y ∈ orbits r, x ≠ y → Disjoint x y := by
  intro x hx y hy hxy
  obtain ⟨d, -, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hy
  refine Finset.disjoint_left.mpr ?_
  intro z hz1 hz2
  simp only [orbit, Finset.mem_filter, Finset.mem_univ, true_and] at hz1 hz2
  exact hxy (orbit_same (Equiv.Perm.SameCycle.trans hz1 (Equiv.Perm.SameCycle.symm hz2)))

private lemma sum_orbits (k : ℕ) (r : Equiv.Perm (Fin k)) :
    ∑ F ∈ orbits r, F.card = k := by
  have hunion : (orbits r).biUnion (fun F => F) = Finset.univ := by
    apply Finset.ext
    intro d
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    exact ⟨orbit r d, Finset.mem_image.mpr ⟨d, Finset.mem_univ d, rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ d, Equiv.Perm.SameCycle.refl r d⟩⟩
  rw [← Finset.card_biUnion orbits_pairwise, hunion, Finset.card_univ, Fintype.card_fin]

/-- A fixed-point-free involution on a finite type gives an even cardinality. -/
private lemma even_of_flip {k : ℕ} (f : Equiv.Perm (Fin k))
    (h2 : ∀ d, f (f d) = d) (hne : ∀ d, f d ≠ d) : ∃ m, k = 2 * m := by
  set P : Finset (Finset (Fin k)) := Finset.univ.image (fun d => ({d, f d} : Finset (Fin k))) with hP
  have hcard2 : ∀ p ∈ P, p.card = 2 := by
    intro p hp
    obtain ⟨d, -, rfl⟩ := Finset.mem_image.mp hp
    rw [Finset.card_insert_of_notMem (by simpa using (hne d).symm), Finset.card_singleton]
  have hdisj : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → Disjoint x y := by
    intro x hx y hy hxy
    obtain ⟨d, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.disjoint_left.mpr ?_
    intro z hz1 hz2
    have hz1' : z = d ∨ z = f d := by simpa using hz1
    have hz2' : z = e ∨ z = f e := by simpa using hz2
    have k1 : ({d, f d} : Finset (Fin k)) = {z, f z} := by
      rcases hz1' with rfl | hz
      · rfl
      · rw [hz, h2 d]
        exact Finset.insert_comm d (f d) ∅
    have k2 : ({e, f e} : Finset (Fin k)) = {z, f z} := by
      rcases hz2' with rfl | hz
      · rfl
      · rw [hz, h2 e]
        exact Finset.insert_comm e (f e) ∅
    exact hxy (k1.trans k2.symm)
  have hunion : P.biUnion (fun p => p) = Finset.univ := by
    apply Finset.ext
    intro d
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    exact ⟨{d, f d}, Finset.mem_image.mpr ⟨d, Finset.mem_univ d, rfl⟩, by simp⟩
  have : k = ∑ p ∈ P, p.card := by
    rw [← Finset.card_biUnion hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  rw [this, Finset.sum_congr rfl hcard2, Finset.sum_const, smul_eq_mul]
  exact ⟨P.card, by ring⟩

/-- `k3 M`: the number of cubic vertices (turn orbits of size `3`). -/
private def k3 (M : MapData) : ℕ := ((orbits M.turn).filter (fun V => V.card = 3)).card

/-- The faces other than the exterior one are the `inside` faces. -/
private lemma outside_mem (M : MapData) : outside M ∈ orbits (face M) :=
  Finset.mem_image.mpr ⟨M.root, Finset.mem_univ _, rfl⟩

/-- Sum of the face sizes splits into the exterior face and the interior faces. -/
private lemma face_split (M : MapData) :
    M.size = (outside M).card + ∑ F ∈ inside M, F.card := by
  have hsum := sum_orbits M.size (face M)
  have herase := Finset.sum_erase_add (orbits (face M)) (fun F => F.card) (outside_mem M)
  rw [inside]
  omega

/-- The interior faces contribute `6 * (#interior faces) - 3` darts. -/
private lemma inside_sum (word : List ℕ) (M : MapData) (h : IsPatch word M) :
    (∑ F ∈ inside M, F.card) + 3 = 6 * (inside M).card := by
  have h56 : ∀ F ∈ inside M, F.card = 5 ∨ F.card = 6 := h.2.2.2.2.2.2.2.2.2.1
  have hthree : ((inside M).filter (fun F => F.card = 5)).card = 3 := h.2.2.2.2.2.2.2.2.2.2.1
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := inside M) (f := fun F => F.card)
    (p := fun F => F.card = 5)
  have hge : 3 ≤ (inside M).card := by
    rw [← hthree]
    exact Finset.card_filter_le _ _
  have hfive : ∑ F ∈ (inside M).filter (fun F => F.card = 5), F.card = 5 * 3 := by
    rw [Finset.sum_congr rfl (fun F hF => (Finset.mem_filter.mp hF).2), Finset.sum_const,
      smul_eq_mul, hthree]
  have hsix : ∑ F ∈ (inside M).filter (fun F => ¬ F.card = 5), F.card
      = 6 * ((inside M).card - 3) := by
    have hc : ((inside M).filter (fun F => ¬ F.card = 5)).card = (inside M).card - 3 := by
      have := Finset.card_filter_add_card_filter_not (s := inside M) (p := fun F => F.card = 5)
      omega
    rw [Finset.sum_congr rfl (fun F hF => ?_), Finset.sum_const, smul_eq_mul, hc, mul_comm]
    have hnot := (Finset.mem_filter.mp hF).2
    rcases h56 F (Finset.mem_filter.mp hF).1 with h5 | h6
    · exact absurd h5 hnot
    · exact h6
  omega

/-- The vertices are cubic or of degree two, and contribute `2 * #vertices + k3`. -/
private lemma turn_sum (word : List ℕ) (M : MapData) (h : IsPatch word M) :
    M.size = 2 * (orbits M.turn).card + k3 M := by
  have hdeg : ∀ V ∈ orbits M.turn, V.card = 2 ∨ V.card = 3 := by
    intro V hV
    obtain ⟨d, -, rfl⟩ := Finset.mem_image.mp hV
    rcases h.2.2.2.2.2.2.2.2.1 d with h3 | ⟨h2, -⟩
    · exact Or.inr h3
    · exact Or.inl h2
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := orbits M.turn)
    (f := fun V => V.card) (p := fun V => V.card = 3)
  have hle : k3 M ≤ (orbits M.turn).card := Finset.card_filter_le _ _
  have hc3 : ((orbits M.turn).filter (fun V => ¬ V.card = 3)).card
      = (orbits M.turn).card - k3 M := by
    have := Finset.card_filter_add_card_filter_not (s := orbits M.turn) (p := fun V => V.card = 3)
    simp only [k3]
    omega
  have hthree : ∑ V ∈ (orbits M.turn).filter (fun V => V.card = 3), V.card = 3 * k3 M := by
    rw [Finset.sum_congr rfl (fun V hV => (Finset.mem_filter.mp hV).2), Finset.sum_const,
      smul_eq_mul, k3, mul_comm]
  have htwo : ∑ V ∈ (orbits M.turn).filter (fun V => ¬ V.card = 3), V.card
      = 2 * ((orbits M.turn).card - k3 M) := by
    rw [Finset.sum_congr rfl (fun V hV => ?_), Finset.sum_const, smul_eq_mul, hc3, mul_comm]
    have hnot := (Finset.mem_filter.mp hV).2
    rcases hdeg V (Finset.mem_filter.mp hV).1 with h2 | h3
    · exact h2
    · exact absurd h3 hnot
  have htotal := sum_orbits M.size M.turn
  have halg : 3 * k3 M + 2 * ((orbits M.turn).card - k3 M)
      = 2 * (orbits M.turn).card + k3 M := by omega
  omega

/-- **Euler bookkeeping for the patch.**  With the exterior face of length `L` and `k3`
cubic vertices, `size = L + 3 * k3 + 3`; equivalently the number of interior faces
determines everything: `size = L + 6 * Fi - 3` and `k3 = 2 * Fi - 2`. -/
theorem size_euler (word : List ℕ) (M : MapData) (h : IsPatch word M) :
    M.size = (outside M).card + 3 * k3 M + 3 := by
  have hA := turn_sum word M h
  have hB := face_split M
  have hC := inside_sum word M h
  have hinv := h.1
  obtain ⟨m, hm⟩ := even_of_flip M.flip (fun d => (hinv d).1) (fun d => (hinv d).2)
  have hFf : (orbits (face M)).card = (inside M).card + 1 := by
    have hmem := outside_mem M
    rw [inside]
    rw [Finset.card_erase_add_one hmem]
  have hE : (orbits M.turn).card + (orbits (face M)).card = M.size / 2 + 2 :=
    h.2.2.2.2.2.2.1
  have hpar : 2 * (M.size / 2) = M.size := by
    rw [hm]
    omega
  omega


/-- **Euler bookkeeping, face form:** the darts of a patch are the rim plus
`5 * 3 + 6 * (Fi - 3)` interior darts. -/
theorem size_euler_face (word : List ℕ) (M : MapData) (h : IsPatch word M) :
    M.size + 3 = (outside M).card + 6 * (inside M).card := by
  have hB := face_split M
  have hC := inside_sum word M h
  omega

/-- **Euler bookkeeping, vertex form:** the number of cubic vertices is determined by
the number of interior faces. -/
theorem k3_eq (word : List ℕ) (M : MapData) (h : IsPatch word M) :
    k3 M = 2 * (inside M).card - 2 := by
  have hA := turn_sum word M h
  have hB := face_split M
  have hC := inside_sum word M h
  have hinv := h.1
  obtain ⟨m, hm⟩ := even_of_flip M.flip (fun d => (hinv d).1) (fun d => (hinv d).2)
  have hFf : (orbits (face M)).card = (inside M).card + 1 := by
    have hmem := outside_mem M
    rw [inside]
    rw [Finset.card_erase_add_one hmem]
  have hE : (orbits M.turn).card + (orbits (face M)).card = M.size / 2 + 2 :=
    h.2.2.2.2.2.2.1
  have hpar : 2 * (M.size / 2) = M.size := by
    rw [hm]
    omega
  have hge : 3 ≤ (inside M).card := by
    have hthree : ((inside M).filter (fun F => F.card = 5)).card = 3 := h.2.2.2.2.2.2.2.2.2.2.1
    rw [← hthree]
    exact Finset.card_filter_le _ _
  omega

/-- The length of the rim word is the number of darts on the exterior face. -/
theorem boundaryWord_length (M : MapData) (d : Fin M.size) :
    (boundaryWord M d).length = (outside M).card := by
  rw [boundaryWord, List.length_map, List.length_range]

/-- A bound on cubic vertices bounds the size of a patch with a prescribed rim. -/
theorem size_le_of_k3_le (word : List ℕ) (M : MapData) (h : IsPatch word M) (N : ℕ)
    (hN : k3 M ≤ N) : M.size ≤ word.length + 3 * N + 3 := by
  have hE := size_euler word M h
  have h13 := h.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨d, -, hd⟩ := h13
  have hL : (outside M).card = word.length := by
    rcases hd with hd | hd
    · rw [← boundaryWord_length M d, hd]
    · rw [← boundaryWord_length M d, hd, List.length_reverse]
  omega

/-- Patches of bounded size, as a dependent sum of finite frames. -/
private def frameEquiv (N : ℕ) :
    {M : MapData // M.size ≤ N} ≃
      Σ k : {k : ℕ // k ≤ N}, Equiv.Perm (Fin k.1) × Equiv.Perm (Fin k.1) × Fin k.1 where
  toFun M := ⟨⟨M.1.size, M.2⟩, M.1.flip, M.1.turn, M.1.root⟩
  invFun x := ⟨⟨x.1.1, x.2.1, x.2.2.1, x.2.2.2⟩, x.1.2⟩
  left_inv := by rintro ⟨⟨s, f, t, r⟩, h⟩; simp
  right_inv := by rintro ⟨⟨s, h⟩, f, t, r⟩; simp

private instance finite_index (N : ℕ) : Finite {k : ℕ // k ≤ N} :=
  Finite.of_injective (fun k => (⟨k.1, by omega⟩ : Fin (N + 1)))
    (fun a b h => Subtype.ext (by simpa using congrArg (fun x : Fin (N + 1) => x.1) h))

private theorem finite_size_le (N : ℕ) : Finite {M : MapData // M.size ≤ N} :=
  Finite.of_injective (frameEquiv N) (frameEquiv N).injective

private theorem finite_patches (word : List ℕ) (N : ℕ)
    (h : ∀ M : MapData, IsPatch word M → M.size ≤ N) :
    Finite {M : MapData // IsPatch word M} := by
  haveI := finite_size_le N
  exact Finite.of_injective (fun P : {M : MapData // IsPatch word M} =>
      (⟨P.1, h P.1 P.2⟩ : {M : MapData // M.size ≤ N}))
    (fun a b hab => by
      have h' : a.1 = b.1 := congrArg (fun x : {M : MapData // M.size ≤ N} => x.1) hab
      exact Subtype.ext h')

/-- A uniform dart-count bound implies finiteness of the marked classes. -/
theorem finite_of_size_bound (word : List ℕ) (N : ℕ)
    (h : ∀ M : MapData, IsPatch word M → M.size ≤ N) : Finite (Classes word) := by
  haveI := finite_patches word N h
  refine Finite.of_surjective
    (Quot.mk (fun P Q : {M : MapData // IsPatch word M} => Isomorphic P.val Q.val)) ?_
  intro q
  exact Quot.inductionOn q (fun P => ⟨⟨P.1, P.2⟩, rfl⟩)

/-- H1: a uniform bound on the number of cubic vertices of a patch with rim `boundary n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∃ N : ℕ, ∀ M : MapData, IsPatch (boundary n) M →
    ((orbits M.turn).filter (fun V => V.card = 3)).card ≤ N

/-- H2: at every size at least one marked class exists. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → Nonempty (Classes (boundary n))

/-- Reduction of `R1.H1.R1.H1`: a cubic-vertex bound plus existence give `Nonempty ∧ Finite`. -/
theorem main : H1 → H2 → OMA.R_oeis_a197988_R1_H1_R1.H1 := by
  intro hb hne n hn
  refine ⟨hne n hn, finite_of_size_bound (boundary n)
      ((boundary n).length + 3 * Classical.choose (hb n hn) + 3) ?_⟩
  intro M hM
  exact size_le_of_k3_le (boundary n) M hM _ (Classical.choose_spec (hb n hn) M hM)

end OMA.R_oeis_a197988_R1_H1_R1_H1_R2
