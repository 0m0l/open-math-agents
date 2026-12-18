-- Builds on reductions/Erdos1020.erdos_1020.R1.H2.R2.lean (lefttosolve main).
-- Credit: @MBimrose
import OMAReductions.R_Erdos1020_erdos_1020_R1_H2_R2
import Mathlib

/-!
# Symmetry-breaking reduction of the clique-side diversity bound

`H1` is the clique-side family bound with the additional normalization that the
initial `r`-set lies in the family. `H2` is the relabelling step saying that any
`r`-subset of `Fin n` can be carried to that initial block by a permutation.
The main theorem transports an arbitrary family across such a permutation; the
cardinality, independence, covering and density hypotheses are invariant, and
the normalized family satisfies `H1`.
-/

namespace OMA.R_Erdos1020_erdos_1020_R1_H2_R2_H1_R1

open Finset

/-- Mapping subsets by a permutation is injective. -/
private lemma perm_map_injective {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Function.Injective (fun e : Finset (Fin n) => e.map σ.toEmbedding) := by
  intro a b h
  change a.map σ.toEmbedding = b.map σ.toEmbedding at h
  ext x
  constructor
  · intro hx
    have hmem : σ x ∈ a.map σ.toEmbedding :=
      Finset.mem_map.mpr ⟨x, hx, rfl⟩
    rw [h] at hmem
    obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp hmem
    have hyx' : y = x := σ.injective hyx
    exact hyx' ▸ hy
  · intro hx
    have hmem : σ x ∈ b.map σ.toEmbedding :=
      Finset.mem_map.mpr ⟨x, hx, rfl⟩
    rw [← h] at hmem
    obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp hmem
    have hyx' : y = x := σ.injective hyx
    exact hyx' ▸ hy

/-- A finite set mapped forward and then back by a permutation is unchanged. -/
private lemma map_perm_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : Finset (Fin n)) :
    (f.map σ.toEmbedding).map σ.symm.toEmbedding = f := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp hx
    obtain ⟨z, hz, hzy⟩ := Finset.mem_map.mp hy
    rw [← hyx, ← hzy]
    simpa using hz
  · intro hx
    exact Finset.mem_map.mpr
      ⟨σ x, Finset.mem_map.mpr ⟨x, hx, rfl⟩, by simp⟩

/-- A matching in the image family pulls back to a matching in the original family. -/
private lemma matching_of_image {n k : ℕ} (σ : Equiv.Perm (Fin n))
    (H : Finset (Finset (Fin n)))
    (h : (H.image (fun e => e.map σ.toEmbedding)).HasHypergraphMatching k) :
    H.HasHypergraphMatching k := by
  obtain ⟨M', hM'sub, hM'card, hM'disj⟩ := h
  let M : Finset (Finset (Fin n)) :=
    M'.image (fun e => e.map σ.symm.toEmbedding)
  refine ⟨M, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp (hM'sub he')
    rw [map_perm_symm σ f]
    exact hf
  · rw [Finset.card_image_of_injective _ (perm_map_injective σ.symm)]
    exact hM'card
  · intro a ha b hb hab
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
    have hab' : a' ≠ b' := by
      intro heq
      apply hab
      rw [heq]
    have hd : Disjoint a' b' := hM'disj ha' hb' hab'
    rw [Finset.disjoint_map]
    exact hd

/-- Normalized clique-side bound, with the initial `r`-set as a distinguished edge. -/
def H1 : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∀ n k : ℕ, 2 ≤ k → r*k < n →
    (n.choose r - (n-k+1).choose r) ≤ (r*k-1).choose r →
    ∀ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card = r) →
    ¬ H.HasHypergraphMatching k →
    (∀ C : Finset (Fin n), C.card = k-1 → ∃ e ∈ H, Disjoint e C) →
    k * H.card ≤ n.choose r * (k-1) →
    (Finset.univ.filter (fun i : Fin n => i.val < r)) ∈ H →
    H.card ≤ (r*k-1).choose r

/-- Every `r`-subset can be carried to the standard initial `r`-set by a permutation. -/
def H2 : Prop :=
  ∀ (n r : ℕ), r ≤ n → ∀ B : Finset (Fin n), B.card = r →
    ∃ e : Equiv.Perm (Fin n),
      B.map e.toEmbedding = Finset.univ.filter (fun i : Fin n => i.val < r)

theorem main : H1 → H2 →
    OMA.R_Erdos1020_erdos_1020_R1_H2_R2.H1 := by
  classical
  intro h1 h2 r hr n k hk hnk hcmp H hHcard hHno hHcov hHdens
  by_cases hHne : H.Nonempty
  · obtain ⟨e0, he0⟩ := hHne
    have he0card : e0.card = r := hHcard e0 he0
    have hrn : r ≤ n := by
      have hkpos : 0 < k := by omega
      have hle : r ≤ r * k := Nat.le_mul_of_pos_right r hkpos
      exact le_trans hle (Nat.le_of_lt hnk)
    obtain ⟨σ, hσ⟩ := h2 n r hrn e0 he0card
    let H' : Finset (Finset (Fin n)) :=
      H.image (fun e => e.map σ.toEmbedding)
    have hH'fixed : (Finset.univ.filter (fun i : Fin n => i.val < r)) ∈ H' :=
      Finset.mem_image.mpr ⟨e0, he0, hσ⟩
    have hH'card_edge : ∀ e ∈ H', e.card = r := by
      intro e he
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
      rw [Finset.card_map]
      exact hHcard f hf
    have hH'no : ¬ H'.HasHypergraphMatching k := by
      intro hm
      exact hHno (matching_of_image σ H hm)
    have hH'cov : ∀ C' : Finset (Fin n), C'.card = k-1 →
        ∃ e' ∈ H', Disjoint e' C' := by
      intro C' hC'
      let C : Finset (Fin n) := C'.map σ.symm.toEmbedding
      have hCcard : C.card = k-1 := by
        dsimp [C]
        rw [Finset.card_map]
        exact hC'
      obtain ⟨e, heH, hdisj⟩ := hHcov C hCcard
      refine ⟨e.map σ.toEmbedding, Finset.mem_image.mpr ⟨e, heH, rfl⟩, ?_⟩
      have hCmap : C.map σ.toEmbedding = C' := by
        dsimp [C]
        simpa using map_perm_symm σ.symm C'
      rw [← hCmap, Finset.disjoint_map]
      exact hdisj
    have hH'card : H'.card = H.card := by
      dsimp [H']
      exact Finset.card_image_of_injective _ (perm_map_injective σ)
    have hH'dens : k * H'.card ≤ n.choose r * (k-1) := by
      rw [hH'card]
      exact hHdens
    have hH'bound : H'.card ≤ (r*k-1).choose r :=
      h1 r hr n k hk hnk hcmp H' hH'card_edge hH'no hH'cov hH'dens hH'fixed
    rw [hH'card] at hH'bound
    exact hH'bound
  · have hempty : H = ∅ := Finset.not_nonempty_iff_eq_empty.mp hHne
    rw [hempty]
    exact Nat.zero_le _

end OMA.R_Erdos1020_erdos_1020_R1_H2_R2_H1_R1
