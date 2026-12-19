import OMAReductions.R_mo_316709_R2
import Mathlib

/-!
# Descent to jointly generating families of disjoint cosets
Credit: @qixingyiguan

A common proper overgroup of index d either supplies the gcd bound
directly or contains, after translation, a subfamily of size at least
k/d. Its relative indices have a strictly smaller uniform upper bound.
The fibre selection step H1 is proved below. H2 remains open.
-/

namespace OMA.R_mo_316709_R2_H2_R1

open scoped Pointwise

/-- Compress into a single coset of a common overgroup, retaining the index scale. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] (K : Subgroup G) (k : ℕ),
    0 < K.index → K.index < k →
    ∀ (H : Fin k → Subgroup G) (a : Fin k → G),
    Pairwise (fun i j => Disjoint (a i • (H i : Set G)) (a j • (H j : Set G))) →
    ∃ (m : ℕ) (f : Fin m ↪o Fin k) (b : Fin m → K),
      1 < m ∧ k ≤ m * K.index ∧
      Pairwise (fun i j => Disjoint
        (b i • ((H (f i)).subgroupOf K : Set K))
        (b j • ((H (f j)).subgroupOf K : Set K)))

/-- Only the case of subgroups generating the ambient group is needed.
The two-coset case is included since compression can leave just two cosets. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] (k : ℕ), 1 < k →
    ∀ (H : Fin k → Subgroup G) (a : Fin k → G),
    (∀ i, (H i).index ≠ 0) → (⨆ i, H i) = ⊤ →
    Pairwise (fun i j => Disjoint (a i • (H i : Set G)) (a j • (H j : Set G))) →
    ∃ i j : Fin k, i < j ∧ k ≤ Nat.gcd (H i).index (H j).index

theorem compress : H1 := by
  classical
  intro G _ K k hd hdk H a hdis
  let _ : K.FiniteIndex := ⟨hd.ne'⟩
  let _ : Fintype (G ⧸ K) := Fintype.ofFinite _
  let q : Fin k → G ⧸ K := fun i => (a i : G ⧸ K)
  have hcard : Fintype.card (G ⧸ K) = K.index := by
    rw [K.index_eq_card, Nat.card_eq_fintype_card]
  have hb : Fintype.card (G ⧸ K) * ((k-1) / K.index) < Fintype.card (Fin k) := by
    rw [hcard, Fintype.card_fin]
    exact lt_of_le_of_lt (Nat.mul_div_le _ _) (by omega)
  obtain ⟨y, hy⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card q hb
  let s := Finset.univ.filter (fun i => q i = y)
  change (k-1) / K.index < s.card at hy
  have hsize : k ≤ s.card * K.index := by
    have := (Nat.div_lt_iff_lt_mul hd).mp hy
    omega
  have htwo : 1 < s.card := by
    by_contra! h
    have := Nat.mul_le_mul_right K.index h
    omega
  let f : Fin s.card ↪o Fin k := s.orderEmbOfFin rfl
  have hq (i : Fin s.card) : q (f i) = y :=
    (Finset.mem_filter.mp (s.orderEmbOfFin_mem rfl i)).2
  let c : G := y.out
  have hm (i : Fin s.card) : c⁻¹ * a (f i) ∈ K :=
    QuotientGroup.eq.mp (y.out_eq'.trans (hq i).symm)
  let b : Fin s.card → K := fun i => ⟨_, hm i⟩
  refine ⟨s.card, f, b, htwo, hsize, ?_⟩
  intro i j hij
  rw [Set.disjoint_left]
  intro x hxi hxj
  have liftMem (l : Fin s.card) (hl : x ∈ b l • ((H (f l)).subgroupOf K : Set K)) :
      c * (x : G) ∈ a (f l) • (H (f l) : Set G) := by
    rw [mem_leftCoset_iff] at hl ⊢
    change (c⁻¹ * a (f l))⁻¹ * (x : G) ∈ H (f l) at hl
    rw [SetLike.mem_coe]
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using hl
  exact Set.disjoint_left.mp (hdis (f.injective.ne hij)) (liftMem i hxi) (liftMem j hxj)

theorem descend (h1 : H1) (h2 : H2) (n : ℕ) (G : Type) [Group G] (k : ℕ)
    (hk : 1 < k) (H : Fin k → Subgroup G) (a : Fin k → G)
    (hpos : ∀ i, (H i).index ≠ 0) (bound : ∀ i, (H i).index ≤ n)
    (dis : Pairwise (fun i j => Disjoint (a i • (H i : Set G)) (a j • (H j : Set G)))) :
    ∃ i j : Fin k, i < j ∧ k ≤ Nat.gcd (H i).index (H j).index := by
  induction n generalizing G k with
  | zero =>
    exact False.elim (hpos ⟨0, by omega⟩ (Nat.eq_zero_of_le_zero (bound _)))
  | succ n ih =>
    let K := ⨆ i, H i
    have incl (i) : H i ≤ K := le_iSup H i
    by_cases full : K = ⊤
    · exact h2 G k hk H a hpos full dis
    have dvd (i) : K.index ∣ (H i).index := Subgroup.index_dvd_of_le (incl i)
    have hd : 0 < K.index := Nat.pos_of_dvd_of_pos (dvd ⟨0, by omega⟩)
      (Nat.pos_of_ne_zero (hpos _))
    have hd1 : K.index ≠ 1 := fun e => full (Subgroup.index_eq_one.mp e)
    by_cases big : k ≤ K.index
    · exact ⟨⟨0, by omega⟩, ⟨1, hk⟩, by exact Nat.zero_lt_one,
        big.trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero (hpos _)))
          (Nat.dvd_gcd (dvd _) (dvd _)))⟩
    obtain ⟨m, f, b, hm, size, db⟩ := h1 G K k hd (by omega) H a dis
    let L := fun i => (H (f i)).subgroupOf K
    have scale (i) : (L i).index * K.index = (H (f i)).index :=
      Subgroup.relIndex_mul_index (incl (f i))
    have pos (i) : (L i).index ≠ 0 := by
      intro h
      exact hpos (f i) (by rw [← scale, h, zero_mul])
    have small (i) : (L i).index ≤ n := by
      have h := bound (f i)
      rw [← scale] at h
      have h' := Nat.mul_le_mul_left (L i).index (show 2 ≤ K.index by omega)
      have := pos i
      omega
    obtain ⟨i, j, hij, hg⟩ := ih K m hm L b pos small db
    refine ⟨f i, f j, f.strictMono hij, ?_⟩
    rw [← scale, ← scale, Nat.gcd_mul_right]
    exact size.trans (Nat.mul_le_mul_right _ hg)

theorem main : H1 → H2 → OMA.R_mo_316709_R2.H2 := by
  intro h1 h2 G _ k hk H a hp hd
  exact descend h1 h2 (Finset.univ.sup fun i => (H i).index) G k (by omega) H a hp
    (fun i => Finset.le_sup (f := fun j => (H j).index) (Finset.mem_univ i)) hd

end OMA.R_mo_316709_R2_H2_R1
