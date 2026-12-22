import OMAReductions.R_Erdos657_erdos_657_variants_higher_dim_R1
import Mathlib

/-!
# Two edge families with disjoint directions

For an isosceles-free set of n points and a given distance, each starting
point determines at most one oriented edge. Partition the edges of this
length by their displacement up to reversal. If one class contains all but
a few edges, every mixed pair touches those few exceptions. In the remaining
case the classes can be grouped into two large families sharing no direction.

H1 is this finite partition lemma. H2 asks how many lengths can support
two such families. The reduction also proves necessity of H2 and verifies
that in dimension one the mixed count vanishes.
-/

-- Credit: @William7743

/- Equal lengths and displacements of ordered Euclidean edges. -/

namespace DirectionGeometry

open scoped EuclideanGeometry Classical

theorem equal_displacement_of_dist_eq_dim_one {a b c d : ℝ^1}
    (h : dist a b = dist c d) : a - b = c - d ∨ a - b = d - c := by
  have hs := congrArg (fun r : ℝ => r ^ 2) h
  change dist a b ^ 2 = dist c d ^ 2 at hs
  simp only [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one] at hs
  change (a 0 - b 0) ^ 2 = (c 0 - d 0) ^ 2 at hs
  have hprod : ((a 0 - b 0) - (c 0 - d 0)) * ((a 0 - b 0) + (c 0 - d 0)) = 0 := by
    nlinarith only [hs]
  rcases mul_eq_zero.mp hprod with hsame | hrev
  · left
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change a 0 - b 0 = c 0 - d 0
    linarith only [hsame]
  · right
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change a 0 - b 0 = d 0 - c 0
    linarith only [hrev]

theorem distance_fiber_card_le {k : ℕ} (A : Finset (ℝ^k))
    (hfree : (A : Set (ℝ^k)).IsIsoscelesFree) (d : ℝ) :
    (A.offDiag.filter fun e => dist e.1 e.2 = d).card ≤ A.card := by
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro e he
    exact (Finset.mem_offDiag.mp (Finset.mem_filter.mp (Finset.mem_coe.mp he)).1).1
  · rintro ⟨a, b⟩ he ⟨c, z⟩ hf heq
    change a = c at heq
    subst c
    obtain ⟨he, hab⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he)
    obtain ⟨hf, haz⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hf)
    obtain ⟨ha, hb, hneab⟩ := Finset.mem_offDiag.mp he
    obtain ⟨_, hz, hneaz⟩ := Finset.mem_offDiag.mp hf
    by_contra h
    have hnebz : b ≠ z := fun h' => h (by rw [h'])
    have htri : IsIsosceles a b z :=
      Or.inr (Or.inr ((dist_comm z a).trans (haz.trans hab.symm)))
    exact hfree ha hb hz hneab hnebz hneaz htri

theorem displacement_equivalence (k : ℕ) :
    Equivalence (fun (e f : (ℝ^k) × (ℝ^k)) =>
      e.1 - e.2 = f.1 - f.2 ∨ e.1 - e.2 = f.2 - f.1) := by
  let R := fun (e f : (ℝ^k) × (ℝ^k)) =>
    e.1 - e.2 = f.1 - f.2 ∨ e.1 - e.2 = f.2 - f.1
  change Equivalence R
  have reverse (e f : (ℝ^k) × (ℝ^k)) (h : e.1 - e.2 = f.1 - f.2) :
      e.2 - e.1 = f.2 - f.1 := by
    simpa only [neg_sub] using congrArg Neg.neg h
  refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
  · intro e f h
    rcases h with h | h
    · exact Or.inl h.symm
    · exact Or.inr (reverse e f.swap h).symm
  · intro e f g h₁ h₂
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · exact Or.inl (h₁.trans h₂)
    · exact Or.inr (h₁.trans h₂)
    · exact Or.inr (h₁.trans (reverse f g h₂))
    · exact Or.inl (h₁.trans (reverse f g.swap h₂))

end DirectionGeometry

namespace DirectionLine

theorem sub_eq_or_sub_rev {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b c d z v : V}
    (ha : ∃ s : ℝ, a = z + s • v) (hb : ∃ s : ℝ, b = z + s • v)
    (hc : ∃ s : ℝ, c = z + s • v) (hd : ∃ s : ℝ, d = z + s • v)
    (he : dist a b = dist c d) : a - b = c - d ∨ a - b = d - c := by
  obtain ⟨sa, rfl⟩ := ha
  obtain ⟨sb, rfl⟩ := hb
  obtain ⟨sc, rfl⟩ := hc
  obtain ⟨sd, rfl⟩ := hd
  have hsub (s t : ℝ) : (z + s • v) - (z + t • v) = (s - t) • v := by
    rw [sub_smul]
    abel
  simp only [hsub]
  by_cases hv : v = 0
  · simp [hv]
  · simp only [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs] at he
    have he' := mul_right_cancel₀ (norm_ne_zero_iff.mpr hv) he
    have hsq := congrArg (fun t : ℝ => t ^ 2) he'
    simp only [sq_abs] at hsq
    have hmul : ((sa - sb) - (sc - sd)) * ((sa - sb) + (sc - sd)) = 0 := by
      nlinarith only [hsq]
    rcases mul_eq_zero.mp hmul with h | h
    · exact Or.inl (congrArg (fun t : ℝ => t • v) (sub_eq_zero.mp h))
    · have hrev : sa - sb = sd - sc := by linarith only [h]
      exact Or.inr (congrArg (fun t : ℝ => t • v) hrev)

end DirectionLine

namespace DirectionCount

theorem mixed_card_le {E : Type*} (F : Finset E) (same : E → E → Prop)
    [DecidableRel same] (hs : Equivalence same) (pivot : E) :
    ((F ×ˢ F).filter (fun p => ¬ same p.1 p.2)).card ≤
      2 * F.card * (F.filter (fun e => ¬ same pivot e)).card := by
  classical
  let outside := F.filter (fun e => ¬ same pivot e)
  have hsubset : (F ×ˢ F).filter (fun p => ¬ same p.1 p.2) ⊆
      (outside ×ˢ F) ∪ (F ×ˢ outside) := by
    intro p hp
    obtain ⟨hpF, hne⟩ := Finset.mem_filter.mp hp
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hpF
    by_cases hpx : same pivot p.1
    · have hpy : ¬ same pivot p.2 := fun h => hne (hs.trans (hs.symm hpx) h)
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_product.mpr
        ⟨hx, Finset.mem_filter.mpr ⟨hy, hpy⟩⟩))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hx, hpx⟩, hy⟩))
  calc
    _ ≤ ((outside ×ˢ F) ∪ (F ×ˢ outside)).card := Finset.card_le_card hsubset
    _ ≤ (outside ×ˢ F).card + (F ×ˢ outside).card := Finset.card_union_le _ _
    _ = 2 * F.card * outside.card := by rw [Finset.card_product, Finset.card_product]; ring

end DirectionCount

open Finset
namespace DirectionCount

/-- If two separated families cannot be extracted, the exceptional edges
outside a single displacement class bound the number of mixed ordered pairs. -/
theorem light_bound {E : Type*} (F : Finset E) (same : E → E → Prop)
    [DecidableRel same] (hs : Equivalence same) (n u : ℕ)
    (hcut : F.Nonempty → (∀ x ∈ F, n ≤ u * (F.filter (fun y => ¬ same x y)).card) →
      ∃ L ⊆ F, ∃ R ⊆ F, (∀ x ∈ L, ∀ y ∈ R, ¬ same x y) ∧
        n ≤ (3*u)*L.card ∧ n ≤ (3*u)*R.card)
    (hbad : ¬ ∃ L ⊆ F, ∃ R ⊆ F, (∀ x ∈ L, ∀ y ∈ R, ¬ same x y) ∧
        n ≤ (3*u)*L.card ∧ n ≤ (3*u)*R.card) :
    u * ((F ×ˢ F).filter (fun p => ¬ same p.1 p.2)).card ≤ 2*n*F.card := by
  classical
  rcases F.eq_empty_or_nonempty with h | h
  · simp [h]
  have hw : ¬ ∀ x ∈ F, n ≤ u * (F.filter (fun y => ¬ same x y)).card :=
    fun h' => hbad (hcut h h')
  push Not at hw
  obtain ⟨x, _, hx⟩ := hw
  calc
    _ ≤ u * (2*F.card*(F.filter (fun y => ¬ same x y)).card) :=
      Nat.mul_le_mul_left _ (mixed_card_le F same hs x)
    _ = 2*F.card*(u*(F.filter (fun y => ¬ same x y)).card) := by ring
    _ ≤ 2*F.card*n := Nat.mul_le_mul_left _ hx.le
    _ = _ := by ring

/-- A pair of large families immediately gives many mixed pairs of edges. -/
theorem cut_lower {E : Type*} (F : Finset E) (same : E → E → Prop)
    [DecidableRel same] (n u : ℕ)
    (h : ∃ L ⊆ F, ∃ R ⊆ F, (∀ x ∈ L, ∀ y ∈ R, ¬ same x y) ∧
        n ≤ u*L.card ∧ n ≤ u*R.card) :
    n^2 ≤ u^2 * ((F ×ˢ F).filter (fun p => ¬ same p.1 p.2)).card := by
  obtain ⟨L,hL,R,hR,hs,h₁,h₂⟩ := h
  have hsub : L ×ˢ R ⊆ (F ×ˢ F).filter (fun p => ¬ same p.1 p.2) := by
    intro p hp
    obtain ⟨hl,hr⟩ := mem_product.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hL hl,hR hr⟩, hs _ hl _ hr⟩
  have hc := card_le_card hsub
  rw [card_product] at hc
  calc
    n^2 = n*n := sq n
    _ ≤ (u*L.card)*(u*R.card) := Nat.mul_le_mul h₁ h₂
    _ = u^2*(L.card*R.card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hc

end DirectionCount

namespace DirectionThreshold

variable {ι : Type*} [DecidableEq ι]

theorem upper (D B : Finset ι) (n t : ℕ) (m E : ι → ℕ)
    (hB : B ⊆ D) (hm : ∑ d ∈ D, m d ≤ n ^ 2)
    (hlarge : ∀ d ∈ B, E d ≤ n ^ 2)
    (hsmall : ∀ d ∈ D, d ∉ B → (4 * t) * E d ≤ 2 * n * m d)
    (hcard : 2 * t * B.card ≤ n) :
    t * (∑ d ∈ D, E d) ≤ n ^ 3 := by
  have hlargeSum : (∑ d ∈ B, E d) ≤ B.card * n ^ 2 := by
    calc
      (∑ d ∈ B, E d) ≤ ∑ _d ∈ B, n ^ 2 := Finset.sum_le_sum hlarge
      _ = _ := by simp
  have hlargeBound : 2 * t * (∑ d ∈ B, E d) ≤ n ^ 3 := by
    calc
      _ ≤ 2 * t * (B.card * n ^ 2) := Nat.mul_le_mul_left _ hlargeSum
      _ = (2 * t * B.card) * n ^ 2 := by ring
      _ ≤ n * n ^ 2 := Nat.mul_le_mul_right _ hcard
      _ = _ := by ring
  have hsmallPoint : ∀ d ∈ D \ B, 2 * t * E d ≤ n * m d := by
    intro d hd
    have h := hsmall d (Finset.mem_sdiff.mp hd).1 (Finset.mem_sdiff.mp hd).2
    rw [show 4 * t * E d = 2 * (2 * t * E d) by ring,
      show 2 * n * m d = 2 * (n * m d) by ring] at h
    omega
  have hmSmall : (∑ d ∈ D \ B, m d) ≤ ∑ d ∈ D, m d :=
    Finset.sum_le_sum_of_subset Finset.sdiff_subset
  have hsmallBound : 2 * t * (∑ d ∈ D \ B, E d) ≤ n ^ 3 := by
    calc
      _ = ∑ d ∈ D \ B, 2 * t * E d := Finset.mul_sum ..
      _ ≤ ∑ d ∈ D \ B, n * m d := Finset.sum_le_sum hsmallPoint
      _ = n * (∑ d ∈ D \ B, m d) := (Finset.mul_sum ..).symm
      _ ≤ n * n ^ 2 := Nat.mul_le_mul_left _ (hmSmall.trans hm)
      _ = _ := by ring
  have hsplit : (∑ d ∈ D \ B, E d) + (∑ d ∈ B, E d) = ∑ d ∈ D, E d :=
    Finset.sum_sdiff hB
  have htotal : 2 * (t * (∑ d ∈ D, E d)) ≤ n ^ 3 + n ^ 3 := by
    rw [← hsplit]
    calc
      _ = 2 * t * (∑ d ∈ D \ B, E d) + 2 * t * (∑ d ∈ B, E d) := by ring
      _ ≤ _ := Nat.add_le_add hsmallBound hlargeBound
  omega

omit [DecidableEq ι] in theorem lower (D B : Finset ι) (n t u : ℕ) (E : ι → ℕ)
    (hB : B ⊆ D) (hlarge : ∀ d ∈ B, n ^ 2 ≤ u ^ 2 * E d)
    (hsum : t * u ^ 2 * (∑ d ∈ D, E d) ≤ n ^ 3) (hn : 0 < n) :
    t * B.card ≤ n := by
  have hlargeSum : B.card * n ^ 2 ≤ u ^ 2 * (∑ d ∈ B, E d) := by
    calc
      _ = ∑ _d ∈ B, n ^ 2 := by simp
      _ ≤ ∑ d ∈ B, u ^ 2 * E d := Finset.sum_le_sum hlarge
      _ = _ := (Finset.mul_sum ..).symm
  have hsub : (∑ d ∈ B, E d) ≤ ∑ d ∈ D, E d :=
    Finset.sum_le_sum_of_subset hB
  have hbound : (t * B.card) * n ^ 2 ≤ n * n ^ 2 := by
    calc
      _ = t * (B.card * n ^ 2) := by ring
      _ ≤ t * (u ^ 2 * (∑ d ∈ B, E d)) := Nat.mul_le_mul_left _ hlargeSum
      _ = t * u ^ 2 * (∑ d ∈ B, E d) := by ring
      _ ≤ t * u ^ 2 * (∑ d ∈ D, E d) := Nat.mul_le_mul_left _ hsub
      _ ≤ n ^ 3 := hsum
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right hbound (by positivity)

end DirectionThreshold

namespace OMA.R_Erdos657_erdos_657_variants_higher_dim_R1_H2_R1

open Finset
open scoped EuclideanGeometry Classical

/-- A finite partition into unoriented displacements has a cut into two
large families unless some displacement class covers almost all edges. -/
def H1 : Prop := ∀ (k : ℕ) (F : Finset ((ℝ^k) × (ℝ^k))) (n u : ℕ),
  let same := fun (x y : (ℝ^k) × (ℝ^k)) =>
    x.1 - x.2 = y.1 - y.2 ∨ x.1 - x.2 = y.2 - y.1
  F.Nonempty → 0 < n → (∀ x ∈ F, n ≤ u*(F.filter (fun y => ¬ same x y)).card) →
    ∃ L ⊆ F, ∃ R ⊆ F, (∀ x ∈ L, ∀ y ∈ R, ¬ same x y) ∧
      n ≤ (3*u)*L.card ∧ n ≤ (3*u)*R.card

/-- For fixed dimension and size threshold, only sublinearly many distances
support two large families of edges with disjoint unoriented displacements.
Inside a single distance fibre these displacements specify directions. -/
def H2 : Prop := ∀ k : ℕ, 2 ≤ k → ∀ u t : ℕ, ∃ N : ℕ, ∀ A : Finset (ℝ^k),
  N ≤ A.card → (A : Set (ℝ^k)).IsIsoscelesFree →
  (¬ ∃ z v : ℝ^k, ∀ a ∈ A, ∃ s : ℝ, a = z + s • v) →
  let F := fun d : ℝ => A.offDiag.filter fun e => dist e.1 e.2 = d
  let same := fun (x y : (ℝ^k) × (ℝ^k)) =>
    x.1 - x.2 = y.1 - y.2 ∨ x.1 - x.2 = y.2 - y.1
  t * ((distanceSet A).filter (fun d => ∃ L ⊆ F d, ∃ R ⊆ F d,
    (∀ x ∈ L, ∀ y ∈ R, ¬ same x y) ∧ A.card ≤ (u)*L.card ∧ A.card ≤ (u)*R.card)).card ≤ A.card

theorem energy_zero_of {k : ℕ} (A : Finset (ℝ^k))
    (h : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, dist a b = dist c d →
      a - b = c - d ∨ a - b = d - c) :
    let F := fun d : ℝ => A.offDiag.filter fun e => dist e.1 e.2 = d
    (∑ d ∈ distanceSet A, (((F d) ×ˢ (F d)).filter fun p =>
      ¬ (p.1.1 - p.1.2 = p.2.1 - p.2.2 ∨ p.1.1 - p.1.2 = p.2.2 - p.2.1)).card) = 0 := by
  intro F
  apply sum_eq_zero
  intro d _
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hf, hdiff⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_product.mp hf
  obtain ⟨ha', he⟩ := mem_filter.mp ha
  obtain ⟨hb', hf'⟩ := mem_filter.mp hb
  obtain ⟨ha₁,ha₂,_⟩ := mem_offDiag.mp ha'
  obtain ⟨hb₁,hb₂,_⟩ := mem_offDiag.mp hb'
  exact hdiff (h _ ha₁ _ ha₂ _ hb₁ _ hb₂ (he.trans hf'.symm))

theorem line_energy_zero (A : Finset (ℝ^1)) :
    let F := fun d : ℝ => A.offDiag.filter fun e => dist e.1 e.2 = d
    (∑ d ∈ distanceSet A, (((F d) ×ˢ (F d)).filter fun p =>
      ¬ (p.1.1 - p.1.2 = p.2.1 - p.2.2 ∨ p.1.1 - p.1.2 = p.2.2 - p.2.1)).card) = 0 :=
  energy_zero_of A (fun _ _ _ _ _ _ _ _ h => DirectionGeometry.equal_displacement_of_dist_eq_dim_one h)

theorem collinear_energy_zero {k : ℕ} (A : Finset (ℝ^k))
    (h : ∃ z v : ℝ^k, ∀ a ∈ A, ∃ s : ℝ, a = z + s • v) :
    let F := fun d : ℝ => A.offDiag.filter fun e => dist e.1 e.2 = d
    (∑ d ∈ distanceSet A, (((F d) ×ˢ (F d)).filter fun p =>
      ¬ (p.1.1 - p.1.2 = p.2.1 - p.2.2 ∨ p.1.1 - p.1.2 = p.2.2 - p.2.1)).card) = 0 := by
  obtain ⟨z,v,h⟩ := h
  exact energy_zero_of A (fun a ha b hb c hc d hd he =>
    DirectionLine.sub_eq_or_sub_rev (h a ha) (h b hb) (h c hc) (h d hd) he)

theorem main : H1 → H2 → OMA.R_Erdos657_erdos_657_variants_higher_dim_R1.H2 := by
  intro hcut hgeom k hk t
  by_cases hk1 : k = 1
  · subst k
    refine ⟨0, fun A _ _ => ?_⟩
    dsimp only
    rw [line_energy_zero A, Nat.mul_zero]
    exact Nat.zero_le _
  have hk2 : 2 ≤ k := by omega
  obtain ⟨N,hN⟩ := hgeom k hk2 (3*(4*t)) (2*t)
  refine ⟨max 1 N, fun A hn hfree => ?_⟩
  by_cases hline : ∃ z v : ℝ^k, ∀ a ∈ A, ∃ s : ℝ, a = z + s • v
  · dsimp only
    rw [collinear_energy_zero A hline, Nat.mul_zero]
    exact Nat.zero_le _
  let F := fun d : ℝ => A.offDiag.filter fun e => dist e.1 e.2 = d
  let same := fun (x y : (ℝ^k) × (ℝ^k)) =>
    x.1 - x.2 = y.1 - y.2 ∨ x.1 - x.2 = y.2 - y.1
  let E := fun d : ℝ => (((F d) ×ˢ (F d)).filter (fun p => ¬ same p.1 p.2)).card
  let B := (distanceSet A).filter (fun d => ∃ L ⊆ F d, ∃ R ⊆ F d,
    (∀ x ∈ L, ∀ y ∈ R, ¬ same x y) ∧ A.card ≤ (3*(4*t))*L.card ∧ A.card ≤ (3*(4*t))*R.card)
  have hnpos : 0 < A.card := (le_max_left 1 N).trans hn
  have hcard : (2*t)*B.card ≤ A.card := hN A ((le_max_right ..).trans hn) hfree hline
  change t * (∑ d ∈ distanceSet A, E d) ≤ A.card^3
  apply DirectionThreshold.upper (distanceSet A) B A.card t (fun d => (F d).card) E
    (filter_subset ..) ?_ ?_ ?_ hcard
  · have hs : A.offDiag.card = ∑ d ∈ distanceSet A, (F d).card :=
      card_eq_sum_card_image (fun e : (ℝ^k) × (ℝ^k) => dist e.1 e.2) A.offDiag
    rw [← hs, offDiag_card, pow_two]
    exact Nat.sub_le _ _
  · intro d _
    have h := DirectionGeometry.distance_fiber_card_le A hfree d
    calc
      E d ≤ ((F d) ×ˢ (F d)).card := card_le_card (filter_subset ..)
      _ ≤ _ := by rw [card_product, pow_two]; exact Nat.mul_le_mul h h
  · intro d hd hnot
    apply DirectionCount.light_bound (F d) same (DirectionGeometry.displacement_equivalence k)
    · intro hF hspread
      exact hcut k (F d) A.card (4*t) hF hnpos hspread
    · exact fun hw => hnot (mem_filter.mpr ⟨hd, hw⟩)

/-- Conversely, the original energy estimate controls each exceptional
distance by counting the entire product of its two witnessing families. -/
theorem sparse_of_energy (h : OMA.R_Erdos657_erdos_657_variants_higher_dim_R1.H2) : H2 := by
  intro k hk u t
  obtain ⟨N,hN⟩ := h k (by omega) (t*u^2)
  refine ⟨max 1 N, fun A hn hfree _ => ?_⟩
  let F := fun d : ℝ => A.offDiag.filter fun e => dist e.1 e.2 = d
  let same := fun (x y : (ℝ^k) × (ℝ^k)) =>
    x.1 - x.2 = y.1 - y.2 ∨ x.1 - x.2 = y.2 - y.1
  let E := fun d : ℝ => (((F d) ×ˢ (F d)).filter (fun p => ¬ same p.1 p.2)).card
  let B := (distanceSet A).filter (fun d => ∃ L ⊆ F d, ∃ R ⊆ F d,
    (∀ x ∈ L, ∀ y ∈ R, ¬ same x y) ∧ A.card ≤ (u)*L.card ∧ A.card ≤ (u)*R.card)
  change t*B.card ≤ A.card
  apply DirectionThreshold.lower (distanceSet A) B A.card t u E (filter_subset ..)
  · intro d hd
    exact DirectionCount.cut_lower (F d) same A.card u (mem_filter.mp hd).2
  · exact hN A ((le_max_right ..).trans hn) hfree
  · exact (le_max_left 1 N).trans hn

end OMA.R_Erdos657_erdos_657_variants_higher_dim_R1_H2_R1
