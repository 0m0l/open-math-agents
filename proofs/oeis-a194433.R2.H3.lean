import OMAReductions.R_oeis_a194433_R2
import Mathlib

open OMA.S_oeis_a194433

namespace A194433

private def radius (p : Point) : ℤ := |p.1| + |p.2|

private def span (p q : Point) : ℤ := radius (p.1 - q.1, p.2 - q.2)

private theorem span_comm (p q : Point) : span p q = span q p := by
  simp only [span, radius, abs_sub_comm q.1 p.1, abs_sub_comm q.2 p.2]

private theorem radius_le_add_span (p q : Point) : radius p ≤ radius q + span p q := by
  have hx := abs_add_le q.1 (p.1 - q.1)
  have hy := abs_add_le q.2 (p.2 - q.2)
  rw [show q.1 + (p.1 - q.1) = p.1 by omega] at hx
  rw [show q.2 + (p.2 - q.2) = p.2 by omega] at hy
  simp only [radius, span]
  omega

-- The bound for twice the endpoint radius is one smaller for axial edges.
private def Fits (n : ℕ) (p q : Point) : Prop :=
  |p.1 - q.1| ≤ 1 ∧ |p.2 - q.2| ≤ 1 ∧ 1 ≤ span p q ∧
    2 * radius p ≤ 3 * (n : ℤ) + span p q - 2 ∧
    2 * radius q ≤ 3 * (n : ℤ) + span p q - 2

private theorem fits_swap {n : ℕ} {p q : Point} (h : Fits n p q) : Fits n q p := by
  simp only [Fits, abs_sub_comm q.1 p.1, abs_sub_comm q.2 p.2, span_comm q p] at h ⊢
  tauto

private theorem fits_mkEdge {n : ℕ} {p q : Point} (h : Fits n p q) :
    Fits n (mkEdge p q).1 (mkEdge p q).2 := by
  unfold mkEdge
  split
  · exact h
  · exact fits_swap h

private theorem fits_neighbor {n : ℕ} {S : Finset Edge} {v u : Point}
    (hS : ∀ e ∈ S, Fits n e.1 e.2) (hu : u ∈ neighbors S v) : Fits n v u := by
  unfold neighbors at hu
  obtain ⟨e, he, hu⟩ := Finset.mem_image.mp hu
  obtain ⟨he, hv⟩ := Finset.mem_filter.mp he
  have hb := hS e he
  by_cases h : e.1 = v
  · rw [if_pos h] at hu
    rwa [← h, ← hu]
  · rw [if_neg h] at hu
    rw [← hv.resolve_left h, ← hu]
    exact fits_swap hb

private theorem branch_span {x y : ℤ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hxy : 1 ≤ |x| + |y|) {d : Point} (hd : d ∈ (branchDirs (x, y)).toFinset) :
    |d.1| ≤ 1 ∧ |d.2| ≤ 1 ∧ 1 ≤ radius d ∧ radius d + (|x| + |y|) = 3 := by
  rw [List.mem_toFinset] at hd
  by_cases hx0 : x = 0
  · have hy' : |y| = 1 := by rw [hx0, abs_zero, zero_add] at hxy; omega
    simp [branchDirs, hx0] at hd
    rcases hd with rfl | rfl <;> norm_num [radius, hx0, hy']
  · have hx' : |x| = 1 := le_antisymm hx (abs_pos.mpr hx0)
    by_cases hy0 : y = 0
    · simp [branchDirs, hx0, hy0] at hd
      rcases hd with rfl | rfl <;> norm_num [radius, hy0, hx']
    · have hy' : |y| = 1 := le_antisymm hy (abs_pos.mpr hy0)
      simp [branchDirs, hx0, hy0] at hd
      rcases hd with rfl | rfl <;> norm_num [radius, hx', hy']

-- An incoming edge and either of its branches have total span 3.
private theorem fits_branch {n : ℕ} {u v d : Point} (h : Fits n v u)
    (hd : d ∈ (branchDirs (v.1 - u.1, v.2 - u.2)).toFinset) :
    Fits (n + 1) v (v.1 + d.1, v.2 + d.2) := by
  obtain ⟨hx, hy, hp, hv, _⟩ := h
  obtain ⟨hdx, hdy, hdpos, hsum⟩ := branch_span hx hy hp hd
  let w : Point := (v.1 + d.1, v.2 + d.2)
  change Fits (n + 1) v w
  have hfirst : |v.1 - w.1| = |d.1| := by rw [abs_sub_comm]; simp [w]
  have hsecond : |v.2 - w.2| = |d.2| := by rw [abs_sub_comm]; simp [w]
  have hspan : span v w = radius d := by simp only [span, radius, hfirst, hsecond]
  have hrad := radius_le_add_span w v
  rw [span_comm w v, hspan] at hrad
  change radius d + span v u = 3 at hsum
  refine ⟨by rwa [hfirst], by rwa [hsecond], ?_, ?_, ?_⟩
  · rwa [hspan]
  · rw [hspan]; omega
  · rw [hspan]; omega

private theorem fits_structureAt (n : ℕ) : ∀ e ∈ structureAt n, Fits n e.1 e.2 := by
  induction n with
  | zero => simp [structureAt]
  | succ n ih =>
    cases n with
    | zero =>
      intro e he
      simp only [structureAt, initialCross, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> apply fits_mkEdge <;> norm_num [Fits, span, radius]
    | succ n =>
      intro e he
      change e ∈ step (structureAt (n + 1)) at he
      rw [step, Finset.mem_union] at he
      rcases he with he | he
      · obtain ⟨hx, hy, hp, hv, hw⟩ := ih e he
        exact ⟨hx, hy, hp, by omega, by omega⟩
      · have heRaw : e ∈ rawCandidates (structureAt (n + 1)) :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
        obtain ⟨v, _, u, hu, _, d, hd, rfl⟩ := (OMA.R_oeis_a194433_R2.raw_mem_iff _ _).mp heRaw
        exact fits_mkEdge (fits_branch (fits_neighbor ih hu) hd)

private theorem endpoint_bounds {n : ℕ} {e : Edge} (he : e ∈ structureAt n) :
    2 * radius e.1 ≤ 3 * (n : ℤ) ∧ 2 * radius e.2 ≤ 3 * (n : ℤ) := by
  obtain ⟨hx, hy, _, h₁, h₂⟩ := fits_structureAt n e he
  have hspan : span e.1 e.2 ≤ 2 := by
    change |e.1.1 - e.2.1| + |e.1.2 - e.2.2| ≤ 2
    omega
  exact ⟨by omega, by omega⟩

private def outward (x : ℤ) : ℤ := x + if 0 ≤ x then 1 else -1

private theorem abs_outward (x : ℤ) : |outward x| = |x| + 1 := by
  by_cases hx : 0 ≤ x
  · simp [outward, hx, abs_of_nonneg hx, abs_of_nonneg (show 0 ≤ x + 1 by omega)]
  · simp [outward, hx, abs_of_neg (show x < 0 by omega),
      abs_of_neg (show x + -1 < 0 by omega)]
    omega

private theorem outward_ne (x : ℤ) : outward x ≠ x := by
  intro h
  have ha := abs_outward x
  rw [h] at ha
  omega

private def armEnd (p : Point) (vertical : Bool) : Point :=
  if vertical then (p.1, outward p.2) else (outward p.1, p.2)

private theorem radius_armEnd (p : Point) (b : Bool) :
    radius (armEnd p b) = radius p + 1 := by
  cases b <;> simp [armEnd, radius, abs_outward] <;> omega

private def arm (vb : Point × Bool) : Edge := mkEdge vb.1 (armEnd vb.1 vb.2)

private theorem mkEdge_cases (p q : Point) : mkEdge p q = (p, q) ∨ mkEdge p q = (q, p) := by
  unfold mkEdge
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

-- The outward endpoint is recovered from the edge by comparing the two radii.
private def increasingRadius (e : Edge) : Edge :=
  if radius e.1 < radius e.2 then e else (e.2, e.1)

private theorem increasingRadius_arm (p : Point) (b : Bool) :
    increasingRadius (arm (p, b)) = (p, armEnd p b) := by
  have h : radius p < radius (armEnd p b) := by rw [radius_armEnd]; omega
  unfold arm
  rcases mkEdge_cases p (armEnd p b) with hmk | hmk <;>
    simp [hmk, increasingRadius, h, not_lt_of_ge h.le]

private theorem arm_injective : Function.Injective arm := by
  rintro ⟨v, b⟩ ⟨w, c⟩ h
  have hr := congrArg increasingRadius h
  rw [increasingRadius_arm, increasingRadius_arm] at hr
  obtain ⟨rfl, ht⟩ := Prod.mk.inj hr
  cases b <;> cases c
  · rfl
  · exact (outward_ne v.1 (congrArg Prod.fst ht)).elim
  · exact (outward_ne v.1 (congrArg Prod.fst ht.symm)).elim
  · rfl

private theorem arms_eq_image (C : Finset Point) :
    C.biUnion (fun v => {mkEdge v (outward v.1, v.2), mkEdge v (v.1, outward v.2)}) =
      (C ×ˢ (Finset.univ : Finset Bool)).image arm := by
  ext e
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true,
    Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨v, hv, rfl | rfl⟩
    · exact ⟨(v, false), hv, rfl⟩
    · exact ⟨(v, true), hv, rfl⟩
  · rintro ⟨⟨v, b⟩, hv, rfl⟩
    cases b
    · exact ⟨v, hv, Or.inl rfl⟩
    · exact ⟨v, hv, Or.inr rfl⟩

end A194433

open A194433 in
theorem OMA.solution : OMA.R_oeis_a194433_R2.H3 := by
  unfold OMA.R_oeis_a194433_R2.H3
  intro k hk S P Q sg C A
  have hQ : 0 < Q := pow_pos (by norm_num) _
  have hP : P = 2 * Q := by
    change (2 : ℤ)^k = 2 * (2 : ℤ)^(k - 1)
    rw [← pow_succ', show k - 1 + 1 = k by omega]
  let X : Finset ℤ := {P, -P}
  let Y : Finset ℤ := {Q, -Q}
  have hC : C = (X ×ˢ Y) ∪ (Y ×ˢ X) := by
    ext v
    simp only [C, X, Y, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product,
      Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨And.right, ?_⟩
    intro hv
    refine ⟨?_, hv⟩
    rcases hv with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact ⟨hx.elim Or.inl (fun h => Or.inr (Or.inl h)), Or.inr (Or.inr hy)⟩
    · exact ⟨Or.inr (Or.inr hx), hy.elim Or.inl (fun h => Or.inr (Or.inl h))⟩
  have hX : X.card = 2 := Finset.card_pair (by omega)
  have hY : Y.card = 2 := Finset.card_pair (by omega)
  have hXY : Disjoint (X ×ˢ Y) (Y ×ˢ X) := by
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    have hvX := (Finset.mem_product.mp hv₁).1
    have hvY := (Finset.mem_product.mp hv₂).1
    simp only [X, Y, Finset.mem_insert, Finset.mem_singleton] at hvX hvY
    omega
  have hcard : C.card = 8 := by
    rw [hC, Finset.card_union_of_disjoint hXY, Finset.card_product, Finset.card_product, hX, hY]
  have hradius : ∀ v ∈ C, radius v = P + Q := by
    intro v hv
    have hp : |P| = P := abs_of_pos (by omega)
    have hq : |Q| = Q := abs_of_pos hQ
    rw [hC] at hv
    simp only [X, Y, Finset.mem_union, Finset.mem_product, Finset.mem_insert,
      Finset.mem_singleton] at hv
    rcases hv with ⟨hx | hx, hy | hy⟩ | ⟨hx | hx, hy | hy⟩ <;>
      simp [radius, hx, hy, hp, hq, add_comm]
  have hA : A = (C ×ˢ (Finset.univ : Finset Bool)).image arm := arms_eq_image C
  rw [hA]
  constructor
  · rw [Finset.card_image_of_injOn arm_injective.injOn, Finset.card_product, hcard,
      Finset.card_univ, Fintype.card_bool]
  · rw [Finset.disjoint_left]
    intro e he hS
    obtain ⟨⟨v, b⟩, hv, rfl⟩ := Finset.mem_image.mp he
    have hvC := (Finset.mem_product.mp hv).1
    have hbound := endpoint_bounds hS
    have hn : (↑(2 ^ k : ℕ) : ℤ) = P := by simp [P]
    have hfar : 3 * (↑(2 ^ k : ℕ) : ℤ) < 2 * radius (armEnd v b) := by
      rw [hn, radius_armEnd, hradius v hvC]
      omega
    change 2 * radius (mkEdge v (armEnd v b)).1 ≤ _ ∧
      2 * radius (mkEdge v (armEnd v b)).2 ≤ _ at hbound
    rcases mkEdge_cases v (armEnd v b) with hmk | hmk <;> rw [hmk] at hbound
    · exact (not_lt_of_ge hbound.2) hfar
    · exact (not_lt_of_ge hbound.1) hfar
