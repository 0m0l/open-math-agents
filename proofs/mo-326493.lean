import OMAStatements.S_mo_326493
open OMA.S_mo_326493 Finset
noncomputable section

private def startAt (R i : ℕ) (x : ℤ) : ℤ := x - (x - (i : ℤ)) % (R : ℤ)

private lemma startAt_bounds {R : ℕ} (h : 0 < R) (i : ℕ) (x : ℤ) :
    startAt R i x ≤ x ∧ x < startAt R i x + R := by
  have hr : 0 < (R : ℤ) := by omega
  have h₁ := Int.emod_nonneg (x - (i : ℤ)) (ne_of_gt hr)
  have h₂ := Int.emod_lt_of_pos (x - (i : ℤ)) hr
  unfold startAt
  omega

private lemma startAt_mod (R i : ℕ) (x : ℤ) :
    startAt R i x ≡ (i : ℤ) [ZMOD (R : ℤ)] := by
  have h := (Int.ModEq.refl x).sub (Int.mod_modEq (x - (i : ℤ)) (R : ℤ))
  rw [sub_sub_cancel] at h
  exact h

private lemma startAt_eq {R i : ℕ} {x y : ℤ}
    (h₁ : startAt R i x ≤ y) (h₂ : y < startAt R i x + R) :
    startAt R i y = startAt R i x := by
  have h := ((Int.ModEq.refl y).sub (startAt_mod R i x)).eq
  rw [Int.emod_eq_of_lt (by omega : 0 ≤ y - startAt R i x)
    (by omega : y - startAt R i x < (R : ℤ))] at h
  change y - (y - (i : ℤ)) % (R : ℤ) = startAt R i x
  rw [← h, sub_sub_cancel]

private lemma startAt_cover {R i : ℕ} (hi : i < R) (a b : ℤ)
    (h : i ∉ (Finset.Ioc a b).image (fun z : ℤ => (z % (R : ℤ)).toNat)) :
    b < startAt R i a + R := by
  have ha := startAt_bounds (by omega : 0 < R) i a
  by_contra! hb
  apply h
  refine Finset.mem_image.mpr ⟨startAt R i a + R, Finset.mem_Ioc.mpr ⟨ha.2, hb⟩, ?_⟩
  rw [Int.add_emod, Int.emod_self, add_zero, Int.emod_emod, (startAt_mod R i a).eq,
    Int.emod_eq_of_lt (by omega : 0 ≤ (i : ℤ)) (by omega : (i : ℤ) < R),
    Int.toNat_natCast]

def block (r j : ℕ) (x : BasePt) : BasePt :=
  let a := startAt r j x.2
  (x.1.filter (fun z => z < a ∨ a + r ≤ z), a)

theorem block_near {r j : ℕ} (hr : 0 < r) {x y : BasePt}
    (h : block r j x = block r j y) : Near x y r := by
  simp only [block, Prod.mk.injEq] at h
  obtain ⟨hf, he⟩ := h
  have hx := startAt_bounds hr j x.2
  have hy := startAt_bounds hr j y.2
  refine ⟨abs_le.mpr (by omega), ?_⟩
  intro z
  by_cases hz : |x.2 - z| ≤ (r : ℤ)
  · exact Or.inr hz
  left
  rw [abs_le] at hz
  have hzx : z < startAt r j x.2 ∨ startAt r j x.2 + r ≤ z := by omega
  have hzy : z < startAt r j y.2 ∨ startAt r j y.2 + r ≤ z := by omega
  have hmem := Finset.ext_iff.mp hf z
  simpa only [Finset.mem_filter, hzx, hzy, and_true] using hmem

theorem block_sep {r n : ℕ} (hr : 0 < r) {x y : BasePt} (h : Near x y n) :
    ((Finset.range r).filter (fun j => block r j x ≠ block r j y)).card ≤ 2*n := by
  let a : ℤ := x.2 - n
  let b : ℤ := x.2 + n
  let bad := (Finset.Ioc a b).image (fun z : ℤ => (z % (r : ℤ)).toNat)
  refine le_trans (b := bad.card) (Finset.card_le_card ?_) ?_
  · intro j hj
    obtain ⟨hj, hne⟩ := Finset.mem_filter.mp hj
    by_contra hc
    apply hne
    have h₁ := (startAt_bounds hr j a).1
    have h₂ := startAt_cover (Finset.mem_range.mp hj) a b hc
    have hxy := abs_le.mp h.1
    dsimp [a, b] at h₁ h₂
    have hx : startAt r j x.2 = startAt r j a :=
      startAt_eq (by unfold a; omega) (by unfold a; omega)
    have hy : startAt r j y.2 = startAt r j a :=
      startAt_eq (by unfold a; omega) (by unfold a; omega)
    simp only [block, hx, hy, Prod.mk.injEq, and_true]
    ext z
    simp only [Finset.mem_filter]
    rcases h.2 z with hz | hz
    · rw [hz]
    · rw [abs_le] at hz
      have hz' : ¬ (z < startAt r j a ∨ startAt r j a + r ≤ z) := by
        unfold a
        omega
      simp [hz']
  · exact Finset.card_image_le.trans (by rw [Int.card_Ioc]; unfold a b; omega)

theorem near_exists (x y : BasePt) : ∃ n, Near x y n := by
  let f := fun z : ℤ => (x.2 - z).natAbs
  let s := insert y.2 (x.1 ∪ y.1)
  have h : ∀ z ∈ s, |x.2 - z| ≤ ((s.sup f : ℕ) : ℤ) := by
    intro z hz
    have hm := Finset.le_sup (f := f) hz
    dsimp [f] at hm ⊢
    rw [abs_le]
    omega
  refine ⟨s.sup f, h y.2 (by simp [s]), ?_⟩
  intro z
  by_cases hz : z ∈ s
  · exact Or.inr (h z hz)
  · simp only [s, Finset.mem_insert, Finset.mem_union, not_or] at hz
    exact Or.inl (iff_of_false hz.2.1 hz.2.2)

theorem cover_exists {s : Finset BasePt} (hs : s.Nonempty) : ∃ n, Covers s n := by
  obtain ⟨x, hx⟩ := hs
  suffices ∀ t : Finset BasePt, ∃ n, Covers (insert x t) n by
    simpa [Finset.insert_eq_of_mem hx] using this s
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨0, {x}, by simp, TreeCost.root x⟩
  | @insert y t _ ih =>
    obtain ⟨m, V, hv, hc⟩ := ih
    obtain ⟨n, hn⟩ := near_exists x y
    rw [Finset.insert_comm]
    exact ⟨m+n+1, insert y V, Finset.insert_subset_insert _ hv,
      TreeCost.add hc (hv (Finset.mem_insert_self _ _)) hn⟩

noncomputable def num (s : Finset BasePt) (k : ℕ) : ℕ :=
  sInf {m | ∃ j < 2^k, (s.image (block (2^k) j)).card = m}

theorem num_le (s : Finset BasePt) (k j : ℕ) (hj : j < 2^k) :
    num s k ≤ (s.image (block (2^k) j)).card :=
  Nat.sInf_le ⟨j, hj, rfl⟩

-- Every finite set lies in one block for some scale and shift.
private lemma oneBlock {s : Finset BasePt} (hs : s.Nonempty) :
    ∃ K : ℕ, num s K ≤ 1 := by
  obtain ⟨x, _⟩ := hs
  choose n hn using (fun y => near_exists x y)
  let K := ∑ y ∈ s, 2 * n y
  let r := 2^K
  have hr : 0 < r := by unfold r; positivity
  let bad := fun y => (Finset.range r).filter (fun j => block r j x ≠ block r j y)
  have hbad : (s.biUnion bad).card < (Finset.range r).card := by
    rw [Finset.card_range]
    exact lt_of_le_of_lt (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum (fun y _ => block_sep hr (hn y)))) K.lt_two_pow_self
  obtain ⟨j, hj, hj'⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad
  refine ⟨K, (num_le s K j (Finset.mem_range.mp hj)).trans ?_⟩
  have eq : ∀ y ∈ s, block r j x = block r j y := by
    intro y hy
    by_contra h
    exact hj' (Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_filter.mpr ⟨hj, h⟩⟩)
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hb
  exact (eq y hy).symm.trans (eq z hz)

private lemma chooseLayer {s : Finset BasePt} (hs : s.Nonempty) (k : ℕ) :
    ∃ U : Finset BasePt, U.Nonempty ∧ U ⊆ s ∧ U.card = num s k ∧
      ∀ y ∈ s, ∃ x ∈ U, Near x y (2^k) := by
  have hr : 0 < (2:ℕ)^k := by positivity
  have hmin : ∃ j < 2^k, (s.image (block (2^k) j)).card = num s k := by
    unfold num
    exact Nat.sInf_mem (s := {m | ∃ j < 2^k, (s.image (block (2^k) j)).card = m})
      ⟨_, 0, hr, rfl⟩
  obtain ⟨j, _, hm⟩ := hmin
  let b := block (2^k) j
  obtain ⟨U, hU, hi, he⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn
    (f := b) (↑s) (s.image b) (by rw [Finset.coe_image]; exact Set.Subset.rfl)
  have hrep : ∀ y ∈ s, ∃ x ∈ U, Near x y (2^k) := by
    intro y hy
    have hmem : b y ∈ U.image b := he.symm ▸ Finset.mem_image_of_mem b hy
    obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp hmem
    exact ⟨x, hx, block_near hr heq⟩
  obtain ⟨y, hy⟩ := hs
  obtain ⟨x, hx, _⟩ := hrep y hy
  exact ⟨U, ⟨x, hx⟩, Finset.coe_subset.mp hU,
    (Finset.card_image_of_injOn hi).symm.trans ((congrArg Finset.card he).trans hm), hrep⟩

-- A whole layer of representatives attaches to the next layer at bounded cost.
private lemma attachLayer (U T : Finset BasePt) (m r : ℕ)
    (hu : Covers U m) (ht : ∀ y ∈ T, ∃ x ∈ U, Near x y r) :
    Covers (T ∪ U) (m + T.card * (r + 1)) := by
  induction T using Finset.induction_on with
  | empty => simpa using hu
  | @insert y T hy ih =>
    obtain ⟨x, hx, hn⟩ := ht y (Finset.mem_insert_self _ _)
    obtain ⟨V, hv, hc⟩ := ih (fun z hz => ht z (Finset.mem_insert_of_mem hz))
    refine ⟨insert y V, ?_, ?_⟩
    · rw [Finset.insert_union]
      exact Finset.insert_subset_insert _ hv
    · have hcost : m + (insert y T).card * (r+1) = m + T.card * (r+1) + r + 1 := by
        rw [Finset.card_insert_of_notMem hy]
        ring
      rw [hcost]
      exact TreeCost.add hc (hv (Finset.mem_union_right _ hx)) hn

private lemma smallCost {T : Finset BasePt} (ht : T.Nonempty) (ht' : T.card ≤ 1) :
    cost T = 0 := by
  obtain ⟨x, he⟩ := Finset.card_eq_one.mp (le_antisymm ht' (Finset.card_pos.mpr ht))
  subst T
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le (s := {n | Covers {x} n})
    ⟨{x}, Finset.Subset.refl _, TreeCost.root x⟩)

/- 逐层选取使占用块数最少的平移，将每一层的代表点接到下一层。同一尺度的平移无需与其他尺度相容。 -/
theorem tree_bound {s : Finset BasePt} (hs : s.Nonempty) :
    ∃ K : ℕ, cost s ≤ 2*(s.card-1) +
      ∑ k ∈ Finset.range K, 12 * 2^k * (num s k - 1) := by
  choose U hu hsub hcard hnear using chooseLayer hs
  have hc (k) : Covers (U k) (cost (U k)) :=
    Nat.sInf_mem (s := {n | Covers (U k) n}) (cover_exists (hu k))
  have hfirst : cost s ≤ 2*(s.card-1) + cost (U 0) := by
    have ht := attachLayer (U 0) (s \ U 0) _ _ (hc 0)
      (fun y hy => hnear 0 y (Finset.mem_sdiff.mp hy).1)
    rw [Finset.sdiff_union_of_subset (hsub 0), Finset.card_sdiff_of_subset (hsub 0)] at ht
    have hp := Finset.card_pos.mpr (hu 0)
    apply le_trans (Nat.sInf_le (s := {n | Covers s n}) ht)
    simp only [pow_zero]
    omega
  have hstep (k : ℕ) :
      cost (U k) ≤ 12 * 2^k * (num s k - 1) + cost (U (k+1)) := by
    by_cases h : (U k).card ≤ 1
    · rw [smallCost (hu k) h]
      exact Nat.zero_le _
    obtain ⟨V, hv, hV⟩ := attachLayer (U (k+1)) (U k) _ _ (hc (k+1))
      (fun y hy => hnear (k+1) y (hsub k hy))
    have ht : Covers (U k) (cost (U (k+1)) + (U k).card * (2^(k+1)+1)) :=
      ⟨V, fun y hy => hv (Finset.mem_union_left _ hy), hV⟩
    apply le_trans (Nat.sInf_le (s := {n | Covers (U k) n}) ht)
    rw [Nat.add_comm (cost (U (k+1)))]
    apply Nat.add_le_add_right
    have hp : 0 < (2:ℕ)^k := by positivity
    calc
      _ ≤ (2 * (num s k - 1)) * (6 * 2^k) := by
        apply Nat.mul_le_mul
        · rw [← hcard]; omega
        · rw [pow_succ]; omega
      _ = _ := by ring
  have hsum (N : ℕ) : cost (U 0) ≤
      (∑ k ∈ Finset.range N, 12 * 2^k * (num s k - 1)) + cost (U N) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Nat.add_assoc]
      exact ih.trans (Nat.add_le_add_left (hstep N) _)
  obtain ⟨K, hk⟩ := oneBlock hs
  have hlast := hsum K
  rw [smallCost (hu K) (by rw [hcard]; exact hk), Nat.add_zero] at hlast
  exact ⟨K, hfirst.trans (Nat.add_le_add_left hlast _)⟩

namespace UpperCube
open scoped symmDiff
open Finset Filter

variable {B : Type} [DecidableEq B]

private lemma translate (T S : Finset B) (h : S ⊆ T) (g : Finset B → ℝ) :
    ∑ x ∈ T.powerset, g (x ∆ S) = ∑ x ∈ T.powerset, g x := by
  have hs : ∀ x ∈ T.powerset, x ∆ S ∈ T.powerset := fun x hx =>
    mem_powerset.mpr (symmDiff_subset_union.trans (union_subset (mem_powerset.mp hx) h))
  exact sum_bij' (fun x _ => x ∆ S) (fun x _ => x ∆ S) hs hs
    (fun _ _ => by simp) (fun _ _ => by simp) (fun _ _ => rfl)

/-- A cube estimate from the quadrilateral inequality, averaging over translations. -/
private lemma cube (T : Finset B) (d : Finset B → Finset B → ℝ)
    (diag : ∀ x, d x x = 0)
    (quad : ∀ x y z w, d x w + d y z ≤ d x y + d z w + d x z + d y w)
    (L U : ℝ) (hL : ∀ x, L ≤ d x (x ∆ T))
    (hU : ∀ x, ∀ a ∈ T, d x (x ∆ {a}) ≤ U) :
    L ≤ T.card * U := by
  let e := fun S x : Finset B => d x (x ∆ S)
  let E := fun S => ∑ x ∈ T.powerset, e S x
  have add : ∀ S ⊆ T, ∀ R ⊆ T, E (S ∆ R) ≤ E S + E R := by
    intro S hs R hr
    have aux : ∀ x, e (S ∆ R) x + e (S ∆ R) (x ∆ S) ≤
        e S x + e S (x ∆ R) + e R x + e R (x ∆ S) := by
      intro x
      dsimp [e]
      rw [symmDiff_assoc x S (S ∆ R), symmDiff_symmDiff_cancel_left,
        symmDiff_right_comm x R S, symmDiff_assoc x S R]
      exact quad _ _ _ _
    have h := sum_le_sum (s := T.powerset) (fun x _ => aux x)
    simp only [sum_add_distrib] at h
    rw [translate T S hs (e (S ∆ R)), translate T R hr (e S), translate T S hs (e R)] at h
    dsimp [E]
    linarith only [h]
  have bound (S : Finset B) (hs : S ⊆ T) :
      E S ≤ T.powerset.card * ((S.card : ℝ) * U) := by
    induction S using Finset.induction_on with
    | empty =>
      have he (x : Finset B) : x ∆ ∅ = x := by ext; simp [mem_symmDiff]
      simp [E, e, he, diag]
    | @insert a S ha ih =>
      obtain ⟨hat, hst⟩ := insert_subset_iff.mp hs
      have hb : E {a} ≤ T.powerset.card * U := by
        have hu := sum_le_sum (s := T.powerset) (fun x _ => hU x a hat)
        simpa only [sum_const, nsmul_eq_mul] using hu
      have hadd := add {a} (singleton_subset_iff.mpr hat) S hst
      rw [symmDiff_eq_union (disjoint_singleton_left.mpr ha), singleton_union] at hadd
      rw [card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
      linarith only [ih hst, hb, hadd]
  have lo : T.powerset.card * L ≤ E T := by
    simpa only [sum_const, nsmul_eq_mul] using
      (sum_le_sum (s := T.powerset) (fun x _ => hL x))
  have hp : (0 : ℝ) < T.powerset.card := by rw [card_powerset]; positivity
  exact le_of_mul_le_mul_left (lo.trans (bound T (by exact Subset.rfl))) hp

private lemma four {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y z w : H) :
    ‖x - w‖ ^ 2 + ‖y - z‖ ^ 2 ≤
      ‖x - y‖ ^ 2 + ‖z - w‖ ^ 2 + ‖x - z‖ ^ 2 + ‖y - w‖ ^ 2 := by
  have h := sq_nonneg ‖(x - y) - (z - w)‖
  simp only [norm_sub_sq_real, inner_sub_left, inner_sub_right] at h ⊢
  linarith only [h]

private def origin : BasePt := (∅, 0)
private def vtx (x : Finset BasePt) : Lamp := (x, origin)

private lemma vtx_dist (x S : Finset BasePt) :
    D (vtx x) (vtx (x ∆ S)) = cost (insert origin (insert origin S)) + S.card := by
  change cost (insert origin (insert origin (x ∆ (x ∆ S)))) + (x ∆ (x ∆ S)).card = _
  rw [symmDiff_symmDiff_cancel_left]

private lemma small_edge (x : Finset BasePt) (p : BasePt) (n : ℕ) (hp : Near origin p n) :
    D (vtx x) (vtx (x ∆ {p})) ≤ n+2 := by
  rw [vtx_dist, card_singleton]
  have h : Covers (insert origin (insert origin {p})) (0+n+1) := by
    refine ⟨insert p {origin}, ?_, TreeCost.add (TreeCost.root origin) (by simp) hp⟩
    intro y hy
    simp only [mem_insert, mem_singleton] at hy ⊢
    tauto
  have hc : cost (insert origin (insert origin {p})) ≤ 0+n+1 := Nat.sInf_le h
  omega

private lemma lots (n : ℕ) :
    ∃ T : Finset BasePt, T.card = 2 ^ n ∧ ∀ p ∈ T, Near origin p n := by
  let A := Ico (0 : ℤ) n
  let i : Finset ℤ → BasePt := fun s => (s, 0)
  refine ⟨A.powerset.image i, ?_, ?_⟩
  · rw [card_image_of_injective _ (show Function.Injective i from fun _ _ h => congrArg Prod.fst h)]
    simp [A, Int.card_Ico]
  · intro p hp
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hp
    refine ⟨by simp [i, origin], ?_⟩
    intro j
    by_cases hj : j ∈ s
    · have hj' := mem_Ico.mp (mem_powerset.mp hs hj)
      right
      change |(0 : ℤ) - j| ≤ (n : ℤ)
      rw [zero_sub, abs_neg, abs_of_nonneg hj'.1]
      exact hj'.2.le
    · left
      simp [i, origin, hj]

private lemma scale_bound {a C : ℝ} (ha : 0 < a) (hc : 0 < C)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (f : Lamp → H)
    (hf : ∀ x y : Lamp, (D x y : ℝ) ^ a ≤ C * ‖f x - f y‖ ∧
      ‖f x - f y‖ ≤ C * (D x y : ℝ)) (n : ℕ) :
    (((2 : ℝ)^n)^a)^2 ≤ (2 : ℝ)^n * (C * (C * (n + 2 : ℝ)))^2 := by
  obtain ⟨T, hT, hp⟩ := lots n
  have ht : (T.card : ℝ) = 2^n := by exact_mod_cast hT
  rw [← ht]
  let d := fun x y => (C * ‖f (vtx x) - f (vtx y)‖)^2
  refine cube T d (by intro x; simp [d]) ?_ _ _ ?_ ?_
  · intro x y z w
    dsimp [d]
    simp only [mul_pow]
    simpa only [mul_add] using mul_le_mul_of_nonneg_left
      (four (f (vtx x)) (f (vtx y)) (f (vtx z)) (f (vtx w))) (sq_nonneg C)
  · intro x
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    refine le_trans ?_ (hf _ _).1
    refine Real.rpow_le_rpow (by positivity) ?_ ha.le
    rw [vtx_dist]
    exact_mod_cast Nat.le_add_left _ _
  · intro x p h
    dsimp [d]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    refine le_trans (hf _ _).2 ?_
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    exact_mod_cast small_edge x p n (hp p h)

end UpperCube

open Filter in
theorem upper {a : ℝ} (ha : 0 < a) (hg : Good a) : a ≤ 1/2 := by
  obtain ⟨H, g, i, c, f, C, hc, hf⟩ := hg
  by_contra! h
  let r := (2 : ℝ) ^ (a * 2 - 1)
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) (by linarith)
  let K := (C * (C * 3))^2
  have hk : 0 < K := by unfold K; positivity
  obtain ⟨n, hn, hn'⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    ((tendsto_pow_const_div_const_pow_of_one_lt 2 hr).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1/K by positivity)))).exists
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hb := UpperCube.scale_bound ha hc f hf n
  have he : r ^ n = (((2 : ℝ)^n)^a)^2 / (2 : ℝ)^n := by
    unfold r
    rw [← Real.rpow_mul_natCast (by norm_num), mul_comm (a * 2 - 1),
      Real.rpow_natCast_mul (by norm_num), Real.rpow_sub_one (by positivity)]
    simpa only [Nat.cast_ofNat] using congrArg (fun x : ℝ => x / 2^n)
      (Real.rpow_mul_natCast (show (0 : ℝ) ≤ 2^n by positivity) a 2)
  have hrn : r^n ≤ K * (n : ℝ)^2 := by
    rw [he, div_le_iff₀ (by positivity), mul_comm _ ((2 : ℝ)^n)]
    refine hb.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    unfold K
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [mul_assoc C (C * 3), mul_assoc C 3]
    gcongr
    linarith
  change (n : ℝ)^2 / r^n < 1/K at hn'
  rw [div_lt_div_iff₀ (pow_pos (by linarith : 0 < r) _) hk, one_mul, mul_comm] at hn'
  exact (not_lt_of_ge hrn) hn'

section
open scoped lp ENNReal

/-- Taking differences from one common origin allows infinite coordinate families. -/
private theorem directSumDist {I V : Type} [NormedAddCommGroup V] (g : I → Lamp → V)
    (d : Lamp → Lamp → ℝ)
    (hs : ∀ x y, HasSum (fun i => ‖g i x - g i y‖ ^ 2) (d x y)) :
    ∃ f : Lamp → ℓ²(I, V), ∀ x y, ‖f x - f y‖ ^ 2 = d x y := by
  let o : Lamp := (∅, ∅, 0)
  have hm (x : Lamp) : Memℓp (fun i => g i x - g i o) 2 := by
    apply memℓp_gen
    norm_cast
    exact (hs x o).summable
  let f : Lamp → ℓ²(I, V) := fun x => ⟨fun i => g i x - g i o, hm x⟩
  refine ⟨f, fun x y => ?_⟩
  calc
    ‖f x - f y‖ ^ 2 = ‖f x - f y‖ ^ (2 : ℝ≥0∞).toReal := by norm_cast
    _ = ∑' i, ‖(f x - f y) i‖ ^ (2 : ℝ≥0∞).toReal :=
      lp.norm_rpow_eq_tsum (by norm_num) _
    _ = ∑' i, ‖(f x - f y) i‖ ^ (2 : ℕ) := by norm_cast
    _ = ∑' i, ‖g i x - g i y‖ ^ 2 := by
      apply tsum_congr
      intro i
      change ‖g i x - g i o - (g i y - g i o)‖ ^ 2 = _
      rw [sub_sub_sub_cancel_right]
    _ = d x y := (hs x y).tsum_eq

set_option maxHeartbeats 800000 in
theorem glue {I B L : Type} (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (lab : I → Lamp → B → L) (hits : I → Lamp → Lamp → Finset B)
    (hh : ∀ i x y b, b ∈ hits i x y ↔ lab i x b ≠ lab i y b)
    (hs : ∀ x y, Summable fun i => w i * ((hits i x y).card : ℝ)) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (f : Lamp → H),
      ∀ x y, ‖f x - f y‖ ^ 2 = 2 * ∑' i, w i * ((hits i x y).card : ℝ) := by
  classical
  let e : I → B → Lamp → ℓ²(L, ℝ) :=
    fun i b x => lp.single (E := fun _ : L => ℝ) 2 (lab i x b) (Real.sqrt (w i))
  have layer (i : I) : ∃ f : Lamp → ℓ²(B, ℓ²(L, ℝ)),
      ∀ x y, ‖f x - f y‖ ^ 2 = 2 * (w i * ((hits i x y).card : ℝ)) := by
    apply directSumDist (e i)
    intro x y
    let F : B → ℝ := fun b => ‖e i b x - e i b y‖ ^ 2
    have hsF : HasSum F (∑ b ∈ hits i x y, F b) := by
      apply hasSum_sum_of_ne_finset_zero
      intro b hb
      have hxy : lab i x b = lab i y b := by
        by_contra h
        exact hb ((hh i x y b).mpr h)
      simp [F, e, hxy]
    have eqF : ∀ b ∈ hits i x y, F b = 2 * w i := by
      intro b hb
      have hxy := (hh i x y b).mp hb
      dsimp only [F, e]
      rw [norm_sub_sq_real, lp.inner_single_left, lp.single_apply_ne _ _ _ hxy,
        inner_zero_right, lp.norm_single (by norm_num), lp.norm_single (by norm_num),
        Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hw i)]
      ring
    rw [Finset.sum_congr rfl eqF, Finset.sum_const, nsmul_eq_mul] at hsF
    convert hsF using 1
    ring
  choose g hg using layer
  refine ⟨ℓ²(I, ℓ²(B, ℓ²(L, ℝ))), inferInstance, inferInstance, inferInstance, ?_⟩
  apply directSumDist g
  intro x y
  simp_rw [hg]
  exact (hs x y).hasSum.mul_left 2

end

private theorem treeExcess {s : Finset BasePt} {n : ℕ} (h : TreeCost s n) (k : ℕ) :
    ∑ j ∈ Finset.range (2^k), ((s.image (block (2^k) j)).card - 1) ≤ 2*n := by
  induction h with
  | root x => simp
  | @add t m r x y _ hx hxy ih =>
    let b := block (2^k)
    have step (j : ℕ) :
        ((insert y t).image (b j)).card - 1 ≤
          ((t.image (b j)).card - 1) + (if b j x ≠ b j y then 1 else 0) := by
      rw [Finset.image_insert]
      by_cases he : b j x = b j y
      · have hy : b j y ∈ t.image (b j) := Finset.mem_image.mpr ⟨x, hx, he⟩
        rw [Finset.insert_eq_of_mem hy]
        exact Nat.le_add_right _ _
      · rw [if_pos he]
        have := Finset.card_insert_le (b j y) (t.image (b j))
        omega
    apply le_trans (Finset.sum_le_sum (s := Finset.range (2^k)) (fun j _ => step j))
    rw [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
    exact (Nat.add_le_add ih (block_sep (by positivity : 0 < (2:ℕ)^k) hxy)).trans
      (by omega)

theorem excess {s : Finset BasePt} {n : ℕ} (h : Covers s n) (k : ℕ) :
    ∑ j ∈ Finset.range (2^k), ((s.image (block (2^k) j)).card - 1) ≤ 2*n := by
  obtain ⟨t, ht, hc⟩ := h
  apply le_trans _ (treeExcess hc k)
  exact Finset.sum_le_sum (fun _ _ =>
    Nat.sub_le_sub_right (Finset.card_le_card (Finset.image_subset_image ht)) 1)

theorem card_cost {s : Finset BasePt} {n : ℕ} (h : Covers s n) : s.card - 1 ≤ n := by
  obtain ⟨t, ht, hc⟩ := h
  apply le_trans (Nat.sub_le_sub_right (Finset.card_le_card ht) 1)
  clear ht
  induction hc with
  | root x => simp
  | @add t m r x y _ _ _ ih =>
    have := Finset.card_insert_le y t
    omega

namespace Multi

theorem power_bound {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (d b K : ℕ) (m : ℕ → ℕ)
    (hd : d ≤ 3*b + ∑ k ∈ Finset.range K, 12 * 2^k * m k) :
    (d : ℝ)^p ≤ 12 * ((b : ℝ) + ∑ k ∈ Finset.range K, ((2:ℝ)^p)^k * (m k : ℝ)) := by
  have hn (n : ℕ) : (n : ℝ)^p ≤ (n : ℝ) := by
    rcases n.eq_zero_or_pos with h | h
    · simp [h, Real.zero_rpow hp.ne']
    · exact Real.rpow_le_self_of_one_le (by exact_mod_cast (show 1 ≤ n from h)) hp'
  have hd' : (d : ℝ) ≤ 3 * (b : ℝ) +
      ∑ k ∈ Finset.range K, (12 : ℝ) * 2^k * (m k : ℝ) := by exact_mod_cast hd
  refine (Real.rpow_le_rpow (by positivity) hd' hp.le).trans ?_
  clear hd hd'
  induction K with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, add_zero]
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    exact mul_le_mul ((Real.rpow_le_self_of_one_le (by norm_num : (1:ℝ) ≤ 3) hp').trans
      (by norm_num)) (hn b) (by positivity) (by norm_num)
  | succ K ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc, ← add_assoc, mul_add (12:ℝ) (_ + _)]
    refine (Real.rpow_add_le_add_rpow (by positivity) (by positivity) hp.le hp').trans
      (add_le_add ih ?_)
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) (by positivity),
      ← Real.rpow_natCast_mul (by norm_num), mul_comm (K : ℝ) p, Real.rpow_mul_natCast (by norm_num),
      ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right
      (Real.rpow_le_self_of_one_le (by norm_num) hp') (by positivity))
      (hn _) (by positivity) (by positivity)

end Multi

namespace Multi
def width : ℕ → ℕ
  | 0 => 1
  | k+1 => 2^k

def part : ℕ → ℕ → BasePt → BasePt
  | 0, _ => id
  | k+1, j => block (2^k) j

/- 在正尺度，把游标所在块的整份外灯配置隐藏，仅保留游标标记。这样原地切灯不会影响正尺度坐标。第零层单独记录每一盏灯和游标。 -/
def label (k j : ℕ) (x : Lamp) (b : BasePt) : Prop × Finset BasePt :=
  (part k j x.2 = b, if k ≠ 0 ∧ part k j x.2 = b then ∅ else
    x.1.filter (fun z => part k j z = b))

open scoped Classical in
def hits (k j : ℕ) (x y : Lamp) :=
  ((sites x y).image (part k j)).filter (fun b => label k j x b ≠ label k j y b)

theorem hits_iff (k j : ℕ) (x y : Lamp) (b : BasePt) :
    b ∈ hits k j x y ↔ label k j x b ≠ label k j y b := by
  classical
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_,h⟩⟩
  by_contra hb
  have hx : part k j x.2 ≠ b := fun e => hb (mem_image.mpr ⟨_,by simp [sites],e⟩)
  have hy : part k j y.2 ≠ b := fun e => hb (mem_image.mpr ⟨_,by simp [sites],e⟩)
  apply h
  simp only [label,hx,hy,and_false,if_false,Prod.mk.injEq,true_and]
  ext z
  simp only [mem_filter]
  by_cases he : part k j z = b
  · have hz : z ∉ sites x y := fun u => hb (mem_image.mpr ⟨_,u,he⟩)
    simp only [sites, mem_insert, mem_union, mem_sdiff] at hz
    tauto
  · simp [he]

theorem hitLo (k j : ℕ) (x y : Lamp) :
    ((sites x y).image (part k j)).card - 1 ≤ (hits k j x y).card := by
  have h : (sites x y).image (part k j) ⊆ insert (part k j x.2) (hits k j x y) := by
    intro b hb
    rw [mem_insert, hits_iff]
    by_cases hx : part k j x.2 = b
    · exact Or.inl hx.symm
    right
    intro e
    have hy : part k j y.2 ≠ b := by
      have he := congrArg Prod.fst e
      change (part k j x.2 = b) = (part k j y.2 = b) at he
      exact fun u => hx (he.mpr u)
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
    have eq := congrArg (fun u : Prop × Finset BasePt => z ∈ u.2) e
    simp [label,hx,hy] at eq
    simp only [sites, mem_insert, mem_union, mem_sdiff] at hz
    rcases hz with hz | hz | hz
    · exact hx (congrArg _ hz.symm)
    · exact hy (congrArg _ hz.symm)
    · tauto
  have := (card_le_card h).trans (card_insert_le _ _)
  omega

def flips (x y : Lamp) := (x.1 \ y.1) ∪ (y.1 \ x.1)

theorem flipLo (x y : Lamp) : (flips x y).card ≤ (hits 0 0 x y).card := by
  apply card_le_card
  intro z hz
  rw [hits_iff]
  intro he
  have h := congrArg (fun u : Prop × Finset BasePt => z ∈ u.2) he
  simp only [label, part, id_eq, ne_eq, not_true_eq_false, false_and, if_false, eq_iff_iff] at h
  simp only [flips,mem_union,mem_sdiff] at hz
  rcases hz with ⟨a,b⟩ | ⟨a,b⟩
  · exact b (mem_filter.mp (h.mp (mem_filter.mpr ⟨a,rfl⟩))).1
  · exact b (mem_filter.mp (h.mpr (mem_filter.mpr ⟨a,rfl⟩))).1

theorem hitHi (k j : ℕ) (x y : Lamp) :
    (hits k j x y).card ≤ 2 * (((sites x y).image (part k j)).card - 1) +
      if k = 0 then (flips x y).card else 0 := by
  classical
  have h : hits k j x y ⊆ (sites x y).image (part k j) := filter_subset _ _
  have hc := card_le_card h
  by_cases ht : 2 ≤ ((sites x y).image (part k j)).card
  · omega
  have h1 : ((sites x y).image (part k j)).card ≤ 1 := by omega
  have eq : part k j x.2 = part k j y.2 := card_le_one.mp h1
    _ (mem_image_of_mem _ (by simp [sites])) _ (mem_image_of_mem _ (by simp [sites]))
  by_cases hk : k = 0
  · subst k
    change x.2 = y.2 at eq
    by_cases hf : 0 < (flips x y).card
    · simp only [if_true]; omega
    have he : x.1 = y.1 := by
      have hz := card_eq_zero.mp (Nat.eq_zero_of_not_pos hf)
      ext z
      have hz' : z ∉ flips x y := by simp [hz]
      simp [flips] at hz'
      tauto
    have : x = y := Prod.ext he eq
    simp [this,hits]
  have hn : hits k j x y = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro b hb
    have e : part k j x.2 = b := card_le_one.mp h1
      _ (mem_image_of_mem _ (by simp [sites])) _ (h hb)
    exact (hits_iff _ _ _ _ _ |>.mp hb) (by simp [label,hk,e,eq.symm])
  simp [hn]

theorem cov (x y : Lamp) : Covers (sites x y) (cost (sites x y)) :=
  Nat.sInf_mem (cover_exists ⟨x.2,by simp [sites]⟩)

def count (x y : Lamp) (k : ℕ) : ℕ :=
  ∑ j ∈ range (width k), (hits k j x y).card

theorem c0 (x y : Lamp) : count x y 0 = (hits 0 0 x y).card := by
  simp [count,width]

theorem countHi (x y : Lamp) (k : ℕ) : count x y k ≤ 4 * D x y := by
  have hd : D x y = cost (sites x y) + (flips x y).card := rfl
  cases k with
  | zero =>
    rw [c0]
    have h := hitHi 0 0 x y
    simp [part] at h
    have := card_cost (cov x y)
    omega
  | succ k =>
    have h := sum_le_sum (s := range (2^k)) (fun j _ => hitHi (k+1) j x y)
    simp only [Nat.succ_ne_zero, if_false, add_zero, part, ← mul_sum] at h
    have he := excess (cov x y) k
    unfold count
    rw [width]
    omega

theorem countLo (x y : Lamp) (k : ℕ) :
    2^k * (num (sites x y) k - 1) ≤ count x y (k+1) := by
  unfold count
  rw [width]
  calc
    _ = ∑ _j ∈ range (2^k), (num (sites x y) k - 1) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro j hj
      exact (Nat.sub_le_sub_right (num_le _ k j (mem_range.mp hj)) 1).trans
        (hitLo (k+1) j x y)

/- 每个长度为 2^k 的区间划分有 2^k 个平移。对每个平移赋平方权重 (2^p / 2)^k，合计为 2^(kp)。 -/
def q (p : ℝ) := (2:ℝ)^p / 2
def wt (p : ℝ) (k : ℕ) := q p ^ (k-1)
def energy (p : ℝ) (x y : Lamp) (k : ℕ) := wt p k * (count x y k : ℝ)

theorem wpos (p : ℝ) (k : ℕ) : 0 ≤ wt p k := by unfold wt q; positivity
theorem epos (p : ℝ) (x y : Lamp) (k : ℕ) : 0 ≤ energy p x y k :=
  mul_nonneg (wpos _ _) (by positivity)

theorem wsum {p : ℝ} (hp : p < 1) : Summable (wt p) := by
  apply (summable_nat_add_iff 1).mp
  have h : q p < 1 := by
    unfold q
    rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 2),one_mul]
    exact Real.rpow_lt_self_of_one_lt (by norm_num) hp
  simpa [wt] using summable_geometric_of_lt_one (show 0 ≤ q p by unfold q; positivity) h

theorem ehi (p : ℝ) (x y : Lamp) (k : ℕ) :
    energy p x y k ≤ wt p k * (4 * D x y) :=
  mul_le_mul_of_nonneg_left (by exact_mod_cast countHi x y k) (wpos _ _)

theorem esum {p : ℝ} (hp : p < 1) (x y : Lamp) : Summable (energy p x y) :=
  Summable.of_nonneg_of_le (epos _ _ _) (ehi _ _ _) ((wsum hp).mul_right _)

theorem elo {p : ℝ} (hp : 0 < p) (hp' : p < 1) (x y : Lamp) :
    (D x y : ℝ)^p ≤ 12 * ∑' k, energy p x y k := by
  obtain ⟨K,hK⟩ := tree_bound (s := sites x y) ⟨x.2, by simp [sites]⟩
  have h0 := hitLo 0 0 x y
  simp [part] at h0
  have hf := flipLo x y
  refine (power_bound hp hp'.le (D x y) (count x y 0) K
    (fun k => num (sites x y) k - 1) ?_).trans ?_
  · rw [c0, show D x y = cost (sites x y) + (flips x y).card from rfl]
    omega
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine le_trans ?_ ((esum hp' x y).sum_le_tsum (range (K+1)) (fun i _ => epos _ _ _ i))
  rw [sum_range_succ', add_comm]
  apply add_le_add
  swap
  · simp [energy,wt]
  apply sum_le_sum
  intro k _
  unfold energy wt q
  rw [Nat.add_sub_cancel,div_pow]
  have h : (2:ℝ)^k * ((num (sites x y) k - 1 : ℕ) : ℝ) ≤ (count x y (k+1) : ℝ) := by
    exact_mod_cast countLo x y k
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  convert mul_le_mul_of_nonneg_left h (show 0 ≤ ((2:ℝ)^p)^k by positivity) using 1
  ring

abbrev Idx := Σ k : ℕ, Fin (width k)

def term (p : ℝ) (x y : Lamp) (i : Idx) :=
  wt p i.1 * ((hits i.1 i.2.val x y).card : ℝ)

theorem layerEq (p : ℝ) (x y : Lamp) (k : ℕ) :
    ∑' j : Fin (width k), term p x y ⟨k,j⟩ = energy p x y k := by
  rw [tsum_fintype]
  simp only [term, energy, count, Nat.cast_sum, mul_sum]
  exact Fin.sum_univ_eq_sum_range (fun j => wt p k * ((hits k j x y).card : ℝ)) _

theorem tsumTerm {p : ℝ} (hp : p < 1) (x y : Lamp) : Summable (term p x y) := by
  refine (summable_sigma_of_nonneg (f := term p x y)
    (fun i => mul_nonneg (wpos _ _) (by positivity))).mpr ⟨fun _ => (hasSum_fintype _).summable,?_⟩
  simp_rw [layerEq]
  exact esum hp x y

theorem embed {p : ℝ} (hp : p < 1) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (f : Lamp → H),
      ∀ x y, ‖f x - f y‖ ^ 2 = 2 * ∑' k, energy p x y k := by
  obtain ⟨H,g,i,c,f,hf⟩ := glue (fun i : Idx => wt p i.1) (fun _ => wpos _ _)
    (fun i => label i.1 i.2.val) (fun i => hits i.1 i.2.val)
    (fun i => hits_iff _ _) (tsumTerm hp)
  refine ⟨H,g,i,c,f,fun x y => ?_⟩
  have hfxy := hf x y
  change ‖f x - f y‖ ^ 2 = 2 * ∑' j, term p x y j at hfxy
  rw [hfxy, (tsumTerm hp x y).tsum_sigma]
  simp_rw [layerEq]

/- 取 p = 2a。连接树估计给出平方范数的下界，分离平移的计数和几何级数给出上界。 -/
theorem lower {a : ℝ} (ha : 0 < a) (ha' : a < 1/2) : Good a := by
  let p := a * 2
  have hp : 0 < p := by unfold p; positivity
  have hp' : p < 1 := by unfold p; linarith
  obtain ⟨H,g,i,c,f,hf⟩ := embed hp'
  let W := ∑' k, wt p k
  have hw : 0 ≤ W := tsum_nonneg (wpos p)
  refine ⟨H,g,i,c,f,8*W + 3,by positivity,fun x y => ?_⟩
  have eq := hf x y
  constructor
  · have h := elo hp hp' x y
    have hh : ((D x y : ℝ)^a)^2 ≤ 6 * ‖f x - f y‖^2 := by
      rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (D x y : ℝ))]
      norm_num
      unfold p at *
      linarith
    calc
      _ ≤ 3 * ‖f x - f y‖ := by nlinarith [sq_nonneg ‖f x - f y‖, norm_nonneg (f x - f y)]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  · have h := (esum hp' x y).tsum_le_tsum (ehi p x y) ((wsum hp').mul_right _)
    rw [tsum_mul_right] at h
    have hh : ‖f x - f y‖^2 ≤ 8 * W * D x y := by unfold W; linarith
    rcases (D x y).eq_zero_or_pos with hd|hd
    · rw [hd,Nat.cast_zero,mul_zero] at hh ⊢
      nlinarith
    have hd' : (1:ℝ) ≤ D x y := by exact_mod_cast hd
    nlinarith [sq_nonneg (‖f x - f y‖ - 1), mul_nonneg hw (Nat.cast_nonneg (α := ℝ) (D x y))]

end Multi

theorem OMA.solution : type_of% @OMA.S_mo_326493.main := by
  constructor
  · intro a ha
    exact upper ha.1 ha.2
  · intro b hb
    by_contra! h
    obtain ⟨a,ha,h'⟩ := exists_between (max_lt h (by norm_num : (0:ℝ) < 1/2))
    exact (lt_of_le_of_lt (le_max_left _ _) ha).not_ge
      (hb (show a ∈ {a : ℝ | 0 < a ∧ Good a} from
        ⟨(max_lt_iff.mp ha).2, Multi.lower (max_lt_iff.mp ha).2 h'⟩))

end
