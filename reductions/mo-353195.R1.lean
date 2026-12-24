import OMAStatements.S_mo_353195

-- Reduction mo-353195.R1 of Is the order complex of open Bruhat intervals polytopal?
-- Credit: @Zac0dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Content of the reduction.
-- * H1 is the case `u = 1`.
-- * H2 is the chain property of the Bruhat order (between two comparable elements of different
--   length there is an element covering the lower one); H3 says that an interval of rank at least
--   two contains two incomparable elements (rank two intervals are diamonds). Both are standard
--   facts of Bruhat order theory that Mathlib does not have yet.
-- * From them, the case of general `u` is reduced to `u = 1` by taking iterated vertex figures:
--   if `[a, v]` is realised by `p` and `a'` covers `a`, then the points
--   `p' x = p a' + (p x - p a') / (b · (p a') - b · (p x))`, where `b` exposes the vertex `a'` as the
--   unique maximiser of `b`, realise `[a', v]`. Saturating a chain from `1` to `u` gives `[u, v]`.

namespace OMA.R_mo_353195_R1

open OMA.S_mo_353195

variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The case `u = 1`: the order complex of every open interval `(1, v)` of rank at least two is
polytopal. (For lattice intervals `[1, v]` this is Theorem 1.1 of Gao–Gui, arXiv:2610.17798; the
case of intervals containing a 2-crown is open.) -/
def H1 : Prop := ∀ (B : Type) (M : CoxeterMatrix B) (W : Type) [Group W] (cs : CoxeterSystem M W)
    (v : W), cs.length 1 + 2 ≤ cs.length v → OrderComplexIsPolytopal cs 1 v

/-- Chain property: between comparable elements of different length there is an element covering
the lower one. -/
def H2 : Prop := ∀ (B : Type) (M : CoxeterMatrix B) (W : Type) [Group W] (cs : CoxeterSystem M W)
    (a a' : W), BruhatLE cs a a' → cs.length a < cs.length a' →
  ∃ w : W, BruhatLE cs a w ∧ BruhatLE cs w a' ∧ cs.length w = cs.length a + 1

/-- Intervals of rank at least two are not chains. -/
def H3 : Prop := ∀ (B : Type) (M : CoxeterMatrix B) (W : Type) [Group W] (cs : CoxeterSystem M W)
    (a a' : W), BruhatLE cs a a' → cs.length a + 2 ≤ cs.length a' →
  ∃ x ∈ openInterval cs a a', ∃ y ∈ openInterval cs a a',
    ¬ BruhatLE cs x y ∧ ¬ BruhatLE cs y x

/- Elementary facts about `BruhatLE` -/

theorem len_mono {x y : W} (h : BruhatLE cs x y) : cs.length x ≤ cs.length y := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail h step ih =>
    obtain ⟨t, -, -, hlt⟩ := step
    exact Nat.le_trans ih (Nat.le_of_lt hlt)

theorem eq_of_le_of_length_eq {x y : W} (h : BruhatLE cs x y) (e : cs.length x = cs.length y) :
    x = y := by
  cases h with
  | refl => rfl
  | tail h step =>
    obtain ⟨t, -, -, hlt⟩ := step
    have hm := len_mono cs h
    have h1 : cs.length x < cs.length y := Nat.lt_of_le_of_lt hm hlt
    omega

/-- `1` is the least element for the Bruhat order. -/
theorem one_le : ∀ (n : ℕ) (w : W), cs.length w = n → BruhatLE cs 1 w := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hw
    by_cases h1 : w = 1
    · subst h1; exact Relation.ReflTransGen.refl
    · obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one h1
      have hws : cs.length (w * cs.simple i) < cs.length w := hi
      have hlt : cs.length (w * cs.simple i) < n := by rw [← hw]; exact hws
      have hstep : BruhatLE cs 1 (w * cs.simple i) := ih _ hlt _ rfl
      have hmul : w = w * cs.simple i * cs.simple i := by
        rw [mul_assoc, cs.simple_mul_simple_self, mul_one]
      exact Relation.ReflTransGen.tail hstep ⟨cs.simple i, cs.isReflection_simple i, hmul, hws⟩

/- Linear-algebra helpers -/

section Helpers

variable {d : ℕ}

theorem dot_convex {f : Fin d → ℝ} {c : ℝ} : Convex ℝ {q : Fin d → ℝ | ∑ i, f i * q i ≤ c} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  calc ∑ i, f i * (a * x i + b * y i)
      = ∑ i, (a * (f i * x i) + b * (f i * y i)) := Finset.sum_congr rfl fun i _ => by ring
    _ = a * (∑ i, f i * x i) + b * (∑ i, f i * y i) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ a * c + b * c :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = c := by rw [← add_mul, hab, one_mul]

theorem dot_sub_smul (f h : Fin d → ℝ) (r : ℝ) (q : Fin d → ℝ) :
    (∑ i, (f i - r * h i) * q i) = (∑ i, f i * q i) - r * (∑ i, h i * q i) := by
  simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)

theorem dot_add_smul (f h : Fin d → ℝ) (r : ℝ) (q : Fin d → ℝ) :
    (∑ i, (f i + r * h i) * q i) = (∑ i, f i * q i) + r * (∑ i, h i * q i) := by
  simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)

/-- A linear functional on `Fin d → ℝ` is given by a vector. -/
theorem exists_vec_of_linear (f : (Fin d → ℝ) →ₗ[ℝ] ℝ) :
    ∃ A : Fin d → ℝ, ∀ q, f q = ∑ i, A i * q i := by
  refine ⟨fun i => f fun j => if i = j then (1 : ℝ) else 0, fun q => ?_⟩
  rw [LinearMap.pi_apply_eq_sum_univ]
  simp only [smul_eq_mul, mul_comm]

/-- Strict separation of a point from the convex hull of a finite set. -/
theorem exists_separating (A : Set (Fin d → ℝ)) (hA : A.Finite) {q : Fin d → ℝ}
    (hq : q ∉ convexHull ℝ A) :
    ∃ f : (Fin d → ℝ) →ₗ[ℝ] ℝ, ∀ y ∈ convexHull ℝ A, f q < f y := by
  classical
  rcases A.eq_empty_or_nonempty with h | h
  · rw [h, convexHull_empty]
    exact ⟨0, fun y hy => absurd hy (by simp)⟩
  have hKne : (convexHull ℝ A).Nonempty := convexHull_nonempty_iff.mpr h
  have hcompact : IsCompact (convexHull ℝ A) := Set.Finite.isCompact_convexHull ℝ hA
  have hclosed : IsClosed (convexHull ℝ A) := hcompact.isClosed
  have hpos : 0 < Metric.infDist q (convexHull ℝ A) := (hclosed.notMem_iff_infDist_pos hKne).mp hq
  have hdisj : Disjoint (Metric.ball q (Metric.infDist q (convexHull ℝ A))) (convexHull ℝ A) :=
    Metric.disjoint_ball_infDist
  obtain ⟨F, u, hF⟩ := geometric_hahn_banach_open (convex_ball _ _) Metric.isOpen_ball
    (convex_convexHull ℝ _) hdisj
  exact ⟨F.toLinearMap, fun y hy => lt_of_lt_of_le (hF.1 q (Metric.mem_ball_self hpos)) (hF.2 y hy)⟩

end Helpers

/- The vertex-figure step -/

/-- If `[a, v]` is realised and `a'` covers `a`, then `[a', v]` is realised (by a vertex figure at
the vertex `a'`). -/
theorem step (a a' v : W) (hpoly : OrderComplexIsPolytopal cs a v)
    (hle : BruhatLE cs a a') (hlen : cs.length a' = cs.length a + 1)
    (ha'v : BruhatLE cs a' v) (hv : cs.length a' + 2 ≤ cs.length v)
    (hnc : ∃ x ∈ openInterval cs a' v, ∃ y ∈ openInterval cs a' v,
      ¬ BruhatLE cs x y ∧ ¬ BruhatLE cs y x) :
    OrderComplexIsPolytopal cs a' v := by
  classical
  obtain ⟨hfin, d, p, hp⟩ := hpoly
  set O := openInterval cs a v with hO
  set O' := openInterval cs a' v with hO'
  have hane : a' ≠ a := by intro h; simp only [h] at hlen; omega
  have ha'v' : a' ≠ v := by intro h; simp only [h] at hv; omega
  have ha'O : a' ∈ O := ⟨hle, hane, ha'v, ha'v'⟩
  have hsub : O' ⊆ O := by
    intro x hx
    obtain ⟨h1, h2, h3, h4⟩ := hx
    refine ⟨Relation.ReflTransGen.trans hle h1, ?_, h3, h4⟩
    intro h
    subst h
    have := len_mono cs h1
    omega
  have hfin' : O'.Finite := hfin.subset hsub
  -- exposure of the vertex `a'`: `b` attains its maximum `c` on `O` exactly at `a'`
  have hsing_chain : IsChain cs ({a'} : Finset W) := by
    intro x hx y hy
    simp only [Finset.mem_singleton] at hx hy
    subst hx; subst hy
    exact Or.inl Relation.ReflTransGen.refl
  have hsing_sub : (({a'} : Finset W) : Set W) ⊆ O := by
    intro x hx
    simp only [Finset.mem_coe, Finset.mem_singleton] at hx
    subst hx
    exact ha'O
  have hsing_ne : (({a'} : Finset W) : Set W) ≠ O := by
    intro h
    obtain ⟨x, hx, -, -, -⟩ := hnc
    have hxO : x ∈ O := hsub hx
    have hxa : x ∈ (({a'} : Finset W) : Set W) := by rw [h]; exact hxO
    simp only [Finset.mem_coe, Finset.mem_singleton] at hxa
    subst hxa
    exact hx.2.1 rfl
  obtain ⟨-, b, c, hb⟩ := (hp {a'} hsing_sub).mp hsing_chain
  have hbc : (∑ i, b i * p a' i) = c := (hb a' ha'O).2.mpr (by simp)
  have hbeta_pos : ∀ x ∈ O, x ≠ a' → 0 < c - (∑ i, b i * p x i) := by
    intro x hx hne
    obtain ⟨h1, h2⟩ := hb x hx
    have h3 : ¬ (∑ i, b i * p x i) = c := fun h => hne (Finset.mem_singleton.mp (h2.mp h))
    exact sub_pos.mpr (lt_of_le_of_ne h1 h3)
  -- the vertex-figure points
  set p' : W → Fin d → ℝ := fun x i => p a' i + (p x i - p a' i) / (c - (∑ i, b i * p x i)) with hp'
  have hid : ∀ (f : Fin d → ℝ) (x : W), (c - (∑ i, b i * p x i)) ≠ 0 →
      (∑ i, f i * p' x i) =
        (∑ i, f i * p a' i) + ((∑ i, f i * p x i) - (∑ i, f i * p a' i)) /
          (c - (∑ i, b i * p x i)) := by
    intro f x hβ
    simp only [hp', mul_add, Finset.sum_add_distrib, ← mul_div_assoc, ← Finset.sum_div, mul_sub,
      Finset.sum_sub_distrib]
  -- the far points: elements of `(a, v)` not above `a'`
  set Far : Finset W := hfin.toFinset.filter (fun y => y ≠ a' ∧ ¬ BruhatLE cs a' y) with hFar
  have hFar_mem : ∀ y, y ∈ Far ↔ (y ∈ O ∧ y ≠ a' ∧ ¬ BruhatLE cs a' y) := by
    intro y
    simp only [hFar, Finset.mem_filter, hfin.mem_toFinset]
  have hcover : ∀ y ∈ O, y ≠ a' → y ∈ O' ∨ y ∈ Far := by
    intro y hy hne
    by_cases hle' : BruhatLE cs a' y
    · obtain ⟨-, -, h3, h4⟩ := hy
      exact Or.inl ⟨hle', hne, h3, h4⟩
    · exact Or.inr ((hFar_mem y).mpr ⟨hy, hne, hle'⟩)
  -- every far point's vertex-figure point lies in the convex hull of the neighbour points
  have hclaim : ∀ z ∈ Far, p' z ∈ convexHull ℝ (p' '' O') := by
    intro z hz
    obtain ⟨hzO, hzne, hzfar⟩ := (hFar_mem z).mp hz
    by_contra hnot
    have himage_fin : (p' '' O').Finite := hfin'.image _
    obtain ⟨f, hf⟩ := exists_separating (p' '' O') himage_fin hnot
    obtain ⟨A, hA⟩ := exists_vec_of_linear f
    set ρ : W → ℝ := fun y => ∑ i, A i * p' y i with hρ
    have hρO' : ∀ y ∈ O', ρ z < ρ y := by
      intro y hy
      have hmem : p' y ∈ p' '' O' := Set.mem_image_of_mem _ hy
      have hfc : f (p' z) < f (p' y) := hf (p' y) (subset_convexHull ℝ _ hmem)
      have hz1 : ρ z = f (p' z) := by rw [hρ, hA]
      have hy1 : ρ y = f (p' y) := by rw [hρ, hA]
      rw [hz1, hy1]
      exact hfc
    have hFar_ne : Far.Nonempty := ⟨z, hz⟩
    obtain ⟨w, hwFar, hwmin⟩ := Finset.exists_min_image Far ρ hFar_ne
    obtain ⟨hwO, hwne, hwfar⟩ := (hFar_mem w).mp hwFar
    have hρle : ∀ y ∈ O, y ≠ a' → ρ w ≤ ρ y := by
      intro y hy hne
      rcases hcover y hy hne with h | h
      · exact le_trans (hwmin z hz) (le_of_lt (hρO' y h))
      · exact hwmin y h
    -- the functional `g` whose minimisers on `O` include `a'` and `w`
    set α : ℝ := ∑ i, A i * p a' i with hα
    set g : Fin d → ℝ := fun i => A i + (ρ w - α) * b i with hg
    have hkey : ∀ y ∈ O, y ≠ a' →
        (∑ i, g i * p y i) - (∑ i, g i * p a' i) =
          (c - (∑ i, b i * p y i)) * (ρ y - ρ w) := by
      intro y hy hne
      have hβ : (c - (∑ i, b i * p y i)) ≠ 0 := ne_of_gt (hbeta_pos y hy hne)
      have hAy : (∑ i, A i * p y i) = α + (c - (∑ i, b i * p y i)) * (ρ y - α) := by
        have h1 : ρ y = α + ((∑ i, A i * p y i) - α) / (c - (∑ i, b i * p y i)) := by
          rw [hρ]; exact hid A y hβ
        have h2 : ρ y - α = ((∑ i, A i * p y i) - α) / (c - (∑ i, b i * p y i)) := by
          rw [h1]; ring
        have h3 : (ρ y - α) * (c - (∑ i, b i * p y i)) = (∑ i, A i * p y i) - α :=
          (eq_div_iff hβ).mp h2
        linarith
      rw [hg, dot_add_smul, dot_add_smul, hAy, hbc, hα]
      ring
    set M : Set W := {y | y ∈ O ∧ (∑ i, g i * p y i) = (∑ i, g i * p a' i)} with hM
    have hMfin : M.Finite := hfin.subset (fun y hy => hy.1)
    have hMa' : a' ∈ M := ⟨ha'O, by simp⟩
    have hMw : w ∈ M := ⟨hwO, by
      rw [← sub_eq_zero, hkey w hwO hwne, sub_self, mul_zero]⟩
    have hMne : (hMfin.toFinset : Set W) ≠ O := by
      intro h
      obtain ⟨x, hx, -, -, -⟩ := hnc
      have hxO : x ∈ O := hsub hx
      have hxM : x ∈ (hMfin.toFinset : Set W) := by rw [h]; exact hxO
      rw [hMfin.coe_toFinset] at hxM
      have hk := hkey x hxO hx.2.1
      rw [hxM.2] at hk
      have hbpos := hbeta_pos x hxO hx.2.1
      simp only [sub_self] at hk
      have hlt : 0 < ρ x - ρ w := sub_pos.mpr (lt_of_le_of_lt (hwmin z hz) (hρO' x hx))
      have hprod : 0 < (c - (∑ i, b i * p x i)) * (ρ x - ρ w) := mul_pos hbpos hlt
      exact absurd hk.symm (ne_of_gt hprod)
    have hMexp : ∀ x ∈ O, (∑ i, (-g) i * p x i) ≤ -(∑ i, g i * p a' i) ∧
        ((∑ i, (-g) i * p x i) = -(∑ i, g i * p a' i) ↔ x ∈ hMfin.toFinset) := by
      intro x hx
      simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
      by_cases hne : x = a'
      · subst hne
        exact ⟨le_rfl, ⟨fun _ => hMfin.mem_toFinset.mpr ⟨hx, rfl⟩,
          fun h => neg_inj.mpr (hMfin.mem_toFinset.mp h).2⟩⟩
      · rw [neg_le_neg_iff, ← sub_nonneg, hkey x hx hne]
        exact ⟨mul_nonneg (hbeta_pos x hx hne).le (sub_nonneg.mpr (hρle x hx hne)),
          ⟨fun h => hMfin.mem_toFinset.mpr ⟨hx, neg_inj.mp h⟩,
            fun h => neg_inj.mpr (hMfin.mem_toFinset.mp h).2⟩⟩
    have hMchain : IsChain cs hMfin.toFinset :=
      (hp hMfin.toFinset (by rw [hMfin.coe_toFinset]; exact fun y hy => hy.1)).mpr
        ⟨hMne, ⟨-g, _, hMexp⟩⟩
    have hca := hMchain a' (hMfin.mem_toFinset.mpr hMa') w (hMfin.mem_toFinset.mpr hMw)
    rcases hca with h1 | h2
    · exact hwfar h1
    · obtain ⟨h1, h2', h3, h4⟩ := hwO
      have hm1 : cs.length a ≤ cs.length w := len_mono cs h1
      have hm2 : cs.length w ≤ cs.length a' := len_mono cs h2
      rcases Nat.lt_or_ge (cs.length w) (cs.length a + 1) with hlt | hge
      · have hla : cs.length w = cs.length a := by omega
        exact h2' (eq_of_le_of_length_eq cs h1 hla.symm).symm
      · have hla : cs.length w = cs.length a' := by omega
        exact hwne (eq_of_le_of_length_eq cs h2 hla)
  -- the realisation of `[a', v]`
  refine ⟨hfin', d, p', ?_⟩
  intro S hS
  constructor
  · -- a chain in `(a', v)` is exposed
    intro hchain
    have hSunion_chain : IsChain cs (S ∪ {a'} : Finset W) := by
      intro x hx y hy
      simp only [Finset.mem_union, Finset.mem_singleton] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact hchain x hx y hy
      · obtain ⟨h2, -, -, -⟩ := hS hx
        subst hy
        exact Or.inr h2
      · obtain ⟨h2, -, -, -⟩ := hS hy
        subst hx
        exact Or.inl h2
      · subst hx; subst hy
        exact Or.inl Relation.ReflTransGen.refl
    have hSunion_sub : ((S ∪ {a'} : Finset W) : Set W) ⊆ O := by
      intro x hx
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_singleton] at hx
      rcases hx with hx | hx
      · exact hsub (hS hx)
      · subst hx; exact ha'O
    have hSne : (S : Set W) ≠ O' := by
      intro h
      obtain ⟨x, hx, y, hy, hxy⟩ := hnc
      have hx' : x ∈ (S : Set W) := by rw [h]; exact hx
      have hy' : y ∈ (S : Set W) := by rw [h]; exact hy
      rcases hchain x hx' y hy' with h1 | h1
      · exact hxy.1 h1
      · exact hxy.2 h1
    have hSunion_ne : ((S ∪ {a'} : Finset W) : Set W) ≠ O := by
      intro h
      obtain ⟨x, hx, y, hy, hxy⟩ := hnc
      have hx' : x ∈ ((S ∪ {a'} : Finset W) : Set W) := by rw [h]; exact hsub hx
      have hy' : y ∈ ((S ∪ {a'} : Finset W) : Set W) := by rw [h]; exact hsub hy
      rcases hSunion_chain x hx' y hy' with h1 | h1
      · exact hxy.1 h1
      · exact hxy.2 h1
    obtain ⟨-, f, c₀, hf⟩ := (hp (S ∪ {a'}) hSunion_sub).mp hSunion_chain
    have ha'eq : (∑ i, f i * p a' i) = c₀ := (hf a' ha'O).2.mpr (by simp)
    refine ⟨hSne, f, c₀, ?_⟩
    intro x hx
    have hxO : x ∈ O := hsub hx
    obtain ⟨h1, h2⟩ := hf x hxO
    obtain ⟨-, hxne, -, -⟩ := hx
    have hβ : (c - (∑ i, b i * p x i)) ≠ 0 := ne_of_gt (hbeta_pos x hxO hxne)
    rw [hid f x hβ, ha'eq]
    have hb := hbeta_pos x hxO hxne
    constructor
    · have hd : ((∑ i, f i * p x i) - c₀) / (c - (∑ i, b i * p x i)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le
      linarith
    · constructor
      · intro heq
        have hz : (∑ i, f i * p x i) - c₀ = 0 := by
          have h1' : ((∑ i, f i * p x i) - c₀) / (c - (∑ i, b i * p x i)) = 0 := by linarith
          rcases div_eq_zero_iff.mp h1' with h | h
          · exact h
          · exact absurd h hβ
        have hmem : x ∈ S ∪ {a'} := h2.mp (by linarith)
        simp only [Finset.mem_union, Finset.mem_singleton] at hmem
        rcases hmem with h | h
        · exact h
        · exact absurd h hxne
      · intro hmem
        have hmem' : x ∈ S ∪ {a'} := by simp [hmem]
        have hfx : (∑ i, f i * p x i) = c₀ := h2.mpr hmem'
        rw [hfx]
        ring
  · -- an exposed set is a chain
    intro ⟨hne, f, c₀, hexp⟩
    set ρ : W → ℝ := fun y => ∑ i, f i * p' y i with hρ
    set α : ℝ := ∑ i, f i * p a' i with hα
    set g : Fin d → ℝ := fun i => f i + (c₀ - α) * b i with hg
    have hkey : ∀ y ∈ O, y ≠ a' →
        (∑ i, g i * p y i) - (∑ i, g i * p a' i) =
          (c - (∑ i, b i * p y i)) * (ρ y - c₀) := by
      intro y hy hne
      have hβ : (c - (∑ i, b i * p y i)) ≠ 0 := ne_of_gt (hbeta_pos y hy hne)
      have hAy : (∑ i, f i * p y i) = α + (c - (∑ i, b i * p y i)) * (ρ y - α) := by
        have h1 : ρ y = α + ((∑ i, f i * p y i) - α) / (c - (∑ i, b i * p y i)) := by
          rw [hρ]; exact hid f y hβ
        have h2 : ρ y - α = ((∑ i, f i * p y i) - α) / (c - (∑ i, b i * p y i)) := by
          rw [h1]; ring
        have h3 : (ρ y - α) * (c - (∑ i, b i * p y i)) = (∑ i, f i * p y i) - α :=
          (eq_div_iff hβ).mp h2
        linarith
      rw [hg, dot_add_smul, dot_add_smul, hAy, hbc, hα]
      ring
    -- `f` is at most `c₀` on the convex hull of the neighbour points
    have hfar_le : ∀ z ∈ Far, ρ z ≤ c₀ := by
      intro z hz
      have hconv : Convex ℝ {q : Fin d → ℝ | ∑ i, f i * q i ≤ c₀} := dot_convex
      have hsub' : p' '' O' ⊆ {q : Fin d → ℝ | ∑ i, f i * q i ≤ c₀} := by
        rintro q ⟨y, hy, hqy⟩
        subst hqy
        exact (hexp y hy).1
      have hmem := convexHull_min hsub' hconv (hclaim z hz)
      have h3 : ρ z = ∑ i, f i * p' z i := by rw [hρ]
      rw [h3]
      exact hmem
    have hnonpos : ∀ y ∈ O, y ≠ a' → (∑ i, g i * p y i) ≤ (∑ i, g i * p a' i) := by
      intro y hy hne
      have hk := hkey y hy hne
      have hb := (hbeta_pos y hy hne).le
      have hr : ρ y - c₀ ≤ 0 := by
        have h2 : ρ y = ∑ i, f i * p' y i := by rw [hρ]
        rcases hcover y hy hne with h | h
        · have h1 := (hexp y h).1
          rw [← h2] at h1
          linarith
        · have h1 := hfar_le y h
          linarith
      have hz : (c - (∑ i, b i * p y i)) * (ρ y - c₀) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb hr
      linarith
    set M : Set W := {y | y ∈ O ∧ (∑ i, g i * p y i) = (∑ i, g i * p a' i)} with hM
    have hMfin : M.Finite := hfin.subset (fun y hy => hy.1)
    have hMexp : ∀ x ∈ O, (∑ i, g i * p x i) ≤ (∑ i, g i * p a' i) ∧
        ((∑ i, g i * p x i) = (∑ i, g i * p a' i) ↔ x ∈ hMfin.toFinset) := by
      intro x hx
      by_cases hne : x = a'
      · subst hne
        exact ⟨le_rfl, ⟨fun _ => hMfin.mem_toFinset.mpr ⟨hx, rfl⟩,
          fun h => (hMfin.mem_toFinset.mp h).2⟩⟩
      · exact ⟨hnonpos x hx hne,
          ⟨fun h => hMfin.mem_toFinset.mpr ⟨hx, h⟩, fun h => (hMfin.mem_toFinset.mp h).2⟩⟩
    have hMne : (hMfin.toFinset : Set W) ≠ O := by
      intro h
      obtain ⟨y, hy, hyS⟩ := Set.exists_of_ssubset ((Set.ssubset_iff_subset_ne).mpr ⟨hS, hne⟩)
      have hyO : y ∈ O := hsub hy
      have hyne : y ≠ a' := hy.2.1
      have hexp' := hexp y hy
      have h2 : ρ y = ∑ i, f i * p' y i := by rw [hρ]
      have hlt : ρ y < c₀ := by
        have h3 : ¬ (∑ i, f i * p' y i = c₀) := fun heq => hyS (hexp'.2.mp heq)
        have h4 := hexp'.1
        rw [← h2] at h3 h4
        exact lt_of_le_of_ne h4 h3
      have hyM : y ∈ (hMfin.toFinset : Set W) := by rw [h]; exact hyO
      rw [hMfin.coe_toFinset] at hyM
      have hk := hkey y hyO hyne
      rw [hyM.2] at hk
      have hb := hbeta_pos y hyO hyne
      simp only [sub_self] at hk
      have hneg : (c - (∑ i, b i * p y i)) * (ρ y - c₀) < 0 := mul_neg_of_pos_of_neg hb (sub_neg.mpr hlt)
      exact absurd hk.symm (ne_of_lt hneg)
    have hMchain : IsChain cs hMfin.toFinset :=
      (hp hMfin.toFinset (by rw [hMfin.coe_toFinset]; exact fun y hy => hy.1)).mpr
        ⟨hMne, ⟨g, _, hMexp⟩⟩
    have hmemM : ∀ x ∈ S, x ∈ M := by
      intro x hxS
      obtain ⟨-, h2, -, -⟩ := hS hxS
      have hxO : x ∈ O := hsub (hS hxS)
      refine ⟨hxO, ?_⟩
      have hrho : ρ x = c₀ := by
        have h3 : ρ x = ∑ i, f i * p' x i := by rw [hρ]
        rw [h3]
        exact (hexp x (hS hxS)).2.mpr hxS
      have hk := hkey x hxO h2
      rw [hrho] at hk
      simp only [sub_self, mul_zero] at hk
      linarith
    intro x hx y hy
    exact hMchain x (hMfin.mem_toFinset.mpr (hmemM x hx))
      y (hMfin.mem_toFinset.mpr (hmemM y hy))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_353195.main := by
  intro h1 h2 h3 B M W _ cs u v huv hlen
  have hlen1 : cs.length 1 + 2 ≤ cs.length v := by
    simp only [cs.length_one, Nat.zero_add]; omega
  have hpoly1 : OrderComplexIsPolytopal cs 1 v := h1 B M W cs v hlen1
  by_cases hu1 : u = 1
  · rw [hu1]; exact hpoly1
  · have hu1' : BruhatLE cs 1 u := one_le cs (cs.length u) u rfl
    have key : ∀ (n : ℕ) (a : W), cs.length a + n = cs.length u → BruhatLE cs a u →
        OrderComplexIsPolytopal cs a v → OrderComplexIsPolytopal cs u v := by
      intro n
      induction n with
      | zero =>
        intro a ha hle hpolysubst
        rw [← eq_of_le_of_length_eq cs hle (by omega)]
        exact hpolysubst
      | succ n ih =>
        intro a ha hle hpolysubst
        obtain ⟨w, haw, hwu, hwl⟩ := h2 B M W cs a u hle (by omega)
        have hwv : BruhatLE cs w v := Relation.ReflTransGen.trans hwu huv
        have hwlen : cs.length w + 2 ≤ cs.length v := by omega
        exact ih w (by omega) hwu (step cs a w v hpolysubst haw hwl hwv hwlen (h3 B M W cs w v hwv hwlen))
    exact key (cs.length u) 1 (by simp) hu1' hpoly1

end OMA.R_mo_353195_R1
