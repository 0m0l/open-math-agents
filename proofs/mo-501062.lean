import OMAStatements.S_mo_501062
import Mathlib

namespace OMA.MO501062

open Classical

/-- The weight of `v` seen from `w`: if `w` is the least strict upper bound of a strictly
increasing sequence, fix one such sequence `t` and return `1 / (n + 1)` for the least `n` with
`v ≤ t n`; in all other cases return `1`. -/
noncomputable def g {W : Type*} [LinearOrder W] (w v : W) : ℝ :=
  if h : ∃ s : ℕ → W, StrictMono s ∧ (∀ n, s n < w) ∧ ∀ u, u < w → ∃ n, u ≤ s n then
    if h2 : ∃ n, v ≤ (Classical.choose h) n then 1 / ((Nat.find h2 : ℝ) + 1) else 1
  else 1

lemma g_pos {W : Type*} [LinearOrder W] (w v : W) : 0 < g w v := by
  unfold g
  split_ifs <;> positivity

lemma g_le_one {W : Type*} [LinearOrder W] (w v : W) : g w v ≤ 1 := by
  unfold g
  split_ifs with h h2
  · rw [div_le_one (by positivity)]
    have : (0:ℝ) ≤ (Nat.find h2 : ℝ) := Nat.cast_nonneg _
    linarith
  · exact le_rfl
  · exact le_rfl

lemma g_small {W : Type*} [LinearOrder W] (w : W) (s : ℕ → W) (hs : StrictMono s)
    (hlt : ∀ n, s n < w) (hcof : ∀ u, u < w → ∃ n, u ≤ s n) (ε : ℝ) (hε : 0 < ε) :
    ∃ n, g w (s n) < ε := by
  have h : ∃ s : ℕ → W, StrictMono s ∧ (∀ n, s n < w) ∧ ∀ u, u < w → ∃ n, u ≤ s n :=
    ⟨s, hs, hlt, hcof⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  obtain ⟨ht1, ht2, ht3⟩ := Classical.choose_spec h
  obtain ⟨m, hm⟩ := hcof _ (ht2 N)
  refine ⟨m + 1, ?_⟩
  have h2 : ∃ n, s (m + 1) ≤ (Classical.choose h) n := ht3 _ (hlt (m + 1))
  have hfind : N < Nat.find h2 := by
    by_contra hcon
    push Not at hcon
    have h3 := Nat.find_spec h2
    have h4 : (Classical.choose h) (Nat.find h2) ≤ (Classical.choose h) N := ht1.monotone hcon
    have h5 : s m < s (m + 1) := hs (Nat.lt_succ_self m)
    exact absurd (lt_of_lt_of_le h5 (h3.trans (h4.trans hm))) (lt_irrefl _)
  unfold g
  rw [dif_pos h, dif_pos h2]
  calc 1 / ((Nat.find h2 : ℝ) + 1) ≤ 1 / ((N:ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        have : (N:ℝ) ≤ (Nat.find h2 : ℝ) := by exact_mod_cast hfind.le
        linarith
    _ < ε := hN

/-- The symmetric on `W × ℕ`. -/
noncomputable def d {W : Type*} [LinearOrder W] (p q : W × ℕ) : ℝ :=
  if p = q then 0
  else if p.1 = q.1 then 1 / (((max p.2 q.2 : ℕ) : ℝ) + 1)
  else if q.1 < p.1 then (1 / ((p.2:ℝ) + 1)) * min (g p.1 q.1) (1 / ((q.2:ℝ) + 1))
  else (1 / ((q.2:ℝ) + 1)) * min (g q.1 p.1) (1 / ((p.2:ℝ) + 1))

lemma d_pos {W : Type*} [LinearOrder W] (p q : W × ℕ) (h : p ≠ q) : 0 < d p q := by
  unfold d
  rw [if_neg h]
  split_ifs
  · positivity
  · exact mul_pos (by positivity) (lt_min (g_pos _ _) (by positivity))
  · exact mul_pos (by positivity) (lt_min (g_pos _ _) (by positivity))

lemma d_self {W : Type*} [LinearOrder W] (p : W × ℕ) : d p p = 0 := by
  unfold d
  rw [if_pos rfl]

lemma d_comm {W : Type*} [LinearOrder W] (p q : W × ℕ) : d p q = d q p := by
  by_cases h : p = q
  · rw [h]
  · have h' : ¬ q = p := fun e => h e.symm
    unfold d
    rw [if_neg h, if_neg h']
    by_cases h1 : p.1 = q.1
    · rw [if_pos h1, if_pos h1.symm, max_comm]
    · have h1' : ¬ q.1 = p.1 := fun e => h1 e.symm
      rw [if_neg h1, if_neg h1']
      by_cases h2 : q.1 < p.1
      · rw [if_pos h2, if_neg (not_lt.mpr h2.le)]
      · have h3 : p.1 < q.1 := lt_of_le_of_ne (not_lt.mp h2) h1
        rw [if_neg h2, if_pos h3]

lemma inv_le_one' (k : ℕ) : 1 / ((k:ℝ) + 1) ≤ 1 := by
  rw [div_le_one (by positivity)]
  have : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg _
  linarith

lemma d_le {W : Type*} [LinearOrder W] (p q : W × ℕ) (h : p ≠ q) :
    d p q ≤ 1 / ((q.2:ℝ) + 1) := by
  unfold d
  rw [if_neg h]
  split_ifs with h1 h2
  · apply one_div_le_one_div_of_le (by positivity)
    have : (q.2:ℝ) ≤ ((max p.2 q.2 : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
    linarith
  · have a1 : 1 / ((p.2:ℝ) + 1) ≤ 1 := inv_le_one' _
    have a2 : min (g p.1 q.1) (1 / ((q.2:ℝ) + 1)) ≤ 1 / ((q.2:ℝ) + 1) := min_le_right _ _
    have a3 : 0 ≤ min (g p.1 q.1) (1 / ((q.2:ℝ) + 1)) := le_min (g_pos _ _).le (by positivity)
    calc (1 / ((p.2:ℝ) + 1)) * min (g p.1 q.1) (1 / ((q.2:ℝ) + 1))
        ≤ 1 * min (g p.1 q.1) (1 / ((q.2:ℝ) + 1)) := mul_le_mul_of_nonneg_right a1 a3
      _ ≤ 1 / ((q.2:ℝ) + 1) := by rw [one_mul]; exact a2
  · have a2 : min (g q.1 p.1) (1 / ((p.2:ℝ) + 1)) ≤ 1 := (min_le_left _ _).trans (g_le_one _ _)
    have a0 : (0:ℝ) ≤ 1 / ((q.2:ℝ) + 1) := by positivity
    calc (1 / ((q.2:ℝ) + 1)) * min (g q.1 p.1) (1 / ((p.2:ℝ) + 1))
        ≤ (1 / ((q.2:ℝ) + 1)) * 1 := mul_le_mul_of_nonneg_left a2 a0
      _ = 1 / ((q.2:ℝ) + 1) := mul_one _

lemma d_le_g {W : Type*} [LinearOrder W] (p q : W × ℕ) (h : q.1 < p.1) :
    d p q ≤ g p.1 q.1 := by
  have h1 : ¬ p.1 = q.1 := fun e => by rw [e] at h; exact lt_irrefl _ h
  have hne : ¬ p = q := fun e => h1 (by rw [e])
  unfold d
  rw [if_neg hne, if_neg h1, if_pos h]
  have a1 : 1 / ((p.2:ℝ) + 1) ≤ 1 := inv_le_one' _
  have a3 : 0 ≤ min (g p.1 q.1) (1 / ((q.2:ℝ) + 1)) := le_min (g_pos _ _).le (by positivity)
  calc (1 / ((p.2:ℝ) + 1)) * min (g p.1 q.1) (1 / ((q.2:ℝ) + 1))
      ≤ 1 * min (g p.1 q.1) (1 / ((q.2:ℝ) + 1)) := mul_le_mul_of_nonneg_right a1 a3
    _ ≤ g p.1 q.1 := by rw [one_mul]; exact min_le_left _ _

/-- Every infinite proper subset of `W × ℕ` has a point outside it at distance zero from it. -/
lemma adherent {W : Type*} [LinearOrder W] [WellFoundedLT W] [OrderTop W]
    (F : Set (W × ℕ)) (hF : F.Infinite) (x₀ : W × ℕ) (hx₀ : x₀ ∉ F) :
    ∃ x, x ∉ F ∧ ∀ ε : ℝ, 0 < ε → ∃ y ∈ F, d x y < ε := by
  by_cases h : ∃ v : W, {j : ℕ | (v, j) ∈ F}.Infinite
  · obtain ⟨v, hv⟩ := h
    refine ⟨x₀, hx₀, fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    obtain ⟨j, hj, hNj⟩ := hv.exists_gt N
    refine ⟨(v, j), hj, ?_⟩
    have hne : x₀ ≠ (v, j) := fun e => hx₀ (e ▸ hj)
    calc d x₀ (v, j) ≤ 1 / ((j:ℝ) + 1) := d_le _ _ hne
      _ ≤ 1 / ((N:ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        have : (N:ℝ) ≤ (j:ℝ) := by exact_mod_cast hNj.le
        linarith
      _ < ε := hN
  · have hfin : ∀ v : W, {j : ℕ | (v, j) ∈ F}.Finite := fun v =>
      Set.not_infinite.mp (fun hv => h ⟨v, hv⟩)
    have hP : (Prod.fst '' F).Infinite := by
      intro hPfin
      apply hF
      have hsub : F ⊆ ⋃ v ∈ Prod.fst '' F, (fun j : ℕ => (v, j)) '' {j : ℕ | (v, j) ∈ F} := by
        rintro ⟨v, j⟩ hvj
        simp only [Set.mem_iUnion]
        exact ⟨v, ⟨(v, j), hvj, rfl⟩, j, hvj, rfl⟩
      exact (Set.Finite.biUnion hPfin (fun v _ => (hfin v).image _)).subset hsub
    obtain ⟨s, hs, hsP⟩ : ∃ s : ℕ → W, StrictMono s ∧ ∀ n, s n ∈ Prod.fst '' F := by
      let f : ℕ → W := fun n => ((Set.Infinite.natEmbedding _ hP) n : W)
      have hfinj : Function.Injective f := fun a b hab =>
        (Set.Infinite.natEmbedding _ hP).injective (Subtype.ext hab)
      obtain ⟨e, he | he⟩ := exists_increasing_or_nonincreasing_subseq (· < ·) f
      · exact ⟨fun n => f (e n), fun m n hmn => he m n hmn,
          fun n => (Set.Infinite.natEmbedding _ hP (e n)).2⟩
      · exfalso
        apply not_strictAnti_of_wellFoundedLT (fun n => f (e n))
        intro m n hmn
        have h1 := he m n hmn
        have h2 : f (e m) ≠ f (e n) := fun hh => by
          have := e.injective (hfinj hh)
          omega
        exact lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
    have hstop : ∀ n, s n < (⊤ : W) := fun n =>
      lt_of_lt_of_le (hs (Nat.lt_succ_self n)) le_top
    let S : Set W := {u | ∀ n, s n < u}
    have hSne : S.Nonempty := ⟨⊤, hstop⟩
    have hwS : ∀ n, s n < wellFounded_lt.min S hSne := wellFounded_lt.min_mem S hSne
    have hcof : ∀ u, u < wellFounded_lt.min S hSne → ∃ n, u ≤ s n := by
      intro u hu
      by_contra hcon
      push Not at hcon
      exact wellFounded_lt.not_lt_min S hcon hu
    obtain ⟨k, hk⟩ := (hfin (wellFounded_lt.min S hSne)).infinite_compl.nonempty
    refine ⟨(wellFounded_lt.min S hSne, k), hk, fun ε hε => ?_⟩
    obtain ⟨n, hn⟩ := g_small _ s hs hwS hcof ε hε
    obtain ⟨⟨v, j⟩, hy, hv⟩ := hsP n
    have hv' : v = s n := hv
    refine ⟨(v, j), hy, lt_of_le_of_lt (d_le_g (wellFounded_lt.min S hSne, k) (v, j) ?_) ?_⟩
    · rw [hv']; exact hwS n
    · rw [hv']; exact hn

/-- A symmetric with the adherence property induces the cofinite topology. -/
lemma key {X : Type*} (d : CofiniteTopology X → CofiniteTopology X → ℝ)
    (h0 : ∀ x y, d x y = 0 ↔ x = y) (hnn : ∀ x y, 0 ≤ d x y)
    (hadh : ∀ F : Set (CofiniteTopology X), F.Infinite → F ≠ Set.univ →
      ∃ x, x ∉ F ∧ ∀ ε : ℝ, 0 < ε → ∃ y ∈ F, d x y < ε)
    (U : Set (CofiniteTopology X)) :
    IsOpen U ↔ ∀ x ∈ U, ∃ ε : ℝ, 0 < ε ∧ {y | d x y < ε} ⊆ U := by
  rw [CofiniteTopology.isOpen_iff]
  constructor
  · intro hU x hx
    have hfin : Uᶜ.Finite := hU ⟨x, hx⟩
    rcases Set.eq_empty_or_nonempty Uᶜ with he | hne
    · refine ⟨1, one_pos, fun y _ => ?_⟩
      by_contra hy
      have hy' : y ∈ Uᶜ := hy
      rw [he] at hy'
      exact hy'
    · obtain ⟨a, ha, hmin⟩ := Set.exists_min_image Uᶜ (d x) hfin hne
      have hpos : 0 < d x a := by
        rcases (hnn x a).lt_or_eq with h | h
        · exact h
        · exfalso
          have hxa := (h0 x a).mp h.symm
          rw [hxa] at hx
          exact ha hx
      refine ⟨d x a, hpos, fun y hy => ?_⟩
      by_contra hyU
      exact absurd (hmin y hyU) (not_le.mpr hy)
  · intro hball hne
    by_contra hinf
    have hneu : Uᶜ ≠ Set.univ := by
      intro e
      obtain ⟨x, hx⟩ := hne
      have hx' : x ∈ Uᶜ := by rw [e]; trivial
      exact hx' hx
    obtain ⟨x, hx, hadhx⟩ := hadh _ hinf hneu
    have hxU : x ∈ U := Set.notMem_compl_iff.mp hx
    obtain ⟨ε, hε, hsub⟩ := hball x hxU
    obtain ⟨y, hy, hlt⟩ := hadhx ε hε
    exact hy (hsub hlt)

end OMA.MO501062

open OMA.MO501062 in
theorem OMA.solution : type_of% @OMA.S_mo_501062.main := by
  intro X
  rcases finite_or_infinite (CofiniteTopology X) with hfin | hinf
  · classical
    refine ⟨fun x y => if x = y then 0 else 1, ?_, ?_, ?_, ?_⟩
    · intro x y
      dsimp only
      split_ifs <;> norm_num
    · intro x y
      by_cases h : x = y <;> simp [h]
    · intro x y
      by_cases h : x = y
      · simp [h]
      · have h' : ¬ y = x := fun e => h e.symm
        simp [h, h']
    · intro U
      apply key
      · intro x y
        by_cases h : x = y <;> simp [h]
      · intro x y
        split_ifs <;> norm_num
      · intro F hF
        exact absurd (Set.toFinite F) hF
  · obtain ⟨lo, wf⟩ := exists_wellFoundedLT (CofiniteTopology X)
    have hcard : Cardinal.mk (CofiniteTopology X) =
        Cardinal.mk (WithTop (CofiniteTopology X) × ℕ) := by
      have h1 : Cardinal.mk (WithTop (CofiniteTopology X)) =
          Cardinal.mk (CofiniteTopology X) + 1 := Cardinal.mk_option
      rw [Cardinal.mk_prod, Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_uzero, h1,
        Cardinal.add_one_eq (Cardinal.aleph0_le_mk _),
        Cardinal.mul_aleph0_eq (Cardinal.aleph0_le_mk _)]
    obtain ⟨e⟩ := Cardinal.eq.mp hcard
    refine ⟨fun x y => d (e x) (e y), ?_, ?_, ?_, ?_⟩
    · intro x y
      dsimp only
      by_cases h : e x = e y
      · rw [h, d_self]
      · exact (d_pos _ _ h).le
    · intro x y
      dsimp only
      constructor
      · intro h
        by_contra hne
        have hne' : e x ≠ e y := fun hh => hne (e.injective hh)
        exact absurd h (d_pos _ _ hne').ne'
      · intro h
        rw [h, d_self]
    · intro x y
      exact d_comm _ _
    · intro U
      apply key
      · intro x y
        constructor
        · intro h
          by_contra hne
          have hne' : e x ≠ e y := fun hh => hne (e.injective hh)
          exact absurd h (d_pos _ _ hne').ne'
        · intro h
          rw [h, d_self]
      · intro x y
        by_cases h : e x = e y
        · rw [h, d_self]
        · exact (d_pos _ _ h).le
      · intro F hF hFne
        have hF' : (e '' F).Infinite := hF.image e.injective.injOn
        obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ ∉ F := by
          by_contra hcon
          push Not at hcon
          exact hFne (Set.eq_univ_of_forall hcon)
        have hx₀' : e x₀ ∉ e '' F := by
          rintro ⟨z, hz, hze⟩
          exact hx₀ (e.injective hze ▸ hz)
        obtain ⟨x, hx, hadhx⟩ := adherent (e '' F) hF' (e x₀) hx₀'
        refine ⟨e.symm x, ?_, fun ε hε => ?_⟩
        · intro hmem
          exact hx ⟨e.symm x, hmem, e.apply_symm_apply x⟩
        · obtain ⟨y, ⟨z, hz, rfl⟩, hlt⟩ := hadhx ε hε
          exact ⟨z, hz, by simpa using hlt⟩
