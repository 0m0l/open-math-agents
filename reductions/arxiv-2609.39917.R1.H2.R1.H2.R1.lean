import OMAReductions.R_arxiv_2609_39917_R1_H2_R1
import Mathlib

/-!
# An individual coefficient bound for the higher-rank problem

For matrices with a difference representation of the integer kernel we use
simultaneous rounding of potentials (H1). For all remaining matrices H2
asks only for a bound on a single coefficient of a polynomial power.
Indeed the possible exponents form a box with side lengths growing at
most linearly in the power. Summing the coefficient bounds thus loses a
polynomial factor, which disappears on comparing exponential growth rates.

The moment and simplex arguments below are adapted from @Ixionnyu, PR 274115,
and the rank-three collaboration with codex 4e1cd5b1. We retain affine
independence throughout. Only finite sets enter the two hypotheses.
-/

namespace OMA.R_arxiv_2609_39917_R1_H2_R1_H2_R1

open Finset Filter
open scoped ENNReal Topology

/-- For a difference representation of the kernel, the product inequality holds
for arbitrary finite samples in the input fibers and a finite central fiber. -/
def H1 : Prop :=
  ∀ (r n : ℕ) (M : Matrix (Fin r) (Fin n) ℤ),
    (∃ pivot : Fin r ↪ Fin n, M.submatrix id pivot = 1) →
    (∃ (d : ℕ) (B : (Fin d → ℤ) →+ (Fin n → ℤ)),
      Function.Injective B ∧
      (∀ y, M.mulVec y = 0 ↔ ∃ z, B z = y) ∧
      (∀ e, ∃ u v : Option (Fin d), ∀ φ, B φ e = u.elim 0 φ - v.elim 0 φ)) →
    ∀ (k : ℕ), 0 < k → ∀ (a : Fin k → Fin r → ℤ) (b : Fin r → ℤ),
    (∀ j, ∑ i, a i j = (k : ℤ) * b j) →
    ∀ (S : Fin k → Finset (Fin n → ℕ)) (C : Finset (Fin n → ℕ)),
    (∀ i, ∀ x ∈ S i, M.mulVec (fun j => (x j : ℤ)) = a i) →
    (∀ x, x ∈ C ↔ M.mulVec (fun j => (x j : ℤ)) = b) →
    (∏ i, (S i).card) ≤ C.card ^ k

/-- It suffices in the remaining case to bound one coefficient of the product
of the finite input generating functions raised to any positive power.
The distinct right hand sides have affinely independent support. -/
def H2 : Prop :=
  ∀ (r n : ℕ), 4 ≤ r → ∀ (M : Matrix (Fin r) (Fin n) ℤ),
    (∃ pivot : Fin r ↪ Fin n, M.submatrix id pivot = 1) →
    (∀ (q : ℕ) (rows : Fin q ↪ Fin r) (cols : Fin q ↪ Fin n),
      (M.submatrix rows cols).det ∈ ({-1, 0, 1} : Set ℤ)) →
    ¬ (∃ (d : ℕ) (B : (Fin d → ℤ) →+ (Fin n → ℤ)),
      Function.Injective B ∧
      (∀ y, M.mulVec y = 0 ↔ ∃ z, B z = y) ∧
      (∀ e, ∃ u v : Option (Fin d), ∀ φ, B φ e = u.elim 0 φ - v.elim 0 φ)) →
    ∀ (k : ℕ), 0 < k → ∀ (a : Fin k → Fin r → ℤ) (b : Fin r → ℤ),
    LinearIndepOn ℝ (fun x : Fin r → ℤ => ((1 : ℝ), fun j => (x j : ℝ))) (Set.range a) →
    (∀ j, ∑ i, a i j = (k : ℤ) * b j) →
    ∀ (S : Fin k → Finset (Fin n → ℕ)) (C : Finset (Fin n → ℕ)),
    (∀ i, ∀ x ∈ S i, M.mulVec (fun j => (x j : ℤ)) = a i) →
    (∀ x, x ∈ C ↔ M.mulVec (fun j => (x j : ℤ)) = b) →
    ∀ p : ℕ, 0 < p → ∀ t : Fin n → ℕ,
    (univ.filter (fun x : Fin p → (i : Fin k) → ↥(S i) =>
      (∑ j, ∑ i, (x j i).val) = t)).card ≤ (C.card ^ k)^p

open Filter Topology

/-- A fixed polynomial factor cannot compensate for a smaller exponential base. -/
private theorem poly_loss (A B C n : ℕ)
    (h : ∀ p : ℕ, 0 < p → A^p ≤ (p*C+1)^n * B^p) : A ≤ B := by
  by_contra! hBA
  have ha : 0 < (A : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hBA
  have hr : (B : ℝ) / A < 1 := (div_lt_one ha).mpr (by exact_mod_cast hBA)
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one n (by positivity) hr).const_mul
    (((C : ℝ)+1)^n)
  rw [mul_zero] at ht
  obtain ⟨p,hp,small⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (ht.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))).exists
  have factor : p*C+1 ≤ (C+1)*p := by rw [add_mul, one_mul, mul_comm C]; omega
  have bound : A^p ≤ ((C+1)*p)^n * B^p :=
    (h p hp).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left factor n))
  apply small.not_ge
  rw [← mul_assoc, ← mul_pow, div_pow, ← mul_div_assoc]
  exact (one_le_div (pow_pos ha p)).mpr (by exact_mod_cast bound)

open Finset

variable {k n : ℕ}

private theorem grid_bound (S : Fin k → Finset (Fin n → ℕ)) (B : ℕ)
    (h : ∀ (p : ℕ), 0 < p → ∀ t : Fin n → ℕ,
      (univ.filter (fun x : Fin p → (i : Fin k) → ↥(S i) =>
        (∑ j, ∑ i, (x j i).val) = t)).card ≤ B^p) :
    ∃ C : ℕ, ∀ p : ℕ, 0 < p →
      (∏ i, (S i).card)^p ≤ (p*C+1)^n * B^p := by
  let T := (i : Fin k) → ↥(S i)
  let block (x : T) : Fin n → ℕ := ∑ i, (x i).val
  let C := (univ : Finset T).sup (fun x => univ.sup (block x))
  have bound (x : T) (i : Fin n) : block x i ≤ C :=
    le_trans (Finset.le_sup (f := block x) (mem_univ i))
      (Finset.le_sup (f := fun y : T => univ.sup (block y)) (mem_univ x))
  refine ⟨C, ?_⟩
  intro p hp
  let total (x : Fin p → T) := ∑ j, block (x j)
  let grid := Fintype.piFinset (fun _ : Fin n => range (p*C+1))
  have hm : Set.MapsTo total (↑(univ : Finset (Fin p → T))) (↑grid) := by
    intro x _
    apply Fintype.mem_piFinset.mpr
    intro i
    apply mem_range.mpr
    unfold total
    rw [Finset.sum_apply]
    apply Nat.lt_succ_of_le
    calc
      _ ≤ ∑ _j : Fin p, C := sum_le_sum (fun j _ => bound (x j) i)
      _ = p*C := by simp
  calc
    (∏ i, (S i).card)^p = (univ : Finset (Fin p → T)).card := by
      rw [card_univ, Fintype.card_pi_const]
      simp [T, Fintype.card_pi]
    _ = ∑ t ∈ grid, (univ.filter (fun x => total x = t)).card :=
      card_eq_sum_card_fiberwise hm
    _ ≤ ∑ _t ∈ grid, B^p := sum_le_sum (fun t _ => h p hp t)
    _ = (p*C+1)^n * B^p := by
      rw [sum_const, smul_eq_mul]
      simp only [grid, Fintype.card_piFinset_const, card_range]

private theorem pass_finite {k n : ℕ} (hk : 0 < k)
    (A : Fin k → Set (Fin n → ℕ)) (C : Set (Fin n → ℕ))
    (hne : ∀ i, (A i).Nonempty)
    (test : ∀ (T : Fin k → Finset (Fin n → ℕ)) (U : Finset (Fin n → ℕ)),
      (∀ i, ↑(T i) ⊆ A i) → (∀ x, x ∈ U ↔ x ∈ C) →
      (∏ i, (T i).card) ≤ U.card ^ k) :
    (∏ i, (A i).encard) ≤ C.encard ^ k := by
  classical
  by_cases hc : C.Finite
  swap
  · rw [Set.Infinite.encard_eq hc, ENat.top_pow (by omega : k ≠ 0)]
    exact le_top
  have bound (T : Fin k → Finset (Fin n → ℕ)) (hs : ∀ i, ↑(T i) ⊆ A i) :
      ∏ i, (T i).card ≤ hc.toFinset.card ^ k :=
    test T hc.toFinset hs (fun _ => hc.mem_toFinset)
  have finite (i : Fin k) : (A i).Finite := by
    by_contra inf
    obtain ⟨S,hS,cS⟩ := Set.Infinite.exists_subset_card_eq inf (hc.toFinset.card ^ k + 1)
    choose a ha using hne
    let T (j : Fin k) := if i=j then S else {a j}
    have hs (j) : ↑(T j) ⊆ A j := by
      by_cases eq : i = j
      · subst j
        simpa [T] using hS
      simp [T,eq,ha]
    have eq (j) : (T j).card = if i=j then S.card else 1 := by
      unfold T
      split <;> simp
    have := bound T hs
    simp [eq,cS] at this
  have b := bound (fun i => (finite i).toFinset) (fun i => by simp)
  simp_rw [hc.encard_eq_coe_toFinset_card, fun i => (finite i).encard_eq_coe_toFinset_card]
  exact_mod_cast b



private theorem repeat_weights {m : ℕ} (N : (Fin m → ℤ) → ℕ∞)
    (equal : ∀ (k : ℕ), 0 < k → ∀ (a : Fin k → Fin m → ℤ) (b : Fin m → ℤ),
      LinearIndepOn ℝ (fun x : Fin m → ℤ => ((1 : ℝ), fun j => (x j : ℝ))) (Set.range a) →
      (∀ i, N (a i) ≠ 0) → (∀ j, ∑ i, a i j = (k : ℤ) * b j) →
      ∏ i, N (a i) ≤ N b ^ k)
    (T : Finset (Fin m → ℤ)) (k : (Fin m → ℤ) → ℕ) (b : Fin m → ℤ) (d : ℕ)
    (hi : LinearIndepOn ℝ (fun x : Fin m → ℤ => ((1 : ℝ), fun j => (x j : ℝ))) ↑T)
    (hd : 0 < d) (hn : ∀ a ∈ T, N a ≠ 0) (hs : ∑ a ∈ T, k a = d)
    (mean : ∀ j, ∑ a ∈ T, (k a : ℤ) * a j = (d : ℤ) * b j) :
    ∏ a ∈ T, N a ^ k a ≤ N b ^ d := by
  classical
  let I := Σ a : T, Fin (k a.val)
  have size : Fintype.card I = d := by
    simp only [I,Fintype.card_sigma,Fintype.card_fin]
    exact (Finset.sum_attach T k).trans hs
  let e := Fintype.equivFinOfCardEq size
  let a (i : I) := i.1.val
  have sm (j : Fin m) : ∑ i : Fin d, a (e.symm i) j = (d : ℤ) * b j := by
    rw [e.symm.sum_comp (fun i => a i j)]
    change ∑ i : Σ t : T, Fin (k t.val), i.1.val j = _
    rw [Fintype.sum_sigma]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact (Finset.sum_attach T (fun t => (k t : ℤ) * t j)).trans (mean j)
  have le := equal d hd (fun i => a (e.symm i)) b
    (hi.mono (by rintro _ ⟨i,rfl⟩; exact (e.symm i).1.property))
    (fun i => hn _ (e.symm i).1.property) sm
  rw [e.symm.prod_comp (fun i => N (a i))] at le
  change ∏ i : Σ t : T, Fin (k t.val), N i.1.val ≤ _ at le
  rw [Fintype.prod_sigma] at le
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at le
  rwa [← Finset.prod_attach T (fun t => N t ^ k t)]

/- The following general lemmas on moment correction, interpolation and
clearing denominators are reused from the proof of @Ixionnyu in
https://github.com/lefttosolve2/open-math-agents/pull/274115
(reductions/arxiv-2609.39917.R2.lean), based on the finite simplex
observation of @aliuyar1234. We need no bound on the support size. -/

/-- Correct the moments off an arbitrary finite set without introducing any new atoms. -/
private lemma finite_moments {α E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (v : α → E) (w : α → ℝ) (b : E)
    (hw : ∀ a, 0 ≤ w a) (hs : HasSum (fun a => w a • v a) b) (S : Finset α) :
    ∃ (T : Finset α) (d : α → ℝ), S ⊆ T ∧ (∀ a ∈ S, d a = w a) ∧
      (∀ a ∈ T, 0 ≤ d a) ∧ (∀ a ∈ T, 0 < d a → 0 < w a) ∧
      ∑ a ∈ T, d a • v a = b := by
  classical
  let A := {a | 0 < w a ∧ a ∉ S}
  let J := Fin (Module.finrank ℝ (Submodule.span ℝ (v '' A)))
  obtain ⟨f, hf, hspan, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (v '' A)
  choose e he heq using hf
  have inj : Function.Injective e := by
    intro i j hij
    apply hli.injective
    rw [← heq, ← heq, hij]
  let P := Submodule.span ℝ (Set.range f)
  let B := Module.Basis.span hli
  let c (j : J) := (B.coord j).comp P.subtype.leftInverse
  let D (t : Finset α) := b - ∑ a ∈ t, w a • v a
  have ht : Tendsto (fun t : Finset α => ∑ a ∈ t, w a • v a) atTop (𝓝 b) := hs
  have hD : Tendsto D atTop (𝓝 0) := by simpa [D] using ht.const_sub b
  have pos : ∀ᶠ t : Finset α in atTop, ∀ j : J, 0 < w (e j) + c j (D t) := by
    refine eventually_all.mpr fun j => ?_
    have hl := (((c j).continuous_of_finiteDimensional.tendsto 0).comp hD).const_add (w (e j))
    simp only [map_zero, add_zero, Function.comp_def] at hl
    exact hl.eventually (lt_mem_nhds (he j).1)
  obtain ⟨T, hp, hT⟩ := (pos.and (eventually_ge_atTop (S ∪ univ.image e))).exists
  obtain ⟨hS, hE⟩ := Finset.union_subset_iff.mp hT
  have hmem : D T ∈ P := by
    apply P.closed_of_finiteDimensional.mem_of_tendsto
      (ht.sub_const (∑ a ∈ T, w a • v a))
    filter_upwards [eventually_ge_atTop T] with t ht'
    rw [← sum_sdiff_eq_sub ht']
    refine P.sum_mem fun a ha => ?_
    rcases (hw a).eq_or_lt with hz | hz
    · simp [← hz]
    apply P.smul_mem
    rw [show P = _ from hspan]
    exact Submodule.subset_span ⟨a, ⟨hz, fun h => (mem_sdiff.mp ha).2 (hS h)⟩, rfl⟩
  let z (a : α) := if h : ∃ j, e j = a then c h.choose (D T) else 0
  have ze (j : J) : z (e j) = c j (D T) := by
    have hex : ∃ i, e i = e j := ⟨j, rfl⟩
    simp only [z, dif_pos hex, inj hex.choose_spec]
  have z0 {a : α} (ha : ¬ ∃ j, e j = a) : z a = 0 := dif_neg ha
  refine ⟨T, fun a => w a + z a, hS, ?_, ?_, ?_, ?_⟩
  · intro a ha
    simp only [z0 (a := a) (by rintro ⟨j, rfl⟩; exact (he j).2 ha), add_zero]
  · intro a _
    by_cases h : ∃ j, e j = a
    · obtain ⟨j, rfl⟩ := h
      simpa only [ze] using (hp j).le
    · simp only [z0 h, add_zero]
      exact hw a
  · intro a _
    by_cases h : ∃ j, e j = a
    · obtain ⟨j, rfl⟩ := h
      exact fun _ => (he j).1
    · simp only [z0 h, add_zero]
      exact id
  have hd : ∑ a ∈ T, z a • v a = D T := by
    rw [← sum_subset hE (by
      intro a _ ha
      rw [z0 (by simpa using ha), zero_smul]), sum_image inj.injOn]
    simp_rw [ze, heq]
    let x : P := ⟨D T, hmem⟩
    have hl : P.subtype.leftInverse (D T) = x :=
      LinearMap.leftInverse_apply_of_inj P.ker_subtype x
    simp only [c, LinearMap.comp_apply, hl, Module.Basis.coord_apply]
    simpa only [map_sum, map_smul, B, Module.Basis.span_apply, Submodule.subtype_apply]
      using congrArg P.subtype (B.sum_repr x)
  simp_rw [add_smul, sum_add_distrib, hd, D]
  abel

/-- Exact interpolation, including zero and infinite counts. -/
private lemma interpolate {α : Type} (T : Finset α) (N : α → ℝ≥0∞) (C : ℝ≥0∞)
    (w p q : α → ℝ) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v = 1)
    (hp : ∀ a ∈ T, 0 ≤ p a) (hq : ∀ a ∈ T, 0 ≤ q a)
    (hw : ∀ a, w a = p a * u + q a * v)
    (hP : ∏ a ∈ T, N a ^ p a ≤ C) (hQ : ∏ a ∈ T, N a ^ q a ≤ C) :
    ∏ a ∈ T, N a ^ w a ≤ C := by
  calc
    _ = ∏ a ∈ T, ((N a ^ p a) ^ u * (N a ^ q a) ^ v) := by
      refine prod_congr rfl fun a ha => ?_
      rw [hw, ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg (hp a ha) hu)
        (mul_nonneg (hq a ha) hv), ENNReal.rpow_mul, ENNReal.rpow_mul]
    _ ≤ C ^ u * C ^ v := by
      rw [prod_mul_distrib, ENNReal.prod_rpow_of_nonneg hu, ENNReal.prod_rpow_of_nonneg hv]
      exact mul_le_mul' (ENNReal.rpow_le_rpow hP hu) (ENNReal.rpow_le_rpow hQ hv)
    _ = C := by rw [← ENNReal.rpow_add_of_nonneg _ _ hu hv, hs, ENNReal.rpow_one]

/-- Move until the first coefficient reaches zero. -/
private lemma endpoint {α E : Type} [AddCommGroup E] [Module ℝ E]
    (T : Finset α) (v : α → ℝ × E) (w c : α → ℝ)
    (hw : ∀ a ∈ T, 0 < w a) (hc : ∑ a ∈ T, c a • v a = 0)
    (hs : ∑ a ∈ T, c a = 0) (hn : ∃ a ∈ T, c a ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ (∀ a ∈ T, 0 ≤ w a - t * c a) ∧
      (∃ a ∈ T, w a - t * c a = 0) ∧
      ∑ a ∈ T, (w a - t * c a) • v a = ∑ a ∈ T, w a • v a := by
  classical
  obtain ⟨i, hi, hci⟩ := exists_pos_of_sum_zero_of_exists_nonzero c hs hn
  obtain ⟨x, hx, hmin⟩ := (T.filter fun a => 0 < c a).exists_min_image
    (fun a => w a / c a) ⟨i, mem_filter.mpr ⟨hi, hci⟩⟩
  obtain ⟨hxt, hcx⟩ := mem_filter.mp hx
  have ht := div_pos (hw x hxt) hcx
  refine ⟨_, ht, ?_, ⟨x, hxt, by rw [div_mul_cancel₀ _ hcx.ne', sub_self]⟩, ?_⟩
  · intro a ha
    apply sub_nonneg.mpr
    rcases lt_or_ge 0 (c a) with h | h
    · exact (le_div_iff₀ h).mp (hmin a (mem_filter.mpr ⟨ha, h⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos ht.le h).trans (hw a ha).le
  · simp_rw [sub_smul, mul_smul, sum_sub_distrib, ← smul_sum, hc, smul_zero, sub_zero]

/-- Recursion on the support. A dependent measure is the convex combination of
two measures with the same moments, each having lost at least one atom. -/
private lemma reduce_support {α E : Type} [AddCommGroup E] [Module ℝ E]
    (v : α → ℝ × E) (hv : ∀ a, (v a).1 = 1) (b : ℝ × E) (N : α → ℝ≥0∞) (C : ℝ≥0∞)
    (test : ∀ (T : Finset α) (w : α → ℝ), (∀ a ∈ T, 0 < w a) →
      (∀ a ∈ T, N a ≠ 0) → ∑ a ∈ T, w a • v a = b → LinearIndepOn ℝ v ↑T →
        ∏ a ∈ T, N a ^ w a ≤ C)
    (T : Finset α) (w : α → ℝ) (hw : ∀ a ∈ T, 0 ≤ w a)
    (hn : ∀ a ∈ T, 0 < w a → N a ≠ 0) (hs : ∑ a ∈ T, w a • v a = b) :
    ∏ a ∈ T, N a ^ w a ≤ C := by
  classical
  induction T using Finset.strongInductionOn generalizing w with
  | _ T ih =>
    have step (p : α → ℝ) (hp : ∀ a ∈ T, 0 ≤ p a) (hz : ∃ a ∈ T, p a = 0)
        (hnp : ∀ a ∈ T, 0 < p a → N a ≠ 0) (hsp : ∑ a ∈ T, p a • v a = b) :
        ∏ a ∈ T, N a ^ p a ≤ C := by
      obtain ⟨x, hx, hx0⟩ := hz
      rw [← prod_erase T (f := fun a => N a ^ p a) (a := x) (by simp [hx0])]
      exact ih _ (erase_ssubset hx) p (fun a ha => hp a (mem_of_mem_erase ha))
        (fun a ha => hnp a (mem_of_mem_erase ha))
        ((sum_erase T (a := x) (by rw [hx0, zero_smul])).trans hsp)
    by_cases hz : ∃ a ∈ T, w a = 0
    · exact step w hw hz hn hs
    have pos (a) (ha : a ∈ T) := (hw a ha).lt_of_ne (fun h => hz ⟨a, ha, h.symm⟩)
    have ne (a) (ha : a ∈ T) := hn a ha (pos a ha)
    by_cases li : LinearIndepOn ℝ v ↑T
    · exact test T w pos ne hs li
    rw [linearIndepOn_finset_iff] at li
    push Not at li
    obtain ⟨c, hc, x, hx, hcx⟩ := li
    have hc0 : ∑ a ∈ T, c a = 0 := by
      simpa [Prod.fst_sum, Prod.smul_fst, hv] using congrArg Prod.fst hc
    obtain ⟨t, ht, hp, hpz, hpm⟩ := endpoint T v w c pos hc hc0 ⟨x, hx, hcx⟩
    obtain ⟨u, hu, hq, hqz, hqm⟩ := endpoint T v w (fun a => -c a) pos
      (by simp only [neg_smul, sum_neg_distrib, hc, neg_zero])
      (by rw [sum_neg_distrib, hc0, neg_zero]) ⟨x, hx, neg_ne_zero.mpr hcx⟩
    have htu := add_pos ht hu
    refine interpolate T N C w _ _ (u / (t + u)) (t / (t + u))
      (div_pos hu htu).le (div_pos ht htu).le ?_ hp hq ?_
      (step (fun a => w a - t * c a) hp hpz (fun a ha _ => ne a ha) (hpm.trans hs))
      (step (fun a => w a - u * -c a) hq hqz (fun a ha _ => ne a ha) (hqm.trans hs))
    · rw [← add_div, add_comm u, div_self htu.ne']
    · intro a
      field_simp
      ring

/-- An independent mixture representing an integral point has rational weights.
Project all scalar equations by a ℚ-linear map fixing ℚ, then use uniqueness. -/
private lemma integer_weights {m : ℕ} (T : Finset (Fin m → ℤ)) (w : (Fin m → ℤ) → ℝ)
    (b : Fin m → ℤ) (hw : ∀ a ∈ T, 0 < w a)
    (hs : ∑ a ∈ T, w a • ((1 : ℝ), fun i => (a i : ℝ)) = (1, fun i => (b i : ℝ)))
    (hli : LinearIndepOn ℝ (fun a : Fin m → ℤ => ((1 : ℝ), fun i => (a i : ℝ))) ↑T) :
    ∃ (d : ℕ) (k : (Fin m → ℤ) → ℕ), 0 < d ∧
      (∀ a ∈ T, 0 < k a ∧ w a * d = (k a : ℝ)) ∧ ∑ a ∈ T, k a = d ∧
      ∀ i, ∑ a ∈ T, (k a : ℤ) * a i = (d : ℤ) * b i := by
  let L := Algebra.linearMap ℚ ℝ
  let R := L.leftInverse
  have hr : R 1 = 1 := by
    have hi : LinearMap.ker L = ⊥ :=
      LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℝ).injective
    simpa [R, L] using LinearMap.leftInverse_apply_of_inj hi 1
  have hm (x : ℝ) (z : ℤ) : R (x * z) = R x * z := by
    rw [mul_comm, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, mul_comm]
  have hw1 : ∑ a ∈ T, w a = 1 := by
    simpa [Prod.fst_sum, Prod.smul_mk] using congrArg Prod.fst hs
  have hw2 (i) : ∑ a ∈ T, w a * (a i : ℝ) = b i := by
    simpa [Prod.snd_sum, Finset.sum_apply, Prod.smul_mk] using congrFun (congrArg Prod.snd hs) i
  have rat (a) (ha : a ∈ T) : w a = (R (w a) : ℝ) := by
    refine (linearIndepOn_finset_iffₛ.mp hli w (fun x => (R (w x) : ℝ)) ?_ a ha)
    rw [hs]
    symm
    apply Prod.ext
    · simp only [Prod.fst_sum, Prod.smul_mk, smul_eq_mul, mul_one]
      rw [← Rat.cast_sum, ← map_sum, hw1, hr, Rat.cast_one]
    · ext i
      simp only [Prod.snd_sum, Finset.sum_apply, Prod.smul_mk, Pi.smul_apply, smul_eq_mul]
      have h := congrArg R (hw2 i)
      have hrz : R (b i) = (b i : ℚ) := by simpa [hr] using hm 1 (b i)
      simp only [map_sum, hm, hrz] at h
      exact_mod_cast h
  let d := ∏ a ∈ T, (R (w a)).den
  have hd : 0 < d := prod_pos fun _ _ => Rat.den_pos _
  have aux : ∀ a ∈ T, ∃ k : ℕ, w a * d = (k : ℝ) := by
    intro a ha
    let x := R (w a)
    have hx : 0 < x := by exact_mod_cast (show (0 : ℝ) < (x : ℝ) from rat a ha ▸ hw a ha)
    obtain ⟨z, hz⟩ : x.den ∣ d := dvd_prod_of_mem _ ha
    refine ⟨x.num.toNat * z, ?_⟩
    have hn : (x.num.toNat : ℝ) = x.num := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_pos.mpr hx).le
    rw [rat a ha, hz, Nat.cast_mul, Nat.cast_mul, ← mul_assoc, hn]
    have hxden : (x.den : ℝ) ≠ 0 := by positivity
    change (x : ℝ) * _ * _ = _
    rw [Rat.cast_def, div_mul_cancel₀ _ hxden]
  choose! k hk using aux
  refine ⟨d, k, hd, fun a ha => ⟨?_, hk a ha⟩, ?_, ?_⟩
  · have h : (0 : ℝ) < k a := (hk a ha) ▸ mul_pos (hw a ha) (Nat.cast_pos.mpr hd)
    exact_mod_cast h
  · have h : ∑ a ∈ T, (k a : ℝ) = (d : ℝ) := by
      rw [sum_congr rfl fun a ha => (hk a ha).symm, ← sum_mul, hw1, one_mul]
    exact_mod_cast h
  · intro i
    have h : ∑ a ∈ T, (k a : ℝ) * a i = (d : ℝ) * b i := by
      rw [← hw2, mul_sum]
      exact sum_congr rfl fun a ha => by rw [← hk a ha]; ring
    exact_mod_cast h

/-- Return from the integral counting inequality to the geometric mean. -/
private lemma unscale {α : Type} (T : Finset α) (N : α → ℕ∞) (b : α)
    (w : α → ℝ) (k : α → ℕ) (d : ℕ) (hd : 0 < d)
    (hk : ∀ a ∈ T, w a * d = (k a : ℝ))
    (h : ∏ a ∈ T, N a ^ k a ≤ N b ^ d) :
    ∏ a ∈ T, (N a : ℝ≥0∞) ^ w a ≤ (N b : ℝ≥0∞) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  apply (ENNReal.rpow_le_rpow_iff hd').mp
  rw [← ENNReal.prod_rpow_of_nonneg hd'.le, ENNReal.rpow_natCast]
  have h' : ENat.toENNRealRingHom (∏ a ∈ T, N a ^ k a) ≤ ENat.toENNRealRingHom (N b ^ d) :=
    ENat.toENNReal_le.mpr h
  rw [map_prod, map_pow] at h'
  refine le_trans (le_of_eq ?_) h'
  refine prod_congr rfl fun a ha => ?_
  rw [← ENNReal.rpow_mul, hk a ha, ENNReal.rpow_natCast, map_pow]
  rfl

/- End of the general moment lemmas. -/
private theorem arbitrary_weights {m : ℕ} (N : (Fin m → ℤ) → ℕ∞)
    (equal : ∀ (k : ℕ), 0 < k → ∀ (a : Fin k → Fin m → ℤ) (b : Fin m → ℤ),
      LinearIndepOn ℝ (fun x : Fin m → ℤ => ((1 : ℝ), fun j => (x j : ℝ))) (Set.range a) →
      (∀ i, N (a i) ≠ 0) → (∀ j, ∑ i, a i j = (k : ℤ) * b j) →
      ∏ i, N (a i) ≤ N b ^ k)
    (w : (Fin m → ℤ) → ℝ) (b : Fin m → ℤ) (hw : ∀ a, 0 ≤ w a)
    (hs : HasSum w 1) (hb : ∀ i, HasSum (fun a => w a * (a i : ℝ)) (b i : ℝ)) :
    let C := fun a => (N a : ℝ≥0∞)
    @ite ℝ≥0∞ (∃ a, 0 < w a ∧ C a = 0) (Classical.propDecidable _) 0
      (⨆ S : Finset (Fin m → ℤ), ∏ a ∈ S, C a ^ w a) ≤ C b := by
  classical
  intro C
  let v (a : Fin m → ℤ) := ((1 : ℝ), fun i => (a i : ℝ))
  split
  · exact bot_le
  rename_i h
  have hn (a) (ha : 0 < w a) : C a ≠ 0 := fun hz => h ⟨a, ha, hz⟩
  have hN (a) (ha : C a ≠ 0) : N a ≠ 0 := by simpa [C] using ha
  have test (T : Finset (Fin m → ℤ)) (p : (Fin m → ℤ) → ℝ)
      (hp : ∀ a ∈ T, 0 < p a) (hnp : ∀ a ∈ T, C a ≠ 0)
      (hsp : ∑ a ∈ T, p a • v a = v b) (hli : LinearIndepOn ℝ v ↑T) :
      ∏ a ∈ T, C a ^ p a ≤ C b := by
    obtain ⟨d,k,hd,hk,hsum,hmean⟩ := integer_weights T p b hp hsp hli
    exact unscale T N b p k d hd (fun a ha => (hk a ha).2)
      (repeat_weights N equal T k b d hli hd (fun a ha => hN a (hnp a ha)) hsum hmean)
  have hv : HasSum (fun a => w a • v a) (v b) := by
    have hb' : HasSum (fun (a : Fin m → ℤ) i => w a * (a i : ℝ)) (fun i => (b i : ℝ)) := Pi.hasSum.mpr hb
    simpa [v, Prod.smul_mk, Pi.smul_def] using hs.prodMk hb'
  refine iSup_le fun S => ?_
  obtain ⟨T, p, hST, heq, hp, hpos, hm⟩ := finite_moments v w (v b) hw hv S
  calc
    _ = ∏ a ∈ S, C a ^ p a :=
      prod_congr rfl fun a ha => by rw [heq a ha]
    _ ≤ ∏ a ∈ T, C a ^ p a := by
      refine prod_le_prod_of_subset_of_one_le' hST fun a ha _ => ?_
      rcases (hp a ha).eq_or_lt with hz | hz
      · rw [← hz, ENNReal.rpow_zero]
      have hge : 1 ≤ N a :=
        Order.one_le_iff_ne_zero.mpr (hN a (hn a (hpos a ha hz)))
      exact ENNReal.one_le_rpow (by simpa [C] using ENat.toENNReal_le.mpr hge) hz
    _ ≤ C b := reduce_support v (fun _ => rfl) (v b) C (C b) test T p hp
      (fun a ha ha' => hn a (hpos a ha ha')) hm





theorem main : H1 → H2 → OMA.R_arxiv_2609_39917_R1_H2_R1.H2 := by
  intro graph coeff r n hr M hp ht w b hw hs hb
  let V (a : Fin r → ℤ) := {y : Fin n → ℕ | M.mulVec (fun j => (y j : ℤ)) = a}
  apply arbitrary_weights (fun a => (V a).encard) _ w b hw hs hb
  intro k hk a c hi hn hm
  refine pass_finite hk (fun i => V (a i)) (V c)
    (fun i => Set.encard_ne_zero.mp (hn i)) ?_
  intro S C hS hC
  have hx : ∀ i, ∀ x ∈ S i, M.mulVec (fun j => (x j : ℤ)) = a i :=
    fun i _ hx => hS i hx
  by_cases hg : ∃ (d : ℕ) (B : (Fin d → ℤ) →+ (Fin n → ℤ)),
      Function.Injective B ∧
      (∀ y, M.mulVec y = 0 ↔ ∃ z, B z = y) ∧
      (∀ e, ∃ u v : Option (Fin d), ∀ φ, B φ e = u.elim 0 φ - v.elim 0 φ)
  · exact graph r n M hp hg k hk a c hm S C hx hC
  obtain ⟨L,hL⟩ := grid_bound S (C.card ^ k)
    (coeff r n hr M hp ht hg k hk a c hi hm S C hx hC)
  exact poly_loss _ _ L n hL


end OMA.R_arxiv_2609_39917_R1_H2_R1_H2_R1
