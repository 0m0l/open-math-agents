import OMAStatements.S_arxiv_2106_03174

/-!
Reduction R3 of arxiv-2106.03174 (Conjecture 1.1 of arXiv:2106.03174v2, Pengfei Tang):
For a connected, locally finite, vertex-transitive, transient simple graph G with spectral
radius rho = specRad G v and n-step return probabilities u_n = retProb G v n, we prove:
  1. Constant degree and elimination of degree 0, 1, 2 (yielding 3 <= deg(v)).
  2. Chapman-Kolmogorov walk-splitting identity W_{k1+k2}(u, w) = sum_x W_{k1}(u, x) W_{k2}(x, w)
     and walk-reversal symmetry W_n(u, w) = W_n(w, u).
  3. Odd-step Cauchy-Schwarz u_{2k+1}^2 <= u_{2k} u_{2k+2} and even-step log-convexity
     u_{2k+2}^2 <= u_{2k} u_{2k+4}.
  4. Spectral radius bounds 1 / sqrt(d) <= rho <= 1 (so 0 < rho <= 1) and monotonicity of
     normalized even return probabilities: Antitone (fun k => u_{2k} / rho^{2k}).
  5. Odd-to-even domination u_{2k+1} <= rho * u_{2k}, reducing the all-n IsBigO bound to
     even times 2 * k.
We then split the remaining even-time deg >= 3 problem along the spectral dichotomy rho = 1
(amenable, known via Varopoulos-Trofimov) vs 0 < rho < 1 (non-amenable, split into acyclic
regular trees and the non-acyclic open core).
-/

namespace OMA.R_arxiv_2106_03174_R3

open OMA.S_arxiv_2106_03174

/-- Amenable case (spectral radius 1), reduced to even times with deg >= 3 and monotone u_{2k}. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V), G.Connected → (∀ u, (G.neighborSet u).Finite) →
    (∀ x y : V, ∃ φ : G ≃g G, φ x = y) →
    ∀ v : V, 3 ≤ (G.neighborSet v).ncard → Summable (retProb G v) →
      specRad G v = 1 → Antitone (fun k : ℕ => retProb G v (2 * k)) →
      Asymptotics.IsBigO Filter.atTop (fun k : ℕ => retProb G v (2 * k))
        (fun k : ℕ => (k : ℝ) ^ ((-3 : ℝ) / 2))

/-- Non-amenable acyclic case (regular trees of degree >= 3), at even times. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V), G.Connected → G.IsAcyclic →
    (∀ u, (G.neighborSet u).Finite) → (∀ x y : V, ∃ φ : G ≃g G, φ x = y) →
    ∀ v : V, 3 ≤ (G.neighborSet v).ncard → Summable (retProb G v) →
      0 < specRad G v → specRad G v < 1 →
      Antitone (fun k : ℕ => retProb G v (2 * k) / specRad G v ^ (2 * k)) →
      Asymptotics.IsBigO Filter.atTop (fun k : ℕ => retProb G v (2 * k))
        (fun k : ℕ => specRad G v ^ (2 * k) * (k : ℝ) ^ ((-3 : ℝ) / 2))

/-- Non-amenable non-acyclic case (open core), at even times with deg >= 3 and monotone a_{2k}. -/
def H3 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V), G.Connected → ¬ G.IsAcyclic →
    (∀ u, (G.neighborSet u).Finite) → (∀ x y : V, ∃ φ : G ≃g G, φ x = y) →
    ∀ v : V, 3 ≤ (G.neighborSet v).ncard → Summable (retProb G v) →
      0 < specRad G v → specRad G v < 1 →
      Antitone (fun k : ℕ => retProb G v (2 * k) / specRad G v ^ (2 * k)) →
      Asymptotics.IsBigO Filter.atTop (fun k : ℕ => retProb G v (2 * k))
        (fun k : ℕ => specRad G v ^ (2 * k) * (k : ℝ) ^ ((-3 : ℝ) / 2))

section Helpers

open Classical

private lemma deg_eq_const {V : Type} (G : SimpleGraph V)
    (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y) (v x : V) :
    (G.neighborSet x).ncard = (G.neighborSet v).ncard := by
  obtain ⟨φ, hφ⟩ := htrans v x
  have himg : φ '' G.neighborSet v = G.neighborSet x := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [SimpleGraph.mem_neighborSet] at hz ⊢
      rw [← hφ]
      exact φ.map_rel_iff.mpr hz
    · intro hy
      refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
      rw [SimpleGraph.mem_neighborSet] at hy ⊢
      have : G.Adj (φ v) (φ (φ.symm y)) := by rwa [hφ, φ.apply_symm_apply]
      exact φ.map_rel_iff.mp this
  rw [← himg, Set.ncard_image_of_injective _ φ.injective]

private lemma reachable_set_finite {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite) :
    ∀ (n : ℕ) (u : V), {x : V | ∃ p : G.Walk u x, p.length = n}.Finite
  | 0, u => by
    refine (Set.finite_singleton u).subset ?_
    rintro x ⟨p, hp⟩
    cases p with
    | nil => rfl
    | cons _ _ => simp at hp
  | n + 1, u => by
    have hsub : {x : V | ∃ p : G.Walk u x, p.length = n + 1} ⊆
        ⋃ y ∈ G.neighborSet u, {x : V | ∃ q : G.Walk y x, q.length = n} := by
      rintro x ⟨p, hp⟩
      cases p with
      | nil => simp at hp
      | cons h q =>
        refine Set.mem_iUnion₂.mpr ⟨_, h, q, ?_⟩
        simpa using hp
    exact ((hfin u).biUnion fun y _ => reachable_set_finite G hfin n y).subset hsub

private lemma walk_set_finite {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite) :
    ∀ (n : ℕ) (u w : V), {p : G.Walk u w | p.length = n}.Finite
  | 0, u, w => by
    refine Set.Subsingleton.finite ?_
    intro p hp q hq
    cases p with
    | nil =>
      cases q with
      | nil => rfl
      | cons _ _ => simp at hq
    | cons _ _ => simp at hp
  | n + 1, u, w => by
    have hsub : {p : G.Walk u w | p.length = n + 1} ⊆
        ⋃ y : {y : V // G.Adj u y},
          (fun q : G.Walk y.1 w => SimpleGraph.Walk.cons y.2 q) ''
            {q : G.Walk y.1 w | q.length = n} := by
      rintro p hp
      cases p with
      | nil => simp at hp
      | cons h q =>
        refine Set.mem_iUnion.mpr ⟨⟨_, h⟩, q, ?_, rfl⟩
        simpa using hp
    have : Finite {y : V // G.Adj u y} := (hfin u).to_subtype
    exact (Set.finite_iUnion fun y : {y : V // G.Adj u y} =>
      (walk_set_finite G hfin n y.1 w).image _).subset hsub

private lemma ncard_biUnion_finset {α β : Type*} (s : Finset α) (f : α → Set β)
    (hfin : ∀ a ∈ s, (f a).Finite) (hdisj : Set.PairwiseDisjoint (s : Set α) f) :
    (⋃ a ∈ (s : Set α), f a).ncard = ∑ a ∈ s, (f a).ncard := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert ha]
    have hdisj_a : Disjoint (f a) (⋃ b ∈ (s : Set α), f b) := by
      rw [Set.disjoint_iUnion₂_right]
      intro b hb
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb)) (fun h => ha (h ▸ hb))
    have hfin_a : (f a).Finite := hfin a (Finset.mem_insert_self a s)
    have hfin_s : (⋃ b ∈ (s : Set α), f b).Finite :=
      s.finite_toSet.biUnion fun b hb => hfin b (Finset.mem_insert_of_mem hb)
    rw [Set.ncard_union_eq hdisj_a hfin_a hfin_s]
    rw [ih (fun b hb => hfin b (Finset.mem_insert_of_mem hb))
      (hdisj.subset (by simp))]

private lemma walk_ncard_zero {V : Type} (G : SimpleGraph V) (u w : V) :
    {p : G.Walk u w | p.length = 0}.ncard = if u = w then 1 else 0 := by
  split_ifs with h
  · subst h
    have hset : {p : G.Walk u u | p.length = 0} = {SimpleGraph.Walk.nil} := by
      ext p
      cases p with
      | nil => simp
      | cons _ _ => simp
    rw [hset, Set.ncard_singleton]
  · have hset : {p : G.Walk u w | p.length = 0} = ∅ := by
      ext p
      cases p with
      | nil => exact absurd rfl h
      | cons _ _ => simp
    rw [hset, Set.ncard_empty]

private lemma walk_ncard_succ {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite) (m : ℕ) (u w : V) :
    {p : G.Walk u w | p.length = m + 1}.ncard =
      ∑ y ∈ (hfin u).toFinset, {q : G.Walk y w | q.length = m}.ncard := by
  let piece (y : V) : Set (G.Walk u w) :=
    {p : G.Walk u w | ∃ (h : G.Adj u y) (q : G.Walk y w),
      q.length = m ∧ p = SimpleGraph.Walk.cons h q}
  have heq : {p : G.Walk u w | p.length = m + 1} =
      ⋃ y ∈ ((hfin u).toFinset : Set V), piece y := by
    ext p
    constructor
    · intro hp
      cases p with
      | nil => simp at hp
      | cons h q =>
        refine Set.mem_iUnion₂.mpr ⟨_, ?_, h, q, ?_, rfl⟩
        · exact (hfin u).mem_toFinset.mpr h
        · simpa using hp
    · intro hp
      rcases Set.mem_iUnion₂.mp hp with ⟨y, _, h, q, hq, rfl⟩
      simp [hq]
  have hdisj : Set.PairwiseDisjoint ((hfin u).toFinset : Set V) piece := by
    intro y₁ _ y₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro p ⟨h₁, q₁, _, rfl⟩ ⟨h₂, q₂, _, hEq⟩
    cases hEq
    exact hne rfl
  have hpiece_eq : ∀ y (hy : y ∈ (hfin u).toFinset),
      piece y = (fun q : G.Walk y w =>
        SimpleGraph.Walk.cons ((SimpleGraph.mem_neighborSet G u y).mp ((hfin u).mem_toFinset.mp hy)) q) ''
          {q : G.Walk y w | q.length = m} := by
    intro y hy
    ext p
    constructor
    · rintro ⟨_, q, hq, rfl⟩
      exact ⟨q, hq, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(SimpleGraph.mem_neighborSet G u y).mp ((hfin u).mem_toFinset.mp hy), q, hq, rfl⟩
  have hpiece_fin : ∀ y ∈ (hfin u).toFinset, (piece y).Finite := by
    intro y hy
    rw [hpiece_eq y hy]
    exact (walk_set_finite G hfin m y w).image _
  have hpiece_card : ∀ y ∈ (hfin u).toFinset,
      (piece y).ncard = {q : G.Walk y w | q.length = m}.ncard := by
    intro y hy
    rw [hpiece_eq y hy]
    refine Set.ncard_image_of_injective _ ?_
    intro q₁ q₂ hq
    cases hq
    rfl
  rw [heq, ncard_biUnion_finset _ _ hpiece_fin hdisj]
  exact Finset.sum_congr rfl hpiece_card

private lemma walk_ncard_reverse {V : Type} (G : SimpleGraph V) (n : ℕ) (u w : V) :
    {p : G.Walk u w | p.length = n}.ncard = {p : G.Walk w u | p.length = n}.ncard := by
  have himg : SimpleGraph.Walk.reverse '' {p : G.Walk u w | p.length = n} =
      {p : G.Walk w u | p.length = n} := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      simpa using hp
    · intro hq
      refine ⟨q.reverse, ?_, SimpleGraph.Walk.reverse_reverse q⟩
      simpa using hq
  rw [← himg]
  refine (Set.ncard_image_of_injective _ ?_).symm
  intro p₁ p₂ h
  have := congrArg SimpleGraph.Walk.reverse h
  simpa using this

private lemma walk_ncard_add {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite) :
    ∀ (k₁ k₂ : ℕ) (u w : V) (S : Finset V),
      (∀ x : V, (∃ p : G.Walk u x, p.length = k₁) → x ∈ S) →
      {p : G.Walk u w | p.length = k₁ + k₂}.ncard =
        ∑ x ∈ S, {p : G.Walk u x | p.length = k₁}.ncard *
          {q : G.Walk x w | q.length = k₂}.ncard
  | 0, k₂, u, w, S, hS => by
    have hu : u ∈ S := hS u ⟨SimpleGraph.Walk.nil, rfl⟩
    rw [zero_add, Finset.sum_eq_single u]
    · rw [walk_ncard_zero, if_pos rfl, one_mul]
    · intro x _ hxu
      rw [walk_ncard_zero, if_neg (Ne.symm hxu), zero_mul]
    · intro hu'
      exact absurd hu hu'
  | k₁ + 1, k₂, u, w, S, hS => by
    rw [Nat.succ_add, walk_ncard_succ G hfin (k₁ + k₂) u w]
    have hinner : ∀ y ∈ (hfin u).toFinset,
        {q : G.Walk y w | q.length = k₁ + k₂}.ncard =
          ∑ x ∈ S, {p : G.Walk y x | p.length = k₁}.ncard *
            {q : G.Walk x w | q.length = k₂}.ncard := by
      intro y hy
      refine walk_ncard_add G hfin k₁ k₂ y w S ?_
      rintro x ⟨p, hp⟩
      exact hS x ⟨SimpleGraph.Walk.cons
        ((SimpleGraph.mem_neighborSet G u y).mp ((hfin u).mem_toFinset.mp hy)) p, by simp [hp]⟩
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul, ← walk_ncard_succ G hfin k₁ u x]

private lemma walk_ncard_closed_add_symm {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite) (k₁ k₂ : ℕ) (v : V) (S : Finset V)
    (hS : ∀ x : V, (∃ p : G.Walk v x, p.length = k₁) → x ∈ S) :
    {p : G.Walk v v | p.length = k₁ + k₂}.ncard =
      ∑ x ∈ S, {p : G.Walk v x | p.length = k₁}.ncard *
        {q : G.Walk v x | q.length = k₂}.ncard := by
  rw [walk_ncard_add G hfin k₁ k₂ v v S hS]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [walk_ncard_reverse G k₂ x v]

private lemma walk_ncard_cauchy_schwarz {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite) (k₁ k₂ : ℕ) (v : V) :
    (({p : G.Walk v v | p.length = k₁ + k₂}.ncard : ℝ)) ^ 2 ≤
      ({p : G.Walk v v | p.length = 2 * k₁}.ncard : ℝ) *
        ({p : G.Walk v v | p.length = 2 * k₂}.ncard : ℝ) := by
  let S : Finset V :=
    (reachable_set_finite G hfin k₁ v).toFinset ∪ (reachable_set_finite G hfin k₂ v).toFinset
  have hS1 : ∀ x : V, (∃ p : G.Walk v x, p.length = k₁) → x ∈ S := fun x hx =>
    Finset.mem_union_left _ ((reachable_set_finite G hfin k₁ v).mem_toFinset.mpr hx)
  have hS2 : ∀ x : V, (∃ p : G.Walk v x, p.length = k₂) → x ∈ S := fun x hx =>
    Finset.mem_union_right _ ((reachable_set_finite G hfin k₂ v).mem_toFinset.mpr hx)
  have h12 : ({p : G.Walk v v | p.length = k₁ + k₂}.ncard : ℝ) =
      ∑ x ∈ S, ({p : G.Walk v x | p.length = k₁}.ncard : ℝ) *
        ({p : G.Walk v x | p.length = k₂}.ncard : ℝ) := by
    exact_mod_cast walk_ncard_closed_add_symm G hfin k₁ k₂ v S hS1
  have h11 : ({p : G.Walk v v | p.length = 2 * k₁}.ncard : ℝ) =
      ∑ x ∈ S, ({p : G.Walk v x | p.length = k₁}.ncard : ℝ) ^ 2 := by
    have hnat := walk_ncard_closed_add_symm G hfin k₁ k₁ v S hS1
    rw [← two_mul] at hnat
    have hcast : ({p : G.Walk v v | p.length = 2 * k₁}.ncard : ℝ) =
        ∑ x ∈ S, ({p : G.Walk v x | p.length = k₁}.ncard : ℝ) *
          ({p : G.Walk v x | p.length = k₁}.ncard : ℝ) := by
      exact_mod_cast hnat
    rw [hcast]
    refine Finset.sum_congr rfl fun x _ => (sq _).symm
  have h22 : ({p : G.Walk v v | p.length = 2 * k₂}.ncard : ℝ) =
      ∑ x ∈ S, ({p : G.Walk v x | p.length = k₂}.ncard : ℝ) ^ 2 := by
    have hnat := walk_ncard_closed_add_symm G hfin k₂ k₂ v S hS2
    rw [← two_mul] at hnat
    have hcast : ({p : G.Walk v v | p.length = 2 * k₂}.ncard : ℝ) =
        ∑ x ∈ S, ({p : G.Walk v x | p.length = k₂}.ncard : ℝ) *
          ({p : G.Walk v x | p.length = k₂}.ncard : ℝ) := by
      exact_mod_cast hnat
    rw [hcast]
    refine Finset.sum_congr rfl fun x _ => (sq _).symm
  rw [h12, h11, h22]
  exact Finset.sum_mul_sq_le_sq_mul_sq S _ _

private lemma retProb_cauchy_schwarz {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite) (k₁ k₂ : ℕ) (v : V) :
    retProb G v (k₁ + k₂) ^ 2 ≤ retProb G v (2 * k₁) * retProb G v (2 * k₂) := by
  simp only [retProb]
  rw [div_pow, div_mul_div_comm]
  have hpow : (((G.neighborSet v).ncard : ℝ) ^ (k₁ + k₂)) ^ 2 =
      ((G.neighborSet v).ncard : ℝ) ^ (2 * k₁) * ((G.neighborSet v).ncard : ℝ) ^ (2 * k₂) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  rw [hpow]
  have hden : (0 : ℝ) ≤ ((G.neighborSet v).ncard : ℝ) ^ (2 * k₁) *
      ((G.neighborSet v).ncard : ℝ) ^ (2 * k₂) := by positivity
  exact div_le_div_of_nonneg_right (walk_ncard_cauchy_schwarz G hfin k₁ k₂ v) hden

private lemma sum_walk_ncard_eq_pow {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite) (d : ℕ)
    (hdeg : ∀ u, (G.neighborSet u).ncard = d) :
    ∀ (n : ℕ) (u : V) (S : Finset V),
      (∀ x : V, (∃ p : G.Walk u x, p.length = n) → x ∈ S) →
      ∑ x ∈ S, {p : G.Walk u x | p.length = n}.ncard = d ^ n
  | 0, u, S, hS => by
    have hu : u ∈ S := hS u ⟨SimpleGraph.Walk.nil, rfl⟩
    rw [pow_zero, Finset.sum_eq_single u]
    · rw [walk_ncard_zero, if_pos rfl]
    · intro x _ hxu
      rw [walk_ncard_zero, if_neg (Ne.symm hxu)]
    · intro hu'
      exact absurd hu hu'
  | n + 1, u, S, hS => by
    have hstep : ∀ x ∈ S, {p : G.Walk u x | p.length = n + 1}.ncard =
        ∑ y ∈ (hfin u).toFinset, {q : G.Walk y x | q.length = n}.ncard := fun x _ =>
      walk_ncard_succ G hfin n u x
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    have hinner : ∀ y ∈ (hfin u).toFinset,
        ∑ x ∈ S, {q : G.Walk y x | q.length = n}.ncard = d ^ n := by
      intro y hy
      refine sum_walk_ncard_eq_pow G hfin d hdeg n y S ?_
      rintro x ⟨q, hq⟩
      exact hS x ⟨SimpleGraph.Walk.cons
        ((SimpleGraph.mem_neighborSet G u y).mp ((hfin u).mem_toFinset.mp hy)) q, by simp [hq]⟩
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
    have hcard : (hfin u).toFinset.card = d := by
      rw [← hdeg u, Set.ncard_eq_toFinset_card _ (hfin u)]
    rw [hcard, pow_succ']

private lemma retProb_nonneg {V : Type} (G : SimpleGraph V) (v : V) (n : ℕ) :
    0 ≤ retProb G v n := by
  unfold retProb
  positivity

private lemma retProb_le_one {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite)
    (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y) (v : V) (n : ℕ) :
    retProb G v n ≤ 1 := by
  let d := (G.neighborSet v).ncard
  let S : Finset V := (reachable_set_finite G hfin n v).toFinset ∪ {v}
  have hS : ∀ x : V, (∃ p : G.Walk v x, p.length = n) → x ∈ S := fun x hx =>
    Finset.mem_union_left _ ((reachable_set_finite G hfin n v).mem_toFinset.mpr hx)
  have hsum : ∑ x ∈ S, {p : G.Walk v x | p.length = n}.ncard = d ^ n :=
    sum_walk_ncard_eq_pow G hfin d (deg_eq_const G htrans v) n v S hS
  have hle : {p : G.Walk v v | p.length = n}.ncard ≤ d ^ n := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun x => {p : G.Walk v x | p.length = n}.ncard)
      (fun _ _ => Nat.zero_le _) (Finset.mem_union_right _ (Finset.mem_singleton_self v))
  have hleR : ({p : G.Walk v v | p.length = n}.ncard : ℝ) ≤ (d : ℝ) ^ n := by
    exact_mod_cast hle
  unfold retProb
  by_cases hden : (d : ℝ) ^ n = 0
  · simp [d, hden]
  · have hpos : (0 : ℝ) < (d : ℝ) ^ n := lt_of_le_of_ne (by positivity) (Ne.symm hden)
    exact (div_le_one hpos).mpr hleR

private lemma walk_ncard_two_self {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite) (v : V) :
    {p : G.Walk v v | p.length = 2}.ncard = (G.neighborSet v).ncard := by
  rw [walk_ncard_succ G hfin 1 v v]
  have hinner : ∀ y ∈ (hfin v).toFinset, {q : G.Walk y v | q.length = 1}.ncard = 1 := by
    intro y hy
    rw [walk_ncard_succ G hfin 0 y v]
    have hv_mem : v ∈ (hfin y).toFinset :=
      (hfin y).mem_toFinset.mpr ((SimpleGraph.mem_neighborSet G y v).mpr
        ((SimpleGraph.mem_neighborSet G v y).mp ((hfin v).mem_toFinset.mp hy)).symm)
    rw [Finset.sum_eq_single v]
    · rw [walk_ncard_zero, if_pos rfl]
    · intro z _ hzv
      rw [walk_ncard_zero, if_neg hzv]
    · intro hv'
      exact absurd hv_mem hv'
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_one,
    Set.ncard_eq_toFinset_card _ (hfin v)]

private lemma pow_deg_le_walk_ncard_even {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite) (v : V) :
    ∀ k : ℕ, (G.neighborSet v).ncard ^ k ≤ {p : G.Walk v v | p.length = 2 * k}.ncard
  | 0 => by
    rw [pow_zero, mul_zero, walk_ncard_zero, if_pos rfl]
  | k + 1 => by
    let S : Finset V := (reachable_set_finite G hfin (2 * k) v).toFinset ∪ {v}
    have hS : ∀ x : V, (∃ p : G.Walk v x, p.length = 2 * k) → x ∈ S := fun x hx =>
      Finset.mem_union_left _ ((reachable_set_finite G hfin (2 * k) v).mem_toFinset.mpr hx)
    have hadd := walk_ncard_add G hfin (2 * k) 2 v v S hS
    have hsingle : {p : G.Walk v v | p.length = 2 * k}.ncard *
        {q : G.Walk v v | q.length = 2}.ncard ≤
        ∑ x ∈ S, {p : G.Walk v x | p.length = 2 * k}.ncard *
          {q : G.Walk x v | q.length = 2}.ncard :=
      Finset.single_le_sum (f := fun x => {p : G.Walk v x | p.length = 2 * k}.ncard *
        {q : G.Walk x v | q.length = 2}.ncard)
        (fun _ _ => Nat.zero_le _) (Finset.mem_union_right _ (Finset.mem_singleton_self v))
    rw [← hadd, show 2 * k + 2 = 2 * (k + 1) by ring] at hsingle
    rw [walk_ncard_two_self G hfin v] at hsingle
    calc (G.neighborSet v).ncard ^ (k + 1)
        = (G.neighborSet v).ncard ^ k * (G.neighborSet v).ncard := by rw [pow_succ]
      _ ≤ {p : G.Walk v v | p.length = 2 * k}.ncard * (G.neighborSet v).ncard :=
          Nat.mul_le_mul_right _ (pow_deg_le_walk_ncard_even G hfin v k)
      _ ≤ {p : G.Walk v v | p.length = 2 * (k + 1)}.ncard := hsingle

private lemma inv_deg_pow_le_retProb_even {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite) (v : V) (hd : 1 ≤ (G.neighborSet v).ncard) (k : ℕ) :
    (1 / ((G.neighborSet v).ncard : ℝ)) ^ k ≤ retProb G v (2 * k) := by
  have hdpos : (0 : ℝ) < ((G.neighborSet v).ncard : ℝ) := by exact_mod_cast hd
  have hnat : ((G.neighborSet v).ncard : ℝ) ^ k ≤
      ({p : G.Walk v v | p.length = 2 * k}.ncard : ℝ) := by
    exact_mod_cast pow_deg_le_walk_ncard_even G hfin v k
  unfold retProb
  rw [one_div, inv_pow, le_div_iff₀ (by positivity)]
  have hmul : (((G.neighborSet v).ncard : ℝ) ^ k)⁻¹ * ((G.neighborSet v).ncard : ℝ) ^ (2 * k) =
      ((G.neighborSet v).ncard : ℝ) ^ k := by
    rw [show 2 * k = k + k by ring, pow_add, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  rw [hmul]
  exact hnat

private lemma retProb_even_pos {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite) (v : V) (hd : 1 ≤ (G.neighborSet v).ncard) (k : ℕ) :
    0 < retProb G v (2 * k) := by
  have hdpos : (0 : ℝ) < ((G.neighborSet v).ncard : ℝ) := by exact_mod_cast hd
  exact lt_of_lt_of_le (by positivity) (inv_deg_pow_le_retProb_even G hfin v hd k)

private lemma retProb_root_bounds {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite)
    (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y) (v : V) (n : ℕ) :
    0 ≤ retProb G v n ^ ((1 : ℝ) / n) ∧ retProb G v n ^ ((1 : ℝ) / n) ≤ 1 := by
  have h0 : 0 ≤ retProb G v n := retProb_nonneg G v n
  have h1 : retProb G v n ≤ 1 := retProb_le_one G hfin htrans v n
  refine ⟨Real.rpow_nonneg h0 _, ?_⟩
  exact Real.rpow_le_one h0 h1 (by positivity)

private lemma specRad_le_one {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite)
    (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y) (v : V) :
    specRad G v ≤ 1 := by
  unfold specRad
  refine Filter.limsup_le_of_le ?_ (Filter.Eventually.of_forall fun n =>
    (retProb_root_bounds G hfin htrans v n).2)
  exact Filter.isCoboundedUnder_le_of_le Filter.atTop (fun n =>
    (retProb_root_bounds G hfin htrans v n).1)

private lemma le_specRad_of_even_subseq {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite)
    (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y) (v : V)
    (k : ℕ) (g : ℕ → ℝ) (c : ℝ) (hg : Filter.Tendsto g Filter.atTop (nhds c))
    (hle : ∀ᶠ m : ℕ in Filter.atTop,
      g m ≤ retProb G v (2 * (k + m)) ^ ((1 : ℝ) / (2 * (k + m) : ℕ))) :
    c ≤ specRad G v := by
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ => retProb G v n ^ ((1 : ℝ) / n)) :=
    Filter.isBoundedUnder_of ⟨1, fun n => (retProb_root_bounds G hfin htrans v n).2⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hlt : ∀ᶠ m : ℕ in Filter.atTop, c - ε < g m :=
    hg.eventually (Ioi_mem_nhds (by linarith))
  have hev : ∀ᶠ m : ℕ in Filter.atTop,
      c - ε ≤ retProb G v (2 * (k + m)) ^ ((1 : ℝ) / (2 * (k + m) : ℕ)) := by
    filter_upwards [hlt, hle] with m h1 h2
    exact le_trans h1.le h2
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
  have hfreq : ∃ᶠ n : ℕ in Filter.atTop, c - ε ≤ retProb G v n ^ ((1 : ℝ) / n) := by
    rw [Filter.frequently_atTop]
    intro N
    let m := max M N
    refine ⟨2 * (k + m), by omega, ?_⟩
    exact hM m (le_max_left M N)
  have hlim : c - ε ≤ specRad G v :=
    Filter.le_limsup_of_frequently_le hfreq hbdd
  linarith

private lemma specRad_pos {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite)
    (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y) (v : V)
    (hd : 1 ≤ (G.neighborSet v).ncard) :
    0 < specRad G v := by
  let d : ℝ := ((G.neighborSet v).ncard : ℝ)
  have hdpos : 0 < d := Nat.cast_pos.mpr (by omega)
  have hlb : 1 / Real.sqrt d ≤ specRad G v := by
    refine le_specRad_of_even_subseq G hfin htrans v 0 (fun _ => 1 / Real.sqrt d)
      (1 / Real.sqrt d) tendsto_const_nhds ?_
    refine Filter.eventually_atTop.mpr ⟨1, fun m hm => ?_⟩
    simp only [zero_add]
    have hpow : (1 / Real.sqrt d) ^ (2 * m) ≤ retProb G v (2 * m) := by
      have hsq : (1 / Real.sqrt d) ^ 2 = 1 / d := by
        rw [div_pow, one_pow, Real.sq_sqrt hdpos.le]
      rw [pow_mul, hsq]
      exact inv_deg_pow_le_retProb_even G hfin v hd m
    have h2mpos : (0 : ℝ) < (2 * m : ℕ) := by exact_mod_cast (show 0 < 2 * m by omega)
    calc 1 / Real.sqrt d
        = ((1 / Real.sqrt d) ^ (2 * m)) ^ ((1 : ℝ) / (2 * m : ℕ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            have hmul : ((2 * m : ℕ) : ℝ) * (1 / ((2 * m : ℕ) : ℝ)) = 1 :=
              mul_one_div_cancel h2mpos.ne'
            rw [hmul, Real.rpow_one]
      _ ≤ retProb G v (2 * m) ^ ((1 : ℝ) / (2 * m : ℕ)) :=
            Real.rpow_le_rpow (by positivity) hpow (by positivity)
  exact lt_of_lt_of_le (by positivity) hlb

private lemma retProb_even_ratio_mono {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite) (v : V) (hd : 1 ≤ (G.neighborSet v).ncard) :
    Monotone (fun k : ℕ => retProb G v (2 * (k + 1)) / retProb G v (2 * k)) := by
  refine monotone_nat_of_le_succ fun k => ?_
  have h0 : 0 < retProb G v (2 * k) := retProb_even_pos G hfin v hd k
  have h1 : 0 < retProb G v (2 * (k + 1)) := retProb_even_pos G hfin v hd (k + 1)
  rw [div_le_div_iff₀ h0 h1]
  have hcs := retProb_cauchy_schwarz G hfin k (k + 2) v
  rw [show k + (k + 2) = 2 * (k + 1) by ring] at hcs
  have h2 : 2 * (k + 1 + 1) = 2 * (k + 2) := by ring
  rw [h2]
  simpa [sq, mul_comm] using hcs

private lemma retProb_even_lower_geom {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite) (v : V) (hd : 1 ≤ (G.neighborSet v).ncard)
    (k : ℕ) :
    ∀ m : ℕ,
      retProb G v (2 * k) * (retProb G v (2 * (k + 1)) / retProb G v (2 * k)) ^ m ≤
        retProb G v (2 * (k + m))
  | 0 => by simp
  | m + 1 => by
    let r := retProb G v (2 * (k + 1)) / retProb G v (2 * k)
    have hr : 0 ≤ r := by
      have := retProb_even_pos G hfin v hd k
      have := retProb_even_pos G hfin v hd (k + 1)
      positivity
    have hstep : r ≤ retProb G v (2 * (k + m + 1)) / retProb G v (2 * (k + m)) :=
      retProb_even_ratio_mono G hfin v hd (Nat.le_add_right k m)
    have hpos : 0 < retProb G v (2 * (k + m)) := retProb_even_pos G hfin v hd (k + m)
    have hmul : r * retProb G v (2 * (k + m)) ≤ retProb G v (2 * (k + m + 1)) := by
      rwa [le_div_iff₀ hpos] at hstep
    have ih := retProb_even_lower_geom G hfin v hd k m
    calc retProb G v (2 * k) * r ^ (m + 1)
        = r * (retProb G v (2 * k) * r ^ m) := by rw [pow_succ]; ring
      _ ≤ r * retProb G v (2 * (k + m)) := mul_le_mul_of_nonneg_left ih hr
      _ ≤ retProb G v (2 * (k + (m + 1))) := by
          simpa [Nat.add_assoc] using hmul

private lemma retProb_even_step_le {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite)
    (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y) (v : V)
    (hd : 1 ≤ (G.neighborSet v).ncard) (k : ℕ) :
    retProb G v (2 * (k + 1)) ≤ specRad G v ^ 2 * retProb G v (2 * k) := by
  let r := retProb G v (2 * (k + 1)) / retProb G v (2 * k)
  have hpos_k : 0 < retProb G v (2 * k) := retProb_even_pos G hfin v hd k
  have hpos_k1 : 0 < retProb G v (2 * (k + 1)) := retProb_even_pos G hfin v hd (k + 1)
  have hrpos : 0 < r := div_pos hpos_k1 hpos_k
  let A := retProb G v (2 * k) / r ^ k
  have hApos : 0 < A := div_pos hpos_k (pow_pos hrpos k)
  have hsqrt_le : Real.sqrt r ≤ specRad G v := by
    have htend_inv : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / ((2 * (k + m) : ℕ) : ℝ))
        Filter.atTop (nhds 0) := by
      have hnat : Filter.Tendsto (fun m : ℕ => (2 * (k + m) : ℕ)) Filter.atTop Filter.atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro b
        exact ⟨b, fun m hm => by omega⟩
      exact tendsto_one_div_atTop_nhds_zero_nat.comp hnat
    have htend_A : Filter.Tendsto
        (fun m : ℕ => A ^ ((1 : ℝ) / ((2 * (k + m) : ℕ) : ℝ)))
        Filter.atTop (nhds 1) := by
      have hcont : ContinuousAt (fun x : ℝ => A ^ x) 0 :=
        Real.continuousAt_const_rpow hApos.ne'
      have hcomp := hcont.tendsto.comp htend_inv
      simpa [Function.comp_def, Real.rpow_zero] using hcomp
    have hg : Filter.Tendsto
        (fun m : ℕ => A ^ ((1 : ℝ) / ((2 * (k + m) : ℕ) : ℝ)) * Real.sqrt r)
        Filter.atTop (nhds (Real.sqrt r)) := by
      simpa [one_mul] using htend_A.mul_const (Real.sqrt r)
    refine le_specRad_of_even_subseq G hfin htrans v k
      (fun m => A ^ ((1 : ℝ) / ((2 * (k + m) : ℕ) : ℝ)) * Real.sqrt r) (Real.sqrt r) hg ?_
    refine Filter.eventually_atTop.mpr ⟨1, fun m hm => ?_⟩
    have h2pos : (0 : ℝ) < ((2 * (k + m) : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < 2 * (k + m) by omega)
    have hprod : A * (Real.sqrt r) ^ (2 * (k + m)) ≤ retProb G v (2 * (k + m)) := by
      have hsq : (Real.sqrt r) ^ (2 * (k + m)) = r ^ (k + m) := by
        rw [pow_mul, Real.sq_sqrt hrpos.le]
      rw [hsq, pow_add]
      have hsimp : A * (r ^ k * r ^ m) = retProb G v (2 * k) * r ^ m := by
        dsimp [A]
        field_simp
      rw [hsimp]
      exact retProb_even_lower_geom G hfin v hd k m
    have hpow_eq : (A * (Real.sqrt r) ^ (2 * (k + m))) ^ ((1 : ℝ) / ((2 * (k + m) : ℕ) : ℝ)) =
        A ^ ((1 : ℝ) / ((2 * (k + m) : ℕ) : ℝ)) * Real.sqrt r := by
      rw [Real.mul_rpow hApos.le (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (Real.sqrt_nonneg r)]
      have hmul : ((2 * (k + m) : ℕ) : ℝ) * (1 / ((2 * (k + m) : ℕ) : ℝ)) = 1 :=
        mul_one_div_cancel h2pos.ne'
      rw [hmul, Real.rpow_one]
    rw [← hpow_eq]
    exact Real.rpow_le_rpow (by positivity) hprod (by positivity)
  have hr_le : r ≤ specRad G v ^ 2 := by
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg r) hsqrt_le
    rwa [Real.mul_self_sqrt hrpos.le, ← sq] at hsq
  rwa [div_le_iff₀ hpos_k] at hr_le

private lemma antitone_norm_retProb_even {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite)
    (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y) (v : V)
    (hd : 1 ≤ (G.neighborSet v).ncard) :
    Antitone (fun k : ℕ => retProb G v (2 * k) / specRad G v ^ (2 * k)) := by
  have hρ : 0 < specRad G v := specRad_pos G hfin htrans v hd
  refine antitone_nat_of_succ_le fun k => ?_
  have hstep := retProb_even_step_le G hfin htrans v hd k
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc retProb G v (2 * (k + 1)) * specRad G v ^ (2 * k)
      ≤ (specRad G v ^ 2 * retProb G v (2 * k)) * specRad G v ^ (2 * k) :=
        mul_le_mul_of_nonneg_right hstep (by positivity)
    _ = retProb G v (2 * k) * specRad G v ^ (2 * (k + 1)) := by
        rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]
        ring

private lemma retProb_odd_le_specRad_mul_even {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite)
    (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y) (v : V)
    (hd : 1 ≤ (G.neighborSet v).ncard) (k : ℕ) :
    retProb G v (2 * k + 1) ≤ specRad G v * retProb G v (2 * k) := by
  have hρ : 0 < specRad G v := specRad_pos G hfin htrans v hd
  have hcs := retProb_cauchy_schwarz G hfin k (k + 1) v
  rw [show k + (k + 1) = 2 * k + 1 by ring] at hcs
  have hstep := retProb_even_step_le G hfin htrans v hd k
  have hsq : retProb G v (2 * k + 1) ^ 2 ≤ (specRad G v * retProb G v (2 * k)) ^ 2 := by
    calc retProb G v (2 * k + 1) ^ 2
        ≤ retProb G v (2 * k) * retProb G v (2 * (k + 1)) := hcs
      _ ≤ retProb G v (2 * k) * (specRad G v ^ 2 * retProb G v (2 * k)) :=
          mul_le_mul_of_nonneg_left hstep (retProb_nonneg G v (2 * k))
      _ = (specRad G v * retProb G v (2 * k)) ^ 2 := by ring
  exact le_of_sq_le_sq hsq (mul_nonneg hρ.le (retProb_nonneg G v (2 * k)))

private lemma isBigO_of_even {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite)
    (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y) (v : V)
    (hd : 1 ≤ (G.neighborSet v).ncard)
    (heven : Asymptotics.IsBigO Filter.atTop (fun k : ℕ => retProb G v (2 * k))
      (fun k : ℕ => specRad G v ^ (2 * k) * (k : ℝ) ^ ((-3 : ℝ) / 2))) :
    Asymptotics.IsBigO Filter.atTop (retProb G v)
      (fun n : ℕ => specRad G v ^ n * (n : ℝ) ^ ((-3 : ℝ) / 2)) := by
  have hρ : 0 < specRad G v := specRad_pos G hfin htrans v hd
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp heven
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hC
  let C' : ℝ := max C 0
  have hC'_nonneg : 0 ≤ C' := le_max_right C 0
  rw [Asymptotics.isBigO_iff]
  refine ⟨8 * C', Filter.eventually_atTop.mpr ⟨2 * max K 1, fun n hn => ?_⟩⟩
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := by omega
    exact_mod_cast this
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (retProb_nonneg G v n),
    abs_of_nonneg (by positivity)]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hmK : K ≤ m := by omega
    have hm1 : 1 ≤ m := by omega
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hle4 : ((2 * m : ℕ) : ℝ) ≤ 4 * (m : ℝ) := by
      have : 2 * m ≤ 4 * m := by omega
      exact_mod_cast this
    have hm_bound : retProb G v (2 * m) ≤
        C' * (specRad G v ^ (2 * m) * (m : ℝ) ^ ((-3 : ℝ) / 2)) := by
      have h := hK m hmK
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (retProb_nonneg G v (2 * m)),
        abs_of_nonneg (by positivity)] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
    have hrpow : (m : ℝ) ^ ((-3 : ℝ) / 2) ≤ 8 * ((2 * m : ℕ) : ℝ) ^ ((-3 : ℝ) / 2) := by
      have hmono : (4 * (m : ℝ)) ^ ((-3 : ℝ) / 2) ≤ ((2 * m : ℕ) : ℝ) ^ ((-3 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos hnpos hle4 (by norm_num)
      have h4 : (4 : ℝ) ^ ((-3 : ℝ) / 2) = 1 / 8 := by
        have h2 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        rw [h2, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [Real.mul_rpow (by norm_num) hmpos.le, h4] at hmono
      linarith
    calc retProb G v (2 * m)
        ≤ C' * (specRad G v ^ (2 * m) * (m : ℝ) ^ ((-3 : ℝ) / 2)) := hm_bound
      _ ≤ C' * (specRad G v ^ (2 * m) * (8 * ((2 * m : ℕ) : ℝ) ^ ((-3 : ℝ) / 2))) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hrpow (by positivity)) hC'_nonneg
      _ = 8 * C' * (specRad G v ^ (2 * m) * ((2 * m : ℕ) : ℝ) ^ ((-3 : ℝ) / 2)) := by ring
  · have hmK : K ≤ m := by omega
    have hm1 : 1 ≤ m := by omega
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hle4 : ((2 * m + 1 : ℕ) : ℝ) ≤ 4 * (m : ℝ) := by
      have : 2 * m + 1 ≤ 4 * m := by omega
      exact_mod_cast this
    have hm_bound : retProb G v (2 * m) ≤
        C' * (specRad G v ^ (2 * m) * (m : ℝ) ^ ((-3 : ℝ) / 2)) := by
      have h := hK m hmK
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (retProb_nonneg G v (2 * m)),
        abs_of_nonneg (by positivity)] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
    have hrpow : (m : ℝ) ^ ((-3 : ℝ) / 2) ≤ 8 * ((2 * m + 1 : ℕ) : ℝ) ^ ((-3 : ℝ) / 2) := by
      have hmono : (4 * (m : ℝ)) ^ ((-3 : ℝ) / 2) ≤ ((2 * m + 1 : ℕ) : ℝ) ^ ((-3 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos hnpos hle4 (by norm_num)
      have h4 : (4 : ℝ) ^ ((-3 : ℝ) / 2) = 1 / 8 := by
        have h2 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        rw [h2, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [Real.mul_rpow (by norm_num) hmpos.le, h4] at hmono
      linarith
    have hodd := retProb_odd_le_specRad_mul_even G hfin htrans v hd m
    calc retProb G v (2 * m + 1)
        ≤ specRad G v * retProb G v (2 * m) := hodd
      _ ≤ specRad G v * (C' * (specRad G v ^ (2 * m) * (m : ℝ) ^ ((-3 : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left hm_bound hρ.le
      _ = C' * (specRad G v ^ (2 * m + 1) * (m : ℝ) ^ ((-3 : ℝ) / 2)) := by
          rw [pow_succ]; ring
      _ ≤ C' * (specRad G v ^ (2 * m + 1) * (8 * ((2 * m + 1 : ℕ) : ℝ) ^ ((-3 : ℝ) / 2))) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hrpow (by positivity)) hC'_nonneg
      _ = 8 * C' * (specRad G v ^ (2 * m + 1) * ((2 * m + 1 : ℕ) : ℝ) ^ ((-3 : ℝ) / 2)) := by ring

private lemma case_deg_zero {V : Type} (G : SimpleGraph V) (v : V)
    (hd : (G.neighborSet v).ncard = 0) :
    Asymptotics.IsBigO Filter.atTop (retProb G v)
      (fun n : ℕ => specRad G v ^ n * (n : ℝ) ^ ((-3 : ℝ) / 2)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨0, Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
  have hzero : retProb G v n = 0 := by
    unfold retProb
    rw [hd, Nat.cast_zero, zero_pow (by omega), div_zero]
  simp [hzero]

private lemma not_summable_deg_one {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite) (v : V)
    (hd : (G.neighborSet v).ncard = 1) :
    ¬ Summable (retProb G v) := by
  intro hsumm
  have h2 : Filter.Tendsto (fun k : ℕ => 2 * k) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    exact fun b => ⟨b, fun k hk => by omega⟩
  have h0 : Filter.Tendsto (fun k : ℕ => retProb G v (2 * k)) Filter.atTop (nhds 0) :=
    hsumm.tendsto_atTop_zero.comp h2
  have hge : ∀ k : ℕ, (1 : ℝ) ≤ retProb G v (2 * k) := by
    intro k
    have := inv_deg_pow_le_retProb_even G hfin v (by omega) k
    simpa [hd] using this
  have hlim : (1 : ℝ) ≤ 0 := ge_of_tendsto h0 (Filter.Eventually.of_forall hge)
  linarith

private lemma exists_other_neighbor {V : Type} (G : SimpleGraph V)
    (hdeg : ∀ x : V, (G.neighborSet x).ncard = 2) (x y : V) :
    ∃ z : V, G.Adj y z ∧ z ≠ x := by
  have hne : (G.neighborSet y \ {x}).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
    have hle : (G.neighborSet y).ncard ≤ ({x} : Set V).ncard :=
      Set.ncard_le_ncard h (Set.finite_singleton x)
    rw [hdeg y, Set.ncard_singleton] at hle
    omega
  obtain ⟨z, hz, hzx⟩ := hne
  exact ⟨z, hz, Set.mem_singleton_iff.not.mp hzx⟩

private lemma exists_two_neighbors {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite)
    (hdeg : ∀ x : V, (G.neighborSet x).ncard = 2) (v : V) :
    ∃ a b : V, G.Adj v a ∧ G.Adj v b ∧ a ≠ b := by
  have hcard : 1 < (G.neighborSet v).ncard := by rw [hdeg v]; omega
  obtain ⟨a, b, ha, hb, hab⟩ := (Set.one_lt_ncard_iff (hfin v)).mp hcard
  exact ⟨a, b, ha, hb, hab⟩

private lemma exists_line_cover {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite)
    (hdeg : ∀ x : V, (G.neighborSet x).ncard = 2) (v : V) :
    ∃ f : ℤ → V, f 0 = v ∧ (∀ i : ℤ, G.Adj (f i) (f (i + 1))) ∧
      (∀ i : ℤ, f (i - 1) ≠ f (i + 1)) := by
  obtain ⟨a, b, hva, hvb, hab⟩ := exists_two_neighbors G hfin hdeg v
  let step : V × V → V × V := fun p =>
    (p.2, (exists_other_neighbor G hdeg p.1 p.2).choose)
  have hstep_adj : ∀ p : V × V, G.Adj p.2 (step p).2 := fun p =>
    (exists_other_neighbor G hdeg p.1 p.2).choose_spec.1
  have hstep_ne : ∀ p : V × V, (step p).2 ≠ p.1 := fun p =>
    (exists_other_neighbor G hdeg p.1 p.2).choose_spec.2
  let posPair : ℕ → V × V := Nat.rec (v, a) (fun _ p => step p)
  let negPair : ℕ → V × V := Nat.rec (v, b) (fun _ p => step p)
  let f : ℤ → V := fun i =>
    match i with
    | Int.ofNat 0 => v
    | Int.ofNat (n + 1) => (posPair n).2
    | Int.negSucc n => (negPair n).2
  refine ⟨f, rfl, ?_, ?_⟩
  · intro i
    cases i with
    | ofNat n =>
      cases n with
      | zero => exact hva
      | succ n => exact hstep_adj (posPair n)
    | negSucc n =>
      cases n with
      | zero => exact hvb.symm
      | succ n => exact (hstep_adj (negPair n)).symm
  · intro i
    cases i with
    | ofNat n =>
      cases n with
      | zero => exact Ne.symm hab
      | succ n =>
        cases n with
        | zero => exact (hstep_ne (v, a)).symm
        | succ n =>
          have h1 : Int.ofNat (n + 2) - 1 = Int.ofNat (n + 1) := by
            simp [Int.ofNat_eq_natCast]; ring
          have h2 : Int.ofNat (n + 2) + 1 = Int.ofNat (n + 3) := by
            simp [Int.ofNat_eq_natCast]; ring
          rw [h1, h2]
          exact (hstep_ne (posPair (n + 1))).symm
    | negSucc n =>
      cases n with
      | zero => exact hstep_ne (v, b)
      | succ n =>
        have h1 : Int.negSucc (n + 1) - 1 = Int.negSucc (n + 2) := by
          simp [Int.negSucc_eq]; ring
        have h2 : Int.negSucc (n + 1) + 1 = Int.negSucc n := by
          simp [Int.negSucc_eq]
        rw [h1, h2]
        exact hstep_ne (negPair (n + 1))

private lemma choose_le_closed_walks_of_line_cover {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite) (v : V) (f : ℤ → V)
    (hf0 : f 0 = v) (hadj : ∀ i : ℤ, G.Adj (f i) (f (i + 1)))
    (hne : ∀ i : ℤ, f (i - 1) ≠ f (i + 1)) (k : ℕ) :
    Nat.choose (2 * k) k ≤ {p : G.Walk v v | p.length = 2 * k}.ncard := by
  let endPos : List Bool → ℤ → ℤ := fun l p =>
    l.foldl (fun acc b => if b then acc + 1 else acc - 1) p
  have hend_nil : ∀ p, endPos [] p = p := fun _ => rfl
  have hend_cons : ∀ b l p, endPos (b :: l) p = endPos l (if b then p + 1 else p - 1) :=
    fun _ _ _ => rfl
  have hend_formula : ∀ l p,
      endPos l p = p + (l.count true : ℤ) - (l.count false : ℤ) := by
    intro l
    induction l with
    | nil => intro p; simp [endPos]
    | cons b l ih =>
      intro p
      cases b with
      | true =>
        rw [hend_cons, if_pos rfl, ih]
        simp
        ring
      | false =>
        rw [hend_cons, if_neg Bool.false_ne_true, ih]
        simp
        ring
  have hadj_rev : ∀ p : ℤ, G.Adj (f p) (f (p - 1)) := fun p => by
    have h : G.Adj (f (p - 1 + 1)) (f (p - 1)) := (hadj (p - 1)).symm
    rw [sub_add_cancel] at h
    exact h
  let mkWalk : ∀ (l : List Bool) (p : ℤ), G.Walk (f p) (f (endPos l p)) := fun l =>
    List.rec (fun p => SimpleGraph.Walk.nil)
      (fun b _ ih p =>
        match b with
        | true => SimpleGraph.Walk.cons (hadj p) (ih (p + 1))
        | false => SimpleGraph.Walk.cons (hadj_rev p) (ih (p - 1))) l
  have hlen : ∀ l p, (mkWalk l p).length = l.length := by
    intro l
    induction l with
    | nil => intro p; rfl
    | cons b l ih =>
      intro p
      cases b with
      | true => exact congrArg Nat.succ (ih (p + 1))
      | false => exact congrArg Nat.succ (ih (p - 1))
  have hhead_supp : ∀ {u w : V} (q : G.Walk u w), q.support.head? = some u := by
    intro u w q
    cases q <;> rfl
  have hsupp_inj : ∀ l₁ l₂ p, (mkWalk l₁ p).support = (mkWalk l₂ p).support → l₁ = l₂ := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ p h
      cases l₂ with
      | nil => rfl
      | cons b l₂ =>
        have hlen_s := congrArg List.length h
        rw [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_support] at hlen_s
        simp only [hlen, List.length_nil, List.length_cons] at hlen_s
        omega
    | cons b₁ l₁ ih =>
      intro l₂ p h
      cases l₂ with
      | nil =>
        have hlen_s := congrArg List.length h
        rw [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_support] at hlen_s
        simp only [hlen, List.length_nil, List.length_cons] at hlen_s
        omega
      | cons b₂ l₂ =>
        cases b₁ <;> cases b₂
        · change f p :: (mkWalk l₁ (p - 1)).support = f p :: (mkWalk l₂ (p - 1)).support at h
          exact congrArg (List.cons false) (ih l₂ (p - 1) (List.cons.inj h).2)
        · change f p :: (mkWalk l₁ (p - 1)).support = f p :: (mkWalk l₂ (p + 1)).support at h
          have hhead := congrArg List.head? (List.cons.inj h).2
          rw [hhead_supp, hhead_supp, Option.some.injEq] at hhead
          exact absurd hhead (hne p)
        · change f p :: (mkWalk l₁ (p + 1)).support = f p :: (mkWalk l₂ (p - 1)).support at h
          have hhead := congrArg List.head? (List.cons.inj h).2
          rw [hhead_supp, hhead_supp, Option.some.injEq] at hhead
          exact absurd hhead.symm (hne p)
        · change f p :: (mkWalk l₁ (p + 1)).support = f p :: (mkWalk l₂ (p + 1)).support at h
          exact congrArg (List.cons true) (ih l₂ (p + 1) (List.cons.inj h).2)
  let S : Finset (Finset (Fin (2 * k))) := Finset.powersetCard k Finset.univ
  have hScard : S.card = Nat.choose (2 * k) k := by
    simp [S, Finset.card_powersetCard]
  let toList : Finset (Fin (2 * k)) → List Bool := fun s =>
    (List.finRange (2 * k)).map (fun i => decide (i ∈ s))
  have htoList_len : ∀ s, (toList s).length = 2 * k := fun s => by simp [toList]
  have htoList_inj : Function.Injective toList := by
    intro s₁ s₂ h
    ext i
    have hi : (toList s₁)[i.1]'(by simp [toList]) = (toList s₂)[i.1]'(by simp [toList]) := by
      simp [h]
    simpa [toList] using hi
  have hcount_sum : ∀ l : List Bool, l.count true + l.count false = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih =>
      cases b <;> simp <;> omega
  have htoList_count : ∀ s ∈ S, (toList s).count true = k ∧ (toList s).count false = k := by
    intro s hs
    have hsc : s.card = k := (Finset.mem_powersetCard.mp hs).2
    have ht : (toList s).count true = k := by
      have hfilt : (toList s).count true =
          ((List.finRange (2 * k)).filter (fun i => decide (i ∈ s))).length := by
        dsimp only [toList]
        rw [List.count_eq_length_filter, List.filter_map, List.length_map]
        congr 2
        funext i
        simp
      rw [hfilt]
      have hnd : ((List.finRange (2 * k)).filter (fun i => decide (i ∈ s))).Nodup :=
        (List.nodup_finRange (2 * k)).filter _
      rw [← List.toFinset_card_of_nodup hnd]
      have hset : ((List.finRange (2 * k)).filter (fun i => decide (i ∈ s))).toFinset = s := by
        ext i
        simp
      rw [hset, hsc]
    have hsum := hcount_sum (toList s)
    rw [htoList_len s] at hsum
    exact ⟨ht, by omega⟩
  let toClosed : Finset (Fin (2 * k)) → G.Walk v v := fun s =>
    if he : endPos (toList s) 0 = 0 then
      (mkWalk (toList s) 0).copy hf0 (by rw [he, hf0])
    else
      SimpleGraph.Walk.nil
  have hmem : ∀ s ∈ S, toClosed s ∈ {p : G.Walk v v | p.length = 2 * k} := by
    intro s hs
    obtain ⟨ht, hf⟩ := htoList_count s hs
    have he : endPos (toList s) 0 = 0 := by rw [hend_formula, ht, hf]; ring
    simp only [Set.mem_ofPred_eq, toClosed, dif_pos he, SimpleGraph.Walk.length_copy, hlen,
      htoList_len]
  have hinj : Set.InjOn toClosed (S : Set (Finset (Fin (2 * k)))) := by
    intro s₁ hs₁ s₂ hs₂ heq
    obtain ⟨ht₁, hf₁⟩ := htoList_count s₁ hs₁
    obtain ⟨ht₂, hf₂⟩ := htoList_count s₂ hs₂
    have he₁ : endPos (toList s₁) 0 = 0 := by rw [hend_formula, ht₁, hf₁]; ring
    have he₂ : endPos (toList s₂) 0 = 0 := by rw [hend_formula, ht₂, hf₂]; ring
    simp only [toClosed, dif_pos he₁, dif_pos he₂] at heq
    have hsupp := congrArg SimpleGraph.Walk.support heq
    rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_copy] at hsupp
    exact htoList_inj (hsupp_inj _ _ 0 hsupp)
  have hcard_le : (toClosed '' (S : Set (Finset (Fin (2 * k))))).ncard ≤
      {p : G.Walk v v | p.length = 2 * k}.ncard := by
    refine Set.ncard_le_ncard ?_ (walk_set_finite G hfin (2 * k) v v)
    rintro _ ⟨s, hs, rfl⟩
    exact hmem s hs
  rw [hinj.ncard_image, Set.ncard_coe_finset, hScard] at hcard_le
  exact hcard_le

private lemma not_summable_deg_two {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite)
    (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y) (v : V)
    (hd : (G.neighborSet v).ncard = 2) :
    ¬ Summable (retProb G v) := by
  intro hsumm
  have hdeg : ∀ x : V, (G.neighborSet x).ncard = 2 := fun x =>
    (deg_eq_const G htrans v x).trans hd
  obtain ⟨f, hf0, hadj, hne⟩ := exists_line_cover G hfin hdeg v
  have hlb : ∀ k : ℕ, (1 : ℝ) / (2 * (k : ℝ) + 1) ≤ retProb G v (2 * k) := by
    intro k
    have hch : Nat.choose (2 * k) k ≤ {p : G.Walk v v | p.length = 2 * k}.ncard :=
      choose_le_closed_walks_of_line_cover G hfin v f hf0 hadj hne k
    have hsum : 4 ^ k ≤ (2 * k + 1) * Nat.choose (2 * k) k := by
      have h4 : 4 ^ k = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
      rw [h4, ← Nat.sum_range_choose]
      calc ∑ j ∈ Finset.range (2 * k + 1), Nat.choose (2 * k) j
          ≤ ∑ _j ∈ Finset.range (2 * k + 1), Nat.choose (2 * k) k := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hmid := Nat.choose_le_middle j (2 * k)
            simpa [Nat.mul_div_right k (by norm_num : 0 < 2)] using hmid
        _ = (2 * k + 1) * Nat.choose (2 * k) k := by simp
    have hsumR : (4 : ℝ) ^ k ≤ (2 * (k : ℝ) + 1) * (Nat.choose (2 * k) k : ℝ) := by
      exact_mod_cast hsum
    have hchR : (Nat.choose (2 * k) k : ℝ) ≤ ({p : G.Walk v v | p.length = 2 * k}.ncard : ℝ) := by
      exact_mod_cast hch
    have hpos1 : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
    have hpos4 : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
    simp only [retProb, hd, Nat.cast_ofNat]
    have h2pow : (2 : ℝ) ^ (2 * k) = (4 : ℝ) ^ k := by rw [pow_mul]; norm_num
    rw [h2pow, div_le_div_iff₀ hpos1 hpos4, one_mul]
    nlinarith
  have heven : Summable (fun k : ℕ => retProb G v (2 * k)) :=
    hsumm.comp_injective (fun _ _ h => by omega)
  have hharm : Summable (fun k : ℕ => (1 : ℝ) / (2 * (k : ℝ) + 1)) :=
    Summable.of_nonneg_of_le (fun k => by positivity) hlb heven
  have hharm2 : Summable (fun k : ℕ => (1 / 2 : ℝ) * ((1 : ℝ) / ((k : ℝ) + 1))) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hharm
    have h1 : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
    rw [show (1 / 2 : ℝ) * (1 / ((k : ℝ) + 1)) = 1 / (2 * ((k : ℝ) + 1)) by field_simp]
    exact one_div_le_one_div_of_le h1 (by linarith)
  have hharm3 : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) := by
    have := hharm2.mul_left 2
    simpa [mul_assoc] using this
  have hharm4 : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ)) := by
    rw [← summable_nat_add_iff 1]
    simpa [Nat.cast_add, Nat.cast_one] using hharm3
  exact Real.not_summable_one_div_natCast hharm4

end Helpers

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2106_03174.main := by
  intro h1 h2 h3 V G hconn hfin htrans v hsumm
  rcases lt_or_ge (G.neighborSet v).ncard 3 with hlt | hge
  · interval_cases hd : (G.neighborSet v).ncard
    · exact case_deg_zero G v hd
    · exact absurd hsumm (not_summable_deg_one G hfin v hd)
    · exact absurd hsumm (not_summable_deg_two G hfin htrans v hd)
  · have hd1 : 1 ≤ (G.neighborSet v).ncard := by omega
    have hρ_pos : 0 < specRad G v := specRad_pos G hfin htrans v hd1
    have hρ_le : specRad G v ≤ 1 := specRad_le_one G hfin htrans v
    have hanti : Antitone (fun k : ℕ => retProb G v (2 * k) / specRad G v ^ (2 * k)) :=
      antitone_norm_retProb_even G hfin htrans v hd1
    refine isBigO_of_even G hfin htrans v hd1 ?_
    rcases hρ_le.eq_or_lt with hρ_eq | hρ_lt
    · have hanti1 : Antitone (fun k : ℕ => retProb G v (2 * k)) := by
        simpa [hρ_eq] using hanti
      have heven1 := h1 V G hconn hfin htrans v hge hsumm hρ_eq hanti1
      simpa [hρ_eq] using heven1
    · by_cases hacyc : G.IsAcyclic
      · exact h2 V G hconn hacyc hfin htrans v hge hsumm hρ_pos hρ_lt hanti
      · exact h3 V G hconn hacyc hfin htrans v hge hsumm hρ_pos hρ_lt hanti

end OMA.R_arxiv_2106_03174_R3
