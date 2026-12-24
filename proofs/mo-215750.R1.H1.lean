import OMAReductions.R_mo_215750_R1

namespace OMA.P_mo_215750_R1_H1

open OMA.S_mo_215750 OMA.R_mo_215750_R1 Finset SimpleGraph Filter
open scoped Classical Topology BigOperators

/-! ### Part 1: Elementary Concentration Bound -/

private lemma exp_le_quadratic {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1 + x + 2 * x ^ 2 := by
  have hb := Real.exp_bound (x := x) (n := 2) hx (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hb
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
    Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hb
  have h1 := (le_abs_self (Real.exp x - (1 + x))).trans hb
  rw [sq_abs] at h1
  norm_num [Nat.succ_eq_add_one] at h1
  nlinarith [sq_nonneg x]

private lemma mgf_single {M : Type*} [Fintype M] (y : M → ℝ) (k t : ℝ)
    (hsum : ∑ x : M, y x = 0) (hy : ∀ x, |y x| ≤ k) (ht : |t| * k ≤ 1) :
    ∑ x : M, Real.exp (t * y x) ≤ (Fintype.card M : ℝ) * Real.exp (2 * t ^ 2 * k ^ 2) := by
  have hterm : ∀ x : M, Real.exp (t * y x) ≤ 1 + t * y x + 2 * t ^ 2 * k ^ 2 := by
    intro x
    have hxy : |t * y x| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hy x) (abs_nonneg t)).trans ht
    have hq := exp_le_quadratic hxy
    have hsq : (t * y x) ^ 2 ≤ t ^ 2 * k ^ 2 := by
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg t)
      have h1 : |y x| ^ 2 ≤ k ^ 2 := by
        nlinarith [hy x, abs_nonneg (y x)]
      rwa [sq_abs] at h1
    linarith
  calc
    ∑ x : M, Real.exp (t * y x)
        ≤ ∑ x : M, (1 + t * y x + 2 * t ^ 2 * k ^ 2) :=
          Finset.sum_le_sum fun x _ => hterm x
    _ = (Fintype.card M : ℝ) + t * (∑ x : M, y x) +
          (Fintype.card M : ℝ) * (2 * t ^ 2 * k ^ 2) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, mul_one, ← Finset.mul_sum]
    _ = (Fintype.card M : ℝ) * (1 + 2 * t ^ 2 * k ^ 2) := by
          rw [hsum]; ring
    _ ≤ (Fintype.card M : ℝ) * Real.exp (2 * t ^ 2 * k ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          linarith [Real.add_one_le_exp (2 * t ^ 2 * k ^ 2)]

private lemma chernoff_one_sided {I M : Type*} [Fintype I] [Fintype M]
    (y : M → ℝ) (k δ : ℝ) (hk : 0 ≤ k) (hδ : 0 < δ)
    (hsum : ∑ x : M, y x = 0) (hy : ∀ x, |y x| ≤ k) :
    let t := min (δ / (4 * (k ^ 2 + 1))) (1 / (k + 1))
    let c := t * δ / 2
    ((Finset.univ.filter fun f : I → M =>
        δ * (Fintype.card I : ℝ) ≤ ∑ i : I, y (f i)).card : ℝ) ≤
      (Fintype.card M : ℝ) ^ (Fintype.card I) *
        Real.exp (- c * (Fintype.card I : ℝ)) := by
  intro t c
  have ht_pos : 0 < t := by
    apply lt_min <;> positivity
  have ht_k : |t| * k ≤ 1 := by
    rw [abs_of_pos ht_pos]
    have h1 : t ≤ 1 / (k + 1) := min_le_right _ _
    have h2 : (1 / (k + 1)) * k ≤ 1 := by
      rw [one_div_mul_eq_div, div_le_one (by linarith)]
      linarith
    exact (mul_le_mul_of_nonneg_right h1 hk).trans h2
  have h2tk : 2 * t * k ^ 2 ≤ δ / 2 := by
    have h1 : t ≤ δ / (4 * (k ^ 2 + 1)) := min_le_left _ _
    have h2 : k ^ 2 ≤ k ^ 2 + 1 := by linarith
    have h3 : 2 * t * k ^ 2 ≤ 2 * (δ / (4 * (k ^ 2 + 1))) * (k ^ 2 + 1) := by
      have h4 : 2 * t * k ^ 2 ≤ 2 * t * (k ^ 2 + 1) := by nlinarith
      have h5 : 2 * t * (k ^ 2 + 1) ≤ 2 * (δ / (4 * (k ^ 2 + 1))) * (k ^ 2 + 1) := by
        nlinarith [sq_nonneg k]
      exact h4.trans h5
    have h4 : 2 * (δ / (4 * (k ^ 2 + 1))) * (k ^ 2 + 1) = δ / 2 := by
      field_simp; ring
    linarith
  have hexp_coef : 2 * t ^ 2 * k ^ 2 - t * δ ≤ - c := by
    dsimp [c]; nlinarith
  let S := Finset.univ.filter fun f : I → M =>
    δ * (Fintype.card I : ℝ) ≤ ∑ i : I, y (f i)
  have hmarkov : (S.card : ℝ) * Real.exp (t * (δ * (Fintype.card I : ℝ))) ≤
      (Fintype.card M : ℝ) ^ (Fintype.card I) *
        Real.exp (2 * t ^ 2 * k ^ 2 * (Fintype.card I : ℝ)) := by
    calc
      (S.card : ℝ) * Real.exp (t * (δ * (Fintype.card I : ℝ)))
          = ∑ _f ∈ S, Real.exp (t * (δ * (Fintype.card I : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ f ∈ S, Real.exp (t * ∑ i : I, y (f i)) := by
            apply Finset.sum_le_sum
            intro f hf
            have hge : δ * (Fintype.card I : ℝ) ≤ ∑ i : I, y (f i) :=
              (Finset.mem_filter.mp hf).2
            exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hge ht_pos.le)
      _ ≤ ∑ f : I → M, Real.exp (t * ∑ i : I, y (f i)) := by
            apply Finset.sum_le_univ_sum_of_nonneg
            intro f; exact (Real.exp_pos _).le
      _ = ∑ f : I → M, ∏ i : I, Real.exp (t * y (f i)) := by
            congr 1; ext f
            rw [Finset.mul_sum, Real.exp_sum]
      _ = ∏ _i : I, ∑ x : M, Real.exp (t * y x) := by
            rw [Fintype.prod_sum]
      _ ≤ ∏ _i : I, ((Fintype.card M : ℝ) * Real.exp (2 * t ^ 2 * k ^ 2)) := by
            apply Finset.prod_le_prod
            · intro i _; exact Finset.sum_nonneg fun x _ => (Real.exp_pos _).le
            · intro i _; exact mgf_single y k t hsum hy ht_k
      _ = (Fintype.card M : ℝ) ^ (Fintype.card I) *
            Real.exp (2 * t ^ 2 * k ^ 2 * (Fintype.card I : ℝ)) := by
            rw [Finset.prod_const, Finset.card_univ, mul_pow, ← Real.exp_nat_mul]
            ring_nf
  have hstep : (S.card : ℝ) ≤
      (Fintype.card M : ℝ) ^ (Fintype.card I) *
        Real.exp ((2 * t ^ 2 * k ^ 2 - t * δ) * (Fintype.card I : ℝ)) := by
    have hpos : 0 < Real.exp (t * (δ * (Fintype.card I : ℝ))) := Real.exp_pos _
    rw [← mul_le_mul_iff_left₀ hpos]
    calc
      (S.card : ℝ) * Real.exp (t * (δ * (Fintype.card I : ℝ)))
          ≤ (Fintype.card M : ℝ) ^ (Fintype.card I) *
              Real.exp (2 * t ^ 2 * k ^ 2 * (Fintype.card I : ℝ)) := hmarkov
      _ = (Fintype.card M : ℝ) ^ (Fintype.card I) *
            Real.exp ((2 * t ^ 2 * k ^ 2 - t * δ) * (Fintype.card I : ℝ)) *
            Real.exp (t * (δ * (Fintype.card I : ℝ))) := by
            symm
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  refine hstep.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right hexp_coef (Nat.cast_nonneg _)

private lemma chernoff_two_sided {I M : Type*} [Fintype I] [Fintype M]
    (y : M → ℝ) (k δ : ℝ) (hk : 0 ≤ k) (hδ : 0 < δ)
    (hsum : ∑ x : M, y x = 0) (hy : ∀ x, |y x| ≤ k) :
    let t := min (δ / (4 * (k ^ 2 + 1))) (1 / (k + 1))
    let c := t * δ / 2
    ((Finset.univ.filter fun f : I → M =>
        δ * (Fintype.card I : ℝ) ≤ |∑ i : I, y (f i)|).card : ℝ) ≤
      2 * (Fintype.card M : ℝ) ^ (Fintype.card I) *
        Real.exp (- c * (Fintype.card I : ℝ)) := by
  intro t c
  let S := Finset.univ.filter fun f : I → M =>
    δ * (Fintype.card I : ℝ) ≤ |∑ i : I, y (f i)|
  let S₁ := Finset.univ.filter fun f : I → M =>
    δ * (Fintype.card I : ℝ) ≤ ∑ i : I, y (f i)
  let S₂ := Finset.univ.filter fun f : I → M =>
    δ * (Fintype.card I : ℝ) ≤ ∑ i : I, (- y (f i))
  have hsub : S ⊆ S₁ ∪ S₂ := by
    intro f hf
    have hle := (Finset.mem_filter.mp hf).2
    rw [le_abs] at hle
    rw [Finset.mem_union]
    rcases hle with h1 | h2
    · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
    · right; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa only [Finset.sum_neg_distrib] using h2
  have hcard : (S.card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le S₁ S₂)
  have h1 := chernoff_one_sided (I := I) y k δ hk hδ hsum hy
  have h2 := chernoff_one_sided (I := I) (fun x => - y x) k δ hk hδ
    (by simp [hsum]) (fun x => by simpa using hy x)
  linarith

/-! ### Part 2: Infinite Neighborhood Family and Bad Vertices -/

private def adjOutside {V : Type*} (G : SimpleGraph V) (s T : Finset V) : Set V :=
  { u : V | u ∉ s ∧ ∀ v ∈ T, G.Adj u v }

private noncomputable def M_inf {V : Type*} (G : SimpleGraph V) (s : Finset V) :
    Finset (Finset V) :=
  s.powerset.filter fun T => (adjOutside G s T).Infinite

private lemma empty_mem_M_inf {V : Type*} [Infinite V] (G : SimpleGraph V) (s : Finset V) :
    ∅ ∈ M_inf G s := by
  rw [M_inf, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨Finset.empty_subset s, ?_⟩
  have h : adjOutside G s ∅ = (s : Set V)ᶜ := by
    ext u; simp [adjOutside]
  rw [h, Set.compl_eq_univ_sdiff]
  exact Set.Infinite.sdiff Set.infinite_univ s.finite_toSet

private lemma M_inf_card_pos {V : Type*} [Infinite V] (G : SimpleGraph V) (s : Finset V) :
    0 < (M_inf G s).card :=
  Finset.card_pos.mpr ⟨∅, empty_mem_M_inf G s⟩

private def badSet {V : Type*} (G : SimpleGraph V) (s : Finset V) : Set V :=
  ⋃ T ∈ (s.powerset \ M_inf G s), adjOutside G s T

private lemma badSet_finite {V : Type*} (G : SimpleGraph V) (s : Finset V) :
    (badSet G s).Finite := by
  refine (s.powerset \ M_inf G s).finite_toSet.biUnion fun T hT => ?_
  rw [Finset.mem_coe, Finset.mem_sdiff, M_inf, Finset.mem_filter] at hT
  have hnot : ¬ (adjOutside G s T).Infinite := fun h => hT.2 ⟨hT.1, h⟩
  exact Set.not_infinite.mp hnot

private noncomputable def badFinset {V : Type*} (G : SimpleGraph V) (s : Finset V) : Finset V :=
  (badSet_finite G s).toFinset

private noncomputable def coreSet {V : Type*} (G : SimpleGraph V) (s : Finset V) : Finset V :=
  s ∪ badFinset G s

private lemma mem_M_inf_of_not_mem_coreSet {V : Type*} (G : SimpleGraph V) (s T : Finset V)
    {u : V} (hu : u ∉ coreSet G s) (hTs : T ⊆ s) (hadj : ∀ v ∈ T, G.Adj u v) :
    T ∈ M_inf G s := by
  by_contra hT
  have hu_s : u ∉ s := fun h => hu (Finset.mem_union_left _ h)
  have hu_bad : u ∈ badSet G s := by
    refine Set.mem_biUnion (x := T) ?_ ⟨hu_s, hadj⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_powerset.mpr hTs, hT⟩
  exact hu (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr hu_bad))

/-! ### Part 3: Lower Bound on Labeled Subgraphs -/

private lemma exists_distinct_in_infinite {V : Type*} :
    ∀ (r : ℕ) (F : Fin r → Set V) (_ : ∀ i, (F i).Infinite) (avoid : Finset V),
      ∃ g : Fin r ↪ V, ∀ i, g i ∈ F i ∧ g i ∉ avoid
  | 0, _, _, _ => ⟨⟨Fin.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩
  | r + 1, F, hF, avoid => by
      obtain ⟨g, hg⟩ := exists_distinct_in_infinite r
        (fun i => F i.castSucc) (fun i => hF i.castSucc) avoid
      let used : Finset V := avoid ∪ Finset.univ.image g
      obtain ⟨x, hxF, hxused⟩ := (hF (Fin.last r)).exists_notMem_finset used
      have hx_avoid : x ∉ avoid := fun h => hxused (Finset.mem_union_left _ h)
      have hx_g : ∀ i : Fin r, g i ≠ x := fun i h =>
        hxused (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩))
      let g' : Fin (r + 1) → V := Fin.lastCases x g
      have hg'_inj : Function.Injective g' := by
        intro i j hij
        induction i using Fin.lastCases with
        | last =>
          induction j using Fin.lastCases with
          | last => rfl
          | cast j' =>
            exfalso; exact hx_g j' (by simpa [g'] using hij.symm)
        | cast i' =>
          induction j using Fin.lastCases with
          | last =>
            exfalso; exact hx_g i' (by simpa [g'] using hij)
          | cast j' =>
            exact congrArg Fin.castSucc (g.injective (by simpa [g'] using hij))
      refine ⟨⟨g', hg'_inj⟩, fun i => ?_⟩
      induction i using Fin.lastCases with
      | last => simpa [g'] using ⟨hxF, hx_avoid⟩
      | cast i' => simpa [g'] using hg i'

private lemma card_labeledSubgraphs_ge {V : Type*} [Infinite V] (G : SimpleGraph V)
    (s : Finset V) {n : ℕ} (hn : s.card ≤ n) :
    (M_inf G s).card ^ (n - s.card) ≤ (labeledSubgraphs G n).card := by
  let k := s.card
  let e_s : Fin k ≃ s := s.equivFin.symm
  let build : (Fin (n - k) → M_inf G s) → SimpleGraph (Fin n) := fun f =>
    { Adj := fun i j =>
        (∃ (hi : i.1 < k) (hj : k ≤ j.1),
          (e_s ⟨i.1, hi⟩).1 ∈ (f ⟨j.1 - k, by omega⟩).1) ∨
        (∃ (hj : j.1 < k) (hi : k ≤ i.1),
          (e_s ⟨j.1, hj⟩).1 ∈ (f ⟨i.1 - k, by omega⟩).1)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun i h => by rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega⟩ }
  have hmem : ∀ f : Fin (n - k) → M_inf G s, build f ∈ labeledSubgraphs G n := by
    intro f
    rw [labeledSubgraphs, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hinf : ∀ r : Fin (n - k), (adjOutside G s (f r).1).Infinite :=
      fun r => (Finset.mem_filter.mp (f r).2).2
    obtain ⟨g, hg⟩ := exists_distinct_in_infinite (n - k)
      (fun r => adjOutside G s (f r).1) hinf s
    let emb : Fin n → V := fun i =>
      if h : i.1 < k then (e_s ⟨i.1, h⟩).1 else g ⟨i.1 - k, by omega⟩
    have hemb_inj : Function.Injective emb := by
      intro i j hij
      dsimp only [emb] at hij
      split_ifs at hij with hi hj hj
      · have h1 : (⟨i.1, hi⟩ : Fin k) = ⟨j.1, hj⟩ :=
          e_s.injective (Subtype.ext hij)
        exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) h1)
      · exfalso; exact (hg ⟨j.1 - k, by omega⟩).2 (hij ▸ (e_s ⟨i.1, hi⟩).2)
      · exfalso; exact (hg ⟨i.1 - k, by omega⟩).2 (hij.symm ▸ (e_s ⟨j.1, hj⟩).2)
      · have h1 : (⟨i.1 - k, by omega⟩ : Fin (n - k)) = ⟨j.1 - k, by omega⟩ :=
          g.injective hij
        have h2 : i.1 - k = j.1 - k := congrArg Fin.val h1
        exact Fin.ext (by omega)
    refine ⟨⟨emb, hemb_inj⟩, fun i j hadj => ?_⟩
    rcases hadj with ⟨hi, hj, hT⟩ | ⟨hj, hi, hT⟩
    · have hj' : ¬ j.1 < k := by omega
      simp only [Function.Embedding.coeFn_mk, emb, hi, hj', ↓reduceDIte]
      exact ((hg ⟨j.1 - k, by omega⟩).1.2 _ hT).symm
    · have hi' : ¬ i.1 < k := by omega
      simp only [Function.Embedding.coeFn_mk, emb, hi', hj, ↓reduceDIte]
      exact (hg ⟨i.1 - k, by omega⟩).1.2 _ hT
  have hinj : Function.Injective build := by
    intro f₁ f₂ hEq
    funext r
    apply Subtype.ext
    ext v
    have hsub₁ : (f₁ r).1 ⊆ s := Finset.mem_powerset.mp (Finset.mem_filter.mp (f₁ r).2).1
    have hsub₂ : (f₂ r).1 ⊆ s := Finset.mem_powerset.mp (Finset.mem_filter.mp (f₂ r).2).1
    by_cases hv : v ∈ s
    · let j : Fin k := e_s.symm ⟨v, hv⟩
      have hjv : (e_s j).1 = v := congrArg Subtype.val (e_s.apply_symm_apply ⟨v, hv⟩)
      have h1 : (build f₁).Adj ⟨j.1, by omega⟩ ⟨k + r.1, by omega⟩ ↔ v ∈ (f₁ r).1 := by
        constructor
        · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, _⟩)
          · have hsub : (⟨(⟨k + r.1, by omega⟩ : Fin n).1 - k, by dsimp; omega⟩ : Fin (n - k)) = r :=
              Fin.ext (by dsimp; omega)
            rw [hsub] at h3
            rwa [← hjv]
          · dsimp at h1 h2; omega
        · intro h3
          left
          refine ⟨j.2, by dsimp; omega, ?_⟩
          have hsub : (⟨(⟨k + r.1, by omega⟩ : Fin n).1 - k, by dsimp; omega⟩ : Fin (n - k)) = r :=
            Fin.ext (by dsimp; omega)
          rw [hsub, hjv]
          exact h3
      have h2 : (build f₂).Adj ⟨j.1, by omega⟩ ⟨k + r.1, by omega⟩ ↔ v ∈ (f₂ r).1 := by
        constructor
        · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, _⟩)
          · have hsub : (⟨(⟨k + r.1, by omega⟩ : Fin n).1 - k, by dsimp; omega⟩ : Fin (n - k)) = r :=
              Fin.ext (by dsimp; omega)
            rw [hsub] at h3
            rwa [← hjv]
          · dsimp at h1 h2; omega
        · intro h3
          left
          refine ⟨j.2, by dsimp; omega, ?_⟩
          have hsub : (⟨(⟨k + r.1, by omega⟩ : Fin n).1 - k, by dsimp; omega⟩ : Fin (n - k)) = r :=
            Fin.ext (by dsimp; omega)
          rw [hsub, hjv]
          exact h3
      rw [← h1, hEq, h2]
    · exact ⟨fun h => (hv (hsub₁ h)).elim, fun h => (hv (hsub₂ h)).elim⟩
  have hcard : (Finset.univ : Finset (Fin (n - k) → M_inf G s)).card ≤
      (labeledSubgraphs G n).card :=
    Finset.card_le_card_of_injOn build (fun f _ => hmem f) (fun _ _ _ _ h => hinj h)
  simpa [Fintype.card_pi, k] using hcard

/-! ### Part 4: Encoding Subgraphs and Edge Count Bounds -/

private lemma edge_ncard_bounds {n : ℕ} (H : SimpleGraph (Fin n)) (I : Finset (Fin n))
    (hind : ∀ i ∈ I, ∀ j ∈ I, ¬ H.Adj i j) :
    (∑ i ∈ I, H.degree i) ≤ H.edgeSet.ncard ∧
    H.edgeSet.ncard ≤ (∑ i ∈ I, H.degree i) + Iᶜ.card ^ 2 := by
  have he : H.edgeSet.ncard = H.edgeFinset.card := by
    change Nat.card H.edgeSet = _
    rw [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card]
  rw [he]
  let E₁ := H.edgeFinset.filter fun e => ∃ i ∈ I, i ∈ e
  let E₂ := H.edgeFinset.filter fun e => ¬ ∃ i ∈ I, i ∈ e
  have hsplit : H.edgeFinset.card = E₁.card + E₂.card := by
    have h := Finset.sum_filter_add_sum_filter_not H.edgeFinset
      (fun e => ∃ i ∈ I, i ∈ e) (fun _ => (1 : ℕ))
    simpa [E₁, E₂] using h.symm
  have hE₁ : E₁.card = ∑ i ∈ I, H.degree i := by
    let D := I.sigma fun i => H.neighborFinset i
    have hD : D.card = ∑ i ∈ I, H.degree i := by
      simp [D, Finset.card_sigma, SimpleGraph.card_neighborFinset_eq_degree]
    rw [← hD]
    symm
    apply Finset.card_bij (fun p _ => s(p.1, p.2))
    · rintro ⟨i, j⟩ hp
      rw [Finset.mem_sigma, SimpleGraph.mem_neighborFinset] at hp
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      exact ⟨hp.2, i, hp.1, Sym2.mem_mk_left i j⟩
    · rintro ⟨i₁, j₁⟩ hp₁ ⟨i₂, j₂⟩ hp₂ hEq
      rw [Finset.mem_sigma, SimpleGraph.mem_neighborFinset] at hp₁ hp₂
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exfalso; exact hind i₁ hp₁.1 j₁ hp₂.1 hp₁.2
    · intro e he₁
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he₁
      rcases he₁ with ⟨heH, i, hiI, hie⟩
      obtain ⟨j, rfl⟩ := Sym2.mem_iff_exists.mp hie
      exact ⟨⟨i, j⟩, Finset.mem_sigma.mpr ⟨hiI, (H.mem_neighborFinset i j).mpr heH⟩, rfl⟩
  have hE₂ : E₂.card ≤ Iᶜ.card ^ 2 := by
    have hsub : E₂ ⊆ (Iᶜ ×ˢ Iᶜ).image (fun p : Fin n × Fin n => s(p.1, p.2)) := by
      intro e he₂
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he₂
      rcases e with ⟨a, b⟩
      rw [Finset.mem_image]
      refine ⟨(a, b), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
      · rw [Finset.mem_compl]; intro ha; exact he₂.2 ⟨a, ha, Sym2.mem_mk_left a b⟩
      · rw [Finset.mem_compl]; intro hb; exact he₂.2 ⟨b, hb, Sym2.mem_mk_right a b⟩
    calc
      E₂.card ≤ ((Iᶜ ×ˢ Iᶜ).image (fun p : Fin n × Fin n => s(p.1, p.2))).card :=
        Finset.card_le_card hsub
      _ ≤ (Iᶜ ×ˢ Iᶜ).card := Finset.card_image_le
      _ = Iᶜ.card ^ 2 := by rw [Finset.card_product, sq]
  omega

private noncomputable def embOf {V : Type*} [Infinite V] (G : SimpleGraph V) (n : ℕ)
    (H : SimpleGraph (Fin n)) : Fin n ↪ V :=
  if h : EmbedsAsSubgraph H G then Classical.choose h
  else Fin.valEmbedding.trans (Infinite.natEmbedding V)

private lemma embOf_adj {V : Type*} [Infinite V] {G : SimpleGraph V} {n : ℕ}
    {H : SimpleGraph (Fin n)} (hH : H ∈ labeledSubgraphs G n) {i j : Fin n}
    (hadj : H.Adj i j) : G.Adj (embOf G n H i) (embOf G n H j) := by
  have hemb : EmbedsAsSubgraph H G := (Finset.mem_filter.mp hH).2
  simpa only [embOf, hemb, ↓reduceDIte] using Classical.choose_spec hemb i j hadj

private noncomputable def encPi {V : Type*} [Infinite V] (G : SimpleGraph V) (s : Finset V)
    (n : ℕ) (H : SimpleGraph (Fin n)) : coreSet G s → Option (Fin n) := fun v =>
  if h : ∃ i : Fin n, embOf G n H i = v.1 then some (Classical.choose h) else none

private lemma encPi_eq_some_iff {V : Type*} [Infinite V] (G : SimpleGraph V) (s : Finset V)
    (n : ℕ) (H : SimpleGraph (Fin n)) (v : coreSet G s) (i : Fin n) :
    encPi G s n H v = some i ↔ embOf G n H i = v.1 := by
  dsimp only [encPi]
  split_ifs with h
  · constructor
    · intro hEq
      have hi : Classical.choose h = i := Option.some.inj hEq
      rw [← hi]; exact Classical.choose_spec h
    · intro he
      congr 1
      exact (embOf G n H).injective ((Classical.choose_spec h).trans he.symm)
  · constructor
    · intro hEq; cases hEq
    · intro he; exfalso; exact h ⟨i, he⟩

private noncomputable def encH0 {V : Type*} [Infinite V] (G : SimpleGraph V) (s : Finset V)
    (n : ℕ) (H : SimpleGraph (Fin n)) : SimpleGraph (coreSet G s) where
  Adj u v := ∃ i j : Fin n, encPi G s n H u = some i ∧ encPi G s n H v = some j ∧ H.Adj i j
  symm := ⟨by
    rintro _ _ ⟨i, j, hi, hj, hadj⟩
    exact ⟨j, i, hj, hi, hadj.symm⟩⟩
  loopless := ⟨by
    rintro u ⟨i, j, hi, hj, hadj⟩
    have hEq : i = j := Option.some.inj (hi.symm.trans hj)
    subst hEq; exact H.ne_of_adj hadj rfl⟩

private noncomputable def goodVerts {V : Type*} (G : SimpleGraph V) (s : Finset V) {n : ℕ}
    (π : coreSet G s → Option (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i => ∀ v : coreSet G s, π v ≠ some i

private lemma mem_goodVerts_iff {V : Type*} [Infinite V] (G : SimpleGraph V) (s : Finset V)
    (n : ℕ) (H : SimpleGraph (Fin n)) (i : Fin n) :
    i ∈ goodVerts G s (encPi G s n H) ↔ embOf G n H i ∉ coreSet G s := by
  simp only [goodVerts, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
    encPi_eq_some_iff]
  constructor
  · intro h hmem; exact h ⟨embOf G n H i, hmem⟩ rfl
  · intro h v hv; exact h (hv ▸ v.2)

private lemma compl_goodVerts_card_le {V : Type*} [Infinite V] (G : SimpleGraph V) (s : Finset V)
    (n : ℕ) (H : SimpleGraph (Fin n)) :
    (goodVerts G s (encPi G s n H))ᶜ.card ≤ (coreSet G s).card := by
  have hcard : (goodVerts G s (encPi G s n H))ᶜ.card ≤ (coreSet G s).card := by
    apply Finset.card_le_card_of_injOn (embOf G n H)
    · intro i hi
      rw [Finset.mem_coe, Finset.mem_compl, mem_goodVerts_iff, not_not] at hi
      exact hi
    · intro i _ j _ hEq; exact (embOf G n H).injective hEq
  exact hcard

private lemma goodVerts_indep {V : Type*} [Infinite V] {G : SimpleGraph V} {s : Finset V}
    (hs : ∀ a b, G.Adj a b → a ∈ s ∨ b ∈ s) {n : ℕ} {H : SimpleGraph (Fin n)}
    (hH : H ∈ labeledSubgraphs G n) :
    ∀ i ∈ goodVerts G s (encPi G s n H), ∀ j ∈ goodVerts G s (encPi G s n H), ¬ H.Adj i j := by
  intro i hi j hj hadj
  rw [mem_goodVerts_iff] at hi hj
  rcases hs _ _ (embOf_adj hH hadj) with h | h
  · exact hi (Finset.mem_union_left _ h)
  · exact hj (Finset.mem_union_left _ h)

private lemma neighbor_image_mem_M_inf {V : Type*} [Infinite V] {G : SimpleGraph V}
    {s : Finset V} (hs : ∀ a b, G.Adj a b → a ∈ s ∨ b ∈ s) {n : ℕ}
    {H : SimpleGraph (Fin n)} (hH : H ∈ labeledSubgraphs G n)
    {i : Fin n} (hi : i ∈ goodVerts G s (encPi G s n H)) :
    (H.neighborFinset i).image (embOf G n H) ∈ M_inf G s := by
  rw [mem_goodVerts_iff] at hi
  apply mem_M_inf_of_not_mem_coreSet G s _ hi
  · intro v hv
    rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
    have hadj := embOf_adj hH ((H.mem_neighborFinset i j).mp hj)
    rcases hs _ _ hadj with h | h
    · exfalso; exact hi (Finset.mem_union_left _ h)
    · exact h
  · intro v hv
    rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
    exact embOf_adj hH ((H.mem_neighborFinset i j).mp hj)

private lemma fiber_inj {V : Type*} [Infinite V] {G : SimpleGraph V} {s : Finset V}
    (hs : ∀ a b, G.Adj a b → a ∈ s ∨ b ∈ s) {n : ℕ}
    {π : coreSet G s → Option (Fin n)} {H₀ : SimpleGraph (coreSet G s)}
    {H₁ H₂ : SimpleGraph (Fin n)}
    (h₁ : H₁ ∈ labeledSubgraphs G n) (h₂ : H₂ ∈ labeledSubgraphs G n)
    (hp₁ : encPi G s n H₁ = π) (hp₂ : encPi G s n H₂ = π)
    (h0₁ : encH0 G s n H₁ = H₀) (h0₂ : encH0 G s n H₂ = H₀)
    (hf : ∀ i : goodVerts G s π,
      (H₁.neighborFinset i.1).image (embOf G n H₁) =
      (H₂.neighborFinset i.1).image (embOf G n H₂)) :
    H₁ = H₂ := by
  ext i j
  have h12 : ∀ a b, a ∈ goodVerts G s π → b ∉ goodVerts G s π → (H₁.Adj a b ↔ H₂.Adj a b) := by
    intro a b ha hb
    have hnot : ¬ ∀ v : coreSet G s, π v ≠ some b := by
      simpa [goodVerts] using hb
    push Not at hnot
    obtain ⟨v, hv⟩ := hnot
    have he₁ : embOf G n H₁ b = v.1 := (encPi_eq_some_iff G s n H₁ v b).mp (hp₁.symm ▸ hv)
    have he₂ : embOf G n H₂ b = v.1 := (encPi_eq_some_iff G s n H₂ v b).mp (hp₂.symm ▸ hv)
    have hmem₁ : H₁.Adj a b ↔ v.1 ∈ (H₁.neighborFinset a).image (embOf G n H₁) := by
      rw [Finset.mem_image]
      constructor
      · intro hadj; exact ⟨b, (H₁.mem_neighborFinset a b).mpr hadj, he₁⟩
      · rintro ⟨b', hb', hEq⟩
        have hbEq : b' = b := (embOf G n H₁).injective (hEq.trans he₁.symm)
        subst hbEq; exact (H₁.mem_neighborFinset a b').mp hb'
    have hmem₂ : H₂.Adj a b ↔ v.1 ∈ (H₂.neighborFinset a).image (embOf G n H₂) := by
      rw [Finset.mem_image]
      constructor
      · intro hadj; exact ⟨b, (H₂.mem_neighborFinset a b).mpr hadj, he₂⟩
      · rintro ⟨b', hb', hEq⟩
        have hbEq : b' = b := (embOf G n H₂).injective (hEq.trans he₂.symm)
        subst hbEq; exact (H₂.mem_neighborFinset a b').mp hb'
    rw [hmem₁, hmem₂, hf ⟨a, ha⟩]
  by_cases hi : i ∈ goodVerts G s π
  · by_cases hj : j ∈ goodVerts G s π
    · have n1 := goodVerts_indep hs h₁ i (hp₁.symm ▸ hi) j (hp₁.symm ▸ hj)
      have n2 := goodVerts_indep hs h₂ i (hp₂.symm ▸ hi) j (hp₂.symm ▸ hj)
      exact ⟨fun h => (n1 h).elim, fun h => (n2 h).elim⟩
    · exact h12 i j hi hj
  · by_cases hj : j ∈ goodVerts G s π
    · rw [H₁.adj_comm, H₂.adj_comm]; exact h12 j i hj hi
    · have hni : ¬ ∀ u : coreSet G s, π u ≠ some i := by simpa [goodVerts] using hi
      have hnj : ¬ ∀ v : coreSet G s, π v ≠ some j := by simpa [goodVerts] using hj
      push Not at hni hnj
      obtain ⟨u, hu⟩ := hni
      obtain ⟨v, hv⟩ := hnj
      have hH₁ : H₁.Adj i j ↔ H₀.Adj u v := by
        rw [← h0₁]
        constructor
        · intro hadj; exact ⟨i, j, hp₁.symm ▸ hu, hp₁.symm ▸ hv, hadj⟩
        · rintro ⟨i', j', hi', hj', hadj⟩
          have ei : i' = i := Option.some.inj (hi'.symm.trans (hp₁.symm ▸ hu))
          have ej : j' = j := Option.some.inj (hj'.symm.trans (hp₁.symm ▸ hv))
          rwa [← ei, ← ej]
      have hH₂ : H₂.Adj i j ↔ H₀.Adj u v := by
        rw [← h0₂]
        constructor
        · intro hadj; exact ⟨i, j, hp₂.symm ▸ hu, hp₂.symm ▸ hv, hadj⟩
        · rintro ⟨i', j', hi', hj', hadj⟩
          have ei : i' = i := Option.some.inj (hi'.symm.trans (hp₂.symm ▸ hu))
          have ej : j' = j := Option.some.inj (hj'.symm.trans (hp₂.symm ▸ hv))
          rwa [← ei, ← ej]
      rw [hH₁, hH₂]

/-! ### Part 5: Deviating Subgraphs Bound and Convergence of Density -/

private noncomputable def mu {V : Type*} (G : SimpleGraph V) (s : Finset V) : ℝ :=
  (∑ T ∈ M_inf G s, (T.card : ℝ)) / ((M_inf G s).card : ℝ)

private lemma mu_nonneg_and_le {V : Type*} [Infinite V] (G : SimpleGraph V) (s : Finset V) :
    0 ≤ mu G s ∧ mu G s ≤ (s.card : ℝ) := by
  have hD : (0 : ℝ) < (M_inf G s).card := by exact_mod_cast M_inf_card_pos G s
  constructor
  · unfold mu; positivity
  · unfold mu
    rw [div_le_iff₀ hD]
    calc
      ∑ T ∈ M_inf G s, (T.card : ℝ)
          ≤ ∑ _T ∈ M_inf G s, (s.card : ℝ) := by
            apply Finset.sum_le_sum
            intro T hT
            exact_mod_cast Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1)
      _ = (s.card : ℝ) * ((M_inf G s).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma bad_graphs_card_le {V : Type*} [Infinite V] {G : SimpleGraph V} {s : Finset V}
    (hs : ∀ a b, G.Adj a b → a ∈ s ∨ b ∈ s) {ε : ℝ} (hε : 0 < ε) :
    let k : ℝ := s.card
    let m : ℕ := (coreSet G s).card
    let δ : ℝ := ε / 4
    let t := min (δ / (4 * (k ^ 2 + 1))) (1 / (k + 1))
    let c := t * δ / 2
    ∀ n : ℕ, 0 < n → (m : ℝ) ^ 2 + (m : ℝ) * mu G s ≤ (ε / 4) * (n : ℝ) →
      (((labeledSubgraphs G n).filter fun H =>
          ε / 2 < |(H.edgeSet.ncard : ℝ) / (n : ℝ) - mu G s|).card : ℝ) ≤
        (Fintype.card (SimpleGraph (coreSet G s)) : ℝ) * ((n + 1 : ℝ) ^ m) *
          (2 * ((M_inf G s).card : ℝ) ^ n * Real.exp (c * (m : ℝ)) *
            Real.exp (- c * (n : ℝ))) := by
  intro k m δ t c n hn hlarge
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have hD_pos : (0 : ℝ) < (M_inf G s).card := by exact_mod_cast M_inf_card_pos G s
  have hD_ge1 : (1 : ℝ) ≤ (M_inf G s).card := by exact_mod_cast M_inf_card_pos G s
  have hmu := mu_nonneg_and_le G s
  have hc_pos : 0 < c := by
    have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
    dsimp [c]; positivity
  let Bad := (labeledSubgraphs G n).filter fun H =>
    ε / 2 < |(H.edgeSet.ncard : ℝ) / (n : ℝ) - mu G s|
  let enc := fun H : SimpleGraph (Fin n) => (encPi G s n H, encH0 G s n H)
  have hfib : Bad.card = ∑ p : (coreSet G s → Option (Fin n)) × SimpleGraph (coreSet G s),
      (Bad.filter fun H => enc H = p).card := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := enc) (s := Bad) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
  have hfib_bound : ∀ p : (coreSet G s → Option (Fin n)) × SimpleGraph (coreSet G s),
      ((Bad.filter fun H => enc H = p).card : ℝ) ≤
        2 * ((M_inf G s).card : ℝ) ^ n * Real.exp (c * (m : ℝ)) * Real.exp (- c * (n : ℝ)) := by
    rintro ⟨π, H₀⟩
    let F := Bad.filter fun H => enc H = (π, H₀)
    by_cases hFempty : F = ∅
    · change (F.card : ℝ) ≤ _
      rw [hFempty, Finset.card_empty, Nat.cast_zero]; positivity
    obtain ⟨H_wit, hH_wit⟩ := Finset.nonempty_iff_ne_empty.mpr hFempty
    have hpi_wit : encPi G s n H_wit = π := congrArg Prod.fst (Finset.mem_filter.mp hH_wit).2
    let I := goodVerts G s π
    have hI_compl : Iᶜ.card ≤ m := by
      dsimp only [I, m]; rw [← hpi_wit]; exact compl_goodVerts_card_le G s n H_wit
    have hI_add : I.card + Iᶜ.card = n := by
      have h := Finset.card_add_card_compl I
      simp only [Fintype.card_fin] at h
      exact h
    have hI_le_n : I.card ≤ n := by omega
    have hn_sub_I : (n : ℝ) - (I.card : ℝ) ≤ (m : ℝ) := by
      have : n - I.card ≤ m := by omega
      have hle : (I.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hI_le_n
      have hcast : ((n - I.card : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
      rwa [Nat.cast_sub hI_le_n] at hcast
    let y : M_inf G s → ℝ := fun T => (T.1.card : ℝ) - mu G s
    have hysum : ∑ x : M_inf G s, y x = 0 := by
      simp only [y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_coe, nsmul_eq_mul]
      rw [Finset.sum_coe_sort (M_inf G s) (fun T => (T.card : ℝ))]
      unfold mu
      field_simp [hD_pos.ne']
      ring
    have hybd : ∀ x : M_inf G s, |y x| ≤ k := by
      intro x
      have hx_le : (x.1.card : ℝ) ≤ k := by
        dsimp only [k]
        exact_mod_cast Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp x.2).1)
      have hx_nn : 0 ≤ (x.1.card : ℝ) := Nat.cast_nonneg _
      rw [abs_le]
      exact ⟨by linarith [hmu.2], by linarith [hmu.1]⟩
    let Target := Finset.univ.filter fun f : I → M_inf G s =>
      δ * (Fintype.card I : ℝ) ≤ |∑ i : I, y (f i)|
    let toF : SimpleGraph (Fin n) → (I → M_inf G s) := fun H i =>
      if h : (H.neighborFinset i.1).image (embOf G n H) ∈ M_inf G s
      then ⟨(H.neighborFinset i.1).image (embOf G n H), h⟩
      else ⟨∅, empty_mem_M_inf G s⟩
    have hcard_F : F.card ≤ Target.card := by
      apply Finset.card_le_card_of_injOn toF
      · intro H hHF
        have hBad := (Finset.mem_filter.mp hHF).1
        have hEnc := (Finset.mem_filter.mp hHF).2
        have hH := (Finset.mem_filter.mp hBad).1
        have hdev := (Finset.mem_filter.mp hBad).2
        have hp : encPi G s n H = π := congrArg Prod.fst hEnc
        have hdeg_eq : ∀ i : I, ((toF H i).1.card : ℝ) = (H.degree i.1 : ℝ) := by
          intro i
          have hmem : (H.neighborFinset i.1).image (embOf G n H) ∈ M_inf G s :=
            neighbor_image_mem_M_inf hs hH (hp.symm ▸ i.2)
          simp only [toF, hmem, ↓reduceDIte]
          rw [Finset.card_image_of_injective _ (embOf G n H).injective,
            SimpleGraph.card_neighborFinset_eq_degree]
        have hsum_deg : ∑ i : I, ((toF H i).1.card : ℝ) = ∑ i ∈ I, (H.degree i : ℝ) := by
          rw [← Finset.sum_coe_sort I (fun i => (H.degree i : ℝ))]
          exact Finset.sum_congr rfl fun i _ => hdeg_eq i
        have hedge := edge_ncard_bounds H I (fun i hi j hj =>
          goodVerts_indep hs hH i (hp.symm ▸ hi) j (hp.symm ▸ hj))
        have hedge1 : (∑ i ∈ I, (H.degree i : ℝ)) ≤ (H.edgeSet.ncard : ℝ) := by
          exact_mod_cast hedge.1
        have hedge2 : (H.edgeSet.ncard : ℝ) ≤ (∑ i ∈ I, (H.degree i : ℝ)) + (m : ℝ) ^ 2 := by
          have h1 : (H.edgeSet.ncard : ℝ) ≤ (∑ i ∈ I, (H.degree i : ℝ)) + (Iᶜ.card : ℝ) ^ 2 := by
            exact_mod_cast hedge.2
          have h2 : (Iᶜ.card : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by
            have : (Iᶜ.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hI_compl
            nlinarith [Nat.cast_nonneg (α := ℝ) Iᶜ.card]
          linarith
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have hdev_n : (ε / 2) * (n : ℝ) < |(H.edgeSet.ncard : ℝ) - (n : ℝ) * mu G s| := by
          have h1 := mul_lt_mul_of_pos_right hdev hn_pos
          have h2 : |(H.edgeSet.ncard : ℝ) / (n : ℝ) - mu G s| * (n : ℝ) =
              |(H.edgeSet.ncard : ℝ) - (n : ℝ) * mu G s| := by
            calc
              |(H.edgeSet.ncard : ℝ) / (n : ℝ) - mu G s| * (n : ℝ)
                  = |(H.edgeSet.ncard : ℝ) / (n : ℝ) - mu G s| * |(n : ℝ)| := by
                      rw [abs_of_pos hn_pos]
              _ = |((H.edgeSet.ncard : ℝ) / (n : ℝ) - mu G s) * (n : ℝ)| :=
                    (abs_mul _ _).symm
              _ = |(H.edgeSet.ncard : ℝ) - (n : ℝ) * mu G s| := by
                    rw [sub_mul, div_mul_cancel₀ _ hn_pos.ne', mul_comm (mu G s)]
          linarith
        have hsum_y : ∑ i : I, y (toF H i) =
            (∑ i ∈ I, (H.degree i : ℝ)) - (I.card : ℝ) * mu G s := by
          simp only [y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_coe, nsmul_eq_mul, hsum_deg]
        have hdiff_le : |(H.edgeSet.ncard : ℝ) - (n : ℝ) * mu G s| ≤
            |∑ i : I, y (toF H i)| + ((m : ℝ) ^ 2 + (m : ℝ) * mu G s) := by
          rw [hsum_y]
          have htri : |(H.edgeSet.ncard : ℝ) - (n : ℝ) * mu G s| ≤
              |((H.edgeSet.ncard : ℝ) - ∑ i ∈ I, (H.degree i : ℝ)) -
                ((n : ℝ) - (I.card : ℝ)) * mu G s| +
              |(∑ i ∈ I, (H.degree i : ℝ)) - (I.card : ℝ) * mu G s| := by
            have hEq : (H.edgeSet.ncard : ℝ) - (n : ℝ) * mu G s =
                (((H.edgeSet.ncard : ℝ) - ∑ i ∈ I, (H.degree i : ℝ)) -
                  ((n : ℝ) - (I.card : ℝ)) * mu G s) +
                ((∑ i ∈ I, (H.degree i : ℝ)) - (I.card : ℝ) * mu G s) := by ring
            rw [hEq]; exact abs_add_le _ _
          have herr : |((H.edgeSet.ncard : ℝ) - ∑ i ∈ I, (H.degree i : ℝ)) -
              ((n : ℝ) - (I.card : ℝ)) * mu G s| ≤ (m : ℝ) ^ 2 + (m : ℝ) * mu G s := by
            rw [abs_le]
            have hnn1 : 0 ≤ ((n : ℝ) - (I.card : ℝ)) * mu G s :=
              mul_nonneg (by linarith [show (I.card : ℝ) ≤ (n : ℝ) from by exact_mod_cast hI_le_n]) hmu.1
            have hle1 : ((n : ℝ) - (I.card : ℝ)) * mu G s ≤ (m : ℝ) * mu G s :=
              mul_le_mul_of_nonneg_right hn_sub_I hmu.1
            exact ⟨by linarith [sq_nonneg (m : ℝ)], by linarith⟩
          linarith
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hcard_le : (Fintype.card I : ℝ) ≤ (n : ℝ) := by
          rw [Fintype.card_coe]; exact_mod_cast hI_le_n
        have h1 : δ * (Fintype.card I : ℝ) ≤ δ * (n : ℝ) :=
          mul_le_mul_of_nonneg_left hcard_le hδ.le
        have h2 : δ * (n : ℝ) ≤ |∑ i : I, y (toF H i)| := by
          dsimp only [δ]; linarith
        exact h1.trans h2
      · intro H₁ h₁ H₂ h₂ hEq
        have hH₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1
        have hH₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1
        have he₁ := (Finset.mem_filter.mp h₁).2
        have he₂ := (Finset.mem_filter.mp h₂).2
        have hp₁ : encPi G s n H₁ = π := congrArg Prod.fst he₁
        have hp₂ : encPi G s n H₂ = π := congrArg Prod.fst he₂
        apply fiber_inj hs hH₁ hH₂ hp₁ hp₂ (congrArg Prod.snd he₁) (congrArg Prod.snd he₂)
        intro i
        have hmem₁ : (H₁.neighborFinset i.1).image (embOf G n H₁) ∈ M_inf G s :=
          neighbor_image_mem_M_inf hs hH₁ (by rw [hp₁]; exact i.2)
        have hmem₂ : (H₂.neighborFinset i.1).image (embOf G n H₂) ∈ M_inf G s :=
          neighbor_image_mem_M_inf hs hH₂ (by rw [hp₂]; exact i.2)
        have hi := congrArg (fun f => (f i).1) hEq
        simpa only [toF, hmem₁, hmem₂, ↓reduceDIte] using hi
    have hch : (Target.card : ℝ) ≤
        2 * (Fintype.card (M_inf G s) : ℝ) ^ (Fintype.card I) *
          Real.exp (- c * (Fintype.card I : ℝ)) := by
      convert chernoff_two_sided (I := I) y k δ hk hδ hysum hybd using 2
      congr 1
      ext f
      simp [Target]
    have hF_real : (F.card : ℝ) ≤ (Target.card : ℝ) := by exact_mod_cast hcard_F
    change (F.card : ℝ) ≤ _
    refine hF_real.trans (hch.trans ?_)
    rw [Fintype.card_coe, Fintype.card_coe]
    have hpow : ((M_inf G s).card : ℝ) ^ I.card ≤ ((M_inf G s).card : ℝ) ^ n :=
      pow_le_pow_right₀ hD_ge1 hI_le_n
    have hexp : Real.exp (- c * (I.card : ℝ)) ≤
        Real.exp (c * (m : ℝ)) * Real.exp (- c * (n : ℝ)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith
    have hmul : ((M_inf G s).card : ℝ) ^ I.card * Real.exp (- c * (I.card : ℝ)) ≤
        ((M_inf G s).card : ℝ) ^ n * (Real.exp (c * (m : ℝ)) * Real.exp (- c * (n : ℝ))) :=
      mul_le_mul hpow hexp (Real.exp_pos _).le (by positivity)
    have hmul2 := mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 2)
    simpa only [mul_assoc] using hmul2
  have hsum : (Bad.card : ℝ) ≤
      ∑ _p : (coreSet G s → Option (Fin n)) × SimpleGraph (coreSet G s),
        (2 * ((M_inf G s).card : ℝ) ^ n * Real.exp (c * (m : ℝ)) * Real.exp (- c * (n : ℝ))) := by
    rw [hfib, Nat.cast_sum]
    exact Finset.sum_le_sum fun p _ => hfib_bound p
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_coe] at hsum
  push_cast at hsum
  linarith

private lemma poly_exp_tendsto_zero (m : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ m * Real.exp (- c * (n : ℝ))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => x ^ m * Real.exp (- x)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m
  have h2 : Tendsto (fun n : ℕ => c * ((n : ℝ) + 1)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop hc
  have h3 := h1.comp h2
  have h4 := h3.const_mul (Real.exp c / c ^ m)
  rw [mul_zero] at h4
  refine h4.congr fun n => ?_
  dsimp only [Function.comp_def]
  have hcm : c ^ m ≠ 0 := pow_ne_zero m hc.ne'
  rw [mul_pow]
  have hexp : Real.exp c * Real.exp (- (c * ((n : ℝ) + 1))) = Real.exp (- c * (n : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    Real.exp c / c ^ m * (c ^ m * ((n : ℝ) + 1) ^ m * Real.exp (- (c * ((n : ℝ) + 1))))
        = (Real.exp c * Real.exp (- (c * ((n : ℝ) + 1)))) * ((n : ℝ) + 1) ^ m := by
            field_simp [hcm]
    _ = ((n : ℝ) + 1) ^ m * Real.exp (- c * (n : ℝ)) := by
            rw [hexp, mul_comm]

private lemma edge_ncard_le_uniform {V : Type*} [Infinite V] {G : SimpleGraph V} {s : Finset V}
    (hs : ∀ a b, G.Adj a b → a ∈ s ∨ b ∈ s) {n : ℕ} {H : SimpleGraph (Fin n)}
    (hH : H ∈ labeledSubgraphs G n) :
    (H.edgeSet.ncard : ℝ) ≤ (n : ℝ) * (s.card : ℝ) + ((coreSet G s).card : ℝ) ^ 2 := by
  let I := goodVerts G s (encPi G s n H)
  have hedge := edge_ncard_bounds H I (goodVerts_indep hs hH)
  have h1 : (H.edgeSet.ncard : ℝ) ≤ (∑ i ∈ I, (H.degree i : ℝ)) + (Iᶜ.card : ℝ) ^ 2 := by
    exact_mod_cast hedge.2
  have h2 : ∑ i ∈ I, (H.degree i : ℝ) ≤ (n : ℝ) * (s.card : ℝ) := by
    have hdeg : ∀ i ∈ I, (H.degree i : ℝ) ≤ (s.card : ℝ) := by
      intro i hi
      have hmem := neighbor_image_mem_M_inf hs hH hi
      have hsub : (H.neighborFinset i).image (embOf G n H) ⊆ s :=
        Finset.mem_powerset.mp (Finset.mem_filter.mp hmem).1
      have hcard : H.degree i ≤ s.card := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree,
          ← Finset.card_image_of_injective _ (embOf G n H).injective]
        exact Finset.card_le_card hsub
      exact_mod_cast hcard
    calc
      ∑ i ∈ I, (H.degree i : ℝ) ≤ ∑ _i ∈ I, (s.card : ℝ) := Finset.sum_le_sum hdeg
      _ = (I.card : ℝ) * (s.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (s.card : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
            have : I.card ≤ n := by
              simpa [Fintype.card_fin] using Finset.card_le_univ I
            exact_mod_cast this
  have h3 : (Iᶜ.card : ℝ) ^ 2 ≤ ((coreSet G s).card : ℝ) ^ 2 := by
    have : (Iᶜ.card : ℝ) ≤ ((coreSet G s).card : ℝ) := by
      exact_mod_cast compl_goodVerts_card_le G s n H
    nlinarith [Nat.cast_nonneg (α := ℝ) Iᶜ.card]
  linarith

private lemma density_tendsto_mu {V : Type*} [Infinite V] (G : SimpleGraph V) (s : Finset V)
    (hs : ∀ a b, G.Adj a b → a ∈ s ∨ b ∈ s) :
    Tendsto (density G) atTop (𝓝 (mu G s)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let k : ℝ := s.card
  let m : ℕ := (coreSet G s).card
  let δ : ℝ := ε / 4
  let t := min (δ / (4 * (k ^ 2 + 1))) (1 / (k + 1))
  let c := t * δ / 2
  have hc_pos : 0 < c := by
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have ht : 0 < t := lt_min (by positivity) (by positivity)
    dsimp [c]; positivity
  let K : ℝ := k + (m : ℝ) ^ 2 + mu G s
  have hmu := mu_nonneg_and_le G s
  have hK_nn : 0 ≤ K := by
    dsimp [K, k]; linarith [hmu.1, Nat.cast_nonneg (α := ℝ) s.card, sq_nonneg (m : ℝ)]
  let C : ℝ := K * ((Fintype.card (SimpleGraph (coreSet G s)) : ℝ) *
    (2 * ((M_inf G s).card : ℝ) ^ s.card * Real.exp (c * (m : ℝ))))
  have hlim : Tendsto (fun n : ℕ => C * (((n : ℝ) + 1) ^ m * Real.exp (- c * (n : ℝ))))
      atTop (𝓝 0) := by
    simpa [mul_zero] using (poly_exp_tendsto_zero m hc_pos).const_mul C
  have hev_small : ∀ᶠ n : ℕ in atTop,
      C * (((n : ℝ) + 1) ^ m * Real.exp (- c * (n : ℝ))) < ε / 2 :=
    (tendsto_order.mp hlim).2 (ε / 2) (by linarith)
  have hev_large : ∀ᶠ n : ℕ in atTop,
      (m : ℝ) ^ 2 + (m : ℝ) * mu G s ≤ (ε / 4) * (n : ℝ) := by
    have htend : Tendsto (fun n : ℕ => (ε / 4) * (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (by linarith)
    exact htend.eventually (eventually_ge_atTop _)
  have hev : ∀ᶠ n : ℕ in atTop,
      s.card ≤ n ∧ 0 < n ∧
      (m : ℝ) ^ 2 + (m : ℝ) * mu G s ≤ (ε / 4) * (n : ℝ) ∧
      C * (((n : ℝ) + 1) ^ m * Real.exp (- c * (n : ℝ))) < ε / 2 :=
    (eventually_ge_atTop s.card).and ((eventually_gt_atTop 0).and (hev_large.and hev_small))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hnk, hn_pos, hlarge, hsmall⟩ := hN n hn
  rw [Real.dist_eq]
  let S := labeledSubgraphs G n
  have hD_pos : (0 : ℝ) < (M_inf G s).card := by exact_mod_cast M_inf_card_pos G s
  have hS_ge : ((M_inf G s).card : ℝ) ^ (n - s.card) ≤ (S.card : ℝ) := by
    exact_mod_cast card_labeledSubgraphs_ge G s hnk
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := lt_of_lt_of_le (pow_pos hD_pos _) hS_ge
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hdens_sub : density G n - mu G s =
      (∑ H ∈ S, ((H.edgeSet.ncard : ℝ) / (n : ℝ) - mu G s)) / (S.card : ℝ) := by
    unfold density
    change (∑ H ∈ S, (H.edgeSet.ncard : ℝ)) / ((n : ℝ) * (S.card : ℝ)) - mu G s = _
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div]
    field_simp [hn_rpos.ne', hS_pos.ne']
  rw [hdens_sub, abs_div, abs_of_pos hS_pos]
  let Good := S.filter fun H => |(H.edgeSet.ncard : ℝ) / (n : ℝ) - mu G s| ≤ ε / 2
  let Bad := S.filter fun H => ε / 2 < |(H.edgeSet.ncard : ℝ) / (n : ℝ) - mu G s|
  have hsplit : ∑ H ∈ S, |(H.edgeSet.ncard : ℝ) / (n : ℝ) - mu G s| =
      (∑ H ∈ Good, |(H.edgeSet.ncard : ℝ) / (n : ℝ) - mu G s|) +
      (∑ H ∈ Bad, |(H.edgeSet.ncard : ℝ) / (n : ℝ) - mu G s|) := by
    have h := (Finset.sum_filter_add_sum_filter_not S
      (fun H => |(H.edgeSet.ncard : ℝ) / (n : ℝ) - mu G s| ≤ ε / 2)
      (fun H => |(H.edgeSet.ncard : ℝ) / (n : ℝ) - mu G s|)).symm
    simpa only [Good, Bad, not_le] using h
  have hGood : ∑ H ∈ Good, |(H.edgeSet.ncard : ℝ) / (n : ℝ) - mu G s| ≤
      (S.card : ℝ) * (ε / 2) := by
    calc
      ∑ H ∈ Good, |(H.edgeSet.ncard : ℝ) / (n : ℝ) - mu G s|
          ≤ ∑ _H ∈ Good, (ε / 2) :=
            Finset.sum_le_sum fun H hH => (Finset.mem_filter.mp hH).2
      _ = (Good.card : ℝ) * (ε / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (S.card : ℝ) * (ε / 2) := by
            apply mul_le_mul_of_nonneg_right _ (by linarith)
            exact_mod_cast Finset.card_filter_le S _
  have hBad : ∑ H ∈ Bad, |(H.edgeSet.ncard : ℝ) / (n : ℝ) - mu G s| ≤
      (Bad.card : ℝ) * K := by
    calc
      ∑ H ∈ Bad, |(H.edgeSet.ncard : ℝ) / (n : ℝ) - mu G s|
          ≤ ∑ _H ∈ Bad, K := by
            apply Finset.sum_le_sum
            intro H hH
            have hHS : H ∈ S := (Finset.mem_filter.mp hH).1
            have hunif := edge_ncard_le_uniform hs hHS
            have hdiv : (H.edgeSet.ncard : ℝ) / (n : ℝ) ≤ k + (m : ℝ) ^ 2 := by
              rw [div_le_iff₀ hn_rpos]
              have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
              dsimp [k, m]
              nlinarith [sq_nonneg ((coreSet G s).card : ℝ)]
            rw [abs_le]
            dsimp [K]
            exact ⟨by linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) H.edgeSet.ncard) hn_rpos.le,
                Nat.cast_nonneg (α := ℝ) s.card, sq_nonneg (m : ℝ)],
              by linarith [hmu.1]⟩
      _ = (Bad.card : ℝ) * K := by rw [Finset.sum_const, nsmul_eq_mul]
  have hBad_card := bad_graphs_card_le hs hε n hn_pos hlarge
  have hBad_div : (Bad.card : ℝ) * K / (S.card : ℝ) < ε / 2 := by
    have hpow_eq : ((M_inf G s).card : ℝ) ^ n =
        ((M_inf G s).card : ℝ) ^ s.card * ((M_inf G s).card : ℝ) ^ (n - s.card) := by
      rw [← pow_add, Nat.add_sub_of_le hnk]
    have h1 : (Bad.card : ℝ) * K ≤
        C * (((n : ℝ) + 1) ^ m * Real.exp (- c * (n : ℝ))) *
          ((M_inf G s).card : ℝ) ^ (n - s.card) := by
      have hmul := mul_le_mul_of_nonneg_right hBad_card hK_nn
      dsimp only [C]
      rw [hpow_eq] at hmul
      linarith
    have h2 : (Bad.card : ℝ) * K / (S.card : ℝ) ≤
        C * (((n : ℝ) + 1) ^ m * Real.exp (- c * (n : ℝ))) := by
      rw [div_le_iff₀ hS_pos]
      refine h1.trans ?_
      apply mul_le_mul_of_nonneg_left hS_ge
      dsimp [C]; positivity
    linarith
  have htri : |∑ H ∈ S, ((H.edgeSet.ncard : ℝ) / (n : ℝ) - mu G s)| ≤
      ∑ H ∈ S, |(H.edgeSet.ncard : ℝ) / (n : ℝ) - mu G s| :=
    Finset.abs_sum_le_sum_abs _ _
  calc
    |∑ H ∈ S, ((H.edgeSet.ncard : ℝ) / (n : ℝ) - mu G s)| / (S.card : ℝ)
        ≤ (∑ H ∈ S, |(H.edgeSet.ncard : ℝ) / (n : ℝ) - mu G s|) / (S.card : ℝ) :=
          div_le_div_of_nonneg_right htri hS_pos.le
    _ = (∑ H ∈ Good, |(H.edgeSet.ncard : ℝ) / (n : ℝ) - mu G s|) / (S.card : ℝ) +
          (∑ H ∈ Bad, |(H.edgeSet.ncard : ℝ) / (n : ℝ) - mu G s|) / (S.card : ℝ) := by
          rw [hsplit, add_div]
    _ ≤ ε / 2 + (Bad.card : ℝ) * K / (S.card : ℝ) := by
          apply add_le_add
          · rw [div_le_iff₀ hS_pos]; linarith
          · exact div_le_div_of_nonneg_right hBad hS_pos.le
    _ < ε := by linarith

end OMA.P_mo_215750_R1_H1

theorem OMA.solution : OMA.R_mo_215750_R1.H1 := by
  intro V _ G _ _ ⟨s, hs⟩
  exact ⟨OMA.P_mo_215750_R1_H1.mu G s, OMA.P_mo_215750_R1_H1.density_tendsto_mu G s hs⟩
