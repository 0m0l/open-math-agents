import OMAStatements.S_mo_375379

/-!
Source: https://mathoverflow.net/questions/375379
Credit: @MattGaiser
-/

open Finset Set MeasureTheory
open scoped BigOperators

namespace OMA.S_mo_375379

def zetaLin (n : ℕ) : (Index n → ℝ) →ₗ[ℝ] (Index n → ℝ) where
  toFun := moment
  map_add' := by intro x y; ext s; simp [moment, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext s; simp [moment, Finset.mul_sum]

lemma zeta_inj (n : ℕ) : Function.Injective (zetaLin n) := by
  intro f g h
  funext s
  have hf := IncidenceAlgebra.moebius_inversion_top f (moment f) (fun _ => rfl) s
  have hg := IncidenceAlgebra.moebius_inversion_top g (moment g) (fun _ => rfl) s
  rw [hf, hg]
  have he : moment f = moment g := h
  rw [he]

noncomputable def zetaEquiv (n : ℕ) : (Index n → ℝ) ≃ₗ[ℝ] (Index n → ℝ) :=
  LinearEquiv.ofBijective (zetaLin n) ⟨zeta_inj n, LinearMap.surjective_of_injective (zeta_inj n)⟩


abbrev Free (n k : ℕ) := {s : Index n // s.card = 1 ∨ k < s.card}

noncomputable instance (n k : ℕ) : Fintype (Free n k) := Fintype.ofFinite _

def graph {n k : ℕ} (u : Free n k → ℝ) (s : Index n) : ℝ :=
  if s = ∅ then 1 else if h : s.card = 1 ∨ k < s.card then u ⟨s, h⟩
    else ∏ i ∈ s, u ⟨{i}, by simp⟩

noncomputable def param {n k : ℕ} (u : Free n k → ℝ) : Index n → ℝ :=
  (zetaEquiv n).symm (graph u)

lemma graph_smooth {n k : ℕ} : ContDiff ℝ 1 (graph (n := n) (k := k)) := by
  apply contDiff_pi.mpr
  intro s
  unfold graph
  split_ifs with h h2
  · exact contDiff_const
  · fun_prop
  · fun_prop


noncomputable def zetaCL (n : ℕ) := (zetaEquiv n).toContinuousLinearEquiv

lemma param_smooth {n k : ℕ} : ContDiff ℝ 1 (param (n := n) (k := k)) := by
  exact (zetaCL n).symm.contDiff.comp graph_smooth

lemma moment_param {n k : ℕ} (u : Free n k → ℝ) : moment (param u) = graph u := by
  exact (zetaEquiv n).apply_symm_apply (graph u)

lemma graph_free {n k : ℕ} (u : Free n k → ℝ) (s : Free n k) : graph u s.1 = u s := by
  have hne : s.1 ≠ ∅ := by
    intro h
    have hh := s.2
    simp [h] at hh
  simp [graph, hne, s.2]

def domain {n k : ℕ} : Set (Free n k → ℝ) := {u | ∀ s, 0 < param u s}

lemma graph_small {n k : ℕ} (hk : 1 ≤ k) (u : Free n k → ℝ) (s : Index n)
    (hs : s.card ≤ k) : graph u s = ∏ i ∈ s, graph u {i} := by
  have hsings : ∀ i : Fin n, graph u {i} = u ⟨{i}, by simp⟩ := by
    intro i
    exact graph_free u ⟨{i}, by simp⟩
  by_cases he : s = ∅
  · simp [he, graph]
  rw [Finset.prod_congr rfl (fun i _ => hsings i)]
  by_cases h1 : s.card = 1
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
    simp [graph, hsings]
  · have hn : ¬ (s.card = 1 ∨ k < s.card) := by omega
    simp [graph, he, hn]

lemma param_valid {n k : ℕ} (hk : 1 ≤ k) (u : Free n k → ℝ) (hu : u ∈ domain) :
    valid (k := k) (param u) := by
  refine ⟨hu, ?_⟩
  intro s hs
  have h := congrFun (moment_param u) s
  rw [h]
  have hsings : ∀ i : Fin n, moment (param u) {i} = graph u {i} := by
    intro i
    exact congrFun (moment_param u) {i}
  simp_rw [hsings]
  exact graph_small hk u s hs

lemma domain_open {n k : ℕ} : IsOpen (domain (n := n) (k := k)) := by
  have he : domain (n := n) (k := k) = ⋂ s : Index n, {u | 0 < param u s} := by
    ext u
    simp [domain]
  rw [he]
  apply isOpen_iInter_of_finite
  intro s
  exact isOpen_lt continuous_const ((continuous_apply s).comp param_smooth.continuous)

def coords {n k : ℕ} (x : Index n → ℝ) : Free n k → ℝ := fun s => moment x s.1

lemma graph_coords {n k : ℕ} (x : Index n → ℝ) (hx : valid (k := k) x) :
    graph (coords (k := k) x) = moment x := by
  funext s
  by_cases he : s = ∅
  · have hh := hx.2 ∅ (Nat.zero_le k)
    simpa [graph, he] using hh.symm
  by_cases hf : s.card = 1 ∨ k < s.card
  · simp [graph, he, hf, coords]
  · have hs : s.card ≤ k := by omega
    have hh := hx.2 s hs
    simpa [graph, he, hf, coords] using hh.symm

lemma param_coords {n k : ℕ} (x : Index n → ℝ) (hx : valid (k := k) x) :
    param (coords (k := k) x) = x := by
  apply (zetaEquiv n).injective
  change moment (param (coords (k := k) x)) = moment x
  rw [moment_param, graph_coords x hx]

lemma valid_eq_image {n k : ℕ} (hk : 1 ≤ k) :
    {x | valid (k := k) x} = param '' (domain (n := n) (k := k)) := by
  ext x
  constructor
  · intro hx
    refine ⟨coords (k := k) x, ?_, param_coords x hx⟩
    change ∀ s, 0 < param (coords (k := k) x) s
    rw [param_coords x hx]
    exact hx.1
  · rintro ⟨u, hu, rfl⟩
    exact param_valid hk u hu

noncomputable def uniform (n : ℕ) : Index n → ℝ := fun _ => (1 / 2 : ℝ) ^ n

lemma card_supersets {n : ℕ} (s : Index n) : (Finset.Ici s).card = 2 ^ (n - s.card) := by
  rw [Finset.Ici_eq_Icc]
  change (Finset.Icc s Finset.univ).card = _
  rw [Finset.card_Icc_finset (Finset.subset_univ s)]
  simp

lemma uniform_moment {n : ℕ} (s : Index n) : moment (uniform n) s = (1 / 2 : ℝ) ^ s.card := by
  have hn : s.card ≤ n := by simpa using Finset.card_le_univ s
  have hc := card_supersets s
  simp only [moment, uniform, Finset.sum_const, nsmul_eq_mul, hc, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (1 / 2 : ℝ) ^ n = (1 / 2 : ℝ) ^ (n - s.card) * (1 / 2 : ℝ) ^ s.card := by
    rw [← pow_add, Nat.sub_add_cancel hn]
  rw [hpow]
  rw [← mul_assoc, ← mul_pow]
  norm_num

lemma uniform_valid {n k : ℕ} : valid (k := k) (uniform n) := by
  constructor
  · intro s
    exact pow_pos (by norm_num) _
  · intro s hs
    simp only [uniform_moment]
    simp

lemma domain_nonempty {n k : ℕ} : (domain (n := n) (k := k)).Nonempty := by
  refine ⟨coords (k := k) (uniform n), ?_⟩
  change ∀ s, 0 < param (coords (k := k) (uniform n)) s
  rw [param_coords (uniform n) uniform_valid]
  exact (uniform_valid (n := n) (k := k)).1

lemma coords_param {n k : ℕ} (u : Free n k → ℝ) : coords (param u) = u := by
  funext s
  change moment (param u) s.1 = u s
  rw [congrFun (moment_param u) s.1]
  exact graph_free u s

def coordsLin (n k : ℕ) : (Index n → ℝ) →ₗ[ℝ] (Free n k → ℝ) where
  toFun := coords
  map_add' := by intro x y; ext s; simp [coords, moment, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext s; simp [coords, moment, Finset.mul_sum]

lemma dim_result {n k : ℕ} (hk : 1 ≤ k) :
    dimH {x : Index n → ℝ | valid (k := k) x} = Fintype.card (Free n k) := by
  rw [valid_eq_image hk]
  have hcoord : coords '' (param '' domain (n := n) (k := k)) = domain (n := n) (k := k) := by
    ext u
    simp only [Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨x, ⟨v, hv, rfl⟩, he⟩
      have hh : v = u := by simpa [coords_param] using he
      simpa [← hh] using hv
    · intro hu
      exact ⟨param u, ⟨u, hu, rfl⟩, coords_param u⟩
  have hd : dimH (domain (n := n) (k := k)) = Fintype.card (Free n k) := by
    have hi : (interior (domain (n := n) (k := k))).Nonempty := by
      rw [domain_open.interior_eq]
      exact domain_nonempty
    rw [Real.dimH_of_nonempty_interior hi]
    simp
  have hu : dimH (param '' domain (n := n) (k := k)) ≤ Fintype.card (Free n k) := by
    calc
      dimH (param '' domain (n := n) (k := k)) ≤ dimH (Set.range (param (n := n) (k := k))) :=
        dimH_mono (Set.image_subset_range _ _)
      _ ≤ Module.finrank ℝ (Free n k → ℝ) := param_smooth.dimH_range_le
      _ = Fintype.card (Free n k) := by simp
  have hl : (Fintype.card (Free n k) : ENNReal) ≤ dimH (param '' domain (n := n) (k := k)) := by
    have hb := (coordsLin n k).toContinuousLinearMap.lipschitz.dimH_image_le (param '' domain (n := n) (k := k))
    change dimH (coords '' (param '' domain (n := n) (k := k))) ≤ _ at hb
    rw [hcoord, hd] at hb
    exact hb
  exact le_antisymm hu hl

lemma card_low (n k : ℕ) :
    ((Finset.univ : Finset (Index n)).filter fun s => s.card ≤ k).card =
      ∑ j ∈ Finset.range (k + 1), Nat.choose n j := by
  classical
  have h := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset (Index n)) (Finset.range (k+1)) Finset.card
  simp only [Finset.mem_range, Nat.lt_succ_iff] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro j hj
  have he : ((Finset.univ : Finset (Index n)).filter fun s => s.card = j) =
      (Finset.univ : Finset (Fin n)).powersetCard j := by
    ext s
    simp [Finset.mem_powersetCard]
  rw [he, Finset.card_powersetCard]
  simp

lemma card_free (n k : ℕ) (hk : 1 ≤ k) :
    Fintype.card (Free n k) = 2 ^ n - (∑ j ∈ Finset.range (k+1), Nat.choose n j) + n := by
  classical
  let singles : Finset (Index n) := Finset.univ.filter fun s => s.card = 1
  let low : Finset (Index n) := Finset.univ.filter fun s => s.card ≤ k
  let high : Finset (Index n) := Finset.univ.filter fun s => k < s.card
  have hs : singles.card = n := by
    have he : singles = (Finset.univ : Finset (Fin n)).powersetCard 1 := by
      ext s
      simp [singles, Finset.mem_powersetCard]
    rw [he, Finset.card_powersetCard]
    simp
  have hl : low.card = ∑ j ∈ Finset.range (k+1), Nat.choose n j := card_low n k
  have hp : low.card + high.card = 2^n := by
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Index n))) (p := fun s => s.card ≤ k)
    simpa [low, high, not_le, Fintype.card_finset] using this
  have hd : Disjoint singles high := by
    apply Finset.disjoint_left.mpr
    intro s ha hb
    simp only [singles, high, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    omega
  have hf : (Finset.univ : Finset (Index n)).filter (fun s => s.card = 1 ∨ k < s.card) = singles ∪ high := by
    ext s
    simp [singles, high, or_comm]
  rw [Fintype.card_subtype, hf, Finset.card_union_of_disjoint hd, hs]
  omega

lemma count_formula (n k : ℕ) (hk : 1 ≤ k) :
    Fintype.card (Free n k) = 2 ^ n - ((∑ j ∈ Finset.range (k+1), Nat.choose n j) - n) := by
  have hc := card_free n k hk
  have hle : (∑ j ∈ Finset.range (k+1), Nat.choose n j) ≤ 2 ^ n := by
    rw [← card_low]
    simpa [Fintype.card_finset] using
      Finset.card_filter_le (Finset.univ : Finset (Index n)) (fun s => s.card ≤ k)
  have hge : n ≤ (∑ j ∈ Finset.range (k+1), Nat.choose n j) := by
    rw [← card_low]
    have hh : ((Finset.univ : Finset (Index n)).filter fun s => s.card = 1).card = n := by
      have he : ((Finset.univ : Finset (Index n)).filter fun s => s.card = 1) =
          (Finset.univ : Finset (Fin n)).powersetCard 1 := by
        ext s
        simp [Finset.mem_powersetCard]
      rw [he, Finset.card_powersetCard]
      simp
    have hab : ((Finset.univ : Finset (Index n)).filter fun s => s.card = 1).card ≤
        ((Finset.univ : Finset (Index n)).filter fun s => s.card ≤ k).card := by
      apply Finset.card_le_card
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      omega
    omega
  omega

end OMA.S_mo_375379

open OMA.S_mo_375379

theorem OMA.solution : type_of% @OMA.S_mo_375379.main := by
  intro n k hk hkn
  rw [dim_result hk, count_formula n k hk]
