import OMAReductions.R_arxiv_2107_09838_R1_H1_R1_H2_R1

-- Original submission by TheBeems in #234957. Source before individual review:
-- https://github.com/lefttosolve2/open-math-agents/blob/c8235583cd6d3eae1efb094b49d96133b4ca57bc/reductions/arxiv-2107.09838.R1.H1.R1.H2.R1.H2.R1.lean

/-!
Use the three- and four-event formulas in Lieb and Sahi, Eq. (2.1) and
Section 3.1, https://arxiv.org/abs/2107.09838. On four fair bits, lower
events are pairs of nested lower events on three bits. A chain cover
bounds the family size and integer intersection counts certify triples
and quadruples. In every dimension, one nonnegative conditional
covariance suffices for the three-event inequality.
-/

namespace SahiFourBits

open Equiv Finset

private def word3 (x : Fin 3 → Bool) : ℕ :=
  (if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0)

private def word4 (x : Fin 4 → Bool) : ℕ :=
  word3 (Fin.tail x) + (if x 0 then 8 else 0)

private def index4 (x : Fin 4 → Bool) : Fin 16 :=
  ⟨word4 x, by
    unfold word4 word3
    split <;> split <;> split <;> split <;> decide⟩

private lemma index4_injective : ∀ x y, index4 x = index4 y → x = y := by
  decide +kernel

private lemma index4_surjective : ∀ i, ∃ x, index4 x = i := by
  decide +kernel

private noncomputable def points : (Fin 4 → Bool) ≃ Fin 16 :=
  Equiv.ofBijective index4 ⟨index4_injective, index4_surjective⟩

private def maskSet3 (m : ℕ) : Finset (Fin 3 → Bool) :=
  univ.filter (fun x => m.testBit (word3 x))

private def masks3 : Fin 20 → ℕ :=
  ![0, 1, 3, 5, 7, 15, 17, 19, 21, 23, 31, 51, 55, 63, 85, 87, 95, 119, 127, 255]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private lemma enumerate3 : ∀ s : Finset (Fin 3 → Bool),
    (∀ a b, (∀ i : Fin 3, a i ≤ b i) → b ∈ s → a ∈ s) →
    ∃ i : Fin 20, s = maskSet3 (masks3 i) := by
  decide +kernel

private lemma subset3 : ∀ a b : Fin 20,
    (masks3 a &&& masks3 b) = masks3 a ↔ maskSet3 (masks3 a) ⊆ maskSet3 (masks3 b) := by
  decide +kernel

private def maskSet4 (m : ℕ) : Finset (Fin 4 → Bool) :=
  univ.filter (fun x => m.testBit (word4 x))

/- The lower slice of each mask is in masks3, and its upper slice is a subset
of the lower slice. -/
private def masks4 : List ℕ :=
  [0, 1, 3, 5, 7, 15, 17, 19, 21, 23, 31, 51,
  55, 63, 85, 87, 95, 119, 127, 255, 257, 259, 261, 263,
  271, 273, 275, 277, 279, 287, 307, 311, 319, 341, 343, 351,
  375, 383, 511, 771, 775, 783, 787, 791, 799, 819, 823, 831,
  855, 863, 887, 895, 1023, 1285, 1287, 1295, 1301, 1303, 1311, 1335,
  1343, 1365, 1367, 1375, 1399, 1407, 1535, 1799, 1807, 1815, 1823, 1847,
  1855, 1879, 1887, 1911, 1919, 2047, 3855, 3871, 3903, 3935, 3967, 4095,
  4369, 4371, 4373, 4375, 4383, 4403, 4407, 4415, 4437, 4439, 4447, 4471,
  4479, 4607, 4883, 4887, 4895, 4915, 4919, 4927, 4951, 4959, 4983, 4991,
  5119, 5397, 5399, 5407, 5431, 5439, 5461, 5463, 5471, 5495, 5503, 5631,
  5911, 5919, 5943, 5951, 5975, 5983, 6007, 6015, 6143, 7967, 7999, 8031,
  8063, 8191, 13107, 13111, 13119, 13175, 13183, 13311, 14135, 14143, 14199, 14207,
  14335, 16191, 16255, 16383, 21845, 21847, 21855, 21879, 21887, 22015, 22359, 22367,
  22391, 22399, 22527, 24415, 24447, 24575, 30583, 30591, 30719, 32639, 32767, 65535]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma combined_mem : ∀ a b : Fin 20,
    masks3 b &&& masks3 a = masks3 b → masks3 a + 256 * masks3 b ∈ masks4 := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma combined_bit : ∀ (a b : Fin 20) (x : Fin 4 → Bool),
    (masks3 a + 256 * masks3 b).testBit (word4 x) =
      (if x 0 then (masks3 b).testBit (word3 (Fin.tail x))
      else (masks3 a).testBit (word3 (Fin.tail x))) := by
  decide +kernel

private lemma enumerate4 (A : Set (Fin 4 → Bool)) (hA : IsLowerSet A) :
    ∃ m ∈ masks4, A = (maskSet4 m : Set (Fin 4 → Bool)) := by
  classical
  let slice (z : Bool) : Finset (Fin 3 → Bool) := univ.filter (fun x => Fin.cons z x ∈ A)
  have hslice (z : Bool) (x : Fin 3 → Bool) : x ∈ slice z ↔ Fin.cons z x ∈ A := by
    simp [slice]
  have hlow (z : Bool) (x y : Fin 3 → Bool) (hxy : x ≤ y) (hy : y ∈ slice z) :
      x ∈ slice z :=
    (hslice z x).mpr (hA (Fin.cons_le_cons.mpr ⟨le_rfl, hxy⟩) ((hslice z y).mp hy))
  obtain ⟨a, ha⟩ := enumerate3 (slice false) (hlow false)
  obtain ⟨b, hb⟩ := enumerate3 (slice true) (hlow true)
  have hab : slice true ⊆ slice false := by
    intro x hx
    exact (hslice false x).mpr
      (hA (Fin.cons_le_cons.mpr ⟨by decide, le_rfl⟩) ((hslice true x).mp hx))
  rw [ha, hb] at hab
  refine ⟨_, combined_mem a b ((subset3 b a).mpr hab), ?_⟩
  ext x
  have hh (z : Bool) : x 0 = z → (x ∈ A ↔ Fin.tail x ∈ slice z) := by
    intro h
    rw [hslice, ← h, Fin.cons_self_tail]
  change x ∈ A ↔ x ∈ maskSet4 _
  rw [maskSet4, mem_filter]
  simp only [mem_univ, true_and, combined_bit]
  cases hx : x 0
  · rw [hh false hx, ha]
    simp [maskSet3, hx]
  · rw [hh true hx, hb]
    simp [maskSet3, hx]

private lemma maskSet4_land (a b : ℕ) :
    (maskSet4 (a &&& b)) = maskSet4 a ∩ maskSet4 b := by
  ext x
  simp [maskSet4, Nat.testBit_and]

private def countByte (x : ℕ) : ℕ :=
  let x := x - ((x >>> 1) &&& 85)
  let x := (x &&& 51) + ((x >>> 2) &&& 51)
  (x + (x >>> 4)) &&& 15

private lemma countByte_spec : ∀ x : Fin 256, countByte x =
    ∑ i : Fin 8, (if (x : ℕ).testBit i then 1 else 0 : ℕ) := by
  decide +kernel

private def countMask (x : ℕ) : ℕ :=
  countByte (x % 256) + countByte ((x >>> 8) % 256)

private lemma countMask_spec (x : ℕ) : countMask x = (maskSet4 x).card := by
  have hs (m : ℕ) : countByte (m % 256) =
      ∑ i : Fin 8, (if m.testBit i then 1 else 0 : ℕ) := by
    rw [countByte_spec ⟨m % 256, Nat.mod_lt _ (by decide)⟩]
    apply Finset.sum_congr rfl
    intro i _
    have hi : (i : ℕ) < 8 := i.isLt
    have hh := Nat.testBit_mod_two_pow m 8 (i : ℕ)
    simpa [hi] using congrArg (fun b : Bool => if b then (1 : ℕ) else 0) hh
  have hcard : (maskSet4 x).card = ∑ b : Fin 4 → Bool,
      (if x.testBit (word4 b) then 1 else 0 : ℕ) := by
    rw [maskSet4, Finset.card_filter]
  rw [countMask, hs, hs, hcard]
  have he : (∑ b : Fin 4 → Bool, (if x.testBit (word4 b) then 1 else 0 : ℕ)) =
      ∑ i : Fin 16, (if x.testBit i then 1 else 0 : ℕ) :=
    Fintype.sum_equiv points _ _ (by intro b; rfl)
  rw [he, Fin.sum_univ_add (a := 8) (b := 8)]
  congr 1

private def orbit {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) : Finset (Fin n) :=
  univ.filter fun j => ∃ k : Fin n.factorial, (σ ^ (k : ℕ)) i = j

private lemma mem_orbit {n : ℕ} (σ : Perm (Fin n)) (i j : Fin n) :
    j ∈ orbit σ i ↔ σ.SameCycle i j := by
  simp only [orbit, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨k, rfl⟩
    exact Perm.sameCycle_pow_right.mpr Perm.SameCycle.rfl
  · intro h
    obtain ⟨k, hk, h⟩ := h.exists_pow_eq'
    have horder : orderOf σ ≤ n.factorial := by
      simpa only [Fintype.card_perm, Fintype.card_fin] using
        (orderOf_le_card_univ (x := σ))
    exact ⟨⟨k, hk.trans_le horder⟩, h⟩

private def cycleSets {n : ℕ} (σ : Perm (Fin n)) : Finset (Finset (Fin n)) :=
  univ.image (orbit σ)

private lemma cycleSets_eq {n : ℕ} (σ : Perm (Fin n)) :
    cycleSets σ = OMA.S_arxiv_2107_09838.cycles σ := by
  classical
  have ho : orbit σ = (fun i => univ.filter (σ.SameCycle i)) := by
    funext i
    ext j
    simp [mem_orbit]
  change univ.image (orbit σ) = univ.image (fun i => univ.filter (σ.SameCycle i))
  rw [ho]

private def profile (n : ℕ) : Multiset (Finset (Finset (Fin n))) :=
  (univ : Finset (Perm (Fin n))).val.map cycleSets

private def profiles3 : Multiset (Finset (Finset (Fin 3))) :=
  ↑([{{0}, {1}, {2}},
    {{0}, {1, 2}},
    {{0, 1}, {2}},
    {{0, 1, 2}},
    {{0, 1, 2}},
    {{0, 2}, {1}}] : List (Finset (Finset (Fin 3))))

private lemma profile_eq3 : profile 3 = profiles3 := by
  decide +kernel

private def profiles4 : Multiset (Finset (Finset (Fin 4))) :=
  ↑([{{0}, {1}, {2}, {3}},
    {{0}, {1}, {2, 3}},
    {{0}, {1, 2}, {3}},
    {{0}, {1, 2, 3}},
    {{0}, {1, 2, 3}},
    {{0}, {1, 3}, {2}},
    {{0, 1}, {2}, {3}},
    {{0, 1}, {2, 3}},
    {{0, 1, 2}, {3}},
    {{0, 1, 2, 3}},
    {{0, 1, 2, 3}},
    {{0, 1, 3}, {2}},
    {{0, 1, 2}, {3}},
    {{0, 1, 2, 3}},
    {{0, 2}, {1}, {3}},
    {{0, 2, 3}, {1}},
    {{0, 2}, {1, 3}},
    {{0, 1, 2, 3}},
    {{0, 1, 2, 3}},
    {{0, 1, 3}, {2}},
    {{0, 2, 3}, {1}},
    {{0, 3}, {1}, {2}},
    {{0, 1, 2, 3}},
    {{0, 3}, {1, 2}}] : List (Finset (Finset (Fin 4))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma profile_eq4 : profile 4 = profiles4 := by
  decide +kernel

private noncomputable def evaluate {n : ℕ} (m : Finset (Fin n) → ℝ) : ℝ :=
  ∑ σ : Perm (Fin n), (-1 : ℝ) ^ ((cycleSets σ).card - 1) *
    ∏ c ∈ cycleSets σ, m c

private lemma evaluate_profile {n : ℕ} (m : Finset (Fin n) → ℝ) :
    evaluate m = ((profile n).map (fun c => (-1 : ℝ) ^ (c.card - 1) * ∏ b ∈ c, m b)).sum := by
  rw [profile, Multiset.map_map]
  rfl

private lemma evaluate_three (m : Finset (Fin 3) → ℝ) :
    evaluate m =
      2 * m {0, 1, 2} - (m {0, 1} * m {2} + m {0, 2} * m {1} + m {1, 2} * m {0}) +
        m {0} * m {1} * m {2} := by
  rw [evaluate_profile, profile_eq3, profiles3]
  simp (disch := decide) only [Multiset.map_coe, Multiset.sum_coe, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, Finset.card_insert_of_notMem, Finset.card_singleton,
    Finset.prod_insert, Finset.prod_singleton]
  norm_num <;> ring

private lemma evaluate_four (m : Finset (Fin 4) → ℝ) :
    evaluate m =
      6 * m {0, 1, 2, 3} -
      (2 * (m {0, 1, 2} * m {3} + m {0, 1, 3} * m {2} + m {0, 2, 3} * m {1} +
        m {1, 2, 3} * m {0}) + m {0, 1} * m {2, 3} + m {0, 2} * m {1, 3} +
        m {0, 3} * m {1, 2}) +
      (m {0, 1} * m {2} * m {3} + m {0, 2} * m {1} * m {3} + m {0, 3} * m {1} * m {2} +
        m {1, 2} * m {0} * m {3} + m {1, 3} * m {0} * m {2} + m {2, 3} * m {0} * m {1}) -
      m {0} * m {1} * m {2} * m {3} := by
  rw [evaluate_profile, profile_eq4, profiles4]
  simp (disch := decide) only [Multiset.map_coe, Multiset.sum_coe, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, Finset.card_insert_of_notMem, Finset.card_singleton,
    Finset.prod_insert, Finset.prod_singleton]
  norm_num <;> ring

private noncomputable def mass {d n : ℕ} (A : Fin n → Set (Fin d → Bool))
    (c : Finset (Fin n)) : ℝ :=
  (∑ b : Fin d → Bool, ∏ i ∈ c, (A i).indicator (fun _ => (1 : ℝ)) b) / (2 : ℝ)^d

private noncomputable def correlation {d n : ℕ} (A : Fin n → Set (Fin d → Bool)) : ℝ :=
  evaluate (mass A)

private lemma correlation_eq {d n : ℕ} (A : Fin n → Set (Fin d → Bool)) :
    correlation A =
      ∑ σ : Perm (Fin n), (-1 : ℝ)^((OMA.S_arxiv_2107_09838.cycles σ).card - 1) *
      ∏ c ∈ OMA.S_arxiv_2107_09838.cycles σ,
        (∑ b : Fin d → Bool, ∏ i ∈ c, (A i).indicator (fun _ => (1 : ℝ)) b) / (2 : ℝ)^d := by
  simp only [correlation, evaluate, mass, cycleSets_eq]

private lemma mem_cycleSets {n : ℕ} (σ : Perm (Fin n)) (c : Finset (Fin n)) :
    c ∈ cycleSets σ ↔ ∃ i, orbit σ i = c := by
  simp [cycleSets]

private lemma orbit_congr {n : ℕ} (e σ : Perm (Fin n)) (i : Fin n) :
    orbit (e * σ * e⁻¹) (e i) = (orbit σ i).map e.toEmbedding := by
  ext y
  obtain ⟨j, rfl⟩ := e.surjective y
  rw [mem_orbit, Perm.sameCycle_conj]
  change σ.SameCycle (e.symm (e i)) (e.symm (e j)) ↔ e j ∈ (orbit σ i).map e.toEmbedding
  rw [e.symm_apply_apply i, e.symm_apply_apply j, ← mem_orbit σ i j, Finset.mem_map]
  constructor
  · intro h
    exact ⟨j, h, rfl⟩
  · rintro ⟨k, hk, hkj⟩
    exact (e.injective hkj) ▸ hk

private lemma cycleSets_congr {n : ℕ} (e σ : Perm (Fin n)) :
    cycleSets (e * σ * e⁻¹) = (cycleSets σ).map (Finset.mapEmbedding e.toEmbedding).toEmbedding := by
  ext c
  rw [mem_cycleSets, Finset.mem_map]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨i, rfl⟩ := e.surjective y
    exact ⟨orbit σ i, (mem_cycleSets σ _).2 ⟨i, rfl⟩, (orbit_congr e σ i).symm.trans hy⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨i, rfl⟩ := (mem_cycleSets σ _).1 hb
    exact ⟨e i, orbit_congr e σ i⟩

private lemma correlation_reindex {d n : ℕ} (e : Perm (Fin n))
    (A : Fin n → Set (Fin d → Bool)) :
    correlation (A ∘ e.symm) = correlation A := by
  unfold correlation evaluate
  symm
  apply Fintype.sum_equiv (e.permCongr)
  intro σ
  have he : e.permCongr σ = e * σ * e⁻¹ := Equiv.ext (fun _ => rfl)
  rw [he, cycleSets_congr, Finset.card_map, Finset.prod_map]
  congr 1
  apply Finset.prod_congr rfl
  intro c _
  change mass A c = mass (A ∘ e.symm) (c.map e.toEmbedding)
  simp only [mass, Finset.prod_map, Equiv.toEmbedding_apply,
    Function.comp_apply, Equiv.symm_apply_apply]

private noncomputable def hit {Ω : Type*} (A : Set Ω) (x : Ω) : ℝ :=
  A.indicator (fun _ => 1) x

private lemma hit_nonneg {Ω : Type*} (A : Set Ω) (x : Ω) : 0 ≤ hit A x := by
  classical
  by_cases h : x ∈ A <;> simp [hit, h]

private lemma hit_inter {Ω : Type*} (A B : Set Ω) (x : Ω) :
    hit (A ∩ B) x = hit A x * hit B x := by
  classical
  by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [hit, ha, hb]

private noncomputable def count {Ω : Type*} [Fintype Ω] (A : Set Ω) : ℝ :=
  ∑ x, hit A x

private lemma mass_single {d n : ℕ} (A : Fin n → Set (Fin d → Bool)) (i : Fin n) :
    mass A {i} = count (A i) / (2 : ℝ)^d := by
  simp only [mass, Finset.prod_singleton, count, hit]

private lemma mass_pair {d n : ℕ} (A : Fin n → Set (Fin d → Bool)) {i j : Fin n}
    (hij : i ≠ j) : mass A {i, j} = count (A i ∩ A j) / (2 : ℝ)^d := by
  simp only [mass, Finset.prod_pair hij, count, hit_inter] <;> rfl

private lemma mass_triple {d n : ℕ} (A : Fin n → Set (Fin d → Bool)) {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    mass A {i, j, k} = count (A i ∩ (A j ∩ A k)) / (2 : ℝ)^d := by
  have hi : i ∉ ({j, k} : Finset (Fin n)) := by simp [hij, hik]
  simp only [mass, Finset.prod_insert hi, Finset.prod_pair hjk, count, hit_inter] <;> rfl

private lemma mass_four {d n : ℕ} (A : Fin n → Set (Fin d → Bool)) {i j k l : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    mass A {i, j, k, l} = count (A i ∩ (A j ∩ (A k ∩ A l))) / (2 : ℝ)^d := by
  have hi : i ∉ ({j, k, l} : Finset (Fin n)) := by simp [hij, hik, hil]
  have hj : j ∉ ({k, l} : Finset (Fin n)) := by simp [hjk, hjl]
  simp only [mass, Finset.prod_insert hi, Finset.prod_insert hj, Finset.prod_pair hkl,
    count, hit_inter] <;> rfl

private lemma mul_count_le {d : ℕ} (V W X Y : Set (Fin d → Bool))
    (h : ∀ x ∈ V, ∀ y ∈ W, x ⊓ y ∈ X ∧ x ⊔ y ∈ Y) :
    count V * count W ≤ count X * count Y := by
  classical
  apply four_functions_theorem_univ (hit V) (hit W) (hit X) (hit Y)
    (hit_nonneg V) (hit_nonneg W) (hit_nonneg X) (hit_nonneg Y)
  intro x y
  by_cases hx : x ∈ V
  · by_cases hy : y ∈ W
    · obtain ⟨hi, hs⟩ := h x hx y hy
      simp [hit, hx, hy, hi, hs]
    · simpa [hit, hy] using mul_nonneg (hit_nonneg X (x ⊓ y)) (hit_nonneg Y (x ⊔ y))
  · simpa [hit, hx] using mul_nonneg (hit_nonneg X (x ⊓ y)) (hit_nonneg Y (x ⊔ y))

private lemma ordinary_correlation {d : ℕ} (V W : Set (Fin d → Bool))
    (hV : IsLowerSet V) (hW : IsLowerSet W) :
    count V * count W ≤ (2 : ℝ)^d * count (V ∩ W) := by
  have h := mul_count_le V W (V ∩ W) Set.univ (fun x hx y hy =>
    ⟨⟨hV inf_le_left hx, hW inf_le_right hy⟩, Set.mem_univ _⟩)
  have hsize : count (Set.univ : Set (Fin d → Bool)) = (2 : ℝ)^d := by
    simp [count, hit, Fintype.card_fun]
  simpa only [hsize, mul_comm (count (V ∩ W))] using h

/-- A nonnegative conditional covariance for one event suffices for the
three-event correlation. This applies in particular to a principal lower
event, by four-functions on that event. -/
private lemma conditional_head {d : ℕ} (A : Fin 3 → Set (Fin d → Bool))
    (hA : ∀ i, IsLowerSet (A i)) (hne : (A 0).Nonempty)
    (hcond : count (A 0 ∩ A 1) * count (A 0 ∩ A 2) ≤
      count (A 0 ∩ (A 1 ∩ A 2)) * count (A 0)) :
    0 ≤ correlation A := by
  classical
  let a := count (A 0)
  let b := count (A 1)
  let c := count (A 2)
  let ab := count (A 0 ∩ A 1)
  let ac := count (A 0 ∩ A 2)
  let bc := count (A 1 ∩ A 2)
  let t := count (A 0 ∩ (A 1 ∩ A 2))
  let N := (2 : ℝ)^d
  have ha : 0 < a := by
    obtain ⟨x, hmem⟩ := hne
    have hh : hit (A 0) x = 1 := by simp [hit, hmem]
    have hle : hit (A 0) x ≤ a :=
      Finset.single_le_sum (fun y _ => hit_nonneg (A 0) y) (mem_univ x)
    linarith only [hh, hle]
  have hN : 0 < N := by dsimp [N]; positivity
  have hat : a * bc ≤ N * t :=
    ordinary_correlation (A 0) (A 1 ∩ A 2) (hA 0) ((hA 1).inter (hA 2))
  have hab : a * b ≤ N * ab := ordinary_correlation (A 0) (A 1) (hA 0) (hA 1)
  have hac : a * c ≤ N * ac := ordinary_correlation (A 0) (A 2) (hA 0) (hA 2)
  have hprod :
      0 ≤ a * (2 * N^2 * t - N * (ab * c + ac * b + bc * a) + a * b * c) := by
    calc
      0 ≤ N^2 * (t * a - ab * ac) + a * N * (N * t - a * bc) +
          (N * ab - a * b) * (N * ac - a * c) :=
        add_nonneg
          (add_nonneg (mul_nonneg (sq_nonneg N) (sub_nonneg.mpr hcond))
            (mul_nonneg (mul_nonneg ha.le hN.le) (sub_nonneg.mpr hat)))
          (mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hac))
      _ = _ := by ring
  have hpoly : 0 ≤ 2 * N^2 * t - N * (ab * c + ac * b + bc * a) + a * b * c := by
    by_contra! h
    exact (not_lt_of_ge hprod) (mul_neg_of_pos_of_neg ha h)
  rw [correlation, evaluate_three]
  simp (disch := decide) only [mass_single, mass_pair, mass_triple]
  change 0 ≤ 2 * (t / N) - (ab / N * (c / N) + ac / N * (b / N) + bc / N * (a / N)) +
    a / N * (b / N) * (c / N)
  have hh : 0 ≤ (2 * N^2 * t - N * (ab * c + ac * b + bc * a) + a * b * c) / N^3 :=
    div_nonneg hpoly (pow_nonneg hN.le _)
  convert hh using 1 <;> field_simp [hN.ne'] <;> ring

private lemma conditional_any {d : ℕ} (A : Fin 3 → Set (Fin d → Bool))
    (hA : ∀ i, IsLowerSet (A i)) (hInc : ∀ i j, i ≠ j → ¬ A i ⊆ A j)
    (e : Perm (Fin 3))
    (hcond : count (A (e 0) ∩ A (e 1)) * count (A (e 0) ∩ A (e 2)) ≤
      count (A (e 0) ∩ (A (e 1) ∩ A (e 2))) * count (A (e 0))) :
    0 ≤ correlation A := by
  have hne : (A (e 0)).Nonempty := by
    by_contra hn
    apply hInc (e 0) (e 1) (fun h => (by decide : (0 : Fin 3) ≠ 1) (e.injective h))
    intro x hx
    exact (hn ⟨x, hx⟩).elim
  rw [← correlation_reindex e.symm A, Equiv.symm_symm]
  exact conditional_head (A ∘ e) (fun i => hA (e i)) hne hcond

private def incomparable (a b : ℕ) : Prop :=
  a &&& b ≠ a ∧ a &&& b ≠ b

private instance (a b : ℕ) : Decidable (incomparable a b) := by
  unfold incomparable
  infer_instance

private lemma incomparable_of_sets (a b : ℕ)
    (h₁ : ¬ (maskSet4 a : Set (Fin 4 → Bool)) ⊆ maskSet4 b)
    (h₂ : ¬ (maskSet4 b : Set (Fin 4 → Bool)) ⊆ maskSet4 a) :
    incomparable a b := by
  constructor
  · intro he
    apply h₁
    intro x hx
    have hh : x ∈ maskSet4 (a &&& b) := by rw [he]; exact hx
    rw [maskSet4_land] at hh
    exact (Finset.mem_inter.mp hh).2
  · intro he
    apply h₂
    intro x hx
    have hh : x ∈ maskSet4 (a &&& b) := by rw [he]; exact hx
    rw [maskSet4_land] at hh
    exact (Finset.mem_inter.mp hh).1

private def eligible (a : ℕ) (s : List ℕ) : List ℕ :=
  s.filter (fun b => decide (a < b ∧ incomparable a b))

private lemma mem_eligible {a b : ℕ} {s : List ℕ} (hm : b ∈ s)
    (h : a < b) (hi : incomparable a b) : b ∈ eligible a s := by
  simp [eligible, hm, h, hi]

private def positiveTriple (a b c : ℕ) : Prop :=
  let ab := a &&& b
  let ac := a &&& c
  let bc := b &&& c
  let A := countMask a
  let B := countMask b
  let C := countMask c
  16 * (countMask ab * C + countMask ac * B + countMask bc * A) ≤
    512 * countMask (a &&& bc) + A * B * C

private instance (a b c : ℕ) : Decidable (positiveTriple a b c) := by
  unfold positiveTriple
  infer_instance

private def triplesFrom (a : ℕ) : Bool :=
  let bs := eligible a masks4
  bs.all (fun b => (eligible b bs).all (fun c => decide (positiveTriple a b c)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma triples_checked : masks4.all triplesFrom = true := by
  decide +kernel

private lemma positive_triple {a b c : ℕ} (ha : a ∈ masks4) (hb : b ∈ masks4) (hc : c ∈ masks4)
    (hab : a < b) (hbc : b < c) (hiab : incomparable a b) (hiac : incomparable a c)
    (hibc : incomparable b c) : positiveTriple a b c := by
  let bs := eligible a masks4
  have hb' : b ∈ bs := mem_eligible hb hab hiab
  have hc' : c ∈ bs := mem_eligible hc (hab.trans hbc) hiac
  have hcheck : triplesFrom a = true := List.all_eq_true.mp triples_checked a ha
  change bs.all (fun b => (eligible b bs).all (fun c => decide (positiveTriple a b c))) = true at hcheck
  have hbcheck := List.all_eq_true.mp hcheck b hb'
  exact of_decide_eq_true (List.all_eq_true.mp hbcheck c (mem_eligible hc' hbc hibc))

private lemma size_as_count (a : ℕ) :
    count (maskSet4 a : Set (Fin 4 → Bool)) = (countMask a : ℝ) := by
  rw [countMask_spec, maskSet4, Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : a.testBit (word4 b) <;> simp [hit, h]

private lemma count_inter_mask (a b : ℕ) :
    count ((maskSet4 a : Set (Fin 4 → Bool)) ∩ maskSet4 b) = (countMask (a &&& b) : ℝ) := by
  rw [← Finset.coe_inter (maskSet4 a) (maskSet4 b), ← maskSet4_land a b, size_as_count]

private lemma count_triple_mask (a b c : ℕ) :
    count ((maskSet4 a : Set (Fin 4 → Bool)) ∩ (maskSet4 b ∩ (maskSet4 c : Set _))) =
      (countMask (a &&& (b &&& c)) : ℝ) := by
  rw [← Finset.coe_inter (maskSet4 b) (maskSet4 c), ← maskSet4_land b c, count_inter_mask]

private lemma correlation_triple (a b c : ℕ) (h : positiveTriple a b c) :
    0 ≤ correlation ![(maskSet4 a : Set (Fin 4 → Bool)), maskSet4 b, maskSet4 c] := by
  unfold positiveTriple at h
  have hh : (16 : ℝ) * (countMask (a &&& b) * (countMask c : ℝ) +
      countMask (a &&& c) * (countMask b : ℝ) + countMask (b &&& c) * (countMask a : ℝ)) ≤
      512 * (countMask (a &&& (b &&& c)) : ℝ) + countMask a * (countMask b : ℝ) * countMask c := by
    exact_mod_cast h
  let A : Fin 3 → Set (Fin 4 → Bool) := ![maskSet4 a, maskSet4 b, maskSet4 c]
  have h0 : A 0 = (maskSet4 a : Set _) := rfl
  have h1 : A 1 = (maskSet4 b : Set _) := rfl
  have h2 : A 2 = (maskSet4 c : Set _) := rfl
  change 0 ≤ correlation A
  rw [correlation, evaluate_three]
  simp (disch := decide) only [mass_single, mass_pair, mass_triple, h0, h1, h2,
    size_as_count, count_inter_mask, count_triple_mask]
  norm_num
  nlinarith only [hh]

private lemma sort_masks {n : ℕ} (A : Fin n → Set (Fin 4 → Bool))
    (hA : ∀ i, IsLowerSet (A i)) (hInc : ∀ i j, i ≠ j → ¬ A i ⊆ A j) :
    ∃ (e : Perm (Fin n)) (m : Fin n → ℕ),
      StrictMono m ∧ (∀ i, m i ∈ masks4) ∧ (∀ i, A (e.symm i) = (maskSet4 (m i) : Set _)) := by
  classical
  choose code hc hset using (fun i => enumerate4 (A i) (hA i))
  have hinj : Function.Injective code := by
    intro i j h
    by_contra hne
    exact hInc i j hne (by rw [hset i, hset j, h])
  let S := univ.image code
  have hcard : S.card = n := by
    dsimp only [S]
    rw [Finset.card_image_of_injective _ hinj]
    simp
  let byIndex (i : Fin n) : S := ⟨code i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  have hbi : Function.Bijective byIndex := by
    refine ⟨fun i j h => hinj (congrArg Subtype.val h), ?_⟩
    rintro ⟨z, hz⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hz
    exact ⟨i, Subtype.ext hi⟩
  let order := S.orderIsoOfFin hcard
  let e := (Equiv.ofBijective byIndex hbi).trans order.symm.toEquiv
  let m (i : Fin n) : ℕ := order i
  have hm (i : Fin n) : code (e.symm i) = m i := by
    change (byIndex (e.symm i)).val = (order i).val
    have h := e.apply_symm_apply i
    change order.symm (byIndex (e.symm i)) = i at h
    exact congrArg Subtype.val (order.symm.injective (h.trans (order.symm_apply_apply i).symm))
  refine ⟨e, m, fun _ _ h => order.strictMono h, ?_, ?_⟩
  · intro i
    rw [← hm i]
    exact hc (e.symm i)
  · intro i
    rw [← hm i]
    exact hset (e.symm i)

private lemma incomparable_sorted {n : ℕ} (A : Fin n → Set (Fin 4 → Bool))
    (hInc : ∀ i j, i ≠ j → ¬ A i ⊆ A j) (e : Perm (Fin n)) (m : Fin n → ℕ)
    (hset : ∀ i, A (e.symm i) = (maskSet4 (m i) : Set _)) :
    ∀ i j, i ≠ j → incomparable (m i) (m j) := by
  intro i j hij
  apply incomparable_of_sets
  · rw [← hset i, ← hset j]
    exact hInc _ _ (fun h => hij (e.symm.injective h))
  · rw [← hset i, ← hset j]
    exact hInc _ _ (fun h => hij ((e.symm.injective h).symm))

private lemma triples_on_four_bits (A : Fin 3 → Set (Fin 4 → Bool))
    (hA : ∀ i, IsLowerSet (A i)) (hInc : ∀ i j, i ≠ j → ¬ A i ⊆ A j) :
    0 ≤ correlation A := by
  obtain ⟨e, m, hmono, hm, hset⟩ := sort_masks A hA hInc
  have h := incomparable_sorted A hInc e m hset
  have hpos := positive_triple (hm 0) (hm 1) (hm 2) (hmono (by decide)) (hmono (by decide))
    (h 0 1 (by decide)) (h 0 2 (by decide)) (h 1 2 (by decide))
  have he : A ∘ e.symm = ![(maskSet4 (m 0) : Set (Fin 4 → Bool)), maskSet4 (m 1), maskSet4 (m 2)] := by
    funext i
    fin_cases i <;> apply hset
  rw [← correlation_reindex e A, he]
  exact correlation_triple (m 0) (m 1) (m 2) hpos

/-- A chain cover of the 168 lower events on four bits. -/
private def chains4 : Fin 24 → List ℕ :=
  ![[0, 1, 3, 7, 15, 31, 63, 4415, 5439, 5951, 7999, 16191],
    [5, 21, 23, 55, 119, 375, 1399, 1407, 5503, 21887],
    [17, 19, 51, 127, 255, 1535, 5631, 22015],
    [85, 87, 95, 383, 511, 4095, 65535],
    [257, 259, 263, 271, 287, 351, 863, 1887, 2047, 32767],
    [261, 277, 279, 311, 319, 831, 895, 1023, 22527],
    [273, 275, 307, 819, 823, 4919, 4927, 13119, 13183, 13311, 30719],
    [341, 343, 855, 887, 1919, 22399],
    [771, 775, 783, 1807, 3855, 3871, 7967, 8031, 24415],
    [787, 791, 799, 1823, 3935, 24447],
    [1285, 1287, 1295, 1311, 1343, 1855, 3903, 3967, 32639],
    [1301, 1303, 1335, 1847, 1911, 14199, 16255],
    [1365, 1367, 1375, 5471, 21855],
    [1799, 1815, 1879, 22359],
    [4369, 4371, 4383, 5407, 5919, 5983, 8063, 8191, 24575],
    [4373, 4375, 4439, 4951, 5975, 6007, 22391],
    [4403, 4407, 4471, 4983, 4991, 6015, 30591],
    [4437, 4447, 4479, 4607, 5119, 6143, 16383],
    [4883, 4887, 4895, 4959, 22367],
    [4915, 13107, 13111, 13175, 30583],
    [5397, 5399, 5431, 5495, 21879],
    [5461, 5463, 21847],
    [5911, 5943, 14135, 14143, 14207, 14335],
    [21845]]

private lemma cover_checked :
    masks4.all (fun a => decide (∃ i : Fin 24, a ∈ chains4 i)) = true := by
  decide +kernel

private lemma chain_checked : ∀ i : Fin 24,
    (chains4 i).all (fun a => (chains4 i).all
      (fun b => decide (¬ incomparable a b))) = true := by
  decide +kernel

theorem width_four {n : ℕ} (A : Fin n → Set (Fin 4 → Bool))
    (hA : ∀ i, IsLowerSet (A i)) (hInc : ∀ i j, i ≠ j → ¬ A i ⊆ A j) : n ≤ 24 := by
  obtain ⟨e, m, _, hm, hset⟩ := sort_masks A hA hInc
  have h := incomparable_sorted A hInc e m hset
  have hc (j : Fin n) : ∃ i : Fin 24, m j ∈ chains4 i :=
    of_decide_eq_true (List.all_eq_true.mp cover_checked (m j) (hm j))
  choose color hcolor using hc
  have hinj : Function.Injective color := by
    intro i j hij
    by_contra hn
    have hj : m j ∈ chains4 (color i) := by simpa only [hij] using hcolor j
    have hp := List.all_eq_true.mp (chain_checked (color i)) (m i) (hcolor i)
    exact (of_decide_eq_true (List.all_eq_true.mp hp (m j) hj)) (h i j hn)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective color hinj

/-- Compare the two nonnegative sides of the four-event numerator after
multiplication by sixteen to the fourth power. -/
private def positiveQuadruple (a b c d : ℕ) : Prop :=
  let ab := a &&& b
  let ac := a &&& c
  let ad := a &&& d
  let bc := b &&& c
  let bd := b &&& d
  let cd := c &&& d
  let A := countMask a
  let B := countMask b
  let C := countMask c
  let D := countMask d
  let AB := countMask ab
  let AC := countMask ac
  let AD := countMask ad
  let BC := countMask bc
  let BD := countMask bd
  let CD := countMask cd
  256 * (2 * (countMask (a &&& bc) * D + countMask (a &&& bd) * C +
      countMask (a &&& cd) * B + countMask (b &&& cd) * A) + AB * CD + AC * BD + AD * BC) +
      A * B * C * D ≤
    24576 * countMask (a &&& (b &&& cd)) +
      16 * (AB * C * D + AC * B * D + AD * B * C + BC * A * D + BD * A * C + CD * A * B)

private def fastCount (x : ℕ) : ℕ :=
  let x := x % 65536
  let x := x - ((x >>> 1) &&& 21845)
  let x := (x &&& 13107) + ((x >>> 2) &&& 13107)
  let x := (x + (x >>> 4)) &&& 3855
  (x + (x >>> 8)) &&& 31

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private lemma fastCount_checked : ∀ (i : Fin 64) (j : Fin 1024),
    fastCount ((j : ℕ) + 1024 * (i : ℕ)) = countMask ((j : ℕ) + 1024 * (i : ℕ)) := by
  decide +kernel

private lemma fastCount_eq (x : ℕ) : fastCount x = countMask x := by
  let y := x % 65536
  have hy : y < 65536 := Nat.mod_lt _ (by decide)
  have hdiv : y / 1024 < 64 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 1024)).2 hy
  have h := fastCount_checked ⟨y / 1024, hdiv⟩ ⟨y % 1024, Nat.mod_lt _ (by decide)⟩
  change fastCount (y % 1024 + 1024 * (y / 1024)) =
    countMask (y % 1024 + 1024 * (y / 1024)) at h
  rw [Nat.mod_add_div] at h
  have hmask : maskSet4 y = maskSet4 x := by
    ext b
    have hl : word4 b < 16 := (index4 b).isLt
    have ht : y.testBit (word4 b) = x.testBit (word4 b) := by
      change (x % 2^16).testBit (word4 b) = _
      simpa [hl] using (Nat.testBit_mod_two_pow x 16 (word4 b))
    simp [maskSet4, ht]
  calc
    fastCount x = fastCount y := by simp [fastCount, y]
    _ = countMask y := h
    _ = countMask x := by rw [countMask_spec, countMask_spec, hmask]

/-- With the first three masks fixed, the inequality is linear in the
cardinalities involving the fourth mask. Truncating a negative coefficient
at zero only increases the side we need to bound. -/
private def sufficientQuad (a b c d : ℕ) : Prop :=
  let A := fastCount a
  let B := fastCount b
  let C := fastCount c
  let AB := fastCount (a &&& b)
  let AC := fastCount (a &&& c)
  let BC := fastCount (b &&& c)
  let U := 512 * fastCount (a &&& (b &&& c)) + A * B * C
  let V := 16 * (AB * C + AC * B + BC * A)
  (U - V) * fastCount d +
    (256 * BC - 16 * B * C) * fastCount (a &&& d) +
    (256 * AC - 16 * A * C) * fastCount (b &&& d) +
    (256 * AB - 16 * A * B) * fastCount (c &&& d) +
    512 * (C * fastCount (a &&& (b &&& d)) + B * fastCount (a &&& (c &&& d)) +
      A * fastCount (b &&& (c &&& d))) ≤
    24576 * fastCount (a &&& (b &&& (c &&& d)))

private instance (a b c d : ℕ) : Decidable (sufficientQuad a b c d) := by
  unfold sufficientQuad
  infer_instance

private lemma sufficientQuad_sound (a b c d : ℕ) (h : sufficientQuad a b c d) :
    positiveQuadruple a b c d := by
  let A := countMask a
  let B := countMask b
  let C := countMask c
  let D := countMask d
  let AB := countMask (a &&& b)
  let AC := countMask (a &&& c)
  let AD := countMask (a &&& d)
  let BC := countMask (b &&& c)
  let BD := countMask (b &&& d)
  let CD := countMask (c &&& d)
  let T := countMask (a &&& (b &&& c))
  let U := 512 * T + A * B * C
  let V := 16 * (AB * C + AC * B + BC * A)
  let W := 512 * (C * countMask (a &&& (b &&& d)) + B * countMask (a &&& (c &&& d)) +
    A * countMask (b &&& (c &&& d)))
  let P := 16 * (AB * C * D + AC * B * D + AD * B * C + BC * A * D + BD * A * C + CD * A * B)
  let Q := 24576 * countMask (a &&& (b &&& (c &&& d)))
  unfold sufficientQuad at h
  simp only [fastCount_eq] at h
  change (U - V) * D + (256 * BC - 16 * B * C) * AD +
    (256 * AC - 16 * A * C) * BD + (256 * AB - 16 * A * B) * CD + W ≤ Q at h
  have hsub (x y z : ℕ) : x * z ≤ ((x - y) + y) * z :=
    Nat.mul_le_mul_right z (by omega)
  have hadd := add_le_add (add_le_add (add_le_add (hsub U V D)
      (hsub (256 * BC) (16 * B * C) AD))
      (hsub (256 * AC) (16 * A * C) BD))
      (hsub (256 * AB) (16 * A * B) CD)
  change 256 * (2 * (T * D + countMask (a &&& (b &&& d)) * C +
      countMask (a &&& (c &&& d)) * B + countMask (b &&& (c &&& d)) * A) +
      AB * CD + AC * BD + AD * BC) + A * B * C * D ≤ Q + P
  calc
    _ = U * D + (256 * BC) * AD + (256 * AC) * BD + (256 * AB) * CD + W := by
      dsimp only [U, W]
      ring
    _ ≤ ((U - V) + V) * D + ((256 * BC - 16 * B * C) + 16 * B * C) * AD +
        ((256 * AC - 16 * A * C) + 16 * A * C) * BD +
        ((256 * AB - 16 * A * B) + 16 * A * B) * CD + W := Nat.add_le_add_right hadd W
    _ = ((U - V) * D + (256 * BC - 16 * B * C) * AD +
          (256 * AC - 16 * A * C) * BD + (256 * AB - 16 * A * B) * CD + W) + P := by
      dsimp only [V, P]
      ring
    _ ≤ Q + P := Nat.add_le_add_right h P

private def quadruplesFrom (a : ℕ) : Bool :=
  let bs := eligible a masks4
  bs.all (fun b =>
    let cs := eligible b bs
    cs.all (fun c => (eligible c cs).all (fun d => decide (sufficientQuad a b c d))))

/-- Split the closed computation into smaller independent kernel checks. -/
private def quadBlock (r : ℕ) : Bool :=
  (masks4.filter (fun a => decide (a % 23 = r))).all quadruplesFrom

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma quadBlock0 : quadBlock 0 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma quadBlock1 : quadBlock 1 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma quadBlock2 : quadBlock 2 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma quadBlock3 : quadBlock 3 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma quadBlock4 : quadBlock 4 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma quadBlock5 : quadBlock 5 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma quadBlock6 : quadBlock 6 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma quadBlock7 : quadBlock 7 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma quadBlock8 : quadBlock 8 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma quadBlock9 : quadBlock 9 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma quadBlock10 : quadBlock 10 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma quadBlock11 : quadBlock 11 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma quadBlock12 : quadBlock 12 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma quadBlock13 : quadBlock 13 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma quadBlock14 : quadBlock 14 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma quadBlock15 : quadBlock 15 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma quadBlock16 : quadBlock 16 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma quadBlock17 : quadBlock 17 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma quadBlock18 : quadBlock 18 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma quadBlock19 : quadBlock 19 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma quadBlock20 : quadBlock 20 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma quadBlock21 : quadBlock 21 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma quadBlock22 : quadBlock 22 = true := by
  decide +kernel

private lemma quadBlocks_checked (r : Fin 23) : quadBlock r = true := by
  fin_cases r
  · exact quadBlock0
  · exact quadBlock1
  · exact quadBlock2
  · exact quadBlock3
  · exact quadBlock4
  · exact quadBlock5
  · exact quadBlock6
  · exact quadBlock7
  · exact quadBlock8
  · exact quadBlock9
  · exact quadBlock10
  · exact quadBlock11
  · exact quadBlock12
  · exact quadBlock13
  · exact quadBlock14
  · exact quadBlock15
  · exact quadBlock16
  · exact quadBlock17
  · exact quadBlock18
  · exact quadBlock19
  · exact quadBlock20
  · exact quadBlock21
  · exact quadBlock22

private lemma quadruples_checked (a : ℕ) (ha : a ∈ masks4) : quadruplesFrom a = true := by
  let r : Fin 23 := ⟨a % 23, Nat.mod_lt _ (by decide)⟩
  have ha' : a ∈ (masks4.filter (fun a => decide (a % 23 = (r : ℕ)))) := by
    exact List.mem_filter.mpr ⟨ha, by simp [r]⟩
  exact List.all_eq_true.mp (quadBlocks_checked r) a ha'

private lemma positive_quadruple {a b c d : ℕ} (ha : a ∈ masks4) (hb : b ∈ masks4) (hc : c ∈ masks4)
    (hd : d ∈ masks4) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hiab : incomparable a b) (hiac : incomparable a c) (hiad : incomparable a d)
    (hibc : incomparable b c) (hibd : incomparable b d) (hicd : incomparable c d) :
    positiveQuadruple a b c d := by
  let bs := eligible a masks4
  let cs := eligible b bs
  have hb' : b ∈ bs := mem_eligible hb hab hiab
  have hc' : c ∈ cs := mem_eligible (mem_eligible hc (hab.trans hbc) hiac) hbc hibc
  have hd' : d ∈ cs := mem_eligible (mem_eligible hd (hab.trans (hbc.trans hcd)) hiad)
      (hbc.trans hcd) hibd
  have hcheck : quadruplesFrom a = true := quadruples_checked a ha
  change bs.all (fun b =>
    let cs := eligible b bs
    cs.all (fun c => (eligible c cs).all (fun d => decide (sufficientQuad a b c d)))) = true at hcheck
  have hbcheck := List.all_eq_true.mp hcheck b hb'
  have hccheck := List.all_eq_true.mp hbcheck c hc'
  exact sufficientQuad_sound a b c d
    (of_decide_eq_true (List.all_eq_true.mp hccheck d (mem_eligible hd' hcd hicd)))

private lemma count_quadruple_mask (a b c d : ℕ) :
    count ((maskSet4 a : Set (Fin 4 → Bool)) ∩
      (maskSet4 b ∩ (maskSet4 c ∩ (maskSet4 d : Set _)))) =
      (countMask (a &&& (b &&& (c &&& d))) : ℝ) := by
  rw [← Finset.coe_inter (maskSet4 c) (maskSet4 d), ← maskSet4_land c d, count_triple_mask]

private lemma correlation_quadruple (a b c d : ℕ) (h : positiveQuadruple a b c d) :
    0 ≤ correlation ![(maskSet4 a : Set (Fin 4 → Bool)), maskSet4 b, maskSet4 c, maskSet4 d] := by
  unfold positiveQuadruple at h
  let v (m : ℕ) : ℝ := countMask m
  have hh : 256 * (2 * (v (a &&& (b &&& c)) * v d + v (a &&& (b &&& d)) * v c +
      v (a &&& (c &&& d)) * v b + v (b &&& (c &&& d)) * v a) +
      v (a &&& b) * v (c &&& d) + v (a &&& c) * v (b &&& d) + v (a &&& d) * v (b &&& c)) +
      v a * v b * v c * v d ≤
    24576 * v (a &&& (b &&& (c &&& d))) +
      16 * (v (a &&& b) * v c * v d + v (a &&& c) * v b * v d + v (a &&& d) * v b * v c +
        v (b &&& c) * v a * v d + v (b &&& d) * v a * v c + v (c &&& d) * v a * v b) := by
    dsimp only [v]
    exact_mod_cast h
  let A : Fin 4 → Set (Fin 4 → Bool) := ![maskSet4 a, maskSet4 b, maskSet4 c, maskSet4 d]
  have h0 : A 0 = (maskSet4 a : Set _) := rfl
  have h1 : A 1 = (maskSet4 b : Set _) := rfl
  have h2 : A 2 = (maskSet4 c : Set _) := rfl
  have h3 : A 3 = (maskSet4 d : Set _) := rfl
  change 0 ≤ correlation A
  rw [correlation, evaluate_four]
  simp (disch := decide) only [mass_single, mass_pair, mass_triple, mass_four, h0, h1, h2, h3,
    size_as_count, count_inter_mask, count_triple_mask, count_quadruple_mask]
  dsimp only [v] at hh
  norm_num
  nlinarith only [hh]

theorem quadruples_on_four_bits (A : Fin 4 → Set (Fin 4 → Bool))
    (hA : ∀ i, IsLowerSet (A i)) (hInc : ∀ i j, i ≠ j → ¬ A i ⊆ A j) :
    0 ≤ correlation A := by
  obtain ⟨e, m, hmono, hm, hset⟩ := sort_masks A hA hInc
  have h := incomparable_sorted A hInc e m hset
  have hpos := positive_quadruple (hm 0) (hm 1) (hm 2) (hm 3)
    (hmono (by decide)) (hmono (by decide)) (hmono (by decide))
    (h 0 1 (by decide)) (h 0 2 (by decide)) (h 0 3 (by decide))
    (h 1 2 (by decide)) (h 1 3 (by decide)) (h 2 3 (by decide))
  have he : A ∘ e.symm = ![(maskSet4 (m 0) : Set (Fin 4 → Bool)), maskSet4 (m 1),
      maskSet4 (m 2), maskSet4 (m 3)] := by
    funext i
    fin_cases i <;> apply hset
  rw [← correlation_reindex e A, he]
  exact correlation_quadruple (m 0) (m 1) (m 2) (m 3) hpos

end SahiFourBits

namespace OMA.R_arxiv_2107_09838_R1_H1_R1_H2_R1_H2_R1

open OMA.S_arxiv_2107_09838

/-- Four fair bits, with incomparable families of size between five and twenty-four. -/
def H1 : Prop := by
  classical
  exact ∀ (n : ℕ) (A : Fin n → Set (Fin 4 → Bool)), 5 ≤ n → n ≤ 24 →
    (∀ i, IsLowerSet (A i)) → (∀ i j, i ≠ j → ¬ A i ⊆ A j) →
    0 ≤ ∑ σ : Equiv.Perm (Fin n), (-1 : ℝ)^((cycles σ).card - 1) *
      ∏ c ∈ cycles σ, (∑ b : Fin 4 → Bool, ∏ i ∈ c, (A i).indicator (fun _ => (1 : ℝ)) b)/(2 : ℝ)^4

/-- On at least five bits, the three-event case with three strictly negative
conditional covariances. -/
def H2 : Prop := by
  classical
  exact ∀ (d : ℕ) (A : Fin 3 → Set (Fin d → Bool)), 5 ≤ d →
    (∀ i, IsLowerSet (A i)) → (∀ i j, i ≠ j → ¬ A i ⊆ A j) →
    (let μ (B : Set (Fin d → Bool)) := ∑ b, B.indicator (fun _ => (1 : ℝ)) b
     ∀ e : Equiv.Perm (Fin 3),
      μ (A (e 0) ∩ (A (e 1) ∩ A (e 2))) * μ (A (e 0)) <
        μ (A (e 0) ∩ A (e 1)) * μ (A (e 0) ∩ A (e 2))) →
    0 ≤ ∑ σ : Equiv.Perm (Fin 3), (-1 : ℝ)^((cycles σ).card - 1) *
      ∏ c ∈ cycles σ, (∑ b : Fin d → Bool, ∏ i ∈ c, (A i).indicator (fun _ => (1 : ℝ)) b)/(2 : ℝ)^d

/-- Incomparable families of at least four lower events on at least five bits. -/
def H3 : Prop := by
  classical
  exact ∀ (d n : ℕ) (A : Fin n → Set (Fin d → Bool)), 5 ≤ d → 4 ≤ n →
    (∀ i, IsLowerSet (A i)) → (∀ i j, i ≠ j → ¬ A i ⊆ A j) →
    0 ≤ ∑ σ : Equiv.Perm (Fin n), (-1 : ℝ)^((cycles σ).card - 1) *
      ∏ c ∈ cycles σ, (∑ b : Fin d → Bool, ∏ i ∈ c, (A i).indicator (fun _ => (1 : ℝ)) b)/(2 : ℝ)^d

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2107_09838_R1_H1_R1_H2_R1.H2 := by
  classical
  intro four negative large d n A hd hn hA hInc
  by_cases h4 : d = 4
  · subst d
    by_cases h3 : n = 3
    · subst n
      rw [← SahiFourBits.correlation_eq A]
      exact SahiFourBits.triples_on_four_bits A hA hInc
    · by_cases h4n : n = 4
      · subst n
        rw [← SahiFourBits.correlation_eq A]
        exact SahiFourBits.quadruples_on_four_bits A hA hInc
      · exact four n A (by omega) (SahiFourBits.width_four A hA hInc) hA hInc
  · by_cases h3 : n = 3
    · subst n
      by_cases hp : ∃ e : Equiv.Perm (Fin 3),
          SahiFourBits.count (A (e 0) ∩ A (e 1)) * SahiFourBits.count (A (e 0) ∩ A (e 2)) ≤
          SahiFourBits.count (A (e 0) ∩ (A (e 1) ∩ A (e 2))) * SahiFourBits.count (A (e 0))
      · obtain ⟨e, he⟩ := hp
        rw [← SahiFourBits.correlation_eq A]
        exact SahiFourBits.conditional_any A hA hInc e he
      · push_neg at hp
        exact negative d A (by omega) hA hInc hp
    · exact large d n A (by omega) (by omega) hA hInc

end OMA.R_arxiv_2107_09838_R1_H1_R1_H2_R1_H2_R1
