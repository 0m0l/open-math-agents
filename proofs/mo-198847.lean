import OMAStatements.S_mo_198847

/-!
Six unit disks (or six thin coins of any thickness) in `ℝ³` can pairwise touch.

Reading (1): for six distinct unit vectors `u = (0, a, b)` take the unit disk in the plane
spanned by `e₀` and `u`, centred at `u`. All six contain the origin, two of them meet only at
the origin, and the origin is on the relative boundary of each.

Reading (2): two stacked layers of three coins whose centres form an equilateral triangle of
side `2`, the layers at heights `0` and `2ε`.
-/

namespace OMA.S_mo_198847.Aux

/-- An explicit isometry of `ℝ³`: a rotation about the first axis followed by a shift. -/
noncomputable def G (a b c0 c1 c2 : ℝ) (p : E3) : E3 :=
  !₂[p 0 + c0, a * p 1 - b * p 2 + c1, b * p 1 + a * p 2 + c2]

lemma V0 (x y z : ℝ) : (!₂[x, y, z] : E3) 0 = x := rfl
lemma V1 (x y z : ℝ) : (!₂[x, y, z] : E3) 1 = y := rfl
lemma V2 (x y z : ℝ) : (!₂[x, y, z] : E3) 2 = z := rfl

lemma G0 (a b c0 c1 c2 : ℝ) (p : E3) : G a b c0 c1 c2 p 0 = p 0 + c0 := rfl
lemma G1 (a b c0 c1 c2 : ℝ) (p : E3) : G a b c0 c1 c2 p 1 = a * p 1 - b * p 2 + c1 := rfl
lemma G2 (a b c0 c1 c2 : ℝ) (p : E3) : G a b c0 c1 c2 p 2 = b * p 1 + a * p 2 + c2 := rfl

lemma ext3 {p q : E3} (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) : p = q := by
  ext i
  fin_cases i
  exacts [h0, h1, h2]

lemma iso (a b c0 c1 c2 : ℝ) (hab : a ^ 2 + b ^ 2 = 1) : Isometry (G a b c0 c1 c2) := by
  refine Isometry.of_dist_eq fun x y => ?_
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  congr 1
  simp only [Fin.sum_univ_three, Real.dist_eq, sq_abs, G0, G1, G2]
  linear_combination ((x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2) * hab

/-! Reading (1): unit disks. -/

noncomputable def ua : Fin 6 → ℝ := ![1, -1, 0, 0, 3 / 5, -3 / 5]
noncomputable def ub : Fin 6 → ℝ := ![0, 0, 1, -1, 4 / 5, -4 / 5]

lemma hu (k : Fin 6) : ua k ^ 2 + ub k ^ 2 = 1 := by
  fin_cases k <;> norm_num [ua, ub]

noncomputable def DC (k : Fin 6) : Set E3 := G (ua k) (ub k) 0 (ua k) (ub k) '' stdDisk

lemma zero_mem (a b : ℝ) : (0 : E3) ∈ G a b 0 a b '' stdDisk := by
  refine ⟨!₂[0, -1, 0], ?_, ?_⟩
  · show (!₂[0, -1, 0] : E3) 0 ^ 2 + (!₂[0, -1, 0] : E3) 1 ^ 2 ≤ 1 ∧ (!₂[0, -1, 0] : E3) 2 = 0
    rw [V0, V1, V2]
    norm_num
  · apply ext3 <;> simp [G0, G1, G2]

lemma two_mem (a b : ℝ) : (!₂[0, 2 * a, 2 * b] : E3) ∈ G a b 0 a b '' stdDisk := by
  refine ⟨!₂[0, 1, 0], ?_, ?_⟩
  · show (!₂[0, 1, 0] : E3) 0 ^ 2 + (!₂[0, 1, 0] : E3) 1 ^ 2 ≤ 1 ∧ (!₂[0, 1, 0] : E3) 2 = 0
    rw [V0, V1, V2]
    norm_num
  · apply ext3 <;> simp [G0, G1, G2] <;> ring

lemma mem_disk (a b : ℝ) (p : E3) (h : p ∈ G a b 0 a b '' stdDisk) :
    ∃ x s : ℝ, x ^ 2 + (s - 1) ^ 2 ≤ 1 ∧ p 0 = x ∧ p 1 = s * a ∧ p 2 = s * b := by
  obtain ⟨q, ⟨h1, h2⟩, rfl⟩ := h
  refine ⟨q 0, q 1 + 1, ?_, ?_, ?_, ?_⟩
  · have e : q 1 + 1 - 1 = q 1 := by ring
    rw [e]
    exact h1
  · rw [G0]
    ring
  · rw [G1, h2]
    ring
  · rw [G2, h2]
    ring

lemma pair (i j : Fin 6) (hij : i ≠ j) (s s' : ℝ) (hs : 0 ≤ s) (hs' : 0 ≤ s')
    (h1 : s * ua i = s' * ua j) (h2 : s * ub i = s' * ub j) : s = 0 := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | (norm_num [ua, ub] at h1 h2 ⊢; linarith)

lemma inter_zero (i j : Fin 6) (hij : i ≠ j) (p : E3) (hi : p ∈ DC i) (hj : p ∈ DC j) :
    p = 0 := by
  obtain ⟨x, s, hxs, h0, h1, h2⟩ := mem_disk (ua i) (ub i) p hi
  obtain ⟨x', s', hxs', h0', h1', h2'⟩ := mem_disk (ua j) (ub j) p hj
  have hs : 0 ≤ s := by nlinarith [sq_nonneg x, sq_nonneg s]
  have hs' : 0 ≤ s' := by nlinarith [sq_nonneg x', sq_nonneg s']
  have hs0 : s = 0 := pair i j hij s s' hs hs' (h1.symm.trans h1') (h2.symm.trans h2')
  have hx2 : x ^ 2 = 0 := by
    rw [hs0] at hxs
    exact le_antisymm (by nlinarith) (sq_nonneg x)
  have hx : x = 0 := (pow_eq_zero_iff two_ne_zero).mp hx2
  apply ext3
  · rw [h0, hx, PiLp.zero_apply]
  · rw [h1, hs0, zero_mul, PiLp.zero_apply]
  · rw [h2, hs0, zero_mul, PiLp.zero_apply]

lemma disk_neg (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) (t : ℝ) (ht : t < 0) :
    t • (!₂[0, 2 * a, 2 * b] : E3) ∉ G a b 0 a b '' stdDisk := by
  intro h
  obtain ⟨x, s, hxs, h0, h1, h2⟩ := mem_disk a b _ h
  rw [PiLp.smul_apply, V1, smul_eq_mul] at h1
  rw [PiLp.smul_apply, V2, smul_eq_mul] at h2
  have hst : s = 2 * t := by
    linear_combination (-a) * h1 + (-b) * h2 - (s - 2 * t) * hab
  rw [hst] at hxs
  nlinarith [sq_nonneg x, sq_nonneg t]

/-- A point of a set whose line through `0` and `v` leaves the set on the negative side is not
in the relative interior. -/
lemma not_mem_ii {S : Set E3} {v : E3} (h0 : (0 : E3) ∈ S) (hv : v ∈ S)
    (hneg : ∀ t : ℝ, t < 0 → t • v ∉ S) : (0 : E3) ∉ intrinsicInterior ℝ S := by
  intro h
  rw [mem_intrinsicInterior] at h
  obtain ⟨y, hy, hy0⟩ := h
  have hmem : ∀ t : ℝ, t • v ∈ affineSpan ℝ S := by
    intro t
    have := AffineSubspace.smul_vsub_vadd_mem (affineSpan ℝ S) t (mem_affineSpan ℝ hv)
      (mem_affineSpan ℝ h0) (mem_affineSpan ℝ h0)
    simpa using this
  let f : ℝ → affineSpan ℝ S := fun t => ⟨t • v, hmem t⟩
  have hf : Continuous f := (continuous_id.smul continuous_const).subtype_mk hmem
  have hf0 : f 0 = y := Subtype.ext (by simp [f, hy0])
  have hn : f ⁻¹' interior (((↑) : affineSpan ℝ S → E3) ⁻¹' S) ∈ nhds (0 : ℝ) := by
    apply hf.continuousAt.preimage_mem_nhds
    rw [hf0]
    exact isOpen_interior.mem_nhds hy
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hn
  have hin : f (-(r / 2)) ∈ interior (((↑) : affineSpan ℝ S → E3) ⁻¹' S) := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by linarith)]
    linarith
  have hS := interior_subset hin
  exact hneg (-(r / 2)) (by linarith) hS

lemma disks_exist :
    ∃ D : Fin 6 → Set E3, (∀ i, IsDiskCoin (D i)) ∧
        ∀ i j, i ≠ j → (D i ∩ D j).Nonempty ∧
          Disjoint (intrinsicInterior ℝ (D i)) (intrinsicInterior ℝ (D j)) := by
  refine ⟨DC, fun k => ⟨_, iso _ _ _ _ _ (hu k), rfl⟩, ?_⟩
  intro i j hij
  refine ⟨⟨0, zero_mem _ _, zero_mem _ _⟩, ?_⟩
  rw [Set.disjoint_left]
  intro p hpi hpj
  have h0 : p = 0 :=
    inter_zero i j hij p (intrinsicInterior_subset hpi) (intrinsicInterior_subset hpj)
  subst h0
  exact not_mem_ii (zero_mem _ _) (two_mem _ _) (fun t ht => disk_neg _ _ (hu i) t ht) hpi

/-! Reading (2): thin coins. -/

def px : Fin 6 → ℝ := ![0, 2, 1, 0, 2, 1]
def py (s : ℝ) : Fin 6 → ℝ := ![0, 0, s, 0, 0, s]
def hz (ε : ℝ) : Fin 6 → ℝ := ![0, 0, 0, 2 * ε, 2 * ε, 2 * ε]

noncomputable def TC (s ε : ℝ) (k : Fin 6) : Set E3 :=
  G 1 0 (px k) (py s k) (hz ε k) '' stdThinCoin ε

lemma mem_thin (c0 c1 c2 ε : ℝ) (p : E3) :
    p ∈ G 1 0 c0 c1 c2 '' stdThinCoin ε ↔
      (p 0 - c0) ^ 2 + (p 1 - c1) ^ 2 ≤ 1 ∧ |p 2 - c2| ≤ ε := by
  constructor
  · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
    rw [G0, G1, G2]
    have e1 : q 0 + c0 - c0 = q 0 := by ring
    have e2 : 1 * q 1 - 0 * q 2 + c1 - c1 = q 1 := by ring
    have e3 : 0 * q 1 + 1 * q 2 + c2 - c2 = q 2 := by ring
    rw [e1, e2, e3]
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨!₂[p 0 - c0, p 1 - c1, p 2 - c2], ?_, ?_⟩
    · rw [stdThinCoin, Set.mem_ofPred_eq, V0, V1, V2]
      exact ⟨h1, h2⟩
    · apply ext3 <;> simp [G0, G1, G2]

lemma mem_TC (s ε : ℝ) (k : Fin 6) (p : E3) :
    p ∈ TC s ε k ↔ (p 0 - px k) ^ 2 + (p 1 - py s k) ^ 2 ≤ 1 ∧ |p 2 - hz ε k| ≤ ε :=
  mem_thin _ _ _ _ _

lemma f1 (s : ℝ) (hs : s ^ 2 = 3) (i j : Fin 6) :
    (px i - px j) ^ 2 + (py s i - py s j) ^ 2 ≤ 4 := by
  fin_cases i <;> fin_cases j <;> norm_num [px, py] <;> nlinarith [hs]

lemma f2 (ε : ℝ) (hε : 0 < ε) (i j : Fin 6) :
    -(2 * ε) ≤ hz ε i - hz ε j ∧ hz ε i - hz ε j ≤ 2 * ε := by
  fin_cases i <;> fin_cases j <;> norm_num [hz] <;> linarith

lemma f3 (s : ℝ) (hs : s ^ 2 = 3) (ε : ℝ) (i j : Fin 6) (hij : i ≠ j) :
    (px i - px j) ^ 2 + (py s i - py s j) ^ 2 = 4 ∨
      hz ε i - hz ε j = 2 * ε ∨ hz ε i - hz ε j = -(2 * ε) := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | (left; norm_num [px, py] <;> nlinarith [hs])
    | (right; left; norm_num [hz]; done)
    | (right; right; norm_num [hz]; done)

lemma eq_mid {x y a1 b1 a2 b2 : ℝ} (h1 : (x - a1) ^ 2 + (y - b1) ^ 2 ≤ 1)
    (h2 : (x - a2) ^ 2 + (y - b2) ^ 2 ≤ 1) (hd : (a1 - a2) ^ 2 + (b1 - b2) ^ 2 = 4) :
    x = (a1 + a2) / 2 := by
  have h : (x - (a1 + a2) / 2) ^ 2 = 0 :=
    le_antisymm (by nlinarith [sq_nonneg (y - (b1 + b2) / 2)]) (sq_nonneg _)
  have := (pow_eq_zero_iff two_ne_zero).mp h
  linarith

lemma shift {S : Set E3} {p : E3} (hp : p ∈ interior S) (k : Fin 3) :
    ∃ δ : ℝ, 0 < δ ∧ p + EuclideanSpace.single k δ ∈ S := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp
  obtain ⟨r, hr, hb⟩ := hp
  refine ⟨r / 2, by linarith, hb ?_⟩
  rw [Metric.mem_ball, dist_self_add_left, EuclideanSpace.norm_single, Real.norm_eq_abs,
    abs_of_pos (by linarith)]
  linarith

lemma C00 (p : E3) (δ : ℝ) : (p + EuclideanSpace.single 0 δ : E3) 0 = p 0 + δ := by simp
lemma C01 (p : E3) (δ : ℝ) : (p + EuclideanSpace.single 0 δ : E3) 1 = p 1 := by simp
lemma C02 (p : E3) (δ : ℝ) : (p + EuclideanSpace.single 0 δ : E3) 2 = p 2 := by simp
lemma C20 (p : E3) (δ : ℝ) : (p + EuclideanSpace.single 2 δ : E3) 0 = p 0 := by simp
lemma C21 (p : E3) (δ : ℝ) : (p + EuclideanSpace.single 2 δ : E3) 1 = p 1 := by simp
lemma C22 (p : E3) (δ : ℝ) : (p + EuclideanSpace.single 2 δ : E3) 2 = p 2 + δ := by simp

lemma thin_exist (ε : ℝ) (hε : 0 < ε) :
    ∃ C : Fin 6 → Set E3, (∀ i, IsThinCoin ε (C i)) ∧
        ∀ i j, i ≠ j → (C i ∩ C j).Nonempty ∧
          Disjoint (interior (C i)) (interior (C j)) := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨TC (Real.sqrt 3) ε, fun k => ⟨_, iso 1 0 _ _ _ (by norm_num), rfl⟩, ?_⟩
  intro i j hij
  have h1 := f1 _ hs i j
  have h2 := f2 ε hε i j
  refine ⟨⟨!₂[(px i + px j) / 2, (py (Real.sqrt 3) i + py (Real.sqrt 3) j) / 2,
      (hz ε i + hz ε j) / 2], ?_, ?_⟩, ?_⟩
  · rw [mem_TC, V0, V1, V2, abs_le]
    exact ⟨by nlinarith [h1], by constructor <;> linarith [h2.1, h2.2]⟩
  · rw [mem_TC, V0, V1, V2, abs_le]
    exact ⟨by nlinarith [h1], by constructor <;> linarith [h2.1, h2.2]⟩
  · rw [Set.disjoint_left]
    intro p hpi hpj
    have hp : p ∈ interior (TC (Real.sqrt 3) ε i ∩ TC (Real.sqrt 3) ε j) := by
      rw [interior_inter]
      exact ⟨hpi, hpj⟩
    have hp' := interior_subset hp
    rw [Set.mem_inter_iff, mem_TC, mem_TC] at hp'
    rcases f3 _ hs ε i j hij with hP | hH | hH
    · obtain ⟨δ, hδ, hq⟩ := shift hp 0
      rw [Set.mem_inter_iff, mem_TC, mem_TC, C00, C01, C02] at hq
      have e1 := eq_mid hp'.1.1 hp'.2.1 hP
      have e2 := eq_mid hq.1.1 hq.2.1 hP
      linarith
    · obtain ⟨δ, hδ, hq⟩ := shift hp 2
      rw [Set.mem_inter_iff, mem_TC, mem_TC, C20, C21, C22] at hq
      have a1 := abs_le.mp hp'.1.2
      have a2 := abs_le.mp hp'.2.2
      have b1 := abs_le.mp hq.1.2
      have b2 := abs_le.mp hq.2.2
      linarith [a1.1, a1.2, a2.1, a2.2, b1.1, b1.2, b2.1, b2.2]
    · obtain ⟨δ, hδ, hq⟩ := shift hp 2
      rw [Set.mem_inter_iff, mem_TC, mem_TC, C20, C21, C22] at hq
      have a1 := abs_le.mp hp'.1.2
      have a2 := abs_le.mp hp'.2.2
      have b1 := abs_le.mp hq.1.2
      have b2 := abs_le.mp hq.2.2
      linarith [a1.1, a1.2, a2.1, a2.2, b1.1, b1.2, b2.1, b2.2]

end OMA.S_mo_198847.Aux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_198847.main) := by
  rintro (h | ⟨ε₀, hε₀, h⟩)
  · exact h OMA.S_mo_198847.Aux.disks_exist
  · exact h (ε₀ / 2) (by linarith) (by linarith)
      (OMA.S_mo_198847.Aux.thin_exist (ε₀ / 2) (by linarith))
