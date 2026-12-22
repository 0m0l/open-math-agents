import OMAReductions.R_oeis_a391205_R2_H1_R1

open OMA.R_oeis_a391205_R2 Finset

private abbrev Index := Σ _ : ℕ, ℕ

private def terms (k : ℕ) : Finset Index :=
  (range (k + 1)).sigma fun i => range (k - i + 1)

private theorem mem_terms {k : ℕ} {u : Index} : u ∈ terms k ↔ u.1 + u.2 ≤ k := by
  unfold terms
  rw [mem_sigma, mem_range, mem_range]
  omega

private def coeff (a b c k : ℕ) (u : Index) : ℕ :=
  k.choose u.1 * (k - u.1).choose u.2 * a ^ u.1 * b ^ u.2 * c ^ (k - u.1 - u.2)

private def place (p g : ℕ) (u : Index) : ℕ := u.1 * (p + g) + u.2 * p

private theorem tri_power (a b c p g k : ℕ) :
    (a * 10 ^ (p + g) + b * 10 ^ p + c) ^ k =
      ∑ u ∈ terms k, coeff a b c k u * 10 ^ place p g u := by
  unfold terms
  rw [sum_sigma, add_assoc, add_pow]
  apply sum_congr rfl
  intro i _
  rw [add_pow, mul_sum, sum_mul]
  apply sum_congr rfl
  intro j _
  simp only [coeff, place, Nat.cast_id, mul_pow, ← pow_mul, pow_add]
  ring

private theorem coefficient_budget {a b c k : ℕ} (ha : a ≤ 9) (hb : b ≤ 9) (hc : c ≤ 9)
    (hk : k ≤ 14) : (∑ u ∈ terms k, coeff a b c k u) < 10 ^ 21 := by
  have eq := tri_power a b c 0 0 k
  simp [place] at eq
  rw [← eq]
  exact ((Nat.pow_le_pow_left (by omega : a + b + c ≤ 27) k).trans
    (Nat.pow_le_pow_right (by decide : 0 < 27) hk)).trans_lt (by decide)

/-- A coefficient separated from its neighbors occupies its own decimal block. -/
private theorem isolated {ι : Type} [DecidableEq ι] (s : Finset ι) (f ex : ι → ℕ)
    {u : ι} (hu : u ∈ s) {w : ℕ} (budget : (∑ t ∈ s, f t) < 10 ^ w)
    (far : ∀ t ∈ s, t ≠ u → ex t + w ≤ ex u ∨ ex u + w ≤ ex t)
    (hit : 7 ∈ Nat.digits 10 (f u)) :
    7 ∈ Nat.digits 10 (∑ t ∈ s, f t * 10 ^ ex t) := by
  let low := (s.erase u).filter fun t => ex t < ex u
  let high := (s.erase u).filter fun t => ¬ ex t < ex u
  let l := ∑ t ∈ low, f t * 10 ^ ex t
  let h := ∑ t ∈ high, f t * 10 ^ (ex t - (ex u + w))
  have coeff_lt : f u < 10 ^ w := (single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hu).trans_lt budget
  have hfarLow (t : ι) (ht : t ∈ low) : ex t + w ≤ ex u := by
    obtain ⟨he, hlt⟩ := mem_filter.mp ht
    obtain ⟨hne, ht'⟩ := mem_erase.mp he
    exact (far t ht' hne).resolve_right (by omega)
  have hfarHigh (t : ι) (ht : t ∈ high) : ex u + w ≤ ex t := by
    obtain ⟨he, hlt⟩ := mem_filter.mp ht
    obtain ⟨hne, ht'⟩ := mem_erase.mp he
    have alt := far t ht' hne
    by_cases hw : w = 0
    · omega
    · exact alt.resolve_left (by omega)
  have low_lt : l < 10 ^ ex u := by
    by_cases hw : w ≤ ex u
    · have hsum : (∑ t ∈ low, f t) < 10 ^ w := by
        exact (sum_le_sum_of_subset_of_nonneg
          (fun t ht => mem_of_mem_erase (mem_filter.mp ht).1) (fun _ _ _ => Nat.zero_le _)).trans_lt budget
      calc
        l ≤ ∑ t ∈ low, f t * 10 ^ (ex u - w) := sum_le_sum fun t ht =>
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by have := hfarLow t ht; omega))
        _ = (∑ t ∈ low, f t) * 10 ^ (ex u - w) := by rw [sum_mul]
        _ < 10 ^ w * 10 ^ (ex u - w) :=
          Nat.mul_lt_mul_of_pos_right hsum (by positivity)
        _ = 10 ^ ex u := by rw [← pow_add]; congr 1; omega
    · have he : low = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro t ht
        have := hfarLow t ht
        omega
      simp [l, he]
  have high_eq : (∑ t ∈ high, f t * 10 ^ ex t) = 10 ^ (ex u + w) * h := by
    unfold h
    rw [mul_sum]
    apply sum_congr rfl
    intro t ht
    have eq : ex u + w + (ex t - (ex u + w)) = ex t := by have := hfarHigh t ht; omega
    conv_lhs => rw [← eq, pow_add]
    ring
  have eq : (∑ t ∈ s, f t * 10 ^ ex t) = l + 10 ^ ex u * (f u + 10 ^ w * h) := by
    rw [← sum_erase_add _ _ hu, ← sum_filter_add_sum_filter_not (s := s.erase u)
      (p := fun t => ex t < ex u)]
    change l + (∑ t ∈ high, f t * 10 ^ ex t) + f u * 10 ^ ex u = _
    rw [high_eq, pow_add]
    ring
  rw [eq, append_block low_lt, append_block coeff_lt]
  exact Or.inr (Or.inl hit)

private theorem zero_gap {p g i j w : ℕ} (hp : w ≤ p) (h : i ≠ 0 ∨ j ≠ 0) :
    w ≤ i * (p + g) + j * p := by
  rcases h with hi | hj
  · have := Nat.le_mul_of_pos_left (p + g) (Nat.pos_of_ne_zero hi)
    omega
  · have := Nat.le_mul_of_pos_left p (Nat.pos_of_ne_zero hj)
    omega

private theorem first_gap {p g i j w : ℕ} (hp : w ≤ p) (hg : w ≤ g)
    (h : i ≠ 0 ∨ j ≠ 1) :
    i * (p + g) + j * p + w ≤ p ∨ p + w ≤ i * (p + g) + j * p := by
  by_cases hi : i = 0
  · subst i
    have hj : j ≠ 1 := h.resolve_left (by simp)
    by_cases hz : j = 0
    · subst j
      simp [hp]
    · have hj2 : 2 ≤ j := by omega
      have hmul := Nat.mul_le_mul_right p hj2
      omega
  · have hmul := Nat.le_mul_of_pos_left (p + g) (Nat.pos_of_ne_zero hi)
    omega

private theorem place_and_drop {k p g : ℕ} {u : Index} (hu : u ∈ terms k) :
    place p g u + ((k - u.1 - u.2) * (g + p) + u.2 * g) = k * (p + g) := by
  have h := mem_terms.mp hu
  unfold place
  calc
    _ = (u.1 + u.2 + (k - u.1 - u.2)) * (p + g) := by ring
    _ = _ := by congr 1; omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem end_certificate : ∀ a b c : Fin 9,
    (a.val = 0 ∧ c.val = 0 ∧ (b.val = 1 ∨ b.val = 3)) ∨
      ∃ k : Fin 14,
        let n := k.val + 1
        7 ∈ Nat.digits 10 ((c.val + 1) ^ n) ∨
        7 ∈ Nat.digits 10 (n * (b.val + 1) * (c.val + 1) ^ (n - 1)) ∨
        7 ∈ Nat.digits 10 ((a.val + 1) ^ n) ∨
        7 ∈ Nat.digits 10 (n * (b.val + 1) * (a.val + 1) ^ (n - 1)) := by decide +kernel

private theorem end_hits {a b c p g k : ℕ} (ha : a ≤ 9) (hb : b ≤ 9) (hc : c ≤ 9)
    (hp : 100 ≤ p) (hg : 100 ≤ g) (hk0 : 0 < k) (hk : k ≤ 14)
    (hit : 7 ∈ Nat.digits 10 (c ^ k) ∨
      7 ∈ Nat.digits 10 (k * b * c ^ (k - 1)) ∨
      7 ∈ Nat.digits 10 (a ^ k) ∨
      7 ∈ Nat.digits 10 (k * b * a ^ (k - 1))) :
    7 ∈ Nat.digits 10 ((a * 10 ^ (p + g) + b * 10 ^ p + c) ^ k) := by
  rw [tri_power]
  have budget := coefficient_budget ha hb hc hk
  rcases hit with h | h | h | h
  · apply isolated (terms k) _ _ (u := ⟨0, 0⟩) (w := 21) (mem_terms.mpr (by simp)) budget
    · intro u hu hne
      obtain ⟨i, j⟩ := u
      right
      change 0 * (p + g) + 0 * p + 21 ≤ i * (p + g) + j * p
      have h' : i ≠ 0 ∨ j ≠ 0 := by
        by_contra! h'
        exact hne (by simp [h'.1, h'.2])
      simpa using zero_gap (g := g) (w := 21) (by omega : 21 ≤ p) h'
    · simpa [coeff] using h
  · have hb₀ : (⟨0, 1⟩ : Index) ∈ terms k := mem_terms.mpr (by change 0 + 1 ≤ k; omega)
    apply isolated (terms k) _ _ (u := ⟨0, 1⟩) (w := 21) hb₀ budget
    · intro u hu hne
      obtain ⟨i, j⟩ := u
      have h' : i ≠ 0 ∨ j ≠ 1 := by
        by_contra! h'
        exact hne (by simp [h'.1, h'.2])
      simpa [place] using first_gap (w := 21) (by omega : 21 ≤ p) (by omega : 21 ≤ g) h'
    · simpa [coeff, Nat.choose_one_right, mul_comm, mul_left_comm] using h
  · apply isolated (terms k) _ _ (u := ⟨k, 0⟩) (w := 21) (mem_terms.mpr (by simp)) budget
    · intro u hu hne
      have hsum := place_and_drop (p := p) (g := g) hu
      have hu' := mem_terms.mp hu
      have h' : k - u.1 - u.2 ≠ 0 ∨ u.2 ≠ 0 := by
        by_contra! h'
        have hi : u.1 = k := by omega
        exact hne (Sigma.ext hi (heq_of_eq h'.2))
      have far := zero_gap (p := g) (g := p) (w := 21) (by omega) h'
      left
      rw [show place p g ⟨k, 0⟩ = k * (p + g) by simp [place]]
      omega
    · simpa [coeff] using h
  · have hu₀ : (⟨k - 1, 1⟩ : Index) ∈ terms k := mem_terms.mpr (by change k - 1 + 1 ≤ k; omega)
    apply isolated (terms k) _ _ (u := ⟨k - 1, 1⟩) (w := 21) hu₀ budget
    · intro u hu hne
      have hsum := place_and_drop (p := p) (g := g) hu
      have hu' := mem_terms.mp hu
      have hedge := place_and_drop (p := p) (g := g) hu₀
      change place p g ⟨k-1, 1⟩ + ((k - (k - 1) - 1) * (g + p) + 1 * g) =
        k * (p + g) at hedge
      rw [show k - (k - 1) - 1 = 0 by omega, zero_mul, one_mul, zero_add] at hedge
      have h' : k - u.1 - u.2 ≠ 0 ∨ u.2 ≠ 1 := by
        by_contra! h'
        have hi : u.1 = k - 1 := by omega
        exact hne (Sigma.ext hi (heq_of_eq h'.2))
      have far := first_gap (p := g) (g := p) (w := 21) (by omega) (by omega) h'
      omega
    · have eq : k - (k - 1) = 1 := by omega
      have c₀ : k.choose (k - 1) = k := by
        exact (Nat.choose_symm (by omega : 1 ≤ k)).trans (Nat.choose_one_right k)
      simpa [coeff, eq, c₀, mul_assoc, mul_comm, mul_left_comm] using h

private def groupIndex (q : ℕ) (u : Index) : ℕ := u.1 * q + u.2

private def groupWeight (b k r s : ℕ) (u : Index) : ℕ :=
  coeff 1 b 1 k u * 10 ^ (u.1 * s + (k - u.1) * r)

private def grouped (b q k r s t : ℕ) : ℕ :=
  ∑ u ∈ (terms k).filter (fun u => groupIndex q u = t), groupWeight b k r s u

/-- Exponent and block witnesses in order of middle digit, slope, and signed offset. -/
private def nearWitnesses : Array (ℕ × ℕ) :=
  #[
    (4, 4), (4, 4), (4, 3), (7, 2), (6, 4), (7, 2), (7, 2), (7, 2), (7, 2), (7, 2), (7, 2),
    (7, 2), (7, 2), (7, 2), (7, 2), (7, 2), (7, 2), (7, 2), (7, 2), (7, 2), (7, 2), (7, 2),
    (5, 6), (5, 6), (4, 3), (7, 3), (6, 3), (7, 3), (7, 3), (7, 3), (7, 3), (7, 3), (7, 3),
    (7, 3), (7, 3), (7, 3), (7, 3), (7, 3), (7, 3), (7, 3), (7, 3), (7, 3), (7, 3), (7, 3),
    (5, 5), (5, 5), (6, 5), (7, 4), (7, 5), (7, 4), (7, 4), (7, 4), (7, 4), (7, 4), (7, 4),
    (7, 4), (7, 4), (7, 4), (7, 4), (7, 4), (7, 4), (7, 4), (7, 4), (7, 4), (7, 4), (7, 4),
    (5, 5), (5, 5), (7, 5), (6, 6), (6, 5), (7, 5), (7, 5), (7, 5), (7, 5), (7, 5), (7, 5),
    (7, 5), (7, 5), (7, 5), (7, 5), (7, 5), (7, 5), (7, 5), (7, 5), (7, 5), (7, 5), (7, 5),
    (6, 6), (6, 6), (7, 5), (7, 5), (7, 5), (7, 5), (7, 5), (7, 5), (7, 5), (7, 5), (7, 5),
    (7, 5), (7, 5), (7, 5), (7, 5), (7, 5), (7, 5), (7, 5), (7, 5), (7, 5), (7, 5), (7, 5),
    (7, 5), (7, 5), (7, 5), (7, 5), (7, 5), (7, 5), (7, 5), (7, 5), (7, 5), (7, 5), (7, 5),
    (7, 5), (7, 5), (7, 5), (7, 5), (7, 5), (7, 5), (7, 5), (7, 5), (7, 5), (7, 5), (7, 5),
    (5, 3), (5, 3), (3, 2), (4, 4), (4, 4), (4, 4), (6, 6), (6, 5), (6, 6), (6, 6), (6, 6),
    (6, 6), (6, 6), (6, 6), (6, 6), (6, 6), (6, 6), (6, 6), (6, 6), (6, 6), (6, 6), (6, 6),
    (3, 3), (3, 3), (4, 4), (5, 5), (6, 10), (6, 7), (6, 3), (6, 7), (6, 7), (6, 7), (6, 7),
    (6, 7), (6, 7), (6, 7), (6, 7), (6, 7), (6, 7), (6, 7), (6, 7), (6, 7), (6, 7), (6, 7),
    (6, 8), (6, 8), (6, 5), (6, 8), (5, 4), (6, 8), (7, 6), (6, 8), (6, 8), (6, 8), (6, 8),
    (6, 8), (6, 8), (6, 8), (6, 8), (6, 8), (6, 8), (6, 8), (6, 8), (6, 8), (6, 8), (6, 8),
    (6, 9), (6, 9), (5, 5), (6, 9), (6, 5), (6, 6), (6, 9), (6, 9), (6, 9), (6, 9), (6, 9),
    (6, 9), (6, 9), (6, 9), (6, 9), (6, 9), (6, 9), (6, 9), (6, 9), (6, 9), (6, 9), (6, 9),
    (6, 10), (6, 10), (6, 10), (6, 10), (6, 10), (6, 10), (6, 10), (6, 10), (6, 10), (6, 10), (6, 10),
    (6, 10), (6, 10), (6, 10), (6, 10), (6, 10), (6, 10), (6, 10), (6, 10), (6, 10), (6, 10), (6, 10),
    (6, 11), (6, 11), (6, 11), (6, 11), (6, 11), (6, 11), (6, 11), (6, 11), (6, 11), (6, 11), (6, 11),
    (6, 11), (6, 11), (6, 11), (6, 11), (6, 11), (6, 11), (6, 11), (6, 11), (6, 11), (6, 11), (6, 11)
  ]

private def nearWitness (b : Fin 2) (q : Fin 6) (d : Fin 11) (side : Bool) : ℕ × ℕ :=
  nearWitnesses[((b.val * 6 + q.val) * 11 + d.val) * 2 + side.toNat]?.getD (0, 0)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem near_certificate : ∀ (b : Fin 2) (q : Fin 6) (d : Fin 11) (side : Bool),
    let (k, t) := nearWitness b q d side
    let r := if side then d.val else 0
    let s := if side then 0 else d.val
    k ≤ 7 ∧ t < (q.val + 2) * k + 1 ∧
      7 ∈ Nat.digits 10 (grouped (2 + 2 * b.val) (q.val + 2) k r s t) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem near_cases {b q r s : ℕ} (hb : b = 2 ∨ b = 4) (hq : 2 ≤ q ∧ q ≤ 7)
    (hr : r ≤ 10) (hs : s ≤ 10) (hzero : r = 0 ∨ s = 0) :
    ∃ k t : ℕ, k ≤ 7 ∧ t < q * k + 1 ∧ 7 ∈ Nat.digits 10 (grouped b q k r s t) := by
  let bi : Fin 2 := ⟨(b - 2) / 2, by omega⟩
  let qi : Fin 6 := ⟨q - 2, by omega⟩
  let di : Fin 11 := ⟨r + s, by omega⟩
  let side := decide (r ≠ 0)
  have be : 2 + 2 * bi.val = b := by dsimp [bi]; omega
  have qe : qi.val + 2 = q := by dsimp [qi]; omega
  have re : (if side then di.val else 0) = r := by
    dsimp [side, di]
    split <;> simp_all <;> omega
  have se : (if side then 0 else di.val) = s := by
    dsimp [side, di]
    split <;> simp_all <;> omega
  have h := near_certificate bi qi di side
  rcases hw : nearWitness bi qi di side with ⟨k, t⟩
  rw [hw] at h
  exact ⟨k, t, by simpa only [be, qe, re, se] using h⟩

private theorem near_hits {b p g q r s : ℕ} (hb : b = 2 ∨ b = 4) (hp : 100 ≤ p)
    (hq : 2 ≤ q ∧ q ≤ 7) (hr : r ≤ 10) (hs : s ≤ 10) (hzero : r = 0 ∨ s = 0)
    (relation : p + g + r = q * p + s) :
    ∃ k ≤ 14, 7 ∈ Nat.digits 10 ((10 ^ (p + g) + b * 10 ^ p + 1) ^ k) := by
  obtain ⟨k, t, hk, ht, h7⟩ := near_cases hb hq hr hs hzero
  have maps (u : Index) (hu : u ∈ terms k) : groupIndex q u ∈ range (q * k + 1) := by
    have h := mem_terms.mp hu
    rw [mem_range]
    calc
      groupIndex q u ≤ (u.1 + u.2) * q := by
        unfold groupIndex
        rw [add_mul]
        exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by omega)) _
      _ < q * k + 1 := by have := Nat.mul_le_mul_right q h; rwa [mul_comm q k, Nat.lt_succ_iff]
  have eq : 10 ^ (k * r) * (10 ^ (p + g) + b * 10 ^ p + 1) ^ k =
      ∑ v ∈ range (q * k + 1), grouped b q k r s v * (10 ^ p) ^ v := by
    rw [← one_mul (10 ^ (p + g)), tri_power, mul_sum]
    rw [← sum_fiberwise_of_maps_to maps]
    apply sum_congr rfl
    intro v hv
    unfold grouped
    rw [sum_mul]
    apply sum_congr rfl
    intro u hu
    obtain ⟨hu₁, hu₂⟩ := mem_filter.mp hu
    have hu' := mem_terms.mp hu₁
    have mulEq := congrArg (u.1 * ·) relation
    have id : u.1 * (p + g) + u.2 * p + k * r =
        u.1 * s + (k - u.1) * r + p * v := by
      rw [← hu₂]
      unfold groupIndex
      have splitK : u.1 + (k - u.1) = k := by omega
      calc
        _ = u.1 * (p + g + r) + u.2 * p + (k - u.1) * r := by
          conv_lhs => rw [← splitK]
          ring
        _ = _ := by rw [mulEq]; ring
    simp only [place, groupWeight, ← pow_mul]
    calc
      _ = coeff 1 b 1 k u * 10 ^ (u.1 * (p + g) + u.2 * p + k * r) := by
        rw [pow_add]
        ring
      _ = _ := by rw [id, pow_add]; ring
  have hsmall (v : ℕ) (_ : v < q * k + 1) : grouped b q k r s v < 10 ^ p := by
    have budget := coefficient_budget (a := 1) (b := b) (c := 1)
      (by decide) (by omega) (by decide) (by omega : k ≤ 14)
    have hg (u : Index) (hu : u ∈ terms k) : u.1 * s + (k - u.1) * r ≤ 70 := by
      have hu' := mem_terms.mp hu
      have left := Nat.mul_le_mul_left u.1 hs
      have right := Nat.mul_le_mul_left (k - u.1) hr
      have total := Nat.mul_le_mul_right 10 hk
      have eq : u.1 * 10 + (k - u.1) * 10 = k * 10 := by
        rw [← add_mul, Nat.add_sub_of_le (by omega : u.1 ≤ k)]
      omega
    have sub : (terms k).filter (fun u => groupIndex q u = v) ⊆ terms k := filter_subset _ _
    calc
      grouped b q k r s v ≤ ∑ u ∈ terms k, groupWeight b k r s u := by
        exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
      _ ≤ ∑ u ∈ terms k, coeff 1 b 1 k u * 10 ^ 70 := sum_le_sum fun u hu =>
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (hg u hu))
      _ = (∑ u ∈ terms k, coeff 1 b 1 k u) * 10 ^ 70 := by rw [sum_mul]
      _ < 10 ^ 21 * 10 ^ 70 := Nat.mul_lt_mul_of_pos_right budget (by decide)
      _ ≤ 10 ^ p := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have shifted : 7 ∈ Nat.digits 10 (10 ^ (k * r) * (10 ^ (p + g) + b * 10 ^ p + 1) ^ k) := by
    rw [eq]
    exact (digit_in_sum p (grouped b q k r s) _ hsmall).2.mpr ⟨t, ht, h7⟩
  have h' := (append_block (x := 0) (d := k * r) (u := (10 ^ (p + g) + b * 10 ^ p + 1) ^ k)
    (by positivity)).mp (by simpa only [zero_add] using shifted)
  exact ⟨k, by omega, by simpa using h'⟩

private theorem middle_hits {b p g : ℕ} (hb : b = 2 ∨ b = 4) (hp : 100 ≤ p) (hg : 100 ≤ g) :
    ∃ k ≤ 14, 7 ∈ Nat.digits 10 ((10 ^ (p + g) + b * 10 ^ p + 1) ^ k) := by
  by_cases separated : ∀ j ≤ 7, j * p + 11 ≤ p + g ∨ p + g + 11 ≤ j * p
  · refine ⟨7, by decide, ?_⟩
    rw [← one_mul (10 ^ (p + g)), tri_power]
    apply isolated (terms 7) _ _ (u := ⟨1, 0⟩) (w := 11) (mem_terms.mpr (by decide))
    · have eq := tri_power 1 b 1 0 0 7
      simp [place] at eq
      rw [← eq]
      exact (Nat.pow_le_pow_left (by omega : 1 + b + 1 ≤ 6) 7).trans_lt (by decide)
    · intro u hu hne
      have hu' := mem_terms.mp hu
      obtain ⟨i, j⟩ := u
      change i + j ≤ 7 at hu'
      simp only [place, one_mul, zero_mul, add_zero]
      by_cases hi : i = 0
      · subst i
        simpa using separated j (by omega)
      · right
        by_cases he : i = 1
        · subst i
          have hj : 0 < j := by
            by_contra! h
            have hj₀ : j = 0 := by omega
            exact hne (Sigma.ext rfl (heq_of_eq hj₀))
          have := Nat.le_mul_of_pos_left p hj
          omega
        · have := Nat.mul_le_mul_right (p + g) (show 2 ≤ i by omega)
          omega
    · norm_num [coeff, Nat.choose_one_right]
  · push Not at separated
    obtain ⟨q, hq, less, more⟩ := separated
    have qmin : 2 ≤ q := by
      by_contra! h
      have hq' := Nat.mul_le_mul_right p (show q ≤ 1 by omega)
      omega
    let r := q * p - (p + g)
    let s := p + g - q * p
    have hzero : r = 0 ∨ s = 0 := by dsimp [r, s]; omega
    exact near_hits hb hp ⟨qmin, hq⟩ (by dsimp [r]; omega) (by dsimp [s]; omega)
      hzero (by dsimp [s, r]; omega)

theorem OMA.solution : OMA.R_oeis_a391205_R2_H1_R1.H1 := by
  intro a b c p g ha hb hc hp hg
  simp only [mem_Icc] at ha hb hc
  let a' : Fin 9 := ⟨a - 1, by omega⟩
  let b' : Fin 9 := ⟨b - 1, by omega⟩
  let c' : Fin 9 := ⟨c - 1, by omega⟩
  rcases end_certificate a' b' c' with special | ends
  · have ea : a = 1 := by dsimp [a'] at special; omega
    have ec : c = 1 := by dsimp [c'] at special; omega
    have eb : b = 2 ∨ b = 4 := by dsimp [b'] at special; omega
    simpa [ea, ec] using middle_hits eb hp hg
  · obtain ⟨k, hit⟩ := ends
    have ea : a'.val + 1 = a := by dsimp [a']; omega
    have eb : b'.val + 1 = b := by dsimp [b']; omega
    have ec : c'.val + 1 = c := by dsimp [c']; omega
    exact ⟨k.val + 1, by have := k.isLt; omega,
      end_hits ha.2 hb.2 hc.2 hp hg (by omega) (by have := k.isLt; omega)
        (by simpa only [ea, eb, ec] using hit)⟩

