import OMAReductions.R_OeisA217785_conjecture_4_R2_H1_R1_H2_R1_H2_R1

-- Credit: @zy32tang
/-
The given point orbits are disjoint and exhaust the action. On an orbit
of blocks avoiding level zero, the least level fixes the orbit size.
The common block size must therefore be a sum of distinct powers of p,
in a band [p^u, 2p^u) for some positive u. The blocks meeting level
zero cannot have size in any of those bands.
-/

open Finset
open scoped Classical

namespace OrbitBands

def mass (p j : ℕ) := if j = 0 then p - 2 else p ^ j * (p - 1)

lemma mass_sum {p a : ℕ} (hp : 2 < p) (ha : 0 < a) :
    (∑ j ∈ range a, mass p j) + 2 = p ^ a := by
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases h : a = 0
    · subst a
      simp [mass]
      omega
    rw [sum_range_succ, add_right_comm, ih (by omega), pow_succ, mass, if_neg h,
      Nat.mul_sub, mul_one, Nat.add_sub_of_le (Nat.le_mul_of_pos_right _ (by omega))]

lemma mass_coprime {p j : ℕ} (hp : p.Prime) (big : 2 < p) (hj : j ≠ 0) :
    (mass p 0).Coprime (mass p j) := by
  have h : p.Coprime (p - 2) := by
    refine hp.coprime_iff_not_dvd.mpr fun hd => ?_
    have := Nat.le_of_dvd (by omega : 0 < p - 2) hd
    omega
  simp only [mass, if_neg hj]
  refine (h.symm.pow_right j).mul_right ?_
  rw [show p - 1 = (p - 2) + 1 by omega]
  simp

lemma base_band {p b h : ℕ} (hp : p.Prime) (big : 2 < p) (J : Finset ℕ)
    (hz : 0 ∈ J) (div : ∀ j ∈ J, h ∣ mass p j) (eq : h * b = ∑ j ∈ J, mass p j)
    (u : ℕ) (hu : 0 < u) (lo : p ^ u ≤ b) (hi : b < 2 * p ^ u) : False := by
  have sub : J ⊆ range u := by
    intro j hj
    rw [mem_range]
    by_contra! hju
    have hj0 : j ≠ 0 := by omega
    have hh := Nat.eq_one_of_dvd_coprimes (mass_coprime hp big hj0) (div 0 hz) (div j hj)
    rw [hh, one_mul] at eq
    apply hi.not_ge
    calc
      2 * p ^ u = p ^ u * 2 := mul_comm _ _
      _ ≤ p ^ j * (p - 1) := Nat.mul_le_mul (Nat.pow_le_pow_right hp.pos hju) (by omega)
      _ = mass p j := by simp [mass, hj0]
      _ ≤ ∑ i ∈ J, mass p i := single_le_sum (fun _ _ => Nat.zero_le _) hj
      _ = b := eq.symm
  have hpos := Nat.pos_of_dvd_of_pos (div 0 hz) (by simp [mass]; omega)
  have hlow := lo.trans (Nat.le_mul_of_pos_left b hpos)
  rw [eq] at hlow
  have := hlow.trans (sum_le_sum_of_subset sub)
  have := mass_sum big hu
  omega

end OrbitBands

namespace OrbitBands

lemma positive_band {p b h : ℕ} (hp : p.Prime) (big : 2 < p) (hb : 1 < b)
    (cop : b.Coprime (p * (p - 1))) (J : Finset ℕ) (ne : J.Nonempty) (hz : 0 ∉ J)
    (div : ∀ j ∈ J, h ∣ p ^ j * (p - 1))
    (eq : h * b = ∑ j ∈ J, p ^ j * (p - 1)) :
    ∃ u : ℕ, 0 < u ∧ p ^ u ≤ b ∧ b < 2 * p ^ u := by
  let j := J.min' ne
  have hj : j ∈ J := J.min'_mem ne
  have jpos : 0 < j := Nat.pos_of_ne_zero (fun e => hz (e ▸ hj))
  have low (k : ℕ) (hk : k ∈ J) : j ≤ k := J.min'_le k hk
  let s := p ^ j * (p - 1)
  have cop' : s.Coprime b := by
    unfold s
    rw [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff jpos]
    exact Nat.coprime_mul_iff_left.mp cop.symm
  have hs : h = s := by
    refine Nat.dvd_antisymm (div j hj) (cop'.dvd_of_dvd_mul_right ?_)
    rw [eq]
    exact Finset.dvd_sum fun k hk =>
      Nat.mul_dvd_mul_right (pow_dvd_pow p (low k hk)) (p - 1)
  let K := J.image (fun k => k - j)
  have digits : b = ∑ i ∈ K, p ^ i := by
    have spos : 0 < s := Nat.mul_pos (pow_pos hp.pos _) (by omega)
    apply Nat.eq_of_mul_eq_mul_left spos
    rw [hs] at eq
    unfold K
    rw [eq, Finset.sum_image, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun k hk => ?_
      unfold s
      rw [mul_right_comm (p ^ j), pow_mul_pow_sub p (low k hk)]
    · intro x hx y hy hxy
      have := low x hx
      have := low y hy
      change x - j = y - j at hxy
      omega
  let u := K.max' (ne.image (fun k => k - j))
  have hu : u ∈ K := K.max'_mem _
  have rest : (∑ i ∈ K.erase u, p ^ i) < p ^ u := by
    apply Nat.geomSum_lt hp.two_le
    intro i hi
    obtain ⟨hne, hK⟩ := mem_erase.mp hi
    exact lt_of_le_of_ne (K.le_max' i hK) hne
  rw [← sum_erase_add K (fun i => p ^ i) hu] at digits
  have upper : b < 2 * p ^ u := by omega
  refine ⟨u, ?_, by omega, upper⟩
  by_contra! hzero
  rw [show u = 0 by omega, pow_zero] at upper
  omega

end OrbitBands

namespace OrbitBands

lemma part_count {A : Type} [Fintype A] {a : ℕ} (O : ℕ → Set A)
    (dis : ∀ i < a, ∀ j < a, i ≠ j → Disjoint (O i) (O j))
    (total : (∑ j ∈ range a, (O j).ncard) = Fintype.card A) (C : Set A) :
    C.ncard = ∑ j ∈ (range a).filter (fun j => (C ∩ O j).Nonempty), (C ∩ O j).ncard := by
  have pair : (↑(range a) : Set ℕ).PairwiseDisjoint O :=
    fun i hi j hj => dis i (mem_range.mp hi) j (mem_range.mp hj)
  have cover : (⋃ j ∈ (↑(range a) : Set ℕ), O j) = Set.univ := by
    rw [Set.eq_univ_iff_ncard, (range a).finite_toSet.ncard_biUnion
      (fun _ _ => Set.toFinite _) pair, finsum_mem_coe_finset, total, Nat.card_eq_fintype_card]
  have parts : (↑(range a) : Set ℕ).PairwiseDisjoint (fun j => C ∩ O j) :=
    fun _ hi _ hj ne => (pair hi hj ne).mono Set.inter_subset_right Set.inter_subset_right
  calc
    C.ncard = (⋃ j ∈ (↑(range a) : Set ℕ), C ∩ O j).ncard := by
      rw [← Set.inter_iUnion₂, cover, Set.inter_univ]
    _ = ∑ j ∈ range a, (C ∩ O j).ncard := by
      rw [(range a).finite_toSet.ncard_biUnion (fun _ _ => Set.toFinite _) parts,
        finsum_mem_coe_finset]
    _ = _ := by
      symm
      apply sum_filter_of_ne
      intro j _ hj
      exact Set.nonempty_iff_ne_empty.mpr (fun h => hj (by rw [h, Set.ncard_empty]))

end OrbitBands

namespace OrbitBands

private lemma size_coprime {p b k a : ℕ} (hp : p.Prime) (big : 2 < p)
    (ha : 1 < a) (h : b*k + 2 = p^a) : b.Coprime (p * (p-1)) := by
  have first : p.Coprime b := by
    refine hp.coprime_iff_not_dvd.mpr fun he => ?_
    have hd : p ∣ 2 := (Nat.dvd_add_right (dvd_mul_of_dvd_left he k)).mp
      (h.symm ▸ dvd_pow_self p (by omega : a ≠ 0))
    exact big.not_ge (Nat.le_of_dvd (by decide) hd)
  refine first.symm.mul_right (Nat.coprime_of_dvd' ?_)
  intro q _ hq hq'
  have he : p ≡ 1 [MOD q] :=
    ((Nat.modEq_iff_dvd' hp.one_lt.le).mpr hq').symm
  have one := he.pow a
  rw [one_pow, ← h] at one
  have hd := (Nat.modEq_iff_dvd' (show 1 ≤ b*k+2 by omega)).mp one.symm
  rw [show b*k+2-1 = b*k+1 by omega] at hd
  exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hq k)).mp hd

private lemma strict_mass {p : ℕ} (big : 2 < p) : StrictMono (mass p) := by
  apply strictMono_nat_of_lt_succ
  intro j
  by_cases h : j = 0
  · subst j
    simp only [mass, if_true, Nat.zero_add, one_ne_zero, if_false, pow_one]
    exact lt_of_lt_of_le (by omega : p - 2 < p)
      (Nat.le_mul_of_pos_right p (by omega : 0 < p - 1))
  · simp only [mass, if_neg h, Nat.succ_ne_zero, if_false]
    exact Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self j)) (by omega)

end OrbitBands

open MulAction OrbitBands
open scoped Pointwise

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_OeisA217785_conjecture_4_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro G A _ _ _ trans I p a hp big ha card spec B block hb k hk hbcard
  obtain ⟨u, hu⟩ := (Set.ncard_pos (Set.toFinite B)).mp (by omega)
  let _ : Nonempty A := ⟨u⟩
  choose! x hx using spec
  let O (j : ℕ) := orbit I (x j)
  have sizes (j : ℕ) (hj : j < a) : (O j).ncard = mass p j := hx j hj
  have dis : ∀ i < a, ∀ j < a, i ≠ j → Disjoint (O i) (O j) := by
    intro i hi j hj ne
    refine Set.disjoint_left.mpr fun y hy hz => ne ((strict_mass big).injective ?_)
    have eq : O i = O j :=
      (show orbit I y = O i from orbit_eq_iff.mpr hy).symm.trans (orbit_eq_iff.mpr hz)
    rw [← sizes i hi, ← sizes j hj, eq]
  have total : (∑ j ∈ range a, (O j).ncard) = Fintype.card A := by
    rw [sum_congr rfl (fun j hj => sizes j (mem_range.mp hj))]
    exact Nat.add_right_cancel ((mass_sum big (by omega : 0 < a)).trans card.symm)
  let J (C : Set A) := (range a).filter (fun j => (C ∩ O j).Nonempty)
  let h (C : Set A) := (orbit I C).ncard
  have account (C : Set A) (bc : IsBlock G C) (size : C.ncard = B.ncard) :
      (∀ j ∈ J C, h C ∣ mass p j) ∧ h C * B.ncard = ∑ j ∈ J C, mass p j := by
    have one (j : ℕ) (hj : j ∈ J C) : mass p j = h C * (C ∩ O j).ncard := by
      obtain ⟨lt, y, hy, hyo⟩ := mem_filter.mp hj
      have he : orbit I y = O j := orbit_eq_iff.mpr hyo
      rw [← sizes j (mem_range.mp lt), ← he]
      exact SunLayer.mass (bc.subgroup (H := I)) hy
    refine ⟨fun j hj => ⟨_, one j hj⟩, ?_⟩
    rw [← size, part_count O dis total C, mul_sum]
    exact sum_congr rfl (fun j hj => (one j hj).symm)
  obtain ⟨g, hg⟩ := trans.exists_smul_eq u (x 0)
  let C := g • B
  have hC : IsBlock G C := block.translate g
  have memC : x 0 ∈ C := ⟨u, hu, hg⟩
  have zero : 0 ∈ J C := mem_filter.mpr
    ⟨mem_range.mpr (by omega), x 0, memC, mem_orbit_self _⟩
  obtain ⟨div, eq⟩ := account C hC (Set.ncard_smul_set ..)
  -- The orbit meeting level zero cannot account for the entire space.
  have missing : ∃ j < a, j ∉ J C := by
    by_contra! all
    have hh := Nat.eq_one_of_dvd_coprimes (mass_coprime hp big one_ne_zero)
      (div 0 zero) (div 1 (all 1 ha))
    have full : J C = range a :=
      Finset.Subset.antisymm (filter_subset ..) (fun i h => all i (mem_range.mp h))
    rw [hh, one_mul, full] at eq
    have entire : B.ncard = Fintype.card A := by
      exact Nat.add_right_cancel (by rw [eq, mass_sum big (by omega), card])
    have large := Nat.mul_lt_mul_of_pos_left hk (by omega : 0 < B.ncard)
    omega
  obtain ⟨j, hj, miss⟩ := missing
  obtain ⟨t, ht⟩ := trans.exists_smul_eq (x 0) (x j)
  let D := t • C
  have memD : x j ∈ D := ⟨x 0, memC, ht⟩
  have ne : (J D).Nonempty :=
    ⟨j, mem_filter.mpr ⟨mem_range.mpr hj, x j, memD, mem_orbit_self _⟩⟩
  have no : 0 ∉ J D := by
    intro h0
    obtain ⟨_, y, hy, hyo⟩ := mem_filter.mp h0
    obtain ⟨s, hs⟩ := mem_orbit_iff.mp hyo
    have same : s.val • C = t • C := by
      by_contra hne
      exact Set.disjoint_left.mp (hC hne) (show y ∈ s.val • C from ⟨x 0, memC, hs⟩) hy
    have h' : x j ∈ s.val • C := same.symm ▸ memD
    obtain ⟨v, hv, e⟩ := h'
    have he : s⁻¹ • x j = v := by rw [← e]; exact inv_smul_smul s v
    exact miss (mem_filter.mpr ⟨mem_range.mpr hj, v, hv, ⟨s⁻¹, he⟩⟩)
  obtain ⟨dvd, count⟩ := account D (hC.translate t)
    ((Set.ncard_smul_set ..).trans (Set.ncard_smul_set ..))
  have law (r : ℕ) (hr : r ∈ J D) : mass p r = p^r * (p-1) :=
    if_neg (show r ≠ 0 from fun he => no (he ▸ hr))
  have cop := size_coprime hp big ha (show B.ncard * k + 2 = p^a by rw [hbcard, card])
  obtain ⟨s, hs, lo, hi⟩ := positive_band hp big hb cop (J D) ne no
    (h := h D) (fun r hr => (law r hr) ▸ dvd r hr)
    (count.trans (sum_congr rfl law))
  exact base_band hp big (J C) zero div eq s hs lo hi
