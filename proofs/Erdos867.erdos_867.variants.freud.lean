import FormalConjectures.ErdosProblems.«867»

open Filter Finset

namespace OMA.E867

private abbrev band (a b p : ℕ) (R : Finset ℕ) := (Ico a b).filter fun x => x % p ∈ R

private def base (k : ℕ) : Finset ℕ :=
  Ico (32 * k) (36 * k) ∪ band (48 * k) (54 * k) 3 {1, 2} ∪
    band (64 * k) (72 * k) 2 {0} ∪ Ico (72 * k) (96 * k) ∪
    band (96 * k) (108 * k) 3 {1, 2} ∪ Ico (108 * k) (128 * k) ∪
    band (128 * k) (144 * k) 4 {0, 1, 3}

private lemma mem_base (k x : ℕ) :
    x ∈ base k ↔
      (32 * k ≤ x ∧ x < 36 * k) ∨ (48 * k ≤ x ∧ x < 54 * k ∧ x % 3 ≠ 0) ∨
      (64 * k ≤ x ∧ x < 72 * k ∧ x % 2 = 0) ∨ (72 * k ≤ x ∧ x < 96 * k) ∨
      (96 * k ≤ x ∧ x < 108 * k ∧ x % 3 ≠ 0) ∨ (108 * k ≤ x ∧ x < 128 * k) ∨
      (128 * k ≤ x ∧ x < 144 * k ∧ x % 4 ≠ 2) := by
  simp only [base, mem_union, mem_filter, mem_Ico, mem_insert, mem_singleton]; omega

private lemma band_card (a p : ℕ) (R : Finset ℕ) : ∀ r, (band a (a + p * r) p R).card = r * p.count (· % p ∈ R)
  | 0 => by simp
  | r + 1 => by
    rw [Nat.mul_succ, ← Nat.add_assoc, band, ← Ico_union_Ico_eq_Ico (Nat.le_add_right _ _) (Nat.le_add_right _ _),
      filter_union, card_union_of_disjoint ((Ico_disjoint_Ico_consecutive a (a + p * r) _).mono (filter_subset _ _) (filter_subset _ _))]
    change (band a (a + p * r) p R).card + _ = _
    rw [band_card a p R r, Nat.filter_Ico_card_eq_of_periodic _ _ _ fun x => by simp [Nat.add_mod_right], Nat.succ_mul]

private lemma base_card (k : ℕ) : (base k).card = 76 * k := by
  have uc {A B : Finset ℕ} (c : ℕ) (hA : ∀ x ∈ A, x < c) (hB : ∀ x ∈ B, c ≤ x) : (A ∪ B).card = A.card + B.card :=
    card_union_of_disjoint (disjoint_left.mpr fun x hx hy => (hA x hx).not_ge (hB x hy))
  have h1 : (band (48 * k) (54 * k) 3 {1, 2}).card = 4 * k := by rw [show 54 * k = 48 * k + 3 * (2 * k) by omega, band_card]; grind
  have h2 : (band (64 * k) (72 * k) 2 {0}).card = 4 * k := by rw [show 72 * k = 64 * k + 2 * (4 * k) by omega, band_card]; grind
  have h4 : (band (96 * k) (108 * k) 3 {1, 2}).card = 8 * k := by rw [show 108 * k = 96 * k + 3 * (4 * k) by omega, band_card]; grind
  have h6 : (band (128 * k) (144 * k) 4 {0, 1, 3}).card = 12 * k := by rw [show 144 * k = 128 * k + 4 * (4 * k) by omega, band_card]; grind
  unfold base
  rw [uc (128 * k), uc (108 * k), uc (96 * k), uc (72 * k), uc (64 * k), uc (48 * k), h1, h2, h4, h6]
  · simp only [Nat.card_Ico]; omega
  all_goals intro x hx; simp only [mem_union, mem_filter, mem_Ico] at hx; omega

private abbrev lNear (A : Finset ℕ) (b : ℕ) := A.filter fun x => x < b ∧ (A.filter fun y => x ≤ y ∧ y < b).card ≤ 4
private abbrev rNear (A : Finset ℕ) (b : ℕ) := A.filter fun x => b ≤ x ∧ (A.filter fun y => b ≤ y ∧ y ≤ x).card ≤ 4

private def exc (k : ℕ) : Finset ℕ :=
  let H := [48 * k, 64 * k, 72 * k].toFinset.biUnion fun b => lNear (base k) b ∪ rNear (base k) b
  (H.powerset.image fun s => ∑ x ∈ s, x).filter fun x => 80 * k ≤ x

private lemma exc_card (k : ℕ) : (exc k).card ≤ 2 ^ 24 := by
  have hL (b : ℕ) : (lNear (base k) b).card ≤ 4 := by
    by_cases h : (lNear (base k) b).Nonempty
    · exact (card_le_card fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1, min'_le _ _ hy, (mem_filter.mp hy).2.1⟩).trans
        (mem_filter.mp (min'_mem _ h)).2.2
    · simp [not_nonempty_iff_eq_empty.mp h]
  have hR (b : ℕ) : (rNear (base k) b).card ≤ 4 := by
    by_cases h : (rNear (base k) b).Nonempty
    · exact (card_le_card fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1, (mem_filter.mp hy).2.1, le_max' _ _ hy⟩).trans
        (mem_filter.mp (max'_mem _ h)).2.2
    · simp [not_nonempty_iff_eq_empty.mp h]
  dsimp [exc]; refine (card_filter_le _ _).trans (card_image_le.trans ?_)
  rw [card_powerset]; change 2 ^ _ ≤ 2 ^ 24
  refine Nat.pow_le_pow_right (by decide : 0 < 2) (card_biUnion_le.trans ?_)
  calc _ ≤ ∑ _b ∈ [48 * k, 64 * k, 72 * k].toFinset, 8 :=
        sum_le_sum fun b _ => (card_union_le _ _).trans (by have := hL b; have := hR b; omega)
    _ ≤ 24 := by
        rw [sum_const, nsmul_eq_mul, Nat.cast_id]
        have : [48 * k, 64 * k, 72 * k].toFinset.card ≤ 3 := by simpa using List.toFinset_card_le [48 * k, 64 * k, 72 * k]
        omega

private lemma window {k m n : ℕ} (hk : 1 ≤ k) (hcard : 2 ≤ (Icc m n ∩ base k).card)
    (hz : (∑ x ∈ Icc m n ∩ base k, x) ∈ base k) : (∑ x ∈ Icc m n ∩ base k, x) ∈ exc k := by
  let T := Icc m n ∩ base k; let z := ∑ x ∈ T, x
  change 2 ≤ T.card at hcard; change z ∈ base k at hz; change z ∈ exc k
  have hT : T.Nonempty := card_pos.mp (by omega)
  let u := T.min' hT; let v := T.max' hT
  have hu : u ∈ T := min'_mem _ _; have hv : v ∈ T := max'_mem _ _
  have huz := mem_Icc.mp (mem_inter.mp hu).1; have hvz := mem_Icc.mp (mem_inter.mp hv).1
  have huB := (mem_base k u).mp (mem_inter.mp hu).2; have hvB := (mem_base k v).mp (mem_inter.mp hv).2
  have hzB := (mem_base k z).mp hz
  have hlo (x) (hx : x ∈ T) := min'_le T x hx; have hhi (x) (hx : x ∈ T) := le_max' T x hx
  have hlt : u < v := by_contra fun h => by
    have : T.card ≤ ({u} : Finset ℕ).card := card_le_card fun x hx => mem_singleton.mpr (by have := hlo x hx; have := hhi x hx; omega)
    simp at this; omega
  have hpair : u + v ≤ z := by
    simpa [sum_insert, hlt.ne] using sum_le_sum_of_subset (f := fun x : ℕ => x) (insert_subset_iff.mpr ⟨hu, singleton_subset_iff.mpr hv⟩)
  have mb {c : ℕ} (h : ∀ x ∈ T, c ≤ x) : T.card * c ≤ z := by simpa [nsmul_eq_mul] using card_nsmul_le_sum T (fun x => x) c h
  have hs32 : T.card * (32 * k) ≤ z := mb fun x hx => by have := (mem_base k x).mp (mem_inter.mp hx).2; omega
  have hfour : T.card ≤ 4 := by_contra fun h => by have := Nat.mul_le_mul_right (32 * k) (show 5 ≤ T.card by omega); omega
  by_contra hbad
  have nocross (b : ℕ) (hb : b ∈ [48 * k, 64 * k, 72 * k].toFinset) : ¬ (u < b ∧ b ≤ v) := fun hc => hbad <|
    mem_filter.mpr ⟨mem_image.mpr ⟨T, mem_powerset.mpr fun x hx => mem_biUnion.mpr ⟨b, hb, by
      obtain ⟨hxi, hxA⟩ := mem_inter.mp hx; have hxi' := mem_Icc.mp hxi
      by_cases hxb : x < b
      · exact mem_union_left _ (mem_filter.mpr ⟨hxA, hxb, (card_le_card fun y hy => by
          obtain ⟨hyA, hyx, hyb⟩ := mem_filter.mp hy; exact mem_inter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hyA⟩).trans hfour⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hxA, by omega, (card_le_card fun y hy => by
          obtain ⟨hyA, hyb, hyx⟩ := mem_filter.mp hy; exact mem_inter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hyA⟩).trans hfour⟩)⟩, rfl⟩,
      by simp at hb; omega⟩
  by_cases hv0 : v < 48 * k
  · have hint : T = Ico u (v + 1) := by
      ext x; refine ⟨fun hx => mem_Ico.mpr ⟨hlo x hx, Nat.lt_succ_of_le (hhi x hx)⟩, fun hx => let ⟨hxu, hxv⟩ := mem_Ico.mp hx
        mem_inter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, (mem_base k x).mpr (Or.inl ⟨by omega, by omega⟩)⟩⟩
    have hc : T.card = v + 1 - u := by rw [hint, Nat.card_Ico]
    have hsum : z = ∑ j ∈ range T.card, (u + j) := by change ∑ x ∈ T, x = _; rw [hc, hint, sum_Ico_eq_sum_range]
    rcases (show T.card = 2 ∨ T.card = 3 ∨ T.card = 4 by omega) with h | h | h <;>
      (simp only [h, sum_range_succ, sum_range_zero] at hsum; omega)
  have hu1 : 48 * k ≤ u := by have := nocross (48 * k) (by simp); omega
  by_cases hv1 : v < 64 * k
  · have hs48 := mb (c := 48 * k) fun x hx => (hlo x hx).trans' hu1
    have htwo : T.card = 2 := by_contra fun h => by have := Nat.mul_le_mul_right (48 * k) (show 3 ≤ T.card by omega); omega
    have hp : ({u, v} : Finset ℕ) = T := eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hu, singleton_subset_iff.mpr hv⟩) (by simp [htwo, hlt.ne])
    have hsum : z = u + v := by change ∑ x ∈ T, x = _; rw [← hp]; simp [hlt.ne]
    have hnext (x : ℕ) (hx : u < x ∧ x < v) : x % 3 = 0 := by_contra fun hx' => by
      have hxT : x ∈ ({u, v} : Finset ℕ) := hp.symm ▸ mem_inter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
        (mem_base k x).mpr (Or.inr (Or.inl ⟨by omega, by omega, hx'⟩))⟩
      simp at hxT; omega
    have hvu : v ≤ u + 2 := by_contra fun h => by have := hnext (u + 1) (by omega); have := hnext (u + 2) (by omega); omega
    by_cases hu2 : u % 3 = 1
    · have : v = u + 1 := by_contra fun h => by have := hnext (u + 1) (by omega); omega
      omega
    · omega
  have hu2 : 64 * k ≤ u := by have := nocross (64 * k) (by simp); omega
  by_cases hv2 : v < 72 * k
  · have hs64 := mb (c := 64 * k) fun x hx => (hlo x hx).trans' hu2
    have htwo : T.card = 2 := by_contra fun h => by have := Nat.mul_le_mul_right (64 * k) (show 3 ≤ T.card by omega); omega
    have hp : ({u, v} : Finset ℕ) = T := eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hu, singleton_subset_iff.mpr hv⟩) (by simp [htwo, hlt.ne])
    have hsum : z = u + v := by change ∑ x ∈ T, x = _; rw [← hp]; simp [hlt.ne]
    have hvu : v = u + 2 := by_contra fun h => by
      have hxT : u + 2 ∈ ({u, v} : Finset ℕ) := hp.symm ▸ mem_inter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
        (mem_base k (u + 2)).mpr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))⟩
      simp at hxT; omega
    omega
  have := nocross (72 * k) (by simp); omega

private lemma clean {k : ℕ} (hk : 1 ≤ k) : Erdos867.ConsecutiveSumFree (base k \ exc k) := fun m n hcard hz => by
  let T := Icc m n ∩ (base k \ exc k); let U := Icc m n ∩ base k; let z := ∑ x ∈ T, x
  change 2 ≤ T.card at hcard; change z ∈ base k \ exc k at hz
  have hz' := (mem_base k z).mp (mem_sdiff.mp hz).1
  have hsub : T ⊆ U := fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).1, (mem_sdiff.mp (mem_inter.mp hx).2).1⟩
  obtain ⟨x, hx, hxlo⟩ : ∃ x ∈ T, x < 72 * k := by
    by_contra! h
    have hc := card_nsmul_le_sum T (fun x : ℕ => x) (72 * k) h; simp at hc
    have := Nat.mul_le_mul_right (72 * k) hcard; omega
  have hU : U ⊆ T := fun y hy => by
    obtain ⟨hyI, hyB⟩ := mem_inter.mp hy
    refine mem_inter.mpr ⟨hyI, mem_sdiff.mpr ⟨hyB, fun hyE => ?_⟩⟩
    have hybig : 80 * k ≤ y := (mem_filter.mp hyE).2
    have hxI := mem_Icc.mp (mem_inter.mp hx).1; have hyI' := mem_Icc.mp hyI
    have hanc (a : ℕ) (ha : 72 * k ≤ a ∧ a ≤ 72 * k + 1) : a ∈ T := mem_inter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
      mem_sdiff.mpr ⟨(mem_base k a).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))),
        fun hh => by have : 80 * k ≤ a := (mem_filter.mp hh).2; omega⟩⟩
    have hsum : 72 * k + (72 * k + 1) ≤ z := by
      simpa [sum_insert] using sum_le_sum_of_subset (f := fun a : ℕ => a)
        (show ({72 * k, 72 * k + 1} : Finset ℕ) ⊆ T from fun a ha => by simp at ha; grind)
    omega
  have heq := Subset.antisymm hsub hU
  have hcard' : 2 ≤ U.card := heq ▸ hcard
  have hzB : (∑ x ∈ U, x) ∈ base k := by rw [← heq]; exact (mem_sdiff.mp hz).1
  have hbad := window hk hcard' hzB
  change (∑ x ∈ U, x) ∈ exc k at hbad; rw [← heq] at hbad; exact (mem_sdiff.mp hz).2 hbad

end OMA.E867

open OMA.E867 in
theorem OMA.solution : type_of% @Erdos867.erdos_867.variants.freud := fun ε hε => by
  obtain ⟨L, hL⟩ := exists_nat_gt ((2 ^ 24 + 76 : ℝ) / ε)
  filter_upwards [eventually_ge_atTop (max 144 L)] with N hN
  let k := N / 144; let A := base k \ exc k
  have hNk : 144 * k ≤ N := by dsimp [k]; omega
  have hNk' : N < 144 * (k + 1) := by dsimp [k]; omega
  have hk : 1 ≤ k := by dsimp [k]; omega
  refine ⟨A, fun x hx => by have := (mem_base k x).mp (mem_sdiff.mp hx).1; exact mem_Icc.mpr ⟨by omega, by omega⟩, clean hk, ?_⟩
  have hsize : 76 * k ≤ A.card + 2 ^ 24 := by
    have hb := card_le_card_sdiff_add_card (s := base k) (t := exc k); rw [base_card] at hb
    exact hb.trans (Nat.add_le_add_left (exc_card k) _)
  have hsizeR : 76 * (k : ℝ) ≤ (A.card : ℝ) + 2 ^ 24 := by exact_mod_cast hsize
  have hNkR : (N : ℝ) < 144 * ((k : ℝ) + 1) := by exact_mod_cast hNk'
  have hεN : 2 ^ 24 + 76 < ε * N := by
    have := (div_lt_iff₀ hε).mp (hL.trans_le (by exact_mod_cast (show L ≤ N by omega) : (L : ℝ) ≤ N)); grind
  grind
